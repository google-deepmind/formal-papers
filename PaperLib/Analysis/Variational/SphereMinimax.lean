/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import PaperLib.Analysis.Variational.Ekeland
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Hilbert Sphere Minimax Theory, Lagrange Multipliers, and Augmented Palais--Smale Sequences
This module develops constrained first-order differential calculus and scaling-augmented Ekeland
mountain-pass minimax theory on Hilbert spheres defined by `T : X →L[ℝ] H`:

1. **Hilbert constraint Lagrange multiplier and tangent derivative norm
   (`Variational.lagrangeMultiplier`, `Variational.norm_sub_lagrangeMultiplier_smul_eq`,
   `Variational.exists_norm_fderiv_sub_smul_eq_ker`,
   `Variational.exists_norm_fderiv_sub_smul_eq_ker_comp`)**: Willem's Proposition 5.12 identifying
   the tangent restriction norm `‖dJ.comp (LinearMap.ker (dΨ : X →ₗ[ℝ] ℝ)).subtypeL‖` with the
   minimal dual residual `‖dJ - lagrangeMultiplier dJ dΨ • dΨ‖`, together with its smooth
   functional and bounded-linear-sphere specializations `Ψ(u) = (1 / 2) * ‖T u‖ ^ 2`.
2. **Hilbert $T$-spheres, constrained paths, and minimax levels (`Variational.linearSphere`,
   `Variational.spherePaths`, `Variational.augSpherePaths`, `Variational.spherePathsTo`,
   `Variational.augSpherePathsTo`, `Variational.sphereMountainPassLevel`,
   `Variational.augSphereMountainPassLevel`, `Variational.isClosed_augSpherePaths`)**: constrained
   path spaces on `linearSphere T a` and `linearSphere T a × ℝ`, path lifting
   `Variational.liftSpherePath`, closedness in `C(Set.Icc (0 : ℝ) 1, X × ℝ)`, and minimax level
   bounds.
3. **Quantitative augmented Ekeland deformation and Palais--Smale sequences
   (`Variational.exists_approx_critical_augSphere_at`,
   `Variational.exists_approx_critical_augSphere`,
   `Variational.exists_approx_critical_augSphere_of_spherePath`,
   `Variational.exists_ps_seq_augSphere_of_seq`, `Variational.exists_ps_seq_augSphere`,
   `Variational.exists_ps_seq_augSphereTo`, `Variational.exists_ps_seq_augSphere_of_paths`)**:
   Jeanjean--Chen--Tang augmented minimax deformation via `TauCeti.ekeland_on_isClosed`, tangent
   projection `z ↦ z - (⟪T v, T z⟫_ℝ / a ^ 2) • v`, radial sphere retraction, and fixed- and
   variable-endpoint Palais--Smale sequence extraction with `s n → 0`.
4. **Finite-dimensional Euclidean sphere non-vacuity witnesses
   (`Variational.unitCircleWitness_lagrangeMultiplier`,
   `Variational.unitCircleWitness_augSpherePaths_nonempty`,
   `Variational.unitCircleWitness_ps_seq`)**: concrete verification of Willem's multiplier identity,
   path nonemptiness, and augmented mountain-pass Palais--Smale extraction on `S¹ ⊂ ℝ²`.

## Main declarations
* `Variational.lagrangeMultiplier`, `Variational.norm_ker_subtypeL_le_norm_sub_smul`,
  `Variational.norm_sub_lagrangeMultiplier_smul_eq`,
  `Variational.norm_sub_lagrangeMultiplier_smul_le`,
  `Variational.exists_norm_fderiv_sub_smul_eq_ker`, `Variational.hasFDerivAt_half_norm_sq_comp`,
  `Variational.fderiv_half_norm_sq_comp_ne_zero`, `Variational.ker_fderiv_half_norm_sq_comp`,
  `Variational.exists_norm_fderiv_sub_smul_eq_ker_comp`.
* `Variational.linearSphere`, `Variational.spherePaths`, `Variational.augSpherePaths`,
  `Variational.spherePathsTo`, `Variational.augSpherePathsTo`, `Variational.liftSpherePath`,
  `Variational.isClosed_augSpherePaths`, `Variational.sphereMountainPassLevel`,
  `Variational.augSphereMountainPassLevel`, `Variational.sphereMountainPassLevelTo`,
  `Variational.augSphereMountainPassLevelTo`.
* `Variational.exists_approx_critical_augSphere_at`, `Variational.exists_approx_critical_augSphere`,
  `Variational.exists_approx_critical_augSphere_of_spherePath`,
  `Variational.exists_ps_seq_augSphere_of_seq`, `Variational.exists_ps_seq_augSphere`,
  `Variational.exists_ps_seq_augSphereTo`, `Variational.exists_ps_seq_augSphere_of_paths`.
* `Variational.unitCircleWitness_lagrangeMultiplier`,
  `Variational.unitCircleWitness_augSpherePaths_nonempty`,
  `Variational.unitCircleWitness_ps_seq`.
## References
* Claudianor O. Alves, Rui Ding, Chao Ji, *Existence and multiplicity of normalized
  solutions for the generalized Kadomtsev-Petviashvili equation in $\mathbb{R}^2$*,
  arXiv:2506.04967 (2025) (CC BY 4.0). -/
public section
open Filter Set TauCeti Topology
open scoped ContDiff RealInnerProductSpace
namespace Variational
/-! ### Hilbert constraint Lagrange multiplier and tangent derivative norm -/
section LagrangeMultiplier
section NormedKer

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The norm of the restriction of `dJ : X →L[ℝ] ℝ` to `LinearMap.ker (dΨ : X →ₗ[ℝ] ℝ)` is
bounded above by `‖dJ - lam • dΨ‖` for every scalar `lam : ℝ`. -/
theorem norm_ker_subtypeL_le_norm_sub_smul (dJ dΨ : X →L[ℝ] ℝ) (lam : ℝ) :
    ‖dJ.comp (LinearMap.ker (dΨ : X →ₗ[ℝ] ℝ)).subtypeL‖ ≤ ‖dJ - lam • dΨ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  have hv : dΨ v.val = 0 := LinearMap.mem_ker.mp v.property
  calc
    ‖(dJ.comp (LinearMap.ker (dΨ : X →ₗ[ℝ] ℝ)).subtypeL) v‖ = ‖(dJ - lam • dΨ) v.val‖ := by
      simp [ContinuousLinearMap.comp_apply, hv]
    _ ≤ ‖dJ - lam • dΨ‖ * ‖v.val‖ := (dJ - lam • dΨ).le_opNorm v.val
    _ = ‖dJ - lam • dΨ‖ * ‖v‖ := rfl

end NormedKer

section HilbertMultiplier

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- The Hilbert-space Lagrange multiplier `dJ z₀ / ‖z₀‖ ^ 2` where
`z₀ = (InnerProductSpace.toDual ℝ X).symm dΨ` is the Riesz representer of `dΨ`. -/
noncomputable def lagrangeMultiplier (dJ dΨ : X →L[ℝ] ℝ) : ℝ :=
  let z₀ := (InnerProductSpace.toDual ℝ X).symm dΨ
  dJ z₀ / ‖z₀‖ ^ 2

/-- Definitional equality expanding `Variational.lagrangeMultiplier`. -/
theorem lagrangeMultiplier_def (dJ dΨ : X →L[ℝ] ℝ) :
    lagrangeMultiplier dJ dΨ =
      dJ ((InnerProductSpace.toDual ℝ X).symm dΨ) /
        ‖(InnerProductSpace.toDual ℝ X).symm dΨ‖ ^ 2 := by rfl

/-- When the objective differential vanishes, `Variational.lagrangeMultiplier` is `0`. -/
@[simp, grind =] theorem lagrangeMultiplier_zero_left (dΨ : X →L[ℝ] ℝ) :
    lagrangeMultiplier (0 : X →L[ℝ] ℝ) dΨ = 0 := by
  simp [lagrangeMultiplier_def]

/-- When the constraint differential vanishes, `Variational.lagrangeMultiplier` defaults to `0`. -/
@[simp, grind =] theorem lagrangeMultiplier_zero_right (dJ : X →L[ℝ] ℝ) :
    lagrangeMultiplier dJ (0 : X →L[ℝ] ℝ) = 0 := by
  simp [lagrangeMultiplier_def]

/-- Inner-product representation of `Variational.lagrangeMultiplier` in terms of Riesz
representers. -/
theorem lagrangeMultiplier_eq_inner (dJ dΨ : X →L[ℝ] ℝ) :
    lagrangeMultiplier dJ dΨ =
      ⟪(InnerProductSpace.toDual ℝ X).symm dΨ, (InnerProductSpace.toDual ℝ X).symm dJ⟫ /
        ‖(InnerProductSpace.toDual ℝ X).symm dΨ‖ ^ 2 := by
  rw [lagrangeMultiplier_def, real_inner_comm, InnerProductSpace.toDual_symm_apply]

/-- **Willem's tangent derivative norm identity.** For continuous linear functionals
`dJ, dΨ : X →L[ℝ] ℝ` on a real Hilbert space `X` with `dΨ ≠ 0`, the dual distance
`‖dJ - lagrangeMultiplier dJ dΨ • dΨ‖` equals the operator norm of `dJ` restricted to
`LinearMap.ker (dΨ : X →ₗ[ℝ] ℝ)`. -/
theorem norm_sub_lagrangeMultiplier_smul_eq {dJ dΨ : X →L[ℝ] ℝ} (hdΨ : dΨ ≠ 0) :
    ‖dJ - lagrangeMultiplier dJ dΨ • dΨ‖ =
      ‖dJ.comp (LinearMap.ker (dΨ : X →ₗ[ℝ] ℝ)).subtypeL‖ := by
  refine le_antisymm ?_ (norm_ker_subtypeL_le_norm_sub_smul dJ dΨ (lagrangeMultiplier dJ dΨ))
  let z₀ : X := (InnerProductSpace.toDual ℝ X).symm dΨ
  have hz₀_ne : z₀ ≠ 0 := fun h0 ↦
    hdΨ (by simpa [z₀] using congrArg (InnerProductSpace.toDual ℝ X) h0)
  have hz₀_sq_pos : 0 < ‖z₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz₀_ne)
  have hdΨ_z₀ : dΨ z₀ = ‖z₀‖ ^ 2 := by
    change dΨ ((InnerProductSpace.toDual ℝ X).symm dΨ) = _
    rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := X) (x := z₀) (y := dΨ)]
    exact real_inner_self_eq_norm_sq z₀
  refine ContinuousLinearMap.opNorm_le_bound _ (ContinuousLinearMap.opNorm_nonneg _) fun h ↦ ?_
  let c : ℝ := dΨ h / ‖z₀‖ ^ 2
  let h_tan : X := h - c • z₀
  have h_tan_mem : h_tan ∈ LinearMap.ker (dΨ : X →ₗ[ℝ] ℝ) := by
    rw [LinearMap.mem_ker]
    change dΨ (h - c • z₀) = 0
    rw [map_sub, map_smul, smul_eq_mul, hdΨ_z₀]
    dsimp [c]; field_simp [hz₀_sq_pos.ne']; ring
  have h_orth : ⟪h_tan, c • z₀⟫ = 0 := by
    rw [inner_smul_right, real_inner_comm]
    have hinner : ⟪z₀, h_tan⟫ = 0 := by
      change ⟪(InnerProductSpace.toDual ℝ X).symm dΨ, h_tan⟫ = 0
      rw [InnerProductSpace.toDual_symm_apply]; exact LinearMap.mem_ker.mp h_tan_mem
    rw [hinner, mul_zero]
  have h_pyth : ‖h‖ ^ 2 = ‖h_tan‖ ^ 2 + ‖c • z₀‖ ^ 2 := by
    conv_lhs => rw [show h = h_tan + c • z₀ by simp [h_tan]]
    rw [norm_add_sq_real, h_orth, mul_zero, add_zero]
  have h_tan_norm : ‖h_tan‖ ≤ ‖h‖ := by
    have hsq : ‖h_tan‖ ^ 2 ≤ ‖h‖ ^ 2 := by linarith [sq_nonneg ‖c • z₀‖]
    nlinarith [norm_nonneg h_tan, norm_nonneg h]
  have h_eval : (dJ - lagrangeMultiplier dJ dΨ • dΨ) h =
      (dJ.comp (LinearMap.ker (dΨ : X →ₗ[ℝ] ℝ)).subtypeL) ⟨h_tan, h_tan_mem⟩ := by
    simp only [sub_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      Submodule.coe_subtypeL, Submodule.coe_subtype, lagrangeMultiplier_def, h_tan, map_sub,
      map_smul]
    change dJ h - (dJ z₀ / ‖z₀‖ ^ 2) * dΨ h = dJ h - c * dJ z₀
    dsimp [c]; ring
  calc
    ‖(dJ - lagrangeMultiplier dJ dΨ • dΨ) h‖
        = ‖(dJ.comp (LinearMap.ker (dΨ : X →ₗ[ℝ] ℝ)).subtypeL) ⟨h_tan, h_tan_mem⟩‖ := by rw [h_eval]
    _ ≤ ‖dJ.comp (LinearMap.ker (dΨ : X →ₗ[ℝ] ℝ)).subtypeL‖ *
          ‖(⟨h_tan, h_tan_mem⟩ : LinearMap.ker (dΨ : X →ₗ[ℝ] ℝ))‖ :=
        (dJ.comp (LinearMap.ker (dΨ : X →ₗ[ℝ] ℝ)).subtypeL).le_opNorm _
    _ ≤ ‖dJ.comp (LinearMap.ker (dΨ : X →ₗ[ℝ] ℝ)).subtypeL‖ * ‖h‖ :=
        mul_le_mul_of_nonneg_left h_tan_norm (ContinuousLinearMap.opNorm_nonneg _)

/-- `Variational.lagrangeMultiplier dJ dΨ` minimizes `lam ↦ ‖dJ - lam • dΨ‖` over `ℝ`. -/
theorem norm_sub_lagrangeMultiplier_smul_le {dJ dΨ : X →L[ℝ] ℝ} (hdΨ : dΨ ≠ 0) (lam : ℝ) :
    ‖dJ - lagrangeMultiplier dJ dΨ • dΨ‖ ≤ ‖dJ - lam • dΨ‖ :=
  (norm_sub_lagrangeMultiplier_smul_eq hdΨ).trans_le (norm_ker_subtypeL_le_norm_sub_smul dJ dΨ lam)

/-- Smooth functional corollary of `Variational.norm_sub_lagrangeMultiplier_smul_eq`: at any
point `u`
where `J` and `Ψ` are Fréchet differentiable with `dΨ ≠ 0`, there exists `lam : ℝ` such that
`‖fderiv ℝ J u - lam • fderiv ℝ Ψ u‖` equals the tangent derivative norm on
`LinearMap.ker (fderiv ℝ Ψ u : X →ₗ[ℝ] ℝ)`. -/
theorem exists_norm_fderiv_sub_smul_eq_ker {J Ψ : X → ℝ} {dJ dΨ : X →L[ℝ] ℝ} {u : X}
    (hJ : HasFDerivAt J dJ u) (hΨ : HasFDerivAt Ψ dΨ u) (hdΨ : dΨ ≠ 0) :
    ∃ lam : ℝ, ‖fderiv ℝ J u - lam • fderiv ℝ Ψ u‖ =
      ‖(fderiv ℝ J u).comp (LinearMap.ker (fderiv ℝ Ψ u : X →ₗ[ℝ] ℝ)).subtypeL‖ := by
  rw [hJ.fderiv, hΨ.fderiv]
  exact ⟨lagrangeMultiplier dJ dΨ, norm_sub_lagrangeMultiplier_smul_eq hdΨ⟩

end HilbertMultiplier

section LinearSphereDeriv

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For a bounded linear map `T : X →L[ℝ] H`, the quadratic constraint `Ψ(u) = (1 / 2) * ‖T u‖ ^ 2`
has Fréchet derivative `(InnerProductSpace.toDual ℝ H (T u)).comp T` at every `u : X`. -/
theorem hasFDerivAt_half_norm_sq_comp (T : X →L[ℝ] H) (u : X) :
    HasFDerivAt (fun x ↦ (1 / 2 : ℝ) * ‖T x‖ ^ 2)
      ((InnerProductSpace.toDual ℝ H (T u) : H →L[ℝ] ℝ).comp T) u := by
  have hconst := (T.hasFDerivAt (x := u).norm_sq).const_mul (1 / 2 : ℝ)
  have heq : (1 / 2 : ℝ) • (2 • (innerSL ℝ (T u)).comp T) =
      (InnerProductSpace.toDual ℝ H (T u) : H →L[ℝ] ℝ).comp T := by
    ext h
    simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, innerSL_apply_apply,
      InnerProductSpace.toDual_apply_apply]
    ring
  rwa [heq] at hconst

/-- The Fréchet derivative of `x ↦ (1 / 2) * ‖T x‖ ^ 2` at `u` equals
`(InnerProductSpace.toDual ℝ H (T u)).comp T`. -/
theorem fderiv_half_norm_sq_comp (T : X →L[ℝ] H) (u : X) :
    fderiv ℝ (fun x ↦ (1 / 2 : ℝ) * ‖T x‖ ^ 2) u =
      (InnerProductSpace.toDual ℝ H (T u) : H →L[ℝ] ℝ).comp T :=
  (hasFDerivAt_half_norm_sq_comp T u).fderiv

/-- Whenever `T u ≠ 0`, the Fréchet derivative of `x ↦ (1 / 2) * ‖T x‖ ^ 2` at `u` is nonzero. -/
theorem fderiv_half_norm_sq_comp_ne_zero {T : X →L[ℝ] H} {u : X} (hu : T u ≠ 0) :
    fderiv ℝ (fun x ↦ (1 / 2 : ℝ) * ‖T x‖ ^ 2) u ≠ 0 := by
  rw [fderiv_half_norm_sq_comp]
  intro h0
  have hev := DFunLike.congr_fun h0 u
  simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
    real_inner_self_eq_norm_sq, zero_apply] at hev
  exact (sq_pos_of_pos (norm_pos_iff.mpr hu)).ne' hev

/-- Kernel identification for the quadratic constraint `x ↦ (1 / 2) * ‖T x‖ ^ 2`. -/
theorem ker_fderiv_half_norm_sq_comp (T : X →L[ℝ] H) (u : X) :
    LinearMap.ker (fderiv ℝ (fun x ↦ (1 / 2 : ℝ) * ‖T x‖ ^ 2) u : X →ₗ[ℝ] ℝ) =
      LinearMap.ker (((InnerProductSpace.toDual ℝ H (T u) : H →L[ℝ] ℝ).comp T) : X →ₗ[ℝ] ℝ) := by
  rw [fderiv_half_norm_sq_comp]

end LinearSphereDeriv

section LinearSphereMultiplier

variable {X H : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Bounded-linear-sphere Lagrange multiplier equality: if `HasFDerivAt J dJ u` and `T u ≠ 0`,
there exists `lam : ℝ` such that `‖fderiv ℝ J u - lam • ((toDual ℝ H (T u)).comp T)‖` equals the
tangent derivative norm on `LinearMap.ker (((toDual ℝ H (T u)).comp T) : X →ₗ[ℝ] ℝ)`. -/
theorem exists_norm_fderiv_sub_smul_eq_ker_comp {J : X → ℝ} {dJ : X →L[ℝ] ℝ} {T : X →L[ℝ] H}
    {u : X} (hJ : HasFDerivAt J dJ u) (hu : T u ≠ 0) :
    ∃ lam : ℝ,
      ‖fderiv ℝ J u - lam • ((InnerProductSpace.toDual ℝ H (T u) : H →L[ℝ] ℝ).comp T)‖ =
        ‖(fderiv ℝ J u).comp
          (LinearMap.ker
            (((InnerProductSpace.toDual ℝ H (T u) : H →L[ℝ] ℝ).comp T) : X →ₗ[ℝ] ℝ)).subtypeL‖ := by
  obtain ⟨lam, hlam⟩ := exists_norm_fderiv_sub_smul_eq_ker hJ (hasFDerivAt_half_norm_sq_comp T u)
    (by rw [← fderiv_half_norm_sq_comp T u]; exact fderiv_half_norm_sq_comp_ne_zero hu)
  rw [fderiv_half_norm_sq_comp] at hlam
  exact ⟨lam, hlam⟩

end LinearSphereMultiplier

end LagrangeMultiplier

/-! ### Hilbert $T$-spheres, constrained paths, and minimax levels -/

section SpherePaths

section PathLift

variable {X : Type*} [TopologicalSpace X]

/-- Lift of a continuous sphere path `η : C(Set.Icc (0 : ℝ) 1, X)` to `t ↦ (η t, 0)`. -/
def liftSpherePath (η : C(Icc (0 : ℝ) 1, X)) : C(Icc (0 : ℝ) 1, X × ℝ) where
  toFun t := (η t, 0)
  continuous_toFun := η.continuous.prodMk continuous_const

/-- Definitional equality expanding `Variational.liftSpherePath`. -/
theorem liftSpherePath_def (η : C(Icc (0 : ℝ) 1, X)) :
    liftSpherePath η = ⟨fun t ↦ (η t, 0), η.continuous.prodMk continuous_const⟩ := by rfl

/-- Evaluation of `Variational.liftSpherePath`. -/
@[simp, grind =] theorem liftSpherePath_apply (η : C(Icc (0 : ℝ) 1, X)) (t : Icc (0 : ℝ) 1) :
    liftSpherePath η t = (η t, 0) := by rfl

end PathLift

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The Hilbert $T$-sphere `{u : X | ‖T u‖ = a}` associated with `T : X →L[ℝ] H` and radius `a`. -/
def linearSphere (T : X →L[ℝ] H) (a : ℝ) : Set X := {u : X | ‖T u‖ = a}

theorem linearSphere_def (T : X →L[ℝ] H) (a : ℝ) :
    linearSphere T a = {u : X | ‖T u‖ = a} := by rfl

@[simp, grind =] theorem mem_linearSphere_iff {T : X →L[ℝ] H} {a : ℝ} {u : X} :
    u ∈ linearSphere T a ↔ ‖T u‖ = a := Iff.rfl

/-- Every $T$-sphere `Variational.linearSphere T a` is closed in `X`. -/
theorem isClosed_linearSphere (T : X →L[ℝ] H) (a : ℝ) : IsClosed (linearSphere T a) :=
  isClosed_eq T.continuous.norm continuous_const

/-- Continuous paths on `Set.Icc (0 : ℝ) 1` taking values in `linearSphere T a` with fixed
endpoints `u₀` and `u₁`. -/
def spherePaths (T : X →L[ℝ] H) (a : ℝ) (u₀ u₁ : X) : Set C(Icc (0 : ℝ) 1, X) :=
  {γ | (∀ t, ‖T (γ t)‖ = a) ∧ γ ⟨0, by simp⟩ = u₀ ∧ γ ⟨1, by simp⟩ = u₁}

theorem spherePaths_def (T : X →L[ℝ] H) (a : ℝ) (u₀ u₁ : X) : spherePaths T a u₀ u₁ =
    {γ : C(Icc (0 : ℝ) 1, X) | (∀ t, ‖T (γ t)‖ = a) ∧ γ ⟨0, by simp⟩ = u₀ ∧ γ ⟨1, by simp⟩ = u₁} :=
  by rfl

@[simp, grind =] theorem mem_spherePaths_iff {T : X →L[ℝ] H} {a : ℝ} {u₀ u₁ : X}
    {γ : C(Icc (0 : ℝ) 1, X)} :
    γ ∈ spherePaths T a u₀ u₁ ↔
      (∀ t, ‖T (γ t)‖ = a) ∧ γ ⟨0, by simp⟩ = u₀ ∧ γ ⟨1, by simp⟩ = u₁ := Iff.rfl

private lemma isClosed_Icc_paths {Y : Type*} [TopologicalSpace Y] [T2Space Y] {p : Y → ℝ}
    (hp : Continuous p) (a : ℝ) (y₀ y₁ : Y) :
    IsClosed {γ : C(Icc (0 : ℝ) 1, Y) | (∀ t, p (γ t) = a) ∧
      γ ⟨0, by simp⟩ = y₀ ∧ γ ⟨1, by simp⟩ = y₁} := by
  have h1 : IsClosed {γ : C(Icc (0 : ℝ) 1, Y) | ∀ t, p (γ t) = a} := by
    rw [show {γ : C(Icc (0 : ℝ) 1, Y) | ∀ t, p (γ t) = a} =
        ⋂ t : Icc (0 : ℝ) 1, {γ : C(Icc (0 : ℝ) 1, Y) | p (γ t) = a} by ext γ; simp]
    exact isClosed_iInter fun t ↦ isClosed_eq (hp.comp (continuous_eval_const t)) continuous_const
  exact h1.inter ((isClosed_eq (continuous_eval_const _) continuous_const).inter
    (isClosed_eq (continuous_eval_const _) continuous_const))

/-- `Variational.spherePaths T a u₀ u₁` is closed in `C(Set.Icc (0 : ℝ) 1, X)`. -/
theorem isClosed_spherePaths (T : X →L[ℝ] H) (a : ℝ) (u₀ u₁ : X) :
    IsClosed (spherePaths T a u₀ u₁) :=
  isClosed_Icc_paths T.continuous.norm a u₀ u₁

/-- Scaling-augmented continuous paths on `Set.Icc (0 : ℝ) 1` in `X × ℝ` remaining in
`linearSphere T a × ℝ` with fixed endpoints `(u₀, 0)` and `(u₁, 0)`. -/
def augSpherePaths (T : X →L[ℝ] H) (a : ℝ) (u₀ u₁ : X) : Set C(Icc (0 : ℝ) 1, X × ℝ) :=
  {γ | (∀ t, ‖T (γ t).1‖ = a) ∧ γ ⟨0, by simp⟩ = (u₀, 0) ∧ γ ⟨1, by simp⟩ = (u₁, 0)}

theorem augSpherePaths_def (T : X →L[ℝ] H) (a : ℝ) (u₀ u₁ : X) : augSpherePaths T a u₀ u₁ =
    {γ : C(Icc (0 : ℝ) 1, X × ℝ) |
      (∀ t, ‖T (γ t).1‖ = a) ∧ γ ⟨0, by simp⟩ = (u₀, 0) ∧ γ ⟨1, by simp⟩ = (u₁, 0)} := by rfl

@[simp, grind =] theorem mem_augSpherePaths_iff {T : X →L[ℝ] H} {a : ℝ} {u₀ u₁ : X}
    {γ : C(Icc (0 : ℝ) 1, X × ℝ)} :
    γ ∈ augSpherePaths T a u₀ u₁ ↔
      (∀ t, ‖T (γ t).1‖ = a) ∧ γ ⟨0, by simp⟩ = (u₀, 0) ∧ γ ⟨1, by simp⟩ = (u₁, 0) := Iff.rfl

/-- `Variational.augSpherePaths T a u₀ u₁` is closed in `C(Set.Icc (0 : ℝ) 1, X × ℝ)`. -/
theorem isClosed_augSpherePaths (T : X →L[ℝ] H) (a : ℝ) (u₀ u₁ : X) :
    IsClosed (augSpherePaths T a u₀ u₁) :=
  isClosed_Icc_paths (T.continuous.norm.comp continuous_fst) a (u₀, 0) (u₁, 0)

/-- Sphere paths starting at `u₀` and ending in a target subset `U₁ : Set X`. -/
def spherePathsTo (T : X →L[ℝ] H) (a : ℝ) (u₀ : X) (U₁ : Set X) : Set C(Icc (0 : ℝ) 1, X) :=
  {γ | (∀ t, ‖T (γ t)‖ = a) ∧ γ ⟨0, by simp⟩ = u₀ ∧ γ ⟨1, by simp⟩ ∈ U₁}

theorem spherePathsTo_def (T : X →L[ℝ] H) (a : ℝ) (u₀ : X) (U₁ : Set X) :
    spherePathsTo T a u₀ U₁ = {γ : C(Icc (0 : ℝ) 1, X) |
      (∀ t, ‖T (γ t)‖ = a) ∧ γ ⟨0, by simp⟩ = u₀ ∧ γ ⟨1, by simp⟩ ∈ U₁} := by rfl

@[simp, grind =] theorem mem_spherePathsTo_iff {T : X →L[ℝ] H} {a : ℝ} {u₀ : X} {U₁ : Set X}
    {γ : C(Icc (0 : ℝ) 1, X)} : γ ∈ spherePathsTo T a u₀ U₁ ↔
      (∀ t, ‖T (γ t)‖ = a) ∧ γ ⟨0, by simp⟩ = u₀ ∧ γ ⟨1, by simp⟩ ∈ U₁ := Iff.rfl

/-- Augmented sphere paths starting at `(u₀, 0)` and ending in `U₁ × {0}`. -/
def augSpherePathsTo (T : X →L[ℝ] H) (a : ℝ) (u₀ : X) (U₁ : Set X) :
    Set C(Icc (0 : ℝ) 1, X × ℝ) :=
  {γ | (∀ t, ‖T (γ t).1‖ = a) ∧ γ ⟨0, by simp⟩ = (u₀, 0) ∧
    (γ ⟨1, by simp⟩).1 ∈ U₁ ∧ (γ ⟨1, by simp⟩).2 = 0}

theorem augSpherePathsTo_def (T : X →L[ℝ] H) (a : ℝ) (u₀ : X) (U₁ : Set X) :
    augSpherePathsTo T a u₀ U₁ = {γ : C(Icc (0 : ℝ) 1, X × ℝ) | (∀ t, ‖T (γ t).1‖ = a) ∧
      γ ⟨0, by simp⟩ = (u₀, 0) ∧ (γ ⟨1, by simp⟩).1 ∈ U₁ ∧ (γ ⟨1, by simp⟩).2 = 0} := by rfl

@[simp, grind =] theorem mem_augSpherePathsTo_iff {T : X →L[ℝ] H} {a : ℝ} {u₀ : X} {U₁ : Set X}
    {γ : C(Icc (0 : ℝ) 1, X × ℝ)} : γ ∈ augSpherePathsTo T a u₀ U₁ ↔ (∀ t, ‖T (γ t).1‖ = a) ∧
      γ ⟨0, by simp⟩ = (u₀, 0) ∧ (γ ⟨1, by simp⟩).1 ∈ U₁ ∧ (γ ⟨1, by simp⟩).2 = 0 := Iff.rfl

/-- Lifting a member of `Variational.spherePaths` yields a member of
`Variational.augSpherePaths`. -/
theorem liftSpherePath_mem_augSpherePaths {T : X →L[ℝ] H} {a : ℝ} {u₀ u₁ : X}
    {η : C(Icc (0 : ℝ) 1, X)} (hη : η ∈ spherePaths T a u₀ u₁) :
    liftSpherePath η ∈ augSpherePaths T a u₀ u₁ := by
  rw [mem_spherePaths_iff] at hη; exact ⟨hη.1, Prod.ext hη.2.1 rfl, Prod.ext hη.2.2 rfl⟩

/-- Lifting a member of `Variational.spherePathsTo` yields a member of
`Variational.augSpherePathsTo`. -/
theorem liftSpherePath_mem_augSpherePathsTo {T : X →L[ℝ] H} {a : ℝ} {u₀ : X} {U₁ : Set X}
    {η : C(Icc (0 : ℝ) 1, X)} (hη : η ∈ spherePathsTo T a u₀ U₁) :
    liftSpherePath η ∈ augSpherePathsTo T a u₀ U₁ := by
  rw [mem_spherePathsTo_iff] at hη; exact ⟨hη.1, Prod.ext hη.2.1 rfl, hη.2.2, rfl⟩

/-- Fixed-endpoint minimax level of `J : X → ℝ` over `Variational.spherePaths T a u₀ u₁`. -/
noncomputable def sphereMountainPassLevel (T : X →L[ℝ] H) (a : ℝ) (u₀ u₁ : X) (J : X → ℝ) : ℝ :=
  sInf {s | ∃ γ ∈ spherePaths T a u₀ u₁, s = ⨆ t, J (γ t)}

theorem sphereMountainPassLevel_def (T : X →L[ℝ] H) (a : ℝ) (u₀ u₁ : X) (J : X → ℝ) :
    sphereMountainPassLevel T a u₀ u₁ J =
      sInf {s | ∃ γ ∈ spherePaths T a u₀ u₁, s = ⨆ t, J (γ t)} := by rfl

/-- Fixed-endpoint minimax level of `J_tilde : X × ℝ → ℝ` over
`Variational.augSpherePaths T a u₀ u₁`. -/
noncomputable def augSphereMountainPassLevel (T : X →L[ℝ] H) (a : ℝ) (u₀ u₁ : X)
    (J_tilde : X × ℝ → ℝ) : ℝ :=
  sInf {s | ∃ γ ∈ augSpherePaths T a u₀ u₁, s = ⨆ t, J_tilde (γ t)}

theorem augSphereMountainPassLevel_def (T : X →L[ℝ] H) (a : ℝ) (u₀ u₁ : X) (J_tilde : X × ℝ → ℝ) :
    augSphereMountainPassLevel T a u₀ u₁ J_tilde =
      sInf {s | ∃ γ ∈ augSpherePaths T a u₀ u₁, s = ⨆ t, J_tilde (γ t)} := by rfl

/-- Variable-right-endpoint minimax level of `J : X → ℝ` over `Variational.spherePathsTo`. -/
noncomputable def sphereMountainPassLevelTo (T : X →L[ℝ] H) (a : ℝ) (u₀ : X) (U₁ : Set X)
    (J : X → ℝ) : ℝ :=
  sInf {s | ∃ γ ∈ spherePathsTo T a u₀ U₁, s = ⨆ t, J (γ t)}

theorem sphereMountainPassLevelTo_def (T : X →L[ℝ] H) (a : ℝ) (u₀ : X) (U₁ : Set X) (J : X → ℝ) :
    sphereMountainPassLevelTo T a u₀ U₁ J =
      sInf {s | ∃ γ ∈ spherePathsTo T a u₀ U₁, s = ⨆ t, J (γ t)} := by rfl

/-- Variable-right-endpoint minimax level of `J_tilde : X × ℝ → ℝ` over
`Variational.augSpherePathsTo`. -/
noncomputable def augSphereMountainPassLevelTo (T : X →L[ℝ] H) (a : ℝ) (u₀ : X) (U₁ : Set X)
    (J_tilde : X × ℝ → ℝ) : ℝ :=
  sInf {s | ∃ γ ∈ augSpherePathsTo T a u₀ U₁, s = ⨆ t, J_tilde (γ t)}

theorem augSphereMountainPassLevelTo_def (T : X →L[ℝ] H) (a : ℝ) (u₀ : X) (U₁ : Set X)
    (J_tilde : X × ℝ → ℝ) :
    augSphereMountainPassLevelTo T a u₀ U₁ J_tilde =
      sInf {s | ∃ γ ∈ augSpherePathsTo T a u₀ U₁, s = ⨆ t, J_tilde (γ t)} := by rfl

private lemma bddAbove_comp_Icc {Y : Type*} [TopologicalSpace Y] {φ : Y → ℝ}
    (hφ : Continuous φ) (γ : C(Icc (0 : ℝ) 1, Y)) : BddAbove (range fun t ↦ φ (γ t)) :=
  (isCompact_range (hφ.comp γ.continuous)).bddAbove

private lemma exists_max_on_Icc {Y : Type*} [TopologicalSpace Y] {φ : Y → ℝ}
    (hφ : Continuous φ) (γ : C(Icc (0 : ℝ) 1, Y)) : ∃ t, φ (γ t) = ⨆ r, φ (γ r) := by
  obtain ⟨t, -, ht⟩ :=
    isCompact_univ.exists_isMaxOn univ_nonempty (hφ.comp γ.continuous).continuousOn
  exact ⟨t, le_antisymm (le_ciSup (bddAbove_comp_Icc hφ γ) t) (ciSup_le fun s ↦ ht (mem_univ s))⟩

private lemma bddBelow_augSpherePaths {J_tilde : X × ℝ → ℝ} (hJ : Continuous J_tilde)
    (T : X →L[ℝ] H) (a : ℝ) (u₀ u₁ : X) :
    BddBelow ((fun γ : C(Icc (0 : ℝ) 1, X × ℝ) ↦ ⨆ t, J_tilde (γ t)) ''
      augSpherePaths T a u₀ u₁) := by
  refine ⟨J_tilde (u₀, 0), ?_⟩; rintro _ ⟨γ, hγ, rfl⟩
  rw [← (mem_augSpherePaths_iff.mp hγ).2.1]; exact le_ciSup (bddAbove_comp_Icc hJ γ) ⟨0, by simp⟩

/-- Every `γ ∈ augSpherePaths T a u₀ u₁` bounds `augSphereMountainPassLevel T a u₀ u₁ J_tilde`
from above when `J_tilde` is continuous. -/
theorem augSphereMountainPassLevel_le_iSup {J_tilde : X × ℝ → ℝ} (hJ : Continuous J_tilde)
    {T : X →L[ℝ] H} {a : ℝ} {u₀ u₁ : X} {γ : C(Icc (0 : ℝ) 1, X × ℝ)}
    (hγ : γ ∈ augSpherePaths T a u₀ u₁) :
    augSphereMountainPassLevel T a u₀ u₁ J_tilde ≤ ⨆ t, J_tilde (γ t) := by
  rw [augSphereMountainPassLevel_def,
    show {s | ∃ γ' ∈ augSpherePaths T a u₀ u₁, s = ⨆ t, J_tilde (γ' t)} =
      (fun γ' ↦ ⨆ t, J_tilde (γ' t)) '' augSpherePaths T a u₀ u₁ by ext s; aesop]
  exact csInf_le (bddBelow_augSpherePaths hJ T a u₀ u₁) (mem_image_of_mem _ hγ)

/-- When `(spherePaths T a u₀ u₁).Nonempty` and `J_tilde` is continuous,
`augSphereMountainPassLevel T a u₀ u₁ J_tilde` is at most the unaugmented level of
`x ↦ J_tilde (x, 0)`. -/
theorem augSphereMountainPassLevel_le_sphereMountainPassLevel {J_tilde : X × ℝ → ℝ}
    (hJ : Continuous J_tilde) {T : X →L[ℝ] H} {a : ℝ} {u₀ u₁ : X}
    (hne : (spherePaths T a u₀ u₁).Nonempty) :
    augSphereMountainPassLevel T a u₀ u₁ J_tilde ≤
      sphereMountainPassLevel T a u₀ u₁ (fun x ↦ J_tilde (x, 0)) := by
  rw [sphereMountainPassLevel_def]; obtain ⟨η₀, hη₀⟩ := hne
  refine le_csInf ⟨⨆ t, J_tilde (η₀ t, 0), η₀, hη₀, rfl⟩ ?_; rintro _ ⟨η, hη, rfl⟩
  simpa only [liftSpherePath_apply] using
    augSphereMountainPassLevel_le_iSup hJ (liftSpherePath_mem_augSpherePaths hη)

end SpherePaths

/-! ### Quantitative augmented Ekeland deformation and Palais--Smale sequences -/

section AugmentedDeformation

section AuxLemmas

private lemma exists_unit_fderiv_lt_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : E →L[ℝ] ℝ} {c : ℝ} (hc : 0 ≤ c) (hL : c < ‖L‖) : ∃ v : E, ‖v‖ ≤ 1 ∧ L v < -c := by
  obtain ⟨u, hu⟩ : ∃ u : E, c * ‖u‖ < ‖L u‖ := by
    by_contra! hle; exact hL.not_ge (ContinuousLinearMap.opNorm_le_bound L hc hle)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hu
  let u' : E := ‖u‖⁻¹ • u
  have hu'_norm : ‖u'‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu_pos), inv_mul_cancel₀ hu_pos.ne']
  have hu'_val : c < |L u'| := by
    rw [show |L u'| = ‖u‖⁻¹ * ‖L u‖ by
      rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hu_pos), Real.norm_eq_abs],
      lt_inv_mul_iff₀ hu_pos]; linarith
  by_cases hneg : L u' < 0
  · refine ⟨u', hu'_norm.le, ?_⟩; rw [abs_of_neg hneg] at hu'_val; linarith
  · push Not at hneg
    refine ⟨-u', by rw [norm_neg, hu'_norm], ?_⟩
    rw [abs_of_nonneg hneg] at hu'_val; rw [map_neg]; linarith

private lemma continuous_sum_finset {α β M : Type*} [TopologicalSpace α] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset β) {f : β → α → M}
    (hf : ∀ b ∈ s, Continuous (f b)) : Continuous fun a ↦ ∑ b ∈ s, f b a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert b s hbs ih =>
    simp_rw [Finset.sum_insert hbs]
    exact (hf b (Finset.mem_insert_self b s)).add (ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))

private lemma continuous_iSup_Icc {Y : Type*} [PseudoMetricSpace Y] {φ : Y → ℝ}
    (hφ : Continuous φ) : Continuous fun γ : C(Icc (0 : ℝ) 1, Y) ↦ ⨆ t, φ (γ t) := by
  rw [Metric.continuous_iff]; intro γ₀ ε hε
  choose δ hδ_pos hδ_spec using fun t : Icc (0 : ℝ) 1 ↦
    Metric.continuousAt_iff.mp hφ.continuousAt (ε / 3) (by positivity)
  obtain ⟨F, hF_cov⟩ := isCompact_univ.elim_finite_subcover
    (fun t ↦ {s : Icc (0 : ℝ) 1 | dist (γ₀ s) (γ₀ t) < δ t / 2})
    (fun t ↦ isOpen_lt (γ₀.continuous.dist continuous_const) continuous_const)
    fun t _ ↦ mem_iUnion.mpr ⟨t, by simpa using half_pos (hδ_pos t)⟩
  have hF_ne : F.Nonempty := by
    obtain ⟨t, htF, -⟩ := mem_iUnion₂.mp (hF_cov (mem_univ ⟨0, by simp⟩)); exact ⟨t, htF⟩
  refine ⟨F.inf' hF_ne (fun t ↦ δ t / 2),
    (Finset.lt_inf'_iff hF_ne).mpr fun t _ ↦ half_pos (hδ_pos t), fun γ hγ_dist ↦ ?_⟩
  have hclose (s : Icc (0 : ℝ) 1) : |φ (γ s) - φ (γ₀ s)| ≤ 2 * (ε / 3) := by
    obtain ⟨t, htF, hsU⟩ := mem_iUnion₂.mp (hF_cov (mem_univ s))
    have hd₀ : dist (γ₀ s) (γ₀ t) < δ t / 2 := hsU
    have hd₁ : dist (γ s) (γ₀ t) < δ t := calc
      dist (γ s) (γ₀ t) ≤ dist (γ s) (γ₀ s) + dist (γ₀ s) (γ₀ t) := dist_triangle _ _ _
      _ ≤ dist γ γ₀ + dist (γ₀ s) (γ₀ t) := add_le_add (ContinuousMap.dist_apply_le_dist s) le_rfl
      _ < F.inf' hF_ne (fun t ↦ δ t / 2) + δ t / 2 := add_lt_add hγ_dist hd₀
      _ ≤ δ t := (add_le_add (Finset.inf'_le _ htF) le_rfl).trans_eq (add_halves (δ t))
    have h₁ := hδ_spec t hd₁; have h₂ := hδ_spec t (hd₀.trans (half_lt_self (hδ_pos t)))
    rw [Real.dist_eq] at h₁ h₂
    linarith [abs_sub_le (φ (γ s)) (φ (γ₀ t)) (φ (γ₀ s)), abs_sub_comm (φ (γ₀ t)) (φ (γ₀ s))]
  have hle₁ : (⨆ s, φ (γ s)) ≤ (⨆ s, φ (γ₀ s)) + 2 * (ε / 3) :=
    ciSup_le fun s ↦ by linarith [(abs_le.mp (hclose s)).2, le_ciSup (bddAbove_comp_Icc hφ γ₀) s]
  have hle₂ : (⨆ s, φ (γ₀ s)) ≤ (⨆ s, φ (γ s)) + 2 * (ε / 3) :=
    ciSup_le fun s ↦ by linarith [(abs_le.mp (hclose s)).1, le_ciSup (bddAbove_comp_Icc hφ γ) s]
  rw [Real.dist_eq]; exact abs_lt.mpr ⟨by linarith, by linarith⟩

private lemma exists_sub_eq_fderiv_mvt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} (hφ : Differentiable ℝ φ) (x y : E) :
    ∃ θ ∈ Ioo (0 : ℝ) 1, φ y - φ x = fderiv ℝ φ ((1 - θ) • x + θ • y) (y - x) := by
  let f : ℝ → ℝ := fun θ ↦ φ ((1 - θ) • x + θ • y)
  let f' : ℝ → ℝ := fun θ ↦ fderiv ℝ φ ((1 - θ) • x + θ • y) (y - x)
  have hf_deriv (θ : ℝ) : HasDerivAt f (f' θ) θ := by
    have hline : HasDerivAt (fun r : ℝ ↦ (1 - r) • x + r • y) (y - x) θ := by
      have h1 : HasDerivAt (fun r : ℝ ↦ (1 - r) • x) ((0 - 1 : ℝ) • x) θ :=
        ((hasDerivAt_const θ (1 : ℝ)).sub (hasDerivAt_id θ)).smul_const x
      have h2 : HasDerivAt (fun r : ℝ ↦ r • y) ((1 : ℝ) • y) θ := (hasDerivAt_id θ).smul_const y
      convert h1.add h2 using 1; simp only [zero_sub, neg_one_smul, one_smul]; abel
    exact (hφ _).hasFDerivAt.comp_hasDerivAt θ hline
  obtain ⟨θ, hθ, hslope⟩ := exists_hasDerivAt_eq_slope f f' zero_lt_one
    (fun r _ ↦ (hf_deriv r).continuousAt.continuousWithinAt) (fun r _ ↦ hf_deriv r)
  rw [sub_zero, div_one] at hslope; exact ⟨θ, hθ, by simpa [f, f'] using hslope.symm⟩

private lemma fderiv_fst_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (J_tilde : X × ℝ → ℝ) (hJ : Differentiable ℝ J_tilde) (v : X) (s : ℝ) (w : X) :
    fderiv ℝ (fun x ↦ J_tilde (x, s)) v w = fderiv ℝ J_tilde (v, s) (w, 0) := by
  have hcomp : HasFDerivAt (fun x ↦ (x, s)) ((ContinuousLinearMap.id ℝ X).prod 0) v :=
    (hasFDerivAt_id v).prodMk (hasFDerivAt_const s v)
  have htot := (hJ (v, s)).hasFDerivAt.comp v hcomp
  change fderiv ℝ (J_tilde ∘ fun x ↦ (x, s)) v w = _; rw [htot.fderiv]; simp

private lemma deriv_snd_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (J_tilde : X × ℝ → ℝ) (hJ : Differentiable ℝ J_tilde) (v : X) (s : ℝ) :
    deriv (fun r ↦ J_tilde (v, r)) s = fderiv ℝ J_tilde (v, s) (0, 1) :=
  ((hJ (v, s)).hasFDerivAt.comp_hasDerivAt s
    (HasDerivAt.prodMk (hasDerivAt_const s v) (hasDerivAt_id s))).deriv

private lemma tendsto_inv_add_one_nat : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
  simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat :
    Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0))

private lemma exists_tendsto_iSup_of_eq_sInf {X : Type*} [TopologicalSpace X]
    {P : Set C(Icc (0 : ℝ) 1, X)} (hP : P.Nonempty)
    {φ : X → ℝ} (hφ : Continuous φ) (u₀ : X) (hu₀ : ∀ γ ∈ P, γ ⟨0, by simp⟩ = u₀)
    {c : ℝ} (hc : c = sInf {s | ∃ γ ∈ P, s = ⨆ t, φ (γ t)}) :
    ∃ η : ℕ → C(Icc (0 : ℝ) 1, X),
      (∀ n, η n ∈ P) ∧ Tendsto (fun n ↦ ⨆ t, φ (η n t)) atTop (𝓝 c) := by
  have hbdd : BddBelow {s | ∃ γ ∈ P, s = ⨆ t, φ (γ t)} := ⟨φ u₀, by
    rintro _ ⟨γ, hγ, rfl⟩; rw [← hu₀ γ hγ]; exact le_ciSup (bddAbove_comp_Icc hφ γ) ⟨0, by simp⟩⟩
  have hchoose (n : ℕ) : ∃ η ∈ P, (⨆ t, φ (η t)) < c + ((n : ℝ) + 1)⁻¹ := by
    obtain ⟨η₀, hη₀⟩ := hP
    have hne : {s | ∃ γ ∈ P, s = ⨆ t, φ (γ t)}.Nonempty := ⟨⨆ t, φ (η₀ t), η₀, hη₀, rfl⟩
    have hlt : sInf {s | ∃ γ ∈ P, s = ⨆ t, φ (γ t)} < c + ((n : ℝ) + 1)⁻¹ := by
      rw [← hc]; exact lt_add_of_pos_right c (inv_pos.mpr (by positivity))
    obtain ⟨_, ⟨η, hη, rfl⟩, hη_lt⟩ := exists_lt_of_csInf_lt hne hlt
    exact ⟨η, hη, hη_lt⟩
  choose η hη_mem hη_lt using hchoose
  have hadd : Tendsto (fun n : ℕ ↦ c + ((n : ℝ) + 1)⁻¹) atTop (𝓝 c) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := c)).add tendsto_inv_add_one_nat
  exact ⟨η, hη_mem, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hadd
    (fun n ↦ by rw [hc]; exact csInf_le hbdd ⟨η n, hη_mem n, rfl⟩) fun n ↦ (hη_lt n).le⟩

end AuxLemmas

section TangentPartition

variable {X H : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma exists_tangent_partition_field {T : X →L[ℝ] H} {a : ℝ} (ha : 0 < a)
    {J_tilde : X × ℝ → ℝ} (hJ : ContDiff ℝ 1 J_tilde) {γ : C(Icc (0 : ℝ) 1, X × ℝ)}
    (hγ_sph : ∀ s, ‖T (γ s).1‖ = a) {K : Set (Icc (0 : ℝ) 1)} (hK_comp : IsCompact K)
    (hK_ne : K.Nonempty) (hK_int : ∀ t ∈ K, 0 < (t : ℝ) ∧ (t : ℝ) < 1) {δ : ℝ} (hδ : 0 < δ)
    (hgt : ∀ t ∈ K,
      2 * δ < ‖(fderiv ℝ (fun x ↦ J_tilde (x, (γ t).2)) (γ t).1).comp
        (LinearMap.ker
          (((InnerProductSpace.toDual ℝ H (T (γ t).1) : H →L[ℝ] ℝ).comp T) :
            X →ₗ[ℝ] ℝ)).subtypeL‖ ∨
      2 * δ < |deriv (fun r ↦ J_tilde ((γ t).1, r)) (γ t).2|) :
    ∃ (w : C(Icc (0 : ℝ) 1, X)) (σ : C(Icc (0 : ℝ) 1, ℝ)),
      w ⟨0, by simp⟩ = 0 ∧ w ⟨1, by simp⟩ = 0 ∧ σ ⟨0, by simp⟩ = 0 ∧ σ ⟨1, by simp⟩ = 0 ∧
        (∀ s, ‖w s‖ ≤ 5 / 4) ∧ (∀ s, |σ s| ≤ 1) ∧
        (∀ s, ⟪T (γ s).1, T (w s)⟫ = 0) ∧
        ∀ {s}, s ∈ K → fderiv ℝ J_tilde (γ s) (w s, σ s) < -2 * δ := by
  classical
  have hJ_diff : Differentiable ℝ J_tilde := hJ.differentiable one_ne_zero
  let P : X → X → X := fun v z ↦ z - (⟪T v, T z⟫ / a ^ 2) • v
  have hP_cont (z : X) : Continuous fun s : Icc (0 : ℝ) 1 ↦ P (γ s).1 z :=
    continuous_const.sub ((((T.continuous.comp (continuous_fst.comp γ.continuous)).inner
      (T.continuous.comp continuous_const)).div_const _).smul
      (continuous_fst.comp γ.continuous))
  have hP_mem (s : Icc (0 : ℝ) 1) (z : X) : ⟪T (γ s).1, T (P (γ s).1 z)⟫ = 0 := by
    change ⟪T (γ s).1, T (z - (⟪T (γ s).1, T z⟫ / a ^ 2) • (γ s).1)⟫ = 0
    rw [map_sub, map_smul, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hγ_sph s]
    field_simp [ha.ne']; ring
  have hloc (t : Icc (0 : ℝ) 1) : ∃ (r : ℝ) (w : X) (σ : ℝ), t ∈ K →
      0 < r ∧ r ≤ (t : ℝ) ∧ r ≤ 1 - (t : ℝ) ∧ |σ| ≤ 1 ∧
        ∀ s : Icc (0 : ℝ) 1, dist s t < r →
          ‖P (γ s).1 w‖ < 5 / 4 ∧ fderiv ℝ J_tilde (γ s) (P (γ s).1 w, σ) < -2 * δ := by
    by_cases ht : t ∈ K
    · obtain ⟨ht₀, ht₁⟩ := hK_int t ht
      have hdir : ∃ (w : X) (σ : ℝ),
          ‖w‖ ≤ 1 ∧ |σ| ≤ 1 ∧ P (γ t).1 w = w ∧ fderiv ℝ J_tilde (γ t) (w, σ) < -2 * δ := by
        rcases hgt t ht with htan | hds
        · obtain ⟨w_sub, hw_norm, hw_lt⟩ := exists_unit_fderiv_lt_neg (by positivity) htan
          have hw_ker : ⟪T (γ t).1, T w_sub.val⟫ = 0 := LinearMap.mem_ker.mp w_sub.property
          have hw_df : fderiv ℝ J_tilde (γ t) (w_sub.val, 0) < -2 * δ := by
            rw [← fderiv_fst_apply J_tilde hJ_diff (γ t).1 (γ t).2 w_sub.val]
            exact hw_lt.trans_eq (by ring)
          exact ⟨w_sub.val, 0, hw_norm, by norm_num, by simp [P, hw_ker], hw_df⟩
        · let d_s : ℝ := deriv (fun r ↦ J_tilde ((γ t).1, r)) (γ t).2
          let σ : ℝ := if 0 ≤ d_s then -1 else 1
          have hσ_abs : |σ| ≤ 1 := by dsimp [σ]; split_ifs <;> norm_num
          have hσ_df : fderiv ℝ J_tilde (γ t) (0, σ) < -2 * δ := by
            have hmul : fderiv ℝ J_tilde (γ t) (0, σ) = σ * d_s := by
              rw [show ((0 : X), σ) = σ • ((0 : X), (1 : ℝ)) by simp [Prod.smul_mk],
                map_smul, smul_eq_mul, ← deriv_snd_eq J_tilde hJ_diff (γ t).1 (γ t).2]
            have hneg : σ * d_s = -|d_s| := by
              dsimp [σ]; split_ifs with h0
              · rw [abs_of_nonneg h0]; ring
              · rw [abs_of_neg (not_le.mp h0)]; ring
            rw [hmul, hneg]; linarith
          exact ⟨0, σ, by simp, hσ_abs, by simp [P], hσ_df⟩
      obtain ⟨w, σ, hw_norm, hσ_abs, hw_P, hw_df⟩ := hdir
      have hopen₁ : IsOpen {s : Icc (0 : ℝ) 1 | ‖P (γ s).1 w‖ < 5 / 4} :=
        isOpen_lt (hP_cont w).norm continuous_const
      have hopen₂ : IsOpen {s : Icc (0 : ℝ) 1 | fderiv ℝ J_tilde (γ s) (P (γ s).1 w, σ) < -2 * δ} :=
        isOpen_lt (((hJ.continuous_fderiv one_ne_zero).comp γ.continuous).clm_apply
          ((hP_cont w).prodMk continuous_const)) continuous_const
      obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp (hopen₁.inter hopen₂) t
        ⟨by change ‖P (γ t).1 w‖ < 5 / 4; rw [hw_P]; linarith,
          by change fderiv ℝ J_tilde (γ t) (P (γ t).1 w, σ) < -2 * δ; rw [hw_P]; exact hw_df⟩
      refine ⟨min r₀ (min (t : ℝ) (1 - (t : ℝ))), w, σ, fun _ ↦
        ⟨lt_min hr₀_pos (lt_min ht₀ (sub_pos.mpr ht₁)),
          (min_le_right _ _).trans (min_le_left _ _),
          (min_le_right _ _).trans (min_le_right _ _), hσ_abs,
          fun s hs ↦ hr₀_sub (hs.trans_le (min_le_left _ _))⟩⟩
    · exact ⟨0, 0, 0, fun h ↦ (ht h).elim⟩
  choose r w_vec σ_val hloc_spec using hloc
  obtain ⟨F₀, hF₀K, hF₀_fin, hF₀_cov⟩ := hK_comp.elim_finite_subcover_image
    (fun t _ ↦ Metric.isOpen_ball (x := t) (ε := r t)) fun t ht ↦
      mem_biUnion ht (Metric.mem_ball_self (hloc_spec t ht).1)
  let F : Finset (Icc (0 : ℝ) 1) := hF₀_fin.toFinset
  have hFK {t : Icc (0 : ℝ) 1} (htF : t ∈ F) : t ∈ K := hF₀K (hF₀_fin.mem_toFinset.mp htF)
  have hcov {s : Icc (0 : ℝ) 1} (hs : s ∈ K) : ∃ t ∈ F, s ∈ Metric.ball t (r t) := by
    obtain ⟨t, htF₀, hst⟩ := mem_iUnion₂.mp (hF₀_cov hs)
    exact ⟨t, hF₀_fin.mem_toFinset.mpr htF₀, hst⟩
  let ψ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 → ℝ := fun t s ↦ max 0 (r t - dist s t)
  have hψ_cont (t : Icc (0 : ℝ) 1) : Continuous (ψ t) :=
    continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
  have hψ_zero {t : Icc (0 : ℝ) 1} (ht : t ∈ K) : ψ t ⟨0, by simp⟩ = 0 := by
    have hrt := (hloc_spec t ht).2.1
    have hd : dist (⟨0, by simp⟩ : Icc (0 : ℝ) 1) t = (t : ℝ) := by
      rw [Subtype.dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg t.property.1]
    simp only [ψ, hd]; exact max_eq_left (by linarith)
  have hψ_one {t : Icc (0 : ℝ) 1} (ht : t ∈ K) : ψ t ⟨1, by simp⟩ = 0 := by
    have hrt := (hloc_spec t ht).2.2.1
    have hd : dist (⟨1, by simp⟩ : Icc (0 : ℝ) 1) t = 1 - (t : ℝ) := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr t.property.2)]
    simp only [ψ, hd]; exact max_eq_left (by linarith)
  let S : Icc (0 : ℝ) 1 → ℝ := fun s ↦ ∑ t ∈ F, ψ t s
  have hS_cont : Continuous S := continuous_sum_finset F fun t _ ↦ hψ_cont t
  have hS_pos {s : Icc (0 : ℝ) 1} (hs : s ∈ K) : 0 < S s := by
    obtain ⟨t, htF, hst⟩ := hcov hs
    exact Finset.sum_pos' (fun i _ ↦ le_max_left _ _)
      ⟨t, htF, lt_max_of_lt_right (sub_pos.mpr (Metric.mem_ball.mp hst))⟩
  obtain ⟨s₀, hs₀K, hs₀_min⟩ := hK_comp.exists_isMinOn hK_ne hS_cont.continuousOn
  let denom : Icc (0 : ℝ) 1 → ℝ := fun s ↦ max (S s₀) (S s)
  have hdenom_pos (s : Icc (0 : ℝ) 1) : 0 < denom s := (hS_pos hs₀K).trans_le (le_max_left _ _)
  let α : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 → ℝ := fun t s ↦ ψ t s / denom s
  have hα_cont (t : Icc (0 : ℝ) 1) : Continuous (α t) :=
    (hψ_cont t).div (continuous_const.max hS_cont) fun s ↦ (hdenom_pos s).ne'
  have hα_nonneg (t s : Icc (0 : ℝ) 1) : 0 ≤ α t s := div_nonneg (le_max_left _ _) (hdenom_pos s).le
  have hα_sum_le (s : Icc (0 : ℝ) 1) : ∑ t ∈ F, α t s ≤ 1 := by
    rw [← Finset.sum_div]; exact (div_le_one (hdenom_pos s)).mpr (le_max_right _ (S s))
  have hα_sum_eq {s : Icc (0 : ℝ) 1} (hs : s ∈ K) : ∑ t ∈ F, α t s = 1 := by
    rw [← Finset.sum_div]
    exact (div_eq_one_iff_eq (hdenom_pos s).ne').mpr (max_eq_right (hs₀_min hs)).symm
  have hdist_ball {t s : Icc (0 : ℝ) 1} (hpos : 0 < α t s) : dist s t < r t := by
    have hψ_pos : 0 < ψ t s := (div_pos_iff_of_pos_right (hdenom_pos s)).mp hpos
    have hlt : 0 < r t - dist s t := by by_contra! hle; exact hψ_pos.ne' (max_eq_left hle)
    linarith
  let w : C(Icc (0 : ℝ) 1, X) := ⟨fun s ↦ ∑ t ∈ F, α t s • P (γ s).1 (w_vec t),
    continuous_sum_finset F fun t _ ↦ (hα_cont t).smul (hP_cont (w_vec t))⟩
  let σ : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun s ↦ ∑ t ∈ F, α t s * σ_val t,
    continuous_sum_finset F fun t _ ↦ (hα_cont t).mul continuous_const⟩
  refine ⟨w, σ, ?_, ?_, ?_, ?_, fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_, fun {s} hs ↦ ?_⟩
  · exact Finset.sum_eq_zero fun t htF ↦ by simp only [α, hψ_zero (hFK htF), zero_div, zero_smul]
  · exact Finset.sum_eq_zero fun t htF ↦ by simp only [α, hψ_one (hFK htF), zero_div, zero_smul]
  · exact Finset.sum_eq_zero fun t htF ↦ by simp only [α, hψ_zero (hFK htF), zero_div, zero_mul]
  · exact Finset.sum_eq_zero fun t htF ↦ by simp only [α, hψ_one (hFK htF), zero_div, zero_mul]
  · calc ‖w s‖ ≤ ∑ t ∈ F, ‖α t s • P (γ s).1 (w_vec t)‖ := norm_sum_le F _
      _ = ∑ t ∈ F, α t s * ‖P (γ s).1 (w_vec t)‖ := Finset.sum_congr rfl fun t _ ↦ by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hα_nonneg t s)]
      _ ≤ ∑ t ∈ F, α t s * (5 / 4) := Finset.sum_le_sum fun t htF ↦ by
            rcases (hα_nonneg t s).eq_or_lt with h0 | hpos
            · simp [← h0]
            · exact mul_le_mul_of_nonneg_left
                ((hloc_spec t (hFK htF)).2.2.2.2 s (hdist_ball hpos)).1.le hpos.le
      _ ≤ 5 / 4 := by
            rw [← Finset.sum_mul]
            exact (mul_le_mul_of_nonneg_right (hα_sum_le s) (by norm_num)).trans_eq (one_mul _)
  · calc |σ s| ≤ ∑ t ∈ F, |α t s * σ_val t| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ t ∈ F, α t s * |σ_val t| := Finset.sum_congr rfl fun t _ ↦ by
            rw [abs_mul, abs_of_nonneg (hα_nonneg t s)]
      _ ≤ ∑ t ∈ F, α t s := Finset.sum_le_sum fun t htF ↦ by
            simpa only [mul_one] using
              mul_le_mul_of_nonneg_left (hloc_spec t (hFK htF)).2.2.2.1 (hα_nonneg t s)
      _ ≤ 1 := hα_sum_le s
  · change ⟪T (γ s).1, T (∑ t ∈ F, α t s • P (γ s).1 (w_vec t))⟫ = 0
    rw [map_sum, inner_sum]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [map_smul, inner_smul_right, hP_mem s (w_vec t), mul_zero]
  · have hpair : (w s, σ s) = ∑ t ∈ F, α t s • (P (γ s).1 (w_vec t), σ_val t) :=
      Prod.ext (by simp [w, Prod.fst_sum]) (by simp [σ, Prod.snd_sum, smul_eq_mul])
    have hmap : fderiv ℝ J_tilde (γ s) (w s, σ s) =
        ∑ t ∈ F, α t s * fderiv ℝ J_tilde (γ s) (P (γ s).1 (w_vec t), σ_val t) := by
      rw [hpair, map_sum]
      exact Finset.sum_congr rfl fun t _ ↦ by rw [map_smul, smul_eq_mul]
    obtain ⟨t₀, ht₀F, hst₀⟩ := hcov hs
    have hα_pos : 0 < α t₀ s :=
      div_pos (lt_max_of_lt_right (sub_pos.mpr (Metric.mem_ball.mp hst₀))) (hdenom_pos s)
    have hlt : ∑ t ∈ F, α t s * fderiv ℝ J_tilde (γ s) (P (γ s).1 (w_vec t), σ_val t) <
        ∑ t ∈ F, α t s * (-2 * δ) := by
      refine Finset.sum_lt_sum (fun t htF ↦ ?_) ⟨t₀, ht₀F, ?_⟩
      · rcases (hα_nonneg t s).eq_or_lt with h0 | hpos
        · simp [← h0]
        · exact mul_le_mul_of_nonneg_left
            ((hloc_spec t (hFK htF)).2.2.2.2 s (hdist_ball hpos)).2.le hpos.le
      · exact mul_lt_mul_of_pos_left
          ((hloc_spec t₀ (hFK ht₀F)).2.2.2.2 s (Metric.mem_ball.mp hst₀)).2 hα_pos
    rw [hmap]
    exact hlt.trans_eq (by rw [← Finset.sum_mul, hα_sum_eq hs, one_mul])

private lemma exists_high_slice_small_derivs_of_ekeland {T : X →L[ℝ] H} {a : ℝ} (ha : 0 < a)
    {J_tilde : X × ℝ → ℝ} (hJ : ContDiff ℝ 1 J_tilde) {u₀ u₁ : X} {δ : ℝ} (hδ : 0 < δ)
    {γ : C(Icc (0 : ℝ) 1, X × ℝ)} (hγ_mem : γ ∈ augSpherePaths T a u₀ u₁)
    (hend : max (J_tilde (u₀, 0)) (J_tilde (u₁, 0)) < (⨆ r, J_tilde (γ r)) - δ ^ 2)
    (hek : ∀ γ' ∈ augSpherePaths T a u₀ u₁,
      (⨆ r, J_tilde (γ r)) ≤ (⨆ r, J_tilde (γ' r)) + δ * dist γ' γ) :
    ∃ t : Icc (0 : ℝ) 1,
      (⨆ r, J_tilde (γ r)) - δ ^ 2 ≤ J_tilde (γ t) ∧
      ‖(fderiv ℝ (fun x ↦ J_tilde (x, (γ t).2)) (γ t).1).comp
        (LinearMap.ker
          (((InnerProductSpace.toDual ℝ H (T (γ t).1) : H →L[ℝ] ℝ).comp T) :
            X →ₗ[ℝ] ℝ)).subtypeL‖ ≤ 2 * δ ∧
      |deriv (fun r ↦ J_tilde ((γ t).1, r)) (γ t).2| ≤ 2 * δ := by
  have hJ_diff : Differentiable ℝ J_tilde := hJ.differentiable one_ne_zero
  have hJ_cont : Continuous J_tilde := hJ.continuous
  by_contra! hgt
  let K : Set (Icc (0 : ℝ) 1) := {t | (⨆ r, J_tilde (γ r)) - δ ^ 2 ≤ J_tilde (γ t)}
  have hK_comp : IsCompact K :=
    (isClosed_le continuous_const (hJ_cont.comp γ.continuous)).isCompact
  have hK_ne : K.Nonempty := by
    obtain ⟨t_max, ht_max⟩ := exists_max_on_Icc hJ_cont γ
    exact ⟨t_max, by
      change (⨆ r, J_tilde (γ r)) - δ ^ 2 ≤ J_tilde (γ t_max); rw [ht_max]; nlinarith⟩
  rw [mem_augSpherePaths_iff] at hγ_mem
  have hK_int (t : Icc (0 : ℝ) 1) (ht : t ∈ K) : 0 < (t : ℝ) ∧ (t : ℝ) < 1 := by
    refine ⟨lt_of_le_of_ne t.property.1 fun h0 ↦ ?_, lt_of_le_of_ne t.property.2 fun h1 ↦ ?_⟩
    · have ht0 : t = ⟨0, by simp⟩ := Subtype.ext h0.symm
      have hval : J_tilde (γ t) = J_tilde (u₀, 0) := by rw [ht0, hγ_mem.2.1]
      linarith [show (⨆ r, J_tilde (γ r)) - δ ^ 2 ≤ J_tilde (γ t) from ht,
        le_max_left (J_tilde (u₀, 0)) (J_tilde (u₁, 0))]
    · have ht1 : t = ⟨1, by simp⟩ := Subtype.ext h1
      have hval : J_tilde (γ t) = J_tilde (u₁, 0) := by rw [ht1, hγ_mem.2.2]
      linarith [show (⨆ r, J_tilde (γ r)) - δ ^ 2 ≤ J_tilde (γ t) from ht,
        le_max_right (J_tilde (u₀, 0)) (J_tilde (u₁, 0))]
  have hgt_or : ∀ t ∈ K,
      2 * δ < ‖(fderiv ℝ (fun x ↦ J_tilde (x, (γ t).2)) (γ t).1).comp
        (LinearMap.ker
          (((InnerProductSpace.toDual ℝ H (T (γ t).1) : H →L[ℝ] ℝ).comp T) :
            X →ₗ[ℝ] ℝ)).subtypeL‖ ∨
      2 * δ < |deriv (fun r ↦ J_tilde ((γ t).1, r)) (γ t).2| := fun t ht ↦ by
    by_cases htan : 2 * δ < ‖(fderiv ℝ (fun x ↦ J_tilde (x, (γ t).2)) (γ t).1).comp
        (LinearMap.ker
          (((InnerProductSpace.toDual ℝ H (T (γ t).1) : H →L[ℝ] ℝ).comp T) :
            X →ₗ[ℝ] ℝ)).subtypeL‖
    · exact Or.inl htan
    · exact Or.inr (hgt t ht (not_lt.mp htan))
  obtain ⟨w, σ, hw₀, hw₁, hσ₀, hσ₁, hw_norm, hσ_norm, hw_orth, hdesc⟩ :=
    exists_tangent_partition_field ha hJ hγ_mem.1 hK_comp hK_ne hK_int hδ hgt_or
  have hwσ_norm (s : Icc (0 : ℝ) 1) : ‖(w s, σ s)‖ ≤ 5 / 4 := by
    rw [Prod.norm_mk, Real.norm_eq_abs]; exact max_le (hw_norm s) ((hσ_norm s).trans (by norm_num))
  let u_pert : Icc (0 : ℝ) 1 → ℝ → X := fun s τ ↦ (γ s).1 + τ • w s
  have hu_norm_sq (s : Icc (0 : ℝ) 1) (τ : ℝ) :
      ‖T (u_pert s τ)‖ ^ 2 = a ^ 2 + τ ^ 2 * ‖T (w s)‖ ^ 2 := by
    change ‖T ((γ s).1 + τ • w s)‖ ^ 2 = _
    rw [map_add, map_smul, norm_add_sq_real, inner_smul_right, hw_orth s, mul_zero, mul_zero,
      add_zero, hγ_mem.1 s, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hu_ge_a (s : Icc (0 : ℝ) 1) (τ : ℝ) : a ≤ ‖T (u_pert s τ)‖ := by
    have hsq : a ^ 2 ≤ ‖T (u_pert s τ)‖ ^ 2 := by
      rw [hu_norm_sq]; linarith [mul_nonneg (sq_nonneg τ) (sq_nonneg ‖T (w s)‖)]
    nlinarith [norm_nonneg (T (u_pert s τ))]
  have hu_pos (s : Icc (0 : ℝ) 1) (τ : ℝ) : 0 < ‖T (u_pert s τ)‖ := ha.trans_le (hu_ge_a s τ)
  let retract : Icc (0 : ℝ) 1 → ℝ → X := fun s τ ↦ (a / ‖T (u_pert s τ)‖) • u_pert s τ
  have hretract_sphere (s : Icc (0 : ℝ) 1) (τ : ℝ) : ‖T (retract s τ)‖ = a := by
    change ‖T ((a / ‖T (u_pert s τ)‖) • u_pert s τ)‖ = a
    rw [map_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos ha (hu_pos s τ)), div_mul_cancel₀ a (hu_pos s τ).ne']
  have hretract_zero (s : Icc (0 : ℝ) 1) : retract s 0 = (γ s).1 := by
    have hu0 : u_pert s 0 = (γ s).1 := by simp [u_pert]
    simp only [retract, hu0, hγ_mem.1 s, div_self ha.ne', one_smul]
  have hretract_cont : Continuous fun p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 ↦ retract p.1 p.2 := by
    have hu_cont : Continuous fun p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 ↦ u_pert p.1 p.2 :=
      (continuous_fst.comp (γ.continuous.comp continuous_fst)).add
        ((continuous_subtypeVal.comp continuous_snd).smul (w.continuous.comp continuous_fst))
    exact (continuous_const.div (T.continuous.comp hu_cont).norm fun p ↦
      (hu_pos p.1 p.2).ne').smul hu_cont
  let R : ℝ := max 1 ‖γ‖
  have hγ1_norm (s : Icc (0 : ℝ) 1) : ‖(γ s).1‖ ≤ R :=
    (le_max_left ‖(γ s).1‖ ‖(γ s).2‖).trans ((γ.norm_coe_le_norm s).trans (le_max_right 1 ‖γ‖))
  let C_err : ℝ := max 1 ((‖T‖ ^ 2 * (5 / 4) ^ 2 * (R + 5 / 4)) / (2 * a ^ 2))
  have hC_pos : 0 < C_err := zero_lt_one.trans_le (le_max_left _ _)
  have herr_bound (s : Icc (0 : ℝ) 1) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
      ‖retract s τ - u_pert s τ‖ ≤ C_err * τ ^ 2 := by
    let r_n := ‖T (u_pert s τ)‖
    have hrn_ge : a ≤ r_n := hu_ge_a s τ
    have hrn_pos : 0 < r_n := hu_pos s τ
    have hdiff_id : retract s τ - u_pert s τ = (a / r_n - 1) • u_pert s τ := by
      change (a / r_n) • u_pert s τ - u_pert s τ = _; rw [sub_smul, one_smul]
    have hfactor : |a / r_n - 1| ≤ τ ^ 2 * (‖T‖ ^ 2 * (5 / 4) ^ 2) / (2 * a ^ 2) := by
      rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_one hrn_pos).mpr hrn_ge))]
      have h_id : -(a / r_n - 1) = (r_n ^ 2 - a ^ 2) / (r_n * (r_n + a)) := by
        have hra : r_n + a ≠ 0 := by linarith
        field_simp [hrn_pos.ne', hra]; ring
      have hTws : ‖T (w s)‖ ^ 2 ≤ ‖T‖ ^ 2 * (5 / 4) ^ 2 := by
        calc ‖T (w s)‖ ^ 2 ≤ (‖T‖ * ‖w s‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm (w s)) 2
          _ ≤ (‖T‖ * (5 / 4)) ^ 2 := pow_le_pow_left₀ (by positivity)
              (mul_le_mul_of_nonneg_left (hw_norm s) (norm_nonneg T)) 2
          _ = ‖T‖ ^ 2 * (5 / 4) ^ 2 := by ring
      have hsq_diff : r_n ^ 2 - a ^ 2 = τ ^ 2 * ‖T (w s)‖ ^ 2 := by
        dsimp [r_n]; linarith [hu_norm_sq s τ]
      rw [h_id]
      exact div_le_div₀ (by positivity)
        (hsq_diff ▸ mul_le_mul_of_nonneg_left hTws (sq_nonneg τ)) (by positivity) (by nlinarith)
    have hu_norm_le : ‖u_pert s τ‖ ≤ R + 5 / 4 := by
      calc ‖(γ s).1 + τ • w s‖ ≤ ‖(γ s).1‖ + ‖τ • w s‖ := norm_add_le _ _
        _ = ‖(γ s).1‖ + τ * ‖w s‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ0]
        _ ≤ R + 5 / 4 := by nlinarith [hγ1_norm s, hw_norm s, norm_nonneg (w s)]
    rw [hdiff_id, norm_smul, Real.norm_eq_abs]
    calc |a / r_n - 1| * ‖u_pert s τ‖
        ≤ (τ ^ 2 * (‖T‖ ^ 2 * (5 / 4) ^ 2) / (2 * a ^ 2)) * (R + 5 / 4) :=
          mul_le_mul hfactor hu_norm_le (norm_nonneg _) (by positivity)
      _ = ((‖T‖ ^ 2 * (5 / 4) ^ 2 * (R + 5 / 4)) / (2 * a ^ 2)) * τ ^ 2 := by ring
      _ ≤ C_err * τ ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg τ)
  let path_pert : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 → X × ℝ :=
    fun τ s ↦ (retract s τ, (γ s).2 + (τ : ℝ) * σ s)
  have hpath_cont : Continuous fun p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 ↦ path_pert p.1 p.2 :=
    (hretract_cont.comp (continuous_snd.prodMk continuous_fst)).prodMk
      ((continuous_snd.comp (γ.continuous.comp continuous_snd)).add
        ((continuous_subtypeVal.comp continuous_fst).mul (σ.continuous.comp continuous_snd)))
  let F : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → (X × ℝ) →L[ℝ] ℝ :=
    fun p ↦ fderiv ℝ J_tilde ((1 - (p.2.1 : ℝ)) • γ p.1 + (p.2.1 : ℝ) • path_pert p.2.2 p.1)
  have hF_cont : Continuous F := (hJ.continuous_fderiv one_ne_zero).comp
    (((continuous_const.sub (continuous_subtypeVal.comp
        (continuous_fst.comp continuous_snd))).smul (γ.continuous.comp continuous_fst)).add
      ((continuous_subtypeVal.comp (continuous_fst.comp continuous_snd)).smul
        (hpath_cont.comp ((continuous_snd.comp continuous_snd).prodMk continuous_fst))))
  have hF_opNorm_ball (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
      ∃ r > 0, ∀ q ∈ Metric.ball p r, ‖F q - F p‖ < ε := by
    have hev_nhds : ∀ᶠ f : (X × ℝ) →L[ℝ] ℝ in 𝓝 0,
        Set.MapsTo f (Metric.closedBall 0 1) (Metric.ball 0 (ε / 2)) :=
      ContinuousLinearMap.eventually_nhds_zero_mapsTo
        (NormedSpace.isVonNBounded_closedBall ℝ (X × ℝ) 1) (Metric.ball_mem_nhds 0 (half_pos hε))
    have htend : Tendsto (fun q ↦ F q - F p) (𝓝 p) (𝓝 0) :=
      sub_self (F p) ▸ (hF_cont.tendsto p).sub (tendsto_const_nhds (x := F p))
    refine Metric.mem_nhds_iff.mp ((htend.eventually hev_nhds).mono fun q hq ↦ ?_)
    refine (ContinuousLinearMap.opNorm_le_of_unit_norm (half_pos hε).le fun v hv ↦ ?_).trans_lt
      (half_lt_self hε)
    exact (mem_ball_zero_iff.mp (hq (by
      simp only [Metric.mem_closedBall, dist_zero_right, hv, le_rfl]))).le
  have hF_norm_cont : Continuous fun p ↦ ‖F p‖ := by
    rw [continuous_iff_continuousAt]; intro p; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
    obtain ⟨r, hr, hbd⟩ := hF_opNorm_ball p hε
    filter_upwards [Metric.ball_mem_nhds p hr] with q hq
    have hdiff := hbd q hq
    have h1 : ‖F q‖ ≤ ‖F p‖ + ‖F q - F p‖ := by
      calc ‖F q‖ = ‖(F q - F p) + F p‖ := by rw [sub_add_cancel]
        _ ≤ ‖F q - F p‖ + ‖F p‖ := ContinuousLinearMap.opNorm_add_le _ _
        _ = ‖F p‖ + ‖F q - F p‖ := add_comm _ _
    have h2 : ‖F p‖ ≤ ‖F q‖ + ‖F q - F p‖ := by
      calc ‖F p‖ = ‖F q + -(F q - F p)‖ := by abel_nf
        _ ≤ ‖F q‖ + ‖-(F q - F p)‖ := ContinuousLinearMap.opNorm_add_le _ _
        _ = ‖F q‖ + ‖F q - F p‖ := by rw [ContinuousLinearMap.opNorm_neg]
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  obtain ⟨pM, -, hpM⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hF_norm_cont.continuousOn
  let M : ℝ := max 1 ‖F pM‖
  have hM_pos : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  choose rp hrp_pos hrp_bd using fun p ↦ hF_opNorm_ball p (by positivity : 0 < δ / 20)
  obtain ⟨η_uc, hη_uc, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun _ ↦ Metric.isOpen_ball) (fun p _ ↦ mem_iUnion.mpr ⟨p, Metric.mem_ball_self (hrp_pos p)⟩)
  have huc {q₁ q₂ : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1} (hq : dist q₁ q₂ < η_uc) :
      ‖F q₁ - F q₂‖ < δ / 10 := by
    obtain ⟨p, hp_sub⟩ := hleb q₁ (mem_univ q₁)
    have h1 : ‖F q₁ - F p‖ < δ / 20 := hrp_bd p q₁ (hp_sub (Metric.mem_ball_self hη_uc))
    have h2 : ‖F q₂ - F p‖ < δ / 20 := hrp_bd p q₂ (hp_sub (by simpa [dist_comm] using hq))
    calc ‖F q₁ - F q₂‖ = ‖(F q₁ - F p) + -(F q₂ - F p)‖ := by abel_nf
      _ ≤ ‖F q₁ - F p‖ + ‖-(F q₂ - F p)‖ := ContinuousLinearMap.opNorm_add_le _ _
      _ = ‖F q₁ - F p‖ + ‖F q₂ - F p‖ := by rw [ContinuousLinearMap.opNorm_neg]
      _ < δ / 20 + δ / 20 := add_lt_add h1 h2
      _ = δ / 10 := by ring
  let h : ℝ := min 1 (min (η_uc / 2) (min (1 / (4 * C_err))
    (min (δ / (8 * M * C_err)) (min (δ ^ 2 / (3 * M)) (δ / 4)))))
  have hh_pos : 0 < h := lt_min zero_lt_one (lt_min (half_pos hη_uc)
    (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))))
  have hh_le_one : h ≤ 1 := min_le_left _ _
  have hh_lt_uc : h < η_uc :=
    (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hη_uc))
  have hMCh : M * C_err * h ≤ δ / 8 :=
    (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))) (by positivity)).trans_eq
        (by field_simp [hM_pos.ne', hC_pos.ne'])
  have hMh : (3 / 2) * M * h ≤ δ ^ 2 / 2 :=
    (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
        (by positivity)).trans_eq (by field_simp [hM_pos.ne'])
  have hδh : (7 / 4) * δ * h ≤ δ ^ 2 / 2 := by
    have hle : h ≤ δ / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    nlinarith
  let h_icc : Icc (0 : ℝ) 1 := ⟨h, hh_pos.le, hh_le_one⟩
  let γ_h : C(Icc (0 : ℝ) 1, X × ℝ) :=
    ⟨path_pert h_icc, hpath_cont.comp (continuous_const.prodMk continuous_id)⟩
  have hγh_mem : γ_h ∈ augSpherePaths T a u₀ u₁ := by
    rw [mem_augSpherePaths_iff]; refine ⟨fun s ↦ hretract_sphere s h, ?_, ?_⟩
    · have h0 : γ ⟨0, by simp⟩ = (u₀, 0) := hγ_mem.2.1
      have hu0 : u_pert ⟨0, by simp⟩ h = u₀ := by
        dsimp only [u_pert]; rw [hw₀, smul_zero, add_zero, congrArg Prod.fst h0]
      have hT0 : ‖T u₀‖ = a := by have h1 := hγ_mem.1 ⟨0, by simp⟩; rwa [h0] at h1
      change (retract ⟨0, by simp⟩ h, (γ ⟨0, by simp⟩).2 + h * σ ⟨0, by simp⟩) = (u₀, 0)
      simp only [retract, hu0, hT0, div_self ha.ne', one_smul, hσ₀, mul_zero, add_zero,
        congrArg Prod.snd h0]
    · have h1 : γ ⟨1, by simp⟩ = (u₁, 0) := hγ_mem.2.2
      have hu1 : u_pert ⟨1, by simp⟩ h = u₁ := by
        dsimp only [u_pert]; rw [hw₁, smul_zero, add_zero, congrArg Prod.fst h1]
      have hT1 : ‖T u₁‖ = a := by have h2 := hγ_mem.1 ⟨1, by simp⟩; rwa [h1] at h2
      change (retract ⟨1, by simp⟩ h, (γ ⟨1, by simp⟩).2 + h * σ ⟨1, by simp⟩) = (u₁, 0)
      simp only [retract, hu1, hT1, div_self ha.ne', one_smul, hσ₁, mul_zero, add_zero,
        congrArg Prod.snd h1]
  have hpt_dist (s : Icc (0 : ℝ) 1) : dist (γ_h s) (γ s) ≤ (3 / 2) * h := by
    have h1 : dist (retract s h) (γ s).1 ≤ (3 / 2) * h := by
      rw [dist_eq_norm, show retract s h - (γ s).1 = (retract s h - u_pert s h) + h • w s from by
        simp only [u_pert]; abel]
      refine (norm_add_le _ _).trans ?_
      have hhw : ‖h • w s‖ ≤ (5 / 4) * h := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh_pos]; nlinarith [hw_norm s]
      have hCh_q : C_err * h ≤ 1 / 4 := (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))) hC_pos.le).trans_eq
          (by field_simp [hC_pos.ne'])
      nlinarith [herr_bound s hh_pos.le hh_le_one]
    have h2 : dist ((γ s).2 + h * σ s) (γ s).2 ≤ (3 / 2) * h := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hh_pos]; nlinarith [hσ_norm s]
    exact max_le h1 h2
  have hγh_dist : dist γ_h γ ≤ (3 / 2) * h := (ContinuousMap.dist_le (by positivity)).mpr hpt_dist
  have hslice (s : Icc (0 : ℝ) 1) : J_tilde (γ_h s) ≤ (⨆ r, J_tilde (γ r)) - (7 / 4) * δ * h := by
    obtain ⟨θ, hθ, hmvt⟩ := exists_sub_eq_fderiv_mvt hJ_diff (γ s) (γ_h s)
    let θ_icc : Icc (0 : ℝ) 1 := ⟨θ, hθ.1.le, hθ.2.le⟩
    have hF_norm : ‖F (s, θ_icc, h_icc)‖ ≤ M := (hpM (mem_univ _)).trans (le_max_right 1 ‖F pM‖)
    by_cases hs : s ∈ K
    · have hp_dist : dist ((s, θ_icc, h_icc) : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1)
          (s, θ_icc, ⟨0, by simp⟩) < η_uc := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Prod.dist_eq, dist_self,
          max_eq_right dist_nonneg, Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hh_pos]
        exact hh_lt_uc
      have hdiff_df := huc hp_dist
      have hF0 : F (s, θ_icc, ⟨0, by simp⟩) = fderiv ℝ J_tilde (γ s) := by
        have hzero_pt : path_pert ⟨0, by simp⟩ s = γ s := by
          ext <;> [exact hretract_zero s; simp [path_pert]]
        dsimp only [F]; rw [hzero_pt, ← add_smul, sub_add_cancel, one_smul]
      have hz_split : γ_h s - γ s = h • (w s, σ s) + (retract s h - u_pert s h, 0) := by
        apply Prod.ext
        · change retract s h - (γ s).1 = h • w s + (retract s h - ((γ s).1 + h • w s)); abel
        · change (γ s).2 + h * σ s - (γ s).2 = h * σ s + 0; ring
      have hT1 : fderiv ℝ J_tilde (γ s) (w s, σ s) < -2 * δ := hdesc hs
      have hT2 : |(F (s, θ_icc, h_icc) - F (s, θ_icc, ⟨0, by simp⟩)) (w s, σ s)| ≤ δ / 8 := by
        rw [← Real.norm_eq_abs]
        exact ((F (s, θ_icc, h_icc) - F (s, θ_icc, ⟨0, by simp⟩)).le_opNorm _).trans
          ((mul_le_mul hdiff_df.le (hwσ_norm s) (norm_nonneg _) (by positivity)).trans_eq (by ring))
      have hT3 : |F (s, θ_icc, h_icc) (retract s h - u_pert s h, 0)| ≤ (δ / 8) * h := by
        rw [← Real.norm_eq_abs]
        have herr_norm : ‖(retract s h - u_pert s h, (0 : ℝ))‖ ≤ C_err * h ^ 2 := by
          rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
          exact herr_bound s hh_pos.le hh_le_one
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          ((mul_le_mul hF_norm herr_norm (norm_nonneg _) hM_pos.le).trans
            (by rw [show M * (C_err * h ^ 2) = (M * C_err * h) * h by ring]
                exact mul_le_mul_of_nonneg_right hMCh hh_pos.le))
      have hval_eq : J_tilde (γ_h s) - J_tilde (γ s) = h * fderiv ℝ J_tilde (γ s) (w s, σ s) +
          h * (F (s, θ_icc, h_icc) - F (s, θ_icc, ⟨0, by simp⟩)) (w s, σ s) +
          F (s, θ_icc, h_icc) (retract s h - u_pert s h, 0) := by
        rw [hmvt]; change F (s, θ_icc, h_icc) (γ_h s - γ s) = _
        rw [hz_split, map_add, map_smul, smul_eq_mul, ← hF0]; simp only [sub_apply]; ring
      have hstep1 := mul_le_mul_of_nonneg_left hT1.le hh_pos.le
      have hstep2 := mul_le_mul_of_nonneg_left (abs_le.mp hT2).2 hh_pos.le
      have hγs_le := le_ciSup (bddAbove_comp_Icc hJ_cont γ) s
      linarith only [hval_eq, hstep1, hstep2, (abs_le.mp hT3).2, hγs_le]
    · have hlt : J_tilde (γ s) < (⨆ r, J_tilde (γ r)) - δ ^ 2 := not_le.mp hs
      have hbd : |F (s, θ_icc, h_icc) (γ_h s - γ s)| ≤ (3 / 2) * M * h := by
        rw [← Real.norm_eq_abs]
        exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hF_norm
          (dist_eq_norm (γ_h s) (γ s) ▸ hpt_dist s) (norm_nonneg _) hM_pos.le |>.trans_eq (by ring))
      have hdiff_le : J_tilde (γ_h s) - J_tilde (γ s) ≤ (3 / 2) * M * h := by
        rw [hmvt]; exact (abs_le.mp hbd).2
      linarith only [hlt, hdiff_le, hMh, hδh]
  have hsup_le : (⨆ r, J_tilde (γ_h r)) ≤ (⨆ r, J_tilde (γ r)) - (7 / 4) * δ * h :=
    ciSup_le hslice
  have h_ek_bd : δ * dist γ_h γ ≤ (3 / 2) * δ * h :=
    (mul_le_mul_of_nonneg_left hγh_dist hδ.le).trans_eq (by ring)
  have hneg : 0 < δ * h := mul_pos hδ hh_pos
  linarith only [hek γ_h hγh_mem, h_ek_bd, hsup_le, hneg]

end TangentPartition

variable {X H : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Quantitative Ekeland deformation lemma on augmented Hilbert $T$-spheres (general level).**
Given `c : ℝ` bounding `⨆ t, J_tilde (γ t)` from below on `augSpherePaths T a u₀ u₁`, an
approximate path `γ₀ ∈ augSpherePaths T a u₀ u₁` with `⨆ t, J_tilde (γ₀ t) ≤ c + ε`, and a
strict endpoint gap `max (J_tilde (u₀, 0)) (J_tilde (u₁, 0)) < c - δ ^ 2`, there exists a sphere
point `(v, s)` within distance `ε / δ` of `γ₀ t` with value in `[c - δ ^ 2, c + ε]`, tangent
derivative norm at most `2 * δ`, and vertical derivative `|∂_s J_tilde (v, s)| ≤ 2 * δ`. -/
theorem exists_approx_critical_augSphere_at {T : X →L[ℝ] H} {a : ℝ} (ha : 0 < a)
    {J_tilde : X × ℝ → ℝ} (hJ : ContDiff ℝ 1 J_tilde) {u₀ u₁ : X} {c ε δ : ℝ}
    {γ₀ : C(Icc (0 : ℝ) 1, X × ℝ)} (hγ₀_mem : γ₀ ∈ augSpherePaths T a u₀ u₁)
    (hc_lb : ∀ γ ∈ augSpherePaths T a u₀ u₁, c ≤ ⨆ t, J_tilde (γ t))
    (hε : 0 < ε) (hδ : 0 < δ) (hγ₀ : (⨆ t, J_tilde (γ₀ t)) ≤ c + ε)
    (hend : max (J_tilde (u₀, 0)) (J_tilde (u₁, 0)) < c - δ ^ 2) :
    ∃ (v : X) (s : ℝ) (t : Icc (0 : ℝ) 1),
      ‖T v‖ = a ∧ dist (v, s) (γ₀ t) ≤ ε / δ ∧ c - δ ^ 2 ≤ J_tilde (v, s) ∧
        J_tilde (v, s) ≤ c + ε ∧
        ‖(fderiv ℝ (fun x ↦ J_tilde (x, s)) v).comp
          (LinearMap.ker
            (((InnerProductSpace.toDual ℝ H (T v) : H →L[ℝ] ℝ).comp T) : X →ₗ[ℝ] ℝ)).subtypeL‖
            ≤ 2 * δ ∧
        |deriv (fun r ↦ J_tilde (v, r)) s| ≤ 2 * δ := by
  let Φ : C(Icc (0 : ℝ) 1, X × ℝ) → ℝ := fun γ ↦ ⨆ t, J_tilde (γ t)
  let Γ := augSpherePaths T a u₀ u₁
  have hbdd : BddBelow (Φ '' Γ) := ⟨c, by rintro _ ⟨γ, hγ, rfl⟩; exact hc_lb γ hγ⟩
  have hc_le_inf : c ≤ sInf (Φ '' Γ) :=
    le_csInf ⟨Φ γ₀, mem_image_of_mem _ hγ₀_mem⟩ (by rintro _ ⟨γ, hγ, rfl⟩; exact hc_lb γ hγ)
  obtain ⟨γ, hγ_mem, hγ_le, hγ_dist, hγ_strict⟩ := ekeland_on_isClosed
    (isClosed_augSpherePaths T a u₀ u₁)
    ((continuous_iSup_Icc hJ.continuous).lowerSemicontinuous.lowerSemicontinuousOn Γ)
    hbdd hε (div_pos hε hδ) hγ₀_mem (hγ₀.trans (add_le_add hc_le_inf le_rfl))
  rw [show ε / (ε / δ) = δ by field_simp [hε.ne', hδ.ne']] at hγ_le hγ_strict
  have hc_le_γ : c ≤ Φ γ := hc_lb γ hγ_mem
  obtain ⟨t, ht_high, ht_tan, ht_s⟩ := exists_high_slice_small_derivs_of_ekeland ha hJ hδ hγ_mem
    (by linarith) fun γ' hγ' ↦ (eq_or_ne γ' γ).elim (fun h ↦ by simp [h])
      fun hne ↦ (hγ_strict γ' hγ' hne).le
  have hΦγ_le : Φ γ ≤ c + ε :=
    (le_add_of_nonneg_right (mul_nonneg hδ.le dist_nonneg)).trans (hγ_le.trans hγ₀)
  exact ⟨(γ t).1, (γ t).2, t, (mem_augSpherePaths_iff.mp hγ_mem).1 t,
    (ContinuousMap.dist_apply_le_dist t).trans hγ_dist, by linarith,
    (le_ciSup (bddAbove_comp_Icc hJ.continuous γ) t).trans hΦγ_le, ht_tan, ht_s⟩

/-- **Quantitative Ekeland deformation lemma at `augSphereMountainPassLevel`.** -/
theorem exists_approx_critical_augSphere {T : X →L[ℝ] H} {a : ℝ} (ha : 0 < a)
    {J_tilde : X × ℝ → ℝ} (hJ : ContDiff ℝ 1 J_tilde) {u₀ u₁ : X} {ε δ : ℝ}
    {γ₀ : C(Icc (0 : ℝ) 1, X × ℝ)} (hγ₀_mem : γ₀ ∈ augSpherePaths T a u₀ u₁)
    (hε : 0 < ε) (hδ : 0 < δ)
    (hγ₀ : (⨆ t, J_tilde (γ₀ t)) ≤ augSphereMountainPassLevel T a u₀ u₁ J_tilde + ε)
    (hend : max (J_tilde (u₀, 0)) (J_tilde (u₁, 0)) <
      augSphereMountainPassLevel T a u₀ u₁ J_tilde - δ ^ 2) :
    ∃ (v : X) (s : ℝ) (t : Icc (0 : ℝ) 1),
      ‖T v‖ = a ∧ dist (v, s) (γ₀ t) ≤ ε / δ ∧
        augSphereMountainPassLevel T a u₀ u₁ J_tilde - δ ^ 2 ≤ J_tilde (v, s) ∧
        J_tilde (v, s) ≤ augSphereMountainPassLevel T a u₀ u₁ J_tilde + ε ∧
        ‖(fderiv ℝ (fun x ↦ J_tilde (x, s)) v).comp
          (LinearMap.ker
            (((InnerProductSpace.toDual ℝ H (T v) : H →L[ℝ] ℝ).comp T) : X →ₗ[ℝ] ℝ)).subtypeL‖
            ≤ 2 * δ ∧
        |deriv (fun r ↦ J_tilde (v, r)) s| ≤ 2 * δ :=
  exists_approx_critical_augSphere_at ha hJ hγ₀_mem
    (fun _ hγ ↦ augSphereMountainPassLevel_le_iSup hJ.continuous hγ) hε hδ hγ₀ hend

/-- Specialization of `Variational.exists_approx_critical_augSphere_at` when starting from an
unaugmented sphere path `η₀ ∈ spherePaths T a u₀ u₁`, yielding `dist v (η₀ t) ≤ ε / δ` and
`|s| ≤ ε / δ`. -/
theorem exists_approx_critical_augSphere_of_spherePath {T : X →L[ℝ] H} {a : ℝ} (ha : 0 < a)
    {J_tilde : X × ℝ → ℝ} (hJ : ContDiff ℝ 1 J_tilde) {u₀ u₁ : X} {c ε δ : ℝ}
    {η₀ : C(Icc (0 : ℝ) 1, X)} (hη₀_mem : η₀ ∈ spherePaths T a u₀ u₁)
    (hc_lb : ∀ γ ∈ augSpherePaths T a u₀ u₁, c ≤ ⨆ t, J_tilde (γ t))
    (hε : 0 < ε) (hδ : 0 < δ) (hη₀ : (⨆ t, J_tilde (η₀ t, 0)) ≤ c + ε)
    (hend : max (J_tilde (u₀, 0)) (J_tilde (u₁, 0)) < c - δ ^ 2) :
    ∃ (v : X) (s : ℝ) (t : Icc (0 : ℝ) 1),
      ‖T v‖ = a ∧ dist v (η₀ t) ≤ ε / δ ∧ |s| ≤ ε / δ ∧
        c - δ ^ 2 ≤ J_tilde (v, s) ∧ J_tilde (v, s) ≤ c + ε ∧
        ‖(fderiv ℝ (fun x ↦ J_tilde (x, s)) v).comp
          (LinearMap.ker
            (((InnerProductSpace.toDual ℝ H (T v) : H →L[ℝ] ℝ).comp T) : X →ₗ[ℝ] ℝ)).subtypeL‖
            ≤ 2 * δ ∧
        |deriv (fun r ↦ J_tilde (v, r)) s| ≤ 2 * δ := by
  obtain ⟨v, s, t, hTv, hdist, hlo, hhi, htan, hs⟩ := exists_approx_critical_augSphere_at ha hJ
    (liftSpherePath_mem_augSpherePaths hη₀_mem) hc_lb hε hδ
    (by simpa only [liftSpherePath_apply] using hη₀) hend
  rw [liftSpherePath_apply, Prod.dist_eq, Real.dist_eq, sub_zero] at hdist
  exact ⟨v, s, t, hTv, (le_max_left _ _).trans hdist, (le_max_right _ _).trans hdist,
    hlo, hhi, htan, hs⟩

/-- **Sequence-based augmented Palais--Smale theorem on Hilbert $T$-spheres.** Given a sequence
of sphere paths `η n ∈ spherePaths T a u₀ (u₁ n)` whose maxima converge to `c`, with `c` bounding
every augmented path from below and a uniform endpoint gap eventually below `c`, there exists a
Palais--Smale sequence `(v n, s n)` on `linearSphere T a × ℝ` with `s n → 0`,
`dist (v n) (η n (t n)) → 0`, `J_tilde (v n, s n) → c`, vanishing tangent derivative norm, and
`∂_s J_tilde (v n, s n) → 0`. -/
theorem exists_ps_seq_augSphere_of_seq {T : X →L[ℝ] H} {a : ℝ} (ha : 0 < a)
    {J_tilde : X × ℝ → ℝ} (hJ : ContDiff ℝ 1 J_tilde) {u₀ : X} {u₁ : ℕ → X}
    {η : ℕ → C(Icc (0 : ℝ) 1, X)} (hη : ∀ n, η n ∈ spherePaths T a u₀ (u₁ n)) {c : ℝ}
    (hc_lb : ∀ n, ∀ γ ∈ augSpherePaths T a u₀ (u₁ n), c ≤ ⨆ t, J_tilde (γ t))
    (hlim : Tendsto (fun n ↦ ⨆ t, J_tilde (η n t, 0)) atTop (𝓝 c))
    (hgap : ∃ α < c, J_tilde (u₀, 0) ≤ α ∧ ∀ᶠ n in atTop, J_tilde (u₁ n, 0) ≤ α) :
    ∃ (v : ℕ → X) (s : ℕ → ℝ) (t : ℕ → Icc (0 : ℝ) 1),
      (∀ n, ‖T (v n)‖ = a) ∧
      Tendsto s atTop (𝓝 0) ∧
      Tendsto (fun n ↦ dist (v n) (η n (t n))) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ J_tilde (v n, s n)) atTop (𝓝 c) ∧
      Tendsto (fun n ↦ ‖(fderiv ℝ (fun x ↦ J_tilde (x, s n)) (v n)).comp
        (LinearMap.ker
          (((InnerProductSpace.toDual ℝ H (T (v n)) : H →L[ℝ] ℝ).comp T) :
            X →ₗ[ℝ] ℝ)).subtypeL‖) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ deriv (fun r ↦ J_tilde (v n, r)) (s n)) atTop (𝓝 0) := by
  classical
  obtain ⟨α, hα_lt, hα₀, hα_ev⟩ := hgap
  let e : ℕ → ℝ := fun n ↦ max 0 ((⨆ t, J_tilde (η n t, 0)) - c) + ((n : ℝ) + 1)⁻¹ ^ 2
  have he_pos (n : ℕ) : 0 < e n :=
    add_pos_of_nonneg_of_pos (le_max_left _ _) (sq_pos_of_pos (inv_pos.mpr (by positivity)))
  have he_bound (n : ℕ) : (⨆ t, J_tilde (η n t, 0)) ≤ c + e n :=
    by linarith [le_max_right 0 ((⨆ t, J_tilde (η n t, 0)) - c), sq_nonneg ((n : ℝ) + 1)⁻¹]
  have he_lim : Tendsto e atTop (𝓝 0) := by
    have hsub : Tendsto (fun n ↦ (⨆ t, J_tilde (η n t, 0)) - c) atTop (𝓝 0) := by
      simpa only [sub_self] using hlim.sub_const c
    have hmax := (tendsto_const_nhds (x := (0 : ℝ))).max hsub
    rw [max_self (0 : ℝ)] at hmax
    simpa only [zero_add, zero_pow two_ne_zero] using hmax.add (tendsto_inv_add_one_nat.pow 2)
  let m₀ : ℝ := (c - α) / 2
  have hm₀_pos : 0 < m₀ := by dsimp [m₀]; linarith
  let δ : ℕ → ℝ := fun n ↦ min (√(e n)) (√m₀)
  have hδ_pos (n : ℕ) : 0 < δ n := lt_min (Real.sqrt_pos.mpr (he_pos n)) (Real.sqrt_pos.mpr hm₀_pos)
  have hδ_sq_lt (n : ℕ) : δ n ^ 2 < c - α := by
    have h2 : δ n ^ 2 ≤ m₀ := by
      nlinarith [Real.sq_sqrt hm₀_pos.le, (hδ_pos n).le, min_le_right √(e n) √m₀]
    dsimp [m₀] at h2; linarith
  have hsqrt_lim : Tendsto (fun n ↦ √(e n)) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp he_lim; rwa [Real.sqrt_zero] at h
  have hδ_lim : Tendsto δ atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      hsqrt_lim (fun n ↦ (hδ_pos n).le) (fun n ↦ min_le_left _ _)
  have he_div_δ_lim : Tendsto (fun n ↦ e n / δ n) atTop (𝓝 0) := by
    refine hsqrt_lim.congr' ?_
    filter_upwards [he_lim.eventually (gt_mem_nhds hm₀_pos)] with n hn
    dsimp only [δ]; rw [min_eq_left (Real.sqrt_le_sqrt hn.le), Real.div_sqrt]
  have hu₀_norm : ‖T u₀‖ = a := by simpa only [(hη 0).2.1] using (hη 0).1 ⟨0, by simp⟩
  have hstep (n : ℕ) : ∃ (v : X) (s : ℝ) (t : Icc (0 : ℝ) 1),
      ‖T v‖ = a ∧ (J_tilde (u₁ n, 0) ≤ α →
        dist v (η n t) ≤ e n / δ n ∧ |s| ≤ e n / δ n ∧
          c - δ n ^ 2 ≤ J_tilde (v, s) ∧ J_tilde (v, s) ≤ c + e n ∧
          ‖(fderiv ℝ (fun x ↦ J_tilde (x, s)) v).comp
            (LinearMap.ker
              (((InnerProductSpace.toDual ℝ H (T v) : H →L[ℝ] ℝ).comp T) :
                X →ₗ[ℝ] ℝ)).subtypeL‖ ≤ 2 * δ n ∧
          |deriv (fun r ↦ J_tilde (v, r)) s| ≤ 2 * δ n) := by
    by_cases hn : J_tilde (u₁ n, 0) ≤ α
    · obtain ⟨v, s, t, hTv, hdv, hds, hlo, hhi, htan, hder⟩ :=
        exists_approx_critical_augSphere_of_spherePath ha hJ (hη n) (hc_lb n) (he_pos n) (hδ_pos n)
          (he_bound n) (lt_of_le_of_lt (max_le hα₀ hn) (by linarith [hδ_sq_lt n]))
      exact ⟨v, s, t, hTv, fun _ ↦ ⟨hdv, hds, hlo, hhi, htan, hder⟩⟩
    · exact ⟨u₀, 0, ⟨0, by simp⟩, hu₀_norm, fun h ↦ (hn h).elim⟩
  choose v s t hv_sph hv_prop using hstep
  have hsub_lim : Tendsto (fun n ↦ c - δ n ^ 2) atTop (𝓝 c) := by
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] using
      (tendsto_const_nhds (x := c)).sub (hδ_lim.pow 2)
  have hadd_lim : Tendsto (fun n ↦ c + e n) atTop (𝓝 c) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := c)).add he_lim
  have h2δ_lim : Tendsto (fun n ↦ 2 * δ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hδ_lim.const_mul 2
  refine ⟨v, s, t, hv_sph, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tendsto_zero_iff_abs_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he_div_δ_lim
      (Eventually.of_forall fun _ ↦ abs_nonneg _) (hα_ev.mono fun n hn ↦ (hv_prop n hn).2.1)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he_div_δ_lim
      (Eventually.of_forall fun _ ↦ dist_nonneg) (hα_ev.mono fun n hn ↦ (hv_prop n hn).1)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hsub_lim hadd_lim
      (hα_ev.mono fun n hn ↦ (hv_prop n hn).2.2.1) (hα_ev.mono fun n hn ↦ (hv_prop n hn).2.2.2.1)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2δ_lim
      (Eventually.of_forall fun _ ↦ ContinuousLinearMap.opNorm_nonneg _)
      (hα_ev.mono fun n hn ↦ (hv_prop n hn).2.2.2.2.1)
  · rw [tendsto_zero_iff_abs_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2δ_lim
      (Eventually.of_forall fun _ ↦ abs_nonneg _) (hα_ev.mono fun n hn ↦ (hv_prop n hn).2.2.2.2.2)

/-- **Fixed-endpoint augmented Palais--Smale sequence theorem (Jeanjean).**
Assuming `augSphereMountainPassLevel T a u₀ u₁ J_tilde` equals `sphereMountainPassLevel` of
`x ↦ J_tilde (x, 0)` and lies strictly above `max (J_tilde (u₀, 0)) (J_tilde (u₁, 0))`, there exists
a Palais--Smale sequence `(v n, s n)` on `linearSphere T a × ℝ` with `s n → 0` at level
`augSphereMountainPassLevel T a u₀ u₁ J_tilde`. -/
theorem exists_ps_seq_augSphere {T : X →L[ℝ] H} {a : ℝ} (ha : 0 < a)
    {J_tilde : X × ℝ → ℝ} (hJ : ContDiff ℝ 1 J_tilde) {u₀ u₁ : X}
    (hne : (spherePaths T a u₀ u₁).Nonempty)
    (hc_eq : augSphereMountainPassLevel T a u₀ u₁ J_tilde =
      sphereMountainPassLevel T a u₀ u₁ (fun x ↦ J_tilde (x, 0)))
    (hend : max (J_tilde (u₀, 0)) (J_tilde (u₁, 0)) <
      augSphereMountainPassLevel T a u₀ u₁ J_tilde) :
    ∃ (v : ℕ → X) (s : ℕ → ℝ), (∀ n, ‖T (v n)‖ = a) ∧ Tendsto s atTop (𝓝 0) ∧
      Tendsto (fun n ↦ J_tilde (v n, s n)) atTop
        (𝓝 (augSphereMountainPassLevel T a u₀ u₁ J_tilde)) ∧
      Tendsto (fun n ↦ ‖(fderiv ℝ (fun x ↦ J_tilde (x, s n)) (v n)).comp
        (LinearMap.ker
          (((InnerProductSpace.toDual ℝ H (T (v n)) : H →L[ℝ] ℝ).comp T) :
            X →ₗ[ℝ] ℝ)).subtypeL‖) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ deriv (fun r ↦ J_tilde (v n, r)) (s n)) atTop (𝓝 0) := by
  obtain ⟨η, hη_mem, hlim⟩ := exists_tendsto_iSup_of_eq_sInf hne
    (hJ.continuous.comp (continuous_id.prodMk continuous_const)) u₀
    (fun _ hγ ↦ (mem_spherePaths_iff.mp hγ).2.1) hc_eq
  obtain ⟨v, s, -, hv, hs, -, hval, htan, hder⟩ := exists_ps_seq_augSphere_of_seq ha hJ hη_mem
    (fun _ _ hγ ↦ augSphereMountainPassLevel_le_iSup hJ.continuous hγ) hlim
    ⟨max (J_tilde (u₀, 0)) (J_tilde (u₁, 0)), hend, le_max_left _ _,
      Eventually.of_forall fun _ ↦ le_max_right _ _⟩
  exact ⟨v, s, hv, hs, hval, htan, hder⟩

/-- **Variable-right-endpoint augmented Palais--Smale sequence theorem (Chen--Tang).**
Given a target right-endpoint set `U₁ : Set X` with `(spherePathsTo T a u₀ U₁).Nonempty`,
`augSphereMountainPassLevelTo T a u₀ U₁ J_tilde = sphereMountainPassLevelTo ...`, and a uniform
gap `∃ α < c, J_tilde (u₀, 0) ≤ α ∧ ∀ u₁ ∈ U₁, J_tilde (u₁, 0) ≤ α`, there exists a Palais--Smale
sequence `(v n, s n)` on `linearSphere T a × ℝ` with `s n → 0` at level
`augSphereMountainPassLevelTo T a u₀ U₁ J_tilde`. -/
theorem exists_ps_seq_augSphereTo {T : X →L[ℝ] H} {a : ℝ} (ha : 0 < a)
    {J_tilde : X × ℝ → ℝ} (hJ : ContDiff ℝ 1 J_tilde) {u₀ : X} {U₁ : Set X}
    (hne : (spherePathsTo T a u₀ U₁).Nonempty)
    (hc_eq : augSphereMountainPassLevelTo T a u₀ U₁ J_tilde =
      sphereMountainPassLevelTo T a u₀ U₁ (fun x ↦ J_tilde (x, 0)))
    (hgap : ∃ α < augSphereMountainPassLevelTo T a u₀ U₁ J_tilde,
      J_tilde (u₀, 0) ≤ α ∧ ∀ u₁ ∈ U₁, J_tilde (u₁, 0) ≤ α) :
    ∃ (v : ℕ → X) (s : ℕ → ℝ), (∀ n, ‖T (v n)‖ = a) ∧ Tendsto s atTop (𝓝 0) ∧
      Tendsto (fun n ↦ J_tilde (v n, s n)) atTop
        (𝓝 (augSphereMountainPassLevelTo T a u₀ U₁ J_tilde)) ∧
      Tendsto (fun n ↦ ‖(fderiv ℝ (fun x ↦ J_tilde (x, s n)) (v n)).comp
        (LinearMap.ker
          (((InnerProductSpace.toDual ℝ H (T (v n)) : H →L[ℝ] ℝ).comp T) :
            X →ₗ[ℝ] ℝ)).subtypeL‖) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ deriv (fun r ↦ J_tilde (v n, r)) (s n)) atTop (𝓝 0) := by
  have hbdd_aug : BddBelow {s | ∃ γ ∈ augSpherePathsTo T a u₀ U₁, s = ⨆ t, J_tilde (γ t)} :=
    ⟨J_tilde (u₀, 0), by
      rintro _ ⟨γ, hγ, rfl⟩
      rw [← (mem_augSpherePathsTo_iff.mp hγ).2.1]
      exact le_ciSup (bddAbove_comp_Icc hJ.continuous γ) ⟨0, by simp⟩⟩
  obtain ⟨η, hη_mem, hlim⟩ := exists_tendsto_iSup_of_eq_sInf hne
    (hJ.continuous.comp (continuous_id.prodMk continuous_const)) u₀
    (fun _ hγ ↦ (mem_spherePathsTo_iff.mp hγ).2.1) hc_eq
  let u₁ : ℕ → X := fun n ↦ η n ⟨1, by simp⟩
  have hη_sph (n : ℕ) : η n ∈ spherePaths T a u₀ (u₁ n) :=
    ⟨(mem_spherePathsTo_iff.mp (hη_mem n)).1, (mem_spherePathsTo_iff.mp (hη_mem n)).2.1, rfl⟩
  have hc_lb (n : ℕ) (γ : C(Icc (0 : ℝ) 1, X × ℝ)) (hγ : γ ∈ augSpherePaths T a u₀ (u₁ n)) :
      augSphereMountainPassLevelTo T a u₀ U₁ J_tilde ≤ ⨆ t, J_tilde (γ t) := by
    rw [augSphereMountainPassLevelTo_def]
    refine csInf_le hbdd_aug ⟨γ, ?_, rfl⟩
    rw [mem_augSpherePaths_iff] at hγ
    exact ⟨hγ.1, hγ.2.1, hγ.2.2 ▸ (mem_spherePathsTo_iff.mp (hη_mem n)).2.2,
      congrArg Prod.snd hγ.2.2⟩
  obtain ⟨α, hα_lt, hα₀, hα_U₁⟩ := hgap
  obtain ⟨v, s, -, hv, hs, -, hval, htan, hder⟩ := exists_ps_seq_augSphere_of_seq ha hJ hη_sph
    hc_lb hlim ⟨α, hα_lt, hα₀, Eventually.of_forall fun n ↦
      hα_U₁ (u₁ n) (mem_spherePathsTo_iff.mp (hη_mem n)).2.2⟩
  exact ⟨v, s, hv, hs, hval, htan, hder⟩

/-- **General path-family augmented Palais--Smale sequence theorem.** Given any path family
`paths : Set C(Set.Icc (0 : ℝ) 1, X × ℝ)` containing `augSpherePaths T a u₀ (γ ⟨1, _⟩).1` for
every `γ ∈ paths`, with `c := sInf {s | ∃ γ ∈ paths, s = ⨆ t, J_tilde (γ t)}` bounded below and
approximated by a sequence `γ_seq n ∈ paths` with zero `s`-coordinate and uniformly separated
endpoints, there exists a Palais--Smale sequence `(v n, s n)` on `linearSphere T a × ℝ` with
`s n → 0` at level `c`. -/
theorem exists_ps_seq_augSphere_of_paths {T : X →L[ℝ] H} {a : ℝ} (ha : 0 < a)
    {J_tilde : X × ℝ → ℝ} (hJ : ContDiff ℝ 1 J_tilde) {u₀ : X}
    {paths : Set C(Icc (0 : ℝ) 1, X × ℝ)}
    (hpaths_sph : ∀ γ ∈ paths, (∀ t, ‖T (γ t).1‖ = a) ∧ γ ⟨0, by simp⟩ = (u₀, 0))
    (hpaths_aug : ∀ γ ∈ paths, augSpherePaths T a u₀ (γ ⟨1, by simp⟩).1 ⊆ paths)
    {γ_seq : ℕ → C(Icc (0 : ℝ) 1, X × ℝ)} (hγ_mem : ∀ n, γ_seq n ∈ paths)
    (hγ_s0 : ∀ n t, (γ_seq n t).2 = 0)
    (hbdd : BddBelow {s | ∃ γ ∈ paths, s = ⨆ t, J_tilde (γ t)})
    (hlim : Tendsto (fun n ↦ ⨆ t, J_tilde (γ_seq n t)) atTop
      (𝓝 (sInf {s | ∃ γ ∈ paths, s = ⨆ t, J_tilde (γ t)})))
    (hgap : ∃ α < sInf {s | ∃ γ ∈ paths, s = ⨆ t, J_tilde (γ t)},
      J_tilde (u₀, 0) ≤ α ∧ ∀ᶠ n in atTop, J_tilde ((γ_seq n ⟨1, by simp⟩).1, 0) ≤ α) :
    ∃ (v : ℕ → X) (s : ℕ → ℝ), (∀ n, ‖T (v n)‖ = a) ∧ Tendsto s atTop (𝓝 0) ∧
      Tendsto (fun n ↦ J_tilde (v n, s n)) atTop
        (𝓝 (sInf {s | ∃ γ ∈ paths, s = ⨆ t, J_tilde (γ t)})) ∧
      Tendsto (fun n ↦ ‖(fderiv ℝ (fun x ↦ J_tilde (x, s n)) (v n)).comp
        (LinearMap.ker
          (((InnerProductSpace.toDual ℝ H (T (v n)) : H →L[ℝ] ℝ).comp T) :
            X →ₗ[ℝ] ℝ)).subtypeL‖) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ deriv (fun r ↦ J_tilde (v n, r)) (s n)) atTop (𝓝 0) := by
  let η : ℕ → C(Icc (0 : ℝ) 1, X) :=
    fun n ↦ ⟨fun t ↦ (γ_seq n t).1, continuous_fst.comp (γ_seq n).continuous⟩
  let u₁ : ℕ → X := fun n ↦ (γ_seq n ⟨1, by simp⟩).1
  have hη_mem (n : ℕ) : η n ∈ spherePaths T a u₀ (u₁ n) :=
    ⟨(hpaths_sph (γ_seq n) (hγ_mem n)).1,
      by change (γ_seq n ⟨0, by simp⟩).1 = u₀; rw [(hpaths_sph (γ_seq n) (hγ_mem n)).2], rfl⟩
  have hlim' : Tendsto (fun n ↦ ⨆ t, J_tilde (η n t, 0)) atTop
      (𝓝 (sInf {s | ∃ γ ∈ paths, s = ⨆ t, J_tilde (γ t)})) := hlim.congr fun n ↦ iSup_congr
    fun t ↦ by
      change J_tilde ((γ_seq n t).1, (γ_seq n t).2) = J_tilde ((γ_seq n t).1, 0)
      rw [hγ_s0]
  obtain ⟨v, s, -, hv, hs, -, hval, htan, hder⟩ := exists_ps_seq_augSphere_of_seq ha hJ hη_mem
    (fun n γ hγ ↦ csInf_le hbdd ⟨γ, hpaths_aug (γ_seq n) (hγ_mem n) hγ, rfl⟩) hlim' hgap
  exact ⟨v, s, hv, hs, hval, htan, hder⟩

end AugmentedDeformation

/-! ### Finite-dimensional Euclidean sphere non-vacuity witnesses -/

section EuclideanSphereWitness

/-- Concrete Euclidean verification of `Variational.norm_sub_lagrangeMultiplier_smul_eq` on
`X = EuclideanSpace ℝ (Fin 2)`: for `dΨ = proj 0` (Riesz dual of `(1, 0)`) and
`dJ = proj 0 + 2 • proj 1`, `lagrangeMultiplier dJ dΨ = 1` and
`‖dJ - lagrangeMultiplier dJ dΨ • dΨ‖ = ‖dJ.comp (LinearMap.ker (dΨ : _ →ₗ[ℝ] ℝ)).subtypeL‖ = 2`. -/
theorem unitCircleWitness_lagrangeMultiplier :
    let dΨ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
    let dJ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + (2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
    lagrangeMultiplier dJ dΨ = 1 ∧
      ‖dJ - lagrangeMultiplier dJ dΨ • dΨ‖ =
        ‖dJ.comp (LinearMap.ker (dΨ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ)).subtypeL‖ ∧
      ‖dJ.comp (LinearMap.ker (dΨ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ)).subtypeL‖ = 2 := by
  intro dΨ dJ
  have hdΨ_ne : dΨ ≠ 0 := fun h0 ↦ by
    have hev := DFunLike.congr_fun h0 (WithLp.toLp 2 ![1, 0]); simp [dΨ] at hev
  have hz₀ : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm dΨ =
      WithLp.toLp 2 ![1, 0] := by
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
    rw [LinearIsometryEquiv.apply_symm_apply]; ext x
    simp only [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_one, mul_zero, add_zero, dΨ, EuclideanSpace.coe_proj]
  have hlam : lagrangeMultiplier dJ dΨ = 1 := by
    rw [lagrangeMultiplier_def, hz₀, show ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2
      = 1 by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num, div_one]; simp [dJ]
  have hker_norm :
      ‖dJ.comp (LinearMap.ker (dΨ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ)).subtypeL‖ = 2 := by
    rw [← norm_sub_lagrangeMultiplier_smul_eq hdΨ_ne, hlam, one_smul,
      show dJ - dΨ = (2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) by ext x; simp [dJ, dΨ]]
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
      simp only [smul_apply, smul_eq_mul, EuclideanSpace.coe_proj, Real.norm_eq_abs, abs_mul,
        abs_two]
      have hx1 : |x 1| ≤ ‖x‖ := by
        have hsq : |x 1| ^ 2 ≤ ‖x‖ ^ 2 := by
          rw [sq_abs, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; linarith [sq_nonneg (x 0)]
        nlinarith [abs_nonneg (x 1), norm_nonneg x]
      linarith
    · let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
      have he₁ : ‖e₁‖ = 1 := by
        have hsq : ‖e₁‖ ^ 2 = 1 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num [e₁]
        nlinarith [norm_nonneg e₁]
      have hev := (((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).le_opNorm e₁)
      rw [he₁, mul_one] at hev; simpa [e₁] using hev
  exact ⟨hlam, norm_sub_lagrangeMultiplier_smul_eq hdΨ_ne, hker_norm⟩

private noncomputable def unitCircleArc : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 2)) where
  toFun t := WithLp.toLp 2 ![Real.cos (Real.pi * t), Real.sin (Real.pi * t)]
  continuous_toFun := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.comp
    (continuous_pi fun i ↦ by
      fin_cases i
      · exact Real.continuous_cos.comp (continuous_const.mul continuous_subtypeVal)
      · exact Real.continuous_sin.comp (continuous_const.mul continuous_subtypeVal))

private lemma unitCircleArc_mem_spherePaths :
    unitCircleArc ∈ spherePaths (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) 1
      (WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 ![-1, 0]) := by
  refine ⟨fun t ↦ ?_, ?_, ?_⟩
  · have hsq : ‖unitCircleArc t‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; exact Real.cos_sq_add_sin_sq _
    simp only [ContinuousLinearMap.id_apply]; nlinarith [norm_nonneg (unitCircleArc t)]
  · ext i; fin_cases i <;>
      [change Real.cos (Real.pi * 0) = 1; change Real.sin (Real.pi * 0) = 0] <;> simp
  · ext i; fin_cases i <;>
      [change Real.cos (Real.pi * 1) = -1; change Real.sin (Real.pi * 1) = 0] <;> simp

/-- Nonemptiness witness on `EuclideanSpace ℝ (Fin 2)` (`T = id`, `a = 1`): the semicircular arc
between `(1, 0)` and `(-1, 0)` inhabits both `Variational.spherePaths` and
`Variational.augSpherePaths`. -/
theorem unitCircleWitness_augSpherePaths_nonempty :
    (spherePaths (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) 1
      (WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 ![-1, 0])).Nonempty ∧
    (augSpherePaths (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) 1
      (WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 ![-1, 0])).Nonempty :=
  ⟨⟨unitCircleArc, unitCircleArc_mem_spherePaths⟩,
    ⟨liftSpherePath unitCircleArc, liftSpherePath_mem_augSpherePaths unitCircleArc_mem_spherePaths⟩⟩

/-- Active non-vacuity witness for `Variational.exists_ps_seq_augSphere` on `S¹ ⊂ ℝ²` with
`J_tilde ((x, y), s) = y ^ 2 + s ^ 2` between `(1, 0)` and `(-1, 0)`, verifying exact minimax level
`1`, strict endpoint separation `0 < 1`, and existence of an augmented sphere Palais--Smale
sequence with `s n → 0`. -/
theorem unitCircleWitness_ps_seq :
    let T := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let u₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let u₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
    let J_tilde : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun p ↦ p.1 1 ^ 2 + p.2 ^ 2
    augSphereMountainPassLevel T 1 u₀ u₁ J_tilde = 1 ∧
      max (J_tilde (u₀, 0)) (J_tilde (u₁, 0)) < augSphereMountainPassLevel T 1 u₀ u₁ J_tilde ∧
      ∃ (v : ℕ → EuclideanSpace ℝ (Fin 2)) (s : ℕ → ℝ),
        (∀ n, ‖T (v n)‖ = 1) ∧ Tendsto s atTop (𝓝 0) ∧
        Tendsto (fun n ↦ J_tilde (v n, s n)) atTop (𝓝 1) := by
  intro T u₀ u₁ J_tilde
  have hJ_contDiff : ContDiff ℝ 1 J_tilde :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_fst).pow 2).add
      (contDiff_snd.pow 2)
  have h_lower_aug (γ : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 2) × ℝ))
      (hγ : γ ∈ augSpherePaths T 1 u₀ u₁) : 1 ≤ ⨆ t, J_tilde (γ t) := by
    rw [mem_augSpherePaths_iff] at hγ
    let f : ℝ → ℝ := fun r ↦ (γ (projIcc (0 : ℝ) 1 zero_le_one r)).1 0
    have hf_cont : Continuous f := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
      (continuous_fst.comp (γ.continuous.comp continuous_projIcc))
    have hf₀ : f 0 = 1 := by
      change (γ (projIcc (0 : ℝ) 1 zero_le_one 0)).1 0 = 1; rw [projIcc_left, hγ.2.1]; simp [u₀]
    have hf₁ : f 1 = -1 := by
      change (γ (projIcc (0 : ℝ) 1 zero_le_one 1)).1 0 = -1; rw [projIcc_right, hγ.2.2]; simp [u₁]
    obtain ⟨r, hr, hfr⟩ := intermediate_value_Icc' zero_le_one hf_cont.continuousOn
      (by rw [hf₀, hf₁]; norm_num : (0 : ℝ) ∈ Icc (f 1) (f 0))
    let t : Icc (0 : ℝ) 1 := ⟨r, hr⟩
    have ht0 : (γ t).1 0 = 0 := by simpa only [f, projIcc_of_mem zero_le_one hr] using hfr
    have hsq : (γ t).1 1 ^ 2 = 1 := by
      have h1 : ‖(γ t).1‖ ^ 2 = 1 := by rw [show ‖(γ t).1‖ = 1 from hγ.1 t]; norm_num
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, ht0] at h1; linarith
    have hJ_ge : 1 ≤ J_tilde (γ t) := by
      change 1 ≤ (γ t).1 1 ^ 2 + (γ t).2 ^ 2; linarith [sq_nonneg (γ t).2]
    exact hJ_ge.trans (le_ciSup (bddAbove_comp_Icc hJ_contDiff.continuous γ) t)
  have h_upper_sph : sphereMountainPassLevel T 1 u₀ u₁ (fun x ↦ J_tilde (x, 0)) ≤ 1 := by
    have hbdd : BddBelow {s | ∃ η ∈ spherePaths T 1 u₀ u₁, s = ⨆ t, J_tilde (η t, 0)} := ⟨0, by
      rintro _ ⟨η, _, rfl⟩
      exact le_ciSup_of_le (bddAbove_comp_Icc (hJ_contDiff.continuous.comp
        (continuous_id.prodMk continuous_const)) η) ⟨0, by simp⟩ (by positivity)⟩
    refine (csInf_le hbdd ⟨unitCircleArc, unitCircleArc_mem_spherePaths, rfl⟩).trans (ciSup_le ?_)
    intro t; change Real.sin (Real.pi * t) ^ 2 + 0 ^ 2 ≤ 1
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] using
      Real.sin_sq_le_one (Real.pi * t)
  have h_lower_aug_lvl : 1 ≤ augSphereMountainPassLevel T 1 u₀ u₁ J_tilde :=
    le_csInf ⟨_, liftSpherePath unitCircleArc,
      liftSpherePath_mem_augSpherePaths unitCircleArc_mem_spherePaths, rfl⟩
      (by rintro _ ⟨γ, hγ, rfl⟩; exact h_lower_aug γ hγ)
  have h_le_sph := augSphereMountainPassLevel_le_sphereMountainPassLevel hJ_contDiff.continuous
    ⟨unitCircleArc, unitCircleArc_mem_spherePaths⟩
  have hlvl_eq : augSphereMountainPassLevel T 1 u₀ u₁ J_tilde = 1 :=
    le_antisymm (h_le_sph.trans h_upper_sph) h_lower_aug_lvl
  have h_eq : augSphereMountainPassLevel T 1 u₀ u₁ J_tilde =
      sphereMountainPassLevel T 1 u₀ u₁ (fun x ↦ J_tilde (x, 0)) :=
    le_antisymm h_le_sph (h_upper_sph.trans hlvl_eq.symm.le)
  have hend : max (J_tilde (u₀, 0)) (J_tilde (u₁, 0)) <
      augSphereMountainPassLevel T 1 u₀ u₁ J_tilde := by rw [hlvl_eq]; norm_num [J_tilde, u₀, u₁]
  obtain ⟨v, s, hv, hs, hval, -, -⟩ := exists_ps_seq_augSphere zero_lt_one hJ_contDiff
    ⟨unitCircleArc, unitCircleArc_mem_spherePaths⟩ h_eq hend
  have hval' : Tendsto (fun n ↦ J_tilde (v n, s n)) atTop (𝓝 1) := by
    dsimp only [T, u₀, u₁, J_tilde] at hlvl_eq hval; rw [hlvl_eq] at hval; exact hval
  exact ⟨hlvl_eq, hend, v, s, hv, hs, hval'⟩

end EuclideanSphereWitness
end Variational
