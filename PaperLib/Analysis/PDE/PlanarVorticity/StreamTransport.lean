/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.IncompressibleVorticity.Basic
public import PaperLib.Analysis.PDE.PlanarBiotSavart
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Planar Streamfunction Reconstruction and 2D Vorticity Transport Calculus

Under standard Lean axioms, this module develops two-dimensional streamfunction–velocity
reconstruction (`curlStreamVel`), classical 2D vorticity transport calculus derived from
`TauCeti.PDE.IsClassicalNavierStokesOn`, the 3D scalar-potential obstruction, and the unsteady
Taylor–Green vortex witness on `EuclideanSpace ℝ (Fin 2)`.

## Main definitions

* `PaperLib.PlanarVorticity.curlStreamVel`: planar streamfunction–velocity reconstruction
  `φ ↦ EuclideanSpace.curl2Dₗᵢ (gradient φ x) = (∂₁ φ(x), -∂₀ φ(x))`.
* `PaperLib.PlanarVorticity.planarMaterialDeriv`: planar material derivative
  `∂_t ω + ⟨u, ∇ ω⟩`.
* `PaperLib.PlanarVorticity.taylorGreenStream`, `PaperLib.PlanarVorticity.taylorGreenVel`,
  `PaperLib.PlanarVorticity.taylorGreenPressure`, `PaperLib.PlanarVorticity.taylorGreenVorticity`:
  explicit unsteady two-dimensional Taylor–Green vortex fields.

## Main results

* `PaperLib.PlanarVorticity.pointwiseDiv_curlStreamVel_eq_zero`,
  `PaperLib.PlanarVorticity.isClassicalDivergenceFreeOn_curlStreamVel`,
  `PaperLib.PlanarVorticity.scalarCurl2D_curlStreamVel_eq_neg_laplacian`,
  `PaperLib.PlanarVorticity.scalarCurl2D_curlStreamVel_eq_of_laplacian_eq_neg`,
  `PaperLib.PlanarVorticity.stream_eq_on_segment_of_inner_normal_eq_zero`: divergence-freeness,
  Poisson vorticity recovery, and tangential constancy of reconstructed streamfunction velocities.
* `PaperLib.PlanarVorticity.scalarCurl2D_gradient_eq_zero`,
  `PaperLib.PlanarVorticity.scalarCurl2D_directionalConvection_self`,
  `PaperLib.PlanarVorticity.scalarCurl2D_directionalConvection_self_of_div_zero`,
  `PaperLib.PlanarVorticity.scalarCurl2D_laplacian`,
  `PaperLib.PlanarVorticity.deriv_time_scalarCurl2D_comm`,
  `PaperLib.PlanarVorticity.vorticity_transport_2d_of_isClassicalNavierStokesOn`,
  `PaperLib.PlanarVorticity.scalarCurl2D_navierStokes_residual_eq_zero_of_vorticity_transport`,
  `PaperLib.PlanarVorticity.exists_divergenceFree_3d_not_planarStream_and_curl_nonzero`:
  2D vorticity transport derivation from classical Navier–Stokes and 3D scalar-stream obstruction.
* `PaperLib.PlanarVorticity.taylorGreen_isClassicalNavierStokesOn`,
  `PaperLib.PlanarVorticity.taylorGreen_satisfies_vorticity_transport`,
  `PaperLib.PlanarVorticity.taylorGreen_laplacian_stream_eq_neg_vorticity`,
  `PaperLib.PlanarVorticity.taylorGreenVorticity_zero_zero`,
  `PaperLib.PlanarVorticity.taylorGreenVorticity_zero_zero_ne_zero`,
  `PaperLib.PlanarVorticity.not_isClassicalDivergenceFreeOn_id_2d`,
  `PaperLib.PlanarVorticity.not_eventuallyEq_curlStreamVel_id_2d`: unsteady Taylor–Green vortex
  verification and radial dilation sharpness obstructions.

## References

* A. J. Majda and A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University
  Press, 2001, `doi:10.1017/cbo9780511613203`.
* C. Marchioro and M. Pulvirenti, *Mathematical Theory of Incompressible Nonviscous Fluids*,
  Springer, 1994, `doi:10.1007/978-1-4612-4284-0`.
* V. I. Yudovich, *Non-stationary flow of an ideal incompressible liquid*, USSR Comput. Math.
  Math. Phys. **3** (1963), no. 6, 1407–1456, `doi:10.1016/0041-5553(63)90247-7`.
* M. E. Brachet, D. Meiron, S. Orszag, B. Nickel, R. Morf, and U. Frisch, *The Taylor–Green
  vortex and fully developed turbulence*, J. Stat. Phys. **34** (1984), no. 5–6, 1049–1063,
  `doi:10.1007/bf01009458`.
* Yusuke Imoto, *Numerical Computation of High Reynolds Number Cavity Flow Using SPH Method with
  Stream Function and Vorticity Formulation*, arXiv:2408.09331 (2024) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

namespace PaperLib.PlanarVorticity

open Filter InnerProductSpace Laplacian PaperLib.PDE Set TauCeti.PDE
open scoped Gradient InnerProductSpace Topology

private abbrev Vec2 := EuclideanSpace ℝ (Fin 2)

/-! ### Private planar calculus helpers -/

private lemma vec2_ext {u v : Vec2} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; fin_cases i <;> [exact h0; exact h1]

private lemma vec2_eq_sum_single (v : Vec2) :
    v = v 0 • EuclideanSpace.single (0 : Fin 2) 1 +
      v 1 • EuclideanSpace.single (1 : Fin 2) 1 := vec2_ext (by simp) (by simp)

private lemma grad_vec2_coord (f : Vec2 → ℝ) (x : Vec2) (i : Fin 2) :
    gradient f x i = fderiv ℝ f x (EuclideanSpace.single i 1) := by
  have h : ⟪gradient f x, EuclideanSpace.single i 1⟫_ℝ =
      fderiv ℝ f x (EuclideanSpace.single i 1) := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  rw [← h, PiLp.inner_apply, Fin.sum_univ_two]; fin_cases i <;> simp

private lemma fderiv_vec2_coord {u : Vec2 → Vec2} {x : Vec2}
    (hu : DifferentiableAt ℝ u x) (i : Fin 2) (v : Vec2) :
    fderiv ℝ (fun y ↦ u y i) x v = fderiv ℝ u x v i := by
  have hcomp : (fun y ↦ u y i) = (EuclideanSpace.proj (𝕜 := ℝ) i) ∘ u := rfl
  rw [hcomp, fderiv_comp x (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt hu,
    (EuclideanSpace.proj (𝕜 := ℝ) i).fderiv]; rfl

private lemma fderiv_coord_partial_vec2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Vec2 → E} {x : Vec2} (hu : DifferentiableAt ℝ (fderiv ℝ u) x) (v w : Vec2) :
    fderiv ℝ (fun y ↦ fderiv ℝ u y v) x w = fderiv ℝ (fderiv ℝ u) x w v := by
  let L : (Vec2 →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E v
  rw [show (fun y ↦ fderiv ℝ u y v) = L ∘ fderiv ℝ u from rfl,
    (L.hasFDerivAt.comp x hu.hasFDerivAt).fderiv]; rfl

private lemma snd_fderiv_symm_vec2 {φ : Vec2 → ℝ} {x : Vec2}
    (hφ : ContDiffAt ℝ 2 φ x) (i j : Fin 2) :
    fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1) =
      fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single j 1) := by
  have hD : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [fderiv_coord_partial_vec2 hD, fderiv_coord_partial_vec2 hD]
  exact hφ.isSymmSndFDerivAt (by norm_num) _ _

private lemma fderiv_laplacian_comm_vec2 {φ : Vec2 → ℝ} {x : Vec2}
    (hφ : ContDiffAt ℝ 3 φ x) (i : Fin 2) :
    fderiv ℝ (Δ φ) x (EuclideanSpace.single i 1) =
      Δ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single i 1)) x := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hb : ∀ j : Fin 2, b j = EuclideanSpace.single j (1 : ℝ) := fun j ↦ by simp [b]
  have hφ_ev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 3 φ y := hφ.eventually (by norm_num)
  have hlap_ev : Δ φ =ᶠ[𝓝 x] fun y ↦ ∑ j : Fin 2,
      fderiv ℝ (fun z ↦ fderiv ℝ φ z (EuclideanSpace.single j 1)) y
        (EuclideanSpace.single j 1) := by
    filter_upwards [hφ_ev] with y hy
    have hy2 : ContDiffAt ℝ 2 φ y := hy.of_le (by norm_num)
    have hDy : DifferentiableAt ℝ (fderiv ℝ φ) y :=
      (hy2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    simpa [hb] using TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hDy
  have hd_j : ∀ j : Fin 2, ContDiffAt ℝ 2 (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single j 1)) x :=
    fun j ↦ (hφ.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  have hd_jj : ∀ j : Fin 2, DifferentiableAt ℝ
      (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ φ z (EuclideanSpace.single j 1)) y
        (EuclideanSpace.single j 1)) x := fun j ↦
    (((hd_j j).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      one_ne_zero
  have hDi : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single i 1))) x :=
    ((hd_j i).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [hlap_ev.fderiv_eq, fderiv_fun_sum fun j _ ↦ hd_jj j,
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hDi]
  simp only [FunLike.coe_sum, Finset.sum_apply, hb]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hswap : (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ φ z (EuclideanSpace.single i 1)) y
        (EuclideanSpace.single j 1)) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ φ z (EuclideanSpace.single j 1)) y
        (EuclideanSpace.single i 1) :=
    hφ_ev.mono fun y hy ↦ snd_fderiv_symm_vec2 (hy.of_le (by norm_num)) j i
  rw [hswap.fderiv_eq]
  exact snd_fderiv_symm_vec2 (hd_j j) i j

/-! ### Section 1: Planar streamfunction-velocity reconstruction -/

section StreamReconstruction

/-- Planar streamfunction–velocity reconstruction
`curlStreamVel φ x = EuclideanSpace.curl2Dₗᵢ (gradient φ x)`, evaluating to
`(∂₁ φ(x), -∂₀ φ(x))` so that `∇ φ = (-u₁, u₀)ᵀ` and `u` is automatically divergence-free. -/
def curlStreamVel (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.curl2Dₗᵢ (gradient φ x)

/-- Definitional formula for `curlStreamVel`. -/
theorem curlStreamVel_def (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    curlStreamVel φ x = EuclideanSpace.curl2Dₗᵢ (gradient φ x) := by
  rw [curlStreamVel]

/-- First coordinate of `curlStreamVel φ x`: `(curlStreamVel φ x)₀ = ∂₁ φ(x)`. -/
@[simp, grind =]
theorem curlStreamVel_apply_zero (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    curlStreamVel φ x 0 = gradient φ x 1 := by
  rfl

/-- Second coordinate of `curlStreamVel φ x`: `(curlStreamVel φ x)₁ = -∂₀ φ(x)`. -/
@[simp, grind =]
theorem curlStreamVel_apply_one (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    curlStreamVel φ x 1 = -gradient φ x 0 := by
  rfl

/-- Identification of `curlStreamVel` with the negated perpendicular gradient `-perpGrad2D`. -/
theorem curlStreamVel_eq_neg_perpGrad2D (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : curlStreamVel φ x = -perpGrad2D φ x := by
  rw [curlStreamVel_def, perpGrad2D_def, EuclideanSpace.curl2Dₗᵢ_apply_eq_neg_rotQuarterFinTwoₗᵢ]

/-- The streamfunction velocity of any constant scalar field vanishes identically. -/
@[simp] theorem curlStreamVel_const (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    curlStreamVel (fun _ ↦ c) x = 0 := by simp [curlStreamVel_def]

/-- Streamfunction–velocity reconstruction commutes with negation. -/
theorem curlStreamVel_neg (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    curlStreamVel (-φ) x = -curlStreamVel φ x := by
  rw [curlStreamVel_def, curlStreamVel_def, TauCeti.gradient_neg, map_neg]

/-- Streamfunction–velocity reconstruction commutes with scalar multiplication. -/
theorem curlStreamVel_const_smul (c : ℝ) (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    curlStreamVel (c • φ) x = c • curlStreamVel φ x := by
  rw [curlStreamVel_def, curlStreamVel_def, TauCeti.gradient_const_smul, conj_trivial, map_smul]

/-- Streamfunction–velocity reconstruction is additive wherever both streamfunctions are
differentiable at `x`. -/
theorem curlStreamVel_add {φ ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hφ : DifferentiableAt ℝ φ x)
    (hψ : DifferentiableAt ℝ ψ x) :
    curlStreamVel (φ + ψ) x = curlStreamVel φ x + curlStreamVel ψ x := by
  rw [curlStreamVel_def, curlStreamVel_def, curlStreamVel_def,
    TauCeti.gradient_add hφ hψ, map_add]

/-- Equivalence between `u = curlStreamVel φ x` and `∇ φ(x) = (-u₁, u₀)`. -/
theorem gradient_eq_of_curlStreamVel {u : EuclideanSpace ℝ (Fin 2)}
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    u = curlStreamVel φ x ↔ gradient φ x = WithLp.toLp 2 ![-(u 1), u 0] := by
  rw [curlStreamVel_def, EuclideanSpace.curl2Dₗᵢ_eq_rotQuarterFinTwoₗᵢ_symm]
  constructor
  · intro hu
    have h := congrArg EuclideanSpace.rotQuarterFinTwoₗᵢ hu
    rw [EuclideanSpace.rotQuarterFinTwoₗᵢ.apply_symm_apply,
      EuclideanSpace.rotQuarterFinTwoₗᵢ_apply] at h; exact h.symm
  · intro hg
    have h := congrArg EuclideanSpace.rotQuarterFinTwoₗᵢ.symm hg
    rw [h]; ext i; fin_cases i <;> simp

/-- **Automatic divergence-freeness of `curlStreamVel`**: for any `C²` scalar streamfunction `φ`
at `x`, `div (curlStreamVel φ)(x) = 0`. -/
theorem pointwiseDiv_curlStreamVel_eq_zero {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hφ : ContDiffAt ℝ 2 φ x) :
    pointwiseDiv (curlStreamVel φ) x = 0 := by
  have hvel_d : DifferentiableAt ℝ (curlStreamVel φ) x :=
    EuclideanSpace.curl2Dₗᵢ.differentiableAt.comp x
      ((hφ.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero)
  have h0 : (fun y ↦ curlStreamVel φ y 0) = fun y ↦ fderiv ℝ φ y (EuclideanSpace.single 1 1) :=
    funext fun y ↦ by rw [curlStreamVel_apply_zero, grad_vec2_coord]
  have h1 : (fun y ↦ curlStreamVel φ y 1) = fun y ↦ -fderiv ℝ φ y (EuclideanSpace.single 0 1) :=
    funext fun y ↦ by rw [curlStreamVel_apply_one, grad_vec2_coord]
  rw [pointwiseDiv_euclideanFinTwo_eq, ← fderiv_vec2_coord hvel_d 0,
    ← fderiv_vec2_coord hvel_d 1, h0, h1, fderiv_fun_neg, neg_apply,
    snd_fderiv_symm_vec2 hφ 1 0, add_neg_cancel]

/-- Every `C²` streamfunction on an open set `Ω ⊆ ℝ²` induces a classically divergence-free
velocity field `curlStreamVel φ` on `Ω`. -/
theorem isClassicalDivergenceFreeOn_curlStreamVel
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω)
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : ContDiffOn ℝ 2 φ Ω) :
    IsClassicalDivergenceFreeOn Ω (curlStreamVel φ) := by
  refine ⟨fun x hx ↦ ?_,
    fun x hx ↦ pointwiseDiv_curlStreamVel_eq_zero (hφ.contDiffAt (hΩ.mem_nhds hx))⟩
  have hgrad_d : DifferentiableAt ℝ (gradient φ) x :=
    ((hφ.contDiffAt (hΩ.mem_nhds hx)).gradient_right (m := 1) le_rfl).differentiableAt
      one_ne_zero
  exact (EuclideanSpace.curl2Dₗᵢ.differentiableAt.comp x hgrad_d).differentiableWithinAt

/-- **Streamfunction–vorticity Poisson identity**: if `fderiv ℝ φ` is differentiable at `x` (in
particular whenever `φ` is `C²` at `x`), then `scalarCurl2D (curlStreamVel φ) x = -Δ φ x`. -/
theorem scalarCurl2D_curlStreamVel_eq_neg_laplacian {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hφ : DifferentiableAt ℝ (fderiv ℝ φ) x) :
    scalarCurl2D (curlStreamVel φ) x = -Δ φ x := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hvel_d : DifferentiableAt ℝ (curlStreamVel φ) x :=
    EuclideanSpace.curl2Dₗᵢ.differentiableAt.comp x
      ((InnerProductSpace.toDual ℝ Vec2).symm.differentiableAt.comp x hφ)
  have h0 : (fun y ↦ curlStreamVel φ y 0) = fun y ↦ fderiv ℝ φ y (EuclideanSpace.single 1 1) :=
    funext fun y ↦ by rw [curlStreamVel_apply_zero, grad_vec2_coord]
  have h1 : (fun y ↦ curlStreamVel φ y 1) = fun y ↦ -fderiv ℝ φ y (EuclideanSpace.single 0 1) :=
    funext fun y ↦ by rw [curlStreamVel_apply_one, grad_vec2_coord]
  have hb0 : b 0 = EuclideanSpace.single (0 : Fin 2) 1 := by simp [b]
  have hb1 : b 1 = EuclideanSpace.single (1 : Fin 2) 1 := by simp [b]
  rw [scalarCurl2D_def, ← fderiv_vec2_coord hvel_d 1, ← fderiv_vec2_coord hvel_d 0, h0, h1,
    fderiv_fun_neg, neg_apply,
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hφ, Fin.sum_univ_two, hb0, hb1]; ring

/-- Streamfunction vorticity recovery from the Poisson equation `-Δ φ x = ω` (written
`Δ φ x = -ω`). -/
theorem scalarCurl2D_curlStreamVel_eq_of_laplacian_eq_neg {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {ω : ℝ} (hφ : DifferentiableAt ℝ (fderiv ℝ φ) x)
    (hΔ : Δ φ x = -ω) : scalarCurl2D (curlStreamVel φ) x = ω := by
  rw [scalarCurl2D_curlStreamVel_eq_neg_laplacian hφ, hΔ, neg_neg]

/-- **Streamfunction constancy along a zero-normal-flux segment**: if `φ` is differentiable at every
point of the segment `[0, 1] ↦ (1 - t) • a + t • b` and the normal velocity component
`⟪curlStreamVel φ z, EuclideanSpace.curl2Dₗᵢ (b - a)⟫_ℝ` vanishes along the segment, then
`φ b = φ a`. -/
theorem stream_eq_on_segment_of_inner_normal_eq_zero {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {a b : EuclideanSpace ℝ (Fin 2)}
    (hdiff : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ φ ((1 - t) • a + t • b))
    (hnorm : ∀ t ∈ Icc (0 : ℝ) 1,
      ⟪curlStreamVel φ ((1 - t) • a + t • b), EuclideanSpace.curl2Dₗᵢ (b - a)⟫_ℝ = 0) :
    φ b = φ a := by
  let γ : ℝ → Vec2 := fun t ↦ (1 - t) • a + t • b
  let g : ℝ → ℝ := fun t ↦ φ (γ t)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (b - a) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • a) (-a) t := by
      simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const a
    have h2 : HasDerivAt (fun s : ℝ ↦ s • b) b t := by simpa using (hasDerivAt_id t).smul_const b
    have hneg : -a + b = b - a := by abel
    simpa [γ, hneg] using h1.fun_add h2
  have hg_zero : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g 0 t := fun t ht ↦ by
    have hfd := (hdiff t ht).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    have hval : fderiv ℝ φ (γ t) (b - a) = 0 := by
      rw [← inner_gradient_left, ← EuclideanSpace.curl2Dₗᵢ.inner_map_map, ← curlStreamVel_def]
      exact hnorm t ht
    rwa [(hdiff t ht).hasFDerivAt.fderiv, hval] at hfd
  have hg_cont : ContinuousOn g (Icc (0 : ℝ) 1) :=
    fun t ht ↦ (hg_zero t ht).continuousAt.continuousWithinAt
  simpa [g, γ] using constant_of_has_deriv_right_zero hg_cont
    (fun t ht ↦ (hg_zero t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    1 (right_mem_Icc.mpr zero_le_one)

end StreamReconstruction

/-! ### Section 2: 2D vorticity transport calculus and Navier–Stokes derivation -/

section VorticityTransport

/-- Planar material derivative `(D_t + u · ∇) ψ(t, x) = ∂_t ψ(t, x) + ⟨u(t, x), ∇_x ψ(t, x)⟩`
of a time-dependent scalar field `ψ : ℝ × ℝ² → ℝ` along `u : ℝ × ℝ² → ℝ²`. -/
def planarMaterialDeriv (u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (ψ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) (q : ℝ × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  deriv (fun s ↦ ψ (s, q.2)) q.1 + ⟪u q, gradient (fun y ↦ ψ (q.1, y)) q.2⟫_ℝ

/-- Definitional formula for `planarMaterialDeriv`. -/
theorem planarMaterialDeriv_def
    (u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (ψ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) (q : ℝ × EuclideanSpace ℝ (Fin 2)) :
    planarMaterialDeriv u ψ q =
      deriv (fun s ↦ ψ (s, q.2)) q.1 + ⟪u q, gradient (fun y ↦ ψ (q.1, y)) q.2⟫_ℝ := by
  rw [planarMaterialDeriv]

/-- Evaluation formula for `planarMaterialDeriv`. -/
@[simp, grind =]
theorem planarMaterialDeriv_apply
    (u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (ψ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) (q : ℝ × EuclideanSpace ℝ (Fin 2)) :
    planarMaterialDeriv u ψ q =
      deriv (fun s ↦ ψ (s, q.2)) q.1 + ⟪u q, gradient (fun y ↦ ψ (q.1, y)) q.2⟫_ℝ := by
  rw [planarMaterialDeriv]

/-- The 2D scalar curl of any `C²` gradient field vanishes identically: `curl₂D (∇ p)(x) = 0`. -/
theorem scalarCurl2D_gradient_eq_zero {p : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hp : ContDiffAt ℝ 2 p x) :
    scalarCurl2D (gradient p) x = 0 := by
  have hgrad_d : DifferentiableAt ℝ (gradient p) x :=
    (hp.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have h0 : (fun y ↦ gradient p y 0) = fun y ↦ fderiv ℝ p y (EuclideanSpace.single 0 1) :=
    funext fun y ↦ grad_vec2_coord p y 0
  have h1 : (fun y ↦ gradient p y 1) = fun y ↦ fderiv ℝ p y (EuclideanSpace.single 1 1) :=
    funext fun y ↦ grad_vec2_coord p y 1
  rw [scalarCurl2D_def, ← fderiv_vec2_coord hgrad_d 1, ← fderiv_vec2_coord hgrad_d 0,
    h0, h1, snd_fderiv_symm_vec2 hp 0 1, sub_self]

/-- **2D curl of self-convection (without vortex stretching)**: for any `C²` planar vector field
`u : ℝ² → ℝ²` at `x`,
`curl₂D ((u · ∇) u)(x) = ⟨u(x), ∇ (curl₂D u)(x)⟩ + div u(x) · curl₂D u(x)`. -/
theorem scalarCurl2D_directionalConvection_self
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 2 u x) :
    scalarCurl2D (directionalConvection u u) x =
      ⟪u x, gradient (scalarCurl2D u) x⟫_ℝ + pointwiseDiv u x * scalarCurl2D u x := by
  have hu_ev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 u y := hu.eventually (by norm_num)
  have hu_d : DifferentiableAt ℝ u x := hu.differentiableAt (by norm_num)
  have hDu_d : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hconv_d : DifferentiableAt ℝ (directionalConvection u u) x :=
    (hDu_d.clm_apply hu_d).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have huc : ∀ j : Fin 2, DifferentiableAt ℝ (fun y ↦ u y j) x := fun j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp x hu_d
  have hDu_c : ∀ i j : Fin 2,
      DifferentiableAt ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single i 1) j) x := fun i j ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp x
      (hDu_d.clm_apply (differentiableAt_const _)))
  have hsymm : ∀ (i j k : Fin 2),
      fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single i 1) k) x (EuclideanSpace.single j 1) =
        fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1) k) x
          (EuclideanSpace.single i 1) := fun i j k ↦ by
    have hck : ContDiffAt ℝ 2 (fun y ↦ u y k) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt.comp x hu
    have hswap : ∀ (a : Fin 2), (fun y ↦ fderiv ℝ u y (EuclideanSpace.single a 1) k) =ᶠ[𝓝 x]
        fun y ↦ fderiv ℝ (fun z ↦ u z k) y (EuclideanSpace.single a 1) := fun a ↦
      hu_ev.mono fun y hy ↦ (fderiv_vec2_coord (hy.differentiableAt (by norm_num)) k _).symm
    rw [(hswap i).fderiv_eq, (hswap j).fderiv_eq]
    exact snd_fderiv_symm_vec2 hck j i
  have hconv_coord : ∀ k : Fin 2, (fun y ↦ directionalConvection u u y k) = fun y ↦
      u y 0 * fderiv ℝ u y (EuclideanSpace.single 0 1) k +
        u y 1 * fderiv ℝ u y (EuclideanSpace.single 1 1) k := fun k ↦ funext fun y ↦ by
    rw [directionalConvection_apply]
    conv_lhs => rw [vec2_eq_sum_single (u y)]
    simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hd_conv : ∀ (i k : Fin 2),
      fderiv ℝ (fun y ↦ directionalConvection u u y k) x (EuclideanSpace.single i 1) =
        fderiv ℝ (fun y ↦ u y 0) x (EuclideanSpace.single i 1) *
          fderiv ℝ u x (EuclideanSpace.single 0 1) k +
        u x 0 * fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single 0 1) k) x
          (EuclideanSpace.single i 1) +
        (fderiv ℝ (fun y ↦ u y 1) x (EuclideanSpace.single i 1) *
          fderiv ℝ u x (EuclideanSpace.single 1 1) k +
        u x 1 * fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single 1 1) k) x
          (EuclideanSpace.single i 1)) := fun i k ↦ by
    rw [hconv_coord k,
      fderiv_fun_add ((huc 0).fun_mul (hDu_c 0 k)) ((huc 1).fun_mul (hDu_c 1 k)),
      fderiv_fun_mul (huc 0) (hDu_c 0 k), fderiv_fun_mul (huc 1) (hDu_c 1 k)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hgrad_curl : ∀ i : Fin 2, gradient (scalarCurl2D u) x i =
      fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single 0 1) 1) x (EuclideanSpace.single i 1) -
        fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single 1 1) 0) x
          (EuclideanSpace.single i 1) := fun i ↦ by
    rw [grad_vec2_coord,
      show scalarCurl2D u = fun y ↦
        fderiv ℝ u y (EuclideanSpace.single 0 1) 1 -
          fderiv ℝ u y (EuclideanSpace.single 1 1) 0 from funext (scalarCurl2D_def u),
      fderiv_fun_sub (hDu_c 0 1) (hDu_c 1 0), sub_apply]
  rw [scalarCurl2D_def, ← fderiv_vec2_coord hconv_d 1, ← fderiv_vec2_coord hconv_d 0,
    hd_conv 0 1, hd_conv 1 0, PiLp.inner_apply, Fin.sum_univ_two,
    pointwiseDiv_euclideanFinTwo_eq, scalarCurl2D_def]
  simp only [RCLike.inner_apply, conj_trivial, hgrad_curl 0, hgrad_curl 1,
    fderiv_vec2_coord hu_d 0, fderiv_vec2_coord hu_d 1]
  rw [hsymm 0 1 0, hsymm 1 0 1]
  ring

/-- Incompressible specialization of `scalarCurl2D_directionalConvection_self`: when
`pointwiseDiv u x = 0`, `curl₂D ((u · ∇) u)(x) = ⟨u(x), ∇ (curl₂D u)(x)⟩`. -/
theorem scalarCurl2D_directionalConvection_self_of_div_zero
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 2 u x)
    (hdiv : pointwiseDiv u x = 0) :
    scalarCurl2D (directionalConvection u u) x = ⟪u x, gradient (scalarCurl2D u) x⟫_ℝ := by
  rw [scalarCurl2D_directionalConvection_self hu, hdiv, zero_mul, add_zero]

/-- **2D curl–Laplacian commutation**: for any `C³` planar vector field `u` at `x`,
`curl₂D (Δ u)(x) = Δ (curl₂D u)(x)`. -/
theorem scalarCurl2D_laplacian
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 3 u x) :
    scalarCurl2D (Δ u) x = Δ (scalarCurl2D u) x := by
  have hu_ev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 3 u y := hu.eventually (by norm_num)
  have hu_lap : ContDiffAt ℝ 1 (Δ u) x := by
    have hD2 : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ u)) x :=
      (hu.fderiv_right (m := 2) (by norm_num)).fderiv_right le_rfl
    rw [show Δ u = fun y ↦ TauCeti.traceL (fderiv ℝ (fderiv ℝ u) y) from
      funext (TauCeti.laplacian_eq_traceL u)]
    exact TauCeti.traceL.contDiff.contDiffAt.comp x hD2
  have hΔ_d : DifferentiableAt ℝ (Δ u) x := hu_lap.differentiableAt one_ne_zero
  have huc : ∀ k : Fin 2, ContDiffAt ℝ 3 (fun y ↦ u y k) x :=
    fun k ↦ (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt.comp x hu
  have hlap_coord : ∀ k : Fin 2, (fun y ↦ Δ u y k) =ᶠ[𝓝 x] fun y ↦ Δ (fun z ↦ u z k) y :=
    fun k ↦ hu_ev.mono fun y hy ↦
      ((hy.of_le (by norm_num)).laplacian_CLM_comp_left (l := EuclideanSpace.proj (𝕜 := ℝ) k)).symm
  have hD_ev : ∀ (i k : Fin 2), ContDiffAt ℝ 2
      (fun y ↦ fderiv ℝ (fun z ↦ u z k) y (EuclideanSpace.single i 1)) x :=
    fun i k ↦ ((huc k).fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  have hcurl_ev : scalarCurl2D u =ᶠ[𝓝 x]
      (fun y ↦ fderiv ℝ (fun z ↦ u z 1) y (EuclideanSpace.single 0 1)) -
        (fun y ↦ fderiv ℝ (fun z ↦ u z 0) y (EuclideanSpace.single 1 1)) :=
    hu_ev.mono fun y hy ↦ by
      have hd : DifferentiableAt ℝ u y := hy.differentiableAt (by norm_num)
      simp only [scalarCurl2D_def, Pi.sub_apply, fderiv_vec2_coord hd 1, fderiv_vec2_coord hd 0]
  have hsub_lap : ∀ {g₁ g₂ : Vec2 → ℝ}, ContDiffAt ℝ 2 g₁ x → ContDiffAt ℝ 2 g₂ x →
      Δ (g₁ - g₂) x = Δ g₁ x - Δ g₂ x := fun {g₁ g₂} hg₁ hg₂ ↦ by
    have hf_sub : fderiv ℝ (g₁ - g₂) =ᶠ[𝓝 x] fderiv ℝ g₁ - fderiv ℝ g₂ :=
      (((hg₁.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)).and
        ((hg₂.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num))).mono
        fun y ⟨h1, h2⟩ ↦ fderiv_sub h1 h2
    rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL,
      hf_sub.fderiv_eq, fderiv_sub
        ((hg₁.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
        ((hg₂.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero), map_sub]
  have hlap_congr : Δ (scalarCurl2D u) x =
      Δ ((fun y ↦ fderiv ℝ (fun z ↦ u z 1) y (EuclideanSpace.single 0 1)) -
        (fun y ↦ fderiv ℝ (fun z ↦ u z 0) y (EuclideanSpace.single 1 1))) x := by
    rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL, hcurl_ev.fderiv.fderiv_eq]
  rw [scalarCurl2D_def, ← fderiv_vec2_coord hΔ_d 1, ← fderiv_vec2_coord hΔ_d 0,
    (hlap_coord 1).fderiv_eq, (hlap_coord 0).fderiv_eq,
    fderiv_laplacian_comm_vec2 (huc 1) 0, fderiv_laplacian_comm_vec2 (huc 0) 1,
    hlap_congr, hsub_lap (hD_ev 0 1) (hD_ev 1 0)]

private lemma deriv_fderiv_time_comm_vec2 {u : ℝ × Vec2 → Vec2} {t : ℝ} {x : Vec2}
    (hu : ContDiffAt ℝ 2 u (t, x)) (k i : Fin 2) :
    HasDerivAt (fun s ↦ fderiv ℝ (fun y ↦ u (s, y)) x (EuclideanSpace.single i 1) k)
      (fderiv ℝ (fun y ↦ deriv (fun s ↦ u (s, y)) t) x (EuclideanSpace.single i 1) k) t := by
  let g : ℝ × Vec2 → ℝ := fun q ↦ u q k
  let ei : ℝ × Vec2 := (0, EuclideanSpace.single i 1)
  let et : ℝ × Vec2 := (1, 0)
  have hg : ContDiffAt ℝ 2 g (t, x) :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt.comp (t, x) hu
  have hu_ev : ∀ᶠ q in 𝓝 (t, x), DifferentiableAt ℝ u q :=
    (hu.eventually (by norm_num)).mono fun q hq ↦ hq.differentiableAt (by norm_num)
  have hus_ev : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ u (s, x) :=
    (continuousAt_id.prodMk continuousAt_const).eventually hu_ev
  have huy_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u (t, y) :=
    (continuousAt_const.prodMk continuousAt_id).eventually hu_ev
  have hg' : DifferentiableAt ℝ (fderiv ℝ g) (t, x) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have htime_eq : (fun s ↦ fderiv ℝ (fun y ↦ u (s, y)) x (EuclideanSpace.single i 1) k) =ᶠ[𝓝 t]
      fun s ↦ fderiv ℝ g (s, x) ei :=
    hus_ev.mono fun s hs ↦ by
      dsimp only
      have hu_x : HasFDerivAt (fun y ↦ u (s, y))
          (fderiv ℝ u (s, x) ∘L ContinuousLinearMap.inr ℝ ℝ Vec2) x :=
        hs.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) s x)
      have hcomp2 : (EuclideanSpace.proj (𝕜 := ℝ) k).comp (fderiv ℝ u (s, x)) = fderiv ℝ g (s, x) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp (s, x) hs.hasFDerivAt).fderiv.symm
      rw [hu_x.fderiv, ← hcomp2]; rfl
  have hhd_rhs : HasDerivAt (fun s ↦ fderiv ℝ g (s, x) ei)
      (fderiv ℝ (fderiv ℝ g) (t, x) et ei) t := by
    have h2 : HasDerivAt (fun s : ℝ ↦ (s, x)) et t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    have h3 := (hg'.hasFDerivAt.clm_apply (hasFDerivAt_const ei (t, x))).comp_hasDerivAt t h2
    rw [show (fun q ↦ fderiv ℝ g q ei) ∘ (fun s : ℝ ↦ (s, x)) =
      fun s ↦ fderiv ℝ g (s, x) ei from rfl] at h3
    simpa using h3
  have hspace_eq : (fun y ↦ deriv (fun s ↦ u (s, y)) t k) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ g (t, y) et :=
    huy_ev.mono fun y hy ↦ by
      have hcurve : HasDerivAt (fun s : ℝ ↦ (s, y)) et t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
      have hu_y : HasDerivAt (fun s ↦ u (s, y)) (fderiv ℝ u (t, y) et) t :=
        hy.hasFDerivAt.comp_hasDerivAt t hcurve
      have hg_at : DifferentiableAt ℝ g (t, y) :=
        (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp (t, y) hy
      have hg_y := hg_at.hasFDerivAt.comp_hasDerivAt t hcurve
      have hproj := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t hu_y
      change (deriv (fun s ↦ u (s, y)) t) k = fderiv ℝ g (t, y) et
      rw [hu_y.deriv]; exact hproj.unique hg_y
  have hdt_d : DifferentiableAt ℝ (fun y ↦ deriv (fun s ↦ u (s, y)) t) x := by
    have hdt_ev : (fun y ↦ deriv (fun s ↦ u (s, y)) t) =ᶠ[𝓝 x]
        fun y ↦ fderiv ℝ u (t, y) et := huy_ev.mono fun y hy ↦ by
      have hcurve : HasDerivAt (fun s : ℝ ↦ (s, y)) et t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
      exact (hy.hasFDerivAt.comp_hasDerivAt t hcurve).deriv
    rw [hdt_ev.differentiableAt_iff]
    exact (((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const et)).comp x ((differentiableAt_const t).prodMk differentiableAt_id)
  have hfderiv_y :
      fderiv ℝ (fun y ↦ deriv (fun s ↦ u (s, y)) t) x (EuclideanSpace.single i 1) k =
        fderiv ℝ (fderiv ℝ g) (t, x) ei et := by
    rw [← fderiv_vec2_coord hdt_d k, hspace_eq.fderiv_eq]
    have hcomp := (hg'.hasFDerivAt.clm_apply (hasFDerivAt_const et (t, x))).comp x
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)
    rw [show (fun q ↦ fderiv ℝ g q et) ∘ (fun y : Vec2 ↦ (t, y)) =
      fun y ↦ fderiv ℝ g (t, y) et from rfl] at hcomp
    rw [hcomp.fderiv]; simp [ei, et]
  rw [hfderiv_y, ← hg.isSymmSndFDerivAt (by norm_num) et ei]
  exact hhd_rhs.congr_of_eventuallyEq htime_eq

/-- **Time–curl commutation in 2D**: under joint `C²` regularity of `u : ℝ × ℝ² → ℝ²` at
`(t, x)`, `∂_t (curl₂D (u(·, ·)))(t, x) = curl₂D (∂_t u(t, ·))(x)`. -/
theorem deriv_time_scalarCurl2D_comm
    {u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 2 u (t, x)) :
    deriv (fun s ↦ scalarCurl2D (fun y ↦ u (s, y)) x) t =
      scalarCurl2D (fun y ↦ deriv (fun s ↦ u (s, y)) t) x := by
  simpa only [scalarCurl2D_def] using
    ((deriv_fderiv_time_comm_vec2 hu 1 0).fun_sub (deriv_fderiv_time_comm_vec2 hu 0 1)).deriv

private lemma scalarCurl2D_fun_add {u v : Vec2 → Vec2} {x : Vec2}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    scalarCurl2D (fun y ↦ u y + v y) x = scalarCurl2D u x + scalarCurl2D v x :=
  scalarCurl2D_add hu hv

private lemma scalarCurl2D_fun_sub {u v : Vec2 → Vec2} {x : Vec2}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    scalarCurl2D (fun y ↦ u y - v y) x = scalarCurl2D u x - scalarCurl2D v x :=
  scalarCurl2D_sub hu hv

private lemma scalarCurl2D_fun_smul {c : ℝ} {u : Vec2 → Vec2} {x : Vec2} :
    scalarCurl2D (fun y ↦ c • u y) x = c * scalarCurl2D u x := scalarCurl2D_const_smul c u x

private lemma differentiableAt_timeDeriv_space {u : ℝ × Vec2 → Vec2} {t : ℝ} {x : Vec2}
    (hu : ContDiffAt ℝ 2 u (t, x)) :
    DifferentiableAt ℝ (fun y ↦ deriv (fun s ↦ u (s, y)) t) x := by
  have hu_ev : ∀ᶠ q in 𝓝 (t, x), DifferentiableAt ℝ u q :=
    (hu.eventually (by norm_num)).mono fun q hq ↦ hq.differentiableAt (by norm_num)
  have hdt_ev : (fun y ↦ deriv (fun s ↦ u (s, y)) t) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ u (t, y) ((1 : ℝ), (0 : Vec2)) :=
    ((continuousAt_const.prodMk continuousAt_id).eventually hu_ev).mono fun y hy ↦ by
      have hcurve : HasDerivAt (fun s : ℝ ↦ (s, y)) ((1 : ℝ), (0 : Vec2)) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
      exact (hy.hasFDerivAt.comp_hasDerivAt t hcurve).deriv
  rw [hdt_ev.differentiableAt_iff]
  exact (((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const _)).comp x ((differentiableAt_const t).prodMk differentiableAt_id)

private lemma differentiableAt_directionalConvection_self {u : Vec2 → Vec2} {x : Vec2}
    (hu : ContDiffAt ℝ 2 u x) : DifferentiableAt ℝ (directionalConvection u u) x :=
  ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
    (hu.differentiableAt (by norm_num))

private lemma differentiableAt_laplacian_of_contDiffAt_three {u : Vec2 → Vec2} {x : Vec2}
    (hu : ContDiffAt ℝ 3 u x) : DifferentiableAt ℝ (Δ u) x := by
  rw [show Δ u = fun y ↦ TauCeti.traceL (fderiv ℝ (fderiv ℝ u) y) from
    funext (TauCeti.laplacian_eq_traceL u)]
  exact TauCeti.traceL.differentiableAt.comp x
    (((hu.fderiv_right (m := 2) (by norm_num)).fderiv_right le_rfl).differentiableAt one_ne_zero)

/-- **2D incompressible vorticity transport theorem**: for any classical solution `(u, p)` of the
incompressible Navier–Stokes equations (`IsClassicalNavierStokesOn ν f I Ω u p`) on an open set
`Ω ⊆ ℝ²`, at any `(t, x) ∈ I × Ω` satisfying spatial `C³` regularity of `u(t, ·)` on `Ω`, spatial
`C²` regularity of `p(t, ·)` at `x`, joint `C²` regularity of `u` at `(t, x)`, and spatial
differentiability of `f(t, ·)` at `x`, the scalar vorticity `vort(t, x) = curl₂D (u(t, ·))(x)`
solves `(∂_t + u · ∇) vort(t, x) = ν Δ vort(t, x) + curl₂D (f(t, ·))(x)`. -/
theorem vorticity_transport_2d_of_isClassicalNavierStokesOn
    {ν : ℝ} {f : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {I : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : IsOpen Ω) (hns : IsClassicalNavierStokesOn ν f I Ω u p)
    {t : ℝ} (ht : t ∈ I) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Ω)
    (hu_space : ContDiffOn ℝ 3 (fun y ↦ u (t, y)) Ω)
    (hp_space : ContDiffAt ℝ 2 (fun y ↦ p (t, y)) x)
    (hu_joint : ContDiffAt ℝ 2 u (t, x))
    (hf_diff : DifferentiableAt ℝ (fun y ↦ f (t, y)) x) :
    planarMaterialDeriv u (fun q ↦ scalarCurl2D (fun y ↦ u (q.1, y)) q.2) (t, x) =
      ν * Δ (scalarCurl2D (fun y ↦ u (t, y))) x + scalarCurl2D (fun y ↦ f (t, y)) x := by
  have hu_at : ContDiffAt ℝ 3 (fun y ↦ u (t, y)) x := hu_space.contDiffAt (hΩ.mem_nhds hx)
  have hu2 : ContDiffAt ℝ 2 (fun y ↦ u (t, y)) x := hu_at.of_le (by norm_num)
  have hdiv : pointwiseDiv (fun y ↦ u (t, y)) x = 0 := (hns t ht).2.1.pointwiseDiv_eq_zero hx
  have hmom_ev : (fun y ↦ deriv (fun s ↦ u (s, y)) t +
        directionalConvection (fun z ↦ u (t, z)) (fun z ↦ u (t, z)) y -
        ν • Δ (fun z ↦ u (t, z)) y) =ᶠ[𝓝 x]
      fun y ↦ f (t, y) - ∇ (fun z ↦ p (t, z)) y :=
    (eventually_of_mem (hΩ.mem_nhds hx) fun y hy ↦ eq_sub_of_add_eq ((hns t ht).2.2.2 y hy).2)
  have hdt_d := differentiableAt_timeDeriv_space hu_joint
  have hconv_d := differentiableAt_directionalConvection_self hu2
  have hlap_d : DifferentiableAt ℝ (fun y ↦ ν • Δ (fun z ↦ u (t, z)) y) x :=
    (differentiableAt_laplacian_of_contDiffAt_three hu_at).const_smul ν
  have hgrad_d : DifferentiableAt ℝ (fun y ↦ gradient (fun z ↦ p (t, z)) y) x :=
    (hp_space.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hcurl_eq : scalarCurl2D (fun y ↦ deriv (fun s ↦ u (s, y)) t +
        directionalConvection (fun z ↦ u (t, z)) (fun z ↦ u (t, z)) y -
        ν • Δ (fun z ↦ u (t, z)) y) x =
      scalarCurl2D (fun y ↦ f (t, y) - ∇ (fun z ↦ p (t, z)) y) x := by
    simp only [scalarCurl2D_def, hmom_ev.fderiv_eq]
  rw [scalarCurl2D_fun_sub (hdt_d.fun_add hconv_d) hlap_d,
    scalarCurl2D_fun_add hdt_d hconv_d, scalarCurl2D_fun_smul,
    scalarCurl2D_fun_sub hf_diff hgrad_d, scalarCurl2D_gradient_eq_zero hp_space, sub_zero,
    ← deriv_time_scalarCurl2D_comm hu_joint,
    scalarCurl2D_directionalConvection_self_of_div_zero hu2 hdiv,
    scalarCurl2D_laplacian hu_at] at hcurl_eq
  rw [planarMaterialDeriv_apply]; linarith

/-- **Converse pressure-elimination compatibility identity**: if `u` is reconstructed from a
streamfunction `φ` via `curlStreamVel` and `vort` equals `scalarCurl2D (u(t, ·))` and satisfies
the 2D vorticity transport equation at `(t, x)`, then `scalarCurl2D` of the Navier–Stokes momentum
residual (without pressure) vanishes at `x`. -/
theorem scalarCurl2D_navierStokes_residual_eq_zero_of_vorticity_transport
    {ν : ℝ} {f : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {φ vort : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hu_stream : u = fun q ↦ curlStreamVel (fun y ↦ φ (q.1, y)) q.2)
    (hvort_eq : ∀ q, scalarCurl2D (fun y ↦ u (q.1, y)) q.2 = vort q)
    (hφ_space : ContDiffAt ℝ 2 (fun y ↦ φ (t, y)) x)
    (hu_space : ContDiffAt ℝ 3 (fun y ↦ u (t, y)) x)
    (hu_joint : ContDiffAt ℝ 2 u (t, x))
    (hf_diff : DifferentiableAt ℝ (fun y ↦ f (t, y)) x)
    (hvt : planarMaterialDeriv u vort (t, x) =
      ν * Δ (fun y ↦ vort (t, y)) x + scalarCurl2D (fun y ↦ f (t, y)) x) :
    scalarCurl2D (fun y ↦ deriv (fun s ↦ u (s, y)) t +
      directionalConvection (fun z ↦ u (t, z)) (fun z ↦ u (t, z)) y -
      ν • Δ (fun z ↦ u (t, z)) y - f (t, y)) x = 0 := by
  have hu2 : ContDiffAt ℝ 2 (fun y ↦ u (t, y)) x := hu_space.of_le (by norm_num)
  have hdiv : pointwiseDiv (fun y ↦ u (t, y)) x = 0 := by
    rw [show (fun y ↦ u (t, y)) = curlStreamVel (fun y ↦ φ (t, y)) by ext y i; rw [hu_stream]]
    exact pointwiseDiv_curlStreamVel_eq_zero hφ_space
  have hdt_d := differentiableAt_timeDeriv_space hu_joint
  have hconv_d := differentiableAt_directionalConvection_self hu2
  have hlap_d : DifferentiableAt ℝ (fun y ↦ ν • Δ (fun z ↦ u (t, z)) y) x :=
    (differentiableAt_laplacian_of_contDiffAt_three hu_space).const_smul ν
  rw [scalarCurl2D_fun_sub ((hdt_d.fun_add hconv_d).fun_sub hlap_d) hf_diff,
    scalarCurl2D_fun_sub (hdt_d.fun_add hconv_d) hlap_d,
    scalarCurl2D_fun_add hdt_d hconv_d, scalarCurl2D_fun_smul,
    ← deriv_time_scalarCurl2D_comm hu_joint,
    scalarCurl2D_directionalConvection_self_of_div_zero hu2 hdiv,
    scalarCurl2D_laplacian hu_space,
    show (scalarCurl2D fun y ↦ u (t, y)) = fun y ↦ vort (t, y) from funext fun y ↦ hvort_eq (t, y),
    show (fun s ↦ scalarCurl2D (fun y ↦ u (s, y)) x) = fun s ↦ vort (s, x) from
      funext fun s ↦ hvort_eq (s, x)]
  rw [planarMaterialDeriv_apply] at hvt; linarith

/-- **3D scalar-potential obstruction**: the smooth vector field
`v(x) = (x₂, x₀, x₁)` on `ℝ³` is everywhere divergence-free, has nowhere-vanishing 3D curl
`(1, 1, 1)`, and cannot equal any planar streamfunction lift `(∂₁ φ(x₀, x₁), -∂₀ φ(x₀, x₁), 0)` or
any 3D gradient field `∇ φ` (for arbitrary `φ : ℝ³ → ℝ`). -/
theorem exists_divergenceFree_3d_not_planarStream_and_curl_nonzero :
    ∃ v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ ⊤ v ∧
      (∀ x, pointwiseDiv v x = 0) ∧
      (∀ x, IncompressibleNavierStokes.vecCurl v x ≠ 0) ∧
      (∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
        v ≠ fun x ↦ WithLp.toLp 2
          ![curlStreamVel φ (WithLp.toLp 2 ![x 0, x 1]) 0,
            curlStreamVel φ (WithLp.toLp 2 ![x 0, x 1]) 1, 0]) ∧
      (∀ φ : EuclideanSpace ℝ (Fin 3) → ℝ, v ≠ gradient φ) := by
  let L : IncompressibleNavierStokes.Vec3 →L[ℝ] IncompressibleNavierStokes.Vec3 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight (EuclideanSpace.single 0 1) +
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (EuclideanSpace.single 1 1) +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight (EuclideanSpace.single 2 1)
  have hL_apply : ∀ x : IncompressibleNavierStokes.Vec3,
      L x = WithLp.toLp 2 ![x 2, x 0, x 1] := fun x ↦ by ext i; fin_cases i <;> simp [L]
  refine ⟨L, L.contDiff, fun x ↦ by rw [pointwiseDiv_apply, L.fderiv]; simp [L],
    fun x h0 ↦ ?_, fun φ hEq ↦ ?_, fun φ hEq ↦ ?_⟩
  · have hcoord : ∀ (k i : Fin 3),
        fderiv ℝ (fun y : IncompressibleNavierStokes.Vec3 ↦ L y k) x
          (EuclideanSpace.single i 1) = L (EuclideanSpace.single i 1) k := fun k i ↦ by
      rw [show (fun y ↦ L y k) = ((EuclideanSpace.proj (𝕜 := ℝ) k).comp L : _) from rfl,
        ContinuousLinearMap.fderiv]; rfl
    have h00 := congr_arg (fun w : IncompressibleNavierStokes.Vec3 ↦ w 0) h0
    rw [IncompressibleNavierStokes.vecCurl_apply, IncompressibleNavierStokes.curlIndexPair_zero,
      PiLp.zero_apply, hcoord 2 1, hcoord 1 2, hL_apply, hL_apply] at h00; simp at h00
  · have hpt := congr_arg (fun w : IncompressibleNavierStokes.Vec3 ↦ w 2)
      (congrFun hEq (EuclideanSpace.single (1 : Fin 3) 1))
    rw [hL_apply] at hpt; simp at hpt
  · let x₀ : IncompressibleNavierStokes.Vec3 := EuclideanSpace.single (0 : Fin 3) 1
    have hL_ne : L x₀ ≠ 0 := fun h0 ↦ by
      have h1 := congr_arg (fun w : IncompressibleNavierStokes.Vec3 ↦ w 1) h0
      rw [hL_apply] at h1; simp [x₀] at h1
    have hφ_ev : ∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ φ y :=
      (L.continuous.continuousAt.eventually_ne hL_ne).mono fun y hy ↦ by
        by_contra hnd
        exact hy (by rw [hEq, gradient, fderiv_zero_of_not_differentiableAt hnd, map_zero])
    have hsym := TauCeti.isSymmetric_of_hasFDerivAt_gradient hφ_ev
      (by rw [← hEq]; exact L.hasFDerivAt)
    have h01 := hsym (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
    simp only [ContinuousLinearMap.coe_coe, hL_apply] at h01
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three] at h01
    simp at h01

end VorticityTransport

/-! ### Section 3: Unsteady Taylor–Green vortex witness and radial dilation counterexample -/

section TaylorGreenAndSharpness

/-- Unsteady 2D Taylor–Green streamfunction
`φ(t, x) = exp(-2 ν t) cos(x₀) cos(x₁)` on `ℝ × ℝ²`. -/
def taylorGreenStream (ν : ℝ) (q : ℝ × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (-2 * ν * q.1) * Real.cos (q.2 0) * Real.cos (q.2 1)

/-- Definitional formula for `taylorGreenStream`. -/
theorem taylorGreenStream_def (ν : ℝ) (q : ℝ × EuclideanSpace ℝ (Fin 2)) :
    taylorGreenStream ν q =
      Real.exp (-2 * ν * q.1) * Real.cos (q.2 0) * Real.cos (q.2 1) := by
  rw [taylorGreenStream]

/-- Evaluation formula for `taylorGreenStream`. -/
@[simp, grind =]
theorem taylorGreenStream_apply (ν : ℝ) (q : ℝ × EuclideanSpace ℝ (Fin 2)) :
    taylorGreenStream ν q =
      Real.exp (-2 * ν * q.1) * Real.cos (q.2 0) * Real.cos (q.2 1) := by
  rw [taylorGreenStream]

private lemma hasFDerivAt_mul_proj_prod {f g : ℝ → ℝ} {f' g' : ℝ} (c : ℝ) (x : Vec2)
    (hf : HasDerivAt f f' (x 0)) (hg : HasDerivAt g g' (x 1)) :
    HasFDerivAt (fun y : Vec2 ↦ c * f (y 0) * g (y 1))
      ((c * f' * g (x 1)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (c * f (x 0) * g') • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
  have h0 := hf.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have h1 := hg.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  refine ((h0.const_mul c).fun_mul h1).congr_fderiv ?_
  ext v
  simp only [Function.comp_apply, add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul]
  ring

private lemma hasFDerivAt_taylorGreenStream_space (ν t : ℝ) (x : Vec2) :
    HasFDerivAt (fun y ↦ taylorGreenStream ν (t, y))
      ((-(Real.exp (-2 * ν * t) * Real.sin (x 0) * Real.cos (x 1))) •
          EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (-(Real.exp (-2 * ν * t) * Real.cos (x 0) * Real.sin (x 1))) •
          EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
  simpa [taylorGreenStream_apply, mul_assoc, neg_mul, mul_neg] using
    hasFDerivAt_mul_proj_prod (Real.exp (-2 * ν * t)) x
      (Real.hasDerivAt_cos (x 0)) (Real.hasDerivAt_cos (x 1))

/-- Unsteady 2D Taylor–Green velocity field `u(t, x) = curlStreamVel (φ(t, ·)) x`. -/
def taylorGreenVel (ν : ℝ) (q : ℝ × EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  curlStreamVel (fun y ↦ taylorGreenStream ν (q.1, y)) q.2

/-- Definitional formula for `taylorGreenVel`. -/
theorem taylorGreenVel_def (ν : ℝ) (q : ℝ × EuclideanSpace ℝ (Fin 2)) :
    taylorGreenVel ν q = curlStreamVel (fun y ↦ taylorGreenStream ν (q.1, y)) q.2 := by
  rw [taylorGreenVel]

private lemma gradient_taylorGreenStream_space (ν t : ℝ) (x : Vec2) :
    gradient (fun y ↦ taylorGreenStream ν (t, y)) x =
      WithLp.toLp 2
        ![-(Real.exp (-2 * ν * t) * Real.sin (x 0) * Real.cos (x 1)),
          -(Real.exp (-2 * ν * t) * Real.cos (x 0) * Real.sin (x 1))] := by
  have hf := (hasFDerivAt_taylorGreenStream_space ν t x).fderiv
  ext i; rw [grad_vec2_coord, hf]; fin_cases i <;> simp

/-- First coordinate of the Taylor–Green velocity:
`u₀(t, x) = -exp(-2 ν t) cos(x₀) sin(x₁)`. -/
@[simp, grind =]
theorem taylorGreenVel_apply_zero (ν : ℝ) (q : ℝ × EuclideanSpace ℝ (Fin 2)) :
    taylorGreenVel ν q 0 = -(Real.exp (-2 * ν * q.1) * Real.cos (q.2 0) * Real.sin (q.2 1)) := by
  rw [taylorGreenVel_def, curlStreamVel_apply_zero, gradient_taylorGreenStream_space]; rfl

/-- Second coordinate of the Taylor–Green velocity:
`u₁(t, x) = exp(-2 ν t) sin(x₀) cos(x₁)`. -/
@[simp, grind =]
theorem taylorGreenVel_apply_one (ν : ℝ) (q : ℝ × EuclideanSpace ℝ (Fin 2)) :
    taylorGreenVel ν q 1 = Real.exp (-2 * ν * q.1) * Real.sin (q.2 0) * Real.cos (q.2 1) := by
  rw [taylorGreenVel_def, curlStreamVel_apply_one, gradient_taylorGreenStream_space]; simp

/-- Unsteady 2D Taylor–Green pressure
`p(t, x) = -(1 / 4) exp(-4 ν t) (cos(2 x₀) + cos(2 x₁))`. -/
def taylorGreenPressure (ν : ℝ) (q : ℝ × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(1 / 4 : ℝ) * Real.exp (-4 * ν * q.1) * (Real.cos (2 * q.2 0) + Real.cos (2 * q.2 1))

/-- Definitional formula for `taylorGreenPressure`. -/
theorem taylorGreenPressure_def (ν : ℝ) (q : ℝ × EuclideanSpace ℝ (Fin 2)) :
    taylorGreenPressure ν q =
      -(1 / 4 : ℝ) * Real.exp (-4 * ν * q.1) *
        (Real.cos (2 * q.2 0) + Real.cos (2 * q.2 1)) := by
  rw [taylorGreenPressure]

/-- Evaluation formula for `taylorGreenPressure`. -/
@[simp, grind =]
theorem taylorGreenPressure_apply (ν : ℝ) (q : ℝ × EuclideanSpace ℝ (Fin 2)) :
    taylorGreenPressure ν q =
      -(1 / 4 : ℝ) * Real.exp (-4 * ν * q.1) *
        (Real.cos (2 * q.2 0) + Real.cos (2 * q.2 1)) := by
  rw [taylorGreenPressure]

/-- Unsteady 2D Taylor–Green scalar vorticity
`vort(t, x) = 2 exp(-2 ν t) cos(x₀) cos(x₁)`. -/
def taylorGreenVorticity (ν : ℝ) (q : ℝ × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 * Real.exp (-2 * ν * q.1) * Real.cos (q.2 0) * Real.cos (q.2 1)

/-- Definitional formula for `taylorGreenVorticity`. -/
theorem taylorGreenVorticity_def (ν : ℝ) (q : ℝ × EuclideanSpace ℝ (Fin 2)) :
    taylorGreenVorticity ν q =
      2 * Real.exp (-2 * ν * q.1) * Real.cos (q.2 0) * Real.cos (q.2 1) := by
  rw [taylorGreenVorticity]

/-- Evaluation formula for `taylorGreenVorticity`. -/
@[simp, grind =]
theorem taylorGreenVorticity_apply (ν : ℝ) (q : ℝ × EuclideanSpace ℝ (Fin 2)) :
    taylorGreenVorticity ν q =
      2 * Real.exp (-2 * ν * q.1) * Real.cos (q.2 0) * Real.cos (q.2 1) := by
  rw [taylorGreenVorticity]

/-- Taylor–Green vorticity at the origin equals `2`. -/
theorem taylorGreenVorticity_zero_zero (ν : ℝ) :
    taylorGreenVorticity ν (0, 0) = 2 := by
  simp [taylorGreenVorticity_apply]

/-- Non-degeneracy witness: Taylor–Green vorticity at the origin is nonzero (`2 ≠ 0`). -/
theorem taylorGreenVorticity_zero_zero_ne_zero (ν : ℝ) :
    taylorGreenVorticity ν (0, 0) ≠ 0 := by
  rw [taylorGreenVorticity_zero_zero]
  norm_num

private lemma contDiff_taylorGreenStream (ν : ℝ) : ContDiff ℝ ⊤ (taylorGreenStream ν) := by
  change ContDiff ℝ ⊤ fun q : ℝ × Vec2 ↦ Real.exp (-2 * ν * q.1) *
    Real.cos (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) q.2) *
    Real.cos (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) q.2)
  fun_prop

private lemma contDiff_taylorGreenVel (ν : ℝ) : ContDiff ℝ ⊤ (taylorGreenVel ν) := by
  have h0 : ContDiff ℝ ⊤ (fun q : ℝ × Vec2 ↦ taylorGreenVel ν q 0) := by
    rw [show (fun q : ℝ × Vec2 ↦ taylorGreenVel ν q 0) = fun q : ℝ × Vec2 ↦
      -(Real.exp (-2 * ν * q.1) * Real.cos (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) q.2) *
        Real.sin (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) q.2)) from
      funext (taylorGreenVel_apply_zero ν)]
    fun_prop
  have h1 : ContDiff ℝ ⊤ (fun q : ℝ × Vec2 ↦ taylorGreenVel ν q 1) := by
    rw [show (fun q : ℝ × Vec2 ↦ taylorGreenVel ν q 1) = fun q : ℝ × Vec2 ↦
      Real.exp (-2 * ν * q.1) * Real.sin (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) q.2) *
        Real.cos (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) q.2) from
      funext (taylorGreenVel_apply_one ν)]
    fun_prop
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 ↦ ℝ).symm.contDiff.comp
    (contDiff_pi.mpr fun i ↦ by fin_cases i <;> [exact h0; exact h1])

private lemma contDiff_taylorGreenPressure (ν : ℝ) :
    ContDiff ℝ ⊤ (taylorGreenPressure ν) := by
  change ContDiff ℝ ⊤ fun q : ℝ × Vec2 ↦ -(1 / 4 : ℝ) * Real.exp (-4 * ν * q.1) *
    (Real.cos (2 * EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) q.2) +
      Real.cos (2 * EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) q.2))
  fun_prop

private lemma laplacian_taylorGreenStream_space (ν t : ℝ) (x : Vec2) :
    Δ (fun y ↦ taylorGreenStream ν (t, y)) x = -taylorGreenVorticity ν (t, x) := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hcd : ContDiff ℝ 3 (fun y ↦ taylorGreenStream ν (t, y)) :=
    ((contDiff_taylorGreenStream ν).comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
  have hD : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ taylorGreenStream ν (t, y))) x :=
    ((hcd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)
  have hb0 : b 0 = EuclideanSpace.single (0 : Fin 2) 1 := by simp [b]
  have hb1 : b 1 = EuclideanSpace.single (1 : Fin 2) 1 := by simp [b]
  have h0_fn : (fun y ↦ fderiv ℝ (fun z ↦ taylorGreenStream ν (t, z)) y (b 0)) =
      fun y ↦ (-Real.exp (-2 * ν * t)) * Real.sin (y 0) * Real.cos (y 1) := funext fun y ↦ by
    rw [(hasFDerivAt_taylorGreenStream_space ν t y).fderiv, hb0]; simp
  have h1_fn : (fun y ↦ fderiv ℝ (fun z ↦ taylorGreenStream ν (t, z)) y (b 1)) =
      fun y ↦ (-Real.exp (-2 * ν * t)) * Real.cos (y 0) * Real.sin (y 1) := funext fun y ↦ by
    rw [(hasFDerivAt_taylorGreenStream_space ν t y).fderiv, hb1]; simp
  have hd0 := hasFDerivAt_mul_proj_prod (-Real.exp (-2 * ν * t)) x
    (Real.hasDerivAt_sin (x 0)) (Real.hasDerivAt_cos (x 1))
  have hd1 := hasFDerivAt_mul_proj_prod (-Real.exp (-2 * ν * t)) x
    (Real.hasDerivAt_cos (x 0)) (Real.hasDerivAt_sin (x 1))
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hD, Fin.sum_univ_two, h0_fn, h1_fn,
    hd0.fderiv, hd1.fderiv, hb0, hb1]
  simp only [add_apply, smul_apply, PiLp.proj_apply, PiLp.single_apply,
    smul_eq_mul, taylorGreenVorticity_apply]
  norm_num; ring

/-- **Taylor–Green streamfunction–vorticity Poisson identity**:
`Δ (taylorGreenStream ν (t, ·)) x = -taylorGreenVorticity ν (t, x)` and
`scalarCurl2D (taylorGreenVel ν (t, ·)) x = taylorGreenVorticity ν (t, x)`. -/
theorem taylorGreen_laplacian_stream_eq_neg_vorticity (ν t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (fun y ↦ taylorGreenStream ν (t, y)) x = -taylorGreenVorticity ν (t, x) ∧
      scalarCurl2D (fun y ↦ taylorGreenVel ν (t, y)) x = taylorGreenVorticity ν (t, x) := by
  have hΔ := laplacian_taylorGreenStream_space ν t x
  have hcd : ContDiff ℝ 2 (fun y ↦ taylorGreenStream ν (t, y)) :=
    ((contDiff_taylorGreenStream ν).comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
  have hD : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ taylorGreenStream ν (t, y))) x :=
    (hcd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  exact ⟨hΔ, scalarCurl2D_curlStreamVel_eq_of_laplacian_eq_neg hD hΔ⟩

private lemma hasFDerivAt_taylorGreenVel_space (ν t : ℝ) (x : Vec2) :
    HasFDerivAt (fun y ↦ taylorGreenVel ν (t, y))
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
          (WithLp.toLp 2
            ![Real.exp (-2 * ν * t) * Real.sin (x 0) * Real.sin (x 1),
              Real.exp (-2 * ν * t) * Real.cos (x 0) * Real.cos (x 1)]) +
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
          (WithLp.toLp 2
            ![-(Real.exp (-2 * ν * t) * Real.cos (x 0) * Real.cos (x 1)),
              -(Real.exp (-2 * ν * t) * Real.sin (x 0) * Real.sin (x 1))])) x := by
  have h0_raw := hasFDerivAt_mul_proj_prod (-Real.exp (-2 * ν * t)) x
    (Real.hasDerivAt_cos (x 0)) (Real.hasDerivAt_sin (x 1))
  have h1_raw := hasFDerivAt_mul_proj_prod (Real.exp (-2 * ν * t)) x
    (Real.hasDerivAt_sin (x 0)) (Real.hasDerivAt_cos (x 1))
  have h0_fn : (fun y : Vec2 ↦ taylorGreenVel ν (t, y) 0) =
      fun y ↦ -Real.exp (-2 * ν * t) * Real.cos (y 0) * Real.sin (y 1) := funext fun y ↦ by
    rw [taylorGreenVel_apply_zero]; ring
  have h1_fn : (fun y : Vec2 ↦ taylorGreenVel ν (t, y) 1) =
      fun y ↦ Real.exp (-2 * ν * t) * Real.sin (y 0) * Real.cos (y 1) := funext fun y ↦ by
    rw [taylorGreenVel_apply_one]
  let D₀ := (-Real.exp (-2 * ν * t) * -Real.sin (x 0) * Real.sin (x 1)) •
      EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
    (-Real.exp (-2 * ν * t) * Real.cos (x 0) * Real.cos (x 1)) •
      EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  let D₁ := (Real.exp (-2 * ν * t) * Real.cos (x 0) * Real.cos (x 1)) •
      EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
    (Real.exp (-2 * ν * t) * Real.sin (x 0) * -Real.sin (x 1)) •
      EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hpi := hasFDerivAt_pi.mpr (fun i : Fin 2 ↦
    show HasFDerivAt (fun y : Vec2 ↦ taylorGreenVel ν (t, y) i) (if i = 0 then D₀ else D₁) x from by
      fin_cases i
      · dsimp; simpa only [← h0_fn] using h0_raw
      · dsimp; simpa only [← h1_fn] using h1_raw)
  refine ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.hasFDerivAt.comp x
    hpi).congr_fderiv ?_
  ext v i; fin_cases i <;> simp [D₀, D₁, smul_eq_mul] <;> ring

private lemma laplacian_taylorGreenVel_space (ν t : ℝ) (x : Vec2) :
    Δ (fun y ↦ taylorGreenVel ν (t, y)) x = (-2 : ℝ) • taylorGreenVel ν (t, x) := by
  have hcd : ContDiffAt ℝ 2 (fun y ↦ taylorGreenVel ν (t, y)) x :=
    ((contDiff_taylorGreenVel ν).comp (contDiff_const.prodMk contDiff_id)).contDiffAt.of_le
      (by simp)
  have hdiv : pointwiseDiv (fun y ↦ taylorGreenVel ν (t, y)) = fun _ ↦ (0 : ℝ) :=
    funext fun y ↦ pointwiseDiv_curlStreamVel_eq_zero
      (((contDiff_taylorGreenStream ν).comp
        (contDiff_const.prodMk contDiff_id)).contDiffAt.of_le (by simp))
  have hcurl : scalarCurl2D (fun y ↦ taylorGreenVel ν (t, y)) =
      (2 : ℝ) • fun y ↦ taylorGreenStream ν (t, y) := funext fun y ↦ by
    rw [(taylorGreen_laplacian_stream_eq_neg_vorticity ν t y).2, Pi.smul_apply, smul_eq_mul,
      taylorGreenVorticity_apply, taylorGreenStream_apply]; ring
  rw [laplacian_eq_gradient_pointwiseDiv_add_perpGrad2D_scalarCurl2D hcd, hdiv,
    show gradient (fun _ : Vec2 ↦ (0 : ℝ)) x = 0 by simp [gradient], zero_add, hcurl,
    perpGrad2D_def, TauCeti.gradient_const_smul, conj_trivial, map_smul, ← perpGrad2D_def,
    ← neg_neg (perpGrad2D (fun y ↦ taylorGreenStream ν (t, y)) x),
    ← curlStreamVel_eq_neg_perpGrad2D]
  change (2 : ℝ) • -taylorGreenVel ν (t, x) = (-2 : ℝ) • taylorGreenVel ν (t, x)
  rw [smul_neg, neg_smul]

private lemma hasDerivAt_taylorGreenVel_time (ν t : ℝ) (x : Vec2) :
    HasDerivAt (fun s ↦ taylorGreenVel ν (s, x)) ((-2 * ν) • taylorGreenVel ν (t, x)) t := by
  let w : Vec2 :=
    WithLp.toLp 2 ![-(Real.cos (x 0) * Real.sin (x 1)), Real.sin (x 0) * Real.cos (x 1)]
  have hfn : (fun s ↦ taylorGreenVel ν (s, x)) = fun s ↦ Real.exp (-2 * ν * s) • w := by
    ext s i; fin_cases i <;> simp [w, mul_assoc]
  have hexp : HasDerivAt (fun s ↦ Real.exp (-2 * ν * s)) (Real.exp (-2 * ν * t) * (-2 * ν)) t := by
    simpa [mul_comm] using (((hasDerivAt_id t).const_mul (-2 * ν)).exp)
  have hsmul := hexp.smul_const w
  rw [← hfn] at hsmul
  convert hsmul using 1
  ext i; fin_cases i <;> simp [w] <;> ring

private lemma gradient_taylorGreenPressure_space (ν t : ℝ) (x : Vec2) :
    gradient (fun y ↦ taylorGreenPressure ν (t, y)) x =
      WithLp.toLp 2
        ![Real.exp (-4 * ν * t) * Real.sin (x 0) * Real.cos (x 0),
          Real.exp (-4 * ν * t) * Real.sin (x 1) * Real.cos (x 1)] := by
  have hcos2 : ∀ i : Fin 2, HasFDerivAt (fun y : Vec2 ↦ Real.cos (2 * y i))
      ((-2 * Real.sin (2 * x i)) • EuclideanSpace.proj (𝕜 := ℝ) i) x := fun i ↦ by
    have h := (Real.hasDerivAt_cos (2 * x i)).comp (x i) ((hasDerivAt_id (x i)).const_mul 2)
    refine (h.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt).congr_fderiv ?_
    ext v; simp only [smul_apply, PiLp.proj_apply, smul_eq_mul]; ring
  have hp : HasFDerivAt (fun y : Vec2 ↦ taylorGreenPressure ν (t, y))
      ((-(1 / 4 : ℝ) * Real.exp (-4 * ν * t)) •
        ((-2 * Real.sin (2 * x 0)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          (-2 * Real.sin (2 * x 1)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) x := by
    simpa only [taylorGreenPressure_apply] using ((hcos2 0).fun_add (hcos2 1)).const_mul _
  ext i; rw [grad_vec2_coord, hp.fderiv]; fin_cases i <;> simp [Real.sin_two_mul] <;> ring

/-- **Taylor–Green global classical Navier–Stokes witness**: for every viscosity `ν : ℝ`,
`(taylorGreenVel ν, taylorGreenPressure ν)` is a global classical solution of the incompressible
Navier–Stokes equations (`IsClassicalNavierStokesOn ν 0 univ univ`). -/
theorem taylorGreen_isClassicalNavierStokesOn (ν : ℝ) :
    IsClassicalNavierStokesOn ν 0 univ univ (taylorGreenVel ν) (taylorGreenPressure ν) := by
  intro t _
  have hu_cd : ContDiff ℝ 2 (fun y ↦ taylorGreenVel ν (t, y)) :=
    ((contDiff_taylorGreenVel ν).comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
  have hφ_cd : ContDiff ℝ 2 (fun y ↦ taylorGreenStream ν (t, y)) :=
    ((contDiff_taylorGreenStream ν).comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
  have hp_cd : ContDiff ℝ 2 (fun y ↦ taylorGreenPressure ν (t, y)) :=
    ((contDiff_taylorGreenPressure ν).comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
  refine ⟨hu_cd.contDiffOn,
    isClassicalDivergenceFreeOn_curlStreamVel isOpen_univ hφ_cd.contDiffOn,
    (hp_cd.differentiable (by norm_num)).differentiableOn, fun x _ ↦ ?_⟩
  have hdt := hasDerivAt_taylorGreenVel_time ν t x
  refine ⟨hdt.differentiableAt, ?_⟩
  have hconv : directionalConvection (fun y ↦ taylorGreenVel ν (t, y))
      (fun y ↦ taylorGreenVel ν (t, y)) x =
      WithLp.toLp 2
        ![-(Real.exp (-4 * ν * t) * Real.sin (x 0) * Real.cos (x 0)),
          -(Real.exp (-4 * ν * t) * Real.sin (x 1) * Real.cos (x 1))] := by
    rw [directionalConvection_apply, (hasFDerivAt_taylorGreenVel_space ν t x).fderiv]
    have hsc0 := Real.sin_sq_add_cos_sq (x 0)
    have hsc1 := Real.sin_sq_add_cos_sq (x 1)
    have hexp : Real.exp (-2 * ν * t) * Real.exp (-2 * ν * t) = Real.exp (-4 * ν * t) := by
      rw [← Real.exp_add]; congr 1; ring
    ext i; fin_cases i
    · dsimp; simp only [add_apply, ContinuousLinearMap.smulRight_apply, PiLp.proj_apply,
        taylorGreenVel_apply_zero, taylorGreenVel_apply_one, smul_eq_mul,
        PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero]
      linear_combination -Real.exp (-2 * ν * t) ^ 2 * Real.sin (x 0) * Real.cos (x 0) * hsc1 -
        Real.sin (x 0) * Real.cos (x 0) * hexp
    · dsimp; simp only [add_apply, ContinuousLinearMap.smulRight_apply, PiLp.proj_apply,
        taylorGreenVel_apply_zero, taylorGreenVel_apply_one, smul_eq_mul,
        PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      linear_combination -Real.exp (-2 * ν * t) ^ 2 * Real.sin (x 1) * Real.cos (x 1) * hsc0 -
        Real.sin (x 1) * Real.cos (x 1) * hexp
  change deriv (fun s ↦ taylorGreenVel ν (s, x)) t +
      directionalConvection (fun y ↦ taylorGreenVel ν (t, y))
        (fun y ↦ taylorGreenVel ν (t, y)) x -
      ν • Δ (fun y ↦ taylorGreenVel ν (t, y)) x + ∇ (fun y ↦ taylorGreenPressure ν (t, y)) x = 0
  rw [hdt.deriv, laplacian_taylorGreenVel_space, hconv, gradient_taylorGreenPressure_space]
  ext i; fin_cases i <;> simp <;> ring

/-- **Taylor–Green vorticity transport verification**: for every viscosity `ν : ℝ` and every
`(t, x) ∈ ℝ × ℝ²`, `taylorGreenVorticity ν` satisfies the viscous 2D vorticity transport equation
`(∂_t + u · ∇) vort(t, x) = ν Δ vort(t, x)`. -/
theorem taylorGreen_satisfies_vorticity_transport (ν t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarMaterialDeriv (taylorGreenVel ν) (taylorGreenVorticity ν) (t, x) =
      ν * Δ (fun y ↦ taylorGreenVorticity ν (t, y)) x := by
  have hvort_eq : (fun q ↦ scalarCurl2D (fun y ↦ taylorGreenVel ν (q.1, y)) q.2) =
      taylorGreenVorticity ν := funext fun q ↦
    (taylorGreen_laplacian_stream_eq_neg_vorticity ν q.1 q.2).2
  have hu_space : ContDiffOn ℝ 3 (fun y ↦ taylorGreenVel ν (t, y)) univ :=
    (((contDiff_taylorGreenVel ν).comp (contDiff_const.prodMk contDiff_id)).of_le
      (by simp)).contDiffOn
  have hp_space : ContDiffAt ℝ 2 (fun y ↦ taylorGreenPressure ν (t, y)) x :=
    ((contDiff_taylorGreenPressure ν).comp (contDiff_const.prodMk contDiff_id)).contDiffAt.of_le
      (by simp)
  have hu_joint : ContDiffAt ℝ 2 (taylorGreenVel ν) (t, x) :=
    (contDiff_taylorGreenVel ν).contDiffAt.of_le (by simp)
  have hvt := vorticity_transport_2d_of_isClassicalNavierStokesOn isOpen_univ
    (taylorGreen_isClassicalNavierStokesOn ν) (mem_univ t) (mem_univ x)
    hu_space hp_space hu_joint (differentiableAt_const _)
  rw [hvort_eq] at hvt
  have hcur_eq : (scalarCurl2D fun y ↦ taylorGreenVel ν (t, y)) =
      fun y ↦ taylorGreenVorticity ν (t, y) := funext fun y ↦
    (taylorGreen_laplacian_stream_eq_neg_vorticity ν t y).2
  rw [hcur_eq] at hvt
  simpa using hvt

/-- **Sharpness counterexample**: the 2D radial dilation field `id : ℝ² → ℝ²` has pointwise
divergence `2 ≠ 0` everywhere and therefore fails `IsClassicalDivergenceFreeOn Ω id` on every
nonempty set `Ω ⊆ ℝ²`. -/
theorem not_isClassicalDivergenceFreeOn_id_2d
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hne : Ω.Nonempty) :
    ¬ IsClassicalDivergenceFreeOn Ω
      (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) := by
  intro h
  obtain ⟨x, hx⟩ := hne
  have h0 := h.pointwiseDiv_eq_zero hx
  rw [pointwiseDiv_id_euclideanFinTwo] at h0
  norm_num at h0

/-- **Streamfunction obstruction for radial dilation**: no `C²` streamfunction `φ` at `x` can
have `curlStreamVel φ` agree with `id : ℝ² → ℝ²` on a neighborhood of `x`, since
`div (curlStreamVel φ)(x) = 0 ≠ 2 = div id(x)`. -/
theorem not_eventuallyEq_curlStreamVel_id_2d
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hφ : ContDiffAt ℝ 2 φ x) :
    ¬ (curlStreamVel φ =ᶠ[𝓝 x] (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))) := by
  intro hev
  have hdiv : pointwiseDiv (curlStreamVel φ) x =
      pointwiseDiv (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x := by
    simp only [pointwiseDiv_apply, hev.fderiv_eq]
  rw [pointwiseDiv_curlStreamVel_eq_zero hφ, pointwiseDiv_id_euclideanFinTwo] at hdiv
  norm_num at hdiv

end TaylorGreenAndSharpness

end PaperLib.PlanarVorticity

end
