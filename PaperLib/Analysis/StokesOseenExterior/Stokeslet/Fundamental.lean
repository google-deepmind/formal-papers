module

public import PaperLib.Analysis.StokesOseenExterior.Stokeslet.Operators
public import PaperLib.Geometry.Sphere.CapVolume

import PaperLib.Geometry.Sphere.BallVolumeRatio
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Fundamental Stokeslets in Dimensions $d \ge 3$ and $d = 2$

This module constructs the higher-dimensional algebraic Stokeslet ($d \ge 3$) and the planar
logarithmic Stokeslet ($d = 2$) together with the dipole pressure field on Euclidean spaces
$\mathbb{R}^d$, establishing their $C^\infty$ regularity away from the origin, divergence-free
and classical homogeneous Stokes PDE satisfaction, explicit $d = 3$ formulas, positive dilation
scaling laws, sharp two-sided norm bounds and far-field decay for $d \ge 3$, and the logarithmic
dilation shift and far-field blow-up for $d = 2$.

## Main declarations

* `TauCeti.PDE.unitSphereArea`, `TauCeti.PDE.stokesletVel`, `TauCeti.PDE.planarStokesletVel`,
  `TauCeti.PDE.stokesletPress`: unit-sphere surface area $\sigma_d = d \omega_d$ (factored onto
  `Metric.unitSphereArea`), fundamental Stokeslet velocity fields in dimensions $d \ge 3$ and
  $d = 2$, and the dipole pressure field.
* `TauCeti.PDE.isHomogeneousStokesOn_stokeslet`, `TauCeti.PDE.norm_stokesletVel_bounds`,
  `TauCeti.PDE.tendsto_stokesletVel_cocompact`, `TauCeti.PDE.tendsto_stokesletPress_cocompact`,
  `TauCeti.PDE.isHomogeneousStokesOn_planarStokesletVel`,
  `TauCeti.PDE.planarStokesletVel_smul_right`,
  `TauCeti.PDE.tendsto_norm_planarStokesletVel_cocompact_atTop`: classical PDE satisfaction,
  scaling, sharp norm bounds, decay for $d \ge 3$, and logarithmic shift and blow-up for $d = 2$.

## References

* J. Leray, *Sur le mouvement d'un liquide visqueux emplissant l'espace*, Acta Math. **63** (1934),
  193–248, DOI `10.1007/bf02547354`.
* I.-D. Chang and R. Finn, *On the solutions of a class of equations occurring in continuum
  mechanics, with application to the Stokes paradox*, Arch. Ration. Mech. Anal. **7** (1961),
  388–401, DOI `10.1007/bf00250771`.
* G. P. Galdi and C. G. Simader, *Existence, uniqueness and $L^q$-estimates for the Stokes problem
  in an exterior domain*, Arch. Ration. Mech. Anal. **112** (1990), 291–318,
  DOI `10.1007/bf02384076`.
* G. K. Batchelor, *An Introduction to Fluid Dynamics*, Cambridge University Press, 2000,
  DOI `10.1017/cbo9780511800955`.
* G. P. Galdi, *An Introduction to the Mathematical Theory of the Navier-Stokes Equations*,
  Springer, 2011, DOI `10.1007/978-0-387-09620-9`.
* J. Thomas Beale, Svetlana Tlupova, *High order regularization of nearly singular surface
  integrals*, arXiv:2510.13639 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace Laplacian _root_.MeasureTheory Metric Set Topology
open scoped ContDiff Gradient RealInnerProductSpace

/-! ### Fundamental Stokeslet velocity and pressure fields in dimensions $d \ge 3$ and $d = 2$ -/

section Stokeslet

/-- Surface area $\sigma_d = d \omega_d$ of the Euclidean unit sphere $S^{d - 1} \subset
\mathbb{R}^d$, where $\omega_d = \mathrm{vol}(B_1(0) \subset \mathbb{R}^d)$, factored onto
`Metric.unitSphereArea`. -/
@[expose] def unitSphereArea (d : ℕ) : ℝ :=
  Metric.unitSphereArea d

/-- Definitional unfolding of the Euclidean unit-sphere surface area `unitSphereArea`. -/
theorem unitSphereArea_def (d : ℕ) :
    unitSphereArea d = (d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  rw [unitSphereArea, Metric.unitSphereArea_def, Metric.volume_real_unitBall_euclideanSpace]

/-- In dimension zero, `unitSphereArea 0 = 0`. -/
@[simp, grind =] theorem unitSphereArea_zero : unitSphereArea 0 = 0 :=
  Metric.unitSphereArea_zero

/-- For every integer $d \ge 1$, the unit-sphere surface area $\sigma_d$ is strictly positive. -/
theorem unitSphereArea_pos {d : ℕ} (hd : 1 ≤ d) : 0 < unitSphereArea d :=
  Metric.unitSphereArea_pos hd

/-- For every natural number $d$, the unit-sphere surface area $\sigma_d$ is nonnegative. -/
theorem unitSphereArea_nonneg (d : ℕ) : 0 ≤ unitSphereArea d :=
  Metric.unitSphereArea_nonneg d

/-- In two dimensions, $\sigma_2 = 2 \pi$. -/
@[simp, grind =] theorem unitSphereArea_two : unitSphereArea 2 = 2 * Real.pi :=
  Metric.unitSphereArea_two

/-- In three dimensions, $\sigma_3 = 4 \pi$. -/
@[simp, grind =] theorem unitSphereArea_three : unitSphereArea 3 = 4 * Real.pi :=
  Metric.unitSphereArea_three

/-- Fundamental $d$-dimensional Stokeslet velocity field
$\mathcal{U}^{\mathrm{St}}_{d, \nu}(F)(x) = \frac{1}{2(d - 2)\sigma_d \nu}
\left(\|x\|^{2 - d} F + (d - 2)\|x\|^{-d} \langle x, F \rangle x\right)$ on $\mathbb{R}^d$ (taking
value $0$ at the origin). -/
def stokesletVel (d : ℕ) (ν : ℝ) (F x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (2 * ((d : ℝ) - 2) * unitSphereArea d * ν)⁻¹ •
    (‖x‖ ^ (2 - (d : ℝ)) • F + (((d : ℝ) - 2) * ‖x‖ ^ (-(d : ℝ)) * ⟪x, F⟫_ℝ) • x)

/-- Definitional unfolding of the $d$-dimensional Stokeslet velocity field `stokesletVel`. -/
theorem stokesletVel_def (d : ℕ) (ν : ℝ) (F x : EuclideanSpace ℝ (Fin d)) :
    stokesletVel d ν F x = (2 * ((d : ℝ) - 2) * unitSphereArea d * ν)⁻¹ •
      (‖x‖ ^ (2 - (d : ℝ)) • F + (((d : ℝ) - 2) * ‖x‖ ^ (-(d : ℝ)) * ⟪x, F⟫_ℝ) • x) := by
  rw [stokesletVel]

/-- The $d$-dimensional Stokeslet velocity field evaluates to `0` at the origin. -/
@[simp, grind =] theorem stokesletVel_zero_right (d : ℕ) (ν : ℝ) (F : EuclideanSpace ℝ (Fin d)) :
    stokesletVel d ν F 0 = 0 := by
  rcases eq_or_ne d 2 with rfl | hd
  · norm_num [stokesletVel_def]
  · have hexp : 2 - (d : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hd.symm)
    simp [stokesletVel_def, Real.zero_rpow hexp]

/-- The $d$-dimensional Stokeslet velocity field vanishes for zero point force $F = 0$. -/
@[simp, grind =] theorem stokesletVel_zero_force (d : ℕ) (ν : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    stokesletVel d ν 0 x = 0 := by simp [stokesletVel_def]

/-- Additivity of `stokesletVel` in the point force $F$. -/
theorem stokesletVel_add_force (d : ℕ) (ν : ℝ) (F₁ F₂ x : EuclideanSpace ℝ (Fin d)) :
    stokesletVel d ν (F₁ + F₂) x = stokesletVel d ν F₁ x + stokesletVel d ν F₂ x := by
  simp only [stokesletVel_def, inner_add_right, smul_add, mul_add, add_smul]; abel

/-- Homogeneity of `stokesletVel` under scalar multiplication of the point force $F$. -/
theorem stokesletVel_smul_force (d : ℕ) (ν c : ℝ) (F x : EuclideanSpace ℝ (Fin d)) :
    stokesletVel d ν (c • F) x = c • stokesletVel d ν F x := by
  rw [stokesletVel_def, stokesletVel_def, real_inner_smul_right,
    smul_comm c (2 * ((d : ℝ) - 2) * unitSphereArea d * ν)⁻¹]
  congr 1; rw [smul_add, smul_comm (‖x‖ ^ (2 - (d : ℝ))) c]
  congr 1; rw [smul_smul]; exact congrArg (· • x) (by ring)

/-- Planar logarithmic Stokeslet velocity field
$\mathcal{U}^{\mathrm{St}}_{2, \nu}(F)(x) = \frac{1}{4 \pi \nu}\left(-\log\|x\|\,F +
\|x\|^{-2}\langle x, F \rangle x\right)$ on $\mathbb{R}^2$ (taking value $0$ at the origin). -/
def planarStokesletVel (ν : ℝ) (F x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (4 * Real.pi * ν)⁻¹ • ((-Real.log ‖x‖) • F + (‖x‖ ^ (-2 : ℝ) * ⟪x, F⟫_ℝ) • x)

/-- Definitional unfolding of the planar logarithmic Stokeslet velocity field
`planarStokesletVel`. -/
theorem planarStokesletVel_def (ν : ℝ) (F x : EuclideanSpace ℝ (Fin 2)) :
    planarStokesletVel ν F x =
      (4 * Real.pi * ν)⁻¹ • ((-Real.log ‖x‖) • F + (‖x‖ ^ (-2 : ℝ) * ⟪x, F⟫_ℝ) • x) := by
  rw [planarStokesletVel]

/-- The planar logarithmic Stokeslet velocity field evaluates to `0` at the origin. -/
@[simp, grind =] theorem planarStokesletVel_zero_right (ν : ℝ) (F : EuclideanSpace ℝ (Fin 2)) :
    planarStokesletVel ν F 0 = 0 := by simp [planarStokesletVel_def]

/-- The planar logarithmic Stokeslet velocity field vanishes for zero point force $F = 0$. -/
@[simp, grind =] theorem planarStokesletVel_zero_force (ν : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarStokesletVel ν 0 x = 0 := by simp [planarStokesletVel_def]

/-- Additivity of `planarStokesletVel` in the point force $F$. -/
theorem planarStokesletVel_add_force (ν : ℝ) (F₁ F₂ x : EuclideanSpace ℝ (Fin 2)) :
    planarStokesletVel ν (F₁ + F₂) x =
      planarStokesletVel ν F₁ x + planarStokesletVel ν F₂ x := by
  simp only [planarStokesletVel_def, inner_add_right, smul_add, mul_add, add_smul]; abel

/-- Homogeneity of `planarStokesletVel` under scalar multiplication of the point force $F$. -/
theorem planarStokesletVel_smul_force (ν c : ℝ) (F x : EuclideanSpace ℝ (Fin 2)) :
    planarStokesletVel ν (c • F) x = c • planarStokesletVel ν F x := by
  rw [planarStokesletVel_def, planarStokesletVel_def, real_inner_smul_right,
    smul_comm c (4 * Real.pi * ν)⁻¹]
  congr 1; rw [smul_add, smul_comm (-Real.log ‖x‖) c]
  congr 1; rw [smul_smul]; exact congrArg (· • x) (by ring)

/-- Fundamental Stokeslet dipole pressure field
$\mathcal{P}^{\mathrm{St}}_d(F)(x) = \frac{\langle x, F \rangle}{\sigma_d \|x\|^d}$ on
$\mathbb{R}^d$ (taking value $0$ at the origin). -/
def stokesletPress (d : ℕ) (F x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (unitSphereArea d)⁻¹ * (‖x‖ ^ (-(d : ℝ)) * ⟪x, F⟫_ℝ)

/-- Definitional unfolding of the Stokeslet dipole pressure field `stokesletPress`. -/
theorem stokesletPress_def (d : ℕ) (F x : EuclideanSpace ℝ (Fin d)) :
    stokesletPress d F x = (unitSphereArea d)⁻¹ * (‖x‖ ^ (-(d : ℝ)) * ⟪x, F⟫_ℝ) := by
  rw [stokesletPress]

/-- The Stokeslet dipole pressure field evaluates to `0` at the origin. -/
@[simp, grind =] theorem stokesletPress_zero_right (d : ℕ) (F : EuclideanSpace ℝ (Fin d)) :
    stokesletPress d F 0 = 0 := by simp [stokesletPress_def]

/-- The Stokeslet dipole pressure field vanishes for zero point force $F = 0$. -/
@[simp, grind =] theorem stokesletPress_zero_force (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    stokesletPress d 0 x = 0 := by simp [stokesletPress_def]

/-- Additivity of `stokesletPress` in the point force $F$. -/
theorem stokesletPress_add_force (d : ℕ) (F₁ F₂ x : EuclideanSpace ℝ (Fin d)) :
    stokesletPress d (F₁ + F₂) x = stokesletPress d F₁ x + stokesletPress d F₂ x := by
  simp only [stokesletPress_def, inner_add_right]; ring

/-- Homogeneity of `stokesletPress` under scalar multiplication of the point force $F$. -/
theorem stokesletPress_smul_force (d : ℕ) (c : ℝ) (F x : EuclideanSpace ℝ (Fin d)) :
    stokesletPress d (c • F) x = c * stokesletPress d F x := by
  simp only [stokesletPress_def, real_inner_smul_right]; ring

/-! ### Calculus helpers for the Stokeslet dipole and norm powers -/

private lemma hasFDerivAt_dipole_smul_id {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : ℝ) (F : E) {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E ↦ (‖y‖ ^ p * ⟪y, F⟫_ℝ) • y)
      ((‖x‖ ^ p * ⟪x, F⟫_ℝ) • ContinuousLinearMap.id ℝ E +
        ((p * ‖x‖ ^ (p - 2) * ⟪x, F⟫_ℝ) • innerSL ℝ x + ‖x‖ ^ p • innerSL ℝ F).smulRight x) x :=
  (hasFDerivAt_dipole p F hx).smul (hasFDerivAt_id x) |>.congr_fderiv (by ext v; simp [add_comm])

private lemma laplacian_dipole_smul_id {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (F : E) {x : E} (hx : x ≠ 0) :
    Δ (fun y : E ↦ (‖y‖ ^ (-(Module.finrank ℝ E : ℝ)) * ⟪y, F⟫_ℝ) • y) x =
      (2 : ℝ) • ∇ (fun y : E ↦ ‖y‖ ^ (-(Module.finrank ℝ E : ℝ)) * ⟪y, F⟫_ℝ) x := by
  set p := -(Module.finrank ℝ E : ℝ)
  let g : E → ℝ := fun y ↦ ‖y‖ ^ p * ⟪y, F⟫_ℝ
  have hg_cd : ContDiffAt ℝ 2 g x :=
    ((contDiffAt_norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.mpr hx)).mul
      (contDiffAt_id.inner ℝ contDiffAt_const)
  have hΔg : Δ g x = 0 := by
    rw [show g = fun y ↦ ⟪F, y⟫_ℝ * ‖y‖ ^ p from
        funext fun y ↦ by simp [g, mul_comm, real_inner_comm],
      TauCeti.laplacian_inner_mul_norm_rpow_of_ne F p hx]
    simp [p]
  have hΔid : Δ (fun y : E ↦ y) x = 0 :=
    congrFun (ContinuousLinearMap.id ℝ E).laplacian x
  simpa [g, hΔg, hΔid, fderiv_fun_id] using
    hg_cd.laplacian_fun_smul (g := fun y : E ↦ y) contDiffAt_id

private lemma eval_div_dipole_sum {d : ℕ} {p : ℝ} {F x : EuclideanSpace ℝ (Fin d)}
    (hx_pos : 0 < ‖x‖) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (((‖x‖ ^ p * ⟪x, F⟫_ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) +
          ((p * ‖x‖ ^ (p - 2) * ⟪x, F⟫_ℝ) • innerSL ℝ x +
            ‖x‖ ^ p • innerSL ℝ F).smulRight x :
          EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
          EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      ((d : ℝ) + p + 1) * ‖x‖ ^ p * ⟪x, F⟫_ℝ := by
  have htr_id : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      ↑(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) = (d : ℝ) := by
    simp [LinearMap.trace_id]
  simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
    ContinuousLinearMap.coe_smulRight, map_add, map_smul, LinearMap.trace_smulRight, htr_id,
    LinearMap.add_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
    real_inner_self_eq_norm_sq, smul_eq_mul]
  have hrpow : ‖x‖ ^ (p - 2) * ‖x‖ ^ 2 = ‖x‖ ^ p := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hx_pos]; ring_nf
  have hkey : p * ‖x‖ ^ (p - 2) * ⟪x, F⟫_ℝ * ‖x‖ ^ 2 = p * ‖x‖ ^ p * ⟪x, F⟫_ℝ := by
    calc p * ‖x‖ ^ (p - 2) * ⟪x, F⟫_ℝ * ‖x‖ ^ 2
        = p * (‖x‖ ^ (p - 2) * ‖x‖ ^ 2) * ⟪x, F⟫_ℝ := by ring
      _ = p * ‖x‖ ^ p * ⟪x, F⟫_ℝ := by rw [hrpow]
  rw [hkey, real_inner_comm F x]; ring

/-! ### Smoothness, PDE satisfaction, scaling, and norm bounds in dimensions $d \ge 3$ -/

/-- The Stokeslet velocity field $\mathcal{U}^{\mathrm{St}}_{d, \nu}(F)$ is $C^\infty$ on
$\mathbb{R}^d \setminus \{0\}$. -/
theorem contDiffOn_stokesletVel (d : ℕ) (ν : ℝ) (F : EuclideanSpace ℝ (Fin d)) :
    ContDiffOn ℝ ∞ (stokesletVel d ν F) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))) := by
  intro x hx
  have hx0 : x ≠ 0 := mem_compl_singleton_iff.mp hx
  have hnorm : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) x := contDiffAt_norm ℝ hx0
  have h1 := (hnorm.rpow_const_of_ne (norm_ne_zero_iff.mpr hx0) (p := 2 - (d : ℝ))).smul
    (contDiffAt_const (c := F))
  have h2 := ((contDiffAt_const (c := (d : ℝ) - 2).mul
    (hnorm.rpow_const_of_ne (norm_ne_zero_iff.mpr hx0) (p := -(d : ℝ)))).mul
      (contDiffAt_id.inner ℝ (contDiffAt_const (c := F)))).smul contDiffAt_id
  rw [funext (stokesletVel_def d ν F)]
  exact ((h1.add h2).const_smul _).contDiffWithinAt

/-- The Stokeslet dipole pressure field $\mathcal{P}^{\mathrm{St}}_d(F)$ is $C^\infty$ on
$\mathbb{R}^d \setminus \{0\}$. -/
theorem contDiffOn_stokesletPress (d : ℕ) (F : EuclideanSpace ℝ (Fin d)) :
    ContDiffOn ℝ ∞ (stokesletPress d F) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))) := by
  intro x hx
  have hx0 : x ≠ 0 := mem_compl_singleton_iff.mp hx
  rw [funext (stokesletPress_def d F)]
  exact (contDiffAt_const.mul
    (((contDiffAt_norm ℝ hx0).rpow_const_of_ne (norm_ne_zero_iff.mpr hx0)).mul
      (contDiffAt_id.inner ℝ contDiffAt_const))).contDiffWithinAt

/-- Away from the origin, the $d$-dimensional Stokeslet velocity field is divergence-free. -/
theorem pointwiseDiv_stokesletVel (d : ℕ) (ν : ℝ) (F : EuclideanSpace ℝ (Fin d))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    pointwiseDiv (stokesletVel d ν F) x = 0 := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ (2 - (d : ℝ)) • F)
      ((((2 - (d : ℝ)) * ‖x‖ ^ (-(d : ℝ))) • innerSL ℝ x).smulRight F) x := by
    refine (TauCeti.hasFDerivAt_norm_rpow_of_ne (2 - (d : ℝ)) hx).smul_const F |>.congr_fderiv ?_
    ext v; simp [show 2 - (d : ℝ) - 2 = -(d : ℝ) by ring]
  have h2 : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin d) ↦ (((d : ℝ) - 2) * ‖y‖ ^ (-(d : ℝ)) * ⟪y, F⟫_ℝ) • y)
      (((d : ℝ) - 2) • ((‖x‖ ^ (-(d : ℝ)) * ⟪x, F⟫_ℝ) • ContinuousLinearMap.id ℝ _ +
        ((-(d : ℝ) * ‖x‖ ^ (-(d : ℝ) - 2) * ⟪x, F⟫_ℝ) • innerSL ℝ x +
          ‖x‖ ^ (-(d : ℝ)) • innerSL ℝ F).smulRight x)) x := by
    rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦
        (((d : ℝ) - 2) * ‖y‖ ^ (-(d : ℝ)) * ⟪y, F⟫_ℝ) • y) =
        fun y ↦ ((d : ℝ) - 2) • ((‖y‖ ^ (-(d : ℝ)) * ⟪y, F⟫_ℝ) • y) from by
      funext y; rw [smul_smul]; ring_nf]
    exact (hasFDerivAt_dipole_smul_id (-(d : ℝ)) F hx).const_smul ((d : ℝ) - 2)
  have hfd : fderiv ℝ (stokesletVel d ν F) x =
      (2 * ((d : ℝ) - 2) * unitSphereArea d * ν)⁻¹ •
        (((((2 - (d : ℝ)) * ‖x‖ ^ (-(d : ℝ))) • innerSL ℝ x).smulRight F) +
        ((d : ℝ) - 2) • ((‖x‖ ^ (-(d : ℝ)) * ⟪x, F⟫_ℝ) • ContinuousLinearMap.id ℝ _ +
          ((-(d : ℝ) * ‖x‖ ^ (-(d : ℝ) - 2) * ⟪x, F⟫_ℝ) • innerSL ℝ x +
            ‖x‖ ^ (-(d : ℝ)) • innerSL ℝ F).smulRight x)) := by
    rw [funext (stokesletVel_def d ν F)]
    exact ((h1.add h2).const_smul (2 * ((d : ℝ) - 2) * unitSphereArea d * ν)⁻¹).fderiv
  have htr1 : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      ↑((((2 - (d : ℝ)) * ‖x‖ ^ (-(d : ℝ))) • innerSL ℝ x).smulRight F) =
      (2 - (d : ℝ)) * ‖x‖ ^ (-(d : ℝ)) * ⟪x, F⟫_ℝ := by
    rw [ContinuousLinearMap.coe_smulRight, LinearMap.trace_smulRight]; simp [smul_eq_mul]
  rw [pointwiseDiv_apply, hfd, ContinuousLinearMap.toLinearMap_smul,
    ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul, map_smul, map_add,
    map_smul, eval_div_dipole_sum hx_pos, htr1, smul_eq_mul, smul_eq_mul]
  ring

/-- For $d \ge 3$ and $\nu > 0$, the Stokes momentum residual of the $d$-dimensional Stokeslet
vanishes at every $x \ne 0$. -/
theorem stokesResidual_stokeslet {d : ℕ} (hd : 3 ≤ d) {ν : ℝ} (hν : 0 < ν)
    (F : EuclideanSpace ℝ (Fin d)) {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    stokesResidual ν (stokesletVel d ν F) (stokesletPress d F) x = 0 := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ‖y‖ ^ (-(d : ℝ)) * ⟪y, F⟫_ℝ
  let f₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ ‖y‖ ^ (2 - (d : ℝ)) • F
  let f₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ (((d : ℝ) - 2) * ‖y‖ ^ (-(d : ℝ)) * ⟪y, F⟫_ℝ) • y
  have hf₁_cd : ContDiffAt ℝ 2 f₁ x :=
    ((contDiffAt_norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.mpr hx)).smul contDiffAt_const
  have hdip_cd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ g y • y) x :=
    (((contDiffAt_norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.mpr hx)).mul
      (contDiffAt_id.inner ℝ contDiffAt_const)).smul contDiffAt_id
  have hf₂_fun : f₂ = ((d : ℝ) - 2) • (fun y ↦ g y • y) := by
    funext y; simp only [f₂, g, Pi.smul_apply, smul_smul]; ring_nf
  have hf₂_cd : ContDiffAt ℝ 2 f₂ x := hf₂_fun ▸ hdip_cd.const_smul ((d : ℝ) - 2)
  have hΔ1 : Δ f₁ x = 0 := by
    let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) F
    have hcd0 : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ (2 - (d : ℝ))) x :=
      (contDiffAt_norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.mpr hx)
    rw [show f₁ = L ∘ (fun y ↦ ‖y‖ ^ (2 - (d : ℝ))) from funext fun y ↦ by simp [f₁, L],
      hcd0.laplacian_CLM_comp_left, Function.comp_apply, TauCeti.laplacian_norm_rpow_of_ne _ hx]
    simp only [finrank_euclideanSpace, Fintype.card_fin]
    rw [show (2 - (d : ℝ)) * (2 - (d : ℝ) + (d : ℝ) - 2) * ‖x‖ ^ (2 - (d : ℝ) - 2) = 0 by ring,
      map_zero]
  have hΔ2 : Δ f₂ x = (2 * ((d : ℝ) - 2)) • ∇ g x := by
    rw [hf₂_fun, laplacian_smul _ hdip_cd]
    have hlap_dip := laplacian_dipole_smul_id F hx
    simp only [finrank_euclideanSpace, Fintype.card_fin] at hlap_dip
    change ((d : ℝ) - 2) • Δ (fun y ↦ (‖y‖ ^ (-(d : ℝ)) * ⟪y, F⟫_ℝ) • y) x =
      (2 * ((d : ℝ) - 2)) • ∇ (fun y ↦ ‖y‖ ^ (-(d : ℝ)) * ⟪y, F⟫_ℝ) x
    rw [hlap_dip, smul_smul, mul_comm]
  have hΔvel : Δ (stokesletVel d ν F) x =
      (2 * ((d : ℝ) - 2) * unitSphereArea d * ν)⁻¹ • ((2 * ((d : ℝ) - 2)) • ∇ g x) := by
    rw [show stokesletVel d ν F = (2 * ((d : ℝ) - 2) * unitSphereArea d * ν)⁻¹ • (f₁ + f₂) from
        funext (stokesletVel_def d ν F),
      laplacian_smul (f := f₁ + f₂) _ (hf₁_cd.add hf₂_cd),
      hf₁_cd.laplacian_add hf₂_cd, hΔ1, hΔ2, zero_add]
  have hgrad_press : ∇ (stokesletPress d F) x = (unitSphereArea d)⁻¹ • ∇ g x := by
    rw [show stokesletPress d F = (unitSphereArea d)⁻¹ • g from funext (stokesletPress_def d F),
      TauCeti.gradient_const_smul, starRingEnd_apply, star_trivial]
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd2 : (d : ℝ) - 2 ≠ 0 := by linarith
  have harea : unitSphereArea d ≠ 0 := (unitSphereArea_pos (by omega)).ne'
  have hν0 : ν ≠ 0 := hν.ne'
  rw [stokesResidual_def, hΔvel, hgrad_press, smul_smul, smul_smul, ← neg_smul, ← add_smul]
  rw [show -(ν * (2 * ((d : ℝ) - 2) * unitSphereArea d * ν)⁻¹ * (2 * ((d : ℝ) - 2))) +
      (unitSphereArea d)⁻¹ = 0 by field_simp; ring, zero_smul]

/-- **Classical homogeneous Stokes PDE satisfaction for $d \ge 3$.** For $d \ge 3$, $\nu > 0$,
and any point force $F \in \mathbb{R}^d$, $(\mathcal{U}^{\mathrm{St}}_{d, \nu}(F),
\mathcal{P}^{\mathrm{St}}_d(F))$ solves the homogeneous classical Stokes system on
$\mathbb{R}^d \setminus \{0\}$. -/
theorem isHomogeneousStokesOn_stokeslet {d : ℕ} (hd : 3 ≤ d) {ν : ℝ} (hν : 0 < ν)
    (F : EuclideanSpace ℝ (Fin d)) :
    IsHomogeneousStokesOn ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))) ν
      (stokesletVel d ν F) (stokesletPress d F) := by
  rw [isHomogeneousStokesOn_iff, isClassicalStokesSolutionOn_iff]
  exact ⟨(contDiffOn_stokesletVel d ν F).of_le (by simp),
    (contDiffOn_stokesletPress d F).differentiableOn (by simp),
    fun _ hx ↦ pointwiseDiv_stokesletVel d ν F (mem_compl_singleton_iff.mp hx),
    fun _ hx ↦ stokesResidual_stokeslet hd hν F (mem_compl_singleton_iff.mp hx)⟩

/-- Explicit three-dimensional Stokeslet velocity formula
$\mathcal{U}^{\mathrm{St}}_{3, \nu}(F)(x) = \frac{1}{8 \pi \nu}\left(\|x\|^{-1} F +
\|x\|^{-3} \langle x, F \rangle x\right)$. -/
theorem stokesletVel_three (ν : ℝ) (F x : EuclideanSpace ℝ (Fin 3)) :
    stokesletVel 3 ν F x =
      (8 * Real.pi * ν)⁻¹ • (‖x‖⁻¹ • F + (‖x‖ ^ (-3 : ℝ) * ⟪x, F⟫_ℝ) • x) := by
  rw [stokesletVel_def, unitSphereArea_three,
    show (2 * (((3 : ℕ) : ℝ) - 2) * (4 * Real.pi) * ν)⁻¹ = (8 * Real.pi * ν)⁻¹ from
      congrArg Inv.inv (by ring),
    show (2 : ℝ) - (3 : ℕ) = -1 by norm_num, show ((3 : ℕ) : ℝ) - 2 = 1 by norm_num,
    show -((3 : ℕ) : ℝ) = -3 by norm_num, Real.rpow_neg_one, one_mul]

/-- Explicit three-dimensional Stokeslet pressure formula
$\mathcal{P}^{\mathrm{St}}_3(F)(x) = \frac{\langle x, F \rangle}{4 \pi \|x\|^3}$. -/
theorem stokesletPress_three (F x : EuclideanSpace ℝ (Fin 3)) :
    stokesletPress 3 F x = (4 * Real.pi)⁻¹ * (‖x‖ ^ (-3 : ℝ) * ⟪x, F⟫_ℝ) := by
  rw [stokesletPress_def, unitSphereArea_three]; norm_num

/-- Positive dilation homogeneity of degree $2 - d$ for the $d$-dimensional Stokeslet velocity. -/
theorem stokesletVel_smul_right (d : ℕ) (ν : ℝ) (F : EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) (x : EuclideanSpace ℝ (Fin d)) :
    stokesletVel d ν F (lam • x) = lam ^ (2 - (d : ℝ)) • stokesletVel d ν F x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hpow : lam ^ (-(d : ℝ)) * lam * lam = lam ^ (2 - (d : ℝ)) := by
      rw [← Real.rpow_add_one hlam.ne', ← Real.rpow_add_one hlam.ne']; congr 1; ring
    rw [stokesletVel_def, stokesletVel_def,
      smul_comm (lam ^ (2 - (d : ℝ))) (2 * ((d : ℝ) - 2) * unitSphereArea d * ν)⁻¹]
    congr 1
    rw [norm_smul, Real.norm_of_nonneg hlam.le, Real.mul_rpow hlam.le hx_pos.le,
      Real.mul_rpow hlam.le hx_pos.le, real_inner_smul_left, smul_add, smul_smul, smul_smul,
      smul_smul]
    exact congrArg (_ + ·) (congrArg (· • x) (by
      calc ((d : ℝ) - 2) * (lam ^ (-(d : ℝ)) * ‖x‖ ^ (-(d : ℝ))) * (lam * ⟪x, F⟫_ℝ) * lam
          = (lam ^ (-(d : ℝ)) * lam * lam) *
              (((d : ℝ) - 2) * ‖x‖ ^ (-(d : ℝ)) * ⟪x, F⟫_ℝ) := by ring
        _ = lam ^ (2 - (d : ℝ)) * (((d : ℝ) - 2) * ‖x‖ ^ (-(d : ℝ)) * ⟪x, F⟫_ℝ) := by rw [hpow]))

/-- Positive dilation homogeneity of degree $1 - d$ for the Stokeslet pressure field. -/
theorem stokesletPress_smul_right (d : ℕ) (F : EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) (x : EuclideanSpace ℝ (Fin d)) :
    stokesletPress d F (lam • x) = lam ^ (1 - (d : ℝ)) * stokesletPress d F x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [stokesletPress_def, stokesletPress_def, norm_smul, Real.norm_of_nonneg hlam.le,
      Real.mul_rpow hlam.le hx_pos.le, real_inner_smul_left]
    have hpow : lam ^ (-(d : ℝ)) * lam = lam ^ (1 - (d : ℝ)) := by
      rw [← Real.rpow_add_one hlam.ne']; congr 1; ring
    calc (unitSphereArea d)⁻¹ * (lam ^ (-(d : ℝ)) * ‖x‖ ^ (-(d : ℝ)) * (lam * ⟪x, F⟫_ℝ))
        = (lam ^ (-(d : ℝ)) * lam) * ((unitSphereArea d)⁻¹ * (‖x‖ ^ (-(d : ℝ)) * ⟪x, F⟫_ℝ)) := by
            ring
      _ = lam ^ (1 - (d : ℝ)) * ((unitSphereArea d)⁻¹ * (‖x‖ ^ (-(d : ℝ)) * ⟪x, F⟫_ℝ)) := by
            rw [hpow]

/-- Strict positivity of the Stokeslet velocity alignment $\langle \mathcal{U}^{\mathrm{St}}_{d,
\nu}(F)(x), F \rangle > 0$ for $d \ge 3$, $\nu > 0$, $x \ne 0$, and $F \ne 0$. -/
theorem inner_stokesletVel_pos {d : ℕ} (hd : 3 ≤ d) {ν : ℝ} (hν : 0 < ν)
    {F x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) (hF : F ≠ 0) :
    0 < ⟪stokesletVel d ν F x, F⟫_ℝ := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd2 : 0 < (d : ℝ) - 2 := by linarith
  have harea : 0 < unitSphereArea d := unitSphereArea_pos (by omega)
  have hc : 0 < (2 * ((d : ℝ) - 2) * unitSphereArea d * ν)⁻¹ := by positivity
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hF_pos : 0 < ‖F‖ := norm_pos_iff.mpr hF
  rw [stokesletVel_def, real_inner_smul_left, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq]
  have h1 : 0 < ‖x‖ ^ (2 - (d : ℝ)) * ‖F‖ ^ 2 := by positivity
  have h2 : 0 ≤ ((d : ℝ) - 2) * ‖x‖ ^ (-(d : ℝ)) * ⟪x, F⟫_ℝ * ⟪x, F⟫_ℝ := by
    calc 0 ≤ (((d : ℝ) - 2) * ‖x‖ ^ (-(d : ℝ))) * (⟪x, F⟫_ℝ * ⟪x, F⟫_ℝ) :=
          mul_nonneg (mul_nonneg hd2.le (Real.rpow_nonneg hx_pos.le _)) (mul_self_nonneg _)
      _ = ((d : ℝ) - 2) * ‖x‖ ^ (-(d : ℝ)) * ⟪x, F⟫_ℝ * ⟪x, F⟫_ℝ := by ring
  exact mul_pos hc (by linarith)

private lemma stokeslet_inner_core_norm_sq {d : ℕ} (F : EuclideanSpace ℝ (Fin d))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    ‖‖x‖ ^ (2 - (d : ℝ)) • F + (((d : ℝ) - 2) * ‖x‖ ^ (-(d : ℝ)) * ⟪x, F⟫_ℝ) • x‖ ^ 2 =
      (‖x‖ ^ (2 - (d : ℝ))) ^ 2 *
        (‖F‖ ^ 2 + (((d : ℝ) - 1) ^ 2 - 1) * (⟪x, F⟫_ℝ / ‖x‖) ^ 2) := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hx_ne : ‖x‖ ≠ 0 := hx_pos.ne'
  have hrpow : ‖x‖ ^ (-(d : ℝ)) = ‖x‖ ^ (2 - (d : ℝ)) * (‖x‖ ^ 2)⁻¹ := by
    rw [show 2 - (d : ℝ) = -(d : ℝ) + (2 : ℕ) by push_cast; ring,
      Real.rpow_add hx_pos, Real.rpow_natCast]; field_simp
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm F x,
    abs_of_pos (Real.rpow_pos_of_pos hx_pos _), mul_pow, mul_pow, sq_abs, hrpow]
  field_simp; ring

/-- Two-sided sharp norm bounds for the $d$-dimensional Stokeslet velocity ($d \ge 3$, $\nu > 0$,
$x \ne 0$). -/
theorem norm_stokesletVel_bounds {d : ℕ} (hd : 3 ≤ d) {ν : ℝ} (hν : 0 < ν)
    (F : EuclideanSpace ℝ (Fin d)) {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    (‖F‖ / (2 * ((d : ℝ) - 2) * unitSphereArea d * ν)) * ‖x‖ ^ (2 - (d : ℝ)) ≤
        ‖stokesletVel d ν F x‖ ∧
      ‖stokesletVel d ν F x‖ ≤
        (((d : ℝ) - 1) * ‖F‖ / (2 * ((d : ℝ) - 2) * unitSphereArea d * ν)) *
          ‖x‖ ^ (2 - (d : ℝ)) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd2 : 0 < (d : ℝ) - 2 := by linarith
  have hd1 : 1 ≤ (d : ℝ) - 1 := by linarith
  have harea : 0 < unitSphereArea d := unitSphereArea_pos (by omega)
  have hden : 0 < 2 * ((d : ℝ) - 2) * unitSphereArea d * ν := by positivity
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hrp_pos : 0 < ‖x‖ ^ (2 - (d : ℝ)) := Real.rpow_pos_of_pos hx_pos _
  have hcoef_nn : 0 ≤ ((d : ℝ) - 1) ^ 2 - 1 := by nlinarith
  have hcs : (⟪x, F⟫_ℝ / ‖x‖) ^ 2 ≤ ‖F‖ ^ 2 := by
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos hx_pos), ← sq_abs]
    calc |⟪x, F⟫_ℝ| ^ 2 ≤ (‖x‖ * ‖F‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x F) 2
      _ = ‖F‖ ^ 2 * ‖x‖ ^ 2 := by ring
  have hlow_sq :
      (‖x‖ ^ (2 - (d : ℝ)) * ‖F‖) ^ 2 ≤
        ‖‖x‖ ^ (2 - (d : ℝ)) • F + (((d : ℝ) - 2) * ‖x‖ ^ (-(d : ℝ)) * ⟪x, F⟫_ℝ) • x‖ ^ 2 := by
    rw [stokeslet_inner_core_norm_sq F hx]
    calc (‖x‖ ^ (2 - (d : ℝ)) * ‖F‖) ^ 2 = (‖x‖ ^ (2 - (d : ℝ))) ^ 2 * ‖F‖ ^ 2 := by ring
      _ ≤ (‖x‖ ^ (2 - (d : ℝ))) ^ 2 *
            (‖F‖ ^ 2 + (((d : ℝ) - 1) ^ 2 - 1) * (⟪x, F⟫_ℝ / ‖x‖) ^ 2) := by
          gcongr; exact le_add_of_nonneg_right (mul_nonneg hcoef_nn (sq_nonneg _))
  have hupp_sq :
      ‖‖x‖ ^ (2 - (d : ℝ)) • F + (((d : ℝ) - 2) * ‖x‖ ^ (-(d : ℝ)) * ⟪x, F⟫_ℝ) • x‖ ^ 2 ≤
        (‖x‖ ^ (2 - (d : ℝ)) * (((d : ℝ) - 1) * ‖F‖)) ^ 2 := by
    rw [stokeslet_inner_core_norm_sq F hx]
    calc (‖x‖ ^ (2 - (d : ℝ))) ^ 2 *
          (‖F‖ ^ 2 + (((d : ℝ) - 1) ^ 2 - 1) * (⟪x, F⟫_ℝ / ‖x‖) ^ 2)
        ≤ (‖x‖ ^ (2 - (d : ℝ))) ^ 2 * (‖F‖ ^ 2 + (((d : ℝ) - 1) ^ 2 - 1) * ‖F‖ ^ 2) := by gcongr
      _ = (‖x‖ ^ (2 - (d : ℝ)) * (((d : ℝ) - 1) * ‖F‖)) ^ 2 := by ring
  rw [stokesletVel_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hden]
  refine ⟨?_, ?_⟩
  · calc (‖F‖ / (2 * ((d : ℝ) - 2) * unitSphereArea d * ν)) * ‖x‖ ^ (2 - (d : ℝ))
        = (2 * ((d : ℝ) - 2) * unitSphereArea d * ν)⁻¹ * (‖x‖ ^ (2 - (d : ℝ)) * ‖F‖) := by ring
      _ ≤ (2 * ((d : ℝ) - 2) * unitSphereArea d * ν)⁻¹ *
            ‖‖x‖ ^ (2 - (d : ℝ)) • F + (((d : ℝ) - 2) * ‖x‖ ^ (-(d : ℝ)) * ⟪x, F⟫_ℝ) • x‖ :=
          mul_le_mul_of_nonneg_left (le_of_sq_le_sq hlow_sq (norm_nonneg _))
            (inv_nonneg.mpr hden.le)
  · calc (2 * ((d : ℝ) - 2) * unitSphereArea d * ν)⁻¹ *
          ‖‖x‖ ^ (2 - (d : ℝ)) • F + (((d : ℝ) - 2) * ‖x‖ ^ (-(d : ℝ)) * ⟪x, F⟫_ℝ) • x‖
        ≤ (2 * ((d : ℝ) - 2) * unitSphereArea d * ν)⁻¹ *
            (‖x‖ ^ (2 - (d : ℝ)) * (((d : ℝ) - 1) * ‖F‖)) :=
          mul_le_mul_of_nonneg_left (le_of_sq_le_sq hupp_sq (by positivity))
            (inv_nonneg.mpr hden.le)
      _ = (((d : ℝ) - 1) * ‖F‖ / (2 * ((d : ℝ) - 2) * unitSphereArea d * ν)) *
            ‖x‖ ^ (2 - (d : ℝ)) := by ring

/-- Sharp lower bound on the $d$-dimensional Stokeslet velocity norm ($d \ge 3$, $\nu > 0$). -/
theorem le_norm_stokesletVel {d : ℕ} (hd : 3 ≤ d) {ν : ℝ} (hν : 0 < ν)
    (F : EuclideanSpace ℝ (Fin d)) {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    (‖F‖ / (2 * ((d : ℝ) - 2) * unitSphereArea d * ν)) * ‖x‖ ^ (2 - (d : ℝ)) ≤
      ‖stokesletVel d ν F x‖ :=
  (norm_stokesletVel_bounds hd hν F hx).1

/-- Sharp upper bound on the $d$-dimensional Stokeslet velocity norm ($d \ge 3$, $\nu > 0$). -/
theorem norm_stokesletVel_le {d : ℕ} (hd : 3 ≤ d) {ν : ℝ} (hν : 0 < ν)
    (F : EuclideanSpace ℝ (Fin d)) {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    ‖stokesletVel d ν F x‖ ≤
      (((d : ℝ) - 1) * ‖F‖ / (2 * ((d : ℝ) - 2) * unitSphereArea d * ν)) *
        ‖x‖ ^ (2 - (d : ℝ)) :=
  (norm_stokesletVel_bounds hd hν F hx).2

/-- Far-field decay $\mathcal{U}^{\mathrm{St}}_{d, \nu}(F)(x) \to 0$ as $\|x\| \to \infty$
($d \ge 3$, $\nu > 0$). -/
theorem tendsto_stokesletVel_cocompact {d : ℕ} (hd : 3 ≤ d) {ν : ℝ} (hν : 0 < ν)
    (F : EuclideanSpace ℝ (Fin d)) :
    Tendsto (stokesletVel d ν F) (Filter.cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hpow : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (2 - (d : ℝ)))
      (Filter.cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0) := by
    rw [show 2 - (d : ℝ) = -((d : ℝ) - 2) by ring]
    exact (tendsto_rpow_neg_atTop (by linarith : 0 < (d : ℝ) - 2)).comp tendsto_norm_cocompact_atTop
  have hlim := hpow.const_mul (((d : ℝ) - 1) * ‖F‖ / (2 * ((d : ℝ) - 2) * unitSphereArea d * ν))
  rw [mul_zero] at hlim
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop 0] with x hx
  exact norm_stokesletVel_le hd hν F (norm_pos_iff.mp hx)

/-- Far-field decay $\mathcal{P}^{\mathrm{St}}_d(F)(x) \to 0$ as $\|x\| \to \infty$ ($d \ge 2$). -/
theorem tendsto_stokesletPress_cocompact {d : ℕ} (hd : 2 ≤ d) (F : EuclideanSpace ℝ (Fin d)) :
    Tendsto (stokesletPress d F) (Filter.cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hpow : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (1 - (d : ℝ)))
      (Filter.cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0) := by
    rw [show 1 - (d : ℝ) = -((d : ℝ) - 1) by ring]
    exact (tendsto_rpow_neg_atTop (by linarith : 0 < (d : ℝ) - 1)).comp tendsto_norm_cocompact_atTop
  have hlim := hpow.const_mul ((unitSphereArea d)⁻¹ * ‖F‖)
  rw [mul_zero] at hlim
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop 0] with x hx
  have harea : 0 ≤ (unitSphereArea d)⁻¹ := inv_nonneg.mpr (unitSphereArea_nonneg d)
  have hsplit : ‖x‖ ^ (-(d : ℝ)) * ‖x‖ = ‖x‖ ^ (1 - (d : ℝ)) := by
    rw [← Real.rpow_add_one hx.ne']; congr 1; ring
  rw [Real.norm_eq_abs, stokesletPress_def, abs_mul, abs_mul,
    abs_of_nonneg harea, abs_of_pos (Real.rpow_pos_of_pos hx _)]
  calc (unitSphereArea d)⁻¹ * (‖x‖ ^ (-(d : ℝ)) * |⟪x, F⟫_ℝ|)
      ≤ (unitSphereArea d)⁻¹ * (‖x‖ ^ (-(d : ℝ)) * (‖x‖ * ‖F‖)) := by
        gcongr; exact abs_real_inner_le_norm x F
    _ = (unitSphereArea d)⁻¹ * ‖F‖ * (‖x‖ ^ (-(d : ℝ)) * ‖x‖) := by ring
    _ = (unitSphereArea d)⁻¹ * ‖F‖ * ‖x‖ ^ (1 - (d : ℝ)) := by rw [hsplit]

/-! ### Planar logarithmic Stokeslet ($d = 2$): PDE satisfaction, dilation shift, and blow-up -/

/-- The planar logarithmic Stokeslet velocity field $\mathcal{U}^{\mathrm{St}}_{2, \nu}(F)$ is
$C^\infty$ on $\mathbb{R}^2 \setminus \{0\}$. -/
theorem contDiffOn_planarStokesletVel (ν : ℝ) (F : EuclideanSpace ℝ (Fin 2)) :
    ContDiffOn ℝ ∞ (planarStokesletVel ν F) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro x hx
  have hx0 : x ≠ 0 := mem_compl_singleton_iff.mp hx
  have hnorm : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖) x := contDiffAt_norm ℝ hx0
  have h1 := (((Real.contDiffAt_log.2 (norm_ne_zero_iff.mpr hx0)).comp x hnorm).neg).smul
    (contDiffAt_const (c := F))
  have h2 := ((hnorm.rpow_const_of_ne (norm_ne_zero_iff.mpr hx0) (p := -2)).mul
    (contDiffAt_id.inner ℝ (contDiffAt_const (c := F)))).smul contDiffAt_id
  rw [funext (planarStokesletVel_def ν F)]
  exact ((h1.add h2).const_smul _).contDiffWithinAt

/-- Away from the origin, the planar logarithmic Stokeslet velocity field is divergence-free. -/
theorem pointwiseDiv_planarStokesletVel (ν : ℝ) (F : EuclideanSpace ℝ (Fin 2))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    pointwiseDiv (planarStokesletVel ν F) x = 0 := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (-Real.log ‖y‖) • F)
      (((-(‖x‖ ^ 2)⁻¹) • innerSL ℝ x).smulRight F) x := by
    refine (TauCeti.hasFDerivAt_log_norm_of_ne hx).neg.smul_const F |>.congr_fderiv ?_
    ext v; simp
  have h2 := hasFDerivAt_dipole_smul_id (-2 : ℝ) F hx
  have hfd : fderiv ℝ (planarStokesletVel ν F) x =
      (4 * Real.pi * ν)⁻¹ • (((-(‖x‖ ^ 2)⁻¹) • innerSL ℝ x).smulRight F +
        ((‖x‖ ^ (-2 : ℝ) * ⟪x, F⟫_ℝ) • ContinuousLinearMap.id ℝ _ +
          (((-2 : ℝ) * ‖x‖ ^ ((-2 : ℝ) - 2) * ⟪x, F⟫_ℝ) • innerSL ℝ x +
            ‖x‖ ^ (-2 : ℝ) • innerSL ℝ F).smulRight x)) := by
    rw [funext (planarStokesletVel_def ν F)]
    exact ((h1.add h2).const_smul (4 * Real.pi * ν)⁻¹).fderiv
  have hrpow1 : ‖x‖ ^ (-2 : ℝ) = (‖x‖ ^ 2)⁻¹ := by rw [Real.rpow_neg hx_pos.le, Real.rpow_two]
  have htr1 : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
      ↑(((-(‖x‖ ^ 2)⁻¹) • innerSL ℝ x).smulRight F) = -(‖x‖ ^ 2)⁻¹ * ⟪x, F⟫_ℝ := by
    rw [ContinuousLinearMap.coe_smulRight, LinearMap.trace_smulRight]; simp [smul_eq_mul]
  rw [pointwiseDiv_apply, hfd, ContinuousLinearMap.toLinearMap_smul,
    ContinuousLinearMap.toLinearMap_add, map_smul, map_add, eval_div_dipole_sum hx_pos,
    htr1, Nat.cast_ofNat, hrpow1, smul_eq_mul]
  ring

/-- For $\nu > 0$, the Stokes momentum residual of the planar logarithmic Stokeslet vanishes on
$\mathbb{R}^2 \setminus \{0\}$. -/
theorem stokesResidual_planarStokesletVel {ν : ℝ} (hν : 0 < ν) (F : EuclideanSpace ℝ (Fin 2))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    stokesResidual ν (planarStokesletVel ν F) (stokesletPress 2 F) x = 0 := by
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ‖y‖ ^ (-2 : ℝ) * ⟪y, F⟫_ℝ
  let f₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y ↦ (-Real.log ‖y‖) • F
  let f₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y ↦ g y • y
  have hf₁_cd : ContDiffAt ℝ 2 f₁ x :=
    (((Real.contDiffAt_log.2 (norm_ne_zero_iff.mpr hx)).comp x
      (contDiffAt_norm ℝ hx)).neg).smul contDiffAt_const
  have hf₂_cd : ContDiffAt ℝ 2 f₂ x :=
    (((contDiffAt_norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.mpr hx)).mul
      (contDiffAt_id.inner ℝ contDiffAt_const)).smul contDiffAt_id
  have hΔ1 : Δ f₁ x = 0 := by
    let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-F)
    have hcd0 : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.log ‖y‖) x :=
      (Real.contDiffAt_log.2 (norm_ne_zero_iff.mpr hx)).comp x (contDiffAt_norm ℝ hx)
    rw [show f₁ = L ∘ (fun y ↦ Real.log ‖y‖) from funext fun y ↦ by simp [f₁, L],
      hcd0.laplacian_CLM_comp_left, Function.comp_apply, TauCeti.laplacian_log_norm_of_ne hx]
    simp [finrank_euclideanSpace, Fintype.card_fin]
  have hΔ2 : Δ f₂ x = (2 : ℝ) • ∇ g x := by
    have hlap_dip := laplacian_dipole_smul_id F hx
    simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.cast_ofNat] at hlap_dip
    exact hlap_dip
  have hΔvel : Δ (planarStokesletVel ν F) x = (4 * Real.pi * ν)⁻¹ • ((2 : ℝ) • ∇ g x) := by
    rw [show planarStokesletVel ν F = (4 * Real.pi * ν)⁻¹ • (f₁ + f₂) from
        funext (planarStokesletVel_def ν F),
      laplacian_smul (f := f₁ + f₂) _ (hf₁_cd.add hf₂_cd),
      hf₁_cd.laplacian_add hf₂_cd, hΔ1, hΔ2, zero_add]
  have hpress_eq : stokesletPress 2 F = (2 * Real.pi)⁻¹ • g := by
    funext y
    rw [stokesletPress_def, unitSphereArea_two, Pi.smul_apply, smul_eq_mul, Nat.cast_ofNat]
  have hgrad_press : ∇ (stokesletPress 2 F) x = (2 * Real.pi)⁻¹ • ∇ g x := by
    rw [hpress_eq, TauCeti.gradient_const_smul, starRingEnd_apply, star_trivial]
  have hν0 : ν ≠ 0 := hν.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [stokesResidual_def, hΔvel, hgrad_press, smul_smul, smul_smul, ← neg_smul, ← add_smul]
  rw [show -(ν * (4 * Real.pi * ν)⁻¹ * 2) + (2 * Real.pi)⁻¹ = 0 by field_simp; ring, zero_smul]

/-- **Classical homogeneous Stokes PDE satisfaction in dimension $2$.** For $\nu > 0$ and any point
force $F \in \mathbb{R}^2$, the pair
$(\mathcal{U}^{\mathrm{St}}_{2, \nu}(F), \mathcal{P}^{\mathrm{St}}_2(F))$
is a homogeneous classical Stokes solution on $\mathbb{R}^2 \setminus \{0\}$. -/
theorem isHomogeneousStokesOn_planarStokesletVel {ν : ℝ} (hν : 0 < ν)
    (F : EuclideanSpace ℝ (Fin 2)) :
    IsHomogeneousStokesOn ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) ν
      (planarStokesletVel ν F) (stokesletPress 2 F) := by
  rw [isHomogeneousStokesOn_iff, isClassicalStokesSolutionOn_iff]
  exact ⟨(contDiffOn_planarStokesletVel ν F).of_le (by simp),
    (contDiffOn_stokesletPress 2 F).differentiableOn (by simp),
    fun _ hx ↦ pointwiseDiv_planarStokesletVel ν F (mem_compl_singleton_iff.mp hx),
    fun _ hx ↦ stokesResidual_planarStokesletVel hν F (mem_compl_singleton_iff.mp hx)⟩

/-- **Logarithmic dilation shift for the planar Stokeslet.** For $\lambda > 0$ and $x \ne 0$,
$\mathcal{U}^{\mathrm{St}}_{2, \nu}(F)(\lambda x) =
\mathcal{U}^{\mathrm{St}}_{2, \nu}(F)(x) - \frac{\log \lambda}{4 \pi \nu} F$. -/
theorem planarStokesletVel_smul_right (ν : ℝ) (F : EuclideanSpace ℝ (Fin 2))
    {lam : ℝ} (hlam : 0 < lam) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    planarStokesletVel ν F (lam • x) =
      planarStokesletVel ν F x - (Real.log lam / (4 * Real.pi * ν)) • F := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hdip : ((lam * ‖x‖) ^ (-2 : ℝ) * (lam * ⟪x, F⟫_ℝ)) • (lam • x) =
      (‖x‖ ^ (-2 : ℝ) * ⟪x, F⟫_ℝ) • x := by
    rw [Real.mul_rpow hlam.le hx_pos.le, smul_smul]; refine congrArg (· • x) ?_
    rw [Real.rpow_neg hlam.le, Real.rpow_two]; field_simp
  have hlog_eq : (-(Real.log lam + Real.log ‖x‖)) • F + (‖x‖ ^ (-2 : ℝ) * ⟪x, F⟫_ℝ) • x =
      ((-Real.log ‖x‖) • F + (‖x‖ ^ (-2 : ℝ) * ⟪x, F⟫_ℝ) • x) + (-Real.log lam) • F := by
    rw [neg_add, add_smul]; abel
  have hshift : (4 * Real.pi * ν)⁻¹ • ((-Real.log lam) • F) =
      -((Real.log lam / (4 * Real.pi * ν)) • F) := by
    rw [smul_smul, ← neg_smul]; exact congrArg (· • F) (by ring)
  rw [planarStokesletVel_def, planarStokesletVel_def, norm_smul, Real.norm_of_nonneg hlam.le,
    Real.log_mul hlam.ne' hx_pos.ne', real_inner_smul_left, hdip, hlog_eq, smul_add, hshift,
    sub_eq_add_neg]

/-- **Logarithmic far-field blow-up of the planar Stokeslet.** For $\nu > 0$ and $F \ne 0$,
$\|\mathcal{U}^{\mathrm{St}}_{2, \nu}(F)(x)\| \to +\infty$ as $\|x\| \to +\infty$. -/
theorem tendsto_norm_planarStokesletVel_cocompact_atTop {ν : ℝ} (hν : 0 < ν)
    {F : EuclideanSpace ℝ (Fin 2)} (hF : F ≠ 0) :
    Tendsto (fun x ↦ ‖planarStokesletVel ν F x‖)
      (Filter.cocompact (EuclideanSpace ℝ (Fin 2))) Filter.atTop := by
  have hF_pos : 0 < ‖F‖ := norm_pos_iff.mpr hF
  have hc_pos : 0 < (4 * Real.pi * ν)⁻¹ := by positivity
  have hlog : Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.log ‖x‖)
      (Filter.cocompact (EuclideanSpace ℝ (Fin 2))) Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_norm_cocompact_atTop
  have hlow : Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (4 * Real.pi * ν)⁻¹ * ((Real.log ‖x‖ - 1) * ‖F‖))
      (Filter.cocompact (EuclideanSpace ℝ (Fin 2))) Filter.atTop :=
    ((hlog.atTop_add tendsto_const_nhds).atTop_mul_const hF_pos).const_mul_atTop hc_pos
  refine tendsto_atTop_mono' _ ?_ hlow
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop (Real.exp 1)] with x hx
  have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le (Real.exp_pos 1) hx
  have hlog1 : 1 ≤ Real.log ‖x‖ := (Real.le_log_iff_exp_le hx_pos).mpr hx
  have hlog_nn : 0 ≤ Real.log ‖x‖ := by linarith
  let v := (‖x‖ ^ (-2 : ℝ) * ⟪x, F⟫_ℝ) • x
  have hdip_le : ‖v‖ ≤ ‖F‖ := by
    dsimp [v]
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx_pos _)]
    have hrpow : ‖x‖ ^ (-2 : ℝ) * ‖x‖ * ‖x‖ = 1 := by
      rw [Real.rpow_neg hx_pos.le, Real.rpow_two]; field_simp
    calc ‖x‖ ^ (-2 : ℝ) * |⟪x, F⟫_ℝ| * ‖x‖
        ≤ ‖x‖ ^ (-2 : ℝ) * (‖x‖ * ‖F‖) * ‖x‖ := by gcongr; exact abs_real_inner_le_norm x F
      _ = (‖x‖ ^ (-2 : ℝ) * ‖x‖ * ‖x‖) * ‖F‖ := by ring
      _ = ‖F‖ := by rw [hrpow, one_mul]
  have hmain_norm : ‖(-Real.log ‖x‖) • F‖ = Real.log ‖x‖ * ‖F‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hlog_nn]
  have htri : (Real.log ‖x‖ - 1) * ‖F‖ ≤ ‖(-Real.log ‖x‖) • F + v‖ := by
    have hsub := norm_sub_norm_le ((-Real.log ‖x‖) • F) (-v)
    rw [sub_neg_eq_add, norm_neg, hmain_norm] at hsub; nlinarith
  rw [planarStokesletVel_def, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
  exact mul_le_mul_of_nonneg_left htri hc_pos.le

end Stokeslet

end TauCeti.PDE

end
