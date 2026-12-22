module

public import PaperLib.Analysis.Calculus.VectorCalculus
public import PaperLib.Geometry.Sphere.GeographicChart
public import TauCeti.Analysis.Calculus.DifferentialForm.Stokes
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Parametric Three-Dimensional Stokes Theorems for Vector Fields

Classical Kelvin–Stokes theorems for vector fields $A : \mathbb{R}^3 \to \mathbb{R}^3$ pulled back
along $C^2$ parametrized surfaces in $\mathbb{R}^3$, derived from the exterior calculus of
differential $1$-forms on rectangles, spherical zones/caps, and annuli:

* Pullback $1$-form $\sigma^*(A^\flat)$ on $\mathbb{R}^2$ and $\mathbb{C}$, and its exterior
  derivative identity
  $\mathrm{d}(\sigma^*(A^\flat))(e_1, e_2) =
    \langle (\nabla \times A)(\sigma), \partial_1 \sigma \times \partial_2 \sigma \rangle$ via
  Schwarz symmetry of second Fréchet derivatives (`Electromagnetism.surfacePullbackOneForm`,
  `Electromagnetism.extDeriv_surfacePullbackOneForm`,
  `Electromagnetism.complexPullbackOneForm`,
  `Electromagnetism.extDeriv_complexPullbackOneForm`).
* Parametric Kelvin–Stokes theorem on coordinate rectangles $[a_1, b_1] \times [a_2, b_2]$
  (`Electromagnetism.integral2_vecCurl_cross_eq_boundary`) and the two-path homotopy flux
  formula when vertical boundary velocities vanish
  (`Electromagnetism.integral_sub_integral_eq_flux_of_homotopy`).
* Spherical-zone and spherical-cap Kelvin–Stokes theorems in geographic latitude–longitude
  coordinates (`Electromagnetism.sphericalZone_stokes`, `Electromagnetism.sphericalCapUpper_stokes`,
  `Electromagnetism.sphericalCapLower_stokes`, `Electromagnetism.shiftedSphericalZone_stokes`)
  and planar-immersed annular Kelvin–Stokes theorem
  (`Electromagnetism.annulus_vecCurl_eq_boundary`).

## Main declarations

* `Electromagnetism.surfacePullbackOneForm`, `Electromagnetism.surfacePullbackOneForm_def`,
  `Electromagnetism.surfacePullbackOneForm_apply`, `Electromagnetism.surfacePullbackOneForm_single`
* `Electromagnetism.extDeriv_surfacePullbackOneForm`
* `Electromagnetism.integral2_vecCurl_cross_eq_boundary`
* `Electromagnetism.integral_sub_integral_eq_flux_of_homotopy`
* `Electromagnetism.sphericalZone_stokes`, `Electromagnetism.sphericalCapUpper_stokes`,
  `Electromagnetism.sphericalCapLower_stokes`, `Electromagnetism.shiftedSphericalZone_stokes`
* `Electromagnetism.complexPullbackOneForm`, `Electromagnetism.complexPullbackOneForm_def`,
  `Electromagnetism.complexPullbackOneForm_apply`, `Electromagnetism.complexPullbackOneForm_single`,
  `Electromagnetism.extDeriv_complexPullbackOneForm`, `Electromagnetism.annulus_vecCurl_eq_boundary`
-/

public section

noncomputable section

namespace Electromagnetism

open Complex ContinuousLinearMap EuclideanSpace Geometry.Sphere InnerProductSpace MeasureTheory
  Set TauCeti VectorCalculus3D
open scoped ContDiff Manifold RealInnerProductSpace Topology

/-! ### Private exterior-derivative and geometric calculus helpers -/

private noncomputable def pullbackInnerForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Vec3 → Vec3) (σ : E → Vec3) (y : E) : E [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)
    ((innerSL ℝ (A (σ y))).comp (fderiv ℝ σ y))

private lemma contDiffAt_pullbackInnerForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Vec3 → Vec3} {σ : E → Vec3} {x : E}
    (hA : ContDiffAt ℝ 1 A (σ x)) (hσ : ContDiffAt ℝ 2 σ x) :
    ContDiffAt ℝ 1 (pullbackInnerForm A σ) x := by
  have hAσ : ContDiffAt ℝ 1 (fun y ↦ A (σ y)) x :=
    hA.comp x (hσ.of_le one_le_two)
  have hinner : ContDiffAt ℝ 1 (fun y ↦ innerSL ℝ (A (σ y))) x :=
    (innerSL ℝ : Vec3 →L[ℝ] (Vec3 →L[ℝ] ℝ)).contDiff.contDiffAt.comp x hAσ
  have hdf : ContDiffAt ℝ 1 (fderiv ℝ σ) x :=
    hσ.fderiv_right (m := 1) le_rfl
  have hcomp : ContDiffAt ℝ 1 (fun y ↦ (innerSL ℝ (A (σ y))).comp (fderiv ℝ σ y)) x :=
    (compL ℝ E Vec3 ℝ).isBoundedBilinearMap.contDiff.contDiffAt.comp x (hinner.prodMk hdf)
  exact (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
    (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp x hcomp

private lemma fderiv_coord_single_at {F : Vec3 → Vec3} {y : Vec3}
    (hF : DifferentiableAt ℝ F y) (i j : Fin 3) :
    fderiv ℝ (fun z ↦ F z j) y (single i 1) = fderiv ℝ F y (single i 1) j := by
  have hcomp : (fun z ↦ F z j) = (proj j : Vec3 →L[ℝ] ℝ) ∘ F := rfl
  rw [hcomp, fderiv_comp y (proj j : Vec3 →L[ℝ] ℝ).differentiableAt hF,
    (proj j : Vec3 →L[ℝ] ℝ).fderiv]
  rfl

private lemma vec3_eq_sum_single (v : Vec3) : v = ∑ i : Fin 3, v i • single i (1 : ℝ) := by
  ext j; simp [Pi.single_apply]

private lemma inner_fderiv_sub_swap_eq_inner_curl3D_cross
    {A : Vec3 → Vec3} {y : Vec3} (hA : DifferentiableAt ℝ A y) (u v : Vec3) :
    ⟪fderiv ℝ A y u, v⟫_ℝ - ⟪fderiv ℝ A y v, u⟫_ℝ =
      ⟪curl3D A y, euclideanCrossProduct u v⟫_ℝ := by
  have hexpand : ∀ a b : Vec3, ⟪fderiv ℝ A y a, b⟫_ℝ =
      ∑ j : Fin 3, ∑ i : Fin 3, a i * b j * fderiv ℝ (fun z ↦ A z j) y (single i 1) := by
    intro a b
    conv_lhs => rw [vec3_eq_sum_single a, map_sum, sum_inner]
    simp_rw [map_smul, real_inner_smul_left, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, fderiv_coord_single_at hA, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  rw [hexpand u v, hexpand v u, PiLp.inner_apply]
  simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, curl3D_apply_zero,
    curl3D_apply_one, curl3D_apply_two, TauCeti.coordinateDeriv_singleton,
    euclideanCrossProduct_apply_zero, euclideanCrossProduct_apply_one,
    euclideanCrossProduct_apply_two]
  ring

private lemma extDeriv_pullbackInnerForm_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Vec3 → Vec3} {σ : E → Vec3} {x : E}
    (hA : ContDiffAt ℝ 1 A (σ x)) (hσ : ContDiffAt ℝ 2 σ x) (u v : E) :
    extDeriv (pullbackInnerForm A σ) x ![u, v] =
      ⟪curl3D A (σ x), euclideanCrossProduct (fderiv ℝ σ x u) (fderiv ℝ σ x v)⟫_ℝ := by
  have hω_diff : DifferentiableAt ℝ (pullbackInnerForm A σ) x :=
    (contDiffAt_pullbackInnerForm hA hσ).differentiableAt one_ne_zero
  have hσ_diff : DifferentiableAt ℝ σ x := hσ.differentiableAt two_ne_zero
  have hA_diff : DifferentiableAt ℝ A (σ x) := hA.differentiableAt one_ne_zero
  have hdf_diff : DifferentiableAt ℝ (fderiv ℝ σ) x :=
    (hσ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hdir : ∀ w z : E,
      fderiv ℝ (fun y ↦ ⟪A (σ y), fderiv ℝ σ y w⟫_ℝ) x z =
        ⟪fderiv ℝ A (σ x) (fderiv ℝ σ x z), fderiv ℝ σ x w⟫_ℝ +
          ⟪A (σ x), fderiv ℝ (fderiv ℝ σ) x z w⟫_ℝ := by
    intro w z
    have h1 : HasFDerivAt (fun y ↦ A (σ y)) ((fderiv ℝ A (σ x)).comp (fderiv ℝ σ x)) x :=
      hA_diff.hasFDerivAt.comp x hσ_diff.hasFDerivAt
    have h2 := hdf_diff.hasFDerivAt.clm_apply (hasFDerivAt_const w x)
    have h12 := (h1.inner ℝ h2).fderiv
    have h12z := congr_arg (fun L : E →L[ℝ] ℝ ↦ L z) h12
    rw [h12z]
    simp [fderivInnerCLM_apply, real_inner_comm]
    ring
  rw [extDeriv_apply_pair_of_differentiableAt hω_diff u v]
  change fderiv ℝ (fun y ↦ ⟪A (σ y), fderiv ℝ σ y v⟫_ℝ) x u -
      fderiv ℝ (fun y ↦ ⟪A (σ y), fderiv ℝ σ y u⟫_ℝ) x v = _
  rw [hdir v u, hdir u v, (hσ.isSymmSndFDerivAt (by norm_num)).eq u v, add_sub_add_right_eq_sub,
    inner_fderiv_sub_swap_eq_inner_curl3D_cross hA_diff]

private noncomputable def sphereChartVec3 (a : ℝ) (p : ℝ × ℝ) : Vec3 :=
  WithLp.toLp 2 (spherePoint a p.1 p.2)

private lemma contDiff_sphereChartVec3 (a : ℝ) : ContDiff ℝ 2 (sphereChartVec3 a) := by
  have heq : sphereChartVec3 a =
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm ∘
        fun p : ℝ × ℝ ↦ ![a * (Real.cos p.1 * Real.cos p.2),
          a * (Real.cos p.1 * Real.sin p.2), a * Real.sin p.1] := by
    ext p i; fin_cases i <;> rfl
  rw [heq]
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.comp
    (contDiff_pi.mpr fun i ↦ ?_)
  fin_cases i
  · exact contDiff_const.mul ((Real.contDiff_cos.comp contDiff_fst).mul
      (Real.contDiff_cos.comp contDiff_snd))
  · exact contDiff_const.mul ((Real.contDiff_cos.comp contDiff_fst).mul
      (Real.contDiff_sin.comp contDiff_snd))
  · exact contDiff_const.mul (Real.contDiff_sin.comp contDiff_fst)

private lemma fderiv_sphereChartVec3_one_zero (a θ φ : ℝ) :
    fderiv ℝ (sphereChartVec3 a) (θ, φ) (1, 0) =
      WithLp.toLp 2 (coordBasisTheta a θ φ) := by
  have h1 : HasDerivAt (fun θ' ↦ sphereChartVec3 a (θ', φ))
      (WithLp.toLp 2 (coordBasisTheta a θ φ)) θ :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.hasFDerivAt.comp_hasDerivAt θ
      (hasDerivAt_spherePoint_theta a θ φ)
  have hpair : HasDerivAt (fun θ' : ℝ ↦ (θ', φ)) (1, 0) θ := by
    simpa using ((hasDerivAt_id θ).hasFDerivAt.prodMk (hasDerivAt_const θ φ).hasFDerivAt).hasDerivAt
  have h2 : HasDerivAt (fun θ' ↦ sphereChartVec3 a (θ', φ))
      (fderiv ℝ (sphereChartVec3 a) (θ, φ) (1, 0)) θ := by
    simpa [Function.comp_def] using
      ((contDiff_sphereChartVec3 a).differentiable two_ne_zero (θ, φ)).hasFDerivAt.comp_hasDerivAt
        θ hpair
  exact h2.unique h1

private lemma fderiv_sphereChartVec3_zero_one (a θ φ : ℝ) :
    fderiv ℝ (sphereChartVec3 a) (θ, φ) (0, 1) =
      WithLp.toLp 2 (coordBasisPhi a θ φ) := by
  have h1 : HasDerivAt (fun φ' ↦ sphereChartVec3 a (θ, φ'))
      (WithLp.toLp 2 (coordBasisPhi a θ φ)) φ :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.hasFDerivAt.comp_hasDerivAt φ
      (hasDerivAt_spherePoint_phi a θ φ)
  have hpair : HasDerivAt (fun φ' : ℝ ↦ (θ, φ')) (0, 1) φ := by
    simpa using ((hasDerivAt_const φ θ).hasFDerivAt.prodMk (hasDerivAt_id φ).hasFDerivAt).hasDerivAt
  have h2 : HasDerivAt (fun φ' ↦ sphereChartVec3 a (θ, φ'))
      (fderiv ℝ (sphereChartVec3 a) (θ, φ) (0, 1)) φ := by
    simpa [Function.comp_def] using
      ((contDiff_sphereChartVec3 a).differentiable two_ne_zero (θ, φ)).hasFDerivAt.comp_hasDerivAt
        φ hpair
  exact h2.unique h1

private lemma cross_sphereChartVec3_basis (a θ φ : ℝ) :
    euclideanCrossProduct (WithLp.toLp 2 (coordBasisTheta a θ φ))
      (WithLp.toLp 2 (coordBasisPhi a θ φ)) =
      -(a ^ 2 * Real.cos θ) • WithLp.toLp 2 (unitNormal θ φ) := by
  have hsc : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, euclideanCrossProduct_apply_zero,
      euclideanCrossProduct_apply_one, euclideanCrossProduct_apply_two, coordBasisTheta_def,
      coordBasisPhi_def, unitNormal_def, Matrix.cons_val, PiLp.smul_apply, smul_eq_mul]
  · ring
  · ring
  · calc
      -(a * Real.sin θ * Real.cos φ) * (a * Real.cos θ * Real.cos φ) -
          -(a * Real.sin θ * Real.sin φ) * -(a * Real.cos θ * Real.sin φ)
        = -(a ^ 2 * Real.sin θ * Real.cos θ) * (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by ring
      _ = -(a ^ 2 * Real.cos θ) * Real.sin θ := by rw [hsc]; ring

/-! ### Pullback 1-form and exterior derivative identity -/

section ParametricPullback

/-- Pullback $1$-form $\sigma^*(A^\flat)$ on $\mathbb{R}^2$ associated with a vector field
$A : \mathbb{R}^3 \to \mathbb{R}^3$ and a surface map $\sigma : \mathbb{R}^2 \to \mathbb{R}^3$,
acting on $v \in \mathbb{R}^2$ by $\langle A(\sigma(z)), D\sigma(z) v \rangle$. -/
def surfacePullbackOneForm (A : Vec3 → Vec3) (σ : ℝ × ℝ → Vec3) (z : ℝ × ℝ) :
    (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
  pullbackInnerForm A σ z

theorem surfacePullbackOneForm_def (A : Vec3 → Vec3) (σ : ℝ × ℝ → Vec3) (z : ℝ × ℝ) :
    surfacePullbackOneForm A σ z =
      ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ) ℝ (0 : Fin 1)
        ((innerSL ℝ (A (σ z))).comp (fderiv ℝ σ z)) := by rfl

@[simp, grind =] theorem surfacePullbackOneForm_apply (A : Vec3 → Vec3) (σ : ℝ × ℝ → Vec3)
    (z : ℝ × ℝ) (m : Fin 1 → ℝ × ℝ) :
    surfacePullbackOneForm A σ z m = ⟪A (σ z), fderiv ℝ σ z (m 0)⟫_ℝ := by rfl

theorem surfacePullbackOneForm_single (A : Vec3 → Vec3) (σ : ℝ × ℝ → Vec3)
    (z : ℝ × ℝ) (v : ℝ × ℝ) :
    surfacePullbackOneForm A σ z (fun _ ↦ v) = ⟪A (σ z), fderiv ℝ σ z v⟫_ℝ := by rfl

/-- **Exterior derivative of the surface pullback $1$-form.** If $A$ is $C^1$ at $\sigma(z)$ and
$\sigma$ is $C^2$ at $z$, then
$\mathrm{d}(\sigma^*(A^\flat))(z)((1, 0), (0, 1)) =
  \langle (\nabla \times A)(\sigma(z)),
    \partial_1 \sigma(z) \times \partial_2 \sigma(z) \rangle$. -/
theorem extDeriv_surfacePullbackOneForm {A : Vec3 → Vec3} {σ : ℝ × ℝ → Vec3} {z : ℝ × ℝ}
    (hA : ContDiffAt ℝ 1 A (σ z)) (hσ : ContDiffAt ℝ 2 σ z) :
    extDeriv (surfacePullbackOneForm A σ) z ![(1, 0), (0, 1)] =
      ⟪curl3D A (σ z),
        euclideanCrossProduct (fderiv ℝ σ z (1, 0)) (fderiv ℝ σ z (0, 1))⟫_ℝ :=
  extDeriv_pullbackInnerForm_pair hA hσ (1, 0) (0, 1)

end ParametricPullback

/-! ### Rectangular and homotopy Kelvin–Stokes theorems -/

section RectangularAndHomotopy

/-- **Parametric Kelvin–Stokes theorem on a coordinate rectangle.** For $A$ of class $C^1$ along
$\sigma([a_1, b_1] \times [a_2, b_2])$ and $\sigma$ of class $C^2$ on $[a_1, b_1] \times [a_2,
b_2]$,
the flux of $\nabla \times A$ across $\sigma$ equals the oriented boundary circulation of $A$. -/
theorem integral2_vecCurl_cross_eq_boundary
    {A : Vec3 → Vec3} {σ : ℝ × ℝ → Vec3} {a₁ a₂ b₁ b₂ : ℝ}
    (hreg : ∀ z ∈ Set.uIcc a₁ b₁ ×ˢ Set.uIcc a₂ b₂,
      ContDiffAt ℝ 1 A (σ z) ∧ ContDiffAt ℝ 2 σ z) :
    (∫ s in a₁..b₁, ∫ t in a₂..b₂,
      ⟪curl3D A (σ (s, t)),
        euclideanCrossProduct (fderiv ℝ σ (s, t) (1, 0)) (fderiv ℝ σ (s, t) (0, 1))⟫_ℝ) =
      ((∫ t in a₂..b₂, ⟪A (σ (b₁, t)), fderiv ℝ σ (b₁, t) (0, 1)⟫_ℝ) -
        ∫ t in a₂..b₂, ⟪A (σ (a₁, t)), fderiv ℝ σ (a₁, t) (0, 1)⟫_ℝ) -
      ((∫ s in a₁..b₁, ⟪A (σ (s, b₂)), fderiv ℝ σ (s, b₂) (1, 0)⟫_ℝ) -
        ∫ s in a₁..b₁, ⟪A (σ (s, a₂)), fderiv ℝ σ (s, a₂) (1, 0)⟫_ℝ) := by
  have hω : ∀ z ∈ Set.uIcc a₁ b₁ ×ˢ Set.uIcc a₂ b₂,
      ContDiffAt ℝ 1 (surfacePullbackOneForm A σ) z := fun z hz ↦
    contDiffAt_pullbackInnerForm (hreg z hz).1 (hreg z hz).2
  have hstokes := TauCeti.integral2_extDeriv hω
  simp only [surfacePullbackOneForm_single] at hstokes
  have hcongr : (∫ s in a₁..b₁, ∫ t in a₂..b₂,
      extDeriv (surfacePullbackOneForm A σ) (s, t) ![(1, 0), (0, 1)]) =
      ∫ s in a₁..b₁, ∫ t in a₂..b₂,
        ⟪curl3D A (σ (s, t)),
          euclideanCrossProduct (fderiv ℝ σ (s, t) (1, 0)) (fderiv ℝ σ (s, t) (0, 1))⟫_ℝ := by
    refine intervalIntegral.integral_congr fun s hs ↦
      intervalIntegral.integral_congr fun t ht ↦ ?_
    exact extDeriv_surfacePullbackOneForm (hreg (s, t) ⟨hs, ht⟩).1 (hreg (s, t) ⟨hs, ht⟩).2
  rw [← hcongr, hstokes]

/-- **Two-path homotopy Kelvin–Stokes theorem.** When the vertical edge velocities
$\partial_2 \sigma(a_1, t)$ and $\partial_2 \sigma(b_1, t)$ vanish for $t \in [a_2, b_2]$, the
difference of circulations along the terminal and initial paths $s \mapsto \sigma(s, b_2)$ and
$s \mapsto \sigma(s, a_2)$ equals the curl flux across the homotopy surface. -/
theorem integral_sub_integral_eq_flux_of_homotopy
    {A : Vec3 → Vec3} {σ : ℝ × ℝ → Vec3} {a₁ a₂ b₁ b₂ : ℝ}
    (hreg : ∀ z ∈ Set.uIcc a₁ b₁ ×ˢ Set.uIcc a₂ b₂,
      ContDiffAt ℝ 1 A (σ z) ∧ ContDiffAt ℝ 2 σ z)
    (hside : ∀ t ∈ Set.uIcc a₂ b₂,
      fderiv ℝ σ (a₁, t) (0, 1) = 0 ∧ fderiv ℝ σ (b₁, t) (0, 1) = 0) :
    (∫ s in a₁..b₁, ⟪A (σ (s, b₂)), fderiv ℝ (fun u ↦ σ (u, b₂)) s 1⟫_ℝ) -
      (∫ s in a₁..b₁, ⟪A (σ (s, a₂)), fderiv ℝ (fun u ↦ σ (u, a₂)) s 1⟫_ℝ) =
      ∫ s in a₁..b₁, ∫ t in a₂..b₂,
        ⟪curl3D A (σ (s, t)),
          euclideanCrossProduct (fderiv ℝ σ (s, t) (0, 1)) (fderiv ℝ σ (s, t) (1, 0))⟫_ℝ := by
  have hrect := integral2_vecCurl_cross_eq_boundary hreg
  have hb₁_zero : (∫ t in a₂..b₂, ⟪A (σ (b₁, t)), fderiv ℝ σ (b₁, t) (0, 1)⟫_ℝ) = 0 := by
    have h0 : ∀ t ∈ Set.uIcc a₂ b₂, ⟪A (σ (b₁, t)), fderiv ℝ σ (b₁, t) (0, 1)⟫_ℝ = 0 :=
      fun t ht ↦ by rw [(hside t ht).2, inner_zero_right]
    rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
  have ha₁_zero : (∫ t in a₂..b₂, ⟪A (σ (a₁, t)), fderiv ℝ σ (a₁, t) (0, 1)⟫_ℝ) = 0 := by
    have h0 : ∀ t ∈ Set.uIcc a₂ b₂, ⟪A (σ (a₁, t)), fderiv ℝ σ (a₁, t) (0, 1)⟫_ℝ = 0 :=
      fun t ht ↦ by rw [(hside t ht).1, inner_zero_right]
    rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
  have hslice : ∀ (y : ℝ) (hy : y ∈ Set.uIcc a₂ b₂),
      (∫ s in a₁..b₁, ⟪A (σ (s, y)), fderiv ℝ (fun u ↦ σ (u, y)) s 1⟫_ℝ) =
        ∫ s in a₁..b₁, ⟪A (σ (s, y)), fderiv ℝ σ (s, y) (1, 0)⟫_ℝ := by
    intro y hy
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hdiff : DifferentiableAt ℝ σ (s, y) :=
      (hreg (s, y) ⟨hs, hy⟩).2.differentiableAt two_ne_zero
    have hpair : HasDerivAt (fun u : ℝ ↦ (u, y)) (1, 0) s := by
      simpa using ((hasDerivAt_id s).hasFDerivAt.prodMk
        (hasDerivAt_const s y).hasFDerivAt).hasDerivAt
    have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt s hpair
    have hfn : (fun u : ℝ ↦ σ (u, y)) = σ ∘ fun u : ℝ ↦ (u, y) := rfl
    rw [hfn, fderiv_apply_one_eq_deriv, hcomp.deriv]
  have hswap : -(∫ s in a₁..b₁, ∫ t in a₂..b₂,
      ⟪curl3D A (σ (s, t)),
        euclideanCrossProduct (fderiv ℝ σ (s, t) (1, 0)) (fderiv ℝ σ (s, t) (0, 1))⟫_ℝ) =
      ∫ s in a₁..b₁, ∫ t in a₂..b₂,
        ⟪curl3D A (σ (s, t)),
          euclideanCrossProduct (fderiv ℝ σ (s, t) (0, 1)) (fderiv ℝ σ (s, t) (1, 0))⟫_ℝ := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [← inner_neg_right, euclideanCrossProduct_anticomm, neg_neg]
  rw [hslice b₂ Set.right_mem_uIcc, hslice a₂ Set.left_mem_uIcc, ← hswap]
  rw [hb₁_zero, ha₁_zero, sub_zero, zero_sub] at hrect
  linarith

end RectangularAndHomotopy

/-! ### Spherical-cap and planar-immersed annular Stokes theorems -/

section CapAndAnnulus

/-- **Shifted spherical-zone Kelvin–Stokes theorem.** For the sphere parameterization centered at
$c \in \mathbb{R}^3$ on the latitude band $\theta \in [\theta_1, \theta_2]$,
$\varphi \in [0, 2\pi]$ ($\theta_1 \le \theta_2$), for any real parameter $a \in \mathbb{R}$
(with $a > 0$ giving the sphere of radius $a$ and outward unit normal), the difference between
the counterclockwise circulations along the lower and upper boundary circles equals the outward
normal flux of $\nabla \times A$ across the zone. -/
theorem shiftedSphericalZone_stokes
    {A : Vec3 → Vec3} {U : Set Vec3} {c : Vec3} {a θ₁ θ₂ : ℝ}
    (hθ : θ₁ ≤ θ₂)
    (hU : IsOpen U) (hA : ContDiffOn ℝ 1 A U)
    (hzone : ∀ θ ∈ Set.Icc θ₁ θ₂, ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      c + WithLp.toLp 2 (Geometry.Sphere.spherePoint a θ φ) ∈ U) :
    TauCeti.pathIntegral (I := 𝓘(ℝ, Vec3))
        (fun x ↦ ContinuousAlternatingMap.ofSubsingleton ℝ Vec3 ℝ (0 : Fin 1) (innerSL ℝ (A x)))
        (fun φ ↦ c + WithLp.toLp 2 (Geometry.Sphere.spherePoint a θ₁ φ))
        0 (2 * Real.pi) -
      TauCeti.pathIntegral (I := 𝓘(ℝ, Vec3))
        (fun x ↦ ContinuousAlternatingMap.ofSubsingleton ℝ Vec3 ℝ (0 : Fin 1) (innerSL ℝ (A x)))
        (fun φ ↦ c + WithLp.toLp 2 (Geometry.Sphere.spherePoint a θ₂ φ))
        0 (2 * Real.pi) =
      ∫ θ in θ₁..θ₂, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ⟪curl3D A (c + WithLp.toLp 2 (Geometry.Sphere.spherePoint a θ φ)),
          WithLp.toLp 2 (Geometry.Sphere.unitNormal θ φ)⟫_ℝ * (a ^ 2 * Real.cos θ) := by
  let σ : ℝ × ℝ → Vec3 := fun p ↦ c + sphereChartVec3 a p
  have hσ_cd : ContDiff ℝ 2 σ := contDiff_const.add (contDiff_sphereChartVec3 a)
  have hσ_fd : ∀ p, fderiv ℝ σ p = fderiv ℝ (sphereChartVec3 a) p := fun p ↦ by
    have h1 : HasFDerivAt (fun q ↦ c + sphereChartVec3 a q)
        (0 + fderiv ℝ (sphereChartVec3 a) p) p :=
      (hasFDerivAt_const c p).add
        ((contDiff_sphereChartVec3 a).differentiable two_ne_zero p).hasFDerivAt
    rw [zero_add] at h1
    exact h1.fderiv
  have htwo_pi_nonneg : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hreg : ∀ p ∈ Set.uIcc θ₁ θ₂ ×ˢ Set.uIcc (0 : ℝ) (2 * Real.pi),
      ContDiffAt ℝ 1 A (σ p) ∧ ContDiffAt ℝ 2 σ p := by
    rintro ⟨θ, φ⟩ ⟨hθp, hφp⟩
    rw [Set.uIcc_of_le hθ] at hθp
    rw [Set.uIcc_of_le htwo_pi_nonneg] at hφp
    exact ⟨hA.contDiffAt (hU.mem_nhds (hzone θ hθp φ hφp)), hσ_cd.contDiffAt⟩
  have hrect := integral2_vecCurl_cross_eq_boundary hreg
  have hseam : (∫ θ in θ₁..θ₂, ⟪A (σ (θ, 2 * Real.pi)), fderiv ℝ σ (θ, 2 * Real.pi) (1, 0)⟫_ℝ) =
      ∫ θ in θ₁..θ₂, ⟪A (σ (θ, 0)), fderiv ℝ σ (θ, 0) (1, 0)⟫_ℝ := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hp : sphereChartVec3 a (θ, 2 * Real.pi) = sphereChartVec3 a (θ, 0) := by
      ext i; fin_cases i <;> simp [sphereChartVec3, spherePoint_def, unitNormal_def]
    have hd : fderiv ℝ (sphereChartVec3 a) (θ, 2 * Real.pi) (1, 0) =
        fderiv ℝ (sphereChartVec3 a) (θ, 0) (1, 0) := by
      rw [fderiv_sphereChartVec3_one_zero, fderiv_sphereChartVec3_one_zero]
      ext i; fin_cases i <;> simp [unitTangentTheta_def]
    simp only [σ, hσ_fd, hp, hd]
  have hcircle : ∀ θ₀ : ℝ, (∫ φ in (0 : ℝ)..(2 * Real.pi),
      ⟪A (σ (θ₀, φ)), fderiv ℝ σ (θ₀, φ) (0, 1)⟫_ℝ) =
      TauCeti.pathIntegral (I := 𝓘(ℝ, Vec3))
        (fun x ↦ ContinuousAlternatingMap.ofSubsingleton ℝ Vec3 ℝ (0 : Fin 1) (innerSL ℝ (A x)))
        (fun φ ↦ c + WithLp.toLp 2 (Geometry.Sphere.spherePoint a θ₀ φ))
        0 (2 * Real.pi) := by
    intro θ₀
    erw [TauCeti.pathIntegral_def]
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    have hpair : HasDerivAt (fun φ' : ℝ ↦ (θ₀, φ')) (0, 1) φ := by
      simpa using ((hasDerivAt_const φ θ₀).hasFDerivAt.prodMk
        (hasDerivAt_id φ).hasFDerivAt).hasDerivAt
    have h1 : HasDerivAt (fun φ' ↦ σ (θ₀, φ')) (fderiv ℝ σ (θ₀, φ) (0, 1)) φ :=
      (hσ_cd.differentiable two_ne_zero (θ₀, φ)).hasFDerivAt.comp_hasDerivAt φ hpair
    have hvel : (fun _ : Fin 1 ↦ Manifold.curveVelocity 𝓘(ℝ, Vec3)
        (fun φ' ↦ c + WithLp.toLp 2 (Geometry.Sphere.spherePoint a θ₀ φ')) φ) =
        ![(fderiv ℝ σ (θ₀, φ) (0, 1) : TangentSpace 𝓘(ℝ, Vec3) (σ (θ₀, φ)))] := by
      ext i; fin_cases i
      rw [TauCeti.Manifold.curveVelocity_eq_deriv]
      exact h1.deriv
    change ⟪A (σ (θ₀, φ)), fderiv ℝ σ (θ₀, φ) (0, 1)⟫_ℝ =
      ContinuousAlternatingMap.ofSubsingleton ℝ Vec3 ℝ (0 : Fin 1) (innerSL ℝ (A (σ (θ₀, φ))))
        (fun _ ↦ Manifold.curveVelocity 𝓘(ℝ, Vec3)
          (fun φ' ↦ c + WithLp.toLp 2 (Geometry.Sphere.spherePoint a θ₀ φ')) φ)
    rw [hvel, ContinuousAlternatingMap.ofSubsingleton_apply_apply, Matrix.cons_val_zero,
      innerSL_apply_apply]
  have hlhs : (∫ θ in θ₁..θ₂, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ⟪curl3D A (σ (θ, φ)),
        euclideanCrossProduct (fderiv ℝ σ (θ, φ) (1, 0)) (fderiv ℝ σ (θ, φ) (0, 1))⟫_ℝ) =
      -(∫ θ in θ₁..θ₂, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ⟪curl3D A (c + WithLp.toLp 2 (Geometry.Sphere.spherePoint a θ φ)),
          WithLp.toLp 2 (Geometry.Sphere.unitNormal θ φ)⟫_ℝ * (a ^ 2 * Real.cos θ)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    simp only [σ, hσ_fd]
    rw [fderiv_sphereChartVec3_one_zero, fderiv_sphereChartVec3_zero_one,
      cross_sphereChartVec3_basis, neg_smul, inner_neg_right, real_inner_smul_right, mul_comm]
    rfl
  rw [hlhs, hseam, hcircle θ₂, hcircle θ₁, sub_self, sub_zero] at hrect
  linarith

/-- **Spherical-zone Kelvin–Stokes theorem.** On the latitude band
$\theta \in [\theta_1, \theta_2]$, $\varphi \in [0, 2\pi]$ ($\theta_1 \le \theta_2$),
for any real parameter $a \in \mathbb{R}$ (with $a > 0$ giving the sphere of radius $a$ and
outward unit normal), the difference between the counterclockwise circulations along
$\theta = \theta_1$ and $\theta = \theta_2$ equals the outward normal flux of $\nabla \times A$
across the spherical zone. -/
theorem sphericalZone_stokes
    {A : Vec3 → Vec3} {U : Set Vec3} {a θ₁ θ₂ : ℝ}
    (hθ : θ₁ ≤ θ₂)
    (hU : IsOpen U) (hA : ContDiffOn ℝ 1 A U)
    (hzone : ∀ θ ∈ Set.Icc θ₁ θ₂, ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      WithLp.toLp 2 (Geometry.Sphere.spherePoint a θ φ) ∈ U) :
    TauCeti.pathIntegral (I := 𝓘(ℝ, Vec3))
        (fun x ↦ ContinuousAlternatingMap.ofSubsingleton ℝ Vec3 ℝ (0 : Fin 1) (innerSL ℝ (A x)))
        (fun φ ↦ WithLp.toLp 2 (Geometry.Sphere.spherePoint a θ₁ φ))
        0 (2 * Real.pi) -
      TauCeti.pathIntegral (I := 𝓘(ℝ, Vec3))
        (fun x ↦ ContinuousAlternatingMap.ofSubsingleton ℝ Vec3 ℝ (0 : Fin 1) (innerSL ℝ (A x)))
        (fun φ ↦ WithLp.toLp 2 (Geometry.Sphere.spherePoint a θ₂ φ))
        0 (2 * Real.pi) =
      ∫ θ in θ₁..θ₂, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ⟪curl3D A (WithLp.toLp 2 (Geometry.Sphere.spherePoint a θ φ)),
          WithLp.toLp 2 (Geometry.Sphere.unitNormal θ φ)⟫_ℝ * (a ^ 2 * Real.cos θ) := by
  simpa using shiftedSphericalZone_stokes (c := 0) hθ hU hA (by simpa using hzone)

/-- **Upper spherical-cap Kelvin–Stokes theorem.** On the upper spherical cap
$\theta \in [\arcsin z, \pi/2]$, $\varphi \in [0, 2\pi]$ ($z \in (-1, 1)$),
for any real parameter $a \in \mathbb{R}$ (with $a > 0$ giving the sphere of radius $a$ and
outward unit normal), the counterclockwise circulation of a $C^1$ vector field $A$ along the
latitude circle $\theta = \arcsin z$ equals the outward normal flux of $\nabla \times A$ across
the spherical cap. -/
theorem sphericalCapUpper_stokes
    {A : Vec3 → Vec3} {U : Set Vec3} {a z : ℝ}
    (hz : z ∈ Set.Ioo (-1 : ℝ) 1)
    (hU : IsOpen U) (hA : ContDiffOn ℝ 1 A U)
    (hcap : ∀ θ ∈ Set.Icc (Real.arcsin z) (Real.pi / 2),
      ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        WithLp.toLp 2 (Geometry.Sphere.spherePoint a θ φ) ∈ U) :
    TauCeti.pathIntegral (I := 𝓘(ℝ, Vec3))
      (fun x ↦ ContinuousAlternatingMap.ofSubsingleton ℝ Vec3 ℝ (0 : Fin 1) (innerSL ℝ (A x)))
      (fun φ ↦ WithLp.toLp 2 (Geometry.Sphere.spherePoint a (Real.arcsin z) φ))
      0 (2 * Real.pi) =
      ∫ θ in (Real.arcsin z)..(Real.pi / 2), ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ⟪curl3D A (WithLp.toLp 2 (Geometry.Sphere.spherePoint a θ φ)),
          WithLp.toLp 2 (Geometry.Sphere.unitNormal θ φ)⟫_ℝ * (a ^ 2 * Real.cos θ) := by
  have hzone := sphericalZone_stokes (Real.arcsin_lt_pi_div_two.mpr hz.2).le hU hA hcap
  have hconst : (fun φ ↦ WithLp.toLp 2 (Geometry.Sphere.spherePoint a (Real.pi / 2) φ)) =
      fun _ ↦ WithLp.toLp 2 ![0, 0, a] := by
    ext φ i; fin_cases i <;> simp [spherePoint_def, unitNormal_def, Real.cos_pi_div_two]
  have hzero : TauCeti.pathIntegral (I := 𝓘(ℝ, Vec3))
      (fun x ↦ ContinuousAlternatingMap.ofSubsingleton ℝ Vec3 ℝ (0 : Fin 1) (innerSL ℝ (A x)))
      (fun φ ↦ WithLp.toLp 2 (Geometry.Sphere.spherePoint a (Real.pi / 2) φ))
      0 (2 * Real.pi) = 0 := by
    rw [hconst]
    exact TauCeti.pathIntegral_const_curve _ _ 0 (2 * Real.pi)
  linarith

/-- **Lower spherical-cap Kelvin–Stokes theorem.** On the lower spherical cap
$\theta \in [-\pi/2, \arcsin z]$, $\varphi \in [0, 2\pi]$ ($z \in (-1, 1)$),
for any real parameter $a \in \mathbb{R}$ (with $a > 0$ giving the sphere of radius $a$ and
outward unit normal), the counterclockwise circulation of a $C^1$ vector field $A$ along the
latitude circle $\theta = \arcsin z$ equals minus the outward normal flux of $\nabla \times A$
across the lower spherical cap. -/
theorem sphericalCapLower_stokes
    {A : Vec3 → Vec3} {U : Set Vec3} {a z : ℝ}
    (hz : z ∈ Set.Ioo (-1 : ℝ) 1)
    (hU : IsOpen U) (hA : ContDiffOn ℝ 1 A U)
    (hcap : ∀ θ ∈ Set.Icc (-Real.pi / 2) (Real.arcsin z),
      ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        WithLp.toLp 2 (Geometry.Sphere.spherePoint a θ φ) ∈ U) :
    TauCeti.pathIntegral (I := 𝓘(ℝ, Vec3))
      (fun x ↦ ContinuousAlternatingMap.ofSubsingleton ℝ Vec3 ℝ (0 : Fin 1) (innerSL ℝ (A x)))
      (fun φ ↦ WithLp.toLp 2 (Geometry.Sphere.spherePoint a (Real.arcsin z) φ))
      0 (2 * Real.pi) =
      -(∫ θ in (-Real.pi / 2)..(Real.arcsin z), ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ⟪curl3D A (WithLp.toLp 2 (Geometry.Sphere.spherePoint a θ φ)),
          WithLp.toLp 2 (Geometry.Sphere.unitNormal θ φ)⟫_ℝ * (a ^ 2 * Real.cos θ)) := by
  have hzone := sphericalZone_stokes (Real.neg_pi_div_two_lt_arcsin.mpr hz.1).le hU hA
    (by simpa only [neg_div] using hcap)
  have hconst : (fun φ ↦ WithLp.toLp 2 (Geometry.Sphere.spherePoint a (-Real.pi / 2) φ)) =
      fun _ ↦ WithLp.toLp 2 ![0, 0, -a] := by
    ext φ i
    fin_cases i <;>
      simp [spherePoint_def, unitNormal_def, neg_div, Real.cos_neg, Real.cos_pi_div_two]
  have hzero : TauCeti.pathIntegral (I := 𝓘(ℝ, Vec3))
      (fun x ↦ ContinuousAlternatingMap.ofSubsingleton ℝ Vec3 ℝ (0 : Fin 1) (innerSL ℝ (A x)))
      (fun φ ↦ WithLp.toLp 2 (Geometry.Sphere.spherePoint a (-Real.pi / 2) φ))
      0 (2 * Real.pi) = 0 := by
    rw [hconst]
    exact TauCeti.pathIntegral_const_curve _ _ 0 (2 * Real.pi)
  rw [show -(Real.pi / 2) = -Real.pi / 2 by ring] at hzone
  linarith

/-- Pullback $1$-form $\sigma^*(A^\flat)$ on $\mathbb{C}$ associated with a vector field
$A : \mathbb{R}^3 \to \mathbb{R}^3$ and a map $\sigma : \mathbb{C} \to \mathbb{R}^3$,
acting on $v \in \mathbb{C}$ by $\langle A(\sigma(w)), D\sigma(w) v \rangle$. -/
def complexPullbackOneForm (A : Vec3 → Vec3) (σ : ℂ → Vec3) (w : ℂ) :
    ℂ [⋀^Fin 1]→L[ℝ] ℝ :=
  pullbackInnerForm A σ w

theorem complexPullbackOneForm_def (A : Vec3 → Vec3) (σ : ℂ → Vec3) (w : ℂ) :
    complexPullbackOneForm A σ w =
      ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1)
        ((innerSL ℝ (A (σ w))).comp (fderiv ℝ σ w)) := by rfl

@[simp, grind =] theorem complexPullbackOneForm_apply (A : Vec3 → Vec3) (σ : ℂ → Vec3)
    (w : ℂ) (m : Fin 1 → ℂ) :
    complexPullbackOneForm A σ w m = ⟪A (σ w), fderiv ℝ σ w (m 0)⟫_ℝ := by rfl

theorem complexPullbackOneForm_single (A : Vec3 → Vec3) (σ : ℂ → Vec3)
    (w v : ℂ) :
    complexPullbackOneForm A σ w (fun _ ↦ v) = ⟪A (σ w), fderiv ℝ σ w v⟫_ℝ := by rfl

/-- **Exterior derivative of the complex-domain pullback $1$-form.** If $A$ is $C^1$ at
$\sigma(w)$ and $\sigma$ is $C^2$ at $w$, then
$\mathrm{d}(\sigma^*(A^\flat))(w)(1, i) =
  \langle (\nabla \times A)(\sigma(w)),
    \partial_x \sigma(w) \times \partial_y \sigma(w) \rangle$. -/
theorem extDeriv_complexPullbackOneForm {A : Vec3 → Vec3} {σ : ℂ → Vec3} {w : ℂ}
    (hA : ContDiffAt ℝ 1 A (σ w)) (hσ : ContDiffAt ℝ 2 σ w) :
    extDeriv (complexPullbackOneForm A σ) w ![1, I] =
      ⟪curl3D A (σ w),
        euclideanCrossProduct (fderiv ℝ σ w 1) (fderiv ℝ σ w I)⟫_ℝ :=
  extDeriv_pullbackInnerForm_pair hA hσ 1 I

/-- **Planar-immersed annular Kelvin–Stokes theorem.** For $0 \le r_1 \le r_0$ and a $C^2$
immersion $\sigma : \mathbb{C} \to \mathbb{R}^3$ on the closed annulus
$\{w \in \mathbb{C} : r_1 \le \|w\| \le r_0\}$, the flux of $\nabla \times A$ across $\sigma$
equals the counterclockwise circulation along the outer circle $\|w\| = r_0$ minus the
counterclockwise circulation along the inner circle $\|w\| = r_1$. -/
theorem annulus_vecCurl_eq_boundary
    {A : Vec3 → Vec3} {σ : ℂ → Vec3} {r₁ r₀ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₁₀ : r₁ ≤ r₀)
    (hreg : ∀ w ∈ {w : ℂ | r₁ ≤ ‖w‖ ∧ ‖w‖ ≤ r₀},
      ContDiffAt ℝ 1 A (σ w) ∧ ContDiffAt ℝ 2 σ w) :
    (∫ w in {w : ℂ | r₁ ≤ ‖w‖ ∧ ‖w‖ ≤ r₀},
      ⟪curl3D A (σ w),
        euclideanCrossProduct (fderiv ℝ σ w 1) (fderiv ℝ σ w I)⟫_ℝ) =
      (∫ θ in (-Real.pi)..Real.pi,
        ⟪A (σ (circleMap 0 r₀ θ)),
          fderiv ℝ σ (circleMap 0 r₀ θ) (circleMap 0 r₀ θ * I)⟫_ℝ) -
        ∫ θ in (-Real.pi)..Real.pi,
          ⟪A (σ (circleMap 0 r₁ θ)),
            fderiv ℝ σ (circleMap 0 r₁ θ) (circleMap 0 r₁ θ * I)⟫_ℝ := by
  have hω : ∀ w ∈ {w : ℂ | r₁ ≤ ‖w - 0‖ ∧ ‖w - 0‖ ≤ r₀},
      ContDiffAt ℝ 1 (complexPullbackOneForm A σ) w := by
    intro w hw
    simp only [sub_zero] at hw
    exact contDiffAt_pullbackInnerForm (hreg w hw).1 (hreg w hw).2
  have hstokes := TauCeti.integral_extDeriv_annulus (0 : ℂ) hr₁ hr₁₀ hω
  simp only [sub_zero, complexPullbackOneForm_single] at hstokes
  have hcongr : (∫ w in {w : ℂ | r₁ ≤ ‖w‖ ∧ ‖w‖ ≤ r₀},
      extDeriv (complexPullbackOneForm A σ) w ![1, I]) =
      ∫ w in {w : ℂ | r₁ ≤ ‖w‖ ∧ ‖w‖ ≤ r₀},
        ⟪curl3D A (σ w),
          euclideanCrossProduct (fderiv ℝ σ w 1) (fderiv ℝ σ w I)⟫_ℝ :=
    setIntegral_congr_fun
      ((isClosed_le continuous_const continuous_norm).measurableSet.inter
        (isClosed_le continuous_norm continuous_const).measurableSet)
      fun w hw ↦ extDeriv_complexPullbackOneForm (hreg w hw).1 (hreg w hw).2
  rw [← hcongr, hstokes]

end CapAndAnnulus

end Electromagnetism
