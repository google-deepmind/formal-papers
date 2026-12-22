module

public import PaperLib.Analysis.PDE.Green.FluxDivergence
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import TauCeti.Analysis.Contour.Cycle.Circle
public import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Basic

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Contour.Winding.Number.Reverse
import TauCeti.Analysis.Green.AbsolutelyContinuous
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Flux
import TauCeti.Topology.ConnectedComponents

/-!
# Planar Green's First, Second, and Third Identities and Harmonic Potential Rigidity

This module develops potential-gradient Green identities on `ℂ`:

1. **Planar gradient, Laplacian--divergence decomposition, and normal-derivative flux**:
   `PaperLib.Green.planarGrad` (`∇u = ∂ₓu + i ∂ᵧu`), its dual identification with `fderiv ℝ u`
   and Mathlib's `gradient`, `PaperLib.Green.planarLaplacian` equal to `Δ u`, and the weighted
   outward normal-derivative flux `PaperLib.Green.normalDerivFlux` (`v · ⟨∇u, -i γ'⟩`).
2. **Planar Green's first and second identities**: winding-weighted, global, Jordan, and
   `TauCeti.Contour.Cycle` forms (`green_first_identity_*`, `green_second_identity_*`).
3. **Harmonic normal-flux conservation, Dirichlet energy, and constant-boundary rigidity**:
   null-homologous normal-flux vanishing for harmonic functions on `U` over arbitrary real
   intervals `a..b` and cycles, the Jordan Dirichlet energy identity, and constant-boundary
   uniqueness on `filledHull (γ '' uIcc a b)`.
4. **Planar Green's third identity and logarithmic single-pole flux witness**: winding-weighted,
   Jordan, and `TauCeti.Contour.Cycle` Green's third identities against
   `TauCeti.planarNewtonianKernel`, harmonic boundary-layer representation and exterior vanishing,
   the punctured-plane logarithmic circle-flux witness (`-1 ≠ 0`), and `annulusCycle` annular
   harmonic representation (built directly on `TauCeti.Contour.circleCycle`).

## Main declarations

- `PaperLib.Green.planarGrad`, `PaperLib.Green.planarGrad_def`, `PaperLib.Green.planarGrad_re`,
  `PaperLib.Green.planarGrad_im`, `PaperLib.Green.real_inner_planarGrad_eq_fderiv`,
  `PaperLib.Green.normSq_planarGrad`, `PaperLib.Green.planarGrad_eq_gradient`
- `PaperLib.Green.planarLaplacian`, `PaperLib.Green.planarLaplacian_def`,
  `PaperLib.Green.planarLaplacian_apply`, `PaperLib.Green.planarLaplacian_eq_laplacian`
- `PaperLib.Green.normalDerivFlux`, `PaperLib.Green.normalDerivFlux_def`,
  `PaperLib.Green.normalDerivFlux_apply`, `PaperLib.Green.normalDerivFlux_eq_fluxFun`
- `PaperLib.Green.green_first_identity_winding`, `PaperLib.Green.green_first_identity_global`,
  `PaperLib.Green.green_first_identity_jordan`, `PaperLib.Contour.Cycle.green_first_identity`
- `PaperLib.Green.green_second_identity_winding`, `PaperLib.Green.green_second_identity_global`,
  `PaperLib.Green.green_second_identity_jordan`, `PaperLib.Contour.Cycle.green_second_identity`
- `PaperLib.Green.integral_normalDerivFlux_eq_zero_of_harmonicOn`,
  `PaperLib.Contour.Cycle.integral_normalDerivFlux_eq_zero_of_harmonicOn`,
  `PaperLib.Green.dirichletEnergy_eq_integral_normalDerivFlux_jordan`,
  `PaperLib.Green.eq_const_of_harmonicOn_eq_const_jordan`
- `PaperLib.Green.green_third_identity_winding`, `PaperLib.Green.green_third_identity_jordan`,
  `PaperLib.Contour.Cycle.green_third_identity`,
  `PaperLib.Contour.Cycle.green_third_identity_harmonic`,
  `PaperLib.Contour.Cycle.green_third_identity_harmonic_of_windingNumber_eq_zero`,
  `PaperLib.Green.integral_normalDerivFlux_planarNewtonianKernel_circleMap`,
  `PaperLib.Green.annulusCycle`,
  `PaperLib.Green.windingNumber_annulusCycle_eq_one`,
  `PaperLib.Green.windingNumber_annulusCycle_eq_zero`,
  `PaperLib.Green.annulusCycle_green_third_identity_harmonic`
-/

public section

noncomputable section

open Bornology Complex InnerProductSpace Laplacian MeasureTheory Metric Set Filter Function
open TauCeti TauCeti.Green
open scoped Topology InnerProductSpace

namespace PaperLib

/-! ### Part 1: Planar gradient, Laplacian--divergence decomposition, and normal-derivative flux -/

section PlanarGradAndFlux

namespace Green

/-- The planar gradient `∂ₓu(z) + i ∂ᵧu(z)` of `u : ℂ → ℝ` at `z ∈ ℂ`. -/
def planarGrad (u : ℂ → ℝ) (z : ℂ) : ℂ :=
  ⟨fderiv ℝ u z 1, fderiv ℝ u z Complex.I⟩

/-- Defining formula for `planarGrad`. -/
theorem planarGrad_def (u : ℂ → ℝ) (z : ℂ) :
    planarGrad u z = ⟨fderiv ℝ u z 1, fderiv ℝ u z Complex.I⟩ := by rfl

/-- Real part of `planarGrad u z`. -/
@[simp, grind =]
theorem planarGrad_re (u : ℂ → ℝ) (z : ℂ) : (planarGrad u z).re = fderiv ℝ u z 1 := by rfl

/-- Imaginary part of `planarGrad u z`. -/
@[simp, grind =]
theorem planarGrad_im (u : ℂ → ℝ) (z : ℂ) :
    (planarGrad u z).im = fderiv ℝ u z Complex.I := by rfl

/-- Under the real inner product on `ℂ`, `planarGrad u z` is dual to `fderiv ℝ u z`. -/
theorem real_inner_planarGrad_eq_fderiv (u : ℂ → ℝ) (z h : ℂ) :
    ⟪planarGrad u z, h⟫_ℝ = fderiv ℝ u z h := by
  have hh : h = h.re • (1 : ℂ) + h.im • Complex.I := by
    apply Complex.ext <;> simp
  conv_rhs => rw [hh]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    planarGrad_re, planarGrad_im]
  ring

/-- `planarGrad u z` agrees with Mathlib's inner-product-space `gradient u z`. -/
theorem planarGrad_eq_gradient (u : ℂ → ℝ) (z : ℂ) : planarGrad u z = gradient u z := by
  refine ext_inner_right ℝ fun h ↦ ?_
  rw [real_inner_planarGrad_eq_fderiv, inner_gradient_left]

/-- Squared complex modulus of `planarGrad u z`. -/
theorem normSq_planarGrad (u : ℂ → ℝ) (z : ℂ) :
    Complex.normSq (planarGrad u z) = fderiv ℝ u z 1 ^ 2 + fderiv ℝ u z Complex.I ^ 2 := by
  rw [Complex.normSq_apply, planarGrad_re, planarGrad_im, sq, sq]

/-- Squared Euclidean norm of `planarGrad u z`. -/
theorem sq_norm_planarGrad (u : ℂ → ℝ) (z : ℂ) :
    ‖planarGrad u z‖ ^ 2 = fderiv ℝ u z 1 ^ 2 + fderiv ℝ u z Complex.I ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, normSq_planarGrad]

/-- The planar gradient of the zero function vanishes identically. -/
@[simp]
theorem planarGrad_zero : planarGrad 0 = 0 := by
  funext z
  apply Complex.ext <;> simp

/-- The planar gradient of a constant function vanishes everywhere. -/
@[simp]
theorem planarGrad_const (c : ℝ) (z : ℂ) : planarGrad (fun _ ↦ c) z = 0 := by
  apply Complex.ext <;> simp

/-- Unconditional negation law for the planar gradient. -/
theorem planarGrad_neg (u : ℂ → ℝ) (z : ℂ) : planarGrad (-u) z = -planarGrad u z := by
  apply Complex.ext <;> simp [fderiv_neg]

/-- Additivity of the planar gradient at a point of common `ℝ`-differentiability. -/
theorem planarGrad_add {u v : ℂ → ℝ} {z : ℂ}
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    planarGrad (u + v) z = planarGrad u z + planarGrad v z := by
  apply Complex.ext <;> simp [fderiv_add hu hv]

/-- Subtraction linearity of the planar gradient at a point of common `ℝ`-differentiability. -/
theorem planarGrad_sub {u v : ℂ → ℝ} {z : ℂ}
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    planarGrad (u - v) z = planarGrad u z - planarGrad v z := by
  apply Complex.ext <;> simp [fderiv_sub hu hv]

/-- Real scalar homogeneity of the planar gradient at a differentiable point. -/
theorem planarGrad_const_mul (c : ℝ) {u : ℂ → ℝ} {z : ℂ} (hu : DifferentiableAt ℝ u z) :
    planarGrad (fun w ↦ c * u w) z = c • planarGrad u z := by
  apply Complex.ext <;> simp [fderiv_const_mul hu c]

/-- Adding a constant preserves the planar gradient everywhere. -/
theorem planarGrad_add_const (c : ℝ) (u : ℂ → ℝ) (z : ℂ) :
    planarGrad (fun w ↦ u w + c) z = planarGrad u z := by
  apply Complex.ext <;> simp [fderiv_add_const]

/-- Subtracting a constant preserves the planar gradient everywhere. -/
theorem planarGrad_sub_const (c : ℝ) (u : ℂ → ℝ) (z : ℂ) :
    planarGrad (fun w ↦ u w - c) z = planarGrad u z := by
  apply Complex.ext <;> simp [fderiv_sub_const]

/-- Product rule for the planar gradient at a point of common `ℝ`-differentiability. -/
theorem planarGrad_mul {u v : ℂ → ℝ} {z : ℂ}
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    planarGrad (fun w ↦ u w * v w) z = u z • planarGrad v z + v z • planarGrad u z := by
  have hmul : fderiv ℝ (fun w ↦ u w * v w) z = u z • fderiv ℝ v z + v z • fderiv ℝ u z :=
    (hu.hasFDerivAt.mul hv.hasFDerivAt).fderiv
  apply Complex.ext <;> simp [hmul]

end Green

/-- Local congruence of the planar gradient under equality on a neighborhood. -/
theorem Filter.EventuallyEq.planarGrad_eq {u₁ u₂ : ℂ → ℝ} {z : ℂ} (h : u₁ =ᶠ[𝓝 z] u₂) :
    Green.planarGrad u₁ z = Green.planarGrad u₂ z := by
  apply Complex.ext <;> simp [h.fderiv_eq]

/-- Continuity of `planarGrad u` on an open `C¹` domain. -/
theorem ContDiffOn.continuousOn_planarGrad {u : ℂ → ℝ} {U : Set ℂ}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U) : ContinuousOn (Green.planarGrad u) U := by
  have hdf : ContinuousOn (fderiv ℝ u) U :=
    hu.continuousOn_fderiv_of_isOpen hU le_rfl
  have hre : ContinuousOn (fun z ↦ (Green.planarGrad u z).re) U :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).continuous.comp_continuousOn hdf
  have him : ContinuousOn (fun z ↦ (Green.planarGrad u z).im) U :=
    (ContinuousLinearMap.apply ℝ ℝ Complex.I).continuous.comp_continuousOn hdf
  have heq : Green.planarGrad u =
      fun z ↦ (Green.planarGrad u z).re + (Green.planarGrad u z).im * Complex.I := by
    funext z; apply Complex.ext <;> simp
  rw [heq]
  exact (Complex.continuous_ofReal.comp_continuousOn hre).add
    ((Complex.continuous_ofReal.comp_continuousOn him).mul continuousOn_const)

namespace Green

/-- The planar Laplacian `div(∂ₓu, ∂ᵧu)` defined as the divergence of `planarGrad u`. -/
def planarLaplacian (u : ℂ → ℝ) (z : ℂ) : ℝ :=
  planarDiv (fun w ↦ (planarGrad u w).re) (fun w ↦ (planarGrad u w).im) z

/-- Defining formula for `planarLaplacian` in terms of `planarDiv` and `planarGrad`. -/
theorem planarLaplacian_def (u : ℂ → ℝ) (z : ℂ) :
    planarLaplacian u z =
      planarDiv (fun w ↦ (planarGrad u w).re) (fun w ↦ (planarGrad u w).im) z := by rfl

/-- Coordinate evaluation formula for `planarLaplacian`. -/
@[simp, grind =]
theorem planarLaplacian_apply (u : ℂ → ℝ) (z : ℂ) :
    planarLaplacian u z =
      fderiv ℝ (fun w ↦ fderiv ℝ u w 1) z 1 +
        fderiv ℝ (fun w ↦ fderiv ℝ u w Complex.I) z Complex.I := by
  rw [planarLaplacian_def, planarDiv_apply]
  simp only [planarGrad_re, planarGrad_im]

/-- Where `fderiv ℝ u` is `ℝ`-differentiable, `planarLaplacian u z` equals Mathlib's `Δ u z`. -/
theorem planarLaplacian_eq_laplacian {u : ℂ → ℝ} {z : ℂ}
    (hu : DifferentiableAt ℝ (fderiv ℝ u) z) : planarLaplacian u z = Δ u z := by
  rw [planarLaplacian_apply,
    TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hu]

end Green

/-- At a `C²` point, `planarLaplacian u z` equals `Δ u z`. -/
theorem ContDiffAt.planarLaplacian_eq_laplacian {u : ℂ → ℝ} {z : ℂ}
    (hu : ContDiffAt ℝ 2 u z) : Green.planarLaplacian u z = Δ u z :=
  Green.planarLaplacian_eq_laplacian
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))

/-- On an open set `U`, Mathlib's `HarmonicOnNhd u U` is equivalent to `ContDiffOn ℝ 2 u U`
together with pointwise vanishing `Δ u z = 0` on `U`. -/
theorem IsOpen.harmonicOnNhd_iff_contDiffOn_laplacian_eq_zero {u : ℂ → ℝ} {U : Set ℂ}
    (hU : IsOpen U) :
    HarmonicOnNhd u U ↔ ContDiffOn ℝ 2 u U ∧ ∀ z ∈ U, Δ u z = 0 := by
  refine ⟨fun hu ↦ ⟨hu.contDiffOn, fun z hz ↦ (hu z hz).2.self_of_nhds⟩, ?_⟩
  rintro ⟨hu, hΔ⟩ z hz
  exact ⟨(hu z hz).contDiffAt (hU.mem_nhds hz),
    Filter.eventually_of_mem (hU.mem_nhds hz) hΔ⟩

/-- A `C²` function on an open set `U` whose Laplacian vanishes on `U` satisfies
`HarmonicOnNhd u U`. -/
theorem IsOpen.harmonicOnNhd_of_contDiffOn_laplacian_eq_zero {u : ℂ → ℝ} {U : Set ℂ}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hΔ : ∀ z ∈ U, Δ u z = 0) :
    HarmonicOnNhd u U :=
  (PaperLib.IsOpen.harmonicOnNhd_iff_contDiffOn_laplacian_eq_zero hU).mpr ⟨hu, hΔ⟩

namespace Green

/-- Weighted outward normal-derivative flux integrand `v(γ t) ⟨∇u(γ t), -i γ'(t)⟩_ℝ`. -/
def normalDerivFlux (v u : ℂ → ℝ) (γ : ℝ → ℂ) (t : ℝ) : ℝ :=
  v (γ t) * ⟪planarGrad u (γ t), -Complex.I * deriv γ t⟫_ℝ

/-- Defining formula for `normalDerivFlux`. -/
theorem normalDerivFlux_def (v u : ℂ → ℝ) (γ : ℝ → ℂ) (t : ℝ) :
    normalDerivFlux v u γ t = v (γ t) * ⟪planarGrad u (γ t), -Complex.I * deriv γ t⟫_ℝ := by rfl

/-- Evaluation formula for `normalDerivFlux`. -/
@[simp, grind =]
theorem normalDerivFlux_apply (v u : ℂ → ℝ) (γ : ℝ → ℂ) (t : ℝ) :
    normalDerivFlux v u γ t = v (γ t) * ⟪planarGrad u (γ t), -Complex.I * deriv γ t⟫_ℝ := by rfl

/-- `normalDerivFlux v u γ` equals the outward flux integrand `fluxFun (v ∂ₓu) (v ∂ᵧu) γ`. -/
theorem normalDerivFlux_eq_fluxFun (v u : ℂ → ℝ) (γ : ℝ → ℂ) :
    normalDerivFlux v u γ =
      fluxFun (fun w ↦ v w * (planarGrad u w).re)
        (fun w ↦ v w * (planarGrad u w).im) γ := by
  ext t
  rw [normalDerivFlux_apply, fluxFun_eq_inner]
  have hvec : (⟨v (γ t) * (planarGrad u (γ t)).re, v (γ t) * (planarGrad u (γ t)).im⟩ : ℂ) =
      v (γ t) • planarGrad u (γ t) := by
    apply Complex.ext <;> simp
  rw [hvec, real_inner_smul_left]

/-- Taking weight `1` identifies `normalDerivFlux 1 u γ` with `fluxFun (∂ₓu) (∂ᵧu) γ`. -/
theorem normalDerivFlux_one_eq_fluxFun (u : ℂ → ℝ) (γ : ℝ → ℂ) :
    normalDerivFlux 1 u γ =
      fluxFun (fun w ↦ (planarGrad u w).re) (fun w ↦ (planarGrad u w).im) γ := by
  simpa only [Pi.one_apply, one_mul] using normalDerivFlux_eq_fluxFun 1 u γ

/-- Expression of `normalDerivFlux v u γ t` using the Fréchet derivative `fderiv ℝ u`. -/
theorem normalDerivFlux_eq_mul_fderiv (v u : ℂ → ℝ) (γ : ℝ → ℂ) (t : ℝ) :
    normalDerivFlux v u γ t = v (γ t) * fderiv ℝ u (γ t) (-Complex.I * deriv γ t) := by
  rw [normalDerivFlux_apply, real_inner_planarGrad_eq_fderiv]

/-- The normal-derivative flux integrand with zero weight vanishes identically. -/
@[simp]
theorem normalDerivFlux_zero_left (u : ℂ → ℝ) (γ : ℝ → ℂ) :
    normalDerivFlux 0 u γ = 0 := by
  ext t; simp

/-- The normal-derivative flux integrand of the zero potential vanishes identically. -/
@[simp]
theorem normalDerivFlux_zero_right (v : ℂ → ℝ) (γ : ℝ → ℂ) :
    normalDerivFlux v 0 γ = 0 := by
  ext t; simp

/-- Pointwise additivity of `normalDerivFlux` in the weight function `v`. -/
theorem normalDerivFlux_add_left (v₁ v₂ u : ℂ → ℝ) (γ : ℝ → ℂ) (t : ℝ) :
    normalDerivFlux (v₁ + v₂) u γ t =
      normalDerivFlux v₁ u γ t + normalDerivFlux v₂ u γ t := by
  simp only [normalDerivFlux_apply, Pi.add_apply]; ring

/-- Pointwise subtraction linearity of `normalDerivFlux` in the weight function `v`. -/
theorem normalDerivFlux_sub_left (v₁ v₂ u : ℂ → ℝ) (γ : ℝ → ℂ) (t : ℝ) :
    normalDerivFlux (v₁ - v₂) u γ t =
      normalDerivFlux v₁ u γ t - normalDerivFlux v₂ u γ t := by
  simp only [normalDerivFlux_apply, Pi.sub_apply]; ring

/-- Constant scalar homogeneity of `normalDerivFlux` in the weight function `v`. -/
theorem normalDerivFlux_const_mul_left (c : ℝ) (v u : ℂ → ℝ) (γ : ℝ → ℂ) (t : ℝ) :
    normalDerivFlux (fun w ↦ c * v w) u γ t = c * normalDerivFlux v u γ t := by
  simp only [normalDerivFlux_apply]; ring

end Green

end PlanarGradAndFlux

/-! ### Part 2: Planar Green's first and second identities -/

section GreenFirstSecondIdentity

namespace Green

private lemma contDiffOn_planarGrad_re_im {U : Set ℂ} {u : ℂ → ℝ}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) :
    ContDiffOn ℝ 1 (fun w ↦ (planarGrad u w).re) U ∧
      ContDiffOn ℝ 1 (fun w ↦ (planarGrad u w).im) U := by
  have hdf : ContDiffOn ℝ 1 (fderiv ℝ u) U := hu.fderiv_of_isOpen hU (by norm_num)
  have hre : (fun w ↦ (planarGrad u w).re) =
      fun w ↦ ContinuousLinearMap.apply ℝ ℝ (1 : ℂ) (fderiv ℝ u w) := by
    ext w; simp
  have him : (fun w ↦ (planarGrad u w).im) =
      fun w ↦ ContinuousLinearMap.apply ℝ ℝ Complex.I (fderiv ℝ u w) := by
    ext w; simp
  rw [hre, him]
  exact ⟨(ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.comp_contDiffOn hdf,
    (ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.comp_contDiffOn hdf⟩

private lemma planarDiv_mul_planarGrad_eq {U : Set ℂ} {u v : ℂ → ℝ}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 1 v U) :
    EqOn (planarDiv (fun w ↦ v w * (planarGrad u w).re)
        (fun w ↦ v w * (planarGrad u w).im))
      (fun z ↦ v z * Δ u z + ⟪planarGrad v z, planarGrad u z⟫_ℝ) U := by
  intro z hz
  obtain ⟨hgre, hgim⟩ := contDiffOn_planarGrad_re_im hU hu
  have hdv : DifferentiableAt ℝ v z :=
    ((hv z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero
  have hdre : DifferentiableAt ℝ (fun w ↦ (planarGrad u w).re) z :=
    ((hgre z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero
  have hdim : DifferentiableAt ℝ (fun w ↦ (planarGrad u w).im) z :=
    ((hgim z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero
  rw [planarDiv_mul_left hdv hdre hdim, ← planarLaplacian_def,
    PaperLib.ContDiffAt.planarLaplacian_eq_laplacian ((hu z hz).contDiffAt (hU.mem_nhds hz))]
  simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    planarGrad_re, planarGrad_im]
  ring

/-- **Winding-weighted planar Green's first identity** for a closed absolutely continuous curve `γ`
on `[a, b]` (`a < b`) in an open domain `U` with exterior winding number zero. -/
theorem green_first_identity_winding {γ : ℝ → ℂ} {a b : ℝ} {U : Set ℂ} {u v : ℂ → ℝ}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hU : IsOpen U) (htrace : γ '' uIcc a b ⊆ U)
    (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 1 v U)
    (hindex : ∀ z ∉ U, Contour.windingNumber γ a b z = 0) :
    IntervalIntegrable (normalDerivFlux v u γ) volume a b ∧
      IntegrableOn (fun z ↦ windingWeight γ a b z *
        (v z * Δ u z + ⟪planarGrad v z, planarGrad u z⟫_ℝ)) U ∧
      (∫ t in a..b, normalDerivFlux v u γ t) =
        ∫ z in U, windingWeight γ a b z *
          (v z * Δ u z + ⟪planarGrad v z, planarGrad u z⟫_ℝ) := by
  obtain ⟨hgre, hgim⟩ := contDiffOn_planarGrad_re_im hU hu
  have h := green_ac_flux_winding hab hγ hclosed hU htrace (hv.mul hgre) (hv.mul hgim) hindex
  have hdiv := planarDiv_mul_planarGrad_eq hU hu hv
  have hint_eq : EqOn (fun z ↦ windingWeight γ a b z *
        planarDiv (fun w ↦ v w * (planarGrad u w).re)
          (fun w ↦ v w * (planarGrad u w).im) z)
      (fun z ↦ windingWeight γ a b z *
        (v z * Δ u z + ⟪planarGrad v z, planarGrad u z⟫_ℝ)) U := fun z hz ↦ by
    dsimp only; rw [hdiv hz]
  refine ⟨by rw [normalDerivFlux_eq_fluxFun]; exact h.1,
    h.2.1.congr_fun hint_eq hU.measurableSet, ?_⟩
  rw [normalDerivFlux_eq_fluxFun, h.2.2, setIntegral_congr_fun hU.measurableSet hint_eq]

/-- **Global winding-weighted planar Green's first identity** for `u ∈ C²(ℂ; ℝ)` and
`v ∈ C¹(ℂ; ℝ)` along any closed absolutely continuous curve. -/
theorem green_first_identity_global {γ : ℝ → ℂ} {a b : ℝ} {u v : ℂ → ℝ}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 1 v) :
    IntervalIntegrable (normalDerivFlux v u γ) volume a b ∧
      Integrable (fun z ↦ windingWeight γ a b z *
        (v z * Δ u z + ⟪planarGrad v z, planarGrad u z⟫_ℝ)) ∧
      (∫ t in a..b, normalDerivFlux v u γ t) =
        ∫ z : ℂ, windingWeight γ a b z *
          (v z * Δ u z + ⟪planarGrad v z, planarGrad u z⟫_ℝ) := by
  simpa only [IntegrableOn, Measure.restrict_univ, setIntegral_univ] using
    green_first_identity_winding hab hγ hclosed isOpen_univ (subset_univ _)
      hu.contDiffOn hv.contDiffOn (fun z hz ↦ False.elim (hz (mem_univ z)))

/-- **Jordan-domain planar Green's first identity** for a simple closed absolutely continuous curve
with `filledHull (γ '' uIcc a b) ⊆ U`. -/
theorem green_first_identity_jordan {γ : ℝ → ℂ} {a b : ℝ} {U : Set ℂ} {u v : ℂ → ℝ}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hinj : InjOn γ (Ico a b)) (hU : IsOpen U) (hregion : filledHull (γ '' uIcc a b) ⊆ U)
    (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 1 v U) :
    IntervalIntegrable (normalDerivFlux v u γ) volume a b ∧
      IntegrableOn (fun z ↦ v z * Δ u z + ⟪planarGrad v z, planarGrad u z⟫_ℝ)
        (filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)) ∧
      (∫ t in a..b, normalDerivFlux v u γ t) =
        (Contour.jordanSign γ a b : ℝ) *
          ∫ z in filledHull (γ '' uIcc a b) \ (γ '' uIcc a b),
            v z * Δ u z + ⟪planarGrad v z, planarGrad u z⟫_ℝ := by
  let D := filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)
  let σ : ℝ := Contour.jordanSign γ a b
  let F : ℂ → ℝ := fun z ↦ v z * Δ u z + ⟪planarGrad v z, planarGrad u z⟫_ℝ
  have hD : MeasurableSet D :=
    (IsClosed.isOpen_filledHull_sdiff
      (isCompact_uIcc.image_of_continuousOn hγ.continuousOn).isClosed).measurableSet
  have hDU : D ⊆ U := sdiff_subset.trans hregion
  have hzero (z) (hz : z ∉ U) : Contour.windingNumber γ a b z = 0 :=
    hγ.windingNumber_eq_zero_of_notMem_filledHull hclosed (mt (hregion ·) hz)
  have h := green_first_identity_winding hab hγ hclosed hU
    (subset_filledHull.trans hregion) hu hv hzero
  have hw : (fun z ↦ windingWeight γ a b z * F z) = D.indicator (fun z ↦ σ * F z) := by
    rw [hγ.windingWeight_eq_indicator_jordanSign hab hclosed hinj]
    ext z; by_cases hz : z ∈ D <;> simp [D, σ, F, hz]
  have hintσ : IntegrableOn (fun z ↦ σ * F z) D :=
    (h.2.1.mono_set hDU).congr_fun (fun z hz ↦ by rw [hw, indicator_of_mem hz]) hD
  have hσsq : σ * σ = 1 := by
    rcases hγ.jordanSign_eq_one_or_neg_one hab hclosed hinj with hσ | hσ <;> simp [σ, hσ]
  have hint : IntegrableOn F D := by
    simpa only [IntegrableOn, ← mul_assoc, hσsq, one_mul] using Integrable.const_mul hintσ σ
  refine ⟨h.1, hint, ?_⟩
  rw [h.2.2, hw, setIntegral_indicator hD, inter_eq_right.mpr hDU, integral_const_mul]

end Green

/-- **Planar Green's first identity for null-homologous contour cycles** in an open domain `U`. -/
theorem Contour.Cycle.green_first_identity (C : Contour.Cycle) {U : Set ℂ}
    {u v : ℂ → ℝ} (hU : IsOpen U) (htrace : Contour.Cycle.IsIn C U)
    (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 1 v U)
    (hindex : Contour.Cycle.IsNullHomologous C U) :
    (∀ γ ∈ FreeAddCommGroup.support C,
      IntervalIntegrable (Green.normalDerivFlux v u γ) volume γ.a γ.b) ∧
      IntegrableOn (fun z ↦ C.windingWeight z *
        (v z * Δ u z + ⟪Green.planarGrad v z, Green.planarGrad u z⟫_ℝ)) U ∧
      (∑ γ ∈ FreeAddCommGroup.support C, (FreeAddCommGroup.coeff γ C : ℝ) *
        ∫ t in γ.a..γ.b, Green.normalDerivFlux v u γ t) =
        ∫ z in U, C.windingWeight z *
          (v z * Δ u z + ⟪Green.planarGrad v z, Green.planarGrad u z⟫_ℝ) := by
  obtain ⟨hgre, hgim⟩ := Green.contDiffOn_planarGrad_re_im hU hu
  have h := PaperLib.Contour.Cycle.green_flux_winding C hU htrace
    (hv.mul hgre) (hv.mul hgim) hindex
  have hdiv := Green.planarDiv_mul_planarGrad_eq hU hu hv
  have hint_eq : EqOn (fun z ↦ C.windingWeight z *
        Green.planarDiv (fun w ↦ v w * (Green.planarGrad u w).re)
          (fun w ↦ v w * (Green.planarGrad u w).im) z)
      (fun z ↦ C.windingWeight z *
        (v z * Δ u z + ⟪Green.planarGrad v z, Green.planarGrad u z⟫_ℝ)) U := fun z hz ↦ by
    dsimp only; rw [hdiv hz]
  refine ⟨fun γ hγ ↦ by rw [Green.normalDerivFlux_eq_fluxFun]; exact h.1 γ hγ,
    h.2.1.congr_fun hint_eq hU.measurableSet, ?_⟩
  simp_rw [Green.normalDerivFlux_eq_fluxFun]
  rw [h.2.2, setIntegral_congr_fun hU.measurableSet hint_eq]

namespace Green

/-- **Winding-weighted planar Green's second identity** for `u, v ∈ C²(U; ℝ)` along a closed
absolutely continuous curve `γ` on `[a, b]` (`a < b`). -/
theorem green_second_identity_winding {γ : ℝ → ℂ} {a b : ℝ} {U : Set ℂ} {u v : ℂ → ℝ}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hU : IsOpen U) (htrace : γ '' uIcc a b ⊆ U)
    (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 2 v U)
    (hindex : ∀ z ∉ U, Contour.windingNumber γ a b z = 0) :
    IntervalIntegrable (fun t ↦ normalDerivFlux u v γ t - normalDerivFlux v u γ t) volume a b ∧
      IntegrableOn (fun z ↦ windingWeight γ a b z * (u z * Δ v z - v z * Δ u z)) U ∧
      (∫ t in a..b, normalDerivFlux u v γ t - normalDerivFlux v u γ t) =
        ∫ z in U, windingWeight γ a b z * (u z * Δ v z - v z * Δ u z) := by
  have h1 := green_first_identity_winding hab hγ hclosed hU htrace hv
    (hu.of_le (by norm_num)) hindex
  have h2 := green_first_identity_winding hab hγ hclosed hU htrace hu
    (hv.of_le (by norm_num)) hindex
  have harea_eq : EqOn (fun z ↦ windingWeight γ a b z *
        (u z * Δ v z + ⟪planarGrad u z, planarGrad v z⟫_ℝ) -
      windingWeight γ a b z * (v z * Δ u z + ⟪planarGrad v z, planarGrad u z⟫_ℝ))
      (fun z ↦ windingWeight γ a b z * (u z * Δ v z - v z * Δ u z)) U := fun z _ ↦ by
    dsimp only; rw [real_inner_comm (planarGrad u z) (planarGrad v z)]; ring
  refine ⟨h1.1.sub h2.1, (h1.2.1.sub h2.2.1).congr_fun harea_eq hU.measurableSet, ?_⟩
  rw [intervalIntegral.integral_sub h1.1 h2.1, h1.2.2, h2.2.2,
    ← integral_sub h1.2.1 h2.2.1]
  exact setIntegral_congr_fun hU.measurableSet harea_eq

/-- **Global winding-weighted planar Green's second identity** for `u, v ∈ C²(ℂ; ℝ)`. -/
theorem green_second_identity_global {γ : ℝ → ℂ} {a b : ℝ} {u v : ℂ → ℝ}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) :
    IntervalIntegrable (fun t ↦ normalDerivFlux u v γ t - normalDerivFlux v u γ t) volume a b ∧
      Integrable (fun z ↦ windingWeight γ a b z * (u z * Δ v z - v z * Δ u z)) ∧
      (∫ t in a..b, normalDerivFlux u v γ t - normalDerivFlux v u γ t) =
        ∫ z : ℂ, windingWeight γ a b z * (u z * Δ v z - v z * Δ u z) := by
  simpa only [IntegrableOn, Measure.restrict_univ, setIntegral_univ] using
    green_second_identity_winding hab hγ hclosed isOpen_univ (subset_univ _)
      hu.contDiffOn hv.contDiffOn (fun z hz ↦ False.elim (hz (mem_univ z)))

/-- **Jordan-domain planar Green's second identity** for a simple closed absolutely continuous curve
with `filledHull (γ '' uIcc a b) ⊆ U`. -/
theorem green_second_identity_jordan {γ : ℝ → ℂ} {a b : ℝ} {U : Set ℂ} {u v : ℂ → ℝ}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hinj : InjOn γ (Ico a b)) (hU : IsOpen U) (hregion : filledHull (γ '' uIcc a b) ⊆ U)
    (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 2 v U) :
    IntervalIntegrable (fun t ↦ normalDerivFlux u v γ t - normalDerivFlux v u γ t) volume a b ∧
      IntegrableOn (fun z ↦ u z * Δ v z - v z * Δ u z)
        (filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)) ∧
      (∫ t in a..b, normalDerivFlux u v γ t - normalDerivFlux v u γ t) =
        (Contour.jordanSign γ a b : ℝ) *
          ∫ z in filledHull (γ '' uIcc a b) \ (γ '' uIcc a b), u z * Δ v z - v z * Δ u z := by
  let D := filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)
  have hD : MeasurableSet D :=
    (IsClosed.isOpen_filledHull_sdiff
      (isCompact_uIcc.image_of_continuousOn hγ.continuousOn).isClosed).measurableSet
  have h1 := green_first_identity_jordan hab hγ hclosed hinj hU hregion hv
    (hu.of_le (by norm_num))
  have h2 := green_first_identity_jordan hab hγ hclosed hinj hU hregion hu
    (hv.of_le (by norm_num))
  have harea_eq : EqOn (fun z ↦ (u z * Δ v z + ⟪planarGrad u z, planarGrad v z⟫_ℝ) -
      (v z * Δ u z + ⟪planarGrad v z, planarGrad u z⟫_ℝ))
      (fun z ↦ u z * Δ v z - v z * Δ u z) D := fun z _ ↦ by
    dsimp only; rw [real_inner_comm (planarGrad u z) (planarGrad v z)]; ring
  refine ⟨h1.1.sub h2.1, (h1.2.1.sub h2.2.1).congr_fun harea_eq hD, ?_⟩
  rw [intervalIntegral.integral_sub h1.1 h2.1, h1.2.2, h2.2.2, ← mul_sub,
    ← integral_sub h1.2.1 h2.2.1]
  exact congrArg ((Contour.jordanSign γ a b : ℝ) * ·) (setIntegral_congr_fun hD harea_eq)

end Green

/-- **Planar Green's second identity for null-homologous contour cycles** in an open domain `U`. -/
theorem Contour.Cycle.green_second_identity (C : Contour.Cycle) {U : Set ℂ}
    {u v : ℂ → ℝ} (hU : IsOpen U) (htrace : Contour.Cycle.IsIn C U)
    (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 2 v U)
    (hindex : Contour.Cycle.IsNullHomologous C U) :
    (∀ γ ∈ FreeAddCommGroup.support C,
      IntervalIntegrable (fun t ↦ Green.normalDerivFlux u v γ t - Green.normalDerivFlux v u γ t)
        volume γ.a γ.b) ∧
      IntegrableOn (fun z ↦ C.windingWeight z * (u z * Δ v z - v z * Δ u z)) U ∧
      (∑ γ ∈ FreeAddCommGroup.support C, (FreeAddCommGroup.coeff γ C : ℝ) *
        ∫ t in γ.a..γ.b, Green.normalDerivFlux u v γ t - Green.normalDerivFlux v u γ t) =
        ∫ z in U, C.windingWeight z * (u z * Δ v z - v z * Δ u z) := by
  have h1 := PaperLib.Contour.Cycle.green_first_identity C hU htrace hv
    (hu.of_le (by norm_num)) hindex
  have h2 := PaperLib.Contour.Cycle.green_first_identity C hU htrace hu
    (hv.of_le (by norm_num)) hindex
  have harea_eq : EqOn (fun z ↦ C.windingWeight z *
        (u z * Δ v z + ⟪Green.planarGrad u z, Green.planarGrad v z⟫_ℝ) -
      C.windingWeight z * (v z * Δ u z + ⟪Green.planarGrad v z, Green.planarGrad u z⟫_ℝ))
      (fun z ↦ C.windingWeight z * (u z * Δ v z - v z * Δ u z)) U := fun z _ ↦ by
    dsimp only; rw [real_inner_comm (Green.planarGrad u z) (Green.planarGrad v z)]; ring
  refine ⟨fun γ hγ ↦ (h1.1 γ hγ).sub (h2.1 γ hγ),
    (h1.2.1.sub h2.2.1).congr_fun harea_eq hU.measurableSet, ?_⟩
  have hsum : (∑ γ ∈ FreeAddCommGroup.support C, (FreeAddCommGroup.coeff γ C : ℝ) *
        ∫ t in γ.a..γ.b, Green.normalDerivFlux u v γ t - Green.normalDerivFlux v u γ t) =
      (∑ γ ∈ FreeAddCommGroup.support C, (FreeAddCommGroup.coeff γ C : ℝ) *
        ∫ t in γ.a..γ.b, Green.normalDerivFlux u v γ t) -
      (∑ γ ∈ FreeAddCommGroup.support C, (FreeAddCommGroup.coeff γ C : ℝ) *
        ∫ t in γ.a..γ.b, Green.normalDerivFlux v u γ t) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    rw [intervalIntegral.integral_sub (h1.1 γ hγ) (h2.1 γ hγ), mul_sub]
  rw [hsum, h1.2.2, h2.2.2, ← integral_sub h1.2.1 h2.2.1]
  exact setIntegral_congr_fun hU.measurableSet harea_eq

end GreenFirstSecondIdentity

/-! ### Part 3: Harmonic normal-flux conservation, Dirichlet energy, and boundary rigidity -/

section HarmonicFluxAndDirichlet

namespace Green

private lemma integral_normalDerivFlux_eq_zero_of_harmonicOn_lt
    {γ : ℝ → ℂ} {a b : ℝ} {U : Set ℂ} {u : ℂ → ℝ}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hU : IsOpen U) (htrace : γ '' uIcc a b ⊆ U)
    (hu : HarmonicOnNhd u U)
    (hindex : ∀ z ∉ U, Contour.windingNumber γ a b z = 0) :
    IntervalIntegrable (normalDerivFlux 1 u γ) volume a b ∧
      (∫ t in a..b, normalDerivFlux 1 u γ t) = 0 := by
  have h := green_first_identity_winding hab hγ hclosed hU htrace hu.contDiffOn
    contDiffOn_const hindex (v := 1)
  refine ⟨h.1, h.2.2.trans ?_⟩
  refine setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ ?_
  have hΔ : Δ u z = 0 := (hu z hz).2.self_of_nhds
  have hgrad : planarGrad (1 : ℂ → ℝ) z = 0 := planarGrad_const (1 : ℝ) z
  simp [hΔ, hgrad]

/-- **Harmonic normal-flux conservation** for a closed absolutely continuous curve `γ` on
`uIcc a b` (for arbitrary `a, b : ℝ`) whose exterior winding number vanishes outside an open
domain `U` on which `u` is harmonic. -/
theorem integral_normalDerivFlux_eq_zero_of_harmonicOn
    {γ : ℝ → ℂ} {a b : ℝ} {U : Set ℂ} {u : ℂ → ℝ}
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hU : IsOpen U) (htrace : γ '' uIcc a b ⊆ U)
    (hu : HarmonicOnNhd u U)
    (hindex : ∀ z ∉ U, Contour.windingNumber γ a b z = 0) :
    IntervalIntegrable (normalDerivFlux 1 u γ) volume a b ∧
      (∫ t in a..b, normalDerivFlux 1 u γ t) = 0 := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact integral_normalDerivFlux_eq_zero_of_harmonicOn_lt hab hγ hclosed hU htrace hu hindex
  · exact ⟨IntervalIntegrable.refl, intervalIntegral.integral_same⟩
  · have htrace' : γ '' uIcc b a ⊆ U := by rwa [uIcc_comm]
    have hindex' : ∀ z ∉ U, Contour.windingNumber γ b a z = 0 := fun z hz ↦ by
      have hz_not : z ∉ γ '' uIcc a b := fun hm ↦ hz (htrace hm)
      have hpv := Contour.cauchyPVExistsAt_of_avoidance (f := fun w ↦ (w - z)⁻¹)
        hγ.continuousOn (fun t ht heq ↦ hz_not ⟨t, ht, heq⟩)
        (hγ.intervalIntegrable_inv_sub_mul_deriv hz_not)
      rw [Contour.windingNumber_symm hpv, hindex z hz, neg_zero]
    have h := integral_normalDerivFlux_eq_zero_of_harmonicOn_lt hba hγ.symm hclosed.symm
      hU htrace' hu hindex'
    refine ⟨h.1.symm, ?_⟩
    rw [intervalIntegral.integral_symm, h.2, neg_zero]

end Green

/-- **Harmonic normal-flux conservation for null-homologous contour cycles** in an open domain
`U` on which `u` is harmonic. -/
theorem Contour.Cycle.integral_normalDerivFlux_eq_zero_of_harmonicOn
    (C : Contour.Cycle) {U : Set ℂ} {u : ℂ → ℝ} (hU : IsOpen U)
    (htrace : Contour.Cycle.IsIn C U) (hu : HarmonicOnNhd u U)
    (hindex : Contour.Cycle.IsNullHomologous C U) :
    (∀ γ ∈ FreeAddCommGroup.support C,
      IntervalIntegrable (Green.normalDerivFlux 1 u γ) volume γ.a γ.b) ∧
      (∑ γ ∈ FreeAddCommGroup.support C, (FreeAddCommGroup.coeff γ C : ℝ) *
        ∫ t in γ.a..γ.b, Green.normalDerivFlux 1 u γ t) = 0 := by
  have h := PaperLib.Contour.Cycle.green_first_identity C hU htrace hu.contDiffOn
    contDiffOn_const hindex (v := 1)
  refine ⟨h.1, h.2.2.trans ?_⟩
  refine setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ ?_
  have hΔ : Δ u z = 0 := (hu z hz).2.self_of_nhds
  have hgrad : Green.planarGrad (1 : ℂ → ℝ) z = 0 := Green.planarGrad_const (1 : ℝ) z
  simp [hΔ, hgrad]

namespace Green

/-- **Jordan Dirichlet energy identity**: if `u ∈ C²(U; ℝ)` on an open neighborhood `U` of
`filledHull (γ '' uIcc a b)` satisfies `Δ u = 0` on the interior domain
`Ω_γ = filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)` of a simple closed AC curve `γ`, then
`‖∇u‖² ∈ L¹(Ω_γ)` and `∫ z in Ω_γ, ‖∇u z‖² = σ(γ) ∫ t in a..b, N(u, u; γ)(t)`. -/
theorem dirichletEnergy_eq_integral_normalDerivFlux_jordan
    {γ : ℝ → ℂ} {a b : ℝ} {U : Set ℂ} {u : ℂ → ℝ}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hinj : InjOn γ (Ico a b)) (hU : IsOpen U) (hregion : filledHull (γ '' uIcc a b) ⊆ U)
    (hu : ContDiffOn ℝ 2 u U)
    (hΔ : ∀ z ∈ filledHull (γ '' uIcc a b) \ (γ '' uIcc a b), Δ u z = 0) :
    IntegrableOn (fun z ↦ ‖planarGrad u z‖ ^ 2)
        (filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)) ∧
      (∫ z in filledHull (γ '' uIcc a b) \ (γ '' uIcc a b), ‖planarGrad u z‖ ^ 2) =
        (Contour.jordanSign γ a b : ℝ) * ∫ t in a..b, normalDerivFlux u u γ t := by
  let D := filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)
  let σ : ℝ := Contour.jordanSign γ a b
  have hD : MeasurableSet D :=
    (IsClosed.isOpen_filledHull_sdiff
      (isCompact_uIcc.image_of_continuousOn hγ.continuousOn).isClosed).measurableSet
  have h := green_first_identity_jordan hab hγ hclosed hinj hU hregion hu
    (hu.of_le (by norm_num))
  have hcongr : EqOn (fun z ↦ u z * Δ u z + ⟪planarGrad u z, planarGrad u z⟫_ℝ)
      (fun z ↦ ‖planarGrad u z‖ ^ 2) D := fun z hz ↦ by
    dsimp only
    rw [hΔ z hz, mul_zero, zero_add, real_inner_self_eq_norm_sq]
  have hint : IntegrableOn (fun z ↦ ‖planarGrad u z‖ ^ 2) D := h.2.1.congr_fun hcongr hD
  have hσsq : σ * σ = 1 := by
    rcases hγ.jordanSign_eq_one_or_neg_one hab hclosed hinj with hσ | hσ <;> simp [σ, hσ]
  refine ⟨hint, ?_⟩
  have heq : (∫ t in a..b, normalDerivFlux u u γ t) = σ * ∫ z in D, ‖planarGrad u z‖ ^ 2 := by
    rw [h.2.2, setIntegral_congr_fun hD hcongr]
  calc
    (∫ z in D, ‖planarGrad u z‖ ^ 2) = (σ * σ) * ∫ z in D, ‖planarGrad u z‖ ^ 2 := by
      rw [hσsq, one_mul]
    _ = σ * (σ * ∫ z in D, ‖planarGrad u z‖ ^ 2) := by ring
    _ = σ * ∫ t in a..b, normalDerivFlux u u γ t := by rw [heq]

/-- **Constant-boundary harmonic rigidity on Jordan domains**: if `u ∈ C²(U; ℝ)` satisfies
`Δ u = 0` on `Ω_γ = filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)` and `u (γ t) = c` on `[a, b]`,
then `∫_{Ω_γ} ‖∇u‖² = 0`, `∇u = 0` on `Ω_γ`, and `u ≡ c` throughout
`filledHull (γ '' uIcc a b)`. -/
theorem eq_const_of_harmonicOn_eq_const_jordan
    {γ : ℝ → ℂ} {a b : ℝ} {U : Set ℂ} {u : ℂ → ℝ} {c : ℝ}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hinj : InjOn γ (Ico a b)) (hU : IsOpen U) (hregion : filledHull (γ '' uIcc a b) ⊆ U)
    (hu : ContDiffOn ℝ 2 u U)
    (hΔ : ∀ z ∈ filledHull (γ '' uIcc a b) \ (γ '' uIcc a b), Δ u z = 0)
    (hbdy : ∀ t ∈ uIcc a b, u (γ t) = c) :
    (∫ z in filledHull (γ '' uIcc a b) \ (γ '' uIcc a b), ‖planarGrad u z‖ ^ 2) = 0 ∧
      (∀ z ∈ filledHull (γ '' uIcc a b) \ (γ '' uIcc a b), planarGrad u z = 0) ∧
      ∀ z ∈ filledHull (γ '' uIcc a b), u z = c := by
  let Γ := γ '' uIcc a b
  let D := filledHull Γ \ Γ
  have hΓ_cpt : IsCompact Γ := isCompact_uIcc.image_of_continuousOn hγ.continuousOn
  have hΓ_closed : IsClosed Γ := hΓ_cpt.isClosed
  have hD_open : IsOpen D := IsClosed.isOpen_filledHull_sdiff hΓ_closed
  let v : ℂ → ℝ := fun z ↦ u z - c
  have hv : ContDiffOn ℝ 2 v U := hu.sub contDiffOn_const
  have hv_grad (z : ℂ) : planarGrad v z = planarGrad u z := planarGrad_sub_const c u z
  have hv_Δ : ∀ z ∈ D, Δ v z = 0 := fun z hz ↦ by
    have hzu : z ∈ U := hregion hz.1
    have hcu : ContDiffAt ℝ 2 u z := (hu z hzu).contDiffAt (hU.mem_nhds hzu)
    have hcc : ContDiffAt ℝ 2 (fun _ : ℂ ↦ c) z := contDiffAt_const
    have hsub : v = u - fun _ : ℂ ↦ c := rfl
    rw [hsub, hcu.laplacian_sub hcc, laplacian_const, Pi.zero_apply, sub_zero, hΔ z hz]
  have hdir := dirichletEnergy_eq_integral_normalDerivFlux_jordan hab hγ hclosed hinj hU hregion
    hv hv_Δ
  have hflux_zero : (∫ t in a..b, normalDerivFlux v v γ t) = 0 := by
    have heq : EqOn (normalDerivFlux v v γ) (fun _ ↦ (0 : ℝ)) (uIcc a b) := fun t ht ↦ by
      have hvt : v (γ t) = 0 := by simp [v, hbdy t ht]
      rw [normalDerivFlux_apply, hvt, zero_mul]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, smul_eq_mul,
      mul_zero]
  have henergy : (∫ z in D, ‖planarGrad u z‖ ^ 2) = 0 := by
    have h0 : (∫ z in D, ‖planarGrad v z‖ ^ 2) = 0 := by
      rw [hdir.2, hflux_zero, mul_zero]
    simpa only [hv_grad] using h0
  have hint_u : IntegrableOn (fun z ↦ ‖planarGrad u z‖ ^ 2) D := by
    simpa only [hv_grad] using hdir.1
  have hgrad_cont : ContinuousOn (fun z ↦ ‖planarGrad u z‖ ^ 2) D :=
    (PaperLib.ContDiffOn.continuousOn_planarGrad hU (hu.of_le (by norm_num))).mono
      (sdiff_subset.trans hregion) |>.norm.pow 2
  have hae : (fun z ↦ ‖planarGrad u z‖ ^ 2) =ᵐ[volume.restrict D] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      hint_u).mp henergy
  have hgrad_zero : ∀ z ∈ D, planarGrad u z = 0 := by
    intro z hz
    by_contra hne
    have hpos : 0 < ‖planarGrad u z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    obtain ⟨r, hr, hball_sub⟩ := Metric.isOpen_iff.mp hD_open z hz
    have hnhd : {w | 0 < ‖planarGrad u w‖ ^ 2} ∈ 𝓝[D] z :=
      (hgrad_cont z hz).eventually (isOpen_Ioi.mem_nhds hpos)
    rw [nhdsWithin_eq_nhds.mpr (hD_open.mem_nhds hz)] at hnhd
    obtain ⟨s, hs_pos, hs_open, hzs⟩ := _root_.mem_nhds_iff.mp hnhd
    let V := s ∩ ball z r
    have hV_open : IsOpen V := hs_open.inter isOpen_ball
    have hV_ne : V.Nonempty := ⟨z, hzs, mem_ball_self hr⟩
    have hV_sub : V ⊆ D ∩ Function.support (fun w ↦ ‖planarGrad u w‖ ^ 2) := fun w hw ↦
      ⟨hball_sub hw.2, ne_of_gt (hs_pos hw.1)⟩
    have hV_pos : 0 < volume V := hV_open.measure_pos volume hV_ne
    have hzero_ae : volume (D ∩ Function.support (fun w ↦ ‖planarGrad u w‖ ^ 2)) = 0 := by
      have h' : ∀ᵐ w ∂volume.restrict D, w ∉ Function.support (fun w ↦ ‖planarGrad u w‖ ^ 2) :=
        hae.mono fun w hw ↦ by
          simpa only [Function.mem_support, Pi.zero_apply, not_not] using hw
      rw [ae_restrict_iff' hD_open.measurableSet, ae_iff] at h'
      convert h' using 2
      ext w
      simp
    exact hV_pos.ne' (le_antisymm ((measure_mono hV_sub).trans hzero_ae.le) bot_le)
  refine ⟨henergy, hgrad_zero, fun z hz ↦ ?_⟩
  by_cases hzΓ : z ∈ Γ
  · obtain ⟨t, ht, rfl⟩ := hzΓ
    exact hbdy t ht
  · have hzD : z ∈ D := ⟨hz, hzΓ⟩
    let E := connectedComponentIn D z
    have hE_open : IsOpen E := hD_open.connectedComponentIn
    have hE_conn : IsPreconnected E := isPreconnected_connectedComponentIn
    have hED : E ⊆ D := connectedComponentIn_subset D z
    have hEU : E ⊆ U := hED.trans (sdiff_subset.trans hregion)
    have hu_diff : DifferentiableOn ℝ u E :=
      (hu.differentiableOn (by norm_num)).mono hEU
    have hf_zero : E.EqOn (fderiv ℝ u) 0 := fun w hw ↦ by
      ext h
      rw [← real_inner_planarGrad_eq_fderiv, hgrad_zero w (hED hw), inner_zero_left,
        Pi.zero_apply, zero_apply]
    have hE_ne : E ≠ ∅ := Set.ne_empty_iff_nonempty.mpr ⟨z, mem_connectedComponentIn hzD⟩
    have hE_bnd : IsBounded E :=
      (isBounded_filledHull.mpr hΓ_cpt.isBounded).subset (hED.trans sdiff_subset)
    have hE_ne_univ : E ≠ univ := fun h ↦
      NormedSpace.unbounded_univ ℝ ℂ (h ▸ hE_bnd)
    have hfr_ne : (frontier E).Nonempty := by
      by_contra hfr
      rw [not_nonempty_iff_eq_empty, frontier_eq_empty_iff] at hfr
      exact hfr.elim hE_ne hE_ne_univ
    obtain ⟨p, hp_fr⟩ := hfr_ne
    have hp_hull : p ∈ filledHull Γ :=
      (closure_minimal (hED.trans sdiff_subset)
        (IsClosed.isClosed_filledHull hΓ_closed)) hp_fr.1
    have hp_notD : p ∉ D :=
      TauCeti.frontier_connectedComponentIn_subset_compl hD_open z hp_fr
    have hpΓ : p ∈ Γ := by
      by_contra hpΓ
      exact hp_notD ⟨hp_hull, hpΓ⟩
    obtain ⟨t, ht, rfl⟩ := hpΓ
    have hpc : u (γ t) = c := hbdy t ht
    have hp_cont : ContinuousAt u (γ t) :=
      (hu.continuousOn (γ t) (hregion hp_hull)).continuousAt (hU.mem_nhds (hregion hp_hull))
    have htend₁ : Tendsto u (𝓝[E] γ t) (𝓝 (u (γ t))) := hp_cont.continuousWithinAt
    have htend₂ : Tendsto u (𝓝[E] γ t) (𝓝 (u z)) := by
      refine tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun w hw ↦ ?_)
      exact hE_open.is_const_of_fderiv_eq_zero hE_conn hu_diff hf_zero
        (mem_connectedComponentIn hzD) hw
    have : NeBot (𝓝[E] γ t) := mem_closure_iff_nhdsWithin_neBot.mp hp_fr.1
    exact (tendsto_nhds_unique htend₂ htend₁).trans hpc

end Green

end HarmonicFluxAndDirichlet

/-! ### Part 4: Planar Green's third identity, logarithmic flux witness, and annulus cycle -/

section GreenThirdIdentity

namespace Green

/-- Bump-partition engine for planar Green's third identity against a compactly supported weight
`W : ℂ → ℝ` vanishing off `U` and locally equal to `nw` near `w ∉ T`. -/
private lemma green_third_identity_of_weight_operator
    {U T : Set ℂ} {W u : ℂ → ℝ} {w : ℂ} {nw : ℝ} {B : (ℂ → ℝ) → (ℂ → ℝ) → ℝ}
    (hU : IsOpen U) (hT_cpt : IsCompact T) (hTU : T ⊆ U)
    (hW_cpt : HasCompactSupport W) (hWU : tsupport W ⊆ U) (hW_compl : ∀ z ∉ U, W z = 0)
    (hu : ContDiffOn ℝ 2 u U) (hwU : w ∈ U) (hwT : w ∉ T)
    (hB_congr : ∀ f₁ f₂ g₁ g₂ : ℂ → ℝ,
      EqOn f₁ f₂ T → EqOn (planarGrad f₁) (planarGrad f₂) T →
      EqOn g₁ g₂ T → EqOn (planarGrad g₁) (planarGrad g₂) T → B f₁ g₁ = B f₂ g₂)
    (hgreen : ∀ f g : ℂ → ℝ, ContDiff ℝ 2 f → ContDiff ℝ 2 g →
      Integrable (fun z ↦ W z * (f z * Δ g z - g z * Δ f z)) ∧
        B f g = ∫ z : ℂ, W z * (f z * Δ g z - g z * Δ f z))
    (hW_ball : ∀ δ > 0, closedBall w δ ⊆ Tᶜ → ∀ z ∈ closedBall w δ, W z = nw) :
    IntegrableOn (fun z ↦ W z * (TauCeti.planarNewtonianKernel (z - w) * Δ u z)) U ∧
      nw * u w = B (fun z ↦ TauCeti.planarNewtonianKernel (z - w)) u -
        ∫ z in U, W z * (TauCeti.planarNewtonianKernel (z - w) * Δ u z) := by
  let Gw : ℂ → ℝ := fun z ↦ TauCeti.planarNewtonianKernel (z - w)
  let K : Set ℂ := (T ∪ tsupport W) ∪ {w}
  have hK : IsCompact K := (hT_cpt.union hW_cpt).union isCompact_singleton
  have hKU : K ⊆ U := union_subset (union_subset hTU hWU) (singleton_subset_iff.mpr hwU)
  obtain ⟨g, hg, hc_g, -, -, hgu⟩ := hu.exists_contDiff_eventuallyEq_on_isCompact hK hU hKU
  obtain ⟨ε, hε, hball_tr⟩ := Metric.isOpen_iff.mp hT_cpt.isClosed.isOpen_compl w hwT
  let δ : ℝ := ε / 3
  have hδ : 0 < δ := by positivity
  have hcball_tr : closedBall w (2 * δ) ⊆ Tᶜ :=
    (closedBall_subset_ball (by dsimp [δ]; linarith)).trans hball_tr
  let ψ : ContDiffBump w := ⟨δ, 2 * δ, hδ, by linarith⟩
  let η : ContDiffBump w := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  let g₁ : ℂ → ℝ := fun z ↦ ψ z * g z
  let g₂ : ℂ → ℝ := fun z ↦ (1 - ψ z) * g z
  let Gtilde : ℂ → ℝ := fun z ↦ (1 - η z) * Gw z
  have hg₁ : ContDiff ℝ 2 g₁ := (ψ.contDiff (n := 2)).mul hg
  have hg₂ : ContDiff ℝ 2 g₂ := (contDiff_const.sub (ψ.contDiff (n := 2))).mul hg
  have hc_g₁ : HasCompactSupport g₁ := ψ.hasCompactSupport.mul_right
  have hg_split : g₁ + g₂ = g := by
    ext z; simp only [Pi.add_apply, g₁, g₂]; ring
  have hGtilde_zero : ∀ z ∈ ball w (δ / 4), Gtilde =ᶠ[𝓝 z] 0 := fun z hz ↦ by
    filter_upwards [η.eventuallyEq_one_of_mem_ball hz] with y hy
    simp [Gtilde, hy]
  have hGtilde : ContDiff ℝ 2 Gtilde := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ ball w (δ / 4)
    · exact contDiffAt_const.congr_of_eventuallyEq (hGtilde_zero z hz)
    · have hzw : z ≠ w := fun h ↦ hz (h ▸ mem_ball_self (by positivity))
      exact (contDiff_const.sub (η.contDiff (n := 2))).contDiffAt.mul
        (TauCeti.contDiffAt_planarNewtonianKernel_sub hzw)
  have hGtilde_ev_outer : ∀ z ∉ closedBall w (δ / 2), Gtilde =ᶠ[𝓝 z] Gw := fun z hz ↦ by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz] with y hy
    have hy_dist : η.rOut ≤ dist y w := by
      simpa [η, mem_closedBall] using le_of_not_ge hy
    simp [Gtilde, η.zero_of_le_dist hy_dist]
  have hg₂_ev_inner : ∀ z ∈ ball w δ, g₂ =ᶠ[𝓝 z] 0 := fun z hz ↦ by
    filter_upwards [ψ.eventuallyEq_one_of_mem_ball hz] with y hy
    simp [g₂, hy]
  have hcross_zero (z : ℂ) : g₂ z * Δ Gtilde z = 0 := by
    by_cases hz : z ∈ ball w δ
    · simp [(hg₂_ev_inner z hz).eq_of_nhds]
    · have hz_out : z ∉ closedBall w (δ / 2) := fun hm ↦ by
        simp only [mem_ball, mem_closedBall, not_lt] at hz hm
        linarith
      rw [(laplacian_congr_nhds (hGtilde_ev_outer z hz_out)).eq_of_nhds,
        TauCeti.laplacian_planarNewtonianKernel_sub, mul_zero]
  have hGtilde_Δg₂ (z : ℂ) : Gtilde z * Δ g₂ z = Gw z * Δ g₂ z := by
    by_cases hz : z ∈ ball w δ
    · have h0 : Δ g₂ z = 0 := by
        rw [(laplacian_congr_nhds (hg₂_ev_inner z hz)).eq_of_nhds]
        change Δ (fun _ : ℂ ↦ (0 : ℝ)) z = 0
        rw [laplacian_const, Pi.zero_apply]
      rw [h0, mul_zero, mul_zero]
    · have hz_out : z ∉ closedBall w (δ / 2) := fun hm ↦ by
        simp only [mem_ball, mem_closedBall, not_lt] at hz hm
        linarith
      rw [(hGtilde_ev_outer z hz_out).eq_of_nhds]
  have hgreen₂ := hgreen Gtilde g₂ hGtilde hg₂
  have hint₂ : Integrable (fun z ↦ W z * (Gw z * Δ g₂ z)) :=
    hgreen₂.1.congr (ae_of_all _ fun z ↦ by
      dsimp only; rw [hGtilde_Δg₂ z, hcross_zero z, sub_zero])
  have heq₂ : B Gtilde g₂ = ∫ z : ℂ, W z * (Gw z * Δ g₂ z) := by
    rw [hgreen₂.2]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by
      dsimp only; rw [hGtilde_Δg₂ z, hcross_zero z, sub_zero])
  have hGtilde_T : EqOn Gtilde Gw T := fun z hz ↦ by
    have hz_out : z ∉ closedBall w (δ / 2) := fun hm ↦
      hcball_tr (closedBall_subset_closedBall (by linarith) hm) hz
    exact (hGtilde_ev_outer z hz_out).eq_of_nhds
  have hGtilde_grad_T : EqOn (planarGrad Gtilde) (planarGrad Gw) T := fun z hz ↦ by
    have hz_out : z ∉ closedBall w (δ / 2) := fun hm ↦
      hcball_tr (closedBall_subset_closedBall (by linarith) hm) hz
    exact PaperLib.Filter.EventuallyEq.planarGrad_eq (hGtilde_ev_outer z hz_out)
  have hg₂_ev_T : ∀ z ∈ T, g₂ =ᶠ[𝓝 z] u := fun z hz ↦ by
    have hz_out : z ∉ closedBall w (2 * δ) := fun hm ↦ hcball_tr hm hz
    have hψ0 : ψ =ᶠ[𝓝 z] 0 := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz_out] with y hy
      exact ψ.zero_of_le_dist (le_of_not_ge (by simpa [mem_closedBall] using hy))
    have hg₂_g : g₂ =ᶠ[𝓝 z] g := hψ0.mono fun y hy ↦ by simp [g₂, hy]
    exact hg₂_g.trans (hgu z (Or.inl (Or.inl hz)))
  have hg₂_T : EqOn g₂ u T := fun z hz ↦ (hg₂_ev_T z hz).eq_of_nhds
  have hg₂_grad_T : EqOn (planarGrad g₂) (planarGrad u) T := fun z hz ↦
    PaperLib.Filter.EventuallyEq.planarGrad_eq (hg₂_ev_T z hz)
  have hB_eq : B Gtilde g₂ = B Gw u :=
    hB_congr Gtilde Gw g₂ u hGtilde_T hGtilde_grad_T hg₂_T hg₂_grad_T
  have hg₁_supp : tsupport g₁ ⊆ closedBall w (2 * δ) := by
    refine closure_minimal (fun z hz ↦ ?_) isClosed_closedBall
    by_contra hz_ball
    have hz_dist : ψ.rOut ≤ dist z w := le_of_not_ge (by simpa [mem_closedBall] using hz_ball)
    exact hz (by simp [g₁, ψ.zero_of_le_dist hz_dist])
  have hΔg₁_supp : tsupport (Δ g₁) ⊆ closedBall w (2 * δ) :=
    (TauCeti.tsupport_laplacian_subset g₁).trans hg₁_supp
  have hwind_ball : ∀ z ∈ closedBall w (2 * δ), W z = nw :=
    hW_ball (2 * δ) (by positivity) hcball_tr
  have hpt₁ (z : ℂ) : W z * (Gw z * Δ g₁ z) = nw * (Δ g₁ z * Gw z) := by
    by_cases hz : z ∈ closedBall w (2 * δ)
    · rw [hwind_ball z hz]; ring
    · have hΔ0 : Δ g₁ z = 0 := image_eq_zero_of_notMem_tsupport (mt (hΔg₁_supp ·) hz)
      simp [hΔ0]
  have hint₁_raw : Integrable (fun z ↦ Δ g₁ z * Gw z) :=
    TauCeti.integrable_laplacian_mul_planarNewtonianKernel_sub hg₁ hc_g₁ w
  have hint₁ : Integrable (fun z ↦ W z * (Gw z * Δ g₁ z)) :=
    (hint₁_raw.const_mul nw).congr (ae_of_all _ fun z ↦ (hpt₁ z).symm)
  have hg₁_w : g₁ w = u w := by
    simp [g₁, ψ.one_of_mem_closedBall (mem_closedBall_self (by positivity)),
      (hgu w (Or.inr (mem_singleton w))).eq_of_nhds]
  have heq₁ : (∫ z : ℂ, W z * (Gw z * Δ g₁ z)) = -(nw * u w) := by
    rw [integral_congr_ae (ae_of_all _ hpt₁), integral_const_mul,
      TauCeti.integral_laplacian_mul_planarNewtonianKernel_sub hg₁ hc_g₁ w, hg₁_w]
    ring
  have hΔ_add (z : ℂ) : Δ g₁ z + Δ g₂ z = Δ g z := by
    have h := hg₁.contDiffAt.laplacian_add (hg₂.contDiffAt (x := z))
    exact hg_split ▸ h.symm
  have hint_g : Integrable (fun z ↦ W z * (Gw z * Δ g z)) :=
    (hint₁.add hint₂).congr (ae_of_all _ fun z ↦ by
      simp only [Pi.add_apply, ← mul_add, hΔ_add z])
  have hpt_gu (z : ℂ) : W z * (Gw z * Δ g z) = W z * (Gw z * Δ u z) := by
    by_cases hW : W z = 0
    · simp [hW]
    · rw [(laplacian_congr_nhds (hgu z (Or.inl (Or.inr (subset_tsupport _ hW))))).eq_of_nhds]
  have hint_U : IntegrableOn (fun z ↦ W z * (Gw z * Δ u z)) U :=
    hint_g.integrableOn.congr (ae_of_all _ hpt_gu)
  have harea_U : (∫ z in U, W z * (Gw z * Δ u z)) = ∫ z : ℂ, W z * (Gw z * Δ g z) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by simp [hW_compl z hz]]
    exact integral_congr_ae (ae_of_all _ fun z ↦ (hpt_gu z).symm)
  have harea_split : (∫ z : ℂ, W z * (Gw z * Δ g z)) =
      (∫ z : ℂ, W z * (Gw z * Δ g₁ z)) + ∫ z : ℂ, W z * (Gw z * Δ g₂ z) :=
    (integral_congr_ae (ae_of_all _ fun z ↦ by simp only [← mul_add, hΔ_add z])).trans
      (integral_add hint₁ hint₂)
  refine ⟨hint_U, ?_⟩
  rw [harea_U, harea_split, heq₁, ← hB_eq, heq₂]
  ring

private lemma intervalIntegrable_normalDerivFlux_sub_kernel
    {γ : ℝ → ℂ} {a b : ℝ} {U : Set ℂ} {u : ℂ → ℝ} {w : ℂ}
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hU : IsOpen U)
    (htrace : γ '' uIcc a b ⊆ U) (hu : ContDiffOn ℝ 2 u U) (hw : w ∉ γ '' uIcc a b) :
    IntervalIntegrable (fun t ↦
        normalDerivFlux (fun z ↦ TauCeti.planarNewtonianKernel (z - w)) u γ t -
          normalDerivFlux u (fun z ↦ TauCeti.planarNewtonianKernel (z - w)) γ t)
      volume a b := by
  let Gw : ℂ → ℝ := fun z ↦ TauCeti.planarNewtonianKernel (z - w)
  have hGw_cd : ContDiffOn ℝ 2 Gw (γ '' uIcc a b) := fun z hz ↦
    (TauCeti.contDiffAt_planarNewtonianKernel_sub
      (show z ≠ w from fun heq ↦ hw (heq ▸ hz))).contDiffWithinAt
  have hopen : IsOpen ({w}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
  have hsub : γ '' uIcc a b ⊆ ({w}ᶜ : Set ℂ) := fun z hz heq ↦ hw (heq ▸ hz)
  have hcd : ContDiffOn ℝ 2 Gw ({w}ᶜ : Set ℂ) := fun z hz ↦
    (TauCeti.contDiffAt_planarNewtonianKernel_sub
      (Set.mem_compl_singleton_iff.mp hz)).contDiffWithinAt
  have hG_grad : ContinuousOn (planarGrad Gw) (γ '' uIcc a b) :=
    (PaperLib.ContDiffOn.continuousOn_planarGrad hopen (hcd.of_le (by norm_num))).mono hsub
  have hu_grad : ContinuousOn (planarGrad u) (γ '' uIcc a b) :=
    (PaperLib.ContDiffOn.continuousOn_planarGrad hU (hu.of_le (by norm_num))).mono htrace
  have hflux_int (f g : ℂ → ℝ) (hf : ContinuousOn f (γ '' uIcc a b))
      (hg : ContinuousOn (planarGrad g) (γ '' uIcc a b)) :
      IntervalIntegrable (normalDerivFlux f g γ) volume a b := by
    rw [normalDerivFlux_eq_fluxFun, fluxFun_eq_circulationFun]
    exact hγ.intervalIntegrable_circulationFun
      (((Complex.continuous_im.comp_continuousOn hg).neg.mul hf).congr fun z _ ↦ by dsimp; ring)
      (hf.mul (Complex.continuous_re.comp_continuousOn hg))
  exact (hflux_int Gw u hGw_cd.continuousOn hu_grad).sub
    (hflux_int u Gw (hu.continuousOn.mono htrace) hG_grad)

/-- **Winding-weighted planar Green's third identity** for `u ∈ C²(U; ℝ)` along a closed
absolutely continuous curve `γ` (`a < b`) in `U` with exterior winding number zero, evaluated at
`w ∈ U \ γ([a, b])`. -/
theorem green_third_identity_winding {γ : ℝ → ℂ} {a b : ℝ} {U : Set ℂ} {u : ℂ → ℝ} {w : ℂ}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hU : IsOpen U) (htrace : γ '' uIcc a b ⊆ U)
    (hu : ContDiffOn ℝ 2 u U)
    (hindex : ∀ z ∉ U, Contour.windingNumber γ a b z = 0)
    (hwU : w ∈ U) (hw_notMem : w ∉ γ '' uIcc a b) :
    IntervalIntegrable (fun t ↦
        normalDerivFlux (fun z ↦ TauCeti.planarNewtonianKernel (z - w)) u γ t -
          normalDerivFlux u (fun z ↦ TauCeti.planarNewtonianKernel (z - w)) γ t) volume a b ∧
      IntegrableOn (fun z ↦ windingWeight γ a b z *
        (TauCeti.planarNewtonianKernel (z - w) * Δ u z)) U ∧
      (Contour.windingNumber γ a b w).re * u w =
        (∫ t in a..b,
          normalDerivFlux (fun z ↦ TauCeti.planarNewtonianKernel (z - w)) u γ t -
            normalDerivFlux u (fun z ↦ TauCeti.planarNewtonianKernel (z - w)) γ t) -
          ∫ z in U, windingWeight γ a b z *
            (TauCeti.planarNewtonianKernel (z - w) * Δ u z) := by
  have hB_congr : ∀ f₁ f₂ g₁ g₂ : ℂ → ℝ,
      EqOn f₁ f₂ (γ '' uIcc a b) → EqOn (planarGrad f₁) (planarGrad f₂) (γ '' uIcc a b) →
      EqOn g₁ g₂ (γ '' uIcc a b) → EqOn (planarGrad g₁) (planarGrad g₂) (γ '' uIcc a b) →
      (∫ t in a..b, normalDerivFlux f₁ g₁ γ t - normalDerivFlux g₁ f₁ γ t) =
        ∫ t in a..b, normalDerivFlux f₂ g₂ γ t - normalDerivFlux g₂ f₂ γ t := by
    intro f₁ f₂ g₁ g₂ hf hgf hg hgg
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have hm : γ t ∈ γ '' uIcc a b := ⟨t, ht, rfl⟩
    simp only [normalDerivFlux_apply, hf hm, hgf hm, hg hm, hgg hm]
  obtain ⟨hint_U, hformula⟩ := green_third_identity_of_weight_operator
    (nw := (Contour.windingNumber γ a b w).re)
    (B := fun f g ↦ ∫ t in a..b, normalDerivFlux f g γ t - normalDerivFlux g f γ t)
    hU (isCompact_uIcc.image_of_continuousOn hγ.continuousOn) htrace
    (hγ.hasCompactSupport_windingWeight hclosed)
    (hγ.tsupport_windingWeight_subset hclosed htrace hindex)
    (fun z hz ↦ by
      rw [windingWeight_eq_of_notMem (fun h ↦ hz (htrace h)), hindex z hz, Complex.zero_re])
    hu hwU hw_notMem hB_congr
    (fun f g hf hg ↦ ⟨(green_second_identity_global hab hγ hclosed hf hg).2.1,
      (green_second_identity_global hab hγ hclosed hf hg).2.2⟩)
    (fun δ hδ hcball z hz ↦ by
      have hconn : z ∈ connectedComponentIn ((γ '' uIcc a b)ᶜ) w :=
        (convex_closedBall w δ).isPreconnected.subset_connectedComponentIn
          (mem_closedBall_self hδ.le) hcball hz
      rw [windingWeight_eq_of_notMem (hcball hz),
        hγ.windingNumber_eq_of_mem_connectedComponentIn hclosed hconn])
  exact ⟨intervalIntegrable_normalDerivFlux_sub_kernel hγ hU htrace hu hw_notMem,
    hint_U, hformula⟩

/-- **Jordan-domain planar Green's third identity** for a simple closed absolutely continuous curve
`γ` (`a < b`) with `filledHull (γ '' uIcc a b) ⊆ U`, at `w ∈ filledHull (γ '' uIcc a b) \ trace`. -/
theorem green_third_identity_jordan {γ : ℝ → ℂ} {a b : ℝ} {U : Set ℂ} {u : ℂ → ℝ} {w : ℂ}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hinj : InjOn γ (Ico a b)) (hU : IsOpen U) (hregion : filledHull (γ '' uIcc a b) ⊆ U)
    (hu : ContDiffOn ℝ 2 u U)
    (hw : w ∈ filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)) :
    IntervalIntegrable (fun t ↦
        normalDerivFlux (fun z ↦ TauCeti.planarNewtonianKernel (z - w)) u γ t -
          normalDerivFlux u (fun z ↦ TauCeti.planarNewtonianKernel (z - w)) γ t) volume a b ∧
      IntegrableOn (fun z ↦ TauCeti.planarNewtonianKernel (z - w) * Δ u z)
        (filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)) ∧
      u w = (Contour.jordanSign γ a b : ℝ) *
          (∫ t in a..b,
            normalDerivFlux (fun z ↦ TauCeti.planarNewtonianKernel (z - w)) u γ t -
              normalDerivFlux u (fun z ↦ TauCeti.planarNewtonianKernel (z - w)) γ t) -
          ∫ z in filledHull (γ '' uIcc a b) \ (γ '' uIcc a b),
            TauCeti.planarNewtonianKernel (z - w) * Δ u z := by
  let D := filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)
  let σ : ℝ := Contour.jordanSign γ a b
  let F : ℂ → ℝ := fun z ↦ TauCeti.planarNewtonianKernel (z - w) * Δ u z
  have hD : MeasurableSet D :=
    (IsClosed.isOpen_filledHull_sdiff
      (isCompact_uIcc.image_of_continuousOn hγ.continuousOn).isClosed).measurableSet
  have hDU : D ⊆ U := sdiff_subset.trans hregion
  have hzero (z) (hz : z ∉ U) : Contour.windingNumber γ a b z = 0 :=
    hγ.windingNumber_eq_zero_of_notMem_filledHull hclosed (mt (hregion ·) hz)
  have h := green_third_identity_winding hab hγ hclosed hU
    (subset_filledHull.trans hregion) hu hzero (hDU hw) hw.2
  have hw_wind : (Contour.windingNumber γ a b w).re = σ := by
    rw [hγ.windingNumber_eq_jordanSign_of_mem_filledHull_sdiff hab hclosed hinj hw,
      Complex.intCast_re]
  have hw_weight : (fun z ↦ windingWeight γ a b z * F z) = D.indicator (fun z ↦ σ * F z) := by
    rw [hγ.windingWeight_eq_indicator_jordanSign hab hclosed hinj]
    ext z; by_cases hz : z ∈ D <;> simp [D, σ, F, hz]
  have hintσ : IntegrableOn (fun z ↦ σ * F z) D :=
    (h.2.1.mono_set hDU).congr_fun (fun z hz ↦ by rw [hw_weight, indicator_of_mem hz]) hD
  have hσsq : σ * σ = 1 := by
    rcases hγ.jordanSign_eq_one_or_neg_one hab hclosed hinj with hσ | hσ <;> simp [σ, hσ]
  have hint : IntegrableOn F D := by
    simpa only [IntegrableOn, ← mul_assoc, hσsq, one_mul] using Integrable.const_mul hintσ σ
  refine ⟨h.1, hint, ?_⟩
  have hform := h.2.2
  rw [hw_wind, hw_weight, setIntegral_indicator hD, inter_eq_right.mpr hDU,
    integral_const_mul] at hform
  calc
    u w = (σ * σ) * u w := by rw [hσsq, one_mul]
    _ = σ * (σ * u w) := by ring
    _ = σ * ((∫ t in a..b, normalDerivFlux (fun z ↦ TauCeti.planarNewtonianKernel (z - w)) u γ t -
            normalDerivFlux u (fun z ↦ TauCeti.planarNewtonianKernel (z - w)) γ t) -
          σ * ∫ z in D, F z) := by rw [hform]
    _ = σ * (∫ t in a..b, normalDerivFlux (fun z ↦ TauCeti.planarNewtonianKernel (z - w)) u γ t -
            normalDerivFlux u (fun z ↦ TauCeti.planarNewtonianKernel (z - w)) γ t) -
          (σ * σ) * ∫ z in D, F z := by ring
    _ = σ * (∫ t in a..b, normalDerivFlux (fun z ↦ TauCeti.planarNewtonianKernel (z - w)) u γ t -
            normalDerivFlux u (fun z ↦ TauCeti.planarNewtonianKernel (z - w)) γ t) -
          ∫ z in D, F z := by rw [hσsq, one_mul]

end Green

/-- **Planar Green's third identity for null-homologous contour cycles** in an open domain `U`,
at `w ∈ U \ C.trace`. -/
theorem Contour.Cycle.green_third_identity (C : Contour.Cycle) {U : Set ℂ}
    {u : ℂ → ℝ} {w : ℂ} (hU : IsOpen U) (htrace : Contour.Cycle.IsIn C U)
    (hu : ContDiffOn ℝ 2 u U) (hindex : Contour.Cycle.IsNullHomologous C U)
    (hwU : w ∈ U) (hw_trace : w ∉ C.trace) :
    (∀ γ ∈ FreeAddCommGroup.support C,
      IntervalIntegrable (fun t ↦
        Green.normalDerivFlux (fun z ↦ TauCeti.planarNewtonianKernel (z - w)) u γ t -
          Green.normalDerivFlux u (fun z ↦ TauCeti.planarNewtonianKernel (z - w)) γ t)
        volume γ.a γ.b) ∧
      IntegrableOn (fun z ↦ C.windingWeight z *
        (TauCeti.planarNewtonianKernel (z - w) * Δ u z)) U ∧
      (C.windingNumber w).re * u w =
        (∑ γ ∈ FreeAddCommGroup.support C, (FreeAddCommGroup.coeff γ C : ℝ) *
          ∫ t in γ.a..γ.b,
            Green.normalDerivFlux (fun z ↦ TauCeti.planarNewtonianKernel (z - w)) u γ t -
              Green.normalDerivFlux u (fun z ↦ TauCeti.planarNewtonianKernel (z - w)) γ t) -
          ∫ z in U, C.windingWeight z *
            (TauCeti.planarNewtonianKernel (z - w) * Δ u z) := by
  have htsuppU : tsupport C.windingWeight ⊆ U := fun z hz ↦ by
    by_contra hzU
    have hz_tr : z ∉ C.trace := fun h ↦ hzU (Contour.Cycle.isIn_iff.mp htrace h)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp C.isCompact_trace.isClosed.isOpen_compl z hz_tr
    have hev : C.windingWeight =ᶠ[𝓝 z] 0 := by
      filter_upwards [ball_mem_nhds z hr] with y hy
      have hconn : y ∈ connectedComponentIn (C.trace)ᶜ z :=
        (convex_ball z r).isPreconnected.subset_connectedComponentIn (mem_ball_self hr) hball hy
      rw [C.windingWeight_eq_of_notMem (hball hy),
        Contour.Cycle.windingNumber_eq_of_mem_connectedComponentIn hconn,
        Contour.Cycle.isNullHomologous_iff.mp hindex z hzU, Complex.zero_re]
      rfl
    exact (notMem_tsupport_iff_eventuallyEq.mpr hev) hz
  let B : (ℂ → ℝ) → (ℂ → ℝ) → ℝ := fun f g ↦
    ∑ γ ∈ FreeAddCommGroup.support C, (FreeAddCommGroup.coeff γ C : ℝ) *
      ∫ t in γ.a..γ.b, Green.normalDerivFlux f g γ t - Green.normalDerivFlux g f γ t
  have hB_congr : ∀ f₁ f₂ g₁ g₂ : ℂ → ℝ,
      EqOn f₁ f₂ C.trace → EqOn (Green.planarGrad f₁) (Green.planarGrad f₂) C.trace →
      EqOn g₁ g₂ C.trace → EqOn (Green.planarGrad g₁) (Green.planarGrad g₂) C.trace →
      B f₁ g₁ = B f₂ g₂ := by
    intro f₁ f₂ g₁ g₂ hf hgf hg hgg
    refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    refine congrArg _ (intervalIntegral.integral_congr fun t ht ↦ ?_)
    have hm : γ t ∈ C.trace := Contour.Cycle.mem_trace_iff.mpr ⟨γ, hγ, t, ht, rfl⟩
    simp only [Green.normalDerivFlux_apply, hf hm, hgf hm, hg hm, hgg hm]
  obtain ⟨hint_U, hformula⟩ := Green.green_third_identity_of_weight_operator
    (nw := (C.windingNumber w).re) (B := B)
    hU C.isCompact_trace (Contour.Cycle.isIn_iff.mp htrace)
    C.hasCompactSupport_windingWeight htsuppU
    (fun z hz ↦ by rw [← C.indicator_windingWeight_eq_self hindex, indicator_of_notMem hz])
    hu hwU hw_trace hB_congr
    (fun f g hf hg ↦ by
      have hg2 := PaperLib.Contour.Cycle.green_second_identity C isOpen_univ
        (Contour.Cycle.isIn_iff.mpr (subset_univ _))
        hf.contDiffOn hg.contDiffOn (Contour.Cycle.isNullHomologous_univ C)
      exact ⟨by simpa only [IntegrableOn, Measure.restrict_univ] using hg2.2.1,
        by simpa only [setIntegral_univ] using hg2.2.2⟩)
    (fun δ hδ hcball z hz ↦ by
      have hconn : z ∈ connectedComponentIn (C.trace)ᶜ w :=
        (convex_closedBall w δ).isPreconnected.subset_connectedComponentIn
          (mem_closedBall_self hδ.le) hcball hz
      rw [C.windingWeight_eq_of_notMem (hcball hz),
        Contour.Cycle.windingNumber_eq_of_mem_connectedComponentIn hconn])
  have htr_sub : ∀ γ ∈ FreeAddCommGroup.support C, γ '' uIcc γ.a γ.b ⊆ U := fun γ hγ z hz ↦
    (Contour.Cycle.isIn_iff.mp htrace) (Contour.Cycle.mem_trace_iff.mpr ⟨γ, hγ, hz⟩)
  have htr_avoid : ∀ γ ∈ FreeAddCommGroup.support C, w ∉ γ '' uIcc γ.a γ.b := fun γ hγ hm ↦
    hw_trace (Contour.Cycle.mem_trace_iff.mpr ⟨γ, hγ, hm⟩)
  refine ⟨fun γ hγ ↦ Green.intervalIntegrable_normalDerivFlux_sub_kernel
      γ.absolutelyContinuousOnInterval hU (htr_sub γ hγ) hu (htr_avoid γ hγ),
    hint_U, hformula⟩

/-- **Boundary-layer representation of harmonic functions for null-homologous contour cycles**:
when `u` is harmonic on `U`, the area term in Green's third identity vanishes. -/
theorem Contour.Cycle.green_third_identity_harmonic (C : Contour.Cycle)
    {U : Set ℂ} {u : ℂ → ℝ} {w : ℂ} (hU : IsOpen U) (htrace : Contour.Cycle.IsIn C U)
    (hu : HarmonicOnNhd u U) (hindex : Contour.Cycle.IsNullHomologous C U)
    (hwU : w ∈ U) (hw_trace : w ∉ C.trace) :
    (∀ γ ∈ FreeAddCommGroup.support C,
      IntervalIntegrable (fun t ↦
        Green.normalDerivFlux (fun z ↦ TauCeti.planarNewtonianKernel (z - w)) u γ t -
          Green.normalDerivFlux u (fun z ↦ TauCeti.planarNewtonianKernel (z - w)) γ t)
        volume γ.a γ.b) ∧
      (C.windingNumber w).re * u w =
        ∑ γ ∈ FreeAddCommGroup.support C, (FreeAddCommGroup.coeff γ C : ℝ) *
          ∫ t in γ.a..γ.b,
            Green.normalDerivFlux (fun z ↦ TauCeti.planarNewtonianKernel (z - w)) u γ t -
              Green.normalDerivFlux u (fun z ↦ TauCeti.planarNewtonianKernel (z - w)) γ t := by
  have h := PaperLib.Contour.Cycle.green_third_identity C hU htrace hu.contDiffOn
    hindex hwU hw_trace
  have hzero : (∫ z in U, C.windingWeight z *
      (TauCeti.planarNewtonianKernel (z - w) * Δ u z)) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ by
      simp [(hu z hz).2.self_of_nhds]
  refine ⟨h.1, ?_⟩
  rw [h.2.2, hzero, sub_zero]

/-- **Exterior vanishing of the Green third-identity boundary integral for harmonic functions**:
whenever `u` is harmonic on `U` and `w ∉ C.trace` has `C.windingNumber w = 0` (whether `w ∈ U`
in an interior hole or `w ∉ U`), the cycle boundary potential integral vanishes. -/
theorem Contour.Cycle.green_third_identity_harmonic_of_windingNumber_eq_zero
    (C : Contour.Cycle) {U : Set ℂ} {u : ℂ → ℝ} {w : ℂ} (hU : IsOpen U)
    (htrace : Contour.Cycle.IsIn C U) (hu : HarmonicOnNhd u U)
    (hindex : Contour.Cycle.IsNullHomologous C U)
    (hw_trace : w ∉ C.trace) (hwind : C.windingNumber w = 0) :
    (∑ γ ∈ FreeAddCommGroup.support C, (FreeAddCommGroup.coeff γ C : ℝ) *
      ∫ t in γ.a..γ.b,
        Green.normalDerivFlux (fun z ↦ TauCeti.planarNewtonianKernel (z - w)) u γ t -
          Green.normalDerivFlux u (fun z ↦ TauCeti.planarNewtonianKernel (z - w)) γ t) = 0 := by
  by_cases hwU : w ∈ U
  · have h := (PaperLib.Contour.Cycle.green_third_identity_harmonic C hU htrace hu hindex
      hwU hw_trace).2
    rw [hwind, Complex.zero_re, zero_mul] at h
    exact h.symm
  · have hGw_harm : HarmonicOnNhd (fun z ↦ TauCeti.planarNewtonianKernel (z - w)) U :=
      (TauCeti.harmonicOnNhd_planarNewtonianKernel_sub w).mono fun z hz hzw ↦
        hwU (hzw ▸ hz)
    have h2 := PaperLib.Contour.Cycle.green_second_identity C hU htrace
      hGw_harm.contDiffOn hu.contDiffOn hindex
    rw [h2.2.2]
    exact setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ by
      simp [(hu z hz).2.self_of_nhds, (hGw_harm z hz).2.self_of_nhds]

namespace Green

/-- **Punctured-plane logarithmic flux witness**: the outward normal flux of `G_w` across every
positively oriented circle `circleMap w R` (`0 < R`) equals `-1 ≠ 0`, showing that pole avoidance
(`Ind = 0` outside the harmonic domain) is essential in harmonic normal-flux conservation. -/
theorem integral_normalDerivFlux_planarNewtonianKernel_circleMap (w : ℂ) {R : ℝ} (hR : 0 < R) :
    (∫ t in (0 : ℝ)..(2 * Real.pi),
      normalDerivFlux 1 (fun z ↦ TauCeti.planarNewtonianKernel (z - w)) (circleMap w R) t) = -1 ∧
      (-1 : ℝ) ≠ 0 := by
  have heq (t : ℝ) :
      normalDerivFlux 1 (fun z ↦ TauCeti.planarNewtonianKernel (z - w)) (circleMap w R) t =
        -(2 * Real.pi)⁻¹ := by
    have htan : -Complex.I * deriv (circleMap w R) t = circleMap w R t - w := by
      rw [deriv_circleMap, circleMap_sub_center]
      calc
        -Complex.I * (circleMap 0 R t * Complex.I) =
            -(Complex.I * Complex.I) * circleMap 0 R t := by ring
        _ = circleMap 0 R t := by rw [Complex.I_mul_I, neg_neg, one_mul]
    have hne : circleMap w R t ≠ w := by
      intro he
      have hn : ‖circleMap w R t - w‖ = R := by
        rw [circleMap_sub_center, norm_circleMap_zero, abs_of_pos hR]
      rw [he, sub_self, norm_zero] at hn
      exact hR.ne hn
    rw [normalDerivFlux_eq_mul_fderiv, Pi.one_apply, one_mul, htan,
      TauCeti.fderiv_planarNewtonianKernel_sub_self hne]
  simp_rw [heq]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  refine ⟨by field_simp, by norm_num⟩

/-- Positively oriented annular boundary `1`-cycle: outer positive circle of radius `r₂` minus
inner positive circle of radius `r₁`, centered at `z₀`. -/
def annulusCycle (z₀ : ℂ) (r₁ r₂ : ℝ) (_hr₁ : 0 < r₁) (_hr₂ : 0 < r₂) : Contour.Cycle :=
  Contour.circleCycle z₀ r₂ - Contour.circleCycle z₀ r₁

/-- Defining formula for `annulusCycle`. -/
theorem annulusCycle_def (z₀ : ℂ) (r₁ r₂ : ℝ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    annulusCycle z₀ r₁ r₂ hr₁ hr₂ =
      Contour.circleCycle z₀ r₂ - Contour.circleCycle z₀ r₁ := by rfl

/-- The geometric trace of `annulusCycle z₀ r₁ r₂` lies in `sphere z₀ r₂ ∪ sphere z₀ r₁`. -/
theorem trace_annulusCycle_subset (z₀ : ℂ) (r₁ r₂ : ℝ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    (annulusCycle z₀ r₁ r₂ hr₁ hr₂).trace ⊆ sphere z₀ r₂ ∪ sphere z₀ r₁ := by
  rw [annulusCycle_def, sub_eq_add_neg]
  refine (Contour.Cycle.trace_add_subset _ _).trans ?_
  rw [Contour.Cycle.trace_neg, Contour.Cycle.trace_circleCycle,
    Contour.Cycle.trace_circleCycle, abs_of_pos hr₂, abs_of_pos hr₁]

/-- Inside the open annulus `r₁ < ‖w - z₀‖ < r₂`, `annulusCycle` has winding number `1`. -/
theorem windingNumber_annulusCycle_eq_one {z₀ w : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hw₁ : r₁ < ‖w - z₀‖) (hw₂ : ‖w - z₀‖ < r₂) :
    Contour.Cycle.windingNumber w (annulusCycle z₀ r₁ r₂ hr₁ hr₂) = 1 := by
  rw [annulusCycle_def, map_sub,
    Contour.Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (by simpa [dist_eq_norm] using hw₂),
    Contour.Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hr₁.le
      (by simpa [dist_eq_norm] using hw₁), sub_zero]

/-- Outside the closed annulus (`‖w - z₀‖ < r₁` or `r₂ < ‖w - z₀‖`, with `r₁ ≤ r₂`),
`annulusCycle` has winding number `0`. -/
theorem windingNumber_annulusCycle_eq_zero {z₀ w : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hr₁₂ : r₁ ≤ r₂) (hw : ‖w - z₀‖ < r₁ ∨ r₂ < ‖w - z₀‖) :
    Contour.Cycle.windingNumber w (annulusCycle z₀ r₁ r₂ hr₁ hr₂) = 0 := by
  rw [annulusCycle_def, map_sub]
  rcases hw with hlt | hgt
  · rw [Contour.Cycle.windingNumber_circleCycle_eq_one_of_dist_lt
        (by simpa [dist_eq_norm] using hlt.trans_le hr₁₂),
      Contour.Cycle.windingNumber_circleCycle_eq_one_of_dist_lt
        (by simpa [dist_eq_norm] using hlt), sub_self]
  · rw [Contour.Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hr₂.le
        (by simpa [dist_eq_norm] using hgt),
      Contour.Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hr₁.le
        (by simpa [dist_eq_norm] using hr₁₂.trans_lt hgt), sub_self]

/-- An open set `U` containing the closed annulus `{z | r₁ ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ r₂}`
contains the trace of `annulusCycle`, and `annulusCycle` is null-homologous in `U`. -/
theorem annulusCycle_isIn_and_isNullHomologous {z₀ : ℂ} {r₁ r₂ : ℝ} {U : Set ℂ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₁₂ : r₁ ≤ r₂)
    (hsub : ∀ z, r₁ ≤ ‖z - z₀‖ → ‖z - z₀‖ ≤ r₂ → z ∈ U) :
    (annulusCycle z₀ r₁ r₂ hr₁ hr₂).IsIn U ∧
      (annulusCycle z₀ r₁ r₂ hr₁ hr₂).IsNullHomologous U := by
  refine ⟨Contour.Cycle.isIn_iff.mpr ((trace_annulusCycle_subset z₀ r₁ r₂ hr₁ hr₂).trans ?_),
    Contour.Cycle.isNullHomologous_iff.mpr fun z hz ↦ ?_⟩
  · rintro z (hz₂ | hz₁)
    · have hn : ‖z - z₀‖ = r₂ := by simpa only [mem_sphere, dist_eq_norm] using hz₂
      exact hsub z (hn ▸ hr₁₂) hn.le
    · have hn : ‖z - z₀‖ = r₁ := by simpa only [mem_sphere, dist_eq_norm] using hz₁
      exact hsub z hn.symm.le (hn ▸ hr₁₂)
  · have hout : ‖z - z₀‖ < r₁ ∨ r₂ < ‖z - z₀‖ := by
      by_contra h
      push Not at h
      exact hz (hsub z h.1 h.2)
    exact windingNumber_annulusCycle_eq_zero hr₁ hr₂ hr₁₂ hout

/-- **Green's third identity on an annulus** for a harmonic function `u` on an open neighborhood
`U` of the closed annulus `{z | r₁ ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ r₂}` (`0 < r₁ < r₂`). -/
theorem annulusCycle_green_third_identity_harmonic
    {z₀ w : ℂ} {r₁ r₂ : ℝ} {U : Set ℂ} {u : ℂ → ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₁₂ : r₁ < r₂) (hU : IsOpen U)
    (hsub : ∀ z, r₁ ≤ ‖z - z₀‖ → ‖z - z₀‖ ≤ r₂ → z ∈ U)
    (hu : HarmonicOnNhd u U)
    (hw₁ : r₁ < ‖w - z₀‖) (hw₂ : ‖w - z₀‖ < r₂) :
    u w =
      (∫ t in (0 : ℝ)..(2 * Real.pi),
        normalDerivFlux (fun z ↦ TauCeti.planarNewtonianKernel (z - w)) u (circleMap z₀ r₂) t -
          normalDerivFlux u (fun z ↦ TauCeti.planarNewtonianKernel (z - w)) (circleMap z₀ r₂) t) -
      (∫ t in (0 : ℝ)..(2 * Real.pi),
        normalDerivFlux (fun z ↦ TauCeti.planarNewtonianKernel (z - w)) u (circleMap z₀ r₁) t -
          normalDerivFlux u (fun z ↦ TauCeti.planarNewtonianKernel (z - w))
            (circleMap z₀ r₁) t) := by
  let C := annulusCycle z₀ r₁ r₂ hr₁ hr₂
  obtain ⟨htr, hnull⟩ := annulusCycle_isIn_and_isNullHomologous hr₁ hr₂ hr₁₂.le hsub
  have hwU : w ∈ U := hsub w hw₁.le hw₂.le
  have hw_tr : w ∉ C.trace := fun hm ↦ by
    rcases trace_annulusCycle_subset z₀ r₁ r₂ hr₁ hr₂ hm with h2 | h1
    · have hn : ‖w - z₀‖ = r₂ := by simpa only [mem_sphere, dist_eq_norm] using h2
      exact hw₂.ne hn
    · have hn : ‖w - z₀‖ = r₁ := by simpa only [mem_sphere, dist_eq_norm] using h1
      exact hw₁.ne' hn
  have h3 := (PaperLib.Contour.Cycle.green_third_identity_harmonic C hU htr hu hnull hwU hw_tr).2
  rw [windingNumber_annulusCycle_eq_one hr₁ hr₂ hw₁ hw₂, Complex.one_re, one_mul] at h3
  let Gw : ℂ → ℝ := fun z ↦ TauCeti.planarNewtonianKernel (z - w)
  let L : Contour.Cycle →+ ℝ :=
    FreeAddCommGroup.lift fun γ : Contour.AbsolutelyContinuousClosedCurve ↦
      ∫ t in γ.a..γ.b, normalDerivFlux Gw u γ t - normalDerivFlux u Gw γ t
  have hL_sum : L C = ∑ γ ∈ FreeAddCommGroup.support C, (FreeAddCommGroup.coeff γ C : ℝ) *
      ∫ t in γ.a..γ.b, normalDerivFlux Gw u γ t - normalDerivFlux u Gw γ t := by
    conv_lhs => rw [FreeAddCommGroup.eq_sum_support_coeff_smul_of C]
    simp only [map_sum, map_zsmul, L, FreeAddCommGroup.lift_apply_of, zsmul_eq_mul]
  have hL_circle (r : ℝ) :
      L (Contour.circleCycle z₀ r) =
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          normalDerivFlux Gw u (circleMap z₀ r) t - normalDerivFlux u Gw (circleMap z₀ r) t := by
    simp only [L, Contour.circleCycle_def, FreeAddCommGroup.lift_apply_of,
      Contour.circleCurve_a, Contour.circleCurve_b]
    refine intervalIntegral.integral_congr_uIoo fun t ht ↦ ?_
    have heq : EqOn (Contour.circleCurve z₀ r) (circleMap z₀ r) (uIoo 0 (2 * Real.pi)) :=
      fun s hs ↦ Contour.circleCurve_apply (uIoo_subset_uIcc_self hs)
    have hval : Contour.circleCurve z₀ r t = circleMap z₀ r t := heq ht
    have hder : deriv (Contour.circleCurve z₀ r) t = deriv (circleMap z₀ r) t :=
      heq.deriv isOpen_Ioo ht
    simp only [normalDerivFlux_apply, hval, hder]
  rw [h3, ← hL_sum]
  change L (Contour.circleCycle z₀ r₂ - Contour.circleCycle z₀ r₁) = _
  rw [map_sub, hL_circle r₂, hL_circle r₁]

/-- Non-vacuity witness on a non-simply-connected punctured domain `{z₀}ᶜ`: `G_{z₀}` is harmonic
on `{z₀}ᶜ`, yet `annulusCycle_green_third_identity_harmonic` recovers `G_{z₀}(w)` on every
annulus `r₁ < ‖w - z₀‖ < r₂` (`0 < r₁ < r₂`). -/
theorem annulusCycle_green_third_identity_planarNewtonianKernel
    {z₀ w : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₁₂ : r₁ < r₂)
    (hw₁ : r₁ < ‖w - z₀‖) (hw₂ : ‖w - z₀‖ < r₂) :
    TauCeti.planarNewtonianKernel (w - z₀) =
      (∫ t in (0 : ℝ)..(2 * Real.pi),
        normalDerivFlux (fun z ↦ TauCeti.planarNewtonianKernel (z - w))
          (fun z ↦ TauCeti.planarNewtonianKernel (z - z₀)) (circleMap z₀ r₂) t -
        normalDerivFlux (fun z ↦ TauCeti.planarNewtonianKernel (z - z₀))
          (fun z ↦ TauCeti.planarNewtonianKernel (z - w)) (circleMap z₀ r₂) t) -
      (∫ t in (0 : ℝ)..(2 * Real.pi),
        normalDerivFlux (fun z ↦ TauCeti.planarNewtonianKernel (z - w))
          (fun z ↦ TauCeti.planarNewtonianKernel (z - z₀)) (circleMap z₀ r₁) t -
        normalDerivFlux (fun z ↦ TauCeti.planarNewtonianKernel (z - z₀))
          (fun z ↦ TauCeti.planarNewtonianKernel (z - w)) (circleMap z₀ r₁) t) :=
  annulusCycle_green_third_identity_harmonic hr₁ hr₂ hr₁₂ isClosed_singleton.isOpen_compl
    (fun z hz₁ _ hzz₀ ↦ by
      rw [hzz₀, sub_self, norm_zero] at hz₁
      linarith)
    (TauCeti.harmonicOnNhd_planarNewtonianKernel_sub z₀) hw₁ hw₂

end Green

end GreenThirdIdentity

end PaperLib
