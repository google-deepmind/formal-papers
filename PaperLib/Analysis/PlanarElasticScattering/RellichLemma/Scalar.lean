module

public import PaperLib.Analysis.PlanarElasticScattering.LameOperator.Differential
public import PaperLib.Analysis.PlanarElasticScattering.RellichLemma.BesselODE
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Scalar 2D Helmholtz Rellich Lemma and Entire Sommerfeld Uniqueness

Unconditional proofs under standard Lean axioms of the 2D planar scalar Helmholtz Rellich lemma
and entire
Sommerfeld-radiating uniqueness, built on polar coordinates and angular Fourier modes:
1. Polar coordinate map (`Elasticity.polarPt`), angular Fourier modes (`Elasticity.angularMode`),
   scalar radial derivative (`Elasticity.radialDerivScalar`), polar Laplacian identity
   (`Elasticity.polar_laplacian_eq`), modal Bessel reduction (`Elasticity.angularMode_besselODE`),
   and Fourier zero-mode uniqueness (`Elasticity.eq_zero_of_angularMode_eq_zero`);
2. 2D exterior scalar Helmholtz Rellich uniqueness
   (`Elasticity.eq_zero_exterior_of_helmholtz_of_sqrt_tendsto_zero`) and entire Sommerfeld
   uniqueness (`Elasticity.eq_zero_of_entire_helmholtz_of_sommerfeld`);
3. Non-vacuity and sharpness witnesses (`Elasticity.helmholtz_sommerfeld_zero_witness`,
   `Elasticity.planeWave_helmholtz_nondecay_witness`,
   `Elasticity.harmonic_decay_nonzero_witness`).

## Main declarations

- `Elasticity.polarPt`, `Elasticity.angularMode`, `Elasticity.radialDerivScalar`,
  `Elasticity.polar_laplacian_eq`, `Elasticity.contDiffOn_angularMode`,
  `Elasticity.hasDerivAt_angularMode`, `Elasticity.angularMode_besselODE`,
  `Elasticity.eq_zero_of_angularMode_eq_zero`: polar coordinates, angular Fourier modes, and
  modal Bessel reduction.
- `Elasticity.eq_zero_exterior_of_helmholtz_of_sqrt_tendsto_zero`,
  `Elasticity.eq_zero_of_entire_helmholtz_of_sommerfeld`: 2D exterior scalar Rellich uniqueness
  and entire Sommerfeld uniqueness.
- `Elasticity.helmholtz_sommerfeld_zero_witness`,
  `Elasticity.planeWave_helmholtz_nondecay_witness`,
  `Elasticity.harmonic_decay_nonzero_witness`: non-vacuity and sharpness witnesses.
-/

@[expose] public section

namespace Elasticity

open Filter MeasureTheory Set
open scoped ContDiff Topology Real

/-! ### Polar Coordinates, Angular Fourier Modes, and Polar Laplacian -/

section PolarModes

/-- Polar coordinate point `polarPt r θ = (r cos θ, r sin θ) ∈ EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def polarPt (r θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planarRealVecMk (r * Real.cos θ) (r * Real.sin θ)

/-- Definitional unfolding of `polarPt`. -/
lemma polarPt_def (r θ : ℝ) :
    polarPt r θ = planarRealVecMk (r * Real.cos θ) (r * Real.sin θ) := rfl

/-- Zeroth coordinate of `polarPt r θ`. -/
@[simp, grind =] lemma polarPt_zero_apply (r θ : ℝ) : polarPt r θ 0 = r * Real.cos θ := rfl

/-- First coordinate of `polarPt r θ`. -/
@[simp, grind =] lemma polarPt_one_apply (r θ : ℝ) : polarPt r θ 1 = r * Real.sin θ := rfl

/-- At radius `0`, `polarPt 0 θ = 0`. -/
@[simp, grind =] lemma polarPt_zero_radius (θ : ℝ) : polarPt 0 θ = 0 :=
  euclideanRealFinTwo_ext (by simp) (by simp)

/-- Expansion of `polarPt r θ` in the standard planar basis. -/
lemma polarPt_eq_smul (r θ : ℝ) :
    polarPt r θ = (r * Real.cos θ) • planarBasis 0 + (r * Real.sin θ) • planarBasis 1 :=
  euclideanRealFinTwo_ext (by simp) (by simp)

/-- Squared Euclidean norm `‖polarPt r θ‖² = r²`. -/
@[simp, grind =] lemma norm_sq_polarPt (r θ : ℝ) : ‖polarPt r θ‖ ^ 2 = r ^ 2 := by
  rw [polarPt_def, norm_sq_planarRealVecMk]
  calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
      = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- Euclidean norm of `polarPt r θ` for `r ≥ 0`. -/
lemma norm_polarPt {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖polarPt r θ‖ = r := by
  nlinarith [norm_sq_polarPt r θ, norm_nonneg (polarPt r θ)]

/-- `2π`-periodicity of `polarPt r θ` in the angle `θ`. -/
lemma polarPt_add_two_pi (r θ : ℝ) : polarPt r (θ + 2 * π) = polarPt r θ :=
  euclideanRealFinTwo_ext (by simp [Real.cos_add_two_pi]) (by simp [Real.sin_add_two_pi])

/-- Every point `x ∈ EuclideanSpace ℝ (Fin 2)` admits a polar representation `polarPt ‖x‖ θ = x`. -/
lemma exists_polarPt (x : EuclideanSpace ℝ (Fin 2)) : ∃ θ : ℝ, polarPt ‖x‖ θ = x := by
  by_cases hx : x = 0
  · exact ⟨0, by subst hx; simp⟩
  · let z : ℂ := ⟨x 0, x 1⟩
    have hnz : ‖z‖ = ‖x‖ := by
      have hsq : ‖z‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        ring
      nlinarith [norm_nonneg z, norm_nonneg x]
    have hz0 : z ≠ 0 := fun h0 ↦ hx (norm_eq_zero.mp (by rw [← hnz, h0, norm_zero]))
    have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    refine ⟨z.arg, euclideanRealFinTwo_ext ?_ ?_⟩
    · simp only [polarPt_zero_apply, Complex.cos_arg hz0, hnz]; field_simp [hxn]; rfl
    · simp only [polarPt_one_apply, Complex.sin_arg, hnz]; field_simp [hxn]; rfl

/-- Smoothness of `(r, θ) ↦ polarPt r θ` on `ℝ × ℝ`. -/
lemma contDiff_polarPt {m : ℕ∞ω} : ContDiff ℝ m (fun p : ℝ × ℝ ↦ polarPt p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ polarPt p.1 p.2) =
      fun p : ℝ × ℝ ↦ (p.1 * Real.cos p.2) • planarBasis 0 + (p.1 * Real.sin p.2) • planarBasis 1 :=
    funext fun p ↦ polarPt_eq_smul p.1 p.2
  rw [heq]
  exact ((contDiff_fst.mul (Real.contDiff_cos.comp contDiff_snd)).smul contDiff_const).add
    ((contDiff_fst.mul (Real.contDiff_sin.comp contDiff_snd)).smul contDiff_const)

/-- Continuity of `(r, θ) ↦ polarPt r θ` on `ℝ × ℝ`. -/
lemma continuous_polarPt : Continuous (fun p : ℝ × ℝ ↦ polarPt p.1 p.2) :=
  (contDiff_polarPt (m := 0)).continuous

/-- `n`-th angular Fourier mode `(2π)⁻¹ ∫_0^{2π} v(r cos θ, r sin θ) e^{-i n θ} dθ`. -/
noncomputable def angularMode (v : EuclideanSpace ℝ (Fin 2) → ℂ) (n : ℤ) (r : ℝ) : ℂ :=
  (2 * π : ℂ)⁻¹ *
    ∫ θ in (0 : ℝ)..(2 * π), v (polarPt r θ) * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))

/-- Definitional unfolding of `angularMode`. -/
lemma angularMode_def (v : EuclideanSpace ℝ (Fin 2) → ℂ) (n : ℤ) (r : ℝ) :
    angularMode v n r = (2 * π : ℂ)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * π),
        v (polarPt r θ) * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) := rfl

/-- Every angular Fourier mode of the zero function vanishes. -/
@[simp, grind =] lemma angularMode_zero (n : ℤ) (r : ℝ) : angularMode 0 n r = 0 := by
  simp [angularMode_def]

/-- Radial directional derivative `∂_r v(x) = Df(x)(x / ‖x‖)` of a complex scalar field, set to
`0` at the origin `x = 0`. -/
noncomputable def radialDerivScalar (v : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  if x = 0 then 0 else fderiv ℝ v x (‖x‖⁻¹ • x)

/-- Definitional unfolding of `radialDerivScalar`. -/
lemma radialDerivScalar_def (v : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    radialDerivScalar v x = if x = 0 then 0 else fderiv ℝ v x (‖x‖⁻¹ • x) := rfl

/-- At the origin `x = 0`, `radialDerivScalar v 0 = 0`. -/
@[simp, grind =] lemma radialDerivScalar_zero_pt (v : EuclideanSpace ℝ (Fin 2) → ℂ) :
    radialDerivScalar v 0 = 0 := by simp [radialDerivScalar_def]

/-- Away from the origin (`x ≠ 0`), `radialDerivScalar v x = fderiv ℝ v x (‖x‖⁻¹ • x)`. -/
lemma radialDerivScalar_of_ne_zero (v : EuclideanSpace ℝ (Fin 2) → ℂ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    radialDerivScalar v x = fderiv ℝ v x (‖x‖⁻¹ • x) := by simp [radialDerivScalar_def, hx]

/-- The radial derivative of a constant scalar function vanishes everywhere. -/
@[simp] lemma radialDerivScalar_const (c : ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    radialDerivScalar (fun _ ↦ c) x = 0 := by simp [radialDerivScalar_def]

/-- The radial derivative of the identically zero scalar function vanishes everywhere. -/
@[simp, grind =] lemma radialDerivScalar_zero (x : EuclideanSpace ℝ (Fin 2)) :
    radialDerivScalar 0 x = 0 := by simp [radialDerivScalar_def]

private noncomputable def polarDr (v : EuclideanSpace ℝ (Fin 2) → ℂ) (r θ : ℝ) : ℂ :=
  (Real.cos θ : ℂ) * planarPartial 0 v (polarPt r θ) +
    (Real.sin θ : ℂ) * planarPartial 1 v (polarPt r θ)

private noncomputable def polarDrr (v : EuclideanSpace ℝ (Fin 2) → ℂ) (r θ : ℝ) : ℂ :=
  (Real.cos θ : ℂ) ^ 2 * planarPartial 0 (planarPartial 0 v) (polarPt r θ) +
    2 * (Real.cos θ : ℂ) * (Real.sin θ : ℂ) * planarPartial 0 (planarPartial 1 v) (polarPt r θ) +
    (Real.sin θ : ℂ) ^ 2 * planarPartial 1 (planarPartial 1 v) (polarPt r θ)

private lemma fderiv_apply_eq_planarPartial (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ f x v = (v 0 : ℂ) * planarPartial 0 f x + (v 1 : ℂ) * planarPartial 1 f x := by
  have hv : v = v 0 • planarBasis 0 + v 1 • planarBasis 1 :=
    euclideanRealFinTwo_ext (by simp) (by simp)
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul,
    ← planarPartial_def, ← planarPartial_def]

private lemma hasDerivAt_polarPt_radius (r θ : ℝ) :
    HasDerivAt (fun ρ ↦ polarPt ρ θ) (polarPt 1 θ) r := by
  rw [show (fun ρ ↦ polarPt ρ θ) = fun ρ ↦
      (ρ * Real.cos θ) • planarBasis 0 + (ρ * Real.sin θ) • planarBasis 1 from
    funext fun ρ ↦ polarPt_eq_smul ρ θ]
  convert (((hasDerivAt_id' r).mul_const (Real.cos θ)).smul_const (planarBasis 0)).fun_add
    (((hasDerivAt_id' r).mul_const (Real.sin θ)).smul_const (planarBasis 1)) using 1
  exact euclideanRealFinTwo_ext (by simp) (by simp)

private lemma hasDerivAt_polarPt_angle (r θ : ℝ) :
    HasDerivAt (fun φ ↦ polarPt r φ) (planarRealVecMk (-r * Real.sin θ) (r * Real.cos θ)) θ := by
  rw [show (fun φ ↦ polarPt r φ) = fun φ ↦
      (r * Real.cos φ) • planarBasis 0 + (r * Real.sin φ) • planarBasis 1 from
    funext fun φ ↦ polarPt_eq_smul r φ]
  convert (((Real.hasDerivAt_cos θ).const_mul r).smul_const (planarBasis 0)).fun_add
    (((Real.hasDerivAt_sin θ).const_mul r).smul_const (planarBasis 1)) using 1
  exact euclideanRealFinTwo_ext (by simp) (by simp)

private lemma hasDerivAt_comp_polarPt_radius {f : EuclideanSpace ℝ (Fin 2) → ℂ} {r θ : ℝ}
    (hf : DifferentiableAt ℝ f (polarPt r θ)) :
    HasDerivAt (fun ρ ↦ f (polarPt ρ θ)) (polarDr f r θ) r := by
  have h := hf.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_polarPt_radius r θ)
  rw [fderiv_apply_eq_planarPartial] at h
  exact h.congr_deriv (by simp [polarDr, polarPt_zero_apply, polarPt_one_apply])

private lemma hasDerivAt_comp_polarPt_angle {f : EuclideanSpace ℝ (Fin 2) → ℂ} {r θ : ℝ}
    (hf : DifferentiableAt ℝ f (polarPt r θ)) :
    HasDerivAt (fun φ ↦ f (polarPt r φ))
      (-(r : ℂ) * (Real.sin θ : ℂ) * planarPartial 0 f (polarPt r θ) +
        (r : ℂ) * (Real.cos θ : ℂ) * planarPartial 1 f (polarPt r θ)) θ := by
  have h := hf.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_polarPt_angle r θ)
  rw [fderiv_apply_eq_planarPartial] at h
  exact h.congr_deriv (by simp [planarRealVecMk_zero_apply, planarRealVecMk_one_apply])

/-- On `r > 0`, `deriv (fun ρ ↦ v (polarPt ρ θ)) r` coincides with `radialDerivScalar v`. -/
lemma radialDerivScalar_polarPt {v : EuclideanSpace ℝ (Fin 2) → ℂ} {r θ : ℝ} (hr : 0 < r)
    (hv : DifferentiableAt ℝ v (polarPt r θ)) :
    radialDerivScalar v (polarPt r θ) = deriv (fun ρ ↦ v (polarPt ρ θ)) r := by
  have hne : polarPt r θ ≠ 0 := fun h0 ↦ by
    have := norm_polarPt hr.le θ; rw [h0, norm_zero] at this; linarith
  have hunit : ‖polarPt r θ‖⁻¹ • polarPt r θ = polarPt 1 θ := by
    rw [norm_polarPt hr.le θ]
    exact euclideanRealFinTwo_ext (by simp [inv_mul_cancel_left₀ hr.ne'])
      (by simp [inv_mul_cancel_left₀ hr.ne'])
  rw [radialDerivScalar_of_ne_zero v hne, hunit, fderiv_apply_eq_planarPartial,
    (hasDerivAt_comp_polarPt_radius hv).deriv]
  simp [polarDr]

private lemma hasDerivAt_polarDr_radius {v : EuclideanSpace ℝ (Fin 2) → ℂ} {r θ : ℝ}
    (hv : ContDiffAt ℝ 2 v (polarPt r θ)) :
    HasDerivAt (fun ρ ↦ polarDr v ρ θ) (polarDrr v r θ) r := by
  have h := ((hasDerivAt_comp_polarPt_radius (hv.differentiableAt_planarPartial 0)).const_mul
      (Real.cos θ : ℂ)).fun_add
    ((hasDerivAt_comp_polarPt_radius (hv.differentiableAt_planarPartial 1)).const_mul
      (Real.sin θ : ℂ))
  refine h.congr_deriv ?_
  dsimp only [polarDr, polarDrr]; rw [← hv.planarPartial_comm]; ring

private lemma deriv_radialDeriv_polarPt {v : EuclideanSpace ℝ (Fin 2) → ℂ} {r θ : ℝ}
    (hv : ContDiffAt ℝ 2 v (polarPt r θ)) :
    deriv (fun ρ ↦ deriv (fun ρ' ↦ v (polarPt ρ' θ)) ρ) r = polarDrr v r θ := by
  have hdiff_r : ∀ᶠ ρ in 𝓝 r, DifferentiableAt ℝ v (polarPt ρ θ) :=
    (hasDerivAt_polarPt_radius r θ).continuousAt.eventually
      ((hv.eventually (by norm_num)).mono fun _ hx ↦ hx.differentiableAt (by norm_num))
  have hdr_eq : (fun ρ ↦ deriv (fun ρ' ↦ v (polarPt ρ' θ)) ρ) =ᶠ[𝓝 r] fun ρ ↦ polarDr v ρ θ :=
    hdiff_r.mono fun _ hρ ↦ (hasDerivAt_comp_polarPt_radius hρ).deriv
  rw [hdr_eq.deriv_eq, (hasDerivAt_polarDr_radius hv).deriv]

/-- **Polar Laplacian identity**: at any point `polarPt r θ` where `v` is `C²`,
`r² ∂_r²(v ∘ polarPt) + r ∂_r(v ∘ polarPt) + ∂_θ²(v ∘ polarPt) = r² Δv(polarPt r θ)`. -/
theorem polar_laplacian_eq {v : EuclideanSpace ℝ (Fin 2) → ℂ} {r θ : ℝ}
    (hv : ContDiffAt ℝ 2 v (polarPt r θ)) :
    (r ^ 2 : ℂ) * deriv (fun ρ ↦ deriv (fun ρ' ↦ v (polarPt ρ' θ)) ρ) r +
      (r : ℂ) * deriv (fun ρ ↦ v (polarPt ρ θ)) r +
      deriv (fun φ ↦ deriv (fun φ' ↦ v (polarPt r φ')) φ) θ =
      (r ^ 2 : ℂ) * planarScalarLaplacian v (polarPt r θ) := by
  have hdiff_θ : ∀ᶠ φ in 𝓝 θ, DifferentiableAt ℝ v (polarPt r φ) :=
    (hasDerivAt_polarPt_angle r θ).continuousAt.eventually
      ((hv.eventually (by norm_num)).mono fun _ hx ↦ hx.differentiableAt (by norm_num))
  have hdθ_eq : (fun φ ↦ deriv (fun φ' ↦ v (polarPt r φ')) φ) =ᶠ[𝓝 θ]
      fun φ ↦ -(r : ℂ) * (Real.sin φ : ℂ) * planarPartial 0 v (polarPt r φ) +
        (r : ℂ) * (Real.cos φ : ℂ) * planarPartial 1 v (polarPt r φ) :=
    hdiff_θ.mono fun φ hφ ↦ (hasDerivAt_comp_polarPt_angle hφ).deriv
  have hcosC : HasDerivAt (fun φ : ℝ ↦ (Real.cos φ : ℂ)) (-(Real.sin θ : ℂ)) θ :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ (Real.hasDerivAt_cos θ)).congr_deriv (by simp)
  have hsinC : HasDerivAt (fun φ : ℝ ↦ (Real.sin φ : ℂ)) (Real.cos θ : ℂ) θ :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ (Real.hasDerivAt_sin θ)).congr_deriv (by simp)
  have hθθ : deriv (fun φ ↦ deriv (fun φ' ↦ v (polarPt r φ')) φ) θ =
      -(r : ℂ) * polarDr v r θ +
      (r ^ 2 : ℂ) * ((Real.sin θ : ℂ) ^ 2 * planarPartial 0 (planarPartial 0 v) (polarPt r θ) -
        2 * (Real.cos θ : ℂ) * (Real.sin θ : ℂ) *
          planarPartial 0 (planarPartial 1 v) (polarPt r θ) +
        (Real.cos θ : ℂ) ^ 2 * planarPartial 1 (planarPartial 1 v) (polarPt r θ)) := by
    rw [hdθ_eq.deriv_eq]
    have h1 := ((hsinC.const_mul (-(r : ℂ))).fun_mul
      (hasDerivAt_comp_polarPt_angle (hv.differentiableAt_planarPartial 0)))
    have h2 := ((hcosC.const_mul (r : ℂ)).fun_mul
      (hasDerivAt_comp_polarPt_angle (hv.differentiableAt_planarPartial 1)))
    rw [(h1.fun_add h2).deriv, ← hv.planarPartial_comm]
    dsimp only [polarDr]; ring
  rw [deriv_radialDeriv_polarPt hv, hθθ,
    (hasDerivAt_comp_polarPt_radius (hv.differentiableAt (by norm_num))).deriv,
    planarScalarLaplacian_def]
  have hcs : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  dsimp only [polarDr, polarDrr]
  linear_combination (r ^ 2 : ℂ) * (planarPartial 0 (planarPartial 0 v) (polarPt r θ) +
    planarPartial 1 (planarPartial 1 v) (polarPt r θ)) * hcs

private lemma continuousOn_planarPartials {v : EuclideanSpace ℝ (Fin 2) → ℂ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω) (hv : ContDiffOn ℝ 2 v Ω) :
    (∀ j, ContinuousOn (planarPartial j v) Ω) ∧
    (∀ i j, ContinuousOn (planarPartial i (planarPartial j v)) Ω) := by
  refine ⟨fun j x hx ↦
      ((hv.contDiffAt (hΩ.mem_nhds hx)).differentiableAt_planarPartial j).continuousAt
        |>.continuousWithinAt,
    fun i j x hx ↦ ?_⟩
  have h1 : ContDiffAt ℝ 1 (planarPartial j v) x :=
    (ContinuousLinearMap.apply ℝ ℂ (planarBasis j)).contDiff.contDiffAt.comp x
      ((hv.contDiffAt (hΩ.mem_nhds hx)).fderiv_right (m := 1) (by norm_num))
  exact ((ContinuousLinearMap.apply ℝ ℂ (planarBasis i)).continuous.continuousAt.comp
    (h1.fderiv_right (m := 0) (by norm_num)).continuousAt).continuousWithinAt

private lemma hasDerivAt_intervalIntegral_of_continuousOn_deriv {f f' : ℝ → ℝ → ℂ}
    {r₀ a b : ℝ} {s : Set ℝ} (hs : IsOpen s) (hr₀ : r₀ ∈ s)
    (hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (s ×ˢ uIcc a b))
    (hf' : ContinuousOn (fun p : ℝ × ℝ ↦ f' p.1 p.2) (s ×ˢ uIcc a b))
    (hderiv : ∀ r ∈ s, ∀ θ ∈ uIcc a b, HasDerivAt (fun ρ ↦ f ρ θ) (f' r θ) r) :
    HasDerivAt (fun ρ ↦ ∫ θ in a..b, f ρ θ) (∫ θ in a..b, f' r₀ θ) r₀ := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hs r₀ hr₀
  have hcb : Metric.closedBall r₀ (δ / 2) ⊆ s :=
    (Metric.closedBall_subset_ball (half_lt_self hδ)).trans hball
  obtain ⟨C, hC⟩ :=
    ((isCompact_closedBall r₀ (δ / 2)).prod isCompact_uIcc).exists_bound_of_continuousOn
      (hf'.mono (Set.prod_mono hcb Subset.rfl))
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ ↦ C)
    (Metric.closedBall_mem_nhds r₀ (half_pos hδ)) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
  · filter_upwards [hs.mem_nhds hr₀] with r hr
    exact ((hf.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun θ hθ ↦ ⟨hr, hθ⟩)).aestronglyMeasurable measurableSet_uIcc).mono_set uIoc_subset_uIcc
  · exact (hf.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun θ hθ ↦ ⟨hr₀, hθ⟩)).intervalIntegrable
  · exact ((hf'.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun θ hθ ↦ ⟨hr₀, hθ⟩)).aestronglyMeasurable measurableSet_uIcc).mono_set uIoc_subset_uIcc
  · exact ae_of_all _ fun θ hθ r hr ↦ hC (r, θ) ⟨hr, uIoc_subset_uIcc hθ⟩
  · exact ae_of_all _ fun θ hθ r hr ↦ hderiv r (hcb hr) θ (uIoc_subset_uIcc hθ)

private lemma hasDerivAt_angularIntegral {g g' : ℝ → ℝ → ℂ} {R₀ r : ℝ} (n : ℤ) (hr : R₀ < r)
    (hg : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (Ioi R₀ ×ˢ uIcc 0 (2 * π)))
    (hg' : ContinuousOn (fun p : ℝ × ℝ ↦ g' p.1 p.2) (Ioi R₀ ×ˢ uIcc 0 (2 * π)))
    (hd : ∀ ρ ∈ Ioi R₀, ∀ θ ∈ uIcc (0 : ℝ) (2 * π), HasDerivAt (fun t ↦ g t θ) (g' ρ θ) ρ) :
    HasDerivAt
      (fun ρ ↦ (2 * π : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * π), g ρ θ * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)))
      ((2 * π : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * π), g' r θ * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))) r := by
  have he_c : ContinuousOn (fun p : ℝ × ℝ ↦ Complex.exp (-Complex.I * (n : ℂ) * (p.2 : ℂ)))
      (Ioi R₀ ×ˢ uIcc 0 (2 * π)) :=
    (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))).continuousOn
  exact (hasDerivAt_intervalIntegral_of_continuousOn_deriv isOpen_Ioi hr
    (hg.fun_mul he_c) (hg'.fun_mul he_c)
    (fun ρ hρ θ hθ ↦ (hd ρ hρ θ hθ).mul_const _)).const_mul (2 * π : ℂ)⁻¹

private lemma continuousOn_polarDr {R₀ : ℝ} {v : EuclideanSpace ℝ (Fin 2) → ℂ} (hR₀ : 0 ≤ R₀)
    (hv : ContDiffOn ℝ 2 v {x | R₀ < ‖x‖}) :
    ContinuousOn (fun p : ℝ × ℝ ↦ polarDr v p.1 p.2) (Ioi R₀ ×ˢ uIcc 0 (2 * π)) := by
  have hopen : IsOpen {x : EuclideanSpace ℝ (Fin 2) | R₀ < ‖x‖} :=
    isOpen_lt continuous_const continuous_norm
  have hp := (continuousOn_planarPartials hopen hv).1
  have hmaps : MapsTo (fun p : ℝ × ℝ ↦ polarPt p.1 p.2)
      (Ioi R₀ ×ˢ uIcc (0 : ℝ) (2 * π)) {x | R₀ < ‖x‖} := fun p hp' ↦ by
    change R₀ < ‖polarPt p.1 p.2‖; rw [norm_polarPt (le_trans hR₀ hp'.1.le)]; exact hp'.1
  have h0 := (hp 0).comp continuous_polarPt.continuousOn hmaps
  have h1 := (hp 1).comp continuous_polarPt.continuousOn hmaps
  have hc : ContinuousOn (fun p : ℝ × ℝ ↦ (Real.cos p.2 : ℂ)) (Ioi R₀ ×ˢ uIcc 0 (2 * π)) :=
    (Complex.continuous_ofReal.comp (Real.continuous_cos.comp continuous_snd)).continuousOn
  have hs : ContinuousOn (fun p : ℝ × ℝ ↦ (Real.sin p.2 : ℂ)) (Ioi R₀ ×ˢ uIcc 0 (2 * π)) :=
    (Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_snd)).continuousOn
  exact (hc.fun_mul h0).fun_add (hs.fun_mul h1)

private lemma continuousOn_polarDrr {R₀ : ℝ} {v : EuclideanSpace ℝ (Fin 2) → ℂ} (hR₀ : 0 ≤ R₀)
    (hv : ContDiffOn ℝ 2 v {x | R₀ < ‖x‖}) :
    ContinuousOn (fun p : ℝ × ℝ ↦ polarDrr v p.1 p.2) (Ioi R₀ ×ˢ uIcc 0 (2 * π)) := by
  have hopen : IsOpen {x : EuclideanSpace ℝ (Fin 2) | R₀ < ‖x‖} :=
    isOpen_lt continuous_const continuous_norm
  have hpp := (continuousOn_planarPartials hopen hv).2
  have hmaps : MapsTo (fun p : ℝ × ℝ ↦ polarPt p.1 p.2)
      (Ioi R₀ ×ˢ uIcc (0 : ℝ) (2 * π)) {x | R₀ < ‖x‖} := fun p hp' ↦ by
    change R₀ < ‖polarPt p.1 p.2‖; rw [norm_polarPt (le_trans hR₀ hp'.1.le)]; exact hp'.1
  have h00 := (hpp 0 0).comp continuous_polarPt.continuousOn hmaps
  have h01 := (hpp 0 1).comp continuous_polarPt.continuousOn hmaps
  have h11 := (hpp 1 1).comp continuous_polarPt.continuousOn hmaps
  have hc : ContinuousOn (fun p : ℝ × ℝ ↦ (Real.cos p.2 : ℂ)) (Ioi R₀ ×ˢ uIcc 0 (2 * π)) :=
    (Complex.continuous_ofReal.comp (Real.continuous_cos.comp continuous_snd)).continuousOn
  have hs : ContinuousOn (fun p : ℝ × ℝ ↦ (Real.sin p.2 : ℂ)) (Ioi R₀ ×ˢ uIcc 0 (2 * π)) :=
    (Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_snd)).continuousOn
  exact (((hc.fun_pow 2).fun_mul h00).fun_add
    (((continuousOn_const.fun_mul hc).fun_mul hs).fun_mul h01)).fun_add ((hs.fun_pow 2).fun_mul h11)

private lemma integral_deriv_mul_phase {g : ℝ → ℂ} (n : ℤ)
    (hg : ∀ θ, DifferentiableAt ℝ g θ) (hgc : Continuous (deriv g)) (hper : g (2 * π) = g 0) :
    ∫ θ in (0 : ℝ)..(2 * π), deriv g θ * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) =
      (Complex.I * (n : ℂ)) *
        ∫ θ in (0 : ℝ)..(2 * π), g θ * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) := by
  let e : ℝ → ℂ := fun θ ↦ Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))
  have he_per : e (2 * π) = e 0 := by
    dsimp only [e]
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      show -Complex.I * (n : ℂ) * ((2 * π : ℝ) : ℂ) = ((-n : ℤ) : ℂ) * (2 * π * Complex.I) by
        push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I (-n)
  have he_d : ∀ θ, HasDerivAt e (-Complex.I * (n : ℂ) * e θ) θ := fun θ ↦ by
    have h1 : HasDerivAt (fun φ : ℝ ↦ -Complex.I * (n : ℂ) * (φ : ℂ)) (-Complex.I * (n : ℂ)) θ := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_id' θ)).const_mul
        (-Complex.I * (n : ℂ))
    simpa [e, mul_comm] using h1.cexp
  have hcont_g : Continuous g := continuous_iff_continuousAt.mpr fun θ ↦ (hg θ).continuousAt
  have hI1 : IntervalIntegrable (fun θ ↦ deriv g θ * e θ) volume 0 (2 * π) :=
    (hgc.mul (by fun_prop)).intervalIntegrable _ _
  have hI2 : IntervalIntegrable (fun θ ↦ g θ * (-Complex.I * (n : ℂ) * e θ)) volume 0 (2 * π) :=
    (hcont_g.mul (by fun_prop)).intervalIntegrable _ _
  have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ ↦ (hg θ).hasDerivAt.fun_mul (he_d θ)) (hI1.add hI2)
  rw [hper, he_per, sub_self, intervalIntegral.integral_add hI1 hI2] at h0
  have hmul : ∫ θ in (0 : ℝ)..(2 * π), g θ * (-Complex.I * (n : ℂ) * e θ) =
      (-Complex.I * (n : ℂ)) * ∫ θ in (0 : ℝ)..(2 * π), g θ * e θ := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; ext θ; ring
  linear_combination h0 - hmul

/-- `ContDiffOn ℝ 2` regularity of `angularMode v n` on `(R₀, ∞)`. -/
lemma contDiffOn_angularMode {R₀ : ℝ} {v : EuclideanSpace ℝ (Fin 2) → ℂ} (hR₀ : 0 ≤ R₀)
    (hv : ContDiffOn ℝ 2 v {x | R₀ < ‖x‖}) (n : ℤ) :
    ContDiffOn ℝ 2 (angularMode v n) (Ioi R₀) := by
  have hmaps : MapsTo (fun p : ℝ × ℝ ↦ polarPt p.1 p.2)
      (Ioi R₀ ×ˢ uIcc (0 : ℝ) (2 * π)) {x | R₀ < ‖x‖} := fun p hp ↦ by
    change R₀ < ‖polarPt p.1 p.2‖; rw [norm_polarPt (le_trans hR₀ hp.1.le)]; exact hp.1
  have hv_comp : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦
      v (polarPt p.1 p.2) * Complex.exp (-Complex.I * (n : ℂ) * (p.2 : ℂ)))
      (Ioi R₀ ×ˢ uIcc (0 : ℝ) (2 * π)) :=
    (hv.comp contDiff_polarPt.contDiffOn hmaps).mul
      (Complex.contDiff_exp.comp
        (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd))).contDiffOn
  exact contDiffOn_const.mul
    (ContDiffOn.parametric_intervalIntegral (n := (2 : ℕ∞)) isOpen_Ioi hv_comp)

/-- Radial derivative of `angularMode v n` on `(R₀, ∞)` obtained by differentiating under the
integral sign. -/
lemma hasDerivAt_angularMode {R₀ : ℝ} {v : EuclideanSpace ℝ (Fin 2) → ℂ} (hR₀ : 0 ≤ R₀)
    (hv : ContDiffOn ℝ 2 v {x | R₀ < ‖x‖}) (n : ℤ) {r : ℝ} (hr : R₀ < r) :
    HasDerivAt (angularMode v n)
      ((2 * π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
        deriv (fun ρ ↦ v (polarPt ρ θ)) r *
          Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))) r := by
  have hopen : IsOpen {x : EuclideanSpace ℝ (Fin 2) | R₀ < ‖x‖} :=
    isOpen_lt continuous_const continuous_norm
  have hmem : ∀ ρ : ℝ, R₀ < ρ → ∀ θ : ℝ, polarPt ρ θ ∈ {x : EuclideanSpace ℝ (Fin 2) | R₀ < ‖x‖} :=
    fun ρ hρ θ ↦ by change R₀ < ‖polarPt ρ θ‖; rw [norm_polarPt (le_trans hR₀ hρ.le)]; exact hρ
  have hg : ContinuousOn (fun p : ℝ × ℝ ↦ v (polarPt p.1 p.2)) (Ioi R₀ ×ˢ uIcc 0 (2 * π)) :=
    hv.continuousOn.comp continuous_polarPt.continuousOn fun p hp ↦ hmem p.1 hp.1 p.2
  have hd : ∀ ρ ∈ Ioi R₀, ∀ θ ∈ uIcc (0 : ℝ) (2 * π),
      HasDerivAt (fun t ↦ v (polarPt t θ)) (polarDr v ρ θ) ρ := fun ρ hρ θ _ ↦
    hasDerivAt_comp_polarPt_radius
      ((hv.contDiffAt (hopen.mem_nhds (hmem ρ hρ θ))).differentiableAt (by norm_num))
  have hint := hasDerivAt_angularIntegral (g := fun ρ θ ↦ v (polarPt ρ θ)) (g' := polarDr v)
    n hr hg (continuousOn_polarDr hR₀ hv) hd
  refine hint.congr_deriv ?_
  congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [(hasDerivAt_comp_polarPt_radius
    ((hv.contDiffAt (hopen.mem_nhds (hmem r hr θ))).differentiableAt (by norm_num))).deriv]

private lemma angularMode_second_deriv {R₀ : ℝ} {v : EuclideanSpace ℝ (Fin 2) → ℂ} (hR₀ : 0 ≤ R₀)
    (hv : ContDiffOn ℝ 2 v {x | R₀ < ‖x‖}) (n : ℤ) {r : ℝ} (hr : R₀ < r) :
    deriv (deriv (angularMode v n)) r = (2 * π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
      deriv (fun ρ ↦ deriv (fun ρ' ↦ v (polarPt ρ' θ)) ρ) r *
        Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) := by
  have hopen : IsOpen {x : EuclideanSpace ℝ (Fin 2) | R₀ < ‖x‖} :=
    isOpen_lt continuous_const continuous_norm
  have hmem : ∀ ρ : ℝ, R₀ < ρ → ∀ θ : ℝ, polarPt ρ θ ∈ {x : EuclideanSpace ℝ (Fin 2) | R₀ < ‖x‖} :=
    fun ρ hρ θ ↦ by change R₀ < ‖polarPt ρ θ‖; rw [norm_polarPt (le_trans hR₀ hρ.le)]; exact hρ
  let F : ℝ → ℂ := fun ρ ↦ (2 * π : ℂ)⁻¹ *
    ∫ θ in (0 : ℝ)..(2 * π), polarDr v ρ θ * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))
  have hd_eq : deriv (angularMode v n) =ᶠ[𝓝 r] F := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with ρ hρ
    rw [(hasDerivAt_angularMode hR₀ hv n hρ).deriv]
    dsimp only [F]
    congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [(hasDerivAt_comp_polarPt_radius
      ((hv.contDiffAt (hopen.mem_nhds (hmem ρ hρ θ))).differentiableAt (by norm_num))).deriv]
  have hd' : ∀ ρ ∈ Ioi R₀, ∀ θ ∈ uIcc (0 : ℝ) (2 * π),
      HasDerivAt (fun t ↦ polarDr v t θ) (polarDrr v ρ θ) ρ := fun ρ hρ θ _ ↦
    hasDerivAt_polarDr_radius (hv.contDiffAt (hopen.mem_nhds (hmem ρ hρ θ)))
  have hF : HasDerivAt F
      ((2 * π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
        polarDrr v r θ * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))) r :=
    hasDerivAt_angularIntegral (g := polarDr v) (g' := polarDrr v)
      n hr (continuousOn_polarDr hR₀ hv) (continuousOn_polarDrr hR₀ hv) hd'
  rw [hd_eq.deriv_eq, hF.deriv]
  congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [deriv_radialDeriv_polarPt (hv.contDiffAt (hopen.mem_nhds (hmem r hr θ)))]

/-- **Modal Bessel Reduction**: if `v` is `C²` on `{x | R₀ < ‖x‖}` (`R₀ ≥ 0`) and satisfies the
2D scalar Helmholtz equation `Δv + k² v = 0` there, then each angular Fourier mode
`y = angularMode v n` solves the `n`-th Bessel ODE `r² y'' + r y' + (k² r² - n²) y = 0` on
`(R₀, ∞)`. -/
theorem angularMode_besselODE {k R₀ : ℝ} {v : EuclideanSpace ℝ (Fin 2) → ℂ} (hR₀ : 0 ≤ R₀)
    (hv : ContDiffOn ℝ 2 v {x | R₀ < ‖x‖})
    (hhelm : ∀ x, R₀ < ‖x‖ → planarScalarLaplacian v x + (k ^ 2 : ℂ) * v x = 0)
    (n : ℤ) {r : ℝ} (hr : R₀ < r) :
    (r ^ 2 : ℂ) * deriv (deriv (angularMode v n)) r + (r : ℂ) * deriv (angularMode v n) r +
      ((k ^ 2 * r ^ 2 - (n : ℝ) ^ 2 : ℝ) : ℂ) * angularMode v n r = 0 := by
  have hopen : IsOpen {x : EuclideanSpace ℝ (Fin 2) | R₀ < ‖x‖} :=
    isOpen_lt continuous_const continuous_norm
  obtain ⟨hp, hpp⟩ := continuousOn_planarPartials hopen hv
  let e : ℝ → ℂ := fun θ ↦ Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))
  have hpt : ∀ θ : ℝ, ContDiffAt ℝ 2 v (polarPt r θ) := fun θ ↦
    hv.contDiffAt (hopen.mem_nhds (show R₀ < ‖polarPt r θ‖ by
      rw [norm_polarPt (le_trans hR₀ hr.le)]; exact hr))
  let g : ℝ → ℂ := fun θ ↦ v (polarPt r θ)
  have hm_r : ∀ θ : ℝ, polarPt r θ ∈ {x | R₀ < ‖x‖} := fun θ ↦ by
    change R₀ < ‖polarPt r θ‖; rw [norm_polarPt (le_trans hR₀ hr.le)]; exact hr
  have hc_pol : Continuous (fun θ : ℝ ↦ polarPt r θ) :=
    continuous_polarPt.comp (continuous_const.prodMk continuous_id)
  have hg'_eq : deriv g = fun θ ↦ -(r : ℂ) * (Real.sin θ : ℂ) * planarPartial 0 v (polarPt r θ) +
      (r : ℂ) * (Real.cos θ : ℂ) * planarPartial 1 v (polarPt r θ) :=
    funext fun θ ↦ (hasDerivAt_comp_polarPt_angle ((hpt θ).differentiableAt (by norm_num))).deriv
  have hg'_c : Continuous (deriv g) := by
    rw [hg'_eq]
    have h0 := (hp 0).comp_continuous hc_pol hm_r
    have h1 := (hp 1).comp_continuous hc_pol hm_r
    fun_prop
  have hg''_c : Continuous (deriv (deriv g)) := by
    have heq : deriv (deriv g) = fun θ ↦ (r ^ 2 : ℂ) * planarScalarLaplacian v (polarPt r θ) -
        ((r ^ 2 : ℂ) * polarDrr v r θ + (r : ℂ) * polarDr v r θ) := funext fun θ ↦ by
      have hpol := polar_laplacian_eq (hpt θ)
      rw [deriv_radialDeriv_polarPt (hpt θ),
        (hasDerivAt_comp_polarPt_radius ((hpt θ).differentiableAt (by norm_num))).deriv] at hpol
      dsimp only [g]
      linear_combination hpol
    rw [heq]
    have h00 := (hpp 0 0).comp_continuous hc_pol hm_r
    have h01 := (hpp 0 1).comp_continuous hc_pol hm_r
    have h11 := (hpp 1 1).comp_continuous hc_pol hm_r
    have h0 := (hp 0).comp_continuous hc_pol hm_r
    have h1 := (hp 1).comp_continuous hc_pol hm_r
    have hlap : Continuous (fun θ ↦ planarScalarLaplacian v (polarPt r θ)) := by
      simp_rw [planarScalarLaplacian_def]; exact h00.add h11
    dsimp only [polarDr, polarDrr]; fun_prop
  have hg'_diff : ∀ θ, DifferentiableAt ℝ (deriv g) θ := fun θ ↦ by
    rw [hg'_eq]
    have h0 : DifferentiableAt ℝ (fun φ : ℝ ↦ -(r : ℂ) * (Real.sin φ : ℂ)) θ :=
      (Complex.ofRealCLM.differentiableAt.comp θ Real.differentiableAt_sin).const_mul (-(r : ℂ))
    have h1 : DifferentiableAt ℝ (fun φ : ℝ ↦ (r : ℂ) * (Real.cos φ : ℂ)) θ :=
      (Complex.ofRealCLM.differentiableAt.comp θ Real.differentiableAt_cos).const_mul (r : ℂ)
    exact (h0.fun_mul (hasDerivAt_comp_polarPt_angle
      ((hpt θ).differentiableAt_planarPartial 0)).differentiableAt).fun_add
      (h1.fun_mul (hasDerivAt_comp_polarPt_angle
        ((hpt θ).differentiableAt_planarPartial 1)).differentiableAt)
  have hibp1 := integral_deriv_mul_phase (g := g) n (fun θ ↦
    (hasDerivAt_comp_polarPt_angle ((hpt θ).differentiableAt (by norm_num))).differentiableAt)
    hg'_c (by dsimp only [g]; rw [← zero_add (2 * π), polarPt_add_two_pi])
  have hibp2 := integral_deriv_mul_phase (g := deriv g) n hg'_diff hg''_c (by
    rw [hg'_eq]; dsimp only
    rw [← zero_add (2 * π), polarPt_add_two_pi]; simp [Real.sin_two_pi, Real.cos_two_pi])
  have hrr_c : Continuous (fun θ ↦ deriv (fun ρ ↦ deriv (fun ρ' ↦ v (polarPt ρ' θ)) ρ) r) := by
    have heq : (fun θ ↦ deriv (fun ρ ↦ deriv (fun ρ' ↦ v (polarPt ρ' θ)) ρ) r) =
        fun θ ↦ polarDrr v r θ := funext fun θ ↦ deriv_radialDeriv_polarPt (hpt θ)
    rw [heq]; dsimp only [polarDrr]
    have h00 := (hpp 0 0).comp_continuous hc_pol hm_r
    have h01 := (hpp 0 1).comp_continuous hc_pol hm_r
    have h11 := (hpp 1 1).comp_continuous hc_pol hm_r
    fun_prop
  have hr_c : Continuous (fun θ ↦ deriv (fun ρ ↦ v (polarPt ρ θ)) r) := by
    have heq : (fun θ ↦ deriv (fun ρ ↦ v (polarPt ρ θ)) r) = fun θ ↦ polarDr v r θ :=
      funext fun θ ↦ (hasDerivAt_comp_polarPt_radius ((hpt θ).differentiableAt (by norm_num))).deriv
    rw [heq]; dsimp only [polarDr]
    have h0 := (hp 0).comp_continuous hc_pol hm_r
    have h1 := (hp 1).comp_continuous hc_pol hm_r
    fun_prop
  have hI_rr : IntervalIntegrable
      (fun θ ↦ deriv (fun ρ ↦ deriv (fun ρ' ↦ v (polarPt ρ' θ)) ρ) r * e θ) volume 0 (2 * π) :=
    (hrr_c.mul (by fun_prop)).intervalIntegrable _ _
  have hI_r : IntervalIntegrable
      (fun θ ↦ deriv (fun ρ ↦ v (polarPt ρ θ)) r * e θ) volume 0 (2 * π) :=
    (hr_c.mul (by fun_prop)).intervalIntegrable _ _
  have hI_g'' : IntervalIntegrable (fun θ ↦ deriv (deriv g) θ * e θ) volume 0 (2 * π) :=
    (hg''_c.mul (by fun_prop)).intervalIntegrable _ _
  have hint : ∫ θ in (0 : ℝ)..(2 * π),
      ((r ^ 2 : ℂ) * (deriv (fun ρ ↦ deriv (fun ρ' ↦ v (polarPt ρ' θ)) ρ) r * e θ) +
        (r : ℂ) * (deriv (fun ρ ↦ v (polarPt ρ θ)) r * e θ) + deriv (deriv g) θ * e θ) =
      ∫ θ in (0 : ℝ)..(2 * π), -((k ^ 2 * r ^ 2 : ℂ)) * (g θ * e θ) :=
    intervalIntegral.integral_congr fun θ _ ↦ by
      have hpol := polar_laplacian_eq (hpt θ)
      have hh := hhelm (polarPt r θ) (hm_r θ)
      dsimp only [g]; linear_combination e θ * hpol + e θ * (r ^ 2 : ℂ) * hh
  rw [intervalIntegral.integral_add ((hI_rr.const_mul _).add (hI_r.const_mul _)) hI_g'',
    intervalIntegral.integral_add (hI_rr.const_mul _) (hI_r.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hibp2, hibp1] at hint
  rw [(hasDerivAt_angularMode hR₀ hv n hr).deriv, angularMode_second_deriv hR₀ hv n hr,
    angularMode_def, show ((k ^ 2 * r ^ 2 - (n : ℝ) ^ 2 : ℝ) : ℂ) =
      (k ^ 2 * r ^ 2 : ℂ) - (n : ℂ) ^ 2 by push_cast; ring]
  linear_combination (2 * π : ℂ)⁻¹ * hint - (2 * π : ℂ)⁻¹ * (n : ℂ) ^ 2 *
    (∫ θ in (0 : ℝ)..(2 * π), g θ * e θ) * Complex.I_sq

/-- **Angular Fourier Uniqueness**: if `θ ↦ v (polarPt r θ)` is continuous and every angular
Fourier mode `angularMode v n r` vanishes, then `v (polarPt r θ) = 0` for all `θ : ℝ`. -/
theorem eq_zero_of_angularMode_eq_zero {v : EuclideanSpace ℝ (Fin 2) → ℂ} {r : ℝ}
    (hcont : Continuous (fun θ : ℝ ↦ v (polarPt r θ)))
    (hzero : ∀ n : ℤ, angularMode v n r = 0) (θ : ℝ) :
    v (polarPt r θ) = 0 := by
  have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  have hper : Function.Periodic (fun φ : ℝ ↦ v (polarPt r φ)) (2 * π) :=
    fun φ ↦ by simp [polarPt_add_two_pi]
  let F : C(AddCircle (2 * π), ℂ) := ⟨hper.lift, continuous_coinduced_dom.mpr hcont⟩
  have hfc : ∀ n : ℤ, AddCircle.fourierCoeff F n = 0 := fun n ↦ by
    rw [AddCircle.fourierCoeff_eq_intervalIntegral F n 0, zero_add, one_div]
    have hsmul : ∀ φ : ℝ, @AddCircle.fourier (2 * π) (-n) φ • F φ =
        v (polarPt r φ) * Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ)) := fun φ ↦ by
      rw [smul_eq_mul, AddCircle.fourier_coe_apply]
      dsimp only [F, ContinuousMap.coe_mk]
      rw [Function.Periodic.lift_coe]
      have harg : 2 * π * Complex.I * ((-n : ℤ) : ℂ) * (φ : ℂ) / ((2 * π : ℝ) : ℂ) =
          -Complex.I * (n : ℂ) * (φ : ℂ) := by
        have hpi : (2 * π : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
        push_cast; field_simp [hpi]
      rw [harg, mul_comm]
    simp_rw [hsmul, Complex.real_smul]; push_cast
    simpa [angularMode_def] using hzero n
  have hsum : HasSum (fun n : ℤ ↦ AddCircle.fourierCoeff F n • AddCircle.fourier n (θ : AddCircle
      (2 * π)))
      (F (θ : AddCircle (2 * π))) :=
    AddCircle.hasSum_fourier_series_apply_of_summable
      (by rw [show AddCircle.fourierCoeff F = 0 from funext hfc]; exact summable_zero)
      (θ : AddCircle (2 * π))
  simp_rw [hfc, zero_smul] at hsum
  have hval := hsum.unique hasSum_zero
  change hper.lift (θ : AddCircle (2 * π)) = 0 at hval
  rwa [Function.Periodic.lift_coe] at hval

end PolarModes

/-! ### 2D Scalar Helmholtz Rellich Lemma and Entire Sommerfeld Uniqueness -/

section HelmholtzRellich

private lemma norm_modeIntegral_le {g : ℝ → ℂ} {n : ℤ} {C : ℝ}
    (hbnd : ∀ θ ∈ uIcc (0 : ℝ) (2 * π), ‖g θ‖ ≤ C) :
    ‖(2 * π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
      g θ * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))‖ ≤ C := by
  have h2pi : 0 < 2 * π := Real.two_pi_pos
  have hnorm_pi : ‖(2 * π : ℂ)‖ = 2 * π := by
    rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg h2pi.le]
  rw [norm_mul, norm_inv, hnorm_pi]
  have hint : ‖∫ θ in (0 : ℝ)..(2 * π),
      g θ * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))‖ ≤ C * (2 * π) := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := C) (a := (0 : ℝ))
      (b := 2 * π) (f := fun θ ↦ g θ * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)))
      fun θ hθ ↦ by
        rw [norm_mul,
          show -Complex.I * (n : ℂ) * (θ : ℂ) = (((-(n : ℝ) * θ : ℝ) : ℂ) * Complex.I) by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hbnd θ (uIoc_subset_uIcc hθ)
    simpa [abs_of_pos h2pi] using h1
  calc (2 * π)⁻¹ * _ ≤ (2 * π)⁻¹ * (C * (2 * π)) :=
        mul_le_mul_of_nonneg_left hint (by positivity)
    _ = C := by field_simp [h2pi.ne']

private lemma exists_radius_of_tendsto_cocompact {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : Tendsto f (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2), M < ‖x‖ → |f x| < ε := by
  have hmem : f ⁻¹' Metric.ball 0 ε ∈ cocompact (EuclideanSpace ℝ (Fin 2)) :=
    hf (Metric.ball_mem_nhds 0 hε)
  rw [Filter.mem_cocompact] at hmem
  obtain ⟨K, hK, hsub⟩ := hmem
  obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
  refine ⟨max M 0, fun x hx ↦ ?_⟩
  have hxK : x ∉ K := fun hxK ↦ by
    have := hM hxK; rw [Metric.mem_closedBall, dist_zero_right] at this
    linarith [le_max_left M 0]
  have := hsub hxK; rwa [mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero] at this

private lemma tendsto_sqrt_angularMode_of_cocompact {w : EuclideanSpace ℝ (Fin 2) → ℂ} (n : ℤ)
    (hw : Tendsto (fun x ↦ Real.sqrt ‖x‖ * ‖w x‖)
      (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0)) :
    Tendsto (fun r ↦ Real.sqrt r * ‖angularMode w n r‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_radius_of_tendsto_cocompact hw (half_pos hε)
  refine ⟨max M 1 + 1, fun r hr ↦ ?_⟩
  have hr_pos : 0 < r := by linarith [le_max_right M 1]
  have hM_lt : M < r := by linarith [le_max_left M 1]
  have hle : ‖angularMode w n r‖ ≤ (ε / 2) / Real.sqrt r :=
    norm_modeIntegral_le fun θ _ ↦ by
      have h1 := hM (polarPt r θ) (by rwa [norm_polarPt hr_pos.le])
      rw [norm_polarPt hr_pos.le, abs_of_nonneg (by positivity)] at h1
      rw [le_div_iff₀' (Real.sqrt_pos.mpr hr_pos)]; exact h1.le
  have hmul : Real.sqrt r * ‖angularMode w n r‖ ≤ ε / 2 := by
    have := mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg r)
    rwa [mul_div_cancel₀ _ (Real.sqrt_pos.mpr hr_pos).ne'] at this
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]; linarith

/-- **2D Exterior Scalar Helmholtz Rellich Lemma**:
If `0 < k`, `0 ≤ R₀`, `v : EuclideanSpace ℝ (Fin 2) → ℂ` is `C²` on `{x | R₀ < ‖x‖}`, solves
`Δv + k² v = 0` on `{x | R₀ < ‖x‖}`, and satisfies `√‖x‖ * ‖v x‖ → 0` along
`Filter.cocompact (EuclideanSpace ℝ (Fin 2))`, then `v x = 0` for all `x` with `R₀ < ‖x‖`. -/
theorem eq_zero_exterior_of_helmholtz_of_sqrt_tendsto_zero
    {k R₀ : ℝ} {v : EuclideanSpace ℝ (Fin 2) → ℂ} (hk : 0 < k) (hR₀ : 0 ≤ R₀)
    (hv : ContDiffOn ℝ 2 v {x | R₀ < ‖x‖})
    (hhelm : ∀ x, R₀ < ‖x‖ → planarScalarLaplacian v x + (k ^ 2 : ℂ) * v x = 0)
    (hdec : Tendsto (fun x ↦ Real.sqrt ‖x‖ * ‖v x‖)
      (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0)) :
    ∀ x : EuclideanSpace ℝ (Fin 2), R₀ < ‖x‖ → v x = 0 := by
  have hmode : ∀ (n : ℤ) (r : ℝ), R₀ < r → angularMode v n r = 0 := fun n ↦
    besselODE_eq_zero_of_sqrt_tendsto_zero hk hR₀ (contDiffOn_angularMode hR₀ hv n)
      (fun r hr ↦ angularMode_besselODE hR₀ hv hhelm n hr)
      (tendsto_sqrt_angularMode_of_cocompact n hdec)
  intro x hx; obtain ⟨θ, hθ⟩ := exists_polarPt x; rw [← hθ]
  exact eq_zero_of_angularMode_eq_zero
    (hv.continuousOn.comp_continuous
      (continuous_polarPt.comp (continuous_const.prodMk continuous_id))
      fun φ ↦ by change R₀ < ‖polarPt ‖x‖ φ‖; rwa [norm_polarPt (norm_nonneg x)])
    (fun n ↦ hmode n ‖x‖ hx) θ

/-- **2D Entire Sommerfeld-Radiating Scalar Helmholtz Uniqueness**:
If `0 < k`, `v : EuclideanSpace ℝ (Fin 2) → ℂ` is globally `C²`, solves `Δv + k² v = 0` on all of
`ℝ²`, and satisfies the 2D Sommerfeld radiation condition
`√‖x‖ * ‖radialDerivScalar v x - i k v x‖ → 0` along `Filter.cocompact (EuclideanSpace ℝ (Fin 2))`,
then `v x = 0` for all `x`. -/
theorem eq_zero_of_entire_helmholtz_of_sommerfeld
    {k : ℝ} {v : EuclideanSpace ℝ (Fin 2) → ℂ} (hk : 0 < k) (hv : ContDiff ℝ 2 v)
    (hhelm : ∀ x, planarScalarLaplacian v x + (k ^ 2 : ℂ) * v x = 0)
    (hrad : Tendsto (fun x ↦ Real.sqrt ‖x‖ * ‖radialDerivScalar v x - Complex.I * (k : ℂ) * v x‖)
      (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0)) :
    ∀ x : EuclideanSpace ℝ (Fin 2), v x = 0 := by
  have hv_on : ContDiffOn ℝ 2 v {x | (0 : ℝ) < ‖x‖} := hv.contDiffOn
  obtain ⟨C₁, hC₁⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).exists_bound_of_continuousOn
      hv.continuous.continuousOn
  obtain ⟨C₂, hC₂⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).exists_bound_of_continuousOn
      (hv.continuous_fderiv (by norm_num)).continuousOn
  have hmode : ∀ (n : ℤ) (r : ℝ), 0 < r → angularMode v n r = 0 := by
    intro n
    apply besselODE_eq_zero_of_radiation_of_origin_flux hk
      (contDiffOn_angularMode le_rfl hv_on n)
      (fun r hr ↦ angularMode_besselODE le_rfl hv_on (fun x _ ↦ hhelm x) n hr)
    · have hC₁nn : 0 ≤ C₁ :=
        le_trans (norm_nonneg (v 0)) (hC₁ 0 (Metric.mem_closedBall_self zero_le_one))
      have hlim : Tendsto (fun r : ℝ ↦ r * (C₁ * C₂)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).mul_const (C₁ * C₂)
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
      have hr0 : 0 < r := hr.1
      have hy_b : ‖angularMode v n r‖ ≤ C₁ := norm_modeIntegral_le fun θ _ ↦ hC₁ (polarPt r θ)
        (by rw [Metric.mem_closedBall, dist_zero_right, norm_polarPt hr0.le]; exact hr.2.le)
      have hdy_b : ‖deriv (angularMode v n) r‖ ≤ C₂ := by
        rw [(hasDerivAt_angularMode le_rfl hv_on n hr0).deriv]
        refine norm_modeIntegral_le fun θ _ ↦ ?_
        have hne : polarPt r θ ≠ 0 := fun h0 ↦ by
          have := norm_polarPt hr0.le θ; rw [h0, norm_zero] at this; linarith
        rw [← radialDerivScalar_polarPt hr0 (hv.differentiable (by norm_num) (polarPt r θ)),
          radialDerivScalar_of_ne_zero v hne]
        have hunit : ‖‖polarPt r θ‖⁻¹ • polarPt r θ‖ = 1 := by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
        calc ‖fderiv ℝ v (polarPt r θ) (‖polarPt r θ‖⁻¹ • polarPt r θ)‖
            ≤ ‖fderiv ℝ v (polarPt r θ)‖ * 1 := by
              rw [← hunit]; exact ContinuousLinearMap.le_opNorm _ _
          _ ≤ C₂ := by
              rw [mul_one]; exact hC₂ (polarPt r θ) (by
                rw [Metric.mem_closedBall, dist_zero_right, norm_polarPt hr0.le]; exact hr.2.le)
      rw [Real.norm_eq_abs, besselFlux_def, abs_mul, abs_of_pos hr0]
      calc r * |(star (angularMode v n r) * deriv (angularMode v n) r).im|
          ≤ r * ‖star (angularMode v n r) * deriv (angularMode v n) r‖ :=
            mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) hr0.le
        _ = r * (‖angularMode v n r‖ * ‖deriv (angularMode v n) r‖) := by rw [norm_mul, norm_star]
        _ ≤ r * (C₁ * C₂) := mul_le_mul_of_nonneg_left
            (mul_le_mul hy_b hdy_b (norm_nonneg _) hC₁nn) hr0.le
    · refine (tendsto_sqrt_angularMode_of_cocompact
        (w := fun x ↦ radialDerivScalar v x - Complex.I * (k : ℂ) * v x) n hrad).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      congr 2
      rw [(hasDerivAt_angularMode le_rfl hv_on n hr).deriv, angularMode_def, angularMode_def]
      have hc_pol : Continuous (fun θ : ℝ ↦ polarPt r θ) :=
        continuous_polarPt.comp (continuous_const.prodMk continuous_id)
      have hI1 : IntervalIntegrable (fun θ ↦ deriv (fun ρ ↦ v (polarPt ρ θ)) r *
          Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))) volume 0 (2 * π) := by
        have hc : Continuous (fun θ ↦ ((Real.cos θ : ℂ) * planarPartial 0 v (polarPt r θ) +
            (Real.sin θ : ℂ) * planarPartial 1 v (polarPt r θ)) *
            Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))) := by
          have hc0 : Continuous (fun θ ↦ planarPartial 0 v (polarPt r θ)) :=
            (ContinuousLinearMap.apply ℝ ℂ (planarBasis 0)).continuous.comp
              ((hv.continuous_fderiv (by norm_num)).comp hc_pol)
          have hc1 : Continuous (fun θ ↦ planarPartial 1 v (polarPt r θ)) :=
            (ContinuousLinearMap.apply ℝ ℂ (planarBasis 1)).continuous.comp
              ((hv.continuous_fderiv (by norm_num)).comp hc_pol)
          fun_prop
        exact (hc.intervalIntegrable _ _).congr fun θ _ ↦ by
          rw [(hasDerivAt_comp_polarPt_radius
            (hv.differentiable (by norm_num) (polarPt r θ))).deriv]
          rfl
      have hI2 : IntervalIntegrable (fun θ ↦ Complex.I * (k : ℂ) *
          (v (polarPt r θ) * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)))) volume 0 (2 * π) :=
        (continuous_const.mul
          ((hv.continuous.comp hc_pol).mul (by fun_prop))).intervalIntegrable _ _
      have hsub := intervalIntegral.integral_sub hI1 hI2
      rw [show (2 * π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
            (radialDerivScalar v (polarPt r θ) - Complex.I * (k : ℂ) * v (polarPt r θ)) *
              Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) =
          (2 * π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
            (deriv (fun ρ ↦ v (polarPt ρ θ)) r * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) -
              Complex.I * (k : ℂ) *
                (v (polarPt r θ) * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)))) by
          congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
          rw [radialDerivScalar_polarPt hr (hv.differentiable (by norm_num) (polarPt r θ))]; ring,
        hsub, intervalIntegral.integral_const_mul]
      ring
  have hne0 : ∀ x : EuclideanSpace ℝ (Fin 2), x ≠ 0 → v x = 0 := fun x hx ↦ by
    obtain ⟨θ, hθ⟩ := exists_polarPt x; rw [← hθ]
    exact eq_zero_of_angularMode_eq_zero
      (hv.continuous.comp (continuous_polarPt.comp (continuous_const.prodMk continuous_id)))
      (fun n ↦ hmode n ‖x‖ (norm_pos_iff.mpr hx)) θ
  intro x
  by_cases hx : x = 0
  · subst hx
    have ht1 : Tendsto (fun r : ℝ ↦ v (polarPt r 0)) (𝓝[>] (0 : ℝ)) (𝓝 (v 0)) := by
      have hc : Continuous (fun r : ℝ ↦ v (polarPt r 0)) :=
        hv.continuous.comp (continuous_polarPt.comp (continuous_id.prodMk continuous_const))
      simpa [polarPt_zero_radius] using
        (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto (fun r : ℝ ↦ v (polarPt r 0)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with r hr
        have hr_pos : 0 < r := hr
        refine (hne0 (polarPt r 0) fun h0 ↦ ?_).symm
        have := norm_polarPt hr_pos.le 0; rw [h0, norm_zero] at this; linarith)
    exact tendsto_nhds_unique ht1 ht2
  · exact hne0 x hx

end HelmholtzRellich

/-! ### Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness: the identically zero scalar field satisfies all hypotheses of
`eq_zero_of_entire_helmholtz_of_sommerfeld` for any `k : ℝ`. -/
theorem helmholtz_sommerfeld_zero_witness (k : ℝ) :
    ContDiff ℝ 2 (0 : EuclideanSpace ℝ (Fin 2) → ℂ) ∧
    (∀ x, planarScalarLaplacian 0 x + (k ^ 2 : ℂ) * (0 : ℂ) = 0) ∧
    Tendsto (fun x ↦ Real.sqrt ‖x‖ * ‖radialDerivScalar 0 x - Complex.I * (k : ℂ) * 0‖)
      (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) := by
  have hp0 : ∀ j : Fin 2, planarPartial j (0 : EuclideanSpace ℝ (Fin 2) → ℂ) = 0 :=
    fun j ↦ funext fun x ↦ planarPartial_zero j x
  refine ⟨contDiff_const, fun x ↦ by simp [planarScalarLaplacian_def, hp0], ?_⟩
  simp

/-- Necessity of decay: for any `k : ℝ`, the plane wave `v(x) = exp(i k x₀)` is a nontrivial
entire `C²` solution of `Δv + k² v = 0` with `‖v x‖ = 1` everywhere, so `√‖x‖ * ‖v x‖` does
not tend to `0` at infinity. -/
theorem planeWave_helmholtz_nondecay_witness (k : ℝ) :
    let v : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ Complex.exp (Complex.I * (k : ℂ) * (x 0 : ℂ))
    ContDiff ℝ 2 v ∧
    (∀ x, planarScalarLaplacian v x + (k ^ 2 : ℂ) * v x = 0) ∧
    v 0 ≠ 0 ∧
    ¬ Tendsto (fun x ↦ Real.sqrt ‖x‖ * ‖v x‖) (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) := by
  intro v
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 0)
  have hv_cd : ContDiff ℝ 2 v := Complex.contDiff_exp.comp (contDiff_const.mul p0.contDiff)
  have hfd : ∀ x, HasFDerivAt v ((v x * (Complex.I * (k : ℂ))) • p0) x := fun x ↦ by
    have h1 := (p0.hasFDerivAt (x := x)).const_mul (Complex.I * (k : ℂ))
    have h2 := h1.cexp
    refine h2.congr_fderiv ?_
    ext y; simp [p0, v, mul_comm]; ring
  have hp0 : planarPartial 0 v = fun x ↦ Complex.I * (k : ℂ) * v x :=
    funext fun x ↦ by rw [(hfd x).planarPartial 0]; simp [p0, mul_comm]
  have hp1 : planarPartial 1 v = fun _ ↦ 0 :=
    funext fun x ↦ by rw [(hfd x).planarPartial 1]; simp [p0]
  refine ⟨hv_cd, fun x ↦ ?_, by simp [v], fun h ↦ ?_⟩
  · rw [planarScalarLaplacian_def, hp0, hp1, planarPartial_const_mul, hp0, planarPartial_const]
    linear_combination (k : ℂ) ^ 2 * v x * Complex.I_mul_I
  · obtain ⟨M, hM⟩ := exists_radius_of_tendsto_cocompact h zero_lt_one
    let R : ℝ := max M 0 + 1
    have hR1 : 1 ≤ R := by linarith [le_max_right M 0]
    have hnorm : ‖polarPt R 0‖ = R := norm_polarPt (by linarith) 0
    have hvx : ‖v (polarPt R 0)‖ = 1 := by
      dsimp only [v]
      rw [show Complex.I * (k : ℂ) * (polarPt R 0 0 : ℂ) = ((k * polarPt R 0 0 : ℝ) : ℂ) * Complex.I
        by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    have h1 := hM (polarPt R 0) (by rw [hnorm]; linarith [le_max_left M 0])
    rw [hnorm, hvx, mul_one, abs_of_nonneg (Real.sqrt_nonneg R)] at h1
    have : 1 ≤ Real.sqrt R := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hR1
    linarith

/-- Sharpness of `0 < k` at `k = 0`: on `{x | 1 < ‖x‖}`, the function `v(x) = (x₀ + i x₁)⁻¹`
is `C²`, harmonic (`Δv + 0² v = 0`), satisfies `√‖x‖ * ‖v x‖ = (√‖x‖)⁻¹ → 0` at infinity,
yet `v (planarRealVecMk 2 0) ≠ 0`. -/
theorem harmonic_decay_nonzero_witness :
    let v : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ ((x 0 : ℂ) + Complex.I * (x 1 : ℂ))⁻¹
    ContDiffOn ℝ 2 v {x | (1 : ℝ) < ‖x‖} ∧
    (∀ x, (1 : ℝ) < ‖x‖ → planarScalarLaplacian v x + ((0 : ℝ) ^ 2 : ℂ) * v x = 0) ∧
    Tendsto (fun x ↦ Real.sqrt ‖x‖ * ‖v x‖) (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) ∧
    v (planarRealVecMk 2 0) ≠ 0 := by
  intro v
  let zL : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 0) +
      Complex.I • (Complex.ofRealCLM.comp (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 1))
  have hzL_apply : ∀ x, zL x = (x 0 : ℂ) + Complex.I * (x 1 : ℂ) := fun x ↦ by
    simp [zL, smul_eq_mul]
  have hz_norm : ∀ x, ‖zL x‖ = ‖x‖ := fun x ↦ by
    have hsq : ‖zL x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [hzL_apply, Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two]; simp; ring
    nlinarith [norm_nonneg (zL x), norm_nonneg x]
  have hz_ne : ∀ x : EuclideanSpace ℝ (Fin 2), (1 : ℝ) < ‖x‖ → zL x ≠ 0 := fun x hx h0 ↦ by
    have := hz_norm x; rw [h0, norm_zero] at this; linarith
  have hv_eq : v = fun x ↦ (zL x)⁻¹ := funext fun x ↦ by simp [v, hzL_apply]
  have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 2) | (1 : ℝ) < ‖y‖} :=
    isOpen_lt continuous_const continuous_norm
  refine ⟨by rw [hv_eq]; exact zL.contDiff.contDiffOn.inv hz_ne, fun x hx ↦ ?_, ?_, ?_⟩
  · have hfd1 : ∀ y, (1 : ℝ) < ‖y‖ → HasFDerivAt v ((-(zL y ^ 2)⁻¹) • zL) y := fun y hy ↦ by
      rw [hv_eq]
      have h := ((hasDerivAt_inv (hz_ne y hy)).hasFDerivAt.restrictScalars ℝ).comp y zL.hasFDerivAt
      refine h.congr_fderiv ?_
      ext w; simp; ring
    have hp0_eq : planarPartial 0 v =ᶠ[𝓝 x] fun y ↦ -(zL y ^ 2)⁻¹ := by
      filter_upwards [hopen.mem_nhds hx] with y hy
      rw [(hfd1 y hy).planarPartial 0]; simp [hzL_apply]
    have hp1_eq : planarPartial 1 v =ᶠ[𝓝 x] fun y ↦ -(Complex.I * (zL y ^ 2)⁻¹) := by
      filter_upwards [hopen.mem_nhds hx] with y hy
      rw [(hfd1 y hy).planarPartial 1]; simp [hzL_apply]; ring
    have hsq_d : HasFDerivAt (fun y ↦ (zL y ^ 2)⁻¹) ((-2 * (zL x ^ 3)⁻¹) • zL) x := by
      have hz := hz_ne x hx
      have h2 : HasDerivAt (fun z : ℂ ↦ z ^ 2) (2 * zL x) (zL x) := by
        simpa using (hasDerivAt_id' (zL x)).fun_pow 2
      have h := ((h2.inv (pow_ne_zero 2 hz)).hasFDerivAt.restrictScalars ℝ).comp x zL.hasFDerivAt
      refine h.congr_fderiv ?_
      ext w; simp; field_simp [hz]
    have h00 : planarPartial 0 (planarPartial 0 v) x = 2 * (zL x ^ 3)⁻¹ := by
      rw [planarPartial_congr_nhds 0 hp0_eq, planarPartial_neg, hsq_d.planarPartial 0]
      simp [hzL_apply]
    have h11 : planarPartial 1 (planarPartial 1 v) x = -2 * (zL x ^ 3)⁻¹ := by
      rw [planarPartial_congr_nhds 1 hp1_eq, planarPartial_neg, planarPartial_const_mul,
        hsq_d.planarPartial 1]
      simp only [smul_apply, hzL_apply, smul_eq_mul, planarBasis_apply]
      norm_num
      linear_combination 2 * (((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) ^ 3)⁻¹ * Complex.I_mul_I
    rw [planarScalarLaplacian_def, h00, h11]; simp
  · rw [Metric.tendsto_nhds]; intro ε hε
    change {x | dist (Real.sqrt ‖x‖ * ‖v x‖) 0 < ε} ∈ cocompact (EuclideanSpace ℝ (Fin 2))
    rw [Filter.mem_cocompact]
    refine ⟨Metric.closedBall 0 (ε⁻¹ ^ 2 + 1), isCompact_closedBall _ _, fun x hx ↦ ?_⟩
    simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
    have hx_pos : 0 < ‖x‖ := by linarith [sq_nonneg ε⁻¹]
    have hs_pos : 0 < Real.sqrt ‖x‖ := Real.sqrt_pos.mpr hx_pos
    have hprod : Real.sqrt ‖x‖ * ‖v x‖ = (Real.sqrt ‖x‖)⁻¹ := by
      rw [show ‖v x‖ = ‖x‖⁻¹ by rw [hv_eq, norm_inv, hz_norm]]
      have hsq : Real.sqrt ‖x‖ * Real.sqrt ‖x‖ = ‖x‖ := Real.mul_self_sqrt hx_pos.le
      calc Real.sqrt ‖x‖ * ‖x‖⁻¹
          = Real.sqrt ‖x‖ * (Real.sqrt ‖x‖ * Real.sqrt ‖x‖)⁻¹ := by rw [hsq]
        _ = (Real.sqrt ‖x‖)⁻¹ := by field_simp [hs_pos.ne']
    change dist (Real.sqrt ‖x‖ * ‖v x‖) 0 < ε
    rw [Real.dist_eq, sub_zero, hprod, abs_of_pos (inv_pos.mpr hs_pos),
      inv_lt_iff_one_lt_mul₀ hs_pos]
    have : ε⁻¹ < Real.sqrt ‖x‖ := by
      rw [← Real.sqrt_sq (inv_nonneg.mpr hε.le)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    calc (1 : ℝ) = ε * ε⁻¹ := (mul_inv_cancel₀ hε.ne').symm
      _ < ε * Real.sqrt ‖x‖ := mul_lt_mul_of_pos_left this hε
  · dsimp only [v]; simp [planarRealVecMk_zero_apply, planarRealVecMk_one_apply]

end Witnesses

end Elasticity
