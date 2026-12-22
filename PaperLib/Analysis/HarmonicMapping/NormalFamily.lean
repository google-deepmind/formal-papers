/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.HarmonicMapping.Basic
public import PaperLib.Analysis.SeveralComplexVariables.Marty

import PaperLib.Analysis.HarmonicMapping.BoundaryDisc
import PaperLib.Analysis.HarmonicMapping.Lewy
import PaperLib.Analysis.SeveralComplexVariables.Zalcman
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.InnerProductSpace.Harmonic.Convergence
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Harmonic Spherical Derivative, Harmonic Normal Families, and Harmonic Hurwitz Theorem

This module develops normal-family theory for planar harmonic mappings `ℂ → ℂ`, building on
`Complex.maxDirectionalStretch`, `Complex.IsSensePreservingOn`, and `Complex.riemannSphereMap`.

## Main declarations

* `Complex.harmonicSphericalDeriv`, `Complex.harmonicSphericalDeriv_add_conj`,
  `Complex.harmonicSphericalDeriv_eq_sphericalDeriv`, `Complex.harmonicSphericalDeriv_comp_affine`,
  `Complex.harmonicSphericalDeriv_conj`,
  `Complex.norm_fderiv_riemannSphereMap_comp_le_harmonicSphericalDeriv`: the harmonic spherical
  derivative `Λ_f(z) / (1 + ‖f z‖^2)`, its decomposed formula `(‖h'‖ + ‖g'‖) / (1 + ‖f‖^2)`,
  coincidence with `Complex.sphericalDeriv` for holomorphic functions, affine rescaling and
  conjugation laws, and chordal derivative bound.
* `Complex.IsHarmonicNormalFamilyOn`, `Complex.isHarmonicNormalFamilyOn_conj_iff`,
  `Complex.harmonicOnNhd_of_tendstoLocallyUniformlyOn_complex`,
  `Complex.harmonicOnNhd_of_tendstoLocallyUniformlyOn_riemannSphereMap`,
  `Complex.isHarmonicNormalFamilyOn_of_bounded_harmonicSphericalDeriv`,
  `Complex.bounded_harmonicSphericalDeriv_of_isHarmonicNormalFamilyOn_of_differentiableOn`,
  `Complex.exists_subseq_marty_harmonic_entire_of_eventually`: spherical normality of sequences of
  planar harmonic mappings, closedness of harmonicity under locally uniform convergence, Marty's
  criterion (Deng–Ponnusamy–Qiao 2020) including the holomorphic necessity converse, and
  Cantor-diagonal exhaustion on `ℂ`.
* `Complex.hurwitz_exists_zero_of_isSensePreservingOn`,
  `Complex.hurwitz_iff_clusterPt_zero_of_isSensePreservingOn`: Hurwitz's theorem for locally
  uniformly convergent sequences of sense-preserving harmonic mappings (Duren 2004).
* `Complex.isHarmonicNormalFamilyOn_id`, `Complex.not_isHarmonicNormalFamilyOn_nat_mul`: positive
  and sharpness witnesses.

## References

* Nisha Bohra, Gopal Datt, Ritesh Pal, *Lappan's five-point theorem for {\phi}-Normal Harmonic
  Mappings*, arXiv:2408.05809 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter InnerProductSpace Metric Set Topology
open scoped ComplexConjugate

namespace Complex

/-! ### Harmonic spherical derivative -/

section HarmonicSphericalDeriv

/-- The **harmonic spherical derivative** `f^♯(z) = Λ_f(z) / (1 + ‖f z‖^2)` of `f : ℂ → ℂ`
at `z`, where `Λ_f(z) = ‖∂_z f(z)‖ + ‖∂_{\bar z} f(z)‖` is `Complex.maxDirectionalStretch`. -/
noncomputable def harmonicSphericalDeriv (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  maxDirectionalStretch f z / (1 + ‖f z‖ ^ 2)

/-- Function-level unfolding of `Complex.harmonicSphericalDeriv`. -/
lemma harmonicSphericalDeriv_def (f : ℂ → ℂ) :
    harmonicSphericalDeriv f = fun z ↦ maxDirectionalStretch f z / (1 + ‖f z‖ ^ 2) := by
  rfl

/-- Pointwise evaluation of `Complex.harmonicSphericalDeriv`. -/
@[simp, grind =]
lemma harmonicSphericalDeriv_apply (f : ℂ → ℂ) (z : ℂ) :
    harmonicSphericalDeriv f z = maxDirectionalStretch f z / (1 + ‖f z‖ ^ 2) := by
  rfl

/-- Nonnegativity of `Complex.harmonicSphericalDeriv`. -/
lemma harmonicSphericalDeriv_nonneg (f : ℂ → ℂ) (z : ℂ) : 0 ≤ harmonicSphericalDeriv f z := by
  rw [harmonicSphericalDeriv_apply]
  exact div_nonneg (maxDirectionalStretch_nonneg f z) (by positivity)

/-- On a canonical decomposition `h + conj g` with `h, g` complex-differentiable at `z`,
`harmonicSphericalDeriv` equals `(‖deriv h z‖ + ‖deriv g z‖) / (1 + ‖h z + conj (g z)‖^2)`. -/
theorem harmonicSphericalDeriv_add_conj {h g : ℂ → ℂ} {z : ℂ}
    (hh : DifferentiableAt ℂ h z) (hg : DifferentiableAt ℂ g z) :
    harmonicSphericalDeriv (fun w ↦ h w + conj (g w)) z =
      (‖deriv h z‖ + ‖deriv g z‖) / (1 + ‖h z + conj (g z)‖ ^ 2) := by
  rw [harmonicSphericalDeriv_apply, maxDirectionalStretch_add_conj hh hg]

/-- For a complex-differentiable function `f` at `z`, `harmonicSphericalDeriv f z` coincides with
`Complex.sphericalDeriv f z`. -/
theorem harmonicSphericalDeriv_eq_sphericalDeriv {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) :
    harmonicSphericalDeriv f z = sphericalDeriv f z := by
  rw [harmonicSphericalDeriv_apply, maxDirectionalStretch_apply,
    planarWirtingerDeriv_of_differentiableAt hf,
    planarWirtingerDerivBar_of_differentiableAt hf, norm_zero, add_zero,
    sphericalDeriv_complex_eq]

private lemma planarWirtingerDeriv_comp_holo {f φ : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f (φ z)) (hφ : DifferentiableAt ℂ φ z) :
    planarWirtingerDeriv (f ∘ φ) z = planarWirtingerDeriv f (φ z) * deriv φ z := by
  rw [planarWirtingerDeriv_comp hf (hφ.restrictScalars ℝ),
    planarWirtingerDeriv_of_differentiableAt hφ,
    planarWirtingerDerivBar_of_differentiableAt hφ, map_zero, mul_zero, add_zero]

private lemma planarWirtingerDerivBar_comp_holo {f φ : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f (φ z)) (hφ : DifferentiableAt ℂ φ z) :
    planarWirtingerDerivBar (f ∘ φ) z =
      planarWirtingerDerivBar f (φ z) * conj (deriv φ z) := by
  rw [planarWirtingerDerivBar_comp hf (hφ.restrictScalars ℝ),
    planarWirtingerDeriv_of_differentiableAt hφ,
    planarWirtingerDerivBar_of_differentiableAt hφ, mul_zero, zero_add]

/-- Affine rescaling law for `Complex.harmonicSphericalDeriv`: if `f` is `ℝ`-differentiable at
`z₀ + ρ * ζ`, then `(fun w ↦ f (z₀ + ρ * w))^♯(ζ) = ‖ρ‖ * f^♯(z₀ + ρ * ζ)`. -/
theorem harmonicSphericalDeriv_comp_affine {f : ℂ → ℂ} {z₀ : ℂ} (ρ : ℂ) {ζ : ℂ}
    (hf : DifferentiableAt ℝ f (z₀ + ρ * ζ)) :
    harmonicSphericalDeriv (fun w ↦ f (z₀ + ρ * w)) ζ =
      ‖ρ‖ * harmonicSphericalDeriv f (z₀ + ρ * ζ) := by
  let φ : ℂ → ℂ := fun w ↦ z₀ + ρ * w
  have hφ_has : HasDerivAt φ ρ ζ := by
    simpa [φ] using ((hasDerivAt_id ζ).const_mul ρ).const_add z₀
  have hφ_diff : DifferentiableAt ℂ φ ζ := hφ_has.differentiableAt
  have hder : deriv φ ζ = ρ := hφ_has.deriv
  have h1 : planarWirtingerDeriv (fun w ↦ f (z₀ + ρ * w)) ζ =
      planarWirtingerDeriv f (z₀ + ρ * ζ) * ρ := by
    have hcomp : (fun w ↦ f (z₀ + ρ * w)) = f ∘ φ := rfl
    rw [hcomp, planarWirtingerDeriv_comp_holo (φ := φ) hf hφ_diff, hder]
  have h2 : planarWirtingerDerivBar (fun w ↦ f (z₀ + ρ * w)) ζ =
      planarWirtingerDerivBar f (z₀ + ρ * ζ) * conj ρ := by
    have hcomp : (fun w ↦ f (z₀ + ρ * w)) = f ∘ φ := rfl
    rw [hcomp, planarWirtingerDerivBar_comp_holo (φ := φ) hf hφ_diff, hder]
  rw [harmonicSphericalDeriv_apply, harmonicSphericalDeriv_apply, maxDirectionalStretch_apply,
    maxDirectionalStretch_apply, h1, h2, norm_mul, norm_mul, norm_conj]
  ring

/-- Complex conjugation preserves `harmonicSphericalDeriv` at points of `ℝ`-differentiability. -/
theorem harmonicSphericalDeriv_conj {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    harmonicSphericalDeriv (fun w ↦ conj (f w)) z = harmonicSphericalDeriv f z := by
  have hcomp : (fun w ↦ conj (f w)) = (conj : ℂ → ℂ) ∘ f := rfl
  have hconj : DifferentiableAt ℝ (conj : ℂ → ℂ) (f z) := conjCLE.differentiableAt
  have h1 : planarWirtingerDeriv (fun w ↦ conj (f w)) z =
      conj (planarWirtingerDerivBar f z) := by
    rw [hcomp, planarWirtingerDeriv_comp hconj hf, planarWirtingerDeriv_conj,
      planarWirtingerDerivBar_conj, zero_mul, one_mul, zero_add]
  have h2 : planarWirtingerDerivBar (fun w ↦ conj (f w)) z =
      conj (planarWirtingerDeriv f z) := by
    rw [hcomp, planarWirtingerDerivBar_comp hconj hf, planarWirtingerDeriv_conj,
      planarWirtingerDerivBar_conj, zero_mul, one_mul, zero_add]
  rw [harmonicSphericalDeriv_apply, harmonicSphericalDeriv_apply, maxDirectionalStretch_apply,
    maxDirectionalStretch_apply, h1, h2, norm_conj, norm_conj, norm_conj, add_comm]

/-- Operator norm of `fderiv ℝ f z` equals `Complex.maxDirectionalStretch f z`. -/
theorem norm_fderiv_real_eq_maxDirectionalStretch (f : ℂ → ℂ) (z : ℂ) :
    ‖fderiv ℝ f z‖ = maxDirectionalStretch f z := by
  have hS : sSup ((fun v : ℂ ↦ ‖fderiv ℝ f z v‖) '' sphere (0 : ℂ) 1) = ‖fderiv ℝ f z‖ :=
    ContinuousLinearMap.sSup_sphere_eq_norm (fderiv ℝ f z)
  have hG := (isGreatest_norm_fderiv_sphere_one f z).csSup_eq
  exact hS.symm.trans hG

/-- **Chordal derivative bound for planar maps**: if `f : ℂ → ℂ` is `ℝ`-differentiable at `z`,
then `‖fderiv ℝ (riemannSphereMap ∘ f) z‖ ≤ 2 * harmonicSphericalDeriv f z`. -/
theorem norm_fderiv_riemannSphereMap_comp_le_harmonicSphericalDeriv {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) :
    ‖fderiv ℝ (riemannSphereMap ∘ f) z‖ ≤ 2 * harmonicSphericalDeriv f z := by
  have hS : DifferentiableAt ℝ riemannSphereMap (f z) :=
    (norm_fderiv_riemannSphereMap_apply (f z) 0).1
  have hcomp : fderiv ℝ (riemannSphereMap ∘ f) z =
      (fderiv ℝ riemannSphereMap (f z)).comp (fderiv ℝ f z) :=
    fderiv_comp z hS hf
  rw [hcomp, harmonicSphericalDeriv_apply, ← norm_fderiv_real_eq_maxDirectionalStretch]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [ContinuousLinearMap.comp_apply, (norm_fderiv_riemannSphereMap_apply (f z) (fderiv ℝ f z v)).2]
  have hle := (fderiv ℝ f z).le_opNorm v
  have hden : 0 < 1 + ‖f z‖ ^ 2 := by positivity
  calc
    2 * ‖fderiv ℝ f z v‖ / (1 + ‖f z‖ ^ 2)
      ≤ 2 * (‖fderiv ℝ f z‖ * ‖v‖) / (1 + ‖f z‖ ^ 2) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity)) hden.le
    _ = 2 * (‖fderiv ℝ f z‖ / (1 + ‖f z‖ ^ 2)) * ‖v‖ := by ring

end HarmonicSphericalDeriv

/-! ### Harmonic normal families and locally uniform harmonic limits -/

section HarmonicNormalFamily

/-- A sequence `f : ℕ → ℂ → ℂ` is a **normal family in the spherical metric on `U`** if every
subsequence `f ∘ ψ` (`StrictMono ψ`) admits a further subsequence `f ∘ ψ ∘ φ` (`StrictMono φ`)
whose stereographic compositions `riemannSphereMap ∘ f (ψ (φ k))` converge locally uniformly on
`U` to a continuous map `H : ℂ → EuclideanSpace ℝ (Fin 3)` taking values in the unit sphere. -/
def IsHarmonicNormalFamilyOn (f : ℕ → ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∀ ψ : ℕ → ℕ, StrictMono ψ →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ H : ℂ → EuclideanSpace ℝ (Fin 3),
        ContinuousOn H U ∧
        (∀ z ∈ U, H z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
        TendstoLocallyUniformlyOn (fun k ↦ riemannSphereMap ∘ f (ψ (φ k))) H atTop U

/-- Definitional unfolding of `Complex.IsHarmonicNormalFamilyOn`. -/
lemma isHarmonicNormalFamilyOn_def (f : ℕ → ℂ → ℂ) (U : Set ℂ) :
    IsHarmonicNormalFamilyOn f U =
      (∀ ψ : ℕ → ℕ, StrictMono ψ →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          ∃ H : ℂ → EuclideanSpace ℝ (Fin 3),
            ContinuousOn H U ∧
            (∀ z ∈ U, H z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
            TendstoLocallyUniformlyOn (fun k ↦ riemannSphereMap ∘ f (ψ (φ k))) H atTop U) := by
  rfl

/-- Logical characterization of `Complex.IsHarmonicNormalFamilyOn`. -/
@[simp, grind =]
lemma isHarmonicNormalFamilyOn_iff (f : ℕ → ℂ → ℂ) (U : Set ℂ) :
    IsHarmonicNormalFamilyOn f U ↔
      ∀ ψ : ℕ → ℕ, StrictMono ψ →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          ∃ H : ℂ → EuclideanSpace ℝ (Fin 3),
            ContinuousOn H U ∧
            (∀ z ∈ U, H z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
            TendstoLocallyUniformlyOn (fun k ↦ riemannSphereMap ∘ f (ψ (φ k))) H atTop U := by
  rfl

/-- Normality is preserved under extracting a subsequence. -/
theorem IsHarmonicNormalFamilyOn.comp_strictMono {f : ℕ → ℂ → ℂ} {U : Set ℂ}
    (hf : IsHarmonicNormalFamilyOn f U) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    IsHarmonicNormalFamilyOn (fun k ↦ f (ψ k)) U := by
  intro τ hτ
  exact hf (ψ ∘ τ) (hψ.comp hτ)

/-- Normality is inherited by subsets. -/
theorem IsHarmonicNormalFamilyOn.mono {f : ℕ → ℂ → ℂ} {U V : Set ℂ}
    (hf : IsHarmonicNormalFamilyOn f U) (hVU : V ⊆ U) :
    IsHarmonicNormalFamilyOn f V := by
  intro ψ hψ
  obtain ⟨φ, hφ, H, hH_cont, hH_sph, hconv⟩ := hf ψ hψ
  exact ⟨φ, hφ, H, hH_cont.mono hVU, fun z hz ↦ hH_sph z (hVU hz), hconv.mono hVU⟩

private noncomputable def reflectCoord2CLM :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun x ↦ !₂[x 0, x 1, -x 2]
      map_add' := fun x y ↦ by
        ext i
        fin_cases i
        · simp
        · simp
        · simp; ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }
  { toLinearMap := L
    cont := L.continuous_of_finiteDimensional }

private lemma reflectCoord2CLM_norm (x : EuclideanSpace ℝ (Fin 3)) :
    ‖reflectCoord2CLM x‖ = ‖x‖ := by
  have hsq : ‖reflectCoord2CLM x‖ ^ 2 = ‖x‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three]
    change x 0 ^ 2 + x 1 ^ 2 + (-x 2) ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
    ring
  nlinarith [norm_nonneg (reflectCoord2CLM x), norm_nonneg x]

private lemma reflectCoord2CLM_riemannSphereMap (w : ℂ) :
    reflectCoord2CLM (riemannSphereMap w) = riemannSphereMap (conj w) := by
  ext i
  fin_cases i
  · change riemannSphereMap w 0 = riemannSphereMap (conj w) 0
    simp only [riemannSphereMap_apply_zero, norm_conj]
  · change riemannSphereMap w 1 = riemannSphereMap (conj w) 1
    simp only [riemannSphereMap_apply_one, conj_re, norm_conj]
  · change -riemannSphereMap w 2 = riemannSphereMap (conj w) 2
    simp only [riemannSphereMap_apply_two, conj_im, norm_conj]
    ring

/-- Postcomposition with complex conjugation preserves `Complex.IsHarmonicNormalFamilyOn`. -/
theorem isHarmonicNormalFamilyOn_conj_iff {f : ℕ → ℂ → ℂ} {U : Set ℂ} :
    IsHarmonicNormalFamilyOn (fun n z ↦ conj (f n z)) U ↔ IsHarmonicNormalFamilyOn f U := by
  have transfer : ∀ g : ℕ → ℂ → ℂ, IsHarmonicNormalFamilyOn g U →
      IsHarmonicNormalFamilyOn (fun n z ↦ conj (g n z)) U := by
    intro g hg ψ hψ
    obtain ⟨φ, hφ, H, hH_cont, hH_sph, hconv⟩ := hg ψ hψ
    refine ⟨φ, hφ, reflectCoord2CLM ∘ H, reflectCoord2CLM.continuous.comp_continuousOn hH_cont,
      fun z hz ↦ ?_, ?_⟩
    · rw [Function.comp_apply, mem_sphere_zero_iff_norm, reflectCoord2CLM_norm]
      exact mem_sphere_zero_iff_norm.mp (hH_sph z hz)
    · have h1 := reflectCoord2CLM.uniformContinuous.comp_tendstoLocallyUniformlyOn hconv
      refine h1.congr fun k z _ ↦ ?_
      simp [Function.comp, reflectCoord2CLM_riemannSphereMap]
  constructor
  · intro h
    have h2 := transfer _ h
    simpa [conj_conj] using h2
  · exact transfer f

/-- **Locally uniform limits of planar complex-valued harmonic mappings are harmonic.** -/
theorem harmonicOnNhd_of_tendstoLocallyUniformlyOn_complex {ι : Type*} {l : Filter ι} [l.NeBot]
    {U : Set ℂ} (hU : IsOpen U) {F : ι → ℂ → ℂ} {f : ℂ → ℂ}
    (hF : ∀ᶠ i in l, HarmonicOnNhd (F i) U) (hlim : TendstoLocallyUniformlyOn F f l U) :
    HarmonicOnNhd f U := by
  have hre : HarmonicOnNhd (fun z ↦ (f z).re) U := by
    refine TauCeti.harmonicOnNhd_of_tendstoLocallyUniformlyOn hU
      (hF.mono fun i hi z hz ↦ (hi z hz).comp_CLM reCLM) ?_
    exact reCLM.uniformContinuous.comp_tendstoLocallyUniformlyOn hlim
  have him : HarmonicOnNhd (fun z ↦ (f z).im) U := by
    refine TauCeti.harmonicOnNhd_of_tendstoLocallyUniformlyOn hU
      (hF.mono fun i hi z hz ↦ (hi z hz).comp_CLM imCLM) ?_
    exact imCLM.uniformContinuous.comp_tendstoLocallyUniformlyOn hlim
  let imCLM_toC : ℝ →L[ℝ] ℂ := (ContinuousLinearMap.id ℝ ℝ).smulRight I
  have hcomb : HarmonicOnNhd (fun z ↦ ofRealCLM ((f z).re) + imCLM_toC ((f z).im)) U := by
    intro z hz
    exact ((hre z hz).comp_CLM ofRealCLM).add ((him z hz).comp_CLM imCLM_toC)
  refine fun z hz ↦ (harmonicAt_congr_nhds (Eventually.of_forall fun w ↦ ?_)).mp (hcomb z hz)
  simp [imCLM_toC, Complex.re_add_im]

private noncomputable def sphereInvNorth (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ((x 1 / (1 - x 0) : ℝ) : ℂ) + ((x 2 / (1 - x 0) : ℝ) : ℂ) * Complex.I

private lemma euclidean3_norm_sq_eq (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three]

private lemma sphereInvNorth_riemannSphereMap (w : ℂ) :
    sphereInvNorth (riemannSphereMap w) = w := by
  have hden : ‖w‖ ^ 2 + 1 ≠ 0 := by positivity
  have hsub : 1 - riemannSphereMap w 0 = 2 / (‖w‖ ^ 2 + 1) := by
    rw [riemannSphereMap_apply_zero]
    field_simp [hden]
    ring
  apply Complex.ext <;>
    simp only [sphereInvNorth, riemannSphereMap_apply_one, riemannSphereMap_apply_two, hsub,
      Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im, mul_one,
      zero_add] <;>
    field_simp [hden]

private lemma continuousOn_sphereInvNorth :
    ContinuousOn sphereInvNorth {x : EuclideanSpace ℝ (Fin 3) | x 0 < 1} := by
  have hcoord (i : Fin 3) : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x i) :=
    PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i
  have hu : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1 / (1 - x 0))
      {x : EuclideanSpace ℝ (Fin 3) | x 0 < 1} :=
    ContinuousOn.div (hcoord 1).continuousOn (continuous_const.sub (hcoord 0)).continuousOn
      fun x hx ↦ sub_ne_zero.mpr (ne_of_gt hx)
  have hv : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2 / (1 - x 0))
      {x : EuclideanSpace ℝ (Fin 3) | x 0 < 1} :=
    ContinuousOn.div (hcoord 2).continuousOn (continuous_const.sub (hcoord 0)).continuousOn
      fun x hx ↦ sub_ne_zero.mpr (ne_of_gt hx)
  exact (Complex.continuous_ofReal.comp_continuousOn hu).add
    ((Complex.continuous_ofReal.comp_continuousOn hv).mul continuousOn_const)

/-- On the open locus `V := {z ∈ U | H z ≠ !₂[1, 0, 0]}` where a spherical limit `H` of harmonic
mappings `F k` avoids the north pole, `F k` converges locally uniformly in `ℂ` to a harmonic
mapping `g` on `V` lifting `H` (`riemannSphereMap (g z) = H z`). -/
theorem harmonicOnNhd_of_tendstoLocallyUniformlyOn_riemannSphereMap
    {U : Set ℂ} (hU : IsOpen U) {F : ℕ → ℂ → ℂ} {H : ℂ → EuclideanSpace ℝ (Fin 3)}
    (hF : ∀ᶠ k in atTop, HarmonicOnNhd (F k) U) (hH_cont : ContinuousOn H U)
    (hH_sph : ∀ z ∈ U, H z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hconv : TendstoLocallyUniformlyOn (fun k ↦ riemannSphereMap ∘ F k) H atTop U) :
    let V : Set ℂ := {z ∈ U | H z ≠ !₂[1, 0, 0]}
    IsOpen V ∧ ∃ g : ℂ → ℂ, HarmonicOnNhd g V ∧ TendstoLocallyUniformlyOn F g atTop V ∧
      ∀ z ∈ V, riemannSphereMap (g z) = H z := by
  let V : Set ℂ := {z ∈ U | H z ≠ !₂[1, 0, 0]}
  have hV_open : IsOpen V := by
    have hEq : V = U ∩ H ⁻¹' {!₂[1, 0, 0]}ᶜ := by ext z; simp [V]
    rw [hEq]
    exact hH_cont.isOpen_inter_preimage hU isClosed_singleton.isOpen_compl
  have hcoord (i : Fin 3) : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x i) :=
    PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i
  have hlt1 : ∀ z ∈ V, (H z 0 : ℝ) < 1 := fun z hz ↦ by
    have hnorm1 : ‖H z‖ ^ 2 = 1 := by
      rw [mem_sphere_zero_iff_norm.mp (hH_sph z hz.1), one_pow]
    rw [euclidean3_norm_sq_eq] at hnorm1
    by_contra hge
    push Not at hge
    have hx0 : (H z 0 : ℝ) = 1 := by nlinarith [sq_nonneg (H z 1), sq_nonneg (H z 2)]
    rw [hx0] at hnorm1
    have hx1 : (H z 1 : ℝ) = 0 := by nlinarith [sq_nonneg (H z 1), sq_nonneg (H z 2)]
    have hx2 : (H z 2 : ℝ) = 0 := by nlinarith [sq_nonneg (H z 1), sq_nonneg (H z 2)]
    refine hz.2 ?_
    ext i
    fin_cases i <;> simp [hx0, hx1, hx2]
  have hconv_V : TendstoLocallyUniformlyOn F (sphereInvNorth ∘ H) atTop V := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hV_open]
    intro K hKV hK
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp [TendstoUniformlyOn]
    have hKU : K ⊆ U := hKV.trans (fun _ hz ↦ hz.1)
    have hcont0 : ContinuousOn (fun z ↦ (H z 0 : ℝ)) K :=
      (hcoord 0).comp_continuousOn (hH_cont.mono hKU)
    obtain ⟨z_max, hz_max_K, hmax⟩ := hK.exists_isMaxOn hKne hcont0
    have hzmax_lt : (H z_max 0 : ℝ) < 1 := hlt1 z_max (hKV hz_max_K)
    let c : ℝ := ((H z_max 0 : ℝ) + 1) / 2
    have hclt : c < 1 := by dsimp only [c]; linarith [hzmax_lt]
    have hcmax : ∀ z ∈ K, (H z 0 : ℝ) ≤ c := fun z hz ↦ by
      have hhz : (H z 0 : ℝ) ≤ H z_max 0 := hmax hz
      dsimp only [c]
      linarith [hhz, hzmax_lt]
    let C : Set (EuclideanSpace ℝ (Fin 3)) :=
      {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ ≤ 1 ∧ x 0 ≤ c}
    have hC_cpt : IsCompact C := by
      refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).of_isClosed_subset ?_
        (fun x hx ↦ mem_closedBall_zero_iff.mpr hx.1)
      exact isClosed_le continuous_norm continuous_const |>.inter
        (isClosed_le (hcoord 0) continuous_const)
    have hN_unif : UniformContinuousOn sphereInvNorth C :=
      hC_cpt.uniformContinuousOn_of_continuous
        (continuousOn_sphereInvNorth.mono fun x hx ↦ hx.2.trans_lt hclt)
    have hunif_sph := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hconv K hKU hK
    have hev_C : ∀ᶠ k in atTop, MapsTo (riemannSphereMap ∘ F k) K C := by
      let δ : ℝ := (1 - (H z_max 0 : ℝ)) / 2
      have hδ : 0 < δ := by dsimp only [δ]; linarith [hzmax_lt]
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif_sph δ hδ] with k hk z hz
      refine ⟨(norm_riemannSphereMap _).le, ?_⟩
      have h0 : |(H z 0 : ℝ) - riemannSphereMap (F k z) 0| < δ := by
        calc
          |(H z 0 : ℝ) - riemannSphereMap (F k z) 0|
            = ‖(H z - riemannSphereMap (F k z)) 0‖ := rfl
          _ ≤ ‖H z - riemannSphereMap (F k z)‖ := PiLp.norm_apply_le _ 0
          _ < δ := hk z hz
      have h0_lt := (abs_lt.mp h0).1
      have hHz : (H z 0 : ℝ) ≤ H z_max 0 := hmax hz
      dsimp only [c, δ, Function.comp] at h0_lt ⊢
      linarith [h0_lt, hHz]
    have hmaps_H : MapsTo H K C := fun z hz ↦
      ⟨(mem_sphere_zero_iff_norm.mp (hH_sph z (hKU hz))).le, hcmax z hz⟩
    have hlim_g : TendstoUniformlyOn (fun k ↦ sphereInvNorth ∘ riemannSphereMap ∘ F k)
        (sphereInvNorth ∘ H) atTop K := by
      rw [Metric.tendstoUniformlyOn_iff] at hunif_sph ⊢
      intro ε hε
      obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp hN_unif ε hε
      filter_upwards [hunif_sph δ hδ, hev_C] with k hk hmk z hz
      exact hδ_uc (H z) (hmaps_H hz) _ (hmk hz) (hk z hz)
    exact hlim_g.congr (Eventually.of_forall fun k z _ ↦
      sphereInvNorth_riemannSphereMap (F k z))
  have hFV : ∀ᶠ k in atTop, HarmonicOnNhd (F k) V :=
    hF.mono fun k hk ↦ hk.mono fun _ hz ↦ hz.1
  have hg_harm : HarmonicOnNhd (sphereInvNorth ∘ H) V :=
    harmonicOnNhd_of_tendstoLocallyUniformlyOn_complex hV_open hFV hconv_V
  have hg_lift : ∀ z ∈ V, riemannSphereMap ((sphereInvNorth ∘ H) z) = H z := fun z hz ↦ by
    have hsph_cont : Continuous riemannSphereMap := continuous_iff_continuousAt.mpr fun w ↦
      (norm_fderiv_riemannSphereMap_apply w 0).1.continuousAt
    have h1 : Tendsto (fun k ↦ riemannSphereMap (F k z)) atTop
        (𝓝 (riemannSphereMap ((sphereInvNorth ∘ H) z))) :=
      (hsph_cont.tendsto _).comp (hconv_V.tendsto_at hz)
    exact tendsto_nhds_unique h1 (hconv.tendsto_at hz.1)
  exact ⟨hV_open, sphereInvNorth ∘ H, hg_harm, hconv_V, hg_lift⟩

end HarmonicNormalFamily

/-! ### Marty's sufficient criterion and entire exhaustion for harmonic mappings -/

section HarmonicMarty

private lemma equicontinuousOn_riemannSphereMap_comp_harmonic {U : Set ℂ} (hU : IsOpen U)
    {f : ℕ → ℂ → ℂ} (hf : ∀ n, HarmonicOnNhd (f n) U)
    (hbd : ∀ K ⊆ U, IsCompact K → ∃ M : ℝ, ∀ n, ∀ z ∈ K, harmonicSphericalDeriv (f n) z ≤ M) :
    EquicontinuousOn (fun n ↦ riemannSphereMap ∘ f n) U := by
  intro z₀ hz₀
  refine EquicontinuousAt.equicontinuousWithinAt ?_ U
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  obtain ⟨M, hM⟩ := hbd (closedBall z₀ (r / 2))
    (closedBall_subset_ball (by linarith) |>.trans hball) (isCompact_closedBall z₀ (r / 2))
  have hM0 : 0 ≤ M :=
    le_trans (harmonicSphericalDeriv_nonneg _ _) (hM 0 z₀ (mem_closedBall_self (by positivity)))
  refine Metric.equicontinuousAt_of_continuity_modulus (fun z ↦ 2 * M * dist z₀ z) ?_
    (fun n ↦ riemannSphereMap ∘ f n) ?_
  · have hcont : Continuous fun z : ℂ ↦ 2 * M * dist z₀ z :=
      continuous_const.mul (continuous_const.dist continuous_id)
    simpa using hcont.tendsto z₀
  · filter_upwards [ball_mem_nhds z₀ (half_pos hr)] with z hz n
    have hsub : ball z₀ (r / 2) ⊆ U :=
      (ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))).trans hball
    have hdiff : ∀ x ∈ ball z₀ (r / 2), DifferentiableAt ℝ (riemannSphereMap ∘ f n) x := by
      intro x hx
      have hfx : DifferentiableAt ℝ (f n) x :=
        (hf n x (hsub hx)).1.differentiableAt two_ne_zero
      exact (norm_fderiv_riemannSphereMap_apply (f n x) 0).1.comp x hfx
    have hnorm_le : ∀ x ∈ ball z₀ (r / 2),
        ‖fderiv ℝ (riemannSphereMap ∘ f n) x‖ ≤ 2 * M := by
      intro x hx
      have hfx : DifferentiableAt ℝ (f n) x :=
        (hf n x (hsub hx)).1.differentiableAt two_ne_zero
      exact (norm_fderiv_riemannSphereMap_comp_le_harmonicSphericalDeriv hfx).trans
        (mul_le_mul_of_nonneg_left (hM n x (ball_subset_closedBall hx)) (by positivity))
    have hmv := (convex_ball z₀ (r / 2)).norm_image_sub_le_of_norm_fderiv_le hdiff hnorm_le
      hz (mem_ball_self (half_pos hr))
    simpa [dist_eq_norm] using hmv

private lemma exists_subseq_sphere_limit_harmonic {U : Set ℂ} (hU : IsOpen U)
    {f : ℕ → ℂ → ℂ} (hf : ∀ n, HarmonicOnNhd (f n) U)
    (hbd : ∀ K ⊆ U, IsCompact K → ∃ M : ℝ, ∀ n, ∀ z ∈ K, harmonicSphericalDeriv (f n) z ≤ M) :
    ∃ φ : ℕ → ℕ, ∃ H : ℂ → EuclideanSpace ℝ (Fin 3),
      StrictMono φ ∧ ContinuousOn H U ∧ (∀ z ∈ U, H z ∈ Metric.sphere 0 1) ∧
        TendstoLocallyUniformlyOn (fun k ↦ riemannSphereMap ∘ f (φ k)) H atTop U := by
  classical
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  let Fsph : ℕ → C(U, EuclideanSpace ℝ (Fin 3)) := fun n ↦
    ⟨U.domRestrict (riemannSphereMap ∘ f n),
      ((equicontinuousOn_riemannSphereMap_comp_harmonic hU hf hbd).continuousOn n).domRestrict⟩
  have heq : Equicontinuous fun n ↦ ⇑(Fsph n) :=
    (equicontinuous_restrict_iff (fun n ↦ riemannSphereMap ∘ f n)).mpr
      (equicontinuousOn_riemannSphereMap_comp_harmonic hU hf hbd)
  have hcpt : IsCompact (closure (range Fsph)) :=
    ArzelaAscoli.isCompact_closure_range_of_equicontinuous heq fun x ↦
      ⟨Metric.sphere 0 1, isCompact_sphere 0 1, fun n ↦ riemannSphereMap_mem_sphere (f n x)⟩
  obtain ⟨H0, -, φ, hφ, hlim⟩ := hcpt.tendsto_subseq (x := Fsph) fun n ↦ subset_closure ⟨n, rfl⟩
  let H : ℂ → EuclideanSpace ℝ (Fin 3) := fun z ↦ if hz : z ∈ U then H0 ⟨z, hz⟩ else 0
  have hH_res : (H ∘ (Subtype.val : U → ℂ)) = fun x : U ↦ H0 x := by
    funext x
    simp [H, x.property]
  have hconv : TendstoLocallyUniformlyOn (fun k ↦ riemannSphereMap ∘ f (φ k)) H atTop U := by
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe, hH_res]
    exact ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hlim
  have hcont : ContinuousOn H U := hconv.continuousOn <|
    Frequently.of_forall fun k ↦
      (equicontinuousOn_riemannSphereMap_comp_harmonic hU hf hbd).continuousOn (φ k)
  have hsphere : ∀ z ∈ U, H z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun z hz ↦
    isClosed_sphere.mem_of_tendsto (hconv.tendsto_at hz)
      (Eventually.of_forall fun k ↦ riemannSphereMap_mem_sphere (f (φ k) z))
  exact ⟨φ, H, hφ, hcont, hsphere, hconv⟩

/-- **Marty's sufficient condition for harmonic mappings** (Deng–Ponnusamy–Qiao 2020): if
`f n : ℂ → ℂ` are harmonic on an open set `U ⊆ ℂ` and their harmonic spherical derivatives
`harmonicSphericalDeriv (f n)` are uniformly bounded on every compact subset `K ⊆ U`, then `f` is a
harmonic normal family in the spherical metric on `U`. -/
theorem isHarmonicNormalFamilyOn_of_bounded_harmonicSphericalDeriv {U : Set ℂ} (hU : IsOpen U)
    {f : ℕ → ℂ → ℂ} (hf : ∀ n, HarmonicOnNhd (f n) U)
    (hbd : ∀ K ⊆ U, IsCompact K → ∃ M : ℝ, ∀ n, ∀ z ∈ K, harmonicSphericalDeriv (f n) z ≤ M) :
    IsHarmonicNormalFamilyOn f U := by
  intro ψ hψ
  have hfψ : ∀ k, HarmonicOnNhd (f (ψ k)) U := fun k ↦ hf (ψ k)
  have hbdψ : ∀ K ⊆ U, IsCompact K →
      ∃ M : ℝ, ∀ k, ∀ z ∈ K, harmonicSphericalDeriv (f (ψ k)) z ≤ M := fun K hKU hK ↦ by
    obtain ⟨M, hM⟩ := hbd K hKU hK
    exact ⟨M, fun k z hz ↦ hM (ψ k) z hz⟩
  obtain ⟨φ, H, hφ, hH_cont, hH_sph, hconv⟩ :=
    exists_subseq_sphere_limit_harmonic hU hfψ hbdψ
  exact ⟨φ, hφ, H, hH_cont, hH_sph, hconv⟩

private noncomputable def reflectInvCLM :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun x ↦ !₂[-x 0, x 1, -x 2]
      map_add' := fun x y ↦ by
        ext i
        fin_cases i
        · simp; ring
        · simp
        · simp; ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }
  { toLinearMap := L
    cont := L.continuous_of_finiteDimensional }

private lemma reflectInvCLM_norm (x : EuclideanSpace ℝ (Fin 3)) :
    ‖reflectInvCLM x‖ = ‖x‖ := by
  have hsq : ‖reflectInvCLM x‖ ^ 2 = ‖x‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three]
    change (-x 0) ^ 2 + x 1 ^ 2 + (-x 2) ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
    ring
  nlinarith [norm_nonneg (reflectInvCLM x), norm_nonneg x]

private lemma reflectInvCLM_riemannSphereMap {w : ℂ} (hw : w ≠ 0) :
    reflectInvCLM (riemannSphereMap w) = riemannSphereMap w⁻¹ := by
  have hw2 : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  have hden1 : ‖w‖ ^ 2 + 1 ≠ 0 := by positivity
  have hden2 : ‖w⁻¹‖ ^ 2 + 1 ≠ 0 := by positivity
  have hns : Complex.normSq w = ‖w‖ ^ 2 := Complex.normSq_eq_norm_sq w
  ext i
  fin_cases i
  · change -riemannSphereMap w 0 = riemannSphereMap w⁻¹ 0
    simp only [riemannSphereMap_apply_zero, norm_inv]
    field_simp [hw2, hden1, hden2]
    ring
  · change riemannSphereMap w 1 = riemannSphereMap w⁻¹ 1
    simp only [riemannSphereMap_apply_one, Complex.inv_re, norm_inv, hns]
    field_simp [hw2, hden1, hden2]
    ring
  · change -riemannSphereMap w 2 = riemannSphereMap w⁻¹ 2
    simp only [riemannSphereMap_apply_two, Complex.inv_im, norm_inv, hns]
    field_simp [hw2, hden1, hden2]
    ring

private lemma sphericalDeriv_comp_inv {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hfz : f z ≠ 0) :
    sphericalDeriv (fun w ↦ (f w)⁻¹) z = sphericalDeriv f z := by
  have hinv0 : HasDerivAt f⁻¹ (-deriv f z / (f z) ^ 2) z := by
    convert hf.hasDerivAt.inv hfz using 1
  have hinv : HasDerivAt (fun w ↦ (f w)⁻¹) (-deriv f z / (f z) ^ 2) z := hinv0
  rw [sphericalDeriv_complex_eq, sphericalDeriv_complex_eq, hinv.deriv]
  have hnorm_fz : ‖f z‖ ≠ 0 := norm_ne_zero_iff.mpr hfz
  have hden : 1 + ‖f z‖ ^ 2 ≠ 0 := by positivity
  rw [norm_div, norm_neg, norm_pow, norm_inv]
  field_simp [hnorm_fz, hden]
  ring

private lemma exists_ge_sphericalDeriv_on_compact_nf {U : Set ℂ} (hU : IsOpen U)
    {f : ℕ → ℂ → ℂ} (hf : ∀ n, DifferentiableOn ℂ (f n) U)
    {K : Set ℂ} (hKU : K ⊆ U) (hK : IsCompact K)
    (hunb : ¬ ∃ M : ℝ, ∀ n, ∀ z ∈ K, sphericalDeriv (f n) z ≤ M) :
    ∀ N : ℕ, ∀ M : ℝ, ∃ n ≥ N, ∃ z ∈ K, M ≤ sphericalDeriv (f n) z := by
  intro N M
  have hbound : ∀ n : ℕ, ∃ B : ℝ, ∀ z ∈ K, sphericalDeriv (f n) z ≤ B := fun n ↦ by
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
      ((continuousOn_sphericalDeriv hU (hf n)).mono hKU)
    exact ⟨B, fun z hz ↦ (le_abs_self _).trans (hB z hz)⟩
  choose B hB using hbound
  let M₀ : ℝ := max M (∑ n ∈ Finset.range N, max (B n) 0)
  by_contra hnone
  push Not at hnone
  apply hunb
  refine ⟨M₀, fun n z hz ↦ ?_⟩
  by_cases hn : n < N
  · have hsum : B n ≤ ∑ m ∈ Finset.range N, max (B m) 0 :=
      (le_max_left _ _).trans <| Finset.single_le_sum (f := fun m ↦ max (B m) 0)
        (fun _ _ ↦ le_max_right _ _) (Finset.mem_range.mpr hn)
    exact (hB n z hz).trans (hsum.trans (le_max_right M _))
  · exact (hnone n (Nat.le_of_not_lt hn) z hz).le.trans (le_max_left _ _)

/-- **Holomorphic Marty necessity for `Complex.IsHarmonicNormalFamilyOn`**: if `f n : ℂ → ℂ` are
holomorphic on an open set `U ⊆ ℂ` and form a spherical normal family on `U`, then their harmonic
spherical derivatives are uniformly bounded on every compact subset `K ⊆ U`. -/
theorem bounded_harmonicSphericalDeriv_of_isHarmonicNormalFamilyOn_of_differentiableOn
    {U : Set ℂ} (hU : IsOpen U) {f : ℕ → ℂ → ℂ}
    (hf : ∀ n, DifferentiableOn ℂ (f n) U) (hnorm : IsHarmonicNormalFamilyOn f U) :
    ∀ K ⊆ U, IsCompact K → ∃ M : ℝ, ∀ n, ∀ z ∈ K, harmonicSphericalDeriv (f n) z ≤ M := by
  intro K hKU hK
  suffices hsph : ∃ M : ℝ, ∀ n, ∀ z ∈ K, sphericalDeriv (f n) z ≤ M by
    obtain ⟨M, hM⟩ := hsph
    refine ⟨M, fun n z hz ↦ ?_⟩
    rw [harmonicSphericalDeriv_eq_sphericalDeriv ((hf n z (hKU hz)).differentiableAt
      (hU.mem_nhds (hKU hz)))]
    exact hM n z hz
  by_contra hunb
  have hstep := exists_ge_sphericalDeriv_on_compact_nf hU hf hKU hK hunb
  let build : ℕ → Σ' _n : ℕ, ℂ := Nat.rec
    ⟨(hstep 0 1).choose, (hstep 0 1).choose_spec.2.choose⟩
    (fun k prev ↦
      let hk := hstep (prev.1 + 1) ((k : ℝ) + 2)
      ⟨hk.choose, hk.choose_spec.2.choose⟩)
  let ψ : ℕ → ℕ := fun k ↦ (build k).1
  let z : ℕ → ℂ := fun k ↦ (build k).2
  have hψ : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (hstep ((build k).1 + 1) ((k : ℝ) + 2)).choose_spec.1
  have hzK : ∀ k, z k ∈ K := fun k ↦ by
    cases k with
    | zero => exact (hstep 0 1).choose_spec.2.choose_spec.1
    | succ k => exact (hstep ((build k).1 + 1) ((k : ℝ) + 2)).choose_spec.2.choose_spec.1
  have hsph_ge : ∀ k : ℕ, (k : ℝ) + 1 ≤ sphericalDeriv (f (ψ k)) (z k) := fun k ↦ by
    cases k with
    | zero => simpa [ψ, z, build] using (hstep 0 1).choose_spec.2.choose_spec.2
    | succ k =>
      push_cast
      have h := (hstep ((build k).1 + 1) ((k : ℝ) + 2)).choose_spec.2.choose_spec.2
      dsimp only [ψ, z, build] at h ⊢
      linarith
  obtain ⟨φ, hφ, H, hH_cont, hH_sph, hconv⟩ := hnorm ψ hψ
  obtain ⟨z₀, hz₀K, τ, hτ, hz_lim⟩ := hK.tendsto_subseq (fun k ↦ hzK (φ k))
  let F : ℕ → ℂ → ℂ := fun j ↦ f (ψ (φ (τ j)))
  let w : ℕ → ℂ := fun j ↦ z (φ (τ j))
  have hF_diff : ∀ j, DifferentiableOn ℂ (F j) U := fun j ↦ hf _
  have hF_harm : ∀ j, HarmonicOnNhd (F j) U := fun j x hx ↦
    AnalyticAt.harmonicAt (DifferentiableOn.analyticOnNhd (hF_diff j) hU x hx)
  have hconv_τ : TendstoLocallyUniformlyOn (fun j ↦ riemannSphereMap ∘ F j) H atTop U :=
    fun u hu x hx ↦ let ⟨t, ht, Ht⟩ := hconv u hu x hx; ⟨t, ht, hτ.tendsto_atTop.eventually Ht⟩
  have htop : Tendsto (fun j ↦ sphericalDeriv (F j) (w j)) atTop atTop := by
    refine tendsto_atTop_mono (fun j ↦ ?_)
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    have hle : (j : ℝ) + 1 ≤ (φ (τ j) : ℝ) + 1 := by
      exact_mod_cast Nat.succ_le_succ ((hφ.comp hτ).id_le j)
    exact hle.trans (hsph_ge (φ (τ j)))
  have hz₀U : z₀ ∈ U := hKU hz₀K
  by_cases hpole : H z₀ = !₂[1, 0, 0]
  · have hH0 : (H z₀ 0 : ℝ) = 1 := by simp [hpole]
    have hcoord0 : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0 :=
      PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0
    have hcont0 : ContinuousWithinAt (fun y ↦ (H y 0 : ℝ)) U z₀ :=
      (hcoord0.continuousAt).comp_continuousWithinAt (hH_cont z₀ hz₀U)
    obtain ⟨r₁, hr₁, hr₁U⟩ := Metric.mem_nhdsWithin_iff.mp
      (hcont0.eventually (lt_mem_nhds (by linarith [hH0] : (1 / 2 : ℝ) < H z₀ 0)))
    obtain ⟨r₂, hr₂, hr₂U⟩ := Metric.isOpen_iff.mp hU z₀ hz₀U
    let r : ℝ := min r₁ r₂ / 2
    have hr : 0 < r := half_pos (lt_min hr₁ hr₂)
    have hr_lt₁ : r < r₁ := by dsimp only [r]; linarith [min_le_left r₁ r₂, hr₁]
    have hr_lt₂ : r < r₂ := by dsimp only [r]; linarith [min_le_right r₁ r₂, hr₂]
    have hcb_U : closedBall z₀ r ⊆ U := (closedBall_subset_ball hr_lt₂).trans hr₂U
    have hball_U : ball z₀ r ⊆ U := ball_subset_closedBall.trans hcb_U
    have hH_gt : ∀ y ∈ closedBall z₀ r, (1 / 2 : ℝ) < H y 0 := fun y hy ↦
      hr₁U ⟨closedBall_subset_ball hr_lt₁ hy, hcb_U hy⟩
    have hunif : TendstoUniformlyOn (fun j ↦ riemannSphereMap ∘ F j) H atTop (closedBall z₀ r) :=
      (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hconv_τ _ hcb_U
        (isCompact_closedBall z₀ r)
    have hev_nz : ∀ᶠ j in atTop, ∀ y ∈ ball z₀ r, F j y ≠ 0 := by
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif (1 / 4) (by norm_num)] with
        j hj y hy hzero
      have hd := hj y (ball_subset_closedBall hy)
      have hc0 : |(H y 0 : ℝ) - riemannSphereMap (F j y) 0| < 1 / 4 := by
        calc
          |(H y 0 : ℝ) - riemannSphereMap (F j y) 0|
            = ‖(H y - riemannSphereMap (F j y)) 0‖ := rfl
          _ ≤ ‖H y - riemannSphereMap (F j y)‖ := PiLp.norm_apply_le _ 0
          _ < 1 / 4 := hd
      have hpos : (1 / 4 : ℝ) < riemannSphereMap (F j y) 0 := by
        linarith [(abs_lt.mp hc0).2, hH_gt y (ball_subset_closedBall hy)]
      rw [hzero, riemannSphereMap_apply_zero, norm_zero] at hpos
      norm_num at hpos
    have hconv_inv : TendstoLocallyUniformlyOn (fun j y ↦ riemannSphereMap (F j y)⁻¹)
        (reflectInvCLM ∘ H) atTop (ball z₀ r) := by
      have h1 := reflectInvCLM.uniformContinuous.comp_tendstoLocallyUniformlyOn
        (hconv_τ.mono hball_U)
      refine h1.congr_inseparable ?_
      filter_upwards [hev_nz] with j hnz y hy
      exact .of_eq (reflectInvCLM_riemannSphereMap (hnz y hy))
    have hG_diff_ball : ∀ᶠ j in atTop,
        DifferentiableOn ℂ (fun y ↦ (F j y)⁻¹) (ball z₀ r) := by
      filter_upwards [hev_nz] with j hnz y hy
      exact ((hF_diff j).mono hball_U y hy).inv (hnz y hy)
    have hG_harm : ∀ᶠ j in atTop, HarmonicOnNhd (fun y ↦ (F j y)⁻¹) (ball z₀ r) :=
      hG_diff_ball.mono fun j hj y hy ↦
        AnalyticAt.harmonicAt (DifferentiableOn.analyticOnNhd hj isOpen_ball y hy)
    have hH'_cont : ContinuousOn (reflectInvCLM ∘ H) (ball z₀ r) :=
      reflectInvCLM.continuous.comp_continuousOn (hH_cont.mono hball_U)
    have hH'_sph : ∀ y ∈ ball z₀ r,
        (reflectInvCLM ∘ H) y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun y hy ↦ by
      rw [Function.comp_apply, mem_sphere_zero_iff_norm, reflectInvCLM_norm]
      exact mem_sphere_zero_iff_norm.mp (hH_sph y (hball_U hy))
    obtain ⟨hV_open, g, _, hconv_V, _⟩ :=
      harmonicOnNhd_of_tendstoLocallyUniformlyOn_riemannSphereMap isOpen_ball hG_harm hH'_cont
        hH'_sph hconv_inv
    let V : Set ℂ := {y ∈ ball z₀ r | (reflectInvCLM ∘ H) y ≠ !₂[1, 0, 0]}
    have hV_eq : V = ball z₀ r := by
      ext y
      refine ⟨fun hy ↦ hy.1, fun hy ↦ ⟨hy, fun heq ↦ ?_⟩⟩
      have h0 := congrFun (congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ (x : Fin 3 → ℝ)) heq) 0
      change -(H y 0 : ℝ) = 1 at h0
      linarith [hH_gt y (ball_subset_closedBall hy)]
    have hz₀V : z₀ ∈ V := hV_eq.symm ▸ mem_ball_self hr
    have hG_diff : ∀ᶠ j in atTop, DifferentiableOn ℂ (fun y ↦ (F j y)⁻¹) V := by
      filter_upwards [hev_nz] with j hnz y hy
      exact ((hF_diff j).mono (fun _ h ↦ hball_U (hV_eq ▸ h)) y hy).inv (hnz y (hV_eq ▸ hy))
    have hsph_G : Tendsto (fun j ↦ sphericalDeriv (fun y ↦ (F j y)⁻¹) (w j)) atTop
        (𝓝 (sphericalDeriv g z₀)) :=
      tendsto_sphericalDeriv_comp_of_tendstoLocallyUniformlyOn hV_open hG_diff hconv_V hz₀V hz_lim
    have hsph_eq : (fun j ↦ sphericalDeriv (fun y ↦ (F j y)⁻¹) (w j)) =ᶠ[atTop]
        fun j ↦ sphericalDeriv (F j) (w j) := by
      filter_upwards [hev_nz, hz_lim.eventually (isOpen_ball.mem_nhds (mem_ball_self hr))] with
        j hnz hwj
      exact sphericalDeriv_comp_inv
        ((hF_diff j (w j) (hball_U hwj)).differentiableAt (hU.mem_nhds (hball_U hwj)))
        (hnz (w j) hwj)
    exact not_tendsto_nhds_of_tendsto_atTop htop (sphericalDeriv g z₀) (hsph_G.congr' hsph_eq)
  · obtain ⟨hV_open, g, _, hconv_V, _⟩ :=
      harmonicOnNhd_of_tendstoLocallyUniformlyOn_riemannSphereMap hU
        (Eventually.of_forall hF_harm) hH_cont hH_sph hconv_τ
    let V : Set ℂ := {y ∈ U | H y ≠ !₂[1, 0, 0]}
    have hz₀V : z₀ ∈ V := ⟨hz₀U, hpole⟩
    have hF_diffV : ∀ᶠ j in atTop, DifferentiableOn ℂ (F j) V :=
      Eventually.of_forall fun j ↦ (hF_diff j).mono fun _ hy ↦ hy.1
    have hsph_F : Tendsto (fun j ↦ sphericalDeriv (F j) (w j)) atTop
        (𝓝 (sphericalDeriv g z₀)) :=
      tendsto_sphericalDeriv_comp_of_tendstoLocallyUniformlyOn hV_open hF_diffV hconv_V hz₀V hz_lim
    exact not_tendsto_nhds_of_tendsto_atTop htop (sphericalDeriv g z₀) hsph_F

/-- **Cantor-diagonal harmonic Marty exhaustion**: if `f n : ℂ → ℂ` is eventually harmonic and
eventually spherical-derivative bounded on every ball `ball (0 : ℂ) R`, then every subsequence
admits a further subsequence whose stereographic compositions converge locally uniformly on all of
`ℂ` to a continuous spherical map `H : ℂ → S² ⊂ ℝ³`. -/
theorem exists_subseq_marty_harmonic_entire_of_eventually {f : ℕ → ℂ → ℂ}
    (hf_ball : ∀ R > 0, ∃ M : ℝ, ∀ᶠ n in atTop,
      HarmonicOnNhd (f n) (ball (0 : ℂ) R) ∧
        ∀ z ∈ ball (0 : ℂ) R, harmonicSphericalDeriv (f n) z ≤ M) :
    IsHarmonicNormalFamilyOn f Set.univ := by
  intro ψ₀ hψ₀
  let gseq : ℕ → ℂ → ℂ := fun k ↦ f (ψ₀ k)
  have hg_ball : ∀ R > 0, ∃ M : ℝ, ∀ᶠ k in atTop,
      HarmonicOnNhd (gseq k) (ball (0 : ℂ) R) ∧
        ∀ z ∈ ball (0 : ℂ) R, harmonicSphericalDeriv (gseq k) z ≤ M := fun R hR ↦ by
    obtain ⟨M, hev⟩ := hf_ball R hR
    exact ⟨M, hψ₀.tendsto_atTop.eventually hev⟩
  let P (m : ℕ) (s : ℕ → ℕ) (H : ℂ → EuclideanSpace ℝ (Fin 3)) : Prop :=
    (∀ k, HarmonicOnNhd (gseq (s k)) (ball (0 : ℂ) (m + 2))) ∧
    ContinuousOn H (ball (0 : ℂ) (m + 2)) ∧
    (∀ z ∈ ball (0 : ℂ) (m + 2), H z ∈ Metric.sphere 0 1) ∧
    TendstoLocallyUniformlyOn (fun k ↦ riemannSphereMap ∘ gseq (s k)) H atTop
      (ball (0 : ℂ) (m + 2))
  have hstep : ∀ m : ℕ, ∀ σ : ℕ → ℕ, StrictMono σ →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧
        ∃ H : ℂ → EuclideanSpace ℝ (Fin 3), P m (σ ∘ τ) H := by
    intro m σ hσ
    obtain ⟨M, hev⟩ := hg_ball (m + 2) (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hσ.tendsto_atTop.eventually hev)
    let g_shift : ℕ → ℂ → ℂ := fun k ↦ gseq (σ (k + N))
    have hg_shift : ∀ k, HarmonicOnNhd (g_shift k) (ball (0 : ℂ) (m + 2)) :=
      fun k ↦ (hN (k + N) (Nat.le_add_left N k)).1
    have hbd_shift : ∀ K ⊆ ball (0 : ℂ) (m + 2), IsCompact K →
        ∃ M' : ℝ, ∀ k, ∀ z ∈ K, harmonicSphericalDeriv (g_shift k) z ≤ M' := fun K hK _ ↦
      ⟨M, fun k z hz ↦ (hN (k + N) (Nat.le_add_left N k)).2 z (hK hz)⟩
    obtain ⟨η, H, hη, hH_cont, hH_sph, hconv⟩ :=
      exists_subseq_sphere_limit_harmonic isOpen_ball hg_shift hbd_shift
    exact ⟨fun k ↦ η k + N, fun a b hab ↦ Nat.add_lt_add_right (hη hab) N, H,
      fun k ↦ hg_shift (η k), hH_cont, hH_sph, hconv⟩
  let stepTau (m : ℕ) (σ : ℕ → ℕ) (hσ : StrictMono σ) : ℕ → ℕ := (hstep m σ hσ).choose
  let stepTau_mono (m : ℕ) (σ : ℕ → ℕ) (hσ : StrictMono σ) :
      StrictMono (stepTau m σ hσ) := (hstep m σ hσ).choose_spec.1
  let stepLim (m : ℕ) (σ : ℕ → ℕ) (hσ : StrictMono σ) :
      ℂ → EuclideanSpace ℝ (Fin 3) := (hstep m σ hσ).choose_spec.2.choose
  let stepSpec (m : ℕ) (σ : ℕ → ℕ) (hσ : StrictMono σ) :
      P m (σ ∘ stepTau m σ hσ) (stepLim m σ hσ) :=
    (hstep m σ hσ).choose_spec.2.choose_spec
  let S : ℕ → {s : ℕ → ℕ // StrictMono s} :=
    Nat.rec ⟨id, strictMono_id⟩ fun m cur ↦
      ⟨cur.val ∘ stepTau m cur.val cur.property, cur.property.comp
          (stepTau_mono m cur.val cur.property)⟩
  let H_fn : (m : ℕ) → ℂ → EuclideanSpace ℝ (Fin 3) := fun m ↦ stepLim m (S m).val (S m).property
  have hS_sub : ∀ d m : ℕ, ∃ ψ : ℕ →
      ℕ, StrictMono ψ ∧ (S (m + 1 + d)).val = (S (m + 1)).val ∘ ψ := by
    intro d m
    induction d with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ d ih =>
      obtain ⟨ψ, hψ, heq⟩ := ih
      exact ⟨ψ ∘ stepTau (m + 1 + d) (S (m + 1 + d)).val (S (m + 1 + d)).property,
        hψ.comp (stepTau_mono (m + 1 + d) (S (m + 1 + d)).val (S (m + 1 + d)).property),
        congrArg (· ∘ stepTau (m + 1 + d) (S (m + 1 + d)).val (S (m + 1 + d)).property) heq⟩
  let φ : ℕ → ℕ := fun k ↦ (S (k + 1)).val k
  have hφ : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    let τ := stepTau (k + 1) (S (k + 1)).val (S (k + 1)).property
    have hle : k + 1 ≤ τ (k + 1) :=
        (stepTau_mono (k + 1) (S (k + 1)).val (S (k + 1)).property).id_le (k + 1)
    change (S (k + 1)).val k < (S (k + 1)).val (τ (k + 1))
    exact (S (k + 1)).property (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hle)
  have hdiag_mem : ∀ m k : ℕ, m ≤ k → ∃ p : ℕ, k ≤ p ∧ φ k = (S (m + 1)).val p := by
    intro m k hmk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
    obtain ⟨ψ, hψ, heq⟩ := hS_sub d m
    have heq' : (S (m + d + 1)).val = (S (m + 1)).val ∘ ψ := by
      simpa [Nat.add_assoc, Nat.add_comm 1 d] using heq
    exact ⟨ψ (m + d), hψ.id_le _, congrFun heq' (m + d)⟩
  have hdiag_unif_m : ∀ m : ℕ,
      TendstoUniformlyOn (fun k ↦ riemannSphereMap ∘ gseq (φ k)) (H_fn m) atTop
        (closedBall (0 : ℂ) (m + 1)) := by
    intro m
    have hcpt_sub : closedBall (0 : ℂ) (m + 1) ⊆ ball (0 : ℂ) (m + 2) :=
      closedBall_subset_ball (by linarith)
    have hunif_m : TendstoUniformlyOn (fun p ↦ riemannSphereMap ∘ gseq ((S (m + 1)).val p))
        (H_fn m) atTop (closedBall (0 : ℂ) (m + 1)) :=
      (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp
        (stepSpec m (S m).val (S m).property).2.2.2 _ hcpt_sub (isCompact_closedBall 0 (m + 1))
    rw [Metric.tendstoUniformlyOn_iff] at hunif_m ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hunif_m ε hε)
    refine eventually_atTop.mpr ⟨max m N, fun k hk z hz ↦ ?_⟩
    obtain ⟨p, hpk, hp⟩ := hdiag_mem m k (le_trans (le_max_left m N) hk)
    rw [hp]
    exact hN p (le_trans (le_trans (le_max_right m N) hk) hpk) z hz
  let H : ℂ → EuclideanSpace ℝ (Fin 3) := fun z ↦ H_fn (Nat.ceil ‖z‖) z
  have hH_agree : ∀ m : ℕ, ∀ z ∈ closedBall (0 : ℂ) (m + 1), H z = H_fn m z := by
    intro m z hz
    let q : ℕ := Nat.ceil ‖z‖
    have hzq : z ∈ closedBall (0 : ℂ) (q + 1) := by
      rw [mem_closedBall_zero_iff]
      exact (Nat.le_ceil ‖z‖).trans (by linarith)
    exact tendsto_nhds_unique ((hdiag_unif_m q).tendsto_at hzq) ((hdiag_unif_m m).tendsto_at hz)
  have hH_cont : ContinuousOn H Set.univ := by
    rw [continuousOn_univ, continuous_iff_continuousAt]
    intro z
    let m : ℕ := Nat.ceil ‖z‖
    have hmem : z ∈ ball (0 : ℂ) (m + 1) := by
      rw [mem_ball_zero_iff]
      exact lt_of_le_of_lt (Nat.le_ceil ‖z‖) (by linarith)
    have hcont_m : ContinuousAt (H_fn m) z :=
      (stepSpec m (S m).val (S m).property).2.1.continuousAt
        (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hmem))
    refine hcont_m.congr ?_
    filter_upwards [isOpen_ball.mem_nhds hmem] with y hy
    exact (hH_agree m y (ball_subset_closedBall hy)).symm
  have hH_sph : ∀ z ∈ (Set.univ : Set ℂ), H z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    intro z _
    let m : ℕ := Nat.ceil ‖z‖
    have hz : z ∈ closedBall (0 : ℂ) (m + 1) := by
      rw [mem_closedBall_zero_iff]
      exact (Nat.le_ceil ‖z‖).trans (by linarith)
    rw [hH_agree m z hz]
    exact (stepSpec m (S m).val (S m).property).2.2.1 z (closedBall_subset_ball (by linarith) hz)
  have hconv_sph : TendstoLocallyUniformlyOn (fun k ↦ riemannSphereMap ∘ gseq (φ k)) H atTop
      (Set.univ : Set ℂ) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
    intro K _ hK
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp [TendstoUniformlyOn]
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    let m : ℕ := Nat.ceil (max R 0)
    have hK_sub : K ⊆ closedBall (0 : ℂ) (m + 1) := hR.trans <|
      closedBall_subset_closedBall ((le_max_left R 0).trans ((Nat.le_ceil _).trans (by linarith)))
    exact ((hdiag_unif_m m).mono hK_sub).congr_right fun z hz ↦ (hH_agree m z (hK_sub hz)).symm
  exact ⟨φ, hφ, H, hH_cont, hH_sph, hconv_sph⟩

end HarmonicMarty

/-! ### Hurwitz's theorem for sense-preserving harmonic mappings -/

section HarmonicHurwitz

private lemma isOpen_image_of_harmonicOnNhd_of_isSensePreservingOn {f : ℂ → ℂ} {W : Set ℂ}
    (hW : IsOpen W) (hf : HarmonicOnNhd f W) (hs : IsSensePreservingOn f W) :
    IsOpen (f '' W) := by
  rw [isOpen_iff_mem_nhds]
  rintro w ⟨z, hz, rfl⟩
  have hJ : complexJacobian f z ≠ 0 :=
    ne_of_gt ((isSensePreservingOn_iff_complexJacobian_pos.mp hs) z hz)
  have hdet : ‖planarWirtingerDeriv f z‖ ^ 2 - ‖planarWirtingerDerivBar f z‖ ^ 2 ≠ 0 := by
    simpa only [complexJacobian_apply] using hJ
  let e : ℂ ≃L[ℝ] ℂ :=
    planarRealLinearEquiv (planarWirtingerDeriv f z) (planarWirtingerDerivBar f z) hdet
  have he : fderiv ℝ f z = (e : ℂ →L[ℝ] ℂ) := by
    ext v
    rw [fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar,
      ContinuousLinearEquiv.coe_coe, planarRealLinearEquiv_apply]
  have hstrict : HasStrictFDerivAt f (e : ℂ →L[ℝ] ℂ) z := by
    rw [← he]
    exact (hf z hz).1.hasStrictFDerivAt_fderiv two_ne_zero
  let φ := hstrict.toOpenPartialHomeomorph f
  let V : Set ℂ := φ.target ∩ φ.symm ⁻¹' W
  have hV_open : IsOpen V := φ.continuousOn_symm.isOpen_inter_preimage φ.open_target hW
  have hfz_V : f z ∈ V := by
    refine ⟨HasStrictFDerivAt.image_mem_toOpenPartialHomeomorph_target hstrict, ?_⟩
    rw [Set.mem_preimage]
    have hsymm : φ.symm (f z) = z := by
      simpa only [φ, HasStrictFDerivAt.toOpenPartialHomeomorph_coe] using
        φ.left_inv (HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source hstrict)
    rwa [hsymm]
  have hV_sub : V ⊆ f '' W := fun y hy ↦ by
    refine ⟨φ.symm y, hy.2, ?_⟩
    simpa [φ, HasStrictFDerivAt.toOpenPartialHomeomorph_coe] using φ.right_inv hy.1
  exact Filter.mem_of_superset (hV_open.mem_nhds hfz_V) hV_sub

/-- **Hurwitz's theorem for sense-preserving harmonic mappings (zero persistence)**
(Duren, *Harmonic Mappings in the Plane*, p. 10): if `(f n)` are sense-preserving harmonic
mappings on an open set `U ⊆ ℂ` converging locally uniformly on `U` to a sense-preserving harmonic
mapping `g`, and `g z₀ = 0` at `z₀ ∈ U`, then for every `ε > 0`, eventually `f n` vanishes at
some point in `U ∩ Metric.ball z₀ ε`. -/
theorem hurwitz_exists_zero_of_isSensePreservingOn {U : Set ℂ} (hU : IsOpen U)
    {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hf_harm : ∀ n, HarmonicOnNhd (f n) U) (hf_sp : ∀ n, IsSensePreservingOn (f n) U)
    (hg_harm : HarmonicOnNhd g U) (hg_sp : IsSensePreservingOn g U)
    (hconv : TendstoLocallyUniformlyOn f g atTop U) {z₀ : ℂ} (hz₀ : z₀ ∈ U)
    (hgz₀ : g z₀ = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ z ∈ U ∩ Metric.ball z₀ ε, f n z = 0 := by
  have hg_J : complexJacobian g z₀ ≠ 0 :=
    ne_of_gt ((isSensePreservingOn_iff_complexJacobian_pos.mp hg_sp) z₀ hz₀)
  obtain ⟨V, hV_nhds, _, hV_inj⟩ :=
    exists_mem_nhds_injOn_of_harmonicAt_complexJacobian_ne_zero (hg_harm z₀ hz₀) hg_J
  obtain ⟨r₁, hr₁, hr₁V⟩ := Metric.mem_nhds_iff.mp hV_nhds
  obtain ⟨r₂, hr₂, hr₂U⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  let r : ℝ := min (min r₁ r₂) ε / 2
  have hr : 0 < r := half_pos (lt_min (lt_min hr₁ hr₂) hε)
  have hr_lt₁ : r < r₁ := by
    dsimp only [r]
    linarith [min_le_left (min r₁ r₂) ε, min_le_left r₁ r₂]
  have hr_lt₂ : r < r₂ := by
    dsimp only [r]
    linarith [min_le_left (min r₁ r₂) ε, min_le_right r₁ r₂]
  have hr_ltε : r < ε := by
    dsimp only [r]
    linarith [min_le_right (min r₁ r₂) ε]
  have hcb_V : closedBall z₀ r ⊆ V := (closedBall_subset_ball hr_lt₁).trans hr₁V
  have hcb_U : closedBall z₀ r ⊆ U := (closedBall_subset_ball hr_lt₂).trans hr₂U
  have hball_eps : ball z₀ r ⊆ ball z₀ ε := ball_subset_ball hr_ltε.le
  have hg_inj : Set.InjOn g (closedBall z₀ r) := hV_inj.mono hcb_V
  have hg_cont : ContinuousOn (fun z ↦ ‖g z‖) (sphere z₀ r) :=
    (hg_harm.continuousOn.mono (sphere_subset_closedBall.trans hcb_U)).norm
  have hsph_ne : (sphere z₀ r).Nonempty := ⟨z₀ + (r : ℂ), by simp [abs_of_pos hr]⟩
  obtain ⟨w_min, hw_min_sph, hw_min⟩ := (isCompact_sphere z₀ r).exists_isMinOn hsph_ne hg_cont
  have hm_pos : 0 < ‖g w_min‖ := by
    rw [norm_pos_iff]
    intro h0
    have hw_eq : w_min = z₀ :=
      hg_inj (sphere_subset_closedBall hw_min_sph) (mem_closedBall_self hr.le) (h0.trans hgz₀.symm)
    have hdist := mem_sphere.mp hw_min_sph
    rw [hw_eq, dist_self] at hdist
    linarith
  let R : ℝ := ‖g w_min‖ / 3
  have hR : 0 < R := by positivity
  have hunif : TendstoUniformlyOn f g atTop (closedBall z₀ r) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hconv _ hcb_U
      (isCompact_closedBall z₀ r)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif R hR] with n hn
  have hfn_cont : ContinuousOn (f n) (closedBall z₀ r) :=
    (hf_harm n).continuousOn.mono hcb_U
  have hball_U : ball z₀ r ⊆ U := ball_subset_closedBall.trans hcb_U
  have hfn_open : IsOpen (f n '' ball z₀ r) :=
    isOpen_image_of_harmonicOnNhd_of_isSensePreservingOn isOpen_ball
      ((hf_harm n).mono hball_U) fun z hz ↦ hf_sp n z (hball_U hz)
  have hfn_z₀ : ‖f n z₀‖ < R := by
    have h0 := hn z₀ (mem_closedBall_self hr.le)
    rw [dist_eq_norm, hgz₀, zero_sub, norm_neg] at h0
    exact h0
  have hsphere_R : ∀ z ∈ sphere z₀ r, R ≤ ‖f n z - f n z₀‖ := fun z hz ↦ by
    have hgz : 3 * R ≤ ‖g z‖ := by
      have hm : ‖g w_min‖ ≤ ‖g z‖ := hw_min hz
      dsimp only [R]
      linarith
    have hdz : ‖g z - f n z‖ < R := by
      simpa [dist_eq_norm] using hn z (sphere_subset_closedBall hz)
    have htri : ‖g z‖ ≤ ‖g z - f n z‖ + ‖f n z - f n z₀‖ + ‖f n z₀‖ := by
      calc
        ‖g z‖ = ‖(g z - f n z) + (f n z - f n z₀) + f n z₀‖ := by ring_nf
        _ ≤ ‖(g z - f n z) + (f n z - f n z₀)‖ + ‖f n z₀‖ := norm_add_le _ _
        _ ≤ (‖g z - f n z‖ + ‖f n z - f n z₀‖) + ‖f n z₀‖ := by gcongr; exact norm_add_le _ _
    linarith
  have hinc := ball_subset_image_ball_of_isOpen_image hr hfn_cont hfn_open hsphere_R
  have h0_mem : (0 : ℂ) ∈ ball (f n z₀) R := by
    rw [mem_ball, dist_zero_left]
    exact hfn_z₀
  obtain ⟨z, hz_ball, hfz⟩ := hinc h0_mem
  exact ⟨z, ⟨hball_U hz_ball, hball_eps hz_ball⟩, hfz⟩

/-- **Hurwitz's theorem for sense-preserving harmonic mappings (iff cluster-point form)**
(Duren, *Harmonic Mappings in the Plane*, p. 10): if `(f n)` are sense-preserving harmonic
mappings on an open set `U ⊆ ℂ` converging locally uniformly on `U` to a sense-preserving harmonic
mapping `g`, then `z₀ ∈ U` is a zero of `g` if and only if there exist a strictly monotone
subsequence `φ : ℕ → ℕ` and points `z k ∈ U` with `f (φ k) (z k) = 0` and `z k → z₀`. -/
theorem hurwitz_iff_clusterPt_zero_of_isSensePreservingOn {U : Set ℂ} (hU : IsOpen U)
    {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hf_harm : ∀ n, HarmonicOnNhd (f n) U) (hf_sp : ∀ n, IsSensePreservingOn (f n) U)
    (hg_harm : HarmonicOnNhd g U) (hg_sp : IsSensePreservingOn g U)
    (hconv : TendstoLocallyUniformlyOn f g atTop U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    g z₀ = 0 ↔
      ∃ (φ : ℕ → ℕ) (z : ℕ → ℂ), StrictMono φ ∧ (∀ k, z k ∈ U ∧ f (φ k) (z k) = 0) ∧
        Tendsto z atTop (𝓝 z₀) := by
  constructor
  · intro hgz₀
    have hex : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∃ w ∈ U ∩ ball z₀ (1 / ((k : ℝ) + 1)), f n w = 0 :=
      fun k ↦ eventually_atTop.mp <|
        hurwitz_exists_zero_of_isSensePreservingOn hU hf_harm hf_sp hg_harm hg_sp hconv hz₀
          hgz₀ (by positivity)
    let N (k : ℕ) : ℕ := (hex k).choose
    let φ : ℕ → ℕ := Nat.rec (N 0) fun k prev ↦ max (prev + 1) (N (k + 1))
    have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ by
      change φ k < max (φ k + 1) (N (k + 1))
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    have hgeN : ∀ k : ℕ, N k ≤ φ k := fun k ↦ by
      cases k with
      | zero => exact le_rfl
      | succ k => exact le_max_right _ _
    have hstep : ∀ k : ℕ, ∃ w ∈ U ∩ ball z₀ (1 / ((k : ℝ) + 1)), f (φ k) w = 0 := fun k ↦
      (hex k).choose_spec (φ k) (hgeN k)
    refine ⟨φ, fun k ↦ (hstep k).choose, hφ, fun k ↦ ⟨(hstep k).choose_spec.1.1,
      (hstep k).choose_spec.2⟩, ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    refine ⟨K, fun k hk ↦ ?_⟩
    have hmem : (hstep k).choose ∈ ball z₀ (1 / ((k : ℝ) + 1)) := (hstep k).choose_spec.1.2
    have hk_le : (1 / ((k : ℝ) + 1)) ≤ 1 / ((K : ℝ) + 1) := by gcongr
    exact ((mem_ball.mp hmem).trans_le hk_le).trans hK
  · rintro ⟨φ, z, hφ, hfz, hz_lim⟩
    rw [← norm_eq_zero]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)
    rw [zero_add]
    obtain ⟨K, hK, hz₀K, hKU⟩ := exists_compact_subset hU hz₀
    have hK_unif : TendstoUniformlyOn f g atTop K :=
      (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hconv K hKU hK
    have hg_cont : ContinuousAt g z₀ := (hg_harm.continuousOn).continuousAt (hU.mem_nhds hz₀)
    have h1 : ∀ᶠ k in atTop, dist (g (z k)) (g z₀) < ε / 2 :=
      hz_lim.eventually (hg_cont.tendsto (ball_mem_nhds (g z₀) (half_pos hε)))
    have h2 : ∀ᶠ k in atTop, z k ∈ K := hz_lim.eventually
      (mem_of_superset (isOpen_interior.mem_nhds hz₀K) interior_subset)
    have h3 : ∀ᶠ k in atTop, ∀ w ∈ K, dist (g w) (f (φ k) w) < ε / 2 :=
      hφ.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.mp hK_unif (ε / 2) (half_pos hε))
    obtain ⟨k, hk1, hk2, hk3⟩ := (h1.and (h2.and h3)).exists
    have hfn0 : f (φ k) (z k) = 0 := (hfz k).2
    have hdist_f : ‖g (z k)‖ < ε / 2 := by
      simpa [dist_eq_norm, hfn0] using hk3 (z k) hk2
    have hdist_g : ‖g (z k) - g z₀‖ < ε / 2 := by
      simpa [dist_eq_norm] using hk1
    calc
      ‖g z₀‖ = ‖g (z k) - (g (z k) - g z₀)‖ := by ring_nf
      _ ≤ ‖g (z k)‖ + ‖g (z k) - g z₀‖ := norm_sub_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add hdist_f.le hdist_g.le
      _ = ε := add_halves ε

end HarmonicHurwitz

/-! ### Positive and sharpness witnesses -/

section Witness

/-- **Positive witness**: the constant sequence `fun _ z ↦ z` is a harmonic normal family on any
subset `U ⊆ ℂ`. -/
theorem isHarmonicNormalFamilyOn_id (U : Set ℂ) :
    IsHarmonicNormalFamilyOn (fun _ z ↦ z) U := by
  intro ψ _
  refine ⟨id, strictMono_id, riemannSphereMap,
    (continuous_iff_continuousAt.mpr fun w ↦
      (norm_fderiv_riemannSphereMap_apply w 0).1.continuousAt).continuousOn,
    fun z _ ↦ riemannSphereMap_mem_sphere z, ?_⟩
  exact (Metric.tendstoUniformlyOn_iff.mpr fun _ hε ↦
    Eventually.of_forall fun _ _ _ ↦ by simpa using hε).tendstoLocallyUniformlyOn

/-- **Sharpness witness**: `fun (n : ℕ) (z : ℂ) ↦ (n : ℂ) * z` fails to be a harmonic normal
family on `Metric.ball (0 : ℂ) 1` (showing that uniform local boundedness of
`harmonicSphericalDeriv` cannot be dropped). -/
theorem not_isHarmonicNormalFamilyOn_nat_mul :
    ¬ IsHarmonicNormalFamilyOn (fun (n : ℕ) (z : ℂ) ↦ (n : ℂ) * z) (Metric.ball (0 : ℂ) 1) := by
  intro hnorm
  obtain ⟨φ, hφ, H, hH_cont, _, hconv⟩ := hnorm id strictMono_id
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hH0 : H 0 = !₂[-1, 0, 0] := by
    have ht : Tendsto (fun k ↦ riemannSphereMap ((φ k : ℂ) * 0)) atTop (𝓝 (H 0)) :=
      hconv.tendsto_at h0_mem
    have hconst : (fun k ↦ riemannSphereMap ((φ k : ℂ) * 0)) = fun _ ↦ !₂[-1, 0, 0] := by
      funext k
      rw [mul_zero, riemannSphereMap_eq_southPole_iff]
    rw [hconst] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have hH_nz : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → H z = !₂[1, 0, 0] := by
    intro z hz hzne
    have ht : Tendsto (fun k ↦ riemannSphereMap ((φ k : ℂ) * z)) atTop (𝓝 (H z)) :=
      hconv.tendsto_at hz
    have hnorth : Tendsto (fun k ↦ riemannSphereMap ((φ k : ℂ) * z)) atTop (𝓝 !₂[1, 0, 0]) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hzne
      obtain ⟨K, hK⟩ := exists_nat_gt (2 / (ε * ‖z‖))
      refine ⟨K, fun k hk ↦ ?_⟩
      have hfk_gt : (2 : ℝ) / (ε * ‖z‖) < (φ k : ℝ) := by
        have hle : (K : ℝ) ≤ φ k := by exact_mod_cast hk.trans (hφ.id_le k)
        exact hK.trans_le hle
      have hprod_gt : 2 / ε < ‖(φ k : ℂ) * z‖ := by
        rw [norm_mul, Complex.norm_natCast]
        have h2 := mul_lt_mul_of_pos_right hfk_gt hz_pos
        have hmul : 2 / (ε * ‖z‖) * ‖z‖ = 2 / ε := by field_simp [hε.ne', hz_pos.ne']
        rwa [hmul] at h2
      rw [dist_eq_norm, norm_riemannSphereMap_sub_northPole]
      have hlt_sqrt : ‖(φ k : ℂ) * z‖ < Real.sqrt (1 + ‖(φ k : ℂ) * z‖ ^ 2) := by
        have h1 : ‖(φ k : ℂ) * z‖ ^ 2 < 1 + ‖(φ k : ℂ) * z‖ ^ 2 := by linarith
        have h2 := Real.sqrt_lt_sqrt (sq_nonneg ‖(φ k : ℂ) * z‖) h1
        rwa [Real.sqrt_sq (norm_nonneg _)] at h2
      have hsq : 2 / ε < Real.sqrt (1 + ‖(φ k : ℂ) * z‖ ^ 2) := hprod_gt.trans hlt_sqrt
      have hsqrt_pos : 0 < Real.sqrt (1 + ‖(φ k : ℂ) * z‖ ^ 2) := by positivity
      rw [div_lt_iff₀ hsqrt_pos]
      rw [div_lt_iff₀ hε] at hsq
      linarith
    exact tendsto_nhds_unique ht hnorth
  have hlim_H : Tendsto (fun t : ℝ ↦ H (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (H 0)) := by
    have hcont0 : ContinuousAt (fun t : ℝ ↦ (t : ℂ)) 0 := Complex.continuous_ofReal.continuousAt
    have hmap : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[>] 0) (𝓝[ball (0 : ℂ) 1] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hcont0.tendsto.mono_left nhdsWithin_le_nhds, by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
        simpa [mem_ball_zero_iff, abs_of_pos ht.1] using ht.2⟩
    exact (hH_cont 0 h0_mem).tendsto.comp hmap
  have hconst_N : Tendsto (fun t : ℝ ↦ H (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 !₂[1, 0, 0]) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have ht_mem : (t : ℂ) ∈ ball (0 : ℂ) 1 := by
      simpa [mem_ball_zero_iff, abs_of_pos ht.1] using ht.2
    exact (hH_nz (t : ℂ) ht_mem (ofReal_ne_zero.mpr ht.1.ne')).symm
  have heq_poles : H 0 = !₂[1, 0, 0] := tendsto_nhds_unique hlim_H hconst_N
  rw [hH0] at heq_poles
  have h0_coord :=
    congrFun (congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ (x : Fin 3 → ℝ)) heq_poles) 0
  norm_num at h0_coord

end Witness

end Complex

