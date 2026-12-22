module

public import PaperLib.Analysis.PlanarElasticScattering.RellichLemma.Scalar
public import PaperLib.Analysis.SpecialFunctions.HankelHelmholtz.FundSol

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Weyl Vertical Wavenumber, 1D Slice Kernel, and Half-Plane Wave-Packet Potential

This module defines the real propagating vertical wavenumber
`TemperedDistribution.weylVerticalWaveNumber`, the 1D Weyl Fourier-slice kernel
`TemperedDistribution.weylSliceKernel`, and the two-dimensional wave-packet Weyl potential
`TemperedDistribution.weylSlicePot`, proving `C^2` regularity, the
inhomogeneous Helmholtz PDE `(Δ + 1) U = -(𝓕⁻ ψ ⊗ ρ)`, and the outgoing Sommerfeld radiation
condition `√‖x‖ * ‖∂_r U(x) - i U(x)‖ → 0` as `‖x‖ → ∞`.

## Main declarations

* `TemperedDistribution.weylVerticalWaveNumber`,
  `TemperedDistribution.weylVerticalWaveNumber_def`,
  `TemperedDistribution.weylVerticalWaveNumber_neg`,
  `TemperedDistribution.weylVerticalWaveNumber_neg_left`,
  `TemperedDistribution.weylVerticalWaveNumber_div_two_pi`,
  `TemperedDistribution.weylVerticalWaveNumber_nonneg`,
  `TemperedDistribution.weylVerticalWaveNumber_pos`,
  `TemperedDistribution.sq_weylVerticalWaveNumber`.
* `TemperedDistribution.weylSliceKernel`, `TemperedDistribution.weylSliceKernel_def`,
  `TemperedDistribution.weylSliceKernel_neg_y`, `TemperedDistribution.weylSliceKernel_neg_xi`,
  `TemperedDistribution.weylSliceKernel_eq_helmholtzFundSol1D`,
  `TemperedDistribution.norm_weylSliceKernel`.
* `TemperedDistribution.weylSlicePot`, `TemperedDistribution.weylSlicePot_def`,
  `TemperedDistribution.contDiff_weylSlicePot`,
  `TemperedDistribution.planarScalarLaplacian_weylSlicePot_add`,
  `TemperedDistribution.tendsto_sommerfeld_weylSlicePot`.

## References

* Clemens Kirisits, Noemi Naujoks, Otmar Scherzer, *Diffraction Tomography for a Generalized
  Incident Field*, arXiv:2403.16835 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff FourierTransform InnerProductSpace LineDeriv Real RealInnerProductSpace
  SchwartzMap

namespace TemperedDistribution

/-! ### Section 1: Weyl Vertical Wavenumber and 1D Slice Kernel -/

/-- Vertical Helmholtz wavenumber `γ(k₀, ξ) = √(k₀² - (2π ξ)²)` on the 1D Fourier slice. -/
def weylVerticalWaveNumber (k₀ ξ : ℝ) : ℝ :=
  Real.sqrt (k₀ ^ 2 - (2 * Real.pi * ξ) ^ 2)

/-- Definitional unfolding of `weylVerticalWaveNumber`. -/
lemma weylVerticalWaveNumber_def (k₀ ξ : ℝ) :
    weylVerticalWaveNumber k₀ ξ = Real.sqrt (k₀ ^ 2 - (2 * Real.pi * ξ) ^ 2) := by rfl

@[simp, grind =]
theorem weylVerticalWaveNumber_neg (k₀ ξ : ℝ) :
    weylVerticalWaveNumber k₀ (-ξ) = weylVerticalWaveNumber k₀ ξ := by
  simp [weylVerticalWaveNumber_def]

@[simp, grind =]
theorem weylVerticalWaveNumber_neg_left (k₀ ξ : ℝ) :
    weylVerticalWaveNumber (-k₀) ξ = weylVerticalWaveNumber k₀ ξ := by
  simp [weylVerticalWaveNumber_def]

@[simp, grind =]
theorem weylVerticalWaveNumber_div_two_pi (k₀ η : ℝ) :
    weylVerticalWaveNumber k₀ (η / (2 * Real.pi)) = Real.sqrt (k₀ ^ 2 - η ^ 2) := by
  rw [weylVerticalWaveNumber_def, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero)]

theorem weylVerticalWaveNumber_nonneg (k₀ ξ : ℝ) : 0 ≤ weylVerticalWaveNumber k₀ ξ :=
  Real.sqrt_nonneg _

/-- Strict positivity of `weylVerticalWaveNumber k₀ ξ` inside the propagating band
`|2 * π * ξ| < k₀`. -/
theorem weylVerticalWaveNumber_pos {k₀ ξ : ℝ} (h : |2 * Real.pi * ξ| < k₀) :
    0 < weylVerticalWaveNumber k₀ ξ := by
  rw [weylVerticalWaveNumber_def, Real.sqrt_pos, sub_pos]
  exact sq_lt_sq.mpr (by rwa [abs_of_pos ((abs_nonneg _).trans_lt h)])

/-- Squared vertical wavenumber `weylVerticalWaveNumber k₀ ξ ^ 2 = k₀ ^ 2 - (2 * π * ξ) ^ 2`
for `|2 * π * ξ| ≤ k₀`. -/
theorem sq_weylVerticalWaveNumber {k₀ ξ : ℝ} (h : |2 * Real.pi * ξ| ≤ k₀) :
    weylVerticalWaveNumber k₀ ξ ^ 2 = k₀ ^ 2 - (2 * Real.pi * ξ) ^ 2 := by
  rw [weylVerticalWaveNumber_def, Real.sq_sqrt (sub_nonneg.mpr ?_)]
  exact sq_le_sq.mpr (by rwa [abs_of_nonneg ((abs_nonneg _).trans h)])

/-- One-dimensional Weyl Fourier-slice kernel
`i * exp (i * γ(k₀, ξ) * |y|) / (2 * γ(k₀, ξ))` for the 2D outgoing Helmholtz Green function. -/
def weylSliceKernel (k₀ y ξ : ℝ) : ℂ :=
  Complex.I * Complex.exp (Complex.I * ((weylVerticalWaveNumber k₀ ξ * |y| : ℝ) : ℂ)) /
    (2 * (weylVerticalWaveNumber k₀ ξ : ℂ))

/-- Definitional unfolding of `weylSliceKernel`. -/
lemma weylSliceKernel_def (k₀ y ξ : ℝ) :
    weylSliceKernel k₀ y ξ =
      Complex.I * Complex.exp (Complex.I * ((weylVerticalWaveNumber k₀ ξ * |y| : ℝ) : ℂ)) /
        (2 * (weylVerticalWaveNumber k₀ ξ : ℂ)) := by rfl

@[simp, grind =]
theorem weylSliceKernel_neg_y (k₀ y ξ : ℝ) :
    weylSliceKernel k₀ (-y) ξ = weylSliceKernel k₀ y ξ := by
  simp [weylSliceKernel_def, abs_neg]

@[simp, grind =]
theorem weylSliceKernel_neg_xi (k₀ y ξ : ℝ) :
    weylSliceKernel k₀ y (-ξ) = weylSliceKernel k₀ y ξ := by
  simp [weylSliceKernel_def]

/-- Exact factorization of `weylSliceKernel k₀ y ξ` through the 1D outgoing Helmholtz fundamental
solution `helmholtzFundSol1D`. -/
theorem weylSliceKernel_eq_helmholtzFundSol1D (k₀ y ξ : ℝ) :
    weylSliceKernel k₀ y ξ =
      (weylVerticalWaveNumber k₀ ξ : ℂ)⁻¹ *
        helmholtzFundSol1D (weylVerticalWaveNumber k₀ ξ * y) := by
  rw [weylSliceKernel_def, helmholtzFundSol1D_def, abs_mul,
    abs_of_nonneg (weylVerticalWaveNumber_nonneg k₀ ξ), Complex.ofReal_mul]
  ring

/-- Constant modulus `‖weylSliceKernel k₀ y ξ‖ = (2 * weylVerticalWaveNumber k₀ ξ)⁻¹` across `y`
in the propagating band `|2 * π * ξ| < k₀`. -/
theorem norm_weylSliceKernel {k₀ ξ : ℝ} (h : |2 * Real.pi * ξ| < k₀) (y : ℝ) :
    ‖weylSliceKernel k₀ y ξ‖ = (2 * weylVerticalWaveNumber k₀ ξ)⁻¹ := by
  have hpos := weylVerticalWaveNumber_pos h
  rw [weylSliceKernel_eq_helmholtzFundSol1D, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hpos.le, norm_helmholtzFundSol1D]
  ring

/-! ### Section 2: Weyl Packet Potential Regularity, Helmholtz PDE, and Sommerfeld Decay -/

/-- Two-dimensional Weyl wave-packet potential synthesized from frequency density `ψ` and
vertical source profile `ρ`. -/
def weylSlicePot (ψ ρ : 𝓢(ℝ, ℂ)) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∫ ξ : ℝ, ψ ξ * Complex.exp (2 * Real.pi * Complex.I * (x 0 : ℂ) * (ξ : ℂ)) *
    (∫ s : ℝ, ρ s * weylSliceKernel 1 (x 1 - s) ξ)

/-- Definitional unfolding of `weylSlicePot`. -/
lemma weylSlicePot_def (ψ ρ : 𝓢(ℝ, ℂ)) (x : EuclideanSpace ℝ (Fin 2)) :
    weylSlicePot ψ ρ x =
      ∫ ξ : ℝ, ψ ξ * Complex.exp (2 * Real.pi * Complex.I * (x 0 : ℂ) * (ξ : ℂ)) *
        (∫ s : ℝ, ρ s * weylSliceKernel 1 (x 1 - s) ξ) := by rfl

private lemma inner_planarBasis (i : Fin 2) (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪Elasticity.planarBasis i, v⟫_ℝ = v i := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  fin_cases i <;> simp

private lemma contDiff2_of_fderiv_split {I : Type*} (F : I → EuclideanSpace ℝ (Fin 2) → ℂ)
    (D₀ D₁ : I → I)
    (hf : ∀ i x, HasFDerivAt (F i) ((innerSL ℝ (Elasticity.planarBasis 0)).smulRight (F (D₀ i) x) +
      (innerSL ℝ (Elasticity.planarBasis 1)).smulRight (F (D₁ i) x)) x) (i : I) :
    ContDiff ℝ 2 (F i) := by
  have hd : ∀ j, Differentiable ℝ (F j) := fun j x ↦ (hf j x).differentiableAt
  have hfe : ∀ j v x, fderiv ℝ (F j) x v = v 0 • F (D₀ j) x + v 1 • F (D₁ j) x := fun j v x ↦ by
    rw [(hf j x).fderiv]
    simp [inner_planarBasis]
  have hc1 : ∀ j, ContDiff ℝ 1 (F j) := fun j ↦
    (contDiff_succ_iff_fderiv_apply (n := (0 : ℕ∞ω))).mpr ⟨hd j, by simp, fun v ↦ by
      rw [funext (hfe j v), contDiff_zero]
      exact ((hd _).continuous.const_smul (v 0)).add ((hd _).continuous.const_smul (v 1))⟩
  exact (contDiff_succ_iff_fderiv_apply (n := (1 : ℕ∞ω))).mpr ⟨hd i, by simp, fun v ↦ by
    rw [funext (hfe i v)]
    exact ((hc1 _).const_smul (v 0)).add ((hc1 _).const_smul (v 1))⟩

private lemma radialDerivScalar_eq_planarPartial_sum {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    Elasticity.radialDerivScalar f x =
      ((‖x‖⁻¹ * x 0 : ℝ) : ℂ) * Elasticity.planarPartial 0 f x +
        ((‖x‖⁻¹ * x 1 : ℝ) : ℂ) * Elasticity.planarPartial 1 f x := by
  rw [Elasticity.radialDerivScalar_of_ne_zero f hx,
    show ‖x‖⁻¹ • x = (‖x‖⁻¹ * x 0) • Elasticity.planarBasis 0 +
      (‖x‖⁻¹ * x 1) • Elasticity.planarBasis 1 from
      Elasticity.euclideanRealFinTwo_ext (by simp) (by simp),
    map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul,
    ← Elasticity.planarPartial_def, ← Elasticity.planarPartial_def]

private lemma schwartz_seminorm0_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : 𝓢(E, ℂ)) (w : E) : ‖h w‖ ≤ SchwartzMap.seminorm ℂ 0 0 h := by
  simpa [norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℂ 0 0 h w

private lemma abs_two_pi_mul_lt_one_of_mem_Icc {b' ξ : ℝ} (hb' : b' < (2 * Real.pi)⁻¹)
    (hξ : ξ ∈ Icc (-b') b') : |2 * Real.pi * ξ| < 1 := by
  have h1 : 0 < 2 * Real.pi := by positivity
  have h2 : 2 * Real.pi * b' < 1 :=
    (mul_lt_mul_of_pos_left hb' h1).trans_eq (mul_inv_cancel₀ h1.ne')
  rw [abs_mul, abs_of_pos h1]
  nlinarith [abs_le.mpr hξ]

private lemma weylVerticalWaveNumber_pos_of_mem_Icc {b' ξ : ℝ} (hb' : b' < (2 * Real.pi)⁻¹)
    (hξ : ξ ∈ Icc (-b') b') : 0 < weylVerticalWaveNumber 1 ξ :=
  weylVerticalWaveNumber_pos (abs_two_pi_mul_lt_one_of_mem_Icc hb' hξ)

private lemma continuous_weylVerticalWaveNumber (k₀ : ℝ) :
    Continuous (weylVerticalWaveNumber k₀) := by
  rw [show weylVerticalWaveNumber k₀ = fun ξ ↦ Real.sqrt (k₀ ^ 2 - (2 * Real.pi * ξ) ^ 2) from
    funext (weylVerticalWaveNumber_def k₀)]
  fun_prop

private lemma schwartz_eq_zero_of_notMem_Ioo {f : ℝ → ℂ} {a b : ℝ}
    (hf : tsupport f ⊆ Ioo a b) {t : ℝ} (ht : t ∉ Ioo a b) : f t = 0 :=
  image_eq_zero_of_notMem_tsupport fun hm ↦ ht (hf hm)

private lemma schwartz_eq_zero_of_notMem_Ioc {f : ℝ → ℂ} {a b : ℝ}
    (hf : tsupport f ⊆ Ioo a b) {t : ℝ} (ht : t ∉ Ioc a b) : f t = 0 :=
  image_eq_zero_of_notMem_tsupport fun hm ↦ ht ⟨(hf hm).1, (hf hm).2.le⟩

private lemma schwartz_hasDerivAt (φ : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    HasDerivAt (φ : ℝ → ℂ) (SchwartzMap.derivCLM ℂ ℂ φ ξ) ξ := by
  simpa [SchwartzMap.derivCLM_apply] using ((φ.smooth ⊤).differentiable (by simp) ξ).hasDerivAt

private lemma hasDerivAt_weylVerticalWaveNumber {ξ : ℝ} (hξ : |2 * Real.pi * ξ| < 1) :
    HasDerivAt (weylVerticalWaveNumber 1)
      (-(4 * Real.pi ^ 2 * ξ) / weylVerticalWaveNumber 1 ξ) ξ := by
  have hpos : 0 < 1 - (2 * Real.pi * ξ) ^ 2 :=
    by nlinarith [abs_lt.mp hξ, abs_nonneg (2 * Real.pi * ξ)]
  have hd : HasDerivAt (fun t : ℝ ↦ 1 - (2 * Real.pi * t) ^ 2) (-(8 * Real.pi ^ 2 * ξ)) ξ :=
    ((hasDerivAt_const ξ (1 : ℝ)).sub
      (((hasDerivAt_id' ξ).const_mul (2 * Real.pi)).pow 2)).congr_deriv (by simp; ring)
  rw [show weylVerticalWaveNumber 1 = fun y ↦ √(1 - (2 * Real.pi * y) ^ 2) from
    funext fun y ↦ by simp [weylVerticalWaveNumber_def]]
  exact (hd.sqrt hpos.ne').congr_deriv (by simp; ring)

private def schwartzReflTranslate1D (ρ : 𝓢(ℝ, ℂ)) (t : ℝ) : 𝓢(ℝ, ℂ) :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearIsometryEquiv.neg ℝ).toContinuousLinearEquiv ρ).compSubConstCLM ℂ t

private lemma schwartzReflTranslate1D_apply (ρ : 𝓢(ℝ, ℂ)) (t z : ℝ) :
    schwartzReflTranslate1D ρ t z = ρ (t - z) := by
  simp [schwartzReflTranslate1D, neg_sub]

private lemma integral_eq_mul_integral_comp_mul_pos {f : ℝ → ℂ} {c : ℝ} (hc : 0 < c) :
    (∫ x : ℝ, f x) = (c : ℂ) * ∫ u : ℝ, f (c * u) := by
  have hcomp := Measure.integral_comp_mul_left f c
  rw [abs_inv, abs_of_pos hc, Complex.real_smul] at hcomp
  rw [hcomp, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hc.ne', Complex.ofReal_one, one_mul]

private lemma norm_exp_I_ofReal (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma weylSliceKernel_helmholtz1D_id (ρ : 𝓢(ℝ, ℂ)) {ξ : ℝ}
    (hγ : 0 < weylVerticalWaveNumber 1 ξ) (t : ℝ) :
    (∫ z : ℝ, (Δ (ρ : ℝ → ℂ)) (t - z) * weylSliceKernel 1 z ξ) +
      ((weylVerticalWaveNumber 1 ξ) ^ 2 : ℂ) * (∫ z : ℝ, ρ (t - z) * weylSliceKernel 1 z ξ) =
      -ρ t := by
  set γ : ℝ := weylVerticalWaveNumber 1 ξ
  have hγc : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ.ne'
  let E : ℝ ≃L[ℝ] ℝ := (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 γ hγ.ne')).symm
  let φ : 𝓢(ℝ, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ E (schwartzReflTranslate1D ρ t)
  have hφ : ∀ u : ℝ, φ u = ρ (t - γ⁻¹ * u) :=
    fun u ↦ by simp [φ, E, schwartzReflTranslate1D_apply, mul_comm]
  have hlap : ∀ u : ℝ, Δ (φ : ℝ → ℂ) u =
      ((γ⁻¹ : ℝ) : ℂ) ^ 2 * (Δ (ρ : ℝ → ℂ)) (t - γ⁻¹ * u) := fun u ↦ by
    rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real,
      InnerProductSpace.laplacian_eq_iteratedDeriv_real,
      iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
    have hg : ∀ r : ℝ, HasDerivAt (fun x : ℝ ↦ t - γ⁻¹ * x) (-γ⁻¹) r :=
      fun r ↦ by simpa using ((hasDerivAt_id' r).const_mul γ⁻¹).const_sub t
    let ρ' : 𝓢(ℝ, ℂ) := SchwartzMap.derivCLM ℂ ℂ ρ
    have hd1 : deriv (φ : ℝ → ℂ) = fun s ↦ -((γ⁻¹ : ℝ) : ℂ) * ρ' (t - γ⁻¹ * s) :=
      funext fun s ↦ by
        rw [show (φ : ℝ → ℂ) = (ρ : ℝ → ℂ) ∘ fun r ↦ t - γ⁻¹ * r from funext hφ,
          ((schwartz_hasDerivAt ρ (t - γ⁻¹ * s)).scomp s (hg s)).deriv]
        simp [ρ', Complex.real_smul]
    rw [hd1, show (fun s ↦ -((γ⁻¹ : ℝ) : ℂ) * ρ' (t - γ⁻¹ * s)) =
      fun s ↦ -((γ⁻¹ : ℝ) : ℂ) * ((ρ' : ℝ → ℂ) ∘ fun r ↦ t - γ⁻¹ * r) s from rfl,
      deriv_const_mul _ ((schwartz_hasDerivAt ρ' (t - γ⁻¹ * u)).scomp u (hg u)).differentiableAt,
      ((schwartz_hasDerivAt ρ' (t - γ⁻¹ * u)).scomp u (hg u)).deriv]
    change -((γ⁻¹ : ℝ) : ℂ) * ((-γ⁻¹) • deriv (deriv (ρ : ℝ → ℂ)) (t - γ⁻¹ * u)) = _
    simp [Complex.real_smul]
    ring
  have hpde := congrArg (fun T : 𝓢'(ℝ, ℂ) ↦ T φ) neg_laplacian_sub_helmholtzFundSol1DTempered
  simp only [sub_apply, neg_apply, laplacian_apply_apply, helmholtzFundSol1DTempered_apply,
    TemperedDistribution.delta_apply, SchwartzMap.laplacian_apply] at hpde
  have hscale : ∀ f : ℝ → ℂ, (∫ u : ℝ, f (γ⁻¹ * u) * helmholtzFundSol1D u) =
      (γ : ℂ) * ∫ z : ℝ, f z * helmholtzFundSol1D (γ * z) := fun f ↦ by
    rw [integral_eq_mul_integral_comp_mul_pos hγ]
    congr 1
    exact integral_congr_ae (.of_forall fun z ↦ by
      dsimp only
      rw [← mul_assoc, mul_comm γ⁻¹ γ, mul_inv_cancel₀ hγ.ne', one_mul])
  have h1 : (∫ u : ℝ, -(Δ (φ : ℝ → ℂ) u * helmholtzFundSol1D u)) =
      -((γ : ℂ)⁻¹) * ∫ z : ℝ, (Δ (ρ : ℝ → ℂ)) (t - z) * helmholtzFundSol1D (γ * z) := by
    have hcongr : (∫ u : ℝ, -(Δ (φ : ℝ → ℂ) u * helmholtzFundSol1D u)) =
        -((γ⁻¹ : ℝ) : ℂ) ^ 2 * ∫ u : ℝ, (Δ (ρ : ℝ → ℂ)) (t - γ⁻¹ * u) * helmholtzFundSol1D u := by
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun u ↦ by dsimp; rw [hlap u]; ring)
    rw [hcongr]
    have hsc := hscale (fun z : ℝ ↦ (Δ (ρ : ℝ → ℂ)) (t - z))
    rw [hsc, Complex.ofReal_inv]
    calc -((γ : ℂ)⁻¹) ^ 2 * ((γ : ℂ) *
            ∫ z : ℝ, (Δ (ρ : ℝ → ℂ)) (t - z) * helmholtzFundSol1D (γ * z))
        = (-((γ : ℂ)⁻¹) * ((γ : ℂ)⁻¹ * (γ : ℂ))) *
            ∫ z : ℝ, (Δ (ρ : ℝ → ℂ)) (t - z) * helmholtzFundSol1D (γ * z) := by ring
      _ = -((γ : ℂ)⁻¹) *
            ∫ z : ℝ, (Δ (ρ : ℝ → ℂ)) (t - z) * helmholtzFundSol1D (γ * z) := by
          rw [inv_mul_cancel₀ hγc, mul_one]
  have h2 : (∫ u : ℝ, φ u * helmholtzFundSol1D u) =
      (γ : ℂ) * ∫ z : ℝ, ρ (t - z) * helmholtzFundSol1D (γ * z) := by
    rw [show (∫ u : ℝ, φ u * helmholtzFundSol1D u) =
        ∫ u : ℝ, ρ (t - γ⁻¹ * u) * helmholtzFundSol1D u from
      integral_congr_ae (.of_forall fun u ↦ by dsimp; rw [hφ u])]
    exact hscale (fun z : ℝ ↦ ρ (t - z))
  rw [← integral_neg, h1, h2, show φ 0 = ρ t by simp [hφ]] at hpde
  have hk_eq : ∀ f : ℝ → ℂ, (∫ z : ℝ, f z * weylSliceKernel 1 z ξ) =
      (γ : ℂ)⁻¹ * ∫ z : ℝ, f z * helmholtzFundSol1D (γ * z) := fun f ↦ by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun z ↦ by
      dsimp
      rw [weylSliceKernel_eq_helmholtzFundSol1D, show weylVerticalWaveNumber 1 ξ = γ from rfl]
      ring)
  rw [hk_eq (fun z ↦ Δ (ρ : ℝ → ℂ) (t - z)), hk_eq (fun z ↦ ρ (t - z))]
  have hcancel : ((γ : ℂ) ^ 2) * ((γ : ℂ)⁻¹ * ∫ z : ℝ, ρ (t - z) * helmholtzFundSol1D (γ * z)) =
      (γ : ℂ) * ∫ z : ℝ, ρ (t - z) * helmholtzFundSol1D (γ * z) := by
    rw [← mul_assoc, sq, mul_assoc (γ : ℂ), mul_inv_cancel₀ hγc, mul_one]
  rw [hcancel]
  linear_combination -hpde

private def mulTwoPiIXi (ψ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun ξ : ℝ ↦ 2 * Real.pi * Complex.I * (ξ : ℂ)) ψ

private lemma mulTwoPiIXi_apply (ψ : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    mulTwoPiIXi ψ ξ = 2 * Real.pi * Complex.I * (ξ : ℂ) * ψ ξ := by
  have hg : Function.HasTemperateGrowth (fun t : ℝ ↦ 2 * Real.pi * Complex.I * (t : ℂ)) :=
    (Function.HasTemperateGrowth.const _).mul Complex.hasTemperateGrowth_ofReal
  simp [mulTwoPiIXi, SchwartzMap.smulLeftCLM_apply_apply hg, smul_eq_mul]

private lemma tsupport_mulTwoPiIXi_subset (ψ : 𝓢(ℝ, ℂ)) :
    tsupport (mulTwoPiIXi ψ : ℝ → ℂ) ⊆ tsupport (ψ : ℝ → ℂ) :=
  closure_mono fun ξ hξ ↦ by
    rw [Function.mem_support, mulTwoPiIXi_apply] at hξ
    exact right_ne_zero_of_mul hξ

private def weylIntegrand (φ σ : 𝓢(ℝ, ℂ)) (x : EuclideanSpace ℝ (Fin 2)) (p : ℝ × ℝ) : ℂ :=
  φ p.1 * weylSliceKernel 1 p.2 p.1 *
    (Complex.exp (2 * Real.pi * Complex.I * (x 0 : ℂ) * (p.1 : ℂ)) * σ (x 1 - p.2))

private lemma integrableOn_weylIntegrand_prod {b' : ℝ} (hb'1 : b' < (2 * Real.pi)⁻¹)
    (M : ℝ) (φ σ : 𝓢(ℝ, ℂ)) (x : EuclideanSpace ℝ (Fin 2)) :
    IntegrableOn (weylIntegrand φ σ x) (Ioc (-b') b' ×ˢ Ioc (-M) M) (volume.prod volume) := by
  have hcγ : Continuous (weylVerticalWaveNumber 1) := continuous_weylVerticalWaveNumber 1
  have hc : ContinuousOn (weylIntegrand φ σ x) (Icc (-b') b' ×ˢ Icc (-M) M) := by
    change ContinuousOn (fun p : ℝ × ℝ ↦ φ p.1 *
      (Complex.I * Complex.exp (Complex.I * ((weylVerticalWaveNumber 1 p.1 * |p.2| : ℝ) : ℂ)) /
        (2 * (weylVerticalWaveNumber 1 p.1 : ℂ))) *
      (Complex.exp (2 * Real.pi * Complex.I * (x 0 : ℂ) * (p.1 : ℂ)) * σ (x 1 - p.2))) _
    exact ((φ.continuous.comp continuous_fst).continuousOn.mul
      (ContinuousOn.div (by fun_prop) (by fun_prop)
        fun (p : ℝ × ℝ) (hp : p ∈ Icc (-b') b' ×ˢ Icc (-M) M) ↦
          mul_ne_zero two_ne_zero
            (Complex.ofReal_ne_zero.mpr (weylVerticalWaveNumber_pos_of_mem_Icc hb'1 hp.1).ne'))).mul
      (by fun_prop)
  exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

private lemma exists_bound_weylSliceKernel {b' : ℝ} (hb'1 : b' < (2 * Real.pi)⁻¹) :
    ∃ CK ≥ 0, ∀ ξ ∈ Icc (-b') b', ∀ z : ℝ, ‖weylSliceKernel 1 z ξ‖ ≤ CK := by
  have hc : ContinuousOn (fun ξ : ℝ ↦ (2 * weylVerticalWaveNumber 1 ξ)⁻¹) (Icc (-b') b') :=
    (continuous_const.mul (continuous_weylVerticalWaveNumber 1)).continuousOn.inv₀
      fun ξ hξ ↦ mul_ne_zero two_ne_zero (weylVerticalWaveNumber_pos_of_mem_Icc hb'1 hξ).ne'
  obtain ⟨CK, hCK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨max CK 0, le_max_right _ _, fun ξ hξ z ↦ ?_⟩
  rw [norm_weylSliceKernel (abs_two_pi_mul_lt_one_of_mem_Icc hb'1 hξ) z]
  have h1 := (hCK ξ hξ).trans (le_max_left CK 0)
  have hnn : 0 ≤ (2 * weylVerticalWaveNumber 1 ξ)⁻¹ :=
    inv_nonneg.mpr (mul_nonneg zero_le_two (weylVerticalWaveNumber_nonneg 1 ξ))
  rwa [Real.norm_of_nonneg hnn] at h1

private lemma weylInner_eq_setIntegral {σ : 𝓢(ℝ, ℂ)} {R₀ M t ξ : ℝ}
    (hσ : tsupport (σ : ℝ → ℂ) ⊆ Ioo (-R₀) R₀) (hM : |t| + R₀ + 2 ≤ M) :
    (∫ z : ℝ, σ (t - z) * weylSliceKernel 1 z ξ) =
      ∫ z in Ioc (-M) M, σ (t - z) * weylSliceKernel 1 z ξ := by
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ ?_).symm
  have hz_out : t - z ∉ Ioo (-R₀) R₀ := fun hm ↦ by
    rw [mem_Ioc, not_and_or, not_lt, not_le] at hz
    rcases hz with hz1 | hz2 <;> linarith [hm.1, hm.2, le_abs_self t, neg_abs_le t]
  simp [schwartz_eq_zero_of_notMem_Ioo hσ hz_out]

private lemma weylSlicePot_eq_setIntegral_Ioc {φ σ : 𝓢(ℝ, ℂ)} {b' : ℝ}
    (hφ : tsupport (φ : ℝ → ℂ) ⊆ Ioo (-b') b') (x : EuclideanSpace ℝ (Fin 2)) :
    weylSlicePot φ σ x = ∫ ξ in Ioc (-b') b', φ ξ *
      Complex.exp (2 * Real.pi * Complex.I * (x 0 : ℂ) * (ξ : ℂ)) *
      (∫ z : ℝ, σ (x 1 - z) * weylSliceKernel 1 z ξ) := by
  rw [show weylSlicePot φ σ x = ∫ ξ in Ioc (-b') b', φ ξ *
      Complex.exp (2 * Real.pi * Complex.I * (x 0 : ℂ) * (ξ : ℂ)) *
      (∫ s : ℝ, σ s * weylSliceKernel 1 (x 1 - s) ξ) from
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ hξ ↦ by
      simp [schwartz_eq_zero_of_notMem_Ioc hφ hξ]).symm]
  refine setIntegral_congr_fun measurableSet_Ioc fun ξ _ ↦ ?_
  congr 1
  exact (integral_sub_left_eq_self (fun s ↦ σ s * weylSliceKernel 1 (x 1 - s) ξ) volume
    (x 1)).symm.trans (integral_congr_ae (.of_forall fun z ↦ by simp))

private lemma weylSlicePot_eq_prodIntegral {ψ ρ : 𝓢(ℝ, ℂ)} {b' R₀ M : ℝ}
    (hb'1 : b' < (2 * Real.pi)⁻¹) (hψ : tsupport (ψ : ℝ → ℂ) ⊆ Ioo (-b') b')
    (hρ : tsupport (ρ : ℝ → ℂ) ⊆ Ioo (-R₀) R₀)
    {x : EuclideanSpace ℝ (Fin 2)} (hM : |x 1| + R₀ + 2 ≤ M) :
    weylSlicePot ψ ρ x = ∫ p in Ioc (-b') b' ×ˢ Ioc (-M) M, weylIntegrand ψ ρ x p := by
  rw [Measure.volume_eq_prod, setIntegral_prod _ (integrableOn_weylIntegrand_prod hb'1 M ψ ρ x),
    weylSlicePot_eq_setIntegral_Ioc hψ x]
  refine setIntegral_congr_fun measurableSet_Ioc fun ξ _ ↦ ?_
  rw [weylInner_eq_setIntegral hρ hM, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioc fun z _ ↦ by dsimp [weylIntegrand]; ring

private lemma norm_exp_two_pi_I_mul (a b : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (b : ℂ))‖ = 1 := by
  rw [show 2 * Real.pi * Complex.I * (a : ℂ) * (b : ℂ) =
    Complex.I * ((2 * Real.pi * a * b : ℝ) : ℂ) by push_cast; ring, norm_exp_I_ofReal]

private lemma hasFDerivAt_weylSlicePot {ψ ρ : 𝓢(ℝ, ℂ)} {b' R₀ : ℝ}
    (hb'1 : b' < (2 * Real.pi)⁻¹) (hψ : tsupport (ψ : ℝ → ℂ) ⊆ Ioo (-b') b')
    (hρ : tsupport (ρ : ℝ → ℂ) ⊆ Ioo (-R₀) R₀) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (weylSlicePot ψ ρ)
      ((innerSL ℝ (Elasticity.planarBasis 0)).smulRight (weylSlicePot (mulTwoPiIXi ψ) ρ x₀) +
        (innerSL ℝ (Elasticity.planarBasis 1)).smulRight
          (weylSlicePot ψ (SchwartzMap.derivCLM ℂ ℂ ρ) x₀)) x₀ := by
  let M : ℝ := |x₀ 1| + R₀ + 3
  let μ : Measure (ℝ × ℝ) := volume.restrict (Ioc (-b') b' ×ˢ Ioc (-M) M)
  have hS_fin : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top⟩
  let L₀ := innerSL ℝ (Elasticity.planarBasis 0)
  let L₁ := innerSL ℝ (Elasticity.planarBasis 1)
  let ψ₁ := mulTwoPiIXi ψ
  let ρ₁ := SchwartzMap.derivCLM ℂ ℂ ρ
  let F' := fun x p ↦ L₀.smulRight (weylIntegrand ψ₁ ρ x p) + L₁.smulRight (weylIntegrand ψ ρ₁ x p)
  have hball_M : ∀ x ∈ ball x₀ 1, |x 1| + R₀ + 2 ≤ M := fun x hx ↦ by
    have h1 : |x 1 - x₀ 1| < 1 :=
      (PiLp.norm_apply_le (x - x₀) 1).trans_lt (by simpa [dist_eq_norm] using hx)
    have htri := abs_sub_abs_le_abs_sub (x 1) (x₀ 1)
    dsimp [M]
    linarith
  have hint_term : ∀ (φ σ : 𝓢(ℝ, ℂ)) (x : EuclideanSpace ℝ (Fin 2)),
      Integrable (weylIntegrand φ σ x) μ := fun φ σ x ↦ by
    change IntegrableOn _ _ volume
    rw [Measure.volume_eq_prod]
    exact integrableOn_weylIntegrand_prod hb'1 M φ σ x
  have hF'_int : Integrable (F' x₀) μ :=
    ((StrongDual.smulRightL ℝ (EuclideanSpace ℝ (Fin 2)) ℂ L₀).integrable_comp
      (hint_term ψ₁ ρ x₀)).add
      ((StrongDual.smulRightL ℝ (EuclideanSpace ℝ (Fin 2)) ℂ L₁).integrable_comp
        (hint_term ψ ρ₁ x₀))
  obtain ⟨CK, hCK0, hK_le⟩ := exists_bound_weylSliceKernel hb'1
  let C_in : ℝ := (SchwartzMap.seminorm ℂ 0 0 ψ₁ * SchwartzMap.seminorm ℂ 0 0 ρ +
    SchwartzMap.seminorm ℂ 0 0 ψ * SchwartzMap.seminorm ℂ 0 0 ρ₁) * CK
  have hbound : ∀ᵐ p ∂μ, ∀ x ∈ ball x₀ 1, ‖F' x p‖ ≤ C_in := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp x _
    refine ContinuousLinearMap.opNorm_le_bound _ (by dsimp [C_in]; positivity) fun v ↦ ?_
    have hle : ∀ (φ σ : 𝓢(ℝ, ℂ)), ‖weylIntegrand φ σ x p‖ ≤
        SchwartzMap.seminorm ℂ 0 0 φ * CK * SchwartzMap.seminorm ℂ 0 0 σ := fun φ σ ↦ by
      dsimp [weylIntegrand]
      rw [norm_mul, norm_mul, norm_mul, norm_exp_two_pi_I_mul, one_mul]
      exact mul_le_mul (mul_le_mul (schwartz_seminorm0_le φ p.1)
        (hK_le p.1 (Ioc_subset_Icc_self hp.1) p.2) (norm_nonneg _) (by positivity))
        (schwartz_seminorm0_le σ (x 1 - p.2)) (norm_nonneg _) (by positivity)
    simp only [F', add_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      inner_planarBasis, L₀, L₁]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul, Real.norm_eq_abs]
    have t1 := mul_le_mul (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 0)
      (hle ψ₁ ρ) (norm_nonneg _) (norm_nonneg _)
    have t2 := mul_le_mul (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 1)
      (hle ψ ρ₁) (norm_nonneg _) (norm_nonneg _)
    dsimp [C_in]
    linarith
  have hdiff : ∀ᵐ p ∂μ, ∀ x ∈ ball x₀ 1,
      HasFDerivAt (fun y ↦ weylIntegrand ψ ρ y p) (F' x p) x :=
    .of_forall fun p x _ ↦ by
      have hp0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) L₀ x :=
        L₀.hasFDerivAt.congr_of_eventuallyEq (.of_forall fun y ↦ by simp [L₀, inner_planarBasis])
      have hp1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) L₁ x :=
        L₁.hasFDerivAt.congr_of_eventuallyEq (.of_forall fun y ↦ by simp [L₁, inner_planarBasis])
      have hexp_d : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
          Complex.exp (2 * Real.pi * Complex.I * (y 0 : ℂ) * (p.1 : ℂ)))
          (L₀.smulRight (2 * Real.pi * Complex.I * (p.1 : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (x 0 : ℂ) * (p.1 : ℂ)))) x :=
        (((((Complex.ofRealCLM.hasFDerivAt.comp x hp0).const_mul
          (2 * Real.pi * Complex.I)).mul_const (p.1 : ℂ)).cexp).congr_fderiv
            (by ext v; simp [Complex.real_smul]; ring))
      have hρ_d : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ρ (y 1 - p.2))
          (L₁.smulRight (ρ₁ (x 1 - p.2))) x :=
        ((schwartz_hasDerivAt ρ (x 1 - p.2)).hasFDerivAt.comp x (hp1.sub_const p.2)).congr_fderiv
          (by ext v; simp [ρ₁, Complex.real_smul])
      refine ((hexp_d.mul hρ_d).const_mul (ψ p.1 * weylSliceKernel 1 p.2 p.1)).congr_fderiv ?_
      ext v
      simp [F', weylIntegrand, ψ₁, mulTwoPiIXi_apply, Complex.real_smul]
      ring
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ)
    (ball_mem_nhds x₀ zero_lt_one) (.of_forall fun x ↦ (hint_term ψ ρ x).aestronglyMeasurable)
    (hint_term ψ ρ x₀) hF'_int.aestronglyMeasurable hbound
    (integrable_const_iff.mpr (Or.inr hS_fin)) hdiff
  refine (hmain.congr_of_eventuallyEq (Filter.mem_of_superset (ball_mem_nhds x₀ zero_lt_one)
    fun x hx ↦ weylSlicePot_eq_prodIntegral hb'1 hψ hρ (hball_M x hx))).congr_fderiv ?_
  ext v
  rw [ContinuousLinearMap.integral_apply hF'_int]
  simp only [F', add_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    inner_planarBasis, Complex.real_smul, L₀, L₁]
  rw [integral_add ((hint_term ψ₁ ρ x₀).const_mul _) ((hint_term ψ ρ₁ x₀).const_mul _),
    integral_const_mul, integral_const_mul]
  rw [← weylSlicePot_eq_prodIntegral hb'1 ((tsupport_mulTwoPiIXi_subset ψ).trans hψ) hρ
      (hball_M x₀ (mem_ball_self zero_lt_one)),
    ← weylSlicePot_eq_prodIntegral hb'1 hψ
      ((SchwartzMap.tsupport_derivCLM_subset (𝕜 := ℂ) (F := ℂ) ρ).trans hρ)
      (hball_M x₀ (mem_ball_self zero_lt_one))]

private lemma planarPartial_weylSlicePot {ψ ρ : 𝓢(ℝ, ℂ)} {b' R₀ : ℝ}
    (hb'1 : b' < (2 * Real.pi)⁻¹) (hψ : tsupport (ψ : ℝ → ℂ) ⊆ Ioo (-b') b')
    (hρ : tsupport (ρ : ℝ → ℂ) ⊆ Ioo (-R₀) R₀) (x : EuclideanSpace ℝ (Fin 2)) :
    Elasticity.planarPartial 0 (weylSlicePot ψ ρ) x = weylSlicePot (mulTwoPiIXi ψ) ρ x ∧
      Elasticity.planarPartial 1 (weylSlicePot ψ ρ) x =
        weylSlicePot ψ (SchwartzMap.derivCLM ℂ ℂ ρ) x := by
  have hd := hasFDerivAt_weylSlicePot hb'1 hψ hρ x
  refine ⟨?_, ?_⟩ <;> [rw [hd.planarPartial 0]; rw [hd.planarPartial 1]] <;>
    · simp only [add_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        inner_planarBasis]
      simp

/-- `weylSlicePot ψ ρ` is `C^2` everywhere on `ℝ²` when `ψ` is compactly supported strictly
inside `(-b', b') ⊂ (-(2π)⁻¹, (2π)⁻¹)` and `ρ` has bounded support inside `(-R₀, R₀)`. -/
theorem contDiff_weylSlicePot {ψ ρ : 𝓢(ℝ, ℂ)} {b' R₀ : ℝ}
    (hb'1 : b' < (2 * Real.pi)⁻¹) (hψ : tsupport (ψ : ℝ → ℂ) ⊆ Ioo (-b') b')
    (hρ : tsupport (ρ : ℝ → ℂ) ⊆ Ioo (-R₀) R₀) : ContDiff ℝ 2 (weylSlicePot ψ ρ) :=
  let P := { p : 𝓢(ℝ, ℂ) × 𝓢(ℝ, ℂ) //
    tsupport (p.1 : ℝ → ℂ) ⊆ Ioo (-b') b' ∧ tsupport (p.2 : ℝ → ℂ) ⊆ Ioo (-R₀) R₀ }
  contDiff2_of_fderiv_split (fun (p : P) ↦ weylSlicePot p.val.1 p.val.2)
    (fun p ↦ ⟨⟨mulTwoPiIXi p.val.1, p.val.2⟩,
      (tsupport_mulTwoPiIXi_subset p.val.1).trans p.property.1, p.property.2⟩)
    (fun p ↦ ⟨⟨p.val.1, SchwartzMap.derivCLM ℂ ℂ p.val.2⟩,
      p.property.1, (SchwartzMap.tsupport_derivCLM_subset (𝕜 := ℂ) (F :=
          ℂ) p.val.2).trans p.property.2⟩)
    (fun p x ↦ hasFDerivAt_weylSlicePot hb'1 p.property.1 p.property.2 x) ⟨(ψ, ρ), hψ, hρ⟩

/-- Inhomogeneous Helmholtz PDE `(Δ + 1)(weylSlicePot ψ ρ)(x) = -(𝓕⁻ ψ (x 0) * ρ (x 1))`
everywhere on `ℝ²`. -/
theorem planarScalarLaplacian_weylSlicePot_add {ψ ρ : 𝓢(ℝ, ℂ)} {b' R₀ : ℝ}
    (hb'1 : b' < (2 * Real.pi)⁻¹) (hψ : tsupport (ψ : ℝ → ℂ) ⊆ Ioo (-b') b')
    (hρ : tsupport (ρ : ℝ → ℂ) ⊆ Ioo (-R₀) R₀) (x : EuclideanSpace ℝ (Fin 2)) :
    Elasticity.planarScalarLaplacian (weylSlicePot ψ ρ) x + weylSlicePot ψ ρ x =
      -(𝓕⁻ ψ (x 0) * ρ (x 1)) := by
  have hψ1 := (tsupport_mulTwoPiIXi_subset ψ).trans hψ
  have hψ2 := (tsupport_mulTwoPiIXi_subset (mulTwoPiIXi ψ)).trans hψ1
  have hρ1 := (SchwartzMap.tsupport_derivCLM_subset (𝕜 := ℂ) (F := ℂ) ρ).trans hρ
  have hρ2 := (SchwartzMap.tsupport_derivCLM_subset (𝕜 := ℂ) (F := ℂ)
    (SchwartzMap.derivCLM ℂ ℂ ρ)).trans hρ1
  rw [Elasticity.planarScalarLaplacian_def,
    funext fun y ↦ (planarPartial_weylSlicePot hb'1 hψ hρ y).1,
    funext fun y ↦ (planarPartial_weylSlicePot hb'1 hψ hρ y).2,
    (planarPartial_weylSlicePot hb'1 hψ1 hρ x).1, (planarPartial_weylSlicePot hb'1 hψ hρ1 x).2]
  let term : 𝓢(ℝ, ℂ) → 𝓢(ℝ, ℂ) → ℝ → ℂ := fun φ σ ξ ↦
    φ ξ * Complex.exp (2 * Real.pi * Complex.I * (x 0 : ℂ) * (ξ : ℂ)) *
      (∫ z : ℝ, σ (x 1 - z) * weylSliceKernel 1 z ξ)
  have hint_set : ∀ (φ σ : 𝓢(ℝ, ℂ)), tsupport (σ : ℝ → ℂ) ⊆ Ioo (-R₀) R₀ →
      IntegrableOn (term φ σ) (Ioc (-b') b') volume := fun φ σ hσ ↦ by
    have hprod : Integrable (weylIntegrand φ σ x)
        ((volume.restrict (Ioc (-b') b')).prod
          (volume.restrict (Ioc (-(|x 1| + R₀ + 2)) (|x 1| + R₀ + 2)))) := by
      rw [Measure.prod_restrict]
      exact integrableOn_weylIntegrand_prod hb'1 (|x 1| + R₀ + 2) φ σ x
    refine hprod.integral_prod_left.congr (ae_restrict_of_forall_mem measurableSet_Ioc fun ξ _ ↦ ?_)
    dsimp [term]
    rw [weylInner_eq_setIntegral hσ le_rfl, ← integral_const_mul]
    exact (setIntegral_congr_fun measurableSet_Ioc fun z _ ↦ by dsimp [weylIntegrand]; ring).symm
  have ht1 := hint_set (mulTwoPiIXi (mulTwoPiIXi ψ)) ρ hρ
  have ht2 := hint_set ψ (SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ ρ)) hρ2
  rw [weylSlicePot_eq_setIntegral_Ioc hψ2 x, weylSlicePot_eq_setIntegral_Ioc hψ x,
    weylSlicePot_eq_setIntegral_Ioc hψ x]
  change (∫ ξ in Ioc (-b') b', term _ _ ξ) + (∫ ξ in Ioc (-b') b', term _ _ ξ) +
    (∫ ξ in Ioc (-b') b', term _ _ ξ) = _
  rw [← integral_add ht1 ht2, show (∫ ξ in Ioc (-b') b',
      (term (mulTwoPiIXi (mulTwoPiIXi ψ)) ρ ξ +
        term ψ (SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ ρ)) ξ)) +
      ∫ ξ in Ioc (-b') b', term ψ ρ ξ =
    ∫ ξ in Ioc (-b') b', (term (mulTwoPiIXi (mulTwoPiIXi ψ)) ρ ξ +
      term ψ (SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ ρ)) ξ + term ψ ρ ξ) from
    (integral_add (ht1.add ht2) (hint_set ψ ρ hρ)).symm]
  have hpoint : ∀ ξ ∈ Ioc (-b') b',
      term (mulTwoPiIXi (mulTwoPiIXi ψ)) ρ ξ +
        term ψ (SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ ρ)) ξ + term ψ ρ ξ =
      -(ψ ξ * Complex.exp (2 * Real.pi * Complex.I * (x 0 : ℂ) * (ξ : ℂ)) * ρ (x 1)) := by
    intro ξ hξ
    dsimp [term]
    have hξc := Ioc_subset_Icc_self hξ
    have hsq : ((weylVerticalWaveNumber 1 ξ) ^ 2 : ℂ) = 1 - (2 * Real.pi * (ξ : ℂ)) ^ 2 := by
      have hsr := sq_weylVerticalWaveNumber (abs_two_pi_mul_lt_one_of_mem_Icc hb'1 hξc).le
      rw [one_pow] at hsr
      exact_mod_cast hsr
    have h1d := weylSliceKernel_helmholtz1D_id ρ (weylVerticalWaveNumber_pos_of_mem_Icc hb'1 hξc)
      (x 1)
    have hmul : (2 * Real.pi * Complex.I * (ξ : ℂ)) * (2 * Real.pi * Complex.I * (ξ : ℂ) * ψ ξ) *
          Complex.exp (2 * Real.pi * Complex.I * (x 0 : ℂ) * (ξ : ℂ)) *
          (∫ z : ℝ, ρ (x 1 - z) * weylSliceKernel 1 z ξ) +
        ψ ξ * Complex.exp (2 * Real.pi * Complex.I * (x 0 : ℂ) * (ξ : ℂ)) *
          (∫ z : ℝ, ρ (x 1 - z) * weylSliceKernel 1 z ξ) =
        ψ ξ * Complex.exp (2 * Real.pi * Complex.I * (x 0 : ℂ) * (ξ : ℂ)) *
          (((weylVerticalWaveNumber 1 ξ) ^ 2 : ℂ) *
            (∫ z : ℝ, ρ (x 1 - z) * weylSliceKernel 1 z ξ)) := by
      rw [hsq]
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [mulTwoPiIXi_apply, mulTwoPiIXi_apply]
    have hlap_int : (∫ z : ℝ,
          ((SchwartzMap.derivCLM ℂ ℂ) ((SchwartzMap.derivCLM ℂ ℂ) ρ)) (x 1 - z) *
            weylSliceKernel 1 z ξ) =
        ∫ z : ℝ, (Δ (ρ : ℝ → ℂ)) (x 1 - z) * weylSliceKernel 1 z ξ :=
      integral_congr_ae (.of_forall fun z ↦ by
        dsimp only
        rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ,
          iteratedDeriv_one]
        rfl)
    change (2 * Real.pi * Complex.I * (ξ : ℂ)) * (2 * Real.pi * Complex.I * (ξ : ℂ) * ψ ξ) *
        Complex.exp (2 * Real.pi * Complex.I * (x 0 : ℂ) * (ξ : ℂ)) *
        (∫ z : ℝ, ρ (x 1 - z) * weylSliceKernel 1 z ξ) +
      ψ ξ * Complex.exp (2 * Real.pi * Complex.I * (x 0 : ℂ) * (ξ : ℂ)) *
        (∫ z : ℝ, ((SchwartzMap.derivCLM ℂ ℂ) ((SchwartzMap.derivCLM ℂ ℂ) ρ)) (x 1 - z) *
          weylSliceKernel 1 z ξ) +
      ψ ξ * Complex.exp (2 * Real.pi * Complex.I * (x 0 : ℂ) * (ξ : ℂ)) *
        (∫ z : ℝ, ρ (x 1 - z) * weylSliceKernel 1 z ξ) = _
    rw [hlap_int]
    linear_combination hmul +
      ψ ξ * Complex.exp (2 * Real.pi * Complex.I * (x 0 : ℂ) * (ξ : ℂ)) * h1d
  rw [setIntegral_congr_fun measurableSet_Ioc hpoint, integral_neg, integral_mul_const,
    SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  congr 1
  congr 1
  rw [show (∫ ξ : ℝ, Complex.exp ((↑(2 * Real.pi * ⟪ξ, x 0⟫_ℝ) * Complex.I)) • ψ ξ) =
      ∫ ξ : ℝ, ψ ξ * Complex.exp (2 * Real.pi * Complex.I * (x 0 : ℂ) * (ξ : ℂ)) from
    integral_congr_ae (.of_forall fun ξ ↦ by
      dsimp
      rw [mul_comm]
      congr 2
      simp only [conj_trivial]
      push_cast
      ring)]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ hξ ↦ by
    simp [schwartz_eq_zero_of_notMem_Ioc hψ hξ]

private lemma norm_intervalIntegral_mul_deriv_le {a b Cu' Cv : ℝ} (hab : a ≤ b)
    {u u' v v' : ℝ → ℂ} (hua : u a = 0) (hub : u b = 0)
    (hu : ∀ ξ ∈ Icc a b, HasDerivAt u (u' ξ) ξ) (hv : ∀ ξ ∈ Icc a b, HasDerivAt v (v' ξ) ξ)
    (hcu' : ContinuousOn u' (Icc a b)) (hcv' : ContinuousOn v' (Icc a b))
    (hbu' : ∀ ξ ∈ Icc a b, ‖u' ξ‖ ≤ Cu') (hbv : ∀ ξ ∈ Icc a b, ‖v ξ‖ ≤ Cv) :
    ‖∫ ξ in a..b, u ξ * v' ξ‖ ≤ (b - a) * (Cu' * Cv) := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (uIcc_of_le hab ▸ fun ξ hξ ↦ (hu ξ hξ).continuousAt.continuousWithinAt)
    (uIcc_of_le hab ▸ fun ξ hξ ↦ (hv ξ hξ).continuousAt.continuousWithinAt)
    (fun ξ hξ ↦ hu ξ (Ioo_subset_Icc_self (by simpa [min_eq_left hab, max_eq_right hab] using hξ)))
    (fun ξ hξ ↦ hv ξ (Ioo_subset_Icc_self (by simpa [min_eq_left hab, max_eq_right hab] using hξ)))
    (hcu'.intervalIntegrable_of_Icc hab) (hcv'.intervalIntegrable_of_Icc hab)
  rw [hua, hub, zero_mul, zero_mul, sub_self, zero_sub] at hibp
  rw [hibp, norm_neg]
  by_cases hlt : a < b
  · have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (f := fun ξ ↦ u' ξ * v ξ) (C := Cu' * Cv) fun ξ hξ ↦ by
        have hξc := Ioc_subset_Icc_self (uIoc_of_le hab ▸ hξ)
        rw [norm_mul]
        exact mul_le_mul (hbu' ξ hξc) (hbv ξ hξc) (norm_nonneg _)
          ((norm_nonneg _).trans (hbu' ξ hξc))
    rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hle
    linarith
  · obtain rfl : a = b := le_antisymm hab (not_lt.mp hlt)
    simp

private lemma hasDerivAt_weylSliceKernel_xi (z : ℝ) {ξ : ℝ} (hξ : |2 * Real.pi * ξ| < 1) :
    let γ : ℝ := weylVerticalWaveNumber 1 ξ
    let γ' : ℝ := -(4 * Real.pi ^ 2 * ξ) / γ
    HasDerivAt (fun t : ℝ ↦ weylSliceKernel 1 z t)
      ((γ' : ℂ) * (Complex.I * ((|z| : ℝ) : ℂ) - (γ : ℂ)⁻¹) * weylSliceKernel 1 z ξ) ξ := by
  intro γ γ'
  have hγc : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (weylVerticalWaveNumber_pos hξ).ne'
  have hdγ : HasDerivAt (fun t : ℝ ↦ (weylVerticalWaveNumber 1 t : ℂ)) (γ' : ℂ) ξ :=
    (hasDerivAt_weylVerticalWaveNumber hξ).ofReal_comp
  have hd_exp : HasDerivAt (fun t : ℝ ↦
        Complex.exp (Complex.I * ((weylVerticalWaveNumber 1 t * |z| : ℝ) : ℂ)))
      ((Complex.I * (γ' : ℂ) * ((|z| : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((γ * |z| : ℝ) : ℂ))) ξ :=
    (((((hdγ.mul_const ((|z| : ℝ) : ℂ)).const_mul Complex.I).congr_of_eventuallyEq
      (.of_forall fun t ↦ by dsimp only; push_cast; ring))).cexp).congr_deriv
      (by dsimp only [γ]; ring)
  refine ((hd_exp.const_mul Complex.I).div (hdγ.const_mul 2)
    (mul_ne_zero two_ne_zero hγc)).congr_deriv ?_
  rw [weylSliceKernel_def, show weylVerticalWaveNumber 1 ξ = γ from rfl]
  field_simp [hγc]

private lemma norm_weylSlicePot_le_of_strip {φ σ : 𝓢(ℝ, ℂ)} {b' R₀ : ℝ}
    (hb'0 : 0 < b') (hb'1 : b' < (2 * Real.pi)⁻¹) (hR₀ : 0 < R₀)
    (hφ : tsupport (φ : ℝ → ℂ) ⊆ Ioo (-b') b') (hσ : tsupport (σ : ℝ → ℂ) ⊆ Ioo (-R₀) R₀) :
    ∃ C ≥ 0, ∀ x : EuclideanSpace ℝ (Fin 2), |x 1| ≤ R₀ + 1 → x 0 ≠ 0 →
      ‖weylSlicePot φ σ x‖ ≤ C * |x 0|⁻¹ := by
  have hb'_bd : ∀ ξ ∈ Icc (-b') b', |2 * Real.pi * ξ| < 1 :=
    fun ξ hξ ↦ abs_two_pi_mul_lt_one_of_mem_Icc hb'1 hξ
  let M₀ : ℝ := 2 * R₀ + 3
  obtain ⟨CK, _, hK_le⟩ := exists_bound_weylSliceKernel hb'1
  obtain ⟨γₘ, hγₘ_mem, hγₘ_min⟩ := isCompact_Icc.exists_isMinOn
    (⟨0, ⟨by linarith, hb'0.le⟩⟩ : (Icc (-b') b').Nonempty)
    (continuous_weylVerticalWaveNumber 1).continuousOn
  have hγₘ : 0 < weylVerticalWaveNumber 1 γₘ := weylVerticalWaveNumber_pos_of_mem_Icc hb'1 hγₘ_mem
  let Cγ' : ℝ := 4 * Real.pi ^ 2 * b' / weylVerticalWaveNumber 1 γₘ
  let Cu' : ℝ := SchwartzMap.seminorm ℂ 0 0 (SchwartzMap.derivCLM ℂ ℂ φ) * CK +
    SchwartzMap.seminorm ℂ 0 0 φ * (Cγ' * (M₀ + (weylVerticalWaveNumber 1 γₘ)⁻¹) * CK)
  refine ⟨(2 * M₀) * (SchwartzMap.seminorm ℂ 0 0 σ * ((2 * b') * (Cu' * (2 * Real.pi)⁻¹))),
    by positivity, fun x hx1 hx0 ↦ ?_⟩
  have hswap : weylSlicePot φ σ x = ∫ z in Ioc (-M₀) M₀, σ (x 1 - z) *
      ∫ ξ in (-b')..b', (φ ξ * weylSliceKernel 1 z ξ) *
        Complex.exp (2 * Real.pi * Complex.I * (x 0 : ℂ) * (ξ : ℂ)) := by
    have hM0 : |x 1| + R₀ + 2 ≤ M₀ := by dsimp [M₀]; linarith
    have hinv := integrableOn_weylIntegrand_prod hb'1 M₀ φ σ x
    rw [weylSlicePot_eq_prodIntegral hb'1 hφ hσ hM0, Measure.volume_eq_prod]
    have hprod_symm : (∫ p in Ioc (-b') b' ×ˢ Ioc (-M₀) M₀,
          weylIntegrand φ σ x p ∂(volume.prod volume)) =
        ∫ z in Ioc (-M₀) M₀, ∫ ξ in Ioc (-b') b', weylIntegrand φ σ x (ξ, z) := by
      rw [IntegrableOn, ← Measure.prod_restrict] at hinv
      rw [← Measure.prod_restrict]
      exact integral_prod_symm _ hinv
    rw [hprod_symm]
    refine setIntegral_congr_fun measurableSet_Ioc fun z _ ↦ ?_
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioc fun ξ _ ↦ by dsimp [weylIntegrand]; ring
  rw [hswap]
  have hinner : ∀ z ∈ Ioc (-M₀) M₀,
      ‖∫ ξ in (-b')..b', (φ ξ * weylSliceKernel 1 z ξ) *
        Complex.exp (2 * Real.pi * Complex.I * (x 0 : ℂ) * (ξ : ℂ))‖ ≤
      (2 * b') * (Cu' * ((2 * Real.pi)⁻¹ * |x 0|⁻¹)) := fun z hz ↦ by
    let u : ℝ → ℂ := fun ξ ↦ φ ξ * weylSliceKernel 1 z ξ
    let u' : ℝ → ℂ := fun ξ ↦ SchwartzMap.derivCLM ℂ ℂ φ ξ * weylSliceKernel 1 z ξ +
      φ ξ * ((-(4 * Real.pi ^ 2 * (ξ : ℂ)) / (weylVerticalWaveNumber 1 ξ : ℂ)) *
        (Complex.I * ((|z| : ℝ) : ℂ) - (weylVerticalWaveNumber 1 ξ : ℂ)⁻¹) *
        weylSliceKernel 1 z ξ)
    let v : ℝ → ℂ := fun ξ ↦ (2 * Real.pi * Complex.I * (x 0 : ℂ))⁻¹ *
      Complex.exp (2 * Real.pi * Complex.I * (x 0 : ℂ) * (ξ : ℂ))
    let v' : ℝ → ℂ := fun ξ ↦ Complex.exp (2 * Real.pi * Complex.I * (x 0 : ℂ) * (ξ : ℂ))
    have hc_den : (2 * Real.pi * Complex.I * (x 0 : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero, hx0]
    have hu : ∀ ξ ∈ Icc (-b') b', HasDerivAt u (u' ξ) ξ := fun ξ hξ ↦
      ((schwartz_hasDerivAt φ ξ).mul (hasDerivAt_weylSliceKernel_xi z (hb'_bd ξ hξ))).congr_deriv
        (by dsimp [u']; push_cast; ring)
    have hv : ∀ ξ ∈ Icc (-b') b', HasDerivAt v (v' ξ) ξ := fun ξ _ ↦
      (((by simpa [v', mul_comm] using (((hasDerivAt_id' ξ).ofReal_comp).const_mul
        (2 * Real.pi * Complex.I * (x 0 : ℂ))).cexp :
        HasDerivAt (fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (x 0 : ℂ) * (t : ℂ)))
          ((2 * Real.pi * Complex.I * (x 0 : ℂ)) * v' ξ) ξ)).const_mul _).congr_deriv
        (by dsimp [v']; rw [← mul_assoc, inv_mul_cancel₀ hc_den, one_mul])
    have hγc : Continuous (weylVerticalWaveNumber 1) := continuous_weylVerticalWaveNumber 1
    have hγ_ne : ∀ ξ ∈ Icc (-b') b', (weylVerticalWaveNumber 1 ξ : ℂ) ≠ 0 := fun ξ hξ ↦
      Complex.ofReal_ne_zero.mpr (weylVerticalWaveNumber_pos_of_mem_Icc hb'1 hξ).ne'
    have hKc : ContinuousOn (fun ξ : ℝ ↦ weylSliceKernel 1 z ξ) (Icc (-b') b') := by
      have heq : (fun ξ : ℝ ↦ weylSliceKernel 1 z ξ) = fun ξ ↦
          Complex.I * Complex.exp (Complex.I * ((weylVerticalWaveNumber 1 ξ * |z| : ℝ) : ℂ)) /
            (2 * (weylVerticalWaveNumber 1 ξ : ℂ)) := funext fun ξ ↦ weylSliceKernel_def 1 z ξ
      rw [heq]
      exact ContinuousOn.div (by fun_prop) (by fun_prop) fun ξ hξ ↦ mul_ne_zero two_ne_zero
        (hγ_ne ξ hξ)
    have hcu' : ContinuousOn u' (Icc (-b') b') :=
      ((SchwartzMap.derivCLM ℂ ℂ φ).continuous.continuousOn.mul hKc).add
        (φ.continuous.continuousOn.mul (((ContinuousOn.div (by fun_prop) (by fun_prop)
          hγ_ne).mul (ContinuousOn.sub (by fun_prop) (ContinuousOn.inv₀ (by fun_prop) hγ_ne))).mul
          hKc))
    have hbu' : ∀ ξ ∈ Icc (-b') b', ‖u' ξ‖ ≤ Cu' := fun ξ hξ ↦ by
      have hγp := weylVerticalWaveNumber_pos_of_mem_Icc hb'1 hξ
      have hγ'_bd : ‖-(4 * Real.pi ^ 2 * (ξ : ℂ)) / (weylVerticalWaveNumber 1 ξ : ℂ)‖ ≤ Cγ' := by
        rw [show -(4 * Real.pi ^ 2 * (ξ : ℂ)) / (weylVerticalWaveNumber 1 ξ : ℂ) =
            ((-(4 * Real.pi ^ 2 * ξ) / weylVerticalWaveNumber 1 ξ : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg, abs_mul,
          abs_of_pos (by positivity : 0 < 4 * Real.pi ^ 2), abs_of_pos hγp]
        exact div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left (abs_le.mpr hξ) (by positivity)) hγₘ (hγₘ_min hξ)
      have hfac_bd : ‖Complex.I * ((|z| : ℝ) : ℂ) - (weylVerticalWaveNumber 1 ξ : ℂ)⁻¹‖ ≤
          M₀ + (weylVerticalWaveNumber 1 γₘ)⁻¹ := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_abs]
          exact (abs_le.mpr ⟨hz.1.le, hz.2⟩).trans (by linarith)
        · rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hγp.le]
          exact inv_anti₀ hγₘ (hγₘ_min hξ)
      have h1 : ‖(SchwartzMap.derivCLM ℂ ℂ φ ξ) * weylSliceKernel 1 z ξ‖ ≤
          SchwartzMap.seminorm ℂ 0 0 (SchwartzMap.derivCLM ℂ ℂ φ) * CK := by
        rw [norm_mul]
        exact mul_le_mul (schwartz_seminorm0_le _ ξ) (hK_le ξ hξ z) (norm_nonneg _) (by positivity)
      have h2 : ‖φ ξ * ((-(4 * Real.pi ^ 2 * (ξ : ℂ)) / (weylVerticalWaveNumber 1 ξ : ℂ)) *
            (Complex.I * ((|z| : ℝ) : ℂ) - (weylVerticalWaveNumber 1 ξ : ℂ)⁻¹) *
            weylSliceKernel 1 z ξ)‖ ≤
          SchwartzMap.seminorm ℂ 0 0 φ * (Cγ' * (M₀ + (weylVerticalWaveNumber 1 γₘ)⁻¹) * CK) := by
        rw [norm_mul, norm_mul, norm_mul]
        have hMnn : 0 ≤ M₀ + (weylVerticalWaveNumber 1 γₘ)⁻¹ := by dsimp [M₀]; positivity
        have hCγ'nn : 0 ≤ Cγ' := by dsimp [Cγ']; positivity
        exact mul_le_mul (schwartz_seminorm0_le φ ξ) (mul_le_mul
          (mul_le_mul hγ'_bd hfac_bd (norm_nonneg _) hCγ'nn) (hK_le ξ hξ z)
          (norm_nonneg _) (mul_nonneg hCγ'nn hMnn)) (by positivity) (by positivity)
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
    have hbv : ∀ ξ ∈ Icc (-b') b', ‖v ξ‖ ≤ (2 * Real.pi)⁻¹ * |x 0|⁻¹ := fun ξ _ ↦ by
      dsimp [v]
      rw [norm_mul, norm_inv, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, norm_exp_two_pi_I_mul, mul_one, mul_inv]
    simpa [u, v', show b' - -b' = 2 * b' by ring] using norm_intervalIntegral_mul_deriv_le
      (by linarith : -b' ≤ b')
      (by simp [u, schwartz_eq_zero_of_notMem_Ioo hφ (fun hm ↦ lt_irrefl _ hm.1)])
      (by simp [u, schwartz_eq_zero_of_notMem_Ioo hφ (fun hm ↦ lt_irrefl _ hm.2)])
      hu hv hcu' (by dsimp [v']; fun_prop) hbu' hbv
  have houter := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc (-M₀) M₀)
    (f := fun z ↦ σ (x 1 - z) * ∫ ξ in (-b')..b', (φ ξ * weylSliceKernel 1 z ξ) *
      Complex.exp (2 * Real.pi * Complex.I * (x 0 : ℂ) * (ξ : ℂ)))
    (C := SchwartzMap.seminorm ℂ 0 0 σ * ((2 * b') * (Cu' * ((2 * Real.pi)⁻¹ * |x 0|⁻¹))))
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top) fun z hz ↦ by
      rw [norm_mul]
      exact mul_le_mul (schwartz_seminorm0_le σ (x 1 - z)) (hinner z hz)
        (norm_nonneg _) (by positivity)
  rw [Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by dsimp [M₀]; linarith),
    show M₀ - -M₀ = 2 * M₀ by ring] at houter
  exact houter.trans_eq (by ring)

private lemma abs_sub_eq_abs_sub_sign_mul {R₀ x₁ s : ℝ} (hx1 : R₀ + 1 < |x₁|)
    (hs : s ∈ Icc (-R₀) R₀) :
    let ε : ℝ := if 0 ≤ x₁ then 1 else -1
    |x₁ - s| = |x₁| - ε * s := by
  intro ε
  have hε_sq : ε ^ 2 = 1 := by dsimp [ε]; split_ifs <;> norm_num
  have hε_x1 : ε * x₁ = |x₁| := by
    dsimp [ε]
    split_ifs with h <;> [rw [one_mul, abs_of_nonneg h]; rw [neg_one_mul, abs_of_neg (not_le.mp h)]]
  have hpos : 0 < |x₁| - ε * s := by
    have : ε * s ≤ |s| := by
      dsimp [ε]
      split_ifs <;> [linarith [le_abs_self s]; linarith [neg_le_abs s]]
    linarith [abs_le.mpr hs]
  have hsq : (x₁ - s) ^ 2 = (|x₁| - ε * s) ^ 2 := by
    have hx1_eq : ε * |x₁| = x₁ := by rw [← hε_x1, ← mul_assoc, ← sq, hε_sq, one_mul]
    calc (x₁ - s) ^ 2 = x₁ ^ 2 - 2 * x₁ * s + s ^ 2 := by ring
      _ = |x₁| ^ 2 - 2 * (ε * |x₁|) * s + ε ^ 2 * s ^ 2 := by rw [sq_abs, hε_sq, hx1_eq]; ring
      _ = (|x₁| - ε * s) ^ 2 := by ring
  rw [← Real.sqrt_sq_eq_abs (x₁ - s), hsq, Real.sqrt_sq hpos.le]

private lemma weyl_halfplane_s_ibp {ρ : 𝓢(ℝ, ℂ)} {R₀ x₁ ξ : ℝ} (hR₀ : 0 < R₀)
    (hρ : tsupport (ρ : ℝ → ℂ) ⊆ Ioo (-R₀) R₀) (hx1 : R₀ + 1 < |x₁|) :
    let ε : ℝ := if 0 ≤ x₁ then 1 else -1
    (∫ s : ℝ, SchwartzMap.derivCLM ℂ ℂ ρ s * weylSliceKernel 1 (x₁ - s) ξ) =
      Complex.I * ((ε * weylVerticalWaveNumber 1 ξ : ℝ) : ℂ) *
        ∫ s : ℝ, ρ s * weylSliceKernel 1 (x₁ - s) ξ := by
  intro ε
  let ρ' := SchwartzMap.derivCLM ℂ ℂ ρ
  have hρ' := (SchwartzMap.tsupport_derivCLM_subset (𝕜 := ℂ) (F := ℂ) ρ).trans hρ
  let γ : ℝ := weylVerticalWaveNumber 1 ξ
  have hs_set : ∀ (σ : 𝓢(ℝ, ℂ)), tsupport (σ : ℝ → ℂ) ⊆ Ioo (-R₀) R₀ →
      (∫ s : ℝ, σ s * weylSliceKernel 1 (x₁ - s) ξ) =
        ∫ s in (-R₀)..R₀, σ s * weylSliceKernel 1 (x₁ - s) ξ := fun σ hσ ↦ by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ by
      simp [schwartz_eq_zero_of_notMem_Ioc hσ hs]).symm
  let K_eff : ℝ → ℂ := fun s ↦ Complex.I *
    Complex.exp (Complex.I * ((γ * (|x₁| - ε * s) : ℝ) : ℂ)) / (2 * (γ : ℂ))
  have hK_eq : ∀ s ∈ uIcc (-R₀) R₀, weylSliceKernel 1 (x₁ - s) ξ = K_eff s := fun s hs ↦ by
    dsimp [K_eff, γ]
    rw [weylSliceKernel_def,
      abs_sub_eq_abs_sub_sign_mul hx1 ((uIcc_of_le (by linarith : -R₀ ≤ R₀)).symm ▸ hs)]
  have hdK : ∀ s : ℝ, HasDerivAt K_eff (-Complex.I * ((ε * γ : ℝ) : ℂ) * K_eff s) s := fun s ↦ by
    have harg : HasDerivAt (fun t : ℝ ↦ Complex.I * ((γ * (|x₁| - ε * t) : ℝ) : ℂ))
        (-Complex.I * ((ε * γ : ℝ) : ℂ)) s := by
      refine ((((hasDerivAt_id' s).const_mul ε).const_sub |x₁|).const_mul
        γ).ofReal_comp.const_mul Complex.I |>.congr_deriv ?_
      simp only [mul_one]
      push_cast
      ring
    refine ((harg.cexp.const_mul Complex.I).div_const (2 * (γ : ℂ))).congr_deriv ?_
    dsimp [K_eff]
    ring
  have hK_cont : Continuous K_eff := by dsimp [K_eff]; fun_prop
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := -R₀) (b := R₀) ρ.continuous.continuousOn hK_cont.continuousOn
    (fun s _ ↦ schwartz_hasDerivAt ρ s) (fun s _ ↦ hdK s)
    (ρ'.continuous.intervalIntegrable _ _) ((continuous_const.mul hK_cont).intervalIntegrable _ _)
  rw [schwartz_eq_zero_of_notMem_Ioo hρ (fun hm ↦ lt_irrefl _ hm.1),
    schwartz_eq_zero_of_notMem_Ioo hρ (fun hm ↦ lt_irrefl _ hm.2),
    zero_mul, zero_mul, sub_self] at hibp
  rw [hs_set ρ' hρ', hs_set ρ hρ,
    show (∫ s in (-R₀)..R₀, ρ' s * weylSliceKernel 1 (x₁ - s) ξ) =
      ∫ s in (-R₀)..R₀, ρ' s * K_eff s from
      intervalIntegral.integral_congr fun s hs ↦ by rw [hK_eq s hs],
    show (∫ s in (-R₀)..R₀, ρ s * weylSliceKernel 1 (x₁ - s) ξ) =
      ∫ s in (-R₀)..R₀, ρ s * K_eff s from
      intervalIntegral.integral_congr fun s hs ↦ by rw [hK_eq s hs]]
  have hcm : (∫ s in (-R₀)..R₀, ρ s * (-Complex.I * ((ε * γ : ℝ) : ℂ) * K_eff s)) =
      (-Complex.I * ((ε * γ : ℝ) : ℂ)) * ∫ s in (-R₀)..R₀, ρ s * K_eff s := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ ↦ by ring
  rw [hcm] at hibp
  have hneg_eq : (∫ s in (-R₀)..R₀, ρ' s * K_eff s) =
      -((-Complex.I * ((ε * γ : ℝ) : ℂ)) * ∫ s in (-R₀)..R₀, ρ s * K_eff s) := by
    linear_combination hibp
  rw [hneg_eq]
  ring

private lemma weyl_halfplane_grad_sommerfeld_ibp {ψ ρ : 𝓢(ℝ, ℂ)} {b' R₀ r ε u₀ u₁ : ℝ}
    (hb'0 : 0 < b') (hb'1 : b' < (2 * Real.pi)⁻¹) (hR₀ : 0 < R₀) (hr : 0 < r)
    (hψ : tsupport (ψ : ℝ → ℂ) ⊆ Ioo (-b') b')
    (hu_sq : u₀ ^ 2 + |u₁| ^ 2 = 1) (hε_sq : ε ^ 2 = 1) (Cγ' Cu' : ℝ)
    (hγₘ_spec : ∃ γₘ ∈ Icc (-b') b', (0 < weylVerticalWaveNumber 1 γₘ) ∧
      (∀ ξ ∈ Icc (-b') b', weylVerticalWaveNumber 1 γₘ ≤ weylVerticalWaveNumber 1 ξ) ∧
      Cγ' = 4 * Real.pi ^ 2 * b' / weylVerticalWaveNumber 1 γₘ)
    (hCu'_eq : Cu' = (SchwartzMap.seminorm ℂ 0 0 (SchwartzMap.derivCLM ℂ ℂ ψ) +
        SchwartzMap.seminorm ℂ 0 0 ψ * (Cγ' * R₀)) / (4 * Real.pi * (1 - 2 * Real.pi * b')) +
      SchwartzMap.seminorm ℂ 0 0 ψ * ((Cγ' + 2 * Real.pi) / (4 * Real.pi * (1 - 2 * Real.pi * b')) +
        2 * (2 * Real.pi + Cγ') / (4 * Real.pi * (1 - 2 * Real.pi * b') ^ 2))) :
    let Φ : ℝ → ℝ := fun ξ ↦ 2 * Real.pi * ξ * u₀ + weylVerticalWaveNumber 1 ξ * |u₁|
    let G : ℝ × ℝ → ℂ := fun p ↦ ψ p.1 * ρ p.2 *
      Complex.exp (-Complex.I * ((ε * weylVerticalWaveNumber 1 p.1 * p.2 : ℝ) : ℂ)) *
      ((Complex.I / (2 * (weylVerticalWaveNumber 1 p.1 : ℂ))) *
        Complex.I * (((Φ p.1 - 1 : ℝ) : ℂ)) * Complex.exp (Complex.I * ((r * Φ p.1 : ℝ) : ℂ)))
    Integrable G ((volume.restrict (Ioc (-b') b')).prod (volume.restrict (Ioc (-R₀) R₀))) ∧
      ‖∫ p in Ioc (-b') b' ×ˢ Ioc (-R₀) R₀, G p ∂(volume.prod volume)‖ ≤
        (2 * R₀) * (SchwartzMap.seminorm ℂ 0 0 ρ * ((2 * b') * (Cu' * r⁻¹))) := by
  intro Φ G
  obtain ⟨γₘ, _, hγₘ, hγₘ_min, hCγ'_eq⟩ := hγₘ_spec
  let δd : ℝ := 1 - 2 * Real.pi * b'
  have hδd : 0 < δd := sub_pos.mpr
    ((mul_lt_mul_of_pos_left hb'1 (by positivity : 0 < 2 * Real.pi)).trans_eq
      (mul_inv_cancel₀ (by positivity)))
  have hb'_bd : ∀ ξ ∈ Icc (-b') b', |2 * Real.pi * ξ| < 1 :=
    fun ξ hξ ↦ abs_two_pi_mul_lt_one_of_mem_Icc hb'1 hξ
  have hγc := continuous_weylVerticalWaveNumber 1
  have hG_int : Integrable G
      ((volume.restrict (Ioc (-b') b')).prod (volume.restrict (Ioc (-R₀) R₀))) := by
    rw [Measure.prod_restrict]
    have hcΦ : Continuous fun p : ℝ × ℝ ↦ Φ p.1 :=
      ((continuous_const.mul continuous_fst).mul continuous_const).add
        ((hγc.comp continuous_fst).mul continuous_const)
    have hGc : ContinuousOn G (Icc (-b') b' ×ˢ Icc (-R₀) R₀) :=
      (((ψ.continuous.comp continuous_fst).mul (ρ.continuous.comp continuous_snd)).mul
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (((continuous_const.mul (hγc.comp continuous_fst)).mul
            continuous_snd)))))).continuousOn.mul
        ((ContinuousOn.mul
          (ContinuousOn.mul
            (ContinuousOn.div continuousOn_const
              (continuousOn_const.mul (Complex.continuous_ofReal.comp
                (hγc.comp continuous_fst)).continuousOn)
              fun (p : ℝ × ℝ) (hp : p ∈ Icc (-b') b' ×ˢ Icc (-R₀) R₀) ↦ mul_ne_zero two_ne_zero
                (Complex.ofReal_ne_zero.mpr (weylVerticalWaveNumber_pos_of_mem_Icc hb'1 hp.1).ne'))
            continuousOn_const)
          (Complex.continuous_ofReal.comp (hcΦ.sub continuous_const)).continuousOn).mul
          (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_const.mul hcΦ)))).continuousOn)
    exact (hGc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  refine ⟨hG_int, ?_⟩
  have hG_swap : (∫ p in Ioc (-b') b' ×ˢ Ioc (-R₀) R₀, G p ∂(volume.prod volume)) =
      ∫ s in Ioc (-R₀) R₀, ∫ ξ in Ioc (-b') b', G (ξ, s) := by
    rw [← Measure.prod_restrict]
    exact integral_prod_symm _ hG_int
  rw [hG_swap]
  let q : ℝ → ℝ := fun ξ ↦ weylVerticalWaveNumber 1 ξ * u₀ - 2 * Real.pi * ξ * |u₁|
  let w : ℝ → ℝ := fun ξ ↦ q ξ / (4 * Real.pi * (1 + Φ ξ))
  have hu0_1 : |u₀| ≤ 1 := by
    have : u₀ ^ 2 ≤ 1 := by linarith [sq_nonneg |u₁|]
    nlinarith [abs_nonneg u₀, sq_abs u₀]
  have hu1_1 : |u₁| ≤ 1 := by
    have : |u₁| ^ 2 ≤ 1 := by linarith [sq_nonneg u₀]
    nlinarith [abs_nonneg |u₁|, sq_abs |u₁|, abs_nonneg u₁]
  have hΦ_ge : ∀ ξ ∈ Icc (-b') b', δd ≤ 1 + Φ ξ := fun ξ hξ ↦ by
    have h1 : |2 * Real.pi * ξ * u₀| ≤ 2 * Real.pi * b' := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (abs_le.mpr hξ) (by positivity))
        hu0_1 (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
    dsimp [Φ, δd]
    linarith [neg_le_abs (2 * Real.pi * ξ * u₀),
      mul_nonneg (weylVerticalWaveNumber_nonneg 1 ξ) (abs_nonneg u₁)]
  have hΦ_ne : ∀ ξ ∈ Icc (-b') b', 1 + Φ ξ ≠ 0 := fun ξ hξ ↦ (hδd.trans_le (hΦ_ge ξ hξ)).ne'
  have hΦ_sq : ∀ ξ ∈ Icc (-b') b', Φ ξ ^ 2 + q ξ ^ 2 = 1 := fun ξ hξ ↦ by
    have hγsq := sq_weylVerticalWaveNumber (hb'_bd ξ hξ).le
    rw [one_pow] at hγsq
    dsimp [Φ, q]
    have hsum : Φ ξ ^ 2 + q ξ ^ 2 =
        (weylVerticalWaveNumber 1 ξ ^ 2 + (2 * Real.pi * ξ) ^ 2) * (u₀ ^ 2 + |u₁| ^ 2) := by ring
    rw [hsum, hγsq, hu_sq]
    ring
  let γ' : ℝ → ℝ := fun ξ ↦ -(4 * Real.pi ^ 2 * ξ) / weylVerticalWaveNumber 1 ξ
  let Φ' : ℝ → ℝ := fun ξ ↦ 2 * Real.pi * u₀ + γ' ξ * |u₁|
  let q' : ℝ → ℝ := fun ξ ↦ γ' ξ * u₀ - 2 * Real.pi * |u₁|
  let w' : ℝ → ℝ := fun ξ ↦ (q' ξ * (1 + Φ ξ) - q ξ * Φ' ξ) / (4 * Real.pi * (1 + Φ ξ) ^ 2)
  have hΦq_d : ∀ ξ ∈ Icc (-b') b', HasDerivAt Φ (Φ' ξ) ξ ∧ HasDerivAt q (q' ξ) ξ := fun ξ hξ ↦
    let h2px : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * t) (2 * Real.pi) ξ := by
      simpa using (hasDerivAt_id' ξ).const_mul (2 * Real.pi)
    ⟨(h2px.mul_const u₀).add ((hasDerivAt_weylVerticalWaveNumber (hb'_bd ξ hξ)).mul_const |u₁|),
      ((hasDerivAt_weylVerticalWaveNumber (hb'_bd ξ hξ)).mul_const u₀).sub (h2px.mul_const |u₁|)⟩
  have hinner : ∀ s ∈ Ioc (-R₀) R₀, ‖∫ ξ in Ioc (-b') b', G (ξ, s)‖ ≤
      SchwartzMap.seminorm ℂ 0 0 ρ * ((2 * b') * (Cu' * r⁻¹)) := fun s hs ↦ by
    rw [← intervalIntegral.integral_of_le (by linarith)]
    let u : ℝ → ℂ := fun ξ ↦ ψ ξ *
      Complex.exp (-Complex.I * ((ε * weylVerticalWaveNumber 1 ξ * s : ℝ) : ℂ)) *
        (-Complex.I * (w ξ : ℂ))
    let u' : ℝ → ℂ := fun ξ ↦
      (SchwartzMap.derivCLM ℂ ℂ ψ ξ *
          Complex.exp (-Complex.I * ((ε * weylVerticalWaveNumber 1 ξ * s : ℝ) : ℂ)) +
        ψ ξ * ((-Complex.I * ((ε * γ' ξ * s : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * ((ε * weylVerticalWaveNumber 1 ξ * s : ℝ) : ℂ)))) *
        (-Complex.I * (w ξ : ℂ)) +
      (ψ ξ * Complex.exp (-Complex.I * ((ε * weylVerticalWaveNumber 1 ξ * s : ℝ) : ℂ))) *
        (-Complex.I * (w' ξ : ℂ))
    let v : ℝ → ℂ := fun ξ ↦ (r : ℂ)⁻¹ * Complex.exp (Complex.I * ((r * Φ ξ : ℝ) : ℂ))
    let v' : ℝ → ℂ := fun ξ ↦
      Complex.I * (Φ' ξ : ℂ) * Complex.exp (Complex.I * ((r * Φ ξ : ℝ) : ℂ))
    have heq_G : ∀ ξ ∈ uIcc (-b') b', G (ξ, s) = ρ s * (u ξ * v' ξ) := fun ξ hξu ↦ by
      have hξ := (uIcc_of_le (by linarith : -b' ≤ b')).symm ▸ hξu
      have hγ := weylVerticalWaveNumber_pos_of_mem_Icc hb'1 hξ
      have hc_id_r : (Φ ξ - 1) / (2 * weylVerticalWaveNumber 1 ξ) = -w ξ * Φ' ξ := by
        have h1 : (Φ ξ - 1) * (1 + Φ ξ) = -(q ξ ^ 2) := by linarith [hΦ_sq ξ hξ]
        have hγΦ' : weylVerticalWaveNumber 1 ξ * Φ' ξ = 2 * Real.pi * q ξ := by
          dsimp [Φ', γ', q]
          field_simp [hγ.ne']
          ring
        dsimp [w]
        rw [show -(q ξ / (4 * Real.pi * (1 + Φ ξ))) * Φ' ξ =
            -(q ξ * Φ' ξ) / (4 * Real.pi * (1 + Φ ξ)) by ring,
          div_eq_div_iff (mul_ne_zero two_ne_zero hγ.ne')
            (mul_ne_zero (by positivity) (hΦ_ne ξ hξ))]
        calc (Φ ξ - 1) * (4 * Real.pi * (1 + Φ ξ))
            = 4 * Real.pi * ((Φ ξ - 1) * (1 + Φ ξ)) := by ring
          _ = -(q ξ * (2 * Real.pi * q ξ) * 2) := by rw [h1]; ring
          _ = -(q ξ * Φ' ξ) * (2 * weylVerticalWaveNumber 1 ξ) := by rw [← hγΦ']; ring
      have hc_id : (((Φ ξ : ℂ) - 1) / (2 * (weylVerticalWaveNumber 1 ξ : ℂ))) =
          -(w ξ : ℂ) * (Φ' ξ : ℂ) := by exact_mod_cast hc_id_r
      dsimp [G, u, v']
      rw [show Complex.I / (2 * (weylVerticalWaveNumber 1 ξ : ℂ)) * Complex.I *
            ((Φ ξ - 1 : ℝ) : ℂ) =
          (Complex.I * Complex.I) * (((Φ ξ : ℂ) - 1) / (2 * (weylVerticalWaveNumber 1 ξ : ℂ))) by
          push_cast; ring, Complex.I_mul_I, hc_id,
        show Complex.I * ((r * Φ ξ : ℝ) : ℂ) = Complex.I * ((r : ℂ) * (Φ ξ : ℂ)) by
          push_cast; ring]
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    have hu_d : ∀ ξ ∈ Icc (-b') b', HasDerivAt u (u' ξ) ξ := fun ξ hξ ↦ by
      have hdγ := hasDerivAt_weylVerticalWaveNumber (hb'_bd ξ hξ)
      have hwd : HasDerivAt (fun t : ℝ ↦ -Complex.I * (w t : ℂ)) (-Complex.I * (w' ξ : ℂ)) ξ :=
        (((hΦq_d ξ hξ).2.div ((hΦq_d ξ hξ).1.const_add 1 |>.const_mul (4 * Real.pi))
          (mul_ne_zero (by positivity) (hΦ_ne ξ hξ))).congr_deriv (by
          dsimp [w']; field_simp [Real.pi_ne_zero, hΦ_ne ξ hξ])).ofReal_comp.const_mul _
      have he_d : HasDerivAt (fun t : ℝ ↦
            Complex.exp (-Complex.I * ((ε * weylVerticalWaveNumber 1 t * s : ℝ) : ℂ)))
          ((-Complex.I * ((ε * γ' ξ * s : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * ((ε * weylVerticalWaveNumber 1 ξ * s : ℝ) : ℂ))) ξ :=
        ((by simpa [γ'] using (((hdγ.const_mul ε).mul_const s).ofReal_comp.const_mul
          (-Complex.I)) : HasDerivAt (fun t : ℝ ↦
            -Complex.I * ((ε * weylVerticalWaveNumber 1 t * s : ℝ) : ℂ))
          (-Complex.I * ((ε * γ' ξ * s : ℝ) : ℂ)) ξ).cexp).congr_deriv (mul_comm _ _)
      exact (((schwartz_hasDerivAt ψ ξ).mul he_d).mul hwd).congr_deriv (by dsimp [u', γ'])
    have hv_d : ∀ ξ ∈ Icc (-b') b', HasDerivAt v (v' ξ) ξ := fun ξ hξ ↦ by
      refine ((((hΦq_d ξ hξ).1.const_mul r).ofReal_comp.const_mul
        Complex.I).cexp.const_mul (r : ℂ)⁻¹).congr_deriv ?_
      dsimp [v']
      rw [Complex.ofReal_mul, Complex.ofReal_mul]
      field_simp [Complex.ofReal_ne_zero.mpr hr.ne']
    have hγ_ne : ∀ ξ ∈ Icc (-b') b', weylVerticalWaveNumber 1 ξ ≠ 0 :=
      fun ξ hξ ↦ (weylVerticalWaveNumber_pos_of_mem_Icc hb'1 hξ).ne'
    have hcγ' : ContinuousOn γ' (Icc (-b') b') := ContinuousOn.div (by fun_prop) (by fun_prop) hγ_ne
    have hcu' : ContinuousOn u' (Icc (-b') b') := by
      have hcw : ContinuousOn w (Icc (-b') b') := ContinuousOn.div (by fun_prop) (by fun_prop)
        fun ξ hξ ↦ mul_ne_zero (by positivity) (hΦ_ne ξ hξ)
      have hcw' : ContinuousOn w' (Icc (-b') b') :=
        ((((hcγ'.mul continuousOn_const).sub continuousOn_const).mul (by fun_prop)).sub
          ((by fun_prop : ContinuousOn q _).mul
            (continuousOn_const.add (hcγ'.mul continuousOn_const)))).div (by fun_prop)
          fun ξ hξ ↦ mul_ne_zero (by positivity) (pow_ne_zero 2 (hΦ_ne ξ hξ))
      have hce : ContinuousOn (fun ξ : ℝ ↦
          Complex.exp (-Complex.I * ((ε * weylVerticalWaveNumber 1 ξ * s : ℝ) : ℂ)))
          (Icc (-b') b') := by fun_prop
      exact (((((SchwartzMap.derivCLM ℂ ℂ ψ).continuous.continuousOn.mul hce).add
        (ψ.continuous.continuousOn.mul ((continuousOn_const.mul
          (Complex.continuous_ofReal.comp_continuousOn
            ((continuousOn_const.mul hcγ').mul continuousOn_const))).mul hce))).mul
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hcw))).add
        ((ψ.continuous.continuousOn.mul hce).mul
          (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hcw'))))
    have hcv' : ContinuousOn v' (Icc (-b') b') :=
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_const.add (hcγ'.mul continuousOn_const)))).mul (by fun_prop)
    have hbu' : ∀ ξ ∈ Icc (-b') b', ‖u' ξ‖ ≤ Cu' := fun ξ hξ ↦ by
      have hγp := weylVerticalWaveNumber_pos_of_mem_Icc hb'1 hξ
      have hCγ'nn : 0 ≤ Cγ' := by rw [hCγ'_eq]; positivity
      have hq1 : |q ξ| ≤ 1 := by
        have : q ξ ^ 2 ≤ 1 := by linarith [hΦ_sq ξ hξ, sq_nonneg (Φ ξ)]
        nlinarith [abs_nonneg (q ξ), sq_abs (q ξ)]
      have hγ'_bd : |γ' ξ| ≤ Cγ' := by
        dsimp [γ']
        rw [hCγ'_eq, abs_div, abs_neg, abs_mul,
          abs_of_pos (by positivity : 0 < 4 * Real.pi ^ 2), abs_of_pos hγp]
        exact div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left (abs_le.mpr hξ) (by positivity)) hγₘ (hγₘ_min ξ hξ)
      have hw_bd : |w ξ| ≤ 1 / (4 * Real.pi * δd) := by
        dsimp [w]
        rw [abs_div, abs_of_pos (mul_pos (by positivity) (hδd.trans_le (hΦ_ge ξ hξ))), one_div]
        exact (div_le_div₀ zero_le_one hq1 (by positivity : 0 < 4 * Real.pi * δd)
          (mul_le_mul_of_nonneg_left (hΦ_ge ξ hξ) (by positivity))).trans_eq (by ring)
      have hq'_bd : |q' ξ| ≤ Cγ' + 2 * Real.pi := by
        have h1 : |γ' ξ * u₀| ≤ Cγ' := by
          rw [abs_mul]
          exact (mul_le_mul hγ'_bd hu0_1 (abs_nonneg _) hCγ'nn).trans_eq (mul_one _)
        have h2 : |2 * Real.pi * (|u₁|)| ≤ 2 * Real.pi := by
          rw [abs_mul, abs_of_pos (by positivity), abs_abs]
          exact (mul_le_mul_of_nonneg_left hu1_1 (by positivity)).trans_eq (mul_one _)
        dsimp [q']
        exact (abs_sub _ _).trans (add_le_add h1 h2)
      have hΦ'_bd : |Φ' ξ| ≤ 2 * Real.pi + Cγ' := by
        have h1 : |2 * Real.pi * u₀| ≤ 2 * Real.pi := by
          rw [abs_mul, abs_of_pos (by positivity)]
          exact (mul_le_mul_of_nonneg_left hu0_1 (by positivity)).trans_eq (mul_one _)
        have h2 : |γ' ξ * (|u₁|)| ≤ Cγ' := by
          rw [abs_mul, abs_abs]
          exact (mul_le_mul hγ'_bd hu1_1 (abs_nonneg _) hCγ'nn).trans_eq (mul_one _)
        dsimp [Φ']
        exact (abs_add_le _ _).trans (add_le_add h1 h2)
      have hw'_bd : |w' ξ| ≤ (Cγ' + 2 * Real.pi) / (4 * Real.pi * δd) +
          2 * (2 * Real.pi + Cγ') / (4 * Real.pi * δd ^ 2) := by
        have h1Φp : 0 < 1 + Φ ξ := hδd.trans_le (hΦ_ge ξ hξ)
        have hd_div : (q' ξ * (1 + Φ ξ) - q ξ * Φ' ξ) / (4 * Real.pi * (1 + Φ ξ) ^ 2) =
            q' ξ / (4 * Real.pi * (1 + Φ ξ)) -
              q ξ * Φ' ξ / (4 * Real.pi * (1 + Φ ξ) ^ 2) := by
          field_simp [Real.pi_ne_zero, h1Φp.ne']
        dsimp [w']
        rw [hd_div]
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · rw [abs_div, abs_of_pos (mul_pos (by positivity) h1Φp)]
          exact div_le_div₀ (by positivity) hq'_bd (by positivity)
            (mul_le_mul_of_nonneg_left (hΦ_ge ξ hξ) (by positivity))
        · rw [abs_div, abs_of_pos (mul_pos (by positivity) (sq_pos_of_pos h1Φp)), abs_mul]
          have hnum : |q ξ| * |Φ' ξ| ≤ 2 * (2 * Real.pi + Cγ') :=
            (mul_le_mul hq1 hΦ'_bd (abs_nonneg _) zero_le_one).trans
              (by linarith [abs_nonneg (Φ' ξ)])
          exact div_le_div₀ (by positivity) hnum (by positivity)
            (mul_le_mul_of_nonneg_left (sq_le_sq.mpr
              (by rw [abs_of_pos hδd, abs_of_pos h1Φp]; exact hΦ_ge ξ hξ)) (by positivity))
      have he1 : ‖Complex.exp (-Complex.I * ((ε * weylVerticalWaveNumber 1 ξ * s : ℝ) : ℂ))‖ =
          1 := by
        rw [show -Complex.I * ((ε * weylVerticalWaveNumber 1 ξ * s : ℝ) : ℂ) =
          Complex.I * ((-(ε * weylVerticalWaveNumber 1 ξ * s) : ℝ) : ℂ) by push_cast; ring,
          norm_exp_I_ofReal]
      have hεs : ‖-Complex.I * ((ε * γ' ξ * s : ℝ) : ℂ)‖ ≤ Cγ' * R₀ := by
        rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_mul, abs_mul, show |ε| = 1 by rw [← Real.sqrt_sq_eq_abs, hε_sq, Real.sqrt_one],
          one_mul]
        exact mul_le_mul hγ'_bd (abs_le.mpr ⟨(Ioc_subset_Icc_self hs).1, hs.2⟩)
          (abs_nonneg _) hCγ'nn
      have ha : ‖SchwartzMap.derivCLM ℂ ℂ ψ ξ *
            Complex.exp (-Complex.I * ((ε * weylVerticalWaveNumber 1 ξ * s : ℝ) : ℂ)) +
          ψ ξ * (-Complex.I * ((ε * γ' ξ * s : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((ε * weylVerticalWaveNumber 1 ξ * s : ℝ) : ℂ)))‖ ≤
          SchwartzMap.seminorm ℂ 0 0 (SchwartzMap.derivCLM ℂ ℂ ψ) +
            SchwartzMap.seminorm ℂ 0 0 ψ * (Cγ' * R₀) := (norm_add_le _ _).trans (add_le_add
        (by rw [norm_mul, he1, mul_one]; exact schwartz_seminorm0_le _ ξ)
        (by rw [norm_mul, norm_mul, he1, mul_one]
            exact mul_le_mul (schwartz_seminorm0_le ψ ξ) hεs (norm_nonneg _) (by positivity)))
      have hb : ‖(SchwartzMap.derivCLM ℂ ℂ ψ ξ *
              Complex.exp (-Complex.I * ((ε * weylVerticalWaveNumber 1 ξ * s : ℝ) : ℂ)) +
            ψ ξ * ((-Complex.I * ((ε * γ' ξ * s : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * ((ε * weylVerticalWaveNumber 1 ξ * s : ℝ) : ℂ)))) *
            (-Complex.I * (w ξ : ℂ))‖ ≤
          (SchwartzMap.seminorm ℂ 0 0 (SchwartzMap.derivCLM ℂ ℂ ψ) +
              SchwartzMap.seminorm ℂ 0 0 ψ * (Cγ' * R₀)) /
            (4 * Real.pi * (1 - 2 * Real.pi * b')) := by
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, div_eq_mul_inv, ← one_div]
        exact mul_le_mul ha hw_bd (abs_nonneg _) (by positivity)
      have hc : ‖(ψ ξ * Complex.exp (-Complex.I * ((ε * weylVerticalWaveNumber 1 ξ * s : ℝ) : ℂ))) *
            (-Complex.I * (w' ξ : ℂ))‖ ≤
          SchwartzMap.seminorm ℂ 0 0 ψ * ((Cγ' + 2 * Real.pi) / (4 * Real.pi * δd) +
            2 * (2 * Real.pi + Cγ') / (4 * Real.pi * δd ^ 2)) := by
        rw [norm_mul, norm_mul, he1, mul_one, norm_mul, norm_neg, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (schwartz_seminorm0_le ψ ξ) hw'_bd (abs_nonneg _) (by positivity)
      rw [hCu'_eq]
      exact (norm_add_le _ _).trans (add_le_add hb hc)
    have hbv : ∀ ξ ∈ Icc (-b') b', ‖v ξ‖ ≤ r⁻¹ := fun ξ _ ↦ by
      dsimp [v]
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le,
        norm_exp_I_ofReal, mul_one]
    have hres := norm_intervalIntegral_mul_deriv_le (by linarith : -b' ≤ b')
      (by simp [u, schwartz_eq_zero_of_notMem_Ioo hψ (fun hm ↦ lt_irrefl _ hm.1)])
      (by simp [u, schwartz_eq_zero_of_notMem_Ioo hψ (fun hm ↦ lt_irrefl _ hm.2)])
      hu_d hv_d hcu' hcv' hbu' hbv
    have hI_congr : (∫ ξ in (-b')..b', G (ξ, s)) = ρ s * ∫ ξ in (-b')..b', u ξ * v' ξ := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr heq_G
    rw [show b' - -b' = 2 * b' by ring] at hres
    rw [hI_congr, norm_mul]
    exact mul_le_mul (schwartz_seminorm0_le ρ s) hres (norm_nonneg _) (by positivity)
  have houter := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc (-R₀) R₀)
    (f := fun s ↦ ∫ ξ in Ioc (-b') b', G (ξ, s))
    (C := SchwartzMap.seminorm ℂ 0 0 ρ * ((2 * b') * (Cu' * r⁻¹)))
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top) fun s hs ↦ hinner s hs
  rw [Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith),
    show R₀ - -R₀ = 2 * R₀ by ring] at houter
  exact houter.trans_eq (by ring)

/-- Outgoing Sommerfeld radiation condition for the 2D Weyl wave-packet potential
`weylSlicePot ψ ρ`: `Real.sqrt ‖x‖ *`
`‖Elasticity.radialDerivScalar (weylSlicePot ψ ρ) x - Complex.I * weylSlicePot ψ ρ x‖ → 0`
as `x` leaves compact subsets of `ℝ²`. -/
theorem tendsto_sommerfeld_weylSlicePot {ψ ρ : 𝓢(ℝ, ℂ)} {b' R₀ : ℝ}
    (hb'0 : 0 < b') (hb'1 : b' < (2 * Real.pi)⁻¹) (hR₀ : 0 < R₀)
    (hψ : tsupport (ψ : ℝ → ℂ) ⊆ Ioo (-b') b') (hρ : tsupport (ρ : ℝ → ℂ) ⊆ Ioo (-R₀) R₀) :
    Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦
        Real.sqrt ‖x‖ * ‖Elasticity.radialDerivScalar (weylSlicePot ψ ρ) x -
          Complex.I * weylSlicePot ψ ρ x‖) (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) := by
  let ψ₁ := mulTwoPiIXi ψ
  let ρ' := SchwartzMap.derivCLM ℂ ℂ ρ
  have hψ₁ : tsupport (ψ₁ : ℝ → ℂ) ⊆ Ioo (-b') b' := (tsupport_mulTwoPiIXi_subset ψ).trans hψ
  have hρ' : tsupport (ρ' : ℝ → ℂ) ⊆ Ioo (-R₀) R₀ :=
    (SchwartzMap.tsupport_derivCLM_subset (𝕜 := ℂ) (F := ℂ) ρ).trans hρ
  obtain ⟨C₁, hC₁, hstrip₁⟩ := norm_weylSlicePot_le_of_strip hb'0 hb'1 hR₀ hψ₁ hρ
  obtain ⟨C₂, hC₂, hstrip₂⟩ := norm_weylSlicePot_le_of_strip hb'0 hb'1 hR₀ hψ hρ'
  obtain ⟨C₃, hC₃, hstrip₃⟩ := norm_weylSlicePot_le_of_strip hb'0 hb'1 hR₀ hψ hρ
  obtain ⟨γₘ, hγₘ_mem, hγₘ_min⟩ := isCompact_Icc.exists_isMinOn
    (⟨0, ⟨by linarith, hb'0.le⟩⟩ : (Icc (-b') b').Nonempty)
    (continuous_weylVerticalWaveNumber 1).continuousOn
  have hγₘ := weylVerticalWaveNumber_pos_of_mem_Icc hb'1 hγₘ_mem
  let Cγ' : ℝ := 4 * Real.pi ^ 2 * b' / weylVerticalWaveNumber 1 γₘ
  let Cu' : ℝ := (SchwartzMap.seminorm ℂ 0 0 (SchwartzMap.derivCLM ℂ ℂ ψ) +
      SchwartzMap.seminorm ℂ 0 0 ψ * (Cγ' * R₀)) / (4 * Real.pi * (1 - 2 * Real.pi * b')) +
    SchwartzMap.seminorm ℂ 0 0 ψ * ((Cγ' + 2 * Real.pi) / (4 * Real.pi * (1 - 2 * Real.pi * b')) +
      2 * (2 * Real.pi + Cγ') / (4 * Real.pi * (1 - 2 * Real.pi * b') ^ 2))
  let Chalf : ℝ := (2 * R₀) * (SchwartzMap.seminorm ℂ 0 0 ρ * ((2 * b') * Cu'))
  let Ctot : ℝ := max (2 * (C₁ + C₂ + C₃)) Chalf
  have hmain_bd : ∀ {x : EuclideanSpace ℝ (Fin 2)}, 4 * (R₀ + 1) ≤ ‖x‖ →
      ‖Elasticity.radialDerivScalar (weylSlicePot ψ ρ) x - Complex.I * weylSlicePot ψ ρ x‖ ≤
        Ctot * ‖x‖⁻¹ := fun {x} hx4 ↦ by
    have hxn : 0 < ‖x‖ := by linarith
    have hx0 : x ≠ 0 := norm_ne_zero_iff.mp hxn.ne'
    have hrad_eq : Elasticity.radialDerivScalar (weylSlicePot ψ ρ) x -
        Complex.I * weylSlicePot ψ ρ x =
        ((‖x‖⁻¹ * x 0 : ℝ) : ℂ) * weylSlicePot ψ₁ ρ x +
          ((‖x‖⁻¹ * x 1 : ℝ) : ℂ) * weylSlicePot ψ ρ' x - Complex.I * weylSlicePot ψ ρ x := by
      rw [radialDerivScalar_eq_planarPartial_sum hx0,
        (planarPartial_weylSlicePot hb'1 hψ hρ x).1,
        (planarPartial_weylSlicePot hb'1 hψ hρ x).2]
    by_cases hstrip : |x 1| ≤ R₀ + 1
    · have hcoord : ∀ j : Fin 2, ‖((‖x‖⁻¹ * x j : ℝ) : ℂ)‖ ≤ 1 := fun j ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_inv, abs_norm,
          inv_mul_le_iff₀ hxn, mul_one]
        exact PiLp.norm_apply_le x j
      have hx_sq : x 0 ^ 2 + x 1 ^ 2 = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      have hx0_ge : ‖x‖ / 2 ≤ |x 0| := by
        have h1sq : (x 1) ^ 2 ≤ (‖x‖ / 4) ^ 2 := by
          rw [← sq_abs (x 1)]
          exact sq_le_sq' (by linarith [abs_nonneg (x 1)]) (by linarith)
        have : (‖x‖ / 2) ^ 2 ≤ x 0 ^ 2 := by nlinarith
        nlinarith [sq_abs (x 0), abs_nonneg (x 0)]
      have hx0_ne : x 0 ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hx0_ge; linarith
      have hinv : |x 0|⁻¹ ≤ 2 * ‖x‖⁻¹ := by
        rw [show 2 * ‖x‖⁻¹ = (‖x‖ / 2)⁻¹ by ring]
        exact inv_anti₀ (by positivity) hx0_ge
      rw [hrad_eq]
      have htri : ‖((‖x‖⁻¹ * x 0 : ℝ) : ℂ) * weylSlicePot ψ₁ ρ x +
            ((‖x‖⁻¹ * x 1 : ℝ) : ℂ) * weylSlicePot ψ ρ' x - Complex.I * weylSlicePot ψ ρ x‖ ≤
          ‖weylSlicePot ψ₁ ρ x‖ + ‖weylSlicePot ψ ρ' x‖ + ‖weylSlicePot ψ ρ x‖ := by
        refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
        · rw [norm_mul]
          exact (mul_le_mul_of_nonneg_right (hcoord 0) (norm_nonneg _)).trans_eq (one_mul _)
        · rw [norm_mul]
          exact (mul_le_mul_of_nonneg_right (hcoord 1) (norm_nonneg _)).trans_eq (one_mul _)
        · rw [norm_mul, Complex.norm_I, one_mul]
      have b1 := (hstrip₁ x hstrip hx0_ne).trans (mul_le_mul_of_nonneg_left hinv hC₁)
      have b2 := (hstrip₂ x hstrip hx0_ne).trans (mul_le_mul_of_nonneg_left hinv hC₂)
      have b3 := (hstrip₃ x hstrip hx0_ne).trans (mul_le_mul_of_nonneg_left hinv hC₃)
      have hmax : (2 * (C₁ + C₂ + C₃)) * ‖x‖⁻¹ ≤ Ctot * ‖x‖⁻¹ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr hxn.le)
      linarith
    · push Not at hstrip
      let ε : ℝ := if 0 ≤ x 1 then 1 else -1
      let u₀ : ℝ := ‖x‖⁻¹ * x 0
      let u₁ : ℝ := ‖x‖⁻¹ * x 1
      have hε_sq : ε ^ 2 = 1 := by dsimp [ε]; split_ifs <;> norm_num
      have hε_x1 : ε * x 1 = |x 1| := by
        dsimp [ε]
        split_ifs with h
        · rw [one_mul, abs_of_nonneg h]
        · rw [neg_one_mul, abs_of_neg (not_le.mp h)]
      have hε_u1 : ε * u₁ = |u₁| := by
        dsimp [u₁]
        rw [← mul_assoc, mul_comm ε ‖x‖⁻¹, mul_assoc, hε_x1, abs_mul, abs_inv, abs_of_pos hxn]
      have hu_sq : u₀ ^ 2 + |u₁| ^ 2 = 1 := by
        have hx_sq : x 0 ^ 2 + x 1 ^ 2 = ‖x‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        dsimp [u₀, u₁]
        rw [sq_abs, mul_pow, mul_pow, ← mul_add, hx_sq, inv_pow,
          inv_mul_cancel₀ (pow_ne_zero 2 hxn.ne')]
      obtain ⟨hG_int, hG_bd⟩ := weyl_halfplane_grad_sommerfeld_ibp (ρ := ρ) hb'0 hb'1 hR₀ hxn
        hψ hu_sq hε_sq Cγ' Cu' ⟨γₘ, hγₘ_mem, hγₘ, fun _ hξ ↦ hγₘ_min hξ, rfl⟩ rfl
      have hcomb : ∀ (φ σ : 𝓢(ℝ, ℂ)), tsupport (φ : ℝ → ℂ) ⊆ Ioo (-b') b' →
          tsupport (σ : ℝ → ℂ) ⊆ Ioo (-R₀) R₀ →
          weylSlicePot φ σ x = ∫ ξ in Ioc (-b') b',
            φ ξ * Complex.exp (2 * Real.pi * Complex.I * (x 0 : ℂ) * (ξ : ℂ)) *
              (∫ s in Ioc (-R₀) R₀, σ s * weylSliceKernel 1 (x 1 - s) ξ) := fun φ σ hφ hσ ↦ by
        rw [show weylSlicePot φ σ x = ∫ ξ in Ioc (-b') b', φ ξ *
            Complex.exp (2 * Real.pi * Complex.I * (x 0 : ℂ) * (ξ : ℂ)) *
            (∫ s : ℝ, σ s * weylSliceKernel 1 (x 1 - s) ξ) from
          (setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ hξ ↦ by
            simp [schwartz_eq_zero_of_notMem_Ioc hφ hξ]).symm]
        refine setIntegral_congr_fun measurableSet_Ioc fun ξ _ ↦ ?_
        congr 1
        exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ by
          simp [schwartz_eq_zero_of_notMem_Ioc hσ hs]).symm
      have hint_term : ∀ (φ σ : 𝓢(ℝ, ℂ)), tsupport (σ : ℝ → ℂ) ⊆ Ioo (-R₀) R₀ →
          IntegrableOn (fun ξ ↦ φ ξ * Complex.exp (2 * Real.pi * Complex.I * (x 0 : ℂ) * (ξ : ℂ)) *
            (∫ s in Ioc (-R₀) R₀, σ s * weylSliceKernel 1 (x 1 - s) ξ)) (Ioc (-b') b') volume :=
        fun φ σ hσ ↦ by
          have hprod := integrableOn_weylIntegrand_prod hb'1 (|x 1| + R₀ + 2) φ σ x
          rw [IntegrableOn, ← Measure.prod_restrict] at hprod
          refine hprod.integral_prod_left.congr (ae_restrict_of_forall_mem measurableSet_Ioc
            fun ξ _ ↦ ?_)
          have h1 : (∫ z in Ioc (-(|x 1| + R₀ + 2)) (|x 1| + R₀ + 2), weylIntegrand φ σ x (ξ, z)) =
              φ ξ * Complex.exp (2 * Real.pi * Complex.I * (x 0 : ℂ) * (ξ : ℂ)) *
                (∫ z in Ioc (-(|x 1| + R₀ + 2)) (|x 1| + R₀ + 2),
                  σ (x 1 - z) * weylSliceKernel 1 z ξ) := by
            rw [← integral_const_mul]
            exact setIntegral_congr_fun measurableSet_Ioc fun z _ ↦ by dsimp [weylIntegrand]; ring
          change (∫ z in Ioc (-(|x 1| + R₀ + 2)) (|x 1| + R₀ + 2), weylIntegrand φ σ x (ξ, z)) = _
          have hsub_s : (∫ z : ℝ, σ (x 1 - z) * weylSliceKernel 1 z ξ) =
              ∫ s in Ioc (-R₀) R₀, σ s * weylSliceKernel 1 (x 1 - s) ξ := by
            rw [← integral_sub_left_eq_self (fun z ↦ σ (x 1 - z) * weylSliceKernel 1 z ξ)
              volume (x 1)]
            refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ by
              simp [schwartz_eq_zero_of_notMem_Ioc hσ hs]).symm.trans
              (setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by simp)
          rw [h1, ← weylInner_eq_setIntegral hσ le_rfl, hsub_s]
      let Φ : ℝ → ℝ := fun ξ ↦ 2 * Real.pi * ξ * u₀ + weylVerticalWaveNumber 1 ξ * |u₁|
      let G : ℝ × ℝ → ℂ := fun p ↦ ψ p.1 * ρ p.2 *
        Complex.exp (-Complex.I * ((ε * weylVerticalWaveNumber 1 p.1 * p.2 : ℝ) : ℂ)) *
        ((Complex.I / (2 * (weylVerticalWaveNumber 1 p.1 : ℂ))) *
          Complex.I * (((Φ p.1 - 1 : ℝ) : ℂ)) * Complex.exp (Complex.I * ((‖x‖ * Φ p.1 : ℝ) : ℂ)))
      have h_eq : Elasticity.radialDerivScalar (weylSlicePot ψ ρ) x -
          Complex.I * weylSlicePot ψ ρ x =
          ∫ p in Ioc (-b') b' ×ˢ Ioc (-R₀) R₀, G p ∂(volume.prod volume) := by
        have hpot_ρ' : weylSlicePot ψ ρ' x = ∫ ξ in Ioc (-b') b', ψ ξ *
            Complex.exp (2 * Real.pi * Complex.I * (x 0 : ℂ) * (ξ : ℂ)) *
            (Complex.I * ((ε * weylVerticalWaveNumber 1 ξ : ℝ) : ℂ) *
              ∫ s in Ioc (-R₀) R₀, ρ s * weylSliceKernel 1 (x 1 - s) ξ) := by
          rw [hcomb ψ ρ' hψ hρ']
          refine setIntegral_congr_fun measurableSet_Ioc fun ξ _ ↦ ?_
          congr 1
          rw [show (∫ s in Ioc (-R₀) R₀, ρ' s * weylSliceKernel 1 (x 1 - s) ξ) =
              ∫ s : ℝ, ρ' s * weylSliceKernel 1 (x 1 - s) ξ from
            setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ by
              simp [schwartz_eq_zero_of_notMem_Ioc hρ' hs],
            weyl_halfplane_s_ibp hR₀ hρ hstrip,
            ← setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ by
              simp [schwartz_eq_zero_of_notMem_Ioc hρ hs]]
        let f₁ : ℝ → ℂ := fun ξ ↦ (u₀ : ℂ) * (ψ₁ ξ *
          Complex.exp (2 * Real.pi * Complex.I * (x 0 : ℂ) * (ξ : ℂ)) *
          ∫ s in Ioc (-R₀) R₀, ρ s * weylSliceKernel 1 (x 1 - s) ξ)
        let f₂ : ℝ → ℂ := fun ξ ↦ (u₁ : ℂ) * (ψ ξ *
          Complex.exp (2 * Real.pi * Complex.I * (x 0 : ℂ) * (ξ : ℂ)) *
          (Complex.I * ((ε * weylVerticalWaveNumber 1 ξ : ℝ) : ℂ) *
            ∫ s in Ioc (-R₀) R₀, ρ s * weylSliceKernel 1 (x 1 - s) ξ))
        let f₃ : ℝ → ℂ := fun ξ ↦ Complex.I * (ψ ξ *
          Complex.exp (2 * Real.pi * Complex.I * (x 0 : ℂ) * (ξ : ℂ)) *
          ∫ s in Ioc (-R₀) R₀, ρ s * weylSliceKernel 1 (x 1 - s) ξ)
        have hf₁ : Integrable f₁ (volume.restrict (Ioc (-b') b')) :=
          (hint_term ψ₁ ρ hρ).const_mul (u₀ : ℂ)
        have hγc : Continuous (weylVerticalWaveNumber 1) := continuous_weylVerticalWaveNumber 1
        have hf₂_raw : Integrable (fun ξ ↦ ((u₁ : ℂ) * Complex.I * (ε : ℂ) *
            (weylVerticalWaveNumber 1 ξ : ℂ)) * (ψ ξ *
            Complex.exp (2 * Real.pi * Complex.I * (x 0 : ℂ) * (ξ : ℂ)) *
            ∫ s in Ioc (-R₀) R₀, ρ s * weylSliceKernel 1 (x 1 - s) ξ))
            (volume.restrict (Ioc (-b') b')) := by
          refine (hint_term ψ ρ hρ).bdd_mul (c := (1 : ℝ))
            (Continuous.aestronglyMeasurable <| continuous_const.mul
              (Complex.continuous_ofReal.comp hγc)) (.of_forall fun ξ ↦ ?_)
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
            Real.norm_eq_abs, show |ε| = 1 by rw [← Real.sqrt_sq_eq_abs, hε_sq, Real.sqrt_one],
            mul_one, abs_of_nonneg (weylVerticalWaveNumber_nonneg 1 ξ)]
          have hu1 : |u₁| ≤ 1 := by
            have : |u₁| ^ 2 ≤ 1 := by linarith [sq_nonneg u₀]
            nlinarith [abs_nonneg |u₁|, sq_abs |u₁|, abs_nonneg u₁]
          have hγ1 : weylVerticalWaveNumber 1 ξ ≤ 1 := by
            rw [weylVerticalWaveNumber_def, one_pow]
            exact Real.sqrt_le_one.mpr (by linarith [sq_nonneg (2 * Real.pi * ξ)])
          nlinarith [abs_nonneg u₁, weylVerticalWaveNumber_nonneg 1 ξ]
        have hf₂ : Integrable f₂ (volume.restrict (Ioc (-b') b')) :=
          hf₂_raw.congr (.of_forall fun ξ ↦ by dsimp [f₂]; push_cast; ring)
        have hf₃ : Integrable f₃ (volume.restrict (Ioc (-b') b')) :=
          (hint_term ψ ρ hρ).const_mul Complex.I
        have hG_swap : (∫ p in Ioc (-b') b' ×ˢ Ioc (-R₀) R₀, G p ∂(volume.prod volume)) =
            ∫ ξ in Ioc (-b') b', ∫ s in Ioc (-R₀) R₀, G (ξ, s) := by
          rw [← Measure.prod_restrict]
          exact integral_prod _ hG_int
        rw [hrad_eq, hcomb ψ₁ ρ hψ₁ hρ, hpot_ρ', hcomb ψ ρ hψ hρ,
          ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
        change (∫ ξ in Ioc (-b') b', f₁ ξ) + (∫ ξ in Ioc (-b') b', f₂ ξ) -
          (∫ ξ in Ioc (-b') b', f₃ ξ) = _
        have hf12 : (∫ ξ in Ioc (-b') b', f₁ ξ) + ∫ ξ in Ioc (-b') b', f₂ ξ =
            ∫ ξ in Ioc (-b') b', (f₁ ξ + f₂ ξ) := (integral_add hf₁ hf₂).symm
        have hf12_int : Integrable (fun ξ ↦ f₁ ξ + f₂ ξ) (volume.restrict (Ioc (-b') b')) :=
          hf₁.add hf₂
        rw [hf12, ← integral_sub hf12_int hf₃, hG_swap]
        refine setIntegral_congr_fun measurableSet_Ioc fun ξ hξ ↦ ?_
        let c := (u₀ : ℂ) * (2 * Real.pi * Complex.I * (ξ : ℂ)) +
          (u₁ : ℂ) * (Complex.I * ((ε * weylVerticalWaveNumber 1 ξ : ℝ) : ℂ)) - Complex.I
        have hc_eq : c = Complex.I * ((Φ ξ - 1 : ℝ) : ℂ) := by
          dsimp [c, Φ]
          rw [← hε_u1]
          push_cast
          ring
        have hs_comb : f₁ ξ + f₂ ξ - f₃ ξ = ∫ s in Ioc (-R₀) R₀, (c * ψ ξ *
            Complex.exp (2 * Real.pi * Complex.I * (x 0 : ℂ) * (ξ : ℂ))) *
              (ρ s * weylSliceKernel 1 (x 1 - s) ξ) := by
          rw [integral_const_mul]
          dsimp [f₁, f₂, f₃, c]
          rw [mulTwoPiIXi_apply]
          ring
        change f₁ ξ + f₂ ξ - f₃ ξ = _
        rw [hs_comb]
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        have hK_fac : weylSliceKernel 1 (x 1 - s) ξ =
            (Complex.I / (2 * (weylVerticalWaveNumber 1 ξ : ℂ))) *
              Complex.exp (-Complex.I * ((ε * weylVerticalWaveNumber 1 ξ * s : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((weylVerticalWaveNumber 1 ξ * |x 1| : ℝ) : ℂ)) := by
          rw [weylSliceKernel_def, abs_sub_eq_abs_sub_sign_mul hstrip (Ioc_subset_Icc_self hs),
            div_eq_mul_inv,
            show Complex.I * ((weylVerticalWaveNumber 1 ξ * (|x 1| - ε * s) : ℝ) : ℂ) =
              -Complex.I * ((ε * weylVerticalWaveNumber 1 ξ * s : ℝ) : ℂ) +
                Complex.I * ((weylVerticalWaveNumber 1 ξ * |x 1| : ℝ) : ℂ) by push_cast; ring,
            Complex.exp_add]
          ring
        have hexp_comb : Complex.exp (2 * Real.pi * Complex.I * (x 0 : ℂ) * (ξ : ℂ)) *
            Complex.exp (Complex.I * ((weylVerticalWaveNumber 1 ξ * |x 1| : ℝ) : ℂ)) =
            Complex.exp (Complex.I * ((‖x‖ * Φ ξ : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]
          congr 1
          have hx0_r : x 0 = ‖x‖ * u₀ := by dsimp [u₀]; field_simp [hxn.ne']
          have hx1_r : |x 1| = ‖x‖ * |u₁| := by
            dsimp [u₁]; rw [abs_mul, abs_inv, abs_of_pos hxn]; field_simp [hxn.ne']
          rw [hx0_r, hx1_r]
          dsimp [Φ]
          push_cast
          ring
        dsimp [G]
        rw [hc_eq, hK_fac, ← hexp_comb]
        ring
      rw [h_eq]
      have hChalf : 2 * R₀ * (SchwartzMap.seminorm ℂ 0 0 ρ * (2 * b' * (Cu' * ‖x‖⁻¹))) =
          Chalf * ‖x‖⁻¹ := by dsimp [Chalf]; ring
      exact hG_bd.trans (hChalf.le.trans (mul_le_mul_of_nonneg_right
        (le_max_right (2 * (C₁ + C₂ + C₃)) Chalf) (inv_nonneg.mpr hxn.le)))
  refine squeeze_zero_norm' (a := fun x : EuclideanSpace ℝ (Fin 2) ↦
    Ctot * (Real.sqrt ‖x‖)⁻¹) ?_ ?_
  · filter_upwards [(tendsto_norm_cocompact_atTop (E := EuclideanSpace ℝ (Fin 2))).eventually
      (eventually_ge_atTop (max 1 (4 * (R₀ + 1))))] with x hx
    have hx4 : 4 * (R₀ + 1) ≤ ‖x‖ := (le_max_right _ _).trans hx
    have hxn : 0 < ‖x‖ := by linarith
    rw [Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left (hmain_bd hx4) (Real.sqrt_nonneg _)).trans_eq ?_
    have hinv : Real.sqrt ‖x‖ * ‖x‖⁻¹ = (Real.sqrt ‖x‖)⁻¹ := eq_inv_of_mul_eq_one_left <| by
      rw [mul_right_comm, Real.mul_self_sqrt hxn.le, mul_inv_cancel₀ hxn.ne']
    rw [← mul_assoc, mul_comm (Real.sqrt ‖x‖) Ctot, mul_assoc, hinv]
  · simpa using (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      (tendsto_norm_cocompact_atTop (E := EuclideanSpace ℝ (Fin 2))))).const_mul Ctot

end TemperedDistribution

end
