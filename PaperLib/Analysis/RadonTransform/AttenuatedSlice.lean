module

public import PaperLib.Analysis.RadonTransform.HyperplaneSlice
public import PaperLib.Analysis.RadonTransform.PaleyWiener

import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.MeasureTheory.Group.Integral

/-!
# Complex-Attenuated Euclidean Hyperplane-Ray Fourier Slices and Curl-Radial Equations

This module develops the Euclidean Banach-valued angular-frequency Fourier transform
`MeasureTheory.angularVectorFourierEuclidean`, the complex-attenuated ray slice
`MeasureTheory.attenuatedRaySlice` for degree-$1$ pairs $(f_0, f_1)$, and the complex-attenuated
hyperplane/ray Fourier slice identity on orthogonal hyperplanes $H_v = (\mathbb{R} v)^\perp$.
Combining the exterior-cone slice relation $|\eta| < \|\xi\|$ with one-dimensional Paley–Wiener
real-analytic continuation along radial hyperplane Radon slices yields degree-$0$ $L^1$ uniqueness
and the all-frequency Fourier curl and radial identities for compactly supported $L^1$ pairs,
together with spatial translation modulation and $[0, 1]$-segment multiplier formulas.

## Main declarations

- `MeasureTheory.angularVectorFourier1D_complex_eq`: scalar complex compatibility between
  `angularVectorFourier1D` and `angularFourier1D`.
- `MeasureTheory.angularVectorFourierEuclidean`, `MeasureTheory.attenuatedRaySlice`:
  Banach-valued Euclidean angular Fourier transform and complex-attenuated ray slice
  $\int_{\mathbb{R}} e^{i \eta s}(f_0(y + s v) + f_1(y + s v) v)\,ds$.
- `MeasureTheory.integral_orthogonalHyperplane_attenuatedRaySlice`,
  `MeasureTheory.integral_orthogonalHyperplane_attenuatedRaySlice_proj`: complex-attenuated
  Euclidean hyperplane/ray Fourier slice identities on $H_v$ and for ambient $\zeta \in
  \mathbb{R}^n$.
- `MeasureTheory.angularFourierEuclidean_eq_zero_of_attenuatedRaySlice_eq_zero`,
  `MeasureTheory.ae_eq_zero_of_attenuatedRaySlice_zero_eq_zero`: compactly supported degree-$0$
  complex-attenuated slice uniqueness in dimension $n \ge 2$.
- `MeasureTheory.fourier_curl_of_attenuatedRaySlice_eq_zero`,
  `MeasureTheory.fourier_radial_of_attenuatedRaySlice_eq_zero`: all-frequency Fourier curl and
  radial relations for compactly supported degree-$1$ pairs in dimension $n \ge 2$.
- `MeasureTheory.angularFourierEuclidean_add_right`,
  `MeasureTheory.angularFourierEuclidean_segment_integral_of_support_closedBall`: Euclidean Fourier
  shift and $[0, 1]$-segment multiplier formulas.
-/

@[expose] public section

namespace MeasureTheory

section AttenuatedHyperplaneSlice

open Real Filter InnerProductSpace
open scoped FourierTransform

/-- On complex-valued functions $g \colon \mathbb{R} \to \mathbb{C}$, `angularVectorFourier1D`
agrees with `angularFourier1D`. -/
theorem angularVectorFourier1D_complex_eq (g : ℝ → ℂ) (η : ℝ) :
    angularVectorFourier1D g η = angularFourier1D g η := by
  rw [angularVectorFourier1D_complex_eq_integral, angularFourier1D_apply]

/-- For $f \colon \mathbb{R}^n \to E$ valued in a complex normed space $E$ and frequency
$\xi \in \mathbb{R}^n$, the Euclidean angular-frequency Fourier transform is
$\widehat{f}_{\mathrm{ang}}(\xi) = \int_{\mathbb{R}^n} e^{-i \langle x, \xi \rangle} f(x)\,dx$. -/
noncomputable def angularVectorFourierEuclidean {n : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : EuclideanSpace ℝ (Fin n) → E) (ξ : EuclideanSpace ℝ (Fin n)) : E :=
  ∫ x : EuclideanSpace ℝ (Fin n), Complex.exp (-Complex.I * ⟪x, ξ⟫_ℝ) • f x

/-- Function-level unfolding of `MeasureTheory.angularVectorFourierEuclidean`. -/
lemma angularVectorFourierEuclidean_def {n : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : EuclideanSpace ℝ (Fin n) → E) :
    angularVectorFourierEuclidean f = fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ∫ x : EuclideanSpace ℝ (Fin n), Complex.exp (-Complex.I * ⟪x, ξ⟫_ℝ) • f x := rfl

/-- Pointwise evaluation of `MeasureTheory.angularVectorFourierEuclidean`. -/
@[simp, grind =]
theorem angularVectorFourierEuclidean_apply {n : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : EuclideanSpace ℝ (Fin n) → E) (ξ : EuclideanSpace ℝ (Fin n)) :
    angularVectorFourierEuclidean f ξ =
      ∫ x : EuclideanSpace ℝ (Fin n), Complex.exp (-Complex.I * ⟪x, ξ⟫_ℝ) • f x := rfl

/-- Complex scalar compatibility between `angularVectorFourierEuclidean` and
`angularFourierEuclidean`. -/
theorem angularVectorFourierEuclidean_complex_eq {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℂ) (ξ : EuclideanSpace ℝ (Fin n)) :
    angularVectorFourierEuclidean f ξ = angularFourierEuclidean f ξ := by
  rw [angularVectorFourierEuclidean_apply, angularFourierEuclidean_apply]
  congr 1 with x; rw [smul_eq_mul, mul_comm]

/-- Unitary $2\pi$-rescaling of `angularVectorFourierEuclidean` on $\mathbb{R}^n$. -/
theorem angularVectorFourierEuclidean_eq_fourier {n : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : EuclideanSpace ℝ (Fin n) → E) (ξ : EuclideanSpace ℝ (Fin n)) :
    angularVectorFourierEuclidean f ξ = 𝓕 f ((2 * π)⁻¹ • ξ) := by
  rw [angularVectorFourierEuclidean_apply, Real.fourier_eq']
  congr 1 with x; congr 1
  rw [inner_smul_right]
  have h2pi : (2 * π : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  congr 1; push_cast; field_simp [h2pi]

private lemma norm_exp_neg_I_inner_eq_one {n : ℕ} (x ξ : EuclideanSpace ℝ (Fin n)) :
    ‖Complex.exp (-Complex.I * ⟪x, ξ⟫_ℝ)‖ = 1 := by
  have heq : -Complex.I * (⟪x, ξ⟫_ℝ : ℂ) = (-⟪x, ξ⟫_ℝ : ℝ) * Complex.I := by push_cast; ring
  rw [heq, Complex.norm_exp_ofReal_mul_I]

private lemma integrable_mul_exp_neg_I_inner {n : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → ℂ} (hh : Integrable h volume)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun x ↦ h x * Complex.exp (-Complex.I * ⟪x, ξ⟫_ℝ)) volume := by
  have h_ph : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
      Complex.exp (-Complex.I * ⟪x, ξ⟫_ℝ)) := by fun_prop
  exact hh.norm.mono' (hh.aestronglyMeasurable.mul h_ph.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by rw [norm_mul, norm_exp_neg_I_inner_eq_one, mul_one])

/-- For an integrable $1$-form field $f_1 \colon \mathbb{R}^n \to \mathcal{L}(\mathbb{R}^n,
\mathbb{C})$ and vector $w \in \mathbb{R}^n$, evaluation commutes with
`angularVectorFourierEuclidean`. -/
theorem angularVectorFourierEuclidean_clm_apply {n : ℕ}
    {f₁ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ)}
    (hf₁ : Integrable f₁ volume) (ξ w : EuclideanSpace ℝ (Fin n)) :
    angularVectorFourierEuclidean f₁ ξ w =
      angularFourierEuclidean (fun x ↦ f₁ x w) ξ := by
  have h_ph : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
      Complex.exp (-Complex.I * ⟪x, ξ⟫_ℝ)) := by fun_prop
  have h_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      Complex.exp (-Complex.I * ⟪x, ξ⟫_ℝ) • f₁ x) volume :=
    hf₁.norm.mono' (h_ph.aestronglyMeasurable.smul hf₁.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by rw [norm_smul, norm_exp_neg_I_inner_eq_one, one_mul])
  have hcomm := (ContinuousLinearMap.apply ℝ ℂ w).integral_comp_comm h_int
  rw [angularVectorFourierEuclidean_apply, angularFourierEuclidean_apply,
    ← ContinuousLinearMap.apply_apply w (∫ x : EuclideanSpace ℝ (Fin n),
      Complex.exp (-Complex.I * ⟪x, ξ⟫_ℝ) • f₁ x),
    ← hcomm]
  congr 1 with x
  simp only [ContinuousLinearMap.apply_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring

/-- If $f \in L^1(\mathbb{R}^n; E)$ takes values in a complex Banach space $E$ and satisfies
$\widehat{f}_{\mathrm{ang}}(\xi) = 0$ for all $\xi \in \mathbb{R}^n$, then $f = 0$ almost
everywhere on $\mathbb{R}^n$. -/
theorem ae_eq_zero_of_integrable_of_angularVectorFourierEuclidean_eq_zero {n : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : EuclideanSpace ℝ (Fin n) → E} (hf : Integrable f volume)
    (h0 : ∀ ξ, angularVectorFourierEuclidean f ξ = 0) :
    f =ᵐ[volume] 0 := by
  refine ae_eq_zero_of_integrable_of_fourier_eq_zero hf fun ξ ↦ ?_
  have heq : ξ = (2 * π)⁻¹ • ((2 * π) • ξ) := by
    rw [smul_smul]; field_simp [Real.two_pi_pos.ne']; exact (one_smul ℝ ξ).symm
  rw [heq, ← angularVectorFourierEuclidean_eq_fourier, h0]

/-- If $f \in L^1(\mathbb{R}^n; \mathbb{C})$ satisfies $\widehat{f}_{\mathrm{ang}}(\xi) = 0$ for
all $\xi \in \mathbb{R}^n$, then $f = 0$ almost everywhere on $\mathbb{R}^n$. -/
theorem ae_eq_zero_of_integrable_of_angularFourierEuclidean_eq_zero {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Integrable f volume)
    (h0 : ∀ ξ, angularFourierEuclidean f ξ = 0) :
    f =ᵐ[volume] 0 :=
  ae_eq_zero_of_integrable_of_angularVectorFourierEuclidean_eq_zero hf fun ξ ↦ by
    rw [angularVectorFourierEuclidean_complex_eq, h0]

/-- Complex-attenuated ray slice $\int_{\mathbb{R}} e^{i \eta s} (f_0(y + s v) +
f_1(y + s v) v)\,ds$ along $v$ through $y$. -/
noncomputable def attenuatedRaySlice {n : ℕ} (η : ℝ)
    (f₀ : EuclideanSpace ℝ (Fin n) → ℂ)
    (f₁ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ))
    (v y : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∫ s : ℝ, Complex.exp (Complex.I * η * s) * (f₀ (y + s • v) + f₁ (y + s • v) v)

/-- Function-level unfolding of `MeasureTheory.attenuatedRaySlice`. -/
lemma attenuatedRaySlice_def {n : ℕ} (η : ℝ)
    (f₀ : EuclideanSpace ℝ (Fin n) → ℂ)
    (f₁ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ)) :
    attenuatedRaySlice η f₀ f₁ = fun v y : EuclideanSpace ℝ (Fin n) ↦
      ∫ s : ℝ, Complex.exp (Complex.I * η * s) * (f₀ (y + s • v) + f₁ (y + s • v) v) := rfl

/-- Pointwise evaluation of `MeasureTheory.attenuatedRaySlice`. -/
@[simp, grind =] theorem attenuatedRaySlice_apply {n : ℕ} (η : ℝ)
    (f₀ : EuclideanSpace ℝ (Fin n) → ℂ)
    (f₁ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ))
    (v y : EuclideanSpace ℝ (Fin n)) :
    attenuatedRaySlice η f₀ f₁ v y =
      ∫ s : ℝ, Complex.exp (Complex.I * η * s) * (f₀ (y + s • v) + f₁ (y + s • v) v) := rfl

/-- Complex-attenuated Euclidean ray Fourier slice identity on $H_v$: for $\|v\| = 1$,
$f_0 \in L^1(\mathbb{R}^n; \mathbb{C})$, $f_1 \in L^1(\mathbb{R}^n; \mathcal{L}(\mathbb{R}^n,
\mathbb{C}))$, $\eta \in \mathbb{R}$, and $\xi_\perp \in H_v$, integrating the attenuated ray slice
against $e^{-i \langle \xi_\perp, y \rangle}\,dy$ over $H_v$ yields
$\widehat{f_0}_{\mathrm{ang}}(\xi_\perp - \eta v) +
\widehat{f_1}_{\mathrm{ang}}(\xi_\perp - \eta v)(v)$. -/
theorem integral_orthogonalHyperplane_attenuatedRaySlice {n : ℕ}
    (v : EuclideanSpace ℝ (Fin n)) (hv : ‖v‖ = 1) (η : ℝ)
    {f₀ : EuclideanSpace ℝ (Fin n) → ℂ} (hf₀ : Integrable f₀ volume)
    {f₁ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ)}
    (hf₁ : Integrable f₁ volume) (ξp : ↥(orthogonalHyperplane v)) :
    (∫ y : ↥(orthogonalHyperplane v),
      Complex.exp (-Complex.I *
        ⟪(ξp : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫_ℝ) *
        attenuatedRaySlice η f₀ f₁ v y) =
      angularFourierEuclidean f₀ ((ξp : EuclideanSpace ℝ (Fin n)) - η • v) +
        angularVectorFourierEuclidean f₁ ((ξp : EuclideanSpace ℝ (Fin n)) - η • v) v := by
  let ξ : EuclideanSpace ℝ (Fin n) := ξp.val - η • v
  have hf₁v : Integrable (fun x ↦ f₁ x v) volume :=
    (ContinuousLinearMap.apply ℝ ℂ v).integrable_comp hf₁
  let G : EuclideanSpace ℝ (Fin n) → ℂ := fun x ↦
    (f₀ x + f₁ x v) * Complex.exp (-Complex.I * ⟪x, ξ⟫_ℝ)
  have hG : Integrable G volume := integrable_mul_exp_neg_I_inner (hf₀.add hf₁v) ξ
  have hG_prod : Integrable (G ∘ orthogonalSliceMeasurableEquiv v hv) (volume.prod volume) :=
    ((measurePreserving_orthogonalSliceMeasurableEquiv v hv).integrable_comp_emb
      (orthogonalSliceMeasurableEquiv v hv).measurableEmbedding).mpr hG
  have h_rhs : angularFourierEuclidean f₀ ξ + angularVectorFourierEuclidean f₁ ξ v =
      ∫ x, G x := by
    rw [angularVectorFourierEuclidean_clm_apply hf₁ ξ v, angularFourierEuclidean_apply,
      angularFourierEuclidean_apply,
      ← integral_add (integrable_mul_exp_neg_I_inner hf₀ ξ) (integrable_mul_exp_neg_I_inner hf₁v ξ)]
    congr 1 with x; dsimp only [G]; ring
  rw [h_rhs, integral_comp_orthogonalSlice v hv hG]
  have h_prod_eq : (∫ s : ℝ, ∫ y : ↥(orthogonalHyperplane v), G (s • v + y.val)) =
      ∫ y : ↥(orthogonalHyperplane v), ∫ s : ℝ, G (s • v + y.val) :=
    (integral_prod (G ∘ orthogonalSliceMeasurableEquiv v hv) hG_prod).symm.trans
      (integral_prod_symm (G ∘ orthogonalSliceMeasurableEquiv v hv) hG_prod)
  rw [h_prod_eq]; congr 1 with y
  rw [attenuatedRaySlice_apply, ← integral_const_mul]; congr 1 with s
  dsimp only [G, ξ]
  have h_in : ⟪s • v + y.val, ξp.val - η • v⟫_ℝ = ⟪ξp.val, y.val⟫_ℝ - η * s := by
    have hy0 : ⟪y.val, v⟫_ℝ = 0 := (mem_orthogonalHyperplane_iff v y.val).mp y.property
    have hξ0 : ⟪v, ξp.val⟫_ℝ = 0 := by
      rw [real_inner_comm]; exact (mem_orthogonalHyperplane_iff v ξp.val).mp ξp.property
    have hvv : ⟪v, v⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
    rw [inner_add_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_left,
      inner_smul_right, inner_smul_right, RCLike.conj_to_real, hy0, hξ0, hvv, real_inner_comm y.val]
    ring
  rw [add_comm y.val (s • v), h_in]
  have hexp : Complex.exp (-Complex.I * ((⟪ξp.val, y.val⟫_ℝ - η * s : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * ⟪ξp.val, y.val⟫_ℝ) * Complex.exp (Complex.I * η * s) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]; ring

/-- Ambient-frequency complex-attenuated Euclidean ray Fourier slice identity for
$\zeta \in \mathbb{R}^n$. -/
theorem integral_orthogonalHyperplane_attenuatedRaySlice_proj {n : ℕ}
    (v : EuclideanSpace ℝ (Fin n)) (hv : ‖v‖ = 1) (η : ℝ)
    {f₀ : EuclideanSpace ℝ (Fin n) → ℂ} (hf₀ : Integrable f₀ volume)
    {f₁ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ)}
    (hf₁ : Integrable f₁ volume) (ζ : EuclideanSpace ℝ (Fin n)) :
    (∫ y : ↥(orthogonalHyperplane v),
      Complex.exp (-Complex.I * ⟪ζ, (y : EuclideanSpace ℝ (Fin n))⟫_ℝ) *
        attenuatedRaySlice η f₀ f₁ v y) =
      angularFourierEuclidean f₀ ((ζ - ⟪ζ, v⟫_ℝ • v) - η • v) +
        angularVectorFourierEuclidean f₁ ((ζ - ⟪ζ, v⟫_ℝ • v) - η • v) v := by
  let ξp : ↥(orthogonalHyperplane v) :=
    ⟨ζ - ⟪ζ, v⟫_ℝ • v, sub_inner_smul_mem_orthogonalHyperplane v hv ζ⟩
  rw [← integral_orthogonalHyperplane_attenuatedRaySlice v hv η hf₀ hf₁ ξp]
  congr 1 with y
  have hvy : ⟪v, y.val⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact (mem_orthogonalHyperplane_iff v y.val).mp y.property
  have hin : ⟪(ξp : EuclideanSpace ℝ (Fin n)), y.val⟫_ℝ = ⟪ζ, y.val⟫_ℝ := by
    dsimp only [ξp]
    rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, hvy, mul_zero, sub_zero]
  rw [hin]

end AttenuatedHyperplaneSlice

section ExteriorConeAndDegZero

open Filter InnerProductSpace

private lemma norm_sq_orthogonal_add_smul {n : ℕ} {v y : EuclideanSpace ℝ (Fin n)}
    (hv : ‖v‖ = 1) (hy : y ∈ orthogonalHyperplane v) (s : ℝ) :
    ‖y + s • v‖ ^ 2 = ‖y‖ ^ 2 + s ^ 2 := by
  have horth1 : ⟪y, v⟫_ℝ = 0 := (mem_orthogonalHyperplane_iff v y).mp hy
  have horth2 : ⟪v, y⟫_ℝ = 0 := by rw [real_inner_comm, horth1]
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
    inner_smul_right, inner_smul_left, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  simp only [horth1, horth2, real_inner_self_eq_norm_sq, hv]; ring

private lemma exists_unit_orthogonal_of_two_le {n : ℕ} (hn : 2 ≤ n)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ∃ w : EuclideanSpace ℝ (Fin n), ‖w‖ = 1 ∧ ⟪ξ, w⟫_ℝ = 0 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ 1
  let e₁ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₁ 1
  by_cases h0 : ⟪ξ, e₀⟫_ℝ = 0
  · exact ⟨e₀, by simp [e₀], h0⟩
  · let w₀ : EuclideanSpace ℝ (Fin n) := ⟪ξ, e₁⟫_ℝ • e₀ - ⟪ξ, e₀⟫_ℝ • e₁
    have hw₀_ne : w₀ ≠ 0 := fun hzero ↦ by
      have h1 : w₀ i₁ = 0 := by rw [hzero]; rfl
      have hi : i₀ ≠ i₁ := by simp [i₀, i₁]
      simp [w₀, e₀, e₁, hi.symm, h0] at h1
    refine ⟨‖w₀‖⁻¹ • w₀, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₀_ne)]
    · rw [inner_smul_right, inner_sub_right, inner_smul_right, inner_smul_right]; ring

private lemma radonTransform_eq_zero_of_support_closedBall_of_notMem_Icc {n : ℕ} {R : ℝ}
    (hR : 0 ≤ R) {g : EuclideanSpace ℝ (Fin n) → ℂ}
    (hg_supp : ∀ x, x ∉ Metric.closedBall 0 R → g x = 0)
    (u0 : EuclideanSpace ℝ (Fin n)) (hu0 : ‖u0‖ = 1)
    {s : ℝ} (hs : s ∉ Set.Icc (-R) R) :
    radonTransform g u0 s = 0 := by
  rw [radonTransform_apply]
  have hzero : (fun y : ↥(orthogonalHyperplane u0) ↦ g (s • u0 + y.val)) = fun _ ↦ (0 : ℂ) := by
    ext y; refine hg_supp _ ?_
    rw [Metric.mem_closedBall, dist_zero_right, add_comm]
    intro hle
    have hnsq := norm_sq_orthogonal_add_smul hu0 y.property s
    have hle2 : ‖y.val + s • u0‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    have habs : R < |s| := not_le.mp fun h ↦ hs (abs_le.mp (by simpa [abs_of_nonneg hR] using h))
    have hs2 : R ^ 2 < s ^ 2 := by simpa [sq_abs] using pow_lt_pow_left₀ habs hR two_ne_zero
    nlinarith [sq_nonneg ‖y.val‖]
  rw [hzero, integral_zero]

/-- Exterior-cone Fourier slice relation ($|\eta| < \|\xi\|$): if $(g_0, g_1)$ has vanishing
complex-attenuated ray slices along all unit directions $v$ and $y \in H_v$, then for every
$\xi \in \mathbb{R}^n$ with $|\eta| < \|\xi\|$ and unit $w \perp \xi$,
$\widehat{g_0}_{\mathrm{ang}}(\xi) + \widehat{g_1}_{\mathrm{ang}}(\xi)\bigl(-(\eta/\|\xi\|^2)\xi +
\sqrt{1 - (\eta/\|\xi\|)^2}\,w\bigr) = 0$. -/
theorem attenuated_fourier_pair_eq_zero_of_abs_lt_norm {n : ℕ} {η : ℝ}
    {g₀ : EuclideanSpace ℝ (Fin n) → ℂ}
    {g₁ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ)}
    (hg₀ : Integrable g₀ volume) (hg₁ : Integrable g₁ volume)
    (hslice : ∀ v, ‖v‖ = 1 → ∀ y ∈ orthogonalHyperplane v,
      attenuatedRaySlice η g₀ g₁ v y = 0)
    {ξ w : EuclideanSpace ℝ (Fin n)} (hξη : |η| < ‖ξ‖) (hw_norm : ‖w‖ = 1)
    (hw_orth : ⟪ξ, w⟫_ℝ = 0) :
    angularFourierEuclidean g₀ ξ +
      angularVectorFourierEuclidean g₁ ξ
        (-(η / ‖ξ‖ ^ 2) • ξ + Real.sqrt (1 - (η / ‖ξ‖) ^ 2) • w) = 0 := by
  have hξ_pos : 0 < ‖ξ‖ := (abs_nonneg η).trans_lt hξη
  let α : ℝ := Real.sqrt (1 - (η / ‖ξ‖) ^ 2)
  let v : EuclideanSpace ℝ (Fin n) := -(η / ‖ξ‖ ^ 2) • ξ + α • w
  have h_ratio_sq : (η / ‖ξ‖) ^ 2 ≤ 1 := by
    rw [div_pow, div_le_one (sq_pos_of_pos hξ_pos)]
    exact (sq_lt_sq.mpr (by simpa [abs_norm] using hξη)).le
  have hα_sq : α ^ 2 = 1 - (η / ‖ξ‖) ^ 2 := Real.sq_sqrt (by linarith)
  have hv_norm : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]; dsimp only [v]
      have hw_orth' : ⟪w, ξ⟫_ℝ = 0 := by rw [real_inner_comm, hw_orth]
      rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, inner_smul_left,
        inner_smul_right]
      simp only [RCLike.conj_to_real, hw_orth, hw_orth', real_inner_self_eq_norm_sq, hw_norm]
      have hα2 : α * (α * 1 ^ 2) = 1 - (η / ‖ξ‖) ^ 2 := by linear_combination hα_sq
      rw [hα2]; field_simp [hξ_pos.ne']; ring
    nlinarith [norm_nonneg v]
  have hξv : ⟪ξ, v⟫_ℝ = -η := by
    dsimp only [v]
    rw [inner_add_right, inner_smul_right, inner_smul_right, hw_orth, real_inner_self_eq_norm_sq]
    field_simp [hξ_pos.ne']; ring
  have hξp_mem : ξ + η • v ∈ orthogonalHyperplane v := by
    rw [mem_orthogonalHyperplane_iff, inner_add_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, hv_norm, hξv]; ring
  let ξp : ↥(orthogonalHyperplane v) := ⟨ξ + η • v, hξp_mem⟩
  have hid := integral_orthogonalHyperplane_attenuatedRaySlice v hv_norm η hg₀ hg₁ ξp
  have h_zero_lhs : (∫ y : ↥(orthogonalHyperplane v),
      Complex.exp (-Complex.I * ⟪ξp.val, y.val⟫_ℝ) * attenuatedRaySlice η g₀ g₁ v y) = 0 := by
    have h0 : (fun y : ↥(orthogonalHyperplane v) ↦
        Complex.exp (-Complex.I * ⟪ξp.val, y.val⟫_ℝ) * attenuatedRaySlice η g₀ g₁ v y) =
        fun _ ↦ (0 : ℂ) := by
      ext y; rw [hslice v hv_norm y.val y.property, mul_zero]
    rw [h0, integral_zero]
  rw [h_zero_lhs, add_sub_cancel_right ξ (η • v)] at hid
  exact hid.symm

/-- For $n \ge 2$ and $R \ge 0$, if $g_0 \in L^1(\mathbb{R}^n; \mathbb{C})$ vanishes outside
$\overline{B(0, R)}$ and has vanishing complex-attenuated ray slices along all unit directions $v$
and $y \in H_v$, then $\widehat{g_0}_{\mathrm{ang}}(\xi) = 0$ for every $\xi \in \mathbb{R}^n$. -/
theorem angularFourierEuclidean_eq_zero_of_attenuatedRaySlice_eq_zero {n : ℕ} (hn : 2 ≤ n)
    {R η : ℝ} (hR : 0 ≤ R) {g₀ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hg₀ : Integrable g₀ volume)
    (hg₀_supp : ∀ x, x ∉ Metric.closedBall 0 R → g₀ x = 0)
    (hslice : ∀ v, ‖v‖ = 1 → ∀ y ∈ orthogonalHyperplane v,
      attenuatedRaySlice η g₀ 0 v y = 0)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    angularFourierEuclidean g₀ ξ = 0 := by
  have h_ext : ∀ ζ : EuclideanSpace ℝ (Fin n), |η| < ‖ζ‖ →
      angularFourierEuclidean g₀ ζ = 0 := fun ζ hζη ↦ by
    obtain ⟨w, hw_norm, hw_orth⟩ := exists_unit_orthogonal_of_two_le hn ζ
    have hpair := attenuated_fourier_pair_eq_zero_of_abs_lt_norm (g₁ := 0) hg₀
      (integrable_zero (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ) volume)
      hslice hζη hw_norm hw_orth
    have hzero_vec : angularVectorFourierEuclidean
        (0 : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ)) ζ = 0 := by
      simp [angularVectorFourierEuclidean_apply]
    rw [hzero_vec] at hpair; simpa using hpair
  let u0 : EuclideanSpace ℝ (Fin n) :=
    if hξ : ξ = 0 then EuclideanSpace.single ⟨0, by omega⟩ 1 else ‖ξ‖⁻¹ • ξ
  have hu0 : ‖u0‖ = 1 := by
    dsimp only [u0]; split_ifs with hξ
    · simp
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hξ)]
  have hξ_eq : ξ = ‖ξ‖ • u0 := by
    dsimp only [u0]; split_ifs with hξ
    · simp [hξ]
    · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hξ), one_smul]
  have hrad_int := integrable_radonTransform u0 hu0 hg₀
  have hrad_supp : ∀ᵐ s ∂volume, s ∉ Set.Icc (-R) R → radonTransform g₀ u0 s = 0 :=
    Eventually.of_forall fun s hs ↦
      radonTransform_eq_zero_of_support_closedBall_of_notMem_Icc hR hg₀_supp u0 hu0 hs
  have hrad_gt : ∀ σ : ℝ, |η| < |σ| →
      angularVectorFourier1D (radonTransform g₀ u0) σ = 0 := fun σ hσ ↦ by
    rw [angularVectorFourier1D_complex_eq, angularFourier1D_radonTransform u0 hu0 hg₀ σ]
    refine h_ext (σ • u0) ?_; rwa [norm_smul, Real.norm_eq_abs, hu0, mul_one]
  have h0_σ := angularVectorFourier1D_eq_zero_of_abs_gt hrad_int hrad_supp hrad_gt ‖ξ‖
  rwa [angularVectorFourier1D_complex_eq, angularFourier1D_radonTransform u0 hu0 hg₀ ‖ξ‖,
    ← hξ_eq] at h0_σ

/-- For $n \ge 2$ and $R \ge 0$, if $g_0 \in L^1(\mathbb{R}^n; \mathbb{C})$ vanishes outside
$\overline{B(0, R)}$ and has vanishing complex-attenuated ray slices along all unit directions $v$
and $y \in H_v$, then $g_0 = 0$ almost everywhere on $\mathbb{R}^n$. -/
theorem ae_eq_zero_of_attenuatedRaySlice_zero_eq_zero {n : ℕ} (hn : 2 ≤ n)
    {R η : ℝ} (hR : 0 ≤ R) {g₀ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hg₀ : Integrable g₀ volume)
    (hg₀_supp : ∀ x, x ∉ Metric.closedBall 0 R → g₀ x = 0)
    (hslice : ∀ v, ‖v‖ = 1 → ∀ y ∈ orthogonalHyperplane v,
      attenuatedRaySlice η g₀ 0 v y = 0) :
    g₀ =ᵐ[volume] 0 :=
  ae_eq_zero_of_integrable_of_angularFourierEuclidean_eq_zero hg₀
    (angularFourierEuclidean_eq_zero_of_attenuatedRaySlice_eq_zero hn hR hg₀ hg₀_supp hslice)

private lemma attenuated_fourier_clm_pm_eq_zero {n : ℕ} {η : ℝ}
    {g₀ : EuclideanSpace ℝ (Fin n) → ℂ}
    {g₁ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ)}
    (hg₀ : Integrable g₀ volume) (hg₁ : Integrable g₁ volume)
    (hslice : ∀ v, ‖v‖ = 1 → ∀ y ∈ orthogonalHyperplane v,
      attenuatedRaySlice η g₀ g₁ v y = 0)
    {ζ w : EuclideanSpace ℝ (Fin n)} (hζη : |η| < ‖ζ‖)
    (hw_norm : ‖w‖ = 1) (hw_orth : ⟪ζ, w⟫_ℝ = 0) :
    angularFourierEuclidean g₀ ζ +
      (-(η / ‖ζ‖ ^ 2 : ℂ) * angularVectorFourierEuclidean g₁ ζ ζ +
        (Real.sqrt (1 - (η / ‖ζ‖) ^ 2) : ℂ) * angularVectorFourierEuclidean g₁ ζ w) = 0 := by
  simpa [map_add, map_neg, map_smul, Complex.real_smul] using
    attenuated_fourier_pair_eq_zero_of_abs_lt_norm hg₀ hg₁ hslice hζη hw_norm hw_orth

/-- Exterior-cone Fourier curl equation ($|\eta| < \|\zeta\|$): if $(g_0, g_1)$ has vanishing
complex-attenuated ray slices along all unit directions $v$ and $y \in H_v$, then for every
$\zeta \in \mathbb{R}^n$ with $|\eta| < \|\zeta\|$ and all $a, b \in \mathbb{R}^n$,
$\langle b, \zeta \rangle \widehat{g_1}_{\mathrm{ang}}(\zeta)(a) =
\langle a, \zeta \rangle \widehat{g_1}_{\mathrm{ang}}(\zeta)(b)$. -/
theorem fourier_ext_curl {n : ℕ} {η : ℝ}
    {g₀ : EuclideanSpace ℝ (Fin n) → ℂ}
    {g₁ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ)}
    (hg₀ : Integrable g₀ volume) (hg₁ : Integrable g₁ volume)
    (hslice : ∀ v, ‖v‖ = 1 → ∀ y ∈ orthogonalHyperplane v,
      attenuatedRaySlice η g₀ g₁ v y = 0)
    {ζ : EuclideanSpace ℝ (Fin n)} (hζη : |η| < ‖ζ‖)
    (a b : EuclideanSpace ℝ (Fin n)) :
    (⟪b, ζ⟫_ℝ : ℂ) * angularVectorFourierEuclidean g₁ ζ a =
      (⟪a, ζ⟫_ℝ : ℂ) * angularVectorFourierEuclidean g₁ ζ b := by
  let u_ab : EuclideanSpace ℝ (Fin n) := ⟪b, ζ⟫_ℝ • a - ⟪a, ζ⟫_ℝ • b
  have hu_orth : ⟪ζ, u_ab⟫_ℝ = 0 := by
    dsimp only [u_ab]
    rw [inner_sub_right, inner_smul_right, inner_smul_right, real_inner_comm ζ a,
      real_inner_comm ζ b]; ring
  have hLu : angularVectorFourierEuclidean g₁ ζ u_ab = 0 := by
    by_cases hu0 : u_ab = 0
    · simp [hu0]
    · let w : EuclideanSpace ℝ (Fin n) := ‖u_ab‖⁻¹ • u_ab
      have hw_norm : ‖w‖ = 1 := by
        dsimp only [w]
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu0)]
      have hw_orth : ⟪ζ, w⟫_ℝ = 0 := by dsimp only [w]; rw [inner_smul_right, hu_orth, mul_zero]
      have hζ_pos : 0 < ‖ζ‖ := (abs_nonneg η).trans_lt hζη
      let α : ℝ := Real.sqrt (1 - (η / ‖ζ‖) ^ 2)
      have hα_pos : 0 < α := Real.sqrt_pos.mpr (by
        have : (η / ‖ζ‖) ^ 2 < 1 := by
          rw [div_pow, div_lt_one (sq_pos_of_pos hζ_pos)]
          exact sq_lt_sq.mpr (by simpa [abs_norm] using hζη)
        linarith)
      have hL_pos := attenuated_fourier_clm_pm_eq_zero hg₀ hg₁ hslice hζη hw_norm hw_orth
      have hL_neg := attenuated_fourier_clm_pm_eq_zero hg₀ hg₁ hslice hζη (w := -w)
        (by simpa using hw_norm) (by simpa using hw_orth)
      rw [map_neg, mul_neg] at hL_neg
      have hsub : (2 * (α : ℂ)) * angularVectorFourierEuclidean g₁ ζ w = 0 := by
        dsimp only [α]; linear_combination hL_pos - hL_neg
      have h0 : angularVectorFourierEuclidean g₁ ζ w = 0 :=
        (mul_eq_zero.mp hsub).resolve_left (mul_ne_zero two_ne_zero (by exact_mod_cast hα_pos.ne'))
      have hscale : u_ab = ‖u_ab‖ • w := by
        dsimp only [w]; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu0), one_smul]
      rw [hscale, map_smul, h0, smul_zero]
  have hexp_u : angularVectorFourierEuclidean g₁ ζ u_ab =
      (⟪b, ζ⟫_ℝ : ℂ) * angularVectorFourierEuclidean g₁ ζ a -
        (⟪a, ζ⟫_ℝ : ℂ) * angularVectorFourierEuclidean g₁ ζ b := by
    simp [u_ab, map_sub, map_smul, Complex.real_smul]
  rw [hexp_u] at hLu; exact sub_eq_zero.mp hLu

/-- Exterior-cone Fourier radial equation ($n \ge 2$, $|\eta| < \|\zeta\|$): if $(g_0, g_1)$ has
vanishing complex-attenuated ray slices along all unit directions $v$ and $y \in H_v$, then for
every $\zeta \in \mathbb{R}^n$ with $|\eta| < \|\zeta\|$ and every $b \in \mathbb{R}^n$,
$\eta\,\widehat{g_1}_{\mathrm{ang}}(\zeta)(b) = \langle \zeta, b \rangle
\widehat{g_0}_{\mathrm{ang}}(\zeta)$. -/
theorem fourier_ext_radial {n : ℕ} (hn : 2 ≤ n) {η : ℝ}
    {g₀ : EuclideanSpace ℝ (Fin n) → ℂ}
    {g₁ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ)}
    (hg₀ : Integrable g₀ volume) (hg₁ : Integrable g₁ volume)
    (hslice : ∀ v, ‖v‖ = 1 → ∀ y ∈ orthogonalHyperplane v,
      attenuatedRaySlice η g₀ g₁ v y = 0)
    {ζ : EuclideanSpace ℝ (Fin n)} (hζη : |η| < ‖ζ‖)
    (b : EuclideanSpace ℝ (Fin n)) :
    (η : ℂ) * angularVectorFourierEuclidean g₁ ζ b =
      (⟪ζ, b⟫_ℝ : ℂ) * angularFourierEuclidean g₀ ζ := by
  have hζ_pos : 0 < ‖ζ‖ := (abs_nonneg η).trans_lt hζη
  obtain ⟨w, hw_norm, hw_orth⟩ := exists_unit_orthogonal_of_two_le hn ζ
  have hL_pos := attenuated_fourier_clm_pm_eq_zero hg₀ hg₁ hslice hζη hw_norm hw_orth
  have hL_neg := attenuated_fourier_clm_pm_eq_zero hg₀ hg₁ hslice hζη (w := -w)
    (by simpa using hw_norm) (by simpa using hw_orth)
  rw [map_neg, mul_neg] at hL_neg
  have hadd : (2 : ℂ) * (angularFourierEuclidean g₀ ζ -
      (η / ‖ζ‖ ^ 2 : ℂ) * angularVectorFourierEuclidean g₁ ζ ζ) = 0 := by
    linear_combination hL_pos + hL_neg
  have hrad0 := (mul_eq_zero.mp hadd).resolve_left two_ne_zero
  have hζ2_ne : (‖ζ‖ ^ 2 : ℂ) ≠ 0 := by exact_mod_cast (sq_pos_of_pos hζ_pos).ne'
  have hLζ : (η : ℂ) * angularVectorFourierEuclidean g₁ ζ ζ =
      (‖ζ‖ ^ 2 : ℂ) * angularFourierEuclidean g₀ ζ := by
    have hmul0 := congr_arg ((‖ζ‖ ^ 2 : ℂ) * ·) hrad0
    have hζ_ne : (‖ζ‖ : ℂ) ≠ 0 := by exact_mod_cast hζ_pos.ne'
    have hdiv : (‖ζ‖ ^ 2 : ℂ) * ((η / ‖ζ‖ ^ 2 : ℂ) * angularVectorFourierEuclidean g₁ ζ ζ) =
        (η : ℂ) * angularVectorFourierEuclidean g₁ ζ ζ := by field_simp [hζ_ne]
    rw [mul_sub, mul_zero, hdiv] at hmul0; linear_combination -hmul0
  have hc_b := fourier_ext_curl hg₀ hg₁ hslice hζη ζ b
  rw [real_inner_self_eq_norm_sq] at hc_b
  have hc_b' : (‖ζ‖ ^ 2 : ℂ) * angularVectorFourierEuclidean g₁ ζ b =
      (⟪b, ζ⟫_ℝ : ℂ) * angularVectorFourierEuclidean g₁ ζ ζ := by
    push_cast at hc_b; exact hc_b.symm
  have h1 : (‖ζ‖ ^ 2 : ℂ) * ((η : ℂ) * angularVectorFourierEuclidean g₁ ζ b -
      (⟪ζ, b⟫_ℝ : ℂ) * angularFourierEuclidean g₀ ζ) = 0 := by
    calc
      (‖ζ‖ ^ 2 : ℂ) * ((η : ℂ) * angularVectorFourierEuclidean g₁ ζ b -
          (⟪ζ, b⟫_ℝ : ℂ) * angularFourierEuclidean g₀ ζ)
        = (η : ℂ) * ((‖ζ‖ ^ 2 : ℂ) * angularVectorFourierEuclidean g₁ ζ b) -
            (⟪ζ, b⟫_ℝ : ℂ) * ((‖ζ‖ ^ 2 : ℂ) * angularFourierEuclidean g₀ ζ) := by ring
      _ = (⟪b, ζ⟫_ℝ : ℂ) * ((η : ℂ) * angularVectorFourierEuclidean g₁ ζ ζ) -
            (⟪ζ, b⟫_ℝ : ℂ) * ((‖ζ‖ ^ 2 : ℂ) * angularFourierEuclidean g₀ ζ) := by rw [hc_b']; ring
      _ = 0 := by rw [hLζ, real_inner_comm b ζ]; ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hζ2_ne)

end ExteriorConeAndDegZero

section CompactSupportCurlRadial

open Real Filter InnerProductSpace
open scoped FourierTransform Topology ContDiff

private lemma contDiff_fourier_of_ae_support_Icc {a b : ℝ} {g : ℝ → ℂ}
    (hg : Integrable g volume) (hsupp : ∀ᵐ t ∂volume, t ∉ Set.Icc a b → g t = 0) :
    ContDiff ℝ ∞ (𝓕 g) := by
  let R : ℝ := max |a| |b|
  refine Real.contDiff_fourier (N := (⊤ : ℕ∞)) fun k _ ↦ ?_
  refine (hg.norm.const_mul (R ^ k)).mono'
    (((continuous_norm.pow k).aestronglyMeasurable).mul hg.norm.aestronglyMeasurable) ?_
  filter_upwards [hsupp] with t ht_supp
  by_cases ht : t ∈ Set.Icc a b
  · have habs : |t| ≤ R := abs_le.mpr ⟨by
      have := le_abs_self (-a); rw [abs_neg] at this; linarith [ht.1, le_max_left |a| |b|],
      ht.2.trans ((le_abs_self b).trans (le_max_right |a| |b|))⟩
    rw [norm_mul, Real.norm_of_nonneg (norm_nonneg _), norm_pow,
      Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg t) habs k) (norm_nonneg _)
  · rw [ht_supp ht, norm_zero, mul_zero, norm_zero]; positivity

private lemma angularVectorFourier1D_radonTransform_linear_comb {n : ℕ}
    {g₀ : EuclideanSpace ℝ (Fin n) → ℂ}
    {g₁ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ)}
    (hg₀ : Integrable g₀ volume) (hg₁ : Integrable g₁ volume)
    {u0 : EuclideanSpace ℝ (Fin n)} (hu0 : ‖u0‖ = 1)
    (c₁ c₂ c₃ : ℂ) (w₁ w₂ : EuclideanSpace ℝ (Fin n)) (σ : ℝ) :
    angularVectorFourier1D (radonTransform
      (fun x ↦ c₁ * g₁ x w₁ + c₂ * g₁ x w₂ + c₃ * g₀ x) u0) σ =
      c₁ * angularVectorFourierEuclidean g₁ (σ • u0) w₁ +
        c₂ * angularVectorFourierEuclidean g₁ (σ • u0) w₂ +
        c₃ * angularFourierEuclidean g₀ (σ • u0) := by
  have hg1_w₁ : Integrable (fun x ↦ g₁ x w₁) volume :=
    (ContinuousLinearMap.apply ℝ ℂ w₁).integrable_comp hg₁
  have hg1_w₂ : Integrable (fun x ↦ g₁ x w₂) volume :=
    (ContinuousLinearMap.apply ℝ ℂ w₂).integrable_comp hg₁
  have hg_int : Integrable (fun x ↦ c₁ * g₁ x w₁ + c₂ * g₁ x w₂ + c₃ * g₀ x) volume :=
    ((hg1_w₁.const_mul c₁).add (hg1_w₂.const_mul c₂)).add (hg₀.const_mul c₃)
  rw [angularVectorFourier1D_complex_eq, angularFourier1D_radonTransform u0 hu0 hg_int σ,
    angularVectorFourierEuclidean_clm_apply hg₁ (σ • u0) w₁,
    angularVectorFourierEuclidean_clm_apply hg₁ (σ • u0) w₂,
    angularFourierEuclidean_apply, angularFourierEuclidean_apply,
    angularFourierEuclidean_apply, angularFourierEuclidean_apply]
  have i1 : Integrable (fun x ↦ c₁ * (g₁ x w₁ * Complex.exp (-Complex.I * ⟪x, σ • u0⟫_ℝ)))
      volume := (integrable_mul_exp_neg_I_inner hg1_w₁ (σ • u0)).const_mul c₁
  have i2 : Integrable (fun x ↦ c₂ * (g₁ x w₂ * Complex.exp (-Complex.I * ⟪x, σ • u0⟫_ℝ)))
      volume := (integrable_mul_exp_neg_I_inner hg1_w₂ (σ • u0)).const_mul c₂
  have i3 : Integrable (fun x ↦ c₃ * (g₀ x * Complex.exp (-Complex.I * ⟪x, σ • u0⟫_ℝ)))
      volume := (integrable_mul_exp_neg_I_inner hg₀ (σ • u0)).const_mul c₃
  have i12 : Integrable (fun x ↦ c₁ * (g₁ x w₁ * Complex.exp (-Complex.I * ⟪x, σ • u0⟫_ℝ)) +
      c₂ * (g₁ x w₂ * Complex.exp (-Complex.I * ⟪x, σ • u0⟫_ℝ))) volume := i1.add i2
  have heq_fn : (fun x ↦ (c₁ * g₁ x w₁ + c₂ * g₁ x w₂ + c₃ * g₀ x) *
        Complex.exp (-Complex.I * ⟪x, σ • u0⟫_ℝ)) =
      fun x ↦ (c₁ * (g₁ x w₁ * Complex.exp (-Complex.I * ⟪x, σ • u0⟫_ℝ)) +
        c₂ * (g₁ x w₂ * Complex.exp (-Complex.I * ⟪x, σ • u0⟫_ℝ))) +
        c₃ * (g₀ x * Complex.exp (-Complex.I * ⟪x, σ • u0⟫_ℝ)) := by ext x; ring
  rw [heq_fn, integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
    integral_const_mul]

/-- All-frequency Fourier curl equation ($R \ge 0$): if $g_0 \in L^1(\mathbb{R}^n; \mathbb{C})$,
$g_1 \in L^1(\mathbb{R}^n; \mathcal{L}(\mathbb{R}^n, \mathbb{C}))$ vanishes outside
$\overline{B(0, R)}$, and $(g_0, g_1)$ has vanishing complex-attenuated ray slices along all unit
directions $v$ and $y \in H_v$, then for all $\xi, y, z \in \mathbb{R}^n$,
$\langle z, \xi \rangle \widehat{g_1}_{\mathrm{ang}}(\xi)(y) =
\langle y, \xi \rangle \widehat{g_1}_{\mathrm{ang}}(\xi)(z)$. -/
theorem fourier_curl_of_attenuatedRaySlice_eq_zero {n : ℕ} {R η : ℝ} (hR : 0 ≤ R)
    {g₀ : EuclideanSpace ℝ (Fin n) → ℂ}
    {g₁ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ)}
    (hg₀ : Integrable g₀ volume) (hg₁ : Integrable g₁ volume)
    (hg₁_supp : ∀ x, x ∉ Metric.closedBall 0 R → g₁ x = 0)
    (hslice : ∀ v, ‖v‖ = 1 → ∀ y ∈ orthogonalHyperplane v,
      attenuatedRaySlice η g₀ g₁ v y = 0)
    (ξ y z : EuclideanSpace ℝ (Fin n)) :
    (⟪z, ξ⟫_ℝ : ℂ) * angularVectorFourierEuclidean g₁ ξ y =
      (⟪y, ξ⟫_ℝ : ℂ) * angularVectorFourierEuclidean g₁ ξ z := by
  by_cases hξ0 : ξ = 0
  · simp [hξ0]
  set u0 : EuclideanSpace ℝ (Fin n) := ‖ξ‖⁻¹ • ξ with hu0_def
  have hu0 : ‖u0‖ = 1 := by
    rw [hu0_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hξ0)]
  have hξ_eq : ξ = ‖ξ‖ • u0 := by
    rw [hu0_def, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hξ0), one_smul]
  let h_c := fun x : EuclideanSpace ℝ (Fin n) ↦
    (⟪z, u0⟫_ℝ : ℂ) * g₁ x y + (-(⟪y, u0⟫_ℝ : ℂ)) * g₁ x z + (0 : ℂ) * g₀ x
  have hc_int : Integrable h_c volume :=
    ((((ContinuousLinearMap.apply ℝ ℂ y).integrable_comp hg₁).const_mul _).add
      (((ContinuousLinearMap.apply ℝ ℂ z).integrable_comp hg₁).const_mul _)).add (hg₀.const_mul _)
  have hrad_int := integrable_radonTransform u0 hu0 hc_int
  have hrad_supp : ∀ᵐ s ∂volume, s ∉ Set.Icc (-R) R → radonTransform h_c u0 s = 0 :=
    Eventually.of_forall fun s hs ↦
      radonTransform_eq_zero_of_support_closedBall_of_notMem_Icc hR
        (fun x hx ↦ by simp [h_c, hg₁_supp x hx]) u0 hu0 hs
  have hzero_ioo : ∀ σ ∈ Set.Ioo (|η| + 1) (|η| + 2),
      angularVectorFourier1D (radonTransform h_c u0) σ = 0 := fun σ hσ ↦ by
    have hσ_pos : 0 < σ := by linarith [abs_nonneg η, hσ.1]
    have hσ_gt : |η| < ‖σ • u0‖ := by
      rw [norm_smul, Real.norm_eq_abs, hu0, mul_one, abs_of_pos hσ_pos]; linarith [hσ.1]
    have hc_ext := fourier_ext_curl hg₀ hg₁ hslice hσ_gt y z
    have hzu : ⟪z, σ • u0⟫_ℝ = σ * ⟪z, u0⟫_ℝ := inner_smul_right _ _ _
    have hyu : ⟪y, σ • u0⟫_ℝ = σ * ⟪y, u0⟫_ℝ := inner_smul_right _ _ _
    rw [hzu, hyu] at hc_ext
    have hmul : (σ : ℂ) * ((⟪z, u0⟫_ℝ : ℂ) * angularVectorFourierEuclidean g₁ (σ • u0) y -
        (⟪y, u0⟫_ℝ : ℂ) * angularVectorFourierEuclidean g₁ (σ • u0) z) = 0 := by
      push_cast at hc_ext; linear_combination hc_ext
    have hdiff := (mul_eq_zero.mp hmul).resolve_left (by exact_mod_cast hσ_pos.ne')
    dsimp only [h_c]
    rw [angularVectorFourier1D_radonTransform_linear_comb hg₀ hg₁ hu0]
    linear_combination hdiff
  have h_at := angularVectorFourier1D_eq_zero_of_eqOn_Ioo hrad_int hrad_supp (by linarith)
    hzero_ioo ‖ξ‖
  dsimp only [h_c] at h_at
  rw [angularVectorFourier1D_radonTransform_linear_comb hg₀ hg₁ hu0, ← hξ_eq] at h_at
  have hmul := congr_arg ((‖ξ‖ : ℂ) * ·) h_at
  have hzx : ⟪z, ξ⟫_ℝ = ‖ξ‖ * ⟪z, u0⟫_ℝ := by conv_lhs => rw [hξ_eq]; exact inner_smul_right _ _ _
  have hyx : ⟪y, ξ⟫_ℝ = ‖ξ‖ * ⟪y, u0⟫_ℝ := by conv_lhs => rw [hξ_eq]; exact inner_smul_right _ _ _
  rw [hzx, hyx]; push_cast; linear_combination hmul

/-- All-frequency Fourier radial equation ($n \ge 2$, $R \ge 0$): if $g_0 \in L^1(\mathbb{R}^n;
\mathbb{C})$ and $g_1 \in L^1(\mathbb{R}^n; \mathcal{L}(\mathbb{R}^n, \mathbb{C}))$ vanish outside
$\overline{B(0, R)}$ and have vanishing complex-attenuated ray slices along all unit directions $v$
and $y \in H_v$, then for all $\xi, z \in \mathbb{R}^n$,
$\eta\,\widehat{g_1}_{\mathrm{ang}}(\xi)(z) = \langle \xi, z \rangle
\widehat{g_0}_{\mathrm{ang}}(\xi)$. -/
theorem fourier_radial_of_attenuatedRaySlice_eq_zero {n : ℕ} (hn : 2 ≤ n) {R η : ℝ} (hR : 0 ≤ R)
    {g₀ : EuclideanSpace ℝ (Fin n) → ℂ}
    {g₁ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ)}
    (hg₀ : Integrable g₀ volume) (hg₁ : Integrable g₁ volume)
    (hg₀_supp : ∀ x, x ∉ Metric.closedBall 0 R → g₀ x = 0)
    (hg₁_supp : ∀ x, x ∉ Metric.closedBall 0 R → g₁ x = 0)
    (hslice : ∀ v, ‖v‖ = 1 → ∀ y ∈ orthogonalHyperplane v,
      attenuatedRaySlice η g₀ g₁ v y = 0)
    (ξ z : EuclideanSpace ℝ (Fin n)) :
    (η : ℂ) * angularVectorFourierEuclidean g₁ ξ z =
      (⟪ξ, z⟫_ℝ : ℂ) * angularFourierEuclidean g₀ ξ := by
  let u0 : EuclideanSpace ℝ (Fin n) :=
    if hξ : ξ = 0 then EuclideanSpace.single ⟨0, by omega⟩ 1 else ‖ξ‖⁻¹ • ξ
  have hu0 : ‖u0‖ = 1 := by
    dsimp only [u0]; split_ifs with hξ
    · simp
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hξ)]
  have hξ_eq : ξ = ‖ξ‖ • u0 := by
    dsimp only [u0]; split_ifs with hξ
    · simp [hξ]
    · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hξ), one_smul]
  let σ₀ : ℝ := |η| + 3 / 2
  let hA_fn := fun x : EuclideanSpace ℝ (Fin n) ↦
    (η : ℂ) * g₁ x z + (0 : ℂ) * g₁ x z + (-(σ₀ * ⟪u0, z⟫_ℝ : ℂ)) * g₀ x
  let hB_fn := fun x : EuclideanSpace ℝ (Fin n) ↦
    (0 : ℂ) * g₁ x z + (0 : ℂ) * g₁ x z + (⟪u0, z⟫_ℝ : ℂ) * g₀ x
  have hg1z : Integrable (fun x ↦ g₁ x z) volume :=
    (ContinuousLinearMap.apply ℝ ℂ z).integrable_comp hg₁
  have hA_int := integrable_radonTransform (f := hA_fn) u0 hu0
    (((hg1z.const_mul _).add (hg1z.const_mul _)).add (hg₀.const_mul _))
  have hB_int := integrable_radonTransform (f := hB_fn) u0 hu0
    (((hg1z.const_mul _).add (hg1z.const_mul _)).add (hg₀.const_mul _))
  have hA_supp : ∀ᵐ s ∂volume, s ∉ Set.Icc (-R) R → radonTransform hA_fn u0 s = 0 :=
    Eventually.of_forall fun s hs ↦
      radonTransform_eq_zero_of_support_closedBall_of_notMem_Icc hR
        (fun x hx ↦ by dsimp only [hA_fn]; rw [hg₀_supp x hx, hg₁_supp x hx]; simp) u0 hu0 hs
  have hB_supp : ∀ᵐ s ∂volume, s ∉ Set.Icc (-R) R → radonTransform hB_fn u0 s = 0 :=
    Eventually.of_forall fun s hs ↦
      radonTransform_eq_zero_of_support_closedBall_of_notMem_Icc hR
        (fun x hx ↦ by dsimp only [hB_fn]; rw [hg₀_supp x hx]; simp) u0 hu0 hs
  set GA := angularVectorFourier1D (radonTransform hA_fn u0)
  set GB := angularVectorFourier1D (radonTransform hB_fn u0)
  have hGB_smooth : ContDiff ℝ ∞ GB := by
    have hfun : GB = fun σ : ℝ ↦ 𝓕 (radonTransform hB_fn u0) (σ / (2 * π)) :=
      funext (angularVectorFourier1D_eq_fourier _)
    rw [hfun]
    exact (contDiff_fourier_of_ae_support_Icc hB_int hB_supp).comp
      (contDiff_id.div_const (2 * π))
  have h_loc : GA =ᶠ[𝓝 σ₀] fun σ : ℝ ↦ ((σ - σ₀ : ℝ) : ℂ) * GB σ := by
    refine Filter.eventually_of_mem (Ioo_mem_nhds (a := |η| + 1) (b := |η| + 2)
      (by dsimp [σ₀]; linarith) (by dsimp [σ₀]; linarith)) fun σ hσ ↦ ?_
    have hσ_pos : 0 < σ := by linarith [abs_nonneg η, hσ.1]
    have hσ_gt : |η| < ‖σ • u0‖ := by
      rw [norm_smul, Real.norm_eq_abs, hu0, mul_one, abs_of_pos hσ_pos]; linarith [hσ.1]
    have hr_ext := fourier_ext_radial hn hg₀ hg₁ hslice hσ_gt z
    rw [inner_smul_left, RCLike.conj_to_real] at hr_ext
    dsimp only [GA, GB, hA_fn, hB_fn]
    rw [angularVectorFourier1D_radonTransform_linear_comb hg₀ hg₁ hu0,
      angularVectorFourier1D_radonTransform_linear_comb hg₀ hg₁ hu0]
    push_cast at hr_ext ⊢; linear_combination hr_ext
  have h_leib_lin : ∀ m : ℕ, ∀ σ : ℝ,
      iteratedDeriv m (fun x : ℝ ↦ ((x - σ₀ : ℝ) : ℂ) * GB x) σ =
        ((σ - σ₀ : ℝ) : ℂ) * iteratedDeriv m GB σ +
          (m : ℂ) * iteratedDeriv (m - 1) GB σ := by
    intro m; induction m with
    | zero => intro σ; simp
    | succ k ih =>
      intro σ; rw [iteratedDeriv_succ, funext ih]
      have hd1 : HasDerivAt (fun x : ℝ ↦ ((x - σ₀ : ℝ) : ℂ)) 1 σ := by
        simpa using ((hasDerivAt_id σ).sub_const σ₀).ofReal_comp
      have hd2 : HasDerivAt (iteratedDeriv k GB) (deriv (iteratedDeriv k GB) σ) σ :=
        ((hGB_smooth.of_le (by exact_mod_cast le_top)).differentiable_iteratedDeriv' k σ).hasDerivAt
      have hd_c : HasDerivAt (fun x : ℝ ↦ (k : ℂ) * iteratedDeriv (k - 1) GB x)
          ((k : ℂ) * deriv (iteratedDeriv (k - 1) GB) σ) σ := by
        by_cases hk : k = 0
        · subst hk; simp only [Nat.cast_zero, zero_mul]; exact hasDerivAt_const σ 0
        · exact (((hGB_smooth.of_le (by simp)).differentiable_iteratedDeriv'
            (k - 1) σ).hasDerivAt).const_mul (k : ℂ)
      have hd_sum : HasDerivAt (fun x : ℝ ↦ ((x - σ₀ : ℝ) : ℂ) * iteratedDeriv k GB x +
          (k : ℂ) * iteratedDeriv (k - 1) GB x) (((1 : ℂ) * iteratedDeriv k GB σ +
          ((σ - σ₀ : ℝ) : ℂ) * deriv (iteratedDeriv k GB) σ) +
          (k : ℂ) * deriv (iteratedDeriv (k - 1) GB) σ) σ := (hd1.mul hd2).add hd_c
      rw [hd_sum.deriv, ← iteratedDeriv_succ]
      by_cases hk : k = 0
      · subst hk; simp; ring
      · have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)).symm
        have hdk : deriv (iteratedDeriv (k - 1) GB) σ = iteratedDeriv k GB σ := by
          conv_rhs => rw [hk1, iteratedDeriv_succ]
        rw [hdk]; push_cast; ring
  have hGA0 : GA σ₀ = 0 := by simpa using h_loc.iteratedDeriv_eq 0
  have h_sumA : HasSum (fun k : ℕ ↦
      (((‖ξ‖ - σ₀) ^ k / (k.factorial : ℝ)) • iteratedDeriv k GA σ₀)) (GA ‖ξ‖) :=
    hasSum_taylor_angularVectorFourier1D_of_ae_support_Icc hA_int hA_supp ‖ξ‖ σ₀
  have h_sumB : HasSum (fun k : ℕ ↦
      (((‖ξ‖ - σ₀) ^ k / (k.factorial : ℝ)) • iteratedDeriv k GB σ₀)) (GB ‖ξ‖) :=
    hasSum_taylor_angularVectorFourier1D_of_ae_support_Icc hB_int hB_supp ‖ξ‖ σ₀
  have h_shiftA := (hasSum_nat_add_iff' 1).mpr h_sumA
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    one_smul, iteratedDeriv_zero, hGA0, sub_zero] at h_shiftA
  have h_terms_eq : (fun k : ℕ ↦
        (((‖ξ‖ - σ₀) ^ (k + 1) / ((k + 1).factorial : ℝ)) •
          iteratedDeriv (k + 1) GA σ₀)) =
      fun k : ℕ ↦ ((‖ξ‖ - σ₀ : ℝ) : ℂ) *
        (((‖ξ‖ - σ₀) ^ k / (k.factorial : ℝ)) • iteratedDeriv k GB σ₀) := by
    ext k
    rw [h_loc.iteratedDeriv_eq (k + 1), h_leib_lin (k + 1) σ₀]
    simp only [sub_self, Complex.ofReal_zero, zero_mul, zero_add, Nat.add_sub_cancel,
      ← Complex.coe_smul, smul_eq_mul, Nat.factorial_succ]
    have hk1_ne : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    push_cast; field_simp [hk1_ne]; ring
  rw [h_terms_eq] at h_shiftA
  have h_eq_val : GA ‖ξ‖ = ((‖ξ‖ - σ₀ : ℝ) : ℂ) * GB ‖ξ‖ :=
    h_shiftA.unique (h_sumB.mul_left ((‖ξ‖ - σ₀ : ℝ) : ℂ))
  dsimp only [GA, GB, hA_fn, hB_fn] at h_eq_val
  rw [angularVectorFourier1D_radonTransform_linear_comb hg₀ hg₁ hu0,
    angularVectorFourier1D_radonTransform_linear_comb hg₀ hg₁ hu0, ← hξ_eq] at h_eq_val
  rw [hξ_eq, inner_smul_left, RCLike.conj_to_real, ← hξ_eq]
  push_cast at h_eq_val ⊢; linear_combination h_eq_val

end CompactSupportCurlRadial

section FourierShiftSegment

open Filter InnerProductSpace

/-- Fundamental exponential segment multiplier identity: for every $\theta \in \mathbb{R}$,
$i \theta \int_0^1 e^{i t \theta}\,dt = e^{i \theta} - 1$. -/
theorem theta_mul_integral_exp (θ : ℝ) :
    Complex.I * (θ : ℂ) * (∫ t in (0 : ℝ)..1, Complex.exp (Complex.I * t * θ)) =
      Complex.exp (Complex.I * θ) - 1 := by
  let F : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (t : ℂ) * θ)
  let F' : ℝ → ℂ := fun t ↦ Complex.I * (θ : ℂ) * Complex.exp (Complex.I * (t : ℂ) * θ)
  have hF_cont : Continuous F := by fun_prop
  have hF'_cont : Continuous F' := by fun_prop
  have hd : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (F' t) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ) * θ) (Complex.I * θ) t := by
      convert (((hasDerivAt_id t).ofReal_comp.mul_const (θ : ℂ)).const_mul Complex.I) using 1
      · ext s; simp [id]; ring
      · simp
    convert h1.cexp using 1; dsimp only [F']; ring
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    hF_cont.continuousOn hd (hF'_cont.intervalIntegrable 0 1)
  rw [← intervalIntegral.integral_const_mul]
  convert hint using 1; dsimp only [F]; simp

/-- Translation invariance of integrability on $\mathbb{R}^n$: if $g \in L^1(\mathbb{R}^n;
\mathbb{C})$, then $x \mapsto g(x + z)$ belongs to $L^1(\mathbb{R}^n; \mathbb{C})$. -/
theorem integrable_add_right_euclidean {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℂ}
    (hg : Integrable g volume) (z : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun x ↦ g (x + z)) volume :=
  ((measurePreserving_add_right volume z).integrable_comp_emb
    (Homeomorph.addRight z).measurableEmbedding).mpr hg

/-- Spatial translation modulation formula for `angularFourierEuclidean`:
$\mathcal{F}_{\mathrm{ang}}[g(\cdot + z)](\xi) = e^{i \langle z, \xi \rangle}
\widehat{g}_{\mathrm{ang}}(\xi)$. -/
theorem angularFourierEuclidean_add_right {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℂ)
    (z ξ : EuclideanSpace ℝ (Fin n)) :
    angularFourierEuclidean (fun x ↦ g (x + z)) ξ =
      Complex.exp (Complex.I * ⟪z, ξ⟫_ℝ) * angularFourierEuclidean g ξ := by
  rw [angularFourierEuclidean_apply, angularFourierEuclidean_apply, ← integral_const_mul]
  have htr := integral_add_right_eq_self (μ := volume)
    (fun y : EuclideanSpace ℝ (Fin n) ↦ g y * Complex.exp (-Complex.I * ⟪y - z, ξ⟫_ℝ)) z
  have hlhs : (∫ x, g (x + z) * Complex.exp (-Complex.I * ⟪x, ξ⟫_ℝ)) =
      ∫ x, g (x + z) * Complex.exp (-Complex.I * ⟪x + z - z, ξ⟫_ℝ) := by
    simp [add_sub_cancel_right]
  rw [hlhs, htr]; congr 1 with y
  have hexp : Complex.exp (-Complex.I * ⟪y - z, ξ⟫_ℝ) =
      Complex.exp (Complex.I * ⟪z, ξ⟫_ℝ) * Complex.exp (-Complex.I * ⟪y, ξ⟫_ℝ) := by
    rw [← Complex.exp_add, inner_sub_left]; congr 1; push_cast; ring
  rw [hexp]; ring

private lemma integrable_prod_segment_closedBall {n : ℕ} {R : ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg : Integrable g volume)
    (hg_supp : ∀ x, x ∉ Metric.closedBall 0 R → g x = 0)
    (hg_bdd : ∃ M, ∀ x, ‖g x‖ ≤ M)
    (z ζ : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      g (p.1 + p.2 • z) * Complex.exp (-Complex.I * ⟪p.1, ζ⟫_ℝ))
      (volume.prod (volume.restrict (Set.Ioc 0 1))) := by
  let μt : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  have : IsFiniteMeasure μt := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  obtain ⟨M, hM⟩ := hg_bdd
  let Rb : ℝ := max R 0 + ‖z‖
  have h_dom : Integrable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      Set.indicator (Metric.closedBall 0 Rb) (fun _ ↦ max M 0) p.1) (volume.prod μt) :=
    ((integrableOn_const
      (hs := (isCompact_closedBall 0 Rb).measure_lt_top.ne)).integrable_indicator
      measurableSet_closedBall).comp_fst μt
  have h_qmp : QuasiMeasurePreserving
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ p.1 + p.2 • z) (volume.prod μt) volume := by
    refine ⟨(measurable_fst.add (measurable_snd.smul_const z)).aemeasurable,
      Measure.AbsolutelyContinuous.mk fun S hS hS0 ↦ ?_⟩
    let addFn : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) :=
      fun p ↦ p.1 + p.2 • z
    have h_add_meas : Measurable addFn := measurable_fst.add (measurable_snd.smul_const z)
    have h_pre_meas : MeasurableSet (addFn ⁻¹' S) := hS.preimage h_add_meas
    rw [Measure.map_apply h_add_meas hS, ← Measure.prod_swap,
      Measure.map_apply measurable_swap h_pre_meas,
      Measure.prod_apply (h_pre_meas.preimage measurable_swap)]
    have hslice0 : ∀ t : ℝ,
        volume (Prod.mk t ⁻¹' (Prod.swap ⁻¹' (addFn ⁻¹' S))) = 0 := fun t ↦ by
      rw [← Set.preimage_comp, ← Set.preimage_comp]
      dsimp only [addFn, Prod.swap, Function.comp_def]
      rw [(measurePreserving_add_right volume (t • z)).measure_preimage hS.nullMeasurableSet]
      exact hS0
    simp_rw [hslice0, lintegral_zero]
  have h_ph : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
      Complex.exp (-Complex.I * ⟪x, ζ⟫_ℝ)) := by fun_prop
  refine h_dom.mono'
    ((hg.aestronglyMeasurable.comp_quasiMeasurePreserving h_qmp).mul
      (h_ph.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)) ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)]
    with p hp2
  by_cases hp1 : p.1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) Rb
  · rw [Set.indicator_of_mem hp1, norm_mul, norm_exp_neg_I_inner_eq_one, mul_one]
    exact (hM _).trans (le_max_left M 0)
  · have hout : p.1 + p.2 • z ∉ Metric.closedBall 0 R := fun hin ↦ hp1 <| by
      rw [Metric.mem_closedBall, dist_zero_right] at hin ⊢
      have htri : ‖p.1‖ ≤ ‖p.1 + p.2 • z‖ + ‖p.2 • z‖ := by
        simpa using norm_sub_le (p.1 + p.2 • z) (p.2 • z)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp2.1] at htri
      have htz : p.2 * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hp2.2 (norm_nonneg z)
      linarith [le_max_left R 0]
    rw [Set.indicator_of_notMem hp1, hg_supp _ hout, zero_mul, norm_zero]

/-- If $g \in L^1(\mathbb{R}^n; \mathbb{C})$ is bounded and vanishes outside $\overline{B(0, R)}$,
then for every $z \in \mathbb{R}^n$ the segment average $x \mapsto \int_0^1 g(x + t z)\,dt$ belongs
to $L^1(\mathbb{R}^n; \mathbb{C})$. -/
theorem integrable_segment_integral_of_support_closedBall {n : ℕ} {R : ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg : Integrable g volume)
    (hg_supp : ∀ x, x ∉ Metric.closedBall 0 R → g x = 0)
    (hg_bdd : ∃ M, ∀ x, ‖g x‖ ≤ M) (z : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun x ↦ ∫ t in (0 : ℝ)..1, g (x + t • z)) volume := by
  refine (integrable_prod_segment_closedBall hg hg_supp hg_bdd z 0).integral_prod_left.congr
    (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [intervalIntegral.integral_of_le zero_le_one]
  exact setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by simp

/-- Fourier multiplier identity for $[0, 1]$-segment averages of bounded compactly supported
$g \in L^1(\mathbb{R}^n; \mathbb{C})$:
$\mathcal{F}_{\mathrm{ang}}\bigl[\int_0^1 g(\cdot + t z)\,dt\bigr](\xi) =
\bigl(\int_0^1 e^{i t \langle z, \xi \rangle}\,dt\bigr) \widehat{g}_{\mathrm{ang}}(\xi)$. -/
theorem angularFourierEuclidean_segment_integral_of_support_closedBall {n : ℕ} {R : ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg : Integrable g volume)
    (hg_supp : ∀ x, x ∉ Metric.closedBall 0 R → g x = 0)
    (hg_bdd : ∃ M, ∀ x, ‖g x‖ ≤ M) (z ξ : EuclideanSpace ℝ (Fin n)) :
    angularFourierEuclidean (fun x ↦ ∫ t in (0 : ℝ)..1, g (x + t • z)) ξ =
      (∫ t in (0 : ℝ)..1, Complex.exp (Complex.I * t * ⟪z, ξ⟫_ℝ)) *
        angularFourierEuclidean g ξ := by
  let μt : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  have hjoint := integrable_prod_segment_closedBall hg hg_supp hg_bdd z ξ
  rw [angularFourierEuclidean_apply]
  have h_lhs : (∫ x, (∫ t in (0 : ℝ)..1, g (x + t • z)) *
        Complex.exp (-Complex.I * ⟪x, ξ⟫_ℝ)) =
      ∫ x, ∫ t, g (x + t • z) * Complex.exp (-Complex.I * ⟪x, ξ⟫_ℝ) ∂μt := by
    congr 1 with x; rw [intervalIntegral.integral_of_le zero_le_one, ← integral_mul_const]
  rw [h_lhs, ← integral_prod _ hjoint, integral_prod_symm _ hjoint,
    intervalIntegral.integral_of_le zero_le_one, ← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
  rw [← angularFourierEuclidean_apply (fun x ↦ g (x + t • z)) ξ,
    angularFourierEuclidean_add_right g (t • z) ξ, inner_smul_left, RCLike.conj_to_real]
  congr 1; congr 1; push_cast; ring

end FourierShiftSegment

end MeasureTheory
