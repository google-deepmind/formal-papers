module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Fourier.FourierTransform

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.Inversion

/-!
# One-Dimensional Angular Paley–Wiener Taylor Expansion and Banach $L^1$ Fourier Uniqueness

This module develops the one-dimensional angular-frequency Fourier transform
`MeasureTheory.angularVectorFourier1D` for functions taking values in a complex normed space $E$,
establishes Banach-valued $L^1(V; E)$ Bochner Fourier uniqueness on finite-dimensional real inner
product spaces (bridging `Continuous.eq_zero_of_fourier_eq_zero`), and proves one-dimensional
compact-support Paley–Wiener analyticity: every integrable function $g \colon \mathbb{R} \to E$
vanishing almost everywhere outside a bounded closed interval $[a, b]$ has a smooth
angular-frequency Fourier transform whose Taylor series around every frequency $\eta_0 \in
\mathbb{R}$ converges globally on $\mathbb{R}$, yielding jet uniqueness, open-interval uniqueness,
and exterior-ray uniqueness.

## Main declarations

- `MeasureTheory.angularVectorFourier1D`: Banach-valued one-dimensional angular-frequency Fourier
  transform $\mathcal{F}_t g(\eta) = \int_{\mathbb{R}} e^{-i \eta t} g(t)\,dt$.
- `MeasureTheory.angularVectorFourier1D_complex_eq_integral`,
  `MeasureTheory.angularVectorFourier1D_eq_fourier`,
  `MeasureTheory.fourier_eq_angularVectorFourier1D`: scalar complex integral representation and
  unitary $2\pi$-rescaling bridge.
- `MeasureTheory.ae_eq_zero_of_integrable_of_fourier_eq_zero`,
  `MeasureTheory.ae_eq_zero_of_integrable_of_angularVectorFourier1D_eq_zero`,
  `MeasureTheory.eq_zero_of_continuous_of_integrable_of_angularVectorFourier1D_eq_zero`:
  Banach-valued $L^1$ Bochner Fourier uniqueness on finite-dimensional inner product spaces and on
  $\mathbb{R}$.
- `MeasureTheory.hasDerivAt_angularVectorFourier1D_of_ae_support_Icc`,
  `MeasureTheory.iteratedDeriv_angularVectorFourier1D_of_ae_support_Icc`,
  `MeasureTheory.hasSum_taylor_angularVectorFourier1D_of_ae_support_Icc`: first and iterated
  moment derivatives and global Taylor series expansion for compactly supported $L^1(\mathbb{R}; E)$
  profiles.
- `MeasureTheory.angularVectorFourier1D_eq_zero_of_iteratedDeriv_eq_zero`,
  `MeasureTheory.angularVectorFourier1D_eq_zero_of_iteratedDeriv_zero_eq_zero`,
  `MeasureTheory.ae_eq_zero_of_iteratedDeriv_angularVectorFourier1D_zero_eq_zero`,
  `MeasureTheory.angularVectorFourier1D_eq_zero_of_eqOn_Ioo`,
  `MeasureTheory.ae_eq_zero_of_angularVectorFourier1D_eqOn_Ioo`,
  `MeasureTheory.angularVectorFourier1D_eq_zero_of_abs_gt`,
  `MeasureTheory.ae_eq_zero_of_angularVectorFourier1D_eq_zero_of_abs_gt`: Paley–Wiener jet,
  open-interval, and exterior-ray uniqueness theorems.
- `MeasureTheory.angularVectorFourier1D_indicator_Icc_zero`,
  `MeasureTheory.exists_integrable_ae_support_Icc_angularVectorFourier1D_ne_zero`: interval
  indicator evaluation at frequency zero and `[Nontrivial E]` Banach non-vacuity witness.

## References

* Yannis Galanos, *Euler--Lagrange Flow Monotonicity for the Radon Transform*, arXiv:2610.39818
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace MeasureTheory

section BochnerFourierUniqueness

open Real Filter
open scoped FourierTransform

/-- For a function $g \colon \mathbb{R} \to E$ taking values in a complex normed space $E$ and an
angular frequency $\eta \in \mathbb{R}$, the one-dimensional angular-frequency Fourier transform is
defined by $\mathcal{F}_t g(\eta) = \int_{\mathbb{R}} e^{-i \eta t} g(t)\,dt$. -/
noncomputable def angularVectorFourier1D {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (g : ℝ → E) (η : ℝ) : E :=
  ∫ t : ℝ, Complex.exp (-Complex.I * η * t) • g t

/-- Function-level unfolding of `MeasureTheory.angularVectorFourier1D`. -/
lemma angularVectorFourier1D_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (g : ℝ → E) :
    angularVectorFourier1D g = fun η : ℝ ↦ ∫ t : ℝ, Complex.exp (-Complex.I * η * t) • g t := rfl

/-- Pointwise evaluation of `MeasureTheory.angularVectorFourier1D`. -/
@[simp, grind =]
theorem angularVectorFourier1D_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (g : ℝ → E) (η : ℝ) :
    angularVectorFourier1D g η = ∫ t : ℝ, Complex.exp (-Complex.I * η * t) • g t := rfl

/-- On complex-valued functions $g \colon \mathbb{R} \to \mathbb{C}$, the Banach-valued transform
$\mathcal{F}_t g(\eta)$ coincides with the scalar angular-frequency Fourier integral
$\int_{\mathbb{R}} g(t) e^{-i t \eta}\,dt$. -/
theorem angularVectorFourier1D_complex_eq_integral (g : ℝ → ℂ) (η : ℝ) :
    angularVectorFourier1D g η = ∫ t : ℝ, g t * Complex.exp (-Complex.I * t * η) := by
  rw [angularVectorFourier1D_apply]
  congr 1 with t
  rw [smul_eq_mul, mul_comm]
  congr 2
  ring

/-- For every function $g \colon \mathbb{R} \to E$ into a complex normed space $E$ and every
$\eta \in \mathbb{R}$, the angular-frequency Fourier transform satisfies
$\mathcal{F}_t g(\eta) = (\mathcal{F} g)(\eta / (2\pi))$, where $\mathcal{F}$ is the unitary
$2\pi$-normalized Fourier transform. -/
theorem angularVectorFourier1D_eq_fourier {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (g : ℝ → E) (η : ℝ) :
    angularVectorFourier1D g η = 𝓕 g (η / (2 * π)) := by
  rw [angularVectorFourier1D_apply, Real.fourier_real_eq]
  congr 1 with t
  rw [Circle.smul_def, Real.fourierChar_apply]
  congr 2
  have h2pi : (2 * π : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  push_cast
  field_simp [h2pi]

/-- For every $g \colon \mathbb{R} \to E$ and $\xi \in \mathbb{R}$, the unitary $2\pi$-normalized
Fourier transform satisfies $(\mathcal{F} g)(\xi) = \mathcal{F}_t g(2\pi \xi)$. -/
theorem fourier_eq_angularVectorFourier1D {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (g : ℝ → E) (ξ : ℝ) :
    𝓕 g ξ = angularVectorFourier1D g (2 * π * ξ) := by
  rw [angularVectorFourier1D_eq_fourier]
  refine congr_arg (𝓕 g) ?_
  field_simp [Real.two_pi_pos.ne']

private lemma norm_exp_neg_I_mul_ofReal_mul (η t : ℝ) :
    ‖Complex.exp (-Complex.I * η * t)‖ = 1 := by
  have heq : -Complex.I * (η : ℂ) * (t : ℂ) = (-(η * t) : ℝ) * Complex.I := by
    push_cast; ring
  rw [heq, Complex.norm_exp_ofReal_mul_I]

/-- Let $V$ be a finite-dimensional real inner product space equipped with Borel Lebesgue measure
and let $E$ be a complex Banach space. If $f \in L^1(V; E)$ satisfies $(\mathcal{F} f)(\xi) = 0$
for every $\xi \in V$, then $f = 0$ almost everywhere with respect to Lebesgue measure on $V$. -/
theorem ae_eq_zero_of_integrable_of_fourier_eq_zero
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : V → E} (hf : Integrable f volume) (h0 : ∀ ξ : V, 𝓕 f ξ = 0) :
    f =ᵐ[volume] 0 := by
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hf.locallyIntegrable
    fun φ₀ hφ_smooth hφ_cpt ↦ ?_
  let φ : SchwartzMap V ℂ := (hφ_cpt.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hφ_smooth)
  let ψ : SchwartzMap V ℂ := 𝓕⁻ φ
  have hψ_fourier : ∀ x : V, 𝓕 (ψ : V → ℂ) x = (φ₀ x : ℂ) := fun x ↦ by
    have h1 : 𝓕 (𝓕⁻ (φ : V → ℂ)) = (φ : V → ℂ) :=
      φ.continuous.fourier_fourierInv_eq (φ.integrable (μ := volume))
        (by rw [← SchwartzMap.fourier_coe]; exact (𝓕 φ).integrable (μ := volume))
    have h2 : (ψ : V → ℂ) = 𝓕⁻ (φ : V → ℂ) := SchwartzMap.fourierInv_coe φ
    rw [h2, congr_fun h1 x]
    rfl
  have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ V)
    Real.continuous_fourierChar continuous_inner (ψ.integrable (μ := volume)) hf
  have hL : ∀ x : V,
      VectorFourier.fourierIntegral 𝐞 volume (innerₗ V) (ψ : V → ℂ) x = 𝓕 (ψ : V → ℂ) x :=
    fun x ↦ by rw [Real.fourier_eq, VectorFourier.fourierIntegral]; rfl
  have hR : ∀ ξ : V,
      VectorFourier.fourierIntegral 𝐞 volume (innerₗ V).flip f ξ = 𝓕 f ξ := fun ξ ↦ by
    rw [Real.fourier_eq, VectorFourier.fourierIntegral]
    congr 1 with x
    simp [innerₗ, innerₛₗ_apply_apply ℝ, real_inner_comm]
  have h_lhs : (∫ x : V, φ₀ x • f x) =
      ∫ x : V, VectorFourier.fourierIntegral 𝐞 volume (innerₗ V) (ψ : V → ℂ) x • f x := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [hL x, hψ_fourier x, Complex.coe_smul]
  rw [h_lhs, hflip]
  have h_zero : (fun ξ : V ↦ ψ ξ • VectorFourier.fourierIntegral 𝐞 volume (innerₗ V).flip f ξ) =
      fun _ : V ↦ (0 : E) := by
    ext ξ
    rw [hR ξ, h0 ξ, smul_zero]
  rw [h_zero, integral_zero]

/-- If $g \in L^1(\mathbb{R}; E)$ takes values in a complex Banach space $E$ and satisfies
$\mathcal{F}_t g(\eta) = 0$ for every $\eta \in \mathbb{R}$, then $g = 0$ almost everywhere on
$\mathbb{R}$. -/
theorem ae_eq_zero_of_integrable_of_angularVectorFourier1D_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {g : ℝ → E} (hg : Integrable g volume) (h0 : ∀ η : ℝ, angularVectorFourier1D g η = 0) :
    g =ᵐ[volume] 0 := by
  refine ae_eq_zero_of_integrable_of_fourier_eq_zero hg fun ξ ↦ ?_
  rw [fourier_eq_angularVectorFourier1D, h0]

/-- If $g \colon \mathbb{R} \to E$ takes values in a complex Banach space $E$, is continuous and
integrable on $\mathbb{R}$, and satisfies $\mathcal{F}_t g(\eta) = 0$ for every $\eta \in
\mathbb{R}$, then $g(t) = 0$ for every $t \in \mathbb{R}$. -/
theorem eq_zero_of_continuous_of_integrable_of_angularVectorFourier1D_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {g : ℝ → E} (hg_cont : Continuous g) (hg : Integrable g volume)
    (h0 : ∀ η : ℝ, angularVectorFourier1D g η = 0) (t : ℝ) :
    g t = 0 := by
  have hF : 𝓕 g = 0 := funext fun ξ ↦ (fourier_eq_angularVectorFourier1D g ξ).trans (h0 _)
  exact congr_fun (hg_cont.eq_zero_of_fourier_eq_zero hg hF) t

end BochnerFourierUniqueness

section CompactSupportPaleyWiener

open Real Filter
open scoped FourierTransform Topology ContDiff

private lemma integrable_of_ae_bdd_of_ae_support_Icc
    {E : Type*} [NormedAddCommGroup E] {a b M : ℝ} {g : ℝ → E}
    (hg_meas : AEStronglyMeasurable g volume)
    (hg_bdd : ∀ᵐ t ∂volume, ‖g t‖ ≤ M)
    (hsupp : ∀ᵐ t ∂volume, t ∉ Set.Icc a b → g t = 0) :
    Integrable g volume := by
  have h_ind : Integrable (Set.indicator (Set.Icc a b) (fun _ : ℝ ↦ max M 0)) volume :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  refine h_ind.mono' hg_meas ?_
  filter_upwards [hg_bdd, hsupp] with t ht_bdd ht_supp
  by_cases ht : t ∈ Set.Icc a b
  · rw [Set.indicator_of_mem ht]
    exact ht_bdd.trans (le_max_left M 0)
  · rw [Set.indicator_of_notMem ht, ht_supp ht, norm_zero]

private lemma integrable_pow_smul_of_ae_support_Icc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ} {g : ℝ → E}
    (hg : Integrable g volume) (hsupp : ∀ᵐ t ∂volume, t ∉ Set.Icc a b → g t = 0) (k : ℕ) :
    Integrable (fun t : ℝ ↦ t ^ k • g t) volume := by
  let R : ℝ := max |a| |b|
  refine (hg.norm.const_mul (R ^ k)).mono'
    ((continuous_pow k).aestronglyMeasurable.smul hg.aestronglyMeasurable) ?_
  filter_upwards [hsupp] with t ht_supp
  by_cases ht : t ∈ Set.Icc a b
  · have habs : |t| ≤ R := abs_le.mpr ⟨by
      have := le_abs_self (-a); rw [abs_neg] at this; linarith [ht.1, le_max_left |a| |b|],
      ht.2.trans ((le_abs_self b).trans (le_max_right |a| |b|))⟩
    rw [norm_smul, Real.norm_eq_abs, abs_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg t) habs k) (norm_nonneg _)
  · rw [ht_supp ht, smul_zero, norm_zero]
    positivity

private lemma contDiff_fourier_of_ae_support_Icc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {a b : ℝ} {g : ℝ → E}
    (hg : Integrable g volume) (hsupp : ∀ᵐ t ∂volume, t ∉ Set.Icc a b → g t = 0) :
    ContDiff ℝ ∞ (𝓕 g) := by
  refine Real.contDiff_fourier (N := (⊤ : ℕ∞)) fun k _ ↦ ?_
  convert (integrable_pow_smul_of_ae_support_Icc hg hsupp k).norm with t
  rw [norm_smul, norm_pow]

/-- If $g \in L^1(\mathbb{R}; E)$ takes values in a complex normed space $E$ and vanishes almost
everywhere outside a bounded interval $[a, b]$, then $\mathcal{F}_t g$ is differentiable at every
$\eta \in \mathbb{R}$ with derivative $\int_{\mathbb{R}} (-i t) e^{-i \eta t} g(t)\,dt$. -/
theorem hasDerivAt_angularVectorFourier1D_of_ae_support_Icc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {a b : ℝ} {g : ℝ → E}
    (hg : Integrable g volume) (hsupp : ∀ᵐ t ∂volume, t ∉ Set.Icc a b → g t = 0) (η : ℝ) :
    HasDerivAt (angularVectorFourier1D g)
      (∫ t : ℝ, ((-Complex.I * t) * Complex.exp (-Complex.I * η * t)) • g t) η := by
  have hf1 : Integrable (fun t : ℝ ↦ t • g t) volume := by
    simpa only [pow_one] using integrable_pow_smul_of_ae_support_Icc hg hsupp 1
  have hlin : HasDerivAt (fun x : ℝ ↦ x / (2 * π)) ((2 * π)⁻¹) η := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id η).mul_const (2 * π)⁻¹
  have hcomp : HasDerivAt (fun x : ℝ ↦ 𝓕 g (x / (2 * π)))
      (((2 * π)⁻¹ : ℝ) • 𝓕 (fun t : ℝ ↦ (-2 * π * Complex.I * t) • g t) (η / (2 * π))) η :=
    HasDerivAt.scomp η (Real.hasDerivAt_fourier hg hf1 (η / (2 * π))) hlin
  have hfun : angularVectorFourier1D g = fun x : ℝ ↦ 𝓕 g (x / (2 * π)) :=
    funext (angularVectorFourier1D_eq_fourier g)
  rw [hfun]
  convert hcomp using 1
  rw [← angularVectorFourier1D_eq_fourier, angularVectorFourier1D_apply, ← integral_smul]
  congr 1 with t
  rw [← Complex.coe_smul, smul_comm, smul_smul, smul_smul]
  congr 1
  have h2pi : (2 * π : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  push_cast
  field_simp [h2pi]

/-- If $g \in L^1(\mathbb{R}; E)$ takes values in a complex normed space $E$ and vanishes almost
everywhere outside $[a, b]$, then for every $k \in \mathbb{N}$ and $\eta \in \mathbb{R}$, the
$k$-th iterated derivative of $\mathcal{F}_t g$ is given by
$\partial_\eta^k (\mathcal{F}_t g)(\eta) = \int_{\mathbb{R}} (-i t)^k e^{-i \eta t} g(t)\,dt$. -/
theorem iteratedDeriv_angularVectorFourier1D_of_ae_support_Icc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {a b : ℝ} {g : ℝ → E}
    (hg : Integrable g volume) (hsupp : ∀ᵐ t ∂volume, t ∉ Set.Icc a b → g t = 0)
    (k : ℕ) (η : ℝ) :
    iteratedDeriv k (angularVectorFourier1D g) η =
      ∫ t : ℝ, ((-Complex.I * t) ^ k * Complex.exp (-Complex.I * η * t)) • g t := by
  have hfun : angularVectorFourier1D g = fun x : ℝ ↦ 𝓕 g ((2 * π)⁻¹ * x) := by
    ext x
    rw [angularVectorFourier1D_eq_fourier, div_eq_inv_mul]
  have hcd : ContDiff ℝ k (𝓕 g) :=
    (contDiff_fourier_of_ae_support_Icc hg hsupp).of_le (by exact_mod_cast le_top)
  have hmom : ∀ m : ℕ, (m : ℕ∞) ≤ (⊤ : ℕ∞) → Integrable (fun t : ℝ ↦ t ^ m • g t) volume :=
    fun m _ ↦ integrable_pow_smul_of_ae_support_Icc hg hsupp m
  rw [hfun, congr_fun (iteratedDeriv_comp_const_smul hcd (2 * π)⁻¹) η,
    congr_fun (Real.iteratedDeriv_fourier hmom le_top) ((2 * π)⁻¹ * η),
    ← div_eq_inv_mul, ← angularVectorFourier1D_eq_fourier, angularVectorFourier1D_apply,
    ← integral_smul]
  congr 1 with t
  rw [← Complex.coe_smul, smul_comm, smul_smul, smul_smul]
  congr 1
  have h2pi : (2 * π : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  push_cast
  rw [mul_assoc, ← mul_pow, mul_comm (Complex.exp _)]
  congr 1
  congr 1
  field_simp [h2pi]

/-- If $g \in L^1(\mathbb{R}; E)$ takes values in a complex normed space $E$ and vanishes almost
everywhere outside $[a, b]$, then the Taylor series of $\mathcal{F}_t g$ around every center
$\eta_0 \in \mathbb{R}$ converges unconditionally at every $\eta \in \mathbb{R}$ to
$\mathcal{F}_t g(\eta)$. -/
theorem hasSum_taylor_angularVectorFourier1D_of_ae_support_Icc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a b : ℝ} {g : ℝ → E}
    (hg : Integrable g volume) (hsupp : ∀ᵐ t ∂volume, t ∉ Set.Icc a b → g t = 0)
    (η η₀ : ℝ) :
    HasSum (fun k : ℕ ↦
        (((η - η₀) ^ k / (k.factorial : ℝ)) •
          iteratedDeriv k (angularVectorFourier1D g) η₀))
      (angularVectorFourier1D g η) := by
  let R : ℝ := max |a| |b|
  let F : ℕ → ℝ → E := fun k t ↦
    (((-Complex.I * (η - η₀) * t) ^ k / (k.factorial : ℂ)) *
      Complex.exp (-Complex.I * η₀ * t)) • g t
  let bound : ℕ → ℝ → ℝ := fun k t ↦
    ((|η - η₀| * R) ^ k / (k.factorial : ℝ)) * ‖g t‖
  have h_term : ∀ k : ℕ,
      (((η - η₀) ^ k / (k.factorial : ℝ)) •
        iteratedDeriv k (angularVectorFourier1D g) η₀) = ∫ t : ℝ, F k t := fun k ↦ by
    rw [iteratedDeriv_angularVectorFourier1D_of_ae_support_Icc hg hsupp k η₀, ← integral_smul]
    congr 1 with t
    dsimp only [F]
    rw [← Complex.coe_smul, smul_smul]
    congr 1
    push_cast
    have hpow : ((η : ℂ) - η₀) ^ k * (-Complex.I * t) ^ k =
        (-Complex.I * ((η : ℂ) - η₀) * t) ^ k := by
      rw [← mul_pow]
      congr 1
      ring
    rw [div_mul_eq_mul_div, div_eq_inv_mul, ← mul_assoc ((k.factorial : ℂ)⁻¹),
      mul_assoc ((k.factorial : ℂ)⁻¹), ← mul_assoc (((η : ℂ) - η₀) ^ k), hpow]
    ring
  simp_rw [h_term]
  rw [angularVectorFourier1D_apply]
  refine hasSum_integral_of_dominated_convergence bound ?_ ?_ ?_ ?_ ?_
  · intro k
    have hcont : Continuous (fun t : ℝ ↦
        ((-Complex.I * (η - η₀) * t) ^ k / (k.factorial : ℂ)) *
          Complex.exp (-Complex.I * η₀ * t)) := by fun_prop
    exact hcont.aestronglyMeasurable.smul hg.aestronglyMeasurable
  · intro k
    filter_upwards [hsupp] with t ht_supp
    dsimp only [F, bound]
    by_cases ht : t ∈ Set.Icc a b
    · have habs : |t| ≤ R := abs_le.mpr ⟨by
        have := le_abs_self (-a); rw [abs_neg] at this; linarith [ht.1, le_max_left |a| |b|],
        ht.2.trans ((le_abs_self b).trans (le_max_right |a| |b|))⟩
      rw [norm_smul, norm_mul, norm_exp_neg_I_mul_ofReal_mul, mul_one, norm_div, norm_pow,
        Complex.norm_natCast]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      have hnorm : ‖-Complex.I * ((η : ℂ) - η₀) * (t : ℂ)‖ = |η - η₀| * |t| := by
        rw [← Complex.ofReal_sub, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      rw [hnorm]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left habs (abs_nonneg _)) k
    · rw [ht_supp ht, smul_zero, norm_zero, mul_zero]
  · exact Eventually.of_forall fun t ↦
      (Real.summable_pow_div_factorial (|η - η₀| * R)).mul_right ‖g t‖
  · have hsum_eq : (fun t : ℝ ↦ ∑' k : ℕ, bound k t) =
        fun t : ℝ ↦ Real.exp (|η - η₀| * R) * ‖g t‖ := by
      ext t
      dsimp only [bound]
      rw [tsum_mul_right, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    rw [hsum_eq]
    exact hg.norm.const_mul _
  · refine Eventually.of_forall fun t ↦ ?_
    have hexp : HasSum (fun k : ℕ ↦ (-Complex.I * (η - η₀) * t) ^ k / (k.factorial : ℂ))
        (Complex.exp (-Complex.I * (η - η₀) * t)) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact NormedSpace.expSeries_div_hasSum_exp _
    have hmul : HasSum (fun k : ℕ ↦
        ((-Complex.I * (η - η₀) * t) ^ k / (k.factorial : ℂ)) *
          Complex.exp (-Complex.I * η₀ * t))
        (Complex.exp (-Complex.I * η * t)) := by
      convert hexp.mul_right (Complex.exp (-Complex.I * η₀ * t)) using 1
      rw [← Complex.exp_add]
      congr 1
      ring
    exact (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (g t)).hasSum hmul

/-- If $g \in L^1(\mathbb{R}; E)$ takes values in a complex normed space $E$, vanishes almost
everywhere outside $[a, b]$, and all iterated derivatives of $\mathcal{F}_t g$ vanish at some
basepoint $\eta_0 \in \mathbb{R}$, then $\mathcal{F}_t g(\eta) = 0$ for every $\eta \in
\mathbb{R}$. -/
theorem angularVectorFourier1D_eq_zero_of_iteratedDeriv_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a b : ℝ} {g : ℝ → E}
    (hg : Integrable g volume) (hsupp : ∀ᵐ t ∂volume, t ∉ Set.Icc a b → g t = 0)
    {η₀ : ℝ} (hjet : ∀ k : ℕ, iteratedDeriv k (angularVectorFourier1D g) η₀ = 0)
    (η : ℝ) :
    angularVectorFourier1D g η = 0 := by
  have hsum := hasSum_taylor_angularVectorFourier1D_of_ae_support_Icc hg hsupp η η₀
  simp only [hjet, smul_zero] at hsum
  exact hsum.unique hasSum_zero

/-- If $g \in L^1(\mathbb{R}; E)$ takes values in a complex normed space $E$, vanishes almost
everywhere outside $[a, b]$, and $\partial_\eta^k (\mathcal{F}_t g)(0) = 0$ for every
$k \in \mathbb{N}$, then $\mathcal{F}_t g(\eta) = 0$ for every $\eta \in \mathbb{R}$. -/
theorem angularVectorFourier1D_eq_zero_of_iteratedDeriv_zero_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a b : ℝ} {g : ℝ → E}
    (hg : Integrable g volume) (hsupp : ∀ᵐ t ∂volume, t ∉ Set.Icc a b → g t = 0)
    (hjet : ∀ k : ℕ, iteratedDeriv k (angularVectorFourier1D g) 0 = 0) (η : ℝ) :
    angularVectorFourier1D g η = 0 :=
  angularVectorFourier1D_eq_zero_of_iteratedDeriv_eq_zero hg hsupp hjet η

/-- If $g \in L^1(\mathbb{R}; E)$ takes values in a complex Banach space $E$, vanishes almost
everywhere outside $[a, b]$, and satisfies $\partial_\eta^k (\mathcal{F}_t g)(0) = 0$ for every
$k \in \mathbb{N}$, then $g = 0$ almost everywhere on $\mathbb{R}$. -/
theorem ae_eq_zero_of_iteratedDeriv_angularVectorFourier1D_zero_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {a b : ℝ} {g : ℝ → E}
    (hg : Integrable g volume) (hsupp : ∀ᵐ t ∂volume, t ∉ Set.Icc a b → g t = 0)
    (hjet : ∀ k : ℕ, iteratedDeriv k (angularVectorFourier1D g) 0 = 0) :
    g =ᵐ[volume] 0 :=
  ae_eq_zero_of_integrable_of_angularVectorFourier1D_eq_zero hg
    (angularVectorFourier1D_eq_zero_of_iteratedDeriv_zero_eq_zero hg hsupp hjet)

/-- If $g \in L^1(\mathbb{R}; E)$ takes values in a complex normed space $E$, vanishes almost
everywhere outside $[a, b]$, and $\mathcal{F}_t g(\eta) = 0$ for every $\eta$ in a nonempty open
interval $(c, d) \subset \mathbb{R}$ ($c < d$), then $\mathcal{F}_t g(\eta) = 0$ for every
$\eta \in \mathbb{R}$. -/
theorem angularVectorFourier1D_eq_zero_of_eqOn_Ioo
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a b c d : ℝ} {g : ℝ → E}
    (hg : Integrable g volume) (hsupp : ∀ᵐ t ∂volume, t ∉ Set.Icc a b → g t = 0)
    (hcd : c < d) (hzero : ∀ η ∈ Set.Ioo c d, angularVectorFourier1D g η = 0) (η : ℝ) :
    angularVectorFourier1D g η = 0 := by
  let η₀ : ℝ := (c + d) / 2
  have hmem : Set.Ioo c d ∈ 𝓝 η₀ :=
    Ioo_mem_nhds (by dsimp [η₀]; linarith) (by dsimp [η₀]; linarith)
  have hev : angularVectorFourier1D g =ᶠ[𝓝 η₀] (fun _ : ℝ ↦ (0 : E)) :=
    Filter.eventually_of_mem hmem fun x hx ↦ hzero x hx
  refine angularVectorFourier1D_eq_zero_of_iteratedDeriv_eq_zero (η₀ := η₀) hg hsupp
    (fun k ↦ ?_) η
  rw [hev.iteratedDeriv_eq k]
  simp

/-- If $g \in L^1(\mathbb{R}; E)$ takes values in a complex Banach space $E$, vanishes almost
everywhere outside $[a, b]$, and $\mathcal{F}_t g$ vanishes on a nonempty open interval $(c, d)$
($c < d$), then $g = 0$ almost everywhere on $\mathbb{R}$. -/
theorem ae_eq_zero_of_angularVectorFourier1D_eqOn_Ioo
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {a b c d : ℝ} {g : ℝ → E}
    (hg : Integrable g volume) (hsupp : ∀ᵐ t ∂volume, t ∉ Set.Icc a b → g t = 0)
    (hcd : c < d) (hzero : ∀ η ∈ Set.Ioo c d, angularVectorFourier1D g η = 0) :
    g =ᵐ[volume] 0 :=
  ae_eq_zero_of_integrable_of_angularVectorFourier1D_eq_zero hg
    (angularVectorFourier1D_eq_zero_of_eqOn_Ioo hg hsupp hcd hzero)

/-- If $g \in L^1(\mathbb{R}; E)$ takes values in a complex normed space $E$, vanishes almost
everywhere outside $[a, b]$, and $\mathcal{F}_t g(\eta) = 0$ whenever $|\eta| > R$, then
$\mathcal{F}_t g(\eta) = 0$ for every $\eta \in \mathbb{R}$. -/
theorem angularVectorFourier1D_eq_zero_of_abs_gt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a b R : ℝ} {g : ℝ → E}
    (hg : Integrable g volume) (hsupp : ∀ᵐ t ∂volume, t ∉ Set.Icc a b → g t = 0)
    (hzero : ∀ η : ℝ, R < |η| → angularVectorFourier1D g η = 0) (η : ℝ) :
    angularVectorFourier1D g η = 0 := by
  refine angularVectorFourier1D_eq_zero_of_eqOn_Ioo hg hsupp
    (c := max R 0 + 1) (d := max R 0 + 2) (by linarith) (fun x hx ↦ hzero x ?_) η
  exact (le_max_left R 0).trans_lt (by linarith [hx.1, le_abs_self x])

/-- If $g \in L^1(\mathbb{R}; E)$ takes values in a complex Banach space $E$, vanishes almost
everywhere outside $[a, b]$, and $\mathcal{F}_t g(\eta) = 0$ whenever $|\eta| > R$, then $g = 0$
almost everywhere on $\mathbb{R}$. -/
theorem ae_eq_zero_of_angularVectorFourier1D_eq_zero_of_abs_gt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {a b R : ℝ} {g : ℝ → E}
    (hg : Integrable g volume) (hsupp : ∀ᵐ t ∂volume, t ∉ Set.Icc a b → g t = 0)
    (hzero : ∀ η : ℝ, R < |η| → angularVectorFourier1D g η = 0) :
    g =ᵐ[volume] 0 :=
  ae_eq_zero_of_integrable_of_angularVectorFourier1D_eq_zero hg
    (angularVectorFourier1D_eq_zero_of_abs_gt hg hsupp hzero)

/-- For $a \le b$ and any vector $v \in E$ in a complex Banach space $E$, the zero-frequency
angular Fourier transform of the interval indicator $\mathbf{1}_{[a, b]} \cdot v$ equals
$(b - a) \cdot v$. -/
theorem angularVectorFourier1D_indicator_Icc_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {a b : ℝ} (hab : a ≤ b) (v : E) :
    angularVectorFourier1D (Set.indicator (Set.Icc a b) (fun _ : ℝ ↦ v)) 0 = (b - a) • v := by
  rw [angularVectorFourier1D_apply]
  have heq : (fun t : ℝ ↦ Complex.exp (-Complex.I * (0 : ℝ) * t) •
        Set.indicator (Set.Icc a b) (fun _ : ℝ ↦ v) t) =
      Set.indicator (Set.Icc a b) (fun _ : ℝ ↦ v) := by
    ext t
    simp
  rw [heq, integral_indicator measurableSet_Icc, setIntegral_const, Measure.real_def,
    Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-- On every nontrivial complex Banach space $E$, there exists $g \in L^1(\mathbb{R}; E)$
supported in $[-1, 1]$ such that $\mathcal{F}_t g(0) \neq 0$ (and hence $g$ is not almost
everywhere zero). -/
theorem exists_integrable_ae_support_Icc_angularVectorFourier1D_ne_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [Nontrivial E] :
    ∃ g : ℝ → E, Integrable g volume ∧
      (∀ t : ℝ, t ∉ Set.Icc (-1 : ℝ) 1 → g t = 0) ∧
      angularVectorFourier1D g 0 ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let g : ℝ → E := Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ : ℝ ↦ v)
  have hg_supp : ∀ t : ℝ, t ∉ Set.Icc (-1 : ℝ) 1 → g t = 0 := fun t ht ↦
    Set.indicator_of_notMem ht _
  have hg_int : Integrable g volume :=
    integrable_of_ae_bdd_of_ae_support_Icc (a := -1) (b := 1) (M := ‖v‖)
      (aestronglyMeasurable_const.indicator measurableSet_Icc)
      (Eventually.of_forall fun t ↦ by
        by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1
        · simp [g, Set.indicator_of_mem ht]
        · simp [g, Set.indicator_of_notMem ht])
      (Eventually.of_forall hg_supp)
  refine ⟨g, hg_int, hg_supp, ?_⟩
  rw [angularVectorFourier1D_indicator_Icc_zero (by norm_num) v]
  exact smul_ne_zero (by norm_num : (1 - (-1) : ℝ) ≠ 0) hv

end CompactSupportPaleyWiener

end MeasureTheory
