module

public import PaperLib.Analysis.LaplaceTransform.PaleyWiener.TwoSided
import PaperLib.Analysis.LaplaceTransform.PaleyWiener.Basic

/-!
# Unitary Fourier Transform and the Gel'fand--Shilov Space $\mathcal{Z}(\mathbb{R})$

This module introduces the unitary $L^2(\mathbb{R})$ Fourier transform and the two-sided
Gel'fand--Shilov space $\mathcal{Z}(\mathbb{R})$ of restrictions to $\mathbb{R}$ of entire functions
of rapid real-axis decay and finite exponential type, following:
1. Unitary Fourier transforms `PaleyWiener.unitaryFourier` and `PaleyWiener.unitaryFourierInv` with
   the $(2\pi)^{-1/2}$ normalization and $\mathrm{e}^{\mp \mathrm{i}\xi x}$ kernel, together with
   bridges to Mathlib's `𝓕` and `𝓕⁻` and mutual inversion on `𝓢(ℝ, ℂ)`.
2. Fixed-bandwidth and existential Gel'fand--Shilov predicates
   `PaleyWiener.IsGelfandShilovEntireOn`, `PaleyWiener.IsGelfandShilovZOn`, and
   `PaleyWiener.IsGelfandShilovZ`, uniqueness of entire extension, and the complex vector space
   `PaleyWiener.GelfandShilovZ`.
3. Injective $\mathbb{C}$-linear embedding `PaleyWiener.gelfandShilovZToSchwartzLM` into `𝓢(ℝ, ℂ)`,
   closure under pointwise multiplication and real/complex shifts, and the forward unitary
   Fourier--Laplace extension `PaleyWiener.unitaryFourierEntire`.

## Main declarations

- `PaleyWiener.unitaryFourier`, `PaleyWiener.unitaryFourierInv`,
  `PaleyWiener.unitaryFourierInv_unitaryFourier_schwartz`,
  `PaleyWiener.unitaryFourier_unitaryFourierInv_schwartz`
- `PaleyWiener.IsGelfandShilovEntireOn`, `PaleyWiener.IsGelfandShilovZOn`,
  `PaleyWiener.IsGelfandShilovZ`, `PaleyWiener.gelfandShilovZSubmodule`,
  `PaleyWiener.GelfandShilovZ`
- `PaleyWiener.gelfandShilovZToSchwartzLM`, `PaleyWiener.injective_gelfandShilovZToSchwartzLM`,
  `PaleyWiener.IsGelfandShilovZ.mul`, `PaleyWiener.IsGelfandShilovZ.comp_sub_real`
- `PaleyWiener.unitaryFourierEntire`, `PaleyWiener.isGelfandShilovZOn_unitaryFourier`,
  `PaleyWiener.instNontrivialGelfandShilovZSubmodule`
-/

@[expose] public section

section GelfandShilovZ

open Set Filter MeasureTheory TopologicalSpace
open scoped ContDiff Distributions Topology FourierTransform SchwartzMap

namespace PaleyWiener

/-- Unitary Fourier transform
$(\mathcal{F}_{\mathrm{u}} f)(\xi) =
(2\pi)^{-1/2} \int_{\mathbb{R}} \mathrm{e}^{-\mathrm{i}\xi x} f(x)\,\mathrm{d}x$. -/
noncomputable def unitaryFourier (f : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ * ∫ x : ℝ, Complex.exp (-Complex.I * ξ * x) * f x

/-- Definitional unfolding of `unitaryFourier`. -/
lemma unitaryFourier_def (f : ℝ → ℂ) (ξ : ℝ) :
    unitaryFourier f ξ =
      ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ * ∫ x : ℝ, Complex.exp (-Complex.I * ξ * x) * f x := rfl

/-- The unitary Fourier transform of the zero function vanishes identically. -/
@[simp, grind =]
lemma unitaryFourier_zero_left (ξ : ℝ) : unitaryFourier 0 ξ = 0 := by
  simp [unitaryFourier_def]

/-- Inverse unitary Fourier transform
$(\mathcal{F}_{\mathrm{u}}^{-1} g)(x) =
(2\pi)^{-1/2} \int_{\mathbb{R}} \mathrm{e}^{\mathrm{i}\xi x} g(\xi)\,\mathrm{d}\xi$. -/
noncomputable def unitaryFourierInv (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ * ∫ ξ : ℝ, Complex.exp (Complex.I * ξ * x) * g ξ

/-- Definitional unfolding of `unitaryFourierInv`. -/
lemma unitaryFourierInv_def (g : ℝ → ℂ) (x : ℝ) :
    unitaryFourierInv g x =
      ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ * ∫ ξ : ℝ, Complex.exp (Complex.I * ξ * x) * g ξ := rfl

/-- The inverse unitary Fourier transform of the zero function vanishes identically. -/
@[simp, grind =]
lemma unitaryFourierInv_zero_left (x : ℝ) : unitaryFourierInv 0 x = 0 := by
  simp [unitaryFourierInv_def]

/-- Bridge expressing `unitaryFourier` in terms of Mathlib's `𝓕`. -/
theorem unitaryFourier_eq_fourier (f : ℝ → ℂ) (ξ : ℝ) :
    unitaryFourier f ξ = ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ * 𝓕 f (ξ / (2 * Real.pi)) := by
  rw [unitaryFourier_def, Real.fourier_real_eq_integral_exp_smul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only [smul_eq_mul]
  congr 1
  congr 1
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  push_cast
  field_simp [hpi]

/-- Bridge expressing `unitaryFourierInv` in terms of Mathlib's `𝓕⁻`. -/
theorem unitaryFourierInv_eq_fourierInv (g : ℝ → ℂ) (x : ℝ) :
    unitaryFourierInv g x =
      (Real.sqrt (2 * Real.pi) : ℂ) * 𝓕⁻ (fun η : ℝ ↦ g (2 * Real.pi * η)) x := by
  rw [unitaryFourierInv_def, Real.fourierInv_eq_fourier_neg,
    Real.fourier_real_eq_integral_exp_smul]
  have hm := Measure.integral_comp_mul_left
    (fun ξ : ℝ ↦ Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) * g ξ) (2 * Real.pi)
  have hm' : (∫ ξ : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) * g ξ) =
      (2 * (Real.pi : ℂ)) *
        ∫ η : ℝ, Complex.exp (Complex.I * ((2 * Real.pi * η : ℝ) : ℂ) * (x : ℂ)) *
          g (2 * Real.pi * η) := by
    have hpos : |(2 * Real.pi)⁻¹| = (2 * Real.pi)⁻¹ :=
      abs_of_pos (inv_pos.mpr Real.two_pi_pos)
    rw [hpos, Complex.real_smul, Complex.ofReal_inv] at hm
    have hne : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    have hcast : ((2 * Real.pi : ℝ) : ℂ) = 2 * (Real.pi : ℂ) := by push_cast; rfl
    rw [hcast] at hm
    exact (inv_mul_eq_iff_eq_mul₀ hne).mp hm.symm
  rw [hm', ← mul_assoc]
  have hsqrt : ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ * (2 * (Real.pi : ℂ)) =
      (Real.sqrt (2 * Real.pi) : ℂ) := by
    have hs_ne : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
    have hsq : (Real.sqrt (2 * Real.pi) : ℂ) * (Real.sqrt (2 * Real.pi) : ℂ) =
        2 * (Real.pi : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt Real.two_pi_pos.le]; push_cast; rfl
    rw [← hsq, inv_mul_cancel_left₀ hs_ne]
  rw [hsqrt]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
  dsimp only [smul_eq_mul]
  congr 1
  congr 1
  push_cast
  ring

/-- Left-inverse identity for the unitary Fourier transform on Schwartz space `𝓢(ℝ, ℂ)`. -/
theorem unitaryFourierInv_unitaryFourier_schwartz (φ : 𝓢(ℝ, ℂ)) :
    unitaryFourierInv (unitaryFourier φ) = φ := by
  ext x
  rw [unitaryFourierInv_eq_fourierInv]
  have hfn : (fun η : ℝ ↦ unitaryFourier φ (2 * Real.pi * η)) =
      fun η : ℝ ↦ ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ * (𝓕 φ : 𝓢(ℝ, ℂ)) η := by
    ext η
    rw [unitaryFourier_eq_fourier, mul_div_cancel_left₀ η Real.two_pi_pos.ne',
      SchwartzMap.fourier_coe]
  have hsmul : 𝓕⁻ (fun η : ℝ ↦ ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ * (𝓕 φ : 𝓢(ℝ, ℂ)) η) x =
      ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ * (𝓕⁻ (𝓕 φ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ)) x := by
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg,
      Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul,
      Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
    dsimp only [smul_eq_mul]; ring
  rw [hfn, hsmul, FourierPair.fourierInv_fourier_eq, ← mul_assoc,
    mul_inv_cancel₀ (by exact_mod_cast (Real.sqrt_pos.mpr Real.two_pi_pos).ne'), one_mul]

/-- Right-inverse identity for the unitary Fourier transform on Schwartz space `𝓢(ℝ, ℂ)`. -/
theorem unitaryFourier_unitaryFourierInv_schwartz (φ : 𝓢(ℝ, ℂ)) :
    unitaryFourier (unitaryFourierInv φ) = φ := by
  have hconj_inv : ∀ (f : ℝ → ℂ) (t : ℝ),
      unitaryFourierInv f t = Star.star (unitaryFourier (fun s ↦ Star.star (f s)) t) := by
    intro f t
    rw [unitaryFourierInv_def, unitaryFourier_def, Complex.star_def, map_mul, map_inv₀,
      Complex.conj_ofReal, ← integral_conj]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only; rw [map_mul, Complex.conj_conj, ← Complex.exp_conj]
    congr 2; simp; ring
  have hconj_fwd : ∀ (f : ℝ → ℂ) (ξ : ℝ),
      unitaryFourier (fun t ↦ Star.star (f t)) ξ = Star.star (unitaryFourierInv f ξ) := by
    intro f ξ
    rw [unitaryFourier_def, unitaryFourierInv_def, Complex.star_def, map_mul, map_inv₀,
      Complex.conj_ofReal, ← integral_conj]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only; rw [map_mul, ← Complex.exp_conj]
    congr 2; simp; ring
  let φ_star : 𝓢(ℝ, ℂ) :=
    { toFun := fun s ↦ Star.star (φ s)
      smooth' := Complex.conjCLE.contDiff.comp φ.smooth'
      decay' := fun k n ↦ by
        obtain ⟨C, hC⟩ := φ.decay' k n
        refine ⟨C, fun x ↦ ?_⟩
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_star_eq, norm_star,
          ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        exact hC x }
  ext ξ
  have h1 : unitaryFourierInv φ = fun t ↦ Star.star (unitaryFourier φ_star t) :=
    funext (hconj_inv φ)
  rw [h1, hconj_fwd (unitaryFourier φ_star) ξ, unitaryFourierInv_unitaryFourier_schwartz φ_star]
  exact star_star (φ ξ)

/-- Entire Gel'fand--Shilov class $\mathcal{Z}_B(\mathbb{C})$: entire functions $F : \mathbb{C} \to
\mathbb{C}$ satisfying $\|z\|^k \|F(z)\| \le C_k \mathrm{e}^{B |\mathrm{Im}\,z|}$ for every
$k \in \mathbb{N}$. -/
def IsGelfandShilovEntireOn (B : ℝ) (F : ℂ → ℂ) : Prop :=
  Differentiable ℂ F ∧ ∀ k : ℕ, ∃ C ≥ 0, ∀ z : ℂ, ‖z‖ ^ k * ‖F z‖ ≤ C * Real.exp (B * |z.im|)

/-- Unfolding characterization of `IsGelfandShilovEntireOn B F`. -/
@[simp, grind =]
theorem isGelfandShilovEntireOn_iff {B : ℝ} {F : ℂ → ℂ} :
    IsGelfandShilovEntireOn B F ↔
      Differentiable ℂ F ∧
        ∀ k : ℕ, ∃ C ≥ 0, ∀ z : ℂ, ‖z‖ ^ k * ‖F z‖ ≤ C * Real.exp (B * |z.im|) := Iff.rfl

/-- Exact equivalence between `IsGelfandShilovEntireOn B F` and
`IsRapidPaleyWiener (B / (2 * Real.pi)) F`. -/
theorem isGelfandShilovEntireOn_iff_isRapidPaleyWiener {B : ℝ} {F : ℂ → ℂ} :
    IsGelfandShilovEntireOn B F ↔ IsRapidPaleyWiener (B / (2 * Real.pi)) F := by
  have hexp_eq : ∀ z : ℂ, 2 * Real.pi * (B / (2 * Real.pi)) * |z.im| = B * |z.im| := fun z ↦ by
    field_simp [Real.two_pi_pos.ne']
  constructor
  · rintro ⟨hdiff, hb⟩ k
    obtain ⟨C, hC, hCk⟩ := hb k
    refine ⟨(differentiable_id.pow k).mul hdiff, C, hC, fun z ↦ ?_⟩
    rw [hexp_eq z, norm_mul, norm_pow]
    exact hCk z
  · intro hF
    refine ⟨hF.differentiable, fun k ↦ ?_⟩
    obtain ⟨_, C, hC, hCk⟩ := hF k
    refine ⟨C, hC, fun z ↦ ?_⟩
    have h := hCk z
    rwa [hexp_eq z, norm_mul, norm_pow] at h

/-- Monotonicity of `IsGelfandShilovEntireOn` in the exponential-type parameter $B_1 \le B_2$. -/
lemma IsGelfandShilovEntireOn.mono {B₁ B₂ : ℝ} {F : ℂ → ℂ}
    (hF : IsGelfandShilovEntireOn B₁ F) (hB : B₁ ≤ B₂) :
    IsGelfandShilovEntireOn B₂ F := by
  refine ⟨hF.1, fun k ↦ ?_⟩
  obtain ⟨C, hC, hb⟩ := hF.2 k
  exact ⟨C, hC, fun z ↦ (hb z).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hB (abs_nonneg _))) hC)⟩

/-- The zero function satisfies `IsGelfandShilovEntireOn B` for every $B \in \mathbb{R}$. -/
lemma isGelfandShilovEntireOn_zero (B : ℝ) : IsGelfandShilovEntireOn B 0 :=
  isGelfandShilovEntireOn_iff_isRapidPaleyWiener.mpr (isRapidPaleyWiener_zero _)

/-- The constant function $1$ does not belong to `IsGelfandShilovEntireOn B` for any
$B \in \mathbb{R}$. -/
theorem not_isGelfandShilovEntireOn_const_one (B : ℝ) :
    ¬ IsGelfandShilovEntireOn B (fun _ : ℂ ↦ (1 : ℂ)) := by
  rw [isGelfandShilovEntireOn_iff_isRapidPaleyWiener]
  exact not_isRapidPaleyWiener_const_one _

/-- Pointwise addition preserves `IsGelfandShilovEntireOn B`. -/
lemma IsGelfandShilovEntireOn.add {B : ℝ} {F₁ F₂ : ℂ → ℂ}
    (h₁ : IsGelfandShilovEntireOn B F₁) (h₂ : IsGelfandShilovEntireOn B F₂) :
    IsGelfandShilovEntireOn B (F₁ + F₂) := by
  refine ⟨h₁.1.add h₂.1, fun k ↦ ?_⟩
  obtain ⟨C₁, hC₁, hb₁⟩ := h₁.2 k
  obtain ⟨C₂, hC₂, hb₂⟩ := h₂.2 k
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun z ↦ ?_⟩
  calc ‖z‖ ^ k * ‖(F₁ + F₂) z‖
    _ ≤ ‖z‖ ^ k * (‖F₁ z‖ + ‖F₂ z‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ = ‖z‖ ^ k * ‖F₁ z‖ + ‖z‖ ^ k * ‖F₂ z‖ := mul_add _ _ _
    _ ≤ C₁ * Real.exp (B * |z.im|) + C₂ * Real.exp (B * |z.im|) := add_le_add (hb₁ z) (hb₂ z)
    _ = (C₁ + C₂) * Real.exp (B * |z.im|) := (add_mul _ _ _).symm

/-- Complex scalar multiplication preserves `IsGelfandShilovEntireOn B`. -/
lemma IsGelfandShilovEntireOn.smul (c : ℂ) {B : ℝ} {F : ℂ → ℂ}
    (hF : IsGelfandShilovEntireOn B F) : IsGelfandShilovEntireOn B (c • F) := by
  rw [isGelfandShilovEntireOn_iff_isRapidPaleyWiener] at hF ⊢
  intro k
  have hs := (hF k).smul c
  have heq : (c • fun ζ : ℂ ↦ ζ ^ k * F ζ) = fun ζ : ℂ ↦ ζ ^ k * (c • F) ζ := by
    ext ζ; simp [smul_eq_mul, mul_left_comm]
  rwa [heq] at hs

/-- Pointwise multiplication of entire Gel'fand--Shilov functions adds exponential types:
$\mathcal{Z}_{B_1}(\mathbb{C}) \cdot \mathcal{Z}_{B_2}(\mathbb{C}) \subseteq
\mathcal{Z}_{B_1 + B_2}(\mathbb{C})$. -/
theorem IsGelfandShilovEntireOn.mul {B₁ B₂ : ℝ} {F₁ F₂ : ℂ → ℂ}
    (h₁ : IsGelfandShilovEntireOn B₁ F₁) (h₂ : IsGelfandShilovEntireOn B₂ F₂) :
    IsGelfandShilovEntireOn (B₁ + B₂) (F₁ * F₂) := by
  refine ⟨h₁.1.mul h₂.1, fun k ↦ ?_⟩
  obtain ⟨C₁, hC₁, hb₁⟩ := h₁.2 k
  obtain ⟨C₂, hC₂, hb₂⟩ := h₂.2 0
  refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, fun z ↦ ?_⟩
  have h2 := hb₂ z; simp only [pow_zero, one_mul] at h2
  calc ‖z‖ ^ k * ‖(F₁ * F₂) z‖
    _ = (‖z‖ ^ k * ‖F₁ z‖) * ‖F₂ z‖ := by rw [Pi.mul_apply, norm_mul]; ring
    _ ≤ (C₁ * Real.exp (B₁ * |z.im|)) * (C₂ * Real.exp (B₂ * |z.im|)) :=
      mul_le_mul (hb₁ z) h2 (norm_nonneg _) (by positivity)
    _ = C₁ * C₂ * Real.exp ((B₁ + B₂) * |z.im|) := by rw [add_mul, Real.exp_add]; ring

/-- Complex shift invariance of `IsGelfandShilovEntireOn B`: for $B \ge 0$ and any $w_0 \in
\mathbb{C}$, $z \mapsto F(z - w_0)$ belongs to `IsGelfandShilovEntireOn B`. -/
theorem IsGelfandShilovEntireOn.comp_sub_const {B : ℝ} (hB : 0 ≤ B) {F : ℂ → ℂ}
    (hF : IsGelfandShilovEntireOn B F) (w₀ : ℂ) :
    IsGelfandShilovEntireOn B (fun z : ℂ ↦ F (z - w₀)) := by
  refine ⟨hF.1.comp (differentiable_id.sub (differentiable_const w₀)), fun k ↦ ?_⟩
  obtain ⟨C₀, hC₀, hb₀⟩ := hF.2 0
  obtain ⟨Ck, hCk, hbk⟩ := hF.2 k
  refine ⟨(2 : ℝ) ^ k * (Ck + ‖w₀‖ ^ k * C₀) * Real.exp (B * |w₀.im|), by positivity, fun z ↦ ?_⟩
  have hnorm_le : ‖z‖ ≤ 2 * max ‖z - w₀‖ ‖w₀‖ := by
    have htri : ‖z‖ ≤ ‖z - w₀‖ + ‖w₀‖ := by simpa using norm_add_le (z - w₀) w₀
    linarith [le_max_left ‖z - w₀‖ ‖w₀‖, le_max_right ‖z - w₀‖ ‖w₀‖]
  have hpow_le : ‖z‖ ^ k ≤ (2 : ℝ) ^ k * (‖z - w₀‖ ^ k + ‖w₀‖ ^ k) := by
    calc ‖z‖ ^ k
      _ ≤ (2 * max ‖z - w₀‖ ‖w₀‖) ^ k := pow_le_pow_left₀ (norm_nonneg _) hnorm_le k
      _ = (2 : ℝ) ^ k * (max ‖z - w₀‖ ‖w₀‖) ^ k := mul_pow _ _ _
      _ ≤ (2 : ℝ) ^ k * (‖z - w₀‖ ^ k + ‖w₀‖ ^ k) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases max_cases ‖z - w₀‖ ‖w₀‖ with ⟨hm, _⟩ | ⟨hm, _⟩
        · rw [hm]; exact le_add_of_nonneg_right (by positivity)
        · rw [hm]; exact le_add_of_nonneg_left (by positivity)
  have him_le : Real.exp (B * |(z - w₀).im|) ≤
      Real.exp (B * |w₀.im|) * Real.exp (B * |z.im|) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have habs : |(z - w₀).im| ≤ |z.im| + |w₀.im| := by
      rw [Complex.sub_im]; exact abs_sub _ _
    nlinarith
  have h0 := hb₀ (z - w₀); simp only [pow_zero, one_mul] at h0
  have hk := hbk (z - w₀)
  calc ‖z‖ ^ k * ‖F (z - w₀)‖
    _ ≤ (2 : ℝ) ^ k * (‖z - w₀‖ ^ k + ‖w₀‖ ^ k) * ‖F (z - w₀)‖ :=
      mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)
    _ = (2 : ℝ) ^ k * (‖z - w₀‖ ^ k * ‖F (z - w₀)‖ + ‖w₀‖ ^ k * ‖F (z - w₀)‖) := by ring
    _ ≤ (2 : ℝ) ^ k * (Ck * Real.exp (B * |(z - w₀).im|) +
          ‖w₀‖ ^ k * (C₀ * Real.exp (B * |(z - w₀).im|))) :=
      mul_le_mul_of_nonneg_left
        (add_le_add hk (mul_le_mul_of_nonneg_left h0 (by positivity))) (by positivity)
    _ = (2 : ℝ) ^ k * (Ck + ‖w₀‖ ^ k * C₀) * Real.exp (B * |(z - w₀).im|) := by ring
    _ ≤ (2 : ℝ) ^ k * (Ck + ‖w₀‖ ^ k * C₀) *
          (Real.exp (B * |w₀.im|) * Real.exp (B * |z.im|)) :=
      mul_le_mul_of_nonneg_left him_le (by positivity)
    _ = (2 : ℝ) ^ k * (Ck + ‖w₀‖ ^ k * C₀) * Real.exp (B * |w₀.im|) *
          Real.exp (B * |z.im|) := by ring

/-- Uniqueness of entire extension: two functions in `IsGelfandShilovEntireOn` that agree on
$\mathbb{R}$ are equal on all of $\mathbb{C}$. -/
theorem eq_of_isGelfandShilovEntireOn_of_eq_on_reals {B₁ B₂ : ℝ}
    {F₁ F₂ : ℂ → ℂ} (h₁ : IsGelfandShilovEntireOn B₁ F₁) (h₂ : IsGelfandShilovEntireOn B₂ F₂)
    (heq : ∀ x : ℝ, F₁ x = F₂ x) : F₁ = F₂ := by
  have hp₁ : IsPaleyWienerEntire (B₁ / (2 * Real.pi)) F₁ := by
    simpa using (isGelfandShilovEntireOn_iff_isRapidPaleyWiener.mp h₁) 0
  have hp₂ : IsPaleyWienerEntire (B₂ / (2 * Real.pi)) F₂ := by
    simpa using (isGelfandShilovEntireOn_iff_isRapidPaleyWiener.mp h₂) 0
  exact hp₁.eq_of_forall_ofReal_eq hp₂ heq

/-- Fixed-bandwidth Gel'fand--Shilov predicate $\varphi \in \mathcal{Z}_B(\mathbb{R})$: $\varphi$ is
the restriction to $\mathbb{R}$ of an entire function in `IsGelfandShilovEntireOn B`. -/
def IsGelfandShilovZOn (B : ℝ) (φ : ℝ → ℂ) : Prop :=
  ∃ F : ℂ → ℂ, IsGelfandShilovEntireOn B F ∧ ∀ x : ℝ, F x = φ x

/-- Unfolding characterization of `IsGelfandShilovZOn B φ`. -/
@[simp, grind =]
theorem isGelfandShilovZOn_iff {B : ℝ} {φ : ℝ → ℂ} :
    IsGelfandShilovZOn B φ ↔
      ∃ F : ℂ → ℂ, IsGelfandShilovEntireOn B F ∧ ∀ x : ℝ, F x = φ x := Iff.rfl

/-- The constant function $1$ on $\mathbb{R}$ does not belong to `IsGelfandShilovZOn B` for any
$B \in \mathbb{R}$. -/
theorem not_isGelfandShilovZOn_const_one (B : ℝ) :
    ¬ IsGelfandShilovZOn B (fun _ : ℝ ↦ (1 : ℂ)) := by
  rintro ⟨F, ⟨_, hb⟩, heq⟩
  obtain ⟨C, _, hC1⟩ := hb 1
  have hx := hC1 ((C + 1 : ℝ) : ℂ)
  rw [heq (C + 1)] at hx
  simp only [pow_one, norm_one, mul_one, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_im,
    abs_zero, mul_zero, Real.exp_zero] at hx
  linarith [le_abs_self (C + 1)]

/-- Existential Gel'fand--Shilov predicate $\varphi \in \mathcal{Z}(\mathbb{R}) = \bigcup_{B \ge 0}
\mathcal{Z}_B(\mathbb{R})$. -/
def IsGelfandShilovZ (φ : ℝ → ℂ) : Prop := ∃ B ≥ 0, IsGelfandShilovZOn B φ

/-- Unfolding characterization of `IsGelfandShilovZ φ`. -/
@[simp, grind =]
theorem isGelfandShilovZ_iff {φ : ℝ → ℂ} :
    IsGelfandShilovZ φ ↔ ∃ B ≥ 0, IsGelfandShilovZOn B φ := Iff.rfl

/-- Monotonicity of `IsGelfandShilovZOn` in the bandwidth parameter $B_1 \le B_2$. -/
lemma IsGelfandShilovZOn.mono {B₁ B₂ : ℝ} {φ : ℝ → ℂ} (hφ : IsGelfandShilovZOn B₁ φ)
    (hB : B₁ ≤ B₂) : IsGelfandShilovZOn B₂ φ := by
  obtain ⟨F, hF, heq⟩ := hφ
  exact ⟨F, hF.mono hB, heq⟩

/-- The zero function satisfies `IsGelfandShilovZOn B` for every $B \in \mathbb{R}$. -/
lemma isGelfandShilovZOn_zero (B : ℝ) : IsGelfandShilovZOn B 0 :=
  ⟨0, isGelfandShilovEntireOn_zero B, fun _ ↦ rfl⟩

/-- Pointwise addition preserves `IsGelfandShilovZOn B`. -/
lemma IsGelfandShilovZOn.add {B : ℝ} {φ₁ φ₂ : ℝ → ℂ}
    (h₁ : IsGelfandShilovZOn B φ₁) (h₂ : IsGelfandShilovZOn B φ₂) :
    IsGelfandShilovZOn B (φ₁ + φ₂) := by
  obtain ⟨F₁, hF₁, heq₁⟩ := h₁
  obtain ⟨F₂, hF₂, heq₂⟩ := h₂
  exact ⟨F₁ + F₂, hF₁.add hF₂, fun x ↦ by simp [heq₁ x, heq₂ x]⟩

/-- Complex scalar multiplication preserves `IsGelfandShilovZOn B`. -/
lemma IsGelfandShilovZOn.smul (c : ℂ) {B : ℝ} {φ : ℝ → ℂ} (hφ : IsGelfandShilovZOn B φ) :
    IsGelfandShilovZOn B (c • φ) := by
  obtain ⟨F, hF, heq⟩ := hφ
  exact ⟨c • F, hF.smul c, fun x ↦ by simp [heq x]⟩

/-- Pointwise subtraction preserves `IsGelfandShilovZOn B`. -/
lemma IsGelfandShilovZOn.sub {B : ℝ} {φ₁ φ₂ : ℝ → ℂ}
    (h₁ : IsGelfandShilovZOn B φ₁) (h₂ : IsGelfandShilovZOn B φ₂) :
    IsGelfandShilovZOn B (φ₁ - φ₂) := by
  have heq : φ₁ - φ₂ = φ₁ + (-1 : ℂ) • φ₂ := by ext x; simp [sub_eq_add_neg]
  rw [heq]; exact h₁.add (h₂.smul (-1))

/-- Pointwise multiplication closure of `IsGelfandShilovZOn` with bandwidth addition $B_1 + B_2$. -/
theorem IsGelfandShilovZOn.mul {B₁ B₂ : ℝ} {φ₁ φ₂ : ℝ → ℂ}
    (h₁ : IsGelfandShilovZOn B₁ φ₁) (h₂ : IsGelfandShilovZOn B₂ φ₂) :
    IsGelfandShilovZOn (B₁ + B₂) (φ₁ * φ₂) := by
  obtain ⟨F₁, hF₁, heq₁⟩ := h₁
  obtain ⟨F₂, hF₂, heq₂⟩ := h₂
  exact ⟨F₁ * F₂, hF₁.mul hF₂, fun x ↦ by simp [heq₁ x, heq₂ x]⟩

/-- Pointwise multiplication closure of `IsGelfandShilovZ`. -/
theorem IsGelfandShilovZ.mul {φ₁ φ₂ : ℝ → ℂ} (h₁ : IsGelfandShilovZ φ₁)
    (h₂ : IsGelfandShilovZ φ₂) : IsGelfandShilovZ (φ₁ * φ₂) := by
  obtain ⟨B₁, hB₁, hon₁⟩ := h₁
  obtain ⟨B₂, hB₂, hon₂⟩ := h₂
  exact ⟨B₁ + B₂, add_nonneg hB₁ hB₂, hon₁.mul hon₂⟩

/-- Real translation closure of `IsGelfandShilovZOn B` ($B \ge 0$). -/
theorem IsGelfandShilovZOn.comp_sub_real {B : ℝ} (hB : 0 ≤ B) {φ : ℝ → ℂ}
    (hφ : IsGelfandShilovZOn B φ) (t : ℝ) :
    IsGelfandShilovZOn B (fun x : ℝ ↦ φ (x - t)) := by
  obtain ⟨F, hF, heq⟩ := hφ
  refine ⟨fun z : ℂ ↦ F (z - t), hF.comp_sub_const hB (t : ℂ), fun x ↦ ?_⟩
  dsimp only
  rw [← Complex.ofReal_sub, heq]

/-- Real translation closure of `IsGelfandShilovZ`. -/
theorem IsGelfandShilovZ.comp_sub_real {φ : ℝ → ℂ} (hφ : IsGelfandShilovZ φ) (t : ℝ) :
    IsGelfandShilovZ (fun x : ℝ ↦ φ (x - t)) := by
  obtain ⟨B, hB, hon⟩ := hφ
  exact ⟨B, hB, hon.comp_sub_real hB t⟩

/-- Complex shift restriction: for any entire $F \in \mathcal{Z}_B(\mathbb{C})$ ($B \ge 0$) and any
$w_0 \in \mathbb{C}$, $x \mapsto F(x - w_0)$ belongs to `IsGelfandShilovZOn B`. -/
theorem IsGelfandShilovEntireOn.isGelfandShilovZOn_sub_const {B : ℝ} (hB : 0 ≤ B) {F : ℂ → ℂ}
    (hF : IsGelfandShilovEntireOn B F) (w₀ : ℂ) :
    IsGelfandShilovZOn B (fun x : ℝ ↦ F ((x : ℂ) - w₀)) :=
  ⟨fun z : ℂ ↦ F (z - w₀), hF.comp_sub_const hB w₀, fun _ ↦ rfl⟩

/-- The complex vector space $\mathcal{Z}(\mathbb{R})$ as a `Submodule ℂ (ℝ → ℂ)`. -/
noncomputable def gelfandShilovZSubmodule : Submodule ℂ (ℝ → ℂ) where
  carrier := {φ | IsGelfandShilovZ φ}
  zero_mem' := ⟨0, le_rfl, isGelfandShilovZOn_zero 0⟩
  add_mem' h₁ h₂ := by
    change IsGelfandShilovZ _ at h₁ h₂ ⊢
    obtain ⟨B₁, hB₁, hon₁⟩ := h₁
    obtain ⟨B₂, _, hon₂⟩ := h₂
    exact ⟨max B₁ B₂, le_trans hB₁ (le_max_left _ _),
      (hon₁.mono (le_max_left _ _)).add (hon₂.mono (le_max_right _ _))⟩
  smul_mem' c _ hφ := by
    change IsGelfandShilovZ _ at hφ ⊢
    obtain ⟨B, hB, hon⟩ := hφ
    exact ⟨B, hB, hon.smul c⟩

/-- Membership in `gelfandShilovZSubmodule` is equivalent to `IsGelfandShilovZ`. -/
@[simp, grind =]
theorem mem_gelfandShilovZSubmodule_iff {φ : ℝ → ℂ} :
    φ ∈ gelfandShilovZSubmodule ↔ IsGelfandShilovZ φ := Iff.rfl

/-- Type alias for the Gel'fand--Shilov space $\mathcal{Z}(\mathbb{R})$. -/
abbrev GelfandShilovZ : Type := gelfandShilovZSubmodule

/-- Canonical $\mathbb{C}$-linear embedding $\mathcal{Z}(\mathbb{R}) \hookrightarrow
\mathcal{S}(\mathbb{R}, \mathbb{C})$ into Schwartz space. -/
noncomputable def gelfandShilovZToSchwartzLM : GelfandShilovZ →ₗ[ℂ] 𝓢(ℝ, ℂ) where
  toFun φ :=
    let hB := φ.property.choose_spec.1
    let hF := φ.property.choose_spec.2
    let hR : 0 ≤ φ.property.choose / (2 * Real.pi) := div_nonneg hB Real.two_pi_pos.le
    let hrap := isGelfandShilovEntireOn_iff_isRapidPaleyWiener.mp hF.choose_spec.1
    have heq_fn : (schwartzOfRapidPaleyWiener hR hrap : ℝ → ℂ) = φ.val :=
      funext hF.choose_spec.2
    ⟨φ.val, heq_fn ▸ (schwartzOfRapidPaleyWiener hR hrap).smooth',
      fun k n ↦ by
        obtain ⟨C, hC⟩ := (schwartzOfRapidPaleyWiener hR hrap).decay' k n
        exact ⟨C, fun x ↦ heq_fn ▸ hC x⟩⟩
  map_add' _ _ := by ext x; rfl
  map_smul' _ _ := by ext x; rfl

/-- Evaluating `gelfandShilovZToSchwartzLM φ` at $x \in \mathbb{R}$ gives $\varphi(x)$. -/
@[simp, grind =]
theorem gelfandShilovZToSchwartzLM_apply (φ : GelfandShilovZ) (x : ℝ) :
    gelfandShilovZToSchwartzLM φ x = (φ : ℝ → ℂ) x := rfl

/-- Definitional unfolding of the underlying function of `gelfandShilovZToSchwartzLM`. -/
lemma gelfandShilovZToSchwartzLM_def (φ : GelfandShilovZ) :
    (gelfandShilovZToSchwartzLM φ : ℝ → ℂ) = (φ : ℝ → ℂ) := rfl

/-- The canonical linear embedding `gelfandShilovZToSchwartzLM` into Schwartz space is
injective. -/
theorem injective_gelfandShilovZToSchwartzLM :
    Function.Injective gelfandShilovZToSchwartzLM := fun φ₁ φ₂ h ↦ by
  ext x
  exact congr_fun (congr_arg DFunLike.coe h) x

/-- Entire Fourier--Laplace extension
$F_{B, \psi}(z) = (2\pi)^{-1/2} \int_{-B}^B \psi(x) \mathrm{e}^{-\mathrm{i} z x}\,\mathrm{d}x$
associated with a function $\psi : \mathbb{R} \to \mathbb{C}$ on $[-B, B]$. -/
noncomputable def unitaryFourierEntire (B : ℝ) (ψ : ℝ → ℂ) (z : ℂ) : ℂ :=
  ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ * fourierLaplaceInterval B ψ (z / (2 * Real.pi))

/-- Definitional unfolding of `unitaryFourierEntire`. -/
lemma unitaryFourierEntire_def (B : ℝ) (ψ : ℝ → ℂ) (z : ℂ) :
    unitaryFourierEntire B ψ z =
      ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ * fourierLaplaceInterval B ψ (z / (2 * Real.pi)) := rfl

/-- `unitaryFourierEntire B` vanishes on the zero function. -/
@[simp, grind =]
lemma unitaryFourierEntire_zero_right (B : ℝ) (z : ℂ) :
    unitaryFourierEntire B 0 z = 0 := by
  simp [unitaryFourierEntire_def]

/-- On the real axis, `unitaryFourierEntire B ψ x` agrees with `unitaryFourier ψ x` whenever
`IsSupportedInIcc B ψ`. -/
lemma unitaryFourierEntire_ofReal {B : ℝ} {ψ : ℝ → ℂ}
    (hψ_supp : IsSupportedInIcc B ψ) (x : ℝ) :
    unitaryFourierEntire B ψ x = unitaryFourier ψ x := by
  rw [unitaryFourierEntire_def, unitaryFourier_eq_fourier]
  congr 1
  have hcast : (x : ℂ) / (2 * (Real.pi : ℂ)) = ((x / (2 * Real.pi) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, fourierLaplaceInterval_ofReal_eq_fourier hψ_supp]

/-- Quantitative polynomial-exponential bound on `unitaryFourierEntire B ψ z` in terms of
`derivSupSeminorm 0 ψ` and `derivSupSeminorm N ψ` for smooth $\psi$ supported in $[-B, B]$
($B \ge 0$). -/
lemma norm_pow_mul_unitaryFourierEntire_le {B : ℝ} (hB : 0 ≤ B) {ψ : ℝ → ℂ}
    (hψ_smooth : ContDiff ℝ ∞ ψ) (hψ_supp : IsSupportedInIcc B ψ) (N : ℕ) (z : ℂ) :
    ‖z‖ ^ N * ‖unitaryFourierEntire B ψ z‖ ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * (4 * Real.pi) ^ N * (2 * B) *
        (derivSupSeminorm 0 ψ + (2 * Real.pi)⁻¹ ^ N * derivSupSeminorm N ψ) *
        Real.exp (B * |z.im|) := by
  let ζ : ℂ := z / (2 * Real.pi)
  have hz_norm : ‖z‖ = 2 * Real.pi * ‖ζ‖ := by
    dsimp [ζ]; rw [norm_div, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, mul_div_cancel₀ _ Real.two_pi_pos.ne']
  have hz_im : 2 * Real.pi * B * |ζ.im| = B * |z.im| := by
    have him : ζ.im = z.im / (2 * Real.pi) := by
      dsimp [ζ]
      have hc : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
      rw [hc, div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.im_ofReal_mul]; ring
    rw [him, abs_div, abs_of_pos Real.two_pi_pos]; field_simp [Real.two_pi_pos.ne']
  have hpw := one_add_norm_pow_mul_fourierLaplaceInterval_le hB hψ_supp
    (hψ_smooth.of_le (by simp) : ContDiff ℝ N ψ) ζ
  rw [hz_im] at hpw
  have hint_le : ∀ m : ℕ, (∫ x in Icc (-B) B, ‖iteratedDeriv m ψ x‖) ≤
      2 * B * derivSupSeminorm m ψ := fun m ↦ by
    have hcm : Continuous (fun x : ℝ ↦ ‖iteratedDeriv m ψ x‖) :=
      continuous_norm.comp ((contDiff_top_iteratedDeriv hψ_smooth m).continuous)
    have hm := setIntegral_mono_on (s := Icc (-B) B)
      (hcm.continuousOn.integrableOn_compact isCompact_Icc)
      (integrableOn_const (μ := volume) (C := derivSupSeminorm m ψ)
        (hs := (measure_Icc_lt_top (a := -B) (b := B)).ne))
      measurableSet_Icc fun x _ ↦
        norm_iteratedDeriv_le_derivSupSeminorm hψ_smooth hψ_supp.hasCompactSupport m x
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul] at hm
    exact hm.trans_eq (by ring)
  have hpow_le : ‖z‖ ^ N ≤ (2 * Real.pi) ^ N * (1 + ‖ζ‖) ^ N := by
    rw [hz_norm, mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (by linarith) N) (by positivity)
  have h4pi : (2 * Real.pi) ^ N * (2 : ℝ) ^ N = (4 * Real.pi) ^ N := by rw [← mul_pow]; ring_nf
  have hF_norm : ‖unitaryFourierEntire B ψ z‖ =
      (Real.sqrt (2 * Real.pi))⁻¹ * ‖fourierLaplaceInterval B ψ ζ‖ := by
    rw [unitaryFourierEntire_def]
    dsimp [ζ]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [hF_norm]
  calc ‖z‖ ^ N * ((Real.sqrt (2 * Real.pi))⁻¹ * ‖fourierLaplaceInterval B ψ ζ‖)
    _ ≤ ((2 * Real.pi) ^ N * (1 + ‖ζ‖) ^ N) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * ‖fourierLaplaceInterval B ψ ζ‖) :=
      mul_le_mul_of_nonneg_right hpow_le (by positivity)
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * (2 * Real.pi) ^ N *
          ((1 + ‖ζ‖) ^ N * ‖fourierLaplaceInterval B ψ ζ‖) := by ring
    _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (2 * Real.pi) ^ N *
          ((2 : ℝ) ^ N * ((∫ x in Icc (-B) B, ‖iteratedDeriv 0 ψ x‖) +
            (2 * Real.pi)⁻¹ ^ N * ∫ x in Icc (-B) B, ‖iteratedDeriv N ψ x‖) *
            Real.exp (B * |z.im|)) :=
      mul_le_mul_of_nonneg_left hpw (by positivity)
    _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (4 * Real.pi) ^ N * (2 * B) *
          (derivSupSeminorm 0 ψ + (2 * Real.pi)⁻¹ ^ N * derivSupSeminorm N ψ) *
          Real.exp (B * |z.im|) := by
      have hcomb : (∫ x in Icc (-B) B, ‖iteratedDeriv 0 ψ x‖) +
          (2 * Real.pi)⁻¹ ^ N * ∫ x in Icc (-B) B, ‖iteratedDeriv N ψ x‖ ≤
          2 * B * (derivSupSeminorm 0 ψ + (2 * Real.pi)⁻¹ ^ N * derivSupSeminorm N ψ) := by
        linarith [hint_le 0, mul_le_mul_of_nonneg_left (hint_le N)
          (by positivity : 0 ≤ (2 * Real.pi)⁻¹ ^ N)]
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcomb
          (by positivity : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (2 * Real.pi) ^ N * (2 : ℝ) ^ N))
        (Real.exp_nonneg (B * |z.im|))
      calc _ = (Real.sqrt (2 * Real.pi))⁻¹ * (2 * Real.pi) ^ N * (2 : ℝ) ^ N *
            ((∫ x in Icc (-B) B, ‖iteratedDeriv 0 ψ x‖) +
              (2 * Real.pi)⁻¹ ^ N * ∫ x in Icc (-B) B, ‖iteratedDeriv N ψ x‖) *
            Real.exp (B * |z.im|) := by ring
        _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (2 * Real.pi) ^ N * (2 : ℝ) ^ N *
              (2 * B * (derivSupSeminorm 0 ψ + (2 * Real.pi)⁻¹ ^ N * derivSupSeminorm N ψ)) *
              Real.exp (B * |z.im|) := hm
        _ = (Real.sqrt (2 * Real.pi))⁻¹ * (4 * Real.pi) ^ N * (2 * B) *
              (derivSupSeminorm 0 ψ + (2 * Real.pi)⁻¹ ^ N * derivSupSeminorm N ψ) *
              Real.exp (B * |z.im|) := by
          rw [mul_assoc ((Real.sqrt (2 * Real.pi))⁻¹) ((2 * Real.pi) ^ N) ((2 : ℝ) ^ N), h4pi]
          ring

/-- For $B \ge 0$ and smooth $\psi : \mathbb{R} \to \mathbb{C}$ supported in $[-B, B]$, the
entire extension `unitaryFourierEntire B ψ` satisfies `IsGelfandShilovEntireOn B`. -/
lemma isGelfandShilovEntireOn_unitaryFourierEntire {B : ℝ} (hB : 0 ≤ B) {ψ : ℝ → ℂ}
    (hψ_smooth : ContDiff ℝ ∞ ψ) (hψ_supp : IsSupportedInIcc B ψ) :
    IsGelfandShilovEntireOn B (unitaryFourierEntire B ψ) := by
  refine ⟨?_, fun k ↦ ?_⟩
  · exact ((differentiable_fourierLaplaceInterval B ψ).comp
      (differentiable_id.div_const _)).const_mul _
  · have h0_nn := derivSupSeminorm_nonneg hψ_smooth hψ_supp.hasCompactSupport 0
    have hk_nn := derivSupSeminorm_nonneg hψ_smooth hψ_supp.hasCompactSupport k
    refine ⟨(Real.sqrt (2 * Real.pi))⁻¹ * (4 * Real.pi) ^ k * (2 * B) *
      (derivSupSeminorm 0 ψ + (2 * Real.pi)⁻¹ ^ k * derivSupSeminorm k ψ), by positivity,
      norm_pow_mul_unitaryFourierEntire_le hB hψ_smooth hψ_supp k⟩

/-- Forward unitary Fourier Paley--Wiener theorem: if $\psi \in C^\infty(\mathbb{R}, \mathbb{C})$ is
supported in $[-B, B]$ ($B \ge 0$), then `unitaryFourier ψ` belongs to `IsGelfandShilovZOn B`. -/
theorem isGelfandShilovZOn_unitaryFourier {B : ℝ} (hB : 0 ≤ B) {ψ : ℝ → ℂ}
    (hψ_smooth : ContDiff ℝ ∞ ψ) (hψ_supp : IsSupportedInIcc B ψ) :
    IsGelfandShilovZOn B (unitaryFourier ψ) :=
  ⟨unitaryFourierEntire B ψ,
    isGelfandShilovEntireOn_unitaryFourierEntire hB hψ_smooth hψ_supp,
    unitaryFourierEntire_ofReal hψ_supp⟩

/-- Non-zero positive witness for `IsGelfandShilovEntireOn 2` given by the entire unitary
Fourier--Laplace extension of `posBump12`. -/
theorem isGelfandShilovEntireOn_two_unitaryFourierEntire_posBump12 :
    IsGelfandShilovEntireOn 2 (unitaryFourierEntire 2 posBump12) :=
  isGelfandShilovEntireOn_unitaryFourierEntire (by norm_num) contDiff_posBump12
    isSupportedInIcc_two_posBump12

/-- Non-zero positive witness for `IsGelfandShilovZOn 2` given by `unitaryFourier posBump12`. -/
theorem isGelfandShilovZOn_two_unitaryFourier_posBump12 :
    IsGelfandShilovZOn 2 (unitaryFourier posBump12) :=
  isGelfandShilovZOn_unitaryFourier (by norm_num) contDiff_posBump12
    isSupportedInIcc_two_posBump12

/-- The unitary Fourier transform of `posBump12` is nonzero at $0$. -/
lemma unitaryFourier_posBump12_zero_ne_zero : unitaryFourier posBump12 0 ≠ 0 := by
  rw [unitaryFourier_def]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]
  refine mul_ne_zero (inv_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr Real.two_pi_pos).ne')) ?_
  have h := oneSidedLaplace_posBump12_zero_ne_zero
  rw [oneSidedLaplace_eq_integral_of_isSupportedOnIcc zero_lt_one isSupportedOnIcc_posBump12] at h
  simpa using h

/-- Non-triviality of `gelfandShilovZSubmodule` (and hence `GelfandShilovZ`). -/
instance instNontrivialGelfandShilovZSubmodule : Nontrivial gelfandShilovZSubmodule :=
  ⟨⟨⟨unitaryFourier posBump12, 2, by norm_num, isGelfandShilovZOn_two_unitaryFourier_posBump12⟩,
    0, fun h ↦ unitaryFourier_posBump12_zero_ne_zero (congr_fun (congr_arg Subtype.val h) 0)⟩⟩

end PaleyWiener

end GelfandShilovZ
