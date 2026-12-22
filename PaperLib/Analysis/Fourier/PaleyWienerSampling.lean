module

public import PaperLib.Analysis.Gabor.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Convolution
import TauCeti.Analysis.Fourier.SineCosineSeries
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Paley–Wiener Spaces and Whittaker–Shannon–Nyquist Sampling Uniqueness

On $\mathbb{R}$ equipped with Lebesgue measure, the ordinary-frequency unitary $L^2$ Fourier
transform $\mathcal{F} = \mathrm{Lp.fourierTransformₗᵢ}\;\mathbb{R}\;\mathbb{C}$ acts on
$L^1(\mathbb{R}, \mathbb{C}) \cap L^2(\mathbb{R}, \mathbb{C})$ by
$(\mathcal{F} f)(\xi) = \int_{\mathbb{R}} e^{-2\pi i x \xi} f(x)\,\mathrm{d}x$.
A function $f \in L^2(\mathbb{R}, \mathbb{C})$ belongs to the *Paley–Wiener space*
$\mathrm{PW}^2_B$ (`MeasureTheory.Lp.IsPaleyWiener B f`) if $\mathcal{F} f$ vanishes almost
everywhere on $\{\xi \in \mathbb{R} : |\xi| > B\}$.

This module develops:
1. The $L^2$ predicate `Lp.IsPaleyWiener`, its complex subspace `Lp.paleyWienerSubspace`, the
   pointwise predicate `IsPaleyWiener`, and separating positive/negative witnesses.
2. Spectral $L^1$ integrability, the canonical entire extension `Lp.paleyWienerExt` with its
   holomorphy, exponential-type bound
   $\|F(z)\| \le \sqrt{2B}\,\|f\|_{L^2}\,e^{2\pi B |\mathrm{Im}\, z|}$, and continuous
   representative uniqueness.
3. Bandwidth stability under translation (`Gabor.translateLp`), modulation (`Gabor.modulateLp`),
   dilation (`Lp.dilateLinearIsometryEquiv`), frequency multipliers, complex conjugation,
   pointwise multiplication, and squared modulus (doubling bandwidth $B \mapsto 2B$).
4. Whittaker–Shannon–Nyquist sampling uniqueness on $(2B)^{-1}\mathbb{Z}$ and magnitude sampling
   uniqueness on $(4B)^{-1}\mathbb{Z}$ via completeness of the trigonometric system on $[-B, B]$.

## Main declarations

* `MeasureTheory.Lp.IsPaleyWiener`, `MeasureTheory.Lp.paleyWienerSubspace`,
  `MeasureTheory.IsPaleyWiener`, `MeasureTheory.Lp.paleyWienerExt`
* `MeasureTheory.Lp.IsPaleyWiener.integrable_fourier`,
  `MeasureTheory.Lp.IsPaleyWiener.paleyWienerExt_real_eq_fourierInv`,
  `MeasureTheory.Lp.IsPaleyWiener.coeFn_ae_eq_paleyWienerExt`,
  `MeasureTheory.Lp.differentiable_paleyWienerExt`,
  `MeasureTheory.Lp.norm_paleyWienerExt_le`,
  `MeasureTheory.Lp.IsPaleyWiener.exists_entire_ae_eq`,
  `MeasureTheory.Lp.IsPaleyWiener.exists_continuous_ae_eq`,
  `MeasureTheory.Lp.IsPaleyWiener.eq_of_paleyWienerExt_eq`,
  `MeasureTheory.IsPaleyWiener.eq_paleyWienerExt_of_continuous`,
  `MeasureTheory.IsPaleyWiener.exists_entire_extension`
* `MeasureTheory.Lp.fourierTransform_dilateLinearIsometryEquiv`,
  `MeasureTheory.Lp.IsPaleyWiener.translate`, `MeasureTheory.Lp.IsPaleyWiener.modulate`,
  `MeasureTheory.Lp.IsPaleyWiener.dilate`, `MeasureTheory.Lp.IsPaleyWiener.mul_fourier`,
  `MeasureTheory.IsPaleyWiener.conj`, `MeasureTheory.IsPaleyWiener.integrable_mul`,
  `MeasureTheory.IsPaleyWiener.memLp_two_mul`, `MeasureTheory.IsPaleyWiener.mul`,
  `MeasureTheory.IsPaleyWiener.mul_star`, `MeasureTheory.IsPaleyWiener.norm_sq`
* `MeasureTheory.paleyWiener_eq_zero_of_samples_eq_zero`,
  `MeasureTheory.paleyWiener_eq_of_samples_eq`,
  `MeasureTheory.paleyWiener_norm_eq_of_samples_eq`
* `MeasureTheory.exists_nonzero_lp_isPaleyWiener`, `MeasureTheory.exists_nonzero_isPaleyWiener`,
  `MeasureTheory.not_isPaleyWiener_gaussian`, `MeasureTheory.exists_not_lp_isPaleyWiener`

## References

* Václav Pavlíček, Ayush Bhandari, *Sparse Sampling in Fractional Fourier Domain: Recovery
  Guarantees and Cram\'er-Rao Bounds*, arXiv:2404.18850 (2024) (source licensed under CC BY
  4.0).
-/

public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Convolution Topology

namespace MeasureTheory

section Helpers

private lemma lt_abs_of_not_mem_Icc {B ξ : ℝ} (hξ : ξ ∉ Icc (-B) B) : B < |ξ| := by
  by_cases hB : 0 ≤ B
  · rw [mem_Icc, ← abs_le] at hξ
    exact lt_of_not_ge hξ
  · exact lt_of_lt_of_le (lt_of_not_ge hB) (abs_nonneg ξ)

private lemma coeFn_fourierInv_toLp {g : ℝ → ℂ} (hg : Integrable g volume)
    (hg₂ : MemLp g 2 volume) :
    (⇑((Lp.fourierTransformₗᵢ ℝ ℂ).symm (hg₂.toLp g)) : ℝ → ℂ) =ᵐ[volume] 𝓕⁻ g := by
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq _ hg.continuous_fourierInv.locallyIntegrable
    fun φ ↦ ?_
  change ((𝓕⁻ (hg₂.toLp g) : Lp ℂ 2 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)) φ = _
  rw [← Lp.fourierInv_toTemperedDistribution_eq]
  exact Lp.fourierInv_toTemperedDistribution_apply _ hg hg₂.coeFn_toLp φ

private lemma coeFn_fourier_eq_of_ae_eq_fourierInv {u : Lp ℂ 2 (volume : Measure ℝ)}
    {h : ℝ → ℂ} (hh : Integrable h volume) (hu : (u : ℝ → ℂ) =ᵐ[volume] 𝓕⁻ h) :
    (⇑(Lp.fourierTransformₗᵢ ℝ ℂ u) : ℝ → ℂ) =ᵐ[volume] h := by
  have hdist : (u : 𝓢'(ℝ, ℂ)) =
      𝓕⁻ ((hh.toL1 h : Lp ℂ 1 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)) := by
    ext φ
    rw [Lp.fourierInv_toTemperedDistribution_apply _ hh hh.coeFn_toL1,
      Lp.toTemperedDistribution_apply]
    refine integral_congr_ae (hu.mono fun x hx ↦ by simp only [hx])
  have hFdist : ((Lp.fourierTransformₗᵢ ℝ ℂ u : Lp ℂ 2 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)) =
      ((hh.toL1 h : Lp ℂ 1 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)) := by
    change ((𝓕 u : Lp ℂ 2 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)) = _
    rw [← Lp.fourier_toTemperedDistribution_eq, hdist, FourierTransform.fourier_fourierInv_eq]
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq _ hh.locallyIntegrable fun φ ↦ ?_
  rw [hFdist, Lp.toTemperedDistribution_apply]
  exact integral_congr_ae (hh.coeFn_toL1.mono fun x hx ↦ by simp only [hx])

private lemma lp_norm_sq_eq_integral_norm_sq (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖g‖ ^ 2 = ∫ x : ℝ, ‖g x‖ ^ 2 := by
  have hre : ‖g‖ ^ 2 = RCLike.re ⟪g, g⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) g).symm
  rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner g g)]
  exact integral_congr_ae (.of_forall fun x ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (g x))

private lemma norm_exp_two_pi_I_mul (z : ℂ) (ξ : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * z * (ξ : ℂ))‖ =
      Real.exp (-(2 * Real.pi * z.im * ξ)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

private lemma norm_exp_two_pi_I_mul_le {B : ℝ} {z : ℂ} {ξ : ℝ} (hξ : ξ ∈ Icc (-B) B) :
    ‖Complex.exp (2 * Real.pi * Complex.I * z * (ξ : ℂ))‖ ≤
      Real.exp (2 * Real.pi * B * |z.im|) := by
  rw [norm_exp_two_pi_I_mul]
  refine Real.exp_le_exp.mpr ?_
  have habs : |ξ| ≤ B := abs_le.mpr hξ
  have h1 : -(2 * Real.pi * z.im * ξ) ≤ |-(2 * Real.pi * z.im * ξ)| := le_abs_self _
  have h2 : |-(2 * Real.pi * z.im * ξ)| = 2 * Real.pi * |z.im| * |ξ| := by
    rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos]
  calc -(2 * Real.pi * z.im * ξ) ≤ 2 * Real.pi * |z.im| * |ξ| := h2 ▸ h1
    _ ≤ 2 * Real.pi * |z.im| * B := by gcongr
    _ = 2 * Real.pi * B * |z.im| := by ring

private lemma integrableOn_fourier_Icc (B : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    IntegrableOn (Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ) (Icc (-B) B) volume := by
  have : Fact (volume (Icc (-B) B) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
  exact ((Lp.memLp (Lp.fourierTransformₗᵢ ℝ ℂ f)).restrict (Icc (-B) B)).integrable one_le_two

private lemma integrableOn_fourier_mul_exp (B : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) (z : ℂ) :
    Integrable (fun ξ : ℝ ↦ (Lp.fourierTransformₗᵢ ℝ ℂ f ξ) *
      Complex.exp (2 * Real.pi * Complex.I * z * (ξ : ℂ))) (volume.restrict (Icc (-B) B)) := by
  have hf := integrableOn_fourier_Icc B f
  refine (hf.norm.const_mul (Real.exp (2 * Real.pi * B * |z.im|))).mono'
    (hf.aestronglyMeasurable.mul
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with ξ hξ
  rw [norm_mul, mul_comm (Real.exp _)]
  gcongr
  exact norm_exp_two_pi_I_mul_le hξ

private lemma fourierInv_apply_eq (g : ℝ → ℂ) (x : ℝ) :
    𝓕⁻ g x = ∫ ξ : ℝ, g ξ * Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) := by
  rw [Real.fourierInv_eq']
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
  rw [mul_comm]
  congr 2
  push_cast
  ring

private lemma gaussian_pi_integrable_and_memLp :
    Integrable (fun x : ℝ ↦ Complex.exp (-(Real.pi * x ^ 2 : ℝ))) volume ∧
      MemLp (fun x : ℝ ↦ Complex.exp (-(Real.pi * x ^ 2 : ℝ))) 2 volume := by
  have hg_int : Integrable (fun x : ℝ ↦ Complex.exp (-(Real.pi * x ^ 2 : ℝ))) volume := by
    have h := integrable_cexp_quadratic (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos) 0 0
    refine h.congr (.of_forall fun x ↦ ?_)
    simp
  have hg_mem : MemLp (fun x : ℝ ↦ Complex.exp (-(Real.pi * x ^ 2 : ℝ))) 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm hg_int.aestronglyMeasurable).mpr ?_
    refine (integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 2 * Real.pi)).congr
      (.of_forall fun x ↦ ?_)
    simp only [Complex.norm_exp, ← Real.exp_natCast_mul]
    congr 1
    rw [← Complex.ofReal_neg, Complex.ofReal_re]
    push_cast
    ring
  exact ⟨hg_int, hg_mem⟩

end Helpers

/-! ### 1. Paley–Wiener Spaces on `L²(ℝ, ℂ)` and `ℝ → ℂ` -/

namespace Lp

/-- An element `f ∈ L²(ℝ, ℂ)` lies in the Paley–Wiener space `PW²_B` if its ordinary-frequency
`L²` Fourier transform `Lp.fourierTransformₗᵢ ℝ ℂ f` vanishes almost everywhere on
`{ξ : ℝ | B < |ξ|}`. -/
def IsPaleyWiener (B : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) : Prop :=
  ∀ᵐ ξ ∂volume, B < |ξ| → (Lp.fourierTransformₗᵢ ℝ ℂ f) ξ = 0

theorem isPaleyWiener_def (B : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    IsPaleyWiener B f = (∀ᵐ ξ ∂volume, B < |ξ| → (Lp.fourierTransformₗᵢ ℝ ℂ f) ξ = 0) := by
  unfold IsPaleyWiener; rfl

@[simp, grind =]
theorem isPaleyWiener_iff {B : ℝ} {f : Lp ℂ 2 (volume : Measure ℝ)} :
    IsPaleyWiener B f ↔ ∀ᵐ ξ ∂volume, B < |ξ| → (Lp.fourierTransformₗᵢ ℝ ℂ f) ξ = 0 := Iff.rfl

/-- Paley–Wiener membership is monotone in the bandwidth `B`. -/
theorem IsPaleyWiener.mono {B₁ B₂ : ℝ} (hB : B₁ ≤ B₂) {f : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : IsPaleyWiener B₁ f) : IsPaleyWiener B₂ f :=
  Filter.Eventually.mono hf fun _ hξ hlt ↦ hξ (lt_of_le_of_lt hB hlt)

theorem isPaleyWiener_zero (B : ℝ) : IsPaleyWiener B (0 : Lp ℂ 2 (volume : Measure ℝ)) := by
  rw [isPaleyWiener_iff, map_zero]
  filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with ξ hξ _
  exact hξ

theorem IsPaleyWiener.add {B : ℝ} {f g : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : IsPaleyWiener B f) (hg : IsPaleyWiener B g) : IsPaleyWiener B (f + g) := by
  rw [isPaleyWiener_iff, map_add]
  filter_upwards [hf, hg, Lp.coeFn_add (Lp.fourierTransformₗᵢ ℝ ℂ f)
    (Lp.fourierTransformₗᵢ ℝ ℂ g)] with ξ h1 h2 hadd hlt
  rw [hadd, Pi.add_apply, h1 hlt, h2 hlt, add_zero]

theorem IsPaleyWiener.neg {B : ℝ} {f : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : IsPaleyWiener B f) : IsPaleyWiener B (-f) := by
  rw [isPaleyWiener_iff, map_neg]
  filter_upwards [hf, Lp.coeFn_neg (Lp.fourierTransformₗᵢ ℝ ℂ f)] with ξ h1 hneg hlt
  rw [hneg, Pi.neg_apply, h1 hlt, neg_zero]

theorem IsPaleyWiener.sub {B : ℝ} {f g : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : IsPaleyWiener B f) (hg : IsPaleyWiener B g) : IsPaleyWiener B (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem IsPaleyWiener.smul {B : ℝ} (c : ℂ) {f : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : IsPaleyWiener B f) : IsPaleyWiener B (c • f) := by
  rw [isPaleyWiener_iff, map_smul]
  filter_upwards [hf, Lp.coeFn_smul c (Lp.fourierTransformₗᵢ ℝ ℂ f)] with ξ h1 hsmul hlt
  rw [hsmul, Pi.smul_apply, h1 hlt, smul_zero]

/-- Any `L²` function in `PW²_B` with negative bandwidth `B < 0` is zero. -/
theorem IsPaleyWiener.eq_zero_of_lt_zero {B : ℝ} (hB : B < 0)
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : IsPaleyWiener B f) : f = 0 := by
  apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective
  rw [map_zero]
  refine Lp.ext ?_
  filter_upwards [hf, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with ξ hξ h0
  exact (hξ (lt_of_lt_of_le hB (abs_nonneg ξ))).trans h0.symm

/-- The Paley–Wiener subspace `PW²_B` as a complex `Submodule` of `L²(ℝ, ℂ)`. -/
def paleyWienerSubspace (B : ℝ) : Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ)) where
  carrier := {f | IsPaleyWiener B f}
  add_mem' hf hg := hf.add hg
  zero_mem' := isPaleyWiener_zero B
  smul_mem' c _ hf := hf.smul c

@[simp, grind =]
theorem mem_paleyWienerSubspace {B : ℝ} {f : Lp ℂ 2 (volume : Measure ℝ)} :
    f ∈ paleyWienerSubspace B ↔ IsPaleyWiener B f := Iff.rfl

/-- `Lp.paleyWienerSubspace` is monotone in the bandwidth `B`. -/
theorem paleyWienerSubspace_mono {B₁ B₂ : ℝ} (hB : B₁ ≤ B₂) :
    paleyWienerSubspace B₁ ≤ paleyWienerSubspace B₂ := fun _ hf ↦ hf.mono hB

end Lp

/-- Pointwise Paley–Wiener predicate: `f : ℝ → ℂ` belongs to `PW²_B` if `f ∈ L²(ℝ, ℂ)` and its
`L²` equivalence class satisfies `Lp.IsPaleyWiener B`. -/
def IsPaleyWiener (B : ℝ) (f : ℝ → ℂ) : Prop :=
  ∃ hf : MemLp f 2 volume, Lp.IsPaleyWiener B (hf.toLp f)

theorem isPaleyWiener_def (B : ℝ) (f : ℝ → ℂ) :
    IsPaleyWiener B f = (∃ hf : MemLp f 2 volume, Lp.IsPaleyWiener B (hf.toLp f)) := by
  unfold IsPaleyWiener; rfl

/-- Every Paley–Wiener function `f : ℝ → ℂ` is square-integrable. -/
theorem IsPaleyWiener.memLp_two {B : ℝ} {f : ℝ → ℂ} (hf : IsPaleyWiener B f) :
    MemLp f 2 volume := hf.1

/-- Characterization of `IsPaleyWiener B f` via `Lp.IsPaleyWiener` for `f ∈ L²(ℝ, ℂ)`. -/
theorem isPaleyWiener_iff_lp {B : ℝ} {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    IsPaleyWiener B f ↔ Lp.IsPaleyWiener B (hf.toLp f) :=
  ⟨fun ⟨hf', h'⟩ ↦ by
    rwa [show hf.toLp f = hf'.toLp f from Lp.ext (hf.coeFn_toLp.trans hf'.coeFn_toLp.symm)],
    fun h ↦ ⟨hf, h⟩⟩

/-- Passing from `IsPaleyWiener B f` to `Lp.IsPaleyWiener B` on `hf.memLp_two.toLp f`. -/
theorem IsPaleyWiener.lp_isPaleyWiener {B : ℝ} {f : ℝ → ℂ} (hf : IsPaleyWiener B f) :
    Lp.IsPaleyWiener B (hf.memLp_two.toLp f) := (isPaleyWiener_iff_lp hf.memLp_two).mp hf

/-- Any representative of an `Lp.IsPaleyWiener B` class satisfies `IsPaleyWiener B`. -/
theorem Lp.IsPaleyWiener.isPaleyWiener_coeFn {B : ℝ} {f : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : Lp.IsPaleyWiener B f) : MeasureTheory.IsPaleyWiener B (f : ℝ → ℂ) := by
  refine (isPaleyWiener_iff_lp (Lp.memLp f)).mpr ?_
  rwa [Lp.toLp_coeFn f (Lp.memLp f)]

/-- For `f ∈ L¹(ℝ, ℂ) ∩ L²(ℝ, ℂ)`, `IsPaleyWiener B f` holds iff the pointwise Fourier integral
`𝓕 f` vanishes almost everywhere on `{ξ : ℝ | B < |ξ|}`. -/
theorem isPaleyWiener_iff_fourier {B : ℝ} {f : ℝ → ℂ}
    (hf : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    IsPaleyWiener B f ↔ ∀ᵐ ξ ∂volume, B < |ξ| → 𝓕 f ξ = 0 := by
  rw [isPaleyWiener_iff_lp hf₂, Lp.isPaleyWiener_iff]
  have hcoe : (⇑(Lp.fourierTransformₗᵢ ℝ ℂ (hf₂.toLp f)) : ℝ → ℂ) =ᵐ[volume] 𝓕 f :=
    hf.coeFn_fourier_toLp hf₂
  exact ⟨fun h ↦ by filter_upwards [h, hcoe] with ξ h1 h2 hlt; exact h2 ▸ h1 hlt,
    fun h ↦ by filter_upwards [h, hcoe] with ξ h1 h2 hlt; exact h2.symm ▸ h1 hlt⟩

/-- `IsPaleyWiener` is invariant under almost-everywhere equality. -/
theorem IsPaleyWiener.of_ae_eq {B : ℝ} {f g : ℝ → ℂ}
    (hf : IsPaleyWiener B f) (hfg : f =ᵐ[volume] g) : IsPaleyWiener B g := by
  have hg : MemLp g 2 volume := hf.memLp_two.ae_eq hfg
  refine ⟨hg, ?_⟩
  have hto : hg.toLp g = hf.memLp_two.toLp f :=
    Lp.ext (hg.coeFn_toLp.trans (hfg.symm.trans hf.memLp_two.coeFn_toLp.symm))
  rw [hto]
  exact hf.lp_isPaleyWiener

theorem isPaleyWiener_congr_ae {B : ℝ} {f g : ℝ → ℂ} (hfg : f =ᵐ[volume] g) :
    IsPaleyWiener B f ↔ IsPaleyWiener B g :=
  ⟨fun h ↦ h.of_ae_eq hfg, fun h ↦ h.of_ae_eq hfg.symm⟩

theorem IsPaleyWiener.mono {B₁ B₂ : ℝ} (hB : B₁ ≤ B₂) {f : ℝ → ℂ}
    (hf : IsPaleyWiener B₁ f) : IsPaleyWiener B₂ f :=
  ⟨hf.memLp_two, hf.lp_isPaleyWiener.mono hB⟩

@[simp]
theorem isPaleyWiener_zero (B : ℝ) : IsPaleyWiener B (0 : ℝ → ℂ) := by
  rw [isPaleyWiener_iff_lp (MemLp.zero (p := 2) (μ := volume)), MemLp.toLp_zero]
  exact Lp.isPaleyWiener_zero B

theorem IsPaleyWiener.add {B : ℝ} {f g : ℝ → ℂ}
    (hf : IsPaleyWiener B f) (hg : IsPaleyWiener B g) : IsPaleyWiener B (f + g) := by
  refine (isPaleyWiener_iff_lp (hf.memLp_two.add hg.memLp_two)).mpr ?_
  rw [MemLp.toLp_add hf.memLp_two hg.memLp_two]
  exact hf.lp_isPaleyWiener.add hg.lp_isPaleyWiener

theorem IsPaleyWiener.neg {B : ℝ} {f : ℝ → ℂ} (hf : IsPaleyWiener B f) :
    IsPaleyWiener B (-f) := by
  refine (isPaleyWiener_iff_lp hf.memLp_two.neg).mpr ?_
  rw [MemLp.toLp_neg]
  exact hf.lp_isPaleyWiener.neg

theorem IsPaleyWiener.sub {B : ℝ} {f g : ℝ → ℂ}
    (hf : IsPaleyWiener B f) (hg : IsPaleyWiener B g) : IsPaleyWiener B (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem IsPaleyWiener.smul {B : ℝ} (c : ℂ) {f : ℝ → ℂ} (hf : IsPaleyWiener B f) :
    IsPaleyWiener B (c • f) := by
  refine (isPaleyWiener_iff_lp (hf.memLp_two.const_smul c)).mpr ?_
  rw [MemLp.toLp_const_smul]
  exact hf.lp_isPaleyWiener.smul c

/-- Any Paley–Wiener function with negative bandwidth `B < 0` vanishes almost everywhere. -/
theorem IsPaleyWiener.ae_eq_zero_of_lt_zero {B : ℝ} (hB : B < 0) {f : ℝ → ℂ}
    (hf : IsPaleyWiener B f) : f =ᵐ[volume] 0 := by
  have hlp : hf.memLp_two.toLp f = 0 := hf.lp_isPaleyWiener.eq_zero_of_lt_zero hB
  exact hf.memLp_two.coeFn_toLp.symm.trans (hlp ▸ Lp.coeFn_zero ℂ 2 (volume : Measure ℝ))

/-! ### 2. Entire Holomorphic Extension and Continuous Representative -/

namespace Lp

/-- Every `f ∈ PW²_B` has an integrable `L²` Fourier transform `Lp.fourierTransformₗᵢ ℝ ℂ f`. -/
theorem IsPaleyWiener.integrable_fourier {B : ℝ} {f : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : IsPaleyWiener B f) : Integrable (Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ) volume := by
  have hintOn : IntegrableOn (Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ) (Icc (-B) B) volume :=
    integrableOn_fourier_Icc B f
  refine (hintOn.integrable_indicator measurableSet_Icc).congr ?_
  filter_upwards [hf] with ξ hξ
  by_cases hmem : ξ ∈ Icc (-B) B
  · exact Set.indicator_of_mem hmem _
  · rw [Set.indicator_of_notMem hmem]
    exact (hξ (lt_abs_of_not_mem_Icc hmem)).symm

/-- Canonical entire extension of an element `f ∈ L²(ℝ, ℂ)` truncated to bandwidth `B`:
`z ↦ ∫ ξ in [-B, B], (𝓕 f)(ξ) * exp (2π i z ξ)`. -/
def paleyWienerExt (B : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) (z : ℂ) : ℂ :=
  ∫ ξ in Icc (-B) B,
    (Lp.fourierTransformₗᵢ ℝ ℂ f ξ) * Complex.exp (2 * Real.pi * Complex.I * z * (ξ : ℂ))

theorem paleyWienerExt_def (B : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    paleyWienerExt B f = fun z : ℂ ↦ ∫ ξ in Icc (-B) B,
      (Lp.fourierTransformₗᵢ ℝ ℂ f ξ) * Complex.exp (2 * Real.pi * Complex.I * z * (ξ : ℂ)) := by
  unfold paleyWienerExt; rfl

@[simp, grind =]
theorem paleyWienerExt_apply (B : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) (z : ℂ) :
    paleyWienerExt B f z = ∫ ξ in Icc (-B) B,
      (Lp.fourierTransformₗᵢ ℝ ℂ f ξ) * Complex.exp (2 * Real.pi * Complex.I * z * (ξ : ℂ)) := by
  unfold paleyWienerExt; rfl

/-- On the real axis, `Lp.paleyWienerExt B f` agrees with the pointwise inverse Fourier integral
of `Lp.fourierTransformₗᵢ ℝ ℂ f` whenever `f ∈ PW²_B`. -/
theorem IsPaleyWiener.paleyWienerExt_real_eq_fourierInv {B : ℝ}
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : IsPaleyWiener B f) (x : ℝ) :
    paleyWienerExt B f (x : ℂ) = 𝓕⁻ (Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ) x := by
  rw [paleyWienerExt_apply, fourierInv_apply_eq, ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae ?_
  filter_upwards [hf] with ξ hξ
  by_cases hmem : ξ ∈ Icc (-B) B
  · exact Set.indicator_of_mem hmem _
  · rw [Set.indicator_of_notMem hmem, hξ (lt_abs_of_not_mem_Icc hmem), zero_mul]

/-- Every `f ∈ PW²_B` agrees almost everywhere on `ℝ` with the real restriction of
`Lp.paleyWienerExt B f`. -/
theorem IsPaleyWiener.coeFn_ae_eq_paleyWienerExt {B : ℝ}
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : IsPaleyWiener B f) :
    (f : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦ paleyWienerExt B f (x : ℂ) := by
  set fHat : Lp ℂ 2 (volume : Measure ℝ) := Lp.fourierTransformₗᵢ ℝ ℂ f
  have hinv := coeFn_fourierInv_toLp hf.integrable_fourier (Lp.memLp fHat)
  rw [Lp.toLp_coeFn fHat (Lp.memLp fHat), (Lp.fourierTransformₗᵢ ℝ ℂ).symm_apply_apply] at hinv
  exact hinv.trans (.of_forall fun x ↦ (hf.paleyWienerExt_real_eq_fourierInv x).symm)

/-- For every `B : ℝ` and `f ∈ L²(ℝ, ℂ)`, `Lp.paleyWienerExt B f` is an entire function on `ℂ`. -/
theorem differentiable_paleyWienerExt (B : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Differentiable ℂ (paleyWienerExt B f) := by
  by_cases hB : 0 ≤ B
  · intro z₀
    set μ : Measure ℝ := volume.restrict (Icc (-B) B)
    set fHat : ℝ → ℂ := (Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ)
    set F : ℂ → ℝ → ℂ := fun z ξ ↦ fHat ξ * Complex.exp (2 * Real.pi * Complex.I * z * (ξ : ℂ))
    set F' : ℂ → ℝ → ℂ := fun z ξ ↦
      fHat ξ * (Complex.exp (2 * Real.pi * Complex.I * z * (ξ : ℂ)) *
        (2 * Real.pi * Complex.I * (ξ : ℂ)))
    have hfHat_int : Integrable fHat μ := integrableOn_fourier_Icc B f
    have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) μ :=
      Filter.Eventually.of_forall fun z ↦ (integrableOn_fourier_mul_exp B f z).aestronglyMeasurable
    have hF_int : Integrable (F z₀) μ := integrableOn_fourier_mul_exp B f z₀
    have hF'_meas : AEStronglyMeasurable (F' z₀) μ :=
      hfHat_int.aestronglyMeasurable.mul
        (((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
          (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable)
    let C : ℝ := 2 * Real.pi * B * Real.exp (2 * Real.pi * B * (‖z₀‖ + 1))
    have h_bound : ∀ᵐ ξ ∂μ, ∀ z ∈ Metric.ball z₀ 1, ‖F' z ξ‖ ≤ C * ‖fHat ξ‖ := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with ξ hξ z hz
      have hξ_le : |ξ| ≤ B := abs_le.mpr hξ
      have hzim : |z.im| ≤ ‖z₀‖ + 1 := by
        have hd : dist z z₀ < 1 := Metric.mem_ball.mp hz
        calc |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
          _ = dist z 0 := (dist_zero_right z).symm
          _ ≤ dist z z₀ + dist z₀ 0 := dist_triangle z z₀ 0
          _ ≤ ‖z₀‖ + 1 := by rw [dist_zero_right]; linarith
      have hexp : ‖Complex.exp (2 * Real.pi * Complex.I * z * (ξ : ℂ))‖ ≤
          Real.exp (2 * Real.pi * B * (‖z₀‖ + 1)) :=
        (norm_exp_two_pi_I_mul_le hξ).trans (Real.exp_le_exp.mpr (by gcongr))
      have hcoeff : ‖(2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ))‖ ≤ 2 * Real.pi * B := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs]
        gcongr
      dsimp only [F', C]
      rw [norm_mul, norm_mul]
      calc ‖fHat ξ‖ * (‖Complex.exp (2 * Real.pi * Complex.I * z * (ξ : ℂ))‖ *
              ‖2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)‖)
          ≤ ‖fHat ξ‖ * (Real.exp (2 * Real.pi * B * (‖z₀‖ + 1)) * (2 * Real.pi * B)) := by
            gcongr
        _ = 2 * Real.pi * B * Real.exp (2 * Real.pi * B * (‖z₀‖ + 1)) * ‖fHat ξ‖ := by ring
    have h_diff : ∀ᵐ ξ ∂μ, ∀ z ∈ Metric.ball z₀ 1, HasDerivAt (F · ξ) (F' z ξ) z := by
      refine Filter.Eventually.of_forall fun ξ z _ ↦ ?_
      have hlin : HasDerivAt (fun w : ℂ ↦ 2 * Real.pi * Complex.I * w * (ξ : ℂ))
          (2 * Real.pi * Complex.I * (ξ : ℂ)) z := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using
          (hasDerivAt_id z).const_mul (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ))
      exact (hlin.cexp).const_mul (fHat ξ)
    exact ((hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ zero_lt_one)
      hF_meas hF_int hF'_meas h_bound (hfHat_int.norm.const_mul C) h_diff).2).differentiableAt
  · have hempty : Icc (-B) B = ∅ := Icc_eq_empty (by linarith)
    have hzero : paleyWienerExt B f = 0 := by ext z; simp [paleyWienerExt_apply, hempty]
    rw [hzero]; exact differentiable_const 0

/-- Exponential-type bound for `Lp.paleyWienerExt`:
`‖Lp.paleyWienerExt B f z‖ ≤ √(2B) · ‖f‖₂ · exp (2π B |Im z|)` for all `0 ≤ B` and `z ∈ ℂ`. -/
theorem norm_paleyWienerExt_le {B : ℝ} (hB : 0 ≤ B) (f : Lp ℂ 2 (volume : Measure ℝ)) (z : ℂ) :
    ‖paleyWienerExt B f z‖ ≤ Real.sqrt (2 * B) * ‖f‖ * Real.exp (2 * Real.pi * B * |z.im|) := by
  set μ : Measure ℝ := volume.restrict (Icc (-B) B)
  set fHat : Lp ℂ 2 (volume : Measure ℝ) := Lp.fourierTransformₗᵢ ℝ ℂ f
  have h1 : ‖paleyWienerExt B f z‖ ≤
      Real.exp (2 * Real.pi * B * |z.im|) * ∫ ξ in Icc (-B) B, ‖fHat ξ‖ := by
    rw [paleyWienerExt_apply, ← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
      (integrableOn_fourier_mul_exp B f z).norm
      ((integrableOn_fourier_Icc B f).norm.const_mul _) ?_)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with ξ hξ
    rw [norm_mul, mul_comm (Real.exp _)]
    gcongr
    exact norm_exp_two_pi_I_mul_le hξ
  have hcs : ∫ ξ in Icc (-B) B, ‖fHat ξ‖ ≤ Real.sqrt (2 * B) * ‖f‖ := by
    have : Fact (volume (Icc (-B) B) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
    have hconj : Real.HolderConjugate 2 2 := Real.HolderConjugate.two_two
    have hmem1 : MemLp (fun _ : ℝ ↦ (1 : ℝ)) (ENNReal.ofReal 2) μ := by
      simpa using memLp_const (μ := μ) (p := 2) (1 : ℝ)
    have hmem2 : MemLp (fun ξ : ℝ ↦ ‖fHat ξ‖) (ENNReal.ofReal 2) μ := by
      simpa using (Lp.memLp fHat).norm.restrict (Icc (-B) B)
    have hH := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
      (.of_forall fun _ ↦ zero_le_one) (.of_forall fun _ ↦ norm_nonneg _) hmem1 hmem2
    simp only [one_mul, one_rpow, integral_const, smul_eq_mul, mul_one] at hH
    have hμ : μ.real univ = 2 * B := by
      simp only [μ, measureReal_restrict_apply MeasurableSet.univ, univ_inter, Real.volume_real_Icc]
      rw [max_eq_left (by linarith)]
      ring
    rw [hμ, ← Real.sqrt_eq_rpow] at hH
    have hsq_le : ∫ ξ in Icc (-B) B, ‖fHat ξ‖ ^ (2 : ℝ) ≤ ‖f‖ ^ 2 := by
      have hcast : (fun ξ : ℝ ↦ ‖fHat ξ‖ ^ (2 : ℝ)) = fun ξ : ℝ ↦ ‖fHat ξ‖ ^ 2 := by
        ext ξ; exact Real.rpow_two ‖fHat ξ‖
      rw [hcast, ← (Lp.fourierTransformₗᵢ ℝ ℂ).norm_map f, lp_norm_sq_eq_integral_norm_sq fHat]
      exact setIntegral_le_integral (Lp.memLp fHat).norm.integrable_sq
        (.of_forall fun _ ↦ sq_nonneg _)
    calc ∫ ξ in Icc (-B) B, ‖fHat ξ‖
        ≤ Real.sqrt (2 * B) * (∫ ξ in Icc (-B) B, ‖fHat ξ‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := hH
      _ ≤ Real.sqrt (2 * B) * (‖f‖ ^ 2) ^ ((1 : ℝ) / 2) := by gcongr
      _ = Real.sqrt (2 * B) * ‖f‖ := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg f)]
  calc ‖paleyWienerExt B f z‖
      ≤ Real.exp (2 * Real.pi * B * |z.im|) * ∫ ξ in Icc (-B) B, ‖fHat ξ‖ := h1
    _ ≤ Real.exp (2 * Real.pi * B * |z.im|) * (Real.sqrt (2 * B) * ‖f‖) := by gcongr
    _ = Real.sqrt (2 * B) * ‖f‖ * Real.exp (2 * Real.pi * B * |z.im|) := by ring

/-- Every `f ∈ PW²_B` (`0 ≤ B`) agrees almost everywhere on `ℝ` with an entire function of
exponential type `2π B` satisfying the Paley–Wiener growth bound. -/
theorem IsPaleyWiener.exists_entire_ae_eq {B : ℝ} (hB : 0 ≤ B)
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : IsPaleyWiener B f) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      (∀ z : ℂ, ‖F z‖ ≤ Real.sqrt (2 * B) * ‖f‖ * Real.exp (2 * Real.pi * B * |z.im|)) ∧
      (f : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦ F (x : ℂ) :=
  ⟨paleyWienerExt B f, differentiable_paleyWienerExt B f,
    norm_paleyWienerExt_le hB f, hf.coeFn_ae_eq_paleyWienerExt⟩

/-- Every `f ∈ PW²_B` has a continuous representative agreeing almost everywhere with `f`. -/
theorem IsPaleyWiener.exists_continuous_ae_eq {B : ℝ} {f : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : IsPaleyWiener B f) :
    ∃ g : ℝ → ℂ, Continuous g ∧ (f : ℝ → ℂ) =ᵐ[volume] g :=
  ⟨fun x : ℝ ↦ paleyWienerExt B f (x : ℂ),
    (differentiable_paleyWienerExt B f).continuous.comp Complex.continuous_ofReal,
    hf.coeFn_ae_eq_paleyWienerExt⟩

/-- Two elements of `PW²_B` whose canonical entire extensions agree on `ℝ` are equal in `L²`. -/
theorem IsPaleyWiener.eq_of_paleyWienerExt_eq {B : ℝ} {f g : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : IsPaleyWiener B f) (hg : IsPaleyWiener B g)
    (h : ∀ x : ℝ, paleyWienerExt B f (x : ℂ) = paleyWienerExt B g (x : ℂ)) : f = g :=
  Lp.ext (hf.coeFn_ae_eq_paleyWienerExt.trans
    ((Filter.EventuallyEq.of_eq (funext h)).trans hg.coeFn_ae_eq_paleyWienerExt.symm))

end Lp

/-- Every continuous function in `PW²_B` coincides everywhere on `ℝ` with the real restriction of
its canonical entire extension `Lp.paleyWienerExt`. -/
theorem IsPaleyWiener.eq_paleyWienerExt_of_continuous {B : ℝ} {f : ℝ → ℂ}
    (hf_cont : Continuous f) (hf : IsPaleyWiener B f) (x : ℝ) :
    f x = Lp.paleyWienerExt B (hf.memLp_two.toLp f) (x : ℂ) := by
  have hae : f =ᵐ[volume] fun t : ℝ ↦ Lp.paleyWienerExt B (hf.memLp_two.toLp f) (t : ℂ) :=
    hf.memLp_two.coeFn_toLp.symm.trans hf.lp_isPaleyWiener.coeFn_ae_eq_paleyWienerExt
  have hcont_ext : Continuous fun t : ℝ ↦ Lp.paleyWienerExt B (hf.memLp_two.toLp f) (t : ℂ) :=
    (Lp.differentiable_paleyWienerExt B (hf.memLp_two.toLp f)).continuous.comp
      Complex.continuous_ofReal
  exact congrFun ((hf_cont.ae_eq_iff_eq volume hcont_ext).mp hae) x

/-- Every continuous function in `PW²_B` (`0 ≤ B`) extends to an entire function on `ℂ` obeying
the exponential-type bound `‖F z‖ ≤ √(2B) · ‖f‖₂ · exp (2π B |Im z|)`. -/
theorem IsPaleyWiener.exists_entire_extension {B : ℝ} (hB : 0 ≤ B) {f : ℝ → ℂ}
    (hf_cont : Continuous f) (hf : IsPaleyWiener B f) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ x : ℝ, F (x : ℂ) = f x) ∧
      ∀ z : ℂ, ‖F z‖ ≤
        Real.sqrt (2 * B) * ‖hf.memLp_two.toLp f‖ * Real.exp (2 * Real.pi * B * |z.im|) :=
  ⟨Lp.paleyWienerExt B (hf.memLp_two.toLp f),
    Lp.differentiable_paleyWienerExt B (hf.memLp_two.toLp f),
    fun x ↦ (hf.eq_paleyWienerExt_of_continuous hf_cont x).symm,
    Lp.norm_paleyWienerExt_le hB (hf.memLp_two.toLp f)⟩

/-! ### 3. Bandwidth Stability under Symmetries, Multipliers, and Products -/

namespace Lp

/-- Fourier intertwining of unitary `L²` dilation on `ℝ`:
`𝓕 (D_c f) = D_{c⁻¹} (𝓕 f)` for all `c ≠ 0`. -/
theorem fourierTransform_dilateLinearIsometryEquiv {c : ℝ} (hc : c ≠ 0)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp.fourierTransformₗᵢ ℝ ℂ (Lp.dilateLinearIsometryEquiv ℝ ℂ c hc f) =
      Lp.dilateLinearIsometryEquiv ℝ ℂ c⁻¹ (inv_ne_zero hc) (Lp.fourierTransformₗᵢ ℝ ℂ f) := by
  refine DenseRange.induction_on
    (p := fun g : Lp ℂ 2 (volume : Measure ℝ) ↦
      Lp.fourierTransformₗᵢ ℝ ℂ (Lp.dilateLinearIsometryEquiv ℝ ℂ c hc g) =
        Lp.dilateLinearIsometryEquiv ℝ ℂ c⁻¹ (inv_ne_zero hc) (Lp.fourierTransformₗᵢ ℝ ℂ g))
    (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top) f
    (isClosed_eq (by fun_prop) (by fun_prop)) fun φ ↦ ?_
  dsimp only [SchwartzMap.toLpCLM_apply]
  have hφ1 : Integrable (φ : ℝ → ℂ) volume := φ.integrable
  have hφ2 : MemLp (φ : ℝ → ℂ) 2 volume := φ.memLp 2 two_ne_zero volume
  have hto : φ.toLp 2 volume = hφ2.toLp φ := φ.toLp_of_ne_zero two_ne_zero
  let g : ℝ → ℂ := fun x ↦ (|c| ^ ((1 : ℝ) / 2) : ℝ) • φ (c * x)
  have hg1 : Integrable g volume := (hφ1.comp_mul_left' hc).smul (|c| ^ ((1 : ℝ) / 2) : ℝ)
  have hdil_ae : (⇑(Lp.dilateLinearIsometryEquiv ℝ ℂ c hc (φ.toLp 2 volume)) : ℝ → ℂ) =ᵐ[volume]
      g := by
    have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hc
    rw [hto]
    filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv c hc (hφ2.toLp φ),
      hqmp.ae_eq_comp hφ2.coeFn_toLp] with x h1 h2
    simp only [Function.comp_apply, Module.finrank_self, Nat.cast_one, smul_eq_mul] at h1 h2
    rw [h1, h2]
  have hg2 : MemLp g 2 volume :=
    (Lp.memLp (Lp.dilateLinearIsometryEquiv ℝ ℂ c hc (φ.toLp 2 volume))).ae_eq hdil_ae
  have hdil_eq : Lp.dilateLinearIsometryEquiv ℝ ℂ c hc (φ.toLp 2 volume) = hg2.toLp g :=
    Lp.ext (hdil_ae.trans hg2.coeFn_toLp.symm)
  have hFφ : Lp.fourierTransformₗᵢ ℝ ℂ (φ.toLp 2 volume) =
      (hφ1.memLp_fourier_two hφ2).toLp (𝓕 (φ : ℝ → ℂ)) := by
    rw [hto]
    exact Lp.ext ((hφ1.coeFn_fourier_toLp hφ2).trans (hφ1.memLp_fourier_two hφ2).coeFn_toLp.symm)
  apply Lp.ext
  rw [hdil_eq, hFφ]
  have hqmp_inv := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero hc)
  filter_upwards [hg1.coeFn_fourier_toLp hg2,
    Lp.coeFn_dilateLinearIsometryEquiv c⁻¹ (inv_ne_zero hc)
      ((hφ1.memLp_fourier_two hφ2).toLp (𝓕 (φ : ℝ → ℂ))),
    hqmp_inv.ae_eq_comp (hφ1.memLp_fourier_two hφ2).coeFn_toLp] with ξ h1 h2 h3
  change ⇑(𝓕 (hg2.toLp g) : Lp ℂ 2 (volume : Measure ℝ)) ξ = _
  simp only [Function.comp_apply, Module.finrank_self, Nat.cast_one, smul_eq_mul] at h2 h3
  rw [h1, h2, h3]
  have hFg : 𝓕 g ξ = (|c| ^ ((1 : ℝ) / 2) : ℝ) • (|c|⁻¹ • 𝓕 (φ : ℝ → ℂ) (c⁻¹ * ξ)) := by
    have hsmul : 𝓕 g ξ = (|c| ^ ((1 : ℝ) / 2) : ℝ) • 𝓕 (fun x : ℝ ↦ φ (c * x)) ξ := by
      simp only [g, Real.fourier_eq]
      rw [← integral_smul]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [smul_comm]
    rw [hsmul]
    have hcomp := TauCeti.fourier_comp_smul (φ : ℝ → ℂ) c ξ
    simp only [Module.finrank_self, pow_one, smul_eq_mul] at hcomp
    rw [hcomp]
  rw [hFg, smul_smul]
  congr 1
  have habs : 0 < |c| := abs_pos.mpr hc
  rw [abs_inv, Real.inv_rpow habs.le, ← Real.rpow_neg_one |c|, ← Real.rpow_add habs,
    ← Real.rpow_neg habs.le]
  norm_num

/-- Translation preserves the Paley–Wiener bandwidth `B`. -/
theorem IsPaleyWiener.translate {B : ℝ} {f : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : IsPaleyWiener B f) (y : ℝ) : IsPaleyWiener B (Gabor.translateLp y f) := by
  have hF : Lp.fourierTransformₗᵢ ℝ ℂ (Gabor.translateLp y f) =
      Gabor.modulateLp (-y) (Lp.fourierTransformₗᵢ ℝ ℂ f) := by
    have h := Gabor.fourierTransform_timeFreqShiftLp y 0 f
    simp only [Gabor.timeFreqShiftLp_apply, Gabor.modulateLp_zero, Gabor.translateLp_zero,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul] at h
    exact h
  rw [isPaleyWiener_iff, hF]
  filter_upwards [Gabor.coeFn_modulateLp (-y) (Lp.fourierTransformₗᵢ ℝ ℂ f), hf] with ξ hm hξ hlt
  simp only [Gabor.modulateFun_apply] at hm
  rw [hm, hξ hlt, mul_zero]

/-- Modulation by frequency `ω` shifts the Paley–Wiener bandwidth from `B` to `B + |ω|`. -/
theorem IsPaleyWiener.modulate {B : ℝ} {f : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : IsPaleyWiener B f) (ω : ℝ) : IsPaleyWiener (B + |ω|) (Gabor.modulateLp ω f) := by
  have hF : Lp.fourierTransformₗᵢ ℝ ℂ (Gabor.modulateLp ω f) =
      Gabor.translateLp ω (Lp.fourierTransformₗᵢ ℝ ℂ f) := by
    have h := Gabor.fourierTransform_timeFreqShiftLp 0 ω f
    simp only [Gabor.timeFreqShiftLp_apply, Gabor.translateLp_zero, Gabor.modulateLp_zero,
      neg_zero, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_smul] at h
    exact h
  rw [isPaleyWiener_iff, hF]
  have hqmp := (measurePreserving_sub_right (volume : Measure ℝ) ω).quasiMeasurePreserving
  filter_upwards [Gabor.coeFn_translateLp ω (Lp.fourierTransformₗᵢ ℝ ℂ f),
    hqmp.ae hf] with ξ ht hξ hlt
  simp only [Gabor.translateFun_apply] at ht
  rw [ht]
  refine hξ ?_
  have htri : |ξ| ≤ |ξ - ω| + |ω| := by
    calc |ξ| = |(ξ - ω) + ω| := by ring_nf
      _ ≤ |ξ - ω| + |ω| := abs_add_le _ _
  linarith

/-- Unitary `L²` dilation by `c ≠ 0` scales the Paley–Wiener bandwidth from `B` to `|c| * B`. -/
theorem IsPaleyWiener.dilate {B : ℝ} {f : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : IsPaleyWiener B f) {c : ℝ} (hc : c ≠ 0) :
    IsPaleyWiener (|c| * B) (Lp.dilateLinearIsometryEquiv ℝ ℂ c hc f) := by
  rw [isPaleyWiener_iff, fourierTransform_dilateLinearIsometryEquiv hc f]
  have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero hc)
  filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv c⁻¹ (inv_ne_zero hc)
    (Lp.fourierTransformₗᵢ ℝ ℂ f), hqmp.ae hf] with ξ hdil hξ hlt
  simp only [smul_eq_mul] at hdil hξ
  rw [hdil]
  have hlt' : B < |c⁻¹ * ξ| := by
    rw [abs_mul, abs_inv]
    have habs : 0 < |c| := abs_pos.mpr hc
    exact (lt_inv_mul_iff₀ habs).mpr hlt
  rw [hξ hlt', smul_zero]

/-- Any `L²` function whose Fourier transform is a pointwise frequency multiple of `𝓕 f` for
`f ∈ PW²_B` also lies in `PW²_B`. -/
theorem IsPaleyWiener.mul_fourier {B : ℝ} {f g : Lp ℂ 2 (volume : Measure ℝ)} {m : ℝ → ℂ}
    (hf : IsPaleyWiener B f)
    (hm : ∀ᵐ ξ ∂volume, (Lp.fourierTransformₗᵢ ℝ ℂ g) ξ =
      m ξ * (Lp.fourierTransformₗᵢ ℝ ℂ f) ξ) : IsPaleyWiener B g := by
  filter_upwards [hf, hm] with ξ hξ hmul hlt
  rw [hmul, hξ hlt, mul_zero]

end Lp

/-- Complex conjugation preserves the Paley–Wiener space `PW²_B`. -/
theorem IsPaleyWiener.conj {B : ℝ} {f : ℝ → ℂ} (hf : IsPaleyWiener B f) :
    IsPaleyWiener B (fun x ↦ star (f x)) := by
  have hmem : MemLp (fun x ↦ star (f x)) 2 volume := by
    simpa only [Function.comp_def, Complex.star_def, ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply] using Complex.conjCLE.toContinuousLinearMap.comp_memLp' hf.memLp_two
  refine (isPaleyWiener_iff_lp hmem).mpr ?_
  set fHat : ℝ → ℂ := (Lp.fourierTransformₗᵢ ℝ ℂ (hf.memLp_two.toLp f) : ℝ → ℂ)
  have hfHat_int : Integrable fHat volume := hf.lp_isPaleyWiener.integrable_fourier
  let h : ℝ → ℂ := fun ξ ↦ star (fHat (-ξ))
  have hh_int : Integrable h volume := by
    simpa only [h, Function.comp_def, Complex.star_def, ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply] using
      Complex.conjCLE.toContinuousLinearMap.integrable_comp (hfHat_int.comp_neg)
  have hconj_eq : ∀ x : ℝ, star (𝓕⁻ fHat x) = 𝓕⁻ h x := fun x ↦ by
    rw [fourierInv_apply_eq, fourierInv_apply_eq, ← integral_neg_eq_self]
    change (starRingEnd ℂ) _ = _
    rw [← Complex.conjCLE_apply, ← Complex.conjCLE.integral_comp_comm]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    simp only [h, Complex.conjCLE_apply, map_mul, Complex.star_def, ← Complex.exp_conj]
    congr 2
    simp [Complex.conj_ofReal, map_ofNat]
  have hae : (hmem.toLp (fun x ↦ star (f x)) : ℝ → ℂ) =ᵐ[volume] 𝓕⁻ h := by
    filter_upwards [hmem.coeFn_toLp, hf.memLp_two.coeFn_toLp,
      hf.lp_isPaleyWiener.coeFn_ae_eq_paleyWienerExt] with x hx1 hx2 hx3
    rw [hx1, ← hx2, hx3, hf.lp_isPaleyWiener.paleyWienerExt_real_eq_fourierInv x, hconj_eq x]
  have hF := coeFn_fourier_eq_of_ae_eq_fourierInv hh_int hae
  have hqmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
  filter_upwards [hF, hqmp.ae hf.lp_isPaleyWiener] with ξ hξ hvan hlt
  rw [hξ]
  have hlt' : B < |-ξ| := by rwa [abs_neg]
  simp only [h, fHat, hvan hlt', star_zero]

/-- The pointwise product of two Paley–Wiener functions is integrable on `ℝ`. -/
theorem IsPaleyWiener.integrable_mul {B₁ B₂ : ℝ} {f g : ℝ → ℂ}
    (hf : IsPaleyWiener B₁ f) (hg : IsPaleyWiener B₂ g) :
    Integrable (fun x ↦ f x * g x) volume :=
  hf.memLp_two.integrable_mul hg.memLp_two

/-- The pointwise product of two Paley–Wiener functions is square-integrable on `ℝ`. -/
theorem IsPaleyWiener.memLp_two_mul {B₁ B₂ : ℝ} {f g : ℝ → ℂ}
    (hf : IsPaleyWiener B₁ f) (hg : IsPaleyWiener B₂ g) :
    MemLp (fun x ↦ f x * g x) 2 volume := by
  set fHat : ℝ → ℂ := (Lp.fourierTransformₗᵢ ℝ ℂ (hf.memLp_two.toLp f) : ℝ → ℂ)
  have hfHat_int : Integrable fHat volume := hf.lp_isPaleyWiener.integrable_fourier
  let C : ℝ := ∫ ξ : ℝ, ‖fHat ξ‖
  refine (hg.memLp_two.norm.const_mul C).mono'
    (hf.memLp_two.aestronglyMeasurable.mul hg.memLp_two.aestronglyMeasurable) ?_
  filter_upwards [hf.memLp_two.coeFn_toLp,
    hf.lp_isPaleyWiener.coeFn_ae_eq_paleyWienerExt] with x hx1 hx2
  rw [norm_mul, ← hx1, hx2, hf.lp_isPaleyWiener.paleyWienerExt_real_eq_fourierInv x]
  have hbd : ‖𝓕⁻ fHat x‖ ≤ C := by
    rw [fourierInv_apply_eq]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae ?_ hfHat_int.norm ?_)
    · refine hfHat_int.norm.mono'
        ((hfHat_int.aestronglyMeasurable.mul
          (Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable).norm)
        (.of_forall fun ξ ↦ ?_)
      rw [norm_norm, norm_mul, norm_exp_two_pi_I_mul, Complex.ofReal_im, mul_zero, zero_mul,
        neg_zero, Real.exp_zero, mul_one]
    · exact .of_forall fun ξ ↦ by
        dsimp only
        rw [norm_mul, norm_exp_two_pi_I_mul, Complex.ofReal_im, mul_zero, zero_mul, neg_zero,
          Real.exp_zero, mul_one]
  exact mul_le_mul_of_nonneg_right hbd (norm_nonneg (g x))

/-- Pointwise multiplication adds Paley–Wiener bandwidths: if `f ∈ PW²_{B₁}` and `g ∈ PW²_{B₂}`,
then `f * g ∈ PW²_{B₁ + B₂}`. -/
theorem IsPaleyWiener.mul {B₁ B₂ : ℝ} {f g : ℝ → ℂ}
    (hf : IsPaleyWiener B₁ f) (hg : IsPaleyWiener B₂ g) :
    IsPaleyWiener (B₁ + B₂) (fun x ↦ f x * g x) := by
  have hmem := hf.memLp_two_mul hg
  refine (isPaleyWiener_iff_lp hmem).mpr ?_
  set fHat : ℝ → ℂ := (Lp.fourierTransformₗᵢ ℝ ℂ (hf.memLp_two.toLp f) : ℝ → ℂ)
  set gHat : ℝ → ℂ := (Lp.fourierTransformₗᵢ ℝ ℂ (hg.memLp_two.toLp g) : ℝ → ℂ)
  have hfHat_int : Integrable fHat volume := hf.lp_isPaleyWiener.integrable_fourier
  have hgHat_int : Integrable gHat volume := hg.lp_isPaleyWiener.integrable_fourier
  set h : ℝ → ℂ := fHat ⋆[ContinuousLinearMap.mul ℂ ℂ] gHat
  have hh_int : Integrable h volume :=
    hfHat_int.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hgHat_int
  have hae : (hmem.toLp (fun x ↦ f x * g x) : ℝ → ℂ) =ᵐ[volume] 𝓕⁻ h := by
    filter_upwards [hmem.coeFn_toLp, hf.memLp_two.coeFn_toLp, hg.memLp_two.coeFn_toLp,
      hf.lp_isPaleyWiener.coeFn_ae_eq_paleyWienerExt,
      hg.lp_isPaleyWiener.coeFn_ae_eq_paleyWienerExt] with x hx hfx hgx hfext hgext
    rw [hx, ← hfx, ← hgx, hfext, hgext,
      hf.lp_isPaleyWiener.paleyWienerExt_real_eq_fourierInv x,
      hg.lp_isPaleyWiener.paleyWienerExt_real_eq_fourierInv x,
      ← Real.fourierInv_mul_convolution_eq hfHat_int hgHat_int x]
  have hF := coeFn_fourier_eq_of_ae_eq_fourierInv hh_int hae
  filter_upwards [hF] with ξ hξ hlt
  rw [hξ]
  have hsub_qmp :=
    (Measure.measurePreserving_sub_left (volume : Measure ℝ) ξ).quasiMeasurePreserving
  have hzero_ae : (fun t : ℝ ↦ fHat t * gHat (ξ - t)) =ᵐ[volume] 0 := by
    filter_upwards [hf.lp_isPaleyWiener, hsub_qmp.ae hg.lp_isPaleyWiener] with t hft hgt
    have htri : |ξ| ≤ |t| + |ξ - t| := by
      calc |ξ| = |t + (ξ - t)| := by ring_nf
        _ ≤ |t| + |ξ - t| := abs_add_le _ _
    by_cases ht : B₁ < |t|
    · simp only [Pi.zero_apply, fHat, hft ht, zero_mul]
    · have hst : B₂ < |ξ - t| := by linarith
      simp only [Pi.zero_apply, gHat, hgt hst, mul_zero]
  simpa only [h, convolution_def, ContinuousLinearMap.mul_apply', Pi.zero_apply,
    integral_zero] using integral_congr_ae hzero_ae

/-- Sesquilinear product `x ↦ f x * star (g x)` of `f ∈ PW²_{B₁}` and `g ∈ PW²_{B₂}` lies in
`PW²_{B₁ + B₂}`. -/
theorem IsPaleyWiener.mul_star {B₁ B₂ : ℝ} {f g : ℝ → ℂ}
    (hf : IsPaleyWiener B₁ f) (hg : IsPaleyWiener B₂ g) :
    IsPaleyWiener (B₁ + B₂) (fun x ↦ f x * star (g x)) :=
  hf.mul hg.conj

/-- The squared modulus `x ↦ (‖f x‖ ^ 2 : ℂ)` of `f ∈ PW²_B` lies in `PW²_{2B}` (and hence in
`L¹(ℝ, ℂ) ∩ L²(ℝ, ℂ)`). -/
theorem IsPaleyWiener.norm_sq {B : ℝ} {f : ℝ → ℂ} (hf : IsPaleyWiener B f) :
    IsPaleyWiener (2 * B) (fun x ↦ ((‖f x‖ ^ 2 : ℝ) : ℂ)) := by
  have heq : (fun x ↦ ((‖f x‖ ^ 2 : ℝ) : ℂ)) = fun x ↦ f x * star (f x) := by
    ext x
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [heq, two_mul]
  exact hf.mul_star hf

/-- The squared modulus of `f ∈ PW²_B` is integrable on `ℝ`. -/
theorem IsPaleyWiener.integrable_norm_sq {B : ℝ} {f : ℝ → ℂ} (hf : IsPaleyWiener B f) :
    Integrable (fun x ↦ ((‖f x‖ ^ 2 : ℝ) : ℂ)) volume := by
  have heq : (fun x ↦ ((‖f x‖ ^ 2 : ℝ) : ℂ)) = fun x ↦ f x * star (f x) := by
    ext x
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [heq]
  exact hf.integrable_mul hf.conj

/-! ### 4. Whittaker–Shannon–Nyquist Sampling and Magnitude Uniqueness -/

/-- **Whittaker–Shannon–Nyquist sampling uniqueness**: a continuous function `f ∈ PW²_B` (`0 < B`)
that vanishes on the Nyquist lattice `(2B)⁻¹ ℤ` vanishes identically on `ℝ`. -/
theorem paleyWiener_eq_zero_of_samples_eq_zero {B : ℝ} (hB : 0 < B) {f : ℝ → ℂ}
    (hf_cont : Continuous f) (hf_pw : IsPaleyWiener B f)
    (h0 : ∀ k : ℤ, f ((k : ℝ) / (2 * B)) = 0) : ∀ x : ℝ, f x = 0 := by
  set fLp : Lp ℂ 2 (volume : Measure ℝ) := hf_pw.memLp_two.toLp f
  set fHat : ℝ → ℂ := (Lp.fourierTransformₗᵢ ℝ ℂ fLp : ℝ → ℂ)
  have hnegB : -B < B := by linarith
  have hlen : B - (-B) = 2 * B := by ring
  have hcoeff : ∀ n : ℤ, AddCircle.fourierCoeffOn hnegB fHat n = 0 := fun n ↦ by
    rw [AddCircle.fourierCoeffOn_eq_integral, intervalIntegral.integral_of_le hnegB.le,
      Measure.restrict_congr_set Ioc_ae_eq_Icc]
    have hint_eq : ∫ ξ in Icc (-B) B, AddCircle.fourier (-n) (ξ : AddCircle (B - -B)) • fHat ξ =
        f (((-n : ℤ) : ℝ) / (2 * B)) := by
      rw [hf_pw.eq_paleyWienerExt_of_continuous hf_cont (((-n : ℤ) : ℝ) / (2 * B)),
        Lp.paleyWienerExt_apply]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      simp only [smul_eq_mul, hlen, AddCircle.fourier_coe_apply]
      rw [mul_comm]
      congr 2
      push_cast
      ring
    rw [hint_eq, h0 (-n), smul_zero]
  have hL2 : MemLp fHat 2 (volume.restrict (Ioc (-B) B)) :=
    (Lp.memLp (Lp.fourierTransformₗᵢ ℝ ℂ fLp)).restrict (Ioc (-B) B)
  have hzero_Ioc : fHat =ᵐ[volume.restrict (Ioc (-B) B)] 0 :=
    IntegrableOn.ae_eq_zero_of_forall_fourierCoeffOn_eq_zero hnegB
      (hL2.integrable one_le_two) hcoeff
  have hzero_Icc : fHat =ᵐ[volume.restrict (Icc (-B) B)] 0 := by
    rwa [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  intro x
  rw [hf_pw.eq_paleyWienerExt_of_continuous hf_cont x, Lp.paleyWienerExt_apply]
  have hprod : (fun ξ : ℝ ↦ fHat ξ * Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ))) =ᵐ[
      volume.restrict (Icc (-B) B)] 0 :=
    hzero_Icc.mono fun ξ hξ ↦ by simp only [Pi.zero_apply] at hξ ⊢; rw [hξ, zero_mul]
  rw [integral_congr_ae hprod]
  simp only [Pi.zero_apply, integral_zero]

/-- Two continuous functions in `PW²_B` (`0 < B`) that agree on `(2B)⁻¹ ℤ` agree everywhere on
`ℝ`. -/
theorem paleyWiener_eq_of_samples_eq {B : ℝ} (hB : 0 < B) {f g : ℝ → ℂ}
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_pw : IsPaleyWiener B f) (hg_pw : IsPaleyWiener B g)
    (h : ∀ k : ℤ, f ((k : ℝ) / (2 * B)) = g ((k : ℝ) / (2 * B))) :
    ∀ x : ℝ, f x = g x := fun x ↦
  sub_eq_zero.mp (paleyWiener_eq_zero_of_samples_eq_zero hB (hf_cont.sub hg_cont)
    (hf_pw.sub hg_pw) (fun k ↦ sub_eq_zero.mpr (h k)) x)

/-- **Twice-Nyquist magnitude sampling uniqueness**: if two continuous functions `f, g ∈ PW²_B`
(`0 < B`) have equal moduli on `(4B)⁻¹ ℤ`, then `‖f x‖ = ‖g x‖` for all `x ∈ ℝ`. -/
theorem paleyWiener_norm_eq_of_samples_eq {B : ℝ} (hB : 0 < B) {f g : ℝ → ℂ}
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_pw : IsPaleyWiener B f) (hg_pw : IsPaleyWiener B g)
    (h : ∀ k : ℤ, ‖f ((k : ℝ) / (4 * B))‖ = ‖g ((k : ℝ) / (4 * B))‖) :
    ∀ x : ℝ, ‖f x‖ = ‖g x‖ := by
  have h2B : 0 < 2 * B := by linarith
  have hfc : Continuous (fun x : ℝ ↦ ((‖f x‖ ^ 2 : ℝ) : ℂ)) := by fun_prop
  have hgc : Continuous (fun x : ℝ ↦ ((‖g x‖ ^ 2 : ℝ) : ℂ)) := by fun_prop
  have hsq := paleyWiener_eq_of_samples_eq h2B hfc hgc hf_pw.norm_sq hg_pw.norm_sq fun k ↦ by
    have hk : (k : ℝ) / (2 * (2 * B)) = (k : ℝ) / (4 * B) := by ring
    rw [hk, h k]
  intro x
  have hx : ‖f x‖ ^ 2 = ‖g x‖ ^ 2 := by exact_mod_cast hsq x
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hx

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

/-- Positive `L²` witness: for every `0 < B`, there exists a nonzero element `f ∈ PW²_B`. -/
theorem exists_nonzero_lp_isPaleyWiener {B : ℝ} (hB : 0 < B) :
    ∃ f : Lp ℂ 2 (volume : Measure ℝ), f ≠ 0 ∧ Lp.IsPaleyWiener B f := by
  have hmem : MemLp ((Icc (-B) B).indicator (fun _ : ℝ ↦ (1 : ℂ))) 2 volume := by
    have hint : Integrable ((Icc (-B) B).indicator (fun _ : ℝ ↦ (1 : ℂ))) volume :=
      (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).integrable_indicator
        measurableSet_Icc
    have hsq : Integrable ((Icc (-B) B).indicator (fun _ : ℝ ↦ (1 : ℝ))) volume :=
      (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).integrable_indicator
        measurableSet_Icc
    refine (memLp_two_iff_integrable_sq_norm hint.aestronglyMeasurable).mpr
      (hsq.congr (.of_forall fun ξ ↦ by by_cases hξ : ξ ∈ Icc (-B) B <;> simp [hξ]))
  let fHat : Lp ℂ 2 (volume : Measure ℝ) := hmem.toLp _
  refine ⟨(Lp.fourierTransformₗᵢ ℝ ℂ).symm fHat, fun hzero ↦ ?_, ?_⟩
  · have hfHat0 : fHat = 0 := by
      simpa using congrArg (Lp.fourierTransformₗᵢ ℝ ℂ) hzero
    have h0 : (fHat : ℝ → ℂ) =ᵐ[volume] 0 := hfHat0 ▸ Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)
    have hnull : volume (Ioo (-B) B) = 0 := by
      refine measure_mono_null (fun ξ hξ ↦ ?_) (ae_iff.mp (hmem.coeFn_toLp.symm.trans h0))
      change (Icc (-B) B).indicator (fun _ : ℝ ↦ (1 : ℂ)) ξ ≠ 0
      rw [Set.indicator_of_mem (Ioo_subset_Icc_self hξ)]
      exact one_ne_zero
    exact (isOpen_Ioo.measure_pos (volume : Measure ℝ) ⟨0, by constructor <;> linarith⟩).ne' hnull
  · rw [Lp.isPaleyWiener_iff, (Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply]
    filter_upwards [hmem.coeFn_toLp] with ξ hξ hlt
    rw [hξ, Set.indicator_of_notMem]
    intro hmem'
    exact absurd (abs_le.mpr hmem') (not_le_of_gt hlt)

/-- Positive function witness: for every `0 < B`, there exists a nonzero continuous function in
`PW²_B`. -/
theorem exists_nonzero_isPaleyWiener {B : ℝ} (hB : 0 < B) :
    ∃ f : ℝ → ℂ, Continuous f ∧ f ≠ 0 ∧ IsPaleyWiener B f := by
  obtain ⟨fLp, hfne, hfpw⟩ := exists_nonzero_lp_isPaleyWiener hB
  refine ⟨fun x : ℝ ↦ Lp.paleyWienerExt B fLp (x : ℂ),
    (Lp.differentiable_paleyWienerExt B fLp).continuous.comp Complex.continuous_ofReal,
    fun hzero ↦ hfne (Lp.ext (hfpw.coeFn_ae_eq_paleyWienerExt.trans
      ((Filter.EventuallyEq.of_eq hzero).trans (Lp.coeFn_zero ℂ 2 volume).symm))),
    hfpw.isPaleyWiener_coeFn.of_ae_eq hfpw.coeFn_ae_eq_paleyWienerExt⟩

/-- Negative witness: the Gaussian `x ↦ exp (-π x²)` does not belong to `PW²_B` for any `B : ℝ`. -/
theorem not_isPaleyWiener_gaussian (B : ℝ) :
    ¬ IsPaleyWiener B (fun x : ℝ ↦ Complex.exp (-(Real.pi * x ^ 2 : ℝ))) := by
  let g : ℝ → ℂ := fun x ↦ Complex.exp (-(Real.pi * x ^ 2 : ℝ))
  obtain ⟨hg_int, hg_mem⟩ := gaussian_pi_integrable_and_memLp
  have hFg : 𝓕 g = fun ξ : ℝ ↦ Complex.exp (-(Real.pi * ξ ^ 2 : ℝ)) := by
    have h := fourier_gaussian_pi (b := (1 : ℂ)) (by simp)
    have h' : (fun x : ℝ ↦ Complex.exp (-↑Real.pi * 1 * (x : ℂ) ^ 2)) = g := by
      ext x; simp [g]
    rw [h'] at h
    ext ξ
    have hξ := congrFun h ξ
    simpa [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_pow] using hξ
  intro hpw
  have hvan := (isPaleyWiener_iff_fourier hg_int hg_mem).mp hpw
  rw [hFg] at hvan
  have hle : ∀ᵐ ξ : ℝ ∂volume, |ξ| ≤ B := by
    filter_upwards [hvan] with ξ hξ
    by_contra hnot
    exact Complex.exp_ne_zero _ (hξ (lt_of_not_ge hnot))
  let R : ℝ := max B 0 + 1
  have hnull : volume (Ioi R) = 0 := by
    refine measure_mono_null (fun ξ (hξ : R < ξ) ↦ ?_) (ae_iff.mp hle)
    change ¬ |ξ| ≤ B
    rw [abs_of_nonneg (le_trans (by positivity : (0 : ℝ) ≤ R) hξ.le)]
    exact not_le_of_gt (lt_of_le_of_lt (by linarith [le_max_left B 0]) hξ)
  exact (isOpen_Ioi.measure_pos (volume : Measure ℝ) ⟨R + 1, by simp⟩).ne' hnull

/-- Negative `L²` witness: for every `B : ℝ`, there exists `f ∈ L²(ℝ, ℂ)` outside `PW²_B`. -/
theorem exists_not_lp_isPaleyWiener (B : ℝ) :
    ∃ f : Lp ℂ 2 (volume : Measure ℝ), ¬ Lp.IsPaleyWiener B f := by
  obtain ⟨-, hg_mem⟩ := gaussian_pi_integrable_and_memLp
  exact ⟨hg_mem.toLp _, fun hpw ↦
    not_isPaleyWiener_gaussian B ((isPaleyWiener_iff_lp hg_mem).mpr hpw)⟩

end MeasureTheory
