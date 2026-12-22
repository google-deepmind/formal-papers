module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Fourier.LpSpace

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.MeasureTheory.Function.Lp.Dilation

/-!
# Wavelet Unitary Fourier Transform and Daubechies Admissibility

This module develops the one-dimensional unitary Fourier transform, wavelet admissibility constant,
admissibility predicate, and the necessary and sufficient admissibility criteria on `ℝ`:

1. **Unitary Fourier transform** (`Real.unitaryFourier`):
   $(\mathcal{F}_{\mathrm{u}}\psi)(\xi) = (2\pi)^{-1/2} \int_{\mathbb{R}}
   \mathrm{e}^{-\mathrm{i}\xi x} \psi(x)\,\mathrm{d}x$, its evaluation at $\xi = 0$, continuity on
   $L^1(\mathbb{R})$, and the $L^2(\mathbb{R})$ Plancherel identity on $L^1(\mathbb{R}) \cap
   L^2(\mathbb{R})$.
2. **Admissibility constant and predicate** (`Real.waveletAdmissibilityConst`,
   `Real.IsAdmissibleWavelet`):
   $C_\psi = 2\pi \int_{\mathbb{R}} |\xi|^{-1} |\widehat{\psi}(\xi)|^2\,\mathrm{d}\xi \in
   [0, \infty]$, together with $\psi \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$ and $C_\psi <
   \infty$.
3. **Vanishing mean necessity** (`Real.unitaryFourier_zero_eq_zero_of_admissibilityConst_lt_top`,
   `Real.integral_eq_zero_of_admissibilityConst_lt_top`,
   `Real.IsAdmissibleWavelet.integral_eq_zero`):
   if $\psi \in L^1(\mathbb{R})$ and $C_\psi < \infty$, then $\widehat{\psi}(0) = 0$ and
   $\int_{\mathbb{R}} \psi(x)\,\mathrm{d}x = 0$.
4. **Daubechies sufficient condition** (`Real.admissibilityConst_lt_top_of_moment`,
   `Real.isAdmissibleWavelet_of_moment`):
   if $\psi \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$, $\int_{\mathbb{R}} \psi(x)\,\mathrm{d}x =
   0$, and $\int_{\mathbb{R}} |\psi(x)|(1 + |x|)^\alpha\,\mathrm{d}x < \infty$ for some
   $\alpha > 0$, then $C_\psi < \infty$ and $\psi$ is an admissible wavelet.
5. **Witnesses** (`Real.exists_isAdmissibleWavelet_witness`,
   `Real.exists_integrable_memLp_two_not_isAdmissibleWavelet`):
   an explicit $L^2$-normalized Haar wavelet witness for `Real.IsAdmissibleWavelet` and a
   non-admissible $L^1 \cap L^2$ sharpness witness with nonzero mean.

## Main declarations

- `Real.unitaryFourier`, `Real.unitaryFourier_def`, `Real.unitaryFourier_zero_fun`,
  `Real.unitaryFourier_zero`, `Real.unitaryFourier_zero_eq_zero_iff`,
  `Real.unitaryFourier_eq_fourier`, `Real.continuous_unitaryFourier`,
  `Real.eLpNorm_unitaryFourier_two_eq`, `Real.memLp_unitaryFourier_two`,
  `Real.integrable_norm_sq_unitaryFourier`, `Real.lintegral_norm_sq_unitaryFourier`.
- `Real.waveletAdmissibilityConst`, `Real.waveletAdmissibilityConst_def`,
  `Real.waveletAdmissibilityConst_zero`, `Real.IsAdmissibleWavelet`, `Real.isAdmissibleWavelet_def`,
  `Real.isAdmissibleWavelet_iff`, `Real.IsAdmissibleWavelet.integrable`,
  `Real.IsAdmissibleWavelet.memLp_two`, `Real.IsAdmissibleWavelet.admissibilityConst_lt_top`.
- `Real.unitaryFourier_zero_eq_zero_of_admissibilityConst_lt_top`,
  `Real.integral_eq_zero_of_admissibilityConst_lt_top`, `Real.IsAdmissibleWavelet.integral_eq_zero`.
- `Real.admissibilityConst_lt_top_of_moment`, `Real.isAdmissibleWavelet_of_moment`.
- `Real.exists_isAdmissibleWavelet_witness`, `Real.admissibilityConst_eq_top_of_integral_ne_zero`,
  `Real.exists_integrable_memLp_two_not_isAdmissibleWavelet`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform Real

namespace Real

/-! ### Unitary Fourier Transform on `ℝ` -/

/-- The unitary Fourier transform of a real-valued function $\psi : \mathbb{R} \to \mathbb{R}$,
defined by
$\widehat{\psi}(\xi) = (2\pi)^{-1/2} \int_{\mathbb{R}} \mathrm{e}^{-\mathrm{i}\xi x}
\psi(x)\,\mathrm{d}x$. -/
@[expose] noncomputable def unitaryFourier (ψ : ℝ → ℝ) (ξ : ℝ) : ℂ :=
  ((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) * ∫ x : ℝ, Complex.exp (-(Complex.I * ξ * x)) * ψ x

/-- Definitional unfolding of `Real.unitaryFourier`. -/
theorem unitaryFourier_def (ψ : ℝ → ℝ) (ξ : ℝ) :
    unitaryFourier ψ ξ =
      ((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) * ∫ x : ℝ, Complex.exp (-(Complex.I * ξ * x)) * ψ x :=
  rfl

/-- The unitary Fourier transform of the zero function vanishes identically. -/
@[simp, grind =]
theorem unitaryFourier_zero_fun (ξ : ℝ) : unitaryFourier 0 ξ = 0 := by
  simp [unitaryFourier_def]

/-- Evaluation of `Real.unitaryFourier` at frequency `0`. -/
theorem unitaryFourier_zero (ψ : ℝ → ℝ) :
    unitaryFourier ψ 0 = (((Real.sqrt (2 * Real.pi))⁻¹ * ∫ x : ℝ, ψ x : ℝ) : ℂ) := by
  rw [unitaryFourier_def]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul]
  rw [integral_complex_ofReal, ← Complex.ofReal_mul]

/-- The unitary Fourier transform vanishes at the origin if and only if $\psi$ has vanishing
mean $\int_{\mathbb{R}} \psi(x)\,\mathrm{d}x = 0$. -/
theorem unitaryFourier_zero_eq_zero_iff (ψ : ℝ → ℝ) :
    unitaryFourier ψ 0 = 0 ↔ ∫ x : ℝ, ψ x = 0 := by
  rw [unitaryFourier_zero, Complex.ofReal_eq_zero, mul_eq_zero]
  exact or_iff_right (by positivity)

/-- Bridge expressing `Real.unitaryFourier` in terms of Mathlib's `𝓕`. -/
theorem unitaryFourier_eq_fourier (ψ : ℝ → ℝ) (ξ : ℝ) :
    unitaryFourier ψ ξ =
      ((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) *
        𝓕 (fun x : ℝ ↦ (ψ x : ℂ)) (ξ / (2 * Real.pi)) := by
  rw [unitaryFourier_def, Real.fourier_real_eq_integral_exp_smul]
  congr 1
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only [smul_eq_mul]
  congr 2
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  push_cast
  field_simp [hpi]

/-- The unitary Fourier transform of an integrable real-valued function is continuous on `ℝ`. -/
theorem continuous_unitaryFourier {ψ : ℝ → ℝ} (hψ : Integrable ψ) :
    Continuous (unitaryFourier ψ) := by
  have heq : unitaryFourier ψ =
      fun ξ : ℝ ↦ ((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) *
        𝓕 (fun x : ℝ ↦ (ψ x : ℂ)) (ξ / (2 * Real.pi)) :=
    funext (unitaryFourier_eq_fourier ψ)
  rw [heq]
  exact continuous_const.mul ((hψ.ofReal.continuous_fourier).comp (continuous_id.div_const _))

/-- **Plancherel identity for `Real.unitaryFourier` on $L^1 \cap L^2$**: the $L^2$ seminorm of
`Real.unitaryFourier ψ` equals that of `ψ`. -/
theorem eLpNorm_unitaryFourier_two_eq {ψ : ℝ → ℝ} (hψ1 : Integrable ψ)
    (hψ2 : MemLp ψ 2 volume) :
    eLpNorm (unitaryFourier ψ) 2 volume = eLpNorm ψ 2 volume := by
  let f : ℝ → ℂ := fun x ↦ (ψ x : ℂ)
  have hf1 : Integrable f := hψ1.ofReal
  have hf2 : MemLp f 2 volume := by
    rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero,
      eLpNorm_congr_norm_ae hf1.aestronglyMeasurable hψ2.aestronglyMeasurable
      (.of_forall fun x ↦ by simp [f])]
    exact hψ2.eLpNorm_lt_top
  have hscale : unitaryFourier ψ =
      (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) •
        (fun ξ : ℝ ↦ 𝓕 f ((2 * Real.pi)⁻¹ • ξ)) := by
    ext ξ
    simp only [Pi.smul_apply, smul_eq_mul, unitaryFourier_eq_fourier, f]
    rw [div_eq_inv_mul]
  rw [hscale, eLpNorm_const_smul]
  have hdil : eLpNorm (fun ξ : ℝ ↦ 𝓕 f ((2 * Real.pi)⁻¹ • ξ)) 2 volume =
      ENNReal.ofReal (Real.sqrt (2 * Real.pi)) * eLpNorm (𝓕 f) 2 volume := by
    rw [Measure.eLpNorm_comp_inv_smul volume (𝓕 f) Real.two_pi_pos.ne' 2]
    congr 2
    rw [abs_of_pos Real.two_pi_pos, Module.finrank_self, Nat.cast_one, ENNReal.toReal_ofNat,
      Real.sqrt_eq_rpow, one_div]
  rw [hdil, ← mul_assoc]
  have hc : ‖(((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ)‖ₑ =
      ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hc, ← ENNReal.ofReal_mul (by positivity),
    inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr Real.two_pi_pos), ENNReal.ofReal_one, one_mul,
    hf1.eLpNorm_fourier_two_eq hf2]
  exact eLpNorm_congr_norm_ae hf1.aestronglyMeasurable hψ2.aestronglyMeasurable
    (.of_forall fun x ↦ by simp [f])

/-- If $\psi \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$, then `Real.unitaryFourier ψ` lies in
$L^2(\mathbb{R}, \mathbb{C})$. -/
theorem memLp_unitaryFourier_two {ψ : ℝ → ℝ} (hψ1 : Integrable ψ) (hψ2 : MemLp ψ 2 volume) :
    MemLp (unitaryFourier ψ) 2 volume := by
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, eLpNorm_unitaryFourier_two_eq hψ1 hψ2]
  exact hψ2.eLpNorm_lt_top

/-- For $\psi \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$, the squared modulus
`fun ξ ↦ ‖Real.unitaryFourier ψ ξ‖ ^ 2` is integrable on `ℝ`. -/
theorem integrable_norm_sq_unitaryFourier {ψ : ℝ → ℝ} (hψ1 : Integrable ψ)
    (hψ2 : MemLp ψ 2 volume) :
    Integrable (fun ξ : ℝ ↦ ‖unitaryFourier ψ ξ‖ ^ 2) volume :=
  (memLp_two_iff_integrable_sq_norm (continuous_unitaryFourier hψ1).aestronglyMeasurable).mp
    (memLp_unitaryFourier_two hψ1 hψ2)

/-- **Plancherel identity in lower Lebesgue integral form**: for
$\psi \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$,
$\int_{\mathbb{R}} |\widehat{\psi}(\xi)|^2\,\mathrm{d}\xi =
\int_{\mathbb{R}} \psi(x)^2\,\mathrm{d}x$. -/
theorem lintegral_norm_sq_unitaryFourier {ψ : ℝ → ℝ} (hψ1 : Integrable ψ)
    (hψ2 : MemLp ψ 2 volume) :
    ∫⁻ ξ : ℝ, ENNReal.ofReal (‖unitaryFourier ψ ξ‖ ^ 2) =
      ∫⁻ x : ℝ, ENNReal.ofReal (ψ x ^ 2) := by
  have heq := eLpNorm_unitaryFourier_two_eq hψ1 hψ2
  rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top
        (continuous_unitaryFourier hψ1).aestronglyMeasurable,
      eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hψ2.aestronglyMeasurable,
      eLpNorm', eLpNorm'] at heq
  simp only [ENNReal.toReal_ofNat] at heq
  have hsq := congrArg (fun t : ℝ≥0∞ ↦ t ^ (2 : ℝ)) heq
  simp only [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ (two_ne_zero' ℝ), ENNReal.rpow_one]
    at hsq
  refine (lintegral_congr fun ξ ↦ ?_).symm.trans (hsq.trans (lintegral_congr fun x ↦ ?_))
  · rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
      Real.rpow_two]
  · rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
      Real.rpow_two, Real.norm_eq_abs, sq_abs]

/-! ### Wavelet Admissibility Constant and Admissibility Predicate -/

/-- The wavelet admissibility constant
$C_\psi = 2\pi \int_{\mathbb{R}} |\xi|^{-1} |\widehat{\psi}(\xi)|^2\,\mathrm{d}\xi \in
[0, \infty]$. -/
@[expose] noncomputable def waveletAdmissibilityConst (ψ : ℝ → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * Real.pi) *
    ∫⁻ ξ : ℝ, ENNReal.ofReal |ξ|⁻¹ * ENNReal.ofReal (‖unitaryFourier ψ ξ‖ ^ 2)

/-- Definitional unfolding of `Real.waveletAdmissibilityConst`. -/
theorem waveletAdmissibilityConst_def (ψ : ℝ → ℝ) :
    waveletAdmissibilityConst ψ =
      ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ ξ : ℝ, ENNReal.ofReal |ξ|⁻¹ * ENNReal.ofReal (‖unitaryFourier ψ ξ‖ ^ 2) :=
  rfl

/-- The admissibility constant of the zero function vanishes. -/
@[simp]
theorem waveletAdmissibilityConst_zero : waveletAdmissibilityConst 0 = 0 := by
  simp [waveletAdmissibilityConst_def]

/-- A function $\psi : \mathbb{R} \to \mathbb{R}$ is an admissible wavelet if
$\psi \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$ and `Real.waveletAdmissibilityConst ψ < ⊤`. -/
@[expose] def IsAdmissibleWavelet (ψ : ℝ → ℝ) : Prop :=
  Integrable ψ ∧ MemLp ψ 2 volume ∧ waveletAdmissibilityConst ψ < ⊤

/-- Definitional unfolding of `Real.IsAdmissibleWavelet`. -/
theorem isAdmissibleWavelet_def (ψ : ℝ → ℝ) :
    IsAdmissibleWavelet ψ =
      (Integrable ψ ∧ MemLp ψ 2 volume ∧ waveletAdmissibilityConst ψ < ⊤) :=
  rfl

/-- Characterization of `Real.IsAdmissibleWavelet`. -/
@[simp, grind =]
theorem isAdmissibleWavelet_iff (ψ : ℝ → ℝ) :
    IsAdmissibleWavelet ψ ↔
      Integrable ψ ∧ MemLp ψ 2 volume ∧ waveletAdmissibilityConst ψ < ⊤ :=
  Iff.rfl

/-- An admissible wavelet is Lebesgue integrable on `ℝ`. -/
theorem IsAdmissibleWavelet.integrable {ψ : ℝ → ℝ} (hψ : IsAdmissibleWavelet ψ) :
    Integrable ψ :=
  hψ.1

/-- An admissible wavelet belongs to $L^2(\mathbb{R})$. -/
theorem IsAdmissibleWavelet.memLp_two {ψ : ℝ → ℝ} (hψ : IsAdmissibleWavelet ψ) :
    MemLp ψ 2 volume :=
  hψ.2.1

/-- An admissible wavelet has finite admissibility constant. -/
theorem IsAdmissibleWavelet.admissibilityConst_lt_top {ψ : ℝ → ℝ}
    (hψ : IsAdmissibleWavelet ψ) : waveletAdmissibilityConst ψ < ⊤ :=
  hψ.2.2

/-! ### Necessity of Vanishing Mean -/

/-- **Necessity of vanishing mean (frequency form)**: if $\psi \in L^1(\mathbb{R})$ has finite
admissibility constant $C_\psi < \infty$, then $\widehat{\psi}(0) = 0$. -/
theorem unitaryFourier_zero_eq_zero_of_admissibilityConst_lt_top {ψ : ℝ → ℝ}
    (hψ : Integrable ψ) (hadm : waveletAdmissibilityConst ψ < ⊤) :
    unitaryFourier ψ 0 = 0 := by
  by_contra hne
  have hlint_lt :
      ∫⁻ ξ : ℝ, ENNReal.ofReal |ξ|⁻¹ * ENNReal.ofReal (‖unitaryFourier ψ ξ‖ ^ 2) < ⊤ := by
    have hpi_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (2 * Real.pi) :=
      ENNReal.ofReal_pos.mpr Real.two_pi_pos
    rw [waveletAdmissibilityConst_def] at hadm
    rcases ENNReal.mul_lt_top_iff.mp hadm with ⟨_, hlt⟩ | h0 | h0
    · exact hlt
    · exact absurd h0 hpi_pos.ne'
    · rw [h0]
      exact ENNReal.zero_lt_top
  let c : ℝ := ‖unitaryFourier ψ 0‖ / 2
  have hc : 0 < c := by positivity
  have hcont : ContinuousAt (fun ξ : ℝ ↦ ‖unitaryFourier ψ ξ‖) 0 :=
    (continuous_unitaryFourier hψ).norm.continuousAt
  have hev : ∀ᶠ ξ in 𝓝 (0 : ℝ), c < ‖unitaryFourier ψ ξ‖ :=
    hcont.eventually (lt_mem_nhds (by dsimp only [c]; linarith [norm_pos_iff.mpr hne]))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hbound : ∀ ξ ∈ Ioo (0 : ℝ) δ,
      ENNReal.ofReal (c ^ 2) * ENNReal.ofReal ξ⁻¹ ≤
        ENNReal.ofReal |ξ|⁻¹ * ENNReal.ofReal (‖unitaryFourier ψ ξ‖ ^ 2) := by
    intro ξ hξ
    have hdist : dist ξ 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hξ.1]
      exact hξ.2
    have hnorm : c < ‖unitaryFourier ψ ξ‖ := hball hdist
    have hsq : c ^ 2 ≤ ‖unitaryFourier ψ ξ‖ ^ 2 := by nlinarith [hc, hnorm]
    rw [abs_of_pos hξ.1, mul_comm (ENNReal.ofReal (c ^ 2))]
    exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hsq) zero_le
  have hlint_Ioo :
      ENNReal.ofReal (c ^ 2) * ∫⁻ ξ in Ioo (0 : ℝ) δ, ENNReal.ofReal ξ⁻¹ < ⊤ := by
    calc ENNReal.ofReal (c ^ 2) * ∫⁻ ξ in Ioo (0 : ℝ) δ, ENNReal.ofReal ξ⁻¹
        = ∫⁻ ξ in Ioo (0 : ℝ) δ, ENNReal.ofReal (c ^ 2) * ENNReal.ofReal ξ⁻¹ := by
          rw [lintegral_const_mul _ measurable_inv.ennreal_ofReal]
      _ ≤ ∫⁻ ξ in Ioo (0 : ℝ) δ,
            ENNReal.ofReal |ξ|⁻¹ * ENNReal.ofReal (‖unitaryFourier ψ ξ‖ ^ 2) :=
          setLIntegral_mono' measurableSet_Ioo hbound
      _ ≤ ∫⁻ ξ : ℝ, ENNReal.ofReal |ξ|⁻¹ * ENNReal.ofReal (‖unitaryFourier ψ ξ‖ ^ 2) :=
          setLIntegral_le_lintegral _ _
      _ < ⊤ := hlint_lt
  have hfin_inv : ∫⁻ ξ in Ioo (0 : ℝ) δ, ENNReal.ofReal ξ⁻¹ < ⊤ := by
    have hc2_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (c ^ 2) := ENNReal.ofReal_pos.mpr (sq_pos_of_pos hc)
    rcases ENNReal.mul_lt_top_iff.mp hlint_Ioo with ⟨_, hlt⟩ | h0 | h0
    · exact hlt
    · exact absurd h0 hc2_pos.ne'
    · rw [h0]
      exact ENNReal.zero_lt_top
  have hint_inv : IntegrableOn (fun ξ : ℝ ↦ ξ⁻¹) (Ioo (0 : ℝ) δ) volume := by
    refine ⟨measurable_inv.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    refine (setLIntegral_congr_fun measurableSet_Ioo fun ξ hξ ↦ ?_).trans_lt hfin_inv
    rw [Real.eNorm_eq_ofReal (inv_nonneg.mpr hξ.1.le)]
  have hintv : IntervalIntegrable (fun ξ : ℝ ↦ ξ⁻¹) volume 0 δ :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hδ.le).mpr hint_inv
  rw [_root_.intervalIntegrable_inv_iff] at hintv
  rcases hintv with h0 | hmem
  · exact hδ.ne h0
  · exact hmem Set.left_mem_uIcc

/-- **Necessity of vanishing mean (physical-space form)**: if $\psi \in L^1(\mathbb{R})$ has
finite admissibility constant $C_\psi < \infty$, then
$\int_{\mathbb{R}} \psi(x)\,\mathrm{d}x = 0$. -/
theorem integral_eq_zero_of_admissibilityConst_lt_top {ψ : ℝ → ℝ}
    (hψ : Integrable ψ) (hadm : waveletAdmissibilityConst ψ < ⊤) :
    ∫ x : ℝ, ψ x = 0 :=
  (unitaryFourier_zero_eq_zero_iff ψ).mp
    (unitaryFourier_zero_eq_zero_of_admissibilityConst_lt_top hψ hadm)

/-- Every admissible wavelet has vanishing mean: $\int_{\mathbb{R}} \psi(x)\,\mathrm{d}x = 0$. -/
theorem IsAdmissibleWavelet.integral_eq_zero {ψ : ℝ → ℝ} (hψ : IsAdmissibleWavelet ψ) :
    ∫ x : ℝ, ψ x = 0 :=
  integral_eq_zero_of_admissibilityConst_lt_top hψ.integrable hψ.admissibilityConst_lt_top

/-! ### Daubechies Sufficient Condition -/

private lemma norm_exp_ofReal_mul_I_sub_one_le_abs (θ : ℝ) :
    ‖Complex.exp (θ * Complex.I) - 1‖ ≤ |θ| := by
  have hsq : ‖Complex.exp (θ * Complex.I) - 1‖ ^ 2 ≤ |θ| ^ 2 := by
    have hnorm : ‖Complex.exp (θ * Complex.I) - 1‖ ^ 2 =
        (Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      ring
    have hcos : Real.cos θ - 1 = -2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul (θ / 2)
      have hsc := Real.sin_sq_add_cos_sq (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h
      linarith
    have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      simpa [show 2 * (θ / 2) = θ by ring] using Real.sin_two_mul (θ / 2)
    have htrig : (Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2 = (2 * |Real.sin (θ / 2)|) ^ 2 := by
      rw [hcos, hsin]
      have hsc : Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2 = 1 :=
        Real.sin_sq_add_cos_sq (θ / 2)
      calc (-2 * Real.sin (θ / 2) ^ 2) ^ 2 + (2 * Real.sin (θ / 2) * Real.cos (θ / 2)) ^ 2
          = 4 * Real.sin (θ / 2) ^ 2 * (Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2) := by ring
        _ = 4 * Real.sin (θ / 2) ^ 2 := by rw [hsc, mul_one]
        _ = (2 * |Real.sin (θ / 2)|) ^ 2 := by rw [mul_pow, sq_abs]; ring
    rw [hnorm, htrig]
    have hsin_le : 2 * |Real.sin (θ / 2)| ≤ |θ| := by
      calc 2 * |Real.sin (θ / 2)| ≤ 2 * |θ / 2| :=
            mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)
        _ = |θ| := by rw [abs_div, abs_two]; ring
    exact pow_le_pow_left₀ (by positivity) hsin_le 2
  exact le_of_sq_le_sq hsq (abs_nonneg θ)

private lemma norm_exp_ofReal_mul_I_sub_one_le_two_mul_rpow {β : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (θ : ℝ) :
    ‖Complex.exp (θ * Complex.I) - 1‖ ≤ 2 * |θ| ^ β := by
  by_cases hθ : |θ| ≤ 1
  · rcases eq_or_ne θ 0 with rfl | hθ0
    · simp [Real.zero_rpow hβ0.ne']
    · have hpos : 0 < |θ| := abs_pos.mpr hθ0
      have hrpow : |θ| ≤ |θ| ^ β := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos hθ hβ1
      calc ‖Complex.exp (θ * Complex.I) - 1‖ ≤ |θ| :=
            norm_exp_ofReal_mul_I_sub_one_le_abs θ
        _ ≤ |θ| ^ β := hrpow
        _ ≤ 2 * |θ| ^ β := le_mul_of_one_le_left (Real.rpow_nonneg (abs_nonneg θ) β) (by norm_num)
  · have hgt : 1 ≤ |θ| := (not_le.mp hθ).le
    have hrpow : 1 ≤ |θ| ^ β := Real.one_le_rpow hgt hβ0.le
    have htri : ‖Complex.exp (θ * Complex.I) - 1‖ ≤ 2 := by
      calc ‖Complex.exp (θ * Complex.I) - 1‖
          ≤ ‖Complex.exp (θ * Complex.I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [Complex.norm_exp_ofReal_mul_I, norm_one]
        _ = 2 := by norm_num
    linarith

private lemma integrable_abs_mul_rpow_of_moment {ψ : ℝ → ℝ} {α β : ℝ}
    (hβ0 : 0 < β) (hβα : β ≤ α) (hψ1 : Integrable ψ)
    (hmom : Integrable (fun x : ℝ ↦ |ψ x| * (1 + |x|) ^ α)) :
    Integrable (fun x : ℝ ↦ |ψ x| * |x| ^ β) := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ |ψ x| * |x| ^ β) volume :=
    hψ1.aestronglyMeasurable.norm.mul (by fun_prop)
  refine hmom.mono' hmeas (.of_forall fun x ↦ ?_)
  have hnonneg : 0 ≤ |ψ x| * |x| ^ β :=
    mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)
  rw [Real.norm_of_nonneg hnonneg]
  have h1 : |x| ^ β ≤ (1 + |x|) ^ β :=
    Real.rpow_le_rpow (abs_nonneg x) (by linarith [abs_nonneg x]) hβ0.le
  have h2 : (1 + |x|) ^ β ≤ (1 + |x|) ^ α :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg x]) hβα
  exact mul_le_mul_of_nonneg_left (h1.trans h2) (abs_nonneg _)

private lemma norm_unitaryFourier_le_of_moment {ψ : ℝ → ℝ} {α : ℝ} (hα : 0 < α)
    (hψ1 : Integrable ψ) (hmean : ∫ x : ℝ, ψ x = 0)
    (hmom : Integrable (fun x : ℝ ↦ |ψ x| * (1 + |x|) ^ α)) :
    let β : ℝ := min α 1
    let M : ℝ := ∫ x : ℝ, |ψ x| * (1 + |x|) ^ α
    ∀ ξ : ℝ, ‖unitaryFourier ψ ξ‖ ≤ (2 * M / Real.sqrt (2 * Real.pi)) * |ξ| ^ β := by
  intro β M ξ
  have hβ0 : 0 < β := lt_min hα zero_lt_one
  have hβ1 : β ≤ 1 := min_le_right α 1
  have hβα : β ≤ α := min_le_left α 1
  have hint_mom : Integrable (fun x : ℝ ↦ |ψ x| * |x| ^ β) :=
    integrable_abs_mul_rpow_of_moment hβ0 hβα hψ1 hmom
  have hM_mom : ∫ x : ℝ, |ψ x| * |x| ^ β ≤ M := by
    refine integral_mono hint_mom hmom fun x ↦ ?_
    have h1 : |x| ^ β ≤ (1 + |x|) ^ β :=
      Real.rpow_le_rpow (abs_nonneg x) (by linarith [abs_nonneg x]) hβ0.le
    have h2 : (1 + |x|) ^ β ≤ (1 + |x|) ^ α :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg x]) hβα
    exact mul_le_mul_of_nonneg_left (h1.trans h2) (abs_nonneg _)
  have hint_exp : Integrable (fun x : ℝ ↦ Complex.exp (-(Complex.I * ξ * x)) * ψ x) := by
    have hcont : Continuous fun x : ℝ ↦ Complex.exp (-(Complex.I * ξ * x)) := by fun_prop
    refine hψ1.norm.mono' (hcont.aestronglyMeasurable.mul hψ1.ofReal.aestronglyMeasurable)
      (.of_forall fun x ↦ ?_)
    rw [norm_mul, show -(Complex.I * (ξ : ℂ) * (x : ℂ)) = ((-ξ * x : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
  have hzero_c : ∫ x : ℝ, (ψ x : ℂ) = 0 := by
    rw [integral_complex_ofReal, hmean, Complex.ofReal_zero]
  have heq : unitaryFourier ψ ξ =
      ((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) *
        ∫ x : ℝ, (Complex.exp (-(Complex.I * ξ * x)) - 1) * ψ x := by
    rw [unitaryFourier_def]
    congr 1
    calc ∫ x : ℝ, Complex.exp (-(Complex.I * ξ * x)) * ψ x
        = (∫ x : ℝ, Complex.exp (-(Complex.I * ξ * x)) * ψ x) - ∫ x : ℝ, (ψ x : ℂ) := by
          rw [hzero_c, sub_zero]
      _ = ∫ x : ℝ, (Complex.exp (-(Complex.I * ξ * x)) * ψ x - (ψ x : ℂ)) :=
          (integral_sub hint_exp hψ1.ofReal).symm
      _ = ∫ x : ℝ, (Complex.exp (-(Complex.I * ξ * x)) - 1) * ψ x := by
          refine integral_congr_ae (.of_forall fun x ↦ ?_)
          ring
  rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hint_bnd : (∫ x : ℝ, ‖(Complex.exp (-(Complex.I * ξ * x)) - 1) * ψ x‖) ≤
      2 * |ξ| ^ β * M := by
    calc ∫ x : ℝ, ‖(Complex.exp (-(Complex.I * ξ * x)) - 1) * ψ x‖
        ≤ ∫ x : ℝ, (2 * |ξ| ^ β) * (|ψ x| * |x| ^ β) := by
          refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
            (hint_mom.const_mul _) (.of_forall fun x ↦ ?_)
          dsimp only
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            show -(Complex.I * (ξ : ℂ) * (x : ℂ)) = ((- (ξ * x) : ℝ) : ℂ) * Complex.I by
              push_cast; ring]
          have hcexp := norm_exp_ofReal_mul_I_sub_one_le_two_mul_rpow hβ0 hβ1 (-(ξ * x))
          rw [abs_neg, abs_mul, Real.mul_rpow (abs_nonneg ξ) (abs_nonneg x)] at hcexp
          calc ‖Complex.exp (((-(ξ * x) : ℝ) : ℂ) * Complex.I) - 1‖ * |ψ x|
              ≤ (2 * (|ξ| ^ β * |x| ^ β)) * |ψ x| :=
                mul_le_mul_of_nonneg_right hcexp (abs_nonneg _)
            _ = (2 * |ξ| ^ β) * (|ψ x| * |x| ^ β) := by ring
      _ = (2 * |ξ| ^ β) * ∫ x : ℝ, |ψ x| * |x| ^ β := integral_const_mul _ _
      _ ≤ (2 * |ξ| ^ β) * M := mul_le_mul_of_nonneg_left hM_mom (by positivity)
  calc (Real.sqrt (2 * Real.pi))⁻¹ *
        ‖∫ x : ℝ, (Complex.exp (-(Complex.I * ξ * x)) - 1) * ψ x‖
      ≤ (Real.sqrt (2 * Real.pi))⁻¹ *
        ∫ x : ℝ, ‖(Complex.exp (-(Complex.I * ξ * x)) - 1) * ψ x‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (2 * |ξ| ^ β * M) :=
        mul_le_mul_of_nonneg_left hint_bnd (by positivity)
    _ = (2 * M / Real.sqrt (2 * Real.pi)) * |ξ| ^ β := by ring

private lemma integrableOn_abs_rpow_Icc_neg_one_one {r : ℝ} (hr : -1 < r) :
    IntegrableOn (fun ξ : ℝ ↦ |ξ| ^ r) (Icc (-1 : ℝ) 1) volume := by
  have hint_Ioo : IntegrableOn (fun ξ : ℝ ↦ ξ ^ r) (Ioo (0 : ℝ) 1) volume :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr hr
  have hint_pos_Ioo : IntegrableOn (fun ξ : ℝ ↦ |ξ| ^ r) (Ioo (0 : ℝ) 1) volume :=
    hint_Ioo.congr_fun (fun ξ hξ ↦ by rw [abs_of_pos hξ.1]) measurableSet_Ioo
  have hint_pos : IntegrableOn (fun ξ : ℝ ↦ |ξ| ^ r) (Icc (0 : ℝ) 1) volume :=
    hint_pos_Ioo.congr_set_ae Ioo_ae_eq_Icc.symm
  have hint_neg : IntegrableOn (fun ξ : ℝ ↦ |ξ| ^ r) (Icc (-1 : ℝ) 0) volume := by
    have hpre : (fun ξ : ℝ ↦ -ξ) ⁻¹' Icc (0 : ℝ) 1 = Icc (-1 : ℝ) 0 := by
      ext ξ
      simp only [mem_preimage, mem_Icc]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hcomp := (hmp.integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding
      (s := Icc (0 : ℝ) 1) (f := fun ξ : ℝ ↦ |ξ| ^ r)).mpr hint_pos
    rw [hpre] at hcomp
    exact hcomp.congr_fun (fun ξ _ ↦ by simp [abs_neg]) measurableSet_Icc
  have hunion : Icc (-1 : ℝ) 1 = Icc (-1 : ℝ) 0 ∪ Icc (0 : ℝ) 1 :=
    (Icc_union_Icc_eq_Icc (by norm_num) zero_le_one).symm
  rw [hunion]
  exact hint_neg.union hint_pos

/-- **Daubechies sufficient condition (admissibility constant)**: if
$\psi \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$ has vanishing mean
$\int_{\mathbb{R}} \psi(x)\,\mathrm{d}x = 0$ and $\int_{\mathbb{R}} |\psi(x)|(1 +
|x|)^\alpha\,\mathrm{d}x < \infty$ for some $\alpha > 0$, then $C_\psi < \infty$. -/
theorem admissibilityConst_lt_top_of_moment {ψ : ℝ → ℝ} {α : ℝ} (hα : 0 < α)
    (hψ1 : Integrable ψ) (hψ2 : MemLp ψ 2 volume) (hmean : ∫ x : ℝ, ψ x = 0)
    (hmom : Integrable (fun x : ℝ ↦ |ψ x| * (1 + |x|) ^ α)) :
    waveletAdmissibilityConst ψ < ⊤ := by
  let β : ℝ := min α 1
  let M : ℝ := ∫ x : ℝ, |ψ x| * (1 + |x|) ^ α
  let C : ℝ := 2 * M / Real.sqrt (2 * Real.pi)
  have hβ0 : 0 < β := lt_min hα zero_lt_one
  have hM0 : 0 ≤ M := integral_nonneg fun x ↦ mul_nonneg (abs_nonneg _) (by positivity)
  have hC0 : 0 ≤ C := by positivity
  have hfour_bound : ∀ ξ : ℝ, ‖unitaryFourier ψ ξ‖ ≤ C * |ξ| ^ β :=
    norm_unitaryFourier_le_of_moment hα hψ1 hmean hmom
  have hsq_bound : ∀ ξ : ℝ, |ξ|⁻¹ * ‖unitaryFourier ψ ξ‖ ^ 2 ≤ C ^ 2 * |ξ| ^ (2 * β - 1) := by
    intro ξ
    have hsq : ‖unitaryFourier ψ ξ‖ ^ 2 ≤ C ^ 2 * |ξ| ^ (2 * β) := by
      have h1 : ‖unitaryFourier ψ ξ‖ ^ 2 ≤ (C * |ξ| ^ β) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hfour_bound ξ) 2
      have h2 : (|ξ| ^ β) ^ 2 = |ξ| ^ (2 * β) := by
        rw [← Real.rpow_natCast (|ξ| ^ β) 2, ← Real.rpow_mul (abs_nonneg ξ), Nat.cast_ofNat,
          mul_comm]
      calc ‖unitaryFourier ψ ξ‖ ^ 2 ≤ (C * |ξ| ^ β) ^ 2 := h1
        _ = C ^ 2 * (|ξ| ^ β) ^ 2 := mul_pow _ _ _
        _ = C ^ 2 * |ξ| ^ (2 * β) := by rw [h2]
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp only [abs_zero, inv_zero, zero_mul]
      exact mul_nonneg (sq_nonneg C) (Real.rpow_nonneg le_rfl _)
    · have habs : 0 < |ξ| := abs_pos.mpr hξ
      calc |ξ|⁻¹ * ‖unitaryFourier ψ ξ‖ ^ 2
          ≤ |ξ|⁻¹ * (C ^ 2 * |ξ| ^ (2 * β)) := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = C ^ 2 * (|ξ| ^ (-1 : ℝ) * |ξ| ^ (2 * β)) := by rw [Real.rpow_neg_one]; ring
        _ = C ^ 2 * |ξ| ^ (2 * β - 1) := by
          rw [← Real.rpow_add habs, show (-1 : ℝ) + 2 * β = 2 * β - 1 by ring]
  have hmeas_int : AEStronglyMeasurable (fun ξ : ℝ ↦ |ξ|⁻¹ * ‖unitaryFourier ψ ξ‖ ^ 2) volume :=
    (continuous_abs.measurable.inv.mul
      ((continuous_unitaryFourier hψ1).norm.pow 2).measurable).aestronglyMeasurable
  have hint_inner :
      IntegrableOn (fun ξ : ℝ ↦ |ξ|⁻¹ * ‖unitaryFourier ψ ξ‖ ^ 2) (Icc (-1 : ℝ) 1) volume := by
    have hdom : IntegrableOn (fun ξ : ℝ ↦ C ^ 2 * |ξ| ^ (2 * β - 1)) (Icc (-1 : ℝ) 1) volume :=
      (integrableOn_abs_rpow_Icc_neg_one_one (by linarith)).const_mul (C ^ 2)
    refine hdom.mono' hmeas_int.restrict (.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _))]
    exact hsq_bound ξ
  have hint_outer :
      IntegrableOn (fun ξ : ℝ ↦ |ξ|⁻¹ * ‖unitaryFourier ψ ξ‖ ^ 2) (Icc (-1 : ℝ) 1)ᶜ volume := by
    have hdom : IntegrableOn (fun ξ : ℝ ↦ ‖unitaryFourier ψ ξ‖ ^ 2) (Icc (-1 : ℝ) 1)ᶜ volume :=
      (integrable_norm_sq_unitaryFourier hψ1 hψ2).integrableOn
    refine hdom.mono' hmeas_int.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with ξ hξ
    have hgt : 1 < |ξ| := by
      by_contra hle
      exact hξ (abs_le.mp (not_lt.mp hle))
    have hinv : |ξ|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hgt.le
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _))]
    exact mul_le_of_le_one_left (sq_nonneg _) hinv
  have hint_all : Integrable (fun ξ : ℝ ↦ |ξ|⁻¹ * ‖unitaryFourier ψ ξ‖ ^ 2) volume := by
    rw [← integrableOn_univ, ← union_compl_self (Icc (-1 : ℝ) 1)]
    exact hint_inner.union hint_outer
  have hfin :
      ∫⁻ ξ : ℝ, ENNReal.ofReal |ξ|⁻¹ * ENNReal.ofReal (‖unitaryFourier ψ ξ‖ ^ 2) < ⊤ := by
    have heq :
        (fun ξ : ℝ ↦ ENNReal.ofReal |ξ|⁻¹ * ENNReal.ofReal (‖unitaryFourier ψ ξ‖ ^ 2)) =
          fun ξ : ℝ ↦ ‖|ξ|⁻¹ * ‖unitaryFourier ψ ξ‖ ^ 2‖ₑ := by
      ext ξ
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (abs_nonneg _)),
        Real.eNorm_eq_ofReal (mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (sq_nonneg _))]
    rw [heq]
    exact hint_all.hasFiniteIntegral
  rw [waveletAdmissibilityConst_def]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin

/-- **Daubechies sufficient condition (admissibility)**: if
$\psi \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$ has vanishing mean
$\int_{\mathbb{R}} \psi(x)\,\mathrm{d}x = 0$ and $\int_{\mathbb{R}} |\psi(x)|(1 +
|x|)^\alpha\,\mathrm{d}x < \infty$ for some $\alpha > 0$, then `Real.IsAdmissibleWavelet ψ`. -/
theorem isAdmissibleWavelet_of_moment {ψ : ℝ → ℝ} {α : ℝ} (hα : 0 < α)
    (hψ1 : Integrable ψ) (hψ2 : MemLp ψ 2 volume) (hmean : ∫ x : ℝ, ψ x = 0)
    (hmom : Integrable (fun x : ℝ ↦ |ψ x| * (1 + |x|) ^ α)) :
    IsAdmissibleWavelet ψ :=
  ⟨hψ1, hψ2, admissibilityConst_lt_top_of_moment hα hψ1 hψ2 hmean hmom⟩

/-! ### Admissible and Non-Admissible Witnesses -/

private noncomputable def haarMotherWavelet (x : ℝ) : ℝ :=
  (Real.sqrt 2)⁻¹ *
    (indicator (Ioo (0 : ℝ) 1) (fun _ ↦ 1) x - indicator (Ioo (-1 : ℝ) 0) (fun _ ↦ 1) x)

private lemma integrable_indicator_Ioo (a b : ℝ) :
    Integrable (indicator (Ioo a b) (fun _ : ℝ ↦ (1 : ℝ))) volume :=
  (integrable_indicator_iff measurableSet_Ioo).mpr
    (integrableOn_const (hs := measure_Ioo_lt_top.ne))

private lemma integrable_haarMotherWavelet : Integrable haarMotherWavelet volume :=
  ((integrable_indicator_Ioo 0 1).sub (integrable_indicator_Ioo (-1) 0)).const_mul _

private lemma haarMotherWavelet_sq (x : ℝ) :
    haarMotherWavelet x ^ 2 =
      (1 / 2 : ℝ) * indicator (Ioo (0 : ℝ) 1) (fun _ ↦ 1) x +
        (1 / 2 : ℝ) * indicator (Ioo (-1 : ℝ) 0) (fun _ ↦ 1) x := by
  dsimp only [haarMotherWavelet]
  by_cases hx1 : x ∈ Ioo (0 : ℝ) 1
  · have hx2 : x ∉ Ioo (-1 : ℝ) 0 := fun h ↦ absurd (hx1.1.trans h.2) (lt_irrefl 0)
    simp only [indicator_of_mem hx1, indicator_of_notMem hx2, sub_zero, mul_one, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), mul_zero, add_zero, one_div]
  · by_cases hx2 : x ∈ Ioo (-1 : ℝ) 0
    · simp only [indicator_of_notMem hx1, indicator_of_mem hx2, zero_sub, mul_neg, mul_one,
        neg_sq, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), mul_zero, zero_add, one_div]
    · simp [hx1, hx2]

private lemma integrable_haarMotherWavelet_sq :
    Integrable (fun x : ℝ ↦ haarMotherWavelet x ^ 2) volume := by
  have heq : (fun x : ℝ ↦ haarMotherWavelet x ^ 2) =
      fun x : ℝ ↦ (1 / 2 : ℝ) * indicator (Ioo (0 : ℝ) 1) (fun _ ↦ 1) x +
        (1 / 2 : ℝ) * indicator (Ioo (-1 : ℝ) 0) (fun _ ↦ 1) x :=
    funext haarMotherWavelet_sq
  rw [heq]
  exact ((integrable_indicator_Ioo 0 1).const_mul _).add
    ((integrable_indicator_Ioo (-1) 0).const_mul _)

/-- There exists an $L^2$-normalized admissible wavelet on `ℝ` (realized by the odd
$L^2$-normalized Haar mother wavelet supported on $(-1, 1)$). -/
theorem exists_isAdmissibleWavelet_witness :
    ∃ ψ : ℝ → ℝ, IsAdmissibleWavelet ψ ∧ ∫ x : ℝ, ψ x ^ 2 = 1 := by
  refine ⟨haarMotherWavelet, ?_, ?_⟩
  · have hψ1 : Integrable haarMotherWavelet volume := integrable_haarMotherWavelet
    have hψ2 : MemLp haarMotherWavelet 2 volume :=
      (memLp_two_iff_integrable_sq hψ1.aestronglyMeasurable).mpr integrable_haarMotherWavelet_sq
    have hmean : ∫ x : ℝ, haarMotherWavelet x = 0 := by
      dsimp only [haarMotherWavelet]
      rw [integral_const_mul,
        integral_sub (integrable_indicator_Ioo 0 1) (integrable_indicator_Ioo (-1) 0),
        integral_indicator measurableSet_Ioo, integral_indicator measurableSet_Ioo,
        setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
        Real.volume_real_Ioo_of_le (by norm_num), Real.volume_real_Ioo_of_le (by norm_num)]
      norm_num
    have hmom : Integrable (fun x : ℝ ↦ |haarMotherWavelet x| * (1 + |x|) ^ (1 : ℝ)) volume := by
      have hmeas :
          AEStronglyMeasurable (fun x : ℝ ↦ |haarMotherWavelet x| * (1 + |x|) ^ (1 : ℝ)) volume :=
        hψ1.aestronglyMeasurable.norm.mul (by fun_prop)
      refine (hψ1.norm.const_mul 2).mono' hmeas (.of_forall fun x ↦ ?_)
      have hnonneg : 0 ≤ |haarMotherWavelet x| * (1 + |x|) ^ (1 : ℝ) :=
        mul_nonneg (abs_nonneg _) (by positivity)
      rw [Real.norm_of_nonneg hnonneg, Real.rpow_one]
      by_cases hx1 : x ∈ Ioo (0 : ℝ) 1
      · have hxabs : 1 + |x| ≤ 2 := by rw [abs_of_pos hx1.1]; linarith [hx1.2]
        calc |haarMotherWavelet x| * (1 + |x|) ≤ |haarMotherWavelet x| * 2 :=
              mul_le_mul_of_nonneg_left hxabs (abs_nonneg _)
          _ = 2 * ‖haarMotherWavelet x‖ := by rw [Real.norm_eq_abs, mul_comm]
      · by_cases hx2 : x ∈ Ioo (-1 : ℝ) 0
        · have hxabs : 1 + |x| ≤ 2 := by rw [abs_of_neg hx2.2]; linarith [hx2.1]
          calc |haarMotherWavelet x| * (1 + |x|) ≤ |haarMotherWavelet x| * 2 :=
                mul_le_mul_of_nonneg_left hxabs (abs_nonneg _)
            _ = 2 * ‖haarMotherWavelet x‖ := by rw [Real.norm_eq_abs, mul_comm]
        · have hzero : haarMotherWavelet x = 0 := by simp [haarMotherWavelet, hx1, hx2]
          simp [hzero]
    exact isAdmissibleWavelet_of_moment zero_lt_one hψ1 hψ2 hmean hmom
  · have heq : (fun x : ℝ ↦ haarMotherWavelet x ^ 2) =
        fun x : ℝ ↦ (1 / 2 : ℝ) * indicator (Ioo (0 : ℝ) 1) (fun _ ↦ 1) x +
          (1 / 2 : ℝ) * indicator (Ioo (-1 : ℝ) 0) (fun _ ↦ 1) x :=
      funext haarMotherWavelet_sq
    rw [heq, integral_add ((integrable_indicator_Ioo 0 1).const_mul _)
        ((integrable_indicator_Ioo (-1) 0).const_mul _),
      integral_const_mul, integral_const_mul,
      integral_indicator measurableSet_Ioo, integral_indicator measurableSet_Ioo,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      Real.volume_real_Ioo_of_le (by norm_num), Real.volume_real_Ioo_of_le (by norm_num)]
    norm_num

/-- If $\psi \in L^1(\mathbb{R})$ has nonzero mean $\int_{\mathbb{R}} \psi(x)\,\mathrm{d}x \neq 0$,
then its wavelet admissibility constant is infinite (`⊤`). -/
theorem admissibilityConst_eq_top_of_integral_ne_zero {ψ : ℝ → ℝ} (hψ : Integrable ψ)
    (hne : ∫ x : ℝ, ψ x ≠ 0) :
    waveletAdmissibilityConst ψ = ⊤ := by
  by_contra hne_top
  exact hne (integral_eq_zero_of_admissibilityConst_lt_top hψ (lt_top_iff_ne_top.mpr hne_top))

/-- There exists an integrable, square-integrable function on `ℝ` that is not an admissible
wavelet (witnessed by the indicator of `(0, 1)`, which has mean `1`). -/
theorem exists_integrable_memLp_two_not_isAdmissibleWavelet :
    ∃ ψ : ℝ → ℝ, Integrable ψ ∧ MemLp ψ 2 volume ∧ ¬ IsAdmissibleWavelet ψ := by
  let ψ : ℝ → ℝ := indicator (Ioo (0 : ℝ) 1) (fun _ ↦ 1)
  have hψ1 : Integrable ψ volume := integrable_indicator_Ioo 0 1
  have hsq : (fun x : ℝ ↦ ψ x ^ 2) = ψ := by
    ext x
    by_cases hx : x ∈ Ioo (0 : ℝ) 1 <;> simp [ψ, hx]
  have hψ2 : MemLp ψ 2 volume := by
    rw [memLp_two_iff_integrable_sq hψ1.aestronglyMeasurable, hsq]
    exact hψ1
  have hmean : ∫ x : ℝ, ψ x = 1 := by
    simp only [ψ, integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Ioo_of_le zero_le_one, sub_zero]
  refine ⟨ψ, hψ1, hψ2, fun hadm ↦ ?_⟩
  have h0 := hadm.integral_eq_zero
  linarith

end Real
