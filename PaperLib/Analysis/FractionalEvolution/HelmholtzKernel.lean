module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Gamma
import TauCeti.Analysis.Fourier.ExpNegAbs

/-!
# One-Dimensional Helmholtz Green's Kernels and the Kato–Balakrishnan Fractional Laplacian

Explicit Green's kernels for $(s - d^2/dx^2)^{-1}$ ($s > 0$) on $\mathbb{R}$, periodic
$(-\pi, \pi)$, Dirichlet $[0, 1]$, and Neumann $[0, 1]$, plus the exact Fubini derivation of the
hypersingular integral $(-\Delta)^\alpha$ ($0 < \alpha < 1$) on $\mathbb{R}$ from the
Kato–Balakrishnan resolvent integral.

## Main declarations

* `lineHelmholtzKernel`, `integrable_lineHelmholtzKernel`, `integral_lineHelmholtzKernel`,
  `integral_exp_mul_I_mul_lineHelmholtzKernel`, `fourier_lineHelmholtzKernel`:
  whole-line 1D Helmholtz kernel, mass $s^{-1}$, oscillatory pairing, and Fourier symbol.
* `lineHelmholtzResolvent`, `lineHelmholtzResolvent_nonneg`, `abs_lineHelmholtzResolvent_le`,
  `lineHelmholtzResolvent_const`: whole-line resolvent, positivity, $L^\infty$ bound, constants.
* `fracLaplacianConst1D`, `fracLaplacianConst1D_pos`, `integral_kato_lineHelmholtzKernel`,
  `fracLaplacian1D`, `fracLaplacian1D_const`, `integrable_fracLaplacian1D_integrand`,
  `kato_eq_fracLaplacian1D`: 1D fractional Laplacian constant, Kato–Gamma identity, singular
  integral, integrability, and Kato–Balakrishnan Fubini equivalence.
* `periodicHelmholtzKernel`, `integral_periodicHelmholtzKernel`, `dirichletHelmholtzKernel`,
  `integral_dirichletHelmholtzKernel`, `integral_dirichletHelmholtzKernel_le`,
  `neumannHelmholtzKernel`, `integral_neumannHelmholtzKernel`: bounded-domain 1D Helmholtz kernels.
* `integral_mul_nonneg_of_kernel_nonneg`, `intervalIntegral_mul_nonneg_of_kernel_nonneg`:
  positivity transfer for integral operators with nonnegative kernels.

## References

* Chien-Hong Cho, Hisashi Okamoto, *A discretization for the nonlinear parabolic evolution
  equation of fractional order in space*, arXiv:2603.28155 (2026) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped FourierTransform Real

namespace FractionalEvolution

/-! ### Whole-line 1D Helmholtz Green's kernel and resolvent -/

/-- The one-dimensional whole-line Helmholtz Green's kernel for `(s - d²/dx²)⁻¹` at spectral
parameter `s`, defined by `exp (-√s * |x - y|) / (2 * √s)`. -/
def lineHelmholtzKernel (s x y : ℝ) : ℝ :=
  Real.exp (-Real.sqrt s * |x - y|) / (2 * Real.sqrt s)

theorem lineHelmholtzKernel_def (s x y : ℝ) :
    lineHelmholtzKernel s x y = Real.exp (-Real.sqrt s * |x - y|) / (2 * Real.sqrt s) := by rfl

/-- Symmetry of the whole-line Helmholtz kernel in its spatial arguments. -/
theorem lineHelmholtzKernel_symm (s x y : ℝ) :
    lineHelmholtzKernel s x y = lineHelmholtzKernel s y x := by
  simp only [lineHelmholtzKernel_def, abs_sub_comm]

@[simp]
theorem lineHelmholtzKernel_add (s x y a : ℝ) :
    lineHelmholtzKernel s (x + a) (y + a) = lineHelmholtzKernel s x y := by
  simp only [lineHelmholtzKernel_def, add_sub_add_right_eq_sub]

theorem lineHelmholtzKernel_eq_zero_sub (s x y : ℝ) :
    lineHelmholtzKernel s x y = lineHelmholtzKernel s 0 (y - x) := by
  simp only [lineHelmholtzKernel_def, zero_sub, abs_neg, abs_sub_comm]

@[simp]
theorem lineHelmholtzKernel_zero_neg (s z : ℝ) :
    lineHelmholtzKernel s 0 (-z) = lineHelmholtzKernel s 0 z := by
  simp only [lineHelmholtzKernel_def, zero_sub, neg_neg, abs_neg]

@[simp]
theorem lineHelmholtzKernel_self (s x : ℝ) :
    lineHelmholtzKernel s x x = (2 * Real.sqrt s)⁻¹ := by
  simp only [lineHelmholtzKernel_def, sub_self, abs_zero, mul_zero, Real.exp_zero, one_div]

/-- Strict positivity of the whole-line Helmholtz kernel for `s > 0`. -/
theorem lineHelmholtzKernel_pos {s : ℝ} (hs : 0 < s) (x y : ℝ) :
    0 < lineHelmholtzKernel s x y := by
  rw [lineHelmholtzKernel_def]
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  positivity

/-- Nonnegativity of the whole-line Helmholtz kernel for all real `s`, `x`, and `y`. -/
theorem lineHelmholtzKernel_nonneg (s x y : ℝ) :
    0 ≤ lineHelmholtzKernel s x y := by
  rw [lineHelmholtzKernel_def]; positivity

/-- For `s > 0`, the whole-line Helmholtz kernel `y ↦ lineHelmholtzKernel s x y` is integrable on
`ℝ`. -/
theorem integrable_lineHelmholtzKernel {s : ℝ} (hs : 0 < s) (x : ℝ) :
    Integrable (fun y : ℝ ↦ lineHelmholtzKernel s x y) := by
  have hbase : Integrable (fun y : ℝ ↦ Real.exp (-(Real.sqrt s * |y - x|)) / (2 * Real.sqrt s)) :=
    ((TauCeti.integrable_exp_neg_mul_abs (Real.sqrt_pos.mpr hs)).comp_sub_right x).div_const _
  refine hbase.congr (.of_forall fun y ↦ ?_)
  dsimp only; rw [lineHelmholtzKernel_def, abs_sub_comm, neg_mul]

/-- Exact total mass of the whole-line Helmholtz kernel: for `s > 0`,
`∫ y, lineHelmholtzKernel s x y = s⁻¹`. -/
theorem integral_lineHelmholtzKernel {s : ℝ} (hs : 0 < s) (x : ℝ) :
    ∫ y : ℝ, lineHelmholtzKernel s x y = s⁻¹ := by
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  calc
    ∫ y : ℝ, lineHelmholtzKernel s x y
        = ∫ y : ℝ, Real.exp (-(Real.sqrt s * |y - x|)) / (2 * Real.sqrt s) :=
          integral_congr_ae (.of_forall fun y ↦ by
            dsimp only; rw [lineHelmholtzKernel_def, abs_sub_comm, neg_mul])
    _ = (∫ y : ℝ, Real.exp (-(Real.sqrt s * |y - x|))) / (2 * Real.sqrt s) :=
          integral_div (2 * Real.sqrt s) _
    _ = (∫ y : ℝ, Real.exp (-(Real.sqrt s * |y|))) / (2 * Real.sqrt s) := by
          rw [integral_sub_right_eq_self (fun z : ℝ ↦ Real.exp (-(Real.sqrt s * |z|))) x]
    _ = (2 / Real.sqrt s) / (2 * Real.sqrt s) := by rw [TauCeti.integral_exp_neg_mul_abs hsq]
    _ = s⁻¹ := by
          have hmul : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs.le
          field_simp [hsq.ne', hs.ne']; linarith

/-- Oscillatory Fourier pairing of the whole-line Helmholtz kernel: for `s > 0` and any angular
frequency `ω : ℝ`, `∫ t, exp (ω * t * I) * lineHelmholtzKernel s 0 t = (s + ω ^ 2)⁻¹`. -/
theorem integral_exp_mul_I_mul_lineHelmholtzKernel {s : ℝ} (hs : 0 < s) (ω : ℝ) :
    (∫ t : ℝ, Complex.exp ((ω : ℂ) * t * Complex.I) * (lineHelmholtzKernel s 0 t : ℂ)) =
      ((s + ω ^ 2 : ℝ)⁻¹ : ℂ) := by
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hcalc :
      (∫ t : ℝ, Complex.exp ((ω : ℂ) * t * Complex.I) * (lineHelmholtzKernel s 0 t : ℂ)) =
        (∫ t : ℝ, Complex.exp ((ω : ℂ) * t * Complex.I) *
            (Real.exp (-(Real.sqrt s * |t|)) : ℂ)) / ((2 * Real.sqrt s : ℝ) : ℂ) := by
    rw [← integral_div]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    rw [lineHelmholtzKernel_def, zero_sub, abs_neg, neg_mul, Complex.ofReal_div, mul_div_assoc]
  rw [hcalc, TauCeti.integral_exp_mul_I_mul_exp_neg_mul_abs hsq ω, ← Complex.ofReal_div,
    ← Complex.ofReal_inv]
  congr 1
  rw [Real.sq_sqrt hs.le]
  have hpos : 0 < s + ω ^ 2 := by positivity
  field_simp [hsq.ne', hpos.ne']

/-- Fourier transform of the whole-line Helmholtz kernel in Mathlib's `𝓕` normalization:
for `s > 0` and `ξ : ℝ`, `𝓕 (fun t ↦ (lineHelmholtzKernel s 0 t : ℂ)) ξ = (s + (2πξ)²)⁻¹`. -/
theorem fourier_lineHelmholtzKernel {s : ℝ} (hs : 0 < s) (ξ : ℝ) :
    𝓕 (fun t : ℝ ↦ (lineHelmholtzKernel s 0 t : ℂ)) ξ =
      ((s + (2 * Real.pi * ξ) ^ 2 : ℝ)⁻¹ : ℂ) := by
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hscaled :
      𝓕 (fun t : ℝ ↦ (lineHelmholtzKernel s 0 t : ℂ)) ξ =
        𝓕 (fun t : ℝ ↦ (Real.exp (-(Real.sqrt s * |t|)) : ℂ)) ξ /
          ((2 * Real.sqrt s : ℝ) : ℂ) := by
    rw [Real.fourier_eq', Real.fourier_eq', ← integral_div]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    rw [smul_eq_mul, smul_eq_mul, lineHelmholtzKernel_def, zero_sub, abs_neg,
      neg_mul (Real.sqrt s), Complex.ofReal_div, mul_div_assoc]
  rw [hscaled, TauCeti.fourier_exp_neg_mul_abs hsq ξ, ← Complex.ofReal_div, ← Complex.ofReal_inv]
  congr 1
  rw [Real.sq_sqrt hs.le]
  have hpos : 0 < s + (2 * Real.pi * ξ) ^ 2 := by positivity
  field_simp [hsq.ne', hpos.ne']

/-- The whole-line 1D Helmholtz resolvent operator `(s - d²/dx²)⁻¹ u`, represented as convolution
against `lineHelmholtzKernel s`. -/
def lineHelmholtzResolvent (s : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y : ℝ, lineHelmholtzKernel s x y * u y

theorem lineHelmholtzResolvent_def (s : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    lineHelmholtzResolvent s u x = ∫ y : ℝ, lineHelmholtzKernel s x y * u y := by rfl

@[simp]
theorem lineHelmholtzResolvent_zero (s x : ℝ) :
    lineHelmholtzResolvent s (fun _ ↦ (0 : ℝ)) x = 0 := by
  simp [lineHelmholtzResolvent_def]

/-- Integrability of the resolvent integrand against any bounded measurable function for `s > 0`. -/
theorem integrable_lineHelmholtzKernel_mul {s M : ℝ} (hs : 0 < s) {u : ℝ → ℝ}
    (hu_meas : AEStronglyMeasurable u volume) (hu_bdd : ∀ y, |u y| ≤ M) (x : ℝ) :
    Integrable (fun y : ℝ ↦ lineHelmholtzKernel s x y * u y) := by
  refine ((integrable_lineHelmholtzKernel hs x).mul_const M).mono'
    ((integrable_lineHelmholtzKernel hs x).aestronglyMeasurable.mul hu_meas)
    (.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (lineHelmholtzKernel_nonneg s x y)]
  exact mul_le_mul_of_nonneg_left (hu_bdd y) (lineHelmholtzKernel_nonneg s x y)

/-- Positivity preservation of the whole-line Helmholtz resolvent operator. -/
theorem lineHelmholtzResolvent_nonneg (s : ℝ) {u : ℝ → ℝ} (hu : ∀ y, 0 ≤ u y) (x : ℝ) :
    0 ≤ lineHelmholtzResolvent s u x := by
  rw [lineHelmholtzResolvent_def]
  exact integral_nonneg fun y ↦ mul_nonneg (lineHelmholtzKernel_nonneg s x y) (hu y)

/-- Uniform `L∞` contraction estimate for the whole-line Helmholtz resolvent:
if `s > 0` and `∀ y, |u y| ≤ M`, then `|lineHelmholtzResolvent s u x| ≤ s⁻¹ * M`. -/
theorem abs_lineHelmholtzResolvent_le {s M : ℝ} (hs : 0 < s) {u : ℝ → ℝ}
    (hu_bdd : ∀ y, |u y| ≤ M) (x : ℝ) :
    |lineHelmholtzResolvent s u x| ≤ s⁻¹ * M := by
  rw [lineHelmholtzResolvent_def, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((integrable_lineHelmholtzKernel hs x).mul_const M)
    (.of_forall fun y ↦ ?_)).trans_eq ?_
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (lineHelmholtzKernel_nonneg s x y)]
    exact mul_le_mul_of_nonneg_left (hu_bdd y) (lineHelmholtzKernel_nonneg s x y)
  · rw [integral_mul_const, integral_lineHelmholtzKernel hs x]

/-- Action of the whole-line Helmholtz resolvent on constant functions:
`lineHelmholtzResolvent s (fun _ ↦ c) x = s⁻¹ * c` for `s > 0`. -/
theorem lineHelmholtzResolvent_const {s : ℝ} (hs : 0 < s) (c x : ℝ) :
    lineHelmholtzResolvent s (fun _ ↦ c) x = s⁻¹ * c := by
  rw [lineHelmholtzResolvent_def, integral_mul_const, integral_lineHelmholtzKernel hs x]

private lemma aestronglyMeasurable_second_diff {u : ℝ → ℝ}
    (hu_meas : AEStronglyMeasurable u volume) (x : ℝ) :
    AEStronglyMeasurable (fun h : ℝ ↦ 2 * u x - u (x + h) - u (x - h)) volume :=
  (aestronglyMeasurable_const.sub
    (hu_meas.comp_measurePreserving (measurePreserving_add_left volume x))).sub
    (hu_meas.comp_measurePreserving (volume.measurePreserving_sub_left x))

private theorem sub_mul_lineHelmholtzResolvent_eq {s M : ℝ} (hs : 0 < s) {u : ℝ → ℝ}
    (hu_meas : AEStronglyMeasurable u volume) (hu_bdd : ∀ y, |u y| ≤ M) (x : ℝ) :
    u x - s * lineHelmholtzResolvent s u x =
      (1 / 2 : ℝ) * ∫ h : ℝ,
        (s * lineHelmholtzKernel s 0 h) * (2 * u x - u (x + h) - u (x - h)) := by
  have hk0 : Integrable (fun h : ℝ ↦ s * lineHelmholtzKernel s 0 h) :=
    (integrable_lineHelmholtzKernel hs 0).const_mul s
  have hmass : ∫ h : ℝ, s * lineHelmholtzKernel s 0 h = 1 := by
    rw [integral_const_mul, integral_lineHelmholtzKernel hs 0, mul_inv_cancel₀ hs.ne']
  have hint_const : Integrable (fun h : ℝ ↦ (s * lineHelmholtzKernel s 0 h) * (2 * u x)) :=
    hk0.mul_const (2 * u x)
  have hint_shift : ∀ {v : ℝ → ℝ}, AEStronglyMeasurable v volume → (∀ h, |v h| ≤ M) →
      Integrable (fun h : ℝ ↦ (s * lineHelmholtzKernel s 0 h) * v h) := fun hv hv_bdd ↦ by
    refine (hk0.mul_const M).mono' (hk0.aestronglyMeasurable.mul hv) (.of_forall fun h ↦ ?_)
    have hnn : 0 ≤ s * lineHelmholtzKernel s 0 h :=
      mul_nonneg hs.le (lineHelmholtzKernel_nonneg s 0 h)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left (hv_bdd h) hnn
  have hint_add : Integrable (fun h : ℝ ↦ (s * lineHelmholtzKernel s 0 h) * u (x + h)) :=
    hint_shift (hu_meas.comp_measurePreserving (measurePreserving_add_left volume x))
      (fun h ↦ hu_bdd (x + h))
  have hint_sub : Integrable (fun h : ℝ ↦ (s * lineHelmholtzKernel s 0 h) * u (x - h)) :=
    hint_shift (hu_meas.comp_measurePreserving (volume.measurePreserving_sub_left x))
      (fun h ↦ hu_bdd (x - h))
  have hI_add : (∫ h : ℝ, (s * lineHelmholtzKernel s 0 h) * u (x + h)) =
      s * lineHelmholtzResolvent s u x := by
    rw [lineHelmholtzResolvent_def, ← integral_const_mul,
      ← integral_add_left_eq_self (fun y : ℝ ↦ s * (lineHelmholtzKernel s x y * u y)) x]
    refine integral_congr_ae (.of_forall fun h ↦ ?_)
    dsimp only; rw [lineHelmholtzKernel_eq_zero_sub s x (x + h), add_sub_cancel_left, mul_assoc]
  have hI_sub : (∫ h : ℝ, (s * lineHelmholtzKernel s 0 h) * u (x - h)) =
      s * lineHelmholtzResolvent s u x := by
    rw [← hI_add, ← integral_neg_eq_self (fun h : ℝ ↦ (s * lineHelmholtzKernel s 0 h) * u (x + h))]
    refine integral_congr_ae (.of_forall fun h ↦ ?_)
    dsimp only; rw [lineHelmholtzKernel_zero_neg, ← sub_eq_add_neg]
  have h12 : Integrable (fun h : ℝ ↦ (s * lineHelmholtzKernel s 0 h) * (2 * u x) -
      (s * lineHelmholtzKernel s 0 h) * u (x + h)) := hint_const.sub hint_add
  have hpt : (fun h : ℝ ↦ (s * lineHelmholtzKernel s 0 h) * (2 * u x - u (x + h) - u (x - h))) =
      fun h : ℝ ↦ ((s * lineHelmholtzKernel s 0 h) * (2 * u x) -
        (s * lineHelmholtzKernel s 0 h) * u (x + h)) -
          (s * lineHelmholtzKernel s 0 h) * u (x - h) := funext fun h ↦ by ring
  rw [hpt, integral_sub h12 hint_sub, integral_sub hint_const hint_add, integral_mul_const, hmass,
    one_mul, hI_add, hI_sub]
  ring

/-! ### Kato–Balakrishnan derivation of the 1D fractional Laplacian -/

/-- The one-dimensional fractional Laplacian normalization constant
`c_{1, α} = (sin (π * α) / π) * Γ (2 * α + 1)`. -/
def fracLaplacianConst1D (α : ℝ) : ℝ :=
  (Real.sin (Real.pi * α) / Real.pi) * Real.Gamma (2 * α + 1)

theorem fracLaplacianConst1D_def (α : ℝ) :
    fracLaplacianConst1D α = (Real.sin (Real.pi * α) / Real.pi) * Real.Gamma (2 * α + 1) := by rfl

/-- Positivity of the 1D fractional Laplacian normalization constant for `0 < α < 1`. -/
theorem fracLaplacianConst1D_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < fracLaplacianConst1D α := by
  rw [fracLaplacianConst1D_def]
  have hsin : 0 < Real.sin (Real.pi * α) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hα0) (by nlinarith [Real.pi_pos])
  have hΓ : 0 < Real.Gamma (2 * α + 1) := Real.Gamma_pos_of_pos (by linarith)
  positivity

private theorem integral_rpow_mul_lineHelmholtzKernel {α z : ℝ} (hα0 : 0 < α) (hz : z ≠ 0) :
    ∫ s in Ioi (0 : ℝ), s ^ (α - 1) * (s * lineHelmholtzKernel s 0 z) =
      Real.Gamma (2 * α + 1) * |z| ^ (-(1 + 2 * α)) := by
  have hz_pos : 0 < |z| := abs_pos.mpr hz
  have hrew :
      (∫ s in Ioi (0 : ℝ), s ^ (α - 1) * (s * lineHelmholtzKernel s 0 z)) =
        (1 / 2 : ℝ) *
          ∫ s in Ioi (0 : ℝ), s ^ (α - 1 / 2) * Real.exp (-|z| * s ^ (1 / 2 : ℝ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    rw [lineHelmholtzKernel_def, zero_sub, abs_neg, Real.sqrt_eq_rpow]
    have hpow : s ^ (α - 1) * s / s ^ (1 / 2 : ℝ) = s ^ (α - 1 / 2) := by
      rw [← Real.rpow_add_one hs.ne', ← Real.rpow_sub hs]; congr 1; ring
    rw [show -(s ^ (1 / 2 : ℝ)) * |z| = -|z| * s ^ (1 / 2 : ℝ) by ring, ← hpow]; ring
  rw [hrew, integral_rpow_mul_exp_neg_mul_rpow (p := (1 / 2 : ℝ)) (q := α - 1 / 2) (b := |z|)
    (by norm_num) (by linarith) hz_pos,
    show (α - 1 / 2 + 1) / (1 / 2 : ℝ) = 2 * α + 1 by ring,
    show -(α - 1 / 2 + 1) / (1 / 2 : ℝ) = -(1 + 2 * α) by ring]
  ring

private theorem integrableOn_rpow_mul_lineHelmholtzKernel {α z : ℝ} (hα0 : 0 < α) (hz : z ≠ 0) :
    IntegrableOn (fun s : ℝ ↦ s ^ (α - 1) * (s * lineHelmholtzKernel s 0 z)) (Ioi 0) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_rpow_mul_lineHelmholtzKernel hα0 hz]
  exact (mul_pos (Real.Gamma_pos_of_pos (by linarith))
    (Real.rpow_pos_of_pos (abs_pos.mpr hz) _)).ne'

/-- Exact Kato–Balakrishnan kernel identity on `ℝ`: for `α > 0` and `z ≠ 0`,
`(sin (π * α) / π) * ∫ s in Ioi 0, s ^ (α - 1) * (s * lineHelmholtzKernel s 0 z) =
  fracLaplacianConst1D α * |z| ^ (-(1 + 2 * α))`. -/
theorem integral_kato_lineHelmholtzKernel {α z : ℝ} (hα0 : 0 < α) (hz : z ≠ 0) :
    (Real.sin (Real.pi * α) / Real.pi) *
        ∫ s in Ioi (0 : ℝ), s ^ (α - 1) * (s * lineHelmholtzKernel s 0 z) =
      fracLaplacianConst1D α * |z| ^ (-(1 + 2 * α)) := by
  rw [integral_rpow_mul_lineHelmholtzKernel hα0 hz, fracLaplacianConst1D_def, mul_assoc]

/-- The one-dimensional singular integral fractional Laplacian `(-Δ)^α u` of order `α ∈ (0, 1)`,
defined via the symmetrized second difference:
`(fracLaplacianConst1D α / 2) * ∫ h, (2 * u x - u (x + h) - u (x - h)) / |h| ^ (1 + 2 * α)`. -/
def fracLaplacian1D (α : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  (fracLaplacianConst1D α / 2) *
    ∫ h : ℝ, (2 * u x - u (x + h) - u (x - h)) / |h| ^ (1 + 2 * α)

theorem fracLaplacian1D_def (α : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    fracLaplacian1D α u x =
      (fracLaplacianConst1D α / 2) *
        ∫ h : ℝ, (2 * u x - u (x + h) - u (x - h)) / |h| ^ (1 + 2 * α) := by rfl

/-- The 1D fractional Laplacian annihilates every constant function. -/
@[simp]
theorem fracLaplacian1D_const (α c x : ℝ) :
    fracLaplacian1D α (fun _ ↦ c) x = 0 := by
  have hzero : ∀ h : ℝ, (2 * c - c - c) / |h| ^ (1 + 2 * α) = 0 := fun h ↦ by ring
  simp [fracLaplacian1D_def, hzero]

private lemma abs_second_diff_le {M : ℝ} {u : ℝ → ℝ} (hu_bdd : ∀ y, |u y| ≤ M) (x h : ℝ) :
    |2 * u x - u (x + h) - u (x - h)| ≤ 4 * M := by
  have h1 := abs_sub (2 * u x - u (x + h)) (u (x - h))
  have h2 := abs_sub (2 * u x) (u (x + h))
  have h3 : |2 * u x| = 2 * |u x| := by rw [abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
  linarith [hu_bdd x, hu_bdd (x + h), hu_bdd (x - h)]

/-- Integrability of the symmetrized singular-integral integrand of `(-Δ)^α u` at `x` for
`0 < α < 1`, assuming `u` is bounded, measurable, and obeys a local second-order difference bound
at `x`. -/
theorem integrable_fracLaplacian1D_integrand {α M : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {u : ℝ → ℝ} (hu_meas : AEStronglyMeasurable u volume) (hu_bdd : ∀ y, |u y| ≤ M) {x : ℝ}
    (hu_quad : ∃ C δ, 0 < δ ∧ ∀ h, |h| ≤ δ → |2 * u x - u (x + h) - u (x - h)| ≤ C * h ^ 2) :
    Integrable (fun h : ℝ ↦ (2 * u x - u (x + h) - u (x - h)) / |h| ^ (1 + 2 * α)) := by
  obtain ⟨C, δ, hδ, hquad⟩ := hu_quad
  let g : ℝ → ℝ := fun h ↦ (2 * u x - u (x + h) - u (x - h)) / |h| ^ (1 + 2 * α)
  have hmeas_g : AEStronglyMeasurable g volume := by
    have hinv : AEStronglyMeasurable (fun h : ℝ ↦ (|h| ^ (1 + 2 * α))⁻¹) volume :=
      (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).measurable.inv.aestronglyMeasurable
    have hmul : g = (fun h : ℝ ↦ 2 * u x - u (x + h) - u (x - h)) *
        (fun h : ℝ ↦ (|h| ^ (1 + 2 * α))⁻¹) := funext fun h ↦ div_eq_mul_inv _ _
    rw [hmul]
    exact (aestronglyMeasurable_second_diff hu_meas x).mul hinv
  have hIoo_pos : IntegrableOn (fun h : ℝ ↦ |h| ^ (1 - 2 * α)) (Ioo 0 δ) :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff (s := 1 - 2 * α) hδ).2 (by linarith)).congr_fun
      (fun h hh ↦ by dsimp only; rw [abs_of_pos hh.1]) measurableSet_Ioo
  have hIoo_neg : IntegrableOn (fun h : ℝ ↦ |h| ^ (1 - 2 * α)) (Ioo (-δ) 0) := by
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (s := Ioo 0 δ) (f := fun h : ℝ ↦ |h| ^ (1 - 2 * α))
    rw [show Neg.neg ⁻¹' Ioo (0 : ℝ) δ = Ioo (-δ) 0 by
      ext t; simp only [mem_preimage, mem_Ioo]
      constructor <;> intro h <;> constructor <;> linarith] at hmp
    exact (hmp.mpr hIoo_pos).congr_fun (fun h _ ↦ by simp [Function.comp_apply]) measurableSet_Ioo
  have hnear_open : IntegrableOn g (Ioo (-δ) 0 ∪ Ioo 0 δ) := by
    refine ((hIoo_neg.union hIoo_pos).const_mul |C|).mono' hmeas_g.restrict ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.union measurableSet_Ioo)] with h hh
    have hne : h ≠ 0 := by rcases hh with h1 | h2 <;> [exact h1.2.ne; exact h2.1.ne']
    have habs_le : |h| ≤ δ := by
      rcases hh with h1 | h2
      · rw [abs_of_neg h1.2]; linarith [h1.1]
      · rw [abs_of_pos h2.1]; linarith [h2.2]
    have habs_pos : 0 < |h| := abs_pos.mpr hne
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg habs_pos.le _)]
    calc |2 * u x - u (x + h) - u (x - h)| / |h| ^ (1 + 2 * α)
        ≤ (C * h ^ 2) / |h| ^ (1 + 2 * α) :=
          div_le_div_of_nonneg_right (hquad h habs_le) (Real.rpow_nonneg habs_pos.le _)
      _ ≤ (|C| * |h| ^ (2 : ℝ)) / |h| ^ (1 + 2 * α) := by
          rw [Real.rpow_two, sq_abs]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg h))
            (Real.rpow_nonneg habs_pos.le _)
      _ = |C| * |h| ^ (1 - 2 * α) := by
          rw [mul_div_assoc, ← Real.rpow_sub habs_pos]; congr 2; ring
  have hnear : IntegrableOn g (Icc (-δ) δ) := by
    refine hnear_open.congr_set_ae (ae_eq_set.mpr ⟨measure_mono_null (t := ({-δ, 0, δ} : Set ℝ))
      (fun h ⟨⟨h1, h2⟩, hnot⟩ ↦ by
        simp only [mem_union, mem_Ioo, not_or, not_and_or, not_lt, mem_insert_iff,
          mem_singleton_iff] at hnot ⊢
        rcases lt_trichotomy h 0 with hlt | rfl | hgt
        · rcases hnot.1 with hle | hge
          · exact Or.inl (le_antisymm hle h1)
          · linarith
        · exact Or.inr (Or.inl rfl)
        · rcases hnot.2 with hle | hge
          · linarith
          · exact Or.inr (Or.inr (le_antisymm h2 hge)))
      ((Set.toFinite _).measure_zero volume), by
        rw [sdiff_eq_empty.mpr fun h hh ↦ by
          rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩, measure_empty]⟩)
  have hdom_pos : IntegrableOn (fun h : ℝ ↦ (4 * M) * h ^ (-(1 + 2 * α))) (Ioi δ) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hδ).const_mul (4 * M)
  have hfar_pos : IntegrableOn g (Ioi δ) := by
    refine hdom_pos.mono' hmeas_g.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with h (hh : δ < h)
    have hh0 : 0 < h := hδ.trans hh
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hh0, abs_of_nonneg (Real.rpow_nonneg hh0.le _),
      div_eq_mul_inv, ← Real.rpow_neg hh0.le]
    exact mul_le_mul_of_nonneg_right (abs_second_diff_le hu_bdd x h) (Real.rpow_nonneg hh0.le _)
  have hfar_neg : IntegrableOn g (Iio (-δ)) := by
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (s := Ioi δ)
      (f := fun h : ℝ ↦ (4 * M) * h ^ (-(1 + 2 * α)))
    rw [show Neg.neg ⁻¹' Ioi δ = Iio (-δ) by
      ext t; simp only [mem_preimage, mem_Ioi, mem_Iio]; constructor <;> intro h <;> linarith]
      at hmp
    refine (hmp.mpr hdom_pos).mono' hmeas_g.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Iio] with h (hh : h < -δ)
    have hneg0 : 0 < -h := by linarith
    rw [Real.norm_eq_abs, abs_div, abs_of_neg (by linarith : h < 0),
      abs_of_nonneg (Real.rpow_nonneg hneg0.le _), div_eq_mul_inv, ← Real.rpow_neg hneg0.le]
    exact mul_le_mul_of_nonneg_right (abs_second_diff_le hu_bdd x h) (Real.rpow_nonneg hneg0.le _)
  rw [← integrableOn_univ, show (univ : Set ℝ) = (Icc (-δ) δ ∪ Ioi δ) ∪ Iio (-δ) by
    ext h; simp only [mem_univ, mem_union, mem_Icc, mem_Ioi, mem_Iio, true_iff]
    by_cases h1 : h < -δ
    · exact Or.inr h1
    · by_cases h2 : δ < h
      · exact Or.inl (Or.inr h2)
      · exact Or.inl (Or.inl ⟨not_lt.mp h1, not_lt.mp h2⟩)]
  exact (hnear.union hfar_pos).union hfar_neg

/-- **Fubini equivalence between the Kato–Balakrishnan resolvent integral and the singular-integral
fractional Laplacian on `ℝ`**: for `0 < α < 1` and any bounded measurable function `u : ℝ → ℝ`
obeying a local quadratic second-difference bound at `x`,
`(sin (π * α) / π) * ∫ s in Ioi 0, s ^ (α - 1) * (u x - s * lineHelmholtzResolvent s u x) =
  fracLaplacian1D α u x`. -/
theorem kato_eq_fracLaplacian1D {α M : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {u : ℝ → ℝ} (hu_meas : AEStronglyMeasurable u volume) (hu_bdd : ∀ y, |u y| ≤ M) {x : ℝ}
    (hu_quad : ∃ C δ, 0 < δ ∧ ∀ h, |h| ≤ δ → |2 * u x - u (x + h) - u (x - h)| ≤ C * h ^ 2) :
    (Real.sin (Real.pi * α) / Real.pi) *
        ∫ s in Ioi (0 : ℝ), s ^ (α - 1) * (u x - s * lineHelmholtzResolvent s u x) =
      fracLaplacian1D α u x := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let diff : ℝ → ℝ := fun h ↦ 2 * u x - u (x + h) - u (x - h)
  let F : ℝ → ℝ → ℝ := fun s h ↦ s ^ (α - 1) * (s * lineHelmholtzKernel s 0 h) * diff h
  have hK_meas :
      Measurable (fun p : ℝ × ℝ ↦ p.1 ^ (α - 1) * (p.1 * lineHelmholtzKernel p.1 0 p.2)) := by
    simp only [lineHelmholtzKernel_def]; fun_prop
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (μ.prod volume) :=
    hK_meas.aestronglyMeasurable.mul
      ((aestronglyMeasurable_second_diff hu_meas x).comp_snd (μ := μ))
  have hae_nz : ∀ᵐ h : ℝ ∂volume, h ≠ 0 := by rw [ae_iff]; simp
  have hinner_int : ∀ᵐ h : ℝ ∂volume, Integrable (fun s : ℝ ↦ F s h) μ :=
    hae_nz.mono fun h hh ↦ (integrableOn_rpow_mul_lineHelmholtzKernel hα0 hh).mul_const (diff h)
  have hinner_norm :
      (fun h : ℝ ↦ ∫ s : ℝ, ‖F s h‖ ∂μ) =ᵐ[volume]
        fun h : ℝ ↦ Real.Gamma (2 * α + 1) * ‖diff h / |h| ^ (1 + 2 * α)‖ := by
    filter_upwards [hae_nz] with h hh
    have hh_pos : 0 < |h| := abs_pos.mpr hh
    have heq :
        (∫ s : ℝ, ‖F s h‖ ∂μ) =
          ∫ s in Ioi (0 : ℝ), (s ^ (α - 1) * (s * lineHelmholtzKernel s 0 h)) * |diff h| := by
      refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
      have hnn : 0 ≤ s ^ (α - 1) * (s * lineHelmholtzKernel s 0 h) :=
        mul_nonneg (Real.rpow_nonneg hs.le _) (mul_nonneg hs.le (lineHelmholtzKernel_nonneg s 0 h))
      simp only [F, Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
    rw [heq, integral_mul_const, integral_rpow_mul_lineHelmholtzKernel hα0 hh, Real.norm_eq_abs,
      abs_div, abs_of_nonneg (Real.rpow_nonneg hh_pos.le _), div_eq_mul_inv,
      ← Real.rpow_neg hh_pos.le]
    ring
  have houter_int : Integrable (fun h : ℝ ↦ ∫ s : ℝ, ‖F s h‖ ∂μ) volume :=
    (((integrable_fracLaplacian1D_integrand hα0 hα1 hu_meas hu_bdd hu_quad).norm).const_mul
      (Real.Gamma (2 * α + 1))).congr hinner_norm.symm
  have hswap := integral_integral_swap ((integrable_prod_iff' hF_meas).mpr ⟨hinner_int, houter_int⟩)
  have hlhs :
      (∫ s : ℝ, ∫ h : ℝ, F s h ∂volume ∂μ) =
        2 * ∫ s in Ioi (0 : ℝ), s ^ (α - 1) * (u x - s * lineHelmholtzResolvent s u x) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    have hinner : (∫ h : ℝ, F s h) =
        s ^ (α - 1) * ∫ h : ℝ, (s * lineHelmholtzKernel s 0 h) * diff h := by
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun h ↦ by simp only [F]; ring)
    rw [hinner, sub_mul_lineHelmholtzResolvent_eq hs hu_meas hu_bdd x]; ring
  have hrhs :
      (∫ h : ℝ, ∫ s : ℝ, F s h ∂μ) =
        Real.Gamma (2 * α + 1) * ∫ h : ℝ, diff h / |h| ^ (1 + 2 * α) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (hae_nz.mono fun h hh ↦ ?_)
    have hh_pos : 0 < |h| := abs_pos.mpr hh
    have hinner : (∫ s : ℝ, F s h ∂μ) =
        (∫ s in Ioi (0 : ℝ), s ^ (α - 1) * (s * lineHelmholtzKernel s 0 h)) * diff h :=
      integral_mul_const (diff h) _
    dsimp only
    rw [hinner, integral_rpow_mul_lineHelmholtzKernel hα0 hh, div_eq_mul_inv,
      ← Real.rpow_neg hh_pos.le]
    ring
  rw [hlhs, hrhs] at hswap
  rw [fracLaplacian1D_def, fracLaplacianConst1D_def]
  have hhalf :
      ∫ s in Ioi (0 : ℝ), s ^ (α - 1) * (u x - s * lineHelmholtzResolvent s u x) =
        (Real.Gamma (2 * α + 1) / 2) * ∫ h : ℝ, diff h / |h| ^ (1 + 2 * α) := by linarith
  rw [hhalf]; simp only [diff]; ring

/-! ### Bounded-domain 1D Helmholtz Green's kernels -/

private lemma integral_cosh_affine {a : ℝ} (ha : a ≠ 0) (c u v : ℝ) :
    ∫ y in u..v, Real.cosh (a * y + c) = (Real.sinh (a * v + c) - Real.sinh (a * u + c)) / a := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := u) (b := v)
    (f := fun y : ℝ ↦ Real.sinh (a * y + c) / a) (f' := fun y : ℝ ↦ Real.cosh (a * y + c))
    (fun y _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ a * t + c) a y := by
        simpa using ((hasDerivAt_id y).const_mul a).add_const c
      exact (((Real.hasDerivAt_sinh _).comp y hlin).div_const a).congr_deriv (by field_simp [ha]))
    ((by fun_prop : Continuous fun y : ℝ ↦ Real.cosh (a * y + c)).intervalIntegrable u v)
  rw [hftc, sub_div]

private lemma integral_sinh_affine {a : ℝ} (ha : a ≠ 0) (c u v : ℝ) :
    ∫ y in u..v, Real.sinh (a * y + c) = (Real.cosh (a * v + c) - Real.cosh (a * u + c)) / a := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := u) (b := v)
    (f := fun y : ℝ ↦ Real.cosh (a * y + c) / a) (f' := fun y : ℝ ↦ Real.sinh (a * y + c))
    (fun y _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ a * t + c) a y := by
        simpa using ((hasDerivAt_id y).const_mul a).add_const c
      exact (((Real.hasDerivAt_cosh _).comp y hlin).div_const a).congr_deriv (by field_simp [ha]))
    ((by fun_prop : Continuous fun y : ℝ ↦ Real.sinh (a * y + c)).intervalIntegrable u v)
  rw [hftc, sub_div]

/-- Periodic 1D Helmholtz Green's kernel on `(-π, π)` for `(s - d²/dx²)⁻¹` (`s > 0`):
`cosh (√s * (π - |x - y|)) / (2 * √s * sinh (√s * π))`. -/
def periodicHelmholtzKernel (s x y : ℝ) : ℝ :=
  Real.cosh (Real.sqrt s * (Real.pi - |x - y|)) /
    (2 * Real.sqrt s * Real.sinh (Real.sqrt s * Real.pi))

theorem periodicHelmholtzKernel_def (s x y : ℝ) :
    periodicHelmholtzKernel s x y =
      Real.cosh (Real.sqrt s * (Real.pi - |x - y|)) /
        (2 * Real.sqrt s * Real.sinh (Real.sqrt s * Real.pi)) := by rfl

/-- Symmetry of the periodic 1D Helmholtz kernel. -/
theorem periodicHelmholtzKernel_symm (s x y : ℝ) :
    periodicHelmholtzKernel s x y = periodicHelmholtzKernel s y x := by
  simp only [periodicHelmholtzKernel_def, abs_sub_comm]

@[simp]
theorem periodicHelmholtzKernel_self (s x : ℝ) :
    periodicHelmholtzKernel s x x =
      Real.cosh (Real.sqrt s * Real.pi) /
        (2 * Real.sqrt s * Real.sinh (Real.sqrt s * Real.pi)) := by
  simp only [periodicHelmholtzKernel_def, sub_self, abs_zero, sub_zero]

/-- Strict positivity of the periodic 1D Helmholtz kernel for `s > 0`. -/
theorem periodicHelmholtzKernel_pos {s : ℝ} (hs : 0 < s) (x y : ℝ) :
    0 < periodicHelmholtzKernel s x y :=
  div_pos (Real.cosh_pos _) (mul_pos (mul_pos zero_lt_two (Real.sqrt_pos.mpr hs))
    (Real.sinh_pos_iff.mpr (mul_pos (Real.sqrt_pos.mpr hs) Real.pi_pos)))

/-- Nonnegativity of the periodic 1D Helmholtz kernel. -/
theorem periodicHelmholtzKernel_nonneg (s x y : ℝ) :
    0 ≤ periodicHelmholtzKernel s x y :=
  div_nonneg (Real.cosh_pos _).le (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg s))
    (Real.sinh_nonneg_iff.mpr (mul_nonneg (Real.sqrt_nonneg s) Real.pi_pos.le)))

/-- Exact total mass of the periodic 1D Helmholtz kernel over `[-π, π]`: for `s > 0` and
`x ∈ [-π, π]`, `∫ y in (-π)..π, periodicHelmholtzKernel s x y = s⁻¹`. -/
theorem integral_periodicHelmholtzKernel {s x : ℝ} (hs : 0 < s) (hx : x ∈ Icc (-Real.pi) Real.pi) :
    ∫ y in (-Real.pi)..Real.pi, periodicHelmholtzKernel s x y = s⁻¹ := by
  set a : ℝ := Real.sqrt s
  have ha : 0 < a := Real.sqrt_pos.mpr hs
  have hsinh : 0 < Real.sinh (a * Real.pi) := Real.sinh_pos_iff.mpr (mul_pos ha Real.pi_pos)
  have hcont : Continuous (fun y : ℝ ↦ Real.cosh (a * (Real.pi - |x - y|))) := by fun_prop
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable (-Real.pi) x) (hcont.intervalIntegrable x Real.pi)).symm
  have hleft : (∫ y in (-Real.pi)..x, Real.cosh (a * (Real.pi - |x - y|))) =
      (Real.sinh (a * Real.pi) + Real.sinh (a * x)) / a := by
    rw [intervalIntegral.integral_congr (g := fun y : ℝ ↦ Real.cosh (a * y + a * (Real.pi - x)))
        fun y hy ↦ by
          rw [uIcc_of_le hx.1] at hy; rw [abs_of_nonneg (sub_nonneg.mpr hy.2)]
          congr 1; ring,
      integral_cosh_affine ha.ne', show a * x + a * (Real.pi - x) = a * Real.pi by ring,
      show a * -Real.pi + a * (Real.pi - x) = -(a * x) by ring, Real.sinh_neg]
    ring
  have hright : (∫ y in x..Real.pi, Real.cosh (a * (Real.pi - |x - y|))) =
      (Real.sinh (a * Real.pi) - Real.sinh (a * x)) / a := by
    rw [intervalIntegral.integral_congr (g := fun y : ℝ ↦ Real.cosh ((-a) * y + a * (Real.pi + x)))
        fun y hy ↦ by
          rw [uIcc_of_le hx.2] at hy; rw [abs_of_nonpos (sub_nonpos.mpr hy.1)]
          congr 1; ring,
      integral_cosh_affine (neg_ne_zero.mpr ha.ne'),
      show -a * Real.pi + a * (Real.pi + x) = a * x by ring,
      show -a * x + a * (Real.pi + x) = a * Real.pi by ring]
    ring
  have hsq : a * a = s := Real.mul_self_sqrt hs.le
  simp only [periodicHelmholtzKernel_def]
  change (∫ y in (-Real.pi)..Real.pi, Real.cosh (a * (Real.pi - |x - y|)) /
    (2 * a * Real.sinh (a * Real.pi))) = s⁻¹
  rw [intervalIntegral.integral_div, hsplit, hleft, hright,
    show (Real.sinh (a * Real.pi) + Real.sinh (a * x)) / a +
      (Real.sinh (a * Real.pi) - Real.sinh (a * x)) / a = 2 * Real.sinh (a * Real.pi) / a by ring]
  field_simp [ha.ne', hsinh.ne', hs.ne']; linarith

/-- Homogeneous Dirichlet 1D Helmholtz Green's kernel on `[0, 1]` for `(s - d²/dx²)⁻¹` (`s > 0`):
`sinh (√s * min x y) * sinh (√s * (1 - max x y)) / (√s * sinh (√s))`. -/
def dirichletHelmholtzKernel (s x y : ℝ) : ℝ :=
  Real.sinh (Real.sqrt s * min x y) * Real.sinh (Real.sqrt s * (1 - max x y)) /
    (Real.sqrt s * Real.sinh (Real.sqrt s))

theorem dirichletHelmholtzKernel_def (s x y : ℝ) :
    dirichletHelmholtzKernel s x y =
      Real.sinh (Real.sqrt s * min x y) * Real.sinh (Real.sqrt s * (1 - max x y)) /
        (Real.sqrt s * Real.sinh (Real.sqrt s)) := by rfl

/-- Symmetry of the Dirichlet 1D Helmholtz kernel. -/
theorem dirichletHelmholtzKernel_symm (s x y : ℝ) :
    dirichletHelmholtzKernel s x y = dirichletHelmholtzKernel s y x := by
  simp only [dirichletHelmholtzKernel_def, min_comm, max_comm]

@[simp]
theorem dirichletHelmholtzKernel_zero_left {y : ℝ} (hy : 0 ≤ y) (s : ℝ) :
    dirichletHelmholtzKernel s 0 y = 0 := by
  simp [dirichletHelmholtzKernel_def, min_eq_left hy]

@[simp]
theorem dirichletHelmholtzKernel_zero_right {x : ℝ} (hx : 0 ≤ x) (s : ℝ) :
    dirichletHelmholtzKernel s x 0 = 0 := by
  rw [dirichletHelmholtzKernel_symm, dirichletHelmholtzKernel_zero_left hx]

@[simp]
theorem dirichletHelmholtzKernel_one_left {y : ℝ} (hy : y ≤ 1) (s : ℝ) :
    dirichletHelmholtzKernel s 1 y = 0 := by
  simp [dirichletHelmholtzKernel_def, max_eq_left hy]

@[simp]
theorem dirichletHelmholtzKernel_one_right {x : ℝ} (hx : x ≤ 1) (s : ℝ) :
    dirichletHelmholtzKernel s x 1 = 0 := by
  rw [dirichletHelmholtzKernel_symm, dirichletHelmholtzKernel_one_left hx]

/-- Nonnegativity of the Dirichlet 1D Helmholtz kernel on `[0, 1] × [0, 1]`. -/
theorem dirichletHelmholtzKernel_nonneg (s : ℝ) {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) :
    0 ≤ dirichletHelmholtzKernel s x y := by
  rw [dirichletHelmholtzKernel_def]
  have h1 : 0 ≤ Real.sinh (Real.sqrt s * min x y) :=
    Real.sinh_nonneg_iff.mpr (mul_nonneg (Real.sqrt_nonneg s) (le_min hx.1 hy.1))
  have h2 : 0 ≤ Real.sinh (Real.sqrt s * (1 - max x y)) :=
    Real.sinh_nonneg_iff.mpr
      (mul_nonneg (Real.sqrt_nonneg s) (sub_nonneg.mpr (max_le hx.2 hy.2)))
  have h3 : 0 ≤ Real.sinh (Real.sqrt s) := Real.sinh_nonneg_iff.mpr (Real.sqrt_nonneg s)
  positivity

/-- Strict positivity of the Dirichlet 1D Helmholtz kernel in `(0, 1) × (0, 1)` for `s > 0`. -/
theorem dirichletHelmholtzKernel_pos {s x y : ℝ} (hs : 0 < s) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    0 < dirichletHelmholtzKernel s x y := by
  rw [dirichletHelmholtzKernel_def]
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have h1 : 0 < Real.sinh (Real.sqrt s * min x y) :=
    Real.sinh_pos_iff.mpr (mul_pos hsq (lt_min hx.1 hy.1))
  have h2 : 0 < Real.sinh (Real.sqrt s * (1 - max x y)) :=
    Real.sinh_pos_iff.mpr (mul_pos hsq (sub_pos.mpr (max_lt hx.2 hy.2)))
  have h3 : 0 < Real.sinh (Real.sqrt s) := Real.sinh_pos_iff.mpr hsq
  positivity

/-- Exact mass integral of the Dirichlet 1D Helmholtz kernel over `[0, 1]`: for `s > 0` and
`x ∈ [0, 1]`,
`∫ y in 0..1, dirichletHelmholtzKernel s x y =
  s⁻¹ * (1 - (sinh (√s * x) + sinh (√s * (1 - x))) / sinh (√s))`. -/
theorem integral_dirichletHelmholtzKernel {s x : ℝ} (hs : 0 < s) (hx : x ∈ Icc (0 : ℝ) 1) :
    ∫ y in (0 : ℝ)..1, dirichletHelmholtzKernel s x y =
      s⁻¹ * (1 - (Real.sinh (Real.sqrt s * x) + Real.sinh (Real.sqrt s * (1 - x))) /
        Real.sinh (Real.sqrt s)) := by
  set a : ℝ := Real.sqrt s
  have ha : 0 < a := Real.sqrt_pos.mpr hs
  have hsinh : 0 < Real.sinh a := Real.sinh_pos_iff.mpr ha
  have hcont : Continuous
      (fun y : ℝ ↦ Real.sinh (a * min x y) * Real.sinh (a * (1 - max x y))) := by fun_prop
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable 0 x) (hcont.intervalIntegrable x 1)).symm
  have hleft : (∫ y in (0 : ℝ)..x, Real.sinh (a * min x y) * Real.sinh (a * (1 - max x y))) =
      Real.sinh (a * (1 - x)) * (Real.cosh (a * x) - 1) / a := by
    rw [intervalIntegral.integral_congr (g := fun y : ℝ ↦ Real.sinh (a * y + 0) *
          Real.sinh (a * (1 - x))) fun y hy ↦ by
        rw [uIcc_of_le hx.1] at hy; dsimp only; rw [min_eq_right hy.2, max_eq_left hy.2, add_zero],
      intervalIntegral.integral_mul_const, integral_sinh_affine ha.ne',
      mul_zero, add_zero, add_zero, Real.cosh_zero]
    ring
  have hright : (∫ y in x..1, Real.sinh (a * min x y) * Real.sinh (a * (1 - max x y))) =
      Real.sinh (a * x) * (Real.cosh (a * (1 - x)) - 1) / a := by
    rw [intervalIntegral.integral_congr (g := fun y : ℝ ↦ Real.sinh (a * x) *
          Real.sinh ((-a) * y + a)) fun y hy ↦ by
        rw [uIcc_of_le hx.2] at hy; rw [min_eq_left hy.1, max_eq_right hy.1]
        congr 2; ring,
      intervalIntegral.integral_const_mul, integral_sinh_affine (neg_ne_zero.mpr ha.ne'),
      show -a * 1 + a = 0 by ring, show -a * x + a = a * (1 - x) by ring, Real.cosh_zero]
    ring
  have hadd :
      Real.sinh (a * (1 - x)) * Real.cosh (a * x) + Real.cosh (a * (1 - x)) * Real.sinh (a * x) =
        Real.sinh a := by rw [← Real.sinh_add]; congr 1; ring
  have hsum :
      Real.sinh (a * (1 - x)) * (Real.cosh (a * x) - 1) / a +
          Real.sinh (a * x) * (Real.cosh (a * (1 - x)) - 1) / a =
        (Real.sinh a - Real.sinh (a * x) - Real.sinh (a * (1 - x))) / a := by
    linear_combination hadd / a
  have hsq : a * a = s := Real.mul_self_sqrt hs.le
  simp only [dirichletHelmholtzKernel_def]
  change (∫ y in (0 : ℝ)..1, Real.sinh (a * min x y) * Real.sinh (a * (1 - max x y)) /
    (a * Real.sinh a)) = s⁻¹ * (1 - (Real.sinh (a * x) + Real.sinh (a * (1 - x))) / Real.sinh a)
  rw [intervalIntegral.integral_div, hsplit, hleft, hright, hsum]
  field_simp [ha.ne', hsinh.ne', hs.ne']
  linear_combination -(Real.sinh a - Real.sinh (a * x) - Real.sinh (a * (1 - x))) * hsq

/-- Sub-Markovian upper bound on the Dirichlet 1D Helmholtz kernel mass: for `s > 0` and
`x ∈ [0, 1]`, `∫ y in 0..1, dirichletHelmholtzKernel s x y ≤ s⁻¹`. -/
theorem integral_dirichletHelmholtzKernel_le {s x : ℝ} (hs : 0 < s) (hx : x ∈ Icc (0 : ℝ) 1) :
    ∫ y in (0 : ℝ)..1, dirichletHelmholtzKernel s x y ≤ s⁻¹ := by
  rw [integral_dirichletHelmholtzKernel hs hx]
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have h1 : 0 ≤ Real.sinh (Real.sqrt s * x) :=
    Real.sinh_nonneg_iff.mpr (mul_nonneg hsq.le hx.1)
  have h2 : 0 ≤ Real.sinh (Real.sqrt s * (1 - x)) :=
    Real.sinh_nonneg_iff.mpr (mul_nonneg hsq.le (sub_nonneg.mpr hx.2))
  have h3 : 0 < Real.sinh (Real.sqrt s) := Real.sinh_pos_iff.mpr hsq
  have hfrac : 0 ≤ (Real.sinh (Real.sqrt s * x) + Real.sinh (Real.sqrt s * (1 - x))) /
      Real.sinh (Real.sqrt s) := by positivity
  nlinarith [inv_pos.mpr hs]

/-- Homogeneous Neumann 1D Helmholtz Green's kernel on `[0, 1]` for `(s - d²/dx²)⁻¹` (`s > 0`):
`cosh (√s * min x y) * cosh (√s * (1 - max x y)) / (√s * sinh (√s))`. -/
def neumannHelmholtzKernel (s x y : ℝ) : ℝ :=
  Real.cosh (Real.sqrt s * min x y) * Real.cosh (Real.sqrt s * (1 - max x y)) /
    (Real.sqrt s * Real.sinh (Real.sqrt s))

theorem neumannHelmholtzKernel_def (s x y : ℝ) :
    neumannHelmholtzKernel s x y =
      Real.cosh (Real.sqrt s * min x y) * Real.cosh (Real.sqrt s * (1 - max x y)) /
        (Real.sqrt s * Real.sinh (Real.sqrt s)) := by rfl

/-- Symmetry of the Neumann 1D Helmholtz kernel. -/
theorem neumannHelmholtzKernel_symm (s x y : ℝ) :
    neumannHelmholtzKernel s x y = neumannHelmholtzKernel s y x := by
  simp only [neumannHelmholtzKernel_def, min_comm, max_comm]

@[simp]
theorem neumannHelmholtzKernel_self (s x : ℝ) :
    neumannHelmholtzKernel s x x =
      Real.cosh (Real.sqrt s * x) * Real.cosh (Real.sqrt s * (1 - x)) /
        (Real.sqrt s * Real.sinh (Real.sqrt s)) := by
  simp only [neumannHelmholtzKernel_def, min_self, max_self]

/-- Strict positivity of the Neumann 1D Helmholtz kernel for `s > 0`. -/
theorem neumannHelmholtzKernel_pos {s : ℝ} (hs : 0 < s) (x y : ℝ) :
    0 < neumannHelmholtzKernel s x y :=
  div_pos (mul_pos (Real.cosh_pos _) (Real.cosh_pos _))
    (mul_pos (Real.sqrt_pos.mpr hs) (Real.sinh_pos_iff.mpr (Real.sqrt_pos.mpr hs)))

/-- Nonnegativity of the Neumann 1D Helmholtz kernel. -/
theorem neumannHelmholtzKernel_nonneg (s x y : ℝ) :
    0 ≤ neumannHelmholtzKernel s x y :=
  div_nonneg (mul_nonneg (Real.cosh_pos _).le (Real.cosh_pos _).le)
    (mul_nonneg (Real.sqrt_nonneg s) (Real.sinh_nonneg_iff.mpr (Real.sqrt_nonneg s)))

/-- Exact total mass of the Neumann 1D Helmholtz kernel over `[0, 1]`: for `s > 0` and
`x ∈ [0, 1]`, `∫ y in 0..1, neumannHelmholtzKernel s x y = s⁻¹`. -/
theorem integral_neumannHelmholtzKernel {s x : ℝ} (hs : 0 < s) (hx : x ∈ Icc (0 : ℝ) 1) :
    ∫ y in (0 : ℝ)..1, neumannHelmholtzKernel s x y = s⁻¹ := by
  set a : ℝ := Real.sqrt s
  have ha : 0 < a := Real.sqrt_pos.mpr hs
  have hsinh : 0 < Real.sinh a := Real.sinh_pos_iff.mpr ha
  have hcont : Continuous
      (fun y : ℝ ↦ Real.cosh (a * min x y) * Real.cosh (a * (1 - max x y))) := by fun_prop
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable 0 x) (hcont.intervalIntegrable x 1)).symm
  have hleft : (∫ y in (0 : ℝ)..x, Real.cosh (a * min x y) * Real.cosh (a * (1 - max x y))) =
      Real.sinh (a * x) * Real.cosh (a * (1 - x)) / a := by
    rw [intervalIntegral.integral_congr (g := fun y : ℝ ↦ Real.cosh (a * y + 0) *
          Real.cosh (a * (1 - x))) fun y hy ↦ by
        rw [uIcc_of_le hx.1] at hy; dsimp only; rw [min_eq_right hy.2, max_eq_left hy.2, add_zero],
      intervalIntegral.integral_mul_const, integral_cosh_affine ha.ne',
      mul_zero, add_zero, add_zero, Real.sinh_zero]
    ring
  have hright : (∫ y in x..1, Real.cosh (a * min x y) * Real.cosh (a * (1 - max x y))) =
      Real.cosh (a * x) * Real.sinh (a * (1 - x)) / a := by
    rw [intervalIntegral.integral_congr (g := fun y : ℝ ↦ Real.cosh (a * x) *
          Real.cosh ((-a) * y + a)) fun y hy ↦ by
        rw [uIcc_of_le hx.2] at hy; rw [min_eq_left hy.1, max_eq_right hy.1]
        congr 2; ring,
      intervalIntegral.integral_const_mul, integral_cosh_affine (neg_ne_zero.mpr ha.ne'),
      show -a * 1 + a = 0 by ring, show -a * x + a = a * (1 - x) by ring, Real.sinh_zero]
    ring
  have hadd :
      Real.sinh (a * x) * Real.cosh (a * (1 - x)) + Real.cosh (a * x) * Real.sinh (a * (1 - x)) =
        Real.sinh a := by rw [← Real.sinh_add]; congr 1; ring
  have hsum :
      Real.sinh (a * x) * Real.cosh (a * (1 - x)) / a +
          Real.cosh (a * x) * Real.sinh (a * (1 - x)) / a =
        Real.sinh a / a := by linear_combination hadd / a
  have hsq : a * a = s := Real.mul_self_sqrt hs.le
  simp only [neumannHelmholtzKernel_def]
  change (∫ y in (0 : ℝ)..1, Real.cosh (a * min x y) * Real.cosh (a * (1 - max x y)) /
    (a * Real.sinh a)) = s⁻¹
  rw [intervalIntegral.integral_div, hsplit, hleft, hright, hsum]
  field_simp [ha.ne', hsinh.ne', hs.ne']; linarith

/-! ### Kernel positivity transfer and non-vacuity witnesses -/

/-- Positivity transfer for an integral operator with a nonnegative kernel on a measure space:
if `K x y ≥ 0` and `u y ≥ 0` everywhere, then `∫ y, K x y * u y ∂μ ≥ 0`. -/
theorem integral_mul_nonneg_of_kernel_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {K : α → α → ℝ} {u : α → ℝ} (hK : ∀ x y, 0 ≤ K x y) (hu : ∀ y, 0 ≤ u y) (x : α) :
    0 ≤ ∫ y, K x y * u y ∂μ :=
  integral_nonneg fun y ↦ mul_nonneg (hK x y) (hu y)

/-- Positivity transfer for an interval integral operator on `[a, b]` (`a ≤ b`) with a kernel
nonnegative on `[a, b] × [a, b]`. -/
theorem intervalIntegral_mul_nonneg_of_kernel_nonneg {a b : ℝ} (hab : a ≤ b)
    {K : ℝ → ℝ → ℝ} {u : ℝ → ℝ}
    (hK : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, 0 ≤ K x y)
    (hu : ∀ y ∈ Icc a b, 0 ≤ u y) {x : ℝ} (hx : x ∈ Icc a b) :
    0 ≤ ∫ y in a..b, K x y * u y :=
  intervalIntegral.integral_nonneg hab fun y hy ↦ mul_nonneg (hK x hx y hy) (hu y hy)

/-- Concrete non-vacuity evaluation of `fracLaplacianConst1D` at `α = 1 / 2`:
`c_{1, 1/2} = π⁻¹`. -/
theorem fracLaplacianConst1D_one_half :
    fracLaplacianConst1D (1 / 2) = Real.pi⁻¹ := by
  rw [fracLaplacianConst1D_def, show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring,
    show (2 : ℝ) * (1 / 2) + 1 = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.sin_pi_div_two,
    Real.Gamma_nat_eq_factorial]
  norm_num

/-- Concrete non-vacuity witness showing that the non-constant bounded smooth function `Real.cos`
satisfies all hypotheses of `kato_eq_fracLaplacian1D` at `x = 0` for `α = 1 / 2`. -/
theorem kato_eq_fracLaplacian1D_cos_zero :
    (Real.sin (Real.pi * (1 / 2)) / Real.pi) *
        ∫ s in Ioi (0 : ℝ),
          s ^ ((1 / 2 : ℝ) - 1) * (Real.cos 0 - s * lineHelmholtzResolvent s Real.cos 0) =
      fracLaplacian1D (1 / 2) Real.cos 0 := by
  refine kato_eq_fracLaplacian1D (M := 1) (by norm_num) (by norm_num)
    Real.continuous_cos.aestronglyMeasurable Real.abs_cos_le_one ⟨1, 1, zero_lt_one, fun h _ ↦ ?_⟩
  have hcos : 2 * Real.cos 0 - Real.cos (0 + h) - Real.cos (0 - h) = 4 * Real.sin (h / 2) ^ 2 := by
    rw [Real.cos_zero, zero_add, zero_sub, Real.cos_neg]
    have hdup := Real.cos_two_mul' (h / 2)
    rw [show 2 * (h / 2) = h by ring] at hdup
    linarith [Real.sin_sq_add_cos_sq (h / 2)]
  rw [hcos, abs_of_nonneg (by positivity), one_mul]
  have hsin_le := Real.abs_sin_le_abs (x := h / 2)
  nlinarith [sq_abs (Real.sin (h / 2)), sq_abs (h / 2), abs_nonneg (Real.sin (h / 2)),
    abs_nonneg (h / 2)]

/-- Concrete non-vacuity witness for positivity of all four Helmholtz kernels at `s = 1` and
`x = y = 1 / 2`. -/
theorem helmholtzKernels_pos_witness :
    0 < lineHelmholtzKernel 1 (1 / 2) (1 / 2) ∧
      0 < periodicHelmholtzKernel 1 (1 / 2) (1 / 2) ∧
      0 < dirichletHelmholtzKernel 1 (1 / 2) (1 / 2) ∧
      0 < neumannHelmholtzKernel 1 (1 / 2) (1 / 2) :=
  ⟨lineHelmholtzKernel_pos zero_lt_one _ _,
   periodicHelmholtzKernel_pos zero_lt_one _ _,
   dirichletHelmholtzKernel_pos zero_lt_one (by constructor <;> norm_num)
     (by constructor <;> norm_num),
   neumannHelmholtzKernel_pos zero_lt_one _ _⟩

end FractionalEvolution
