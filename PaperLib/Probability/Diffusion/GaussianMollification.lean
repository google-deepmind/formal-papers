module

public import PaperLib.Probability.Diffusion.EulerMaruyamaLangevin

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Gaussian Mollification of Smooth Strongly Convex Potentials

This module develops Gaussian convolution smoothing for differentiable potentials
$U : \mathbb{R}^d \to \mathbb{R}$ with globally $K$-Lipschitz gradients $\nabla U$ under standard
Lean axioms:

1. **Mollifier and smoothed potential/gradient** (`ProbabilityTheory.mollifierMeasure`,
   `ProbabilityTheory.gaussianMollifyPotential`, `ProbabilityTheory.gaussianMollifyGrad`):
   isotropic normal convolution against $\mathcal{N}(0, \varepsilon^2 I_d)$.
2. **Smoothness, strong convexity, and approximation bounds**
   (`ProbabilityTheory.hasGradientAt_gaussianMollifyPotential`,
   `ProbabilityTheory.lipschitzWith_gaussianMollifyGrad`,
   `ProbabilityTheory.strongConvex_gaussianMollifyPotential`,
   `ProbabilityTheory.norm_gaussianMollifyGrad_sub_le`,
   `ProbabilityTheory.abs_gaussianMollifyPotential_sub_le`): preservation of global gradient
   Lipschitzness and $\alpha$-strong convexity together with uniform $O(\varepsilon)$ gradient and
   potential approximation estimates.
3. **Uniform $C^2$ directional-derivative third-order bound**
   (`ProbabilityTheory.gaussianMollifyGrad_second_directional_deriv_bound`): for $\varepsilon > 0$,
   $t \mapsto \langle (\nabla U)_\varepsilon(x + t\Delta), \Delta \rangle$ admits continuous second
   derivatives bounded uniformly by $M_3 \|\Delta\|^3$ on $[0, 1]$.

## References

* Austin Brown, Jeffrey S. Rosenthal, *Weak convergence of adaptive Markov chain Monte Carlo*,
  arXiv:2406.00820 (2024) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Filter Set Real
open scoped NNReal ENNReal Topology InnerProductSpace RealInnerProductSpace ProbabilityTheory

namespace ProbabilityTheory

private abbrev ESp (d : ℕ) := EuclideanSpace ℝ (Fin d)

private lemma continuous_of_hasGradientAt {d : ℕ} {U : ESp d → ℝ} {gradU : ESp d → ESp d}
    (hgrad : ∀ x, HasGradientAt U (gradU x) x) : Continuous U :=
  continuous_iff_continuousAt.mpr fun x ↦ (hgrad x).continuousAt

private lemma norm_lipschitz_le {d : ℕ} {g : ESp d → ESp d} {K : ℝ≥0} (hg : LipschitzWith K g)
    (x : ESp d) : ‖g x‖ ≤ ‖g 0‖ + (K : ℝ) * ‖x‖ := by
  have := norm_add_le (g 0) (g x - g 0); rw [add_sub_cancel] at this
  linarith [show ‖g x - g 0‖ ≤ (K : ℝ) * ‖x‖ by simpa [dist_eq_norm] using hg.dist_le_mul x 0]

private lemma norm_add_sq_le_gm {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2; nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

private lemma integrable_of_abs_le {E : Type*} [MeasurableSpace E] {μ : Measure E} {f g : E → ℝ}
    (hg : Integrable g μ) (hf : AEStronglyMeasurable f μ) (hb : ∀ x, |f x| ≤ g x) : Integrable f μ
    := hg.mono' hf (Eventually.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (hb x))

private lemma integrable_of_nonneg_lintegral {E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [BorelSpace E] {μ : Measure E} {f : E → ℝ} (hc : Continuous f) (hnn : ∀ x, 0 ≤ f x) (hlt : (∫⁻
    x, ENNReal.ofReal (f x) ∂μ) < ⊤) : Integrable f μ := ⟨hc.aestronglyMeasurable,
    hasFiniteIntegral_iff_eNorm.mpr (by simpa [Real.eNorm_eq_ofReal (hnn _)] using hlt)⟩

private lemma lip_sub_le {d : ℕ} {g : ESp d → ESp d} {K : ℝ≥0} (hg : LipschitzWith K g)
    (x z : ESp d) : ‖g (x - z) - g x‖ ≤ (K : ℝ) * ‖z‖ := by
  simpa [dist_eq_norm, sub_sub_cancel_left, norm_neg] using hg.dist_le_mul (x - z) x

private lemma lintegral_exp_neg_mul_norm_sq_lt_top (d : ℕ) {a : ℝ} (ha : 0 < a) :
    (∫⁻ y : ESp d, ENNReal.ofReal (Real.exp (-a * ‖y‖ ^ 2)) ∂volume) < ⊤ := by
  let h := 1 / (4 * a); let C := (4 * Real.pi * h) ^ ((d : ℝ) / 2)
  have h1 : (∫⁻ y, ENNReal.ofReal (ulaDensity d 0 h 0 y) ∂volume) = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ .univ,
      ← eulerMaruyamaUlaKernel_eq_withDensity (gradU :=
        0) measurable_const (by positivity) 0, measure_univ]
  have hC (y : ESp d) : Real.exp (-a * ‖y‖ ^ 2) = C * ulaDensity d 0 h 0 y := by
    rw [ulaDensity_def]; dsimp [C]; rw [smul_zero, sub_zero, add_zero, show -‖y‖ ^ 2 / (4 * h) =
      -a * ‖y‖ ^ 2 by dsimp [h]; field_simp, ← mul_assoc, ← Real.rpow_add (by positivity),
      show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]
  simp_rw [hC, ENNReal.ofReal_mul (by dsimp [C]; positivity : 0 ≤ C),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h1, mul_one, ENNReal.ofReal_lt_top]

private lemma integrable_exp_neg_mul_norm_sq (d : ℕ) {a : ℝ} (ha : 0 < a) : Integrable (fun y :
    ESp d ↦ Real.exp (-a * ‖y‖ ^ 2)) volume := integrable_of_nonneg_lintegral (by fun_prop) (fun _
    ↦ Real.exp_nonneg _) (lintegral_exp_neg_mul_norm_sq_lt_top d ha)

private lemma norm_pow_mul_exp_neg_le {r a : ℝ} (hr : 0 ≤ r) (ha : 0 < a) (p : ℕ) :
    r ^ p * Real.exp (-(2 * a) * r ^ 2) ≤
      (1 + ((p + 1 : ℕ) / a) ^ (p + 1)) * Real.exp (-a * r ^ 2) := by
  let u := (a / ((p + 1 : ℕ) : ℝ)) * r ^ 2
  have hu : u ^ (p + 1) ≤ Real.exp (a * r ^ 2) :=
    ((pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp u]) _).trans_eq
      (exp_natCast_mul _ u).symm).trans_eq
      (by congr 1; dsimp [u]; field_simp [Nat.cast_add_one_ne_zero p])
  have hrp : r ^ p ≤ 1 + (r ^ 2) ^ (p + 1) := by
    rcases le_total r 1 with h1 | h1
    · linarith [pow_le_one₀ hr h1 (n := p), pow_nonneg (sq_nonneg r) (p + 1)]
    · rw [← pow_mul]; exact le_add_of_nonneg_of_le zero_le_one (pow_le_pow_right₀ h1 (by omega))
  have hr2 : (r ^ 2) ^ (p + 1) ≤ (((p + 1 : ℕ) : ℝ) / a) ^ (p + 1) * Real.exp (a * r ^ 2) :=
    (mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq'
      (by rw [← mul_pow]; congr 1; dsimp [u]; field_simp [ha.ne', Nat.cast_add_one_ne_zero p])
  have h1e := Real.one_le_exp (by positivity : 0 ≤ a * r ^ 2)
  exact (mul_le_mul_of_nonneg_right (by nlinarith : r ^ p ≤ (1 + ((p + 1 : ℕ) / a) ^ (p + 1)) *
    Real.exp (a * r ^ 2)) (Real.exp_nonneg _)).trans_eq
    (by rw [mul_assoc, ← Real.exp_add, show a * r ^ 2 + -(2 * a) * r ^ 2 = -a * r ^ 2 by ring])

/-! ### 1. Gaussian mollifier measure, potential, and gradient -/

section GaussianMollification

/-- Isotropic $d$-dimensional Gaussian mollifier measure $\mathcal{N}(0, \varepsilon^2 I_d)$. -/
@[expose] noncomputable def mollifierMeasure (d : ℕ) (ε : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) := ulaGaussianNoise d (ε ^ 2 / 2)

/-- Definitional expansion of `ProbabilityTheory.mollifierMeasure`. -/
lemma mollifierMeasure_def (d : ℕ) (ε : ℝ) :
    mollifierMeasure d ε = ulaGaussianNoise d (ε ^ 2 / 2) := rfl

/-- `ProbabilityTheory.mollifierMeasure d ε` is a probability measure. -/
instance instIsProbabilityMeasureMollifierMeasure (d : ℕ) (ε : ℝ) :
    IsProbabilityMeasure (mollifierMeasure d ε) := by rw [mollifierMeasure_def]; infer_instance

/-- Gaussian-mollified potential
$U_\varepsilon(x) = \int U(x - z)\,\mathrm{d}\gamma_\varepsilon(z)$. -/
@[expose] noncomputable def gaussianMollifyPotential {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ) (ε
    : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ := ∫ z, U (x - z) ∂mollifierMeasure d ε

/-- Definitional expansion of `ProbabilityTheory.gaussianMollifyPotential`. -/
lemma gaussianMollifyPotential_def {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ) :
    gaussianMollifyPotential U ε = fun x ↦ ∫ z, U (x - z) ∂mollifierMeasure d ε := rfl

/-- Pointwise evaluation of `ProbabilityTheory.gaussianMollifyPotential`. -/
@[simp, grind =] lemma gaussianMollifyPotential_apply {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianMollifyPotential U ε x = ∫ z, U (x - z) ∂mollifierMeasure d ε := rfl

/-- Gaussian-mollified gradient
$(\nabla U)_\varepsilon(x) = \int \nabla U(x - z)\,\mathrm{d}\gamma_\varepsilon(z)$. -/
@[expose] noncomputable def gaussianMollifyGrad {d : ℕ} (gradU : EuclideanSpace ℝ (Fin d) →
    EuclideanSpace ℝ (Fin d)) (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
    ∫ z, gradU (x - z) ∂mollifierMeasure d ε

/-- Definitional expansion of `ProbabilityTheory.gaussianMollifyGrad`. -/
lemma gaussianMollifyGrad_def {d : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    gaussianMollifyGrad gradU ε = fun x ↦ ∫ z, gradU (x - z) ∂mollifierMeasure d ε := rfl

/-- Pointwise evaluation of `ProbabilityTheory.gaussianMollifyGrad`. -/
@[simp, grind =] lemma gaussianMollifyGrad_apply {d : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gaussianMollifyGrad gradU ε x = ∫ z, gradU (x - z) ∂mollifierMeasure d ε := rfl

private lemma inner_integral_left {d : ℕ} {μ : Measure (ESp d)} {f : ESp d → ESp d}
    (hf : Integrable f μ) (v : ESp d) : ⟪∫ z, f z ∂μ, v⟫_ℝ = ∫ z, ⟪f z, v⟫_ℝ ∂μ := by
  simpa only [InnerProductSpace.toDual_apply_apply, real_inner_comm v] using
    (((InnerProductSpace.toDual ℝ (ESp d)) v).integral_comp_comm hf).symm

private lemma integrable_inner_left {d : ℕ} {μ : Measure (ESp d)} {f : ESp d → ESp d}
    (hf : Integrable f μ) (v : ESp d) : Integrable (fun z ↦ ⟪f z, v⟫_ℝ) μ := by
  simpa only [InnerProductSpace.toDual_apply_apply, real_inner_comm v] using
    ((InnerProductSpace.toDual ℝ (ESp d)) v).integrable_comp hf

private lemma integrable_ulaNoise_poly3 {d : ℕ} {h : ℝ} (hh : 0 ≤ h) {f : ESp d → ℝ} (hf :
    Continuous f) (C : ℝ) (hbd : ∀ z, |f z| ≤ C * (1 + ‖z‖ ^ 3)) : Integrable f (ulaGaussianNoise
    d h) := integrable_of_abs_le (((integrable_const (2 : ℝ)).add
    (ulaGaussianNoise_moments (d := d) hh).2.2.1).const_mul C) hf.aestronglyMeasurable fun z ↦ by
    have hC : 0 ≤ C := by simpa using (abs_nonneg (f 0)).trans (hbd 0)
    have h3 : 1 + ‖z‖ ^ 3 ≤ 2 + ‖z‖ ^ 4 := by
      rcases le_total ‖z‖ 1 with h1 | h1
      · linarith [pow_le_one₀ (norm_nonneg z) h1 (n := 3), pow_nonneg (norm_nonneg z) 4]
      · nlinarith [mul_nonneg (pow_nonneg (norm_nonneg z) 3) (sub_nonneg.mpr h1)]
    exact (hbd z).trans (mul_le_mul_of_nonneg_left h3 hC)

private lemma poly_cube_dom {r : ℝ} (hr : 0 ≤ r) :
    r ≤ 1 + r ^ 3 ∧ r ^ 2 ≤ 1 + r ^ 3 ∧ (1 + r) ^ 3 ≤ 4 * (1 + r ^ 3) := by
  have := mul_nonneg (sq_nonneg (r - 1)) (by linarith : 0 ≤ r + 1)
  exact ⟨by nlinarith [sq_nonneg r], by nlinarith, by nlinarith [sq_nonneg r]⟩

private lemma potential_taylor_sub_le {d : ℕ} {U : ESp d → ℝ} {gradU : ESp d → ESp d} {K : ℝ≥0}
    (hgrad : ∀ x, HasGradientAt U (gradU x) x) (hlip : LipschitzWith K gradU) (x v : ESp d) :
    |U (x + v) - U x - ⟪gradU x, v⟫_ℝ| ≤ ((K : ℝ) / 2) * ‖v‖ ^ 2 := by
  let g (t : ℝ) : ℝ := ⟪gradU (x + t • v), v⟫_ℝ
  have hgc : Continuous g := (hlip.continuous.comp
    (continuous_const.add (continuous_id.smul continuous_const))).inner continuous_const
  have hd t : HasDerivAt (fun s ↦ U (x + s • v)) (g t) t := ((hgrad (x + t • v)).hasFDerivAt
    |>.comp_hasDerivAt t (((hasDerivAt_id t).smul_const v).const_add x)).congr_deriv (by simp [g])
  rw [show U (x + v) - U x - ⟪gradU x, v⟫_ℝ = ∫ s in (0 : ℝ)..1, (g s - ⟪gradU x, v⟫_ℝ) by
    rw [intervalIntegral.integral_sub (hgc.intervalIntegrable 0 1) intervalIntegrable_const,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
        (hgc.intervalIntegrable 0 1)]; simp]
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
    ((intervalIntegral.integral_mono_on zero_le_one ((hgc.sub continuous_const).abs
      |>.intervalIntegrable 0 1) ((by fun_prop : Continuous fun s : ℝ ↦ s * ((K : ℝ) *
        ‖v‖ ^ 2)).intervalIntegrable 0 1) fun s hs ↦ ?_).trans_eq
      (by rw [intervalIntegral.integral_mul_const, integral_id]; norm_num; ring))
  have hdl : ‖gradU (x + s • v) - gradU x‖ ≤ (K : ℝ) * (s * ‖v‖) := by
    simpa [dist_eq_norm, norm_smul, Real.norm_of_nonneg hs.1] using hlip.dist_le_mul (x + s • v) x
  dsimp [g]; rw [← inner_sub_left]; exact ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right hdl (norm_nonneg v))).trans_eq (by ring)

private lemma abs_potential_sub_le {d : ℕ} {U : ESp d → ℝ} {gradU : ESp d → ESp d} {K : ℝ≥0}
    (hgrad : ∀ x, HasGradientAt U (gradU x) x) (hlip : LipschitzWith K gradU) (x z : ESp d) :
    |U (x - z) - U x| ≤ ‖gradU x‖ * ‖z‖ + ((K : ℝ) / 2) * ‖z‖ ^ 2 := by
  have ht := potential_taylor_sub_le hgrad hlip x (-z)
  rw [← sub_eq_add_neg, inner_neg_right, sub_neg_eq_add, norm_neg] at ht
  have h2 := abs_add_le (U (x - z) - U x + ⟪gradU x, z⟫_ℝ) (-⟪gradU x, z⟫_ℝ)
  rw [add_neg_cancel_right, abs_neg] at h2
  linarith [abs_real_inner_le_norm (gradU x) z, abs_le.mp ht]

private lemma integrable_comp_sub_potential {d : ℕ} {U : ESp d → ℝ} {gradU : ESp d → ESp d}
    {K : ℝ≥0} (hgrad : ∀ x, HasGradientAt U (gradU x) x) (hlip : LipschitzWith K gradU)
    (ε : ℝ) (x : ESp d) : Integrable (fun z ↦ U (x - z)) (mollifierMeasure d ε) := by
  rw [mollifierMeasure_def]; refine integrable_ulaNoise_poly3 (by positivity)
    ((continuous_of_hasGradientAt hgrad).comp (continuous_const.sub continuous_id))
    (|U x| + ‖gradU x‖ + (K : ℝ) / 2) fun z ↦ ?_
  have h1 := abs_add_le (U x) (U (x - z) - U x); rw [add_sub_cancel] at h1
  rcases poly_cube_dom (norm_nonneg z) with ⟨hle1, hle2, -⟩
  nlinarith [abs_potential_sub_le hgrad hlip x z, abs_nonneg (U x), norm_nonneg (gradU x),
    K.coe_nonneg, pow_nonneg (norm_nonneg z) 3]

private lemma integrable_comp_sub_grad {d : ℕ} {gradU : ESp d → ESp d} {K : ℝ≥0} (hlip :
    LipschitzWith K gradU) (ε : ℝ) (x : ESp d) : Integrable (fun z ↦ gradU (x - z))
    (mollifierMeasure d ε) := ((integrable_const ‖gradU x‖).add ((ulaGaussianNoise_moments (d :=
    d) (by positivity : 0 ≤ ε ^ 2 / 2)).1.const_mul (K : ℝ))).mono' (hlip.continuous.comp
    (continuous_const.sub continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun z ↦ by
      have ha := norm_add_le (gradU x) (gradU (x - z) - gradU x); rw [add_sub_cancel] at ha
      change ‖gradU (x - z)‖ ≤ ‖gradU x‖ + (K : ℝ) * ‖z‖; linarith [lip_sub_le hlip x z])

private lemma sqrt_two_mul_half_sq {d : ℕ} {ε : ℝ} (hε : 0 ≤ ε) :
    Real.sqrt (2 * (d : ℝ) * (ε ^ 2 / 2)) = Real.sqrt d * ε := by
  rw [show 2 * (d : ℝ) * (ε ^ 2 / 2) = (d : ℝ) * ε ^ 2 by ring,
    Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hε]

private lemma integral_sub_const_mollify {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {ε : ℝ} {f : ESp d → F}
    (hf : Integrable f (mollifierMeasure d ε)) (c : F) :
    (∫ z, f z ∂mollifierMeasure d ε) - c = ∫ z, (f z - c) ∂mollifierMeasure d ε := by
  rw [integral_sub hf (integrable_const _), integral_const, probReal_univ, one_smul]

private lemma norm_integral_le_const_mollify {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {ε : ℝ} {f : ESp d → F} (hf : Integrable f (mollifierMeasure d ε))
    {C : ℝ} (hbd : ∀ z, ‖f z‖ ≤ C) : ‖∫ z, f z ∂mollifierMeasure d ε‖ ≤ C :=
  (norm_integral_le_integral_norm _).trans ((integral_mono hf.norm (integrable_const C)
    hbd).trans_eq (by simp))

/-- Differentiability and gradient formula $\nabla U_\varepsilon = (\nabla U)_\varepsilon$. -/
theorem hasGradientAt_gaussianMollifyPotential {d : ℕ} {U : EuclideanSpace ℝ (Fin d) → ℝ} {gradU :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0} (hgrad : ∀ x, HasGradientAt U
    (gradU x) x) (hlip : LipschitzWith K gradU) (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (gaussianMollifyPotential U ε) (gaussianMollifyGrad gradU ε x) x := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero,
    Asymptotics.isLittleO_iff]
  intro c hc; refine Metric.eventually_nhds_iff.mpr ⟨c / ((K : ℝ) / 2 + 1), by positivity,
    fun {v} hv ↦ ?_⟩
  have hi1 := integrable_comp_sub_potential hgrad hlip ε (x + v)
  have hi2 := integrable_comp_sub_potential hgrad hlip ε x
  have hi12 : Integrable (fun z ↦ U (x + v - z) - U (x - z)) (mollifierMeasure d ε) := hi1.sub hi2
  have hi3 := integrable_inner_left (integrable_comp_sub_grad hlip ε x) v
  rw [InnerProductSpace.toDual_apply_apply, gaussianMollifyGrad_def, gaussianMollifyPotential_def]
  dsimp only; rw [inner_integral_left (integrable_comp_sub_grad hlip ε x) v,
    ← integral_sub hi1 hi2, ← integral_sub hi12 hi3]
  have hbd := norm_integral_le_const_mollify (hi12.sub hi3) fun z ↦ by
    simpa [add_sub_right_comm] using potential_taylor_sub_le hgrad hlip (x - z) v
  rw [dist_zero_right] at hv
  have hk : ((K : ℝ) / 2) * ‖v‖ ≤ c := by
    have := mul_le_mul_of_nonneg_left hv.le (by positivity : 0 ≤ (K : ℝ) / 2 + 1)
    rw [mul_div_cancel₀ c (by positivity)] at this; nlinarith [norm_nonneg v]
  rw [sq, ← mul_assoc] at hbd; exact hbd.trans (mul_le_mul_of_nonneg_right hk (norm_nonneg v))

/-- Global $K$-Lipschitz continuity of $(\nabla U)_\varepsilon$. -/
theorem lipschitzWith_gaussianMollifyGrad {d : ℕ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0}
    (hlip : LipschitzWith K gradU) (ε : ℝ) : LipschitzWith K (gaussianMollifyGrad gradU ε) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, gaussianMollifyGrad_def]; dsimp only
  rw [← integral_sub (integrable_comp_sub_grad hlip ε x) (integrable_comp_sub_grad hlip ε y)]
  exact norm_integral_le_const_mollify ((integrable_comp_sub_grad hlip ε x).sub
    (integrable_comp_sub_grad hlip ε y)) fun z ↦ by
      simpa [dist_eq_norm, sub_sub_sub_cancel_right] using hlip.dist_le_mul (x - z) (y - z)

/-- Preservation of $\alpha$-strong convexity under Gaussian mollification. -/
theorem strongConvex_gaussianMollifyPotential {d : ℕ} {U : EuclideanSpace ℝ (Fin d) → ℝ} {gradU :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0} {α : ℝ} (hgrad : ∀ x,
    HasGradientAt U (gradU x) x) (hlip : LipschitzWith K gradU) (hconv : ∀ x y, U x + ⟪gradU x, y
    - x⟫ + (α / 2) * ‖y - x‖ ^ 2 ≤ U y) (ε : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    gaussianMollifyPotential U ε x + ⟪gaussianMollifyGrad gradU ε x, y - x⟫ +
      (α / 2) * ‖y - x‖ ^ 2 ≤ gaussianMollifyPotential U ε y := by
  have hi1 := integrable_comp_sub_potential hgrad hlip ε x
  have hi_inn := integrable_inner_left (integrable_comp_sub_grad hlip ε x) (y - x)
  have hi1_inn : Integrable (fun z ↦ U (x - z) + ⟪gradU (x - z), y - x⟫_ℝ)
      (mollifierMeasure d ε) := hi1.add hi_inn
  have hsum : (∫ z, (U (x - z) + ⟪gradU (x - z), y - x⟫_ℝ + (α / 2) * ‖y - x‖ ^ 2)
        ∂mollifierMeasure d ε) = gaussianMollifyPotential U ε x +
      ⟪gaussianMollifyGrad gradU ε x, y - x⟫_ℝ + (α / 2) * ‖y - x‖ ^ 2 := by
    rw [integral_add hi1_inn (integrable_const _), integral_add hi1 hi_inn,
      gaussianMollifyPotential_def, gaussianMollifyGrad_def,
      inner_integral_left (integrable_comp_sub_grad hlip ε x) (y - x)]; simp
  rw [← hsum, gaussianMollifyPotential_def]
  exact integral_mono (hi1_inn.add (integrable_const _))
    (integrable_comp_sub_potential hgrad hlip ε y) fun z ↦ by
      simpa [sub_sub_sub_cancel_right] using hconv (x - z) (y - z)

/-- Uniform $O(\varepsilon)$ gradient error for Gaussian mollification ($0 \le \varepsilon$). -/
theorem norm_gaussianMollifyGrad_sub_le {d : ℕ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0}
    (hlip : LipschitzWith K gradU) {ε : ℝ} (hε : 0 ≤ ε) (x : EuclideanSpace ℝ (Fin d)) :
    ‖gaussianMollifyGrad gradU ε x - gradU x‖ ≤ (K : ℝ) * Real.sqrt d * ε := by
  rcases ulaGaussianNoise_moments (d := d) (by positivity : 0 ≤ ε ^ 2 / 2) with
    ⟨hz1, -, -, h1_le, -, -⟩
  have hm := integral_mono ((integrable_comp_sub_grad hlip ε x).sub (integrable_const _)).norm
    (hz1.const_mul (K : ℝ)) fun z ↦ lip_sub_le hlip x z
  rw [integral_const_mul, mollifierMeasure_def] at hm
  rw [gaussianMollifyGrad_def, integral_sub_const_mollify (integrable_comp_sub_grad hlip ε x)]
  exact (norm_integral_le_integral_norm _).trans (hm.trans ((mul_le_mul_of_nonneg_left
    (h1_le.trans_eq (sqrt_two_mul_half_sq hε)) K.coe_nonneg).trans_eq (by ring)))

/-- Pointwise $O(\varepsilon)$ potential error for Gaussian mollification
($0 \le \varepsilon$). -/
theorem abs_gaussianMollifyPotential_sub_le {d : ℕ} {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0}
    (hgrad : ∀ x, HasGradientAt U (gradU x) x) (hlip : LipschitzWith K gradU)
    {ε : ℝ} (hε : 0 ≤ ε) (x : EuclideanSpace ℝ (Fin d)) :
    |gaussianMollifyPotential U ε x - U x| ≤
      ‖gradU x‖ * Real.sqrt d * ε + ((K : ℝ) / 2) * (d : ℝ) * ε ^ 2 := by
  rcases ulaGaussianNoise_moments (d := d) (by positivity : 0 ≤ ε ^ 2 / 2) with
    ⟨hz1, hz2, -, h1_le, h2_eq, -⟩
  have hmono := integral_mono ((integrable_comp_sub_potential hgrad hlip ε x).sub
    (integrable_const _)).abs ((hz1.const_mul ‖gradU x‖).add (hz2.const_mul ((K : ℝ) / 2)))
    fun z ↦ abs_potential_sub_le hgrad hlip x z
  dsimp only [Pi.add_apply, Pi.sub_apply] at hmono
  rw [mollifierMeasure_def, integral_add (hz1.const_mul _) (hz2.const_mul _), integral_const_mul,
    integral_const_mul, h2_eq] at hmono
  have := mul_le_mul_of_nonneg_left (h1_le.trans_eq (sqrt_two_mul_half_sq hε))
    (norm_nonneg (gradU x))
  rw [gaussianMollifyPotential_def, integral_sub_const_mollify (integrable_comp_sub_potential
    hgrad hlip ε x)]
  have := abs_integral_le_integral_abs.trans hmono; rw [mollifierMeasure_def] at *; linarith

private lemma integrable_poly3_exp_neg_shift {d : ℕ} {a : ℝ} (ha : 0 < a) (v : ESp d) :
    Integrable (fun u : ESp d ↦ (1 + ‖v - u‖ ^ 3) * Real.exp (-a * ‖v - u‖ ^ 2)) volume := by
  let C : ℝ := 1 + (1 + ((4 : ℕ) / (a / 2)) ^ 4)
  refine integrable_of_abs_le (((integrable_exp_neg_mul_norm_sq d
    (by positivity : 0 < a / 2)).const_mul C).comp_sub_left v) (by fun_prop) fun u ↦ ?_
  have h1 : Real.exp (-a * ‖v - u‖ ^ 2) ≤ Real.exp (-(a / 2) * ‖v - u‖ ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖v - u‖, ha])
  have h2 := norm_pow_mul_exp_neg_le (norm_nonneg (v - u)) (by positivity : 0 < a / 2) 3
  rw [show -(2 * (a / 2)) * ‖v - u‖ ^ 2 = -a * ‖v - u‖ ^ 2 by ring] at h2
  rw [abs_of_nonneg (by positivity), add_mul, one_mul]
  exact (add_le_add h1 h2).trans_eq (by dsimp [C]; norm_num; ring)

private noncomputable def mK0 {d : ℕ} (ε : ℝ) (x Δ : ESp d) (t : ℝ) (u : ESp d) : ℝ :=
  ulaDensity d 0 (ε ^ 2 / 2) 0 (x + t • Δ - u)

private noncomputable def mK1 {d : ℕ} (ε : ℝ) (x Δ : ESp d) (t : ℝ) (u : ESp d) : ℝ :=
  -(⟪x + t • Δ - u, Δ⟫ / ε ^ 2) * mK0 ε x Δ t u

private noncomputable def mK2 {d : ℕ} (ε : ℝ) (x Δ : ESp d) (t : ℝ) (u : ESp d) : ℝ :=
  ((⟪x + t • Δ - u, Δ⟫ / ε ^ 2) ^ 2 - ‖Δ‖ ^ 2 / ε ^ 2) * mK0 ε x Δ t u

private lemma mK0_eq {d : ℕ} (ε : ℝ) (x Δ : ESp d) (t : ℝ) (u : ESp d) : mK0 ε x Δ t u =
    (4 * Real.pi * (ε ^ 2 / 2)) ^ (-(d : ℝ) / 2) *
      Real.exp (-‖x + t • Δ - u‖ ^ 2 / (2 * ε ^ 2)) := by
  rw [mK0, ulaDensity_def]; dsimp only; rw [Pi.zero_apply, smul_zero, add_zero, sub_zero]
  congr 2; ring

private lemma hasDerivAt_mK {d : ℕ} {ε : ℝ} (hε : 0 < ε) (x Δ u : ESp d) (t : ℝ) :
    HasDerivAt (fun s ↦ mK0 ε x Δ s u) (mK1 ε x Δ t u) t ∧
    HasDerivAt (fun s ↦ mK1 ε x Δ s u) (mK2 ε x Δ t u) t := by
  let w := x - u; let C_ε := (4 * Real.pi * (ε ^ 2 / 2)) ^ (-(d : ℝ) / 2)
  have harg s : -‖x + s • Δ - u‖ ^ 2 / (2 * ε ^ 2) =
      -(‖w‖ ^ 2 + 2 * s * ⟪w, Δ⟫ + s ^ 2 * ‖Δ‖ ^ 2) / (2 * ε ^ 2) := by
    rw [show x + s • Δ - u = w + s • Δ by dsimp [w]; abel, norm_add_sq_real,
      real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have hlin s : -(⟪x + s • Δ - u, Δ⟫ / ε ^ 2) = -(⟪w, Δ⟫ + s * ‖Δ‖ ^ 2) / ε ^ 2 := by
    rw [show x + s • Δ - u = w + s • Δ by dsimp [w]; abel, inner_add_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
  have hd0 : HasDerivAt (fun s ↦ mK0 ε x Δ s u) (mK1 ε x Δ t u) t := by
    simp_rw [mK0_eq, harg]
    refine (((((hasDerivAt_const t _).add ((hasDerivAt_id t).const_mul 2 |>.mul_const
      ⟪w, Δ⟫)).add ((hasDerivAt_pow 2 t).mul_const (‖Δ‖ ^ 2))).neg.div_const
      (2 * ε ^ 2)).exp.const_mul C_ε).congr_deriv ?_
    dsimp only [Pi.neg_apply, Pi.add_apply, id_eq]
    rw [mK1, mK0_eq, ← harg t, hlin t]; dsimp [C_ε]; field_simp [hε.ne']; ring
  refine ⟨hd0, ?_⟩; simp_rw [mK1, hlin]
  exact (((((hasDerivAt_const t ⟪w, Δ⟫).add ((hasDerivAt_id t).mul_const
    (‖Δ‖ ^ 2))).neg).div_const (ε ^ 2)).mul hd0).congr_deriv
    (by dsimp only [Pi.neg_apply, Pi.add_apply, id_eq]; rw [mK2, mK1, ← hlin t]; ring)

private lemma mollifyKernel_ball_bound {d : ℕ} {ε : ℝ} (hε : 0 < ε) (x Δ : ESp d)
    {F : ESp d → ℝ} (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hF_le : ∀ u, |F u| ≤ A + B * ‖u‖)
    (s₀ : ℝ) : ∃ b : ESp d → ℝ, Integrable b volume ∧ ∀ u, ∀ t ∈ Metric.ball s₀ 1,
      ‖mK0 ε x Δ t u * F u‖ ≤ b u ∧ ‖mK1 ε x Δ t u * F u‖ ≤ b u ∧
        ‖mK2 ε x Δ t u * F u‖ ≤ b u := by
  let a := 1 / (4 * ε ^ 2); let C_ε := (4 * Real.pi * (ε ^ 2 / 2)) ^ (-(d : ℝ) / 2)
  let K₀ := C_ε * Real.exp (‖Δ‖ ^ 2 / (2 * ε ^ 2)) * (A + B * ‖x + s₀ • Δ‖ + B)
  let α₁ := ‖Δ‖ / ε ^ 2 * (1 + ‖Δ‖); let α₂ := α₁ ^ 2 + ‖Δ‖ ^ 2 / ε ^ 2
  let M := 4 * K₀ * (1 + α₁ + α₂)
  refine ⟨fun u ↦ M * ((1 + ‖x + s₀ • Δ - u‖ ^ 3) * Real.exp (-a * ‖x + s₀ • Δ - u‖ ^ 2)),
    (integrable_poly3_exp_neg_shift (d := d) (by positivity : 0 < a) (x + s₀ • Δ)).const_mul M,
    fun u t ht ↦ ?_⟩
  set r := ‖x + s₀ • Δ - u‖; set E := Real.exp (-a * r ^ 2); have hr_nn : 0 ≤ r := norm_nonneg _
  have hsm : ‖(t - s₀) • Δ‖ ≤ ‖Δ‖ := by
    simpa [norm_smul, Real.norm_eq_abs, ← Real.dist_eq] using
      mul_le_of_le_one_left (norm_nonneg _) (Metric.mem_ball.mp ht).le
  have hnorm_t : ‖x + t • Δ - u‖ ≤ r + ‖Δ‖ := (show x + t • Δ - u = (x + s₀ • Δ - u) +
    (t - s₀) • Δ by module) ▸ (norm_add_le _ _).trans (add_le_add le_rfl hsm)
  have hw : r ^ 2 ≤ 2 * ‖x + t • Δ - u‖ ^ 2 + 2 * ‖Δ‖ ^ 2 := by
    have hw₀ := norm_add_sq_le_gm (x + t • Δ - u) (-((t - s₀) • Δ))
    rw [show (x + t • Δ - u) + -((t - s₀) • Δ) = x + s₀ • Δ - u by module, norm_neg] at hw₀
    dsimp only [r]; nlinarith [pow_le_pow_left₀ (norm_nonneg _) hsm 2]
  have hψ_le : mK0 ε x Δ t u ≤ C_ε * Real.exp (‖Δ‖ ^ 2 / (2 * ε ^ 2)) * E := by
    rw [mK0_eq, mul_assoc _ _ E]; refine mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr (by
      rw [← sub_nonneg, show ‖Δ‖ ^ 2 / (2 * ε ^ 2) + -a * r ^ 2 - (-‖x + t • Δ - u‖ ^ 2 /
        (2 * ε ^ 2)) = (2 * ‖x + t • Δ - u‖ ^ 2 + 2 * ‖Δ‖ ^ 2 - r ^ 2) / (4 * ε ^ 2) by
        dsimp [a]; field_simp; ring]; exact div_nonneg (by linarith) (by positivity))).trans_eq
      (Real.exp_add _ _)) (by positivity)
  have hFψ : |mK0 ε x Δ t u * F u| ≤ K₀ * (1 + r) * E := by
    have hu : ‖u‖ ≤ ‖x + s₀ • Δ‖ + r := by
      simpa [sub_sub_cancel] using norm_sub_le (x + s₀ • Δ) (x + s₀ • Δ - u)
    rw [abs_mul, abs_of_nonneg (by rw [mK0_eq]; positivity)]
    exact (mul_le_mul hψ_le (by nlinarith [hF_le u, hA, mul_nonneg hB (norm_nonneg (x + s₀ • Δ)),
      hr_nn] : |F u| ≤ (A + B * ‖x + s₀ • Δ‖ + B) * (1 + r)) (abs_nonneg _)
      (by positivity)).trans_eq (by dsimp [K₀]; ring)
  have hinn : |⟪x + t • Δ - u, Δ⟫| / ε ^ 2 ≤ α₁ * (1 + r) := (div_le_div_of_nonneg_right
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hnorm_t.trans (by
      nlinarith [hr_nn, norm_nonneg Δ] : r + ‖Δ‖ ≤ (1 + ‖Δ‖) * (1 + r))) (norm_nonneg Δ)))
    (sq_nonneg ε)).trans_eq (by dsimp [α₁]; ring)
  have hsq_le : |(⟪x + t • Δ - u, Δ⟫ / ε ^ 2) ^ 2 - ‖Δ‖ ^ 2 / ε ^ 2| ≤ α₂ * (1 + r) ^ 2 := by
    have := (abs_sub ((⟪x + t • Δ - u, Δ⟫ / ε ^ 2) ^ 2) (‖Δ‖ ^ 2 / ε ^ 2)).trans_eq (by
      rw [abs_pow, abs_div, abs_of_pos (sq_pos_of_pos hε),
        abs_of_nonneg (by positivity : 0 ≤ ‖Δ‖ ^ 2 / ε ^ 2)])
    nlinarith [(pow_le_pow_left₀ (by positivity) hinn 2).trans_eq (by ring : (α₁ * (1 + r)) ^ 2 =
      α₁ ^ 2 * (1 + r) ^ 2), le_mul_of_one_le_right (by positivity : 0 ≤ ‖Δ‖ ^ 2 / ε ^ 2)
      (by nlinarith [hr_nn] : (1 : ℝ) ≤ (1 + r) ^ 2)]
  have hα1 : 0 ≤ α₁ := by dsimp [α₁]; positivity
  have hα2 : 0 ≤ α₂ := by dsimp [α₂]; positivity
  have hME {w c : ℝ} {k : ℕ} (hc : 0 ≤ c) (hck : c ≤ 1 + α₁ + α₂) (hk : k ≤ 2)
      (hw : |w| ≤ c * (1 + r) ^ k) : ‖w * (mK0 ε x Δ t u * F u)‖ ≤ M * ((1 + r ^ 3) * E) := by
    rw [Real.norm_eq_abs, abs_mul]; have hK0 : 0 ≤ K₀ := by dsimp [K₀, C_ε]; positivity
    exact ((mul_le_mul hw hFψ (abs_nonneg _) (by positivity)).trans_eq (by rw [pow_succ]; ring :
      c * (1 + r) ^ k * (K₀ * (1 + r) * E) = K₀ * c * (1 + r) ^ (k + 1) * E)).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hck hK0)
        ((pow_le_pow_right₀ (by linarith) (Nat.succ_le_succ hk)).trans (poly_cube_dom hr_nn).2.2)
        (by positivity) (by positivity)) (Real.exp_nonneg _)).trans_eq (by dsimp [M]; ring))
  refine ⟨?_, ?_, ?_⟩
  · simpa only [one_mul] using hME (w := 1) (c := 1) (k := 0) zero_le_one (by linarith)
      (Nat.zero_le 2) (by simp)
  · rw [mK1, mul_assoc]; exact hME (c := α₁) (k := 1) hα1 (by linarith) (by omega)
      (by simpa [abs_neg, abs_div, abs_of_pos (sq_pos_of_pos hε)] using hinn)
  · rw [mK2, mul_assoc]; exact hME (c := α₂) (k := 2) hα2 (by linarith) le_rfl hsq_le

private lemma mollify_param_deriv2 {d : ℕ} {ε : ℝ} (hε : 0 < ε) (x Δ : ESp d) {F : ESp d → ℝ}
    (hF_meas : Measurable F) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hF_le : ∀ u, |F u| ≤ A + B *
    ‖u‖) : Continuous (fun t ↦ ∫ u, mK2 ε x Δ t u * F u ∂volume) ∧ (∀ s : ℝ, HasDerivAt (fun t ↦ ∫
    u, mK0 ε x Δ t u * F u ∂volume) (∫ u, mK1 ε x Δ s u * F u ∂volume) s) ∧ (∀ s : ℝ, HasDerivAt
    (fun t ↦ ∫ u, mK1 ε x Δ t u * F u ∂volume) (∫ u, mK2 ε x Δ s u * F u ∂volume) s) := by
  have hm {K : ℝ → ESp d → ℝ} (hc : ∀ t, Continuous fun u ↦ K t u) t :
      AEStronglyMeasurable (fun u ↦ K t u * F u) volume :=
    ((hc t).measurable.mul hF_meas).aestronglyMeasurable
  have hm0 := hm (K := mK0 ε x Δ) fun _ ↦ by simp_rw [mK0_eq]; fun_prop
  have hm1 := hm (K := mK1 ε x Δ) fun _ ↦ by simp_rw [mK1, mK0_eq]; fun_prop
  have hm2 := hm (K := mK2 ε x Δ) fun _ ↦ by simp_rw [mK2, mK0_eq]; fun_prop
  have hstep {K0 K1 : ℝ → ESp d → ℝ} (s₀ : ℝ) (h0 : ∀ t, AEStronglyMeasurable (fun u ↦ K0 t u *
      F u) volume) (h1 : AEStronglyMeasurable (fun u ↦ K1 s₀ u * F u) volume) (hd : ∀ u t,
      HasDerivAt (fun s ↦ K0 s u) (K1 t u) t) {b : ESp d → ℝ} (hbi : Integrable b volume)
      (hb : ∀ u, ∀ t ∈ Metric.ball s₀ 1, ‖K0 t u * F u‖ ≤ b u ∧ ‖K1 t u * F u‖ ≤ b u) :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ zero_lt_one)
      (Eventually.of_forall h0) (hbi.mono' (h0 s₀) (Eventually.of_forall fun u ↦ (hb u s₀
        (Metric.mem_ball_self zero_lt_one)).1)) h1 (Eventually.of_forall fun u t ht ↦
        (hb u t ht).2) hbi (Eventually.of_forall fun u t _ ↦ (hd u t).mul_const (F u))).2
  have hpt s₀ : ContinuousAt (fun t ↦ ∫ u, mK2 ε x Δ t u * F u ∂volume) s₀ ∧ HasDerivAt (fun t ↦
      ∫ u, mK0 ε x Δ t u * F u ∂volume) (∫ u, mK1 ε x Δ s₀ u * F u ∂volume) s₀ ∧ HasDerivAt
      (fun t ↦ ∫ u, mK1 ε x Δ t u * F u ∂volume) (∫ u, mK2 ε x Δ s₀ u * F u ∂volume) s₀ := by
    obtain ⟨b, hbi, hb⟩ := mollifyKernel_ball_bound hε x Δ A B hA hB hF_le s₀
    exact ⟨(continuousOn_iff_continuous_domRestrict.mpr (continuous_of_dominated (fun p :
      Metric.ball s₀ 1 ↦ hm2 p.val) (fun p ↦ Eventually.of_forall fun u ↦
          (hb u p.val p.property).2.2) hbi
      (Eventually.of_forall fun u ↦ (show Continuous fun t : ℝ ↦ mK2 ε x Δ t u * F u by
        simp_rw [mK2, mK0_eq]; fun_prop).comp continuous_subtypeVal))).continuousAt
      (Metric.ball_mem_nhds s₀ zero_lt_one), hstep s₀ hm0 (hm1 s₀) (fun u t ↦ (hasDerivAt_mK
      hε x Δ u t).1) hbi fun u t ht ↦ ⟨(hb u t ht).1, (hb u t ht).2.1⟩, hstep s₀ hm1 (hm2 s₀)
      (fun u t ↦ (hasDerivAt_mK hε x Δ u t).2) hbi
      fun u t ht ↦ ⟨(hb u t ht).2.1, (hb u t ht).2.2⟩⟩
  exact ⟨continuous_iff_continuousAt.mpr fun s₀ ↦ (hpt s₀).1, fun s ↦ (hpt s).2.1,
    fun s ↦ (hpt s).2.2⟩

private lemma mollify_quad_weight_bound {ε : ℝ} (hε : 0 < ε) {d : ℕ} (z Δ : ESp d) :
    |(⟪z, Δ⟫ / ε ^ 2) ^ 2 - ‖Δ‖ ^ 2 / ε ^ 2| ≤ (‖Δ‖ / ε ^ 2) ^ 2 * ‖z‖ ^ 2 + ‖Δ‖ ^ 2 / ε ^ 2 := by
  have ht := abs_sub ((⟪z, Δ⟫ / ε ^ 2) ^ 2) (‖Δ‖ ^ 2 / ε ^ 2)
  rw [abs_pow, abs_div, abs_of_pos (sq_pos_of_pos hε),
    abs_of_nonneg (by positivity : 0 ≤ ‖Δ‖ ^ 2 / ε ^ 2)] at ht
  linarith [pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right
    (abs_real_inner_le_norm z Δ) (sq_nonneg ε)) 2,
    show (‖z‖ * ‖Δ‖ / ε ^ 2) ^ 2 = (‖Δ‖ / ε ^ 2) ^ 2 * ‖z‖ ^ 2 by ring]

private lemma integral_mollifierMeasure_eq {d : ℕ} {ε : ℝ} (hε : 0 < ε) (G : ESp d → ℝ) :
    (∫ z, G z ∂mollifierMeasure d ε) = ∫ z, ulaDensity d 0 (ε ^ 2 / 2) 0 z * G z ∂volume := by
  have h1 := eulerMaruyamaUlaKernel_apply (d := d) (gradU := 0) measurable_const (ε ^ 2 / 2) 0
  rw [show ulaStep (0 : ESp d → ESp d) (ε ^ 2 / 2) 0 = id from by ext z i; simp [ulaStep_def],
    Measure.map_id] at h1
  have hm : Measurable fun z : ESp d ↦ ENNReal.ofReal (ulaDensity d 0 (ε ^ 2 / 2) 0 z) :=
    ((measurable_ulaDensity (d := d) measurable_const (ε ^ 2 / 2)).comp
      (measurable_const.prodMk measurable_id)).ennreal_ofReal
  rw [mollifierMeasure_def, ← h1, eulerMaruyamaUlaKernel_eq_withDensity (gradU :=
    0) measurable_const
      (by positivity) 0, integral_withDensity_eq_integral_toReal_smul hm (Eventually.of_forall
      fun _ ↦ ENNReal.ofReal_lt_top) G]
  exact integral_congr_ae (Eventually.of_forall fun z ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (ulaDensity_nonneg 0 (by positivity) 0 z), smul_eq_mul])

private lemma integrable_mollify_quad_mul_linear {d : ℕ} {ε : ℝ} (hε : 0 < ε) (Δ : ESp d)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) {g : ESp d → ℝ} (hg : Continuous g)
    (hg_bd : ∀ z, |g z| ≤ A + B * ‖z‖) : Integrable (fun z ↦ ((⟪z, Δ⟫ / ε ^ 2) ^ 2 -
      ‖Δ‖ ^ 2 / ε ^ 2) * g z) (mollifierMeasure d ε) := by
  rw [mollifierMeasure_def]; let C₀ := ‖Δ‖ ^ 2 / ε ^ 2; let C₂ := (‖Δ‖ / ε ^ 2) ^ 2
  refine integrable_ulaNoise_poly3 (by positivity) ((by fun_prop : Continuous fun z ↦
    (⟪z, Δ⟫ / ε ^ 2) ^ 2 - ‖Δ‖ ^ 2 / ε ^ 2).mul hg) (C₀ * A + C₀ * B + C₂ * A + C₂ * B) fun z ↦ ?_
  rw [abs_mul]; have := mul_le_mul (mollify_quad_weight_bound hε z Δ) (hg_bd z) (abs_nonneg _)
    (by positivity)
  rcases poly_cube_dom (norm_nonneg z) with ⟨h1, h2, -⟩
  nlinarith [pow_nonneg (norm_nonneg z) 3, mul_nonneg (by dsimp [C₀]; positivity : 0 ≤ C₀) hA,
    mul_nonneg (by dsimp [C₀]; positivity : 0 ≤ C₀) hB,
    mul_nonneg (by dsimp [C₂]; positivity : 0 ≤ C₂) hA,
    mul_nonneg (by dsimp [C₂]; positivity : 0 ≤ C₂) hB]

private lemma mollify_integral_d2_eq {d : ℕ} {ε : ℝ} (hε : 0 < ε) (x Δ : ESp d)
    (gradU : ESp d → ESp d) {K : ℝ≥0} (hlip : LipschitzWith K gradU) (s : ℝ) :
    |(∫ u, mK2 ε x Δ s u * ⟪gradU u, Δ⟫_ℝ ∂volume)| ≤ ((K : ℝ) / ε ^ 2) *
      (∫ z : ESp d, (‖z‖ ^ 3 / ε ^ 2 + ‖z‖) ∂mollifierMeasure d ε) * ‖Δ‖ ^ 3 := by
  let μ := mollifierMeasure d ε; let c := ⟪gradU (x + s • Δ), Δ⟫_ℝ
  let w (z : ESp d) := (⟪z, Δ⟫ / ε ^ 2) ^ 2 - ‖Δ‖ ^ 2 / ε ^ 2
  have hshift (G : ESp d → ℝ) : (∫ u, mK2 ε x Δ s u * G u ∂volume) =
      ∫ z, w z * G (x + s • Δ - z) ∂μ :=
    (integral_sub_left_eq_self (fun u ↦ mK2 ε x Δ s u * G u) volume (x + s • Δ)).symm.trans (by
      rw [integral_mollifierMeasure_eq hε]; exact integral_congr_ae (Eventually.of_forall fun z ↦
        by dsimp [w, mK2, mK0]; rw [sub_sub_cancel]; ring))
  have hw0 : ∫ z, w z ∂μ = 0 := by
    rcases mollify_param_deriv2 hε x Δ (measurable_const (a := (1 : ℝ))) 1 0 zero_le_one le_rfl
      (fun _ ↦ by norm_num) with ⟨-, h1_d, h1_dd⟩
    have h0 : (fun t ↦ ∫ u, mK0 ε x Δ t u * (1 : ℝ) ∂volume) = fun _ ↦ 1 := funext fun t ↦ by
      simp_rw [mul_one, show ∀ u, mK0 ε x Δ t u = ulaDensity d 0 (ε ^ 2 / 2) 0 ((x + t • Δ) - u)
        from fun _ ↦ rfl, integral_sub_left_eq_self _ volume (x + t • Δ)]
      simpa using (integral_mollifierMeasure_eq hε (fun _ : ESp d ↦ (1 : ℝ))).symm
    have h1 : (fun t ↦ ∫ u, mK1 ε x Δ t u * (1 : ℝ) ∂volume) = fun _ ↦ 0 := funext fun t ↦
      ((hasDerivAt_const t (1 : ℝ)).unique (by rw [← h0]; exact h1_d t)).symm
    simpa [w] using (hshift (fun _ ↦ 1)).symm.trans
      (((hasDerivAt_const s (0 : ℝ)).unique (by rw [← h1]; exact h1_dd s)).symm)
  have hi_diff : Integrable (fun z ↦ w z * ⟪gradU (x + s • Δ - z) - gradU (x + s • Δ), Δ⟫_ℝ) μ :=
    integrable_mollify_quad_mul_linear hε Δ 0 ((K : ℝ) * ‖Δ‖) le_rfl (by positivity)
      (((hlip.continuous.comp (continuous_const.sub continuous_id)).sub continuous_const).inner
        continuous_const) fun z ↦ (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right
        (lip_sub_le hlip _ z) (norm_nonneg _)).trans_eq (by rw [zero_add]; ring))
  have hdiff_eq : (∫ u, mK2 ε x Δ s u * ⟪gradU u, Δ⟫_ℝ ∂volume) =
      ∫ z, w z * ⟪gradU (x + s • Δ - z) - gradU (x + s • Δ), Δ⟫_ℝ ∂μ := by
    rw [hshift (fun u ↦ ⟪gradU u, Δ⟫_ℝ)]
    conv_rhs => rw [← add_zero (∫ z, _ ∂μ), ← show ∫ z, w z * c ∂μ = 0 by rw [integral_mul_const,
      hw0, zero_mul], ← integral_add hi_diff (integrable_mollify_quad_mul_linear hε Δ |c| 0
      (abs_nonneg c) le_rfl (g := fun _ ↦ c) continuous_const (fun _ ↦ by simp))]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by
      dsimp only [c]; rw [← mul_add, ← inner_add_left, sub_add_cancel])
  have hdom_g : Integrable (fun z : ESp d ↦ ((K : ℝ) / ε ^ 2) * (‖z‖ ^ 3 / ε ^ 2 + ‖z‖) *
      ‖Δ‖ ^ 3) μ := by
    dsimp [μ]; rw [mollifierMeasure_def]; refine integrable_ulaNoise_poly3 (by positivity)
      (by fun_prop) (((K : ℝ) / ε ^ 2) * (1 / ε ^ 2 + 1) * ‖Δ‖ ^ 3) fun z ↦ ?_
    rw [abs_of_nonneg (by positivity), show ‖z‖ ^ 3 / ε ^ 2 + ‖z‖ = (1 / ε ^ 2) * ‖z‖ ^ 3 + ‖z‖
      by ring]
    nlinarith [pow_nonneg (norm_nonneg z) 3, (poly_cube_dom (norm_nonneg z)).1,
      show (0 : ℝ) ≤ (K : ℝ) / ε ^ 2 * ‖Δ‖ ^ 3 by positivity, show (0 : ℝ) ≤ 1 / ε ^ 2 by
        positivity]
  rw [hdiff_eq]; refine abs_integral_le_integral_abs.trans ((integral_mono hi_diff.abs hdom_g
    fun z ↦ ?_).trans_eq (by simp_rw [mul_assoc, integral_const_mul]; rw [integral_mul_const]))
  rw [abs_mul]; exact (mul_le_mul ((mollify_quad_weight_bound hε z Δ).trans_eq (by ring :
    (‖Δ‖ / ε ^ 2) ^ 2 * ‖z‖ ^ 2 + ‖Δ‖ ^ 2 / ε ^ 2 = (‖z‖ ^ 2 / ε ^ 4 + 1 / ε ^ 2) * ‖Δ‖ ^ 2))
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (lip_sub_le hlip _ z)
      (norm_nonneg _))) (abs_nonneg _) (by positivity)).trans_eq (by ring)

/-- $C^2$ directional derivative bound along line segments for $(\nabla U)_\varepsilon$
($\varepsilon > 0$), with third-derivative constant independent of $x$ and $\Delta$. -/
theorem gaussianMollifyGrad_second_directional_deriv_bound {d : ℕ} {gradU : EuclideanSpace ℝ (Fin
    d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0} (hlip : LipschitzWith K gradU) {ε : ℝ} (hε : 0 < ε) :
    ∃ M₃ : ℝ, 0 ≤ M₃ ∧ ∀ x Δ : EuclideanSpace ℝ (Fin d), ∃ g' g'' : ℝ → ℝ, Continuous g'' ∧ (∀ s,
    HasDerivAt (fun t ↦ ⟪gaussianMollifyGrad gradU ε (x + t • Δ), Δ⟫_ℝ) (g' s) s) ∧
        (∀ s, HasDerivAt g' (g'' s) s) ∧ ∀ s ∈ Icc (0 : ℝ) 1, |g'' s| ≤ M₃ * ‖Δ‖ ^ 3 := by
  let M₃ := ((K : ℝ) / ε ^ 2) * ∫ z : ESp d, (‖z‖ ^ 3 / ε ^ 2 + ‖z‖) ∂mollifierMeasure d ε
  refine ⟨M₃, mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity), fun x Δ ↦ ?_⟩
  let F u := ⟪gradU u, Δ⟫_ℝ
  rcases mollify_param_deriv2 hε x Δ (hlip.continuous.inner continuous_const).measurable
      (A := ‖gradU 0‖ * ‖Δ‖) (B := (K : ℝ) * ‖Δ‖) (by positivity) (by positivity)
      (fun u ↦ (abs_real_inner_le_norm (gradU u) Δ).trans
        (by nlinarith [norm_lipschitz_le hlip u, norm_nonneg Δ])) with ⟨hg''_c, hg_d, hg'_d⟩
  have hH_eq t : ⟪gaussianMollifyGrad gradU ε (x + t • Δ), Δ⟫_ℝ =
      ∫ u, mK0 ε x Δ t u * F u ∂volume := by
    rw [gaussianMollifyGrad_def, inner_integral_left (integrable_comp_sub_grad hlip ε (x + t • Δ))
      Δ]; simp_rw [integral_mollifierMeasure_eq hε]
    rw [← integral_sub_left_eq_self (fun u ↦ mK0 ε x Δ t u * F u) volume (x + t • Δ)]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by dsimp [mK0, F]; rw [sub_sub_cancel])
  simp_rw [hH_eq]
  exact ⟨fun t ↦ ∫ u, mK1 ε x Δ t u * F u ∂volume, fun t ↦ ∫ u, mK2 ε x Δ t u * F u ∂volume,
    hg''_c, hg_d, hg'_d, fun s _ ↦ mollify_integral_d2_eq hε x Δ gradU hlip s⟩

end GaussianMollification

end ProbabilityTheory
