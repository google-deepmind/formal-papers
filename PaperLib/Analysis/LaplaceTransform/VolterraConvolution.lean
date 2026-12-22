module

public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier
public import PaperLib.Analysis.Convolution.Titchmarsh.InitialZero
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import PaperLib.Analysis.LaplaceTransform.Quadrant.Monomial
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Unilateral Real Laplace Transform, Causal Volterra Convolution, and Power-Law Kernels

This module develops the calculus of the unilateral real Laplace transform
`LaplaceTransform.realLaplaceTransform` on $(0, \infty)$ together with causal Volterra convolution
identities, fundamental-theorem derivative identities, explicit power-law and complementary error
function kernel transforms, and short-time Volterra remainder estimates:

1. **Basic API and exponential-growth integrability**: half-line congruence, linearity, scalar
   homogeneity, negation, and exponential-growth / $t^{-1/2}$-singular $L^1(0, \infty)$
   integrability criteria (`integrableOn_exp_neg_mul_of_bdd_Ioi`,
   `integrableOn_exp_neg_mul_of_rpow_Ioi`).
2. **Real Laplace convolution theorem**: $L^1(0, \infty)$ exponential integrability and the
   multiplicative identity $\mathcal{L}_{\mathbb{R}}\{f * g\}(p) =
   \mathcal{L}_{\mathbb{R}}\{f\}(p)\,\mathcal{L}_{\mathbb{R}}\{g\}(p)$ for causal Volterra
   convolution `MeasureTheory.posConvolution` (`realLaplaceTransform_posConvolution`).
3. **Fundamental-theorem derivative transform**: exponential integrability and the identity
   $\mathcal{L}_{\mathbb{R}}\{f\}(p) = (\mathcal{L}_{\mathbb{R}}\{g\}(p) + c_0) / p$ when
   $f(t) = c_0 + \int_0^t g(\tau)\,d\tau$ for $t > 0$ (`realLaplaceTransform_add_intervalIntegral`).
4. **Power-law and `erfc` kernel transforms**: closed-form evaluations for $1$, $t^\alpha$,
   $(\pi t)^{-1/2}$, $\sqrt{t / \pi}$, and $\mathrm{erfc}(c / (2\sqrt{t}))$ for $c \ge 0$ and
   $p > 0$ (`realLaplaceTransform_one`, `realLaplaceTransform_rpow`,
   `realLaplaceTransform_inv_sqrt_pi`, `realLaplaceTransform_sqrt_div_pi`,
   `realLaplaceTransform_erfc_div_two_sqrt`).
5. **Short-time Volterra remainder estimate**: quantitative $O(t^{\alpha + 1})$ and
   $O(T^{\alpha + 1})$ convolution stability bounds under $O(\eta^\alpha)$ kernel perturbations
   (`abs_posConvolution_sub_le_of_rpow`, `abs_posConvolution_sub_le_of_rpow_horizon`).

## Main declarations

- `LaplaceTransform.realLaplaceTransform_congr`, `LaplaceTransform.realLaplaceTransform_congr_ae`,
  `LaplaceTransform.realLaplaceTransform_add`, `LaplaceTransform.realLaplaceTransform_sub`,
  `LaplaceTransform.realLaplaceTransform_const_mul`, `LaplaceTransform.realLaplaceTransform_neg`,
  `LaplaceTransform.integrableOn_exp_neg_mul_of_bdd_Ioi`,
  `LaplaceTransform.integrableOn_exp_neg_mul_of_rpow_Ioi`
- `LaplaceTransform.realLaplaceTransform_posConvolution`,
  `LaplaceTransform.realLaplaceTransform_add_intervalIntegral`
- `LaplaceTransform.realLaplaceTransform_one`, `LaplaceTransform.realLaplaceTransform_rpow`,
  `LaplaceTransform.realLaplaceTransform_inv_sqrt_pi`,
  `LaplaceTransform.realLaplaceTransform_inv_sqrt_pi_eq_inv_sqrt`,
  `LaplaceTransform.realLaplaceTransform_sqrt_div_pi`,
  `LaplaceTransform.realLaplaceTransform_erfc_div_two_sqrt`
- `LaplaceTransform.abs_posConvolution_sub_le_of_rpow`,
  `LaplaceTransform.abs_posConvolution_sub_le_of_rpow_horizon`

## References

* Anani Kwassi, *Analytical approximations in short times of exact operational solutions to
  reaction diffusion problems on bounded intervals*, arXiv:2305.12911 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace LaplaceTransform

open MeasureTheory Set Filter
open scoped Topology ENNReal

section BasicAPI

/-- Functions agreeing pointwise on $(0, \infty)$ have equal unilateral real Laplace transforms at
every frequency $p \in \mathbb{R}$. -/
theorem realLaplaceTransform_congr {f g : ℝ → ℝ} (hfg : EqOn f g (Ioi 0)) (p : ℝ) :
    realLaplaceTransform f p = realLaplaceTransform g p :=
  setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [hfg ht]

/-- Functions agreeing Lebesgue-almost everywhere on $(0, \infty)$ have equal unilateral real
Laplace transforms at every frequency $p \in \mathbb{R}$. -/
theorem realLaplaceTransform_congr_ae {f g : ℝ → ℝ}
    (hfg : f =ᵐ[volume.restrict (Ioi 0)] g) (p : ℝ) :
    realLaplaceTransform f p = realLaplaceTransform g p := by
  refine setIntegral_congr_ae measurableSet_Ioi ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hfg] with t ht ht0
  rw [ht ht0]

/-- Additivity of `LaplaceTransform.realLaplaceTransform` when both $t \mapsto e^{-p t} f(t)$ and
$t \mapsto e^{-p t} g(t)$ are integrable on $(0, \infty)$. -/
theorem realLaplaceTransform_add {f g : ℝ → ℝ} {p : ℝ}
    (hf : IntegrableOn (fun t ↦ Real.exp (-p * t) * f t) (Ioi 0))
    (hg : IntegrableOn (fun t ↦ Real.exp (-p * t) * g t) (Ioi 0)) :
    realLaplaceTransform (f + g) p = realLaplaceTransform f p + realLaplaceTransform g p := by
  rw [realLaplaceTransform_def, realLaplaceTransform_def, realLaplaceTransform_def,
    ← integral_add hf hg]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by simp [mul_add]

/-- Subtractivity of `LaplaceTransform.realLaplaceTransform` when both $t \mapsto e^{-p t} f(t)$
and $t \mapsto e^{-p t} g(t)$ are integrable on $(0, \infty)$. -/
theorem realLaplaceTransform_sub {f g : ℝ → ℝ} {p : ℝ}
    (hf : IntegrableOn (fun t ↦ Real.exp (-p * t) * f t) (Ioi 0))
    (hg : IntegrableOn (fun t ↦ Real.exp (-p * t) * g t) (Ioi 0)) :
    realLaplaceTransform (f - g) p = realLaplaceTransform f p - realLaplaceTransform g p := by
  rw [realLaplaceTransform_def, realLaplaceTransform_def, realLaplaceTransform_def,
    ← integral_sub hf hg]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by simp [mul_sub]

/-- Scalar multiplication homogeneity of `LaplaceTransform.realLaplaceTransform` at every frequency
$p \in \mathbb{R}$. -/
theorem realLaplaceTransform_const_mul (c : ℝ) (f : ℝ → ℝ) (p : ℝ) :
    realLaplaceTransform (fun t ↦ c * f t) p = c * realLaplaceTransform f p := by
  rw [realLaplaceTransform_def, realLaplaceTransform_def, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring

/-- Negation equivariance of `LaplaceTransform.realLaplaceTransform` at every frequency
$p \in \mathbb{R}$. -/
theorem realLaplaceTransform_neg (f : ℝ → ℝ) (p : ℝ) :
    realLaplaceTransform (-f) p = -realLaplaceTransform f p := by
  rw [realLaplaceTransform_def, realLaplaceTransform_def, ← integral_neg]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by simp

/-- Exponential-growth integrability criterion on $(0, \infty)$: if $f$ is strongly measurable a.e.
on $(0, \infty)$ with $|f(t)| \le C e^{\sigma t}$ for $t > 0$ and $\sigma < p$, then
$t \mapsto e^{-p t} f(t)$ is integrable on $(0, \infty)$. -/
theorem integrableOn_exp_neg_mul_of_bdd_Ioi {f : ℝ → ℝ} {C σ p : ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hf_bdd : ∀ t ∈ Ioi (0 : ℝ), |f t| ≤ C * Real.exp (σ * t))
    (hp : σ < p) :
    IntegrableOn (fun t ↦ Real.exp (-p * t) * f t) (Ioi 0) := by
  have h_meas : AEStronglyMeasurable (fun t ↦ Real.exp (-p * t) * f t)
      (volume.restrict (Ioi 0)) :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul hf_meas
  refine ((exp_neg_integrableOn_Ioi 0 (sub_pos.mpr hp)).const_mul C).mono' h_meas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-p * t) * |f t|
      ≤ Real.exp (-p * t) * (C * Real.exp (σ * t)) :=
        mul_le_mul_of_nonneg_left (hf_bdd t ht) (Real.exp_pos _).le
    _ = C * Real.exp (-(p - σ) * t) := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        ring

/-- Singular power-exponential integrability criterion on $(0, \infty)$: if $f$ is strongly
measurable a.e. on $(0, \infty)$, $|f(t)| \le C t^{-1/2}$ on $(0, 1)$, and
$|f(t)| \le C e^{\sigma t}$ on $[1, \infty)$ with $\sigma < p$, then $t \mapsto e^{-p t} f(t)$ is
integrable on $(0, \infty)$. -/
theorem integrableOn_exp_neg_mul_of_rpow_Ioi {f : ℝ → ℝ} {C σ p : ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hf_near : ∀ t ∈ Ioo (0 : ℝ) 1, |f t| ≤ C * t ^ (-1 / 2 : ℝ))
    (hf_far : ∀ t ∈ Ici (1 : ℝ), |f t| ≤ C * Real.exp (σ * t))
    (hp : σ < p) :
    IntegrableOn (fun t ↦ Real.exp (-p * t) * f t) (Ioi 0) := by
  rw [← Ioo_union_Ici_eq_Ioi zero_lt_one]
  refine IntegrableOn.union ?_ ?_
  · have h_meas_near : AEStronglyMeasurable (fun t ↦ Real.exp (-p * t) * f t)
        (volume.restrict (Ioo 0 1)) :=
      (Continuous.aestronglyMeasurable (by fun_prop)).mul (hf_meas.mono_set Ioo_subset_Ioi_self)
    have hrpow : IntegrableOn (fun t : ℝ ↦ t ^ (-1 / 2 : ℝ)) (Ioo 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
    refine (hrpow.const_mul (Real.exp |p| * C)).mono' h_meas_near ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp_le : Real.exp (-p * t) ≤ Real.exp |p| := Real.exp_le_exp.mpr (by
      calc -p * t ≤ |-p * t| := le_abs_self _
        _ = |p| * |t| := by rw [abs_mul, abs_neg]
        _ ≤ |p| * 1 := mul_le_mul_of_nonneg_left (by rw [abs_of_pos ht.1]; exact ht.2.le)
            (abs_nonneg p)
        _ = |p| := mul_one _)
    calc Real.exp (-p * t) * |f t|
        ≤ Real.exp |p| * |f t| := mul_le_mul_of_nonneg_right hexp_le (abs_nonneg _)
      _ ≤ Real.exp |p| * (C * t ^ (-1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hf_near t ht) (Real.exp_pos _).le
      _ = Real.exp |p| * C * t ^ (-1 / 2 : ℝ) := by ring
  · have h_meas_far : AEStronglyMeasurable (fun t ↦ Real.exp (-p * t) * f t)
        (volume.restrict (Ici 1)) :=
      (Continuous.aestronglyMeasurable (by fun_prop)).mul
        (hf_meas.mono_set (Ici_subset_Ioi.mpr zero_lt_one))
    have hexp_far : IntegrableOn (fun t ↦ Real.exp (-(p - σ) * t)) (Ici 1) :=
      (exp_neg_integrableOn_Ioi 0 (sub_pos.mpr hp)).mono_set (Ici_subset_Ioi.mpr zero_lt_one)
    refine (hexp_far.const_mul C).mono' h_meas_far ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-p * t) * |f t|
        ≤ Real.exp (-p * t) * (C * Real.exp (σ * t)) :=
          mul_le_mul_of_nonneg_left (hf_far t ht) (Real.exp_pos _).le
      _ = C * Real.exp (-(p - σ) * t) := by
          rw [mul_left_comm, ← Real.exp_add]
          congr 2
          ring

end BasicAPI

section ConvolutionAndAntiderivative

private lemma map_sub_left_volume_eq_self (t : ℝ) :
    Measure.map (fun u : ℝ ↦ t - u) volume = volume := by
  have hcomp : (fun u : ℝ ↦ t - u) = (fun x : ℝ ↦ t + x) ∘ Neg.neg := by
    ext u; simp [sub_eq_add_neg]
  rw [hcomp, ← Measure.map_map (by fun_prop : Measurable fun x : ℝ ↦ t + x) measurable_neg,
    Measure.map_neg_eq_self volume]
  exact map_add_left_eq_self volume t

private lemma lintegral_Ioi_ite_sub_eq {a : ℝ} (ha : 0 ≤ a) (φ : ℝ → ℝ≥0∞) (hφ : Measurable φ) :
    (∫⁻ t in Ioi (0 : ℝ), if a < t then φ (t - a) else 0) = ∫⁻ s in Ioi (0 : ℝ), φ s := by
  let Φ : ℝ → ℝ≥0∞ := (Ioi (0 : ℝ)).indicator φ
  have hΦ_sub : Measurable (fun t : ℝ ↦ Φ (t - a)) :=
    (hφ.indicator measurableSet_Ioi).comp (by fun_prop)
  have h_ind : ∀ t : ℝ,
      (Ioi (0 : ℝ)).indicator (fun t ↦ if a < t then φ (t - a) else 0) t = Φ (t - a) := fun t ↦ by
    by_cases hat : a < t
    · simp [Φ, ha.trans_lt hat, sub_pos.mpr hat, hat]
    · have hta0 : t - a ∉ Ioi (0 : ℝ) := by rw [mem_Ioi, not_lt]; linarith [not_lt.mp hat]
      simp [Φ, hat, hta0]
  rw [← lintegral_indicator measurableSet_Ioi]
  simp_rw [h_ind]
  have htrans : (∫⁻ t : ℝ, Φ (t - a) ∂volume) = ∫⁻ s : ℝ, Φ s ∂volume := by
    conv_lhs => rw [← map_add_left_eq_self volume a]
    rw [lintegral_map hΦ_sub (by fun_prop)]
    exact lintegral_congr fun s ↦ by rw [add_sub_cancel_left]
  exact htrans.trans (lintegral_indicator measurableSet_Ioi φ)

private lemma integral_Ioi_ite_sub_eq {a : ℝ} (ha : 0 ≤ a) (φ : ℝ → ℝ) (hφ : Measurable φ) :
    (∫ t in Ioi (0 : ℝ), if a < t then φ (t - a) else 0) = ∫ s in Ioi (0 : ℝ), φ s := by
  let Φ : ℝ → ℝ := (Ioi (0 : ℝ)).indicator φ
  have hΦ_sub : Measurable (fun t : ℝ ↦ Φ (t - a)) :=
    (hφ.indicator measurableSet_Ioi).comp (by fun_prop)
  have h_ind : ∀ t : ℝ,
      (Ioi (0 : ℝ)).indicator (fun t ↦ if a < t then φ (t - a) else 0) t = Φ (t - a) := fun t ↦ by
    by_cases hat : a < t
    · simp [Φ, ha.trans_lt hat, sub_pos.mpr hat, hat]
    · have hta0 : t - a ∉ Ioi (0 : ℝ) := by rw [mem_Ioi, not_lt]; linarith [not_lt.mp hat]
      simp [Φ, hat, hta0]
  rw [← integral_indicator measurableSet_Ioi]
  simp_rw [h_ind]
  have htrans : (∫ t : ℝ, Φ (t - a) ∂volume) = ∫ s : ℝ, Φ s ∂volume := by
    conv_lhs => rw [← map_add_left_eq_self volume a]
    rw [integral_map (by fun_prop : Measurable fun x : ℝ ↦ a + x).aemeasurable
      hΦ_sub.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun s ↦ by dsimp only; rw [add_sub_cancel_left])
  exact htrans.trans (integral_indicator measurableSet_Ioi)

private lemma setIntegral_Ioi_eq_Ioi_zero_ite {a : ℝ} (ha : 0 ≤ a) (f : ℝ → ℝ) :
    (∫ x in Ioi a, f x) = ∫ x in Ioi (0 : ℝ), if a < x then f x else 0 := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : a < x
  · simp [hx, ha.trans_lt hx]
  · by_cases hx0 : x ∈ Ioi (0 : ℝ) <;> simp [hx, hx0]

private lemma ae_sub_left_mem_of_ae_restrict {s : Set ℝ} (hs : MeasurableSet s)
    {g g₁ : ℝ → ℝ} (hg : g =ᵐ[volume.restrict s] g₁) (t : ℝ) :
    ∀ᵐ η ∂volume, t - η ∈ s → g (t - η) = g₁ (t - η) := by
  have hg_null : volume {x : ℝ | ¬ (x ∈ s → g x = g₁ x)} = 0 := by
    rw [← ae_iff]; exact (ae_restrict_iff' hs).mp hg
  obtain ⟨N, hN_sub, hN_meas, hN_vol⟩ := exists_measurable_superset_of_null hg_null
  have hmeas_sub : Measurable (fun η : ℝ ↦ t - η) := by fun_prop
  have hpre : volume ((fun η : ℝ ↦ t - η) ⁻¹' N) = 0 := by
    rw [← Measure.map_apply hmeas_sub hN_meas, map_sub_left_volume_eq_self t, hN_vol]
  have hnotN : ∀ᵐ η ∂volume, η ∉ (fun η : ℝ ↦ t - η) ⁻¹' N := by
    simp only [ae_iff, not_not]; exact hpre
  filter_upwards [hnotN] with η hηN hmem
  by_contra hne
  exact hηN (hN_sub fun h ↦ hne (h hmem))

private lemma posConvolution_congr_ae_Ioi {f f₁ g g₁ : ℝ → ℝ}
    (hf : f =ᵐ[volume.restrict (Ioi 0)] f₁) (hg : g =ᵐ[volume.restrict (Ioi 0)] g₁)
    {t : ℝ} (ht : 0 < t) :
    MeasureTheory.posConvolution f g (ContinuousLinearMap.mul ℝ ℝ) volume t =
      MeasureTheory.posConvolution f₁ g₁ (ContinuousLinearMap.mul ℝ ℝ) volume t := by
  rw [posConvolution_mul_eq_intervalIntegral_swap_of_nonneg f g ht.le,
    posConvolution_mul_eq_intervalIntegral_swap_of_nonneg f₁ g₁ ht.le]
  refine intervalIntegral.integral_congr_ae ?_
  have hg_ae : ∀ᵐ u ∂volume, u ∈ Ioi (0 : ℝ) → g u = g₁ u :=
    (ae_restrict_iff' measurableSet_Ioi).mp hg
  filter_upwards [hg_ae, ae_sub_left_mem_of_ae_restrict measurableSet_Ioi hf t,
    Ioo_ae_eq_Ioc] with u hgu hfu hIoo hu_mem
  rw [uIoc_of_le ht.le] at hu_mem
  have hu_Ioo : u ∈ Ioo (0 : ℝ) t := hIoo.mpr hu_mem
  rw [hfu (sub_pos.mpr hu_Ioo.2), hgu hu_Ioo.1]

/-- Real Laplace convolution theorem: if $f, g : \mathbb{R} \to \mathbb{R}$ are strongly measurable
a.e. on $(0, \infty)$ and $t \mapsto e^{-p t} f(t)$, $t \mapsto e^{-p t} g(t)$ are integrable on
$(0, \infty)$, then $t \mapsto e^{-p t} (f *_+ g)(t)$ is integrable on $(0, \infty)$ and
$\mathcal{L}_{\mathbb{R}}\{f *_+ g\}(p) =
\mathcal{L}_{\mathbb{R}}\{f\}(p)\,\mathcal{L}_{\mathbb{R}}\{g\}(p)$. -/
theorem realLaplaceTransform_posConvolution {f g : ℝ → ℝ} {p : ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hf : IntegrableOn (fun t ↦ Real.exp (-p * t) * f t) (Ioi 0))
    (hg : IntegrableOn (fun t ↦ Real.exp (-p * t) * g t) (Ioi 0)) :
    IntegrableOn (fun t ↦ Real.exp (-p * t) *
      MeasureTheory.posConvolution f g (ContinuousLinearMap.mul ℝ ℝ) volume t) (Ioi 0) ∧
      realLaplaceTransform
        (MeasureTheory.posConvolution f g (ContinuousLinearMap.mul ℝ ℝ) volume) p =
        realLaplaceTransform f p * realLaplaceTransform g p := by
  let f₁ : ℝ → ℝ := hf_meas.mk f
  let g₁ : ℝ → ℝ := hg_meas.mk g
  let F : ℝ → ℝ := fun s ↦ Real.exp (-p * s) * f₁ s
  let G : ℝ → ℝ := fun u ↦ Real.exp (-p * u) * g₁ u
  have hF_meas : Measurable F :=
    (by fun_prop : Continuous fun s ↦ Real.exp (-p * s)).measurable.mul
      hf_meas.stronglyMeasurable_mk.measurable
  have hG_meas : Measurable G :=
    (by fun_prop : Continuous fun u ↦ Real.exp (-p * u)).measurable.mul
      hg_meas.stronglyMeasurable_mk.measurable
  have hF_int : IntegrableOn F (Ioi 0) :=
    hf.congr (hf_meas.ae_eq_mk.mono fun s hs ↦ by
      change Real.exp (-p * s) * f s = Real.exp (-p * s) * f₁ s; rw [hs])
  have hG_int : IntegrableOn G (Ioi 0) :=
    hg.congr (hg_meas.ae_eq_mk.mono fun u hu ↦ by
      change Real.exp (-p * u) * g u = Real.exp (-p * u) * g₁ u; rw [hu])
  let K : ℝ × ℝ → ℝ := fun q ↦ if q.2 < q.1 then F (q.1 - q.2) * G q.2 else 0
  have hK_meas : Measurable K :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      ((hF_meas.comp (measurable_fst.sub measurable_snd)).mul (hG_meas.comp measurable_snd))
      measurable_const
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hK_int : Integrable K (μ.prod μ) := by
    refine ⟨hK_meas.aestronglyMeasurable, ?_⟩
    change (∫⁻ q : ℝ × ℝ, ‖K q‖ₑ ∂(μ.prod μ)) < ⊤
    rw [lintegral_prod_symm _ hK_meas.eNorm.aemeasurable]
    have hinner : ∀ u ∈ Ioi (0 : ℝ),
        (∫⁻ t : ℝ, ‖K (t, u)‖ₑ ∂μ) = (∫⁻ s : ℝ, ‖F s‖ₑ ∂μ) * ‖G u‖ₑ := fun u hu ↦ by
      have h_eq : (∫⁻ t : ℝ, ‖K (t, u)‖ₑ ∂μ) =
          ∫⁻ t in Ioi (0 : ℝ), if u < t then ‖F (t - u)‖ₑ * ‖G u‖ₑ else 0 :=
        lintegral_congr fun t ↦ by by_cases hut : u < t <;> simp [K, hut, eNorm_mul]
      rw [h_eq, lintegral_Ioi_ite_sub_eq (mem_Ioi.mp hu).le _ (hF_meas.eNorm.mul_const _)]
      exact lintegral_mul_const _ hF_meas.eNorm
    have hcongr : (fun u : ℝ ↦ ∫⁻ t : ℝ, ‖K (t, u)‖ₑ ∂μ) =ᵐ[μ]
        fun u : ℝ ↦ (∫⁻ s : ℝ, ‖F s‖ₑ ∂μ) * ‖G u‖ₑ :=
      (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hinner)
    rw [lintegral_congr_ae hcongr, lintegral_const_mul _ hG_meas.eNorm]
    exact ENNReal.mul_lt_top hF_int.hasFiniteIntegral hG_int.hasFiniteIntegral
  have h_row : ∀ t ∈ Ioi (0 : ℝ), (∫ u : ℝ, K (t, u) ∂μ) =
      Real.exp (-p * t) *
        MeasureTheory.posConvolution f g (ContinuousLinearMap.mul ℝ ℝ) volume t := fun t ht ↦ by
    have ht_pos : 0 < t := mem_Ioi.mp ht
    rw [posConvolution_congr_ae_Ioi hf_meas.ae_eq_mk hg_meas.ae_eq_mk ht_pos,
      posConvolution_mul_eq_intervalIntegral_swap_of_nonneg f₁ g₁ ht_pos.le,
      ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ht_pos.le,
      integral_Ioc_eq_integral_Ioo]
    have h_ind_eq : ∀ u ∈ Ioi (0 : ℝ),
        K (t, u) = (Ioo (0 : ℝ) t).indicator
          (fun u ↦ Real.exp (-p * t) * (f₁ (t - u) * g₁ u)) u := fun u hu ↦ by
      by_cases hut : u < t
      · have hu_mem : u ∈ Ioo (0 : ℝ) t := ⟨mem_Ioi.mp hu, hut⟩
        simp only [K, hut, ↓reduceIte, indicator_of_mem hu_mem, F, G]
        rw [← mul_assoc, mul_comm (Real.exp (-p * (t - u)) * f₁ (t - u)) (Real.exp (-p * u)),
          ← mul_assoc, ← mul_assoc, ← Real.exp_add, show -p * u + -p * (t - u) = -p * t by ring]
      · have hu_notMem : u ∉ Ioo (0 : ℝ) t := fun h ↦ hut h.2
        simp [K, hut, hu_notMem]
    dsimp only [μ]
    rw [setIntegral_congr_fun measurableSet_Ioi h_ind_eq, ← integral_indicator measurableSet_Ioi,
      indicator_indicator, inter_eq_self_of_subset_right Ioo_subset_Ioi_self,
      integral_indicator measurableSet_Ioo]
  have hint_row : IntegrableOn (fun t : ℝ ↦ ∫ u : ℝ, K (t, u) ∂μ) (Ioi 0) :=
    hK_int.integral_prod_left
  refine ⟨hint_row.congr_fun h_row measurableSet_Ioi, ?_⟩
  have h_col : ∀ u ∈ Ioi (0 : ℝ), (∫ t : ℝ, K (t, u) ∂μ) =
      (∫ s : ℝ, F s ∂μ) * G u := fun u hu ↦ by
    have h_eq : (∫ t : ℝ, K (t, u) ∂μ) =
        ∫ t in Ioi (0 : ℝ), if u < t then F (t - u) * G u else 0 := rfl
    rw [h_eq, integral_Ioi_ite_sub_eq (mem_Ioi.mp hu).le _ (hF_meas.mul_const _)]
    exact integral_mul_const (G u) F
  rw [realLaplaceTransform_def]
  calc (∫ t in Ioi (0 : ℝ), Real.exp (-p * t) *
        MeasureTheory.posConvolution f g (ContinuousLinearMap.mul ℝ ℝ) volume t)
      = ∫ t : ℝ, (∫ u : ℝ, K (t, u) ∂μ) ∂μ :=
        setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ (h_row t ht).symm
    _ = ∫ u : ℝ, (∫ t : ℝ, K (t, u) ∂μ) ∂μ := integral_integral_swap hK_int
    _ = ∫ u : ℝ, (∫ s : ℝ, F s ∂μ) * G u ∂μ := setIntegral_congr_fun measurableSet_Ioi h_col
    _ = (∫ s : ℝ, F s ∂μ) * ∫ u : ℝ, G u ∂μ := integral_const_mul _ _
    _ = realLaplaceTransform f p * realLaplaceTransform g p := by
        rw [realLaplaceTransform_congr_ae hf_meas.ae_eq_mk p,
          realLaplaceTransform_congr_ae hg_meas.ae_eq_mk p,
          realLaplaceTransform_def, realLaplaceTransform_def]

/-- Unilateral real Laplace transform of the constant function $1$ on $(0, \infty)$ for $p > 0$. -/
theorem realLaplaceTransform_one {p : ℝ} (hp : 0 < p) :
    realLaplaceTransform (fun _ ↦ (1 : ℝ)) p = p⁻¹ := by
  rw [realLaplaceTransform_def]
  have hcongr : (∫ t in Ioi (0 : ℝ), Real.exp (-p * t) * (1 : ℝ)) =
      ∫ t in Ioi (0 : ℝ), t ^ ((1 : ℝ) - 1) * Real.exp (-(p * t)) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      rw [sub_self, Real.rpow_zero, one_mul, mul_one, neg_mul]
  rw [hcongr, Real.integral_rpow_mul_exp_neg_mul_Ioi zero_lt_one hp, Real.Gamma_one,
    Real.rpow_one, one_div, mul_one]

/-- Fundamental-theorem derivative Laplace transform: if $g : \mathbb{R} \to \mathbb{R}$ is
strongly measurable a.e. on $(0, \infty)$, interval-integrable on $[0, t]$ for all $t \ge 0$, and
satisfies $(t \mapsto e^{-p t} g(t)) \in L^1(0, \infty)$ with $p > 0$, and if
$f(t) = c_0 + \int_0^t g(\tau)\,d\tau$ for $t > 0$, then
$(t \mapsto e^{-p t} f(t)) \in L^1(0, \infty)$ and
$\mathcal{L}_{\mathbb{R}}\{f\}(p) = (\mathcal{L}_{\mathbb{R}}\{g\}(p) + c_0) / p$. -/
theorem realLaplaceTransform_add_intervalIntegral {f g : ℝ → ℝ} {c₀ p : ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hg_int : ∀ t ≥ (0 : ℝ), IntervalIntegrable g volume 0 t)
    (hg : IntegrableOn (fun t ↦ Real.exp (-p * t) * g t) (Ioi 0))
    (hp : 0 < p)
    (hf : ∀ t > (0 : ℝ), f t = c₀ + ∫ τ in (0 : ℝ)..t, g τ) :
    IntegrableOn (fun t ↦ Real.exp (-p * t) * f t) (Ioi 0) ∧
      realLaplaceTransform f p = (realLaplaceTransform g p + c₀) / p := by
  have h1_int : IntegrableOn (fun t ↦ Real.exp (-p * t) * (1 : ℝ)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 hp).congr_fun (fun t _ ↦ (mul_one _).symm) measurableSet_Ioi
  obtain ⟨hconv_int, hconv_eq⟩ := realLaplaceTransform_posConvolution hg_meas
    aestronglyMeasurable_const hg h1_int
  have hconv_eqOn : EqOn (fun t ↦ ∫ τ in (0 : ℝ)..t, g τ)
      (MeasureTheory.posConvolution g (fun _ ↦ (1 : ℝ)) (ContinuousLinearMap.mul ℝ ℝ) volume)
      (Ioi 0) := fun t ht ↦ by
    have ht0 : 0 < t := mem_Ioi.mp ht
    dsimp only
    rw [posConvolution_mul_apply_of_pos g (fun _ ↦ 1) ht0]
    have hadd0 : (∫ τ in (0 : ℝ)..t, g τ) = ∫ τ in (0 : ℝ)..t, (g τ + 0) := by
      rw [intervalIntegral.integral_add (hg_int t ht0.le) intervalIntegrable_const,
        intervalIntegral.integral_zero, add_zero]
    rw [hadd0]
    exact intervalIntegral.integral_congr fun τ _ ↦ by simp
  let G : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, g τ
  have hG_int : IntegrableOn (fun t ↦ Real.exp (-p * t) * G t) (Ioi 0) :=
    hconv_int.congr_fun (fun t ht ↦ by simp only [G, hconv_eqOn ht]) measurableSet_Ioi
  have hc₀_int' : IntegrableOn (fun t ↦ c₀ * (Real.exp (-p * t) * (1 : ℝ))) (Ioi 0) :=
    h1_int.const_mul c₀
  have hc₀_int : IntegrableOn (fun t ↦ Real.exp (-p * t) * c₀) (Ioi 0) :=
    hc₀_int'.congr_fun (fun t _ ↦ by ring) measurableSet_Ioi
  have hf_int : IntegrableOn (fun t ↦ Real.exp (-p * t) * f t) (Ioi 0) := by
    refine (hc₀_int.add hG_int).congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    dsimp only [Pi.add_apply, G]; rw [hf t (mem_Ioi.mp ht), mul_add]
  refine ⟨hf_int, ?_⟩
  have hf_eqOn : EqOn f ((fun _ ↦ c₀) + G) (Ioi 0) := fun t ht ↦ hf t (mem_Ioi.mp ht)
  rw [realLaplaceTransform_congr hf_eqOn p, realLaplaceTransform_add hc₀_int hG_int]
  have hc₀_lap : realLaplaceTransform (fun _ ↦ c₀) p = c₀ * p⁻¹ := by
    have h1 := realLaplaceTransform_const_mul c₀ (fun _ ↦ (1 : ℝ)) p
    simp only [mul_one] at h1; rw [h1, realLaplaceTransform_one hp]
  have hG_lap : realLaplaceTransform G p = realLaplaceTransform g p * p⁻¹ := by
    rw [realLaplaceTransform_congr hconv_eqOn p, hconv_eq, realLaplaceTransform_one hp]
  rw [hc₀_lap, hG_lap]; ring

end ConvolutionAndAntiderivative

section PowerLawAndErfcKernels

/-- Unilateral real Laplace transform of $t \mapsto t^\alpha$ on $(0, \infty)$ for $\alpha > -1$ and
$p > 0$. -/
theorem realLaplaceTransform_rpow {α p : ℝ} (hα : -1 < α) (hp : 0 < p) :
    realLaplaceTransform (fun t ↦ t ^ α) p = Real.Gamma (α + 1) / p ^ (α + 1) := by
  rw [realLaplaceTransform_def, ← integral_exp_neg_mul_rpow_Ioi hα hp]
  exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by rw [neg_mul]

/-- Unilateral real Laplace transform of $t \mapsto (\pi t)^{-1/2}$ on $(0, \infty)$ for $p > 0$,
expressed as $p^{-1/2}$. -/
theorem realLaplaceTransform_inv_sqrt_pi {p : ℝ} (hp : 0 < p) :
    realLaplaceTransform (fun t ↦ (Real.sqrt (Real.pi * t))⁻¹) p = p ^ (-1 / 2 : ℝ) := by
  have hcongr : EqOn (fun t ↦ (Real.sqrt (Real.pi * t))⁻¹)
      (fun t ↦ (Real.sqrt Real.pi)⁻¹ * t ^ (-1 / 2 : ℝ)) (Ioi 0) := fun t ht ↦ by
    dsimp only; rw [Real.sqrt_mul Real.pi_pos.le t, mul_inv]
    nth_rw 2 [Real.sqrt_eq_rpow]
    rw [← Real.rpow_neg (mem_Ioi.mp ht).le]; norm_num
  rw [realLaplaceTransform_congr hcongr p, realLaplaceTransform_const_mul,
    realLaplaceTransform_rpow (α := (-1 / 2 : ℝ)) (by norm_num) hp]
  have hhalf : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  have hneg : (-1 / 2 : ℝ) = -(1 / 2) := by norm_num
  rw [hhalf, Real.Gamma_one_half_eq, hneg, Real.rpow_neg hp.le]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hpi]

/-- Unilateral real Laplace transform of $t \mapsto (\pi t)^{-1/2}$ on $(0, \infty)$ for $p > 0$,
expressed as $(\sqrt{p})^{-1}$. -/
theorem realLaplaceTransform_inv_sqrt_pi_eq_inv_sqrt {p : ℝ} (hp : 0 < p) :
    realLaplaceTransform (fun t ↦ (Real.sqrt (Real.pi * t))⁻¹) p = (Real.sqrt p)⁻¹ := by
  rw [realLaplaceTransform_inv_sqrt_pi hp, Real.sqrt_eq_rpow, ← Real.rpow_neg hp.le]; norm_num

/-- Unilateral real Laplace transform of $t \mapsto \sqrt{t / \pi}$ on $(0, \infty)$ for $p > 0$,
evaluated to $(2 p \sqrt{p})^{-1}$. -/
theorem realLaplaceTransform_sqrt_div_pi {p : ℝ} (hp : 0 < p) :
    realLaplaceTransform (fun t ↦ Real.sqrt (t / Real.pi)) p = (2 * p * Real.sqrt p)⁻¹ := by
  have hcongr : EqOn (fun t ↦ Real.sqrt (t / Real.pi))
      (fun t ↦ (Real.sqrt Real.pi)⁻¹ * t ^ (1 / 2 : ℝ)) (Ioi 0) := fun t _ ↦ by
    dsimp only; rw [Real.sqrt_div' t Real.pi_pos.le, Real.sqrt_eq_rpow, div_eq_inv_mul]
  rw [realLaplaceTransform_congr hcongr p, realLaplaceTransform_const_mul,
    realLaplaceTransform_rpow (α := (1 / 2 : ℝ)) (by norm_num) hp,
    Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq,
    Real.rpow_add hp, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsp : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  field_simp [hpi, hp.ne', hsp]

private lemma erfc_eq_integral_Ioi {x : ℝ} (hx : 0 ≤ x) :
    TauCeti.Real.erfc x = (2 / Real.sqrt Real.pi) * ∫ y in Ioi x, Real.exp (-y ^ 2) := by
  have hint : IntegrableOn (fun y : ℝ ↦ Real.exp (-y ^ 2)) (Ioi 0) := by
    simpa only [neg_one_mul] using (integrable_exp_neg_mul_sq one_pos).integrableOn
  have hsplit : (∫ y in (0 : ℝ)..x, Real.exp (-y ^ 2)) + (∫ y in Ioi x, Real.exp (-y ^ 2)) =
      ∫ y in Ioi (0 : ℝ), Real.exp (-y ^ 2) := by
    rw [intervalIntegral.integral_of_le hx,
      ← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hx)),
      Ioc_union_Ioi_eq_Ioi hx]
  have hgauss : (∫ y in Ioi (0 : ℝ), Real.exp (-y ^ 2)) = Real.sqrt Real.pi / 2 := by
    simpa only [neg_one_mul, div_one] using integral_gaussian_Ioi 1
  rw [hgauss] at hsplit
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hmul : (2 / Real.sqrt Real.pi) * ((∫ y in (0 : ℝ)..x, Real.exp (-y ^ 2)) +
      ∫ y in Ioi x, Real.exp (-y ^ 2)) = 1 := by rw [hsplit]; field_simp [hpi]
  rw [TauCeti.Real.erfc_def, TauCeti.Real.erf_def]
  linarith [mul_add (2 / Real.sqrt Real.pi) (∫ y in (0 : ℝ)..x, Real.exp (-y ^ 2))
    (∫ y in Ioi x, Real.exp (-y ^ 2))]

private lemma integral_Ioi_exp_neg_sq_sub_div_sq {β : ℝ} (hβ : 0 < β) :
    ∫ y in Ioi (0 : ℝ), Real.exp (-y ^ 2 - β ^ 2 / y ^ 2) =
      (Real.sqrt Real.pi / 2) * Real.exp (-2 * β) := by
  let g : ℝ → ℝ := fun y ↦ Real.exp (-y ^ 2 - β ^ 2 / y ^ 2)
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi 0)) :=
    ContinuousOn.aestronglyMeasurable (fun y hy ↦ (Real.continuous_exp.continuousAt.comp
      ((continuousAt_id.pow 2).neg.sub (continuousAt_const.div (continuousAt_id.pow 2)
        (pow_ne_zero 2 (mem_Ioi.mp hy).ne')))).continuousWithinAt) measurableSet_Ioi
  have hg_int : IntegrableOn g (Ioi 0) := by
    have hgauss : IntegrableOn (fun y : ℝ ↦ Real.exp (-y ^ 2)) (Ioi 0) := by
      simpa only [neg_one_mul] using (integrable_exp_neg_mul_sq one_pos).integrableOn
    refine hgauss.mono' hg_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (sub_le_self _ (by positivity))
  let φ : ℝ → ℝ := fun u ↦ β / u
  have hφ_inj : InjOn φ (Ioi 0) := fun u₁ hu₁ u₂ hu₂ h ↦
    (mul_right_injective₀ hβ.ne'
      ((div_eq_div_iff (mem_Ioi.mp hu₁).ne' (mem_Ioi.mp hu₂).ne').mp h)).symm
  have hφ_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (-β / u ^ 2) (Ioi 0) u := fun u hu ↦ by
    have hd : HasDerivAt (fun u : ℝ ↦ β * u⁻¹) (-β / u ^ 2) u := by
      simpa [neg_div, div_eq_mul_inv] using (hasDerivAt_inv (mem_Ioi.mp hu).ne').const_mul β
    exact (hd.congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ (div_eq_mul_inv β x).symm)).hasDerivWithinAt
  have hφ_img : φ '' Ioi 0 = Ioi (0 : ℝ) := by
    ext y; simp only [mem_image, mem_Ioi, φ]
    exact ⟨fun ⟨u, hu, hy⟩ ↦ hy ▸ div_pos hβ hu,
      fun hy ↦ ⟨β / y, div_pos hβ hy, by field_simp [hy.ne']⟩⟩
  have hφ_pt : EqOn (fun u ↦ |-β / u ^ 2| • g (φ u)) (fun u ↦ (β / u ^ 2) * g u) (Ioi 0) :=
    fun u hu ↦ by
      have hu_pos : 0 < u := mem_Ioi.mp hu
      dsimp only
      rw [smul_eq_mul, abs_div, abs_neg, abs_of_pos hβ, abs_of_pos (sq_pos_of_pos hu_pos)]
      congr 1; dsimp only [g, φ]; congr 1; field_simp [hβ.ne', hu_pos.ne']; ring
  have h_inv_eq : (∫ y in Ioi (0 : ℝ), g y) = ∫ u in Ioi (0 : ℝ), (β / u ^ 2) * g u := by
    have h_ch := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ_deriv hφ_inj g
    rw [hφ_img] at h_ch; exact h_ch.trans (setIntegral_congr_fun measurableSet_Ioi hφ_pt)
  have h_inv_int : IntegrableOn (fun u : ℝ ↦ (β / u ^ 2) * g u) (Ioi 0) := by
    have hg_img : IntegrableOn g (φ '' Ioi 0) := by rw [hφ_img]; exact hg_int
    have h_ch := (integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Ioi hφ_deriv hφ_inj g).mp hg_img
    exact (h_ch : IntegrableOn (fun u ↦ |-β / u ^ 2| • g (φ u)) (Ioi 0) volume).congr_fun
      hφ_pt measurableSet_Ioi
  let ψ : ℝ → ℝ := fun u ↦ u - β / u
  have hψ_inj : InjOn ψ (Ioi 0) := fun u₁ hu₁ u₂ hu₂ h ↦ by
    dsimp [ψ] at h
    rcases lt_trichotomy u₁ u₂ with hlt | rfl | hgt
    · linarith [div_lt_div_of_pos_left hβ (mem_Ioi.mp hu₁) hlt]
    · rfl
    · linarith [div_lt_div_of_pos_left hβ (mem_Ioi.mp hu₂) hgt]
  have hψ_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt ψ (1 + β / u ^ 2) (Ioi 0) u := fun u hu ↦ by
    have hd : HasDerivAt (fun u : ℝ ↦ u - β * u⁻¹) (1 + β / u ^ 2) u := by
      simpa [sub_neg_eq_add, div_eq_mul_inv] using
        (hasDerivAt_id u).fun_sub ((hasDerivAt_inv (mem_Ioi.mp hu).ne').const_mul β)
    exact (hd.congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by simp [ψ, div_eq_mul_inv])).hasDerivWithinAt
  have hψ_img : ψ '' Ioi 0 = univ := by
    rw [eq_univ_iff_forall]; intro w
    let u : ℝ := (w + Real.sqrt (w ^ 2 + 4 * β)) / 2
    have habs_lt : |w| < Real.sqrt (w ^ 2 + 4 * β) := by
      rw [← Real.sqrt_sq_eq_abs w]; exact Real.sqrt_lt_sqrt (sq_nonneg w) (by linarith)
    have hu_pos : 0 < u := by have hle : -w ≤ |w| := neg_le_abs w; dsimp [u]; linarith
    refine ⟨u, hu_pos, ?_⟩; dsimp [ψ]
    have hsq : Real.sqrt (w ^ 2 + 4 * β) ^ 2 = w ^ 2 + 4 * β := Real.sq_sqrt (by positivity)
    have hquad : u ^ 2 - w * u - β = 0 := by
      dsimp [u]
      calc ((w + Real.sqrt (w ^ 2 + 4 * β)) / 2) ^ 2 -
            w * ((w + Real.sqrt (w ^ 2 + 4 * β)) / 2) - β
          = (Real.sqrt (w ^ 2 + 4 * β) ^ 2 - w ^ 2 - 4 * β) / 4 := by ring
        _ = 0 := by rw [hsq]; ring
    field_simp [hu_pos.ne']; linarith
  have h_w_eq : (∫ u in Ioi (0 : ℝ), (1 + β / u ^ 2) * Real.exp (-(u - β / u) ^ 2)) =
      Real.sqrt Real.pi := by
    have h_ch := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hψ_deriv hψ_inj
      (fun w : ℝ ↦ Real.exp (-w ^ 2))
    rw [hψ_img, setIntegral_univ] at h_ch
    have hgauss : (∫ w : ℝ, Real.exp (-w ^ 2)) = Real.sqrt Real.pi := by
      simpa only [neg_one_mul, div_one] using integral_gaussian 1
    rw [hgauss] at h_ch; rw [h_ch]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    rw [smul_eq_mul, abs_of_pos (by have := mem_Ioi.mp hu; positivity : 0 < 1 + β / u ^ 2)]
  have h_sum : 2 * ∫ y in Ioi (0 : ℝ), g y = Real.exp (-2 * β) * Real.sqrt Real.pi := by
    have h2 : 2 * ∫ y in Ioi (0 : ℝ), g y =
        (∫ u in Ioi (0 : ℝ), g u) + (∫ u in Ioi (0 : ℝ), (β / u ^ 2) * g u) := by
      rw [← h_inv_eq, two_mul]
    rw [h2, ← integral_add hg_int h_inv_int]
    have h_pull : (∫ u in Ioi (0 : ℝ), (g u + (β / u ^ 2) * g u)) =
        ∫ u in Ioi (0 : ℝ), Real.exp (-2 * β) *
          ((1 + β / u ^ 2) * Real.exp (-(u - β / u) ^ 2)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      have hu_ne : u ≠ 0 := (mem_Ioi.mp hu).ne'
      dsimp only [g]
      rw [show Real.exp (-u ^ 2 - β ^ 2 / u ^ 2) =
        Real.exp (-2 * β) * Real.exp (-(u - β / u) ^ 2) by
          rw [← Real.exp_add]; congr 1; field_simp [hu_ne]; ring]
      ring
    rw [h_pull, integral_const_mul, h_w_eq]
  linarith

private lemma integral_Ioi_tail_exp_neg_mul {a p : ℝ} (ha : 0 ≤ a) (hp : 0 < p) :
    (∫ t in Ioi a, Real.exp (-p * t)) = Real.exp (-p * a) / p := by
  rw [setIntegral_Ioi_eq_Ioi_zero_ite ha]
  have hcongr : (∫ t in Ioi (0 : ℝ), if a < t then Real.exp (-p * t) else 0) =
      ∫ t in Ioi (0 : ℝ), if a < t then Real.exp (-p * ((t - a) + a)) else 0 :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by split_ifs <;> simp [sub_add_cancel]
  have hmeas : Measurable (fun s : ℝ ↦ Real.exp (-p * (s + a))) := by fun_prop
  rw [hcongr, integral_Ioi_ite_sub_eq ha _ hmeas]
  have h_pull : (∫ s in Ioi (0 : ℝ), Real.exp (-p * (s + a))) =
      Real.exp (-p * a) * ∫ s in Ioi (0 : ℝ), Real.exp (-p * s) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by rw [← Real.exp_add]; congr 1; ring
  have h_one : (∫ s in Ioi (0 : ℝ), Real.exp (-p * s)) = p⁻¹ := by
    have h1 := realLaplaceTransform_one hp
    rw [realLaplaceTransform_def] at h1
    simpa only [mul_one] using h1
  rw [h_pull, h_one, div_eq_mul_inv]

private lemma integrableOn_ite_const_mul {b c₁ : ℝ} {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf : IntegrableOn f (Ioi 0)) :
    IntegrableOn (fun x : ℝ ↦ if b < x then c₁ * f x else 0) (Ioi 0) := by
  refine (hf.const_mul c₁).norm.mono (Measurable.ite (measurableSet_lt measurable_const
    measurable_id) (measurable_const.mul hf_meas) measurable_const).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
  by_cases hx : b < x
  · simp only [hx, ↓reduceIte, Real.norm_eq_abs, norm_mul, abs_abs, le_rfl]
  · simp only [hx, ↓reduceIte, Real.norm_eq_abs, abs_zero, norm_mul, abs_abs]
    positivity

/-- Unilateral real Laplace transform of the diffusive complementary error function kernel
$t \mapsto \mathrm{erfc}(c / (2 \sqrt{t}))$ on $(0, \infty)$ for $c \ge 0$ and $p > 0$,
evaluated to $e^{-c \sqrt{p}} / p$. -/
theorem realLaplaceTransform_erfc_div_two_sqrt {c p : ℝ} (hc : 0 ≤ c) (hp : 0 < p) :
    realLaplaceTransform (fun t ↦ TauCeti.Real.erfc (c / (2 * Real.sqrt t))) p =
      Real.exp (-c * Real.sqrt p) / p := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp only [zero_div, TauCeti.Real.erfc_zero, neg_zero, zero_mul, Real.exp_zero, one_div]
    exact realLaplaceTransform_one hp
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ → ℝ := fun t ↦ Real.exp (-p * t) * TauCeti.Real.erfc (c / (2 * Real.sqrt t))
  have hF_meas : AEStronglyMeasurable F μ := ContinuousOn.aestronglyMeasurable (fun t ht ↦
    ((Real.continuous_exp.continuousAt.comp (continuousAt_id.const_mul (-p))).mul
      (TauCeti.Real.continuous_erfc.continuousAt.comp
        (continuousAt_const.div (continuousAt_id.sqrt.const_mul 2)
          (mul_ne_zero two_ne_zero (Real.sqrt_ne_zero'.mpr (mem_Ioi.mp ht)))))).continuousWithinAt)
    measurableSet_Ioi
  have hF_nonneg : ∀ t : ℝ, 0 ≤ F t := fun t ↦
    mul_nonneg (Real.exp_pos _).le (TauCeti.Real.erfc_pos _).le
  let Φ : ℝ × ℝ → ℝ≥0∞ := fun q ↦
    ENNReal.ofReal (if c / (2 * Real.sqrt q.1) < q.2
      then Real.exp (-p * q.1) * Real.exp (-q.2 ^ 2) else 0)
  have hΦ_meas : Measurable Φ := Measurable.ennreal_ofReal (Measurable.ite
    (measurableSet_lt (measurable_const.div (measurable_const.mul measurable_fst.sqrt))
      measurable_snd)
    ((measurable_const.mul measurable_fst).exp.mul (measurable_snd.pow_const 2).neg.exp)
    measurable_const)
  have h_gauss_int : IntegrableOn (fun y : ℝ ↦ Real.exp (-y ^ 2)) (Ioi 0) := by
    simpa only [neg_one_mul] using (integrable_exp_neg_mul_sq one_pos).integrableOn
  have h_row : ∀ t ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (F t) = ENNReal.ofReal (2 / Real.sqrt Real.pi) * ∫⁻ y : ℝ, Φ (t, y) ∂μ := by
    intro t ht
    have ht_pos : 0 < t := mem_Ioi.mp ht
    have hc_div_nonneg : 0 ≤ c / (2 * Real.sqrt t) := by positivity
    have h_erfc : F t = (2 / Real.sqrt Real.pi) *
        ∫ y in Ioi (0 : ℝ), (if c / (2 * Real.sqrt t) < y
          then Real.exp (-p * t) * Real.exp (-y ^ 2) else 0) := by
      dsimp only [F]
      rw [erfc_eq_integral_Ioi hc_div_nonneg, setIntegral_Ioi_eq_Ioi_zero_ite hc_div_nonneg,
        mul_comm (Real.exp (-p * t)), mul_assoc, ← integral_mul_const]
      congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by split_ifs <;> ring
    have h_inner_int := integrableOn_ite_const_mul (b := c / (2 * Real.sqrt t))
      (c₁ := Real.exp (-p * t)) (by fun_prop) h_gauss_int
    rw [h_erfc, ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal h_inner_int
      (Eventually.of_forall fun y ↦ by dsimp only; split_ifs <;> positivity)]
  have h_col : ∀ y ∈ Ioi (0 : ℝ), (∫⁻ t : ℝ, Φ (t, y) ∂μ) =
      ENNReal.ofReal ((1 / p) * Real.exp (-y ^ 2 - (c * Real.sqrt p / 2) ^ 2 / y ^ 2)) := by
    intro y hy
    have hy_pos : 0 < y := mem_Ioi.mp hy
    let a : ℝ := c ^ 2 / (4 * y ^ 2)
    have ha_pos : 0 < a := by positivity
    have h_iff : ∀ t ∈ Ioi (0 : ℝ), c / (2 * Real.sqrt t) < y ↔ a < t := by
      intro t ht
      have ht_pos : 0 < t := mem_Ioi.mp ht
      have hst_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
      have h2y_pos : 0 < 2 * y := by positivity
      have h2st_pos : 0 < 2 * Real.sqrt t := by positivity
      have h1 : c / (2 * Real.sqrt t) < y ↔ c / (2 * y) < Real.sqrt t := by
        rw [div_lt_iff₀ h2st_pos, div_lt_iff₀ h2y_pos,
          show y * (2 * Real.sqrt t) = Real.sqrt t * (2 * y) by ring]
      have h2 : c / (2 * y) < Real.sqrt t ↔ (c / (2 * y)) ^ 2 < t :=
        ⟨fun h ↦ by simpa [Real.sq_sqrt ht_pos.le] using
          pow_lt_pow_left₀ h (by positivity) two_ne_zero, fun h ↦ Real.lt_sqrt_of_sq_lt h⟩
      rw [h1, h2, show a = (c / (2 * y)) ^ 2 by dsimp [a]; ring]
    have h_slice_int : IntegrableOn (fun t : ℝ ↦ if a < t
        then Real.exp (-p * t) * Real.exp (-y ^ 2) else 0) (Ioi 0) :=
      (integrableOn_ite_const_mul (b := a) (c₁ := Real.exp (-y ^ 2)) (by fun_prop)
        (exp_neg_integrableOn_Ioi 0 hp)).congr_fun
        (fun t _ ↦ by dsimp only; split_ifs <;> simp [mul_comm]) measurableSet_Ioi
    have h_slice_val : (∫ t in Ioi (0 : ℝ), if a < t
        then Real.exp (-p * t) * Real.exp (-y ^ 2) else 0) =
        (1 / p) * Real.exp (-y ^ 2 - (c * Real.sqrt p / 2) ^ 2 / y ^ 2) := by
      have h_eq : (∫ t in Ioi (0 : ℝ), if a < t then Real.exp (-p * t) * Real.exp (-y ^ 2) else 0) =
          (∫ t in Ioi a, Real.exp (-p * t)) * Real.exp (-y ^ 2) := by
        rw [setIntegral_Ioi_eq_Ioi_zero_ite ha_pos.le, ← integral_mul_const]
        exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by split_ifs <;> simp
      rw [h_eq, integral_Ioi_tail_exp_neg_mul ha_pos.le hp]
      have hsp : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp.le
      rw [div_eq_mul_inv, mul_right_comm, ← Real.exp_add, one_div, mul_comm p⁻¹]
      congr 2; dsimp [a]
      calc -p * (c ^ 2 / (4 * y ^ 2)) + -y ^ 2
          = -y ^ 2 - (c ^ 2 * Real.sqrt p ^ 2 / 4) / y ^ 2 := by rw [hsp]; ring
        _ = -y ^ 2 - (c * Real.sqrt p / 2) ^ 2 / y ^ 2 := by ring
    have h_lcongr : (∫⁻ t : ℝ, Φ (t, y) ∂μ) = ∫⁻ t : ℝ,
        ENNReal.ofReal (if a < t then Real.exp (-p * t) * Real.exp (-y ^ 2) else 0) ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; simp only [Φ, h_iff t ht]
    rw [h_lcongr, ← ofReal_integral_eq_lintegral_ofReal h_slice_int
      (Eventually.of_forall fun t ↦ by dsimp only; split_ifs <;> positivity), h_slice_val]
  let β : ℝ := c * Real.sqrt p / 2
  have hβ_pos : 0 < β := by positivity
  have h_y_int : IntegrableOn (fun y : ℝ ↦ (1 / p) * Real.exp (-y ^ 2 - β ^ 2 / y ^ 2))
      (Ioi 0) := by
    refine (h_gauss_int.const_mul (1 / p)).mono' (ContinuousOn.aestronglyMeasurable
      (fun y hy ↦ (continuousAt_const.mul (Real.continuous_exp.continuousAt.comp
        ((continuousAt_id.pow 2).neg.sub (continuousAt_const.div (continuousAt_id.pow 2)
          (pow_ne_zero 2 (mem_Ioi.mp hy).ne'))))).continuousWithinAt) measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (one_div_pos.mpr hp) (Real.exp_pos _))]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (sub_le_self _ (by positivity)))
      (one_div_nonneg.mpr hp.le)
  have h_total_lint : (∫⁻ t : ℝ, ENNReal.ofReal (F t) ∂μ) =
      ENNReal.ofReal (Real.exp (-c * Real.sqrt p) / p) := by
    calc (∫⁻ t : ℝ, ENNReal.ofReal (F t) ∂μ)
        = ∫⁻ t : ℝ, ENNReal.ofReal (2 / Real.sqrt Real.pi) * ∫⁻ y : ℝ, Φ (t, y) ∂μ ∂μ :=
          lintegral_congr_ae ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall h_row))
      _ = ENNReal.ofReal (2 / Real.sqrt Real.pi) * ∫⁻ y : ℝ, ∫⁻ t : ℝ, Φ (t, y) ∂μ ∂μ := by
          rw [lintegral_const_mul _ hΦ_meas.lintegral_prod_right',
            ← lintegral_prod _ hΦ_meas.aemeasurable, lintegral_prod_symm _ hΦ_meas.aemeasurable]
      _ = ENNReal.ofReal (2 / Real.sqrt Real.pi) *
            ∫⁻ y : ℝ, ENNReal.ofReal ((1 / p) * Real.exp (-y ^ 2 - β ^ 2 / y ^ 2)) ∂μ := by
          congr 1; exact lintegral_congr_ae ((ae_restrict_iff' measurableSet_Ioi).mpr
            (Eventually.of_forall h_col))
      _ = ENNReal.ofReal (2 / Real.sqrt Real.pi) *
            ENNReal.ofReal (∫ y in Ioi (0 : ℝ), (1 / p) * Real.exp (-y ^ 2 - β ^ 2 / y ^ 2)) := by
          rw [ofReal_integral_eq_lintegral_ofReal h_y_int (Eventually.of_forall fun y ↦
            mul_nonneg (one_div_nonneg.mpr hp.le) (Real.exp_pos _).le)]
      _ = ENNReal.ofReal (Real.exp (-c * Real.sqrt p) / p) := by
          rw [integral_const_mul, integral_Ioi_exp_neg_sq_sub_div_sq hβ_pos,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
          rw [show -2 * β = -c * Real.sqrt p by dsimp [β]; ring]; field_simp [hpi, hp.ne']
  have hF_int : IntegrableOn F (Ioi 0) :=
    ⟨hF_meas, by
      change (∫⁻ t : ℝ, ‖F t‖ₑ ∂μ) < ⊤
      rw [lintegral_congr fun t ↦ Real.eNorm_of_nonneg (hF_nonneg t), h_total_lint]
      exact ENNReal.ofReal_lt_top⟩
  rw [realLaplaceTransform_def]
  have h_eq := ofReal_integral_eq_lintegral_ofReal hF_int (Eventually.of_forall hF_nonneg)
  rw [h_total_lint] at h_eq
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hF_nonneg) (by positivity)).mp h_eq

end PowerLawAndErfcKernels

section VolterraRemainder

private lemma abs_posConvolution_sub_le_of_rpow_at {f f₀ g : ℝ → ℝ} {α T C M t : ℝ}
    (hα : 0 ≤ α) (ht : t ∈ Ioo (0 : ℝ) T)
    (hf_int : IntervalIntegrable (fun η ↦ f η * g (t - η)) volume 0 t)
    (hf₀_int : IntervalIntegrable (fun η ↦ f₀ η * g (t - η)) volume 0 t)
    (h_ae : ∀ᵐ η ∂volume.restrict (Ioc 0 t), |(f η - f₀ η) * g (t - η)| ≤ (C * M) * η ^ α) :
    |MeasureTheory.posConvolution f g (ContinuousLinearMap.mul ℝ ℝ) volume t -
      MeasureTheory.posConvolution f₀ g (ContinuousLinearMap.mul ℝ ℝ) volume t| ≤
      C * M / (α + 1) * t ^ (α + 1) := by
  have ht_pos : 0 < t := ht.1
  rw [posConvolution_mul_apply_of_pos f g ht_pos, posConvolution_mul_apply_of_pos f₀ g ht_pos,
    ← intervalIntegral.integral_sub hf_int hf₀_int,
    show (fun η ↦ f η * g (t - η) - f₀ η * g (t - η)) =
      fun η ↦ (f η - f₀ η) * g (t - η) by ext η; ring,
    ← Real.norm_eq_abs]
  have h_diff_int : IntervalIntegrable (fun η ↦ (f η - f₀ η) * g (t - η)) volume 0 t := by
    simpa only [sub_mul] using hf_int.sub hf₀_int
  have hrpow_int : IntervalIntegrable (fun η : ℝ ↦ (C * M) * η ^ α) volume 0 t :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul (C * M)
  calc ‖∫ η in (0 : ℝ)..t, (f η - f₀ η) * g (t - η)‖
      ≤ ∫ η in (0 : ℝ)..t, |(f η - f₀ η) * g (t - η)| :=
        intervalIntegral.norm_integral_le_integral_norm ht_pos.le
    _ ≤ ∫ η in (0 : ℝ)..t, (C * M) * η ^ α := by
        rw [intervalIntegral.integral_of_le ht_pos.le, intervalIntegral.integral_of_le ht_pos.le]
        exact integral_mono_ae h_diff_int.norm.1 hrpow_int.1 h_ae
    _ = C * M / (α + 1) * t ^ (α + 1) := by
        rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
          Real.zero_rpow (by linarith), sub_zero]; ring

/-- Short-time Volterra remainder bound: if $0 \le \alpha$, $0 < T$, $f, f_0, g$ are strongly
measurable a.e. on $(0, T)$, $|f(\eta) - f_0(\eta)| \le C \eta^\alpha$ on $(0, T)$, and
$|g(s)| \le M$ on $[0, T]$, then for every $t \in (0, T)$,
$|(f *_+ g)(t) - (f_0 *_+ g)(t)| \le \frac{C M}{\alpha + 1} t^{\alpha + 1}$. -/
theorem abs_posConvolution_sub_le_of_rpow {f f₀ g : ℝ → ℝ} {α T C M : ℝ}
    (hα : 0 ≤ α) (hT : 0 < T)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioo 0 T)))
    (hf₀_meas : AEStronglyMeasurable f₀ (volume.restrict (Ioo 0 T)))
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioo 0 T)))
    (hf_bound : ∀ η ∈ Ioo (0 : ℝ) T, |f η - f₀ η| ≤ C * η ^ α)
    (hg_bound : ∀ s ∈ Icc (0 : ℝ) T, |g s| ≤ M)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) :
    |MeasureTheory.posConvolution f g (ContinuousLinearMap.mul ℝ ℝ) volume t -
      MeasureTheory.posConvolution f₀ g (ContinuousLinearMap.mul ℝ ℝ) volume t| ≤
      C * M / (α + 1) * t ^ (α + 1) := by
  have ht_pos : 0 < t := ht.1
  let g₁ : ℝ → ℝ := hg_meas.mk g
  have h_ae : ∀ᵐ η ∂volume.restrict (Ioc 0 t), |(f η - f₀ η) * g (t - η)| ≤ (C * M) * η ^ α := by
    have hIoo : ∀ᵐ η ∂volume.restrict (Ioc 0 t), η ∈ Ioo (0 : ℝ) t := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [Ioo_ae_eq_Ioc] with η hη hIoc; exact hη.mpr hIoc
    filter_upwards [hIoo] with η hη
    have hη_Ioo : η ∈ Ioo (0 : ℝ) T := ⟨hη.1, hη.2.trans ht.2⟩
    have h_diff_nonneg : 0 ≤ C * η ^ α := (abs_nonneg _).trans (hf_bound η hη_Ioo)
    have htη_Icc : t - η ∈ Icc (0 : ℝ) T := ⟨sub_nonneg.mpr hη.2.le, by linarith [hη.1, ht.2]⟩
    rw [abs_mul]
    calc |f η - f₀ η| * |g (t - η)|
        ≤ (C * η ^ α) * |g (t - η)| := mul_le_mul_of_nonneg_right (hf_bound η hη_Ioo) (abs_nonneg _)
      _ ≤ (C * η ^ α) * M := mul_le_mul_of_nonneg_left (hg_bound (t - η) htη_Icc) h_diff_nonneg
      _ = (C * M) * η ^ α := by ring
  have h_diff_int : IntervalIntegrable (fun η ↦ (f η - f₀ η) * g (t - η)) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht_pos.le]
    have h_meas_diff : AEStronglyMeasurable (fun η ↦ f η - f₀ η) (volume.restrict (Ioc 0 t)) := by
      have hsub : Ioo (0 : ℝ) t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2.le
      exact ((hf_meas.mono_set hsub).sub (hf₀_meas.mono_set hsub)).mono_measure
        (Measure.restrict_congr_set Ioo_ae_eq_Ioc).symm.le
    have h_meas_g : AEStronglyMeasurable (fun η ↦ g (t - η)) (volume.restrict (Ioc 0 t)) := by
      have hg₁_sub : AEStronglyMeasurable (fun η ↦ g₁ (t - η)) (volume.restrict (Ioc 0 t)) :=
        (hg_meas.stronglyMeasurable_mk.measurable.comp
          (by fun_prop : Measurable fun η : ℝ ↦ t - η)).aestronglyMeasurable
      refine hg₁_sub.congr ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [ae_sub_left_mem_of_ae_restrict measurableSet_Ioo hg_meas.ae_eq_mk t,
        Ioo_ae_eq_Ioc] with η hη_eq hIoo hIoc
      have hη_Ioo : η ∈ Ioo (0 : ℝ) t := hIoo.mpr hIoc
      exact (hη_eq ⟨sub_pos.mpr hη_Ioo.2, by linarith [hη_Ioo.1, ht.2]⟩).symm
    have hrpow : IntegrableOn (fun η : ℝ ↦ (C * M) * η ^ α) (Ioc 0 t) :=
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul (C * M)).1
    refine hrpow.mono' (h_meas_diff.mul h_meas_g) ?_
    filter_upwards [h_ae] with η hη; simpa only [Real.norm_eq_abs] using hη
  classical
  by_cases hf_int : IntervalIntegrable (fun η ↦ f η * g (t - η)) volume 0 t
  · have hf₀_int : IntervalIntegrable (fun η ↦ f₀ η * g (t - η)) volume 0 t := by
      rw [show (fun η ↦ f₀ η * g (t - η)) =
        fun η ↦ f η * g (t - η) - (f η - f₀ η) * g (t - η) by ext η; ring]
      exact hf_int.sub h_diff_int
    exact abs_posConvolution_sub_le_of_rpow_at hα ht hf_int hf₀_int h_ae
  · have hf₀_not_int : ¬ IntervalIntegrable (fun η ↦ f₀ η * g (t - η)) volume 0 t := by
      intro hf₀_int; apply hf_int
      rw [show (fun η ↦ f η * g (t - η)) =
        fun η ↦ f₀ η * g (t - η) + (f η - f₀ η) * g (t - η) by ext η; ring]
      exact hf₀_int.add h_diff_int
    rw [posConvolution_mul_apply_of_pos f g ht_pos, posConvolution_mul_apply_of_pos f₀ g ht_pos,
      intervalIntegral.integral_undef hf_int, intervalIntegral.integral_undef hf₀_not_int,
      sub_zero, abs_zero]
    have hC : 0 ≤ C := nonneg_of_mul_nonneg_left
      ((abs_nonneg (f t - f₀ t)).trans (hf_bound t ht)) (Real.rpow_pos_of_pos ht_pos α)
    have hM : 0 ≤ M := (abs_nonneg (g 0)).trans (hg_bound 0 ⟨le_rfl, hT.le⟩)
    positivity

/-- Uniform horizon Volterra remainder bound: under the hypotheses of
`LaplaceTransform.abs_posConvolution_sub_le_of_rpow`, for every $t \in (0, T)$,
$|(f *_+ g)(t) - (f_0 *_+ g)(t)| \le \frac{C M}{\alpha + 1} T^{\alpha + 1}$. -/
theorem abs_posConvolution_sub_le_of_rpow_horizon {f f₀ g : ℝ → ℝ} {α T C M : ℝ}
    (hα : 0 ≤ α) (hT : 0 < T)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioo 0 T)))
    (hf₀_meas : AEStronglyMeasurable f₀ (volume.restrict (Ioo 0 T)))
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioo 0 T)))
    (hf_bound : ∀ η ∈ Ioo (0 : ℝ) T, |f η - f₀ η| ≤ C * η ^ α)
    (hg_bound : ∀ s ∈ Icc (0 : ℝ) T, |g s| ≤ M)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) :
    |MeasureTheory.posConvolution f g (ContinuousLinearMap.mul ℝ ℝ) volume t -
      MeasureTheory.posConvolution f₀ g (ContinuousLinearMap.mul ℝ ℝ) volume t| ≤
      C * M / (α + 1) * T ^ (α + 1) := by
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left
    ((abs_nonneg (f t - f₀ t)).trans (hf_bound t ht)) (Real.rpow_pos_of_pos ht.1 α)
  have hM : 0 ≤ M := (abs_nonneg (g 0)).trans (hg_bound 0 ⟨le_rfl, hT.le⟩)
  exact (abs_posConvolution_sub_le_of_rpow hα hT hf_meas hf₀_meas hg_meas hf_bound
    hg_bound ht).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ht.1.le ht.2.le (by linarith)) (by positivity))
end VolterraRemainder
end LaplaceTransform
