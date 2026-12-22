module

public import PaperLib.Analysis.StokesOseenExterior.DyadicBoxPaley

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral
import TauCeti.MeasureTheory.Integral.RieszPotential.Basic
import TauCeti.MeasureTheory.Integral.RieszPotential.Bounded
import TauCeti.MeasureTheory.Integral.RieszPotential.FiniteMeasure

/-!
# Gaussian Subordination and Iterated One-Dimensional Hardy–Littlewood–Sobolev Bounds

This module proves the fractional-integration half of the $d$-dimensional Lizorkin Fourier
multiplier theorem (`TauCeti.PDE.lizorkin_fourier_multiplier`):

1. **Truncated 1D Gaussian subordination kernel**: for $\beta \in (0, 1)$ and
   $\varepsilon \in (0, 1)$, the smooth integrable kernel
   $$k_{\beta, \varepsilon}(x) = (\pi^{-\beta/2} \Gamma(\beta/2))^{-1}
     \int_\varepsilon^{\varepsilon^{-1}} t^{(1-\beta)/2 - 1} e^{-\pi t x^2}\, dt$$
   is nonnegative, continuous, integrable, dominated pointwise on $\mathbb{R} \setminus \{0\}$ by
   $C_\beta |x|^{\beta - 1}$, and has Fourier transform
   $\widehat{k_{\beta, \varepsilon}}(\xi) = (\pi^{-\beta/2} \Gamma(\beta/2))^{-1}
     \int_\varepsilon^{\varepsilon^{-1}} s^{\beta/2 - 1} e^{-\pi s \xi^2}\, ds
     \uparrow |\xi|^{-\beta}$
   as $\varepsilon \to 0^+$ for every $\xi \ne 0$.
2. **Pointwise product Riesz domination**: forming $K_\varepsilon(x) = \prod_{j=0}^{d-1}
   k_{\beta,\varepsilon}(x_j)$ and applying Fubini's theorem to the convolution with
   $T_{\tilde m} \varphi$ (where $\tilde m(\xi) = (\prod_j |\xi_j|^\beta) m(\xi)$), dominated
   convergence as $\varepsilon \to 0^+$ yields the pointwise bound
   $\|T_m \varphi(x)\|_e \le C_\beta^d \cdot I_\beta^{\otimes d}(\|T_{\tilde m} \varphi\|_e)(x)$.
3. **Iterated 1D Hardy–Littlewood–Sobolev inequality**: by induction on the dimension $d$ using
   1D Hardy–Littlewood–Sobolev (`TauCeti.exists_eLpNorm_rieszPotential_le`) and Minkowski's
   integral inequality (`TauCeti.lintegral_Lp_lintegral_le` at exponent $s/q \ge 1$), the product
   Riesz potential $I_\beta^{\otimes d}$ is bounded from $L^q(\mathbb{R}^d)$ to $L^s(\mathbb{R}^d)$
   whenever $1 < q < s$ and $\beta = 1/q - 1/s$.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform NNReal SchwartzMap Topology

/-! ### Truncated Gaussian Subordination Kernel and Fourier Representation -/

section GaussianSubordination

/-- Constant in the 1D Gaussian subordination bound for the Riesz potential of order
$\beta \in (0, 1)$. -/
def subordConst (β : ℝ) : ℝ :=
  (Real.pi ^ (-(1 - β) / 2) * Real.Gamma ((1 - β) / 2)) /
    (Real.pi ^ (-β / 2) * Real.Gamma (β / 2))

theorem subordConst_pos {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) : 0 < subordConst β := by
  unfold subordConst
  have h1 : 0 < (1 - β) / 2 := by linarith
  have h2 : 0 < β / 2 := by linarith
  have hpi1 : 0 < Real.pi ^ (-(1 - β) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have hpi2 : 0 < Real.pi ^ (-β / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have hg1 : 0 < Real.Gamma ((1 - β) / 2) := Real.Gamma_pos_of_pos h1
  have hg2 : 0 < Real.Gamma (β / 2) := Real.Gamma_pos_of_pos h2
  positivity

private def subordNormFactor (β : ℝ) : ℝ :=
  (Real.pi ^ (-β / 2) * Real.Gamma (β / 2))⁻¹

private lemma subordNormFactor_pos {β : ℝ} (hβ0 : 0 < β) : 0 < subordNormFactor β := by
  unfold subordNormFactor
  have hpi : 0 < Real.pi ^ (-β / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have hg : 0 < Real.Gamma (β / 2) := Real.Gamma_pos_of_pos (by linarith)
  positivity

private lemma integrableOn_rpow_mul_exp_neg_mul_Ioi {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-(r * t))) (Set.Ioi 0) volume := by
  have hgam : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ (a - 1)) (Set.Ioi 0) volume :=
    Real.GammaIntegral_convergent ha
  have himg : (fun t : ℝ ↦ r * t) '' Set.Ioi 0 = Set.Ioi 0 := by
    ext u
    simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact mul_pos hr ht
    · intro hu; exact ⟨u / r, div_pos hu hr, mul_div_cancel₀ u hr.ne'⟩
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun s : ℝ ↦ r * s) r (Set.Ioi 0) t := fun t _ ↦ by
    simpa using ((hasDerivAt_id t).const_mul r).hasDerivWithinAt
  have hinj : Set.InjOn (fun s : ℝ ↦ r * s) (Set.Ioi 0) :=
    (mul_right_injective₀ hr.ne').injOn
  have hcomp : IntegrableOn
      (fun t : ℝ ↦ |r| • (Real.exp (-(r * t)) * (r * t) ^ (a - 1))) (Set.Ioi 0) volume := by
    rw [← integrableOn_image_iff_integrableOn_abs_deriv_smul
      (g := fun u : ℝ ↦ Real.exp (-u) * u ^ (a - 1)) measurableSet_Ioi hderiv hinj, himg]
    exact hgam
  have hscale : IntegrableOn
      (fun t : ℝ ↦ r ^ (-a) * (|r| • (Real.exp (-(r * t)) * (r * t) ^ (a - 1))))
      (Set.Ioi 0) volume :=
    hcomp.const_mul (r ^ (-a))
  refine hscale.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  dsimp only
  have ht0 : 0 < t := ht
  rw [smul_eq_mul, abs_of_pos hr, Real.mul_rpow hr.le ht0.le]
  have hr_eq : r ^ (-a) * (r * r ^ (a - 1)) = 1 := by
    rw [Real.rpow_sub hr, Real.rpow_one, mul_div_cancel₀ _ hr.ne', ← Real.rpow_add hr,
      neg_add_cancel, Real.rpow_zero]
  calc r ^ (-a) * (r * (Real.exp (-(r * t)) * (r ^ (a - 1) * t ^ (a - 1))))
      = (r ^ (-a) * (r * r ^ (a - 1))) * (t ^ (a - 1) * Real.exp (-(r * t))) := by ring
    _ = t ^ (a - 1) * Real.exp (-(r * t)) := by rw [hr_eq, one_mul]

private lemma integral_rpow_mul_exp_neg_pi_sq_Ioi {a x : ℝ} (ha : 0 < a) (hx : x ≠ 0) :
    ∫ t : ℝ in Set.Ioi 0, t ^ (a - 1) * Real.exp (-Real.pi * t * x ^ 2) ∂volume =
      Real.pi ^ (-a) * Real.Gamma a * |x| ^ (-(2 * a)) := by
  have hr : 0 < Real.pi * x ^ 2 := mul_pos Real.pi_pos (sq_pos_of_ne_zero hx)
  have heq : (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-Real.pi * t * x ^ 2)) =
      fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-((Real.pi * x ^ 2) * t)) := by
    ext t; ring_nf
  rw [heq, Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr]
  have hbase : (1 / (Real.pi * x ^ 2)) ^ a = Real.pi ^ (-a) * |x| ^ (-(2 * a)) := by
    rw [one_div, Real.inv_rpow hr.le, Real.mul_rpow Real.pi_pos.le (sq_nonneg x), mul_inv,
      ← Real.rpow_neg Real.pi_pos.le, ← sq_abs x, ← Real.rpow_natCast |x| 2,
      ← Real.rpow_mul (abs_nonneg x), ← Real.rpow_neg (abs_nonneg x)]
    norm_num
  rw [hbase]
  ring

private def subordKernel1D (β ε x : ℝ) : ℝ :=
  subordNormFactor β *
    ∫ t in Set.Icc ε ε⁻¹, t ^ ((1 - β) / 2 - 1) * Real.exp (-Real.pi * t * x ^ 2) ∂volume

private lemma subordKernel1D_nonneg {β ε : ℝ} (hβ0 : 0 < β) (hε0 : 0 < ε) (x : ℝ) :
    0 ≤ subordKernel1D β ε x := by
  refine mul_nonneg (subordNormFactor_pos hβ0).le ?_
  refine setIntegral_nonneg measurableSet_Icc fun t ht ↦ ?_
  exact mul_nonneg (Real.rpow_nonneg (hε0.le.trans ht.1) _) (Real.exp_nonneg _)

private lemma continuousOn_rpow_Icc {ε p : ℝ} (hε0 : 0 < ε) :
    ContinuousOn (fun t : ℝ ↦ t ^ p) (Set.Icc ε ε⁻¹) :=
  continuousOn_id.rpow_const fun _ ht ↦ Or.inl (lt_of_lt_of_le hε0 ht.1).ne'

private lemma continuous_subordKernel1D {β ε : ℝ} (hε0 : 0 < ε) :
    Continuous (subordKernel1D β ε) := by
  refine continuous_const.mul ?_
  refine continuous_of_dominated (bound := fun t : ℝ ↦ t ^ ((1 - β) / 2 - 1)) ?_ ?_ ?_ ?_
  · intro x
    refine ((continuousOn_rpow_Icc hε0).mul ?_).aestronglyMeasurable measurableSet_Icc
    exact (Real.continuous_exp.comp
      ((continuous_const.mul continuous_id).mul continuous_const)).continuousOn
  · intro x
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have ht0 : 0 ≤ t := hε0.le.trans ht.1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0 _) (Real.exp_nonneg _))]
    have hexp : Real.exp (-Real.pi * t * x ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ Real.pi * t * x ^ 2 := by positivity
      linarith
    calc t ^ ((1 - β) / 2 - 1) * Real.exp (-Real.pi * t * x ^ 2)
        ≤ t ^ ((1 - β) / 2 - 1) * 1 := by gcongr
      _ = t ^ ((1 - β) / 2 - 1) := mul_one _
  · exact (continuousOn_rpow_Icc hε0).integrableOn_Icc
  · filter_upwards with t
    exact continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_pow 2)))

private lemma integrable_subordKernel1D {β ε : ℝ} (hβ0 : 0 < β) (hε0 : 0 < ε) :
    Integrable (subordKernel1D β ε) volume := by
  let C : ℝ := subordNormFactor β * ∫ t in Set.Icc ε ε⁻¹, t ^ ((1 - β) / 2 - 1) ∂volume
  refine ((integrable_exp_neg_mul_sq (mul_pos Real.pi_pos hε0)).const_mul C).mono'
    (continuous_subordKernel1D hε0).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (subordKernel1D_nonneg hβ0 hε0 x)]
  unfold subordKernel1D
  dsimp only [C]
  rw [mul_assoc, ← integral_mul_const]
  refine mul_le_mul_of_nonneg_left ?_ (subordNormFactor_pos hβ0).le
  refine setIntegral_mono_on ?_ (((continuousOn_rpow_Icc hε0).integrableOn_Icc).mul_const _)
    measurableSet_Icc fun t ht ↦ ?_
  · refine ((continuousOn_rpow_Icc hε0).mul ?_).integrableOn_Icc
    exact (Real.continuous_exp.comp
      ((continuous_const.mul continuous_id).mul continuous_const)).continuousOn
  · have ht0 : 0 ≤ t := hε0.le.trans ht.1
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ht0 _)
    rw [Real.exp_le_exp]
    have hpx : 0 ≤ Real.pi * x ^ 2 := by positivity
    nlinarith [ht.1]

private lemma subordKernel1D_le_riesz {β ε x : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hε0 : 0 < ε)
    (hx : x ≠ 0) :
    subordKernel1D β ε x ≤ subordConst β * |x| ^ (β - 1) := by
  have ha : 0 < (1 - β) / 2 := by linarith
  have hr : 0 < Real.pi * x ^ 2 := mul_pos Real.pi_pos (sq_pos_of_ne_zero hx)
  have hint_oi : IntegrableOn
      (fun t : ℝ ↦ t ^ ((1 - β) / 2 - 1) * Real.exp (-Real.pi * t * x ^ 2))
      (Set.Ioi 0) volume := by
    have heq : (fun t : ℝ ↦ t ^ ((1 - β) / 2 - 1) * Real.exp (-Real.pi * t * x ^ 2)) =
        fun t : ℝ ↦ t ^ ((1 - β) / 2 - 1) * Real.exp (-((Real.pi * x ^ 2) * t)) := by
      ext t; ring_nf
    rw [heq]
    exact integrableOn_rpow_mul_exp_neg_mul_Ioi ha hr
  have hsub : Set.Icc ε ε⁻¹ ⊆ Set.Ioi 0 := fun t ht ↦ lt_of_lt_of_le hε0 ht.1
  have hle : ∫ t in Set.Icc ε ε⁻¹,
        t ^ ((1 - β) / 2 - 1) * Real.exp (-Real.pi * t * x ^ 2) ∂volume ≤
      ∫ t in Set.Ioi 0,
        t ^ ((1 - β) / 2 - 1) * Real.exp (-Real.pi * t * x ^ 2) ∂volume := by
    refine setIntegral_mono_set hint_oi ?_ (Eventually.of_forall hsub)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_nonneg _)
  calc subordKernel1D β ε x
      ≤ subordNormFactor β * ∫ t in Set.Ioi 0,
          t ^ ((1 - β) / 2 - 1) * Real.exp (-Real.pi * t * x ^ 2) ∂volume :=
        mul_le_mul_of_nonneg_left hle (subordNormFactor_pos hβ0).le
    _ = subordNormFactor β *
          (Real.pi ^ (-((1 - β) / 2)) * Real.Gamma ((1 - β) / 2) *
            |x| ^ (-(2 * ((1 - β) / 2)))) := by
        rw [integral_rpow_mul_exp_neg_pi_sq_Ioi ha hx]
    _ = subordConst β * |x| ^ (β - 1) := by
        have hexp1 : -((1 - β) / 2) = -(1 - β) / 2 := by ring
        have hexp2 : -(2 * ((1 - β) / 2)) = β - 1 := by ring
        rw [hexp1, hexp2, subordNormFactor, subordConst]
        ring

private lemma fourier_subordKernel1D {β ε : ℝ} (hβ0 : 0 < β) (hε0 : 0 < ε) (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ (subordKernel1D β ε x : ℂ)) ξ =
      ((subordNormFactor β *
        ∫ s in Set.Icc ε ε⁻¹, s ^ (β / 2 - 1) * Real.exp (-Real.pi * s * ξ ^ 2) ∂volume :
          ℝ) : ℂ) := by
  have hint_t : ∀ x : ℝ, IntegrableOn
      (fun t : ℝ ↦ t ^ ((1 - β) / 2 - 1) * Real.exp (-Real.pi * t * x ^ 2))
      (Set.Icc ε ε⁻¹) volume := fun x ↦
    ((continuousOn_rpow_Icc hε0).mul (Real.continuous_exp.comp
      ((continuous_const.mul continuous_id).mul continuous_const)).continuousOn).integrableOn_Icc
  have hsub_cast : ∀ x : ℝ, (subordKernel1D β ε x : ℂ) =
      (subordNormFactor β : ℂ) *
        ∫ t in Set.Icc ε ε⁻¹,
          ((t ^ ((1 - β) / 2 - 1) * Real.exp (-Real.pi * t * x ^ 2) : ℝ) : ℂ) ∂volume := by
    intro x
    unfold subordKernel1D
    rw [Complex.ofReal_mul]
    congr 1
    simpa only [Complex.ofRealCLM_apply] using
      (Complex.ofRealCLM.integral_comp_comm (hint_t x)).symm
  have hjoint : Integrable
      (fun p : ℝ × ℝ ↦ Real.fourierChar (-(p.1 * ξ)) •
        ((subordNormFactor β : ℂ) *
          ((p.2 ^ ((1 - β) / 2 - 1) * Real.exp (-Real.pi * p.2 * p.1 ^ 2) : ℝ) : ℂ)))
      ((volume : Measure ℝ).prod (volume.restrict (Set.Icc ε ε⁻¹))) := by
    have hdom : Integrable (fun p : ℝ × ℝ ↦
        (subordNormFactor β * Real.exp (-(Real.pi * ε) * p.1 ^ 2)) *
          p.2 ^ ((1 - β) / 2 - 1))
        ((volume : Measure ℝ).prod (volume.restrict (Set.Icc ε ε⁻¹))) :=
      ((integrable_exp_neg_mul_sq (mul_pos Real.pi_pos hε0)).const_mul
        (subordNormFactor β)).mul_prod (continuousOn_rpow_Icc hε0).integrableOn_Icc
    have haesm : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ Real.fourierChar (-(p.1 * ξ)) •
          ((subordNormFactor β : ℂ) *
            ((p.2 ^ ((1 - β) / 2 - 1) * Real.exp (-Real.pi * p.2 * p.1 ^ 2) : ℝ) : ℂ)))
        ((volume : Measure ℝ).prod (volume.restrict (Set.Icc ε ε⁻¹))) := by
      have hchar : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ Real.fourierChar (-(p.1 * ξ)))
          ((volume : Measure ℝ).prod (volume.restrict (Set.Icc ε ε⁻¹))) :=
        (Real.continuous_fourierChar.comp
          (continuous_fst.mul continuous_const).neg).aestronglyMeasurable
      have hrpow : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ p.2 ^ ((1 - β) / 2 - 1))
          ((volume : Measure ℝ).prod (volume.restrict (Set.Icc ε ε⁻¹))) :=
        ((continuousOn_rpow_Icc hε0).aestronglyMeasurable measurableSet_Icc).comp_snd
      have hexp : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ Real.exp (-Real.pi * p.2 * p.1 ^ 2))
          ((volume : Measure ℝ).prod (volume.restrict (Set.Icc ε ε⁻¹))) :=
        (Real.continuous_exp.comp
          ((continuous_const.mul continuous_snd).mul (continuous_fst.pow 2))).aestronglyMeasurable
      exact hchar.smul (aestronglyMeasurable_const.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable (hrpow.mul hexp)))
    refine hdom.mono' haesm ?_
    have hae_t : ∀ᵐ p : ℝ × ℝ ∂((volume : Measure ℝ).prod (volume.restrict (Set.Icc ε ε⁻¹))),
        p.2 ∈ Set.Icc ε ε⁻¹ :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_snd)).2
        (.of_forall fun _ ↦ ae_restrict_mem measurableSet_Icc)
    filter_upwards [hae_t] with ⟨x, t⟩ ht
    have ht0 : 0 ≤ t := hε0.le.trans ht.1
    rw [Circle.norm_smul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (subordNormFactor_pos hβ0),
      abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0 _) (Real.exp_nonneg _))]
    have hpx : 0 ≤ Real.pi * x ^ 2 := by positivity
    have hexp_le : Real.exp (-Real.pi * t * x ^ 2) ≤ Real.exp (-(Real.pi * ε) * x ^ 2) := by
      rw [Real.exp_le_exp]
      nlinarith [ht.1]
    calc subordNormFactor β * (t ^ ((1 - β) / 2 - 1) * Real.exp (-Real.pi * t * x ^ 2))
        ≤ subordNormFactor β * (t ^ ((1 - β) / 2 - 1) * Real.exp (-(Real.pi * ε) * x ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg ht0 _))
            (subordNormFactor_pos hβ0).le
      _ = subordNormFactor β * Real.exp (-(Real.pi * ε) * x ^ 2) * t ^ ((1 - β) / 2 - 1) := by
          ring
  rw [Real.fourier_real_eq]
  simp_rw [hsub_cast, Circle.smul_def, ← integral_const_mul, ← integral_smul,
    ← Circle.smul_def]
  have hswap := integral_integral_swap
    (f := fun x t : ℝ ↦ Real.fourierChar (-(x * ξ)) •
      ((subordNormFactor β : ℂ) *
        ((t ^ ((1 - β) / 2 - 1) * Real.exp (-Real.pi * t * x ^ 2) : ℝ) : ℂ)))
    hjoint
  rw [hswap]
  have hinner : ∀ t ∈ Set.Icc ε ε⁻¹,
      ∫ x : ℝ, Real.fourierChar (-(x * ξ)) •
        ((subordNormFactor β : ℂ) *
          ((t ^ ((1 - β) / 2 - 1) * Real.exp (-Real.pi * t * x ^ 2) : ℝ) : ℂ)) ∂volume =
      ((subordNormFactor β * (t ^ (-β / 2 - 1) * Real.exp (-Real.pi * t⁻¹ * ξ ^ 2)) : ℝ) : ℂ) := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le hε0 ht.1
    have hpull : (fun x : ℝ ↦ Real.fourierChar (-(x * ξ)) •
        ((subordNormFactor β : ℂ) *
          ((t ^ ((1 - β) / 2 - 1) * Real.exp (-Real.pi * t * x ^ 2) : ℝ) : ℂ))) =
        fun x : ℝ ↦ ((subordNormFactor β * t ^ ((1 - β) / 2 - 1) : ℝ) : ℂ) *
          (Real.fourierChar (-(x * ξ)) • Complex.exp (-Real.pi * (t : ℂ) * (x : ℂ) ^ 2)) := by
      ext x
      simp only [Circle.smul_def, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_exp,
        Complex.ofReal_neg, Complex.ofReal_pow]
      ring
    rw [hpull, integral_const_mul]
    have hfg : (∫ x : ℝ, Real.fourierChar (-(x * ξ)) •
          Complex.exp (-Real.pi * (t : ℂ) * (x : ℂ) ^ 2) ∂volume) =
        1 / (t : ℂ) ^ (1 / 2 : ℂ) * Complex.exp (-Real.pi / (t : ℂ) * (ξ : ℂ) ^ 2) := by
      simpa only [Real.fourier_real_eq] using
        congrFun (fourier_gaussian_pi (b := (t : ℂ)) (by simpa using htpos)) ξ
    rw [hfg]
    have hcpow : (1 / (t : ℂ) ^ (1 / 2 : ℂ)) = ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
      have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [h12, ← Complex.ofReal_cpow htpos.le, one_div, ← Complex.ofReal_inv,
        ← Real.rpow_neg htpos.le]
    have hexp_c : Complex.exp (-Real.pi / (t : ℂ) * (ξ : ℂ) ^ 2) =
        ((Real.exp (-Real.pi * t⁻¹ * ξ ^ 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    rw [hcpow, hexp_c, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    have hrpow_mul : t ^ ((1 - β) / 2 - 1) * t ^ (-(1 / 2 : ℝ)) = t ^ (-β / 2 - 1) := by
      rw [← Real.rpow_add htpos]
      congr 1
      ring
    calc subordNormFactor β * t ^ ((1 - β) / 2 - 1) *
          (t ^ (-(1 / 2 : ℝ)) * Real.exp (-Real.pi * t⁻¹ * ξ ^ 2))
        = subordNormFactor β * ((t ^ ((1 - β) / 2 - 1) * t ^ (-(1 / 2 : ℝ))) *
            Real.exp (-Real.pi * t⁻¹ * ξ ^ 2)) := by ring
      _ = subordNormFactor β * (t ^ (-β / 2 - 1) * Real.exp (-Real.pi * t⁻¹ * ξ ^ 2)) := by
          rw [hrpow_mul]
  rw [setIntegral_congr_fun measurableSet_Icc hinner]
  have hint_rhs : IntegrableOn
      (fun t : ℝ ↦ subordNormFactor β * (t ^ (-β / 2 - 1) * Real.exp (-Real.pi * t⁻¹ * ξ ^ 2)))
      (Set.Icc ε ε⁻¹) volume := by
    refine ((continuousOn_rpow_Icc hε0).mul ?_).integrableOn_Icc.const_mul _
    refine (Real.continuous_exp.comp_continuousOn ?_)
    exact ((continuousOn_const.mul (continuousOn_inv₀.mono
      fun t (ht : t ∈ Set.Icc ε ε⁻¹) ↦ (lt_of_lt_of_le hε0 ht.1).ne')).mul continuousOn_const)
  have hcast : ∫ t in Set.Icc ε ε⁻¹,
        ((subordNormFactor β * (t ^ (-β / 2 - 1) * Real.exp (-Real.pi * t⁻¹ * ξ ^ 2)) : ℝ) : ℂ)
        ∂volume =
      ((∫ t in Set.Icc ε ε⁻¹,
        subordNormFactor β * (t ^ (-β / 2 - 1) * Real.exp (-Real.pi * t⁻¹ * ξ ^ 2)) ∂volume :
        ℝ) : ℂ) := by
    simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hint_rhs
  rw [hcast]
  congr 1
  rw [integral_const_mul, integral_const_mul]
  congr 1
  have himg : (fun s : ℝ ↦ s⁻¹) '' Set.Icc ε ε⁻¹ = Set.Icc ε ε⁻¹ := by
    ext t
    simp only [Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨s, ⟨h1, h2⟩, rfl⟩
      have hs0 : 0 < s := lt_of_lt_of_le hε0 h1
      exact ⟨by simpa using inv_anti₀ hs0 h2, inv_anti₀ hε0 h1⟩
    · rintro ⟨h1, h2⟩
      have ht0 : 0 < t := lt_of_lt_of_le hε0 h1
      exact ⟨t⁻¹, ⟨by simpa using inv_anti₀ ht0 h2, inv_anti₀ hε0 h1⟩, inv_inv t⟩
  have hderiv : ∀ s ∈ Set.Icc ε ε⁻¹,
      HasDerivWithinAt (fun u : ℝ ↦ u⁻¹) (-(s ^ 2)⁻¹) (Set.Icc ε ε⁻¹) s := fun s hs ↦
    (hasDerivAt_inv (lt_of_lt_of_le hε0 hs.1).ne').hasDerivWithinAt
  have hinj : Set.InjOn (fun u : ℝ ↦ u⁻¹) (Set.Icc ε ε⁻¹) := inv_injective.injOn
  have hchg := integral_image_eq_integral_abs_deriv_smul measurableSet_Icc hderiv hinj
    (fun t : ℝ ↦ t ^ (-β / 2 - 1) * Real.exp (-Real.pi * t⁻¹ * ξ ^ 2))
  rw [himg] at hchg
  rw [hchg]
  refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
  have hs0 : 0 < s := lt_of_lt_of_le hε0 hs.1
  rw [smul_eq_mul, abs_neg, abs_of_pos (inv_pos.2 (sq_pos_of_pos hs0)), inv_inv,
    Real.inv_rpow hs0.le, ← Real.rpow_neg hs0.le]
  have hinv_sq : (s ^ 2)⁻¹ = s ^ (-2 : ℝ) := by
    rw [← Real.rpow_natCast s 2, ← Real.rpow_neg hs0.le]
    norm_num
  rw [hinv_sq, ← mul_assoc, ← Real.rpow_add hs0]
  congr 2
  ring

private lemma fourier_subordKernel1D_norm_le {β ε ξ : ℝ} (hβ0 : 0 < β) (hε0 : 0 < ε)
    (hξ : ξ ≠ 0) :
    ‖𝓕 (fun x : ℝ ↦ (subordKernel1D β ε x : ℂ)) ξ‖ ≤ |ξ| ^ (-β) := by
  rw [fourier_subordKernel1D hβ0 hε0 ξ, Complex.norm_real, Real.norm_eq_abs]
  have hnn : 0 ≤ subordNormFactor β *
      ∫ s in Set.Icc ε ε⁻¹, s ^ (β / 2 - 1) * Real.exp (-Real.pi * s * ξ ^ 2) ∂volume := by
    refine mul_nonneg (subordNormFactor_pos hβ0).le ?_
    refine setIntegral_nonneg measurableSet_Icc fun s hs ↦ ?_
    exact mul_nonneg (Real.rpow_nonneg (hε0.le.trans hs.1) _) (Real.exp_nonneg _)
  rw [abs_of_nonneg hnn]
  have ha : 0 < β / 2 := by linarith
  have hr : 0 < Real.pi * ξ ^ 2 := mul_pos Real.pi_pos (sq_pos_of_ne_zero hξ)
  have hint_oi : IntegrableOn
      (fun s : ℝ ↦ s ^ (β / 2 - 1) * Real.exp (-Real.pi * s * ξ ^ 2)) (Set.Ioi 0) volume := by
    have heq : (fun s : ℝ ↦ s ^ (β / 2 - 1) * Real.exp (-Real.pi * s * ξ ^ 2)) =
        fun s : ℝ ↦ s ^ (β / 2 - 1) * Real.exp (-((Real.pi * ξ ^ 2) * s)) := by
      ext s; ring_nf
    rw [heq]
    exact integrableOn_rpow_mul_exp_neg_mul_Ioi ha hr
  have hle : ∫ s in Set.Icc ε ε⁻¹, s ^ (β / 2 - 1) * Real.exp (-Real.pi * s * ξ ^ 2) ∂volume ≤
      ∫ s in Set.Ioi 0, s ^ (β / 2 - 1) * Real.exp (-Real.pi * s * ξ ^ 2) ∂volume := by
    refine setIntegral_mono_set hint_oi ?_ (Eventually.of_forall fun s hs ↦ lt_of_lt_of_le hε0 hs.1)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact mul_nonneg (Real.rpow_nonneg hs.le _) (Real.exp_nonneg _)
  calc subordNormFactor β *
        ∫ s in Set.Icc ε ε⁻¹, s ^ (β / 2 - 1) * Real.exp (-Real.pi * s * ξ ^ 2) ∂volume
      ≤ subordNormFactor β *
        ∫ s in Set.Ioi 0, s ^ (β / 2 - 1) * Real.exp (-Real.pi * s * ξ ^ 2) ∂volume :=
        mul_le_mul_of_nonneg_left hle (subordNormFactor_pos hβ0).le
    _ = subordNormFactor β * (Real.pi ^ (-(β / 2)) * Real.Gamma (β / 2) *
          |ξ| ^ (-(2 * (β / 2)))) := by
        rw [integral_rpow_mul_exp_neg_pi_sq_Ioi ha hξ]
    _ = |ξ| ^ (-β) := by
        have hpos : Real.pi ^ (-β / 2) * Real.Gamma (β / 2) ≠ 0 :=
          (mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos ha)).ne'
        have hexp1 : -(β / 2) = -β / 2 := by ring
        have hexp2 : -(2 * (β / 2)) = -β := by ring
        rw [hexp1, hexp2, subordNormFactor, ← mul_assoc, inv_mul_cancel₀ hpos, one_mul]

private lemma tendsto_fourier_subordKernel1D {β ξ : ℝ} (hβ0 : 0 < β) (hξ : ξ ≠ 0) :
    Tendsto (fun n : ℕ ↦ 𝓕 (fun x : ℝ ↦ (subordKernel1D β (((n + 2 : ℕ) : ℝ)⁻¹) x : ℂ)) ξ)
      atTop (𝓝 ((|ξ| ^ (-β) : ℝ) : ℂ)) := by
  have hε_pos : ∀ n : ℕ, (0 : ℝ) < ((n + 2 : ℕ) : ℝ)⁻¹ := fun n ↦ by positivity
  simp_rw [fun n ↦ fourier_subordKernel1D hβ0 (hε_pos n) ξ]
  refine Complex.continuous_ofReal.continuousAt.tendsto.comp ?_
  have ha : 0 < β / 2 := by linarith
  have hr : 0 < Real.pi * ξ ^ 2 := mul_pos Real.pi_pos (sq_pos_of_ne_zero hξ)
  let f : ℝ → ℝ := fun s ↦ s ^ (β / 2 - 1) * Real.exp (-Real.pi * s * ξ ^ 2)
  have hf_int : IntegrableOn f (Set.Ioi 0) volume := by
    have heq : f = fun s : ℝ ↦ s ^ (β / 2 - 1) * Real.exp (-((Real.pi * ξ ^ 2) * s)) := by
      ext s; dsimp [f]; ring_nf
    rw [heq]
    exact integrableOn_rpow_mul_exp_neg_mul_Ioi ha hr
  have hlim_eq : subordNormFactor β * ∫ s in Set.Ioi 0, f s ∂volume = |ξ| ^ (-β) := by
    dsimp only [f]
    rw [integral_rpow_mul_exp_neg_pi_sq_Ioi ha hξ]
    have hpos : Real.pi ^ (-β / 2) * Real.Gamma (β / 2) ≠ 0 :=
      (mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos ha)).ne'
    have hexp1 : -(β / 2) = -β / 2 := by ring
    have hexp2 : -(2 * (β / 2)) = -β := by ring
    rw [hexp1, hexp2, subordNormFactor, ← mul_assoc, inv_mul_cancel₀ hpos, one_mul]
  rw [← hlim_eq]
  refine Tendsto.const_mul (subordNormFactor β) ?_
  have hind_eq : ∀ n : ℕ,
      ∫ s in Set.Icc (((n + 2 : ℕ) : ℝ)⁻¹) (((n + 2 : ℕ) : ℝ)⁻¹)⁻¹, f s ∂volume =
      ∫ s in Set.Ioi 0,
        (Set.Icc (((n + 2 : ℕ) : ℝ)⁻¹) (((n + 2 : ℕ) : ℝ)⁻¹)⁻¹).indicator f s ∂volume := fun n ↦ by
    rw [setIntegral_indicator measurableSet_Icc]
    have hinter : Set.Ioi (0 : ℝ) ∩ Set.Icc (((n + 2 : ℕ) : ℝ)⁻¹) (((n + 2 : ℕ) : ℝ)⁻¹)⁻¹ =
        Set.Icc (((n + 2 : ℕ) : ℝ)⁻¹) (((n + 2 : ℕ) : ℝ)⁻¹)⁻¹ :=
      Set.inter_eq_right.2 fun s hs ↦ lt_of_lt_of_le (hε_pos n) hs.1
    rw [hinter]
  change Tendsto (fun n : ℕ ↦
      ∫ s in Set.Icc (((n + 2 : ℕ) : ℝ)⁻¹) (((n + 2 : ℕ) : ℝ)⁻¹)⁻¹, f s ∂volume)
    atTop (𝓝 (∫ s in Set.Ioi 0, f s ∂volume))
  simp_rw [hind_eq]
  refine tendsto_integral_of_dominated_convergence (bound := f) ?_ hf_int ?_ ?_
  · intro n
    exact hf_int.aestronglyMeasurable.indicator measurableSet_Icc
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hfn : 0 ≤ f s := mul_nonneg (Real.rpow_nonneg hs.le _) (Real.exp_nonneg _)
    by_cases hmem : s ∈ Set.Icc (((n + 2 : ℕ) : ℝ)⁻¹) (((n + 2 : ℕ) : ℝ)⁻¹)⁻¹
    · rw [Set.indicator_of_mem hmem, Real.norm_eq_abs, abs_of_nonneg hfn]
    · rw [Set.indicator_of_notMem hmem, norm_zero]; exact hfn
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := hs
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt s⁻¹
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt s
    refine tendsto_atTop_of_eventually_const (i₀ := max N₁ N₂) fun n hn ↦ ?_
    have h1 : ((n + 2 : ℕ) : ℝ)⁻¹ ≤ s := by
      have hgt : s⁻¹ < ((n + 2 : ℕ) : ℝ) := by
        have : (N₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_left N₁ N₂).trans hn
        push_cast
        linarith
      simpa using inv_anti₀ (inv_pos.2 hs0) hgt.le
    have h2 : s ≤ (((n + 2 : ℕ) : ℝ)⁻¹)⁻¹ := by
      rw [inv_inv]
      have : (N₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right N₁ N₂).trans hn
      push_cast
      linarith
    exact Set.indicator_of_mem
      (show s ∈ Set.Icc (((n + 2 : ℕ) : ℝ)⁻¹) (((n + 2 : ℕ) : ℝ)⁻¹)⁻¹ from ⟨h1, h2⟩) f

private def subordKernel (d : ℕ) (β ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ j : Fin d, subordKernel1D β ε (x j)

private lemma subordKernel_nonneg {d : ℕ} {β ε : ℝ} (hβ0 : 0 < β) (hε0 : 0 < ε)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ subordKernel d β ε x :=
  Finset.prod_nonneg fun j _ ↦ subordKernel1D_nonneg hβ0 hε0 (x j)

private lemma continuous_subordKernel {d : ℕ} {β ε : ℝ} (hε0 : 0 < ε) :
    Continuous (subordKernel d β ε) :=
  continuous_finsetProd _ fun j _ ↦
    (continuous_subordKernel1D hε0).comp (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j)

private lemma integrable_subordKernel {d : ℕ} {β ε : ℝ} (hβ0 : 0 < β) (hε0 : 0 < ε) :
    Integrable (subordKernel d β ε) volume := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
  exact Integrable.fintype_prod fun _ : Fin d ↦ integrable_subordKernel1D hβ0 hε0

private lemma fourier_subordKernel {d : ℕ} {β ε : ℝ} (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun x : EuclideanSpace ℝ (Fin d) ↦ (subordKernel d β ε x : ℂ)) ξ =
      ∏ j : Fin d, 𝓕 (fun u : ℝ ↦ (subordKernel1D β ε u : ℂ)) (ξ j) := by
  rw [Real.fourier_eq, ← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
  have hchar_sum : ∀ (s : Finset (Fin d)) (g : Fin d → ℝ),
      (Real.fourierChar (∑ j ∈ s, g j) : ℂ) = ∏ j ∈ s, (Real.fourierChar (g j) : ℂ) := by
    intro s g
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, AddChar.map_add_eq_mul, Circle.coe_mul, Finset.prod_cons, ih]
  have hprod : (fun x : Fin d → ℝ ↦
      Real.fourierChar (-inner ℝ (WithLp.toLp 2 x) ξ) •
        (subordKernel d β ε (WithLp.toLp 2 x) : ℂ)) =
      fun x : Fin d → ℝ ↦
        ∏ j : Fin d, (Real.fourierChar (-(x j * ξ j)) • (subordKernel1D β ε (x j) : ℂ)) := by
    ext x
    rw [Circle.smul_def, smul_eq_mul, subordKernel, Complex.ofReal_prod]
    have hinner : -inner ℝ (WithLp.toLp 2 x) ξ = ∑ j : Fin d, -(x j * ξ j) := by
      rw [PiLp.inner_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [RCLike.inner_apply, mul_comm]
    rw [hinner, hchar_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [Circle.smul_def, smul_eq_mul]
  rw [hprod, integral_fintype_prod_volume_eq_prod
    (f := fun j u ↦ Real.fourierChar (-(u * ξ j)) • (subordKernel1D β ε u : ℂ))]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Real.fourier_real_eq]

private lemma convolution_subordKernel_eq {d : ℕ} {β ε : ℝ} (hβ0 : 0 < β) (hε0 : 0 < ε)
    {m0 : EuclideanSpace ℝ (Fin d) → ℂ} (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (hm0φ : Integrable (fun ξ ↦ m0 ξ * 𝓕 φ ξ) volume) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ y, (subordKernel d β ε (x - y) : ℂ) * euclideanFourierMultiplierOp m0 φ y ∂volume =
      𝓕⁻ (fun ξ ↦ 𝓕 (fun z ↦ (subordKernel d β ε z : ℂ)) ξ * (m0 ξ * 𝓕 φ ξ)) x := by
  have hk_sub : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ subordKernel d β ε (x - y))
      volume := (integrable_subordKernel hβ0 hε0).comp_sub_left x
  have hjoint : Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (subordKernel d β ε (x - p.1) : ℂ) *
          (Real.fourierChar (inner ℝ p.2 p.1) • (m0 p.2 * 𝓕 φ p.2)))
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod volume) := by
    have hdom : Integrable
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ‖subordKernel d β ε (x - p.1)‖ * ‖m0 p.2 * 𝓕 φ p.2‖)
        ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod volume) :=
      hk_sub.norm.mul_prod hm0φ.norm
    have haesm : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (subordKernel d β ε (x - p.1) : ℂ) *
            (Real.fourierChar (inner ℝ p.2 p.1) • (m0 p.2 * 𝓕 φ p.2)))
        ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod volume) := by
      have h1 : AEStronglyMeasurable
          (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            (subordKernel d β ε (x - p.1) : ℂ))
          ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod volume) :=
        (Complex.continuous_ofReal.comp ((continuous_subordKernel hε0).comp
          (continuous_const.sub continuous_fst))).aestronglyMeasurable
      have h2 : AEStronglyMeasurable
          (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            Real.fourierChar (inner ℝ p.2 p.1))
          ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod volume) :=
        (Real.continuous_fourierChar.comp
          (continuous_snd.inner continuous_fst)).aestronglyMeasurable
      have h3 : AEStronglyMeasurable
          (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ m0 p.2 * 𝓕 φ p.2)
          ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod volume) :=
        hm0φ.aestronglyMeasurable.comp_snd
      exact h1.mul (h2.smul h3)
    refine hdom.mono' haesm (.of_forall fun ⟨y, ξ⟩ ↦ ?_)
    rw [norm_mul, Circle.norm_smul, Complex.norm_real]
  simp_rw [euclideanFourierMultiplierOp_def, Real.fourierInv_eq, ← integral_const_mul]
  rw [integral_integral_swap
    (f := fun y ξ : EuclideanSpace ℝ (Fin d) ↦
      (subordKernel d β ε (x - y) : ℂ) *
        (Real.fourierChar (inner ℝ ξ y) • (m0 ξ * 𝓕 φ ξ)))
    hjoint]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  have hpull : (fun y : EuclideanSpace ℝ (Fin d) ↦
      (subordKernel d β ε (x - y) : ℂ) *
        (Real.fourierChar (inner ℝ ξ y) • (m0 ξ * 𝓕 φ ξ))) =
      fun y : EuclideanSpace ℝ (Fin d) ↦
        ((subordKernel d β ε (x - y) : ℂ) * (Real.fourierChar (inner ℝ ξ y) : ℂ)) *
          (m0 ξ * 𝓕 φ ξ) := by
    ext y
    simp only [Circle.smul_def, smul_eq_mul]
    ring
  rw [hpull, integral_mul_const]
  have hsub : ∫ y : EuclideanSpace ℝ (Fin d),
        (subordKernel d β ε (x - y) : ℂ) * (Real.fourierChar (inner ℝ ξ y) : ℂ) ∂volume =
      (Real.fourierChar (inner ℝ ξ x) : ℂ) *
        𝓕 (fun z : EuclideanSpace ℝ (Fin d) ↦ (subordKernel d β ε z : ℂ)) ξ := by
    have hchg : ∫ y : EuclideanSpace ℝ (Fin d),
          (subordKernel d β ε (x - y) : ℂ) * (Real.fourierChar (inner ℝ ξ y) : ℂ) ∂volume =
        ∫ z : EuclideanSpace ℝ (Fin d),
          (subordKernel d β ε z : ℂ) * (Real.fourierChar (inner ℝ ξ (x - z)) : ℂ) ∂volume := by
      rw [← integral_sub_left_eq_self
        (fun z ↦ (subordKernel d β ε z : ℂ) * (Real.fourierChar (inner ℝ ξ (x - z)) : ℂ))
        volume x]
      congr 1; ext y; simp
    rw [hchg, Real.fourier_eq, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    have hinner : inner ℝ ξ (x - z) = inner ℝ ξ x + (-inner ℝ z ξ) := by
      rw [inner_sub_right, real_inner_comm ξ z]
      ring
    rw [hinner, AddChar.map_add_eq_mul, Circle.coe_mul, Circle.smul_def, smul_eq_mul]
    ring
  rw [hsub]
  simp only [Circle.smul_def, smul_eq_mul]
  ring

end GaussianSubordination

/-! ### Product Riesz Potential, Pointwise Domination, and Iterated 1D HLS -/

section ProductRieszPotential

/-- Coordinate-product Riesz potential of order $\beta \in (0, 1)$ on $\mathbb{R}^d$:
$$(I_\beta^{\otimes d} f)(x) =
  \int_{\mathbb{R}^d} \Bigl(\prod_{j=0}^{d-1} |x_j - y_j|^{\beta - 1}\Bigr) f(y)\, dy.$$ -/
def prodRieszPot {d : ℕ} (β : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ∫⁻ y : EuclideanSpace ℝ (Fin d), (∏ j : Fin d, ‖x j - y j‖ₑ ^ (β - 1)) * f y ∂volume

lemma prodRieszPot_def {d : ℕ} (β : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
    (x : EuclideanSpace ℝ (Fin d)) :
    prodRieszPot β f x =
      ∫⁻ y : EuclideanSpace ℝ (Fin d), (∏ j : Fin d, ‖x j - y j‖ₑ ^ (β - 1)) * f y ∂volume := by
  simp [prodRieszPot]

/-- **Pointwise product Riesz domination**: if $\tilde m(\xi) = (\prod_j |\xi_j|^\beta) m(\xi)$ on
$\mathbb{R}_*^d$ with $0 < \beta < 1$, then at every $x \in \mathbb{R}^d$,
$\|T_m \varphi(x)\|_e \le C_\beta^d \cdot I_\beta^{\otimes d}(\|T_{\tilde m} \varphi\|_e)(x)$. -/
theorem enorm_euclideanFourierMultiplierOp_le_prodRieszPot {d : ℕ} {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) {m m0 : EuclideanSpace ℝ (Fin d) → ℂ}
    (hm_eq : ∀ ξ ∈ nonZeroCoordSet d, m0 ξ = ((∏ j : Fin d, |ξ j| ^ β : ℝ) : ℂ) * m ξ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (hmφ : Integrable (fun ξ ↦ m ξ * 𝓕 φ ξ) volume)
    (hm0φ : Integrable (fun ξ ↦ m0 ξ * 𝓕 φ ξ) volume)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖euclideanFourierMultiplierOp m φ x‖ₑ ≤
      (ENNReal.ofReal (subordConst β)) ^ d *
        prodRieszPot β (fun y ↦ ‖euclideanFourierMultiplierOp m0 φ y‖ₑ) x := by
  let ε : ℕ → ℝ := fun n ↦ ((n + 2 : ℕ) : ℝ)⁻¹
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ by dsimp [ε]; positivity
  have hae_nz : ∀ᵐ ξ : EuclideanSpace ℝ (Fin d) ∂volume, ξ ∈ nonZeroCoordSet d := by
    rw [ae_iff]
    exact volume_compl_nonZeroCoordSet d
  have htendsto : Tendsto
      (fun n : ℕ ↦ ∫ y, (subordKernel d β (ε n) (x - y) : ℂ) *
        euclideanFourierMultiplierOp m0 φ y ∂volume)
      atTop (𝓝 (euclideanFourierMultiplierOp m φ x)) := by
    simp_rw [fun n ↦ convolution_subordKernel_eq hβ0 (hε_pos n) φ hm0φ x]
    rw [euclideanFourierMultiplierOp_def, Real.fourierInv_eq]
    simp_rw [Real.fourierInv_eq]
    refine tendsto_integral_of_dominated_convergence (bound := fun ξ ↦ ‖m ξ * 𝓕 φ ξ‖) ?_ hmφ.norm
      ?_ ?_
    · intro n
      have hchar : AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
          Real.fourierChar (inner ℝ ξ x)) volume :=
        (Real.continuous_fourierChar.comp
          (continuous_id.inner continuous_const)).aestronglyMeasurable
      have hF : AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
          𝓕 (fun z : EuclideanSpace ℝ (Fin d) ↦ (subordKernel d β (ε n) z : ℂ)) ξ) volume := by
        simp_rw [fourier_subordKernel]
        have hcont : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) ↦
            ∏ j : Fin d, 𝓕 (fun u : ℝ ↦ (subordKernel1D β (ε n) u : ℂ)) (ξ j)) := by
          refine continuous_finsetProd _ fun j _ ↦ ?_
          have h1 : Continuous (𝓕 (fun u : ℝ ↦ (subordKernel1D β (ε n) u : ℂ))) :=
            VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
              (innerSL ℝ).continuous₂
              (Complex.ofRealCLM.integrable_comp (integrable_subordKernel1D hβ0 (hε_pos n)))
          exact h1.comp (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j)
        exact hcont.aestronglyMeasurable
      exact hchar.smul (hF.mul hm0φ.aestronglyMeasurable)
    · intro n
      filter_upwards [hae_nz] with ξ hξ
      rw [Circle.norm_smul, norm_mul, fourier_subordKernel, norm_prod, hm_eq ξ hξ, mul_assoc,
        norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
      have hprod_le : (∏ j : Fin d, ‖𝓕 (fun u : ℝ ↦ (subordKernel1D β (ε n) u : ℂ)) (ξ j)‖) *
            (∏ j : Fin d, |ξ j| ^ β) ≤ 1 := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_le_one₀ (fun j _ ↦ mul_nonneg (norm_nonneg _)
          (Real.rpow_nonneg (abs_nonneg _) _)) fun j _ ↦ ?_
        have hξj : ξ j ≠ 0 := mem_nonZeroCoordSet.1 hξ j
        calc ‖𝓕 (fun u : ℝ ↦ (subordKernel1D β (ε n) u : ℂ)) (ξ j)‖ * |ξ j| ^ β
            ≤ |ξ j| ^ (-β) * |ξ j| ^ β := by
              gcongr
              exact fourier_subordKernel1D_norm_le hβ0 (hε_pos n) hξj
          _ = 1 := by
              rw [← Real.rpow_add (abs_pos.2 hξj), neg_add_cancel, Real.rpow_zero]
      calc (∏ j : Fin d, ‖𝓕 (fun u : ℝ ↦ (subordKernel1D β (ε n) u : ℂ)) (ξ j)‖) *
            ((∏ j : Fin d, |ξ j| ^ β) * ‖m ξ * 𝓕 φ ξ‖)
          = ((∏ j : Fin d, ‖𝓕 (fun u : ℝ ↦ (subordKernel1D β (ε n) u : ℂ)) (ξ j)‖) *
              (∏ j : Fin d, |ξ j| ^ β)) * ‖m ξ * 𝓕 φ ξ‖ := by ring
        _ ≤ 1 * ‖m ξ * 𝓕 φ ξ‖ := mul_le_mul_of_nonneg_right hprod_le (norm_nonneg _)
        _ = ‖m ξ * 𝓕 φ ξ‖ := one_mul _
    · filter_upwards [hae_nz] with ξ hξ
      have hprod_tendsto : Tendsto
          (fun n : ℕ ↦ 𝓕 (fun z : EuclideanSpace ℝ (Fin d) ↦ (subordKernel d β (ε n) z : ℂ)) ξ)
          atTop (𝓝 (∏ j : Fin d, ((|ξ j| ^ (-β) : ℝ) : ℂ))) := by
        simp_rw [fourier_subordKernel]
        exact tendsto_finsetProd Finset.univ fun j _ ↦
          tendsto_fourier_subordKernel1D hβ0 (mem_nonZeroCoordSet.1 hξ j)
      have hmul_one : (∏ j : Fin d, ((|ξ j| ^ (-β) : ℝ) : ℂ)) * (m0 ξ * 𝓕 φ ξ) = m ξ * 𝓕 φ ξ := by
        rw [hm_eq ξ hξ, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_prod, ← Complex.ofReal_mul,
          ← Finset.prod_mul_distrib]
        have h1 : (∏ j : Fin d, |ξ j| ^ (-β) * |ξ j| ^ β) = 1 := by
          refine Finset.prod_eq_one fun j _ ↦ ?_
          rw [← Real.rpow_add (abs_pos.2 (mem_nonZeroCoordSet.1 hξ j)), neg_add_cancel,
            Real.rpow_zero]
        rw [h1, Complex.ofReal_one, one_mul]
      have hlim := (hprod_tendsto.mul_const (m0 ξ * 𝓕 φ ξ)).const_smul
        (Real.fourierChar (inner ℝ ξ x))
      rwa [hmul_one] at hlim
  have hbound : ∀ n : ℕ,
      ‖∫ y, (subordKernel d β (ε n) (x - y) : ℂ) * euclideanFourierMultiplierOp m0 φ y ∂volume‖ₑ ≤
        (ENNReal.ofReal (subordConst β)) ^ d *
          prodRieszPot β (fun y ↦ ‖euclideanFourierMultiplierOp m0 φ y‖ₑ) x := fun n ↦ by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    rw [prodRieszPot_def, ← lintegral_const_mul' _ _
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
    have hae_sub : ∀ᵐ y : EuclideanSpace ℝ (Fin d) ∂volume, x - y ∈ nonZeroCoordSet d :=
      (volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae hae_nz
    refine lintegral_mono_ae ?_
    filter_upwards [hae_sub] with y hy
    rw [eNorm_mul, ← mul_assoc]
    gcongr
    have hK_le : subordKernel d β (ε n) (x - y) ≤
        subordConst β ^ d * ∏ j : Fin d, |x j - y j| ^ (β - 1) := by
      have hcard : (Finset.univ : Finset (Fin d)).card = d := Fintype.card_fin d
      calc subordKernel d β (ε n) (x - y)
          ≤ ∏ j : Fin d, (subordConst β * |(x - y) j| ^ (β - 1)) := by
            unfold subordKernel
            gcongr
            · intro j _
              exact subordKernel1D_nonneg hβ0 (hε_pos n) ((x - y) j)
            · exact subordKernel1D_le_riesz hβ0 hβ1 (hε_pos n) (mem_nonZeroCoordSet.1 hy _)
        _ = (∏ _ : Fin d, subordConst β) * ∏ j : Fin d, |x j - y j| ^ (β - 1) := by
            rw [Finset.prod_mul_distrib]; rfl
        _ = subordConst β ^ d * ∏ j : Fin d, |x j - y j| ^ (β - 1) := by
            rw [Finset.prod_const, hcard]
    have hK_enorm : ‖(subordKernel d β (ε n) (x - y) : ℂ)‖ₑ =
        ENNReal.ofReal (subordKernel d β (ε n) (x - y)) := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (subordKernel_nonneg hβ0 (hε_pos n) (x - y))]
    rw [hK_enorm]
    refine (ENNReal.ofReal_le_ofReal hK_le).trans_eq ?_
    rw [ENNReal.ofReal_mul (pow_nonneg (subordConst_pos hβ0 hβ1).le d),
      ENNReal.ofReal_pow (subordConst_pos hβ0 hβ1).le,
      ENNReal.ofReal_prod_of_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hne : x j - y j ≠ 0 := mem_nonZeroCoordSet.1 hy j
    rw [← Real.norm_eq_abs, ← ENNReal.ofReal_rpow_of_pos (norm_pos_iff.2 hne), ofReal_norm]
  exact le_of_tendsto' (continuous_eNorm.continuousAt.tendsto.comp htendsto) hbound

private def prodRieszPotPi {d : ℕ} (β : ℝ) (f : (Fin d → ℝ) → ℝ≥0∞) (x : Fin d → ℝ) : ℝ≥0∞ :=
  ∫⁻ y : Fin d → ℝ, (∏ j : Fin d, ‖x j - y j‖ₑ ^ (β - 1)) * f y ∂volume

private lemma aemeasurable_prodRieszPotPi {d : ℕ} {β : ℝ} {f : (Fin d → ℝ) → ℝ≥0∞}
    (hf : AEMeasurable f volume) : AEMeasurable (prodRieszPotPi β f) volume := by
  have hker : Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
      ∏ j : Fin d, ‖p.1 j - p.2 j‖ₑ ^ (β - 1)) :=
    Finset.measurable_prod Finset.univ fun j _ ↦
      (((measurable_pi_apply j).comp measurable_fst).sub
        ((measurable_pi_apply j).comp measurable_snd)).eNorm.pow_const _
  exact (hker.aemeasurable.mul hf.comp_snd).lintegral_prod_right'

private lemma ae_aemeasurable_curry_left {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {μ : Measure α} {ν : Measure β} [SFinite ν]
    {f : α × β → γ} (hf : AEMeasurable f (μ.prod ν)) :
    ∀ᵐ x ∂μ, AEMeasurable (fun y ↦ f (x, y)) ν := by
  obtain ⟨g, hg, hfg⟩ := hf
  filter_upwards [Measure.ae_ae_of_ae_prod hfg] with x hx
  exact ⟨fun y ↦ g (x, y), hg.comp (measurable_const.prodMk measurable_id), hx⟩

private lemma exists_eLpNorm_prodRieszPotPi_le {β : ℝ} (hβ0 : 0 < β) {q s : ℝ≥0}
    (hq : 1 < q) (hqs : q < s) (hβ_eq : (s : ℝ)⁻¹ = (q : ℝ)⁻¹ - β) :
    ∃ C : ℝ≥0, ∀ (d : ℕ) (f : (Fin d → ℝ) → ℝ≥0∞), AEMeasurable f volume →
      eLpNorm (prodRieszPotPi β f) s volume ≤ (C : ℝ≥0∞) ^ d * eLpNorm f q volume := by
  have hpq1 : (s : ℝ)⁻¹ = (q : ℝ)⁻¹ - β / Module.finrank ℝ ℝ := by
    simpa [Module.finrank_self] using hβ_eq
  obtain ⟨C₁, hC₁⟩ := TauCeti.exists_eLpNorm_rieszPotential_le (E := ℝ) (F := ℝ≥0∞) volume hβ0 hq
    hpq1
  refine ⟨C₁, fun d ↦ ?_⟩
  have hq0 : (q : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans hq).ne'
  have hs0 : (s : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans (hq.trans hqs)).ne'
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (zero_lt_one.trans hq)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (zero_lt_one.trans (hq.trans hqs))
  have hr_ge1 : (1 : ℝ) ≤ (s : ℝ) / (q : ℝ) := (one_le_div hq_pos).2 (by exact_mod_cast hqs.le)
  induction d with
  | zero =>
    intro f hf
    have hvol : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      rw [show (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ : Fin 0 ↦ Set.univ) by simp,
        volume_pi_pi]
      simp
    have hpot : ∀ x : Fin 0 → ℝ, prodRieszPotPi β f x = f x := fun x ↦ by
      unfold prodRieszPotPi
      simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
      have hconst : f = fun _ ↦ f x := funext fun y ↦ congrArg f (Subsingleton.elim y x)
      conv_lhs => rw [hconst]
      rw [lintegral_const, hvol, mul_one]
    have hlhs : eLpNorm (prodRieszPotPi β f) s volume = f default := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hs0 ENNReal.coe_ne_top
        (aemeasurable_prodRieszPotPi hf).aestronglyMeasurable]
      simp only [hpot, eNorm_eq_self, ENNReal.coe_toReal]
      have hconst : (fun y : Fin 0 → ℝ ↦ f y ^ (s : ℝ)) = fun _ ↦ f default ^ (s : ℝ) :=
        funext fun y ↦ by rw [Subsingleton.elim y default]
      rw [hconst, lintegral_const, hvol, mul_one, ← ENNReal.rpow_mul,
        mul_one_div_cancel hs_pos.ne', ENNReal.rpow_one]
    have hrhs : eLpNorm f q volume = f default := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.coe_ne_top hf.aestronglyMeasurable]
      simp only [eNorm_eq_self, ENNReal.coe_toReal]
      have hconst : (fun y : Fin 0 → ℝ ↦ f y ^ (q : ℝ)) = fun _ ↦ f default ^ (q : ℝ) :=
        funext fun y ↦ by rw [Subsingleton.elim y default]
      rw [hconst, lintegral_const, hvol, mul_one, ← ENNReal.rpow_mul,
        mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one]
    rw [pow_zero, one_mul, hlhs, hrhs]
  | succ n ih =>
    intro f hf
    let e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    have hmp : MeasurePreserving e volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    have hmp_symm : MeasurePreserving e.symm (volume.prod volume) volume := hmp.symm
    have hcons : ∀ (t : ℝ) (v : Fin n → ℝ), e.symm (t, v) = Fin.cons t v := fun t v ↦ by
      simp [e]
    have hf_prod : AEMeasurable (fun p : ℝ × (Fin n → ℝ) ↦ f (Fin.cons p.1 p.2))
        (volume.prod volume) := by
      have hcomp := hf.comp_quasiMeasurePreserving hmp_symm.quasiMeasurePreserving
      have heq : f ∘ e.symm = fun p : ℝ × (Fin n → ℝ) ↦ f (Fin.cons p.1 p.2) := by
        ext ⟨t, v⟩
        exact congrArg f (hcons t v)
      rwa [heq] at hcomp
    have hf_slice : ∀ᵐ y₀ : ℝ ∂volume, AEMeasurable (fun y' : Fin n → ℝ ↦ f (Fin.cons y₀ y'))
        volume := ae_aemeasurable_curry_left hf_prod
    have hsplit : ∀ (x₀ : ℝ) (x' : Fin n → ℝ),
        prodRieszPotPi β f (Fin.cons x₀ x') =
          TauCeti.rieszPotential volume β
            (fun y₀ : ℝ ↦ prodRieszPotPi β (fun y' ↦ f (Fin.cons y₀ y')) x') x₀ := fun x₀ x' ↦ by
      unfold prodRieszPotPi
      rw [← hmp_symm.lintegral_comp_emb e.symm.measurableEmbedding]
      have hker_eq : (fun p : ℝ × (Fin n → ℝ) ↦
          (∏ j : Fin (n + 1), ‖(Fin.cons x₀ x' : Fin (n + 1) → ℝ) j - e.symm p j‖ₑ ^ (β - 1)) *
            f (e.symm p)) =
          fun p : ℝ × (Fin n → ℝ) ↦
            ‖x₀ - p.1‖ₑ ^ (β - 1) *
              ((∏ i : Fin n, ‖x' i - p.2 i‖ₑ ^ (β - 1)) * f (Fin.cons p.1 p.2)) := by
        ext ⟨y₀, y'⟩
        rw [hcons, Fin.prod_univ_succ]
        simp [mul_assoc]
      rw [hker_eq]
      have hmeas_in : AEMeasurable (fun p : ℝ × (Fin n → ℝ) ↦
          ‖x₀ - p.1‖ₑ ^ (β - 1) *
            ((∏ i : Fin n, ‖x' i - p.2 i‖ₑ ^ (β - 1)) * f (Fin.cons p.1 p.2)))
          (volume.prod volume) := by
        have h1 : Measurable (fun p : ℝ × (Fin n → ℝ) ↦ ‖x₀ - p.1‖ₑ ^ (β - 1)) :=
          (measurable_const.sub measurable_fst).eNorm.pow_const _
        have h2 : Measurable (fun p : ℝ × (Fin n → ℝ) ↦
            ∏ i : Fin n, ‖x' i - p.2 i‖ₑ ^ (β - 1)) :=
          Finset.measurable_prod Finset.univ fun i _ ↦
            (measurable_const.sub ((measurable_pi_apply i).comp measurable_snd)).eNorm.pow_const _
        exact h1.aemeasurable.mul (h2.aemeasurable.mul hf_prod)
      rw [lintegral_prod _ hmeas_in, TauCeti.rieszPotential_def]
      refine lintegral_congr_ae ?_
      filter_upwards [hf_slice] with y₀ hy₀
      rw [eNorm_eq_self, Module.finrank_self, Nat.cast_one]
      have hker_y' : Measurable (fun y' : Fin n → ℝ ↦ ∏ i : Fin n, ‖x' i - y' i‖ₑ ^ (β - 1)) :=
        Finset.measurable_prod Finset.univ fun i _ ↦
          (measurable_const.sub (measurable_pi_apply i)).eNorm.pow_const _
      exact lintegral_const_mul'' (‖x₀ - y₀‖ₑ ^ (β - 1)) (hker_y'.aemeasurable.mul hy₀)
    let H : (Fin n → ℝ) → ℝ → ℝ≥0∞ := fun x' y₀ ↦
      prodRieszPotPi β (fun y' ↦ f (Fin.cons y₀ y')) x'
    have hH_meas : AEMeasurable (Function.uncurry H) (volume.prod volume) := by
      have hker : Measurable (fun q : ((Fin n → ℝ) × ℝ) × (Fin n → ℝ) ↦
          ∏ i : Fin n, ‖q.1.1 i - q.2 i‖ₑ ^ (β - 1)) :=
        Finset.measurable_prod Finset.univ fun i _ ↦
          (((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)).sub
            ((measurable_pi_apply i).comp measurable_snd)).eNorm.pow_const _
      have hf_q : AEMeasurable (fun q : ((Fin n → ℝ) × ℝ) × (Fin n → ℝ) ↦
          f (Fin.cons q.1.2 q.2)) ((volume.prod volume).prod volume) := by
        have hqmp : QuasiMeasurePreserving
            (fun q : ((Fin n → ℝ) × ℝ) × (Fin n → ℝ) ↦ (q.1.2, q.2))
            ((volume.prod volume).prod volume) (volume.prod volume) := by
          have h1 : MeasurePreserving
              (fun q : ((Fin n → ℝ) × ℝ) × (Fin n → ℝ) ↦ (q.1.1, (q.1.2, q.2)))
              ((volume.prod volume).prod volume) (volume.prod (volume.prod volume)) :=
            MeasureTheory.measurePreserving_prodAssoc volume volume volume
          exact (Measure.quasiMeasurePreserving_snd (μ := volume) (ν := volume.prod volume)).comp
            h1.quasiMeasurePreserving
        exact hf_prod.comp_quasiMeasurePreserving hqmp
      exact (hker.aemeasurable.mul hf_q).lintegral_prod_right'
    have hH_slice_x' : ∀ᵐ x' : Fin n → ℝ ∂volume, AEMeasurable (H x') volume :=
      ae_aemeasurable_curry_left hH_meas
    have h1d_slice : ∀ᵐ x' : Fin n → ℝ ∂volume,
        ∫⁻ x₀ : ℝ, prodRieszPotPi β f (Fin.cons x₀ x') ^ (s : ℝ) ∂volume ≤
          (C₁ : ℝ≥0∞) ^ (s : ℝ) *
            (∫⁻ y₀ : ℝ, H x' y₀ ^ (q : ℝ) ∂volume) ^ ((s : ℝ) / (q : ℝ)) := by
      filter_upwards [hH_slice_x'] with x' hx'
      have hbound := hC₁ (H x')
      have hlhs_meas : AEMeasurable (TauCeti.rieszPotential volume β (H x')) volume :=
        TauCeti.aemeasurable_rieszPotential (by simpa only [eNorm_eq_self] using hx')
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hs0 ENNReal.coe_ne_top
          hlhs_meas.aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.coe_ne_top hx'.aestronglyMeasurable]
        at hbound
      simp only [eNorm_eq_self, ENNReal.coe_toReal] at hbound
      have hpow := ENNReal.rpow_le_rpow hbound hs_pos.le
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hs_pos.ne', ENNReal.rpow_one,
        ENNReal.mul_rpow_of_nonneg _ _ hs_pos.le, ← ENNReal.rpow_mul, one_div_mul_eq_div] at hpow
      simpa only [hsplit] using hpow
    have hstep1 : eLpNorm (prodRieszPotPi β f) s volume ≤
        (C₁ : ℝ≥0∞) *
          ((∫⁻ x' : Fin n → ℝ,
            (∫⁻ y₀ : ℝ, H x' y₀ ^ (q : ℝ) ∂volume) ^ ((s : ℝ) / (q : ℝ)) ∂volume) ^
              (1 / ((s : ℝ) / (q : ℝ)))) ^ (1 / (q : ℝ)) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hs0 ENNReal.coe_ne_top
        (aemeasurable_prodRieszPotPi hf).aestronglyMeasurable]
      simp only [eNorm_eq_self, ENNReal.coe_toReal]
      rw [← hmp_symm.lintegral_comp_emb e.symm.measurableEmbedding]
      have hmeas_s : AEMeasurable
          (fun p : ℝ × (Fin n → ℝ) ↦ prodRieszPotPi β f (e.symm p) ^ (s : ℝ))
          (volume.prod volume) :=
        ((aemeasurable_prodRieszPotPi hf).comp_quasiMeasurePreserving
          hmp_symm.quasiMeasurePreserving).pow_const _
      rw [lintegral_prod_symm _ hmeas_s]
      have hint_le : ∫⁻ x' : Fin n → ℝ, ∫⁻ x₀ : ℝ,
            prodRieszPotPi β f (Fin.cons x₀ x') ^ (s : ℝ) ∂volume ∂volume ≤
          (C₁ : ℝ≥0∞) ^ (s : ℝ) *
            ∫⁻ x' : Fin n → ℝ,
              (∫⁻ y₀ : ℝ, H x' y₀ ^ (q : ℝ) ∂volume) ^ ((s : ℝ) / (q : ℝ)) ∂volume := by
        rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hs_pos.le ENNReal.coe_ne_top)]
        exact lintegral_mono_ae h1d_slice
      have hcons_eq : ∫⁻ x' : Fin n → ℝ, ∫⁻ x₀ : ℝ,
            prodRieszPotPi β f (e.symm (x₀, x')) ^ (s : ℝ) ∂volume ∂volume =
          ∫⁻ x' : Fin n → ℝ, ∫⁻ x₀ : ℝ,
            prodRieszPotPi β f (Fin.cons x₀ x') ^ (s : ℝ) ∂volume ∂volume := by
        simp_rw [hcons]
      rw [hcons_eq]
      calc (∫⁻ x' : Fin n → ℝ, ∫⁻ x₀ : ℝ,
              prodRieszPotPi β f (Fin.cons x₀ x') ^ (s : ℝ) ∂volume ∂volume) ^ (1 / (s : ℝ))
          ≤ ((C₁ : ℝ≥0∞) ^ (s : ℝ) *
              ∫⁻ x' : Fin n → ℝ,
                (∫⁻ y₀ : ℝ, H x' y₀ ^ (q : ℝ) ∂volume) ^ ((s : ℝ) / (q : ℝ)) ∂volume) ^
              (1 / (s : ℝ)) :=
            ENNReal.rpow_le_rpow hint_le (by positivity)
        _ = (C₁ : ℝ≥0∞) *
              ((∫⁻ x' : Fin n → ℝ,
                (∫⁻ y₀ : ℝ, H x' y₀ ^ (q : ℝ) ∂volume) ^ ((s : ℝ) / (q : ℝ)) ∂volume) ^
                  (1 / ((s : ℝ) / (q : ℝ)))) ^ (1 / (q : ℝ)) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
              mul_one_div_cancel hs_pos.ne', ENNReal.rpow_one, ← ENNReal.rpow_mul]
            congr 2
            field_simp [hq_pos.ne', hs_pos.ne']
    have hmink := TauCeti.lintegral_Lp_lintegral_le (μ := (volume : Measure (Fin n → ℝ)))
      (ν := (volume : Measure ℝ)) (f := fun x' y₀ ↦ H x' y₀ ^ (q : ℝ))
      (hH_meas.pow_const (q : ℝ)) hr_ge1
    have hIH_slice : ∀ᵐ y₀ : ℝ ∂volume,
        (∫⁻ x' : Fin n → ℝ, (H x' y₀ ^ (q : ℝ)) ^ ((s : ℝ) / (q : ℝ)) ∂volume) ^
            (1 / ((s : ℝ) / (q : ℝ))) ≤
          ((C₁ : ℝ≥0∞) ^ n) ^ (q : ℝ) *
            ∫⁻ y' : Fin n → ℝ, f (Fin.cons y₀ y') ^ (q : ℝ) ∂volume := by
      filter_upwards [hf_slice] with y₀ hy₀
      have hih_y := ih (fun y' ↦ f (Fin.cons y₀ y')) hy₀
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hs0 ENNReal.coe_ne_top
          (aemeasurable_prodRieszPotPi hy₀).aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.coe_ne_top hy₀.aestronglyMeasurable]
        at hih_y
      simp only [eNorm_eq_self, ENNReal.coe_toReal] at hih_y
      have hpow := ENNReal.rpow_le_rpow hih_y hq_pos.le
      rw [← ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le, ← ENNReal.rpow_mul,
        one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one] at hpow
      have h1 : ∀ x' : Fin n → ℝ, (H x' y₀ ^ (q : ℝ)) ^ ((s : ℝ) / (q : ℝ)) =
          prodRieszPotPi β (fun y' ↦ f (Fin.cons y₀ y')) x' ^ (s : ℝ) := fun x' ↦ by
        rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hq_pos.ne']
      have h2 : 1 / ((s : ℝ) / (q : ℝ)) = 1 / (s : ℝ) * (q : ℝ) := by
        field_simp [hq_pos.ne', hs_pos.ne']
      simp_rw [h1]
      rwa [h2]
    have hstep2 : (∫⁻ x' : Fin n → ℝ,
          (∫⁻ y₀ : ℝ, H x' y₀ ^ (q : ℝ) ∂volume) ^ ((s : ℝ) / (q : ℝ)) ∂volume) ^
            (1 / ((s : ℝ) / (q : ℝ))) ≤
        ((C₁ : ℝ≥0∞) ^ n) ^ (q : ℝ) * (eLpNorm f q volume) ^ (q : ℝ) := by
      refine hmink.trans ?_
      refine (lintegral_mono_ae hIH_slice).trans_eq ?_
      rw [lintegral_const_mul' _ _
        (ENNReal.rpow_ne_top_of_nonneg hq_pos.le (ENNReal.pow_ne_top ENNReal.coe_ne_top))]
      congr 1
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.coe_ne_top hf.aestronglyMeasurable]
      simp only [eNorm_eq_self, ENNReal.coe_toReal]
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one,
        ← hmp_symm.lintegral_comp_emb e.symm.measurableEmbedding]
      have hfq_eq : (fun p : ℝ × (Fin n → ℝ) ↦ f (e.symm p) ^ (q : ℝ)) =
          fun p : ℝ × (Fin n → ℝ) ↦ f (Fin.cons p.1 p.2) ^ (q : ℝ) := by
        ext ⟨t, v⟩
        rw [hcons]
      rw [hfq_eq, lintegral_prod _ (hf_prod.pow_const (q : ℝ))]
    calc eLpNorm (prodRieszPotPi β f) s volume
        ≤ (C₁ : ℝ≥0∞) *
            ((∫⁻ x' : Fin n → ℝ,
              (∫⁻ y₀ : ℝ, H x' y₀ ^ (q : ℝ) ∂volume) ^ ((s : ℝ) / (q : ℝ)) ∂volume) ^
                (1 / ((s : ℝ) / (q : ℝ)))) ^ (1 / (q : ℝ)) := hstep1
      _ ≤ (C₁ : ℝ≥0∞) *
            (((C₁ : ℝ≥0∞) ^ n) ^ (q : ℝ) * (eLpNorm f q volume) ^ (q : ℝ)) ^ (1 / (q : ℝ)) := by
          gcongr
      _ = (C₁ : ℝ≥0∞) ^ (n + 1) * eLpNorm f q volume := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            ← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one, ENNReal.rpow_one,
            ← mul_assoc, pow_succ']

/-- **Iterated 1D Hardy–Littlewood–Sobolev inequality on $\mathbb{R}^d$**: for $1 < q < s$ and
$\beta = 1/q - 1/s$, the coordinate-product Riesz potential $I_\beta^{\otimes d}$ maps
$L^q(\mathbb{R}^d)$ boundedly into $L^s(\mathbb{R}^d)$. -/
theorem exists_eLpNorm_prodRieszPot_le {d : ℕ} {q s : ℝ} (hq : 1 < q) (hqs : q < s) :
    ∃ C : ℝ≥0, ∀ f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞, AEMeasurable f volume →
      eLpNorm (prodRieszPot (1 / q - 1 / s) f) (ENNReal.ofReal s) volume ≤
        C * eLpNorm f (ENNReal.ofReal q) volume := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hs0 : 0 < s := hq0.trans hqs
  let q₀ : ℝ≥0 := q.toNNReal
  let s₀ : ℝ≥0 := s.toNNReal
  have hq₀ : (q₀ : ℝ) = q := Real.coe_toNNReal q hq0.le
  have hs₀ : (s₀ : ℝ) = s := Real.coe_toNNReal s hs0.le
  have hq_gt1 : 1 < q₀ := by exact_mod_cast hq₀.symm ▸ hq
  have hqs₀ : q₀ < s₀ := by exact_mod_cast hq₀.symm ▸ hs₀.symm ▸ hqs
  have hβ0 : 0 < 1 / q - 1 / s := sub_pos.2 (one_div_lt_one_div_of_lt hq0 hqs)
  have hβ_eq : (s₀ : ℝ)⁻¹ = (q₀ : ℝ)⁻¹ - (1 / q - 1 / s) := by
    rw [hq₀, hs₀, one_div, one_div]
    ring
  obtain ⟨C₁, hC₁⟩ := exists_eLpNorm_prodRieszPotPi_le hβ0 hq_gt1 hqs₀ hβ_eq
  refine ⟨C₁ ^ d, fun f hf ↦ ?_⟩
  let e : (Fin d → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin d) := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin d)
  have hf_pi : AEMeasurable (f ∘ e) volume :=
    hf.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
  have hcomp : prodRieszPot (1 / q - 1 / s) f ∘ e = prodRieszPotPi (1 / q - 1 / s) (f ∘ e) := by
    ext x
    simp only [Function.comp_apply, prodRieszPot_def, prodRieszPotPi]
    rw [← hmp.lintegral_comp_emb e.measurableEmbedding]
    rfl
  have hpot_meas : AEMeasurable (prodRieszPot (1 / q - 1 / s) f) volume := by
    have h1 := aemeasurable_prodRieszPotPi (β := 1 / q - 1 / s) hf_pi
    rw [← hcomp] at h1
    have h2 := h1.comp_quasiMeasurePreserving hmp.symm.quasiMeasurePreserving
    have hid : (prodRieszPot (1 / q - 1 / s) f ∘ e) ∘ e.symm =
        prodRieszPot (1 / q - 1 / s) f := by
      ext x; simp
    rwa [hid] at h2
  have hq_ofReal : ENNReal.ofReal q = (q₀ : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal, hq₀]
  have hs_ofReal : ENNReal.ofReal s = (s₀ : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal, hs₀]
  rw [hq_ofReal, hs_ofReal, ← eLpNorm_comp_measurePreserving hpot_meas.aestronglyMeasurable hmp,
    ← eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hmp, hcomp, ENNReal.coe_pow]
  exact hC₁ d (f ∘ e) hf_pi

end ProductRieszPotential

end TauCeti.PDE
