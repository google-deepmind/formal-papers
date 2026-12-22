module

public import PaperLib.Analysis.SpecialFunctions.MeijerG
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Archimedean
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Bounds
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.ExponentialMellin
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Integrability
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.MellinShift
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.RealFactor
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Values

/-!
# Bessel-$K$ and Adamchik–Marichev Primitive Reductions of the Meijer $G$-Function

Canonical Mellin–Barnes `Real.meijerG` reductions for $G^{2,0}_{0,2}(x \mid - ; a, b)$
(Gradshteyn & Ryzhik 9.34.3) and $G^{2,1}_{1,3}(x \mid 1 ; a, b, 0)$ (Adamchik & Marichev 1990,
Eq. (26)), all proved under standard Lean axioms.

## References

* Huan Zhang, Zhengtao Liao, Zheng Shi, Guanghua Yang, Qingping Dou, et al., *Outage Performance
  Analysis of Type-I HARQ Aided V2V Communications*, arXiv:2209.14766 (2022) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace Real

/-! ### Private analytic helpers for $G^{2,0}_{0,2}$ -/

private lemma integral_ofReal_complex {μ : Measure ℝ} (f : ℝ → ℝ) :
    ∫ x, (f x : ℂ) ∂μ = ((∫ x, f x ∂μ : ℝ) : ℂ) := integral_ofReal

private lemma integral_cexp_neg_mul_cpow {z : ℂ} (hz : 0 < z.re) :
    (∫ t in Ioi (0 : ℝ), Complex.exp (-t) * (t : ℂ) ^ (z - 1)) = Complex.Gamma z := by
  rw [Complex.Gamma_eq_integral hz, Complex.GammaIntegral]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
    rw [Complex.ofReal_exp, Complex.ofReal_neg]

private lemma measurable_cpow_const_ofReal (c : ℂ) : Measurable fun x : ℝ ↦ (x : ℂ) ^ c := by
  simp_rw [Complex.cpow_def]
  exact Measurable.ite (Complex.continuous_ofReal.measurable (measurableSet_singleton 0))
    measurable_const (Complex.continuous_exp.measurable.comp
      ((Complex.measurable_log.comp Complex.continuous_ofReal.measurable).mul measurable_const))

private lemma continuous_gamma_vertical {σ : ℝ} (hσ : 0 < σ) :
    Continuous fun t : ℝ ↦ Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I) := by
  refine continuous_iff_continuousAt.mpr fun t ↦
    (Complex.differentiableAt_Gamma _ fun m hm ↦ ?_).continuousAt.comp (by fun_prop)
  have hr := congrArg Complex.re hm; simp at hr; linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma verticalIntegrable_gamma_add_mul_gamma_add {a b σ : ℝ} (ha : 0 < a + σ)
    (hb : 0 < b + σ) :
    Complex.VerticalIntegrable
      (fun u : ℂ ↦ Complex.Gamma ((a : ℂ) + u) * Complex.Gamma ((b : ℂ) + u)) σ := by
  have h1 : Integrable
      (fun t : ℝ ↦ Complex.Gamma ((a : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I))) volume :=
    (Complex.verticalIntegrable_Gamma (σ := a + σ) fun n _ ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) n]).congr
      (Eventually.of_forall fun _ ↦ congrArg Complex.Gamma (by push_cast; ring))
  have h2 : Continuous (fun t : ℝ ↦ Complex.Gamma ((b : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I))) :=
    (continuous_gamma_vertical hb).congr fun _ ↦ congrArg Complex.Gamma (by push_cast; ring)
  refine (h1.norm.const_mul (Gamma (b + σ))).mono'
    (h1.aestronglyMeasurable.mul h2.aestronglyMeasurable) (Eventually.of_forall fun t ↦ ?_)
  rw [norm_mul, mul_comm]
  have hre : 0 < ((b : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I)).re := by simp [hb]
  exact mul_le_mul_of_nonneg_right
    (by simpa [add_assoc] using Complex.norm_Gamma_le_Gamma_re hre) (norm_nonneg _)

private def g20 (a b x : ℝ) : ℝ :=
  if 0 < x then 2 * x ^ ((a + b) / 2) * besselK |a - b| (2 * √x) else 0

private lemma g20_integrand_eq_basset (a b : ℝ) {x w : ℝ} (hx : 0 < x) (hw : 0 < w) :
    √x * ((√x * w) ^ (a - 1) * exp (-(√x * w)) * (x / (√x * w)) ^ b *
        exp (-(x / (√x * w)))) =
      x ^ ((a + b) / 2) * (w ^ (a - b - 1) * exp (-(2 * √x / 2) * (w + w⁻¹))) := by
  have hsq : 0 < √x := sqrt_pos.mpr hx
  rw [show x / (√x * w) = √x * w⁻¹ by rw [div_mul_eq_div_div, div_sqrt, div_eq_mul_inv],
    mul_rpow hsq.le hw.le, mul_rpow hsq.le (inv_pos.mpr hw).le, inv_rpow hw.le, ← rpow_neg hw.le]
  have hx_pow : √x * (√x) ^ (a - 1) * (√x) ^ b = x ^ ((a + b) / 2) := by
    have h1 : √x * (√x) ^ (a - 1) = (√x) ^ a := by
      conv_rhs => rw [show a = 1 + (a - 1) by ring, rpow_add hsq, rpow_one]
    rw [h1, ← rpow_add hsq, sqrt_eq_rpow, ← rpow_mul hx.le]; congr 1; ring
  have hw_pow : w ^ (a - 1) * w ^ (-b) = w ^ (a - b - 1) := by rw [← rpow_add hw]; congr 1; ring
  have hexp : exp (-(√x * w)) * exp (-(√x * w⁻¹)) = exp (-(2 * √x / 2) * (w + w⁻¹)) := by
    rw [← exp_add]; congr 1; ring
  rw [← hx_pow, ← hw_pow, ← hexp]; ring

private lemma g20_eq_integral (a b : ℝ) {x : ℝ} (hx : 0 < x) :
    g20 a b x = ∫ u in Ioi (0 : ℝ), u ^ (a - 1) * exp (-u) * (x / u) ^ b * exp (-(x / u)) := by
  have hsq : 0 < √x := sqrt_pos.mpr hx
  have hsub := integral_comp_mul_left_Ioi
    (fun u : ℝ ↦ u ^ (a - 1) * exp (-u) * (x / u) ^ b * exp (-(x / u))) 0 hsq
  rw [mul_zero, smul_eq_mul] at hsub
  have hsub' : (∫ u in Ioi (0 : ℝ), u ^ (a - 1) * exp (-u) * (x / u) ^ b * exp (-(x / u))) =
      x ^ ((a + b) / 2) * ∫ w in Ioi (0 : ℝ),
        w ^ (a - b - 1) * exp (-(2 * √x / 2) * (w + w⁻¹)) := by
    rw [← integral_const_mul, ← mul_inv_cancel_left₀ hsq.ne' (∫ u in Ioi 0, _), ← hsub,
      ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ g20_integrand_eq_basset a b hx hw
  have hK : besselK |a - b| (2 * √x) = besselK (a - b) (2 * √x) := by
    rcases le_total 0 (a - b) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, besselK_neg_left]
  rw [g20, ite_eq_left_iff.mpr fun h ↦ absurd hx h, hK,
    besselK_eq_basset_integral (a - b) (mul_pos two_pos hsq), hsub']; ring

private lemma continuousOn_g20_Ioi (a b : ℝ) : ContinuousOn (g20 a b) (Ioi 0) := by
  have hK : ContinuousOn (fun x : ℝ ↦ besselK |a - b| (2 * √x)) (Ioi 0) :=
    (contDiffOn_besselK_Ioi _).continuousOn.comp (continuous_const.mul continuous_sqrt).continuousOn
      (fun x (hx : 0 < x) ↦ mul_pos two_pos (sqrt_pos.mpr hx))
  exact (((continuousOn_const (c := (2 : ℝ))).mul (continuousOn_id.rpow_const
    (p := (a + b) / 2) fun x (hx : 0 < x) ↦ Or.inl hx.ne')).mul hK).congr
    fun x (hx : 0 < x) ↦ by simp [g20, hx]

private lemma measurable_g20 (a b : ℝ) : Measurable (g20 a b) := by
  classical
  refine measurable_of_isOpen fun s hs ↦ ?_
  have hpre : g20 a b ⁻¹' s = (Ioi (0 : ℝ) ∩ g20 a b ⁻¹' s) ∪
      if (0 : ℝ) ∈ s then (Ioi (0 : ℝ))ᶜ else ∅ := by
    ext x; by_cases hx : 0 < x
    · simp [hx]
    · by_cases hmem : (0 : ℝ) ∈ s <;> simp [g20, hx, hmem, not_lt.mp hx]
  rw [hpre]
  exact ((continuousOn_g20_Ioi a b).isOpen_inter_preimage isOpen_Ioi hs).measurableSet.union
    (by split_ifs; exacts [measurableSet_Ioi.compl, MeasurableSet.empty])

private lemma integrable_g20_prod {a b : ℝ} {u : ℂ} (ha : 0 < a + u.re) (hb : 0 < b + u.re) :
    Integrable (Function.uncurry fun x t : ℝ ↦
        (x : ℂ) ^ (u - 1) * ((t ^ (a - 1) * exp (-t) * (x / t) ^ b * exp (-(x / t)) : ℝ) : ℂ))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  let H : ℝ → ℝ → ℂ := fun x t ↦
    (x : ℂ) ^ (u - 1) * ((t ^ (a - 1) * exp (-t) * (x / t) ^ b * exp (-(x / t)) : ℝ) : ℂ)
  have hmeas : Measurable (Function.uncurry H) :=
    ((measurable_cpow_const_ofReal (u - 1)).comp measurable_fst).mul
      (Complex.continuous_ofReal.measurable.comp (by fun_prop))
  rw [integrable_prod_iff' hmeas.aestronglyMeasurable]
  have hslice : ∀ t ∈ Ioi (0 : ℝ), IntegrableOn (fun x : ℝ ↦ H x t) (Ioi 0) ∧
      (∫ x in Ioi (0 : ℝ), ‖H x t‖) = t ^ (a + u.re - 1) * exp (-t) * Gamma (b + u.re) := by
    intro t (ht : 0 < t)
    have hnorm_x : ∀ x ∈ Ioi (0 : ℝ), ‖H x t‖ = (t ^ (a + u.re - 1) * exp (-t) * t⁻¹) *
        (exp (-(t⁻¹ * x)) * (t⁻¹ * x) ^ (b + u.re - 1)) := by
      intro x (hx : 0 < x)
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.sub_re, Complex.one_re,
        Complex.norm_real, norm_of_nonneg (by positivity), div_eq_inv_mul,
        mul_rpow (inv_pos.mpr ht).le hx.le, mul_rpow (inv_pos.mpr ht).le hx.le,
        inv_rpow ht.le, inv_rpow ht.le, ← rpow_neg ht.le, ← rpow_neg ht.le]
      have ht_pow : t ^ (a + u.re - 1) * t⁻¹ * t ^ (-(b + u.re - 1)) = t ^ (a - 1) * t ^ (-b) := by
        rw [← rpow_neg_one t, ← rpow_add ht, ← rpow_add ht, ← rpow_add ht]; congr 1; ring
      rw [show x ^ (b + u.re - 1) = x ^ (u.re - 1) * x ^ b by rw [← rpow_add hx]; congr 1; ring]
      linear_combination (exp (-t) * exp (-(t⁻¹ * x)) * (x ^ (u.re - 1) * x ^ b)) * ht_pow.symm
    have hint_norm : IntegrableOn (fun x : ℝ ↦ ‖H x t‖) (Ioi 0) :=
      IntegrableOn.congr_fun ((((integrable_indicator_iff measurableSet_Ioi).mpr
        (GammaIntegral_convergent hb)).comp_mul_left' (inv_ne_zero ht.ne')).integrableOn.const_mul
        (t ^ (a + u.re - 1) * exp (-t) * t⁻¹))
        (fun x (hx : 0 < x) ↦ by rw [hnorm_x x hx, indicator_of_mem (mul_pos (inv_pos.mpr ht) hx)])
        measurableSet_Ioi
    refine ⟨(integrable_norm_iff
      (hmeas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable).mp hint_norm, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi hnorm_x, integral_const_mul,
      integral_comp_mul_left_Ioi (fun v ↦ exp (-v) * v ^ (b + u.re - 1)) 0 (inv_pos.mpr ht),
      mul_zero, inv_inv, smul_eq_mul, ← Gamma_eq_integral hb]; field_simp [ht.ne']
  refine ⟨?_, IntegrableOn.congr_fun ((GammaIntegral_convergent ha).mul_const (Gamma (b + u.re)))
    (fun t ht ↦ by dsimp only [Function.uncurry_apply_pair]; rw [(hslice t ht).2]; ring)
    measurableSet_Ioi⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using (hslice t ht).1

private lemma hasMellin_g20 {a b : ℝ} {u : ℂ} (ha : 0 < a + u.re) (hb : 0 < b + u.re) :
    HasMellin (fun x : ℝ ↦ (g20 a b x : ℂ)) u
      (Complex.Gamma ((a : ℂ) + u) * Complex.Gamma ((b : ℂ) + u)) := by
  let H : ℝ → ℝ → ℂ := fun x t ↦
    (x : ℂ) ^ (u - 1) * ((t ^ (a - 1) * exp (-t) * (x / t) ^ b * exp (-(x / t)) : ℝ) : ℂ)
  have hint := integrable_g20_prod ha hb
  have hslice_x : ∀ x ∈ Ioi (0 : ℝ),
      ∫ t in Ioi (0 : ℝ), H x t = (x : ℂ) ^ (u - 1) • (g20 a b x : ℂ) := fun x hx ↦ by
    rw [integral_const_mul, integral_ofReal_complex, ← g20_eq_integral a b hx, smul_eq_mul]
  refine ⟨IntegrableOn.congr_fun hint.integral_prod_left hslice_x measurableSet_Ioi, ?_⟩
  rw [mellin, ← setIntegral_congr_fun measurableSet_Ioi hslice_x,
    MeasureTheory.integral_integral_swap hint]
  have hslice_t : ∀ t ∈ Ioi (0 : ℝ), ∫ x in Ioi (0 : ℝ), H x t =
      (Complex.exp (-t) * (t : ℂ) ^ ((a : ℂ) + u - 1)) * Complex.Gamma ((b : ℂ) + u) := by
    intro t (ht : 0 < t)
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hsub := integral_comp_mul_left_Ioi (fun x : ℝ ↦ H x t) 0 ht
    rw [mul_zero] at hsub
    have h1 : (∫ x in Ioi (0 : ℝ), H x t) = ∫ v in Ioi (0 : ℝ), (t : ℂ) * H (t * v) t := by
      rw [integral_const_mul, ← Complex.real_smul, hsub, smul_smul, mul_inv_cancel₀ ht.ne',
        one_smul]
    have hcongr : ∀ v ∈ Ioi (0 : ℝ), (t : ℂ) * H (t * v) t =
        (Complex.exp (-t) * (t : ℂ) ^ ((a : ℂ) + u - 1)) *
          (Complex.exp (-v) * (v : ℂ) ^ ((b : ℂ) + u - 1)) := by
      intro v (hv : 0 < v)
      have hv_ne : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
      dsimp only [H]
      rw [mul_div_cancel_left₀ v ht.ne', Complex.ofReal_mul,
        Complex.ofReal_mul_cpow ht.le, Complex.ofReal_mul, Complex.ofReal_mul,
        Complex.ofReal_mul, Complex.ofReal_cpow ht.le, Complex.ofReal_cpow hv.le,
        Complex.ofReal_exp, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_neg]
      have ht_pow : (t : ℂ) * ((t : ℂ) ^ (u - 1) * (t : ℂ) ^ ((a - 1 : ℝ) : ℂ)) =
          (t : ℂ) ^ ((a : ℂ) + u - 1) := by
        rw [← Complex.cpow_add _ _ ht_ne]
        conv_rhs => rw [show (a : ℂ) + u - 1 = 1 + (u - 1 + ((a - 1 : ℝ) : ℂ)) by
          push_cast; ring, Complex.cpow_add _ _ ht_ne, Complex.cpow_one]
      rw [← ht_pow, ← show (v : ℂ) ^ (u - 1) * (v : ℂ) ^ (b : ℂ) = (v : ℂ) ^ ((b : ℂ) + u - 1) by
        rw [← Complex.cpow_add _ _ hv_ne]; congr 1; ring]; ring
    rw [h1, setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      integral_cexp_neg_mul_cpow (by simp [hb])]
  rw [setIntegral_congr_fun measurableSet_Ioi hslice_t, integral_mul_const,
    integral_cexp_neg_mul_cpow (by simp [ha])]

/-! ### Bessel-$K$ evaluation and properties of $G^{2,0}_{0,2}$ -/

/-- **Bessel-$K$ reduction of $G^{2,0}_{0,2}$** (Gradshteyn & Ryzhik 9.34.3): for all
$a, b \in \mathbb{R}$ and $x > 0$,
$G^{2,0}_{0,2}(x \mid - ; a, b) = 2 x^{(a + b) / 2} K_{|a - b|}(2\sqrt{x})$. -/
theorem meijerG_two_zero_eq_besselK (a b : ℝ) {x : ℝ} (hx : 0 < x) :
    meijerG 2 0 ![] ![a, b] x = 2 * x ^ ((a + b) / 2) * besselK |a - b| (2 * √x) := by
  have hsep : MeijerGSeparated 2 0 ![] ![a, b] :=
    meijerGSeparated_iff.mpr ⟨le_rfl, le_rfl, fun _ _ hj _ ↦ absurd hj (Nat.not_lt_zero _)⟩
  have hvalid := meijerGValidAbscissa_iff.mp (meijerGValidAbscissa_meijerGAbscissa hsep)
  set σ : ℝ := meijerGAbscissa 2 0 ![] ![a, b]
  have haσ : 0 < a + σ := by have h0 := hvalid.2.2.1 0 (by decide); simp at h0; linarith
  have hbσ : 0 < b + σ := by have h1 := hvalid.2.2.1 1 (by decide); simp at h1; linarith
  have hK : ∀ u : ℂ, Complex.meijerGKernel 2 0 (fun j : Fin 0 ↦ ((![ ] j : ℝ) : ℂ))
      (fun k : Fin 2 ↦ ((![a, b] k : ℝ) : ℂ)) u =
      Complex.Gamma ((a : ℂ) + u) * Complex.Gamma ((b : ℂ) + u) := fun u ↦ by
    rw [Complex.meijerGKernel_def, Fin.prod_univ_two, Fin.prod_univ_zero, mul_one]; simp
  simpa [g20, hx] using meijerG_eq_of_mellin hx hsep
    ((continuousOn_g20_Ioi a b).continuousAt (Ioi_mem_nhds hx))
    (hasMellin_g20 (u := (σ : ℂ)) (by simpa using haσ) (by simpa using hbσ)).1
    (fun t ↦ by rw [(hasMellin_g20 (u := (σ : ℂ) + (t : ℂ) * Complex.I)
      (by simp [haσ]) (by simp [hbσ])).2, hK])
    ((verticalIntegrable_gamma_add_mul_gamma_add haσ hbσ).congr
      (Eventually.of_forall fun _ ↦ (hK _).symm))

private lemma meijerG_two_zero_eq_g20 (a b x : ℝ) : meijerG 2 0 ![] ![a, b] x = g20 a b x := by
  by_cases hx : 0 < x
  · rw [meijerG_two_zero_eq_besselK a b hx, g20, ite_eq_left_iff.mpr fun h ↦ absurd hx h]
  · rw [meijerG_of_nonpos _ _ _ _ (not_lt.mp hx), g20, ite_eq_right_iff.mpr fun h ↦ absurd h hx]

/-- Multiplicative Gamma-convolution integral representation of $G^{2,0}_{0,2}(x \mid - ; a, b)$
for $x > 0$. -/
theorem meijerG_two_zero_eq_integral (a b : ℝ) {x : ℝ} (hx : 0 < x) :
    meijerG 2 0 ![] ![a, b] x =
      ∫ u in Ioi (0 : ℝ), u ^ (a - 1) * exp (-u) * (x / u) ^ b * exp (-(x / u)) := by
  rw [meijerG_two_zero_eq_g20, g20_eq_integral a b hx]

/-- Parameter symmetry $G^{2,0}_{0,2}(x \mid - ; a, b) = G^{2,0}_{0,2}(x \mid - ; b, a)$. -/
theorem meijerG_two_zero_comm (a b x : ℝ) :
    meijerG 2 0 ![] ![a, b] x = meijerG 2 0 ![] ![b, a] x := by
  by_cases hx : 0 < x
  · rw [meijerG_two_zero_eq_besselK a b hx, meijerG_two_zero_eq_besselK b a hx, add_comm a b,
      abs_sub_comm a b]
  · rw [meijerG_of_nonpos _ _ _ _ (not_lt.mp hx), meijerG_of_nonpos _ _ _ _ (not_lt.mp hx)]

/-- Strict positivity of $G^{2,0}_{0,2}(x \mid - ; a, b)$ for $x > 0$. -/
theorem meijerG_two_zero_pos (a b : ℝ) {x : ℝ} (hx : 0 < x) :
    0 < meijerG 2 0 ![] ![a, b] x := by
  rw [meijerG_two_zero_eq_besselK a b hx]
  exact mul_pos (mul_pos two_pos (rpow_pos_of_pos hx _))
    (besselK_pos _ (mul_pos two_pos (sqrt_pos.mpr hx)))

/-- Nonnegativity of $G^{2,0}_{0,2}(x \mid - ; a, b)$ for all $x \in \mathbb{R}$. -/
theorem meijerG_two_zero_nonneg (a b x : ℝ) : 0 ≤ meijerG 2 0 ![] ![a, b] x := by
  by_cases hx : 0 < x
  · exact (meijerG_two_zero_pos a b hx).le
  · rw [meijerG_of_nonpos _ _ _ _ (not_lt.mp hx)]

/-- **Mellin transform of $G^{2,0}_{0,2}$**: for $|a - b| < a + b + 2 s$ (equivalently
$s > -\min(a, b)$), $\int_0^\infty x^{s - 1} G^{2,0}_{0,2}(x \mid - ; a, b)\,dx =
\Gamma(a + s)\,\Gamma(b + s)$. -/
theorem integral_rpow_mul_meijerG_two_zero {a b s : ℝ} (hs : |a - b| < a + b + 2 * s) :
    ∫ x in Ioi (0 : ℝ), x ^ (s - 1) * meijerG 2 0 ![] ![a, b] x =
      Gamma (a + s) * Gamma (b + s) := by
  have has : 0 < a + s := by linarith [(abs_lt.mp hs).1]
  have hbs : 0 < b + s := by linarith [(abs_lt.mp hs).2]
  have hm := (hasMellin_g20 (u := (s : ℂ)) (by simpa using has) (by simpa using hbs)).2
  apply Complex.ofReal_injective
  rw [← integral_ofReal_complex, Complex.ofReal_mul, ← Complex.Gamma_ofReal,
    ← Complex.Gamma_ofReal, Complex.ofReal_add, Complex.ofReal_add, ← hm, mellin]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
  rw [meijerG_two_zero_eq_g20, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_cpow hx.le,
    Complex.ofReal_sub, Complex.ofReal_one]

/-! ### Private analytic helpers for $G^{2,1}_{1,3}$ -/

private lemma g21_prod_integrand_eq (a b : ℝ) {y u : ℝ} (hy : 0 < y) (hu : 0 < u) :
    u ^ (a - 1) * exp (-u) * (y / u) ^ b * exp (-(y / u)) / y =
      (u ^ (a - 1) * exp (-u)) * (u⁻¹ * ((y / u) ^ (b - 1) * exp (-(y / u)))) := by
  have hpow : (y / u) ^ b = (y / u) ^ (b - 1) * (y / u) := by
    conv_lhs => rw [show b = (b - 1) + 1 by ring, rpow_add (div_pos hy hu), rpow_one]
  rw [hpow]; field_simp [hy.ne', hu.ne']

private lemma integral_g21_prod_y (a b : ℝ) {x u : ℝ} (hx : 0 < x) (hu : 0 < u) :
    (∫ y in Ioc (0 : ℝ) x, u ^ (a - 1) * exp (-u) * (y / u) ^ b * exp (-(y / u)) / y) =
      u ^ (a - 1) * exp (-u) * TauCeti.lowerIncompleteGamma b (x / u) := by
  rw [setIntegral_congr_fun measurableSet_Ioc (fun y hy ↦ g21_prod_integrand_eq a b hy.1 hu),
    integral_const_mul, integral_const_mul, ← intervalIntegral.integral_of_le hx.le,
    intervalIntegral.inv_mul_integral_comp_div (f := fun v ↦ v ^ (b - 1) * exp (-v)),
    zero_div, ← TauCeti.lowerIncompleteGamma_eq_integral (div_pos hx hu).le]

private lemma integrable_meijerG_two_zero_div_prod {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) :
    Integrable (Function.uncurry fun y u : ℝ ↦
        u ^ (a - 1) * exp (-u) * (y / u) ^ b * exp (-(y / u)) / y)
      ((volume.restrict (Ioc (0 : ℝ) x)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  let F : ℝ → ℝ → ℝ := fun y u ↦ u ^ (a - 1) * exp (-u) * (y / u) ^ b * exp (-(y / u)) / y
  rw [integrable_prod_iff' (by fun_prop : Measurable (Function.uncurry F)).aestronglyMeasurable]
  have hslice : ∀ u ∈ Ioi (0 : ℝ), IntegrableOn (fun y : ℝ ↦ F y u) (Ioc 0 x) ∧
      (∫ y in Ioc (0 : ℝ) x, ‖F y u‖) =
        u ^ (a - 1) * exp (-u) * TauCeti.lowerIncompleteGamma b (x / u) := by
    intro u (hu : 0 < u)
    have hcomp := (TauCeti.intervalIntegrable_rpow_mul_exp_neg (p := b - 1) (by linarith) 0
      (x / u)).comp_mul_left (c := u⁻¹)
    rw [zero_div, div_inv_eq_mul, div_mul_cancel₀ _ hu.ne'] at hcomp
    have hint_g : IntegrableOn (fun y : ℝ ↦ (y / u) ^ (b - 1) * exp (-(y / u))) (Ioc 0 x) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).mp hcomp).congr_fun
        (fun _ _ ↦ by rw [div_eq_inv_mul]) measurableSet_Ioc
    refine ⟨IntegrableOn.congr_fun ((hint_g.const_mul u⁻¹).const_mul (u ^ (a - 1) * exp (-u)))
      (fun y hy ↦ (g21_prod_integrand_eq a b hy.1 hu).symm) measurableSet_Ioc, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioc (fun y hy ↦
        norm_of_nonneg (div_nonneg (by have := hy.1; positivity) hy.1.le)),
      integral_g21_prod_y a b hx hu]
  have hint_u : IntegrableOn (fun u : ℝ ↦
      u ^ (a - 1) * exp (-u) * TauCeti.lowerIncompleteGamma b (x / u)) (Ioi 0) := by
    refine ((GammaIntegral_convergent ha).mul_const (Gamma b)).mono'
      ((by fun_prop : Measurable fun u : ℝ ↦ u ^ (a - 1) * exp (-u)).mul
        (TauCeti.measurable_lowerIncompleteGamma.comp
          (measurable_const.prodMk (measurable_const.div measurable_id)))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    rw [norm_of_nonneg (mul_nonneg (by positivity) (TauCeti.lowerIncompleteGamma_nonneg b _)),
      mul_comm (exp (-u))]
    exact mul_le_mul_of_nonneg_left (TauCeti.lowerIncompleteGamma_le_Gamma hb _) (by positivity)
  refine ⟨?_, IntegrableOn.congr_fun hint_u (fun u hu ↦ by
    dsimp only [Function.uncurry_apply_pair]; exact (hslice u hu).2.symm) measurableSet_Ioi⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu using (hslice u hu).1

private lemma integrableOn_meijerG_two_zero_div {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) : IntegrableOn (fun y : ℝ ↦ meijerG 2 0 ![] ![a, b] y / y) (Ioc 0 x) :=
  IntegrableOn.congr_fun (integrable_meijerG_two_zero_div_prod ha hb hx).integral_prod_left
    (fun y hy ↦ by
      simp only [Function.uncurry_apply_pair, integral_div, meijerG_two_zero_eq_integral a b hy.1])
    measurableSet_Ioc

private lemma integral_meijerG_two_zero_div_eq_integral_lowerIncompleteGamma {a b x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    (∫ y in (0 : ℝ)..x, meijerG 2 0 ![] ![a, b] y / y) =
      ∫ u in Ioi (0 : ℝ), u ^ (a - 1) * exp (-u) * TauCeti.lowerIncompleteGamma b (x / u) := by
  have hlhs : (∫ y in Ioc (0 : ℝ) x, ∫ u in Ioi (0 : ℝ),
      u ^ (a - 1) * exp (-u) * (y / u) ^ b * exp (-(y / u)) / y) =
      ∫ y in Ioc (0 : ℝ) x, meijerG 2 0 ![] ![a, b] y / y :=
    setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ by
      rw [integral_div, meijerG_two_zero_eq_integral a b hy.1]
  rw [intervalIntegral.integral_of_le hx.le, ← hlhs,
    MeasureTheory.integral_integral_swap (integrable_meijerG_two_zero_div_prod ha hb hx)]
  exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ integral_g21_prod_y a b hx hu

private def g21 (a b x : ℝ) : ℝ :=
  if 0 < x then ∫ y in (0 : ℝ)..x, meijerG 2 0 ![] ![a, b] y / y else 0

private lemma continuousAt_g21 {a b z : ℝ} (ha : 0 < a) (hb : 0 < b) (hz : 0 < z) :
    ContinuousAt (g21 a b) z := by
  have hM : 0 < z + 1 := by linarith
  have hint : IntegrableOn (fun y : ℝ ↦ meijerG 2 0 ![] ![a, b] y / y) (uIcc (0 : ℝ) (z + 1)) := by
    rw [uIcc_of_le hM.le]
    exact (integrableOn_meijerG_two_zero_div ha hb hM).congr_set_ae Ioc_ae_eq_Icc.symm
  refine ((intervalIntegral.continuousOn_primitive_interval hint).continuousAt
    (by rw [uIcc_of_le hM.le]; exact Icc_mem_nhds hz (by linarith))).congr ?_
  filter_upwards [Ioi_mem_nhds hz] with x (hx : 0 < x); simp [g21, hx]

private lemma lt_indicator_y (g : ℝ × ℝ → ℂ) (y : ℝ) :
    (fun x : ℝ ↦ ({q : ℝ × ℝ | q.2 < q.1}).indicator g (x, y)) =
      (Ioi y).indicator (fun x : ℝ ↦ g (x, y)) := by
  ext x; by_cases hx : y < x <;> simp [indicator, hx]

private lemma integrable_cone_g21 {a b : ℝ} {u : ℂ} (hau : 0 < a + u.re) (hbu : 0 < b + u.re)
    (hu : u.re < 0) :
    Integrable (Function.uncurry fun x y : ℝ ↦ ({q : ℝ × ℝ | q.2 < q.1}).indicator
        (fun q ↦ (q.1 : ℂ) ^ (u - 1) * ((meijerG 2 0 ![] ![a, b] q.2 / q.2 : ℝ) : ℂ)) (x, y))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  let f : ℝ → ℝ → ℂ := fun x y ↦ ({q : ℝ × ℝ | q.2 < q.1}).indicator
    (fun q ↦ (q.1 : ℂ) ^ (u - 1) * ((meijerG 2 0 ![] ![a, b] q.2 / q.2 : ℝ) : ℂ)) (x, y)
  have hmeas_g : Measurable (fun y : ℝ ↦ meijerG 2 0 ![] ![a, b] y) := by
    simpa only [meijerG_two_zero_eq_g20] using measurable_g20 a b
  have hmeas : Measurable (Function.uncurry f) := Measurable.indicator
    (((measurable_cpow_const_ofReal (u - 1)).comp measurable_fst).mul
      (Complex.continuous_ofReal.measurable.comp ((hmeas_g.div measurable_id).comp measurable_snd)))
    (isOpen_lt continuous_snd continuous_fst).measurableSet
  rw [integrable_prod_iff' hmeas.aestronglyMeasurable]
  have hslice : ∀ y ∈ Ioi (0 : ℝ), IntegrableOn (fun x : ℝ ↦ f x y) (Ioi 0) ∧
      (∫ x in Ioi (0 : ℝ), ‖f x y‖) =
        (-u.re)⁻¹ * (y ^ (u.re - 1) * meijerG 2 0 ![] ![a, b] y) := by
    intro y (hy : 0 < y)
    have hnn_y : 0 ≤ meijerG 2 0 ![] ![a, b] y / y :=
      div_nonneg (meijerG_two_zero_nonneg a b y) hy.le
    have hnorm_val : ∀ x ∈ Ioi y,
        ‖(x : ℂ) ^ (u - 1) * ((meijerG 2 0 ![] ![a, b] y / y : ℝ) : ℂ)‖ =
          x ^ (u.re - 1) * (meijerG 2 0 ![] ![a, b] y / y) := fun x hx ↦ by
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hy.trans hx), Complex.sub_re,
        Complex.one_re, Complex.norm_real, norm_of_nonneg hnn_y]
    have hnorm_eq : (fun x : ℝ ↦ ‖f x y‖) = (Ioi y).indicator (fun x : ℝ ↦
        x ^ (u.re - 1) * (meijerG 2 0 ![] ![a, b] y / y)) := by
      ext x; dsimp only [f]; rw [congrFun (lt_indicator_y _ y) x]; by_cases hx : x ∈ Ioi y
      · rw [indicator_of_mem hx, indicator_of_mem hx, hnorm_val x hx]
      · simp [indicator, hx]
    refine ⟨?_, ?_⟩
    · dsimp only [f]
      rw [lt_indicator_y, IntegrableOn, integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
        Measure.restrict_restrict measurableSet_Ioi, Ioi_inter_Ioi, max_eq_left hy.le]
      dsimp only
      refine ((integrableOn_Ioi_rpow_of_lt (a := u.re - 1) (by linarith) hy).mul_const
          (meijerG 2 0 ![] ![a, b] y / y)).mono'
        ((measurable_cpow_const_ofReal (u - 1)).mul measurable_const).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using (hnorm_val x hx).le
    · have hy_pow : y ^ u.re / y = y ^ (u.re - 1) := by
        rw [div_eq_mul_inv, ← rpow_neg_one y, ← rpow_add hy, sub_eq_add_neg]
      rw [hnorm_eq, setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right hy.le,
        integral_mul_const, integral_Ioi_rpow_of_lt (by linarith) hy, sub_add_cancel, ← hy_pow]
      field_simp [hu.ne, hy.ne']
  refine ⟨?_, IntegrableOn.congr_fun
    ((hasMellin_g20 (u := (u.re : ℂ)) (by simpa using hau) (by simpa using hbu)).1.norm.const_mul
      (-u.re)⁻¹) (fun y (hy : 0 < y) ↦ by
        dsimp only [Function.uncurry_apply_pair]
        rw [(hslice y hy).2, norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hy, Complex.sub_re,
          Complex.ofReal_re, Complex.one_re, Complex.norm_real, ← meijerG_two_zero_eq_g20,
          norm_of_nonneg (meijerG_two_zero_nonneg a b y)]) measurableSet_Ioi⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy using (hslice y hy).1

private lemma hasMellin_g21 {a b : ℝ} {u : ℂ} (hau : 0 < a + u.re) (hbu : 0 < b + u.re)
    (hu : u.re < 0) :
    HasMellin (fun x : ℝ ↦ (g21 a b x : ℂ)) u
      (Complex.Gamma ((a : ℂ) + u) * Complex.Gamma ((b : ℂ) + u) / (-u)) := by
  let f : ℝ → ℝ → ℂ := fun x y ↦ ({q : ℝ × ℝ | q.2 < q.1}).indicator
    (fun q ↦ (q.1 : ℂ) ^ (u - 1) * ((meijerG 2 0 ![] ![a, b] q.2 / q.2 : ℝ) : ℂ)) (x, y)
  have hint := integrable_cone_g21 hau hbu hu
  have hslice_x : ∀ x ∈ Ioi (0 : ℝ),
      ∫ y in Ioi (0 : ℝ), f x y = (x : ℂ) ^ (u - 1) • (g21 a b x : ℂ) := fun x (hx : 0 < x) ↦ by
    have h1 : (fun y : ℝ ↦ f x y) = (Iio x).indicator (fun y : ℝ ↦
        (x : ℂ) ^ (u - 1) * ((meijerG 2 0 ![] ![a, b] y / y : ℝ) : ℂ)) := by
      ext y; dsimp only [f]; by_cases hy : y < x <;> simp [indicator, hy]
    rw [h1, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, smul_eq_mul,
      integral_const_mul, integral_ofReal_complex, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le hx.le, g21, ite_eq_left_iff.mpr fun h ↦ absurd hx h]
  refine ⟨IntegrableOn.congr_fun hint.integral_prod_left hslice_x measurableSet_Ioi, ?_⟩
  rw [mellin, ← setIntegral_congr_fun measurableSet_Ioi hslice_x,
    MeasureTheory.integral_integral_swap hint]
  have hslice_y : ∀ y ∈ Ioi (0 : ℝ),
      ∫ x in Ioi (0 : ℝ), f x y = (-u)⁻¹ * ((y : ℂ) ^ (u - 1) • (g20 a b y : ℂ)) := by
    intro y (hy : 0 < y)
    have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at hu
    have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    have hy_pow : (y : ℂ) ^ u / (y : ℂ) = (y : ℂ) ^ (u - 1) := by
      rw [div_eq_mul_inv, ← Complex.cpow_neg_one (y : ℂ), ← Complex.cpow_add _ _ hy_ne,
        sub_eq_add_neg]
    dsimp only [f]
    rw [lt_indicator_y, setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right hy.le]
    dsimp only
    rw [integral_mul_const, integral_Ioi_cpow_of_lt (by simp; linarith) hy, sub_add_cancel,
      Complex.ofReal_div, meijerG_two_zero_eq_g20, smul_eq_mul, ← hy_pow]
    field_simp [hu_ne, hy_ne]
  rw [setIntegral_congr_fun measurableSet_Ioi hslice_y, integral_const_mul, ← mellin,
    (hasMellin_g20 hau hbu).2, div_eq_inv_mul]

/-! ### Adamchik–Marichev primitive identity and properties of $G^{2,1}_{1,3}$ -/

/-- **Adamchik–Marichev primitive identity** (Adamchik & Marichev 1990, Eq. (26)): for $a > 0$,
$b > 0$, and $x \ge 0$,
$\int_0^x y^{-1} G^{2,0}_{0,2}(y \mid - ; a, b)\,dy = G^{2,1}_{1,3}(x \mid 1 ; a, b, 0)$. -/
theorem integral_meijerG_two_zero_div_eq_meijerG_two_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {x : ℝ} (hx : 0 ≤ x) :
    (∫ y in (0 : ℝ)..x, meijerG 2 0 ![] ![a, b] y / y) = meijerG 2 1 ![1] ![a, b, 0] x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [meijerG_of_nonpos]
  have hsep : MeijerGSeparated 2 1 ![1] ![a, b, 0] := by
    refine meijerGSeparated_iff.mpr ⟨by decide, le_rfl, fun j k hj hk ↦ ?_⟩
    fin_cases j; fin_cases k
    · simpa using ha
    · simpa using hb
    · exact absurd hk (by decide)
  have hvalid := meijerGValidAbscissa_iff.mp (meijerGValidAbscissa_meijerGAbscissa hsep)
  set σ : ℝ := meijerGAbscissa 2 1 ![1] ![a, b, 0]
  have haσ : 0 < a + σ := by have h0 := hvalid.2.2.1 0 (by decide); simp at h0; linarith
  have hbσ : 0 < b + σ := by have h1 := hvalid.2.2.1 1 (by decide); simp at h1; linarith
  have hσ0 : σ < 0 := by have h0 := hvalid.2.2.2 0 (by decide); simp at h0; linarith
  have hK : ∀ u : ℂ, u.re < 0 →
      Complex.meijerGKernel 2 1 (fun j : Fin 1 ↦ ((![1] j : ℝ) : ℂ))
        (fun k : Fin 3 ↦ ((![a, b, 0] k : ℝ) : ℂ)) u =
      Complex.Gamma ((a : ℂ) + u) * Complex.Gamma ((b : ℂ) + u) / (-u) := fun u hu ↦ by
    have hneg_re : 0 < (-u).re := by simp [hu]
    have hneg_ne : -u ≠ 0 := fun h ↦ by simp [h] at hneg_re
    rw [Complex.meijerGKernel_def, Fin.prod_univ_three, Fin.prod_univ_one]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.zero_lt_one, Nat.ofNat_pos,
      Nat.one_lt_ofNat, lt_self_iff_false, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, Complex.ofReal_one, Complex.ofReal_zero, sub_zero, sub_self, zero_sub]
    rw [show (1 : ℂ) - u = -u + 1 by ring, Complex.Gamma_add_one (-u) hneg_ne]
    field_simp [hneg_ne, Complex.Gamma_ne_zero_of_re_pos hneg_re]
  have hvert : Complex.VerticalIntegrable
      (Complex.meijerGKernel 2 1 (fun j : Fin 1 ↦ ((![1] j : ℝ) : ℂ))
        (fun k : Fin 3 ↦ ((![a, b, 0] k : ℝ) : ℂ))) σ := by
    have hnum := verticalIntegrable_gamma_add_mul_gamma_add haσ hbσ
    have hden : Continuous fun t : ℝ ↦ -((σ : ℂ) + (t : ℂ) * Complex.I) := by fun_prop
    refine (((hnum.norm.const_mul (-σ)⁻¹).mono'
      (by simp_rw [div_eq_mul_inv]
          exact hnum.aestronglyMeasurable.mul hden.measurable.inv.aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ ?_)).congr (Eventually.of_forall fun _ ↦
        (hK _ (by simp [hσ0])).symm))
    have hnorm : -σ ≤ ‖-((σ : ℂ) + (t : ℂ) * Complex.I)‖ :=
      (show -σ = |(-((σ : ℂ) + (t : ℂ) * Complex.I)).re| by
        simp [abs_of_pos (neg_pos.mpr hσ0)]).trans_le (Complex.abs_re_le_norm _)
    rw [norm_div, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (neg_pos.mpr hσ0) hnorm) (norm_nonneg _)
  simpa [g21, hx_pos] using (meijerG_eq_of_mellin hx_pos hsep (continuousAt_g21 ha hb hx_pos)
    (hasMellin_g21 (u := (σ : ℂ)) (by simpa using haσ) (by simpa using hbσ)
      (by simpa using hσ0)).1
    (fun t ↦ by have hu : ((σ : ℂ) + (t : ℂ) * Complex.I).re < 0 := by simp [hσ0]
                rw [(hasMellin_g21 (by simp [haσ]) (by simp [hbσ]) hu).2, hK _ hu]) hvert).symm

/-- Lower-incomplete-Gamma integral representation of $G^{2,1}_{1,3}(x \mid 1 ; a, b, 0)$ for
$a > 0$, $b > 0$, and $x > 0$. -/
theorem meijerG_two_one_eq_integral_lowerIncompleteGamma {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {x : ℝ} (hx : 0 < x) :
    meijerG 2 1 ![1] ![a, b, 0] x =
      ∫ u in Ioi (0 : ℝ), u ^ (a - 1) * exp (-u) * TauCeti.lowerIncompleteGamma b (x / u) := by
  rw [← integral_meijerG_two_zero_div_eq_meijerG_two_one ha hb hx.le,
    integral_meijerG_two_zero_div_eq_integral_lowerIncompleteGamma ha hb hx]

/-- Parameter symmetry $G^{2,1}_{1,3}(x \mid 1 ; a, b, 0) = G^{2,1}_{1,3}(x \mid 1 ; b, a, 0)$
for $a > 0$ and $b > 0$. -/
theorem meijerG_two_one_comm {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    meijerG 2 1 ![1] ![a, b, 0] x = meijerG 2 1 ![1] ![b, a, 0] x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [← integral_meijerG_two_zero_div_eq_meijerG_two_one ha hb hx,
      ← integral_meijerG_two_zero_div_eq_meijerG_two_one hb ha hx]
    exact intervalIntegral.integral_congr fun _ _ ↦ by rw [meijerG_two_zero_comm]
  · rw [meijerG_of_nonpos _ _ _ _ hx.le, meijerG_of_nonpos _ _ _ _ hx.le]

/-- Nonnegativity of $G^{2,1}_{1,3}(x \mid 1 ; a, b, 0)$ for $a > 0$, $b > 0$, and all
$x \in \mathbb{R}$. -/
theorem meijerG_two_one_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    0 ≤ meijerG 2 1 ![1] ![a, b, 0] x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [← integral_meijerG_two_zero_div_eq_meijerG_two_one ha hb hx]
    exact intervalIntegral.integral_nonneg hx fun y hy ↦
      div_nonneg (meijerG_two_zero_nonneg a b y) hy.1
  · rw [meijerG_of_nonpos _ _ _ _ hx.le]

/-- Strict positivity of $G^{2,1}_{1,3}(x \mid 1 ; a, b, 0)$ for $a > 0$, $b > 0$, and $x > 0$. -/
theorem meijerG_two_one_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {x : ℝ} (hx : 0 < x) :
    0 < meijerG 2 1 ![1] ![a, b, 0] x := by
  rw [← integral_meijerG_two_zero_div_eq_meijerG_two_one ha hb hx.le,
    intervalIntegral.integral_of_le hx.le]
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_
    (integrableOn_meijerG_two_zero_div ha hb hx)).mpr ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact div_nonneg (meijerG_two_zero_nonneg a b y) hy.1.le
  · refine (ENNReal.ofReal_pos.mpr hx).trans_le ?_
    rw [← (by rw [Real.volume_Ioc, sub_zero] : volume (Ioc (0 : ℝ) x) = ENNReal.ofReal x)]
    exact measure_mono fun y hy ↦ ⟨(div_pos (meijerG_two_zero_pos a b hy.1) hy.1).ne', hy⟩

/-! ### Concrete evaluations and pole-separation sharpness witnesses -/

/-- Concrete evaluation and strict positivity of $G^{2,0}_{0,2}(1 \mid - ; 1, 1) = 2 K_0(2)$. -/
theorem meijerG_two_zero_one_one :
    meijerG 2 0 ![] ![1, 1] 1 = 2 * besselK 0 2 ∧ 0 < meijerG 2 0 ![] ![1, 1] 1 := by
  refine ⟨?_, meijerG_two_zero_pos 1 1 one_pos⟩
  have h := meijerG_two_zero_eq_besselK 1 1 one_pos; norm_num at h; exact h

/-- Concrete strict positivity witness for $G^{2,1}_{1,3}(1 \mid 1 ; 1, 1, 0)$. -/
theorem meijerG_two_one_one_one_pos : 0 < meijerG 2 1 ![1] ![1, 1, 0] 1 :=
  meijerG_two_one_pos one_pos one_pos one_pos

/-- Pole-separation sharpness witness: at $a = 0$, the parameter tuple $(2, 1, [1], [0, 1, 0])$
fails `Real.MeijerGSeparated`. -/
theorem not_meijerGSeparated_two_one_zero : ¬ MeijerGSeparated 2 1 ![1] ![0, 1, 0] := by
  intro h; have h0 := (meijerGSeparated_iff.mp h).2.2 0 0 (by decide) (by decide); norm_num at h0

end Real

end
