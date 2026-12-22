module

public import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Monad

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Metric Structure and Maximal Attainment of Jensen–Shannon Divergence

This module establishes the Endres–Schindelin metric property of the square root of
Jensen–Shannon divergence `jensenShannonDist μ ν = √((jensenShannonDiv μ ν).toReal)` on arbitrary
measurable spaces, its $L^2((0, \infty))$ embedding, discrete `PMF` metric space wrapper
`WithJSDist`, and complete characterization of maximal $\log 2$ attainment.

## Main declarations

* `InformationTheory.jsKernel`, `InformationTheory.jsKernel_def`,
  `InformationTheory.jsKernel_nonneg`, `InformationTheory.jsKernel_comm`,
  `InformationTheory.jsKernel_self`, `InformationTheory.jsKernel_eq_zero_iff`,
  `InformationTheory.jsKernel_mul`, `InformationTheory.jsProfile`,
  `InformationTheory.jsProfile_def`, `InformationTheory.memLp_jsProfile`,
  `InformationTheory.integral_sq_sub_jsProfile`, `InformationTheory.sqrt_jsKernel_triangle`.
* `InformationTheory.integrable_jsKernel_rnDeriv`,
  `InformationTheory.two_mul_toReal_jensenShannonDiv_eq_integral`,
  `InformationTheory.jensenShannonDist`, `InformationTheory.jensenShannonDist_def`,
  `InformationTheory.jensenShannonDist_nonneg`, `InformationTheory.jensenShannonDist_self`,
  `InformationTheory.jensenShannonDist_comm`, `InformationTheory.jensenShannonDist_eq_zero_iff`,
  `InformationTheory.jensenShannonDist_sq`, `InformationTheory.jensenShannonDist_le_sqrt_log_two`,
  `InformationTheory.jensenShannonDist_map_le`, `InformationTheory.jensenShannonDist_comp_right_le`,
  `InformationTheory.jensenShannonDist_triangle`.
* `InformationTheory.pmfJensenShannonDist`, `InformationTheory.pmfJensenShannonDist_def`,
  `InformationTheory.two_mul_toReal_jensenShannonDiv_pmf_eq_tsum`,
  `InformationTheory.jensenShannonDiv_toMeasure_pmf`,
  `InformationTheory.jensenShannonDist_toMeasure_pmf`,
  `InformationTheory.two_mul_sq_pmfJensenShannonDist_eq_sum`,
  `InformationTheory.pmfJensenShannonDist_nonneg`, `InformationTheory.pmfJensenShannonDist_self`,
  `InformationTheory.pmfJensenShannonDist_comm`,
  `InformationTheory.pmfJensenShannonDist_eq_zero_iff`,
  `InformationTheory.pmfJensenShannonDist_triangle`,
  `InformationTheory.pmfJensenShannonDist_le_sqrt_log_two`, `InformationTheory.WithJSDist`,
  `InformationTheory.WithJSDist.equiv`, `InformationTheory.WithJSDist.dist_eq`,
  `InformationTheory.WithJSDist.dist_ofPMF`.
* `InformationTheory.jensenShannonDiv_eq_ofReal_log_two_iff_mutuallySingular`,
  `InformationTheory.jensenShannonDist_eq_sqrt_log_two_iff_mutuallySingular`,
  `InformationTheory.jensenShannonDiv_pmf_eq_ofReal_log_two_iff`,
  `InformationTheory.pmfJensenShannonDist_eq_sqrt_log_two_iff`,
  `InformationTheory.jensenShannonDist_dirac_of_ne`,
  `InformationTheory.pmfJensenShannonDist_dirac_of_ne`,
  `InformationTheory.exists_pmf_bool_strict_triangle`.

## References

* José M. Amigó, Roberto Dale, *Entropic and algebraic transcript-based tools in time series
  analysis*, arXiv:2605.29780 (2026) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal InnerProductSpace MeasureTheory

namespace InformationTheory

/-! ### Jensen–Shannon kernel and $L^2((0, \infty))$ representation -/

section Kernel

/-- The scalar **Jensen–Shannon kernel** on $\mathbb{R}_{\ge 0}^2$:
$K_{\mathrm{JS}}(a, b) = a \log \frac{2a}{a+b} + b \log \frac{2b}{a+b}$. -/
noncomputable def jsKernel (a b : ℝ) : ℝ :=
  a * Real.log (2 * a / (a + b)) + b * Real.log (2 * b / (a + b))

/-- Definitional unfolding of `jsKernel`. -/
theorem jsKernel_def (a b : ℝ) :
    jsKernel a b = a * Real.log (2 * a / (a + b)) + b * Real.log (2 * b / (a + b)) := by rfl

/-- Symmetry of `jsKernel`: $K_{\mathrm{JS}}(a, b) = K_{\mathrm{JS}}(b, a)$. -/
theorem jsKernel_comm (a b : ℝ) : jsKernel a b = jsKernel b a := by
  simp only [jsKernel_def, add_comm]

/-- Vanishing of `jsKernel` on the diagonal: $K_{\mathrm{JS}}(a, a) = 0$. -/
@[simp, grind =]
theorem jsKernel_self (a : ℝ) : jsKernel a a = 0 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [jsKernel_def]
  · rw [jsKernel_def, show 2 * a / (a + a) = 1 by field_simp; ring]; simp

/-- Positive-homogeneity (degree $1$) of `jsKernel`:
$K_{\mathrm{JS}}(c a, c b) = c \, K_{\mathrm{JS}}(a, b)$. -/
theorem jsKernel_mul (c a b : ℝ) : jsKernel (c * a) (c * b) = c * jsKernel a b := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [jsKernel_def]
  · have hdiv (x : ℝ) : 2 * (c * x) / (c * (a + b)) = 2 * x / (a + b) := by
      rw [mul_left_comm, mul_div_mul_left _ _ hc]
    rw [jsKernel_def, jsKernel_def, ← mul_add c a b, hdiv a, hdiv b]; ring

/-- Perspective representation of `jsKernel a b` in terms of `klFun` when $a + b \ne 0$. -/
theorem jsKernel_eq_mul_klFun_add {a b : ℝ} (hab : a + b ≠ 0) :
    jsKernel a b = ((a + b) / 2) * (klFun (2 * a / (a + b)) + klFun (2 * b / (a + b))) := by
  rw [jsKernel_def, klFun_apply, klFun_apply]; field_simp; ring

/-- Nonnegativity of `jsKernel` on $\mathbb{R}_{\ge 0}^2$:
$0 \le a \implies 0 \le b \implies 0 \le K_{\mathrm{JS}}(a, b)$. -/
theorem jsKernel_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ jsKernel a b := by
  rcases (add_nonneg ha hb).eq_or_lt with hab0 | hab
  · simp [show a = 0 by linarith, show b = 0 by linarith]
  · rw [jsKernel_eq_mul_klFun_add hab.ne']
    exact mul_nonneg (div_nonneg hab.le zero_le_two)
      (add_nonneg (klFun_nonneg (div_nonneg (mul_nonneg zero_le_two ha) hab.le))
        (klFun_nonneg (div_nonneg (mul_nonneg zero_le_two hb) hab.le)))

/-- Faithfulness of `jsKernel` on $\mathbb{R}_{\ge 0}^2$: for $a, b \ge 0$,
$K_{\mathrm{JS}}(a, b) = 0 \iff a = b$. -/
@[simp, grind =]
theorem jsKernel_eq_zero_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    jsKernel a b = 0 ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ jsKernel_self a⟩
  rcases (add_nonneg ha hb).eq_or_lt with hab0 | hab
  · linarith
  · rw [jsKernel_eq_mul_klFun_add hab.ne', mul_eq_zero,
      or_iff_right (div_pos hab two_pos).ne'] at h
    have h1 : klFun (2 * a / (a + b)) = 0 := by
      linarith [klFun_nonneg (div_nonneg (mul_nonneg zero_le_two ha) hab.le),
        klFun_nonneg (div_nonneg (mul_nonneg zero_le_two hb) hab.le)]
    rw [klFun_eq_zero_iff (div_nonneg (mul_nonneg zero_le_two ha) hab.le),
      div_eq_one_iff_eq hab.ne'] at h1
    linarith

/-- Sharp linear upper bound `jsKernel a b ≤ Real.log 2 * (a + b)` on $[0, \infty)^2$. -/
theorem jsKernel_le_log_two_mul_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    jsKernel a b ≤ Real.log 2 * (a + b) := by
  have hterm {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
      x * Real.log (2 * x / (x + y)) ≤ x * Real.log 2 := by
    rcases hx.eq_or_lt with rfl | hx_pos
    · simp
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log
        (div_pos (mul_pos two_pos hx_pos) (add_pos_of_pos_of_nonneg hx_pos hy))
        ((div_le_iff₀ (add_pos_of_pos_of_nonneg hx_pos hy)).mpr (by linarith))) hx_pos.le
  have h1 := hterm ha hb; have h2 := hterm hb ha; rw [add_comm b a] at h2
  rw [jsKernel_def]; linarith

private lemma jsKernel_eq_log_two_add_of_add_eq_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : jsKernel a b = Real.log 2 + (a * Real.log a + b * Real.log b) := by
  have hpart {x : ℝ} (hx : 0 ≤ x) : x * Real.log (2 * x / 1) = x * Real.log 2 + x * Real.log x := by
    rcases hx.eq_or_lt with rfl | hx_pos
    · simp
    · rw [div_one, Real.log_mul two_ne_zero hx_pos.ne']; ring
  rw [jsKernel_def, hab, hpart ha, hpart hb]; linear_combination (Real.log 2) * hab

private lemma mul_log_nonpos_of_mem_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x * Real.log x ≤ 0 := by
  rcases hx0.eq_or_lt with rfl | hx_pos
  · simp
  · exact mul_nonpos_of_nonneg_of_nonpos hx_pos.le (Real.log_nonpos hx_pos.le hx1)

private lemma mul_log_eq_zero_iff_of_mem_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x * Real.log x = 0 ↔ x = 0 ∨ x = 1 := by
  rcases hx0.eq_or_lt with rfl | hx_pos
  · simp
  · rw [mul_eq_zero, or_iff_right hx_pos.ne', Real.log_eq_zero]
    exact ⟨by rintro (rfl | rfl | rfl); exacts [Or.inl rfl, Or.inr rfl, by linarith],
      by rintro (rfl | rfl) <;> simp [hx_pos.ne']⟩

private lemma jsKernel_le_log_two_of_add_eq_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : jsKernel a b ≤ Real.log 2 := by
  rw [jsKernel_eq_log_two_add_of_add_eq_one ha hb hab]
  linarith [mul_log_nonpos_of_mem_Icc ha (by linarith), mul_log_nonpos_of_mem_Icc hb (by linarith)]

/-- Equality `jsKernel a b = Real.log 2` for $a, b \ge 0$ with $a + b = 1$ holds iff
$a = 0$ or $b = 0$. -/
theorem jsKernel_eq_log_two_iff_of_add_eq_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : jsKernel a b = Real.log 2 ↔ a = 0 ∨ b = 0 := by
  rw [jsKernel_eq_log_two_add_of_add_eq_one ha hb hab]
  have h1 := mul_log_nonpos_of_mem_Icc ha (by linarith : a ≤ 1)
  have h2 := mul_log_nonpos_of_mem_Icc hb (by linarith : b ≤ 1)
  refine ⟨fun heq ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;>
    [simp [show b = 1 by linarith]; simp [show a = 1 by linarith]]⟩
  rcases (mul_log_eq_zero_iff_of_mem_Icc ha (by linarith)).mp (by linarith) with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (by linarith)

end Kernel

section L2Embedding

/-- The Hilbertian $L^2((0, \infty))$ embedding profile associated to `jsKernel`:
$f_a(u) = (1 - e^{-(a/2) u}) / u$. -/
noncomputable def jsProfile (a u : ℝ) : ℝ :=
  (1 - Real.exp (-(a / 2) * u)) / u

/-- Definitional unfolding of `jsProfile`. -/
theorem jsProfile_def (a u : ℝ) :
    jsProfile a u = (1 - Real.exp (-(a / 2) * u)) / u := by rfl

private lemma jsProfile_nonneg {a u : ℝ} (ha : 0 ≤ a) (hu : 0 < u) : 0 ≤ jsProfile a u := by
  rw [jsProfile_def]
  exact div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))) hu.le

private lemma jsProfile_le_half {a u : ℝ} (hu : 0 < u) : jsProfile a u ≤ a / 2 := by
  rw [jsProfile_def, div_le_iff₀ hu]; linarith [Real.add_one_le_exp (-(a / 2) * u)]

private lemma jsProfile_le_inv {a u : ℝ} (hu : 0 < u) : jsProfile a u ≤ u⁻¹ := by
  rw [jsProfile_def, div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.mpr hu.le) (by linarith [Real.exp_pos (-(a / 2) * u)])

/-- For every $a \ge 0$, the profile `jsProfile a` belongs to $L^2((0, \infty))$. -/
theorem memLp_jsProfile {a : ℝ} (ha : 0 ≤ a) :
    MemLp (jsProfile a) 2 (volume.restrict (Set.Ioi 0)) := by
  have hmeas : Measurable (jsProfile a) := by
    have hfun : jsProfile a = fun u ↦ (1 - Real.exp (-(a / 2) * u)) / u := by
      ext u; exact jsProfile_def a u
    rw [hfun]; fun_prop
  rw [memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable]
  have hIoc : IntegrableOn (fun u ↦ jsProfile a u ^ 2) (Set.Ioc 0 1) := by
    refine (integrableOn_const (C := (a / 2) ^ 2) (hs := measure_Ioc_lt_top.ne)).mono'
      (hmeas.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (jsProfile_nonneg ha hu.1) (jsProfile_le_half hu.1) 2
  have hIoi : IntegrableOn (fun u ↦ jsProfile a u ^ 2) (Set.Ioi 1) := by
    refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).mono'
      (hmeas.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := zero_lt_one.trans hu
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine (pow_le_pow_left₀ (jsProfile_nonneg ha hu0) (jsProfile_le_inv hu0) 2).trans_eq ?_
    rw [← Real.rpow_neg_one, ← Real.rpow_natCast, ← Real.rpow_mul hu0.le]; norm_num
  exact (hIoc.union hIoi).mono_set fun u hu ↦ by
    rcases le_or_gt u 1 with hu1 | hu1; exacts [Or.inl ⟨hu, hu1⟩, Or.inr hu1]

private lemma jsProfile_sub_eq_intervalIntegral {a b u : ℝ} (hu : 0 < u) :
    jsProfile b u - jsProfile a u = ∫ t in (a / 2)..(b / 2), Real.exp (-t * u) := by
  have hderiv : ∀ t ∈ Set.uIcc (a / 2) (b / 2),
      HasDerivAt (fun t : ℝ ↦ -Real.exp (-t * u) / u) (Real.exp (-t * u)) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ ↦ -t * u) (-u) t := by
      simpa using (hasDerivAt_id t).neg.mul_const u
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t * u)) (Real.exp (-t * u) * (-u)) t :=
      (Real.hasDerivAt_exp _).comp t h1
    convert h2.neg.div_const u using 1
    have hu' : u ≠ 0 := hu.ne'; field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [jsProfile_def]; have hu' : u ≠ 0 := hu.ne'; field_simp; ring

private lemma lintegral_ofReal_sq_sub_jsProfile_of_lt {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal ((jsProfile b u - jsProfile a u) ^ 2) =
      ENNReal.ofReal (jsKernel a b) := by
  set c := a / 2; set d := b / 2
  have hc0 : 0 ≤ c := by dsimp [c]; linarith
  have hcd : c < d := by dsimp [c, d]; linarith
  let μu : Measure ℝ := volume.restrict (Set.Ioi 0)
  let μt : Measure ℝ := volume.restrict (Set.Ioc c d)
  have hstep1 : ∀ u ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal ((jsProfile b u - jsProfile a u) ^ 2) =
        ∫⁻ p, ENNReal.ofReal (Real.exp (-(p.1 + p.2) * u)) ∂(μt.prod μt) := by
    intro u hu
    have hsub_eq : jsProfile b u - jsProfile a u = ∫ t, Real.exp (-t * u) ∂μt := by
      rw [jsProfile_sub_eq_intervalIntegral hu, intervalIntegral.integral_of_le hcd.le]
    have hsub_nn : 0 ≤ jsProfile b u - jsProfile a u :=
      hsub_eq ▸ integral_nonneg fun _ ↦ (Real.exp_pos _).le
    have hint_t : Integrable (fun t ↦ Real.exp (-t * u)) μt :=
      (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have h_ofReal_sub : ENNReal.ofReal (jsProfile b u - jsProfile a u) =
        ∫⁻ t, ENNReal.ofReal (Real.exp (-t * u)) ∂μt :=
      hsub_eq ▸ ofReal_integral_eq_lintegral_ofReal hint_t (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    rw [sq, ENNReal.ofReal_mul hsub_nn, h_ofReal_sub,
      ← lintegral_prod_mul (by fun_prop) (by fun_prop)]
    refine lintegral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only; rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
  have hinner_u : ∀ᵐ p ∂(μt.prod μt),
      ∫⁻ u, ENNReal.ofReal (Real.exp (-(p.1 + p.2) * u)) ∂μu = ENNReal.ofReal ((p.1 + p.2)⁻¹) := by
    have hae : ∀ᵐ p ∂(μt.prod μt), p ∈ Set.Ioc c d ×ˢ Set.Ioc c d := by
      rw [Measure.prod_restrict]; exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
    filter_upwards [hae] with p hp
    have hts : 0 < p.1 + p.2 := add_pos (hc0.trans_lt hp.1.1) (hc0.trans_lt hp.2.1)
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hts) 0)
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le), integral_exp_mul_Ioi (neg_lt_zero.mpr hts) 0]
    simp only [mul_zero, Real.exp_zero, neg_div, div_neg, neg_neg, one_div]
  have hinner_s : ∀ᵐ t ∂μt,
      ∫⁻ s, ENNReal.ofReal ((t + s)⁻¹) ∂μt =
        ENNReal.ofReal (Real.log (t + d) - Real.log (t + c)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := hc0.trans_lt ht.1
    have hcont : ContinuousOn (fun s ↦ (t + s)⁻¹) (Set.Icc c d) :=
      continuousOn_inv₀.comp (continuousOn_const.add continuousOn_id) fun s hs ↦
        ne_of_gt (by linarith [hs.1, hc0, ht0] : 0 < t + s)
    have hint_val : ∫ s, (t + s)⁻¹ ∂μt = Real.log (t + d) - Real.log (t + c) := by
      rw [← intervalIntegral.integral_of_le hcd.le,
        show ∫ s in c..d, (t + s)⁻¹ = ∫ y in (c + t)..(d + t), y⁻¹ by simp [add_comm t],
        integral_inv_of_pos (by linarith) (by linarith), Real.log_div (by linarith) (by linarith)]
      ring_nf
    rw [← ofReal_integral_eq_lintegral_ofReal
        (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self) ?_, hint_val]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact inv_nonneg.mpr (by linarith [hs.1, hc0, ht0])
  have h1 : IntervalIntegrable (fun t ↦ Real.log (t + d)) volume c d :=
    (IntervalIntegrable.comp_add_right_iff (f := Real.log)).mpr
      intervalIntegral.intervalIntegrable_log'
  have h2 : IntervalIntegrable (fun t ↦ Real.log (t + c)) volume c d :=
    (IntervalIntegrable.comp_add_right_iff (f := Real.log)).mpr
      intervalIntegral.intervalIntegrable_log'
  have houter_t : ∫ t, (Real.log (t + d) - Real.log (t + c)) ∂μt = jsKernel a b := by
    rw [← intervalIntegral.integral_of_le hcd.le, intervalIntegral.integral_sub h1 h2,
      intervalIntegral.integral_comp_add_right (fun y ↦ Real.log y) d,
      intervalIntegral.integral_comp_add_right (fun y ↦ Real.log y) c,
      integral_log, integral_log, show c + d = (a + b) / 2 by dsimp [c, d]; ring,
      show d + d = b by dsimp [d]; ring, show c + c = a by dsimp [c]; ring,
      show d + c = (a + b) / 2 by dsimp [c, d]; ring]
    have hsum_log : a * Real.log a + b * Real.log b - (a + b) * Real.log ((a + b) / 2) =
        jsKernel a b := by
      have hab_pos : 0 < a + b := by linarith
      have hb_pos : 0 < b := by linarith
      rcases ha.eq_or_lt with rfl | ha_pos
      · rw [zero_mul, zero_add, zero_add, Real.log_div hb_pos.ne' two_ne_zero, jsKernel_def,
          zero_mul, zero_add, zero_add, show 2 * b / b = 2 by field_simp]; ring
      · rw [jsKernel_def, show 2 * a / (a + b) = a / ((a + b) / 2) by field_simp,
          show 2 * b / (a + b) = b / ((a + b) / 2) by field_simp,
          Real.log_div ha_pos.ne' (div_pos hab_pos two_pos).ne',
          Real.log_div hb_pos.ne' (div_pos hab_pos two_pos).ne']; ring
    linarith
  have hlog_nn : ∀ᵐ t ∂μt, 0 ≤ Real.log (t + d) - Real.log (t + c) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact sub_nonneg.mpr (Real.log_le_log (by linarith [hc0.trans_lt ht.1]) (by linarith))
  calc ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal ((jsProfile b u - jsProfile a u) ^ 2)
      = ∫⁻ u, ∫⁻ p, ENNReal.ofReal (Real.exp (-(p.1 + p.2) * u)) ∂(μt.prod μt) ∂μu :=
        lintegral_congr_ae (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu; exact hstep1 u hu)
    _ = ∫⁻ p, ∫⁻ u, ENNReal.ofReal (Real.exp (-(p.1 + p.2) * u)) ∂μu ∂(μt.prod μt) :=
        lintegral_lintegral_swap (by fun_prop)
    _ = ∫⁻ p, ENNReal.ofReal ((p.1 + p.2)⁻¹) ∂(μt.prod μt) := lintegral_congr_ae hinner_u
    _ = ∫⁻ t, ∫⁻ s, ENNReal.ofReal ((t + s)⁻¹) ∂μt ∂μt := lintegral_prod _ (by fun_prop)
    _ = ∫⁻ t, ENNReal.ofReal (Real.log (t + d) - Real.log (t + c)) ∂μt :=
        lintegral_congr_ae hinner_s
    _ = ENNReal.ofReal (∫ t, (Real.log (t + d) - Real.log (t + c)) ∂μt) :=
        (ofReal_integral_eq_lintegral_ofReal (h1.sub h2).1 hlog_nn).symm
    _ = ENNReal.ofReal (jsKernel a b) := by rw [houter_t]

/-- **Hilbertian $L^2((0, \infty))$ representation of the Jensen–Shannon kernel**:
for all $a, b \ge 0$, $\int_0^\infty (f_a(u) - f_b(u))^2\,du = K_{\mathrm{JS}}(a, b)$. -/
theorem integral_sq_sub_jsProfile {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫ u in Set.Ioi (0 : ℝ), (jsProfile a u - jsProfile b u) ^ 2 = jsKernel a b := by
  wlog hab : a ≤ b generalizing a b
  · rw [show (fun u ↦ (jsProfile a u - jsProfile b u) ^ 2) =
        fun u ↦ (jsProfile b u - jsProfile a u) ^ 2 by ext u; ring, jsKernel_comm]
    exact this hb ha (le_of_not_ge hab)
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · have hint : Integrable (fun u ↦ (jsProfile b u - jsProfile a u) ^ 2)
        (volume.restrict (Set.Ioi 0)) :=
      ((memLp_jsProfile hb).sub (memLp_jsProfile ha)).integrable_sq
    have h_ofReal : ENNReal.ofReal (∫ u in Set.Ioi (0 : ℝ), (jsProfile b u - jsProfile a u) ^ 2) =
        ENNReal.ofReal (jsKernel a b) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)]
      exact lintegral_ofReal_sq_sub_jsProfile_of_lt ha hlt
    rw [show (fun u ↦ (jsProfile a u - jsProfile b u) ^ 2) =
        fun u ↦ (jsProfile b u - jsProfile a u) ^ 2 by ext u; ring]
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)
      (jsKernel_nonneg ha hb)).mp h_ofReal

private lemma norm_Lp_two_eq_sqrt_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (F : Lp ℝ 2 μ) {f : α → ℝ} (hF : (F : α → ℝ) =ᵐ[μ] f) : ‖F‖ = Real.sqrt (∫ x, f x ^ 2 ∂μ) := by
  have hsq : ‖F‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (hF.mono fun x hx ↦ by
      simp only [RCLike.inner_apply, conj_trivial, hx, sq])
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- **Pointwise square-root triangle inequality for `jsKernel`**, deduced from the
$L^2((0, \infty))$ metric via `Lp ℝ 2`: for all $a, b, c \ge 0$,
$\sqrt{K_{\mathrm{JS}}(a, c)} \le \sqrt{K_{\mathrm{JS}}(a, b)} + \sqrt{K_{\mathrm{JS}}(b, c)}$. -/
theorem sqrt_jsKernel_triangle {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Real.sqrt (jsKernel a c) ≤ Real.sqrt (jsKernel a b) + Real.sqrt (jsKernel b c) := by
  let μ₀ : Measure ℝ := volume.restrict (Set.Ioi 0)
  let L {x : ℝ} (hx : 0 ≤ x) : Lp ℝ 2 μ₀ := (memLp_jsProfile hx).toLp (jsProfile x)
  have hdist {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
      dist (L hx) (L hy) = Real.sqrt (jsKernel x y) := by
    rw [dist_eq_norm, norm_Lp_two_eq_sqrt_integral_sq _ (by
        filter_upwards [Lp.coeFn_sub (L hx) (L hy), (memLp_jsProfile hx).coeFn_toLp,
          (memLp_jsProfile hy).coeFn_toLp] with u h1 h2 h3
        simp only [Pi.sub_apply] at h1 ⊢; rw [h1, h2, h3] :
          ((L hx - L hy : Lp ℝ 2 μ₀) : ℝ → ℝ) =ᵐ[μ₀] fun u ↦ jsProfile x u - jsProfile y u),
      integral_sq_sub_jsProfile hx hy]
  simpa only [hdist ha hc, hdist ha hb, hdist hb hc] using dist_triangle (L ha) (L hb) (L hc)

end L2Embedding

/-! ### Dominating-measure formula and Endres–Schindelin metricity -/

section DominatingMeasure

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Integrability of `x ↦ jsKernel (μ.rnDeriv ρ x).toReal (ν.rnDeriv ρ x).toReal` with respect
to any measure `ρ` whenever `μ` and `ν` are finite measures. -/
theorem integrable_jsKernel_rnDeriv (μ ν ρ : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Integrable (fun x ↦ jsKernel (μ.rnDeriv ρ x).toReal (ν.rnDeriv ρ x).toReal) ρ := by
  have hmeas : Measurable (fun x ↦ jsKernel (μ.rnDeriv ρ x).toReal (ν.rnDeriv ρ x).toReal) := by
    simp only [jsKernel_def]; fun_prop
  refine ((Measure.integrable_toReal_rnDeriv (μ := μ) (ν := ρ) |>.add
      (Measure.integrable_toReal_rnDeriv (μ := ν) (ν := ρ))).const_mul (Real.log 2)).mono'
      hmeas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (jsKernel_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
  exact jsKernel_le_log_two_mul_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg

private lemma ac_left_half {μ ν : Measure α} : μ ≪ (2⁻¹ : ℝ≥0) • μ + (2⁻¹ : ℝ≥0) • ν :=
  (Measure.absolutelyContinuous_smul (ENNReal.coe_ne_zero.2 (inv_ne_zero two_ne_zero))).trans
    (Measure.absolutelyContinuous_of_le fun s ↦ by
      rw [add_apply, Measure.coe_nnreal_smul]; exact le_self_add)

private lemma ac_right_half {μ ν : Measure α} : ν ≪ (2⁻¹ : ℝ≥0) • μ + (2⁻¹ : ℝ≥0) • ν :=
  add_comm ((2⁻¹ : ℝ≥0) • ν) ((2⁻¹ : ℝ≥0) • μ) ▸ ac_left_half

/-- **Dominating-measure integral representation of Jensen–Shannon divergence**: for finite
measures `μ` and `ν` dominated by a `σ`-finite measure `ρ`,
$2 \, D_{\mathrm{JS}}(\mu, \nu) =
\int K_{\mathrm{JS}}\bigl(\tfrac{d\mu}{d\rho}, \tfrac{d\nu}{d\rho}\bigr)\,d\rho$. -/
theorem two_mul_toReal_jensenShannonDiv_eq_integral {μ ν ρ : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [SigmaFinite ρ]
    (hμ : μ ≪ ρ) (hν : ν ≪ ρ) :
    2 * (jensenShannonDiv μ ν).toReal =
      ∫ x, jsKernel (μ.rnDeriv ρ x).toReal (ν.rnDeriv ρ x).toReal ∂ρ := by
  set m : Measure α := (2⁻¹ : ℝ≥0) • μ + (2⁻¹ : ℝ≥0) • ν
  have hmρ : m ≪ ρ := (hμ.smul_left _).add_left (hν.smul_left _)
  have h2js : 2 * jensenShannonDiv μ ν = klDiv μ m + klDiv ν m := by
    have h2_half : (2 : ℝ≥0∞) * ((2⁻¹ : ℝ≥0) : ℝ≥0∞) = 1 := by
      rw [← ENNReal.coe_ofNat, ← ENNReal.coe_mul, mul_inv_cancel₀ two_ne_zero, ENNReal.coe_one]
    rw [jensenShannonDiv_def, mul_add, ← mul_assoc, ← mul_assoc, h2_half, one_mul, one_mul]
  have hkl_sum : klDiv μ m + klDiv ν m =
      ∫⁻ x, (m.rnDeriv ρ x * ENNReal.ofReal (klFun (μ.rnDeriv m x).toReal) +
        m.rnDeriv ρ x * ENNReal.ofReal (klFun (ν.rnDeriv m x).toReal)) ∂ρ := by
    rw [klDiv_eq_lintegral_klFun_of_ac ac_left_half, klDiv_eq_lintegral_klFun_of_ac ac_right_half,
      ← lintegral_rnDeriv_mul hmρ (by fun_prop), ← lintegral_rnDeriv_mul hmρ (by fun_prop),
      ← lintegral_add_left (by fun_prop)]
  have hae : (fun x ↦ m.rnDeriv ρ x * ENNReal.ofReal (klFun (μ.rnDeriv m x).toReal) +
        m.rnDeriv ρ x * ENNReal.ofReal (klFun (ν.rnDeriv m x).toReal)) =ᵐ[ρ]
      fun x ↦ ENNReal.ofReal (jsKernel (μ.rnDeriv ρ x).toReal (ν.rnDeriv ρ x).toReal) := by
    filter_upwards [Measure.rnDeriv_add' ((2⁻¹ : ℝ≥0) • μ) ((2⁻¹ : ℝ≥0) • ν) ρ,
      Measure.rnDeriv_smul_left' μ ρ (2⁻¹ : ℝ≥0), Measure.rnDeriv_smul_left' ν ρ (2⁻¹ : ℝ≥0),
      Measure.rnDeriv_mul_rnDeriv (κ := ρ) (ac_left_half (μ := μ) (ν := ν)),
      Measure.rnDeriv_mul_rnDeriv (κ := ρ) (ac_right_half (μ := μ) (ν := ν)),
      Measure.rnDeriv_lt_top μ ρ, Measure.rnDeriv_lt_top ν ρ, Measure.rnDeriv_lt_top m ρ] with
      x hm_add hμ_smul hν_smul hchain_μ hchain_ν hμtop hνtop hmtop
    simp only [Pi.add_apply, Pi.smul_apply, ENNReal.smul_def, smul_eq_mul] at hm_add hμ_smul hν_smul
    simp only [Measure.coe_nnreal_smul] at hm_add hμ_smul hν_smul
    simp only [Pi.mul_apply] at hchain_μ hchain_ν
    set u := (μ.rnDeriv ρ x).toReal; set v := (ν.rnDeriv ρ x).toReal
    set w := (m.rnDeriv ρ x).toReal
    have hw_eq : w = (u + v) / 2 := by
      have hm_eq : m.rnDeriv ρ x =
          ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * μ.rnDeriv ρ x + ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * ν.rnDeriv ρ x := by
        simpa only [m, Measure.coe_nnreal_smul] using hm_add.trans (by rw [hμ_smul, hν_smul])
      dsimp [w, u, v]
      rw [hm_eq, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top hμtop.ne)
          (ENNReal.mul_ne_top ENNReal.coe_ne_top hνtop.ne),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_inv,
        NNReal.coe_ofNat]; ring
    rcases eq_or_ne (m.rnDeriv ρ x) 0 with hm0 | hm0
    · have hu0 : u = 0 := by linarith [show w = 0 by simp [w, hm0],
        ENNReal.toReal_nonneg (a := μ.rnDeriv ρ x), ENNReal.toReal_nonneg (a := ν.rnDeriv ρ x)]
      have hv0 : v = 0 := by linarith [show w = 0 by simp [w, hm0],
        ENNReal.toReal_nonneg (a := μ.rnDeriv ρ x), ENNReal.toReal_nonneg (a := ν.rnDeriv ρ x)]
      simp only [hm0, zero_mul, add_zero, u, v] at hu0 hv0 ⊢; simp [hu0, hv0]
    · have hw_pos : 0 < w := ENNReal.toReal_pos hm0 hmtop.ne
      have huv_ne : u + v ≠ 0 := by linarith
      have hrn (ξ : Measure α) (hchain : ξ.rnDeriv m x * m.rnDeriv ρ x = ξ.rnDeriv ρ x) :
          (ξ.rnDeriv m x).toReal = 2 * (ξ.rnDeriv ρ x).toReal / (u + v) := by
        have hmul : (ξ.rnDeriv m x).toReal * w = (ξ.rnDeriv ρ x).toReal := by
          dsimp [w]; rw [← ENNReal.toReal_mul, hchain]
        rw [hw_eq] at hmul; field_simp [huv_ne]; linarith
      rw [← ENNReal.ofReal_toReal hmtop.ne, ← ENNReal.ofReal_mul hw_pos.le,
        ← ENNReal.ofReal_mul hw_pos.le, ← ENNReal.ofReal_add
          (mul_nonneg hw_pos.le (klFun_nonneg ENNReal.toReal_nonneg))
          (mul_nonneg hw_pos.le (klFun_nonneg ENNReal.toReal_nonneg)),
        hrn μ hchain_μ, hrn ν hchain_ν, hw_eq, ← mul_add, ← jsKernel_eq_mul_klFun_add huv_ne]
  have hofReal : ENNReal.ofReal (2 * (jensenShannonDiv μ ν).toReal) =
      ENNReal.ofReal (∫ x, jsKernel (μ.rnDeriv ρ x).toReal (ν.rnDeriv ρ x).toReal ∂ρ) := by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
      ENNReal.ofReal_toReal jensenShannonDiv_ne_top, h2js, hkl_sum, lintegral_congr_ae hae,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_jsKernel_rnDeriv μ ν ρ)
        (ae_of_all _ fun _ ↦ jsKernel_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
  exact (ENNReal.ofReal_eq_ofReal_iff (mul_nonneg zero_le_two ENNReal.toReal_nonneg)
    (integral_nonneg fun _ ↦ jsKernel_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)).mp
    hofReal

/-- The **Endres–Schindelin Jensen–Shannon distance** between two measures:
$d_{\mathrm{JS}}(\mu, \nu) = \sqrt{D_{\mathrm{JS}}(\mu, \nu)}$. -/
noncomputable def jensenShannonDist {α : Type*} {mα : MeasurableSpace α}
    (μ ν : Measure α) : ℝ :=
  Real.sqrt (jensenShannonDiv μ ν).toReal

/-- Definitional unfolding of `jensenShannonDist`. -/
theorem jensenShannonDist_def {α : Type*} {mα : MeasurableSpace α} (μ ν : Measure α) :
    jensenShannonDist μ ν = Real.sqrt (jensenShannonDiv μ ν).toReal := by rfl

/-- Nonnegativity of `jensenShannonDist`. -/
theorem jensenShannonDist_nonneg {α : Type*} {mα : MeasurableSpace α} (μ ν : Measure α) :
    0 ≤ jensenShannonDist μ ν := Real.sqrt_nonneg _

/-- The Jensen–Shannon distance from any `σ`-finite measure to itself is zero. -/
@[simp, grind =]
theorem jensenShannonDist_self {α : Type*} {mα : MeasurableSpace α} (μ : Measure α)
    [SigmaFinite μ] : jensenShannonDist μ μ = 0 := by simp [jensenShannonDist_def]

/-- Symmetry of `jensenShannonDist`. -/
theorem jensenShannonDist_comm {α : Type*} {mα : MeasurableSpace α} (μ ν : Measure α) :
    jensenShannonDist μ ν = jensenShannonDist ν μ := by
  rw [jensenShannonDist_def, jensenShannonDist_def, jensenShannonDiv_comm]

/-- For finite measures `μ` and `ν`, `jensenShannonDist μ ν = 0` if and only if `μ = ν`. -/
@[simp, grind =]
theorem jensenShannonDist_eq_zero_iff {α : Type*} {mα : MeasurableSpace α} {μ ν : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] : jensenShannonDist μ ν = 0 ↔ μ = ν := by
  rw [jensenShannonDist_def, Real.sqrt_eq_zero ENNReal.toReal_nonneg,
    ENNReal.toReal_eq_zero_iff, or_iff_left jensenShannonDiv_ne_top, jensenShannonDiv_eq_zero_iff]

/-- The squared Jensen–Shannon distance recovers the real Jensen–Shannon divergence. -/
theorem jensenShannonDist_sq {α : Type*} {mα : MeasurableSpace α} (μ ν : Measure α) :
    jensenShannonDist μ ν ^ 2 = (jensenShannonDiv μ ν).toReal :=
  Real.sq_sqrt ENNReal.toReal_nonneg

/-- For probability measures `μ` and `ν`, `jensenShannonDist μ ν ≤ √(Real.log 2)`. -/
theorem jensenShannonDist_le_sqrt_log_two {α : Type*} {mα : MeasurableSpace α} {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    jensenShannonDist μ ν ≤ Real.sqrt (Real.log 2) := by
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (jensenShannonDiv_le_ofReal_log_two (μ := μ) (ν := ν))
  rw [ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num))] at hle
  exact Real.sqrt_le_sqrt hle

/-- Data-processing contraction for `jensenShannonDist` along a measurable map. -/
theorem jensenShannonDist_map_le {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {g : α → β} (hg : Measurable g) :
    jensenShannonDist (μ.map g) (ν.map g) ≤ jensenShannonDist μ ν :=
  Real.sqrt_le_sqrt (ENNReal.toReal_mono jensenShannonDiv_ne_top (jensenShannonDiv_map_le hg))

/-- Data-processing contraction for `jensenShannonDist` along a Markov kernel. -/
theorem jensenShannonDist_comp_right_le {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {κ : Kernel α β} [IsMarkovKernel κ] :
    jensenShannonDist (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ jensenShannonDist μ ν :=
  Real.sqrt_le_sqrt (ENNReal.toReal_mono jensenShannonDiv_ne_top jensenShannonDiv_comp_right_le)

/-- **Endres–Schindelin triangle inequality**: for arbitrary finite measures `μ`, `ν`, `η` on a
measurable space, `jensenShannonDist μ η ≤ jensenShannonDist μ ν + jensenShannonDist ν η`. -/
theorem jensenShannonDist_triangle (μ ν η : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure η] :
    jensenShannonDist μ η ≤ jensenShannonDist μ ν + jensenShannonDist ν η := by
  set ρ : Measure α := μ + ν + η
  have hμρ : μ ≪ ρ := (Measure.AbsolutelyContinuous.rfl.add_right ν).add_right η
  have hνρ : ν ≪ ρ := (Measure.AbsolutelyContinuous.rfl.add_right' μ).add_right η
  have hηρ : η ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right' (μ + ν)
  let F (ξ₁ ξ₂ : Measure α) : α → ℝ :=
    fun x ↦ Real.sqrt (jsKernel (ξ₁.rnDeriv ρ x).toReal (ξ₂.rnDeriv ρ x).toReal)
  have hmem {ξ₁ ξ₂ : Measure α} [IsFiniteMeasure ξ₁] [IsFiniteMeasure ξ₂] :
      MemLp (F ξ₁ ξ₂) 2 ρ := by
    have hmeas : Measurable (F ξ₁ ξ₂) := by simp only [F, jsKernel_def]; fun_prop
    rw [memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable]
    exact (integrable_jsKernel_rnDeriv ξ₁ ξ₂ ρ).congr (ae_of_all _ fun x ↦
      (Real.sq_sqrt (jsKernel_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)).symm)
  have hA : MemLp (F μ ν) 2 ρ := hmem; have hB : MemLp (F ν η) 2 ρ := hmem
  have hC : MemLp (F μ η) 2 ρ := hmem
  have hle_lp : ‖hC.toLp (F μ η)‖ ≤ ‖hA.toLp (F μ ν) + hB.toLp (F ν η)‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [hC.coeFn_toLp, Lp.coeFn_add (hA.toLp (F μ ν)) (hB.toLp (F ν η)),
      hA.coeFn_toLp, hB.coeFn_toLp] with x hxC hxAB hxA hxB
    simp only [Pi.add_apply] at hxAB
    rw [hxC, hxAB, hxA, hxB, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg
      (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    exact sqrt_jsKernel_triangle ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hnorm_eq {ξ₁ ξ₂ : Measure α} [IsFiniteMeasure ξ₁] [IsFiniteMeasure ξ₂]
      (hξ₁ : ξ₁ ≪ ρ) (hξ₂ : ξ₂ ≪ ρ) (hM : MemLp (F ξ₁ ξ₂) 2 ρ) :
      ‖hM.toLp (F ξ₁ ξ₂)‖ = Real.sqrt 2 * jensenShannonDist ξ₁ ξ₂ := by
    rw [norm_Lp_two_eq_sqrt_integral_sq _ hM.coeFn_toLp, show (fun x ↦ F ξ₁ ξ₂ x ^ 2) = fun x ↦
        jsKernel (ξ₁.rnDeriv ρ x).toReal (ξ₂.rnDeriv ρ x).toReal from funext fun _ ↦
        Real.sq_sqrt (jsKernel_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
      ← two_mul_toReal_jensenShannonDiv_eq_integral hξ₁ hξ₂, Real.sqrt_mul zero_le_two,
      jensenShannonDist_def]
  exact le_of_mul_le_mul_left (by
    rw [mul_add, ← hnorm_eq hμρ hηρ hC, ← hnorm_eq hμρ hνρ hA, ← hnorm_eq hνρ hηρ hB]
    exact hle_lp.trans (norm_add_le (hA.toLp (F μ ν)) (hB.toLp (F ν η))))
    (Real.sqrt_pos.mpr two_pos)

end DominatingMeasure

/-! ### Discrete `PMF` metric and `WithJSDist` metric space wrapper -/

section PMFMetric

/-- The Jensen–Shannon distance between two probability mass functions `p, q : PMF X`, evaluated on
the discrete measurable space `⊤ : MeasurableSpace X`. -/
noncomputable def pmfJensenShannonDist {X : Type*} (p q : PMF X) : ℝ :=
  jensenShannonDist (@PMF.toMeasure X ⊤ p) (@PMF.toMeasure X ⊤ q)

/-- Definitional unfolding of `pmfJensenShannonDist`. -/
theorem pmfJensenShannonDist_def {X : Type*} (p q : PMF X) :
    pmfJensenShannonDist p q =
      jensenShannonDist (@PMF.toMeasure X ⊤ p) (@PMF.toMeasure X ⊤ q) := by rfl

private lemma two_mul_toReal_jensenShannonDiv_toMeasure_eq_tsum {X : Type*}
    [MeasurableSpace X] [MeasurableSingletonClass X] (p q : PMF X) :
    2 * (jensenShannonDiv p.toMeasure q.toMeasure).toReal =
      ∑' x : X, jsKernel (p x).toReal (q x).toReal := by
  set μ : Measure X := p.toMeasure; set ν : Measure X := q.toMeasure
  set ρ : Measure X := μ + ν; set S : Set X := p.support ∪ q.support
  have hSc : S.Countable := p.support_countable.union q.support_countable
  rw [two_mul_toReal_jensenShannonDiv_eq_integral
    (Measure.AbsolutelyContinuous.rfl.add_right ν)
    (Measure.AbsolutelyContinuous.rfl.add_right' μ)]
  have hρSc : ρ Sᶜ = 0 := by
    simp [ρ, μ, ν, (p.toMeasure_apply_eq_zero_iff hSc.measurableSet.compl).mpr
        (disjoint_compl_right.mono_left Set.subset_union_left),
      (q.toMeasure_apply_eq_zero_iff hSc.measurableSet.compl).mpr
        (disjoint_compl_right.mono_left Set.subset_union_right)]
  have h_restr_eq : (∫ x in S, jsKernel (μ.rnDeriv ρ x).toReal (ν.rnDeriv ρ x).toReal ∂ρ) =
      ∫ x, jsKernel (μ.rnDeriv ρ x).toReal (ν.rnDeriv ρ x).toReal ∂ρ :=
    congrArg (fun m : Measure X ↦ ∫ x, jsKernel (μ.rnDeriv ρ x).toReal (ν.rnDeriv ρ x).toReal ∂m)
      (Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hρSc))
  rw [← h_restr_eq, setIntegral_countable _ hSc (integrable_jsKernel_rnDeriv μ ν ρ).integrableOn]
  have hterm (x : S) :
      ρ.real {(x : X)} • jsKernel (μ.rnDeriv ρ (x : X)).toReal (ν.rnDeriv ρ (x : X)).toReal =
        jsKernel (p (x : X)).toReal (q (x : X)).toReal := by
    have hsing : MeasurableSet ({(x : X)} : Set X) := measurableSet_singleton _
    have hρx : ρ {(x : X)} = p (x : X) + q (x : X) := by
      simp [ρ, μ, ν, p.toMeasure_apply_singleton _ hsing, q.toMeasure_apply_singleton _ hsing]
    have hρx_ne : ρ {(x : X)} ≠ 0 := by rw [hρx, add_ne_zero]; exact x.property
    have hρx_top : ρ {(x : X)} ≠ ∞ := measure_ne_top ρ _
    have hrn_eq (r : PMF X) : (r.toMeasure.rnDeriv ρ (x : X)).toReal =
        (r (x : X)).toReal / ((p (x : X)).toReal + (q (x : X)).toReal) := by
      rw [Measure.rnDeriv_eq_measure_singleton_div hρx_ne hρx_top, hρx, ENNReal.toReal_div,
        ENNReal.toReal_add (p.apply_ne_top _) (q.apply_ne_top _),
        r.toMeasure_apply_singleton _ hsing]
    have hρx_real : ρ.real {(x : X)} = (p (x : X)).toReal + (q (x : X)).toReal := by
      rw [measureReal_def, hρx, ENNReal.toReal_add (p.apply_ne_top _) (q.apply_ne_top _)]
    have hρ_pos : 0 < (p (x : X)).toReal + (q (x : X)).toReal :=
      hρx_real ▸ ENNReal.toReal_pos hρx_ne hρx_top
    rw [smul_eq_mul, hρx_real, show μ = p.toMeasure from rfl, show ν = q.toMeasure from rfl,
      hrn_eq p, hrn_eq q, div_eq_inv_mul, div_eq_inv_mul, jsKernel_mul, ← mul_assoc,
      mul_inv_cancel₀ hρ_pos.ne', one_mul]
  simp_rw [hterm, tsum_subtype S fun x ↦ jsKernel (p x).toReal (q x).toReal]
  refine tsum_congr fun x ↦ ?_
  by_cases hx : x ∈ S
  · simp [hx]
  · simp [hx, (p.apply_eq_zero_iff x).mpr fun h ↦ hx (Or.inl h),
      (q.apply_eq_zero_iff x).mpr fun h ↦ hx (Or.inr h)]

/-- Series formula for `PMF` Jensen–Shannon divergence:
$2 \, D_{\mathrm{JS}}(p, q) = \sum_{x \in X} K_{\mathrm{JS}}(p(x), q(x))$. -/
theorem two_mul_toReal_jensenShannonDiv_pmf_eq_tsum {X : Type*} (p q : PMF X) :
    2 * (jensenShannonDiv (@PMF.toMeasure X ⊤ p) (@PMF.toMeasure X ⊤ q)).toReal =
      ∑' x : X, jsKernel (p x).toReal (q x).toReal :=
  let _ : MeasurableSpace X := ⊤
  let _ : DiscreteMeasurableSpace X := DiscreteMeasurableSpace.mk fun _ ↦ trivial
  two_mul_toReal_jensenShannonDiv_toMeasure_eq_tsum p q

/-- Measurable-space invariance bridge: for any measurable space on `X` with measurable singletons,
`jensenShannonDiv p.toMeasure q.toMeasure` agrees with the discrete `⊤` evaluation. -/
theorem jensenShannonDiv_toMeasure_pmf {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (p q : PMF X) :
    jensenShannonDiv p.toMeasure q.toMeasure =
      jensenShannonDiv (@PMF.toMeasure X ⊤ p) (@PMF.toMeasure X ⊤ q) := by
  have htop_ne : jensenShannonDiv (@PMF.toMeasure X ⊤ p) (@PMF.toMeasure X ⊤ q) ≠ ∞ :=
    let _ : MeasurableSpace X := ⊤; jensenShannonDiv_ne_top
  exact (ENNReal.toReal_eq_toReal_iff' jensenShannonDiv_ne_top htop_ne).mp (by
    linarith [two_mul_toReal_jensenShannonDiv_toMeasure_eq_tsum p q,
      two_mul_toReal_jensenShannonDiv_pmf_eq_tsum p q])

/-- Measurable-space invariance bridge for `jensenShannonDist`: under any measurable space on `X`
with measurable singletons,
`jensenShannonDist p.toMeasure q.toMeasure = pmfJensenShannonDist p q`. -/
theorem jensenShannonDist_toMeasure_pmf {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (p q : PMF X) :
    jensenShannonDist p.toMeasure q.toMeasure = pmfJensenShannonDist p q := by
  rw [jensenShannonDist_def, pmfJensenShannonDist_def, jensenShannonDist_def,
    jensenShannonDiv_toMeasure_pmf]

/-- Finite-sum formula for `pmfJensenShannonDist`: on a `Fintype X`,
$2 \, d_{\mathrm{JS}}(p, q)^2 = \sum_{x \in X} K_{\mathrm{JS}}(p(x), q(x))$. -/
theorem two_mul_sq_pmfJensenShannonDist_eq_sum {X : Type*} [Fintype X] (p q : PMF X) :
    2 * pmfJensenShannonDist p q ^ 2 = ∑ x : X, jsKernel (p x).toReal (q x).toReal := by
  rw [pmfJensenShannonDist_def, jensenShannonDist_sq,
    two_mul_toReal_jensenShannonDiv_pmf_eq_tsum, tsum_fintype]

/-- Nonnegativity of `pmfJensenShannonDist`. -/
theorem pmfJensenShannonDist_nonneg {X : Type*} (p q : PMF X) :
    0 ≤ pmfJensenShannonDist p q := jensenShannonDist_nonneg _ _

/-- Self-distance vanishes for `pmfJensenShannonDist`. -/
@[simp, grind =] theorem pmfJensenShannonDist_self {X : Type*} (p : PMF X) :
    pmfJensenShannonDist p p = 0 :=
  let _ : MeasurableSpace X := ⊤; jensenShannonDist_self (@PMF.toMeasure X ⊤ p)

/-- Symmetry of `pmfJensenShannonDist`. -/
theorem pmfJensenShannonDist_comm {X : Type*} (p q : PMF X) :
    pmfJensenShannonDist p q = pmfJensenShannonDist q p := jensenShannonDist_comm _ _

/-- Identity of indiscernibles for `pmfJensenShannonDist`. -/
@[simp, grind =]
theorem pmfJensenShannonDist_eq_zero_iff {X : Type*} {p q : PMF X} :
    pmfJensenShannonDist p q = 0 ↔ p = q := by
  let _ : MeasurableSpace X := ⊤
  have _ : DiscreteMeasurableSpace X := DiscreteMeasurableSpace.mk fun _ ↦ trivial
  rw [pmfJensenShannonDist_def, jensenShannonDist_eq_zero_iff, PMF.toMeasure_inj]

/-- Triangle inequality for `pmfJensenShannonDist`. -/
theorem pmfJensenShannonDist_triangle {X : Type*} (p q r : PMF X) :
    pmfJensenShannonDist p r ≤ pmfJensenShannonDist p q + pmfJensenShannonDist q r :=
  let _ : MeasurableSpace X := ⊤
  jensenShannonDist_triangle (@PMF.toMeasure X ⊤ p) (@PMF.toMeasure X ⊤ q)
    (@PMF.toMeasure X ⊤ r)

/-- Universal $\sqrt{\log 2}$ diameter bound for `pmfJensenShannonDist`. -/
theorem pmfJensenShannonDist_le_sqrt_log_two {X : Type*} (p q : PMF X) :
    pmfJensenShannonDist p q ≤ Real.sqrt (Real.log 2) :=
  let _ : MeasurableSpace X := ⊤
  jensenShannonDist_le_sqrt_log_two (μ := @PMF.toMeasure X ⊤ p) (ν := @PMF.toMeasure X ⊤ q)

/-- A type wrapper around `PMF X` equipping discrete probability distributions on `X` with the
Endres–Schindelin Jensen–Shannon metric `pmfJensenShannonDist`. -/
@[ext]
structure WithJSDist (X : Type*) where
  /-- Construct a `WithJSDist X` element from a probability mass function. -/
  ofPMF ::
  /-- The underlying probability mass function. -/
  toPMF : PMF X

@[simp] theorem WithJSDist.toPMF_ofPMF {X : Type*} (p : PMF X) :
    (WithJSDist.ofPMF p).toPMF = p := rfl

@[simp] theorem WithJSDist.ofPMF_toPMF {X : Type*} (p : WithJSDist X) :
    WithJSDist.ofPMF p.toPMF = p := rfl

/-- Canonical equivalence between `WithJSDist X` and `PMF X`. -/
@[expose] def WithJSDist.equiv (X : Type*) : WithJSDist X ≃ PMF X :=
  ⟨WithJSDist.toPMF, WithJSDist.ofPMF, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp] theorem WithJSDist.equiv_apply {X : Type*} (p : WithJSDist X) :
    WithJSDist.equiv X p = p.toPMF := rfl

@[simp] theorem WithJSDist.equiv_symm_apply {X : Type*} (p : PMF X) :
    (WithJSDist.equiv X).symm p = WithJSDist.ofPMF p := rfl

/-- The Endres–Schindelin `MetricSpace` instance on `WithJSDist X` for every type `X`. -/
noncomputable instance instMetricSpaceWithJSDist (X : Type*) : MetricSpace (WithJSDist X) where
  dist p q := pmfJensenShannonDist p.toPMF q.toPMF
  dist_self p := pmfJensenShannonDist_self p.toPMF
  dist_comm p q := pmfJensenShannonDist_comm p.toPMF q.toPMF
  dist_triangle p q r := pmfJensenShannonDist_triangle p.toPMF q.toPMF r.toPMF
  eq_of_dist_eq_zero h := WithJSDist.ext ((pmfJensenShannonDist_eq_zero_iff).mp h)

/-- Evaluation of `dist` on `WithJSDist X` in terms of `pmfJensenShannonDist`. -/
@[simp] theorem WithJSDist.dist_eq {X : Type*} (p q : WithJSDist X) :
    dist p q = pmfJensenShannonDist p.toPMF q.toPMF := rfl

/-- Distance between wrapped elements `WithJSDist.ofPMF p` and `WithJSDist.ofPMF q`. -/
theorem WithJSDist.dist_ofPMF {X : Type*} (p q : PMF X) :
    dist (WithJSDist.ofPMF p) (WithJSDist.ofPMF q) = pmfJensenShannonDist p q := rfl

end PMFMetric

/-! ### Maximal $\log 2$ attainment and concrete witnesses -/

section MaximalAttainment

variable {α : Type*} [MeasurableSpace α]

/-- **Characterization of maximal $\log 2$ Jensen–Shannon divergence**: for probability measures
`μ` and `ν` on a measurable space, $D_{\mathrm{JS}}(\mu, \nu) = \log 2$ if and only if
`μ ⟂ₘ ν`. -/
theorem jensenShannonDiv_eq_ofReal_log_two_iff_mutuallySingular {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    jensenShannonDiv μ ν = ENNReal.ofReal (Real.log 2) ↔ μ ⟂ₘ ν := by
  set ρ : Measure α := μ + ν
  have hμρ : μ ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right ν
  have hνρ : ν ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right' μ
  have hsum_ae : ∀ᵐ x ∂ρ, (μ.rnDeriv ρ x).toReal + (ν.rnDeriv ρ x).toReal = 1 := by
    filter_upwards [Measure.rnDeriv_add' μ ν ρ, ρ.rnDeriv_self,
      Measure.rnDeriv_lt_top μ ρ, Measure.rnDeriv_lt_top ν ρ] with x hadd hself hμlt hνlt
    simp only [Pi.add_apply] at hadd
    have h1 := congrArg ENNReal.toReal (show μ.rnDeriv ρ x + ν.rnDeriv ρ x = 1 from hadd ▸ hself)
    rwa [ENNReal.toReal_add hμlt.ne hνlt.ne, ENNReal.toReal_one] at h1
  have h_const_int : ∫ _, Real.log 2 ∂ρ = 2 * Real.log 2 := by
    rw [integral_const, smul_eq_mul, measureReal_def]
    simp only [ρ, add_apply, measure_univ, ENNReal.toReal_add ENNReal.one_ne_top ENNReal.one_ne_top,
      ENNReal.toReal_one]; ring
  have h_iff_ae : jensenShannonDiv μ ν = ENNReal.ofReal (Real.log 2) ↔
      ∀ᵐ x ∂ρ, (μ.rnDeriv ρ x).toReal = 0 ∨ (ν.rnDeriv ρ x).toReal = 0 := by
    calc jensenShannonDiv μ ν = ENNReal.ofReal (Real.log 2)
        ↔ (jensenShannonDiv μ ν).toReal = Real.log 2 := by
          rw [← ENNReal.toReal_eq_toReal_iff' jensenShannonDiv_ne_top ENNReal.ofReal_ne_top,
            ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num))]
      _ ↔ 2 * (jensenShannonDiv μ ν).toReal = 2 * Real.log 2 :=
          ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      _ ↔ ∫ x, (Real.log 2 - jsKernel (μ.rnDeriv ρ x).toReal (ν.rnDeriv ρ x).toReal) ∂ρ = 0 := by
          rw [two_mul_toReal_jensenShannonDiv_eq_integral hμρ hνρ, integral_sub
            (integrable_const (Real.log 2)) (integrable_jsKernel_rnDeriv μ ν ρ), h_const_int]
          exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      _ ↔ (fun x ↦ Real.log 2 - jsKernel (μ.rnDeriv ρ x).toReal (ν.rnDeriv ρ x).toReal) =ᵐ[ρ]
            0 := integral_eq_zero_iff_of_nonneg_ae
          (hsum_ae.mono fun _ hx ↦ sub_nonneg.mpr
            (jsKernel_le_log_two_of_add_eq_one ENNReal.toReal_nonneg ENNReal.toReal_nonneg hx))
          ((integrable_const (Real.log 2)).sub (integrable_jsKernel_rnDeriv μ ν ρ))
      _ ↔ ∀ᵐ x ∂ρ, (μ.rnDeriv ρ x).toReal = 0 ∨ (ν.rnDeriv ρ x).toReal = 0 := by
          refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
          · filter_upwards [h, hsum_ae] with x hx hsum
            exact (jsKernel_eq_log_two_iff_of_add_eq_one ENNReal.toReal_nonneg
              ENNReal.toReal_nonneg hsum).mp (sub_eq_zero.mp hx).symm
          · filter_upwards [h, hsum_ae] with x hx hsum
            exact sub_eq_zero.mpr ((jsKernel_eq_log_two_iff_of_add_eq_one ENNReal.toReal_nonneg
              ENNReal.toReal_nonneg hsum).mpr hx).symm
  refine h_iff_ae.trans ⟨fun hae ↦ ?_, fun hms ↦ ?_⟩
  · set s : Set α := {x | μ.rnDeriv ρ x = 0}
    have hs : MeasurableSet s := measurableSet_eq_fun (μ.measurable_rnDeriv ρ) measurable_const
    refine ⟨s, hs, (Measure.setLIntegral_rnDeriv hμρ s).symm.trans
        (setLIntegral_eq_zero hs fun _ hx ↦ hx), ?_⟩
    rw [← Measure.setLIntegral_rnDeriv hνρ]
    refine (lintegral_eq_zero_iff' (ν.measurable_rnDeriv ρ).aemeasurable).mpr ?_
    filter_upwards [ae_restrict_mem hs.compl, ae_restrict_of_ae hae,
      ae_restrict_of_ae (μ.rnDeriv_lt_top ρ), ae_restrict_of_ae (ν.rnDeriv_lt_top ρ)] with
      x hxsc hx0 hμtop hνtop
    rcases hx0 with hμ0 | hν0
    · exact absurd ((ENNReal.toReal_eq_zero_iff _).mp hμ0 |>.resolve_right hμtop.ne) hxsc
    · exact (ENNReal.toReal_eq_zero_iff _).mp hν0 |>.resolve_right hνtop.ne
  · set s : Set α := hms.nullSet; have hs : MeasurableSet s := hms.measurableSet_nullSet
    have hμs : ∀ᵐ x ∂ρ, x ∈ s → μ.rnDeriv ρ x = 0 := (ae_restrict_iff' hs).mp
      ((lintegral_eq_zero_iff (μ.measurable_rnDeriv ρ)).mp
        (by rw [Measure.setLIntegral_rnDeriv hμρ, hms.measure_nullSet]))
    have hνsc : ∀ᵐ x ∂ρ, x ∈ sᶜ → ν.rnDeriv ρ x = 0 := (ae_restrict_iff' hs.compl).mp
      ((lintegral_eq_zero_iff (ν.measurable_rnDeriv ρ)).mp
        (by rw [Measure.setLIntegral_rnDeriv hνρ, hms.measure_compl_nullSet]))
    filter_upwards [hμs, hνsc] with x hxμ hxν
    by_cases hxs : x ∈ s <;> [exact Or.inl (by simp [hxμ hxs]); exact Or.inr (by simp [hxν hxs])]

/-- **Characterization of maximal $\sqrt{\log 2}$ Jensen–Shannon distance**: for probability
measures `μ` and `ν`, `jensenShannonDist μ ν = √(Real.log 2)` if and only if `μ ⟂ₘ ν`. -/
theorem jensenShannonDist_eq_sqrt_log_two_iff_mutuallySingular {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    jensenShannonDist μ ν = Real.sqrt (Real.log 2) ↔ μ ⟂ₘ ν := by
  rw [← jensenShannonDiv_eq_ofReal_log_two_iff_mutuallySingular, jensenShannonDist_def]
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, ENNReal.toReal_ofReal hlog2]⟩
  have hsq := congrArg (· ^ 2) h
  rw [Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt hlog2] at hsq
  rwa [← ENNReal.toReal_eq_toReal_iff' jensenShannonDiv_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hlog2]

/-- **Characterization of maximal $\log 2$ divergence for `PMF`s**:
$D_{\mathrm{JS}}(p, q) = \log 2$ if and only if `Disjoint p.support q.support`. -/
theorem jensenShannonDiv_pmf_eq_ofReal_log_two_iff {X : Type*} (p q : PMF X) :
    jensenShannonDiv (@PMF.toMeasure X ⊤ p) (@PMF.toMeasure X ⊤ q) = ENNReal.ofReal (Real.log 2) ↔
      Disjoint p.support q.support := by
  let _ : MeasurableSpace X := ⊤
  rw [jensenShannonDiv_eq_ofReal_log_two_iff_mutuallySingular]
  refine ⟨fun ⟨s, _, hps, hqs⟩ ↦ ?_, fun hdisj ↦ ⟨q.support, trivial,
    (@PMF.toMeasure_apply_eq_zero_iff X ⊤ p q.support MeasurableSpace.measurableSet_top).mpr hdisj,
    (@PMF.toMeasure_apply_eq_zero_iff X ⊤ q q.supportᶜ MeasurableSpace.measurableSet_top).mpr
      disjoint_compl_right⟩⟩
  rw [@PMF.toMeasure_apply_eq_zero_iff X ⊤ p s MeasurableSpace.measurableSet_top] at hps
  rw [@PMF.toMeasure_apply_eq_zero_iff X ⊤ q sᶜ MeasurableSpace.measurableSet_top] at hqs
  exact Set.disjoint_left.mpr fun x hxp hxq ↦
    Set.disjoint_left.mp hqs hxq (Set.disjoint_left.mp hps hxp)

/-- **Characterization of maximal $\sqrt{\log 2}$ distance for `PMF`s**:
`pmfJensenShannonDist p q = √(Real.log 2)` if and only if `Disjoint p.support q.support`. -/
theorem pmfJensenShannonDist_eq_sqrt_log_two_iff {X : Type*} (p q : PMF X) :
    pmfJensenShannonDist p q = Real.sqrt (Real.log 2) ↔ Disjoint p.support q.support :=
  let _ : MeasurableSpace X := ⊤
  (jensenShannonDist_eq_sqrt_log_two_iff_mutuallySingular).trans
    ((jensenShannonDiv_eq_ofReal_log_two_iff_mutuallySingular
        (μ := @PMF.toMeasure X ⊤ p) (ν := @PMF.toMeasure X ⊤ q)).symm.trans
      (jensenShannonDiv_pmf_eq_ofReal_log_two_iff p q))

/-- Distance between distinct Dirac measures on a measurable space with measurable singletons equals
$\sqrt{\log 2}$. -/
theorem jensenShannonDist_dirac_of_ne [MeasurableSingletonClass α] {x y : α} (hxy : x ≠ y) :
    jensenShannonDist (Measure.dirac x) (Measure.dirac y) = Real.sqrt (Real.log 2) := by
  rw [jensenShannonDist_def, jensenShannonDiv_dirac_of_ne hxy,
    ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num))]

/-- Distance between distinct Dirac point masses `PMF.pure x` and `PMF.pure y` equals
$\sqrt{\log 2}$. -/
theorem pmfJensenShannonDist_dirac_of_ne {X : Type*} {x y : X} (hxy : x ≠ y) :
    pmfJensenShannonDist (PMF.pure x) (PMF.pure y) = Real.sqrt (Real.log 2) := by
  rw [pmfJensenShannonDist_eq_sqrt_log_two_iff, PMF.support_pure, PMF.support_pure]
  exact Set.disjoint_singleton.mpr hxy

private noncomputable def boolUnifPMF : PMF Bool :=
  PMF.ofFintype (fun _ : Bool ↦ (2⁻¹ : ℝ≥0∞)) (by
    simp only [Fintype.univ_bool, Finset.sum_insert, Finset.mem_singleton, Bool.true_eq_false,
      not_false_eq_true, Finset.sum_singleton]; exact ENNReal.inv_two_add_inv_two)

private lemma pmf_bool_pure_unif_dist_sq (b : Bool) :
    pmfJensenShannonDist (PMF.pure b) boolUnifPMF ^ 2 = (3 / 4 : ℝ) * Real.log (4 / 3) := by
  have hsum := two_mul_sq_pmfJensenShannonDist_eq_sum (PMF.pure b) boolUnifPMF
  rw [Fintype.sum_bool] at hsum
  have hq (x : Bool) : (boolUnifPMF x).toReal = 2⁻¹ := by simp [boolUnifPMF]
  have hmul : 2⁻¹ * Real.log (2 / 3) + 2⁻¹ * Real.log 2 = 2⁻¹ * Real.log (4 / 3) := by
    rw [← mul_add, ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have h0 : jsKernel 0 (2⁻¹ : ℝ) = 2⁻¹ * Real.log 2 := by rw [jsKernel_def]; norm_num
  have h1 : jsKernel 1 (2⁻¹ : ℝ) = Real.log (4 / 3) + 2⁻¹ * Real.log (2 / 3) := by
    rw [jsKernel_def]; norm_num
  cases b
  · rw [show (PMF.pure false true).toReal = 0 by simp,
      show (PMF.pure false false).toReal = 1 by simp, hq, hq, h0, h1] at hsum; linarith
  · rw [show (PMF.pure true true).toReal = 1 by simp,
      show (PMF.pure true false).toReal = 0 by simp, hq, hq, h1, h0] at hsum; linarith

/-- Concrete `WithJSDist Bool` strict triangle-inequality witness: taking
$p = \delta_{\mathrm{false}}$, $q = \frac{1}{2}\delta_{\mathrm{false}} +
\frac{1}{2}\delta_{\mathrm{true}}$, and $r = \delta_{\mathrm{true}}$, all distances are strictly
positive, $d(p, r) = \sqrt{\log 2}$, and $d(p, r) < d(p, q) + d(q, r)$. -/
theorem exists_pmf_bool_strict_triangle :
    ∃ p q r : WithJSDist Bool,
      0 < dist p q ∧ 0 < dist q r ∧ dist p r = Real.sqrt (Real.log 2) ∧
        dist p r < dist p q + dist q r := by
  let p := WithJSDist.ofPMF (PMF.pure false); let q := WithJSDist.ofPMF boolUnifPMF
  let r := WithJSDist.ofPMF (PMF.pure true)
  have hpq_ne : p ≠ q := fun h ↦ by
    have hval := congrArg (fun x : WithJSDist Bool ↦ (x.toPMF false).toReal) h
    simp only [p, q, boolUnifPMF, PMF.pure_apply, ite_true, ENNReal.toReal_one,
      PMF.ofFintype_apply] at hval; norm_num at hval
  have hqr_ne : q ≠ r := fun h ↦ by
    have hval := congrArg (fun x : WithJSDist Bool ↦ (x.toPMF false).toReal) h
    simp only [q, r, boolUnifPMF, PMF.ofFintype_apply, PMF.pure_apply, Bool.false_eq_true,
      ite_false, ENNReal.toReal_zero] at hval; norm_num at hval
  have hpr : dist p r = Real.sqrt (Real.log 2) :=
    pmfJensenShannonDist_dirac_of_ne Bool.false_ne_true
  have hval (b : Bool) :
      dist (WithJSDist.ofPMF (PMF.pure b)) q = Real.sqrt ((3 / 4 : ℝ) * Real.log (4 / 3)) := by
    rw [← Real.sqrt_sq dist_nonneg, WithJSDist.dist_ofPMF, pmf_bool_pure_unif_dist_sq b]
  have hstrict : dist p r < dist p q + dist q r := by
    rw [hpr, hval false, dist_comm q r, hval true, ← two_mul,
      show 2 * Real.sqrt ((3 / 4 : ℝ) * Real.log (4 / 3)) =
          Real.sqrt (Real.log ((4 / 3 : ℝ) ^ (3 : ℕ))) by
        rw [show (2 : ℝ) = Real.sqrt 4 from (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)).symm.trans
            (by norm_num), ← Real.sqrt_mul (by norm_num), ← mul_assoc,
          show (4 : ℝ) * (3 / 4) = 3 by norm_num, Real.log_pow, Nat.cast_ofNat]]
    exact Real.sqrt_lt_sqrt (Real.log_nonneg (by norm_num))
      (Real.log_lt_log (by norm_num) (by norm_num))
  exact ⟨p, q, r, dist_pos.mpr hpq_ne, dist_pos.mpr hqr_ne, hpr, hstrict⟩

/- Concrete `WithJSDist (Fin 3)` witness: three distinct Dirac point masses form an equilateral
triangle of maximal side length $\sqrt{\log 2}$ satisfying strict triangle inequality, while the
uniform distribution lies at strictly positive sub-maximal distance
$0 < d(p_0, u) < \sqrt{\log 2}$. -/
example :
    ∃ p₀ p₁ p₂ u : WithJSDist (Fin 3),
      dist p₀ p₁ = Real.sqrt (Real.log 2) ∧ dist p₁ p₂ = Real.sqrt (Real.log 2) ∧
        dist p₀ p₂ = Real.sqrt (Real.log 2) ∧ dist p₀ p₂ < dist p₀ p₁ + dist p₁ p₂ ∧
        0 < dist p₀ u ∧ dist p₀ u < Real.sqrt (Real.log 2) := by
  let u0 : PMF (Fin 3) := PMF.ofFintype (fun _ : Fin 3 ↦ (3⁻¹ : ℝ≥0∞)) (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))
  let pt (i : Fin 3) := WithJSDist.ofPMF (PMF.pure i); let u := WithJSDist.ofPMF u0
  have hpt {i j : Fin 3} (hij : i ≠ j) : dist (pt i) (pt j) = Real.sqrt (Real.log 2) :=
    pmfJensenShannonDist_dirac_of_ne hij
  have htri : dist (pt 0) (pt 2) < dist (pt 0) (pt 1) + dist (pt 1) (pt 2) := by
    rw [hpt (by decide), hpt (by decide), hpt (by decide)]
    linarith [Real.sqrt_pos.mpr (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
  have hp0u_ne : pt 0 ≠ u := fun h ↦ by
    have hval := congrArg (fun x : WithJSDist (Fin 3) ↦ (x.toPMF 0).toReal) h
    simp only [pt, u, u0, PMF.pure_apply, ite_true, ENNReal.toReal_one,
      PMF.ofFintype_apply] at hval; norm_num at hval
  have hp0u_lt : dist (pt 0) u < Real.sqrt (Real.log 2) := by
    refine lt_of_le_of_ne (pmfJensenShannonDist_le_sqrt_log_two _ _) fun h ↦ ?_
    rw [WithJSDist.dist_ofPMF, pmfJensenShannonDist_eq_sqrt_log_two_iff, PMF.support_pure] at h
    exact Set.disjoint_left.mp h rfl (by simp [u0])
  exact ⟨pt 0, pt 1, pt 2, u, hpt (by decide), hpt (by decide), hpt (by decide),
    htri, dist_pos.mpr hp0u_ne, hp0u_lt⟩

end MaximalAttainment

end InformationTheory
