module

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import TauCeti.Analysis.SpecialFunctions.Bessel.I

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Modified Bessel Mellin Transform, Wronskian, Macdonald Connection, and Matérn Closed Forms

Analytic connections between the modified Bessel functions of the first and second kinds `I_ν` and
`K_ν`, including the Heine–Basset Mellin transform and small-argument asymptotic of `K_ν`, Lommel's
cross-product identity and the Wronskian of `I_ν` and `K_ν`, Macdonald's connection formula, and
explicit half-integer Matérn closed forms.

## Main declarations

* `Real.integrableOn_rpow_mul_besselK`, `Real.integral_rpow_mul_besselK`,
  `Real.tendsto_rpow_mul_besselK_nhdsGT_zero`: Heine–Basset Mellin transform and small-argument
  asymptotic of `K_ν`.
* `Real.besselI_mul_besselK_add_one_add`, `Real.wronskian_besselI_besselK`: Lommel cross-product
  identity and Wronskian of `I_ν` and `K_ν`.
* `Real.two_mul_sin_pi_mul_besselK`, `Real.besselK_eq_pi_div_two_mul_sin`: Macdonald's connection
  formula in unconditional product and quotient forms.
* `Real.besselI_neg_one_half`, `Real.besselI_one_half`, `Real.besselK_one_half`,
  `Real.besselK_three_halves`: explicit half-integer Matérn closed forms.

## References

* James Cogdell, Jay Jorgenson, Lejla Smajlovic, *Kronecker limit functions and an extension of
  the Rohrlich-Jensen formula*, arXiv:2101.09599 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology Real

namespace Real

/-! ### Heine–Basset Mellin transform and small-argument asymptotic of `K_ν` -/

private lemma cosh_rpow_neg_mul_exp_eq (ν s t : ℝ) :
    |2 * exp (2 * t)| • ((2 : ℝ) ^ (s - 1) * ((exp (2 * t)) ^ ((s + ν) / 2 - 1) *
        (1 + exp (2 * t)) ^ (-((s + ν) / 2 + (s - ν) / 2)))) =
      (cosh t) ^ (-s) * exp (ν * t) := by
  have hcosh : cosh t = 2⁻¹ * (exp t)⁻¹ * (1 + exp (2 * t)) := by
    rw [cosh_eq, show 2 * t = t + t by ring, exp_add, exp_neg]; field_simp [(exp_pos t).ne']; ring
  have h1 : (cosh t) ^ (-s) = (2 : ℝ) ^ s * exp (s * t) * (1 + exp (2 * t)) ^ (-s) := by
    rw [hcosh, mul_rpow (by positivity) (by positivity), mul_rpow (by positivity) (by positivity),
      inv_rpow zero_le_two, ← rpow_neg zero_le_two, neg_neg, inv_rpow (exp_pos t).le,
      ← rpow_neg (exp_pos t).le, neg_neg, ← exp_mul, mul_comm t s]
  rw [smul_eq_mul, abs_of_pos (by positivity : 0 < 2 * exp (2 * t)), ← exp_mul,
    show (s + ν) / 2 + (s - ν) / 2 = s by ring, h1]
  have h2s : (2 : ℝ) ^ s = 2 * (2 : ℝ) ^ (s - 1) := by
    conv_lhs => rw [show s = 1 + (s - 1) by ring, rpow_add two_pos, rpow_one]
  have hexp_eq : exp (2 * t) * exp (2 * t * ((s + ν) / 2 - 1)) = exp (s * t) * exp (ν * t) := by
    rw [← exp_add, ← exp_add]; congr 1; ring
  linear_combination (1 + exp (2 * t)) ^ (-s) *
    (2 * (2 : ℝ) ^ (s - 1) * hexp_eq - exp (s * t) * exp (ν * t) * h2s)

private lemma exp_two_mul_image_univ : (fun t : ℝ ↦ exp (2 * t)) '' (univ : Set ℝ) = Ioi 0 := by
  ext w; simp only [mem_image, mem_univ, true_and, mem_Ioi]
  exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ exp_pos _, fun hw ↦ ⟨log w / 2, by
    rw [show 2 * (log w / 2) = log w by ring, exp_log hw]⟩⟩

private lemma hasDerivWithinAt_exp_two_mul (t : ℝ) :
    HasDerivWithinAt (fun u : ℝ ↦ exp (2 * u)) (2 * exp (2 * t)) univ t :=
  (((hasDerivAt_id' t).const_mul (2 : ℝ)).exp.congr_deriv (by ring)).hasDerivWithinAt

private lemma integrable_cosh_rpow_neg_mul_exp (ν : ℝ) {s : ℝ} (h : |ν| < s) :
    Integrable (fun t : ℝ ↦ (cosh t) ^ (-s) * exp (ν * t)) := by
  have hbeta : IntegrableOn (fun w : ℝ ↦ (2 : ℝ) ^ (s - 1) *
      (w ^ ((s + ν) / 2 - 1) * (1 + w) ^ (-((s + ν) / 2 + (s - ν) / 2)))) (Ioi 0) :=
    (TauCeti.integrableOn_rpow_mul_one_add_rpow (by linarith [(abs_lt.mp h).1])
      (by linarith [(abs_lt.mp h).2])).const_mul ((2 : ℝ) ^ (s - 1))
  rw [← exp_two_mul_image_univ, integrableOn_image_iff_integrableOn_abs_deriv_smul
    MeasurableSet.univ (fun t _ ↦ hasDerivWithinAt_exp_two_mul t)
    (fun _ _ _ _ ht ↦ by linarith [exp_injective ht])] at hbeta
  exact integrableOn_univ.mp
    (hbeta.congr_fun (fun t _ ↦ cosh_rpow_neg_mul_exp_eq ν s t) MeasurableSet.univ)

private lemma integral_univ_cosh_rpow_neg_mul_exp (ν : ℝ) {s : ℝ} (h : |ν| < s) :
    ∫ t : ℝ, (cosh t) ^ (-s) * exp (ν * t) =
      (2 : ℝ) ^ (s - 1) * ProbabilityTheory.beta ((s + ν) / 2) ((s - ν) / 2) := by
  have hsub := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun t _ ↦ hasDerivWithinAt_exp_two_mul t) (fun _ _ _ _ ht ↦ by linarith [exp_injective ht])
    (fun w : ℝ ↦ (2 : ℝ) ^ (s - 1) *
      (w ^ ((s + ν) / 2 - 1) * (1 + w) ^ (-((s + ν) / 2 + (s - ν) / 2))))
  rw [exp_two_mul_image_univ, integral_const_mul, TauCeti.integral_rpow_mul_one_add_rpow
    (by linarith [(abs_lt.mp h).1]) (by linarith [(abs_lt.mp h).2]),
    setIntegral_congr_fun MeasurableSet.univ (fun t _ ↦ cosh_rpow_neg_mul_exp_eq ν s t),
    setIntegral_univ] at hsub
  exact hsub.symm

private lemma integrableOn_cosh_rpow_neg_mul_cosh (ν : ℝ) {s : ℝ} (h : |ν| < s) :
    IntegrableOn (fun t : ℝ ↦ (cosh t) ^ (-s) * cosh (ν * t)) (Ioi 0) :=
  ((((integrable_cosh_rpow_neg_mul_exp ν h).add
    (integrable_cosh_rpow_neg_mul_exp (-ν) (by rwa [abs_neg]))).div_const 2).integrableOn).congr_fun
    (fun t _ ↦ by dsimp only [Pi.add_apply]; rw [cosh_eq (ν * t)]; ring_nf) measurableSet_Ioi

private lemma integral_Ioi_cosh_rpow_neg_mul_cosh (ν : ℝ) {s : ℝ} (h : |ν| < s) :
    ∫ t in Ioi (0 : ℝ), (cosh t) ^ (-s) * cosh (ν * t) =
      (2 : ℝ) ^ (s - 2) * ProbabilityTheory.beta ((s + ν) / 2) ((s - ν) / 2) := by
  have habs := integral_comp_abs (f := fun t : ℝ ↦ (cosh t) ^ (-s) * cosh (ν * t))
  have hcongr : (fun t : ℝ ↦ (cosh |t|) ^ (-s) * cosh (ν * |t|)) =
      fun t : ℝ ↦ (cosh t) ^ (-s) * cosh (ν * t) := funext fun t ↦ by
    rcases le_or_gt 0 t with ht | ht <;>
      [rw [abs_of_nonneg ht]; rw [abs_of_neg ht, cosh_neg, mul_neg, cosh_neg]]
  have hsum : (∫ t : ℝ, (cosh t) ^ (-s) * cosh (ν * t)) =
      ((∫ t : ℝ, (cosh t) ^ (-s) * exp (ν * t)) + ∫ t : ℝ, (cosh t) ^ (-s) * exp (-ν * t)) / 2 := by
    rw [← integral_add (integrable_cosh_rpow_neg_mul_exp ν h)
      (integrable_cosh_rpow_neg_mul_exp (-ν) (by rwa [abs_neg])), ← integral_div]
    exact integral_congr_ae (Eventually.of_forall fun t ↦ by
      dsimp only [Pi.add_apply]; rw [cosh_eq (ν * t)]; ring_nf)
  have h2s : (2 : ℝ) ^ (s - 1) = 2 * (2 : ℝ) ^ (s - 2) := by
    conv_lhs => rw [show s - 1 = 1 + (s - 2) by ring, rpow_add two_pos, rpow_one]
  rw [hcongr, hsum, integral_univ_cosh_rpow_neg_mul_exp ν h,
    integral_univ_cosh_rpow_neg_mul_exp (-ν) (by rwa [abs_neg]),
    show (s + -ν) / 2 = (s - ν) / 2 by ring, show (s - -ν) / 2 = (s + ν) / 2 by ring,
    ProbabilityTheory.beta_comm ((s - ν) / 2) ((s + ν) / 2), h2s] at habs
  linarith

private lemma integral_rpow_mul_exp_neg_mul_cosh (ν : ℝ) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    ∫ x in Ioi (0 : ℝ), x ^ (s - 1) * (exp (-x * cosh t) * cosh (ν * t)) =
      Gamma s * ((cosh t) ^ (-s) * cosh (ν * t)) := by
  have hgamma := integral_rpow_mul_exp_neg_mul_Ioi hs (cosh_pos t)
  rw [one_div, inv_rpow (cosh_pos t).le, ← rpow_neg (cosh_pos t).le] at hgamma
  have hcongr : (∫ x in Ioi (0 : ℝ), x ^ (s - 1) * (exp (-x * cosh t) * cosh (ν * t))) =
      (∫ x in Ioi (0 : ℝ), x ^ (s - 1) * exp (-(cosh t * x))) * cosh (ν * t) := by
    rw [← integral_mul_const]; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring_nf
  rw [hcongr, hgamma]; ring

private lemma integrable_mellin_besselK_prod (ν : ℝ) {s : ℝ} (h : |ν| < s) :
    Integrable (Function.uncurry fun x t : ℝ ↦ x ^ (s - 1) * (exp (-x * cosh t) * cosh (ν * t)))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hs : 0 < s := (abs_nonneg ν).trans_lt h
  rw [integrable_prod_iff' (Measurable.aestronglyMeasurable (by fun_prop))]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    have hgamma : IntegrableOn
        (fun x : ℝ ↦ (x ^ (s - 1) * exp (-cosh t * x ^ (1 : ℝ))) * cosh (ν * t)) (Ioi 0) :=
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := s - 1) (b := cosh t)
        (by linarith) one_pos (cosh_pos t)).mul_const (cosh (ν * t))
    exact hgamma.congr_fun (fun x _ ↦ by
      dsimp only [Function.uncurry_apply_pair]; rw [rpow_one]; ring_nf) measurableSet_Ioi
  · have hcoshint : IntegrableOn
        (fun t : ℝ ↦ Gamma s * ((cosh t) ^ (-s) * cosh (ν * t))) (Ioi 0) :=
      (integrableOn_cosh_rpow_neg_mul_cosh ν h).const_mul (Gamma s)
    refine hcoshint.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only [Function.uncurry_apply_pair]; rw [← integral_rpow_mul_exp_neg_mul_cosh ν hs t]
    exact setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦
      (norm_of_nonneg (by positivity)).symm

/-- Integrability of the Mellin integrand `x ↦ x^(s - 1) * K_ν(x)` on `(0, ∞)` for `|ν| < s`. -/
theorem integrableOn_rpow_mul_besselK {ν s : ℝ} (h : |ν| < s) :
    IntegrableOn (fun x : ℝ ↦ x ^ (s - 1) * besselK ν x) (Ioi 0) := by
  refine (integrable_mellin_besselK_prod ν h).integral_prod_left.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
  simp only [Function.uncurry_apply_pair, integral_const_mul, besselK_def]

/-- **Heine–Basset Mellin transform**: for `|ν| < s`,
`∫ x in Ioi 0, x^(s - 1) * K_ν(x) = 2^(s - 2) * Γ((s - ν) / 2) * Γ((s + ν) / 2)`. -/
theorem integral_rpow_mul_besselK {ν s : ℝ} (h : |ν| < s) :
    ∫ x in Ioi (0 : ℝ), x ^ (s - 1) * besselK ν x =
      (2 : ℝ) ^ (s - 2) * Gamma ((s - ν) / 2) * Gamma ((s + ν) / 2) := by
  have hs : 0 < s := (abs_nonneg ν).trans_lt h
  have hswap := integral_integral_swap (integrable_mellin_besselK_prod ν h)
  have hlhs : (∫ x in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ),
      x ^ (s - 1) * (exp (-x * cosh t) * cosh (ν * t))) =
      ∫ x in Ioi (0 : ℝ), x ^ (s - 1) * besselK ν x :=
    setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [integral_const_mul, besselK_def]
  have hrhs : (∫ t in Ioi (0 : ℝ), ∫ x in Ioi (0 : ℝ),
      x ^ (s - 1) * (exp (-x * cosh t) * cosh (ν * t))) =
      Gamma s * ∫ t in Ioi (0 : ℝ), (cosh t) ^ (-s) * cosh (ν * t) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦
      integral_rpow_mul_exp_neg_mul_cosh ν hs t
  rw [hlhs, hrhs, integral_Ioi_cosh_rpow_neg_mul_cosh ν h, ProbabilityTheory.beta,
    show (s + ν) / 2 + (s - ν) / 2 = s by ring] at hswap
  rw [hswap]; field_simp [(Gamma_pos_of_pos hs).ne']

/-- **Small-argument asymptotic of `K_ν`**: for `0 < ν`,
`x^ν * K_ν(x) → 2^(ν - 1) * Γ(ν)` as `x → 0⁺`. -/
theorem tendsto_rpow_mul_besselK_nhdsGT_zero {ν : ℝ} (hν : 0 < ν) :
    Tendsto (fun x : ℝ ↦ x ^ ν * besselK ν x) (𝓝[>] 0) (𝓝 ((2 : ℝ) ^ (ν - 1) * Gamma ν)) := by
  let F : ℝ → ℝ → ℝ := fun x w ↦ w ^ (ν - 1) * exp (-w - x ^ 2 / (4 * w))
  have hdom : Tendsto (fun x : ℝ ↦ ∫ w in Ioi (0 : ℝ), F x w) (𝓝[>] 0)
      (𝓝 (∫ w in Ioi (0 : ℝ), exp (-w) * w ^ (ν - 1))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun w ↦ exp (-w) * w ^ (ν - 1))
      (Eventually.of_forall fun _ ↦ Measurable.aestronglyMeasurable (by fun_prop)) ?_
      (GammaIntegral_convergent hν) ?_
    · refine Eventually.of_forall fun x ↦ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with w (hw : 0 < w)
      dsimp only [F]; rw [norm_eq_abs, abs_of_pos (by positivity), mul_comm (exp (-w))]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (by linarith [show 0 ≤ x ^ 2 / (4 * w) by positivity])) (by positivity)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with w _
      dsimp only [F]
      have hcont : Continuous fun x : ℝ ↦ w ^ (ν - 1) * exp (-w - x ^ 2 / (4 * w)) := by fun_prop
      have h0 : w ^ (ν - 1) * exp (-w - (0 : ℝ) ^ 2 / (4 * w)) = exp (-w) * w ^ (ν - 1) := by
        simp [mul_comm]
      exact h0 ▸ (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [← Gamma_eq_integral hν] at hdom
  refine (hdom.const_mul ((2 : ℝ) ^ (ν - 1))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  have hx2 : 0 < x / 2 := half_pos hx
  have hsub := integral_comp_mul_left_Ioi (F x) 0 hx2
  rw [mul_zero, smul_eq_mul] at hsub
  have hcongr : (∫ u in Ioi (0 : ℝ), F x (x / 2 * u)) =
      (x / 2) ^ (ν - 1) * ∫ u in Ioi (0 : ℝ), u ^ (ν - 1) * exp (-(x / 2) * (u + u⁻¹)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    dsimp only [F]; rw [mul_rpow hx2.le hu.le, mul_assoc]
    congr 2; congr 1; field_simp [hx.ne', hu.ne']; ring
  have hpow : (2 : ℝ) ^ (ν - 1) * ((x / 2) * (x / 2) ^ (ν - 1)) = x ^ ν * (1 / 2) := by
    have h1 : (x / 2) * (x / 2) ^ (ν - 1) = (x / 2) ^ ν := by
      conv_rhs => rw [show ν = 1 + (ν - 1) by ring, rpow_add hx2, rpow_one]
    have h2 : (2 : ℝ) ^ (ν - 1) = (2 : ℝ) ^ ν * (1 / 2) := by
      rw [show ν - 1 = ν + (-1) by ring, rpow_add two_pos, rpow_neg_one]; ring
    have h3 : (2 : ℝ) ^ ν * (x / 2) ^ ν = x ^ ν := by
      rw [← mul_rpow zero_le_two hx2.le, mul_div_cancel₀ _ two_ne_zero]
    rw [h1, h2]; linear_combination (1 / 2) * h3
  have hsub' : ∫ w in Ioi (0 : ℝ), F x w = (x / 2) * ((x / 2) ^ (ν - 1) *
      ∫ u in Ioi (0 : ℝ), u ^ (ν - 1) * exp (-(x / 2) * (u + u⁻¹))) := by
    rw [← hcongr, hsub, mul_inv_cancel_left₀ hx2.ne']
  rw [hsub', besselK_eq_basset_integral ν hx]
  linear_combination (∫ u in Ioi (0 : ℝ), u ^ (ν - 1) * exp (-(x / 2) * (u + u⁻¹))) * hpow

/-! ### Wronskian, Lommel cross-product, Macdonald connection, and half-integer Matérn formulas -/

private lemma hasDerivAt_besselK_eq_sub (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (besselK ν) (ν / x * besselK ν x - besselK (ν + 1) x) x :=
  (hasDerivAt_besselK ν hx).congr_deriv
    (by linear_combination (besselK_add_one_sub_besselK_sub_one ν hx) / 2)

private lemma hasDerivAt_besselK_eq_neg_sub (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (besselK ν) (-(ν / x * besselK ν x) - besselK (ν - 1) x) x :=
  (hasDerivAt_besselK ν hx).congr_deriv
    (by linear_combination -(besselK_add_one_sub_besselK_sub_one ν hx) / 2)

private lemma hasDerivAt_besselI_eq_sub (ν : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (besselI ν) (besselI (ν - 1) x - ν / x * besselI ν x) x :=
  (hasDerivAt_besselI_div ν hx).congr_deriv (by linear_combination -(besselI_sub_besselI ν hx) / 2)

private lemma eq_of_hasDerivAt_zero_Ioi_of_tendsto {f : ℝ → ℝ} {c x : ℝ}
    (hd : ∀ z : ℝ, 0 < z → HasDerivAt f 0 z) (hlim : Tendsto f (𝓝[>] 0) (𝓝 c)) (hx : 0 < x) :
    f x = c := by
  have hconst : ∀ y : ℝ, 0 < y → f y = f x := fun y hy ↦
    (isOpen_Ioi (a := (0 : ℝ))).is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun z hz ↦ (hd z hz).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ (hd z hz).deriv) (mem_Ioi.mpr hy) (mem_Ioi.mpr hx)
  exact tendsto_nhds_unique
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy ↦ (hconst y hy).symm))
    hlim

private lemma tendsto_rpow_mul_besselI_nhdsGT_zero (ν : ℝ) :
    Tendsto (fun y : ℝ ↦ y ^ (-ν) * besselI ν y) (𝓝[>] 0)
      (𝓝 ((2 : ℝ) ^ (-ν) * (Gamma (ν + 1))⁻¹)) := by
  refine ((tendsto_rpow_neg_mul_besselI_nhdsGT_zero ν).const_mul ((2 : ℝ) ^ (-ν))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  rw [← mul_assoc, ← mul_rpow zero_le_two (half_pos hy).le, mul_div_cancel₀ _ two_ne_zero]

private lemma tendsto_mul_rpow_nhdsGT_zero {f g : ℝ → ℝ} {a b μ : ℝ}
    (hf : Tendsto (fun y ↦ y ^ (-μ) * f y) (𝓝[>] 0) (𝓝 a))
    (hg : Tendsto (fun y ↦ y ^ (μ + 1) * g y) (𝓝[>] 0) (𝓝 b)) :
    Tendsto (fun y : ℝ ↦ y * f y * g y) (𝓝[>] 0) (𝓝 (a * b)) := by
  refine (hf.mul hg).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  have hypow : y ^ (-μ) * y ^ (μ + 1) = y := by
    rw [← rpow_add hy, show -μ + (μ + 1) = 1 by ring, rpow_one]
  linear_combination f y * g y * hypow

private lemma tendsto_mul_rpow_nhdsGT_zero_zero {f g : ℝ → ℝ} {a b μ : ℝ}
    (hf : Tendsto (fun y ↦ y ^ (-(μ + 1)) * f y) (𝓝[>] 0) (𝓝 a))
    (hg : Tendsto (fun y ↦ y ^ μ * g y) (𝓝[>] 0) (𝓝 b)) :
    Tendsto (fun y : ℝ ↦ y * f y * g y) (𝓝[>] 0) (𝓝 0) := by
  have h2 : Tendsto (fun y : ℝ ↦ (y ^ (-(μ + 1)) * f y) * (y ^ μ * g y) * y ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (hf.mul hg).mul
      (((by fun_prop : Continuous fun y : ℝ ↦ y ^ 2).tendsto 0).mono_left nhdsWithin_le_nhds)
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  have hypow : y ^ (-(μ + 1)) * (y ^ μ * y ^ 2) = y := by
    rw [← rpow_two, ← rpow_add hy, ← rpow_add hy, show -(μ + 1) + (μ + 2) = 1 by ring, rpow_one]
  linear_combination f y * g y * hypow

private lemma hasDerivAt_lommel_besselI_besselK (ν : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt
      (fun z : ℝ ↦ z * (besselI ν z * besselK (ν + 1) z + besselI (ν + 1) z * besselK ν z))
      0 y := by
  have hdI2 : HasDerivAt (besselI (ν + 1)) (besselI ν y - (ν + 1) / y * besselI (ν + 1) y) y := by
    simpa [add_sub_cancel_right] using hasDerivAt_besselI_eq_sub (ν + 1) hy.ne'
  have hdK2 : HasDerivAt (besselK (ν + 1))
      (-((ν + 1) / y * besselK (ν + 1) y) - besselK ν y) y := by
    simpa [add_sub_cancel_right] using hasDerivAt_besselK_eq_neg_sub (ν + 1) hy
  refine ((hasDerivAt_id' y).mul (((hasDerivAt_besselI ν hy.ne').mul hdK2).add
    (hdI2.mul (hasDerivAt_besselK_eq_sub ν hy)))).congr_deriv ?_
  simp only [Pi.add_apply, Pi.mul_apply]; field_simp [hy.ne']; ring

private lemma besselI_mul_besselK_add_one_add_of_pos {ν x : ℝ} (hν : 0 < ν) (hx : 0 < x) :
    besselI ν x * besselK (ν + 1) x + besselI (ν + 1) x * besselK ν x = 1 / x := by
  have hlim1 := tendsto_mul_rpow_nhdsGT_zero (tendsto_rpow_mul_besselI_nhdsGT_zero ν)
    (tendsto_rpow_mul_besselK_nhdsGT_zero (by linarith : 0 < ν + 1))
  have hv : (2 : ℝ) ^ (-ν) * (Gamma (ν + 1))⁻¹ * ((2 : ℝ) ^ (ν + 1 - 1) * Gamma (ν + 1)) = 1 := by
    have h2 : (2 : ℝ) ^ (-ν) * (2 : ℝ) ^ ν = 1 := by
      rw [← rpow_add two_pos, neg_add_cancel, rpow_zero]
    rw [add_sub_cancel_right]
    linear_combination (Gamma (ν + 1))⁻¹ * Gamma (ν + 1) * h2 +
      inv_mul_cancel₀ (Gamma_pos_of_pos (by linarith : 0 < ν + 1)).ne'
  rw [hv] at hlim1
  have hlim2 := tendsto_mul_rpow_nhdsGT_zero_zero (tendsto_rpow_mul_besselI_nhdsGT_zero (ν + 1))
    (tendsto_rpow_mul_besselK_nhdsGT_zero hν)
  have hLx := eq_of_hasDerivAt_zero_Ioi_of_tendsto
    (fun z hz ↦ hasDerivAt_lommel_besselI_besselK ν hz)
    (by simpa [mul_add, ← mul_assoc] using hlim1.add hlim2) hx
  rw [eq_div_iff hx.ne']; linarith

private lemma lommel_besselI_besselK_add_nat (μ : ℝ) {x : ℝ} (hx : 0 < x) (k : ℕ) :
    besselI μ x * besselK (μ + 1) x + besselI (μ + 1) x * besselK μ x =
      besselI (μ + k) x * besselK (μ + k + 1) x + besselI (μ + k + 1) x * besselK (μ + k) x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hI := besselI_sub_besselI (μ + k + 1) hx.ne'
    have hK := besselK_add_one_sub_besselK_sub_one (μ + k + 1) hx
    rw [add_sub_cancel_right] at hI hK
    have hstep : besselI (μ + k) x * besselK (μ + k + 1) x +
        besselI (μ + k + 1) x * besselK (μ + k) x =
        besselI (μ + k + 1) x * besselK (μ + k + 1 + 1) x +
          besselI (μ + k + 1 + 1) x * besselK (μ + k + 1) x := by
      linear_combination besselK (μ + k + 1) x * hI - besselI (μ + k + 1) x * hK
    rw [ih, hstep]; push_cast; ring_nf

/-- **Lommel cross-product identity**: for `ν : ℝ` and `0 < x`,
`I_ν(x) * K_{ν + 1}(x) + I_{ν + 1}(x) * K_ν(x) = 1 / x`. -/
theorem besselI_mul_besselK_add_one_add (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    besselI ν x * besselK (ν + 1) x + besselI (ν + 1) x * besselK ν x = 1 / x := by
  obtain ⟨k, hk⟩ := exists_nat_gt (-ν)
  rw [lommel_besselI_besselK_add_nat ν hx k]
  exact besselI_mul_besselK_add_one_add_of_pos (by linarith) hx

/-- **Wronskian of `I_ν` and `K_ν`**: for `ν : ℝ` and `0 < x`,
`I_ν(x) * K_ν'(x) - I_ν'(x) * K_ν(x) = -(1 / x)`. -/
theorem wronskian_besselI_besselK (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    besselI ν x * deriv (besselK ν) x - deriv (besselI ν) x * besselK ν x = -(1 / x) := by
  rw [deriv_besselK ν hx, deriv_besselI ν hx.ne']
  linear_combination -besselI_mul_besselK_add_one_add ν hx

private lemma hasDerivAt_lommel_besselI_neg (ν : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt
      (fun z : ℝ ↦ z * (besselI ν z * besselI (-ν - 1) z - besselI (ν + 1) z * besselI (-ν) z))
      0 y := by
  have hd2 : HasDerivAt (besselI (-ν - 1)) (besselI (-ν) y + (-ν - 1) / y * besselI (-ν - 1) y) y :=
    by simpa [sub_add_cancel] using hasDerivAt_besselI (-ν - 1) hy.ne'
  have hd3 : HasDerivAt (besselI (ν + 1)) (besselI ν y - (ν + 1) / y * besselI (ν + 1) y) y := by
    simpa [add_sub_cancel_right] using hasDerivAt_besselI_eq_sub (ν + 1) hy.ne'
  refine ((hasDerivAt_id' y).mul (((hasDerivAt_besselI ν hy.ne').mul hd2).sub
    (hd3.mul (hasDerivAt_besselI_eq_sub (-ν) hy.ne')))).congr_deriv ?_
  simp only [Pi.sub_apply, Pi.mul_apply]; field_simp [hy.ne']; ring

private lemma inv_Gamma_add_one_mul_inv_Gamma_neg (ν : ℝ) :
    (Gamma (ν + 1))⁻¹ * (Gamma (-ν))⁻¹ * 2 = -(2 * sin (π * ν) / π) := by
  have h := Gamma_mul_Gamma_one_sub (ν + 1)
  rw [show 1 - (ν + 1) = -ν by ring, show π * (ν + 1) = π * ν + π by ring, sin_add_pi] at h
  by_cases hsin : sin (π * ν) = 0
  · rw [hsin, mul_zero, zero_div, neg_zero]
    obtain ⟨n, hn⟩ := sin_eq_zero_iff.mp hsin
    have hν : ν = n := mul_left_cancel₀ pi_ne_zero (by linear_combination -hn)
    subst hν
    rcases le_or_gt 0 n with hn0 | hn0
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn0; simp [Gamma_neg_nat_eq_zero]
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, n = -((m + 1 : ℕ) : ℤ) := ⟨(-n - 1).toNat, by omega⟩
      rw [hm, show (((-((m + 1 : ℕ) : ℤ) : ℤ) : ℝ) + 1) = -(m : ℝ) by push_cast; ring,
        Gamma_neg_nat_eq_zero, inv_zero, zero_mul, zero_mul]
  · rw [← mul_inv, h]; field_simp [pi_ne_zero]

private lemma besselI_mul_besselI_neg_sub_one_sub (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    besselI ν x * besselI (-ν - 1) x - besselI (ν + 1) x * besselI (-ν) x =
      -(2 * sin (π * ν) / (π * x)) := by
  have hI1 : Tendsto (fun y ↦ y ^ (ν + 1) * besselI (-ν - 1) y) (𝓝[>] 0)
      (𝓝 ((2 : ℝ) ^ (-(-ν - 1)) * (Gamma (-ν - 1 + 1))⁻¹)) := by
    simpa [show -(-ν - 1) = ν + 1 by ring] using tendsto_rpow_mul_besselI_nhdsGT_zero (-ν - 1)
  have hlim1 := tendsto_mul_rpow_nhdsGT_zero (tendsto_rpow_mul_besselI_nhdsGT_zero ν) hI1
  have h2pow : (2 : ℝ) ^ (-ν) * (2 : ℝ) ^ (-(-ν - 1)) = 2 := by
    rw [← rpow_add two_pos, show -ν + -(-ν - 1) = 1 by ring, rpow_one]
  have hv : (2 : ℝ) ^ (-ν) * (Gamma (ν + 1))⁻¹ *
      ((2 : ℝ) ^ (-(-ν - 1)) * (Gamma (-ν - 1 + 1))⁻¹) = -(2 * sin (π * ν) / π) := by
    rw [sub_add_cancel, ← inv_Gamma_add_one_mul_inv_Gamma_neg ν]
    linear_combination (Gamma (ν + 1))⁻¹ * (Gamma (-ν))⁻¹ * h2pow
  rw [hv] at hlim1
  have hI2 : Tendsto (fun y ↦ y ^ ν * besselI (-ν) y) (𝓝[>] 0)
      (𝓝 ((2 : ℝ) ^ (-(-ν)) * (Gamma (-ν + 1))⁻¹)) := by
    simpa using tendsto_rpow_mul_besselI_nhdsGT_zero (-ν)
  have hlim2 := tendsto_mul_rpow_nhdsGT_zero_zero (tendsto_rpow_mul_besselI_nhdsGT_zero (ν + 1)) hI2
  have hMx := eq_of_hasDerivAt_zero_Ioi_of_tendsto (fun z hz ↦ hasDerivAt_lommel_besselI_neg ν hz)
    (by simpa [mul_sub, ← mul_assoc] using hlim1.sub hlim2) hx
  field_simp [hx.ne', pi_ne_zero] at hMx ⊢; linarith

/-- **Macdonald connection formula (unconditional product form)**: for `ν : ℝ` and `0 < x`,
`2 * sin (π * ν) * K_ν(x) = π * (I_{-ν}(x) - I_ν(x))`. -/
theorem two_mul_sin_pi_mul_besselK (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    2 * sin (π * ν) * besselK ν x = π * (besselI (-ν) x - besselI ν x) := by
  have hM := besselI_mul_besselI_neg_sub_one_sub ν hx
  have hW1 := wronskian_besselI_besselK ν hx
  have hW2 := wronskian_besselI_besselK (-ν) hx
  rw [show besselK (-ν) = besselK ν from funext (besselK_neg_left ν)] at hW2
  have hWI : besselI ν x * deriv (besselI (-ν)) x - deriv (besselI ν) x * besselI (-ν) x =
      -(2 * sin (π * ν) / (π * x)) := by
    rw [deriv_besselI ν hx.ne', (hasDerivAt_besselI_eq_sub (-ν) hx.ne').deriv]
    linear_combination hM
  have hWI' : π * x * (besselI ν x * deriv (besselI (-ν)) x -
      deriv (besselI ν) x * besselI (-ν) x) = -2 * sin (π * ν) := by
    rw [hWI]; field_simp [hx.ne', pi_ne_zero]
  have hW1' : x * (besselI ν x * deriv (besselK ν) x - deriv (besselI ν) x * besselK ν x) = -1 := by
    rw [hW1]; field_simp [hx.ne']
  have hW2' :
      x * (besselI (-ν) x * deriv (besselK ν) x - deriv (besselI (-ν)) x * besselK ν x) = -1 := by
    rw [hW2]; field_simp [hx.ne']
  linear_combination besselK ν x * hWI' - π * besselI (-ν) x * hW1' + π * besselI ν x * hW2'

/-- **Macdonald connection formula (quotient form)**: for `ν : ℝ` with `sin (π * ν) ≠ 0` and
`0 < x`, `K_ν(x) = π / (2 * sin (π * ν)) * (I_{-ν}(x) - I_ν(x))`. -/
theorem besselK_eq_pi_div_two_mul_sin {ν x : ℝ} (hsin : sin (π * ν) ≠ 0) (hx : 0 < x) :
    besselK ν x = π / (2 * sin (π * ν)) * (besselI (-ν) x - besselI ν x) := by
  have h := two_mul_sin_pi_mul_besselK ν hx; field_simp [hsin]; linarith

/-- Half-integer closed form `I_{-1/2}(x) = √(2 / (π * x)) * cosh x` for `0 < x`. -/
theorem besselI_neg_one_half {x : ℝ} (hx : 0 < x) :
    besselI (-1 / 2) x = sqrt (2 / (π * x)) * cosh x := by
  have hx2 : 0 < x / 2 := half_pos hx
  refine (hasSum_besselI (-1 / 2) x).unique
    (((hasSum_cosh x).mul_left (sqrt (2 / (π * x)))).congr_fun fun j ↦ ?_)
  have hpow : (x / 2) ^ (2 * (j : ℝ) + -1 / 2) = sqrt (2 / x) * (x ^ (2 * j) / 4 ^ j) := by
    have hbase : (x / 2) ^ (-1 / 2 : ℝ) = sqrt (2 / x) := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, rpow_neg hx2.le, ← sqrt_eq_rpow,
        ← sqrt_inv, inv_div]
    rw [show 2 * (j : ℝ) + -1 / 2 = (-1 / 2 : ℝ) + ((2 * j : ℕ) : ℝ) by push_cast; ring,
      rpow_add hx2, rpow_natCast, hbase, div_pow, pow_mul 2, show (2 : ℝ) ^ 2 = 4 by norm_num]
  have hsqrt : sqrt (2 / (π * x)) = sqrt (2 / x) / sqrt π := by
    rw [show 2 / (π * x) = (2 / x) / π by ring, sqrt_div (by positivity)]
  rw [hpow, show (j : ℝ) + -1 / 2 + 1 = (j : ℝ) + 1 / 2 by ring, hsqrt,
    Gamma_nat_add_half_eq_factorial j]
  field_simp [(sqrt_pos.mpr pi_pos).ne', show (j.factorial : ℝ) ≠ 0 by positivity,
    show (4 : ℝ) ^ j ≠ 0 by positivity, show ((2 * j).factorial : ℝ) ≠ 0 by positivity]

/-- Half-integer closed form `I_{1/2}(x) = √(2 / (π * x)) * sinh x` for `0 < x`. -/
theorem besselI_one_half {x : ℝ} (hx : 0 < x) :
    besselI (1 / 2) x = sqrt (2 / (π * x)) * sinh x := by
  have hd1 : HasDerivAt (fun y : ℝ ↦ (y / 2) ^ (1 / 2 : ℝ) * besselI (-1 / 2) y)
      ((x / 2) ^ (1 / 2 : ℝ) * besselI (1 / 2) x) x := by
    simpa [show -(-1 / 2 : ℝ) = 1 / 2 by ring, show (-1 / 2 : ℝ) + 1 = 1 / 2 by ring] using
      hasDerivAt_rpow_neg_mul_besselI (-1 / 2) hx.ne'
  have hev : (fun y : ℝ ↦ (sqrt π)⁻¹ * cosh y) =ᶠ[𝓝 x]
      fun y : ℝ ↦ (y / 2) ^ (1 / 2 : ℝ) * besselI (-1 / 2) y := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    rw [besselI_neg_one_half hy, ← sqrt_eq_rpow, ← mul_assoc,
      ← sqrt_mul (by positivity : 0 ≤ y / 2),
      show y / 2 * (2 / (π * y)) = π⁻¹ by field_simp [hy.ne'], sqrt_inv]
  have heq := (((hasDerivAt_cosh x).const_mul (sqrt π)⁻¹).congr_of_eventuallyEq hev.symm).unique hd1
  rw [← sqrt_eq_rpow] at heq
  refine mul_left_cancel₀ (sqrt_pos.mpr (half_pos hx)).ne' ?_
  have hrhs : sqrt (x / 2) * (sqrt (2 / (π * x)) * sinh x) = (sqrt π)⁻¹ * sinh x := by
    rw [← mul_assoc, ← sqrt_mul (by positivity : 0 ≤ x / 2),
      show x / 2 * (2 / (π * x)) = π⁻¹ by field_simp [hx.ne'], sqrt_inv]
  linarith

/-- Half-integer Matérn closed form `K_{1/2}(x) = √(π / (2 * x)) * exp (-x)` for `0 < x`. -/
theorem besselK_one_half {x : ℝ} (hx : 0 < x) :
    besselK (1 / 2) x = sqrt (π / (2 * x)) * exp (-x) := by
  have h := two_mul_sin_pi_mul_besselK (1 / 2) hx
  rw [show π * (1 / 2 : ℝ) = π / 2 by ring, sin_pi_div_two, mul_one,
    show -(1 / 2 : ℝ) = -1 / 2 by ring, besselI_neg_one_half hx, besselI_one_half hx,
    ← mul_sub, cosh_sub_sinh] at h
  have hsqrt : π * sqrt (2 / (π * x)) = 2 * sqrt (π / (2 * x)) :=
    (sq_eq_sq₀ (by positivity) (by positivity)).mp (by
      rw [mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
      field_simp [pi_ne_zero, hx.ne'])
  linarith [h, congrArg (· * exp (-x)) hsqrt]

/-- Half-integer Matérn closed form `K_{3/2}(x) = √(π / (2 * x)) * exp (-x) * (1 + 1 / x)` for
`0 < x`. -/
theorem besselK_three_halves {x : ℝ} (hx : 0 < x) :
    besselK (3 / 2) x = sqrt (π / (2 * x)) * exp (-x) * (1 + 1 / x) := by
  have hrec := besselK_add_one_sub_besselK_sub_one (1 / 2) hx
  rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by ring, show (1 / 2 : ℝ) - 1 = -(1 / 2) by ring,
    besselK_neg_left, show 2 * (1 / 2 : ℝ) = 1 by ring, besselK_one_half hx] at hrec
  linarith

end Real

end
