module

public import PaperLib.Probability.Gaussian.Extreme.GaussianWalkMGF

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Siegmund Square-Root Boundary-Layer Asymptotics for Drifted Gaussian Walks

Proves Siegmund's $\sqrt{\delta}$ small-step boundary-layer asymptotics for the log-MGF and MGF
of the all-time supremum of negatively drifted unit-variance Gaussian random walks in terms of
$\zeta(1 / 2)$, under standard Lean axioms.

## Main declarations

- `PaperLib.ProbabilityTheory.tendsto_gaussianWalkLogMGF_sub_div_sqrt`:
  $(\mathrm{gaussianWalkLogMGF}(\theta, \mu, \delta) -
    \log\frac{2\mu}{2\mu - \theta}) / \sqrt{\delta} \to
    -\theta\,(\mathrm{siegmundZetaConst} / \sqrt{2})$ as $\delta \to 0^+$.
- `PaperLib.ProbabilityTheory.tendsto_gaussianWalkMGF_sub_div_sqrt`:
  $\frac{\frac{2\mu}{2\mu - \theta} - \mathrm{gaussianWalkMGF}(\theta, \mu, \delta)}{\sqrt{\delta}}
  \to \theta\,\frac{\mathrm{siegmundZetaConst}}{\sqrt{2}}\,\frac{2\mu}{2\mu - \theta}$ as
  $\delta \to 0^+$.

## References

- D. Siegmund (1979), "Corrected diffusion approximations in certain random walk problems",
  *Advances in Applied Probability*, DOI `10.1017/s0001867800032997`.
- A. J. E. M. Janssen and J. S. H. van Leeuwaarden (2007), "On Lerch's transcendent and the
  Gaussian random walk", *The Annals of Applied Probability*, DOI `10.1214/105051606000000781`.
- M. R. Leadbetter, G. Lindgren, and H. Rootzén (1983),
  *Extremes and Related Properties of Random Sequences and Processes*, Springer-Verlag,
  DOI `10.1007/978-1-4612-5449-2`.
- W. Feller (1968), *An Introduction to Probability Theory and Its Applications, Vol. 1*,
  John Wiley & Sons.
* Krzysztof Bisewski, Grigori Jasnovidov, *On the speed of convergence of Piterbarg constants*,
  arXiv:2209.13972 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace PaperLib.ProbabilityTheory

section SiegmundAsymptotics

private lemma rpow_neg_half_eq_one_div_sqrt'' {x : ℝ} (hx : 0 ≤ x) :
    x ^ (-(1 / 2 : ℝ)) = 1 / √x := by rw [Real.rpow_neg hx, ← Real.sqrt_eq_rpow, one_div]

private lemma gaussianPDFReal_zero_one_eq'' (u : ℝ) :
    gaussianPDFReal 0 1 u = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2) := by
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero, show (2 : ℝ) * 1 = 2 by norm_num]

private lemma integrableOn_rpow_neg_half_mul_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * Real.exp (-c * t)) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
  constructor
  · have hrpow : IntegrableOn (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2)))
    refine Integrable.mono' hrpow
      (ContinuousOn.aestronglyMeasurable (by
        refine ContinuousOn.mul ?_ (Continuous.continuousOn (by fun_prop))
        exact ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl ht.1.ne')
        measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.exp_nonneg _))]
    exact mul_le_of_le_one_right (Real.rpow_nonneg ht.1.le _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) ht.1.le))
  · refine Integrable.mono'
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).mono_set (Ioi_subset_Ioi zero_le_one))
      (ContinuousOn.aestronglyMeasurable (by
        refine ContinuousOn.mul ?_ (Continuous.continuousOn (by fun_prop))
        exact ContinuousOn.rpow_const continuousOn_id fun t (ht : 1 < t) ↦
          Or.inl (zero_lt_one.trans ht).ne')
        measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (zero_lt_one.trans ht).le _)
        (Real.exp_nonneg _))]
    exact mul_le_of_le_one_left (Real.exp_nonneg _)
      (Real.rpow_le_one_of_one_le_of_nonpos ht.le (by norm_num))

private lemma integral_exp_neg_mul_rpow_neg_half'' {δ : ℝ} (hδ : 0 < δ) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-δ * x) * x ^ (-(1 / 2 : ℝ)) = √(Real.pi / δ) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 / 2) one_half_pos hδ
  have hcongr : ∫ x in Ioi (0 : ℝ), Real.exp (-δ * x) * x ^ (-(1 / 2 : ℝ)) =
      ∫ x in Ioi (0 : ℝ), x ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(δ * x)) :=
    setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, neg_mul, mul_comm]
  rw [hcongr, h, Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_mul (by positivity), one_div_mul_eq_div]

private lemma hasSum_intervalIntegral_of_nonneg'' {f : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hf_nn : ∀ x > 0, 0 ≤ f x) (hf_int : IntegrableOn f (Ioi 0)) :
    HasSum (fun n : ℕ ↦ ∫ x in ((n : ℝ) * δ)..(((n : ℝ) + 1) * δ), f x)
      (∫ x in Ioi (0 : ℝ), f x) := by
  have hterm_nn : ∀ n : ℕ, 0 ≤ ∫ x in ((n : ℝ) * δ)..(((n : ℝ) + 1) * δ), f x := fun n ↦ by
    rw [intervalIntegral.integral_of_le (by nlinarith)]
    exact setIntegral_nonneg measurableSet_Ioc fun x hx ↦
      hf_nn x (lt_of_le_of_lt (by positivity) hx.1)
  have hint_ivl : ∀ a b : ℝ, 0 ≤ a → a ≤ b → IntervalIntegrable f volume a b :=
    fun a b ha hab ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      (hf_int.mono_set fun x hx ↦ lt_of_le_of_lt ha hx.1)
  have hsum_adj : ∀ N : ℕ,
      (∑ n ∈ Finset.range N, ∫ x in ((n : ℝ) * δ)..(((n : ℝ) + 1) * δ), f x) =
        ∫ x in (0 : ℝ)..((N : ℝ) * δ), f x := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_add, Nat.cast_one,
        intervalIntegral.integral_add_adjacent_intervals
          (hint_ivl 0 ((N : ℝ) * δ) le_rfl (by positivity))
          (hint_ivl ((N : ℝ) * δ) (((N : ℝ) + 1) * δ) (by positivity) (by nlinarith))]
  rw [hasSum_iff_tendsto_nat_of_nonneg hterm_nn]; simp_rw [hsum_adj]
  exact intervalIntegral_tendsto_integral_Ioi 0 hf_int
    (tendsto_natCast_atTop_atTop.atTop_mul_const hδ)

private lemma hasDerivAt_gaussianQ_sqrt'' {κ x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ gaussianQ (κ * √t))
      (-(κ / (2 * √(2 * Real.pi))) * x ^ (-(1 / 2 : ℝ)) * Real.exp (-κ ^ 2 * x / 2)) x := by
  refine ((hasDerivAt_gaussianQ (κ * √x)).comp x
    ((Real.hasDerivAt_sqrt hx.ne').const_mul κ)).congr_deriv ?_
  rw [gaussianPDFReal_zero_one_eq'', rpow_neg_half_eq_one_div_sqrt'' hx.le,
    show -(κ * √x) ^ 2 / 2 = -κ ^ 2 * x / 2 by
      rw [mul_pow, Real.sq_sqrt hx.le]; ring]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr hx).ne',
    (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi)).ne']

private lemma abs_exp_mul_sub_one_le'' {a t : ℝ} (ht_pos : 0 ≤ t) (ht_le : t ≤ 1) :
    |Real.exp (a * t) - 1| ≤ |a| * t * Real.exp |a| := by
  have hderiv : ∀ u : ℝ, HasDerivAt (fun v : ℝ ↦ Real.exp (a * v)) (Real.exp (a * u) * a) u :=
    fun u ↦ by simpa using ((hasDerivAt_id' u).const_mul a).exp
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (fun u _ ↦ (hderiv u).differentiableAt)
    (fun u hu ↦ by
      rw [(hderiv u).deriv, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
      have hle : a * u ≤ |a| := by
        calc a * u ≤ |a * u| := le_abs_self _
          _ = |a| * |u| := abs_mul a u
          _ ≤ |a| * 1 := by gcongr; rw [abs_le]; constructor <;> linarith [hu.1, hu.2]
          _ = |a| := mul_one _
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hle) (abs_nonneg _))
    (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) ⟨ht_pos, ht_le⟩
  simp only [Real.norm_eq_abs, mul_zero, Real.exp_zero, sub_zero, abs_of_nonneg ht_pos] at hmvt
  exact hmvt.trans_eq (by ring)

private lemma gaussianWalkTerm_decay_rate_pos'' {θ μ : ℝ} (hμ : 0 < μ) (hθ : θ < 2 * μ) :
    0 < min (μ ^ 2 / 2) (if 0 < θ then θ * (μ - θ / 2) else μ ^ 2 / 2) := by
  refine lt_min (by positivity) ?_; split_ifs with hθ_pos
  · exact mul_pos hθ_pos (by linarith)
  · positivity

private lemma abs_gaussianWalkTerm_le_exp'' {θ μ t : ℝ} (hμ : 0 < μ) (ht : 0 < t)
    (hθ : θ < 2 * μ) :
    let α : ℝ := min (μ ^ 2 / 2) (if 0 < θ then θ * (μ - θ / 2) else μ ^ 2 / 2)
    |gaussianWalkTerm θ μ t| ≤ (3 / 2) * Real.exp (-α * t) := by
  intro α
  have hQ2_ub : gaussianQ (μ * √t) ≤ (1 / 2) * Real.exp (-μ ^ 2 * t / 2) := by
    have hch := gaussianQ_le_half_mul_exp_neg_sq_div_two (x := μ * √t) (by positivity)
    rwa [show -(μ * √t) ^ 2 / 2 = -μ ^ 2 * t / 2 by
      rw [mul_pow, Real.sq_sqrt ht.le]; ring] at hch
  have hterm1 : Real.exp (-θ * (μ - θ / 2) * t) * gaussianQ ((μ - θ) * √t) ≤
      Real.exp (-α * t) := by
    rcases le_or_gt θ μ with hle | hgt
    · have hch := gaussianQ_le_half_mul_exp_neg_sq_div_two (x := (μ - θ) * √t) (by positivity)
      rw [show -((μ - θ) * √t) ^ 2 / 2 = -(μ - θ) ^ 2 * t / 2 by
        rw [mul_pow, Real.sq_sqrt ht.le]; ring] at hch
      calc Real.exp (-θ * (μ - θ / 2) * t) * gaussianQ ((μ - θ) * √t)
          ≤ Real.exp (-θ * (μ - θ / 2) * t) * Real.exp (-(μ - θ) ^ 2 * t / 2) :=
            mul_le_mul_of_nonneg_left
              (hch.trans (by linarith [Real.exp_pos (-(μ - θ) ^ 2 * t / 2)]))
              (Real.exp_nonneg _)
        _ = Real.exp (-(μ ^ 2 / 2) * t) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-α * t) := Real.exp_le_exp.mpr (by
            nlinarith [min_le_left (μ ^ 2 / 2)
              (if 0 < θ then θ * (μ - θ / 2) else μ ^ 2 / 2)])
    · have hθ_pos : 0 < θ := by linarith
      calc Real.exp (-θ * (μ - θ / 2) * t) * gaussianQ ((μ - θ) * √t)
          ≤ Real.exp (-(θ * (μ - θ / 2)) * t) := by
            rw [show -θ * (μ - θ / 2) * t = -(θ * (μ - θ / 2)) * t by ring]
            exact mul_le_of_le_one_right (Real.exp_nonneg _) (gaussianQ_lt_one _).le
        _ ≤ Real.exp (-α * t) := Real.exp_le_exp.mpr (by
            dsimp only [α]; rw [ite_eq_left hθ_pos]
            nlinarith [min_le_right (μ ^ 2 / 2) (θ * (μ - θ / 2))])
  have hterm2 : gaussianQ (μ * √t) ≤ (1 / 2) * Real.exp (-α * t) :=
    hQ2_ub.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      nlinarith [min_le_left (μ ^ 2 / 2)
        (if 0 < θ then θ * (μ - θ / 2) else μ ^ 2 / 2)])) (by norm_num))
  rw [gaussianWalkTerm_of_pos ht, abs_le]
  have h1 := mul_nonneg (Real.exp_nonneg (-θ * (μ - θ / 2) * t))
    (gaussianQ_nonneg ((μ - θ) * √t))
  have h2 := gaussianQ_nonneg (μ * √t)
  constructor <;> linarith

private lemma integrableOn_gaussianWalkTerm_div_sub_kernel {θ μ : ℝ} (hμ : 0 < μ)
    (hθ : θ < 2 * μ) :
    IntegrableOn (fun t : ℝ ↦
      gaussianWalkTerm θ μ t / t -
        (θ / √(2 * Real.pi)) * Real.exp (-t) * t ^ (-(1 / 2 : ℝ)))
      (Ioi 0) := by
  have hbase : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t ^ (-(1 / 2 : ℝ))) (Ioi 0) :=
    (integrableOn_rpow_neg_half_mul_exp_neg_mul_Ioi one_pos).congr_fun
      (fun _ _ ↦ by dsimp only; rw [neg_one_mul, mul_comm]) measurableSet_Ioi
  exact (integrableOn_gaussianWalkTerm_div hμ hθ).sub
    ((hbase.const_mul (θ / √(2 * Real.pi))).congr (ae_of_all _ fun _ ↦ by ring))

private lemma abs_gaussianQ_sqrt_sub_linear_le {t x : ℝ} (ht : 0 < t) :
    |gaussianQ (x * √t) - (1 / 2 - x / √(2 * Real.pi) * √t)| ≤
      |x| ^ 3 * (t * √t) / (2 * √(2 * Real.pi)) := by
  let ψ : ℝ → ℝ := fun u ↦ gaussianQ (u * √t) - (1 / 2 - u / √(2 * Real.pi) * √t)
  have hψ0 : ψ 0 = 0 := by simp [ψ, gaussianQ_zero]
  have hψ_deriv : ∀ u : ℝ, HasDerivAt ψ
      (-(√t / √(2 * Real.pi)) * (Real.exp (-u ^ 2 * t / 2) - 1)) u := fun u ↦ by
    have hQ := (hasDerivAt_gaussianQ (u * √t)).comp u ((hasDerivAt_id' u).mul_const √t)
    have hlin : HasDerivAt (fun v : ℝ ↦ 1 / 2 - v / √(2 * Real.pi) * √t)
        (-(√t / √(2 * Real.pi))) u := by
      convert (((hasDerivAt_id' u).div_const √(2 * Real.pi)).mul_const √t).const_sub
        (1 / 2 : ℝ) using 1
      ring
    refine (hQ.sub hlin).congr_deriv ?_
    rw [gaussianPDFReal_zero_one_eq'',
      show -(u * √t) ^ 2 / 2 = -u ^ 2 * t / 2 by
        rw [mul_pow, Real.sq_sqrt ht.le]; ring]
    field_simp [(Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi)).ne']
    ring
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := ψ)
    (fun u _ ↦ (hψ_deriv u).differentiableAt)
    (fun u hu ↦ by
      rw [(hψ_deriv u).deriv, Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
      have hexp_b : |Real.exp (-u ^ 2 * t / 2) - 1| ≤ u ^ 2 * t / 2 := by
        have hle : Real.exp (-u ^ 2 * t / 2) ≤ 1 := Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (sq_nonneg _)) ht.le) (by norm_num))
        have hge : 1 - u ^ 2 * t / 2 ≤ Real.exp (-u ^ 2 * t / 2) := by
          have := Real.add_one_le_exp (-u ^ 2 * t / 2); linarith
        rw [abs_of_nonpos (sub_nonpos.mpr hle)]; linarith
      have hu2 : u ^ 2 ≤ x ^ 2 := by
        have hle_abs : |u| ≤ |x| := by
          rw [mem_uIcc] at hu
          rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le] <;> constructor <;>
            linarith [neg_abs_le x, le_abs_self x]
        nlinarith [sq_abs u, sq_abs x, abs_nonneg u, abs_nonneg x]
      calc √t / √(2 * Real.pi) * |Real.exp (-u ^ 2 * t / 2) - 1|
          ≤ √t / √(2 * Real.pi) * (u ^ 2 * t / 2) := by gcongr
        _ ≤ √t / √(2 * Real.pi) * (x ^ 2 * t / 2) := by gcongr
        _ = x ^ 2 * (t * √t) / (2 * √(2 * Real.pi)) := by ring)
    (convex_uIcc 0 x) left_mem_uIcc right_mem_uIcc
  rw [hψ0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at hmvt
  refine hmvt.trans_eq ?_; rw [← sq_abs x]; ring

private lemma abs_gaussianWalkTerm_div_sub_kernel_le_const {θ μ : ℝ} (hμ : 0 < μ)
    (hθ : θ < 2 * μ) :
    ∃ C : ℝ, ∀ t ∈ Ioi (0 : ℝ),
      |gaussianWalkTerm θ μ t / t -
        (θ / √(2 * Real.pi)) * Real.exp (-t) * t ^ (-(1 / 2 : ℝ))| ≤ C := by
  let α : ℝ := min (μ ^ 2 / 2) (if 0 < θ then θ * (μ - θ / 2) else μ ^ 2 / 2)
  have hα : 0 < α := gaussianWalkTerm_decay_rate_pos'' hμ hθ
  let C₁ : ℝ := |θ * (μ - θ / 2)| * Real.exp (|θ * (μ - θ / 2)|) +
    (|μ - θ| ^ 3 + |μ| ^ 3) / (2 * √(2 * Real.pi)) + |θ| / √(2 * Real.pi)
  let C₂ : ℝ := 3 / 2 + |θ| / √(2 * Real.pi)
  refine ⟨max C₁ C₂, fun t (ht : 0 < t) ↦ ?_⟩
  rcases le_or_gt t 1 with ht1 | ht1
  · refine le_trans ?_ (le_max_left C₁ C₂)
    rw [gaussianWalkTerm_of_pos ht]
    have hsqrt_t : √t / t = t ^ (-(1 / 2 : ℝ)) := by
      rw [rpow_neg_half_eq_one_div_sqrt'' ht.le, div_eq_div_iff ht.ne'
        (Real.sqrt_pos.mpr ht).ne', one_mul, Real.mul_self_sqrt ht.le]
    have hsplit : (Real.exp (-θ * (μ - θ / 2) * t) * gaussianQ ((μ - θ) * √t) -
        gaussianQ (μ * √t)) / t -
        (θ / √(2 * Real.pi)) * Real.exp (-t) * t ^ (-(1 / 2 : ℝ)) =
        (Real.exp (-θ * (μ - θ / 2) * t) - 1) * gaussianQ ((μ - θ) * √t) / t +
        ((gaussianQ ((μ - θ) * √t) - gaussianQ (μ * √t) -
          (θ / √(2 * Real.pi)) * √t) / t) +
        (θ / √(2 * Real.pi)) * (1 - Real.exp (-t)) * t ^ (-(1 / 2 : ℝ)) := by
      rw [← hsqrt_t]; ring
    rw [hsplit]
    have h1 : |(Real.exp (-θ * (μ - θ / 2) * t) - 1) * gaussianQ ((μ - θ) * √t) / t| ≤
        |θ * (μ - θ / 2)| * Real.exp (|θ * (μ - θ / 2)|) := by
      have hmvt := abs_exp_mul_sub_one_le'' (a := -(θ * (μ - θ / 2))) ht.le ht1
      rw [abs_neg, show -(θ * (μ - θ / 2)) * t = -θ * (μ - θ / 2) * t by ring] at hmvt
      rw [abs_div, abs_mul, abs_of_pos ht, abs_of_nonneg (gaussianQ_nonneg _)]
      have hnum : |Real.exp (-θ * (μ - θ / 2) * t) - 1| * gaussianQ ((μ - θ) * √t) ≤
          |θ * (μ - θ / 2)| * t * Real.exp |θ * (μ - θ / 2)| :=
        (mul_le_of_le_one_right (abs_nonneg _) (gaussianQ_lt_one _).le).trans hmvt
      exact (div_le_div_of_nonneg_right hnum ht.le).trans_eq (by field_simp [ht.ne'])
    have h2 : |(gaussianQ ((μ - θ) * √t) - gaussianQ (μ * √t) -
        (θ / √(2 * Real.pi)) * √t) / t| ≤
        (|μ - θ| ^ 3 + |μ| ^ 3) / (2 * √(2 * Real.pi)) := by
      let a := μ - θ; let b := μ
      have hid : gaussianQ (a * √t) - gaussianQ (b * √t) - (θ / √(2 * Real.pi)) * √t =
          (gaussianQ (a * √t) - (1 / 2 - a / √(2 * Real.pi) * √t)) -
            (gaussianQ (b * √t) - (1 / 2 - b / √(2 * Real.pi) * √t)) := by
        dsimp [a, b]; ring
      rw [hid, abs_div, abs_of_pos ht]
      calc |gaussianQ (a * √t) - (1 / 2 - a / √(2 * Real.pi) * √t) -
            (gaussianQ (b * √t) - (1 / 2 - b / √(2 * Real.pi) * √t))| / t
          ≤ (|gaussianQ (a * √t) - (1 / 2 - a / √(2 * Real.pi) * √t)| +
              |gaussianQ (b * √t) - (1 / 2 - b / √(2 * Real.pi) * √t)|) / t := by
            gcongr; exact abs_sub _ _
        _ ≤ (|a| ^ 3 * (t * √t) / (2 * √(2 * Real.pi)) +
              |b| ^ 3 * (t * √t) / (2 * √(2 * Real.pi))) / t := by
            gcongr
            · exact abs_gaussianQ_sqrt_sub_linear_le ht
            · exact abs_gaussianQ_sqrt_sub_linear_le ht
        _ = ((|a| ^ 3 + |b| ^ 3) / (2 * √(2 * Real.pi))) * √t := by field_simp [ht.ne']
        _ ≤ ((|a| ^ 3 + |b| ^ 3) / (2 * √(2 * Real.pi))) * 1 := by
            gcongr; exact Real.sqrt_le_one.mpr ht1
        _ = (|a| ^ 3 + |b| ^ 3) / (2 * √(2 * Real.pi)) := mul_one _
    have h3 : |(θ / √(2 * Real.pi)) * (1 - Real.exp (-t)) * t ^ (-(1 / 2 : ℝ))| ≤
        |θ| / √(2 * Real.pi) := by
      have h1exp : 0 ≤ 1 - Real.exp (-t) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
      have h1exp_le : 1 - Real.exp (-t) ≤ t := by linarith [Real.add_one_le_exp (-t)]
      rw [abs_mul, abs_mul, abs_div,
        abs_of_pos (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi)),
        abs_of_nonneg h1exp, abs_of_nonneg (Real.rpow_nonneg ht.le _), ← hsqrt_t]
      calc |θ| / √(2 * Real.pi) * (1 - Real.exp (-t)) * (√t / t)
          ≤ |θ| / √(2 * Real.pi) * t * (√t / t) := by gcongr
        _ = |θ| / √(2 * Real.pi) * √t := by field_simp [ht.ne']
        _ ≤ |θ| / √(2 * Real.pi) * 1 := by gcongr; exact Real.sqrt_le_one.mpr ht1
        _ = |θ| / √(2 * Real.pi) := mul_one _
    calc |(Real.exp (-θ * (μ - θ / 2) * t) - 1) * gaussianQ ((μ - θ) * √t) / t +
          ((gaussianQ ((μ - θ) * √t) - gaussianQ (μ * √t) -
            (θ / √(2 * Real.pi)) * √t) / t) +
          (θ / √(2 * Real.pi)) * (1 - Real.exp (-t)) * t ^ (-(1 / 2 : ℝ))|
        ≤ |(Real.exp (-θ * (μ - θ / 2) * t) - 1) * gaussianQ ((μ - θ) * √t) / t +
            ((gaussianQ ((μ - θ) * √t) - gaussianQ (μ * √t) -
              (θ / √(2 * Real.pi)) * √t) / t)| +
          |(θ / √(2 * Real.pi)) * (1 - Real.exp (-t)) * t ^ (-(1 / 2 : ℝ))| := abs_add_le _ _
      _ ≤ (|(Real.exp (-θ * (μ - θ / 2) * t) - 1) * gaussianQ ((μ - θ) * √t) / t| +
            |(gaussianQ ((μ - θ) * √t) - gaussianQ (μ * √t) -
              (θ / √(2 * Real.pi)) * √t) / t|) +
          |(θ / √(2 * Real.pi)) * (1 - Real.exp (-t)) * t ^ (-(1 / 2 : ℝ))| := by
          gcongr; exact abs_add_le _ _
      _ ≤ C₁ := by dsimp [C₁]; linarith
  · refine le_trans ?_ (le_max_right C₁ C₂)
    have h1 := abs_gaussianWalkTerm_le_exp'' hμ ht hθ
    have h2 : |(θ / √(2 * Real.pi)) * Real.exp (-t) * t ^ (-(1 / 2 : ℝ))| ≤
        |θ| / √(2 * Real.pi) := by
      rw [abs_mul, abs_mul, abs_div,
        abs_of_pos (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi)),
        abs_of_nonneg (Real.exp_nonneg _), abs_of_nonneg (Real.rpow_nonneg ht.le _)]
      have he : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hr : t ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht1.le (by norm_num)
      calc |θ| / √(2 * Real.pi) * Real.exp (-t) * t ^ (-(1 / 2 : ℝ))
          ≤ |θ| / √(2 * Real.pi) * 1 * 1 := by gcongr
        _ = |θ| / √(2 * Real.pi) := by ring
    have hdiv : |gaussianWalkTerm θ μ t / t| ≤ 3 / 2 := by
      rw [abs_div, abs_of_pos ht]
      calc |gaussianWalkTerm θ μ t| / t ≤ ((3 / 2) * Real.exp (-α * t)) / t :=
            div_le_div_of_nonneg_right h1 ht.le
        _ ≤ ((3 / 2) * Real.exp (-α * t)) / 1 :=
            div_le_div_of_nonneg_left (by positivity) zero_lt_one ht1.le
        _ ≤ 3 / 2 := by
            rw [div_one]; exact mul_le_of_le_one_right (by norm_num)
              (Real.exp_le_one_iff.mpr (by nlinarith))
    have hsub := abs_sub (gaussianWalkTerm θ μ t / t)
      ((θ / √(2 * Real.pi)) * Real.exp (-t) * t ^ (-(1 / 2 : ℝ)))
    exact hsub.trans (add_le_add hdiv h2)

private lemma abs_gaussianWalkTerm_div_sub_kernel_decay {θ μ : ℝ} (hμ : 0 < μ) (hθ : θ < 2 * μ) :
    ∃ A α : ℝ, 0 < α ∧ 0 ≤ A ∧ ∀ t : ℝ, 1 ≤ t →
      |gaussianWalkTerm θ μ t / t -
        (θ / √(2 * Real.pi)) * Real.exp (-t) * t ^ (-(1 / 2 : ℝ))| ≤
        A * Real.exp (-α * t) := by
  let α₀ : ℝ := min (μ ^ 2 / 2) (if 0 < θ then θ * (μ - θ / 2) else μ ^ 2 / 2)
  have hα₀ : 0 < α₀ := gaussianWalkTerm_decay_rate_pos'' hμ hθ
  let α : ℝ := min α₀ 1
  have hα : 0 < α := lt_min hα₀ one_pos
  refine ⟨3 / 2 + |θ| / √(2 * Real.pi), α, hα, by positivity, fun t ht1 ↦ ?_⟩
  have ht : 0 < t := zero_lt_one.trans_le ht1
  have h1 : |gaussianWalkTerm θ μ t / t| ≤ (3 / 2) * Real.exp (-α * t) := by
    rw [abs_div, abs_of_pos ht]
    calc |gaussianWalkTerm θ μ t| / t ≤ ((3 / 2) * Real.exp (-α₀ * t)) / t :=
          div_le_div_of_nonneg_right (abs_gaussianWalkTerm_le_exp'' hμ ht hθ) ht.le
      _ ≤ ((3 / 2) * Real.exp (-α₀ * t)) / 1 :=
          div_le_div_of_nonneg_left (by positivity) zero_lt_one ht1
      _ = (3 / 2) * Real.exp (-α₀ * t) := div_one _
      _ ≤ (3 / 2) * Real.exp (-α * t) := by gcongr; nlinarith [min_le_left α₀ 1]
  have h2 : |(θ / √(2 * Real.pi)) * Real.exp (-t) * t ^ (-(1 / 2 : ℝ))| ≤
      (|θ| / √(2 * Real.pi)) * Real.exp (-α * t) := by
    rw [abs_mul, abs_mul, abs_div,
      abs_of_pos (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi)),
      abs_of_nonneg (Real.exp_nonneg _), abs_of_nonneg (Real.rpow_nonneg ht.le _)]
    have hr : t ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht1 (by norm_num)
    have hexp : Real.exp (-t) ≤ Real.exp (-α * t) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_right α₀ 1])
    calc |θ| / √(2 * Real.pi) * Real.exp (-t) * t ^ (-(1 / 2 : ℝ))
        ≤ |θ| / √(2 * Real.pi) * Real.exp (-α * t) * 1 := by gcongr
      _ = (|θ| / √(2 * Real.pi)) * Real.exp (-α * t) := mul_one _
  calc |gaussianWalkTerm θ μ t / t -
        (θ / √(2 * Real.pi)) * Real.exp (-t) * t ^ (-(1 / 2 : ℝ))|
      ≤ |gaussianWalkTerm θ μ t / t| +
          |(θ / √(2 * Real.pi)) * Real.exp (-t) * t ^ (-(1 / 2 : ℝ))| := abs_sub _ _
    _ ≤ (3 / 2) * Real.exp (-α * t) + (|θ| / √(2 * Real.pi)) * Real.exp (-α * t) :=
        add_le_add h1 h2
    _ = (3 / 2 + |θ| / √(2 * Real.pi)) * Real.exp (-α * t) := by ring

private lemma riemannSum_Ioi_step_bound {h : ℝ → ℝ} (hh_int : IntegrableOn h (Ioi 0))
    {δ : ℝ} (hδ : 0 < δ) {A α : ℝ} (hα : 0 < α)
    (hdec : ∀ t : ℝ, 1 ≤ t → |h t| ≤ A * Real.exp (-α * t)) :
    Summable (fun n : ℕ ↦ h (((n : ℝ) + 1) * δ)) ∧
    HasSum (fun n : ℕ ↦ ∫ t in ((n : ℝ) * δ)..(((n : ℝ) + 1) * δ), h t)
      (∫ t in Ioi (0 : ℝ), h t) := by
  have hh_summable : Summable (fun n : ℕ ↦ h (((n : ℝ) + 1) * δ)) := by
    let N₀ : ℕ := ⌈1 / δ⌉₊
    have hinj : Function.Injective (fun k : ℕ ↦ k + N₀ + 1) :=
      fun _ _ hab ↦ Nat.add_right_cancel (Nat.add_right_cancel hab)
    have hgeom : Summable (fun k : ℕ ↦ A * (Real.exp (-α * δ)) ^ (k + N₀ + 1)) :=
      ((summable_geometric_of_lt_one (Real.exp_nonneg _)
        (Real.exp_lt_one_iff.mpr (by nlinarith only [hα, hδ]))).comp_injective hinj).mul_left A
    rw [← summable_nat_add_iff N₀]
    refine Summable.of_norm_bounded hgeom fun k ↦ ?_
    have h1_le : 1 ≤ (((k + N₀ : ℕ) : ℝ) + 1) * δ := by
      have h1' : (1 : ℝ) ≤ (N₀ : ℝ) * δ := (div_le_iff₀ hδ).mp (Nat.le_ceil (1 / δ))
      have h2' : (N₀ : ℝ) * δ ≤ (((k + N₀ : ℕ) : ℝ) + 1) * δ := by
        gcongr; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
      linarith
    rw [Real.norm_eq_abs]
    refine (hdec _ h1_le).trans_eq ?_
    rw [← exp_natCast_mul]; congr 2; push_cast; ring
  have hsum_adj : ∀ N : ℕ,
      (∑ n ∈ Finset.range N, ∫ t in ((n : ℝ) * δ)..(((n : ℝ) + 1) * δ), h t) =
        ∫ t in (0 : ℝ)..((N : ℝ) * δ), h t := fun N ↦ by
    have hint_ivl : ∀ a b : ℝ, 0 ≤ a → a ≤ b → IntervalIntegrable h volume a b :=
      fun a b ha hab ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
        (hh_int.mono_set fun t ht ↦ lt_of_le_of_lt ha ht.1)
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_add, Nat.cast_one,
        intervalIntegral.integral_add_adjacent_intervals
          (hint_ivl 0 ((N : ℝ) * δ) le_rfl (by positivity))
          (hint_ivl ((N : ℝ) * δ) (((N : ℝ) + 1) * δ) (by positivity) (by nlinarith))]
  have htend : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
      ∫ t in ((n : ℝ) * δ)..(((n : ℝ) + 1) * δ), h t) atTop (𝓝 (∫ t in Ioi (0 : ℝ), h t)) := by
    simp_rw [hsum_adj]
    exact intervalIntegral_tendsto_integral_Ioi 0 hh_int
      (tendsto_natCast_atTop_atTop.atTop_mul_const hδ)
  have h_ivl_abs_sum : Summable (fun n : ℕ ↦
      ‖∫ t in ((n : ℝ) * δ)..(((n : ℝ) + 1) * δ), h t‖) := by
    have hs_abs := hasSum_intervalIntegral_of_nonneg'' hδ (fun t _ ↦ abs_nonneg (h t)) hh_int.abs
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hs_abs.summable
    simpa [Real.norm_eq_abs] using intervalIntegral.abs_integral_le_integral_abs
      (by nlinarith : (n : ℝ) * δ ≤ ((n : ℝ) + 1) * δ)
  exact ⟨hh_summable, hasSum_iff_tendsto_nat_of_summable_norm h_ivl_abs_sum |>.mpr htend⟩

private lemma abs_deriv_gaussianWalkTerm_div_sub_kernel_le {θ μ : ℝ} (hμ : 0 < μ)
    (hθ : θ < 2 * μ) :
    ∃ K₁ K₂ β : ℝ, 0 < β ∧ 0 ≤ K₁ ∧ 0 ≤ K₂ ∧
      ∀ t : ℝ, 0 < t →
        ∃ f' : ℝ,
          HasDerivAt (fun s : ℝ ↦ gaussianWalkTerm θ μ s / s -
            (θ / √(2 * Real.pi)) * Real.exp (-s) * s ^ (-(1 / 2 : ℝ))) f' t ∧
          |f'| ≤ K₁ * t ^ (-(1 / 2 : ℝ)) + K₂ * Real.exp (-β * t) := by
  let α : ℝ := min (μ ^ 2 / 2) (if 0 < θ then θ * (μ - θ / 2) else μ ^ 2 / 2)
  have hα : 0 < α := gaussianWalkTerm_decay_rate_pos'' hμ hθ
  let β : ℝ := min α 1
  have hβ : 0 < β := lt_min hα one_pos
  let c : ℝ := μ - θ
  let b : ℝ := θ * (μ - θ / 2)
  let K₁ : ℝ := 2 * b ^ 2 * Real.exp |b| + (|c| ^ 3 + |μ| ^ 3) / (2 * √(2 * Real.pi)) +
    |θ| * μ ^ 2 / (4 * √(2 * Real.pi)) + 2 * (|θ| / √(2 * Real.pi)) + 1
  let K₂ : ℝ := 3 / 2 + |b| + (|c| + |μ| + 3 * |θ|) / (2 * √(2 * Real.pi))
  refine ⟨K₁, K₂, β, hβ, by positivity, by positivity, fun t ht ↦ ?_⟩
  have hsqrt_pos : 0 < √t := Real.sqrt_pos.mpr ht
  have hsqrt_t : √t / t = t ^ (-(1 / 2 : ℝ)) := by
    rw [rpow_neg_half_eq_one_div_sqrt'' ht.le, div_eq_div_iff ht.ne' hsqrt_pos.ne',
      one_mul, Real.mul_self_sqrt ht.le]
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hsqrt2pi_pos : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr h2pi_pos
  have hQt : HasDerivAt (fun s : ℝ ↦ gaussianWalkTerm θ μ s)
      ((-b * Real.exp (-b * t) * gaussianQ (c * √t) -
        (c / (2 * √(2 * Real.pi))) * t ^ (-(1 / 2 : ℝ)) * Real.exp (-b * t - c ^ 2 * t / 2)) +
        (μ / (2 * √(2 * Real.pi))) * t ^ (-(1 / 2 : ℝ)) * Real.exp (-μ ^ 2 * t / 2)) t := by
    have h1 := (((hasDerivAt_id' t).const_mul (-b)).exp).mul
      (hasDerivAt_gaussianQ_sqrt'' (κ := c) ht)
    have h2 := hasDerivAt_gaussianQ_sqrt'' (κ := μ) ht
    have hcongr : (fun s : ℝ ↦ gaussianWalkTerm θ μ s) =ᶠ[𝓝 t]
        fun s : ℝ ↦ Real.exp (-b * s) * gaussianQ (c * √s) - gaussianQ (μ * √s) := by
      filter_upwards [eventually_gt_nhds ht] with s hs
      rw [gaussianWalkTerm_of_pos (θ := θ) (μ := μ) hs,
        show -(θ * (μ - θ / 2)) * s = -θ * (μ - θ / 2) * s by ring]
    refine ((h1.sub h2).congr_of_eventuallyEq hcongr).congr_deriv ?_
    have hexp_eq : Real.exp (-b * t) * Real.exp (-c ^ 2 * t / 2) =
        Real.exp (-b * t - c ^ 2 * t / 2) := by rw [← Real.exp_add]; congr 1; ring
    have hmul_re : Real.exp (-b * t) *
        (-(c / (2 * √(2 * Real.pi))) * t ^ (-(1 / 2 : ℝ)) * Real.exp (-c ^ 2 * t / 2)) =
        -(c / (2 * √(2 * Real.pi))) * t ^ (-(1 / 2 : ℝ)) *
          Real.exp (-b * t - c ^ 2 * t / 2) := by
      rw [← hexp_eq]; ring
    rw [hmul_re]; ring
  have hg_div : HasDerivAt (fun s : ℝ ↦ gaussianWalkTerm θ μ s / s)
      (((-b * Real.exp (-b * t) * gaussianQ (c * √t) -
        (c / (2 * √(2 * Real.pi))) * t ^ (-(1 / 2 : ℝ)) * Real.exp (-b * t - c ^ 2 * t / 2)) +
        (μ / (2 * √(2 * Real.pi))) * t ^ (-(1 / 2 : ℝ)) * Real.exp (-μ ^ 2 * t / 2)) / t -
        gaussianWalkTerm θ μ t / t ^ 2) t := by
    refine (hQt.div (hasDerivAt_id' t) ht.ne').congr_deriv ?_
    simp only [mul_one]; field_simp [ht.ne']
  have hk_deriv : HasDerivAt (fun s : ℝ ↦ (θ / √(2 * Real.pi)) * Real.exp (-s) * s ^ (-(1 / 2 : ℝ)))
      ((θ / √(2 * Real.pi)) * Real.exp (-t) *
        (-t ^ (-(1 / 2 : ℝ)) - (1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ)))) t := by
    have hrpow : HasDerivAt (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ)))
        (-(1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ))) t := by
      convert (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl ht.ne')) using 1
      norm_num
    have hexp : HasDerivAt (fun s : ℝ ↦ (θ / √(2 * Real.pi)) * Real.exp (-s))
        ((θ / √(2 * Real.pi)) * (-Real.exp (-t))) t :=
      (((hasDerivAt_id' t).neg.exp).const_mul (θ / √(2 * Real.pi))).congr_deriv (by simp)
    refine (hexp.mul hrpow).congr_deriv ?_; ring
  refine ⟨_, hg_div.sub hk_deriv, ?_⟩
  have hcomb_exp : -b * t - c ^ 2 * t / 2 = -μ ^ 2 * t / 2 := by dsimp [b, c]; ring
  rcases le_or_gt t 1 with ht1 | ht1
  · have h32 : t ^ (-(3 / 2 : ℝ)) = t ^ (-(1 / 2 : ℝ)) / t := by
      rw [show -(3 / 2 : ℝ) = -(1 / 2 : ℝ) + (-1 : ℝ) by norm_num, Real.rpow_add ht,
        Real.rpow_neg_one, div_eq_mul_inv]
      ring
    have hsplit_d : (((-b * Real.exp (-b * t) * gaussianQ (c * √t) -
        (c / (2 * √(2 * Real.pi))) * t ^ (-(1 / 2 : ℝ)) * Real.exp (-b * t - c ^ 2 * t / 2)) +
        (μ / (2 * √(2 * Real.pi))) * t ^ (-(1 / 2 : ℝ)) * Real.exp (-μ ^ 2 * t / 2)) / t -
        gaussianWalkTerm θ μ t / t ^ 2) -
        (θ / √(2 * Real.pi)) * Real.exp (-t) *
          (-t ^ (-(1 / 2 : ℝ)) - (1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ))) =
        (-b * (Real.exp (-b * t) - 1) * gaussianQ (c * √t) / t -
          (Real.exp (-b * t) - 1 - (-b * t)) * gaussianQ (c * √t) / t ^ 2) -
        ((gaussianQ (c * √t) - (1 / 2 - c / √(2 * Real.pi) * √t)) -
          (gaussianQ (μ * √t) - (1 / 2 - μ / √(2 * Real.pi) * √t))) / t ^ 2 +
        (θ / (2 * √(2 * Real.pi))) * (Real.exp (-μ ^ 2 * t / 2) - 1) * t ^ (-(3 / 2 : ℝ)) +
        (θ / (2 * √(2 * Real.pi))) * (Real.exp (-t) - 1) * t ^ (-(3 / 2 : ℝ)) +
        (θ / √(2 * Real.pi)) * Real.exp (-t) * t ^ (-(1 / 2 : ℝ)) := by
      rw [gaussianWalkTerm_of_pos ht, hcomb_exp, h32, ← hsqrt_t]
      dsimp only [b, c]
      field_simp [ht.ne', hsqrt2pi_pos.ne']
      ring
    have hquad_b : |Real.exp (-b * t) - 1 - (-b * t)| ≤ b ^ 2 * t ^ 2 * Real.exp |b| := by
      let ψ : ℝ → ℝ := fun u ↦ Real.exp (-b * u) - 1 - (-b * u)
      have hψ0 : ψ 0 = 0 := by simp [ψ]
      have hψ_d : ∀ u : ℝ, HasDerivAt ψ (-b * (Real.exp (-b * u) - 1)) u := fun u ↦ by
        have h1 := (((hasDerivAt_id' u).const_mul (-b)).exp.sub_const 1).sub
          ((hasDerivAt_id' u).const_mul (-b))
        convert h1 using 1; ring
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := ψ)
        (fun u _ ↦ (hψ_d u).differentiableAt)
        (fun u hu ↦ by
          have hmvt_u := abs_exp_mul_sub_one_le'' (a := -b) hu.1 (hu.2.trans ht1)
          rw [abs_neg] at hmvt_u
          rw [(hψ_d u).deriv, Real.norm_eq_abs, abs_mul, abs_neg]
          calc |b| * |Real.exp (-b * u) - 1| ≤ |b| * (|b| * u * Real.exp |b|) := by gcongr
            _ ≤ |b| * (|b| * t * Real.exp |b|) := by gcongr; exact hu.2
            _ = b ^ 2 * t * Real.exp |b| := by rw [← sq_abs b]; ring)
        (convex_Icc 0 t) (left_mem_Icc.mpr ht.le) ⟨ht.le, le_rfl⟩
      simp only [ψ, hψ0, Real.norm_eq_abs, sub_zero, abs_of_pos ht] at hmvt
      exact hmvt.trans_eq (by ring)
    have hexp_c1 : |Real.exp (-μ ^ 2 * t / 2) - 1| ≤ μ ^ 2 * t / 2 := by
      have hle : Real.exp (-μ ^ 2 * t / 2) ≤ 1 := Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (sq_nonneg _)) ht.le) (by norm_num))
      have hge : 1 - μ ^ 2 * t / 2 ≤ Real.exp (-μ ^ 2 * t / 2) := by
        have := Real.add_one_le_exp (-μ ^ 2 * t / 2); linarith
      rw [abs_of_nonpos (sub_nonpos.mpr hle)]; linarith
    have hexp_t1 : |Real.exp (-t) - 1| ≤ t := by
      have hle : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hge : 1 - t ≤ Real.exp (-t) := by have := Real.add_one_le_exp (-t); linarith
      rw [abs_of_nonpos (sub_nonpos.mpr hle)]; linarith
    have ht1_sqrt : (1 : ℝ) ≤ t ^ (-(1 / 2 : ℝ)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht1 (by norm_num)
    have hT1 : |-b * (Real.exp (-b * t) - 1) * gaussianQ (c * √t) / t -
        (Real.exp (-b * t) - 1 - (-b * t)) * gaussianQ (c * √t) / t ^ 2| ≤
        (b ^ 2 * Real.exp |b| + b ^ 2 * Real.exp |b|) * t ^ (-(1 / 2 : ℝ)) := by
      have ha : |-b * (Real.exp (-b * t) - 1) * gaussianQ (c * √t) / t| ≤
          b ^ 2 * Real.exp |b| := by
        have hexp_b1 : |Real.exp (-b * t) - 1| ≤ |b| * t * Real.exp |b| := by
          simpa [abs_neg] using abs_exp_mul_sub_one_le'' (a := -b) ht.le ht1
        rw [abs_div, abs_mul, abs_mul, abs_neg, abs_of_pos ht, abs_of_nonneg (gaussianQ_nonneg _)]
        calc |b| * |Real.exp (-b * t) - 1| * gaussianQ (c * √t) / t
            ≤ |b| * (|b| * t * Real.exp |b|) * 1 / t :=
              div_le_div_of_nonneg_right
                (mul_le_mul (mul_le_mul_of_nonneg_left hexp_b1 (abs_nonneg _))
                  (gaussianQ_lt_one _).le (gaussianQ_nonneg _) (by positivity)) ht.le
          _ = b ^ 2 * Real.exp |b| := by rw [← sq_abs b]; field_simp [ht.ne']
      have hb' : |(Real.exp (-b * t) - 1 - (-b * t)) * gaussianQ (c * √t) / t ^ 2| ≤
          b ^ 2 * Real.exp |b| := by
        rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg t), abs_of_nonneg (gaussianQ_nonneg _)]
        calc |Real.exp (-b * t) - 1 - (-b * t)| * gaussianQ (c * √t) / t ^ 2
            ≤ (b ^ 2 * t ^ 2 * Real.exp |b|) * 1 / t ^ 2 :=
              div_le_div_of_nonneg_right
                (mul_le_mul hquad_b (gaussianQ_lt_one _).le (gaussianQ_nonneg _) (by positivity))
                (sq_nonneg t)
          _ = b ^ 2 * Real.exp |b| := by field_simp [ht.ne']
      calc |-b * (Real.exp (-b * t) - 1) * gaussianQ (c * √t) / t -
            (Real.exp (-b * t) - 1 - (-b * t)) * gaussianQ (c * √t) / t ^ 2|
          ≤ |-b * (Real.exp (-b * t) - 1) * gaussianQ (c * √t) / t| +
              |(Real.exp (-b * t) - 1 - (-b * t)) * gaussianQ (c * √t) / t ^ 2| :=
            abs_sub _ _
        _ ≤ b ^ 2 * Real.exp |b| + b ^ 2 * Real.exp |b| := add_le_add ha hb'
        _ = (b ^ 2 * Real.exp |b| + b ^ 2 * Real.exp |b|) * 1 := (mul_one _).symm
        _ ≤ (b ^ 2 * Real.exp |b| + b ^ 2 * Real.exp |b|) * t ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left ht1_sqrt (add_nonneg (by positivity) (by positivity))
    have hT2 : |((gaussianQ (c * √t) - (1 / 2 - c / √(2 * Real.pi) * √t)) -
        (gaussianQ (μ * √t) - (1 / 2 - μ / √(2 * Real.pi) * √t))) / t ^ 2| ≤
        ((|c| ^ 3 + |μ| ^ 3) / (2 * √(2 * Real.pi))) * t ^ (-(1 / 2 : ℝ)) := by
      rw [abs_div, abs_of_nonneg (sq_nonneg t)]
      calc |(gaussianQ (c * √t) - (1 / 2 - c / √(2 * Real.pi) * √t)) -
            (gaussianQ (μ * √t) - (1 / 2 - μ / √(2 * Real.pi) * √t))| / t ^ 2
          ≤ (|gaussianQ (c * √t) - (1 / 2 - c / √(2 * Real.pi) * √t)| +
              |gaussianQ (μ * √t) - (1 / 2 - μ / √(2 * Real.pi) * √t)|) / t ^ 2 := by
            gcongr; exact abs_sub _ _
        _ ≤ (|c| ^ 3 * (t * √t) / (2 * √(2 * Real.pi)) +
              |μ| ^ 3 * (t * √t) / (2 * √(2 * Real.pi))) / t ^ 2 := by
            gcongr
            · exact abs_gaussianQ_sqrt_sub_linear_le ht
            · exact abs_gaussianQ_sqrt_sub_linear_le ht
        _ = ((|c| ^ 3 + |μ| ^ 3) / (2 * √(2 * Real.pi))) * t ^ (-(1 / 2 : ℝ)) := by
            rw [← hsqrt_t]; field_simp [ht.ne']
    have hT3 : |(θ / (2 * √(2 * Real.pi))) * (Real.exp (-μ ^ 2 * t / 2) - 1) *
        t ^ (-(3 / 2 : ℝ))| ≤
        (|θ| * μ ^ 2 / (4 * √(2 * Real.pi))) * t ^ (-(1 / 2 : ℝ)) := by
      rw [abs_mul, abs_mul, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos hsqrt2pi_pos, abs_of_nonneg (Real.rpow_nonneg ht.le _), h32]
      calc |θ| / (2 * √(2 * Real.pi)) * |Real.exp (-μ ^ 2 * t / 2) - 1| *
            (t ^ (-(1 / 2 : ℝ)) / t)
          ≤ |θ| / (2 * √(2 * Real.pi)) * (μ ^ 2 * t / 2) * (t ^ (-(1 / 2 : ℝ)) / t) := by gcongr
        _ = (|θ| * μ ^ 2 / (4 * √(2 * Real.pi))) * t ^ (-(1 / 2 : ℝ)) := by
            field_simp [ht.ne']; ring
    have hT4 : |(θ / (2 * √(2 * Real.pi))) * (Real.exp (-t) - 1) * t ^ (-(3 / 2 : ℝ))| ≤
        (|θ| / (2 * √(2 * Real.pi))) * t ^ (-(1 / 2 : ℝ)) := by
      rw [abs_mul, abs_mul, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos hsqrt2pi_pos, abs_of_nonneg (Real.rpow_nonneg ht.le _), h32]
      calc |θ| / (2 * √(2 * Real.pi)) * |Real.exp (-t) - 1| * (t ^ (-(1 / 2 : ℝ)) / t)
          ≤ |θ| / (2 * √(2 * Real.pi)) * t * (t ^ (-(1 / 2 : ℝ)) / t) := by gcongr
        _ = (|θ| / (2 * √(2 * Real.pi))) * t ^ (-(1 / 2 : ℝ)) := by
            rw [mul_assoc, mul_div_cancel₀ _ ht.ne']
    have hT5 : |(θ / √(2 * Real.pi)) * Real.exp (-t) * t ^ (-(1 / 2 : ℝ))| ≤
        (|θ| / √(2 * Real.pi)) * t ^ (-(1 / 2 : ℝ)) := by
      rw [abs_mul, abs_mul, abs_div, abs_of_pos hsqrt2pi_pos,
        abs_of_nonneg (Real.exp_nonneg _), abs_of_nonneg (Real.rpow_nonneg ht.le _)]
      have he : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      calc |θ| / √(2 * Real.pi) * Real.exp (-t) * t ^ (-(1 / 2 : ℝ))
          ≤ |θ| / √(2 * Real.pi) * 1 * t ^ (-(1 / 2 : ℝ)) := by gcongr
        _ = (|θ| / √(2 * Real.pi)) * t ^ (-(1 / 2 : ℝ)) := by ring
    calc |(((-b * Real.exp (-b * t) * gaussianQ (c * √t) -
          (c / (2 * √(2 * Real.pi))) * t ^ (-(1 / 2 : ℝ)) * Real.exp (-b * t - c ^ 2 * t / 2)) +
          (μ / (2 * √(2 * Real.pi))) * t ^ (-(1 / 2 : ℝ)) * Real.exp (-μ ^ 2 * t / 2)) / t -
          gaussianWalkTerm θ μ t / t ^ 2) -
          (θ / √(2 * Real.pi)) * Real.exp (-t) *
            (-t ^ (-(1 / 2 : ℝ)) - (1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ)))|
        ≤ |-b * (Real.exp (-b * t) - 1) * gaussianQ (c * √t) / t -
            (Real.exp (-b * t) - 1 - (-b * t)) * gaussianQ (c * √t) / t ^ 2| +
          |((gaussianQ (c * √t) - (1 / 2 - c / √(2 * Real.pi) * √t)) -
            (gaussianQ (μ * √t) - (1 / 2 - μ / √(2 * Real.pi) * √t))) / t ^ 2| +
          |(θ / (2 * √(2 * Real.pi))) * (Real.exp (-μ ^ 2 * t / 2) - 1) * t ^ (-(3 / 2 : ℝ))| +
          |(θ / (2 * √(2 * Real.pi))) * (Real.exp (-t) - 1) * t ^ (-(3 / 2 : ℝ))| +
          |(θ / √(2 * Real.pi)) * Real.exp (-t) * t ^ (-(1 / 2 : ℝ))| := by
            rw [hsplit_d]
            refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
            refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
            refine (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ ≤ (b ^ 2 * Real.exp |b| + b ^ 2 * Real.exp |b| +
            (|c| ^ 3 + |μ| ^ 3) / (2 * √(2 * Real.pi)) +
            |θ| * μ ^ 2 / (4 * √(2 * Real.pi)) +
            |θ| / (2 * √(2 * Real.pi)) + |θ| / √(2 * Real.pi)) *
            t ^ (-(1 / 2 : ℝ)) := by
            linarith [hT1, hT2, hT3, hT4, hT5]
      _ ≤ K₁ * t ^ (-(1 / 2 : ℝ)) := by
            have hK1_le : b ^ 2 * Real.exp |b| + b ^ 2 * Real.exp |b| +
                (|c| ^ 3 + |μ| ^ 3) / (2 * √(2 * Real.pi)) +
                |θ| * μ ^ 2 / (4 * √(2 * Real.pi)) +
                |θ| / (2 * √(2 * Real.pi)) + |θ| / √(2 * Real.pi) ≤ K₁ := by
              dsimp [K₁]
              have h2 : |θ| / (2 * √(2 * Real.pi)) + |θ| / √(2 * Real.pi) ≤
                  2 * (|θ| / √(2 * Real.pi)) := by
                have := div_nonneg (abs_nonneg θ) hsqrt2pi_pos.le
                rw [show |θ| / (2 * √(2 * Real.pi)) = (1 / 2) * (|θ| / √(2 * Real.pi)) by ring]
                linarith
              linarith [h2]
            exact mul_le_mul_of_nonneg_right hK1_le (Real.rpow_nonneg ht.le _)
      _ ≤ K₁ * t ^ (-(1 / 2 : ℝ)) + K₂ * Real.exp (-β * t) :=
            le_add_of_nonneg_right (mul_nonneg (by positivity) (Real.exp_nonneg _))
  · have hQ_exp_le : Real.exp (-b * t) * gaussianQ (c * √t) ≤ Real.exp (-α * t) := by
      rcases le_or_gt θ μ with hle | hgt
      · have hch := gaussianQ_le_half_mul_exp_neg_sq_div_two (x := c * √t) (by positivity)
        rw [show -(c * √t) ^ 2 / 2 = -c ^ 2 * t / 2 by
          rw [mul_pow, Real.sq_sqrt ht.le]; ring] at hch
        calc Real.exp (-b * t) * gaussianQ (c * √t)
            ≤ Real.exp (-b * t) * Real.exp (-c ^ 2 * t / 2) :=
              mul_le_mul_of_nonneg_left (hch.trans (by linarith [Real.exp_pos (-c ^ 2 * t / 2)]))
                (Real.exp_nonneg _)
          _ = Real.exp (-(μ ^ 2 / 2) * t) := by
              rw [← Real.exp_add]; congr 1; dsimp [b, c]; ring
          _ ≤ Real.exp (-α * t) := Real.exp_le_exp.mpr (by
              nlinarith [min_le_left (μ ^ 2 / 2)
                (if 0 < θ then θ * (μ - θ / 2) else μ ^ 2 / 2)])
      · have hθ_pos : 0 < θ := by linarith
        calc Real.exp (-b * t) * gaussianQ (c * √t)
            ≤ Real.exp (-b * t) * 1 := mul_le_mul_of_nonneg_left (gaussianQ_lt_one _).le
                (Real.exp_nonneg _)
          _ = Real.exp (-b * t) := mul_one _
          _ ≤ Real.exp (-α * t) := Real.exp_le_exp.mpr (by
              dsimp only [α]; rw [ite_eq_left hθ_pos]; dsimp [b]
              nlinarith [min_le_right (μ ^ 2 / 2) (θ * (μ - θ / 2))])
    have hα_ge_β : β ≤ α := min_le_left _ _
    have h1_ge_β : β ≤ 1 := min_le_right _ _
    have hμ2_ge_β : β ≤ μ ^ 2 / 2 := hα_ge_β.trans (min_le_left _ _)
    have hrpow_le1 : t ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos ht1.le (by norm_num)
    have h1 : |-b * Real.exp (-b * t) * gaussianQ (c * √t) / t| ≤ |b| * Real.exp (-β * t) := by
      rw [abs_div, abs_mul, abs_mul, abs_neg, abs_of_pos ht,
        abs_of_nonneg (Real.exp_nonneg _), abs_of_nonneg (gaussianQ_nonneg _), mul_assoc]
      have hnum : |b| * (Real.exp (-b * t) * gaussianQ (c * √t)) ≤ |b| * Real.exp (-β * t) :=
        mul_le_mul_of_nonneg_left
          (hQ_exp_le.trans (Real.exp_le_exp.mpr (by nlinarith only [hα_ge_β, ht]))) (abs_nonneg _)
      calc |b| * (Real.exp (-b * t) * gaussianQ (c * √t)) / t
          ≤ (|b| * Real.exp (-β * t)) / t := div_le_div_of_nonneg_right hnum ht.le
        _ ≤ (|b| * Real.exp (-β * t)) / 1 :=
            div_le_div_of_nonneg_left (by positivity) zero_lt_one ht1.le
        _ = |b| * Real.exp (-β * t) := div_one _
    have h2 : |(c / (2 * √(2 * Real.pi))) * t ^ (-(1 / 2 : ℝ)) *
        Real.exp (-b * t - c ^ 2 * t / 2) / t| ≤
        (|c| / (2 * √(2 * Real.pi))) * Real.exp (-β * t) := by
      rw [hcomb_exp, abs_div, abs_mul, abs_mul, abs_div, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hsqrt2pi_pos,
        abs_of_nonneg (Real.rpow_nonneg ht.le _), abs_of_nonneg (Real.exp_nonneg _), abs_of_pos ht]
      have hexp_le : Real.exp (-μ ^ 2 * t / 2) ≤ Real.exp (-β * t) :=
        Real.exp_le_exp.mpr (by nlinarith only [hμ2_ge_β, ht])
      have hnum : |c| / (2 * √(2 * Real.pi)) * t ^ (-(1 / 2 : ℝ)) * Real.exp (-μ ^ 2 * t / 2) ≤
          (|c| / (2 * √(2 * Real.pi))) * Real.exp (-β * t) := by
        calc |c| / (2 * √(2 * Real.pi)) * t ^ (-(1 / 2 : ℝ)) * Real.exp (-μ ^ 2 * t / 2)
            ≤ |c| / (2 * √(2 * Real.pi)) * 1 * Real.exp (-β * t) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hrpow_le1 (by positivity))
                hexp_le (Real.exp_nonneg _) (by positivity)
          _ = (|c| / (2 * √(2 * Real.pi))) * Real.exp (-β * t) := by ring
      calc |c| / (2 * √(2 * Real.pi)) * t ^ (-(1 / 2 : ℝ)) * Real.exp (-μ ^ 2 * t / 2) / t
          ≤ ((|c| / (2 * √(2 * Real.pi))) * Real.exp (-β * t)) / t :=
            div_le_div_of_nonneg_right hnum ht.le
        _ ≤ ((|c| / (2 * √(2 * Real.pi))) * Real.exp (-β * t)) / 1 :=
            div_le_div_of_nonneg_left (by positivity) zero_lt_one ht1.le
        _ = (|c| / (2 * √(2 * Real.pi))) * Real.exp (-β * t) := div_one _
    have h3 : |(μ / (2 * √(2 * Real.pi))) * t ^ (-(1 / 2 : ℝ)) *
        Real.exp (-μ ^ 2 * t / 2) / t| ≤ (μ / (2 * √(2 * Real.pi))) * Real.exp (-β * t) := by
      rw [abs_div, abs_mul, abs_mul, abs_div, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hsqrt2pi_pos,
        abs_of_pos hμ, abs_of_nonneg (Real.rpow_nonneg ht.le _),
        abs_of_nonneg (Real.exp_nonneg _), abs_of_pos ht]
      have hexp_le : Real.exp (-μ ^ 2 * t / 2) ≤ Real.exp (-β * t) :=
        Real.exp_le_exp.mpr (by nlinarith only [hμ2_ge_β, ht])
      have hnum : μ / (2 * √(2 * Real.pi)) * t ^ (-(1 / 2 : ℝ)) * Real.exp (-μ ^ 2 * t / 2) ≤
          (μ / (2 * √(2 * Real.pi))) * Real.exp (-β * t) := by
        calc μ / (2 * √(2 * Real.pi)) * t ^ (-(1 / 2 : ℝ)) * Real.exp (-μ ^ 2 * t / 2)
            ≤ μ / (2 * √(2 * Real.pi)) * 1 * Real.exp (-β * t) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hrpow_le1 (by positivity))
                hexp_le (Real.exp_nonneg _) (by positivity)
          _ = (μ / (2 * √(2 * Real.pi))) * Real.exp (-β * t) := by ring
      calc μ / (2 * √(2 * Real.pi)) * t ^ (-(1 / 2 : ℝ)) * Real.exp (-μ ^ 2 * t / 2) / t
          ≤ ((μ / (2 * √(2 * Real.pi))) * Real.exp (-β * t)) / t :=
            div_le_div_of_nonneg_right hnum ht.le
        _ ≤ ((μ / (2 * √(2 * Real.pi))) * Real.exp (-β * t)) / 1 :=
            div_le_div_of_nonneg_left (by positivity) zero_lt_one ht1.le
        _ = (μ / (2 * √(2 * Real.pi))) * Real.exp (-β * t) := div_one _
    have h4 : |gaussianWalkTerm θ μ t / t ^ 2| ≤ (3 / 2) * Real.exp (-β * t) := by
      rw [abs_div, abs_of_nonneg (sq_nonneg t)]
      have ht2 : 1 ≤ t ^ 2 := by nlinarith only [ht1]
      calc |gaussianWalkTerm θ μ t| / t ^ 2
          ≤ ((3 / 2) * Real.exp (-α * t)) / t ^ 2 :=
            div_le_div_of_nonneg_right (abs_gaussianWalkTerm_le_exp'' hμ ht hθ) (sq_nonneg t)
        _ ≤ ((3 / 2) * Real.exp (-α * t)) / 1 :=
            div_le_div_of_nonneg_left (by positivity) zero_lt_one ht2
        _ = (3 / 2) * Real.exp (-α * t) := div_one _
        _ ≤ (3 / 2) * Real.exp (-β * t) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [hα_ge_β, ht]))
              (by norm_num)
    have h5 : |(θ / √(2 * Real.pi)) * Real.exp (-t) *
        (-t ^ (-(1 / 2 : ℝ)) - (1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ)))| ≤
        (|θ| / √(2 * Real.pi)) * Real.exp (-β * t) * (3 / 2) := by
      have hrpow32_le1 : t ^ (-(3 / 2 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos ht1.le (by norm_num)
      have habs_s : |-t ^ (-(1 / 2 : ℝ)) - (1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ))| ≤ 3 / 2 := by
        rw [abs_le]; constructor <;> linarith [Real.rpow_nonneg ht.le (-(1 / 2 : ℝ)),
          Real.rpow_nonneg ht.le (-(3 / 2 : ℝ))]
      rw [abs_mul, abs_mul, abs_div, abs_of_pos hsqrt2pi_pos, abs_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [h1_ge_β, ht]))
          (by positivity))
        habs_s (abs_nonneg _) (by positivity)
    have hK2_le : |b| + |c| / (2 * √(2 * Real.pi)) + μ / (2 * √(2 * Real.pi)) + 3 / 2 +
        |θ| / √(2 * Real.pi) * (3 / 2) ≤ K₂ := by
      dsimp [K₂]
      have hμ_abs : |μ| = μ := abs_of_pos hμ
      rw [hμ_abs, show (|c| + μ + 3 * |θ|) / (2 * √(2 * Real.pi)) =
        |c| / (2 * √(2 * Real.pi)) + μ / (2 * √(2 * Real.pi)) +
          |θ| / √(2 * Real.pi) * (3 / 2) by ring]
      exact le_of_eq (by ring)
    have hsub_t : (((-b * Real.exp (-b * t) * gaussianQ (c * √t) -
          (c / (2 * √(2 * Real.pi))) * t ^ (-(1 / 2 : ℝ)) * Real.exp (-b * t - c ^ 2 * t / 2)) +
          (μ / (2 * √(2 * Real.pi))) * t ^ (-(1 / 2 : ℝ)) * Real.exp (-μ ^ 2 * t / 2)) / t -
          gaussianWalkTerm θ μ t / t ^ 2) -
          (θ / √(2 * Real.pi)) * Real.exp (-t) *
            (-t ^ (-(1 / 2 : ℝ)) - (1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ))) =
        (-b * Real.exp (-b * t) * gaussianQ (c * √t) / t -
          (c / (2 * √(2 * Real.pi))) * t ^ (-(1 / 2 : ℝ)) * Real.exp (-b * t - c ^ 2 * t / 2) / t +
          (μ / (2 * √(2 * Real.pi))) * t ^ (-(1 / 2 : ℝ)) * Real.exp (-μ ^ 2 * t / 2) / t -
          gaussianWalkTerm θ μ t / t ^ 2) -
          (θ / √(2 * Real.pi)) * Real.exp (-t) *
            (-t ^ (-(1 / 2 : ℝ)) - (1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ))) := by ring
    have htri : |(((-b * Real.exp (-b * t) * gaussianQ (c * √t) -
          (c / (2 * √(2 * Real.pi))) * t ^ (-(1 / 2 : ℝ)) * Real.exp (-b * t - c ^ 2 * t / 2)) +
          (μ / (2 * √(2 * Real.pi))) * t ^ (-(1 / 2 : ℝ)) * Real.exp (-μ ^ 2 * t / 2)) / t -
          gaussianWalkTerm θ μ t / t ^ 2) -
          (θ / √(2 * Real.pi)) * Real.exp (-t) *
            (-t ^ (-(1 / 2 : ℝ)) - (1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ)))| ≤
        |-b * Real.exp (-b * t) * gaussianQ (c * √t) / t| +
          |(c / (2 * √(2 * Real.pi))) * t ^ (-(1 / 2 : ℝ)) *
            Real.exp (-b * t - c ^ 2 * t / 2) / t| +
          |(μ / (2 * √(2 * Real.pi))) * t ^ (-(1 / 2 : ℝ)) * Real.exp (-μ ^ 2 * t / 2) / t| +
          |gaussianWalkTerm θ μ t / t ^ 2| +
          |(θ / √(2 * Real.pi)) * Real.exp (-t) *
            (-t ^ (-(1 / 2 : ℝ)) - (1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ)))| := by
      rw [hsub_t]
      refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans ?_) le_rfl)
      exact add_le_add ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)) le_rfl
    calc |(((-b * Real.exp (-b * t) * gaussianQ (c * √t) -
          (c / (2 * √(2 * Real.pi))) * t ^ (-(1 / 2 : ℝ)) * Real.exp (-b * t - c ^ 2 * t / 2)) +
          (μ / (2 * √(2 * Real.pi))) * t ^ (-(1 / 2 : ℝ)) * Real.exp (-μ ^ 2 * t / 2)) / t -
          gaussianWalkTerm θ μ t / t ^ 2) -
          (θ / √(2 * Real.pi)) * Real.exp (-t) *
            (-t ^ (-(1 / 2 : ℝ)) - (1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ)))|
      _ ≤ (|b| + |c| / (2 * √(2 * Real.pi)) + μ / (2 * √(2 * Real.pi)) + 3 / 2 +
            |θ| / √(2 * Real.pi) * (3 / 2)) * Real.exp (-β * t) := by
          have hadd : |-b * Real.exp (-b * t) * gaussianQ (c * √t) / t| +
              |(c / (2 * √(2 * Real.pi))) * t ^ (-(1 / 2 : ℝ)) *
                Real.exp (-b * t - c ^ 2 * t / 2) / t| +
              |(μ / (2 * √(2 * Real.pi))) * t ^ (-(1 / 2 : ℝ)) *
                Real.exp (-μ ^ 2 * t / 2) / t| +
              |gaussianWalkTerm θ μ t / t ^ 2| +
              |(θ / √(2 * Real.pi)) * Real.exp (-t) *
                (-t ^ (-(1 / 2 : ℝ)) - (1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ)))| ≤
              (|b| + |c| / (2 * √(2 * Real.pi)) + μ / (2 * √(2 * Real.pi)) + 3 / 2 +
                |θ| / √(2 * Real.pi) * (3 / 2)) * Real.exp (-β * t) := by
            have hlin : |-b * Real.exp (-b * t) * gaussianQ (c * √t) / t| +
                |(c / (2 * √(2 * Real.pi))) * t ^ (-(1 / 2 : ℝ)) *
                  Real.exp (-b * t - c ^ 2 * t / 2) / t| +
                |(μ / (2 * √(2 * Real.pi))) * t ^ (-(1 / 2 : ℝ)) *
                  Real.exp (-μ ^ 2 * t / 2) / t| +
                |gaussianWalkTerm θ μ t / t ^ 2| +
                |(θ / √(2 * Real.pi)) * Real.exp (-t) *
                  (-t ^ (-(1 / 2 : ℝ)) - (1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ)))| ≤
                |b| * Real.exp (-β * t) + (|c| / (2 * √(2 * Real.pi))) * Real.exp (-β * t) +
                  (μ / (2 * √(2 * Real.pi))) * Real.exp (-β * t) + (3 / 2) * Real.exp (-β * t) +
                  (|θ| / √(2 * Real.pi)) * Real.exp (-β * t) * (3 / 2) := by
              linarith [h1, h2, h3, h4, h5]
            exact hlin.trans_eq (by ring)
          exact htri.trans hadd
      _ ≤ K₂ * Real.exp (-β * t) := mul_le_mul_of_nonneg_right hK2_le (Real.exp_nonneg _)
      _ ≤ K₁ * t ^ (-(1 / 2 : ℝ)) + K₂ * Real.exp (-β * t) :=
          le_add_of_nonneg_left (mul_nonneg (by dsimp [K₁]; positivity) (Real.rpow_nonneg ht.le _))

private lemma tendsto_riemannSum_Ioi_of_continuous {h : ℝ → ℝ} (hh_int : IntegrableOn h (Ioi 0))
    {C : ℝ} (hC : ∀ t ∈ Ioi (0 : ℝ), |h t| ≤ C)
    {A α : ℝ} (hα : 0 < α) (hA : 0 ≤ A) (hdec : ∀ t : ℝ, 1 ≤ t → |h t| ≤ A * Real.exp (-α * t))
    {K₁ K₂ β : ℝ} (hβ : 0 < β) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hderiv : ∀ t : ℝ, 0 < t → ∃ f', HasDerivAt h f' t ∧
      |f'| ≤ K₁ * t ^ (-(1 / 2 : ℝ)) + K₂ * Real.exp (-β * t)) :
    Tendsto (fun δ : ℝ ↦
      (δ * (∑' n : ℕ, h (((n : ℝ) + 1) * δ)) - ∫ t in Ioi (0 : ℝ), h t) / √δ)
      (𝓝[>] 0) (𝓝 0) := by
  have hC_nn : 0 ≤ C := (abs_nonneg _).trans (hC 1 zero_lt_one)
  let g : ℝ → ℝ := fun s ↦ K₁ * s ^ (-(1 / 2 : ℝ)) + K₂ * Real.exp (-β * s)
  let M : ℝ := 2 * C + K₂ / β + A / α
  have hM_nn : 0 ≤ M := by positivity
  have hB : Tendsto (fun δ : ℝ ↦
      M * √δ + 2 * √2 * K₁ * δ ^ (1 / 4 : ℝ) + (A / α) * (Real.exp (-α / √δ) / √δ) +
        (∫ t in Ioi (1 / √δ), |h t|) / √δ) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun δ : ℝ ↦ M * √δ) (𝓝[>] 0) (𝓝 0) := by
      have hc := ((Real.continuous_sqrt.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))).const_mul M
      simpa using hc
    have h2 : Tendsto (fun δ : ℝ ↦ 2 * √2 * K₁ * δ ^ (1 / 4 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun δ : ℝ ↦ 2 * √2 * K₁ * δ ^ (1 / 4 : ℝ)) := by fun_prop
      have h0 := (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa [Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)] using h0
    have h3 : Tendsto (fun δ : ℝ ↦ (A / α) * (Real.exp (-α / √δ) / √δ)) (𝓝[>] 0) (𝓝 0) := by
      have hsqrt_top : Tendsto (fun δ : ℝ ↦ α / √δ) (𝓝[>] 0) atTop := by
        have h_inv : Tendsto (fun δ : ℝ ↦ (√δ)⁻¹) (𝓝[>] 0) atTop := by
          refine tendsto_inv_nhdsGT_zero.comp ?_
          rw [tendsto_nhdsWithin_iff]
          refine ⟨(Real.continuous_sqrt.continuousAt (x := 0)).tendsto.mono_left
            (nhdsWithin_le_nhds (s := Ioi 0)) |>.trans (by simp), ?_⟩
          filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
          exact Real.sqrt_pos.mpr hδ
        simpa [div_eq_mul_inv] using h_inv.const_mul_atTop hα
      have hlim := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hsqrt_top
      have hconst := hlim.const_mul (A / (α ^ 2))
      rw [mul_zero] at hconst
      refine hconst.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      have hsq : Real.exp (-α / √δ) = Real.exp (-(α / √δ)) := by congr 1; ring
      dsimp only [Function.comp_apply]
      rw [hsq, pow_one]
      field_simp [hα.ne', (Real.sqrt_pos.mpr hδ).ne']
    have h4 : Tendsto (fun δ : ℝ ↦ (∫ t in Ioi (1 / √δ), |h t|) / √δ) (𝓝[>] 0) (𝓝 0) := by
      have hle_exp : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
          |(∫ t in Ioi (1 / √δ), |h t|) / √δ| ≤ (A / α) * (Real.exp (-α / √δ) / √δ) := by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
        have hδ_pos : 0 < δ := hδ.1
        have hR : 1 ≤ 1 / √δ := by
          rw [one_le_div (Real.sqrt_pos.mpr hδ_pos)]; exact Real.sqrt_le_one.mpr hδ.2.le
        have hint_exp : IntegrableOn (fun t : ℝ ↦ A * Real.exp (-α * t)) (Ioi (1 / √δ)) :=
          ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).mono_set
            (Ioi_subset_Ioi (by positivity))).const_mul A
        have hint_le : ∫ t in Ioi (1 / √δ), |h t| ≤ (A / α) * Real.exp (-α / √δ) := by
          have h1 := setIntegral_mono_on
            (IntegrableOn.mono_set hh_int.abs (Ioi_subset_Ioi (by positivity)))
            hint_exp measurableSet_Ioi fun t (ht : 1 / √δ < t) ↦ hdec t (hR.trans ht.le)
          refine h1.trans_eq ?_
          rw [integral_const_mul]
          have hftc := integral_Ioi_of_hasDerivAt_of_tendsto (a := 1 / √δ) (m := 0)
            (f := fun t ↦ -(Real.exp (-α * t) / α))
            (by fun_prop : Continuous fun t ↦ -(Real.exp (-α * t) / α)).continuousWithinAt
            (fun t _ ↦ by
              have h1' := (((hasDerivAt_id' t).const_mul (-α)).exp.div_const α).neg
              convert h1' using 1; field_simp [hα.ne'])
            ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).mono_set
              (Ioi_subset_Ioi (by positivity)))
            (by simpa using (Real.tendsto_exp_atBot.comp
              (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))).div_const α |>.neg)
          rw [hftc, zero_sub, neg_neg, show -α * (1 / √δ) = -α / √δ by ring]; ring
        rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hδ_pos),
          abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ abs_nonneg _)]
        have hdiv := div_le_div_of_nonneg_right hint_le (Real.sqrt_pos.mpr hδ_pos).le
        rwa [mul_div_assoc] at hdiv
      exact squeeze_zero_norm' hle_exp h3
    simpa using ((h1.add h2).add h3).add h4
  refine squeeze_zero_norm' ?_ hB
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / 4)] with δ (hδ : δ ∈ Ioo 0 (1 / 4))
  have hδ_pos : 0 < δ := hδ.1
  have hδ_lt1 : δ < 1 := hδ.2.trans (by norm_num)
  obtain ⟨hh_sum, hI_hs⟩ := riemannSum_Ioi_step_bound hh_int hδ_pos hα hdec
  have hdiff_sum : Summable (fun n : ℕ ↦
      δ * h (((n : ℝ) + 1) * δ) - ∫ t in ((n : ℝ) * δ)..(((n : ℝ) + 1) * δ), h t) :=
    (hh_sum.mul_left δ).sub hI_hs.summable
  have htsum_eq : δ * (∑' n : ℕ, h (((n : ℝ) + 1) * δ)) - ∫ t in Ioi (0 : ℝ), h t =
      ∑' n : ℕ, (δ * h (((n : ℝ) + 1) * δ) -
        ∫ t in ((n : ℝ) * δ)..(((n : ℝ) + 1) * δ), h t) := by
    rw [← tsum_mul_left, ← hI_hs.tsum_eq, ← (hh_sum.mul_left δ).tsum_sub hI_hs.summable]
  let err : ℕ → ℝ := fun n ↦
    |δ * h (((n : ℝ) + 1) * δ) - ∫ t in ((n : ℝ) * δ)..(((n : ℝ) + 1) * δ), h t|
  have herr_bd : ∀ n : ℕ, err n ≤
      δ * |h (((n : ℝ) + 1) * δ)| + |∫ t in ((n : ℝ) * δ)..(((n : ℝ) + 1) * δ), h t| := fun n ↦ by
    dsimp only [err]
    simpa [abs_mul, abs_of_pos hδ_pos] using abs_sub (δ * h (((n : ℝ) + 1) * δ))
      (∫ t in ((n : ℝ) * δ)..(((n : ℝ) + 1) * δ), h t)
  have herr_sum : Summable err :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ abs_sub _ _)
      ((hh_sum.mul_left δ).abs.add hI_hs.summable.abs)
  have herr0 : err 0 ≤ 2 * C * δ := by
    dsimp only [err]
    have h1 : |δ * h ((0 + 1 : ℝ) * δ)| ≤ C * δ := by
      rw [abs_mul, abs_of_pos hδ_pos]
      exact (mul_le_mul_of_nonneg_left (hC _ (show (0 : ℝ) < (0 + 1 : ℝ) * δ by positivity))
        hδ_pos.le).trans_eq (mul_comm _ _)
    have h2 : |∫ t in (0 : ℝ)..((0 + 1 : ℝ) * δ), h t| ≤ C * δ := by
      calc |∫ t in (0 : ℝ)..((0 + 1 : ℝ) * δ), h t|
          ≤ ∫ t in (0 : ℝ)..((0 + 1 : ℝ) * δ), |h t| :=
            intervalIntegral.abs_integral_le_integral_abs (by positivity)
        _ ≤ ∫ _ in (0 : ℝ)..((0 + 1 : ℝ) * δ), C := by
            rw [intervalIntegral.integral_of_le (by positivity),
              intervalIntegral.integral_of_le (by positivity)]
            exact setIntegral_mono_on (IntegrableOn.mono_set hh_int.abs fun t ht ↦ ht.1)
              (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
              fun t ht ↦ hC t ht.1
        _ = C * δ := by simp [mul_comm]
    simpa [Nat.cast_zero, two_mul] using ((abs_sub _ _).trans (add_le_add h1 h2)).trans_eq
      (by ring)
  have herr_succ_pt : ∀ n : ℕ, err (n + 1) ≤ δ ^ 2 * g (((n + 1 : ℕ) : ℝ) * δ) := by
    intro n
    let a : ℝ := ((n + 1 : ℕ) : ℝ) * δ
    let b : ℝ := ((n + 2 : ℕ) : ℝ) * δ
    have ha : 0 < a := by positivity
    have hab : a ≤ b := by dsimp [a, b]; push_cast; nlinarith
    have hstep_le : ∀ t ∈ Icc a b, |h b - h t| ≤ δ * g a := fun t ht ↦ by
      have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
      have hgt_bound : ∀ s ∈ Icc t b, ‖deriv h s‖ ≤ g a := fun s hs ↦ by
        have hs_pos : 0 < s := lt_of_lt_of_le ht_pos hs.1
        obtain ⟨f', hf', hbd⟩ := hderiv s hs_pos
        rw [Real.norm_eq_abs, hf'.deriv]
        have hg_anti : g s ≤ g a := by
          dsimp [g]
          exact add_le_add
            (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos ha (ht.1.trans hs.1) (by norm_num)) hK₁)
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [ht.1, hs.1])) hK₂)
        exact hbd.trans hg_anti
      have hm := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
        (fun s (hs : s ∈ Icc t b) ↦
          (hderiv s (lt_of_lt_of_le ht_pos hs.1)).choose_spec.1.differentiableAt)
        hgt_bound (convex_Icc t b) (left_mem_Icc.mpr ht.2) (right_mem_Icc.mpr ht.2)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)] at hm
      have hba : b - a = δ := by dsimp [a, b]; push_cast; ring
      calc |h b - h t| ≤ g a * (b - t) := hm
        _ ≤ g a * δ :=
            mul_le_mul_of_nonneg_left (by linarith [ht.1, hba]) (by dsimp [g]; positivity)
        _ = δ * g a := mul_comm _ _
    have hsub_eq : δ * h b - ∫ t in a..b, h t = ∫ t in a..b, (h b - h t) := by
      have hint_h : IntervalIntegrable h volume a b :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
          (hh_int.mono_set fun t ht ↦ lt_of_lt_of_le ha ht.1.le)
      rw [intervalIntegral.integral_sub intervalIntegrable_const hint_h,
        intervalIntegral.integral_const, smul_eq_mul,
        show b - a = δ by dsimp [a, b]; push_cast; ring]
    have hb_eq : (((n + 1 : ℕ) : ℝ) + 1) * δ = b := by dsimp [b]; push_cast; ring
    dsimp only [err]
    rw [hb_eq]
    change |δ * h b - ∫ t in a..b, h t| ≤ δ ^ 2 * g a
    rw [hsub_eq]
    calc |∫ t in a..b, (h b - h t)| ≤ ∫ t in a..b, |h b - h t| :=
          intervalIntegral.abs_integral_le_integral_abs hab
      _ ≤ ∫ _ in a..b, (δ * g a) := by
          rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
          exact setIntegral_mono_on ((integrableOn_const (hs := measure_Ioc_lt_top.ne)).sub
            (hh_int.mono_set fun t ht ↦ lt_of_lt_of_le ha ht.1.le)).abs
            (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun t ht ↦
              hstep_le t (Ioc_subset_Icc_self ht)
      _ = δ ^ 2 * g a := by
          rw [intervalIntegral.integral_const, smul_eq_mul,
            show b - a = δ by dsimp [a, b]; push_cast; ring]
          ring
  have herr_step_le : ∀ n : ℕ, err (n + 1) ≤
      δ * ∫ t in ((n : ℝ) * δ)..(((n + 1 : ℕ) : ℝ) * δ), g t := by
    intro n
    have h1 := herr_succ_pt n
    have hle : (n : ℝ) * δ ≤ (((n + 1 : ℕ) : ℝ) * δ) := by push_cast; nlinarith
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn_pos
    · have h2 : δ * g δ ≤ ∫ t in (0 : ℝ)..δ, g t := by
        have hg_ivl : IntervalIntegrable g volume 0 δ := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hδ_pos.le]
          exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hδ_pos.le).mp
            (intervalIntegral.intervalIntegrable_rpow'
              (by norm_num : (-1 : ℝ) < -(1 / 2)))).const_mul K₁
            |>.add ((Continuous.continuousOn (by fun_prop : Continuous fun s : ℝ ↦
              K₂ * Real.exp (-β * s))).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        rw [intervalIntegral.integral_of_le hδ_pos.le]
        calc δ * g δ = ∫ _ in Ioc 0 δ, g δ := by
              rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hδ_pos.le, sub_zero]
          _ ≤ ∫ t in Ioc 0 δ, g t := by
              refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
                ((intervalIntegrable_iff_integrableOn_Ioc_of_le hδ_pos.le).mp hg_ivl)
                measurableSet_Ioc fun t ht ↦ ?_
              dsimp [g]
              exact add_le_add
                (mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_nonpos ht.1 ht.2 (by norm_num)) hK₁)
                (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [ht.2])) hK₂)
      simp only [Nat.cast_zero, zero_add, Nat.cast_one, one_mul, zero_mul] at h1 ⊢
      calc err 1 ≤ δ ^ 2 * g δ := h1
        _ = δ * (δ * g δ) := by ring
        _ ≤ δ * ∫ t in (0 : ℝ)..δ, g t := mul_le_mul_of_nonneg_left h2 hδ_pos.le
    · have ha : 0 < (n : ℝ) * δ := mul_pos (Nat.cast_pos.mpr hn_pos) hδ_pos
      have hg_ivl : IntervalIntegrable g volume ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ) := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
        exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp
          (intervalIntegral.intervalIntegrable_rpow'
            (by norm_num : (-1 : ℝ) < -(1 / 2)))).const_mul K₁
          |>.add ((Continuous.continuousOn (by fun_prop : Continuous fun s : ℝ ↦
            K₂ * Real.exp (-β * s))).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      have h2 : δ * g (((n + 1 : ℕ) : ℝ) * δ) ≤
          ∫ t in ((n : ℝ) * δ)..(((n + 1 : ℕ) : ℝ) * δ), g t := by
        rw [intervalIntegral.integral_of_le hle]
        calc δ * g (((n + 1 : ℕ) : ℝ) * δ)
            = ∫ _ in Ioc ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ),
                g (((n + 1 : ℕ) : ℝ) * δ) := by
              rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hle,
                show ((n + 1 : ℕ) : ℝ) * δ - (n : ℝ) * δ = δ by push_cast; ring]
          _ ≤ ∫ t in Ioc ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ), g t := by
              refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
                ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp hg_ivl)
                measurableSet_Ioc fun t ht ↦ ?_
              dsimp [g]
              exact add_le_add
                (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le ha ht.1.le)
                  ht.2 (by norm_num)) hK₁)
                (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [ht.2])) hK₂)
      calc err (n + 1) ≤ δ ^ 2 * g (((n + 1 : ℕ) : ℝ) * δ) := h1
        _ = δ * (δ * g (((n + 1 : ℕ) : ℝ) * δ)) := by ring
        _ ≤ δ * ∫ t in ((n : ℝ) * δ)..(((n + 1 : ℕ) : ℝ) * δ), g t :=
            mul_le_mul_of_nonneg_left h2 hδ_pos.le
  let N : ℕ := ⌊1 / (δ * √δ)⌋₊ + 1
  have hN1 : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le _)
  have hN_gt : 1 / √δ < (N : ℝ) * δ := by
    have h := Nat.lt_floor_add_one (1 / (δ * √δ))
    have h' := (mul_lt_mul_iff_left₀ hδ_pos).mpr h
    have heq : 1 / (δ * √δ) * δ = 1 / √δ := by
      field_simp [hδ_pos.ne', (Real.sqrt_pos.mpr hδ_pos).ne']
    rw [heq] at h'; dsimp only [N]; push_cast; exact h'
  have hN_le : (N : ℝ) * δ ≤ 1 / √δ + δ := by
    have h := Nat.floor_le (by positivity : 0 ≤ 1 / (δ * √δ))
    have h' := mul_le_mul_of_nonneg_right h hδ_pos.le
    have heq : 1 / (δ * √δ) * δ = 1 / √δ := by
      field_simp [hδ_pos.ne', (Real.sqrt_pos.mpr hδ_pos).ne']
    rw [heq] at h'; dsimp only [N]; push_cast; linarith [h']
  let G : ℝ → ℝ := fun s ↦ 2 * K₁ * √s - (K₂ / β) * Real.exp (-β * s)
  have hG_deriv : ∀ s : ℝ, 0 < s → HasDerivAt G (g s) s := fun s hs ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ 2 * K₁ * √u) (K₁ * s ^ (-(1 / 2 : ℝ))) s := by
      refine ((Real.hasDerivAt_sqrt hs.ne').const_mul (2 * K₁)).congr_deriv ?_
      rw [rpow_neg_half_eq_one_div_sqrt'' hs.le]
      field_simp [(Real.sqrt_pos.mpr hs).ne']
    have h2 : HasDerivAt (fun u : ℝ ↦ (K₂ / β) * Real.exp (-β * u))
        (-K₂ * Real.exp (-β * s)) s := by
      convert (((hasDerivAt_id' s).const_mul (-β)).exp).const_mul (K₂ / β) using 1
      field_simp [hβ.ne']
    convert h1.sub h2 using 1; dsimp [g]; ring
  have hmid_bd : ∑ n ∈ Finset.range (N - 1), err (n + 1) ≤
      δ * (2 * K₁ * √((N : ℝ) * δ) + K₂ / β) := by
    have hg_int_step :
        ∀ n : ℕ, IntervalIntegrable g volume ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ) :=
      fun n ↦ by
        have hab : (n : ℝ) * δ ≤ (((n + 1 : ℕ) : ℝ) * δ) := by push_cast; nlinarith
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
        exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
          (intervalIntegral.intervalIntegrable_rpow'
            (by norm_num : (-1 : ℝ) < -(1 / 2)))).const_mul K₁
          |>.add ((Continuous.continuousOn (by fun_prop : Continuous fun s : ℝ ↦
            K₂ * Real.exp (-β * s))).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    have hterm_g : ∀ n : ℕ, ∫ t in ((n : ℝ) * δ)..(((n + 1 : ℕ) : ℝ) * δ), g t =
        G (((n + 1 : ℕ) : ℝ) * δ) - G ((n : ℝ) * δ) := fun n ↦ by
      have hab : (n : ℝ) * δ ≤ (((n + 1 : ℕ) : ℝ) * δ) := by push_cast; nlinarith
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
        (by unfold G; fun_prop : Continuous G).continuousOn ?_ (hg_int_step n)
      intro s hs; exact hG_deriv s (lt_of_le_of_lt (by positivity) hs.1)
    calc ∑ n ∈ Finset.range (N - 1), err (n + 1)
        ≤ ∑ n ∈ Finset.range (N - 1),
            δ * ∫ t in ((n : ℝ) * δ)..(((n + 1 : ℕ) : ℝ) * δ), g t :=
          Finset.sum_le_sum fun n _ ↦ herr_step_le n
      _ = δ * ∑ n ∈ Finset.range (N - 1), (G (((n + 1 : ℕ) : ℝ) * δ) - G ((n : ℝ) * δ)) := by
          rw [← Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun n _ ↦ hterm_g n
      _ = δ * (G (((N - 1 : ℕ) : ℝ) * δ) - G 0) := by
          have htele := Finset.sum_range_sub (fun k : ℕ ↦ G ((k : ℝ) * δ)) (N - 1)
          simp only [Nat.cast_zero, zero_mul] at htele; rw [htele]
      _ ≤ δ * (2 * K₁ * √((N : ℝ) * δ) + K₂ / β) := by
          gcongr
          have hG_N : G (((N - 1 : ℕ) : ℝ) * δ) ≤ 2 * K₁ * √((N : ℝ) * δ) := by
            dsimp [G]
            have hle : √(((N - 1 : ℕ) : ℝ) * δ) ≤ √((N : ℝ) * δ) :=
              Real.sqrt_le_sqrt (by gcongr; exact_mod_cast Nat.sub_le N 1)
            have hpos_prod : 0 ≤ (K₂ / β) * Real.exp (-β * (((N - 1 : ℕ) : ℝ) * δ)) :=
              mul_nonneg (div_nonneg hK₂ hβ.le) (Real.exp_nonneg _)
            linarith [mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * K₁), hpos_prod]
          have hG_0 : -(K₂ / β) ≤ G 0 := by simp [G]
          linarith
  have htail_bd : ∑' k : ℕ, err (k + N) ≤
      (A / α) * Real.exp (-α / √δ) + ∫ t in Ioi (1 / √δ), |h t| := by
    have ht_sum : Summable (fun k : ℕ ↦ err (k + N)) := (summable_nat_add_iff N).mpr herr_sum
    have h1_sum : Summable (fun k : ℕ ↦ δ * |h ((((k + N : ℕ) : ℝ) + 1) * δ)|) := by
      have : Summable (fun n : ℕ ↦ δ * |h (((n : ℝ) + 1) * δ)|) := (hh_sum.abs).mul_left δ
      simpa [Nat.cast_add] using (summable_nat_add_iff N).mpr this
    have h2_sum : Summable (fun k : ℕ ↦
        ∫ t in (((k + N : ℕ) : ℝ) * δ)..((((k + N : ℕ) : ℝ) + 1) * δ), |h t|) := by
      have hs := hasSum_intervalIntegral_of_nonneg'' hδ_pos (fun t _ ↦ abs_nonneg (h t)) hh_int.abs
      exact (summable_nat_add_iff N).mpr hs.summable
    have hsplit_le : ∀ k : ℕ, err (k + N) ≤
        δ * |h ((((k + N : ℕ) : ℝ) + 1) * δ)| +
          ∫ t in (((k + N : ℕ) : ℝ) * δ)..((((k + N : ℕ) : ℝ) + 1) * δ), |h t| := fun k ↦ by
      have hle : (((k + N : ℕ) : ℝ) * δ) ≤ ((((k + N : ℕ) : ℝ) + 1) * δ) := by nlinarith
      calc err (k + N)
          ≤ δ * |h ((((k + N : ℕ) : ℝ) + 1) * δ)| +
              |∫ t in (((k + N : ℕ) : ℝ) * δ)..((((k + N : ℕ) : ℝ) + 1) * δ), h t| :=
            herr_bd (k + N)
        _ ≤ δ * |h ((((k + N : ℕ) : ℝ) + 1) * δ)| +
              ∫ t in (((k + N : ℕ) : ℝ) * δ)..((((k + N : ℕ) : ℝ) + 1) * δ), |h t| :=
            add_le_add le_rfl (intervalIntegral.abs_integral_le_integral_abs hle)
    have hgeom_sum : Summable (fun k : ℕ ↦
        δ * A * Real.exp (-α / √δ) * (Real.exp (-α * δ)) ^ (k + 1)) :=
      ((summable_geometric_of_lt_one (Real.exp_nonneg _)
        (Real.exp_lt_one_iff.mpr (by nlinarith))).comp_injective Nat.succ_injective).mul_left _
    have hs1 : ∑' k : ℕ, δ * |h ((((k + N : ℕ) : ℝ) + 1) * δ)| ≤
        (A / α) * Real.exp (-α / √δ) := by
      have hle_k : ∀ k : ℕ, δ * |h ((((k + N : ℕ) : ℝ) + 1) * δ)| ≤
          δ * A * Real.exp (-α / √δ) * (Real.exp (-α * δ)) ^ (k + 1) := fun k ↦ by
        have h1 : 1 ≤ ((((k + N : ℕ) : ℝ) + 1) * δ) := by
          have h1_le_sqrt : 1 ≤ 1 / √δ := by
            rw [one_le_div (Real.sqrt_pos.mpr hδ_pos)]; exact Real.sqrt_le_one.mpr hδ_lt1.le
          have : (N : ℝ) ≤ ((k + N : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left N k
          nlinarith
        have hR_le : 1 / √δ + ((k : ℝ) + 1) * δ ≤ ((((k + N : ℕ) : ℝ) + 1) * δ) := by
          push_cast; linarith [hN_gt]
        calc δ * |h ((((k + N : ℕ) : ℝ) + 1) * δ)|
            ≤ δ * (A * Real.exp (-α * ((((k + N : ℕ) : ℝ) + 1) * δ))) :=
              mul_le_mul_of_nonneg_left (hdec _ h1) hδ_pos.le
          _ ≤ δ * (A * Real.exp (-α * (1 / √δ + ((k : ℝ) + 1) * δ))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [hR_le, hα])) hA)
                hδ_pos.le
          _ = δ * A * Real.exp (-α / √δ) * (Real.exp (-α * δ)) ^ (k + 1) := by
              rw [← exp_natCast_mul, show -α * (1 / √δ + ((k : ℝ) + 1) * δ) =
                -α / √δ + (k + 1 : ℕ) * (-α * δ) by push_cast; ring, Real.exp_add]
              ring
      have hts : ∑' k : ℕ, (Real.exp (-α * δ)) ^ (k + 1) =
          Real.exp (-α * δ) / (1 - Real.exp (-α * δ)) := by
        simp_rw [pow_succ']
        rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_nonneg _)
          (Real.exp_lt_one_iff.mpr (by nlinarith only [hα, hδ_pos])), div_eq_mul_inv]
      calc ∑' k : ℕ, δ * |h ((((k + N : ℕ) : ℝ) + 1) * δ)|
          ≤ ∑' k : ℕ, δ * A * Real.exp (-α / √δ) * (Real.exp (-α * δ)) ^ (k + 1) :=
            h1_sum.tsum_le_tsum hle_k hgeom_sum
        _ = δ * A * Real.exp (-α / √δ) * (Real.exp (-α * δ) / (1 - Real.exp (-α * δ))) := by
            rw [tsum_mul_left, hts]
        _ ≤ (A / α) * Real.exp (-α / √δ) := by
            have h1_sub : α * δ * Real.exp (-α * δ) ≤ 1 - Real.exp (-α * δ) := by
              have hle := Real.add_one_le_exp (α * δ)
              have hexp_mul : Real.exp (α * δ) * Real.exp (-α * δ) = 1 := by
                rw [← Real.exp_add, show α * δ + -α * δ = 0 by ring, Real.exp_zero]
              nlinarith only [hle, hexp_mul, Real.exp_pos (-α * δ)]
            have hpos1 : 0 < 1 - Real.exp (-α * δ) :=
              sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith only [hα, hδ_pos]))
            have hdiv_le : δ * Real.exp (-α * δ) / (1 - Real.exp (-α * δ)) ≤ 1 / α := by
              rw [div_le_div_iff₀ hpos1 hα]; linarith
            calc δ * A * Real.exp (-α / √δ) * (Real.exp (-α * δ) / (1 - Real.exp (-α * δ)))
                = A * Real.exp (-α / √δ) *
                    (δ * Real.exp (-α * δ) / (1 - Real.exp (-α * δ))) := by ring
              _ ≤ A * Real.exp (-α / √δ) * (1 / α) :=
                  mul_le_mul_of_nonneg_left hdiv_le (mul_nonneg hA (Real.exp_nonneg _))
              _ = (A / α) * Real.exp (-α / √δ) := by ring
    have hs2 : ∑' k : ℕ, ∫ t in (((k + N : ℕ) : ℝ) * δ)..((((k + N : ℕ) : ℝ) + 1) * δ), |h t| ≤
        ∫ t in Ioi (1 / √δ), |h t| := by
      have h_adj : ∀ M : ℕ, (∑ k ∈ Finset.range M,
          ∫ t in (((k + N : ℕ) : ℝ) * δ)..((((k + N : ℕ) : ℝ) + 1) * δ), |h t|) =
          ∫ t in ((N : ℝ) * δ)..(((M + N : ℕ) : ℝ) * δ), |h t| := fun M ↦ by
        have hint_ivl : ∀ a b : ℝ, 0 ≤ a → a ≤ b → IntervalIntegrable (fun t ↦ |h t|) volume a b :=
          fun a b ha hab ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
            (IntegrableOn.mono_set hh_int.abs fun t ht ↦ lt_of_le_of_lt ha ht.1)
        induction M with
        | zero => simp
        | succ M ih =>
          rw [Finset.sum_range_succ, ih, show ((M + 1 + N : ℕ) : ℝ) = ((M + N : ℕ) : ℝ) + 1 by
            push_cast; ring]
          exact intervalIntegral.integral_add_adjacent_intervals
            (hint_ivl ((N : ℝ) * δ) (((M + N : ℕ) : ℝ) * δ) (by positivity)
              (by gcongr; exact_mod_cast Nat.le_add_left N M))
            (hint_ivl (((M + N : ℕ) : ℝ) * δ) ((((M + N : ℕ) : ℝ) + 1) * δ) (by positivity)
              (by nlinarith))
      have hbd_partial : ∀ M : ℕ, (∑ k ∈ Finset.range M,
          ∫ t in (((k + N : ℕ) : ℝ) * δ)..((((k + N : ℕ) : ℝ) + 1) * δ), |h t|) ≤
          ∫ t in Ioi (1 / √δ), |h t| := fun M ↦ by
        rw [h_adj M]
        have hle : (N : ℝ) * δ ≤ ((M + N : ℕ) : ℝ) * δ := by
          gcongr; exact_mod_cast Nat.le_add_left N M
        rw [intervalIntegral.integral_of_le hle]
        exact setIntegral_mono_set
          (IntegrableOn.mono_set hh_int.abs (Ioi_subset_Ioi (by positivity)))
          (ae_of_all _ fun _ ↦ abs_nonneg _)
          ((Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hN_gt.le)).eventuallySubset)
      refine h2_sum.tsum_le_of_sum_le fun s ↦ ?_
      have hsub : s ⊆ Finset.range (s.sup id + 1) := fun k hk ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
        intervalIntegral.integral_nonneg (by nlinarith) fun _ _ ↦ abs_nonneg _).trans
        (hbd_partial (s.sup id + 1))
    calc ∑' k : ℕ, err (k + N)
        ≤ ∑' k : ℕ, (δ * |h ((((k + N : ℕ) : ℝ) + 1) * δ)| +
            ∫ t in (((k + N : ℕ) : ℝ) * δ)..((((k + N : ℕ) : ℝ) + 1) * δ), |h t|) :=
          ht_sum.tsum_le_tsum hsplit_le (h1_sum.add h2_sum)
      _ = (∑' k : ℕ, δ * |h ((((k + N : ℕ) : ℝ) + 1) * δ)|) +
            ∑' k : ℕ, ∫ t in (((k + N : ℕ) : ℝ) * δ)..((((k + N : ℕ) : ℝ) + 1) * δ), |h t| :=
          h1_sum.tsum_add h2_sum
      _ ≤ (A / α) * Real.exp (-α / √δ) + ∫ t in Ioi (1 / √δ), |h t| := add_le_add hs1 hs2
  have hsplit_err : ∑' n : ℕ, err n =
      err 0 + (∑ n ∈ Finset.range (N - 1), err (n + 1)) + ∑' k : ℕ, err (k + N) := by
    have hk : (∑ n ∈ Finset.range N, err n) =
        err 0 + ∑ n ∈ Finset.range (N - 1), err (n + 1) := by
      rw [← Nat.sub_add_cancel hN1, Finset.sum_range_succ']
      exact add_comm _ _
    rw [← herr_sum.sum_add_tsum_nat_add N, hk]
  have hsqrt_N_le : √((N : ℝ) * δ) ≤ √2 * δ ^ (-(1 / 4 : ℝ)) := by
    have hδ_le_1sqrt : δ ≤ 1 / √δ := by
      have hsq : √δ ≤ 1 := Real.sqrt_le_one.mpr hδ_lt1.le
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hδ_pos)]
      nlinarith only [hsq, Real.mul_self_sqrt hδ_pos.le, Real.sqrt_nonneg δ]
    have hN_le2 : (N : ℝ) * δ ≤ 2 / √δ := by
      calc (N : ℝ) * δ ≤ 1 / √δ + δ := hN_le
        _ ≤ 1 / √δ + 1 / √δ := add_le_add le_rfl hδ_le_1sqrt
        _ = 2 / √δ := by ring
    calc √((N : ℝ) * δ) ≤ √(2 / √δ) := Real.sqrt_le_sqrt hN_le2
      _ = √2 * (√(√δ))⁻¹ := by rw [Real.sqrt_div zero_le_two, div_eq_mul_inv]
      _ = √2 * δ ^ (-(1 / 4 : ℝ)) := by
          simp_rw [Real.sqrt_eq_rpow]
          rw [← Real.rpow_mul hδ_pos.le, ← Real.rpow_neg hδ_pos.le]; norm_num
  have htsum_abs_le : |δ * (∑' n : ℕ, h (((n : ℝ) + 1) * δ)) - ∫ t in Ioi (0 : ℝ), h t| ≤
      ∑' n : ℕ, err n := by
    rw [htsum_eq]
    simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hdiff_sum.norm
  have hδ_mul_rpow : δ * (√2 * δ ^ (-(1 / 4 : ℝ))) / √δ = √2 * δ ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow δ, div_eq_mul_inv, ← Real.rpow_neg hδ_pos.le]
    nth_rw 1 [← Real.rpow_one δ]
    calc δ ^ (1 : ℝ) * (√2 * δ ^ (-(1 / 4 : ℝ))) * δ ^ (-(1 / 2 : ℝ))
        = √2 * (δ ^ (1 : ℝ) * δ ^ (-(1 / 4 : ℝ)) * δ ^ (-(1 / 2 : ℝ))) := by ring
      _ = √2 * δ ^ (1 + -(1 / 4 : ℝ) + -(1 / 2 : ℝ)) := by
          rw [← Real.rpow_add hδ_pos, ← Real.rpow_add hδ_pos]
      _ = √2 * δ ^ (1 / 4 : ℝ) := by norm_num
  have herr_bd_final : ∑' n : ℕ, err n ≤
      (2 * C + K₂ / β) * δ + 2 * K₁ * (δ * (√2 * δ ^ (-(1 / 4 : ℝ)))) +
        (A / α) * Real.exp (-α / √δ) + ∫ t in Ioi (1 / √δ), |h t| := by
    rw [hsplit_err]
    have hmid' : ∑ n ∈ Finset.range (N - 1), err (n + 1) ≤
        δ * (2 * K₁ * (√2 * δ ^ (-(1 / 4 : ℝ))) + K₂ / β) :=
      hmid_bd.trans (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left hsqrt_N_le (by positivity)) le_rfl) hδ_pos.le)
    linarith [herr0, hmid', htail_bd]
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.sqrt_pos.mpr hδ_pos)]
  have hsqrt_pos : 0 < √δ := Real.sqrt_pos.mpr hδ_pos
  have h1 := div_le_div_of_nonneg_right (htsum_abs_le.trans herr_bd_final) hsqrt_pos.le
  refine h1.trans ?_
  have hA_le_M : 2 * C + K₂ / β ≤ M := by dsimp [M]; linarith [div_nonneg hA hα.le]
  have hdiv_M : (2 * C + K₂ / β) * δ / √δ ≤ M * √δ := by
    have heq : (2 * C + K₂ / β) * δ / √δ = (2 * C + K₂ / β) * √δ := by
      nth_rw 1 [← Real.mul_self_sqrt hδ_pos.le]
      field_simp [hsqrt_pos.ne']
    rw [heq]; exact mul_le_mul_of_nonneg_right hA_le_M hsqrt_pos.le
  have hdiv_K1 :
      2 * K₁ * (δ * (√2 * δ ^ (-(1 / 4 : ℝ)))) / √δ = 2 * √2 * K₁ * δ ^ (1 / 4 : ℝ) := by
    rw [mul_div_assoc, hδ_mul_rpow]; ring
  calc ((2 * C + K₂ / β) * δ + 2 * K₁ * (δ * (√2 * δ ^ (-(1 / 4 : ℝ)))) +
        (A / α) * Real.exp (-α / √δ) + ∫ t in Ioi (1 / √δ), |h t|) / √δ
      = (2 * C + K₂ / β) * δ / √δ +
          2 * K₁ * (δ * (√2 * δ ^ (-(1 / 4 : ℝ)))) / √δ +
          (A / α) * (Real.exp (-α / √δ) / √δ) +
          (∫ t in Ioi (1 / √δ), |h t|) / √δ := by ring
    _ ≤ M * √δ + 2 * √2 * K₁ * δ ^ (1 / 4 : ℝ) + (A / α) * (Real.exp (-α / √δ) / √δ) +
          (∫ t in Ioi (1 / √δ), |h t|) / √δ := by rw [hdiv_K1]; linarith [hdiv_M]

/-- **Siegmund square-root log-MGF asymptotic**: for `0 < μ` and `θ < 2 * μ`,
$(\mathrm{gaussianWalkLogMGF}(\theta, \mu, \delta) - \log\frac{2\mu}{2\mu - \theta}) /
\sqrt{\delta} \to -\theta\,(\mathrm{siegmundZetaConst} / \sqrt{2})$ as $\delta \to 0^+$. -/
theorem tendsto_gaussianWalkLogMGF_sub_div_sqrt {θ μ : ℝ} (hμ : 0 < μ) (hθ : θ < 2 * μ) :
    Tendsto (fun δ : ℝ ↦
        (gaussianWalkLogMGF θ μ δ - Real.log (2 * μ / (2 * μ - θ))) / √δ)
      (𝓝[>] 0) (𝓝 (-θ * (siegmundZetaConst / √2))) := by
  let h : ℝ → ℝ := fun t ↦ gaussianWalkTerm θ μ t / t -
    (θ / √(2 * Real.pi)) * Real.exp (-t) * t ^ (-(1 / 2 : ℝ))
  have hh_int : IntegrableOn h (Ioi 0) := integrableOn_gaussianWalkTerm_div_sub_kernel hμ hθ
  have hI_split : ∫ t in Ioi (0 : ℝ), h t = Real.log (2 * μ / (2 * μ - θ)) - θ / √2 := by
    have hbase : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t ^ (-(1 / 2 : ℝ))) (Ioi 0) :=
      (integrableOn_rpow_neg_half_mul_exp_neg_mul_Ioi one_pos).congr_fun
        (fun _ _ ↦ by dsimp only; rw [neg_one_mul, mul_comm]) measurableSet_Ioi
    have h2 : IntegrableOn (fun t : ℝ ↦ (θ / √(2 * Real.pi)) * Real.exp (-t) * t ^ (-(1 / 2 : ℝ)))
        (Ioi 0) := (hbase.const_mul (θ / √(2 * Real.pi))).congr (ae_of_all _ fun _ ↦ by ring)
    rw [integral_sub (integrableOn_gaussianWalkTerm_div hμ hθ) h2,
      integral_gaussianWalkTerm_div_eq_log hμ hθ]
    congr 1
    calc ∫ t in Ioi (0 : ℝ), (θ / √(2 * Real.pi)) * Real.exp (-t) * t ^ (-(1 / 2 : ℝ))
        = (θ / √(2 * Real.pi)) * ∫ t in Ioi (0 : ℝ), Real.exp (-1 * t) * t ^ (-(1 / 2 : ℝ)) := by
          rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi
            fun t _ ↦ by simp [mul_assoc]
      _ = (θ / √(2 * Real.pi)) * √Real.pi := by
          rw [integral_exp_neg_mul_rpow_neg_half'' one_pos, div_one]
      _ = θ / √2 := by
          rw [Real.sqrt_mul zero_le_two]
          field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr two_pos).ne']
  obtain ⟨C, hC⟩ := abs_gaussianWalkTerm_div_sub_kernel_le_const hμ hθ
  obtain ⟨A, α, hα, hA, hdec⟩ := abs_gaussianWalkTerm_div_sub_kernel_decay hμ hθ
  obtain ⟨K₁, K₂, β, hβ, hK₁, hK₂, hderiv⟩ := abs_deriv_gaussianWalkTerm_div_sub_kernel_le hμ hθ
  have hriem := tendsto_riemannSum_Ioi_of_continuous hh_int hC hα hA hdec hβ hK₁ hK₂ hderiv
  have hzeta := tendsto_tsum_exp_mul_rpow_neg_half_sub_sqrt_pi_div.const_mul (θ / √(2 * Real.pi))
  have hconst_eq :
      (θ / √(2 * Real.pi)) * (riemannZeta (1 / 2)).re = -θ * (siegmundZetaConst / √2) := by
    rw [siegmundZetaConst_def, Real.sqrt_mul zero_le_two]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr two_pos).ne']
  rw [hconst_eq] at hzeta
  have hcomb := hriem.add hzeta
  rw [zero_add] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  have hg_sum := summable_one_div_mul_gaussianWalkTerm hμ hδ hθ
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hsqrt2pi_pos : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr h2pi_pos
  have hk_sum : Summable (fun n : ℕ ↦
      (θ / √(2 * Real.pi)) * Real.exp (-((n : ℝ) + 1) * δ) *
        (((n : ℝ) + 1) * δ) ^ (-(1 / 2 : ℝ))) := by
    have hgeom : Summable (fun n : ℕ ↦ (|θ| / √(2 * Real.pi)) * δ ^ (-(1 / 2 : ℝ)) *
        (Real.exp (-δ)) ^ (n + 1)) :=
      ((summable_geometric_of_lt_one (Real.exp_nonneg _)
        (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hδ))).comp_injective Nat.succ_injective).mul_left _
    refine Summable.of_norm_bounded hgeom fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_of_pos hsqrt2pi_pos,
      abs_of_nonneg (Real.exp_nonneg _), abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
      Real.mul_rpow (by positivity) hδ.le,
      show Real.exp (-((n : ℝ) + 1) * δ) = (Real.exp (-δ)) ^ (n + 1) by
        rw [← exp_natCast_mul]; congr 1; push_cast; ring]
    have hrle : ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num)
    calc |θ| / √(2 * Real.pi) * (Real.exp (-δ)) ^ (n + 1) *
          (((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * δ ^ (-(1 / 2 : ℝ)))
        ≤ |θ| / √(2 * Real.pi) * (Real.exp (-δ)) ^ (n + 1) * (1 * δ ^ (-(1 / 2 : ℝ))) := by gcongr
      _ = |θ| / √(2 * Real.pi) * δ ^ (-(1 / 2 : ℝ)) * (Real.exp (-δ)) ^ (n + 1) := by ring
  have h1_sum : Summable (fun n : ℕ ↦
      gaussianWalkTerm θ μ (((n : ℝ) + 1) * δ) / (((n : ℝ) + 1) * δ)) :=
    (hg_sum.mul_left (1 / δ)).congr fun n ↦ by
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hn, hδ.ne']
  have htsum_sub : ∑' n : ℕ, h (((n : ℝ) + 1) * δ) =
      (∑' n : ℕ, gaussianWalkTerm θ μ (((n : ℝ) + 1) * δ) / (((n : ℝ) + 1) * δ)) -
      ∑' n : ℕ, (θ / √(2 * Real.pi)) * Real.exp (-((n : ℝ) + 1) * δ) *
        (((n : ℝ) + 1) * δ) ^ (-(1 / 2 : ℝ)) := by
    rw [show (fun n : ℕ ↦ h (((n : ℝ) + 1) * δ)) = fun n : ℕ ↦
        gaussianWalkTerm θ μ (((n : ℝ) + 1) * δ) / (((n : ℝ) + 1) * δ) -
        (θ / √(2 * Real.pi)) * Real.exp (-((n : ℝ) + 1) * δ) *
          (((n : ℝ) + 1) * δ) ^ (-(1 / 2 : ℝ)) by
      ext n; dsimp only [h]; rw [neg_mul]]
    exact h1_sum.tsum_sub hk_sum
  have htsum_g : δ * ∑' n : ℕ, gaussianWalkTerm θ μ (((n : ℝ) + 1) * δ) / (((n : ℝ) + 1) * δ) =
      gaussianWalkLogMGF θ μ δ := by
    rw [← tsum_mul_left, gaussianWalkLogMGF_def]
    refine tsum_congr fun n ↦ ?_
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn, hδ.ne']
  have htsum_k : ∑' n : ℕ, (θ / √(2 * Real.pi)) * Real.exp (-((n : ℝ) + 1) * δ) *
      (((n : ℝ) + 1) * δ) ^ (-(1 / 2 : ℝ)) =
      (θ / (√(2 * Real.pi) * √δ)) *
        ∑' n : ℕ, Real.exp (-((n : ℝ) + 1) * δ) * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [Real.mul_rpow (by positivity) hδ.le, rpow_neg_half_eq_one_div_sqrt'' hδ.le]
    field_simp [hsqrt2pi_pos.ne', (Real.sqrt_pos.mpr hδ).ne']
  have hsqrt_pi : √(Real.pi / δ) = √Real.pi / √δ := Real.sqrt_div Real.pi_pos.le δ
  have hsqrt_2pi : √(2 * Real.pi) = √2 * √Real.pi := Real.sqrt_mul zero_le_two Real.pi
  rw [htsum_sub, mul_sub, htsum_g, htsum_k, hI_split, hsqrt_pi, hsqrt_2pi]
  set S := ∑' n : ℕ, Real.exp (-((n : ℝ) + 1) * δ) * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))
  field_simp [(Real.sqrt_pos.mpr hδ).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne',
    (Real.sqrt_pos.mpr two_pos).ne']
  have hsq_δ : √δ * √δ = δ := Real.mul_self_sqrt hδ.le
  rw [show θ * √δ * (√δ * S - √Real.pi) = θ * S * (√δ * √δ) - θ * √Real.pi * √δ by ring,
    hsq_δ]
  ring

/-- **Siegmund square-root MGF asymptotic**: for `0 < μ` and `θ < 2 * μ`,
$\frac{\frac{2\mu}{2\mu - \theta} - \mathrm{gaussianWalkMGF}(\theta, \mu, \delta)}{\sqrt{\delta}}
\to \theta\,\frac{\mathrm{siegmundZetaConst}}{\sqrt{2}}\,\frac{2\mu}{2\mu - \theta}$ as
$\delta \to 0^+$. -/
theorem tendsto_gaussianWalkMGF_sub_div_sqrt {θ μ : ℝ} (hμ : 0 < μ) (hθ : θ < 2 * μ) :
    Tendsto (fun δ : ℝ ↦
        (2 * μ / (2 * μ - θ) - gaussianWalkMGF θ μ δ) / √δ)
      (𝓝[>] 0) (𝓝 (θ * (siegmundZetaConst / √2) * (2 * μ / (2 * μ - θ)))) := by
  let L : ℝ := 2 * μ / (2 * μ - θ)
  have hL_pos : 0 < L := div_pos (by linarith) (sub_pos.mpr hθ)
  have hlog := tendsto_gaussianWalkLogMGF_sub_div_sqrt hμ hθ
  have hsqrt_0 : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc := (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using hc
  have hlog_lim : Tendsto (fun δ : ℝ ↦ gaussianWalkLogMGF θ μ δ) (𝓝[>] 0) (𝓝 (Real.log L)) := by
    have hmul := (hlog.mul hsqrt_0).add_const (Real.log L)
    rw [mul_zero, zero_add] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr hδ).ne', sub_add_cancel]
  have hexp_d : HasDerivAt Real.exp L (Real.log L) := by
    simpa [Real.exp_log hL_pos] using Real.hasDerivAt_exp (Real.log L)
  let q : ℝ → ℝ := fun y ↦ if y = Real.log L then L else (Real.exp y - L) / (y - Real.log L)
  have hq_lim : Tendsto q (𝓝 (Real.log L)) (𝓝 L) := by
    have hslope : Tendsto (slope Real.exp (Real.log L)) (𝓝[≠] Real.log L) (𝓝 L) :=
      hasDerivAt_iff_tendsto_slope.mp hexp_d
    have hcont : ContinuousAt (Function.update (slope Real.exp (Real.log L)) (Real.log L) L)
        (Real.log L) := continuousAt_update_same.mpr hslope
    have htend := hcont.tendsto
    rw [Function.update_self] at htend
    refine htend.congr fun y ↦ ?_
    by_cases hy : y = Real.log L
    · simp [q, hy]
    · simp [q, hy, slope_def_field, Real.exp_log hL_pos]
  have hprod := (hq_lim.comp hlog_lim).mul hlog
  have hneg := hprod.neg
  have htarget : -(L * (-θ * (siegmundZetaConst / √2))) =
      θ * (siegmundZetaConst / √2) * L := by ring
  rw [htarget] at hneg
  refine hneg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  rw [gaussianWalkMGF_def]
  change -(q (gaussianWalkLogMGF θ μ δ) *
      ((gaussianWalkLogMGF θ μ δ - Real.log L) / √δ)) =
    (L - Real.exp (gaussianWalkLogMGF θ μ δ)) / √δ
  by_cases hy : gaussianWalkLogMGF θ μ δ = Real.log L
  · simp [q, hy, Real.exp_log hL_pos]
  · simp only [q, hy, ↓reduceIte]
    have hne : gaussianWalkLogMGF θ μ δ - Real.log L ≠ 0 := sub_ne_zero.mpr hy
    field_simp [hne, (Real.sqrt_pos.mpr hδ).ne']; ring

end SiegmundAsymptotics

end PaperLib.ProbabilityTheory
