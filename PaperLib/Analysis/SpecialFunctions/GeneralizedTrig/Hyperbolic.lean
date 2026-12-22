module

public import PaperLib.Analysis.SpecialFunctions.GeneralizedTrig.Basic
public import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# Generalized Hyperbolic Functions

Foundational analytic theory of the two-parameter generalized hyperbolic functions
$\mathrm{arsinh}_{p,q}$, $\sinh_{p,q}$, and $\cosh_{p,q}$ for parameters $q > 0$ and
$p > q / (q + 1)$, where $r = \mathrm{dualParam}\ p\ q = pq / (pq + p - q)$ governs the finite or
infinite half-period $\pi_{r,q} / 2$.

## Main declarations

* `GeneralizedTrig.arsinhPQ`, `GeneralizedTrig.arsinhPQ_def`, `GeneralizedTrig.arsinhPQ_zero`,
  `GeneralizedTrig.arsinhPQ_neg`, `GeneralizedTrig.intervalIntegrable_one_add_abs_rpow`,
  `GeneralizedTrig.hasDerivAt_arsinhPQ`, `GeneralizedTrig.continuous_arsinhPQ`,
  `GeneralizedTrig.strictMono_arsinhPQ`: two-parameter generalized inverse hyperbolic sine and
  its basic calculus.
* `GeneralizedTrig.arsinhPQ_eq_arcsinPQ_dualParam`, `GeneralizedTrig.tendsto_arsinhPQ_atTop_of_lt`,
  `GeneralizedTrig.tendsto_arsinhPQ_atBot_of_lt`, `GeneralizedTrig.tendsto_arsinhPQ_atTop_of_le`,
  `GeneralizedTrig.tendsto_arsinhPQ_atBot_of_le`, `GeneralizedTrig.integrableOn_one_add_rpow_Ioi`,
  `GeneralizedTrig.integral_one_add_rpow_Ioi`, `GeneralizedTrig.bijOn_arsinhPQ`,
  `GeneralizedTrig.bijOn_arsinhPQ_Ici`: integral range transformation, asymptotic limits,
  improper integral evaluation, and unified bijectivity onto the dual open half-period.
* `GeneralizedTrig.sinhPQ`, `GeneralizedTrig.sinhPQ_def`, `GeneralizedTrig.coshPQ`,
  `GeneralizedTrig.coshPQ_def`, `GeneralizedTrig.arsinhPQ_sinhPQ_of_abs_lt`,
  `GeneralizedTrig.sinhPQ_arsinhPQ`, `GeneralizedTrig.strictMonoOn_sinhPQ_halfPeriod`,
  `GeneralizedTrig.sinhPQ_zero`, `GeneralizedTrig.sinhPQ_neg`,
  `GeneralizedTrig.sinhPQ_nonneg_of_mem_halfPeriod`,
  `GeneralizedTrig.sinhPQ_pos_of_mem_halfPeriod`, `GeneralizedTrig.continuousOn_sinhPQ_abs_lt`,
  `GeneralizedTrig.hasDerivAt_sinhPQ_of_abs_lt`,
  `GeneralizedTrig.coshPQ_eq_one_add_abs_sinhPQ_rpow`,
  `GeneralizedTrig.coshPQ_pos_of_abs_lt`, `GeneralizedTrig.coshPQ_zero`,
  `GeneralizedTrig.coshPQ_neg`, `GeneralizedTrig.continuousOn_coshPQ_abs_lt`,
  `GeneralizedTrig.coshPQ_rpow_sub_abs_sinhPQ_rpow`,
  `GeneralizedTrig.coshPQ_rpow_sub_sinhPQ_rpow`, `GeneralizedTrig.hasDerivAt_coshPQ_of_abs_lt`,
  `GeneralizedTrig.hasDerivAt_signedPower_coshPQ_of_abs_lt`,
  `GeneralizedTrig.eq_sinhPQ_of_halfLinearODE`: generalized hyperbolic sine and cosine,
  hyperbolic Pythagorean identity, half-linear ODE, and IVP uniqueness.
* `GeneralizedTrig.arsinhPQ_two_two`, `GeneralizedTrig.sinhPQ_two_two`,
  `GeneralizedTrig.coshPQ_two_two`, `GeneralizedTrig.arsinhPQ_one_two`,
  `GeneralizedTrig.sinhPQ_one_two`, `GeneralizedTrig.coshPQ_one_two`,
  `GeneralizedTrig.sinPQ_div_lt_one`: classical hyperbolic and circular specializations and the
  elementary bound $\sin_{p,q}(x) < x$.

## References

* Hiroki Miyakawa, Shingo Takeuchi, *Applications of a duality between generalized trigonometric
  and hyperbolic functions*, arXiv:2011.06834 (2020) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set TauCeti.Manifold
open scoped Topology

namespace GeneralizedTrig

/-! ### Private algebraic and calculus helpers -/

private lemma continuous_one_add_abs_rpow (p : ℝ) {q : ℝ} (hq : 0 < q) :
    Continuous fun s : ℝ ↦ (1 + |s| ^ q) ^ (-(1 / p)) :=
  (continuous_const.add (continuous_abs.rpow_const fun _ ↦ Or.inr hq.le)).rpow_const
    fun s ↦ Or.inl (add_pos_of_pos_of_nonneg zero_lt_one (rpow_nonneg (abs_nonneg s) q)).ne'

private lemma hypDualFwd_abs_rpow {q : ℝ} (hq : 0 < q) (y : ℝ) :
    |y * (1 + |y| ^ q) ^ (-(1 / q))| ^ q = |y| ^ q / (1 + |y| ^ q) := by
  have h1y : 0 < 1 + |y| ^ q := by positivity
  rw [abs_mul, abs_of_nonneg (rpow_nonneg h1y.le _), mul_rpow (abs_nonneg y)
    (rpow_nonneg h1y.le _), ← rpow_mul h1y.le,
    show -(1 / q) * q = -1 by field_simp [hq.ne'], rpow_neg_one, div_eq_mul_inv]

private lemma one_sub_hypDualFwd_abs_rpow {q : ℝ} (hq : 0 < q) (y : ℝ) :
    1 - |y * (1 + |y| ^ q) ^ (-(1 / q))| ^ q = (1 + |y| ^ q)⁻¹ := by
  have h1y : 0 < 1 + |y| ^ q := by positivity
  rw [hypDualFwd_abs_rpow hq y, one_sub_div h1y.ne', add_sub_cancel_right, one_div]

private lemma hypDualFwd_mem_Ioo {q : ℝ} (hq : 0 < q) (y : ℝ) :
    y * (1 + |y| ^ q) ^ (-(1 / q)) ∈ Ioo (-1 : ℝ) 1 := by
  have h1y : 0 < 1 + |y| ^ q := by positivity
  have hsub := one_sub_hypDualFwd_abs_rpow hq y
  have hinv : 0 < (1 + |y| ^ q)⁻¹ := inv_pos.mpr h1y
  have hlt : |y * (1 + |y| ^ q) ^ (-(1 / q))| ^ q < 1 := by linarith
  refine abs_lt.mp ?_; by_contra hge; push Not at hge; linarith [one_le_rpow hge hq.le]

private lemma hypDualInv_left_inv {q : ℝ} (hq : 0 < q) (y : ℝ) :
    (y * (1 + |y| ^ q) ^ (-(1 / q))) *
        (1 - |y * (1 + |y| ^ q) ^ (-(1 / q))| ^ q) ^ (-(1 / q)) = y := by
  have h1y : 0 < 1 + |y| ^ q := by positivity
  rw [one_sub_hypDualFwd_abs_rpow hq y, inv_rpow h1y.le, ← rpow_neg h1y.le, neg_neg, mul_assoc,
    ← rpow_add h1y, neg_add_cancel, rpow_zero, mul_one]

private lemma hypDualInv_right_inv {q : ℝ} (hq : 0 < q) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    (t * (1 - |t| ^ q) ^ (-(1 / q))) *
        (1 + |t * (1 - |t| ^ q) ^ (-(1 / q))| ^ q) ^ (-(1 / q)) = t := by
  have htq : |t| ^ q < 1 := by simpa [one_rpow] using rpow_lt_rpow (abs_nonneg t) (abs_lt.mpr ht) hq
  have h1t : 0 < 1 - |t| ^ q := by linarith
  have habs_q : |t * (1 - |t| ^ q) ^ (-(1 / q))| ^ q = |t| ^ q / (1 - |t| ^ q) := by
    rw [abs_mul, abs_of_nonneg (rpow_nonneg h1t.le _), mul_rpow (abs_nonneg t)
      (rpow_nonneg h1t.le _), ← rpow_mul h1t.le,
      show -(1 / q) * q = -1 by field_simp [hq.ne'], rpow_neg_one, div_eq_mul_inv]
  have h1add : 1 + |t * (1 - |t| ^ q) ^ (-(1 / q))| ^ q = (1 - |t| ^ q)⁻¹ := by
    rw [habs_q, one_add_div h1t.ne', sub_add_cancel, one_div]
  rw [h1add, inv_rpow h1t.le, ← rpow_neg h1t.le, neg_neg, mul_assoc, ← rpow_add h1t,
    neg_add_cancel, rpow_zero, mul_one]

private lemma bijOn_hypDualFwd {q : ℝ} (hq : 0 < q) :
    BijOn (fun y : ℝ ↦ y * (1 + |y| ^ q) ^ (-(1 / q))) univ (Ioo (-1) 1) :=
  ⟨fun y _ ↦ hypDualFwd_mem_Ioo hq y,
    fun y₁ _ y₂ _ h ↦ by
      have h' := congrArg (fun z ↦ z * (1 - |z| ^ q) ^ (-(1 / q))) h
      simpa only [hypDualInv_left_inv hq] using h',
    fun t ht ↦ ⟨t * (1 - |t| ^ q) ^ (-(1 / q)), mem_univ _, hypDualInv_right_inv hq ht⟩⟩

private lemma bijOn_hypDualFwd_Ici {q : ℝ} (hq : 0 < q) :
    BijOn (fun y : ℝ ↦ y * (1 + |y| ^ q) ^ (-(1 / q))) (Ici 0) (Ico 0 1) := by
  refine ⟨fun y hy ↦ ⟨mul_nonneg hy (rpow_nonneg (by positivity) _), (hypDualFwd_mem_Ioo hq y).2⟩,
    (bijOn_hypDualFwd hq).injOn.mono (subset_univ _), fun t ht ↦ ?_⟩
  have h1t : 0 < 1 - |t| ^ q := by
    have : |t| ^ q < 1 := by
      simpa [one_rpow] using rpow_lt_rpow (abs_nonneg t) (abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩) hq
    linarith
  refine ⟨t * (1 - |t| ^ q) ^ (-(1 / q)), mul_nonneg ht.1 (rpow_nonneg h1t.le _),
    hypDualInv_right_inv hq ⟨by linarith [ht.1], ht.2⟩⟩

private lemma hasDerivAt_hypDualFwd {q y : ℝ} (hq : 0 < q) (hy : 0 < y) :
    HasDerivAt (fun t : ℝ ↦ t * (1 + |t| ^ q) ^ (-(1 / q))) ((1 + y ^ q) ^ (-(1 + 1 / q))) y := by
  have hev : (fun t : ℝ ↦ t * (1 + |t| ^ q) ^ (-(1 / q))) =ᶠ[𝓝 y]
      fun t : ℝ ↦ t * (1 + t ^ q) ^ (-(1 / q)) := by
    filter_upwards [lt_mem_nhds hy] with t ht; rw [abs_of_pos ht]
  have h1y : 0 < 1 + y ^ q := by positivity
  have hbase : HasDerivAt (fun t : ℝ ↦ 1 + t ^ q) (q * y ^ (q - 1)) y :=
    (hasDerivAt_rpow_const (p := q) (Or.inl hy.ne')).const_add 1
  have hpow : HasDerivAt (fun t : ℝ ↦ (1 + t ^ q) ^ (-(1 / q)))
      (-(1 / q) * (1 + y ^ q) ^ (-(1 / q) - 1) * (q * y ^ (q - 1))) y :=
    (hbase.rpow_const (Or.inl h1y.ne')).congr_deriv (by ring)
  refine ((hasDerivAt_id y).mul hpow).congr_of_eventuallyEq hev |>.congr_deriv ?_
  have hy_q : y * y ^ (q - 1) = y ^ q := by
    conv_lhs => lhs; rw [← rpow_one y]
    rw [← rpow_add hy, add_sub_cancel]
  have hpow1 : (1 + y ^ q) ^ (-(1 / q)) = (1 + y ^ q) ^ (-(1 / q) - 1) * (1 + y ^ q) := by
    rw [← rpow_add_one h1y.ne']; ring_nf
  calc 1 * (1 + y ^ q) ^ (-(1 / q)) +
        y * (-(1 / q) * (1 + y ^ q) ^ (-(1 / q) - 1) * (q * y ^ (q - 1)))
      = (1 + y ^ q) ^ (-(1 / q) - 1) * (1 + y ^ q) +
          (-(1 / q) * q) * (y * y ^ (q - 1)) * (1 + y ^ q) ^ (-(1 / q) - 1) := by
        rw [hpow1]; ring
    _ = (1 + y ^ q) ^ (-(1 / q) - 1) * ((1 + y ^ q) - y ^ q) := by
        rw [show -(1 / q) * q = -1 by field_simp [hq.ne'], hy_q]; ring
    _ = (1 + y ^ q) ^ (-(1 + 1 / q)) := by
        rw [add_sub_cancel_right, mul_one]; congr 1; ring

private lemma tendsto_hypDualFwd_atTop {q : ℝ} (hq : 0 < q) :
    Tendsto (fun y : ℝ ↦ y * (1 + |y| ^ q) ^ (-(1 / q))) atTop (𝓝 1) := by
  have hbase : Tendsto (fun y : ℝ ↦ y ^ (-q) + 1) atTop (𝓝 1) := by
    simpa only [zero_add] using (tendsto_rpow_neg_atTop hq).add tendsto_const_nhds
  have hlim : Tendsto (fun y : ℝ ↦ (y ^ (-q) + 1) ^ (-(1 / q))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, one_rpow] using
      ((continuousAt_rpow_const (1 : ℝ) (-(1 / q)) (Or.inl one_ne_zero)).tendsto).comp hbase
  refine hlim.congr' ?_
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with y hy
  have hy_negq : 0 < y ^ (-q) := rpow_pos_of_pos hy _
  have h1y : 0 < 1 + y ^ q := add_pos zero_lt_one (rpow_pos_of_pos hy q)
  have hy_eq : (y ^ (-q)) ^ (-(1 / q)) = y := by
    rw [← rpow_mul hy.le, show (-q) * (-(1 / q)) = 1 by field_simp [hq.ne'], rpow_one]
  calc (y ^ (-q) + 1) ^ (-(1 / q))
      = (y ^ (-q) * (1 + y ^ q)) ^ (-(1 / q)) := by
        rw [mul_add, mul_one, ← rpow_add hy, neg_add_cancel, rpow_zero, add_comm]
    _ = (y ^ (-q)) ^ (-(1 / q)) * (1 + y ^ q) ^ (-(1 / q)) := mul_rpow hy_negq.le h1y.le
    _ = y * (1 + |y| ^ q) ^ (-(1 / q)) := by rw [hy_eq, abs_of_pos hy]

private lemma isOpen_dualHalfPeriod (p q : ℝ) :
    IsOpen {x : ℝ | ((|x| : ℝ) : EReal) < piPQ (dualParam p q) q / 2} := by
  by_cases hr1 : 1 < dualParam p q
  · rw [show {x : ℝ | ((|x| : ℝ) : EReal) < piPQ (dualParam p q) q / 2} =
        Ioo (-(piPQFinite (dualParam p q) q / 2)) (piPQFinite (dualParam p q) q / 2) by
      ext x; rw [mem_ofPred_eq, coe_lt_piPQ_div_two_iff, mem_Ioo, ← abs_lt]
      exact ⟨fun h ↦ h hr1, fun h _ ↦ h⟩]
    exact isOpen_Ioo
  · rw [show {x : ℝ | ((|x| : ℝ) : EReal) < piPQ (dualParam p q) q / 2} = univ by
      ext x; rw [mem_ofPred_eq, coe_lt_piPQ_div_two_iff]; simp [hr1]]
    exact isOpen_univ

private lemma zero_abs_lt_dualHalfPeriod (p : ℝ) {q : ℝ} (hq : 0 < q) :
    ((|(0 : ℝ)| : ℝ) : EReal) < piPQ (dualParam p q) q / 2 := by
  rw [abs_zero, EReal.coe_zero]
  exact EReal.div_pos (piPQ_pos hq) (by norm_num) (EReal.coe_ne_top 2)

private lemma hasDerivAt_abs_rpow_of_one_lt {p : ℝ} (hp : 1 < p) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ |t| ^ p) (p * signedPower p s) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hev : (fun t : ℝ ↦ |t| ^ p) =ᶠ[𝓝 s] fun t ↦ (-t) ^ p := by
      filter_upwards [gt_mem_nhds hs] with t ht; rw [abs_of_neg ht]
    have hneg : HasDerivAt (fun t : ℝ ↦ (-t) ^ p) (p * (-s) ^ (p - 1) * (-1)) s :=
      (((hasDerivAt_id s).neg).rpow_const (p := p) (Or.inl (neg_pos.mpr hs).ne')).congr_deriv
        (by simp only [Pi.neg_apply, id_eq]; ring)
    refine (hneg.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [signedPower_of_neg p hs]; ring
  · rw [signedPower_zero, mul_zero, hasDerivAt_iff_tendsto_slope]
    have hc : ContinuousAt (fun t : ℝ ↦ |t| ^ (p - 1)) 0 :=
      continuousAt_id.abs.rpow_const (Or.inr (sub_pos.mpr hp).le)
    refine squeeze_zero_norm' ?_ (by
      simpa [Real.zero_rpow (sub_ne_zero.mpr hp.ne')] using hc.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < |t| := abs_pos.mpr (mem_compl_singleton_iff.mp ht)
    rw [slope_def_field, sub_zero, abs_zero, Real.zero_rpow (zero_lt_one.trans hp).ne', sub_zero,
      Real.norm_eq_abs, abs_div, abs_of_nonneg (rpow_nonneg ht0.le _),
      ← mul_div_cancel_right₀ (|t| ^ (p - 1)) ht0.ne', ← rpow_add_one ht0.ne', sub_add_cancel]
  · have hev : (fun t : ℝ ↦ |t| ^ p) =ᶠ[𝓝 s] fun t ↦ t ^ p := by
      filter_upwards [lt_mem_nhds hs] with t ht; rw [abs_of_pos ht]
    refine (hasDerivAt_rpow_const (Or.inl hs.ne')).congr_of_eventuallyEq hev |>.congr_deriv ?_
    rw [signedPower_of_nonneg hp hs.le]

private lemma abs_signedPower_conjExponent {p : ℝ} (hp : 1 < p) (s : ℝ) :
    |signedPower p s| ^ conjExponent p = |s| ^ p := by
  rw [abs_signedPower hp, conjExponent, ← rpow_mul (abs_nonneg s),
    show (p - 1) * (p / (p - 1)) = p by field_simp [sub_ne_zero.mpr hp.ne']]

private lemma signedPower_conjExponent_signedPower {p : ℝ} (hp : 1 < p) (s : ℝ) :
    signedPower (conjExponent p) (signedPower p s) = s := by
  have hp' : 1 < conjExponent p := by rw [conjExponent, one_lt_div (sub_pos.mpr hp)]; linarith
  have hexp : (p - 1) * (conjExponent p - 1) = 1 := by
    rw [conjExponent]; field_simp [sub_ne_zero.mpr hp.ne']; ring
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hneg : signedPower p s < 0 := by
      rw [signedPower_of_neg p hs]; exact neg_lt_zero.mpr (rpow_pos_of_pos (neg_pos.mpr hs) _)
    rw [signedPower_of_neg _ hneg, signedPower_of_neg p hs, neg_neg,
      ← rpow_mul (neg_pos.mpr hs).le, hexp, rpow_one, neg_neg]
  · simp
  · rw [signedPower_of_nonneg hp' ((signedPower_nonneg_iff p s).mpr hs.le),
      signedPower_of_nonneg hp hs.le, ← rpow_mul hs.le, hexp, rpow_one]

/-! ### Generalized inverse hyperbolic sine `arsinhPQ` -/

/-- Two-parameter generalized inverse hyperbolic sine
$\mathrm{arsinh}_{p,q}(y) = \int_0^y (1 + |s|^q)^{-1/p}\,ds$. -/
def arsinhPQ (p q y : ℝ) : ℝ := ∫ s in (0 : ℝ)..y, (1 + |s| ^ q) ^ (-(1 / p))

/-- Definitional unfolding of `GeneralizedTrig.arsinhPQ`. -/
theorem arsinhPQ_def (p q y : ℝ) :
    arsinhPQ p q y = ∫ s in (0 : ℝ)..y, (1 + |s| ^ q) ^ (-(1 / p)) := by rw [arsinhPQ]

/-- Value at zero `arsinhPQ p q 0 = 0`. -/
@[simp, grind =]
theorem arsinhPQ_zero (p q : ℝ) : arsinhPQ p q 0 = 0 := by simp [arsinhPQ_def]

/-- Oddness `arsinhPQ p q (-y) = -arsinhPQ p q y`. -/
@[simp, grind =]
theorem arsinhPQ_neg (p q y : ℝ) : arsinhPQ p q (-y) = -arsinhPQ p q y := by
  rw [arsinhPQ_def, arsinhPQ_def]
  have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := y)
    (fun s : ℝ ↦ (1 + |s| ^ q) ^ (-(1 / p)))
  simp only [neg_zero, abs_neg] at h
  rw [intervalIntegral.integral_symm (-y) 0, h]

/-- Interval integrability of `(1 + |s|^q)^{-1/p}` on `0..y` for all `y : ℝ` and `0 < q`. -/
theorem intervalIntegrable_one_add_abs_rpow (p : ℝ) {q : ℝ} (hq : 0 < q) (y : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ (1 + |s| ^ q) ^ (-(1 / p))) volume 0 y :=
  (continuous_one_add_abs_rpow p hq).intervalIntegrable 0 y

/-- Derivative of `arsinhPQ p q` at any `y : ℝ` for `0 < q`. -/
theorem hasDerivAt_arsinhPQ (p : ℝ) {q : ℝ} (hq : 0 < q) (y : ℝ) :
    HasDerivAt (arsinhPQ p q) ((1 + |y| ^ q) ^ (-(1 / p))) y := by
  have hcont := continuous_one_add_abs_rpow p hq
  simpa only [← arsinhPQ_def] using intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_one_add_abs_rpow p hq y)
    (hcont.continuousOn.stronglyMeasurableAtFilter isOpen_univ y (mem_univ y)) hcont.continuousAt

/-- Global continuity of `arsinhPQ p q` on `ℝ` for `0 < q`. -/
theorem continuous_arsinhPQ (p : ℝ) {q : ℝ} (hq : 0 < q) : Continuous (arsinhPQ p q) :=
  continuous_iff_continuousAt.mpr fun y ↦ (hasDerivAt_arsinhPQ p hq y).continuousAt

/-- Global strict monotonicity of `arsinhPQ p q` on `ℝ` for `0 < q`. -/
theorem strictMono_arsinhPQ (p : ℝ) {q : ℝ} (hq : 0 < q) : StrictMono (arsinhPQ p q) :=
  strictMono_of_deriv_pos (fun y ↦ by
    rw [(hasDerivAt_arsinhPQ p hq y).deriv]
    exact rpow_pos_of_pos (by positivity) _)

/-! ### Integral duality transformation, asymptotics, and bijectivity -/

/-- Integral duality identity relating `arsinhPQ` and `arcsinPQ` under `dualParam p q` for
`0 < q`, `q / (q + 1) < p`, and all `y : ℝ`. -/
theorem arsinhPQ_eq_arcsinPQ_dualParam {p q : ℝ} (hq : 0 < q) (hp : q / (q + 1) < p) (y : ℝ) :
    arsinhPQ p q y = arcsinPQ (dualParam p q) q (y * (1 + |y| ^ q) ^ (-(1 / q))) := by
  have hnonneg : ∀ z : ℝ, 0 ≤ z →
      arsinhPQ p q z = arcsinPQ (dualParam p q) q (z * (1 + |z| ^ q) ^ (-(1 / q))) := by
    intro z hz0
    rcases eq_or_lt_of_le hz0 with rfl | hz
    · simp
    let H : ℝ → ℝ := fun t ↦
      arcsinPQ (dualParam p q) q (t * (1 + |t| ^ q) ^ (-(1 / q))) - arsinhPQ p q t
    have hH_cont : ContinuousOn H (Icc 0 z) := by
      refine ((continuousOn_arcsinPQ_Ioo (dualParam p q) hq).comp
        (continuous_id.mul (continuous_one_add_abs_rpow q hq)).continuousOn
        (fun t _ ↦ hypDualFwd_mem_Ioo hq t)).sub (continuous_arsinhPQ p hq).continuousOn
    have hH_deriv : ∀ t ∈ Ioo 0 z, HasDerivAt H 0 t := fun t ht ↦ by
      have h1t : 0 < 1 + t ^ q := add_pos zero_lt_one (rpow_pos_of_pos ht.1 q)
      have harc := (hasDerivAt_arcsinPQ (dualParam p q) hq (hypDualFwd_mem_Ioo hq t)).comp t
        (hasDerivAt_hypDualFwd hq ht.1)
      have harc' : HasDerivAt (fun s ↦ arcsinPQ (dualParam p q) q (s * (1 + |s| ^ q) ^ (-(1 / q))))
          ((1 + t ^ q) ^ (-(1 / p))) t := by
        refine harc.congr_deriv ?_
        rw [one_sub_hypDualFwd_abs_rpow hq t, abs_of_pos ht.1, inv_rpow h1t.le,
          ← rpow_neg h1t.le, neg_neg, ← rpow_add h1t,
          show 1 / dualParam p q + -(1 + 1 / q) = -(1 / p) by
            linarith [one_div_add_one_div_dualParam_of_gt hq hp]]
      have hsinh := hasDerivAt_arsinhPQ p hq t
      rw [abs_of_pos ht.1] at hsinh
      exact (harc'.sub hsinh).congr_deriv (sub_self _)
    obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope H (fun _ ↦ 0) hz hH_cont hH_deriv
    have hHz : H z = H 0 := by
      have := (div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hz.ne')
      linarith
    have hH0 : H 0 = 0 := by simp [H]
    dsimp only [H] at hHz hH0
    linarith
  rcases le_or_gt 0 y with hy | hy
  · exact hnonneg y hy
  · have h := hnonneg (-y) (neg_pos.mpr hy).le
    rw [abs_neg, neg_mul, arcsinPQ_neg, arsinhPQ_neg] at h
    linarith

/-- Finite asymptotic limit of `arsinhPQ p q` at `+∞` when `p < q`. -/
theorem tendsto_arsinhPQ_atTop_of_lt {p q : ℝ} (hq : 0 < q) (hp : q / (q + 1) < p)
    (hpq : p < q) : Tendsto (arsinhPQ p q) atTop (𝓝 (piPQFinite (dualParam p q) q / 2)) := by
  have hr1 : 1 < dualParam p q := (one_lt_dualParam_iff hq hp).mpr hpq
  have hϕ_Icc : Tendsto (fun y : ℝ ↦ y * (1 + |y| ^ q) ^ (-(1 / q))) atTop (𝓝[Icc (-1) 1] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_hypDualFwd_atTop hq,
      Eventually.of_forall fun y ↦ Ioo_subset_Icc_self (hypDualFwd_mem_Ioo hq y)⟩
  have hlim := ((continuousOn_arcsinPQ_Icc hr1 hq).continuousWithinAt
    (by norm_num : (1 : ℝ) ∈ Icc (-1) 1)).tendsto.comp hϕ_Icc
  rw [arcsinPQ_one hr1 hq] at hlim
  exact hlim.congr fun y ↦ (arsinhPQ_eq_arcsinPQ_dualParam hq hp y).symm

/-- Finite asymptotic limit of `arsinhPQ p q` at `-∞` when `p < q`. -/
theorem tendsto_arsinhPQ_atBot_of_lt {p q : ℝ} (hq : 0 < q) (hp : q / (q + 1) < p)
    (hpq : p < q) : Tendsto (arsinhPQ p q) atBot (𝓝 (-(piPQFinite (dualParam p q) q / 2))) :=
  (((tendsto_arsinhPQ_atTop_of_lt hq hp hpq).comp tendsto_neg_atBot_atTop).neg).congr
    fun y ↦ by simp

/-- Divergence of `arsinhPQ p q` to `+∞` at `+∞` when `0 < q ≤ p`. -/
theorem tendsto_arsinhPQ_atTop_of_le {p q : ℝ} (hq : 0 < q) (hqp : q ≤ p) :
    Tendsto (arsinhPQ p q) atTop atTop := by
  have hp : q / (q + 1) < p := lt_of_lt_of_le (div_lt_self hq (by linarith)) hqp
  have hr0 : 0 < dualParam p q := dualParam_pos hq hp
  have hr1 : dualParam p q ≤ 1 := not_lt.mp (fun h ↦ hqp.not_gt ((one_lt_dualParam_iff hq hp).mp h))
  have hϕ_lt : Tendsto (fun y : ℝ ↦ y * (1 + |y| ^ q) ^ (-(1 / q))) atTop (𝓝[<] 1) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_hypDualFwd_atTop hq, Eventually.of_forall fun y ↦ (hypDualFwd_mem_Ioo hq y).2⟩
  exact ((tendsto_arcsinPQ_one_of_le_one hr0 hr1 hq).comp hϕ_lt).congr fun y ↦
    (arsinhPQ_eq_arcsinPQ_dualParam hq hp y).symm

/-- Divergence of `arsinhPQ p q` to `-∞` at `-∞` when `0 < q ≤ p`. -/
theorem tendsto_arsinhPQ_atBot_of_le {p q : ℝ} (hq : 0 < q) (hqp : q ≤ p) :
    Tendsto (arsinhPQ p q) atBot atBot :=
  (tendsto_neg_atTop_atBot.comp
    ((tendsto_arsinhPQ_atTop_of_le hq hqp).comp tendsto_neg_atBot_atTop)).congr fun y ↦ by simp

/-- Integrability of `(1 + y^q)^{-1/p}` on `(0, +∞)` for `0 < q`, `q / (q + 1) < p < q`. -/
theorem integrableOn_one_add_rpow_Ioi {p q : ℝ} (hq : 0 < q) (hp : q / (q + 1) < p)
    (hpq : p < q) : IntegrableOn (fun y : ℝ ↦ (1 + y ^ q) ^ (-(1 / p))) (Ioi 0) :=
  (integrableOn_Ioi_deriv_of_nonneg' (a := (0 : ℝ)) (fun y _ ↦ hasDerivAt_arsinhPQ p hq y)
    (fun y _ ↦ rpow_nonneg (by positivity) _)
    (tendsto_arsinhPQ_atTop_of_lt hq hp hpq)).congr_fun
    (fun y hy ↦ by dsimp only; rw [abs_of_pos hy]) measurableSet_Ioi

/-- Half-line improper integral $\int_0^\infty (1 + y^q)^{-1/p}\,dy = \pi_{r,q}/2$ for
`0 < q`, `q / (q + 1) < p < q`. -/
theorem integral_one_add_rpow_Ioi {p q : ℝ} (hq : 0 < q) (hp : q / (q + 1) < p) (hpq : p < q) :
    ∫ y in Ioi (0 : ℝ), (1 + y ^ q) ^ (-(1 / p)) = piPQFinite (dualParam p q) q / 2 := by
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg' (a := (0 : ℝ))
    (fun y _ ↦ hasDerivAt_arsinhPQ p hq y) (fun y _ ↦ rpow_nonneg (by positivity) _)
    (tendsto_arsinhPQ_atTop_of_lt hq hp hpq)
  rw [arsinhPQ_zero, sub_zero] at hint
  rw [← hint]
  exact setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by rw [abs_of_pos hy]

/-- Unified bijectivity of `arsinhPQ p q` from `ℝ` onto
`{x : ℝ | ((|x| : ℝ) : EReal) < piPQ (dualParam p q) q / 2}` for `0 < q`, `q / (q + 1) < p`. -/
theorem bijOn_arsinhPQ {p q : ℝ} (hq : 0 < q) (hp : q / (q + 1) < p) :
    BijOn (arsinhPQ p q) univ {x : ℝ | ((|x| : ℝ) : EReal) < piPQ (dualParam p q) q / 2} :=
  ((bijOn_arcsinPQ_Ioo (dualParam_pos hq hp) hq).comp (bijOn_hypDualFwd hq)).congr
    fun y _ ↦ (arsinhPQ_eq_arcsinPQ_dualParam hq hp y).symm

/-- Unified bijectivity of `arsinhPQ p q` from `[0, +∞)` onto
`{x : ℝ | 0 ≤ x ∧ (x : EReal) < piPQ (dualParam p q) q / 2}` for `0 < q`, `q / (q + 1) < p`. -/
theorem bijOn_arsinhPQ_Ici {p q : ℝ} (hq : 0 < q) (hp : q / (q + 1) < p) :
    BijOn (arsinhPQ p q) (Ici 0) {x : ℝ | 0 ≤ x ∧ (x : EReal) < piPQ (dualParam p q) q / 2} :=
  ((bijOn_arcsinPQ_Ico (dualParam_pos hq hp) hq).comp (bijOn_hypDualFwd_Ici hq)).congr
    fun y _ ↦ (arsinhPQ_eq_arcsinPQ_dualParam hq hp y).symm

/-! ### Generalized hyperbolic sine `sinhPQ` and cosine `coshPQ` -/

/-- Two-parameter generalized hyperbolic sine $\sinh_{p,q}$: the inverse of $\mathrm{arsinh}_{p,q}$
on the dual half-period $\{x \in \mathbb{R} : |x| < \pi_{r,q}/2\}$ (extended by `0` outside). -/
def sinhPQ (p q x : ℝ) : ℝ :=
  if ((|x| : ℝ) : EReal) < piPQ (dualParam p q) q / 2 then
    Function.invFunOn (arsinhPQ p q) univ x
  else 0

/-- Definitional unfolding of `GeneralizedTrig.sinhPQ`. -/
theorem sinhPQ_def (p q x : ℝ) :
    sinhPQ p q x =
      if ((|x| : ℝ) : EReal) < piPQ (dualParam p q) q / 2 then
        Function.invFunOn (arsinhPQ p q) univ x
      else 0 := by rw [sinhPQ]

/-- Two-parameter generalized hyperbolic cosine
$\cosh_{p,q}(x) = \frac{d}{dx}\sinh_{p,q}(x)$. -/
def coshPQ (p q x : ℝ) : ℝ := deriv (sinhPQ p q) x

/-- Definitional unfolding of `GeneralizedTrig.coshPQ`. -/
theorem coshPQ_def (p q x : ℝ) : coshPQ p q x = deriv (sinhPQ p q) x := by rw [coshPQ]

/-- Right-inverse identity `arsinhPQ p q (sinhPQ p q x) = x` on the dual half-period. -/
theorem arsinhPQ_sinhPQ_of_abs_lt {p q x : ℝ} (hq : 0 < q) (hp : q / (q + 1) < p)
    (hx : ((|x| : ℝ) : EReal) < piPQ (dualParam p q) q / 2) :
    arsinhPQ p q (sinhPQ p q x) = x := by
  rw [sinhPQ_def]
  split_ifs
  exact Function.invFunOn_eq ((bijOn_arsinhPQ hq hp).surjOn hx)

/-- Left-inverse identity `sinhPQ p q (arsinhPQ p q y) = y` for all `y : ℝ`. -/
theorem sinhPQ_arsinhPQ {p q : ℝ} (hq : 0 < q) (hp : q / (q + 1) < p) (y : ℝ) :
    sinhPQ p q (arsinhPQ p q y) = y :=
  (strictMono_arsinhPQ p hq).injective
    (arsinhPQ_sinhPQ_of_abs_lt hq hp ((bijOn_arsinhPQ hq hp).mapsTo (mem_univ y)))

/-- Strict monotonicity of `sinhPQ p q` on the dual half-period. -/
theorem strictMonoOn_sinhPQ_halfPeriod {p q : ℝ} (hq : 0 < q) (hp : q / (q + 1) < p) :
    StrictMonoOn (sinhPQ p q) {x : ℝ | ((|x| : ℝ) : EReal) < piPQ (dualParam p q) q / 2} := by
  intro x hx y hy hxy
  by_contra hle; push Not at hle
  have hmono := (strictMono_arsinhPQ p hq).monotone hle
  rw [arsinhPQ_sinhPQ_of_abs_lt hq hp hy, arsinhPQ_sinhPQ_of_abs_lt hq hp hx] at hmono
  linarith

/-- Origin value `sinhPQ p q 0 = 0` for `0 < q`, `q / (q + 1) < p`. -/
theorem sinhPQ_zero {p q : ℝ} (hq : 0 < q) (hp : q / (q + 1) < p) : sinhPQ p q 0 = 0 := by
  simpa only [arsinhPQ_zero] using sinhPQ_arsinhPQ hq hp 0

/-- Oddness `sinhPQ p q (-x) = -sinhPQ p q x` for all `x : ℝ`. -/
theorem sinhPQ_neg {p q : ℝ} (hq : 0 < q) (hp : q / (q + 1) < p) (x : ℝ) :
    sinhPQ p q (-x) = -sinhPQ p q x := by
  by_cases hx : ((|x| : ℝ) : EReal) < piPQ (dualParam p q) q / 2
  · have hnx : ((|-x| : ℝ) : EReal) < piPQ (dualParam p q) q / 2 := by simpa [abs_neg] using hx
    refine (strictMono_arsinhPQ p hq).injective ?_
    rw [arsinhPQ_sinhPQ_of_abs_lt hq hp hnx, arsinhPQ_neg, arsinhPQ_sinhPQ_of_abs_lt hq hp hx]
  · have hnx : ¬ ((|-x| : ℝ) : EReal) < piPQ (dualParam p q) q / 2 := by simpa [abs_neg] using hx
    rw [sinhPQ_def, sinhPQ_def]
    split_ifs
    simp only [neg_zero]

/-- Nonnegativity `0 ≤ sinhPQ p q x` on `[0, π_{r,q}/2)`. -/
theorem sinhPQ_nonneg_of_mem_halfPeriod {p q x : ℝ} (hq : 0 < q) (hp : q / (q + 1) < p)
    (hx0 : 0 ≤ x) (hx : (x : EReal) < piPQ (dualParam p q) q / 2) : 0 ≤ sinhPQ p q x := by
  have hx_abs : ((|x| : ℝ) : EReal) < piPQ (dualParam p q) q / 2 := by rwa [abs_of_nonneg hx0]
  rw [← sinhPQ_zero hq hp]
  exact (strictMonoOn_sinhPQ_halfPeriod hq hp).monotoneOn
    (zero_abs_lt_dualHalfPeriod p hq) hx_abs hx0

/-- Positivity `0 < sinhPQ p q x` on `(0, π_{r,q}/2)`. -/
theorem sinhPQ_pos_of_mem_halfPeriod {p q x : ℝ} (hq : 0 < q) (hp : q / (q + 1) < p)
    (hx0 : 0 < x) (hx : (x : EReal) < piPQ (dualParam p q) q / 2) : 0 < sinhPQ p q x := by
  have hx_abs : ((|x| : ℝ) : EReal) < piPQ (dualParam p q) q / 2 := by rwa [abs_of_pos hx0]
  rw [← sinhPQ_zero hq hp]
  exact strictMonoOn_sinhPQ_halfPeriod hq hp (zero_abs_lt_dualHalfPeriod p hq) hx_abs hx0

/-- Continuity of `sinhPQ p q` on `{x : ℝ | ((|x| : ℝ) : EReal) < piPQ (dualParam p q) q / 2}`. -/
theorem continuousOn_sinhPQ_abs_lt {p q : ℝ} (hq : 0 < q) (hp : q / (q + 1) < p) :
    ContinuousOn (sinhPQ p q) {x : ℝ | ((|x| : ℝ) : EReal) < piPQ (dualParam p q) q / 2} := by
  by_cases hr1 : 1 < dualParam p q
  · have hset : {x : ℝ | ((|x| : ℝ) : EReal) < piPQ (dualParam p q) q / 2} =
        Ioo (-(piPQFinite (dualParam p q) q / 2)) (piPQFinite (dualParam p q) q / 2) := by
      ext x; rw [mem_ofPred_eq, coe_lt_piPQ_div_two_iff, mem_Ioo, ← abs_lt]
      exact ⟨fun h ↦ h hr1, fun h _ ↦ h⟩
    rw [hset]
    let iso : ℝ ≃o Ioo (-(piPQFinite (dualParam p q) q / 2))
        (piPQFinite (dualParam p q) q / 2) :=
      { toFun := fun y ↦ ⟨arsinhPQ p q y,
          by rw [← hset]; exact (bijOn_arsinhPQ hq hp).mapsTo (mem_univ y)⟩
        invFun := fun x ↦ sinhPQ p q x.val
        left_inv := fun y ↦ sinhPQ_arsinhPQ hq hp y
        right_inv := fun x ↦ Subtype.ext <| arsinhPQ_sinhPQ_of_abs_lt hq hp (hset.ge x.property)
        map_rel_iff' := (strictMono_arsinhPQ p hq).le_iff_le }
    rw [continuousOn_iff_continuous_domRestrict]
    exact iso.toHomeomorph.symm.continuous
  · have hset : {x : ℝ | ((|x| : ℝ) : EReal) < piPQ (dualParam p q) q / 2} = univ := by
      ext x; rw [mem_ofPred_eq, coe_lt_piPQ_div_two_iff]; simp [hr1]
    rw [hset]
    let iso : ℝ ≃o ℝ :=
      { toFun := arsinhPQ p q
        invFun := sinhPQ p q
        left_inv := sinhPQ_arsinhPQ hq hp
        right_inv := fun x ↦ arsinhPQ_sinhPQ_of_abs_lt hq hp (hset.ge (mem_univ x))
        map_rel_iff' := (strictMono_arsinhPQ p hq).le_iff_le }
    exact iso.toHomeomorph.symm.continuous.continuousOn

private lemma hasDerivAt_sinhPQ_of_abs_lt_explicit {p q x : ℝ} (hq : 0 < q)
    (hp : q / (q + 1) < p) (hx : ((|x| : ℝ) : EReal) < piPQ (dualParam p q) q / 2) :
    HasDerivAt (sinhPQ p q) ((1 + |sinhPQ p q x| ^ q) ^ (1 / p)) x := by
  have h1y : 0 < 1 + |sinhPQ p q x| ^ q := by positivity
  have hd_pos : 0 < (1 + |sinhPQ p q x| ^ q) ^ (-(1 / p)) := rpow_pos_of_pos h1y _
  have hcont := (continuousOn_sinhPQ_abs_lt hq hp).continuousAt
    ((isOpen_dualHalfPeriod p q).mem_nhds hx)
  have hfg : ∀ᶠ t in 𝓝 x, arsinhPQ p q (sinhPQ p q t) = t := by
    filter_upwards [(isOpen_dualHalfPeriod p q).mem_nhds hx] with t ht
    exact arsinhPQ_sinhPQ_of_abs_lt hq hp ht
  refine ((hasDerivAt_arsinhPQ p hq (sinhPQ p q x)).of_local_left_inverse
    hcont hd_pos.ne' hfg).congr_deriv ?_
  rw [rpow_neg h1y.le, inv_inv]

/-- Differentiability of `sinhPQ p q` on the open dual half-period with derivative `coshPQ p q`. -/
theorem hasDerivAt_sinhPQ_of_abs_lt {p q x : ℝ} (hq : 0 < q) (hp : q / (q + 1) < p)
    (hx : ((|x| : ℝ) : EReal) < piPQ (dualParam p q) q / 2) :
    HasDerivAt (sinhPQ p q) (coshPQ p q x) x := by
  have h := hasDerivAt_sinhPQ_of_abs_lt_explicit hq hp hx
  rwa [coshPQ_def, h.deriv]

/-- Explicit formula `coshPQ p q x = (1 + |sinhPQ p q x| ^ q) ^ (1 / p)` on the dual half-period. -/
theorem coshPQ_eq_one_add_abs_sinhPQ_rpow {p q x : ℝ} (hq : 0 < q) (hp : q / (q + 1) < p)
    (hx : ((|x| : ℝ) : EReal) < piPQ (dualParam p q) q / 2) :
    coshPQ p q x = (1 + |sinhPQ p q x| ^ q) ^ (1 / p) := by
  rw [coshPQ_def, (hasDerivAt_sinhPQ_of_abs_lt_explicit hq hp hx).deriv]

/-- Positivity `0 < coshPQ p q x` on the open dual half-period
`{x : ℝ | ((|x| : ℝ) : EReal) < piPQ (dualParam p q) q / 2}`. -/
theorem coshPQ_pos_of_abs_lt {p q x : ℝ} (hq : 0 < q) (hp : q / (q + 1) < p)
    (hx : ((|x| : ℝ) : EReal) < piPQ (dualParam p q) q / 2) : 0 < coshPQ p q x := by
  rw [coshPQ_eq_one_add_abs_sinhPQ_rpow hq hp hx]
  exact rpow_pos_of_pos (by positivity) _

/-- Origin value `coshPQ p q 0 = 1` for `0 < q`, `q / (q + 1) < p`. -/
theorem coshPQ_zero {p q : ℝ} (hq : 0 < q) (hp : q / (q + 1) < p) : coshPQ p q 0 = 1 := by
  rw [coshPQ_eq_one_add_abs_sinhPQ_rpow hq hp (zero_abs_lt_dualHalfPeriod p hq),
    sinhPQ_zero hq hp, abs_zero, zero_rpow hq.ne', add_zero, one_rpow]

/-- Evenness `coshPQ p q (-x) = coshPQ p q x` for all `x : ℝ`. -/
theorem coshPQ_neg {p q : ℝ} (hq : 0 < q) (hp : q / (q + 1) < p) (x : ℝ) :
    coshPQ p q (-x) = coshPQ p q x := by
  rw [coshPQ_def, coshPQ_def]
  by_cases hd : DifferentiableAt ℝ (sinhPQ p q) x
  · have hneg_d : DifferentiableAt ℝ (sinhPQ p q) (-x) :=
      differentiableAt_comp_neg.mp ((show (fun t ↦ sinhPQ p q (-t)) = fun t ↦ -sinhPQ p q t from
        funext (sinhPQ_neg hq hp)) ▸ hd.neg)
    have h1 := hneg_d.hasDerivAt.comp x (hasDerivAt_neg' x)
    have h2 : HasDerivAt (fun t ↦ sinhPQ p q (-t)) (-deriv (sinhPQ p q) x) x := by
      rw [show (fun t ↦ sinhPQ p q (-t)) = fun t ↦ -sinhPQ p q t from
        funext (sinhPQ_neg hq hp)]
      exact hd.hasDerivAt.neg
    linarith [h1.unique h2]
  · have hneg_nd : ¬ DifferentiableAt ℝ (sinhPQ p q) (-x) := fun h ↦ hd <| by
      have h' : DifferentiableAt ℝ (fun t ↦ -(sinhPQ p q (-t))) x :=
        (h.comp x differentiable_neg.differentiableAt).neg
      rwa [show (fun t ↦ -(sinhPQ p q (-t))) = sinhPQ p q from
        funext fun t ↦ by rw [sinhPQ_neg hq hp, neg_neg]] at h'
    rw [deriv_zero_of_not_differentiableAt hneg_nd, deriv_zero_of_not_differentiableAt hd]

/-- Continuity of `coshPQ p q` on the open dual half-period. -/
theorem continuousOn_coshPQ_abs_lt {p q : ℝ} (hq : 0 < q) (hp : q / (q + 1) < p) :
    ContinuousOn (coshPQ p q) {x : ℝ | ((|x| : ℝ) : EReal) < piPQ (dualParam p q) q / 2} := by
  have hp0 : 0 < p := lt_trans (div_pos hq (by linarith)) hp
  exact ((continuousOn_const.add ((continuous_abs.comp_continuousOn
    (continuousOn_sinhPQ_abs_lt hq hp)).rpow_const fun _ _ ↦ Or.inr hq.le)).rpow_const
    fun _ _ ↦ Or.inr (one_div_pos.mpr hp0).le).congr
    fun _ ht ↦ coshPQ_eq_one_add_abs_sinhPQ_rpow hq hp ht

/-- Generalized hyperbolic Pythagorean identity `coshPQ p q x ^ p - |sinhPQ p q x| ^ q = 1`
on the open dual half-period. -/
theorem coshPQ_rpow_sub_abs_sinhPQ_rpow {p q x : ℝ} (hq : 0 < q) (hp : q / (q + 1) < p)
    (hx : ((|x| : ℝ) : EReal) < piPQ (dualParam p q) q / 2) :
    coshPQ p q x ^ p - |sinhPQ p q x| ^ q = 1 := by
  have hp0 : 0 < p := lt_trans (div_pos hq (by linarith)) hp
  rw [coshPQ_eq_one_add_abs_sinhPQ_rpow hq hp hx, ← rpow_mul (by positivity),
    one_div_mul_cancel hp0.ne', rpow_one]
  ring

/-- Nonnegative half-period hyperbolic Pythagorean identity
`coshPQ p q x ^ p - sinhPQ p q x ^ q = 1`. -/
theorem coshPQ_rpow_sub_sinhPQ_rpow {p q x : ℝ} (hq : 0 < q) (hp : q / (q + 1) < p)
    (hx0 : 0 ≤ x) (hx : (x : EReal) < piPQ (dualParam p q) q / 2) :
    coshPQ p q x ^ p - sinhPQ p q x ^ q = 1 := by
  have hpyth := coshPQ_rpow_sub_abs_sinhPQ_rpow hq hp (by rwa [abs_of_nonneg hx0])
  rwa [abs_of_nonneg (sinhPQ_nonneg_of_mem_halfPeriod hq hp hx0 hx)] at hpyth

/-- Derivative of `coshPQ p q` on the open dual half-period for `1 < q`, `q / (q + 1) < p`. -/
theorem hasDerivAt_coshPQ_of_abs_lt {p q x : ℝ} (hq : 1 < q) (hp : q / (q + 1) < p)
    (hx : ((|x| : ℝ) : EReal) < piPQ (dualParam p q) q / 2) :
    HasDerivAt (coshPQ p q)
      ((q / p) * (coshPQ p q x) ^ (2 - p) * signedPower q (sinhPQ p q x)) x := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hp0 : 0 < p := lt_trans (div_pos hq0 (by linarith)) hp
  have hc_pos := coshPQ_pos_of_abs_lt hq0 hp hx
  have h1_pos : 0 < 1 + |sinhPQ p q x| ^ q := by positivity
  have hev : coshPQ p q =ᶠ[𝓝 x] fun t ↦ (1 + |sinhPQ p q t| ^ q) ^ (1 / p) := by
    filter_upwards [(isOpen_dualHalfPeriod p q).mem_nhds hx] with t ht
    exact coshPQ_eq_one_add_abs_sinhPQ_rpow hq0 hp ht
  have hinner : HasDerivAt (fun t ↦ 1 + |sinhPQ p q t| ^ q)
      (q * signedPower q (sinhPQ p q x) * coshPQ p q x) x :=
    ((hasDerivAt_abs_rpow_of_one_lt hq (sinhPQ p q x)).comp x
      (hasDerivAt_sinhPQ_of_abs_lt hq0 hp hx)).const_add 1
  refine ((hasDerivAt_rpow_const (p := 1 / p) (Or.inl h1_pos.ne')).comp x hinner)
    |>.congr_of_eventuallyEq hev |>.congr_deriv ?_
  have h1_eq : 1 + |sinhPQ p q x| ^ q = coshPQ p q x ^ p := by
    linarith [coshPQ_rpow_sub_abs_sinhPQ_rpow hq0 hp hx]
  have hpow : (1 + |sinhPQ p q x| ^ q) ^ (1 / p - 1) * coshPQ p q x = coshPQ p q x ^ (2 - p) := by
    rw [h1_eq, ← rpow_mul hc_pos.le, show p * (1 / p - 1) = 1 - p by field_simp [hp0.ne'],
      ← rpow_add_one hc_pos.ne']
    congr 1; ring
  rw [show (1 / p) * (1 + |sinhPQ p q x| ^ q) ^ (1 / p - 1) *
      (q * signedPower q (sinhPQ p q x) * coshPQ p q x) =
    (q / p) * ((1 + |sinhPQ p q x| ^ q) ^ (1 / p - 1) * coshPQ p q x) *
      signedPower q (sinhPQ p q x) by ring, hpow]

/-- Half-linear hyperbolic ODE on the open dual half-period for `1 < q`, `q / (q + 1) < p`. -/
theorem hasDerivAt_signedPower_coshPQ_of_abs_lt {p q x : ℝ} (hq : 1 < q) (hp : q / (q + 1) < p)
    (hx : ((|x| : ℝ) : EReal) < piPQ (dualParam p q) q / 2) :
    HasDerivAt (fun t ↦ signedPower p (coshPQ p q t))
      (((p - 1) * q / p) * signedPower q (sinhPQ p q x)) x := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hc_pos := coshPQ_pos_of_abs_lt hq0 hp hx
  have hev : (fun t ↦ signedPower p (coshPQ p q t)) =ᶠ[𝓝 x] fun t ↦ (coshPQ p q t) ^ (p - 1) := by
    have hcont := (continuousOn_coshPQ_abs_lt hq0 hp).continuousAt
      ((isOpen_dualHalfPeriod p q).mem_nhds hx)
    filter_upwards [hcont.eventually (lt_mem_nhds hc_pos)] with t ht
    rw [signedPower_def, abs_of_pos ht, ← rpow_add_one ht.ne']
    congr 1; ring
  refine ((hasDerivAt_rpow_const (p := p - 1) (Or.inl hc_pos.ne')).comp x
    (hasDerivAt_coshPQ_of_abs_lt hq hp hx)).congr_of_eventuallyEq hev |>.congr_deriv ?_
  have hcancel : coshPQ p q x ^ (p - 2) * coshPQ p q x ^ (2 - p) = 1 := by
    rw [← rpow_add hc_pos, show (p - 2) + (2 - p) = 0 by ring, rpow_zero]
  rw [show p - 1 - 1 = p - 2 by ring,
    show (p - 1) * coshPQ p q x ^ (p - 2) *
        ((q / p) * coshPQ p q x ^ (2 - p) * signedPower q (sinhPQ p q x)) =
      ((p - 1) * q / p) * (coshPQ p q x ^ (p - 2) * coshPQ p q x ^ (2 - p)) *
        signedPower q (sinhPQ p q x) by ring, hcancel, mul_one]

/-- Uniqueness for the hyperbolic half-linear IVP on `[0, b)` with
`(b : EReal) ≤ piPQ (dualParam p q) q / 2` for `1 < p` and `1 < q`. -/
theorem eq_sinhPQ_of_halfLinearODE {p q b : ℝ} {u u' : ℝ → ℝ} (hp : 1 < p) (hq : 1 < q)
    (hb : (b : EReal) ≤ piPQ (dualParam p q) q / 2) (hu0 : u 0 = 0) (hu'0 : u' 0 = 1)
    (hdu : ∀ x ∈ Ico 0 b, HasDerivAt u (u' x) x)
    (hdo : ∀ x ∈ Ico 0 b, HasDerivAt (fun t ↦ signedPower p (u' t))
      (((p - 1) * q / p) * signedPower q (u x)) x) : ∀ x ∈ Ico 0 b, u x = sinhPQ p q x := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hp_gt : q / (q + 1) < p := lt_trans ((div_lt_one (by linarith)).mpr (by linarith)) hp
  have hp' : 1 < conjExponent p := by rw [conjExponent, one_lt_div (sub_pos.mpr hp)]; linarith
  have hE : ∀ x ∈ Ico 0 b, |u' x| ^ p - |u x| ^ q = 1 := by
    let E : ℝ → ℝ := fun t ↦ |u' t| ^ p - |u t| ^ q
    have hE_deriv : ∀ t ∈ Ico 0 b, HasDerivAt E 0 t := fun t ht ↦ by
      have h1 := (hasDerivAt_abs_rpow_of_one_lt hp' (signedPower p (u' t))).comp t (hdo t ht)
      have h1' : HasDerivAt (fun s ↦ |u' s| ^ p) (q * signedPower q (u t) * u' t) t := by
        rw [show (fun s ↦ |u' s| ^ p) = fun s ↦ |signedPower p (u' s)| ^ conjExponent p from
          funext fun s ↦ (abs_signedPower_conjExponent hp (u' s)).symm]
        refine h1.congr_deriv ?_
        rw [signedPower_conjExponent_signedPower hp (u' t), conjExponent]
        field_simp [sub_ne_zero.mpr hp.ne', hp0.ne']
      exact (h1'.sub ((hasDerivAt_abs_rpow_of_one_lt hq (u t)).comp t (hdu t ht))).congr_deriv
        (by ring)
    intro x hx; rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · simp [hu0, hu'0, Real.zero_rpow hq0.ne', Real.one_rpow]
    obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope E (fun _ ↦ 0) hx_pos
      (fun t ht ↦ (hE_deriv t ⟨ht.1, ht.2.trans_lt hx.2⟩).continuousAt.continuousWithinAt)
      fun t ht ↦ hE_deriv t ⟨ht.1.le, ht.2.trans hx.2⟩
    have h0 : E 0 = 1 := by simp [E, hu0, hu'0, Real.zero_rpow hq0.ne', Real.one_rpow]
    linarith [(div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hx_pos.ne')]
  have hu'_pos : ∀ x ∈ Ico 0 b, 0 < u' x := by
    intro x hx; by_contra hx_le; push Not at hx_le
    have hu'_cont : ContinuousOn u' (Icc 0 x) := by
      rw [show u' = fun t ↦ signedPower (conjExponent p) (signedPower p (u' t)) from
        funext fun t ↦ (signedPower_conjExponent_signedPower hp (u' t)).symm]
      exact fun t ht ↦ ((continuous_signedPower hp').continuousAt.comp
        (hdo t ⟨ht.1, ht.2.trans_lt hx.2⟩).continuousAt).continuousWithinAt
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hx.1 hu'_cont ⟨hx_le, by linarith [hu'0]⟩
    have hEc := hE c ⟨hc.1, hc.2.trans_lt hx.2⟩
    rw [hc0, abs_zero, Real.zero_rpow hp0.ne', zero_sub] at hEc
    linarith [rpow_nonneg (abs_nonneg (u c)) q]
  intro x hx; rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · rw [hu0, sinhPQ_zero hq0 hp_gt]
  have hG_deriv : ∀ t ∈ Ioo 0 x, HasDerivAt (fun s ↦ arsinhPQ p q (u s) - s) 0 t := fun t ht ↦ by
    have ht_b : t ∈ Ico 0 b := ⟨ht.1.le, ht.2.trans hx.2⟩
    have hu'_t := hu'_pos t ht_b
    have h1_eq : 1 + |u t| ^ q = u' t ^ p := by
      have := hE t ht_b; rw [abs_of_pos hu'_t] at this; linarith
    refine (((hasDerivAt_arsinhPQ p hq0 (u t)).comp t (hdu t ht_b)).sub
      (hasDerivAt_id t)).congr_deriv ?_
    rw [h1_eq, ← rpow_mul hu'_t.le, show p * (-(1 / p)) = -1 by field_simp [hp0.ne'],
      rpow_neg_one, inv_mul_cancel₀ hu'_t.ne', sub_self]
  have hu_cont : ContinuousOn u (Icc 0 x) := fun t ht ↦
    (hdu t ⟨ht.1, ht.2.trans_lt hx.2⟩).continuousAt.continuousWithinAt
  obtain ⟨_, _, hξ⟩ := exists_hasDerivAt_eq_slope (fun s ↦ arsinhPQ p q (u s) - s)
    (fun _ ↦ 0) hx_pos (((continuous_arsinhPQ p hq0).comp_continuousOn hu_cont).sub
      continuousOn_id) hG_deriv
  have harc : arsinhPQ p q (u x) = x := by
    have h0 : arsinhPQ p q (u 0) - 0 = 0 := by simp [hu0]
    linarith [(div_eq_zero_iff.mp hξ.symm).resolve_right (sub_ne_zero.mpr hx_pos.ne')]
  have hx_abs : ((|x| : ℝ) : EReal) < piPQ (dualParam p q) q / 2 := by
    rw [abs_of_pos hx_pos]; exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hx.2) hb
  exact (strictMono_arsinhPQ p hq0).injective
    (harc.trans (arsinhPQ_sinhPQ_of_abs_lt hq0 hp_gt hx_abs).symm)

/-! ### Classical hyperbolic and circular specializations -/

/-- Classical hyperbolic specialization `arsinhPQ 2 2 y = arsinh y`. -/
@[simp, grind =]
theorem arsinhPQ_two_two (y : ℝ) : arsinhPQ 2 2 y = arsinh y := by
  have hconst : ∀ t : ℝ, deriv (fun s ↦ arsinhPQ 2 2 s - arsinh s) t = 0 := fun t ↦ by
    have h1 : HasDerivAt (arsinhPQ 2 2) (√(1 + t ^ 2))⁻¹ t := by
      refine (hasDerivAt_arsinhPQ 2 zero_lt_two t).congr_deriv ?_
      rw [rpow_two, sq_abs, rpow_neg (by positivity), sqrt_eq_rpow]
    exact (h1.sub (hasDerivAt_arsinh t)).deriv.trans (sub_self _)
  have heq := is_const_of_deriv_eq_zero
    (fun t ↦ ((hasDerivAt_arsinhPQ 2 zero_lt_two t).sub (hasDerivAt_arsinh t)).differentiableAt)
    hconst y 0
  simpa [sub_eq_zero] using heq

/-- Classical hyperbolic specialization `sinhPQ 2 2 x = sinh x`. -/
@[simp, grind =]
theorem sinhPQ_two_two (x : ℝ) : sinhPQ 2 2 x = sinh x := by
  have hx : ((|x| : ℝ) : EReal) < piPQ (dualParam 2 2) 2 / 2 := by
    rw [dualParam_two_two, piPQ_div_two_of_le_one 2 le_rfl]; exact EReal.coe_lt_top _
  exact arsinh_injective <| by
    rw [← arsinhPQ_two_two, arsinhPQ_sinhPQ_of_abs_lt zero_lt_two (by norm_num) hx, arsinh_sinh]

/-- Classical hyperbolic specialization `coshPQ 2 2 x = cosh x`. -/
@[simp, grind =]
theorem coshPQ_two_two (x : ℝ) : coshPQ 2 2 x = cosh x := by
  rw [coshPQ_def, show sinhPQ 2 2 = sinh from funext sinhPQ_two_two, (hasDerivAt_sinh x).deriv]

/-- Arctangent specialization `arsinhPQ 1 2 y = arctan y`. -/
theorem arsinhPQ_one_two (y : ℝ) : arsinhPQ 1 2 y = arctan y := by
  have hconst : ∀ t : ℝ, deriv (fun s ↦ arsinhPQ 1 2 s - arctan s) t = 0 := fun t ↦ by
    have h1 : HasDerivAt (arsinhPQ 1 2) (1 / (1 + t ^ 2)) t := by
      refine (hasDerivAt_arsinhPQ 1 zero_lt_two t).congr_deriv ?_
      rw [rpow_two, sq_abs, div_one, rpow_neg (by positivity), rpow_one, one_div]
    exact (h1.sub (hasDerivAt_arctan t)).deriv.trans (sub_self _)
  have heq := is_const_of_deriv_eq_zero
    (fun t ↦ ((hasDerivAt_arsinhPQ 1 zero_lt_two t).sub (hasDerivAt_arctan t)).differentiableAt)
    hconst y 0
  simpa [sub_eq_zero] using heq

/-- Tangent specialization `sinhPQ 1 2 x = tan x` for `|x| < π / 2`. -/
theorem sinhPQ_one_two {x : ℝ} (hx : |x| < π / 2) : sinhPQ 1 2 x = tan x := by
  have hxIoo : x ∈ Ioo (-(π / 2)) (π / 2) := abs_lt.mp hx
  simpa only [arsinhPQ_one_two, arctan_tan hxIoo.1 hxIoo.2] using
    sinhPQ_arsinhPQ (p := 1) (q := 2) zero_lt_two (by norm_num) (tan x)

/-- Secant-squared specialization `coshPQ 1 2 x = 1 / cos x ^ 2` for `|x| < π / 2`. -/
theorem coshPQ_one_two {x : ℝ} (hx : |x| < π / 2) : coshPQ 1 2 x = 1 / cos x ^ 2 := by
  have hxIoo : x ∈ Ioo (-(π / 2)) (π / 2) := abs_lt.mp hx
  have hev : sinhPQ 1 2 =ᶠ[𝓝 x] tan := by
    filter_upwards [isOpen_Ioo.mem_nhds hxIoo] with t ht
    exact sinhPQ_one_two (abs_lt.mpr ht)
  rw [coshPQ_def, ((hasDerivAt_tan_of_mem_Ioo hxIoo).congr_of_eventuallyEq hev).deriv]

/-! ### Elementary upper bound on `sinPQ p q x / x` -/

/-- Upper bound `sinPQ p q x / x < 1` on `(0, π_{p,q}/2)` for `0 < p` and `0 < q`. -/
theorem sinPQ_div_lt_one {p q x : ℝ} (hp : 0 < p) (hq : 0 < q) (hx0 : 0 < x)
    (hx : (x : EReal) < piPQ p q / 2) : sinPQ p q x / x < 1 := by
  rw [div_lt_one hx0]
  have hy_mem := sinPQ_mem_Ico_of_mem_halfPeriod hp hq hx0.le hx
  have hy_pos : 0 < sinPQ p q x := sinPQ_pos_of_mem_halfPeriod hp hq hx0 hx
  have harc : arcsinPQ p q (sinPQ p q x) = x :=
    arcsinPQ_sinPQ_of_abs_lt hp hq (by rwa [abs_of_pos hx0])
  conv_rhs => rw [← harc, arcsinPQ_def]
  set y : ℝ := sinPQ p q x
  have hcont : ContinuousOn (fun s : ℝ ↦ (1 - |s| ^ q) ^ (-(1 / p))) (Icc 0 y) := by
    refine (continuousOn_const.fun_sub (continuous_abs.continuousOn.rpow_const
      fun _ _ ↦ Or.inr hq.le)).rpow_const fun s hs ↦ Or.inl ?_
    have : |s| ^ q < 1 := by
      rw [abs_of_nonneg hs.1, ← one_rpow q]
      exact rpow_lt_rpow hs.1 (lt_of_le_of_lt hs.2 hy_mem.2) hq
    linarith
  have hle : ∀ s ∈ Ioc 0 y, (1 : ℝ) ≤ (1 - |s| ^ q) ^ (-(1 / p)) := fun s hs ↦ by
    have hsq : |s| ^ q < 1 := by
      rw [abs_of_pos hs.1, ← one_rpow q]
      exact rpow_lt_rpow hs.1.le (lt_of_le_of_lt hs.2 hy_mem.2) hq
    exact one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith)
      (by linarith [rpow_nonneg (abs_nonneg s) q]) (by linarith [one_div_pos.mpr hp])
  have hlt : (1 : ℝ) < (1 - |y / 2| ^ q) ^ (-(1 / p)) := by
    rw [abs_of_pos (half_pos hy_pos)]
    have hy2_pos : 0 < (y / 2) ^ q := rpow_pos_of_pos (half_pos hy_pos) q
    have hy2_lt : (y / 2) ^ q < 1 := by
      rw [← one_rpow q]; exact rpow_lt_rpow (half_pos hy_pos).le (by linarith [hy_mem.2]) hq
    simpa [one_rpow] using rpow_lt_rpow_of_neg (by linarith : 0 < 1 - (y / 2) ^ q)
      (by linarith : 1 - (y / 2) ^ q < 1) (neg_neg_of_pos (one_div_pos.mpr hp))
  have hint := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    hy_pos continuousOn_const hcont hle ⟨y / 2, ⟨by linarith, by linarith⟩, hlt⟩
  simpa using hint

end GeneralizedTrig

end
