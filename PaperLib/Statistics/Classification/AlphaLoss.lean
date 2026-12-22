module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Margin Alpha-Loss, Higher-Order Derivatives, Convexity Transitions, and Calibration

This module develops the analytic, convex-analytic, and classification-calibration theory of the
extended-order margin $\alpha$-loss family $\ell_\alpha : \mathbb{R} \to \mathbb{R}$ for
$\alpha \in (0, \infty]$ parameterized by `α : ℝ≥0∞` via the unified exponent
$1 - \alpha^{-1}.\mathrm{toReal}$:

1. **Margin $\alpha$-loss and joint continuity** (`ProbabilityTheory.marginAlphaLoss`): unified
   definition on `ℝ≥0∞` interpolating continuously between the exponential loss at
   $\alpha = 2^{-1}$ ($e^{-z}$), the logistic loss at $\alpha = 1$ ($-\log \sigma(z)$), and the
   sigmoid $0$--$1$ surrogate loss at $\alpha = \top$ ($1 - \sigma(z)$), with strict positivity,
   joint continuity on $(0, \infty] \times \mathbb{R}$, parameter continuity on $(0, \infty]$, and
   limits at $\alpha = 1$ and $\alpha = \top$.
2. **Higher-order derivatives, smoothness, and $1$-Lipschitzness**
   (`ProbabilityTheory.marginAlphaLossDeriv`, `ProbabilityTheory.marginAlphaLossDeriv2`,
   `ProbabilityTheory.marginAlphaLossDeriv3`): closed-form first, second, and third derivatives
   in sigmoid and rational $e^{-z}$ coordinates, $C^\infty$ smoothness, strict antitonicity for
   $\alpha > 0$, and $|\ell_\alpha'(z)| < 1$ with global $1$-Lipschitzness for $\alpha \ge 1$.
3. **Convexity and quasiconvexity transitions**: strict convexity on $\mathbb{R}$ for
   $0 < \alpha \le 1$, full second-derivative sign trichotomy around
   $\log(1 - \alpha^{-1}.\mathrm{toReal})$ and non-convexity when $\alpha > 1$, and global
   quasiconvexity for all $\alpha > 0$.
4. **Parity, tail monotonicity, and relative derivative bounds**: reflection and cross-order
   identities at $\alpha = 1$ and $\alpha = \top$, global second-derivative domination
   $|\ell_\top''(z)| < |\ell_1''(z)|$, exact tail third-derivative equivalence
   $|\ell_\top'''(z)| < |\ell_1'''(z)| \iff |z| > \log 2$, and closed-ray strict antitonicity of
   $|\ell_1''|$, $|\ell_\top''|$, and $|\ell_1'''|$ on $[\log(2 + \sqrt{3}), \infty)$.
5. **Conditional $\alpha$-risk and classification-calibration**
   (`ProbabilityTheory.condAlphaRisk`, `ProbabilityTheory.condAlphaOptMargin`): unique
   Bayes-optimal margin $z^*_\alpha(\eta) = \alpha.\mathrm{toReal} \cdot \log(\eta / (1 - \eta))$
   and sign trichotomy for $0 < \alpha < \top$, closed-form risk and unconstrained infimum
   $\min(\eta, 1 - \eta)$ at $\alpha = \top$, constrained nonpositive-agreement infimum
   $R_\alpha(\eta, 0)$, and strict calibration gap for all $\alpha \in (0, \infty]$.
6. **Concrete evaluation and sharpness witnesses**: exact values at $z = 0$, negative curvature
   and non-convexity of $\ell_\top$ at $z = -1$, and exact origin third derivatives
   $\ell_1'''(0) = 0 < 1/8 = \ell_\top'''(0)$.

## Main declarations

- `ProbabilityTheory.marginAlphaLoss`, `ProbabilityTheory.marginAlphaLoss_def`,
  `ProbabilityTheory.marginAlphaLoss_top`, `ProbabilityTheory.marginAlphaLoss_one`,
  `ProbabilityTheory.marginAlphaLoss_half`, `ProbabilityTheory.marginAlphaLoss_ofReal`,
  `ProbabilityTheory.marginAlphaLoss_eq_inv_sub_mul`, `ProbabilityTheory.marginAlphaLoss_pos`,
  `ProbabilityTheory.marginAlphaLoss_nonneg`,
  `ProbabilityTheory.continuousOn_marginAlphaLoss_uncurry`,
  `ProbabilityTheory.continuousOn_marginAlphaLoss_param`,
  `ProbabilityTheory.continuous_marginAlphaLoss`,
  `ProbabilityTheory.tendsto_marginAlphaLoss_one`,
  `ProbabilityTheory.tendsto_marginAlphaLoss_top`.
- `ProbabilityTheory.marginAlphaLossDeriv`, `ProbabilityTheory.marginAlphaLossDeriv2`,
  `ProbabilityTheory.marginAlphaLossDeriv3`, `ProbabilityTheory.marginAlphaLossDeriv_eq_exp`,
  `ProbabilityTheory.marginAlphaLossDeriv2_eq_exp`,
  `ProbabilityTheory.marginAlphaLossDeriv3_eq_exp`,
  `ProbabilityTheory.hasDerivAt_marginAlphaLoss`, `ProbabilityTheory.deriv_marginAlphaLoss`,
  `ProbabilityTheory.hasDerivAt_marginAlphaLossDeriv`,
  `ProbabilityTheory.deriv_marginAlphaLossDeriv`,
  `ProbabilityTheory.iteratedDeriv_two_marginAlphaLoss`,
  `ProbabilityTheory.hasDerivAt_marginAlphaLossDeriv2`,
  `ProbabilityTheory.deriv_marginAlphaLossDeriv2`,
  `ProbabilityTheory.iteratedDeriv_three_marginAlphaLoss`,
  `ProbabilityTheory.contDiff_marginAlphaLoss`,
  `ProbabilityTheory.contDiff_infty_marginAlphaLoss`,
  `ProbabilityTheory.marginAlphaLossDeriv_neg`, `ProbabilityTheory.strictAnti_marginAlphaLoss`,
  `ProbabilityTheory.abs_marginAlphaLossDeriv_lt_one`,
  `ProbabilityTheory.abs_marginAlphaLossDeriv_le_one`,
  `ProbabilityTheory.lipschitzWith_one_marginAlphaLoss`.
- `ProbabilityTheory.marginAlphaLossDeriv2_pos_of_le_one`,
  `ProbabilityTheory.strictConvexOn_marginAlphaLoss`, `ProbabilityTheory.convexOn_marginAlphaLoss`,
  `ProbabilityTheory.marginAlphaLossDeriv2_lt_zero_iff`,
  `ProbabilityTheory.marginAlphaLossDeriv2_eq_zero_iff`,
  `ProbabilityTheory.marginAlphaLossDeriv2_pos_iff`,
  `ProbabilityTheory.marginAlphaLossDeriv2_top_lt_zero_iff`,
  `ProbabilityTheory.not_convexOn_marginAlphaLoss`,
  `ProbabilityTheory.quasiconvexOn_marginAlphaLoss`.
- `ProbabilityTheory.marginAlphaLoss_one_neg`, `ProbabilityTheory.marginAlphaLoss_top_add_neg`,
  `ProbabilityTheory.marginAlphaLossDeriv_one_neg`,
  `ProbabilityTheory.marginAlphaLossDeriv2_one_neg`,
  `ProbabilityTheory.marginAlphaLossDeriv3_one_neg`,
  `ProbabilityTheory.marginAlphaLossDeriv_top_neg`,
  `ProbabilityTheory.marginAlphaLossDeriv2_top_neg`,
  `ProbabilityTheory.marginAlphaLossDeriv3_top_neg`,
  `ProbabilityTheory.marginAlphaLossDeriv_top_eq_neg_deriv2_one`,
  `ProbabilityTheory.marginAlphaLossDeriv2_top_eq_neg_deriv3_one`,
  `ProbabilityTheory.abs_marginAlphaLossDeriv2_top_lt_one`,
  `ProbabilityTheory.abs_marginAlphaLossDeriv2_top_le_one`,
  `ProbabilityTheory.abs_marginAlphaLossDeriv3_top_lt_one_iff`,
  `ProbabilityTheory.abs_marginAlphaLossDeriv3_top_lt_one`,
  `ProbabilityTheory.abs_marginAlphaLossDeriv3_top_le_one`,
  `ProbabilityTheory.strictAntiOn_abs_marginAlphaLossDeriv2_one_Ici`,
  `ProbabilityTheory.strictAntiOn_abs_marginAlphaLossDeriv2_top_Ici`,
  `ProbabilityTheory.strictAntiOn_abs_marginAlphaLossDeriv3_one_Ici`,
  `ProbabilityTheory.strictAntiOn_abs_marginAlphaLossDeriv2_one`,
  `ProbabilityTheory.strictAntiOn_abs_marginAlphaLossDeriv2_top`,
  `ProbabilityTheory.strictAntiOn_abs_marginAlphaLossDeriv3_one`.
- `ProbabilityTheory.condAlphaRisk`, `ProbabilityTheory.condAlphaRisk_def`,
  `ProbabilityTheory.condAlphaRisk_nonneg`, `ProbabilityTheory.condAlphaOptMargin`,
  `ProbabilityTheory.condAlphaOptMargin_def`, `ProbabilityTheory.isMinOn_condAlphaRisk_iff`,
  `ProbabilityTheory.existsUnique_isMinOn_condAlphaRisk`,
  `ProbabilityTheory.condAlphaOptMargin_pos_iff`, `ProbabilityTheory.condAlphaOptMargin_neg_iff`,
  `ProbabilityTheory.condAlphaOptMargin_eq_zero_iff`,
  `ProbabilityTheory.condAlphaRisk_min_lt_zero`, `ProbabilityTheory.condAlphaRisk_top_eq`,
  `ProbabilityTheory.condAlphaRisk_top_zero`, `ProbabilityTheory.condAlphaRisk_top_lt_zero_iff`,
  `ProbabilityTheory.csInf_condAlphaRisk_top_eq_min`,
  `ProbabilityTheory.csInf_condAlphaRisk_nonpos_eq_zero`,
  `ProbabilityTheory.sInf_condAlphaRisk_lt_sInf_nonpos`.
- `ProbabilityTheory.marginAlphaLoss_one_zero`, `ProbabilityTheory.marginAlphaLoss_half_zero`,
  `ProbabilityTheory.marginAlphaLoss_top_zero`,
  `ProbabilityTheory.marginAlphaLossDeriv2_top_neg_one`,
  `ProbabilityTheory.not_convexOn_marginAlphaLoss_top`,
  `ProbabilityTheory.marginAlphaLossDeriv3_one_zero`,
  `ProbabilityTheory.marginAlphaLossDeriv3_top_zero`,
  `ProbabilityTheory.abs_marginAlphaLossDeriv3_one_zero_lt_top`.

## References

* Tyler Sypherd, Nathan Stromberg, Richard Nock, Visar Berisha, Lalitha Sankar, *Smoothly Giving
  up: Robustness for Simple Models*, arXiv:2302.09114 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology
open scoped ENNReal ContDiff

namespace ProbabilityTheory

/-! ### Private sigmoid and exponent helpers -/

private lemma sigmoid_eq_sigmoid_neg_mul_exp (z : ℝ) :
    Real.sigmoid z = Real.sigmoid (-z) * Real.exp z := by
  calc
    Real.sigmoid z = Real.sigmoid z * (Real.exp (-z) * Real.exp z) := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = Real.sigmoid (-z) * Real.exp z := by
      rw [← mul_assoc, Real.sigmoid_mul_rexp_neg]

private lemma sigmoid_add_sigmoid_neg (z : ℝ) :
    Real.sigmoid z + Real.sigmoid (-z) = 1 := by
  rw [Real.sigmoid_neg]; ring

private lemma hasDerivAt_sigmoid_neg (z : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.sigmoid (-x)) (-Real.sigmoid z * Real.sigmoid (-z)) z := by
  refine ((Real.hasDerivAt_sigmoid (-z)).comp z (hasDerivAt_neg z)).congr_deriv ?_
  rw [Real.sigmoid_neg z]; ring

private lemma hasDerivAt_sigmoid_rpow (q z : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.sigmoid x ^ q)
      (q * Real.sigmoid z ^ q * Real.sigmoid (-z)) z := by
  have hs : 0 < Real.sigmoid z := Real.sigmoid_pos z
  refine ((Real.hasStrictDerivAt_rpow_const_of_ne hs.ne' q).hasDerivAt.comp z
    (Real.hasDerivAt_sigmoid z)).congr_deriv ?_
  rw [Real.rpow_sub_one hs.ne', ← Real.sigmoid_neg]
  field_simp [hs.ne']

private lemma one_sub_inv_toReal_eq_zero_iff (α : ℝ≥0∞) :
    1 - α⁻¹.toReal = 0 ↔ α = 1 := by
  rw [sub_eq_zero, eq_comm, ENNReal.toReal_eq_one_iff, ENNReal.inv_eq_one]

/-! ### Margin alpha-loss definition and boundary limits -/

section DefinitionAndLimits

/-- The extended-order margin $\alpha$-loss $\ell_\alpha(z)$ for
$\alpha \in \mathbb{R}_{\ge 0}^\infty$ and margin $z \in \mathbb{R}$:
- at $\alpha = \top$, the sigmoid loss $1 - \sigma(z)$;
- at $\alpha = 1$, the logistic loss $-\log \sigma(z)$;
- for all other $\alpha$, $(\alpha / (\alpha - 1)) (1 - \sigma(z)^{1 - \alpha^{-1}})$,
where $\sigma = \mathrm{Real.sigmoid}$. -/
noncomputable def marginAlphaLoss (α : ℝ≥0∞) (z : ℝ) : ℝ :=
  if α = ⊤ then 1 - Real.sigmoid z
  else if α = 1 then -Real.log (Real.sigmoid z)
  else (α.toReal / (α.toReal - 1)) * (1 - Real.sigmoid z ^ (1 - α⁻¹.toReal))

/-- Definitional expansion of `ProbabilityTheory.marginAlphaLoss`. -/
theorem marginAlphaLoss_def (α : ℝ≥0∞) (z : ℝ) :
    marginAlphaLoss α z =
      if α = ⊤ then 1 - Real.sigmoid z
      else if α = 1 then -Real.log (Real.sigmoid z)
      else (α.toReal / (α.toReal - 1)) * (1 - Real.sigmoid z ^ (1 - α⁻¹.toReal)) := by
  rfl

/-- At $\alpha = \top$, `marginAlphaLoss ⊤ z` reduces to the sigmoid loss `1 - Real.sigmoid z`. -/
@[simp, grind =]
theorem marginAlphaLoss_top (z : ℝ) : marginAlphaLoss ⊤ z = 1 - Real.sigmoid z := by
  simp [marginAlphaLoss]

/-- At $\alpha = 1$, `marginAlphaLoss 1 z` reduces to the logistic loss
`-Real.log (Real.sigmoid z)`. -/
@[simp, grind =]
theorem marginAlphaLoss_one (z : ℝ) : marginAlphaLoss 1 z = -Real.log (Real.sigmoid z) := by
  simp [marginAlphaLoss]

/-- Unified exponent-quotient representation for $\alpha > 0$ with $\alpha \neq 1$:
`marginAlphaLoss α z = (1 - α⁻¹.toReal)⁻¹ * (1 - Real.sigmoid z ^ (1 - α⁻¹.toReal))`. -/
theorem marginAlphaLoss_eq_inv_sub_mul {α : ℝ≥0∞} (hα : 0 < α) (h1 : α ≠ 1) (z : ℝ) :
    marginAlphaLoss α z = (1 - α⁻¹.toReal)⁻¹ * (1 - Real.sigmoid z ^ (1 - α⁻¹.toReal)) := by
  by_cases htop : α = ⊤
  · subst htop; simp [marginAlphaLoss_top]
  · have ha0 : α.toReal ≠ 0 := (ENNReal.toReal_pos hα.ne' htop).ne'
    have ha1 : α.toReal - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦
      h1 (by rw [← ENNReal.ofReal_toReal htop, h, ENNReal.ofReal_one])
    simp only [marginAlphaLoss_def, htop, ↓reduceIte, h1, ENNReal.toReal_inv]
    congr 1
    field_simp [ha0, ha1]

/-- At $\alpha = 2^{-1}$, `marginAlphaLoss 2⁻¹ z` reduces to the exponential loss
`Real.exp (-z)`. -/
@[simp, grind =]
theorem marginAlphaLoss_half (z : ℝ) : marginAlphaLoss 2⁻¹ z = Real.exp (-z) := by
  rw [marginAlphaLoss_eq_inv_sub_mul (by norm_num) (by norm_num) z, inv_inv, ENNReal.toReal_ofNat,
    show (1 - (2 : ℝ)) = -1 by norm_num, Real.rpow_neg_one, Real.sigmoid_def, inv_inv]
  ring

/-- For finite positive $a \neq 1$, `marginAlphaLoss (ENNReal.ofReal a) z` equals
`(a / (a - 1)) * (1 - Real.sigmoid z ^ (1 - a⁻¹))`. -/
@[simp, grind =]
theorem marginAlphaLoss_ofReal {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (z : ℝ) :
    marginAlphaLoss (ENNReal.ofReal a) z =
      (a / (a - 1)) * (1 - Real.sigmoid z ^ (1 - a⁻¹)) := by
  have hone : ENNReal.ofReal a ≠ 1 := fun h ↦ ha1 <| by
    simpa [ENNReal.toReal_ofReal ha.le] using congrArg ENNReal.toReal h
  simp [marginAlphaLoss_def, ENNReal.ofReal_ne_top, hone, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal ha.le]

/-- For every $\alpha > 0$ and $z \in \mathbb{R}$, `marginAlphaLoss α z` is strictly positive. -/
theorem marginAlphaLoss_pos {α : ℝ≥0∞} (hα : 0 < α) (z : ℝ) :
    0 < marginAlphaLoss α z := by
  have hs0 : 0 < Real.sigmoid z := Real.sigmoid_pos z
  have hs1 : Real.sigmoid z < 1 := Real.sigmoid_lt_one z
  by_cases hone : α = 1
  · subst hone; exact marginAlphaLoss_one z ▸ neg_pos.mpr (Real.log_neg hs0 hs1)
  · rw [marginAlphaLoss_eq_inv_sub_mul hα hone z]
    have hq_ne : 1 - α⁻¹.toReal ≠ 0 := (one_sub_inv_toReal_eq_zero_iff α).not.mpr hone
    rcases lt_or_gt_of_ne hq_ne with hq | hq
    · have hpow : 1 < Real.sigmoid z ^ (1 - α⁻¹.toReal) := by
        simpa using Real.rpow_lt_rpow_of_exponent_gt hs0 hs1 hq
      exact mul_pos_of_neg_of_neg (inv_lt_zero.mpr hq) (sub_neg.mpr hpow)
    · exact mul_pos (inv_pos.mpr hq) (sub_pos.mpr (Real.rpow_lt_one hs0.le hs1 hq))

/-- For every $\alpha > 0$ and $z \in \mathbb{R}$, `marginAlphaLoss α z` is nonnegative. -/
theorem marginAlphaLoss_nonneg {α : ℝ≥0∞} (hα : 0 < α) (z : ℝ) :
    0 ≤ marginAlphaLoss α z :=
  (marginAlphaLoss_pos hα z).le

private noncomputable def auxExpSlope (x : ℝ) : ℝ :=
  if x = 0 then 1 else (Real.exp x - 1) / x

private lemma continuous_auxExpSlope : Continuous auxExpSlope := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    rw [← continuousWithinAt_compl_self, ContinuousWithinAt]
    have h0 : auxExpSlope 0 = Real.exp 0 := by simp [auxExpSlope]
    rw [h0]
    refine (hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_exp 0)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy0 : y ≠ 0 := hy
    simp [auxExpSlope, hy0, slope_def_field]
  · have hev : auxExpSlope =ᶠ[𝓝 x] fun y ↦ (Real.exp y - 1) / y := by
      filter_upwards [compl_singleton_mem_nhds hx] with y hy
      have hy0 : y ≠ 0 := hy
      simp [auxExpSlope, hy0]
    exact (((Real.continuous_exp.sub continuous_const).continuousAt).div
      continuousAt_id hx).congr hev.symm

private noncomputable def auxPhi (q s : ℝ) : ℝ :=
  if q = 0 then -Real.log s else (1 - s ^ q) / q

private lemma auxPhi_eq {q s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    auxPhi q s = -Real.log s * auxExpSlope (q * Real.log s) := by
  have hlog : Real.log s ≠ 0 := (Real.log_neg hs0 hs1).ne
  by_cases hq : q = 0
  · simp [auxPhi, auxExpSlope, hq]
  · have hmul : q * Real.log s ≠ 0 := mul_ne_zero hq hlog
    simp only [auxPhi, auxExpSlope, hq, hmul, ↓reduceIte, Real.rpow_def_of_pos hs0,
      mul_comm (Real.log s) q]
    field_simp [hq, hlog]
    ring

private lemma continuousOn_auxPhi :
    ContinuousOn (fun p : ℝ × ℝ ↦ auxPhi p.1 p.2) (Set.univ ×ˢ Set.Ioo 0 1) := by
  have hlog : ContinuousOn (fun p : ℝ × ℝ ↦ Real.log p.2) (Set.univ ×ˢ Set.Ioo 0 1) :=
    continuousOn_snd.log fun p hp ↦ hp.2.1.ne'
  refine (hlog.neg.mul (continuous_auxExpSlope.comp_continuousOn
    (continuousOn_fst.mul hlog))).congr fun p hp ↦ auxPhi_eq hp.2.1 hp.2.2

private lemma marginAlphaLoss_eq_auxPhi {α : ℝ≥0∞} (hα : 0 < α) (z : ℝ) :
    marginAlphaLoss α z = auxPhi (1 - α⁻¹.toReal) (Real.sigmoid z) := by
  by_cases hone : α = 1
  · subst hone; simp [auxPhi, marginAlphaLoss_one]
  · have hq : 1 - α⁻¹.toReal ≠ 0 := (one_sub_inv_toReal_eq_zero_iff α).not.mpr hone
    rw [marginAlphaLoss_eq_inv_sub_mul hα hone z, auxPhi,
      ite_eq_right_iff.mpr fun h ↦ absurd h hq, inv_mul_eq_div]

/-- Joint continuity of $(\alpha, z) \mapsto \mathrm{marginAlphaLoss}\;\alpha\;z$ on
$(0, \infty] \times \mathbb{R}$. -/
theorem continuousOn_marginAlphaLoss_uncurry :
    ContinuousOn (fun p : ℝ≥0∞ × ℝ ↦ marginAlphaLoss p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ) := by
  have hq : ContinuousOn (fun α : ℝ≥0∞ ↦ 1 - α⁻¹.toReal) (Set.Ioi 0) := fun α hα ↦
    (continuousAt_const.sub ((ENNReal.continuousAt_toReal
      (ENNReal.inv_ne_top.mpr hα.ne')).comp continuous_inv.continuousAt)).continuousWithinAt
  have hfst : Set.MapsTo Prod.fst (Set.Ioi (0 : ℝ≥0∞) ×ˢ (Set.univ : Set ℝ)) (Set.Ioi 0) :=
    fun _ hp ↦ hp.1
  have hmap : ContinuousOn (fun p : ℝ≥0∞ × ℝ ↦ (1 - p.1⁻¹.toReal, Real.sigmoid p.2))
      (Set.Ioi 0 ×ˢ Set.univ) :=
    (hq.comp continuousOn_fst hfst).prodMk (continuous_sigmoid.comp_continuousOn continuousOn_snd)
  refine (continuousOn_auxPhi.comp hmap fun p _ ↦
    ⟨trivial, Real.sigmoid_pos p.2, Real.sigmoid_lt_one p.2⟩).congr fun p hp ↦ ?_
  exact marginAlphaLoss_eq_auxPhi hp.1 p.2

/-- Parameter continuity of $\alpha \mapsto \mathrm{marginAlphaLoss}\;\alpha\;z$ on
$(0, \infty]$ for every fixed margin $z \in \mathbb{R}$. -/
theorem continuousOn_marginAlphaLoss_param (z : ℝ) :
    ContinuousOn (fun α : ℝ≥0∞ ↦ marginAlphaLoss α z) (Set.Ioi 0) :=
  continuousOn_marginAlphaLoss_uncurry.comp (continuous_id.prodMk continuous_const).continuousOn
    fun _ hα ↦ ⟨hα, trivial⟩

/-- For every $\alpha > 0$, `marginAlphaLoss α` is continuous on $\mathbb{R}$. -/
theorem continuous_marginAlphaLoss {α : ℝ≥0∞} (hα : 0 < α) :
    Continuous (marginAlphaLoss α) :=
  continuousOn_univ.mp <| continuousOn_marginAlphaLoss_uncurry.comp
    (continuous_const.prodMk continuous_id).continuousOn fun _ _ ↦ ⟨hα, trivial⟩

/-- As $a \to 1$ in $\mathbb{R}$, `marginAlphaLoss (ENNReal.ofReal a) z` converges to the logistic
loss `marginAlphaLoss 1 z`. -/
theorem tendsto_marginAlphaLoss_one (z : ℝ) :
    Tendsto (fun a : ℝ ↦ marginAlphaLoss (ENNReal.ofReal a) z) (𝓝 1) (𝓝 (marginAlphaLoss 1 z)) := by
  have hcont : ContinuousAt (fun α : ℝ≥0∞ ↦ marginAlphaLoss α z) 1 :=
    (continuousOn_marginAlphaLoss_param z).continuousAt (Ioi_mem_nhds zero_lt_one)
  have hof : Tendsto ENNReal.ofReal (𝓝 (1 : ℝ)) (𝓝 1) :=
    ENNReal.ofReal_one ▸ ENNReal.continuous_ofReal.tendsto 1
  exact hcont.tendsto.comp hof

/-- As $\alpha \to \top$ in `ℝ≥0∞`, `marginAlphaLoss α z` converges to the sigmoid loss
`marginAlphaLoss ⊤ z`. -/
theorem tendsto_marginAlphaLoss_top (z : ℝ) :
    Tendsto (fun α : ℝ≥0∞ ↦ marginAlphaLoss α z) (𝓝 ⊤) (𝓝 (marginAlphaLoss ⊤ z)) :=
  (continuousOn_marginAlphaLoss_param z).continuousAt (Ioi_mem_nhds ENNReal.zero_lt_top)

end DefinitionAndLimits

/-! ### Higher-order derivatives and strict antitonicity -/

section Derivatives

/-- First derivative of the margin $\alpha$-loss with respect to margin $z$:
$\ell_\alpha'(z) = -\sigma(z)^{1 - \alpha^{-1}} \sigma(-z)$. -/
noncomputable def marginAlphaLossDeriv (α : ℝ≥0∞) (z : ℝ) : ℝ :=
  -Real.sigmoid z ^ (1 - α⁻¹.toReal) * Real.sigmoid (-z)

/-- Second derivative of the margin $\alpha$-loss with respect to margin $z$:
$\ell_\alpha''(z) = \sigma(z)^{1 - \alpha^{-1}} \sigma(-z)
(\sigma(z) - (1 - \alpha^{-1}) \sigma(-z))$. -/
noncomputable def marginAlphaLossDeriv2 (α : ℝ≥0∞) (z : ℝ) : ℝ :=
  Real.sigmoid z ^ (1 - α⁻¹.toReal) * Real.sigmoid (-z) *
    (Real.sigmoid z - (1 - α⁻¹.toReal) * Real.sigmoid (-z))

/-- Third derivative of the margin $\alpha$-loss with respect to margin $z$:
$\ell_\alpha'''(z) = \sigma(z)^{1 - \alpha^{-1}} \sigma(-z)
(-\sigma(z)^2 + (3(1 - \alpha^{-1}) + 1)\sigma(z)\sigma(-z) - (1 - \alpha^{-1})^2 \sigma(-z)^2)$. -/
noncomputable def marginAlphaLossDeriv3 (α : ℝ≥0∞) (z : ℝ) : ℝ :=
  Real.sigmoid z ^ (1 - α⁻¹.toReal) * Real.sigmoid (-z) *
    (-Real.sigmoid z ^ 2 + (3 * (1 - α⁻¹.toReal) + 1) * Real.sigmoid z * Real.sigmoid (-z) -
      (1 - α⁻¹.toReal) ^ 2 * Real.sigmoid (-z) ^ 2)

/-- Definitional expansion of `ProbabilityTheory.marginAlphaLossDeriv`. -/
theorem marginAlphaLossDeriv_def (α : ℝ≥0∞) (z : ℝ) :
    marginAlphaLossDeriv α z = -Real.sigmoid z ^ (1 - α⁻¹.toReal) * Real.sigmoid (-z) := by
  rfl

/-- Definitional expansion of `ProbabilityTheory.marginAlphaLossDeriv2`. -/
theorem marginAlphaLossDeriv2_def (α : ℝ≥0∞) (z : ℝ) :
    marginAlphaLossDeriv2 α z =
      Real.sigmoid z ^ (1 - α⁻¹.toReal) * Real.sigmoid (-z) *
        (Real.sigmoid z - (1 - α⁻¹.toReal) * Real.sigmoid (-z)) := by
  rfl

/-- Definitional expansion of `ProbabilityTheory.marginAlphaLossDeriv3`. -/
theorem marginAlphaLossDeriv3_def (α : ℝ≥0∞) (z : ℝ) :
    marginAlphaLossDeriv3 α z =
      Real.sigmoid z ^ (1 - α⁻¹.toReal) * Real.sigmoid (-z) *
        (-Real.sigmoid z ^ 2 + (3 * (1 - α⁻¹.toReal) + 1) * Real.sigmoid z * Real.sigmoid (-z) -
          (1 - α⁻¹.toReal) ^ 2 * Real.sigmoid (-z) ^ 2) := by
  rfl

/-- At $\alpha = 1$, `marginAlphaLossDeriv 1 z` simplifies to `-Real.sigmoid (-z)`. -/
@[simp, grind =]
theorem marginAlphaLossDeriv_one (z : ℝ) :
    marginAlphaLossDeriv 1 z = -Real.sigmoid (-z) := by
  simp [marginAlphaLossDeriv_def]

/-- At $\alpha = \top$, `marginAlphaLossDeriv ⊤ z` simplifies to
`-Real.sigmoid z * Real.sigmoid (-z)`. -/
@[simp, grind =]
theorem marginAlphaLossDeriv_top (z : ℝ) :
    marginAlphaLossDeriv ⊤ z = -Real.sigmoid z * Real.sigmoid (-z) := by
  simp only [marginAlphaLossDeriv_def, ENNReal.inv_top, ENNReal.toReal_zero, sub_zero,
    Real.rpow_one]

/-- At $\alpha = 1$, `marginAlphaLossDeriv2 1 z` simplifies to
`Real.sigmoid z * Real.sigmoid (-z)`. -/
@[simp, grind =]
theorem marginAlphaLossDeriv2_one (z : ℝ) :
    marginAlphaLossDeriv2 1 z = Real.sigmoid z * Real.sigmoid (-z) := by
  simp only [marginAlphaLossDeriv2_def, inv_one, ENNReal.toReal_one, sub_self, Real.rpow_zero,
    one_mul, zero_mul, sub_zero]
  ring

/-- At $\alpha = \top$, `marginAlphaLossDeriv2 ⊤ z` simplifies to
`Real.sigmoid z * Real.sigmoid (-z) * (Real.sigmoid z - Real.sigmoid (-z))`. -/
@[simp, grind =]
theorem marginAlphaLossDeriv2_top (z : ℝ) :
    marginAlphaLossDeriv2 ⊤ z =
      Real.sigmoid z * Real.sigmoid (-z) * (Real.sigmoid z - Real.sigmoid (-z)) := by
  simp [marginAlphaLossDeriv2_def]

/-- At $\alpha = 1$, `marginAlphaLossDeriv3 1 z` simplifies to
`Real.sigmoid z * Real.sigmoid (-z) * (Real.sigmoid (-z) - Real.sigmoid z)`. -/
@[simp, grind =]
theorem marginAlphaLossDeriv3_one (z : ℝ) :
    marginAlphaLossDeriv3 1 z =
      Real.sigmoid z * Real.sigmoid (-z) * (Real.sigmoid (-z) - Real.sigmoid z) := by
  simp only [marginAlphaLossDeriv3_def, inv_one, ENNReal.toReal_one, sub_self, Real.rpow_zero,
    one_mul, mul_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_mul, sub_zero]
  ring

/-- At $\alpha = \top$, `marginAlphaLossDeriv3 ⊤ z` simplifies to
`Real.sigmoid z * Real.sigmoid (-z) *
(-Real.sigmoid z ^ 2 + 4 * Real.sigmoid z * Real.sigmoid (-z) - Real.sigmoid (-z) ^ 2)`. -/
@[simp, grind =]
theorem marginAlphaLossDeriv3_top (z : ℝ) :
    marginAlphaLossDeriv3 ⊤ z =
      Real.sigmoid z * Real.sigmoid (-z) *
        (-Real.sigmoid z ^ 2 + 4 * Real.sigmoid z * Real.sigmoid (-z) - Real.sigmoid (-z) ^ 2) := by
  simp only [marginAlphaLossDeriv3_def, ENNReal.inv_top, ENNReal.toReal_zero, sub_zero,
    Real.rpow_one, one_pow, one_mul]
  ring

/-- Exponential representation of the first derivative for finite positive
$\alpha = \mathrm{ENNReal.ofReal}\;a$:
$\ell_a'(z) = -e^{-z} / (1 + e^{-z})^{2 - a^{-1}}$. -/
theorem marginAlphaLossDeriv_eq_exp {a : ℝ} (ha : 0 < a) (z : ℝ) :
    marginAlphaLossDeriv (ENNReal.ofReal a) z =
      -Real.exp (-z) / (1 + Real.exp (-z)) ^ (2 - a⁻¹) := by
  have hinv : (ENNReal.ofReal a)⁻¹.toReal = a⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal ha.le]
  have h1e : 0 < 1 + Real.exp (-z) := by positivity
  have hrpow : (1 + Real.exp (-z)) ^ (1 - a⁻¹) * (1 + Real.exp (-z)) =
      (1 + Real.exp (-z)) ^ (2 - a⁻¹) := by
    rw [show 2 - a⁻¹ = (1 - a⁻¹) + 1 by ring, Real.rpow_add h1e, Real.rpow_one]
  rw [marginAlphaLossDeriv_def, hinv, ← Real.sigmoid_mul_rexp_neg z, Real.sigmoid_def,
    Real.inv_rpow h1e.le, ← hrpow, div_eq_mul_inv, mul_inv]
  ring

/-- Exponential representation of the second derivative for finite positive
$\alpha = \mathrm{ENNReal.ofReal}\;a$:
$\ell_a''(z) = e^{-z} (1 - (1 - a^{-1}) e^{-z}) / (1 + e^{-z})^{3 - a^{-1}}$. -/
theorem marginAlphaLossDeriv2_eq_exp {a : ℝ} (ha : 0 < a) (z : ℝ) :
    marginAlphaLossDeriv2 (ENNReal.ofReal a) z =
      Real.exp (-z) * (1 - (1 - a⁻¹) * Real.exp (-z)) / (1 + Real.exp (-z)) ^ (3 - a⁻¹) := by
  have hinv : (ENNReal.ofReal a)⁻¹.toReal = a⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal ha.le]
  have h1e : 0 < 1 + Real.exp (-z) := by positivity
  have hfactor : Real.sigmoid z - (1 - a⁻¹) * Real.sigmoid (-z) =
      (1 - (1 - a⁻¹) * Real.exp (-z)) / (1 + Real.exp (-z)) := by
    rw [← Real.sigmoid_mul_rexp_neg z, Real.sigmoid_def, div_eq_mul_inv]; ring
  have hrpow : (1 + Real.exp (-z)) ^ (2 - a⁻¹) * (1 + Real.exp (-z)) =
      (1 + Real.exp (-z)) ^ (3 - a⁻¹) := by
    rw [show 3 - a⁻¹ = (2 - a⁻¹) + 1 by ring, Real.rpow_add h1e, Real.rpow_one]
  have hstep : marginAlphaLossDeriv2 (ENNReal.ofReal a) z =
      (-marginAlphaLossDeriv (ENNReal.ofReal a) z) *
        (Real.sigmoid z - (1 - a⁻¹) * Real.sigmoid (-z)) := by
    rw [marginAlphaLossDeriv2_def, marginAlphaLossDeriv_def, hinv]; ring
  rw [hstep, marginAlphaLossDeriv_eq_exp ha z, hfactor, neg_div, neg_neg,
    div_mul_div_comm, hrpow]

/-- Exponential representation of the third derivative for finite positive
$\alpha = \mathrm{ENNReal.ofReal}\;a$:
$\ell_a'''(z) = e^{-z} (-1 + (3(1 - a^{-1}) + 1) e^{-z} - (1 - a^{-1})^2 e^{-2z}) /
(1 + e^{-z})^{4 - a^{-1}}$. -/
theorem marginAlphaLossDeriv3_eq_exp {a : ℝ} (ha : 0 < a) (z : ℝ) :
    marginAlphaLossDeriv3 (ENNReal.ofReal a) z =
      Real.exp (-z) *
          (-1 + (3 * (1 - a⁻¹) + 1) * Real.exp (-z) - (1 - a⁻¹) ^ 2 * Real.exp (-2 * z)) /
        (1 + Real.exp (-z)) ^ (4 - a⁻¹) := by
  have hinv : (ENNReal.ofReal a)⁻¹.toReal = a⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal ha.le]
  have h1e : 0 < 1 + Real.exp (-z) := by positivity
  have hexp2 : Real.exp (-2 * z) = Real.exp (-z) ^ 2 := by
    rw [show (-2 : ℝ) * z = (-z) + (-z) by ring, Real.exp_add, sq]
  have hfactor :
      -Real.sigmoid z ^ 2 + (3 * (1 - a⁻¹) + 1) * Real.sigmoid z * Real.sigmoid (-z) -
          (1 - a⁻¹) ^ 2 * Real.sigmoid (-z) ^ 2 =
        (-1 + (3 * (1 - a⁻¹) + 1) * Real.exp (-z) - (1 - a⁻¹) ^ 2 * Real.exp (-2 * z)) /
          (1 + Real.exp (-z)) ^ 2 := by
    rw [← Real.sigmoid_mul_rexp_neg z, Real.sigmoid_def, hexp2, div_eq_mul_inv, ← inv_pow]; ring
  have hrpow : (1 + Real.exp (-z)) ^ (2 - a⁻¹) * (1 + Real.exp (-z)) ^ 2 =
      (1 + Real.exp (-z)) ^ (4 - a⁻¹) := by
    rw [show 4 - a⁻¹ = (2 - a⁻¹) + 2 by ring, Real.rpow_add h1e, Real.rpow_two]
  have hstep : marginAlphaLossDeriv3 (ENNReal.ofReal a) z =
      (-marginAlphaLossDeriv (ENNReal.ofReal a) z) *
        (-Real.sigmoid z ^ 2 + (3 * (1 - a⁻¹) + 1) * Real.sigmoid z * Real.sigmoid (-z) -
          (1 - a⁻¹) ^ 2 * Real.sigmoid (-z) ^ 2) := by
    rw [marginAlphaLossDeriv3_def, marginAlphaLossDeriv_def, hinv]; ring
  rw [hstep, marginAlphaLossDeriv_eq_exp ha z, hfactor, neg_div, neg_neg,
    div_mul_div_comm, hrpow]

/-- For every $\alpha > 0$ and $z \in \mathbb{R}$, `marginAlphaLoss α` has derivative
`marginAlphaLossDeriv α z` at $z$. -/
theorem hasDerivAt_marginAlphaLoss {α : ℝ≥0∞} (hα : 0 < α) (z : ℝ) :
    HasDerivAt (marginAlphaLoss α) (marginAlphaLossDeriv α z) z := by
  by_cases hone : α = 1
  · subst hone
    have heq : marginAlphaLoss 1 = fun x ↦ -Real.log (Real.sigmoid x) := funext marginAlphaLoss_one
    rw [heq, marginAlphaLossDeriv_one]
    refine ((Real.hasDerivAt_sigmoid z).log (Real.sigmoid_pos z).ne').neg.congr_deriv ?_
    rw [← Real.sigmoid_neg]
    field_simp [(Real.sigmoid_pos z).ne']
  · have heq : marginAlphaLoss α =
        fun x ↦ (1 - α⁻¹.toReal)⁻¹ * (1 - Real.sigmoid x ^ (1 - α⁻¹.toReal)) :=
      funext (marginAlphaLoss_eq_inv_sub_mul hα hone)
    have hq : 1 - α⁻¹.toReal ≠ 0 := (one_sub_inv_toReal_eq_zero_iff α).not.mpr hone
    rw [heq, marginAlphaLossDeriv_def]
    refine (((hasDerivAt_const z (1 : ℝ)).sub
      (hasDerivAt_sigmoid_rpow (1 - α⁻¹.toReal) z)).const_mul (1 - α⁻¹.toReal)⁻¹).congr_deriv ?_
    field_simp [hq]
    ring

/-- Closed-form derivative `deriv (marginAlphaLoss α) = marginAlphaLossDeriv α` for $\alpha > 0$. -/
theorem deriv_marginAlphaLoss {α : ℝ≥0∞} (hα : 0 < α) :
    deriv (marginAlphaLoss α) = marginAlphaLossDeriv α :=
  funext fun z ↦ (hasDerivAt_marginAlphaLoss hα z).deriv

/-- For every $\alpha : \mathbb{R}_{\ge 0}^\infty$ and $z \in \mathbb{R}$,
`marginAlphaLossDeriv α` has derivative `marginAlphaLossDeriv2 α z` at $z$. -/
theorem hasDerivAt_marginAlphaLossDeriv (α : ℝ≥0∞) (z : ℝ) :
    HasDerivAt (marginAlphaLossDeriv α) (marginAlphaLossDeriv2 α z) z := by
  have heq :
      marginAlphaLossDeriv α = fun x ↦ -Real.sigmoid x ^ (1 - α⁻¹.toReal) * Real.sigmoid (-x) :=
    funext (marginAlphaLossDeriv_def α)
  rw [heq, marginAlphaLossDeriv2_def]
  refine ((hasDerivAt_sigmoid_rpow (1 - α⁻¹.toReal) z).neg.mul
    (hasDerivAt_sigmoid_neg z)).congr_deriv ?_
  simp only [Pi.neg_apply]
  ring

/-- Closed-form derivative `deriv (marginAlphaLossDeriv α) = marginAlphaLossDeriv2 α`. -/
theorem deriv_marginAlphaLossDeriv (α : ℝ≥0∞) :
    deriv (marginAlphaLossDeriv α) = marginAlphaLossDeriv2 α :=
  funext fun z ↦ (hasDerivAt_marginAlphaLossDeriv α z).deriv

/-- Second iterated derivative `iteratedDeriv 2 (marginAlphaLoss α) = marginAlphaLossDeriv2 α`
for $\alpha > 0$. -/
theorem iteratedDeriv_two_marginAlphaLoss {α : ℝ≥0∞} (hα : 0 < α) :
    iteratedDeriv 2 (marginAlphaLoss α) = marginAlphaLossDeriv2 α := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_marginAlphaLoss hα,
    deriv_marginAlphaLossDeriv α]

/-- For every $\alpha : \mathbb{R}_{\ge 0}^\infty$ and $z \in \mathbb{R}$,
`marginAlphaLossDeriv2 α` has derivative `marginAlphaLossDeriv3 α z` at $z$. -/
theorem hasDerivAt_marginAlphaLossDeriv2 (α : ℝ≥0∞) (z : ℝ) :
    HasDerivAt (marginAlphaLossDeriv2 α) (marginAlphaLossDeriv3 α z) z := by
  let q := 1 - α⁻¹.toReal
  have heq :
      marginAlphaLossDeriv2 α =
        fun x ↦ (Real.sigmoid x ^ q * Real.sigmoid (-x)) *
          (Real.sigmoid x - q * Real.sigmoid (-x)) :=
    funext (marginAlphaLossDeriv2_def α)
  have hprod :
      HasDerivAt (fun x ↦ Real.sigmoid x ^ q * Real.sigmoid (-x))
        ((q * Real.sigmoid z ^ q * Real.sigmoid (-z)) * Real.sigmoid (-z) +
          Real.sigmoid z ^ q * (-Real.sigmoid z * Real.sigmoid (-z))) z :=
    (hasDerivAt_sigmoid_rpow q z).mul (hasDerivAt_sigmoid_neg z)
  have hlin :
      HasDerivAt (fun x ↦ Real.sigmoid x - q * Real.sigmoid (-x))
        (Real.sigmoid z * Real.sigmoid (-z) - q * (-Real.sigmoid z * Real.sigmoid (-z))) z := by
    refine ((Real.hasDerivAt_sigmoid z).sub ((hasDerivAt_sigmoid_neg z).const_mul q)).congr_deriv ?_
    rw [← Real.sigmoid_neg]
  rw [heq, marginAlphaLossDeriv3_def]
  refine (hprod.mul hlin).congr_deriv ?_
  dsimp only [q]
  ring

/-- Closed-form derivative `deriv (marginAlphaLossDeriv2 α) = marginAlphaLossDeriv3 α`. -/
theorem deriv_marginAlphaLossDeriv2 (α : ℝ≥0∞) :
    deriv (marginAlphaLossDeriv2 α) = marginAlphaLossDeriv3 α :=
  funext fun z ↦ (hasDerivAt_marginAlphaLossDeriv2 α z).deriv

/-- Third iterated derivative `iteratedDeriv 3 (marginAlphaLoss α) = marginAlphaLossDeriv3 α`
for $\alpha > 0$. -/
theorem iteratedDeriv_three_marginAlphaLoss {α : ℝ≥0∞} (hα : 0 < α) :
    iteratedDeriv 3 (marginAlphaLoss α) = marginAlphaLossDeriv3 α := by
  rw [iteratedDeriv_succ, iteratedDeriv_two_marginAlphaLoss hα,
    deriv_marginAlphaLossDeriv2 α]

/-- For every $\alpha > 0$ and $n \in \mathbb{N}$, `marginAlphaLoss α` is $C^n$-smooth on
$\mathbb{R}$. -/
theorem contDiff_marginAlphaLoss {α : ℝ≥0∞} (hα : 0 < α) (n : ℕ) :
    ContDiff ℝ n (marginAlphaLoss α) := by
  have hsig : ContDiff ℝ n Real.sigmoid := contDiff_sigmoid.of_le le_top
  by_cases hone : α = 1
  · subst hone
    rw [funext marginAlphaLoss_one]
    exact (hsig.log fun z ↦ (Real.sigmoid_pos z).ne').neg
  · rw [funext (marginAlphaLoss_eq_inv_sub_mul hα hone)]
    exact contDiff_const.mul
      (contDiff_const.sub (hsig.rpow_const_of_ne fun z ↦ (Real.sigmoid_pos z).ne'))

/-- For every $\alpha > 0$, `marginAlphaLoss α` is $C^\infty$-smooth on $\mathbb{R}$. -/
theorem contDiff_infty_marginAlphaLoss {α : ℝ≥0∞} (hα : 0 < α) :
    ContDiff ℝ ∞ (marginAlphaLoss α) :=
  contDiff_infty.mpr (contDiff_marginAlphaLoss hα)

/-- For every $\alpha > 0$ and $z \in \mathbb{R}$, the first derivative `marginAlphaLossDeriv α z`
is strictly negative. -/
theorem marginAlphaLossDeriv_neg {α : ℝ≥0∞} (hα : 0 < α) (z : ℝ) :
    marginAlphaLossDeriv α z < 0 := by
  by_cases htop : α = ⊤
  · subst htop; rw [marginAlphaLossDeriv_top]
    nlinarith [Real.sigmoid_pos z, Real.sigmoid_pos (-z)]
  · have ha : 0 < α.toReal := ENNReal.toReal_pos hα.ne' htop
    rw [← ENNReal.ofReal_toReal htop, marginAlphaLossDeriv_eq_exp ha z]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (Real.exp_pos (-z))) (by positivity)

/-- For every $\alpha > 0$, `marginAlphaLoss α` is strictly decreasing on $\mathbb{R}$. -/
theorem strictAnti_marginAlphaLoss {α : ℝ≥0∞} (hα : 0 < α) :
    StrictAnti (marginAlphaLoss α) :=
  strictAnti_of_hasDerivAt_neg (hasDerivAt_marginAlphaLoss hα) (marginAlphaLossDeriv_neg hα)

/-- For every $\alpha \ge 1$ and $z \in \mathbb{R}$, `|marginAlphaLossDeriv α z| < 1`. -/
theorem abs_marginAlphaLossDeriv_lt_one {α : ℝ≥0∞} (h1 : 1 ≤ α) (z : ℝ) :
    |marginAlphaLossDeriv α z| < 1 := by
  have hq : 0 ≤ 1 - α⁻¹.toReal := by
    by_cases htop : α = ⊤
    · subst htop; simp
    · rw [ENNReal.toReal_inv]
      exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono htop h1))
  have hpow_nonneg : 0 ≤ Real.sigmoid z ^ (1 - α⁻¹.toReal) :=
    Real.rpow_nonneg (Real.sigmoid_nonneg z) _
  have hpow_le : Real.sigmoid z ^ (1 - α⁻¹.toReal) ≤ 1 :=
    Real.rpow_le_one (Real.sigmoid_nonneg z) (Real.sigmoid_le_one z) hq
  have hs_pos : 0 < Real.sigmoid (-z) := Real.sigmoid_pos (-z)
  have hs_lt : Real.sigmoid (-z) < 1 := Real.sigmoid_lt_one (-z)
  rw [marginAlphaLossDeriv_def, abs_mul, abs_neg, abs_of_nonneg hpow_nonneg, abs_of_pos hs_pos]
  nlinarith

/-- For every $\alpha \ge 1$ and $z \in \mathbb{R}$, `|marginAlphaLossDeriv α z| ≤ 1`. -/
theorem abs_marginAlphaLossDeriv_le_one {α : ℝ≥0∞} (h1 : 1 ≤ α) (z : ℝ) :
    |marginAlphaLossDeriv α z| ≤ 1 :=
  (abs_marginAlphaLossDeriv_lt_one h1 z).le

/-- For every $\alpha \ge 1$, `marginAlphaLoss α` is globally $1$-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_one_marginAlphaLoss {α : ℝ≥0∞} (h1 : 1 ≤ α) :
    LipschitzWith 1 (marginAlphaLoss α) := by
  have hα0 : 0 < α := zero_lt_one.trans_le h1
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun z ↦ (hasDerivAt_marginAlphaLoss hα0 z).differentiableAt) fun z ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, deriv_marginAlphaLoss hα0, NNReal.coe_one]
  exact abs_marginAlphaLossDeriv_le_one h1 z

end Derivatives

/-! ### Convexity and quasiconvexity phase transitions -/

section Convexity

private lemma one_sub_inv_toReal_pos {α : ℝ≥0∞} (h1 : 1 < α) : 0 < 1 - α⁻¹.toReal := by
  by_cases htop : α = ⊤
  · subst htop; simp
  · rw [ENNReal.toReal_inv]
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀
      (by simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top htop).mpr h1))

private lemma marginAlphaLossDeriv2_factor (α : ℝ≥0∞) (z : ℝ) :
    marginAlphaLossDeriv2 α z =
      (Real.sigmoid z ^ (1 - α⁻¹.toReal) * Real.sigmoid (-z) ^ 2) *
        (Real.exp z - (1 - α⁻¹.toReal)) := by
  rw [marginAlphaLossDeriv2_def, sigmoid_eq_sigmoid_neg_mul_exp z]
  ring

private lemma marginAlphaLossDeriv2_prefactor_pos (α : ℝ≥0∞) (z : ℝ) :
    0 < Real.sigmoid z ^ (1 - α⁻¹.toReal) * Real.sigmoid (-z) ^ 2 :=
  mul_pos (Real.rpow_pos_of_pos (Real.sigmoid_pos z) _) (sq_pos_of_pos (Real.sigmoid_pos (-z)))

/-- For $0 < \alpha \le 1$, the second derivative `marginAlphaLossDeriv2 α z` is strictly positive
for all $z \in \mathbb{R}$. -/
theorem marginAlphaLossDeriv2_pos_of_le_one {α : ℝ≥0∞} (hα0 : 0 < α) (hα1 : α ≤ 1) (z : ℝ) :
    0 < marginAlphaLossDeriv2 α z := by
  have htop : α ≠ ⊤ := (lt_of_le_of_lt hα1 ENNReal.one_lt_top).ne
  have ha0 : 0 < α.toReal := ENNReal.toReal_pos hα0.ne' htop
  have ha1 : α.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hα1
  have hq : 1 - α⁻¹.toReal ≤ 0 := by
    rw [ENNReal.toReal_inv]; exact sub_nonpos.mpr (one_le_inv₀ ha0 |>.mpr ha1)
  rw [marginAlphaLossDeriv2_factor]
  exact mul_pos (marginAlphaLossDeriv2_prefactor_pos α z) (by linarith [Real.exp_pos z])

/-- For $0 < \alpha \le 1$, `marginAlphaLoss α` is strictly convex on $\mathbb{R}$. -/
theorem strictConvexOn_marginAlphaLoss {α : ℝ≥0∞} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    StrictConvexOn ℝ Set.univ (marginAlphaLoss α) := by
  refine strictConvexOn_univ_of_deriv2_pos (continuous_marginAlphaLoss hα0) fun z ↦ ?_
  change 0 < deriv (deriv (marginAlphaLoss α)) z
  rw [deriv_marginAlphaLoss hα0, deriv_marginAlphaLossDeriv α]
  exact marginAlphaLossDeriv2_pos_of_le_one hα0 hα1 z

/-- For $0 < \alpha \le 1$, `marginAlphaLoss α` is globally convex on $\mathbb{R}$. -/
theorem convexOn_marginAlphaLoss {α : ℝ≥0∞} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ConvexOn ℝ Set.univ (marginAlphaLoss α) :=
  (strictConvexOn_marginAlphaLoss hα0 hα1).convexOn

/-- For $\alpha > 1$, `marginAlphaLossDeriv2 α z < 0` holds if and only if
$z < \log(1 - \alpha^{-1}.\mathrm{toReal})$. -/
theorem marginAlphaLossDeriv2_lt_zero_iff {α : ℝ≥0∞} (h1 : 1 < α) (z : ℝ) :
    marginAlphaLossDeriv2 α z < 0 ↔ z < Real.log (1 - α⁻¹.toReal) := by
  have hc := marginAlphaLossDeriv2_prefactor_pos α z
  rw [marginAlphaLossDeriv2_factor, Real.lt_log_iff_exp_lt (one_sub_inv_toReal_pos h1)]
  exact ⟨fun h ↦ sub_neg.mp (neg_of_mul_neg_right h hc.le),
    fun h ↦ mul_neg_of_pos_of_neg hc (sub_neg.mpr h)⟩

/-- For $\alpha > 1$, `marginAlphaLossDeriv2 α z = 0` holds if and only if
$z = \log(1 - \alpha^{-1}.\mathrm{toReal})$. -/
theorem marginAlphaLossDeriv2_eq_zero_iff {α : ℝ≥0∞} (h1 : 1 < α) (z : ℝ) :
    marginAlphaLossDeriv2 α z = 0 ↔ z = Real.log (1 - α⁻¹.toReal) := by
  have hq := one_sub_inv_toReal_pos h1
  rw [marginAlphaLossDeriv2_factor, mul_eq_zero_iff_left
    (marginAlphaLossDeriv2_prefactor_pos α z).ne', sub_eq_zero]
  exact ⟨fun h ↦ by rw [← h, Real.log_exp], fun h ↦ by rw [h, Real.exp_log hq]⟩

/-- For $\alpha > 1$, `0 < marginAlphaLossDeriv2 α z` holds if and only if
$\log(1 - \alpha^{-1}.\mathrm{toReal}) < z$. -/
theorem marginAlphaLossDeriv2_pos_iff {α : ℝ≥0∞} (h1 : 1 < α) (z : ℝ) :
    0 < marginAlphaLossDeriv2 α z ↔ Real.log (1 - α⁻¹.toReal) < z := by
  rw [marginAlphaLossDeriv2_factor, mul_pos_iff_of_pos_left
    (marginAlphaLossDeriv2_prefactor_pos α z), sub_pos,
    Real.log_lt_iff_lt_exp (one_sub_inv_toReal_pos h1)]

/-- At $\alpha = \top$, `marginAlphaLossDeriv2 ⊤ z < 0` holds if and only if $z < 0$. -/
theorem marginAlphaLossDeriv2_top_lt_zero_iff (z : ℝ) :
    marginAlphaLossDeriv2 ⊤ z < 0 ↔ z < 0 := by
  simpa using marginAlphaLossDeriv2_lt_zero_iff ENNReal.one_lt_top z

/-- For every $\alpha > 1$, `marginAlphaLoss α` fails to be globally convex on $\mathbb{R}$. -/
theorem not_convexOn_marginAlphaLoss {α : ℝ≥0∞} (hα : 1 < α) :
    ¬ConvexOn ℝ Set.univ (marginAlphaLoss α) := by
  intro hconv
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hmono : MonotoneOn (marginAlphaLossDeriv α) Set.univ := by
    simpa only [deriv_marginAlphaLoss hα0] using
      hconv.monotoneOn_deriv fun z _ ↦ (hasDerivAt_marginAlphaLoss hα0 z).differentiableAt
  let c := Real.log (1 - α⁻¹.toReal)
  have hcont : Continuous (marginAlphaLossDeriv α) :=
    continuous_iff_continuousAt.mpr fun z ↦ (hasDerivAt_marginAlphaLossDeriv α z).continuousAt
  have hanti : StrictAntiOn (marginAlphaLossDeriv α) (Set.Icc (c - 2) (c - 1)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc (c - 2) (c - 1)) hcont.continuousOn fun z hz ↦ ?_
    rw [interior_Icc] at hz
    rw [(hasDerivAt_marginAlphaLossDeriv α z).deriv, marginAlphaLossDeriv2_lt_zero_iff hα z]
    linarith [hz.2]
  have hlt : marginAlphaLossDeriv α (c - 1) < marginAlphaLossDeriv α (c - 2) :=
    hanti ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  have hle : marginAlphaLossDeriv α (c - 2) ≤ marginAlphaLossDeriv α (c - 1) :=
    hmono (Set.mem_univ _) (Set.mem_univ _) (by linarith)
  linarith

/-- For every $\alpha > 0$, `marginAlphaLoss α` is globally quasiconvex on $\mathbb{R}$. -/
theorem quasiconvexOn_marginAlphaLoss {α : ℝ≥0∞} (hα : 0 < α) :
    QuasiconvexOn ℝ Set.univ (marginAlphaLoss α) :=
  (strictAnti_marginAlphaLoss hα).antitone.quasiconvexOn

end Convexity

/-! ### Parity, tail monotonicity, and relative derivative bounds -/

section ParityAndBounds

/-- Reflection identity of the logistic loss ($\alpha = 1$):
`marginAlphaLoss 1 (-z) = marginAlphaLoss 1 z + z`. -/
theorem marginAlphaLoss_one_neg (z : ℝ) :
    marginAlphaLoss 1 (-z) = marginAlphaLoss 1 z + z := by
  rw [marginAlphaLoss_one, marginAlphaLoss_one, sigmoid_eq_sigmoid_neg_mul_exp z,
    Real.log_mul (Real.sigmoid_pos (-z)).ne' (Real.exp_pos z).ne', Real.log_exp]
  ring

/-- Reflection sum identity of the sigmoid loss ($\alpha = \top$):
`marginAlphaLoss ⊤ z + marginAlphaLoss ⊤ (-z) = 1`. -/
theorem marginAlphaLoss_top_add_neg (z : ℝ) :
    marginAlphaLoss ⊤ z + marginAlphaLoss ⊤ (-z) = 1 := by
  rw [marginAlphaLoss_top, marginAlphaLoss_top]
  linarith [sigmoid_add_sigmoid_neg z]

/-- Reflection symmetry of the first derivative at $\alpha = 1$:
`marginAlphaLossDeriv 1 (-z) = -1 - marginAlphaLossDeriv 1 z`. -/
theorem marginAlphaLossDeriv_one_neg (z : ℝ) :
    marginAlphaLossDeriv 1 (-z) = -1 - marginAlphaLossDeriv 1 z := by
  simp only [marginAlphaLossDeriv_one, neg_neg]
  linarith [sigmoid_add_sigmoid_neg z]

/-- Even parity of the second derivative at $\alpha = 1$:
`marginAlphaLossDeriv2 1 (-z) = marginAlphaLossDeriv2 1 z`. -/
theorem marginAlphaLossDeriv2_one_neg (z : ℝ) :
    marginAlphaLossDeriv2 1 (-z) = marginAlphaLossDeriv2 1 z := by
  simp only [marginAlphaLossDeriv2_one, neg_neg]; ring

/-- Odd parity of the third derivative at $\alpha = 1$:
`marginAlphaLossDeriv3 1 (-z) = -marginAlphaLossDeriv3 1 z`. -/
theorem marginAlphaLossDeriv3_one_neg (z : ℝ) :
    marginAlphaLossDeriv3 1 (-z) = -marginAlphaLossDeriv3 1 z := by
  simp only [marginAlphaLossDeriv3_one, neg_neg]; ring

/-- Even parity of the first derivative at $\alpha = \top$:
`marginAlphaLossDeriv ⊤ (-z) = marginAlphaLossDeriv ⊤ z`. -/
theorem marginAlphaLossDeriv_top_neg (z : ℝ) :
    marginAlphaLossDeriv ⊤ (-z) = marginAlphaLossDeriv ⊤ z := by
  simp only [marginAlphaLossDeriv_top, neg_neg]; ring

/-- Odd parity of the second derivative at $\alpha = \top$:
`marginAlphaLossDeriv2 ⊤ (-z) = -marginAlphaLossDeriv2 ⊤ z`. -/
theorem marginAlphaLossDeriv2_top_neg (z : ℝ) :
    marginAlphaLossDeriv2 ⊤ (-z) = -marginAlphaLossDeriv2 ⊤ z := by
  simp only [marginAlphaLossDeriv2_top, neg_neg]; ring

/-- Even parity of the third derivative at $\alpha = \top$:
`marginAlphaLossDeriv3 ⊤ (-z) = marginAlphaLossDeriv3 ⊤ z`. -/
theorem marginAlphaLossDeriv3_top_neg (z : ℝ) :
    marginAlphaLossDeriv3 ⊤ (-z) = marginAlphaLossDeriv3 ⊤ z := by
  simp only [marginAlphaLossDeriv3_top, neg_neg]; ring

/-- Cross-order derivative identity `marginAlphaLossDeriv ⊤ z = -marginAlphaLossDeriv2 1 z`. -/
theorem marginAlphaLossDeriv_top_eq_neg_deriv2_one (z : ℝ) :
    marginAlphaLossDeriv ⊤ z = -marginAlphaLossDeriv2 1 z := by
  rw [marginAlphaLossDeriv_top, marginAlphaLossDeriv2_one, neg_mul]

/-- Cross-order derivative identity `marginAlphaLossDeriv2 ⊤ z = -marginAlphaLossDeriv3 1 z`. -/
theorem marginAlphaLossDeriv2_top_eq_neg_deriv3_one (z : ℝ) :
    marginAlphaLossDeriv2 ⊤ z = -marginAlphaLossDeriv3 1 z := by
  rw [marginAlphaLossDeriv2_top, marginAlphaLossDeriv3_one]; ring

/-- Strict global second-derivative domination of the sigmoid loss by the logistic loss:
`|marginAlphaLossDeriv2 ⊤ z| < |marginAlphaLossDeriv2 1 z|` for all $z \in \mathbb{R}$. -/
theorem abs_marginAlphaLossDeriv2_top_lt_one (z : ℝ) :
    |marginAlphaLossDeriv2 ⊤ z| < |marginAlphaLossDeriv2 1 z| := by
  have hu : 0 < Real.sigmoid z * Real.sigmoid (-z) :=
    mul_pos (Real.sigmoid_pos z) (Real.sigmoid_pos (-z))
  have hdiff : |Real.sigmoid z - Real.sigmoid (-z)| < 1 := by
    rw [abs_lt]
    have hsum := sigmoid_add_sigmoid_neg z
    constructor <;> linarith [Real.sigmoid_pos z, Real.sigmoid_lt_one z]
  rw [marginAlphaLossDeriv2_top, marginAlphaLossDeriv2_one, abs_mul, abs_of_pos hu]
  simpa using mul_lt_mul_of_pos_left hdiff hu

/-- Global second-derivative comparison `|marginAlphaLossDeriv2 ⊤ z| ≤ |marginAlphaLossDeriv2 1 z|`
for all $z \in \mathbb{R}$. -/
theorem abs_marginAlphaLossDeriv2_top_le_one (z : ℝ) :
    |marginAlphaLossDeriv2 ⊤ z| ≤ |marginAlphaLossDeriv2 1 z| :=
  (abs_marginAlphaLossDeriv2_top_lt_one z).le

private lemma abs_marginAlphaLossDeriv3_top_lt_one_iff_of_nonneg {z : ℝ} (hz : 0 ≤ z) :
    |marginAlphaLossDeriv3 ⊤ z| < |marginAlphaLossDeriv3 1 z| ↔ Real.log 2 < z := by
  let p := Real.sigmoid z * Real.sigmoid (-z)
  let v := Real.sigmoid z - Real.sigmoid (-z)
  have hp : 0 < p := mul_pos (Real.sigmoid_pos z) (Real.sigmoid_pos (-z))
  have hv_nonneg : 0 ≤ v := sub_nonneg.mpr (Real.sigmoid_le (by linarith))
  have hv_lt_one : v < 1 := by
    dsimp only [v]; linarith [sigmoid_add_sigmoid_neg z, Real.sigmoid_pos (-z)]
  have htop_eq : marginAlphaLossDeriv3 ⊤ z = p * ((1 - 3 * v ^ 2) / 2) := by
    rw [marginAlphaLossDeriv3_top]
    have hpoly :
        -Real.sigmoid z ^ 2 + 4 * Real.sigmoid z * Real.sigmoid (-z) - Real.sigmoid (-z) ^ 2 =
          ((Real.sigmoid z + Real.sigmoid (-z)) ^ 2 - 3 * v ^ 2) / 2 := by
      dsimp only [v]; ring
    rw [hpoly, sigmoid_add_sigmoid_neg z, one_pow]
  have hone_eq : marginAlphaLossDeriv3 1 z = p * (-v) := by
    rw [marginAlphaLossDeriv3_one]; dsimp only [p, v]; ring
  have h1 : |marginAlphaLossDeriv3 ⊤ z| = p * (|1 - 3 * v ^ 2| / 2) := by
    rw [htop_eq, abs_mul, abs_of_pos hp, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h2 : |marginAlphaLossDeriv3 1 z| = p * v := by
    rw [hone_eq, abs_mul, abs_of_pos hp, abs_neg, abs_of_nonneg hv_nonneg]
  have hv_alg : |1 - 3 * v ^ 2| / 2 < v ↔ 1 / 3 < v := by
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2), abs_lt]
    constructor
    · intro h
      by_contra! hle
      nlinarith
    · intro h
      constructor <;> nlinarith [mul_pos (sub_pos.mpr hv_lt_one) (by linarith : 0 < 1 + 3 * v)]
  have hexp_iff : 1 / 3 < v ↔ Real.log 2 < z := by
    have hsum := sigmoid_add_sigmoid_neg z
    have hprod : Real.sigmoid (-z) * (1 + Real.exp z) = 1 := by
      have := sigmoid_eq_sigmoid_neg_mul_exp z; linarith
    have hs_pos : 0 < Real.sigmoid (-z) := Real.sigmoid_pos (-z)
    have hv_sig : 1 / 3 < v ↔ Real.sigmoid (-z) < 1 / 3 := by
      change 1 / 3 < Real.sigmoid z - Real.sigmoid (-z) ↔ _
      constructor <;> intro h <;> linarith
    rw [hv_sig, Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 2)]
    constructor <;> intro h <;> nlinarith
  rw [h1, h2, mul_lt_mul_iff_right₀ hp, hv_alg, hexp_iff]

/-- Exact tail third-derivative comparison equivalence:
`|marginAlphaLossDeriv3 ⊤ z| < |marginAlphaLossDeriv3 1 z|` holds if and only if
`Real.log 2 < |z|`. -/
theorem abs_marginAlphaLossDeriv3_top_lt_one_iff (z : ℝ) :
    |marginAlphaLossDeriv3 ⊤ z| < |marginAlphaLossDeriv3 1 z| ↔ Real.log 2 < |z| := by
  rcases le_or_gt 0 z with hz | hz
  · rw [abs_of_nonneg hz]
    exact abs_marginAlphaLossDeriv3_top_lt_one_iff_of_nonneg hz
  · have h := abs_marginAlphaLossDeriv3_top_lt_one_iff_of_nonneg (neg_nonneg.mpr hz.le)
    rwa [marginAlphaLossDeriv3_top_neg, marginAlphaLossDeriv3_one_neg, abs_neg,
      ← abs_of_neg hz] at h

/-- Tail third-derivative domination: whenever `Real.log 2 < |z|`,
`|marginAlphaLossDeriv3 ⊤ z| < |marginAlphaLossDeriv3 1 z|`. -/
theorem abs_marginAlphaLossDeriv3_top_lt_one {z : ℝ} (hz : Real.log 2 < |z|) :
    |marginAlphaLossDeriv3 ⊤ z| < |marginAlphaLossDeriv3 1 z| :=
  (abs_marginAlphaLossDeriv3_top_lt_one_iff z).mpr hz

/-- Tail third-derivative bound: whenever `Real.log 2 < |z|`,
`|marginAlphaLossDeriv3 ⊤ z| ≤ |marginAlphaLossDeriv3 1 z|`. -/
theorem abs_marginAlphaLossDeriv3_top_le_one {z : ℝ} (hz : Real.log 2 < |z|) :
    |marginAlphaLossDeriv3 ⊤ z| ≤ |marginAlphaLossDeriv3 1 z| :=
  (abs_marginAlphaLossDeriv3_top_lt_one hz).le

private lemma log_two_add_sqrt_three_pos : 0 < Real.log (2 + Real.sqrt 3) := by
  apply Real.log_pos
  have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- On the closed ray $[\log(2 + \sqrt{3}), \infty)$,
$z \mapsto |\mathrm{marginAlphaLossDeriv2}\;1\;z|$ is strictly decreasing. -/
theorem strictAntiOn_abs_marginAlphaLossDeriv2_one_Ici :
    StrictAntiOn (fun z : ℝ ↦ |marginAlphaLossDeriv2 1 z|)
      (Set.Ici (Real.log (2 + Real.sqrt 3))) := by
  have hcont : Continuous (marginAlphaLossDeriv2 1) :=
    continuous_iff_continuousAt.mpr fun z ↦ (hasDerivAt_marginAlphaLossDeriv2 1 z).continuousAt
  have hanti : StrictAntiOn (marginAlphaLossDeriv2 1) (Set.Ici (Real.log (2 + Real.sqrt 3))) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici _) hcont.continuousOn fun z hz ↦ ?_
    rw [interior_Ici] at hz
    have hz_pos : 0 < z := log_two_add_sqrt_three_pos.trans hz
    rw [(hasDerivAt_marginAlphaLossDeriv2 1 z).deriv, marginAlphaLossDeriv3_one]
    exact mul_neg_of_pos_of_neg (mul_pos (Real.sigmoid_pos z) (Real.sigmoid_pos (-z)))
      (sub_neg.mpr (Real.sigmoid_lt (by linarith)))
  intro x hx y hy hxy
  have hpos (w : ℝ) : 0 < marginAlphaLossDeriv2 1 w := by
    rw [marginAlphaLossDeriv2_one]; exact mul_pos (Real.sigmoid_pos w) (Real.sigmoid_pos (-w))
  dsimp only
  rw [abs_of_pos (hpos y), abs_of_pos (hpos x)]
  exact hanti hx hy hxy

/-- On the closed ray $[\log(2 + \sqrt{3}), \infty)$,
$z \mapsto |\mathrm{marginAlphaLossDeriv2}\;\top\;z|$ is strictly decreasing. -/
theorem strictAntiOn_abs_marginAlphaLossDeriv2_top_Ici :
    StrictAntiOn (fun z : ℝ ↦ |marginAlphaLossDeriv2 ⊤ z|)
      (Set.Ici (Real.log (2 + Real.sqrt 3))) := by
  have hpos : ∀ w ∈ Set.Ici (Real.log (2 + Real.sqrt 3)), 0 < marginAlphaLossDeriv2 ⊤ w := by
    intro w hw
    have hw_pos : 0 < w := log_two_add_sqrt_three_pos.trans_le hw
    rw [marginAlphaLossDeriv2_top]
    exact mul_pos (mul_pos (Real.sigmoid_pos w) (Real.sigmoid_pos (-w)))
      (sub_pos.mpr (Real.sigmoid_lt (by linarith)))
  have hcont : Continuous (marginAlphaLossDeriv2 ⊤) :=
    continuous_iff_continuousAt.mpr fun z ↦ (hasDerivAt_marginAlphaLossDeriv2 ⊤ z).continuousAt
  have hanti : StrictAntiOn (marginAlphaLossDeriv2 ⊤) (Set.Ici (Real.log (2 + Real.sqrt 3))) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici _) hcont.continuousOn fun z hz ↦ ?_
    rw [interior_Ici] at hz
    have hexp : 2 + Real.sqrt 3 < Real.exp z := by
      simpa [Real.exp_log (by positivity : (0 : ℝ) < 2 + Real.sqrt 3)] using Real.exp_lt_exp.mpr hz
    have hsq : 3 < (Real.exp z - 2) ^ 2 := by
      have h := pow_lt_pow_left₀ (by linarith : Real.sqrt 3 < Real.exp z - 2)
        (Real.sqrt_nonneg 3) (by decide : 2 ≠ 0)
      simpa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] using h
    have hpoly :
        -Real.sigmoid z ^ 2 + 4 * Real.sigmoid z * Real.sigmoid (-z) - Real.sigmoid (-z) ^ 2 =
          -Real.sigmoid (-z) ^ 2 * ((Real.exp z - 2) ^ 2 - 3) := by
      rw [sigmoid_eq_sigmoid_neg_mul_exp z]; ring
    rw [(hasDerivAt_marginAlphaLossDeriv2 ⊤ z).deriv, marginAlphaLossDeriv3_top, hpoly]
    exact mul_neg_of_pos_of_neg (mul_pos (Real.sigmoid_pos z) (Real.sigmoid_pos (-z)))
      (by nlinarith [sq_pos_of_pos (Real.sigmoid_pos (-z))])
  intro x hx y hy hxy
  dsimp only
  rw [abs_of_pos (hpos y hy), abs_of_pos (hpos x hx)]
  exact hanti hx hy hxy

/-- On the closed ray $[\log(2 + \sqrt{3}), \infty)$,
$z \mapsto |\mathrm{marginAlphaLossDeriv3}\;1\;z|$ is strictly decreasing. -/
theorem strictAntiOn_abs_marginAlphaLossDeriv3_one_Ici :
    StrictAntiOn (fun z : ℝ ↦ |marginAlphaLossDeriv3 1 z|)
      (Set.Ici (Real.log (2 + Real.sqrt 3))) := by
  have heq : (fun z : ℝ ↦ |marginAlphaLossDeriv3 1 z|) =
      fun z : ℝ ↦ |marginAlphaLossDeriv2 ⊤ z| :=
    funext fun z ↦ by rw [marginAlphaLossDeriv2_top_eq_neg_deriv3_one, abs_neg]
  exact heq ▸ strictAntiOn_abs_marginAlphaLossDeriv2_top_Ici

/-- On the open tail $(\log(2 + \sqrt{3}), \infty)$,
$z \mapsto |\mathrm{marginAlphaLossDeriv2}\;1\;z|$ is strictly decreasing. -/
theorem strictAntiOn_abs_marginAlphaLossDeriv2_one :
    StrictAntiOn (fun z : ℝ ↦ |marginAlphaLossDeriv2 1 z|)
      (Set.Ioi (Real.log (2 + Real.sqrt 3))) :=
  strictAntiOn_abs_marginAlphaLossDeriv2_one_Ici.mono Set.Ioi_subset_Ici_self

/-- On the open tail $(\log(2 + \sqrt{3}), \infty)$,
$z \mapsto |\mathrm{marginAlphaLossDeriv2}\;\top\;z|$ is strictly decreasing. -/
theorem strictAntiOn_abs_marginAlphaLossDeriv2_top :
    StrictAntiOn (fun z : ℝ ↦ |marginAlphaLossDeriv2 ⊤ z|)
      (Set.Ioi (Real.log (2 + Real.sqrt 3))) :=
  strictAntiOn_abs_marginAlphaLossDeriv2_top_Ici.mono Set.Ioi_subset_Ici_self

/-- On the open tail $(\log(2 + \sqrt{3}), \infty)$,
$z \mapsto |\mathrm{marginAlphaLossDeriv3}\;1\;z|$ is strictly decreasing. -/
theorem strictAntiOn_abs_marginAlphaLossDeriv3_one :
    StrictAntiOn (fun z : ℝ ↦ |marginAlphaLossDeriv3 1 z|)
      (Set.Ioi (Real.log (2 + Real.sqrt 3))) :=
  strictAntiOn_abs_marginAlphaLossDeriv3_one_Ici.mono Set.Ioi_subset_Ici_self

end ParityAndBounds

/-! ### Conditional alpha-risk and classification-calibration -/

section Calibration

/-- Conditional $\alpha$-risk
$R_\alpha(\eta, z) := \eta \ell_\alpha(z) + (1 - \eta) \ell_\alpha(-z)$
for class-posterior probability $\eta \in \mathbb{R}$ and margin $z \in \mathbb{R}$. -/
noncomputable def condAlphaRisk (α : ℝ≥0∞) (η z : ℝ) : ℝ :=
  η * marginAlphaLoss α z + (1 - η) * marginAlphaLoss α (-z)

/-- Definitional expansion of `ProbabilityTheory.condAlphaRisk`. -/
theorem condAlphaRisk_def (α : ℝ≥0∞) (η z : ℝ) :
    condAlphaRisk α η z = η * marginAlphaLoss α z + (1 - η) * marginAlphaLoss α (-z) := by
  rfl

/-- For $\alpha > 0$ and $\eta \in [0, 1]$, `condAlphaRisk α η z` is nonnegative for all
$z \in \mathbb{R}$. -/
theorem condAlphaRisk_nonneg {α : ℝ≥0∞} (hα : 0 < α) {η : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (z : ℝ) : 0 ≤ condAlphaRisk α η z := by
  rw [condAlphaRisk_def]
  exact add_nonneg (mul_nonneg hη.1 (marginAlphaLoss_nonneg hα z))
    (mul_nonneg (sub_nonneg.mpr hη.2) (marginAlphaLoss_nonneg hα (-z)))

/-- Bayes-optimal margin $z^*_\alpha(\eta) := \alpha.\mathrm{toReal} \cdot \log(\eta / (1 - \eta))$
for finite order $\alpha$ and posterior probability $\eta \in (0, 1)$. -/
noncomputable def condAlphaOptMargin (α : ℝ≥0∞) (η : ℝ) : ℝ :=
  α.toReal * Real.log (η / (1 - η))

/-- Definitional expansion of `ProbabilityTheory.condAlphaOptMargin`. -/
theorem condAlphaOptMargin_def (α : ℝ≥0∞) (η : ℝ) :
    condAlphaOptMargin α η = α.toReal * Real.log (η / (1 - η)) := by
  rfl

/-- For finite $0 < \alpha < \top$ and $\eta \in (0, 1)$, `0 < condAlphaOptMargin α η` holds if and
only if $1 / 2 < \eta$. -/
theorem condAlphaOptMargin_pos_iff {α : ℝ≥0∞} (hα0 : 0 < α) (hα_top : α < ⊤) {η : ℝ}
    (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    0 < condAlphaOptMargin α η ↔ 1 / 2 < η := by
  have ha : 0 < α.toReal := ENNReal.toReal_pos hα0.ne' hα_top.ne
  have h1η : 0 < 1 - η := sub_pos.mpr hη.2
  rw [condAlphaOptMargin_def, mul_pos_iff_of_pos_left ha,
    Real.log_pos_iff (div_pos hη.1 h1η).le, one_lt_div h1η]
  constructor <;> intro h <;> linarith

/-- For finite $0 < \alpha < \top$ and $\eta \in (0, 1)$, `condAlphaOptMargin α η < 0` holds if and
only if $\eta < 1 / 2$. -/
theorem condAlphaOptMargin_neg_iff {α : ℝ≥0∞} (hα0 : 0 < α) (hα_top : α < ⊤) {η : ℝ}
    (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    condAlphaOptMargin α η < 0 ↔ η < 1 / 2 := by
  have ha : 0 < α.toReal := ENNReal.toReal_pos hα0.ne' hα_top.ne
  have h1η : 0 < 1 - η := sub_pos.mpr hη.2
  have hratio : 0 < η / (1 - η) := div_pos hη.1 h1η
  have hmul : α.toReal * Real.log (η / (1 - η)) < 0 ↔ Real.log (η / (1 - η)) < 0 :=
    ⟨fun h ↦ neg_of_mul_neg_right h ha.le, mul_neg_of_pos_of_neg ha⟩
  have hlog : Real.log (η / (1 - η)) < 0 ↔ η / (1 - η) < 1 :=
    ⟨fun h ↦ by by_contra! hge; exact not_lt_of_ge (Real.log_nonneg hge) h, Real.log_neg hratio⟩
  rw [condAlphaOptMargin_def, hmul, hlog, div_lt_one h1η]
  constructor <;> intro h <;> linarith

/-- For finite $0 < \alpha < \top$ and $\eta \in (0, 1)$, `condAlphaOptMargin α η = 0` holds if and
only if $\eta = 1 / 2$. -/
theorem condAlphaOptMargin_eq_zero_iff {α : ℝ≥0∞} (hα0 : 0 < α) (hα_top : α < ⊤) {η : ℝ}
    (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    condAlphaOptMargin α η = 0 ↔ η = 1 / 2 := by
  constructor
  · intro h
    rcases lt_trichotomy η (1 / 2) with hlt | heq | hgt
    · exact absurd h ((condAlphaOptMargin_neg_iff hα0 hα_top hη).mpr hlt).ne
    · exact heq
    · exact absurd h ((condAlphaOptMargin_pos_iff hα0 hα_top hη).mpr hgt).ne'
  · rintro rfl
    rw [condAlphaOptMargin_def, show (1 / 2 : ℝ) / (1 - 1 / 2) = 1 by norm_num, Real.log_one,
      mul_zero]

private lemma hasDerivAt_condAlphaRisk_finite {α : ℝ≥0∞} (hα0 : 0 < α) (η x : ℝ) :
    HasDerivAt (condAlphaRisk α η)
      (Real.sigmoid (-x) ^ (1 - α⁻¹.toReal) * Real.sigmoid (-x) *
        Real.exp (x * (1 - α⁻¹.toReal)) * ((1 - η) * Real.exp (x / α.toReal) - η)) x := by
  let q := 1 - α⁻¹.toReal
  have hneg : HasDerivAt (fun t : ℝ ↦ marginAlphaLoss α (-t)) (-marginAlphaLossDeriv α (-x)) x := by
    refine ((hasDerivAt_marginAlphaLoss hα0 (-x)).comp x (hasDerivAt_neg x)).congr_deriv ?_; ring
  rw [funext (condAlphaRisk_def α η)]
  refine (((hasDerivAt_marginAlphaLoss hα0 x).const_mul η).add
    (hneg.const_mul (1 - η))).congr_deriv ?_
  have hsig := sigmoid_eq_sigmoid_neg_mul_exp x
  have hrpow : Real.sigmoid x ^ q = Real.sigmoid (-x) ^ q * Real.exp (x * q) := by
    rw [hsig, Real.mul_rpow (Real.sigmoid_pos (-x)).le (Real.exp_pos x).le, Real.exp_mul]
  have hexp_split : Real.exp x = Real.exp (x * q) * Real.exp (x / α.toReal) := by
    rw [← Real.exp_add]; congr 1; dsimp only [q]
    rw [ENNReal.toReal_inv α, div_eq_mul_inv]; ring
  rw [marginAlphaLossDeriv_def, marginAlphaLossDeriv_def, neg_neg]
  dsimp only [q] at hrpow hexp_split ⊢
  rw [hrpow, hsig, hexp_split]
  ring

private lemma strictAntiOn_condAlphaRisk_Iic {α : ℝ≥0∞} (hα0 : 0 < α) (hα_top : α < ⊤) {η : ℝ}
    (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    StrictAntiOn (condAlphaRisk α η) (Set.Iic (α.toReal * Real.log (η / (1 - η)))) := by
  have ha : 0 < α.toReal := ENNReal.toReal_pos hα0.ne' hα_top.ne
  have h1η : 0 < 1 - η := sub_pos.mpr hη.2
  have hcont : Continuous (condAlphaRisk α η) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_condAlphaRisk_finite hα0 η x).continuousAt
  refine strictAntiOn_of_deriv_neg (convex_Iic _) hcont.continuousOn fun x hx ↦ ?_
  rw [interior_Iic] at hx
  rw [(hasDerivAt_condAlphaRisk_finite hα0 η x).deriv]
  have hlt : Real.exp (x / α.toReal) < η / (1 - η) := by
    rw [← Real.exp_log (div_pos hη.1 h1η), Real.exp_lt_exp, div_lt_iff₀ ha, mul_comm]
    exact hx
  have hpos : 0 < Real.sigmoid (-x) ^ (1 - α⁻¹.toReal) * Real.sigmoid (-x) *
      Real.exp (x * (1 - α⁻¹.toReal)) :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos (Real.sigmoid_pos (-x)) _) (Real.sigmoid_pos (-x)))
      (Real.exp_pos _)
  exact mul_neg_of_pos_of_neg hpos (by linarith [(lt_div_iff₀ h1η).mp hlt])

private lemma strictMonoOn_condAlphaRisk_Ici {α : ℝ≥0∞} (hα0 : 0 < α) (hα_top : α < ⊤) {η : ℝ}
    (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    StrictMonoOn (condAlphaRisk α η) (Set.Ici (α.toReal * Real.log (η / (1 - η)))) := by
  have ha : 0 < α.toReal := ENNReal.toReal_pos hα0.ne' hα_top.ne
  have h1η : 0 < 1 - η := sub_pos.mpr hη.2
  have hcont : Continuous (condAlphaRisk α η) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_condAlphaRisk_finite hα0 η x).continuousAt
  refine strictMonoOn_of_deriv_pos (convex_Ici _) hcont.continuousOn fun x hx ↦ ?_
  rw [interior_Ici] at hx
  rw [(hasDerivAt_condAlphaRisk_finite hα0 η x).deriv]
  have hgt : η / (1 - η) < Real.exp (x / α.toReal) := by
    rw [← Real.exp_log (div_pos hη.1 h1η), Real.exp_lt_exp, lt_div_iff₀ ha, mul_comm]
    exact hx
  have hpos : 0 < Real.sigmoid (-x) ^ (1 - α⁻¹.toReal) * Real.sigmoid (-x) *
      Real.exp (x * (1 - α⁻¹.toReal)) :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos (Real.sigmoid_pos (-x)) _) (Real.sigmoid_pos (-x)))
      (Real.exp_pos _)
  exact mul_pos hpos (by linarith [(div_lt_iff₀ h1η).mp hgt])

/-- For finite positive $0 < \alpha < \top$ and interior posterior $\eta \in (0, 1)$, a margin
$z \in \mathbb{R}$ globally minimizes `condAlphaRisk α η` if and only if
$z = \alpha.\mathrm{toReal} \cdot \log(\eta / (1 - \eta))$. -/
theorem isMinOn_condAlphaRisk_iff {α : ℝ≥0∞} (hα0 : 0 < α) (hα_top : α < ⊤) {η : ℝ}
    (hη : η ∈ Set.Ioo (0 : ℝ) 1) (z : ℝ) :
    IsMinOn (condAlphaRisk α η) Set.univ z ↔ z = α.toReal * Real.log (η / (1 - η)) := by
  let zStar := α.toReal * Real.log (η / (1 - η))
  have hanti := strictAntiOn_condAlphaRisk_Iic hα0 hα_top hη
  have hmono := strictMonoOn_condAlphaRisk_Ici hα0 hα_top hη
  constructor
  · intro hz
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact not_lt_of_ge (hz (Set.mem_univ zStar)) (hanti hlt.le (Set.mem_Iic.mpr le_rfl) hlt)
    · exact not_lt_of_ge (hz (Set.mem_univ zStar)) (hmono (Set.mem_Ici.mpr le_rfl) hgt.le hgt)
  · rintro rfl x _
    rcases le_or_gt x zStar with hle | hgt
    · exact hanti.antitoneOn hle (Set.mem_Iic.mpr le_rfl) hle
    · exact hmono.monotoneOn (Set.mem_Ici.mpr le_rfl) hgt.le hgt.le

/-- For finite positive $0 < \alpha < \top$ and interior posterior $\eta \in (0, 1)$,
`condAlphaRisk α η` admits a unique global minimizer on $\mathbb{R}$. -/
theorem existsUnique_isMinOn_condAlphaRisk {α : ℝ≥0∞} (hα0 : 0 < α) (hα_top : α < ⊤) {η : ℝ}
    (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    ∃! z : ℝ, IsMinOn (condAlphaRisk α η) Set.univ z :=
  ⟨α.toReal * Real.log (η / (1 - η)), (isMinOn_condAlphaRisk_iff hα0 hα_top hη _).mpr rfl,
    fun _ hz ↦ (isMinOn_condAlphaRisk_iff hα0 hα_top hη _).mp hz⟩

/-- For finite positive $0 < \alpha < \top$ and $\eta \in (0, 1) \setminus \{2^{-1}\}$, the optimal
conditional $\alpha$-risk is strictly smaller than the conditional $\alpha$-risk at $z = 0$. -/
theorem condAlphaRisk_min_lt_zero {α : ℝ≥0∞} (hα0 : 0 < α) (hα_top : α < ⊤) {η : ℝ}
    (hη : η ∈ Set.Ioo (0 : ℝ) 1) (hη_ne : η ≠ 2⁻¹) :
    condAlphaRisk α η (α.toReal * Real.log (η / (1 - η))) < condAlphaRisk α η 0 := by
  let zStar := α.toReal * Real.log (η / (1 - η))
  have hz_ne : zStar ≠ 0 := fun h ↦ by
    have heq := (condAlphaOptMargin_eq_zero_iff hα0 hα_top hη).mp h
    exact hη_ne (by linarith)
  have hmin : IsMinOn (condAlphaRisk α η) Set.univ zStar :=
    (isMinOn_condAlphaRisk_iff hα0 hα_top hη zStar).mpr rfl
  refine lt_of_le_of_ne (hmin (Set.mem_univ 0)) fun heq ↦ hz_ne ?_
  exact ((isMinOn_condAlphaRisk_iff hα0 hα_top hη 0).mp fun x hx ↦ heq.symm.trans_le (hmin hx)).symm

/-- Closed-form conditional risk at $\alpha = \top$:
`condAlphaRisk ⊤ η z = η - (2 * η - 1) * Real.sigmoid z`. -/
theorem condAlphaRisk_top_eq (η z : ℝ) :
    condAlphaRisk ⊤ η z = η - (2 * η - 1) * Real.sigmoid z := by
  rw [condAlphaRisk_def, marginAlphaLoss_top, marginAlphaLoss_top, Real.sigmoid_neg]; ring

/-- At $\alpha = \top$ and $z = 0$, `condAlphaRisk ⊤ η 0 = 1 / 2` for every
$\eta \in \mathbb{R}$. -/
theorem condAlphaRisk_top_zero (η : ℝ) :
    condAlphaRisk ⊤ η 0 = 1 / 2 := by
  rw [condAlphaRisk_top_eq, Real.sigmoid_zero]; ring

/-- Classification-calibration of the limiting sigmoid loss ($\alpha = \top$): for
$\eta \in (0, 1) \setminus \{2^{-1}\}$, `condAlphaRisk ⊤ η z < condAlphaRisk ⊤ η 0` holds if and
only if $0 < (2\eta - 1) z$. -/
theorem condAlphaRisk_top_lt_zero_iff {η : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1) (hη_ne : η ≠ 2⁻¹)
    (z : ℝ) :
    condAlphaRisk ⊤ η z < condAlphaRisk ⊤ η 0 ↔ 0 < (2 * η - 1) * z := by
  have hdiff : condAlphaRisk ⊤ η 0 - condAlphaRisk ⊤ η z =
      (2 * η - 1) * (Real.sigmoid z - Real.sigmoid 0) := by
    rw [condAlphaRisk_top_eq, condAlphaRisk_top_eq]; ring
  rw [← sub_pos, hdiff]
  rcases lt_trichotomy η 2⁻¹ with hlt | rfl | hgt
  · have hc : 2 * η - 1 < 0 := by linarith
    exact ⟨fun h ↦ mul_pos_of_neg_of_neg hc (Real.sigmoid_lt_iff.mp
        (sub_neg.mp (neg_of_mul_pos_right h hc.le))),
      fun h ↦ mul_pos_of_neg_of_neg hc (sub_neg.mpr (Real.sigmoid_lt
        (neg_of_mul_pos_right h hc.le)))⟩
  · exact absurd rfl hη_ne
  · have hc : 0 < 2 * η - 1 := by linarith
    exact ⟨fun h ↦ mul_pos hc (Real.sigmoid_lt_iff.mp
        (sub_pos.mp (pos_of_mul_pos_right h hc.le))),
      fun h ↦ mul_pos hc (sub_pos.mpr (Real.sigmoid_lt
        (pos_of_mul_pos_right h hc.le)))⟩

/-- At $\alpha = \top$ and $\eta \in (0, 1)$, the unconstrained infimum of `condAlphaRisk ⊤ η`
over $\mathbb{R}$ equals `min η (1 - η)`. -/
theorem csInf_condAlphaRisk_top_eq_min {η : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    sInf (Set.range (condAlphaRisk ⊤ η)) = min η (1 - η) := by
  have hbdd : BddBelow (Set.range (condAlphaRisk ⊤ η)) :=
    ⟨0, by rintro _ ⟨z, rfl⟩; exact condAlphaRisk_nonneg ENNReal.zero_lt_top ⟨hη.1.le, hη.2.le⟩ z⟩
  have hle_of_tendsto {l : Filter ℝ} [l.NeBot] {L : ℝ}
      (ht : Tendsto (condAlphaRisk ⊤ η) l (𝓝 L)) : sInf (Set.range (condAlphaRisk ⊤ η)) ≤ L := by
    by_contra! hlt
    rcases (ht.eventually (gt_mem_nhds hlt)).exists with ⟨z, hz⟩
    exact not_le_of_gt hz (csInf_le hbdd ⟨z, rfl⟩)
  have ht_top : Tendsto (condAlphaRisk ⊤ η) atTop (𝓝 (1 - η)) := by
    rw [funext (condAlphaRisk_top_eq η), show (1 - η : ℝ) = η - (2 * η - 1) * 1 by ring]
    exact (tendsto_const_nhds (x := η)).sub (Real.tendsto_sigmoid_atTop.const_mul (2 * η - 1))
  have ht_bot : Tendsto (condAlphaRisk ⊤ η) atBot (𝓝 η) := by
    rw [funext (condAlphaRisk_top_eq η)]
    nth_rw 3 [show (η : ℝ) = η - (2 * η - 1) * 0 by ring]
    exact (tendsto_const_nhds (x := η)).sub (Real.tendsto_sigmoid_atBot.const_mul (2 * η - 1))
  refine le_antisymm (le_min (hle_of_tendsto ht_bot) (hle_of_tendsto ht_top)) ?_
  refine le_csInf ⟨condAlphaRisk ⊤ η 0, 0, rfl⟩ ?_
  rintro _ ⟨z, rfl⟩
  rw [condAlphaRisk_def, marginAlphaLoss_top, marginAlphaLoss_top, Real.sigmoid_neg]
  nlinarith [Real.sigmoid_nonneg z, Real.sigmoid_le_one z, min_le_left η (1 - η),
    min_le_right η (1 - η)]

private lemma condAlphaRisk_zero_le_of_nonpos {α : ℝ≥0∞} (hα : 0 < α) {η : ℝ}
    (hη : η ∈ Set.Ioo (0 : ℝ) 1) {z : ℝ} (hz : (2 * η - 1) * z ≤ 0) :
    condAlphaRisk α η 0 ≤ condAlphaRisk α η z := by
  by_cases htop : α = ⊤
  · subst htop
    have hdiff : condAlphaRisk ⊤ η z - condAlphaRisk ⊤ η 0 =
        -(2 * η - 1) * (Real.sigmoid z - Real.sigmoid 0) := by
      rw [condAlphaRisk_top_eq, condAlphaRisk_top_eq]; ring
    rw [← sub_nonneg, hdiff]
    rcases lt_trichotomy (2 * η - 1) 0 with hcneg | hc0 | hcpos
    · have hz0 : 0 ≤ z := nonneg_of_mul_nonpos_right hz hcneg
      nlinarith [Real.sigmoid_le hz0]
    · rw [hc0]; simp
    · have hz0 : z ≤ 0 := nonpos_of_mul_nonpos_right hz hcpos
      nlinarith [Real.sigmoid_le hz0]
  · have hα_top : α < ⊤ := lt_top_iff_ne_top.mpr htop
    have hanti := (strictAntiOn_condAlphaRisk_Iic hα hα_top hη).antitoneOn
    have hmono := (strictMonoOn_condAlphaRisk_Ici hα hα_top hη).monotoneOn
    rcases lt_trichotomy η (1 / 2) with hlt | rfl | hgt
    · have hzStar : condAlphaOptMargin α η < 0 :=
        (condAlphaOptMargin_neg_iff hα hα_top hη).mpr hlt
      have hz0 : 0 ≤ z := nonneg_of_mul_nonpos_right hz (by linarith)
      rw [condAlphaOptMargin_def] at hzStar
      exact hmono (Set.mem_Ici.mpr hzStar.le) (Set.mem_Ici.mpr (hzStar.le.trans hz0)) hz0
    · have hzStar : α.toReal * Real.log ((1 / 2 : ℝ) / (1 - 1 / 2)) = 0 := by
        rw [show (1 / 2 : ℝ) / (1 - 1 / 2) = 1 by norm_num, Real.log_one, mul_zero]
      rcases le_total z 0 with hzle | hzge
      · exact hanti (Set.mem_Iic.mpr (hzle.trans hzStar.symm.le))
          (Set.mem_Iic.mpr hzStar.symm.le) hzle
      · exact hmono (Set.mem_Ici.mpr hzStar.le) (Set.mem_Ici.mpr (hzStar.le.trans hzge)) hzge
    · have hzStar : 0 < condAlphaOptMargin α η :=
        (condAlphaOptMargin_pos_iff hα hα_top hη).mpr hgt
      have hz0 : z ≤ 0 := nonpos_of_mul_nonpos_right hz (by linarith)
      rw [condAlphaOptMargin_def] at hzStar
      exact hanti (Set.mem_Iic.mpr (hz0.trans hzStar.le)) (Set.mem_Iic.mpr hzStar.le) hz0

/-- For every $\alpha > 0$ and $\eta \in (0, 1)$, the infimum of `condAlphaRisk α η z` over margins
satisfying $(2\eta - 1) z \le 0$ is attained at $z = 0$. -/
theorem csInf_condAlphaRisk_nonpos_eq_zero {α : ℝ≥0∞} (hα : 0 < α) {η : ℝ}
    (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    sInf (condAlphaRisk α η '' {z : ℝ | (2 * η - 1) * z ≤ 0}) = condAlphaRisk α η 0 := by
  have hmem : condAlphaRisk α η 0 ∈ condAlphaRisk α η '' {z : ℝ | (2 * η - 1) * z ≤ 0} :=
    ⟨0, by simp, rfl⟩
  refine le_antisymm ?_ (le_csInf ⟨_, hmem⟩ ?_)
  · refine csInf_le ⟨condAlphaRisk α η 0, ?_⟩ hmem
    rintro _ ⟨z, hz, rfl⟩
    exact condAlphaRisk_zero_le_of_nonpos hα hη hz
  · rintro _ ⟨z, hz, rfl⟩
    exact condAlphaRisk_zero_le_of_nonpos hα hη hz

/-- Classification-calibration of `marginAlphaLoss α` for every $\alpha \in (0, \infty]$: whenever
$\eta \in (0, 1) \setminus \{2^{-1}\}$, the unconstrained infimum of `condAlphaRisk α η` is
strictly smaller than its infimum over margins satisfying $(2\eta - 1) z \le 0$. -/
theorem sInf_condAlphaRisk_lt_sInf_nonpos {α : ℝ≥0∞} (hα : 0 < α) {η : ℝ}
    (hη : η ∈ Set.Ioo (0 : ℝ) 1) (hη_ne : η ≠ 2⁻¹) :
    sInf (Set.range (condAlphaRisk α η)) <
      sInf (condAlphaRisk α η '' {z : ℝ | (2 * η - 1) * z ≤ 0}) := by
  rw [csInf_condAlphaRisk_nonpos_eq_zero hα hη]
  have hbdd : BddBelow (Set.range (condAlphaRisk α η)) :=
    ⟨0, by rintro _ ⟨z, rfl⟩; exact condAlphaRisk_nonneg hα ⟨hη.1.le, hη.2.le⟩ z⟩
  by_cases htop : α = ⊤
  · subst htop
    have hne0 : 2 * η - 1 ≠ 0 := fun h ↦ hη_ne (by linarith)
    exact lt_of_le_of_lt (csInf_le hbdd ⟨2 * η - 1, rfl⟩)
      ((condAlphaRisk_top_lt_zero_iff hη hη_ne (2 * η - 1)).mpr (mul_self_pos.mpr hne0))
  · exact lt_of_le_of_lt (csInf_le hbdd ⟨α.toReal * Real.log (η / (1 - η)), rfl⟩)
      (condAlphaRisk_min_lt_zero hα (lt_top_iff_ne_top.mpr htop) hη hη_ne)

end Calibration

/-! ### Concrete evaluation and sharpness witnesses -/

section Witnesses

/-- At $z = 0$, the logistic loss ($\alpha = 1$) equals `Real.log 2`. -/
theorem marginAlphaLoss_one_zero : marginAlphaLoss 1 0 = Real.log 2 := by
  rw [marginAlphaLoss_one, Real.sigmoid_zero, Real.log_inv]; ring

/-- At $z = 0$, the exponential loss ($\alpha = 2^{-1}$) equals `1`. -/
theorem marginAlphaLoss_half_zero : marginAlphaLoss 2⁻¹ 0 = 1 := by
  rw [marginAlphaLoss_half, neg_zero, Real.exp_zero]

/-- At $z = 0$, the sigmoid loss ($\alpha = \top$) equals `2⁻¹`. -/
theorem marginAlphaLoss_top_zero : marginAlphaLoss ⊤ 0 = 2⁻¹ := by
  rw [marginAlphaLoss_top, Real.sigmoid_zero]; norm_num

/-- Negative curvature witness for the sigmoid loss: `marginAlphaLossDeriv2 ⊤ (-1) < 0`. -/
theorem marginAlphaLossDeriv2_top_neg_one : marginAlphaLossDeriv2 ⊤ (-1) < 0 := by
  rw [marginAlphaLossDeriv2_top_lt_zero_iff]; norm_num

/-- Non-convexity witness for the sigmoid loss: `¬ConvexOn ℝ Set.univ (marginAlphaLoss ⊤)`. -/
theorem not_convexOn_marginAlphaLoss_top : ¬ConvexOn ℝ Set.univ (marginAlphaLoss ⊤) :=
  not_convexOn_marginAlphaLoss ENNReal.one_lt_top

/-- Exact third derivative of the logistic loss ($\alpha = 1$) at the origin:
`marginAlphaLossDeriv3 1 0 = 0`. -/
theorem marginAlphaLossDeriv3_one_zero : marginAlphaLossDeriv3 1 0 = 0 := by
  simp [marginAlphaLossDeriv3_one]

/-- Exact third derivative of the sigmoid loss ($\alpha = \top$) at the origin:
`marginAlphaLossDeriv3 ⊤ 0 = 1 / 8`. -/
theorem marginAlphaLossDeriv3_top_zero : marginAlphaLossDeriv3 ⊤ 0 = 1 / 8 := by
  rw [marginAlphaLossDeriv3_top, neg_zero, Real.sigmoid_zero]; norm_num

/-- Origin third-derivative reversal witness: at $z = 0$, `|marginAlphaLossDeriv3 1 0|` is
strictly smaller than `|marginAlphaLossDeriv3 ⊤ 0|` (showing that the tail condition
`Real.log 2 < |z|` in `abs_marginAlphaLossDeriv3_top_lt_one` is essential). -/
theorem abs_marginAlphaLossDeriv3_one_zero_lt_top :
    |marginAlphaLossDeriv3 1 0| < |marginAlphaLossDeriv3 ⊤ 0| := by
  rw [marginAlphaLossDeriv3_one_zero, marginAlphaLossDeriv3_top_zero]; norm_num

end Witnesses

end ProbabilityTheory
