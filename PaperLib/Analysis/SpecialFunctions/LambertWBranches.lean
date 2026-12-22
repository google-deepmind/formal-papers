module

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Lower Real Branch and Complex Roots of the Lambert $W$ Equation

This module defines the lower real branch `Real.lambertWNeg` ($W_{-1}$) of the Lambert $W$
function as the inverse of $w \mapsto w e^w$ on $(-\infty, -1]$ onto $[-e^{-1}, 0)$, proves the
complete real classification of all solutions to $w e^w = c$ for $c \in \mathbb{R}$, establishes its
order characterizations, exponential and logarithmic identities, two-sided logarithmic bounds,
two-term asymptotic expansion as $x \to 0^-$, lower-branch log-linear root characterization,
second derivative, strict convexity on $[-e^{-1}, -2e^{-2}]$ and strict concavity on
$[-2e^{-2}, 0)$, closed-form antiderivative, proves the existence of infinitely many complex roots
of $z e^z = w$ via an elementary intermediate value theorem argument on horizontal strips, and
supplies concrete root witnesses across all regimes.

## Main declarations

* `Real.lambertWNeg`, `Real.lambertWNeg_def`: lower real branch $W_{-1}$ defined via
  `Function.invFunOn` of $w \mapsto w e^w$ on `Set.Iic (-1)`.
* `Real.lambertWNeg_le_neg_one`, `Real.lambertWNeg_neg`, `Real.lambertWNeg_ne_zero`,
  `Real.lambertWNeg_add_one_lt_zero`, `Real.lambertWNeg_add_one_ne_zero`,
  `Real.lambertWNeg_mul_exp`, `Real.lambertWNeg_mul_exp_self`, `Real.lambertWNeg_eq_iff`,
  `Real.lambertWNeg_neg_exp_neg_one`, `Real.lambertWNeg_eq_neg_one_iff`,
  `Real.lambertWNeg_neg_two_mul_exp_neg_two`: branch range, sign bounds, left and right inverse
  laws, characterization, and special values at $-e^{-1}$ and $-2e^{-2}$.
* `Real.lambertWNeg_strictAntiOn`, `Real.lambertWNeg_antiOn`, `Real.lambertWNeg_lt_neg_one`,
  `Real.lambertWNeg_le_iff`, `Real.le_lambertWNeg_iff`, `Real.lambertWNeg_lt_iff`,
  `Real.lt_lambertWNeg_iff`, `Real.continuousOn_lambertWNeg`, `Real.continuousAt_lambertWNeg`,
  `Real.hasStrictDerivAt_lambertWNeg`, `Real.hasStrictDerivAt_lambertWNeg_exp`,
  `Real.hasDerivAt_lambertWNeg`, `Real.hasDerivAt_lambertWNeg_exp`,
  `Real.hasStrictDerivAt_lambertWNeg_div`, `Real.hasDerivAt_lambertWNeg_div`,
  `Real.differentiableOn_lambertWNeg`, `Real.deriv_lambertWNeg`,
  `Real.deriv_lambertWNeg_eq_exp_div`, `Real.deriv_lambertWNeg_eq_div`,
  `Real.deriv_lambertWNeg_neg`, `Real.tendsto_lambertWNeg_nhdsLT_zero`: strict anti-monotonicity,
  order equivalences, continuity, strict differentiability on $(-e^{-1}, 0)$, and divergence to
  $-\infty$ as $x \to 0^-$.
* `Real.neg_exp_neg_one_le_mul_exp`, `Real.not_exists_mul_exp_eq_of_lt`,
  `Real.mul_exp_eq_neg_exp_neg_one_iff`, `Real.mul_exp_eq_iff_of_neg_exp_neg_one_lt`,
  `Real.lambertWNeg_le_lambertW`, `Real.lambertWNeg_lt_lambertW`, `Real.mul_exp_eq_iff_of_nonneg`:
  complete real classification of $w e^w = c$ across $c < -e^{-1}$, $c = -e^{-1}$,
  $-e^{-1} < c < 0$, and $c \ge 0$.
* `Real.exp_lambertWNeg`, `Real.lambertWNeg_add_log_neg_eq_log`, `Real.lambertWNeg_le_log_neg`,
  `Real.lambertWNeg_lt_log_neg`, `Real.lambertWNeg_ge_mul_log_neg`,
  `Real.two_mul_log_neg_le_lambertWNeg`, `Real.lambertWNeg_le_log_neg_sub_log_neg_log`,
  `Real.lambertWNeg_lt_log_neg_sub_log_neg_log`,
  `Real.log_neg_sub_log_neg_log_sub_le_lambertWNeg`,
  `Real.log_neg_sub_two_mul_log_neg_log_le_lambertWNeg`,
  `Real.tendsto_lambertWNeg_div_log_neg_nhdsLT_zero`,
  `Real.isBigO_lambertWNeg_sub_log_add_log_log`, `Real.tendsto_lambertWNeg_sub_log_add_log_log`,
  `Real.lambertWNeg_exp_mul_eq_iff`, `Real.eq_lambertWNeg_of_add_log`: exponential/logarithmic
  identities, enclosures, asymptotics as $x \to 0^-$, and log-linear root characterization.
* `Real.hasDerivAt_deriv_lambertWNeg`, `Real.strictConvexOn_lambertWNeg_Icc`,
  `Real.strictConvexOn_lambertWNeg`, `Real.strictConcaveOn_lambertWNeg_Ico`,
  `Real.strictConcaveOn_lambertWNeg`, `Real.hasDerivAt_mul_lambertWNeg_sub_one_add_inv`:
  second derivative, strict convexity/concavity, and closed-form antiderivative of $W_{-1}$.
* `Complex.mul_exp_eq_zero_iff`, `Complex.conj_mul_exp_eq_iff_ofReal`,
  `Complex.exists_mul_exp_eq_in_strip`, `Complex.exists_strictMono_im_mul_exp_eq`,
  `Complex.infinite_mul_exp_eq`, `Complex.exists_strictMono_conjugate_pair_mul_exp_eq`: complex
  zero characterization, conjugation symmetry for real targets, strip roots via intermediate value
  theorem, infinitude of complex roots, and ascending conjugate pairs for
  $c \in \mathbb{R} \setminus \{0\}$.
* `Real.not_exists_mul_exp_eq_neg_two_mul_exp_neg_one`, `Real.mul_exp_eq_neg_one_fourth_iff`,
  `Real.lambertWNeg_neg_one_fourth_lt_lambertW`, `Real.mul_exp_eq_one_iff`,
  `Real.lambertW_one_pos`, `Complex.infinite_mul_exp_eq_one`,
  `Complex.exists_strictMono_conjugate_pair_mul_exp_eq_one`:
  concrete witnesses at $c = -2e^{-1}$, $c = -1/4$, and $c = 1$.

## References

* Sergiy Koshkin, Ivan Rocha, *Caustics of light rays and Euler's angle of inclination*,
  arXiv:2206.09510 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Asymptotics Filter Set
open scoped Asymptotics Topology

namespace Real

/-! ### Private properties of `w ↦ w * exp w` on `(-∞, -1]` -/

private lemma hasStrictDerivAt_mul_exp (w : ℝ) :
    HasStrictDerivAt (fun t : ℝ ↦ t * exp t) (exp w * (w + 1)) w := by
  have h : HasStrictDerivAt (fun t : ℝ ↦ t * exp t) (1 * exp w + w * exp w) w :=
    (hasStrictDerivAt_id w).mul (hasStrictDerivAt_exp w)
  convert h using 1
  ring

private lemma continuous_mul_exp : Continuous fun w : ℝ ↦ w * exp w :=
  continuous_id.mul continuous_exp

private lemma strictAntiOn_mul_exp : StrictAntiOn (fun w : ℝ ↦ w * exp w) (Iic (-1)) := by
  refine strictAntiOn_of_deriv_neg (convex_Iic (-1)) continuous_mul_exp.continuousOn fun w hw ↦ ?_
  rw [interior_Iic] at hw
  rw [(hasStrictDerivAt_mul_exp w).hasDerivAt.deriv]
  exact mul_neg_of_pos_of_neg (exp_pos w) (by linarith [mem_Iio.mp hw])

private lemma mapsTo_mul_exp_neg :
    MapsTo (fun w : ℝ ↦ w * exp w) (Iic (-1)) (Ico (-exp (-1)) 0) := by
  intro w hw
  refine ⟨?_, mul_neg_of_neg_of_pos (by linarith [mem_Iic.mp hw]) (exp_pos w)⟩
  have hle : (-1 : ℝ) * exp (-1) ≤ w * exp w :=
    strictAntiOn_mul_exp.antitoneOn hw self_mem_Iic hw
  simpa using hle

private lemma surjOn_mul_exp_neg :
    SurjOn (fun w : ℝ ↦ w * exp w) (Iic (-1)) (Ico (-exp (-1)) 0) := by
  intro x hx
  have hxneg : 0 < -x := neg_pos.mpr hx.2
  set t : ℝ := 1 + 4 / (-x)
  have ht1 : 1 < t := lt_add_of_pos_right 1 (div_pos (by norm_num) hxneg)
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have hhalf : t / 2 < exp (t / 2) := by
    linarith [add_one_le_exp (t / 2)]
  have hexp_gt : t ^ 2 / 4 < exp t := by
    have hsq := sq_lt_sq' (by linarith) hhalf
    have hexp_sq : (exp (t / 2)) ^ 2 = exp t := by
      rw [sq, ← exp_add]
      ring_nf
    linarith
  have hte : t * exp (-t) < -x := by
    rw [exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (exp_pos t)]
    have h4 : 4 < t * (-x) := (div_lt_iff₀ hxneg).mp (lt_one_add _)
    calc t < (t ^ 2 / 4) * (-x) := by nlinarith
      _ < exp t * (-x) := mul_lt_mul_of_pos_right hexp_gt hxneg
      _ = -x * exp t := mul_comm _ _
  set b : ℝ := -t
  have hb_le : b ≤ -1 := by linarith
  have hfb : x ≤ b * exp b := by
    have hbeq : b * exp b = -(t * exp (-t)) := by simp [b]
    linarith
  have hfa : (-1 : ℝ) * exp (-1) ≤ x := by simpa using hx.1
  obtain ⟨w, hwIcc, hw⟩ :=
    intermediate_value_Icc' hb_le continuous_mul_exp.continuousOn ⟨hfa, hfb⟩
  exact ⟨w, hwIcc.2, hw⟩

/-! ### Lower real branch `Real.lambertWNeg` -/

/-- The lower real branch $W_{-1}$ of the Lambert $W$ function on $\mathbb{R}$, defined as the
inverse of $w \mapsto w e^w$ on $(-\infty, -1]$ onto $[-e^{-1}, 0)$. -/
@[expose] def lambertWNeg (x : ℝ) : ℝ :=
  Function.invFunOn (fun w : ℝ ↦ w * exp w) (Iic (-1)) x

/-- Definitional unfolding of `Real.lambertWNeg`. -/
theorem lambertWNeg_def (x : ℝ) :
    lambertWNeg x = Function.invFunOn (fun w : ℝ ↦ w * exp w) (Iic (-1)) x := by
  rfl

/-- For every $x \in [-e^{-1}, 0)$, the lower real branch satisfies $W_{-1}(x) \le -1$. -/
theorem lambertWNeg_le_neg_one {x : ℝ} (hx₁ : -exp (-1) ≤ x) (hx₂ : x < 0) :
    lambertWNeg x ≤ -1 :=
  Function.invFunOn_mem (surjOn_mul_exp_neg ⟨hx₁, hx₂⟩)

/-- For every $x \in [-e^{-1}, 0)$, the lower real branch satisfies $W_{-1}(x) < 0$. -/
theorem lambertWNeg_neg {x : ℝ} (hx₁ : -exp (-1) ≤ x) (hx₂ : x < 0) :
    lambertWNeg x < 0 :=
  (lambertWNeg_le_neg_one hx₁ hx₂).trans_lt (by norm_num)

/-- For every $x \in [-e^{-1}, 0)$, the lower real branch satisfies $W_{-1}(x) \ne 0$. -/
theorem lambertWNeg_ne_zero {x : ℝ} (hx₁ : -exp (-1) ≤ x) (hx₂ : x < 0) :
    lambertWNeg x ≠ 0 :=
  (lambertWNeg_neg hx₁ hx₂).ne

/-- Defining functional equation of the lower real Lambert $W$ branch: for every
$x \in [-e^{-1}, 0)$, $W_{-1}(x) e^{W_{-1}(x)} = x$. -/
theorem lambertWNeg_mul_exp {x : ℝ} (hx₁ : -exp (-1) ≤ x) (hx₂ : x < 0) :
    lambertWNeg x * exp (lambertWNeg x) = x :=
  Function.invFunOn_eq (surjOn_mul_exp_neg ⟨hx₁, hx₂⟩)

/-- Left inverse property of the lower real Lambert $W$ branch: for every $w \le -1$,
$W_{-1}(w e^w) = w$. -/
theorem lambertWNeg_mul_exp_self {w : ℝ} (hw : w ≤ -1) : lambertWNeg (w * exp w) = w := by
  have hx : w * exp w ∈ Ico (-exp (-1)) 0 := mapsTo_mul_exp_neg hw
  exact strictAntiOn_mul_exp.injOn
    (lambertWNeg_le_neg_one hx.1 hx.2) hw (lambertWNeg_mul_exp hx.1 hx.2)

/-- Characterization of the lower real Lambert $W$ branch on $[-e^{-1}, 0)$: for
$x \in [-e^{-1}, 0)$ and $w \le -1$, $W_{-1}(x) = w$ if and only if $w e^w = x$. -/
theorem lambertWNeg_eq_iff {x w : ℝ} (hx₁ : -exp (-1) ≤ x) (hx₂ : x < 0) (hw : w ≤ -1) :
    lambertWNeg x = w ↔ w * exp w = x := by
  constructor
  · rintro rfl
    exact lambertWNeg_mul_exp hx₁ hx₂
  · rintro rfl
    exact lambertWNeg_mul_exp_self hw

/-- Branch-point value of the lower real Lambert $W$ branch: $W_{-1}(-e^{-1}) = -1$. -/
@[simp, grind =]
theorem lambertWNeg_neg_exp_neg_one : lambertWNeg (-exp (-1)) = -1 := by
  simpa using lambertWNeg_mul_exp_self (w := -1) le_rfl

/-- For $x \in [-e^{-1}, 0)$, $W_{-1}(x) = -1$ if and only if $x = -e^{-1}$. -/
theorem lambertWNeg_eq_neg_one_iff {x : ℝ} (hx₁ : -exp (-1) ≤ x) (hx₂ : x < 0) :
    lambertWNeg x = -1 ↔ x = -exp (-1) := by
  rw [lambertWNeg_eq_iff hx₁ hx₂ le_rfl]
  simp [eq_comm]

/-- Concrete interior value of the lower real Lambert $W$ branch:
$W_{-1}(-2 e^{-2}) = -2$. -/
theorem lambertWNeg_neg_two_mul_exp_neg_two : lambertWNeg (-2 * exp (-2)) = -2 :=
  lambertWNeg_mul_exp_self (w := -2) (by norm_num)

/-- The lower real Lambert $W$ branch is strictly decreasing on $[-e^{-1}, 0)$. -/
theorem lambertWNeg_strictAntiOn : StrictAntiOn lambertWNeg (Ico (-exp (-1)) 0) := by
  intro x hx y hy hxy
  by_contra hle
  push Not at hle
  have hanti : lambertWNeg y * exp (lambertWNeg y) ≤ lambertWNeg x * exp (lambertWNeg x) :=
    strictAntiOn_mul_exp.antitoneOn
      (lambertWNeg_le_neg_one hx.1 hx.2) (lambertWNeg_le_neg_one hy.1 hy.2) hle
  rw [lambertWNeg_mul_exp hy.1 hy.2, lambertWNeg_mul_exp hx.1 hx.2] at hanti
  linarith

/-- The lower real Lambert $W$ branch is antitone on $[-e^{-1}, 0)$. -/
theorem lambertWNeg_antiOn : AntitoneOn lambertWNeg (Ico (-exp (-1)) 0) :=
  lambertWNeg_strictAntiOn.antitoneOn

/-- For every $x \in (-e^{-1}, 0)$, the lower real branch satisfies $W_{-1}(x) < -1$. -/
theorem lambertWNeg_lt_neg_one {x : ℝ} (hx₁ : -exp (-1) < x) (hx₂ : x < 0) :
    lambertWNeg x < -1 := by
  rw [← lambertWNeg_neg_exp_neg_one]
  exact lambertWNeg_strictAntiOn ⟨le_rfl, neg_lt_zero.mpr (exp_pos (-1))⟩ ⟨hx₁.le, hx₂⟩ hx₁

/-- For every $x \in (-e^{-1}, 0)$, $1 + W_{-1}(x) < 0$. -/
theorem lambertWNeg_add_one_lt_zero {x : ℝ} (hx₁ : -exp (-1) < x) (hx₂ : x < 0) :
    1 + lambertWNeg x < 0 := by
  linarith [lambertWNeg_lt_neg_one hx₁ hx₂]

/-- For every $x \in (-e^{-1}, 0)$, $1 + W_{-1}(x) \ne 0$. -/
theorem lambertWNeg_add_one_ne_zero {x : ℝ} (hx₁ : -exp (-1) < x) (hx₂ : x < 0) :
    1 + lambertWNeg x ≠ 0 :=
  (lambertWNeg_add_one_lt_zero hx₁ hx₂).ne

/-- Order characterization: for $x \in [-e^{-1}, 0)$ and $w \le -1$, $W_{-1}(x) \le w$ if and
only if $w e^w \le x$. -/
theorem lambertWNeg_le_iff {x w : ℝ} (hx₁ : -exp (-1) ≤ x) (hx₂ : x < 0) (hw : w ≤ -1) :
    lambertWNeg x ≤ w ↔ w * exp w ≤ x := by
  have hxw : w * exp w ∈ Ico (-exp (-1)) 0 := mapsTo_mul_exp_neg hw
  constructor
  · intro h
    calc w * exp w ≤ lambertWNeg x * exp (lambertWNeg x) :=
          strictAntiOn_mul_exp.antitoneOn (lambertWNeg_le_neg_one hx₁ hx₂) hw h
      _ = x := lambertWNeg_mul_exp hx₁ hx₂
  · intro h
    calc lambertWNeg x ≤ lambertWNeg (w * exp w) :=
          lambertWNeg_antiOn hxw ⟨hx₁, hx₂⟩ h
      _ = w := lambertWNeg_mul_exp_self hw

/-- Order characterization: for $x \in [-e^{-1}, 0)$ and $w \le -1$, $w \le W_{-1}(x)$ if and
only if $x \le w e^w$. -/
theorem le_lambertWNeg_iff {x w : ℝ} (hx₁ : -exp (-1) ≤ x) (hx₂ : x < 0) (hw : w ≤ -1) :
    w ≤ lambertWNeg x ↔ x ≤ w * exp w := by
  have hxw : w * exp w ∈ Ico (-exp (-1)) 0 := mapsTo_mul_exp_neg hw
  constructor
  · intro h
    calc x = lambertWNeg x * exp (lambertWNeg x) := (lambertWNeg_mul_exp hx₁ hx₂).symm
      _ ≤ w * exp w := strictAntiOn_mul_exp.antitoneOn hw (lambertWNeg_le_neg_one hx₁ hx₂) h
  · intro h
    calc w = lambertWNeg (w * exp w) := (lambertWNeg_mul_exp_self hw).symm
      _ ≤ lambertWNeg x := lambertWNeg_antiOn ⟨hx₁, hx₂⟩ hxw h

/-- Strict order characterization: for $x \in [-e^{-1}, 0)$ and $w \le -1$, $W_{-1}(x) < w$ if
and only if $w e^w < x$. -/
theorem lambertWNeg_lt_iff {x w : ℝ} (hx₁ : -exp (-1) ≤ x) (hx₂ : x < 0) (hw : w ≤ -1) :
    lambertWNeg x < w ↔ w * exp w < x := by
  simpa only [not_le] using not_congr (le_lambertWNeg_iff hx₁ hx₂ hw)

/-- Strict order characterization: for $x \in [-e^{-1}, 0)$ and $w \le -1$, $w < W_{-1}(x)$ if
and only if $x < w e^w$. -/
theorem lt_lambertWNeg_iff {x w : ℝ} (hx₁ : -exp (-1) ≤ x) (hx₂ : x < 0) (hw : w ≤ -1) :
    w < lambertWNeg x ↔ x < w * exp w := by
  simpa only [not_le] using not_congr (lambertWNeg_le_iff hx₁ hx₂ hw)

private def negMulExpOrderIso : Iic (-1 : ℝ) ≃o Ioc (0 : ℝ) (exp (-1)) where
  toFun w := ⟨-(w.val * exp w.val),
    ⟨neg_pos.mpr (mapsTo_mul_exp_neg w.property).2, neg_le.mp (mapsTo_mul_exp_neg w.property).1⟩⟩
  invFun y := ⟨lambertWNeg (-y.val),
    lambertWNeg_le_neg_one (neg_le_neg y.property.2) (neg_lt_zero.mpr y.property.1)⟩
  left_inv w := Subtype.ext (by simp [lambertWNeg_mul_exp_self w.property])
  right_inv y := Subtype.ext (by
    have hmul := lambertWNeg_mul_exp (neg_le_neg y.property.2) (neg_lt_zero.mpr y.property.1)
    linarith)
  map_rel_iff' {u v} := by
    change -(u.val * exp u.val) ≤ -(v.val * exp v.val) ↔ u.val ≤ v.val
    rw [neg_le_neg_iff]
    constructor
    · intro h
      by_contra hlt
      push Not at hlt
      linarith [strictAntiOn_mul_exp v.property u.property hlt]
    · intro h
      exact strictAntiOn_mul_exp.antitoneOn u.property v.property h

/-- The lower real Lambert $W$ branch is continuous on $[-e^{-1}, 0)$. -/
theorem continuousOn_lambertWNeg : ContinuousOn lambertWNeg (Ico (-exp (-1)) 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let negMap : Ico (-exp (-1)) 0 → Ioc (0 : ℝ) (exp (-1)) :=
    fun x ↦ ⟨-x.val, ⟨neg_pos.mpr x.property.2, neg_le.mpr x.property.1⟩⟩
  have hneg : Continuous negMap := continuous_subtypeVal.neg.subtype_mk _
  have hcomp : Continuous (fun x : Ico (-exp (-1)) 0 ↦
      (negMulExpOrderIso.toHomeomorph.symm (negMap x)).val) :=
    continuous_subtypeVal.comp (negMulExpOrderIso.toHomeomorph.symm.continuous.comp hneg)
  have heq : (Ico (-exp (-1)) 0).domRestrict lambertWNeg =
      fun x : Ico (-exp (-1)) 0 ↦ (negMulExpOrderIso.toHomeomorph.symm (negMap x)).val := by
    ext x
    simp [negMulExpOrderIso, negMap, Set.domRestrict_apply]
  rw [heq]
  exact hcomp

/-- The lower real Lambert $W$ branch is continuous at every $x \in (-e^{-1}, 0)$. -/
theorem continuousAt_lambertWNeg {x : ℝ} (hx₁ : -exp (-1) < x) (hx₂ : x < 0) :
    ContinuousAt lambertWNeg x :=
  continuousOn_lambertWNeg.continuousAt (Ico_mem_nhds hx₁ hx₂)

/-- Strict differentiability of the lower real Lambert $W$ branch on $(-e^{-1}, 0)$:
$W_{-1}'(x) = \bigl(e^{W_{-1}(x)} (W_{-1}(x) + 1)\bigr)^{-1}$. -/
theorem hasStrictDerivAt_lambertWNeg {x : ℝ} (hx₁ : -exp (-1) < x) (hx₂ : x < 0) :
    HasStrictDerivAt lambertWNeg ((exp (lambertWNeg x) * (lambertWNeg x + 1))⁻¹) x := by
  have hW : lambertWNeg x < -1 := lambertWNeg_lt_neg_one hx₁ hx₂
  have h1 : lambertWNeg x + 1 ≠ 0 := by linarith
  have hf' : exp (lambertWNeg x) * (lambertWNeg x + 1) ≠ 0 :=
    mul_ne_zero (exp_ne_zero _) h1
  have hfg : ∀ᶠ y in 𝓝 x, lambertWNeg y * exp (lambertWNeg y) = y :=
    Filter.eventually_of_mem (Ico_mem_nhds hx₁ hx₂) fun y hy ↦
      lambertWNeg_mul_exp hy.1 hy.2
  exact (hasStrictDerivAt_mul_exp (lambertWNeg x)).of_local_left_inverse
    (continuousAt_lambertWNeg hx₁ hx₂) hf' hfg

/-- Strict differentiability of the lower real Lambert $W$ branch in exponential form on
$(-e^{-1}, 0)$: $W_{-1}'(x) = \frac{e^{-W_{-1}(x)}}{1 + W_{-1}(x)}$. -/
theorem hasStrictDerivAt_lambertWNeg_exp {x : ℝ} (hx₁ : -exp (-1) < x) (hx₂ : x < 0) :
    HasStrictDerivAt lambertWNeg (exp (-lambertWNeg x) / (1 + lambertWNeg x)) x := by
  convert hasStrictDerivAt_lambertWNeg hx₁ hx₂ using 1
  rw [exp_neg, mul_inv, add_comm 1 (lambertWNeg x)]
  ring

/-- Differentiability of the lower real Lambert $W$ branch in exponential form on
$(-e^{-1}, 0)$: $W_{-1}'(x) = \frac{e^{-W_{-1}(x)}}{1 + W_{-1}(x)}$. -/
theorem hasDerivAt_lambertWNeg_exp {x : ℝ} (hx₁ : -exp (-1) < x) (hx₂ : x < 0) :
    HasDerivAt lambertWNeg (exp (-lambertWNeg x) / (1 + lambertWNeg x)) x :=
  (hasStrictDerivAt_lambertWNeg_exp hx₁ hx₂).hasDerivAt

/-- Strict differentiability of the lower real Lambert $W$ branch in rational form on
$(-e^{-1}, 0)$: $W_{-1}'(x) = \frac{W_{-1}(x)}{x(1 + W_{-1}(x))}$. -/
theorem hasStrictDerivAt_lambertWNeg_div {x : ℝ} (hx₁ : -exp (-1) < x) (hx₂ : x < 0) :
    HasStrictDerivAt lambertWNeg (lambertWNeg x / (x * (1 + lambertWNeg x))) x := by
  convert hasStrictDerivAt_lambertWNeg hx₁ hx₂ using 1
  have hW1 : lambertWNeg x + 1 ≠ 0 := by linarith [lambertWNeg_lt_neg_one hx₁ hx₂]
  have hmul : lambertWNeg x * exp (lambertWNeg x) = x := lambertWNeg_mul_exp hx₁.le hx₂
  rw [add_comm 1 (lambertWNeg x)]
  field_simp [hx₂.ne, hW1, exp_ne_zero]
  exact hmul

/-- Differentiability of the lower real Lambert $W$ branch on $(-e^{-1}, 0)$. -/
theorem hasDerivAt_lambertWNeg {x : ℝ} (hx₁ : -exp (-1) < x) (hx₂ : x < 0) :
    HasDerivAt lambertWNeg ((exp (lambertWNeg x) * (lambertWNeg x + 1))⁻¹) x :=
  (hasStrictDerivAt_lambertWNeg hx₁ hx₂).hasDerivAt

/-- Alternative derivative formula on $(-e^{-1}, 0)$:
$W_{-1}'(x) = \frac{W_{-1}(x)}{x(1 + W_{-1}(x))}$. -/
theorem hasDerivAt_lambertWNeg_div {x : ℝ} (hx₁ : -exp (-1) < x) (hx₂ : x < 0) :
    HasDerivAt lambertWNeg (lambertWNeg x / (x * (1 + lambertWNeg x))) x :=
  (hasStrictDerivAt_lambertWNeg_div hx₁ hx₂).hasDerivAt

/-- The lower real Lambert $W$ branch is differentiable on $(-e^{-1}, 0)$. -/
theorem differentiableOn_lambertWNeg : DifferentiableOn ℝ lambertWNeg (Ioo (-exp (-1)) 0) :=
  fun _ hx ↦ (hasDerivAt_lambertWNeg hx.1 hx.2).differentiableAt.differentiableWithinAt

/-- Derivative of the lower real Lambert $W$ branch for $x \in (-e^{-1}, 0)$. -/
theorem deriv_lambertWNeg {x : ℝ} (hx₁ : -exp (-1) < x) (hx₂ : x < 0) :
    deriv lambertWNeg x = (exp (lambertWNeg x) * (lambertWNeg x + 1))⁻¹ :=
  (hasDerivAt_lambertWNeg hx₁ hx₂).deriv

/-- Exponential derivative formula for the lower real Lambert $W$ branch on $(-e^{-1}, 0)$. -/
theorem deriv_lambertWNeg_eq_exp_div {x : ℝ} (hx₁ : -exp (-1) < x) (hx₂ : x < 0) :
    deriv lambertWNeg x = exp (-lambertWNeg x) / (1 + lambertWNeg x) :=
  (hasDerivAt_lambertWNeg_exp hx₁ hx₂).deriv

/-- Rational derivative formula for the lower real Lambert $W$ branch on $(-e^{-1}, 0)$. -/
theorem deriv_lambertWNeg_eq_div {x : ℝ} (hx₁ : -exp (-1) < x) (hx₂ : x < 0) :
    deriv lambertWNeg x = lambertWNeg x / (x * (1 + lambertWNeg x)) :=
  (hasDerivAt_lambertWNeg_div hx₁ hx₂).deriv

/-- Strict negativity of the derivative of $W_{-1}$ on $(-e^{-1}, 0)$. -/
theorem deriv_lambertWNeg_neg {x : ℝ} (hx₁ : -exp (-1) < x) (hx₂ : x < 0) :
    deriv lambertWNeg x < 0 := by
  rw [deriv_lambertWNeg hx₁ hx₂, inv_lt_zero]
  exact mul_neg_of_pos_of_neg (exp_pos _) (by linarith [lambertWNeg_lt_neg_one hx₁ hx₂])

/-- The lower real Lambert $W$ branch tends to $-\infty$ as $x \to 0^-$. -/
theorem tendsto_lambertWNeg_nhdsLT_zero : Tendsto lambertWNeg (𝓝[<] 0) atBot := by
  rw [tendsto_atBot]
  intro M
  set w : ℝ := min (-1) M
  have hw : w ≤ -1 := min_le_left (-1) M
  have hxw : w * exp w ∈ Ico (-exp (-1)) 0 := mapsTo_mul_exp_neg hw
  filter_upwards [Ioo_mem_nhdsLT hxw.2] with x hx
  have hx_mem : x ∈ Ico (-exp (-1)) 0 := ⟨hxw.1.trans hx.1.le, hx.2⟩
  calc lambertWNeg x ≤ lambertWNeg (w * exp w) :=
        lambertWNeg_antiOn hxw hx_mem hx.1.le
    _ = w := lambertWNeg_mul_exp_self hw
    _ ≤ M := min_le_right (-1) M

/-! ### Complete real classification of `w * exp w = c` -/

/-- Global lower bound: $w e^w \ge -e^{-1}$ for every $w \in \mathbb{R}$. -/
theorem neg_exp_neg_one_le_mul_exp (w : ℝ) : -exp (-1) ≤ w * exp w := by
  have hle : -w ≤ exp (-1 - w) := by linarith [add_one_le_exp (-1 - w)]
  have hmul : -w * exp w ≤ exp (-1 - w) * exp w :=
    mul_le_mul_of_nonneg_right hle (exp_pos w).le
  rw [← exp_add, show -1 - w + w = (-1 : ℝ) by ring] at hmul
  linarith

/-- For $c < -e^{-1}$, the equation $w e^w = c$ has no real solution. -/
theorem not_exists_mul_exp_eq_of_lt {c : ℝ} (hc : c < -exp (-1)) :
    ¬ ∃ w : ℝ, w * exp w = c := by
  rintro ⟨w, hw⟩
  linarith [neg_exp_neg_one_le_mul_exp w]

/-- At the branch point $c = -e^{-1}$, $w e^w = -e^{-1}$ if and only if $w = -1$. -/
theorem mul_exp_eq_neg_exp_neg_one_iff (w : ℝ) : w * exp w = -exp (-1) ↔ w = -1 := by
  constructor
  · intro hw
    rcases le_total w (-1) with hw_le | hw_ge
    · rw [← lambertWNeg_mul_exp_self hw_le, hw, lambertWNeg_neg_exp_neg_one]
    · rw [← lambertW_mul_exp_self hw_ge, hw, lambertW_neg_exp_neg_one]
  · rintro rfl
    simp

/-- On the open interval $(-e^{-1}, 0)$, $w e^w = c$ has exactly the two solutions
$W_0(c)$ and $W_{-1}(c)$. -/
theorem mul_exp_eq_iff_of_neg_exp_neg_one_lt {c : ℝ} (hc₁ : -exp (-1) < c) (hc₂ : c < 0)
    (w : ℝ) : w * exp w = c ↔ w = lambertW c ∨ w = lambertWNeg c := by
  constructor
  · intro hw
    rcases le_total w (-1) with hw_le | hw_ge
    · right
      rw [← lambertWNeg_mul_exp_self hw_le, hw]
    · left
      rw [← lambertW_mul_exp_self hw_ge, hw]
  · rintro (rfl | rfl)
    · exact lambertW_mul_exp hc₁.le
    · exact lambertWNeg_mul_exp hc₁.le hc₂

/-- Branch ordering on $[-e^{-1}, 0)$: $W_{-1}(c) \le W_0(c)$. -/
theorem lambertWNeg_le_lambertW {c : ℝ} (hc₁ : -exp (-1) ≤ c) (hc₂ : c < 0) :
    lambertWNeg c ≤ lambertW c :=
  (lambertWNeg_le_neg_one hc₁ hc₂).trans (lambertW_ge_neg_one hc₁)

/-- Strict separation of branches on $(-e^{-1}, 0)$: $W_{-1}(c) < W_0(c)$. -/
theorem lambertWNeg_lt_lambertW {c : ℝ} (hc₁ : -exp (-1) < c) (hc₂ : c < 0) :
    lambertWNeg c < lambertW c :=
  (lambertWNeg_lt_neg_one hc₁ hc₂).trans (lambertW_neg_one_lt hc₁)

/-- For $c \ge 0$, $w e^w = c$ has the unique real solution $w = W_0(c)$. -/
theorem mul_exp_eq_iff_of_nonneg {c : ℝ} (hc : 0 ≤ c) (w : ℝ) :
    w * exp w = c ↔ w = lambertW c := by
  have hc_ge : -exp (-1) ≤ c := (neg_lt_zero.mpr (exp_pos (-1))).le.trans hc
  constructor
  · intro hw
    have hw_nonneg : 0 ≤ w := by
      by_contra hw_neg
      push Not at hw_neg
      have : w * exp w < 0 := mul_neg_of_neg_of_pos hw_neg (exp_pos w)
      linarith
    have hw_ge : -1 ≤ w := by linarith
    rw [← lambertW_mul_exp_self hw_ge, hw]
  · rintro rfl
    exact lambertW_mul_exp hc_ge

/-! ### Exponential/logarithmic identities, bounds, asymptotics at `0⁻`, and log-linear roots -/

/-- For every $x \in [-e^{-1}, 0)$, $e^{W_{-1}(x)} = x / W_{-1}(x)$. -/
theorem exp_lambertWNeg {x : ℝ} (hx₁ : -exp (-1) ≤ x) (hx₂ : x < 0) :
    exp (lambertWNeg x) = x / lambertWNeg x :=
  eq_div_of_mul_eq (lambertWNeg_ne_zero hx₁ hx₂)
    (by rw [mul_comm]; exact lambertWNeg_mul_exp hx₁ hx₂)

/-- Logarithmic identity for $W_{-1}$: for every $x \in [-e^{-1}, 0)$,
$W_{-1}(x) + \ln(-W_{-1}(x)) = \ln(-x)$. -/
theorem lambertWNeg_add_log_neg_eq_log {x : ℝ} (hx₁ : -exp (-1) ≤ x) (hx₂ : x < 0) :
    lambertWNeg x + log (-lambertWNeg x) = log (-x) := by
  have hWpos : 0 < -lambertWNeg x := neg_pos.mpr (lambertWNeg_neg hx₁ hx₂)
  have hmul : (-lambertWNeg x) * exp (lambertWNeg x) = -x := by
    linarith [lambertWNeg_mul_exp hx₁ hx₂]
  calc lambertWNeg x + log (-lambertWNeg x)
      = log (exp (lambertWNeg x)) + log (-lambertWNeg x) := by rw [log_exp]
    _ = log (-lambertWNeg x) + log (exp (lambertWNeg x)) := add_comm _ _
    _ = log ((-lambertWNeg x) * exp (lambertWNeg x)) :=
      (log_mul hWpos.ne' (exp_ne_zero _)).symm
    _ = log (-x) := by rw [hmul]

/-- Logarithmic upper bound $W_{-1}(x) \le \ln(-x)$ for all $x \in [-e^{-1}, 0)$. -/
theorem lambertWNeg_le_log_neg {x : ℝ} (hx₁ : -exp (-1) ≤ x) (hx₂ : x < 0) :
    lambertWNeg x ≤ log (-x) := by
  have hge : 1 ≤ -lambertWNeg x := by linarith [lambertWNeg_le_neg_one hx₁ hx₂]
  have hlog : 0 ≤ log (-lambertWNeg x) := log_nonneg hge
  linarith [lambertWNeg_add_log_neg_eq_log hx₁ hx₂]

/-- Strict logarithmic upper bound $W_{-1}(x) < \ln(-x)$ for all $x \in (-e^{-1}, 0)$. -/
theorem lambertWNeg_lt_log_neg {x : ℝ} (hx₁ : -exp (-1) < x) (hx₂ : x < 0) :
    lambertWNeg x < log (-x) := by
  have hgt : 1 < -lambertWNeg x := by linarith [lambertWNeg_lt_neg_one hx₁ hx₂]
  have hlog : 0 < log (-lambertWNeg x) := log_pos hgt
  linarith [lambertWNeg_add_log_neg_eq_log hx₁.le hx₂]

/-- Sharp linear-in-$\ln(-x)$ lower bound: for all $x \in [-e^{-1}, 0)$,
$\frac{e}{e - 1} \ln(-x) \le W_{-1}(x)$. -/
theorem lambertWNeg_ge_mul_log_neg {x : ℝ} (hx₁ : -exp (-1) ≤ x) (hx₂ : x < 0) :
    (exp 1 / (exp 1 - 1)) * log (-x) ≤ lambertWNeg x := by
  set y : ℝ := -lambertWNeg x
  have hy_ge : 1 ≤ y := by linarith [lambertWNeg_le_neg_one hx₁ hx₂]
  have hy_pos : 0 < y := by linarith
  have he_gt : 1 < exp 1 := one_lt_exp_iff.mpr zero_lt_one
  have hlog_div : log (y / exp 1) ≤ y / exp 1 - 1 :=
    log_le_sub_one_of_pos (div_pos hy_pos (exp_pos 1))
  rw [log_div hy_pos.ne' (exp_pos 1).ne', log_exp] at hlog_div
  have hlog_le : log y ≤ y / exp 1 := by linarith
  have hlog_x : log (-x) = -y + log y := by
    simpa [y] using (lambertWNeg_add_log_neg_eq_log hx₁ hx₂).symm
  have hle_coeff : log (-x) ≤ ((exp 1 - 1) / exp 1) * (-y) := by
    have hcoeff : ((exp 1 - 1) / exp 1) * (-y) = -y + y / exp 1 := by
      field_simp [(exp_pos 1).ne']
      ring
    linarith
  have hpos_coeff : 0 < (exp 1 - 1) / exp 1 := div_pos (by linarith) (exp_pos 1)
  have hmul := (div_le_iff₀' hpos_coeff).mpr hle_coeff
  have hid : log (-x) / ((exp 1 - 1) / exp 1) = (exp 1 / (exp 1 - 1)) * log (-x) := by
    field_simp [(exp_pos 1).ne', (sub_pos.mpr he_gt).ne']
  rw [hid] at hmul
  simpa [y] using hmul

/-- Elementary linear-in-$\ln(-x)$ lower bound: for all $x \in [-e^{-1}, 0)$,
$2 \ln(-x) \le W_{-1}(x)$. -/
theorem two_mul_log_neg_le_lambertWNeg {x : ℝ} (hx₁ : -exp (-1) ≤ x) (hx₂ : x < 0) :
    2 * log (-x) ≤ lambertWNeg x := by
  have he_gt_two : 2 < exp 1 := by linarith [exp_one_gt_d9]
  have hcoeff_lt : exp 1 / (exp 1 - 1) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hlog_nonpos : log (-x) ≤ 0 := by
    have hx_le : -x ≤ exp (-1) := by linarith
    have hx_pos : 0 < -x := neg_pos.mpr hx₂
    have hlog_le : log (-x) ≤ -1 := by
      simpa [log_exp] using log_le_log hx_pos hx_le
    linarith
  calc 2 * log (-x) ≤ (exp 1 / (exp 1 - 1)) * log (-x) :=
        mul_le_mul_of_nonpos_right hcoeff_lt hlog_nonpos
    _ ≤ lambertWNeg x := lambertWNeg_ge_mul_log_neg hx₁ hx₂

/-- Two-term upper bound $W_{-1}(x) \le \ln(-x) - \ln(-\ln(-x))$ for $x \in [-e^{-1}, 0)$. -/
theorem lambertWNeg_le_log_neg_sub_log_neg_log {x : ℝ} (hx₁ : -exp (-1) ≤ x) (hx₂ : x < 0) :
    lambertWNeg x ≤ log (-x) - log (-log (-x)) := by
  have hpos : 0 < -x := neg_pos.mpr hx₂
  have hle : -x ≤ exp (-1) := by linarith
  have hlog_le : log (-x) ≤ -1 := by
    simpa [log_exp] using log_le_log hpos hle
  have hL_pos : 0 < -log (-x) := by linarith
  have hW_ge : 1 ≤ -lambertWNeg x := by linarith [lambertWNeg_le_neg_one hx₁ hx₂]
  have hlogW_nonneg : 0 ≤ log (-lambertWNeg x) := log_nonneg hW_ge
  have hid := lambertWNeg_add_log_neg_eq_log hx₁ hx₂
  have hL_le : -log (-x) ≤ -lambertWNeg x := by linarith
  have hlog_le_log : log (-log (-x)) ≤ log (-lambertWNeg x) :=
    log_le_log hL_pos hL_le
  linarith

/-- Strict two-term upper bound $W_{-1}(x) < \ln(-x) - \ln(-\ln(-x))$ for
$x \in (-e^{-1}, 0)$. -/
theorem lambertWNeg_lt_log_neg_sub_log_neg_log {x : ℝ} (hx₁ : -exp (-1) < x) (hx₂ : x < 0) :
    lambertWNeg x < log (-x) - log (-log (-x)) := by
  have hpos : 0 < -x := neg_pos.mpr hx₂
  have hlt : -x < exp (-1) := by linarith
  have hlog_lt : log (-x) < -1 := by
    simpa [log_exp] using log_lt_log hpos hlt
  have hL_pos : 0 < -log (-x) := by linarith
  have hW_gt : 1 < -lambertWNeg x := by linarith [lambertWNeg_lt_neg_one hx₁ hx₂]
  have hlogW_pos : 0 < log (-lambertWNeg x) := log_pos hW_gt
  have hid := lambertWNeg_add_log_neg_eq_log hx₁.le hx₂
  have hL_lt : -log (-x) < -lambertWNeg x := by linarith
  have hlog_lt_log : log (-log (-x)) < log (-lambertWNeg x) :=
    log_lt_log hL_pos hL_lt
  linarith

/-- Explicit two-term lower bound for $x \in (-e^{-2}, 0)$:
$\ln(-x) - \ln(-\ln(-x)) - \frac{2\ln(-\ln(-x))}{-\ln(-x)} \le W_{-1}(x)$. -/
theorem log_neg_sub_log_neg_log_sub_le_lambertWNeg {x : ℝ}
    (hx₁ : -exp (-2) < x) (hx₂ : x < 0) :
    log (-x) - log (-log (-x)) - 2 * log (-log (-x)) / (-log (-x)) ≤ lambertWNeg x := by
  have hexp2 : -exp (-1) ≤ -exp (-2) := neg_le_neg (exp_le_exp.mpr (by norm_num))
  have hx₁' : -exp (-1) ≤ x := hexp2.trans hx₁.le
  have hx_pos : 0 < -x := neg_pos.mpr hx₂
  have hx_lt : -x < exp (-2) := by linarith
  set L : ℝ := -log (-x)
  have hL_gt_two : 2 < L := by
    have hlog : log (-x) < -2 := by simpa [log_exp] using log_lt_log hx_pos hx_lt
    linarith
  have hL_pos : 0 < L := by linarith
  have hlogL_pos : 0 < log L := log_pos (by linarith)
  set u : ℝ := log L / L
  have hu_pos : 0 < u := div_pos hlogL_pos hL_pos
  set t : ℝ := -L - log L - 2 * u
  have ht_eq : log (-x) - log (-log (-x)) - 2 * log (-log (-x)) / (-log (-x)) = t := by
    simp only [t, u, L]
    ring
  rw [ht_eq]
  have ht_le : t ≤ -1 := by linarith
  rw [le_lambertWNeg_iff hx₁' hx₂ ht_le]
  have hexp_t : exp t = (-x / L) * exp (-2 * u) := by
    have h1 : t = log (-x) - log L + (-2 * u) := by
      simp only [t, L]
      ring
    rw [h1, exp_add, exp_sub, exp_log hx_pos, exp_log hL_pos]
  have hprod : (-t) * exp t = (-x) * (1 + u + 2 * u / L) * exp (-2 * u) := by
    rw [hexp_t]
    have hneg_t : -t = L + log L + 2 * u := by simp only [t]; ring
    rw [hneg_t]
    simp only [u]
    field_simp [hL_pos.ne']
  have h2u_lt : 2 * u / L < u := by
    rw [div_lt_iff₀ hL_pos]
    nlinarith
  have h1_le_exp : 1 + u + 2 * u / L ≤ exp (2 * u) := by
    linarith [add_one_le_exp (2 * u)]
  have hmul_le : (-t) * exp t ≤ -x := by
    rw [hprod]
    calc (-x) * (1 + u + 2 * u / L) * exp (-2 * u)
        ≤ (-x) * exp (2 * u) * exp (-2 * u) := by
          have hfac : 0 ≤ (-x) * exp (-2 * u) := by positivity
          nlinarith
      _ = -x := by
          rw [mul_assoc, ← exp_add]
          simp
  linarith

/-- Explicit lower bound $\ln(-x) - 2\ln(-\ln(-x)) \le W_{-1}(x)$ for
$x \in [-e^{-2}, 0)$. -/
theorem log_neg_sub_two_mul_log_neg_log_le_lambertWNeg {x : ℝ}
    (hx₁ : -exp (-2) ≤ x) (hx₂ : x < 0) :
    log (-x) - 2 * log (-log (-x)) ≤ lambertWNeg x := by
  have hexp2 : -exp (-1) ≤ -exp (-2) := neg_le_neg (exp_le_exp.mpr (by norm_num))
  have hx₁' : -exp (-1) ≤ x := hexp2.trans hx₁
  have hx_pos : 0 < -x := neg_pos.mpr hx₂
  have hx_le : -x ≤ exp (-2) := by linarith
  set u : ℝ := -log (-x)
  have hu_ge : 2 ≤ u := by
    have hlog : log (-x) ≤ -2 := by simpa [log_exp] using log_le_log hx_pos hx_le
    linarith
  have hu_pos : 0 < u := by linarith
  have hlog_u_nonneg : 0 ≤ log u := log_nonneg (by linarith)
  have hw_le : log (-x) - 2 * log u ≤ -1 := by linarith
  rw [le_lambertWNeg_iff hx₁' hx₂ hw_le]
  have hexp : exp (log (-x) - 2 * log u) = (-x) / u ^ 2 := by
    rw [exp_sub, exp_log hx_pos, show (2 : ℝ) * log u = log u + log u by ring,
      exp_add, exp_log hu_pos, sq]
  rw [hexp]
  have hlog_sub : log u ≤ u - 1 := log_le_sub_one_of_pos hu_pos
  have hquad : u + 2 * log u ≤ u ^ 2 := by
    have h1 : 0 ≤ (u - 1) * (u - 2) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hdiv_le : (u + 2 * log u) / u ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hu_pos)).mpr hquad
  have hid : (log (-x) - 2 * log u) * ((-x) / u ^ 2) = x * ((u + 2 * log u) / u ^ 2) := by
    have hlog_eq : log (-x) = -u := by simp [u]
    rw [hlog_eq]
    ring
  rw [hid]
  nlinarith

/-- First-order asymptotic as $x \to 0^-$: $W_{-1}(x) / \ln(-x) \to 1$. -/
theorem tendsto_lambertWNeg_div_log_neg_nhdsLT_zero :
    Tendsto (fun x : ℝ ↦ lambertWNeg x / log (-x)) (𝓝[<] 0) (𝓝 1) := by
  have hnegW : Tendsto (fun x : ℝ ↦ -lambertWNeg x) (𝓝[<] 0) atTop :=
    tendsto_neg_atBot_atTop.comp tendsto_lambertWNeg_nhdsLT_zero
  have hlog_div : Tendsto (fun x : ℝ ↦ log (-lambertWNeg x) / (-lambertWNeg x))
      (𝓝[<] 0) (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hnegW
  have hquot : Tendsto (fun x : ℝ ↦ 1 - log (-lambertWNeg x) / (-lambertWNeg x))
      (𝓝[<] 0) (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hlog_div
  have hlog_over_W : Tendsto (fun x : ℝ ↦ log (-x) / lambertWNeg x) (𝓝[<] 0) (𝓝 1) := by
    refine hquot.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr (exp_pos (-1)))] with x hx
    have hW0 : lambertWNeg x ≠ 0 := lambertWNeg_ne_zero hx.1.le hx.2
    rw [← lambertWNeg_add_log_neg_eq_log hx.1.le hx.2]
    field_simp [hW0]
    ring
  have hinv := hlog_over_W.inv₀ one_ne_zero
  simpa [inv_div] using hinv

/-- Two-term asymptotic error estimate of Corless--Gonnet--Hare--Jeffrey--Knuth as $z \to 0^-$:
$W_{-1}(z) - (\ln(-z) - \ln(-\ln(-z))) = O(\ln(-\ln(-z)) / \ln(-z))$. -/
theorem isBigO_lambertWNeg_sub_log_add_log_log :
    (fun z : ℝ ↦ lambertWNeg z - (log (-z) - log (-log (-z)))) =O[𝓝[<] (0 : ℝ)]
      (fun z : ℝ ↦ log (-log (-z)) / log (-z)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2, ?_⟩
  have hneg_lt : -exp (-2) < 0 := neg_lt_zero.mpr (exp_pos (-2))
  have hexp2 : -exp (-1) ≤ -exp (-2) := neg_le_neg (exp_le_exp.mpr (by norm_num))
  filter_upwards [Ioo_mem_nhdsLT hneg_lt] with z hz
  have hz₁ : -exp (-1) < z := lt_of_le_of_lt hexp2 hz.1
  have hup := lambertWNeg_lt_log_neg_sub_log_neg_log hz₁ hz.2
  have hlow := log_neg_sub_log_neg_log_sub_le_lambertWNeg hz.1 hz.2
  have hz_pos : 0 < -z := neg_pos.mpr hz.2
  have hz_lt : -z < exp (-2) := by linarith [hz.1]
  have hlog_lt : log (-z) < -2 := by simpa [log_exp] using log_lt_log hz_pos hz_lt
  have hL_gt_one : 1 < -log (-z) := by linarith
  have hlogL_pos : 0 < log (-log (-z)) := log_pos hL_gt_one
  have hdiff_neg : lambertWNeg z - (log (-z) - log (-log (-z))) ≤ 0 := by linarith
  have hdiff_ge : -(2 * (log (-log (-z)) / (-log (-z)))) ≤
      lambertWNeg z - (log (-z) - log (-log (-z))) := by
    have : 2 * log (-log (-z)) / (-log (-z)) = 2 * (log (-log (-z)) / (-log (-z))) := by ring
    linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos hdiff_neg, abs_div,
    abs_of_pos hlogL_pos, abs_of_neg (by linarith : log (-z) < 0)]
  linarith

/-- Two-term asymptotic expansion as $z \to 0^-$:
$W_{-1}(z) - (\ln(-z) - \ln(-\ln(-z))) \to 0$ as $z \to 0^-$. -/
theorem tendsto_lambertWNeg_sub_log_add_log_log :
    Tendsto (fun z : ℝ ↦ lambertWNeg z - (log (-z) - log (-log (-z)))) (𝓝[<] (0 : ℝ)) (𝓝 0) := by
  have hneg_zero : Tendsto (fun z : ℝ ↦ -z) (𝓝[<] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    simpa only [neg_zero] using (tendsto_neg_nhdsLT (a := (0 : ℝ)))
  have hlog_bot : Tendsto (fun z : ℝ ↦ log (-z)) (𝓝[<] (0 : ℝ)) atBot :=
    tendsto_log_nhdsGT_zero.comp hneg_zero
  have hL_top : Tendsto (fun z : ℝ ↦ -log (-z)) (𝓝[<] (0 : ℝ)) atTop :=
    tendsto_neg_atBot_atTop.comp hlog_bot
  have hratio_neg : Tendsto (fun z : ℝ ↦ log (-log (-z)) / (-log (-z))) (𝓝[<] (0 : ℝ)) (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hL_top
  have hratio : Tendsto (fun z : ℝ ↦ log (-log (-z)) / log (-z)) (𝓝[<] (0 : ℝ)) (𝓝 0) := by
    have h := hratio_neg.neg
    simp only [neg_zero] at h
    refine h.congr fun z ↦ ?_
    ring
  exact isBigO_lambertWNeg_sub_log_add_log_log.trans_tendsto hratio

/-- Exact characterization of lower-branch roots of $a x + b \ln x = c$ ($a < 0 < b$) on
$[-b / a, \infty)$: when $(a / b) e^{c / b} \ge -e^{-1}$,
$a x + b \ln x = c \iff x = \frac{b}{a} W_{-1}(\frac{a}{b} e^{c / b})$. -/
theorem lambertWNeg_exp_mul_eq_iff {a b c x : ℝ} (ha : a < 0) (hb : 0 < b)
    (hc : -exp (-1) ≤ (a / b) * exp (c / b)) (hx : -b / a ≤ x) :
    a * x + b * log x = c ↔ x = (b / a) * lambertWNeg ((a / b) * exp (c / b)) := by
  have hab : a / b < 0 := div_neg_of_neg_of_pos ha hb
  have hba_pos : 0 < -b / a := by
    rw [neg_div]
    exact neg_pos.mpr (div_neg_of_pos_of_neg hb ha)
  have hx_pos : 0 < x := hba_pos.trans_le hx
  have hz0 : (a / b) * exp (c / b) < 0 := mul_neg_of_neg_of_pos hab (exp_pos _)
  have hwx : (a / b) * x ≤ -1 := by
    have hmul : (a / b) * x ≤ (a / b) * (-b / a) := mul_le_mul_of_nonpos_left hx hab.le
    have hcancel : (a / b) * (-b / a) = -1 := by field_simp [ha.ne, hb.ne']
    rwa [hcancel] at hmul
  have heq : (x = (b / a) * lambertWNeg ((a / b) * exp (c / b))) ↔
      lambertWNeg ((a / b) * exp (c / b)) = (a / b) * x := by
    constructor <;> intro h
    · rw [h]; field_simp [ha.ne, hb.ne']
    · rw [h]; field_simp [ha.ne, hb.ne']
  rw [heq, lambertWNeg_eq_iff hc hz0 hwx]
  constructor
  · intro h
    have hdiv : (a / b) * x + log x = c / b := by
      have h' : (a * x + b * log x) / b = c / b := congrArg (· / b) h
      rwa [add_div, mul_div_right_comm, mul_div_cancel_left₀ _ hb.ne'] at h'
    have hexp : exp ((a / b) * x + log x) = exp (c / b) := congrArg exp hdiv
    rw [exp_add, exp_log hx_pos] at hexp
    calc (a / b) * x * exp ((a / b) * x)
        = (a / b) * (exp ((a / b) * x) * x) := by ring
      _ = (a / b) * exp (c / b) := by rw [hexp]
  · intro h
    have hmul : exp ((a / b) * x) * x = exp (c / b) := by
      have h' : (a / b) * (exp ((a / b) * x) * x) = (a / b) * exp (c / b) := by linarith [h]
      exact mul_left_cancel₀ hab.ne h'
    have hlog : log (exp ((a / b) * x) * x) = c / b := by rw [hmul, log_exp]
    rw [log_mul (exp_ne_zero _) hx_pos.ne', log_exp] at hlog
    have hb_mul : b * ((a / b) * x + log x) = b * (c / b) := congrArg (b * ·) hlog
    rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hb.ne', mul_div_cancel₀ _ hb.ne'] at hb_mul
    exact hb_mul

/-- Forward direction of `Real.lambertWNeg_exp_mul_eq_iff`: any root $x \ge -b / a$ of
$a x + b \ln x = c$ ($a < 0 < b$) satisfies $x = \frac{b}{a} W_{-1}(\frac{a}{b} e^{c / b})$. -/
theorem eq_lambertWNeg_of_add_log {a b c x : ℝ} (ha : a < 0) (hb : 0 < b) (hx : -b / a ≤ x)
    (h : a * x + b * log x = c) :
    x = (b / a) * lambertWNeg ((a / b) * exp (c / b)) := by
  have hab : a / b < 0 := div_neg_of_neg_of_pos ha hb
  have hba_pos : 0 < -b / a := by
    rw [neg_div]
    exact neg_pos.mpr (div_neg_of_pos_of_neg hb ha)
  have hx_pos : 0 < x := hba_pos.trans_le hx
  have hwx : (a / b) * x ≤ -1 := by
    have hmul : (a / b) * x ≤ (a / b) * (-b / a) := mul_le_mul_of_nonpos_left hx hab.le
    have hcancel : (a / b) * (-b / a) = -1 := by field_simp [ha.ne, hb.ne']
    rwa [hcancel] at hmul
  have hdiv : (a / b) * x + log x = c / b := by
    have h' : (a * x + b * log x) / b = c / b := congrArg (· / b) h
    rwa [add_div, mul_div_right_comm, mul_div_cancel_left₀ _ hb.ne'] at h'
  have hexp : exp ((a / b) * x + log x) = exp (c / b) := congrArg exp hdiv
  rw [exp_add, exp_log hx_pos] at hexp
  have hz_eq : (a / b) * exp (c / b) = ((a / b) * x) * exp ((a / b) * x) := by
    rw [← hexp]
    ring
  have hc : -exp (-1) ≤ (a / b) * exp (c / b) := by
    rw [hz_eq]
    exact (mapsTo_mul_exp_neg hwx).1
  exact (lambertWNeg_exp_mul_eq_iff ha hb hc hx).mp h

/-! ### Second derivative, strict convexity/concavity, and closed-form antiderivative -/

private lemma hasDerivAt_exp_neg_div_one_add {w : ℝ} (hw : 1 + w ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ exp (-t) / (1 + t)) (-(exp (-w) * (2 + w)) / (1 + w) ^ 2) w := by
  have hnum : HasDerivAt (fun t : ℝ ↦ exp (-t)) (exp (-w) * -1) w :=
    (hasDerivAt_id' w).neg.exp
  have hden : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 w := (hasDerivAt_id' w).const_add 1
  refine (hnum.div hden hw).congr_deriv ?_
  ring

private lemma hasDerivAt_comp_exp_neg_div_one_add {W : ℝ → ℝ} {x : ℝ}
    (hW : HasDerivAt W (exp (-W x) / (1 + W x)) x) (h1 : 1 + W x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ exp (-W y) / (1 + W y))
      (-(exp (-2 * W x) * (2 + W x)) / (1 + W x) ^ 3) x := by
  refine ((hasDerivAt_exp_neg_div_one_add h1).comp x hW).congr_deriv ?_
  have hexp : exp (-2 * W x) = exp (-W x) * exp (-W x) := by
    rw [← exp_add]
    congr 1
    ring
  rw [hexp]
  field_simp [h1]

/-- Second derivative of the lower real Lambert $W$ branch on $(-e^{-1}, 0)$:
$W_{-1}''(x) = -\frac{e^{-2 W_{-1}(x)} (2 + W_{-1}(x))}{(1 + W_{-1}(x))^3}$. -/
theorem hasDerivAt_deriv_lambertWNeg {x : ℝ} (hx₁ : -exp (-1) < x) (hx₂ : x < 0) :
    HasDerivAt (deriv lambertWNeg)
      (-(exp (-2 * lambertWNeg x) * (2 + lambertWNeg x)) / (1 + lambertWNeg x) ^ 3) x := by
  refine (hasDerivAt_comp_exp_neg_div_one_add (hasDerivAt_lambertWNeg_exp hx₁ hx₂)
    (lambertWNeg_add_one_ne_zero hx₁ hx₂)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ⟨hx₁, hx₂⟩] with y hy
  exact deriv_lambertWNeg_eq_exp_div hy.1 hy.2

private lemma neg_exp_neg_one_lt_neg_two_mul_exp_neg_two : -exp (-1) < -2 * exp (-2) := by
  simpa using strictAntiOn_mul_exp (show (-2 : ℝ) ∈ Iic (-1) by norm_num)
    (show (-1 : ℝ) ∈ Iic (-1) by norm_num) (by norm_num)

private lemma neg_two_mul_exp_neg_two_lt_zero : -2 * exp (-2) < 0 :=
  mul_neg_of_neg_of_pos (by norm_num) (exp_pos (-2))

/-- The lower real Lambert $W$ branch is strictly convex on $[-e^{-1}, -2 e^{-2}]$. -/
theorem strictConvexOn_lambertWNeg_Icc :
    StrictConvexOn ℝ (Icc (-exp (-1)) (-2 * exp (-2))) lambertWNeg := by
  have hsub : Icc (-exp (-1)) (-2 * exp (-2)) ⊆ Ico (-exp (-1)) 0 :=
    fun _ hx ↦ ⟨hx.1, hx.2.trans_lt neg_two_mul_exp_neg_two_lt_zero⟩
  refine strictConvexOn_of_deriv2_pos (convex_Icc _ _)
    (continuousOn_lambertWNeg.mono hsub) fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have hx' : x ∈ Ioo (-exp (-1)) 0 :=
    Ioo_subset_Ioo_right neg_two_mul_exp_neg_two_lt_zero.le hx
  change 0 < deriv (deriv lambertWNeg) x
  rw [(hasDerivAt_deriv_lambertWNeg hx'.1 hx'.2).deriv]
  have hgt : -2 < lambertWNeg x := by
    rw [← lambertWNeg_neg_two_mul_exp_neg_two]
    exact lambertWNeg_strictAntiOn (Ioo_subset_Ico_self hx')
      ⟨neg_exp_neg_one_lt_neg_two_mul_exp_neg_two.le, neg_two_mul_exp_neg_two_lt_zero⟩ hx.2
  have h1 : 1 + lambertWNeg x < 0 := lambertWNeg_add_one_lt_zero hx'.1 hx'.2
  have hnum : -(exp (-2 * lambertWNeg x) * (2 + lambertWNeg x)) < 0 :=
    neg_lt_zero.mpr (mul_pos (exp_pos _) (by linarith))
  have hden : (1 + lambertWNeg x) ^ 3 < 0 := Odd.pow_neg ⟨1, rfl⟩ h1
  exact div_pos_of_neg_of_neg hnum hden

/-- The lower real Lambert $W$ branch is strictly convex on $(-e^{-1}, -2 e^{-2})$. -/
theorem strictConvexOn_lambertWNeg :
    StrictConvexOn ℝ (Ioo (-exp (-1)) (-2 * exp (-2))) lambertWNeg :=
  strictConvexOn_lambertWNeg_Icc.subset Ioo_subset_Icc_self (convex_Ioo _ _)

/-- The lower real Lambert $W$ branch is strictly concave on $[-2 e^{-2}, 0)$. -/
theorem strictConcaveOn_lambertWNeg_Ico :
    StrictConcaveOn ℝ (Ico (-2 * exp (-2)) 0) lambertWNeg := by
  have hsub : Ico (-2 * exp (-2)) 0 ⊆ Ico (-exp (-1)) 0 :=
    Ico_subset_Ico_left neg_exp_neg_one_lt_neg_two_mul_exp_neg_two.le
  refine strictConcaveOn_of_deriv2_neg (convex_Ico _ _)
    (continuousOn_lambertWNeg.mono hsub) fun x hx ↦ ?_
  rw [interior_Ico] at hx
  have hx' : x ∈ Ioo (-exp (-1)) 0 :=
    Ioo_subset_Ioo_left neg_exp_neg_one_lt_neg_two_mul_exp_neg_two.le hx
  change deriv (deriv lambertWNeg) x < 0
  rw [(hasDerivAt_deriv_lambertWNeg hx'.1 hx'.2).deriv]
  have hlt : lambertWNeg x < -2 := by
    rw [← lambertWNeg_neg_two_mul_exp_neg_two]
    exact lambertWNeg_strictAntiOn
      ⟨neg_exp_neg_one_lt_neg_two_mul_exp_neg_two.le, neg_two_mul_exp_neg_two_lt_zero⟩
      (Ioo_subset_Ico_self hx') hx.1
  have h1 : 1 + lambertWNeg x < 0 := lambertWNeg_add_one_lt_zero hx'.1 hx'.2
  have hnum : 0 < -(exp (-2 * lambertWNeg x) * (2 + lambertWNeg x)) :=
    neg_pos.mpr (mul_neg_of_pos_of_neg (exp_pos _) (by linarith))
  have hden : (1 + lambertWNeg x) ^ 3 < 0 := Odd.pow_neg ⟨1, rfl⟩ h1
  exact div_neg_of_pos_of_neg hnum hden

/-- The lower real Lambert $W$ branch is strictly concave on $(-2 e^{-2}, 0)$. -/
theorem strictConcaveOn_lambertWNeg :
    StrictConcaveOn ℝ (Ioo (-2 * exp (-2)) 0) lambertWNeg :=
  strictConcaveOn_lambertWNeg_Ico.subset Ioo_subset_Ico_self (convex_Ioo _ _)

/-- Closed-form antiderivative of the lower real Lambert $W$ branch on $(-e^{-1}, 0)$:
$\frac{\mathrm{d}}{\mathrm{d}t}\bigl[t (W_{-1}(t) - 1 + 1 / W_{-1}(t))\bigr]\big|_{t=x}
= W_{-1}(x)$. -/
theorem hasDerivAt_mul_lambertWNeg_sub_one_add_inv {x : ℝ} (hx₁ : -exp (-1) < x) (hx₂ : x < 0) :
    HasDerivAt (fun t ↦ t * (lambertWNeg t - 1 + 1 / lambertWNeg t)) (lambertWNeg x) x := by
  have hW := hasDerivAt_lambertWNeg_div hx₁ hx₂
  have hW0 : lambertWNeg x ≠ 0 := lambertWNeg_ne_zero hx₁.le hx₂
  have h1 : 1 + lambertWNeg x ≠ 0 := lambertWNeg_add_one_ne_zero hx₁ hx₂
  have hinv : HasDerivAt (fun t : ℝ ↦ 1 / lambertWNeg t)
      ((0 * lambertWNeg x - 1 * (lambertWNeg x / (x * (1 + lambertWNeg x)))) /
        lambertWNeg x ^ 2) x :=
    (hasDerivAt_const x (1 : ℝ)).div hW hW0
  have hg : HasDerivAt (fun t : ℝ ↦ lambertWNeg t - 1 + 1 / lambertWNeg t)
      (lambertWNeg x / (x * (1 + lambertWNeg x)) +
        (0 * lambertWNeg x - 1 * (lambertWNeg x / (x * (1 + lambertWNeg x)))) /
          lambertWNeg x ^ 2) x :=
    (hW.sub_const 1).add hinv
  refine ((hasDerivAt_id' x).mul hg).congr_deriv ?_
  field_simp [hx₂.ne, hW0, h1]
  ring

end Real

/-! ### Complex roots of `z * Complex.exp z = w` -/

namespace Complex

/-- For $z \in \mathbb{C}$, $z e^z = 0$ if and only if $z = 0$. -/
theorem mul_exp_eq_zero_iff (z : ℂ) : z * exp z = 0 ↔ z = 0 := by
  simp [exp_ne_zero]

/-- Conjugation symmetry for real targets: for $z \in \mathbb{C}$ and $c \in \mathbb{R}$,
$\overline{z} e^{\overline{z}} = c$ if and only if $z e^z = c$. -/
theorem conj_mul_exp_eq_iff_ofReal (z : ℂ) (c : ℝ) :
    starRingEnd ℂ z * exp (starRingEnd ℂ z) = c ↔ z * exp z = c := by
  have hconj : starRingEnd ℂ (z * exp z) = starRingEnd ℂ z * exp (starRingEnd ℂ z) := by
    rw [map_mul, exp_conj]
  rw [← hconj]
  constructor
  · intro h
    have h' := congrArg (starRingEnd ℂ) h
    simpa [conj_ofReal] using h'
  · intro h
    rw [h, conj_ofReal]

private lemma sin_add_two_mul_add_one_mul_pi (k : ℕ) (t : ℝ) :
    Real.sin ((2 * (k : ℝ) + 1) * Real.pi + t) = -Real.sin t := by
  have hper : Real.sin ((Real.pi + t) + (k : ℕ) * (2 * Real.pi)) = Real.sin (Real.pi + t) :=
    Real.sin_periodic.nat_mul k (Real.pi + t)
  rw [show (2 * (k : ℝ) + 1) * Real.pi + t = (Real.pi + t) + (k : ℕ) * (2 * Real.pi) by ring]
  rw [hper, Real.sin_add, Real.sin_pi, Real.cos_pi]
  ring

private lemma cos_add_two_mul_add_one_mul_pi (k : ℕ) (t : ℝ) :
    Real.cos ((2 * (k : ℝ) + 1) * Real.pi + t) = -Real.cos t := by
  have hper : Real.cos ((Real.pi + t) + (k : ℕ) * (2 * Real.pi)) = Real.cos (Real.pi + t) :=
    Real.cos_periodic.nat_mul k (Real.pi + t)
  rw [show (2 * (k : ℝ) + 1) * Real.pi + t = (Real.pi + t) + (k : ℕ) * (2 * Real.pi) by ring]
  rw [hper, Real.cos_add, Real.sin_pi, Real.cos_pi]
  ring

private lemma sin_two_mul_add_two_mul_pi_sub (k : ℕ) (t : ℝ) :
    Real.sin ((2 * (k : ℝ) + 2) * Real.pi - t) = -Real.sin t := by
  have hper : Real.sin ((-t) + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi)) = Real.sin (-t) :=
    Real.sin_periodic.nat_mul (k + 1) (-t)
  rw [show (2 * (k : ℝ) + 2) * Real.pi - t = (-t) + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) by
      push_cast; ring]
  rw [hper, Real.sin_neg]

private lemma cos_two_mul_add_two_mul_pi_sub (k : ℕ) (t : ℝ) :
    Real.cos ((2 * (k : ℝ) + 2) * Real.pi - t) = Real.cos t := by
  have hper : Real.cos ((-t) + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi)) = Real.cos (-t) :=
    Real.cos_periodic.nat_mul (k + 1) (-t)
  rw [show (2 * (k : ℝ) + 2) * Real.pi - t = (-t) + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) by
      push_cast; ring]
  rw [hper, Real.cos_neg]

private lemma strip_param_mul_exp (α ψ : ℝ) (hsin : Real.sin ψ ≠ 0) :
    let y : ℝ := ψ + α
    let x : ℝ := -y * Real.cos ψ / Real.sin ψ
    ((x : ℂ) + (y : ℂ) * I) * exp ((x : ℂ) + (y : ℂ) * I) =
      ((((ψ + α) / (-Real.sin ψ)) *
        Real.exp (-(ψ + α) * Real.cos ψ / Real.sin ψ) : ℝ) : ℂ) * exp ((α : ℂ) * I) := by
  intro y x
  have hexp : exp ((x : ℂ) + (y : ℂ) * I) =
      ((Real.exp x : ℝ) : ℂ) * (exp ((ψ : ℂ) * I) * exp ((α : ℂ) * I)) := by
    rw [exp_add, ofReal_exp]
    congr 1
    rw [show (y : ℂ) * I = (ψ : ℂ) * I + (α : ℂ) * I by simp [y]; ring, exp_add]
  have htrig : ((x : ℂ) + (y : ℂ) * I) * exp ((ψ : ℂ) * I) =
      (((ψ + α) / (-Real.sin ψ) : ℝ) : ℂ) := by
    rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin]
    have hprod : ((x : ℂ) + (y : ℂ) * I) * ((Real.cos ψ : ℂ) + (Real.sin ψ : ℂ) * I) =
        ((x * Real.cos ψ - y * Real.sin ψ : ℝ) : ℂ) +
          ((x * Real.sin ψ + y * Real.cos ψ : ℝ) : ℂ) * I := by
      simp only [ofReal_sub, ofReal_add, ofReal_mul]
      linear_combination ((y : ℂ) * (Real.sin ψ : ℂ)) * I_sq
    have hre : x * Real.cos ψ - y * Real.sin ψ = (ψ + α) / (-Real.sin ψ) := by
      have hsc : Real.cos ψ ^ 2 + Real.sin ψ ^ 2 = 1 := Real.cos_sq_add_sin_sq ψ
      dsimp [x, y]
      field_simp [hsin]
      linear_combination -(ψ + α) * hsc
    have him : x * Real.sin ψ + y * Real.cos ψ = 0 := by
      dsimp [x]
      field_simp [hsin]
      ring
    rw [hprod, hre, him]
    simp
  calc ((x : ℂ) + (y : ℂ) * I) * exp ((x : ℂ) + (y : ℂ) * I)
      = ((x : ℂ) + (y : ℂ) * I) *
          (((Real.exp x : ℝ) : ℂ) * (exp ((ψ : ℂ) * I) * exp ((α : ℂ) * I))) := by
        rw [hexp]
    _ = (((x : ℂ) + (y : ℂ) * I) * exp ((ψ : ℂ) * I)) *
          ((Real.exp x : ℝ) : ℂ) * exp ((α : ℂ) * I) := by ring
    _ = ((((ψ + α) / (-Real.sin ψ)) *
          Real.exp (-(ψ + α) * Real.cos ψ / Real.sin ψ) : ℝ) : ℂ) * exp ((α : ℂ) * I) := by
        rw [htrig, ← ofReal_mul]

private def stripAmp (α ψ : ℝ) : ℝ :=
  ((ψ + α) / (-Real.sin ψ)) * Real.exp (-(ψ + α) * Real.cos ψ / Real.sin ψ)

private lemma stripAmp_left_le {w : ℂ} (hw : w ≠ 0) (k : ℕ) (hk : 1 ≤ k) :
    let δ₁ : ℝ := min (Real.pi / 4) (‖w‖ / 32)
    stripAmp (arg w) ((2 * (k : ℝ) + 1) * Real.pi + δ₁) ≤ ‖w‖ := by
  intro δ₁
  set α : ℝ := arg w
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hα_gt : -Real.pi < α := neg_pi_lt_arg w
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hδ₁_pos : 0 < δ₁ := lt_min (by positivity) (by positivity)
  have hδ₁_le : δ₁ ≤ Real.pi / 4 := min_le_left _ _
  set ψ₁ : ℝ := (2 * (k : ℝ) + 1) * Real.pi + δ₁
  have hsin1 : Real.sin ψ₁ = -Real.sin δ₁ := sin_add_two_mul_add_one_mul_pi k δ₁
  have hcos1 : Real.cos ψ₁ = -Real.cos δ₁ := cos_add_two_mul_add_one_mul_pi k δ₁
  have hδ₁_pi : δ₁ < Real.pi := hδ₁_le.trans_lt (by linarith [Real.pi_pos])
  have hsinδ₁_pos : 0 < Real.sin δ₁ := Real.sin_pos_of_pos_of_lt_pi hδ₁_pos hδ₁_pi
  have hsinδ₁_le : Real.sin δ₁ ≤ δ₁ := Real.sin_le hδ₁_pos.le
  have hcosδ₁_ge : 1 / 2 ≤ Real.cos δ₁ := by
    have hle_pi3 : δ₁ ≤ Real.pi / 3 := hδ₁_le.trans (by linarith [Real.pi_pos])
    have hle_pi : Real.pi / 3 ≤ Real.pi := by linarith [Real.pi_pos]
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hδ₁_pos.le hle_pi hle_pi3
  have hcosδ₁_pos : 0 < Real.cos δ₁ := by linarith
  have hy₁_gt : 1 < ψ₁ + α := by
    have hpi3 : 3 < Real.pi := Real.pi_gt_three
    nlinarith
  set t₁ : ℝ := (ψ₁ + α) * Real.cos δ₁ / Real.sin δ₁
  have ht₁_pos : 0 < t₁ := by positivity
  have hhalf : t₁ / 2 < Real.exp (t₁ / 2) := by
    linarith [Real.add_one_le_exp (t₁ / 2)]
  have hexp_gt : t₁ ^ 2 / 4 < Real.exp t₁ := by
    have hsq := sq_lt_sq' (by linarith) hhalf
    have h2 : (Real.exp (t₁ / 2)) ^ 2 = Real.exp t₁ := by
      rw [sq, ← Real.exp_add]
      ring_nf
    linarith
  have hexp_neg_lt : Real.exp (-t₁) < 4 / t₁ ^ 2 := by
    rw [Real.exp_neg, ← one_div, div_lt_div_iff₀ (Real.exp_pos t₁) (by positivity)]
    linarith
  have hF_eq : stripAmp α ψ₁ = ((ψ₁ + α) / Real.sin δ₁) * Real.exp (-t₁) := by
    dsimp [stripAmp]
    rw [hsin1, hcos1, neg_neg]
    congr 2
    dsimp [t₁]
    ring
  have hF_lt_16 : stripAmp α ψ₁ < 16 * δ₁ := by
    rw [hF_eq]
    have hmul_lt : ((ψ₁ + α) / Real.sin δ₁) * Real.exp (-t₁) <
        ((ψ₁ + α) / Real.sin δ₁) * (4 / t₁ ^ 2) :=
      mul_lt_mul_of_pos_left hexp_neg_lt (by positivity)
    have hid : ((ψ₁ + α) / Real.sin δ₁) * (4 / t₁ ^ 2) =
        4 * Real.sin δ₁ / ((ψ₁ + α) * Real.cos δ₁ ^ 2) := by
      dsimp [t₁]
      field_simp [hsinδ₁_pos.ne', hcosδ₁_pos.ne', (zero_lt_one.trans hy₁_gt).ne']
    have hden_ge : 1 / 4 ≤ (ψ₁ + α) * Real.cos δ₁ ^ 2 := by
      have hcos_sq : 1 / 4 ≤ Real.cos δ₁ ^ 2 := by nlinarith
      nlinarith
    have hbound : 4 * Real.sin δ₁ / ((ψ₁ + α) * Real.cos δ₁ ^ 2) ≤ 16 * δ₁ := by
      rw [div_le_iff₀ (by positivity)]
      calc 4 * Real.sin δ₁ ≤ 4 * δ₁ := by linarith
        _ = 16 * δ₁ * (1 / 4) := by ring
        _ ≤ 16 * δ₁ * ((ψ₁ + α) * Real.cos δ₁ ^ 2) :=
          mul_le_mul_of_nonneg_left hden_ge (by positivity)
    exact hmul_lt.trans_le (hid ▸ hbound)
  have h16_le : 16 * δ₁ ≤ ‖w‖ := by
    have : δ₁ ≤ ‖w‖ / 32 := min_le_right _ _
    linarith
  exact (hF_lt_16.trans_le h16_le).le

private lemma stripAmp_right_ge {w : ℂ} (hw : w ≠ 0) (k : ℕ) (hk : 1 ≤ k) :
    let δ₂ : ℝ := min (Real.pi / 4) ((2 * ‖w‖)⁻¹)
    ‖w‖ ≤ stripAmp (arg w) ((2 * (k : ℝ) + 2) * Real.pi - δ₂) := by
  intro δ₂
  set α : ℝ := arg w
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hα_gt : -Real.pi < α := neg_pi_lt_arg w
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hδ₂_pos : 0 < δ₂ := lt_min (by positivity) (by positivity)
  have hδ₂_le : δ₂ ≤ Real.pi / 4 := min_le_left _ _
  set ψ₂ : ℝ := (2 * (k : ℝ) + 2) * Real.pi - δ₂
  have hsin2 : Real.sin ψ₂ = -Real.sin δ₂ := sin_two_mul_add_two_mul_pi_sub k δ₂
  have hcos2 : Real.cos ψ₂ = Real.cos δ₂ := cos_two_mul_add_two_mul_pi_sub k δ₂
  have hδ₂_pi : δ₂ < Real.pi := hδ₂_le.trans_lt (by linarith [Real.pi_pos])
  have hsinδ₂_pos : 0 < Real.sin δ₂ := Real.sin_pos_of_pos_of_lt_pi hδ₂_pos hδ₂_pi
  have hsinδ₂_le : Real.sin δ₂ ≤ δ₂ := Real.sin_le hδ₂_pos.le
  have hcosδ₂_pos : 0 < Real.cos δ₂ := by
    have hle_pi3 : δ₂ ≤ Real.pi / 3 := hδ₂_le.trans (by linarith [Real.pi_pos])
    have hle_pi : Real.pi / 3 ≤ Real.pi := by linarith [Real.pi_pos]
    have : 1 / 2 ≤ Real.cos δ₂ := by
      rw [← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi hδ₂_pos.le hle_pi hle_pi3
    linarith
  have hy₂_gt : 1 < ψ₂ + α := by
    have hpi3 : 3 < Real.pi := Real.pi_gt_three
    nlinarith
  have hexp_ge : 1 ≤ Real.exp (-(ψ₂ + α) * Real.cos ψ₂ / Real.sin ψ₂) := by
    refine Real.one_le_exp ?_
    rw [hsin2, hcos2]
    have : -(ψ₂ + α) * Real.cos δ₂ / (-Real.sin δ₂) =
        (ψ₂ + α) * Real.cos δ₂ / Real.sin δ₂ := by ring
    rw [this]
    positivity
  have hF_eq : stripAmp α ψ₂ = ((ψ₂ + α) / Real.sin δ₂) *
      Real.exp (-(ψ₂ + α) * Real.cos ψ₂ / Real.sin ψ₂) := by
    dsimp [stripAmp]
    rw [hsin2, neg_neg]
  have hdiv_ge : ‖w‖ ≤ (ψ₂ + α) / Real.sin δ₂ := by
    have h1 : δ₂ ≤ (2 * ‖w‖)⁻¹ := min_le_right _ _
    have h2 : 2 * ‖w‖ ≤ δ₂⁻¹ := (le_inv_comm₀ hδ₂_pos (by positivity)).mp h1
    have h3 : ‖w‖ ≤ 1 / δ₂ := by
      rw [one_div]
      linarith
    calc ‖w‖ ≤ 1 / δ₂ := h3
      _ ≤ 1 / Real.sin δ₂ := one_div_le_one_div_of_le hsinδ₂_pos hsinδ₂_le
      _ ≤ (ψ₂ + α) / Real.sin δ₂ :=
        div_le_div_of_nonneg_right hy₂_gt.le hsinδ₂_pos.le
  rw [hF_eq]
  calc ‖w‖ ≤ (ψ₂ + α) / Real.sin δ₂ := hdiv_ge
    _ = ((ψ₂ + α) / Real.sin δ₂) * 1 := (mul_one _).symm
    _ ≤ ((ψ₂ + α) / Real.sin δ₂) * Real.exp (-(ψ₂ + α) * Real.cos ψ₂ / Real.sin ψ₂) :=
      mul_le_mul_of_nonneg_left hexp_ge (by positivity)

/-- For every nonzero $w \in \mathbb{C}$ and every integer $k \ge 1$, there exists a solution
$z \in \mathbb{C}$ to $z e^z = w$ in the horizontal strip
$(2k + 1)\pi + \arg w < \mathrm{Im}(z) < (2k + 2)\pi + \arg w$. -/
theorem exists_mul_exp_eq_in_strip {w : ℂ} (hw : w ≠ 0) (k : ℕ) (hk : 1 ≤ k) :
    ∃ z : ℂ, z * exp z = w ∧
      (2 * (k : ℝ) + 1) * Real.pi + arg w < z.im ∧
      z.im < (2 * (k : ℝ) + 2) * Real.pi + arg w := by
  set α : ℝ := arg w
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  set δ₁ : ℝ := min (Real.pi / 4) (‖w‖ / 32)
  set δ₂ : ℝ := min (Real.pi / 4) ((2 * ‖w‖)⁻¹)
  have hδ₁_le : δ₁ ≤ Real.pi / 4 := min_le_left _ _
  have hδ₂_le : δ₂ ≤ Real.pi / 4 := min_le_left _ _
  set ψ₁ : ℝ := (2 * (k : ℝ) + 1) * Real.pi + δ₁
  set ψ₂ : ℝ := (2 * (k : ℝ) + 2) * Real.pi - δ₂
  have hψ_lt : ψ₁ < ψ₂ := by
    have : δ₁ + δ₂ ≤ Real.pi / 2 := by linarith
    linarith [Real.pi_pos]
  have hsin_neg : ∀ ψ ∈ Icc ψ₁ ψ₂, Real.sin ψ < 0 := by
    intro ψ hψ
    have hδ₁_pos : 0 < δ₁ := lt_min (by positivity) (by positivity)
    have hδ₂_pos : 0 < δ₂ := lt_min (by positivity) (by positivity)
    have hlo : (2 * (k : ℝ) + 1) * Real.pi < ψ := by linarith [hψ.1]
    have hhi : ψ < (2 * (k : ℝ) + 2) * Real.pi := by linarith [hψ.2]
    set t : ℝ := ψ - (2 * (k : ℝ) + 1) * Real.pi
    have ht0 : 0 < t := by linarith
    have htpi : t < Real.pi := by linarith
    have hψ_eq : ψ = (2 * (k : ℝ) + 1) * Real.pi + t := by ring
    rw [hψ_eq, sin_add_two_mul_add_one_mul_pi]
    exact neg_lt_zero.mpr (Real.sin_pos_of_pos_of_lt_pi ht0 htpi)
  have hcont : ContinuousOn (stripAmp α) (Icc ψ₁ ψ₂) := by
    refine ContinuousOn.mul ?_ (Real.continuous_exp.comp_continuousOn ?_)
    · refine (continuous_id.add continuous_const).continuousOn.div
        Real.continuous_sin.neg.continuousOn fun ψ hψ ↦ ?_
      exact neg_ne_zero.mpr (hsin_neg ψ hψ).ne
    · refine ((continuous_id.add continuous_const).neg.mul
        Real.continuous_cos).continuousOn.div Real.continuous_sin.continuousOn fun ψ hψ ↦ ?_
      exact (hsin_neg ψ hψ).ne
  have hF₁ : stripAmp α ψ₁ ≤ ‖w‖ := stripAmp_left_le hw k hk
  have hF₂ : ‖w‖ ≤ stripAmp α ψ₂ := stripAmp_right_ge hw k hk
  obtain ⟨ψ, hψIcc, hFψ⟩ :=
    intermediate_value_Icc hψ_lt.le hcont ⟨hF₁, hF₂⟩
  have hsin_nz : Real.sin ψ ≠ 0 := (hsin_neg ψ hψIcc).ne
  set y : ℝ := ψ + α
  set x : ℝ := -y * Real.cos ψ / Real.sin ψ
  refine ⟨(x : ℂ) + (y : ℂ) * I, ?_, ?_, ?_⟩
  · rw [strip_param_mul_exp α ψ hsin_nz]
    change ((stripAmp α ψ : ℝ) : ℂ) * exp ((α : ℂ) * I) = w
    rw [hFψ]
    exact norm_mul_exp_arg_mul_I w
  · simp only [add_im, ofReal_im, mul_im, I_re, I_im, mul_zero,
      mul_one, add_zero, zero_add]
    have hδ₁_pos : 0 < δ₁ := lt_min (by positivity) (by positivity)
    have hψ_gt : (2 * (k : ℝ) + 1) * Real.pi < ψ := by linarith [hψIcc.1]
    dsimp [y]
    linarith
  · simp only [add_im, ofReal_im, mul_im, I_re, I_im, mul_zero,
      mul_one, add_zero, zero_add]
    have hδ₂_pos : 0 < δ₂ := lt_min (by positivity) (by positivity)
    have hψ_lt' : ψ < (2 * (k : ℝ) + 2) * Real.pi := by linarith [hψIcc.2]
    dsimp [y]
    linarith

/-- For every nonzero $w \in \mathbb{C}$, there exists a sequence $(z_k)_{k \in \mathbb{N}}$ of
solutions to $z_k e^{z_k} = w$ with strictly positive and strictly increasing imaginary parts. -/
theorem exists_strictMono_im_mul_exp_eq {w : ℂ} (hw : w ≠ 0) :
    ∃ z : ℕ → ℂ, (∀ k, z k * exp (z k) = w) ∧
      (∀ k, 0 < (z k).im) ∧ StrictMono (fun k ↦ (z k).im) := by
  classical
  have hstep : ∀ k : ℕ, ∃ z : ℂ, z * exp z = w ∧
      (2 * ((k + 1 : ℕ) : ℝ) + 1) * Real.pi + arg w < z.im ∧
      z.im < (2 * ((k + 1 : ℕ) : ℝ) + 2) * Real.pi + arg w :=
    fun k ↦ exists_mul_exp_eq_in_strip hw (k + 1) (Nat.succ_pos k)
  let z : ℕ → ℂ := fun k ↦ (hstep k).choose
  refine ⟨z, fun k ↦ (hstep k).choose_spec.1, fun k ↦ ?_, strictMono_nat_of_lt_succ fun k ↦ ?_⟩
  · have hlo : (2 * ((k + 1 : ℕ) : ℝ) + 1) * Real.pi + arg w < (z k).im :=
      (hstep k).choose_spec.2.1
    have harg := neg_pi_lt_arg w
    have hpi := Real.pi_pos
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hkpi : 0 ≤ (k : ℝ) * Real.pi := mul_nonneg hk hpi.le
    push_cast at hlo
    linarith
  · have hhi : (z k).im < (2 * ((k + 1 : ℕ) : ℝ) + 2) * Real.pi + arg w :=
      (hstep k).choose_spec.2.2
    have hlo : (2 * ((k + 1 + 1 : ℕ) : ℝ) + 1) * Real.pi + arg w < (z (k + 1)).im :=
      (hstep (k + 1)).choose_spec.2.1
    have hpi := Real.pi_pos
    push_cast at hhi hlo
    linarith

/-- For every nonzero $w \in \mathbb{C}$, the root set $\{z \in \mathbb{C} : z e^z = w\}$ is
infinite. -/
theorem infinite_mul_exp_eq {w : ℂ} (hw : w ≠ 0) : {z : ℂ | z * exp z = w}.Infinite := by
  obtain ⟨z, hz_eq, _, hz_mono⟩ := exists_strictMono_im_mul_exp_eq hw
  refine Set.infinite_of_injective_forall_mem (fun i j hij ↦ hz_mono.injective ?_) hz_eq
  exact congrArg Complex.im hij

/-- For every nonzero $c \in \mathbb{R}$, there exist sequences
$\xi, \eta : \mathbb{N} \to \mathbb{R}$ with $0 < \eta_k$ strictly increasing such that both
$\xi_k + i \eta_k$ and $\xi_k - i \eta_k$ solve $z e^z = c$ for every $k \in \mathbb{N}$. -/
theorem exists_strictMono_conjugate_pair_mul_exp_eq {c : ℝ} (hc : c ≠ 0) :
    ∃ ξ η : ℕ → ℝ, (∀ k, 0 < η k) ∧ StrictMono η ∧
      (∀ k, (ξ k + η k * I) * exp (ξ k + η k * I) = c) ∧
      (∀ k, (ξ k - η k * I) * exp (ξ k - η k * I) = c) := by
  obtain ⟨z, hz_eq, hz_pos, hz_mono⟩ :=
    exists_strictMono_im_mul_exp_eq (w := (c : ℂ)) (ofReal_ne_zero.mpr hc)
  refine ⟨fun k ↦ (z k).re, fun k ↦ (z k).im, hz_pos, hz_mono, fun k ↦ ?_, fun k ↦ ?_⟩
  · simpa [re_add_im (z k)] using hz_eq k
  · have hconj : ((z k).re : ℂ) - ((z k).im : ℂ) * I = starRingEnd ℂ (z k) := by
      apply Complex.ext <;> simp
    rw [hconj, conj_mul_exp_eq_iff_ofReal]
    exact hz_eq k

end Complex

/-! ### Concrete witnesses -/

namespace Real

/-- Concrete witness for the empty real root regime: $w e^w = -2 e^{-1}$ has no real root. -/
theorem not_exists_mul_exp_eq_neg_two_mul_exp_neg_one :
    ¬ ∃ w : ℝ, w * exp w = -2 * exp (-1) :=
  not_exists_mul_exp_eq_of_lt (by linarith [exp_pos (-1)])

private lemma neg_exp_neg_one_lt_neg_one_fourth : -exp (-1) < (-1 / 4 : ℝ) := by
  have hexp : exp 1 < 4 := exp_one_lt_d9.trans (by norm_num)
  have hexp_neg : 1 / 4 < exp (-1) := by
    rw [exp_neg, one_div, inv_lt_inv₀ (by norm_num) (exp_pos 1)]
    exact hexp
  linarith

/-- Concrete two-root witness at $c = -1/4 \in (-e^{-1}, 0)$:
$w e^w = -1/4 \iff w = W_0(-1/4) \lor w = W_{-1}(-1/4)$. -/
theorem mul_exp_eq_neg_one_fourth_iff (w : ℝ) :
    w * exp w = -1 / 4 ↔ w = lambertW (-1 / 4) ∨ w = lambertWNeg (-1 / 4) :=
  mul_exp_eq_iff_of_neg_exp_neg_one_lt neg_exp_neg_one_lt_neg_one_fourth (by norm_num) w

/-- Strict separation of the two real roots at $c = -1/4$: $W_{-1}(-1/4) < W_0(-1/4)$. -/
theorem lambertWNeg_neg_one_fourth_lt_lambertW :
    lambertWNeg (-1 / 4) < lambertW (-1 / 4) :=
  lambertWNeg_lt_lambertW neg_exp_neg_one_lt_neg_one_fourth (by norm_num)

/-- Concrete unique-real-root witness at $c = 1$: $w e^w = 1 \iff w = W_0(1)$. -/
theorem mul_exp_eq_one_iff (w : ℝ) : w * exp w = 1 ↔ w = lambertW 1 :=
  mul_exp_eq_iff_of_nonneg zero_le_one w

/-- Strict positivity of the omega constant $W_0(1) > 0$. -/
theorem lambertW_one_pos : 0 < lambertW 1 :=
  lambertW_pos zero_lt_one

end Real

namespace Complex

/-- Concrete witness of infinitely many complex roots of $z e^z = 1$. -/
theorem infinite_mul_exp_eq_one : {z : ℂ | z * exp z = 1}.Infinite :=
  infinite_mul_exp_eq one_ne_zero

/-- Concrete witness of ascending complex-conjugate pairs solving $z e^z = 1$. -/
theorem exists_strictMono_conjugate_pair_mul_exp_eq_one :
    ∃ ξ η : ℕ → ℝ, (∀ k, 0 < η k) ∧ StrictMono η ∧
      (∀ k, (ξ k + η k * I) * exp (ξ k + η k * I) = 1) ∧
      (∀ k, (ξ k - η k * I) * exp (ξ k - η k * I) = 1) := by
  simpa using exists_strictMono_conjugate_pair_mul_exp_eq (c := 1) one_ne_zero

end Complex

end
