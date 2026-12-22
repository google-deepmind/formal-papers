module

public import PaperLib.Analysis.BooleanFunction.ProductMarkov

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Mossel–Oleszkiewicz–Sen Reverse Hypercontractivity

Self-contained formalization under standard Lean axioms of the Mossel–Oleszkiewicz–Sen (2013)
reverse hypercontractive inequality on finite product probability spaces:

- **Single-site and tensorized reverse hypercontractivity**: proved via the elementary hyperbolic
  inequality, the finite-space reverse logarithmic Sobolev inequality, Gross's ODE along
  $p(s) = 1 - (1 - p)e^s$, and Minkowski / reverse-Minkowski / Hölder tensorization across
  coordinates (`mos_reverse_hypercontractivity`).

## Main declarations

- `BooleanFunction.mos_reverse_hypercontractivity`.

## References

* Qiang Wu, *Approximate Counting for Mixed $p$-Spin Glasses in Weak External Fields via Cluster
  Expansion*, arXiv:2610.37630 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

namespace BooleanFunction

open Filter Finset Set
open scoped Topology BigOperators BooleanFunction

/-! ### Hyperbolic Inequality, Reverse Log-Sobolev, and Single-Site ODE -/

section SingleSiteReverseHC

private def sinhHalf (x : ℝ) : ℝ := (Real.exp x - Real.exp (-x)) / 2

private def coshHalf (x : ℝ) : ℝ := (Real.exp x + Real.exp (-x)) / 2

private lemma hasDerivAt_sinhHalf (x : ℝ) : HasDerivAt sinhHalf (coshHalf x) x := by
  rw [show sinhHalf = fun x : ℝ ↦ (Real.exp x - Real.exp (-x)) / 2 from rfl]
  convert (((hasDerivAt_id' x).exp).fun_sub ((hasDerivAt_neg x).exp)).div_const 2 using 1
  dsimp [coshHalf]; ring

private lemma hasDerivAt_coshHalf (x : ℝ) : HasDerivAt coshHalf (sinhHalf x) x := by
  rw [show coshHalf = fun x : ℝ ↦ (Real.exp x + Real.exp (-x)) / 2 from rfl]
  convert (((hasDerivAt_id' x).exp).fun_add ((hasDerivAt_neg x).exp)).div_const 2 using 1
  dsimp [sinhHalf]; ring

private lemma one_le_coshHalf (x : ℝ) : 1 ≤ coshHalf x := by
  dsimp [coshHalf]
  linarith [Real.add_one_le_exp x, Real.add_one_le_exp (-x)]

private lemma sinhHalf_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ sinhHalf x := by
  dsimp [sinhHalf]
  linarith [Real.exp_le_exp.mpr (by linarith : -x ≤ x)]

private lemma sinhHalf_neg (x : ℝ) : sinhHalf (-x) = -sinhHalf x := by
  dsimp [sinhHalf]; rw [neg_neg]; ring

private lemma self_le_sinhHalf_nonneg {x : ℝ} (hx : 0 ≤ x) : x ≤ sinhHalf x := by
  let f : ℝ → ℝ := fun u ↦ sinhHalf u - u
  have hd : ∀ u : ℝ, HasDerivAt f (coshHalf u - 1) u := fun u ↦
    (hasDerivAt_sinhHalf u).fun_sub (hasDerivAt_id' u)
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun u _ ↦ (hd u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hd u).hasDerivWithinAt)
      (fun u _ ↦ sub_nonneg.mpr (one_le_coshHalf u))
  have h0 := hmono le_rfl hx hx
  dsimp [f, sinhHalf] at h0
  rw [neg_zero, Real.exp_zero, sub_self, zero_div, sub_zero] at h0
  dsimp [sinhHalf]; linarith

private lemma sinhHalf_div_monotoneOn_Ioi : MonotoneOn (fun x : ℝ ↦ sinhHalf x / x) (Ioi 0) := by
  let h : ℝ → ℝ := fun x ↦ x * coshHalf x - sinhHalf x
  have hdh : ∀ x : ℝ, HasDerivAt h (x * sinhHalf x) x := fun x ↦ by
    convert ((hasDerivAt_id' x).mul (hasDerivAt_coshHalf x)).fun_sub
      (hasDerivAt_sinhHalf x) using 1
    ring
  have hh_nonneg : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ h x := fun x hx ↦ by
    have hmono_h : MonotoneOn h (Ici 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (fun u _ ↦ (hdh u).continuousAt.continuousWithinAt)
        (fun u _ ↦ (hdh u).hasDerivWithinAt)
        (fun u hu ↦ mul_nonneg (interior_subset hu) (sinhHalf_nonneg (interior_subset hu)))
    have h0 := hmono_h le_rfl (le_of_lt hx) (le_of_lt hx)
    dsimp [h, sinhHalf] at h0
    rw [zero_mul, neg_zero, Real.exp_zero, sub_self, zero_div, sub_zero] at h0
    exact h0
  have hd_within : ∀ x ∈ interior (Ioi (0 : ℝ)),
      HasDerivWithinAt (fun y : ℝ ↦ sinhHalf y / y) (h x / x ^ 2) (interior (Ioi 0)) x :=
    fun x hx ↦ by
      have hx0 : 0 < x := interior_subset hx
      convert ((hasDerivAt_sinhHalf x).fun_div (hasDerivAt_id' x) hx0.ne').hasDerivWithinAt
        using 1
      dsimp [h]; ring
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
    (fun x hx ↦ ((hasDerivAt_sinhHalf x).continuousAt.div continuousAt_id
      (ne_of_gt hx)).continuousWithinAt)
    hd_within
    fun x hx ↦ div_nonneg (hh_nonneg x (interior_subset hx)) (sq_nonneg x)

private lemma rpow_sub_one_mul_log_le {u r : ℝ} (hu : 0 < u) (hr1 : r < 1) (hr0 : r ≠ 0) :
    r * (u ^ r - 1) * Real.log u ≤ (r ^ 2 / (1 - r)) * (u - 1) * (1 - u ^ (r - 1)) := by
  have hr_sub : 0 < 1 - r := sub_pos.mpr hr1
  let v : ℝ := Real.log u / 2
  have huv : u = Real.exp (2 * v) := by
    rw [show 2 * v = Real.log u by dsimp [v]; ring, Real.exp_log hu]
  have hur : u ^ r = Real.exp (2 * r * v) := by
    rw [huv, ← Real.exp_mul]; ring_nf
  have hur1 : u ^ (r - 1) = Real.exp (2 * (r - 1) * v) := by
    rw [huv, ← Real.exp_mul]; ring_nf
  have hsinh_step : ∀ w : ℝ, 0 ≤ w →
      w * sinhHalf (r * w) / r ≤ sinhHalf w * sinhHalf ((1 - r) * w) / (1 - r) := fun w hw ↦ by
    rcases eq_or_lt_of_le hw with rfl | hw_pos
    · simp [sinhHalf]
    rcases lt_or_gt_of_ne hr0 with hr_neg | hr_pos
    · set a : ℝ := -r
      have ha_pos : 0 < a := neg_pos.mpr hr_neg
      have h1mr : 1 - r = 1 + a := by dsimp [a]; ring
      have haw_pos : 0 < a * w := mul_pos ha_pos hw_pos
      have h1aw_pos : 0 < (1 + a) * w := mul_pos (by linarith) hw_pos
      have hmono := sinhHalf_div_monotoneOn_Ioi haw_pos h1aw_pos
        (mul_le_mul_of_nonneg_right (by linarith) hw_pos.le)
      have h1w : 1 ≤ sinhHalf w / w := (one_le_div hw_pos).mpr (self_le_sinhHalf_nonneg hw_pos.le)
      have hmul := mul_le_mul hmono h1w zero_le_one
        (div_nonneg (sinhHalf_nonneg h1aw_pos.le) h1aw_pos.le)
      rw [mul_one] at hmul
      have hrew : w * sinhHalf (r * w) / r = w ^ 2 * (sinhHalf (a * w) / (a * w)) := by
        rw [show r = -a by dsimp [a]; ring, neg_mul, sinhHalf_neg]
        field_simp [ha_pos.ne', hw_pos.ne']
      have hrew2 : sinhHalf w * sinhHalf ((1 - r) * w) / (1 - r) =
          w ^ 2 * ((sinhHalf ((1 + a) * w) / ((1 + a) * w)) * (sinhHalf w / w)) := by
        rw [h1mr]
        field_simp [hw_pos.ne', (by linarith : 1 + a ≠ 0)]
      rw [hrew, hrew2]
      exact mul_le_mul_of_nonneg_left hmul (sq_nonneg w)
    · have hrw_pos : 0 < r * w := mul_pos hr_pos hw_pos
      have h1rw_pos : 0 < (1 - r) * w := mul_pos hr_sub hw_pos
      have hmono := sinhHalf_div_monotoneOn_Ioi hrw_pos hw_pos
        (mul_le_of_le_one_left hw_pos.le hr1.le)
      have h1w : 1 ≤ sinhHalf ((1 - r) * w) / ((1 - r) * w) :=
        (one_le_div h1rw_pos).mpr (self_le_sinhHalf_nonneg h1rw_pos.le)
      have hmul := mul_le_mul hmono h1w zero_le_one
        (div_nonneg (sinhHalf_nonneg hw_pos.le) hw_pos.le)
      rw [mul_one] at hmul
      have hrew : w * sinhHalf (r * w) / r = w ^ 2 * (sinhHalf (r * w) / (r * w)) := by
        field_simp [hr_pos.ne', hw_pos.ne']
      have hrew2 : sinhHalf w * sinhHalf ((1 - r) * w) / (1 - r) =
          w ^ 2 * ((sinhHalf w / w) * (sinhHalf ((1 - r) * w) / ((1 - r) * w))) := by
        field_simp [hw_pos.ne', hr_sub.ne']
      rw [hrew, hrew2]
      exact mul_le_mul_of_nonneg_left hmul (sq_nonneg w)
  have hsinh_v : v * sinhHalf (r * v) / r ≤ sinhHalf v * sinhHalf ((1 - r) * v) / (1 - r) := by
    rcases le_or_gt 0 v with hv0 | hv0
    · exact hsinh_step v hv0
    · have hneg := hsinh_step (-v) (by linarith)
      rw [mul_neg (1 - r), mul_neg r, sinhHalf_neg, sinhHalf_neg, sinhHalf_neg] at hneg
      simpa using hneg
  have hmul_pos : 0 < 4 * Real.exp (r * v) * r ^ 2 := by positivity
  have hmain := mul_le_mul_of_nonneg_left hsinh_v hmul_pos.le
  have hlhs_eq : (4 * Real.exp (r * v) * r ^ 2) * (v * sinhHalf (r * v) / r) =
      r * (u ^ r - 1) * Real.log u := by
    have hlog : Real.log u = 2 * v := by dsimp [v]; ring
    rw [hur, hlog]
    dsimp [sinhHalf]
    have hexp_split : Real.exp (2 * r * v) = Real.exp (r * v) * Real.exp (r * v) := by
      rw [← Real.exp_add]; ring_nf
    rw [hexp_split, Real.exp_neg]
    field_simp [hr0]
    ring
  have hrhs_eq : (4 * Real.exp (r * v) * r ^ 2) *
      (sinhHalf v * sinhHalf ((1 - r) * v) / (1 - r)) =
      (r ^ 2 / (1 - r)) * (u - 1) * (1 - u ^ (r - 1)) := by
    rw [hur1, huv]
    dsimp [sinhHalf]
    have he1 : Real.exp (2 * v) = Real.exp v * Real.exp v := by
      rw [show (2 : ℝ) * v = v + v by ring, Real.exp_add]
    have he2 : Real.exp (2 * (r - 1) * v) = Real.exp ((r - 1) * v) * Real.exp ((r - 1) * v) := by
      rw [show 2 * (r - 1) * v = (r - 1) * v + (r - 1) * v by ring, Real.exp_add]
    have he_prod : Real.exp (r * v) = Real.exp v * Real.exp ((r - 1) * v) := by
      rw [show r * v = v + (r - 1) * v by ring, Real.exp_add]
    have hinv1 : Real.exp (-v) = (Real.exp v)⁻¹ := Real.exp_neg v
    have hinv2 : Real.exp ((1 - r) * v) = (Real.exp ((r - 1) * v))⁻¹ := by
      rw [show (1 - r) * v = -((r - 1) * v) by ring, Real.exp_neg]
    have hneg2 : Real.exp (-((1 - r) * v)) = Real.exp ((r - 1) * v) := by
      rw [show -((1 - r) * v) = (r - 1) * v by ring]
    have hev_ne : Real.exp v ≠ 0 := Real.exp_ne_zero v
    have herv_ne : Real.exp ((r - 1) * v) ≠ 0 := Real.exp_ne_zero ((r - 1) * v)
    rw [he1, he2, he_prod, hinv1, hinv2, hneg2]
    field_simp [hr_sub.ne', hev_ne, herv_ne]
    ring
  linarith

private lemma finite_reverse_log_sobolev {α : Type*} [Fintype α] {w X : α → ℝ}
    (hw : ∀ x, 0 ≤ w x) (hw_sum : ∑ x, w x = 1) (hX : ∀ x, 0 < X x)
    {r : ℝ} (hr1 : r < 1) (hr0 : r ≠ 0) :
    (∑ x, w x * (X x ^ r * Real.log (X x ^ r))) -
        (∑ x, w x * X x ^ r) * Real.log (∑ x, w x * X x ^ r) ≤
      (r ^ 2 / (1 - r)) *
        ((∑ x, w x * X x) * (∑ x, w x * X x ^ (r - 1)) - ∑ x, w x * X x ^ r) := by
  have hXr_pos : ∀ x, 0 < X x ^ r := fun x ↦ Real.rpow_pos_of_pos (hX x) r
  have hne_w : ∃ x₀ : α, 0 < w x₀ := by
    by_contra! hle
    have h0 : ∑ x, w x = 0 := Finset.sum_eq_zero fun x _ ↦ le_antisymm (hle x) (hw x)
    linarith
  obtain ⟨x₀, hx₀⟩ := hne_w
  have hEXr_pos : 0 < ∑ x, w x * X x ^ r :=
    Finset.sum_pos' (fun x _ ↦ mul_nonneg (hw x) (hXr_pos x).le)
      ⟨x₀, Finset.mem_univ x₀, mul_pos hx₀ (hXr_pos x₀)⟩
  have hjensen : Real.exp (∑ x, w x * Real.log (X x ^ r)) ≤ ∑ x, w x * X x ^ r := by
    simpa [smul_eq_mul, Real.exp_log (hXr_pos _)] using convexOn_exp.map_sum_le
      (fun x _ ↦ hw x) hw_sum (fun x _ ↦ Set.mem_univ (Real.log (X x ^ r)))
  have hlog_le : ∑ x, w x * Real.log (X x ^ r) ≤ Real.log (∑ x, w x * X x ^ r) := by
    simpa using Real.log_le_log (Real.exp_pos _) hjensen
  have hent_le : (∑ x, w x * (X x ^ r * Real.log (X x ^ r))) -
      (∑ x, w x * X x ^ r) * Real.log (∑ x, w x * X x ^ r) ≤
      (∑ x, w x * (X x ^ r * Real.log (X x ^ r))) -
      (∑ x, w x * X x ^ r) * (∑ y, w y * Real.log (X y ^ r)) := by
    linarith [mul_le_mul_of_nonneg_left hlog_le hEXr_pos.le]
  have hsym1 : (∑ x, w x * (X x ^ r * Real.log (X x ^ r))) -
      (∑ x, w x * X x ^ r) * (∑ y, w y * Real.log (X y ^ r)) =
      (1 / 2 : ℝ) * ∑ x, ∑ y, w x * w y *
        (X x ^ r - X y ^ r) * (r * Real.log (X x) - r * Real.log (X y)) := by
    have hlog_r : ∀ z : α, Real.log (X z ^ r) = r * Real.log (X z) :=
      fun z ↦ Real.log_rpow (hX z) r
    simp_rw [hlog_r]
    have hexp : ∀ x y : α,
        w x * w y * (X x ^ r - X y ^ r) * (r * Real.log (X x) - r * Real.log (X y)) =
        r * (w y * (w x * (X x ^ r * Real.log (X x)))) +
        r * (w x * (w y * (X y ^ r * Real.log (X y)))) -
        r * ((w x * X x ^ r) * (w y * Real.log (X y))) -
        r * ((w y * X y ^ r) * (w x * Real.log (X x))) := fun _ _ ↦ by ring
    have hleft_rew : (∑ x, w x * (X x ^ r * (r * Real.log (X x)))) -
        (∑ x, w x * X x ^ r) * (∑ y, w y * (r * Real.log (X y))) =
        r * (∑ x, w x * (X x ^ r * Real.log (X x))) -
        r * ((∑ x, w x * X x ^ r) * (∑ y, w y * Real.log (X y))) := by
      have ha : (∑ x, w x * (X x ^ r * (r * Real.log (X x)))) =
          r * ∑ x, w x * (X x ^ r * Real.log (X x)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring
      have hb : (∑ y, w y * (r * Real.log (X y))) = r * ∑ y, w y * Real.log (X y) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ by ring
      rw [ha, hb]; ring
    rw [hleft_rew]
    simp only [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, hw_sum, one_mul]
    ring
  have hsym2 : (1 / 2 : ℝ) * ∑ x, ∑ y, w x * w y *
      ((r ^ 2 / (1 - r)) * (X x - X y) * (X y ^ (r - 1) - X x ^ (r - 1))) =
      (r ^ 2 / (1 - r)) *
        ((∑ x, w x * X x) * (∑ x, w x * X x ^ (r - 1)) - ∑ x, w x * X x ^ r) := by
    have h1r : (1 : ℝ) + (r - 1) ≠ 0 := by rw [add_sub_cancel]; exact hr0
    have hpow : ∀ z : α, X z * X z ^ (r - 1) = X z ^ r := fun z ↦ by
      rw [← Real.rpow_one_add' (hX z).le h1r]
      congr 1; ring
    have hexp : ∀ x y : α, w x * w y *
        ((r ^ 2 / (1 - r)) * (X x - X y) * (X y ^ (r - 1) - X x ^ (r - 1))) =
        (r ^ 2 / (1 - r)) * ((w x * X x) * (w y * X y ^ (r - 1)) +
          (w y * X y) * (w x * X x ^ (r - 1)) -
          w y * (w x * X x ^ r) -
          w x * (w y * X y ^ r)) := fun x y ↦ by
      have hx := hpow x; have hy := hpow y
      linear_combination -(r ^ 2 / (1 - r)) * w x * w y * hx -
        (r ^ 2 / (1 - r)) * w x * w y * hy
    simp only [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, hw_sum, one_mul]
    ring
  have hpt : ∀ x y : α,
      w x * w y * (X x ^ r - X y ^ r) * (r * Real.log (X x) - r * Real.log (X y)) ≤
        w x * w y *
          ((r ^ 2 / (1 - r)) * (X x - X y) * (X y ^ (r - 1) - X x ^ (r - 1))) := fun x y ↦ by
    have hu : 0 < X x / X y := div_pos (hX x) (hX y)
    have hineq := rpow_sub_one_mul_log_le hu hr1 hr0
    have hlhs : (X x ^ r - X y ^ r) * (r * Real.log (X x) - r * Real.log (X y)) =
        X y ^ r * (r * ((X x / X y) ^ r - 1) * Real.log (X x / X y)) := by
      rw [Real.div_rpow (hX x).le (hX y).le, Real.log_div (hX x).ne' (hX y).ne']
      field_simp [(hXr_pos y).ne']
    have h1r : (1 : ℝ) + (r - 1) ≠ 0 := by rw [add_sub_cancel]; exact hr0
    have hrhs : (r ^ 2 / (1 - r)) * (X x - X y) * (X y ^ (r - 1) - X x ^ (r - 1)) =
        X y ^ r * ((r ^ 2 / (1 - r)) * (X x / X y - 1) * (1 - (X x / X y) ^ (r - 1))) := by
      rw [Real.div_rpow (hX x).le (hX y).le]
      have hsplit : X y ^ r = X y * X y ^ (r - 1) := by
        rw [← Real.rpow_one_add' (hX y).le h1r]
        congr 1; ring
      have hyr1 : X y ^ (r - 1) ≠ 0 := (Real.rpow_pos_of_pos (hX y) _).ne'
      rw [hsplit]
      field_simp [(hX y).ne', hyr1]
    calc w x * w y * (X x ^ r - X y ^ r) * (r * Real.log (X x) - r * Real.log (X y))
        = (w x * w y * X y ^ r) * (r * ((X x / X y) ^ r - 1) * Real.log (X x / X y)) := by
          rw [mul_assoc (w x * w y), hlhs, ← mul_assoc]
      _ ≤ (w x * w y * X y ^ r) *
          ((r ^ 2 / (1 - r)) * (X x / X y - 1) * (1 - (X x / X y) ^ (r - 1))) :=
          mul_le_mul_of_nonneg_left hineq (mul_nonneg (mul_nonneg (hw x) (hw y)) (hXr_pos y).le)
      _ = w x * w y * ((r ^ 2 / (1 - r)) * (X x - X y) * (X y ^ (r - 1) - X x ^ (r - 1))) := by
          rw [mul_assoc (w x * w y), ← hrhs, ← mul_assoc]
  have hsum_le : (1 / 2 : ℝ) * ∑ x, ∑ y, w x * w y *
      (X x ^ r - X y ^ r) * (r * Real.log (X x) - r * Real.log (X y)) ≤
      (1 / 2 : ℝ) * ∑ x, ∑ y, w x * w y *
        ((r ^ 2 / (1 - r)) * (X x - X y) * (X y ^ (r - 1) - X x ^ (r - 1))) :=
    mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ hpt x y) (by positivity)
  linarith [hent_le, hsym1, hsym2, hsum_le]

private lemma single_site_reverse_hypercontractivity_nonzero {α : Type*} [Fintype α]
    {w f : α → ℝ} (hw : ∀ x, 0 ≤ w x) (hw_sum : ∑ x, w x = 1) (hf : ∀ x, 0 < f x)
    {q p : ℝ} (hqp : q < p) (hp1 : p < 1) (hq0 : q ≠ 0) (hp0 : p ≠ 0) :
    (∑ x, w x * f x ^ p) ^ (1 / p) ≤
      (∑ x, w x * (Real.exp (-Real.log ((1 - q) / (1 - p))) * f x +
        (1 - Real.exp (-Real.log ((1 - q) / (1 - p)))) * ∑ y, w y * f y) ^ q) ^ (1 / q) := by
  have hp_sub : 0 < 1 - p := sub_pos.mpr hp1
  have hq_sub : 0 < 1 - q := sub_pos.mpr (hqp.trans hp1)
  have hratio_gt : 1 < (1 - q) / (1 - p) := (one_lt_div hp_sub).mpr (by linarith)
  set tStar : ℝ := Real.log ((1 - q) / (1 - p))
  have htStar_pos : 0 < tStar := Real.log_pos hratio_gt
  set Ef : ℝ := ∑ y, w y * f y
  have hne_w : ∃ x₀ : α, 0 < w x₀ := by
    by_contra! hle
    have h0 : ∑ x, w x = 0 := Finset.sum_eq_zero fun x _ ↦ le_antisymm (hle x) (hw x)
    linarith
  obtain ⟨x₀, hx₀⟩ := hne_w
  have hEf_pos : 0 < Ef :=
    Finset.sum_pos' (fun y _ ↦ mul_nonneg (hw y) (hf y).le)
      ⟨x₀, Finset.mem_univ x₀, mul_pos hx₀ (hf x₀)⟩
  let P : ℝ → ℝ := fun s ↦ 1 - (1 - p) * Real.exp s
  let X : ℝ → α → ℝ := fun s x ↦ Real.exp (-s) * f x + (1 - Real.exp (-s)) * Ef
  have hP_lt : ∀ s : ℝ, P s < 1 := fun s ↦ by
    dsimp [P]; linarith [mul_pos hp_sub (Real.exp_pos s)]
  have hdP : ∀ s : ℝ, HasDerivAt P (-(1 - P s)) s := fun s ↦ by
    convert (hasDerivAt_const s (1 : ℝ)).fun_sub ((hasDerivAt_id' s).exp.const_mul (1 - p)) using 1
    dsimp [P]; ring
  have hdX : ∀ s : ℝ, ∀ x : α, HasDerivAt (fun u ↦ X u x) (Ef - X s x) s := fun s x ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u) * f x) (-Real.exp (-s) * f x) s := by
      convert (hasDerivAt_neg s).exp.mul_const (f x) using 1; ring
    have h2 : HasDerivAt (fun u : ℝ ↦ (1 - Real.exp (-u)) * Ef) (Real.exp (-s) * Ef) s := by
      convert ((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_neg s).exp).mul_const Ef using 1
      ring
    convert h1.fun_add h2 using 1
    dsimp [X]; ring
  have hX_pos_of_nonneg : ∀ {s : ℝ}, 0 ≤ s → ∀ x : α, 0 < X s x := fun {s} hs x ↦ by
    have he1 : 0 < Real.exp (-s) := Real.exp_pos (-s)
    have he2 : 0 ≤ 1 - Real.exp (-s) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    dsimp [X]
    linarith [mul_pos he1 (hf x), mul_nonneg he2 hEf_pos.le]
  have hEX_eq : ∀ s : ℝ, ∑ x, w x * X s x = Ef := fun s ↦ by
    have hexp : ∀ x : α, w x * X s x = Real.exp (-s) * (w x * f x) +
        ((1 - Real.exp (-s)) * Ef) * w x := fun x ↦ by dsimp [X]; ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hw_sum]
    dsimp [Ef]; ring
  let H : ℝ → ℝ := fun s ↦ ∑ x, w x * (X s x) ^ P s
  let G : ℝ → ℝ := fun s ↦
    if P s = 0 then ∑ x, w x * Real.log (X s x) else Real.log (H s) / P s
  have hG_eq_ne : ∀ {s : ℝ}, P s ≠ 0 → G s = Real.log (H s) / P s := fun hs ↦ ite_eq_right hs
  have hdH : ∀ {s : ℝ}, 0 ≤ s →
      HasDerivAt H (∑ x, w x * (-(1 - P s) * (X s x) ^ P s * Real.log (X s x) +
        P s * (X s x) ^ (P s - 1) * (Ef - X s x))) s := fun {s} hs ↦ by
    have hsum := HasDerivAt.sum (u := (Finset.univ : Finset α))
      fun (x : α) (_ : x ∈ (Finset.univ : Finset α)) ↦
        ((hdX s x).rpow (hdP s) (hX_pos_of_nonneg hs x)).const_mul (w x)
    convert hsum using 1
    · ext u; simp [H]
    · refine Finset.sum_congr rfl fun x _ ↦ ?_; ring
  have hG_contAt_of_ne : ∀ {s : ℝ}, 0 ≤ s → P s ≠ 0 → ContinuousAt G s := by
    intro s hs0 hPs
    have hH_pos : 0 < H s := Finset.sum_pos'
      (fun x _ ↦ mul_nonneg (hw x) (Real.rpow_pos_of_pos (hX_pos_of_nonneg hs0 x) _).le)
      ⟨x₀, Finset.mem_univ x₀, mul_pos hx₀ (Real.rpow_pos_of_pos (hX_pos_of_nonneg hs0 x₀) _)⟩
    have hH_cont : ContinuousAt H s := (hdH hs0).continuousAt
    have hdiv_cont : ContinuousAt (fun u ↦ Real.log (H u) / P u) s :=
      (hH_cont.log hH_pos.ne').div (hdP s).continuousAt hPs
    refine ContinuousAt.congr hdiv_cont ?_
    filter_upwards [(hdP s).continuousAt.eventually_ne hPs] with u hu
    exact (hG_eq_ne hu).symm
  have hG_mono_piece : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
      (∀ s ∈ Ioo a b, P s ≠ 0) → ContinuousOn G (Icc a b) → G a ≤ G b := by
    intro a b ha hab hne_oo hcont
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) (f' := deriv G) hcont ?_ ?_
      ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
    · intro s hs
      have hs0 : 0 ≤ s := ha.trans (interior_subset hs).1
      have hPs : P s ≠ 0 := hne_oo s (by simpa [interior_Icc] using hs)
      have hH_pos : 0 < H s := Finset.sum_pos'
        (fun x _ ↦ mul_nonneg (hw x) (Real.rpow_pos_of_pos (hX_pos_of_nonneg hs0 x) _).le)
        ⟨x₀, Finset.mem_univ x₀, mul_pos hx₀ (Real.rpow_pos_of_pos (hX_pos_of_nonneg hs0 x₀) _)⟩
      have hd_div := ((hdH hs0).log hH_pos.ne').fun_div (hdP s) hPs
      have hderiv_eq : deriv G s = deriv (fun u ↦ Real.log (H u) / P u) s := by
        refine Filter.EventuallyEq.deriv_eq ?_
        filter_upwards [(hdP s).continuousAt.eventually_ne hPs] with u hu
        exact hG_eq_ne hu
      rw [hderiv_eq, hd_div.deriv]
      exact hd_div.hasDerivWithinAt.congr_of_eventuallyEq
        (nhdsWithin_le_nhds ((hdP s).continuousAt.eventually_ne hPs |>.mono fun u hu ↦ hG_eq_ne hu))
        (hG_eq_ne hPs)
    · intro s hs
      have hs0 : 0 ≤ s := ha.trans (interior_subset hs).1
      have hPs : P s ≠ 0 := hne_oo s (by simpa [interior_Icc] using hs)
      have hH_pos : 0 < H s := Finset.sum_pos'
        (fun x _ ↦ mul_nonneg (hw x) (Real.rpow_pos_of_pos (hX_pos_of_nonneg hs0 x) _).le)
        ⟨x₀, Finset.mem_univ x₀, mul_pos hx₀ (Real.rpow_pos_of_pos (hX_pos_of_nonneg hs0 x₀) _)⟩
      have hd_div := ((hdH hs0).log hH_pos.ne').fun_div (hdP s) hPs
      have hderiv_eq : deriv G s = deriv (fun u ↦ Real.log (H u) / P u) s := by
        refine Filter.EventuallyEq.deriv_eq ?_
        filter_upwards [(hdP s).continuousAt.eventually_ne hPs] with u hu
        exact hG_eq_ne hu
      rw [hderiv_eq, hd_div.deriv]
      set H' : ℝ := ∑ x, w x * (-(1 - P s) * (X s x) ^ P s * Real.log (X s x) +
        P s * (X s x) ^ (P s - 1) * (Ef - X s x))
      have hLSI := finite_reverse_log_sobolev hw hw_sum (hX_pos_of_nonneg hs0) (hP_lt s) hPs
      rw [hEX_eq s] at hLSI
      have h1mP : 0 < 1 - P s := sub_pos.mpr (hP_lt s)
      have hH'_rew : H' =
          -(1 - P s) / P s * (∑ x, w x * (X s x ^ P s * Real.log (X s x ^ P s))) +
          P s * (Ef * (∑ x, w x * X s x ^ (P s - 1)) - H s) := by
        dsimp [H', H]
        have hPs1 : (P s - 1) + 1 ≠ 0 := by rw [sub_add_cancel]; exact hPs
        have hterm : ∀ x : α, w x * (-(1 - P s) * (X s x) ^ P s * Real.log (X s x) +
            P s * (X s x) ^ (P s - 1) * (Ef - X s x)) =
            -(1 - P s) / P s * (w x * (X s x ^ P s * Real.log (X s x ^ P s))) +
            P s * (Ef * (w x * X s x ^ (P s - 1)) - w x * X s x ^ P s) := fun x ↦ by
          have hpow : X s x ^ (P s - 1) * X s x = X s x ^ P s := by
            rw [← Real.rpow_add_one' (hX_pos_of_nonneg hs0 x).le hPs1]
            congr 1; ring
          rw [Real.log_rpow (hX_pos_of_nonneg hs0 x) (P s), ← hpow]
          field_simp [hPs]
        simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hnum_rew : H' / H s * P s - Real.log (H s) * (-(1 - P s)) =
          ((1 - P s) / H s) * ((P s ^ 2 / (1 - P s)) *
            (Ef * (∑ x, w x * X s x ^ (P s - 1)) - H s) -
            ((∑ x, w x * (X s x ^ P s * Real.log (X s x ^ P s))) -
              H s * Real.log (H s))) := by
        rw [hH'_rew]
        field_simp [H, hPs, hH_pos.ne', h1mP.ne']
        ring
      rw [hnum_rew]
      exact div_nonneg (mul_nonneg (div_nonneg h1mP.le hH_pos.le) (sub_nonneg.mpr hLSI))
        (sq_nonneg (P s))
  have hG_le : G 0 ≤ G tStar := by
    rcases lt_trichotomy (q * p) 0 with hqp_neg | hqp_zero | hqp_pos
    · have hp_pos : 0 < p := by nlinarith
      have hq_neg : q < 0 := by nlinarith
      set s₀ : ℝ := Real.log (1 / (1 - p))
      have hs₀_pos : 0 < s₀ := Real.log_pos ((one_lt_div hp_sub).mpr (by linarith))
      have hs₀_lt : s₀ < tStar := Real.log_lt_log (by positivity)
        (div_lt_div_of_pos_right (by linarith) hp_sub)
      have hPs₀ : P s₀ = 0 := by
        dsimp [P, s₀]; rw [Real.exp_log (by positivity)]; field_simp [hp_sub.ne']; ring
      have hP_pos_on : ∀ s < s₀, 0 < P s := fun s hs ↦ by
        dsimp [P]
        have hexp_lt : Real.exp s < 1 / (1 - p) := by
          rw [← Real.exp_log (by positivity : 0 < 1 / (1 - p))]
          exact Real.exp_lt_exp.mpr hs
        nlinarith [(lt_div_iff₀ hp_sub).mp hexp_lt]
      have hP_neg_on : ∀ s > s₀, P s < 0 := fun s hs ↦ by
        dsimp [P]
        have hexp_gt : 1 / (1 - p) < Real.exp s := by
          rw [← Real.exp_log (by positivity : 0 < 1 / (1 - p))]
          exact Real.exp_lt_exp.mpr hs
        nlinarith [(div_lt_iff₀ hp_sub).mp hexp_gt]
      have hcont_s₀ : ContinuousAt G s₀ := by
        have hHs₀ : H s₀ = 1 := by
          dsimp [H]; simp [hPs₀, hw_sum]
        have hdH_s₀ := hdH hs₀_pos.le
        simp only [hPs₀, sub_zero, neg_one_mul, zero_mul, add_zero] at hdH_s₀
        have hdLogH := hdH_s₀.log (by rw [hHs₀]; exact one_ne_zero)
        simp only [hHs₀, div_one, Real.rpow_zero, neg_one_mul] at hdLogH
        have hdP_s₀ := hdP s₀
        rw [hPs₀, sub_zero] at hdP_s₀
        have hsl1 := hasDerivAt_iff_tendsto_slope.mp hdLogH
        have hsl2 := hasDerivAt_iff_tendsto_slope.mp hdP_s₀
        have hdiv_tend : Tendsto (fun s ↦ Real.log (H s) / P s) (𝓝[≠] s₀)
            (𝓝 (∑ x, w x * Real.log (X s₀ x))) := by
          have hquot := hsl1.div hsl2 (by norm_num : (-1 : ℝ) ≠ 0)
          simp_rw [mul_neg, Finset.sum_neg_distrib, neg_div_neg_eq, div_one] at hquot
          refine hquot.congr' (eventually_nhdsWithin_of_forall fun s (hs : s ≠ s₀) ↦ ?_)
          have hsub_ne : s - s₀ ≠ 0 := sub_ne_zero.mpr hs
          simp only [Pi.div_apply, slope_def_field, hHs₀, Real.log_one, sub_zero, hPs₀]
          field_simp [hsub_ne]
        have hG_s₀ : G s₀ = ∑ x, w x * Real.log (X s₀ x) := ite_eq_left hPs₀
        rw [continuousAt_iff_punctured_nhds, hG_s₀]
        refine hdiv_tend.congr' (eventually_nhdsWithin_of_forall fun s (hs : s ≠ s₀) ↦ ?_)
        have hPs_ne : P s ≠ 0 := by
          rcases lt_or_gt_of_ne hs with hlt | hgt
          · exact (hP_pos_on s hlt).ne'
          · exact (hP_neg_on s hgt).ne
        exact (hG_eq_ne hPs_ne).symm
      have hleft : G 0 ≤ G s₀ := by
        refine hG_mono_piece le_rfl hs₀_pos.le
          (fun s hs ↦ (hP_pos_on s hs.2).ne') fun s hs ↦ ?_
        rcases eq_or_lt_of_le hs.2 with rfl | hlt
        · exact hcont_s₀.continuousWithinAt
        · exact (hG_contAt_of_ne hs.1 (hP_pos_on s hlt).ne').continuousWithinAt
      have hright : G s₀ ≤ G tStar := by
        refine hG_mono_piece hs₀_pos.le hs₀_lt.le
          (fun s hs ↦ (hP_neg_on s hs.1).ne) fun s hs ↦ ?_
        rcases eq_or_lt_of_le hs.1 with rfl | hgt
        · exact hcont_s₀.continuousWithinAt
        · exact (hG_contAt_of_ne (hs₀_pos.le.trans hs.1) (hP_neg_on s hgt).ne).continuousWithinAt
      exact hleft.trans hright
    · exfalso; rcases mul_eq_zero.mp hqp_zero with h | h <;> contradiction
    · have hP_ne_all : ∀ s ∈ Icc 0 tStar, P s ≠ 0 := fun s hs ↦ by
        rcases lt_or_gt_of_ne hp0 with hp_neg | hp_pos
        · have hq_neg : q < 0 := by nlinarith
          have hPs_le : P s ≤ p := by
            dsimp [P]
            have : 1 ≤ Real.exp s := Real.one_le_exp hs.1
            nlinarith
          linarith
        · have hq_pos : 0 < q := by nlinarith
          have hexp_le : Real.exp s ≤ (1 - q) / (1 - p) := by
            rw [← Real.exp_log (zero_lt_one.trans hratio_gt)]
            exact Real.exp_le_exp.mpr hs.2
          have hPs_ge : q ≤ P s := by
            dsimp [P]
            nlinarith [(le_div_iff₀ hp_sub).mp hexp_le]
          linarith
      exact hG_mono_piece le_rfl htStar_pos.le (fun s hs ↦ hP_ne_all s (Ioo_subset_Icc_self hs))
        (fun s hs ↦ (hG_contAt_of_ne hs.1 (hP_ne_all s hs)).continuousWithinAt)
  have hP0 : P 0 = p := by simp [P]
  have hPtStar : P tStar = q := by
    dsimp [P, tStar]; rw [Real.exp_log (by positivity)]; field_simp [hp_sub.ne']; ring
  have hG0 : Real.exp (G 0) = (∑ x, w x * f x ^ p) ^ (1 / p) := by
    rw [hG_eq_ne (hP0 ▸ hp0), hP0]
    have hX0 : ∀ x, X 0 x = f x := fun x ↦ by simp [X]
    simp_rw [H, hP0, hX0]
    have hpos : 0 < ∑ x, w x * f x ^ p := Finset.sum_pos'
      (fun x _ ↦ mul_nonneg (hw x) (Real.rpow_pos_of_pos (hf x) p).le)
      ⟨x₀, Finset.mem_univ x₀, mul_pos hx₀ (Real.rpow_pos_of_pos (hf x₀) p)⟩
    rw [Real.rpow_def_of_pos hpos, div_eq_mul_inv, one_div]
  have hGtStar : Real.exp (G tStar) = (∑ x, w x * X tStar x ^ q) ^ (1 / q) := by
    rw [hG_eq_ne (hPtStar ▸ hq0), hPtStar]
    simp_rw [H, hPtStar]
    have hpos : 0 < ∑ x, w x * X tStar x ^ q := Finset.sum_pos'
      (fun x _ ↦ mul_nonneg (hw x) (Real.rpow_pos_of_pos (hX_pos_of_nonneg htStar_pos.le x) q).le)
      ⟨x₀, Finset.mem_univ x₀,
        mul_pos hx₀ (Real.rpow_pos_of_pos (hX_pos_of_nonneg htStar_pos.le x₀) q)⟩
    rw [Real.rpow_def_of_pos hpos, div_eq_mul_inv, one_div]
  rw [← hG0, ← hGtStar]
  exact Real.exp_le_exp.mpr hG_le

private lemma two_term_minkowski_pos {α : Type*} [Fintype α] {u A B : α → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hA : ∀ i, 0 < A i) (hB : ∀ i, 0 < B i)
    (hne : ∃ i₀ : α, 0 < u i₀) {r : ℝ} (hr0 : r ≠ 0) :
    (r > 1 → (∑ i, u i * (A i + B i) ^ r) ^ (1 / r) ≤
      (∑ i, u i * A i ^ r) ^ (1 / r) + (∑ i, u i * B i ^ r) ^ (1 / r)) ∧
    (r < 1 → (∑ i, u i * A i ^ r) ^ (1 / r) + (∑ i, u i * B i ^ r) ^ (1 / r) ≤
      (∑ i, u i * (A i + B i) ^ r) ^ (1 / r)) := by
  obtain ⟨i₀, hi₀⟩ := hne
  have hAB : ∀ i, 0 < A i + B i := fun i ↦ add_pos (hA i) (hB i)
  set S : ℝ := ∑ i, u i * (A i + B i) ^ r
  have hS_pos : 0 < S := Finset.sum_pos'
    (fun i _ ↦ mul_nonneg (hu i) (Real.rpow_pos_of_pos (hAB i) r).le)
    ⟨i₀, Finset.mem_univ i₀, mul_pos hi₀ (Real.rpow_pos_of_pos (hAB i₀) r)⟩
  have hSA_pos : 0 < ∑ i, u i * A i ^ r := Finset.sum_pos'
    (fun i _ ↦ mul_nonneg (hu i) (Real.rpow_pos_of_pos (hA i) r).le)
    ⟨i₀, Finset.mem_univ i₀, mul_pos hi₀ (Real.rpow_pos_of_pos (hA i₀) r)⟩
  have hSB_pos : 0 < ∑ i, u i * B i ^ r := Finset.sum_pos'
    (fun i _ ↦ mul_nonneg (hu i) (Real.rpow_pos_of_pos (hB i) r).le)
    ⟨i₀, Finset.mem_univ i₀, mul_pos hi₀ (Real.rpow_pos_of_pos (hB i₀) r)⟩
  have hsplit : (∑ i, u i * A i * (A i + B i) ^ (r - 1)) +
      (∑ i, u i * B i * (A i + B i) ^ (r - 1)) = S := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpow : (A i + B i) * (A i + B i) ^ (r - 1) = (A i + B i) ^ r := by
      have h1r : (1 : ℝ) + (r - 1) ≠ 0 := by ring_nf; exact hr0
      rw [← Real.rpow_one_add' (hAB i).le h1r]
      congr 1; ring
    linear_combination u i * hpow
  constructor
  · intro hgt
    have h1mr : 0 < r - 1 := sub_pos.mpr hgt
    have hpq : Real.HolderConjugate r (r / (r - 1)) :=
      Real.holderConjugate_iff.mpr ⟨hgt, by field_simp [hr0, h1mr.ne']; ring⟩
    have hhold : ∀ C : α → ℝ, (∀ i, 0 < C i) →
        ∑ i, u i * C i * (A i + B i) ^ (r - 1) ≤
          (∑ i, u i * C i ^ r) ^ (1 / r) * S ^ ((r - 1) / r) := fun C hC ↦ by
      have hi := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ
        (f := fun i ↦ u i ^ (1 / r) * C i)
        (g := fun i ↦ u i ^ ((r - 1) / r) * (A i + B i) ^ (r - 1)) hpq
        (fun i _ ↦ mul_nonneg (Real.rpow_nonneg (hu i) _) (hC i).le)
        (fun i _ ↦ mul_nonneg (Real.rpow_nonneg (hu i) _) (Real.rpow_nonneg (hAB i).le _))
      have hl : ∑ i, (u i ^ (1 / r) * C i) * (u i ^ ((r - 1) / r) * (A i + B i) ^ (r - 1)) =
          ∑ i, u i * C i * (A i + B i) ^ (r - 1) := Finset.sum_congr rfl fun i _ ↦ by
        have hexp : 1 / r + (r - 1) / r = 1 := by field_simp [hr0]; ring
        rw [show (u i ^ (1 / r) * C i) * (u i ^ ((r - 1) / r) * (A i + B i) ^ (r - 1)) =
          (u i ^ (1 / r) * u i ^ ((r - 1) / r)) * C i * (A i + B i) ^ (r - 1) by ring,
          ← Real.rpow_add' (hu i) (by rw [hexp]; exact one_ne_zero), hexp, Real.rpow_one]
      have hr1' : (∑ i, (u i ^ (1 / r) * C i) ^ r) ^ (1 / r) = (∑ i, u i * C i ^ r) ^ (1 / r) := by
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Real.mul_rpow (Real.rpow_nonneg (hu i) _) (hC i).le,
          ← Real.rpow_mul (hu i), one_div_mul_cancel hr0, Real.rpow_one]
      have hr2' : (∑ i, (u i ^ ((r - 1) / r) * (A i + B i) ^ (r - 1)) ^ (r / (r - 1))) ^
          (1 / (r / (r - 1))) = S ^ ((r - 1) / r) := by
        rw [show (1 : ℝ) / (r / (r - 1)) = (r - 1) / r by field_simp [hr0, h1mr.ne']]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Real.mul_rpow (Real.rpow_nonneg (hu i) _) (Real.rpow_nonneg (hAB i).le _),
          ← Real.rpow_mul (hu i), ← Real.rpow_mul (hAB i).le,
          div_mul_div_cancel₀ hr0, div_self h1mr.ne',
          Real.rpow_one, mul_div_cancel₀ _ h1mr.ne']
      rwa [hl, hr1', hr2'] at hi
    have hsum_le : S ≤ ((∑ i, u i * A i ^ r) ^ (1 / r) + (∑ i, u i * B i ^ r) ^ (1 / r)) *
        S ^ ((r - 1) / r) := by
      have h1 := hhold A hA; have h2 := hhold B hB
      linarith
    have hS_split : S = S ^ (1 / r) * S ^ ((r - 1) / r) := by
      rw [← Real.rpow_add hS_pos, show 1 / r + (r - 1) / r = 1 by field_simp [hr0]; ring,
        Real.rpow_one]
    have hsum_le' : S ^ (1 / r) * S ^ ((r - 1) / r) ≤
        ((∑ i, u i * A i ^ r) ^ (1 / r) + (∑ i, u i * B i ^ r) ^ (1 / r)) *
          S ^ ((r - 1) / r) := by
      rw [← hS_split]; exact hsum_le
    exact le_of_mul_le_mul_right hsum_le' (Real.rpow_pos_of_pos hS_pos ((r - 1) / r))
  · intro hlt
    have h1mr : 0 < 1 - r := sub_pos.mpr hlt
    rcases lt_or_gt_of_ne hr0 with hr_neg | hr_pos
    · have hp : 1 < (1 - r) / (-r) := (one_lt_div (neg_pos.mpr hr_neg)).mpr (by linarith)
      have hpq : Real.HolderConjugate ((1 - r) / (-r)) (1 - r) :=
        Real.holderConjugate_iff.mpr ⟨hp, by field_simp [hr_neg.ne', h1mr.ne']; ring⟩
      have hhold : ∀ C : α → ℝ, (∀ i, 0 < C i) →
          S ^ (-(1 - r) / r) * (∑ i, u i * C i ^ r) ^ (1 / r) ≤
            ∑ i, u i * C i * (A i + B i) ^ (r - 1) := fun C hC ↦ by
        have hi := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ
          (f := fun i ↦ (u i * C i * (A i + B i) ^ (r - 1)) ^ ((-r) / (1 - r)))
          (g := fun i ↦ (u i * C i ^ r) ^ (1 / (1 - r))) hpq
          (fun i _ ↦ Real.rpow_nonneg
            (mul_nonneg (mul_nonneg (hu i) (hC i).le) (Real.rpow_nonneg (hAB i).le _)) _)
          (fun i _ ↦ Real.rpow_nonneg (mul_nonneg (hu i) (Real.rpow_nonneg (hC i).le _)) _)
        have hl : ∑ i, (u i * C i * (A i + B i) ^ (r - 1)) ^ ((-r) / (1 - r)) *
            (u i * C i ^ r) ^ (1 / (1 - r)) = S := Finset.sum_congr rfl fun i _ ↦ by
          have hnn1 : 0 ≤ u i * C i := mul_nonneg (hu i) (hC i).le
          rw [Real.mul_rpow hnn1 (Real.rpow_nonneg (hAB i).le _),
            Real.mul_rpow (hu i) (hC i).le, Real.mul_rpow (hu i) (Real.rpow_nonneg (hC i).le _),
            ← Real.rpow_mul (hAB i).le, ← Real.rpow_mul (hC i).le]
          have e1 : (r - 1) * ((-r) / (1 - r)) = r := by field_simp [h1mr.ne']; ring
          have e2 : (-r) / (1 - r) + r * (1 / (1 - r)) = 0 := by field_simp [h1mr.ne']; ring
          have e3 : (-r) / (1 - r) + 1 / (1 - r) = 1 := by field_simp [h1mr.ne']; ring
          rw [e1]
          calc (u i ^ ((-r) / (1 - r)) * C i ^ ((-r) / (1 - r))) * (A i + B i) ^ r *
                (u i ^ (1 / (1 - r)) * C i ^ (r * (1 / (1 - r))))
              = (u i ^ ((-r) / (1 - r)) * u i ^ (1 / (1 - r))) *
                  (C i ^ ((-r) / (1 - r)) * C i ^ (r * (1 / (1 - r)))) * (A i + B i) ^ r := by ring
            _ = u i * (A i + B i) ^ r := by
                rw [← Real.rpow_add' (hu i) (by rw [e3]; exact one_ne_zero),
                  ← Real.rpow_add (hC i), e3, e2, Real.rpow_one, Real.rpow_zero, mul_one]
        have hr1' : (∑ i, ((u i * C i * (A i + B i) ^ (r - 1)) ^ ((-r) / (1 - r))) ^
            ((1 - r) / (-r))) ^ (1 / ((1 - r) / (-r))) =
            (∑ i, u i * C i * (A i + B i) ^ (r - 1)) ^ ((-r) / (1 - r)) := by
          have hinv : 1 / ((1 - r) / (-r)) = (-r) / (1 - r) := by
            field_simp [h1mr.ne', hr_neg.ne']
          rw [hinv]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hnn : 0 ≤ u i * C i * (A i + B i) ^ (r - 1) :=
            mul_nonneg (mul_nonneg (hu i) (hC i).le) (Real.rpow_nonneg (hAB i).le _)
          rw [← Real.rpow_mul hnn, div_mul_div_cancel₀ h1mr.ne',
            div_self (neg_ne_zero.mpr hr0), Real.rpow_one]
        have hr2' : (∑ i, ((u i * C i ^ r) ^ (1 / (1 - r))) ^ (1 - r)) ^ (1 / (1 - r)) =
            (∑ i, u i * C i ^ r) ^ (1 / (1 - r)) := by
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hnn : 0 ≤ u i * C i ^ r := mul_nonneg (hu i) (Real.rpow_nonneg (hC i).le _)
          rw [← Real.rpow_mul hnn, one_div_mul_cancel h1mr.ne', Real.rpow_one]
        rw [hl, hr1', hr2'] at hi
        set T₁ : ℝ := ∑ i, u i * C i * (A i + B i) ^ (r - 1)
        set T₂ : ℝ := ∑ i, u i * C i ^ r
        have hT₂_pos : 0 < T₂ := Finset.sum_pos'
          (fun i _ ↦ mul_nonneg (hu i) (Real.rpow_nonneg (hC i).le _))
          ⟨i₀, Finset.mem_univ i₀, mul_pos hi₀ (Real.rpow_pos_of_pos (hC i₀) _)⟩
        have hT₁_pos : 0 < T₁ := Finset.sum_pos'
          (fun i _ ↦ mul_nonneg (mul_nonneg (hu i) (hC i).le) (Real.rpow_nonneg (hAB i).le _))
          ⟨i₀, Finset.mem_univ i₀,
            mul_pos (mul_pos hi₀ (hC i₀)) (Real.rpow_pos_of_pos (hAB i₀) _)⟩
        have hpow := Real.rpow_le_rpow hS_pos.le hi (by positivity : 0 ≤ (1 - r) / (-r))
        have hexp_t2 : (1 / (1 - r)) * ((1 - r) / -r) = 1 / -r := by
          field_simp [h1mr.ne', hr_neg.ne']
        rw [Real.mul_rpow (Real.rpow_nonneg hT₁_pos.le _) (Real.rpow_nonneg hT₂_pos.le _),
          ← Real.rpow_mul hT₁_pos.le, ← Real.rpow_mul hT₂_pos.le,
          div_mul_div_cancel₀ h1mr.ne', div_self (neg_ne_zero.mpr hr0), Real.rpow_one,
          hexp_t2] at hpow
        have hmul := mul_le_mul_of_nonneg_right hpow (Real.rpow_pos_of_pos hT₂_pos (1 / r)).le
        rw [mul_assoc, ← Real.rpow_add hT₂_pos,
          show 1 / (-r) + 1 / r = 0 by field_simp [hr_neg.ne']; ring,
          Real.rpow_zero, mul_one] at hmul
        refine hmul.trans_eq' ?_
        congr 1; field_simp [hr_neg.ne']
      have h1 := hhold A hA; have h2 := hhold B hB
      have hsum : S ^ (-(1 - r) / r) *
          ((∑ i, u i * A i ^ r) ^ (1 / r) + (∑ i, u i * B i ^ r) ^ (1 / r)) ≤ S := by
        linarith
      have hmul := mul_le_mul_of_nonneg_left hsum
        (Real.rpow_pos_of_pos hS_pos ((1 - r) / r)).le
      have hexp0 : (1 - r) / r + -(1 - r) / r = 0 := by field_simp [hr_neg.ne']; ring
      have hexp1 : 1 + (1 - r) / r = 1 / r := by field_simp [hr_neg.ne']; ring
      rw [← mul_assoc, ← Real.rpow_add hS_pos, hexp0, Real.rpow_zero, one_mul,
        ← Real.rpow_add_one' hS_pos.le
          (by rw [add_comm _ 1, hexp1]; exact one_div_ne_zero hr_neg.ne),
        add_comm _ 1, hexp1] at hmul
      exact hmul
    · have hp : 1 < 1 / r := (one_lt_div hr_pos).mpr hlt
      have hpq : Real.HolderConjugate (1 / r) (1 / (1 - r)) :=
        Real.holderConjugate_iff.mpr ⟨hp, by simp⟩
      have hhold : ∀ C : α → ℝ, (∀ i, 0 < C i) →
          (∑ i, u i * C i ^ r) ^ (1 / r) ≤
            (∑ i, u i * C i * (A i + B i) ^ (r - 1)) * S ^ ((1 - r) / r) := fun C hC ↦ by
        have hi := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ
          (f := fun i ↦ u i ^ r * (C i * (A i + B i) ^ (r - 1)) ^ r)
          (g := fun i ↦ u i ^ (1 - r) * (A i + B i) ^ (r * (1 - r))) hpq
          (fun i _ ↦ mul_nonneg (Real.rpow_nonneg (hu i) _)
            (Real.rpow_nonneg (mul_nonneg (hC i).le (Real.rpow_nonneg (hAB i).le _)) _))
          (fun i _ ↦ mul_nonneg (Real.rpow_nonneg (hu i) _) (Real.rpow_nonneg (hAB i).le _))
        have hl : ∑ i, (u i ^ r * (C i * (A i + B i) ^ (r - 1)) ^ r) *
            (u i ^ (1 - r) * (A i + B i) ^ (r * (1 - r))) = ∑ i, u i * C i ^ r :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [Real.mul_rpow (hC i).le (Real.rpow_nonneg (hAB i).le _), ← Real.rpow_mul (hAB i).le]
            have e1 : (r - 1) * r + r * (1 - r) = 0 := by ring
            calc (u i ^ r * (C i ^ r * (A i + B i) ^ ((r - 1) * r))) *
                  (u i ^ (1 - r) * (A i + B i) ^ (r * (1 - r)))
                = (u i ^ r * u i ^ (1 - r)) * C i ^ r *
                    ((A i + B i) ^ ((r - 1) * r) * (A i + B i) ^ (r * (1 - r))) := by ring
              _ = u i * C i ^ r := by
                  rw [← Real.rpow_add' (hu i) (by rw [add_sub_cancel]; exact one_ne_zero),
                    ← Real.rpow_add (hAB i), add_sub_cancel, e1,
                    Real.rpow_one, Real.rpow_zero, mul_one]
        have hr1' : (∑ i, (u i ^ r * (C i * (A i + B i) ^ (r - 1)) ^ r) ^ (1 / r)) ^
            (1 / (1 / r)) = (∑ i, u i * C i * (A i + B i) ^ (r - 1)) ^ r := by
          rw [one_div_one_div]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hnn : 0 ≤ C i * (A i + B i) ^ (r - 1) :=
            mul_nonneg (hC i).le (Real.rpow_nonneg (hAB i).le _)
          rw [← Real.mul_rpow (hu i) hnn, ← Real.rpow_mul (mul_nonneg (hu i) hnn),
            mul_one_div_cancel hr_pos.ne', Real.rpow_one, mul_assoc]
        have hr2' : (∑ i, (u i ^ (1 - r) * (A i + B i) ^ (r * (1 - r))) ^ (1 / (1 - r))) ^
            (1 / (1 / (1 - r))) = S ^ (1 - r) := by
          rw [one_div_one_div]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Real.mul_rpow (Real.rpow_nonneg (hu i) _) (Real.rpow_nonneg (hAB i).le _),
            ← Real.rpow_mul (hu i), ← Real.rpow_mul (hAB i).le, mul_one_div_cancel h1mr.ne',
            Real.rpow_one, mul_assoc r, mul_one_div_cancel h1mr.ne', mul_one]
        rw [hl, hr1', hr2'] at hi
        set T₁ : ℝ := ∑ i, u i * C i * (A i + B i) ^ (r - 1)
        have hT₁_nn : 0 ≤ T₁ := Finset.sum_nonneg fun i _ ↦
          mul_nonneg (mul_nonneg (hu i) (hC i).le) (Real.rpow_nonneg (hAB i).le _)
        have hpow := Real.rpow_le_rpow
          (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hu i) (Real.rpow_nonneg (hC i).le _))
          hi (by positivity : 0 ≤ 1 / r)
        rwa [Real.mul_rpow (Real.rpow_nonneg hT₁_nn _) (Real.rpow_nonneg hS_pos.le _),
          ← Real.rpow_mul hT₁_nn, ← Real.rpow_mul hS_pos.le, mul_one_div_cancel hr_pos.ne',
          Real.rpow_one, mul_one_div] at hpow
      have h1 := hhold A hA; have h2 := hhold B hB
      calc (∑ i, u i * A i ^ r) ^ (1 / r) + (∑ i, u i * B i ^ r) ^ (1 / r)
          ≤ ((∑ i, u i * A i * (A i + B i) ^ (r - 1)) +
              (∑ i, u i * B i * (A i + B i) ^ (r - 1))) * S ^ ((1 - r) / r) := by linarith
        _ = S * S ^ ((1 - r) / r) := by rw [hsplit]
        _ = S ^ (1 / r) := by
          rw [← Real.rpow_one_add' hS_pos.le (by positivity : 1 + (1 - r) / r ≠ 0)]
          congr 1; field_simp [hr_pos.ne']; ring

private lemma weighted_rpow_sum_comm {ι κ : Type*} [Fintype ι] [Fintype κ]
    {u : ι → ℝ} {v : κ → ℝ} (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (hne_u : ∃ i₀ : ι, 0 < u i₀) {H : ι → κ → ℝ} (hH : ∀ i j, 0 < H i j)
    {r : ℝ} (hr0 : r ≠ 0) :
    (r > 1 → (∑ j, v j * (∑ i, u i * H i j) ^ r) ^ (1 / r) ≤
      ∑ i, u i * (∑ j, v j * H i j ^ r) ^ (1 / r)) ∧
    (r < 1 → ∑ i, u i * (∑ j, v j * H i j ^ r) ^ (1 / r) ≤
      (∑ j, v j * (∑ i, u i * H i j) ^ r) ^ (1 / r)) := by
  classical
  obtain ⟨i₀, hi₀⟩ := hne_u
  have ha_pos : ∀ j : κ, 0 < ∑ i, u i * H i j := fun j ↦
    Finset.sum_pos' (fun i _ ↦ mul_nonneg (hu i) (hH i j).le)
      ⟨i₀, Finset.mem_univ i₀, mul_pos hi₀ (hH i₀ j)⟩
  have h1r0 : (1 / r : ℝ) ≠ 0 := one_div_ne_zero hr0
  have hfin : ∀ s : Finset κ,
      (r > 1 → (∑ j ∈ s, v j * (∑ i, u i * H i j) ^ r) ^ (1 / r) ≤
        ∑ i, u i * (∑ j ∈ s, v j * H i j ^ r) ^ (1 / r)) ∧
      (r < 1 → ∑ i, u i * (∑ j ∈ s, v j * H i j ^ r) ^ (1 / r) ≤
        (∑ j ∈ s, v j * (∑ i, u i * H i j) ^ r) ^ (1 / r)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, Real.zero_rpow h1r0, mul_zero, Finset.sum_const_zero]
      exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
    | insert j₀ s hj₀ ih =>
      simp only [Finset.sum_insert hj₀]
      rcases eq_or_lt_of_le (hv j₀) with hvj0 | hvj0
      · simp only [← hvj0, zero_mul, zero_add]
        exact ih
      by_cases hvs : ∃ j₁ ∈ s, 0 < v j₁
      · obtain ⟨j₁, hj₁, hvj1⟩ := hvs
        set A : ι → ℝ := fun i ↦ v j₀ * H i j₀ ^ r
        set B : ι → ℝ := fun i ↦ ∑ j ∈ s, v j * H i j ^ r
        have hA : ∀ i, 0 < A i := fun i ↦ mul_pos hvj0 (Real.rpow_pos_of_pos (hH i j₀) r)
        have hB : ∀ i, 0 < B i := fun i ↦ Finset.sum_pos'
          (fun j _ ↦ mul_nonneg (hv j) (Real.rpow_pos_of_pos (hH i j) r).le)
          ⟨j₁, hj₁, mul_pos hvj1 (Real.rpow_pos_of_pos (hH i j₁) r)⟩
        set P₀ : ℝ := v j₀ * (∑ i, u i * H i j₀) ^ r
        set Ps : ℝ := ∑ j ∈ s, v j * (∑ i, u i * H i j) ^ r
        set Qs : ℝ := ∑ i, u i * B i ^ (1 / r)
        set Q_ins : ℝ := ∑ i, u i * (A i + B i) ^ (1 / r)
        have hP₀_pos : 0 < P₀ := mul_pos hvj0 (Real.rpow_pos_of_pos (ha_pos j₀) r)
        have hPs_pos : 0 < Ps := Finset.sum_pos'
          (fun j _ ↦ mul_nonneg (hv j) (Real.rpow_pos_of_pos (ha_pos j) r).le)
          ⟨j₁, hj₁, mul_pos hvj1 (Real.rpow_pos_of_pos (ha_pos j₁) r)⟩
        have hQs_pos : 0 < Qs := Finset.sum_pos'
          (fun i _ ↦ mul_nonneg (hu i) (Real.rpow_pos_of_pos (hB i) (1 / r)).le)
          ⟨i₀, Finset.mem_univ i₀, mul_pos hi₀ (Real.rpow_pos_of_pos (hB i₀) (1 / r))⟩
        have hQins_pos : 0 < Q_ins := Finset.sum_pos'
          (fun i _ ↦ mul_nonneg (hu i) (Real.rpow_pos_of_pos (add_pos (hA i) (hB i)) (1 / r)).le)
          ⟨i₀, Finset.mem_univ i₀,
            mul_pos hi₀ (Real.rpow_pos_of_pos (add_pos (hA i₀) (hB i₀)) (1 / r))⟩
        have hQ₀_pow : (∑ i, u i * A i ^ (1 / r)) ^ r = P₀ := by
          have hterm : ∀ i : ι, u i * A i ^ (1 / r) = v j₀ ^ (1 / r) * (u i * H i j₀) := by
            intro i
            rw [Real.mul_rpow hvj0.le (Real.rpow_nonneg (hH i j₀).le r),
              ← Real.rpow_mul (hH i j₀).le, mul_one_div_cancel hr0, Real.rpow_one]
            ring
          simp_rw [hterm, ← Finset.mul_sum]
          rw [Real.mul_rpow (Real.rpow_nonneg hvj0.le _) (ha_pos j₀).le,
            ← Real.rpow_mul hvj0.le, one_div_mul_cancel hr0, Real.rpow_one]
        have hmink := two_term_minkowski_pos hu hA hB ⟨i₀, hi₀⟩ h1r0
        rw [one_div_one_div, hQ₀_pow] at hmink
        constructor
        · intro hgt
          have h1r_lt : (1 / r : ℝ) < 1 := (div_lt_one (zero_lt_one.trans hgt)).mpr hgt
          have hm := hmink.2 h1r_lt
          have hPs_le : Ps ≤ Qs ^ r := by
            have hle := Real.rpow_le_rpow
              (Real.rpow_nonneg hPs_pos.le (1 / r)) (ih.1 hgt) (zero_lt_one.trans hgt).le
            rwa [← Real.rpow_mul hPs_pos.le, one_div_mul_cancel hr0, Real.rpow_one] at hle
          have hsum_le : P₀ + Ps ≤ Q_ins ^ r := by linarith
          have hpow := Real.rpow_le_rpow (add_pos hP₀_pos hPs_pos).le hsum_le
            (by positivity : 0 ≤ 1 / r)
          rwa [← Real.rpow_mul hQins_pos.le, mul_one_div_cancel hr0, Real.rpow_one] at hpow
        · intro hlt
          rcases lt_or_gt_of_ne hr0 with hr_neg | hr_pos
          · have h1r_lt : (1 / r : ℝ) < 1 := (one_div_neg.mpr hr_neg).trans zero_lt_one
            have hm := hmink.2 h1r_lt
            have hPs_le : Ps ≤ Qs ^ r := by
              have hle := Real.rpow_le_rpow_of_nonpos hQs_pos (ih.2 hlt) hr_neg.le
              rwa [← Real.rpow_mul hPs_pos.le, one_div_mul_cancel hr0, Real.rpow_one] at hle
            have hsum_le : P₀ + Ps ≤ Q_ins ^ r := by linarith
            have hpow := Real.rpow_le_rpow_of_nonpos (add_pos hP₀_pos hPs_pos)
              hsum_le (one_div_nonpos.mpr hr_neg.le)
            rwa [← Real.rpow_mul hQins_pos.le, mul_one_div_cancel hr0, Real.rpow_one] at hpow
          · have h1r_gt : 1 < (1 / r : ℝ) := (one_lt_div hr_pos).mpr hlt
            have hm := hmink.1 h1r_gt
            have hQs_le : Qs ^ r ≤ Ps := by
              have hle := Real.rpow_le_rpow hQs_pos.le (ih.2 hlt) hr_pos.le
              rwa [← Real.rpow_mul hPs_pos.le, one_div_mul_cancel hr0, Real.rpow_one] at hle
            have hsum_le : Q_ins ^ r ≤ P₀ + Ps := by linarith
            have hpow := Real.rpow_le_rpow (Real.rpow_pos_of_pos hQins_pos r).le
              hsum_le (by positivity : 0 ≤ 1 / r)
            rwa [← Real.rpow_mul hQins_pos.le, mul_one_div_cancel hr0, Real.rpow_one] at hpow
      · push Not at hvs
        have hvs0 : ∀ j ∈ s, v j = 0 := fun j hj ↦ le_antisymm (hvs j hj) (hv j)
        have hps0 : ∑ j ∈ s, v j * (∑ i, u i * H i j) ^ r = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by simp [hvs0 j hj]
        have hqs0 : ∀ i, ∑ j ∈ s, v j * H i j ^ r = 0 := fun i ↦
          Finset.sum_eq_zero fun j hj ↦ by simp [hvs0 j hj]
        simp_rw [hps0, hqs0, add_zero]
        have heq : (v j₀ * (∑ i, u i * H i j₀) ^ r) ^ (1 / r) =
            ∑ i, u i * (v j₀ * H i j₀ ^ r) ^ (1 / r) := by
          rw [Real.mul_rpow hvj0.le (Real.rpow_nonneg (ha_pos j₀).le r),
            ← Real.rpow_mul (ha_pos j₀).le, mul_one_div_cancel hr0, Real.rpow_one, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Real.mul_rpow hvj0.le (Real.rpow_nonneg (hH i j₀).le r),
            ← Real.rpow_mul (hH i j₀).le, mul_one_div_cancel hr0, Real.rpow_one]
          ring
        exact ⟨fun _ ↦ heq.le, fun _ ↦ heq.ge⟩
  exact hfin Finset.univ

private lemma prod_piSplitAt {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι)
    {Ω : ι → Type*} (G : ∀ i, Ω i → ℝ) (a : Ω i₀) (b : ∀ j : {j // j ≠ i₀}, Ω j.val) :
    (∏ i : ι, G i ((Equiv.piSplitAt i₀ Ω).symm (a, b) i)) =
      G i₀ a * ∏ j : {j // j ≠ i₀}, G j.val (b j) := by
  let e := Equiv.piSplitAt i₀ Ω
  have hfst : e.symm (a, b) i₀ = a := congrArg Prod.fst (e.apply_symm_apply (a, b))
  have hsnd : ∀ j : {j // j ≠ i₀}, e.symm (a, b) j.val = b j :=
    fun j ↦ congrFun (congrArg Prod.snd (e.apply_symm_apply (a, b))) j
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), hfst]
  congr 1
  have hsub : (Finset.univ : Finset ι).erase i₀ =
      (Finset.univ : Finset {j // j ≠ i₀}).map (Function.Embedding.subtype _) := by
    ext j
    simp [Finset.mem_erase, Finset.mem_map, ne_comm]
  rw [hsub, Finset.prod_map]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [Function.Embedding.coe_subtype, hsnd j]

private lemma sum_piSplitAt {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι)
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)] (F : ((i : ι) → Ω i) → ℝ) :
    (∑ x : (i : ι) → Ω i, F x) =
      ∑ a : Ω i₀, ∑ b : (∀ j : {j // j ≠ i₀}, Ω j.val),
        F ((Equiv.piSplitAt i₀ Ω).symm (a, b)) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Equiv.piSplitAt i₀ Ω).symm
    (fun ab ↦ F ((Equiv.piSplitAt i₀ Ω).symm ab)) F fun _ ↦ rfl).symm

private lemma mos_reverse_hypercontractivity_nonzero :
    ∀ (n : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι] (_ : Fintype.card ι = n)
      {Ω : ι → Type*} [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
      {μ : ∀ i, Ω i → ℝ} (_ : ∀ i y, 0 ≤ μ i y) (_ : ∀ i, ∑ y, μ i y = 1)
      {q p : ℝ} (_ : q < p) (_ : p < 1) (_ : q ≠ 0) (_ : p ≠ 0)
      {f : ((i : ι) → Ω i) → ℝ} (_ : ∀ x, 0 < f x),
      prodMarkovPowerNorm μ p f ≤
        prodMarkovPowerNorm μ q (prodMarkovOp μ (Real.log ((1 - q) / (1 - p))) f)
  | 0, ι, _, _, hn, Ω, _, _, μ, hμ, hμ_sum, q, p, hqp, hp1, hq0, hp0, f, hf => by
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hn
    have : Unique ((i : ι) → Ω i) :=
      ⟨⟨fun i ↦ isEmptyElim i⟩, fun x ↦ funext fun i ↦ isEmptyElim i⟩
    set t : ℝ := Real.log ((1 - q) / (1 - p))
    have hexp_eq : ∀ g : ((i : ι) → Ω i) → ℝ, prodMarkovExpect μ g = g default := fun g ↦ by
      rw [prodMarkovExpect_def, Finset.univ_unique, Finset.sum_singleton,
        Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    have hop_eq : prodMarkovOp μ t f default = f default := by
      rw [prodMarkovOp_def, Finset.univ_unique, Finset.sum_singleton,
        prodMarkovKernel_def, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    rw [prodMarkovPowerNorm_of_ne_zero μ hp0, prodMarkovPowerNorm_of_ne_zero μ hq0,
      hexp_eq, hexp_eq, hop_eq,
      ← Real.rpow_mul (hf default).le, ← Real.rpow_mul (hf default).le,
      mul_one_div_cancel hp0, mul_one_div_cancel hq0, Real.rpow_one]
  | n + 1, ι, _, _, hn, Ω, _, _, μ, hμ, hμ_sum, q, p, hqp, hp1, hq0, hp0, f, hf => by
    classical
    have hcard_pos : 0 < Fintype.card ι := hn ▸ Nat.succ_pos n
    obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp hcard_pos
    let ι' := {j : ι // j ≠ i₀}
    have hn' : Fintype.card ι' = n := by
      rw [Fintype.card_subtype_compl (fun j : ι ↦ j = i₀), Fintype.card_subtype_eq, hn,
        Nat.add_sub_cancel]
    let Ω' : ι' → Type _ := fun j ↦ Ω j.val
    let μ' : ∀ j, Ω' j → ℝ := fun j ↦ μ j.val
    have hμ' : ∀ j y, 0 ≤ μ' j y := fun j y ↦ hμ j.val y
    have hμ'_sum : ∀ j, ∑ y, μ' j y = 1 := fun j ↦ hμ_sum j.val
    set e := Equiv.piSplitAt i₀ Ω
    set t : ℝ := Real.log ((1 - q) / (1 - p))
    have ht_nn : 0 ≤ t := Real.log_nonneg ((one_le_div (sub_pos.mpr hp1)).mpr (by linarith))
    set u₀ : Ω i₀ → ℝ := μ i₀
    set v' : ((j : ι') → Ω' j) → ℝ := fun b ↦ ∏ j : ι', μ' j (b j)
    have hu₀ : ∀ a, 0 ≤ u₀ a := hμ i₀
    have hu₀_sum : ∑ a, u₀ a = 1 := hμ_sum i₀
    have hv' : ∀ b, 0 ≤ v' b := fun b ↦ Finset.prod_nonneg fun j _ ↦ hμ' j (b j)
    have hv'_sum : ∑ b, v' b = 1 := by
      dsimp [v']; rw [← Fintype.prod_sum]; simp [hμ'_sum]
    have hne_u₀ : ∃ a₀ : Ω i₀, 0 < u₀ a₀ := by
      by_contra! hle
      have h0 : ∑ a, u₀ a = 0 := Finset.sum_eq_zero fun a _ ↦ le_antisymm (hle a) (hu₀ a)
      linarith
    have hne_v' : ∃ b₀ : (∀ j : ι', Ω' j), 0 < v' b₀ := by
      by_contra! hle
      have h0 : ∑ b, v' b = 0 := Finset.sum_eq_zero fun b _ ↦ le_antisymm (hle b) (hv' b)
      linarith
    set g₁ : Ω i₀ → (∀ j : ι', Ω' j) → ℝ := fun a b ↦
      Real.exp (-t) * f (e.symm (a, b)) +
        (1 - Real.exp (-t)) * ∑ c : Ω i₀, u₀ c * f (e.symm (c, b))
    have hg₁_pos : ∀ a b, 0 < g₁ a b := fun a b ↦ by
      have he1 : 0 < Real.exp (-t) := Real.exp_pos (-t)
      have he2 : 0 ≤ 1 - Real.exp (-t) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
      have hsum_nn : 0 ≤ ∑ c : Ω i₀, u₀ c * f (e.symm (c, b)) :=
        Finset.sum_nonneg fun c _ ↦ mul_nonneg (hu₀ c) (hf _).le
      dsimp [g₁]
      linarith [mul_pos he1 (hf (e.symm (a, b))), mul_nonneg he2 hsum_nn]
    set g₂ : Ω i₀ → (∀ j : ι', Ω' j) → ℝ := fun a b ↦
      prodMarkovOp μ' t (fun d ↦ g₁ a d) b
    have hg₂_pos : ∀ a b, 0 < g₂ a b :=
      fun a b ↦ prodMarkovOp_pos hμ' hμ'_sum ht_nn (hg₁_pos a) b
    have hg₂_eq : ∀ a b, g₂ a b = prodMarkovOp μ t f (e.symm (a, b)) := by
      intro a b
      rw [prodMarkovOp_def, sum_piSplitAt i₀]
      have hfst : e.symm (a, b) i₀ = a := congrArg Prod.fst (e.apply_symm_apply (a, b))
      have hsnd : ∀ j : ι', e.symm (a, b) j.val = b j :=
        fun j ↦ congrFun (congrArg Prod.snd (e.apply_symm_apply (a, b))) j
      have hker : ∀ (c : Ω i₀) (d : (j : ι') → Ω j.val),
          prodMarkovKernel μ t ((Equiv.piSplitAt i₀ Ω).symm (a, b))
            ((Equiv.piSplitAt i₀ Ω).symm (c, d)) =
          prodMarkovSiteKernel μ t i₀ a c * prodMarkovKernel μ' t b d := fun c d ↦ by
        rw [prodMarkovKernel_def, prodMarkovSiteKernel_def, prodMarkovKernel_def,
          prod_piSplitAt i₀ (fun i y ↦
            Real.exp (-t) * (if y = e.symm (a, b) i then 1 else 0) +
              (1 - Real.exp (-t)) * μ i y) c d, hfst]
        congr 1
        simp_rw [hsnd]
        rfl
      dsimp [e] at hker ⊢
      simp_rw [hker]
      dsimp [g₂, g₁]
      simp_rw [prodMarkovOp_def, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      have hpull : ∑ c : Ω i₀, prodMarkovSiteKernel μ t i₀ a c * prodMarkovKernel μ' t b d *
            f ((Equiv.piSplitAt i₀ Ω).symm (c, d)) =
          prodMarkovKernel μ' t b d *
            ∑ c : Ω i₀, prodMarkovSiteKernel μ t i₀ a c *
              f ((Equiv.piSplitAt i₀ Ω).symm (c, d)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ by ring
      rw [hpull]; congr 1
      have hterm : ∀ c : Ω i₀,
          prodMarkovSiteKernel μ t i₀ a c * f ((Equiv.piSplitAt i₀ Ω).symm (c, d)) =
          Real.exp (-t) * (if c = a then f ((Equiv.piSplitAt i₀ Ω).symm (c, d)) else 0) +
            (1 - Real.exp (-t)) * (u₀ c * f ((Equiv.piSplitAt i₀ Ω).symm (c, d))) := fun c ↦ by
        rw [prodMarkovSiteKernel_def]; dsimp [u₀]; by_cases hca : c = a <;> simp [hca] <;> ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      rfl
    have hstep1 : ∀ b, (∑ a, u₀ a * f (e.symm (a, b)) ^ p) ^ (1 / p) ≤
        (∑ a, u₀ a * g₁ a b ^ q) ^ (1 / q) := fun b ↦
      single_site_reverse_hypercontractivity_nonzero hu₀ hu₀_sum
        (fun a ↦ hf (e.symm (a, b))) hqp hp1 hq0 hp0
    have hstep2 : (∑ b, v' b * ∑ a, u₀ a * f (e.symm (a, b)) ^ p) ^ (1 / p) ≤
        (∑ b, v' b * ((∑ a, u₀ a * g₁ a b ^ q) ^ (1 / q)) ^ p) ^ (1 / p) := by
      have hterm : ∀ b, ((∑ a, u₀ a * f (e.symm (a, b)) ^ p) ^ (1 / p)) ^ p =
          ∑ a, u₀ a * f (e.symm (a, b)) ^ p := fun b ↦ by
        rw [← Real.rpow_mul (Finset.sum_nonneg fun a _ ↦
          mul_nonneg (hu₀ a) (Real.rpow_pos_of_pos (hf _) p).le),
          one_div_mul_cancel hp0, Real.rpow_one]
      have hs1_pos : ∀ b, 0 < (∑ a, u₀ a * f (e.symm (a, b)) ^ p) ^ (1 / p) := fun b ↦ by
        obtain ⟨a₀, ha₀⟩ := hne_u₀
        exact Real.rpow_pos_of_pos (Finset.sum_pos'
          (fun a _ ↦ mul_nonneg (hu₀ a) (Real.rpow_pos_of_pos (hf _) p).le)
          ⟨a₀, Finset.mem_univ a₀, mul_pos ha₀ (Real.rpow_pos_of_pos (hf _) p)⟩) _
      have hs2_pos : ∀ b, 0 < (∑ a, u₀ a * g₁ a b ^ q) ^ (1 / q) := fun b ↦ by
        obtain ⟨a₀, ha₀⟩ := hne_u₀
        exact Real.rpow_pos_of_pos (Finset.sum_pos'
          (fun a _ ↦ mul_nonneg (hu₀ a) (Real.rpow_pos_of_pos (hg₁_pos a b) q).le)
          ⟨a₀, Finset.mem_univ a₀, mul_pos ha₀ (Real.rpow_pos_of_pos (hg₁_pos a₀ b) q)⟩) _
      rcases lt_or_gt_of_ne hp0 with hp_neg | hp_pos
      · have hsum_le : ∑ b, v' b * ((∑ a, u₀ a * g₁ a b ^ q) ^ (1 / q)) ^ p ≤
            ∑ b, v' b * ∑ a, u₀ a * f (e.symm (a, b)) ^ p :=
          Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left
            ((hterm b) ▸ Real.rpow_le_rpow_of_nonpos (hs1_pos b) (hstep1 b) hp_neg.le) (hv' b)
        obtain ⟨b₀, hb₀⟩ := hne_v'
        exact Real.rpow_le_rpow_of_nonpos (Finset.sum_pos'
          (fun b _ ↦ mul_nonneg (hv' b) (Real.rpow_pos_of_pos (hs2_pos b) p).le)
          ⟨b₀, Finset.mem_univ b₀, mul_pos hb₀ (Real.rpow_pos_of_pos (hs2_pos b₀) p)⟩)
          hsum_le (one_div_nonpos.mpr hp_neg.le)
      · exact Real.rpow_le_rpow (Finset.sum_nonneg fun b _ ↦ mul_nonneg (hv' b)
          (Finset.sum_nonneg fun a _ ↦ mul_nonneg (hu₀ a) (Real.rpow_pos_of_pos (hf _) p).le))
          (Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left
            ((hterm b) ▸ Real.rpow_le_rpow (hs1_pos b).le (hstep1 b) hp_pos.le) (hv' b))
          (by positivity)
    have hstep3 : (∑ b, v' b * ((∑ a, u₀ a * g₁ a b ^ q) ^ (1 / q)) ^ p) ^ (1 / p) ≤
        (∑ a, u₀ a * ((∑ b, v' b * g₁ a b ^ p) ^ (1 / p)) ^ q) ^ (1 / q) := by
      set H : Ω i₀ → (∀ j : ι', Ω' j) → ℝ := fun a b ↦ g₁ a b ^ q
      have hH_pos : ∀ a b, 0 < H a b := fun a b ↦ Real.rpow_pos_of_pos (hg₁_pos a b) q
      set r : ℝ := p / q
      have hr0 : r ≠ 0 := div_ne_zero hp0 hq0
      have hcomm := weighted_rpow_sum_comm hu₀ hv' hne_u₀ hH_pos hr0
      have hlhs_rew : ∀ b, ((∑ a, u₀ a * g₁ a b ^ q) ^ (1 / q)) ^ p =
          (∑ a, u₀ a * H a b) ^ r := fun b ↦ by
        rw [← Real.rpow_mul (Finset.sum_nonneg fun a _ ↦ mul_nonneg (hu₀ a) (hH_pos a b).le),
          one_div_mul_eq_div]
      have hrhs_rew : ∀ a, ((∑ b, v' b * g₁ a b ^ p) ^ (1 / p)) ^ q =
          (∑ b, v' b * H a b ^ r) ^ (1 / r) := fun a ↦ by
        have hHr : ∀ b, H a b ^ r = g₁ a b ^ p := fun b ↦ by
          rw [← Real.rpow_mul (hg₁_pos a b).le, mul_div_cancel₀ _ hq0]
        simp_rw [hHr]
        rw [← Real.rpow_mul (Finset.sum_nonneg fun b _ ↦
          mul_nonneg (hv' b) (Real.rpow_pos_of_pos (hg₁_pos a b) p).le)]
        congr 1; dsimp [r]; field_simp [hp0, hq0]
      simp_rw [hlhs_rew]
      rw [show (∑ a, u₀ a * ((∑ b, v' b * g₁ a b ^ p) ^ (1 / p)) ^ q) =
          ∑ a, u₀ a * (∑ b, v' b * H a b ^ r) ^ (1 / r) from
        Finset.sum_congr rfl fun a _ ↦ by rw [hrhs_rew a]]
      obtain ⟨a₀, ha₀⟩ := hne_u₀
      obtain ⟨b₀, hb₀⟩ := hne_v'
      rcases lt_or_gt_of_ne hq0 with hq_neg | hq_pos
      · have hr_lt : r < 1 := by
          rcases lt_or_gt_of_ne hp0 with hp_neg | hp_pos
          · exact (div_lt_one_of_neg hq_neg).mpr hqp
          · exact (div_neg_of_pos_of_neg hp_pos hq_neg).trans zero_lt_one
        have hpos_r : 0 < (∑ a, u₀ a * (∑ b, v' b * H a b ^ r) ^ (1 / r)) :=
          Finset.sum_pos' (fun a _ ↦ mul_nonneg (hu₀ a) (Real.rpow_nonneg
            (Finset.sum_nonneg fun b _ ↦ mul_nonneg (hv' b)
              (Real.rpow_pos_of_pos (hH_pos a b) r).le) _))
            ⟨a₀, Finset.mem_univ a₀, mul_pos ha₀ (Real.rpow_pos_of_pos
              (Finset.sum_pos' (fun b _ ↦ mul_nonneg (hv' b)
                (Real.rpow_pos_of_pos (hH_pos a₀ b) r).le)
                ⟨b₀, Finset.mem_univ b₀, mul_pos hb₀ (Real.rpow_pos_of_pos (hH_pos a₀ b₀) r)⟩)
              _)⟩
        have hpow := Real.rpow_le_rpow_of_nonpos hpos_r (hcomm.2 hr_lt)
          (one_div_nonpos.mpr hq_neg.le)
        rw [← Real.rpow_mul (Finset.sum_nonneg fun b _ ↦
          mul_nonneg (hv' b) (Real.rpow_pos_of_pos (Finset.sum_pos'
            (fun a _ ↦ mul_nonneg (hu₀ a) (hH_pos a b).le)
            ⟨a₀, Finset.mem_univ a₀, mul_pos ha₀ (hH_pos a₀ b)⟩) r).le)] at hpow
        rwa [show (1 / r) * (1 / q) = 1 / p by dsimp [r]; field_simp [hp0, hq0]] at hpow
      · have hr_gt : 1 < r := (one_lt_div hq_pos).mpr hqp
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (Finset.sum_nonneg fun b _ ↦
          mul_nonneg (hv' b) (Real.rpow_nonneg (Finset.sum_nonneg fun a _ ↦
            mul_nonneg (hu₀ a) (hH_pos a b).le) r)) _) (hcomm.1 hr_gt)
          (by positivity : 0 ≤ 1 / q)
        rw [← Real.rpow_mul (Finset.sum_nonneg fun b _ ↦
          mul_nonneg (hv' b) (Real.rpow_nonneg (Finset.sum_nonneg fun a _ ↦
            mul_nonneg (hu₀ a) (hH_pos a b).le) r))] at hpow
        rwa [show (1 / r) * (1 / q) = 1 / p by dsimp [r]; field_simp [hp0, hq0]] at hpow
    have hstep4 : (∑ a, u₀ a * ((∑ b, v' b * g₁ a b ^ p) ^ (1 / p)) ^ q) ^ (1 / q) ≤
        (∑ a, u₀ a * ∑ b, v' b * g₂ a b ^ q) ^ (1 / q) := by
      have hih : ∀ a, (∑ b, v' b * g₁ a b ^ p) ^ (1 / p) ≤
          (∑ b, v' b * g₂ a b ^ q) ^ (1 / q) := fun a ↦ by
        have hcall := mos_reverse_hypercontractivity_nonzero n hn' hμ' hμ'_sum
          hqp hp1 hq0 hp0 (hg₁_pos a)
        rwa [prodMarkovPowerNorm_of_ne_zero μ' hp0, prodMarkovPowerNorm_of_ne_zero μ' hq0,
          prodMarkovExpect_def, prodMarkovExpect_def] at hcall
      obtain ⟨b₀, hb₀⟩ := hne_v'
      have ht1_pos : ∀ a, 0 < (∑ b, v' b * g₁ a b ^ p) ^ (1 / p) := fun a ↦
        Real.rpow_pos_of_pos (Finset.sum_pos'
          (fun b _ ↦ mul_nonneg (hv' b) (Real.rpow_pos_of_pos (hg₁_pos a b) p).le)
          ⟨b₀, Finset.mem_univ b₀, mul_pos hb₀ (Real.rpow_pos_of_pos (hg₁_pos a b₀) p)⟩) _
      have hterm : ∀ a, ((∑ b, v' b * g₂ a b ^ q) ^ (1 / q)) ^ q =
          ∑ b, v' b * g₂ a b ^ q := fun a ↦ by
        rw [← Real.rpow_mul (Finset.sum_nonneg fun b _ ↦
          mul_nonneg (hv' b) (Real.rpow_pos_of_pos (hg₂_pos a b) q).le),
          one_div_mul_cancel hq0, Real.rpow_one]
      rcases lt_or_gt_of_ne hq0 with hq_neg | hq_pos
      · have hsum_le : ∑ a, u₀ a * ∑ b, v' b * g₂ a b ^ q ≤
            ∑ a, u₀ a * ((∑ b, v' b * g₁ a b ^ p) ^ (1 / p)) ^ q :=
          Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
            ((hterm a) ▸ Real.rpow_le_rpow_of_nonpos (ht1_pos a) (hih a) hq_neg.le) (hu₀ a)
        obtain ⟨a₀, ha₀⟩ := hne_u₀
        exact Real.rpow_le_rpow_of_nonpos (Finset.sum_pos'
          (fun a _ ↦ mul_nonneg (hu₀ a) (Finset.sum_nonneg fun b _ ↦
            mul_nonneg (hv' b) (Real.rpow_pos_of_pos (hg₂_pos a b) q).le))
          ⟨a₀, Finset.mem_univ a₀, mul_pos ha₀ (Finset.sum_pos'
            (fun b _ ↦ mul_nonneg (hv' b) (Real.rpow_pos_of_pos (hg₂_pos a₀ b) q).le)
            ⟨b₀, Finset.mem_univ b₀, mul_pos hb₀ (Real.rpow_pos_of_pos (hg₂_pos a₀ b₀) q)⟩)⟩)
          hsum_le (one_div_nonpos.mpr hq_neg.le)
      · exact Real.rpow_le_rpow (Finset.sum_nonneg fun a _ ↦
          mul_nonneg (hu₀ a) (Real.rpow_pos_of_pos (ht1_pos a) q).le)
          (Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
            ((hterm a) ▸ Real.rpow_le_rpow (ht1_pos a).le (hih a) hq_pos.le) (hu₀ a))
          (by positivity)
    have hlhs_eq : prodMarkovPowerNorm μ p f =
        (∑ b, v' b * ∑ a, u₀ a * f (e.symm (a, b)) ^ p) ^ (1 / p) := by
      rw [prodMarkovPowerNorm_of_ne_zero μ hp0, prodMarkovExpect_def, sum_piSplitAt i₀,
        Finset.sum_comm]
      congr 1; refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [prod_piSplitAt i₀ μ a b]; dsimp [u₀, v']; ring
    have hrhs_eq : prodMarkovPowerNorm μ q (prodMarkovOp μ t f) =
        (∑ a, u₀ a * ∑ b, v' b * g₂ a b ^ q) ^ (1 / q) := by
      rw [prodMarkovPowerNorm_of_ne_zero μ hq0, prodMarkovExpect_def, sum_piSplitAt i₀]
      congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [prod_piSplitAt i₀ μ a b, hg₂_eq a b]; dsimp [u₀, v']; ring
    rw [hlhs_eq, hrhs_eq]
    exact hstep2.trans (hstep3.trans hstep4)

private lemma tendsto_prodMarkovPowerNorm_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)] {μ : ∀ i, Ω i → ℝ} (hμ : ∀ i y, 0 ≤ μ i y)
    (hμ_sum : ∀ i, ∑ y, μ i y = 1) {g : ((i : ι) → Ω i) → ℝ} (hg : ∀ x, 0 < g x) :
    Tendsto (fun r : ℝ ↦ prodMarkovPowerNorm μ r g) (𝓝[≠] 0)
      (𝓝 (prodMarkovPowerNorm μ 0 g)) := by
  let w : ((i : ι) → Ω i) → ℝ := fun x ↦ ∏ i : ι, μ i (x i)
  have hw_sum : ∑ x : (i : ι) → Ω i, w x = 1 := by
    dsimp [w]; rw [← Fintype.prod_sum]; simp [hμ_sum]
  let M : ℝ → ℝ := fun r ↦ ∑ x, w x * g x ^ r
  have hM0 : M 0 = 1 := by dsimp [M]; simpa using hw_sum
  have hdM : HasDerivAt M (∑ x, w x * Real.log (g x)) 0 := by
    have hsum := HasDerivAt.sum (u := (Finset.univ : Finset ((i : ι) → Ω i)))
      fun (x : (i : ι) → Ω i) (_ : x ∈ Finset.univ) ↦
        (HasDerivAt.const_rpow (hg x) (hasDerivAt_id' (0 : ℝ))).const_mul (w x)
    convert hsum using 1
    · ext r; simp [M]
    · simp
  have hdLog : HasDerivAt (fun r ↦ Real.log (M r)) (∑ x, w x * Real.log (g x)) 0 := by
    simpa [hM0] using hdM.log (by rw [hM0]; exact one_ne_zero)
  have hsl := hasDerivAt_iff_tendsto_slope.mp hdLog
  have hexp : Tendsto (fun r : ℝ ↦ Real.exp (Real.log (M r) / r)) (𝓝[≠] 0)
      (𝓝 (Real.exp (∑ x, w x * Real.log (g x)))) := by
    refine (Real.continuous_exp.tendsto _).comp (hsl.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with r (_ : r ≠ 0)
    simp [slope_def_field, hM0, div_eq_inv_mul]
  rw [prodMarkovPowerNorm_zero]
  refine hexp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : r ≠ 0)
  have hMr_pos : 0 < M r :=
    prodMarkovExpect_pos_of_pos hμ hμ_sum fun x ↦ Real.rpow_pos_of_pos (hg x) r
  rw [prodMarkovPowerNorm_of_ne_zero μ hr,
    show (prodMarkovExpect μ fun x ↦ g x ^ r) = M r from rfl,
    Real.rpow_def_of_pos hMr_pos, div_eq_mul_inv, one_div]


/-- **Mossel–Oleszkiewicz–Sen (2013) Reverse Hypercontractivity** on finite product spaces:
for every $q \le p < 1$, $t \ge \log\bigl(\frac{1 - q}{1 - p}\bigr)$, and strictly positive
function $f > 0$, $\|T_t f\|_q \ge \|f\|_p$. -/
theorem mos_reverse_hypercontractivity {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)] {μ : ∀ i, Ω i → ℝ}
    (hμ : ∀ i y, 0 ≤ μ i y) (hμ_sum : ∀ i, ∑ y, μ i y = 1)
    {q p t : ℝ} (hqp : q ≤ p) (hp1 : p < 1)
    (ht : Real.log ((1 - q) / (1 - p)) ≤ t)
    {f : ((i : ι) → Ω i) → ℝ} (hf : ∀ x, 0 < f x) :
    prodMarkovPowerNorm μ p f ≤ prodMarkovPowerNorm μ q (prodMarkovOp μ t f) := by
  set t₀ : ℝ := Real.log ((1 - q) / (1 - p))
  have ht₀_nn : 0 ≤ t₀ := Real.log_nonneg ((one_le_div (sub_pos.mpr hp1)).mpr (by linarith))
  have hbase : prodMarkovPowerNorm μ p f ≤ prodMarkovPowerNorm μ q (prodMarkovOp μ t₀ f) := by
    rcases eq_or_lt_of_le hqp with rfl | hqp_lt
    · have ht0 : t₀ = 0 := by
        dsimp [t₀]
        rw [div_self (sub_pos.mpr hp1).ne', Real.log_one]
      rw [ht0]
      exact prodMarkovPowerNorm_prodMarkovOp_le hμ hμ_sum hp1 le_rfl hf
    · by_cases hq0 : q = 0
      · subst q
        have htend_r : Tendsto (fun n : ℕ ↦ p / (n + 2 : ℝ)) atTop (𝓝[≠] 0) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦
            div_ne_zero hqp_lt.ne' (by positivity)⟩
          simpa using tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hlim := (tendsto_prodMarkovPowerNorm_zero hμ hμ_sum
          (prodMarkovOp_pos hμ hμ_sum ht₀_nn hf)).comp htend_r
        refine ge_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
        set r : ℝ := p / (n + 2 : ℝ)
        have hr_pos : 0 < r := div_pos hqp_lt (by positivity)
        have hr_lt : r < p := div_lt_self hqp_lt (by linarith)
        have hr1 : r < 1 := hr_lt.trans hp1
        have h1mr : 0 < 1 - r := sub_pos.mpr hr1
        have h1mp : 0 < 1 - p := sub_pos.mpr hp1
        set tₙ : ℝ := Real.log ((1 - r) / (1 - p))
        set Δₙ : ℝ := Real.log (1 / (1 - r))
        have hΔₙ_nn : 0 ≤ Δₙ := Real.log_nonneg ((one_le_div h1mr).mpr (by linarith))
        have htsum : Δₙ + tₙ = t₀ := by
          dsimp [Δₙ, tₙ, t₀]
          rw [← Real.log_mul (by positivity) (by positivity), sub_zero]
          congr 1; field_simp [h1mr.ne', h1mp.ne']
        have hc1 := mos_reverse_hypercontractivity_nonzero (Fintype.card ι) rfl hμ hμ_sum
          hr_lt hp1 hr_pos.ne' hqp_lt.ne' hf
        have htₙ_nn : 0 ≤ tₙ := Real.log_nonneg ((one_le_div h1mp).mpr (by linarith))
        have hc2 := prodMarkovPowerNorm_prodMarkovOp_le hμ hμ_sum hr1 hΔₙ_nn
          (prodMarkovOp_pos hμ hμ_sum htₙ_nn hf)
        rw [← prodMarkovOp_add_time hμ_sum, htsum] at hc2
        exact hc1.trans hc2
      · by_cases hp0 : p = 0
        · subst p
          have htend_r : Tendsto (fun n : ℕ ↦ q / (n + 2 : ℝ)) atTop (𝓝[≠] 0) := by
            refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦
              div_ne_zero hq0 (by positivity)⟩
            simpa using tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          have hlim := (tendsto_prodMarkovPowerNorm_zero hμ hμ_sum hf).comp htend_r
          refine le_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
          set r : ℝ := q / (n + 2 : ℝ)
          have hr_neg : r < 0 := div_neg_of_neg_of_pos hqp_lt (by positivity)
          have hr1 : r < 1 := hr_neg.trans zero_lt_one
          have hqr : q < r := (lt_div_iff₀ (by positivity : (0 : ℝ) < n + 2)).mpr (by nlinarith)
          have h1mr : 0 < 1 - r := sub_pos.mpr hr1
          have h1mq : 0 < 1 - q := sub_pos.mpr (hqp_lt.trans zero_lt_one)
          set tₙ : ℝ := Real.log ((1 - q) / (1 - r))
          set Δₙ : ℝ := Real.log (1 - r)
          have hΔₙ_nn : 0 ≤ Δₙ := Real.log_nonneg (by linarith)
          have htsum : Δₙ + tₙ = t₀ := by
            dsimp [Δₙ, tₙ, t₀]
            rw [← Real.log_mul h1mr.ne' (by positivity), sub_zero]
            congr 1; field_simp [h1mr.ne', h1mq.ne']
          have hc1 := mos_reverse_hypercontractivity_nonzero (Fintype.card ι) rfl hμ hμ_sum
            hqr hr1 hq0 hr_neg.ne hf
          have htₙ_nn : 0 ≤ tₙ := Real.log_nonneg ((one_le_div h1mr).mpr (by linarith))
          have hc2 := prodMarkovPowerNorm_prodMarkovOp_le hμ hμ_sum
            (hqp_lt.trans zero_lt_one) hΔₙ_nn (prodMarkovOp_pos hμ hμ_sum htₙ_nn hf)
          rw [← prodMarkovOp_add_time hμ_sum, htsum] at hc2
          exact hc1.trans hc2
        · exact mos_reverse_hypercontractivity_nonzero (Fintype.card ι) rfl hμ hμ_sum
            hqp_lt hp1 hq0 hp0 hf
  have hsplit : t = (t - t₀) + t₀ := by ring
  rw [hsplit, prodMarkovOp_add_time hμ_sum]
  exact hbase.trans (prodMarkovPowerNorm_prodMarkovOp_le hμ hμ_sum
    (hqp.trans_lt hp1) (sub_nonneg.mpr ht) (prodMarkovOp_pos hμ hμ_sum ht₀_nn hf))

end SingleSiteReverseHC

end BooleanFunction

