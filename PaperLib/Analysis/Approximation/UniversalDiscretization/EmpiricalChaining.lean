module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Maurey Covering Numbers, Rademacher Chaining, and $L_q$-Symmetrization

Finite-dimensional empirical-process foundations for random $L_p$-universal sampling
discretization ($1 \le p \le 2$): elementary analytic inequalities, Maurey's empirical method for
$\ell_\infty^m$ covering numbers of $\ell_1$-hulls, finite Rademacher $L_q$-maximal and
multi-scale chaining inequalities, and Giné–Zinn $L_q$-symmetrization on finite product
probability spaces.

## Main results

* `PaperLib.Analysis.Approximation.UniversalDiscretization.cosh_le_exp_sq_div_two`: hyperbolic
  cosine sub-Gaussian bound $(e^x + e^{-x}) / 2 \le e^{x^2 / 2}$.
* `PaperLib.Analysis.Approximation.UniversalDiscretization.rpow_le_pow_mul_exp`:
  moment-to-exponential bound $x^q \le q^q e^x$.
* `PaperLib.Analysis.Approximation.UniversalDiscretization.abs_rpow_sub_rpow_sq_le`:
  difference-of-powers variance bound $||a|^p - |b|^p|^2 \le p^2 (|a|^p + |b|^p) |a - b|^p$ for
  $1 \le p \le 2$.
* `PaperLib.Analysis.Approximation.UniversalDiscretization.maurey_linf_covering`: Maurey's
  empirical covering bound in $\ell_\infty^m$ for $\ell_1$-balls of uniformly bounded vectors.
* `PaperLib.Analysis.Approximation.UniversalDiscretization.net_subset_of_ambient_net`: internal
  net projection from an ambient $(t/2)$-net to an internal $t$-net.
* `PaperLib.Analysis.Approximation.UniversalDiscretization.rademacher_mgf_le`: Rademacher moment
  generating function bound on $\{\mathrm{false}, \mathrm{true}\}^m$.
* `PaperLib.Analysis.Approximation.UniversalDiscretization.rademacherAvg_add_lq_le`,
  `PaperLib.Analysis.Approximation.UniversalDiscretization.rademacherAvg_sum_lq_le`: Minkowski
  inequality for finite Rademacher $L_q$-norms.
* `PaperLib.Analysis.Approximation.UniversalDiscretization.rademacher_max_lq_le`: finite
  Rademacher $L_q$-maximal inequality.
* `PaperLib.Analysis.Approximation.UniversalDiscretization.rademacher_chaining_lq`: multi-scale
  Rademacher $L_q$-chaining inequality.
* `PaperLib.Analysis.Approximation.UniversalDiscretization.gine_zinn_lq_symmetrization`:
  Giné–Zinn $L_q$-symmetrization on `Measure.pi`.

## References

* R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data Science*,
  Cambridge University Press, 2018 (DOI: `10.1017/9781108231596`).
* M. Ledoux and M. Talagrand, *Probability in Banach Spaces*, Springer, Berlin, 1991
  (DOI: `10.1007/978-3-642-20212-4`).
* F. Dai and V. Temlyakov, *Random points are good for universal discretization*,
  J. Math. Anal. Appl. **529** (2024), no. 1, 127570 (DOI: `10.1016/j.jmaa.2023.127570`).
-/

public section

noncomputable section

namespace PaperLib.Analysis.Approximation.UniversalDiscretization

open MeasureTheory

/-! ### 1. Elementary analytic inequalities -/

/-- Hyperbolic cosine sub-Gaussian bound: `(e^x + e^(-x)) / 2 ≤ e^(x^2 / 2)`. -/
theorem cosh_le_exp_sq_div_two (x : ℝ) :
    (Real.exp x + Real.exp (-x)) / 2 ≤ Real.exp (x ^ 2 / 2) := by
  suffices hnonneg : ∀ y : ℝ, 0 ≤ y → (Real.exp y + Real.exp (-y)) / 2 ≤ Real.exp (y ^ 2 / 2) by
    rcases le_total 0 x with hx | hx
    · exact hnonneg x hx
    · have := hnonneg (-x) (neg_nonneg.mpr hx)
      simpa [add_comm, neg_sq] using this
  intro y hy
  let g : ℝ → ℝ := fun t ↦ (Real.exp t - Real.exp (-t)) - t * (Real.exp t + Real.exp (-t))
  have hexp_neg : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := fun t ↦ by
    have h := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    simpa [Function.comp_def] using h
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (-t * (Real.exp t - Real.exp (-t))) t := fun t ↦ by
    have h2 : HasDerivAt (fun s ↦ Real.exp s - Real.exp (-s)) (Real.exp t + Real.exp (-t)) t := by
      simpa [sub_neg_eq_add] using (Real.hasDerivAt_exp t).fun_sub (hexp_neg t)
    have h3 : HasDerivAt (fun s ↦ Real.exp s + Real.exp (-s)) (Real.exp t - Real.exp (-t)) t := by
      simpa [sub_eq_add_neg] using (Real.hasDerivAt_exp t).fun_add (hexp_neg t)
    have h4 := h2.fun_sub ((hasDerivAt_id t).fun_mul h3)
    exact h4.congr_deriv (by simp only [id_eq]; ring)
  have hg_anti : AntitoneOn g (Set.Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg_deriv t).hasDerivWithinAt)
      fun t ht ↦ by
        have ht0 : 0 ≤ t := (interior_subset ht : 0 ≤ t)
        have hexp : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
        nlinarith
  have hg_le : ∀ t : ℝ, 0 ≤ t →
      Real.exp t - Real.exp (-t) ≤ t * (Real.exp t + Real.exp (-t)) := by
    intro t ht
    have h0 : g t ≤ g 0 := hg_anti (by simp) ht ht
    simp only [g, neg_zero, sub_self, zero_mul] at h0
    linarith
  let f : ℝ → ℝ := fun t ↦ t ^ 2 / 2 - Real.log ((Real.exp t + Real.exp (-t)) / 2)
  have hf_deriv : ∀ t : ℝ,
      HasDerivAt f (t - (Real.exp t - Real.exp (-t)) / (Real.exp t + Real.exp (-t))) t := by
    intro t
    have hpos : 0 < (Real.exp t + Real.exp (-t)) / 2 := by positivity
    have h2 : HasDerivAt (fun s ↦ (Real.exp s + Real.exp (-s)) / 2)
        ((Real.exp t - Real.exp (-t)) / 2) t := by
      simpa [sub_eq_add_neg] using ((Real.hasDerivAt_exp t).fun_add (hexp_neg t)).div_const 2
    have hlog := h2.log hpos.ne'
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      simpa using ((hasDerivAt_pow 2 t).div_const 2)
    refine (hsq.fun_sub hlog).congr_deriv ?_
    have hsum_ne : Real.exp t + Real.exp (-t) ≠ 0 := by positivity
    field_simp [hsum_ne]
  have hf_mono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t _ ↦ (hf_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hf_deriv t).hasDerivWithinAt)
      fun t ht ↦ by
        have ht0 : 0 ≤ t := interior_subset ht
        have hsum_pos : 0 < Real.exp t + Real.exp (-t) := by positivity
        rw [sub_nonneg, div_le_iff₀ hsum_pos]
        exact hg_le t ht0
  have hfy : f 0 ≤ f y := hf_mono (by simp) hy hy
  have hf0 : f 0 = 0 := by norm_num [f]
  rw [hf0] at hfy
  have hlog_le : Real.log ((Real.exp y + Real.exp (-y)) / 2) ≤ y ^ 2 / 2 := by
    dsimp [f] at hfy; linarith
  have hpos : 0 < (Real.exp y + Real.exp (-y)) / 2 := by positivity
  calc
    (Real.exp y + Real.exp (-y)) / 2 = Real.exp (Real.log ((Real.exp y + Real.exp (-y)) / 2)) :=
      (Real.exp_log hpos).symm
    _ ≤ Real.exp (y ^ 2 / 2) := Real.exp_le_exp.mpr hlog_le

/-- Moment-to-exponential bound: `x ^ q ≤ q ^ q * exp x` for `q > 0` and `x ≥ 0`. -/
theorem rpow_le_pow_mul_exp {q x : ℝ} (hq : 0 < q) (hx : 0 ≤ x) :
    x ^ q ≤ q ^ q * Real.exp x := by
  have h1 : x / q ≤ Real.exp (x / q) := by linarith [Real.add_one_le_exp (x / q)]
  have h2 : (x / q) ^ q ≤ (Real.exp (x / q)) ^ q :=
    Real.rpow_le_rpow (div_nonneg hx hq.le) h1 hq.le
  rw [Real.div_rpow hx hq.le, ← Real.exp_mul, div_mul_cancel₀ x hq.ne'] at h2
  have hq_pos : 0 < q ^ q := Real.rpow_pos_of_pos hq q
  rwa [div_le_iff₀' hq_pos] at h2

/-- Difference-of-powers variance inequality for `1 ≤ p ≤ 2` and `a b : ℂ`. -/
theorem abs_rpow_sub_rpow_sq_le {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (a b : ℂ) :
    |‖a‖ ^ p - ‖b‖ ^ p| ^ 2 ≤ p ^ 2 * (‖a‖ ^ p + ‖b‖ ^ p) * ‖a - b‖ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  suffices hreal : ∀ x y : ℝ, 0 ≤ y → y ≤ x →
      (x ^ p - y ^ p) ^ 2 ≤ p ^ 2 * (x ^ p + y ^ p) * (x - y) ^ p by
    rcases le_total ‖b‖ ‖a‖ with hba | hab
    · have h1 := hreal ‖a‖ ‖b‖ (norm_nonneg b) hba
      have hdiff : ‖a‖ - ‖b‖ ≤ ‖a - b‖ := norm_sub_norm_le a b
      have hrp : (‖a‖ - ‖b‖) ^ p ≤ ‖a - b‖ ^ p :=
        Real.rpow_le_rpow (sub_nonneg.mpr hba) hdiff hp0.le
      rw [sq_abs]
      exact h1.trans (mul_le_mul_of_nonneg_left hrp (by positivity))
    · have h1 := hreal ‖b‖ ‖a‖ (norm_nonneg a) hab
      have hdiff : ‖b‖ - ‖a‖ ≤ ‖a - b‖ := by
        simpa [norm_sub_rev] using norm_sub_norm_le b a
      have hrp : (‖b‖ - ‖a‖) ^ p ≤ ‖a - b‖ ^ p :=
        Real.rpow_le_rpow (sub_nonneg.mpr hab) hdiff hp0.le
      have hsq : |‖a‖ ^ p - ‖b‖ ^ p| ^ 2 = (‖b‖ ^ p - ‖a‖ ^ p) ^ 2 := by
        rw [sq_abs]; ring
      rw [hsq, add_comm (‖a‖ ^ p) (‖b‖ ^ p)]
      exact h1.trans (mul_le_mul_of_nonneg_left hrp (by positivity))
  intro x y hy hyx
  rcases eq_or_lt_of_le (hy.trans hyx) with rfl | hx_pos
  · have hy0 : y = 0 := le_antisymm hyx hy
    subst hy0; simp [Real.zero_rpow hp0.ne']
  set t : ℝ := y / x
  have ht0 : 0 ≤ t := div_nonneg hy hx_pos.le
  have ht1 : t ≤ 1 := (div_le_one hx_pos).mpr hyx
  have h1t0 : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have h1t1 : 1 - t ≤ 1 := by linarith
  have hmvt : 1 - t ^ p ≤ p * (1 - t) := by
    let φ : ℝ → ℝ := fun s ↦ p * (1 - s) - (1 - s ^ p)
    have hφ_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ (-p + p * s ^ (p - 1)) s := fun s hs ↦ by
      have h1 : HasDerivAt (fun u ↦ p * (1 - u)) (-p) s := by
        simpa using ((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)).const_mul p
      have h2 : HasDerivAt (fun u ↦ 1 - u ^ p) (-(p * s ^ (p - 1))) s := by
        simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub
          (Real.hasDerivAt_rpow_const (p := p) (Or.inl hs.1.ne'))
      exact (h1.fun_sub h2).congr_deriv (by ring)
    have hφ_cont : ContinuousOn φ (Set.Icc 0 1) := by
      refine ContinuousOn.sub
        (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn
        (continuousOn_const.sub (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hp0.le))
    have hφ_anti : AntitoneOn φ (Set.Icc 0 1) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1) hφ_cont
        (fun s hs ↦ (hφ_deriv s (by simpa [interior_Icc] using hs)).hasDerivWithinAt)
        fun s hs ↦ by
          have hs' : s ∈ Set.Ioo (0 : ℝ) 1 := by simpa [interior_Icc] using hs
          have hsp : s ^ (p - 1) ≤ 1 := Real.rpow_le_one hs'.1.le hs'.2.le (sub_nonneg.mpr hp1)
          nlinarith
    have hle := hφ_anti ⟨ht0, ht1⟩ ⟨zero_le_one, le_rfl⟩ ht1
    simp only [φ, sub_self, mul_zero, Real.one_rpow] at hle
    linarith
  have htp_le : t ^ p ≤ 1 := Real.rpow_le_one ht0 ht1 hp0.le
  have hunit : (1 - t ^ p) ^ 2 ≤ p ^ 2 * (1 + t ^ p) * (1 - t) ^ p := by
    have hsq1 : (1 - t ^ p) ^ 2 ≤ (p * (1 - t)) ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr htp_le) hmvt 2
    have h1tp : (1 - t) ^ 2 ≤ (1 - t) ^ p := by
      simpa [Real.rpow_two] using
        Real.rpow_le_rpow_of_exponent_ge' h1t0 h1t1 hp0.le hp2
    have h1add : (1 : ℝ) ≤ 1 + t ^ p := le_add_of_nonneg_right (Real.rpow_nonneg ht0 p)
    calc
      (1 - t ^ p) ^ 2 ≤ p ^ 2 * (1 - t) ^ 2 := by simpa [mul_pow] using hsq1
      _ ≤ p ^ 2 * (1 - t) ^ p := mul_le_mul_of_nonneg_left h1tp (sq_nonneg p)
      _ = p ^ 2 * 1 * (1 - t) ^ p := by ring
      _ ≤ p ^ 2 * (1 + t ^ p) * (1 - t) ^ p := by gcongr
  have hxp_pos : 0 ≤ x ^ p := Real.rpow_nonneg hx_pos.le p
  have hscaled := mul_le_mul_of_nonneg_left hunit (sq_nonneg (x ^ p))
  have hy_eq : y = t * x := (div_mul_cancel₀ y hx_pos.ne').symm
  have hyp : y ^ p = t ^ p * x ^ p := by
    rw [hy_eq, Real.mul_rpow ht0 hx_pos.le]
  have hxyp : (x - y) ^ p = (1 - t) ^ p * x ^ p := by
    rw [show x - y = (1 - t) * x by rw [hy_eq]; ring, Real.mul_rpow h1t0 hx_pos.le]
  calc
    (x ^ p - y ^ p) ^ 2 = (x ^ p) ^ 2 * (1 - t ^ p) ^ 2 := by rw [hyp]; ring
    _ ≤ (x ^ p) ^ 2 * (p ^ 2 * (1 + t ^ p) * (1 - t) ^ p) := hscaled
    _ = p ^ 2 * (x ^ p + y ^ p) * (x - y) ^ p := by rw [hyp, hxyp]; ring

/-! ### 2. Maurey's empirical method in $\ell_\infty^m$ -/

/-- Discrete sub-Gaussian MGF bound for a centered random variable in `[-B, B]`. -/
private lemma discrete_mgf_le {α : Type*} [Fintype α] (p : α → ℝ) (y : α → ℝ) {B : ℝ}
    (hB : 0 < B) (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) (hmean : ∑ a, p a * y a = 0)
    (hbdd : ∀ a, |y a| ≤ B) (t : ℝ) :
    ∑ a, p a * Real.exp (t * y a) ≤ Real.exp (t ^ 2 * B ^ 2 / 2) := by
  have hpt : ∀ a, Real.exp (t * y a) ≤
      (B + y a) / (2 * B) * Real.exp (t * B) + (B - y a) / (2 * B) * Real.exp (-(t * B)) := by
    intro a
    have hya := abs_le.mp (hbdd a)
    have hα0 : 0 ≤ (B + y a) / (2 * B) := div_nonneg (by linarith) (by positivity)
    have hβ0 : 0 ≤ (B - y a) / (2 * B) := div_nonneg (by linarith) (by positivity)
    have hsum : (B + y a) / (2 * B) + (B - y a) / (2 * B) = 1 := by field_simp [hB.ne']; ring
    have hcomb : (B + y a) / (2 * B) * (t * B) + (B - y a) / (2 * B) * (-(t * B)) = t * y a := by
      field_simp [hB.ne']; ring
    have hconv := convexOn_exp.2 (Set.mem_univ (t * B)) (Set.mem_univ (-(t * B))) hα0 hβ0 hsum
    simp only [smul_eq_mul] at hconv
    rwa [hcomb] at hconv
  calc
    ∑ a, p a * Real.exp (t * y a)
      ≤ ∑ a, p a * ((B + y a) / (2 * B) * Real.exp (t * B) +
          (B - y a) / (2 * B) * Real.exp (-(t * B))) :=
        Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hpt a) (hp0 a)
    _ = ((Real.exp (t * B) + Real.exp (-(t * B))) / 2) * (∑ a, p a) +
        ((Real.exp (t * B) - Real.exp (-(t * B))) / (2 * B)) * (∑ a, p a * y a) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      field_simp [hB.ne']; ring
    _ = (Real.exp (t * B) + Real.exp (-(t * B))) / 2 := by
        rw [hp1, hmean, mul_one, mul_zero, add_zero]
    _ ≤ Real.exp ((t * B) ^ 2 / 2) := cosh_le_exp_sq_div_two (t * B)
    _ = Real.exp (t ^ 2 * B ^ 2 / 2) := by ring_nf

/-- Finite discrete Chernoff tail bound for i.i.d. sums of bounded centered variables. -/
private lemma discrete_iid_tail_le {α : Type*} [Fintype α] (p : α → ℝ) (y : α → ℝ)
    {B s : ℝ} {r : ℕ} (hr : 1 ≤ r) (hB : 0 < B) (hs : 0 < s)
    (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) (hmean : ∑ a, p a * y a = 0)
    (hbdd : ∀ a, |y a| ≤ B) :
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin r → α ↦ s < ∑ k : Fin r, y (ω k)),
        (∏ k : Fin r, p (ω k)) ≤
      Real.exp (-(s ^ 2 / (2 * (r : ℝ) * B ^ 2))) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  let t : ℝ := s / ((r : ℝ) * B ^ 2)
  have ht_pos : 0 < t := by positivity
  have hprod_nonneg : ∀ ω : Fin r → α, 0 ≤ ∏ k : Fin r, p (ω k) :=
    fun _ ↦ Finset.prod_nonneg fun k _ ↦ hp0 _
  have hmarkov : Real.exp (t * s) *
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin r → α ↦ s < ∑ k : Fin r, y (ω k)),
        (∏ k : Fin r, p (ω k)) ≤
      ∑ ω : Fin r → α, (∏ k : Fin r, p (ω k)) * Real.exp (t * ∑ k : Fin r, y (ω k)) := by
    rw [Finset.mul_sum]
    calc
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin r → α ↦ s < ∑ k : Fin r, y (ω k)),
          Real.exp (t * s) * ∏ k : Fin r, p (ω k)
        ≤ ∑ ω ∈ Finset.univ.filter (fun ω : Fin r → α ↦ s < ∑ k : Fin r, y (ω k)),
            (∏ k : Fin r, p (ω k)) * Real.exp (t * ∑ k : Fin r, y (ω k)) := by
          refine Finset.sum_le_sum fun ω hω ↦ ?_
          rw [mul_comm (Real.exp (t * s))]
          exact mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hω).2.le ht_pos.le))
            (hprod_nonneg ω)
      _ ≤ ∑ ω : Fin r → α, (∏ k : Fin r, p (ω k)) * Real.exp (t * ∑ k : Fin r, y (ω k)) :=
          Finset.sum_le_univ_sum_of_nonneg fun ω ↦ mul_nonneg (hprod_nonneg ω) (Real.exp_pos _).le
  have hmgf_prod :
      ∑ ω : Fin r → α, (∏ k : Fin r, p (ω k)) * Real.exp (t * ∑ k : Fin r, y (ω k)) ≤
        Real.exp ((r : ℝ) * (t ^ 2 * B ^ 2 / 2)) := by
    have hfac : ∑ ω : Fin r → α, (∏ k : Fin r, p (ω k)) * Real.exp (t * ∑ k : Fin r, y (ω k)) =
        ∏ _k : Fin r, (∑ a : α, p a * Real.exp (t * y a)) := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
    rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc
      (∑ a : α, p a * Real.exp (t * y a)) ^ r
        ≤ (Real.exp (t ^ 2 * B ^ 2 / 2)) ^ r :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun a _ ↦ mul_nonneg (hp0 a) (Real.exp_pos _).le)
            (discrete_mgf_le p y hB hp0 hp1 hmean hbdd t) r
      _ = Real.exp ((r : ℝ) * (t ^ 2 * B ^ 2 / 2)) := (Real.exp_natCast_mul r _).symm
  have hdiv : ∑ ω ∈ Finset.univ.filter (fun ω : Fin r → α ↦ s < ∑ k : Fin r, y (ω k)),
      (∏ k : Fin r, p (ω k)) ≤ Real.exp ((r : ℝ) * (t ^ 2 * B ^ 2 / 2) - t * s) := by
    rw [Real.exp_sub, le_div_iff₀' (Real.exp_pos _)]
    exact hmarkov.trans hmgf_prod
  refine hdiv.trans_eq (congrArg Real.exp ?_)
  dsimp [t]; field_simp [hr_pos.ne', hB.ne']; ring

private lemma sum_union_le_of_nonneg {β : Type*} [DecidableEq β]
    (s t : Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s ∪ t, f b ≤ ∑ b ∈ s, f b + ∑ b ∈ t, f b := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  linarith [Finset.sum_nonneg (s := s ∩ t) fun b _ ↦ hf b]

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le_of_nonneg _ _ f hf).trans (add_le_add_right ih _)

/-- **Maurey's empirical method in $\ell_\infty^m$**: for uniformly bounded vectors
`v : I → Fin m → ℂ` (`‖v i j‖ ≤ 1`), radius `R > 0`, accuracy `t > 0`, and `m ≥ 1`, there exists
a finite `t`-net `𝒩` of cardinality at most `(4 * |I| + 1) ^ r` with
`r = ⌊64 * R ^ 2 * log (8 * m) / t ^ 2⌋ + 1` covering all linear combinations `∑ i, a i * v i`
with `∑ i, ‖a i‖ ≤ R`. -/
theorem maurey_linf_covering {I : Type*} [Fintype I] {m : ℕ} (hm : 1 ≤ m)
    (v : I → Fin m → ℂ) (hv : ∀ i j, ‖v i j‖ ≤ 1)
    {R t : ℝ} (hR : 0 < R) (ht : 0 < t) :
    ∃ 𝒩 : Finset (Fin m → ℂ),
      𝒩.card ≤ (4 * Fintype.card I + 1) ^
        (Nat.floor (64 * R ^ 2 * Real.log (8 * (m : ℝ)) / t ^ 2) + 1) ∧
      ∀ a : I → ℂ, (∑ i, ‖a i‖) ≤ R →
        ∃ g ∈ 𝒩, ∀ j : Fin m, ‖(∑ i, a i * v i j) - g j‖ ≤ t := by
  classical
  let α := Option (I × Fin 4)
  let r : ℕ := Nat.floor (64 * R ^ 2 * Real.log (8 * (m : ℝ)) / t ^ 2) + 1
  have hr_pos : 0 < r := Nat.succ_pos _
  have hr_rpos : (0 : ℝ) < r := Nat.cast_pos.mpr hr_pos
  have hcard_α : Fintype.card α = 4 * Fintype.card I + 1 := by
    simp [α, Fintype.card_option, Fintype.card_prod, Fintype.card_fin, mul_comm]
  let atom : α → Fin m → ℂ := fun u j ↦
    match u with
    | none => 0
    | some (i, 0) => v i j
    | some (i, 1) => -v i j
    | some (i, 2) => Complex.I * v i j
    | some (i, 3) => -(Complex.I * v i j)
  have hatom_norm : ∀ u j, ‖atom u j‖ ≤ 1 := by
    intro u j
    rcases u with _ | ⟨i, k⟩
    · simp [atom]
    · fin_cases k <;> simp [atom, hv i j]
  let avg : (Fin r → α) → Fin m → ℂ := fun ω j ↦
    ((2 * R / (r : ℝ) : ℝ) : ℂ) * ∑ k : Fin r, atom (ω k) j
  let 𝒩 : Finset (Fin m → ℂ) := Finset.univ.image avg
  refine ⟨𝒩, ?_, ?_⟩
  · calc
      𝒩.card ≤ (Finset.univ : Finset (Fin r → α)).card := Finset.card_image_le
      _ = (Fintype.card α) ^ r := by simp [Fintype.card_fin]
      _ = (4 * Fintype.card I + 1) ^ r := by rw [hcard_α]
  · intro a ha
    let w : Fin m → ℂ := fun j ↦ ∑ i, a i * v i j
    let wt : α → ℝ := fun u ↦
      match u with
      | none => 1 - (∑ i, (|(a i).re| + |(a i).im|)) / (2 * R)
      | some (i, 0) => max 0 (a i).re / (2 * R)
      | some (i, 1) => max 0 (-(a i).re) / (2 * R)
      | some (i, 2) => max 0 (a i).im / (2 * R)
      | some (i, 3) => max 0 (-(a i).im) / (2 * R)
    have hre_im_abs : ∀ z : ℂ, |z.re| + |z.im| ≤ 2 * ‖z‖ := fun z ↦ by
      linarith [Complex.abs_re_le_norm z, Complex.abs_im_le_norm z]
    have hwt0 : ∀ u, 0 ≤ wt u := by
      intro u
      rcases u with _ | ⟨i, k⟩
      · dsimp [wt]
        rw [sub_nonneg, div_le_one (by positivity)]
        calc
          ∑ i, (|(a i).re| + |(a i).im|) ≤ ∑ i, 2 * ‖a i‖ :=
            Finset.sum_le_sum fun i _ ↦ hre_im_abs (a i)
          _ = 2 * ∑ i, ‖a i‖ := (Finset.mul_sum _ _ _).symm
          _ ≤ 2 * R := by linarith
      · fin_cases k <;> exact div_nonneg (le_max_left _ _) (by positivity)
    have hmax_add : ∀ x : ℝ, max 0 x + max 0 (-x) = |x| := fun x ↦ by
      rcases le_total 0 x with hx | hx
      · rw [max_eq_right hx, max_eq_left (by linarith), abs_of_nonneg hx, add_zero]
      · rw [max_eq_left hx, max_eq_right (by linarith), abs_of_nonpos hx, zero_add]
    have hmax_sub : ∀ x : ℝ, max 0 x - max 0 (-x) = x := fun x ↦ by
      rcases le_total 0 x with hx | hx
      · rw [max_eq_right hx, max_eq_left (by linarith), sub_zero]
      · rw [max_eq_left hx, max_eq_right (by linarith), zero_sub, neg_neg]
    have hwt1 : ∑ u : α, wt u = 1 := by
      rw [Fintype.sum_option, Fintype.sum_prod_type]
      have hinner : ∀ i : I,
          ∑ k : Fin 4, wt (some (i, k)) = (|(a i).re| + |(a i).im|) / (2 * R) := by
        intro i
        rw [Fin.sum_univ_four]
        dsimp [wt]
        have h1 := hmax_add (a i).re
        have h2 := hmax_add (a i).im
        field_simp [hR.ne']
        linarith
      simp_rw [hinner, ← Finset.sum_div]
      dsimp [wt]; ring
    have hmean_c : ∀ j : Fin m, ∑ u : α, (wt u : ℂ) * atom u j = ((2 * R : ℝ) : ℂ)⁻¹ * w j := by
      intro j
      rw [Fintype.sum_option, Fintype.sum_prod_type]
      have hnone : (wt none : ℂ) * atom none j = 0 := by simp [atom]
      rw [hnone, zero_add]
      have hinner : ∀ i : I, ∑ k : Fin 4, (wt (some (i, k)) : ℂ) * atom (some (i, k)) j =
          ((2 * R : ℝ) : ℂ)⁻¹ * (a i * v i j) := by
        intro i
        rw [Fin.sum_univ_four]
        dsimp [wt, atom]
        have hre : ((max 0 (a i).re / (2 * R) : ℝ) : ℂ) -
            ((max 0 (-(a i).re) / (2 * R) : ℝ) : ℂ) = (((a i).re / (2 * R) : ℝ) : ℂ) := by
          norm_cast; rw [← sub_div, hmax_sub]
        have him : ((max 0 (a i).im / (2 * R) : ℝ) : ℂ) -
            ((max 0 (-(a i).im) / (2 * R) : ℝ) : ℂ) = (((a i).im / (2 * R) : ℝ) : ℂ) := by
          norm_cast; rw [← sub_div, hmax_sub]
        have hdecomp : a i = ((a i).re : ℂ) + ((a i).im : ℂ) * Complex.I :=
          (Complex.re_add_im (a i)).symm
        calc
          ((max 0 (a i).re / (2 * R) : ℝ) : ℂ) * v i j +
              ((max 0 (-(a i).re) / (2 * R) : ℝ) : ℂ) * (-v i j) +
              ((max 0 (a i).im / (2 * R) : ℝ) : ℂ) * (Complex.I * v i j) +
              ((max 0 (-(a i).im) / (2 * R) : ℝ) : ℂ) * (-(Complex.I * v i j))
            = (((max 0 (a i).re / (2 * R) : ℝ) : ℂ) -
                ((max 0 (-(a i).re) / (2 * R) : ℝ) : ℂ)) * v i j +
              (((max 0 (a i).im / (2 * R) : ℝ) : ℂ) -
                ((max 0 (-(a i).im) / (2 * R) : ℝ) : ℂ)) * (Complex.I * v i j) := by ring
          _ = (((a i).re / (2 * R) : ℝ) : ℂ) * v i j +
              (((a i).im / (2 * R) : ℝ) : ℂ) * (Complex.I * v i j) := by rw [hre, him]
          _ = ((2 * R : ℝ) : ℂ)⁻¹ * ((((a i).re : ℂ) + ((a i).im : ℂ) * Complex.I) * v i j) := by
              push_cast [div_eq_mul_inv]; ring
          _ = ((2 * R : ℝ) : ℂ)⁻¹ * (a i * v i j) := by rw [← hdecomp]
      simp_rw [hinner, ← Finset.mul_sum]; rfl
    have hmean_norm : ∀ j : Fin m, ‖((2 * R : ℝ) : ℂ)⁻¹ * w j‖ ≤ 1 := by
      intro j
      rw [← hmean_c j]
      calc
        ‖∑ u : α, (wt u : ℂ) * atom u j‖ ≤ ∑ u : α, ‖(wt u : ℂ) * atom u j‖ := norm_sum_le _ _
        _ ≤ ∑ u : α, wt u := by
          refine Finset.sum_le_sum fun u _ ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hwt0 u)]
          exact mul_le_of_le_one_right (hwt0 u) (hatom_norm u j)
        _ = 1 := hwt1
    let μc : Fin m → ℂ := fun j ↦ ((2 * R : ℝ) : ℂ)⁻¹ * w j
    let s : ℝ := (r : ℝ) * (t / (2 * R)) / Real.sqrt 2
    have hs_pos : 0 < s := by positivity
    let P : (Fin r → α) → ℝ := fun ω ↦ ∏ k : Fin r, wt (ω k)
    have hP0 : ∀ ω, 0 ≤ P ω := fun ω ↦ Finset.prod_nonneg fun k _ ↦ hwt0 _
    have hP_sum : ∑ ω : Fin r → α, P ω = 1 := by
      have h := (Fintype.prod_sum (fun (_ : Fin r) (u : α) ↦ wt u)).symm
      simpa [P, hwt1] using h
    let badReP : Fin m → Finset (Fin r → α) := fun j ↦
      Finset.univ.filter fun ω ↦ s < ∑ k : Fin r, (atom (ω k) j - μc j).re
    let badReN : Fin m → Finset (Fin r → α) := fun j ↦
      Finset.univ.filter fun ω ↦ s < ∑ k : Fin r, -(atom (ω k) j - μc j).re
    let badImP : Fin m → Finset (Fin r → α) := fun j ↦
      Finset.univ.filter fun ω ↦ s < ∑ k : Fin r, (atom (ω k) j - μc j).im
    let badImN : Fin m → Finset (Fin r → α) := fun j ↦
      Finset.univ.filter fun ω ↦ s < ∑ k : Fin r, -(atom (ω k) j - μc j).im
    let badAll : Finset (Fin r → α) :=
      Finset.univ.biUnion fun j : Fin m ↦ badReP j ∪ badReN j ∪ badImP j ∪ badImN j
    have htail_one : ∀ (j : Fin m) (y : α → ℝ),
        (∑ u, wt u * y u = 0) → (∀ u, |y u| ≤ 2) →
        ∑ ω ∈ Finset.univ.filter (fun ω : Fin r → α ↦ s < ∑ k : Fin r, y (ω k)), P ω ≤
          Real.exp (-((r : ℝ) * t ^ 2 / (64 * R ^ 2))) := by
      intro j y hy_mean hy_bdd
      have h := discrete_iid_tail_le wt y hr_pos (by norm_num : (0 : ℝ) < 2) hs_pos hwt0 hwt1
        hy_mean hy_bdd
      refine h.trans_eq (congrArg Real.exp ?_)
      dsimp [s]
      have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      rw [div_pow, hsq2]
      field_simp [hr_rpos.ne', hR.ne']
      ring
    have hre_mean : ∀ j : Fin m, ∑ u, wt u * (atom u j - μc j).re = 0 := fun j ↦ by
      have h := congrArg Complex.re (hmean_c j)
      change (∑ u : α, (wt u : ℂ) * atom u j).re = (μc j).re at h
      simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero] at h
      simp only [Complex.sub_re, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hwt1, one_mul]
      linarith
    have him_mean : ∀ j : Fin m, ∑ u, wt u * (atom u j - μc j).im = 0 := fun j ↦ by
      have h := congrArg Complex.im (hmean_c j)
      change (∑ u : α, (wt u : ℂ) * atom u j).im = (μc j).im at h
      simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero] at h
      simp only [Complex.sub_im, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hwt1, one_mul]
      linarith
    have hre_bdd : ∀ j u, |(atom u j - μc j).re| ≤ 2 := fun j u ↦
      (Complex.abs_re_le_norm _).trans
        ((norm_sub_le _ _).trans (by linarith [hatom_norm u j, hmean_norm j]))
    have him_bdd : ∀ j u, |(atom u j - μc j).im| ≤ 2 := fun j u ↦
      (Complex.abs_im_le_norm _).trans
        ((norm_sub_le _ _).trans (by linarith [hatom_norm u j, hmean_norm j]))
    have hbad_sum : ∑ ω ∈ badAll, P ω < 1 := by
      have hle1 : ∑ ω ∈ badAll, P ω ≤
          ∑ j : Fin m, (∑ ω ∈ badReP j, P ω + ∑ ω ∈ badReN j, P ω +
            ∑ ω ∈ badImP j, P ω + ∑ ω ∈ badImN j, P ω) := by
        refine (sum_biUnion_le_of_nonneg Finset.univ _ P hP0).trans ?_
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have h1 := sum_union_le_of_nonneg (badReP j ∪ badReN j ∪ badImP j) (badImN j) P hP0
        have h2 := sum_union_le_of_nonneg (badReP j ∪ badReN j) (badImP j) P hP0
        have h3 := sum_union_le_of_nonneg (badReP j) (badReN j) P hP0
        linarith
      have hle2 : ∑ j : Fin m, (∑ ω ∈ badReP j, P ω + ∑ ω ∈ badReN j, P ω +
          ∑ ω ∈ badImP j, P ω + ∑ ω ∈ badImN j, P ω) ≤
          4 * (m : ℝ) * Real.exp (-((r : ℝ) * t ^ 2 / (64 * R ^ 2))) := by
        calc
          _ ≤ ∑ _j : Fin m, (4 * Real.exp (-((r : ℝ) * t ^ 2 / (64 * R ^ 2)))) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have h1 := htail_one j (fun u ↦ (atom u j - μc j).re) (hre_mean j) (hre_bdd j)
            have h2 := htail_one j (fun u ↦ -(atom u j - μc j).re)
              (by simp only [mul_neg, Finset.sum_neg_distrib, hre_mean j, neg_zero])
              (fun u ↦ by simpa only [abs_neg] using hre_bdd j u)
            have h3 := htail_one j (fun u ↦ (atom u j - μc j).im) (him_mean j) (him_bdd j)
            have h4 := htail_one j (fun u ↦ -(atom u j - μc j).im)
              (by simp only [mul_neg, Finset.sum_neg_distrib, him_mean j, neg_zero])
              (fun u ↦ by simpa only [abs_neg] using him_bdd j u)
            linarith
          _ = 4 * (m : ℝ) * Real.exp (-((r : ℝ) * t ^ 2 / (64 * R ^ 2))) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
      have hm_rpos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      have hlog_lt : Real.log (4 * (m : ℝ)) < Real.log (8 * (m : ℝ)) :=
        Real.log_lt_log (by positivity) (by linarith)
      have hr_gt : 64 * R ^ 2 * Real.log (8 * (m : ℝ)) / t ^ 2 < (r : ℝ) := by
        dsimp [r]; push_cast; exact Nat.lt_floor_add_one _
      have hexp_lt : Real.log (4 * (m : ℝ)) < (r : ℝ) * t ^ 2 / (64 * R ^ 2) := by
        refine hlog_lt.trans ?_
        rw [lt_div_iff₀ (by positivity)]
        have hmul := mul_lt_mul_of_pos_right hr_gt (sq_pos_of_pos ht)
        rw [div_mul_cancel₀ _ (sq_pos_of_pos ht).ne'] at hmul
        linarith
      have hbound_lt : 4 * (m : ℝ) * Real.exp (-((r : ℝ) * t ^ 2 / (64 * R ^ 2))) < 1 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
        calc
          4 * (m : ℝ) = Real.exp (Real.log (4 * (m : ℝ))) := (Real.exp_log (by positivity)).symm
          _ < Real.exp ((r : ℝ) * t ^ 2 / (64 * R ^ 2)) := Real.exp_lt_exp.mpr hexp_lt
      exact (hle1.trans hle2).trans_lt hbound_lt
    have hexists_good : ∃ ω : Fin r → α, ω ∉ badAll := by
      by_contra hall
      push Not at hall
      have h1 : (1 : ℝ) ≤ ∑ ω ∈ badAll, P ω := by
        rw [← hP_sum]
        exact Finset.sum_le_sum_of_subset_of_nonneg (fun ω _ ↦ hall ω) fun ω _ _ ↦ hP0 ω
      linarith
    rcases hexists_good with ⟨ω, hω⟩
    refine ⟨avg ω, Finset.mem_image_of_mem avg (Finset.mem_univ ω), fun j ↦ ?_⟩
    have hnot : ω ∉ badReP j ∧ ω ∉ badReN j ∧ ω ∉ badImP j ∧ ω ∉ badImN j := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hm' <;> apply hω <;>
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, by simp [hm']⟩
    have hre_abs : |∑ k : Fin r, (atom (ω k) j - μc j).re| ≤ s := by
      rw [abs_le]
      have h1 : ∑ k : Fin r, (atom (ω k) j - μc j).re ≤ s := not_lt.mp fun hlt ↦
        hnot.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      have h2 : ∑ k : Fin r, -(atom (ω k) j - μc j).re ≤ s := not_lt.mp fun hlt ↦
        hnot.2.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      rw [Finset.sum_neg_distrib] at h2
      exact ⟨by linarith, h1⟩
    have him_abs : |∑ k : Fin r, (atom (ω k) j - μc j).im| ≤ s := by
      rw [abs_le]
      have h1 : ∑ k : Fin r, (atom (ω k) j - μc j).im ≤ s := not_lt.mp fun hlt ↦
        hnot.2.2.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      have h2 : ∑ k : Fin r, -(atom (ω k) j - μc j).im ≤ s := not_lt.mp fun hlt ↦
        hnot.2.2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      rw [Finset.sum_neg_distrib] at h2
      exact ⟨by linarith, h1⟩
    have hdiff_eq : w j - avg ω j =
        -((2 * R / (r : ℝ) : ℝ) : ℂ) * ∑ k : Fin r, (atom (ω k) j - μc j) := by
      simp only [avg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, μc]
      have hR_c : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
      have hr_c : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr_pos.ne'
      push_cast; field_simp [hR_c, hr_c]; ring
    rw [hdiff_eq, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * R / (r : ℝ))]
    have hsum_norm : ‖∑ k : Fin r, (atom (ω k) j - μc j)‖ ≤ Real.sqrt 2 * s := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      have hre_s : (∑ k : Fin r, (atom (ω k) j - μc j)).re ^ 2 ≤ s ^ 2 := by
        rw [Complex.re_sum]
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hre_abs 2
      have him_s : (∑ k : Fin r, (atom (ω k) j - μc j)).im ^ 2 ≤ s ^ 2 := by
        rw [Complex.im_sum]
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) him_abs 2
      calc
        Real.sqrt ((∑ k : Fin r, (atom (ω k) j - μc j)).re ^ 2 +
            (∑ k : Fin r, (atom (ω k) j - μc j)).im ^ 2)
          ≤ Real.sqrt (2 * s ^ 2) := Real.sqrt_le_sqrt (by linarith)
        _ = Real.sqrt 2 * s := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hs_pos.le]
    calc
      (2 * R / (r : ℝ)) * ‖∑ k : Fin r, (atom (ω k) j - μc j)‖
        ≤ (2 * R / (r : ℝ)) * (Real.sqrt 2 * s) :=
          mul_le_mul_of_nonneg_left hsum_norm (by positivity)
      _ = t := by
        dsimp [s]
        have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        field_simp [hr_rpos.ne', hR.ne', hsq2_ne]

/-- Internal net projection: an ambient `(t / 2)`-net in `ℓ_∞^m` covering a finite set `F`
produces an internal `t`-net `𝒩' ⊆ F` with `𝒩'.card ≤ 𝒩.card`. -/
theorem net_subset_of_ambient_net {α : Type*} {m : ℕ} (F : Finset α) (eval : α → Fin m → ℂ)
    (𝒩 : Finset (Fin m → ℂ)) {t : ℝ}
    (hcov : ∀ f ∈ F, ∃ y ∈ 𝒩, ∀ j : Fin m, ‖eval f j - y j‖ ≤ t / 2) :
    ∃ 𝒩' : Finset α, 𝒩' ⊆ F ∧ 𝒩'.card ≤ 𝒩.card ∧
      ∀ f ∈ F, ∃ g ∈ 𝒩', ∀ j : Fin m, ‖eval f j - eval g j‖ ≤ t := by
  classical
  let hit : Finset (Fin m → ℂ) :=
    𝒩.filter fun y ↦ ∃ f ∈ F, ∀ j : Fin m, ‖eval f j - y j‖ ≤ t / 2
  let pick : (Fin m → ℂ) → Option α := fun y ↦
    if h : ∃ f ∈ F, ∀ j : Fin m, ‖eval f j - y j‖ ≤ t / 2 then some h.choose else none
  let 𝒩' : Finset α := hit.biUnion fun y ↦ (pick y).toFinset
  refine ⟨𝒩', ?_, ?_, ?_⟩
  · intro g hg
    rcases Finset.mem_biUnion.mp hg with ⟨y, hy, hgy⟩
    have hex : ∃ f ∈ F, ∀ j : Fin m, ‖eval f j - y j‖ ≤ t / 2 := (Finset.mem_filter.mp hy).2
    simp only [pick, hex, ↓reduceDIte, Option.toFinset_some, Finset.mem_singleton] at hgy
    rw [hgy]; exact hex.choose_spec.1
  · calc
      𝒩'.card ≤ ∑ y ∈ hit, ((pick y).toFinset).card := Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ hit, 1 := Finset.sum_le_sum fun y _ ↦ by
        cases h : pick y <;> simp
      _ = hit.card := by simp
      _ ≤ 𝒩.card := Finset.card_filter_le _ _
  · intro f hf
    rcases hcov f hf with ⟨y, hy𝒩, hyf⟩
    have hex : ∃ f' ∈ F, ∀ j : Fin m, ‖eval f' j - y j‖ ≤ t / 2 := ⟨f, hf, hyf⟩
    have hy_hit : y ∈ hit := Finset.mem_filter.mpr ⟨hy𝒩, hex⟩
    refine ⟨hex.choose, Finset.mem_biUnion.mpr ⟨y, hy_hit, ?_⟩, fun j ↦ ?_⟩
    · simp [pick, hex]
    · have hchoose := hex.choose_spec.2 j
      calc
        ‖eval f j - eval hex.choose j‖ = ‖(eval f j - y j) - (eval hex.choose j - y j)‖ := by
          ring_nf
        _ ≤ ‖eval f j - y j‖ + ‖eval hex.choose j - y j‖ := norm_sub_le _ _
        _ ≤ t / 2 + t / 2 := add_le_add (hyf j) hchoose
        _ = t := add_halves t

/-! ### 3. Finite Rademacher $L_q$-maximal and chaining inequalities -/

/-- Rademacher sign `±1` associated with a Boolean coordinate. -/
@[expose] def rademacherSign (b : Bool) : ℝ := if b then 1 else -1

/-- Uniform average over the discrete Rademacher hypercube `Fin m → Bool`. -/
@[expose] def rademacherAvg {m : ℕ} (F : (Fin m → Bool) → ℝ) : ℝ :=
  (2 ^ m : ℝ)⁻¹ * ∑ ε : Fin m → Bool, F ε

lemma rademacherAvg_nonneg {m : ℕ} {F : (Fin m → Bool) → ℝ} (hF : ∀ ε, 0 ≤ F ε) :
    0 ≤ rademacherAvg F :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun ε _ ↦ hF ε)

lemma rademacherAvg_mono {m : ℕ} {F G : (Fin m → Bool) → ℝ} (h : ∀ ε, F ε ≤ G ε) :
    rademacherAvg F ≤ rademacherAvg G :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ε _ ↦ h ε) (by positivity)

lemma rademacherAvg_const {m : ℕ} (c : ℝ) : rademacherAvg (m := m) (fun _ ↦ c) = c := by
  simp only [rademacherAvg, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [inv_mul_cancel_left₀ (by positivity : (2 : ℝ) ^ m ≠ 0)]

lemma rademacherAvg_const_mul {m : ℕ} (c : ℝ) (F : (Fin m → Bool) → ℝ) :
    rademacherAvg (fun ε ↦ c * F ε) = c * rademacherAvg F := by
  simp only [rademacherAvg, ← Finset.mul_sum]; ring

lemma rademacherAvg_add {m : ℕ} (F G : (Fin m → Bool) → ℝ) :
    rademacherAvg (fun ε ↦ F ε + G ε) = rademacherAvg F + rademacherAvg G := by
  simp only [rademacherAvg, Finset.sum_add_distrib, mul_add]

/-- Finite Rademacher moment generating function bound. -/
theorem rademacher_mgf_le {m : ℕ} (a : Fin m → ℝ) (t : ℝ) :
    rademacherAvg (fun ε ↦ Real.exp (t * ∑ j : Fin m, rademacherSign (ε j) * a j)) ≤
      Real.exp (t ^ 2 * (∑ j : Fin m, a j ^ 2) / 2) := by
  have hfac : rademacherAvg (fun ε ↦ Real.exp (t * ∑ j : Fin m, rademacherSign (ε j) * a j)) =
      ∏ j : Fin m, ((Real.exp (t * a j) + Real.exp (-(t * a j))) / 2) := by
    simp only [rademacherAvg]
    have hprod :
        ∏ j : Fin m, (∑ b : Bool, (2 : ℝ)⁻¹ * Real.exp (t * (rademacherSign b * a j))) =
        (2 ^ m : ℝ)⁻¹ *
          ∑ ε : Fin m → Bool, Real.exp (t * ∑ j : Fin m, rademacherSign (ε j) * a j) := by
      rw [Fintype.prod_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ε _ ↦ ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        inv_pow, Finset.mul_sum, Real.exp_sum]
    rw [← hprod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [rademacherSign]; ring
  rw [hfac]
  calc
    ∏ j : Fin m, ((Real.exp (t * a j) + Real.exp (-(t * a j))) / 2)
      ≤ ∏ j : Fin m, Real.exp ((t * a j) ^ 2 / 2) := by
        gcongr with j _
        exact cosh_le_exp_sq_div_two (t * a j)
    _ = Real.exp (∑ j : Fin m, (t * a j) ^ 2 / 2) := (Real.exp_sum _ _).symm
    _ = Real.exp (t ^ 2 * (∑ j : Fin m, a j ^ 2) / 2) := by
      congr 1; simp_rw [mul_pow, ← Finset.sum_div, ← Finset.mul_sum]

/-- Binary Minkowski inequality for finite Rademacher $L_q$-norms (`1 ≤ q`). -/
theorem rademacherAvg_add_lq_le {m : ℕ} {q : ℝ} (hq : 1 ≤ q)
    {f g : (Fin m → Bool) → ℝ} (hf : ∀ ε, 0 ≤ f ε) (hg : ∀ ε, 0 ≤ g ε) :
    (rademacherAvg (fun ε ↦ (f ε + g ε) ^ q)) ^ (1 / q) ≤
      (rademacherAvg (fun ε ↦ (f ε) ^ q)) ^ (1 / q) +
      (rademacherAvg (fun ε ↦ (g ε) ^ q)) ^ (1 / q) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  set A : ℝ := (rademacherAvg (fun ε ↦ (f ε) ^ q)) ^ (1 / q)
  set B : ℝ := (rademacherAvg (fun ε ↦ (g ε) ^ q)) ^ (1 / q)
  have hA0 : 0 ≤ A := Real.rpow_nonneg (rademacherAvg_nonneg fun ε ↦ Real.rpow_nonneg (hf ε) q) _
  have hB0 : 0 ≤ B := Real.rpow_nonneg (rademacherAvg_nonneg fun ε ↦ Real.rpow_nonneg (hg ε) q) _
  have hzero : ∀ h : (Fin m → Bool) → ℝ, (∀ ε, 0 ≤ h ε) →
      (rademacherAvg (fun ε ↦ (h ε) ^ q)) ^ (1 / q) = 0 → ∀ ε, h ε = 0 := by
    intro h hh h0 ε
    have havg0 : rademacherAvg (fun ε' ↦ (h ε') ^ q) = 0 := by
      have := congrArg (fun x : ℝ ↦ x ^ q) h0
      rw [← Real.rpow_mul (rademacherAvg_nonneg fun ε' ↦ Real.rpow_nonneg (hh ε') q),
        one_div_mul_cancel hq0.ne', Real.rpow_one, Real.zero_rpow hq0.ne'] at this
      exact this
    have hsum0 : ∑ ε' : Fin m → Bool, (h ε') ^ q = 0 := by
      have hpos : (0 : ℝ) < (2 ^ m : ℝ)⁻¹ := by positivity
      dsimp [rademacherAvg] at havg0
      exact (mul_eq_zero.mp havg0).resolve_left hpos.ne'
    have hterm0 : (h ε) ^ q = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun ε' _ ↦ Real.rpow_nonneg (hh ε') q).mp hsum0 ε
        (Finset.mem_univ ε)
    by_contra hne
    exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (hh ε) (Ne.symm hne)) q).ne' hterm0
  rcases eq_or_lt_of_le hA0 with hA_eq | hA_pos
  · have hf0 := hzero f hf hA_eq.symm
    simp only [hf0, zero_add, ← hA_eq]; rfl
  rcases eq_or_lt_of_le hB0 with hB_eq | hB_pos
  · have hg0 := hzero g hg hB_eq.symm
    simp only [hg0, add_zero, ← hB_eq]; rfl
  have hAB_pos : 0 < A + B := add_pos hA_pos hB_pos
  have hAq : rademacherAvg (fun ε ↦ (f ε) ^ q) = A ^ q := by
    dsimp [A]
    rw [← Real.rpow_mul (rademacherAvg_nonneg fun ε ↦ Real.rpow_nonneg (hf ε) q),
      one_div_mul_cancel hq0.ne', Real.rpow_one]
  have hBq : rademacherAvg (fun ε ↦ (g ε) ^ q) = B ^ q := by
    dsimp [B]
    rw [← Real.rpow_mul (rademacherAvg_nonneg fun ε ↦ Real.rpow_nonneg (hg ε) q),
      one_div_mul_cancel hq0.ne', Real.rpow_one]
  have hpt : ∀ ε, ((f ε + g ε) / (A + B)) ^ q ≤
      (A / (A + B)) * (f ε / A) ^ q + (B / (A + B)) * (g ε / B) ^ q := fun ε ↦ by
    have hconv := (convexOn_rpow hq).2 (Set.mem_Ici.mpr (div_nonneg (hf ε) hA_pos.le))
      (Set.mem_Ici.mpr (div_nonneg (hg ε) hB_pos.le))
      (div_nonneg hA_pos.le hAB_pos.le) (div_nonneg hB_pos.le hAB_pos.le)
      (by field_simp [hAB_pos.ne'])
    have hcomb :
        (A / (A + B)) * (f ε / A) + (B / (A + B)) * (g ε / B) = (f ε + g ε) / (A + B) := by
      field_simp [hA_pos.ne', hB_pos.ne', hAB_pos.ne']
    simpa [smul_eq_mul, hcomb] using hconv
  have havg_le : rademacherAvg (fun ε ↦ ((f ε + g ε) / (A + B)) ^ q) ≤ 1 := by
    calc
      rademacherAvg (fun ε ↦ ((f ε + g ε) / (A + B)) ^ q)
        ≤ rademacherAvg (fun ε ↦ (A / (A + B)) * (f ε / A) ^ q + (B / (A + B)) * (g ε / B) ^ q) :=
          rademacherAvg_mono hpt
      _ = (A / (A + B)) * rademacherAvg (fun ε ↦ (f ε / A) ^ q) +
          (B / (A + B)) * rademacherAvg (fun ε ↦ (g ε / B) ^ q) := by
          rw [rademacherAvg_add, rademacherAvg_const_mul, rademacherAvg_const_mul]
      _ = (A / (A + B)) * ((A ^ q)⁻¹ * rademacherAvg (fun ε ↦ (f ε) ^ q)) +
          (B / (A + B)) * ((B ^ q)⁻¹ * rademacherAvg (fun ε ↦ (g ε) ^ q)) := by
          have hf_div : (fun ε ↦ (f ε / A) ^ q) = fun ε ↦ (A ^ q)⁻¹ * (f ε) ^ q := by
            ext ε; rw [Real.div_rpow (hf ε) hA_pos.le, div_eq_inv_mul]
          have hg_div : (fun ε ↦ (g ε / B) ^ q) = fun ε ↦ (B ^ q)⁻¹ * (g ε) ^ q := by
            ext ε; rw [Real.div_rpow (hg ε) hB_pos.le, div_eq_inv_mul]
          rw [hf_div, hg_div, rademacherAvg_const_mul, rademacherAvg_const_mul]
      _ = 1 := by
          rw [hAq, hBq, inv_mul_cancel₀ (Real.rpow_pos_of_pos hA_pos q).ne',
            inv_mul_cancel₀ (Real.rpow_pos_of_pos hB_pos q).ne', mul_one, mul_one]
          field_simp [hAB_pos.ne']
  have hle_q : rademacherAvg (fun ε ↦ (f ε + g ε) ^ q) ≤ (A + B) ^ q := by
    have hdiv : rademacherAvg (fun ε ↦ ((f ε + g ε) / (A + B)) ^ q) =
        ((A + B) ^ q)⁻¹ * rademacherAvg (fun ε ↦ (f ε + g ε) ^ q) := by
      have hfn : (fun ε ↦ ((f ε + g ε) / (A + B)) ^ q) =
          fun ε ↦ ((A + B) ^ q)⁻¹ * (f ε + g ε) ^ q := by
        ext ε; rw [Real.div_rpow (add_nonneg (hf ε) (hg ε)) hAB_pos.le, div_eq_inv_mul]
      rw [hfn, rademacherAvg_const_mul]
    rw [hdiv] at havg_le
    have := mul_le_mul_of_nonneg_left havg_le (Real.rpow_pos_of_pos hAB_pos q).le
    rwa [mul_inv_cancel_left₀ (Real.rpow_pos_of_pos hAB_pos q).ne', mul_one] at this
  calc
    (rademacherAvg (fun ε ↦ (f ε + g ε) ^ q)) ^ (1 / q)
      ≤ ((A + B) ^ q) ^ (1 / q) :=
        Real.rpow_le_rpow
          (rademacherAvg_nonneg fun ε ↦ Real.rpow_nonneg (add_nonneg (hf ε) (hg ε)) q)
          hle_q (by positivity)
    _ = A + B := by rw [← Real.rpow_mul hAB_pos.le, mul_one_div_cancel hq0.ne', Real.rpow_one]

/-- Finite-sum Minkowski inequality for finite Rademacher $L_q$-norms (`1 ≤ q`). -/
theorem rademacherAvg_sum_lq_le {ι : Type*} {m : ℕ} {q : ℝ} (hq : 1 ≤ q)
    (s : Finset ι) (f : ι → (Fin m → Bool) → ℝ) (hf : ∀ i ∈ s, ∀ ε, 0 ≤ f i ε) :
    (rademacherAvg (fun ε ↦ (∑ i ∈ s, f i ε) ^ q)) ^ (1 / q) ≤
      ∑ i ∈ s, (rademacherAvg (fun ε ↦ (f i ε) ^ q)) ^ (1 / q) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hq0 : 0 < q := zero_lt_one.trans_le hq
    simp [Real.zero_rpow hq0.ne', rademacherAvg_const, Real.zero_rpow (inv_ne_zero hq0.ne')]
  | insert a s ha ih =>
    have hf_a : ∀ ε, 0 ≤ f a ε := hf a (Finset.mem_insert_self a s)
    have hf_s : ∀ i ∈ s, ∀ ε, 0 ≤ f i ε := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    have h1 := rademacherAvg_add_lq_le hq hf_a (fun ε ↦ Finset.sum_nonneg fun i hi ↦ hf_s i hi ε)
    have h2 := ih hf_s
    linarith

/-- Finite Rademacher $L_q$-maximal inequality: for nonempty finite `S` and vectors `a s`
with empirical mean square at most `σ ^ 2`, the Rademacher $L_q$-norm of the supremum is at most
`(8 / √m) * σ * (√(log (2 * |S|)) + √q)`. -/
theorem rademacher_max_lq_le {α : Type*} {m : ℕ} (hm : 1 ≤ m) {q σ : ℝ}
    (hq : 1 ≤ q) (hσ : 0 ≤ σ)
    (S : Finset α) (hS : S.Nonempty) (a : α → Fin m → ℝ)
    (hvar : ∀ s ∈ S, (1 / (m : ℝ)) * ∑ j : Fin m, (a s j) ^ 2 ≤ σ ^ 2) :
    (rademacherAvg (fun ε : Fin m → Bool ↦
        (S.sup' hS fun s ↦ |(1 / (m : ℝ)) * ∑ j : Fin m, rademacherSign (ε j) * a s j|) ^ q))
      ^ (1 / q) ≤
      (8 / Real.sqrt (m : ℝ)) * σ * (Real.sqrt (Real.log (2 * (S.card : ℝ))) + Real.sqrt q) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  let X : (Fin m → Bool) → ℝ := fun ε ↦
    S.sup' hS fun s ↦ |(1 / (m : ℝ)) * ∑ j : Fin m, rademacherSign (ε j) * a s j|
  have hX0 : ∀ ε, 0 ≤ X ε := fun ε ↦
    (abs_nonneg _).trans (Finset.le_sup' (f := fun s ↦
      |(1 / (m : ℝ)) * ∑ j : Fin m, rademacherSign (ε j) * a s j|) hS.choose_spec)
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · have ha0 : ∀ s ∈ S, ∀ j : Fin m, a s j = 0 := by
      intro s hs j
      have hle := hvar s hs
      simp only [zero_pow two_ne_zero] at hle
      have hsum0 : ∑ k : Fin m, (a s k) ^ 2 = 0 := le_antisymm
        (by nlinarith [one_div_pos.mpr hm_pos])
        (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
      exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 j
        (Finset.mem_univ j))
    have hXzero : ∀ ε, X ε = 0 := fun ε ↦ le_antisymm
      (Finset.sup'_le hS _ fun s hs ↦ by simp [ha0 s hs]) (hX0 ε)
    change (rademacherAvg (fun ε ↦ (X ε) ^ q)) ^ (1 / q) ≤ _
    simp only [hXzero, Real.zero_rpow hq0.ne', rademacherAvg_const,
      Real.zero_rpow (one_div_ne_zero hq0.ne'), mul_zero, zero_mul, le_refl]
  have hScard : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have h2S_ge : (2 : ℝ) ≤ 2 * (S.card : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (2 * (S.card : ℝ)) := Real.log_pos (by linarith)
  set r : ℝ := max q (Real.log (2 * (S.card : ℝ)))
  have hr_ge_q : q ≤ r := le_max_left _ _
  have hr_ge_log : Real.log (2 * (S.card : ℝ)) ≤ r := le_max_right _ _
  have hr_ge_one : 1 ≤ r := hq.trans hr_ge_q
  have hr_pos : 0 < r := zero_lt_one.trans_le hr_ge_one
  have hLq_le_Lr : (rademacherAvg (fun ε ↦ (X ε) ^ q)) ^ (1 / q) ≤
      (rademacherAvg (fun ε ↦ (X ε) ^ r)) ^ (1 / r) := by
    have hrq : 1 ≤ r / q := (one_le_div hq0).mpr hr_ge_q
    have hconv := (convexOn_rpow hrq).map_sum_le (t := Finset.univ)
      (w := fun _ : Fin m → Bool ↦ (2 ^ m : ℝ)⁻¹)
      (p := fun ε ↦ (X ε) ^ q)
      (fun _ _ ↦ by positivity)
      (by simp [Finset.sum_const, Fintype.card_bool, Fintype.card_fin])
      (fun ε _ ↦ Set.mem_Ici.mpr (Real.rpow_nonneg (hX0 ε) q))
    have hconv' : (rademacherAvg (fun ε ↦ (X ε) ^ q)) ^ (r / q) ≤
        rademacherAvg (fun ε ↦ (X ε) ^ r) := by
      have h1 : (∑ ε : Fin m → Bool, (2 ^ m : ℝ)⁻¹ • (X ε) ^ q) =
          rademacherAvg (fun ε ↦ (X ε) ^ q) := by
        simp [rademacherAvg, smul_eq_mul, Finset.mul_sum]
      have h2 : (∑ ε : Fin m → Bool, (2 ^ m : ℝ)⁻¹ • ((X ε) ^ q) ^ (r / q)) =
          rademacherAvg (fun ε ↦ (X ε) ^ r) := by
        simp only [rademacherAvg, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ε _ ↦ ?_
        rw [← Real.rpow_mul (hX0 ε), mul_div_cancel₀ r hq0.ne']
      rw [h1, h2] at hconv
      exact hconv
    have hpow := Real.rpow_le_rpow
      (Real.rpow_nonneg (rademacherAvg_nonneg fun ε ↦ Real.rpow_nonneg (hX0 ε) q) _)
      hconv' (one_div_nonneg.mpr hr_pos.le)
    rw [← Real.rpow_mul (rademacherAvg_nonneg fun ε ↦ Real.rpow_nonneg (hX0 ε) q)] at hpow
    have hexp : r / q * (1 / r) = 1 / q := by field_simp [hr_pos.ne', hq0.ne']
    rwa [hexp] at hpow
  let lam : ℝ := Real.sqrt ((m : ℝ) * r) / σ
  have hlam_pos : 0 < lam := by positivity
  have hpt_exp : ∀ ε : Fin m → Bool,
      (lam * X ε) ^ r ≤ r ^ r *
        ∑ s ∈ S, (Real.exp (lam * ((1 / (m : ℝ)) * ∑ j : Fin m, rademacherSign (ε j) * a s j)) +
          Real.exp (-(lam * ((1 / (m : ℝ)) * ∑ j : Fin m, rademacherSign (ε j) * a s j)))) := by
    intro ε
    refine (rpow_le_pow_mul_exp hr_pos (mul_nonneg hlam_pos.le (hX0 ε))).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hr_pos.le r)
    rcases Finset.exists_mem_eq_sup' hS
      (fun s ↦ |(1 / (m : ℝ)) * ∑ j : Fin m, rademacherSign (ε j) * a s j|) with ⟨s₀, hs₀, hEq⟩
    have hterm : Real.exp (lam * X ε) ≤
        Real.exp (lam * ((1 / (m : ℝ)) * ∑ j : Fin m, rademacherSign (ε j) * a s₀ j)) +
        Real.exp (-(lam * ((1 / (m : ℝ)) * ∑ j : Fin m, rademacherSign (ε j) * a s₀ j))) := by
      dsimp [X]; rw [hEq]
      rcases le_total 0 ((1 / (m : ℝ)) * ∑ j : Fin m, rademacherSign (ε j) * a s₀ j) with h | h
      · rw [abs_of_nonneg h]
        have := Real.exp_pos (-(lam * ((1 / (m : ℝ)) * ∑ j : Fin m, rademacherSign (ε j) * a s₀ j)))
        linarith
      · rw [abs_of_nonpos h, mul_neg]
        have := Real.exp_pos (lam * ((1 / (m : ℝ)) * ∑ j : Fin m, rademacherSign (ε j) * a s₀ j))
        linarith
    exact hterm.trans (Finset.single_le_sum
      (f := fun s ↦ Real.exp (lam * ((1 / (m : ℝ)) * ∑ j : Fin m, rademacherSign (ε j) * a s j)) +
        Real.exp (-(lam * ((1 / (m : ℝ)) * ∑ j : Fin m, rademacherSign (ε j) * a s j))))
      (fun _ _ ↦ by positivity) hs₀)
  have havg_exp : rademacherAvg (fun ε ↦ (lam * X ε) ^ r) ≤
      (r * Real.exp (3 / 2 : ℝ)) ^ r := by
    have hsum_avg : rademacherAvg (fun ε ↦
        ∑ s ∈ S, (Real.exp (lam * ((1 / (m : ℝ)) * ∑ j : Fin m, rademacherSign (ε j) * a s j)) +
          Real.exp (-(lam * ((1 / (m : ℝ)) * ∑ j : Fin m, rademacherSign (ε j) * a s j))))) =
        ∑ s ∈ S, (rademacherAvg (fun ε ↦
            Real.exp (lam * ((1 / (m : ℝ)) * ∑ j : Fin m, rademacherSign (ε j) * a s j))) +
          rademacherAvg (fun ε ↦
            Real.exp (-(lam * ((1 / (m : ℝ)) * ∑ j : Fin m, rademacherSign (ε j) * a s j))))) := by
      simp only [rademacherAvg]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_add_distrib, mul_add]
    have hterm_mgf : ∀ s ∈ S,
        rademacherAvg (fun ε ↦
            Real.exp (lam * ((1 / (m : ℝ)) * ∑ j : Fin m, rademacherSign (ε j) * a s j))) +
          rademacherAvg (fun ε ↦
            Real.exp (-(lam * ((1 / (m : ℝ)) * ∑ j : Fin m, rademacherSign (ε j) * a s j)))) ≤
          2 * Real.exp (r / 2) := by
      intro s hs
      have hpos_m : rademacherAvg (fun ε ↦
            Real.exp ((lam / (m : ℝ)) * ∑ j : Fin m, rademacherSign (ε j) * a s j)) ≤
          Real.exp ((lam / (m : ℝ)) ^ 2 * (∑ j : Fin m, (a s j) ^ 2) / 2) :=
        rademacher_mgf_le (a s) (lam / (m : ℝ))
      have hneg_m : rademacherAvg (fun ε ↦
            Real.exp ((-(lam / (m : ℝ))) * ∑ j : Fin m, rademacherSign (ε j) * a s j)) ≤
          Real.exp ((-(lam / (m : ℝ))) ^ 2 * (∑ j : Fin m, (a s j) ^ 2) / 2) :=
        rademacher_mgf_le (a s) (-(lam / (m : ℝ)))
      have hexp_le : (lam / (m : ℝ)) ^ 2 * (∑ j : Fin m, (a s j) ^ 2) / 2 ≤ r / 2 := by
        have hsum_le : ∑ j : Fin m, (a s j) ^ 2 ≤ (m : ℝ) * σ ^ 2 := by
          have := mul_le_mul_of_nonneg_left (hvar s hs) hm_pos.le
          rwa [one_div, mul_inv_cancel_left₀ hm_pos.ne'] at this
        have hlam_sq : lam ^ 2 = (m : ℝ) * r / σ ^ 2 := by
          dsimp [lam]; rw [div_pow, Real.sq_sqrt (by positivity)]
        calc
          (lam / (m : ℝ)) ^ 2 * (∑ j : Fin m, (a s j) ^ 2) / 2
            ≤ (lam / (m : ℝ)) ^ 2 * ((m : ℝ) * σ ^ 2) / 2 := by gcongr
          _ = r / 2 := by
            rw [div_pow, hlam_sq]; field_simp [hm_pos.ne', hσ_pos.ne']
      have h1 : rademacherAvg (fun ε ↦
            Real.exp (lam * ((1 / (m : ℝ)) * ∑ j : Fin m, rademacherSign (ε j) * a s j))) ≤
          Real.exp (r / 2) := by
        refine (le_of_eq ?_).trans (hpos_m.trans (Real.exp_le_exp.mpr hexp_le))
        congr 1; ext ε; congr 1; ring
      have h2 : rademacherAvg (fun ε ↦
            Real.exp (-(lam * ((1 / (m : ℝ)) * ∑ j : Fin m, rademacherSign (ε j) * a s j)))) ≤
          Real.exp (r / 2) := by
        refine (le_of_eq ?_).trans
          (hneg_m.trans (Real.exp_le_exp.mpr (by simpa [neg_sq] using hexp_le)))
        congr 1; ext ε; congr 1; ring
      linarith
    calc
      rademacherAvg (fun ε ↦ (lam * X ε) ^ r)
        ≤ r ^ r * rademacherAvg (fun ε ↦ ∑ s ∈ S,
            (Real.exp (lam * ((1 / (m : ℝ)) * ∑ j : Fin m, rademacherSign (ε j) * a s j)) +
             Real.exp (-(lam * ((1 / (m : ℝ)) * ∑ j : Fin m, rademacherSign (ε j) * a s j))))) := by
          rw [← rademacherAvg_const_mul]; exact rademacherAvg_mono hpt_exp
      _ ≤ r ^ r * ∑ _s ∈ S, (2 * Real.exp (r / 2)) := by
          rw [hsum_avg]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_mgf)
            (Real.rpow_nonneg hr_pos.le r)
      _ = r ^ r * ((2 * (S.card : ℝ)) * Real.exp (r / 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ r ^ r * (Real.exp r * Real.exp (r / 2)) := by
          have h2S_le : 2 * (S.card : ℝ) ≤ Real.exp r := by
            rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 * (S.card : ℝ))]
            exact Real.exp_le_exp.mpr hr_ge_log
          gcongr
      _ = (r * Real.exp (3 / 2 : ℝ)) ^ r := by
          rw [← Real.exp_add, Real.mul_rpow hr_pos.le (Real.exp_pos _).le, ← Real.exp_mul,
            show r + r / 2 = 3 / 2 * r by ring]
  have hLr_le : (rademacherAvg (fun ε ↦ (X ε) ^ r)) ^ (1 / r) ≤
      (Real.exp (3 / 2 : ℝ) / Real.sqrt (m : ℝ)) * σ * Real.sqrt r := by
    have hfactor : rademacherAvg (fun ε ↦ (lam * X ε) ^ r) =
        lam ^ r * rademacherAvg (fun ε ↦ (X ε) ^ r) := by
      have hfn : (fun ε ↦ (lam * X ε) ^ r) = fun ε ↦ lam ^ r * (X ε) ^ r := by
        ext ε; exact Real.mul_rpow hlam_pos.le (hX0 ε)
      rw [hfn, rademacherAvg_const_mul]
    rw [hfactor] at havg_exp
    have hpow := Real.rpow_le_rpow
      (mul_nonneg (Real.rpow_nonneg hlam_pos.le r)
        (rademacherAvg_nonneg fun ε ↦ Real.rpow_nonneg (hX0 ε) r))
      havg_exp (one_div_nonneg.mpr hr_pos.le)
    rw [Real.mul_rpow (Real.rpow_nonneg hlam_pos.le r)
        (rademacherAvg_nonneg fun ε ↦ Real.rpow_nonneg (hX0 ε) r),
      ← Real.rpow_mul hlam_pos.le, mul_one_div_cancel hr_pos.ne', Real.rpow_one,
      ← Real.rpow_mul (by positivity), mul_one_div_cancel hr_pos.ne', Real.rpow_one] at hpow
    have hdiv := (le_div_iff₀' hlam_pos).mpr hpow
    refine hdiv.trans_eq ?_
    dsimp [lam]
    rw [Real.sqrt_mul hm_pos.le]
    have hsr_ne : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr_pos).ne'
    have hsm_ne : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
    have hsqrt_sq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr_pos.le
    field_simp [hsr_ne, hsm_ne, hσ_pos.ne']
    nlinarith [hsqrt_sq]
  have hexp32 : Real.exp (3 / 2 : ℝ) ≤ 8 := by
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h := Real.add_one_le_exp (-(1 / 2 : ℝ))
      rw [Real.exp_neg] at h
      have hmul := mul_le_mul_of_nonneg_right (by linarith : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2))⁻¹)
        (Real.exp_pos (1 / 2 : ℝ)).le
      rw [inv_mul_cancel₀ (Real.exp_pos (1 / 2 : ℝ)).ne'] at hmul; linarith
    calc
      Real.exp (3 / 2 : ℝ) = (Real.exp (1 / 2 : ℝ)) ^ 3 := by
        rw [← Real.exp_natCast_mul]; norm_num
      _ ≤ 2 ^ 3 := pow_le_pow_left₀ (Real.exp_pos _).le hexp_half 3
      _ = 8 := by norm_num
  have hsqrt_r : Real.sqrt r ≤ Real.sqrt (Real.log (2 * (S.card : ℝ))) + Real.sqrt q := by
    dsimp [r]
    rcases le_total q (Real.log (2 * (S.card : ℝ))) with h | h
    · rw [max_eq_right h]; linarith [Real.sqrt_nonneg q]
    · rw [max_eq_left h]; linarith [Real.sqrt_nonneg (Real.log (2 * (S.card : ℝ)))]
  calc
    (rademacherAvg (fun ε ↦ (X ε) ^ q)) ^ (1 / q)
      ≤ (rademacherAvg (fun ε ↦ (X ε) ^ r)) ^ (1 / r) := hLq_le_Lr
    _ ≤ (Real.exp (3 / 2 : ℝ) / Real.sqrt (m : ℝ)) * σ * Real.sqrt r := hLr_le
    _ ≤ (8 / Real.sqrt (m : ℝ)) * σ * (Real.sqrt (Real.log (2 * (S.card : ℝ))) + Real.sqrt q) := by
      gcongr

private lemma fin_sum_sub_telescope : ∀ {L : ℕ} (g : Fin (L + 1) → ℝ),
    ∑ k : Fin L, (g k.succ - g k.castSucc) = g (Fin.last L) - g 0
  | 0, g => by simp
  | L + 1, g => by
    rw [Fin.sum_univ_castSucc]
    have ih := fin_sum_sub_telescope (fun k : Fin (L + 1) ↦ g k.castSucc)
    have hstep : ∑ k : Fin L, (g k.castSucc.succ - g k.castSucc.castSucc) =
        g (Fin.last L).castSucc - g 0 := by
      simpa using ih
    rw [hstep]
    have hlast : (Fin.last L).succ = Fin.last (L + 1) := rfl
    rw [hlast]
    ring

/-- **Multi-scale Rademacher $L_q$-chaining inequality**: given nets `N 0, ..., N L`,
projections `π 0, ..., π L` with `h (π 0 f) = 0`, link variance bounds `σ k`, and tail bound `τ`,
the Rademacher $L_q$-norm of `sup_{f ∈ F} |R(h f)|` is bounded by the finite Dudley sum plus `τ`. -/
theorem rademacher_chaining_lq {α : Type*} {m L : ℕ} (hm : 1 ≤ m) {q τ : ℝ}
    (hq : 1 ≤ q) (hτ : 0 ≤ τ)
    (F : Finset α) (hF : F.Nonempty) (h : α → Fin m → ℝ)
    (N : Fin (L + 1) → Finset α) (π : Fin (L + 1) → α → α)
    (hπ_mem : ∀ k, ∀ f ∈ F, π k f ∈ N k)
    (hπ0 : ∀ f ∈ F, ∀ j : Fin m, h (π 0 f) j = 0)
    (σ : Fin L → ℝ) (hσ : ∀ k, 0 ≤ σ k)
    (hlink : ∀ k : Fin L, ∀ f ∈ F,
      (1 / (m : ℝ)) * ∑ j : Fin m, (h (π k.succ f) j - h (π k.castSucc f) j) ^ 2 ≤ (σ k) ^ 2)
    (htail : ∀ f ∈ F, (1 / (m : ℝ)) * ∑ j : Fin m, |h f j - h (π (Fin.last L) f) j| ≤ τ) :
    (rademacherAvg (fun ε : Fin m → Bool ↦
        (F.sup' hF fun f ↦ |(1 / (m : ℝ)) * ∑ j : Fin m, rademacherSign (ε j) * h f j|) ^ q))
      ^ (1 / q) ≤
      (∑ k : Fin L, (8 / Real.sqrt (m : ℝ)) * σ k *
        (Real.sqrt (Real.log (2 * ((N k.castSucc).card * (N k.succ).card : ℝ))) + Real.sqrt q)) +
        τ := by
  classical
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  let S : Fin L → Finset (α × α) := fun k ↦ F.image fun f ↦ (π k.castSucc f, π k.succ f)
  have hS_ne : ∀ k : Fin L, (S k).Nonempty := fun k ↦ hF.image _
  have hS_card : ∀ k : Fin L, (S k).card ≤ (N k.castSucc).card * (N k.succ).card := fun k ↦ by
    have hsub : S k ⊆ N k.castSucc ×ˢ N k.succ := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨f, hf, rfl⟩
      exact Finset.mem_product.mpr ⟨hπ_mem k.castSucc f hf, hπ_mem k.succ f hf⟩
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_product _ _)
  let Xk : Fin L → (Fin m → Bool) → ℝ := fun k ε ↦
    (S k).sup' (hS_ne k) fun p ↦
      |(1 / (m : ℝ)) * ∑ j : Fin m, rademacherSign (ε j) * (h p.2 j - h p.1 j)|
  have hXk0 : ∀ k ε, 0 ≤ Xk k ε := fun k ε ↦
    (abs_nonneg _).trans (Finset.le_sup' (f := fun p : α × α ↦
      |(1 / (m : ℝ)) * ∑ j : Fin m, rademacherSign (ε j) * (h p.2 j - h p.1 j)|)
      (hS_ne k).choose_spec)
  have hpt : ∀ ε : Fin m → Bool,
      (F.sup' hF fun f ↦ |(1 / (m : ℝ)) * ∑ j : Fin m, rademacherSign (ε j) * h f j|) ≤
        (∑ k : Fin L, Xk k ε) + τ := by
    intro ε
    refine Finset.sup'_le hF _ fun f hf ↦ ?_
    have htele : ∀ j : Fin m,
        h f j = (∑ k : Fin L, (h (π k.succ f) j - h (π k.castSucc f) j)) +
          (h f j - h (π (Fin.last L) f) j) := fun j ↦ by
      have hsum := fin_sum_sub_telescope (fun k : Fin (L + 1) ↦ h (π k f) j)
      rw [hπ0 f hf j, sub_zero] at hsum
      linarith
    have hrad_eq : (1 / (m : ℝ)) * ∑ j : Fin m, rademacherSign (ε j) * h f j =
        (∑ k : Fin L, (1 / (m : ℝ)) * ∑ j : Fin m,
          rademacherSign (ε j) * (h (π k.succ f) j - h (π k.castSucc f) j)) +
        (1 / (m : ℝ)) * ∑ j : Fin m, rademacherSign (ε j) * (h f j - h (π (Fin.last L) f) j) := by
      calc
        (1 / (m : ℝ)) * ∑ j : Fin m, rademacherSign (ε j) * h f j
          = (1 / (m : ℝ)) * ∑ j : Fin m,
              (rademacherSign (ε j) * (∑ k : Fin L, (h (π k.succ f) j - h (π k.castSucc f) j)) +
               rademacherSign (ε j) * (h f j - h (π (Fin.last L) f) j)) := by
            congr 1; refine Finset.sum_congr rfl fun j _ ↦ by
              conv_lhs => rw [htele j]
              rw [mul_add]
        _ = (1 / (m : ℝ)) * (∑ j : Fin m, ∑ k : Fin L,
              rademacherSign (ε j) * (h (π k.succ f) j - h (π k.castSucc f) j)) +
            (1 / (m : ℝ)) * ∑ j : Fin m,
              rademacherSign (ε j) * (h f j - h (π (Fin.last L) f) j) := by
            rw [Finset.sum_add_distrib, mul_add]
            congr 2; refine Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
        _ = (∑ k : Fin L, (1 / (m : ℝ)) * ∑ j : Fin m,
              rademacherSign (ε j) * (h (π k.succ f) j - h (π k.castSucc f) j)) +
            (1 / (m : ℝ)) * ∑ j : Fin m,
              rademacherSign (ε j) * (h f j - h (π (Fin.last L) f) j) := by
            congr 1; rw [Finset.sum_comm, Finset.mul_sum]
    rw [hrad_eq]
    have htri :
        |(∑ k : Fin L, (1 / (m : ℝ)) * ∑ j : Fin m,
            rademacherSign (ε j) * (h (π k.succ f) j - h (π k.castSucc f) j)) +
          (1 / (m : ℝ)) * ∑ j : Fin m, rademacherSign (ε j) * (h f j - h (π (Fin.last L) f) j)| ≤
        (∑ k : Fin L, |(1 / (m : ℝ)) * ∑ j : Fin m,
            rademacherSign (ε j) * (h (π k.succ f) j - h (π k.castSucc f) j)|) +
          |(1 / (m : ℝ)) * ∑ j : Fin m, rademacherSign (ε j) * (h f j - h (π (Fin.last L) f) j)| :=
      (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl)
    refine htri.trans (add_le_add ?_ ?_)
    · refine Finset.sum_le_sum fun k _ ↦ ?_
      exact Finset.le_sup' (f := fun p : α × α ↦
        |(1 / (m : ℝ)) * ∑ j : Fin m, rademacherSign (ε j) * (h p.2 j - h p.1 j)|)
        (Finset.mem_image_of_mem (fun f' ↦ (π k.castSucc f', π k.succ f')) hf)
    · have habs_sign : ∀ b : Bool, |rademacherSign b| = 1 := fun b ↦ by
        cases b <;> simp [rademacherSign]
      let d : Fin m → ℝ := fun j ↦ h f j - h (π (Fin.last L) f) j
      calc
        |(1 / (m : ℝ)) * ∑ j : Fin m, rademacherSign (ε j) * d j|
          = (1 / (m : ℝ)) * |∑ j : Fin m, rademacherSign (ε j) * d j| := by
            rw [abs_mul, abs_of_pos (one_div_pos.mpr hm_pos)]
        _ ≤ (1 / (m : ℝ)) * ∑ j : Fin m, |rademacherSign (ε j) * d j| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ = (1 / (m : ℝ)) * ∑ j : Fin m, |d j| := by simp_rw [abs_mul, habs_sign, one_mul]
        _ ≤ τ := htail f hf
  have hmono : (rademacherAvg (fun ε ↦ (F.sup' hF fun f ↦
      |(1 / (m : ℝ)) * ∑ j : Fin m, rademacherSign (ε j) * h f j|) ^ q)) ^ (1 / q) ≤
      (rademacherAvg (fun ε ↦ ((∑ k : Fin L, Xk k ε) + τ) ^ q)) ^ (1 / q) :=
    Real.rpow_le_rpow
      (rademacherAvg_nonneg fun ε ↦ Real.rpow_nonneg ((abs_nonneg _).trans (Finset.le_sup'
        (f := fun f ↦ |(1 / (m : ℝ)) * ∑ j : Fin m, rademacherSign (ε j) * h f j|)
        hF.choose_spec)) q)
      (rademacherAvg_mono fun ε ↦ Real.rpow_le_rpow ((abs_nonneg _).trans (Finset.le_sup'
        (f := fun f ↦ |(1 / (m : ℝ)) * ∑ j : Fin m, rademacherSign (ε j) * h f j|)
        hF.choose_spec)) (hpt ε) hq0.le)
      (one_div_nonneg.mpr hq0.le)
  have hmink1 := rademacherAvg_add_lq_le hq
    (f := fun ε ↦ ∑ k : Fin L, Xk k ε) (g := fun _ ↦ τ)
    (fun ε ↦ Finset.sum_nonneg fun k _ ↦ hXk0 k ε) (fun _ ↦ hτ)
  have hconst_τ : (rademacherAvg (m := m) (fun _ ↦ τ ^ q)) ^ (1 / q) = τ := by
    rw [rademacherAvg_const, ← Real.rpow_mul hτ, mul_one_div_cancel hq0.ne', Real.rpow_one]
  have hmink2 := rademacherAvg_sum_lq_le hq Finset.univ Xk (fun k _ ε ↦ hXk0 k ε)
  refine hmono.trans (hmink1.trans ?_)
  rw [hconst_τ]
  refine add_le_add (hmink2.trans (Finset.sum_le_sum fun k _ ↦ ?_)) le_rfl
  have hmax := rademacher_max_lq_le hm hq (hσ k) (S k) (hS_ne k)
    (fun p j ↦ h p.2 j - h p.1 j) (fun p hp ↦ by
      rcases Finset.mem_image.mp hp with ⟨f, hf, rfl⟩
      exact hlink k f hf)
  refine hmax.trans ?_
  have hcard_le : (2 * ((S k).card : ℝ)) ≤ 2 * ((N k.castSucc).card * (N k.succ).card : ℝ) := by
    have hcast : ((S k).card : ℝ) ≤ ((N k.castSucc).card * (N k.succ).card : ℝ) := by
      exact_mod_cast hS_card k
    linarith
  have hS_pos : (0 : ℝ) < 2 * ((S k).card : ℝ) := by
    have := (hS_ne k).card_pos; positivity
  exact mul_le_mul_of_nonneg_left (add_le_add
    (Real.sqrt_le_sqrt (Real.log_le_log hS_pos hcard_le)) le_rfl) (by have := hσ k; positivity)

/-! ### 4. Giné–Zinn $L_q$-symmetrization on `Measure.pi` -/

/-- Coordinatewise swap involution on `(Fin m → Ω) × (Fin m → Ω)` indexed by `ε : Fin m → Bool`. -/
private def coordSwap {Ω : Type*} {m : ℕ} (ε : Fin m → Bool) :
    (Fin m → Ω) × (Fin m → Ω) → (Fin m → Ω) × (Fin m → Ω) :=
  fun p ↦ (fun j ↦ if ε j then p.1 j else p.2 j, fun j ↦ if ε j then p.2 j else p.1 j)

private lemma coordSwap_measurePreserving {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m : ℕ} (ε : Fin m → Bool) :
    MeasurePreserving (coordSwap (Ω := Ω) ε)
      ((Measure.pi fun _ : Fin m ↦ μ).prod (Measure.pi fun _ : Fin m ↦ μ))
      ((Measure.pi fun _ : Fin m ↦ μ).prod (Measure.pi fun _ : Fin m ↦ μ)) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow Ω Ω (Fin m)
  let νp : Measure (Fin m → Ω × Ω) := Measure.pi fun _ : Fin m ↦ μ.prod μ
  let ν2 : Measure ((Fin m → Ω) × (Fin m → Ω)) :=
    (Measure.pi fun _ : Fin m ↦ μ).prod (Measure.pi fun _ : Fin m ↦ μ)
  have he : MeasurePreserving e νp ν2 :=
    measurePreserving_arrowProdEquivProdArrow Ω Ω (Fin m) (fun _ ↦ μ) (fun _ ↦ μ)
  let φ : (Fin m → Ω × Ω) → (Fin m → Ω × Ω) := fun z j ↦ if ε j then z j else (z j).swap
  have hφ_mp : MeasurePreserving φ νp νp := by
    have hstep : ∀ j : Fin m, MeasurePreserving
        (fun p : Ω × Ω ↦ if ε j then p else p.swap) (μ.prod μ) (μ.prod μ) := fun j ↦ by
      cases ε j
      · simpa using Measure.measurePreserving_swap (μ := μ) (ν := μ)
      · exact MeasurePreserving.id (μ.prod μ)
    refine ⟨Measurable.of_eval fun j ↦ (hstep j).measurable.comp (measurable_pi_apply j), ?_⟩
    rw [Measure.pi_map_pi (fun j ↦ (hstep j).measurable.aemeasurable)]
    congr 1; funext j; exact (hstep j).map_eq
  have hcomp : coordSwap (Ω := Ω) ε = e ∘ φ ∘ e.symm := by
    ext ⟨ξ, ξ'⟩ j <;> simp [coordSwap, e, φ, MeasurableEquiv.arrowProdEquivProdArrow,
      Equiv.arrowProdEquivProdArrow] <;> cases ε j <;> rfl
  rw [hcomp]
  exact he.comp (hφ_mp.comp he.symm)

/-- **Giné–Zinn $L_q$-symmetrization** on `Measure.pi`: for any finite nonempty family of
uniformly bounded measurable functions `h f : Ω → ℝ`, the $q$-th moment of the empirical
supremum is at most `2 ^ q` times the symmetrized Rademacher $q$-th moment. -/
theorem gine_zinn_lq_symmetrization {Ω α : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Finset α) (hF : F.Nonempty) (h : α → Ω → ℝ)
    (h_meas : ∀ f ∈ F, Measurable (h f))
    (h_bdd : ∃ M : ℝ, ∀ f ∈ F, ∀ x : Ω, |h f x| ≤ M)
    {m : ℕ} (hm : 1 ≤ m) {q : ℝ} (hq : 1 ≤ q) :
    ∫ ξ, (F.sup' hF fun f ↦
        |(1 / (m : ℝ)) * ∑ j : Fin m, (h f (ξ j) - ∫ x, h f x ∂μ)|) ^ q
      ∂(Measure.pi fun _ : Fin m ↦ μ) ≤
      (2 : ℝ) ^ q *
      ∫ ξ, rademacherAvg (fun ε : Fin m → Bool ↦
        (F.sup' hF fun f ↦
          |(1 / (m : ℝ)) * ∑ j : Fin m, rademacherSign (ε j) * h f (ξ j)|) ^ q)
      ∂(Measure.pi fun _ : Fin m ↦ μ) := by
  let ν : Measure (Fin m → Ω) := Measure.pi fun _ : Fin m ↦ μ
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  rcases h_bdd with ⟨M₀, hM₀⟩
  let M : ℝ := max M₀ 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hM : ∀ f ∈ F, ∀ x : Ω, |h f x| ≤ M := fun f hf x ↦ (hM₀ f hf x).trans (le_max_left _ _)
  let Y : α → (Fin m → Ω) → ℝ := fun f ξ ↦ (1 / (m : ℝ)) * ∑ j : Fin m, h f (ξ j)
  have hY_meas : ∀ f ∈ F, Measurable (Y f) := fun f hf ↦
    measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
      (h_meas f hf).comp (measurable_pi_apply j))
  have hY_bdd : ∀ f ∈ F, ∀ ξ, |Y f ξ| ≤ M := fun f hf ξ ↦ by
    calc
      |(1 / (m : ℝ)) * ∑ j : Fin m, h f (ξ j)|
        = (1 / (m : ℝ)) * |∑ j : Fin m, h f (ξ j)| := by
          rw [abs_mul, abs_of_pos (one_div_pos.mpr hm_pos)]
      _ ≤ (1 / (m : ℝ)) * ∑ j : Fin m, |h f (ξ j)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (1 / (m : ℝ)) * ∑ _j : Fin m, M :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hM f hf (ξ j)) (by positivity)
      _ = M := by
          simp [Finset.sum_const, nsmul_eq_mul, one_div, inv_mul_cancel_left₀ hm_pos.ne']
  have hh_int : ∀ f ∈ F, Integrable (h f) μ := fun f hf ↦
    Integrable.of_bound (h_meas f hf).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun x ↦ by simpa using hM f hf x)
  have hY_int : ∀ f ∈ F, Integrable (Y f) ν := fun f hf ↦
    Integrable.of_bound (hY_meas f hf).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun ξ ↦ by simpa using hY_bdd f hf ξ)
  have hY_mean : ∀ f ∈ F, ∫ ξ, Y f ξ ∂ν = ∫ x, h f x ∂μ := fun f hf ↦ by
    dsimp [Y]
    have hsum : ∫ ξ, (∑ j : Fin m, h f (ξ j)) ∂ν = ∑ j : Fin m, ∫ ξ, h f (ξ j) ∂ν :=
      integral_finsetSum Finset.univ fun j _ ↦
        Integrable.of_bound ((h_meas f hf).comp (measurable_pi_apply j)).aestronglyMeasurable M
          (Filter.Eventually.of_forall fun ξ ↦ by simpa using hM f hf (ξ j))
    rw [integral_const_mul, hsum]
    have hcoord : ∀ j : Fin m, ∫ ξ, h f (ξ j) ∂ν = ∫ x, h f x ∂μ := fun j ↦ by
      have hmp : MeasurePreserving (Function.eval j) ν μ :=
        measurePreserving_eval (fun _ : Fin m ↦ μ) j
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (h_meas f hf).aestronglyMeasurable]
    simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [one_div, inv_mul_cancel_left₀ hm_pos.ne']
  let Z : (Fin m → Ω) → ℝ := fun ξ ↦
    F.sup' hF fun f ↦ |(1 / (m : ℝ)) * ∑ j : Fin m, (h f (ξ j) - ∫ x, h f x ∂μ)|
  let D : (Fin m → Ω) × (Fin m → Ω) → ℝ := fun p ↦
    F.sup' hF fun f ↦ |(1 / (m : ℝ)) * ∑ j : Fin m, (h f (p.1 j) - h f (p.2 j))|
  have hZ_meas : Measurable Z := by
    have hEq : Z = F.sup' hF fun f ↦ fun ξ : Fin m → Ω ↦
        |(1 / (m : ℝ)) * ∑ j : Fin m, (h f (ξ j) - ∫ x, h f x ∂μ)| := by
      ext ξ; simp [Z]
    rw [hEq]
    exact Finset.measurable_sup' hF fun f hf ↦
      continuous_abs.measurable.comp
        (measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
          ((h_meas f hf).comp (measurable_pi_apply j)).sub measurable_const))
  have hD_meas : Measurable D := by
    have hEq : D = F.sup' hF fun f ↦ fun p : (Fin m → Ω) × (Fin m → Ω) ↦
        |(1 / (m : ℝ)) * ∑ j : Fin m, (h f (p.1 j) - h f (p.2 j))| := by
      ext p; simp [D]
    rw [hEq]
    exact Finset.measurable_sup' hF fun f hf ↦
      continuous_abs.measurable.comp
        (measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
          ((h_meas f hf).comp ((measurable_pi_apply j).comp measurable_fst)).sub
          ((h_meas f hf).comp ((measurable_pi_apply j).comp measurable_snd))))
  have hZ0 : ∀ ξ, 0 ≤ Z ξ := fun ξ ↦
    (abs_nonneg _).trans (Finset.le_sup' (f := fun f ↦
      |(1 / (m : ℝ)) * ∑ j : Fin m, (h f (ξ j) - ∫ x, h f x ∂μ)|) hF.choose_spec)
  have hD0 : ∀ p, 0 ≤ D p := fun p ↦
    (abs_nonneg _).trans (Finset.le_sup' (f := fun f ↦
      |(1 / (m : ℝ)) * ∑ j : Fin m, (h f (p.1 j) - h f (p.2 j))|) hF.choose_spec)
  have hD_bdd : ∀ p, D p ≤ 2 * M := fun p ↦
    Finset.sup'_le hF _ fun f hf ↦ by
      have h1 : (1 / (m : ℝ)) * ∑ j : Fin m, (h f (p.1 j) - h f (p.2 j)) =
          Y f p.1 - Y f p.2 := by
        simp [Y, Finset.sum_sub_distrib, mul_sub]
      rw [h1]
      exact (abs_sub _ _).trans (by linarith [hY_bdd f hf p.1, hY_bdd f hf p.2])
  have hZ_bdd : ∀ ξ, Z ξ ≤ 2 * M := fun ξ ↦
    Finset.sup'_le hF _ fun f hf ↦ by
      have h1 : (1 / (m : ℝ)) * ∑ j : Fin m, (h f (ξ j) - ∫ x, h f x ∂μ) =
          Y f ξ - ∫ x, h f x ∂μ := by
        simp [Y, Finset.sum_sub_distrib, mul_sub, Finset.sum_const, nsmul_eq_mul,
          one_div, inv_mul_cancel_left₀ hm_pos.ne']
      rw [h1]
      have hmean_bdd : |∫ x, h f x ∂μ| ≤ M := by
        calc
          |∫ x, h f x ∂μ| ≤ ∫ x, |h f x| ∂μ := abs_integral_le_integral_abs
          _ ≤ ∫ _x, M ∂μ := integral_mono (hh_int f hf).abs (integrable_const M) (hM f hf)
          _ = M := by simp [Measure.real]
      exact (abs_sub _ _).trans (by linarith [hY_bdd f hf ξ, hmean_bdd])
  have hD_prod_int : Integrable (fun p ↦ (D p) ^ q) (ν.prod ν) :=
    Integrable.of_bound (hD_meas.pow_const q).aestronglyMeasurable ((2 * M) ^ q)
      (Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hD0 p) q)]
        exact Real.rpow_le_rpow (hD0 p) (hD_bdd p) hq0.le)
  have hZ_int : Integrable (fun ξ ↦ (Z ξ) ^ q) ν :=
    Integrable.of_bound (hZ_meas.pow_const q).aestronglyMeasurable ((2 * M) ^ q)
      (Filter.Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hZ0 ξ) q)]
        exact Real.rpow_le_rpow (hZ0 ξ) (hZ_bdd ξ) hq0.le)
  have hpt_jensen : ∀ ξ : Fin m → Ω, (Z ξ) ^ q ≤ ∫ ξ', (D (ξ, ξ')) ^ q ∂ν := by
    intro ξ
    have hDξ_meas : Measurable (fun ξ' ↦ D (ξ, ξ')) :=
      hD_meas.comp (measurable_const.prodMk measurable_id)
    have hDξ_int : Integrable (fun ξ' ↦ D (ξ, ξ')) ν :=
      Integrable.of_bound hDξ_meas.aestronglyMeasurable (2 * M)
        (Filter.Eventually.of_forall fun ξ' ↦ by rw [Real.norm_of_nonneg (hD0 _)]; exact hD_bdd _)
    have hDξq_int : Integrable (fun ξ' ↦ (D (ξ, ξ')) ^ q) ν :=
      Integrable.of_bound (hDξ_meas.pow_const q).aestronglyMeasurable ((2 * M) ^ q)
        (Filter.Eventually.of_forall fun ξ' ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (hD0 _) q)]
          exact Real.rpow_le_rpow (hD0 _) (hD_bdd _) hq0.le)
    have hZ_le_int : Z ξ ≤ ∫ ξ', D (ξ, ξ') ∂ν := by
      refine Finset.sup'_le hF _ fun f hf ↦ ?_
      have hrew : (1 / (m : ℝ)) * ∑ j : Fin m, (h f (ξ j) - ∫ x, h f x ∂μ) =
          ∫ ξ', (Y f ξ - Y f ξ') ∂ν := by
        rw [integral_sub (integrable_const _) (hY_int f hf), integral_const, hY_mean f hf]
        simp [Y, Measure.real, Finset.sum_sub_distrib, mul_sub, Finset.sum_const, nsmul_eq_mul,
          one_div, inv_mul_cancel_left₀ hm_pos.ne']
      rw [hrew]
      calc
        |∫ ξ', (Y f ξ - Y f ξ') ∂ν| ≤ ∫ ξ', |Y f ξ - Y f ξ'| ∂ν := abs_integral_le_integral_abs
        _ ≤ ∫ ξ', D (ξ, ξ') ∂ν := by
          refine integral_mono ((integrable_const _).sub (hY_int f hf)).abs hDξ_int fun ξ' ↦ ?_
          have hrew' :
              Y f ξ - Y f ξ' = (1 / (m : ℝ)) * ∑ j : Fin m, (h f (ξ j) - h f (ξ' j)) := by
            simp [Y, Finset.sum_sub_distrib, mul_sub]
          rw [hrew']
          exact Finset.le_sup' (f := fun g ↦
            |(1 / (m : ℝ)) * ∑ j : Fin m, (h g (ξ j) - h g (ξ' j))|) hf
    have hpow := Real.rpow_le_rpow (hZ0 ξ) hZ_le_int hq0.le
    refine hpow.trans ?_
    exact (convexOn_rpow hq).map_integral_le
      (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hq0.le)
      isClosed_Ici (Filter.Eventually.of_forall fun ξ' ↦ hD0 (ξ, ξ')) hDξ_int hDξq_int
  have hstep1 : ∫ ξ, (Z ξ) ^ q ∂ν ≤ ∫ p, (D p) ^ q ∂(ν.prod ν) := by
    rw [integral_prod _ hD_prod_int]
    exact integral_mono hZ_int hD_prod_int.integral_prod_left hpt_jensen
  let R : (Fin m → Bool) → (Fin m → Ω) → ℝ := fun ε ξ ↦
    F.sup' hF fun f ↦ |(1 / (m : ℝ)) * ∑ j : Fin m, rademacherSign (ε j) * h f (ξ j)|
  have hR_meas : ∀ ε, Measurable (R ε) := fun ε ↦ by
    have hEq : R ε = F.sup' hF fun f ↦ fun ξ : Fin m → Ω ↦
        |(1 / (m : ℝ)) * ∑ j : Fin m, rademacherSign (ε j) * h f (ξ j)| := by
      ext ξ; simp [R]
    rw [hEq]
    exact Finset.measurable_sup' hF fun f hf ↦
      continuous_abs.measurable.comp
        (measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
          measurable_const.mul ((h_meas f hf).comp (measurable_pi_apply j))))
  have hR0 : ∀ ε ξ, 0 ≤ R ε ξ := fun ε ξ ↦
    (abs_nonneg _).trans (Finset.le_sup' (f := fun f ↦
      |(1 / (m : ℝ)) * ∑ j : Fin m, rademacherSign (ε j) * h f (ξ j)|) hF.choose_spec)
  have hR_bdd : ∀ ε ξ, R ε ξ ≤ M := fun ε ξ ↦
    Finset.sup'_le hF _ fun f hf ↦ by
      have habs_sign : ∀ b : Bool, |rademacherSign b| = 1 := fun b ↦ by
        cases b <;> simp [rademacherSign]
      calc
        |(1 / (m : ℝ)) * ∑ j : Fin m, rademacherSign (ε j) * h f (ξ j)|
          = (1 / (m : ℝ)) * |∑ j : Fin m, rademacherSign (ε j) * h f (ξ j)| := by
            rw [abs_mul, abs_of_pos (one_div_pos.mpr hm_pos)]
        _ ≤ (1 / (m : ℝ)) * ∑ j : Fin m, |rademacherSign (ε j) * h f (ξ j)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (1 / (m : ℝ)) * ∑ _j : Fin m, M := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
            rw [abs_mul, habs_sign, one_mul]; exact hM f hf (ξ j)
        _ = M := by
            simp [Finset.sum_const, nsmul_eq_mul, one_div, inv_mul_cancel_left₀ hm_pos.ne']
  have hR_int : ∀ ε, Integrable (fun ξ ↦ (R ε ξ) ^ q) ν := fun ε ↦
    Integrable.of_bound ((hR_meas ε).pow_const q).aestronglyMeasurable (M ^ q)
      (Filter.Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hR0 ε ξ) q)]
        exact Real.rpow_le_rpow (hR0 ε ξ) (hR_bdd ε ξ) hq0.le)
  have hswap_eq : ∀ ε : Fin m → Bool,
      ∫ p, (D p) ^ q ∂(ν.prod ν) ≤ (2 : ℝ) ^ q * ∫ ξ, (R ε ξ) ^ q ∂ν := by
    intro ε
    have hmp_swap := coordSwap_measurePreserving μ ε
    have hinv : ∫ p, (D p) ^ q ∂(ν.prod ν) = ∫ p, (D (coordSwap ε p)) ^ q ∂(ν.prod ν) := by
      have hmap : Measure.map (coordSwap ε) (ν.prod ν) = ν.prod ν := hmp_swap.map_eq
      have h1 := integral_map (f := fun p ↦ (D p) ^ q) hmp_swap.measurable.aemeasurable
        (hmap.symm ▸ hD_prod_int.aestronglyMeasurable)
      rwa [hmap] at h1
    rw [hinv]
    have hpt_rad : ∀ p : (Fin m → Ω) × (Fin m → Ω),
        (D (coordSwap ε p)) ^ q ≤ (2 : ℝ) ^ (q - 1) * ((R ε p.1) ^ q + (R ε p.2) ^ q) := by
      intro p
      have htri : D (coordSwap ε p) ≤ R ε p.1 + R ε p.2 := by
        refine Finset.sup'_le hF _ fun f hf ↦ ?_
        have hsign : ∀ j : Fin m,
            h f ((coordSwap ε p).1 j) - h f ((coordSwap ε p).2 j) =
              rademacherSign (ε j) * h f (p.1 j) - rademacherSign (ε j) * h f (p.2 j) := by
          intro j; cases hε : ε j <;> simp [coordSwap, rademacherSign, hε]; ring
        have hsum_eq : (1 / (m : ℝ)) * ∑ j : Fin m,
            (h f ((coordSwap ε p).1 j) - h f ((coordSwap ε p).2 j)) =
            ((1 / (m : ℝ)) * ∑ j : Fin m, rademacherSign (ε j) * h f (p.1 j)) -
            ((1 / (m : ℝ)) * ∑ j : Fin m, rademacherSign (ε j) * h f (p.2 j)) := by
          simp_rw [hsign, Finset.sum_sub_distrib, mul_sub]
        rw [hsum_eq]
        exact (abs_sub _ _).trans (add_le_add
          (Finset.le_sup' (f := fun g ↦
            |(1 / (m : ℝ)) * ∑ j : Fin m, rademacherSign (ε j) * h g (p.1 j)|) hf)
          (Finset.le_sup' (f := fun g ↦
            |(1 / (m : ℝ)) * ∑ j : Fin m, rademacherSign (ε j) * h g (p.2 j)|) hf))
      have hconv := (convexOn_rpow hq).2 (Set.mem_Ici.mpr (hR0 ε p.1))
        (Set.mem_Ici.mpr (hR0 ε p.2))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have hpow2 :
          (R ε p.1 + R ε p.2) ^ q ≤ (2 : ℝ) ^ (q - 1) * ((R ε p.1) ^ q + (R ε p.2) ^ q) := by
        have hhalf : ((R ε p.1 + R ε p.2) / 2) ^ q ≤ ((R ε p.1) ^ q + (R ε p.2) ^ q) / 2 := by
          simpa [smul_eq_mul, div_eq_inv_mul, add_mul, mul_add] using hconv
        rw [Real.div_rpow (add_nonneg (hR0 ε p.1) (hR0 ε p.2)) (by norm_num)] at hhalf
        have hmul := mul_le_mul_of_nonneg_left hhalf (Real.rpow_pos_of_pos zero_lt_two q).le
        rw [mul_div_cancel₀ _ (Real.rpow_pos_of_pos zero_lt_two q).ne'] at hmul
        refine hmul.trans_eq ?_
        rw [Real.rpow_sub zero_lt_two, Real.rpow_one]; ring
      exact (Real.rpow_le_rpow (hD0 _) htri hq0.le).trans hpow2
    have hcomp_int : Integrable (fun p ↦ (D (coordSwap ε p)) ^ q) (ν.prod ν) :=
      Integrable.of_bound ((hD_meas.comp hmp_swap.measurable).pow_const q).aestronglyMeasurable
        ((2 * M) ^ q) (Filter.Eventually.of_forall fun p ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (hD0 _) q)]
          exact Real.rpow_le_rpow (hD0 _) (hD_bdd _) hq0.le)
    have hrhs_int1 : Integrable (fun p : (Fin m → Ω) × (Fin m → Ω) ↦ (R ε p.1) ^ q) (ν.prod ν) :=
      (hR_int ε).comp_fst ν
    have hrhs_int2 : Integrable (fun p : (Fin m → Ω) × (Fin m → Ω) ↦ (R ε p.2) ^ q) (ν.prod ν) :=
      (hR_int ε).comp_snd ν
    have hfst : ∫ p : (Fin m → Ω) × (Fin m → Ω), (R ε p.1) ^ q ∂(ν.prod ν) =
        ∫ ξ, (R ε ξ) ^ q ∂ν := by rw [integral_prod _ hrhs_int1]; simp
    have hsnd : ∫ p : (Fin m → Ω) × (Fin m → Ω), (R ε p.2) ^ q ∂(ν.prod ν) =
        ∫ ξ, (R ε ξ) ^ q ∂ν := by rw [integral_prod _ hrhs_int2]; simp
    calc
      ∫ p, (D (coordSwap ε p)) ^ q ∂(ν.prod ν)
        ≤ ∫ p, (2 : ℝ) ^ (q - 1) * ((R ε p.1) ^ q + (R ε p.2) ^ q) ∂(ν.prod ν) :=
          integral_mono hcomp_int ((hrhs_int1.add hrhs_int2).const_mul _) hpt_rad
      _ = (2 : ℝ) ^ (q - 1) *
            ((∫ p, (R ε p.1) ^ q ∂(ν.prod ν)) + ∫ p, (R ε p.2) ^ q ∂(ν.prod ν)) := by
          rw [integral_const_mul, integral_add hrhs_int1 hrhs_int2]
      _ = (2 : ℝ) ^ (q - 1) * ((∫ ξ, (R ε ξ) ^ q ∂ν) + ∫ ξ, (R ε ξ) ^ q ∂ν) := by
          rw [hfst, hsnd]
      _ = (2 : ℝ) ^ q * ∫ ξ, (R ε ξ) ^ q ∂ν := by
          have h2 : (2 : ℝ) ^ (q - 1) * 2 = (2 : ℝ) ^ q := by
            rw [Real.rpow_sub zero_lt_two, Real.rpow_one, div_mul_cancel₀ _ two_ne_zero]
          rw [← two_mul, ← mul_assoc, h2]
  have hstep2 : ∫ p, (D p) ^ q ∂(ν.prod ν) ≤
      (2 : ℝ) ^ q * ∫ ξ, rademacherAvg (fun ε ↦ (R ε ξ) ^ q) ∂ν := by
    have havg : ∫ p, (D p) ^ q ∂(ν.prod ν) =
        rademacherAvg (m := m) (fun _ ↦ ∫ p, (D p) ^ q ∂(ν.prod ν)) :=
      (rademacherAvg_const _).symm
    rw [havg]
    calc
      rademacherAvg (m := m) (fun _ ↦ ∫ p, (D p) ^ q ∂(ν.prod ν))
        ≤ rademacherAvg (fun ε ↦ (2 : ℝ) ^ q * ∫ ξ, (R ε ξ) ^ q ∂ν) :=
          rademacherAvg_mono hswap_eq
      _ = (2 : ℝ) ^ q * rademacherAvg (fun ε ↦ ∫ ξ, (R ε ξ) ^ q ∂ν) :=
          rademacherAvg_const_mul _ _
      _ = (2 : ℝ) ^ q * ∫ ξ, rademacherAvg (fun ε ↦ (R ε ξ) ^ q) ∂ν := by
          congr 1
          simp only [rademacherAvg]
          have hsumR : ∫ ξ, (∑ ε : Fin m → Bool, (R ε ξ) ^ q) ∂ν =
              ∑ ε : Fin m → Bool, ∫ ξ, (R ε ξ) ^ q ∂ν :=
            integral_finsetSum Finset.univ fun ε _ ↦ hR_int ε
          rw [integral_const_mul, hsumR]
  exact hstep1.trans hstep2

end PaperLib.Analysis.Approximation.UniversalDiscretization
