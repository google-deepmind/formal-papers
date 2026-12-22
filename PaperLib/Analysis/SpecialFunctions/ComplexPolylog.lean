module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Basic

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.SmoothSeries
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Complex-Weight Polylogarithms and Singular Expansions

This module develops the complex-weight polylogarithm
`Complex.polylog s w = ∑' n : ℕ, w ^ (n + 1) / ((n + 1 : ℂ) ^ s)` on the open unit disc
`‖w‖ < 1`, its bridge to `TauCeti.Polylog.polylog` at integer weights `s ∈ {-1, 0, 1}`, its
termwise differentiation law `w * deriv (polylog s) w = polylog (s - 1) w`, and the DLMF 25.12.12
singular expansion of `polylog (1 - α) (Complex.exp μ)` for `1 < α`, `μ.re < 0`, and
`‖μ‖ < 2 * π`, together with a uniform `O(1)` remainder bound on compact subdiscs
`‖μ‖ ≤ R`.

## Main declarations

- `Complex.polylog`, `Complex.polylog_def`, `Complex.polylog_zero`,
  `Complex.summable_norm_polylog_term`, `Complex.summable_polylog_term`, `Complex.hasSum_polylog`:
  definition, zero value, absolute convergence, and series representation on `‖w‖ < 1`.
- `Complex.polylog_zero_weight_eq`, `Complex.polylog_zero_weight_eq_tauCeti`,
  `Complex.polylog_one_eq`, `Complex.polylog_one_eq_tauCeti`, `Complex.polylog_neg_one_eq`,
  `Complex.polylog_neg_one_eq_tauCeti`: closed forms and `TauCeti.Polylog.polylog` bridges.
- `Complex.polylog_zero_half`, `Complex.polylog_neg_one_half`,
  `Complex.polylog_neg_one_half_ne_polylog_one_half`: nontriviality and separation witnesses.
- `Complex.hasDerivAt_polylog`, `Complex.mul_deriv_polylog`, `Complex.hasDerivAt_polylog_exp`:
  complex differentiation and exponential-argument shift-by-one law.
- `Complex.polylog_one_sub_exp_eq_tsum_int`, `Complex.summable_zeta_div_factorial_mul_pow`,
  `Complex.polylog_one_sub_exp_eq_Gamma_add_tsum`,
  `Complex.exists_norm_polylog_one_sub_exp_sub_Gamma_le`: Poisson summation representation,
  power-series convergence, DLMF 25.12.12 singular expansion, and uniform remainder bound.

## References

* Ana-Maria Castravet, Luc Pirio, *Hyperlogarithmic functional equations on del Pezzo surfaces*,
  arXiv:2301.06775 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped FourierTransform Nat Real Topology

namespace Complex

/-! ### Definition, Absolute Convergence, and Integer-Weight Bridges -/

/-- The complex-weight polylogarithm `Li_s(w) = ∑' n : ℕ, w ^ (n + 1) / (n + 1 : ℂ) ^ s`,
convergent on the open unit disc `‖w‖ < 1` and totalized to `0` outside. -/
noncomputable def polylog (s w : ℂ) : ℂ :=
  ∑' n : ℕ, w ^ (n + 1) / ((n + 1 : ℂ) ^ s)

/-- Definitional unfolding of `Complex.polylog`. -/
theorem polylog_def (s w : ℂ) :
    polylog s w = ∑' n : ℕ, w ^ (n + 1) / ((n + 1 : ℂ) ^ s) := rfl

/-- Every complex-weight polylogarithm vanishes at zero. -/
@[simp, grind =]
theorem polylog_zero (s : ℂ) : polylog s 0 = 0 := by
  simp [polylog_def]

private lemma norm_polylog_term_le (s w : ℂ) (k : ℕ) (hk : -s.re ≤ (k : ℝ)) (n : ℕ) :
    ‖w ^ (n + 1) / ((n + 1 : ℂ) ^ s)‖ ≤ ((n + 1 : ℝ) ^ k) * ‖w‖ ^ (n + 1) := by
  have hn : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  rw [norm_div, norm_pow, show ((n + 1 : ℂ)) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl,
    norm_cpow_eq_rpow_re_of_pos hn, div_eq_mul_inv, ← Real.rpow_neg hn.le, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [n.cast_nonneg (α := ℝ)]
  exact (Real.rpow_le_rpow_of_exponent_le h1 hk).trans_eq (Real.rpow_natCast _ k)

/-- Absolute summability of the defining series of `Complex.polylog` on the open unit disc. -/
theorem summable_norm_polylog_term (s : ℂ) {w : ℂ} (hw : ‖w‖ < 1) :
    Summable fun n : ℕ ↦ ‖w ^ (n + 1) / ((n + 1 : ℂ) ^ s)‖ := by
  obtain ⟨k, hk⟩ := exists_nat_ge (-s.re)
  have hpow : Summable fun n : ℕ ↦ ((n + 1 : ℝ) ^ k) * ‖w‖ ^ (n + 1) := by
    have hbase : Summable fun n : ℕ ↦ (n : ℝ) ^ k * ‖w‖ ^ n :=
      summable_pow_mul_geometric_of_norm_lt_one k (by simpa using hw)
    simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 hbase
  exact hpow.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_polylog_term_le s w k hk)

/-- Summability of the defining series of `Complex.polylog` on the open unit disc. -/
theorem summable_polylog_term (s : ℂ) {w : ℂ} (hw : ‖w‖ < 1) :
    Summable fun n : ℕ ↦ w ^ (n + 1) / ((n + 1 : ℂ) ^ s) :=
  (summable_norm_polylog_term s hw).of_norm

/-- The defining series of `Complex.polylog` has sum `polylog s w` on the open unit disc. -/
theorem hasSum_polylog (s : ℂ) {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun n : ℕ ↦ w ^ (n + 1) / ((n + 1 : ℂ) ^ s)) (polylog s w) :=
  (summable_polylog_term s hw).hasSum

/-- On the open unit disc, weight-zero `Complex.polylog` equals `w / (1 - w)`. -/
theorem polylog_zero_weight_eq {w : ℂ} (hw : ‖w‖ < 1) :
    polylog 0 w = w / (1 - w) := by
  have hgeom := (hasSum_geometric_of_norm_lt_one hw).mul_left w
  have hsum : HasSum (fun n : ℕ ↦ w ^ (n + 1) / ((n + 1 : ℂ) ^ (0 : ℂ))) (w / (1 - w)) := by
    refine hgeom.congr_fun fun n ↦ ?_
    simp [pow_succ', div_eq_mul_inv]
  exact (hasSum_polylog 0 hw).unique hsum

/-- On the open unit disc, weight-zero `Complex.polylog` agrees with `TauCeti.Polylog.polylog 0`. -/
theorem polylog_zero_weight_eq_tauCeti {w : ℂ} (hw : ‖w‖ < 1) :
    polylog 0 w = TauCeti.Polylog.polylog 0 w := by
  rw [polylog_zero_weight_eq hw, TauCeti.Polylog.polylog_zero_weight]

/-- On the open unit disc, weight-one `Complex.polylog` equals `-Complex.log (1 - w)`. -/
theorem polylog_one_eq {w : ℂ} (hw : ‖w‖ < 1) :
    polylog 1 w = -Complex.log (1 - w) := by
  have hlog : HasSum (fun n : ℕ ↦ w ^ (n + 1) / ((n + 1 : ℂ) ^ (1 : ℂ)))
      (-Complex.log (1 - w)) := by
    simpa using Complex.hasSum_taylorSeries_neg_log' hw
  exact (hasSum_polylog 1 hw).unique hlog

/-- On the open unit disc, weight-one `Complex.polylog` agrees with `TauCeti.Polylog.polylog 1`. -/
theorem polylog_one_eq_tauCeti {w : ℂ} (hw : ‖w‖ < 1) :
    polylog 1 w = TauCeti.Polylog.polylog 1 w := by
  rw [polylog_one_eq hw, TauCeti.Polylog.polylog_one]

/-! ### Complex Differentiation and Exponential-Argument Shift Law -/

private lemma hasDerivAt_polylog_ball (s : ℂ) {w : ℂ} (hw : ‖w‖ < 1) :
    HasDerivAt (polylog s) (∑' n : ℕ, w ^ n / ((n + 1 : ℂ) ^ (s - 1))) w := by
  let r : ℝ := (‖w‖ + 1) / 2
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have hw_mem : w ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [r]; linarith [norm_nonneg w]
  let g : ℕ → ℂ → ℂ := fun n z ↦ z ^ (n + 1) / ((n + 1 : ℂ) ^ s)
  let g' : ℕ → ℂ → ℂ := fun n z ↦ z ^ n / ((n + 1 : ℂ) ^ (s - 1))
  obtain ⟨k, hk⟩ := exists_nat_ge (-(s - 1).re)
  let u : ℕ → ℝ := fun n ↦ ((n + 1 : ℝ) ^ k) * r ^ n
  have hu : Summable u := by
    have hnorm : ‖r‖ < 1 := by simpa [Real.norm_of_nonneg hr_pos.le] using hr_lt
    have hbase : Summable fun n : ℕ ↦ (n : ℝ) ^ k * r ^ n :=
      summable_pow_mul_geometric_of_norm_lt_one k hnorm
    have hshift : Summable fun n : ℕ ↦ ((n + 1 : ℝ) ^ k) * r ^ (n + 1) := by
      simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 hbase
    refine (hshift.mul_right r⁻¹).congr fun n ↦ ?_
    dsimp [u]
    rw [pow_succ, mul_assoc, mul_assoc, mul_inv_cancel₀ hr_pos.ne', mul_one]
  have hg : ∀ n z, z ∈ Metric.ball (0 : ℂ) r → HasDerivAt (g n) (g' n z) z := by
    intro n z _
    have hd : HasDerivAt (fun x : ℂ ↦ x ^ (n + 1) / ((n + 1 : ℂ) ^ s))
        (((n + 1 : ℂ) * z ^ n) / ((n + 1 : ℂ) ^ s)) z := by
      simpa using ((hasDerivAt_pow (n + 1) z).div_const ((n + 1 : ℂ) ^ s))
    refine hd.congr_deriv ?_
    have hn_ne : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    dsimp [g']
    rw [cpow_sub _ _ hn_ne, cpow_one, div_div_eq_mul_div]
    ring
  have hg' : ∀ n z, z ∈ Metric.ball (0 : ℂ) r → ‖g' n z‖ ≤ u n := by
    intro n z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have h1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [n.cast_nonneg (α := ℝ)]
    have hcast : ((n + 1 : ℂ)) = ((n + 1 : ℝ) : ℂ) := by push_cast; rfl
    dsimp [g', u]
    rw [norm_div, norm_pow, hcast, norm_cpow_eq_rpow_re_of_pos hn_pos, div_eq_mul_inv,
      ← Real.rpow_neg hn_pos.le, mul_comm]
    refine mul_le_mul ?_ (pow_le_pow_left₀ (norm_nonneg z) hz.le n)
      (by positivity) (by positivity)
    exact (Real.rpow_le_rpow_of_exponent_le h1 hk).trans_eq (Real.rpow_natCast _ k)
  have hg0 : Summable fun n : ℕ ↦ g n 0 := by simp [g]
  have hmain := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℂ) r).isPreconnected hg hg' (Metric.mem_ball_self hr_pos) hg0 hw_mem
  have hfun : (fun z ↦ ∑' n : ℕ, g n z) = polylog s := funext fun z ↦ (polylog_def s z).symm
  rwa [hfun] at hmain

/-- Complex differentiation of `Complex.polylog s` away from `0` on the open unit disc:
`d/dw Li_s(w) = Li_{s - 1}(w) / w`. -/
theorem hasDerivAt_polylog (s : ℂ) {w : ℂ} (hw : ‖w‖ < 1) (hw0 : w ≠ 0) :
    HasDerivAt (polylog s) (polylog (s - 1) w / w) w := by
  have h := hasDerivAt_polylog_ball s hw
  refine h.congr_deriv ?_
  have hsum := hasSum_polylog (s - 1) hw
  have hmul : w * (∑' n : ℕ, w ^ n / ((n + 1 : ℂ) ^ (s - 1))) = polylog (s - 1) w := by
    have hs : Summable fun n : ℕ ↦ w ^ n / ((n + 1 : ℂ) ^ (s - 1)) := by
      have h' := (summable_polylog_term (s - 1) hw).mul_left w⁻¹
      refine h'.congr fun n ↦ ?_
      rw [pow_succ', mul_div_assoc', inv_mul_cancel_left₀ hw0]
    rw [← hs.tsum_mul_left]
    simp_rw [mul_div_assoc', ← pow_succ']
    exact hsum.tsum_eq.symm
  rw [← hmul, mul_div_cancel_left₀ _ hw0]

/-- Repaired Euler derivative recurrence on the open unit disc:
`w * deriv (polylog s) w = polylog (s - 1) w`. -/
theorem mul_deriv_polylog (s : ℂ) {w : ℂ} (hw : ‖w‖ < 1) :
    w * deriv (polylog s) w = polylog (s - 1) w := by
  by_cases hw0 : w = 0
  · subst hw0; simp
  · rw [(hasDerivAt_polylog s hw hw0).deriv, mul_div_cancel₀ _ hw0]

/-- Exponential-argument differentiation identity for `μ.re < 0`:
`d/dμ Li_s(exp μ) = Li_{s - 1}(exp μ)`. -/
theorem hasDerivAt_polylog_exp (s : ℂ) {μ : ℂ} (hμ : μ.re < 0) :
    HasDerivAt (fun z ↦ polylog s (Complex.exp z)) (polylog (s - 1) (Complex.exp μ)) μ := by
  have hnorm : ‖Complex.exp μ‖ < 1 := by
    rw [norm_exp, Real.exp_lt_one_iff]
    exact hμ
  have hcomp := (hasDerivAt_polylog s hnorm (exp_ne_zero μ)).comp μ (hasDerivAt_exp μ)
  refine hcomp.congr_deriv ?_
  rw [div_mul_cancel₀ _ (exp_ne_zero μ)]

/-- On the open unit disc, weight-minus-one `Complex.polylog` equals `w / (1 - w) ^ 2`. -/
theorem polylog_neg_one_eq {w : ℂ} (hw : ‖w‖ < 1) :
    polylog (-1) w = w / (1 - w) ^ 2 := by
  have h01 : (0 : ℂ) - 1 = -1 := by norm_num
  rw [← h01, ← mul_deriv_polylog 0 hw]
  have hderiv : deriv (polylog 0) w = 1 / (1 - w) ^ 2 := by
    have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using hw
    have hcongr : polylog 0 =ᶠ[𝓝 w] fun z : ℂ ↦ z / (1 - z) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hw_ball] with z hz
      exact polylog_zero_weight_eq (by simpa [Metric.mem_ball, dist_zero_right] using hz)
    have hw1 : (1 : ℂ) - w ≠ 0 := by
      intro h
      have : w = 1 := (sub_eq_zero.mp h).symm
      subst this
      simp at hw
    have hd : HasDerivAt (fun z : ℂ ↦ z / (1 - z)) (1 / (1 - w) ^ 2) w := by
      have h := (hasDerivAt_id w).div ((hasDerivAt_const w (1 : ℂ)).sub (hasDerivAt_id w)) hw1
      refine h.congr_deriv ?_
      dsimp; ring
    rw [hcongr.deriv_eq, hd.deriv]
  rw [hderiv]
  ring

/-- On the open unit disc, weight-minus-one `Complex.polylog` agrees with
`TauCeti.Polylog.polylog (-1)`. -/
theorem polylog_neg_one_eq_tauCeti {w : ℂ} (hw : ‖w‖ < 1) :
    polylog (-1) w = TauCeti.Polylog.polylog (-1) w := by
  have hw1 : w ≠ 1 := by
    intro h
    subst h
    simp at hw
  have htau : TauCeti.Polylog.polylog (-1) w = w / (1 - w) ^ 2 := by
    have h := TauCeti.Polylog.polylog_neg_nat_succ 0 w
    simp only [zero_add, Nat.cast_one, Nat.cast_zero, neg_zero] at h
    rw [h, (TauCeti.Polylog.hasDerivAt_polylog_zero_weight hw1).deriv, mul_one_div]
  rw [polylog_neg_one_eq hw, htau]

/-- Nontriviality witness for weight zero at `1 / 2`: `polylog 0 (1 / 2) = 1`. -/
theorem polylog_zero_half : polylog 0 (1 / 2) = 1 := by
  rw [polylog_zero_weight_eq (by norm_num)]
  norm_num

/-- Nontriviality witness for weight `-1` at `1 / 2`: `polylog (-1) (1 / 2) = 2`. -/
theorem polylog_neg_one_half : polylog (-1) (1 / 2) = 2 := by
  rw [polylog_neg_one_eq (by norm_num)]
  norm_num

/-- Separation witness showing distinct weights yield distinct values at `1 / 2`:
`polylog (-1) (1 / 2) ≠ polylog 1 (1 / 2)`. -/
theorem polylog_neg_one_half_ne_polylog_one_half :
    polylog (-1) (1 / 2) ≠ polylog 1 (1 / 2) := by
  rw [polylog_neg_one_half, polylog_one_eq (by norm_num)]
  intro h
  have hre := congrArg Complex.re h
  have h12 : (1 - (1 / 2 : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [h12, ← ofReal_log (by norm_num)] at hre
  norm_num at hre
  have hlog : -Real.log (1 / 2 : ℝ) = Real.log 2 := by
    rw [one_div, Real.log_inv, neg_neg]
  rw [hlog] at hre
  have hlt : Real.log 2 < 2 := (Real.log_le_sub_one_of_pos zero_lt_two).trans_lt (by norm_num)
  linarith

/-! ### Poisson Summation and DLMF 25.12.12 Singular Expansion -/

private lemma integral_Ioi_cpow_mul_exp_neg_mul_aux {z c : ℂ} (hz : 0 < z.re) (hc : 0 < c.re) :
    ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (z - 1) * Complex.exp (-c * (t : ℂ)) =
      c ^ (-z) * Complex.Gamma z := by
  let Ω : Set ℂ := {w : ℂ | 0 < w.re}
  let F : ℂ → ℂ := fun w ↦
    ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (z - 1) * Complex.exp (-w * (t : ℂ))
  let G : ℂ → ℂ := fun w ↦ w ^ (-z) * Complex.Gamma z
  have hΩ_open : IsOpen Ω := isOpen_lt continuous_const Complex.continuous_re
  have hΩ_conv : Convex ℝ Ω := by
    intro x hx y hy a b ha hb hab
    change 0 < (a • x + b • y).re
    have hx' : 0 < x.re := hx
    have hy' : 0 < y.re := hy
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb' : b = 1 := by linarith
      subst hb'; simpa using hy'
    · have h1 : 0 < a * x.re := mul_pos ha' hx'
      have h2 : 0 ≤ b * y.re := mul_nonneg hb hy'.le
      linarith
  have hF_diff : DifferentiableOn ℂ F Ω := by
    intro w₀ hw₀
    have hw₀' : 0 < w₀.re := hw₀
    set δ : ℝ := w₀.re / 2
    have hδ : 0 < δ := half_pos hw₀'
    have hball : Metric.ball w₀ δ ∈ 𝓝 w₀ := Metric.ball_mem_nhds w₀ hδ
    have hF_meas : ∀ᶠ w in 𝓝 w₀, AEStronglyMeasurable
        (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) * Complex.exp (-w * (t : ℂ)))
        (volume.restrict (Ioi 0)) :=
      Eventually.of_forall fun w ↦ by
        refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
        have hcp : ContinuousAt (fun x : ℝ ↦ (x : ℂ) ^ (z - 1)) t :=
          Complex.continuousAt_ofReal_cpow_const t (z - 1) (Or.inr (ne_of_gt ht))
        exact (hcp.mul (by fun_prop)).continuousWithinAt
    have hF_int : Integrable (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) * Complex.exp (-w₀ * (t : ℂ)))
        (volume.restrict (Ioi 0)) := by
      refine (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := z.re) (r := w₀.re)
        hz hw₀').mono' hF_meas.self_of_nhds ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [mem_Ioi] at ht
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re,
        Complex.norm_exp, show (-w₀ * (t : ℂ)).re = -w₀.re * t by simp, neg_mul]
    have hF'_meas : AEStronglyMeasurable
        (fun t : ℝ ↦ -(t : ℂ) * ((t : ℂ) ^ (z - 1) * Complex.exp (-w₀ * (t : ℂ))))
        (volume.restrict (Ioi 0)) := by
      refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
      have hcp : ContinuousAt (fun x : ℝ ↦ (x : ℂ) ^ (z - 1)) t :=
        Complex.continuousAt_ofReal_cpow_const t (z - 1) (Or.inr (ne_of_gt ht))
      exact (((by fun_prop : Continuous fun x : ℝ ↦ -(x : ℂ)).continuousAt).mul
        (hcp.mul (by fun_prop))).continuousWithinAt
    have hbound_int : Integrable (fun t : ℝ ↦ t ^ ((z.re + 1) - 1) * Real.exp (-(δ * t)))
        (volume.restrict (Ioi 0)) :=
      TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith) hδ
    have hbound : ∀ᵐ t : ℝ ∂(volume.restrict (Ioi 0)), ∀ w ∈ Metric.ball w₀ δ,
        ‖-(t : ℂ) * ((t : ℂ) ^ (z - 1) * Complex.exp (-w * (t : ℂ)))‖ ≤
          t ^ ((z.re + 1) - 1) * Real.exp (-(δ * t)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w hw
      rw [mem_Ioi] at ht
      have hw_re : δ ≤ w.re := by
        have hdist : ‖w - w₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        have hre : |w.re - w₀.re| < δ := (Complex.abs_re_le_norm (w - w₀)).trans_lt hdist
        have hlo : -δ < w.re - w₀.re := (abs_lt.mp hre).1
        dsimp only [δ] at hlo ⊢
        linarith
      rw [add_sub_cancel_right, norm_mul, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg ht.le, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht,
        Complex.sub_re, Complex.one_re, Complex.norm_exp,
        show (-w * (t : ℂ)).re = -w.re * t by simp, ← mul_assoc,
        show t * t ^ (z.re - 1) = t ^ z.re by
          rw [show z.re = 1 + (z.re - 1) by ring, Real.rpow_add ht, Real.rpow_one]; ring_nf]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
        (Real.rpow_nonneg ht.le _)
    have hderiv : ∀ᵐ t : ℝ ∂(volume.restrict (Ioi 0)), ∀ w ∈ Metric.ball w₀ δ,
        HasDerivAt (fun u : ℂ ↦ (t : ℂ) ^ (z - 1) * Complex.exp (-u * (t : ℂ)))
          (-(t : ℂ) * ((t : ℂ) ^ (z - 1) * Complex.exp (-w * (t : ℂ)))) w := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ w _
      have h1 : HasDerivAt (fun u : ℂ ↦ -u * (t : ℂ)) (-(t : ℂ)) w := by
        simpa using (hasDerivAt_id w).neg.mul_const (t : ℂ)
      exact ((Complex.hasDerivAt_exp _).comp w h1 |>.const_mul ((t : ℂ) ^ (z - 1))).congr_deriv
        (by ring)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F' := fun w t ↦ -(t : ℂ) * ((t : ℂ) ^ (z - 1) * Complex.exp (-w * (t : ℂ))))
      hball hF_meas hF_int hF'_meas hbound hbound_int hderiv).2.differentiableAt
      |>.differentiableWithinAt
  have hG_diff : DifferentiableOn ℂ G Ω := fun w hw ↦
    (((hasDerivAt_id w).cpow_const (Or.inl hw)).mul_const (Complex.Gamma z)).differentiableAt
      |>.differentiableWithinAt
  have hEq_pos : ∀ r : ℝ, 0 < r → F (r : ℂ) = G (r : ℂ) := fun r hr ↦ by
    dsimp only [F, G]
    have h1 := Complex.integral_cpow_mul_exp_neg_mul_Ioi hz hr
    have hrew : (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) * Complex.exp (-(r : ℂ) * (t : ℂ))) =
        fun t : ℝ ↦ (t : ℂ) ^ (z - 1) * Complex.exp (-((r : ℂ) * (t : ℂ))) := by
      ext t; ring_nf
    rw [hrew, h1]
    congr 1
    rw [one_div, ← Complex.ofReal_inv, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr
      (inv_ne_zero hr.ne')), Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'),
      ← Complex.ofReal_log (inv_nonneg.mpr hr.le), ← Complex.ofReal_log hr.le, Real.log_inv]
    push_cast; ring_nf
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), F w = G w := by
    rw [frequently_iff]
    intro U hU
    rw [mem_nhdsWithin] at hU
    obtain ⟨V, hV_open, h1V, hVU⟩ := hU
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hV_open 1 h1V
    refine ⟨((1 + ε / 2 : ℝ) : ℂ), hVU ⟨hball ?_, ?_⟩, hEq_pos _ (by linarith)⟩
    · rw [Metric.mem_ball, dist_eq_norm,
        show ((1 + ε / 2 : ℝ) : ℂ) - 1 = ((ε / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    · intro hEq
      have := congrArg Complex.re hEq
      simp at this
      linarith
  have h1mem : (1 : ℂ) ∈ Ω := by change (0 : ℝ) < (1 : ℂ).re; simp
  exact AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    (hF_diff.analyticOnNhd hΩ_open) (hG_diff.analyticOnNhd hΩ_open)
    hΩ_conv.isPreconnected h1mem hfreq hc

private lemma summable_poisson_terms {α : ℝ} (hα : 1 < α) (μ : ℂ) :
    Summable fun m : ℤ ↦
      Complex.Gamma (α : ℂ) *
        (-μ + 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) ^ (-(α : ℂ)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hmain : (fun m : ℤ ↦ Complex.Gamma (α : ℂ) *
      (-μ + 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) ^ (-(α : ℂ))) =O[cofinite]
      fun m : ℤ ↦ |(m : ℝ)| ^ (-α) := by
    refine Asymptotics.isBigO_iff.2 ⟨‖Complex.Gamma (α : ℂ)‖ * Real.pi ^ (-α), ?_⟩
    let M : ℕ := Nat.ceil (‖μ‖ / Real.pi) + 1
    have hcof : ∀ᶠ m : ℤ in cofinite, (M : ℝ) ≤ |(m : ℝ)| := by
      rw [Filter.eventually_iff, Filter.mem_cofinite]
      refine (Set.finite_Ioo (-(M : ℤ) : ℤ) (M : ℤ)).subset fun m hm ↦ ?_
      have hlt : |(m : ℝ)| < (M : ℝ) := by simpa using hm
      have hlt' : -(M : ℝ) < (m : ℝ) ∧ (m : ℝ) < (M : ℝ) := abs_lt.mp hlt
      exact ⟨by exact_mod_cast hlt'.1, by exact_mod_cast hlt'.2⟩
    filter_upwards [hcof] with m hm
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by dsimp [M]; norm_cast; omega
    have hm_pos : 0 < |(m : ℝ)| := lt_of_lt_of_le zero_lt_one (hM1.trans hm)
    have hm_bound : ‖μ‖ ≤ Real.pi * |(m : ℝ)| := by
      have hceil : ‖μ‖ / Real.pi ≤ (M : ℝ) := by
        dsimp [M]
        exact (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
      have := (div_le_iff₀ hpi).1 (hceil.trans hm)
      simpa [mul_comm] using this
    have hnorm_ge :
        Real.pi * |(m : ℝ)| ≤ ‖-μ + 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)‖ := by
      have h2m : ‖2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)‖ = 2 * Real.pi * |(m : ℝ)| := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg hpi.le, Complex.norm_I, mul_one, Complex.norm_intCast]
      have htri := norm_add_le (-μ + 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) μ
      have hadd : (-μ + 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) + μ =
          2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) := by ring
      rw [hadd, h2m] at htri
      linarith
    rw [norm_mul, ← ofReal_neg, norm_cpow_real, Real.norm_of_nonneg (by positivity)]
    have hrpow : ‖-μ + 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)‖ ^ (-α) ≤
        (Real.pi * |(m : ℝ)|) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos (mul_pos hpi hm_pos) hnorm_ge (by linarith)
    rw [Real.mul_rpow hpi.le hm_pos.le] at hrpow
    calc
      ‖Complex.Gamma (α : ℂ)‖ *
          ‖-μ + 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)‖ ^ (-α)
          ≤ ‖Complex.Gamma (α : ℂ)‖ * (Real.pi ^ (-α) * |(m : ℝ)| ^ (-α)) :=
        mul_le_mul_of_nonneg_left hrpow (norm_nonneg _)
      _ = ‖Complex.Gamma (α : ℂ)‖ * Real.pi ^ (-α) * |(m : ℝ)| ^ (-α) := by ring
  exact summable_of_isBigO (Real.summable_abs_int_rpow hα) hmain

/-- Poisson summation representation of `polylog (1 - α) (Complex.exp μ)` valid for all
`1 < α` and `μ.re < 0`. -/
theorem polylog_one_sub_exp_eq_tsum_int {α : ℝ} (hα : 1 < α) {μ : ℂ} (hμ : μ.re < 0) :
    polylog (1 - (α : ℂ)) (Complex.exp μ) =
      ∑' m : ℤ, Complex.Gamma (α : ℂ) *
        (-μ + 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) ^ (-(α : ℂ)) := by
  let g : ℝ → ℂ := fun x ↦ (((max x 0 : ℝ) ^ (α - 1) : ℝ) : ℂ) * Complex.exp (μ * x)
  have hg_cont : Continuous g := by
    have hpow : Continuous fun x : ℝ ↦ (max x 0 : ℝ) ^ (α - 1) :=
      (continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr (by linarith)
    exact (continuous_ofReal.comp hpow).mul (Complex.continuous_exp.comp
      (continuous_const.mul continuous_ofReal))
  have hg_nonpos : ∀ x : ℝ, x ≤ 0 → g x = 0 := fun x hx ↦ by
    simp [g, max_eq_right hx, Real.zero_rpow (by linarith : α - 1 ≠ 0)]
  have hg_pos : ∀ x : ℝ, 0 < x → g x = (x : ℂ) ^ ((α : ℂ) - 1) * Complex.exp (μ * x) :=
    fun x hx ↦ by
      dsimp [g]
      rw [max_eq_left hx.le, Complex.ofReal_cpow hx.le]
      push_cast; rfl
  have hg_bigO : g =O[cocompact ℝ] fun x : ℝ ↦ |x| ^ (-α) := by
    rw [cocompact_eq_atBot_atTop, Asymptotics.isBigO_sup]
    constructor
    · refine Asymptotics.isBigO_iff.2 ⟨1, ?_⟩
      filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
      simp [hg_nonpos x hx]
    · refine Asymptotics.isBigO_iff.2 ⟨1, ?_⟩
      have hlim := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * α - 1) (-μ.re)
        (neg_pos.mpr hμ)
      filter_upwards [hlim.eventually (eventually_le_nhds zero_lt_one),
        eventually_ge_atTop (1 : ℝ)] with x hx_exp hx1
      have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
      rw [hg_pos x hx0, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.sub_re,
        Complex.ofReal_re, Complex.one_re, Complex.norm_exp,
        show (μ * (x : ℂ)).re = μ.re * x by simp, Real.norm_of_nonneg (by positivity),
        abs_of_pos hx0, one_mul]
      have hsplit : x ^ (α - 1) = x ^ (-α) * x ^ (2 * α - 1) := by
        rw [← Real.rpow_add hx0]
        congr 1; ring
      rw [hsplit, mul_assoc]
      calc
        x ^ (-α) * (x ^ (2 * α - 1) * Real.exp (μ.re * x))
            ≤ x ^ (-α) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          simpa [neg_mul] using hx_exp
        _ = x ^ (-α) := mul_one _
  have hFour : ∀ m : ℤ, 𝓕 g (m : ℝ) = Complex.Gamma (α : ℂ) *
      (-μ + 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) ^ (-(α : ℂ)) := by
    intro m
    rw [Real.fourier_real_eq_integral_exp_smul]
    simp_rw [smul_eq_mul]
    have hset : ∫ v : ℝ, Complex.exp (↑(-2 * Real.pi * v * (m : ℝ)) * Complex.I) * g v =
        ∫ v : ℝ in Ioi 0,
          Complex.exp (↑(-2 * Real.pi * v * (m : ℝ)) * Complex.I) * g v := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv ↦ ?_).symm
      rw [mem_Ioi, not_lt] at hv
      rw [hg_nonpos v hv, mul_zero]
    rw [hset]
    let c : ℂ := -μ + 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)
    have hc_re : 0 < c.re := by simp [c, hμ]
    have hcongr : Set.EqOn
        (fun v : ℝ ↦ Complex.exp (↑(-2 * Real.pi * v * (m : ℝ)) * Complex.I) * g v)
        (fun v : ℝ ↦ (v : ℂ) ^ ((α : ℂ) - 1) * Complex.exp (-c * (v : ℂ))) (Ioi 0) := by
      intro v hv
      rw [mem_Ioi] at hv
      dsimp only
      rw [hg_pos v hv, mul_left_comm, ← Complex.exp_add]
      congr 2
      simp only [c, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat,
        Complex.ofReal_intCast]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_Ioi_cpow_mul_exp_neg_mul_aux (by simpa using zero_lt_one.trans hα) hc_re,
      mul_comm]
  have hsum_F : Summable fun m : ℤ ↦ 𝓕 g (m : ℝ) := by
    simpa only [hFour] using summable_poisson_terms hα μ
  have hpoisson := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hg_cont hα hg_bigO hsum_F 0
  simp only [zero_add, AddCircle.coe_zero, AddCircle.fourier_eval_zero, mul_one, hFour] at hpoisson
  rw [← hpoisson]
  have hterm : ∀ n : ℕ, g ((n + 1 : ℕ) : ℝ) =
      (Complex.exp μ) ^ (n + 1) / ((n + 1 : ℂ) ^ (1 - (α : ℂ))) := by
    intro n
    have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    rw [hg_pos _ (by exact_mod_cast hn_pos)]
    push_cast
    rw [← exp_natCast_mul,
      show (↑(n + 1) : ℂ) * μ = μ * (↑n + 1 : ℂ) by push_cast; ring,
      show (α : ℂ) - 1 = -(1 - (α : ℂ)) by ring, cpow_neg, inv_mul_eq_div]
  have hsum_succ : Summable fun n : ℕ ↦ g ((n + 1 : ℕ) : ℝ) := by
    have hnorm : ‖Complex.exp μ‖ < 1 := by rw [norm_exp, Real.exp_lt_one_iff]; exact hμ
    exact (summable_polylog_term (1 - (α : ℂ)) hnorm).congr fun n ↦ by
      simpa [Nat.cast_add, Nat.cast_one] using (hterm n).symm
  have hsum_nat : Summable fun n : ℕ ↦ g (n : ℤ) :=
    (summable_nat_add_iff 1).1 (by simpa [Nat.cast_add, Nat.cast_one] using hsum_succ)
  have hneg_pt : ∀ n : ℕ, g ((-(n + 1 : ℤ) : ℤ) : ℝ) = 0 := fun n ↦
    hg_nonpos _ (by push_cast; linarith [n.cast_nonneg (α := ℝ)])
  have hsum_neg : Summable fun n : ℕ ↦ g ((-(n + 1 : ℤ) : ℤ) : ℝ) := by
    simp_rw [hneg_pt]
    exact summable_zero
  rw [tsum_of_nat_of_neg_add_one hsum_nat hsum_neg, hsum_nat.tsum_eq_zero_add]
  have hneg0 : ∑' n : ℕ, g ((-(n + 1 : ℤ) : ℤ) : ℝ) = 0 := by
    rw [tsum_congr hneg_pt, tsum_zero]
  have hg0 : g (((0 : ℕ) : ℤ) : ℝ) = 0 := by simpa using hg_nonpos 0 le_rfl
  rw [hneg0, hg0, zero_add, add_zero, polylog_def]
  refine tsum_congr fun n ↦ ?_
  simpa [Nat.cast_add, Nat.cast_one] using (hterm n).symm

private lemma mul_cpow_of_arg_add_mem {x y z : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (harg : x.arg + y.arg ∈ Set.Ioc (-Real.pi) Real.pi) :
    (x * y) ^ z = x ^ z * y ^ z := by
  rw [cpow_def_of_ne_zero (mul_ne_zero hx hy), log_mul hx hy harg, add_mul, exp_add,
    ← cpow_def_of_ne_zero hx, ← cpow_def_of_ne_zero hy]

private lemma one_add_ne_zero_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) : 1 + z ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [add_re, one_re, zero_re] at hre
  have := (Complex.abs_re_le_norm z).trans_lt hz
  linarith [abs_lt.mp this]

private lemma arg_one_add_mem_Ioo {z : ℂ} (hz : ‖z‖ < 1) :
    (1 + z).arg ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  have hre : 0 < (1 + z).re := by
    simp only [add_re, one_re]
    have := (Complex.abs_re_le_norm z).trans_lt hz
    linarith [abs_lt.mp this]
  exact abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre))

private lemma hasSum_one_add_cpow {a z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ ↦ Ring.choose a k * z ^ k) ((1 + z) ^ a) := by
  have hz_ball : z ∈ Metric.eball (0 : ℂ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal, Metric.mem_ball, dist_zero_right]
    exact hz
  simpa [binomialSeries, FormalMultilinearSeries.coeff_ofScalars, mul_comm] using
    (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := a)).hasSum hz_ball

private lemma I_cpow_mul_add_neg_I_cpow (α : ℝ) (k : ℕ) :
    Complex.I ^ (-(α : ℂ)) * Complex.I ^ k + (-Complex.I) ^ (-(α : ℂ)) * (-Complex.I) ^ k =
      2 * Complex.cos (((k : ℂ) - (α : ℂ)) * (Real.pi : ℂ) / 2) := by
  have hI : Complex.I ≠ 0 := I_ne_zero
  have hnI : -Complex.I ≠ 0 := neg_ne_zero.mpr I_ne_zero
  rw [← cpow_natCast Complex.I k, ← cpow_natCast (-Complex.I) k, ← cpow_add _ _ hI,
    ← cpow_add _ _ hnI, cpow_def_of_ne_zero hI, cpow_def_of_ne_zero hnI, log_I, log_neg_I]
  set θ : ℂ := ((k : ℂ) - (α : ℂ)) * (Real.pi : ℂ) / 2
  have h1 : ((Real.pi : ℂ) / 2 * Complex.I) * (-(α : ℂ) + (k : ℂ)) = θ * Complex.I := by
    dsimp [θ]; ring
  have h2 : (-((Real.pi : ℂ) / 2) * Complex.I) * (-(α : ℂ) + (k : ℂ)) = -θ * Complex.I := by
    dsimp [θ]; ring
  rw [h1, h2, ← cos_add_sin_I θ, ← cos_add_sin_I (-θ), cos_neg, sin_neg]
  ring

private lemma neg_one_pow_mul_cos_sub (α : ℝ) (k : ℕ) :
    (-1 : ℂ) ^ k * Complex.cos (((k : ℂ) - (α : ℂ)) * (Real.pi : ℂ) / 2) =
      Complex.cos ((Real.pi : ℂ) * ((α : ℂ) + (k : ℂ)) / 2) := by
  have hper : ∀ (z : ℂ) (n : ℕ),
      Complex.cos (z + (n : ℂ) * Real.pi) = (-1 : ℂ) ^ n * Complex.cos z := by
    intro z n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, cos_add_pi, ih, pow_succ']
      ring
  have harg : (((k : ℂ) - (α : ℂ)) * (Real.pi : ℂ) / 2) =
      -((Real.pi : ℂ) * ((α : ℂ) + (k : ℂ)) / 2) + (k : ℂ) * Real.pi := by ring
  rw [harg, hper, cos_neg, ← mul_assoc, ← mul_pow, show (-1 : ℂ) * (-1) = 1 by norm_num,
    one_pow, one_mul]

private lemma Gamma_mul_choose_neg {α : ℝ} (hα : 0 < α) (k : ℕ) :
    Complex.Gamma (α : ℂ) * Ring.choose (-(α : ℂ)) k =
      (-1 : ℂ) ^ k * Complex.Gamma ((α : ℂ) + k) / (k.factorial : ℂ) := by
  have hne : ∀ m : ℕ, (α : ℂ) ≠ -m := fun m hm ↦ by
    have hre := congrArg Complex.re hm
    simp only [ofReal_re, neg_re, natCast_re] at hre
    linarith [m.cast_nonneg (α := ℝ)]
  have hΓ_ne : Complex.Gamma (α : ℂ) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simpa using hα)
  have hk_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hmult : (k.factorial : ℂ) * Ring.multichoose (α : ℂ) k =
      Complex.Gamma ((α : ℂ) + k) / Complex.Gamma (α : ℂ) := by
    rw [← nsmul_eq_mul, Ring.factorial_nsmul_multichoose_eq_ascPochhammer,
      Polynomial.ascPochhammer_smeval_cast, Polynomial.ascPochhammer_smeval_eq_eval,
      Complex.Gamma_add_nat_div_Gamma_eq (α : ℂ) hne]
  rw [Ring.choose_neg', Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow]
  apply mul_right_cancel₀ hk_ne
  calc
    (Complex.Gamma (α : ℂ) * ((-1 : ℂ) ^ k * Ring.multichoose (α : ℂ) k)) *
        (k.factorial : ℂ)
        = Complex.Gamma (α : ℂ) * (-1 : ℂ) ^ k *
            ((k.factorial : ℂ) * Ring.multichoose (α : ℂ) k) := by ring
    _ = Complex.Gamma (α : ℂ) * (-1 : ℂ) ^ k *
          (Complex.Gamma ((α : ℂ) + k) / Complex.Gamma (α : ℂ)) := by rw [hmult]
    _ = (-1 : ℂ) ^ k * Complex.Gamma ((α : ℂ) + k) := by
      rw [mul_comm (Complex.Gamma (α : ℂ)) ((-1 : ℂ) ^ k), mul_assoc,
        mul_div_cancel₀ _ hΓ_ne]
    _ = ((-1 : ℂ) ^ k * Complex.Gamma ((α : ℂ) + k) / (k.factorial : ℂ)) *
          (k.factorial : ℂ) := by
      rw [div_mul_cancel₀ _ hk_ne]

private lemma summable_Gamma_add_div_factorial_mul_pow {α q0 : ℝ} (hα : 0 < α)
    (hq0_nn : 0 ≤ q0) (hq0_lt : q0 < 1) :
    Summable fun k : ℕ ↦ Real.Gamma (α + k) / (k.factorial : ℝ) * q0 ^ k := by
  let q : ℝ := (1 + q0) / 2
  have hq_pos : 0 < q := by dsimp [q]; linarith
  have hq0_lt_q : q0 < q := by dsimp [q]; linarith
  have hq_lt : q < 1 := by dsimp [q]; linarith
  let K : ℕ := Nat.ceil ((α - 1) * q0 / (q - q0))
  let a : ℕ → ℝ := fun k ↦ Real.Gamma (α + k) / (k.factorial : ℝ) * q0 ^ k
  have ha_nn : ∀ k : ℕ, 0 ≤ a k := fun k ↦ by
    dsimp [a]
    refine mul_nonneg (div_nonneg ?_ (by positivity)) (pow_nonneg hq0_nn k)
    exact (Real.Gamma_pos_of_pos (by linarith [k.cast_nonneg (α := ℝ)])).le
  have ha_step : ∀ k : ℕ, K ≤ k → a (k + 1) ≤ q * a k := by
    intro k hk
    have hk_ge : (α - 1) * q0 / (q - q0) ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hk)
    have hmul : (α - 1) * q0 ≤ (q - q0) * (k : ℝ) := by
      nlinarith [(div_le_iff₀ (sub_pos.2 hq0_lt_q)).1 hk_ge]
    have hratio : (α + k) * q0 ≤ q * (k + 1) := by nlinarith
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hle : ((α + k) / ((k : ℝ) + 1)) * q0 ≤ q := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hk1_pos]
      exact hratio
    have hrec : a (k + 1) = ((α + k) / ((k : ℝ) + 1)) * q0 * a k := by
      dsimp [a]
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc,
        Real.Gamma_add_one (by linarith [k.cast_nonneg (α := ℝ)]),
        Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ']
      field_simp [Nat.factorial_ne_zero k]
    rw [hrec]
    exact mul_le_mul_of_nonneg_right hle (ha_nn k)
  have ha_tail : ∀ j : ℕ, a (K + j) ≤ a K * q ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← add_assoc, pow_succ, ← mul_assoc, mul_comm (a K * q ^ j) q]
      exact (ha_step (K + j) (Nat.le_add_right K j)).trans
        (mul_le_mul_of_nonneg_left ih hq_pos.le)
  refine (summable_nat_add_iff K).1 ?_
  have hgeom := (summable_geometric_of_lt_one hq_pos.le hq_lt).mul_left (a K)
  exact hgeom.of_nonneg_of_le
    (fun j ↦ by rw [Nat.add_comm j K]; exact ha_nn (K + j))
    (fun j ↦ by rw [Nat.add_comm j K]; exact ha_tail j)

private lemma summable_norm_zeta_div_factorial_mul_rpow {α r : ℝ} (hα : 1 < α) (hr0 : 0 ≤ r)
    (hr : r < 2 * Real.pi) :
    Summable fun k : ℕ ↦
      ‖riemannZeta (1 - (α : ℂ) - k) / (k.factorial : ℂ)‖ * r ^ k := by
  have hpi : 0 < Real.pi := Real.pi_pos
  let q0 : ℝ := r / (2 * Real.pi)
  have hq0_nn : 0 ≤ q0 := div_nonneg hr0 (by positivity)
  have hq0_lt : q0 < 1 := (div_lt_one (by positivity)).2 hr
  have hsum_a := summable_Gamma_add_div_factorial_mul_pow (zero_lt_one.trans hα) hq0_nn hq0_lt
  let Z0 : ℝ := ∑' n : ℕ, (n + 1 : ℝ) ^ (-α)
  have hZ0 : ∀ k : ℕ, ‖riemannZeta ((α : ℂ) + k)‖ ≤ Z0 := fun k ↦ by
    have hre : 1 < ((α : ℂ) + k).re := by
      simp only [add_re, ofReal_re, natCast_re]; linarith [k.cast_nonneg (α := ℝ)]
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hre]
    have hsum_Z : Summable fun n : ℕ ↦ (n + 1 : ℝ) ^ (-α) := by
      have hb : Summable fun n : ℕ ↦ ((n : ℝ) ^ (-α)) := by
        simpa [Real.rpow_neg (Nat.cast_nonneg _), one_div] using Real.summable_nat_rpow_inv.2 hα
      simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 hb
    have hle_term : ∀ n : ℕ,
        ‖1 / ((n + 1 : ℂ) ^ ((α : ℂ) + k))‖ ≤ (n + 1 : ℝ) ^ (-α) := fun n ↦ by
      have hn : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      rw [norm_div, norm_one, show ((n + 1 : ℂ)) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl,
        norm_cpow_eq_rpow_re_of_pos hn, add_re, ofReal_re, natCast_re, one_div,
        ← Real.rpow_neg hn.le]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [n.cast_nonneg (α := ℝ)])
        (by linarith [k.cast_nonneg (α := ℝ)])
    have hsum_k : Summable fun n : ℕ ↦ ‖1 / ((n + 1 : ℂ) ^ ((α : ℂ) + k))‖ :=
      hsum_Z.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_term
    exact (norm_tsum_le_tsum_norm hsum_k).trans (Summable.tsum_le_tsum hle_term hsum_k hsum_Z)
  refine (hsum_a.mul_left (2 * (2 * Real.pi) ^ (-α) * Z0)).of_nonneg_of_le
    (fun k ↦ by positivity) fun k ↦ ?_
  have hs_nat : ∀ n : ℕ, (α : ℂ) + k ≠ -n := fun n hn ↦ by
    have := congrArg Complex.re hn
    simp only [add_re, ofReal_re, natCast_re, neg_re] at this
    linarith [k.cast_nonneg (α := ℝ), n.cast_nonneg (α := ℝ)]
  have hs_one : (α : ℂ) + k ≠ 1 := fun h1 ↦ by
    have := congrArg Complex.re h1
    simp only [add_re, ofReal_re, natCast_re, one_re] at this
    linarith [k.cast_nonneg (α := ℝ)]
  have hfe := riemannZeta_one_sub hs_nat hs_one
  have hsub_eq : (1 - (α : ℂ) - k) = 1 - ((α : ℂ) + k) := by ring
  rw [hsub_eq, hfe, norm_div, Complex.norm_natCast]
  have h2pi_norm : ‖(2 * (2 * (Real.pi : ℂ)) ^ (-((α : ℂ) + k)))‖ =
      2 * (2 * Real.pi) ^ (-α) * (2 * Real.pi) ^ (-(k : ℝ)) := by
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    rw [norm_mul, Complex.norm_ofNat, show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by
      push_cast; rfl,
      show -((α : ℂ) + k) = ((-(α + k) : ℝ) : ℂ) by push_cast; ring,
      norm_cpow_eq_rpow_re_of_pos h2pi_pos, ofReal_re, neg_add, Real.rpow_add h2pi_pos,
      mul_assoc]
  have hΓ_norm : ‖Complex.Gamma ((α : ℂ) + k)‖ = Real.Gamma (α + k) := by
    rw [show (α : ℂ) + k = ((α + k : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal,
      Complex.norm_real, Real.norm_of_nonneg
        (Real.Gamma_pos_of_pos (by linarith [k.cast_nonneg (α := ℝ)])).le]
  have hcos_norm : ‖Complex.cos ((Real.pi : ℂ) * ((α : ℂ) + k) / 2)‖ ≤ 1 := by
    rw [show (Real.pi : ℂ) * ((α : ℂ) + k) / 2 = ((Real.pi * (α + k) / 2 : ℝ) : ℂ) by
      push_cast; ring, ← Complex.ofReal_cos, Complex.norm_real]
    exact Real.abs_cos_le_one _
  rw [norm_mul, norm_mul, norm_mul, h2pi_norm, hΓ_norm]
  have hpow_eq : (2 * Real.pi) ^ (-(k : ℝ)) * r ^ k = q0 ^ k := by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, inv_mul_eq_div, div_pow]
  calc
    2 * (2 * Real.pi) ^ (-α) * (2 * Real.pi) ^ (-(k : ℝ)) * Real.Gamma (α + k) *
        ‖Complex.cos ((Real.pi : ℂ) * ((α : ℂ) + k) / 2)‖ *
        ‖riemannZeta ((α : ℂ) + k)‖ / (k.factorial : ℝ) * r ^ k
        ≤ 2 * (2 * Real.pi) ^ (-α) * (2 * Real.pi) ^ (-(k : ℝ)) * Real.Gamma (α + k) *
            1 * Z0 / (k.factorial : ℝ) * r ^ k := by
          gcongr
          exact hZ0 k
    _ = 2 * (2 * Real.pi) ^ (-α) * Z0 *
          (Real.Gamma (α + k) / (k.factorial : ℝ) * ((2 * Real.pi) ^ (-(k : ℝ)) * r ^ k)) := by
          ring
    _ = 2 * (2 * Real.pi) ^ (-α) * Z0 * (Real.Gamma (α + k) / (k.factorial : ℝ) * q0 ^ k) := by
          rw [hpow_eq]

/-- Summability of the DLMF 25.12.12 zeta power series on `‖μ‖ < 2 * Real.pi` for `1 < α`. -/
theorem summable_zeta_div_factorial_mul_pow {α : ℝ} (hα : 1 < α) {μ : ℂ}
    (hμ : ‖μ‖ < 2 * Real.pi) :
    Summable fun k : ℕ ↦
      riemannZeta (1 - (α : ℂ) - (k : ℂ)) / (k.factorial : ℂ) * μ ^ k := by
  refine (summable_norm_zeta_div_factorial_mul_rpow hα (norm_nonneg μ) hμ).of_norm_bounded
    fun k ↦ ?_
  rw [norm_mul, norm_pow]

/-- DLMF 25.12.12 singular expansion for `polylog (1 - α) (Complex.exp μ)` on
`μ.re < 0` and `‖μ‖ < 2 * Real.pi` when `1 < α`. -/
theorem polylog_one_sub_exp_eq_Gamma_add_tsum {α : ℝ} (hα : 1 < α) {μ : ℂ}
    (hμ_re : μ.re < 0) (hμ_norm : ‖μ‖ < 2 * Real.pi) :
    polylog (1 - (α : ℂ)) (Complex.exp μ) =
      Complex.Gamma (α : ℂ) * (-μ) ^ (-(α : ℂ)) +
        ∑' k : ℕ, riemannZeta (1 - (α : ℂ) - (k : ℂ)) / (k.factorial : ℂ) * μ ^ k := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hα_pos : 0 < α := zero_lt_one.trans hα
  rw [polylog_one_sub_exp_eq_tsum_int hα hμ_re]
  let T : ℤ → ℂ := fun m ↦
    Complex.Gamma (α : ℂ) * (-μ + 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) ^ (-(α : ℂ))
  have hT_sum : Summable T := summable_poisson_terms hα μ
  have hT_nat : Summable fun m : ℕ ↦ T (m : ℤ) :=
    hT_sum.comp_injective Nat.cast_injective
  have hT_neg : Summable fun m : ℕ ↦ T (-(m + 1 : ℤ)) :=
    hT_sum.comp_injective fun a b hab ↦ by omega
  have hT_succ : Summable fun m : ℕ ↦ T ((m + 1 : ℕ) : ℤ) :=
    (summable_nat_add_iff 1).2 hT_nat
  have hsplit : ∑' m : ℤ, T m =
      T 0 + ∑' m : ℕ, (T ((m + 1 : ℕ) : ℤ) + T (-((m + 1 : ℕ) : ℤ))) := by
    rw [tsum_of_nat_of_neg_add_one hT_nat hT_neg, hT_nat.tsum_eq_zero_add, add_assoc]
    congr 1
    rw [← hT_succ.tsum_add hT_neg]
    refine tsum_congr fun m ↦ ?_
    simp [Nat.cast_add, Nat.cast_one]
  have hT0 : T 0 = Complex.Gamma (α : ℂ) * (-μ) ^ (-(α : ℂ)) := by simp [T]
  rw [hsplit, hT0]
  congr 1
  let F : ℕ → ℕ → ℂ := fun m k ↦
    Complex.Gamma (α : ℂ) * Ring.choose (-(α : ℂ)) k *
      ((2 * Real.pi * (m + 1 : ℝ) : ℝ) : ℂ) ^ (-(α : ℂ) - k) *
      (Complex.I ^ (-(α : ℂ)) * Complex.I ^ k +
        (-Complex.I) ^ (-(α : ℂ)) * (-Complex.I) ^ k) * μ ^ k
  have hpair : ∀ m : ℕ,
      HasSum (F m) (T ((m + 1 : ℕ) : ℤ) + T (-((m + 1 : ℕ) : ℤ))) := by
    intro m
    let r : ℝ := 2 * Real.pi * (m + 1 : ℝ)
    have hr_pos : 0 < r := by dsimp [r]; positivity
    have hr_ge : 2 * Real.pi ≤ r := by
      dsimp [r]
      nlinarith [m.cast_nonneg (α := ℝ)]
    let zpos : ℂ := Complex.I * μ / (r : ℂ)
    let zneg : ℂ := -Complex.I * μ / (r : ℂ)
    have hz_norm : ‖zpos‖ < 1 := by
      rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_of_nonneg hr_pos.le,
        div_lt_one hr_pos]
      exact lt_of_lt_of_le hμ_norm hr_ge
    have hzn_norm : ‖zneg‖ < 1 := by
      rw [norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_of_nonneg hr_pos.le,
        div_lt_one hr_pos]
      exact lt_of_lt_of_le hμ_norm hr_ge
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    have hIr_ne : Complex.I * (r : ℂ) ≠ 0 := mul_ne_zero I_ne_zero hr_ne
    have hnIr_ne : -Complex.I * (r : ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hr_ne
    have harg_Ir : (Complex.I * (r : ℂ)).arg = Real.pi / 2 := by
      rw [mul_comm, Complex.arg_ofReal_mul hr_pos, Complex.arg_I]
    have harg_nIr : (-Complex.I * (r : ℂ)).arg = -(Real.pi / 2) := by
      rw [mul_comm, Complex.arg_ofReal_mul hr_pos, Complex.arg_neg_I]
    have hfac_pos : (-μ + 2 * (Real.pi : ℂ) * Complex.I * ((m + 1 : ℕ) : ℂ)) =
        (Complex.I * (r : ℂ)) * (1 + zpos) := by
      dsimp [r, zpos]
      push_cast
      field_simp [hr_ne]
      ring_nf
      simp [Complex.I_sq]
    have hfac_neg : (-μ + 2 * (Real.pi : ℂ) * Complex.I * (-((m + 1 : ℕ) : ℂ))) =
        (-Complex.I * (r : ℂ)) * (1 + zneg) := by
      dsimp [r, zneg]
      push_cast
      field_simp [hr_ne]
      ring_nf
      simp [Complex.I_sq]
    have harg_pos1 :
        (Complex.I * (r : ℂ)).arg + (1 + zpos).arg ∈ Set.Ioc (-Real.pi) Real.pi := by
      have h1 := arg_one_add_mem_Ioo hz_norm
      rw [harg_Ir]
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
    have harg_neg1 :
        (-Complex.I * (r : ℂ)).arg + (1 + zneg).arg ∈ Set.Ioc (-Real.pi) Real.pi := by
      have h1 := arg_one_add_mem_Ioo hzn_norm
      rw [harg_nIr]
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
    have harg_Ir_split : Complex.I.arg + (r : ℂ).arg ∈ Set.Ioc (-Real.pi) Real.pi := by
      rw [Complex.arg_I, Complex.arg_ofReal_of_nonneg hr_pos.le, add_zero]
      exact ⟨by linarith, by linarith⟩
    have harg_nIr_split : (-Complex.I).arg + (r : ℂ).arg ∈ Set.Ioc (-Real.pi) Real.pi := by
      rw [Complex.arg_neg_I, Complex.arg_ofReal_of_nonneg hr_pos.le, add_zero]
      exact ⟨by linarith, by linarith⟩
    have hpow_pos :
        (-μ + 2 * (Real.pi : ℂ) * Complex.I * ((m + 1 : ℕ) : ℂ)) ^ (-(α : ℂ)) =
        Complex.I ^ (-(α : ℂ)) * (r : ℂ) ^ (-(α : ℂ)) * (1 + zpos) ^ (-(α : ℂ)) := by
      rw [hfac_pos,
        mul_cpow_of_arg_add_mem hIr_ne (one_add_ne_zero_of_norm_lt_one hz_norm) harg_pos1,
        mul_cpow_of_arg_add_mem I_ne_zero hr_ne harg_Ir_split]
    have hpow_neg :
        (-μ + 2 * (Real.pi : ℂ) * Complex.I * (-((m + 1 : ℕ) : ℂ))) ^ (-(α : ℂ)) =
        (-Complex.I) ^ (-(α : ℂ)) * (r : ℂ) ^ (-(α : ℂ)) * (1 + zneg) ^ (-(α : ℂ)) := by
      rw [hfac_neg,
        mul_cpow_of_arg_add_mem hnIr_ne (one_add_ne_zero_of_norm_lt_one hzn_norm) harg_neg1,
        mul_cpow_of_arg_add_mem (neg_ne_zero.mpr I_ne_zero) hr_ne harg_nIr_split]
    have hs_pos := ((hasSum_one_add_cpow (a := -(α : ℂ)) hz_norm).mul_left
      (Complex.Gamma (α : ℂ) * Complex.I ^ (-(α : ℂ)) * (r : ℂ) ^ (-(α : ℂ))))
    have hs_neg := ((hasSum_one_add_cpow (a := -(α : ℂ)) hzn_norm).mul_left
      (Complex.Gamma (α : ℂ) * (-Complex.I) ^ (-(α : ℂ)) * (r : ℂ) ^ (-(α : ℂ))))
    have hsum_add := hs_pos.add hs_neg
    have htarget :
        Complex.Gamma (α : ℂ) * Complex.I ^ (-(α : ℂ)) * (r : ℂ) ^ (-(α : ℂ)) *
          (1 + zpos) ^ (-(α : ℂ)) +
        Complex.Gamma (α : ℂ) * (-Complex.I) ^ (-(α : ℂ)) * (r : ℂ) ^ (-(α : ℂ)) *
          (1 + zneg) ^ (-(α : ℂ)) =
        T ((m + 1 : ℕ) : ℤ) + T (-((m + 1 : ℕ) : ℤ)) := by
      dsimp [T]
      push_cast at hpow_pos hpow_neg ⊢
      rw [hpow_pos, hpow_neg]
      ring
    rw [htarget] at hsum_add
    refine hsum_add.congr_fun fun k ↦ ?_
    have hrk : (r : ℂ) ^ (-(α : ℂ)) / (r : ℂ) ^ k = (r : ℂ) ^ (-(α : ℂ) - k) := by
      rw [← cpow_natCast (r : ℂ) k, ← cpow_sub _ _ hr_ne]
    dsimp [F, zpos, zneg, r]
    rw [div_pow, mul_pow, div_pow, mul_pow, ← hrk]
    ring
  have hF_summable : Summable (Function.uncurry F) := by
    have hB : Summable fun m : ℕ ↦ (m + 1 : ℝ) ^ (-α) := by
      have hb : Summable fun m : ℕ ↦ (m : ℝ) ^ (-α) := by
        simpa [Real.rpow_neg (Nat.cast_nonneg _), one_div] using Real.summable_nat_rpow_inv.2 hα
      simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 hb
    have hq0_lt : ‖μ‖ / (2 * Real.pi) < 1 := (div_lt_one (by positivity)).2 hμ_norm
    have hG := summable_Gamma_add_div_factorial_mul_pow hα_pos (div_nonneg (norm_nonneg μ)
      (by positivity)) hq0_lt
    have hprod := (hB.mul_of_nonneg hG (fun _ ↦ by positivity) (fun k ↦ by
      refine mul_nonneg (div_nonneg ?_ (by positivity)) (pow_nonneg ?_ k)
      · exact (Real.Gamma_pos_of_pos (by linarith [k.cast_nonneg (α := ℝ)])).le
      · exact div_nonneg (norm_nonneg μ) (by positivity))).mul_left
      (2 * (2 * Real.pi) ^ (-α))
    refine (hprod.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ?_).of_norm
    rintro ⟨m, k⟩
    dsimp [Function.uncurry, F]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow]
    have hΓch : ‖Complex.Gamma (α : ℂ) * Ring.choose (-(α : ℂ)) k‖ =
        Real.Gamma (α + k) / (k.factorial : ℝ) := by
      rw [Gamma_mul_choose_neg hα_pos k, norm_div, norm_mul, norm_pow, norm_neg, norm_one,
        one_pow, one_mul, Complex.norm_natCast,
        show (α : ℂ) + k = ((α + k : ℝ) : ℂ) by push_cast; rfl,
        Complex.Gamma_ofReal, Complex.norm_real, Real.norm_of_nonneg
          (Real.Gamma_pos_of_pos (by linarith [k.cast_nonneg (α := ℝ)])).le]
    have hr_pos : (0 : ℝ) < 2 * Real.pi * (m + 1 : ℝ) := by positivity
    have hrm : ‖((2 * Real.pi * (m + 1 : ℝ) : ℝ) : ℂ) ^ (-(α : ℂ) - k)‖ ≤
        (2 * Real.pi) ^ (-α) * (m + 1 : ℝ) ^ (-α) * (2 * Real.pi) ^ (-(k : ℝ)) := by
      rw [show -(α : ℂ) - k = ((-(α + k) : ℝ) : ℂ) by push_cast; ring,
        norm_cpow_eq_rpow_re_of_pos hr_pos, ofReal_re,
        Real.mul_rpow (by positivity) (by positivity),
        neg_add, Real.rpow_add (by positivity), Real.rpow_add (by positivity)]
      have hm_le : (m + 1 : ℝ) ^ (-α) * (m + 1 : ℝ) ^ (-(k : ℝ)) ≤
          (m + 1 : ℝ) ^ (-α) := by
        refine mul_le_of_le_one_right (by positivity) ?_
        rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [m.cast_nonneg (α := ℝ)]))
      calc
        (2 * Real.pi) ^ (-α) * (2 * Real.pi) ^ (-(k : ℝ)) *
            ((m + 1 : ℝ) ^ (-α) * (m + 1 : ℝ) ^ (-(k : ℝ)))
            ≤ (2 * Real.pi) ^ (-α) * (2 * Real.pi) ^ (-(k : ℝ)) * (m + 1 : ℝ) ^ (-α) := by
          gcongr
        _ = (2 * Real.pi) ^ (-α) * (m + 1 : ℝ) ^ (-α) * (2 * Real.pi) ^ (-(k : ℝ)) := by ring
    have hI_bound : ‖Complex.I ^ (-(α : ℂ)) * Complex.I ^ k +
        (-Complex.I) ^ (-(α : ℂ)) * (-Complex.I) ^ k‖ ≤ 2 := by
      have h1 : ‖Complex.I ^ (-(α : ℂ)) * Complex.I ^ k‖ = 1 := by
        rw [norm_mul, ← ofReal_neg, norm_cpow_real, norm_pow, Complex.norm_I, Real.one_rpow,
          one_pow, mul_one]
      have h2 : ‖(-Complex.I) ^ (-(α : ℂ)) * (-Complex.I) ^ k‖ = 1 := by
        rw [norm_mul, ← ofReal_neg, norm_cpow_real, norm_pow, norm_neg, Complex.norm_I,
          Real.one_rpow, one_pow, mul_one]
      exact (norm_add_le _ _).trans (by rw [h1, h2]; norm_num)
    rw [← norm_mul (Complex.Gamma (α : ℂ)) (Ring.choose (-(α : ℂ)) k), hΓch]
    have hpow_eq :
        (2 * Real.pi) ^ (-(k : ℝ)) * ‖μ‖ ^ k = (‖μ‖ / (2 * Real.pi)) ^ k := by
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast, inv_mul_eq_div, div_pow]
    calc
      Real.Gamma (α + k) / (k.factorial : ℝ) *
          ‖((2 * Real.pi * (m + 1 : ℝ) : ℝ) : ℂ) ^ (-(α : ℂ) - k)‖ *
          ‖Complex.I ^ (-(α : ℂ)) * Complex.I ^ k +
            (-Complex.I) ^ (-(α : ℂ)) * (-Complex.I) ^ k‖ * ‖μ‖ ^ k
          ≤ Real.Gamma (α + k) / (k.factorial : ℝ) *
              ((2 * Real.pi) ^ (-α) * (m + 1 : ℝ) ^ (-α) * (2 * Real.pi) ^ (-(k : ℝ))) *
              2 * ‖μ‖ ^ k := by
            gcongr
      _ = 2 * (2 * Real.pi) ^ (-α) * ((m + 1 : ℝ) ^ (-α) *
            (Real.Gamma (α + k) / (k.factorial : ℝ) *
              ((2 * Real.pi) ^ (-(k : ℝ)) * ‖μ‖ ^ k))) := by
            ring
      _ = 2 * (2 * Real.pi) ^ (-α) * ((m + 1 : ℝ) ^ (-α) *
            (Real.Gamma (α + k) / (k.factorial : ℝ) * (‖μ‖ / (2 * Real.pi)) ^ k)) := by
            rw [hpow_eq]
  have htsum_pair : ∑' m : ℕ, (T ((m + 1 : ℕ) : ℤ) + T (-((m + 1 : ℕ) : ℤ))) =
      ∑' m : ℕ, ∑' k : ℕ, F m k :=
    tsum_congr fun m ↦ (hpair m).tsum_eq.symm
  rw [htsum_pair, ← hF_summable.tsum_comm]
  refine tsum_congr fun k ↦ ?_
  have hz_re : 1 < ((α : ℂ) + k).re := by
    simp only [add_re, ofReal_re, natCast_re]; linarith [k.cast_nonneg (α := ℝ)]
  have hzeta_sum :
      ∑' m : ℕ, ((m + 1 : ℝ) : ℂ) ^ (-(α : ℂ) - k) = riemannZeta ((α : ℂ) + k) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hz_re]
    refine tsum_congr fun m ↦ ?_
    have hm_ne : (m + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    push_cast
    rw [show -((α : ℂ)) - k = -((α : ℂ) + k) by ring, cpow_neg, one_div]
  have hm_factor : ∀ m : ℕ, F m k =
      (Complex.Gamma (α : ℂ) * Ring.choose (-(α : ℂ)) k *
        ((2 * (Real.pi : ℂ)) ^ (-(α : ℂ) - k)) *
        (Complex.I ^ (-(α : ℂ)) * Complex.I ^ k +
          (-Complex.I) ^ (-(α : ℂ)) * (-Complex.I) ^ k) *
        μ ^ k) * ((m + 1 : ℝ) : ℂ) ^ (-(α : ℂ) - k) := by
    intro m
    dsimp [F]
    have hmul : ((2 * Real.pi * (m + 1 : ℝ) : ℝ) : ℂ) ^ (-(α : ℂ) - k) =
        (2 * (Real.pi : ℂ)) ^ (-(α : ℂ) - k) * ((m + 1 : ℝ) : ℂ) ^ (-(α : ℂ) - k) := by
      rw [ofReal_mul, Complex.ofReal_mul_cpow (by positivity)]
      push_cast; rfl
    rw [hmul]
    ring
  simp_rw [hm_factor, tsum_mul_left, hzeta_sum]
  have hs_nat : ∀ n : ℕ, (α : ℂ) + k ≠ -n := fun n hn ↦ by
    have := congrArg Complex.re hn
    simp only [add_re, ofReal_re, natCast_re, neg_re] at this
    linarith [k.cast_nonneg (α := ℝ), n.cast_nonneg (α := ℝ)]
  have hs_one : (α : ℂ) + k ≠ 1 := fun h1 ↦ by
    have := congrArg Complex.re h1
    simp only [add_re, ofReal_re, natCast_re, one_re] at this
    linarith [k.cast_nonneg (α := ℝ)]
  have hfe := riemannZeta_one_sub hs_nat hs_one
  rw [Gamma_mul_choose_neg hα_pos k, I_cpow_mul_add_neg_I_cpow α k]
  calc
    (-1 : ℂ) ^ k * Complex.Gamma ((α : ℂ) + k) / (k.factorial : ℂ) *
        (2 * (Real.pi : ℂ)) ^ (-(α : ℂ) - k) *
        (2 * Complex.cos (((k : ℂ) - (α : ℂ)) * (Real.pi : ℂ) / 2)) * μ ^ k *
        riemannZeta ((α : ℂ) + k)
        = (2 * (2 * (Real.pi : ℂ)) ^ (-((α : ℂ) + k)) * Complex.Gamma ((α : ℂ) + k) *
            ((-1 : ℂ) ^ k * Complex.cos (((k : ℂ) - (α : ℂ)) * (Real.pi : ℂ) / 2)) *
            riemannZeta ((α : ℂ) + k)) / (k.factorial : ℂ) * μ ^ k := by
          rw [show -(α : ℂ) - k = -((α : ℂ) + k) by ring]
          ring
    _ = riemannZeta (1 - (α : ℂ) - (k : ℂ)) / (k.factorial : ℂ) * μ ^ k := by
          rw [neg_one_pow_mul_cos_sub α k, ← hfe,
            show 1 - ((α : ℂ) + k) = 1 - (α : ℂ) - k by ring]

/-- Uniform `O(1)` remainder bound for the DLMF 25.12.12 singular expansion on every closed
subdisc `‖μ‖ ≤ R` with `R < 2 * Real.pi` and `μ.re < 0` when `1 < α`. -/
theorem exists_norm_polylog_one_sub_exp_sub_Gamma_le {α R : ℝ} (hα : 1 < α)
    (hR : R < 2 * Real.pi) :
    ∃ C : ℝ, ∀ μ : ℂ, μ.re < 0 → ‖μ‖ ≤ R →
      ‖polylog (1 - (α : ℂ)) (Complex.exp μ) -
        Complex.Gamma (α : ℂ) * (-μ) ^ (-(α : ℂ))‖ ≤ C := by
  let R' : ℝ := max R 0
  have hR'0 : 0 ≤ R' := le_max_right R 0
  have hR' : R' < 2 * Real.pi := max_lt hR (by positivity)
  have hsum := summable_norm_zeta_div_factorial_mul_rpow hα hR'0 hR'
  refine ⟨∑' k : ℕ,
      ‖riemannZeta (1 - (α : ℂ) - (k : ℂ)) / (k.factorial : ℂ)‖ * R' ^ k, ?_⟩
  intro μ hμ_re hμ_le
  have hμ_lt : ‖μ‖ < 2 * Real.pi := lt_of_le_of_lt hμ_le hR
  rw [polylog_one_sub_exp_eq_Gamma_add_tsum hα hμ_re hμ_lt, add_sub_cancel_left]
  have hsum_μ := summable_zeta_div_factorial_mul_pow hα hμ_lt
  have hle_term : ∀ k : ℕ,
      ‖riemannZeta (1 - (α : ℂ) - (k : ℂ)) / (k.factorial : ℂ) * μ ^ k‖ ≤
        ‖riemannZeta (1 - (α : ℂ) - (k : ℂ)) / (k.factorial : ℂ)‖ * R' ^ k := by
    intro k
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg μ)
      (hμ_le.trans (le_max_left R 0)) k) (norm_nonneg _)
  exact (norm_tsum_le_tsum_norm hsum_μ.norm).trans
    (Summable.tsum_le_tsum hle_term hsum_μ.norm hsum)

end Complex
