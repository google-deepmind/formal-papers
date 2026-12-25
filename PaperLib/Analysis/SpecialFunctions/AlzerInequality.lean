module

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Alzer's Incomplete Gamma Inequality

This module establishes Horst Alzer's sharp two-sided exponential-power bounds for the
regularized lower and upper incomplete Gamma functions $P(s, x)$ and $Q(s, x)$ on
$[1, \infty) \times [0, \infty)$, together with their Erlang specializations and sharpness
witnesses.

For $s > 0$, Alzer's lower rate constant is
$$c(s) = \Gamma(s + 1)^{-1/s}.$$
For $s > 1$ and $x > 0$, Alzer's inequality states
$$\bigl(1 - e^{-c(s) x}\bigr)^s < P(s, x) < \bigl(1 - e^{-x}\bigr)^s,$$
or equivalently for the survival function $Q(s, x) = 1 - P(s, x)$,
$$1 - \bigl(1 - e^{-x}\bigr)^s < Q(s, x) < 1 - \bigl(1 - e^{-c(s) x}\bigr)^s.$$
Equality holds identically at $s = 1$ and $x = 0$, reverses at $s = 1/2$, and at $s = 2$ the lower
bound fails on small positive neighborhoods of $0$ whenever $c(2)$ is replaced by a strictly
larger constant.

## Main declarations

* `Real.alzerLowerConst`, `Real.alzerLowerConst_def`, `Real.alzerLowerConst_zero`,
  `Real.alzerLowerConst_one`, `Real.alzerLowerConst_natCast`, `Real.alzerLowerConst_natCast_eq`,
  `Real.alzerLowerConst_pos`, `Real.alzerLowerConst_le_one`, `Real.alzerLowerConst_lt_one`:
  Alzer's lower rate constant $c(s) = \Gamma(s + 1)^{-1/s}$ and its basic algebraic and order
  properties.
* `Real.regularizedGamma_lt_one_sub_exp_rpow`,
  `Real.regularizedGamma_le_one_sub_exp_rpow`: Alzer's strict and non-strict upper bounds
  $P(s, x) < (1 - e^{-x})^s$ and $P(s, x) \le (1 - e^{-x})^s$.
* `Real.one_sub_exp_rpow_lt_regularizedGamma`,
  `Real.one_sub_exp_rpow_le_regularizedGamma`: Alzer's strict and non-strict lower bounds
  $(1 - e^{-c(s) x})^s < P(s, x)$ and $(1 - e^{-c(s) x})^s \le P(s, x)$.
* `Real.regularizedUpperGamma_gt_one_sub`, `Real.regularizedUpperGamma_ge_one_sub`,
  `Real.regularizedUpperGamma_lt_one_sub`, `Real.regularizedUpperGamma_le_one_sub`,
  `Real.regularizedUpperGamma_nat_mul_bounds`, `Real.one_sub_one_sub_pow_eq_sum`,
  `Real.one_sub_one_sub_exp_pow_le_exp_mul_sum_div_factorial`,
  `Real.exp_mul_sum_div_factorial_le_one_sub_exp_pow`: dual survival-function bounds for
  $Q(s, x)$, Erlang scaled bounds at $x = m t$, binomial expansion of $1 - (1 - t)^m$, and
  finite Poisson upper-tail sum bounds for $e^{-x} \sum_{k < n} x^k / k!$.
* `Real.regularizedGamma_one_eq_one_sub_exp`,
  `Real.exists_one_sub_exp_rpow_lt_regularizedGamma_half`,
  `Real.exists_regularizedGamma_lt_one_sub_exp_of_gt_alzerLowerConst`: equality at $s = 1$,
  reversal at $s = 1/2$, and sharpness of $c(2) = 2^{-1/2}$.

## References

* Jeonghun Park, Jinseok Choi, Namyoon Lee, *A Tractable Approach to Coverage Analysis in
  Downlink Satellite Networks*, arXiv:2111.12851 (2021) (source licensed under CC BY 4.0).
-/

noncomputable section

open Filter MeasureTheory Set
open scoped Nat Topology

public section

namespace Real

/-! ### Alzer's lower rate constant -/

/-- Alzer's lower exponential rate constant `c(s) = Γ(s + 1) ^ (-(1 / s))` for the incomplete Gamma
inequality on `[1, ∞)`. -/
@[expose] def alzerLowerConst (s : ℝ) : ℝ :=
  (Gamma (s + 1)) ^ (-(1 / s))

/-- Unfolding lemma for `Real.alzerLowerConst`. -/
theorem alzerLowerConst_def (s : ℝ) :
    alzerLowerConst s = (Gamma (s + 1)) ^ (-(1 / s)) := by
  rfl

/-- At `s = 0`, Alzer's lower constant equals `1` (via `1 / 0 = 0`). -/
theorem alzerLowerConst_zero : alzerLowerConst 0 = 1 := by
  simp [alzerLowerConst_def]

/-- At `s = 1`, Alzer's lower constant equals `1`. -/
theorem alzerLowerConst_one : alzerLowerConst 1 = 1 := by
  rw [alzerLowerConst_def, one_add_one_eq_two, Gamma_two, Real.one_rpow]

/-- At a positive integer `m ≥ 1`, Alzer's lower constant equals `(m!) ^ (-(1 / m))`. -/
theorem alzerLowerConst_natCast {m : ℕ} (hm : 1 ≤ m) :
    alzerLowerConst m = (m ! : ℝ) ^ (-(1 / (m : ℝ))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [alzerLowerConst_def, Nat.cast_add, Nat.cast_one, Gamma_add_one (by positivity),
    Gamma_nat_eq_factorial, Nat.factorial_succ]
  congr 1
  push_cast
  ring

/-- For every `n : ℕ`, Alzer's lower constant equals `(n!) ^ (-(1 / n))`. -/
theorem alzerLowerConst_natCast_eq (n : ℕ) :
    alzerLowerConst n = (n ! : ℝ) ^ (-(1 / (n : ℝ))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [alzerLowerConst_zero]
  · exact alzerLowerConst_natCast hn

/-- For every `0 < s`, `Real.alzerLowerConst s` is strictly positive. -/
theorem alzerLowerConst_pos {s : ℝ} (hs : 0 < s) : 0 < alzerLowerConst s :=
  rpow_pos_of_pos (Gamma_pos_of_pos (by linarith)) _

/-- For every `1 ≤ s`, `Real.alzerLowerConst s ≤ 1`. -/
theorem alzerLowerConst_le_one {s : ℝ} (hs : 1 ≤ s) : alzerLowerConst s ≤ 1 := by
  rw [alzerLowerConst_def]
  have hG : (1 : ℝ) ≤ Gamma (s + 1) := by
    conv_lhs => rw [← Gamma_two]
    exact Gamma_strictMonoOn_Ici.monotoneOn (mem_Ici.2 (by norm_num)) (mem_Ici.2 (by linarith))
      (by linarith)
  have hexp : -(1 / s) ≤ 0 := neg_nonpos.2 (one_div_nonneg.2 (by linarith))
  exact rpow_le_one_of_one_le_of_nonpos hG hexp

/-- For every `1 < s`, `Real.alzerLowerConst s < 1`. -/
theorem alzerLowerConst_lt_one {s : ℝ} (hs : 1 < s) : alzerLowerConst s < 1 := by
  rw [alzerLowerConst_def]
  have hG : (1 : ℝ) < Gamma (s + 1) := by
    conv_lhs => rw [← Gamma_two]
    exact Gamma_strictMonoOn_Ici (mem_Ici.2 (by norm_num)) (mem_Ici.2 (by linarith)) (by linarith)
  have hexp : -(1 / s) < 0 := neg_neg_of_pos (one_div_pos.2 (by linarith))
  exact rpow_lt_one_of_one_lt_of_neg hG hexp

end Real

end

/-! ### Private calculus machinery for Alzer's inequality -/

section AlzerHelpers

private lemma mul_exp_half_lt_exp_sub_one {u : ℝ} (hu : 0 < u) :
    u * Real.exp (u / 2) < Real.exp u - 1 := by
  let k : ℝ → ℝ := fun t ↦ Real.exp (t / 2) - Real.exp (-t / 2) - t
  have hk_deriv : ∀ t : ℝ,
      HasDerivAt k ((1 / 2) * (Real.exp (t / 4) - Real.exp (-t / 4)) ^ 2) t := fun t ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (x / 2)) (Real.exp (t / 2) * (1 / 2)) t := by
      simpa using ((hasDerivAt_id t).div_const 2).exp
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x / 2)) (Real.exp (-t / 2) * (-1 / 2)) t := by
      simpa [neg_div] using ((hasDerivAt_neg t).div_const 2).exp
    have h3 : HasDerivAt (fun x : ℝ ↦ Real.exp (x / 2) - Real.exp (-x / 2) - x)
        (Real.exp (t / 2) * (1 / 2) - Real.exp (-t / 2) * (-1 / 2) - 1) t :=
      (h1.sub h2).sub (hasDerivAt_id t)
    refine h3.congr_deriv ?_
    have e1 : Real.exp (t / 4) ^ 2 = Real.exp (t / 2) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (-t / 4) ^ 2 = Real.exp (-t / 2) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have e3 : Real.exp (t / 4) * Real.exp (-t / 4) = 1 := by
      rw [← Real.exp_add, show t / 4 + -t / 4 = 0 by ring, Real.exp_zero]
    calc
      Real.exp (t / 2) * (1 / 2) - Real.exp (-t / 2) * (-1 / 2) - 1
          = (1 / 2) * (Real.exp (t / 2) - 2 * 1 + Real.exp (-t / 2)) := by ring
      _ = (1 / 2) * (Real.exp (t / 4) ^ 2 - 2 * (Real.exp (t / 4) * Real.exp (-t / 4)) +
            Real.exp (-t / 4) ^ 2) := by rw [e1, e2, e3]
      _ = (1 / 2) * (Real.exp (t / 4) - Real.exp (-t / 4)) ^ 2 := by ring
  have hk_cont : ContinuousOn k (Ici 0) :=
    ((Real.continuous_exp.comp (continuous_id.div_const 2)).sub
      (Real.continuous_exp.comp (continuous_neg.div_const 2))).sub continuous_id |>.continuousOn
  have hk_mono : StrictMonoOn k (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hk_cont fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hk_deriv t).deriv]
    have ht0 : (0 : ℝ) < t := ht
    have hsub : Real.exp (-t / 4) < Real.exp (t / 4) := Real.exp_lt_exp.2 (by linarith)
    positivity
  have hk0 : k 0 = 0 := by simp [k]
  have hku : 0 < k u := hk0 ▸ hk_mono (mem_Ici.2 le_rfl) (mem_Ici.2 hu.le) hu
  have hdiff : u < Real.exp (u / 2) - Real.exp (-u / 2) := by dsimp [k] at hku; linarith
  have hmul := mul_lt_mul_of_pos_right hdiff (Real.exp_pos (u / 2))
  have e4 : Real.exp (u / 2) * Real.exp (u / 2) = Real.exp u := by
    rw [← Real.exp_add]; congr 1; ring
  have e5 : Real.exp (-u / 2) * Real.exp (u / 2) = 1 := by
    rw [← Real.exp_add, show -u / 2 + u / 2 = 0 by ring, Real.exp_zero]
  simpa [sub_mul, e4, e5] using hmul

private lemma sq_mul_exp_lt_exp_sub_one_sq {u : ℝ} (hu : 0 < u) :
    u ^ 2 * Real.exp u < (Real.exp u - 1) ^ 2 := by
  have h := mul_exp_half_lt_exp_sub_one hu
  have hsq : (u * Real.exp (u / 2)) ^ 2 < (Real.exp u - 1) ^ 2 := by
    simpa only [sq] using mul_self_lt_mul_self (by positivity) h
  have e1 : Real.exp (u / 2) ^ 2 = Real.exp u := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  simpa [mul_pow, e1] using hsq

private def phi (u : ℝ) : ℝ :=
  Real.log u - Real.log (1 - Real.exp (-u))

private def phiDeriv (u : ℝ) : ℝ :=
  1 / u - 1 / (Real.exp u - 1)

private lemma hasDerivAt_phi {u : ℝ} (hu : 0 < u) : HasDerivAt phi (phiDeriv u) u := by
  have h1 : HasDerivAt Real.log u⁻¹ u := Real.hasDerivAt_log hu.ne'
  have hsub_pos : 0 < 1 - Real.exp (-u) := sub_pos.2 (Real.exp_lt_one_iff.2 (neg_neg_of_pos hu))
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.log (1 - Real.exp (-t)))
      (Real.exp (-u) / (1 - Real.exp (-u))) u := by
    have hinner : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t)) (Real.exp (-u)) u := by
      simpa using (hasDerivAt_neg u).exp.const_sub 1
    exact hinner.log hsub_pos.ne'
  have hsub := h1.sub h2
  have hphi : (Real.log - fun t : ℝ ↦ Real.log (1 - Real.exp (-t))) = phi := rfl
  rw [hphi] at hsub
  refine hsub.congr_deriv ?_
  have hexp_ne : Real.exp u - 1 ≠ 0 := sub_ne_zero.2 (Real.one_lt_exp_iff.2 hu).ne'
  rw [phiDeriv, Real.exp_neg]
  field_simp

private lemma phiDeriv_pos {u : ℝ} (hu : 0 < u) : 0 < phiDeriv u := by
  have hlt : u < Real.exp u - 1 := by linarith [Real.add_one_lt_exp hu.ne']
  rw [phiDeriv, sub_pos]
  exact one_div_lt_one_div_of_lt hu hlt

private lemma strictMonoOn_phi : StrictMonoOn phi (Ioi 0) := by
  have hcont : ContinuousOn phi (Ioi 0) :=
    fun _ hu ↦ (hasDerivAt_phi hu).continuousAt.continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) hcont fun u hu ↦ ?_
  rw [interior_Ioi] at hu
  rw [(hasDerivAt_phi hu).deriv]
  exact phiDeriv_pos hu

private lemma hasDerivAt_phiDeriv {u : ℝ} (hu : 0 < u) :
    HasDerivAt phiDeriv (Real.exp u / (Real.exp u - 1) ^ 2 - 1 / u ^ 2) u := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 / t) (-(1 / u ^ 2)) u := by
    simpa [one_div] using hasDerivAt_inv hu.ne'
  have hexp_ne : Real.exp u - 1 ≠ 0 := sub_ne_zero.2 (Real.one_lt_exp_iff.2 hu).ne'
  have h2 : HasDerivAt (fun t : ℝ ↦ 1 / (Real.exp t - 1))
      (-Real.exp u / (Real.exp u - 1) ^ 2) u :=
    (((Real.hasDerivAt_exp u).sub_const 1).inv hexp_ne).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ one_div _)
  have hsub := h1.sub h2
  have hpd : ((fun t : ℝ ↦ 1 / t) - fun t : ℝ ↦ 1 / (Real.exp t - 1)) = phiDeriv := rfl
  rw [hpd] at hsub
  refine hsub.congr_deriv ?_
  ring

private lemma strictAntiOn_phiDeriv : StrictAntiOn phiDeriv (Ioi 0) := by
  have hcont : ContinuousOn phiDeriv (Ioi 0) :=
    fun _ hu ↦ (hasDerivAt_phiDeriv hu).continuousAt.continuousWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) hcont fun u hu ↦ ?_
  rw [interior_Ioi] at hu
  rw [(hasDerivAt_phiDeriv hu).deriv]
  have hu0 : (0 : ℝ) < u := hu
  have hexp_ne : Real.exp u - 1 ≠ 0 := sub_ne_zero.2 (Real.one_lt_exp_iff.2 hu0).ne'
  have hrew : Real.exp u / (Real.exp u - 1) ^ 2 - 1 / u ^ 2 =
      (u ^ 2 * Real.exp u - (Real.exp u - 1) ^ 2) / (u ^ 2 * (Real.exp u - 1) ^ 2) := by
    field_simp
  rw [hrew]
  exact div_neg_of_neg_of_pos (sub_neg.2 (sq_mul_exp_lt_exp_sub_one_sq hu0)) (by positivity)

private lemma tendsto_phi_nhdsGT_zero : Tendsto phi (𝓝[>] 0) (𝓝 0) := by
  have hderiv : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-1) 0 := by
    simpa using (hasDerivAt_neg (0 : ℝ)).exp
  have hslope : Tendsto (slope (fun u : ℝ ↦ Real.exp (-u)) 0) (𝓝[≠] 0) (𝓝 (-1)) :=
    hasDerivAt_iff_tendsto_slope.1 hderiv
  have hquot : Tendsto (fun u : ℝ ↦ (1 - Real.exp (-u)) / u) (𝓝[>] 0) (𝓝 1) := by
    have hneg : Tendsto (fun u : ℝ ↦ -slope (fun t : ℝ ↦ Real.exp (-t)) 0 u) (𝓝[≠] 0) (𝓝 1) := by
      simpa using hslope.neg
    refine (hneg.mono_left (nhdsWithin_mono 0 fun _ hu ↦ ne_of_gt hu)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    rw [slope_def_field, sub_zero, neg_zero, Real.exp_zero]
    ring
  have hlog : Tendsto (fun u : ℝ ↦ -Real.log ((1 - Real.exp (-u)) / u)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuousAt_log one_ne_zero).tendsto.comp hquot |>.neg
  refine hlog.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
  have hsub_pos : 0 < 1 - Real.exp (-u) := sub_pos.2 (Real.exp_lt_one_iff.2 (neg_neg_of_pos hu))
  rw [phi, Real.log_div hsub_pos.ne' hu.ne', neg_sub]

private def alzerH (s c y : ℝ) : ℝ :=
  TauCeti.lowerIncompleteGamma s y - Real.Gamma s * (1 - Real.exp (-c * y)) ^ s

private def alzerG (s c u : ℝ) : ℝ :=
  -Real.log (Real.Gamma (s + 1) * c ^ s) + (s - 1) * phi u + (1 - 1 / c) * u

private lemma alzerH_zero {s c : ℝ} (hs : 0 < s) : alzerH s c 0 = 0 := by
  simp [alzerH, hs.ne']

private lemma continuous_alzerH {s : ℝ} (hs : 0 < s) (c : ℝ) : Continuous (alzerH s c) := by
  have hrpow : Continuous fun u : ℝ ↦ u ^ s :=
    continuous_iff_continuousAt.2 fun u ↦ Real.continuousAt_rpow_const u s (Or.inr hs.le)
  have hexp : Continuous fun y : ℝ ↦ 1 - Real.exp (-c * y) :=
    continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  exact (TauCeti.continuous_lowerIncompleteGamma s).sub
    (continuous_const.mul (hrpow.comp hexp))

private lemma tendsto_alzerH_atTop {s c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    Tendsto (alzerH s c) atTop (𝓝 0) := by
  have h1 : Tendsto (TauCeti.lowerIncompleteGamma s) atTop (𝓝 (Real.Gamma s)) :=
    TauCeti.tendsto_lowerIncompleteGamma_atTop hs
  have hmul : Tendsto (fun y : ℝ ↦ -c * y) atTop atBot := by
    have h0 := tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hc)
    simpa only [Function.comp_def, id_eq, neg_mul] using h0
  have hexp : Tendsto (fun y : ℝ ↦ 1 - Real.exp (-c * y)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp hmul)
  have hrpow : Tendsto (fun y : ℝ ↦ (1 - Real.exp (-c * y)) ^ s) atTop (𝓝 1) := by
    have h0 := (Real.continuousAt_rpow_const 1 s (Or.inl one_ne_zero)).tendsto.comp hexp
    simpa only [Function.comp_def, Real.one_rpow] using h0
  have h2 : Tendsto (fun y : ℝ ↦ Real.Gamma s * (1 - Real.exp (-c * y)) ^ s)
      atTop (𝓝 (Real.Gamma s)) := by
    simpa using tendsto_const_nhds.mul hrpow
  have hsub := h1.sub h2
  rw [sub_self] at hsub
  exact hsub

private lemma hasDerivAt_alzerH {s c y : ℝ} (hs : 0 < s) (hc : 0 < c) (hy : 0 < y) :
    HasDerivAt (alzerH s c)
      (s * c * (1 - Real.exp (-c * y)) ^ (s - 1) * Real.exp (-c * y) * Real.Gamma s *
        (Real.exp (alzerG s c (c * y)) - 1)) y := by
  have h1 : HasDerivAt (TauCeti.lowerIncompleteGamma s) (y ^ (s - 1) * Real.exp (-y)) y :=
    TauCeti.hasDerivAt_lowerIncompleteGamma hs hy
  have hcy : 0 < c * y := mul_pos hc hy
  have hsub_pos : 0 < 1 - Real.exp (-c * y) := by
    rw [neg_mul]
    exact sub_pos.2 (Real.exp_lt_one_iff.2 (neg_neg_of_pos hcy))
  have hinner : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-c * t)) (c * Real.exp (-c * y)) y := by
    have hmul : HasDerivAt (fun t : ℝ ↦ -c * t) (-c) y := by
      simpa using (hasDerivAt_id y).const_mul (-c)
    exact (hmul.exp.const_sub 1).congr_deriv (by ring)
  have hrpow : HasDerivAt (fun t : ℝ ↦ (1 - Real.exp (-c * t)) ^ s)
      (c * Real.exp (-c * y) * s * (1 - Real.exp (-c * y)) ^ (s - 1)) y :=
    hinner.rpow_const (Or.inl hsub_pos.ne')
  have hsub := h1.sub (hrpow.const_mul (Real.Gamma s))
  change HasDerivAt (alzerH s c) _ y at hsub
  refine hsub.congr_deriv ?_
  have hGpos : 0 < Real.Gamma (s + 1) * c ^ s :=
    mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.rpow_pos_of_pos hc s)
  have hexp_eq : Real.exp (alzerG s c (c * y)) =
      y ^ (s - 1) * Real.exp (-y) /
        (s * c * (1 - Real.exp (-c * y)) ^ (s - 1) * Real.exp (-c * y) * Real.Gamma s) := by
    rw [alzerG, phi, Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log hGpos,
      ← Real.log_div hcy.ne' (by simpa [neg_mul] using hsub_pos.ne'),
      mul_comm (s - 1),
      ← Real.rpow_def_of_pos (div_pos hcy (by simpa [neg_mul] using hsub_pos)),
      Real.div_rpow hcy.le (by simpa [neg_mul] using hsub_pos.le),
      Real.mul_rpow hc.le hy.le, Real.Gamma_add_one hs.ne']
    have hcpow : c ^ (s - 1) * (c ^ s)⁻¹ = c⁻¹ := by
      rw [← Real.rpow_neg hc.le, ← Real.rpow_add hc, show (s - 1) + -s = -1 by ring,
        Real.rpow_neg_one]
    have hexp_mul : Real.exp ((1 - 1 / c) * (c * y)) * Real.exp (-c * y) = Real.exp (-y) := by
      rw [← Real.exp_add]
      congr 1
      field_simp
      ring
    simp only [neg_mul]
    calc
      (s * Real.Gamma s * c ^ s)⁻¹ *
          (c ^ (s - 1) * y ^ (s - 1) / (1 - Real.exp (-(c * y))) ^ (s - 1)) *
          Real.exp ((1 - 1 / c) * (c * y))
          = (c ^ (s - 1) * (c ^ s)⁻¹) * y ^ (s - 1) *
              (Real.exp ((1 - 1 / c) * (c * y)) * Real.exp (-(c * y))) /
              (s * (1 - Real.exp (-(c * y))) ^ (s - 1) * Real.exp (-(c * y)) * Real.Gamma s) := by
            have hne1 : (1 - Real.exp (-(c * y))) ^ (s - 1) ≠ 0 :=
              (Real.rpow_pos_of_pos (by simpa [neg_mul] using hsub_pos) _).ne'
            have hne2 : Real.exp (-(c * y)) ≠ 0 := (Real.exp_pos _).ne'
            have hne3 : Real.Gamma s ≠ 0 := (Real.Gamma_pos_of_pos hs).ne'
            have hne4 : c ^ s ≠ 0 := (Real.rpow_pos_of_pos hc s).ne'
            field_simp
      _ = y ^ (s - 1) * Real.exp (-y) /
            (s * c * (1 - Real.exp (-(c * y))) ^ (s - 1) * Real.exp (-(c * y)) * Real.Gamma s) := by
          rw [hcpow, show -(c * y) = -c * y by ring, hexp_mul]
          have hne1 : (1 - Real.exp (-c * y)) ^ (s - 1) ≠ 0 :=
            (Real.rpow_pos_of_pos hsub_pos _).ne'
          have hne2 : Real.exp (-c * y) ≠ 0 := (Real.exp_pos _).ne'
          have hne3 : Real.Gamma s ≠ 0 := (Real.Gamma_pos_of_pos hs).ne'
          field_simp
  have hpre_ne : s * c * (1 - Real.exp (-c * y)) ^ (s - 1) * Real.exp (-c * y) * Real.Gamma s ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hs.ne' hc.ne')
      (Real.rpow_pos_of_pos hsub_pos _).ne') (Real.exp_pos _).ne') (Real.Gamma_pos_of_pos hs).ne'
  rw [hexp_eq, mul_sub, mul_div_cancel₀ _ hpre_ne, mul_one]
  ring

private lemma alzerH_prefactor_pos {s c y : ℝ} (hs : 0 < s) (hc : 0 < c) (hy : 0 < y) :
    0 < s * c * (1 - Real.exp (-c * y)) ^ (s - 1) * Real.exp (-c * y) * Real.Gamma s := by
  have hsub_pos : 0 < 1 - Real.exp (-c * y) := by
    rw [neg_mul]
    exact sub_pos.2 (Real.exp_lt_one_iff.2 (neg_neg_of_pos (mul_pos hc hy)))
  exact mul_pos (mul_pos (mul_pos (mul_pos hs hc) (Real.rpow_pos_of_pos hsub_pos _))
    (Real.exp_pos _)) (Real.Gamma_pos_of_pos hs)

private lemma alzerG_eq_zero_of_deriv_eq_zero {s c y : ℝ} (hs : 0 < s) (hc : 0 < c) (hy : 0 < y)
    (hderiv : deriv (alzerH s c) y = 0) : alzerG s c (c * y) = 0 := by
  rw [(hasDerivAt_alzerH hs hc hy).deriv] at hderiv
  rcases mul_eq_zero.1 hderiv with hpre | hexp
  · exact absurd hpre (alzerH_prefactor_pos hs hc hy).ne'
  · exact (Real.exp_eq_one_iff _).1 (sub_eq_zero.1 hexp)

private lemma deriv_alzerH_pos_of_alzerG_pos {s c y : ℝ} (hs : 0 < s) (hc : 0 < c) (hy : 0 < y)
    (hg : 0 < alzerG s c (c * y)) : 0 < deriv (alzerH s c) y := by
  rw [(hasDerivAt_alzerH hs hc hy).deriv]
  exact mul_pos (alzerH_prefactor_pos hs hc hy) (sub_pos.2 (Real.one_lt_exp_iff.2 hg))

private lemma deriv_alzerH_neg_of_alzerG_neg {s c y : ℝ} (hs : 0 < s) (hc : 0 < c) (hy : 0 < y)
    (hg : alzerG s c (c * y) < 0) : deriv (alzerH s c) y < 0 := by
  rw [(hasDerivAt_alzerH hs hc hy).deriv]
  exact mul_neg_of_pos_of_neg (alzerH_prefactor_pos hs hc hy)
    (sub_neg.2 (Real.exp_lt_one_iff.2 hg))

private lemma strictMonoOn_alzerG_one {s : ℝ} (hs : 1 < s) :
    StrictMonoOn (alzerG s 1) (Ioi 0) := by
  intro u hu v hv huv
  simp only [alzerG, Real.one_rpow, mul_one, div_one, sub_self, zero_mul, add_zero]
  exact add_lt_add_right (mul_lt_mul_of_pos_left (strictMonoOn_phi hu hv huv) (by linarith)) _

private lemma alzerH_one_neg {s y : ℝ} (hs : 1 < s) (hy : 0 < y) : alzerH s 1 y < 0 := by
  have hs0 : 0 < s := by linarith
  have hnot_pos : ∀ z : ℝ, 0 < z → ¬ 0 < alzerH s 1 z := by
    intro y₀ hy₀ hpos
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 (tendsto_alzerH_atTop hs0 zero_lt_one)
      (alzerH s 1 y₀) hpos
    let B : ℝ := max y₀ M
    have hy₀B : y₀ ≤ B := le_max_left _ _
    have h0B : 0 ≤ B := hy₀.le.trans hy₀B
    obtain ⟨y₁, hy₁_mem, hy₁_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 h0B)
      (continuous_alzerH hs0 1).continuousOn
    have hy₁_gt : 0 < alzerH s 1 y₁ :=
      lt_of_lt_of_le hpos (hy₁_max ⟨hy₀.le, hy₀B⟩)
    have hy₁_pos : 0 < y₁ := by
      rcases eq_or_lt_of_le hy₁_mem.1 with rfl | hlt
      · rw [alzerH_zero hs0] at hy₁_gt
        exact absurd hy₁_gt (lt_irrefl 0)
      · exact hlt
    have hglobal : ∀ z : ℝ, 0 ≤ z → alzerH s 1 z ≤ alzerH s 1 y₁ := by
      intro z hz
      rcases le_or_gt z B with hzB | hzB
      · exact hy₁_max ⟨hz, hzB⟩
      · have hzM : M ≤ z := (le_max_right y₀ M).trans hzB.le
        have hlt := (abs_lt.1 (hM z hzM)).2
        rw [sub_zero] at hlt
        exact hlt.le.trans (hy₁_max ⟨hy₀.le, hy₀B⟩)
    have hloc : IsLocalMax (alzerH s 1) y₁ :=
      Filter.eventually_of_mem (Ioi_mem_nhds hy₁_pos) fun z hz ↦ hglobal z hz.le
    have hg1 : alzerG s 1 (1 * y₁) = 0 :=
      alzerG_eq_zero_of_deriv_eq_zero hs0 zero_lt_one hy₁_pos hloc.deriv_eq_zero
    rw [one_mul] at hg1
    have hanti : StrictAntiOn (alzerH s 1) (Icc 0 y₁) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc 0 y₁) (continuous_alzerH hs0 1).continuousOn
        fun z hz ↦ ?_
      rw [interior_Icc] at hz
      have hgz : alzerG s 1 (1 * z) < 0 := by
        rw [one_mul, ← hg1]
        exact strictMonoOn_alzerG_one hs hz.1 hy₁_pos hz.2
      exact deriv_alzerH_neg_of_alzerG_neg hs0 zero_lt_one hz.1 hgz
    have hcontr := hanti ⟨le_rfl, hy₁_pos.le⟩ ⟨hy₁_pos.le, le_rfl⟩ hy₁_pos
    rw [alzerH_zero hs0] at hcontr
    linarith
  by_contra hle
  rcases eq_or_lt_of_le (not_lt.1 hle) with heq | hpos
  · obtain ⟨y₁, hy₁, hderiv1⟩ := exists_deriv_eq_zero hy
      (continuous_alzerH hs0 1).continuousOn (by rw [alzerH_zero hs0, heq])
    have hg1 : alzerG s 1 y₁ = 0 := by
      simpa using alzerG_eq_zero_of_deriv_eq_zero hs0 zero_lt_one hy₁.1 hderiv1
    have hmono : StrictMonoOn (alzerH s 1) (Ici y₁) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici y₁) (continuous_alzerH hs0 1).continuousOn
        fun z hz ↦ ?_
      rw [interior_Ici] at hz
      have hgz : 0 < alzerG s 1 (1 * z) := by
        rw [one_mul, ← hg1]
        exact strictMonoOn_alzerG_one hs hy₁.1 (hy₁.1.trans hz) hz
      exact deriv_alzerH_pos_of_alzerG_pos hs0 zero_lt_one (hy₁.1.trans hz) hgz
    have hgt := hmono (mem_Ici.2 hy₁.2.le) (mem_Ici.2 (by linarith [hy₁.2])) (lt_add_one y)
    rw [← heq] at hgt
    exact hnot_pos (y + 1) (by linarith) hgt
  · exact hnot_pos y hy hpos

private lemma alzerG_lower_neg_of_le {s u₁ u₂ : ℝ} (hs : 1 < s) (hu₁ : 0 < u₁) (hu₁₂ : u₁ < u₂)
    (hle : alzerG s (Real.alzerLowerConst s) u₁ ≤ 0) :
    alzerG s (Real.alzerLowerConst s) u₂ < 0 := by
  let c : ℝ := Real.alzerLowerConst s
  have hs0 : 0 < s := by linarith
  have hc : 0 < c := Real.alzerLowerConst_pos hs0
  have hGc : Real.Gamma (s + 1) * c ^ s = 1 := by
    have hGpos : 0 < Real.Gamma (s + 1) := Real.Gamma_pos_of_pos (by linarith)
    have hcpow : c ^ s = (Real.Gamma (s + 1))⁻¹ := by
      dsimp [c]
      rw [Real.alzerLowerConst_def, ← Real.rpow_mul hGpos.le,
        show -(1 / s) * s = -1 by field_simp, Real.rpow_neg_one]
    rw [hcpow, mul_inv_cancel₀ hGpos.ne']
  have hg_eq : ∀ u : ℝ, alzerG s c u = (s - 1) * phi u + (1 - 1 / c) * u := fun u ↦ by
    simp only [alzerG, hGc, Real.log_one, neg_zero, zero_add]
  have hg_deriv : ∀ u : ℝ, 0 < u →
      HasDerivAt (alzerG s c) ((s - 1) * phiDeriv u + (1 - 1 / c)) u := fun u hu ↦ by
    have h1 := ((hasDerivAt_phi hu).const_mul (s - 1)).add ((hasDerivAt_id u).const_mul (1 - 1 / c))
    refine (h1.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by simp [hg_eq t])).congr_deriv ?_
    ring
  let gExt : ℝ → ℝ := fun u ↦ if 0 < u then alzerG s c u else 0
  have hgExt_pos : ∀ u : ℝ, 0 < u → gExt u = alzerG s c u := fun u hu ↦ by simp [gExt, hu]
  have hgExt_deriv : ∀ u : ℝ, 0 < u →
      HasDerivAt gExt ((s - 1) * phiDeriv u + (1 - 1 / c)) u := fun u hu ↦
    (hg_deriv u hu).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hu) fun t ht ↦ hgExt_pos t ht)
  have hgExt_tendsto : Tendsto gExt (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (alzerG s c) (𝓝[>] 0) (𝓝 0) := by
      have hlim : Tendsto (fun u : ℝ ↦ (s - 1) * phi u + (1 - 1 / c) * u) (𝓝[>] 0)
          (𝓝 ((s - 1) * 0 + (1 - 1 / c) * 0)) :=
        (tendsto_phi_nhdsGT_zero.const_mul (s - 1)).add
          (continuousWithinAt_id.tendsto.const_mul (1 - 1 / c))
      simpa using hlim.congr' (Filter.Eventually.of_forall fun u ↦ (hg_eq u).symm)
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    exact (hgExt_pos u hu).symm
  have hgExt_cont0 : ContinuousWithinAt gExt (Ici 0) 0 := by
    have hici : insert (0 : ℝ) (Ioi 0) = Ici 0 := by
      ext x
      simp [le_iff_eq_or_lt, eq_comm]
    rw [← hici, continuousWithinAt_insert_self, ContinuousWithinAt,
      show gExt 0 = 0 by simp [gExt]]
    exact hgExt_tendsto
  have hgExt_cont : ContinuousOn gExt (Ici 0) := fun u hu ↦ by
    rcases eq_or_lt_of_le hu with rfl | hpos
    · exact hgExt_cont0
    · exact (hgExt_deriv u hpos).continuousAt.continuousWithinAt
  have hgExt_diff : DifferentiableOn ℝ gExt (Ioi 0) := fun u hu ↦
    (hgExt_deriv u hu).differentiableAt.differentiableWithinAt
  obtain ⟨ξ₁, hξ₁, hdξ₁⟩ := exists_deriv_eq_slope gExt hu₁
    (hgExt_cont.mono Icc_subset_Ici_self) (hgExt_diff.mono Ioo_subset_Ioi_self)
  obtain ⟨ξ₂, hξ₂, hdξ₂⟩ := exists_deriv_eq_slope gExt hu₁₂
    (hgExt_cont.mono fun x hx ↦ mem_Ici.2 (hu₁.le.trans hx.1))
    (hgExt_diff.mono fun x hx ↦ mem_Ioi.2 (hu₁.trans hx.1))
  rw [(hgExt_deriv ξ₁ hξ₁.1).deriv, hgExt_pos u₁ hu₁, show gExt 0 = 0 by simp [gExt],
    sub_zero, sub_zero] at hdξ₁
  rw [(hgExt_deriv ξ₂ (hu₁.trans hξ₂.1)).deriv, hgExt_pos u₂ (hu₁.trans hu₁₂),
    hgExt_pos u₁ hu₁] at hdξ₂
  have hd_lt : (s - 1) * phiDeriv ξ₂ + (1 - 1 / c) < (s - 1) * phiDeriv ξ₁ + (1 - 1 / c) := by
    have hphi_lt : phiDeriv ξ₂ < phiDeriv ξ₁ :=
      strictAntiOn_phiDeriv (mem_Ioi.2 hξ₁.1) (mem_Ioi.2 (hu₁.trans hξ₂.1)) (hξ₁.2.trans hξ₂.1)
    linarith [mul_lt_mul_of_pos_left hphi_lt (sub_pos.2 hs)]
  have hd₁_nonpos : (s - 1) * phiDeriv ξ₁ + (1 - 1 / c) ≤ 0 := by
    rw [hdξ₁]
    exact div_nonpos_of_nonpos_of_nonneg hle hu₁.le
  have hd₂_neg : (alzerG s c u₂ - alzerG s c u₁) / (u₂ - u₁) < 0 := by
    rw [← hdξ₂]
    exact hd_lt.trans_le hd₁_nonpos
  have hsub_neg : alzerG s c u₂ - alzerG s c u₁ < 0 := by
    by_contra hge
    exact absurd hd₂_neg (not_lt.2 (div_nonneg (not_lt.1 hge) (sub_pos.2 hu₁₂).le))
  linarith

private lemma alzerH_lower_pos {s y : ℝ} (hs : 1 < s) (hy : 0 < y) :
    0 < alzerH s (Real.alzerLowerConst s) y := by
  let c : ℝ := Real.alzerLowerConst s
  have hs0 : 0 < s := by linarith
  have hc : 0 < c := Real.alzerLowerConst_pos hs0
  have hnot_neg : ∀ z : ℝ, 0 < z → ¬ alzerH s c z < 0 := by
    intro y₀ hy₀ hneg
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 (tendsto_alzerH_atTop hs0 hc) (-alzerH s c y₀)
      (neg_pos.2 hneg)
    let B : ℝ := max y₀ M
    have hy₀B : y₀ ≤ B := le_max_left _ _
    have h0B : 0 ≤ B := hy₀.le.trans hy₀B
    obtain ⟨y₁, hy₁_mem, hy₁_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 h0B)
      (continuous_alzerH hs0 c).continuousOn
    have hy₁_lt : alzerH s c y₁ < 0 :=
      lt_of_le_of_lt (hy₁_min ⟨hy₀.le, hy₀B⟩) hneg
    have hy₁_pos : 0 < y₁ := by
      rcases eq_or_lt_of_le hy₁_mem.1 with rfl | hlt
      · rw [alzerH_zero hs0] at hy₁_lt
        exact absurd hy₁_lt (lt_irrefl 0)
      · exact hlt
    have hglobal : ∀ z : ℝ, 0 ≤ z → alzerH s c y₁ ≤ alzerH s c z := by
      intro z hz
      rcases le_or_gt z B with hzB | hzB
      · exact hy₁_min ⟨hz, hzB⟩
      · have hzM : M ≤ z := (le_max_right y₀ M).trans hzB.le
        have hlt := (abs_lt.1 (hM z hzM)).1
        rw [sub_zero, neg_neg] at hlt
        exact (hy₁_min ⟨hy₀.le, hy₀B⟩).trans hlt.le
    have hloc : IsLocalMin (alzerH s c) y₁ :=
      Filter.eventually_of_mem (Ioi_mem_nhds hy₁_pos) fun z hz ↦ hglobal z hz.le
    have hg1 : alzerG s c (c * y₁) = 0 :=
      alzerG_eq_zero_of_deriv_eq_zero hs0 hc hy₁_pos hloc.deriv_eq_zero
    have hanti : StrictAntiOn (alzerH s c) (Ici y₁) := by
      refine strictAntiOn_of_deriv_neg (convex_Ici y₁) (continuous_alzerH hs0 c).continuousOn
        fun z hz ↦ ?_
      rw [interior_Ici] at hz
      have hgz : alzerG s c (c * z) < 0 :=
        alzerG_lower_neg_of_le hs (mul_pos hc hy₁_pos) (mul_lt_mul_of_pos_left hz hc) hg1.le
      exact deriv_alzerH_neg_of_alzerG_neg hs0 hc (hy₁_pos.trans hz) hgz
    have hy₁_1 : alzerH s c (y₁ + 1) < alzerH s c y₁ :=
      hanti (mem_Ici.2 le_rfl) (mem_Ici.2 (by linarith)) (lt_add_one y₁)
    have htail_le : 0 ≤ alzerH s c (y₁ + 1) := by
      refine le_of_tendsto (tendsto_alzerH_atTop hs0 hc) ?_
      filter_upwards [eventually_ge_atTop (y₁ + 1)] with z hz
      exact hanti.antitoneOn (mem_Ici.2 (by linarith)) (mem_Ici.2 (by linarith)) hz
    linarith
  by_contra hge
  rcases eq_or_lt_of_le (not_lt.1 hge) with heq | hneg
  · obtain ⟨y₁, hy₁, hderiv1⟩ := exists_deriv_eq_zero hy
      (continuous_alzerH hs0 c).continuousOn (by rw [alzerH_zero hs0, heq])
    have hg1 : alzerG s c (c * y₁) = 0 :=
      alzerG_eq_zero_of_deriv_eq_zero hs0 hc hy₁.1 hderiv1
    have hanti : StrictAntiOn (alzerH s c) (Ici y₁) := by
      refine strictAntiOn_of_deriv_neg (convex_Ici y₁) (continuous_alzerH hs0 c).continuousOn
        fun z hz ↦ ?_
      rw [interior_Ici] at hz
      have hgz : alzerG s c (c * z) < 0 :=
        alzerG_lower_neg_of_le hs (mul_pos hc hy₁.1) (mul_lt_mul_of_pos_left hz hc) hg1.le
      exact deriv_alzerH_neg_of_alzerG_neg hs0 hc (hy₁.1.trans hz) hgz
    have hlt := hanti (mem_Ici.2 hy₁.2.le) (mem_Ici.2 (by linarith [hy₁.2])) (lt_add_one y)
    change alzerH s c y = 0 at heq
    rw [heq] at hlt
    exact hnot_neg (y + 1) (by linarith) hlt
  · exact hnot_neg y hy hneg

end AlzerHelpers

/-! ### Alzer's inequalities for the regularized lower incomplete Gamma function -/

public section

namespace Real

/-- **Alzer's strict upper bound.** For `1 < s` and `0 < x`,
`P(s, x) < (1 - exp (-x)) ^ s`. -/
theorem regularizedGamma_lt_one_sub_exp_rpow {s x : ℝ} (hs : 1 < s) (hx : 0 < x) :
    TauCeti.regularizedGamma s x < (1 - Real.exp (-x)) ^ s := by
  have hs0 : 0 < s := by linarith
  have hG : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hs0
  have hH : alzerH s 1 x < 0 := alzerH_one_neg hs hx
  rw [TauCeti.regularizedGamma_eq_div, div_lt_iff₀ hG]
  dsimp [alzerH] at hH
  rw [neg_one_mul] at hH
  linarith

/-- **Alzer's upper bound.** For `1 ≤ s` and `0 ≤ x`,
`P(s, x) ≤ (1 - exp (-x)) ^ s`. -/
theorem regularizedGamma_le_one_sub_exp_rpow {s x : ℝ} (hs : 1 ≤ s) (hx : 0 ≤ x) :
    TauCeti.regularizedGamma s x ≤ (1 - Real.exp (-x)) ^ s := by
  rcases eq_or_lt_of_le hs with rfl | hs_lt
  · rw [TauCeti.regularizedGamma_one hx, Real.rpow_one]
  · rcases eq_or_lt_of_le hx with rfl | hx_lt
    · simp [(by linarith : (0 : ℝ) < s).ne']
    · exact (regularizedGamma_lt_one_sub_exp_rpow hs_lt hx_lt).le

/-- **Alzer's strict lower bound.** For `1 < s` and `0 < x`,
`(1 - exp (-(Real.alzerLowerConst s * x))) ^ s < P(s, x)`. -/
theorem one_sub_exp_rpow_lt_regularizedGamma {s x : ℝ} (hs : 1 < s) (hx : 0 < x) :
    (1 - Real.exp (-(Real.alzerLowerConst s * x))) ^ s < TauCeti.regularizedGamma s x := by
  have hs0 : 0 < s := by linarith
  have hG : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hs0
  have hH : 0 < alzerH s (Real.alzerLowerConst s) x := alzerH_lower_pos hs hx
  rw [TauCeti.regularizedGamma_eq_div, lt_div_iff₀ hG]
  dsimp [alzerH] at hH
  rw [neg_mul] at hH
  linarith

/-- **Alzer's lower bound.** For `1 ≤ s` and `0 ≤ x`,
`(1 - exp (-(Real.alzerLowerConst s * x))) ^ s ≤ P(s, x)`. -/
theorem one_sub_exp_rpow_le_regularizedGamma {s x : ℝ} (hs : 1 ≤ s) (hx : 0 ≤ x) :
    (1 - Real.exp (-(Real.alzerLowerConst s * x))) ^ s ≤ TauCeti.regularizedGamma s x := by
  rcases eq_or_lt_of_le hs with rfl | hs_lt
  · rw [Real.alzerLowerConst_one, one_mul, TauCeti.regularizedGamma_one hx, Real.rpow_one]
  · rcases eq_or_lt_of_le hx with rfl | hx_lt
    · simp [(by linarith : (0 : ℝ) < s).ne']
    · exact (one_sub_exp_rpow_lt_regularizedGamma hs_lt hx_lt).le

/-! ### Dual bounds for the regularized upper incomplete Gamma function and Erlang sums -/

/-- **Alzer's strict lower bound for `regularizedUpperGamma`.** For `1 < s` and `0 < x`,
`1 - (1 - exp (-x)) ^ s < Q(s, x)`. -/
theorem regularizedUpperGamma_gt_one_sub {s x : ℝ} (hs : 1 < s) (hx : 0 < x) :
    1 - (1 - Real.exp (-x)) ^ s < regularizedUpperGamma s x := by
  rw [regularizedUpperGamma_eq_one_sub (by linarith : 0 < s)]
  linarith [regularizedGamma_lt_one_sub_exp_rpow hs hx]

/-- **Alzer's lower bound for `regularizedUpperGamma`.** For `1 ≤ s` and `0 ≤ x`,
`1 - (1 - exp (-x)) ^ s ≤ Q(s, x)`. -/
theorem regularizedUpperGamma_ge_one_sub {s x : ℝ} (hs : 1 ≤ s) (hx : 0 ≤ x) :
    1 - (1 - Real.exp (-x)) ^ s ≤ regularizedUpperGamma s x := by
  rw [regularizedUpperGamma_eq_one_sub (by linarith : 0 < s)]
  linarith [regularizedGamma_le_one_sub_exp_rpow hs hx]

/-- **Alzer's strict upper bound for `regularizedUpperGamma`.** For `1 < s` and `0 < x`,
`Q(s, x) < 1 - (1 - exp (-(alzerLowerConst s * x))) ^ s`. -/
theorem regularizedUpperGamma_lt_one_sub {s x : ℝ} (hs : 1 < s) (hx : 0 < x) :
    regularizedUpperGamma s x < 1 - (1 - Real.exp (-(alzerLowerConst s * x))) ^ s := by
  rw [regularizedUpperGamma_eq_one_sub (by linarith : 0 < s)]
  linarith [one_sub_exp_rpow_lt_regularizedGamma hs hx]

/-- **Alzer's upper bound for `regularizedUpperGamma`.** For `1 ≤ s` and `0 ≤ x`,
`Q(s, x) ≤ 1 - (1 - exp (-(alzerLowerConst s * x))) ^ s`. -/
theorem regularizedUpperGamma_le_one_sub {s x : ℝ} (hs : 1 ≤ s) (hx : 0 ≤ x) :
    regularizedUpperGamma s x ≤ 1 - (1 - Real.exp (-(alzerLowerConst s * x))) ^ s := by
  rw [regularizedUpperGamma_eq_one_sub (by linarith : 0 < s)]
  linarith [one_sub_exp_rpow_le_regularizedGamma hs hx]

/-- Scaled Erlang survival bounds: for `1 ≤ m` and `0 ≤ x`,
`1 - (1 - exp (-m * x)) ^ m ≤ Q(m, m * x) ≤ 1 - (1 - exp (-(alzerLowerConst m * (m * x)))) ^ m`. -/
theorem regularizedUpperGamma_nat_mul_bounds {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 ≤ x) :
    1 - (1 - Real.exp (-(m : ℝ) * x)) ^ m ≤ regularizedUpperGamma m ((m : ℝ) * x) ∧
      regularizedUpperGamma m ((m : ℝ) * x) ≤
        1 - (1 - Real.exp (-(alzerLowerConst m * ((m : ℝ) * x)))) ^ m := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.2 hm
  have hmx : 0 ≤ (m : ℝ) * x := mul_nonneg (Nat.cast_nonneg m) hx
  have hlo := regularizedUpperGamma_ge_one_sub hm1 hmx
  have hhi := regularizedUpperGamma_le_one_sub hm1 hmx
  rw [rpow_natCast, ← neg_mul] at hlo
  rw [rpow_natCast] at hhi
  exact ⟨hlo, hhi⟩

/-- Alternating binomial expansion
`1 - (1 - t) ^ m = ∑ l ∈ Icc 1 m, (m.choose l) * (-1) ^ (l + 1) * t ^ l` for `m : ℕ`, `t : ℝ`. -/
theorem one_sub_one_sub_pow_eq_sum (m : ℕ) (t : ℝ) :
    1 - (1 - t) ^ m =
      ∑ l ∈ Finset.Icc 1 m, (m.choose l : ℝ) * (-1 : ℝ) ^ (l + 1) * t ^ l := by
  have hpow : (1 - t) ^ m =
      ∑ l ∈ Finset.range (m + 1), (m.choose l : ℝ) * (-1 : ℝ) ^ l * t ^ l := by
    rw [sub_eq_add_neg, add_comm 1 (-t), add_pow (-t) 1 m]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [one_pow, mul_one, show (-t) ^ l = (-1 : ℝ) ^ l * t ^ l by rw [← mul_pow, neg_one_mul]]
    ring
  have hIco : Finset.Ico 1 m.succ = Finset.Icc 1 m := by
    ext l
    simp
  rw [hpow, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos m), hIco]
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one]
  rw [sub_add_eq_sub_sub, sub_self, zero_sub, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [pow_succ']
  ring

/-- Lower Alzer inequality expressed directly on the finite Poisson upper-tail sum
`exp (-x) * ∑ k ∈ Finset.range n, x ^ k / k!` for every `n : ℕ` and `x ≥ 0`. -/
theorem one_sub_one_sub_exp_pow_le_exp_mul_sum_div_factorial
    (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    1 - (1 - Real.exp (-x)) ^ n ≤
      Real.exp (-x) * ∑ k ∈ Finset.range n, x ^ k / (k.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [← regularizedUpperGamma_natCast hn.ne' hx]
    simpa [rpow_natCast] using regularizedUpperGamma_ge_one_sub (Nat.one_le_cast.2 hn) hx

/-- Upper Alzer inequality expressed directly on the finite Poisson upper-tail sum
`exp (-x) * ∑ k ∈ Finset.range n, x ^ k / k!` for every `n : ℕ` and `x ≥ 0`. -/
theorem exp_mul_sum_div_factorial_le_one_sub_exp_pow
    (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) * ∑ k ∈ Finset.range n, x ^ k / (k.factorial : ℝ) ≤
      1 - (1 - Real.exp (-(alzerLowerConst n * x))) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [← regularizedUpperGamma_natCast hn.ne' hx]
    simpa [rpow_natCast] using regularizedUpperGamma_le_one_sub (Nat.one_le_cast.2 hn) hx

/-! ### Equality case and sharpness witnesses -/

/-- At shape `s = 1` and `0 ≤ x`, both Alzer bounds reduce to equality:
`P(1, x) = 1 - exp (-x)`. -/
theorem regularizedGamma_one_eq_one_sub_exp {x : ℝ} (hx : 0 ≤ x) :
    TauCeti.regularizedGamma 1 x = 1 - Real.exp (-x) :=
  TauCeti.regularizedGamma_one hx

/-- Reversal for `0 < s < 1`: at `s = 1 / 2`, there exists `x > 0` where Alzer's upper bound
reverses, `(1 - exp (-x)) ^ (1 / 2) < P(1 / 2, x)`. -/
theorem exists_one_sub_exp_rpow_lt_regularizedGamma_half :
    ∃ x > 0, (1 - Real.exp (-x)) ^ (1 / 2 : ℝ) < TauCeti.regularizedGamma (1 / 2) x := by
  refine ⟨(1 / 16 : ℝ), by norm_num, ?_⟩
  have hlt1 : 1 - Real.exp (-(1 / 16 : ℝ)) < 1 / 16 := by
    linarith [Real.add_one_lt_exp (by norm_num : -(1 / 16 : ℝ) ≠ 0)]
  have hpos1 : 0 < 1 - Real.exp (-(1 / 16 : ℝ)) :=
    sub_pos.2 (Real.exp_lt_one_iff.2 (by norm_num))
  have hlhs : (1 - Real.exp (-(1 / 16 : ℝ))) ^ (1 / 2 : ℝ) < 1 / 4 := by
    calc
      (1 - Real.exp (-(1 / 16 : ℝ))) ^ (1 / 2 : ℝ)
          < (1 / 16 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_lt_rpow hpos1.le hlt1 (by norm_num)
      _ = 1 / 4 := by
          rw [← Real.sqrt_eq_rpow, show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(1 / 16 : ℝ)))
      volume 0 (1 / 16) :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).mul_const _
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-t))
      volume 0 (1 / 16) :=
    TauCeti.intervalIntegrable_rpow_mul_exp_neg (by norm_num) 0 (1 / 16)
  have hmono :
      ∫ t in (0 : ℝ)..(1 / 16), t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(1 / 16 : ℝ)) ≤
        ∫ t in (0 : ℝ)..(1 / 16), t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-t) := by
    refine intervalIntegral.integral_mono_on (by norm_num) hint1 hint2 fun t ht ↦ ?_
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ht.2))
      (Real.rpow_nonneg ht.1 _)
  rw [intervalIntegral.integral_mul_const, integral_rpow (Or.inl (by norm_num)),
    Real.zero_rpow (by norm_num), sub_zero] at hmono
  have hpow16 : (1 / 16 : ℝ) ^ ((1 / 2 : ℝ) - 1 + 1) = 1 / 4 := by
    rw [show (1 / 2 : ℝ) - 1 + 1 = 1 / 2 by ring, ← Real.sqrt_eq_rpow,
      show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hpow16] at hmono
  have hlow_int : (1 / 2 : ℝ) * Real.exp (-(1 / 16 : ℝ)) ≤
      TauCeti.lowerIncompleteGamma (1 / 2) (1 / 16) := by
    rw [TauCeti.lowerIncompleteGamma_eq_integral (by norm_num)]
    linarith
  have hpi : Real.pi * Real.exp (1 / 8 : ℝ) < 4 := by
    have hexp : Real.exp (1 / 8 : ℝ) ≤ 8 / 7 := by
      have h := Real.exp_bound_div_one_sub_of_interval
        (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num)
      linarith
    calc
      Real.pi * Real.exp (1 / 8 : ℝ)
          ≤ Real.pi * (8 / 7) := mul_le_mul_of_nonneg_left hexp Real.pi_pos.le
      _ < 3.15 * (8 / 7) := by linarith [Real.pi_lt_d2]
      _ < 4 := by norm_num
  have hsqrt_pi : Real.sqrt Real.pi * Real.exp (1 / 16 : ℝ) < 2 := by
    have hsq : (Real.sqrt Real.pi * Real.exp (1 / 16 : ℝ)) ^ 2 < 2 ^ 2 := by
      have e1 : Real.exp (1 / 16 : ℝ) ^ 2 = Real.exp (1 / 8 : ℝ) := by
        rw [sq, ← Real.exp_add]; norm_num
      rw [mul_pow, Real.sq_sqrt Real.pi_pos.le, e1]
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
  have hrhs : (1 / 4 : ℝ) < TauCeti.regularizedGamma (1 / 2) (1 / 16) := by
    rw [TauCeti.regularizedGamma_eq_div, Real.Gamma_one_half_eq]
    have h1 : (1 / 4 : ℝ) < ((1 / 2 : ℝ) * Real.exp (-(1 / 16 : ℝ))) / Real.sqrt Real.pi := by
      rw [lt_div_iff₀ (Real.sqrt_pos.2 Real.pi_pos), Real.exp_neg, ← div_eq_mul_inv]
      have hexp_pos : 0 < Real.exp (1 / 16 : ℝ) := Real.exp_pos _
      rw [lt_div_iff₀ hexp_pos]
      calc
        (1 / 4 : ℝ) * Real.sqrt Real.pi * Real.exp (1 / 16 : ℝ)
            = (1 / 4 : ℝ) * (Real.sqrt Real.pi * Real.exp (1 / 16 : ℝ)) := by ring
        _ < (1 / 4 : ℝ) * 2 := by linarith
        _ = 1 / 2 := by norm_num
    exact h1.trans_le (div_le_div_of_nonneg_right hlow_int (Real.sqrt_pos.2 Real.pi_pos).le)
  exact hlhs.trans hrhs

/-- Sharpness of `Real.alzerLowerConst 2`: for every `c > Real.alzerLowerConst 2`, there exists
`x > 0` such that `P(2, x) < (1 - exp (-(c * x))) ^ (2 : ℝ)`. -/
theorem exists_regularizedGamma_lt_one_sub_exp_of_gt_alzerLowerConst :
    ∀ c, Real.alzerLowerConst 2 < c →
      ∃ x > 0, TauCeti.regularizedGamma 2 x < (1 - Real.exp (-(c * x))) ^ (2 : ℝ) := by
  intro c hc
  have hc0 : 0 < Real.alzerLowerConst 2 := Real.alzerLowerConst_pos zero_lt_two
  have hc_pos : 0 < c := hc0.trans hc
  have hderiv : HasDerivAt (fun x : ℝ ↦ Real.exp (-(c * x))) (-c) 0 := by
    have hmul : HasDerivAt (fun x : ℝ ↦ -(c * x)) (-c) 0 := by
      have h0 : HasDerivAt (fun x : ℝ ↦ c * x) c 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul c
      exact h0.neg.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    simpa using hmul.exp
  have hslope : Tendsto (slope (fun x : ℝ ↦ Real.exp (-(c * x))) 0) (𝓝[≠] 0) (𝓝 (-c)) :=
    hasDerivAt_iff_tendsto_slope.1 hderiv
  have hquot : Tendsto (fun x : ℝ ↦ (1 - Real.exp (-(c * x))) / x) (𝓝[>] 0) (𝓝 c) := by
    have hneg : Tendsto (fun x : ℝ ↦ -slope (fun t : ℝ ↦ Real.exp (-(c * t))) 0 x)
        (𝓝[≠] 0) (𝓝 c) := by
      simpa using hslope.neg
    refine (hneg.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [slope_def_field, sub_zero, mul_zero, neg_zero, Real.exp_zero]
    ring
  have hev : ∀ᶠ x : ℝ in 𝓝[>] 0, Real.alzerLowerConst 2 < (1 - Real.exp (-(c * x))) / x :=
    hquot.eventually_const_lt hc
  obtain ⟨x, hx_lt, hx_mem⟩ := (hev.and self_mem_nhdsWithin).exists
  have hx : 0 < x := hx_mem
  refine ⟨x, hx, ?_⟩
  have hmul_lt : Real.alzerLowerConst 2 * x < 1 - Real.exp (-(c * x)) :=
    (lt_div_iff₀ hx).1 hx_lt
  have hc2_sq : (Real.alzerLowerConst 2) ^ 2 = 1 / 2 := by
    have hc2 : Real.alzerLowerConst (2 : ℕ) = ((2 : ℕ)! : ℝ) ^ (-(1 / ((2 : ℕ) : ℝ))) :=
      Real.alzerLowerConst_natCast (by norm_num)
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by rfl, hc2, Nat.factorial_two, Nat.cast_two,
      ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    norm_num
  have hsq_lt : (1 / 2 : ℝ) * x ^ 2 < (1 - Real.exp (-(c * x))) ^ (2 : ℝ) := by
    have h1 : (Real.alzerLowerConst 2 * x) ^ 2 < (1 - Real.exp (-(c * x))) ^ 2 := by
      simpa only [sq] using mul_self_lt_mul_self (mul_nonneg hc0.le hx.le) hmul_lt
    rw [mul_pow, hc2_sq, ← Real.rpow_two (1 - Real.exp (-(c * x)))] at h1
    exact h1
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ t ^ ((2 : ℝ) - 1) * Real.exp (-t)) volume 0 x :=
    TauCeti.intervalIntegrable_rpow_mul_exp_neg (by norm_num) 0 x
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ t ^ ((2 : ℝ) - 1) * (1 : ℝ)) volume 0 x :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).mul_const 1
  have hmono :
      ∫ t in (0 : ℝ)..x, t ^ ((2 : ℝ) - 1) * Real.exp (-t) ≤
        ∫ t in (0 : ℝ)..x, t ^ ((2 : ℝ) - 1) * (1 : ℝ) := by
    refine intervalIntegral.integral_mono_on hx.le hint1 hint2 fun t ht ↦ ?_
    exact mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2 (neg_nonpos.2 ht.1))
      (Real.rpow_nonneg ht.1 _)
  rw [intervalIntegral.integral_mul_const, integral_rpow (Or.inl (by norm_num)),
    Real.zero_rpow (by norm_num), sub_zero] at hmono
  have hpow2 : x ^ ((2 : ℝ) - 1 + 1) = x ^ 2 := by
    rw [show (2 : ℝ) - 1 + 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hpow2] at hmono
  have hgamma2 : TauCeti.regularizedGamma 2 x ≤ (1 / 2 : ℝ) * x ^ 2 := by
    rw [TauCeti.regularizedGamma_eq_div, Real.Gamma_two, div_one,
      TauCeti.lowerIncompleteGamma_eq_integral hx.le]
    linarith
  exact hgamma2.trans_lt hsq_lt

end Real

end

end
