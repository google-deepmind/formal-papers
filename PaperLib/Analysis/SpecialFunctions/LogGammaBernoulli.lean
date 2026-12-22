module

public import PaperLib.Analysis.SpecialFunctions.CosineIntegral.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.ZetaValues

import PaperLib.Analysis.SpecialFunctions.BarnesG
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Cosine Fourier Integrals of `log ∘ Gamma`, `ζ'(-2n)`, and Espinosa–Moll Bernoulli Moments

This module establishes Kummer's Fourier cosine coefficients of `Real.log (Real.sin (π * α))` and
`Real.log (Real.Gamma α)` on `[0, 1]`, the integral representation of `Real.cosineIntegral` on
`(0, ∞)`, the exact closed form of `deriv riemannZeta (-2 * n)` at negative even integers, the
Dirichlet series representation of `-(deriv riemannZeta k).re` for `k ≥ 2`, and the Espinosa–Moll
formulas for all Bernoulli polynomial moments `∫ x in 0..1, bernoulliFun m x * log (Gamma x)`.

## Main declarations

* `Real.intervalIntegrable_cos_mul_log_Gamma`, `Real.integral_cos_two_pi_mul_log_sin_pi`,
  `Real.integral_cos_two_pi_mul_log_Gamma`, `Real.integral_cos_two_pi_mul_log_Gamma_one`:
  integrability and Fourier cosine integrals of `log (sin (π * α))` and `log (Gamma α)` on `[0, 1]`.
* `Real.cosineIntegral_eq_gamma_add_log_add_integral`: integral representation
  `Ci(x) = γ + log x + ∫ t in 0..x, (cos t - 1) / t` for `x > 0`.
* `Complex.deriv_riemannZeta_neg_two_mul`, `Real.deriv_riemannZeta_neg_two_mul_re`:
  exact evaluation of `ζ'(-2n)` and `Re (ζ'(-2n))` for `n ≥ 1`.
* `Real.hasSum_log_div_pow_eq_neg_deriv_riemannZeta`: Dirichlet series
  `∑ (n : ℕ), log (n + 1) / (n + 1) ^ k = -Re (ζ'(k))` for `k ≥ 2`.
* `Real.integral_bernoulliFun_mul_log_Gamma_zero`,
  `Real.integral_bernoulliFun_mul_log_Gamma_one`,
  `Real.integral_bernoulliFun_mul_log_Gamma_even`,
  `Real.integral_bernoulliFun_mul_log_Gamma_two`,
  `Real.integral_bernoulliFun_mul_log_Gamma_odd`:
  Espinosa–Moll Bernoulli polynomial integrals of `log ∘ Gamma` on `[0, 1]`.

## References

* Óscar Ciaurri, *Fractional moments*, arXiv:2110.11643 (2021) (source licensed under CC0 1.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Nat

namespace Complex

/-- Derivative of `riemannZeta` at negative even integers `-2 * n` (`n ≥ 1`):
`ζ'(-2n) = (-1)^n * (2n)! * ζ(2n + 1) / (2 * (2π)^{2n})`. -/
theorem deriv_riemannZeta_neg_two_mul {n : ℕ} (hn : 1 ≤ n) :
    deriv riemannZeta (-((2 * n : ℕ) : ℂ)) =
      (-1 : ℂ) ^ n * ((2 * n).factorial : ℂ) * riemannZeta (2 * n + 1) /
        (2 * (2 * (Real.pi : ℂ)) ^ (2 * n)) := by
  let s₀ : ℂ := 2 * (n : ℂ) + 1
  have hs₀_re : (1 : ℝ) < s₀.re := by
    have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp [s₀]; simp; linarith
  let A : ℂ → ℂ := fun s ↦ 2 * ((2 * (Real.pi : ℂ)) ^ (-s)) * Gamma s * riemannZeta s
  let C : ℂ → ℂ := fun s ↦ cos ((Real.pi : ℂ) * s / 2)
  have hev : (fun s : ℂ ↦ riemannZeta (1 - s)) =ᶠ[𝓝 s₀] fun s ↦ A s * C s := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hs₀_re] with s
      (hs : 1 < s.re)
    rw [riemannZeta_one_sub (fun m h ↦ by
        have hre := congr_arg re h; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m])
      (fun h ↦ by simp [h] at hs)]
    dsimp [A, C]; ring
  have hneg_ne : (-((2 * n : ℕ) : ℂ)) ≠ 1 := fun h ↦ by
    have hre := congr_arg re h; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hd_lhs : HasDerivAt (fun s : ℂ ↦ riemannZeta (1 - s))
      (-deriv riemannZeta (-((2 * n : ℕ) : ℂ))) s₀ := by
    have h1 : (1 : ℂ) - s₀ = -((2 * n : ℕ) : ℂ) := by dsimp [s₀]; push_cast; ring
    simpa [Function.comp_def] using (show HasDerivAt riemannZeta
      (deriv riemannZeta (-((2 * n : ℕ) : ℂ))) ((1 : ℂ) - s₀) by
        rw [h1]; exact (differentiableAt_riemannZeta hneg_ne).hasDerivAt).comp s₀
      ((hasDerivAt_id s₀).const_sub 1)
  have hA_diff : DifferentiableAt ℂ A s₀ := by
    have h1 : DifferentiableAt ℂ (fun s : ℂ ↦ (2 * (Real.pi : ℂ)) ^ (-s)) s₀ :=
      ((hasDerivAt_neg s₀).const_cpow
        (Or.inl (by exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'))).differentiableAt
    have h2 : DifferentiableAt ℂ Gamma s₀ :=
      differentiableAt_Gamma s₀ fun m h ↦ by
        have hre := congr_arg re h; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
    have h3 : DifferentiableAt ℂ riemannZeta s₀ :=
      differentiableAt_riemannZeta fun h ↦ by rw [h] at hs₀_re; norm_num at hs₀_re
    exact (((differentiableAt_const (2 : ℂ)).mul h1).mul h2).mul h3
  have harg : (Real.pi : ℂ) * s₀ / 2 = (((n : ℝ) * Real.pi + Real.pi / 2 : ℝ) : ℂ) := by
    dsimp [s₀]; push_cast; ring
  have hC_zero : C s₀ = 0 := by
    dsimp [C]; rw [harg, ← ofReal_cos, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero,
      ofReal_zero]
  have hsin_val : sin ((Real.pi : ℂ) * s₀ / 2) = (-1 : ℂ) ^ n := by
    rw [harg, ← ofReal_sin, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]; push_cast; rfl
  have hd_c : HasDerivAt C (-(Real.pi : ℂ) / 2 * (-1 : ℂ) ^ n) s₀ := by
    have hc := (hasDerivAt_cos ((Real.pi : ℂ) * s₀ / 2)).comp s₀
      (((hasDerivAt_id s₀).const_mul (Real.pi : ℂ)).div_const (2 : ℂ))
    exact (hc.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by rw [hsin_val]; ring)
  have heq := hd_lhs.unique ((hA_diff.hasDerivAt.mul hd_c).congr_of_eventuallyEq hev)
  rw [hC_zero, mul_zero, zero_add] at heq
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hA_val : A s₀ =
      2 * ((2 * (Real.pi : ℂ)) ^ (2 * n + 1))⁻¹ * ((2 * n).factorial : ℂ) *
        riemannZeta (2 * n + 1) := by
    dsimp [A]
    have hs₀_nat : s₀ = ((2 * n + 1 : ℕ) : ℂ) := by dsimp [s₀]; push_cast; ring
    rw [cpow_neg, hs₀_nat, cpow_natCast,
      show ((2 * n + 1 : ℕ) : ℂ) = ((2 * n : ℕ) : ℂ) + 1 by push_cast; ring,
      Gamma_nat_eq_factorial,
      show ((2 * n : ℕ) : ℂ) + 1 = 2 * (n : ℂ) + 1 by push_cast; ring]
  rw [hA_val, pow_succ (2 * (Real.pi : ℂ)) (2 * n)] at heq
  have hmul := congr_arg Neg.neg heq
  rw [neg_neg] at hmul
  rw [hmul]; field_simp [hpi_ne]

end Complex

namespace Real

/-! ### Part 1: Cosine Fourier integrals of `log (sin (π * α))` and `log (Gamma α)` -/

/-- For every `p : ℕ`, `α ↦ cos (2 * π * p * α) * log (Gamma α)` is interval-integrable on
`[0, 1]`. -/
theorem intervalIntegrable_cos_mul_log_Gamma (p : ℕ) :
    IntervalIntegrable (fun α : ℝ ↦ cos (2 * π * (p : ℝ) * α) * log (Gamma α)) volume 0 1 :=
  intervalIntegrable_log_Gamma.continuousOn_mul (by fun_prop)

private lemma ii_sub_zero_one {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) {a b : ℝ}
    (hab : a ≤ b) (ha : 0 ≤ a) (hb : b ≤ 1) : IntervalIntegrable f volume a b :=
  hf.mono_set (by rw [uIcc_of_le hab, uIcc_of_le zero_le_one]; exact Icc_subset_Icc ha hb)

private lemma tendsto_intervalIntegral_eps_one_sub {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) :
    Tendsto (fun ε : ℝ ↦ ∫ α in ε..(1 - ε), f α) (𝓝[>] 0) (𝓝 (∫ α in (0 : ℝ)..1, f α)) := by
  let P : ℝ → ℝ := fun b ↦ ∫ α in (0 : ℝ)..b, f α
  have hP : ContinuousOn P (Icc 0 1) := by
    simpa only [uIcc_of_le zero_le_one] using
      intervalIntegral.continuousOn_primitive_interval' hf left_mem_uIcc
  have ht0 : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝[Icc 0 1] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds tendsto_id,
      eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun _ h ↦ ⟨h.1.le, h.2.le⟩⟩
  have ht1 : Tendsto (fun ε : ℝ ↦ 1 - ε) (𝓝[>] (0 : ℝ)) (𝓝[Icc 0 1] 1) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using ((by fun_prop : Continuous fun ε : ℝ ↦ 1 - ε).tendsto 0
            |>.mono_left nhdsWithin_le_nhds),
        eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun _ h ↦
          ⟨by linarith [h.2], by linarith [h.1]⟩⟩
  have hdiff : Tendsto (fun ε : ℝ ↦ P (1 - ε) - P ε) (𝓝[>] 0) (𝓝 (P 1 - P 0)) :=
    ((hP 1 (right_mem_Icc.mpr zero_le_one)).tendsto.comp ht1).sub
      ((hP 0 (left_mem_Icc.mpr zero_le_one)).tendsto.comp ht0)
  simp only [P, intervalIntegral.integral_same, sub_zero] at hdiff
  refine hdiff.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / 2)] with ε ⟨hε0, hε2⟩
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (ii_sub_zero_one hf (a := 0) (b := ε) hε0.le le_rfl (by linarith))
    (ii_sub_zero_one hf (a := ε) (b := 1 - ε) (by linarith) hε0.le (by linarith))
  linarith

private lemma sum_cos_mul_sin_eq {p : ℕ} (hp : 1 ≤ p) (x : ℝ) :
    (1 + cos (2 * π * (p : ℝ) * x) +
        2 * ∑ j ∈ Finset.Ico 1 p, cos (2 * π * (j : ℝ) * x)) * sin (π * x) =
      sin (2 * π * (p : ℝ) * x) * cos (π * x) := by
  refine Nat.le_induction ?_ (fun k hk ih ↦ ?_) p hp
  · simp only [Nat.cast_one, mul_one, Finset.Ico_self, Finset.sum_empty, mul_zero, add_zero]
    rw [show 2 * π * x = 2 * (π * x) by ring, sin_two_mul, cos_two_mul']
    linear_combination -sin (π * x) * sin_sq_add_cos_sq (π * x)
  · rw [Finset.sum_Ico_succ_top hk, Nat.cast_add, Nat.cast_one,
      show 2 * π * ((k : ℝ) + 1) * x = 2 * π * (k : ℝ) * x + 2 * (π * x) by ring,
      cos_add, sin_add, cos_two_mul', sin_two_mul, mul_add]
    linear_combination ih -
      (cos (2 * π * (k : ℝ) * x) * sin (π * x) + sin (2 * π * (k : ℝ) * x) * cos (π * x)) *
        sin_sq_add_cos_sq (π * x)

private lemma integral_cos_two_pi_nat {j : ℕ} (hj : 1 ≤ j) :
    ∫ α in (0 : ℝ)..1, cos (2 * π * (j : ℝ) * α) = 0 := by
  set ω : ℝ := 2 * π * (j : ℝ)
  have hω : ω ≠ 0 := by
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
    positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun α : ℝ ↦ sin (ω * α) / ω)
    (fun α _ ↦ ((((hasDerivAt_id α).const_mul ω).sin).div_const ω).congr_deriv
      (by simp only [id_eq]; field_simp [hω]))
    ((by fun_prop : Continuous fun α : ℝ ↦ cos (ω * α)).intervalIntegrable 0 1)]
  rw [mul_one, mul_zero, sin_zero, zero_div, sub_zero,
    show ω = ((2 * j : ℕ) : ℝ) * π by dsimp [ω]; push_cast; ring, sin_nat_mul_pi, zero_div]

private lemma intervalIntegrable_log_sin_pi :
    IntervalIntegrable (fun α : ℝ ↦ log (sin (π * α))) volume 0 1 := by
  have h := (intervalIntegrable_log_sin (a := 0) (b := π)).comp_mul_left (c := π)
  simpa [Function.comp_def, div_self pi_ne_zero] using h

private lemma tendsto_sin_two_pi_mul_log_sin_pi (p : ℕ) :
    Tendsto (fun ε : ℝ ↦ sin (2 * π * (p : ℝ) * ε) * log (sin (π * ε))) (𝓝[>] 0) (𝓝 0) := by
  have hd1 : Tendsto (fun ε : ℝ ↦ sin (2 * π * (p : ℝ) * ε) / ε) (𝓝[>] 0)
      (𝓝 (2 * π * (p : ℝ))) := by
    have hd : HasDerivAt (fun x : ℝ ↦ sin (2 * π * (p : ℝ) * x)) (2 * π * (p : ℝ)) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (2 * π * (p : ℝ))).sin)
    exact hd.tendsto_slope_zero_right.congr' (by
      filter_upwards [self_mem_nhdsWithin] with ε _; simp [div_eq_inv_mul])
  have hd2 : Tendsto (fun ε : ℝ ↦ sin (π * ε) / ε) (𝓝[>] 0) (𝓝 π) := by
    have hd : HasDerivAt (fun x : ℝ ↦ sin (π * x)) π 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_mul π).sin)
    exact hd.tendsto_slope_zero_right.congr' (by
      filter_upwards [self_mem_nhdsWithin] with ε _; simp [div_eq_inv_mul])
  have hrat : Tendsto (fun ε : ℝ ↦ sin (2 * π * (p : ℝ) * ε) / sin (π * ε)) (𝓝[>] 0)
      (𝓝 ((2 * π * (p : ℝ)) / π)) :=
    (hd1.div hd2 pi_ne_zero).congr' (by
      filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / 2)] with ε ⟨hε0, _⟩
      simp only [Pi.div_apply]; field_simp [hε0.ne'])
  have hsin_gt : Tendsto (fun ε : ℝ ↦ sin (π * ε)) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using ((by fun_prop : Continuous fun ε : ℝ ↦ sin (π * ε)).tendsto 0
            |>.mono_left nhdsWithin_le_nhds),
        eventually_of_mem (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / 2)) fun ε ⟨hε0, hε2⟩ ↦
          sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])⟩
  have hulog : Tendsto (fun ε : ℝ ↦ log (sin (π * ε)) * sin (π * ε)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun u : ℝ ↦ log u * u) (𝓝[>] 0) (𝓝 0) := by
      simpa only [rpow_one] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
    exact h0.comp hsin_gt
  simpa only [mul_zero] using (hrat.mul hulog).congr' (by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / 2)] with ε ⟨hε0, hε2⟩
    have hs : sin (π * ε) ≠ 0 :=
      (sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])).ne'
    field_simp [hs])

/-- Fourier cosine integral of `α ↦ log (sin (π * α))` on `[0, 1]`: for every natural number
`p ≥ 1`, `∫ α in 0..1, cos (2 * π * p * α) * log (sin (π * α)) = -1 / (2 * p)`. -/
theorem integral_cos_two_pi_mul_log_sin_pi {p : ℕ} (hp : 1 ≤ p) :
    ∫ α in (0 : ℝ)..1, cos (2 * π * (p : ℝ) * α) * log (sin (π * α)) = -1 / (2 * (p : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  set ω : ℝ := 2 * π * (p : ℝ)
  have hω : 0 < ω := by positivity
  let Q : ℝ → ℝ := fun α ↦
    (1 + cos (ω * α) + 2 * ∑ j ∈ Finset.Ico 1 p, cos (2 * π * (j : ℝ) * α)) / (2 * (p : ℝ))
  have hQ_cont : Continuous Q := by
    dsimp [Q]; fun_prop
  have hQ_int : ∫ α in (0 : ℝ)..1, Q α = 1 / (2 * (p : ℝ)) := by
    have hsum : ∫ α in (0 : ℝ)..1, ∑ j ∈ Finset.Ico 1 p, cos (2 * π * (j : ℝ) * α) = 0 := by
      rw [intervalIntegral.integral_finsetSum
        (fun j _ ↦ (by fun_prop : Continuous _).intervalIntegrable 0 1)]
      exact Finset.sum_eq_zero fun j hj ↦ integral_cos_two_pi_nat (Finset.mem_Ico.mp hj).1
    have h1 : IntervalIntegrable (fun α : ℝ ↦ 1 + cos (ω * α)) volume 0 1 :=
      (by fun_prop : Continuous _).intervalIntegrable 0 1
    have h2 : IntervalIntegrable
        (fun α : ℝ ↦ 2 * ∑ j ∈ Finset.Ico 1 p, cos (2 * π * (j : ℝ) * α)) volume 0 1 :=
      (by fun_prop : Continuous _).intervalIntegrable 0 1
    dsimp [Q]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add h1 h2,
      intervalIntegral.integral_add intervalIntegrable_const
        ((by fun_prop : Continuous fun α : ℝ ↦ cos (ω * α)).intervalIntegrable 0 1),
      intervalIntegral.integral_const, integral_cos_two_pi_nat hp,
      intervalIntegral.integral_const_mul, hsum]
    simp
  have hibp : ∀ ε ∈ Ioo (0 : ℝ) (1 / 2),
      ∫ α in ε..(1 - ε), cos (ω * α) * log (sin (π * α)) =
        -(sin (ω * ε) * log (sin (π * ε))) / (π * (p : ℝ)) - ∫ α in ε..(1 - ε), Q α := by
    intro ε ⟨hε0, hε2⟩
    have hle : ε ≤ 1 - ε := by linarith
    have hsin_pos : ∀ α ∈ uIcc ε (1 - ε), 0 < sin (π * α) := fun α hα ↦ by
      rw [uIcc_of_le hle] at hα
      exact sin_pos_of_pos_of_lt_pi (by nlinarith [pi_pos, hα.1]) (by nlinarith [pi_pos, hα.2])
    let F : ℝ → ℝ := fun α ↦ sin (ω * α) / ω * log (sin (π * α))
    have hderiv : ∀ α ∈ uIcc ε (1 - ε),
        HasDerivAt F (cos (ω * α) * log (sin (π * α)) + Q α) α := fun α hα ↦ by
      have hs := (hsin_pos α hα).ne'
      have hd1 : HasDerivAt (fun x : ℝ ↦ sin (ω * x) / ω) (cos (ω * α)) α :=
        ((((hasDerivAt_id α).const_mul ω).sin).div_const ω).congr_deriv
          (by simp only [id_eq]; field_simp [hω.ne'])
      have hd2 : HasDerivAt (fun x : ℝ ↦ log (sin (π * x))) (π * cos (π * α) / sin (π * α)) α :=
        ((((hasDerivAt_id α).const_mul π).sin).log hs).congr_deriv
          (by simp only [id_eq]; ring)
      refine (hd1.mul hd2).congr_deriv ?_
      have htel : Q α = sin (ω * α) / ω * (π * cos (π * α) / sin (π * α)) := by
        have hsum_eq := sum_cos_mul_sin_eq hp α
        dsimp only [Q, ω]
        rw [div_eq_iff (by positivity : 2 * (p : ℝ) ≠ 0)]
        have h1 : sin (2 * π * (p : ℝ) * α) / (2 * π * (p : ℝ)) *
            (π * cos (π * α) / sin (π * α)) * (2 * (p : ℝ)) =
            sin (2 * π * (p : ℝ) * α) * cos (π * α) / sin (π * α) := by
          field_simp [pi_ne_zero, hp_pos.ne', hs]
        rw [h1, eq_div_iff hs]
        exact hsum_eq
      rw [htel]
    have hc1 : IntervalIntegrable (fun α : ℝ ↦ cos (ω * α) * log (sin (π * α))) volume ε (1 - ε) :=
      (ContinuousOn.intervalIntegrable fun α hα ↦ by
        have := (hsin_pos α hα).ne'; fun_prop (disch := assumption))
    have hc2 : IntervalIntegrable Q volume ε (1 - ε) := hQ_cont.intervalIntegrable ε (1 - ε)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hc1.add hc2)
    rw [intervalIntegral.integral_add hc1 hc2] at hftc
    have hF_end : F (1 - ε) - F ε = -(sin (ω * ε) * log (sin (π * ε))) / (π * (p : ℝ)) := by
      dsimp [F]
      have hs1 : sin (π * (1 - ε)) = sin (π * ε) := by
        rw [show π * (1 - ε) = π - π * ε by ring, sin_pi_sub]
      have hs2 : sin (ω * (1 - ε)) = -sin (ω * ε) := by
        rw [show ω * (1 - ε) = ((2 * p : ℕ) : ℝ) * π - ω * ε by dsimp [ω]; push_cast; ring,
          sin_sub, sin_nat_mul_pi, cos_nat_mul_pi, pow_mul]
        norm_num
      rw [hs1, hs2]; dsimp [ω]; field_simp [pi_ne_zero, hp_pos.ne']; ring
    linarith
  have hf_ii : IntervalIntegrable
      (fun α : ℝ ↦ cos (ω * α) * log (sin (π * α))) volume 0 1 :=
    intervalIntegrable_log_sin_pi.continuousOn_mul (by fun_prop)
  have hlim_lhs := tendsto_intervalIntegral_eps_one_sub hf_ii
  have hlim_bdry : Tendsto
      (fun ε : ℝ ↦ -(sin (ω * ε) * log (sin (π * ε))) / (π * (p : ℝ))) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_sin_two_pi_mul_log_sin_pi p).neg).div_const (π * (p : ℝ))
  have hlim_rhs : Tendsto
      (fun ε : ℝ ↦ -(sin (ω * ε) * log (sin (π * ε))) / (π * (p : ℝ)) - ∫ α in ε..(1 - ε), Q α)
      (𝓝[>] 0) (𝓝 (-1 / (2 * (p : ℝ)))) := by
    simpa [hQ_int, neg_div] using
      hlim_bdry.sub (tendsto_intervalIntegral_eps_one_sub (hQ_cont.intervalIntegrable 0 1))
  exact tendsto_nhds_unique hlim_lhs
    (hlim_rhs.congr' (eventually_of_mem (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / 2))
      fun ε hε ↦ (hibp ε hε).symm))

/-- **Kummer's Fourier cosine integral** of `Real.log ∘ Real.Gamma`: for every natural number
`p ≥ 1`, `∫ α in 0..1, cos (2 * π * p * α) * log (Γ α) = 1 / (4 * p)`. -/
theorem integral_cos_two_pi_mul_log_Gamma {p : ℕ} (hp : 1 ≤ p) :
    ∫ α in (0 : ℝ)..1, cos (2 * π * (p : ℝ) * α) * log (Gamma α) = 1 / (4 * (p : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  set ω : ℝ := 2 * π * (p : ℝ)
  have hcos_symm (α : ℝ) : cos (ω * (1 - α)) = cos (ω * α) := by
    rw [show ω * (1 - α) = ((2 * p : ℕ) : ℝ) * π - ω * α by dsimp [ω]; push_cast; ring,
      cos_sub, cos_nat_mul_pi, sin_nat_mul_pi, pow_mul]
    norm_num
  have hsymm : ∫ α in (0 : ℝ)..1, cos (ω * α) * log (Gamma (1 - α)) =
      ∫ α in (0 : ℝ)..1, cos (ω * α) * log (Gamma α) := by
    have hc := intervalIntegral.integral_comp_sub_left
      (fun α : ℝ ↦ cos (ω * α) * log (Gamma α)) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
    simp only [sub_zero, sub_self] at hc
    rw [← hc]
    exact intervalIntegral.integral_congr fun α _ ↦ by rw [hcos_symm α]
  have hii1 : IntervalIntegrable (fun α : ℝ ↦ cos (ω * α) * log (Gamma α)) volume 0 1 :=
    intervalIntegrable_cos_mul_log_Gamma p
  have hii2 : IntervalIntegrable (fun α : ℝ ↦ cos (ω * α) * log (Gamma (1 - α))) volume 0 1 := by
    have hc := hii1.comp_sub_left 1
    simp only [sub_zero, sub_self] at hc
    exact hc.symm.congr_ae (ae_of_all _ fun α ↦ by
      change cos (ω * (1 - α)) * log (Gamma (1 - α)) = _; rw [hcos_symm α])
  have hii_pi : IntervalIntegrable (fun α : ℝ ↦ cos (ω * α) * log π) volume 0 1 :=
    (by fun_prop : Continuous _).intervalIntegrable 0 1
  have hii_sin : IntervalIntegrable (fun α : ℝ ↦ cos (ω * α) * log (sin (π * α))) volume 0 1 :=
    intervalIntegrable_log_sin_pi.continuousOn_mul (by fun_prop)
  have hsum : (∫ α in (0 : ℝ)..1, cos (ω * α) * log (Gamma α)) +
        ∫ α in (0 : ℝ)..1, cos (ω * α) * log (Gamma (1 - α)) =
      (∫ α in (0 : ℝ)..1, cos (ω * α) * log π) -
        ∫ α in (0 : ℝ)..1, cos (ω * α) * log (sin (π * α)) := by
    rw [← intervalIntegral.integral_add hii1 hii2, ← intervalIntegral.integral_sub hii_pi hii_sin,
      intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun α ⟨hα0, hα1⟩ ↦ ?_
    have hs : 0 < sin (π * α) :=
      sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])
    have hG1 : 0 < Gamma α := Gamma_pos_of_pos hα0
    have hG2 : 0 < Gamma (1 - α) := Gamma_pos_of_pos (sub_pos.mpr hα1)
    have hrefl := Gamma_mul_Gamma_one_sub α
    have hlog : log (Gamma α) + log (Gamma (1 - α)) = log π - log (sin (π * α)) := by
      rw [← log_mul hG1.ne' hG2.ne', hrefl, log_div pi_pos.ne' hs.ne']
    calc cos (ω * α) * log (Gamma α) + cos (ω * α) * log (Gamma (1 - α))
        = cos (ω * α) * (log (Gamma α) + log (Gamma (1 - α))) := by ring
      _ = cos (ω * α) * (log π - log (sin (π * α))) := by rw [hlog]
      _ = cos (ω * α) * log π - cos (ω * α) * log (sin (π * α)) := by ring
  have hcos_pi : ∫ α in (0 : ℝ)..1, cos (ω * α) * log π = 0 := by
    rw [intervalIntegral.integral_mul_const, integral_cos_two_pi_nat hp, zero_mul]
  rw [hsymm, hcos_pi, integral_cos_two_pi_mul_log_sin_pi hp, zero_sub] at hsum
  field_simp [hp_pos.ne'] at hsum ⊢
  linarith

/-- Fundamental cosine Fourier mode (`p = 1`) of `Real.log ∘ Real.Gamma` on `[0, 1]`:
`∫ α in 0..1, cos (2 * π * α) * log (Γ α) = 1 / 4`. -/
theorem integral_cos_two_pi_mul_log_Gamma_one :
    ∫ α in (0 : ℝ)..1, cos (2 * π * α) * log (Gamma α) = 1 / 4 := by
  simpa using integral_cos_two_pi_mul_log_Gamma le_rfl

/-! ### Part 2: Cosine integral representation, `Re (ζ'(-2n))`, and Dirichlet series of `-ζ'(k)` -/

/-- Integral representation of `Real.cosineIntegral` on `(0, ∞)`: for `0 < x`,
`Ci(x) = γ + log x + ∫ t in 0..x, (cos t - 1) / t`. -/
theorem cosineIntegral_eq_gamma_add_log_add_integral {x : ℝ} (hx : 0 < x) :
    cosineIntegral x = eulerMascheroniConstant + log x + ∫ t in (0 : ℝ)..x, (cos t - 1) / t := by
  rw [cosineIntegral_of_pos hx, modifiedCosineIntegral_eq_integral, sub_eq_add_neg,
    ← intervalIntegral.integral_neg]
  congr 1
  exact intervalIntegral.integral_congr fun t _ ↦ by ring

/-- Real-part formula for `deriv riemannZeta` at negative even integers `-2 * n` (`n ≥ 1`):
`Re (ζ'(-2n)) = (-1)^n * (2n)! * Re (ζ(2n + 1)) / (2 * (2π)^{2n})`. -/
theorem deriv_riemannZeta_neg_two_mul_re {n : ℕ} (hn : 1 ≤ n) :
    (deriv riemannZeta (-((2 * n : ℕ) : ℂ))).re =
      (-1 : ℝ) ^ n * ((2 * n).factorial : ℝ) * (riemannZeta (2 * n + 1)).re /
        (2 * (2 * π) ^ (2 * n)) := by
  rw [Complex.deriv_riemannZeta_neg_two_mul hn,
    show (-1 : ℂ) ^ n * ((2 * n).factorial : ℂ) * riemannZeta (2 * n + 1) /
        (2 * (2 * (π : ℂ)) ^ (2 * n)) =
      (((-1 : ℝ) ^ n * ((2 * n).factorial : ℝ) / (2 * (2 * π) ^ (2 * n)) : ℝ) : ℂ) *
        riemannZeta (2 * n + 1) by push_cast; ring,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

/-- Dirichlet series representation of `-Re (ζ'(k))` for every integer `k ≥ 2`:
`HasSum (fun n : ℕ ↦ log (n + 1) / (n + 1) ^ k) (-(deriv riemannZeta k).re)`. -/
theorem hasSum_log_div_pow_eq_neg_deriv_riemannZeta {k : ℕ} (hk : 2 ≤ k) :
    HasSum (fun n : ℕ ↦ log ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ k)
      (-(deriv riemannZeta (k : ℂ)).re) := by
  have hk1 : (1 : ℝ) < (k : ℂ).re := by
    rw [Complex.natCast_re]; exact_mod_cast (by omega : 1 < k)
  have hlt : LSeries.abscissaOfAbsConv 1 < (k : ℂ).re := by
    rw [LSeries.abscissaOfAbsConv_one]; exact_mod_cast hk1
  have hopen : {s : ℂ | (1 : ℝ) < s.re} ∈ 𝓝 (k : ℂ) :=
    (isOpen_lt (f := fun _ : ℂ ↦ (1 : ℝ)) continuous_const Complex.continuous_re).mem_nhds hk1
  have hs_c : HasSum (fun n : ℕ ↦ LSeries.term (LSeries.logMul 1) (k : ℂ) n)
      (-deriv riemannZeta (k : ℂ)) := by
    have h1 := (LSeriesSummable_logMul_of_lt_re hlt).LSeriesHasSum
    rwa [show LSeries (LSeries.logMul 1) (k : ℂ) = -deriv riemannZeta (k : ℂ) by
      rw [← Filter.EventuallyEq.deriv_eq
          (eventually_of_mem hopen fun s hs ↦ LSeries_one_eq_riemannZeta hs),
        LSeries_deriv hlt, neg_neg]] at h1
  have hs_shift := (hasSum_nat_add_iff' 1).mpr
    (by simpa [Complex.neg_re] using Complex.reCLM.hasSum hs_c)
  simp only [Finset.sum_range_one, LSeries.term_zero, Complex.zero_re, sub_zero] at hs_shift
  exact hs_shift.congr_fun fun n ↦ by
    rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), LSeries.logMul, Pi.one_apply, mul_one,
      show (((n + 1 : ℕ) : ℂ)) = (((((n : ℝ) + 1 : ℝ)) : ℂ)) by push_cast; rfl,
      ← Complex.ofReal_log (by positivity), Complex.cpow_natCast, ← Complex.ofReal_pow,
      Complex.div_ofReal_re, Complex.ofReal_re]

/-! ### Part 3: Espinosa–Moll Bernoulli polynomial integrals of `log ∘ Gamma` on `[0, 1]` -/

private lemma hasSum_inv_nat_add_one_pow_eq_riemannZeta_re {m : ℕ} (hm : 1 < m) :
    HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ m) (riemannZeta (m : ℂ)).re := by
  have hsum : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ m) := Real.summable_one_div_nat_pow.mpr hm
  have hre : (riemannZeta (m : ℂ)).re = ∑' n : ℕ, 1 / (n : ℝ) ^ m := by
    rw [zeta_nat_eq_tsum_of_gt_one hm,
      show (∑' n : ℕ, (1 : ℂ) / (n : ℂ) ^ m) = ((∑' n : ℕ, 1 / (n : ℝ) ^ m : ℝ) : ℂ) by
        rw [Complex.ofReal_tsum]; exact tsum_congr fun n ↦ by push_cast; rfl,
      Complex.ofReal_re]
  have hshift := (hasSum_nat_add_iff' 1).mpr (hre ▸ hsum.hasSum)
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_pow (by omega : m ≠ 0), div_zero,
    sub_zero] at hshift
  exact hshift.congr_fun fun n ↦ by push_cast; rfl

/-- Zeroth Espinosa–Moll log-Gamma Bernoulli moment (Raabe's formula in zeta-derivative form):
`∫ x in 0..1, B₀(x) * log (Γ x) = -Re (ζ'(0))`. -/
theorem integral_bernoulliFun_mul_log_Gamma_zero :
    ∫ x in (0 : ℝ)..1, bernoulliFun 0 x * log (Gamma x) = -(deriv riemannZeta 0).re := by
  simp only [bernoulliFun_zero, one_mul]
  rw [integral_log_Gamma_zero_one, deriv_riemannZeta_zero,
    show (2 : ℂ) * (π : ℂ) = (((2 * π : ℝ) : ℂ)) by push_cast; rfl,
    ← Complex.ofReal_log (by positivity), ← Complex.ofReal_neg,
    show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re, Complex.ofReal_re]
  ring

/-- First Espinosa–Moll log-Gamma Bernoulli moment on `[0, 1]`:
`∫ x in 0..1, B₁(x) * log (Γ x) = (B₂ / 2) * (Re (ζ'(2)) / Re (ζ(2)) - log (2π) - γ)`. -/
theorem integral_bernoulliFun_mul_log_Gamma_one :
    ∫ x in (0 : ℝ)..1, bernoulliFun 1 x * log (Gamma x) =
      (bernoulli 2 : ℝ) / 2 *
        ((deriv riemannZeta 2).re / (riemannZeta 2).re -
          log (2 * π) - eulerMascheroniConstant) := by
  let g : ℝ → ℝ := fun x ↦ (x - 1 / 2) * log (Gamma x)
  have hg_ii : IntervalIntegrable g volume 0 1 :=
    intervalIntegrable_log_Gamma.continuousOn_mul (by fun_prop)
  let f₁ : ℝ → ℝ := fun u ↦ u * log (Gamma ((1 + u) / 2))
  let f₂ : ℝ → ℝ := fun u ↦ u * log (Gamma ((1 - u) / 2))
  have hf₁_eq : ∫ u in (0 : ℝ)..1, f₁ u = 4 * ∫ x in (1 / 2 : ℝ)..1, g x := by
    have hc := intervalIntegral.integral_comp_mul_add g (a := (0 : ℝ)) (b := 1)
      (by norm_num : (1 / 2 : ℝ) ≠ 0) (1 / 2 : ℝ)
    rw [show (1 / 2 : ℝ) * 0 + 1 / 2 = 1 / 2 by norm_num,
      show (1 / 2 : ℝ) * 1 + 1 / 2 = 1 by norm_num,
      show (1 / 2 : ℝ)⁻¹ = 2 by norm_num, smul_eq_mul] at hc
    have hcongr : ∫ u in (0 : ℝ)..1, g (1 / 2 * u + 1 / 2) =
        (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..1, f₁ u := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      dsimp [g, f₁]; rw [show 1 / 2 * u + 1 / 2 = (1 + u) / 2 by ring]; ring
    linarith
  have hf₂_eq : ∫ u in (0 : ℝ)..1, f₂ u = -4 * ∫ x in (0 : ℝ)..(1 / 2 : ℝ), g x := by
    have hc := intervalIntegral.integral_comp_sub_mul g (a := (0 : ℝ)) (b := 1)
      (by norm_num : (1 / 2 : ℝ) ≠ 0) (1 / 2 : ℝ)
    rw [show (1 / 2 : ℝ) - 1 / 2 * 1 = 0 by norm_num,
      show (1 / 2 : ℝ) - 1 / 2 * 0 = 1 / 2 by norm_num,
      show (1 / 2 : ℝ)⁻¹ = 2 by norm_num, smul_eq_mul] at hc
    have hcongr : ∫ u in (0 : ℝ)..1, g (1 / 2 - 1 / 2 * u) =
        -(1 / 2 : ℝ) * ∫ u in (0 : ℝ)..1, f₂ u := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      dsimp [g, f₂]; rw [show 1 / 2 - 1 / 2 * u = (1 - u) / 2 by ring]; ring
    linarith
  have hf₁_ii : IntervalIntegrable f₁ volume 0 1 := by
    have hc := (ii_sub_zero_one hg_ii (a := 1 / 2) (b := 1) (by norm_num) (by norm_num) le_rfl
      |>.comp_add_right (1 / 2)).comp_mul_left (c := (1 / 2 : ℝ))
    rw [show ((1 / 2 : ℝ) - 1 / 2) / (1 / 2) = 0 by norm_num,
      show ((1 : ℝ) - 1 / 2) / (1 / 2) = 1 by norm_num] at hc
    exact (hc.const_mul 2).congr_ae (ae_of_all _ fun u ↦ by
      dsimp [g, f₁]
      change 2 * ((1 / 2 * u + 1 / 2 - 1 / 2) * log (Gamma (1 / 2 * u + 1 / 2))) = _
      rw [show 1 / 2 * u + 1 / 2 = (1 + u) / 2 by ring]; ring)
  have hf₂_ii : IntervalIntegrable f₂ volume 0 1 := by
    have hc := (ii_sub_zero_one hg_ii (a := 0) (b := 1 / 2) (by norm_num) le_rfl (by norm_num)
      |>.comp_mul_left (c := (1 / 2 : ℝ))).comp_sub_left (1 : ℝ)
    rw [show (1 : ℝ) - 1 / 2 / (1 / 2) = 0 by norm_num,
      show (1 : ℝ) - 0 / (1 / 2) = 1 by norm_num] at hc
    exact (hc.symm.const_mul (-2)).congr_ae (ae_of_all _ fun u ↦ by
      dsimp [g, f₂]
      change -2 * ((1 / 2 * (1 - u) - 1 / 2) * log (Gamma (1 / 2 * (1 - u)))) = _
      rw [show 1 / 2 * (1 - u) = (1 - u) / 2 by ring]; ring)
  have hrat : ∫ u in (0 : ℝ)..1, u * log (Gamma ((1 + u) / 2) / Gamma ((1 - u) / 2)) =
      (∫ u in (0 : ℝ)..1, f₁ u) - ∫ u in (0 : ℝ)..1, f₂ u := by
    rw [← intervalIntegral.integral_sub hf₁_ii hf₂_ii,
      intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun u ⟨hu0, hu1⟩ ↦ ?_
    dsimp [f₁, f₂]
    rw [log_div (Gamma_pos_of_pos (by linarith)).ne' (Gamma_pos_of_pos (by linarith)).ne']
    ring
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (ii_sub_zero_one hg_ii (a := 0) (b := 1 / 2) (by norm_num) le_rfl (by norm_num))
    (ii_sub_zero_one hg_ii (a := 1 / 2) (b := 1) (by norm_num) (by norm_num) le_rfl)
  have hint_eq : ∫ x in (0 : ℝ)..1, bernoulliFun 1 x * log (Gamma x) =
      -log glaisherKinkelinConstant := by
    have h1 : ∫ x in (0 : ℝ)..1, bernoulliFun 1 x * log (Gamma x) = ∫ x in (0 : ℝ)..1, g x :=
      intervalIntegral.integral_congr fun x _ ↦ by simp [g, bernoulliFun_one]
    rw [h1]
    have hmul := integral_mul_log_Gamma_half_ratio
    linarith
  have hz2 : (riemannZeta 2).re = π ^ 2 / 6 := by
    rw [riemannZeta_two, show (π : ℂ) ^ 2 / 6 = (((π ^ 2 / 6 : ℝ) : ℂ)) by push_cast; rfl,
      Complex.ofReal_re]
  have h12 := twelve_mul_log_glaisherKinkelinConstant_eq
  rw [hint_eq, bernoulli_two, hz2]
  push_cast
  field_simp [pi_ne_zero] at h12 ⊢
  linarith

/-- Even-index Espinosa–Moll log-Gamma Bernoulli moment on `[0, 1]`: for every `k ≥ 1`,
`∫ x in 0..1, B_{2k}(x) * log (Γ x) = -Re (ζ'(-2k))`. -/
theorem integral_bernoulliFun_mul_log_Gamma_even {k : ℕ} (hk : 1 ≤ k) :
    ∫ x in (0 : ℝ)..1, bernoulliFun (2 * k) x * log (Gamma x) =
      -(deriv riemannZeta (-((2 * k : ℕ) : ℂ))).re := by
  have hk_ne : k ≠ 0 := by omega
  let c : ℝ := (-1 : ℝ) ^ (k + 1) * (2 * π) ^ (2 * k) / 2 / ((2 * k).factorial : ℝ)
  have hc_ne : c ≠ 0 := by
    dsimp [c]
    have hfac : ((2 * k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hpow : (2 * π) ^ (2 * k) ≠ 0 := pow_ne_zero _ (by positivity)
    have hsign : (-1 : ℝ) ^ (k + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    exact div_ne_zero (div_ne_zero (mul_ne_zero hsign hpow) two_ne_zero) hfac
  let F : ℕ → ℝ → ℝ := fun n x ↦
    1 / ((n : ℝ) + 1) ^ (2 * k) * (cos (2 * π * ((n + 1 : ℕ) : ℝ) * x) * log (Gamma x))
  let B : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1) ^ (2 * k)
  have hB_sum : Summable B :=
    (hasSum_inv_nat_add_one_pow_eq_riemannZeta_re (m := 2 * k) (by omega)).summable
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict (uIoc (0 : ℝ) 1)) :=
    fun n ↦ (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegrable_cos_mul_log_Gamma (n + 1))).const_mul (B n)).aestronglyMeasurable
      |>.mono_measure (by rw [uIoc_of_le zero_le_one])
  have hdom := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume) (a := (0 : ℝ)) (b := 1)
    (F := F) (f := fun x ↦ c * (bernoulliFun (2 * k) x * log (Gamma x)))
    (bound := fun n x ↦ B n * |log (Gamma x)|)
    hF_meas
    (fun n ↦ ae_of_all _ fun x _ ↦ by
      rw [Real.norm_eq_abs]; dsimp [F, B]
      rw [abs_mul, abs_mul, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)) (by positivity))
    (ae_of_all _ fun x _ ↦ hB_sum.mul_right |log (Gamma x)|)
    (by
      have htsum : (fun x : ℝ ↦ ∑' n : ℕ, B n * |log (Gamma x)|) =
          fun x ↦ (∑' n : ℕ, B n) * |log (Gamma x)| := funext fun x ↦ tsum_mul_right
      rw [htsum]
      exact intervalIntegrable_log_Gamma.abs.const_mul _)
    (ae_of_all _ fun x hx ↦ by
      rw [uIoc_of_le zero_le_one] at hx
      have hcos := (hasSum_nat_add_iff' 1).mpr
        (hasSum_one_div_nat_pow_mul_cos hk_ne ⟨hx.1.le, hx.2⟩)
      simp only [Finset.sum_range_one, Nat.cast_zero, zero_pow (by omega : 2 * k ≠ 0),
        div_zero, zero_mul, sub_zero] at hcos
      have hmul : HasSum (fun n ↦ F n x)
          ((-1 : ℝ) ^ (k + 1) * (2 * π) ^ (2 * k) / 2 / ((2 * k).factorial : ℝ) *
            bernoulliFun (2 * k) x * log (Gamma x)) :=
        (hcos.mul_right (log (Gamma x))).congr_fun fun n ↦ by dsimp [F]; push_cast; ring
      exact (show (-1 : ℝ) ^ (k + 1) * (2 * π) ^ (2 * k) / 2 / ((2 * k).factorial : ℝ) *
          bernoulliFun (2 * k) x * log (Gamma x) =
          c * (bernoulliFun (2 * k) x * log (Gamma x)) by dsimp [c]; ring) ▸ hmul)
  have hterm : ∀ n : ℕ, ∫ x in (0 : ℝ)..1, F n x =
      (1 / 4 : ℝ) * (1 / ((n : ℝ) + 1) ^ (2 * k + 1)) := fun n ↦ by
    dsimp [F]
    rw [intervalIntegral.integral_const_mul, integral_cos_two_pi_mul_log_Gamma (Nat.succ_pos n)]
    push_cast; rw [pow_succ]; field_simp [(by positivity : (0 : ℝ) < (n : ℝ) + 1).ne']
  have hzeta := (hasSum_inv_nat_add_one_pow_eq_riemannZeta_re (m := 2 * k + 1) (by omega)).mul_left
    (1 / 4 : ℝ)
  have heq := (hdom.congr_fun fun n ↦ (hterm n).symm).unique hzeta
  rw [intervalIntegral.integral_const_mul,
    show ((2 * k + 1 : ℕ) : ℂ) = 2 * (k : ℂ) + 1 by push_cast; ring] at heq
  refine mul_left_cancel₀ hc_ne ?_
  rw [heq, deriv_riemannZeta_neg_two_mul_re hk]
  have hc_prod : c * ((-1 : ℝ) ^ k * ((2 * k).factorial : ℝ)) = -(2 * π) ^ (2 * k) / 2 := by
    dsimp [c]
    have hfac : ((2 * k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hsign : (-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ k = -1 := by
      rw [← pow_add, show k + 1 + k = 2 * k + 1 by omega, pow_succ, pow_mul]; norm_num
    calc (-1 : ℝ) ^ (k + 1) * (2 * π) ^ (2 * k) / 2 / ((2 * k).factorial : ℝ) *
          ((-1 : ℝ) ^ k * ((2 * k).factorial : ℝ))
        = ((-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ k) * (2 * π) ^ (2 * k) / 2 *
            (((2 * k).factorial : ℝ) / ((2 * k).factorial : ℝ)) := by ring
      _ = -(2 * π) ^ (2 * k) / 2 := by rw [hsign, div_self hfac]; ring
  have hpow : (2 * π) ^ (2 * k) ≠ 0 := pow_ne_zero _ (by positivity)
  calc (1 / 4 : ℝ) * (riemannZeta (2 * (k : ℂ) + 1)).re
      = (1 / 4 : ℝ) * (((2 * π) ^ (2 * k) / (2 * π) ^ (2 * k)) *
          (riemannZeta (2 * (k : ℂ) + 1)).re) := by rw [div_self hpow, one_mul]
    _ = -(-(2 * π) ^ (2 * k) / 2) * (riemannZeta (2 * (k : ℂ) + 1)).re /
          (2 * (2 * π) ^ (2 * k)) := by ring
    _ = -(c * ((-1 : ℝ) ^ k * ((2 * k).factorial : ℝ))) *
          (riemannZeta (2 * (k : ℂ) + 1)).re / (2 * (2 * π) ^ (2 * k)) := by rw [hc_prod]
    _ = c * -((-1 : ℝ) ^ k * ((2 * k).factorial : ℝ) *
          (riemannZeta (2 * (k : ℂ) + 1)).re / (2 * (2 * π) ^ (2 * k))) := by ring

/-- Concrete benchmark (`m = 2`) of Espinosa–Moll's log-Gamma Bernoulli integral in terms of
Apéry's constant `Re (ζ(3))`:
`∫ x in 0..1, B₂(x) * log (Γ x) = Re (ζ(3)) / (4 * π ^ 2)`. -/
theorem integral_bernoulliFun_mul_log_Gamma_two :
    ∫ x in (0 : ℝ)..1, bernoulliFun 2 x * log (Gamma x) = (riemannZeta 3).re / (4 * π ^ 2) := by
  have h := integral_bernoulliFun_mul_log_Gamma_even (k := 1) le_rfl
  rw [show 2 * 1 = 2 from rfl] at h
  rw [h, deriv_riemannZeta_neg_two_mul_re le_rfl]
  norm_num [Nat.factorial]; ring

/-- Odd-index Espinosa–Moll log-Gamma Bernoulli moment on `[0, 1]`: for every `k ≥ 1`,
`∫ x in 0..1, B_{2k+1}(x) * log (Γ x) =
  (B_{2k+2} / (2k + 2)) * (Re (ζ'(2k + 2)) / Re (ζ(2k + 2)) - log (2π) - γ)`. -/
theorem integral_bernoulliFun_mul_log_Gamma_odd {k : ℕ} (hk : 1 ≤ k) :
    ∫ x in (0 : ℝ)..1, bernoulliFun (2 * k + 1) x * log (Gamma x) =
      (bernoulli (2 * k + 2) : ℝ) / (2 * k + 2) *
        ((deriv riemannZeta (2 * k + 2)).re / (riemannZeta (2 * k + 2)).re -
          log (2 * π) - eulerMascheroniConstant) := by
  have hk_ne : k ≠ 0 := by omega
  let d : ℝ := (-1 : ℝ) ^ (k + 1) * (2 * π) ^ (2 * k + 1) / 2 / ((2 * k + 1).factorial : ℝ)
  have hd_ne : d ≠ 0 := by
    dsimp [d]
    have hfac : ((2 * k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hpow : (2 * π) ^ (2 * k + 1) ≠ 0 := pow_ne_zero _ (by positivity)
    have hsign : (-1 : ℝ) ^ (k + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    exact div_ne_zero (div_ne_zero (mul_ne_zero hsign hpow) two_ne_zero) hfac
  let F : ℕ → ℝ → ℝ := fun n x ↦
    1 / ((n : ℝ) + 1) ^ (2 * k + 1) * (sin (2 * π * ((n + 1 : ℕ) : ℝ) * x) * log (Gamma x))
  let B : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1) ^ (2 * k + 1)
  have hB_sum : Summable B :=
    (hasSum_inv_nat_add_one_pow_eq_riemannZeta_re (m := 2 * k + 1) (by omega)).summable
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict (uIoc (0 : ℝ) 1)) :=
    fun n ↦ (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegrable_sin_mul_log_Gamma (n + 1))).const_mul (B n)).aestronglyMeasurable
      |>.mono_measure (by rw [uIoc_of_le zero_le_one])
  have hdom := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume) (a := (0 : ℝ)) (b := 1)
    (F := F) (f := fun x ↦ d * (bernoulliFun (2 * k + 1) x * log (Gamma x)))
    (bound := fun n x ↦ B n * |log (Gamma x)|)
    hF_meas
    (fun n ↦ ae_of_all _ fun x _ ↦ by
      rw [Real.norm_eq_abs]; dsimp [F, B]
      rw [abs_mul, abs_mul, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)) (by positivity))
    (ae_of_all _ fun x _ ↦ hB_sum.mul_right |log (Gamma x)|)
    (by
      have htsum : (fun x : ℝ ↦ ∑' n : ℕ, B n * |log (Gamma x)|) =
          fun x ↦ (∑' n : ℕ, B n) * |log (Gamma x)| := funext fun x ↦ tsum_mul_right
      rw [htsum]
      exact intervalIntegrable_log_Gamma.abs.const_mul _)
    (ae_of_all _ fun x hx ↦ by
      rw [uIoc_of_le zero_le_one] at hx
      have hsin := (hasSum_nat_add_iff' 1).mpr
        (hasSum_one_div_nat_pow_mul_sin hk_ne ⟨hx.1.le, hx.2⟩)
      simp only [Finset.sum_range_one, Nat.cast_zero, zero_pow (by omega : 2 * k + 1 ≠ 0),
        div_zero, zero_mul, sub_zero] at hsin
      have hmul : HasSum (fun n ↦ F n x)
          ((-1 : ℝ) ^ (k + 1) * (2 * π) ^ (2 * k + 1) / 2 / ((2 * k + 1).factorial : ℝ) *
            bernoulliFun (2 * k + 1) x * log (Gamma x)) :=
        (hsin.mul_right (log (Gamma x))).congr_fun fun n ↦ by dsimp [F]; push_cast; ring
      exact (show (-1 : ℝ) ^ (k + 1) * (2 * π) ^ (2 * k + 1) / 2 / ((2 * k + 1).factorial : ℝ) *
          bernoulliFun (2 * k + 1) x * log (Gamma x) =
          d * (bernoulliFun (2 * k + 1) x * log (Gamma x)) by dsimp [d]; ring) ▸ hmul)
  have hterm : ∀ n : ℕ, ∫ x in (0 : ℝ)..1, F n x =
      (1 / (2 * π)) * ((eulerMascheroniConstant + log (2 * π)) *
        (1 / ((n : ℝ) + 1) ^ (2 * k + 2)) +
        log ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ (2 * k + 2)) := fun n ↦ by
    dsimp [F]
    rw [intervalIntegral.integral_const_mul, integral_sin_two_pi_mul_log_Gamma (Nat.succ_pos n)]
    push_cast
    rw [log_mul (by positivity) (by positivity), pow_succ ((n : ℝ) + 1) (2 * k + 1)]
    field_simp [pi_ne_zero, (by positivity : (0 : ℝ) < (n : ℝ) + 1).ne']
    ring
  have hz_sum := hasSum_inv_nat_add_one_pow_eq_riemannZeta_re (m := 2 * k + 2) (by omega)
  have hzd_sum := hasSum_log_div_pow_eq_neg_deriv_riemannZeta (k := 2 * k + 2) (by omega)
  have hrhs_sum := ((hz_sum.mul_left (eulerMascheroniConstant + log (2 * π))).add hzd_sum).mul_left
    (1 / (2 * π))
  have heq := (hdom.congr_fun fun n ↦ (hterm n).symm).unique hrhs_sum
  rw [intervalIntegral.integral_const_mul] at heq
  have hcast_c : (((2 * k + 2 : ℕ) : ℂ)) = 2 * (k : ℂ) + 2 := by push_cast; ring
  rw [hcast_c] at heq hz_sum
  have hz_pos : 0 < (riemannZeta (2 * (k : ℂ) + 2)).re := by
    have hle := hz_sum.summable.sum_le_tsum ({0} : Finset ℕ) fun _ _ ↦ by positivity
    simp only [Finset.sum_singleton, Nat.cast_zero, zero_add, one_pow, div_one,
      hz_sum.tsum_eq] at hle
    linarith
  have hd_prod : d * ((bernoulli (2 * k + 2) : ℝ) / (2 * (k : ℝ) + 2)) =
      -(riemannZeta (2 * (k : ℂ) + 2)).re / (2 * π) := by
    have hz := congr_arg Complex.re (riemannZeta_two_mul_nat (k := k + 1) (by omega))
    rw [show (2 : ℂ) * ((k + 1 : ℕ) : ℂ) = 2 * (k : ℂ) + 2 by push_cast; ring,
      show 2 * (k + 1) = 2 * k + 2 by omega, show 2 * k + 2 - 1 = 2 * k + 1 by omega,
      show (-1 : ℂ) ^ (k + 1 + 1) * (2 : ℂ) ^ (2 * k + 1) * (π : ℂ) ^ (2 * k + 2) *
          (bernoulli (2 * k + 2) : ℂ) / ((2 * k + 2).factorial : ℂ) =
        (((-1 : ℝ) ^ (k + 1 + 1) * (2 : ℝ) ^ (2 * k + 1) * π ^ (2 * k + 2) *
          (bernoulli (2 * k + 2) : ℝ) / ((2 * k + 2).factorial : ℝ) : ℝ) : ℂ) by
          push_cast; rfl,
      Complex.ofReal_re] at hz
    have hfac_eq : ((2 * k + 2).factorial : ℝ) =
        (2 * (k : ℝ) + 2) * ((2 * k + 1).factorial : ℝ) := by
      rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, Nat.factorial_succ]
      push_cast; ring
    have hpow_eq : (2 : ℝ) ^ (2 * k + 1) * π ^ (2 * k + 2) = (2 * π) ^ (2 * k + 1) * π := by
      rw [mul_pow, pow_succ π (2 * k + 1)]; ring
    have hsign_eq : (-1 : ℝ) ^ (k + 1 + 1) = -((-1 : ℝ) ^ (k + 1)) := by
      rw [pow_succ (-1 : ℝ) (k + 1)]; ring
    rw [hsign_eq, mul_assoc (-((-1 : ℝ) ^ (k + 1))), hpow_eq, hfac_eq] at hz
    have h1 : d * ((bernoulli (2 * k + 2) : ℝ) / (2 * (k : ℝ) + 2)) =
        ((-1 : ℝ) ^ (k + 1) * (2 * π) ^ (2 * k + 1) * (bernoulli (2 * k + 2) : ℝ)) /
          (2 * ((2 * k + 1).factorial : ℝ) * (2 * (k : ℝ) + 2)) := by
      dsimp [d]
      rw [div_div, div_mul_div_comm]
    have h2 : -(riemannZeta (2 * (k : ℂ) + 2)).re / (2 * π) =
        ((-1 : ℝ) ^ (k + 1) * (2 * π) ^ (2 * k + 1) * (bernoulli (2 * k + 2) : ℝ) * π) /
          ((2 * (k : ℝ) + 2) * ((2 * k + 1).factorial : ℝ) * (2 * π)) := by
      rw [hz, ← neg_div, div_div]
      congr 1; ring
    rw [h1, h2,
      show (2 * (k : ℝ) + 2) * ((2 * k + 1).factorial : ℝ) * (2 * π) =
        (2 * ((2 * k + 1).factorial : ℝ) * (2 * (k : ℝ) + 2)) * π by ring,
      mul_div_mul_right _ _ pi_ne_zero]
  refine mul_left_cancel₀ hd_ne ?_
  rw [heq]
  set Z : ℝ := (riemannZeta (2 * (k : ℂ) + 2)).re
  set Z' : ℝ := (deriv riemannZeta (2 * (k : ℂ) + 2)).re
  calc (1 / (2 * π)) * ((eulerMascheroniConstant + log (2 * π)) * Z + -Z')
      = (-1 / (2 * π)) * (Z * (Z' / Z) - Z * log (2 * π) - Z * eulerMascheroniConstant) := by
          rw [mul_div_cancel₀ _ hz_pos.ne']; ring
    _ = (-Z / (2 * π)) * (Z' / Z - log (2 * π) - eulerMascheroniConstant) := by ring
    _ = d * ((bernoulli (2 * k + 2) : ℝ) / (2 * (k : ℝ) + 2)) *
          (Z' / Z - log (2 * π) - eulerMascheroniConstant) := by rw [← hd_prod]
    _ = d * ((bernoulli (2 * k + 2) : ℝ) / (2 * (k : ℝ) + 2) *
          (Z' / Z - log (2 * π) - eulerMascheroniConstant)) := by ring

end Real
