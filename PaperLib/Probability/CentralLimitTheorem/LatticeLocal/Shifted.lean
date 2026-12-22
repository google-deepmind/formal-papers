module

public import PaperLib.Probability.CentralLimitTheorem.LatticeLocal.Basic
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.InfinitePi

/-!
# Shifted Lattice Local Central Limit Theorem and Discrete Uniform Sum Asymptotics

This module extends `PaperLib.Probability.CentralLimitTheorem.LatticeLocal.Basic` to
integer-valued random variables with nonzero linear drift `n · m`, proves a general local CLT for
bounded span-1 i.i.d. integer sums, and specializes it to discrete uniform sums on `Fin D → Fin n`:

1. **Shifted Fourier discrepancy bound & API**: `abs_sqrt_mul_measureReal_sub_shifted_gaussian_le`
   bounds `|√n · P({Y = x}) - (2πv)^(-1/2) exp(-(x - a)^2 / (2nv))|` uniformly in `x : ℤ` by the
   `L¹` discrepancy between `exp(-i (s / √n) a) φ_Y(s / √n)` and `exp(-v s^2 / 2)` on `[-π√n, π√n]`
   plus the complementary Gaussian tail. We develop `SatisfiesShiftedLatticeLocalCLTWith`,
   `SatisfiesShiftedLatticeLocalCLT`, pointwise limit evaluations along `(x_n - n m) / √n → u` and
   `⌊n m⌋`, uniqueness of `(m, v)`, and `satisfiesShiftedLatticeLocalCLTWith_of_charFun_and_tail`.
2. **Bounded span-1 i.i.d. lattice local CLT**: on `Measure.infinitePi (fun _ ↦ ρ)` for a bounded
   step `ξ : α → ℤ` with consecutive positive-mass atoms `c, c + 1`, we derive `0 < v`, local
   quadratic Taylor expansion of `exp(-i t m) φ_ξ(t)`, and a uniform two-atom spectral gap
   `‖φ_ξ(t)‖ ≤ exp(-c₀ t^2)` on `[-π, π]` via Jordan's inequality, proving
   `satisfiesShiftedLatticeLocalCLTWith_infinitePi_of_bounded`.
3. **Discrete uniform sums & `[Nontrivial]` witnesses**: we establish the shifted lattice local CLT
   for uniform `Fin n` sums (`2 ≤ n`, `m = (n - 1) / 2`, `v = (n^2 - 1) / 12`), central-fiber
   asymptotics on `Fin D → Fin n`, and witnesses for constant zero, the parity-periodic `±1` walk
   on `ℕ → Fin 2` (showing span-1 cannot be dropped), and the Bernoulli `{0, 1}` walk.

## Main declarations

* `ProbabilityTheory.abs_sqrt_mul_measureReal_sub_shifted_gaussian_le`
* `ProbabilityTheory.bddAbove_range_abs_sqrt_mul_measureReal_sub_shifted_gaussian`,
  `ProbabilityTheory.SatisfiesShiftedLatticeLocalCLTWith`,
  `ProbabilityTheory.satisfiesShiftedLatticeLocalCLTWith_iff_forall_eventually`,
  `ProbabilityTheory.satisfiesShiftedLatticeLocalCLTWith_zero_iff`,
  `ProbabilityTheory.SatisfiesShiftedLatticeLocalCLT`
* `ProbabilityTheory.SatisfiesShiftedLatticeLocalCLTWith.tendsto_sqrt_mul_measureReal_of_tendsto`,
  `ProbabilityTheory.SatisfiesShiftedLatticeLocalCLTWith.tendsto_sqrt_mul_measureReal_of_sub_bdd`,
  `ProbabilityTheory.SatisfiesShiftedLatticeLocalCLTWith.tendsto_sqrt_mul_measureReal_floor`,
  `ProbabilityTheory.SatisfiesShiftedLatticeLocalCLTWith.unique_mean_variance`
* `ProbabilityTheory.satisfiesShiftedLatticeLocalCLTWith_of_charFun_and_tail`,
  `ProbabilityTheory.satisfiesShiftedLatticeLocalCLT_of_charFun_and_tail`
* `ProbabilityTheory.satisfiesShiftedLatticeLocalCLTWith_infinitePi_of_bounded`
* `ProbabilityTheory.satisfiesShiftedLatticeLocalCLTWith_uniform_fin`,
  `ProbabilityTheory.tendsto_sqrt_mul_card_filter_sum_fin_eq`,
  `ProbabilityTheory.tendsto_sqrt_pi_mul_card_filter_sum_fin_eq`
* `ProbabilityTheory.not_satisfiesShiftedLatticeLocalCLT_zero`,
  `ProbabilityTheory.not_satisfiesShiftedLatticeLocalCLT_parity_walk`,
  `ProbabilityTheory.exists_satisfiesShiftedLatticeLocalCLTWith_nontrivial`

## References

* Cosmin Pohoata, Dmitriy Zakharov, *On the number of high-dimensional partitions*,
  arXiv:2112.02436 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Internal Analytic Helpers -/

private lemma norm_cexp_I_mul_real' (a : ℝ) : ‖Complex.exp (Complex.I * (a : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma integrable_exp_neg_mul_sq_div_two' {v : ℝ} (hv : 0 < v) :
    Integrable (fun s : ℝ ↦ Real.exp (-(v * s ^ 2 / 2))) :=
  (integrable_exp_neg_mul_sq (half_pos hv)).congr
    (ae_of_all _ fun s ↦ by simp [show -(v / 2) * s ^ 2 = -(v * s ^ 2 / 2) by ring])

private lemma tendsto_setIntegral_tail_exp_neg_mul_sq' {a : ℝ} (ha : 0 < a) :
    Tendsto (fun M : ℝ ↦ ∫ s in {s : ℝ | M ≤ |s|}, Real.exp (-(a * s ^ 2))) atTop (𝓝 0) := by
  have hint : Integrable (fun s : ℝ ↦ Real.exp (-(a * s ^ 2))) :=
    (integrable_exp_neg_mul_sq ha).congr (ae_of_all _ fun s ↦ by ring_nf)
  have hmeas : ∀ M : ℝ, MeasurableSet {s : ℝ | M ≤ |s|} :=
    fun _ ↦ measurableSet_le measurable_const continuous_abs.measurable
  have hrew : (fun M : ℝ ↦ ∫ s in {s : ℝ | M ≤ |s|}, Real.exp (-(a * s ^ 2))) =
      fun M : ℝ ↦ ∫ s : ℝ, ({s : ℝ | M ≤ |s|}).indicator (fun s ↦ Real.exp (-(a * s ^ 2))) s :=
    funext fun M ↦ (integral_indicator (hmeas M)).symm
  rw [hrew, ← integral_zero ℝ ℝ]
  refine tendsto_integral_filter_of_dominated_convergence
      (fun s : ℝ ↦ Real.exp (-(a * s ^ 2)))
      (Eventually.of_forall fun M ↦ hint.aestronglyMeasurable.indicator (hmeas M))
      (Eventually.of_forall fun M ↦ ae_of_all _ fun s ↦ by
        have hpos : 0 ≤ ({s : ℝ | M ≤ |s|}).indicator (fun s ↦ Real.exp (-(a * s ^ 2))) s :=
          Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _
        rw [Real.norm_eq_abs, abs_of_nonneg hpos]
        exact Set.indicator_le_self' (fun _ _ ↦ (Real.exp_pos _).le) s) hint ?_
  refine ae_of_all _ fun s ↦ tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop |s|] with M hM
  exact (Set.indicator_of_notMem (show s ∉ {s : ℝ | M ≤ |s|} from not_le.mpr hM) _).symm

private lemma hasDerivAt_cexp_I_mul (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.exp (Complex.I * (y : ℂ)))
      (Complex.exp (Complex.I * (x : ℂ)) * (Complex.I * 1)) x :=
  (Complex.ofRealCLM.hasDerivAt.const_mul Complex.I).cexp

private lemma norm_cexp_I_mul_sub_linear_le (u : ℝ) :
    ‖Complex.exp (Complex.I * (u : ℂ)) - (1 + Complex.I * (u : ℂ))‖ ≤ u ^ 2 / 2 := by
  wlog hu : 0 ≤ u generalizing u
  · have hconj :
        starRingEnd ℂ (Complex.exp (Complex.I * ((-u : ℝ) : ℂ)) -
            (1 + Complex.I * ((-u : ℝ) : ℂ))) =
          Complex.exp (Complex.I * (u : ℂ)) - (1 + Complex.I * (u : ℂ)) := by
      simp [← Complex.exp_conj]
    rw [← hconj, RCLike.norm_conj, ← neg_sq u]; exact this (-u) (by linarith)
  let f : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * (x : ℂ)) - (1 + Complex.I * (x : ℂ))
  have hf : ∀ x : ℝ, HasDerivAt f (Complex.I * (Complex.exp (Complex.I * (x : ℂ)) - 1)) x :=
      fun x ↦ by
    have hc : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    exact ((hasDerivAt_cexp_I_mul x).sub
      ((hasDerivAt_const x (1 : ℂ)).add (hc.const_mul Complex.I))).congr_deriv (by ring)
  have hB : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := fun x ↦ by
    simpa using (hasDerivAt_pow 2 x).div_const 2
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun x _ ↦ (hf x).continuousAt.continuousWithinAt) (fun x _ ↦ (hf x).hasDerivWithinAt)
    (by simp [f]) hB
    (fun x hx ↦ by
      simp only [norm_mul, Complex.norm_I, one_mul]
      simpa [Real.norm_eq_abs, abs_of_nonneg hx.1] using
        Real.norm_exp_I_mul_ofReal_sub_one_le (x := x))
    ⟨hu, le_rfl⟩

private lemma norm_cexp_I_mul_sub_quadratic_le (u : ℝ) :
    ‖Complex.exp (Complex.I * (u : ℂ)) - (1 + Complex.I * (u : ℂ) - (u : ℂ) ^ 2 / 2)‖ ≤
      |u| ^ 3 / 6 := by
  wlog hu : 0 ≤ u generalizing u
  · have hconj :
        starRingEnd ℂ (Complex.exp (Complex.I * ((-u : ℝ) : ℂ)) -
            (1 + Complex.I * ((-u : ℝ) : ℂ) - ((-u : ℝ) : ℂ) ^ 2 / 2)) =
          Complex.exp (Complex.I * (u : ℂ)) - (1 + Complex.I * (u : ℂ) - (u : ℂ) ^ 2 / 2) := by
      simp [← Complex.exp_conj, map_ofNat]
    rw [← hconj, RCLike.norm_conj, ← abs_neg u]; exact this (-u) (by linarith)
  let f : ℝ → ℂ := fun x ↦
    Complex.exp (Complex.I * (x : ℂ)) - (1 + Complex.I * (x : ℂ) - (x : ℂ) ^ 2 / 2)
  have hf : ∀ x : ℝ, HasDerivAt f
      (Complex.I * (Complex.exp (Complex.I * (x : ℂ)) - (1 + Complex.I * (x : ℂ)))) x := fun x ↦ by
    have hc : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    have hpoly : HasDerivAt (fun y : ℝ ↦ (1 : ℂ) + Complex.I * (y : ℂ) - (y : ℂ) ^ 2 / 2)
        (0 + Complex.I * 1 - (x : ℂ)) x :=
      ((hasDerivAt_const x (1 : ℂ)).add (hc.const_mul Complex.I)).sub
        (((hc.pow 2).div_const 2).congr_deriv (by push_cast; ring))
    refine ((hasDerivAt_cexp_I_mul x).sub hpoly).congr_deriv ?_
    linear_combination (x : ℂ) * Complex.I_mul_I
  have hB : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ y ^ 3 / 6) (x ^ 2 / 2) x := fun x ↦ by
    convert (hasDerivAt_pow 3 x).div_const 6 using 1; ring
  rw [abs_of_nonneg hu]
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun x _ ↦ (hf x).continuousAt.continuousWithinAt) (fun x _ ↦ (hf x).hasDerivWithinAt)
    (by simp [f]) hB
    (fun x _ ↦ by
      simp only [norm_mul, Complex.norm_I, one_mul]; exact norm_cexp_I_mul_sub_linear_le x)
    ⟨hu, le_rfl⟩

private lemma tendsto_pow_exp_of_tendsto_mul_sub_one' {z : ℕ → ℂ} {w : ℂ}
    (h : Tendsto (fun n : ℕ ↦ (n : ℂ) * (z n - 1)) atTop (𝓝 w)) :
    Tendsto (fun n : ℕ ↦ z n ^ n) atTop (𝓝 (Complex.exp w)) := by
  have hz_sub : Tendsto (fun n : ℕ ↦ z n - 1) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℂ))⁻¹) atTop (𝓝 0) :=
      ((Complex.continuous_ofReal.tendsto 0).comp
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).congr fun n ↦ by simp
    have hmul : Tendsto (fun n : ℕ ↦ ((n : ℂ))⁻¹ * ((n : ℂ) * (z n - 1))) atTop (𝓝 0) := by
      simpa using hinv.mul h
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (by omega) : (n : ℂ) ≠ 0)]
  have hz_norm : Tendsto (fun n : ℕ ↦ ‖z n - 1‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using hz_sub.norm
  have hlog : Tendsto (fun n : ℕ ↦ (n : ℂ) * Complex.log (z n)) atTop (𝓝 w) := by
    have hdiff : Tendsto (fun n : ℕ ↦ (n : ℂ) * (Complex.log (z n) - (z n - 1))) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (by simpa only [mul_zero] using h.norm.mul hz_norm))
      filter_upwards [hz_norm.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with n hn
      have hlog_bd :=
        Complex.norm_log_one_add_sub_self_le (z := z n - 1) (lt_trans hn (by norm_num))
      rw [show 1 + (z n - 1) = z n by ring] at hlog_bd
      have hinv2 : (1 - ‖z n - 1‖)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) two_pos]; linarith
      calc ‖(n : ℂ) * (Complex.log (z n) - (z n - 1))‖
          = ‖(n : ℂ)‖ * ‖Complex.log (z n) - (z n - 1)‖ := norm_mul _ _
        _ ≤ ‖(n : ℂ)‖ * (‖z n - 1‖ ^ 2 * (1 - ‖z n - 1‖)⁻¹ / 2) := by gcongr
        _ ≤ ‖(n : ℂ)‖ * (‖z n - 1‖ ^ 2 * 2 / 2) := by gcongr
        _ = ‖(n : ℂ) * (z n - 1)‖ * ‖z n - 1‖ := by rw [norm_mul]; ring
    simpa only [zero_add] using (hdiff.add h).congr fun n ↦ by ring
  refine (Complex.continuous_exp.tendsto w |>.comp hlog).congr' ?_
  filter_upwards [hz_norm.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with n hn
  have hzne : z n ≠ 0 := by intro h0; rw [h0, zero_sub, norm_neg, norm_one] at hn; linarith
  change Complex.exp ((n : ℂ) * Complex.log (z n)) = z n ^ n
  rw [Complex.exp_natCast_mul, Complex.exp_log hzne]

/-! ### Shifted Quantitative Lattice Discrepancy Bound -/

/-- Shifted quantitative lattice local error bound: for any probability space `(Ω, P)`, measurable
`Y : Ω → ℤ`, `1 ≤ n`, shift `a : ℝ`, variance `v > 0`, and `x : ℤ`, the discrepancy between
`√n · P({Y = x})` and `(2πv)^(-1/2) exp(-(x - a)^2 / (2nv))` is bounded uniformly in `x` by the
shifted characteristic-function `L¹` discrepancy on `[-π√n, π√n]` plus the complementary Gaussian
frequency tail. -/
theorem abs_sqrt_mul_measureReal_sub_shifted_gaussian_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : Ω → ℤ} (hY : Measurable Y) {n : ℕ} (hn : 1 ≤ n) (a : ℝ) {v : ℝ} (hv : 0 < v)
    (x : ℤ) :
    |Real.sqrt (n : ℝ) * P.real {ω | Y ω = x} -
        (1 / Real.sqrt (2 * Real.pi * v)) *
          Real.exp (-((x : ℝ) - a) ^ 2 / (2 * (n : ℝ) * v))| ≤
      (2 * Real.pi)⁻¹ *
        (∫ s in Set.Icc (-Real.pi * Real.sqrt (n : ℝ)) (Real.pi * Real.sqrt (n : ℝ)),
          ‖Complex.exp (-Complex.I * (s / Real.sqrt (n : ℝ) : ℂ) * (a : ℂ)) *
              charFun (P.map (fun ω ↦ (Y ω : ℝ))) (s / Real.sqrt (n : ℝ)) -
            Complex.exp (-((v * s ^ 2 / 2 : ℝ) : ℂ))‖) +
      (2 * Real.pi)⁻¹ *
        ∫ s in (Set.Icc (-Real.pi * Real.sqrt (n : ℝ)) (Real.pi * Real.sqrt (n : ℝ)))ᶜ,
          Real.exp (-(v * s ^ 2 / 2)) := by
  set r : ℝ := Real.sqrt (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hn_pos
  have hr_ne : r ≠ 0 := hr_pos.ne'
  set I : Set ℝ := Set.Icc (-Real.pi * r) (Real.pi * r)
  set φ : ℝ → ℂ := fun t ↦ charFun (P.map (fun ω ↦ (Y ω : ℝ))) t
  set ψ : ℝ → ℂ := fun s ↦ Complex.exp (-Complex.I * (s / r : ℂ) * (a : ℂ)) * φ (s / r)
  set g : ℝ → ℂ := fun s ↦ Complex.exp (-((v * s ^ 2 / 2 : ℝ) : ℂ))
  set u : ℝ := ((x : ℝ) - a) / r
  set e : ℝ → ℂ := fun s ↦ Complex.exp (-Complex.I * (s : ℂ) * (u : ℂ))
  have he_norm : ∀ s : ℝ, ‖e s‖ = 1 := fun s ↦ by
    dsimp only [e]
    rw [show -Complex.I * (s : ℂ) * (u : ℂ) = Complex.I * ((-(s * u) : ℝ) : ℂ) by
        push_cast; ring, norm_cexp_I_mul_real']
  have hg_norm : ∀ s : ℝ, ‖g s‖ = Real.exp (-(v * s ^ 2 / 2)) := fun s ↦ by
    dsimp only [g]
    rw [show -((v * s ^ 2 / 2 : ℝ) : ℂ) = ((-(v * s ^ 2 / 2) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_exp_ofReal]
  have hLHS_repr :
      ((r * P.real {ω | Y ω = x} : ℝ) : ℂ) = (2 * (Real.pi : ℂ))⁻¹ * ∫ s in I, e s * ψ s := by
    have hcomp := intervalIntegral.integral_comp_div
      (f := fun t : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) * φ t)
      (a := -Real.pi * r) (b := Real.pi * r) (c := r) hr_ne
    rw [mul_div_cancel_right₀ _ hr_ne, mul_div_cancel_right₀ _ hr_ne] at hcomp
    have hinv := ofReal_measureReal_eq_inv_two_pi_mul_intervalIntegral_charFun P hY x
    have hmul : ((r * P.real {ω | Y ω = x} : ℝ) : ℂ) =
        (2 * (Real.pi : ℂ))⁻¹ * (r • ∫ t in (-Real.pi)..Real.pi,
          Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) * φ t) := by
      rw [Complex.ofReal_mul, hinv, Complex.real_smul]; ring
    rw [hmul, ← hcomp, intervalIntegral.integral_of_le (by nlinarith [Real.pi_pos, hr_pos]),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    congr 1
    refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
    dsimp only [e, ψ, u]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; field_simp [hr_ne]; ring
  have hRHS_repr :
      (((1 / Real.sqrt (2 * Real.pi * v)) *
          Real.exp (-((x : ℝ) - a) ^ 2 / (2 * (n : ℝ) * v)) : ℝ) : ℂ) =
        (2 * (Real.pi : ℂ))⁻¹ * ∫ s : ℝ, e s * g s := by
    have hu_sq : -u ^ 2 / (2 * v) = -((x : ℝ) - a) ^ 2 / (2 * (n : ℝ) * v) := by
      dsimp only [u]; rw [div_pow, Real.sq_sqrt hn_pos.le]; field_simp [hn_pos.ne', hv.ne']
    rw [← hu_sq]
    exact ofReal_gaussianDensity_eq_inv_two_pi_mul_integral_cexp hv u
  have heg_int : Integrable (fun s : ℝ ↦ e s * g s) :=
    (integrable_exp_neg_mul_sq_div_two' hv).mono' (by fun_prop)
      (ae_of_all _ fun s ↦ by rw [norm_mul, he_norm, one_mul, hg_norm])
  have heψ_intOn : IntegrableOn (fun s : ℝ ↦ e s * ψ s) I := by
    have hcont : Continuous ψ :=
      ((by fun_prop : Continuous fun s : ℝ ↦
        Complex.exp (-Complex.I * (s / r : ℂ) * (a : ℂ)))).mul
          (continuous_charFun.comp (continuous_id.div_const r))
    exact ((by fun_prop : Continuous e).mul hcont).continuousOn.integrableOn_Icc
  have hdiff :
      ((r * P.real {ω | Y ω = x} - (1 / Real.sqrt (2 * Real.pi * v)) *
            Real.exp (-((x : ℝ) - a) ^ 2 / (2 * (n : ℝ) * v)) : ℝ) : ℂ) =
        (2 * (Real.pi : ℂ))⁻¹ * ((∫ s in I, e s * (ψ s - g s)) - ∫ s in Iᶜ, e s * g s) := by
    have hsplit_eg : ∫ s : ℝ, e s * g s = (∫ s in I, e s * g s) + ∫ s in Iᶜ, e s * g s :=
      (MeasureTheory.integral_add_compl measurableSet_Icc heg_int).symm
    rw [Complex.ofReal_sub, hLHS_repr, hRHS_repr, hsplit_eg, ← mul_sub]
    refine congrArg ((2 * (Real.pi : ℂ))⁻¹ * ·) ?_
    rw [sub_add_eq_sub_sub, ← integral_sub heψ_intOn heg_int.integrableOn]
    exact congrArg (· - ∫ s in Iᶜ, e s * g s)
      (setIntegral_congr_fun measurableSet_Icc fun s _ ↦ by ring)
  have h1 : ‖∫ s in I, e s * (ψ s - g s)‖ ≤ ∫ s in I, ‖ψ s - g s‖ :=
    (norm_integral_le_integral_norm _).trans_eq <|
      setIntegral_congr_fun measurableSet_Icc fun s _ ↦ by rw [norm_mul, he_norm, one_mul]
  have h2 : ‖∫ s in Iᶜ, e s * g s‖ ≤ ∫ s in Iᶜ, Real.exp (-(v * s ^ 2 / 2)) :=
    (norm_integral_le_integral_norm _).trans_eq <|
      setIntegral_congr_fun measurableSet_Icc.compl fun s _ ↦ by
        rw [norm_mul, he_norm, one_mul, hg_norm]
  calc |r * P.real {ω | Y ω = x} - (1 / Real.sqrt (2 * Real.pi * v)) *
          Real.exp (-((x : ℝ) - a) ^ 2 / (2 * (n : ℝ) * v))|
      = ‖(2 * (Real.pi : ℂ))⁻¹ * ((∫ s in I, e s * (ψ s - g s)) - ∫ s in Iᶜ, e s * g s)‖ := by
        rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiff]
    _ = (2 * Real.pi)⁻¹ * ‖(∫ s in I, e s * (ψ s - g s)) - ∫ s in Iᶜ, e s * g s‖ := by
        rw [norm_mul]; simp [abs_of_pos Real.pi_pos]
    _ ≤ (2 * Real.pi)⁻¹ * (‖∫ s in I, e s * (ψ s - g s)‖ + ‖∫ s in Iᶜ, e s * g s‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
    _ ≤ (2 * Real.pi)⁻¹ * (∫ s in I, ‖ψ s - g s‖) +
          (2 * Real.pi)⁻¹ * ∫ s in Iᶜ, Real.exp (-(v * s ^ 2 / 2)) := by
        nlinarith [h1, h2, show (0 : ℝ) ≤ (2 * Real.pi)⁻¹ by positivity]

/-! ### Shifted Lattice Local CLT Predicates and Pointwise / Uniqueness API -/

/-- For any finite measure `μ`, integer-valued function `Y : Ω → ℤ`, `n : ℕ`, and `a, v : ℝ`, the
range of the pointwise shifted lattice local CLT discrepancies over `x : ℤ` is bounded above. -/
theorem bddAbove_range_abs_sqrt_mul_measureReal_sub_shifted_gaussian
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (Y : Ω → ℤ) (n : ℕ) (a v : ℝ) :
    BddAbove (Set.range fun x : ℤ ↦
      |Real.sqrt (n : ℝ) * μ.real {ω | Y ω = x} -
        (1 / Real.sqrt (2 * Real.pi * v)) *
          Real.exp (-((x : ℝ) - a) ^ 2 / (2 * (n : ℝ) * v))|) := by
  refine ⟨Real.sqrt (n : ℝ) * μ.real Set.univ + 1 / Real.sqrt (2 * Real.pi * v), ?_⟩
  rintro _ ⟨x, rfl⟩
  have h1 : |Real.sqrt (n : ℝ) * μ.real {ω | Y ω = x}| ≤ Real.sqrt (n : ℝ) * μ.real Set.univ := by
    rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) measureReal_nonneg)]
    exact mul_le_mul_of_nonneg_left (measureReal_mono (Set.subset_univ _)) (Real.sqrt_nonneg _)
  have h2 : |(1 / Real.sqrt (2 * Real.pi * v)) *
        Real.exp (-((x : ℝ) - a) ^ 2 / (2 * (n : ℝ) * v))| ≤ 1 / Real.sqrt (2 * Real.pi * v) := by
    rw [abs_of_nonneg (mul_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_pos _).le)]
    by_cases hv : v ≤ 0
    · rw [Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) hv)]
      simp
    · push Not at hv
      exact mul_le_of_le_one_right (one_div_nonneg.mpr (Real.sqrt_nonneg _)) <|
        Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  exact (abs_sub _ _).trans (add_le_add h1 h2)

/-- An integer-valued sequence `S : ℕ → Ω → ℤ` satisfies the shifted lattice local central limit
theorem with mean `m` and variance `v` under `μ` if `0 < v` and the uniform discrepancy
`⨆ x : ℤ, |√n · μ.real {ω | S n ω = x} - (2πv)^(-1/2) exp(-(x - n m)^2 / (2nv))|` tends to `0`.
On finite measure spaces, this is equivalent to uniform convergence over `x : ℤ`
(see `satisfiesShiftedLatticeLocalCLTWith_iff_forall_eventually`). -/
def SatisfiesShiftedLatticeLocalCLTWith {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : ℕ → Ω → ℤ) (m v : ℝ) : Prop :=
  0 < v ∧
    Tendsto (fun n : ℕ ↦ ⨆ x : ℤ,
      |Real.sqrt (n : ℝ) * μ.real {ω | S n ω = x} -
        (1 / Real.sqrt (2 * Real.pi * v)) *
          Real.exp (-((x : ℝ) - (n : ℝ) * m) ^ 2 / (2 * (n : ℝ) * v))|)
      atTop (𝓝 0)

theorem satisfiesShiftedLatticeLocalCLTWith_def {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : ℕ → Ω → ℤ) (m v : ℝ) :
    SatisfiesShiftedLatticeLocalCLTWith μ S m v =
      (0 < v ∧ Tendsto (fun n : ℕ ↦ ⨆ x : ℤ,
          |Real.sqrt (n : ℝ) * μ.real {ω | S n ω = x} -
            (1 / Real.sqrt (2 * Real.pi * v)) *
              Real.exp (-((x : ℝ) - (n : ℝ) * m) ^ 2 / (2 * (n : ℝ) * v))|)
          atTop (𝓝 0)) := rfl

theorem satisfiesShiftedLatticeLocalCLTWith_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : ℕ → Ω → ℤ) (m v : ℝ) :
    SatisfiesShiftedLatticeLocalCLTWith μ S m v ↔
      0 < v ∧ Tendsto (fun n : ℕ ↦ ⨆ x : ℤ,
          |Real.sqrt (n : ℝ) * μ.real {ω | S n ω = x} -
            (1 / Real.sqrt (2 * Real.pi * v)) *
              Real.exp (-((x : ℝ) - (n : ℝ) * m) ^ 2 / (2 * (n : ℝ) * v))|)
          atTop (𝓝 0) := Iff.rfl

/-- Uniform-`ε` characterization of `SatisfiesShiftedLatticeLocalCLTWith` on any finite measure
space. -/
theorem satisfiesShiftedLatticeLocalCLTWith_iff_forall_eventually
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {S : ℕ → Ω → ℤ} {m v : ℝ} :
    SatisfiesShiftedLatticeLocalCLTWith μ S m v ↔
      0 < v ∧ ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℤ,
        |Real.sqrt (n : ℝ) * μ.real {ω | S n ω = x} -
          (1 / Real.sqrt (2 * Real.pi * v)) *
            Real.exp (-((x : ℝ) - (n : ℝ) * m) ^ 2 / (2 * (n : ℝ) * v))| < ε := by
  rw [satisfiesShiftedLatticeLocalCLTWith_iff, Metric.tendsto_atTop]
  constructor
  · rintro ⟨hv, hlim⟩
    refine ⟨hv, fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := hlim ε hε
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn x ↦ ?_⟩
    have hdist := hN n hn
    rw [Real.dist_eq, sub_zero] at hdist
    exact (le_ciSup (bddAbove_range_abs_sqrt_mul_measureReal_sub_shifted_gaussian
      μ (S n) n ((n : ℝ) * m) v) x).trans_lt ((le_abs_self _).trans_lt hdist)
  · rintro ⟨hv, hε_all⟩
    refine ⟨hv, fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hε_all (ε / 2) (half_pos hε))
    refine ⟨N, fun n hn ↦ ?_⟩
    have hsup_nonneg : 0 ≤ ⨆ x : ℤ,
        |Real.sqrt (n : ℝ) * μ.real {ω | S n ω = x} -
          (1 / Real.sqrt (2 * Real.pi * v)) *
            Real.exp (-((x : ℝ) - (n : ℝ) * m) ^ 2 / (2 * (n : ℝ) * v))| :=
      le_ciSup_of_le (bddAbove_range_abs_sqrt_mul_measureReal_sub_shifted_gaussian
        μ (S n) n ((n : ℝ) * m) v) 0 (abs_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nonneg]
    linarith [ciSup_le fun x ↦ (hN n hn x).le]

/-- At zero drift `m = 0`, `SatisfiesShiftedLatticeLocalCLTWith` reduces to
`SatisfiesLatticeLocalCLTWith`. -/
theorem satisfiesShiftedLatticeLocalCLTWith_zero_iff
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (S : ℕ → Ω → ℤ) (v : ℝ) :
    SatisfiesShiftedLatticeLocalCLTWith μ S 0 v ↔ SatisfiesLatticeLocalCLTWith μ S v := by
  simp [satisfiesShiftedLatticeLocalCLTWith_iff, satisfiesLatticeLocalCLTWith_iff]

/-- An integer-valued sequence `S : ℕ → Ω → ℤ` satisfies the shifted lattice local central limit
theorem under `μ` if there exist `m, v : ℝ` such that
`SatisfiesShiftedLatticeLocalCLTWith μ S m v`. -/
def SatisfiesShiftedLatticeLocalCLT {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : ℕ → Ω → ℤ) : Prop :=
  ∃ m v : ℝ, SatisfiesShiftedLatticeLocalCLTWith μ S m v

theorem satisfiesShiftedLatticeLocalCLT_def {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : ℕ → Ω → ℤ) :
    SatisfiesShiftedLatticeLocalCLT μ S =
      (∃ m v : ℝ, SatisfiesShiftedLatticeLocalCLTWith μ S m v) := rfl

theorem satisfiesShiftedLatticeLocalCLT_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : ℕ → Ω → ℤ) :
    SatisfiesShiftedLatticeLocalCLT μ S ↔
      ∃ m v : ℝ, SatisfiesShiftedLatticeLocalCLTWith μ S m v := Iff.rfl

private lemma tendsto_discrepancy_along
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {S : ℕ → Ω → ℤ} {m v : ℝ} (h : SatisfiesShiftedLatticeLocalCLTWith μ S m v)
    (x : ℕ → ℤ) :
    Tendsto (fun n : ℕ ↦
      Real.sqrt (n : ℝ) * μ.real {ω | S n ω = x n} -
        (1 / Real.sqrt (2 * Real.pi * v)) *
          Real.exp (-((x n : ℝ) - (n : ℝ) * m) ^ 2 / (2 * (n : ℝ) * v)))
      atTop (𝓝 0) := by
  obtain ⟨_, hε⟩ := satisfiesShiftedLatticeLocalCLTWith_iff_forall_eventually.mp h
  rw [Metric.tendsto_atTop]
  intro ε hε_pos
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hε ε hε_pos)
  exact ⟨N, fun n hn ↦ by simpa [Real.dist_eq] using hN n hn (x n)⟩

/-- Pointwise evaluation of `SatisfiesShiftedLatticeLocalCLTWith` along a sequence `x n : ℤ`
satisfying `(x n - n * m) / √n → u`. -/
theorem SatisfiesShiftedLatticeLocalCLTWith.tendsto_sqrt_mul_measureReal_of_tendsto
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {S : ℕ → Ω → ℤ} {m v : ℝ} (h : SatisfiesShiftedLatticeLocalCLTWith μ S m v)
    {x : ℕ → ℤ} {u : ℝ}
    (hx : Tendsto (fun n : ℕ ↦ ((x n : ℝ) - (n : ℝ) * m) / Real.sqrt (n : ℝ)) atTop (𝓝 u)) :
    Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) * μ.real {ω | S n ω = x n})
      atTop (𝓝 ((1 / Real.sqrt (2 * Real.pi * v)) * Real.exp (-u ^ 2 / (2 * v)))) := by
  have hv := h.1
  have hgauss : Tendsto (fun n : ℕ ↦
      (1 / Real.sqrt (2 * Real.pi * v)) *
        Real.exp (-((x n : ℝ) - (n : ℝ) * m) ^ 2 / (2 * (n : ℝ) * v)))
      atTop (𝓝 ((1 / Real.sqrt (2 * Real.pi * v)) * Real.exp (-u ^ 2 / (2 * v)))) := by
    have hcont : Continuous (fun z : ℝ ↦
        (1 / Real.sqrt (2 * Real.pi * v)) * Real.exp (-z ^ 2 / (2 * v))) := by fun_prop
    refine (hcont.tendsto u |>.comp hx).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp only [Function.comp_def]
    rw [div_pow, Real.sq_sqrt hn_pos.le]; congr 2; field_simp [hn_pos.ne', hv.ne']
  simpa using (tendsto_discrepancy_along h x).add hgauss

/-- Pointwise evaluation of `SatisfiesShiftedLatticeLocalCLTWith` along any integer sequence
staying at bounded distance from `n * m`. -/
theorem SatisfiesShiftedLatticeLocalCLTWith.tendsto_sqrt_mul_measureReal_of_sub_bdd
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {S : ℕ → Ω → ℤ} {m v : ℝ} (h : SatisfiesShiftedLatticeLocalCLTWith μ S m v)
    {x : ℕ → ℤ} {C : ℝ} (hbdd : ∀ᶠ n : ℕ in atTop, |(x n : ℝ) - (n : ℝ) * m| ≤ C) :
    Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) * μ.real {ω | S n ω = x n})
      atTop (𝓝 (1 / Real.sqrt (2 * Real.pi * v))) := by
  have hx0 : Tendsto (fun n : ℕ ↦ ((x n : ℝ) - (n : ℝ) * m) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      ((tendsto_const_nhds (x := C)).div_atTop
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)))
    filter_upwards [hbdd] with n hn
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right hn (Real.sqrt_nonneg _)
  simpa using h.tendsto_sqrt_mul_measureReal_of_tendsto hx0

/-- Pointwise evaluation of `SatisfiesShiftedLatticeLocalCLTWith` at `x n = ⌊(n : ℝ) * m⌋`. -/
theorem SatisfiesShiftedLatticeLocalCLTWith.tendsto_sqrt_mul_measureReal_floor
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {S : ℕ → Ω → ℤ} {m v : ℝ} (h : SatisfiesShiftedLatticeLocalCLTWith μ S m v) :
    Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) * μ.real {ω | S n ω = ⌊(n : ℝ) * m⌋})
      atTop (𝓝 (1 / Real.sqrt (2 * Real.pi * v))) :=
  h.tendsto_sqrt_mul_measureReal_of_sub_bdd (C := 1) (Eventually.of_forall fun n ↦
    abs_le.mpr ⟨by linarith [Int.lt_floor_add_one ((n : ℝ) * m)],
      by linarith [Int.floor_le ((n : ℝ) * m)]⟩)

/-- Both the drift `m` and the variance `v` in `SatisfiesShiftedLatticeLocalCLTWith` are uniquely
determined on any finite measure space. -/
theorem SatisfiesShiftedLatticeLocalCLTWith.unique_mean_variance
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {S : ℕ → Ω → ℤ} {m₁ m₂ v₁ v₂ : ℝ}
    (h₁ : SatisfiesShiftedLatticeLocalCLTWith μ S m₁ v₁)
    (h₂ : SatisfiesShiftedLatticeLocalCLTWith μ S m₂ v₂) :
    m₁ = m₂ ∧ v₁ = v₂ := by
  have hm : m₁ = m₂ := by
    by_contra hne
    have hlim₁ := h₁.tendsto_sqrt_mul_measureReal_floor
    have hv₂ := h₂.1
    let x : ℕ → ℤ := fun n ↦ ⌊(n : ℝ) * m₁⌋
    have hgap_pos : 0 < |m₁ - m₂| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have harg_atTop :
        Tendsto (fun n : ℕ ↦ ((x n : ℝ) - (n : ℝ) * m₂) ^ 2 / (2 * (n : ℝ) * v₂))
          atTop atTop := by
      have hlin : Tendsto (fun n : ℕ ↦ ((n : ℝ) * |m₁ - m₂| / 2) ^ 2 / (2 * (n : ℝ) * v₂))
          atTop atTop := by
        refine (tendsto_natCast_atTop_atTop.atTop_mul_const
          (by positivity : 0 < |m₁ - m₂| ^ 2 / (8 * v₂))).congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        field_simp [hn_pos.ne', hv₂.ne']; ring
      refine tendsto_atTop_mono' atTop ?_ hlin
      filter_upwards [Filter.eventually_ge_atTop 1,
        (tendsto_natCast_atTop_atTop.atTop_mul_const hgap_pos).eventually_ge_atTop 2] with n _ hge
      have hfloor : |(x n : ℝ) - (n : ℝ) * m₁| ≤ 1 :=
        abs_le.mpr ⟨by linarith [Int.lt_floor_add_one ((n : ℝ) * m₁)],
          by linarith [Int.floor_le ((n : ℝ) * m₁)]⟩
      have hsplit : (n : ℝ) * |m₁ - m₂| =
          |((x n : ℝ) - (n : ℝ) * m₂) - ((x n : ℝ) - (n : ℝ) * m₁)| := by
        rw [show ((x n : ℝ) - (n : ℝ) * m₂) - ((x n : ℝ) - (n : ℝ) * m₁) =
            (n : ℝ) * (m₁ - m₂) by ring, abs_mul,
          abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]
      have htri := abs_sub_le ((x n : ℝ) - (n : ℝ) * m₂) 0 ((x n : ℝ) - (n : ℝ) * m₁)
      simp only [sub_zero, zero_sub, abs_neg] at htri
      have hge_half : (n : ℝ) * |m₁ - m₂| / 2 ≤ |(x n : ℝ) - (n : ℝ) * m₂| := by
        linarith [hfloor, hsplit, htri]
      have hsq : ((n : ℝ) * |m₁ - m₂| / 2) ^ 2 ≤ ((x n : ℝ) - (n : ℝ) * m₂) ^ 2 := by
        rw [← sq_abs ((x n : ℝ) - (n : ℝ) * m₂)]; exact pow_le_pow_left₀ (by positivity) hge_half 2
      exact div_le_div_of_nonneg_right hsq (by positivity)
    have hexp0 :
        Tendsto (fun n : ℕ ↦ Real.exp (-((x n : ℝ) - (n : ℝ) * m₂) ^ 2 / (2 * (n : ℝ) * v₂)))
          atTop (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp harg_atTop)).congr
        fun n ↦ by simp only [Function.comp_def, neg_div]
    have hexp_zero : Tendsto (fun n : ℕ ↦ (1 / Real.sqrt (2 * Real.pi * v₂)) *
        Real.exp (-((x n : ℝ) - (n : ℝ) * m₂) ^ 2 / (2 * (n : ℝ) * v₂))) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hexp0
    have hlim₂ : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) * μ.real {ω | S n ω = x n})
        atTop (𝓝 0) := by simpa using (tendsto_discrepancy_along h₂ x).add hexp_zero
    have heq := tendsto_nhds_unique hlim₁ hlim₂
    have hv₁ := h₁.1
    linarith [show 0 < 1 / Real.sqrt (2 * Real.pi * v₁) by positivity]
  refine ⟨hm, ?_⟩
  subst hm
  have heq := tendsto_nhds_unique h₁.tendsto_sqrt_mul_measureReal_floor
    h₂.tendsto_sqrt_mul_measureReal_floor
  have hsqrt : Real.sqrt (2 * Real.pi * v₁) = Real.sqrt (2 * Real.pi * v₂) := by
    simpa [one_div] using congrArg Inv.inv heq
  have hprod : 2 * Real.pi * v₁ = 2 * Real.pi * v₂ := by
    calc 2 * Real.pi * v₁ = (Real.sqrt (2 * Real.pi * v₁)) ^ 2 :=
          (Real.sq_sqrt (mul_nonneg (by positivity) h₁.1.le)).symm
      _ = (Real.sqrt (2 * Real.pi * v₂)) ^ 2 := by rw [hsqrt]
      _ = 2 * Real.pi * v₂ := Real.sq_sqrt (mul_nonneg (by positivity) h₂.1.le)
  exact mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) hprod

/-! ### Shifted Fourier-Analytic Criterion -/

/-- Shifted Fourier-analytic sufficient criterion for `SatisfiesShiftedLatticeLocalCLTWith`. -/
theorem satisfiesShiftedLatticeLocalCLTWith_of_charFun_and_tail
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ℕ → Ω → ℤ} (hS : ∀ n, Measurable (S n)) {m v : ℝ} (hv : 0 < v)
    (hchar : ∀ s : ℝ,
      Tendsto (fun n : ℕ ↦
          Complex.exp (-Complex.I * (s / Real.sqrt (n : ℝ) : ℂ) * ((n : ℂ) * (m : ℂ))) *
            charFun (μ.map (fun ω ↦ (S n ω : ℝ))) (s / Real.sqrt (n : ℝ)))
        atTop (𝓝 (Complex.exp (-((v * s ^ 2 / 2 : ℝ) : ℂ)))))
    (htail : ∀ ε > 0, ∃ M > 0, ∀ᶠ n : ℕ in atTop,
      ∫ s in {s ∈ Set.Icc (-Real.pi * Real.sqrt (n : ℝ)) (Real.pi * Real.sqrt (n : ℝ)) |
          M ≤ |s|},
        ‖charFun (μ.map (fun ω ↦ (S n ω : ℝ))) (s / Real.sqrt (n : ℝ))‖ ≤ ε) :
    SatisfiesShiftedLatticeLocalCLTWith μ S m v := by
  rw [satisfiesShiftedLatticeLocalCLTWith_iff_forall_eventually]
  refine ⟨hv, fun ε hε ↦ ?_⟩
  set g : ℝ → ℂ := fun s ↦ Complex.exp (-((v * s ^ 2 / 2 : ℝ) : ℂ))
  have hg_norm : ∀ s : ℝ, ‖g s‖ = Real.exp (-(v * s ^ 2 / 2)) := fun s ↦ by
    dsimp only [g]
    rw [show -((v * s ^ 2 / 2 : ℝ) : ℂ) = ((-(v * s ^ 2 / 2) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_exp_ofReal]
  have hpiε_pos : 0 < Real.pi * ε := mul_pos Real.pi_pos hε
  obtain ⟨M₁, _, hM₁_tail⟩ := htail (Real.pi * ε / 2) (half_pos hpiε_pos)
  have hgauss_tail := tendsto_setIntegral_tail_exp_neg_mul_sq' (half_pos hv)
  obtain ⟨M₂, hM₂⟩ := (Metric.tendsto_atTop.mp hgauss_tail) (Real.pi * ε / 4) (by positivity)
  set M : ℝ := max M₁ M₂
  have hM_gauss : ∫ s in {s : ℝ | M ≤ |s|}, Real.exp (-(v * s ^ 2 / 2)) < Real.pi * ε / 4 := by
    have hdist := hM₂ M (le_max_right _ _)
    rw [Real.dist_eq, sub_zero] at hdist
    simpa [show ∀ s : ℝ, -(v / 2 * s ^ 2) = -(v * s ^ 2 / 2) by intro s; ring] using
      (le_abs_self _).trans_lt hdist
  let ψ : ℕ → ℝ → ℂ := fun n s ↦
    Complex.exp (-Complex.I * (s / Real.sqrt (n : ℝ) : ℂ) * ((n : ℂ) * (m : ℂ))) *
      charFun (μ.map (fun ω ↦ (S n ω : ℝ))) (s / Real.sqrt (n : ℝ))
  have hψ_norm : ∀ n s, ‖ψ n s‖ = ‖charFun (μ.map (fun ω ↦ (S n ω : ℝ))) (s / Real.sqrt (n : ℝ))‖ :=
    fun n s ↦ by
      dsimp only [ψ]
      rw [norm_mul, show -Complex.I * (s / Real.sqrt (n : ℝ) : ℂ) * ((n : ℂ) * (m : ℂ)) =
          Complex.I * ((-((s / Real.sqrt (n : ℝ)) * ((n : ℝ) * m)) : ℝ) : ℂ) by
            push_cast; ring,
        norm_cexp_I_mul_real', one_mul]
  have hdct : Tendsto (fun n : ℕ ↦ ∫ s in Set.Icc (-M) M, ‖ψ n s - g s‖) atTop (𝓝 0) := by
    rw [← integral_zero ℝ ℝ (μ := volume.restrict (Set.Icc (-M) M))]
    refine tendsto_integral_of_dominated_convergence (fun _ : ℝ ↦ (2 : ℝ))
      (fun n ↦ ((((by fun_prop : Continuous fun s : ℝ ↦
        Complex.exp (-Complex.I * (s / Real.sqrt (n : ℝ) : ℂ) * ((n : ℂ) * (m : ℂ))))).mul
          (continuous_charFun.comp (continuous_id.div_const _))).sub
            (by fun_prop)).norm.aestronglyMeasurable)
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (fun n ↦ ae_of_all _ fun s ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        have hψ1 : ‖ψ n s‖ ≤ 1 := by rw [hψ_norm]; exact norm_charFun_le_one _
        have hg1 : ‖g s‖ ≤ 1 := by
          rw [hg_norm]; exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg s, hv])
        linarith [norm_sub_le (ψ n s) (g s)])
      (ae_of_all _ fun s ↦ by
        simpa [ψ, g] using ((hchar s).sub (tendsto_const_nhds (x := g s))).norm)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hdct) (Real.pi * ε / 2) (half_pos hpiε_pos)
  have hmid_small : ∀ᶠ n : ℕ in atTop, ∫ s in Set.Icc (-M) M, ‖ψ n s - g s‖ < Real.pi * ε / 2 :=
    Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ by
      have hdist := hN n hn; rw [Real.dist_eq, sub_zero] at hdist
      exact (le_abs_self _).trans_lt hdist⟩
  have hpi_sqrt_ge : ∀ᶠ n : ℕ in atTop, M ≤ Real.pi * Real.sqrt (n : ℝ) :=
    (Tendsto.const_mul_atTop Real.pi_pos
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).eventually_ge_atTop M
  filter_upwards [Filter.eventually_ge_atTop 1, hM₁_tail, hmid_small, hpi_sqrt_ge] with
    n hn htail_n hmid_n hMR_n x
  set r : ℝ := Real.sqrt (n : ℝ)
  set I : Set ℝ := Set.Icc (-Real.pi * r) (Real.pi * r)
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hbound :
      |r * μ.real {ω | S n ω = x} - (1 / Real.sqrt (2 * Real.pi * v)) *
          Real.exp (-((x : ℝ) - (n : ℝ) * m) ^ 2 / (2 * (n : ℝ) * v))| ≤
        (2 * Real.pi)⁻¹ * (∫ s in I, ‖ψ n s - g s‖) +
          (2 * Real.pi)⁻¹ * ∫ s in Iᶜ, Real.exp (-(v * s ^ 2 / 2)) := by
    simpa [ψ, g, I, r, Complex.ofReal_mul, Complex.ofReal_natCast] using
      abs_sqrt_mul_measureReal_sub_shifted_gaussian_le μ (hS n) hn ((n : ℝ) * m) hv x
  set A : Set ℝ := {s ∈ I | |s| < M}
  set B : Set ℝ := {s ∈ I | M ≤ |s|}
  have hB_meas : MeasurableSet B :=
    measurableSet_Icc.inter (measurableSet_le measurable_const continuous_abs.measurable)
  have hAB_disj : Disjoint A B := Set.disjoint_left.mpr fun s hsA hsB ↦ not_le.mpr hsA.2 hsB.2
  have hAB_union : A ∪ B = I := by
    ext s; simp only [A, B, Set.mem_union, Set.mem_ofPred_eq]
    exact ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h,
      fun h ↦ (lt_or_ge |s| M).elim (fun hlt ↦ Or.inl ⟨h, hlt⟩) (fun hge ↦ Or.inr ⟨h, hge⟩)⟩
  have hψ_cont : Continuous (fun s : ℝ ↦ ‖ψ n s‖) := by
    simp_rw [hψ_norm]; exact (continuous_charFun.comp (continuous_id.div_const r)).norm
  have hdiff_cont : Continuous (fun s : ℝ ↦ ‖ψ n s - g s‖) :=
    ((((by fun_prop : Continuous fun s : ℝ ↦
        Complex.exp (-Complex.I * (s / r : ℂ) * ((n : ℂ) * (m : ℂ))))).mul
      (continuous_charFun.comp (continuous_id.div_const r))).sub (by fun_prop)).norm
  have hdiff_intI : IntegrableOn (fun s : ℝ ↦ ‖ψ n s - g s‖) I :=
    hdiff_cont.continuousOn.integrableOn_Icc
  have hsplit_I : ∫ s in I, ‖ψ n s - g s‖ =
      (∫ s in A, ‖ψ n s - g s‖) + ∫ s in B, ‖ψ n s - g s‖ := by
    rw [← hAB_union, setIntegral_union hAB_disj hB_meas
      (hdiff_intI.mono_set (fun s hs ↦ hs.1)) (hdiff_intI.mono_set (fun s hs ↦ hs.1))]
  have hA_le : ∫ s in A, ‖ψ n s - g s‖ ≤ ∫ s in Set.Icc (-M) M, ‖ψ n s - g s‖ :=
    setIntegral_mono_set hdiff_cont.continuousOn.integrableOn_Icc
      (ae_of_all _ fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun _ (hs : _ ∈ A) ↦ abs_le.mp hs.2.le)
  have hB_tri : ∫ s in B, ‖ψ n s - g s‖ ≤
      (∫ s in B, ‖ψ n s‖) + ∫ s in B, Real.exp (-(v * s ^ 2 / 2)) := by
    have h1 : IntegrableOn (fun s : ℝ ↦ ‖ψ n s‖) B :=
      hψ_cont.continuousOn.integrableOn_Icc.mono_set fun s hs ↦ hs.1
    have h2 : IntegrableOn (fun s : ℝ ↦ Real.exp (-(v * s ^ 2 / 2))) B :=
      (integrable_exp_neg_mul_sq_div_two' hv).integrableOn
    calc ∫ s in B, ‖ψ n s - g s‖
        ≤ ∫ s in B, (‖ψ n s‖ + Real.exp (-(v * s ^ 2 / 2))) :=
          setIntegral_mono_on (hdiff_intI.mono_set fun s hs ↦ hs.1) (h1.add h2) hB_meas fun s _ ↦ by
            rw [← hg_norm s]; exact norm_sub_le (ψ n s) (g s)
      _ = (∫ s in B, ‖ψ n s‖) + ∫ s in B, Real.exp (-(v * s ^ 2 / 2)) := integral_add h1 h2
  have hB_ψ : ∫ s in B, ‖ψ n s‖ ≤ Real.pi * ε / 2 := by
    have hint_B1 : IntegrableOn (fun s : ℝ ↦ ‖ψ n s‖) {s ∈ I | M₁ ≤ |s|} :=
      hψ_cont.continuousOn.integrableOn_Icc.mono_set fun s hs ↦ hs.1
    calc ∫ s in B, ‖ψ n s‖
        ≤ ∫ s in {s ∈ I | M₁ ≤ |s|}, ‖ψ n s‖ :=
          setIntegral_mono_set hint_B1 (ae_of_all _ fun _ ↦ norm_nonneg _)
            (Eventually.of_forall fun _ (hs : _ ∈ B) ↦ ⟨hs.1, (le_max_left M₁ M₂).trans hs.2⟩)
      _ = ∫ s in {s ∈ I | M₁ ≤ |s|}, ‖charFun (μ.map (fun ω ↦ (S n ω : ℝ))) (s / r)‖ := by
          simp_rw [hψ_norm]; rfl
      _ ≤ Real.pi * ε / 2 := htail_n
  have hB_gauss : ∫ s in B, Real.exp (-(v * s ^ 2 / 2)) < Real.pi * ε / 4 :=
    (setIntegral_mono_set (integrable_exp_neg_mul_sq_div_two' hv).integrableOn
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      (Eventually.of_forall fun _ (hs : _ ∈ B) ↦ hs.2)).trans_lt hM_gauss
  have hIc_sub : Iᶜ ⊆ {s : ℝ | M ≤ |s|} := fun s hs ↦ by
    simp only [I, Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hs
    rcases hs with hlt | hgt
    · have hneg : s < 0 := by nlinarith [Real.pi_pos, hr_nonneg]
      have : Real.pi * r < |s| := by rw [abs_of_neg hneg]; linarith
      exact hMR_n.trans this.le
    · exact hMR_n.trans (hgt.le.trans (le_abs_self s))
  have hIc_gauss : ∫ s in Iᶜ, Real.exp (-(v * s ^ 2 / 2)) < Real.pi * ε / 4 :=
    (setIntegral_mono_set (integrable_exp_neg_mul_sq_div_two' hv).integrableOn
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) (Eventually.of_forall hIc_sub)).trans_lt hM_gauss
  have hsum_lt :
      (∫ s in I, ‖ψ n s - g s‖) + ∫ s in Iᶜ, Real.exp (-(v * s ^ 2 / 2)) < 2 * Real.pi * ε := by
    linarith [hsplit_I, hA_le, hmid_n, hB_tri, hB_ψ, hB_gauss, hIc_gauss, hpiε_pos]
  calc |r * μ.real {ω | S n ω = x} - (1 / Real.sqrt (2 * Real.pi * v)) *
          Real.exp (-((x : ℝ) - (n : ℝ) * m) ^ 2 / (2 * (n : ℝ) * v))|
      ≤ (2 * Real.pi)⁻¹ * ((∫ s in I, ‖ψ n s - g s‖) +
          ∫ s in Iᶜ, Real.exp (-(v * s ^ 2 / 2))) := by linarith [hbound]
    _ < (2 * Real.pi)⁻¹ * (2 * Real.pi * ε) := mul_lt_mul_of_pos_left hsum_lt (by positivity)
    _ = ε := by field_simp [Real.pi_ne_zero]

/-- Existential corollary of `satisfiesShiftedLatticeLocalCLTWith_of_charFun_and_tail`. -/
theorem satisfiesShiftedLatticeLocalCLT_of_charFun_and_tail
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ℕ → Ω → ℤ} (hS : ∀ n, Measurable (S n)) {m v : ℝ} (hv : 0 < v)
    (hchar : ∀ s : ℝ,
      Tendsto (fun n : ℕ ↦
          Complex.exp (-Complex.I * (s / Real.sqrt (n : ℝ) : ℂ) * ((n : ℂ) * (m : ℂ))) *
            charFun (μ.map (fun ω ↦ (S n ω : ℝ))) (s / Real.sqrt (n : ℝ)))
        atTop (𝓝 (Complex.exp (-((v * s ^ 2 / 2 : ℝ) : ℂ)))))
    (htail : ∀ ε > 0, ∃ M > 0, ∀ᶠ n : ℕ in atTop,
      ∫ s in {s ∈ Set.Icc (-Real.pi * Real.sqrt (n : ℝ)) (Real.pi * Real.sqrt (n : ℝ)) |
          M ≤ |s|},
        ‖charFun (μ.map (fun ω ↦ (S n ω : ℝ))) (s / Real.sqrt (n : ℝ))‖ ≤ ε) :
    SatisfiesShiftedLatticeLocalCLT μ S :=
  ⟨m, v, satisfiesShiftedLatticeLocalCLTWith_of_charFun_and_tail hS hv hchar htail⟩

/-! ### Bounded Span-1 I.I.D. Shifted Lattice Local CLT -/

private lemma charFun_step_two_atom_norm_le
    {α : Type*} [MeasurableSpace α] (ρ : Measure α) [IsProbabilityMeasure ρ]
    {ξ : α → ℤ} (hξ : Measurable ξ) {c : ℤ}
    (hc₁ : 0 < ρ.real {a | ξ a = c}) (hc₂ : 0 < ρ.real {a | ξ a = c + 1})
    {t : ℝ} (ht : |t| ≤ Real.pi) :
    let p₁ := ρ.real {a | ξ a = c}
    let p₂ := ρ.real {a | ξ a = c + 1}
    ‖charFun (ρ.map (fun a ↦ (ξ a : ℝ))) t‖ ≤
      Real.exp (-(2 * p₁ * p₂ / (Real.pi ^ 2 * (p₁ + p₂)) * t ^ 2)) := by
  intro p₁ p₂
  set A₁ : Set α := {a | ξ a = c}
  set A₂ : Set α := {a | ξ a = c + 1}
  have hA₁ : MeasurableSet A₁ := hξ (measurableSet_singleton c)
  have hA₂ : MeasurableSet A₂ := hξ (measurableSet_singleton (c + 1))
  have hA₁₂_disj : Disjoint A₁ A₂ := Set.disjoint_left.mpr fun a ha₁ ha₂ ↦ by
    simp only [A₁, A₂, Set.mem_ofPred_eq] at ha₁ ha₂; omega
  set A₁₂ : Set α := A₁ ∪ A₂
  have hA₁₂ : MeasurableSet A₁₂ := hA₁.union hA₂
  let f : α → ℂ := fun a ↦ Complex.exp (Complex.I * (t : ℂ) * (ξ a : ℂ))
  have hchar : charFun (ρ.map (fun a ↦ (ξ a : ℝ))) t = ∫ a, f a ∂ρ := by
    have hcast : Measurable (fun a : α ↦ (ξ a : ℝ)) :=
      (measurable_of_countable (fun k : ℤ ↦ (k : ℝ))).comp hξ
    rw [charFun_apply_real, integral_map hcast.aemeasurable (by fun_prop)]
    exact integral_congr_ae (ae_of_all _ fun a ↦ by
      dsimp only [Function.comp_def, f]; rw [Complex.ofReal_intCast]; congr 1; ring)
  have hf_int : Integrable f ρ := by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun a ↦ ?_)
    · have h1 : Measurable (fun a : α ↦ (ξ a : ℂ)) :=
        (measurable_of_countable (fun k : ℤ ↦ (k : ℂ))).comp hξ
      exact (Complex.continuous_exp.measurable.comp (measurable_const.mul h1)).aestronglyMeasurable
    · dsimp only [f]
      rw [show Complex.I * (t : ℂ) * (ξ a : ℂ) = Complex.I * ((t * (ξ a : ℝ) : ℝ) : ℂ) by
          push_cast; ring, norm_cexp_I_mul_real']
  have hsplit : ∫ a, f a ∂ρ = (∫ a in A₁, f a ∂ρ) + (∫ a in A₂, f a ∂ρ) + ∫ a in A₁₂ᶜ, f a ∂ρ := by
    rw [← setIntegral_union hA₁₂_disj hA₂ hf_int.integrableOn hf_int.integrableOn,
      integral_add_compl hA₁₂ hf_int]
  have hI₁ : ∫ a in A₁, f a ∂ρ = (p₁ : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (c : ℂ)) := by
    rw [setIntegral_congr_fun hA₁ (fun a ha ↦ by
        simp only [f, A₁, Set.mem_ofPred_eq] at ha ⊢; rw [ha]),
      setIntegral_const, Complex.real_smul]
  have hI₂ : ∫ a in A₂, f a ∂ρ =
      (p₂ : ℂ) * Complex.exp (Complex.I * (t : ℂ) * ((c : ℂ) + 1)) := by
    rw [setIntegral_congr_fun hA₂ (fun a ha ↦ by
        simp only [f, A₂, Set.mem_ofPred_eq] at ha ⊢; rw [ha]),
      setIntegral_const, Complex.real_smul]
    push_cast; rfl
  have hrest_norm : ‖∫ a in A₁₂ᶜ, f a ∂ρ‖ ≤ 1 - (p₁ + p₂) := by
    have hle : ‖∫ a in A₁₂ᶜ, f a ∂ρ‖ ≤ ∫ _ in A₁₂ᶜ, (1 : ℝ) ∂ρ :=
      (norm_integral_le_integral_norm _).trans_eq <|
        setIntegral_congr_fun hA₁₂.compl fun a _ ↦ by
          dsimp only [f]
          rw [show Complex.I * (t : ℂ) * (ξ a : ℂ) = Complex.I * ((t * (ξ a : ℝ) : ℝ) : ℂ) by
              push_cast; ring, norm_cexp_I_mul_real']
    have hu : ρ.real A₁₂ = p₁ + p₂ := measureReal_union hA₁₂_disj hA₂
    have hmeas_compl : ρ.real A₁₂ᶜ = 1 - (p₁ + p₂) := by
      have huniv : ρ.real A₁₂ + ρ.real A₁₂ᶜ = ρ.real Set.univ := by
        rw [measureReal_def, measureReal_def, measureReal_def,
          ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
          measure_add_measure_compl hA₁₂]
      linarith [probReal_univ (μ := ρ), huniv, hu]
    simpa [setIntegral_const, smul_eq_mul, mul_one, hmeas_compl] using hle
  have hsum₁₂_norm :
      ‖(p₁ : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (c : ℂ)) +
          (p₂ : ℂ) * Complex.exp (Complex.I * (t : ℂ) * ((c : ℂ) + 1))‖ ≤
        (p₁ + p₂) - (p₁ * p₂ / (p₁ + p₂)) * (1 - Real.cos t) := by
    have hfac :
        (p₁ : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (c : ℂ)) +
          (p₂ : ℂ) * Complex.exp (Complex.I * (t : ℂ) * ((c : ℂ) + 1)) =
        Complex.exp (Complex.I * (t : ℂ) * (c : ℂ)) *
          ((p₁ : ℂ) + (p₂ : ℂ) * Complex.exp (Complex.I * (t : ℂ))) := by
      rw [show Complex.I * (t : ℂ) * ((c : ℂ) + 1) =
          Complex.I * (t : ℂ) * (c : ℂ) + Complex.I * (t : ℂ) by ring, Complex.exp_add]
      ring
    rw [hfac, norm_mul, show Complex.I * (t : ℂ) * (c : ℂ) =
        Complex.I * ((t * (c : ℝ) : ℝ) : ℂ) by push_cast; ring, norm_cexp_I_mul_real', one_mul]
    set z : ℂ := (p₁ : ℂ) + (p₂ : ℂ) * Complex.exp (Complex.I * (t : ℂ))
    have hz_sq : ‖z‖ ^ 2 = (p₁ + p₂) ^ 2 - 2 * p₁ * p₂ * (1 - Real.cos t) := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hz_re : z.re = p₁ + p₂ * Real.cos t := by
        simp [z, mul_comm Complex.I (t : ℂ), Complex.exp_ofReal_mul_I_re]
      have hz_im : z.im = p₂ * Real.sin t := by
        simp [z, mul_comm Complex.I (t : ℂ), Complex.exp_ofReal_mul_I_im]
      rw [hz_re, hz_im]
      linear_combination p₂ ^ 2 * Real.cos_sq_add_sin_sq t
    have hu_pos : 0 < p₁ + p₂ := add_pos hc₁ hc₂
    have hlin_nonneg : 0 ≤ (p₁ + p₂) - (p₁ * p₂ / (p₁ + p₂)) * (1 - Real.cos t) := by
      have hcos_le : 1 - Real.cos t ≤ 2 := by linarith [Real.neg_one_le_cos t]
      have h4 : 4 * p₁ * p₂ ≤ (p₁ + p₂) ^ 2 := by nlinarith [sq_nonneg (p₁ - p₂)]
      have hfrac : (p₁ * p₂ / (p₁ + p₂)) * (1 - Real.cos t) ≤ (p₁ + p₂) / 2 := by
        calc (p₁ * p₂ / (p₁ + p₂)) * (1 - Real.cos t) ≤ (p₁ * p₂ / (p₁ + p₂)) * 2 := by gcongr
          _ = (4 * p₁ * p₂) / (2 * (p₁ + p₂)) := by field_simp [hu_pos.ne']; ring
          _ ≤ (p₁ + p₂) ^ 2 / (2 * (p₁ + p₂)) := by gcongr
          _ = (p₁ + p₂) / 2 := by field_simp [hu_pos.ne']
      linarith
    have hsq_le : ‖z‖ ^ 2 ≤ ((p₁ + p₂) - (p₁ * p₂ / (p₁ + p₂)) * (1 - Real.cos t)) ^ 2 := by
      rw [hz_sq]
      have hdiff : ((p₁ + p₂) - (p₁ * p₂ / (p₁ + p₂)) * (1 - Real.cos t)) ^ 2 -
          ((p₁ + p₂) ^ 2 - 2 * p₁ * p₂ * (1 - Real.cos t)) =
          ((p₁ * p₂ / (p₁ + p₂)) * (1 - Real.cos t)) ^ 2 := by
        field_simp [hu_pos.ne']; ring
      nlinarith [sq_nonneg ((p₁ * p₂ / (p₁ + p₂)) * (1 - Real.cos t)), hdiff]
    exact (abs_le_of_sq_le_sq' hsq_le hlin_nonneg).2
  have hcomb :
      ‖charFun (ρ.map (fun a ↦ (ξ a : ℝ))) t‖ ≤
        1 - (2 * p₁ * p₂ / (Real.pi ^ 2 * (p₁ + p₂))) * t ^ 2 := by
    calc ‖charFun (ρ.map (fun a ↦ (ξ a : ℝ))) t‖
        = ‖(∫ a in A₁, f a ∂ρ) + (∫ a in A₂, f a ∂ρ) + ∫ a in A₁₂ᶜ, f a ∂ρ‖ := by
          rw [hchar, hsplit]
      _ ≤ ‖(∫ a in A₁, f a ∂ρ) + ∫ a in A₂, f a ∂ρ‖ + ‖∫ a in A₁₂ᶜ, f a ∂ρ‖ := norm_add_le _ _
      _ ≤ ((p₁ + p₂) - (p₁ * p₂ / (p₁ + p₂)) * (1 - Real.cos t)) + (1 - (p₁ + p₂)) := by
          rw [hI₁, hI₂]; exact add_le_add hsum₁₂_norm hrest_norm
      _ = 1 - (p₁ * p₂ / (p₁ + p₂)) * (1 - Real.cos t) := by ring
      _ ≤ 1 - (p₁ * p₂ / (p₁ + p₂)) * (2 / Real.pi ^ 2 * t ^ 2) := by
          have hp_pos : 0 < p₁ * p₂ / (p₁ + p₂) := by positivity
          nlinarith [Real.cos_le_one_sub_mul_cos_sq ht]
      _ = 1 - (2 * p₁ * p₂ / (Real.pi ^ 2 * (p₁ + p₂))) * t ^ 2 := by field_simp
  exact hcomb.trans (by
    simpa [sub_eq_add_neg, add_comm] using
      Real.add_one_le_exp (-(2 * p₁ * p₂ / (Real.pi ^ 2 * (p₁ + p₂)) * t ^ 2)))

/-- Quantitative shifted lattice local central limit theorem for bounded i.i.d. integer-valued
sums on `Measure.infinitePi (fun _ : ℕ ↦ ρ)` admitting two consecutive positive-probability atoms
`c` and `c + 1`. -/
theorem satisfiesShiftedLatticeLocalCLTWith_infinitePi_of_bounded
    {α : Type*} [MeasurableSpace α] (ρ : Measure α) [IsProbabilityMeasure ρ]
    {ξ : α → ℤ} (hξ : Measurable ξ) (hR : ∃ R : ℕ, ∀ a, |ξ a| ≤ (R : ℤ))
    (hc : ∃ c : ℤ, 0 < ρ.real {a | ξ a = c} ∧ 0 < ρ.real {a | ξ a = c + 1})
    {m v : ℝ} (hm : m = ∫ a, (ξ a : ℝ) ∂ρ) (hv : v = ∫ a, ((ξ a : ℝ) - m) ^ 2 ∂ρ) :
    SatisfiesShiftedLatticeLocalCLTWith (Measure.infinitePi fun _ : ℕ ↦ ρ)
      (fun n ω ↦ ∑ k ∈ Finset.range n, ξ (ω k)) m v := by
  obtain ⟨R, hR⟩ := hR
  obtain ⟨c, hc₁, hc₂⟩ := hc
  let μ : Measure (ℕ → α) := Measure.infinitePi fun _ : ℕ ↦ ρ
  let S : ℕ → (ℕ → α) → ℤ := fun n ω ↦ ∑ k ∈ Finset.range n, ξ (ω k)
  have hξR : ∀ a : α, |(ξ a : ℝ)| ≤ (R : ℝ) := fun a ↦ by exact_mod_cast hR a
  have hξ_meas : Measurable (fun a : α ↦ (ξ a : ℝ)) :=
    (measurable_of_countable (fun k : ℤ ↦ (k : ℝ))).comp hξ
  have hξ_int : Integrable (fun a : α ↦ (ξ a : ℝ)) ρ :=
    Integrable.of_bound hξ_meas.aestronglyMeasurable (R : ℝ) (ae_of_all _ hξR)
  let Z : α → ℝ := fun a ↦ (ξ a : ℝ) - m
  have hZ_meas : Measurable Z := hξ_meas.sub measurable_const
  let B : ℝ := (R : ℝ) + |m|
  have hZ_bdd : ∀ a : α, |Z a| ≤ B := fun a ↦ (abs_sub _ _).trans (add_le_add (hξR a) le_rfl)
  have hZ_int : Integrable Z ρ := hξ_int.sub (integrable_const m)
  have hZ_sq_int : Integrable (fun a ↦ Z a ^ 2) ρ :=
    Integrable.of_bound (hZ_meas.pow_const 2).aestronglyMeasurable (B ^ 2)
      (ae_of_all _ fun a ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hZ_bdd a) 2)
  have hZ_cube_int : Integrable (fun a ↦ |Z a| ^ 3) ρ :=
    Integrable.of_bound ((continuous_abs.measurable.comp hZ_meas).pow_const 3).aestronglyMeasurable
      (B ^ 3) (ae_of_all _ fun a ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) 3)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hZ_bdd a) 3)
  have hv_pos : 0 < v := by
    refine lt_of_le_of_ne (by rw [hv]; exact integral_nonneg fun _ ↦ sq_nonneg _) (fun hv0 ↦ ?_)
    have hae : ∀ᵐ a ∂ρ, Z a ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hZ_sq_int).mp
        (by rw [← hv, ← hv0])
    have hae' : ∀ᵐ a ∂ρ, (ξ a : ℝ) = m :=
      hae.mono fun a ha ↦ by have h0 := sq_eq_zero_iff.mp ha; dsimp only [Z] at h0; linarith
    have ha_eq : ∀ k : ℤ, 0 < ρ.real {a | ξ a = k} → (k : ℝ) = m := fun k hk ↦ by
      by_contra hkne
      have hle := measure_mono (μ := ρ) (show {a | ξ a = k} ⊆ {a | (ξ a : ℝ) ≠ m} from
        fun a ha hkm ↦ hkne (by simp only [Set.mem_ofPred_eq] at ha; rw [← ha, hkm]))
      rw [ae_iff.mp hae'] at hle
      have hpos : 0 < ρ {a | ξ a = k} :=
        (ENNReal.toReal_pos_iff.mp (by simpa [measureReal_def] using hk)).1
      exact not_le.mpr hpos hle
    have h2 : ((c + 1 : ℤ) : ℝ) = m := ha_eq (c + 1) hc₂
    push_cast at h2
    linarith [ha_eq c hc₁, h2]
  have hS_meas : ∀ n, Measurable (S n) :=
    fun n ↦ Finset.measurable_sum _ fun k _ ↦ hξ.comp (measurable_pi_apply k)
  have hchar_eq : ∀ n : ℕ, ∀ t : ℝ,
      charFun (μ.map (fun ω ↦ (S n ω : ℝ))) t = (charFun (ρ.map (fun a ↦ (ξ a : ℝ))) t) ^ n := by
    intro n t
    let X : ℕ → (ℕ → α) → ℝ := fun k ω ↦ (ξ (ω k) : ℝ)
    have hX_meas : ∀ k : ℕ, Measurable (X k) := fun k ↦ hξ_meas.comp (measurable_pi_apply k)
    have hindep : iIndepFun X μ :=
      iIndepFun_infinitePi (P := fun _ : ℕ ↦ ρ) (X := fun _ a ↦ (ξ a : ℝ)) (fun _ ↦ hξ_meas)
    rw [show (fun ω : ℕ → α ↦ (S n ω : ℝ)) = fun ω ↦ ∑ k ∈ Finset.range n, X k ω by
        ext ω; simp [S, X]]
    have hprod := congrFun
      ((hindep.restrict (Finset.range n)).charFun_map_fun_finsetSum_eq_prod
        (fun k _ ↦ (hX_meas k).aemeasurable)) t
    rw [hprod, Finset.prod_apply, Finset.prod_congr rfl (fun k _ ↦ by
        rw [show X k = (fun a : α ↦ (ξ a : ℝ)) ∘ (fun ω : ℕ → α ↦ ω k) from rfl,
          ← Measure.map_map hξ_meas (measurable_pi_apply k), Measure.infinitePi_map_eval]),
      Finset.prod_const, Finset.card_range]
  refine satisfiesShiftedLatticeLocalCLTWith_of_charFun_and_tail hS_meas hv_pos ?_ ?_
  · intro s
    let φ₀ : ℝ → ℂ := fun t ↦
      Complex.exp (-Complex.I * (t : ℂ) * (m : ℂ)) * charFun (ρ.map (fun a ↦ (ξ a : ℝ))) t
    have hφ₀_repr : ∀ t : ℝ, φ₀ t = ∫ a, Complex.exp (Complex.I * ((t * Z a : ℝ) : ℂ)) ∂ρ := by
      intro t
      dsimp only [φ₀]
      rw [charFun_apply_real, integral_map hξ_meas.aemeasurable (by fun_prop), ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun a ↦ by
        dsimp only [Function.comp_def, Z]; rw [← Complex.exp_add]; congr 1; push_cast; ring)
    have hZ_mean : ∫ a, Z a ∂ρ = 0 := by
      simpa [Z, ← hm] using integral_sub hξ_int (integrable_const m)
    have hφ₀_taylor : ∀ t : ℝ,
        ‖φ₀ t - (1 - ((v * t ^ 2 / 2 : ℝ) : ℂ))‖ ≤ |t| ^ 3 / 6 * B ^ 3 := by
      intro t
      have hf_int : Integrable (fun a : α ↦ Complex.exp (Complex.I * ((t * Z a : ℝ) : ℂ))) ρ := by
        have hm1 : Measurable (fun a : α ↦ Complex.exp (Complex.I * ((t * Z a : ℝ) : ℂ))) :=
          Complex.continuous_exp.measurable.comp (measurable_const.mul
            (Complex.continuous_ofReal.measurable.comp (measurable_const.mul hZ_meas)))
        exact Integrable.of_bound hm1.aestronglyMeasurable 1
          (ae_of_all _ fun a ↦ by rw [norm_cexp_I_mul_real'])
      have h1_int : Integrable (fun _ : α ↦ (1 : ℂ)) ρ := integrable_const 1
      have h2_int : Integrable (fun a : α ↦ Complex.I * ((t * Z a : ℝ) : ℂ)) ρ :=
        ((Complex.ofRealCLM.integrable_comp (hZ_int.const_mul t)).const_mul Complex.I).congr
          (ae_of_all _ fun a ↦ by simp)
      have h3_int : Integrable (fun a : α ↦ ((t * Z a : ℝ) : ℂ) ^ 2 / 2) ρ :=
        (Complex.ofRealCLM.integrable_comp (hZ_sq_int.const_mul (t ^ 2 / 2))).congr
          (ae_of_all _ fun a ↦ by
            dsimp only [Function.comp_def, Complex.ofRealCLM_apply]; push_cast; ring)
      have hpoly_eq : ∫ a : α,
          ((1 : ℂ) + Complex.I * ((t * Z a : ℝ) : ℂ) - ((t * Z a : ℝ) : ℂ) ^ 2 / 2) ∂ρ =
          1 - ((v * t ^ 2 / 2 : ℝ) : ℂ) := by
        have hadd := integral_add h1_int h2_int
        have hsub := integral_sub (h1_int.add h2_int) h3_int
        change ∫ a : α, ((1 : ℂ) + Complex.I * ((t * Z a : ℝ) : ℂ)) -
            ((t * Z a : ℝ) : ℂ) ^ 2 / 2 ∂ρ =
            (∫ a : α, (1 : ℂ) + Complex.I * ((t * Z a : ℝ) : ℂ) ∂ρ) -
              ∫ a : α, ((t * Z a : ℝ) : ℂ) ^ 2 / 2 ∂ρ at hsub
        change ∫ a : α, (1 : ℂ) + Complex.I * ((t * Z a : ℝ) : ℂ) ∂ρ =
            (∫ _ : α, (1 : ℂ) ∂ρ) + ∫ a : α, Complex.I * ((t * Z a : ℝ) : ℂ) ∂ρ at hadd
        have hi2 : ∫ a : α, Complex.I * ((t * Z a : ℝ) : ℂ) ∂ρ = 0 := by
          rw [show (fun a : α ↦ Complex.I * ((t * Z a : ℝ) : ℂ)) =
              fun a ↦ (Complex.I * (t : ℂ)) * (Z a : ℂ) by ext a; push_cast; ring,
            integral_const_mul, integral_complex_ofReal, hZ_mean, Complex.ofReal_zero, mul_zero]
        have hi3 : ∫ a : α, ((t * Z a : ℝ) : ℂ) ^ 2 / 2 ∂ρ = ((v * t ^ 2 / 2 : ℝ) : ℂ) := by
          rw [show (fun a : α ↦ ((t * Z a : ℝ) : ℂ) ^ 2 / 2) =
              fun a ↦ ((t ^ 2 / 2 : ℝ) : ℂ) * ((Z a ^ 2 : ℝ) : ℂ) by ext a; push_cast; ring,
            integral_const_mul, integral_complex_ofReal, ← hv]; push_cast; ring
        rw [hsub, hadd, integral_const, probReal_univ, one_smul, hi2, hi3, add_zero]
      have hsub_int :
          (∫ a : α, Complex.exp (Complex.I * ((t * Z a : ℝ) : ℂ)) ∂ρ) -
            ∫ a : α, ((1 : ℂ) + Complex.I * ((t * Z a : ℝ) : ℂ) -
              ((t * Z a : ℝ) : ℂ) ^ 2 / 2) ∂ρ =
          ∫ a : α, (Complex.exp (Complex.I * ((t * Z a : ℝ) : ℂ)) -
              ((1 : ℂ) + Complex.I * ((t * Z a : ℝ) : ℂ) - ((t * Z a : ℝ) : ℂ) ^ 2 / 2)) ∂ρ :=
        (integral_sub hf_int ((h1_int.add h2_int).sub h3_int)).symm
      rw [hφ₀_repr t, ← hpoly_eq, hsub_int]
      calc ‖∫ a : α, (Complex.exp (Complex.I * ((t * Z a : ℝ) : ℂ)) -
              ((1 : ℂ) + Complex.I * ((t * Z a : ℝ) : ℂ) - ((t * Z a : ℝ) : ℂ) ^ 2 / 2)) ∂ρ‖
          ≤ ∫ a : α, ‖Complex.exp (Complex.I * ((t * Z a : ℝ) : ℂ)) -
              ((1 : ℂ) + Complex.I * ((t * Z a : ℝ) : ℂ) - ((t * Z a : ℝ) : ℂ) ^ 2 / 2)‖ ∂ρ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ a : α, |t| ^ 3 / 6 * |Z a| ^ 3 ∂ρ :=
            integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
              (hZ_cube_int.const_mul (|t| ^ 3 / 6)) (ae_of_all _ fun a ↦
                (norm_cexp_I_mul_sub_quadratic_le (t * Z a)).trans_eq
                  (by rw [abs_mul, mul_pow]; ring))
        _ ≤ |t| ^ 3 / 6 * ∫ _ : α, B ^ 3 ∂ρ := by
            rw [integral_const_mul]
            exact mul_le_mul_of_nonneg_left
              (integral_mono hZ_cube_int (integrable_const _) fun a ↦
                pow_le_pow_left₀ (abs_nonneg _) (hZ_bdd a) 3) (by positivity)
        _ = |t| ^ 3 / 6 * B ^ 3 := by simp
    have hmul_lim :
        Tendsto (fun n : ℕ ↦ (n : ℂ) * (φ₀ (s / Real.sqrt (n : ℝ)) - 1))
          atTop (𝓝 (-((v * s ^ 2 / 2 : ℝ) : ℂ))) := by
      have hrem : Tendsto (fun n : ℕ ↦ (n : ℂ) * (φ₀ (s / Real.sqrt (n : ℝ)) -
            (1 - ((v * (s / Real.sqrt (n : ℝ)) ^ 2 / 2 : ℝ) : ℂ)))) atTop (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
          (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
          ((tendsto_const_nhds (x := |s| ^ 3 / 6 * B ^ 3)).div_atTop
            (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)))
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hr_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
        calc ‖(n : ℂ) * (φ₀ (s / Real.sqrt (n : ℝ)) -
                (1 - ((v * (s / Real.sqrt (n : ℝ)) ^ 2 / 2 : ℝ) : ℂ)))‖
            = (n : ℝ) * ‖φ₀ (s / Real.sqrt (n : ℝ)) -
                (1 - ((v * (s / Real.sqrt (n : ℝ)) ^ 2 / 2 : ℝ) : ℂ))‖ := by
              rw [norm_mul, Complex.norm_natCast]
          _ ≤ (n : ℝ) * (|s / Real.sqrt (n : ℝ)| ^ 3 / 6 * B ^ 3) :=
              mul_le_mul_of_nonneg_left (hφ₀_taylor _) hn_pos.le
          _ = (|s| ^ 3 / 6 * B ^ 3) / Real.sqrt (n : ℝ) := by
              rw [abs_div, abs_of_pos hr_pos, div_pow, show Real.sqrt (n : ℝ) ^ 3 =
                  Real.sqrt (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) by ring, Real.sq_sqrt hn_pos.le]
              field_simp [hn_pos.ne', hr_pos.ne']
      have hmain : Tendsto (fun n : ℕ ↦
          (n : ℂ) * (-((v * (s / Real.sqrt (n : ℝ)) ^ 2 / 2 : ℝ) : ℂ)))
          atTop (𝓝 (-((v * s ^ 2 / 2 : ℝ) : ℂ))) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hrew : (v * (s / Real.sqrt (n : ℝ)) ^ 2 / 2 : ℝ) = (v * s ^ 2 / 2) / (n : ℝ) := by
          rw [div_pow, Real.sq_sqrt hn_pos.le]; field_simp [hn_pos.ne']
        rw [hrew]; push_cast; field_simp [hn_c]
      have hsum := hrem.add hmain
      rw [zero_add] at hsum
      refine hsum.congr fun n ↦ ?_
      push_cast; ring
    refine (tendsto_pow_exp_of_tendsto_mul_sub_one' hmul_lim).congr fun n ↦ ?_
    rw [hchar_eq n (s / Real.sqrt (n : ℝ)), mul_pow, ← Complex.exp_natCast_mul]
    congr 2; push_cast; ring
  · intro ε hε
    let p₁ := ρ.real {a | ξ a = c}
    let p₂ := ρ.real {a | ξ a = c + 1}
    let c₀ : ℝ := 2 * p₁ * p₂ / (Real.pi ^ 2 * (p₁ + p₂))
    have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
    obtain ⟨M₀, hM₀⟩ :=
      (Metric.tendsto_atTop.mp (tendsto_setIntegral_tail_exp_neg_mul_sq' hc₀_pos)) ε hε
    set M : ℝ := max M₀ 1
    refine ⟨M, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hr_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hM_bound : ∫ s in {s : ℝ | M ≤ |s|}, Real.exp (-(c₀ * s ^ 2)) ≤ ε := by
      have hdist := hM₀ M (le_max_left _ _); rw [Real.dist_eq, sub_zero] at hdist
      exact ((le_abs_self _).trans_lt hdist).le
    set Bset : Set ℝ :=
      {s ∈ Set.Icc (-Real.pi * Real.sqrt (n : ℝ)) (Real.pi * Real.sqrt (n : ℝ)) | M ≤ |s|}
    have hB_meas : MeasurableSet Bset :=
      measurableSet_Icc.inter (measurableSet_le measurable_const continuous_abs.measurable)
    have hB_int_lhs : IntegrableOn
        (fun s : ℝ ↦ ‖charFun (μ.map (fun ω ↦ (S n ω : ℝ))) (s / Real.sqrt (n : ℝ))‖) Bset :=
      (continuous_charFun.comp
        (continuous_id.div_const _)).norm.continuousOn.integrableOn_Icc.mono_set fun s hs ↦ hs.1
    have hB_int_rhs : IntegrableOn (fun s : ℝ ↦ Real.exp (-(c₀ * s ^ 2))) Bset :=
      ((integrable_exp_neg_mul_sq hc₀_pos).congr (ae_of_all _ fun s ↦ by ring_nf)).integrableOn
    have hpt : ∀ s ∈ Bset,
        ‖charFun (μ.map (fun ω ↦ (S n ω : ℝ))) (s / Real.sqrt (n : ℝ))‖ ≤
          Real.exp (-(c₀ * s ^ 2)) := fun s hs ↦ by
      have hts : |s / Real.sqrt (n : ℝ)| ≤ Real.pi := by
        rw [abs_div, abs_of_pos hr_pos, div_le_iff₀ hr_pos]
        exact abs_le.mpr ⟨by linarith [hs.1.1], hs.1.2⟩
      rw [hchar_eq n (s / Real.sqrt (n : ℝ)), norm_pow]
      calc ‖charFun (ρ.map (fun a ↦ (ξ a : ℝ))) (s / Real.sqrt (n : ℝ))‖ ^ n
          ≤ (Real.exp (-(c₀ * (s / Real.sqrt (n : ℝ)) ^ 2))) ^ n :=
            pow_le_pow_left₀ (norm_nonneg _) (charFun_step_two_atom_norm_le ρ hξ hc₁ hc₂ hts) n
        _ = Real.exp (-(c₀ * s ^ 2)) := by
            rw [← exp_natCast_mul]; congr 1
            rw [div_pow, Real.sq_sqrt hn_pos.le]; field_simp [hn_pos.ne']
    exact ((setIntegral_mono_on hB_int_lhs hB_int_rhs hB_meas hpt).trans
      (setIntegral_mono_set
        ((integrable_exp_neg_mul_sq hc₀_pos).congr (ae_of_all _ fun s ↦ by ring_nf)).integrableOn
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
        (Eventually.of_forall fun _ (hs : _ ∈ Bset) ↦ hs.2))).trans hM_bound

/-! ### Discrete Uniform Sum Local Asymptotics -/

private lemma sum_range_id_real (n : ℕ) :
    2 * ∑ k ∈ Finset.range n, (k : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

private lemma sum_range_sq_real (n : ℕ) :
    6 * ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 = (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

private lemma uniformFin_isProbabilityMeasure {n : ℕ} (hn : 1 ≤ n) :
    IsProbabilityMeasure (((n : ℝ≥0∞)⁻¹ • Measure.count) : Measure (Fin n)) := by
  constructor
  have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [Measure.count_univ, ENNReal.inv_mul_cancel hn0 (ENNReal.natCast_ne_top n)]

private lemma uniformFin_mean {n : ℕ} (hn : 1 ≤ n) :
    let ρ : Measure (Fin n) := (n : ℝ≥0∞)⁻¹ • Measure.count
    ((n : ℝ) - 1) / 2 = ∫ a : Fin n, ((a : ℤ) : ℝ) ∂ρ := by
  intro ρ
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum1 : ∑ k ∈ Finset.range n, (k : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    linarith [sum_range_id_real n]
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, integral_count,
    smul_eq_mul]
  have hfin : ∑ a : Fin n, ((a : ℤ) : ℝ) = ∑ k ∈ Finset.range n, (k : ℝ) := by
    simp_rw [Int.cast_natCast]; exact Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (k : ℝ)) n
  rw [hfin, hsum1]; field_simp [hn0]

private lemma uniformFin_variance {n : ℕ} (hn : 1 ≤ n) :
    let ρ : Measure (Fin n) := (n : ℝ≥0∞)⁻¹ • Measure.count
    ((n : ℝ) ^ 2 - 1) / 12 = ∫ a : Fin n, (((a : ℤ) : ℝ) - ((n : ℝ) - 1) / 2) ^ 2 ∂ρ := by
  intro ρ
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum1 : ∑ k ∈ Finset.range n, (k : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    linarith [sum_range_id_real n]
  have hsum2 : ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 =
      (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) / 6 := by
    linarith [sum_range_sq_real n]
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, integral_count,
    smul_eq_mul]
  have hfin : ∑ a : Fin n, (((a : ℤ) : ℝ) - ((n : ℝ) - 1) / 2) ^ 2 =
      ∑ k ∈ Finset.range n, ((k : ℝ) - ((n : ℝ) - 1) / 2) ^ 2 := by
    simp_rw [Int.cast_natCast]
    exact Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ((k : ℝ) - ((n : ℝ) - 1) / 2) ^ 2) n
  have hexp : ∑ k ∈ Finset.range n, ((k : ℝ) - ((n : ℝ) - 1) / 2) ^ 2 =
      (∑ k ∈ Finset.range n, (k : ℝ) ^ 2) -
        ∑ k ∈ Finset.range n, 2 * (((n : ℝ) - 1) / 2) * (k : ℝ) +
        ∑ _k ∈ Finset.range n, (((n : ℝ) - 1) / 2) ^ 2 := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hfin, hexp, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    hsum1, hsum2]
  field_simp [hn0]; ring

/-- Shifted lattice local central limit theorem for i.i.d. discrete uniform sums on `Fin n`
(`2 ≤ n`), with mean `(n - 1) / 2` and variance `(n^2 - 1) / 12`. -/
theorem satisfiesShiftedLatticeLocalCLTWith_uniform_fin {n : ℕ} (hn : 2 ≤ n) :
    let ρ : Measure (Fin n) := (n : ℝ≥0∞)⁻¹ • Measure.count
    SatisfiesShiftedLatticeLocalCLTWith (Measure.infinitePi fun _ : ℕ ↦ ρ)
      (fun D ω ↦ ∑ k ∈ Finset.range D, (ω k : ℤ))
      (((n : ℝ) - 1) / 2) (((n : ℝ) ^ 2 - 1) / 12) := by
  intro ρ
  have : IsProbabilityMeasure ρ := uniformFin_isProbabilityMeasure (by omega)
  have hξ : Measurable (fun a : Fin n ↦ (a : ℤ)) := fun _ _ ↦ trivial
  have hc0 : 0 < ρ.real {a : Fin n | (a : ℤ) = 0} := by
    rw [show {a : Fin n | (a : ℤ) = 0} = {(⟨0, by omega⟩ : Fin n)} by ext a; simp [Fin.ext_iff],
      measureReal_def, smul_apply, Measure.count_singleton, smul_eq_mul, mul_one,
      ENNReal.toReal_inv, ENNReal.toReal_natCast]
    positivity
  have hc1 : 0 < ρ.real {a : Fin n | (a : ℤ) = (0 : ℤ) + 1} := by
    rw [show {a : Fin n | (a : ℤ) = (0 : ℤ) + 1} = {(⟨1, by omega⟩ : Fin n)} by
        ext a; simp [Fin.ext_iff],
      measureReal_def, smul_apply, Measure.count_singleton, smul_eq_mul, mul_one,
      ENNReal.toReal_inv, ENNReal.toReal_natCast]
    positivity
  exact satisfiesShiftedLatticeLocalCLTWith_infinitePi_of_bounded ρ hξ
    ⟨n, fun a ↦ by exact_mod_cast a.isLt.le⟩ ⟨0, hc0, hc1⟩
    (uniformFin_mean (by omega)) (uniformFin_variance (by omega))

private lemma floor_mul_sub_one_div_two {n D : ℕ} (hn : 1 ≤ n) :
    ⌊(D : ℝ) * (((n : ℝ) - 1) / 2)⌋ = ((((n - 1) * D) / 2 : ℕ) : ℤ) := by
  set k : ℕ := (n - 1) * D
  rw [show (D : ℝ) * (((n : ℝ) - 1) / 2) = (k : ℝ) / 2 by
      simp only [k, Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one]; ring,
    Int.floor_eq_iff, Int.cast_natCast]
  rcases Nat.even_or_odd k with ⟨q, hq⟩ | ⟨q, hq⟩
  · have hq1 : k / 2 = q := by omega
    have hkr : (k : ℝ) = 2 * (q : ℝ) := by exact_mod_cast (by omega : k = 2 * q)
    rw [hq1, hkr]; constructor <;> linarith
  · have hq1 : k / 2 = q := by omega
    have hkr : (k : ℝ) = 2 * (q : ℝ) + 1 := by exact_mod_cast (by omega : k = 2 * q + 1)
    rw [hq1, hkr]; constructor <;> linarith

private lemma infinitePi_uniformFin_sum_probReal {n D : ℕ} (hn : 1 ≤ n) (y : ℕ) :
    let ρ : Measure (Fin n) := (n : ℝ≥0∞)⁻¹ • Measure.count
    (Measure.infinitePi fun _ : ℕ ↦ ρ).real
        {ω : ℕ → Fin n | ∑ k ∈ Finset.range D, (ω k : ℤ) = (y : ℤ)} =
      ((Finset.univ.filter fun x : Fin D → Fin n ↦ ∑ i, (x i : ℕ) = y).card : ℝ) /
        (n : ℝ) ^ D := by
  intro ρ
  have : IsProbabilityMeasure ρ := uniformFin_isProbabilityMeasure hn
  let μ : Measure (ℕ → Fin n) := Measure.infinitePi fun _ : ℕ ↦ ρ
  let proj : (ℕ → Fin n) → (Fin D → Fin n) := fun ω i ↦ ω i.val
  let F : Finset (Fin D → Fin n) := Finset.univ.filter fun x ↦ ∑ i, (x i : ℕ) = y
  have hpre : {ω : ℕ → Fin n | ∑ k ∈ Finset.range D, (ω k : ℤ) = (y : ℤ)} =
      proj ⁻¹' (F : Set (Fin D → Fin n)) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Finset.mem_coe, F, Finset.mem_filter,
      Finset.mem_univ, true_and, proj]
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ (ω k : ℤ)),
      ← Nat.cast_sum (Finset.univ : Finset (Fin D)) (fun i ↦ (ω i.val : ℕ)), Nat.cast_inj]
  have hmap : μ.map proj = Measure.infinitePi (fun _ : Fin D ↦ ρ) :=
    Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective
  have hmeas_eq : μ {ω : ℕ → Fin n | ∑ k ∈ Finset.range D, (ω k : ℤ) = (y : ℤ)} =
      (F.card : ℝ≥0∞) * ((n : ℝ≥0∞) ^ D)⁻¹ := by
    rw [hpre, ← Measure.map_apply (by fun_prop) (Finset.measurableSet F), hmap,
      show (F : Set (Fin D → Fin n)) = ⋃ x ∈ F, ({x} : Set (Fin D → Fin n)) by ext x; simp,
      measure_biUnion_finset (fun x _ z _ hxz ↦ Set.disjoint_singleton.mpr hxz)
        (fun _ _ ↦ measurableSet_singleton _)]
    have hsing : ∀ x : Fin D → Fin n,
        Measure.infinitePi (fun _ : Fin D ↦ ρ) {x} = ((n : ℝ≥0∞) ^ D)⁻¹ := fun x ↦ by
      rw [Measure.infinitePi_singleton_of_fintype]
      simp [ρ, Finset.prod_const, Fintype.card_fin, ENNReal.inv_pow]
    simp_rw [hsing, Finset.sum_const, nsmul_eq_mul]
  rw [measureReal_def, hmeas_eq, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
    ENNReal.toReal_pow, ENNReal.toReal_natCast, div_eq_mul_inv]

/-- Central-fiber local asymptotic for discrete uniform sums on `Fin D → Fin n` (`2 ≤ n`):
`√D · |{x : Fin D → Fin n | ∑ i, x i = ⌊(n - 1) D / 2⌋}| / n^D → (π (n^2 - 1) / 6)^(-1/2)`. -/
theorem tendsto_sqrt_mul_card_filter_sum_fin_eq {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fun D : ℕ ↦
        Real.sqrt (D : ℝ) *
          (((Finset.univ.filter fun x : Fin D → Fin n ↦
              ∑ i, (x i : ℕ) = ((n - 1) * D) / 2).card : ℝ) / (n : ℝ) ^ D))
      atTop (𝓝 (1 / Real.sqrt (Real.pi * ((n : ℝ) ^ 2 - 1) / 6))) := by
  have : IsProbabilityMeasure (((n : ℝ≥0∞)⁻¹ • Measure.count) : Measure (Fin n)) :=
    uniformFin_isProbabilityMeasure (by omega)
  have hclt :=
    (satisfiesShiftedLatticeLocalCLTWith_uniform_fin hn).tendsto_sqrt_mul_measureReal_floor
  rw [show 2 * Real.pi * (((n : ℝ) ^ 2 - 1) / 12) = Real.pi * ((n : ℝ) ^ 2 - 1) / 6 by ring] at hclt
  refine hclt.congr fun D ↦ ?_
  rw [floor_mul_sub_one_div_two (by omega), infinitePi_uniformFin_sum_probReal (by omega)]

/-- Normalized central-fiber asymptotic for discrete uniform sums on `Fin D → Fin n` (`2 ≤ n`):
`√(π (n^2 - 1) D / 6) · |{x : Fin D → Fin n | ∑ i, x i = ⌊(n - 1) D / 2⌋}| / n^D → 1`. -/
theorem tendsto_sqrt_pi_mul_card_filter_sum_fin_eq {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fun D : ℕ ↦
        Real.sqrt (Real.pi * ((n : ℝ) ^ 2 - 1) * (D : ℝ) / 6) *
          (((Finset.univ.filter fun x : Fin D → Fin n ↦
              ∑ i, (x i : ℕ) = ((n - 1) * D) / 2).card : ℝ) / (n : ℝ) ^ D))
      atTop (𝓝 1) := by
  set C : ℝ := Real.pi * ((n : ℝ) ^ 2 - 1) / 6
  have hC_pos : 0 < C := by
    have hn2 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    have hsub : (0 : ℝ) < (n : ℝ) ^ 2 - 1 := by linarith
    dsimp only [C]; positivity
  have hmul := (tendsto_sqrt_mul_card_filter_sum_fin_eq hn).const_mul (Real.sqrt C)
  rw [mul_one_div_cancel (Real.sqrt_pos.mpr hC_pos).ne'] at hmul
  refine hmul.congr fun D ↦ ?_
  rw [show Real.pi * ((n : ℝ) ^ 2 - 1) * (D : ℝ) / 6 = C * (D : ℝ) by dsimp only [C]; ring,
    Real.sqrt_mul hC_pos.le, mul_assoc]

/-! ### `[Nontrivial]` Positive, Negative, and Sharpness Witnesses -/

/-- Negative witness: on any probability space `(Ω, μ)`, the constant-zero sequence fails the
shifted lattice local central limit theorem. -/
theorem not_satisfiesShiftedLatticeLocalCLT_zero
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ¬ SatisfiesShiftedLatticeLocalCLT μ (fun _ _ ↦ (0 : ℤ)) := by
  rintro ⟨m, v, hv⟩
  obtain ⟨hv_pos, hε⟩ := satisfiesShiftedLatticeLocalCLTWith_iff_forall_eventually.mp hv
  have h1 : ∀ᶠ n : ℕ in atTop, Real.sqrt (n : ℝ) < 1 / Real.sqrt (2 * Real.pi * v) + 1 := by
    filter_upwards [hε 1 zero_lt_one] with n hn
    have h0 := hn 0
    simp only [Set.ofPred_true, probReal_univ, mul_one, Int.cast_zero] at h0
    have hexp_le : (1 / Real.sqrt (2 * Real.pi * v)) *
        Real.exp (-(0 - (n : ℝ) * m) ^ 2 / (2 * (n : ℝ) * v)) ≤ 1 / Real.sqrt (2 * Real.pi * v) :=
      mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
    linarith [(abs_lt.mp h0).2]
  obtain ⟨n, hlt, hge⟩ := (h1.and ((Real.tendsto_sqrt_atTop.comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (1 / Real.sqrt (2 * Real.pi * v) + 1))).exists
  exact not_lt.mpr hge hlt

/-- Span-1 sharpness negative witness on `ℕ → Fin 2`: the fair `±1` symmetric random walk has
bounded i.i.d. steps of mean `0` and variance `1 > 0`, yet fails `SatisfiesShiftedLatticeLocalCLT`
because `S n ω ≡ n (mod 2)` identically, showing consecutive positive-mass atoms cannot be
dropped. -/
theorem not_satisfiesShiftedLatticeLocalCLT_parity_walk :
    Nontrivial (ℕ → Fin 2) ∧
      ¬ SatisfiesShiftedLatticeLocalCLT
          (Measure.infinitePi fun _ : ℕ ↦ ((2 : ℝ≥0∞)⁻¹ • Measure.count : Measure (Fin 2)))
          (fun n (ω : ℕ → Fin 2) ↦ ∑ k ∈ Finset.range n, if ω k = 0 then (1 : ℤ) else -1) := by
  refine ⟨inferInstance, ?_⟩
  let ρ : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
  have : IsProbabilityMeasure ρ := uniformFin_isProbabilityMeasure (by norm_num)
  let μ : Measure (ℕ → Fin 2) := Measure.infinitePi fun _ : ℕ ↦ ρ
  let S : ℕ → (ℕ → Fin 2) → ℤ := fun n ω ↦ ∑ k ∈ Finset.range n, if ω k = 0 then (1 : ℤ) else -1
  have hparity : ∀ n ω, (S n ω + (n : ℤ)) % 2 = 0 := fun n ω ↦ by
    have hsum : S n ω + (n : ℤ) =
        2 * ∑ k ∈ Finset.range n, if ω k = 0 then (1 : ℤ) else 0 := by
      rw [show (n : ℤ) = ∑ _k ∈ Finset.range n, (1 : ℤ) by simp, Finset.mul_sum]
      dsimp only [S]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by by_cases hk : ω k = 0 <;> simp [hk]
    rw [hsum, Int.mul_emod_right]
  rintro ⟨m, v, hv⟩
  let x : ℕ → ℤ := fun n ↦
    if (⌊(n : ℝ) * m⌋ + (n : ℤ)) % 2 = 0 then ⌊(n : ℝ) * m⌋ + 1 else ⌊(n : ℝ) * m⌋
  have hxbdd : ∀ᶠ n : ℕ in atTop, |(x n : ℝ) - (n : ℝ) * m| ≤ 2 :=
    Eventually.of_forall fun n ↦ by
      have hf1 : (⌊(n : ℝ) * m⌋ : ℝ) ≤ (n : ℝ) * m := Int.floor_le _
      have hf2 : (n : ℝ) * m < (⌊(n : ℝ) * m⌋ : ℝ) + 1 := Int.lt_floor_add_one _
      dsimp only [x]; split_ifs <;> push_cast <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hlim_pos := hv.tendsto_sqrt_mul_measureReal_of_sub_bdd hxbdd
  have hzero : ∀ n : ℕ, μ.real {ω | S n ω = x n} = 0 := fun n ↦ by
    have hempty : {ω : ℕ → Fin 2 | S n ω = x n} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro heq
      have hmod := hparity n ω; rw [heq] at hmod; dsimp only [x] at hmod
      split_ifs at hmod with h0
      · omega
      · exact h0 hmod
    rw [hempty, measureReal_empty]
  have hlim_zero : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) * μ.real {ω | S n ω = x n})
      atTop (𝓝 0) := by simp_rw [hzero, mul_zero]; exact tendsto_const_nhds
  have heq := tendsto_nhds_unique hlim_pos hlim_zero
  have hv_pos := hv.1
  linarith [show 0 < 1 / Real.sqrt (2 * Real.pi * v) by positivity]

/-- Positive non-vacuity witness on the nontrivial product probability space `ℕ → Fin 2`: the fair
Bernoulli `{0, 1}` walk satisfies the shifted lattice local central limit theorem with mean `1 / 2`
and variance `1 / 4`. -/
theorem exists_satisfiesShiftedLatticeLocalCLTWith_nontrivial :
    Nontrivial (ℕ → Fin 2) ∧
      ∃ (μ : Measure (ℕ → Fin 2)) (_ : IsProbabilityMeasure μ) (S : ℕ → (ℕ → Fin 2) → ℤ),
        (∀ n, Measurable (S n)) ∧ SatisfiesShiftedLatticeLocalCLTWith μ S (1 / 2) (1 / 4) := by
  let ρ : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
  have : IsProbabilityMeasure ρ := uniformFin_isProbabilityMeasure (by norm_num)
  let μ : Measure (ℕ → Fin 2) := Measure.infinitePi fun _ : ℕ ↦ ρ
  let S : ℕ → (ℕ → Fin 2) → ℤ := fun n ω ↦ ∑ k ∈ Finset.range n, (ω k : ℤ)
  have hξ : Measurable (fun a : Fin 2 ↦ (a : ℤ)) := fun _ _ ↦ trivial
  have hS_meas : ∀ n, Measurable (S n) := fun n ↦
    Finset.measurable_sum _ fun k _ ↦ hξ.comp (measurable_pi_apply k)
  have hclt : SatisfiesShiftedLatticeLocalCLTWith μ S (1 / 2) (1 / 4) := by
    have h2 : SatisfiesShiftedLatticeLocalCLTWith μ S
        (((2 : ℝ) - 1) / 2) (((2 : ℝ) ^ 2 - 1) / 12) :=
      satisfiesShiftedLatticeLocalCLTWith_uniform_fin (n := 2) (by norm_num)
    convert h2 using 1 <;> norm_num
  exact ⟨inferInstance, μ, inferInstance, S, hS_meas, hclt⟩

end ProbabilityTheory
