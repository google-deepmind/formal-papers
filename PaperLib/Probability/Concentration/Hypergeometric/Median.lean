module

public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic
public import TauCeti.Probability.Distributions.Hypergeometric.Basic
public import TauCeti.Probability.Distributions.PoissonBinomial.Basic

import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Cdf
import TauCeti.Probability.Distributions.Binomial.StochasticOrder
import TauCeti.Probability.Distributions.Hypergeometric.Cdf
import TauCeti.Probability.Distributions.Hypergeometric.Complement
import TauCeti.Probability.Distributions.Hypergeometric.GeneratingFunction
import TauCeti.Probability.Distributions.PoissonBinomial.Cdf
import TauCeti.Probability.Distributions.PoissonBinomial.Moments

/-!
# Hypergeometric Median Theorem (Kaas–Buhrman / Neumann)

This module proves the sharp Kaas–Buhrman / Neumann median theorem for the hypergeometric
distribution `TauCeti.Probability.hypergeometricMeasure`, together with its underlying
Poisson–Binomial, Binomial, and Beta median inequalities, under standard Lean axioms.

For `0 < N`, `K ≤ N`, `n ≤ N`, and `m : ℕ`, if `m * N ≤ K * n` (equivalently `m ≤ ⌊K * n / N⌋`),
then `(1 / 2 : ℝ) ≤ (hypergeometricMeasure N K n).real (Set.Ici m)`. Symmetrically, if
`K * n ≤ m * N`, then `(1 / 2 : ℝ) ≤ (hypergeometricMeasure N K n).real (Set.Iic m)`.

The proof proceeds in three self-contained (under standard Lean axioms) stages:
1. **Hypergeometric = Poisson–Binomial**: applying Rolle's theorem `n` times to
   `X ^ K * (X - 1) ^ (N - K)` and comparing via the Leibniz rule and the probability-generating
   function `pgf_hypergeometricMeasure` shows that every valid `hypergeometricMeasure N K n` equals
   `poissonBinomialMeasure p` for some `p : Fin n → unitInterval`.
2. **Hoeffding extremal reduction**: minimizing `q ↦ (poissonBinomialMeasure q).real (Set.Ici m)`
   over the compact constant-mean simplex and maximizing `∑ i, (q i : ℝ) ^ 2` among minimizers
   reduces the Poisson–Binomial tail bound `(m : ℝ) ≤ ∑ i, (p i : ℝ)` to a Binomial tail with
   `(m' : ℝ) / k ≤ r`, and thence via `cdf_map_cast_binomial_le_of_le_prob` to `Bin(k, m' / k)`.
3. **Binomial and Beta median bounds**: identifying `Bin(k, m' / k).real (Set.Ici m')` with
   `regularizedIncompleteBeta m' (k - m' + 1) (m' / k)` via
   `binomial_tail_eq_regularizedIncompleteBeta` and proving both `1 / 2 ≤ I_{a / (a + b)}(a, b)` for
   `0 < a ≤ b` and `I_{(a - 1) / (a + b - 2)}(a, b) ≤ 1 / 2` for `1 < a ≤ b`.

## Main declarations

- `TauCeti.Probability.one_half_le_regularizedIncompleteBeta_div_add`: for `0 < a ≤ b`,
  `1 / 2 ≤ regularizedIncompleteBeta a b (a / (a + b))`.
- `TauCeti.Probability.regularizedIncompleteBeta_mode_le_one_half`: for `1 < a ≤ b`,
  `regularizedIncompleteBeta a b ((a - 1) / (a + b - 2)) ≤ 1 / 2`.
- `TauCeti.Probability.one_half_le_binomial_real_Ici`: Kaas–Buhrman binomial median theorem.
- `TauCeti.Probability.one_half_le_poissonBinomialMeasure_real_Ici`: Samuels–Jogdeo
  Poisson–Binomial median theorem.
- `TauCeti.Probability.exists_poissonBinomialMeasure_eq_hypergeometricMeasure`: representation of
  every valid hypergeometric law as a Poisson–Binomial law.
- `TauCeti.Probability.hypergeometricMeasure_real_Ici_ge_one_half` and
  `TauCeti.Probability.hypergeometricMeasure_real_Iic_ge_one_half`: upper and lower hypergeometric
  median theorems.
- `ProbabilityTheory.HasLaw.measureReal_ge_one_half_of_hypergeometricMeasure` and
  `ProbabilityTheory.HasLaw.measureReal_le_one_half_of_hypergeometricMeasure`: random-variable
  versions.
- `TauCeti.Probability.hypergeometricMeasure_four_two_two_real_Ici_one` and
  `TauCeti.Probability.hypergeometricMeasure_five_one_two_real_Ici_one`: positive and rounding-sharp
  counterexample witnesses.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology unitInterval

namespace TauCeti.Probability

/-! ### Step 3: Beta mean-median, Beta mode-median, and Binomial median -/

private lemma betaIntegrand_eq_transformed {a b u : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let x := a * Real.exp u / (a * Real.exp u + b)
    (x ^ (a - 1) * (1 - x) ^ (b - 1)) * (a * b * Real.exp u / (a * Real.exp u + b) ^ 2) =
      (a * Real.exp u) ^ a * b ^ b / (a * Real.exp u + b) ^ (a + b) := by
  intro x
  have hden : 0 < a * Real.exp u + b := by positivity
  have hx_eq : x = a * Real.exp u / (a * Real.exp u + b) := rfl
  have h1mx : 1 - x = b / (a * Real.exp u + b) := by rw [hx_eq, one_sub_div hden.ne']; ring
  rw [hx_eq, h1mx, Real.div_rpow (by positivity) hden.le, Real.div_rpow hb.le hden.le]
  have hpow1 : (a * Real.exp u) ^ (a - 1) * (a * Real.exp u) = (a * Real.exp u) ^ a := by
    conv_lhs => rhs; rw [← Real.rpow_one (a * Real.exp u)]
    rw [← Real.rpow_add (by positivity), sub_add_cancel]
  have hpow2 : b ^ (b - 1) * b = b ^ b := by
    conv_lhs => rhs; rw [← Real.rpow_one b]
    rw [← Real.rpow_add hb, sub_add_cancel]
  have hden_pow : (a * Real.exp u + b) ^ (a - 1) * (a * Real.exp u + b) ^ (b - 1) *
      (a * Real.exp u + b) ^ 2 = (a * Real.exp u + b) ^ (a + b) := by
    rw [← Real.rpow_natCast (a * Real.exp u + b) 2, ← Real.rpow_add hden, ← Real.rpow_add hden]
    congr 1; ring
  calc
    (a * Real.exp u) ^ (a - 1) / (a * Real.exp u + b) ^ (a - 1) *
        (b ^ (b - 1) / (a * Real.exp u + b) ^ (b - 1)) *
        (a * b * Real.exp u / (a * Real.exp u + b) ^ 2) =
      ((a * Real.exp u) ^ (a - 1) * (a * Real.exp u)) * (b ^ (b - 1) * b) /
        ((a * Real.exp u + b) ^ (a - 1) * (a * Real.exp u + b) ^ (b - 1) *
          (a * Real.exp u + b) ^ 2) := by
      field_simp [(Real.rpow_pos_of_pos hden _).ne', hden.ne']
    _ = (a * Real.exp u) ^ a * b ^ b / (a * Real.exp u + b) ^ (a + b) := by
      rw [hpow1, hpow2, hden_pow]

private lemma beta_transformed_neg_ge {a b u : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b)
    (hu : 0 ≤ u) :
    (a * Real.exp u) ^ a * b ^ b / (a * Real.exp u + b) ^ (a + b) ≤
      (a * Real.exp (-u)) ^ a * b ^ b / (a * Real.exp (-u) + b) ^ (a + b) := by
  let g : ℝ → ℝ := fun t ↦
    (b - a) * t + (a + b) * (Real.log (a * Real.exp t + b) - Real.log (a + b * Real.exp t))
  have hg0 : g 0 = 0 := by simp [g, add_comm]
  have hg_mono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (f' := fun t ↦
      (b - a) * a * b * (Real.exp t - 1) ^ 2 / ((a * Real.exp t + b) * (a + b * Real.exp t)))
    · refine ((continuous_const.mul continuous_id).add (continuous_const.mul ?_)).continuousOn
      exact (((continuous_const.mul Real.continuous_exp).add continuous_const).log fun t ↦
        (add_pos (mul_pos ha (Real.exp_pos t)) hb).ne').sub
        ((continuous_const.add (continuous_const.mul Real.continuous_exp)).log fun t ↦
        (add_pos ha (mul_pos hb (Real.exp_pos t))).ne')
    · intro t _
      have h1 : 0 < a * Real.exp t + b := by positivity
      have h2 : 0 < a + b * Real.exp t := by positivity
      have hd1 : HasDerivAt (fun s ↦ a * Real.exp s + b) (a * Real.exp t) t := by
        simpa using ((Real.hasDerivAt_exp t).const_mul a).add_const b
      have hd2 : HasDerivAt (fun s ↦ a + b * Real.exp s) (b * Real.exp t) t := by
        simpa using (((Real.hasDerivAt_exp t).const_mul b).const_add a)
      have hlin : HasDerivAt (fun s ↦ (b - a) * s) (b - a) t := by
        simpa using (hasDerivAt_id t).const_mul (b - a)
      have hdg : HasDerivAt g ((b - a) + (a + b) *
          (a * Real.exp t / (a * Real.exp t + b) - b * Real.exp t / (a + b * Real.exp t))) t :=
        hlin.add (((hd1.log h1.ne').sub (hd2.log h2.ne')).const_mul (a + b))
      convert hdg.hasDerivWithinAt using 1
      field_simp [h1.ne', h2.ne']; ring
    · intro t _; have hsub : 0 ≤ b - a := sub_nonneg.mpr hab
      have h1 : 0 < a * Real.exp t + b := by positivity
      have h2 : 0 < a + b * Real.exp t := by positivity
      positivity
  have hgu : 0 ≤ g u := hg0 ▸ hg_mono (by simp) hu hu
  rw [← Real.log_le_log_iff (by positivity) (by positivity)]
  have hden1 : 0 < a * Real.exp u + b := by positivity
  have hden2 : 0 < a * Real.exp (-u) + b := by positivity
  have hden3 : 0 < a + b * Real.exp u := by positivity
  have hrew : a * Real.exp (-u) + b = Real.exp (-u) * (a + b * Real.exp u) := by
    rw [Real.exp_neg]; field_simp
  have hlogL : Real.log ((a * Real.exp u) ^ a * b ^ b / (a * Real.exp u + b) ^ (a + b)) =
      a * Real.log a + a * u + b * Real.log b - (a + b) * Real.log (a * Real.exp u + b) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_rpow (by positivity), Real.log_rpow hb, Real.log_rpow hden1,
      Real.log_mul ha.ne' (Real.exp_pos u).ne', Real.log_exp]; ring
  have hlogR : Real.log ((a * Real.exp (-u)) ^ a * b ^ b / (a * Real.exp (-u) + b) ^ (a + b)) =
      a * Real.log a - a * u + b * Real.log b -
        (a + b) * (-u + Real.log (a + b * Real.exp u)) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_rpow (by positivity), Real.log_rpow hb, Real.log_rpow hden2,
      Real.log_mul ha.ne' (Real.exp_pos (-u)).ne', Real.log_exp,
      hrew, Real.log_mul (Real.exp_pos (-u)).ne' hden3.ne', Real.log_exp]; ring
  rw [hlogL, hlogR]; dsimp [g] at hgu; linarith

/-- **Beta mean–median inequality**: for `0 < a ≤ b`, the median of `Beta(a, b)` is at most its
mean `a / (a + b)`, i.e., `1 / 2 ≤ regularizedIncompleteBeta a b (a / (a + b))`. -/
theorem one_half_le_regularizedIncompleteBeta_div_add {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≤ b) :
    (1 / 2 : ℝ) ≤ regularizedIncompleteBeta a b (a / (a + b)) := by
  have hab_pos : 0 < a + b := add_pos ha hb
  have hmem : a / (a + b) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ha.le hab_pos.le, div_le_one_of_le₀ (by linarith) hab_pos.le⟩
  rw [regularizedIncompleteBeta_def_of_mem_Icc ha hb hmem, le_div_iff₀ (beta_pos ha hb)]
  have hbeta := integral_rpow_mul_one_sub_rpow ha hb
  have hsplit : ∫ t in (0 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ (b - 1) =
      (∫ t in (0 : ℝ)..a / (a + b), t ^ (a - 1) * (1 - t) ^ (b - 1)) +
        ∫ t in a / (a + b)..1, t ^ (a - 1) * (1 - t) ^ (b - 1) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_rpow_mul_one_sub_rpow ha hb)
      (intervalIntegrable_rpow_mul_one_sub_rpow ha hb)).symm
  suffices hcmp : ∫ t in a / (a + b)..1, t ^ (a - 1) * (1 - t) ^ (b - 1) ≤
      ∫ t in (0 : ℝ)..a / (a + b), t ^ (a - 1) * (1 - t) ^ (b - 1) by linarith [hbeta, hsplit]
  let xp : ℝ → ℝ := fun u ↦ a * Real.exp u / (a * Real.exp u + b)
  let xm : ℝ → ℝ := fun u ↦ a * Real.exp (-u) / (a * Real.exp (-u) + b)
  have hxp_mem (u : ℝ) : xp u ∈ Set.Ioo (0 : ℝ) 1 :=
    have hd : 0 < a * Real.exp u + b := by positivity
    ⟨div_pos (by positivity) hd, (div_lt_one hd).mpr (by linarith)⟩
  have hxm_mem (u : ℝ) : xm u ∈ Set.Ioo (0 : ℝ) 1 :=
    have hd : 0 < a * Real.exp (-u) + b := by positivity
    ⟨div_pos (by positivity) hd, (div_lt_one hd).mpr (by linarith)⟩
  have hxp_cont : Continuous xp :=
    (continuous_const.mul Real.continuous_exp).div
      ((continuous_const.mul Real.continuous_exp).add continuous_const)
      fun u ↦ (add_pos (mul_pos ha (Real.exp_pos u)) hb).ne'
  have hxm_cont : Continuous xm :=
    (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).div
      ((continuous_const.mul (Real.continuous_exp.comp continuous_neg)).add continuous_const)
      fun u ↦ (add_pos (mul_pos ha (Real.exp_pos (-u))) hb).ne'
  have hxp_deriv (u : ℝ) : HasDerivAt xp (a * b * Real.exp u / (a * Real.exp u + b) ^ 2) u := by
    have hd : 0 < a * Real.exp u + b := by positivity
    have hnum : HasDerivAt (fun t ↦ a * Real.exp t) (a * Real.exp u) u :=
      (Real.hasDerivAt_exp u).const_mul a
    convert hnum.div (hnum.add_const b) hd.ne' using 1; ring
  have hxm_deriv (u : ℝ) : HasDerivAt xm
      (-(a * b * Real.exp (-u) / (a * Real.exp (-u) + b) ^ 2)) u := by
    have hcomp : HasDerivAt (fun t ↦ xp (-t))
        ((a * b * Real.exp (-u) / (a * Real.exp (-u) + b) ^ 2) * (-1)) u :=
      (hxp_deriv (-u)).comp u (hasDerivAt_neg u)
    simpa [xm, mul_neg] using hcomp
  have hf_cont : ContinuousOn (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (b - 1))
      (Set.Ioo (0 : ℝ) 1) := by
    refine ContinuousOn.mul ?_ ?_
    · exact ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl ht.1.ne'
    · exact ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
        fun t ht ↦ Or.inl (sub_pos.mpr ht.2).ne'
  have hI_R (R : ℝ) (hR : 0 ≤ R) :
      ∫ t in a / (a + b)..xp R, t ^ (a - 1) * (1 - t) ^ (b - 1) ≤
        ∫ t in xm R..a / (a + b), t ^ (a - 1) * (1 - t) ^ (b - 1) := by
    have hsub1 : ∫ u in (0 : ℝ)..R,
        (xp u ^ (a - 1) * (1 - xp u) ^ (b - 1)) *
          (a * b * Real.exp u / (a * Real.exp u + b) ^ 2) =
        ∫ t in a / (a + b)..xp R, t ^ (a - 1) * (1 - t) ^ (b - 1) := by
      rw [show a / (a + b) = xp 0 by simp [xp]]
      exact intervalIntegral.integral_comp_mul_deriv' (fun u _ ↦ hxp_deriv u)
        (ContinuousOn.div (by fun_prop) (by fun_prop) fun u _ ↦ by positivity)
        (hf_cont.mono <| by rintro _ ⟨u, _, rfl⟩; exact hxp_mem u)
    have hsub2 : ∫ u in (0 : ℝ)..R,
        (xm u ^ (a - 1) * (1 - xm u) ^ (b - 1)) *
          (a * b * Real.exp (-u) / (a * Real.exp (-u) + b) ^ 2) =
        ∫ t in xm R..a / (a + b), t ^ (a - 1) * (1 - t) ^ (b - 1) := by
      have hsub := intervalIntegral.integral_comp_mul_deriv' (a := 0) (b := R)
        (f := xm) (f' := fun u ↦ -(a * b * Real.exp (-u) / (a * Real.exp (-u) + b) ^ 2))
        (g := fun t ↦ t ^ (a - 1) * (1 - t) ^ (b - 1))
        (fun u _ ↦ hxm_deriv u)
        (ContinuousOn.neg (ContinuousOn.div (by fun_prop) (by fun_prop) fun u _ ↦ by positivity))
        (hf_cont.mono <| by rintro _ ⟨u, _, rfl⟩; exact hxm_mem u)
      have h0 : xm 0 = a / (a + b) := by simp [xm]
      rw [h0] at hsub
      rw [intervalIntegral.integral_symm (a / (a + b)) (xm R), ← hsub,
        ← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun u _ ↦ by dsimp only [Function.comp_def]; ring
    rw [← hsub1, ← hsub2]
    refine intervalIntegral.integral_mono_on hR ?_ ?_ fun u hu ↦ ?_
    · exact ((hf_cont.comp hxp_cont.continuousOn fun u _ ↦ hxp_mem u).mul
        (ContinuousOn.div (by fun_prop) (by fun_prop) fun u _ ↦ by positivity)).intervalIntegrable
    · exact ((hf_cont.comp hxm_cont.continuousOn fun u _ ↦ hxm_mem u).mul
        (ContinuousOn.div (by fun_prop) (by fun_prop) fun u _ ↦ by positivity)).intervalIntegrable
    · rw [betaIntegrand_eq_transformed ha hb, betaIntegrand_eq_transformed ha hb]
      exact beta_transformed_neg_ge ha hb hab hu.1
  have hexp_neg : Tendsto (fun u ↦ Real.exp (-u)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hxp_tendsto : Tendsto xp atTop (𝓝 1) := by
    have heq : xp =ᶠ[atTop] fun u ↦ a / (a + b * Real.exp (-u)) :=
      Filter.Eventually.of_forall fun u ↦ by
        dsimp [xp]; have : Real.exp u ≠ 0 := (Real.exp_pos u).ne'; rw [Real.exp_neg]; field_simp
    rw [tendsto_congr' heq]
    have hden : Tendsto (fun u ↦ a + b * Real.exp (-u)) atTop (𝓝 a) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hexp_neg)
    have hdiv := (tendsto_const_nhds (x := a)).div hden ha.ne'
    simpa [div_self ha.ne'] using
      show Tendsto (fun u ↦ a / (a + b * Real.exp (-u))) atTop _ from hdiv
  have hxm_tendsto : Tendsto xm atTop (𝓝 0) := by
    have hnum : Tendsto (fun u ↦ a * Real.exp (-u)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := a)).mul hexp_neg
    have hden : Tendsto (fun u ↦ a * Real.exp (-u) + b) atTop (𝓝 b) := by
      simpa using hnum.add tendsto_const_nhds
    have hdiv := hnum.div hden hb.ne'
    simpa [zero_div] using
      show Tendsto (fun u ↦ a * Real.exp (-u) / (a * Real.exp (-u) + b)) atTop _ from hdiv
  have hII := intervalIntegrable_rpow_mul_one_sub_rpow ha hb (u := 0) (v := 1)
  have hprim : ContinuousOn (fun y : ℝ ↦ ∫ t in (0 : ℝ)..y, t ^ (a - 1) * (1 - t) ^ (b - 1))
      (Set.Icc 0 1) := by
    simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using
      intervalIntegral.continuousOn_primitive_interval' hII left_mem_uIcc
  have hF_right : Tendsto (fun R : ℝ ↦ ∫ t in a / (a + b)..xp R, t ^ (a - 1) * (1 - t) ^ (b - 1))
      atTop (𝓝 (∫ t in a / (a + b)..1, t ^ (a - 1) * (1 - t) ^ (b - 1))) := by
    have hsplitR (R : ℝ) : ∫ t in a / (a + b)..xp R, t ^ (a - 1) * (1 - t) ^ (b - 1) =
        (∫ t in (0 : ℝ)..xp R, t ^ (a - 1) * (1 - t) ^ (b - 1)) -
          ∫ t in (0 : ℝ)..a / (a + b), t ^ (a - 1) * (1 - t) ^ (b - 1) := by
      linarith [intervalIntegral.integral_add_adjacent_intervals
        (a := 0) (b := a / (a + b)) (c := xp R)
        (intervalIntegrable_rpow_mul_one_sub_rpow ha hb)
        (intervalIntegrable_rpow_mul_one_sub_rpow ha hb)]
    simp_rw [hsplitR]
    have hlim : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..xp R, t ^ (a - 1) * (1 - t) ^ (b - 1))
        atTop (𝓝 (∫ t in (0 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ (b - 1))) :=
      (hprim.continuousWithinAt ⟨zero_le_one, le_rfl⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxp_tendsto
          (Filter.Eventually.of_forall fun R ↦ ⟨(hxp_mem R).1.le, (hxp_mem R).2.le⟩))
    rw [show ∫ t in a / (a + b)..1, t ^ (a - 1) * (1 - t) ^ (b - 1) =
      (∫ t in (0 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ (b - 1)) -
        ∫ t in (0 : ℝ)..a / (a + b), t ^ (a - 1) * (1 - t) ^ (b - 1) by linarith [hsplit]]
    exact hlim.sub_const _
  have hF_left : Tendsto (fun R : ℝ ↦ ∫ t in xm R..a / (a + b), t ^ (a - 1) * (1 - t) ^ (b - 1))
      atTop (𝓝 (∫ t in (0 : ℝ)..a / (a + b), t ^ (a - 1) * (1 - t) ^ (b - 1))) := by
    have hsplitL (R : ℝ) : ∫ t in xm R..a / (a + b), t ^ (a - 1) * (1 - t) ^ (b - 1) =
        (∫ t in (0 : ℝ)..a / (a + b), t ^ (a - 1) * (1 - t) ^ (b - 1)) -
          ∫ t in (0 : ℝ)..xm R, t ^ (a - 1) * (1 - t) ^ (b - 1) := by
      linarith [intervalIntegral.integral_add_adjacent_intervals
        (a := 0) (b := xm R) (c := a / (a + b))
        (intervalIntegrable_rpow_mul_one_sub_rpow ha hb)
        (intervalIntegrable_rpow_mul_one_sub_rpow ha hb)]
    simp_rw [hsplitL]
    have hlim : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..xm R, t ^ (a - 1) * (1 - t) ^ (b - 1))
        atTop (𝓝 0) := by
      have h0 := (hprim.continuousWithinAt ⟨le_rfl, zero_le_one⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxm_tendsto
          (Filter.Eventually.of_forall fun R ↦ ⟨(hxm_mem R).1.le, (hxm_mem R).2.le⟩))
      rw [intervalIntegral.integral_same] at h0; exact h0
    simpa using tendsto_const_nhds.sub hlim
  exact le_of_tendsto_of_tendsto hF_right hF_left (eventually_ge_atTop 0 |>.mono hI_R)

private lemma mode_log_deriv_identity {α β x₀ s : ℝ} (h1 : x₀ + s ≠ 0) (h2 : 1 - x₀ - s ≠ 0)
    (h3 : x₀ - s ≠ 0) (h4 : 1 - x₀ + s ≠ 0) (hbal : α * (1 - x₀) = β * x₀) :
    α / (x₀ + s) + -β / (1 - x₀ - s) - -α / (x₀ - s) - β / (1 - x₀ + s) =
      2 * (α + β) * s ^ 2 * (1 - 2 * x₀) /
        ((x₀ - s) * (1 - x₀ + s) * (x₀ + s) * (1 - x₀ - s)) := by
  field_simp; linear_combination 2 * (x₀ - x₀ ^ 2 - s ^ 2) * hbal

/-- **Beta mode–median inequality**: for `1 < a ≤ b`, the mode `(a - 1) / (a + b - 2)` of
`Beta(a, b)` is at most its median, i.e.,
`regularizedIncompleteBeta a b ((a - 1) / (a + b - 2)) ≤ 1 / 2`. -/
theorem regularizedIncompleteBeta_mode_le_one_half {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    regularizedIncompleteBeta a b ((a - 1) / (a + b - 2)) ≤ (1 / 2 : ℝ) := by
  let α : ℝ := a - 1
  let β : ℝ := b - 1
  have hα : 0 < α := sub_pos.mpr ha
  have hαβ : α ≤ β := sub_le_sub_right hab 1
  have hβ : 0 < β := hα.trans_le hαβ
  have hsum : 0 < α + β := add_pos hα hβ
  let x₀ : ℝ := α / (α + β)
  have hx₀_pos : 0 < x₀ := div_pos hα hsum
  have hx₀_half : x₀ ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hsum two_pos]
    linarith
  have hx₀_le_one : x₀ ≤ 1 := hx₀_half.trans (by norm_num)
  have hx₀_mem : x₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨hx₀_pos.le, hx₀_le_one⟩
  have h2x₀_le : 2 * x₀ ≤ 1 := by linarith
  have hmode_eq : (a - 1) / (a + b - 2) = x₀ := by
    dsimp [x₀, α, β]
    ring
  rw [hmode_eq, regularizedIncompleteBeta_def_of_mem_Icc (by linarith) (by linarith) hx₀_mem,
    div_le_iff₀ (beta_pos (by linarith) (by linarith))]
  have hbeta := integral_rpow_mul_one_sub_rpow (by linarith : 0 < a) (by linarith : 0 < b)
  have hsplit : ∫ t in (0 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ (b - 1) =
      (∫ t in (0 : ℝ)..x₀, t ^ (a - 1) * (1 - t) ^ (b - 1)) +
        ∫ t in x₀..1, t ^ (a - 1) * (1 - t) ^ (b - 1) := by
    refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
    · exact intervalIntegrable_rpow_mul_one_sub_rpow (by linarith) (by linarith)
    · exact intervalIntegrable_rpow_mul_one_sub_rpow (by linarith) (by linarith)
  suffices hcmp : ∫ t in (0 : ℝ)..x₀, t ^ (a - 1) * (1 - t) ^ (b - 1) ≤
      ∫ t in x₀..1, t ^ (a - 1) * (1 - t) ^ (b - 1) by
    linarith [hbeta, hsplit]
  have hpt (t : ℝ) (ht : t ∈ Set.Icc 0 x₀) :
      (x₀ - t) ^ α * (1 - (x₀ - t)) ^ β ≤ (x₀ + t) ^ α * (1 - (x₀ + t)) ^ β := by
    rcases eq_or_lt_of_le ht.2 with rfl | htx₀
    · simp only [sub_self, Real.zero_rpow hα.ne', zero_mul]
      exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)
    let g : ℝ → ℝ := fun s ↦
      α * Real.log (x₀ + s) + β * Real.log (1 - x₀ - s) -
        α * Real.log (x₀ - s) - β * Real.log (1 - x₀ + s)
    have hg0 : g 0 = 0 := by simp [g]
    have hpos1 (s : ℝ) (hs : s ∈ Set.Ico 0 x₀) : 0 < x₀ + s := by linarith [hs.1]
    have hpos2 (s : ℝ) (hs : s ∈ Set.Ico 0 x₀) : 0 < 1 - x₀ - s := by linarith [hs.2, h2x₀_le]
    have hpos3 (s : ℝ) (hs : s ∈ Set.Ico 0 x₀) : 0 < x₀ - s := by linarith [hs.2]
    have hpos4 (s : ℝ) (hs : s ∈ Set.Ico 0 x₀) : 0 < 1 - x₀ + s := by linarith [hs.1]
    have hg_mono : MonotoneOn g (Set.Ico 0 x₀) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 x₀)
      · refine ContinuousOn.sub (ContinuousOn.sub (ContinuousOn.add ?_ ?_) ?_) ?_
        · exact ContinuousOn.mul continuousOn_const
            ((continuousOn_const.add continuousOn_id).log fun s hs ↦ (hpos1 s hs).ne')
        · exact ContinuousOn.mul continuousOn_const
            (((continuousOn_const.sub continuousOn_id)).log fun s hs ↦ (hpos2 s hs).ne')
        · exact ContinuousOn.mul continuousOn_const
            ((continuousOn_const.sub continuousOn_id).log fun s hs ↦ (hpos3 s hs).ne')
        · exact ContinuousOn.mul continuousOn_const
            ((continuousOn_const.add continuousOn_id).log fun s hs ↦ (hpos4 s hs).ne')
      · intro s hs
        have hs' : s ∈ Set.Ico 0 x₀ := interior_subset hs
        have hd1 : HasDerivAt (fun y ↦ α * Real.log (x₀ + y)) (α / (x₀ + s)) s := by
          simpa [div_eq_mul_inv] using
            (((hasDerivAt_id s).const_add x₀).log (hpos1 s hs').ne').const_mul α
        have hd2 : HasDerivAt (fun y ↦ β * Real.log (1 - x₀ - y)) (-β / (1 - x₀ - s)) s := by
          simpa [div_eq_mul_inv, neg_div] using
            (((hasDerivAt_id s).const_sub (1 - x₀)).log (hpos2 s hs').ne').const_mul β
        have hd3 : HasDerivAt (fun y ↦ α * Real.log (x₀ - y)) (-α / (x₀ - s)) s := by
          simpa [div_eq_mul_inv, neg_div] using
            (((hasDerivAt_id s).const_sub x₀).log (hpos3 s hs').ne').const_mul α
        have hd4 : HasDerivAt (fun y ↦ β * Real.log (1 - x₀ + y)) (β / (1 - x₀ + s)) s := by
          simpa [div_eq_mul_inv] using
            (((hasDerivAt_id s).const_add (1 - x₀)).log (hpos4 s hs').ne').const_mul β
        exact (((hd1.add hd2).sub hd3).sub hd4).hasDerivWithinAt
      · intro s hs
        have hs' : s ∈ Set.Ico 0 x₀ := interior_subset hs
        have hbal : α * (1 - x₀) = β * x₀ := by dsimp [x₀]; field_simp [hsum.ne']; ring
        rw [mode_log_deriv_identity (hpos1 s hs').ne' (hpos2 s hs').ne'
          (hpos3 s hs').ne' (hpos4 s hs').ne' hbal]
        have h12x : 0 ≤ 1 - 2 * x₀ := sub_nonneg.mpr h2x₀_le
        have h1 := hpos1 s hs'; have h2 := hpos2 s hs'
        have h3 := hpos3 s hs'; have h4 := hpos4 s hs'
        positivity
    have hgt : 0 ≤ g t := hg0 ▸ hg_mono ⟨le_rfl, hx₀_pos⟩ ⟨ht.1, htx₀⟩ ht.1
    have h1 := hpos1 t ⟨ht.1, htx₀⟩; have h2 := hpos2 t ⟨ht.1, htx₀⟩
    have h3 := hpos3 t ⟨ht.1, htx₀⟩; have h4 := hpos4 t ⟨ht.1, htx₀⟩
    have heq1 : 1 - (x₀ - t) = 1 - x₀ + t := by ring
    have heq2 : 1 - (x₀ + t) = 1 - x₀ - t := by ring
    rw [heq1, heq2, ← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_rpow h3,
      Real.log_rpow h4, Real.log_mul (by positivity) (by positivity),
      Real.log_rpow h1, Real.log_rpow h2]
    dsimp [g] at hgt; linarith
  have hf_cont : Continuous fun s : ℝ ↦ s ^ α * (1 - s) ^ β :=
    (Real.continuous_rpow_const hα.le).mul
      ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hβ.le)
  have hL : ∫ t in (0 : ℝ)..x₀, (x₀ - t) ^ α * (1 - (x₀ - t)) ^ β =
      ∫ s in (0 : ℝ)..x₀, s ^ α * (1 - s) ^ β := by
    have hsub : ∫ t in (0 : ℝ)..x₀, ((x₀ - t) ^ α * (1 - (x₀ - t)) ^ β) * (-1) =
        ∫ s in x₀..0, s ^ α * (1 - s) ^ β := by
      have hi := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := x₀)
        (f := fun t ↦ x₀ - t) (f' := fun _ ↦ -1)
        (g := fun s ↦ s ^ α * (1 - s) ^ β)
        (fun t _ ↦ (hasDerivAt_id t).const_sub x₀) continuousOn_const hf_cont
      simpa using hi
    have hsym : ∫ s in (0 : ℝ)..x₀, s ^ α * (1 - s) ^ β =
        -∫ s in x₀..0, s ^ α * (1 - s) ^ β := intervalIntegral.integral_symm x₀ 0
    rw [hsym, ← hsub, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  have hR : ∫ t in (0 : ℝ)..x₀, (x₀ + t) ^ α * (1 - (x₀ + t)) ^ β =
      ∫ s in x₀..2 * x₀, s ^ α * (1 - s) ^ β := by
    have hsub : ∫ t in (0 : ℝ)..x₀, ((x₀ + t) ^ α * (1 - (x₀ + t)) ^ β) * 1 =
        ∫ s in x₀..(x₀ + x₀), s ^ α * (1 - s) ^ β := by
      have hi := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := x₀)
        (f := fun t ↦ x₀ + t) (f' := fun _ ↦ 1)
        (g := fun s ↦ s ^ α * (1 - s) ^ β)
        (fun t _ ↦ (hasDerivAt_id t).const_add x₀) continuousOn_const hf_cont
      simpa using hi
    simpa [two_mul] using hsub
  have hmono_int : ∫ s in (0 : ℝ)..x₀, s ^ α * (1 - s) ^ β ≤
      ∫ s in x₀..2 * x₀, s ^ α * (1 - s) ^ β := by
    rw [← hL, ← hR]
    refine intervalIntegral.integral_mono_on hx₀_pos.le
      (hf_cont.comp (continuous_const.sub continuous_id)).continuousOn.intervalIntegrable
      (hf_cont.comp (continuous_const.add continuous_id)).continuousOn.intervalIntegrable
      hpt
  have htail : 0 ≤ ∫ s in 2 * x₀..1, s ^ α * (1 - s) ^ β :=
    intervalIntegral.integral_nonneg h2x₀_le fun s hs ↦
      mul_nonneg (Real.rpow_nonneg (by linarith [hs.1]) _)
        (Real.rpow_nonneg (by linarith [hs.2]) _)
  have hadd : ∫ s in x₀..1, s ^ α * (1 - s) ^ β =
      (∫ s in x₀..2 * x₀, s ^ α * (1 - s) ^ β) +
        ∫ s in 2 * x₀..1, s ^ α * (1 - s) ^ β := by
    refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
    · exact hf_cont.continuousOn.intervalIntegrable
    · exact hf_cont.continuousOn.intervalIntegrable
  change ∫ t in (0 : ℝ)..x₀, t ^ α * (1 - t) ^ β ≤
      ∫ t in x₀..1, t ^ α * (1 - t) ^ β
  linarith

/-- **Kaas–Buhrman binomial median theorem**: for `k m : ℕ` and `p : unitInterval`, if
`(m : ℝ) ≤ (k : ℝ) * (p : ℝ)`, then `(1 / 2 : ℝ) ≤ Bin(k, p).real (Set.Ici m)`. -/
theorem one_half_le_binomial_real_Ici {k m : ℕ} {p : unitInterval}
    (hm : (m : ℝ) ≤ (k : ℝ) * (p : ℝ)) :
    (1 / 2 : ℝ) ≤ Bin(k, p).real (Set.Ici m) := by
  by_cases hm0 : m = 0
  · subst m
    have huniv : Set.Ici (0 : ℕ) = Set.univ := by ext j; simp
    rw [huniv, probReal_univ]
    norm_num
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk' : k = 0 := by omega
    subst k
    simp only [Nat.cast_zero, zero_mul] at hm
    have : (m : ℝ) ≥ 1 := by exact_mod_cast hm_pos
    linarith
  have hmk : m ≤ k := by
    have hk_le : (m : ℝ) ≤ k := hm.trans (mul_le_of_le_one_right (Nat.cast_nonneg k) p.property.2)
    exact_mod_cast hk_le
  let q : unitInterval := ⟨(m : ℝ) / k,
    div_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg k),
    div_le_one_of_le₀ (by exact_mod_cast hmk) (Nat.cast_nonneg k)⟩
  have hqp : q ≤ p := by
    change (m : ℝ) / k ≤ (p : ℝ)
    exact (div_le_iff₀ (by exact_mod_cast hk_pos)).mpr (by linarith)
  have hstoch : Bin(k, q).real (Set.Ici m) ≤ Bin(k, p).real (Set.Ici m) := by
    have hcompl (r : unitInterval) :
        Bin(k, r).real (Set.Ici m) = 1 - Bin(k, r).real (Set.Iic (m - 1)) := by
      have hc : (Set.Iic (m - 1) : Set ℕ)ᶜ = Set.Ici m := by
        ext j; simp only [Set.mem_compl_iff, Set.mem_Iic, Set.mem_Ici, not_le]; omega
      rw [← hc, probReal_compl_eq_one_sub .of_discrete]
    have hcdf := cdf_map_cast_binomial_le_of_le_prob k hqp ((m - 1 : ℕ) : ℝ)
    rw [Measure.cdf_map_natCast _ (Nat.cast_nonneg (m - 1)),
      Measure.cdf_map_natCast _ (Nat.cast_nonneg (m - 1)), Nat.floor_natCast] at hcdf
    rw [hcompl q, hcompl p]; linarith
  refine le_trans ?_ hstoch
  rw [show Bin(k, q).real (Set.Ici m) = regularizedIncompleteBeta m ((k : ℝ) - m + 1) (q : ℝ) by
    simpa [Set.Ici_def] using binomial_tail_eq_regularizedIncompleteBeta (n := k) (m := m) q,
    show (q : ℝ) = (m : ℝ) / k from rfl]
  have hm_r : (0 : ℝ) < m := by exact_mod_cast hm_pos
  by_cases hab : (m : ℝ) ≤ (k : ℝ) - m + 1
  · have hb_r : (0 : ℝ) < (k : ℝ) - m + 1 := by
      have : (m : ℝ) ≤ k := by exact_mod_cast hmk
      linarith
    have hmean : (m : ℝ) / ((m : ℝ) + ((k : ℝ) - m + 1)) ≤ (m : ℝ) / k := by
      rw [show (m : ℝ) + ((k : ℝ) - m + 1) = (k : ℝ) + 1 by ring]; gcongr; linarith
    exact (one_half_le_regularizedIncompleteBeta_div_add hm_r hb_r hab).trans
      (regularizedIncompleteBeta_monotone _ _ hmean)
  · have hba : (k : ℝ) - m + 1 < m := lt_of_not_ge hab
    rcases eq_or_lt_of_le hmk with rfl | hmlt
    · rw [div_self (by exact_mod_cast hk_pos.ne'), show (m : ℝ) - m + 1 = 1 by ring,
        regularizedIncompleteBeta_eq_one_of_one_le (by exact_mod_cast hm_pos.le) one_pos le_rfl]
      norm_num
    · have hb_r : (0 : ℝ) < (k : ℝ) - m + 1 := by
        have : (m : ℝ) < k := by exact_mod_cast hmlt
        linarith
      have h1b : 1 < (k : ℝ) - m + 1 := by
        have : (m : ℝ) + 1 ≤ k := by exact_mod_cast hmlt
        linarith
      rw [regularizedIncompleteBeta_symm hm_r hb_r ((m : ℝ) / k),
        show 1 - (m : ℝ) / k = ((k : ℝ) - m) / k by
          have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast hk_pos.ne'
          field_simp]
      have hmode : ((k : ℝ) - m) / k ≤
          (((k : ℝ) - m + 1) - 1) / (((k : ℝ) - m + 1) + m - 2) := by
        have hkm : 0 < (k : ℝ) - m := sub_pos.mpr (by exact_mod_cast hmlt)
        have hk1 : (0 : ℝ) < k - 1 := by
          have : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
          linarith
        rw [show ((k : ℝ) - m + 1) - 1 = (k : ℝ) - m by ring,
          show ((k : ℝ) - m + 1) + m - 2 = (k : ℝ) - 1 by ring]
        gcongr; linarith
      linarith [(regularizedIncompleteBeta_monotone _ _ hmode).trans
        (regularizedIncompleteBeta_mode_le_one_half h1b hba.le)]

/-! ### Step 2: Hoeffding extremal reduction for Poisson–Binomial tails -/

private lemma continuous_poissonBinomialMeasure_real_Ici (n m : ℕ) :
    Continuous (fun q : Fin n → unitInterval ↦
      (poissonBinomialMeasure q).real (Set.Ici m)) := by
  classical
  have heq : (fun q : Fin n → unitInterval ↦ (poissonBinomialMeasure q).real (Set.Ici m)) =
      fun q ↦ ∑ s : Finset (Fin n) with m ≤ s.card, (poissonBinomialWeight q s : ℝ) := by
    funext q
    rw [measureReal_def, poissonBinomialMeasure_apply, ENNReal.toReal_sum (by simp)]
    simp only [ENNReal.coe_toReal, Set.mem_Ici]
  rw [heq]
  refine continuous_finsetSum _ fun s _ ↦ ?_
  have hw : (fun q : Fin n → unitInterval ↦ (poissonBinomialWeight q s : ℝ)) =
      fun q ↦ (∏ i ∈ s, (q i : ℝ)) * ∏ i ∈ sᶜ, (1 - (q i : ℝ)) := by
    funext q
    simp only [poissonBinomialWeight_def, NNReal.coe_mul, NNReal.coe_prod,
      unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
  rw [hw]
  fun_prop

private lemma conv_bernoulliMeasure_real_Ici (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (u : unitInterval) (m : ℕ) :
    (μ ∗ Ber((1 : ℕ), 0, u)).real (Set.Ici m) =
      (1 - (u : ℝ)) * μ.real (Set.Ici m) + (u : ℝ) * μ.real (Set.Ici (m - 1)) := by
  have hL : (μ ∗ Ber((1 : ℕ), 0, u)).real (Set.Ici m) =
      ∫ k, (Set.Ici m).indicator (fun _ ↦ (1 : ℝ)) k ∂(μ ∗ Ber((1 : ℕ), 0, u)) := by
    rw [integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, mul_one]
  have hconv_eq : ∫ k, (Set.Ici m).indicator (fun _ ↦ (1 : ℝ)) k ∂(μ ∗ Ber((1 : ℕ), 0, u)) =
      ∫ x, (∫ y, (Set.Ici m).indicator (fun _ ↦ (1 : ℝ)) (x + y)
        ∂Ber((1 : ℕ), 0, u)) ∂μ := by
    rw [Measure.conv, integral_map .of_discrete .of_discrete]
    refine integral_prod _ ((integrable_const (1 : ℝ)).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun z ↦ by
        rw [Set.indicator_apply, Real.norm_eq_abs]; split_ifs <;> norm_num))
  have hinner (x : ℕ) :
      ∫ y, (Set.Ici m).indicator (fun _ ↦ (1 : ℝ)) (x + y) ∂Ber((1 : ℕ), 0, u) =
        (u : ℝ) * (Set.Ici (m - 1)).indicator (fun _ ↦ (1 : ℝ)) x +
          (1 - (u : ℝ)) * (Set.Ici m).indicator (fun _ ↦ (1 : ℝ)) x := by
    rw [integral_bernoulliMeasure]
    have hmem1 : (x + 1 ∈ Set.Ici m) ↔ (x ∈ Set.Ici (m - 1)) := by
      simp only [Set.mem_Ici]; omega
    simp only [Set.indicator, hmem1, add_zero, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [hL, hconv_eq]
  simp_rw [hinner]
  rw [integral_add ((integrable_const (1 : ℝ)).indicator measurableSet_Ici |>.const_mul _)
      ((integrable_const (1 : ℝ)).indicator measurableSet_Ici |>.const_mul _),
    integral_const_mul, integral_const_mul,
    integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, mul_one,
    integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, mul_one]
  ring

private lemma poissonBinomialMeasure_eq_conv_two {n : ℕ} (q : Fin n → unitInterval)
    {i j : Fin n} (hij : i ≠ j) :
    poissonBinomialMeasure q =
      (poissonBinomialMeasure (fun l : {l : Fin n // l ≠ i ∧ l ≠ j} ↦ q l.val) ∗
        Ber((1 : ℕ), 0, q i)) ∗ Ber((1 : ℕ), 0, q j) := by
  classical
  apply measure_eq_of_pgf_eqOn
  intro z hz
  have habs : |z| ≤ 1 := abs_le.mpr ⟨hz.1.le, hz.2.le⟩
  rw [Measure.pgf_conv_of_abs_le_one _ _ habs, Measure.pgf_conv_of_abs_le_one _ _ habs,
    pgf_poissonBinomialMeasure, pgf_poissonBinomialMeasure,
    pgf_bernoulliMeasure, pgf_bernoulliMeasure]
  let f : Fin n → ℝ := fun l ↦ 1 - (q l : ℝ) + (q l : ℝ) * z
  have hsub : (∏ l : {l : Fin n // l ≠ i ∧ l ≠ j}, f l.val) =
      ∏ l ∈ (Finset.univ.erase j).erase i, f l :=
    (Finset.prod_subtype ((Finset.univ.erase j).erase i) (by simp [and_comm]) f).symm
  rw [show (∏ l : {l : Fin n // l ≠ i ∧ l ≠ j}, (1 - (q l.val : ℝ) + (q l.val : ℝ) * z)) =
      ∏ l : {l : Fin n // l ≠ i ∧ l ≠ j}, f l.val from rfl, hsub]
  have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
  change ∏ l : Fin n, f l = (∏ l ∈ (Finset.univ.erase j).erase i, f l) * f i * f j
  rw [Finset.prod_erase_mul _ f hi_mem, Finset.prod_erase_mul _ f (Finset.mem_univ j)]

private lemma poissonBinomialMeasure_real_Ici_update_two {n m : ℕ} (q : Fin n → unitInterval)
    {i j : Fin n} (hij : i ≠ j) :
    let ν := poissonBinomialMeasure (fun l : {l : Fin n // l ≠ i ∧ l ≠ j} ↦ q l.val)
    let A₀ := ν.real (Set.Ici m)
    let A₁ := ν.real (Set.Ici (m - 1))
    let A₂ := ν.real (Set.Ici (m - 2))
    ∀ u v : unitInterval,
      (poissonBinomialMeasure (Function.update (Function.update q i u) j v)).real (Set.Ici m) =
        A₀ + ((u : ℝ) + (v : ℝ)) * (A₁ - A₀) +
          (u : ℝ) * (v : ℝ) * (A₂ - 2 * A₁ + A₀) := by
  intro ν A₀ A₁ A₂ u v
  let quv := Function.update (Function.update q i u) j v
  have hsub : (fun l : {l : Fin n // l ≠ i ∧ l ≠ j} ↦ quv l.val) =
      fun l : {l : Fin n // l ≠ i ∧ l ≠ j} ↦ q l.val := by
    funext l; simp [quv, Function.update_of_ne l.property.2, Function.update_of_ne l.property.1]
  have hqi : quv i = u := by simp [quv, Function.update_of_ne hij]
  have hqj : quv j = v := by simp [quv]
  rw [poissonBinomialMeasure_eq_conv_two quv hij, hsub, hqi, hqj,
    conv_bernoulliMeasure_real_Ici _ v m, conv_bernoulliMeasure_real_Ici ν u m,
    conv_bernoulliMeasure_real_Ici ν u (m - 1), show m - 1 - 1 = m - 2 by omega]
  change (1 - (v : ℝ)) * ((1 - (u : ℝ)) * A₀ + (u : ℝ) * A₁) +
      (v : ℝ) * ((1 - (u : ℝ)) * A₁ + (u : ℝ) * A₂) =
    A₀ + ((u : ℝ) + (v : ℝ)) * (A₁ - A₀) + (u : ℝ) * (v : ℝ) * (A₂ - 2 * A₁ + A₀)
  ring

private lemma poissonBinomialMeasure_eq_binomial_add_const {n m : ℕ} (q : Fin n → unitInterval)
    (r : unitInterval) (hr : ∀ i : Fin n, q i = 0 ∨ q i = 1 ∨ q i = r) :
    let c₁ := (Finset.univ.filter fun i : Fin n ↦ q i = 1).card
    let k := (Finset.univ.filter fun i : Fin n ↦ q i ≠ 0 ∧ q i ≠ 1).card
    (poissonBinomialMeasure q).real (Set.Ici m) = Bin(k, r).real (Set.Ici (m - c₁)) := by
  classical
  intro c₁ k
  let S₁ := Finset.univ.filter fun i : Fin n ↦ q i = 1
  let S₂ := Finset.univ.filter fun i : Fin n ↦ q i ≠ 0 ∧ q i ≠ 1
  have hmap : poissonBinomialMeasure q = (binomial k r).map (fun j ↦ c₁ + j) := by
    apply measure_eq_of_pgf_eqOn
    intro z _
    rw [pgf_map .of_discrete, show pgf (fun j ↦ c₁ + j) (binomial k r) z =
        z ^ c₁ * pgf id (binomial k r) z by
      simp only [pgf_def, id_eq, pow_add, integral_const_mul],
      pgf_binomial, pgf_poissonBinomialMeasure]
    have hdisj1 : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun i hi1 hi2 ↦
      (Finset.mem_filter.mp hi2).2.2 (Finset.mem_filter.mp hi1).2
    rw [← Finset.prod_mul_prod_compl (S₁ ∪ S₂), Finset.prod_union hdisj1]
    have h1 : ∏ i ∈ S₁, (1 - (q i : ℝ) + (q i : ℝ) * z) = z ^ c₁ := by
      have heq : ∀ i ∈ S₁, (1 - (q i : ℝ) + (q i : ℝ) * z) = z := fun i hi ↦ by
        rw [(Finset.mem_filter.mp hi).2]; simp
      rw [Finset.prod_congr rfl heq, Finset.prod_const]
    have h2 : ∏ i ∈ S₂, (1 - (q i : ℝ) + (q i : ℝ) * z) = (1 - (r : ℝ) + (r : ℝ) * z) ^ k := by
      have heq : ∀ i ∈ S₂, (1 - (q i : ℝ) + (q i : ℝ) * z) = 1 - (r : ℝ) + (r : ℝ) * z :=
        fun i hi ↦ by
          have hp := (Finset.mem_filter.mp hi).2
          rcases hr i with h0 | h1' | hrr
          · exact absurd h0 hp.1
          · exact absurd h1' hp.2
          · rw [hrr]
      rw [Finset.prod_congr rfl heq, Finset.prod_const]
    have h3 : ∏ i ∈ (S₁ ∪ S₂)ᶜ, (1 - (q i : ℝ) + (q i : ℝ) * z) = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      simp only [S₁, S₂, Finset.mem_compl, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, not_or, not_and, not_not] at hi
      have hq0 : q i = 0 := by by_contra hne; exact hi.1 (hi.2 hne)
      rw [hq0]; simp
    rw [h1, h2, h3, mul_one]
  rw [hmap, measureReal_def, Measure.map_apply .of_discrete measurableSet_Ici]
  have hpre : (fun j ↦ c₁ + j) ⁻¹' Set.Ici m = Set.Ici (m - c₁) := by
    ext j; simp only [Set.mem_preimage, Set.mem_Ici]; omega
  rw [hpre, measureReal_def]

private lemma poissonBinomial_min_const_interior {n m : ℕ} {μ₀ : ℝ}
    {q : Fin n → unitInterval} (hqS : ∑ i, (q i : ℝ) = μ₀)
    (hq_min : ∀ r : Fin n → unitInterval, ∑ i, (r i : ℝ) = μ₀ →
      (poissonBinomialMeasure q).real (Set.Ici m) ≤
        (poissonBinomialMeasure r).real (Set.Ici m))
    (hq_max : ∀ r : Fin n → unitInterval, ∑ i, (r i : ℝ) = μ₀ →
      (poissonBinomialMeasure r).real (Set.Ici m) =
        (poissonBinomialMeasure q).real (Set.Ici m) →
      ∑ i, (r i : ℝ) ^ 2 ≤ ∑ i, (q i : ℝ) ^ 2)
    {i j : Fin n} (hi0 : q i ≠ 0) (hi1 : q i ≠ 1) (hj0 : q j ≠ 0) (hj1 : q j ≠ 1) :
    q i = q j := by
  by_contra hne
  suffices haux : ∀ i' j' : Fin n, i' ≠ j' →
      (0 : ℝ) < q i' → (q i' : ℝ) < q j' → (q j' : ℝ) < 1 → False by
    have hij : i ≠ j := fun h ↦ hne (congrArg q h)
    have hlt_or : (q i : ℝ) < (q j : ℝ) ∨ (q j : ℝ) < (q i : ℝ) :=
      lt_or_gt_of_ne fun h ↦ hne (Subtype.ext h)
    have hi_pos : (0 : ℝ) < q i :=
      lt_of_le_of_ne (q i).property.1 (fun h ↦ hi0 (Subtype.ext h.symm))
    have hj_pos : (0 : ℝ) < q j :=
      lt_of_le_of_ne (q j).property.1 (fun h ↦ hj0 (Subtype.ext h.symm))
    have hi_lt1 : (q i : ℝ) < 1 := lt_of_le_of_ne (q i).property.2 (fun h ↦ hi1 (Subtype.ext h))
    have hj_lt1 : (q j : ℝ) < 1 := lt_of_le_of_ne (q j).property.2 (fun h ↦ hj1 (Subtype.ext h))
    rcases hlt_or with h | h
    · exact haux i j hij hi_pos h hj_lt1
    · exact haux j i hij.symm hj_pos h hi_lt1
  intro i' j' hij' hi'_pos hi'_lt_j' hj'_lt1
  let δ : ℝ := min (q i' : ℝ) (1 - (q j' : ℝ))
  have hδ_pos : 0 < δ := lt_min hi'_pos (sub_pos.mpr hj'_lt1)
  let u₀ : unitInterval := ⟨((q i' : ℝ) + (q j' : ℝ)) / 2,
    by linarith [(q i').property.1, (q j').property.1], by linarith [(q i').property.2,
      (q j').property.2]⟩
  let u₁ : unitInterval := ⟨(q i' : ℝ) - δ, sub_nonneg.mpr (min_le_left _ _),
    by linarith [(q i').property.2, hδ_pos]⟩
  let v₁ : unitInterval := ⟨(q j' : ℝ) + δ, by linarith [(q j').property.1, hδ_pos],
    by linarith [min_le_right (q i' : ℝ) (1 - (q j' : ℝ))]⟩
  have hsum_upd (u v : unitInterval) (huv : (u : ℝ) + (v : ℝ) = (q i' : ℝ) + (q j' : ℝ)) :
      ∑ l, ((Function.update (Function.update q i' u) j' v) l : ℝ) = μ₀ := by
    have hi_mem : i' ∈ Finset.univ.erase j' := Finset.mem_erase.mpr ⟨hij', Finset.mem_univ i'⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j'), ← Finset.add_sum_erase _ _ hi_mem]
    simp only [Function.update_self, Function.update_of_ne hij']
    have hcongr : ∑ l ∈ (Finset.univ.erase j').erase i',
        ((Function.update (Function.update q i' u) j' v) l : ℝ) =
        ∑ l ∈ (Finset.univ.erase j').erase i', (q l : ℝ) := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      simp only [Finset.mem_erase] at hl
      simp [Function.update_of_ne hl.2.1, Function.update_of_ne hl.1]
    rw [hcongr, ← hqS]
    conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j'),
      ← Finset.add_sum_erase _ _ hi_mem]
    linarith
  have hq_mid_S := hsum_upd u₀ u₀ (by simp [u₀])
  have hq_ext_S := hsum_upd u₁ v₁ (by simp [u₁, v₁])
  let ν := poissonBinomialMeasure (fun l : {l : Fin n // l ≠ i' ∧ l ≠ j'} ↦ q l.val)
  let C₁ : ℝ := ν.real (Set.Ici (m - 2)) - 2 * ν.real (Set.Ici (m - 1)) + ν.real (Set.Ici m)
  have hq_self : q = Function.update (Function.update q i' (q i')) j' (q j') := by
    funext l
    by_cases hlj : l = j'
    · subst hlj; simp
    · by_cases hli : l = i'
      · subst hli; simp [Function.update_of_ne hlj]
      · simp [Function.update_of_ne hlj]
  have hF_diff (u v : unitInterval) (huv : (u : ℝ) + (v : ℝ) = (q i' : ℝ) + (q j' : ℝ)) :
      (poissonBinomialMeasure (Function.update (Function.update q i' u) j' v)).real (Set.Ici m) -
        (poissonBinomialMeasure q).real (Set.Ici m) =
        C₁ * ((u : ℝ) * (v : ℝ) - (q i' : ℝ) * (q j' : ℝ)) := by
    have h1 := poissonBinomialMeasure_real_Ici_update_two (m := m) q hij' u v
    have h2 := poissonBinomialMeasure_real_Ici_update_two (m := m) q hij' (q i') (q j')
    rw [← hq_self] at h2
    dsimp [ν, C₁] at h1 h2 ⊢
    rw [h1, h2, huv]; ring
  have hmid_prod : (q i' : ℝ) * (q j' : ℝ) < (u₀ : ℝ) * (u₀ : ℝ) := by
    dsimp [u₀]; have := sq_pos_of_ne_zero (sub_ne_zero.mpr hi'_lt_j'.ne'); linarith
  have hext_prod : (u₁ : ℝ) * (v₁ : ℝ) < (q i' : ℝ) * (q j' : ℝ) := by
    dsimp [u₁, v₁]; nlinarith
  have hC1_ge : 0 ≤ C₁ * ((u₀ : ℝ) * (u₀ : ℝ) - (q i' : ℝ) * (q j' : ℝ)) := by
    rw [← hF_diff u₀ u₀ (by simp [u₀])]
    exact sub_nonneg.mpr (hq_min _ hq_mid_S)
  have hC1_le : 0 ≤ C₁ * ((u₁ : ℝ) * (v₁ : ℝ) - (q i' : ℝ) * (q j' : ℝ)) := by
    rw [← hF_diff u₁ v₁ (by simp [u₁, v₁])]
    exact sub_nonneg.mpr (hq_min _ hq_ext_S)
  have hC1_zero : C₁ = 0 := by
    rcases lt_trichotomy C₁ 0 with hneg | hzero | hpos
    · linarith [mul_neg_of_neg_of_pos hneg (sub_pos.mpr hmid_prod)]
    · exact hzero
    · linarith [mul_neg_of_pos_of_neg hpos (sub_neg.mpr hext_prod)]
  have hF_ext_eq :
      (poissonBinomialMeasure (Function.update (Function.update q i' u₁) j' v₁)).real (Set.Ici m) =
        (poissonBinomialMeasure q).real (Set.Ici m) := by
    have hdiff := hF_diff u₁ v₁ (by simp [u₁, v₁])
    rw [hC1_zero, zero_mul, sub_eq_zero] at hdiff
    exact hdiff
  have hG_inc : ∑ l, (q l : ℝ) ^ 2 <
      ∑ l, ((Function.update (Function.update q i' u₁) j' v₁) l : ℝ) ^ 2 := by
    have hi_mem : i' ∈ Finset.univ.erase j' := Finset.mem_erase.mpr ⟨hij', Finset.mem_univ i'⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j'), ← Finset.add_sum_erase _ _ hi_mem,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j'), ← Finset.add_sum_erase _ _ hi_mem]
    simp only [Function.update_self, Function.update_of_ne hij']
    have hcongr : ∑ l ∈ (Finset.univ.erase j').erase i',
        ((Function.update (Function.update q i' u₁) j' v₁) l : ℝ) ^ 2 =
        ∑ l ∈ (Finset.univ.erase j').erase i', (q l : ℝ) ^ 2 := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      simp only [Finset.mem_erase] at hl
      simp [Function.update_of_ne hl.2.1, Function.update_of_ne hl.1]
    rw [hcongr]
    have huv_sq : (u₁ : ℝ) ^ 2 + (v₁ : ℝ) ^ 2 - ((q i' : ℝ) ^ 2 + (q j' : ℝ) ^ 2) =
        2 * ((q i' : ℝ) * (q j' : ℝ) - (u₁ : ℝ) * (v₁ : ℝ)) := by dsimp [u₁, v₁]; ring
    linarith
  exact absurd (hq_max _ hq_ext_S hF_ext_eq) (not_le_of_gt hG_inc)

/-- **Samuels–Jogdeo Poisson–Binomial median theorem**: for `p : Fin n → unitInterval` and
`m : ℕ`, if `(m : ℝ) ≤ ∑ i, (p i : ℝ)`, then
`(1 / 2 : ℝ) ≤ (poissonBinomialMeasure p).real (Set.Ici m)`. -/
theorem one_half_le_poissonBinomialMeasure_real_Ici {n m : ℕ} (p : Fin n → unitInterval)
    (hm : (m : ℝ) ≤ ∑ i, (p i : ℝ)) :
    (1 / 2 : ℝ) ≤ (poissonBinomialMeasure p).real (Set.Ici m) := by
  classical
  let μ₀ : ℝ := ∑ i, (p i : ℝ)
  let F : (Fin n → unitInterval) → ℝ := fun q ↦ (poissonBinomialMeasure q).real (Set.Ici m)
  let G : (Fin n → unitInterval) → ℝ := fun q ↦ ∑ i, (q i : ℝ) ^ 2
  let S : Set (Fin n → unitInterval) := {q | ∑ i, (q i : ℝ) = μ₀}
  have hF_cont : Continuous F := continuous_poissonBinomialMeasure_real_Ici n m
  have hG_cont : Continuous G := continuous_finsetSum _ fun i _ ↦
    (continuous_subtypeVal.comp (continuous_apply i)).pow 2
  have hS_closed : IsClosed S := isClosed_eq
    (continuous_finsetSum _ fun i _ ↦ continuous_subtypeVal.comp (continuous_apply i))
    continuous_const
  obtain ⟨q₀, hq₀S, hq₀_min⟩ := hS_closed.isCompact.exists_isMinOn ⟨p, rfl⟩ hF_cont.continuousOn
  let M : Set (Fin n → unitInterval) := {q ∈ S | F q = F q₀}
  have hM_closed : IsClosed M := hS_closed.inter (isClosed_eq hF_cont continuous_const)
  obtain ⟨q, hqM, hq_max⟩ := hM_closed.isCompact.exists_isMaxOn ⟨q₀, hq₀S, rfl⟩ hG_cont.continuousOn
  have hqS : q ∈ S := hqM.1
  have hq_min : ∀ r : Fin n → unitInterval, ∑ i, (r i : ℝ) = μ₀ → F q ≤ F r := fun r hr ↦ by
    have h0 := hq₀_min hr
    change F q₀ ≤ F r at h0
    rw [← hqM.2] at h0
    exact h0
  have hconst_interior : ∀ {i j : Fin n},
      q i ≠ 0 → q i ≠ 1 → q j ≠ 0 → q j ≠ 1 → q i = q j :=
    fun {i j} hi0 hi1 hj0 hj1 ↦ poissonBinomial_min_const_interior hqS hq_min
      (fun r hr1 hr2 ↦ hq_max ⟨hr1, hr2.trans hqM.2⟩) hi0 hi1 hj0 hj1
  refine le_trans ?_ (hq_min p rfl)
  let S₂ := Finset.univ.filter fun i : Fin n ↦ q i ≠ 0 ∧ q i ≠ 1
  let S₁ := Finset.univ.filter fun i : Fin n ↦ q i = 1
  have hs1 : ∑ i ∈ S₁, (q i : ℝ) = S₁.card := by
    have heq : ∀ i ∈ S₁, (q i : ℝ) = 1 := fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]; simp
    rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul, mul_one]
  by_cases hS2 : S₂.Nonempty
  · obtain ⟨i₀, hi₀⟩ := hS2
    have hi₀_prop : q i₀ ≠ 0 ∧ q i₀ ≠ 1 := (Finset.mem_filter.mp hi₀).2
    have hsplit_all : ∀ i : Fin n, q i = 0 ∨ q i = 1 ∨ q i = q i₀ := fun i ↦ by
      by_cases h0 : q i = 0
      · exact Or.inl h0
      · by_cases h1 : q i = 1
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (hconst_interior h0 h1 hi₀_prop.1 hi₀_prop.2))
    have hmean_q : ∑ i, (q i : ℝ) = (S₁.card : ℝ) + (S₂.card : ℝ) * (q i₀ : ℝ) := by
      have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun i hi1 hi2 ↦
        (Finset.mem_filter.mp hi2).2.2 (Finset.mem_filter.mp hi1).2
      rw [← Finset.sum_add_sum_compl (S₁ ∪ S₂), Finset.sum_union hdisj, hs1]
      have hs2 : ∑ i ∈ S₂, (q i : ℝ) = (S₂.card : ℝ) * (q i₀ : ℝ) := by
        have heq : ∀ i ∈ S₂, (q i : ℝ) = (q i₀ : ℝ) := fun i hi ↦ by
          have hp := (Finset.mem_filter.mp hi).2
          rw [hconst_interior hp.1 hp.2 hi₀_prop.1 hi₀_prop.2]
        rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul]
      have hs3 : ∑ i ∈ (S₁ ∪ S₂)ᶜ, (q i : ℝ) = 0 := Finset.sum_eq_zero fun i hi ↦ by
        simp only [S₁, S₂, Finset.mem_compl, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and, not_or, not_and, not_not] at hi
        rw [show q i = 0 by by_contra hne; exact hi.1 (hi.2 hne)]; rfl
      rw [hs2, hs3, add_zero]
    have hmean_ge : (m : ℝ) ≤ (S₁.card : ℝ) + (S₂.card : ℝ) * (q i₀ : ℝ) := by
      rw [← hmean_q, show ∑ i, (q i : ℝ) = μ₀ from hqS]; exact hm
    dsimp [F]; rw [poissonBinomialMeasure_eq_binomial_add_const q (q i₀) hsplit_all]
    by_cases hmS1 : m ≤ S₁.card
    · rw [Nat.sub_eq_zero_of_le hmS1, show Set.Ici (0 : ℕ) = Set.univ by ext; simp, probReal_univ]
      norm_num
    · have hS1_lt : S₁.card < m := lt_of_not_ge hmS1
      exact one_half_le_binomial_real_Ici (by rw [Nat.cast_sub hS1_lt.le]; linarith)
  · have hS2_empty : S₂ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS2
    have hsplit_all : ∀ i : Fin n, q i = 0 ∨ q i = 1 ∨ q i = 0 := fun i ↦ by
      by_cases h0 : q i = 0
      · exact Or.inl h0
      · by_cases h1 : q i = 1
        · exact Or.inr (Or.inl h1)
        · exact absurd (show i ∈ S₂ from Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0, h1⟩)
            (by rw [hS2_empty]; simp)
    have hmean_q : ∑ i, (q i : ℝ) = S₁.card := by
      rw [← Finset.sum_add_sum_compl S₁, hs1]
      have hs3 : ∑ i ∈ S₁ᶜ, (q i : ℝ) = 0 := Finset.sum_eq_zero fun i hi ↦ by
        simp only [S₁, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rcases hsplit_all i with h0 | h1 | h0 <;> [rw [h0]; exact absurd h1 hi; rw [h0]] <;> rfl
      rw [hs3, add_zero]
    have hm_le_S1 : m ≤ S₁.card := by
      exact_mod_cast (show (m : ℝ) ≤ S₁.card by
        rw [← hmean_q, show ∑ i, (q i : ℝ) = μ₀ from hqS]; exact hm)
    dsimp [F]
    rw [poissonBinomialMeasure_eq_binomial_add_const q 0 hsplit_all,
      show (Finset.univ.filter fun i : Fin n ↦ q i ≠ 0 ∧ q i ≠ 1).card = 0 by
        change S₂.card = 0; rw [hS2_empty, Finset.card_empty],
      Nat.sub_eq_zero_of_le hm_le_S1, show Set.Ici (0 : ℕ) = Set.univ by ext; simp, probReal_univ]
    norm_num

/-! ### Step 1: Hypergeometric as Poisson–Binomial via Rolle's theorem -/

private lemma multiset_sum_pos {m : Multiset ℝ} (hm : m ≠ 0) (hpos : ∀ x ∈ m, 0 < x) :
    0 < m.sum := by
  induction m using Multiset.induction_on with
  | empty => exact absurd rfl hm
  | cons a s ih =>
    rw [Multiset.sum_cons]
    have ha : 0 < a := hpos a (Multiset.mem_cons_self a s)
    by_cases hs : s = 0
    · subst hs; simpa using ha
    · exact add_pos ha (ih hs fun x hx ↦ hpos x (Multiset.mem_cons_of_mem hx))

private lemma splits_Icc_derivative {g : Polynomial ℝ} (hg0 : g ≠ 0) (hdeg : 1 ≤ g.natDegree)
    (hcard : Multiset.card g.roots = g.natDegree)
    (hroots : ∀ r ∈ g.roots, r ∈ Set.Icc (0 : ℝ) 1) :
    g.derivative ≠ 0 ∧ g.derivative.natDegree = g.natDegree - 1 ∧
      Multiset.card g.derivative.roots = g.derivative.natDegree ∧
      ∀ r ∈ g.derivative.roots, r ∈ Set.Icc (0 : ℝ) 1 := by
  have hdeg_pos : g.natDegree ≠ 0 := by omega
  have hcoeff_ne : g.derivative.coeff (g.natDegree - 1) ≠ 0 := by
    have hcast : ((g.natDegree - 1 : ℕ) : ℝ) + 1 = g.natDegree := by
      exact_mod_cast Nat.sub_add_cancel hdeg
    rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hdeg, Polynomial.coeff_natDegree, hcast]
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg0) (Nat.cast_ne_zero.mpr hdeg_pos)
  have hg'0 : g.derivative ≠ 0 := fun h ↦ hcoeff_ne (by simp [h])
  have hdeg' : g.derivative.natDegree = g.natDegree - 1 :=
    le_antisymm (Polynomial.natDegree_derivative_le g)
      (Polynomial.le_natDegree_of_ne_zero hcoeff_ne)
  have hcard' : Multiset.card g.derivative.roots = g.derivative.natDegree := by
    refine le_antisymm (Polynomial.card_roots' g.derivative) ?_
    have hle := Polynomial.card_roots_le_derivative g
    rw [hcard] at hle
    omega
  refine ⟨hg'0, hdeg', hcard', fun r hr ↦ ?_⟩
  by_contra hnot
  have hnot_root : r ∉ g.roots := fun hmem ↦ hnot (hroots r hmem)
  have heval_ne : g.eval r ≠ 0 := fun hev ↦ hnot_root ((Polynomial.mem_roots hg0).mpr hev)
  have hsplits : g.Splits := Polynomial.splits_iff_card_roots.mpr hcard
  have hsum := hsplits.eval_derivative_eq_eval_mul_sum heval_ne
  rw [(Polynomial.mem_roots hg'0).mp hr, zero_eq_mul] at hsum
  have hsum0 : (g.roots.map fun z ↦ 1 / (r - z)).sum = 0 := hsum.resolve_left heval_ne
  have hroots_ne : g.roots ≠ 0 := fun h0 ↦ by rw [h0, Multiset.card_zero] at hcard; omega
  simp only [Set.mem_Icc, not_and_or, not_le] at hnot
  rcases hnot with hr0 | hr1
  · have hpos : 0 < (g.roots.map fun z ↦ -(1 / (r - z))).sum :=
      multiset_sum_pos (by simp [hroots_ne]) fun y hy ↦ by
        obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hy
        have hz0 : 0 ≤ z := (hroots z hz).1
        linarith [one_div_neg.mpr (show r - z < 0 by linarith)]
    have hneg_sum : (g.roots.map fun z ↦ -(1 / (r - z))).sum =
        -(g.roots.map fun z ↦ 1 / (r - z)).sum := by
      induction g.roots using Multiset.induction_on with
      | empty => simp
      | cons z s ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih]; ring
    linarith
  · have hpos : 0 < (g.roots.map fun z ↦ 1 / (r - z)).sum :=
      multiset_sum_pos (by simp [hroots_ne]) fun y hy ↦ by
        obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hy
        have hz1 : z ≤ 1 := (hroots z hz).2
        exact one_div_pos.mpr (by linarith)
    linarith

private lemma iterate_derivative_splits_Icc {N K n : ℕ} (hK : K ≤ N) (hn : n ≤ N) :
    let f : Polynomial ℝ := Polynomial.X ^ K * (Polynomial.X - 1) ^ (N - K)
    let g := Polynomial.derivative^[n] f
    g ≠ 0 ∧ g.natDegree = N - n ∧ Multiset.card g.roots = g.natDegree ∧
      ∀ r ∈ g.roots, r ∈ Set.Icc (0 : ℝ) 1 := by
  intro f
  have hC1 : (Polynomial.X - 1 : Polynomial ℝ) = Polynomial.X - Polynomial.C (1 : ℝ) := by simp
  have hxK : (Polynomial.X : Polynomial ℝ) ^ K ≠ 0 :=
    pow_ne_zero K (Polynomial.X_ne_zero : (Polynomial.X : Polynomial ℝ) ≠ 0)
  have hxNK : (Polynomial.X - Polynomial.C (1 : ℝ)) ^ (N - K) ≠ 0 :=
    pow_ne_zero (N - K) (Polynomial.X_sub_C_ne_zero (1 : ℝ))
  have hf_monic : f.Monic :=
    (Polynomial.monic_X_pow K).mul ((Polynomial.monic_X_sub_C (1 : ℝ)).pow (N - K))
  have hf0 : f ≠ 0 := hf_monic.ne_zero
  have hf_deg : f.natDegree = N := by
    dsimp [f]
    rw [hC1, Polynomial.natDegree_mul hxK hxNK, Polynomial.natDegree_X_pow,
      (Polynomial.monic_X_sub_C (1 : ℝ)).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    omega
  have hf_roots : f.roots = Multiset.replicate K (0 : ℝ) + Multiset.replicate (N - K) (1 : ℝ) := by
    dsimp [f]
    rw [hC1, Polynomial.roots_mul (mul_ne_zero hxK hxNK), Polynomial.roots_X_pow,
      Polynomial.roots_pow, Polynomial.roots_X_sub_C]
    simp only [← Multiset.nsmul_singleton]
  have hf_card : Multiset.card f.roots = f.natDegree := by
    rw [hf_roots, Multiset.card_add, Multiset.card_replicate, Multiset.card_replicate, hf_deg]
    omega
  have hf_in : ∀ r ∈ f.roots, r ∈ Set.Icc (0 : ℝ) 1 := by
    intro r hr
    rw [hf_roots, Multiset.mem_add, Multiset.mem_replicate, Multiset.mem_replicate] at hr
    rcases hr with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
  induction n with
  | zero => exact ⟨hf0, hf_deg, hf_card, hf_in⟩
  | succ k ih =>
    obtain ⟨hk0, hk_deg, hk_card, hk_in⟩ := ih (Nat.le_of_succ_le hn)
    have hk_ge : 1 ≤ (Polynomial.derivative^[k] f).natDegree := by omega
    obtain ⟨h0, hdeg, hcard, hin⟩ := splits_Icc_derivative hk0 hk_ge hk_card hk_in
    rw [Function.iterate_succ_apply']
    exact ⟨h0, by omega, hcard, hin⟩

private lemma poly_eval_eq_of_eqOn_Ioo {P Q : Polynomial ℝ}
    (h : Set.EqOn (fun z ↦ P.eval z) (fun z ↦ Q.eval z) (Set.Ioo 0 1)) :
    P = Q := by
  apply Polynomial.funext
  have hinf : (Set.Ioo (0 : ℝ) 1).Infinite := Set.Ioo_infinite zero_lt_one
  have heq : P - Q = 0 := by
    by_contra hne
    have hsub : Set.Ioo (0 : ℝ) 1 ⊆ ((P - Q).roots.toFinset : Set ℝ) := fun z hz ↦ by
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot,
        Polynomial.eval_sub, sub_eq_zero]
      exact h hz
    exact hinf ((P - Q).roots.toFinset.finite_toSet.subset hsub)
  intro x
  simpa [sub_eq_zero] using congrArg (fun p : Polynomial ℝ ↦ p.eval x) heq

private lemma hypergeometric_derivative_leibniz (N K n : ℕ) (x : ℝ) :
    (Polynomial.derivative^[n]
      ((Polynomial.X : Polynomial ℝ) ^ K * (Polynomial.X - 1) ^ (N - K))).eval x =
      (n.factorial : ℝ) * ∑ k ∈ Finset.range (n + 1),
        (K.choose k : ℝ) * ((N - K).choose (n - k) : ℝ) *
          x ^ (K - k) * (x - 1) ^ (N - K - (n - k)) := by
  rw [Polynomial.iterate_derivative_mul (n := n)
      ((Polynomial.X : Polynomial ℝ) ^ K) ((Polynomial.X - 1 : Polynomial ℝ) ^ (N - K)),
    ← Polynomial.coe_evalRingHom, map_sum]
  have hreflect :
      ∑ k ∈ Finset.range (n + 1),
          Polynomial.eval x
            (n.choose k •
              ((Polynomial.derivative^[n - k] ((Polynomial.X : Polynomial ℝ) ^ K)) *
                (Polynomial.derivative^[k] ((Polynomial.X - 1 : Polynomial ℝ) ^ (N - K))))) =
        ∑ k ∈ Finset.range (n + 1),
          (n.factorial : ℝ) * ((K.choose (n - k) : ℝ) * ((N - K).choose k : ℝ) *
            x ^ (K - (n - k)) * (x - 1) ^ (N - K - k)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Polynomial.eval_smul, nsmul_eq_mul, Polynomial.eval_mul]
    have hd1 : (Polynomial.derivative^[n - k] (Polynomial.X ^ K : Polynomial ℝ)).eval x =
        (K.descFactorial (n - k) : ℝ) * x ^ (K - (n - k)) := by
      have hdx := Polynomial.iterate_derivative_X_sub_pow K (n - k) (0 : ℝ)
      simp only [map_zero, sub_zero] at hdx
      rw [hdx, Polynomial.eval_smul, nsmul_eq_mul, Polynomial.eval_pow, Polynomial.eval_X]
    have hd2 : (Polynomial.derivative^[k] ((Polynomial.X - 1 : Polynomial ℝ) ^ (N - K))).eval x =
        ((N - K).descFactorial k : ℝ) * (x - 1) ^ (N - K - k) := by
      have hdx := Polynomial.iterate_derivative_X_sub_pow (N - K) k (1 : ℝ)
      simp only [Polynomial.C_1] at hdx
      rw [hdx, Polynomial.eval_smul, nsmul_eq_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_one]
    rw [hd1, hd2]
    have hcomb : n.choose k * K.descFactorial (n - k) * (N - K).descFactorial k =
        n.factorial * K.choose (n - k) * (N - K).choose k := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
      have hfac := Nat.choose_mul_factorial_mul_factorial hkn
      calc n.choose k * ((n - k).factorial * K.choose (n - k)) * (k.factorial * (N - K).choose k) =
            (n.choose k * k.factorial * (n - k).factorial) *
              (K.choose (n - k) * (N - K).choose k) := by ring
        _ = n.factorial * K.choose (n - k) * (N - K).choose k := by rw [hfac]; ring
    have hcombR : (n.choose k : ℝ) * (K.descFactorial (n - k) : ℝ) *
          ((N - K).descFactorial k : ℝ) =
        (n.factorial : ℝ) * (K.choose (n - k) : ℝ) * ((N - K).choose k : ℝ) := by
      exact_mod_cast hcomb
    calc (n.choose k : ℝ) * ((K.descFactorial (n - k) : ℝ) * x ^ (K - (n - k)) *
          (((N - K).descFactorial k : ℝ) * (x - 1) ^ (N - K - k))) =
        ((n.choose k : ℝ) * (K.descFactorial (n - k) : ℝ) * ((N - K).descFactorial k : ℝ)) *
          x ^ (K - (n - k)) * (x - 1) ^ (N - K - k) := by ring
      _ = (n.factorial : ℝ) * ((K.choose (n - k) : ℝ) * ((N - K).choose k : ℝ) *
          x ^ (K - (n - k)) * (x - 1) ^ (N - K - k)) := by rw [hcombR]; ring
  simp_rw [Polynomial.coe_evalRingHom]
  rw [show n.succ = n + 1 from rfl, hreflect, ← Finset.mul_sum]
  congr 1
  rw [← Finset.sum_range_reflect (fun k ↦ (K.choose k : ℝ) * ((N - K).choose (n - k) : ℝ) *
      x ^ (K - k) * (x - 1) ^ (N - K - (n - k))) (n + 1)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Nat.add_sub_cancel, Nat.sub_sub_self hkn]

private lemma hypergeometric_pgf_eval_div {N K n : ℕ} (hK : K ≤ N) (hn : n ≤ N)
    {z : ℝ} (hz : z ∈ Set.Ioo 0 1) :
    let x : ℝ := 1 / (1 - z)
    let g := Polynomial.derivative^[n]
      ((Polynomial.X : Polynomial ℝ) ^ K * (Polynomial.X - 1) ^ (N - K))
    ∑ k ∈ Finset.range (n + 1),
        ((K.choose k : ℝ) * ((N - K).choose (n - k) : ℝ) / (N.choose n : ℝ)) * z ^ k =
      g.eval x / ((n.factorial : ℝ) * (N.choose n : ℝ) *
        x ^ (K : ℤ) * (x - 1) ^ ((N - K : ℤ) - n)) := by
  intro x g
  have h1mz_pos : 0 < 1 - z := sub_pos.mpr hz.2
  have hx_gt1 : 1 < x := (one_lt_div h1mz_pos).mpr (by linarith [hz.1])
  have hx_pos : 0 < x := zero_lt_one.trans hx_gt1
  have hxm1_pos : 0 < x - 1 := sub_pos.mpr hx_gt1
  have hxm1_div_x : (x - 1) / x = z := by dsimp [x]; field_simp [h1mz_pos.ne']; ring
  have hchooseN : (N.choose n : ℝ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero hn
  have hnfac : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (K.choose k : ℝ) * ((N - K).choose (n - k) : ℝ) *
        x ^ (K - k) * (x - 1) ^ (N - K - (n - k)) /
          (x ^ (K : ℤ) * (x - 1) ^ ((N - K : ℤ) - n)) =
      (K.choose k : ℝ) * ((N - K).choose (n - k) : ℝ) * z ^ k := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hkK : k ≤ K
    · by_cases hnkNK : n - k ≤ N - K
      · have hzpow1 : x ^ (K - k) / x ^ (K : ℤ) = x ^ (-(k : ℤ)) := by
          rw [← zpow_natCast x (K - k), ← zpow_sub₀ hx_pos.ne']; congr 1; omega
        have hzpow2 : (x - 1) ^ (N - K - (n - k)) / (x - 1) ^ ((N - K : ℤ) - n) =
            (x - 1) ^ (k : ℤ) := by
          rw [← zpow_natCast (x - 1) (N - K - (n - k)), ← zpow_sub₀ hxm1_pos.ne']; congr 1; omega
        have hpow_z : x ^ (-(k : ℤ)) * (x - 1) ^ (k : ℤ) = z ^ k := by
          rw [zpow_neg, zpow_natCast, zpow_natCast, inv_mul_eq_div, ← div_pow, hxm1_div_x]
        calc
          (K.choose k : ℝ) * ((N - K).choose (n - k) : ℝ) *
              x ^ (K - k) * (x - 1) ^ (N - K - (n - k)) /
                (x ^ (K : ℤ) * (x - 1) ^ ((N - K : ℤ) - n)) =
            (K.choose k : ℝ) * ((N - K).choose (n - k) : ℝ) *
              ((x ^ (K - k) / x ^ (K : ℤ)) *
                ((x - 1) ^ (N - K - (n - k)) / (x - 1) ^ ((N - K : ℤ) - n))) := by ring
          _ = (K.choose k : ℝ) * ((N - K).choose (n - k) : ℝ) * z ^ k := by
              rw [hzpow1, hzpow2, hpow_z]
      · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hnkNK)]
    · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hkK)]
  rw [show g.eval x = (n.factorial : ℝ) * ∑ k ∈ Finset.range (n + 1),
      (K.choose k : ℝ) * ((N - K).choose (n - k) : ℝ) * x ^ (K - k) * (x - 1) ^ (N - K - (n - k))
    from hypergeometric_derivative_leibniz N K n x]
  calc
    ∑ k ∈ Finset.range (n + 1),
        ((K.choose k : ℝ) * ((N - K).choose (n - k) : ℝ) / (N.choose n : ℝ)) * z ^ k =
      (∑ k ∈ Finset.range (n + 1),
        (K.choose k : ℝ) * ((N - K).choose (n - k) : ℝ) * z ^ k) / (N.choose n : ℝ) := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = (∑ k ∈ Finset.range (n + 1),
          (K.choose k : ℝ) * ((N - K).choose (n - k) : ℝ) *
            x ^ (K - k) * (x - 1) ^ (N - K - (n - k)) /
              (x ^ (K : ℤ) * (x - 1) ^ ((N - K : ℤ) - n))) / (N.choose n : ℝ) := by
      congr 1; exact (Finset.sum_congr rfl hterm).symm
    _ = _ := by rw [← Finset.sum_div]; field_simp [hnfac, hchooseN]

private lemma hypergeometric_pgf_poly_eqOn_Ioo {N K n : ℕ} (hK : K ≤ N) (hn : n ≤ N)
    {h : Polynomial ℝ}
    (hg_eq : Polynomial.derivative^[n]
      ((Polynomial.X : Polynomial ℝ) ^ K * (Polynomial.X - 1) ^ (N - K)) =
      Polynomial.X ^ (K - n) * (Polynomial.X - 1) ^ (N - K - n) * h)
    (hh_card : Multiset.card h.roots = h.natDegree)
    (hh_deg : h.natDegree + (K - n) + (N - K - n) = N - n)
    {p : Fin n → unitInterval}
    (hprod_p : ∀ z : ℝ, ∏ i : Fin n, (1 - (p i : ℝ) + (p i : ℝ) * z) =
      ((h.roots + Multiset.replicate (n - min (N - K) n) 1).map
        fun r ↦ 1 - r + r * z).prod) :
    Set.EqOn
      (fun z ↦ (∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((K.choose k : ℝ) * ((N - K).choose (n - k) : ℝ) / (N.choose n : ℝ)) *
          Polynomial.X ^ k).eval z)
      (fun z ↦ (Polynomial.C (h.leadingCoeff / ((n.factorial : ℝ) * (N.choose n : ℝ))) *
        ∏ i : Fin n, (Polynomial.C (1 - (p i : ℝ)) + Polynomial.C (p i : ℝ) * Polynomial.X)).eval z)
      (Set.Ioo 0 1) := by
  classical
  intro z hz
  let a : ℕ := K - n
  let b : ℕ := N - K - n
  let d₁ : ℕ := n - min (N - K) n
  let s_roots : Multiset ℝ := h.roots + Multiset.replicate d₁ 1
  let x : ℝ := 1 / (1 - z)
  have h1mz_pos : 0 < 1 - z := sub_pos.mpr hz.2
  have hx_gt1 : 1 < x := (one_lt_div h1mz_pos).mpr (by linarith [hz.1])
  have hx_pos : 0 < x := zero_lt_one.trans hx_gt1
  have hxm1_pos : 0 < x - 1 := sub_pos.mpr hx_gt1
  have hxm1_div_x : (x - 1) / x = z := by dsimp [x]; field_simp [h1mz_pos.ne']; ring
  have h1_div_x : 1 / x = 1 - z := by dsimp [x]; rw [one_div_one_div]
  have hh_prod : h = Polynomial.C h.leadingCoeff *
      (h.roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod :=
    (Polynomial.splits_iff_card_roots.mpr hh_card).eq_prod_roots
  have hg_rhs :
      (∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((K.choose k : ℝ) * ((N - K).choose (n - k) : ℝ) / (N.choose n : ℝ)) *
          Polynomial.X ^ k).eval z =
        (Polynomial.derivative^[n]
          ((Polynomial.X : Polynomial ℝ) ^ K * (Polynomial.X - 1) ^ (N - K))).eval x /
            ((n.factorial : ℝ) * (N.choose n : ℝ) *
              x ^ (K : ℤ) * (x - 1) ^ ((N - K : ℤ) - n)) := by
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    exact hypergeometric_pgf_eval_div hK hn hz
  have hgeval :
      (Polynomial.derivative^[n]
        ((Polynomial.X : Polynomial ℝ) ^ K * (Polynomial.X - 1) ^ (N - K))).eval x =
        x ^ a * (x - 1) ^ b * h.leadingCoeff * (h.roots.map fun r ↦ x - r).prod := by
    conv_lhs => rw [hg_eq, hh_prod]
    dsimp only [a, b]
    simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_multiset_prod, mul_assoc]
  have hP_pb :
      (∏ i : Fin n, (Polynomial.C (1 - (p i : ℝ)) + Polynomial.C (p i : ℝ) * Polynomial.X)).eval z =
        (s_roots.map fun r ↦ 1 - r + r * z).prod := by
    rw [Polynomial.eval_prod]
    simp_rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    exact hprod_p z
  have hfactor (r : ℝ) : (x - r) / x = 1 - r + r * z := by
    calc (x - r) / x = 1 - r * (1 / x) := by field_simp [hx_pos.ne']
      _ = 1 - r * (1 - z) := by rw [h1_div_x]
      _ = 1 - r + r * z := by ring
  have h1_prod : (h.roots.map fun r ↦ x - r).prod / x ^ (Multiset.card h.roots) =
      (h.roots.map fun r ↦ 1 - r + r * z).prod := by
    rw [div_eq_iff (pow_ne_zero _ hx_pos.ne')]
    have hmap_eq : (h.roots.map fun r ↦ x - r) = h.roots.map fun r ↦ (1 - r + r * z) * x :=
      Multiset.map_congr rfl fun r _ ↦ by rw [← hfactor r, div_mul_cancel₀ _ hx_pos.ne']
    rw [hmap_eq]
    induction h.roots using Multiset.induction_on with
    | empty => simp
    | cons r s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ]
      rw [ih]; ring
  have h2_prod : (x - 1) ^ d₁ / x ^ d₁ =
      ((Multiset.replicate d₁ (1 : ℝ)).map fun r ↦ 1 - r + r * z).prod := by
    rw [← div_pow, hxm1_div_x]; simp [Multiset.map_replicate, Multiset.prod_replicate]
  have hprod_div : (h.roots.map fun r ↦ x - r).prod * (x - 1) ^ d₁ / x ^ (min K n) =
      (s_roots.map fun r ↦ 1 - r + r * z).prod := by
    rw [show min K n = Multiset.card h.roots + d₁ by rw [hh_card]; omega, pow_add]
    dsimp only [s_roots]
    rw [Multiset.map_add, Multiset.prod_add, ← h1_prod, ← h2_prod]
    ring
  have hzpow_xa : x ^ a / x ^ (K : ℤ) = (x ^ (min K n))⁻¹ := by
    rw [← zpow_natCast x a, ← zpow_sub₀ hx_pos.ne', ← zpow_natCast x (min K n), ← zpow_neg]
    congr 1; omega
  have hzpow_xb : (x - 1) ^ b / (x - 1) ^ ((N - K : ℤ) - n) = (x - 1) ^ d₁ := by
    rw [← zpow_natCast (x - 1) b, ← zpow_sub₀ hxm1_pos.ne', ← zpow_natCast (x - 1) d₁]
    congr 1; omega
  dsimp only
  rw [hg_rhs, Polynomial.eval_mul, Polynomial.eval_C, hP_pb, hgeval, ← hprod_div]
  calc
    x ^ a * (x - 1) ^ b * h.leadingCoeff * (h.roots.map fun r ↦ x - r).prod /
        ((n.factorial : ℝ) * (N.choose n : ℝ) * x ^ (K : ℤ) * (x - 1) ^ ((N - K : ℤ) - n)) =
      (h.leadingCoeff / ((n.factorial : ℝ) * (N.choose n : ℝ))) *
        ((x ^ a / x ^ (K : ℤ)) * ((x - 1) ^ b / (x - 1) ^ ((N - K : ℤ) - n)) *
          (h.roots.map fun r ↦ x - r).prod) := by
      rw [← zpow_natCast x a, ← zpow_natCast (x - 1) b]
      have hzx : x ^ (K : ℤ) ≠ 0 := zpow_ne_zero _ hx_pos.ne'
      have hzx1 : (x - 1) ^ ((N - K : ℤ) - n) ≠ 0 := zpow_ne_zero _ hxm1_pos.ne'
      field_simp
    _ = (h.leadingCoeff / ((n.factorial : ℝ) * (N.choose n : ℝ))) *
        ((h.roots.map fun r ↦ x - r).prod * (x - 1) ^ d₁ / x ^ min K n) := by
      rw [hzpow_xa, hzpow_xb]; ring

/-- Every valid hypergeometric law is a Poisson–Binomial law on `Fin n`. -/
theorem exists_poissonBinomialMeasure_eq_hypergeometricMeasure {N K n : ℕ}
    (hK : K ≤ N) (hn : n ≤ N) :
    ∃ p : Fin n → unitInterval, hypergeometricMeasure N K n = poissonBinomialMeasure p := by
  classical
  let f : Polynomial ℝ := Polynomial.X ^ K * (Polynomial.X - 1) ^ (N - K)
  let g := Polynomial.derivative^[n] f
  obtain ⟨hg0, hg_deg, hg_card, hg_in⟩ := iterate_derivative_splits_Icc hK hn
  let a : ℕ := K - n
  let b : ℕ := N - K - n
  have hdvd_a : Polynomial.X ^ a ∣ g := by
    simpa [a] using Polynomial.pow_sub_dvd_iterate_derivative_of_pow_dvd n
      (dvd_mul_right (Polynomial.X ^ K) ((Polynomial.X - 1 : Polynomial ℝ) ^ (N - K)))
  have hdvd_b : (Polynomial.X - 1) ^ b ∣ g := by
    simpa [b] using Polynomial.pow_sub_dvd_iterate_derivative_of_pow_dvd n
      (dvd_mul_left ((Polynomial.X - 1 : Polynomial ℝ) ^ (N - K)) (Polynomial.X ^ K))
  have hcop1 : IsCoprime (Polynomial.X : Polynomial ℝ) (Polynomial.X - 1) := ⟨1, -1, by ring⟩
  have hcop : IsCoprime (Polynomial.X ^ a) ((Polynomial.X - 1 : Polynomial ℝ) ^ b) :=
    hcop1.pow_left.pow_right
  obtain ⟨h, hg_eq⟩ := hcop.mul_dvd hdvd_a hdvd_b
  have hh0 : h ≠ 0 := fun hh ↦ hg0 (by rw [hh, mul_zero] at hg_eq; exact hg_eq)
  have hx_a_ne : (Polynomial.X : Polynomial ℝ) ^ a ≠ 0 :=
    pow_ne_zero a (Polynomial.X_ne_zero : (Polynomial.X : Polynomial ℝ) ≠ 0)
  have hx_b_ne : (Polynomial.X - 1 : Polynomial ℝ) ^ b ≠ 0 := by
    rw [show (Polynomial.X - 1 : Polynomial ℝ) = Polynomial.X - Polynomial.C 1 by simp]
    exact pow_ne_zero b (Polynomial.X_sub_C_ne_zero (1 : ℝ))
  have hh_deg : h.natDegree + a + b = N - n := by
    have hdeg1 : g.natDegree =
        (Polynomial.X ^ a * (Polynomial.X - 1 : Polynomial ℝ) ^ b).natDegree + h.natDegree := by
      rw [hg_eq, Polynomial.natDegree_mul (mul_ne_zero hx_a_ne hx_b_ne) hh0]
    have hdeg2 : (Polynomial.X ^ a * (Polynomial.X - 1 : Polynomial ℝ) ^ b).natDegree = a + b := by
      rw [Polynomial.natDegree_mul hx_a_ne hx_b_ne, Polynomial.natDegree_X_pow,
        show (Polynomial.X - 1 : Polynomial ℝ) = Polynomial.X - Polynomial.C 1 by simp,
        (Polynomial.monic_X_sub_C (1 : ℝ)).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    rw [hg_deg, hdeg2] at hdeg1
    omega
  have hg_roots :
      g.roots = Multiset.replicate a (0 : ℝ) + Multiset.replicate b (1 : ℝ) + h.roots := by
    rw [hg_eq, Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hx_a_ne hx_b_ne) hh0),
      Polynomial.roots_mul (mul_ne_zero hx_a_ne hx_b_ne), Polynomial.roots_X_pow,
      show (Polynomial.X - 1 : Polynomial ℝ) = Polynomial.X - Polynomial.C 1 by simp,
      Polynomial.roots_pow, Polynomial.roots_X_sub_C]
    simp only [← Multiset.nsmul_singleton]
  have hh_card : Multiset.card h.roots = h.natDegree := by
    have hc := congrArg Multiset.card hg_roots
    rw [hg_card, Multiset.card_add, Multiset.card_add, Multiset.card_replicate,
      Multiset.card_replicate] at hc
    omega
  have hh_in : ∀ r ∈ h.roots, r ∈ Set.Icc (0 : ℝ) 1 := fun r hr ↦
    hg_in r (by rw [hg_roots, Multiset.mem_add]; exact Or.inr hr)
  let d₁ : ℕ := n - min (N - K) n
  let s_roots : Multiset ℝ := h.roots + Multiset.replicate d₁ 1
  have hs_in : ∀ r ∈ s_roots, r ∈ Set.Icc (0 : ℝ) 1 := fun r hr ↦ by
    dsimp only [s_roots] at hr
    rw [Multiset.mem_add, Multiset.mem_replicate] at hr
    rcases hr with hr | ⟨_, rfl⟩
    · exact hh_in r hr
    · exact ⟨zero_le_one, le_rfl⟩
  have hs_card_le : Multiset.card s_roots ≤ n := by
    dsimp only [s_roots]
    rw [Multiset.card_add, Multiset.card_replicate, hh_card]
    omega
  let L : List ℝ := s_roots.toList
  have hL_len : L.length ≤ n := by simpa [L] using hs_card_le
  have hL_in : ∀ r ∈ L, r ∈ Set.Icc (0 : ℝ) 1 := fun r hr ↦ hs_in r (Multiset.mem_toList.mp hr)
  let p : Fin n → unitInterval := fun i ↦
    if hi : (i : ℕ) < L.length then ⟨L[i], hL_in L[i] (List.getElem_mem hi)⟩ else 0
  refine ⟨p, ?_⟩
  have hprod_p (z : ℝ) : ∏ i : Fin n, (1 - (p i : ℝ) + (p i : ℝ) * z) =
      (s_roots.map fun r ↦ 1 - r + r * z).prod := by
    have hnot : ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ (i : ℕ) < L.length),
        (1 - (p i : ℝ) + (p i : ℝ) * z) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by simp [p, (Finset.mem_filter.mp hi).2]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ (i : ℕ) < L.length),
      hnot, mul_one]
    have hfilter_eq : ∏ i ∈ (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < L.length),
        (1 - (p i : ℝ) + (p i : ℝ) * z) = ∏ j : Fin L.length, (1 - L[j] + L[j] * z) :=
      Finset.prod_bij (fun (i : Fin n) hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun j _ ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt hL_len⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
        (fun i hi ↦ by simp [p, (Finset.mem_filter.mp hi).2])
    have hofFn : List.ofFn (fun j : Fin L.length ↦ 1 - L[j] + L[j] * z) =
        L.map (fun r ↦ 1 - r + r * z) :=
      List.ext_getElem (by simp) fun j hj1 hj2 ↦ by simp
    rw [hfilter_eq, ← Fin.prod_ofFn, hofFn, ← Multiset.prod_coe, ← Multiset.map_coe,
      Multiset.coe_toList]
  let P_hg : Polynomial ℝ := ∑ k ∈ Finset.range (n + 1),
    Polynomial.C ((K.choose k : ℝ) * ((N - K).choose (n - k) : ℝ) / (N.choose n : ℝ)) *
      Polynomial.X ^ k
  let P_pb : Polynomial ℝ := ∏ i : Fin n,
    (Polynomial.C (1 - (p i : ℝ)) + Polynomial.C (p i : ℝ) * Polynomial.X)
  let C_norm : ℝ := h.leadingCoeff / ((n.factorial : ℝ) * (N.choose n : ℝ))
  have hpoly_eq : P_hg = Polynomial.C C_norm * P_pb := poly_eval_eq_of_eqOn_Ioo
    (hypergeometric_pgf_poly_eqOn_Ioo hK hn hg_eq hh_card hh_deg hprod_p)
  let _ := isProbabilityMeasure_hypergeometricMeasure hK hn
  have hC_one : C_norm = 1 := by
    have hpgf_hg_1 : P_hg.eval 1 = 1 := by
      have hev : P_hg.eval 1 = pgf id (hypergeometricMeasure N K n) 1 := by
        dsimp only [P_hg]
        rw [pgf_hypergeometricMeasure hK 1, ← Polynomial.coe_evalRingHom, map_sum,
          Polynomial.coe_evalRingHom]
        simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      rw [hev, pgf_one, probReal_univ]
    have hpgf_pb_1 : P_pb.eval 1 = 1 := by
      dsimp [P_pb]; rw [Polynomial.eval_prod]
      exact Finset.prod_eq_one fun i _ ↦ by simp
    have h1 := congrArg (fun q : Polynomial ℝ ↦ q.eval 1) hpoly_eq
    rw [Polynomial.eval_mul, Polynomial.eval_C, hpgf_hg_1, hpgf_pb_1, mul_one] at h1
    exact h1.symm
  rw [hC_one, map_one, one_mul] at hpoly_eq
  apply measure_eq_of_pgf_eqOn
  intro z _
  rw [pgf_hypergeometricMeasure hK z, pgf_poissonBinomialMeasure]
  have hz_eval := congrArg (fun q : Polynomial ℝ ↦ q.eval z) hpoly_eq
  dsimp only [P_hg, P_pb] at hz_eval
  rw [← Polynomial.coe_evalRingHom, map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_prod]
    at hz_eval
  simpa [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X] using hz_eval

/-! ### Step 4: Kaas–Buhrman / Neumann hypergeometric median theorems -/

/-- **Kaas–Buhrman / Neumann upper hypergeometric median theorem**: for `0 < N`, `K ≤ N`, `n ≤ N`,
and `m : ℕ`, if `m * N ≤ K * n` (equivalently `m ≤ K * n / N`), then
`(1 / 2 : ℝ) ≤ (hypergeometricMeasure N K n).real (Set.Ici m)`. -/
theorem hypergeometricMeasure_real_Ici_ge_one_half {N K n m : ℕ}
    (hN : 0 < N) (hK : K ≤ N) (hn : n ≤ N) (hm : m * N ≤ K * n) :
    (1 / 2 : ℝ) ≤ (hypergeometricMeasure N K n).real (Set.Ici m) := by
  obtain ⟨p, hp⟩ := exists_poissonBinomialMeasure_eq_hypergeometricMeasure hK hn
  have hmean_eq : ∑ i, (p i : ℝ) = (n : ℝ) * (K : ℝ) / (N : ℝ) := by
    rw [← integral_id_map_cast_poissonBinomialMeasure p, ← hp,
      integral_id_map_cast_hypergeometricMeasure hK hn]
  have hm_real : (m : ℝ) ≤ ∑ i, (p i : ℝ) := by
    rw [hmean_eq, le_div_iff₀ (by exact_mod_cast hN)]
    exact_mod_cast (by linarith : m * N ≤ n * K)
  rw [hp]
  exact one_half_le_poissonBinomialMeasure_real_Ici p hm_real

/-- Floor-division form of `hypergeometricMeasure_real_Ici_ge_one_half`: if `m ≤ K * n / N`, then
`(1 / 2 : ℝ) ≤ (hypergeometricMeasure N K n).real (Set.Ici m)`. -/
theorem hypergeometricMeasure_real_Ici_ge_one_half_of_le_div {N K n m : ℕ}
    (hN : 0 < N) (hK : K ≤ N) (hn : n ≤ N) (hm : m ≤ K * n / N) :
    (1 / 2 : ℝ) ≤ (hypergeometricMeasure N K n).real (Set.Ici m) :=
  hypergeometricMeasure_real_Ici_ge_one_half hN hK hn ((Nat.le_div_iff_mul_le hN).mp hm)

/-- **Kaas–Buhrman / Neumann lower hypergeometric median theorem**: for `0 < N`, `K ≤ N`, `n ≤ N`,
and `m : ℕ`, if `K * n ≤ m * N`, then
`(1 / 2 : ℝ) ≤ (hypergeometricMeasure N K n).real (Set.Iic m)`. -/
theorem hypergeometricMeasure_real_Iic_ge_one_half {N K n m : ℕ}
    (hN : 0 < N) (hK : K ≤ N) (hn : n ≤ N) (hm : K * n ≤ m * N) :
    (1 / 2 : ℝ) ≤ (hypergeometricMeasure N K n).real (Set.Iic m) := by
  by_cases hnm : n ≤ m
  · rw [hypergeometricMeasure_real_Iic_eq_one_of_upper_le hK hn ((min_le_right K n).trans hnm)]
    norm_num
  · have hmn : m < n := lt_of_not_ge hnm
    have hm_comp : (n - m) * N ≤ (N - K) * n := by
      zify [hmn.le, hK]
      nlinarith
    have hcomp := hypergeometricMeasure_real_Ici_ge_one_half hN (Nat.sub_le N K) hn hm_comp
    rw [← map_sub_hypergeometricMeasure hK, measureReal_def,
      Measure.map_apply .of_discrete measurableSet_Ici] at hcomp
    have hpre : (fun k ↦ n - k) ⁻¹' Set.Ici (n - m) = Set.Iic m := by
      ext k
      simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_Iic]
      omega
    rwa [hpre, ← measureReal_def] at hcomp

end TauCeti.Probability

namespace ProbabilityTheory.HasLaw

open TauCeti.Probability

/-- A random variable with law `hypergeometricMeasure N K n` satisfies `Pr[m ≤ X] ≥ 1 / 2`
whenever `0 < N`, `K ≤ N`, `n ≤ N`, and `m * N ≤ K * n`. -/
theorem measureReal_ge_one_half_of_hypergeometricMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℕ} {N K n m : ℕ}
    (hX : HasLaw X (hypergeometricMeasure N K n) P)
    (hN : 0 < N) (hK : K ≤ N) (hn : n ≤ N) (hm : m * N ≤ K * n) :
    (1 / 2 : ℝ) ≤ P.real {ω | m ≤ X ω} := by
  rw [hX.measureReal_eq (p := fun k : ℕ ↦ m ≤ k) .of_discrete]
  exact hypergeometricMeasure_real_Ici_ge_one_half hN hK hn hm

/-- A random variable with law `hypergeometricMeasure N K n` satisfies `Pr[X ≤ m] ≥ 1 / 2`
whenever `0 < N`, `K ≤ N`, `n ≤ N`, and `K * n ≤ m * N`. -/
theorem measureReal_le_one_half_of_hypergeometricMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℕ} {N K n m : ℕ}
    (hX : HasLaw X (hypergeometricMeasure N K n) P)
    (hN : 0 < N) (hK : K ≤ N) (hn : n ≤ N) (hm : K * n ≤ m * N) :
    (1 / 2 : ℝ) ≤ P.real {ω | X ω ≤ m} := by
  rw [hX.measureReal_eq (p := fun k : ℕ ↦ k ≤ m) .of_discrete]
  exact hypergeometricMeasure_real_Iic_ge_one_half hN hK hn hm

end ProbabilityTheory.HasLaw

namespace TauCeti.Probability

/-! ### Non-vacuity and sharpness witnesses -/

/-- Positive non-vacuity witness: for `N = 4`, `K = 2`, `n = 2`, `m = 1` (`m * N = 4 ≤ 4 = K * n`),
`(hypergeometricMeasure 4 2 2).real (Set.Ici 1) = 5 / 6 ≥ 1 / 2`. -/
theorem hypergeometricMeasure_four_two_two_real_Ici_one :
    (hypergeometricMeasure 4 2 2).real (Set.Ici 1) = 5 / 6 ∧
      (1 / 2 : ℝ) ≤ (hypergeometricMeasure 4 2 2).real (Set.Ici 1) := by
  let _ := isProbabilityMeasure_hypergeometricMeasure (N := 4) (K := 2) (n := 2)
    (by decide) (by decide)
  have hcompl : (Set.Ici (1 : ℕ)) = (Set.Iic (0 : ℕ))ᶜ := by ext k; simp [Nat.one_le_iff_ne_zero]
  have hch : Nat.choose 4 2 = 6 := by decide
  have hiic : (hypergeometricMeasure 4 2 2).real (Set.Iic 0) = 1 / 6 := by
    rw [← Set.Iic_def, hypergeometricMeasure_real_Iic_eq_sum (by decide),
      show Finset.Iic (0 : ℕ) = {0} from by ext; simp, Finset.sum_singleton]
    simp [hch]
  have hval : (hypergeometricMeasure 4 2 2).real (Set.Ici 1) = 5 / 6 := by
    rw [hcompl, probReal_compl_eq_one_sub .of_discrete, hiic]; norm_num
  exact ⟨hval, by linarith⟩

/-- Rounding-sharpness counterexample: for `N = 5`, `K = 1`, `n = 2`, `m = 1`
(`m * N = 5 > 2 = K * n`), `(hypergeometricMeasure 5 1 2).real (Set.Ici 1) = 2 / 5 < 1 / 2`. -/
theorem hypergeometricMeasure_five_one_two_real_Ici_one :
    (hypergeometricMeasure 5 1 2).real (Set.Ici 1) = 2 / 5 ∧
      (hypergeometricMeasure 5 1 2).real (Set.Ici 1) < (1 / 2 : ℝ) := by
  let _ := isProbabilityMeasure_hypergeometricMeasure (N := 5) (K := 1) (n := 2)
    (by decide) (by decide)
  have hcompl : (Set.Ici (1 : ℕ)) = (Set.Iic (0 : ℕ))ᶜ := by ext k; simp [Nat.one_le_iff_ne_zero]
  have hch4 : Nat.choose 4 2 = 6 := by decide
  have hch5 : Nat.choose 5 2 = 10 := by decide
  have hiic : (hypergeometricMeasure 5 1 2).real (Set.Iic 0) = 3 / 5 := by
    rw [← Set.Iic_def, hypergeometricMeasure_real_Iic_eq_sum (by decide),
      show Finset.Iic (0 : ℕ) = {0} from by ext; simp, Finset.sum_singleton]
    simp [hch4, hch5]; norm_num
  have hval : (hypergeometricMeasure 5 1 2).real (Set.Ici 1) = 2 / 5 := by
    rw [hcompl, probReal_compl_eq_one_sub .of_discrete, hiic]; norm_num
  exact ⟨hval, by linarith⟩

/-- Positivity-of-population sharpness witness: at `N = 0`, `K = 0`, `n = 0`, `m = 1`, the product
inequality `1 * 0 ≤ 0 * 0` holds vacuously while
`(hypergeometricMeasure 0 0 0).real (Set.Ici 1) = 0 < 1 / 2`. -/
theorem hypergeometricMeasure_zero_zero_zero_real_Ici_one :
    (hypergeometricMeasure 0 0 0).real (Set.Ici 1) = 0 ∧
      (hypergeometricMeasure 0 0 0).real (Set.Ici 1) < (1 / 2 : ℝ) := by
  rw [hypergeometricMeasure_zero_sample (le_refl 0), measureReal_def,
    Measure.dirac_apply' _ .of_discrete, Set.indicator_of_notMem (by simp), ENNReal.toReal_zero]
  norm_num

end TauCeti.Probability
