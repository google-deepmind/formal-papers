module

public import PaperLib.NumberTheory.ArithmeticFunction.StronglyAdditive
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.PrimeCounting

/-!
# The Erdős–Kac Theorem and Weighted Log-Log Prime-Sum Gaussian Law

Proves two landmark Gaussian limit theorems for strongly additive arithmetic functions on initial
integer intervals `[1, ⌊x⌋₊]` under standard Lean axioms by combining the Billingsley–Kubilius
truncated central limit theorem (`PaperLib.NumberTheory.ArithmeticFunction.StronglyAdditive`)
with quantitative Meissel–Mertens prime-reciprocal asymptotics and Abel summation:

1. **Classical Erdős–Kac central limit theorem**: the standardized distinct prime-factor count
   `(ω(n) - log log x) / √(log log x)` on `[1, ⌊x⌋₊]` converges in distribution to the standard
   normal law `ProbabilityTheory.gaussianReal 0 1`.
2. **Weighted log-log prime-sum Gaussian law**: the strongly additive function
   `L(n) = ∑_{p ∣ n, p ≥ 3} log log p` satisfies the Gaussian limit law with mean
   `(1 / 2) (log log x)^2` and standard deviation `(log log x)^(3 / 2) / √3`.

## Main declarations

* `ArithmeticFunction.tendsto_erdosKac_cardDistinctFactors`: the classical Erdős–Kac central limit
  theorem for `ArithmeticFunction.cardDistinctFactors`.
* `ArithmeticFunction.logLogPrimeSum`, `ArithmeticFunction.logLogPrimeSum_def`,
  `ArithmeticFunction.logLogPrimeSum_zero`, `ArithmeticFunction.logLogPrimeSum_one`,
  `ArithmeticFunction.logLogPrimeSum_two`, `ArithmeticFunction.logLogPrimeSum_prime`,
  `ArithmeticFunction.logLogPrimeSum_mul_of_coprime`,
  `ArithmeticFunction.tendsto_erdosKac_logLogPrimeSum`: weighted log-log prime-factor sum and its
  Gaussian central limit theorem.

## References

* Sudhir Pujahari, Punya Plaban Satpathy, *Erdős-Kac type theorem for the number of scattering
  geodesics on modular surface*, arXiv:2506.07474 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped Topology

namespace ArithmeticFunction

section ErdosKac

private noncomputable def billingsleyCutoff (x : ℝ) : ℝ :=
  x ^ (1 / Real.log (Real.log (Real.log x)))

private lemma tendsto_log2_atTop : Tendsto (fun x : ℝ ↦ Real.log (Real.log x)) atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

private lemma tendsto_log3_atTop :
    Tendsto (fun x : ℝ ↦ Real.log (Real.log (Real.log x))) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log2_atTop

private lemma tendsto_log3_div_sqrt_log2 :
    Tendsto (fun x : ℝ ↦ Real.log (Real.log (Real.log x)) / Real.sqrt (Real.log (Real.log x)))
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ ↦ Real.log u / u ^ ((1 : ℝ) / 2)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  refine (h1.comp tendsto_log2_atTop).congr' ?_
  filter_upwards [tendsto_log2_atTop.eventually (eventually_ge_atTop (0 : ℝ))] with x _
  simp only [Function.comp_apply, Real.sqrt_eq_rpow]

private lemma tendsto_log4_div_sqrt_log2 :
    Tendsto (fun x : ℝ ↦
      Real.log (Real.log (Real.log (Real.log x))) / Real.sqrt (Real.log (Real.log x)))
      atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ tendsto_log3_div_sqrt_log2
  · filter_upwards [tendsto_log3_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with x hx
    exact div_nonneg (Real.log_nonneg hx) (Real.sqrt_nonneg _)
  · filter_upwards [tendsto_log3_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with x hx
    exact div_le_div_of_nonneg_right (Real.log_le_self (by linarith)) (Real.sqrt_nonneg _)

private lemma eventually_log_billingsleyCutoff :
    ∀ᶠ x : ℝ in atTop,
      Real.log (billingsleyCutoff x) = Real.log x / Real.log (Real.log (Real.log x)) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  dsimp only [billingsleyCutoff]
  rw [Real.log_rpow hx, one_div_mul_eq_div]

private lemma tendsto_log_billingsleyCutoff_atTop :
    Tendsto (fun x : ℝ ↦ Real.log (billingsleyCutoff x)) atTop atTop := by
  have hdiv :
      Tendsto (fun x : ℝ ↦ Real.log (Real.log (Real.log x)) / Real.log x) atTop (𝓝 0) := by
    have hlog_div : Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (𝓝 0) := by
      simpa using (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
    refine squeeze_zero' ?_ ?_ (hlog_div.comp Real.tendsto_log_atTop)
    · filter_upwards [tendsto_log3_atTop.eventually (eventually_ge_atTop (0 : ℝ)),
        Real.tendsto_log_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with x h3 h1
      exact div_nonneg h3 h1.le
    · filter_upwards [tendsto_log2_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
        Real.tendsto_log_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with x h2 h1
      exact div_le_div_of_nonneg_right (Real.log_le_self (by linarith)) h1.le
  have hinv :
      Tendsto (fun x : ℝ ↦ Real.log x / Real.log (Real.log (Real.log x))) atTop atTop := by
    have hpos : ∀ᶠ x : ℝ in atTop, 0 < Real.log (Real.log (Real.log x)) / Real.log x := by
      filter_upwards [tendsto_log3_atTop.eventually (eventually_gt_atTop (0 : ℝ)),
        Real.tendsto_log_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with x h3 h1
      exact div_pos h3 h1
    have ht := tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hdiv hpos)
    refine ht.congr fun x ↦ by simp [Function.comp_apply, inv_div]
  exact hinv.congr' (eventually_log_billingsleyCutoff.mono fun _ h ↦ h.symm)

private lemma tendsto_billingsleyCutoff_atTop : Tendsto billingsleyCutoff atTop atTop := by
  have ht := Real.tendsto_exp_atTop.comp tendsto_log_billingsleyCutoff_atTop
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  dsimp only [Function.comp_apply, billingsleyCutoff]
  exact Real.exp_log (Real.rpow_pos_of_pos hx _)

private lemma eventually_log_log_billingsleyCutoff :
    ∀ᶠ x : ℝ in atTop,
      Real.log (Real.log (billingsleyCutoff x)) =
        Real.log (Real.log x) - Real.log (Real.log (Real.log (Real.log x))) := by
  filter_upwards [eventually_log_billingsleyCutoff,
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop (0 : ℝ)),
    tendsto_log3_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with x hlog h1 h3
  rw [hlog, Real.log_div h1.ne' h3.ne']

private lemma tendsto_billingsleyCutoff_pow_div (k : ℕ) :
    Tendsto (fun x : ℝ ↦ (billingsleyCutoff x) ^ k / x) atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun x : ℝ ↦ (Real.sqrt x)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  refine squeeze_zero' ?_ ?_ hsqrt
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact div_nonneg (pow_nonneg (Real.rpow_nonneg hx.le _) k) hx.le
  · filter_upwards [eventually_gt_atTop (1 : ℝ),
      tendsto_log3_atTop.eventually (eventually_ge_atTop (2 * ((k : ℝ) + 1)))] with x hx1 h3
    have hx0 : 0 < x := zero_lt_one.trans hx1
    have h3pos : 0 < Real.log (Real.log (Real.log x)) := by
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hexp : (k : ℝ) / Real.log (Real.log (Real.log x)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ h3pos two_pos]
      linarith
    have hpow_le : (billingsleyCutoff x) ^ k ≤ Real.sqrt x := by
      dsimp only [billingsleyCutoff]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, one_div_mul_eq_div, Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hx1.le hexp
    calc (billingsleyCutoff x) ^ k / x
        ≤ Real.sqrt x / x := div_le_div_of_nonneg_right hpow_le hx0.le
      _ = (Real.sqrt x)⁻¹ := by
          have hs0 : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx0).ne'
          field_simp [hs0]
          exact Real.sq_sqrt hx0.le

private lemma sum_primesLE_one_div_sq_le_tsum (m : ℕ) :
    (∑ p ∈ Nat.primesLE m, 1 / (p : ℝ) ^ 2) ≤
      ∑' p : ℕ, if p.Prime then 1 / (p : ℝ) ^ 2 else 0 := by
  have hcongr : ∑ p ∈ Nat.primesLE m, 1 / (p : ℝ) ^ 2 =
      ∑ p ∈ Nat.primesLE m, if p.Prime then 1 / (p : ℝ) ^ 2 else 0 :=
    Finset.sum_congr rfl fun p hp ↦ by simp [Nat.prime_of_mem_primesLE hp]
  rw [hcongr]
  exact EulerProduct.summable_prime_one_div_sq.sum_le_tsum (Nat.primesLE m)
    fun _ _ ↦ by split_ifs <;> positivity

/-- **Classical Erdős–Kac central limit theorem**: for every real threshold `a`, the proportion of
integers `1 ≤ n ≤ x` with `ω(n) - log log x ≤ a * √(log log x)` converges as `x → ∞` to
`Φ(a) = cdf (gaussianReal 0 1) a`. -/
theorem tendsto_erdosKac_cardDistinctFactors (a : ℝ) :
    Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦
        (ArithmeticFunction.cardDistinctFactors n : ℝ) - Real.log (Real.log x) ≤
          a * Real.sqrt (Real.log (Real.log x)))).card : ℝ) / x)
      atTop (𝓝 (cdf (gaussianReal 0 1) a)) := by
  let y : ℝ → ℝ := billingsleyCutoff
  let B : ℝ → ℝ := fun x ↦ Real.sqrt (Real.log (Real.log x))
  let A₁ : ℝ → ℝ := fun x ↦ ∑ p ∈ Nat.primesLE ⌊y x⌋₊, (1 : ℝ) / (p : ℝ)
  let A₂ : ℝ → ℝ := fun x ↦ Real.log (Real.log x)
  have hB_pos : ∀ᶠ x : ℝ in atTop, 0 < B x := by
    filter_upwards [tendsto_log2_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with x hx
    exact Real.sqrt_pos.mpr hx
  have hA_diff : Tendsto (fun x : ℝ ↦ (A₂ x - A₁ x) / B x) atTop (𝓝 0) := by
    let C : ℝ := |EulerProduct.meisselMertensConstant|
    have hdom : Tendsto (fun x : ℝ ↦
        (Real.log (Real.log (Real.log (Real.log x))) + C + 15 / Real.log (y x)) / B x)
        atTop (𝓝 0) := by
      have h1 := tendsto_log4_div_sqrt_log2
      have h2 : Tendsto (fun x : ℝ ↦ C / B x) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_log2_atTop)
      have h3 : Tendsto (fun x : ℝ ↦ (15 / Real.log (y x)) / B x) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds.div_atTop tendsto_log_billingsleyCutoff_atTop).div_atTop
          (Real.tendsto_sqrt_atTop.comp tendsto_log2_atTop)
      simpa [add_div] using (h1.add h2).add h3
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [hB_pos,
      tendsto_billingsleyCutoff_atTop.eventually (eventually_ge_atTop (2 : ℝ)),
      tendsto_log3_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
      eventually_log_log_billingsleyCutoff] with x hBx hy2 h3 hll
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hBx]
    refine div_le_div_of_nonneg_right ?_ hBx.le
    have hM := EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hy2
    rw [EulerProduct.mertensSecondSum_eq] at hM
    have hsplit : A₂ x - A₁ x =
        Real.log (Real.log (Real.log (Real.log x))) - EulerProduct.meisselMertensConstant -
          (A₁ x - Real.log (Real.log (y x)) - EulerProduct.meisselMertensConstant) := by
      dsimp only [A₁, A₂, y]; linarith
    rw [hsplit]
    have h1 := abs_sub (Real.log (Real.log (Real.log (Real.log x))) -
      EulerProduct.meisselMertensConstant)
      (A₁ x - Real.log (Real.log (y x)) - EulerProduct.meisselMertensConstant)
    have h2 := abs_sub (Real.log (Real.log (Real.log (Real.log x))))
      EulerProduct.meisselMertensConstant
    have hlog4_abs : |Real.log (Real.log (Real.log (Real.log x)))| =
        Real.log (Real.log (Real.log (Real.log x))) := abs_of_nonneg (Real.log_nonneg h3)
    dsimp only [A₁, y, C] at h1 h2 ⊢
    linarith
  have hvar : Tendsto (fun x : ℝ ↦
      (∑ p ∈ Nat.primesLE ⌊y x⌋₊, (1 : ℝ) ^ 2 / (p : ℝ) * (1 - 1 / (p : ℝ))) / (B x) ^ 2)
      atTop (𝓝 1) := by
    have hA_ratio : Tendsto (fun x : ℝ ↦ A₁ x / A₂ x) atTop (𝓝 1) := by
      have hdiff : Tendsto (fun x : ℝ ↦ (A₂ x - A₁ x) / A₂ x) atTop (𝓝 0) := by
        have h1 : Tendsto (fun x : ℝ ↦ ((A₂ x - A₁ x) / B x) * (1 / B x)) atTop (𝓝 (0 * 0)) :=
          hA_diff.mul
            (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_log2_atTop))
        rw [mul_zero] at h1
        refine h1.congr' ?_
        filter_upwards [tendsto_log2_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with x hx
        dsimp only [B, A₂]
        have hsq : (Real.sqrt (Real.log (Real.log x))) ^ 2 = Real.log (Real.log x) :=
          Real.sq_sqrt hx.le
        have hne : Real.sqrt (Real.log (Real.log x)) ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
        field_simp [hne, hx.ne']
        rw [hsq]
        ring
      have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hdiff
      rw [sub_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards [tendsto_log2_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with x hx
      dsimp only [A₂]
      field_simp [hx.ne']
      ring
    have hsq_lim : Tendsto (fun x : ℝ ↦
        (∑ p ∈ Nat.primesLE ⌊y x⌋₊, 1 / (p : ℝ) ^ 2) / A₂ x) atTop (𝓝 0) := by
      let C₂ : ℝ := ∑' p : ℕ, if p.Prime then 1 / (p : ℝ) ^ 2 else 0
      refine squeeze_zero' ?_ ?_ (tendsto_const_nhds (x := C₂).div_atTop tendsto_log2_atTop)
      · filter_upwards [tendsto_log2_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with x hx
        exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) hx.le
      · filter_upwards [tendsto_log2_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with x hx
        exact div_le_div_of_nonneg_right (sum_primesLE_one_div_sq_le_tsum _) hx.le
    have hsub := hA_ratio.sub hsq_lim
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [tendsto_log2_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with x hx
    have hB2 : (B x) ^ 2 = A₂ x := Real.sq_sqrt hx.le
    rw [hB2, ← sub_div]
    congr 1
    dsimp only [A₁]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  have htrunc : ∀ b : ℝ, Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦
        stronglyAdditiveTrunc (fun _ ↦ 1) (y x) n - A₁ x ≤ b * B x)).card : ℝ) / x)
      atTop (𝓝 (cdf (gaussianReal 0 1) b)) := fun b ↦
    tendsto_card_Icc_stronglyAdditiveTrunc_gaussian (M := fun _ ↦ (1 : ℝ))
      (tendsto_billingsleyCutoff_atTop.eventually (eventually_ge_atTop (0 : ℝ)))
      tendsto_billingsleyCutoff_pow_div hB_pos
      (Filter.Eventually.of_forall fun _ _ _ ↦ by norm_num)
      (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_log2_atTop))
      hvar b
  have hshifted : ∀ b : ℝ, Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦
        stronglyAdditiveTrunc (fun _ ↦ 1) (y x) n - A₂ x ≤ b * B x)).card : ℝ) / x)
      atTop (𝓝 (cdf (gaussianReal 0 1) b)) := fun b ↦
    tendsto_card_Icc_le_of_mean_scale_equiv hB_pos hA_diff
      (tendsto_const_nhds.congr' (hB_pos.mono fun x hx ↦ (div_self hx.ne').symm)) htrunc b
  have happrox : ∀ ε : ℝ, 0 < ε → Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦
        ε * B x < |(ArithmeticFunction.cardDistinctFactors n : ℝ) -
          stronglyAdditiveTrunc (fun _ ↦ 1) (y x) n|)).card : ℝ) / x) atTop (𝓝 0) := by
    intro ε hε
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      tendsto_billingsleyCutoff_atTop.eventually (eventually_gt_atTop (1 : ℝ)),
      eventually_log_billingsleyCutoff, hB_pos,
      tendsto_log3_div_sqrt_log2.eventually (gt_mem_nhds hε)] with x hx0 hy1 hlog hBx hrat
    symm
    have hempty : (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦
        ε * B x < |(ArithmeticFunction.cardDistinctFactors n : ℝ) -
          stronglyAdditiveTrunc (fun _ ↦ 1) (y x) n|) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro n hn
      simp only [not_lt]
      rw [← stronglyAdditive_one_eq_cardDistinctFactors]
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnx : (n : ℝ) ≤ x :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le hx0.le)
      have htail := abs_stronglyAdditive_sub_trunc_le (c := fun _ ↦ (1 : ℝ)) hy1 hn1 hnx
        zero_le_one (fun _ _ _ ↦ by norm_num)
      rw [one_mul, hlog, div_div_cancel₀] at htail
      · have hle : Real.log (Real.log (Real.log x)) ≤ ε * B x := (div_le_iff₀ hBx).mp hrat.le
        exact htail.trans hle
      · have hlogy_pos : 0 < Real.log (y x) := Real.log_pos hy1
        rw [hlog] at hlogy_pos
        exact fun hzero ↦ by rw [hzero, zero_div] at hlogy_pos; exact lt_irrefl 0 hlogy_pos
    simp [hempty]
  exact tendsto_card_Icc_le_of_tendsto_approx hB_pos hshifted happrox a

private lemma floor_exp_one : ⌊Real.exp 1⌋₊ = 2 := by
  refine (Nat.floor_eq_iff (Real.exp_pos 1).le).mpr ⟨?_, ?_⟩
  · have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    norm_num at this ⊢
    linarith
  · have := Real.exp_one_lt_d9
    norm_num at this ⊢
    linarith

private lemma abs_sum_primesLE_log_log_pow_div_sub_le {m : ℕ} (hm : 1 ≤ m) {y : ℝ}
    (hy : Real.exp 1 ≤ y) :
    |(∑ p ∈ Nat.primesLE ⌊y⌋₊,
        (if 3 ≤ p then (Real.log (Real.log (p : ℝ))) ^ m else 0) / (p : ℝ)) -
      (1 / ((m : ℝ) + 1)) * (Real.log (Real.log y)) ^ (m + 1)| ≤
      2 * (|EulerProduct.meisselMertensConstant| + 15) * (Real.log (Real.log y)) ^ m := by
  let a : ℕ → ℝ := fun n ↦ if n.Prime then 1 / (n : ℝ) else 0
  let u : ℝ → ℝ := fun t ↦ Real.log (Real.log t)
  let f : ℝ → ℝ := fun t ↦ (u t) ^ m
  let df : ℝ → ℝ := fun t ↦ (m : ℝ) * (u t) ^ (m - 1) * (t * Real.log t)⁻¹
  have he_gt2 : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0); linarith
  have he0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  have ht_props {t : ℝ} (ht : t ∈ Set.Icc (Real.exp 1) y) :
      0 < t ∧ 1 ≤ Real.log t ∧ 0 ≤ u t := by
    have ht0 : 0 < t := (Real.exp_pos 1).trans_le ht.1
    have hlog1 : 1 ≤ Real.log t := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) ht.1
    exact ⟨ht0, hlog1, Real.log_nonneg hlog1⟩
  have hu_deriv {t : ℝ} (ht : t ∈ Set.Icc (Real.exp 1) y) :
      HasDerivAt u (t * Real.log t)⁻¹ t := by
    obtain ⟨ht0, hlog1, _⟩ := ht_props ht
    have hlog0 : 0 < Real.log t := zero_lt_one.trans_le hlog1
    have h1 := (Real.hasDerivAt_log ht0.ne').log hlog0.ne'
    refine h1.congr_deriv ?_
    field_simp [ht0.ne', hlog0.ne']
  have hf_deriv {t : ℝ} (ht : t ∈ Set.Icc (Real.exp 1) y) : HasDerivAt f (df t) t :=
    ((hu_deriv ht).pow m).congr_deriv rfl
  have hu_cont : ContinuousOn u (Set.Icc (Real.exp 1) y) := by
    refine ContinuousOn.log (Real.continuousOn_log.mono fun t ht ↦ (ht_props ht).1.ne')
      fun t ht ↦ (zero_lt_one.trans_le (ht_props ht).2.1).ne'
  have hdf_cont : ContinuousOn df (Set.Icc (Real.exp 1) y) := by
    refine (continuousOn_const.mul (hu_cont.pow (m - 1))).mul ?_
    refine (continuousOn_id.mul
      (Real.continuousOn_log.mono fun t ht ↦ (ht_props ht).1.ne')).inv₀ ?_
    intro t ht
    exact (mul_pos (ht_props ht).1 (zero_lt_one.trans_le (ht_props ht).2.1)).ne'
  have hf_int : IntegrableOn (deriv f) (Set.Icc (Real.exp 1) y) :=
    hdf_cont.integrableOn_Icc.congr_fun (fun t ht ↦ ((hf_deriv ht).deriv).symm) measurableSet_Icc
  have habel := sum_mul_eq_sub_sub_integral_mul a he0 hy
    (fun t ht ↦ (hf_deriv ht).differentiableAt) hf_int
  have ha_sum (t : ℝ) : ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, a k = EulerProduct.mertensSecondSum t := by
    rw [EulerProduct.mertensSecondSum_eq, Nat.primesLE_eq_filter_Icc_zero, Finset.sum_filter]
  have hlhs : ∑ k ∈ Finset.Ioc ⌊Real.exp 1⌋₊ ⌊y⌋₊, f k * a k =
      ∑ p ∈ Nat.primesLE ⌊y⌋₊,
        (if 3 ≤ p then (Real.log (Real.log (p : ℝ))) ^ m else 0) / (p : ℝ) := by
    rw [floor_exp_one, Nat.primesLE_eq_filter_Icc_zero, Finset.sum_filter]
    have hsplit : Finset.Icc (0 : ℕ) ⌊y⌋₊ = Finset.Icc (0 : ℕ) 2 ∪ Finset.Ioc (2 : ℕ) ⌊y⌋₊ := by
      have hy2 : 2 ≤ ⌊y⌋₊ := Nat.le_floor (he_gt2.le.trans hy)
      ext k; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc (0 : ℕ) 2) (Finset.Ioc (2 : ℕ) ⌊y⌋₊) :=
      Finset.disjoint_left.mpr fun k h1 h2 ↦ by
        rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ioc] at h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hzero : ∑ k ∈ Finset.Icc (0 : ℕ) 2,
        (if k.Prime then (if 3 ≤ k then (Real.log (Real.log (k : ℝ))) ^ m else 0) / (k : ℝ)
          else 0) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hk2 : k ≤ 2 := (Finset.mem_Icc.mp hk).2
        have hnot3 : ¬ 3 ≤ k := by omega
        simp [hnot3]
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk3 : 3 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
    dsimp only [f, u, a]
    split_ifs <;> ring
  have hfe : f (Real.exp 1) = 0 := by
    dsimp only [f, u]
    rw [Real.log_exp, Real.log_one, zero_pow (by omega)]
  let E : ℝ → ℝ := fun t ↦ EulerProduct.mertensSecondSum t - u t
  let C₀ : ℝ := |EulerProduct.meisselMertensConstant| + 15
  have hE_bound {t : ℝ} (ht : t ∈ Set.Icc (Real.exp 1) y) : |E t| ≤ C₀ := by
    have ht2 : (2 : ℝ) ≤ t := he_gt2.le.trans ht.1
    have hlog1 : 1 ≤ Real.log t := (ht_props ht).2.1
    have hM := EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le ht2
    have hdiv : 15 / Real.log t ≤ 15 := div_le_self (by norm_num) hlog1
    have htri : |E t| ≤ |E t - EulerProduct.meisselMertensConstant| +
        |EulerProduct.meisselMertensConstant| := by
      simpa [sub_add_cancel] using abs_add_le (E t - EulerProduct.meisselMertensConstant)
        EulerProduct.meisselMertensConstant
    dsimp only [E, u, C₀] at htri ⊢
    linarith
  have hmain_int : ∫ t in Set.Ioc (Real.exp 1) y, df t * u t =
      ((m : ℝ) / ((m : ℝ) + 1)) * (u y) ^ (m + 1) := by
    rw [← intervalIntegral.integral_of_le hy]
    have hF_deriv : ∀ t ∈ Set.uIcc (Real.exp 1) y,
        HasDerivAt (fun s ↦ ((m : ℝ) / ((m : ℝ) + 1)) * (u s) ^ (m + 1)) (df t * u t) t := by
      intro t ht
      rw [Set.uIcc_of_le hy] at ht
      have h1 := ((hu_deriv ht).pow (m + 1)).const_mul ((m : ℝ) / ((m : ℝ) + 1))
      refine h1.congr_deriv ?_
      dsimp only [df]
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have hpow : (u t) ^ (m - 1) * u t = (u t) ^ m := by
        rw [← pow_succ, Nat.sub_add_cancel hm]
      rw [Nat.add_sub_cancel]
      push_cast
      field_simp [hm1]
      rw [hpow]
    have hcont_prod : ContinuousOn (fun t ↦ df t * u t) (Set.Icc (Real.exp 1) y) :=
      hdf_cont.mul hu_cont
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
      (hcont_prod.intervalIntegrable_of_Icc hy)]
    have hue : u (Real.exp 1) = 0 := by dsimp only [u]; rw [Real.log_exp, Real.log_one]
    rw [hue, zero_pow (Nat.succ_ne_zero m), mul_zero, sub_zero]
  have hdf_int : ∫ t in Set.Ioc (Real.exp 1) y, df t = (u y) ^ m := by
    rw [← intervalIntegral.integral_of_le hy]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hf_deriv (by rwa [Set.uIcc_of_le hy] at ht))
      (hdf_cont.intervalIntegrable_of_Icc hy), hfe, sub_zero]
  have hM_int : IntegrableOn (fun t ↦ df t * EulerProduct.mertensSecondSum t)
      (Set.Ioc (Real.exp 1) y) := by
    have h1 := (integrableOn_mul_sum_Icc a (m := 0) he0 hf_int).mono_set Set.Ioc_subset_Icc_self
    refine h1.congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
    dsimp only
    rw [(hf_deriv (Set.Ioc_subset_Icc_self ht)).deriv, ha_sum t]
  have hu_mul_int : IntegrableOn (fun t ↦ df t * u t) (Set.Ioc (Real.exp 1) y) :=
    (hdf_cont.mul hu_cont).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hE_mul_int : IntegrableOn (fun t ↦ df t * E t) (Set.Ioc (Real.exp 1) y) := by
    refine (hM_int.sub hu_mul_int).congr_fun (fun t _ ↦ ?_) measurableSet_Ioc
    dsimp only [E, Pi.sub_apply]
    ring
  have hint_split : ∫ t in Set.Ioc (Real.exp 1) y, deriv f t * (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, a k) =
      ((m : ℝ) / ((m : ℝ) + 1)) * (u y) ^ (m + 1) +
        ∫ t in Set.Ioc (Real.exp 1) y, df t * E t := by
    have hcongr : ∫ t in Set.Ioc (Real.exp 1) y, deriv f t * (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, a k) =
        ∫ t in Set.Ioc (Real.exp 1) y, (df t * u t + df t * E t) :=
      setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
        rw [(hf_deriv (Set.Ioc_subset_Icc_self ht)).deriv, ha_sum t]
        dsimp only [E]; ring
    rw [hcongr, integral_add hu_mul_int hE_mul_int, hmain_int]
  have hE_int_le : |∫ t in Set.Ioc (Real.exp 1) y, df t * E t| ≤ C₀ * (u y) ^ m := by
    calc |∫ t in Set.Ioc (Real.exp 1) y, df t * E t|
        ≤ ∫ t in Set.Ioc (Real.exp 1) y, |df t * E t| := abs_integral_le_integral_abs
      _ ≤ ∫ t in Set.Ioc (Real.exp 1) y, C₀ * df t := by
          refine setIntegral_mono_on hE_mul_int.abs
            ((hdf_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).const_mul C₀)
            measurableSet_Ioc fun t ht ↦ ?_
          have hht := Set.Ioc_subset_Icc_self ht
          have hdf_nn : 0 ≤ df t := by
            obtain ⟨ht0, hlog1, hu0⟩ := ht_props hht
            dsimp only [df]
            have hlog0 : 0 < Real.log t := zero_lt_one.trans_le hlog1
            positivity
          rw [abs_mul, abs_of_nonneg hdf_nn, mul_comm C₀]
          exact mul_le_mul_of_nonneg_left (hE_bound hht) hdf_nn
      _ = C₀ * (u y) ^ m := by rw [integral_const_mul, hdf_int]
  have hdiff_eq :
      (∑ p ∈ Nat.primesLE ⌊y⌋₊,
          (if 3 ≤ p then (Real.log (Real.log (p : ℝ))) ^ m else 0) / (p : ℝ)) -
        (1 / ((m : ℝ) + 1)) * (u y) ^ (m + 1) =
        (u y) ^ m * E y - ∫ t in Set.Ioc (Real.exp 1) y, df t * E t := by
    rw [← hlhs, habel, hfe, zero_mul, sub_zero, ha_sum y, hint_split]
    dsimp only [f, E]
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hpow : (u y) ^ (m + 1) = (u y) ^ m * u y := pow_succ (u y) m
    rw [hpow]
    field_simp [hm1]
    ring
  rw [show (Real.log (Real.log y)) = u y from rfl, hdiff_eq]
  have huy_nn : 0 ≤ (u y) ^ m := pow_nonneg (ht_props ⟨hy, le_rfl⟩).2.2 m
  calc |(u y) ^ m * E y - ∫ t in Set.Ioc (Real.exp 1) y, df t * E t|
      ≤ |(u y) ^ m * E y| + |∫ t in Set.Ioc (Real.exp 1) y, df t * E t| := abs_sub _ _
    _ = (u y) ^ m * |E y| + |∫ t in Set.Ioc (Real.exp 1) y, df t * E t| := by
        rw [abs_mul, abs_of_nonneg huy_nn]
    _ ≤ (u y) ^ m * C₀ + C₀ * (u y) ^ m :=
        add_le_add (mul_le_mul_of_nonneg_left (hE_bound ⟨hy, le_rfl⟩) huy_nn) hE_int_le
    _ = 2 * C₀ * (u y) ^ m := by ring

/-- The weighted strongly additive prime-factor sum `L(n) = ∑_{p ∣ n, p ≥ 3} log log p`. -/
noncomputable def logLogPrimeSum (n : ℕ) : ℝ :=
  stronglyAdditive (fun p ↦ if 3 ≤ p then Real.log (Real.log (p : ℝ)) else 0) n

/-- Definitional unfolding of `ArithmeticFunction.logLogPrimeSum`. -/
lemma logLogPrimeSum_def (n : ℕ) :
    logLogPrimeSum n =
      stronglyAdditive (fun p ↦ if 3 ≤ p then Real.log (Real.log (p : ℝ)) else 0) n := by rfl

/-- `logLogPrimeSum` vanishes at `0`. -/
@[simp, grind =]
lemma logLogPrimeSum_zero : logLogPrimeSum 0 = 0 := by
  exact stronglyAdditive_zero _

/-- `logLogPrimeSum` vanishes at `1`. -/
@[simp, grind =]
lemma logLogPrimeSum_one : logLogPrimeSum 1 = 0 := by
  exact stronglyAdditive_one _

/-- Evaluation of `logLogPrimeSum` at a prime `p`. -/
@[simp, grind =]
theorem logLogPrimeSum_prime {p : ℕ} (hp : p.Prime) :
    logLogPrimeSum p = if 3 ≤ p then Real.log (Real.log (p : ℝ)) else 0 := by
  exact stronglyAdditive_prime _ hp

/-- `logLogPrimeSum` vanishes at `2` because `log log 2 < 0` is excluded by `3 ≤ p`. -/
theorem logLogPrimeSum_two : logLogPrimeSum 2 = 0 := by
  simp [logLogPrimeSum_prime Nat.prime_two]

/-- Coprime additivity of `logLogPrimeSum` on positive natural numbers. -/
theorem logLogPrimeSum_mul_of_coprime {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hmn : m.Coprime n) :
    logLogPrimeSum (m * n) = logLogPrimeSum m + logLogPrimeSum n := by
  exact stronglyAdditive_mul_of_coprime _ hm hn hmn

/-- **Weighted log-log prime-sum Gaussian law**: for every real threshold `a`, the proportion of
integers `1 ≤ n ≤ x` with
`logLogPrimeSum n - (1 / 2) (log log x)^2 ≤ (a / √3) (log log x)^(3 / 2)` converges as `x → ∞` to
`Φ(a) = cdf (gaussianReal 0 1) a`. -/
theorem tendsto_erdosKac_logLogPrimeSum (a : ℝ) :
    Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦
        logLogPrimeSum n - (1 / 2 : ℝ) * (Real.log (Real.log x)) ^ 2 ≤
          (a / Real.sqrt 3) * (Real.log (Real.log x)) ^ ((3 : ℝ) / 2))).card : ℝ) / x)
      atTop (𝓝 (cdf (gaussianReal 0 1) a)) := by
  let w : ℕ → ℝ := fun p ↦ if 3 ≤ p then Real.log (Real.log (p : ℝ)) else 0
  let y : ℝ → ℝ := billingsleyCutoff
  let L₂ : ℝ → ℝ := fun x ↦ Real.log (Real.log x)
  let B : ℝ → ℝ := fun x ↦ (1 / Real.sqrt 3) * (L₂ x) ^ ((3 : ℝ) / 2)
  let A₁ : ℝ → ℝ := fun x ↦ ∑ p ∈ Nat.primesLE ⌊y x⌋₊, w p / (p : ℝ)
  let A₂ : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * (L₂ x) ^ 2
  let C₀ : ℝ := |EulerProduct.meisselMertensConstant| + 15
  have hB_pos : ∀ᶠ x : ℝ in atTop, 0 < B x := by
    filter_upwards [tendsto_log2_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with x hx
    dsimp only [B, L₂]; positivity
  have hB_rw : ∀ᶠ x : ℝ in atTop, B x = (1 / Real.sqrt 3) * (L₂ x * Real.sqrt (L₂ x)) := by
    filter_upwards [tendsto_log2_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with x hx
    dsimp only [B, L₂]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hx.le (by norm_num)]
    norm_num
  have hB_sq : ∀ᶠ x : ℝ in atTop, (B x) ^ 2 = (1 / 3 : ℝ) * (L₂ x) ^ 3 := by
    filter_upwards [tendsto_log2_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with x hx
    dsimp only [B, L₂]
    rw [mul_pow, one_div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
      ← Real.rpow_natCast ((Real.log (Real.log x)) ^ ((3 : ℝ) / 2)), ← Real.rpow_mul hx.le,
      show ((3 : ℝ) / 2) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hw_bound {x : ℝ} (hx : Real.exp 1 ≤ x) {p : ℕ} (hp : (p : ℝ) ≤ x) :
      |w p| ≤ L₂ x := by
    dsimp only [w, L₂]
    split_ifs with hp3
    · have hp_e : Real.exp 1 ≤ (p : ℝ) := by
        have := Real.exp_one_lt_d9
        have hp3' : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
        linarith
      have hlogp : 1 ≤ Real.log (p : ℝ) := by
        rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hp_e
      rw [abs_of_nonneg (Real.log_nonneg hlogp)]
      exact Real.log_le_log (zero_lt_one.trans_le hlogp)
        (Real.log_le_log ((Real.exp_pos 1).trans_le hp_e) hp)
    · rw [abs_zero]
      have hlogx : 1 ≤ Real.log x := by
        rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hx
      exact Real.log_nonneg hlogx
  have hMB : Tendsto (fun x : ℝ ↦ L₂ x / B x) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.sqrt 3 / Real.sqrt (L₂ x)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_log2_atTop)
    refine h1.congr' ?_
    filter_upwards [tendsto_log2_atTop.eventually (eventually_gt_atTop (0 : ℝ)), hB_rw]
      with x hx hBrw
    rw [hBrw]
    have hne1 : L₂ x ≠ 0 := hx.ne'
    have hne2 : Real.sqrt (L₂ x) ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
    have hne3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hne1, hne2, hne3]
  have hy_le_x : ∀ᶠ x : ℝ in atTop, y x ≤ x := by
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      tendsto_log3_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with x hx1 h3
    dsimp only [y, billingsleyCutoff]
    calc x ^ (1 / Real.log (Real.log (Real.log x)))
        ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (div_le_one_of_le₀ h3 (by linarith))
      _ = x := Real.rpow_one x
  have hll_ratio : Tendsto (fun x : ℝ ↦ Real.log (Real.log (y x)) / L₂ x) atTop (𝓝 1) := by
    have h4 : Tendsto (fun x : ℝ ↦ Real.log (Real.log (Real.log (Real.log x))) / L₂ x)
        atTop (𝓝 0) := by
      have h1 := tendsto_log4_div_sqrt_log2.mul
        (tendsto_const_nhds (x := (1 : ℝ)).div_atTop
          (Real.tendsto_sqrt_atTop.comp tendsto_log2_atTop))
      rw [mul_zero] at h1
      refine h1.congr' ?_
      filter_upwards [tendsto_log2_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with x hx
      dsimp only [Function.comp_apply, L₂]
      have hsq : (Real.sqrt (Real.log (Real.log x))) ^ 2 = Real.log (Real.log x) :=
        Real.sq_sqrt hx.le
      have hne : Real.sqrt (Real.log (Real.log x)) ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
      field_simp [hne, hx.ne']
      rw [hsq]
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub h4
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_log_log_billingsleyCutoff,
      tendsto_log2_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with x hll hx
    rw [hll, sub_div, div_self hx.ne']
  have hA_diff : Tendsto (fun x : ℝ ↦ (A₂ x - A₁ x) / B x) atTop (𝓝 0) := by
    have hdom : Tendsto (fun x : ℝ ↦
        Real.sqrt 3 * (Real.log (Real.log (Real.log (Real.log x))) / Real.sqrt (L₂ x)) +
          Real.sqrt 3 * (2 * C₀ / Real.sqrt (L₂ x))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ ↦
          Real.sqrt 3 * (Real.log (Real.log (Real.log (Real.log x))) / Real.sqrt (L₂ x)))
          atTop (𝓝 0) := by simpa using tendsto_log4_div_sqrt_log2.const_mul (Real.sqrt 3)
      have h2 : Tendsto (fun x : ℝ ↦ Real.sqrt 3 * (2 * C₀ / Real.sqrt (L₂ x))) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := 2 * C₀).div_atTop
          (Real.tendsto_sqrt_atTop.comp tendsto_log2_atTop)).const_mul (Real.sqrt 3)
      simpa using h1.add h2
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [hB_pos, hB_rw, tendsto_log2_atTop.eventually (eventually_gt_atTop (0 : ℝ)),
      tendsto_billingsleyCutoff_atTop.eventually (eventually_ge_atTop (Real.exp 1)),
      tendsto_log3_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
      eventually_log_log_billingsleyCutoff, hy_le_x] with x hBx hBrw hL2 hy_e h3 hll _
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hBx]
    have habel := abs_sum_primesLE_log_log_pow_div_sub_le (m := 1) le_rfl hy_e
    simp only [pow_one, Nat.cast_one, show (1 : ℝ) + 1 = 2 by norm_num] at habel
    have hlog4_nn : 0 ≤ Real.log (Real.log (Real.log (Real.log x))) := Real.log_nonneg h3
    have hll_nn : 0 ≤ Real.log (Real.log (y x)) := by
      have h1 : 1 ≤ Real.log (y x) := by
        rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hy_e
      exact Real.log_nonneg h1
    have hll_le : Real.log (Real.log (y x)) ≤ L₂ x := by linarith [hll, hlog4_nn]
    have hsq_diff : |A₂ x - (1 / 2 : ℝ) * (Real.log (Real.log (y x))) ^ 2| ≤
        L₂ x * Real.log (Real.log (Real.log (Real.log x))) := by
      have hid : A₂ x - (1 / 2 : ℝ) * (Real.log (Real.log (y x))) ^ 2 =
          (1 / 2 : ℝ) * (L₂ x + Real.log (Real.log (y x))) *
            Real.log (Real.log (Real.log (Real.log x))) := by
        dsimp only [A₂]; rw [hll]; ring
      rw [hid, abs_of_nonneg (by nlinarith)]
      nlinarith
    have htri : |A₂ x - A₁ x| ≤
        L₂ x * Real.log (Real.log (Real.log (Real.log x))) + 2 * C₀ * L₂ x := by
      have h1 := abs_sub (A₂ x - (1 / 2 : ℝ) * (Real.log (Real.log (y x))) ^ 2)
        (A₁ x - (1 / 2 : ℝ) * (Real.log (Real.log (y x))) ^ 2)
      rw [sub_sub_sub_cancel_right] at h1
      have h2 : 2 * C₀ * Real.log (Real.log (y x)) ≤ 2 * C₀ * L₂ x :=
        mul_le_mul_of_nonneg_left hll_le (by positivity)
      dsimp only [A₁, w, y, C₀] at h1 h2 ⊢
      linarith [h1, hsq_diff, habel, h2]
    calc |A₂ x - A₁ x| / B x
        ≤ (L₂ x * Real.log (Real.log (Real.log (Real.log x))) + 2 * C₀ * L₂ x) / B x :=
          div_le_div_of_nonneg_right htri hBx.le
      _ = Real.sqrt 3 * (Real.log (Real.log (Real.log (Real.log x))) / Real.sqrt (L₂ x)) +
            Real.sqrt 3 * (2 * C₀ / Real.sqrt (L₂ x)) := by
          rw [hBrw]
          have hne1 : L₂ x ≠ 0 := hL2.ne'
          have hne2 : Real.sqrt (L₂ x) ≠ 0 := (Real.sqrt_pos.mpr hL2).ne'
          have hne3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
          field_simp [hne1, hne2, hne3]
  have hvar : Tendsto (fun x : ℝ ↦
      (∑ p ∈ Nat.primesLE ⌊y x⌋₊, (w p) ^ 2 / (p : ℝ) * (1 - 1 / (p : ℝ))) / (B x) ^ 2)
      atTop (𝓝 1) := by
    have hmain : Tendsto (fun x : ℝ ↦
        (∑ p ∈ Nat.primesLE ⌊y x⌋₊, (w p) ^ 2 / (p : ℝ)) / ((1 / 3 : ℝ) * (L₂ x) ^ 3))
        atTop (𝓝 1) := by
      have hcube : Tendsto (fun x : ℝ ↦ (Real.log (Real.log (y x)) / L₂ x) ^ 3) atTop (𝓝 1) := by
        simpa using hll_ratio.pow 3
      have herr : Tendsto (fun x : ℝ ↦
          (∑ p ∈ Nat.primesLE ⌊y x⌋₊, (w p) ^ 2 / (p : ℝ)) / ((1 / 3 : ℝ) * (L₂ x) ^ 3) -
            (Real.log (Real.log (y x)) / L₂ x) ^ 3) atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_
          (tendsto_const_nhds (x := 6 * C₀).div_atTop tendsto_log2_atTop)
        filter_upwards [tendsto_log2_atTop.eventually (eventually_gt_atTop (0 : ℝ)),
          tendsto_billingsleyCutoff_atTop.eventually (eventually_ge_atTop (Real.exp 1)),
          hy_le_x] with x hL2 hy_e hyx
        rw [Real.norm_eq_abs]
        have habel := abs_sum_primesLE_log_log_pow_div_sub_le (m := 2) (by decide) hy_e
        simp only [Nat.cast_ofNat, show (2 : ℝ) + 1 = 3 by norm_num] at habel
        have hcongr : ∑ p ∈ Nat.primesLE ⌊y x⌋₊, (w p) ^ 2 / (p : ℝ) =
            ∑ p ∈ Nat.primesLE ⌊y x⌋₊,
              (if 3 ≤ p then (Real.log (Real.log (p : ℝ))) ^ 2 else 0) / (p : ℝ) :=
          Finset.sum_congr rfl fun p _ ↦ by dsimp only [w]; split_ifs <;> ring
        have hden : 0 < (1 / 3 : ℝ) * (L₂ x) ^ 3 := by dsimp only [L₂]; positivity
        have hdiff_rw :
            (∑ p ∈ Nat.primesLE ⌊y x⌋₊, (w p) ^ 2 / (p : ℝ)) / ((1 / 3 : ℝ) * (L₂ x) ^ 3) -
              (Real.log (Real.log (y x)) / L₂ x) ^ 3 =
            ((∑ p ∈ Nat.primesLE ⌊y x⌋₊,
                (if 3 ≤ p then (Real.log (Real.log (p : ℝ))) ^ 2 else 0) / (p : ℝ)) -
              (1 / 3 : ℝ) * (Real.log (Real.log (y x))) ^ 3) / ((1 / 3 : ℝ) * (L₂ x) ^ 3) := by
          rw [hcongr, div_pow]
          have hne : L₂ x ≠ 0 := hL2.ne'
          field_simp [hne]
        rw [hdiff_rw, abs_div, abs_of_pos hden]
        have hll_nn : 0 ≤ Real.log (Real.log (y x)) := by
          have h1 : 1 ≤ Real.log (y x) := by
            rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hy_e
          exact Real.log_nonneg h1
        have hll_le : Real.log (Real.log (y x)) ≤ L₂ x := by
          have h1 : 0 < Real.log (y x) := zero_lt_one.trans_le (by
            rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hy_e)
          exact Real.log_le_log h1 (Real.log_le_log ((Real.exp_pos 1).trans_le hy_e) hyx)
        calc |(∑ p ∈ Nat.primesLE ⌊y x⌋₊,
                (if 3 ≤ p then (Real.log (Real.log (p : ℝ))) ^ 2 else 0) / (p : ℝ)) -
              (1 / 3 : ℝ) * (Real.log (Real.log (y x))) ^ 3| / ((1 / 3 : ℝ) * (L₂ x) ^ 3)
            ≤ (2 * C₀ * (Real.log (Real.log (y x))) ^ 2) / ((1 / 3 : ℝ) * (L₂ x) ^ 3) :=
              div_le_div_of_nonneg_right habel hden.le
          _ ≤ (2 * C₀ * (L₂ x) ^ 2) / ((1 / 3 : ℝ) * (L₂ x) ^ 3) := by gcongr
          _ = 6 * C₀ / L₂ x := by have hne : L₂ x ≠ 0 := hL2.ne'; field_simp [hne]; ring
      simpa using herr.add hcube
    have hsub_sq : Tendsto (fun x : ℝ ↦
        (∑ p ∈ Nat.primesLE ⌊y x⌋₊, (w p) ^ 2 / (p : ℝ) ^ 2) / ((1 / 3 : ℝ) * (L₂ x) ^ 3))
        atTop (𝓝 0) := by
      let C₂ : ℝ := ∑' p : ℕ, if p.Prime then 1 / (p : ℝ) ^ 2 else 0
      refine squeeze_zero' ?_ ?_ (tendsto_const_nhds (x := 3 * C₂).div_atTop tendsto_log2_atTop)
      · filter_upwards [tendsto_log2_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with x hL2
        dsimp only [L₂]
        exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      · filter_upwards [tendsto_log2_atTop.eventually (eventually_gt_atTop (0 : ℝ)),
          eventually_ge_atTop (Real.exp 1), hy_le_x,
          tendsto_billingsleyCutoff_atTop.eventually (eventually_ge_atTop (0 : ℝ))]
          with x hL2 hx_e hyx hy0
        have hsum_le :
            ∑ p ∈ Nat.primesLE ⌊y x⌋₊, (w p) ^ 2 / (p : ℝ) ^ 2 ≤ (L₂ x) ^ 2 * C₂ := by
          calc ∑ p ∈ Nat.primesLE ⌊y x⌋₊, (w p) ^ 2 / (p : ℝ) ^ 2
              ≤ ∑ p ∈ Nat.primesLE ⌊y x⌋₊, (L₂ x) ^ 2 * (1 / (p : ℝ) ^ 2) := by
                refine Finset.sum_le_sum fun p hp ↦ ?_
                have hpx : (p : ℝ) ≤ x :=
                  ((Nat.cast_le.mpr (Nat.le_of_mem_primesLE hp)).trans
                    (Nat.floor_le hy0)).trans hyx
                have hwp : (w p) ^ 2 ≤ (L₂ x) ^ 2 := by
                  rw [← sq_abs]
                  exact pow_le_pow_left₀ (abs_nonneg _) (hw_bound hx_e hpx) 2
                rw [mul_one_div]
                exact div_le_div_of_nonneg_right hwp (sq_nonneg _)
            _ = (L₂ x) ^ 2 * ∑ p ∈ Nat.primesLE ⌊y x⌋₊, 1 / (p : ℝ) ^ 2 :=
                (Finset.mul_sum _ _ _).symm
            _ ≤ (L₂ x) ^ 2 * C₂ :=
                mul_le_mul_of_nonneg_left (sum_primesLE_one_div_sq_le_tsum _) (sq_nonneg _)
        have hden_nn : 0 ≤ (1 / 3 : ℝ) * (L₂ x) ^ 3 := by dsimp only [L₂]; positivity
        calc (∑ p ∈ Nat.primesLE ⌊y x⌋₊, (w p) ^ 2 / (p : ℝ) ^ 2) / ((1 / 3 : ℝ) * (L₂ x) ^ 3)
            ≤ ((L₂ x) ^ 2 * C₂) / ((1 / 3 : ℝ) * (L₂ x) ^ 3) :=
              div_le_div_of_nonneg_right hsum_le hden_nn
          _ = 3 * C₂ / L₂ x := by have hne : L₂ x ≠ 0 := hL2.ne'; field_simp [hne]
    have hdiff := hmain.sub hsub_sq
    rw [sub_zero] at hdiff
    refine hdiff.congr' ?_
    filter_upwards [hB_sq] with x hB2
    rw [hB2, ← sub_div]
    congr 1
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  have hc_bound : ∀ᶠ x : ℝ in atTop, ∀ p ∈ Nat.primesLE ⌊y x⌋₊, |w p| ≤ L₂ x := by
    filter_upwards [eventually_ge_atTop (Real.exp 1), hy_le_x,
      tendsto_billingsleyCutoff_atTop.eventually (eventually_ge_atTop (0 : ℝ))]
      with x hx_e hyx hy0 p hp
    exact hw_bound hx_e
      (((Nat.cast_le.mpr (Nat.le_of_mem_primesLE hp)).trans (Nat.floor_le hy0)).trans hyx)
  have htrunc : ∀ b : ℝ, Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦
        stronglyAdditiveTrunc w (y x) n - A₁ x ≤ b * B x)).card : ℝ) / x)
      atTop (𝓝 (cdf (gaussianReal 0 1) b)) := fun b ↦
    tendsto_card_Icc_stronglyAdditiveTrunc_gaussian
      (tendsto_billingsleyCutoff_atTop.eventually (eventually_ge_atTop (0 : ℝ)))
      tendsto_billingsleyCutoff_pow_div hB_pos hc_bound hMB hvar b
  have hshifted : ∀ b : ℝ, Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦
        stronglyAdditiveTrunc w (y x) n - A₂ x ≤ b * B x)).card : ℝ) / x)
      atTop (𝓝 (cdf (gaussianReal 0 1) b)) := fun b ↦
    tendsto_card_Icc_le_of_mean_scale_equiv hB_pos hA_diff
      (tendsto_const_nhds.congr' (hB_pos.mono fun x hx ↦ (div_self hx.ne').symm)) htrunc b
  have happrox : ∀ ε : ℝ, 0 < ε → Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦
        ε * B x < |logLogPrimeSum n - stronglyAdditiveTrunc w (y x) n|)).card : ℝ) / x)
      atTop (𝓝 0) := by
    intro ε hε
    refine tendsto_const_nhds.congr' ?_
    have hrat_lim : Tendsto (fun x : ℝ ↦
        Real.sqrt 3 * (Real.log (Real.log (Real.log x)) / Real.sqrt (L₂ x))) atTop (𝓝 0) := by
      simpa using tendsto_log3_div_sqrt_log2.const_mul (Real.sqrt 3)
    filter_upwards [eventually_ge_atTop (Real.exp 1), hB_rw,
      tendsto_billingsleyCutoff_atTop.eventually (eventually_gt_atTop (1 : ℝ)),
      tendsto_log2_atTop.eventually (eventually_gt_atTop (0 : ℝ)),
      eventually_log_billingsleyCutoff, hB_pos, hrat_lim.eventually (gt_mem_nhds hε)]
      with x hx_e hBrw hy1 hL2 hlog _ hrat
    symm
    have hx0 : 0 < x := (Real.exp_pos 1).trans_le hx_e
    have hempty : (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦
        ε * B x < |logLogPrimeSum n - stronglyAdditiveTrunc w (y x) n|) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro n hn
      simp only [not_lt]
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnx : (n : ℝ) ≤ x :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le hx0.le)
      have htail := abs_stronglyAdditive_sub_trunc_le (c := w) hy1 hn1 hnx hL2.le
        (fun p hp _ ↦ hw_bound hx_e
          ((Nat.cast_le.mpr (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp))).trans
            hnx))
      rw [logLogPrimeSum_def]
      have hdiv_eq : Real.log x / Real.log (y x) = Real.log (Real.log (Real.log x)) := by
        rw [hlog, div_div_cancel₀]
        have hlogy_pos : 0 < Real.log (y x) := Real.log_pos hy1
        rw [hlog] at hlogy_pos
        exact fun hzero ↦ by rw [hzero, zero_div] at hlogy_pos; exact lt_irrefl 0 hlogy_pos
      rw [hdiv_eq] at htail
      have hle : L₂ x * Real.log (Real.log (Real.log x)) ≤ ε * B x := by
        rw [hBrw]
        have hsqrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
        have hsqrtL : 0 < Real.sqrt (L₂ x) := Real.sqrt_pos.mpr hL2
        have h1 : Real.sqrt 3 * Real.log (Real.log (Real.log x)) ≤ ε * Real.sqrt (L₂ x) := by
          have hrat_le := hrat.le
          rwa [mul_div_assoc', div_le_iff₀ hsqrtL] at hrat_le
        have h2 : L₂ x * (Real.sqrt 3 * Real.log (Real.log (Real.log x))) ≤
            L₂ x * (ε * Real.sqrt (L₂ x)) := mul_le_mul_of_nonneg_left h1 hL2.le
        have h3 : (Real.sqrt 3)⁻¹ * (L₂ x * (Real.sqrt 3 * Real.log (Real.log (Real.log x)))) ≤
            (Real.sqrt 3)⁻¹ * (L₂ x * (ε * Real.sqrt (L₂ x))) :=
          mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hsqrt3.le)
        have hlhs_eq :
            (Real.sqrt 3)⁻¹ * (L₂ x * (Real.sqrt 3 * Real.log (Real.log (Real.log x)))) =
              L₂ x * Real.log (Real.log (Real.log x)) := by
          field_simp [hsqrt3.ne']
        have hrhs_eq :
            (Real.sqrt 3)⁻¹ * (L₂ x * (ε * Real.sqrt (L₂ x))) =
              ε * ((1 / Real.sqrt 3) * (L₂ x * Real.sqrt (L₂ x))) := by ring
        linarith
      exact htail.trans hle
    simp [hempty]
  have hres := tendsto_card_Icc_le_of_tendsto_approx hB_pos hshifted happrox a
  refine hres.congr fun x ↦ ?_
  dsimp only [A₂, B, L₂]
  have hmul : a * ((1 / Real.sqrt 3) * (Real.log (Real.log x)) ^ ((3 : ℝ) / 2)) =
      (a / Real.sqrt 3) * (Real.log (Real.log x)) ^ ((3 : ℝ) / 2) := by ring
  simp_rw [hmul]

end ErdosKac

end ArithmeticFunction
