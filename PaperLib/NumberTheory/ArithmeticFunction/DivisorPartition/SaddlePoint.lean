module

public import PaperLib.NumberTheory.ArithmeticFunction.DivisorPartition.Basic
public import PaperLib.NumberTheory.ArithmeticFunction.DivisorPartition.ChainMainTerm
public import PaperLib.NumberTheory.ArithmeticFunction.DivisorPartition.PeriodicFactor
public import PaperLib.NumberTheory.Additive.BinaryPartition.GeneratingAsymptotics
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Topology.Basic

import PaperLib.NumberTheory.ArithmeticFunction.DivisorPartition.GeneratingSeries
import PaperLib.NumberTheory.ArithmeticFunction.DivisorPartition.MainArcRatio
import PaperLib.NumberTheory.ArithmeticFunction.DivisorPartition.MinorArcBounds
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.Compact

/-!
# Saddle-Point Asymptotic for Unrestricted Divisor-Chain Partitions

This module completes the unconditional proof (under standard Lean axioms) of Theorem 3 of
P. Erdős and J. H. Loxton (*Some problems in partitio numerorum*, J. Austral. Math. Soc. Ser. A
27 (1979), 319–332): there exists a continuous `1`-periodic function
`Nat.divisorChainSaddlePeriodic : ℝ → ℝ` such that
$$\log f(n) = M(n) + V\!\left(\frac{\log n - \log\log n}{\log 2}\right) + o(1)
  \quad (n \to \infty).$$

Using the explicit saddle parameter $t_n = (\log n - \log\log n) / (n \log 2)$, the Cauchy–Fourier
representation of `Nat.divisorChainCount n` is split at $\delta_n = t_n (\log(1 / t_n))^{-3/8}$
into a main arc—evaluated via the cubic Taylor expansion of `PaperLib.Nat.binaryPartitionLogGen`,
the uniform main-arc ratio convergence `Nat.tendsto_divisorChainRatio_main_arc`, and the
truncated Gaussian integral—and minor arcs controlled by
`Nat.exists_divisorChainGen_minor_arc_integral_bound`.

## Main declarations

- `Nat.divisorChainSaddlePeriodic`, `Nat.divisorChainSaddlePeriodic_def`: explicit continuous
  `1`-periodic fluctuation $V : \mathbb{R} \to \mathbb{R}$.
- `Nat.periodic_divisorChainSaddlePeriodic`: `Function.Periodic divisorChainSaddlePeriodic 1`.
- `Nat.continuous_divisorChainSaddlePeriodic`: `Continuous divisorChainSaddlePeriodic`.
- `Nat.tendsto_log_divisorChainCount_sub_mainTerm_add_periodic`: full `o(1)` asymptotic for
  $\log f(n) - (M(n) + V((\log n - \log\log n) / \log 2))$.

## Formalization notes

None.

## References

* Noah Lebowitz-Lockard, *On a theorem of Erdős and Loxton*, arXiv:2504.03446 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Nat

open PaperLib.Nat PaperLib.NumberTheory.DivisorPartition

/-! ### 1. The continuous `1`-periodic fluctuation `divisorChainSaddlePeriodic` -/

/-- Explicit continuous `1`-periodic function appearing in the Erdős–Loxton (1979, Theorem 3)
asymptotic for `Real.log (Nat.divisorChainCount n : ℝ)`. -/
noncomputable def divisorChainSaddlePeriodic (x : ℝ) : ℝ :=
  (binaryPartitionPeriodic
    (((2 : ℝ) ^ (-(x + Real.log (Real.log 2) / Real.log 2)) : ℝ) : ℂ)).re +
    Real.log (divisorChainPeriodicFactor
      ((2 : ℝ) ^ (-(x + Real.log (Real.log 2) / Real.log 2)))) +
    (Real.log (Real.log 2)) ^ 2 / (2 * Real.log 2) -
    (1 / 2 : ℝ) * Real.log (Real.log 2) +
    (1 / 2 : ℝ) * Real.log (Real.log 2 / (2 * Real.pi))

/-- Unfolded equality for `Nat.divisorChainSaddlePeriodic`. -/
theorem divisorChainSaddlePeriodic_def (x : ℝ) :
    divisorChainSaddlePeriodic x =
      (binaryPartitionPeriodic
        (((2 : ℝ) ^ (-(x + Real.log (Real.log 2) / Real.log 2)) : ℝ) : ℂ)).re +
        Real.log (divisorChainPeriodicFactor
          ((2 : ℝ) ^ (-(x + Real.log (Real.log 2) / Real.log 2)))) +
        (Real.log (Real.log 2)) ^ 2 / (2 * Real.log 2) -
        (1 / 2 : ℝ) * Real.log (Real.log 2) +
        (1 / 2 : ℝ) * Real.log (Real.log 2 / (2 * Real.pi)) := by rfl

/-- `Nat.divisorChainSaddlePeriodic` is `1`-periodic on `ℝ`. -/
theorem periodic_divisorChainSaddlePeriodic : Function.Periodic divisorChainSaddlePeriodic 1 := by
  intro x
  rw [divisorChainSaddlePeriodic_def, divisorChainSaddlePeriodic_def]
  set s : ℝ := (2 : ℝ) ^ (-(x + 1 + Real.log (Real.log 2) / Real.log 2))
  have hs_pos : 0 < s := Real.rpow_pos_of_pos zero_lt_two _
  have h2s : 2 * s = (2 : ℝ) ^ (-(x + Real.log (Real.log 2) / Real.log 2)) := by
    dsimp [s]
    calc 2 * (2 : ℝ) ^ (-(x + 1 + Real.log (Real.log 2) / Real.log 2))
        = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(x + 1 + Real.log (Real.log 2) / Real.log 2)) := by
            rw [Real.rpow_one]
      _ = (2 : ℝ) ^ (1 + -(x + 1 + Real.log (Real.log 2) / Real.log 2)) :=
            (Real.rpow_add zero_lt_two _ _).symm
      _ = (2 : ℝ) ^ (-(x + Real.log (Real.log 2) / Real.log 2)) := by congr 1; ring
  have hbp : binaryPartitionPeriodic ((2 * s : ℝ) : ℂ) = binaryPartitionPeriodic (s : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
    exact binaryPartitionPeriodic_two_mul (by simpa using hs_pos)
  have hpf : divisorChainPeriodicFactor (2 * s) = divisorChainPeriodicFactor s :=
    divisorChainPeriodicFactor_two_mul hs_pos
  rw [← h2s, hbp, hpf]

/-- `Nat.divisorChainSaddlePeriodic` is continuous on `ℝ`. -/
theorem continuous_divisorChainSaddlePeriodic : Continuous divisorChainSaddlePeriodic := by
  have harg : Continuous fun x : ℝ ↦ (2 : ℝ) ^ (-(x + Real.log (Real.log 2) / Real.log 2)) :=
    continuous_const.rpow (continuous_id.add continuous_const).neg fun _ ↦ Or.inl two_ne_zero
  have hbp_cont : Continuous fun x : ℝ ↦
      (binaryPartitionPeriodic
        (((2 : ℝ) ^ (-(x + Real.log (Real.log 2) / Real.log 2)) : ℝ) : ℂ)).re := by
    refine Complex.continuous_re.comp ?_
    refine differentiableOn_binaryPartitionPeriodic.continuousOn.comp_continuous
      (Complex.continuous_ofReal.comp harg) fun x ↦ ?_
    have hpos : 0 < (2 : ℝ) ^ (-(x + Real.log (Real.log 2) / Real.log 2)) :=
      Real.rpow_pos_of_pos zero_lt_two _
    simpa using hpos
  have hpf_cont : Continuous fun x : ℝ ↦
      Real.log (divisorChainPeriodicFactor
        ((2 : ℝ) ^ (-(x + Real.log (Real.log 2) / Real.log 2)))) := by
    have hcomp : Continuous fun x : ℝ ↦
        divisorChainPeriodicFactor ((2 : ℝ) ^ (-(x + Real.log (Real.log 2) / Real.log 2))) :=
      continuousOn_divisorChainPeriodicFactor.comp_continuous harg fun x ↦
        Real.rpow_pos_of_pos zero_lt_two _
    exact hcomp.log fun x ↦
      (divisorChainPeriodicFactor_pos (Real.rpow_pos_of_pos zero_lt_two _)).ne'
  refine (((hbp_cont.add hpf_cont).add continuous_const).sub continuous_const).add continuous_const

private lemma uniformContinuous_of_continuous_periodic_one {f : ℝ → ℝ} (hc : Continuous f)
    (hp : Function.Periodic f 1) : UniformContinuous f := by
  have huc := (isCompact_Icc (a := (0 : ℝ)) (b := 2)).uniformContinuousOn_of_continuous
    hc.continuousOn
  rw [Metric.uniformContinuous_iff]
  rw [Metric.uniformContinuousOn_iff] at huc
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := huc ε hε
  refine ⟨min δ (1 / 2), lt_min hδ_pos (by norm_num), fun x y hxy ↦ ?_⟩
  set k : ℤ := ⌊min x y⌋
  have hk_le : (k : ℝ) ≤ min x y := Int.floor_le (min x y)
  have hlt_k : min x y < (k : ℝ) + 1 := Int.lt_floor_add_one (min x y)
  have hxy_d : |x - y| < δ := lt_of_lt_of_le (by simpa [Real.dist_eq] using hxy) (min_le_left _ _)
  have hxy_h : |x - y| < 1 / 2 :=
    lt_of_lt_of_le (by simpa [Real.dist_eq] using hxy) (min_le_right _ _)
  have hx_mem : x - (k : ℝ) ∈ Icc (0 : ℝ) 2 := by
    constructor
    · linarith [min_le_left x y]
    · rcases le_total x y with h | h
      · rw [min_eq_left h] at hlt_k; linarith
      · rw [min_eq_right h] at hlt_k; linarith [(abs_lt.mp hxy_h).2]
  have hy_mem : y - (k : ℝ) ∈ Icc (0 : ℝ) 2 := by
    constructor
    · linarith [min_le_right x y]
    · rcases le_total x y with h | h
      · rw [min_eq_left h] at hlt_k; linarith [(abs_lt.mp hxy_h).1]
      · rw [min_eq_right h] at hlt_k; linarith
  have hfx : f (x - (k : ℝ)) = f x := by
    have := hp.int_mul (-k) x
    simpa [sub_eq_add_neg, mul_one] using this
  have hfy : f (y - (k : ℝ)) = f y := by
    have := hp.int_mul (-k) y
    simpa [sub_eq_add_neg, mul_one] using this
  rw [← hfx, ← hfy]
  refine hδ (x - (k : ℝ)) hx_mem (y - (k : ℝ)) hy_mem ?_
  rw [Real.dist_eq]
  simpa [sub_sub_sub_cancel_right] using hxy_d

/-! ### 2. Truncated Gaussian integral bounds -/

private lemma integral_exp_neg_mul_Ioi {c δ : ℝ} (hc : 0 < c) :
    (∫ x in Ioi δ, Real.exp (-c * x)) = Real.exp (-c * δ) / c := by
  have hderiv : ∀ x ∈ Ici δ,
      HasDerivAt (fun t : ℝ ↦ -Real.exp (-c * t) / c) (Real.exp (-c * x)) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -c * t) (-c) x := by
      simpa using (hasDerivAt_id x).const_mul (-c)
    have h2 := ((Real.hasDerivAt_exp (-c * x)).comp x h1).neg.div_const c
    have heq : -(Real.exp (-c * x) * -c) / c = Real.exp (-c * x) := by field_simp [hc.ne']
    rw [heq] at h2
    exact h2
  have htend : Tendsto (fun t : ℝ ↦ -Real.exp (-c * t) / c) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ -c * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) tendsto_id
    simpa using ((Real.tendsto_exp_atBot.comp h1).neg).div_const c
  have hint : IntegrableOn (fun x : ℝ ↦ Real.exp (-c * x)) (Ioi δ) volume :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) δ
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  rw [hval]; ring

private lemma integral_exp_neg_mul_sq_le {b δ : ℝ} (hb : 0 < b) (hδ : 0 ≤ δ) :
    (∫ θ in (-δ)..δ, Real.exp (-b * θ ^ 2)) ≤ Real.sqrt (Real.pi / b) := by
  have hint : Integrable (fun x : ℝ ↦ Real.exp (-b * x ^ 2)) volume :=
    integrable_exp_neg_mul_sq hb
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_gaussian b]
  exact setIntegral_le_integral hint (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)

private lemma sqrt_div_sub_integral_exp_neg_mul_sq_le {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ) :
    Real.sqrt (Real.pi / b) - (∫ θ in (-δ)..δ, Real.exp (-b * θ ^ 2)) ≤
      2 * Real.exp (-b * δ ^ 2) / (b * δ) := by
  have hint : Integrable (fun x : ℝ ↦ Real.exp (-b * x ^ 2)) volume :=
    integrable_exp_neg_mul_sq hb
  have hsplit := integral_add_compl (s := Ioc (-δ) δ) measurableSet_Ioc hint
  rw [integral_gaussian b, ← intervalIntegral.integral_of_le (by linarith : -δ ≤ δ)] at hsplit
  have hcompl_eq : (Ioc (-δ) δ)ᶜ = Iic (-δ) ∪ Ioi δ := by
    ext x; simp only [mem_compl_iff, mem_Ioc, mem_union, mem_Iic, mem_Ioi]; push Not
    exact ⟨fun h ↦ by
        rcases le_or_gt x (-δ) with hx | hx
        · exact Or.inl hx
        · exact Or.inr (h hx),
      fun h hx ↦ by rcases h with h | h <;> linarith⟩
  have hdisj : Disjoint (Iic (-δ)) (Ioi δ) :=
    Set.disjoint_left.mpr fun x h1 h2 ↦ by simp only [mem_Iic, mem_Ioi] at h1 h2; linarith
  have hcompl_int : (∫ x in (Ioc (-δ) δ)ᶜ, Real.exp (-b * x ^ 2)) =
      (∫ x in Iic (-δ), Real.exp (-b * x ^ 2)) + ∫ x in Ioi δ, Real.exp (-b * x ^ 2) := by
    rw [hcompl_eq, setIntegral_union hdisj measurableSet_Ioi hint.integrableOn hint.integrableOn]
  have hsym : (∫ x in Iic (-δ), Real.exp (-b * x ^ 2)) = ∫ x in Ioi δ, Real.exp (-b * x ^ 2) := by
    have h1 : (∫ x in Iic (-δ), Real.exp (-b * x ^ 2)) =
        ∫ x in Ici δ, Real.exp (-b * x ^ 2) := by
      rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ici,
        ← MeasureTheory.integral_neg_eq_self]
      congr 1; ext x
      simp only [Set.indicator_apply, mem_Iic, mem_Ici]
      split_ifs with h1 h2 h2
      · ring_nf
      · linarith
      · linarith
      · rfl
    rw [h1, integral_Ici_eq_integral_Ioi]
  have htail : (∫ x in Ioi δ, Real.exp (-b * x ^ 2)) ≤ Real.exp (-b * δ ^ 2) / (b * δ) := by
    have hdom : IntegrableOn (fun x : ℝ ↦ Real.exp (-(b * δ) * x)) (Ioi δ) volume :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (mul_pos hb hδ)) δ
    have hle : (∫ x in Ioi δ, Real.exp (-b * x ^ 2)) ≤
        ∫ x in Ioi δ, Real.exp (-(b * δ) * x) := by
      refine setIntegral_mono_on hint.integrableOn hdom measurableSet_Ioi fun x hx ↦ ?_
      rw [mem_Ioi] at hx
      have hsq : δ * x ≤ x ^ 2 := by nlinarith
      exact Real.exp_le_exp.mpr (by nlinarith)
    rw [integral_exp_neg_mul_Ioi (mul_pos hb hδ)] at hle
    simpa [show -(b * δ) * δ = -b * δ ^ 2 by ring] using hle
  have h2mul : 2 * (Real.exp (-b * δ ^ 2) / (b * δ)) = 2 * Real.exp (-b * δ ^ 2) / (b * δ) := by
    ring
  linarith [hsplit, hcompl_int, hsym, htail, h2mul]

/-! ### 3. Explicit saddle parameter `saddleT n` and elementary asymptotics -/

private noncomputable def saddleT (n : ℕ) : ℝ :=
  (Real.log (n : ℝ) - Real.log (Real.log (n : ℝ))) / (Real.log 2 * (n : ℝ))

private noncomputable def saddleL (n : ℕ) : ℝ :=
  Real.log (1 / saddleT n)

private noncomputable def saddleDelta (n : ℕ) : ℝ :=
  saddleT n * (saddleL n) ^ (-(3 / 8 : ℝ))

private lemma tendsto_log_natCast : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_log_log_natCast :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_natCast

private lemma tendsto_log_log_div_log :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 1 one_ne_zero).comp
    tendsto_log_natCast
  simpa [Function.comp_def] using h

private lemma tendsto_log_log_sq_div_log :
    Tendsto (fun n : ℕ ↦ (Real.log (Real.log (n : ℝ))) ^ 2 / Real.log (n : ℝ)) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 2 one_ne_zero).comp
    tendsto_log_natCast
  simpa [Function.comp_def] using h

private lemma eventually_saddleT_pos : ∀ᶠ n : ℕ in atTop, 0 < saddleT n := by
  filter_upwards [eventually_ge_atTop 3, tendsto_log_natCast.eventually_gt_atTop 1,
    tendsto_log_log_div_log.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with
    n hn hlog hrat
  have hll : Real.log (Real.log (n : ℝ)) < Real.log (n : ℝ) := by
    have := (div_lt_iff₀ (by linarith : 0 < Real.log (n : ℝ))).mp hrat; linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  dsimp [saddleT]
  exact _root_.div_pos (by linarith) (mul_pos hl2 hn_pos)

private lemma tendsto_saddleT_zero : Tendsto saddleT atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 1 one_ne_zero).comp
        tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ ↦ (1 - Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) *
      (Real.log (n : ℝ) / (n : ℝ)) / Real.log 2) atTop (𝓝 0) := by
    have hsub : Tendsto (fun n : ℕ ↦ 1 - Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))
        atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_log_log_div_log
    simpa using (hsub.mul h1).div_const (Real.log 2)
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 3, tendsto_log_natCast.eventually_gt_atTop 0] with n hn hlog
  dsimp [saddleT]
  have hl2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  field_simp [hlog.ne', hl2, hn0]

private lemma tendsto_saddleL_atTop : Tendsto saddleL atTop atTop := by
  have h0 : Tendsto saddleT atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_saddleT_zero
      eventually_saddleT_pos
  have hinv : Tendsto (fun n : ℕ ↦ 1 / saddleT n) atTop atTop := by
    simpa [Function.comp_def, one_div] using tendsto_inv_nhdsGT_zero.comp h0
  exact Real.tendsto_log_atTop.comp hinv

private lemma eventually_saddleL_eq :
    ∀ᶠ n : ℕ in atTop,
      saddleL n = (Real.log (n : ℝ) - Real.log (Real.log (n : ℝ))) + Real.log (Real.log 2) -
        Real.log (1 - Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) := by
  filter_upwards [eventually_ge_atTop 3, tendsto_log_natCast.eventually_gt_atTop 1,
    tendsto_log_log_div_log.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with
    n hn hlog hrat
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h1m_pos : 0 < 1 - Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) := by linarith
  have hdiff_eq : Real.log (n : ℝ) - Real.log (Real.log (n : ℝ)) =
      Real.log (n : ℝ) * (1 - Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) := by
    field_simp [hlog.ne']
  have hdiff_pos : 0 < Real.log (n : ℝ) - Real.log (Real.log (n : ℝ)) := by
    rw [hdiff_eq]; exact mul_pos (by linarith) h1m_pos
  have hinv : 1 / saddleT n =
      (Real.log 2 * (n : ℝ)) / (Real.log (n : ℝ) - Real.log (Real.log (n : ℝ))) := by
    dsimp [saddleT]; rw [one_div_div]
  dsimp [saddleL]
  conv_lhs =>
    rw [hinv, Real.log_div (mul_pos hl2 hn_pos).ne' hdiff_pos.ne', Real.log_mul hl2.ne' hn_pos.ne',
      hdiff_eq, Real.log_mul (by linarith : Real.log (n : ℝ) ≠ 0) h1m_pos.ne']
  ring

private lemma tendsto_log_one_sub_log_log_div :
    Tendsto (fun n : ℕ ↦ Real.log (1 - Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)))
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ 1 - Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))
      atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_log_log_div_log
  simpa [Function.comp_def, Real.log_one] using (Real.continuousAt_log one_ne_zero).tendsto.comp h1

private lemma tendsto_saddleL_div_log :
    Tendsto (fun n : ℕ ↦ saddleL n / Real.log (n : ℝ)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ 1 - Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) +
      Real.log (Real.log 2) / Real.log (n : ℝ) -
      Real.log (1 - Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) / Real.log (n : ℝ))
      atTop (𝓝 1) := by
    have hinv_log : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_log_natCast
    have h3 : Tendsto (fun n : ℕ ↦ Real.log (Real.log 2) / Real.log (n : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using hinv_log.const_mul (Real.log (Real.log 2))
    have h4 : Tendsto (fun n : ℕ ↦
        Real.log (1 - Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) / Real.log (n : ℝ))
        atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using tendsto_log_one_sub_log_log_div.mul hinv_log
    simpa using ((((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_log_log_div_log).add h3).sub h4)
  refine h1.congr' ?_
  filter_upwards [eventually_saddleL_eq, tendsto_log_natCast.eventually_gt_atTop 0] with n hL hlog
  rw [hL]; field_simp [hlog.ne']

private lemma tendsto_log_saddleL_sub_log_log :
    Tendsto (fun n : ℕ ↦ Real.log (saddleL n) - Real.log (Real.log (n : ℝ))) atTop (𝓝 0) := by
  have h := (Real.continuousAt_log one_ne_zero).tendsto.comp tendsto_saddleL_div_log
  rw [Real.log_one] at h
  refine h.congr' ?_
  filter_upwards [tendsto_saddleL_atTop.eventually_gt_atTop 0,
    tendsto_log_natCast.eventually_gt_atTop 0] with n hL hlog
  exact Real.log_div hL.ne' hlog.ne'

private lemma abs_neg_log_one_sub_sub_le_two_sq {u : ℝ} (hu1 : u ≤ 1 / 2) :
    |-Real.log (1 - u) - u| ≤ 2 * u ^ 2 := by
  have h1m : 0 < 1 - u := by linarith
  have hlo : u ≤ -Real.log (1 - u) := by linarith [Real.log_le_sub_one_of_pos h1m]
  have hhi : -Real.log (1 - u) ≤ u / (1 - u) := by
    have hinv : Real.log ((1 - u)⁻¹) ≤ (1 - u)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr h1m)
    rw [Real.log_inv] at hinv
    have heq : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp [h1m.ne']; ring
    linarith
  rw [abs_of_nonneg (by linarith)]
  have hdiff : u / (1 - u) - u = u ^ 2 / (1 - u) := by field_simp [h1m.ne']; ring
  have hle : u ^ 2 / (1 - u) ≤ 2 * u ^ 2 := by rw [div_le_iff₀ h1m]; nlinarith [sq_nonneg u]
  linarith

private lemma eventually_saddle_deriv_bounds :
    ∃ C₁ > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (deriv binaryPartitionLogGen (saddleT n : ℂ)).im = 0 ∧
      (deriv (deriv binaryPartitionLogGen) (saddleT n : ℂ)).im = 0 ∧
      |(n : ℝ) + 2 + (deriv binaryPartitionLogGen (saddleT n : ℂ)).re| ≤ C₁ / saddleT n ∧
      |(deriv (deriv binaryPartitionLogGen) (saddleT n : ℂ)).re -
        saddleL n / ((saddleT n) ^ 2 * Real.log 2)| ≤ C₁ / (saddleT n) ^ 2 := by
  obtain ⟨Cd, hCd_pos, hCd⟩ := exists_binaryPartitionLogGen_deriv_bounds
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C₁ : ℝ := Cd + (|Real.log (Real.log 2)| + 2) / Real.log 2 + 2
  refine ⟨C₁, by positivity, ?_⟩
  filter_upwards [eventually_saddleT_pos,
    tendsto_saddleT_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    eventually_saddleL_eq,
    tendsto_log_log_div_log.eventually (Ioo_mem_nhds (by norm_num : -(1 / 2 : ℝ) < 0)
      (by norm_num : (0 : ℝ) < 1 / 2)),
    eventually_ge_atTop 3] with n ht_pos ht_half hL_eq hrat hn3
  obtain ⟨him1, him2, hd1, hd2⟩ := hCd (saddleT n) ⟨ht_pos, ht_half⟩
  have hre1 : |(deriv binaryPartitionLogGen (saddleT n : ℂ)).re -
      (-saddleL n / (saddleT n * Real.log 2))| ≤ Cd / saddleT n := by
    have h := Complex.abs_re_le_norm
      (deriv binaryPartitionLogGen (saddleT n : ℂ) -
        ((-Real.log (1 / saddleT n) / (saddleT n * Real.log 2) : ℝ) : ℂ))
    have hle := h.trans hd1
    rw [Complex.sub_re, Complex.ofReal_re] at hle
    exact hle
  have hre2 : |(deriv (deriv binaryPartitionLogGen) (saddleT n : ℂ)).re -
      saddleL n / ((saddleT n) ^ 2 * Real.log 2)| ≤ Cd / (saddleT n) ^ 2 := by
    have h := Complex.abs_re_le_norm
      (deriv (deriv binaryPartitionLogGen) (saddleT n : ℂ) -
        ((Real.log (1 / saddleT n) / ((saddleT n) ^ 2 * Real.log 2) : ℝ) : ℂ))
    have hle := h.trans hd2
    rw [Complex.sub_re, Complex.ofReal_re] at hle
    exact hle
  have hlog_small : |Real.log (1 - Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))| ≤ 2 := by
    have h1m : 1 / 2 ≤ 1 - Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) := by linarith [hrat.2]
    have h1m_le : 1 - Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) ≤ 3 / 2 := by linarith [hrat.1]
    have hhi : Real.log (1 - Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) ≤ 1 / 2 := by
      linarith [Real.log_le_sub_one_of_pos (by linarith :
        0 < 1 - Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))]
    have hlo : -1 ≤ Real.log (1 - Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) := by
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith :
        0 < 1 - Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)))
      rw [Real.log_inv] at h1
      have h2 : (1 - Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))⁻¹ ≤ 2 :=
        (inv_le_iff_one_le_mul₀' (by linarith)).mpr (by linarith)
      linarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hmatch : |(n : ℝ) - saddleL n / (saddleT n * Real.log 2)| ≤
      (|Real.log (Real.log 2)| + 2) / Real.log 2 / saddleT n := by
    have hnt : (n : ℝ) * (saddleT n * Real.log 2) =
        Real.log (n : ℝ) - Real.log (Real.log (n : ℝ)) := by
      dsimp [saddleT]; field_simp [hl2.ne', (by positivity : (n : ℝ) ≠ 0)]
    have hsub : (n : ℝ) - saddleL n / (saddleT n * Real.log 2) =
        (-Real.log (Real.log 2) +
          Real.log (1 - Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))) /
        (saddleT n * Real.log 2) := by
      have hden : saddleT n * Real.log 2 ≠ 0 := (mul_pos ht_pos hl2).ne'
      rw [sub_div' hden, hnt, hL_eq]; congr 1; ring
    rw [hsub, abs_div, abs_of_pos (mul_pos ht_pos hl2), div_div, mul_comm (Real.log 2)]
    refine div_le_div_of_nonneg_right ?_ (mul_pos ht_pos hl2).le
    have htri := abs_add_le (-Real.log (Real.log 2))
      (Real.log (1 - Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)))
    rw [abs_neg] at htri; linarith
  have h2_le : (2 : ℝ) ≤ 2 / saddleT n := by
    rw [le_div_iff₀ ht_pos]; linarith
  refine ⟨him1, him2, ?_, ?_⟩
  · have htri : |(n : ℝ) + 2 + (deriv binaryPartitionLogGen (saddleT n : ℂ)).re| ≤
        |(n : ℝ) - saddleL n / (saddleT n * Real.log 2)| + 2 +
        |(deriv binaryPartitionLogGen (saddleT n : ℂ)).re -
          (-saddleL n / (saddleT n * Real.log 2))| := by
      have hid : (n : ℝ) + 2 + (deriv binaryPartitionLogGen (saddleT n : ℂ)).re =
          ((n : ℝ) - saddleL n / (saddleT n * Real.log 2)) + 2 +
          ((deriv binaryPartitionLogGen (saddleT n : ℂ)).re -
            (-saddleL n / (saddleT n * Real.log 2))) := by ring
      rw [hid]
      have h1 := abs_add_le
        (((n : ℝ) - saddleL n / (saddleT n * Real.log 2)) + 2)
        ((deriv binaryPartitionLogGen (saddleT n : ℂ)).re -
          (-saddleL n / (saddleT n * Real.log 2)))
      have h2 := abs_add_le ((n : ℝ) - saddleL n / (saddleT n * Real.log 2)) (2 : ℝ)
      rw [abs_of_pos (zero_lt_two : (0 : ℝ) < 2)] at h2; linarith
    have hsum : (|Real.log (Real.log 2)| + 2) / Real.log 2 / saddleT n + 2 / saddleT n +
        Cd / saddleT n = C₁ / saddleT n := by dsimp [C₁]; ring
    linarith
  · have hCd_le : Cd ≤ C₁ := by
      dsimp [C₁]; linarith [div_nonneg (add_nonneg (abs_nonneg (Real.log (Real.log 2)))
        (zero_le_two : (0 : ℝ) ≤ 2)) hl2.le]
    exact le_trans hre2 (div_le_div_of_nonneg_right hCd_le (sq_nonneg _))

private lemma tendsto_saddle_second_deriv_ratio :
    Tendsto
      (fun n : ℕ ↦ (deriv (deriv binaryPartitionLogGen) (saddleT n : ℂ)).re /
        (saddleL n / ((saddleT n) ^ 2 * Real.log 2)))
      atTop (𝓝 1) := by
  obtain ⟨C₁, hC₁, hbd⟩ := eventually_saddle_deriv_bounds
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hzero : Tendsto (fun n : ℕ ↦ C₁ * Real.log 2 / saddleL n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_saddleL_atTop
  rw [Metric.tendsto_atTop] at hzero ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hzero ε hε
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hbd.and (eventually_saddleT_pos.and
    (tendsto_saddleL_atTop.eventually_gt_atTop 0)))
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  obtain ⟨⟨_, _, _, hd2⟩, ht_pos, hL_pos⟩ := hN₂ n (le_of_max_le_right hn)
  have h1 := hN₁ n (le_of_max_le_left hn)
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h1
  rw [Real.dist_eq]
  have hden_pos : 0 < saddleL n / ((saddleT n) ^ 2 * Real.log 2) := by positivity
  have heq : (deriv (deriv binaryPartitionLogGen) (saddleT n : ℂ)).re /
      (saddleL n / ((saddleT n) ^ 2 * Real.log 2)) - 1 =
      ((deriv (deriv binaryPartitionLogGen) (saddleT n : ℂ)).re -
        saddleL n / ((saddleT n) ^ 2 * Real.log 2)) /
      (saddleL n / ((saddleT n) ^ 2 * Real.log 2)) := by
    field_simp [hden_pos.ne']
  rw [heq, abs_div, abs_of_pos hden_pos]
  calc |(deriv (deriv binaryPartitionLogGen) (saddleT n : ℂ)).re -
          saddleL n / ((saddleT n) ^ 2 * Real.log 2)| /
        (saddleL n / ((saddleT n) ^ 2 * Real.log 2))
      ≤ (C₁ / (saddleT n) ^ 2) / (saddleL n / ((saddleT n) ^ 2 * Real.log 2)) :=
        div_le_div_of_nonneg_right hd2 hden_pos.le
    _ = C₁ * Real.log 2 / saddleL n := by field_simp [ht_pos.ne', hL_pos.ne', hl2.ne']
    _ < ε := h1

/-! ### 4. Main-arc and minor-arc integral estimates -/

private lemma continuous_divisorChainGen_arc {t : ℝ} (ht : 0 < t) :
    Continuous fun θ : ℝ ↦ divisorChainGen (Complex.exp (-(t : ℂ) + Complex.I * θ)) := by
  have hnorm_lt : ∀ θ : ℝ, ‖Complex.exp (-(t : ℂ) + Complex.I * θ)‖ = Real.exp (-t) := fun θ ↦ by
    rw [Complex.norm_exp]; simp
  have hlt1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  have hsum_maj : Summable fun n : ℕ ↦ (divisorChainCount n : ℝ) * (Real.exp (-t)) ^ n := by
    have h := (summable_divisorChainCount_mul_pow
      (z := (Real.exp (-t) : ℂ))
      (by rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]; exact hlt1)).norm
    refine h.congr fun n ↦ ?_
    rw [norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  have heq : (fun θ : ℝ ↦ divisorChainGen (Complex.exp (-(t : ℂ) + Complex.I * θ))) =
      fun θ : ℝ ↦ ∑' n : ℕ, (divisorChainCount n : ℂ) *
        (Complex.exp (-(t : ℂ) + Complex.I * θ)) ^ n :=
    funext fun θ ↦ divisorChainGen_def _
  rw [heq]
  refine continuous_tsum (fun n ↦ ?_) hsum_maj fun n θ ↦ ?_
  · exact continuous_const.mul ((Complex.continuous_exp.comp
      (continuous_const.add (continuous_const.mul Complex.continuous_ofReal))).pow n)
  · rw [norm_mul, Complex.norm_natCast, norm_pow, hnorm_lt]

private lemma norm_minor_arc_sum_le {t δ : ℝ} (ht : 0 < t) (hδ0 : 0 < δ) (hδπ : δ < Real.pi)
    (n : ℕ) :
    ‖∫ θ in (-Real.pi)..(-δ), divisorChainGen (Complex.exp (-(t : ℂ) + Complex.I * θ)) *
        Complex.exp (-(Complex.I * (n : ℂ) * θ))‖ +
      ‖∫ θ in δ..Real.pi, divisorChainGen (Complex.exp (-(t : ℂ) + Complex.I * θ)) *
        Complex.exp (-(Complex.I * (n : ℂ) * θ))‖ ≤
      ∫ θ in (-Real.pi)..Real.pi,
        if δ ≤ |θ| then ‖divisorChainGen (Complex.exp (-(t : ℂ) + Complex.I * θ))‖ else 0 := by
  have hnorm_phase : ∀ θ : ℝ, ‖Complex.exp (-(Complex.I * (n : ℂ) * θ))‖ = 1 := fun θ ↦ by
    rw [Complex.norm_exp]; simp
  have hcont_g : Continuous fun θ : ℝ ↦
      ‖divisorChainGen (Complex.exp (-(t : ℂ) + Complex.I * θ))‖ :=
    (continuous_divisorChainGen_arc ht).norm
  have h1 : ‖∫ θ in (-Real.pi)..(-δ), divisorChainGen (Complex.exp (-(t : ℂ) + Complex.I * θ)) *
        Complex.exp (-(Complex.I * (n : ℂ) * θ))‖ ≤
      ∫ θ in (-Real.pi)..(-δ), ‖divisorChainGen (Complex.exp (-(t : ℂ) + Complex.I * θ))‖ := by
    refine le_trans (intervalIntegral.norm_integral_le_integral_norm (by linarith)) ?_
    refine le_of_eq (intervalIntegral.integral_congr fun θ _ ↦ ?_)
    rw [norm_mul, hnorm_phase, mul_one]
  have h2 : ‖∫ θ in δ..Real.pi, divisorChainGen (Complex.exp (-(t : ℂ) + Complex.I * θ)) *
        Complex.exp (-(Complex.I * (n : ℂ) * θ))‖ ≤
      ∫ θ in δ..Real.pi, ‖divisorChainGen (Complex.exp (-(t : ℂ) + Complex.I * θ))‖ := by
    refine le_trans (intervalIntegral.norm_integral_le_integral_norm (by linarith)) ?_
    refine le_of_eq (intervalIntegral.integral_congr fun θ _ ↦ ?_)
    rw [norm_mul, hnorm_phase, mul_one]
  set F : ℝ → ℝ := fun θ ↦
    if δ ≤ |θ| then ‖divisorChainGen (Complex.exp (-(t : ℂ) + Complex.I * θ))‖ else 0
  have hF_int : ∀ a b : ℝ, IntervalIntegrable F volume a b := fun a b ↦ by
    have hmeas : MeasurableSet {θ : ℝ | δ ≤ |θ|} :=
      (isClosed_le continuous_const continuous_abs).measurableSet
    have hpw : F = Set.indicator {θ : ℝ | δ ≤ |θ|}
        (fun θ ↦ ‖divisorChainGen (Complex.exp (-(t : ℂ) + Complex.I * θ))‖) := by
      ext θ; simp [F, Set.indicator]
    rw [hpw]
    exact ⟨hcont_g.integrableOn_Ioc.indicator hmeas, hcont_g.integrableOn_Ioc.indicator hmeas⟩
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hF_int (-Real.pi) (-δ)) (hF_int (-δ) δ)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hF_int (-Real.pi) δ) (hF_int δ Real.pi)
  have hL : (∫ θ in (-Real.pi)..(-δ), F θ) =
      ∫ θ in (-Real.pi)..(-δ), ‖divisorChainGen (Complex.exp (-(t : ℂ) + Complex.I * θ))‖ := by
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at hθ
    have hge : δ ≤ |θ| := by rw [abs_of_nonpos (by linarith [hθ.2])]; linarith [hθ.2]
    simp [F, hge]
  have hR : (∫ θ in δ..Real.pi, F θ) =
      ∫ θ in δ..Real.pi, ‖divisorChainGen (Complex.exp (-(t : ℂ) + Complex.I * θ))‖ := by
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at hθ
    have hge : δ ≤ |θ| := by rw [abs_of_nonneg (by linarith [hθ.1])]; exact hθ.1
    simp [F, hge]
  have hM : (∫ θ in (-δ)..δ, F θ) = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine MeasureTheory.integral_eq_zero_of_ae ?_
    have hne : ∀ᵐ θ ∂volume, θ ≠ δ := by
      rw [MeasureTheory.ae_iff]; simp
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with θ hθ hθ_ne
    have hlt : |θ| < δ := abs_lt.mpr ⟨hθ.1, lt_of_le_of_ne hθ.2 hθ_ne⟩
    simp [F, not_le.mpr hlt]
  linarith

private lemma main_arc_integrand_factor {t θ : ℝ} (ht : 0 < t) (n : ℕ)
    (hd1_im : (deriv binaryPartitionLogGen (t : ℂ)).im = 0)
    (hd2_im : (deriv (deriv binaryPartitionLogGen) (t : ℂ)).im = 0) :
    let a : ℝ := (deriv (deriv binaryPartitionLogGen) (t : ℂ)).re
    let E : ℂ :=
      (binaryPartitionLogGen ((t : ℂ) - Complex.I * θ) -
        (binaryPartitionLogGen (t : ℂ) - Complex.I * θ * deriv binaryPartitionLogGen (t : ℂ) -
          ((θ ^ 2 / 2 : ℝ) : ℂ) * deriv (deriv binaryPartitionLogGen) (t : ℂ))) -
        Complex.I * θ * (((n : ℝ) + 2 + (deriv binaryPartitionLogGen (t : ℂ)).re : ℝ) : ℂ)
    divisorChainGen (Complex.exp (-(t : ℂ) + Complex.I * θ)) *
        Complex.exp (-(Complex.I * (n : ℂ) * θ)) =
      Complex.exp (binaryPartitionLogGen (t : ℂ)) *
        (Complex.exp (2 * (t : ℂ)) *
          divisorChainRatio (Complex.exp (-(t : ℂ) + Complex.I * θ)) * Complex.exp E) *
        (Real.exp (-(a / 2) * θ ^ 2) : ℂ) := by
  intro a E
  set z : ℂ := Complex.exp (-(t : ℂ) + Complex.I * θ)
  set d₁ : ℝ := (deriv binaryPartitionLogGen (t : ℂ)).re
  have hz_lt : ‖z‖ < 1 := by
    dsimp [z]; rw [Complex.norm_exp]; simp [Real.exp_lt_one_iff, ht]
  have hz2_ne : z ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.exp_ne_zero _)
  have hratio := divisorChainGen_eq_binaryPartitionGen_mul_ratio hz_lt
  have hF : divisorChainGen z = z ^ (-2 : ℤ) * (binaryPartitionGen z * divisorChainRatio z) := by
    rw [zpow_neg, zpow_two, ← sq, ← hratio, inv_mul_cancel_left₀ hz2_ne]
  have hz_inv2 : z ^ (-2 : ℤ) = Complex.exp (2 * (t : ℂ) - Complex.I * 2 * θ) := by
    dsimp [z]; rw [zpow_neg, zpow_two, ← Complex.exp_add, ← Complex.exp_neg]; congr 1; ring
  have hB : binaryPartitionGen z =
      Complex.exp (binaryPartitionLogGen ((t : ℂ) - Complex.I * θ)) := by
    have hre : 0 < ((t : ℂ) - Complex.I * θ).re := by simp [ht]
    have h := exp_binaryPartitionLogGen hre
    rw [show -((t : ℂ) - Complex.I * θ) = -(t : ℂ) + Complex.I * θ by ring] at h
    exact h.symm
  have hd1_eq : deriv binaryPartitionLogGen (t : ℂ) = (d₁ : ℂ) := by
    apply Complex.ext <;> simp [d₁, hd1_im]
  have hd2_eq : deriv (deriv binaryPartitionLogGen) (t : ℂ) = (a : ℂ) := by
    apply Complex.ext <;> simp [a, hd2_im]
  have hexp_comb :
      Complex.exp (2 * (t : ℂ) - Complex.I * 2 * θ) *
        Complex.exp (binaryPartitionLogGen ((t : ℂ) - Complex.I * θ)) *
        Complex.exp (-(Complex.I * (n : ℂ) * θ)) =
      Complex.exp (binaryPartitionLogGen (t : ℂ)) *
        Complex.exp (2 * (t : ℂ)) * Complex.exp E * (Real.exp (-(a / 2) * θ ^ 2) : ℂ) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    dsimp only [E]
    change _ = _ + _ + (_ - (_ - _ * deriv binaryPartitionLogGen (t : ℂ) -
      _ * deriv (deriv binaryPartitionLogGen) (t : ℂ)) - _ * (((n : ℝ) + 2 + d₁ : ℝ) : ℂ)) + _
    rw [hd1_eq, hd2_eq]
    push_cast; ring
  rw [hF, hz_inv2, hB]
  calc Complex.exp (2 * (t : ℂ) - Complex.I * 2 * θ) *
          (Complex.exp (binaryPartitionLogGen ((t : ℂ) - Complex.I * θ)) * divisorChainRatio z) *
          Complex.exp (-(Complex.I * (n : ℂ) * θ))
      = (Complex.exp (2 * (t : ℂ) - Complex.I * 2 * θ) *
          Complex.exp (binaryPartitionLogGen ((t : ℂ) - Complex.I * θ)) *
          Complex.exp (-(Complex.I * (n : ℂ) * θ))) * divisorChainRatio z := by ring
    _ = (Complex.exp (binaryPartitionLogGen (t : ℂ)) *
          Complex.exp (2 * (t : ℂ)) * Complex.exp E * (Real.exp (-(a / 2) * θ ^ 2) : ℂ)) *
          divisorChainRatio z := by rw [hexp_comb]
    _ = Complex.exp (binaryPartitionLogGen (t : ℂ)) *
          (Complex.exp (2 * (t : ℂ)) * divisorChainRatio z * Complex.exp E) *
          (Real.exp (-(a / 2) * θ ^ 2) : ℂ) := by ring

private lemma saddle_gauss_comparison {t L a ε : ℝ} (ht : 0 < t) (hL256 : 256 ≤ L)
    (hε : 0 < ε) (ha_ge : L / (2 * t ^ 2 * Real.log 2) ≤ a)
    (htl : Real.exp (-L ^ (1 / 4 : ℝ) / (4 * Real.log 2)) ≤ ε / 20) :
    let δ : ℝ := t * L ^ (-(3 / 8 : ℝ))
    let M₀ : ℝ := Real.sqrt (Real.log 2 / (2 * Real.pi)) * (t / Real.sqrt L)
    let G : ℝ := Real.sqrt (2 * Real.pi / a) / (2 * Real.pi)
    let Gδ : ℝ := (∫ θ in (-δ)..δ, Real.exp (-(a / 2) * θ ^ 2)) / (2 * Real.pi)
    0 < a ∧ 0 < δ ∧ δ ≤ t / 6 ∧ G ≤ 2 * M₀ ∧ Gδ ≤ G ∧ G - Gδ ≤ (ε / 5) * M₀ := by
  intro δ M₀ G Gδ
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpi : 0 < Real.pi := Real.pi_pos
  have hL_pos : 0 < L := by linarith
  have ha_pos : 0 < a := lt_of_lt_of_le (by positivity) ha_ge
  have hb_pos : 0 < a / 2 := half_pos ha_pos
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hM₀_pos : 0 < M₀ := by dsimp [M₀]; positivity
  have hL38_ge : (8 : ℝ) ≤ L ^ (3 / 8 : ℝ) := by
    have h1 : (8 : ℝ) ^ (8 : ℕ) ≤ L ^ (3 : ℕ) :=
      le_trans (by norm_num : (8 : ℝ) ^ (8 : ℕ) ≤ 256 ^ (3 : ℕ))
        (pow_le_pow_left₀ (by norm_num) hL256 3)
    calc (8 : ℝ) = ((8 : ℝ) ^ (8 : ℕ)) ^ (1 / 8 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (L ^ (3 : ℕ)) ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      _ = L ^ (3 / 8 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; norm_num
  have hδ_le_t6 : δ ≤ t / 6 := by
    dsimp [δ]; rw [Real.rpow_neg hL_pos.le, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left ht.le (by norm_num) (by linarith)
  have hG_le_2M₀ : G ≤ 2 * M₀ := by
    have h1 : 2 * Real.pi / a ≤ 4 * Real.pi * Real.log 2 * t ^ 2 / L := by
      rw [div_le_div_iff₀ ha_pos hL_pos]
      have hmul := mul_le_mul_of_nonneg_right ha_ge
        (by positivity : 0 ≤ 4 * Real.pi * t ^ 2 * Real.log 2)
      have hsimp : L / (2 * t ^ 2 * Real.log 2) * (4 * Real.pi * t ^ 2 * Real.log 2) =
          2 * Real.pi * L := by field_simp [ht.ne', hl2.ne']; ring
      linarith
    have h2 : Real.sqrt (4 * Real.pi * Real.log 2 * t ^ 2 / L) / (2 * Real.pi) =
        Real.sqrt 2 * M₀ := by
      dsimp [M₀]
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq ht.le]
      have hpi2 : Real.sqrt (4 * Real.pi * Real.log 2) / (2 * Real.pi) =
          Real.sqrt 2 * Real.sqrt (Real.log 2 / (2 * Real.pi)) := by
        rw [Real.sqrt_div hl2.le,
          show 4 * Real.pi * Real.log 2 = 2 * (2 * Real.pi) * Real.log 2 by ring,
          Real.sqrt_mul (by positivity : 0 ≤ 2 * (2 * Real.pi)),
          Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have hsqp : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
          Real.mul_self_sqrt (by positivity)
        field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne']
        nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg (Real.log 2)]
      calc Real.sqrt (4 * Real.pi * Real.log 2) * t / Real.sqrt L / (2 * Real.pi)
          = (Real.sqrt (4 * Real.pi * Real.log 2) / (2 * Real.pi)) * (t / Real.sqrt L) := by ring
        _ = Real.sqrt 2 * (Real.sqrt (Real.log 2 / (2 * Real.pi)) * (t / Real.sqrt L)) := by
            rw [hpi2]; ring
    have hsq2 : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    calc G ≤ Real.sqrt (4 * Real.pi * Real.log 2 * t ^ 2 / L) / (2 * Real.pi) :=
          div_le_div_of_nonneg_right (Real.sqrt_le_sqrt h1) (by positivity)
      _ = Real.sqrt 2 * M₀ := h2
      _ ≤ 2 * M₀ := mul_le_mul_of_nonneg_right hsq2 hM₀_pos.le
  have hGδ_le_G : Gδ ≤ G := by
    dsimp [Gδ, G]
    rw [show 2 * Real.pi / a = Real.pi / (a / 2) by ring]
    exact div_le_div_of_nonneg_right (integral_exp_neg_mul_sq_le hb_pos hδ_pos.le) (by positivity)
  have hG_tail : G - Gδ ≤ (ε / 5) * M₀ := by
    have hsub := sqrt_div_sub_integral_exp_neg_mul_sq_le hb_pos hδ_pos
    have hδ2 : δ ^ 2 = t ^ 2 * L ^ (-(3 / 4 : ℝ)) := by
      dsimp [δ]
      rw [mul_pow, ← Real.rpow_natCast (L ^ (-(3 / 8 : ℝ))) 2, ← Real.rpow_mul hL_pos.le]
      norm_num
    have hL14 : L * L ^ (-(3 / 4 : ℝ)) = L ^ (1 / 4 : ℝ) := by
      calc L * L ^ (-(3 / 4 : ℝ)) = L ^ (1 : ℝ) * L ^ (-(3 / 4 : ℝ)) := by rw [Real.rpow_one]
        _ = L ^ (1 + -(3 / 4 : ℝ)) := (Real.rpow_add hL_pos _ _).symm
        _ = L ^ (1 / 4 : ℝ) := by norm_num
    have hb_ge : L / (4 * t ^ 2 * Real.log 2) ≤ a / 2 := by
      have : L / (4 * t ^ 2 * Real.log 2) = L / (2 * t ^ 2 * Real.log 2) / 2 := by ring
      linarith
    have hbδ2 : L ^ (1 / 4 : ℝ) / (4 * Real.log 2) ≤ (a / 2) * δ ^ 2 := by
      have hprod : (L / (4 * t ^ 2 * Real.log 2)) * (t ^ 2 * L ^ (-(3 / 4 : ℝ))) =
          L ^ (1 / 4 : ℝ) / (4 * Real.log 2) := by
        rw [show (L / (4 * t ^ 2 * Real.log 2)) * (t ^ 2 * L ^ (-(3 / 4 : ℝ))) =
          (L * L ^ (-(3 / 4 : ℝ))) / (4 * Real.log 2) by field_simp [ht.ne', hl2.ne'], hL14]
      rw [hδ2, ← hprod]
      exact mul_le_mul_of_nonneg_right hb_ge (by positivity)
    have hL14_ge4 : (4 : ℝ) ≤ L ^ (1 / 4 : ℝ) := by
      have h1 : (4 : ℝ) ^ (4 : ℕ) ≤ L := by norm_num; linarith
      calc (4 : ℝ) = ((4 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ L ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have hden_ge1 : (1 : ℝ) ≤ Real.sqrt (Real.pi * (a / 2)) * δ := by
      have h1 : 1 / Real.log 2 ≤ L ^ (1 / 4 : ℝ) / (4 * Real.log 2) := by
        rw [div_le_div_iff₀ hl2 (by positivity)]; nlinarith [hl2]
      have h2 : (1 : ℝ) < Real.pi / Real.log 2 := by
        rw [one_lt_div hl2]; linarith [Real.pi_gt_three, Real.log_two_lt_d9]
      have h3 : Real.pi / Real.log 2 ≤ Real.pi * ((a / 2) * δ ^ 2) := by
        rw [show Real.pi / Real.log 2 = Real.pi * (1 / Real.log 2) by ring]
        exact mul_le_mul_of_nonneg_left (h1.trans hbδ2) hpi.le
      have hsq2 : (Real.sqrt (Real.pi * (a / 2)) * δ) ^ 2 = Real.pi * ((a / 2) * δ ^ 2) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      nlinarith [mul_nonneg (Real.sqrt_nonneg (Real.pi * (a / 2))) hδ_pos.le]
    have hfrac : 2 * Real.exp (-(a / 2) * δ ^ 2) / ((a / 2) * δ) ≤
        2 * Real.exp (-L ^ (1 / 4 : ℝ) / (4 * Real.log 2)) * Real.sqrt (Real.pi / (a / 2)) := by
      have hid : Real.sqrt (Real.pi / (a / 2)) / (Real.sqrt (Real.pi * (a / 2)) * δ) =
          1 / ((a / 2) * δ) := by
        rw [Real.sqrt_div hpi.le, Real.sqrt_mul hpi.le]
        have hsqb := Real.mul_self_sqrt hb_pos.le
        field_simp [(Real.sqrt_pos.mpr hpi).ne', (Real.sqrt_pos.mpr hb_pos).ne', hδ_pos.ne']
        nlinarith
      have h1 : 1 / ((a / 2) * δ) ≤ Real.sqrt (Real.pi / (a / 2)) := by
        rw [← hid]
        exact _root_.div_le_self (Real.sqrt_nonneg (Real.pi / (a / 2))) hden_ge1
      have hexp : Real.exp (-(a / 2) * δ ^ 2) ≤ Real.exp (-L ^ (1 / 4 : ℝ) / (4 * Real.log 2)) :=
        Real.exp_le_exp.mpr (by rw [neg_div, neg_mul]; linarith)
      calc 2 * Real.exp (-(a / 2) * δ ^ 2) / ((a / 2) * δ)
          = 2 * Real.exp (-(a / 2) * δ ^ 2) * (1 / ((a / 2) * δ)) := by ring
        _ ≤ 2 * Real.exp (-L ^ (1 / 4 : ℝ) / (4 * Real.log 2)) * Real.sqrt (Real.pi / (a / 2)) :=
            mul_le_mul (by linarith) h1 (by positivity) (by positivity)
    have hG_eq : G = Real.sqrt (Real.pi / (a / 2)) / (2 * Real.pi) := by
      dsimp [G]; congr 2; ring
    have hdiv_step : G - Gδ ≤ 2 * Real.exp (-L ^ (1 / 4 : ℝ) / (4 * Real.log 2)) * G := by
      rw [hG_eq]
      calc Real.sqrt (Real.pi / (a / 2)) / (2 * Real.pi) - Gδ
          = (Real.sqrt (Real.pi / (a / 2)) - ∫ θ in (-δ)..δ, Real.exp (-(a / 2) * θ ^ 2)) /
              (2 * Real.pi) := by dsimp [Gδ]; ring
        _ ≤ (2 * Real.exp (-(a / 2) * δ ^ 2) / ((a / 2) * δ)) / (2 * Real.pi) :=
            div_le_div_of_nonneg_right hsub (by positivity)
        _ ≤ (2 * Real.exp (-L ^ (1 / 4 : ℝ) / (4 * Real.log 2)) *
              Real.sqrt (Real.pi / (a / 2))) / (2 * Real.pi) :=
            div_le_div_of_nonneg_right hfrac (by positivity)
        _ = 2 * Real.exp (-L ^ (1 / 4 : ℝ) / (4 * Real.log 2)) *
              (Real.sqrt (Real.pi / (a / 2)) / (2 * Real.pi)) := by ring
    calc G - Gδ ≤ 2 * Real.exp (-L ^ (1 / 4 : ℝ) / (4 * Real.log 2)) * G := hdiv_step
      _ ≤ 2 * (ε / 20) * (2 * M₀) :=
          mul_le_mul (by linarith) hG_le_2M₀ (by dsimp [G]; positivity) (by positivity)
      _ = (ε / 5) * M₀ := by ring
  exact ⟨ha_pos, hδ_pos, hδ_le_t6, hG_le_2M₀, hGδ_le_G, hG_tail⟩

private lemma saddle_main_arc_Q_bound {n : ℕ} {t L Ctay C₁ c_lo c_hi ε η_R η_E θ : ℝ}
    (ht_pos : 0 < t) (hL_pos : 0 < L) (hL_ge1 : 1 ≤ L) (hCtay : 0 < Ctay) (hC₁ : 0 < C₁)
    (hc_lo : 0 < c_lo) (hε : 0 < ε) (hP_pos : 0 < divisorChainPeriodicFactor t)
    (hP_hi : divisorChainPeriodicFactor t ≤ c_hi)
    (hη_R_1 : η_R ≤ 1) (hη_R_eps : η_R ≤ c_lo * ε / 60)
    (hη_E_1 : η_E ≤ 1) (hη_E_eps : η_E ≤ c_lo * ε / (120 * (c_hi + 2)))
    (hθ : |θ| ≤ t * L ^ (-(3 / 8 : ℝ)))
    (htay_θ : ‖binaryPartitionLogGen ((t : ℂ) - Complex.I * θ) -
        (binaryPartitionLogGen (t : ℂ) - Complex.I * θ * deriv binaryPartitionLogGen (t : ℂ) -
          ((θ ^ 2 / 2 : ℝ) : ℂ) * deriv (deriv binaryPartitionLogGen) (t : ℂ))‖ ≤
      Ctay * (L + 1) / t ^ 3 * |θ| ^ 3)
    (hd1_bd : |(n : ℝ) + 2 + (deriv binaryPartitionLogGen (t : ℂ)).re| ≤ C₁ / t)
    (hE_le : (2 * Ctay + C₁) * L ^ (-(1 / 8 : ℝ)) ≤ η_E)
    (hR_θ : ‖divisorChainRatio (Complex.exp (-(t : ℂ) + Complex.I * θ)) -
        (divisorChainPeriodicFactor t : ℂ)‖ < η_R)
    (he2t_1 : Real.exp (2 * t) - 1 ≤ 1)
    (he2t_eps : Real.exp (2 * t) - 1 ≤ c_lo * ε / (60 * (c_hi + 2))) :
    let E : ℂ :=
      (binaryPartitionLogGen ((t : ℂ) - Complex.I * θ) -
        (binaryPartitionLogGen (t : ℂ) - Complex.I * θ * deriv binaryPartitionLogGen (t : ℂ) -
          ((θ ^ 2 / 2 : ℝ) : ℂ) * deriv (deriv binaryPartitionLogGen) (t : ℂ))) -
        Complex.I * θ * (((n : ℝ) + 2 + (deriv binaryPartitionLogGen (t : ℂ)).re : ℝ) : ℂ)
    ‖Complex.exp (2 * (t : ℂ)) *
        divisorChainRatio (Complex.exp (-(t : ℂ) + Complex.I * θ)) * Complex.exp E -
      (divisorChainPeriodicFactor t : ℂ)‖ ≤ c_lo * ε / 10 := by
  intro E
  set P : ℝ := divisorChainPeriodicFactor t
  set R : ℂ := divisorChainRatio (Complex.exp (-(t : ℂ) + Complex.I * θ))
  have hE_norm : ‖E‖ ≤ η_E := by
    have htri := norm_sub_le
      (binaryPartitionLogGen ((t : ℂ) - Complex.I * θ) -
        (binaryPartitionLogGen (t : ℂ) - Complex.I * θ * deriv binaryPartitionLogGen (t : ℂ) -
          ((θ ^ 2 / 2 : ℝ) : ℂ) * deriv (deriv binaryPartitionLogGen) (t : ℂ)))
      (Complex.I * θ * (((n : ℝ) + 2 + (deriv binaryPartitionLogGen (t : ℂ)).re : ℝ) : ℂ))
    have hlin : ‖Complex.I * θ *
        (((n : ℝ) + 2 + (deriv binaryPartitionLogGen (t : ℂ)).re : ℝ) : ℂ)‖ ≤
        C₁ * L ^ (-(3 / 8 : ℝ)) := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
      calc |θ| * |(n : ℝ) + 2 + (deriv binaryPartitionLogGen (t : ℂ)).re|
          ≤ (t * L ^ (-(3 / 8 : ℝ))) * (C₁ / t) :=
            mul_le_mul hθ hd1_bd (abs_nonneg _) (by positivity)
        _ = C₁ * L ^ (-(3 / 8 : ℝ)) := by field_simp [ht_pos.ne']
    have hcub : Ctay * (L + 1) / t ^ 3 * |θ| ^ 3 ≤ 2 * Ctay * L ^ (-(1 / 8 : ℝ)) := by
      have hθ3 : |θ| ^ 3 ≤ t ^ 3 * L ^ (-(9 / 8 : ℝ)) := by
        calc |θ| ^ 3 ≤ (t * L ^ (-(3 / 8 : ℝ))) ^ 3 := pow_le_pow_left₀ (abs_nonneg θ) hθ 3
          _ = t ^ 3 * L ^ (-(9 / 8 : ℝ)) := by
              rw [mul_pow, ← Real.rpow_natCast (L ^ (-(3 / 8 : ℝ))) 3, ← Real.rpow_mul hL_pos.le]
              norm_num
      have hpow : L * L ^ (-(9 / 8 : ℝ)) = L ^ (-(1 / 8 : ℝ)) := by
        calc L * L ^ (-(9 / 8 : ℝ)) = L ^ (1 : ℝ) * L ^ (-(9 / 8 : ℝ)) := by rw [Real.rpow_one]
          _ = L ^ (1 + -(9 / 8 : ℝ)) := (Real.rpow_add hL_pos _ _).symm
          _ = L ^ (-(1 / 8 : ℝ)) := by norm_num
      calc Ctay * (L + 1) / t ^ 3 * |θ| ^ 3
          ≤ Ctay * (2 * L) / t ^ 3 * (t ^ 3 * L ^ (-(9 / 8 : ℝ))) :=
            mul_le_mul (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (by linarith) hCtay.le)
              (by positivity)) hθ3 (by positivity) (by positivity)
        _ = 2 * Ctay * (L * L ^ (-(9 / 8 : ℝ))) := by field_simp [ht_pos.ne']
        _ = 2 * Ctay * L ^ (-(1 / 8 : ℝ)) := by rw [hpow]
    have hL38_18 : L ^ (-(3 / 8 : ℝ)) ≤ L ^ (-(1 / 8 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num)
    calc ‖E‖ ≤ Ctay * (L + 1) / t ^ 3 * |θ| ^ 3 + C₁ * L ^ (-(3 / 8 : ℝ)) := by linarith
      _ ≤ 2 * Ctay * L ^ (-(1 / 8 : ℝ)) + C₁ * L ^ (-(1 / 8 : ℝ)) := by nlinarith [hC₁]
      _ = (2 * Ctay + C₁) * L ^ (-(1 / 8 : ℝ)) := by ring
      _ ≤ η_E := hE_le
  have hexpE : ‖Complex.exp E - 1‖ ≤ 2 * η_E :=
    le_trans (Complex.norm_exp_sub_one_le (hE_norm.trans hη_E_1)) (by linarith)
  have hR_norm : ‖R‖ ≤ c_hi + 1 := by
    have h1 := norm_le_norm_sub_add R (P : ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg hP_pos.le] at h1; linarith
  have he2t_norm : ‖Complex.exp (2 * (t : ℂ))‖ = Real.exp (2 * t) := by
    rw [Complex.norm_exp]; simp
  have he2t_sub : ‖Complex.exp (2 * (t : ℂ)) - 1‖ = Real.exp (2 * t) - 1 := by
    rw [show Complex.exp (2 * (t : ℂ)) - 1 = ((Real.exp (2 * t) - 1 : ℝ) : ℂ) by
      rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_exp]; push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (Real.one_le_exp (by positivity)))]
  have hsplit_Q : Complex.exp (2 * (t : ℂ)) * R * Complex.exp E - (P : ℂ) =
      Complex.exp (2 * (t : ℂ)) * R * (Complex.exp E - 1) +
      Complex.exp (2 * (t : ℂ)) * (R - (P : ℂ)) +
      (Complex.exp (2 * (t : ℂ)) - 1) * (P : ℂ) := by ring
  have htri1 := norm_add_le
    (Complex.exp (2 * (t : ℂ)) * R * (Complex.exp E - 1) +
      Complex.exp (2 * (t : ℂ)) * (R - (P : ℂ)))
    ((Complex.exp (2 * (t : ℂ)) - 1) * (P : ℂ))
  have htri2 := norm_add_le
    (Complex.exp (2 * (t : ℂ)) * R * (Complex.exp E - 1))
    (Complex.exp (2 * (t : ℂ)) * (R - (P : ℂ)))
  have hc2 : 0 < c_hi + 2 := by linarith
  have hp1 : ‖Complex.exp (2 * (t : ℂ)) * R * (Complex.exp E - 1)‖ ≤ c_lo * ε / 30 := by
    rw [norm_mul, norm_mul, he2t_norm]
    calc Real.exp (2 * t) * ‖R‖ * ‖Complex.exp E - 1‖
        ≤ 2 * (c_hi + 2) * (2 * η_E) :=
          mul_le_mul (mul_le_mul (by linarith) (by linarith) (norm_nonneg _) zero_le_two)
            hexpE (norm_nonneg _) (by positivity)
      _ ≤ 2 * (c_hi + 2) * (2 * (c_lo * ε / (120 * (c_hi + 2)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hη_E_eps zero_le_two) (by positivity)
      _ = c_lo * ε / 30 := by field_simp [hc2.ne']; ring
  have hp2 : ‖Complex.exp (2 * (t : ℂ)) * (R - (P : ℂ))‖ ≤ c_lo * ε / 30 := by
    rw [norm_mul, he2t_norm]
    calc Real.exp (2 * t) * ‖R - (P : ℂ)‖ ≤ 2 * η_R :=
          mul_le_mul (by linarith) hR_θ.le (norm_nonneg _) zero_le_two
      _ ≤ 2 * (c_lo * ε / 60) := mul_le_mul_of_nonneg_left hη_R_eps zero_le_two
      _ = c_lo * ε / 30 := by ring
  have hp3 : ‖(Complex.exp (2 * (t : ℂ)) - 1) * (P : ℂ)‖ ≤ c_lo * ε / 60 := by
    rw [norm_mul, he2t_sub, Complex.norm_real, Real.norm_of_nonneg hP_pos.le]
    calc (Real.exp (2 * t) - 1) * P ≤ (c_lo * ε / (60 * (c_hi + 2))) * (c_hi + 2) :=
          mul_le_mul he2t_eps (by linarith) hP_pos.le (by positivity)
      _ = c_lo * ε / 60 := by field_simp [hc2.ne']
  rw [hsplit_Q]
  have hsum : c_lo * ε / 30 + c_lo * ε / 30 + c_lo * ε / 60 ≤ c_lo * ε / 10 := by
    have : 0 ≤ c_lo * ε := by positivity
    linarith
  linarith

private lemma tendsto_gauss_scale_ratio :
    Tendsto
      (fun n : ℕ ↦ (Real.sqrt (2 * Real.pi /
          (deriv (deriv binaryPartitionLogGen) (saddleT n : ℂ)).re) / (2 * Real.pi)) /
        (Real.sqrt (Real.log 2 / (2 * Real.pi)) * (saddleT n / Real.sqrt (saddleL n))))
      atTop (𝓝 1) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt_a := (Real.continuous_sqrt.tendsto 1).comp tendsto_saddle_second_deriv_ratio
  rw [Real.sqrt_one] at hsqrt_a
  have hinv := hsqrt_a.inv₀ one_ne_zero
  rw [inv_one] at hinv
  refine hinv.congr' ?_
  filter_upwards [eventually_saddleT_pos, tendsto_saddleL_atTop.eventually_gt_atTop 0,
    tendsto_saddle_second_deriv_ratio.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
    with n ht_pos hL_pos ha_rat
  set a : ℝ := (deriv (deriv binaryPartitionLogGen) (saddleT n : ℂ)).re
  have ha_pos : 0 < a := by
    have hden : 0 < saddleL n / ((saddleT n) ^ 2 * Real.log 2) := by positivity
    have := (lt_div_iff₀ hden).mp ha_rat; linarith
  have hlhs_nn : 0 ≤ (Real.sqrt (a / (saddleL n / ((saddleT n) ^ 2 * Real.log 2))))⁻¹ := by
    positivity
  have hrhs_nn : 0 ≤ (Real.sqrt (2 * Real.pi / a) / (2 * Real.pi)) /
      (Real.sqrt (Real.log 2 / (2 * Real.pi)) * (saddleT n / Real.sqrt (saddleL n))) := by
    positivity
  refine (sq_eq_sq₀ hlhs_nn hrhs_nn).mp ?_
  rw [inv_pow, div_pow, div_pow, mul_pow, mul_pow, div_pow,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), Real.sq_sqrt hL_pos.le]
  field_simp [ha_pos.ne', hL_pos.ne', ht_pos.ne', hl2.ne', hpi.ne']

private lemma saddle_pointwise_rel_err {n : ℕ} {t L a P Bre M₀ G Gδ c_lo ε η_min : ℝ}
    (ht_pos : 0 < t) (hL_pos : 0 < L) (hP_lo : c_lo ≤ P) (hc_lo : 0 < c_lo) (hε : 0 < ε)
    (hBre_eq : Real.exp (binaryPartitionLogGen (t : ℂ)).re = Bre)
    (hB_exp : Complex.exp (binaryPartitionLogGen (t : ℂ)) = (Bre : ℂ))
    (hM₀_eq : M₀ = Real.sqrt (Real.log 2 / (2 * Real.pi)) * (t / Real.sqrt L))
    (hGδ_eq : Gδ = (∫ θ in (-(t * L ^ (-(3 / 8 : ℝ))))..(t * L ^ (-(3 / 8 : ℝ))),
        Real.exp (-(a / 2) * θ ^ 2)) / (2 * Real.pi))
    (hδ_pos : 0 < t * L ^ (-(3 / 8 : ℝ))) (hδ_lt_pi : t * L ^ (-(3 / 8 : ℝ)) < Real.pi)
    (hG_le_2M₀ : G ≤ 2 * M₀) (hGδ_le_G : Gδ ≤ G) (hG_tail : G - Gδ ≤ (ε / 5) * M₀)
    (hG_bd : |G / M₀ - 1| ≤ ε / 5)
    (hη_min_eq : η_min = c_lo * Real.sqrt (2 * Real.pi * Real.log 2) * ε / 5)
    (hd1_im : (deriv binaryPartitionLogGen (t : ℂ)).im = 0)
    (hd2_im : (deriv (deriv binaryPartitionLogGen) (t : ℂ)).im = 0)
    (ha_eq : a = (deriv (deriv binaryPartitionLogGen) (t : ℂ)).re)
    (hQ_all : ∀ θ : ℝ, |θ| ≤ t * L ^ (-(3 / 8 : ℝ)) →
      let E : ℂ :=
        (binaryPartitionLogGen ((t : ℂ) - Complex.I * θ) -
          (binaryPartitionLogGen (t : ℂ) - Complex.I * θ * deriv binaryPartitionLogGen (t : ℂ) -
            ((θ ^ 2 / 2 : ℝ) : ℂ) * deriv (deriv binaryPartitionLogGen) (t : ℂ))) -
          Complex.I * θ * (((n : ℝ) + 2 + (deriv binaryPartitionLogGen (t : ℂ)).re : ℝ) : ℂ)
      ‖Complex.exp (2 * (t : ℂ)) *
          divisorChainRatio (Complex.exp (-(t : ℂ) + Complex.I * θ)) * Complex.exp E -
        (P : ℂ)‖ ≤ c_lo * ε / 10)
    (hmin_bd : (∫ θ in (-Real.pi)..Real.pi,
        if t * L ^ (-(3 / 8 : ℝ)) ≤ |θ| then
          ‖divisorChainGen (Complex.exp (-(t : ℂ) + Complex.I * θ))‖
        else 0) ≤ η_min * (t / Real.sqrt L) * Bre) :
    |(divisorChainCount n : ℝ) /
      (Real.exp ((n : ℝ) * t + (binaryPartitionLogGen (t : ℂ)).re) * M₀ * P) - 1| < ε := by
  set δ : ℝ := t * L ^ (-(3 / 8 : ℝ))
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpi : 0 < Real.pi := Real.pi_pos
  have hP_pos : 0 < P := lt_of_lt_of_le hc_lo hP_lo
  have hBre_pos : 0 < Bre := by rw [← hBre_eq]; exact Real.exp_pos _
  have hM₀_pos : 0 < M₀ := by rw [hM₀_eq]; positivity
  set fInt : ℝ → ℂ := fun θ ↦
    divisorChainGen (Complex.exp (-(t : ℂ) + Complex.I * θ)) *
      Complex.exp (-(Complex.I * (n : ℂ) * θ))
  have hfInt_cont : Continuous fInt :=
    (continuous_divisorChainGen_arc ht_pos).mul
      (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).neg))
  have hgauss_cont : Continuous fun θ : ℝ ↦
      (Bre : ℂ) * (P : ℂ) * (Real.exp (-(a / 2) * θ ^ 2) : ℂ) :=
    continuous_const.mul (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2))))
  have hmain_err : ‖(∫ θ in (-δ)..δ, fInt θ) / (2 * (Real.pi : ℂ)) -
      ((Bre * P * Gδ : ℝ) : ℂ)‖ ≤ (ε / 5) * Bre * P * M₀ := by
    have hgauss_int : ((Bre * P * Gδ : ℝ) : ℂ) =
        (∫ θ in (-δ)..δ, ((Bre : ℂ) * (P : ℂ) * (Real.exp (-(a / 2) * θ ^ 2) : ℂ))) /
          (2 * (Real.pi : ℂ)) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, hGδ_eq]
      push_cast; ring
    have hdiff_eq : (∫ θ in (-δ)..δ, fInt θ) / (2 * (Real.pi : ℂ)) -
        ((Bre * P * Gδ : ℝ) : ℂ) =
        (∫ θ in (-δ)..δ, (fInt θ - (Bre : ℂ) * (P : ℂ) * (Real.exp (-(a / 2) * θ ^ 2) : ℂ))) /
          (2 * (Real.pi : ℂ)) := by
      rw [hgauss_int, ← sub_div, ← intervalIntegral.integral_sub
        (hfInt_cont.intervalIntegrable _ _) (hgauss_cont.intervalIntegrable _ _)]
    rw [hdiff_eq, norm_div, show ‖(2 : ℂ) * (Real.pi : ℂ)‖ = 2 * Real.pi by
      rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hpi.le]]
    have hpt : ∀ θ ∈ Icc (-δ) δ,
        ‖fInt θ - (Bre : ℂ) * (P : ℂ) * (Real.exp (-(a / 2) * θ ^ 2) : ℂ)‖ ≤
          (Bre * (c_lo * ε / 10)) * Real.exp (-(a / 2) * θ ^ 2) := fun θ hθ ↦ by
      have hθ_abs : |θ| ≤ δ := abs_le.mpr hθ
      have hQ := hQ_all θ hθ_abs
      have hfac := main_arc_integrand_factor ht_pos n hd1_im hd2_im (θ := θ)
      dsimp only [fInt]
      rw [hfac, hB_exp, ← ha_eq]
      set Q : ℂ := Complex.exp (2 * (t : ℂ)) *
        divisorChainRatio (Complex.exp (-(t : ℂ) + Complex.I * θ)) * Complex.exp _
      rw [show (Bre : ℂ) * Q * (Real.exp (-(a / 2) * θ ^ 2) : ℂ) -
          (Bre : ℂ) * (P : ℂ) * (Real.exp (-(a / 2) * θ ^ 2) : ℂ) =
          (Bre : ℂ) * (Q - (P : ℂ)) * (Real.exp (-(a / 2) * θ ^ 2) : ℂ) by ring,
        norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hBre_pos.le,
        Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hQ hBre_pos.le) (Real.exp_pos _).le
    have hnorm_le := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := -δ)
      (b := δ) (f := fun θ ↦ fInt θ - (Bre : ℂ) * (P : ℂ) * (Real.exp (-(a / 2) * θ ^ 2) : ℂ))
      (by linarith)
    have hmono :
        (∫ θ in (-δ)..δ,
          ‖fInt θ - (Bre : ℂ) * (P : ℂ) * (Real.exp (-(a / 2) * θ ^ 2) : ℂ)‖) ≤
        ∫ θ in (-δ)..δ, (Bre * (c_lo * ε / 10)) * Real.exp (-(a / 2) * θ ^ 2) :=
      intervalIntegral.integral_mono_on (by linarith : -δ ≤ δ)
        ((hfInt_cont.sub hgauss_cont).norm.intervalIntegrable _ _)
        ((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.pow 2)))).intervalIntegrable _ _) hpt
    rw [intervalIntegral.integral_const_mul] at hmono
    have hGδ_nn : 0 ≤ Gδ := by
      rw [hGδ_eq]
      exact div_nonneg
        (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ (Real.exp_pos _).le)
        (by positivity)
    calc ‖∫ θ in (-δ)..δ, (fInt θ - (Bre : ℂ) * (P : ℂ) * (Real.exp (-(a / 2) * θ ^ 2) : ℂ))‖ /
          (2 * Real.pi)
        ≤ ((Bre * (c_lo * ε / 10)) * ∫ θ in (-δ)..δ, Real.exp (-(a / 2) * θ ^ 2)) /
            (2 * Real.pi) := div_le_div_of_nonneg_right (hnorm_le.trans hmono) (by positivity)
      _ = Bre * (c_lo * ε / 10) * Gδ := by rw [hGδ_eq]; ring
      _ ≤ Bre * (P * ε / 10) * (2 * M₀) := by
          have h1 : Bre * (c_lo * ε / 10) ≤ Bre * (P * ε / 10) := by
            have : 0 ≤ Bre * (ε / 10) := by positivity
            nlinarith
          exact mul_le_mul h1 (hGδ_le_G.trans hG_le_2M₀) hGδ_nn (by positivity)
      _ = (ε / 5) * Bre * P * M₀ := by ring
  have hmin_err : ‖((∫ θ in (-Real.pi)..(-δ), fInt θ) + ∫ θ in δ..Real.pi, fInt θ) /
      (2 * (Real.pi : ℂ))‖ ≤ (ε / 5) * Bre * P * M₀ := by
    rw [norm_div, show ‖(2 : ℂ) * (Real.pi : ℂ)‖ = 2 * Real.pi by
      rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hpi.le]]
    have htri := norm_add_le (∫ θ in (-Real.pi)..(-δ), fInt θ) (∫ θ in δ..Real.pi, fInt θ)
    have hmaj := norm_minor_arc_sum_le ht_pos hδ_pos hδ_lt_pi n
    have hcoef : η_min / (2 * Real.pi) * (t / Real.sqrt L) * Bre = (ε / 5) * Bre * c_lo * M₀ := by
      rw [hη_min_eq, hM₀_eq]
      have hsq : Real.sqrt (2 * Real.pi * Real.log 2) / (2 * Real.pi) =
          Real.sqrt (Real.log 2 / (2 * Real.pi)) := by
        refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
        rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        field_simp [hpi.ne']
      calc c_lo * Real.sqrt (2 * Real.pi * Real.log 2) * ε / 5 / (2 * Real.pi) *
              (t / Real.sqrt L) * Bre
          = (ε / 5) * Bre * c_lo *
              ((Real.sqrt (2 * Real.pi * Real.log 2) / (2 * Real.pi)) * (t / Real.sqrt L)) := by
            ring
        _ = (ε / 5) * Bre * c_lo *
              (Real.sqrt (Real.log 2 / (2 * Real.pi)) * (t / Real.sqrt L)) := by
            rw [hsq]
    calc ‖(∫ θ in (-Real.pi)..(-δ), fInt θ) + ∫ θ in δ..Real.pi, fInt θ‖ / (2 * Real.pi)
        ≤ (η_min * (t / Real.sqrt L) * Bre) / (2 * Real.pi) :=
          div_le_div_of_nonneg_right (htri.trans (hmaj.trans hmin_bd)) (by positivity)
      _ = η_min / (2 * Real.pi) * (t / Real.sqrt L) * Bre := by ring
      _ = (ε / 5) * Bre * c_lo * M₀ := hcoef
      _ ≤ (ε / 5) * Bre * P * M₀ := by
          have h1 : (ε / 5) * Bre * c_lo ≤ (ε / 5) * Bre * P :=
            mul_le_mul_of_nonneg_left hP_lo (by positivity)
          exact mul_le_mul_of_nonneg_right h1 hM₀_pos.le
  have hsplit_int : (∫ θ in (-Real.pi)..Real.pi, fInt θ) =
      (∫ θ in (-δ)..δ, fInt θ) +
        ((∫ θ in (-Real.pi)..(-δ), fInt θ) + ∫ θ in δ..Real.pi, fInt θ) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hfInt_cont.intervalIntegrable (-Real.pi) (-δ)) (hfInt_cont.intervalIntegrable (-δ) δ)
    have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hfInt_cont.intervalIntegrable (-Real.pi) δ) (hfInt_cont.intervalIntegrable δ Real.pi)
    rw [← h2, ← h1]; ring
  have hfour := divisorChainCount_eq_fourier_integral ht_pos n
  have hden_eq : Real.exp ((n : ℝ) * t + (binaryPartitionLogGen (t : ℂ)).re) * M₀ * P =
      Real.exp ((n : ℝ) * t) * (Bre * P * M₀) := by
    rw [Real.exp_add, hBre_eq]; ring
  have hdiff_C : (((divisorChainCount n : ℝ) /
      (Real.exp ((n : ℝ) * t + (binaryPartitionLogGen (t : ℂ)).re) * M₀ * P) - 1 : ℝ) : ℂ) =
      ((∫ θ in (-Real.pi)..Real.pi, fInt θ) / (2 * (Real.pi : ℂ)) - ((Bre * P * M₀ : ℝ) : ℂ)) /
        ((Bre * P * M₀ : ℝ) : ℂ) := by
    have hnt_ne : Complex.exp ((n : ℂ) * (t : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    have hbpm_ne : ((Bre * P * M₀ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hfour' : ((divisorChainCount n : ℝ) : ℂ) =
        Complex.exp ((n : ℂ) * (t : ℂ)) * ((∫ θ in (-Real.pi)..Real.pi, fInt θ) /
          (2 * (Real.pi : ℂ))) := by
      simpa [fInt, div_mul_eq_mul_div, mul_div_assoc] using hfour
    have hden_C :
        ((Real.exp ((n : ℝ) * t + (binaryPartitionLogGen (t : ℂ)).re) * M₀ * P : ℝ) : ℂ) =
        Complex.exp ((n : ℂ) * (t : ℂ)) * ((Bre * P * M₀ : ℝ) : ℂ) := by
      rw [hden_eq, Complex.ofReal_mul, Complex.ofReal_exp]; push_cast; rfl
    rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one, hfour', hden_C,
      mul_div_mul_left _ _ hnt_ne, div_sub_one hbpm_ne]
  have hnum_err : ‖(∫ θ in (-Real.pi)..Real.pi, fInt θ) / (2 * (Real.pi : ℂ)) -
      ((Bre * P * M₀ : ℝ) : ℂ)‖ ≤ (4 * ε / 5) * (Bre * P * M₀) := by
    have hdecomp : (∫ θ in (-Real.pi)..Real.pi, fInt θ) / (2 * (Real.pi : ℂ)) -
        ((Bre * P * M₀ : ℝ) : ℂ) =
        ((∫ θ in (-δ)..δ, fInt θ) / (2 * (Real.pi : ℂ)) - ((Bre * P * Gδ : ℝ) : ℂ)) +
        (((∫ θ in (-Real.pi)..(-δ), fInt θ) + ∫ θ in δ..Real.pi, fInt θ) /
          (2 * (Real.pi : ℂ))) +
        ((Bre * P * (Gδ - G) : ℝ) : ℂ) +
        ((Bre * P * (G - M₀) : ℝ) : ℂ) := by
      rw [hsplit_int, add_div]; push_cast; ring
    have htail_C : ‖((Bre * P * (Gδ - G) : ℝ) : ℂ)‖ ≤ (ε / 5) * Bre * P * M₀ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos hBre_pos hP_pos),
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hGδ_le_G)]
      calc Bre * P * (G - Gδ) ≤ Bre * P * ((ε / 5) * M₀) :=
            mul_le_mul_of_nonneg_left hG_tail (by positivity)
        _ = (ε / 5) * Bre * P * M₀ := by ring
    have hG_C : ‖((Bre * P * (G - M₀) : ℝ) : ℂ)‖ ≤ (ε / 5) * Bre * P * M₀ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos hBre_pos hP_pos)]
      have hGM : |G - M₀| ≤ (ε / 5) * M₀ := by
        have h1 := hG_bd
        rw [show G / M₀ - 1 = (G - M₀) / M₀ by field_simp [hM₀_pos.ne'], abs_div,
          abs_of_pos hM₀_pos, div_le_iff₀ hM₀_pos] at h1
        exact h1
      calc Bre * P * |G - M₀| ≤ Bre * P * ((ε / 5) * M₀) :=
            mul_le_mul_of_nonneg_left hGM (by positivity)
        _ = (ε / 5) * Bre * P * M₀ := by ring
    rw [hdecomp]
    have h1 := norm_add_le
      (((∫ θ in (-δ)..δ, fInt θ) / (2 * (Real.pi : ℂ)) - ((Bre * P * Gδ : ℝ) : ℂ)) +
        (((∫ θ in (-Real.pi)..(-δ), fInt θ) + ∫ θ in δ..Real.pi, fInt θ) / (2 * (Real.pi : ℂ))) +
        ((Bre * P * (Gδ - G) : ℝ) : ℂ))
      ((Bre * P * (G - M₀) : ℝ) : ℂ)
    have h2 := norm_add_le
      (((∫ θ in (-δ)..δ, fInt θ) / (2 * (Real.pi : ℂ)) - ((Bre * P * Gδ : ℝ) : ℂ)) +
        (((∫ θ in (-Real.pi)..(-δ), fInt θ) + ∫ θ in δ..Real.pi, fInt θ) / (2 * (Real.pi : ℂ))))
      ((Bre * P * (Gδ - G) : ℝ) : ℂ)
    have h3 := norm_add_le
      ((∫ θ in (-δ)..δ, fInt θ) / (2 * (Real.pi : ℂ)) - ((Bre * P * Gδ : ℝ) : ℂ))
      (((∫ θ in (-Real.pi)..(-δ), fInt θ) + ∫ θ in δ..Real.pi, fInt θ) / (2 * (Real.pi : ℂ)))
    linarith
  have hnorm_eq : |(divisorChainCount n : ℝ) /
      (Real.exp ((n : ℝ) * t + (binaryPartitionLogGen (t : ℂ)).re) * M₀ * P) - 1| =
      ‖(((divisorChainCount n : ℝ) /
        (Real.exp ((n : ℝ) * t + (binaryPartitionLogGen (t : ℂ)).re) * M₀ * P) - 1 : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq, hdiff_C, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ Bre * P * M₀)]
  calc ‖(∫ θ in (-Real.pi)..Real.pi, fInt θ) / (2 * (Real.pi : ℂ)) - ((Bre * P * M₀ : ℝ) : ℂ)‖ /
        (Bre * P * M₀)
      ≤ ((4 * ε / 5) * (Bre * P * M₀)) / (Bre * P * M₀) :=
        div_le_div_of_nonneg_right hnum_err (by positivity)
    _ = 4 * ε / 5 := by field_simp [(by positivity : 0 < Bre * P * M₀).ne']
    _ < ε := by linarith

private lemma tendsto_divisorChainCount_div_saddle_main :
    Tendsto
      (fun n : ℕ ↦ (divisorChainCount n : ℝ) /
        (Real.exp ((n : ℝ) * saddleT n + (binaryPartitionLogGen (saddleT n : ℂ)).re) *
          Real.sqrt (Real.log 2 / (2 * Real.pi)) *
          (saddleT n / Real.sqrt (saddleL n)) *
          divisorChainPeriodicFactor (saddleT n)))
      atTop (𝓝 1) := by
  obtain ⟨C₁, hC₁_pos, hderiv_ev⟩ := eventually_saddle_deriv_bounds
  obtain ⟨Ctay, hCtay_pos, htay⟩ := exists_binaryPartitionLogGen_taylor_bound
  obtain ⟨c_lo, hc_lo_pos, c_hi, hc_hi_pos, hper_bd⟩ := exists_divisorChainPeriodicFactor_bounds
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η_R : ℝ := min 1 (c_lo * ε / 60)
  obtain ⟨t_R, ht_R_pos, hR_bd⟩ := tendsto_divisorChainRatio_main_arc η_R (by positivity)
  set η_min : ℝ := c_lo * Real.sqrt (2 * Real.pi * Real.log 2) * ε / 5
  obtain ⟨t_min, ht_min_mem, hmin_bd⟩ :=
    exists_divisorChainGen_minor_arc_integral_bound η_min (by positivity)
  set η_E : ℝ := min 1 (c_lo * ε / (120 * (c_hi + 2)))
  have hη_E_pos : 0 < η_E := by positivity
  have ht_lt : ∀ᶠ n : ℕ in atTop, saddleT n < min (min t_R t_min) (1 / 2) :=
    tendsto_saddleT_zero.eventually
      (Iio_mem_nhds (lt_min (lt_min ht_R_pos ht_min_mem.1) (by norm_num)))
  have hE_ev : ∀ᶠ n : ℕ in atTop, (2 * Ctay + C₁) * (saddleL n) ^ (-(1 / 8 : ℝ)) ≤ η_E := by
    have h1 : Tendsto (fun n : ℕ ↦ (saddleL n) ^ (-(1 / 8 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp tendsto_saddleL_atTop
    have h2 : Tendsto (fun n : ℕ ↦ (2 * Ctay + C₁) * (saddleL n) ^ (-(1 / 8 : ℝ))) atTop (𝓝 0) := by
      simpa using h1.const_mul (2 * Ctay + C₁)
    exact (h2.eventually (Iio_mem_nhds hη_E_pos)).mono fun _ h ↦ h.le
  have hexp2t : ∀ᶠ n : ℕ in atTop,
      Real.exp (2 * saddleT n) - 1 ≤ min 1 (c_lo * ε / (60 * (c_hi + 2))) := by
    have h : Tendsto (fun n : ℕ ↦ Real.exp (2 * saddleT n) - 1) atTop (𝓝 0) := by
      simpa using ((Real.continuous_exp.tendsto 0).comp
        (by simpa using tendsto_saddleT_zero.const_mul 2)).sub_const 1
    exact (h.eventually (Iio_mem_nhds (by positivity))).mono fun _ h ↦ h.le
  have hG_ev : ∀ᶠ n : ℕ in atTop,
      |(Real.sqrt (2 * Real.pi /
          (deriv (deriv binaryPartitionLogGen) (saddleT n : ℂ)).re) / (2 * Real.pi)) /
        (Real.sqrt (Real.log 2 / (2 * Real.pi)) * (saddleT n / Real.sqrt (saddleL n))) - 1| ≤
        ε / 5 := by
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp tendsto_gauss_scale_ratio (ε / 5) (by positivity)
    exact eventually_atTop.mpr ⟨N₀, fun n hn ↦ by simpa [Real.dist_eq] using (hN₀ n hn).le⟩
  have htail_ev : ∀ᶠ n : ℕ in atTop,
      Real.exp (-(saddleL n) ^ (1 / 4 : ℝ) / (4 * Real.log 2)) ≤ ε / 20 := by
    have hL14 : Tendsto (fun n : ℕ ↦ (saddleL n) ^ (1 / 4 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_saddleL_atTop
    have h1 : Tendsto (fun n : ℕ ↦ -(saddleL n) ^ (1 / 4 : ℝ) / (4 * Real.log 2))
        atTop atBot := by
      simpa [Function.comp_def, neg_div] using Filter.tendsto_neg_atTop_atBot.comp
        (hL14.atTop_div_const (by positivity : 0 < 4 * Real.log 2))
    exact ((Real.tendsto_exp_atBot.comp h1).eventually (Iio_mem_nhds (by positivity))).mono
      fun _ h ↦ h.le
  have hev : ∀ᶠ n : ℕ in atTop,
      (0 < saddleT n ∧ saddleT n < min (min t_R t_min) (1 / 2)) ∧
      (256 ≤ saddleL n ∧ (2 * Ctay + C₁) * (saddleL n) ^ (-(1 / 8 : ℝ)) ≤ η_E) ∧
      ((deriv binaryPartitionLogGen (saddleT n : ℂ)).im = 0 ∧
        (deriv (deriv binaryPartitionLogGen) (saddleT n : ℂ)).im = 0 ∧
        |(n : ℝ) + 2 + (deriv binaryPartitionLogGen (saddleT n : ℂ)).re| ≤ C₁ / saddleT n) ∧
      ((1 / 2 : ℝ) ≤ (deriv (deriv binaryPartitionLogGen) (saddleT n : ℂ)).re /
        (saddleL n / ((saddleT n) ^ 2 * Real.log 2)) ∧
        Real.exp (2 * saddleT n) - 1 ≤ min 1 (c_lo * ε / (60 * (c_hi + 2))) ∧
        |(Real.sqrt (2 * Real.pi /
            (deriv (deriv binaryPartitionLogGen) (saddleT n : ℂ)).re) / (2 * Real.pi)) /
          (Real.sqrt (Real.log 2 / (2 * Real.pi)) * (saddleT n / Real.sqrt (saddleL n))) - 1| ≤
          ε / 5 ∧
        Real.exp (-(saddleL n) ^ (1 / 4 : ℝ) / (4 * Real.log 2)) ≤ ε / 20) := by
    filter_upwards [eventually_saddleT_pos, ht_lt, tendsto_saddleL_atTop.eventually_ge_atTop 256,
      hE_ev, hderiv_ev,
      tendsto_saddle_second_deriv_ratio.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      hexp2t, hG_ev, htail_ev] with
      n ht_pos ht_lt' hL256 hE_le hd ha_lo he2t hG htl
    exact ⟨⟨ht_pos, ht_lt'⟩, ⟨hL256, hE_le⟩, ⟨hd.1, hd.2.1, hd.2.2.1⟩, ⟨ha_lo.le, he2t, hG, htl⟩⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨⟨ht_pos, ht_lt'⟩, ⟨hL256, hE_le⟩, ⟨hd1_im, hd2_im, hd1_bd⟩, ⟨ha_lo, he2t, hG_bd, htl⟩⟩ :=
    hN n hn
  set t : ℝ := saddleT n
  set L : ℝ := saddleL n
  set a : ℝ := (deriv (deriv binaryPartitionLogGen) (t : ℂ)).re
  set P : ℝ := divisorChainPeriodicFactor t
  set Bre : ℝ := (binaryPartitionGen (Complex.exp (-(t : ℂ)))).re
  set M₀ : ℝ := Real.sqrt (Real.log 2 / (2 * Real.pi)) * (t / Real.sqrt L)
  set G : ℝ := Real.sqrt (2 * Real.pi / a) / (2 * Real.pi)
  set Gδ : ℝ := (∫ θ in (-(t * L ^ (-(3 / 8 : ℝ))))..(t * L ^ (-(3 / 8 : ℝ))),
      Real.exp (-(a / 2) * θ ^ 2)) / (2 * Real.pi)
  have hL_pos : 0 < L := by linarith
  have ht_half : t < 1 / 2 := lt_of_lt_of_le ht_lt' (min_le_right _ _)
  have ht_R' : t < t_R := lt_of_lt_of_le ht_lt' ((min_le_left _ _).trans (min_le_left _ _))
  have ht_min' : t < t_min := lt_of_lt_of_le ht_lt' ((min_le_left _ _).trans (min_le_right _ _))
  have hP_lo : c_lo ≤ P := (hper_bd t ht_pos).1
  have hP_hi : P ≤ c_hi := (hper_bd t ht_pos).2
  have hP_pos : 0 < P := lt_of_lt_of_le hc_lo_pos hP_lo
  have hB_exp : Complex.exp (binaryPartitionLogGen (t : ℂ)) =
      (Real.exp (binaryPartitionLogGen (t : ℂ)).re : ℂ) := by
    have hz : binaryPartitionLogGen (t : ℂ) = ((binaryPartitionLogGen (t : ℂ)).re : ℂ) := by
      apply Complex.ext <;> simp [binaryPartitionLogGen_ofReal_im ht_pos]
    conv_lhs => rw [hz]
    rw [Complex.ofReal_exp]
  have hBre_eq : Real.exp (binaryPartitionLogGen (t : ℂ)).re = Bre := by
    have h1 := exp_binaryPartitionLogGen (z := (t : ℂ)) (by simpa using ht_pos)
    have h2 : (Real.exp (binaryPartitionLogGen (t : ℂ)).re : ℂ) =
        binaryPartitionGen (Complex.exp (-(t : ℂ))) := hB_exp.symm.trans h1
    have h3 := congrArg Complex.re h2
    rw [Complex.ofReal_re] at h3
    exact h3
  have ha_ge : L / (2 * t ^ 2 * Real.log 2) ≤ a := by
    have hden : 0 < L / (t ^ 2 * Real.log 2) := by positivity
    have h1 := (le_div_iff₀ hden).mp ha_lo
    have h2 : (1 / 2 : ℝ) * (L / (t ^ 2 * Real.log 2)) = L / (2 * t ^ 2 * Real.log 2) := by ring
    linarith
  obtain ⟨_, hδ_pos, hδ_le_t6, hG_le_2M₀, hGδ_le_G, hG_tail⟩ :=
    saddle_gauss_comparison ht_pos hL256 hε ha_ge htl
  have hδ_lt_pi : t * L ^ (-(3 / 8 : ℝ)) < Real.pi := by linarith [Real.pi_gt_three]
  rw [Real.dist_eq, show Real.exp ((n : ℝ) * t + (binaryPartitionLogGen (t : ℂ)).re) *
      Real.sqrt (Real.log 2 / (2 * Real.pi)) * (t / Real.sqrt L) * P =
      Real.exp ((n : ℝ) * t + (binaryPartitionLogGen (t : ℂ)).re) * M₀ * P by
      dsimp [M₀]; ring]
  refine saddle_pointwise_rel_err ht_pos hL_pos hP_lo hc_lo_pos hε hBre_eq
    (by rw [hB_exp, hBre_eq]) rfl rfl hδ_pos hδ_lt_pi hG_le_2M₀ hGδ_le_G hG_tail hG_bd rfl
    hd1_im hd2_im rfl (fun θ hθ ↦ ?_) (hmin_bd t ⟨ht_pos, ht_min'⟩)
  exact saddle_main_arc_Q_bound ht_pos hL_pos (by linarith) hCtay_pos hC₁_pos hc_lo_pos hε
    hP_pos hP_hi (min_le_left _ _) (min_le_right _ _) (min_le_left _ _) (min_le_right _ _)
    hθ (htay t ⟨ht_pos, ht_half⟩ θ (hθ.trans hδ_le_t6)) hd1_bd hE_le
    (hR_bd t ⟨ht_pos, ht_R'⟩ θ hθ) (he2t.trans (min_le_left _ _))
    (he2t.trans (min_le_right _ _))

/-! ### 5. Algebraic assembly to `divisorChainMainTerm + divisorChainSaddlePeriodic` -/

/-- **Erdős–Loxton (1979, Theorem 3)**: `log (divisorChainCount n : ℝ)` equals
`divisorChainMainTerm n + divisorChainSaddlePeriodic ((log n - log log n) / log 2) + o(1)` as
`n → ∞`, proved unconditionally under standard Lean axioms. -/
theorem tendsto_log_divisorChainCount_sub_mainTerm_add_periodic :
    Tendsto
      (fun n : ℕ ↦
        Real.log (divisorChainCount n : ℝ) -
          (divisorChainMainTerm (n : ℝ) +
            divisorChainSaddlePeriodic
              ((Real.log (n : ℝ) - Real.log (Real.log (n : ℝ))) / Real.log 2)))
      atTop (𝓝 0) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_ratio : Tendsto
      (fun n : ℕ ↦
        Real.log (divisorChainCount n : ℝ) -
          ((n : ℝ) * saddleT n + (binaryPartitionLogGen (saddleT n : ℂ)).re +
            (1 / 2 : ℝ) * Real.log (Real.log 2 / (2 * Real.pi)) +
            Real.log (saddleT n) - (1 / 2 : ℝ) * Real.log (saddleL n) +
            Real.log (divisorChainPeriodicFactor (saddleT n))))
      atTop (𝓝 0) := by
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp
      tendsto_divisorChainCount_div_saddle_main
    rw [Real.log_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_saddleT_pos, tendsto_saddleL_atTop.eventually_gt_atTop 0] with
      n ht_pos hL_pos
    dsimp only [Function.comp_def]
    have hf_pos : (0 : ℝ) < (divisorChainCount n : ℝ) := Nat.cast_pos.mpr (divisorChainCount_pos n)
    have hP_pos : 0 < divisorChainPeriodicFactor (saddleT n) :=
      divisorChainPeriodicFactor_pos ht_pos
    have hsc_pos : 0 < Real.sqrt (Real.log 2 / (2 * Real.pi)) := by positivity
    have hts_pos : 0 < saddleT n / Real.sqrt (saddleL n) := by positivity
    have hprod1 : 0 < Real.exp ((n : ℝ) * saddleT n + (binaryPartitionLogGen (saddleT n : ℂ)).re) *
        Real.sqrt (Real.log 2 / (2 * Real.pi)) := by positivity
    have hprod2 : 0 < Real.exp ((n : ℝ) * saddleT n + (binaryPartitionLogGen (saddleT n : ℂ)).re) *
        Real.sqrt (Real.log 2 / (2 * Real.pi)) * (saddleT n / Real.sqrt (saddleL n)) := by
      positivity
    have hprod3 : 0 < Real.exp ((n : ℝ) * saddleT n + (binaryPartitionLogGen (saddleT n : ℂ)).re) *
        Real.sqrt (Real.log 2 / (2 * Real.pi)) * (saddleT n / Real.sqrt (saddleL n)) *
        divisorChainPeriodicFactor (saddleT n) := by positivity
    rw [Real.log_div hf_pos.ne' hprod3.ne', Real.log_mul hprod2.ne' hP_pos.ne',
      Real.log_mul hprod1.ne' hts_pos.ne', Real.log_mul (Real.exp_pos _).ne' hsc_pos.ne',
      Real.log_exp, Real.log_sqrt (by positivity),
      Real.log_div ht_pos.ne' (Real.sqrt_pos.mpr hL_pos).ne', Real.log_sqrt hL_pos.le]
    ring
  obtain ⟨Cr, hCr_pos, hreal_asymp⟩ := exists_binaryPartitionLogGen_real_asymp
  have hbp_err : Tendsto
      (fun n : ℕ ↦ (binaryPartitionLogGen (saddleT n : ℂ)).re -
        ((saddleL n) ^ 2 / (2 * Real.log 2) + (1 / 2 : ℝ) * saddleL n +
          (binaryPartitionPeriodic (saddleT n : ℂ)).re))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using tendsto_saddleT_zero.const_mul Cr)
    filter_upwards [eventually_saddleT_pos,
      tendsto_saddleT_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with
      n ht_pos ht_half
    simpa [saddleL, Real.norm_eq_abs] using hreal_asymp (saddleT n) ⟨ht_pos, ht_half⟩
  have huc := uniformContinuous_of_continuous_periodic_one
    continuous_divisorChainSaddlePeriodic periodic_divisorChainSaddlePeriodic
  have harg_diff : Tendsto
      (fun n : ℕ ↦ (saddleL n / Real.log 2 - Real.log (Real.log 2) / Real.log 2) -
        (Real.log (n : ℝ) - Real.log (Real.log (n : ℝ))) / Real.log 2)
      atTop (𝓝 0) := by
    have hlog1 : Tendsto
        (fun n : ℕ ↦ -Real.log (1 - Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) / Real.log 2)
        atTop (𝓝 0) := by
      simpa using tendsto_log_one_sub_log_log_div.neg.div_const (Real.log 2)
    refine hlog1.congr' ?_
    filter_upwards [eventually_saddleL_eq] with n hL
    rw [hL]; ring
  have hper_shift : Tendsto
      (fun n : ℕ ↦
        divisorChainSaddlePeriodic (saddleL n / Real.log 2 - Real.log (Real.log 2) / Real.log 2) -
          divisorChainSaddlePeriodic
            ((Real.log (n : ℝ) - Real.log (Real.log (n : ℝ))) / Real.log 2))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp huc ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp harg_diff δ hδ_pos
    refine ⟨N, fun n hn ↦ ?_⟩
    have hd : dist (saddleL n / Real.log 2 - Real.log (Real.log 2) / Real.log 2)
        ((Real.log (n : ℝ) - Real.log (Real.log (n : ℝ))) / Real.log 2) < δ := by
      have h1 := hN n hn
      rw [Real.dist_eq, sub_zero] at h1
      rw [Real.dist_eq]; exact h1
    have h2 := hδ hd
    rw [Real.dist_eq] at h2
    rw [Real.dist_eq, sub_zero]; exact h2
  have hδ_tendsto : Tendsto
      (fun n : ℕ ↦ -Real.log (1 - Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)))
      atTop (𝓝 0) := by
    simpa using tendsto_log_one_sub_log_log_div.neg
  have hlog_mul_δ_sub : Tendsto
      (fun n : ℕ ↦ Real.log (n : ℝ) *
        (-Real.log (1 - Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))) -
        Real.log (Real.log (n : ℝ)))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using tendsto_log_log_sq_div_log.const_mul 2)
    filter_upwards [tendsto_log_natCast.eventually_gt_atTop 1,
      tendsto_log_log_natCast.eventually_gt_atTop 0,
      tendsto_log_log_div_log.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with
      n hlog hll hrat
    set u : ℝ := Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)
    have hbd := abs_neg_log_one_sub_sub_le_two_sq hrat.le
    rw [Real.norm_eq_abs,
      show Real.log (n : ℝ) * (-Real.log (1 - u)) - Real.log (Real.log (n : ℝ)) =
        Real.log (n : ℝ) * (-Real.log (1 - u) - u) by
          dsimp [u]; field_simp [(by linarith : Real.log (n : ℝ) ≠ 0)],
      abs_mul, abs_of_pos (by linarith : 0 < Real.log (n : ℝ))]
    calc Real.log (n : ℝ) * |-Real.log (1 - u) - u|
        ≤ Real.log (n : ℝ) * (2 * u ^ 2) := mul_le_mul_of_nonneg_left hbd (by linarith)
      _ = 2 * ((Real.log (Real.log (n : ℝ))) ^ 2 / Real.log (n : ℝ)) := by
          dsimp [u]; field_simp [(by linarith : Real.log (n : ℝ) ≠ 0)]
  have hll_mul_δ : Tendsto
      (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) *
        (-Real.log (1 - Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using tendsto_log_log_sq_div_log.const_mul 2)
    filter_upwards [tendsto_log_natCast.eventually_gt_atTop 1,
      tendsto_log_log_natCast.eventually_gt_atTop 0,
      tendsto_log_log_div_log.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with
      n hlog hll hrat
    set u : ℝ := Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)
    have hu0 : 0 ≤ u := div_nonneg hll.le (by linarith)
    have hbd := abs_neg_log_one_sub_sub_le_two_sq hrat.le
    have hδ_le : |-Real.log (1 - u)| ≤ 2 * u := by
      have h1 : |-Real.log (1 - u)| ≤ |-Real.log (1 - u) - u| + |u| := by
        simpa using abs_add_le (-Real.log (1 - u) - u) u
      rw [abs_of_nonneg hu0] at h1
      nlinarith [hrat.le]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hll]
    calc Real.log (Real.log (n : ℝ)) * |-Real.log (1 - u)|
        ≤ Real.log (Real.log (n : ℝ)) * (2 * u) := mul_le_mul_of_nonneg_left hδ_le hll.le
      _ = 2 * ((Real.log (Real.log (n : ℝ))) ^ 2 / Real.log (n : ℝ)) := by dsimp [u]; ring
  have halg_err : Tendsto
      (fun n : ℕ ↦
        (n : ℝ) * saddleT n + (saddleL n) ^ 2 / (2 * Real.log 2) - (1 / 2 : ℝ) * saddleL n -
          (1 / 2 : ℝ) * Real.log (saddleL n) -
          (divisorChainMainTerm (n : ℝ) +
            (Real.log (Real.log 2)) ^ 2 / (2 * Real.log 2) -
            (1 / 2 : ℝ) * Real.log (Real.log 2)))
      atTop (𝓝 0) := by
    have hcomb : Tendsto
        (fun n : ℕ ↦
          (1 / Real.log 2) * (Real.log (n : ℝ) *
              (-Real.log (1 - Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))) -
              Real.log (Real.log (n : ℝ))) -
            (1 / Real.log 2) * (Real.log (Real.log (n : ℝ)) *
              (-Real.log (1 - Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)))) +
            (Real.log (Real.log 2) / Real.log 2 - 1 / 2) *
              (-Real.log (1 - Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))) +
            (1 / (2 * Real.log 2)) *
              (-Real.log (1 - Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))) ^ 2 -
            (1 / 2 : ℝ) * (Real.log (saddleL n) - Real.log (Real.log (n : ℝ))))
        atTop (𝓝 0) := by
      have t1 := hlog_mul_δ_sub.const_mul (1 / Real.log 2)
      have t2 := hll_mul_δ.const_mul (1 / Real.log 2)
      have t3 := hδ_tendsto.const_mul (Real.log (Real.log 2) / Real.log 2 - 1 / 2)
      have t4 := (hδ_tendsto.pow 2).const_mul (1 / (2 * Real.log 2))
      have t5 := tendsto_log_saddleL_sub_log_log.const_mul (1 / 2 : ℝ)
      simpa using ((((t1.sub t2).add t3).add t4).sub t5)
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop 3, eventually_saddleL_eq] with n hn3 hL_eq
    have hnt : (n : ℝ) * saddleT n =
        (Real.log (n : ℝ) - Real.log (Real.log (n : ℝ))) / Real.log 2 := by
      dsimp [saddleT]; field_simp [(by exact_mod_cast (by omega : n ≠ 0) : (n : ℝ) ≠ 0), hl2.ne']
    rw [divisorChainMainTerm_def, hnt, hL_eq]
    field_simp [hl2.ne']; ring
  have htot := ((hlog_ratio.add hbp_err).add hper_shift).add halg_err
  rw [add_zero, add_zero, add_zero] at htot
  refine htot.congr' ?_
  filter_upwards [eventually_saddleT_pos] with n ht_pos
  have hlog_t : Real.log (saddleT n) = -saddleL n := by
    dsimp [saddleL]; rw [one_div, Real.log_inv, neg_neg]
  have h2pow : (2 : ℝ) ^ (-(saddleL n / Real.log 2 - Real.log (Real.log 2) / Real.log 2 +
      Real.log (Real.log 2) / Real.log 2)) = saddleT n := by
    rw [show -(saddleL n / Real.log 2 - Real.log (Real.log 2) / Real.log 2 +
        Real.log (Real.log 2) / Real.log 2) = -(saddleL n / Real.log 2) by ring,
      Real.rpow_def_of_pos zero_lt_two,
      show Real.log 2 * -(saddleL n / Real.log 2) = -saddleL n by field_simp [hl2.ne'],
      ← hlog_t, Real.exp_log ht_pos]
  rw [divisorChainSaddlePeriodic_def (saddleL n / Real.log 2 - Real.log (Real.log 2) / Real.log 2),
    h2pow, hlog_t]
  ring

end Nat

