module

public import PaperLib.NumberTheory.PrimeCounting.ModifiedMertens.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PrimeLogError
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
import PaperLib.NumberTheory.RiemannHypothesis.Generalized
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.NumberTheory.LSeries.SumCoeff

/-!
# The Mertens Chebyshev Tail Integral, Concavity Bounds, and Mellin Continuation

This module defines the Chebyshev tail integral
$$H(x) = \int_x^\infty (\theta(t) - t)\,\frac{\log t + 1}{t^2 (\log t)^2}\,dt,$$
establishes its integrability, continuity, decay, boundedness, exact Stieltjes–Abel identities
relating $H(x)$ to `PaperLib.EulerProduct.mertensLogRem` ($R(x)$) and
`PaperLib.EulerProduct.modifiedMertensRem` ($Q(x)$), and strict concavity lower and quantitative
upper bounds for $\log\log$. It develops the Mellin transform theory of $H(x)$: the Mellin kernels
`tailMellinK`, `tailMellinK₁`, `thetaMellinA`, `psiCompactMellin`, `psiSubThetaMellin`, and
`thetaMellinM`, their differentiation identities, the identity `thetaMellinA = thetaMellinM` via
$\zeta_1(w) = (w - 1)\zeta(w)$, and the analytic continuation of the removable-singularity
quotient $s \mapsto (H(x_1) - x_1^s K(x_1, s)) / s$ across $s = 0$ down to any
$\sigma_1 \in (-1/2, 0)$.

## Main declarations

- Tail integral and basic regularity (`namespace PaperLib.EulerProduct`):
  `PaperLib.EulerProduct.mertensThetaTail`, `PaperLib.EulerProduct.mertensThetaTail_def`,
  `PaperLib.EulerProduct.integrableOn_mertensThetaTail`,
  `PaperLib.EulerProduct.mertensThetaTail_eq_sub_intervalIntegral`,
  `PaperLib.EulerProduct.continuousOn_mertensThetaTail`,
  `PaperLib.EulerProduct.tendsto_mertensThetaTail_atTop`,
  `PaperLib.EulerProduct.exists_abs_mertensThetaTail_le`.
- Stieltjes–Abel and concavity identities (`namespace PaperLib.EulerProduct`):
  `PaperLib.EulerProduct.mertensLogRem_eq_sub_mertensThetaTail`,
  `PaperLib.EulerProduct.modifiedMertensRem_eq_neg_mertensThetaTail_sub_add`,
  `PaperLib.EulerProduct.log_log_sub_le_div_mul_log`,
  `PaperLib.EulerProduct.concavity_error_nonneg`,
  `PaperLib.EulerProduct.modifiedMertensRem_ge_neg_mertensThetaTail_sub`,
  `PaperLib.EulerProduct.concavity_error_le_general`,
  `PaperLib.EulerProduct.concavity_error_le_of_le`.
- Mellin transforms and analytic continuation (`namespace PaperLib.EulerProduct`):
  `PaperLib.EulerProduct.tailMellinK`, `PaperLib.EulerProduct.tailMellinK_def`,
  `PaperLib.EulerProduct.tailMellinK₁`, `PaperLib.EulerProduct.tailMellinK₁_def`,
  `PaperLib.EulerProduct.thetaMellinA`, `PaperLib.EulerProduct.thetaMellinA_def`,
  `PaperLib.EulerProduct.psiCompactMellin`, `PaperLib.EulerProduct.psiCompactMellin_def`,
  `PaperLib.EulerProduct.psiSubThetaMellin`, `PaperLib.EulerProduct.psiSubThetaMellin_def`,
  `PaperLib.EulerProduct.thetaMellinM`, `PaperLib.EulerProduct.thetaMellinM_def`,
  `PaperLib.EulerProduct.hasDerivAt_tailMellinK`, `PaperLib.EulerProduct.hasDerivAt_tailMellinK₁`,
  `PaperLib.EulerProduct.differentiableAt_thetaMellinA`,
  `PaperLib.EulerProduct.tendsto_tailMellinK_nhdsGT_zero`,
  `PaperLib.EulerProduct.differentiable_psiCompactMellin`,
  `PaperLib.EulerProduct.differentiableOn_psiSubThetaMellin`,
  `PaperLib.EulerProduct.thetaMellinA_eq_thetaMellinM`,
  `PaperLib.EulerProduct.exists_analytic_quotient_tailMellinK`.

## References

* Gennadiy Kalyabin, *Remainder in the Modified Mertens Formula and Ramanujan Inequality*,
  arXiv:2201.02663 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory Set
open scoped Topology ArithmeticFunction.vonMangoldt

namespace PaperLib.EulerProduct

open _root_.EulerProduct

/-! ### Part 1: Stieltjes–Abel Identity and Concavity Decomposition -/

section MertensThetaTail

/-- The Chebyshev tail integral
$H(x) = \int_x^\infty (\theta(t) - t) \frac{\log t + 1}{t^2 (\log t)^2}\,dt$ governing the
difference between Mertens's prime sums and their logarithmic approximations. -/
noncomputable def mertensThetaTail (x : ℝ) : ℝ :=
  ∫ t in Set.Ioi x, (Chebyshev.theta t - t) * ((Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2))

/-- Defining equation for `PaperLib.EulerProduct.mertensThetaTail`. -/
theorem mertensThetaTail_def (x : ℝ) :
    mertensThetaTail x = ∫ t in Set.Ioi x,
      (Chebyshev.theta t - t) * ((Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)) := by
  unfold mertensThetaTail; rfl

private lemma hasDerivAt_inv_mul_log {t : ℝ} (ht1 : 1 < t) :
    HasDerivAt (fun u : ℝ ↦ (u * Real.log u)⁻¹)
      (-((Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2))) t := by
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have hlog : 0 < Real.log t := Real.log_pos ht1
  have hmul : HasDerivAt (fun u : ℝ ↦ u * Real.log u) (1 * Real.log t + t * t⁻¹) t :=
    (hasDerivAt_id t).mul (Real.hasDerivAt_log ht0.ne')
  refine (hmul.inv (mul_pos ht0 hlog).ne').congr_deriv ?_
  field_simp [ht0.ne', hlog.ne']

private lemma hasDerivAt_neg_inv_log {t : ℝ} (ht1 : 1 < t) :
    HasDerivAt (fun u : ℝ ↦ -(Real.log u)⁻¹) (1 / (t * (Real.log t) ^ 2)) t := by
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have hlog : 0 < Real.log t := Real.log_pos ht1
  refine (((Real.hasDerivAt_log ht0.ne').inv hlog.ne').neg).congr_deriv ?_
  field_simp [ht0.ne', hlog.ne']

private lemma integrableOn_inv_mul_log_sq {x : ℝ} (hx : 1 < x) :
    IntegrableOn (fun t : ℝ ↦ 1 / (t * (Real.log t) ^ 2)) (Set.Ioi x) := by
  refine integrableOn_Ioi_deriv_of_nonneg'
    (g := fun u : ℝ ↦ -(Real.log u)⁻¹) (a := x) (l := 0)
    (fun t ht ↦ hasDerivAt_neg_inv_log (hx.trans_le ht))
    (fun t ht ↦ by
      have : 0 < t := zero_lt_one.trans (hx.trans ht)
      have : 0 < Real.log t := Real.log_pos (hx.trans ht)
      positivity) ?_
  simpa using (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).neg

/-- For every $x \ge 2$, the integrand of `mertensThetaTail` is integrable on $(x, \infty)$. -/
theorem integrableOn_mertensThetaTail {x : ℝ} (hx : 2 ≤ x) :
    IntegrableOn
      (fun t : ℝ ↦ (Chebyshev.theta t - t) * ((Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)))
      (Set.Ioi x) := by
  obtain ⟨C, hC_pos, hC⟩ := Chebyshev.exists_abs_theta_sub_self_le 1
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ (Chebyshev.theta t - t) * ((Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)))
      (volume.restrict (Set.Ioi x)) :=
    ((Chebyshev.theta_mono.measurable.sub measurable_id).mul
      ((Real.measurable_log.add measurable_const).div
        ((measurable_id.pow_const 2).mul (Real.measurable_log.pow_const 2)))).aestronglyMeasurable
  refine ((integrableOn_inv_mul_log_sq (by linarith)).const_mul (3 * C)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : x < t)
  have ht2 : 2 ≤ t := hx.trans ht.le
  have ht0 : 0 < t := by linarith
  have hlogt_ge : (1 / 2 : ℝ) ≤ Real.log t := hlog2.trans (Real.log_le_log two_pos ht2)
  have hlogt_pos : 0 < Real.log t := by linarith
  have hth := hC t ht2; rw [pow_one] at hth
  have hwnn : 0 ≤ (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2) := by positivity
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hwnn]
  calc |Chebyshev.theta t - t| * ((Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2))
      ≤ (C * t / Real.log t) * ((3 * Real.log t) / (t ^ 2 * (Real.log t) ^ 2)) :=
        mul_le_mul hth (div_le_div_of_nonneg_right (by linarith) (by positivity))
          hwnn (by positivity)
    _ = (3 * C) * (1 / (t * (Real.log t) ^ 2)) := by field_simp [ht0.ne', hlogt_pos.ne']

/-- Splitting `mertensThetaTail` across an interval $[a, x]$ with $2 \le a \le x$:
$H(x) = H(a) - \int_a^x (\theta(t) - t)\,\frac{\log t + 1}{t^2 (\log t)^2}\,dt$. -/
theorem mertensThetaTail_eq_sub_intervalIntegral {a x : ℝ} (ha : 2 ≤ a) (hax : a ≤ x) :
    mertensThetaTail x = mertensThetaTail a -
      ∫ t in a..x, (Chebyshev.theta t - t) * ((Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)) := by
  set g : ℝ → ℝ :=
    fun t ↦ (Chebyshev.theta t - t) * ((Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2))
  have hadd : ∫ t in Set.Ioi a, g t = (∫ t in Set.Ioc a x, g t) + ∫ t in Set.Ioi x, g t := by
    rw [show Set.Ioi a = Set.Ioc a x ∪ Set.Ioi x from (Set.Ioc_union_Ioi_eq_Ioi hax).symm,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        ((integrableOn_mertensThetaTail ha).mono_set Set.Ioc_subset_Ioi_self)
        (integrableOn_mertensThetaTail (ha.trans hax))]
  rw [intervalIntegral.integral_of_le hax, mertensThetaTail_def, mertensThetaTail_def]
  linarith

/-- The tail integral `mertensThetaTail` is continuous on $[2, \infty)$. -/
theorem continuousOn_mertensThetaTail : ContinuousOn mertensThetaTail (Set.Ici 2) := by
  set g : ℝ → ℝ :=
    fun t ↦ (Chebyshev.theta t - t) * ((Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2))
  have hint2 : IntegrableOn g (Set.Ioi 2) := integrableOn_mertensThetaTail le_rfl
  intro x hx
  have hx2 : 2 ≤ x := hx
  have hI : IntegrableOn g (Set.uIcc 2 (x + 1)) := by
    rw [Set.uIcc_of_le (by linarith : (2 : ℝ) ≤ x + 1)]
    have hsub : Set.Ioc (2 : ℝ) (x + 1) ⊆ Set.Ioi 2 := Set.Ioc_subset_Ioi_self
    exact (integrableOn_Icc_iff_integrableOn_Ioc).mpr (hint2.mono_set hsub)
  have hprim : ContinuousOn (fun y : ℝ ↦ mertensThetaTail 2 - ∫ t in (2 : ℝ)..y, g t)
      (Set.uIcc 2 (x + 1)) :=
    continuousOn_const.sub (intervalIntegral.continuousOn_primitive_interval hI)
  have hcont_at : ContinuousWithinAt
      (fun y : ℝ ↦ mertensThetaTail 2 - ∫ t in (2 : ℝ)..y, g t) (Set.Ici 2) x := by
    have hnhds : Set.uIcc 2 (x + 1) ∈ 𝓝[Set.Ici 2] x := by
      rw [Set.uIcc_of_le (by linarith : (2 : ℝ) ≤ x + 1)]
      exact Filter.mem_of_superset
        (inter_mem_nhdsWithin (Set.Ici 2) (Iio_mem_nhds (by linarith : x < x + 1)))
        fun y hy ↦ ⟨hy.1, hy.2.le⟩
    have hx_mem : x ∈ Set.uIcc 2 (x + 1) := by
      rw [Set.uIcc_of_le (by linarith)]; exact ⟨hx2, by linarith⟩
    exact (hprim x hx_mem).mono_of_mem_nhdsWithin hnhds
  refine hcont_at.congr (fun y hy ↦ mertensThetaTail_eq_sub_intervalIntegral le_rfl hy) ?_
  exact mertensThetaTail_eq_sub_intervalIntegral le_rfl hx2

/-- As $x \to \infty$, `mertensThetaTail x` tends to $0$. -/
theorem tendsto_mertensThetaTail_atTop : Tendsto mertensThetaTail atTop (𝓝 0) := by
  set g : ℝ → ℝ :=
    fun t ↦ (Chebyshev.theta t - t) * ((Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2))
  have hint2 : IntegrableOn g (Set.Ioi 2) := integrableOn_mertensThetaTail le_rfl
  have hlim : Tendsto (fun x : ℝ ↦ ∫ t in (2 : ℝ)..x, g t) atTop (𝓝 (mertensThetaTail 2)) := by
    rw [mertensThetaTail_def]
    exact intervalIntegral_tendsto_integral_Ioi 2 hint2 tendsto_id
  have hsub : Tendsto (fun x : ℝ ↦ mertensThetaTail 2 - ∫ t in (2 : ℝ)..x, g t) atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := mertensThetaTail 2)).sub hlim
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  exact (mertensThetaTail_eq_sub_intervalIntegral le_rfl hx).symm

/-- Exact Stieltjes–Abel representation of the classical Mertens logarithmic remainder: for every
$x \ge 2$,
$$R(x) = \frac{\theta(x) - x}{x \log x} - H(x) - \sum_{p > x} d_p.$$ -/
theorem mertensLogRem_eq_sub_mertensThetaTail {x : ℝ} (hx : 2 ≤ x) :
    mertensLogRem x = (Chebyshev.theta x - x) / (x * Real.log x) - mertensThetaTail x -
      ∑' p : ℕ, if x < (p : ℝ) then primeLogDefect p else 0 := by
  have hx1 : 1 < x := by linarith
  have hx0 : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx1
  set c : ℕ → ℝ := fun n ↦ if n.Prime then Real.log (n : ℝ) else 0
  set f : ℝ → ℝ := fun t ↦ (t * Real.log t)⁻¹
  set φ : ℝ → ℝ := fun t ↦ (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)
  have hc_sum (t : ℝ) : ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k = Chebyshev.theta t := by
    rw [Chebyshev.theta_eq_sum_Icc, sum_filter]
  have hident : ∀ y : ℝ, x ≤ y →
      (mertensSecondSum y - Real.log (Real.log y)) -
        (mertensSecondSum x - Real.log (Real.log x)) =
        (Chebyshev.theta y - y) / (y * Real.log y) -
          (Chebyshev.theta x - x) / (x * Real.log x) +
          ∫ t in x..y, (Chebyshev.theta t - t) * φ t := by
    intro y hxy
    have hy1 : 1 < y := hx1.trans_le hxy
    have hy0 : 0 < y := zero_lt_one.trans hy1
    have hlogy_pos : 0 < Real.log y := Real.log_pos hy1
    have hf_deriv : ∀ t ∈ Set.Icc x y, HasDerivAt f (-φ t) t :=
      fun t ht ↦ hasDerivAt_inv_mul_log (hx1.trans_le ht.1)
    have hlog_cont : ContinuousOn Real.log (Set.Icc x y) :=
      Real.continuousOn_log.mono fun t ht ↦ (hx0.trans_le ht.1).ne'
    have hφ_cont : ContinuousOn φ (Set.Icc x y) :=
      (hlog_cont.add continuousOn_const).div ((continuousOn_id.pow 2).mul (hlog_cont.pow 2))
        fun t ht ↦ (mul_pos (sq_pos_of_pos (hx0.trans_le ht.1))
          (sq_pos_of_pos (Real.log_pos (hx1.trans_le ht.1)))).ne'
    have hdf_int : IntegrableOn (deriv f) (Set.Icc x y) :=
      hφ_cont.neg.integrableOn_Icc.congr_fun
        (fun t ht ↦ ((hf_deriv t ht).deriv).symm) measurableSet_Icc
    have habel := sum_mul_eq_sub_sub_integral_mul c hx0.le hxy
      (fun t ht ↦ (hf_deriv t ht).differentiableAt) hdf_int
    have hM2_diff : mertensSecondSum y - mertensSecondSum x =
        ∑ k ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, f k * c k := by
      have hsub : Nat.primesLE ⌊x⌋₊ ⊆ Nat.primesLE ⌊y⌋₊ := fun p hp ↦ by
        rw [Nat.mem_primesLE] at hp ⊢
        exact ⟨hp.1.trans (Nat.floor_mono hxy), hp.2⟩
      rw [mertensSecondSum_eq, mertensSecondSum_eq, ← Finset.sum_sdiff_eq_sub hsub]
      have hsdiff : Nat.primesLE ⌊y⌋₊ \ Nat.primesLE ⌊x⌋₊ =
          (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime := by
        ext p
        simp only [Finset.mem_sdiff, Nat.mem_primesLE, Finset.mem_filter, Finset.mem_Ioc]
        refine ⟨fun ⟨⟨h1, hp⟩, h2⟩ ↦ ⟨⟨?_, h1⟩, hp⟩,
          fun ⟨⟨h1, h2⟩, hp⟩ ↦ ⟨⟨h2, hp⟩, fun h ↦ by omega⟩⟩
        have hnot : ¬ p ≤ ⌊x⌋₊ := fun hle ↦ h2 ⟨hle, hp⟩
        omega
      rw [hsdiff, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [f, c]
      split_ifs with hkp
      · have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hkp.one_lt
        have hk0 : (k : ℝ) ≠ 0 := by linarith
        have hlk0 : Real.log (k : ℝ) ≠ 0 := (Real.log_pos hk1).ne'
        field_simp
      · ring
    have hint_theta : ∫ t in Set.Ioc x y, deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k =
        -(∫ t in x..y, Chebyshev.theta t * φ t) := by
      rw [intervalIntegral.integral_of_le hxy, ← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      rw [(hf_deriv t (Set.Ioc_subset_Icc_self ht)).deriv, hc_sum]
      ring
    have hloglog : Real.log (Real.log y) - Real.log (Real.log x) =
        (1 / Real.log y - 1 / Real.log x) + ∫ t in x..y, t * φ t := by
      have hderiv_g : ∀ t ∈ Set.uIcc x y,
          HasDerivAt (fun u : ℝ ↦ Real.log (Real.log u) - 1 / Real.log u) (t * φ t) t := by
        intro t ht
        rw [Set.uIcc_of_le hxy] at ht
        have ht1 : 1 < t := hx1.trans_le ht.1
        have ht0 : 0 < t := zero_lt_one.trans ht1
        have hlt : 0 < Real.log t := Real.log_pos ht1
        have h1 : HasDerivAt (fun u : ℝ ↦ Real.log (Real.log u)) (t⁻¹ / Real.log t) t :=
          (Real.hasDerivAt_log ht0.ne').log hlt.ne'
        have h2 : HasDerivAt (fun u : ℝ ↦ 1 / Real.log u)
            (-(1 / (t * (Real.log t) ^ 2))) t := by
          have hinv := (Real.hasDerivAt_log ht0.ne').inv hlt.ne'
          refine (hinv.congr_of_eventuallyEq
            (Eventually.of_forall fun u ↦ one_div _)).congr_deriv ?_
          have ht_ne : t ≠ 0 := ht0.ne'
          have hl_ne : Real.log t ≠ 0 := hlt.ne'
          field_simp
        refine (h1.sub h2).congr_deriv ?_
        have ht_ne : t ≠ 0 := ht0.ne'
        have hl_ne : Real.log t ≠ 0 := hlt.ne'
        simp only [φ]
        field_simp
        ring
      have hint_tφ : IntervalIntegrable (fun t : ℝ ↦ t * φ t) volume x y :=
        (continuousOn_id.mul hφ_cont).intervalIntegrable_of_Icc hxy
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_g hint_tφ
      linarith
    have hint_th_int : IntervalIntegrable (fun t : ℝ ↦ Chebyshev.theta t * φ t) volume x y := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hxy]
      have h1 := (integrableOn_mul_sum_Icc c (m := 0) hx0.le hdf_int).mono_set
        Set.Ioc_subset_Icc_self
      refine h1.neg.congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
      simp only [Pi.neg_apply]
      rw [(hf_deriv t (Set.Ioc_subset_Icc_self ht)).deriv, hc_sum]
      ring
    have hint_tφ_int : IntervalIntegrable (fun t : ℝ ↦ t * φ t) volume x y :=
      (continuousOn_id.mul hφ_cont).intervalIntegrable_of_Icc hxy
    have hint_sub : ∫ t in x..y, (Chebyshev.theta t - t) * φ t =
        (∫ t in x..y, Chebyshev.theta t * φ t) - ∫ t in x..y, t * φ t := by
      rw [← intervalIntegral.integral_sub hint_th_int hint_tφ_int]
      refine intervalIntegral.integral_congr fun t _ ↦ by ring
    have hfx : f x * Chebyshev.theta x - 1 / Real.log x =
        (Chebyshev.theta x - x) / (x * Real.log x) := by
      simp only [f]
      have hx_ne : x ≠ 0 := hx0.ne'
      have hl_ne : Real.log x ≠ 0 := hlogx_pos.ne'
      field_simp
    have hfy : f y * Chebyshev.theta y - 1 / Real.log y =
        (Chebyshev.theta y - y) / (y * Real.log y) := by
      simp only [f]
      have hy_ne : y ≠ 0 := hy0.ne'
      have hl_ne : Real.log y ≠ 0 := hlogy_pos.ne'
      field_simp
    rw [hc_sum y, hc_sum x, hint_theta] at habel
    linarith
  have hlim_lhs :
      Tendsto (fun y : ℝ ↦ (mertensSecondSum y - Real.log (Real.log y)) -
          (mertensSecondSum x - Real.log (Real.log x)))
        atTop (𝓝 (meisselMertensConstant - (mertensSecondSum x - Real.log (Real.log x)))) :=
    tendsto_mertensSecondSum_sub_log_log.sub_const _
  have hlim_theta : Tendsto (fun y : ℝ ↦ (Chebyshev.theta y - y) / (y * Real.log y))
      atTop (𝓝 0) := by
    obtain ⟨C, _, hC⟩ := Chebyshev.exists_abs_theta_sub_self_le 1
    have h0 : Tendsto (fun y : ℝ ↦ C / (Real.log y) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp Real.tendsto_log_atTop)
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with y hy
    have hy0 : 0 < y := by linarith
    have hly : 0 < Real.log y := Real.log_pos (by linarith)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hy0 hly)]
    have hth := hC y hy
    rw [pow_one] at hth
    calc |Chebyshev.theta y - y| / (y * Real.log y)
        ≤ (C * y / Real.log y) / (y * Real.log y) :=
          div_le_div_of_nonneg_right hth (mul_pos hy0 hly).le
      _ = C / (Real.log y) ^ 2 := by
          have hy_ne : y ≠ 0 := hy0.ne'
          have hl_ne : Real.log y ≠ 0 := hly.ne'
          field_simp
  have hlim_int : Tendsto (fun y : ℝ ↦ ∫ t in x..y, (Chebyshev.theta t - t) * φ t)
      atTop (𝓝 (mertensThetaTail x)) := by
    rw [mertensThetaTail_def]
    exact intervalIntegral_tendsto_integral_Ioi x (integrableOn_mertensThetaTail hx) tendsto_id
  have hlim_rhs :
      Tendsto (fun y : ℝ ↦ (Chebyshev.theta y - y) / (y * Real.log y) -
          (Chebyshev.theta x - x) / (x * Real.log x) +
          ∫ t in x..y, (Chebyshev.theta t - t) * φ t)
        atTop (𝓝 (0 - (Chebyshev.theta x - x) / (x * Real.log x) + mertensThetaTail x)) :=
    (hlim_theta.sub_const _).add hlim_int
  have hlim_rhs' :
      Tendsto (fun y : ℝ ↦ (mertensSecondSum y - Real.log (Real.log y)) -
          (mertensSecondSum x - Real.log (Real.log x)))
        atTop (𝓝 (0 - (Chebyshev.theta x - x) / (x * Real.log x) + mertensThetaTail x)) :=
    hlim_rhs.congr' (by
      filter_upwards [eventually_ge_atTop x] with y hy; exact (hident y hy).symm)
  have heq : meisselMertensConstant - (mertensSecondSum x - Real.log (Real.log x)) =
      0 - (Chebyshev.theta x - x) / (x * Real.log x) + mertensThetaTail x :=
    tendsto_nhds_unique hlim_lhs hlim_rhs'
  have hbridge := mertensLogSum_sub_mertensSecondSum_eq_sub_tsum_gt hx0.le
  rw [mertensLogRem_def]
  linarith

/-- Concavity decomposition of Nicolas's modified Mertens remainder: for every $x \ge 3$,
$$Q(x) = -H(x) - \sum_{p > x} d_p + \Bigl(\frac{\theta(x) - x}{x \log x} -
  \bigl(\log\log\theta(x) - \log\log x\bigr)\Bigr).$$ -/
theorem modifiedMertensRem_eq_neg_mertensThetaTail_sub_add {x : ℝ} (hx : 3 ≤ x) :
    modifiedMertensRem x = -mertensThetaTail x -
      (∑' p : ℕ, if x < (p : ℝ) then primeLogDefect p else 0) +
      ((Chebyshev.theta x - x) / (x * Real.log x) -
        (Real.log (Real.log (Chebyshev.theta x)) - Real.log (Real.log x))) := by
  have hR := mertensLogRem_eq_sub_mertensThetaTail (by linarith : (2 : ℝ) ≤ x)
  have hdiff := mertensLogRem_sub_modifiedMertensRem x
  linarith

private lemma log_log_sub_eq_integral {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    Real.log (Real.log b) - Real.log (Real.log a) = ∫ t in a..b, (t * Real.log t)⁻¹ := by
  symm
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun u : ℝ ↦ Real.log (Real.log u)) (t * Real.log t)⁻¹ t := by
    intro t ht
    have ht1 : 1 < t := (lt_min ha hb).trans_le ht.1
    have ht0 : 0 < t := zero_lt_one.trans ht1
    have hlt : 0 < Real.log t := Real.log_pos ht1
    refine ((Real.hasDerivAt_log ht0.ne').log hlt.ne').congr_deriv ?_
    rw [div_eq_mul_inv, mul_inv]
  have hint : IntervalIntegrable (fun t : ℝ ↦ (t * Real.log t)⁻¹) volume a b := by
    refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
    have ht1 : 1 < t := (lt_min ha hb).trans_le ht.1
    have ht0 : 0 < t := zero_lt_one.trans ht1
    have hlt : 0 < Real.log t := Real.log_pos ht1
    exact ((continuousAt_id.mul (Real.continuousAt_log ht0.ne')).inv₀
      (mul_pos ht0 hlt).ne').continuousWithinAt
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-- Concavity inequality for $\log\log$: for all $x > 1$ and $u > 1$,
$$\log\log u - \log\log x \le \frac{u - x}{x \log x}.$$ -/
theorem log_log_sub_le_div_mul_log {x u : ℝ} (hx : 1 < x) (hu : 1 < u) :
    Real.log (Real.log u) - Real.log (Real.log x) ≤ (u - x) / (x * Real.log x) := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hlogx : 0 < Real.log x := Real.log_pos hx
  have hmul_pos : 0 < x * Real.log x := mul_pos hx0 hlogx
  have hcont : ∀ a b : ℝ, 1 < a → a ≤ b →
      IntervalIntegrable (fun t : ℝ ↦ (t * Real.log t)⁻¹) volume a b := fun a b ha hab ↦ by
    refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
    rw [Set.uIcc_of_le hab] at ht
    have ht1 : 1 < t := ha.trans_le ht.1
    exact ((continuousAt_id.mul (Real.continuousAt_log (zero_lt_one.trans ht1).ne')).inv₀
      (mul_pos (zero_lt_one.trans ht1) (Real.log_pos ht1)).ne').continuousWithinAt
  rcases le_or_gt x u with hxu | hux
  · rw [log_log_sub_eq_integral hx hu]
    have hle : ∫ t in x..u, (t * Real.log t)⁻¹ ≤ ∫ _ in x..u, (x * Real.log x)⁻¹ := by
      refine intervalIntegral.integral_mono_on hxu (hcont x u hx hxu)
        intervalIntegrable_const fun t ht ↦ ?_
      exact inv_anti₀ hmul_pos (mul_le_mul ht.1 (Real.log_le_log hx0 ht.1) hlogx.le
        (hx0.le.trans ht.1))
    rw [intervalIntegral.integral_const, smul_eq_mul, ← div_eq_mul_inv] at hle
    exact hle
  · have hle : ∫ _ in u..x, (x * Real.log x)⁻¹ ≤ ∫ t in u..x, (t * Real.log t)⁻¹ := by
      refine intervalIntegral.integral_mono_on hux.le intervalIntegrable_const
        (hcont u x hu hux.le) fun t ht ↦ ?_
      have ht1 : 1 < t := hu.trans_le ht.1
      have ht0 : 0 < t := zero_lt_one.trans ht1
      have hlt : 0 < Real.log t := Real.log_pos ht1
      exact inv_anti₀ (mul_pos ht0 hlt) (mul_le_mul ht.2 (Real.log_le_log ht0 ht.2) hlt.le hx0.le)
    rw [intervalIntegral.integral_const, smul_eq_mul, ← log_log_sub_eq_integral hu hx] at hle
    have hmul_eq : (x - u) * (x * Real.log x)⁻¹ = -((u - x) / (x * Real.log x)) := by ring
    linarith

/-- Nonnegativity of the concavity remainder in Nicolas's decomposition: for every $x \ge 3$,
$$0 \le \frac{\theta(x) - x}{x \log x} - \bigl(\log\log\theta(x) - \log\log x\bigr).$$ -/
theorem concavity_error_nonneg {x : ℝ} (hx : 3 ≤ x) :
    0 ≤ (Chebyshev.theta x - x) / (x * Real.log x) -
      (Real.log (Real.log (Chebyshev.theta x)) - Real.log (Real.log x)) :=
  sub_nonneg.mpr
    (log_log_sub_le_div_mul_log (by linarith) (PaperLib.Chebyshev.one_lt_theta_of_three_le hx))

/-- Concavity lower bound on Nicolas's modified Mertens remainder: for every $x \ge 3$,
$$-H(x) - \sum_{p > x} d_p \le Q(x).$$ -/
theorem modifiedMertensRem_ge_neg_mertensThetaTail_sub {x : ℝ} (hx : 3 ≤ x) :
    -mertensThetaTail x - (∑' p : ℕ, if x < (p : ℝ) then primeLogDefect p else 0) ≤
      modifiedMertensRem x := by
  rw [modifiedMertensRem_eq_neg_mertensThetaTail_sub_add hx]
  linarith [concavity_error_nonneg hx]

/-- Quantitative two-sided concavity upper bound for $\log\log$: for all $x > 1$ and $u > 1$,
writing $m = \min(x, u)$ and $M = \max(x, u)$,
$$0 \le \frac{u - x}{x \log x} - (\log\log u - \log\log x) \le
  \frac{(u - x)^2 (\log M + 1)}{x \log x \cdot m \log m}.$$ -/
theorem concavity_error_le_general {x u : ℝ} (hx : 1 < x) (hu : 1 < u) :
    (u - x) / (x * Real.log x) - (Real.log (Real.log u) - Real.log (Real.log x)) ≤
      (u - x) ^ 2 * (Real.log (max x u) + 1) /
        ((x * Real.log x) * (min x u * Real.log (min x u))) := by
  set m : ℝ := min x u
  set M : ℝ := max x u
  have hm1 : 1 < m := lt_min hx hu
  have hm0 : 0 < m := zero_lt_one.trans hm1
  have hlm : 0 < Real.log m := Real.log_pos hm1
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hlx : 0 < Real.log x := Real.log_pos hx
  have hM1 : 1 < M := lt_of_lt_of_le hx (le_max_left x u)
  have hM0 : 0 < M := zero_lt_one.trans hM1
  have hlM : 0 < Real.log M := Real.log_pos hM1
  have hdiff_eq : (u - x) / (x * Real.log x) - (Real.log (Real.log u) - Real.log (Real.log x)) =
      ∫ t in x..u, ((x * Real.log x)⁻¹ - (t * Real.log t)⁻¹) := by
    rw [log_log_sub_eq_integral hx hu]
    have hint : IntervalIntegrable (fun t : ℝ ↦ (t * Real.log t)⁻¹) volume x u := by
      refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
      have ht1 : 1 < t := hm1.trans_le ht.1
      exact ((continuousAt_id.mul (Real.continuousAt_log (zero_lt_one.trans ht1).ne')).inv₀
        (mul_pos (zero_lt_one.trans ht1) (Real.log_pos ht1)).ne').continuousWithinAt
    rw [intervalIntegral.integral_sub intervalIntegrable_const hint,
      intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv]
  have hpt : ∀ t ∈ Set.uIcc x u,
      |(x * Real.log x)⁻¹ - (t * Real.log t)⁻¹| ≤
        |u - x| * (Real.log M + 1) / ((x * Real.log x) * (m * Real.log m)) := by
    intro t ht
    have hmt : m ≤ t := ht.1
    have htM : t ≤ M := ht.2
    have ht1 : 1 < t := hm1.trans_le hmt
    have ht0 : 0 < t := zero_lt_one.trans ht1
    have hlt : 0 < Real.log t := Real.log_pos ht1
    have halg : (x * Real.log x)⁻¹ - (t * Real.log t)⁻¹ =
        (t * Real.log t - x * Real.log x) / ((x * Real.log x) * (t * Real.log t)) := by
      have h1 : x * Real.log x ≠ 0 := (mul_pos hx0 hlx).ne'
      have h2 : t * Real.log t ≠ 0 := (mul_pos ht0 hlt).ne'
      field_simp
    have hnum_int : t * Real.log t - x * Real.log x = ∫ s in x..t, (Real.log s + 1) := by
      symm
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun v : ℝ ↦ v * Real.log v) (fun s hs ↦ ?_) ?_
      · have hs1 : 1 < s := (lt_min hx ht1).trans_le hs.1
        have hs0 : 0 < s := zero_lt_one.trans hs1
        refine ((hasDerivAt_id s).mul (Real.hasDerivAt_log hs0.ne')).congr_deriv ?_
        have hs_ne : s ≠ 0 := hs0.ne'
        simp only [id_eq]
        field_simp
      · refine ContinuousOn.intervalIntegrable fun s hs ↦ ?_
        have hs1 : 1 < s := (lt_min hx ht1).trans_le hs.1
        exact ((Real.continuousAt_log (zero_lt_one.trans hs1).ne').add
          continuousAt_const).continuousWithinAt
    have hnum_le : |t * Real.log t - x * Real.log x| ≤ |t - x| * (Real.log M + 1) := by
      rw [hnum_int, ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := Real.log M + 1) ?_).trans_eq (mul_comm _ _)
      intro s hs
      have hsm : m ≤ s := le_trans (le_min (min_le_left x u) hmt) (Set.Ioc_subset_Icc_self hs).1
      have hsM : s ≤ M := le_trans (Set.Ioc_subset_Icc_self hs).2 (max_le (le_max_left x u) htM)
      have hs1 : 1 < s := hm1.trans_le hsm
      have hls_nn : 0 ≤ Real.log s + 1 := by linarith [Real.log_pos hs1]
      rw [Real.norm_eq_abs, abs_of_nonneg hls_nn]
      linarith [Real.log_le_log (zero_lt_one.trans hs1) hsM]
    have htx_le : |t - x| ≤ |u - x| := by
      rw [abs_le]
      rcases le_or_gt x u with hxu | hux
      · rw [Set.uIcc_of_le hxu] at ht
        rw [abs_of_nonneg (sub_nonneg.mpr hxu)]
        exact ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
      · rw [Set.uIcc_of_ge hux.le] at ht
        rw [abs_of_neg (sub_neg.mpr hux)]
        exact ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
    have hden_le : (x * Real.log x) * (m * Real.log m) ≤ (x * Real.log x) * (t * Real.log t) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hmt (Real.log_le_log hm0 hmt) hlm.le ht0.le) (mul_pos hx0 hlx).le
    rw [halg, abs_div, abs_of_pos (mul_pos (mul_pos hx0 hlx) (mul_pos ht0 hlt))]
    calc |t * Real.log t - x * Real.log x| / ((x * Real.log x) * (t * Real.log t))
        ≤ (|t - x| * (Real.log M + 1)) / ((x * Real.log x) * (m * Real.log m)) :=
          div_le_div₀ (by positivity) hnum_le
            (mul_pos (mul_pos hx0 hlx) (mul_pos hm0 hlm)) hden_le
      _ ≤ (|u - x| * (Real.log M + 1)) / ((x * Real.log x) * (m * Real.log m)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right htx_le (by positivity))
            (by positivity)
  rw [hdiff_eq]
  calc ∫ t in x..u, ((x * Real.log x)⁻¹ - (t * Real.log t)⁻¹)
      ≤ ‖∫ t in x..u, ((x * Real.log x)⁻¹ - (t * Real.log t)⁻¹)‖ := le_abs_self _
    _ ≤ (|u - x| * (Real.log M + 1) / ((x * Real.log x) * (m * Real.log m))) * |u - x| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
          rw [Real.norm_eq_abs]
          exact hpt t (Set.Ioc_subset_Icc_self ht)
    _ = (u - x) ^ 2 * (Real.log M + 1) / ((x * Real.log x) * (m * Real.log m)) := by
        have hsq : |u - x| * |u - x| = (u - x) ^ 2 := by rw [← sq, sq_abs]
        calc (|u - x| * (Real.log M + 1) / ((x * Real.log x) * (m * Real.log m))) * |u - x|
            = (|u - x| * |u - x|) * (Real.log M + 1) /
                ((x * Real.log x) * (m * Real.log m)) := by ring
          _ = (u - x) ^ 2 * (Real.log M + 1) / ((x * Real.log x) * (m * Real.log m)) := by
              rw [hsq]

/-- Quantitative concavity upper bound when $x \ge 3$ and $x \le \theta(x)$:
$$\frac{\theta(x) - x}{x \log x} - \bigl(\log\log\theta(x) - \log\log x\bigr) \le
  \frac{(\theta(x) - x)^2 (\log\theta(x) + 1)}{x^2 (\log x)^2}.$$ -/
theorem concavity_error_le_of_le {x : ℝ} (hx : 3 ≤ x) (hlex : x ≤ Chebyshev.theta x) :
    (Chebyshev.theta x - x) / (x * Real.log x) -
        (Real.log (Real.log (Chebyshev.theta x)) - Real.log (Real.log x)) ≤
      (Chebyshev.theta x - x) ^ 2 * (Real.log (Chebyshev.theta x) + 1) /
        (x ^ 2 * (Real.log x) ^ 2) := by
  have h := concavity_error_le_general (by linarith : (1 : ℝ) < x)
    (PaperLib.Chebyshev.one_lt_theta_of_three_le hx)
  rw [min_eq_left hlex, max_eq_right hlex] at h
  convert h using 2
  ring

/-- Uniform boundedness of `mertensThetaTail` on $[2, \infty)$. -/
theorem exists_abs_mertensThetaTail_le :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, 2 ≤ x → |mertensThetaTail x| ≤ M := by
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    (tendsto_mertensThetaTail_atTop.eventually (Metric.ball_mem_nhds 0 zero_lt_one))
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (2 : ℝ)) (b := max 2 R)).exists_bound_of_continuousOn
    (continuousOn_mertensThetaTail.mono fun _ ht ↦ ht.1)
  refine ⟨max (|M₀| + 1) 1, by positivity, fun x hx ↦ ?_⟩
  rcases le_or_gt x (max 2 R) with hle | hgt
  · exact ((Real.norm_eq_abs _).symm.trans_le (hM₀ x ⟨hx, hle⟩)).trans
      ((le_abs_self M₀).trans (by linarith [le_max_left (|M₀| + 1) 1]))
  · have hball := hR x ((le_max_right 2 R).trans hgt.le)
    rw [Real.dist_eq, sub_zero] at hball
    exact hball.le.trans (le_max_right _ _)

end MertensThetaTail

/-! ### Part 2: Mellin and Laplace Transform Identities -/

section MellinLaplace

private lemma hasDerivAt_ofReal_cpow_neg_add {t : ℝ} (ht : 0 < t) (c : ℂ) (s : ℂ) :
    HasDerivAt (fun z : ℂ ↦ (t : ℂ) ^ (-(z + c)))
      (-(Real.log t : ℂ) * (t : ℂ) ^ (-(s + c))) s := by
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hcpow : ∀ z : ℂ, (t : ℂ) ^ (-(z + c)) = Complex.exp ((Real.log t : ℂ) * (-(z + c))) :=
    fun z ↦ by rw [Complex.cpow_def_of_ne_zero ht_ne, Complex.ofReal_log ht.le]
  have hd1 : HasDerivAt (fun z : ℂ ↦ (Real.log t : ℂ) * (-(z + c))) (-(Real.log t : ℂ)) s :=
    (((hasDerivAt_id s).add_const c).neg.const_mul (Real.log t : ℂ)).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun z : ℂ ↦ (t : ℂ) ^ (-(z + c)))
      ((t : ℂ) ^ (-(s + c)) * -(Real.log t : ℂ)) s := by
    simpa only [← hcpow] using hd1.cexp
  exact hd2.congr_deriv (by ring)

private lemma aestronglyMeasurable_ofReal_cpow_Ioi {x₁ : ℝ} (hx₁ : 0 < x₁) (z : ℂ) :
    AEStronglyMeasurable (fun t : ℝ ↦ (t : ℂ) ^ z) (volume.restrict (Set.Ioi x₁)) :=
  ContinuousOn.aestronglyMeasurable
    (fun t (ht : x₁ < t) ↦ (Complex.continuousAt_ofReal_cpow_const t z
      (Or.inr (hx₁.trans ht).ne')).continuousWithinAt) measurableSet_Ioi

/-- Unified integrability and differentiation under the integral sign for real-valued Mellin
transforms $\int_{x_1}^\infty g(t)\,t^{-(s + c)}\,dt$ when $|g(t)|\log t \le B\,t^\alpha$ for
$t > x_1 \ge 2$. -/
private lemma integrable_and_hasDerivAt_mellin_Ioi {x₁ c α B : ℝ} {g : ℝ → ℝ}
    (hx₁ : 2 ≤ x₁) (hB : 0 ≤ B) (hg_meas : Measurable g)
    (hbd : ∀ t : ℝ, x₁ < t → |g t| * Real.log t ≤ B * t ^ α)
    {s₀ : ℂ} (hs₀ : α + 1 - c < s₀.re) :
    IntegrableOn (fun t : ℝ ↦ (g t : ℂ) * (t : ℂ) ^ (-(s₀ + (c : ℂ)))) (Set.Ioi x₁) ∧
    IntegrableOn
      (fun t : ℝ ↦ (g t : ℂ) * ((Real.log t : ℂ) * (t : ℂ) ^ (-(s₀ + (c : ℂ))))) (Set.Ioi x₁) ∧
    HasDerivAt
      (fun s : ℂ ↦ ∫ t in Set.Ioi x₁, (g t : ℂ) * (t : ℂ) ^ (-(s + (c : ℂ))))
      (∫ t in Set.Ioi x₁, (g t : ℂ) * (-(Real.log t : ℂ) * (t : ℂ) ^ (-(s₀ + (c : ℂ))))) s₀ := by
  have hx₁_pos : 0 < x₁ := by linarith
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  set μ : Measure ℝ := volume.restrict (Set.Ioi x₁)
  set δ : ℝ := (s₀.re - (α + 1 - c)) / 3
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  set V : Set ℂ := {s : ℂ | α + 1 - c + 2 * δ < s.re}
  have hV_open : IsOpen V := isOpen_lt continuous_const Complex.continuous_re
  have hs₀_V : s₀ ∈ V := by change α + 1 - c + 2 * δ < s₀.re; dsimp only [δ]; linarith
  have hmeas_g : AEStronglyMeasurable (fun t : ℝ ↦ (g t : ℂ)) μ :=
    (Complex.continuous_ofReal.measurable.comp hg_meas).aestronglyMeasurable
  have hmeas_log : AEStronglyMeasurable (fun t : ℝ ↦ (Real.log t : ℂ)) μ :=
    (Complex.continuous_ofReal.measurable.comp Real.measurable_log).aestronglyMeasurable
  have hre : ∀ s : ℂ, (-(s + (c : ℂ))).re = -s.re - c := fun s ↦ by simp; ring
  have hint_g : Integrable (fun t : ℝ ↦ (g t : ℂ) * (t : ℂ) ^ (-(s₀ + (c : ℂ)))) μ := by
    refine ((integrableOn_Ioi_rpow_of_lt (by linarith : α - s₀.re - c < -1) hx₁_pos).const_mul
      (2 * B)).mono' (hmeas_g.mul (aestronglyMeasurable_ofReal_cpow_Ioi hx₁_pos _)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : x₁ < t)
    have ht2 : 2 ≤ t := hx₁.trans ht.le
    have ht0 : 0 < t := by linarith
    have hlt : (1 / 2 : ℝ) ≤ Real.log t := hlog2.trans (Real.log_le_log two_pos ht2)
    have hg_le : |g t| ≤ 2 * B * t ^ α := by
      have h1 := hbd t ht
      nlinarith [abs_nonneg (g t), Real.rpow_pos_of_pos ht0 α]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos ht0, hre]
    calc |g t| * t ^ (-s₀.re - c)
        ≤ (2 * B * t ^ α) * t ^ (-s₀.re - c) := mul_le_mul_of_nonneg_right hg_le (by positivity)
      _ = 2 * B * (t ^ α * t ^ (-s₀.re - c)) := by ring
      _ = 2 * B * t ^ (α - s₀.re - c) := by rw [← Real.rpow_add ht0]; congr 2; ring
  have hint_log : Integrable
      (fun t : ℝ ↦ (g t : ℂ) * ((Real.log t : ℂ) * (t : ℂ) ^ (-(s₀ + (c : ℂ))))) μ := by
    refine ((integrableOn_Ioi_rpow_of_lt (by linarith : α - s₀.re - c < -1) hx₁_pos).const_mul
      B).mono' (hmeas_g.mul (hmeas_log.mul (aestronglyMeasurable_ofReal_cpow_Ioi hx₁_pos _))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : x₁ < t)
    have ht2 : 2 ≤ t := hx₁.trans ht.le
    have ht0 : 0 < t := by linarith
    have hlt : 0 < Real.log t := Real.log_pos (by linarith)
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlt,
      Complex.norm_cpow_eq_rpow_re_of_pos ht0, hre]
    calc |g t| * (Real.log t * t ^ (-s₀.re - c))
        = (|g t| * Real.log t) * t ^ (-s₀.re - c) := by ring
      _ ≤ (B * t ^ α) * t ^ (-s₀.re - c) := mul_le_mul_of_nonneg_right (hbd t ht) (by positivity)
      _ = B * (t ^ α * t ^ (-s₀.re - c)) := by ring
      _ = B * t ^ (α - s₀.re - c) := by rw [← Real.rpow_add ht0]; congr 2; ring
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun s t ↦ (g t : ℂ) * (t : ℂ) ^ (-(s + (c : ℂ))))
    (F' := fun s t ↦ (g t : ℂ) * (-(Real.log t : ℂ) * (t : ℂ) ^ (-(s + (c : ℂ)))))
    (bound := fun t : ℝ ↦ B * t ^ (-1 - 2 * δ))
    (hV_open.mem_nhds hs₀_V)
    (Eventually.of_forall fun s ↦ hmeas_g.mul (aestronglyMeasurable_ofReal_cpow_Ioi hx₁_pos _))
    hint_g (hmeas_g.mul (hmeas_log.neg.mul (aestronglyMeasurable_ofReal_cpow_Ioi hx₁_pos _)))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : x₁ < t)
        s (hs : α + 1 - c + 2 * δ < s.re)
      have ht2 : 2 ≤ t := hx₁.trans ht.le
      have ht0 : 0 < t := by linarith
      have hlt : 0 < Real.log t := Real.log_pos (by linarith)
      simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlt,
        Complex.norm_cpow_eq_rpow_re_of_pos ht0, hre]
      have hrp : t ^ (-s.re - c) ≤ t ^ (-(α + 1 + 2 * δ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      calc |g t| * (Real.log t * t ^ (-s.re - c))
          = (|g t| * Real.log t) * t ^ (-s.re - c) := by ring
        _ ≤ (B * t ^ α) * t ^ (-(α + 1 + 2 * δ)) :=
            mul_le_mul (hbd t ht) hrp (by positivity) (by positivity)
        _ = B * (t ^ α * t ^ (-(α + 1 + 2 * δ))) := by ring
        _ = B * t ^ (-1 - 2 * δ) := by rw [← Real.rpow_add ht0]; congr 2; ring)
    ((integrableOn_Ioi_rpow_of_lt (by linarith) hx₁_pos).const_mul B)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : x₁ < t) s _
      exact (hasDerivAt_ofReal_cpow_neg_add (hx₁_pos.trans ht) (c : ℂ) s).const_mul _)
  exact ⟨hint_g, hint_log, hres.2⟩

/-- Mellin transform kernel $K(x_1, s) = \int_{x_1}^\infty (\theta(t) - t)\,
\frac{\log t + 1}{(\log t)^2}\,t^{-(2 + s)}\,dt$ of `mertensThetaTail`. -/
noncomputable def tailMellinK (x₁ : ℝ) (s : ℂ) : ℂ :=
  ∫ t in Set.Ioi x₁,
    ((Chebyshev.theta t - t : ℝ) : ℂ) *
      (((Real.log t + 1) / (Real.log t) ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ (-(2 + s))

/-- Defining equation for `PaperLib.EulerProduct.tailMellinK`. -/
theorem tailMellinK_def (x₁ : ℝ) (s : ℂ) :
    tailMellinK x₁ s = ∫ t in Set.Ioi x₁,
      ((Chebyshev.theta t - t : ℝ) : ℂ) *
        (((Real.log t + 1) / (Real.log t) ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ (-(2 + s)) := by
  unfold tailMellinK; rfl

/-- First-derivative Mellin kernel $K_1(x_1, s) = -\int_{x_1}^\infty (\theta(t) - t)\,
\frac{\log t + 1}{\log t}\,t^{-(2 + s)}\,dt$. -/
noncomputable def tailMellinK₁ (x₁ : ℝ) (s : ℂ) : ℂ :=
  ∫ t in Set.Ioi x₁,
    ((Chebyshev.theta t - t : ℝ) : ℂ) *
      (-(((Real.log t + 1) / Real.log t : ℝ) : ℂ)) * (t : ℂ) ^ (-(2 + s))

/-- Defining equation for `PaperLib.EulerProduct.tailMellinK₁`. -/
theorem tailMellinK₁_def (x₁ : ℝ) (s : ℂ) :
    tailMellinK₁ x₁ s = ∫ t in Set.Ioi x₁,
      ((Chebyshev.theta t - t : ℝ) : ℂ) *
        (-(((Real.log t + 1) / Real.log t : ℝ) : ℂ)) * (t : ℂ) ^ (-(2 + s)) := by
  unfold tailMellinK₁; rfl

/-- Mellin transform $A(x_1, w) = \int_{x_1}^\infty (\theta(t) - t)\,t^{-(w + 1)}\,dt$. -/
noncomputable def thetaMellinA (x₁ : ℝ) (w : ℂ) : ℂ :=
  ∫ t in Set.Ioi x₁, ((Chebyshev.theta t - t : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1))

/-- Defining equation for `PaperLib.EulerProduct.thetaMellinA`. -/
theorem thetaMellinA_def (x₁ : ℝ) (w : ℂ) :
    thetaMellinA x₁ w =
      ∫ t in Set.Ioi x₁, ((Chebyshev.theta t - t : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1)) := by
  unfold thetaMellinA; rfl

/-- Compact-interval Mellin error $I_1(x_1, w) = \int_1^{x_1} (\psi(t) - t)\,t^{-(w + 1)}\,dt$. -/
noncomputable def psiCompactMellin (x₁ : ℝ) (w : ℂ) : ℂ :=
  ∫ t in Set.Ioc (1 : ℝ) x₁, ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1))

/-- Defining equation for `PaperLib.EulerProduct.psiCompactMellin`. -/
theorem psiCompactMellin_def (x₁ : ℝ) (w : ℂ) :
    psiCompactMellin x₁ w =
      ∫ t in Set.Ioc (1 : ℝ) x₁, ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1)) := by
  unfold psiCompactMellin; rfl

/-- For $x_1 \le 1$, the compact Mellin error `psiCompactMellin x₁ w` vanishes. -/
@[simp]
theorem psiCompactMellin_of_le_one {x₁ : ℝ} (hx₁ : x₁ ≤ 1) (w : ℂ) :
    psiCompactMellin x₁ w = 0 := by
  rw [psiCompactMellin_def, Set.Ioc_eq_empty_of_le hx₁, MeasureTheory.setIntegral_empty]

/-- Prime-power Mellin tail
$I_2(x_1, w) = \int_{x_1}^\infty (\psi(t) - \theta(t))\,t^{-(w + 1)}\,dt$. -/
noncomputable def psiSubThetaMellin (x₁ : ℝ) (w : ℂ) : ℂ :=
  ∫ t in Set.Ioi x₁, ((Chebyshev.psi t - Chebyshev.theta t : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1))

/-- Defining equation for `PaperLib.EulerProduct.psiSubThetaMellin`. -/
theorem psiSubThetaMellin_def (x₁ : ℝ) (w : ℂ) :
    psiSubThetaMellin x₁ w =
      ∫ t in Set.Ioi x₁,
        ((Chebyshev.psi t - Chebyshev.theta t : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1)) := by
  unfold psiSubThetaMellin; rfl

/-- Meromorphic continuation $M(x_1, w)$ of `thetaMellinA x₁ w` to $\{w : \mathrm{Re}(w) > 1/2\}$:
$$M(x_1, w) = \frac{1}{w}\Bigl(-\frac{\zeta_1'(w)}{\zeta_1(w)} - 1\Bigr) - I_1(x_1, w) -
  I_2(x_1, w).$$ -/
noncomputable def thetaMellinM (x₁ : ℝ) (w : ℂ) : ℂ :=
  (1 / w) * (-deriv riemannZeta₁ w / riemannZeta₁ w - 1) -
    psiCompactMellin x₁ w - psiSubThetaMellin x₁ w

/-- Defining equation for `PaperLib.EulerProduct.thetaMellinM`. -/
theorem thetaMellinM_def (x₁ : ℝ) (w : ℂ) :
    thetaMellinM x₁ w =
      (1 / w) * (-deriv riemannZeta₁ w / riemannZeta₁ w - 1) -
        psiCompactMellin x₁ w - psiSubThetaMellin x₁ w := by
  unfold thetaMellinM; rfl

private lemma hasDerivAt_thetaMellinA_aux {x₁ : ℝ} (hx₁ : 2 ≤ x₁) {w : ℂ} (hw : 1 < w.re) :
    IntegrableOn (fun t : ℝ ↦ ((Chebyshev.theta t - t : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1)))
      (Set.Ioi x₁) ∧
    IntegrableOn (fun t : ℝ ↦ ((Chebyshev.theta t - t : ℝ) : ℂ) *
      ((Real.log t : ℂ) * (t : ℂ) ^ (-(w + 1)))) (Set.Ioi x₁) ∧
    HasDerivAt (thetaMellinA x₁)
      (∫ t in Set.Ioi x₁, ((Chebyshev.theta t - t : ℝ) : ℂ) *
        (-(Real.log t : ℂ) * (t : ℂ) ^ (-(w + 1)))) w := by
  obtain ⟨C, hC_pos, hC⟩ := Chebyshev.exists_abs_theta_sub_self_le 1
  have h := integrable_and_hasDerivAt_mellin_Ioi (c := 1) (α := 1) (B := C)
    (g := fun t ↦ Chebyshev.theta t - t) hx₁ hC_pos.le
    (Chebyshev.theta_mono.measurable.sub measurable_id)
    (fun t ht ↦ by
      have ht2 : 2 ≤ t := hx₁.trans ht.le
      have hlt : 0 < Real.log t := Real.log_pos (by linarith)
      have hth := hC t ht2; rw [pow_one] at hth
      rw [Real.rpow_one]
      exact (le_div_iff₀ hlt).mp hth)
    (by linarith)
  have hfn : (fun s : ℂ ↦ ∫ t in Set.Ioi x₁,
      ((Chebyshev.theta t - t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + ((1 : ℝ) : ℂ)))) =
      thetaMellinA x₁ := by funext s; rw [thetaMellinA_def]; simp
  refine ⟨by simpa only [Complex.ofReal_one] using h.1,
    by simpa only [Complex.ofReal_one] using h.2.1, ?_⟩
  simpa only [Complex.ofReal_one] using hfn ▸ h.2.2

/-- For $x_1 \ge 2$ and $\mathrm{Re}(w) > 1$, `thetaMellinA x₁` is holomorphic at $w$. -/
theorem differentiableAt_thetaMellinA {x₁ : ℝ} (hx₁ : 2 ≤ x₁) {w : ℂ} (hw : 1 < w.re) :
    DifferentiableAt ℂ (thetaMellinA x₁) w :=
  (hasDerivAt_thetaMellinA_aux hx₁ hw).2.2.differentiableAt

/-- For $x_1 \ge 2$ and $\mathrm{Re}(s) > 0$, `tailMellinK x₁` has complex derivative
`tailMellinK₁ x₁ s` at $s$. -/
theorem hasDerivAt_tailMellinK {x₁ : ℝ} (hx₁ : 2 ≤ x₁) {s : ℂ} (hs : 0 < s.re) :
    HasDerivAt (tailMellinK x₁) (tailMellinK₁ x₁ s) s := by
  obtain ⟨C, hC_pos, hC⟩ := Chebyshev.exists_abs_theta_sub_self_le 1
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  set g : ℝ → ℝ := fun t ↦ (Chebyshev.theta t - t) * ((Real.log t + 1) / (Real.log t) ^ 2)
  have hg_meas : Measurable g :=
    (Chebyshev.theta_mono.measurable.sub measurable_id).mul
      ((Real.measurable_log.add measurable_const).div (Real.measurable_log.pow_const 2))
  have h := (integrable_and_hasDerivAt_mellin_Ioi (c := 2) (α := 1) (B := 6 * C) (g := g)
    hx₁ (by positivity) hg_meas (fun t ht ↦ by
      have ht2 : 2 ≤ t := hx₁.trans ht.le
      have hlt_ge : (1 / 2 : ℝ) ≤ Real.log t := hlog2.trans (Real.log_le_log two_pos ht2)
      have hlt : 0 < Real.log t := by linarith
      have hth := hC t ht2; rw [pow_one] at hth
      have hwnn : 0 ≤ (Real.log t + 1) / (Real.log t) ^ 2 := by positivity
      rw [abs_mul, abs_of_nonneg hwnn, Real.rpow_one]
      have hnum : (Real.log t + 1) / Real.log t ≤ 6 * Real.log t := by
        rw [div_le_iff₀ hlt]; nlinarith
      calc |Chebyshev.theta t - t| * ((Real.log t + 1) / (Real.log t) ^ 2) * Real.log t
          = |Chebyshev.theta t - t| * ((Real.log t + 1) / Real.log t) := by
              field_simp [hlt.ne']
        _ ≤ (C * t / Real.log t) * (6 * Real.log t) :=
            mul_le_mul hth hnum (by positivity) (by positivity)
        _ = 6 * C * t := by field_simp [hlt.ne'])
    (s₀ := s) (by linarith)).2.2
  have hfn_eq : (fun z : ℂ ↦ ∫ t in Set.Ioi x₁, (g t : ℂ) * (t : ℂ) ^ (-(z + ((2 : ℝ) : ℂ)))) =
      tailMellinK x₁ := by
    funext z; rw [tailMellinK_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [g, Complex.ofReal_mul, Complex.ofReal_ofNat, add_comm z 2]
  have hd_eq : (∫ t in Set.Ioi x₁, (g t : ℂ) * (-(Real.log t : ℂ) *
        (t : ℂ) ^ (-(s + ((2 : ℝ) : ℂ))))) = tailMellinK₁ x₁ s := by
    rw [tailMellinK₁_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : x₁ < t) ↦ ?_
    have hltC : (Real.log t : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.log_pos (by linarith)).ne'
    simp only [g, Complex.ofReal_ofNat, add_comm s 2]
    push_cast; field_simp [hltC]
  rw [hfn_eq, hd_eq] at h; exact h

/-- For $x_1 \ge 2$ and $\mathrm{Re}(s) > 0$, `tailMellinK₁ x₁` satisfies
$K_1'(x_1, s) = -A'(x_1, 1 + s) + A(x_1, 1 + s)$. -/
theorem hasDerivAt_tailMellinK₁ {x₁ : ℝ} (hx₁ : 2 ≤ x₁) {s : ℂ} (hs : 0 < s.re) :
    HasDerivAt (tailMellinK₁ x₁)
      (-deriv (thetaMellinA x₁) (1 + s) + thetaMellinA x₁ (1 + s)) s := by
  obtain ⟨C, hC_pos, hC⟩ := Chebyshev.exists_abs_theta_sub_self_le 1
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  set g : ℝ → ℝ := fun t ↦ (Chebyshev.theta t - t) * (-((Real.log t + 1) / Real.log t))
  have hg_meas : Measurable g :=
    (Chebyshev.theta_mono.measurable.sub measurable_id).mul
      (((Real.measurable_log.add measurable_const).div Real.measurable_log).neg)
  have h := (integrable_and_hasDerivAt_mellin_Ioi (c := 2) (α := 1) (B := 3 * C) (g := g)
    hx₁ (by positivity) hg_meas (fun t ht ↦ by
      have ht2 : 2 ≤ t := hx₁.trans ht.le
      have hlt_ge : (1 / 2 : ℝ) ≤ Real.log t := hlog2.trans (Real.log_le_log two_pos ht2)
      have hlt : 0 < Real.log t := by linarith
      have hth := hC t ht2; rw [pow_one] at hth
      rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (Real.log t + 1) / Real.log t),
        Real.rpow_one]
      have hnum : Real.log t + 1 ≤ 3 * Real.log t := by linarith
      calc |Chebyshev.theta t - t| * ((Real.log t + 1) / Real.log t) * Real.log t
          = |Chebyshev.theta t - t| * (Real.log t + 1) := by field_simp [hlt.ne']
        _ ≤ (C * t / Real.log t) * (3 * Real.log t) :=
            mul_le_mul hth hnum (by positivity) (by positivity)
        _ = 3 * C * t := by field_simp [hlt.ne'])
    (s₀ := s) (by linarith)).2.2
  have hfn_eq : (fun z : ℂ ↦ ∫ t in Set.Ioi x₁, (g t : ℂ) * (t : ℂ) ^ (-(z + ((2 : ℝ) : ℂ)))) =
      tailMellinK₁ x₁ := by
    funext z; rw [tailMellinK₁_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [g, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat, add_comm z 2]
  obtain ⟨hintA, hintA_log, hdA⟩ :=
    hasDerivAt_thetaMellinA_aux hx₁ (w := 1 + s) (by simp; linarith)
  have hd_eq : (∫ t in Set.Ioi x₁, (g t : ℂ) * (-(Real.log t : ℂ) *
        (t : ℂ) ^ (-(s + ((2 : ℝ) : ℂ))))) =
      -deriv (thetaMellinA x₁) (1 + s) + thetaMellinA x₁ (1 + s) := by
    rw [hdA.deriv, thetaMellinA_def, ← integral_neg]
    have hint1 : IntegrableOn (fun t : ℝ ↦
        -(((Chebyshev.theta t - t : ℝ) : ℂ) *
          (-(Real.log t : ℂ) * (t : ℂ) ^ (-(1 + s + 1))))) (Set.Ioi x₁) :=
      hintA_log.congr_fun (fun t _ ↦ by ring) measurableSet_Ioi
    rw [← MeasureTheory.integral_add hint1 hintA]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : x₁ < t) ↦ ?_
    have hltC : (Real.log t : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.log_pos (by linarith)).ne'
    have hexp : -(s + ((2 : ℝ) : ℂ)) = -(1 + s + 1) := by push_cast; ring
    rw [hexp]; simp only [g]; push_cast; field_simp [hltC]
  rw [hfn_eq, hd_eq] at h; exact h

/-- Dominated convergence at $s = 0^+$: `tailMellinK x₁ s` tends to `mertensThetaTail x₁`. -/
theorem tendsto_tailMellinK_nhdsGT_zero {x₁ : ℝ} (hx₁ : 2 ≤ x₁) :
    Tendsto (fun s : ℝ ↦ tailMellinK x₁ (s : ℂ)) (𝓝[>] 0) (𝓝 (mertensThetaTail x₁ : ℂ)) := by
  have hx₁_pos : 0 < x₁ := by linarith
  set g : ℝ → ℝ :=
    fun t ↦ (Chebyshev.theta t - t) * ((Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2))
  have hint_g : IntegrableOn g (Set.Ioi x₁) := integrableOn_mertensThetaTail hx₁
  have hval : (mertensThetaTail x₁ : ℂ) = ∫ t in Set.Ioi x₁, (g t : ℂ) := by
    rw [mertensThetaTail_def]; exact (integral_ofReal (f := g)).symm
  rw [hval]
  refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ |g t|) ?_ ?_ hint_g.abs ?_
  · refine Filter.Eventually.of_forall fun s ↦ ?_
    have hm1 : Measurable (fun t : ℝ ↦ ((Chebyshev.theta t - t : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        (Chebyshev.theta_mono.measurable.sub measurable_id)
    have hm2 : Measurable (fun t : ℝ ↦ (((Real.log t + 1) / (Real.log t) ^ 2 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        ((Real.measurable_log.add measurable_const).div (Real.measurable_log.pow_const 2))
    exact (hm1.mul hm2).aestronglyMeasurable.mul
      (aestronglyMeasurable_ofReal_cpow_Ioi hx₁_pos _)
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : x₁ < t)
    have ht1 : 1 < t := by linarith
    have ht0 : 0 < t := zero_lt_one.trans ht1
    have hlt : 0 < Real.log t := Real.log_pos ht1
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos ht0, show (-(2 + (s : ℂ))).re = -2 - s by simp; ring]
    have hle : t ^ (-2 - s) ≤ t ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
    have ht2_eq : t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_natCast]
    have hg_abs : |g t| = |Chebyshev.theta t - t| *
        |(Real.log t + 1) / (Real.log t) ^ 2| * (t ^ 2)⁻¹ := by
      simp only [g, abs_mul, abs_div, abs_of_pos (sq_pos_of_pos ht0),
        abs_of_pos (sq_pos_of_pos hlt), abs_of_pos (by linarith : 0 < Real.log t + 1)]
      field_simp [ht0.ne', hlt.ne']
    rw [hg_abs, ← ht2_eq]
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : x₁ < t)
    have ht0 : 0 < t := hx₁_pos.trans ht
    have hlt : 0 < Real.log t := Real.log_pos (by linarith)
    have hcp : Tendsto (fun s : ℝ ↦ (t : ℂ) ^ (-(2 + (s : ℂ)))) (𝓝[>] 0)
        (𝓝 ((t : ℂ) ^ (-(2 : ℂ)))) := by
      have hc : Continuous (fun s : ℝ ↦ (t : ℂ) ^ (-(2 + (s : ℂ)))) := by
        have hrew : (fun s : ℝ ↦ (t : ℂ) ^ (-(2 + (s : ℂ)))) =
            fun s : ℝ ↦ Complex.exp ((Real.log t : ℂ) * (-(2 + (s : ℂ)))) := by
          funext s
          rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht0.ne'),
            Complex.ofReal_log ht0.le]
        rw [hrew]; fun_prop
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hmul := hcp.const_mul
      (((Chebyshev.theta t - t : ℝ) : ℂ) * (((Real.log t + 1) / (Real.log t) ^ 2 : ℝ) : ℂ))
    have hlim_eq : ((Chebyshev.theta t - t : ℝ) : ℂ) *
        (((Real.log t + 1) / (Real.log t) ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ (-(2 : ℂ)) = (g t : ℂ) := by
      have ht2 : (t : ℂ) ^ (-(2 : ℂ)) = (((t ^ 2)⁻¹ : ℝ) : ℂ) := by
        rw [show (-(2 : ℂ)) = -((2 : ℕ) : ℂ) by norm_num, Complex.cpow_neg,
          Complex.cpow_natCast]; push_cast; rfl
      rw [ht2]; simp only [g]; push_cast
      field_simp [Complex.ofReal_ne_zero.mpr ht0.ne', Complex.ofReal_ne_zero.mpr hlt.ne']
    rwa [hlim_eq] at hmul

/-- For $x_1 \ge 2$, `psiCompactMellin x₁` is an entire holomorphic function on $\mathbb{C}$. -/
theorem differentiable_psiCompactMellin {x₁ : ℝ} (hx₁ : 2 ≤ x₁) :
    Differentiable ℂ (psiCompactMellin x₁) := by
  intro w₀
  set μ₁ : Measure ℝ := volume.restrict (Set.Ioc (1 : ℝ) x₁)
  have hmeas_psi : AEStronglyMeasurable (fun t : ℝ ↦ ((Chebyshev.psi t - t : ℝ) : ℂ)) μ₁ :=
    (Complex.continuous_ofReal.measurable.comp
      (Chebyshev.psi_mono.measurable.sub measurable_id)).aestronglyMeasurable
  have hmeas_c : ∀ w : ℂ, AEStronglyMeasurable (fun t : ℝ ↦ (t : ℂ) ^ (-(w + 1))) μ₁ := fun w ↦
    ContinuousOn.aestronglyMeasurable
      (fun t (ht : t ∈ Set.Ioc (1 : ℝ) x₁) ↦ (Complex.continuousAt_ofReal_cpow_const t _
        (Or.inr (zero_lt_one.trans ht.1).ne')).continuousWithinAt) measurableSet_Ioc
  have hmeas_log : AEStronglyMeasurable (fun t : ℝ ↦ (Real.log t : ℂ)) μ₁ :=
    (Complex.continuous_ofReal.measurable.comp Real.measurable_log).aestronglyMeasurable
  set M₀ : ℝ := (Chebyshev.psi x₁ + x₁) * Real.log x₁ * x₁ ^ (|w₀.re| + 2) + 1
  have hre : ∀ w : ℂ, (-(w + 1)).re = -w.re - 1 := fun w ↦ by simp; ring
  have hint_0 : Integrable
      (fun t : ℝ ↦ ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (-(w₀ + 1))) μ₁ := by
    refine (integrableOn_const (C := (Chebyshev.psi x₁ + x₁) * x₁ ^ (|w₀.re| + 1))
      (by simp [Real.volume_Ioc])).mono' (hmeas_psi.mul (hmeas_c w₀)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := zero_lt_one.trans ht.1
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos ht0, hre]
    have hpsi_le : |Chebyshev.psi t - t| ≤ Chebyshev.psi x₁ + x₁ :=
      abs_le.mpr ⟨by linarith [Chebyshev.psi_nonneg t, Chebyshev.psi_nonneg x₁, ht.2],
        by linarith [Chebyshev.psi_mono ht.2, ht.1]⟩
    have hrp : t ^ (-w₀.re - 1) ≤ x₁ ^ (|w₀.re| + 1) :=
      (Real.rpow_le_rpow_of_exponent_le ht.1.le (by linarith [neg_abs_le w₀.re])).trans
        (Real.rpow_le_rpow ht0.le ht.2 (by positivity))
    exact mul_le_mul hpsi_le hrp (by positivity) (by linarith [Chebyshev.psi_nonneg x₁])
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ₁)
    (F := fun w t ↦ ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1)))
    (F' := fun w t ↦ ((Chebyshev.psi t - t : ℝ) : ℂ) *
      (-(Real.log t : ℂ) * (t : ℂ) ^ (-(w + 1))))
    (bound := fun _ : ℝ ↦ M₀)
    (Metric.ball_mem_nhds w₀ zero_lt_one)
    (Eventually.of_forall fun w ↦ hmeas_psi.mul (hmeas_c w))
    hint_0 (hmeas_psi.mul (hmeas_log.neg.mul (hmeas_c w₀)))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht w hw
      have ht0 : 0 < t := zero_lt_one.trans ht.1
      have hw_re : -w.re - 1 ≤ |w₀.re| + 2 := by
        have h1 : |w.re - w₀.re| ≤ ‖w - w₀‖ := Complex.abs_re_le_norm (w - w₀)
        have h2 : ‖w - w₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        linarith [(abs_lt.mp (h1.trans_lt h2)).1, neg_abs_le w₀.re]
      simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.log_nonneg ht.1.le),
        Complex.norm_cpow_eq_rpow_re_of_pos ht0, hre]
      have hpsi_le : |Chebyshev.psi t - t| ≤ Chebyshev.psi x₁ + x₁ :=
        abs_le.mpr ⟨by linarith [Chebyshev.psi_nonneg t, Chebyshev.psi_nonneg x₁, ht.2],
          by linarith [Chebyshev.psi_mono ht.2, ht.1]⟩
      have hlog_le : Real.log t ≤ Real.log x₁ := Real.log_le_log ht0 ht.2
      have hrp : t ^ (-w.re - 1) ≤ x₁ ^ (|w₀.re| + 2) :=
        (Real.rpow_le_rpow_of_exponent_le ht.1.le hw_re).trans
          (Real.rpow_le_rpow ht0.le ht.2 (by positivity))
      calc |Chebyshev.psi t - t| * (Real.log t * t ^ (-w.re - 1))
          ≤ (Chebyshev.psi x₁ + x₁) * (Real.log x₁ * x₁ ^ (|w₀.re| + 2)) :=
            mul_le_mul hpsi_le (mul_le_mul hlog_le hrp (by positivity)
              (Real.log_nonneg (by linarith)))
              (mul_nonneg (Real.log_nonneg ht.1.le) (by positivity))
              (by linarith [Chebyshev.psi_nonneg x₁])
        _ ≤ M₀ := by dsimp only [M₀]; linarith)
    (integrableOn_const (by simp [Real.volume_Ioc]))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht w _
      exact (hasDerivAt_ofReal_cpow_neg_add (zero_lt_one.trans ht.1) 1 w).const_mul _)
    ).2.differentiableAt

/-- For $x_1 \ge 2$, `psiSubThetaMellin x₁` is holomorphic on $\{w : \mathrm{Re}(w) > 1/2\}$. -/
theorem differentiableOn_psiSubThetaMellin {x₁ : ℝ} (hx₁ : 2 ≤ x₁) :
    DifferentiableOn ℂ (psiSubThetaMellin x₁) {w : ℂ | (1 / 2 : ℝ) < w.re} := by
  intro w₀ hw₀
  have hw₀_re : (1 / 2 : ℝ) < w₀.re := hw₀
  set δ : ℝ := (w₀.re - 1 / 2) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have h := (integrable_and_hasDerivAt_mellin_Ioi (c := 1) (α := 1 / 2 + δ) (B := 8 / δ ^ 2)
    (g := fun t ↦ Chebyshev.psi t - Chebyshev.theta t) hx₁ (by positivity)
    (Chebyshev.psi_mono.measurable.sub Chebyshev.theta_mono.measurable)
    (fun t ht ↦ by
      have ht1 : 1 ≤ t := by linarith
      have ht0 : 0 < t := by linarith
      have hlt_nn : 0 ≤ Real.log t := Real.log_nonneg ht1
      have hpt := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log ht1
      have hlog1 : Real.log t ≤ t ^ (δ / 2) / (δ / 2) :=
        Real.log_le_rpow_div ht0.le (half_pos hδ)
      have hlog2 : (Real.log t) ^ 2 ≤ (4 / δ ^ 2) * t ^ δ := by
        have hsq := pow_le_pow_left₀ hlt_nn hlog1 2
        have hr : (t ^ (δ / 2)) ^ 2 = t ^ δ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; congr 1; push_cast; ring
        calc (Real.log t) ^ 2 ≤ (t ^ (δ / 2) / (δ / 2)) ^ 2 := hsq
          _ = (4 / δ ^ 2) * (t ^ (δ / 2)) ^ 2 := by field_simp [hδ.ne']; ring
          _ = (4 / δ ^ 2) * t ^ δ := by rw [hr]
      calc |Chebyshev.psi t - Chebyshev.theta t| * Real.log t
          ≤ (2 * Real.sqrt t * Real.log t) * Real.log t :=
            mul_le_mul_of_nonneg_right hpt hlt_nn
        _ = 2 * t ^ (1 / 2 : ℝ) * (Real.log t) ^ 2 := by rw [Real.sqrt_eq_rpow]; ring
        _ ≤ 2 * t ^ (1 / 2 : ℝ) * ((4 / δ ^ 2) * t ^ δ) :=
            mul_le_mul_of_nonneg_left hlog2 (by positivity)
        _ = (8 / δ ^ 2) * (t ^ (1 / 2 : ℝ) * t ^ δ) := by ring
        _ = (8 / δ ^ 2) * t ^ (1 / 2 + δ) := by rw [← Real.rpow_add ht0])
    (s₀ := w₀) (by dsimp only [δ]; linarith)).2.2
  have hfn : (fun s : ℂ ↦ ∫ t in Set.Ioi x₁,
      ((Chebyshev.psi t - Chebyshev.theta t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + ((1 : ℝ) : ℂ)))) =
      psiSubThetaMellin x₁ := by
    funext s; rw [psiSubThetaMellin_def]; simp
  exact (hfn ▸ h).differentiableAt.differentiableWithinAt

/-- Identity `thetaMellinA x₁ w = thetaMellinM x₁ w` on $\{w : 1 < \mathrm{Re}(w)\}$. -/
theorem thetaMellinA_eq_thetaMellinM {x₁ : ℝ} (hx₁ : 2 ≤ x₁) {w : ℂ} (hw : 1 < w.re) :
    thetaMellinA x₁ w = thetaMellinM x₁ w := by
  have hx₁_gt1 : 1 < x₁ := by linarith
  have hx₁_pos : 0 < x₁ := by linarith
  have hw0 : w ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hw; linarith
  have hw1 : w ≠ 1 := fun h ↦ by simp [h] at hw
  have hre : (-(w + 1)).re = -w.re - 1 := by simp; ring
  have hO : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, Λ k) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound (Real.log 4 + 4) ?_
    filter_upwards with n
    have hsum_eq : ∑ k ∈ Finset.Icc 1 n, Λ k = Chebyshev.psi n := by
      rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast,
        ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le n), ArithmeticFunction.map_zero, zero_add,
        show (1 : ℕ) = 0 + 1 from rfl, Finset.Icc_add_one_left_eq_Ioc]
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg),
      Real.norm_of_nonneg (by positivity), Real.rpow_one, hsum_eq]
    exact Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n)
  have hL_int := LSeries_eq_mul_integral_of_nonneg (fun n ↦ Λ n) zero_le_one hw hO
    (fun _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
  have hpsi_congr : ∫ t in Set.Ioi (1 : ℝ),
        (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (Λ k : ℂ)) * (t : ℂ) ^ (-(w + 1)) =
      ∫ t in Set.Ioi (1 : ℝ), (Chebyshev.psi t : ℂ) * (t : ℂ) ^ (-(w + 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hsum : (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (Λ k : ℂ)) = (Chebyshev.psi t : ℂ) := by
      rw [Chebyshev.psi_eq_sum_Icc, ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le ⌊t⌋₊),
        ArithmeticFunction.map_zero, zero_add, show (1 : ℕ) = 0 + 1 from rfl,
        Finset.Icc_add_one_left_eq_Ioc, Complex.ofReal_sum]
    rw [hsum]
  rw [hpsi_congr] at hL_int
  have hcpow_congr : EqOn (fun t : ℝ ↦ (t : ℂ) * (t : ℂ) ^ (-(w + 1)))
      (fun t : ℝ ↦ (t : ℂ) ^ (-w)) (Set.Ioi (1 : ℝ)) := fun t ht ↦ by
    dsimp only
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne'
    nth_rw 1 [← Complex.cpow_one (t : ℂ)]
    rw [← Complex.cpow_add _ _ ht_ne]; congr 1; ring
  have hint_t : IntegrableOn (fun t : ℝ ↦ (t : ℂ) * (t : ℂ) ^ (-(w + 1))) (Set.Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_cpow_of_lt (a := -w) (by simp; linarith) zero_lt_one).congr_fun
      hcpow_congr.symm measurableSet_Ioi
  have hval_t : ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) * (t : ℂ) ^ (-(w + 1)) = 1 / (w - 1) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hcpow_congr,
      integral_Ioi_cpow_of_lt (a := -w) (by simp; linarith) zero_lt_one]
    have hw1' : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
    have hnw1 : -w + 1 ≠ 0 := fun h ↦ hw1' (by linear_combination -h)
    simp only [Complex.ofReal_one, Complex.one_cpow]
    field_simp [hw1', hnw1]; ring
  have hint_psi_sub_t : IntegrableOn
      (fun t : ℝ ↦ ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1))) (Set.Ioi (1 : ℝ)) := by
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ ↦ ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1)))
        (volume.restrict (Set.Ioi 1)) :=
      ((Complex.continuous_ofReal.measurable.comp
        (Chebyshev.psi_mono.measurable.sub measurable_id)).aestronglyMeasurable).mul
        (aestronglyMeasurable_ofReal_cpow_Ioi zero_lt_one _)
    refine ((integrableOn_Ioi_rpow_of_lt (by linarith : -w.re < -1) zero_lt_one).const_mul
      (Real.log 4 + 5)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    have ht0 : 0 < t := zero_lt_one.trans ht
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos ht0, hre]
    have hbd : |Chebyshev.psi t - t| ≤ (Real.log 4 + 5) * t :=
      abs_le.mpr ⟨by nlinarith [Chebyshev.psi_nonneg t,
          Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4), ht0],
        by linarith [Chebyshev.psi_le_const_mul_self ht0.le]⟩
    calc |Chebyshev.psi t - t| * t ^ (-w.re - 1)
        ≤ ((Real.log 4 + 5) * t) * t ^ (-w.re - 1) :=
          mul_le_mul_of_nonneg_right hbd (by positivity)
      _ = (Real.log 4 + 5) * (t ^ (1 : ℝ) * t ^ (-w.re - 1)) := by rw [Real.rpow_one]; ring
      _ = (Real.log 4 + 5) * t ^ (-w.re) := by rw [← Real.rpow_add ht0]; congr 2; ring
  have hsplit_1 : ∫ t in Set.Ioi (1 : ℝ), (Chebyshev.psi t : ℂ) * (t : ℂ) ^ (-(w + 1)) =
      (∫ t in Set.Ioi (1 : ℝ), ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1))) +
        1 / (w - 1) := by
    rw [← hval_t, ← MeasureTheory.integral_add hint_psi_sub_t hint_t]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by push_cast; ring
  rw [hsplit_1] at hL_int
  have hvon := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hw
  rw [hL_int] at hvon
  have hζ₁_ne : riemannZeta₁ w ≠ 0 := by
    rw [ne_eq, RiemannZeta.riemannZeta₁_eq_zero_iff hw1]
    exact riemannZeta_ne_zero_of_one_le_re hw.le
  have hlogderiv : deriv riemannZeta w / riemannZeta w =
      -(w - 1)⁻¹ + deriv riemannZeta₁ w / riemannZeta₁ w := by
    rw [deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hw1, riemannZeta_eq_inv_sub_mul hw1]
    field_simp [sub_ne_zero.mpr hw1, hζ₁_ne]
  have hfull_eq : ∫ t in Set.Ioi (1 : ℝ), ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1)) =
      (1 / w) * (-deriv riemannZeta₁ w / riemannZeta₁ w - 1) := by
    rw [neg_div, hlogderiv] at hvon
    have hw1' : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
    field_simp [hw0, hw1', hζ₁_ne] at hvon ⊢
    have hfac : (w - 1) * (w * riemannZeta₁ w *
        (∫ t in Set.Ioi (1 : ℝ), ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1))) +
        deriv riemannZeta₁ w + riemannZeta₁ w) = 0 := by linear_combination hvon
    have hzero := (mul_eq_zero.mp hfac).resolve_left hw1'
    linear_combination hzero
  have hIoi_split :
      ∫ t in Set.Ioi (1 : ℝ), ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1)) =
      psiCompactMellin x₁ w +
        ∫ t in Set.Ioi x₁, ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1)) := by
    rw [show Set.Ioi (1 : ℝ) = Set.Ioc 1 x₁ ∪ Set.Ioi x₁ from
        (Set.Ioc_union_Ioi_eq_Ioi hx₁_gt1.le).symm,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_psi_sub_t.mono_set Set.Ioc_subset_Ioi_self)
        (hint_psi_sub_t.mono_set (Set.Ioi_subset_Ioi hx₁_gt1.le))]
    rfl
  have hint_pt_tail : IntegrableOn
      (fun t : ℝ ↦ ((Chebyshev.psi t - Chebyshev.theta t : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1)))
      (Set.Ioi x₁) := by
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ ↦ ((Chebyshev.psi t - Chebyshev.theta t : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1)))
        (volume.restrict (Set.Ioi x₁)) :=
      (Complex.continuous_ofReal.measurable.comp
        (Chebyshev.psi_mono.measurable.sub
          Chebyshev.theta_mono.measurable)).aestronglyMeasurable.mul
        (aestronglyMeasurable_ofReal_cpow_Ioi hx₁_pos _)
    refine ((integrableOn_Ioi_rpow_of_lt (by linarith : -w.re < -1) hx₁_pos).const_mul
      4).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : x₁ < t)
    have ht1 : 1 ≤ t := by linarith
    have ht0 : 0 < t := by linarith
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos ht0, hre]
    have hpt := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log ht1
    have hlog : Real.log t ≤ 2 * Real.sqrt t := by
      have := Real.log_le_rpow_div ht0.le (show (0 : ℝ) < 1 / 2 by norm_num)
      rw [← Real.sqrt_eq_rpow] at this; linarith
    have hle : 2 * Real.sqrt t * Real.log t ≤ 4 * t := by
      calc 2 * Real.sqrt t * Real.log t ≤ 2 * Real.sqrt t * (2 * Real.sqrt t) :=
            mul_le_mul_of_nonneg_left hlog (by positivity)
        _ = 4 * (Real.sqrt t * Real.sqrt t) := by ring
        _ = 4 * t := by rw [Real.mul_self_sqrt ht0.le]
    calc |Chebyshev.psi t - Chebyshev.theta t| * t ^ (-w.re - 1)
        ≤ (4 * t) * t ^ (-w.re - 1) := mul_le_mul_of_nonneg_right (hpt.trans hle) (by positivity)
      _ = 4 * (t ^ (1 : ℝ) * t ^ (-w.re - 1)) := by rw [Real.rpow_one]; ring
      _ = 4 * t ^ (-w.re) := by rw [← Real.rpow_add ht0]; congr 2; ring
  have hsub_tail : thetaMellinA x₁ w =
      (∫ t in Set.Ioi x₁, ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1))) -
        psiSubThetaMellin x₁ w := by
    rw [thetaMellinA, psiSubThetaMellin,
      ← MeasureTheory.integral_sub (hint_psi_sub_t.mono_set (Set.Ioi_subset_Ioi hx₁_gt1.le))
        hint_pt_tail]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by push_cast; ring
  rw [thetaMellinM, hsub_tail]
  linear_combination hfull_eq - hIoi_split

end MellinLaplace

/-! ### Part 3: Analytic Continuation of the Removable-Singularity Quotient -/

section AnalyticContinuation

private lemma hasDerivAt_wedge_rect {a b r : ℝ} {z₀ z : ℂ} {f : ℂ → ℂ}
    (hz₀ : z₀ ∈ {w : ℂ | a < w.re ∧ w.re < b ∧ |w.im| < r})
    (hz : z ∈ {w : ℂ | a < w.re ∧ w.re < b ∧ |w.im| < r})
    (hf : DifferentiableOn ℂ f {w : ℂ | a < w.re ∧ w.re < b ∧ |w.im| < r}) :
    HasDerivAt (fun w : ℂ ↦ Complex.wedgeIntegral z₀ w f) (f z) z := by
  set R : Set ℂ := {w : ℂ | a < w.re ∧ w.re < b ∧ |w.im| < r}
  have hR_open : IsOpen R :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const))
  have hIm_conv : Convex ℝ {w : ℂ | |w.im| < r} := by
    have : {w : ℂ | |w.im| < r} = {w : ℂ | -r < w.im} ∩ {w : ℂ | w.im < r} := by
      ext w; simp [abs_lt]
    rw [this]
    exact (convex_halfSpace_im_gt (-r)).inter (convex_halfSpace_im_lt r)
  have hR_conv : Convex ℝ R :=
    (convex_halfSpace_re_gt a).inter ((convex_halfSpace_re_lt b).inter hIm_conv)
  have hpt : ∀ x y : ℝ, a < x → x < b → |y| < r → (x : ℂ) + (y : ℂ) * Complex.I ∈ R :=
    fun x y hxa hxb hy ↦ ⟨by simpa using hxa, by simpa using hxb, by simpa using hy⟩
  have hhor : ∀ x₁ x₂ y : ℝ, a < x₁ → x₁ < b → a < x₂ → x₂ < b → |y| < r →
      IntervalIntegrable (fun x : ℝ ↦ f ((x : ℂ) + (y : ℂ) * Complex.I)) volume x₁ x₂ :=
    fun x₁ x₂ y h1a h1b h2a h2b hy ↦
      ContinuousOn.intervalIntegrable (hf.continuousOn.comp
        ((Complex.continuous_ofReal.add continuous_const).continuousOn)
        fun x (hx : x ∈ Set.uIcc x₁ x₂) ↦ hpt x y (lt_of_lt_of_le (lt_min h1a h2a) hx.1)
          (lt_of_le_of_lt hx.2 (max_lt h1b h2b)) hy)
  have hver : ∀ x y₁ y₂ : ℝ, a < x → x < b → |y₁| < r → |y₂| < r →
      IntervalIntegrable (fun y : ℝ ↦ f ((x : ℂ) + (y : ℂ) * Complex.I)) volume y₁ y₂ :=
    fun x y₁ y₂ hxa hxb h1 h2 ↦
      ContinuousOn.intervalIntegrable (hf.continuousOn.comp
        ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn)
        fun y (hy : y ∈ Set.uIcc y₁ y₂) ↦ hpt x y hxa hxb (abs_lt.mpr
          ⟨lt_of_lt_of_le (lt_min (abs_lt.mp h1).1 (abs_lt.mp h2).1) hy.1,
           lt_of_le_of_lt hy.2 (max_lt (abs_lt.mp h1).2 (abs_lt.mp h2).2)⟩))
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hR_open z hz
  have hadd : ∀ w ∈ Metric.ball z δ,
      Complex.wedgeIntegral z₀ w f =
        Complex.wedgeIntegral z₀ z f + Complex.wedgeIntegral z w f := by
    intro w hw
    have hwR : w ∈ R := hball hw
    have hI₁ : (∫ x in z₀.re..w.re, f (x + z₀.im * Complex.I)) =
        (∫ x in z₀.re..z.re, f (x + z₀.im * Complex.I)) +
          ∫ x in z.re..w.re, f (x + z₀.im * Complex.I) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hhor _ _ _ hz₀.1 hz₀.2.1 hz.1 hz.2.1 hz₀.2.2)
        (hhor _ _ _ hz.1 hz.2.1 hwR.1 hwR.2.1 hz₀.2.2)).symm
    have hI₂ : (∫ y in z₀.im..w.im, f (w.re + y * Complex.I)) =
        (∫ y in z₀.im..z.im, f (w.re + y * Complex.I)) +
          ∫ y in z.im..w.im, f (w.re + y * Complex.I) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hver _ _ _ hwR.1 hwR.2.1 hz₀.2.2 hz.2.2)
        (hver _ _ _ hwR.1 hwR.2.1 hz.2.2 hwR.2.2)).symm
    have hrect : Complex.Rectangle (z.re + z₀.im * Complex.I) (w.re + z.im * Complex.I) ⊆ R :=
      Complex.Convex.rectangle_subset hR_conv (hpt _ _ hz.1 hz.2.1 hz₀.2.2)
        (hpt _ _ hwR.1 hwR.2.1 hz.2.2)
        (by simpa using hpt _ _ hz.1 hz.2.1 hz.2.2) (by simpa using hpt _ _ hwR.1 hwR.2.1 hz₀.2.2)
    have hcons := hf.isConservativeOn (z.re + z₀.im * Complex.I) (w.re + z.im * Complex.I) hrect
    rw [← add_eq_zero_iff_eq_neg, Complex.wedgeIntegral_add_wedgeIntegral_eq] at hcons
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add] at hcons
    simp only [Complex.wedgeIntegral, hI₁, hI₂, smul_add]
    linear_combination hcons
  have hloc := ((hf.mono hball).isConservativeOn.hasDerivAt_wedgeIntegral
    (hf.mono hball).continuousOn (Metric.mem_ball_self hδ_pos)).const_add
    (Complex.wedgeIntegral z₀ z f)
  exact hloc.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds z hδ_pos) hadd)

private lemma eqOn_of_deriv_eqOn_convex {U : Set ℂ} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hg : DifferentiableOn ℂ g U) (hderiv : Set.EqOn (deriv f) (deriv g) U)
    (heq : f z₀ = g z₀) : Set.EqOn f g U := by
  intro z hz
  have hdiff : DifferentiableOn ℂ (fun w ↦ f w - g w) U := hf.sub hg
  have hfderiv_zero : ∀ w ∈ U, fderivWithin ℂ (fun u ↦ f u - g u) U w = 0 := by
    intro w hw
    rw [fderivWithin_of_isOpen hU_open hw]
    have h1 := (hf.differentiableAt (hU_open.mem_nhds hw)).hasDerivAt
    have h2 := (hg.differentiableAt (hU_open.mem_nhds hw)).hasDerivAt
    have hd : HasDerivAt (fun u ↦ f u - g u) 0 w := by simpa [hderiv hw] using h1.fun_sub h2
    simpa using hd.hasFDerivAt.fderiv
  have hconst := hU_conv.is_const_of_fderivWithin_eq_zero hdiff hfderiv_zero hz₀ hz
  exact sub_eq_zero.mp (by rw [← hconst, heq, sub_self])

private lemma exists_open_rect_of_real_Icc {U : Set ℂ} (hU : IsOpen U) {a b : ℝ}
    (hseg : ∀ t ∈ Set.Icc a b, (t : ℂ) ∈ U) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ b → |z.im| < r → z ∈ U := by
  have hcomp : IsCompact (Complex.ofReal '' Set.Icc a b) :=
    isCompact_Icc.image Complex.continuous_ofReal
  have hsub : Complex.ofReal '' Set.Icc a b ⊆ U := by rintro _ ⟨t, ht, rfl⟩; exact hseg t ht
  obtain ⟨r, hr_pos, hthick⟩ := hcomp.exists_cthickening_subset_open hU hsub
  refine ⟨r, hr_pos, fun z hza hzb hzim ↦ hthick (Metric.thickening_subset_cthickening r _ ?_)⟩
  rw [Metric.mem_thickening_iff]
  refine ⟨(z.re : ℂ), ⟨z.re, ⟨hza, hzb⟩, rfl⟩, ?_⟩
  rw [Complex.dist_eq_re_im]; simp [Real.sqrt_sq_eq_abs, hzim]

private lemma riemannZeta₁_ofReal_ne_zero {σ : ℝ} (hσ : 0 < σ) : riemannZeta₁ (σ : ℂ) ≠ 0 := by
  by_cases h1 : σ = 1
  · subst h1; simp [riemannZeta₁_one]
  · have hne : (σ : ℂ) ≠ 1 := by exact_mod_cast h1
    rw [ne_eq, RiemannZeta.riemannZeta₁_eq_zero_iff hne]
    rcases lt_or_gt_of_ne h1 with hlt | hgt
    · exact riemannZeta_ne_zero_of_real_mem_Ioo hσ hlt
    · exact riemannZeta_ne_zero_of_one_le_re (by simpa using hgt.le)

/-- Analytic continuation of the removable-singularity quotient
$s \mapsto (H(x_1) - x_1^s K(x_1, s)) / s$ across $s = 0$: for every $x_1 \ge 2$ and every
$\sigma_1 \in (-1/2, 0)$, there exists $r > 0$ and a function holomorphic on the open rectangle
$\{s \in \mathbb{C} : \sigma_1 < \mathrm{Re}(s) < 3,\, |\mathrm{Im}(s)| < r\}$ that agrees with
$(H(x_1) - x_1^s K(x_1, s)) / s$ whenever $0 < \mathrm{Re}(s) < 3$ and $|\mathrm{Im}(s)| < r$. -/
theorem exists_analytic_quotient_tailMellinK {x₁ σ₁ : ℝ} (hx₁ : 2 ≤ x₁)
    (hσ₁_gt : -(1 / 2 : ℝ) < σ₁) (hσ₁_lt : σ₁ < 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ Q : ℂ → ℂ,
      DifferentiableOn ℂ Q {s : ℂ | σ₁ < s.re ∧ s.re < 3 ∧ |s.im| < r} ∧
      ∀ s : ℂ, 0 < s.re → s.re < 3 → |s.im| < r →
        Q s = ((mertensThetaTail x₁ : ℂ) - (x₁ : ℂ) ^ s * tailMellinK x₁ s) / s := by
  have hx₁_pos : 0 < x₁ := by linarith
  have hI₁_diff := differentiable_psiCompactMellin hx₁
  have hI₂_diff := differentiableOn_psiSubThetaMellin hx₁
  set U_M : Set ℂ := {z : ℂ | (1 / 2 : ℝ) < (1 + z).re ∧ riemannZeta₁ (1 + z) ≠ 0}
  have hUM_open : IsOpen U_M :=
    (isOpen_lt continuous_const (Complex.continuous_re.comp
      (continuous_const.add continuous_id))).inter (isOpen_ne_fun
      (differentiable_riemannZeta₁.continuous.comp (continuous_const.add continuous_id))
      continuous_const)
  have hM_diff_UM : DifferentiableOn ℂ (fun z : ℂ ↦ thetaMellinM x₁ (1 + z)) U_M := by
    intro z hz
    have hre : (1 / 2 : ℝ) < (1 + z).re := hz.1
    have h1z_ne : 1 + z ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hre; linarith
    have hlogd : DifferentiableAt ℂ (fun w : ℂ ↦ -deriv riemannZeta₁ w / riemannZeta₁ w - 1)
        (1 + z) :=
      ((differentiable_riemannZeta₁.deriv.differentiableAt.fun_neg.fun_div
        differentiable_riemannZeta₁.differentiableAt hz.2).sub_const 1)
    have hterm1 : DifferentiableAt ℂ
        (fun w : ℂ ↦ (1 / w) * (-deriv riemannZeta₁ w / riemannZeta₁ w - 1)) (1 + z) :=
      ((differentiableAt_const (1 : ℂ)).fun_div differentiableAt_id h1z_ne).fun_mul hlogd
    have hterm3 : DifferentiableAt ℂ (psiSubThetaMellin x₁) (1 + z) :=
      hI₂_diff.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hre)
    have hM_at : DifferentiableAt ℂ (thetaMellinM x₁) (1 + z) := by
      have heq : thetaMellinM x₁ = fun w ↦
          (1 / w) * (-deriv riemannZeta₁ w / riemannZeta₁ w - 1) -
            psiCompactMellin x₁ w - psiSubThetaMellin x₁ w := funext (thetaMellinM_def x₁)
      rw [heq]; exact (hterm1.fun_sub (hI₁_diff (1 + z))).fun_sub hterm3
    exact (hM_at.comp z ((differentiableAt_const (1 : ℂ)).fun_add
      differentiableAt_id)).differentiableWithinAt
  obtain ⟨r, hr_pos, hrect_sub⟩ := exists_open_rect_of_real_Icc hUM_open (a := σ₁) (b := 3)
    fun t ht ↦ ⟨by simp; linarith [ht.1], by
      rw [show (1 : ℂ) + (t : ℂ) = ((1 + t : ℝ) : ℂ) by push_cast; rfl]
      exact riemannZeta₁_ofReal_ne_zero (by linarith [ht.1])⟩
  set R : Set ℂ := {z : ℂ | σ₁ < z.re ∧ z.re < 3 ∧ |z.im| < r}
  have hR_open : IsOpen R :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const))
  have hR_conv : Convex ℝ R := by
    have hIm : Convex ℝ {z : ℂ | |z.im| < r} := by
      rw [show {z : ℂ | |z.im| < r} = {z : ℂ | -r < z.im} ∩ {z : ℂ | z.im < r} by
        ext z; simp [abs_lt]]
      exact (convex_halfSpace_im_gt (-r)).inter (convex_halfSpace_im_lt r)
    exact (convex_halfSpace_re_gt σ₁).inter ((convex_halfSpace_re_lt 3).inter hIm)
  have h2_R : (2 : ℂ) ∈ R := ⟨by simp; linarith, by norm_num, by simp [hr_pos]⟩
  have h0_R : (0 : ℂ) ∈ R := ⟨by simp; linarith, by norm_num, by simp [hr_pos]⟩
  have hM_diff_R : DifferentiableOn ℂ (fun z : ℂ ↦ thetaMellinM x₁ (1 + z)) R :=
    hM_diff_UM.mono fun z hz ↦ hrect_sub z hz.1.le hz.2.1.le hz.2.2
  set G₁ : ℂ → ℂ := fun z ↦ tailMellinK₁ x₁ 2 + thetaMellinM x₁ 3 - thetaMellinM x₁ (1 + z) +
    Complex.wedgeIntegral 2 z (fun u ↦ thetaMellinM x₁ (1 + u))
  have hG₁_deriv : ∀ z ∈ R, HasDerivAt G₁
      (-deriv (fun u : ℂ ↦ thetaMellinM x₁ (1 + u)) z + thetaMellinM x₁ (1 + z)) z :=
    fun z hz ↦ by
      have hP₁ := hasDerivAt_wedge_rect h2_R hz hM_diff_R
      have hM' := (hM_diff_R.differentiableAt (hR_open.mem_nhds hz)).hasDerivAt
      exact (((hasDerivAt_const z (tailMellinK₁ x₁ 2 + thetaMellinM x₁ 3)).fun_sub hM').fun_add
        hP₁).congr_deriv (by ring)
  have hG₁_diff : DifferentiableOn ℂ G₁ R :=
    fun z hz ↦ (hG₁_deriv z hz).differentiableAt.differentiableWithinAt
  set R_pos : Set ℂ := R ∩ {z : ℂ | 0 < z.re}
  have hRp_open : IsOpen R_pos := hR_open.inter (isOpen_lt continuous_const Complex.continuous_re)
  have hRp_conv : Convex ℝ R_pos := hR_conv.inter (convex_halfSpace_re_gt 0)
  have h2_Rp : (2 : ℂ) ∈ R_pos := ⟨h2_R, by norm_num⟩
  have hG₁_eq_K₁ : Set.EqOn G₁ (tailMellinK₁ x₁) R_pos := by
    refine eqOn_of_deriv_eqOn_convex hRp_open hRp_conv h2_Rp (hG₁_diff.mono Set.inter_subset_left)
      (fun z hz ↦ (hasDerivAt_tailMellinK₁ hx₁ hz.2).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ ?_) (by simp [G₁, Complex.wedgeIntegral, show (1 : ℂ) + 2 = 3 by norm_num])
    rw [(hG₁_deriv z hz.1).deriv, (hasDerivAt_tailMellinK₁ hx₁ hz.2).deriv]
    have hAM_ev : (fun u : ℂ ↦ thetaMellinM x₁ (1 + u)) =ᶠ[𝓝 z]
        fun u : ℂ ↦ thetaMellinA x₁ (1 + u) :=
      Filter.eventuallyEq_of_mem
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz.2)
        fun u hu ↦ (thetaMellinA_eq_thetaMellinM hx₁ (by simp; linarith [hu.out])).symm
    have hd_eq : deriv (fun u : ℂ ↦ thetaMellinM x₁ (1 + u)) z =
        deriv (thetaMellinA x₁) (1 + z) := by
      rw [hAM_ev.deriv_eq]
      have hcomp := (differentiableAt_thetaMellinA hx₁
        (by simp; linarith [hz.2.out])).hasDerivAt.comp z ((hasDerivAt_id z).const_add (1 : ℂ))
      simpa [Function.comp_def] using hcomp.deriv
    rw [hd_eq, thetaMellinA_eq_thetaMellinM hx₁ (by simp; linarith [hz.2.out])]
  set G₀ : ℂ → ℂ := fun z ↦ tailMellinK x₁ 2 + Complex.wedgeIntegral 2 z G₁
  have hG₀_deriv : ∀ z ∈ R, HasDerivAt G₀ (G₁ z) z := fun z hz ↦
    ((hasDerivAt_const z (tailMellinK x₁ 2)).fun_add
      (hasDerivAt_wedge_rect h2_R hz hG₁_diff)).congr_deriv (zero_add _)
  have hG₀_diff : DifferentiableOn ℂ G₀ R :=
    fun z hz ↦ (hG₀_deriv z hz).differentiableAt.differentiableWithinAt
  have hG₀_eq_K : Set.EqOn G₀ (tailMellinK x₁) R_pos :=
    eqOn_of_deriv_eqOn_convex hRp_open hRp_conv h2_Rp (hG₀_diff.mono Set.inter_subset_left)
      (fun z hz ↦ (hasDerivAt_tailMellinK hx₁ hz.2).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ by rw [(hG₀_deriv z hz.1).deriv, (hasDerivAt_tailMellinK hx₁ hz.2).deriv,
        hG₁_eq_K₁ hz])
      (by simp [G₀, Complex.wedgeIntegral])
  have hG₀_zero : G₀ 0 = (mertensThetaTail x₁ : ℂ) := by
    have hG₀_at0 : ContinuousAt G₀ ((0 : ℝ) : ℂ) := by
      simpa using (hG₀_diff.differentiableAt (hR_open.mem_nhds h0_R)).continuousAt
    have hcont0 : Tendsto (fun s : ℝ ↦ G₀ (s : ℂ)) (𝓝[>] 0) (𝓝 (G₀ 0)) := by
      have hc := hG₀_at0.comp (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ)))
      simpa [Function.comp_def] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hev_eq : (fun s : ℝ ↦ G₀ (s : ℂ)) =ᶠ[𝓝[>] 0] fun s : ℝ ↦ tailMellinK x₁ (s : ℂ) := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with s hs hs1
      exact hG₀_eq_K ⟨⟨by simp; linarith [hs.out], by simp; linarith [hs1.out],
        by simp [hr_pos]⟩, by simpa using hs.out⟩
    exact tendsto_nhds_unique hcont0 ((tendsto_tailMellinK_nhdsGT_zero hx₁).congr' hev_eq.symm)
  set φ : ℂ → ℂ := fun s ↦ (mertensThetaTail x₁ : ℂ) - (x₁ : ℂ) ^ s * G₀ s
  have hφ_zero : φ 0 = 0 := by simp [φ, hG₀_zero]
  have hφ_diff : DifferentiableOn ℂ φ R := by
    have hcp : Differentiable ℂ (fun s : ℂ ↦ (x₁ : ℂ) ^ s) := fun s ↦ by
      have hrew : (fun z : ℂ ↦ (x₁ : ℂ) ^ z) =
          fun z : ℂ ↦ Complex.exp ((Real.log x₁ : ℂ) * z) := by
        funext z
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx₁_pos.ne'),
          Complex.ofReal_log hx₁_pos.le]
      rw [hrew]; fun_prop
    exact (differentiableOn_const _).sub (hcp.differentiableOn.mul hG₀_diff)
  refine ⟨r, hr_pos, dslope φ 0,
    (Complex.differentiableOn_dslope (hR_open.mem_nhds h0_R)).mpr hφ_diff,
    fun s hs_pos hs_lt3 hs_im ↦ ?_⟩
  have hs_ne : s ≠ 0 := fun h ↦ by simp [h] at hs_pos
  have hs_Rp : s ∈ R_pos := ⟨⟨by linarith, hs_lt3, hs_im⟩, hs_pos⟩
  rw [dslope_of_ne _ hs_ne, slope_def_field, hφ_zero, sub_zero, sub_zero]
  simp only [φ, hG₀_eq_K hs_Rp]

end AnalyticContinuation

end PaperLib.EulerProduct
