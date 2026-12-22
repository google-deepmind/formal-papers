/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Multiplicative.Random.EulerEnergy
public import PaperLib.NumberTheory.Multiplicative.Random.EulerTilt

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.NumberTheory.Multiplicative.Random.CriticalChaosCore
import PaperLib.NumberTheory.Multiplicative.Random.PrimeOscillation
import PaperLib.NumberTheory.Multiplicative.Random.SobolevMajorant

/-!
# Critical-Chaos Regimes, Mertens Domination, and Steinhaus Assembly

Provides concave-power subadditivity and Jensen domination helpers, finite interval-cover
domination for nonnegative Lebesgue integrals, measurability and uniform Mertens moment bounds for
punctured local Euler energies, a reusable Rademacher subinterval separation moment bound, and the
large-$y$, high-$q$ Steinhaus critical-chaos moment bound, proved completely under standard Lean
axioms.

## Main declarations

- `PaperLib.RandomMultiplicative.rpow_sum_le_sum_rpow`:
  subadditivity $\bigl(\sum_{i \in s} a_i\bigr)^q \le \sum_{i \in s} a_i^q$ for $a_i \ge 0$ and
  $0 < q \le 1$.
- `PaperLib.RandomMultiplicative.jensen_rpow_le`:
  $\mu$-integrability and Jensen domination $\mathbb{E}[g^q] \le A^q$ from $\mathbb{E}[g] \le A$.
- `PaperLib.RandomMultiplicative.setIntegral_le_sum_Icc`:
  finite closed-interval cover upper bound for nonnegative Lebesgue set integrals.
- `PaperLib.RandomMultiplicative.one_lt_log_log_of_sixteen_le`:
  double-logarithm lower bound $1 < \log \log y$ for $y \ge 16$.
- `PaperLib.RandomMultiplicative.rademacherProd_eq_eulerProd`:
  pointwise equality between finite-prime Rademacher products and `eulerProd`.
- `PaperLib.RandomMultiplicative.measurable_and_integrable_punctured`:
  measurability, integrability, nonnegativity, and `localEulerEnergy` domination of
  `puncturedLocalEulerEnergy`.
- `PaperLib.RandomMultiplicative.exists_mertens_punctured_moment_bound`:
  uniform Mertens moment bound for punctured local Euler energies.
- `PaperLib.RandomMultiplicative.rademacher_subinterval_moment_exists`:
  reusable subinterval separation moment bound for Rademacher Euler products.
- `PaperLib.RandomMultiplicative.steinhaus_large_regime_moment`:
  large-$y$, high-$q$ critical-chaos moment bound for Steinhaus punctured local Euler energies.

## References

- A. J. Harper, *Moments of random multiplicative functions, I: Low moments,
  better than squareroot cancellation, and critical multiplicative chaos*,
  Forum of Mathematics, Pi **8** (2020), e1, Section 4 (Key Propositions 1–4),
  DOI: `10.1017/fmp.2019.7`.
* William Verreault, *Almost sure upper bound for sums of random multiplicative functions and
  critical chaos*, arXiv:2608.21354 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Topology
open scoped ENNReal Real
open RandomMultiplicative

namespace PaperLib.RandomMultiplicative

/-! ### 1. Elementary Concavity, Covering, and Mertens Moment Helpers -/

private lemma rpow_add_le_rpow_add_rpow {x y q : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hq0 : 0 < q) (hq1 : q ≤ 1) : (x + y) ^ q ≤ x ^ q + y ^ q := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp [Real.zero_rpow hq0.ne']
  rcases hy.eq_or_lt with rfl | hy_pos
  · simp [Real.zero_rpow hq0.ne']
  have hs : 0 < x + y := add_pos hx_pos hy_pos
  have hu_pos : 0 < x / (x + y) := div_pos hx_pos hs
  have hv_pos : 0 < y / (x + y) := div_pos hy_pos hs
  have hu_le : x / (x + y) ≤ 1 := (div_le_one hs).mpr (by linarith)
  have hv_le : y / (x + y) ≤ 1 := (div_le_one hs).mpr (by linarith)
  have hu_pow : x / (x + y) ≤ (x / (x + y)) ^ q := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hu_pos hu_le hq1
  have hv_pow : y / (x + y) ≤ (y / (x + y)) ^ q := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hv_pos hv_le hq1
  have hsum : (1 : ℝ) ≤ (x / (x + y)) ^ q + (y / (x + y)) ^ q := by
    have : x / (x + y) + y / (x + y) = 1 := by field_simp [hs.ne']
    linarith
  rw [Real.div_rpow hx_pos.le hs.le, Real.div_rpow hy_pos.le hs.le, ← add_div] at hsum
  have hmul := (le_div_iff₀ (Real.rpow_pos_of_pos hs q)).mp hsum
  linarith

/-- **Subadditivity of concave real powers on finite sums:** for nonnegative `a i` (`i ∈ s`) and
exponent `0 < q ≤ 1`, `(∑ i ∈ s, a i) ^ q ≤ ∑ i ∈ s, (a i) ^ q`. -/
theorem rpow_sum_le_sum_rpow {ι : Type*} (s : Finset ι) {a : ι → ℝ} {q : ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    (∑ i ∈ s, a i) ^ q ≤ ∑ i ∈ s, (a i) ^ q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hq0.ne']
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hai : 0 ≤ a i := ha i (Finset.mem_insert_self i s)
    have has : ∀ j ∈ s, 0 ≤ a j := fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
    have hsum_nn : 0 ≤ ∑ j ∈ s, a j := Finset.sum_nonneg has
    exact (rpow_add_le_rpow_add_rpow hai hsum_nn hq0 hq1).trans
      (add_le_add le_rfl (ih has))

/-- **Jensen domination bound for concave powers:** on a probability space `(Ω, μ)`, if `g ≥ 0`
is measurable and `μ`-integrable with `∫ ω, g ω ∂μ ≤ A` (`0 < A`) and `0 ≤ q ≤ 1`, then
`ω ↦ (g ω) ^ q` is `μ`-integrable and `∫ ω, (g ω) ^ q ∂μ ≤ A ^ q`. -/
theorem jensen_rpow_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : Ω → ℝ} {q A : ℝ}
    (hg_meas : Measurable g) (hg_nn : ∀ ω, 0 ≤ g ω) (hg_int : Integrable g μ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hA : 0 < A) (hle : ∫ ω, g ω ∂μ ≤ A) :
    Integrable (fun ω ↦ (g ω) ^ q) μ ∧ ∫ ω, (g ω) ^ q ∂μ ≤ A ^ q := by
  have hAq : 0 < A ^ q := Real.rpow_pos_of_pos hA q
  have hpt : ∀ ω, (g ω) ^ q ≤ A ^ q * (q * (g ω / A) + (1 - q)) := fun ω ↦ by
    have hnn : 0 ≤ g ω / A := div_nonneg (hg_nn ω) hA.le
    have ham := Real.geom_mean_le_arith_mean2_weighted hq0 (sub_nonneg.mpr hq1) hnn zero_le_one
      (by ring)
    have h1 : (g ω / A) ^ q ≤ q * (g ω / A) + (1 - q) := by simpa using ham
    have h2 := mul_le_mul_of_nonneg_left h1 hAq.le
    rwa [← Real.mul_rpow hA.le hnn, mul_div_cancel₀ _ hA.ne'] at h2
  have hmaj : Integrable (fun ω ↦ A ^ q * (q * (g ω / A) + (1 - q))) μ :=
    (((hg_int.div_const A).const_mul q).add (integrable_const (1 - q))).const_mul (A ^ q)
  have hq_int : Integrable (fun ω ↦ (g ω) ^ q) μ :=
    hmaj.mono' (hg_meas.pow_const q).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hg_nn ω) q)]; exact hpt ω)
  refine ⟨hq_int, ?_⟩
  calc ∫ ω, (g ω) ^ q ∂μ
      ≤ ∫ ω, A ^ q * (q * (g ω / A) + (1 - q)) ∂μ := integral_mono hq_int hmaj hpt
    _ = A ^ q * (q * ((∫ ω, g ω ∂μ) / A) + (1 - q)) := by
        rw [integral_const_mul, integral_add ((hg_int.div_const A).const_mul q)
          (integrable_const (1 - q)), integral_const_mul, integral_div, integral_const]
        simp
    _ ≤ A ^ q * (q * (A / A) + (1 - q)) := by
        refine mul_le_mul_of_nonneg_left ?_ hAq.le
        have hdiv : (∫ ω, g ω ∂μ) / A ≤ A / A := div_le_div_of_nonneg_right hle hA.le
        nlinarith
    _ = A ^ q := by rw [div_self hA.ne']; ring

/-- **Finite interval-cover domination for nonnegative Lebesgue integrals:** if `g ≥ 0` on `ℝ` is
integrable on a measurable set `P` and on each closed interval `[a i, b i]` (`i ∈ s`) covering
`P`, then `∫ t in P, g t ≤ ∑ i ∈ s, ∫ t in Set.Icc (a i) (b i), g t`. -/
theorem setIntegral_le_sum_Icc {ι : Type*} (s : Finset ι) {g : ℝ → ℝ}
    {P : Set ℝ} {a b : ι → ℝ}
    (hg_nn : ∀ t, 0 ≤ g t) (hP_meas : MeasurableSet P) (hP_int : IntegrableOn g P)
    (hi_int : ∀ i ∈ s, IntegrableOn g (Set.Icc (a i) (b i)))
    (hcov : P ⊆ ⋃ i ∈ s, Set.Icc (a i) (b i)) :
    ∫ t in P, g t ≤ ∑ i ∈ s, ∫ t in Set.Icc (a i) (b i), g t := by
  have hind_P : Integrable (P.indicator g) volume :=
    (integrable_indicator_iff hP_meas).mpr hP_int
  have hind_i : ∀ i ∈ s, Integrable ((Set.Icc (a i) (b i)).indicator g) volume := fun i hi ↦
    (integrable_indicator_iff measurableSet_Icc).mpr (hi_int i hi)
  rw [← integral_indicator hP_meas]
  have hrhs : ∑ i ∈ s, ∫ t in Set.Icc (a i) (b i), g t =
      ∫ t, ∑ i ∈ s, (Set.Icc (a i) (b i)).indicator g t := by
    rw [integral_finsetSum s hind_i]
    refine Finset.sum_congr rfl fun i _ ↦ (integral_indicator measurableSet_Icc).symm
  rw [hrhs]
  refine integral_mono hind_P (integrable_finsetSum s hind_i) fun t ↦ ?_
  by_cases ht : t ∈ P
  · rw [Set.indicator_of_mem ht]
    obtain ⟨i, hi, hti⟩ := Set.mem_iUnion₂.mp (hcov ht)
    calc g t = (Set.Icc (a i) (b i)).indicator g t := (Set.indicator_of_mem hti _).symm
      _ ≤ ∑ j ∈ s, (Set.Icc (a j) (b j)).indicator g t :=
          Finset.single_le_sum (f := fun j ↦ (Set.Icc (a j) (b j)).indicator g t)
            (fun j _ ↦ Set.indicator_nonneg (fun _ _ ↦ hg_nn _) _) hi
  · rw [Set.indicator_of_notMem ht]
    exact Finset.sum_nonneg fun j _ ↦ Set.indicator_nonneg (fun _ _ ↦ hg_nn _) _

/-- **Double-logarithm lower bound:** for every real `y ≥ 16`, `1 < Real.log (Real.log y)`. -/
theorem one_lt_log_log_of_sixteen_le {y : ℝ} (hy : 16 ≤ y) :
    1 < Real.log (Real.log y) := by
  have hlog16 : Real.exp 1 < Real.log 16 := by
    have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
    linarith [Real.exp_one_lt_d9, Real.log_two_gt_d9]
  have hlogy : Real.exp 1 < Real.log y :=
    hlog16.trans_le (Real.log_le_log (by norm_num) hy)
  exact (Real.lt_log_iff_exp_lt ((Real.exp_pos 1).trans hlogy)).mpr hlogy

private lemma steinhausProd_eq_eulerProd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℂ} (hS : IsSteinhausRandomMult μ f) {y : ℝ} (hy : 1 ≤ y) (t : ℝ) (ω : Ω) :
    steinhausProd f (Nat.primesLE ⌊y⌋₊) t ω =
      eulerProd f y ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω :=
  (hS.eulerProd_eq_prod hy (s := (1 / 2 : ℝ) + (t : ℂ) * Complex.I) (by simp) ω).symm

/-- **Finite-prime product equivalence for Rademacher models:** for `y ≥ 1`, `rademacherProd`
over primes `p ≤ ⌊y⌋₊` equals `eulerProd f y ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω`. -/
theorem rademacherProd_eq_eulerProd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℂ} (hR : IsRademacherRandomMult μ f) {y : ℝ} (hy : 1 ≤ y) (t : ℝ) (ω : Ω) :
    rademacherProd f (Nat.primesLE ⌊y⌋₊) t ω =
      eulerProd f y ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω :=
  (hR.eulerProd_eq_prod hy ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω).symm

/-- **Measurability, integrability, and domination of punctured local Euler energy:** for any
random multiplicative function `f`, `y ≥ 16`, and `N : ℤ`, `puncturedLocalEulerEnergy f y N` is
measurable, `μ`-integrable, pointwise nonnegative, and bounded above by `localEulerEnergy f y N`.
-/
theorem measurable_and_integrable_punctured {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf : IsRandomMultiplicative μ f)
    {y : ℝ} (hy : 16 ≤ y) (N : ℤ) :
    Measurable (puncturedLocalEulerEnergy f y N) ∧
      Integrable (puncturedLocalEulerEnergy f y N) μ ∧
      (∀ ω, 0 ≤ puncturedLocalEulerEnergy f y N ω) ∧
      (∀ ω, puncturedLocalEulerEnergy f y N ω ≤ localEulerEnergy f y N ω) := by
  have := hf.isProbabilityMeasure
  have hy1 : 1 ≤ y := by linarith
  have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith)
  set P : Set ℝ := {t : ℝ | t ∈ Set.Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2) ∧
    (Real.log (Real.log y)) ^ (-(1 / 2 : ℝ)) < |t|}
  have hP_meas : MeasurableSet P :=
    measurableSet_Icc.inter (measurableSet_lt measurable_const continuous_abs.measurable)
  have hP_sub : P ⊆ Set.Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2) := fun _ ht ↦ ht.1
  have hP_fin : IsFiniteMeasure (volume.restrict P) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono hP_sub).trans_lt (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)⟩
  have hF_meas_and_bd : Measurable (Function.uncurry fun ω (t : ℝ) ↦
        ‖eulerProd f y ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω‖ ^ 2) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ ω (t : ℝ),
        ‖eulerProd f y ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω‖ ^ 2 ≤ M := by
    have hSp : ∀ p ∈ Nat.primesLE ⌊y⌋₊, p.Prime := fun p hp ↦ (Nat.mem_primesLE.mp hp).2
    rcases isRandomMultiplicative_iff.mp hf with hS | hR
    · obtain ⟨M, hM, hbd⟩ := norm_steinhausProd_sq_bound hS hSp
      refine ⟨?_, M, hM, fun ω t ↦ by rw [← steinhausProd_eq_eulerProd hS hy1 t ω]; exact hbd ω t⟩
      have h := ((measurable_steinhausProd_coord (Nat.primesLE ⌊y⌋₊)).norm.pow_const 2).comp
        ((Measurable.of_eval fun p : Nat.primesLE ⌊y⌋₊ ↦
          (hS.measurable p.val).comp measurable_fst).prodMk measurable_snd)
      convert h using 1
      ext ⟨ω, t⟩
      simp only [Function.uncurry_apply_pair, Function.comp_apply]
      rw [← steinhausProd_eq_eulerProd hS hy1 t ω, steinhausProd_eq_coord]
    · obtain ⟨M, hM, hbd⟩ := norm_rademacherProd_sq_bound hR hSp
      refine ⟨?_, M, hM, fun ω t ↦ by rw [← rademacherProd_eq_eulerProd hR hy1 t ω]; exact hbd ω t⟩
      have h := ((measurable_rademacherProd_coord (Nat.primesLE ⌊y⌋₊)).norm.pow_const 2).comp
        ((Measurable.of_eval fun p : Nat.primesLE ⌊y⌋₊ ↦
          (hR.measurable p.val).comp measurable_fst).prodMk measurable_snd)
      convert h using 1
      ext ⟨ω, t⟩
      simp only [Function.uncurry_apply_pair, Function.comp_apply]
      rw [← rademacherProd_eq_eulerProd hR hy1 t ω, rademacherProd_eq_coord]
  obtain ⟨hF_meas, M, hM, hbd⟩ := hF_meas_and_bd
  have hmeas : Measurable (puncturedLocalEulerEnergy f y N) := by
    have h1 : Measurable (fun ω ↦ ∫ t in P,
        ‖eulerProd f y ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω‖ ^ 2) :=
      (hF_meas.stronglyMeasurable.integral_prod_right' (ν := volume.restrict P)).measurable
    have hdef : puncturedLocalEulerEnergy f y N = fun ω ↦ (1 / Real.log y) * ∫ t in P,
        ‖eulerProd f y ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω‖ ^ 2 :=
      funext fun ω ↦ puncturedLocalEulerEnergy_def f y N ω
    rw [hdef]
    exact measurable_const.mul h1
  have hnn : ∀ ω, 0 ≤ puncturedLocalEulerEnergy f y N ω :=
    fun ω ↦ puncturedLocalEulerEnergy_nonneg f hy1 N ω
  have hvol_Icc : volume.real (Set.Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2)) = 1 := by
    rw [Measure.real, Real.volume_Icc]
    have h1 : ((N : ℝ) + 1 / 2) - ((N : ℝ) - 1 / 2) = 1 := by ring
    rw [h1, ENNReal.ofReal_one, ENNReal.toReal_one]
  have hint_t : ∀ ω, IntegrableOn
      (fun t : ℝ ↦ ‖eulerProd f y ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω‖ ^ 2)
      (Set.Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2)) := fun ω ↦ by
    have : IsFiniteMeasure (volume.restrict (Set.Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2))) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
    exact Integrable.of_bound
      ((hF_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable) M
      (Eventually.of_forall fun t ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hbd ω t)
  have hle_loc : ∀ ω, puncturedLocalEulerEnergy f y N ω ≤ localEulerEnergy f y N ω := fun ω ↦ by
    rw [puncturedLocalEulerEnergy_def, localEulerEnergy_def]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact setIntegral_mono_set (hint_t ω) (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall hP_sub)
  have hint : Integrable (puncturedLocalEulerEnergy f y N) μ :=
    Integrable.of_bound hmeas.aestronglyMeasurable ((1 / Real.log y) * M)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hnn ω)]
        refine (hle_loc ω).trans ?_
        rw [localEulerEnergy_def]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc ∫ t in Set.Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2),
              ‖eulerProd f y ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω‖ ^ 2
            ≤ ∫ _t in Set.Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2), M :=
              setIntegral_mono_on (hint_t ω)
                (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
                measurableSet_Icc fun t _ ↦ hbd ω t
          _ = M := by rw [setIntegral_const, smul_eq_mul, hvol_Icc, one_mul])
  exact ⟨hmeas, hint, hnn, hle_loc⟩

/-- **Uniform Mertens moment bound for punctured local Euler energies:** there exists an absolute
constant `M₀ ≥ 1` such that for every random multiplicative function `f`, `y ≥ 16`, `0 ≤ q ≤ 1`,
and `N : ℤ`, `(puncturedLocalEulerEnergy f y N) ^ q` is `μ`-integrable with expectation `≤ M₀`.
-/
theorem exists_mertens_punctured_moment_bound :
    ∃ M₀ : ℝ, 1 ≤ M₀ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : ℕ → Ω → ℂ},
      IsRandomMultiplicative μ f →
      ∀ {y q : ℝ}, 16 ≤ y → 0 ≤ q → q ≤ 1 → ∀ N : ℤ,
        Integrable (fun ω ↦ (puncturedLocalEulerEnergy f y N ω) ^ q) μ ∧
        ∫ ω, (puncturedLocalEulerEnergy f y N ω) ^ q ∂μ ≤ M₀ := by
  obtain ⟨_cS₁, cS₂, _hcS₁, _hcS12, hmertS⟩ :=
    PaperLib.AnalyticNumberTheory.prod_primesLE_one_sub_inv_inv_bounds
  obtain ⟨_cR₁, cR₂, _hcR₁, _hcR12, hmertR⟩ :=
    PaperLib.AnalyticNumberTheory.prod_primesLE_one_add_inv_bounds
  refine ⟨max 1 (max cS₂ cR₂), le_max_left _ _, fun {Ω} _ {μ} {f} hf {y q} hy hq0 hq1 N ↦ ?_⟩
  have := hf.isProbabilityMeasure
  have hy1 : 1 ≤ y := by linarith
  have hy2 : 2 ≤ y := by linarith
  have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith)
  obtain ⟨hmeas, hint, hnn, hle_loc⟩ := measurable_and_integrable_punctured hf hy N
  set M₀ : ℝ := max 1 (max cS₂ cR₂)
  have hM₀_ge1 : 1 ≤ M₀ := le_max_left _ _
  have hM₀_pos : 0 < M₀ := by linarith
  have hint_le : ∫ ω, puncturedLocalEulerEnergy f y N ω ∂μ ≤ M₀ := by
    have hvol : volume.real (Set.Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2)) = 1 := by
      rw [Measure.real, Real.volume_Icc]
      have h1 : ((N : ℝ) + 1 / 2) - ((N : ℝ) - 1 / 2) = 1 := by ring
      rw [h1, ENNReal.ofReal_one, ENNReal.toReal_one]
    have hSp : ∀ p ∈ Nat.primesLE ⌊y⌋₊, p.Prime := fun p hp ↦ (Nat.mem_primesLE.mp hp).2
    have hloc_int : ∫ ω, localEulerEnergy f y N ω ∂μ ≤ M₀ := by
      rcases isRandomMultiplicative_iff.mp hf with hS | hR
      · obtain ⟨B, hB, hbd⟩ := norm_steinhausProd_sq_bound hS hSp
        have hF_meas : Measurable (Function.uncurry fun ω (t : ℝ) ↦
            ‖steinhausProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2) := by
          have h := ((measurable_steinhausProd_coord (Nat.primesLE ⌊y⌋₊)).norm.pow_const 2).comp
            ((Measurable.of_eval fun p : Nat.primesLE ⌊y⌋₊ ↦
              (hS.measurable p.val).comp measurable_fst).prodMk measurable_snd)
          convert h using 1; ext ⟨ω, t⟩; simp [steinhausProd_eq_coord]
        have hswap := setIntegral_integral_Icc_swap (μ := μ) hF_meas
          (fun ω t ↦ by rw [abs_of_nonneg (sq_nonneg _)]; exact hbd ω t) (G := Set.univ)
          ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2)
        simp only [Measure.restrict_univ] at hswap
        have heq_loc : (fun ω ↦ localEulerEnergy f y N ω) =
            fun ω ↦ (1 / Real.log y) * ∫ t in Set.Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2),
              ‖steinhausProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2 := by
          ext ω; simp only [localEulerEnergy_def]
          congr 1; refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
          rw [steinhausProd_eq_eulerProd hS hy1]
        rw [heq_loc, integral_const_mul, hswap]
        have hconst : (fun t : ℝ ↦ ∫ ω, ‖steinhausProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2 ∂μ) =
            fun _ ↦ steinhausMeanSqSet (Nat.primesLE ⌊y⌋₊) :=
          funext fun t ↦ IsSteinhausRandomMult.integral_norm_steinhausProd_sq hS hSp t
        rw [hconst, setIntegral_const, smul_eq_mul, hvol, one_mul]
        have hm := (hmertS y hy2).2
        have hMS : steinhausMeanSqSet (Nat.primesLE ⌊y⌋₊) ≤ cS₂ * Real.log y := hm
        have hdiv : (1 / Real.log y) * steinhausMeanSqSet (Nat.primesLE ⌊y⌋₊) ≤ cS₂ := by
          rw [one_div_mul_eq_div, div_le_iff₀ hlogy_pos]; exact hMS
        exact hdiv.trans ((le_max_left cS₂ cR₂).trans (le_max_right 1 _))
      · obtain ⟨B, hB, hbd⟩ := norm_rademacherProd_sq_bound hR hSp
        have hF_meas : Measurable (Function.uncurry fun ω (t : ℝ) ↦
            ‖rademacherProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2) := by
          have h := ((measurable_rademacherProd_coord (Nat.primesLE ⌊y⌋₊)).norm.pow_const 2).comp
            ((Measurable.of_eval fun p : Nat.primesLE ⌊y⌋₊ ↦
              (hR.measurable p.val).comp measurable_fst).prodMk measurable_snd)
          convert h using 1; ext ⟨ω, t⟩; simp [rademacherProd_eq_coord]
        have hswap := setIntegral_integral_Icc_swap (μ := μ) hF_meas
          (fun ω t ↦ by rw [abs_of_nonneg (sq_nonneg _)]; exact hbd ω t) (G := Set.univ)
          ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2)
        simp only [Measure.restrict_univ] at hswap
        have heq_loc : (fun ω ↦ localEulerEnergy f y N ω) =
            fun ω ↦ (1 / Real.log y) * ∫ t in Set.Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2),
              ‖rademacherProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2 := by
          ext ω; simp only [localEulerEnergy_def]
          congr 1; refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
          rw [rademacherProd_eq_eulerProd hR hy1]
        rw [heq_loc, integral_const_mul, hswap]
        have hconst : (fun t : ℝ ↦ ∫ ω, ‖rademacherProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2 ∂μ) =
            fun _ ↦ rademacherMeanSqSet (Nat.primesLE ⌊y⌋₊) :=
          funext fun t ↦ IsRademacherRandomMult.integral_norm_rademacherProd_sq hR hSp t
        rw [hconst, setIntegral_const, smul_eq_mul, hvol, one_mul]
        have hMR : rademacherMeanSqSet (Nat.primesLE ⌊y⌋₊) ≤ cR₂ * Real.log y := (hmertR y hy2).2
        have hdiv : (1 / Real.log y) * rademacherMeanSqSet (Nat.primesLE ⌊y⌋₊) ≤ cR₂ := by
          rw [one_div_mul_eq_div, div_le_iff₀ hlogy_pos]; exact hMR
        exact hdiv.trans ((le_max_right cS₂ cR₂).trans (le_max_right 1 _))
    have hloc_intble : Integrable (localEulerEnergy f y N) μ := by
      rcases isRandomMultiplicative_iff.mp hf with hS | hR
      · obtain ⟨B, hB, hbd⟩ := norm_steinhausProd_sq_bound hS hSp
        have hF_meas : Measurable (Function.uncurry fun ω (t : ℝ) ↦
            ‖steinhausProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2) := by
          have h := ((measurable_steinhausProd_coord (Nat.primesLE ⌊y⌋₊)).norm.pow_const 2).comp
            ((Measurable.of_eval fun p : Nat.primesLE ⌊y⌋₊ ↦
              (hS.measurable p.val).comp measurable_fst).prodMk measurable_snd)
          convert h using 1; ext ⟨ω, t⟩; simp [steinhausProd_eq_coord]
        have hml : Measurable (localEulerEnergy f y N) := by
          have heq : localEulerEnergy f y N = fun ω ↦ (1 / Real.log y) *
              ∫ t in Set.Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2),
                ‖steinhausProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2 := by
            ext ω; simp only [localEulerEnergy_def]; congr 1
            exact setIntegral_congr_fun measurableSet_Icc fun t _ ↦ by
              rw [steinhausProd_eq_eulerProd hS hy1]
          rw [heq]
          exact measurable_const.mul (measurable_setIntegral_Icc_of_joint hF_meas _ _)
        refine Integrable.of_bound hml.aestronglyMeasurable ((1 / Real.log y) * B)
          (Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (localEulerEnergy_nonneg f hy1 N ω), localEulerEnergy_def]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have : IsFiniteMeasure (volume.restrict (Set.Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2))) :=
          ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
        have ht_int : IntegrableOn (fun t ↦ ‖steinhausProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2)
            (Set.Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2)) :=
          Integrable.of_bound
            ((hF_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable) B
            (Eventually.of_forall fun t ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hbd ω t)
        calc ∫ t in Set.Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2),
              ‖eulerProd f y ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω‖ ^ 2
            = ∫ t in Set.Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2),
              ‖steinhausProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2 :=
              setIntegral_congr_fun measurableSet_Icc fun t _ ↦ by
                rw [steinhausProd_eq_eulerProd hS hy1]
          _ ≤ ∫ _t in Set.Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2), B :=
              setIntegral_mono_on ht_int
                (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
                measurableSet_Icc fun t _ ↦ hbd ω t
          _ = B := by rw [setIntegral_const, smul_eq_mul, hvol, one_mul]
      · obtain ⟨B, hB, hbd⟩ := norm_rademacherProd_sq_bound hR hSp
        have hF_meas : Measurable (Function.uncurry fun ω (t : ℝ) ↦
            ‖rademacherProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2) := by
          have h := ((measurable_rademacherProd_coord (Nat.primesLE ⌊y⌋₊)).norm.pow_const 2).comp
            ((Measurable.of_eval fun p : Nat.primesLE ⌊y⌋₊ ↦
              (hR.measurable p.val).comp measurable_fst).prodMk measurable_snd)
          convert h using 1; ext ⟨ω, t⟩; simp [rademacherProd_eq_coord]
        have hml : Measurable (localEulerEnergy f y N) := by
          have heq : localEulerEnergy f y N = fun ω ↦ (1 / Real.log y) *
              ∫ t in Set.Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2),
                ‖rademacherProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2 := by
            ext ω; simp only [localEulerEnergy_def]; congr 1
            exact setIntegral_congr_fun measurableSet_Icc fun t _ ↦ by
              rw [rademacherProd_eq_eulerProd hR hy1]
          rw [heq]
          exact measurable_const.mul (measurable_setIntegral_Icc_of_joint hF_meas _ _)
        refine Integrable.of_bound hml.aestronglyMeasurable ((1 / Real.log y) * B)
          (Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (localEulerEnergy_nonneg f hy1 N ω), localEulerEnergy_def]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have : IsFiniteMeasure (volume.restrict (Set.Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2))) :=
          ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
        have ht_int : IntegrableOn (fun t ↦ ‖rademacherProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2)
            (Set.Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2)) :=
          Integrable.of_bound
            ((hF_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable) B
            (Eventually.of_forall fun t ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hbd ω t)
        calc ∫ t in Set.Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2),
              ‖eulerProd f y ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω‖ ^ 2
            = ∫ t in Set.Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2),
              ‖rademacherProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2 :=
              setIntegral_congr_fun measurableSet_Icc fun t _ ↦ by
                rw [rademacherProd_eq_eulerProd hR hy1]
          _ ≤ ∫ _t in Set.Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2), B :=
              setIntegral_mono_on ht_int
                (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
                measurableSet_Icc fun t _ ↦ hbd ω t
          _ = B := by rw [setIntegral_const, smul_eq_mul, hvol, one_mul]
    exact (integral_mono hint hloc_intble hle_loc).trans hloc_int
  obtain ⟨hq_int, hq_le⟩ := jensen_rpow_le hmeas hnn hint hq0 hq1 hM₀_pos hint_le
  refine ⟨hq_int, hq_le.trans ?_⟩
  simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hM₀_ge1 hq1

/-! ### 2. Reusable Rademacher Subinterval Separation Helper -/

/-- **Rademacher subinterval separation moment bound:** there exist absolute constants `C_sub > 0`
and `Δ_R ≥ 1` such that for every Rademacher random multiplicative function `f`, cutoff `X > 0`
with `e ^ 2 ≤ log X` and `X ≤ y`, subinterval `[a, b]` (`a < b`, `(b - a) * log X ≤ 1`) with
`t ≠ 0`, `|t|⁻¹ ≤ log X`, and `(1 + |t|) ^ (1 / 10) ≤ log X` on `[a, b]`, gap
`log (log X) + Δ_R ≤ log (log y)` with `(1 / 2) * log (log y) ≤ log (log y) - log (log X)`, and
`2 / 3 ≤ q < 1`, the `q`-th moment of $(\log y)^{-1} \int_a^b |F_y^{(R)}(t)|^2 \, dt$ is at most
`C_sub * (b - a) ^ q * (1 / ((1 - q) * √(log (log y)))) ^ q`. -/
theorem rademacher_subinterval_moment_exists :
    ∃ (C_sub Δ_R : ℝ), 0 < C_sub ∧ 1 ≤ Δ_R ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : ℕ → Ω → ℂ},
        IsRademacherRandomMult μ f →
        ∀ {X y a b q : ℝ},
          0 < X → Real.exp 2 ≤ Real.log X → X ≤ y → a < b →
          (b - a) * Real.log X ≤ 1 →
          (∀ t ∈ Set.Icc a b, t ≠ 0 ∧ |t|⁻¹ ≤ Real.log X ∧
            (1 + |t|) ^ (1 / 10 : ℝ) ≤ Real.log X) →
          Real.log (Real.log X) + Δ_R ≤ Real.log (Real.log y) →
          (1 / 2 : ℝ) * Real.log (Real.log y) ≤ Real.log (Real.log y) - Real.log (Real.log X) →
          2 / 3 ≤ q → q < 1 →
          ∫ ω, ((1 / Real.log y) *
              ∫ t in Set.Icc a b, ‖rademacherProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2) ^ q ∂μ ≤
            C_sub * (b - a) ^ q *
              (1 / ((1 - q) * Real.sqrt (Real.log (Real.log y)))) ^ q := by
  obtain ⟨C_R, Δ_R, hCR_pos, hΔR, htail_R⟩ := rademacher_tail_interval_moment
  obtain ⟨cR₁, cR₂, hcR₁, hc12, hmertR⟩ :=
    PaperLib.AnalyticNumberTheory.prod_primesLE_one_add_inv_bounds
  have hcR₂ : 0 < cR₂ := hcR₁.trans_le hc12
  have hCR_scale : 0 < 9000 * cR₂ := by positivity
  let C_sub : ℝ := max 1 (9000 * cR₂) * max 1 (cR₂ / cR₁) * Real.sqrt 2 * C_R
  have hCsub_pos : 0 < C_sub := by positivity
  refine ⟨C_sub, Δ_R, hCsub_pos, hΔR, fun {Ω} _ {μ} {f} hR {X y a b q}
      hX_pos hlogX hXy hab hlen ht_cond hgap hhalf hq_lo hq_hi ↦ ?_⟩
  have := hR.isProbabilityMeasure
  have hexp2_gt : (7 : ℝ) < Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_gt_d9]
  have hlogX_pos : 0 < Real.log X := by linarith
  have hX_ge2 : 2 ≤ X := by
    have h1 : Real.log 2 < Real.log X := by linarith [Real.log_two_lt_d9]
    exact ((Real.log_lt_log_iff (by norm_num) hX_pos).mp h1).le
  have hy2 : 2 ≤ y := hX_ge2.trans hXy
  have hy1 : 1 ≤ y := by linarith
  have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith)
  have hloglogX_pos : 0 < Real.log (Real.log X) := by
    have : (1 : ℝ) < Real.log X := by linarith
    exact Real.log_pos this
  have hloglogy_pos : 0 < Real.log (Real.log y) := by linarith
  have hq_pos : 0 < q := by linarith
  have hq_le1 : q ≤ 1 := hq_hi.le
  set S_lo : Finset ℕ := Nat.primesLE ⌊X⌋₊
  set S_hi : Finset ℕ := primesBetween X y
  have hSlo_p : ∀ p ∈ S_lo, p.Prime := fun p hp ↦ (Nat.mem_primesLE.mp hp).2
  have hShi_p : ∀ p ∈ S_hi, p.Prime := fun p hp ↦ primesBetween_prime hp
  have hdisj : Disjoint S_lo S_hi := disjoint_primesLE_primesBetween X y
  have hunion : S_lo ∪ S_hi = Nat.primesLE ⌊y⌋₊ := primesLE_union_primesBetween hXy
  -- Pointwise domination: ∫_{a}^{b} |F_y|^2 ≤ sobolevMaj(S_lo) * ∫_{a}^{b} |F_{S_hi}|^2
  obtain ⟨φ_maj, hφmaj_meas, hφmaj_eq⟩ := exists_measurable_coord_rademacherSobolevMaj S_lo a b
  obtain ⟨φ_hi, hφhi_meas, hφhi_eq⟩ := exists_measurable_coord_rademacherEnergy S_hi a b
  have hdom : ∀ ω, ((1 / Real.log y) *
        ∫ t in Set.Icc a b, ‖rademacherProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2) ^ q ≤
      (1 / Real.log y) ^ q *
        ((rademacherSobolevMaj f S_lo a b ω) ^ q *
          (∫ t in Set.Icc a b, ‖rademacherProd f S_hi t ω‖ ^ 2) ^ q) := fun ω ↦ by
    have hmaj_nn : 0 ≤ rademacherSobolevMaj f S_lo a b ω :=
      rademacherSobolevMaj_nonneg f S_lo hab ω
    have hhi_nn : 0 ≤ ∫ t in Set.Icc a b, ‖rademacherProd f S_hi t ω‖ ^ 2 :=
      setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
    obtain ⟨B_y, _, hbd_y⟩ := norm_rademacherProd_sq_bound hR
      (fun p hp ↦ (Nat.mem_primesLE.mp hp).2)
    obtain ⟨B_hi, _, hbd_hi⟩ := norm_rademacherProd_sq_bound hR hShi_p
    have : IsFiniteMeasure (volume.restrict (Set.Icc a b)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
    have hF_y_meas : Measurable (fun t ↦ ‖rademacherProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2) := by
      have h := ((measurable_rademacherProd_coord (Nat.primesLE ⌊y⌋₊)).norm.pow_const 2).comp
        ((measurable_const (a := fun p : Nat.primesLE ⌊y⌋₊ ↦ f p.val ω)).prodMk measurable_id)
      convert h using 1; ext t; simp [rademacherProd_eq_coord]
    have hF_hi_meas : Measurable (fun t ↦ ‖rademacherProd f S_hi t ω‖ ^ 2) := by
      have h := ((measurable_rademacherProd_coord S_hi).norm.pow_const 2).comp
        ((measurable_const (a := fun p : S_hi ↦ f p.val ω)).prodMk measurable_id)
      convert h using 1; ext t; simp [rademacherProd_eq_coord]
    have hint_y : IntegrableOn (fun t ↦ ‖rademacherProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2)
        (Set.Icc a b) :=
      Integrable.of_bound hF_y_meas.aestronglyMeasurable B_y (Eventually.of_forall fun t ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hbd_y ω t)
    have hint_hi : IntegrableOn (fun t ↦ ‖rademacherProd f S_hi t ω‖ ^ 2) (Set.Icc a b) :=
      Integrable.of_bound hF_hi_meas.aestronglyMeasurable B_hi (Eventually.of_forall fun t ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hbd_hi ω t)
    have hint_le : ∫ t in Set.Icc a b, ‖rademacherProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2 ≤
        rademacherSobolevMaj f S_lo a b ω *
          ∫ t in Set.Icc a b, ‖rademacherProd f S_hi t ω‖ ^ 2 := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hint_y (hint_hi.const_mul _) measurableSet_Icc fun t ht ↦ ?_
      rw [← hunion, rademacherProd_union f hdisj, norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (norm_rademacherProd_sq_le_sobolevMaj f hSlo_p hab ht ω) (sq_nonneg _)
    calc ((1 / Real.log y) *
            ∫ t in Set.Icc a b, ‖rademacherProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2) ^ q
        ≤ ((1 / Real.log y) * (rademacherSobolevMaj f S_lo a b ω *
            ∫ t in Set.Icc a b, ‖rademacherProd f S_hi t ω‖ ^ 2)) ^ q :=
          Real.rpow_le_rpow (mul_nonneg (by positivity)
            (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _))
            (mul_le_mul_of_nonneg_left hint_le (by positivity)) hq_pos.le
      _ = (1 / Real.log y) ^ q *
            ((rademacherSobolevMaj f S_lo a b ω) ^ q *
              (∫ t in Set.Icc a b, ‖rademacherProd f S_hi t ω‖ ^ 2) ^ q) := by
          rw [Real.mul_rpow (by positivity) (mul_nonneg hmaj_nn hhi_nn),
            Real.mul_rpow hmaj_nn hhi_nn]
  -- Independence factorization of the product of q-th powers
  have hmaj_meas : Measurable (rademacherSobolevMaj f S_lo a b) := by
    have := hφmaj_meas.comp (Measurable.of_eval fun p : S_lo ↦ hR.measurable p.val)
    convert this using 1; ext ω; exact hφmaj_eq f ω
  have hhi_meas : Measurable (fun ω ↦ ∫ t in Set.Icc a b, ‖rademacherProd f S_hi t ω‖ ^ 2) := by
    have := hφhi_meas.comp (Measurable.of_eval fun p : S_hi ↦ hR.measurable p.val)
    convert this using 1; ext ω; exact hφhi_eq f ω
  have hmul_int : ∫ ω, ((rademacherSobolevMaj f S_lo a b ω) ^ q *
        (∫ t in Set.Icc a b, ‖rademacherProd f S_hi t ω‖ ^ 2) ^ q) ∂μ =
      (∫ ω, (rademacherSobolevMaj f S_lo a b ω) ^ q ∂μ) *
        (∫ ω, (∫ t in Set.Icc a b, ‖rademacherProd f S_hi t ω‖ ^ 2) ^ q ∂μ) := by
    have hfact := integral_mul_eq_mul_integral_of_disjoint_primes hR.measurable
      hR.iIndepFun_prime hSlo_p hShi_p hdisj
      (φ₁ := fun x : S_lo → ℂ ↦ (φ_maj x) ^ q)
      (φ₂ := fun x : S_hi → ℂ ↦ (φ_hi x) ^ q)
      (hφmaj_meas.pow_const q) (hφhi_meas.pow_const q)
    have h1 : (fun ω ↦ (rademacherSobolevMaj f S_lo a b ω) ^ q *
        (∫ t in Set.Icc a b, ‖rademacherProd f S_hi t ω‖ ^ 2) ^ q) =
        fun ω ↦ (φ_maj fun p ↦ f p.val ω) ^ q * (φ_hi fun p ↦ f p.val ω) ^ q :=
      funext fun ω ↦ by rw [hφmaj_eq f ω, hφhi_eq f ω]
    have h2 : (fun ω ↦ (rademacherSobolevMaj f S_lo a b ω) ^ q) =
        fun ω ↦ (φ_maj fun p ↦ f p.val ω) ^ q := funext fun ω ↦ by rw [hφmaj_eq f ω]
    have h3 : (fun ω ↦ (∫ t in Set.Icc a b, ‖rademacherProd f S_hi t ω‖ ^ 2) ^ q) =
        fun ω ↦ (φ_hi fun p ↦ f p.val ω) ^ q := funext fun ω ↦ by rw [hφhi_eq f ω]
    rw [h1, h2, h3]; exact hfact
  -- First factor bound via Jensen + Sobolev majorant expectation
  obtain ⟨hmaj_int, hmaj_exp⟩ := IsRademacherRandomMult.integral_rademacherSobolevMaj_le hR
    hSlo_p Subset.rfl hX_ge2 hab hlen
  have hmaj_le_A : ∫ ω, rademacherSobolevMaj f S_lo a b ω ∂μ ≤ 9000 * cR₂ * Real.log X := by
    have hMX : rademacherMeanSqSet S_lo ≤ cR₂ * Real.log X := (hmertR X hX_ge2).2
    calc ∫ ω, rademacherSobolevMaj f S_lo a b ω ∂μ
        ≤ 9000 * rademacherMeanSqSet S_lo := hmaj_exp
      _ ≤ 9000 * (cR₂ * Real.log X) := by linarith
      _ = 9000 * cR₂ * Real.log X := by ring
  obtain ⟨hmajq_int, hmajq_le⟩ := jensen_rpow_le hmaj_meas
    (fun ω ↦ rademacherSobolevMaj_nonneg f S_lo hab ω) hmaj_int hq_pos.le hq_le1
    (by positivity : 0 < 9000 * cR₂ * Real.log X) hmaj_le_A
  -- Second factor bound via rademacher_tail_interval_moment + Mertens ratio
  have htail_le := htail_R hR hX_pos hlogX hy1 hab hlen ht_cond hgap hq_lo hq_hi
  have hratio : rademacherMeanSqSet S_hi ≤ (cR₂ / cR₁) * (Real.log y / Real.log X) :=
    rademacher_meanSq_ratio_le hcR₁ hcR₂ hmertR hX_ge2 hXy
  have hgap_pos : 0 < Real.log (Real.log y) - Real.log (Real.log X) := by linarith
  have hsqrt_cmp : 1 / ((1 - q) * Real.sqrt (Real.log (Real.log y) - Real.log (Real.log X))) ≤
      Real.sqrt 2 * (1 / ((1 - q) * Real.sqrt (Real.log (Real.log y)))) := by
    have h1q : 0 < 1 - q := sub_pos.mpr hq_hi
    have hsq : Real.sqrt (Real.log (Real.log y)) / Real.sqrt 2 ≤
        Real.sqrt (Real.log (Real.log y) - Real.log (Real.log X)) := by
      rw [← Real.sqrt_div hloglogy_pos.le]
      exact Real.sqrt_le_sqrt (by linarith)
    rw [show Real.sqrt 2 * (1 / ((1 - q) * Real.sqrt (Real.log (Real.log y)))) =
        1 / ((1 - q) * (Real.sqrt (Real.log (Real.log y)) / Real.sqrt 2)) by
      have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hsy : Real.sqrt (Real.log (Real.log y)) ≠ 0 := (Real.sqrt_pos.mpr hloglogy_pos).ne'
      field_simp [h1q.ne', hs2, hsy]]
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hsq h1q.le)
  -- Integrability of LHS and RHS for integral_mono
  have hLHS_int : Integrable (fun ω ↦ ((1 / Real.log y) *
      ∫ t in Set.Icc a b, ‖rademacherProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2) ^ q) μ := by
    obtain ⟨B_y, hBy_nn, hbd_y⟩ := norm_rademacherProd_sq_bound hR
      (fun p hp ↦ (Nat.mem_primesLE.mp hp).2)
    have hFy : Measurable (Function.uncurry fun ω (t : ℝ) ↦
        ‖rademacherProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2) := by
      have h := ((measurable_rademacherProd_coord (Nat.primesLE ⌊y⌋₊)).norm.pow_const 2).comp
        ((Measurable.of_eval fun p : Nat.primesLE ⌊y⌋₊ ↦
          (hR.measurable p.val).comp measurable_fst).prodMk measurable_snd)
      convert h using 1; ext ⟨ω, t⟩; simp [rademacherProd_eq_coord]
    have hm : Measurable (fun ω ↦ ((1 / Real.log y) *
        ∫ t in Set.Icc a b, ‖rademacherProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2) ^ q) :=
      (measurable_const.mul (measurable_setIntegral_Icc_of_joint hFy a b)).pow_const q
    have hvol : volume.real (Set.Icc a b) = b - a := by
      rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_pos.mpr hab).le]
    refine Integrable.of_bound hm.aestronglyMeasurable
      (((1 / Real.log y) * ((b - a) * B_y)) ^ q) (Eventually.of_forall fun ω ↦ ?_)
    have hnn_int : 0 ≤ ∫ t in Set.Icc a b, ‖rademacherProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2 :=
      setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (mul_nonneg (by positivity) hnn_int) q)]
    refine Real.rpow_le_rpow (mul_nonneg (by positivity) hnn_int)
      (mul_le_mul_of_nonneg_left ?_ (by positivity)) hq_pos.le
    have : IsFiniteMeasure (volume.restrict (Set.Icc a b)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
    have ht_int : IntegrableOn (fun t ↦ ‖rademacherProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2)
        (Set.Icc a b) :=
      Integrable.of_bound
        ((hFy.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable) B_y
        (Eventually.of_forall fun t ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hbd_y ω t)
    calc ∫ t in Set.Icc a b, ‖rademacherProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2
        ≤ ∫ _t in Set.Icc a b, B_y :=
          setIntegral_mono_on ht_int
            (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
            measurableSet_Icc fun t _ ↦ hbd_y ω t
      _ = (b - a) * B_y := by rw [setIntegral_const, smul_eq_mul, hvol]
  have hRHS_int : Integrable (fun ω ↦ (1 / Real.log y) ^ q *
      ((rademacherSobolevMaj f S_lo a b ω) ^ q *
        (∫ t in Set.Icc a b, ‖rademacherProd f S_hi t ω‖ ^ 2) ^ q)) μ := by
    obtain ⟨B_hi, hBhi_nn, hbd_hi⟩ := norm_rademacherProd_sq_bound hR hShi_p
    have hvol : volume.real (Set.Icc a b) = b - a := by
      rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_pos.mpr hab).le]
    have hFhi : Measurable (Function.uncurry fun ω (t : ℝ) ↦
        ‖rademacherProd f S_hi t ω‖ ^ 2) := by
      have h := ((measurable_rademacherProd_coord S_hi).norm.pow_const 2).comp
        ((Measurable.of_eval fun p : S_hi ↦
          (hR.measurable p.val).comp measurable_fst).prodMk measurable_snd)
      convert h using 1; ext ⟨ω, t⟩; simp [rademacherProd_eq_coord]
    have hhi_bd : ∀ ω, (∫ t in Set.Icc a b, ‖rademacherProd f S_hi t ω‖ ^ 2) ^ q ≤
        ((b - a) * B_hi) ^ q := fun ω ↦ by
      have hnn : 0 ≤ ∫ t in Set.Icc a b, ‖rademacherProd f S_hi t ω‖ ^ 2 :=
        setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
      refine Real.rpow_le_rpow hnn ?_ hq_pos.le
      have : IsFiniteMeasure (volume.restrict (Set.Icc a b)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
      have ht_int : IntegrableOn (fun t ↦ ‖rademacherProd f S_hi t ω‖ ^ 2) (Set.Icc a b) :=
        Integrable.of_bound
          ((hFhi.comp ((measurable_const (a := ω)).prodMk measurable_id)).aestronglyMeasurable) B_hi
          (Eventually.of_forall fun t ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hbd_hi ω t)
      calc ∫ t in Set.Icc a b, ‖rademacherProd f S_hi t ω‖ ^ 2
          ≤ ∫ _t in Set.Icc a b, B_hi :=
            setIntegral_mono_on ht_int
              (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
              measurableSet_Icc fun t _ ↦ hbd_hi ω t
        _ = (b - a) * B_hi := by rw [setIntegral_const, smul_eq_mul, hvol]
    refine ((hmajq_int.const_mul (((b - a) * B_hi) ^ q)).const_mul ((1 / Real.log y) ^ q)).mono'
      (measurable_const.mul
        ((hmaj_meas.pow_const q).mul (hhi_meas.pow_const q))).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    have hnn1 : 0 ≤ (rademacherSobolevMaj f S_lo a b ω) ^ q :=
      Real.rpow_nonneg (rademacherSobolevMaj_nonneg f S_lo hab ω) q
    have hnn2 : 0 ≤ (∫ t in Set.Icc a b, ‖rademacherProd f S_hi t ω‖ ^ 2) ^ q :=
      Real.rpow_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _) q
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (mul_nonneg hnn1 hnn2))]
    have : (1 / Real.log y) ^ q *
        ((rademacherSobolevMaj f S_lo a b ω) ^ q *
          (∫ t in Set.Icc a b, ‖rademacherProd f S_hi t ω‖ ^ 2) ^ q) ≤
        (1 / Real.log y) ^ q * (((b - a) * B_hi) ^ q *
          (rademacherSobolevMaj f S_lo a b ω) ^ q) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [mul_comm (((b - a) * B_hi) ^ q)]
      exact mul_le_mul_of_nonneg_left (hhi_bd ω) hnn1
    exact this
  -- Combine all bounds and cancel log X and log y
  have hstep1 : ∫ ω, ((1 / Real.log y) *
      ∫ t in Set.Icc a b, ‖rademacherProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2) ^ q ∂μ ≤
      (1 / Real.log y) ^ q *
        ((9000 * cR₂ * Real.log X) ^ q *
          (C_R * ((b - a) * ((cR₂ / cR₁) * (Real.log y / Real.log X))) ^ q *
            (Real.sqrt 2 * (1 / ((1 - q) * Real.sqrt (Real.log (Real.log y))))) ^ q)) := by
    calc ∫ ω, ((1 / Real.log y) *
            ∫ t in Set.Icc a b, ‖rademacherProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2) ^ q ∂μ
        ≤ ∫ ω, (1 / Real.log y) ^ q *
            ((rademacherSobolevMaj f S_lo a b ω) ^ q *
              (∫ t in Set.Icc a b, ‖rademacherProd f S_hi t ω‖ ^ 2) ^ q) ∂μ :=
          integral_mono hLHS_int hRHS_int hdom
      _ = (1 / Real.log y) ^ q *
            ((∫ ω, (rademacherSobolevMaj f S_lo a b ω) ^ q ∂μ) *
              (∫ ω, (∫ t in Set.Icc a b, ‖rademacherProd f S_hi t ω‖ ^ 2) ^ q ∂μ)) := by
          rw [integral_const_mul, hmul_int]
      _ ≤ (1 / Real.log y) ^ q *
            ((9000 * cR₂ * Real.log X) ^ q *
              (C_R * ((b - a) * rademacherMeanSqSet S_hi) ^ q *
                (1 / ((1 - q) *
                  Real.sqrt (Real.log (Real.log y) - Real.log (Real.log X)))) ^ q)) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul hmajq_le htail_le
              (integral_nonneg fun _ ↦ Real.rpow_nonneg
                (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _) q)
              (by positivity)) (by positivity)
      _ ≤ (1 / Real.log y) ^ q *
            ((9000 * cR₂ * Real.log X) ^ q *
              (C_R * ((b - a) * ((cR₂ / cR₁) * (Real.log y / Real.log X))) ^ q *
                (Real.sqrt 2 * (1 / ((1 - q) * Real.sqrt (Real.log (Real.log y))))) ^ q)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
            (by positivity)
          have h1q : 0 < 1 - q := sub_pos.mpr hq_hi
          refine mul_le_mul
            (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (mul_nonneg (sub_pos.mpr hab).le
                (rademacherMeanSqSet_pos hShi_p).le)
                (mul_le_mul_of_nonneg_left hratio (sub_pos.mpr hab).le) hq_pos.le)
              hCR_pos.le)
            (Real.rpow_le_rpow (by positivity) hsqrt_cmp hq_pos.le)
            (by positivity) (by positivity)
  refine hstep1.trans ?_
  have h1q : 0 < 1 - q := sub_pos.mpr hq_hi
  have hsplit : (1 / Real.log y) ^ q *
      ((9000 * cR₂ * Real.log X) ^ q *
        (C_R * ((b - a) * ((cR₂ / cR₁) * (Real.log y / Real.log X))) ^ q *
          (Real.sqrt 2 * (1 / ((1 - q) * Real.sqrt (Real.log (Real.log y))))) ^ q)) =
      ((9000 * cR₂) ^ q * (cR₂ / cR₁) ^ q * (Real.sqrt 2) ^ q * C_R) *
        (b - a) ^ q * (1 / ((1 - q) * Real.sqrt (Real.log (Real.log y)))) ^ q := by
    rw [Real.mul_rpow (by positivity : 0 ≤ 9000 * cR₂) hlogX_pos.le,
      Real.mul_rpow (sub_pos.mpr hab).le (by positivity),
      Real.mul_rpow (by positivity : 0 ≤ cR₂ / cR₁) (by positivity),
      Real.div_rpow hlogy_pos.le hlogX_pos.le,
      one_div (Real.log y), Real.inv_rpow hlogy_pos.le,
      Real.mul_rpow (by positivity : 0 ≤ Real.sqrt 2) (by positivity)]
    have hly : (Real.log y) ^ q ≠ 0 := (Real.rpow_pos_of_pos hlogy_pos q).ne'
    have hlX : (Real.log X) ^ q ≠ 0 := (Real.rpow_pos_of_pos hlogX_pos q).ne'
    field_simp [hly, hlX]
  rw [hsplit]
  have hC1 : (9000 * cR₂) ^ q ≤ max 1 (9000 * cR₂) := by
    calc (9000 * cR₂) ^ q ≤ (max 1 (9000 * cR₂)) ^ q :=
          Real.rpow_le_rpow (by positivity) (le_max_right _ _) hq_pos.le
      _ ≤ (max 1 (9000 * cR₂)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hq_le1
      _ = max 1 (9000 * cR₂) := Real.rpow_one _
  have hC2 : (cR₂ / cR₁) ^ q ≤ max 1 (cR₂ / cR₁) := by
    calc (cR₂ / cR₁) ^ q ≤ (max 1 (cR₂ / cR₁)) ^ q :=
          Real.rpow_le_rpow (by positivity) (le_max_right _ _) hq_pos.le
      _ ≤ (max 1 (cR₂ / cR₁)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hq_le1
      _ = max 1 (cR₂ / cR₁) := Real.rpow_one _
  have hC3 : (Real.sqrt 2) ^ q ≤ Real.sqrt 2 := by
    have hs2 : 1 ≤ Real.sqrt 2 := by rw [Real.le_sqrt zero_le_one (by norm_num)]; norm_num
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hs2 hq_le1
  have hC_tot : (9000 * cR₂) ^ q * (cR₂ / cR₁) ^ q * (Real.sqrt 2) ^ q * C_R ≤ C_sub := by
    have h12 : (9000 * cR₂) ^ q * (cR₂ / cR₁) ^ q ≤ max 1 (9000 * cR₂) * max 1 (cR₂ / cR₁) :=
      mul_le_mul hC1 hC2 (by positivity) (by positivity)
    have h123 : (9000 * cR₂) ^ q * (cR₂ / cR₁) ^ q * (Real.sqrt 2) ^ q ≤
        max 1 (9000 * cR₂) * max 1 (cR₂ / cR₁) * Real.sqrt 2 :=
      mul_le_mul h12 hC3 (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_right h123 hCR_pos.le
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC_tot (by positivity)) (by positivity)

/-! ### 3. High-`q` Large-`y` Steinhaus Moment Bound -/

/-- **Large-`y`, high-`q` Steinhaus critical-chaos moment bound:** there exist absolute constants
`C_St > 0` and `L_St ≥ 100` such that for every Steinhaus random multiplicative function `f`,
`y ≥ 16` with `log (log y) ≥ L_St`, `2 / 3 ≤ q < 1`, and `N : ℤ`, the `q`-th moment of
`puncturedLocalEulerEnergy f y N` is at most `C_St * (1 / ((1 - q) * √(log (log y)))) ^ q`. -/
theorem steinhaus_large_regime_moment :
    ∃ (C_St L_St : ℝ), 0 < C_St ∧ 100 ≤ L_St ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : ℕ → Ω → ℂ},
        IsSteinhausRandomMult μ f →
        ∀ {y q : ℝ}, 16 ≤ y → L_St ≤ Real.log (Real.log y) → 2 / 3 ≤ q → q < 1 →
        ∀ N : ℤ,
          ∫ ω, (puncturedLocalEulerEnergy f y N ω) ^ q ∂μ ≤
            C_St * (1 / ((1 - q) * Real.sqrt (Real.log (Real.log y)))) ^ q := by
  obtain ⟨C_S, Δ_S, hCS_pos, hΔS, htail_S⟩ := steinhaus_tail_interval_moment
  obtain ⟨cS₁, cS₂, hcS₁, hcS12, hmertS⟩ :=
    PaperLib.AnalyticNumberTheory.prod_primesLE_one_sub_inv_inv_bounds
  have hcS₂ : 0 < cS₂ := hcS₁.trans_le hcS12
  let X₀ : ℝ := Real.exp (Real.exp 2)
  have hX₀_pos : 0 < X₀ := Real.exp_pos _
  have hlogX₀ : Real.log X₀ = Real.exp 2 := Real.log_exp _
  have hloglogX₀ : Real.log (Real.log X₀) = 2 := by rw [hlogX₀, Real.log_exp]
  have hexp2_gt : (7 : ℝ) < Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_gt_d9]
  have hexp2_lt : Real.exp 2 < 8 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 : ℝ)]
  have hX₀_ge2 : 2 ≤ X₀ := by
    have : Real.log 2 < Real.log X₀ := by rw [hlogX₀]; linarith [Real.log_two_lt_d9]
    exact ((Real.log_lt_log_iff (by norm_num) hX₀_pos).mp this).le
  -- Deterministic upper bound on ‖steinhausProd f (primesLE ⌊X₀⌋₊) t ω‖ ^ 2
  let M_X₀ : ℝ := (∏ p ∈ Nat.primesLE ⌊X₀⌋₊, (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹) ^ 2
  have hMX₀_ge1 : 1 ≤ M_X₀ := by
    have hprod_ge1 : 1 ≤ ∏ p ∈ Nat.primesLE ⌊X₀⌋₊, (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ := by
      have hterm : ∀ p ∈ Nat.primesLE ⌊X₀⌋₊, 1 ≤ (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ := fun p hp ↦ by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
        have hsp : 1 < Real.sqrt (p : ℝ) := by rw [Real.lt_sqrt zero_le_one]; linarith
        have hinv_pos : 0 < (Real.sqrt (p : ℝ))⁻¹ := inv_pos.mpr (by linarith)
        have hinv_lt1 : (Real.sqrt (p : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsp
        exact (one_le_inv₀ (by linarith)).mpr (by linarith)
      revert hterm
      generalize Nat.primesLE ⌊X₀⌋₊ = S
      induction S using Finset.cons_induction with
      | empty => intro _; simp
      | cons a s ha ih =>
        intro hterm
        rw [Finset.prod_cons]
        exact one_le_mul_of_one_le_of_one_le (hterm a (Finset.mem_cons_self a s))
          (ih fun p hp ↦ hterm p (Finset.mem_cons_of_mem hp))
    nlinarith
  let L_St : ℝ := max 100 (4 * (2 + Δ_S))
  let C_St : ℝ := 8 * M_X₀ * max 1 (cS₂ / cS₁) * Real.sqrt 2 * C_S
  refine ⟨C_St, L_St, by positivity, le_max_left _ _,
    fun {Ω} _ {μ} {f} hS {y q} hy hL hq_lo hq_hi N ↦ ?_⟩
  have := hS.isProbabilityMeasure
  have hy1 : 1 ≤ y := by linarith
  have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith)
  have hL_ge100 : 100 ≤ Real.log (Real.log y) := (le_max_left _ _).trans hL
  have hL_ge4 : 4 * (2 + Δ_S) ≤ Real.log (Real.log y) := (le_max_right _ _).trans hL
  have hgap : Real.log (Real.log X₀) + Δ_S ≤ Real.log (Real.log y) := by
    rw [hloglogX₀]; linarith
  have hhalf : (1 / 2 : ℝ) * Real.log (Real.log y) ≤
      Real.log (Real.log y) - Real.log (Real.log X₀) := by
    rw [hloglogX₀]; linarith
  have hX₀_le_y : X₀ ≤ y := by
    have h1 : Real.log X₀ ≤ Real.log y := by
      have : Real.log (Real.log X₀) ≤ Real.log (Real.log y) := by rw [hloglogX₀]; linarith
      exact (Real.log_le_log_iff (by rw [hlogX₀]; positivity) hlogy_pos).mp this
    exact (Real.log_le_log_iff hX₀_pos (by linarith)).mp h1
  have hq_pos : 0 < q := by linarith
  have hq_le1 : q ≤ 1 := hq_hi.le
  -- Deterministic bound on low primes ≤ X₀
  set S_lo := Nat.primesLE ⌊X₀⌋₊
  set S_hi := primesBetween X₀ y
  have hdisj : Disjoint S_lo S_hi := disjoint_primesLE_primesBetween X₀ y
  have hunion : S_lo ∪ S_hi = Nat.primesLE ⌊y⌋₊ := primesLE_union_primesBetween hX₀_le_y
  have hShi_p : ∀ p ∈ S_hi, p.Prime := fun p hp ↦ primesBetween_prime hp
  have hlo_det : ∀ t ω, ‖steinhausProd f S_lo t ω‖ ^ 2 ≤ M_X₀ := fun t ω ↦ by
    have h1 : ‖steinhausProd f S_lo t ω‖ ≤
        ∏ p ∈ S_lo, (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ := by
      rw [steinhausProd_def, norm_prod]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun p hp ↦ ?_
      have hp_p := (Nat.mem_primesLE.mp hp).2
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_p.two_le
      have hsp : 1 < Real.sqrt (p : ℝ) := by rw [Real.lt_sqrt zero_le_one]; linarith
      have hterm : ‖f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))‖ =
          (Real.sqrt (p : ℝ))⁻¹ := by
        rw [norm_mul, hS.norm_prime hp_p ω, one_mul, norm_prime_cpow_half p hp_p t,
          Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
      have hlow : 1 - (Real.sqrt (p : ℝ))⁻¹ ≤
          ‖1 - f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))‖ := by
        have := norm_sub_norm_le (1 : ℂ)
          (f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))
        rw [norm_one, hterm] at this; exact this
      have hpos : 0 < 1 - (Real.sqrt (p : ℝ))⁻¹ :=
        sub_pos.mpr (inv_lt_one_of_one_lt₀ hsp)
      rw [norm_inv]
      exact inv_anti₀ hpos hlow
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  -- Split [N - 1/2, N + 1/2] into 8 subintervals of length 1/8
  let a_m : ℕ → ℝ := fun m ↦ ((N : ℝ) - 1 / 2) + (m : ℝ) * (1 / 8)
  let b_m : ℕ → ℝ := fun m ↦ ((N : ℝ) - 1 / 2) + ((m : ℝ) + 1) * (1 / 8)
  have hab_m : ∀ m, a_m m < b_m m := fun m ↦ by dsimp [a_m, b_m]; linarith
  have hlen_m : ∀ m, b_m m - a_m m = 1 / 8 := fun m ↦ by dsimp [a_m, b_m]; ring
  have hcov : Set.Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2) ⊆
      ⋃ m ∈ Finset.range 8, Set.Icc (a_m m) (b_m m) := fun t ht ↦ by
    rw [Set.mem_iUnion₂]
    by_cases htop : t = (N : ℝ) + 1 / 2
    · refine ⟨7, Finset.mem_range.mpr (by omega), ?_⟩
      dsimp [a_m, b_m]; constructor <;> linarith
    · have hlt : t < (N : ℝ) + 1 / 2 := lt_of_le_of_ne ht.2 htop
      set m := ⌊8 * (t - ((N : ℝ) - 1 / 2))⌋₊
      have hm_lt : m < 8 := (Nat.floor_lt (by linarith [ht.1])).mpr (by push_cast; linarith)
      refine ⟨m, Finset.mem_range.mpr hm_lt, ?_⟩
      have hfl_le : (m : ℝ) ≤ 8 * (t - ((N : ℝ) - 1 / 2)) :=
        Nat.floor_le (by linarith [ht.1])
      have hlt_fl : 8 * (t - ((N : ℝ) - 1 / 2)) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      dsimp [a_m, b_m]; constructor <;> linarith
  obtain ⟨hmeas_p, hint_p, hnn_p, hle_loc⟩ :=
    measurable_and_integrable_punctured hS.isRandomMultiplicative hy N
  -- Pointwise bound on puncturedLocalEulerEnergy^q by sum over the 8 subintervals
  have hpt_sum : ∀ ω, (puncturedLocalEulerEnergy f y N ω) ^ q ≤
      ∑ m ∈ Finset.range 8, ((1 / Real.log y) * M_X₀) ^ q *
        (∫ t in Set.Icc (a_m m) (b_m m), ‖steinhausProd f S_hi t ω‖ ^ 2) ^ q := fun ω ↦ by
    have hSp : ∀ p ∈ Nat.primesLE ⌊y⌋₊, p.Prime := fun p hp ↦ (Nat.mem_primesLE.mp hp).2
    obtain ⟨B_y, _, hbd_y⟩ := norm_steinhausProd_sq_bound hS hSp
    obtain ⟨B_hi, _, hbd_hi⟩ := norm_steinhausProd_sq_bound hS hShi_p
    have hFy_t : Measurable (fun t ↦ ‖steinhausProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2) := by
      have h := ((measurable_steinhausProd_coord (Nat.primesLE ⌊y⌋₊)).norm.pow_const 2).comp
        ((measurable_const (a := fun p : Nat.primesLE ⌊y⌋₊ ↦ f p.val ω)).prodMk measurable_id)
      convert h using 1; ext t; simp [steinhausProd_eq_coord]
    have hFhi_t : Measurable (fun t ↦ ‖steinhausProd f S_hi t ω‖ ^ 2) := by
      have h := ((measurable_steinhausProd_coord S_hi).norm.pow_const 2).comp
        ((measurable_const (a := fun p : S_hi ↦ f p.val ω)).prodMk measurable_id)
      convert h using 1; ext t; simp [steinhausProd_eq_coord]
    have hint_Icc_y : ∀ u v : ℝ,
        IntegrableOn (fun t ↦ ‖steinhausProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2) (Set.Icc u v) :=
      fun u v ↦ by
        have : IsFiniteMeasure (volume.restrict (Set.Icc u v)) :=
          ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
        exact Integrable.of_bound hFy_t.aestronglyMeasurable B_y (Eventually.of_forall fun t ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hbd_y ω t)
    have hint_Icc_hi : ∀ m,
        IntegrableOn (fun t ↦ ‖steinhausProd f S_hi t ω‖ ^ 2) (Set.Icc (a_m m) (b_m m)) :=
      fun m ↦ by
        have : IsFiniteMeasure (volume.restrict (Set.Icc (a_m m) (b_m m))) :=
          ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
        exact Integrable.of_bound hFhi_t.aestronglyMeasurable B_hi (Eventually.of_forall fun t ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hbd_hi ω t)
    have hloc_le : puncturedLocalEulerEnergy f y N ω ≤
        ∑ m ∈ Finset.range 8, ((1 / Real.log y) * M_X₀) *
          ∫ t in Set.Icc (a_m m) (b_m m), ‖steinhausProd f S_hi t ω‖ ^ 2 := by
      refine (hle_loc ω).trans ?_
      rw [localEulerEnergy_def]
      have h1 : ∫ t in Set.Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2),
          ‖eulerProd f y ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω‖ ^ 2 =
          ∫ t in Set.Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2),
            ‖steinhausProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2 :=
        setIntegral_congr_fun measurableSet_Icc fun t _ ↦ by
          rw [steinhausProd_eq_eulerProd hS hy1]
      rw [h1]
      have h2 := setIntegral_le_sum_Icc (Finset.range 8)
        (g := fun t ↦ ‖steinhausProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2)
        (fun _ ↦ sq_nonneg _) measurableSet_Icc (hint_Icc_y _ _)
        (fun m _ ↦ hint_Icc_y (a_m m) (b_m m)) hcov
      calc (1 / Real.log y) * ∫ t in Set.Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2),
            ‖steinhausProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2
          ≤ (1 / Real.log y) * ∑ m ∈ Finset.range 8,
              ∫ t in Set.Icc (a_m m) (b_m m), ‖steinhausProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2 :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = ∑ m ∈ Finset.range 8, (1 / Real.log y) *
              ∫ t in Set.Icc (a_m m) (b_m m), ‖steinhausProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2 :=
            Finset.mul_sum _ _ _
        _ ≤ ∑ m ∈ Finset.range 8, ((1 / Real.log y) * M_X₀) *
              ∫ t in Set.Icc (a_m m) (b_m m), ‖steinhausProd f S_hi t ω‖ ^ 2 := by
            refine Finset.sum_le_sum fun m _ ↦ ?_
            rw [mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← integral_const_mul]
            refine setIntegral_mono_on (hint_Icc_y (a_m m) (b_m m))
              ((hint_Icc_hi m).const_mul M_X₀) measurableSet_Icc fun t _ ↦ ?_
            rw [← hunion, steinhausProd_union f hdisj, norm_mul, mul_pow]
            exact mul_le_mul_of_nonneg_right (hlo_det t ω) (sq_nonneg _)
    calc (puncturedLocalEulerEnergy f y N ω) ^ q
        ≤ (∑ m ∈ Finset.range 8, ((1 / Real.log y) * M_X₀) *
            ∫ t in Set.Icc (a_m m) (b_m m), ‖steinhausProd f S_hi t ω‖ ^ 2) ^ q :=
          Real.rpow_le_rpow (hnn_p ω) hloc_le hq_pos.le
      _ ≤ ∑ m ∈ Finset.range 8, (((1 / Real.log y) * M_X₀) *
            ∫ t in Set.Icc (a_m m) (b_m m), ‖steinhausProd f S_hi t ω‖ ^ 2) ^ q :=
          rpow_sum_le_sum_rpow (Finset.range 8) (fun m _ ↦ mul_nonneg (by positivity)
            (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)) hq_pos hq_le1
      _ = ∑ m ∈ Finset.range 8, ((1 / Real.log y) * M_X₀) ^ q *
            (∫ t in Set.Icc (a_m m) (b_m m), ‖steinhausProd f S_hi t ω‖ ^ 2) ^ q := by
          refine Finset.sum_congr rfl fun m _ ↦
            Real.mul_rpow (by positivity)
              (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)
  -- Integrate termwise and apply steinhaus_tail_interval_moment to each subinterval
  have hint_m : ∀ m ∈ Finset.range 8, Integrable (fun ω ↦ ((1 / Real.log y) * M_X₀) ^ q *
      (∫ t in Set.Icc (a_m m) (b_m m), ‖steinhausProd f S_hi t ω‖ ^ 2) ^ q) μ := fun m _ ↦ by
    obtain ⟨B_hi, _, hbd_hi⟩ := norm_steinhausProd_sq_bound hS hShi_p
    have hFhi : Measurable (Function.uncurry fun ω (t : ℝ) ↦
        ‖steinhausProd f S_hi t ω‖ ^ 2) := by
      have h := ((measurable_steinhausProd_coord S_hi).norm.pow_const 2).comp
        ((Measurable.of_eval fun p : S_hi ↦
          (hS.measurable p.val).comp measurable_fst).prodMk measurable_snd)
      convert h using 1; ext ⟨ω, t⟩; simp [steinhausProd_eq_coord]
    have hm : Measurable (fun ω ↦ (∫ t in Set.Icc (a_m m) (b_m m),
        ‖steinhausProd f S_hi t ω‖ ^ 2) ^ q) :=
      (measurable_setIntegral_Icc_of_joint hFhi _ _).pow_const q
    have hvol : volume.real (Set.Icc (a_m m) (b_m m)) = 1 / 8 := by
      rw [Measure.real, Real.volume_Icc, hlen_m m, ENNReal.toReal_ofReal (by norm_num)]
    refine Integrable.const_mul ?_ (((1 / Real.log y) * M_X₀) ^ q)
    refine Integrable.of_bound hm.aestronglyMeasurable (((1 / 8 : ℝ) * B_hi) ^ q)
      (Eventually.of_forall fun ω ↦ ?_)
    have hnn : 0 ≤ ∫ t in Set.Icc (a_m m) (b_m m), ‖steinhausProd f S_hi t ω‖ ^ 2 :=
      setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn q)]
    refine Real.rpow_le_rpow hnn ?_ hq_pos.le
    have : IsFiniteMeasure (volume.restrict (Set.Icc (a_m m) (b_m m))) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
    have ht_int : IntegrableOn (fun t ↦ ‖steinhausProd f S_hi t ω‖ ^ 2)
        (Set.Icc (a_m m) (b_m m)) :=
      Integrable.of_bound
        ((hFhi.comp ((measurable_const (a := ω)).prodMk measurable_id)).aestronglyMeasurable) B_hi
        (Eventually.of_forall fun t ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hbd_hi ω t)
    calc ∫ t in Set.Icc (a_m m) (b_m m), ‖steinhausProd f S_hi t ω‖ ^ 2
        ≤ ∫ _t in Set.Icc (a_m m) (b_m m), B_hi :=
          setIntegral_mono_on ht_int
            (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
            measurableSet_Icc fun t _ ↦ hbd_hi ω t
      _ = (1 / 8 : ℝ) * B_hi := by rw [setIntegral_const, smul_eq_mul, hvol]
  have hint_nn : 0 ≤ ∫ ω, puncturedLocalEulerEnergy f y N ω ∂μ := integral_nonneg hnn_p
  obtain ⟨hq_int, _⟩ := jensen_rpow_le hmeas_p hnn_p hint_p hq_pos.le hq_le1
    (by linarith : 0 < 1 + ∫ ω, puncturedLocalEulerEnergy f y N ω ∂μ) (by linarith)
  have hterm_le : ∀ m ∈ Finset.range 8,
      ((1 / Real.log y) * M_X₀) ^ q *
        (∫ ω, (∫ t in Set.Icc (a_m m) (b_m m), ‖steinhausProd f S_hi t ω‖ ^ 2) ^ q ∂μ) ≤
      (M_X₀ * max 1 (cS₂ / cS₁) * Real.sqrt 2 * C_S) *
        (1 / ((1 - q) * Real.sqrt (Real.log (Real.log y)))) ^ q := fun m _ ↦ by
    have hlen_ok : (b_m m - a_m m) * Real.log X₀ ≤ 1 := by
      rw [hlen_m m, hlogX₀]; linarith
    have ht := htail_S hS hX₀_pos hlogX₀.ge hy1 (hab_m m) hlen_ok hgap hq_lo hq_hi
    have hratio := steinhaus_meanSq_ratio_le hcS₁ hcS₂ hmertS hX₀_ge2 hX₀_le_y
    have hlen_le1 : b_m m - a_m m ≤ 1 := by rw [hlen_m m]; norm_num
    have hlogX₀_ge1 : 1 ≤ Real.log X₀ := by rw [hlogX₀]; linarith
    have hM_le : (b_m m - a_m m) * steinhausMeanSqSet S_hi ≤ (cS₂ / cS₁) * Real.log y := by
      calc (b_m m - a_m m) * steinhausMeanSqSet S_hi
          ≤ 1 * ((cS₂ / cS₁) * (Real.log y / Real.log X₀)) :=
            mul_le_mul hlen_le1 hratio (steinhausMeanSqSet_pos hShi_p).le zero_le_one
        _ ≤ (cS₂ / cS₁) * (Real.log y / 1) := by
            rw [one_mul]
            exact mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left hlogy_pos.le zero_lt_one hlogX₀_ge1) (by positivity)
        _ = (cS₂ / cS₁) * Real.log y := by rw [div_one]
    have h1q : 0 < 1 - q := sub_pos.mpr hq_hi
    have hloglogy_pos : 0 < Real.log (Real.log y) := by linarith
    have hsqrt_cmp : 1 / ((1 - q) * Real.sqrt (Real.log (Real.log y) - Real.log (Real.log X₀))) ≤
        Real.sqrt 2 * (1 / ((1 - q) * Real.sqrt (Real.log (Real.log y)))) := by
      have hsq : Real.sqrt (Real.log (Real.log y)) / Real.sqrt 2 ≤
          Real.sqrt (Real.log (Real.log y) - Real.log (Real.log X₀)) := by
        rw [← Real.sqrt_div hloglogy_pos.le]; exact Real.sqrt_le_sqrt (by linarith)
      rw [show Real.sqrt 2 * (1 / ((1 - q) * Real.sqrt (Real.log (Real.log y)))) =
          1 / ((1 - q) * (Real.sqrt (Real.log (Real.log y)) / Real.sqrt 2)) by
        have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        have hsy : Real.sqrt (Real.log (Real.log y)) ≠ 0 := (Real.sqrt_pos.mpr hloglogy_pos).ne'
        field_simp [h1q.ne', hs2, hsy]]
      exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hsq h1q.le)
    calc ((1 / Real.log y) * M_X₀) ^ q *
            (∫ ω, (∫ t in Set.Icc (a_m m) (b_m m), ‖steinhausProd f S_hi t ω‖ ^ 2) ^ q ∂μ)
        ≤ ((1 / Real.log y) * M_X₀) ^ q *
            (C_S * ((b_m m - a_m m) * steinhausMeanSqSet S_hi) ^ q *
              (1 / ((1 - q) * Real.sqrt (Real.log (Real.log y) - Real.log (Real.log X₀)))) ^ q) :=
          mul_le_mul_of_nonneg_left ht (by positivity)
      _ ≤ ((1 / Real.log y) * M_X₀) ^ q *
            (C_S * ((cS₂ / cS₁) * Real.log y) ^ q *
              (Real.sqrt 2 * (1 / ((1 - q) * Real.sqrt (Real.log (Real.log y))))) ^ q) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine mul_le_mul
            (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (mul_nonneg (sub_pos.mpr (hab_m m)).le
                (steinhausMeanSqSet_pos hShi_p).le) hM_le hq_pos.le) hCS_pos.le)
            (Real.rpow_le_rpow (by positivity) hsqrt_cmp hq_pos.le)
            (by positivity) (by positivity)
      _ = (M_X₀ ^ q * (cS₂ / cS₁) ^ q * (Real.sqrt 2) ^ q * C_S) *
            (1 / ((1 - q) * Real.sqrt (Real.log (Real.log y)))) ^ q := by
          rw [Real.mul_rpow (by positivity : 0 ≤ 1 / Real.log y) (by linarith),
            one_div (Real.log y), Real.inv_rpow hlogy_pos.le,
            Real.mul_rpow (by positivity : 0 ≤ cS₂ / cS₁) hlogy_pos.le,
            Real.mul_rpow (by positivity : 0 ≤ Real.sqrt 2) (by positivity)]
          have hly : (Real.log y) ^ q ≠ 0 := (Real.rpow_pos_of_pos hlogy_pos q).ne'
          field_simp [hly]
      _ ≤ (M_X₀ * max 1 (cS₂ / cS₁) * Real.sqrt 2 * C_S) *
            (1 / ((1 - q) * Real.sqrt (Real.log (Real.log y)))) ^ q := by
          have h1 : M_X₀ ^ q ≤ M_X₀ := by
            simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hMX₀_ge1 hq_le1
          have h2 : (cS₂ / cS₁) ^ q ≤ max 1 (cS₂ / cS₁) := by
            calc (cS₂ / cS₁) ^ q ≤ (max 1 (cS₂ / cS₁)) ^ q :=
                  Real.rpow_le_rpow (by positivity) (le_max_right _ _) hq_pos.le
              _ ≤ (max 1 (cS₂ / cS₁)) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hq_le1
              _ = max 1 (cS₂ / cS₁) := Real.rpow_one _
          have h3 : (Real.sqrt 2) ^ q ≤ Real.sqrt 2 := by
            have hs2 : 1 ≤ Real.sqrt 2 := by
              rw [Real.le_sqrt zero_le_one (by norm_num)]; norm_num
            simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hs2 hq_le1
          have h12 : M_X₀ ^ q * (cS₂ / cS₁) ^ q ≤ M_X₀ * max 1 (cS₂ / cS₁) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
          have h123 : M_X₀ ^ q * (cS₂ / cS₁) ^ q * (Real.sqrt 2) ^ q ≤
              M_X₀ * max 1 (cS₂ / cS₁) * Real.sqrt 2 :=
            mul_le_mul h12 h3 (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h123 hCS_pos.le) (by positivity)
  calc ∫ ω, (puncturedLocalEulerEnergy f y N ω) ^ q ∂μ
      ≤ ∫ ω, ∑ m ∈ Finset.range 8, ((1 / Real.log y) * M_X₀) ^ q *
          (∫ t in Set.Icc (a_m m) (b_m m), ‖steinhausProd f S_hi t ω‖ ^ 2) ^ q ∂μ :=
        integral_mono hq_int (integrable_finsetSum _ hint_m) hpt_sum
    _ = ∑ m ∈ Finset.range 8, ((1 / Real.log y) * M_X₀) ^ q *
          (∫ ω, (∫ t in Set.Icc (a_m m) (b_m m), ‖steinhausProd f S_hi t ω‖ ^ 2) ^ q ∂μ) := by
        rw [integral_finsetSum _ hint_m]
        refine Finset.sum_congr rfl fun m _ ↦ integral_const_mul _ _
    _ ≤ ∑ _m ∈ Finset.range 8, (M_X₀ * max 1 (cS₂ / cS₁) * Real.sqrt 2 * C_S) *
          (1 / ((1 - q) * Real.sqrt (Real.log (Real.log y)))) ^ q :=
        Finset.sum_le_sum hterm_le
    _ = C_St * (1 / ((1 - q) * Real.sqrt (Real.log (Real.log y)))) ^ q := by
        simp [C_St]; ring

end PaperLib.RandomMultiplicative

end

end
