module

public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import TauCeti.Probability.GeneratingFunction

import Mathlib.Probability.Moments.MGFAnalytic

/-!
# Bell Distribution: Dobiński Formula, Generating Functions, and Moments

Develops the combinatorial series identities of the Bell numbers and the foundational measure,
generating-function, and moment API of the one-parameter Bell distribution on `ℕ` (Castellares,
Ferrari, and Lemonte, *Applied Mathematical Modelling* 56, 2018, 172–185; Dobiński, 1877), built
on `Nat.bell`, `PMF`, `MeasureTheory.Measure`, and `TauCeti.Probability.pgf`.

## Main declarations

- **Bell numbers, Dobiński's formula, and exponential generating function**:
  `ProbabilityTheory.nat_bell_pos`,
  `ProbabilityTheory.summable_natCast_pow_div_factorial`,
  `ProbabilityTheory.dobinski_bell`,
  `ProbabilityTheory.integral_natCast_pow_poissonMeasure_one`,
  `ProbabilityTheory.hasSum_bell_div_factorial_mul_pow`.
- **Bell probability mass function and measure**:
  `ProbabilityTheory.bellPMF`, `ProbabilityTheory.bellPMF_def`,
  `ProbabilityTheory.bellPMF_apply`, `ProbabilityTheory.bellPMF_zero`,
  `ProbabilityTheory.bellMeasure`, `ProbabilityTheory.bellMeasure_def`,
  `ProbabilityTheory.isProbabilityMeasure_bellMeasure`,
  `ProbabilityTheory.bellMeasure_zero`, `ProbabilityTheory.bellMeasure_singleton`,
  `ProbabilityTheory.bellMeasure_real_singleton`,
  `ProbabilityTheory.bellMeasure_real_singleton_pos`,
  `ProbabilityTheory.bellMeasure_singleton_ne_zero_iff`,
  `ProbabilityTheory.measurable_bellMeasure`.
- **Probability- and moment-generating functions and integrability**:
  `ProbabilityTheory.hasSum_bellMeasure_mul_pow`,
  `ProbabilityTheory.integrable_pow_bellMeasure`,
  `ProbabilityTheory.pgf_id_bellMeasure`,
  `ProbabilityTheory.integrable_exp_mul_natCast_bellMeasure`,
  `ProbabilityTheory.integrableExpSet_id_map_cast_bellMeasure`,
  `ProbabilityTheory.memLp_id_map_cast_bellMeasure`,
  `ProbabilityTheory.memLp_natCast_bellMeasure`,
  `ProbabilityTheory.mgf_id_map_cast_bellMeasure`,
  `ProbabilityTheory.cgf_id_map_cast_bellMeasure`.
- **Moments, variance, and strict overdispersion**:
  `ProbabilityTheory.integral_natCast_bellMeasure`,
  `ProbabilityTheory.integral_sq_natCast_bellMeasure`,
  `ProbabilityTheory.variance_natCast_bellMeasure`,
  `ProbabilityTheory.integral_lt_variance_bellMeasure`,
  `ProbabilityTheory.variance_div_integral_bellMeasure`.

## References

* Ying Wang, Shuang Chen, Lianyong Qian, *Bell-INGARCH Model*, arXiv:2311.11352 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory Real
open scoped ENNReal NNReal Nat

namespace ProbabilityTheory

/-! ### 1. Positivity, Dobiński's formula, and exponential generating function -/

/-- Every Bell number `n.bell` is strictly positive. -/
theorem nat_bell_pos (n : ℕ) : 0 < n.bell := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | n
    · simp
    · rw [Nat.bell_succ]
      have hle : n.bell ≤ ∑ i ≤ n, n.choose i * (n - i).bell := by
        simpa using Finset.single_le_sum (f := fun i ↦ n.choose i * (n - i).bell)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Iic.mpr (Nat.zero_le n))
      exact lt_of_lt_of_le (ih n (Nat.lt_succ_self n)) hle

private lemma hasSum_natCast_pow_div_factorial (n : ℕ) :
    HasSum (fun k : ℕ ↦ (k : ℝ) ^ n / (k ! : ℝ)) (Real.exp 1 * (n.bell : ℝ)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | n
    · convert NormedSpace.expSeries_div_hasSum_exp (1 : ℝ) using 1
      · ext k
        simp
      · simp [Real.exp_eq_exp_ℝ]
    · rw [← hasSum_nat_add_iff' 1]
      simp only [Finset.sum_range_one, Nat.cast_zero, zero_pow (Nat.succ_ne_zero n),
        Nat.factorial_zero, Nat.cast_one, zero_div, sub_zero]
      have hterm (k : ℕ) :
          (((k + 1 : ℕ) : ℝ) ^ (n + 1) / ((k + 1) ! : ℝ)) =
            ∑ i ≤ n, (n.choose i : ℝ) * ((k : ℝ) ^ (n - i) / (k ! : ℝ)) := by
        have hfac : (((k + 1) ! : ℕ) : ℝ) = ((k : ℝ) + 1) * (k ! : ℝ) := by
          rw [Nat.factorial_succ]
          push_cast
          ring
        have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
        have hstep : (((k + 1 : ℕ) : ℝ) ^ (n + 1) / ((k + 1) ! : ℝ)) =
            ((k : ℝ) + 1) ^ n / (k ! : ℝ) := by
          rw [Nat.cast_add, Nat.cast_one, pow_succ, hfac]
          field_simp [hk1]
        rw [hstep, add_comm (k : ℝ) 1, add_pow, Nat.range_succ_eq_Iic, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [one_pow, one_mul]
        ring
      simp_rw [hterm]
      have hsum := hasSum_sum (s := Finset.Iic n) fun i _ ↦
        (ih (n - i) (Nat.lt_succ_of_le (Nat.sub_le n i))).mul_left (n.choose i : ℝ)
      convert hsum using 1
      rw [Nat.bell_succ, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      push_cast
      ring

/-- The Dobiński series `∑ k, k ^ n / k!` is summable for every `n : ℕ`. -/
theorem summable_natCast_pow_div_factorial (n : ℕ) :
    Summable (fun k : ℕ ↦ (k : ℝ) ^ n / (k ! : ℝ)) :=
  (hasSum_natCast_pow_div_factorial n).summable

/-- **Dobiński's formula** (1877): `e⁻¹ ∑_{k=0}^∞ k^n / k! = B_n` for every `n : ℕ`. -/
theorem dobinski_bell (n : ℕ) :
    Real.exp (-1) * ∑' k : ℕ, (k : ℝ) ^ n / (k ! : ℝ) = (n.bell : ℝ) := by
  rw [(hasSum_natCast_pow_div_factorial n).tsum_eq, ← mul_assoc, ← Real.exp_add]
  simp

/-- The `n`-th raw moment of the unit-rate Poisson law `poissonMeasure 1` equals `n.bell`. -/
theorem integral_natCast_pow_poissonMeasure_one (n : ℕ) :
    ∫ k : ℕ, (k : ℝ) ^ n ∂poissonMeasure 1 = (n.bell : ℝ) := by
  rw [integral_poissonMeasure 1]
  have hcongr :
      (fun k : ℕ ↦ (Real.exp (-(1 : ℝ≥0)) * (1 : ℝ≥0) ^ k / (k ! : ℝ)) • (k : ℝ) ^ n) =
        fun k : ℕ ↦ Real.exp (-1) * ((k : ℝ) ^ n / (k ! : ℝ)) := by
    ext k
    simp only [NNReal.coe_one, one_pow, mul_one, smul_eq_mul]
    ring
  rw [hcongr, tsum_mul_left, dobinski_bell]

/-- **Exponential generating function of the Bell numbers**: for every `x : ℝ`,
`∑_{n=0}^∞ (B_n / n!) x^n = exp (exp x - 1)`. -/
theorem hasSum_bell_div_factorial_mul_pow (x : ℝ) :
    HasSum (fun n : ℕ ↦ (n.bell : ℝ) / (n ! : ℝ) * x ^ n) (Real.exp (Real.exp x - 1)) := by
  let F : ℕ × ℕ → ℝ := fun p ↦
    Real.exp (-1) / (p.1 ! : ℝ) * (((p.1 : ℝ) * x) ^ p.2 / (p.2 ! : ℝ))
  have hnorm_row (k : ℕ) :
      HasSum (fun n : ℕ ↦ ‖F (k, n)‖)
        (Real.exp (-1) * (Real.exp |x| ^ k / (k ! : ℝ))) := by
    have hexp := (NormedSpace.expSeries_div_hasSum_exp ((k : ℝ) * |x|)).mul_left
      (Real.exp (-1) / (k ! : ℝ))
    convert hexp using 1
    · ext n
      simp only [F, norm_mul, norm_div, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        abs_pow, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
      have hfac : |(n ! : ℝ)| = (n ! : ℝ) := abs_of_nonneg (by positivity)
      have hkfac : |(k ! : ℝ)| = (k ! : ℝ) := abs_of_nonneg (by positivity)
      rw [hfac, hkfac]
    · rw [← Real.exp_eq_exp_ℝ, exp_natCast_mul]
      ring
  have hF_norm_summable : Summable (fun p : ℕ × ℕ ↦ ‖F p‖) := by
    rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    refine ⟨fun k ↦ (hnorm_row k).summable, ?_⟩
    simp_rw [fun k ↦ (hnorm_row k).tsum_eq]
    exact ((NormedSpace.expSeries_div_hasSum_exp (Real.exp |x|)).mul_left
      (Real.exp (-1))).summable
  have hF_summable : Summable F := Summable.of_norm hF_norm_summable
  have hrow_k (k : ℕ) :
      HasSum (fun n : ℕ ↦ F (k, n)) (Real.exp (-1) * (Real.exp x ^ k / (k ! : ℝ))) := by
    convert (NormedSpace.expSeries_div_hasSum_exp ((k : ℝ) * x)).mul_left
        (Real.exp (-1) / (k ! : ℝ)) using 1
    · rw [← Real.exp_eq_exp_ℝ, exp_natCast_mul]
      ring
  have htotal_k :
      HasSum (fun k : ℕ ↦ Real.exp (-1) * (Real.exp x ^ k / (k ! : ℝ)))
        (Real.exp (Real.exp x - 1)) := by
    convert (NormedSpace.expSeries_div_hasSum_exp (Real.exp x)).mul_left (Real.exp (-1)) using 1
    rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add]
    ring_nf
  have hF_hasSum : HasSum F (Real.exp (Real.exp x - 1)) := by
    have hF_sum := hF_summable.hasSum
    have hfib := hF_sum.prod_fiberwise hrow_k
    rwa [hfib.unique htotal_k] at hF_sum
  have hswap : HasSum (fun p : ℕ × ℕ ↦ F p.swap) (Real.exp (Real.exp x - 1)) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hF_hasSum
  refine hswap.prod_fiberwise fun n ↦ ?_
  have hdob := ((hasSum_natCast_pow_div_factorial n).mul_left (Real.exp (-1))).mul_right
    (x ^ n / (n ! : ℝ))
  convert hdob using 1
  · ext k
    simp only [F, Prod.swap_prod_mk, mul_pow]
    ring
  · rw [← mul_assoc (Real.exp (-1)), ← Real.exp_add]
    simp only [neg_add_cancel, Real.exp_zero, one_mul]
    ring

/-! ### 2. Bell probability mass function and measure -/

/-- The Bell probability mass function with parameter `θ : ℝ≥0` on `ℕ`, assigning mass
`θ ^ z * exp (1 - exp θ) * z.bell / z!` to `z : ℕ`. -/
def bellPMF (θ : ℝ≥0) : PMF ℕ :=
  ⟨fun z ↦ ENNReal.ofReal
      ((θ : ℝ) ^ z * Real.exp (1 - Real.exp (θ : ℝ)) * (z.bell : ℝ) / (z ! : ℝ)),
    by
      have hreal : HasSum
          (fun z : ℕ ↦
            (θ : ℝ) ^ z * Real.exp (1 - Real.exp (θ : ℝ)) * (z.bell : ℝ) / (z ! : ℝ)) 1 := by
        convert (hasSum_bell_div_factorial_mul_pow (θ : ℝ)).mul_left
            (Real.exp (1 - Real.exp (θ : ℝ))) using 1
        · ext z
          ring
        · rw [← Real.exp_add]
          ring_nf
          exact Real.exp_zero.symm
      rw [CompleteLattice.summable.hasSum_iff,
        ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hreal.summable,
        hreal.tsum_eq, ENNReal.ofReal_one]⟩

/-- Defining function representation of `ProbabilityTheory.bellPMF`. -/
theorem bellPMF_def (θ : ℝ≥0) :
    ⇑(bellPMF θ) = fun z ↦ ENNReal.ofReal
      ((θ : ℝ) ^ z * Real.exp (1 - Real.exp (θ : ℝ)) * (z.bell : ℝ) / (z ! : ℝ)) := rfl

/-- Evaluation of `ProbabilityTheory.bellPMF` at `z : ℕ`. -/
@[simp, grind =]
theorem bellPMF_apply (θ : ℝ≥0) (z : ℕ) :
    bellPMF θ z = ENNReal.ofReal
      ((θ : ℝ) ^ z * Real.exp (1 - Real.exp (θ : ℝ)) * (z.bell : ℝ) / (z ! : ℝ)) := rfl

/-- At parameter zero, `bellPMF 0` is the point-mass PMF at `0`. -/
@[simp]
theorem bellPMF_zero : bellPMF 0 = PMF.pure 0 := by
  ext z
  cases z <;> simp

/-- The Bell probability measure on `ℕ` with parameter `θ : ℝ≥0`. -/
def bellMeasure (θ : ℝ≥0) : Measure ℕ := (bellPMF θ).toMeasure

/-- Defining equation for `ProbabilityTheory.bellMeasure`. -/
theorem bellMeasure_def (θ : ℝ≥0) : bellMeasure θ = (bellPMF θ).toMeasure := rfl

/-- Every `bellMeasure θ` is a probability measure on `ℕ`. -/
instance isProbabilityMeasure_bellMeasure (θ : ℝ≥0) :
    IsProbabilityMeasure (bellMeasure θ) := by
  rw [bellMeasure_def]
  infer_instance

/-- At parameter zero, `bellMeasure 0` is the Dirac measure at `0`. -/
@[simp]
theorem bellMeasure_zero : bellMeasure 0 = Measure.dirac 0 := by
  rw [bellMeasure_def, bellPMF_zero, PMF.toMeasure_pure]

/-- Singleton `ℝ≥0∞`-mass of `bellMeasure θ` at `z : ℕ`. -/
@[simp]
theorem bellMeasure_singleton (θ : ℝ≥0) (z : ℕ) :
    bellMeasure θ {z} = ENNReal.ofReal
      ((θ : ℝ) ^ z * Real.exp (1 - Real.exp (θ : ℝ)) * (z.bell : ℝ) / (z ! : ℝ)) := by
  rw [bellMeasure_def, (bellPMF θ).toMeasure_apply_singleton z (measurableSet_singleton z),
    bellPMF_apply]

/-- Singleton real mass of `bellMeasure θ` at `z : ℕ`. -/
@[simp, grind =]
theorem bellMeasure_real_singleton (θ : ℝ≥0) (z : ℕ) :
    (bellMeasure θ).real {z} =
      (θ : ℝ) ^ z * Real.exp (1 - Real.exp (θ : ℝ)) * (z.bell : ℝ) / (z ! : ℝ) := by
  rw [measureReal_def, bellMeasure_singleton, ENNReal.toReal_ofReal (by positivity)]

/-- For `0 < θ`, every singleton `{z}` has strictly positive real mass under `bellMeasure θ`. -/
theorem bellMeasure_real_singleton_pos {θ : ℝ≥0} (hθ : 0 < θ) (z : ℕ) :
    0 < (bellMeasure θ).real {z} := by
  rw [bellMeasure_real_singleton]
  have hbell : 0 < z.bell := nat_bell_pos z
  positivity

/-- A singleton `{z}` has nonzero `bellMeasure θ` mass iff `θ ≠ 0` or `z = 0`. -/
theorem bellMeasure_singleton_ne_zero_iff (θ : ℝ≥0) (z : ℕ) :
    bellMeasure θ {z} ≠ 0 ↔ θ ≠ 0 ∨ z = 0 := by
  by_cases hθ : θ = 0
  · subst hθ
    cases z <;> simp [bellMeasure_zero]
  · refine ⟨fun _ ↦ Or.inl hθ, fun _ ↦ ?_⟩
    rw [bellMeasure_singleton, ENNReal.ofReal_ne_zero_iff]
    have hθ_pos : 0 < θ := pos_iff_ne_zero.mpr hθ
    have hbell : 0 < z.bell := nat_bell_pos z
    positivity

/-- The Bell measure family `θ ↦ bellMeasure θ` is Giry-measurable. -/
@[fun_prop]
theorem measurable_bellMeasure : Measurable bellMeasure := by
  refine Measure.measurable_measure.mpr fun s _ ↦ ?_
  have heq (θ : ℝ≥0) : bellMeasure θ s = ∑' z : ℕ, s.indicator (bellPMF θ) z :=
    (bellPMF θ).toMeasure_apply_eq_tsum s
  simp_rw [heq]
  refine Measurable.tsum fun z ↦ ?_
  by_cases hz : z ∈ s
  · simp only [Set.indicator_of_mem hz, bellPMF_apply]
    fun_prop
  · simp only [Set.indicator_of_notMem hz]
    exact measurable_const

/-! ### 3. Generating functions and exponential moments -/

/-- Weighted power series for `bellMeasure θ`: `∑ z, (bellMeasure θ).real {z} * s ^ z` sums to
`exp (exp (s * θ) - exp θ)` for every `s : ℝ`. -/
theorem hasSum_bellMeasure_mul_pow (θ : ℝ≥0) (s : ℝ) :
    HasSum (fun z : ℕ ↦ (bellMeasure θ).real {z} * s ^ z)
      (Real.exp (Real.exp (s * θ) - Real.exp θ)) := by
  simp_rw [bellMeasure_real_singleton]
  convert (hasSum_bell_div_factorial_mul_pow (s * (θ : ℝ))).mul_left
      (Real.exp (1 - Real.exp (θ : ℝ))) using 1
  · ext z
    rw [mul_pow]
    ring
  · rw [← Real.exp_add]
    ring_nf

/-- Every monomial `z ↦ s ^ z` (`s : ℝ`) is integrable under `bellMeasure θ`. -/
theorem integrable_pow_bellMeasure (θ : ℝ≥0) (s : ℝ) :
    Integrable (fun z : ℕ ↦ s ^ z) (bellMeasure θ) := by
  refine ⟨.of_discrete, ?_⟩
  rw [hasFiniteIntegral_iff_norm, lintegral_countable']
  have hsum : Summable (fun z : ℕ ↦ (bellMeasure θ).real {z} * |s| ^ z) :=
    (hasSum_bellMeasure_mul_pow θ |s|).summable
  have hterm (z : ℕ) :
      ENNReal.ofReal ‖s ^ z‖ * bellMeasure θ {z} =
        ENNReal.ofReal ((bellMeasure θ).real {z} * |s| ^ z) := by
    rw [← ofReal_measureReal (measure_ne_top (bellMeasure θ) {z}), Real.norm_eq_abs, abs_pow,
      ← ENNReal.ofReal_mul (by positivity), mul_comm]
  simp_rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum]
  exact ENNReal.ofReal_lt_top

/-- Probability-generating function of `bellMeasure θ` on all of `ℝ`. -/
@[simp, grind =]
theorem pgf_id_bellMeasure (θ : ℝ≥0) (s : ℝ) :
    TauCeti.Probability.pgf id (bellMeasure θ) s =
      Real.exp (Real.exp (s * θ) - Real.exp θ) :=
  (TauCeti.Probability.hasSum_pgf_of_integrable (bellMeasure θ)
    (integrable_pow_bellMeasure θ s)).unique (hasSum_bellMeasure_mul_pow θ s)

/-- Every real exponential moment `z ↦ exp (t * z)` is integrable under `bellMeasure θ`. -/
theorem integrable_exp_mul_natCast_bellMeasure (θ : ℝ≥0) (t : ℝ) :
    Integrable (fun z : ℕ ↦ Real.exp (t * (z : ℝ))) (bellMeasure θ) := by
  have heq : (fun z : ℕ ↦ Real.exp (t * (z : ℝ))) = fun z : ℕ ↦ Real.exp t ^ z := by
    ext z
    rw [mul_comm t, exp_natCast_mul]
  rw [heq]
  exact integrable_pow_bellMeasure θ (Real.exp t)

/-- The exponential-integrability domain of `(bellMeasure θ).map Nat.cast` is `Set.univ`. -/
@[simp]
theorem integrableExpSet_id_map_cast_bellMeasure (θ : ℝ≥0) :
    integrableExpSet (fun x : ℝ ↦ x) ((bellMeasure θ).map Nat.cast) = Set.univ := by
  ext t
  simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  rw [integrable_map_measure (by fun_prop) (by fun_prop)]
  exact integrable_exp_mul_natCast_bellMeasure θ t

/-- The real pushforward `(bellMeasure θ).map Nat.cast` belongs to `L^p` for every `p : ℝ≥0`. -/
theorem memLp_id_map_cast_bellMeasure (θ p : ℝ≥0) :
    MemLp id p ((bellMeasure θ).map (Nat.cast : ℕ → ℝ)) := by
  have huniv : integrableExpSet id ((bellMeasure θ).map (Nat.cast : ℕ → ℝ)) = Set.univ :=
    integrableExpSet_id_map_cast_bellMeasure θ
  exact memLp_of_mem_interior_integrableExpSet (by simp [huniv]) p

/-- The natural cast `z ↦ (z : ℝ)` belongs to `L^p (bellMeasure θ)` for every `p : ℝ≥0`. -/
theorem memLp_natCast_bellMeasure (θ p : ℝ≥0) :
    MemLp (fun z : ℕ ↦ (z : ℝ)) p (bellMeasure θ) := by
  simpa only [Function.id_comp] using
    (memLp_map_measure_iff (f := (Nat.cast : ℕ → ℝ)) (g := id)
      aestronglyMeasurable_id (by fun_prop)).mp (memLp_id_map_cast_bellMeasure θ p)

/-- Moment-generating function of `(bellMeasure θ).map Nat.cast`:
`M(t) = exp (exp (θ * exp t) - exp θ)`. -/
@[simp]
theorem mgf_id_map_cast_bellMeasure (θ : ℝ≥0) (t : ℝ) :
    mgf (fun x : ℝ ↦ x) ((bellMeasure θ).map Nat.cast) t =
      Real.exp (Real.exp ((θ : ℝ) * Real.exp t) - Real.exp (θ : ℝ)) := by
  change mgf id ((bellMeasure θ).map (Nat.cast : ℕ → ℝ)) t = _
  rw [TauCeti.Probability.mgf_id_map_natCast, pgf_id_bellMeasure, mul_comm (Real.exp t)]

/-- Cumulant-generating function of `(bellMeasure θ).map Nat.cast`:
`K(t) = exp (θ * exp t) - exp θ`. -/
@[simp]
theorem cgf_id_map_cast_bellMeasure (θ : ℝ≥0) (t : ℝ) :
    cgf (fun x : ℝ ↦ x) ((bellMeasure θ).map Nat.cast) t =
      Real.exp ((θ : ℝ) * Real.exp t) - Real.exp (θ : ℝ) := by
  rw [cgf, mgf_id_map_cast_bellMeasure, Real.log_exp]

/-! ### 4. Mean, second moment, variance, and overdispersion -/

private lemma hasDerivAt_bellMGF (θ : ℝ≥0) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (Real.exp ((θ : ℝ) * Real.exp s) - Real.exp (θ : ℝ)))
      ((θ : ℝ) * Real.exp t * Real.exp ((θ : ℝ) * Real.exp t) *
        Real.exp (Real.exp ((θ : ℝ) * Real.exp t) - Real.exp (θ : ℝ))) t := by
  have hinner : HasDerivAt (fun s : ℝ ↦ Real.exp ((θ : ℝ) * Real.exp s) - Real.exp (θ : ℝ))
      ((θ : ℝ) * Real.exp t * Real.exp ((θ : ℝ) * Real.exp t)) t := by
    convert (((Real.hasDerivAt_exp t).const_mul (θ : ℝ)).exp).sub_const (Real.exp (θ : ℝ)) using 1
    ring
  convert hinner.exp using 1
  ring

/-- The mean of `bellMeasure θ` is `θ * exp θ`. -/
@[simp]
theorem integral_natCast_bellMeasure (θ : ℝ≥0) :
    ∫ z : ℕ, (z : ℝ) ∂bellMeasure θ = (θ : ℝ) * Real.exp (θ : ℝ) := by
  have hmap : ∫ x : ℝ, x ∂((bellMeasure θ).map (Nat.cast : ℕ → ℝ)) =
      ∫ z : ℕ, (z : ℝ) ∂bellMeasure θ :=
    integral_map (by fun_prop) (by fun_prop)
  have hzero : 0 ∈ interior (integrableExpSet (fun x : ℝ ↦ x)
      ((bellMeasure θ).map (Nat.cast : ℕ → ℝ))) := by simp
  have hmgf : mgf (fun x : ℝ ↦ x) ((bellMeasure θ).map (Nat.cast : ℕ → ℝ)) =
      fun s : ℝ ↦ Real.exp (Real.exp ((θ : ℝ) * Real.exp s) - Real.exp (θ : ℝ)) :=
    funext (mgf_id_map_cast_bellMeasure θ)
  rw [← hmap, ← deriv_mgf_zero hzero, hmgf, (hasDerivAt_bellMGF θ 0).deriv]
  simp

/-- The second raw moment of `bellMeasure θ` is `(θ * exp θ) ^ 2 + θ * (1 + θ) * exp θ`. -/
theorem integral_sq_natCast_bellMeasure (θ : ℝ≥0) :
    ∫ z : ℕ, (z : ℝ) ^ 2 ∂bellMeasure θ =
      ((θ : ℝ) * Real.exp (θ : ℝ)) ^ 2 + (θ : ℝ) * (1 + (θ : ℝ)) * Real.exp (θ : ℝ) := by
  have hmap : ∫ x : ℝ, x ^ 2 ∂((bellMeasure θ).map (Nat.cast : ℕ → ℝ)) =
      ∫ z : ℕ, (z : ℝ) ^ 2 ∂bellMeasure θ :=
    integral_map (by fun_prop) (by fun_prop)
  have hzero : 0 ∈ interior (integrableExpSet (fun x : ℝ ↦ x)
      ((bellMeasure θ).map (Nat.cast : ℕ → ℝ))) := by simp
  have hmgf : mgf (fun x : ℝ ↦ x) ((bellMeasure θ).map (Nat.cast : ℕ → ℝ)) =
      fun s : ℝ ↦ Real.exp (Real.exp ((θ : ℝ) * Real.exp s) - Real.exp (θ : ℝ)) :=
    funext (mgf_id_map_cast_bellMeasure θ)
  have hderiv1 :
      deriv (fun s : ℝ ↦ Real.exp (Real.exp ((θ : ℝ) * Real.exp s) - Real.exp (θ : ℝ))) =
        fun s : ℝ ↦ ((θ : ℝ) * Real.exp s * Real.exp ((θ : ℝ) * Real.exp s)) *
          Real.exp (Real.exp ((θ : ℝ) * Real.exp s) - Real.exp (θ : ℝ)) :=
    funext fun s ↦ (hasDerivAt_bellMGF θ s).deriv
  have hpref : HasDerivAt (fun s : ℝ ↦ (θ : ℝ) * Real.exp s * Real.exp ((θ : ℝ) * Real.exp s))
      ((θ : ℝ) * (1 + (θ : ℝ)) * Real.exp (θ : ℝ)) 0 := by
    have hu : HasDerivAt (fun s : ℝ ↦ (θ : ℝ) * Real.exp s) ((θ : ℝ) * Real.exp 0) 0 :=
      (Real.hasDerivAt_exp 0).const_mul (θ : ℝ)
    convert hu.mul hu.exp using 1
    simp only [Real.exp_zero, mul_one]
    ring
  have hderiv2 := (hpref.mul (hasDerivAt_bellMGF θ 0)).deriv
  calc
    ∫ z : ℕ, (z : ℝ) ^ 2 ∂bellMeasure θ
      = iteratedDeriv 2 (mgf (fun x : ℝ ↦ x) ((bellMeasure θ).map (Nat.cast : ℕ → ℝ))) 0 := by
        rw [← hmap]
        simpa only [Pi.pow_apply] using (iteratedDeriv_mgf_zero hzero 2).symm
    _ = ((θ : ℝ) * Real.exp (θ : ℝ)) ^ 2 + (θ : ℝ) * (1 + (θ : ℝ)) * Real.exp (θ : ℝ) := by
        rw [hmgf, iteratedDeriv_succ, iteratedDeriv_one, hderiv1]
        convert hderiv2 using 1
        simp only [Real.exp_zero, mul_one, sub_self]
        ring

/-- The variance of `bellMeasure θ` is `θ * (1 + θ) * exp θ`. -/
@[simp]
theorem variance_natCast_bellMeasure (θ : ℝ≥0) :
    variance (fun z : ℕ ↦ (z : ℝ)) (bellMeasure θ) =
      (θ : ℝ) * (1 + (θ : ℝ)) * Real.exp (θ : ℝ) := by
  rw [variance_eq_sub (memLp_natCast_bellMeasure θ 2)]
  simp only [Pi.pow_apply]
  rw [integral_sq_natCast_bellMeasure, integral_natCast_bellMeasure]
  ring

/-- For `0 < θ`, `bellMeasure θ` is strictly overdispersed: its mean is strictly less than its
variance. -/
theorem integral_lt_variance_bellMeasure {θ : ℝ≥0} (hθ : 0 < θ) :
    ∫ z : ℕ, (z : ℝ) ∂bellMeasure θ < variance (fun z : ℕ ↦ (z : ℝ)) (bellMeasure θ) := by
  rw [integral_natCast_bellMeasure, variance_natCast_bellMeasure]
  have hpos : 0 < (θ : ℝ) ^ 2 * Real.exp (θ : ℝ) := by positivity
  linarith

/-- For `0 < θ`, the index of dispersion `Var(Z) / E[Z]` of `bellMeasure θ` equals `1 + θ`. -/
theorem variance_div_integral_bellMeasure {θ : ℝ≥0} (hθ : 0 < θ) :
    variance (fun z : ℕ ↦ (z : ℝ)) (bellMeasure θ) / (∫ z : ℕ, (z : ℝ) ∂bellMeasure θ) =
      1 + (θ : ℝ) := by
  rw [variance_natCast_bellMeasure, integral_natCast_bellMeasure]
  have hθ_ne : (θ : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hθ).ne'
  have hexp_ne : Real.exp (θ : ℝ) ≠ 0 := (Real.exp_pos (θ : ℝ)).ne'
  field_simp

end ProbabilityTheory
