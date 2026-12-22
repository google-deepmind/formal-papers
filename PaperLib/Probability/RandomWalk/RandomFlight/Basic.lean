module

public import PaperLib.Probability.RandomWalk.RandomFlight.Polynomials
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Distributions.Beta
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Multidimensional Symmetric Markov Random Flight Measure and Characteristic Function Series

This module constructs the canonical probability law of the multidimensional symmetric Markov random
flight in a finite-dimensional real inner product space `E` with constant speed `c` and Poisson
switching rate `lam`, and proves Kolesnik's time-power series representation for its
characteristic function.

## Main definitions

* `PaperLib.ProbabilityTheory.dirichletUnitSimplexMeasure`: symmetric `Dirichlet(1, ..., 1)`
  probability measure on `Fin (n + 1) → ℝ`, defined recursively via stick-breaking with
  `ProbabilityTheory.betaMeasure 1 (n + 1)`.
* `PaperLib.ProbabilityTheory.randomFlightJumpMeasure`: conditional displacement distribution on `E`
  given `n` Poisson direction changes on `[0, t]`.
* `PaperLib.ProbabilityTheory.randomFlightMeasure`: law of the `E`-valued symmetric Markov random
  flight at time `t`, obtained as the Poisson mixture of
  `PaperLib.ProbabilityTheory.randomFlightJumpMeasure`.

## Main results

* `PaperLib.ProbabilityTheory.isProbabilityMeasure_dirichletUnitSimplexMeasure`,
  `PaperLib.ProbabilityTheory.ae_nonneg_and_sum_eq_one_dirichletUnitSimplexMeasure`,
  `PaperLib.ProbabilityTheory.integral_prod_pow_dirichletUnitSimplexMeasure`: probability
  normalization, simplex support, and exact factorial moment formula
  `n! * (∏ k, (j k)!) / (n + ∑ k, j k)!`.
* `PaperLib.ProbabilityTheory.isProbabilityMeasure_randomFlightJumpMeasure`,
  `PaperLib.ProbabilityTheory.ae_mem_closedBall_randomFlightJumpMeasure`: probability normalization
  and closed-ball support `Metric.closedBall 0 (c * t)` for `randomFlightJumpMeasure`.
* `PaperLib.ProbabilityTheory.isProbabilityMeasure_randomFlightMeasure`,
  `PaperLib.ProbabilityTheory.ae_mem_closedBall_randomFlightMeasure`,
  `PaperLib.ProbabilityTheory.memLp_id_randomFlightMeasure`,
  `PaperLib.ProbabilityTheory.hasSum_charFun_randomFlightMeasure`,
  `PaperLib.ProbabilityTheory.charFun_randomFlightMeasure`: probability normalization, closed-ball
  support `Metric.closedBall 0 (c * t)`, finite moments of all orders, and Kolesnik's convergent
  series
  `charFun (randomFlightMeasure E c lam t) α = exp (-(lam * t)) * ∑' n, γ_{n+1}(‖α‖) / n! * t^n`.

## References

* Barry D. Hughes, *Random Walks and Random Environments*, Oxford University Press, 1995,
  DOI `10.1093/oso/9780198537885.001.0001`.
* George E. Andrews, Richard Askey, and Ranjan Roy, *Special Functions*, Cambridge University
  Press, 1999, DOI `10.1017/cbo9781107325937`.
* Wolfgang Stadje, *The exact probability distribution of a two-dimensional random walk*,
  Journal of Statistical Physics, 1987, DOI `10.1007/bf01010341`.
* Enzo Orsingher and Alessandro De Gregorio, *Random Flights in Higher Spaces*, Journal of
  Theoretical Probability, 2007, DOI `10.1007/s10959-007-0093-y`.
* Alexander D. Kolesnik, *Random Motions at Finite Speed in Higher Dimensions*, Journal of
  Statistical Physics, 2008, DOI `10.1007/s10955-008-9532-0`.
* Karl Pearson, *The Problem of the Random Walk*, Nature, 1905, DOI `10.1038/072294b0`.
* Alexander D. Kolesnik, *Exact formula for the 2-marginal second moment function of the
  multidimensional symmetric Markov random flight*, arXiv:2604.26432 (2026) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace Nat

namespace PaperLib.ProbabilityTheory

/-! ### Private integration helpers -/

private lemma integrable_finset_sum_aux {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {ι : Type*} (s : Finset ι) (f : ι → α → E)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} {ι : Type*} (s : Finset ι) (f : ι → α → E)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_aux s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-! ### Symmetric Dirichlet measure on the unit simplex -/

private lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

private def simplexStickBreak (n : ℕ) (p : ℝ × (Fin (n + 1) → ℝ)) : Fin (n + 2) → ℝ :=
  Fin.cons p.1 fun k ↦ (1 - p.1) * p.2 k

private lemma measurable_simplexStickBreak (n : ℕ) : Measurable (simplexStickBreak n) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  refine Fin.cases ?_ (fun k ↦ ?_) i
  · exact measurable_fst
  · have hpi : Measurable (fun s : Fin (n + 1) → ℝ ↦ s k) := measurable_pi_apply k
    exact (measurable_const.sub measurable_fst).mul (hpi.comp measurable_snd)

/-- Symmetric `Dirichlet(1, ..., 1)` probability measure on the unit `n`-simplex in
`Fin (n + 1) → ℝ`, constructed recursively via stick-breaking with
`ProbabilityTheory.betaMeasure 1 (n + 1)`. -/
def dirichletUnitSimplexMeasure : (n : ℕ) → Measure (Fin (n + 1) → ℝ)
  | 0 => Measure.dirac fun _ ↦ 1
  | n + 1 =>
    ((betaMeasure 1 ((n + 1 : ℕ) : ℝ)).prod (dirichletUnitSimplexMeasure n)).map
      (simplexStickBreak n)

/-- At `n = 0`, `dirichletUnitSimplexMeasure 0` is the Dirac mass at `(1)`. -/
@[simp]
theorem dirichletUnitSimplexMeasure_zero :
    dirichletUnitSimplexMeasure 0 = Measure.dirac fun _ ↦ 1 := by
  rw [dirichletUnitSimplexMeasure]

/-- `dirichletUnitSimplexMeasure n` is a probability measure for every `n : ℕ`. -/
instance isProbabilityMeasure_dirichletUnitSimplexMeasure (n : ℕ) :
    IsProbabilityMeasure (dirichletUnitSimplexMeasure n) := by
  induction n with
  | zero =>
    rw [dirichletUnitSimplexMeasure]
    infer_instance
  | succ n ih =>
    rw [dirichletUnitSimplexMeasure]
    have hbeta : IsProbabilityMeasure (betaMeasure 1 ((n + 1 : ℕ) : ℝ)) :=
      isProbabilityMeasureBeta zero_lt_one (by positivity)
    infer_instance

private lemma measurableSet_simplexSupport (n : ℕ) :
    MeasurableSet
      {s : Fin (n + 1) → ℝ | (∀ k : Fin (n + 1), 0 ≤ s k) ∧ ∑ k : Fin (n + 1), s k = 1} := by
  have hcont : Continuous (fun s : Fin (n + 1) → ℝ ↦ ∑ k : Fin (n + 1), s k) := by
    classical
    induction (Finset.univ : Finset (Fin (n + 1))) using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact continuous_const
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (continuous_apply a).add ih
  have h1 : MeasurableSet {s : Fin (n + 1) → ℝ | ∀ k : Fin (n + 1), 0 ≤ s k} := by
    convert MeasurableSet.univ_pi fun _ : Fin (n + 1) ↦ measurableSet_Ici (a := (0 : ℝ))
    exact ⟨fun h i _ ↦ h i, fun h i ↦ h i trivial⟩
  have h2 : MeasurableSet {s : Fin (n + 1) → ℝ | ∑ k : Fin (n + 1), s k = 1} :=
    (isClosed_eq hcont continuous_const).measurableSet
  exact h1.inter h2

/-- Almost surely under `dirichletUnitSimplexMeasure n`, every coordinate is nonnegative and the
coordinates sum to `1`. -/
theorem ae_nonneg_and_sum_eq_one_dirichletUnitSimplexMeasure (n : ℕ) :
    ∀ᵐ s ∂dirichletUnitSimplexMeasure n,
      (∀ k : Fin (n + 1), 0 ≤ s k) ∧ ∑ k : Fin (n + 1), s k = 1 := by
  induction n with
  | zero =>
    rw [dirichletUnitSimplexMeasure, ae_dirac_iff (measurableSet_simplexSupport 0)]
    exact ⟨fun _ ↦ zero_le_one, by simp⟩
  | succ n ih =>
    rw [dirichletUnitSimplexMeasure,
      ae_map_iff (measurable_simplexStickBreak n).aemeasurable
        (measurableSet_simplexSupport (n + 1))]
    have _ : IsProbabilityMeasure (betaMeasure 1 ((n + 1 : ℕ) : ℝ)) :=
      isProbabilityMeasureBeta zero_lt_one (by positivity)
    have hx : ∀ᵐ x ∂betaMeasure 1 ((n + 1 : ℕ) : ℝ), x ∈ Set.Icc (0 : ℝ) 1 :=
      TauCeti.Probability.ae_mem_Icc_betaMeasure 1 ((n + 1 : ℕ) : ℝ)
    have hfst : ∀ᵐ p ∂(betaMeasure 1 ((n + 1 : ℕ) : ℝ)).prod (dirichletUnitSimplexMeasure n),
        p.1 ∈ Set.Icc (0 : ℝ) 1 := Measure.quasiMeasurePreserving_fst.ae hx
    have hsnd : ∀ᵐ p ∂(betaMeasure 1 ((n + 1 : ℕ) : ℝ)).prod (dirichletUnitSimplexMeasure n),
        (∀ k : Fin (n + 1), 0 ≤ p.2 k) ∧ ∑ k : Fin (n + 1), p.2 k = 1 :=
      Measure.quasiMeasurePreserving_snd.ae ih
    filter_upwards [hfst, hsnd] with p hxp hsp
    rcases hxp with ⟨hx0, hx1⟩
    rcases hsp with ⟨hs_nonneg, hs_sum⟩
    refine ⟨fun i ↦ ?_, ?_⟩
    · refine Fin.cases ?_ (fun k ↦ ?_) i
      · simpa [simplexStickBreak] using hx0
      · simpa [simplexStickBreak] using mul_nonneg (sub_nonneg.mpr hx1) (hs_nonneg k)
    · rw [Fin.sum_univ_succ]
      simp only [simplexStickBreak, Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum, hs_sum]
      ring

private lemma integrable_prod_pow_dirichletUnitSimplexMeasure (n : ℕ) (j : Fin (n + 1) → ℕ) :
    Integrable (fun s : Fin (n + 1) → ℝ ↦ ∏ k : Fin (n + 1), s k ^ j k)
      (dirichletUnitSimplexMeasure n) := by
  refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 ?_
  filter_upwards [ae_nonneg_and_sum_eq_one_dirichletUnitSimplexMeasure n] with s hs
  rcases hs with ⟨hs_nonneg, hs_sum⟩
  rw [Real.norm_eq_abs, abs_of_nonneg
    (Finset.prod_nonneg fun k _ ↦ pow_nonneg (hs_nonneg k) _)]
  simpa using prod_le_prod_of_nonneg Finset.univ (fun k ↦ s k ^ j k) (fun _ ↦ (1 : ℝ))
    (fun k _ ↦ pow_nonneg (hs_nonneg k) _) fun k _ ↦ by
      refine pow_le_one₀ (hs_nonneg k) ?_
      calc
        s k ≤ ∑ i : Fin (n + 1), s i :=
          Finset.single_le_sum (fun i _ ↦ hs_nonneg i) (Finset.mem_univ k)
        _ = 1 := hs_sum

private lemma beta_one_add_div_beta_one (b : ℝ) (hb : 0 < b) (j : ℕ) :
    beta (1 + (j : ℝ)) b / beta 1 b =
      (j.factorial : ℝ) / ∏ i ∈ Finset.range j, (1 + (i : ℝ) + b) := by
  induction j with
  | zero =>
    have hb0 : beta 1 b ≠ 0 := (beta_pos zero_lt_one hb).ne'
    simp [div_self hb0]
  | succ j ih =>
    have ha : (1 : ℝ) + (j : ℝ) ≠ 0 := by positivity
    have hab : (1 : ℝ) + (j : ℝ) + b ≠ 0 := by positivity
    have hstep : beta (1 + ((j + 1 : ℕ) : ℝ)) b =
        ((1 + (j : ℝ)) / (1 + (j : ℝ) + b)) * beta (1 + (j : ℝ)) b := by
      have h1 : 1 + ((j + 1 : ℕ) : ℝ) = (1 + (j : ℝ)) + 1 := by
        push_cast
        ring
      rw [h1, beta_add_one_left ha hab]
    rw [hstep, mul_div_assoc, ih, Nat.factorial_succ, Nat.cast_mul, Finset.prod_range_succ]
    have hprod0 : (∏ i ∈ Finset.range j, (1 + (i : ℝ) + b)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ by positivity
    field_simp [hab, hprod0]
    push_cast
    ring_nf

private lemma factorial_mul_prod_range_eq_factorial (m j : ℕ) :
    (m.factorial : ℝ) * ∏ i ∈ Finset.range j, ((m + 1 + i : ℕ) : ℝ) =
      ((m + j).factorial : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, show m + (j + 1) = (m + j) + 1 by omega]
    rw [Nat.factorial_succ, Nat.cast_mul]
    push_cast
    ring

private lemma integral_rpow_mul_one_sub_rpow_beta_one_nat (m j s : ℕ) :
    ∫ x : ℝ, x ^ j * (1 - x) ^ s ∂betaMeasure 1 ((m + 1 : ℕ) : ℝ) =
      ((m + 1 : ℕ) : ℝ) * ((j.factorial : ℝ) * ((m + s).factorial : ℝ)) /
        (((m + 1 + j + s).factorial : ℝ)) := by
  have hb : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hcast : ∀ x : ℝ, x ^ j * (1 - x) ^ s = x ^ (j : ℝ) * (1 - x) ^ (s : ℝ) := fun x ↦ by
    simp [Real.rpow_natCast]
  simp_rw [hcast]
  rw [TauCeti.Probability.integral_rpow_mul_one_sub_rpow_betaMeasure zero_lt_one hb
    (by positivity) (by positivity)]
  have hratio : beta (1 + (j : ℝ)) (((m + 1 : ℕ) : ℝ) + (s : ℝ)) /
      beta 1 (((m + 1 : ℕ) : ℝ) + (s : ℝ)) =
      (j.factorial : ℝ) / ∏ i ∈ Finset.range j, (1 + (i : ℝ) + (((m + 1 : ℕ) : ℝ) + (s : ℝ))) :=
    beta_one_add_div_beta_one (((m + 1 : ℕ) : ℝ) + (s : ℝ)) (by positivity) j
  have hbeta1 : beta 1 (((m + 1 : ℕ) : ℝ) + (s : ℝ)) =
      1 / (((m + 1 : ℕ) : ℝ) + (s : ℝ)) := beta_one_left (by positivity)
  have hbeta2 : beta 1 ((m + 1 : ℕ) : ℝ) = 1 / ((m + 1 : ℕ) : ℝ) := beta_one_left hb.le
  have hsplit : beta (1 + (j : ℝ)) (((m + 1 : ℕ) : ℝ) + (s : ℝ)) /
      beta 1 ((m + 1 : ℕ) : ℝ) =
      (beta (1 + (j : ℝ)) (((m + 1 : ℕ) : ℝ) + (s : ℝ)) /
        beta 1 (((m + 1 : ℕ) : ℝ) + (s : ℝ))) *
      (beta 1 (((m + 1 : ℕ) : ℝ) + (s : ℝ)) / beta 1 ((m + 1 : ℕ) : ℝ)) := by
    have hb0 : beta 1 (((m + 1 : ℕ) : ℝ) + (s : ℝ)) ≠ 0 :=
      (beta_pos zero_lt_one (by positivity)).ne'
    field_simp [hb0]
  rw [hsplit, hratio, hbeta1, hbeta2]
  have hprod : ∏ i ∈ Finset.range j, (1 + (i : ℝ) + (((m + 1 : ℕ) : ℝ) + (s : ℝ))) =
      ∏ i ∈ Finset.range j, ((m + s + 1 + 1 + i : ℕ) : ℝ) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    push_cast
    ring
  rw [hprod]
  have hfac := factorial_mul_prod_range_eq_factorial (m + s + 1) j
  have hfac_ms1 : (((m + s + 1).factorial : ℕ) : ℝ) =
      (((m + 1 : ℕ) : ℝ) + (s : ℝ)) * ((m + s).factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
    push_cast
    ring
  have hfac_tot : m + s + 1 + j = m + 1 + j + s := by omega
  rw [hfac_tot] at hfac
  have hfac0 : ((m + s).factorial : ℝ) ≠ 0 := by positivity
  have hprod0 : (∏ i ∈ Finset.range j, ((m + s + 1 + 1 + i : ℕ) : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ by positivity
  have hms0 : ((m + 1 : ℕ) : ℝ) + (s : ℝ) ≠ 0 := by positivity
  have hm0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [← hfac, hfac_ms1]
  field_simp [hfac0, hprod0, hms0, hm0]

/-- **Dirichlet simplex moment identity.** For every `n : ℕ` and multi-index
`j : Fin (n + 1) → ℕ`, the mixed moment of `∏ k, (s k)^(j k)` under
`dirichletUnitSimplexMeasure n` equals `n! * (∏ k, (j k)!) / (n + ∑ k, j k)!`. -/
theorem integral_prod_pow_dirichletUnitSimplexMeasure (n : ℕ) (j : Fin (n + 1) → ℕ) :
    ∫ s : Fin (n + 1) → ℝ, ∏ k : Fin (n + 1), s k ^ j k ∂dirichletUnitSimplexMeasure n =
      (n.factorial : ℝ) * (∏ k : Fin (n + 1), ((j k).factorial : ℝ)) /
        (((n + ∑ k : Fin (n + 1), j k).factorial : ℝ)) := by
  induction n with
  | zero =>
    rw [dirichletUnitSimplexMeasure, integral_dirac, Fin.prod_univ_one, Fin.sum_univ_one]
    simp [div_self (by positivity : ((j 0).factorial : ℝ) ≠ 0)]
  | succ n ih =>
    let μβ := betaMeasure 1 ((n + 1 : ℕ) : ℝ)
    have hbeta : IsProbabilityMeasure μβ := isProbabilityMeasureBeta zero_lt_one (by positivity)
    let j' : Fin (n + 1) → ℕ := fun k ↦ j k.succ
    let S' : ℕ := ∑ k : Fin (n + 1), j' k
    rw [dirichletUnitSimplexMeasure,
      integral_map (measurable_simplexStickBreak n).aemeasurable
        (Continuous.aestronglyMeasurable (by fun_prop))]
    have hsplit : ∀ p : ℝ × (Fin (n + 1) → ℝ),
        (∏ i : Fin (n + 2), simplexStickBreak n p i ^ j i) =
          (p.1 ^ j 0 * (1 - p.1) ^ S') * ∏ k : Fin (n + 1), p.2 k ^ j' k := fun p ↦ by
      rw [Fin.prod_univ_succ]
      simp only [simplexStickBreak, Fin.cons_zero, Fin.cons_succ, mul_pow,
        Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum, j', S']
      ring
    simp_rw [hsplit]
    rw [integral_prod_mul (f := fun x : ℝ ↦ x ^ j 0 * (1 - x) ^ S')
      (g := fun s : Fin (n + 1) → ℝ ↦ ∏ k : Fin (n + 1), s k ^ j' k),
      ih j', integral_rpow_mul_one_sub_rpow_beta_one_nat n (j 0) S']
    have hsum : n + 1 + ∑ i : Fin (n + 2), j i = n + 1 + j 0 + S' := by
      rw [Fin.sum_univ_succ]
      simp only [j', S']
      omega
    have hprod : ∏ i : Fin (n + 2), ((j i).factorial : ℝ) =
        ((j 0).factorial : ℝ) * ∏ k : Fin (n + 1), ((j' k).factorial : ℝ) := by
      rw [Fin.prod_univ_succ]
    have hfac_n : (((n + 1).factorial : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hden1 : (((n + 1 + j 0 + S').factorial : ℕ) : ℝ) ≠ 0 := by positivity
    have hden2 : (((n + S').factorial : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hsum, hprod, hfac_n]
    dsimp only [S', j']
    field_simp [hden1, hden2]

/-! ### Conditional `n`-jump random flight law -/

section RandomFlight

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private def flightJumpDisplacement (c t : ℝ) (n : ℕ)
    (p : (Fin (n + 1) → ℝ) × (Fin (n + 1) → Metric.sphere (0 : E) 1)) : E :=
  ∑ k : Fin (n + 1), (c * t * p.1 k) • (p.2 k : E)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma continuous_flightJumpDisplacement (c t : ℝ) (n : ℕ) :
    Continuous (flightJumpDisplacement E c t n) := by
  unfold flightJumpDisplacement
  fun_prop

/-- Conditional distribution on `E` of the symmetric Markov random flight displacement at time
`t` given `n` direction changes, formed from `dirichletUnitSimplexMeasure n` sojourn fractions
and `n + 1` independent uniform unit-sphere directions. -/
def randomFlightJumpMeasure (c t : ℝ) (n : ℕ) : Measure E :=
  ((dirichletUnitSimplexMeasure n).prod
    (Measure.pi fun _ : Fin (n + 1) ↦ TauCeti.Probability.uniformSphereMeasure E)).map
      (flightJumpDisplacement E c t n)

/-- At speed `c = 0`, `randomFlightJumpMeasure E 0 t n` is the Dirac mass at `0`. -/
@[simp]
theorem randomFlightJumpMeasure_zero_speed (hd : 1 ≤ Module.finrank ℝ E) (t : ℝ) (n : ℕ) :
    randomFlightJumpMeasure E 0 t n = Measure.dirac 0 := by
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hfun : flightJumpDisplacement E 0 t n = fun _ ↦ (0 : E) :=
    funext fun p ↦ by simp [flightJumpDisplacement]
  rw [randomFlightJumpMeasure, hfun, Measure.map_const, measure_univ, one_smul]

/-- At time `t = 0`, `randomFlightJumpMeasure E c 0 n` is the Dirac mass at `0`. -/
@[simp]
theorem randomFlightJumpMeasure_zero_time (hd : 1 ≤ Module.finrank ℝ E) (c : ℝ) (n : ℕ) :
    randomFlightJumpMeasure E c 0 n = Measure.dirac 0 := by
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hfun : flightJumpDisplacement E c 0 n = fun _ ↦ (0 : E) :=
    funext fun p ↦ by simp [flightJumpDisplacement]
  rw [randomFlightJumpMeasure, hfun, Measure.map_const, measure_univ, one_smul]

/-- When `1 ≤ Module.finrank ℝ E`, `randomFlightJumpMeasure E c t n` is a probability measure. -/
theorem isProbabilityMeasure_randomFlightJumpMeasure (hd : 1 ≤ Module.finrank ℝ E) (c t : ℝ)
    (n : ℕ) : IsProbabilityMeasure (randomFlightJumpMeasure E c t n) := by
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have _ : Measurable (flightJumpDisplacement E c t n) :=
    (continuous_flightJumpDisplacement E c t n).measurable
  rw [randomFlightJumpMeasure]
  infer_instance

private lemma ae_mem_closedBall_abs_randomFlightJumpMeasure (hd : 1 ≤ Module.finrank ℝ E)
    (c t : ℝ) (n : ℕ) :
    ∀ᵐ x ∂randomFlightJumpMeasure E c t n, x ∈ Metric.closedBall (0 : E) (|c * t|) := by
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  rw [randomFlightJumpMeasure,
    ae_map_iff (p := fun x : E ↦ x ∈ Metric.closedBall (0 : E) (|c * t|))
      (continuous_flightJumpDisplacement E c t n).measurable.aemeasurable
      measurableSet_closedBall]
  have hfst : ∀ᵐ p ∂(dirichletUnitSimplexMeasure n).prod
      (Measure.pi fun _ : Fin (n + 1) ↦ TauCeti.Probability.uniformSphereMeasure E),
      (∀ k : Fin (n + 1), 0 ≤ p.1 k) ∧ ∑ k : Fin (n + 1), p.1 k = 1 :=
    Measure.quasiMeasurePreserving_fst.ae
      (ae_nonneg_and_sum_eq_one_dirichletUnitSimplexMeasure n)
  filter_upwards [hfst] with p hp
  rcases hp with ⟨hs_nonneg, hs_sum⟩
  rw [mem_closedBall, dist_zero_right]
  calc
    ‖flightJumpDisplacement E c t n p‖ ≤
        ∑ k : Fin (n + 1), ‖(c * t * p.1 k) • (p.2 k : E)‖ := norm_sum_le _ _
    _ = ∑ k : Fin (n + 1), |c * t| * p.1 k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hs_nonneg k),
          norm_eq_of_mem_sphere (p.2 k), mul_one]
    _ = |c * t| * ∑ k : Fin (n + 1), p.1 k := by rw [← Finset.mul_sum]
    _ = |c * t| := by rw [hs_sum, mul_one]

/-- Almost surely under `randomFlightJumpMeasure E c t n` (for `1 ≤ finrank ℝ E`, `0 ≤ c`, `0 ≤ t`),
the displacement lies in `Metric.closedBall (0 : E) (c * t)`. -/
theorem ae_mem_closedBall_randomFlightJumpMeasure (hd : 1 ≤ Module.finrank ℝ E) {c : ℝ}
    (hc : 0 ≤ c) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    ∀ᵐ x ∂randomFlightJumpMeasure E c t n, x ∈ Metric.closedBall (0 : E) (c * t) := by
  simpa [abs_of_nonneg (mul_nonneg hc ht)] using
    ae_mem_closedBall_abs_randomFlightJumpMeasure E hd c t n

private lemma randomFlightJumpMeasure_eq_map_smul (c t : ℝ) (n : ℕ) :
    randomFlightJumpMeasure E c t n =
      (randomFlightJumpMeasure E c 1 n).map (fun v : E ↦ t • v) := by
  rw [randomFlightJumpMeasure, randomFlightJumpMeasure,
    Measure.map_map (continuous_const_smul t).measurable
      (continuous_flightJumpDisplacement E c 1 n).measurable]
  congr 1
  ext p
  simp only [Function.comp_apply, flightJumpDisplacement, Finset.smul_sum, smul_smul, mul_one]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring_nf

private def radialThetaCompositionSum (d : ℕ) (c r : ℝ) (M n : ℕ) : ℝ :=
  ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (n + 1))) M,
    ∏ j : Fin (n + 1), flightTheta d c (k j + 1) r

private lemma integral_iterated_inner_unitJump (hd : 1 ≤ Module.finrank ℝ E) (c : ℝ) (n M : ℕ)
    (α : E) :
    ∫ v : E, (Complex.I * (⟪α, v⟫_ℝ : ℂ)) ^ M ∂randomFlightJumpMeasure E c 1 n =
      (((n.factorial * M.factorial : ℝ) / ((n + M).factorial : ℝ) *
        radialThetaCompositionSum (Module.finrank ℝ E) c ‖α‖ M n : ℝ) : ℂ) := by
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  let μsph := Measure.pi fun _ : Fin (n + 1) ↦ TauCeti.Probability.uniformSphereMeasure E
  rw [randomFlightJumpMeasure,
    integral_map (continuous_flightJumpDisplacement E c 1 n).measurable.aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))]
  have hinner : ∀ p : (Fin (n + 1) → ℝ) × (Fin (n + 1) → Metric.sphere (0 : E) 1),
      (Complex.I * (⟪α, flightJumpDisplacement E c 1 n p⟫_ℝ : ℂ)) ^ M =
        (∑ r : Fin (n + 1),
          ((c * p.1 r : ℝ) : ℂ) * (Complex.I * (⟪α, (p.2 r : E)⟫_ℝ : ℂ))) ^ M := fun p ↦ by
    congr 1
    simp only [flightJumpDisplacement, mul_one, inner_sum, real_inner_smul_right,
      Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  simp_rw [hinner]
  have hmult : ∀ p : (Fin (n + 1) → ℝ) × (Fin (n + 1) → Metric.sphere (0 : E) 1),
      (∑ r : Fin (n + 1),
        ((c * p.1 r : ℝ) : ℂ) * (Complex.I * (⟪α, (p.2 r : E)⟫_ℝ : ℂ))) ^ M =
        ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (n + 1))) M,
          (((M.factorial : ℝ) / ∏ r : Fin (n + 1), ((k r).factorial : ℝ) : ℝ) : ℂ) *
            (((∏ r : Fin (n + 1), p.1 r ^ k r : ℝ) : ℂ) *
              ∏ r : Fin (n + 1), ((c : ℂ) * Complex.I * (⟪α, (p.2 r : E)⟫_ℝ : ℂ)) ^ k r) := by
    intro p
    rw [Finset.sum_pow_eq_sum_piAntidiag]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hsum_k : ∑ r : Fin (n + 1), k r = M := (Finset.mem_piAntidiag.mp hk).1
    have hspec : ((∏ r : Fin (n + 1), ((k r).factorial : ℂ)) *
        (Nat.multinomial Finset.univ k : ℂ)) = (M.factorial : ℂ) := by
      exact_mod_cast (hsum_k ▸ Nat.multinomial_spec Finset.univ k)
    have hden0 : (∏ r : Fin (n + 1), ((k r).factorial : ℂ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_prod, ← hspec]
    simp only [Complex.ofReal_mul, mul_pow, Finset.prod_mul_distrib]
    field_simp [hden0]
    rw [Complex.ofReal_prod]
    simp_rw [Complex.ofReal_pow]
    simp only [Complex.ofReal_natCast]
    ring
  simp_rw [hmult]
  have hsphere_int : ∀ k : Fin (n + 1) → ℕ,
      Integrable
        (fun U : Fin (n + 1) → Metric.sphere (0 : E) 1 ↦
          ∏ r : Fin (n + 1), ((c : ℂ) * Complex.I * (⟪α, (U r : E)⟫_ℝ : ℂ)) ^ k r) μsph := by
    intro k
    refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop))
      (∏ r : Fin (n + 1), (|c| * ‖α‖) ^ k r) (Filter.Eventually.of_forall fun U ↦ ?_)
    rw [norm_prod]
    refine prod_le_prod_of_nonneg _ _ _ (fun _ _ ↦ norm_nonneg _) fun r _ ↦ ?_
    have hu : ‖(U r : E)‖ = 1 := norm_eq_of_mem_sphere (U r)
    have hle : |⟪α, (U r : E)⟫_ℝ| ≤ ‖α‖ := by
      simpa [hu] using abs_real_inner_le_norm α (U r : E)
    simp only [norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hle (abs_nonneg c)) _
  rw [integral_finset_sum_aux]
  · simp_rw [integral_const_mul]
    have hprod_int : ∀ k : Fin (n + 1) → ℕ,
        (∫ p : (Fin (n + 1) → ℝ) × (Fin (n + 1) → Metric.sphere (0 : E) 1),
          ((∏ r : Fin (n + 1), p.1 r ^ k r : ℝ) : ℂ) *
            ∏ r : Fin (n + 1), ((c : ℂ) * Complex.I * (⟪α, (p.2 r : E)⟫_ℝ : ℂ)) ^ k r
          ∂(dirichletUnitSimplexMeasure n).prod μsph) =
          (((n.factorial : ℝ) * (∏ r : Fin (n + 1), ((k r).factorial : ℝ)) /
            (((n + ∑ r : Fin (n + 1), k r).factorial : ℝ)) : ℝ) : ℂ) *
            ∫ U : Fin (n + 1) → Metric.sphere (0 : E) 1,
              ∏ r : Fin (n + 1), ((c : ℂ) * Complex.I * (⟪α, (U r : E)⟫_ℝ : ℂ)) ^ k r ∂μsph := by
      intro k
      have _ : ∀ _ : Fin (n + 1), SigmaFinite (TauCeti.Probability.uniformSphereMeasure E) :=
        fun _ ↦ inferInstance
      have _ : IsProbabilityMeasure
          (Measure.pi fun _ : Fin (n + 1) ↦ TauCeti.Probability.uniformSphereMeasure E) :=
        inferInstance
      let f₁ : (Fin (n + 1) → ℝ) → ℂ := fun s ↦ ((∏ r : Fin (n + 1), s r ^ k r : ℝ) : ℂ)
      let g₁ : (Fin (n + 1) → Metric.sphere (0 : E) 1) → ℂ :=
        fun U ↦ ∏ r : Fin (n + 1), ((c : ℂ) * Complex.I * (⟪α, (U r : E)⟫_ℝ : ℂ)) ^ k r
      change (∫ p, f₁ p.1 * g₁ p.2 ∂(dirichletUnitSimplexMeasure n).prod
        (Measure.pi fun _ : Fin (n + 1) ↦ TauCeti.Probability.uniformSphereMeasure E)) =
        _ * ∫ U, g₁ U ∂μsph
      rw [MeasureTheory.integral_prod_mul]
      dsimp only [f₁]
      rw [integral_complex_ofReal, integral_prod_pow_dirichletUnitSimplexMeasure]
    have hsphere_term : ∀ k : Fin (n + 1) → ℕ,
        (∫ U : Fin (n + 1) → Metric.sphere (0 : E) 1,
          ∏ r : Fin (n + 1), ((c : ℂ) * Complex.I * (⟪α, (U r : E)⟫_ℝ : ℂ)) ^ k r ∂μsph) =
          ∏ r : Fin (n + 1), ((flightTheta (Module.finrank ℝ E) c (k r + 1) ‖α‖ : ℝ) : ℂ) := by
      intro k
      have _ : ∀ _ : Fin (n + 1), SigmaFinite (TauCeti.Probability.uniformSphereMeasure E) :=
        fun _ ↦ inferInstance
      have hpi := MeasureTheory.integral_fintype_prod_eq_prod
        (μ := fun _ : Fin (n + 1) ↦ TauCeti.Probability.uniformSphereMeasure E)
        (fun r : Fin (n + 1) ↦
          fun u : Metric.sphere (0 : E) 1 ↦
            ((c : ℂ) * Complex.I * (⟪α, (u : E)⟫_ℝ : ℂ)) ^ k r)
      dsimp only [μsph]
      rw [hpi]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      have hfactor : ∀ u : Metric.sphere (0 : E) 1,
          ((c : ℂ) * Complex.I * (⟪α, (u : E)⟫_ℝ : ℂ)) ^ k r =
            ((c : ℂ) ^ k r * Complex.I ^ k r) * ((⟪α, (u : E)⟫_ℝ ^ k r : ℝ) : ℂ) := fun u ↦ by
        simp only [Complex.ofReal_pow]
        ring
      simp_rw [hfactor]
      rw [integral_const_mul, integral_complex_ofReal]
      rcases Nat.even_or_odd' (k r) with ⟨m, hm | hm⟩
      · rw [hm, pow_mul Complex.I, Complex.I_sq,
          integral_inner_pow_even_uniformSphereMeasure hd α m, flightTheta_two_mul_add_one]
        push_cast
        ring
      · have heven : 2 * m + 1 + 1 = 2 * (m + 1) := by ring
        rw [hm, integral_inner_pow_odd_uniformSphereMeasure α m, heven, flightTheta_two_mul]
        simp
    have hterm : ∀ k : Fin (n + 1) → ℕ,
        (((M.factorial : ℝ) / (∏ r : Fin (n + 1), ((k r).factorial : ℝ)) : ℝ) : ℂ) *
          (∫ p : (Fin (n + 1) → ℝ) × (Fin (n + 1) → Metric.sphere (0 : E) 1),
            ((∏ r : Fin (n + 1), p.1 r ^ k r : ℝ) : ℂ) *
              ∏ r : Fin (n + 1), ((c : ℂ) * Complex.I * (⟪α, (p.2 r : E)⟫_ℝ : ℂ)) ^ k r
            ∂(dirichletUnitSimplexMeasure n).prod μsph) =
          (((n.factorial : ℝ) * (M.factorial : ℝ) /
            (((n + ∑ r : Fin (n + 1), k r).factorial : ℝ)) *
            (∏ r : Fin (n + 1), flightTheta (Module.finrank ℝ E) c (k r + 1) ‖α‖) : ℝ) : ℂ) := by
      intro k
      rw [hprod_int k, hsphere_term k, ← Complex.ofReal_prod, ← Complex.ofReal_mul,
        ← Complex.ofReal_mul]
      congr 1
      have hden0 : (∏ r : Fin (n + 1), ((k r).factorial : ℝ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun r _ ↦ by positivity
      have hden1 : (((n + ∑ r : Fin (n + 1), k r).factorial : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hden0, hden1]
    dsimp only [radialThetaCompositionSum]
    rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hsum_k : ∑ r : Fin (n + 1), k r = M := (Finset.mem_piAntidiag.mp hk).1
    exact (hterm k).trans (by rw [hsum_k, Complex.ofReal_mul])
  · intro k _
    refine Integrable.const_mul ?_ _
    exact ((integrable_prod_pow_dirichletUnitSimplexMeasure n k).ofReal.mul_prod (hsphere_int k))

private lemma hasSum_charFun_randomFlightJumpMeasure (hd : 1 ≤ Module.finrank ℝ E) (c t : ℝ)
    (n : ℕ) (α : E) :
    HasSum
      (fun M : ℕ ↦
        (((n.factorial : ℝ) / ((n + M).factorial : ℝ) *
          (radialThetaCompositionSum (Module.finrank ℝ E) c ‖α‖ M n * t ^ M) : ℝ) : ℂ))
      (MeasureTheory.charFun (randomFlightJumpMeasure E c t n) α) := by
  let _ : IsProbabilityMeasure (randomFlightJumpMeasure E c 1 n) :=
    isProbabilityMeasure_randomFlightJumpMeasure E hd c 1 n
  rw [randomFlightJumpMeasure_eq_map_smul,
    MeasureTheory.charFun_map_smul (μ := randomFlightJumpMeasure E c 1 n) t α,
    MeasureTheory.charFun_apply]
  let F : ℕ → E → ℂ := fun M v ↦
    (Complex.I * (⟪α, v⟫_ℝ : ℂ)) ^ M * ((t ^ M / (M.factorial : ℝ) : ℝ) : ℂ)
  have hae : ∀ᵐ v ∂randomFlightJumpMeasure E c 1 n, ‖v‖ ≤ |c| := by
    simpa [mul_one, mem_closedBall, dist_zero_right] using
      ae_mem_closedBall_abs_randomFlightJumpMeasure E hd c 1 n
  have hF_bound : ∀ M : ℕ, ∀ᵐ v ∂randomFlightJumpMeasure E c 1 n,
      ‖F M v‖ ≤ (|c| * ‖α‖ * |t|) ^ M / (M.factorial : ℝ) := by
    intro M
    filter_upwards [hae] with v hv
    have hinner : |⟪α, v⟫_ℝ| ≤ |c| * ‖α‖ := by
      calc
        |⟪α, v⟫_ℝ| ≤ ‖α‖ * ‖v‖ := abs_real_inner_le_norm α v
        _ ≤ ‖α‖ * |c| := mul_le_mul_of_nonneg_left hv (norm_nonneg α)
        _ = |c| * ‖α‖ := mul_comm _ _
    simp only [F, norm_mul, norm_pow, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
    calc
      |⟪α, v⟫_ℝ| ^ M * (|t| ^ M / (M.factorial : ℝ)) =
          (|⟪α, v⟫_ℝ| * |t|) ^ M / (M.factorial : ℝ) := by rw [mul_pow]; ring
      _ ≤ (|c| * ‖α‖ * |t|) ^ M / (M.factorial : ℝ) :=
          div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (by positivity)
              (mul_le_mul_of_nonneg_right hinner (abs_nonneg t)) M)
            (by positivity)
  have hF_int : ∀ M : ℕ, Integrable (F M) (randomFlightJumpMeasure E c 1 n) := fun M ↦
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop))
      ((|c| * ‖α‖ * |t|) ^ M / (M.factorial : ℝ)) (hF_bound M)
  have hF_sum : Summable fun M ↦ ∫ v, ‖F M v‖ ∂randomFlightJumpMeasure E c 1 n := by
    refine Summable.of_nonneg_of_le
      (fun M ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun M ↦ ?_)
      (NormedSpace.expSeries_div_hasSum_exp (|c| * ‖α‖ * |t|)).summable
    calc
      ∫ v, ‖F M v‖ ∂randomFlightJumpMeasure E c 1 n ≤
          ∫ _v, (|c| * ‖α‖ * |t|) ^ M / (M.factorial : ℝ)
            ∂randomFlightJumpMeasure E c 1 n :=
        integral_mono_ae (hF_int M).norm (integrable_const _) (hF_bound M)
      _ = (|c| * ‖α‖ * |t|) ^ M / (M.factorial : ℝ) := by simp
  have hexp : (∫ v, Complex.exp ((⟪v, t • α⟫_ℝ : ℂ) * Complex.I)
      ∂randomFlightJumpMeasure E c 1 n) =
      ∫ v, (∑' M : ℕ, F M v) ∂randomFlightJumpMeasure E c 1 n := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    have harg : (⟪v, t • α⟫_ℝ : ℂ) * Complex.I =
        ((t : ℂ) * (Complex.I * (⟪α, v⟫_ℝ : ℂ))) := by
      rw [real_inner_smul_right, real_inner_comm]
      push_cast
      ring
    dsimp only
    rw [harg, Complex.exp_eq_exp_ℂ, ← (NormedSpace.expSeries_div_hasSum_exp _).tsum_eq]
    refine tsum_congr fun M ↦ ?_
    simp only [F, mul_pow, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
    ring
  have hterm : ∀ M : ℕ, (∫ v, F M v ∂randomFlightJumpMeasure E c 1 n) =
      (((n.factorial : ℝ) / ((n + M).factorial : ℝ) *
        (radialThetaCompositionSum (Module.finrank ℝ E) c ‖α‖ M n * t ^ M) : ℝ) : ℂ) := by
    intro M
    simp_rw [F]
    rw [integral_mul_const, integral_iterated_inner_unitJump E hd c n M α, ← Complex.ofReal_mul]
    congr 1
    have hM0 : (M.factorial : ℝ) ≠ 0 := by positivity
    have hNM0 : (((n + M).factorial : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hM0, hNM0]
  rw [hexp]
  simpa only [hterm] using hasSum_integral_of_summable_integral_norm hF_int hF_sum

end RandomFlight

/-! ### Composition identity and full Markov random flight law -/

private lemma radialThetaCompositionSum_zero_right (d : ℕ) (c r : ℝ) (M : ℕ) :
    radialThetaCompositionSum d c r M 0 = flightTheta d c (M + 1) r := by
  unfold radialThetaCompositionSum
  have huniv : Finset.piAntidiag (Finset.univ : Finset (Fin 1)) M = {fun _ : Fin 1 ↦ M} := by
    ext k
    simp only [Finset.mem_piAntidiag, Finset.mem_univ, Fin.sum_univ_one, Finset.mem_singleton]
    constructor
    · intro hk
      ext i
      fin_cases i
      exact hk.1
    · rintro rfl
      exact ⟨rfl, fun _ _ ↦ trivial⟩
  rw [huniv, Finset.sum_singleton, Fin.prod_univ_one]

private def piAntidiagSuccEquiv (M n : ℕ) :
    (a : Finset.range (M + 1)) ×
      Finset.piAntidiag (Finset.univ : Finset (Fin (n + 1))) (M - (a : ℕ)) ≃
    Finset.piAntidiag (Finset.univ : Finset (Fin (n + 2))) M where
  toFun p :=
    ⟨Fin.cons (p.1 : ℕ) (p.2 : Fin (n + 1) → ℕ), by
      rw [Finset.mem_piAntidiag]
      refine ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩
      have ha : (p.1 : ℕ) ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp p.1.property)
      have hk : ∑ j : Fin (n + 1), (p.2 : Fin (n + 1) → ℕ) j = M - (p.1 : ℕ) :=
        (Finset.mem_piAntidiag.mp p.2.property).1
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      omega⟩
  invFun k :=
    have hk_sum : ∑ j : Fin (n + 2), (k : Fin (n + 2) → ℕ) j = M :=
      (Finset.mem_piAntidiag.mp k.property).1
    have hk_split :
        (k : Fin (n + 2) → ℕ) 0 + ∑ j : Fin (n + 1), (k : Fin (n + 2) → ℕ) j.succ = M := by
      simpa [Fin.sum_univ_succ] using hk_sum
    have hk0 : (k : Fin (n + 2) → ℕ) 0 ≤ M := by omega
    ⟨⟨(k : Fin (n + 2) → ℕ) 0, Finset.mem_range.mpr (Nat.lt_succ_of_le hk0)⟩,
     ⟨fun j : Fin (n + 1) ↦ (k : Fin (n + 2) → ℕ) j.succ, by
      rw [Finset.mem_piAntidiag]
      refine ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩
      dsimp only
      omega⟩⟩
  left_inv p := by
    ext <;> simp
  right_inv k := by
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp

private lemma radialThetaCompositionSum_succ_right (d : ℕ) (c r : ℝ) (M n : ℕ) :
    radialThetaCompositionSum d c r M (n + 1) =
      ∑ a ∈ Finset.range (M + 1),
        flightTheta d c (a + 1) r * radialThetaCompositionSum d c r (M - a) n := by
  unfold radialThetaCompositionSum
  rw [← Finset.sum_coe_sort (Finset.piAntidiag _ M),
    ← Equiv.sum_comp (piAntidiagSuccEquiv M n)
      (fun k : Finset.piAntidiag (Finset.univ : Finset (Fin (n + 2))) M ↦
        ∏ j : Fin (n + 2), flightTheta d c ((k : Fin (n + 2) → ℕ) j + 1) r),
    Fintype.sum_sigma, ← Finset.sum_coe_sort (Finset.range (M + 1)) _]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_coe_sort
    (Finset.piAntidiag (Finset.univ : Finset (Fin (n + 1))) (M - a)) _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [piAntidiagSuccEquiv, Equiv.coe_fn_mk]
  rw [Fin.prod_univ_succ]
  simp

private lemma card_piAntidiag_fin (M n : ℕ) :
    (Finset.piAntidiag (Finset.univ : Finset (Fin (n + 1))) M).card = (n + M).choose n := by
  induction n generalizing M with
  | zero =>
    have hset : Finset.piAntidiag (Finset.univ : Finset (Fin 1)) M = {fun _ : Fin 1 ↦ M} := by
      ext k
      simp only [Finset.mem_piAntidiag, Finset.mem_univ, Fin.sum_univ_one, Finset.mem_singleton]
      constructor
      · intro hk
        ext i
        fin_cases i
        exact hk.1
      · rintro rfl
        exact ⟨rfl, fun _ _ ↦ trivial⟩
    rw [hset, Finset.card_singleton]
    simp
  | succ n ih =>
    have hrev : ∀ m : ℕ, ∑ a ∈ Finset.range (m + 1), (n + (m - a)).choose n =
        ∑ k ∈ Finset.range (m + 1), (n + k).choose n := by
      intro m
      rw [← Finset.sum_range_reflect (fun k ↦ (n + k).choose n) (m + 1)]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      congr 2
    have hcard := Fintype.card_congr (piAntidiagSuccEquiv M n)
    simp only [Fintype.card_coe, Fintype.card_sigma] at hcard
    rw [← hcard]
    clear hcard
    simp_rw [ih]
    rw [Finset.sum_coe_sort (Finset.range (M + 1)) (fun a ↦ (n + (M - a)).choose n), hrev M]
    induction M with
    | zero => simp
    | succ M ihM =>
      rw [Finset.sum_range_succ, ihM, show n + 1 + (M + 1) = (n + (M + 1)) + 1 by omega,
        Nat.choose_succ_succ, show n + 1 + M = (n + M) + 1 by omega]
      rw [show n + (M + 1) = (n + M) + 1 by omega, Nat.choose_succ_succ, Nat.add_comm]

private lemma sum_pow_mul_radialThetaCompositionSum_eq_flightGamma (d : ℕ) (c lam r : ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1),
      lam ^ n * radialThetaCompositionSum d c r (N - n) n =
      flightGamma d c lam (N + 1) r := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    rcases N with _ | M
    · simp [radialThetaCompositionSum_zero_right]
    · have h2 : 2 ≤ M + 2 := by omega
      rw [flightGamma_of_two_le d c lam h2 r, Finset.sum_range_succ']
      simp only [Nat.sub_zero, pow_zero, one_mul, radialThetaCompositionSum_zero_right]
      have hsubM : M + 2 - 1 = M + 1 := by omega
      rw [hsubM, add_comm]
      congr 1
      have hshift : ∑ k ∈ Finset.range (M + 1),
          lam ^ (k + 1) * radialThetaCompositionSum d c r (M + 1 - (k + 1)) (k + 1) =
          lam * ∑ k ∈ Finset.range (M + 1),
            lam ^ k * ∑ a ∈ Finset.range (M - k + 1),
              flightTheta d c (a + 1) r * radialThetaCompositionSum d c r (M - k - a) k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hsub : M + 1 - (k + 1) = M - k := by omega
        rw [hsub, radialThetaCompositionSum_succ_right, pow_succ', mul_assoc]
      rw [hshift]
      congr 1
      let P := (Finset.range (M + 1)).sigma fun k ↦ Finset.range (M - k + 1)
      let Q := (Finset.Icc 1 (M + 1)).sigma fun j ↦ Finset.range (M + 2 - j)
      have hbij : Finset.sum P (fun p ↦ lam ^ p.1 *
          (flightTheta d c (p.2 + 1) r * radialThetaCompositionSum d c r (M - p.1 - p.2) p.1)) =
          Finset.sum Q (fun q ↦ flightTheta d c q.1 r *
            (lam ^ q.2 * radialThetaCompositionSum d c r (M + 1 - q.1 - q.2) q.2)) := by
        refine Finset.sum_bij (fun p _ ↦ (⟨p.2 + 1, p.1⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
        · intro p hp
          rcases p with ⟨k, a⟩
          rcases Finset.mem_sigma.mp hp with ⟨hk, ha⟩
          rw [Finset.mem_range] at hk ha
          rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range]
          dsimp only at *
          exact ⟨⟨by omega, by omega⟩, by omega⟩
        · intro p₁ _ p₂ _ h
          rcases p₁ with ⟨k₁, a₁⟩
          rcases p₂ with ⟨k₂, a₂⟩
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
          have hk : k₁ = k₂ := h.2
          have ha : a₁ = a₂ := by omega
          subst hk ha
          rfl
        · intro q hq
          rcases q with ⟨j, k⟩
          rcases Finset.mem_sigma.mp hq with ⟨hj, hk⟩
          rw [Finset.mem_Icc] at hj
          rw [Finset.mem_range] at hk
          refine ⟨⟨k, j - 1⟩, ?_, ?_⟩
          · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range]
            dsimp only at *
            exact ⟨by omega, by omega⟩
          · simp only [Sigma.mk.inj_iff, heq_eq_eq]
            dsimp only at *
            exact ⟨by omega, trivial⟩
        · intro p hp
          rcases p with ⟨k, a⟩
          rcases Finset.mem_sigma.mp hp with ⟨hk, ha⟩
          rw [Finset.mem_range] at hk ha
          dsimp only at *
          have hsub : M + 1 - (a + 1) - k = M - k - a := by omega
          rw [hsub]
          ring
      rw [Finset.sum_sigma, Finset.sum_sigma] at hbij
      dsimp only at hbij
      simp_rw [← Finset.mul_sum] at hbij
      rw [hbij]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      rw [mul_comm (flightTheta d c j r)]
      congr 1
      have hsub1 : M + 2 - j = (M + 1 - j) + 1 := by omega
      rw [hsub1, ih (M + 1 - j) (by omega)]

private lemma abs_radialThetaCompositionSum_le {d : ℕ} (hd : 1 ≤ d) (c r : ℝ) (M n : ℕ) :
    |radialThetaCompositionSum d c r M n| ≤
      ((n + M).choose n : ℝ) * (|c| * |r|) ^ M := by
  unfold radialThetaCompositionSum
  calc
    |∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (n + 1))) M,
        ∏ j : Fin (n + 1), flightTheta d c (k j + 1) r| ≤
        ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (n + 1))) M,
          |∏ j : Fin (n + 1), flightTheta d c (k j + 1) r| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (n + 1))) M, (|c| * |r|) ^ M := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hsum_k : ∑ j : Fin (n + 1), k j = M := (Finset.mem_piAntidiag.mp hk).1
        rw [Finset.abs_prod]
        calc
          ∏ j : Fin (n + 1), |flightTheta d c (k j + 1) r| ≤
              ∏ j : Fin (n + 1), (|c| * |r|) ^ k j := by
            refine prod_le_prod_of_nonneg _ _ _ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ ?_
            rcases Nat.even_or_odd' (k j) with ⟨m, hm | hm⟩
            · rw [hm, flightTheta_two_mul_add_one, abs_mul, abs_mul, abs_neg_one_pow, one_mul,
                abs_of_nonneg (ascPochhammer_half_div_nonneg d m), abs_pow, abs_mul]
              exact mul_le_of_le_one_left (by positivity) (ascPochhammer_half_div_le_one hd m)
            · have heven : 2 * m + 1 + 1 = 2 * (m + 1) := by ring
              rw [hm, heven, flightTheta_two_mul, abs_zero]
              positivity
          _ = (|c| * |r|) ^ (∑ j : Fin (n + 1), k j) := by rw [Finset.prod_pow_eq_pow_sum]
          _ = (|c| * |r|) ^ M := by rw [hsum_k]
    _ = ((Finset.piAntidiag (Finset.univ : Finset (Fin (n + 1))) M).card : ℝ) *
          (|c| * |r|) ^ M := by simp
    _ = ((n + M).choose n : ℝ) * (|c| * |r|) ^ M := by rw [card_piAntidiag_fin]

private def sigmaAntidiagonalEquiv : (Σ N : ℕ, Finset.antidiagonal N) ≃ ℕ × ℕ where
  toFun q := (q.2 : ℕ × ℕ)
  invFun p := ⟨p.1 + p.2, ⟨p, Finset.mem_antidiagonal.mpr rfl⟩⟩
  left_inv q := by
    rcases q with ⟨N, ⟨p, hp⟩⟩
    have hN : p.1 + p.2 = N := Finset.mem_antidiagonal.mp hp
    subst hN
    rfl
  right_inv _ := rfl

section FlightLaw

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Probability distribution on `E` of the symmetric Markov random flight at time `t` with
constant speed `c` and Poisson switching intensity `lam`, defined as the Poisson mixture of the
`n`-jump conditional distributions `randomFlightJumpMeasure E c t n`. -/
def randomFlightMeasure (c lam t : ℝ) : Measure E :=
  Measure.sum fun n : ℕ ↦
    ENNReal.ofReal (Real.exp (-(lam * t)) * (lam * t) ^ n / (n.factorial : ℝ)) •
      randomFlightJumpMeasure E c t n

/-- At time `t = 0`, `randomFlightMeasure E c lam 0` is the Dirac mass at `0`. -/
@[simp]
theorem randomFlightMeasure_zero_time (hd : 1 ≤ Module.finrank ℝ E) (c lam : ℝ) :
    randomFlightMeasure E c lam 0 = Measure.dirac 0 := by
  refine Measure.ext fun s hs ↦ ?_
  rw [randomFlightMeasure, Measure.sum_apply _ hs, tsum_eq_single 0]
  · simp [randomFlightJumpMeasure_zero_time E hd]
  · intro n hn
    rcases n with _ | n
    · exact absurd rfl hn
    · simp [zero_pow (Nat.succ_ne_zero n)]

/-- When `1 ≤ Module.finrank ℝ E`, `0 ≤ lam`, and `0 ≤ t`, `randomFlightMeasure E c lam t` is a
probability measure. -/
theorem isProbabilityMeasure_randomFlightMeasure (hd : 1 ≤ Module.finrank ℝ E) {lam : ℝ}
    (hlam : 0 ≤ lam) {t : ℝ} (ht : 0 ≤ t) (c : ℝ) :
    IsProbabilityMeasure (randomFlightMeasure E c lam t) := by
  refine ⟨?_⟩
  rw [randomFlightMeasure, Measure.sum_apply_of_countable]
  have hterm : ∀ n : ℕ,
      (ENNReal.ofReal (Real.exp (-(lam * t)) * (lam * t) ^ n / (n.factorial : ℝ)) •
        randomFlightJumpMeasure E c t n) Set.univ =
        ENNReal.ofReal (Real.exp (-(lam * t)) * ((lam * t) ^ n / (n.factorial : ℝ))) := fun n ↦ by
    have _ : IsProbabilityMeasure (randomFlightJumpMeasure E c t n) :=
      isProbabilityMeasure_randomFlightJumpMeasure E hd c t n
    simp [mul_div_assoc]
  simp_rw [hterm]
  have hsum : HasSum
      (fun n : ℕ ↦ Real.exp (-(lam * t)) * ((lam * t) ^ n / (n.factorial : ℝ))) 1 := by
    have hexp : HasSum (fun n : ℕ ↦ (lam * t) ^ n / (n.factorial : ℝ)) (Real.exp (lam * t)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp (lam * t)
    simpa [← Real.exp_add] using hexp.mul_left (Real.exp (-(lam * t)))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsum.summable, hsum.tsum_eq,
    ENNReal.ofReal_one]

/-- Almost surely under `randomFlightMeasure E c lam t` (when `1 ≤ finrank ℝ E`, `0 ≤ c`,
`0 ≤ lam`, `0 ≤ t`), the particle position lies in the closed ball
`Metric.closedBall (0 : E) (c * t)`. -/
theorem ae_mem_closedBall_randomFlightMeasure (hd : 1 ≤ Module.finrank ℝ E) {c : ℝ} (hc : 0 ≤ c)
    {lam : ℝ} (_hlam : 0 ≤ lam) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ x ∂randomFlightMeasure E c lam t, x ∈ Metric.closedBall (0 : E) (c * t) := by
  rw [ae_iff, randomFlightMeasure]
  have hsum := Measure.sum_apply
    (fun n : ℕ ↦ ENNReal.ofReal (Real.exp (-(lam * t)) * (lam * t) ^ n / (n.factorial : ℝ)) •
      randomFlightJumpMeasure E c t n)
    (measurableSet_closedBall (x := (0 : E)) (ε := c * t)).compl
  refine hsum.trans (tsum_eq_zero_iff.mpr fun n ↦ ?_)
  have hn : (randomFlightJumpMeasure E c t n) (Metric.closedBall (0 : E) (c * t))ᶜ = 0 :=
    ae_iff.mp (ae_mem_closedBall_randomFlightJumpMeasure E hd hc ht n)
  simp [hn]

/-- For `1 ≤ finrank ℝ E`, `0 ≤ c`, `0 ≤ lam`, `0 ≤ t`, every integer power of the identity on `E`
is integrable (`MemLp id k (randomFlightMeasure E c lam t)`). -/
theorem memLp_id_randomFlightMeasure (hd : 1 ≤ Module.finrank ℝ E) {c : ℝ} (hc : 0 ≤ c)
    {lam : ℝ} (hlam : 0 ≤ lam) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    MemLp (id : E → E) k (randomFlightMeasure E c lam t) := by
  let _ : IsProbabilityMeasure (randomFlightMeasure E c lam t) :=
    isProbabilityMeasure_randomFlightMeasure E hd hlam ht c
  refine MemLp.of_bound aestronglyMeasurable_id (c * t) ?_
  filter_upwards [ae_mem_closedBall_randomFlightMeasure E hd hc hlam ht] with x hx
  simpa [mem_closedBall, dist_zero_right] using hx

/-- **Kolesnik characteristic function series.** For `1 ≤ finrank ℝ E`, `0 ≤ lam`, `0 ≤ t`, and
any `α : E`, the characteristic function of `randomFlightMeasure E c lam t` admits the convergent
time series `∑_{n ≥ 0} exp(-lam * t) * (γ_{n+1}(‖α‖) / n!) * t^n`. -/
theorem hasSum_charFun_randomFlightMeasure (hd : 1 ≤ Module.finrank ℝ E) (c : ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) {t : ℝ} (ht : 0 ≤ t) (α : E) :
    HasSum
      (fun N : ℕ ↦
        (((Real.exp (-(lam * t)) *
          (flightGamma (Module.finrank ℝ E) c lam (N + 1) ‖α‖ /
            (N.factorial : ℝ) * t ^ N) : ℝ)) : ℂ))
      (MeasureTheory.charFun (randomFlightMeasure E c lam t) α) := by
  let w : ℕ → ℝ := fun n ↦ Real.exp (-(lam * t)) * (lam * t) ^ n / (n.factorial : ℝ)
  have hw_nonneg : ∀ n : ℕ, 0 ≤ w n := fun n ↦ by positivity
  let term : ℕ × ℕ → ℂ := fun p ↦
    (((Real.exp (-(lam * t)) *
      (lam ^ p.1 * radialThetaCompositionSum (Module.finrank ℝ E) c ‖α‖ p.2 p.1 *
        t ^ (p.1 + p.2) / ((p.1 + p.2).factorial : ℝ)) : ℝ)) : ℂ)
  have hanti_bound : ∀ N : ℕ,
      ∑ p ∈ Finset.antidiagonal N, ‖term p‖ ≤
        Real.exp (-(lam * t)) *
          (((|lam| + |c| * ‖α‖) * |t|) ^ N / (N.factorial : ℝ)) := by
    intro N
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hbin :
        ∑ n ∈ Finset.range (N + 1),
          (N.choose n : ℝ) * |lam| ^ n * (|c| * ‖α‖) ^ (N - n) *
            (|t| ^ N / (N.factorial : ℝ)) =
          ((|lam| + |c| * ‖α‖) * |t|) ^ N / (N.factorial : ℝ) := by
      have h1 :
          ∑ n ∈ Finset.range (N + 1),
            (N.choose n : ℝ) * |lam| ^ n * (|c| * ‖α‖) ^ (N - n) *
              (|t| ^ N / (N.factorial : ℝ)) =
            (∑ n ∈ Finset.range (N + 1),
              |lam| ^ n * (|c| * ‖α‖) ^ (N - n) * (N.choose n : ℝ)) *
              (|t| ^ N / (N.factorial : ℝ)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        ring
      rw [h1, ← add_pow, mul_pow]
      ring
    rw [← hbin, Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hnN : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have hadd : n + (N - n) = N := Nat.add_sub_cancel' hnN
    simp only [term, hadd, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_pos (Real.exp_pos _), abs_pow, Nat.abs_cast]
    have hcomp := abs_radialThetaCompositionSum_le hd c ‖α‖ (N - n) n
    rw [hadd] at hcomp
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
    calc
      |lam| ^ n * |radialThetaCompositionSum (Module.finrank ℝ E) c ‖α‖ (N - n) n| *
          |t| ^ N / (N.factorial : ℝ) ≤
        |lam| ^ n * (((N.choose n : ℝ) * (|c| * |‖α‖|) ^ (N - n))) *
          |t| ^ N / (N.factorial : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left hcomp (by positivity)
      _ = (N.choose n : ℝ) * |lam| ^ n * (|c| * ‖α‖) ^ (N - n) *
          (|t| ^ N / (N.factorial : ℝ)) := by
        rw [abs_norm]
        ring
  have hanti_sum : Summable fun N : ℕ ↦ ∑ p ∈ Finset.antidiagonal N, ‖term p‖ := by
    refine Summable.of_nonneg_of_le
      (fun N ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      hanti_bound
      ((NormedSpace.expSeries_div_hasSum_exp ((|lam| + |c| * ‖α‖) * |t|)).summable.mul_left _)
  have hsigma_norm :
      Summable (fun q : Σ N : ℕ, Finset.antidiagonal N ↦ ‖term (sigmaAntidiagonalEquiv q)‖) := by
    refine (summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mpr ⟨?_, ?_⟩
    · intro N
      exact (hasSum_fintype fun p : Finset.antidiagonal N ↦
        ‖term (sigmaAntidiagonalEquiv ⟨N, p⟩)‖).summable
    · refine hanti_sum.congr fun N ↦ ?_
      rw [tsum_fintype, ← Finset.sum_coe_sort (Finset.antidiagonal N) (fun p : ℕ × ℕ ↦ ‖term p‖)]
      rfl
  have hterm_summable : Summable term :=
    (sigmaAntidiagonalEquiv.summable_iff).mp (Summable.of_norm hsigma_norm)
  have hdiag : HasSum
      (fun N : ℕ ↦
        (((Real.exp (-(lam * t)) *
          (flightGamma (Module.finrank ℝ E) c lam (N + 1) ‖α‖ /
            (N.factorial : ℝ) * t ^ N) : ℝ)) : ℂ))
      (∑' p : ℕ × ℕ, term p) := by
    have hsigma_has :
        HasSum (fun q : Σ N : ℕ, Finset.antidiagonal N ↦ term (sigmaAntidiagonalEquiv q))
          (∑' p : ℕ × ℕ, term p) :=
      (sigmaAntidiagonalEquiv.hasSum_iff).mpr hterm_summable.hasSum
    have h2 : HasSum (fun N : ℕ ↦ ∑ p ∈ Finset.antidiagonal N, term p) (∑' p : ℕ × ℕ, term p) := by
      refine hsigma_has.sigma fun N ↦ ?_
      rw [← Finset.sum_coe_sort (Finset.antidiagonal N) term]
      exact hasSum_fintype fun p : Finset.antidiagonal N ↦ term (p : ℕ × ℕ)
    refine h2.congr_fun fun N ↦ ?_
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hinner : ∀ n ∈ Finset.range (N + 1),
        term (n, N - n) =
          (((Real.exp (-(lam * t)) * (t ^ N / (N.factorial : ℝ)) : ℝ) : ℂ) *
            ((lam ^ n *
              radialThetaCompositionSum (Module.finrank ℝ E) c ‖α‖ (N - n) n : ℝ) : ℂ)) := by
      intro n hn
      have hnN : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      have hadd : n + (N - n) = N := Nat.add_sub_cancel' hnN
      simp only [term, hadd, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
        Complex.ofReal_natCast]
      ring
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, ← Complex.ofReal_sum,
      sum_pow_mul_radialThetaCompositionSum_eq_flightGamma]
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
    ring
  have hrow : ∀ n : ℕ, HasSum (fun M : ℕ ↦ term (n, M))
      (((w n : ℝ) : ℂ) * MeasureTheory.charFun (randomFlightJumpMeasure E c t n) α) := by
    intro n
    have hM := (hasSum_charFun_randomFlightJumpMeasure E hd c t n α).mul_left ((w n : ℝ) : ℂ)
    refine hM.congr_fun fun M ↦ ?_
    have hn0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hpow : (t : ℂ) ^ (n + M) = (t : ℂ) ^ n * (t : ℂ) ^ M := pow_add _ n M
    simp only [term, w, mul_pow, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_natCast, hpow]
    rw [← mul_div_mul_right _ _ hn0]
    ring
  have hcol : HasSum
      (fun n : ℕ ↦ ((w n : ℝ) : ℂ) * MeasureTheory.charFun (randomFlightJumpMeasure E c t n) α)
      (∑' p : ℕ × ℕ, term p) :=
    hterm_summable.hasSum.prod_fiberwise hrow
  have hchar : HasSum
      (fun n : ℕ ↦ ((w n : ℝ) : ℂ) * MeasureTheory.charFun (randomFlightJumpMeasure E c t n) α)
      (MeasureTheory.charFun (randomFlightMeasure E c lam t) α) := by
    rw [MeasureTheory.charFun_apply, randomFlightMeasure]
    have hint : Integrable (fun x : E ↦ Complex.exp ((⟪x, α⟫_ℝ : ℂ) * Complex.I))
        (Measure.sum fun n : ℕ ↦ ENNReal.ofReal (w n) • randomFlightJumpMeasure E c t n) := by
      refine integrable_sum_measure (fun n ↦ ?_) ?_
      · have _ : IsProbabilityMeasure (randomFlightJumpMeasure E c t n) :=
          isProbabilityMeasure_randomFlightJumpMeasure E hd c t n
        have _ : IsFiniteMeasure (ENNReal.ofReal (w n) • randomFlightJumpMeasure E c t n) :=
          ⟨by simp⟩
        exact Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
          (Filter.Eventually.of_forall fun x ↦ by
            rw [Complex.norm_exp]
            simp)
      · have hnorm : ∀ n : ℕ,
            (∫ x : E, ‖Complex.exp ((⟪x, α⟫_ℝ : ℂ) * Complex.I)‖
              ∂(ENNReal.ofReal (w n) • randomFlightJumpMeasure E c t n)) = w n := fun n ↦ by
          have _ : IsProbabilityMeasure (randomFlightJumpMeasure E c t n) :=
            isProbabilityMeasure_randomFlightJumpMeasure E hd c t n
          rw [integral_smul_measure, ENNReal.toReal_ofReal (hw_nonneg n)]
          simp [Complex.norm_exp]
        simp_rw [hnorm]
        have hexp : Summable fun n : ℕ ↦ (lam * t) ^ n / (n.factorial : ℝ) :=
          (NormedSpace.expSeries_div_hasSum_exp (lam * t)).summable
        simpa [w, mul_div_assoc] using hexp.mul_left (Real.exp (-(lam * t)))
    have hsum := MeasureTheory.hasSum_integral_measure hint
    refine hsum.congr_fun fun n ↦ ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hw_nonneg n), Complex.real_smul,
      MeasureTheory.charFun_apply]
  have heq : MeasureTheory.charFun (randomFlightMeasure E c lam t) α = ∑' p : ℕ × ℕ, term p :=
    hchar.unique hcol
  exact heq ▸ hdiag

/-- Closed-form `tsum` evaluation of the characteristic function of `randomFlightMeasure E c lam t`
for `1 ≤ finrank ℝ E`, `0 ≤ lam`, and `0 ≤ t`. -/
theorem charFun_randomFlightMeasure (hd : 1 ≤ Module.finrank ℝ E) (c : ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) {t : ℝ} (ht : 0 ≤ t) (α : E) :
    MeasureTheory.charFun (randomFlightMeasure E c lam t) α =
      ∑' N : ℕ,
        (((Real.exp (-(lam * t)) *
          (flightGamma (Module.finrank ℝ E) c lam (N + 1) ‖α‖ /
            (N.factorial : ℝ) * t ^ N) : ℝ)) : ℂ) :=
  (hasSum_charFun_randomFlightMeasure E hd c hlam ht α).tsum_eq.symm

end FlightLaw

end PaperLib.ProbabilityTheory
