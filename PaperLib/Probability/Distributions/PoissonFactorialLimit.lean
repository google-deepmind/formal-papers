module

public import PaperLib.Probability.Distributions.CountConvergence
public import PaperLib.Probability.Moments.Central
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Probability.Distributions.Exponential

import TauCeti.Probability.Distributions.Gumbel.Moments

/-!
# Bonferroni Falling-Factorial Sieves, Poisson Factorial-Moment Limits, and Log-Exponential Variance

Bonferroni falling-factorial sieves, univariate and multivariate factorial-moment criteria for
Poisson convergence over arbitrary filters, exact log-exponential variance and second-moment
formulas, and binomial / Dirac witnesses:

- **Bonferroni falling-factorial sieves**: partial alternating binomial sums, the Chover--Ney /
  Bollobás identity, nonnegative even-order upper and odd-order lower bounds on point-mass
  indicators, integrated bounds on finite measure spaces, indicator-sum falling-factorial moments,
  and classical Bonferroni union inequalities.
- **Univariate and multivariate Poisson factorial-moment convergence**: over any filter `l` and
  varying probability spaces `(Ω i, P i)`, falling-factorial moment convergence to `(y : ℝ) ^ r`
  yields PMF, zero-hit, `TendstoInDistribution`, `ProbabilityMeasure ℕ`, and `tvDist → 0`
  convergence; Chu--Vandermonde identities extend this to joint factorial moments, giving sum,
  joint zero-hit, and joint independent-Poisson PMF convergence.
- **Log-exponential variance and witnesses**: `Var[Real.log; expMeasure r] = π ^ 2 / 6` (`r > 0`),
  `∫ x, (Real.log x) ^ 2 ∂expMeasure 1 = γ ^ 2 + π ^ 2 / 6`, the Poisson law of rare events,
  and a second-moment sharpness witness on `Measure.dirac 2`.

## Main declarations

- `ProbabilityTheory.sum_neg_one_pow_mul_choose`, `ProbabilityTheory.choose_mul_choose_sub`,
  `ProbabilityTheory.alternating_descPochhammer_eval_eq`,
  `ProbabilityTheory.indicator_eq_le_alternating_descPochhammer`,
  `ProbabilityTheory.alternating_descPochhammer_even_nonneg`,
  `ProbabilityTheory.alternating_descPochhammer_le_indicator_eq`,
  `ProbabilityTheory.measureReal_eq_le_alternating_factorialMoment`,
  `ProbabilityTheory.alternating_factorialMoment_le_measureReal_eq`,
  `ProbabilityTheory.measureReal_eq_zero_le_alternating_factorialMoment`,
  `ProbabilityTheory.alternating_factorialMoment_le_measureReal_eq_zero`,
  `ProbabilityTheory.descPochhammer_eval_sum_indicator`,
  `ProbabilityTheory.factorialMoment_sum_indicator_eq_powersetCard`,
  `ProbabilityTheory.factorialMoment_sum_indicator_eq_inj`,
  `ProbabilityTheory.bonferroni_union_lower`, `ProbabilityTheory.bonferroni_union_upper`.
- `Polynomial.descPochhammer_eval_add`, `Polynomial.descPochhammer_eval_sum`,
  `ProbabilityTheory.tendsto_probReal_eq_poissonMeasure_of_tendsto_factorialMoment`,
  `ProbabilityTheory.tendsto_probReal_eq_zero_exp_of_tendsto_factorialMoment`,
  `ProbabilityTheory.tendstoInDistribution_poissonMeasure_of_tendsto_factorialMoment`,
  `ProbabilityTheory.tendsto_probabilityMeasure_poissonMeasure_of_tendsto_factorialMoment`,
  `ProbabilityTheory.tendsto_tvDist_poissonMeasure_of_tendsto_factorialMoment`,
  `ProbabilityTheory.tendsto_factorialMoment_sum_of_tendsto_joint_factorialMoment`,
  `ProbabilityTheory.tendsto_probReal_forall_eq_zero_of_tendsto_joint_factorialMoment`,
  `ProbabilityTheory.tendsto_probReal_forall_eq_of_tendsto_joint_factorialMoment`.
- `ProbabilityTheory.variance_log_expMeasure_one`, `ProbabilityTheory.variance_log_expMeasure`,
  `ProbabilityTheory.integral_sq_log_expMeasure`,
  `ProbabilityTheory.integral_sq_log_expMeasure_one`,
  `ProbabilityTheory.factorialMoment_natCast_binomial`,
  `ProbabilityTheory.tendsto_binomial_poissonMeasure`,
  `ProbabilityTheory.tendsto_tvDist_binomial_poissonMeasure`,
  `ProbabilityTheory.tendsto_binomial_div_poissonMeasure`,
  `ProbabilityTheory.exists_factorialMoment_match_two_ne_poissonMeasure`.

## References

* Partha S. Dey, Jaya M. Manthripragada, *Limit Theorems for the Complete Feedback Card Guessing
  Game*, arXiv:2610.17479 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Nat ProbabilityTheory Topology

namespace Polynomial

private lemma descPochhammer_eval_eq_smeval {R : Type*} [Ring R] (k : ℕ) (x : R) :
    (descPochhammer R k).eval x = (descPochhammer ℤ k).smeval x := by
  rw [← descPochhammer_map (Int.castRingHom R), eval_map, ← algebraMap_int_eq, ← aeval_def,
    aeval_eq_smeval]

/-- **Binary Chu--Vandermonde identity** for descending Pochhammer polynomials over any commutative
ring `R`: `(a + b)_{(n)} = ∑_{j=0}^n C(n, j) (a)_{(j)} (b)_{(n - j)}`. -/
theorem descPochhammer_eval_add {R : Type*} [CommRing R] (a b : R) (n : ℕ) :
    (descPochhammer R n).eval (a + b) = ∑ j ∈ Finset.range (n + 1),
      (n.choose j : R) * (descPochhammer R j).eval a * (descPochhammer R (n - j)).eval b := by
  simp_rw [descPochhammer_eval_eq_smeval]
  rw [Ring.descPochhammer_smeval_add n (Commute.all a b),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
      (n.choose i : R) * ((descPochhammer ℤ i).smeval a * (descPochhammer ℤ j).smeval b))]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Multinomial Chu--Vandermonde identity** for descending Pochhammer polynomials over any
commutative ring `R`: `(∑_{k ∈ s} f k)_{(n)}` expands over `Finset.piAntidiag s n`. -/
theorem descPochhammer_eval_sum {κ R : Type*} [DecidableEq κ] [CommRing R]
    (s : Finset κ) (f : κ → R) (n : ℕ) :
    (descPochhammer R n).eval (∑ k ∈ s, f k) = ∑ r ∈ Finset.piAntidiag s n,
      (Nat.multinomial s r : R) * ∏ k ∈ s, (descPochhammer R (r k)).eval (f k) := by
  induction s using Finset.cons_induction generalizing n with
  | empty =>
    cases n with
    | zero => simp
    | succ n =>
      simp only [Finset.sum_empty, Finset.piAntidiag_empty_of_ne_zero (Nat.succ_ne_zero n)]
      exact descPochhammer_ne_zero_eval_zero R (Nat.succ_ne_zero n)
  | cons a s has ih =>
    rw [Finset.sum_cons, Finset.piAntidiag_cons, Finset.sum_disjiUnion]
    have hstep : ∀ p ∈ Finset.antidiagonal n,
        ∑ g ∈ (Finset.piAntidiag s p.2).map
            (addRightEmbedding fun i ↦ if i = a then p.1 else 0),
          (Nat.multinomial (s.cons a has) g : R) *
            ∏ k ∈ s.cons a has, (descPochhammer R (g k)).eval (f k) =
          (n.choose p.1 : R) * (descPochhammer R p.1).eval (f a) *
            (descPochhammer R p.2).eval (∑ k ∈ s, f k) := fun p hp ↦ by
      rw [Finset.sum_map, ih p.2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g hg ↦ ?_
      obtain ⟨hgs, hg0⟩ := Finset.mem_piAntidiag.mp hg
      have hga : g a = 0 := not_imp_comm.mp (hg0 a) has
      have hmult : Nat.multinomial (s.cons a has) (g + fun i ↦ if i = a then p.1 else 0) =
          n.choose p.1 * Nat.multinomial s g := by
        rw [Nat.multinomial_cons has]; simp only [Pi.add_apply, ↓reduceIte, hga, zero_add]
        have hs : ∑ i ∈ s, (g i + if i = a then p.1 else 0) = p.2 :=
          (Finset.sum_congr rfl fun i hi ↦ by
            rw [ite_eq_right (ne_of_mem_of_not_mem hi has), add_zero]).trans hgs
        have hmc : Nat.multinomial s (g + fun i ↦ if i = a then p.1 else 0) =
            Nat.multinomial s g := Nat.multinomial_congr fun i hi ↦ by
          simp [ite_eq_right (ne_of_mem_of_not_mem hi has)]
        rw [hs, Finset.mem_antidiagonal.mp hp, hmc]
      have hprod : ∏ k ∈ s.cons a has,
            (descPochhammer R ((g + fun i ↦ if i = a then p.1 else 0) k)).eval (f k) =
          (descPochhammer R p.1).eval (f a) * ∏ k ∈ s, (descPochhammer R (g k)).eval (f k) := by
        rw [Finset.prod_cons]; simp only [Pi.add_apply, ↓reduceIte, hga, zero_add]
        exact congrArg _ (Finset.prod_congr rfl fun i hi ↦ by
          rw [ite_eq_right (ne_of_mem_of_not_mem hi has), add_zero])
      simp only [addRightEmbedding_apply, hmult, hprod, Nat.cast_mul]; ring
    rw [Finset.sum_congr rfl hstep, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
      (n.choose i : R) * (descPochhammer R i).eval (f a) *
        (descPochhammer R j).eval (∑ k ∈ s, f k)), descPochhammer_eval_add]

end Polynomial

namespace ProbabilityTheory

/-- Exact partial alternating binomial sum: `∑_{k=0}^M (-1)^k C(N, k)` equals `1` if `N = 0` and
`(-1)^M C(N - 1, M)` otherwise. -/
theorem sum_neg_one_pow_mul_choose (N M : ℕ) :
    ∑ k ∈ Finset.range (M + 1), (-1 : ℝ) ^ k * (Nat.choose N k : ℝ) =
      if N = 0 then 1 else (-1 : ℝ) ^ M * (Nat.choose (N - 1) M : ℝ) := by
  cases N with
  | zero => rw [ite_eq_left rfl, Finset.sum_range_succ']; simp [Nat.choose_zero_succ]
  | succ n =>
    rw [ite_eq_right (Nat.succ_ne_zero n), Nat.add_sub_cancel]
    exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n := n) (m := M))

/-- Subset-refinement binomial identity: `C(Z, q) C(Z - q, k) = C(q + k, q) C(Z, q + k)`. -/
theorem choose_mul_choose_sub (Z q k : ℕ) :
    Nat.choose Z q * Nat.choose (Z - q) k = Nat.choose (q + k) q * Nat.choose Z (q + k) := by
  have h := Nat.choose_mul (n := Z) (k := q + k) (s := q) (Nat.le_add_right q k)
  rw [Nat.add_sub_cancel_left] at h; linarith

/-- Pointwise Chover--Ney / Bollobás alternating falling-factorial identity for `Z, q, M : ℕ`:
equals `1` at `Z = q`, `0` at `Z < q`, and `(-1)^M C(Z, q) C(Z - q - 1, M)` at `Z > q`. -/
theorem alternating_descPochhammer_eval_eq (Z q M : ℕ) :
    (q ! : ℝ)⁻¹ * ∑ k ∈ Finset.range (M + 1),
        (-1 : ℝ) ^ k * (descPochhammer ℝ (q + k)).eval (Z : ℝ) / (k ! : ℝ) =
      if Z = q then 1 else if Z < q then 0
      else (-1 : ℝ) ^ M * (Nat.choose Z q : ℝ) * (Nat.choose (Z - q - 1) M : ℝ) := by
  have hterm (k : ℕ) : (q ! : ℝ)⁻¹ *
        ((-1 : ℝ) ^ k * (descPochhammer ℝ (q + k)).eval (Z : ℝ) / (k ! : ℝ)) =
      (Nat.choose Z q : ℝ) * ((-1 : ℝ) ^ k * (Nat.choose (Z - q) k : ℝ)) := by
    have hch : (((q + k)! : ℕ) : ℝ) =
        (Nat.choose (q + k) q : ℝ) * (q ! : ℝ) * (k ! : ℝ) := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right q k)
      rw [Nat.add_sub_cancel_left] at h1; exact_mod_cast h1.symm
    have hmul : (Nat.choose (q + k) q : ℝ) * (Nat.choose Z (q + k) : ℝ) =
        (Nat.choose Z q : ℝ) * (Nat.choose (Z - q) k : ℝ) :=
      mod_cast (choose_mul_choose_sub Z q k).symm
    have hqf : (q ! : ℝ) ≠ 0 := by positivity
    have hkf : (k ! : ℝ) ≠ 0 := by positivity
    rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.cast_mul, hch]
    have hsimp : (q ! : ℝ)⁻¹ * ((-1 : ℝ) ^ k *
          (((Nat.choose (q + k) q : ℝ) * (q ! : ℝ) * (k ! : ℝ)) *
            (Nat.choose Z (q + k) : ℝ)) / (k ! : ℝ)) =
        (-1 : ℝ) ^ k * ((Nat.choose (q + k) q : ℝ) * (Nat.choose Z (q + k) : ℝ)) := by
      field_simp [hqf, hkf]
    rw [hsimp, hmul]; ring
  rw [Finset.mul_sum, Finset.sum_congr rfl fun k _ ↦ hterm k, ← Finset.mul_sum,
    sum_neg_one_pow_mul_choose (Z - q) M]
  by_cases hzq : Z = q
  · subst hzq; simp
  · rw [ite_eq_right hzq]
    by_cases hlt : Z < q
    · rw [ite_eq_left hlt, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]
    · rw [ite_eq_right hlt, ite_eq_right (by omega : Z - q ≠ 0)]; ring

/-- Even-order pointwise upper bound on the point-mass indicator `1_{Z = q}`. -/
theorem indicator_eq_le_alternating_descPochhammer (Z q m : ℕ) :
    ({q} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) Z ≤
      (q ! : ℝ)⁻¹ * ∑ k ∈ Finset.range (2 * m + 1),
        (-1 : ℝ) ^ k * (descPochhammer ℝ (q + k)).eval (Z : ℝ) / (k ! : ℝ) := by
  rw [alternating_descPochhammer_eval_eq]
  by_cases hzq : Z = q
  · subst hzq; simp
  · rw [ite_eq_right hzq, Set.indicator_of_notMem (by simpa using hzq)]
    split_ifs
    · exact le_rfl
    · rw [pow_mul, neg_one_sq, one_pow, one_mul]; positivity

/-- Nonnegativity of the even-order alternating falling-factorial upper bound for all `Z, q, m`. -/
theorem alternating_descPochhammer_even_nonneg (Z q m : ℕ) :
    0 ≤ (q ! : ℝ)⁻¹ * ∑ k ∈ Finset.range (2 * m + 1),
      (-1 : ℝ) ^ k * (descPochhammer ℝ (q + k)).eval (Z : ℝ) / (k ! : ℝ) :=
  (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) Z).trans
    (indicator_eq_le_alternating_descPochhammer Z q m)

/-- Odd-order pointwise lower bound on the point-mass indicator `1_{Z = q}`. -/
theorem alternating_descPochhammer_le_indicator_eq (Z q m : ℕ) :
    (q ! : ℝ)⁻¹ * ∑ k ∈ Finset.range (2 * m + 2),
        (-1 : ℝ) ^ k * (descPochhammer ℝ (q + k)).eval (Z : ℝ) / (k ! : ℝ) ≤
      ({q} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) Z := by
  rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, alternating_descPochhammer_eval_eq]
  by_cases hzq : Z = q
  · subst hzq; simp
  · rw [ite_eq_right hzq, Set.indicator_of_notMem (by simpa using hzq)]
    split_ifs
    · exact le_rfl
    · rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul]
      have hnn : (0 : ℝ) ≤ (Nat.choose Z q : ℝ) *
        (Nat.choose (Z - q - 1) (2 * m + 1) : ℝ) := by positivity
      linarith

private lemma integrable_and_integral_indicator_nullMeasurableSet {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {E : Set Ω} (hE : NullMeasurableSet E P) :
    Integrable (E.indicator (fun _ ↦ (1 : ℝ))) P ∧
      ∫ ω, E.indicator (fun _ ↦ (1 : ℝ)) ω ∂P = P.real E := by
  obtain ⟨t, ht_meas, ht_ae⟩ := hE
  have hind : E.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[P] t.indicator (fun _ ↦ (1 : ℝ)) :=
    ht_ae.mono fun ω hω ↦ by
      by_cases h : ω ∈ t <;> simp [hω, h]
  refine ⟨((integrable_const (1 : ℝ)).indicator ht_meas).congr hind.symm, ?_⟩
  rw [integral_congr_ae hind, show (fun _ : Ω ↦ (1 : ℝ)) = 1 from rfl,
    integral_indicator_one ht_meas, Measure.real, Measure.real, measure_congr ht_ae]

private lemma integrable_and_integral_indicator_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {Z : Ω → ℕ} (hZ : AEMeasurable Z P) (q : ℕ) :
    Integrable (fun ω ↦ ({q} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) (Z ω)) P ∧
      ∫ ω, ({q} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) (Z ω) ∂P =
        P.real {ω | Z ω = q} := by
  have heq : (fun ω ↦ ({q} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) (Z ω)) =
      (Z ⁻¹' {q}).indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; by_cases h : Z ω = q <;> simp [h]
  rw [heq]
  exact integrable_and_integral_indicator_nullMeasurableSet
    (hZ.nullMeasurable (measurableSet_singleton q))

private lemma integral_alternating_descPochhammer {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℕ} (q M : ℕ)
    (hint : ∀ k ≤ M, Integrable (fun ω ↦ (descPochhammer ℝ (q + k)).eval (Z ω : ℝ)) P) :
    Integrable (fun ω ↦ (q ! : ℝ)⁻¹ * ∑ k ∈ Finset.range (M + 1),
        (-1 : ℝ) ^ k * (descPochhammer ℝ (q + k)).eval (Z ω : ℝ) / (k ! : ℝ)) P ∧
      ∫ ω, ((q ! : ℝ)⁻¹ * ∑ k ∈ Finset.range (M + 1),
          (-1 : ℝ) ^ k * (descPochhammer ℝ (q + k)).eval (Z ω : ℝ) / (k ! : ℝ)) ∂P =
        (q ! : ℝ)⁻¹ * ∑ k ∈ Finset.range (M + 1),
          (-1 : ℝ) ^ k * factorialMoment (fun ω ↦ (Z ω : ℝ)) (q + k) P / (k ! : ℝ) := by
  have hterm (k : ℕ) (hk : k ∈ Finset.range (M + 1)) :
      Integrable (fun ω ↦ (-1 : ℝ) ^ k * (descPochhammer ℝ (q + k)).eval (Z ω : ℝ) /
          (k ! : ℝ)) P :=
    ((hint k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).const_mul _).div_const _
  refine ⟨(integrable_finsetSum _ hterm).const_mul _, ?_⟩
  rw [integral_const_mul, integral_finsetSum _ hterm]
  exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ by
    rw [integral_div, integral_const_mul, factorialMoment_def])

section FiniteMeasureSieve

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {Z : Ω → ℕ}

/-- **Even-order Bonferroni falling-factorial upper bound** on a finite measure space `(Ω, P)`. -/
theorem measureReal_eq_le_alternating_factorialMoment (hZ : AEMeasurable Z P) (q m : ℕ)
    (hint : ∀ k ≤ 2 * m,
      Integrable (fun ω ↦ (descPochhammer ℝ (q + k)).eval (Z ω : ℝ)) P) :
    P.real {ω | Z ω = q} ≤ (q ! : ℝ)⁻¹ * ∑ k ∈ Finset.range (2 * m + 1),
      (-1 : ℝ) ^ k * factorialMoment (fun ω ↦ (Z ω : ℝ)) (q + k) P / (k ! : ℝ) := by
  obtain ⟨hind_int, hind_eq⟩ := integrable_and_integral_indicator_eq hZ q
  obtain ⟨halt_int, halt_eq⟩ := integral_alternating_descPochhammer q (2 * m) hint
  rw [← hind_eq, ← halt_eq]
  exact integral_mono hind_int halt_int fun ω ↦
    indicator_eq_le_alternating_descPochhammer (Z ω) q m

/-- **Odd-order Bonferroni falling-factorial lower bound** on a finite measure space `(Ω, P)`. -/
theorem alternating_factorialMoment_le_measureReal_eq (hZ : AEMeasurable Z P) (q m : ℕ)
    (hint : ∀ k ≤ 2 * m + 1,
      Integrable (fun ω ↦ (descPochhammer ℝ (q + k)).eval (Z ω : ℝ)) P) :
    (q ! : ℝ)⁻¹ * ∑ k ∈ Finset.range (2 * m + 2),
        (-1 : ℝ) ^ k * factorialMoment (fun ω ↦ (Z ω : ℝ)) (q + k) P / (k ! : ℝ) ≤
      P.real {ω | Z ω = q} := by
  obtain ⟨hind_int, hind_eq⟩ := integrable_and_integral_indicator_eq hZ q
  obtain ⟨halt_int, halt_eq⟩ := integral_alternating_descPochhammer q (2 * m + 1) hint
  rw [← hind_eq, ← halt_eq]
  exact integral_mono halt_int hind_int fun ω ↦
    alternating_descPochhammer_le_indicator_eq (Z ω) q m

/-- Zero-count specialization of the even-order Bonferroni falling-factorial upper bound. -/
theorem measureReal_eq_zero_le_alternating_factorialMoment (hZ : AEMeasurable Z P) (m : ℕ)
    (hint : ∀ k ≤ 2 * m, Integrable (fun ω ↦ (descPochhammer ℝ k).eval (Z ω : ℝ)) P) :
    P.real {ω | Z ω = 0} ≤ ∑ k ∈ Finset.range (2 * m + 1),
      (-1 : ℝ) ^ k * factorialMoment (fun ω ↦ (Z ω : ℝ)) k P / (k ! : ℝ) := by
  simpa only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, zero_add] using
    measureReal_eq_le_alternating_factorialMoment hZ 0 m (by simpa only [zero_add] using hint)

/-- Zero-count specialization of the odd-order Bonferroni falling-factorial lower bound. -/
theorem alternating_factorialMoment_le_measureReal_eq_zero (hZ : AEMeasurable Z P) (m : ℕ)
    (hint : ∀ k ≤ 2 * m + 1,
      Integrable (fun ω ↦ (descPochhammer ℝ k).eval (Z ω : ℝ)) P) :
    ∑ k ∈ Finset.range (2 * m + 2),
        (-1 : ℝ) ^ k * factorialMoment (fun ω ↦ (Z ω : ℝ)) k P / (k ! : ℝ) ≤
      P.real {ω | Z ω = 0} := by
  simpa only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, zero_add] using
    alternating_factorialMoment_le_measureReal_eq hZ 0 m (by simpa only [zero_add] using hint)

end FiniteMeasureSieve

/-- Deterministic falling-factorial identity for a finite indicator sum:
`(∑_{a ∈ s} 1_{A a}(ω))_{(r)} = r! ∑_{t ∈ s.powersetCard r} 1_{⋂_{a ∈ t} A a}(ω)`. -/
theorem descPochhammer_eval_sum_indicator {κ Ω : Type*} (s : Finset κ) (A : κ → Set Ω)
    (r : ℕ) (ω : Ω) :
    (descPochhammer ℝ r).eval ((∑ a ∈ s, (A a).indicator (1 : Ω → ℕ) ω : ℕ) : ℝ) =
      (r ! : ℝ) *
        ∑ t ∈ s.powersetCard r, (⋂ a ∈ t, A a).indicator (1 : Ω → ℝ) ω := by
  classical
  set tω : Finset κ := s.filter (fun a ↦ ω ∈ A a)
  have hsum : ∑ a ∈ s, (A a).indicator (1 : Ω → ℕ) ω = tω.card :=
    (Finset.sum_congr rfl fun a _ ↦ by by_cases h : ω ∈ A a <;> simp [h]).trans
      (Finset.card_filter _ _).symm
  have hfilt : (s.powersetCard r).filter (fun t ↦ ω ∈ ⋂ a ∈ t, A a) =
      tω.powersetCard r := by
    ext t; simp only [Finset.mem_filter, Finset.mem_powersetCard, Set.mem_iInter, tω]
    exact ⟨fun ⟨⟨hts, hc⟩, hm⟩ ↦
        ⟨fun a ha ↦ Finset.mem_filter.mpr ⟨hts ha, hm a ha⟩, hc⟩,
      fun ⟨htt, hc⟩ ↦ ⟨⟨fun a ha ↦ (Finset.mem_filter.mp (htt ha)).1, hc⟩,
        fun a ha ↦ (Finset.mem_filter.mp (htt ha)).2⟩⟩
  have hpow : (tω.card.choose r : ℝ) =
      ∑ t ∈ s.powersetCard r, (⋂ a ∈ t, A a).indicator (1 : Ω → ℝ) ω := by
    rw [← Finset.card_powersetCard, ← hfilt, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by by_cases h : ω ∈ ⋂ a ∈ t, A a <;> simp [h]
  rw [hsum, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, hpow]

section IndicatorBonferroni

variable {κ Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  (s : Finset κ) {A : κ → Set Ω}

/-- Falling-factorial moment of a finite indicator sum in unordered `powersetCard` form. -/
theorem factorialMoment_sum_indicator_eq_powersetCard
    (hA : ∀ a ∈ s, MeasurableSet (A a)) (r : ℕ) :
    factorialMoment
        (fun ω ↦ ((∑ a ∈ s, (A a).indicator (1 : Ω → ℕ) ω : ℕ) : ℝ)) r P =
      (r ! : ℝ) * ∑ t ∈ s.powersetCard r, P.real (⋂ a ∈ t, A a) := by
  have hm (t : Finset κ) (ht : t ∈ s.powersetCard r) : MeasurableSet (⋂ a ∈ t, A a) :=
    Finset.measurableSet_biInter t fun a ha ↦ hA a ((Finset.mem_powersetCard.mp ht).1 ha)
  rw [factorialMoment_def]; simp_rw [descPochhammer_eval_sum_indicator, Pi.one_def]
  rw [integral_const_mul,
    integral_finsetSum _ fun t ht ↦ (integrable_const _).indicator (hm t ht)]
  exact congrArg _ (Finset.sum_congr rfl fun t ht ↦ by
    simpa only [Pi.one_def] using integral_indicator_one (hm t ht))

/-- Falling-factorial moment of a finite indicator sum in ordered-injection form. -/
theorem factorialMoment_sum_indicator_eq_inj [DecidableEq κ]
    (hA : ∀ a ∈ s, MeasurableSet (A a)) (r : ℕ) :
    factorialMoment
        (fun ω ↦ ((∑ a ∈ s, (A a).indicator (1 : Ω → ℕ) ω : ℕ) : ℝ)) r P =
      ∑ f ∈ (Fintype.piFinset fun _ : Fin r ↦ s).filter Function.Injective,
        P.real (⋂ j : Fin r, A (f j)) := by
  rw [factorialMoment_sum_indicator_eq_powersetCard s hA r, Finset.mul_sum]
  let S : Finset (Fin r → κ) := (Fintype.piFinset fun _ : Fin r ↦ s).filter Function.Injective
  have hmaps : ∀ f ∈ S, Finset.image f Finset.univ ∈ s.powersetCard r := fun f hf ↦ by
    obtain ⟨hmem, hinj⟩ := Finset.mem_filter.mp hf
    refine Finset.mem_powersetCard.mpr ⟨fun a ha ↦ ?_, ?_⟩
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha; exact Fintype.mem_piFinset.mp hmem j
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  symm; rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have hconst : ∀ f ∈ S.filter (fun f ↦ Finset.image f Finset.univ = t),
      P.real (⋂ j : Fin r, A (f j)) = P.real (⋂ a ∈ t, A a) := fun f hf ↦ by
    congr 1; ext ω
    simp only [Set.mem_iInter, ← (Finset.mem_filter.mp hf).2, Finset.mem_image, Finset.mem_univ,
      true_and]
    exact ⟨fun h a ⟨j, hj⟩ ↦ hj ▸ h j, fun h j ↦ h (f j) ⟨j, rfl⟩⟩
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]; congr 1
  obtain ⟨hsub_t, hcard_t⟩ := Finset.mem_powersetCard.mp ht
  let e : (Fin r ≃ ↥t) ≃ {f // f ∈ S.filter (fun f ↦ Finset.image f Finset.univ = t)} :=
    { toFun := fun σ ↦ ⟨fun j ↦ (σ j).val, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦ hsub_t (σ j).property,
          fun i j hij ↦ σ.injective (Subtype.ext hij)⟩, by
          ext a; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (σ j).property,
            fun ha ↦ ⟨σ.symm ⟨a, ha⟩, by simp⟩⟩⟩⟩
      invFun := fun ⟨f, hf⟩ ↦
        have h1 := Finset.mem_filter.mp hf
        Equiv.ofBijective
          (fun j ↦ ⟨f j, h1.2 ▸ Finset.mem_image_of_mem f (Finset.mem_univ j)⟩)
          ((Fintype.bijective_iff_injective_and_card _).mpr
            ⟨fun i j hij ↦ (Finset.mem_filter.mp h1.1).2 (congrArg Subtype.val hij),
              by simp [Fintype.card_coe, hcard_t]⟩)
      left_inv := fun _ ↦ by ext j; rfl
      right_inv := fun _ ↦ by ext j; rfl }
  have hcard_coe : Fintype.card ↥t = Fintype.card (Fin r) := by simp [Fintype.card_coe, hcard_t]
  have hcard_eq : (S.filter (fun f ↦ Finset.image f Finset.univ = t)).card = r ! := by
    rw [← Fintype.card_coe, ← Fintype.card_congr e,
      Fintype.card_equiv (Fintype.equivOfCardEq hcard_coe.symm), Fintype.card_fin]
  exact_mod_cast hcard_eq

private lemma indicator_sum_bonferroni_identity
    (hA : ∀ a ∈ s, MeasurableSet (A a)) (N : ℕ) :
    let Z : Ω → ℕ := fun ω ↦ ∑ a ∈ s, (A a).indicator (1 : Ω → ℕ) ω
    Measurable Z ∧
      (∀ r : ℕ, Integrable (fun ω ↦ (descPochhammer ℝ r).eval (Z ω : ℝ)) P) ∧
      (∑ k ∈ Finset.range (N + 1),
          (-1 : ℝ) ^ k * factorialMoment (fun ω ↦ (Z ω : ℝ)) k P / (k ! : ℝ)) =
        P.real Set.univ - ∑ k ∈ Finset.Icc 1 N,
          (-1 : ℝ) ^ (k - 1) * ∑ t ∈ s.powersetCard k, P.real (⋂ a ∈ t, A a) ∧
      P.real (⋃ a ∈ s, A a) = P.real Set.univ - P.real {ω | Z ω = 0} := by
  intro Z
  have hZmeas : Measurable Z :=
    Finset.measurable_sum s fun a ha ↦ measurable_const.indicator (hA a ha)
  have hZint (r : ℕ) : Integrable (fun ω ↦ (descPochhammer ℝ r).eval (Z ω : ℝ)) P := by
    have heq : (fun ω ↦ (descPochhammer ℝ r).eval (Z ω : ℝ)) = fun ω ↦ (r ! : ℝ) *
        ∑ t ∈ s.powersetCard r, (⋂ a ∈ t, A a).indicator (1 : Ω → ℝ) ω :=
      funext fun ω ↦ descPochhammer_eval_sum_indicator s A r ω
    rw [heq]
    exact (integrable_finsetSum _ fun t ht ↦ (integrable_const (1 : ℝ)).indicator
      (Finset.measurableSet_biInter t fun a ha ↦ hA a
        ((Finset.mem_powersetCard.mp ht).1 ha))).const_mul _
  have hterm (k : ℕ) :
      (-1 : ℝ) ^ k * factorialMoment (fun ω ↦ (Z ω : ℝ)) k P / (k ! : ℝ) =
        (-1 : ℝ) ^ k * ∑ t ∈ s.powersetCard k, P.real (⋂ a ∈ t, A a) := by
    rw [factorialMoment_sum_indicator_eq_powersetCard s hA k]
    have hkf : (k ! : ℝ) ≠ 0 := by positivity
    field_simp [hkf]
  have hshift : ∑ k ∈ Finset.range N,
        (-1 : ℝ) ^ (k + 1) * ∑ t ∈ s.powersetCard (k + 1), P.real (⋂ a ∈ t, A a) =
      -∑ k ∈ Finset.Icc 1 N,
        (-1 : ℝ) ^ (k - 1) * ∑ t ∈ s.powersetCard k, P.real (⋂ a ∈ t, A a) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij (· + 1)
      (fun k hk ↦ Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le k),
        Nat.succ_le_of_lt (Finset.mem_range.mp hk)⟩)
      (fun _ _ _ _ h ↦ Nat.succ.inj h)
      (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega),
        Nat.sub_add_cancel (Finset.mem_Icc.mp hj).1⟩)
      (fun k _ ↦ by rw [Nat.add_sub_cancel, pow_succ]; ring)
  have hsum_eq : (∑ k ∈ Finset.range (N + 1),
        (-1 : ℝ) ^ k * factorialMoment (fun ω ↦ (Z ω : ℝ)) k P / (k ! : ℝ)) =
      P.real Set.univ - ∑ k ∈ Finset.Icc 1 N,
        (-1 : ℝ) ^ (k - 1) * ∑ t ∈ s.powersetCard k, P.real (⋂ a ∈ t, A a) := by
    simp_rw [hterm]; rw [Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Finset.powersetCard_zero, Finset.sum_singleton,
      Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ, hshift]; ring
  have hcompl : (⋃ a ∈ s, A a)ᶜ = {ω | Z ω = 0} := by
    ext ω; simp only [Set.mem_compl_iff, Set.mem_iUnion, exists_prop, not_exists, not_and,
      Set.mem_ofPred_eq, Z, Finset.sum_eq_zero_iff]
    exact ⟨fun h a ha ↦ by simp [h a ha],
      fun h a ha hm ↦ by have := h a ha; simp [hm] at this⟩
  have hadd := measureReal_add_measureReal_compl (μ := P) (Finset.measurableSet_biUnion s hA)
  rw [hcompl] at hadd
  exact ⟨hZmeas, hZint, hsum_eq, by linarith⟩

/-- **Classical Bonferroni lower bound** on a finite union of measurable events. -/
theorem bonferroni_union_lower (hA : ∀ a ∈ s, MeasurableSet (A a)) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 (2 * m),
        (-1 : ℝ) ^ (k - 1) * ∑ t ∈ s.powersetCard k, P.real (⋂ a ∈ t, A a) ≤
      P.real (⋃ a ∈ s, A a) := by
  obtain ⟨hZm, hZi, hS, hU⟩ := indicator_sum_bonferroni_identity (P := P) s hA (2 * m)
  linarith [measureReal_eq_zero_le_alternating_factorialMoment hZm.aemeasurable m fun k _ ↦ hZi k]

/-- **Classical Bonferroni upper bound** on a finite union of measurable events. -/
theorem bonferroni_union_upper (hA : ∀ a ∈ s, MeasurableSet (A a)) (m : ℕ) :
    P.real (⋃ a ∈ s, A a) ≤ ∑ k ∈ Finset.Icc 1 (2 * m + 1),
      (-1 : ℝ) ^ (k - 1) * ∑ t ∈ s.powersetCard k, P.real (⋂ a ∈ t, A a) := by
  obtain ⟨hZm, hZi, hS, hU⟩ := indicator_sum_bonferroni_identity (P := P) s hA (2 * m + 1)
  have h0 := alternating_factorialMoment_le_measureReal_eq_zero hZm.aemeasurable m fun k _ ↦ hZi k
  rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega] at h0; linarith

end IndicatorBonferroni

private lemma tendsto_alternating_pow_div_factorial (y : ℝ≥0) (q : ℕ) :
    Tendsto (fun N : ℕ ↦ (q ! : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
        (-1 : ℝ) ^ k * (y : ℝ) ^ (q + k) / (k ! : ℝ)) atTop
      (𝓝 ((poissonMeasure y).real {q})) := by
  have hexp : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (-(y : ℝ)) ^ k / (k ! : ℝ))
      atTop (𝓝 (Real.exp (-(y : ℝ)))) := by
    have hsum := NormedSpace.expSeries_div_hasSum_exp (-(y : ℝ))
    rw [← Real.exp_eq_exp_ℝ] at hsum; exact hsum.tendsto_sum_nat
  rw [poissonMeasure_real_singleton, show Real.exp (-(y : ℝ)) * (y : ℝ) ^ q / (q ! : ℝ) =
    ((y : ℝ) ^ q / (q ! : ℝ)) * Real.exp (-(y : ℝ)) by ring]
  refine (hexp.const_mul ((y : ℝ) ^ q / (q ! : ℝ))).congr fun N ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_add, neg_eq_neg_one_mul, mul_pow]; ring

section VaryingSpaces

variable {ι : Type*} {Ω : ι → Type*} {mΩ : ∀ i, MeasurableSpace (Ω i)} {l : Filter ι}
  {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
  {Z : ∀ i, Ω i → ℕ} {y : ℝ≥0}

/-- **Univariate factorial-moment Poisson PMF convergence** over an arbitrary filter `l` and
varying probability spaces `(Ω i, P i)`. -/
theorem tendsto_probReal_eq_poissonMeasure_of_tendsto_factorialMoment
    (hZ : ∀ i, AEMeasurable (Z i) (P i))
    (hint : ∀ r : ℕ, ∀ᶠ i in l,
      Integrable (fun ω ↦ (descPochhammer ℝ r).eval (Z i ω : ℝ)) (P i))
    (hfac : ∀ r : ℕ, Tendsto (fun i ↦ factorialMoment (fun ω ↦ (Z i ω : ℝ)) r (P i))
      l (𝓝 ((y : ℝ) ^ r))) (q : ℕ) :
    Tendsto (fun i ↦ (P i).real {ω | Z i ω = q}) l (𝓝 ((poissonMeasure y).real {q})) := by
  let S (N : ℕ) (i : ι) : ℝ := (q ! : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
    (-1 : ℝ) ^ k * factorialMoment (fun ω ↦ (Z i ω : ℝ)) (q + k) (P i) / (k ! : ℝ)
  let Slim (N : ℕ) : ℝ :=
    (q ! : ℝ)⁻¹ * ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * (y : ℝ) ^ (q + k) / (k ! : ℝ)
  have hS (N : ℕ) : Tendsto (S N) l (𝓝 (Slim N)) :=
    (tendsto_finsetSum (Finset.range N) fun k _ ↦
      ((hfac (q + k)).const_mul _).div_const _).const_mul _
  have hLim (c : ℕ) : Tendsto (fun m : ℕ ↦ Slim (2 * m + c)) atTop
      (𝓝 ((poissonMeasure y).real {q})) :=
    (tendsto_alternating_pow_div_factorial y q).comp
      (tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b, fun m hm ↦ by omega⟩)
  have hle_even (m : ℕ) :
      ∀ᶠ i in l, ((P i).real {ω | Z i ω = q} : EReal) ≤ (S (2 * m + 1) i : EReal) :=
    ((Filter.eventually_all_finset (Finset.range (2 * m + 1))).mpr fun k _ ↦ hint (q + k)).mono
      fun i hi ↦ EReal.coe_le_coe_iff.mpr <|
        measureReal_eq_le_alternating_factorialMoment (hZ i) q m fun k hk ↦
          hi k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have hge_odd (m : ℕ) :
      ∀ᶠ i in l, (S (2 * m + 2) i : EReal) ≤ ((P i).real {ω | Z i ω = q} : EReal) :=
    ((Filter.eventually_all_finset (Finset.range (2 * m + 2))).mpr fun k _ ↦ hint (q + k)).mono
      fun i hi ↦ EReal.coe_le_coe_iff.mpr <|
        alternating_factorialMoment_le_measureReal_eq (hZ i) q m fun k hk ↦
          hi k (Finset.mem_range.mpr (by omega))
  exact EReal.tendsto_coe.mp <|
    tendsto_of_eventually_truncation_sandwich hge_odd hle_even
      (fun m ↦ EReal.tendsto_coe.mpr (hS (2 * m + 2)))
      (fun m ↦ EReal.tendsto_coe.mpr (hS (2 * m + 1)))
      (EReal.tendsto_coe.mpr (hLim 2)) (EReal.tendsto_coe.mpr (hLim 1))

/-- Zero-hit specialization of univariate factorial-moment Poisson convergence:
`(P i).real {ω | Z i ω = 0} → Real.exp (-y)`. -/
theorem tendsto_probReal_eq_zero_exp_of_tendsto_factorialMoment
    (hZ : ∀ i, AEMeasurable (Z i) (P i))
    (hint : ∀ r : ℕ, ∀ᶠ i in l,
      Integrable (fun ω ↦ (descPochhammer ℝ r).eval (Z i ω : ℝ)) (P i))
    (hfac : ∀ r : ℕ, Tendsto (fun i ↦ factorialMoment (fun ω ↦ (Z i ω : ℝ)) r (P i))
      l (𝓝 ((y : ℝ) ^ r))) :
    Tendsto (fun i ↦ (P i).real {ω | Z i ω = 0}) l (𝓝 (Real.exp (-(y : ℝ)))) := by
  simpa only [TauCeti.Probability.poissonMeasure_real_singleton_zero] using
    tendsto_probReal_eq_poissonMeasure_of_tendsto_factorialMoment hZ hint hfac 0

/-- **Univariate factorial-moment criterion for `TendstoInDistribution` to `poissonMeasure y`**. -/
theorem tendstoInDistribution_poissonMeasure_of_tendsto_factorialMoment
    (hZ : ∀ i, AEMeasurable (Z i) (P i))
    (hint : ∀ r : ℕ, ∀ᶠ i in l,
      Integrable (fun ω ↦ (descPochhammer ℝ r).eval (Z i ω : ℝ)) (P i))
    (hfac : ∀ r : ℕ, Tendsto (fun i ↦ factorialMoment (fun ω ↦ (Z i ω : ℝ)) r (P i))
      l (𝓝 ((y : ℝ) ^ r))) :
    TendstoInDistribution Z l id P (poissonMeasure y) :=
  (tendstoInDistribution_nat_iff_forall_tendsto_probReal_singleton hZ aemeasurable_id).mpr
    fun q ↦ tendsto_probReal_eq_poissonMeasure_of_tendsto_factorialMoment hZ hint hfac q

/-- **Univariate factorial-moment total-variation convergence to `poissonMeasure y`**. -/
theorem tendsto_tvDist_poissonMeasure_of_tendsto_factorialMoment
    (hZ : ∀ i, AEMeasurable (Z i) (P i))
    (hint : ∀ r : ℕ, ∀ᶠ i in l,
      Integrable (fun ω ↦ (descPochhammer ℝ r).eval (Z i ω : ℝ)) (P i))
    (hfac : ∀ r : ℕ, Tendsto (fun i ↦ factorialMoment (fun ω ↦ (Z i ω : ℝ)) r (P i))
      l (𝓝 ((y : ℝ) ^ r))) :
    Tendsto (fun i ↦ tvDist ((P i).map (Z i)) (poissonMeasure y)) l (𝓝 0) := by
  have _ (i : ι) : IsProbabilityMeasure ((P i).map (Z i)) :=
    (Measure.isProbabilityMeasure_map_iff (hZ i)).mpr inferInstance
  refine tendsto_tvDist_zero_of_forall_tendsto_singleton fun q ↦ ?_
  have hmap (i : ι) : ((P i).map (Z i)).real {q} = (P i).real {ω | Z i ω = q} := by
    simpa only [Set.preimage_singleton] using
      MeasureTheory.map_measureReal_apply_of_aemeasurable (hZ i) (measurableSet_singleton q)
  simp_rw [hmap]
  exact tendsto_probReal_eq_poissonMeasure_of_tendsto_factorialMoment hZ hint hfac q

end VaryingSpaces

/-- **Univariate factorial-moment weak convergence in `ProbabilityMeasure ℕ`**. -/
theorem tendsto_probabilityMeasure_poissonMeasure_of_tendsto_factorialMoment
    {ι : Type*} {l : Filter ι} {μ : ι → ProbabilityMeasure ℕ} {y : ℝ≥0}
    (hint : ∀ r : ℕ, ∀ᶠ i in l,
      Integrable (fun k : ℕ ↦ (descPochhammer ℝ r).eval (k : ℝ)) (μ i : Measure ℕ))
    (hfac : ∀ r : ℕ,
      Tendsto (fun i ↦ factorialMoment (fun k : ℕ ↦ (k : ℝ)) r (μ i : Measure ℕ))
        l (𝓝 ((y : ℝ) ^ r))) :
    Tendsto μ l (𝓝 (poissonMeasure y).toProbabilityMeasure) :=
  tendsto_iff_forall_tendsto_singleton_anyFilter.mpr fun q ↦ by
    simpa only [Measure.coe_toProbabilityMeasure, Set.ofPred_eq_eq_singleton] using
      tendsto_probReal_eq_poissonMeasure_of_tendsto_factorialMoment
        (P := fun i ↦ (μ i : Measure ℕ)) (Z := fun _ k ↦ k)
        (fun _ ↦ aemeasurable_id) hint hfac q

/-- **Sum factorial-moment convergence from joint factorial-moment convergence** for
`W i ω := ∑ k ∈ s, Z i k ω`. -/
theorem tendsto_factorialMoment_sum_of_tendsto_joint_factorialMoment
    {ι κ : Type*} {Ω : ι → Type*} {mΩ : ∀ i, MeasurableSpace (Ω i)} {l : Filter ι}
    {P : ∀ i, Measure (Ω i)} (s : Finset κ) {Z : ∀ i, κ → Ω i → ℕ}
    {y : κ → ℝ≥0}
    (hint : ∀ r : κ → ℕ, (∀ k ∉ s, r k = 0) → ∀ᶠ i in l,
      Integrable (fun ω ↦ ∏ k ∈ s, (descPochhammer ℝ (r k)).eval (Z i k ω : ℝ)) (P i))
    (hfac : ∀ r : κ → ℕ, (∀ k ∉ s, r k = 0) → Tendsto
      (fun i ↦ ∫ ω, (∏ k ∈ s, (descPochhammer ℝ (r k)).eval (Z i k ω : ℝ)) ∂P i)
      l (𝓝 (∏ k ∈ s, (y k : ℝ) ^ (r k)))) (R : ℕ) :
    (∀ᶠ i in l, Integrable
      (fun ω ↦ (descPochhammer ℝ R).eval ((∑ k ∈ s, Z i k ω : ℕ) : ℝ)) (P i)) ∧
    Tendsto (fun i ↦ factorialMoment (fun ω ↦ ((∑ k ∈ s, Z i k ω : ℕ) : ℝ)) R (P i))
      l (𝓝 (((∑ k ∈ s, y k : ℝ≥0) : ℝ) ^ R)) := by
  classical
  have hsupp (r : κ → ℕ) (hr : r ∈ Finset.piAntidiag s R) : ∀ k ∉ s, r k = 0 :=
    fun k hk ↦ not_imp_comm.mp ((Finset.mem_piAntidiag.mp hr).2 k) hk
  have hall : ∀ᶠ i in l, ∀ r ∈ Finset.piAntidiag s R,
      Integrable (fun ω ↦ ∏ k ∈ s, (descPochhammer ℝ (r k)).eval (Z i k ω : ℝ)) (P i) :=
    (Filter.eventually_all_finset (Finset.piAntidiag s R)).mpr fun r hr ↦ hint r (hsupp r hr)
  have hexp (i : ι) (ω : Ω i) :
      (descPochhammer ℝ R).eval ((∑ k ∈ s, Z i k ω : ℕ) : ℝ) =
        ∑ r ∈ Finset.piAntidiag s R, (Nat.multinomial s r : ℝ) *
          ∏ k ∈ s, (descPochhammer ℝ (r k)).eval (Z i k ω : ℝ) := by
    rw [Nat.cast_sum]; exact Polynomial.descPochhammer_eval_sum s (fun k ↦ (Z i k ω : ℝ)) R
  refine ⟨hall.mono fun i hi ↦ ?_, ?_⟩
  · simp_rw [hexp i]; exact integrable_finsetSum _ fun r hr ↦ (hi r hr).const_mul _
  · have hlim := tendsto_finsetSum (Finset.piAntidiag s R) fun r hr ↦
      (hfac r (hsupp r hr)).const_mul (Nat.multinomial s r : ℝ)
    rw [← Finset.sum_pow_eq_sum_piAntidiag s (fun k ↦ (y k : ℝ)) R,
      ← NNReal.coe_sum] at hlim
    refine hlim.congr' (hall.mono fun i hi ↦ ?_)
    dsimp only; rw [factorialMoment_def]; simp_rw [hexp i]
    rw [integral_finsetSum _ fun r hr ↦ (hi r hr).const_mul _]
    exact (Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _).symm

private lemma prod_alternating_sum_expand {κ : Type*} [DecidableEq κ]
    (s : Finset κ) (q : κ → ℕ) (m : ℕ) (g : κ → ℕ → ℝ) :
    ∏ k ∈ s, (((q k)! : ℝ)⁻¹ * ∑ t ∈ Finset.range (2 * m + 1),
        (-1 : ℝ) ^ t * g k (q k + t) / (t ! : ℝ)) =
      ∑ j : ↥s → Fin (2 * m + 1),
        (∏ k : ↥s, (((q k.val)! : ℝ)⁻¹ *
          ((-1 : ℝ) ^ (j k : ℕ) / (((j k : ℕ))! : ℝ)))) *
          ∏ k ∈ s, g k (if hk : k ∈ s then q k + (j ⟨k, hk⟩ : ℕ) else 0) := by
  rw [← Finset.prod_coe_sort s]; simp_rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  rw [Fintype.prod_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.prod_coe_sort s, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ ↦ by simp only [k.property, ↓reduceDIte]; ring

private lemma tendsto_poissonMeasure_real_Ici_zero (Λ : ℝ≥0) :
    Tendsto (fun K : ℕ ↦ (poissonMeasure Λ).real (Set.Ici K)) atTop (𝓝 0) := by
  have hcomp (K : ℕ) : (poissonMeasure Λ).real (Set.Ici K) =
      1 - ∑ n ∈ Finset.range K, (poissonMeasure Λ).real {n} := by
    have hadd := measureReal_add_measureReal_compl
      (μ := poissonMeasure Λ) (Finset.measurableSet (Finset.range K))
    rw [probReal_univ, show (Finset.range K : Set ℕ)ᶜ = Set.Ici K by ext n; simp,
      ← sum_measureReal_singleton] at hadd; linarith
  simp_rw [hcomp]
  have hhas : HasSum (fun n : ℕ ↦ (poissonMeasure Λ).real {n}) 1 := by
    simpa only [poissonMeasure_real_singleton] using hasSum_one_poissonMeasure Λ
  simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hhas.tendsto_sum_nat

section JointProb

variable {ι κ : Type*} {Ω : ι → Type*} {mΩ : ∀ i, MeasurableSpace (Ω i)} {l : Filter ι}
  {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
  (s : Finset κ) {Z : ∀ i, κ → Ω i → ℕ} {y : κ → ℝ≥0}

/-- **Joint zero-hit Poisson convergence** to `Real.exp (-∑ k ∈ s, (y k : ℝ))` from joint
falling-factorial moments. -/
theorem tendsto_probReal_forall_eq_zero_of_tendsto_joint_factorialMoment
    (hZ : ∀ i, ∀ k ∈ s, AEMeasurable (Z i k) (P i))
    (hint : ∀ r : κ → ℕ, (∀ k ∉ s, r k = 0) → ∀ᶠ i in l,
      Integrable (fun ω ↦ ∏ k ∈ s, (descPochhammer ℝ (r k)).eval (Z i k ω : ℝ)) (P i))
    (hfac : ∀ r : κ → ℕ, (∀ k ∉ s, r k = 0) → Tendsto
      (fun i ↦ ∫ ω, (∏ k ∈ s, (descPochhammer ℝ (r k)).eval (Z i k ω : ℝ)) ∂P i)
      l (𝓝 (∏ k ∈ s, (y k : ℝ) ^ (r k)))) :
    Tendsto (fun i ↦ (P i).real {ω | ∀ k ∈ s, Z i k ω = 0}) l
      (𝓝 (Real.exp (-∑ k ∈ s, (y k : ℝ)))) := by
  have hsum := fun R ↦ tendsto_factorialMoment_sum_of_tendsto_joint_factorialMoment s hint hfac R
  have hset (i : ι) : {ω | ∀ k ∈ s, Z i k ω = 0} = {ω | ∑ k ∈ s, Z i k ω = 0} := by
    ext ω; simp only [Set.mem_ofPred_eq, Finset.sum_eq_zero_iff]
  simp_rw [hset]
  simpa only [NNReal.coe_sum] using tendsto_probReal_eq_zero_exp_of_tendsto_factorialMoment
    (fun i ↦ Finset.aemeasurable_fun_sum s fun k hk ↦ hZ i k hk)
    (fun R ↦ (hsum R).1) (fun R ↦ (hsum R).2)

private lemma eventually_probReal_forall_eq_lt_of_joint_factorialMoment
    (hZ : ∀ i, ∀ k ∈ s, AEMeasurable (Z i k) (P i))
    (hint : ∀ r : κ → ℕ, (∀ k ∉ s, r k = 0) → ∀ᶠ i in l,
      Integrable (fun ω ↦ ∏ k ∈ s, (descPochhammer ℝ (r k)).eval (Z i k ω : ℝ)) (P i))
    (hfac : ∀ r : κ → ℕ, (∀ k ∉ s, r k = 0) → Tendsto
      (fun i ↦ ∫ ω, (∏ k ∈ s, (descPochhammer ℝ (r k)).eval (Z i k ω : ℝ)) ∂P i)
      l (𝓝 (∏ k ∈ s, (y k : ℝ) ^ (r k)))) (q : κ → ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, (P i).real {ω | ∀ k ∈ s, Z i k ω = q k} <
      (∏ k ∈ s, (poissonMeasure (y k)).real {q k}) + ε := by
  classical
  let Ulim (m : ℕ) : ℝ := ∏ k ∈ s, (((q k)! : ℝ)⁻¹ *
    ∑ t ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ t * (y k : ℝ) ^ (q k + t) / (t ! : ℝ))
  have hUtend : Tendsto Ulim atTop (𝓝 (∏ k ∈ s, (poissonMeasure (y k)).real {q k})) :=
    tendsto_finsetProd s fun k _ ↦ (tendsto_alternating_pow_div_factorial (y k) (q k)).comp
      (tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b, fun m hm ↦ by omega⟩)
  obtain ⟨m, hm⟩ := (hUtend.eventually (Iio_mem_nhds (by linarith :
    (∏ k ∈ s, (poissonMeasure (y k)).real {q k}) <
      (∏ k ∈ s, (poissonMeasure (y k)).real {q k}) + ε / 2))).exists
  let extIdx (j : ↥s → Fin (2 * m + 1)) (k : κ) : ℕ :=
    if hk : k ∈ s then q k + (j ⟨k, hk⟩ : ℕ) else 0
  let coeff (j : ↥s → Fin (2 * m + 1)) : ℝ :=
    ∏ k : ↥s, (((q k.val)! : ℝ)⁻¹ * ((-1 : ℝ) ^ (j k : ℕ) / (((j k : ℕ))! : ℝ)))
  have hexp_lim : Ulim m =
      ∑ j : ↥s → Fin (2 * m + 1), coeff j * ∏ k ∈ s, (y k : ℝ) ^ (extIdx j k) := by
    simpa only [Ulim, coeff, extIdx] using
      prod_alternating_sum_expand s q m (fun k r ↦ (y k : ℝ) ^ r)
  have hsupp (j : ↥s → Fin (2 * m + 1)) : ∀ k ∉ s, extIdx j k = 0 :=
    fun k hk ↦ dite_eq_right hk
  have hall_int : ∀ᶠ i in l, ∀ j : ↥s → Fin (2 * m + 1),
      Integrable (fun ω ↦ ∏ k ∈ s,
        (descPochhammer ℝ (extIdx j k)).eval (Z i k ω : ℝ)) (P i) :=
    eventually_all.mpr fun j ↦ hint (extIdx j) (hsupp j)
  have hsum_tend : Tendsto (fun i ↦ ∑ j : ↥s → Fin (2 * m + 1), coeff j *
      ∫ ω, (∏ k ∈ s, (descPochhammer ℝ (extIdx j k)).eval (Z i k ω : ℝ)) ∂P i)
      l (𝓝 (Ulim m)) := by
    rw [hexp_lim]
    exact tendsto_finsetSum Finset.univ fun j _ ↦ (hfac (extIdx j) (hsupp j)).const_mul (coeff j)
  filter_upwards [hall_int, hsum_tend.eventually (Iio_mem_nhds (by linarith :
    Ulim m < (∏ k ∈ s, (poissonMeasure (y k)).real {q k}) + ε))] with i hi_int hi_lt
  have hE_nm : NullMeasurableSet {ω : Ω i | ∀ k ∈ s, Z i k ω = q k} (P i) := by
    have heq : {ω : Ω i | ∀ k ∈ s, Z i k ω = q k} =
        ⋂ k ∈ s, Z i k ⁻¹' {q k} := by ext ω; simp
    rw [heq]
    exact NullMeasurableSet.biInter (Finset.countable_toSet s) fun k hk ↦
      (hZ i k hk).nullMeasurable (measurableSet_singleton (q k))
  obtain ⟨hind_int, hind_eq⟩ := integrable_and_integral_indicator_nullMeasurableSet hE_nm
  have hpt (ω : Ω i) :
      ({ω' : Ω i | ∀ k ∈ s, Z i k ω' = q k}).indicator (fun _ ↦ (1 : ℝ)) ω ≤
        ∑ j : ↥s → Fin (2 * m + 1), coeff j *
          ∏ k ∈ s, (descPochhammer ℝ (extIdx j k)).eval (Z i k ω : ℝ) := by
    rw [← prod_alternating_sum_expand s q m
      (fun k r ↦ (descPochhammer ℝ r).eval (Z i k ω : ℝ))]
    by_cases hω : ∀ k ∈ s, Z i k ω = q k
    · rw [Set.indicator_of_mem hω]
      have h1 : (1 : ℝ) = ∏ k ∈ s, ({q k} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) (Z i k ω) := by
        symm; exact Finset.prod_eq_one fun k hk ↦ by simp [hω k hk]
      exact h1.trans_le <|
        Finset.prod_le_prod₀ (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
          fun k _ ↦ indicator_eq_le_alternating_descPochhammer (Z i k ω) (q k) m
    · rw [Set.indicator_of_notMem hω]
      exact Finset.prod_nonneg fun k _ ↦ alternating_descPochhammer_even_nonneg (Z i k ω) (q k) m
  have hrhs_int : Integrable (fun ω ↦ ∑ j : ↥s → Fin (2 * m + 1), coeff j *
      ∏ k ∈ s, (descPochhammer ℝ (extIdx j k)).eval (Z i k ω : ℝ)) (P i) :=
    integrable_finsetSum Finset.univ fun j _ ↦ (hi_int j).const_mul (coeff j)
  have hle : (P i).real {ω | ∀ k ∈ s, Z i k ω = q k} ≤
      ∑ j : ↥s → Fin (2 * m + 1), coeff j *
        ∫ ω, (∏ k ∈ s, (descPochhammer ℝ (extIdx j k)).eval (Z i k ω : ℝ)) ∂P i := by
    rw [← hind_eq]
    refine (integral_mono hind_int hrhs_int hpt).trans_eq ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ (hi_int j).const_mul (coeff j)]
    exact Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _
  exact hle.trans_lt hi_lt

/-- **Joint PMF Poisson convergence** to `∏ k ∈ s, (poissonMeasure (y k)).real {q₀ k}` from
joint falling-factorial moments. -/
theorem tendsto_probReal_forall_eq_of_tendsto_joint_factorialMoment
    (hZ : ∀ i, ∀ k ∈ s, AEMeasurable (Z i k) (P i))
    (hint : ∀ r : κ → ℕ, (∀ k ∉ s, r k = 0) → ∀ᶠ i in l,
      Integrable (fun ω ↦ ∏ k ∈ s, (descPochhammer ℝ (r k)).eval (Z i k ω : ℝ)) (P i))
    (hfac : ∀ r : κ → ℕ, (∀ k ∉ s, r k = 0) → Tendsto
      (fun i ↦ ∫ ω, (∏ k ∈ s, (descPochhammer ℝ (r k)).eval (Z i k ω : ℝ)) ∂P i)
      l (𝓝 (∏ k ∈ s, (y k : ℝ) ^ (r k)))) (q₀ : κ → ℕ) :
    Tendsto (fun i ↦ (P i).real {ω | ∀ k ∈ s, Z i k ω = q₀ k}) l
      (𝓝 (∏ k ∈ s, (poissonMeasure (y k)).real {q₀ k})) := by
  classical
  let pmfProd (q : κ → ℕ) : ℝ := ∏ k ∈ s, (poissonMeasure (y k)).real {q k}
  rw [Metric.tendsto_nhds]; intro ε hε
  have hsum_lim := fun R ↦
    tendsto_factorialMoment_sum_of_tendsto_joint_factorialMoment s hint hfac R
  have hW_meas (i : ι) : AEMeasurable (fun ω ↦ ∑ k ∈ s, Z i k ω) (P i) :=
    Finset.aemeasurable_fun_sum s fun k hk ↦ hZ i k hk
  have hW_dist := tendstoInDistribution_poissonMeasure_of_tendsto_factorialMoment hW_meas
    (fun R ↦ (hsum_lim R).1) (fun R ↦ (hsum_lim R).2)
  obtain ⟨K, hKK₀, hK_tail⟩ := ((eventually_ge_atTop (s.sup q₀ + 1)).and
    ((tendsto_poissonMeasure_real_Ici_zero (∑ k ∈ s, y k)).eventually
      (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 2)))).exists
  let B : Finset (↥s → Fin K) := Finset.univ
  let extQ (q : ↥s → Fin K) (k : κ) : ℕ := if hk : k ∈ s then (q ⟨k, hk⟩ : ℕ) else 0
  let q₀_sub : ↥s → Fin K := fun k ↦
    ⟨q₀ k.val, lt_of_le_of_lt (Finset.le_sup (f := q₀) k.property) (Nat.lt_of_succ_le hKK₀)⟩
  let δ : ℝ := ε / (2 * ((B.card : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  have hW_tail : Tendsto (fun i ↦ (P i).real {ω | K ≤ ∑ k ∈ s, Z i k ω}) l
      (𝓝 ((poissonMeasure (∑ k ∈ s, y k)).real (Set.Ici K))) :=
    (tendstoInDistribution_nat_iff_forall_tendsto_probReal_Ici hW_meas aemeasurable_id).mp
      hW_dist K
  have hsum_π_le : ∑ q ∈ B, pmfProd (extQ q) ≤ 1 := by
    have hprod : ∑ q ∈ B, pmfProd (extQ q) =
        ∏ k ∈ s, ∑ n ∈ Finset.range K, (poissonMeasure (y k)).real {n} := by
      symm; rw [← Finset.prod_coe_sort s]; simp_rw [← Fin.sum_univ_eq_sum_range]
      rw [Fintype.prod_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
      dsimp only [pmfProd, extQ]; rw [← Finset.prod_coe_sort s]
      exact Finset.prod_congr rfl fun k _ ↦ by simp [k.property]
    rw [hprod]
    refine Finset.prod_le_one₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) ?_
    intro k _; rw [sum_measureReal_singleton]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hsum_erase : pmfProd q₀ + ∑ q ∈ B.erase q₀_sub, pmfProd (extQ q) ≤ 1 := by
    rw [← show pmfProd (extQ q₀_sub) = pmfProd q₀ from
        Finset.prod_congr rfl fun k hk ↦ by simp [extQ, q₀_sub, hk],
      Finset.add_sum_erase B (fun q ↦ pmfProd (extQ q)) (Finset.mem_univ q₀_sub)]
    exact hsum_π_le
  have hcard_δ : ((B.erase q₀_sub).card : ℝ) * δ < ε / 2 := by
    have hle_c : ((B.erase q₀_sub).card : ℝ) ≤ (B.card : ℝ) := mod_cast Finset.card_erase_le
    have hlt_c : ((B.erase q₀_sub).card : ℝ) < (B.card : ℝ) + 1 := by linarith
    have hpos : (0 : ℝ) < (B.card : ℝ) + 1 := by positivity
    calc ((B.erase q₀_sub).card : ℝ) * δ < ((B.card : ℝ) + 1) * δ :=
          mul_lt_mul_of_pos_right hlt_c hδ
      _ = ε / 2 := by dsimp only [δ]; field_simp [hpos.ne']
  filter_upwards [eventually_probReal_forall_eq_lt_of_joint_factorialMoment s hZ hint hfac q₀ hε,
    (Filter.eventually_all_finset (B.erase q₀_sub)).mpr fun q _ ↦
      eventually_probReal_forall_eq_lt_of_joint_factorialMoment s hZ hint hfac (extQ q) hδ,
    hW_tail.eventually (Iio_mem_nhds (Set.mem_Iio.mp hK_tail))] with i hi_up hi_box hi_tail
  have hcov : Set.univ ⊆ (⋃ q ∈ B, {ω : Ω i | ∀ k ∈ s, Z i k ω = extQ q k}) ∪
      {ω : Ω i | K ≤ ∑ k ∈ s, Z i k ω} := fun ω _ ↦ by
    by_cases hlt : ∀ k ∈ s, Z i k ω < K
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨fun k ↦ ⟨Z i k.val ω, hlt k.val k.property⟩,
        Finset.mem_univ _, fun k hk ↦ by simp [extQ, hk]⟩)
    · push Not at hlt; obtain ⟨k, hk, hle⟩ := hlt
      exact Or.inr (hle.trans (Finset.single_le_sum (f := fun j ↦ Z i j ω)
        (fun _ _ ↦ Nat.zero_le _) hk))
  have hpart : 1 ≤ (∑ q ∈ B, (P i).real {ω | ∀ k ∈ s, Z i k ω = extQ q k}) +
      (P i).real {ω | K ≤ ∑ k ∈ s, Z i k ω} :=
    probReal_univ.symm.trans_le <| (measureReal_mono hcov).trans <|
      (measureReal_union_le _ _).trans <| add_le_add_left (measureReal_biUnion_finset_le B _) _
  have hq₀_eq : {ω : Ω i | ∀ k ∈ s, Z i k ω = extQ q₀_sub k} =
      {ω | ∀ k ∈ s, Z i k ω = q₀ k} :=
    Set.ext fun ω ↦ forall₂_congr fun k hk ↦ by simp [extQ, q₀_sub, hk]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q₀_sub), hq₀_eq] at hpart
  have hbox_sum : ∑ q ∈ B.erase q₀_sub, (P i).real {ω | ∀ k ∈ s, Z i k ω = extQ q k} ≤
      (∑ q ∈ B.erase q₀_sub, pmfProd (extQ q)) + (B.erase q₀_sub).card * δ := by
    simpa only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_le_sum fun q hq ↦ (hi_box q hq).le
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

end JointProb

/-- Variance of `Real.log` under the unit-rate exponential law `expMeasure 1` is `π ^ 2 / 6`. -/
theorem variance_log_expMeasure_one : Var[Real.log; expMeasure 1] = Real.pi ^ 2 / 6 := by
  have hg := TauCeti.Probability.variance_id_gumbelMeasure one_pos 0
  rw [TauCeti.Probability.gumbelMeasure_of_pos one_pos 0,
    show (fun e : ℝ ↦ (0 : ℝ) - 1 * Real.log e) = fun e ↦ -Real.log e by funext e; ring,
    variance_id_map (by fun_prop), variance_fun_neg] at hg
  simpa only [one_pow, mul_one] using hg

/-- Scale invariance of log-exponential variance: for `r > 0`,
`Var[Real.log; expMeasure r] = π ^ 2 / 6`. -/
theorem variance_log_expMeasure {r : ℝ} (hr : 0 < r) :
    Var[Real.log; expMeasure r] = Real.pi ^ 2 / 6 := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hscale : (expMeasure 1).map (r⁻¹ * ·) = expMeasure r := by
    simpa only [div_inv_eq_mul, one_mul] using
      TauCeti.Probability.expMeasure_map_const_mul (r := 1) (inv_pos.mpr hr)
  have hae : (Real.log ∘ fun x : ℝ ↦ r⁻¹ * x) =ᵐ[expMeasure 1]
      fun x ↦ Real.log x + Real.log r⁻¹ :=
    (TauCeti.Probability.ae_pos_expMeasure 1).mono fun x hx ↦ by
      simp [Real.log_mul (inv_ne_zero hr.ne') hx.ne', add_comm]
  rw [← hscale, variance_map Real.measurable_log.aemeasurable (by fun_prop),
    variance_congr hae, variance_add_const Real.measurable_log.aestronglyMeasurable,
    variance_log_expMeasure_one]

/-- Second moment of `Real.log` under `expMeasure r` (`r > 0`). -/
theorem integral_sq_log_expMeasure {r : ℝ} (hr : 0 < r) :
    ∫ x, (Real.log x) ^ 2 ∂(expMeasure r) =
      (Real.eulerMascheroniConstant + Real.log r) ^ 2 + Real.pi ^ 2 / 6 := by
  let _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hvar := variance_eq_sub (TauCeti.Probability.memLp_log_expMeasure hr 2)
  rw [variance_log_expMeasure hr, TauCeti.Probability.integral_log_expMeasure hr] at hvar
  simp only [Pi.pow_apply] at hvar
  linarith [show (-Real.eulerMascheroniConstant - Real.log r) ^ 2 =
    (Real.eulerMascheroniConstant + Real.log r) ^ 2 by ring]

/-- Second moment of `Real.log` under `expMeasure 1` equals `γ ^ 2 + π ^ 2 / 6`. -/
theorem integral_sq_log_expMeasure_one :
    ∫ x, (Real.log x) ^ 2 ∂(expMeasure 1) =
      Real.eulerMascheroniConstant ^ 2 + Real.pi ^ 2 / 6 := by
  simpa only [Real.log_one, add_zero] using integral_sq_log_expMeasure one_pos

/-- Exact falling-factorial moment of the binomial distribution:
`factorialMoment (Nat.cast) r (binomial n p) = n.descFactorial r * p ^ r`. -/
theorem factorialMoment_natCast_binomial (n : ℕ) (p : unitInterval) (r : ℕ) :
    factorialMoment (fun k : ℕ ↦ (k : ℝ)) r (binomial n p) =
      (n.descFactorial r : ℝ) * (p : ℝ) ^ r := by
  rw [factorialMoment_natCast, integral_binomial]
  by_cases hnr : n < r
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hnr, Nat.cast_zero, zero_mul]
    exact Finset.sum_eq_zero fun k hk ↦ by
      simp [Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_le_of_lt (Finset.mem_Iic.mp hk) hnr)]
  · push Not at hnr
    let term (k : ℕ) : ℝ :=
      ((n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)) * (k.descFactorial r : ℝ)
    have hsplit : ∑ k ∈ Finset.Iic n,
          ((n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)) •
            (k.descFactorial r : ℝ) = ∑ k ∈ Finset.Icc r n, term k := by
      simp_rw [smul_eq_mul]
      refine (Finset.sum_subset (fun k hk ↦ Finset.mem_Iic.mpr (Finset.mem_Icc.mp hk).2)
        fun k hk hnot ↦ ?_).symm
      have hkr : k < r := by
        have := Finset.mem_Iic.mp hk
        simp only [Finset.mem_Icc, not_and_or, not_le] at hnot; omega
      simp [Nat.descFactorial_eq_zero_iff_lt.mpr hkr]
    have hreindex : ∑ k ∈ Finset.Icc r n, term k =
        ((n.descFactorial r : ℝ) * (p : ℝ) ^ r) * ∑ j ∈ Finset.range (n - r + 1),
          (p : ℝ) ^ j * (1 - (p : ℝ)) ^ (n - r - j) * ((n - r).choose j : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij (· - r)
        (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
        (fun k₁ hk₁ k₂ hk₂ h ↦ by
          have := (Finset.mem_Icc.mp hk₁).1; have := (Finset.mem_Icc.mp hk₂).1
          dsimp at h; omega)
        (fun j hj ↦ ⟨j + r, Finset.mem_Icc.mpr ⟨Nat.le_add_left r j,
          by have := Finset.mem_range.mp hj; omega⟩, Nat.add_sub_cancel j r⟩)
        fun k hk ↦ ?_
      have hkr : r ≤ k := (Finset.mem_Icc.mp hk).1
      have hcombR : (n.choose k : ℝ) * (k.descFactorial r : ℝ) =
          (n.descFactorial r : ℝ) * ((n - r).choose (k - r) : ℝ) := mod_cast by
        rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
          ← mul_assoc, mul_comm (n.choose k), mul_assoc, Nat.choose_mul hkr, mul_assoc]
      dsimp only [term]
      rw [show (p : ℝ) ^ k = (p : ℝ) ^ r * (p : ℝ) ^ (k - r) by
          rw [← pow_add, Nat.add_sub_cancel' hkr], show n - k = n - r - (k - r) by omega]
      linear_combination (p : ℝ) ^ r * (p : ℝ) ^ (k - r) *
        (1 - (p : ℝ)) ^ (n - r - (k - r)) * hcombR
    rw [hsplit, hreindex, ← add_pow, add_sub_cancel, one_pow, mul_one]

private lemma tendsto_factorialMoment_binomial {p : ℕ → unitInterval} {y : ℝ≥0}
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop (𝓝 (y : ℝ))) (r : ℕ) :
    Tendsto (fun n : ℕ ↦ factorialMoment (fun k : ℕ ↦ (k : ℝ)) r (binomial n (p n)))
      atTop (𝓝 ((y : ℝ) ^ r)) := by
  have hp0 : Tendsto (fun n : ℕ ↦ (p n : ℝ)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun n : ℕ ↦ ((n : ℝ) * (p n : ℝ)) * (n : ℝ)⁻¹)
        atTop (𝓝 ((y : ℝ) * 0)) :=
      hp.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [mul_zero] at hmul
    refine hmul.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    dsimp only; have hn0 : (n : ℝ) ≠ 0 := by positivity
    field_simp [hn0]
  have hprod : Tendsto
      (fun n : ℕ ↦ ∏ j ∈ Finset.range r, (((n : ℝ) - (j : ℝ)) * (p n : ℝ)))
      atTop (𝓝 ((y : ℝ) ^ r)) := by
    rw [show (y : ℝ) ^ r = ∏ _j ∈ Finset.range r, (y : ℝ) by simp]
    refine tendsto_finsetProd (Finset.range r) fun j _ ↦ ?_
    simpa only [mul_zero, sub_zero] using
      (hp.sub (hp0.const_mul (j : ℝ))).congr fun n ↦ by ring
  refine hprod.congr' (eventually_atTop.mpr ⟨r, fun n _ ↦ ?_⟩)
  dsimp only; rw [factorialMoment_natCast_binomial, ← descPochhammer_eval_eq_descFactorial,
    descPochhammer_eval_eq_prod_range,
    show (p n : ℝ) ^ r = ∏ _j ∈ Finset.range r, (p n : ℝ) by simp,
    ← Finset.prod_mul_distrib]

/-- **Poisson law of rare events** (weak convergence in `ProbabilityMeasure ℕ`). -/
theorem tendsto_binomial_poissonMeasure {p : ℕ → unitInterval} {y : ℝ≥0}
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop (𝓝 (y : ℝ))) :
    Tendsto (fun n : ℕ ↦ (binomial n (p n)).toProbabilityMeasure) atTop
      (𝓝 (poissonMeasure y).toProbabilityMeasure) :=
  tendsto_probabilityMeasure_poissonMeasure_of_tendsto_factorialMoment
    (fun _ ↦ Eventually.of_forall fun _ ↦ integrable_binomial _)
    (fun r ↦ tendsto_factorialMoment_binomial hp r)

/-- **Poisson law of rare events** (total-variation convergence). -/
theorem tendsto_tvDist_binomial_poissonMeasure {p : ℕ → unitInterval} {y : ℝ≥0}
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop (𝓝 (y : ℝ))) :
    Tendsto (fun n : ℕ ↦ tvDist (binomial n (p n)) (poissonMeasure y)) atTop (𝓝 0) :=
  ((tfae_tendsto_probabilityMeasure_nat (fun n ↦ (binomial n (p n)).toProbabilityMeasure)
    (poissonMeasure y).toProbabilityMeasure atTop).out 1 2).mp (tendsto_binomial_poissonMeasure hp)

/-- Active positive witness for the factorial-moment Poisson criterion: for every `y : ℝ≥0`,
`Bin(n + 1, min(y / (n + 1), 1))` converges weakly and in total variation to `poissonMeasure y`. -/
theorem tendsto_binomial_div_poissonMeasure (y : ℝ≥0) :
    let p : ℕ → unitInterval :=
      fun n ↦ Set.projIcc 0 1 zero_le_one ((y : ℝ) / ((n + 1 : ℕ) : ℝ))
    Tendsto (fun n : ℕ ↦ (binomial (n + 1) (p n)).toProbabilityMeasure) atTop
        (𝓝 (poissonMeasure y).toProbabilityMeasure) ∧
      Tendsto (fun n : ℕ ↦ tvDist (binomial (n + 1) (p n)) (poissonMeasure y))
        atTop (𝓝 0) := by
  intro p
  let q : ℕ → unitInterval := fun n ↦ Set.projIcc 0 1 zero_le_one ((y : ℝ) / (n : ℝ))
  have hq : Tendsto (fun n : ℕ ↦ (n : ℝ) * (q n : ℝ)) atTop (𝓝 (y : ℝ)) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (y : ℝ)
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨max N 1, fun n hn ↦ ?_⟩)
    dsimp only
    have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
    have hny : (y : ℝ) ≤ (n : ℝ) := hN.le.trans (mod_cast (le_max_left N 1).trans hn)
    have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
    rw [show (q n : ℝ) = (y : ℝ) / (n : ℝ) by
      simp [q, Set.projIcc_of_mem zero_le_one ⟨by positivity, (div_le_one hn0).mpr hny⟩],
      mul_div_cancel₀ _ hn0.ne']
  exact ⟨(tendsto_binomial_poissonMeasure hq).comp (tendsto_add_atTop_nat 1),
    (tendsto_tvDist_binomial_poissonMeasure hq).comp (tendsto_add_atTop_nat 1)⟩

/-- Sharpness / negative witness: `Measure.dirac (2 : ℕ)` matches the falling-factorial moments of
`poissonMeasure 2` at `r = 0, 1` (`1` and `2`), fails at `r = 2` (`2 ≠ 4`), and is distinct from
`poissonMeasure 2`. -/
theorem exists_factorialMoment_match_two_ne_poissonMeasure :
    ∃ μ : Measure ℕ, IsProbabilityMeasure μ ∧
      factorialMoment (fun k : ℕ ↦ (k : ℝ)) 0 μ = (2 : ℝ) ^ 0 ∧
      factorialMoment (fun k : ℕ ↦ (k : ℝ)) 1 μ = (2 : ℝ) ^ 1 ∧
      factorialMoment (fun k : ℕ ↦ (k : ℝ)) 2 μ ≠ (2 : ℝ) ^ 2 ∧
      μ ≠ poissonMeasure 2 := by
  refine ⟨Measure.dirac 2, inferInstance, by simp, ?_, ?_, ?_⟩
  · rw [factorialMoment_one, moment_one, integral_dirac]; norm_num
  · rw [factorialMoment_natCast, integral_dirac]; norm_num [Nat.descFactorial]
  · intro heq
    have h0 := congrArg (fun m : Measure ℕ ↦ m.real {0}) heq
    have hL : (Measure.dirac (2 : ℕ)).real {0} = 0 := by
      simp [Measure.real, Measure.dirac_apply' _ (measurableSet_singleton 0)]
    have hR : (poissonMeasure 2).real {0} = Real.exp (-2) := by
      simpa using TauCeti.Probability.poissonMeasure_real_singleton_zero 2
    rw [hL, hR] at h0; linarith [Real.exp_pos (-2)]

end ProbabilityTheory
