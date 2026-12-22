module

public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.NumberTheory.ArithmeticFunction.ErdosKac
import PaperLib.NumberTheory.ArithmeticFunction.ShiftedPrimeMoments
import PaperLib.NumberTheory.ArithmeticFunction.StronglyAdditive
import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import PaperLib.NumberTheory.Sieve.BrunTitchmarsh
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# The Erdős–Pomerance Gaussian Law for $\omega(\varphi(n))$

Establishes the Erdős–Pomerance central limit theorem for the number of distinct prime divisors
of Euler's totient function $\omega(\varphi(n))$ (`ArithmeticFunction.cardDistinctFactors
(Nat.totient n)`) on initial integer intervals `[1, ⌊x⌋₊]` under standard Lean axioms.

For every real threshold `a`, the proportion of integers `1 ≤ n ≤ ⌊x⌋₊` satisfying
`ω(φ(n)) - (1 / 2) (log log x)^2 ≤ (a / √3) (log log x)^(3 / 2)` converges as `x → ∞` to the
standard normal cumulative distribution function `cdf (gaussianReal 0 1) a`.

The proof transfers `ArithmeticFunction.tendsto_erdosKac_logLogPrimeSum` via
`ArithmeticFunction.tendsto_card_Icc_le_of_tendsto_approx` using an `L¹ + L²` decomposition of
`ω(φ(n)) - L(n)` from Brun–Titchmarsh prime-reciprocal bounds and shifted-prime moments.

## Main declarations

* `ArithmeticFunction.tendsto_erdosPomerance_totient`: the Erdős–Pomerance Gaussian central limit
  theorem for `ω(φ(n))`.

## References

* Sudhir Pujahari, Punya Plaban Satpathy, *Erdős-Kac type theorem for the number of scattering
  geodesics on modular surface*, arXiv:2506.07474 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped Topology

namespace ArithmeticFunction

section ErdosPomerance

private def oddPrimeFactors (n : ℕ) : Finset ℕ :=
  n.primeFactors.filter (3 ≤ ·)

private noncomputable def shiftedPrimeOmegaSum (n : ℕ) : ℝ :=
  ∑ p ∈ oddPrimeFactors n, (cardDistinctFactors (p - 1) : ℝ)

private def shiftedPrimeUnion (n : ℕ) : Finset ℕ :=
  (oddPrimeFactors n).biUnion fun p ↦ (p - 1).primeFactors

private noncomputable def shiftedPrimeError (p : ℕ) : ℝ :=
  (cardDistinctFactors (p - 1) : ℝ) - Real.log (Real.log (p : ℝ))

private noncomputable def erdosPomeranceCutoff (x : ℝ) : ℝ :=
  x ^ ((1 : ℝ) / 4)

private noncomputable def smallPrimeBulk (x : ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ (oddPrimeFactors n).filter (fun p : ℕ ↦ (p : ℝ) ≤ erdosPomeranceCutoff x),
    shiftedPrimeError p

private noncomputable def largePrimeTail (x : ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ (oddPrimeFactors n).filter (fun p : ℕ ↦ erdosPomeranceCutoff x < (p : ℝ)),
    shiftedPrimeError p

private def primeCongrMultiplicity (q n : ℕ) : ℕ :=
  ((oddPrimeFactors n).filter (fun p ↦ q ∣ p - 1)).card

private lemma sum_Icc_ite_dvd_le {x : ℝ} (hx : 0 ≤ x) (P : Finset ℕ) (d : ℕ → ℕ)
    (hd : ∀ p ∈ P, 1 ≤ d p) (f : ℕ → ℝ) (hf : ∀ p ∈ P, 0 ≤ f p) :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∑ p ∈ P, if d p ∣ n then f p else 0) ≤
      x * ∑ p ∈ P, f p / (d p : ℝ) := by
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  exact (mul_le_mul_of_nonneg_left (Nat.card_filter_dvd_Icc_le (hd p hp) hx)
    (hf p hp)).trans_eq (by ring)

/-! ### Part 1: Elementary Logarithmic and Power Asymptotics -/

private lemma tendsto_log2_atTop : Tendsto (fun x : ℝ ↦ Real.log (Real.log x)) atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

private lemma tendsto_log3_div_sqrt_log2 :
    Tendsto (fun x : ℝ ↦ Real.log (Real.log (Real.log x)) / Real.sqrt (Real.log (Real.log x)))
      atTop (𝓝 0) := by
  have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  refine (h1.comp tendsto_log2_atTop).congr' ?_
  filter_upwards [tendsto_log2_atTop.eventually (eventually_ge_atTop (0 : ℝ))] with x _
  simp only [Function.comp_apply, Real.sqrt_eq_rpow]

private lemma tendsto_log_sq_div_sqrt :
    Tendsto (fun x : ℝ ↦ (Real.log x) ^ 2 / x ^ ((1 : ℝ) / 2)) atTop (𝓝 0) := by
  have h2 :=
    ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero).pow 2
  rw [zero_pow (by norm_num)] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  rw [div_pow, ← Real.rpow_natCast (x ^ ((1 : ℝ) / 4)) 2, ← Real.rpow_mul hx]; norm_num

private lemma one_lt_log_of_sixteen_le {x : ℝ} (hx : (16 : ℝ) ≤ x) : 1 < Real.log x := by
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog_le := Real.log_le_log (by norm_num) hx
  have hlog16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
  linarith

private lemma one_lt_log_log_of_sixteen_le {x : ℝ} (hx : (16 : ℝ) ≤ x) :
    1 < Real.log (Real.log x) := by
  have he : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog_le := Real.log_le_log (by norm_num) hx
  have hlog16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
  rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) (by linarith)

private lemma sixteen_le_erdosPomeranceCutoff {x : ℝ} (hx : (16 ^ 4 : ℝ) ≤ x) :
    16 ≤ erdosPomeranceCutoff x := by
  dsimp only [erdosPomeranceCutoff]
  rw [show (16 : ℝ) = ((16 ^ 4 : ℝ)) ^ ((1 : ℝ) / 4) by
    rw [← Real.rpow_natCast (16 : ℝ) 4, ← Real.rpow_mul (by norm_num)]; norm_num]
  exact Real.rpow_le_rpow (by norm_num) hx (by norm_num)

private lemma erdosPomeranceCutoff_le_self {x : ℝ} (hx : 1 ≤ x) : erdosPomeranceCutoff x ≤ x :=
  (Real.rpow_le_rpow_of_exponent_le hx (by norm_num)).trans_eq (Real.rpow_one x)

private lemma log_log_erdosPomeranceCutoff {x : ℝ} (hx : (16 ^ 4 : ℝ) ≤ x) :
    Real.log (Real.log x) - Real.log (Real.log (erdosPomeranceCutoff x)) = Real.log 4 := by
  have hlogx_pos : 0 < Real.log x :=
    zero_lt_one.trans (one_lt_log_of_sixteen_le (by linarith : (16 : ℝ) ≤ x))
  dsimp only [erdosPomeranceCutoff]
  rw [Real.log_rpow (by linarith), Real.log_mul (by norm_num) hlogx_pos.ne',
    show (1 : ℝ) / 4 = (4 : ℝ)⁻¹ by norm_num, Real.log_inv]
  ring

/-! ### Part 2: $L^1$ Comparison between $\omega(\varphi(n))$ and $U(n)$ -/

private lemma shiftedPrimeUnion_subset_primeFactors_totient {n : ℕ} (hn : 1 ≤ n) :
    shiftedPrimeUnion n ⊆ (Nat.totient n).primeFactors := by
  intro q hq; rcases Finset.mem_biUnion.mp hq with ⟨p, hp, hqp⟩
  rw [oddPrimeFactors, Finset.mem_filter] at hp
  have hdvd : p - 1 ∣ Nat.totient n := by
    rw [← Nat.totient_prime (Nat.prime_of_mem_primeFactors hp.1)]
    exact Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp.1)
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hqp,
    (Nat.dvd_of_mem_primeFactors hqp).trans hdvd, (Nat.totient_pos.mpr hn).ne'⟩

private lemma primeFactors_totient_sdiff_shiftedPrimeUnion_subset {n : ℕ} (hn : 1 ≤ n) :
    (Nat.totient n).primeFactors \ shiftedPrimeUnion n ⊆
      n.primeFactors.filter (fun p ↦ p ^ 2 ∣ n) := by
  intro q hq; rcases Finset.mem_sdiff.mp hq with ⟨hq_tot, hq_not⟩
  have hq_prime := Nat.prime_of_mem_primeFactors hq_tot
  have hq_dvd := Nat.dvd_of_mem_primeFactors hq_tot
  have hn0 : n ≠ 0 := by omega
  rw [Nat.totient_eq_prod_factorization hn0, Finsupp.prod, Nat.support_factorization] at hq_dvd
  have hdvd_prod : ∀ S : Finset ℕ, q ∣ ∏ p ∈ S, (p ^ (n.factorization p - 1) * (p - 1)) →
      ∃ p ∈ S, q ∣ p ^ (n.factorization p - 1) * (p - 1) := by
    intro S; induction S using Finset.induction_on with
    | empty => intro h; simp [hq_prime.ne_one] at h
    | @insert a S ha ih =>
      rw [Finset.prod_insert ha]; intro h
      rcases hq_prime.dvd_mul.mp h with ha' | hS
      · exact ⟨a, Finset.mem_insert_self a S, ha'⟩
      · obtain ⟨p, hp, hqp⟩ := ih hS; exact ⟨p, Finset.mem_insert_of_mem hp, hqp⟩
  obtain ⟨p, hp, hqp⟩ := hdvd_prod n.primeFactors hq_dvd
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  rcases hq_prime.dvd_mul.mp hqp with hq_pow | hq_sub
  · have hfac_ne : n.factorization p - 1 ≠ 0 := fun h0 ↦ by
      rw [h0, pow_zero] at hq_pow; exact hq_prime.not_dvd_one hq_pow
    obtain rfl : q = p :=
      (Nat.prime_dvd_prime_iff_eq hq_prime hp_prime).mp (hq_prime.dvd_of_dvd_pow hq_pow)
    exact Finset.mem_filter.mpr ⟨hp, (hq_prime.pow_dvd_iff_le_factorization hn0).mpr (by omega)⟩
  · exfalso; have hp2 : p ≠ 2 := by rintro rfl; exact hq_prime.not_dvd_one hq_sub
    have hp3 : 3 ≤ p := by have := hp_prime.two_le; omega
    exact hq_not (Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hp3⟩,
      Nat.mem_primeFactors.mpr ⟨hq_prime, hq_sub, by omega⟩⟩)

private lemma abs_omega_totient_sub_card_shiftedPrimeUnion_le {n : ℕ} (hn : 1 ≤ n) :
    |(cardDistinctFactors (Nat.totient n) : ℝ) - ((shiftedPrimeUnion n).card : ℝ)| ≤
      ((n.primeFactors.filter (fun p ↦ p ^ 2 ∣ n)).card : ℝ) := by
  have hsub := shiftedPrimeUnion_subset_primeFactors_totient hn
  have hcard_le : (shiftedPrimeUnion n).card ≤ cardDistinctFactors (Nat.totient n) := by
    rw [cardDistinctFactors_eq_card_primeFactors]; exact Finset.card_le_card hsub
  rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hcard_le))]
  have hnat : cardDistinctFactors (Nat.totient n) - (shiftedPrimeUnion n).card ≤
      (n.primeFactors.filter (fun p ↦ p ^ 2 ∣ n)).card := by
    rw [cardDistinctFactors_eq_card_primeFactors, ← Finset.card_sdiff_of_subset hsub]
    exact Finset.card_le_card (primeFactors_totient_sdiff_shiftedPrimeUnion_subset hn)
  have hreal : ((cardDistinctFactors (Nat.totient n) - (shiftedPrimeUnion n).card : ℕ) : ℝ) ≤
      ((n.primeFactors.filter (fun p ↦ p ^ 2 ∣ n)).card : ℝ) := by exact_mod_cast hnat
  rwa [Nat.cast_sub hcard_le] at hreal

private lemma sum_Icc_card_primeFactors_sq_dvd_le {x : ℝ} (hx : 0 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((n.primeFactors.filter (fun p ↦ p ^ 2 ∣ n)).card : ℝ) ≤ 2 * x := by
  have hcard_eq (n : ℕ) (hn : n ∈ Finset.Icc 1 ⌊x⌋₊) :
      ((n.primeFactors.filter (fun p ↦ p ^ 2 ∣ n)).card : ℝ) =
        ∑ p ∈ Nat.primesLE ⌊x⌋₊, if p ^ 2 ∣ n then (1 : ℝ) else 0 := by
    have hn1 := (Finset.mem_Icc.mp hn).1; have hnx := (Finset.mem_Icc.mp hn).2
    have hset : n.primeFactors.filter (fun p ↦ p ^ 2 ∣ n) =
        (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ p ^ 2 ∣ n) := by
      ext p; simp only [Finset.mem_filter, Nat.mem_primeFactors, Nat.mem_primesLE, ne_eq]
      exact ⟨fun ⟨⟨hp, _, _⟩, hp2⟩ ↦ ⟨⟨le_trans (le_trans (Nat.le_self_pow (by decide) p)
          (Nat.le_of_dvd hn1 hp2)) hnx, hp⟩, hp2⟩,
        fun ⟨⟨_, hp⟩, hp2⟩ ↦ ⟨⟨hp, dvd_trans (dvd_pow_self p (by decide)) hp2, by omega⟩, hp2⟩⟩
    rw [hset, Finset.card_filter]; push_cast; rfl
  have hsum := sum_Icc_ite_dvd_le hx (Nat.primesLE ⌊x⌋₊) (fun p ↦ p ^ 2)
    (fun p hp ↦ one_le_pow₀ (Nat.prime_of_mem_primesLE hp).one_lt.le)
    (fun _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one)
  have hsub_le : ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / ((p ^ 2 : ℕ) : ℝ) ≤
      ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, 1 / (k : ℝ) ^ 2 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ Finset.mem_Icc.mpr
      ⟨(Nat.prime_of_mem_primesLE hp).one_lt.le, Nat.le_of_mem_primesLE hp⟩)
      fun _ _ _ ↦ by positivity).trans_eq' ?_
    exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; rfl
  calc ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((n.primeFactors.filter (fun p ↦ p ^ 2 ∣ n)).card : ℝ)
      = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∑ p ∈ Nat.primesLE ⌊x⌋₊, if p ^ 2 ∣ n then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl hcard_eq
    _ ≤ x * ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / ((p ^ 2 : ℕ) : ℝ) := hsum
    _ ≤ x * ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, 1 / (k : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsub_le hx
    _ ≤ x * 2 := mul_le_mul_of_nonneg_left (Nat.sum_inv_sq_Icc_le_two ⌊x⌋₊) hx
    _ = 2 * x := by ring

private lemma shiftedPrimeOmegaSum_sub_card_eq {x : ℝ} {n : ℕ} (hn1 : 1 ≤ n) (hnx : n ≤ ⌊x⌋₊) :
    shiftedPrimeOmegaSum n - ((shiftedPrimeUnion n).card : ℝ) =
      ∑ q ∈ Nat.primesLE ⌊x⌋₊, ((primeCongrMultiplicity q n - 1 : ℕ) : ℝ) := by
  have hodd_dvd {p : ℕ} (hp : p ∈ oddPrimeFactors n) : p ≤ ⌊x⌋₊ := by
    rw [oddPrimeFactors, Finset.mem_filter] at hp
    exact le_trans (Nat.le_of_dvd hn1 (Nat.dvd_of_mem_primeFactors hp.1)) hnx
  have hsum_nat :
      ∑ p ∈ oddPrimeFactors n, cardDistinctFactors (p - 1) =
        ∑ q ∈ Nat.primesLE ⌊x⌋₊, primeCongrMultiplicity q n := by
    calc ∑ p ∈ oddPrimeFactors n, cardDistinctFactors (p - 1)
        = ∑ p ∈ oddPrimeFactors n, ∑ q ∈ Nat.primesLE ⌊x⌋₊,
            if q ∈ (p - 1).primeFactors then 1 else 0 := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          rw [cardDistinctFactors_eq_card_primeFactors, Finset.card_eq_sum_ones,
            ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext q; simp only [Finset.mem_filter, Nat.mem_primesLE]
          refine ⟨fun hq ↦ ⟨⟨?_, Nat.prime_of_mem_primeFactors hq⟩, hq⟩, fun hq ↦ hq.2⟩
          have hp_le := hodd_dvd hp
          have hqp := Nat.le_of_dvd (by rw [oddPrimeFactors, Finset.mem_filter] at hp; omega)
            (Nat.dvd_of_mem_primeFactors hq)
          omega
      _ = ∑ q ∈ Nat.primesLE ⌊x⌋₊, primeCongrMultiplicity q n := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q hq ↦ ?_
          rw [primeCongrMultiplicity, Finset.card_filter]
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          have hp3 : 3 ≤ p := (Finset.mem_filter.mp hp).2
          have hiff : q ∈ (p - 1).primeFactors ↔ q ∣ p - 1 :=
            ⟨fun h ↦ (Nat.mem_primeFactors.mp h).2.1,
              fun h ↦ Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE hq, h, by omega⟩⟩
          simp [hiff]
  have hcard_nat :
      (shiftedPrimeUnion n).card =
        ∑ q ∈ Nat.primesLE ⌊x⌋₊, if 1 ≤ primeCongrMultiplicity q n then 1 else 0 := by
    rw [← Finset.card_filter]; congr 1; ext q; rw [Finset.mem_filter]
    constructor
    · intro hq; rcases Finset.mem_biUnion.mp hq with ⟨p, hp, hqp⟩
      have hp_le := hodd_dvd hp; have hp3 : 3 ≤ p := (Finset.mem_filter.mp hp).2
      have hqp_le := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hqp)
      exact ⟨Nat.mem_primesLE.mpr ⟨by omega, Nat.prime_of_mem_primeFactors hqp⟩,
        Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, Nat.dvd_of_mem_primeFactors hqp⟩⟩⟩
    · rintro ⟨hq, hpos⟩; obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos; rw [Finset.mem_filter] at hp
      have hp3 : 3 ≤ p := (Finset.mem_filter.mp hp.1).2
      exact Finset.mem_biUnion.mpr ⟨p, hp.1,
        Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE hq, hp.2, by omega⟩⟩
  have hsum_r :
      shiftedPrimeOmegaSum n = ∑ q ∈ Nat.primesLE ⌊x⌋₊, (primeCongrMultiplicity q n : ℝ) := by
    have hcast : ((∑ p ∈ oddPrimeFactors n, cardDistinctFactors (p - 1) : ℕ) : ℝ) =
        ((∑ q ∈ Nat.primesLE ⌊x⌋₊, primeCongrMultiplicity q n : ℕ) : ℝ) := by
      exact_mod_cast hsum_nat
    push_cast at hcast; exact hcast
  have hcard_r : ((shiftedPrimeUnion n).card : ℝ) =
      ∑ q ∈ Nat.primesLE ⌊x⌋₊, if 1 ≤ primeCongrMultiplicity q n then (1 : ℝ) else 0 := by
    have hcast : ((shiftedPrimeUnion n).card : ℝ) =
        ((∑ q ∈ Nat.primesLE ⌊x⌋₊, if 1 ≤ primeCongrMultiplicity q n then 1 else 0 : ℕ) : ℝ) := by
      exact_mod_cast hcard_nat
    simpa only [Nat.cast_sum, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero] using hcast
  rw [hsum_r, hcard_r, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  split_ifs with hq
  · rw [Nat.cast_sub hq, Nat.cast_one]
  · have : primeCongrMultiplicity q n = 0 := by omega
    simp [this]

private lemma sum_Icc_inv_sq_le_inv_pred {a b : ℕ} (ha : 2 ≤ a) :
    (∑ k ∈ Finset.Icc a b, (1 / (k : ℝ) ^ 2)) ≤ 1 / ((a : ℝ) - 1) := by
  have ha1_pos : (0 : ℝ) < (a : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    linarith
  by_cases hba : b < a
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  · push Not at hba
    have hstrong : ∀ m : ℕ, a ≤ m →
        (∑ k ∈ Finset.Icc a m, (1 / (k : ℝ) ^ 2)) ≤ 1 / ((a : ℝ) - 1) - 1 / (m : ℝ) := by
      refine Nat.le_induction ?_ ?_
      · rw [Finset.Icc_self, Finset.sum_singleton]
        have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
        rw [show 1 / ((a : ℝ) - 1) - 1 / (a : ℝ) = 1 / ((a : ℝ) * ((a : ℝ) - 1)) by
          field_simp [ha_pos.ne', ha1_pos.ne']; ring]
        exact one_div_le_one_div_of_le (mul_pos ha_pos ha1_pos) (by nlinarith)
      · intro m hm ih
        rw [Finset.sum_Icc_succ_top (by omega)]
        have hm_pos : (0 : ℝ) < (m : ℝ) := by
          have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (ha.trans hm)
          linarith
        have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hstep : 1 / (((m + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
          rw [show 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) = 1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) by
            push_cast; field_simp [hm_pos.ne', (by positivity : (m : ℝ) + 1 ≠ 0)]; ring]
          exact one_div_le_one_div_of_le (mul_pos hm_pos hm1_pos) (by push_cast; nlinarith)
        linarith
    exact (hstrong b hba).trans (by linarith [show (0 : ℝ) ≤ 1 / (b : ℝ) by positivity])

private lemma sum_primes_sub_one_inv_le {P : Finset ℕ} {Q : ℝ}
    (hQ : 4 ≤ Q) (hP : ∀ q ∈ P, q.Prime ∧ (q : ℝ) ≤ Q) :
    (∑ q ∈ P, 1 / ((q - 1 : ℕ) : ℝ)) ≤ 1 + Real.log Q := by
  have hinj : Set.InjOn (fun q : ℕ ↦ q - 1) (P : Set ℕ) := fun q₁ hq₁ q₂ hq₂ heq ↦ by
    have h2₁ := (hP q₁ hq₁).1.two_le; have h2₂ := (hP q₂ hq₂).1.two_le
    dsimp only at heq; omega
  have hsub : P.image (fun q : ℕ ↦ q - 1) ⊆ Finset.Icc 1 ⌊Q⌋₊ := fun k hk ↦ by
    rcases Finset.mem_image.mp hk with ⟨q, hq, rfl⟩
    have hq2 := (hP q hq).1.two_le; have hqQ := Nat.le_floor (hP q hq).2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hQ_floor1 : 1 ≤ ⌊Q⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hlog_le := Real.log_le_log (by exact_mod_cast hQ_floor1) (Nat.floor_le (by linarith))
  calc ∑ q ∈ P, 1 / ((q - 1 : ℕ) : ℝ)
      = ∑ k ∈ P.image (fun q : ℕ ↦ q - 1), 1 / (k : ℝ) :=
        (Finset.sum_image (f := fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) hinj).symm
    _ ≤ ∑ k ∈ Finset.Icc 1 ⌊Q⌋₊, 1 / (k : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = (harmonic ⌊Q⌋₊ : ℝ) := by
        simp only [harmonic_eq_sum_Icc, one_div, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    _ ≤ 1 + Real.log (⌊Q⌋₊ : ℝ) := harmonic_le_one_add_log ⌊Q⌋₊
    _ ≤ 1 + Real.log Q := by linarith

private lemma sum_primes_sub_one_inv_sq_le {P : Finset ℕ} {Q x : ℝ}
    (hQ : 4 ≤ Q) (hP : ∀ q ∈ P, q.Prime ∧ q ≤ ⌊x⌋₊ ∧ Q < (q : ℝ)) :
    (∑ q ∈ P, 1 / ((q - 1 : ℕ) : ℝ) ^ 2) ≤ 2 / Q := by
  have hinj : Set.InjOn (fun q : ℕ ↦ q - 1) (P : Set ℕ) := fun q₁ hq₁ q₂ hq₂ heq ↦ by
    have h2₁ := (hP q₁ hq₁).1.two_le; have h2₂ := (hP q₂ hq₂).1.two_le
    dsimp only at heq; omega
  have hsub : P.image (fun q : ℕ ↦ q - 1) ⊆ Finset.Icc ⌊Q⌋₊ ⌊x⌋₊ := fun k hk ↦ by
    rcases Finset.mem_image.mp hk with ⟨q, hq, rfl⟩
    have hfloor_lt : ⌊Q⌋₊ < q := by
      exact_mod_cast (Nat.floor_le (by linarith)).trans_lt (hP q hq).2.2
    have hqx := (hP q hq).2.1
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hQ_floor4 : 4 ≤ ⌊Q⌋₊ := Nat.le_floor (by exact_mod_cast hQ)
  have hden_le : Q / 2 ≤ (⌊Q⌋₊ : ℝ) - 1 := by linarith [Nat.lt_floor_add_one Q]
  have hinv_le : 1 / ((⌊Q⌋₊ : ℝ) - 1) ≤ 2 / Q :=
    (one_div_le_one_div_of_le (by linarith) hden_le).trans_eq (by ring)
  calc ∑ q ∈ P, 1 / ((q - 1 : ℕ) : ℝ) ^ 2
      = ∑ k ∈ P.image (fun q : ℕ ↦ q - 1), 1 / (k : ℝ) ^ 2 :=
        (Finset.sum_image (f := fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2) hinj).symm
    _ ≤ ∑ k ∈ Finset.Icc ⌊Q⌋₊ ⌊x⌋₊, 1 / (k : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ ≤ 1 / ((⌊Q⌋₊ : ℝ) - 1) := sum_Icc_inv_sq_le_inv_pred (by omega)
    _ ≤ 2 / Q := hinv_le

private lemma oddPrimeFactors_filter_dvd_sub_subset_primesCongrOne {x : ℝ} (hx0 : 0 ≤ x)
    {n q : ℕ} (hn : n ∈ Finset.Icc 1 ⌊x⌋₊) :
    (oddPrimeFactors n).filter (fun p ↦ q ∣ p - 1) ⊆
      (Nat.primesCongrOne q x).filter (fun p ↦ p ∣ n) := by
  intro p hp; rw [Finset.mem_filter, oddPrimeFactors, Finset.mem_filter] at hp
  have hp_prime := Nat.prime_of_mem_primeFactors hp.1.1
  have hpn := Nat.dvd_of_mem_primeFactors hp.1.1
  have hpx : (p : ℝ) ≤ x := (Nat.cast_le.mpr (le_trans (Nat.le_of_dvd (Finset.mem_Icc.mp hn).1
    hpn) (Finset.mem_Icc.mp hn).2)).trans (Nat.floor_le hx0)
  have hmod : p ≡ 1 [MOD q] := (Nat.isPrimeCongrOne_iff.mp
    (Nat.isPrimeCongrOne_iff_prime_and_dvd_sub_one.mpr ⟨hp_prime, hp.2⟩)).2
  exact Finset.mem_filter.mpr ⟨Nat.mem_primesCongrOne_iff.mpr ⟨hp_prime, hpx, hmod⟩, hpn⟩

private lemma sum_Icc_primeCongrMultiplicity_small_le {x : ℝ}
    (hx_e : Real.exp (Real.exp 1) < x) (hQ4 : 4 ≤ Real.log (Real.log x)) :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        ∑ q ∈ (Nat.primesLE ⌊x⌋₊).filter (fun q : ℕ ↦ (q : ℝ) ≤ Real.log (Real.log x)),
          ((primeCongrMultiplicity q n - 1 : ℕ) : ℝ)) ≤
      109 * x * Real.log (Real.log x) * (1 + Real.log (Real.log (Real.log x))) := by
  have hx0 : 0 ≤ x := (Real.exp_pos _).le.trans hx_e.le
  let Q := Real.log (Real.log x)
  have hQ0 : 0 ≤ Q := by dsimp only [Q]; linarith
  let P_lo := (Nat.primesLE ⌊x⌋₊).filter (fun q : ℕ ↦ (q : ℝ) ≤ Q)
  have h_swap_q (q : ℕ) (hq : q ∈ P_lo) :
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((primeCongrMultiplicity q n - 1 : ℕ) : ℝ)) ≤
        109 * x * Q / ((q - 1 : ℕ) : ℝ) := by
    have hq_prime := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hq).1
    have hsum := sum_Icc_ite_dvd_le hx0 (Nat.primesCongrOne q x) id
      (fun p hp ↦ (Nat.mem_primesCongrOne_iff.mp hp).1.one_lt.le)
      (fun _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one)
    calc ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((primeCongrMultiplicity q n - 1 : ℕ) : ℝ)
        ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            ∑ p ∈ Nat.primesCongrOne q x, if p ∣ n then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hnat : primeCongrMultiplicity q n - 1 ≤
              ((Nat.primesCongrOne q x).filter (fun p ↦ p ∣ n)).card := (Nat.sub_le _ _).trans
            (Finset.card_le_card (oddPrimeFactors_filter_dvd_sub_subset_primesCongrOne hx0 hn))
          calc ((primeCongrMultiplicity q n - 1 : ℕ) : ℝ)
              ≤ (((Nat.primesCongrOne q x).filter (fun p ↦ p ∣ n)).card : ℝ) := by
                exact_mod_cast hnat
            _ = ∑ p ∈ Nat.primesCongrOne q x, if p ∣ n then (1 : ℝ) else 0 := by
                rw [Finset.card_filter]; push_cast; rfl
      _ ≤ x * ∑ p ∈ Nat.primesCongrOne q x, 1 / (p : ℝ) := hsum
      _ ≤ x * (109 * (Q / (q.totient : ℝ))) :=
          mul_le_mul_of_nonneg_left (Nat.sum_inv_primesCongrOne_le hq_prime.one_lt.le hx_e) hx0
      _ = 109 * x * Q / ((q - 1 : ℕ) : ℝ) := by rw [Nat.totient_prime hq_prime]; ring
  calc ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∑ q ∈ P_lo, ((primeCongrMultiplicity q n - 1 : ℕ) : ℝ)
      = ∑ q ∈ P_lo, ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((primeCongrMultiplicity q n - 1 : ℕ) : ℝ) :=
        Finset.sum_comm
    _ ≤ ∑ q ∈ P_lo, 109 * x * Q / ((q - 1 : ℕ) : ℝ) := Finset.sum_le_sum h_swap_q
    _ = 109 * x * Q * ∑ q ∈ P_lo, 1 / ((q - 1 : ℕ) : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ 109 * x * Q * (1 + Real.log Q) := mul_le_mul_of_nonneg_left
        (sum_primes_sub_one_inv_le hQ4 fun q hq ↦
          ⟨Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩)
        (by positivity)

private lemma sum_Icc_primeCongrMultiplicity_large_le {x : ℝ}
    (hx_e : Real.exp (Real.exp 1) < x) (hQ4 : 4 ≤ Real.log (Real.log x)) :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        ∑ q ∈ (Nat.primesLE ⌊x⌋₊).filter (fun q : ℕ ↦ Real.log (Real.log x) < (q : ℝ)),
          ((primeCongrMultiplicity q n - 1 : ℕ) : ℝ)) ≤
      2 * 109 ^ 2 * x * Real.log (Real.log x) := by
  have hx0 : 0 ≤ x := (Real.exp_pos _).le.trans hx_e.le
  let Q := Real.log (Real.log x)
  have hQ_pos : 0 < Q := by dsimp only [Q]; linarith
  let P_hi := (Nat.primesLE ⌊x⌋₊).filter (fun q : ℕ ↦ Q < (q : ℝ))
  have h_inner (n : ℕ) (hn : n ∈ Finset.Icc 1 ⌊x⌋₊) (q : ℕ) :
      ((primeCongrMultiplicity q n - 1 : ℕ) : ℝ) ≤
        ∑ p₁ ∈ Nat.primesCongrOne q x, ∑ p₂ ∈ (Nat.primesCongrOne q x).erase p₁,
          if p₁ * p₂ ∣ n then (1 : ℝ) else 0 := by
    let S := (oddPrimeFactors n).filter (fun p ↦ q ∣ p - 1)
    have hc_le : S.card - 1 ≤ S.card * (S.card - 1) := by
      rcases eq_or_ne S.card 0 with h0 | hpos; · simp [h0]
      · exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hpos)
    have hmul_eq : ((S.card * (S.card - 1) : ℕ) : ℝ) =
        ∑ p₁ ∈ S, ∑ p₂ ∈ S.erase p₁, if p₁ * p₂ ∣ n then (1 : ℝ) else 0 := by
      have hnat : S.card * (S.card - 1) = ∑ p₁ ∈ S, ∑ _p₂ ∈ S.erase p₁, 1 := by
        calc S.card * (S.card - 1) = ∑ p₁ ∈ S, (S.erase p₁).card := by
              rw [Finset.sum_congr rfl fun p₁ hp₁ ↦ Finset.card_erase_of_mem hp₁]
              simp
          _ = ∑ p₁ ∈ S, ∑ _p₂ ∈ S.erase p₁, 1 :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.card_eq_sum_ones _
      rw [hnat]; push_cast
      refine Finset.sum_congr rfl fun p₁ hp₁ ↦ Finset.sum_congr rfl fun p₂ hp₂ ↦ ?_
      have h1 := Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1
      have h2 := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hp₂).2).1
      have hdvd := ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors h1.1)
        (Nat.prime_of_mem_primeFactors h2.1)).mpr
        (Finset.mem_erase.mp hp₂).1.symm).mul_dvd_of_dvd_of_dvd
        (Nat.dvd_of_mem_primeFactors h1.1) (Nat.dvd_of_mem_primeFactors h2.1)
      simp [hdvd]
    have hS_sub : S ⊆ Nat.primesCongrOne q x :=
      (oddPrimeFactors_filter_dvd_sub_subset_primesCongrOne hx0 hn).trans (Finset.filter_subset _ _)
    calc ((primeCongrMultiplicity q n - 1 : ℕ) : ℝ)
        ≤ ((S.card * (S.card - 1) : ℕ) : ℝ) := by exact_mod_cast hc_le
      _ = ∑ p₁ ∈ S, ∑ p₂ ∈ S.erase p₁, if p₁ * p₂ ∣ n then (1 : ℝ) else 0 := hmul_eq
      _ ≤ ∑ p₁ ∈ S, ∑ p₂ ∈ (Nat.primesCongrOne q x).erase p₁,
            if p₁ * p₂ ∣ n then (1 : ℝ) else 0 :=
          Finset.sum_le_sum fun p₁ _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.erase_subset_erase p₁ hS_sub) fun _ _ _ ↦ by split_ifs <;> positivity
      _ ≤ ∑ p₁ ∈ Nat.primesCongrOne q x, ∑ p₂ ∈ (Nat.primesCongrOne q x).erase p₁,
            if p₁ * p₂ ∣ n then (1 : ℝ) else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg hS_sub
            fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  have h_swap_q (q : ℕ) (hq : q ∈ P_hi) :
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((primeCongrMultiplicity q n - 1 : ℕ) : ℝ)) ≤
        109 ^ 2 * x * Q ^ 2 / ((q - 1 : ℕ) : ℝ) ^ 2 := by
    have hq_prime := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hq).1
    calc ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((primeCongrMultiplicity q n - 1 : ℕ) : ℝ)
        ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∑ p₁ ∈ Nat.primesCongrOne q x,
            ∑ p₂ ∈ (Nat.primesCongrOne q x).erase p₁, if p₁ * p₂ ∣ n then (1 : ℝ) else 0 :=
          Finset.sum_le_sum fun n hn ↦ h_inner n hn q
      _ = ∑ p₁ ∈ Nat.primesCongrOne q x, ∑ p₂ ∈ (Nat.primesCongrOne q x).erase p₁,
            (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ p₁ * p₂ ∣ n)).card : ℝ) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p₂ _ ↦ by rw [Finset.card_filter]; push_cast; rfl
      _ ≤ ∑ p₁ ∈ Nat.primesCongrOne q x, ∑ p₂ ∈ (Nat.primesCongrOne q x).erase p₁,
            x / ((p₁ * p₂ : ℕ) : ℝ) :=
          Finset.sum_le_sum fun p₁ hp₁ ↦ Finset.sum_le_sum fun p₂ hp₂ ↦
            Nat.card_filter_dvd_Icc_le (Nat.mul_pos (Nat.mem_primesCongrOne_iff.mp hp₁).1.one_lt.le
              (Nat.mem_primesCongrOne_iff.mp (Finset.mem_erase.mp hp₂).2).1.one_lt.le) hx0
      _ ≤ ∑ p₁ ∈ Nat.primesCongrOne q x, ∑ p₂ ∈ Nat.primesCongrOne q x,
            x * (1 / (p₁ : ℝ)) * (1 / (p₂ : ℝ)) :=
          Finset.sum_le_sum fun p₁ _ ↦ (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.erase_subset p₁ _) fun _ _ _ ↦ by positivity).trans_eq
            (Finset.sum_congr rfl fun p₂ _ ↦ by push_cast; ring)
      _ = x * (∑ p ∈ Nat.primesCongrOne q x, 1 / (p : ℝ)) ^ 2 := by
          simp_rw [sq, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      _ ≤ x * (109 * (Q / (q.totient : ℝ))) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity)
            (Nat.sum_inv_primesCongrOne_le hq_prime.one_lt.le hx_e) 2) hx0
      _ = 109 ^ 2 * x * Q ^ 2 / ((q - 1 : ℕ) : ℝ) ^ 2 := by rw [Nat.totient_prime hq_prime]; ring
  calc ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∑ q ∈ P_hi, ((primeCongrMultiplicity q n - 1 : ℕ) : ℝ)
      = ∑ q ∈ P_hi, ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((primeCongrMultiplicity q n - 1 : ℕ) : ℝ) :=
        Finset.sum_comm
    _ ≤ ∑ q ∈ P_hi, 109 ^ 2 * x * Q ^ 2 / ((q - 1 : ℕ) : ℝ) ^ 2 := Finset.sum_le_sum h_swap_q
    _ = 109 ^ 2 * x * Q ^ 2 * ∑ q ∈ P_hi, 1 / ((q - 1 : ℕ) : ℝ) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ 109 ^ 2 * x * Q ^ 2 * (2 / Q) := mul_le_mul_of_nonneg_left
        (sum_primes_sub_one_inv_sq_le hQ4 fun q hq ↦
          ⟨Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hq).1,
            Nat.le_of_mem_primesLE (Finset.mem_filter.mp hq).1,
            (Finset.mem_filter.mp hq).2⟩) (by positivity)
    _ = 2 * 109 ^ 2 * x * Q := by field_simp [hQ_pos.ne']

private lemma sum_Icc_abs_omega_totient_sub_shiftedPrimeOmegaSum_le {x : ℝ}
    (hx_e : Real.exp (Real.exp 1) < x) (hQ4 : 4 ≤ Real.log (Real.log x)) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        |(cardDistinctFactors (Nat.totient n) : ℝ) - shiftedPrimeOmegaSum n| ≤
      2 * x + 109 * x * Real.log (Real.log x) * (1 + Real.log (Real.log (Real.log x))) +
        2 * 109 ^ 2 * x * Real.log (Real.log x) := by
  have hx0 : 0 ≤ x := (Real.exp_pos _).le.trans hx_e.le
  let Q : ℝ := Real.log (Real.log x)
  let P_lo := (Nat.primesLE ⌊x⌋₊).filter (fun q : ℕ ↦ (q : ℝ) ≤ Q)
  let P_hi := (Nat.primesLE ⌊x⌋₊).filter (fun q : ℕ ↦ Q < (q : ℝ))
  have hterm_le (n : ℕ) (hn : n ∈ Finset.Icc 1 ⌊x⌋₊) :
      |(cardDistinctFactors (Nat.totient n) : ℝ) - shiftedPrimeOmegaSum n| ≤
        ((n.primeFactors.filter (fun p ↦ p ^ 2 ∣ n)).card : ℝ) +
          ((∑ q ∈ P_lo, ((primeCongrMultiplicity q n - 1 : ℕ) : ℝ)) +
            (∑ q ∈ P_hi, ((primeCongrMultiplicity q n - 1 : ℕ) : ℝ))) := by
    have htri := abs_sub
      ((cardDistinctFactors (Nat.totient n) : ℝ) - ((shiftedPrimeUnion n).card : ℝ))
      (shiftedPrimeOmegaSum n - ((shiftedPrimeUnion n).card : ℝ))
    rw [sub_sub_sub_cancel_right] at htri
    have h1 := abs_omega_totient_sub_card_shiftedPrimeUnion_le (Finset.mem_Icc.mp hn).1
    have h2 : |shiftedPrimeOmegaSum n - ((shiftedPrimeUnion n).card : ℝ)| =
        ∑ q ∈ Nat.primesLE ⌊x⌋₊, ((primeCongrMultiplicity q n - 1 : ℕ) : ℝ) := by
      rw [shiftedPrimeOmegaSum_sub_card_eq (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2]
      exact abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    have hsplit :
        (∑ q ∈ Nat.primesLE ⌊x⌋₊, ((primeCongrMultiplicity q n - 1 : ℕ) : ℝ)) =
          (∑ q ∈ P_lo, ((primeCongrMultiplicity q n - 1 : ℕ) : ℝ)) +
            (∑ q ∈ P_hi, ((primeCongrMultiplicity q n - 1 : ℕ) : ℝ)) := by
      dsimp only [P_lo, P_hi]
      rw [← Finset.sum_filter_add_sum_filter_not (Nat.primesLE ⌊x⌋₊) (fun q : ℕ ↦ (q : ℝ) ≤ Q)]
      congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext q; simp only [Finset.mem_filter, not_le]
    linarith
  calc ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          |(cardDistinctFactors (Nat.totient n) : ℝ) - shiftedPrimeOmegaSum n|
      ≤ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((n.primeFactors.filter (fun p ↦ p ^ 2 ∣ n)).card : ℝ)) +
          ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∑ q ∈ P_lo, ((primeCongrMultiplicity q n - 1 : ℕ) : ℝ)) +
            (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∑ q ∈ P_hi, ((primeCongrMultiplicity q n - 1 : ℕ) : ℝ))) := by
        simpa only [Finset.sum_add_distrib] using Finset.sum_le_sum hterm_le
    _ ≤ 2 * x + (109 * x * Q * (1 + Real.log Q) + 2 * 109 ^ 2 * x * Q) :=
        add_le_add (sum_Icc_card_primeFactors_sq_dvd_le hx0)
          (add_le_add (sum_Icc_primeCongrMultiplicity_small_le hx_e hQ4)
            (sum_Icc_primeCongrMultiplicity_large_le hx_e hQ4))
    _ = 2 * x + 109 * x * Real.log (Real.log x) * (1 + Real.log (Real.log (Real.log x))) +
          2 * 109 ^ 2 * x * Real.log (Real.log x) := by dsimp only [Q]; ring

/-! ### Part 3: $L^1$ Large-Prime Tail Bound -/

private lemma exists_sum_Icc_abs_largePrimeTail_le :
    ∃ C > 0, ∀ x : ℝ, (16 ^ 4 : ℝ) ≤ x →
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, |largePrimeTail x n| ≤ C * x * Real.log (Real.log x) := by
  obtain ⟨C₂, hC₂, h_sq_div⟩ := exists_sum_primesLE_omega_sub_one_sub_log_log_sq_div_le
  let K : ℝ := Real.sqrt C₂ * Real.sqrt (Real.log 4 + 30) + 1
  refine ⟨K, by positivity, fun x hx ↦ ?_⟩
  have hx16 : (16 : ℝ) ≤ x := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hy16 : 16 ≤ erdosPomeranceCutoff x := sixteen_le_erdosPomeranceCutoff hx
  have hyx : erdosPomeranceCutoff x ≤ x := erdosPomeranceCutoff_le_self (by linarith)
  have hy0 : 0 ≤ erdosPomeranceCutoff x := by linarith
  let P_large : Finset ℕ :=
    (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ 3 ≤ p ∧ erdosPomeranceCutoff x < (p : ℝ))
  have htail_eq (n : ℕ) (hn : n ∈ Finset.Icc 1 ⌊x⌋₊) :
      largePrimeTail x n = ∑ p ∈ P_large, if p ∣ n then shiftedPrimeError p else 0 := by
    have hn1 := (Finset.mem_Icc.mp hn).1; have hnx := (Finset.mem_Icc.mp hn).2
    rw [largePrimeTail, ← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext p; simp only [Finset.mem_filter, P_large, oddPrimeFactors, Nat.mem_primeFactors,
      Nat.mem_primesLE, ne_eq]
    exact ⟨fun ⟨⟨⟨hp, hpn, _⟩, hp3⟩, hpy⟩ ↦
        ⟨⟨⟨le_trans (Nat.le_of_dvd hn1 hpn) hnx, hp⟩, hp3, hpy⟩, hpn⟩,
      fun ⟨⟨⟨_, hp⟩, hp3, hpy⟩, hpn⟩ ↦ ⟨⟨⟨hp, hpn, by omega⟩, hp3⟩, hpy⟩⟩
  have hllx_nn : 0 ≤ Real.log (Real.log x) :=
    (zero_lt_one.trans (one_lt_log_log_of_sixteen_le hx16)).le
  have hcs :
      (∑ p ∈ P_large, |shiftedPrimeError p| / (p : ℝ)) ≤
        Real.sqrt C₂ * Real.sqrt (Real.log 4 + 30) * Real.log (Real.log x) := by
    have hsum_sq :
        (∑ p ∈ P_large, (|shiftedPrimeError p| / Real.sqrt (p : ℝ)) * (1 / Real.sqrt (p : ℝ))) ^ 2 ≤
          (∑ p ∈ P_large, (shiftedPrimeError p) ^ 2 / (p : ℝ)) * (∑ p ∈ P_large, 1 / (p : ℝ)) := by
      calc _ ≤ (∑ p ∈ P_large, (|shiftedPrimeError p| / Real.sqrt (p : ℝ)) ^ 2) *
              (∑ p ∈ P_large, (1 / Real.sqrt (p : ℝ)) ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq P_large _ _
        _ = _ := by
            congr 1
            · refine Finset.sum_congr rfl fun p _ ↦ ?_
              rw [div_pow, sq_abs, Real.sq_sqrt (Nat.cast_nonneg p)]
            · refine Finset.sum_congr rfl fun p _ ↦ ?_
              rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
    have hfac1 : (∑ p ∈ P_large, (shiftedPrimeError p) ^ 2 / (p : ℝ)) ≤
        C₂ * (Real.log (Real.log x)) ^ 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.1⟩)
        fun _ _ _ ↦ by positivity).trans (h_sq_div x hx16)
    have hfac2 : (∑ p ∈ P_large, 1 / (p : ℝ)) ≤ Real.log 4 + 30 := by
      have hsub_y := Nat.primesLE_mono (Nat.floor_mono hyx)
      have hsub_diff :
          P_large ⊆ Nat.primesLE ⌊x⌋₊ \ Nat.primesLE ⌊erdosPomeranceCutoff x⌋₊ := fun p hp ↦ by
        have hpm := Finset.mem_filter.mp hp
        refine Finset.mem_sdiff.mpr ⟨hpm.1, fun hp_y ↦ ?_⟩
        linarith [(Nat.cast_le.mpr (Nat.le_of_mem_primesLE hp_y)).trans (Nat.floor_le hy0), hpm.2.2]
      have hM_x := (abs_le.mp
        (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le
          (by linarith : (2 : ℝ) ≤ x))).2
      have hM_y := (abs_le.mp
        (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le
          (by linarith : (2 : ℝ) ≤ erdosPomeranceCutoff x))).1
      have h15x : 15 / Real.log x ≤ 15 :=
        div_le_self (by norm_num) (one_lt_log_of_sixteen_le hx16).le
      have h15y : 15 / Real.log (erdosPomeranceCutoff x) ≤ 15 :=
        div_le_self (by norm_num) (one_lt_log_of_sixteen_le hy16).le
      have hll_diff := log_log_erdosPomeranceCutoff hx
      calc ∑ p ∈ P_large, 1 / (p : ℝ)
          ≤ ∑ p ∈ Nat.primesLE ⌊x⌋₊ \ Nat.primesLE ⌊erdosPomeranceCutoff x⌋₊, 1 / (p : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_diff fun _ _ _ ↦ by positivity
        _ = EulerProduct.mertensSecondSum x -
              EulerProduct.mertensSecondSum (erdosPomeranceCutoff x) := by
            rw [EulerProduct.mertensSecondSum_eq, EulerProduct.mertensSecondSum_eq,
              Finset.sum_sdiff_eq_sub hsub_y]
        _ ≤ Real.log 4 + 30 := by linarith
    have hprod_eq :
        (∑ p ∈ P_large, |shiftedPrimeError p| / (p : ℝ)) =
          ∑ p ∈ P_large, (|shiftedPrimeError p| / Real.sqrt (p : ℝ)) * (1 / Real.sqrt (p : ℝ)) :=
      Finset.sum_congr rfl fun p hp ↦ by
        have hp_pos : (0 : ℝ) < (p : ℝ) := by
          exact_mod_cast (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1).pos
        rw [div_mul_div_comm, mul_one, Real.mul_self_sqrt hp_pos.le]
    have hsq_le : (∑ p ∈ P_large, |shiftedPrimeError p| / (p : ℝ)) ^ 2 ≤
        (Real.sqrt C₂ * Real.sqrt (Real.log 4 + 30) * Real.log (Real.log x)) ^ 2 := by
      rw [hprod_eq]
      calc _ ≤ (C₂ * (Real.log (Real.log x)) ^ 2) * (Real.log 4 + 30) :=
              hsum_sq.trans (mul_le_mul hfac1 hfac2 (Finset.sum_nonneg fun _ _ ↦ by positivity)
                (by positivity))
        _ = (Real.sqrt C₂ * Real.sqrt (Real.log 4 + 30) * Real.log (Real.log x)) ^ 2 := by
            have hlog4_nn : 0 ≤ Real.log 4 + 30 := by
              have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4); linarith
            rw [mul_pow, mul_pow, Real.sq_sqrt hC₂.le, Real.sq_sqrt hlog4_nn]; ring
    exact (abs_le_of_sq_le_sq' hsq_le (by positivity)).2
  have hsum_tail := sum_Icc_ite_dvd_le hx0 P_large id
    (fun p hp ↦ (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1).one_lt.le)
    (fun p ↦ |shiftedPrimeError p|) (fun _ _ ↦ abs_nonneg _)
  calc ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, |largePrimeTail x n|
      ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∑ p ∈ P_large,
          if p ∣ n then |shiftedPrimeError p| else 0 := Finset.sum_le_sum fun n hn ↦ by
          rw [htail_eq n hn]
          exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
            (Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> simp)
    _ ≤ x * ∑ p ∈ P_large, |shiftedPrimeError p| / (p : ℝ) := hsum_tail
    _ ≤ x * (Real.sqrt C₂ * Real.sqrt (Real.log 4 + 30) * Real.log (Real.log x)) :=
        mul_le_mul_of_nonneg_left hcs hx0
    _ ≤ K * x * Real.log (Real.log x) := by
        have hK_le : Real.sqrt C₂ * Real.sqrt (Real.log 4 + 30) ≤ K := by dsimp only [K]; linarith
        nlinarith [mul_nonneg hx0 hllx_nn]

/-! ### Part 4: $L^2$ Small-Prime Bulk Bound -/

private lemma abs_card_filter_dvd_Icc_sub_div_le_one {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    |(((Finset.Icc 1 ⌊x⌋₊).filter (fun m ↦ d ∣ m)).card : ℝ) - x / (d : ℝ)| ≤ 1 := by
  have hcard_ge : ⌊x⌋₊ / d ≤ ((Finset.Icc 1 ⌊x⌋₊).filter (fun m ↦ d ∣ m)).card := by
    calc ⌊x⌋₊ / d = (Finset.Icc 1 (⌊x⌋₊ / d)).card := by simp
      _ ≤ ((Finset.Icc 1 ⌊x⌋₊).filter (fun m ↦ d ∣ m)).card := by
          refine Finset.card_le_card_of_injOn (fun k ↦ d * k) (fun k hk ↦ ?_)
            (fun _ _ _ _ heq ↦ mul_left_cancel₀ (by omega : d ≠ 0) heq)
          simp only [Finset.mem_coe, Finset.mem_Icc, Finset.mem_filter] at hk ⊢
          exact ⟨⟨by nlinarith, (Nat.mul_le_mul_left d hk.2).trans (Nat.mul_div_le ⌊x⌋₊ d)⟩,
            dvd_mul_right d k⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hdiv_lt : ⌊x⌋₊ < (⌊x⌋₊ / d + 1) * d := by
    have := Nat.mod_lt ⌊x⌋₊ (by omega : 0 < d); have := Nat.div_add_mod ⌊x⌋₊ d
    have : (⌊x⌋₊ / d + 1) * d = d * (⌊x⌋₊ / d) + d := by ring
    omega
  have hx_lt : x < ((⌊x⌋₊ / d + 1 : ℕ) : ℝ) * (d : ℝ) := by
    have h2 : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ ((⌊x⌋₊ / d + 1 : ℕ) : ℝ) * (d : ℝ) := by
      exact_mod_cast hdiv_lt
    push_cast at h2 ⊢; linarith [Nat.lt_floor_add_one x]
  have hlo : x / (d : ℝ) - 1 ≤ (((Finset.Icc 1 ⌊x⌋₊).filter (fun m ↦ d ∣ m)).card : ℝ) := by
    have hcard_r : ((⌊x⌋₊ / d : ℕ) : ℝ) ≤
        (((Finset.Icc 1 ⌊x⌋₊).filter (fun m ↦ d ∣ m)).card : ℝ) := by exact_mod_cast hcard_ge
    have hdiv_lt_r : x / (d : ℝ) < ((⌊x⌋₊ / d : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ hd_pos]; push_cast at hx_lt; linarith
    linarith
  have hhi := Nat.card_filter_dvd_Icc_le hd hx
  rw [abs_le]; exact ⟨by linarith, by linarith⟩

private lemma cardDistinctFactors_sub_one_le_two_log {p : ℕ} (hp3 : 3 ≤ p) {x : ℝ}
    (hpx : (p : ℝ) ≤ x) :
    (cardDistinctFactors (p - 1) : ℝ) ≤ 2 * Real.log x := by
  have hpow : 2 ^ cardDistinctFactors (p - 1) ≤ p - 1 := by
    rw [cardDistinctFactors_eq_card_primeFactors]
    have h2_le : 2 ^ (p - 1).primeFactors.card ≤ ∏ q ∈ (p - 1).primeFactors, q := by
      calc 2 ^ (p - 1).primeFactors.card = ∏ _q ∈ (p - 1).primeFactors, 2 := by simp
        _ ≤ ∏ q ∈ (p - 1).primeFactors, q :=
            Finset.prod_le_prod fun q hq ↦ (Nat.prime_of_mem_primeFactors hq).two_le
    exact h2_le.trans (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd (p - 1)))
  have hpow_r : (2 : ℝ) ^ cardDistinctFactors (p - 1) ≤ x := by
    have hp1 : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.sub_le p 1
    have h2r : ((2 ^ cardDistinctFactors (p - 1) : ℕ) : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by
      exact_mod_cast hpow
    push_cast at h2r; linarith
  have hlog := Real.log_le_log (by positivity) hpow_r
  rw [Real.log_pow] at hlog
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  nlinarith [Nat.cast_nonneg (α := ℝ) (cardDistinctFactors (p - 1))]

private lemma exists_sum_Icc_sq_smallPrimeBulk_le :
    ∃ C > 0, ∀ x : ℝ, (16 ^ 4 : ℝ) ≤ x →
      9 * x ^ ((1 : ℝ) / 2) * (Real.log x) ^ 2 ≤ x →
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (smallPrimeBulk x n) ^ 2 ≤ C * x * (Real.log (Real.log x)) ^ 2 := by
  obtain ⟨C₁, hC₁, h_abs_div⟩ := exists_abs_sum_primesLE_omega_sub_one_sub_log_log_div_le
  obtain ⟨C₂, hC₂, h_sq_div⟩ := exists_sum_primesLE_omega_sub_one_sub_log_log_sq_div_le
  refine ⟨C₂ + C₁ ^ 2 + 1, by positivity, fun x hx h9 ↦ ?_⟩
  have hx16 : (16 : ℝ) ≤ x := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hy16 : 16 ≤ erdosPomeranceCutoff x := sixteen_le_erdosPomeranceCutoff hx
  have hyx : erdosPomeranceCutoff x ≤ x := erdosPomeranceCutoff_le_self (by linarith)
  have hy0 : 0 ≤ erdosPomeranceCutoff x := by linarith
  let P_y : Finset ℕ := (Nat.primesLE ⌊erdosPomeranceCutoff x⌋₊).filter (3 ≤ ·)
  have hbulk_eq (n : ℕ) (hn : n ∈ Finset.Icc 1 ⌊x⌋₊) :
      smallPrimeBulk x n = ∑ p ∈ P_y, if p ∣ n then shiftedPrimeError p else 0 := by
    have hn1 := (Finset.mem_Icc.mp hn).1
    rw [smallPrimeBulk, ← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext p; simp only [Finset.mem_filter, P_y, oddPrimeFactors, Nat.mem_primeFactors,
      Nat.mem_primesLE, ne_eq]
    exact ⟨fun ⟨⟨⟨hp, hpn, _⟩, hp3⟩, hpy⟩ ↦ ⟨⟨⟨(Nat.le_floor_iff hy0).mpr hpy, hp⟩, hp3⟩, hpn⟩,
      fun ⟨⟨⟨hpy, hp⟩, hp3⟩, hpn⟩ ↦ ⟨⟨⟨hp, hpn, by omega⟩, hp3⟩, (Nat.le_floor_iff hy0).mp hpy⟩⟩
  have hsq_expand (n : ℕ) (hn : n ∈ Finset.Icc 1 ⌊x⌋₊) :
      (smallPrimeBulk x n) ^ 2 =
        (∑ p ∈ P_y, if p ∣ n then (shiftedPrimeError p) ^ 2 else 0) +
          ∑ p₁ ∈ P_y, ∑ p₂ ∈ P_y.erase p₁,
            if p₁ * p₂ ∣ n then shiftedPrimeError p₁ * shiftedPrimeError p₂ else 0 := by
    rw [hbulk_eq n hn, sq, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p₁ hp₁ ↦ ?_
    rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ hp₁]; congr 1
    · split_ifs <;> ring
    · refine Finset.sum_congr rfl fun p₂ hp₂ ↦ ?_
      have hcop : p₁.Coprime p₂ := (Nat.coprime_primes
        (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp₁).1)
        (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp (Finset.mem_erase.mp hp₂).2).1)).mpr
        (Finset.mem_erase.mp hp₂).1.symm
      by_cases h1d : p₁ ∣ n <;> by_cases h2d : p₂ ∣ n
      · simp [h1d, h2d, hcop.mul_dvd_of_dvd_of_dvd h1d h2d]
      · simp [h1d, h2d, show ¬ p₁ * p₂ ∣ n from fun h ↦ h2d (dvd_trans (dvd_mul_left p₂ p₁) h)]
      · simp [h1d, h2d, show ¬ p₁ * p₂ ∣ n from fun h ↦ h1d (dvd_trans (dvd_mul_right p₁ p₂) h)]
      · simp [h1d, h2d, show ¬ p₁ * p₂ ∣ n from fun h ↦ h1d (dvd_trans (dvd_mul_right p₁ p₂) h)]
  have hdiag :
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∑ p ∈ P_y, if p ∣ n then (shiftedPrimeError p) ^ 2 else 0) ≤
        C₂ * x * (Real.log (Real.log x)) ^ 2 := by
    have hP_sub : P_y ⊆ (Nat.primesLE ⌊x⌋₊).filter (3 ≤ ·) := fun p hp ↦ Finset.mem_filter.mpr
      ⟨Nat.primesLE_mono (Nat.floor_mono hyx) (Finset.mem_filter.mp hp).1,
        (Finset.mem_filter.mp hp).2⟩
    have hsum := sum_Icc_ite_dvd_le hx0 P_y id
      (fun p hp ↦ (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1).one_lt.le)
      (fun p ↦ (shiftedPrimeError p) ^ 2) (fun _ _ ↦ sq_nonneg _)
    calc _ ≤ x * ∑ p ∈ P_y, (shiftedPrimeError p) ^ 2 / (p : ℝ) := hsum
      _ ≤ x * (C₂ * (Real.log (Real.log x)) ^ 2) := mul_le_mul_of_nonneg_left
          ((Finset.sum_le_sum_of_subset_of_nonneg hP_sub fun _ _ _ ↦ by positivity).trans
            (h_sq_div x hx16)) hx0
      _ = C₂ * x * (Real.log (Real.log x)) ^ 2 := by ring
  have hoff_main :
      (∑ p₁ ∈ P_y, ∑ p₂ ∈ P_y.erase p₁,
          (shiftedPrimeError p₁ * shiftedPrimeError p₂) * (x / ((p₁ * p₂ : ℕ) : ℝ))) ≤
        C₁ ^ 2 * x * (Real.log (Real.log x)) ^ 2 := by
    have hsq_id :
        (∑ p₁ ∈ P_y, ∑ p₂ ∈ P_y.erase p₁,
            (shiftedPrimeError p₁ / (p₁ : ℝ)) * (shiftedPrimeError p₂ / (p₂ : ℝ))) ≤
          (∑ p ∈ P_y, shiftedPrimeError p / (p : ℝ)) ^ 2 := by
      have hexp : (∑ p ∈ P_y, shiftedPrimeError p / (p : ℝ)) ^ 2 =
          (∑ p ∈ P_y, (shiftedPrimeError p / (p : ℝ)) ^ 2) + ∑ p₁ ∈ P_y, ∑ p₂ ∈ P_y.erase p₁,
            (shiftedPrimeError p₁ / (p₁ : ℝ)) * (shiftedPrimeError p₂ / (p₂ : ℝ)) := by
        rw [sq, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p₁ hp₁ ↦ ?_
        rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ hp₁, sq]
      linarith [Finset.sum_nonneg (s := P_y) fun p _ ↦ sq_nonneg (shiftedPrimeError p / (p : ℝ))]
    have hll_le : Real.log (Real.log (erdosPomeranceCutoff x)) ≤ Real.log (Real.log x) :=
      Real.log_le_log (zero_lt_one.trans (one_lt_log_of_sixteen_le hy16))
        (Real.log_le_log (by linarith) hyx)
    have hsum_sq : (∑ p ∈ P_y, shiftedPrimeError p / (p : ℝ)) ^ 2 ≤
        C₁ ^ 2 * (Real.log (Real.log x)) ^ 2 := by
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) ((h_abs_div (erdosPomeranceCutoff x) hy16).trans
        (mul_le_mul_of_nonneg_left hll_le hC₁.le)) 2).trans_eq (by ring)
    calc ∑ p₁ ∈ P_y, ∑ p₂ ∈ P_y.erase p₁,
            (shiftedPrimeError p₁ * shiftedPrimeError p₂) * (x / ((p₁ * p₂ : ℕ) : ℝ))
        = x * ∑ p₁ ∈ P_y, ∑ p₂ ∈ P_y.erase p₁,
            (shiftedPrimeError p₁ / (p₁ : ℝ)) * (shiftedPrimeError p₂ / (p₂ : ℝ)) := by
          simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p₁ _ ↦
            Finset.sum_congr rfl fun p₂ _ ↦ by push_cast; ring
      _ ≤ x * (C₁ ^ 2 * (Real.log (Real.log x)) ^ 2) :=
          mul_le_mul_of_nonneg_left (hsq_id.trans hsum_sq) hx0
      _ = C₁ ^ 2 * x * (Real.log (Real.log x)) ^ 2 := by ring
  have herr_bound :
      (∑ p₁ ∈ P_y, ∑ p₂ ∈ P_y.erase p₁, |shiftedPrimeError p₁| * |shiftedPrimeError p₂|) ≤
        x * (Real.log (Real.log x)) ^ 2 := by
    have hterm_abs {p : ℕ} (hp : p ∈ P_y) : |shiftedPrimeError p| ≤ 3 * Real.log x := by
      have hpm := Finset.mem_filter.mp hp
      have hpx : (p : ℝ) ≤ x :=
        ((Nat.cast_le.mpr (Nat.le_of_mem_primesLE hpm.1)).trans (Nat.floor_le hy0)).trans hyx
      have hlogp_gt1 : 1 < Real.log (p : ℝ) := by
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpm.2
        have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
        rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le he hp3)
      have hllp_le : Real.log (Real.log (p : ℝ)) ≤ Real.log x :=
        ((Real.log_le_sub_one_of_pos (zero_lt_one.trans hlogp_gt1)).trans (by linarith)).trans
          (Real.log_le_log (by exact_mod_cast (Nat.prime_of_mem_primesLE hpm.1).pos) hpx)
      calc |shiftedPrimeError p|
          ≤ |(cardDistinctFactors (p - 1) : ℝ)| + |Real.log (Real.log (p : ℝ))| := abs_sub _ _
        _ = (cardDistinctFactors (p - 1) : ℝ) + Real.log (Real.log (p : ℝ)) := by
            rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Real.log_nonneg hlogp_gt1.le)]
        _ ≤ 2 * Real.log x + Real.log x :=
            add_le_add (cardDistinctFactors_sub_one_le_two_log hpm.2 hpx) hllp_le
        _ = 3 * Real.log x := by ring
    have hcard_Py : (P_y.card : ℝ) ≤ x ^ ((1 : ℝ) / 4) := by
      have hsub : P_y ⊆ Finset.Icc 1 ⌊erdosPomeranceCutoff x⌋₊ := fun p hp ↦ Finset.mem_Icc.mpr
        ⟨(Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1).one_lt.le,
          Nat.le_of_mem_primesLE (Finset.mem_filter.mp hp).1⟩
      have h1 : (P_y.card : ℝ) ≤ (⌊erdosPomeranceCutoff x⌋₊ : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
      exact h1.trans (Nat.floor_le hy0)
    have hsum_abs : (∑ p ∈ P_y, |shiftedPrimeError p|) ≤ x ^ ((1 : ℝ) / 4) * (3 * Real.log x) :=
      (Finset.sum_le_sum fun p hp ↦ hterm_abs hp).trans (by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard_Py (by linarith [one_lt_log_of_sixteen_le hx16]))
    have hllx_gt1 := one_lt_log_log_of_sixteen_le hx16
    calc ∑ p₁ ∈ P_y, ∑ p₂ ∈ P_y.erase p₁, |shiftedPrimeError p₁| * |shiftedPrimeError p₂|
        ≤ ∑ p₁ ∈ P_y, ∑ p₂ ∈ P_y, |shiftedPrimeError p₁| * |shiftedPrimeError p₂| :=
          Finset.sum_le_sum fun p₁ _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.erase_subset p₁ P_y) fun _ _ _ ↦ by positivity
      _ = (∑ p ∈ P_y, |shiftedPrimeError p|) ^ 2 := by
          rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ (x ^ ((1 : ℝ) / 4) * (3 * Real.log x)) ^ 2 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hsum_abs 2
      _ = 9 * x ^ ((1 : ℝ) / 2) * (Real.log x) ^ 2 := by
          rw [mul_pow, ← Real.rpow_natCast (x ^ ((1 : ℝ) / 4)) 2, ← Real.rpow_mul hx0]
          norm_num; ring
      _ ≤ x * (Real.log (Real.log x)) ^ 2 := h9.trans (le_mul_of_one_le_right hx0 (by nlinarith))
  have hoff_split :
      (∑ p₁ ∈ P_y, ∑ p₂ ∈ P_y.erase p₁, (shiftedPrimeError p₁ * shiftedPrimeError p₂) *
          (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ p₁ * p₂ ∣ n)).card : ℝ)) ≤
        (∑ p₁ ∈ P_y, ∑ p₂ ∈ P_y.erase p₁,
          (shiftedPrimeError p₁ * shiftedPrimeError p₂) * (x / ((p₁ * p₂ : ℕ) : ℝ))) +
        (∑ p₁ ∈ P_y, ∑ p₂ ∈ P_y.erase p₁, |shiftedPrimeError p₁| * |shiftedPrimeError p₂|) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p₁ hp₁ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p₂ hp₂ ↦ ?_
    have hN := abs_card_filter_dvd_Icc_sub_div_le_one (Nat.mul_pos
      (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp₁).1).one_lt.le
      (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp
        (Finset.mem_erase.mp hp₂).2).1).one_lt.le) hx0
    set N : ℝ := (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ p₁ * p₂ ∣ n)).card : ℝ)
    set M : ℝ := x / ((p₁ * p₂ : ℕ) : ℝ)
    have hbd : (shiftedPrimeError p₁ * shiftedPrimeError p₂) * (N - M) ≤
        |shiftedPrimeError p₁| * |shiftedPrimeError p₂| := (le_abs_self _).trans (by
      rw [abs_mul, abs_mul]
      exact (mul_le_mul_of_nonneg_left hN (by positivity)).trans_eq (mul_one _))
    linarith
  calc ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (smallPrimeBulk x n) ^ 2
      = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((∑ p ∈ P_y, if p ∣ n then (shiftedPrimeError p) ^ 2 else 0) +
          ∑ p₁ ∈ P_y, ∑ p₂ ∈ P_y.erase p₁,
            if p₁ * p₂ ∣ n then shiftedPrimeError p₁ * shiftedPrimeError p₂ else 0) :=
        Finset.sum_congr rfl hsq_expand
    _ = (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∑ p ∈ P_y, if p ∣ n then (shiftedPrimeError p) ^ 2 else 0) +
          ∑ p₁ ∈ P_y, ∑ p₂ ∈ P_y.erase p₁, (shiftedPrimeError p₁ * shiftedPrimeError p₂) *
            (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ p₁ * p₂ ∣ n)).card : ℝ) := by
        rw [Finset.sum_add_distrib]; congr 1
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ C₂ * x * (Real.log (Real.log x)) ^ 2 +
          (C₁ ^ 2 * x * (Real.log (Real.log x)) ^ 2 + x * (Real.log (Real.log x)) ^ 2) :=
        add_le_add hdiag (hoff_split.trans (add_le_add hoff_main herr_bound))
    _ = (C₂ + C₁ ^ 2 + 1) * x * (Real.log (Real.log x)) ^ 2 := by ring

/-! ### Part 5: Main Theorem — Erdős–Pomerance Gaussian Law for $\omega(\varphi(n))$ -/

private lemma tendsto_erdosPomerance_approx {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦
        ε * ((1 / Real.sqrt 3) * (Real.log (Real.log x)) ^ ((3 : ℝ) / 2)) <
          |(cardDistinctFactors (Nat.totient n) : ℝ) - logLogPrimeSum n|)).card : ℝ) / x)
      atTop (𝓝 0) := by
  let L₂ : ℝ → ℝ := fun x ↦ Real.log (Real.log x)
  let B : ℝ → ℝ := fun x ↦ (1 / Real.sqrt 3) * (L₂ x) ^ ((3 : ℝ) / 2)
  obtain ⟨C_tail, _, h_tail⟩ := exists_sum_Icc_abs_largePrimeTail_le
  obtain ⟨C_bulk, _, h_bulk⟩ := exists_sum_Icc_sq_smallPrimeBulk_le
  let δ : ℝ := ε / 3; have hδ : 0 < δ := by positivity
  let c₀ : ℝ := Real.sqrt 3 / δ
  let rhs : ℝ → ℝ := fun x ↦ c₀ * (2 / (L₂ x * Real.sqrt (L₂ x)) +
    109 * ((1 + Real.log (L₂ x)) / Real.sqrt (L₂ x)) +
    (2 * 109 ^ 2 + C_tail) / Real.sqrt (L₂ x)) + 3 * C_bulk / (δ ^ 2 * L₂ x)
  have h_inv_sqrt : Tendsto (fun x : ℝ ↦ 1 / Real.sqrt (L₂ x)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_log2_atTop)
  have h_inv_L2 : Tendsto (fun x : ℝ ↦ 1 / L₂ x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log2_atTop
  have h_rhs_lim : Tendsto rhs atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ 2 / (L₂ x * Real.sqrt (L₂ x))) atTop (𝓝 0) := by
      have h := (h_inv_L2.mul h_inv_sqrt).const_mul (2 : ℝ)
      simp only [mul_zero] at h; exact h.congr fun _ ↦ by ring
    have h2 : Tendsto (fun x : ℝ ↦ 109 * ((1 + Real.log (L₂ x)) / Real.sqrt (L₂ x)))
        atTop (𝓝 0) := by
      have h := (h_inv_sqrt.add tendsto_log3_div_sqrt_log2).const_mul (109 : ℝ)
      simp only [add_zero, mul_zero] at h; exact h.congr fun _ ↦ by dsimp only [L₂]; ring
    have h3 : Tendsto (fun x : ℝ ↦ (2 * 109 ^ 2 + C_tail) / Real.sqrt (L₂ x)) atTop (𝓝 0) := by
      have h := h_inv_sqrt.const_mul (2 * 109 ^ 2 + C_tail)
      simp only [mul_zero] at h; exact h.congr fun _ ↦ by ring
    have h4 : Tendsto (fun x : ℝ ↦ 3 * C_bulk / (δ ^ 2 * L₂ x)) atTop (𝓝 0) := by
      have h := h_inv_L2.const_mul (3 * C_bulk / δ ^ 2)
      simp only [mul_zero] at h; exact h.congr fun _ ↦ by ring
    simpa [rhs] using ((h1.add h2).add h3).const_mul c₀ |>.add h4
  refine squeeze_zero' ?_ ?_ h_rhs_lim
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx0
    exact div_nonneg (Nat.cast_nonneg _) hx0.le
  · filter_upwards [eventually_ge_atTop (16 ^ 4 : ℝ),
      eventually_gt_atTop (Real.exp (Real.exp 1)),
      tendsto_log2_atTop.eventually (eventually_ge_atTop (4 : ℝ)),
      tendsto_log_sq_div_sqrt.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 9))]
      with x hx16 hx_e hQ4 hlog_rat
    have hx0 : 0 < x := by linarith
    have hL2_pos : 0 < L₂ x := by dsimp only [L₂]; linarith
    have hBx : 0 < B x := by dsimp only [B, L₂]; positivity
    have hBrw : B x = (1 / Real.sqrt 3) * (L₂ x * Real.sqrt (L₂ x)) := by
      dsimp only [B]
      congr 1
      rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hL2_pos,
        Real.rpow_one]
    have hBx_sq : (B x) ^ 2 = (1 / 3 : ℝ) * (L₂ x) ^ 3 := by
      dsimp only [B, L₂]
      rw [mul_pow, one_div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
        ← Real.rpow_natCast ((Real.log (Real.log x)) ^ ((3 : ℝ) / 2)), ← Real.rpow_mul hL2_pos.le,
        show ((3 : ℝ) / 2) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h9 : 9 * x ^ ((1 : ℝ) / 2) * (Real.log x) ^ 2 ≤ x := by
      have hx_half_pos : 0 < x ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hx0 _
      have h2 : 9 * (Real.log x) ^ 2 ≤ x ^ ((1 : ℝ) / 2) := by
        rw [div_le_iff₀ hx_half_pos] at hlog_rat; linarith
      have h4 : x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 2) = x := by rw [← Real.rpow_add hx0]; norm_num
      nlinarith [hx_half_pos.le]
    have hlogL_eq (n : ℕ) :
        shiftedPrimeOmegaSum n - logLogPrimeSum n = largePrimeTail x n + smallPrimeBulk x n := by
      rw [shiftedPrimeOmegaSum, logLogPrimeSum_def, stronglyAdditive_def,
        ← Finset.sum_filter (p := (3 ≤ ·)), ← oddPrimeFactors, ← Finset.sum_sub_distrib]
      have hcongr : (∑ p ∈ oddPrimeFactors n, ((cardDistinctFactors (p - 1) : ℝ) -
          Real.log (Real.log (p : ℝ)))) = ∑ p ∈ oddPrimeFactors n, shiftedPrimeError p := rfl
      rw [hcongr, ← Finset.sum_filter_add_sum_filter_not (oddPrimeFactors n)
        (fun p : ℕ ↦ (p : ℝ) ≤ erdosPomeranceCutoff x), add_comm, smallPrimeBulk, largePrimeTail]
      congr 2; ext p; simp only [Finset.mem_filter, not_le]
    let S₁ := (Finset.Icc 1 ⌊x⌋₊).filter
      (fun n ↦ δ * B x < |(cardDistinctFactors (Nat.totient n) : ℝ) - shiftedPrimeOmegaSum n|)
    let S₂ := (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ δ * B x < |largePrimeTail x n|)
    let S₃ := (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ δ * B x < |smallPrimeBulk x n|)
    have hsub_union :
        (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦
          ε * B x < |(cardDistinctFactors (Nat.totient n) : ℝ) - logLogPrimeSum n|) ⊆
        (S₁ ∪ S₂) ∪ S₃ := by
      intro n hn; simp only [Finset.mem_union, Finset.mem_filter, S₁, S₂, S₃] at hn ⊢
      by_contra hnot; simp only [not_or, not_and, not_lt] at hnot
      have htri : |(cardDistinctFactors (Nat.totient n) : ℝ) - logLogPrimeSum n| ≤
          |(cardDistinctFactors (Nat.totient n) : ℝ) - shiftedPrimeOmegaSum n| +
            |largePrimeTail x n| + |smallPrimeBulk x n| := by
        rw [show (cardDistinctFactors (Nat.totient n) : ℝ) - logLogPrimeSum n =
            ((cardDistinctFactors (Nat.totient n) : ℝ) - shiftedPrimeOmegaSum n) +
              (largePrimeTail x n + smallPrimeBulk x n) by linarith [hlogL_eq n]]
        exact (abs_add_le _ _).trans ((add_le_add le_rfl (abs_add_le _ _)).trans_eq
          (add_assoc _ _ _).symm)
      have hε_eq : ε * B x = δ * B x + δ * B x + δ * B x := by dsimp only [δ]; ring
      linarith [hnot.1.1 hn.1, hnot.1.2 hn.1, hnot.2 hn.1]
    have hcard_le :
        (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦
          ε * B x < |(cardDistinctFactors (Nat.totient n) : ℝ) - logLogPrimeSum n|)).card : ℝ) ≤
          (S₁.card : ℝ) + (S₂.card : ℝ) + (S₃.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub_union).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have hS₁_le : (S₁.card : ℝ) * (δ * B x) ≤
        2 * x + 109 * x * L₂ x * (1 + Real.log (L₂ x)) + 2 * 109 ^ 2 * x * L₂ x :=
      calc (S₁.card : ℝ) * (δ * B x) = ∑ _n ∈ S₁, δ * B x := by simp
        _ ≤ ∑ n ∈ S₁, |(cardDistinctFactors (Nat.totient n) : ℝ) - shiftedPrimeOmegaSum n| :=
            Finset.sum_le_sum fun n hn ↦ (Finset.mem_filter.mp hn).2.le
        _ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
              |(cardDistinctFactors (Nat.totient n) : ℝ) - shiftedPrimeOmegaSum n| :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ ↦ abs_nonneg _
        _ ≤ _ := sum_Icc_abs_omega_totient_sub_shiftedPrimeOmegaSum_le hx_e hQ4
    have hS₂_le : (S₂.card : ℝ) * (δ * B x) ≤ C_tail * x * L₂ x :=
      calc (S₂.card : ℝ) * (δ * B x) = ∑ _n ∈ S₂, δ * B x := by simp
        _ ≤ ∑ n ∈ S₂, |largePrimeTail x n| :=
            Finset.sum_le_sum fun n hn ↦ (Finset.mem_filter.mp hn).2.le
        _ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, |largePrimeTail x n| :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ ↦ abs_nonneg _
        _ ≤ C_tail * x * L₂ x := h_tail x hx16
    have hS₃_le : (S₃.card : ℝ) * (δ * B x) ^ 2 ≤ C_bulk * x * (L₂ x) ^ 2 :=
      calc (S₃.card : ℝ) * (δ * B x) ^ 2 = ∑ _n ∈ S₃, (δ * B x) ^ 2 := by simp
        _ ≤ ∑ n ∈ S₃, (smallPrimeBulk x n) ^ 2 := Finset.sum_le_sum fun n hn ↦ by
            rw [← sq_abs (smallPrimeBulk x n)]
            exact pow_le_pow_left₀ (by positivity) (Finset.mem_filter.mp hn).2.le 2
        _ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (smallPrimeBulk x n) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ ↦ sq_nonneg _
        _ ≤ C_bulk * x * (L₂ x) ^ 2 := h_bulk x hx16 h9
    have hS₁₂_div : ((S₁.card : ℝ) + (S₂.card : ℝ)) / x ≤
        c₀ * (2 / (L₂ x * Real.sqrt (L₂ x)) +
          109 * ((1 + Real.log (L₂ x)) / Real.sqrt (L₂ x)) +
          (2 * 109 ^ 2 + C_tail) / Real.sqrt (L₂ x)) := by
      have hden : 0 < x * (δ * B x) := by positivity
      have hdiv : ((S₁.card : ℝ) + (S₂.card : ℝ)) / x ≤
          (2 * x + 109 * x * L₂ x * (1 + Real.log (L₂ x)) +
            (2 * 109 ^ 2 + C_tail) * x * L₂ x) / (x * (δ * B x)) := by
        rw [div_le_div_iff₀ hx0 hden]; nlinarith
      refine hdiv.trans_eq ?_; rw [hBrw]
      have hne_sL : Real.sqrt (L₂ x) ≠ 0 := (Real.sqrt_pos.mpr hL2_pos).ne'
      have hne_s3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      dsimp only [c₀]; field_simp [hx0.ne', hL2_pos.ne', hne_sL, hne_s3, hδ.ne']
    have hS₃_div : (S₃.card : ℝ) / x ≤ 3 * C_bulk / (δ ^ 2 * L₂ x) := by
      have hden : 0 < x * (δ * B x) ^ 2 := by positivity
      have hdiv : (S₃.card : ℝ) / x ≤ (C_bulk * x * (L₂ x) ^ 2) / (x * (δ * B x) ^ 2) := by
        rw [div_le_div_iff₀ hx0 hden]; nlinarith
      refine hdiv.trans_eq ?_; rw [mul_pow, hBx_sq]; field_simp [hx0.ne', hL2_pos.ne', hδ.ne']
    calc (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦
            ε * B x < |(cardDistinctFactors (Nat.totient n) : ℝ) -
              logLogPrimeSum n|)).card : ℝ) / x
        ≤ ((S₁.card : ℝ) + (S₂.card : ℝ)) / x + (S₃.card : ℝ) / x := by
          rw [← add_div]; exact div_le_div_of_nonneg_right hcard_le hx0.le
      _ ≤ rhs x := add_le_add hS₁₂_div hS₃_div

/-- **Erdős–Pomerance central limit theorem for $\omega(\varphi(n))$**: for every real threshold
`a`, the proportion of integers `1 ≤ n ≤ ⌊x⌋₊` satisfying
`ω(φ(n)) - (1 / 2) (log log x)^2 ≤ (a / √3) (log log x)^(3 / 2)` converges as `x → ∞` to the
standard normal cumulative distribution function `Φ(a) = cdf (gaussianReal 0 1) a`. -/
theorem tendsto_erdosPomerance_totient (a : ℝ) :
    Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦
        (ArithmeticFunction.cardDistinctFactors (Nat.totient n) : ℝ) -
            (1 / 2 : ℝ) * (Real.log (Real.log x)) ^ 2 ≤
          (a / Real.sqrt 3) * (Real.log (Real.log x)) ^ ((3 : ℝ) / 2))).card : ℝ) / x)
      atTop (𝓝 (cdf (gaussianReal 0 1) a)) := by
  let L₂ : ℝ → ℝ := fun x ↦ Real.log (Real.log x)
  let A : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * (L₂ x) ^ 2
  let B : ℝ → ℝ := fun x ↦ (1 / Real.sqrt 3) * (L₂ x) ^ ((3 : ℝ) / 2)
  have hB_pos : ∀ᶠ x : ℝ in atTop, 0 < B x := by
    filter_upwards [tendsto_log2_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with x hx
    dsimp only [B, L₂]; positivity
  have hF : ∀ b : ℝ, Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ logLogPrimeSum n - A x ≤ b * B x)).card : ℝ) / x)
      atTop (𝓝 (cdf (gaussianReal 0 1) b)) := fun b ↦ by
    refine (tendsto_erdosKac_logLogPrimeSum b).congr fun x ↦ ?_
    dsimp only [A, B, L₂]
    have hmul : b * ((1 / Real.sqrt 3) * (Real.log (Real.log x)) ^ ((3 : ℝ) / 2)) =
        (b / Real.sqrt 3) * (Real.log (Real.log x)) ^ ((3 : ℝ) / 2) := by ring
    simp_rw [hmul]
  have hres := tendsto_card_Icc_le_of_tendsto_approx hB_pos hF
    (fun _ hε ↦ tendsto_erdosPomerance_approx hε) a
  refine hres.congr fun x ↦ ?_
  dsimp only [A, B, L₂]
  have hmul : a * ((1 / Real.sqrt 3) * (Real.log (Real.log x)) ^ ((3 : ℝ) / 2)) =
      (a / Real.sqrt 3) * (Real.log (Real.log x)) ^ ((3 : ℝ) / 2) := by ring
  simp_rw [hmul]

end ErdosPomerance

end ArithmeticFunction
