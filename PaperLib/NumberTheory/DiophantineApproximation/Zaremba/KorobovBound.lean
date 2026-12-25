module

public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.DiophantineApproximation.Zaremba.Basic
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorization.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Prime.Infinite

/-!
# Korobov Bounds and the Moshchevitin–Murphy–Shkredov Theorem on Zaremba's Conjecture

Formalizes real-valued partial-quotient bounds (`PaperLib.Zaremba.HasBoundedZarembaNumerator`),
establishes elementary logarithm-ratio positivity and finite-threshold absorption guards for
Korobov's `O(log q / log log q)` scale (`q ≥ 3`), proves unconditional base cases (under standard
Lean axioms via Niederreiter's prime-power theorems and conditional global Zaremba) together with
sharp counterexamples at `q ≤ 2` and `a = 1`, and proves the fixed-prime eventual bound by folding.
Only the large-prime-factor and squarefree regimes of Moshchevitin–Murphy–Shkredov (IMRN 2026)
are registered as a `megatheorem`. Combining them with the folding proof recovers the original
three-regime bound `PaperLib.Zaremba.moshchevitin_murphy_shkredov_korobov_bound` and its
uniform squarefree, prime-power, large-prime-factor, and odd-prime consequences as
`@[megatheorem_corollary]` theorems.

## Main definitions

- `PaperLib.Zaremba.HasBoundedZarembaNumerator`: existence of a coprime numerator `1 ≤ a < q`
  whose regular continued-fraction partial quotients are bounded above by `B : ℝ`, with interface
  lemmas `PaperLib.Zaremba.hasBoundedZarembaNumerator_def`,
  `PaperLib.Zaremba.hasBoundedZarembaNumerator_iff_nat`,
  `PaperLib.Zaremba.zarembaConjectureAt_iff_hasBoundedZarembaNumerator`,
  `PaperLib.Zaremba.HasBoundedZarembaNumerator.mono`,
  `PaperLib.Zaremba.hasBoundedZarembaNumerator_self`,
  `PaperLib.Zaremba.not_hasBoundedZarembaNumerator_zero`,
  `PaperLib.Zaremba.not_hasBoundedZarembaNumerator_one`,
  `PaperLib.Zaremba.not_hasBoundedZarembaNumerator_of_le_one`, and
  `PaperLib.Zaremba.not_hasBoundedZarembaNumerator_of_lt_two`.

## Main results

- **Korobov logarithm guards (`PaperLib.Zaremba`, standard Lean axioms)**:
  `PaperLib.Zaremba.one_lt_log_natCast_of_three_le`,
  `PaperLib.Zaremba.log_log_natCast_pos_of_three_le`,
  `PaperLib.Zaremba.one_lt_log_div_log_log_of_three_le`,
  `PaperLib.Zaremba.exists_pos_korobov_bound_of_eventually`.
- **Base cases and hypothesis-sharpness counterexamples (`PaperLib.Zaremba`, standard Lean
  axioms)**:
  `PaperLib.Zaremba.hasBoundedZarembaNumerator_prime_pow_of_mem_two_three_five`,
  `PaperLib.Zaremba.exists_korobov_bound_of_zarembaConjecture`,
  `PaperLib.Zaremba.log_div_log_log_two_neg`,
  `PaperLib.Zaremba.not_exists_pos_korobov_bound_two`,
  `PaperLib.Zaremba.exists_prime_not_maxPartialQuotient_one_div_le_korobov`.
- **Fixed-prime eventual bound by folding (standard Lean axioms)**:
  `PaperLib.Zaremba.moshchevitin_murphy_shkredov_prime_pow`.
- **Canonical `megatheorem`** (large-prime-factor and squarefree regimes):
  `PaperLib.Zaremba.moshchevitin_murphy_shkredov_rough_squarefree`.
- **`@[megatheorem_corollary]` consequences**:
  `PaperLib.Zaremba.moshchevitin_murphy_shkredov_large_primeFactors`,
  `PaperLib.Zaremba.moshchevitin_murphy_shkredov_squarefree_eventually`,
  `PaperLib.Zaremba.moshchevitin_murphy_shkredov_squarefree`,
  `PaperLib.Zaremba.moshchevitin_murphy_shkredov_prime_pow_uniform`,
  `PaperLib.Zaremba.moshchevitin_murphy_shkredov_prime`.

## References

- N. Moshchevitin, B. Murphy, and I. Shkredov, *"On Korobov Bound Concerning Zaremba's
  Conjecture"*, *International Mathematics Research Notices (IMRN)*, Vol. 2026, Issue 6 (2026),
  rnag048, DOI `10.1093/imrn/rnag048`.
- H. Niederreiter, *"Dyadic fractions with small partial quotients"*, *Monatshefte für
  Mathematik* 101 (1986), 309–315, DOI `10.1007/bf01559394`.
- Nikita Shulga, *Radical bound for Zaremba's conjecture*, arXiv:2310.09801 (2023) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Zaremba

/-! ### 1. Bounded-Numerator Interface and Korobov Logarithm Guards (under standard Lean axioms)-/

section InterfaceAndLogGuards

/-- Existence of a coprime numerator `1 ≤ a < q` whose regular continued-fraction partial
quotients are bounded above by `B : ℝ`. -/
@[expose] def HasBoundedZarembaNumerator (q : ℕ) (B : ℝ) : Prop :=
  ∃ a : ℕ, 1 ≤ a ∧ a < q ∧ a.Coprime q ∧ (Rat.maxPartialQuotient ((a : ℚ) / q) : ℝ) ≤ B

/-- Defining characterization of `PaperLib.Zaremba.HasBoundedZarembaNumerator`. -/
theorem hasBoundedZarembaNumerator_def (q : ℕ) (B : ℝ) :
    HasBoundedZarembaNumerator q B ↔
      ∃ a : ℕ, 1 ≤ a ∧ a < q ∧ a.Coprime q ∧ (Rat.maxPartialQuotient ((a : ℚ) / q) : ℝ) ≤ B :=
  Iff.rfl

/-- Natural-number cast specialization of `HasBoundedZarembaNumerator`. -/
@[grind =]
theorem hasBoundedZarembaNumerator_iff_nat {q M : ℕ} :
    HasBoundedZarembaNumerator q (M : ℝ) ↔
      ∃ a : ℕ, 1 ≤ a ∧ a < q ∧ a.Coprime q ∧ Rat.maxPartialQuotient ((a : ℚ) / q) ≤ M := by
  simp [HasBoundedZarembaNumerator]

/-- Equivalence between `Nat.ZarembaConjectureAt k` and `HasBoundedZarembaNumerator q k` across
all `q ≥ 2`. -/
theorem zarembaConjectureAt_iff_hasBoundedZarembaNumerator {k : ℕ} :
    Nat.ZarembaConjectureAt k ↔ ∀ q : ℕ, 2 ≤ q → HasBoundedZarembaNumerator q (k : ℝ) := by
  simp [Nat.zarembaConjectureAt_def, hasBoundedZarembaNumerator_iff_nat]

/-- Monotonicity of `HasBoundedZarembaNumerator` in the upper bound `B`. -/
theorem HasBoundedZarembaNumerator.mono {q : ℕ} {B₁ B₂ : ℝ}
    (h : HasBoundedZarembaNumerator q B₁) (hB : B₁ ≤ B₂) :
    HasBoundedZarembaNumerator q B₂ :=
  let ⟨a, ha1, haq, hcop, hle⟩ := h
  ⟨a, ha1, haq, hcop, hle.trans hB⟩

/-- Trivial upper bound at `a = 1`: every `q ≥ 2` satisfies `HasBoundedZarembaNumerator q q`. -/
theorem hasBoundedZarembaNumerator_self {q : ℕ} (hq : 2 ≤ q) :
    HasBoundedZarembaNumerator q (q : ℝ) :=
  ⟨1, le_rfl, by omega, Nat.coprime_one_left q,
    by rw [Nat.cast_one, Rat.maxPartialQuotient_one_div hq]⟩

/-- No numerator `1 ≤ a < 0` exists at `q = 0`. -/
@[simp]
theorem not_hasBoundedZarembaNumerator_zero (B : ℝ) : ¬ HasBoundedZarembaNumerator 0 B := by
  rintro ⟨a, _, ha0, _, _⟩; omega

/-- No numerator `1 ≤ a < 1` exists at `q = 1`. -/
@[simp]
theorem not_hasBoundedZarembaNumerator_one (B : ℝ) : ¬ HasBoundedZarembaNumerator 1 B := by
  rintro ⟨a, ha1, haq, _, _⟩; omega

/-- For `q ≤ 1`, `HasBoundedZarembaNumerator q B` fails for every real `B`. -/
theorem not_hasBoundedZarembaNumerator_of_le_one {q : ℕ} (hq : q ≤ 1) (B : ℝ) :
    ¬ HasBoundedZarembaNumerator q B := by
  rintro ⟨a, ha1, haq, _, _⟩; omega

/-- Universal lower bound `2`: for `B < 2`, `HasBoundedZarembaNumerator q B` fails for every `q`. -/
theorem not_hasBoundedZarembaNumerator_of_lt_two {q : ℕ} {B : ℝ} (hB : B < 2) :
    ¬ HasBoundedZarembaNumerator q B := by
  rintro ⟨a, ha1, haq, _, hle⟩
  have h2 : (2 : ℝ) ≤ (Rat.maxPartialQuotient ((a : ℚ) / q) : ℝ) :=
    by exact_mod_cast Rat.two_le_maxPartialQuotient_div ha1 haq
  linarith

/-- For every integer `q ≥ 3`, `1 < Real.log q` (since `e < 3 ≤ q`). -/
theorem one_lt_log_natCast_of_three_le {q : ℕ} (hq : 3 ≤ q) : 1 < Real.log (q : ℝ) := by
  have h3 : (1 : ℝ) < Real.log 3 := by linarith [Real.log_three_gt_d9]
  exact h3.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hq))

/-- For every integer `q ≥ 3`, `0 < Real.log (Real.log q)` (preventing zero-division junk values in
`log q / log log q`). -/
theorem log_log_natCast_pos_of_three_le {q : ℕ} (hq : 3 ≤ q) :
    0 < Real.log (Real.log (q : ℝ)) :=
  Real.log_pos (one_lt_log_natCast_of_three_le hq)

/-- For every integer `q ≥ 3`, `1 < Real.log q / Real.log (Real.log q)`. -/
theorem one_lt_log_div_log_log_of_three_le {q : ℕ} (hq : 3 ≤ q) :
    1 < Real.log (q : ℝ) / Real.log (Real.log (q : ℝ)) := by
  have hlog1 : 1 < Real.log (q : ℝ) := one_lt_log_natCast_of_three_le hq
  have hll_pos : 0 < Real.log (Real.log (q : ℝ)) := Real.log_pos hlog1
  have hlt : Real.log (Real.log (q : ℝ)) < Real.log (q : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log (q : ℝ))]
  exact (one_lt_div hll_pos).mpr hlt

/-- **Finite-Threshold Absorption Lemma (under standard Lean axioms)**: any eventual Korobov bound
on `q ≥ Q₀` for a predicate `P : ℕ → Prop` upgrades to a uniform Korobov bound across all `q ≥ 3`
satisfying `P q` (with explicit constant `max C Q₀`). -/
theorem exists_pos_korobov_bound_of_eventually {P : ℕ → Prop}
    (h : ∃ C > (0 : ℝ), ∃ Q₀ : ℕ, ∀ q : ℕ, Q₀ ≤ q → 3 ≤ q → P q →
      HasBoundedZarembaNumerator q (C * (Real.log q / Real.log (Real.log q)))) :
    ∃ C' > (0 : ℝ), ∀ q : ℕ, 3 ≤ q → P q →
      HasBoundedZarembaNumerator q (C' * (Real.log q / Real.log (Real.log q))) := by
  obtain ⟨C, hC_pos, Q₀, hQ₀⟩ := h
  refine ⟨max C (Q₀ : ℝ), lt_of_lt_of_le hC_pos (le_max_left _ _), fun q hq3 hPq ↦ ?_⟩
  set L := Real.log (q : ℝ) / Real.log (Real.log (q : ℝ))
  have hL1 : 1 < L := one_lt_log_div_log_log_of_three_le hq3
  by_cases hge : Q₀ ≤ q
  · exact (hQ₀ q hge hq3 hPq).mono
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
  · have hself : HasBoundedZarembaNumerator q (q : ℝ) :=
      hasBoundedZarembaNumerator_self (by omega)
    have hq_le : (q : ℝ) ≤ max C (Q₀ : ℝ) * L := by
      have hqQ : (q : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast (by omega : q ≤ Q₀)
      have hQ0_nonneg : (0 : ℝ) ≤ Q₀ := Nat.cast_nonneg Q₀
      calc (q : ℝ) ≤ (Q₀ : ℝ) * 1 := by linarith
        _ ≤ (Q₀ : ℝ) * L := mul_le_mul_of_nonneg_left hL1.le hQ0_nonneg
        _ ≤ max C (Q₀ : ℝ) * L := mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
    exact hself.mono hq_le

end InterfaceAndLogGuards

/-! ### 2. Base Cases and Hypothesis-Sharpness Counterexamples (under standard Lean axioms) -/

section BaseCasesAndSharpness

/-- **Unconditional prime-power base cases (`p ∈ {2, 3, 5}`, standard Lean axioms)**: for every
`p ∈ {2, 3, 5}` and `n ≥ 1` with `3 ≤ p ^ n`, Niederreiter's theorem yields a Korobov bound with
explicit constant `C = 4`. -/
theorem hasBoundedZarembaNumerator_prime_pow_of_mem_two_three_five {p n : ℕ}
    (hp : p ∈ ({2, 3, 5} : Set ℕ)) (hn : 1 ≤ n) (hp3 : 3 ≤ p ^ n) :
    HasBoundedZarembaNumerator (p ^ n)
      (4 * (Real.log ((p ^ n : ℕ) : ℝ) / Real.log (Real.log ((p ^ n : ℕ) : ℝ)))) := by
  have h4 : HasBoundedZarembaNumerator (p ^ n) (4 : ℝ) := by
    rw [← Nat.cast_ofNat, hasBoundedZarembaNumerator_iff_nat]
    rcases hp with rfl | rfl | rfl
    · obtain ⟨a, ha1, halt, hcop, hle⟩ :=
        Nat.exists_coprime_two_pow_maxPartialQuotient_le_three hn
      exact ⟨a, ha1, halt, hcop, by omega⟩
    · obtain ⟨a, ha1, halt, hcop, hle⟩ :=
        Nat.exists_coprime_three_pow_maxPartialQuotient_le_three hn
      exact ⟨a, ha1, halt, hcop, by omega⟩
    · exact Nat.exists_coprime_five_pow_maxPartialQuotient_le_four hn
  have hL1 : 1 < Real.log ((p ^ n : ℕ) : ℝ) / Real.log (Real.log ((p ^ n : ℕ) : ℝ)) :=
    one_lt_log_div_log_log_of_three_le hp3
  exact h4.mono (by linarith)

/-- **Conditional global Zaremba implication (standard Lean axioms only)**: `Nat.ZarembaConjecture`
implies the uniform Korobov `O(log q / log log q)` bound across all denominators `q ≥ 3`. -/
theorem exists_korobov_bound_of_zarembaConjecture (h : Nat.ZarembaConjecture) :
    ∃ C > (0 : ℝ), ∀ q : ℕ, 3 ≤ q →
      HasBoundedZarembaNumerator q (C * (Real.log q / Real.log (Real.log q))) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨max 1 (k : ℝ), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun q hq3 ↦ ?_⟩
  have hk_q : HasBoundedZarembaNumerator q (k : ℝ) :=
    (zarembaConjectureAt_iff_hasBoundedZarembaNumerator.mp hk) q (by omega)
  have hL1 : 1 < Real.log (q : ℝ) / Real.log (Real.log (q : ℝ)) :=
    one_lt_log_div_log_log_of_three_le hq3
  have hC_pos : 0 < max 1 (k : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hk_le : (k : ℝ) ≤ max 1 (k : ℝ) * (Real.log (q : ℝ) / Real.log (Real.log (q : ℝ))) := by
    calc (k : ℝ) ≤ max 1 (k : ℝ) * 1 := by linarith [le_max_right (1 : ℝ) (k : ℝ)]
      _ ≤ max 1 (k : ℝ) * (Real.log (q : ℝ) / Real.log (Real.log (q : ℝ))) :=
          mul_le_mul_of_nonneg_left hL1.le hC_pos.le
  exact hk_q.mono hk_le

/-- At `q = 2`, the Korobov scale `Real.log 2 / Real.log (Real.log 2)` is strictly negative. -/
theorem log_div_log_log_two_neg :
    Real.log (2 : ℝ) / Real.log (Real.log (2 : ℝ)) < 0 := by
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
  have hlog2_lt1 : Real.log (2 : ℝ) < 1 := by linarith [Real.log_two_lt_d9]
  exact div_neg_of_pos_of_neg hlog2_pos (Real.log_neg hlog2_pos hlog2_lt1)

/-- **Sharpness of `3 ≤ q` at `q = 2` (standard Lean axioms only)**: for every `C > 0`, `q = 2`
fails the positive Korobov bound `C * (log 2 / log log 2)` because `log (log 2) < 0` while
`maxPartialQuotient ≥ 2`. -/
theorem not_exists_pos_korobov_bound_two {C : ℝ} (hC : 0 < C) :
    ¬ HasBoundedZarembaNumerator 2
      (C * (Real.log ((2 : ℕ) : ℝ) / Real.log (Real.log ((2 : ℕ) : ℝ)))) := by
  have hneg : C * (Real.log ((2 : ℕ) : ℝ) / Real.log (Real.log ((2 : ℕ) : ℝ))) < 0 := by
    simpa using mul_neg_of_pos_of_neg hC log_div_log_log_two_neg
  exact not_hasBoundedZarembaNumerator_of_lt_two (by linarith)

/-- **Sharpness of existential numerator choice (`∃ a` vs `∀ a`, standard Lean axioms)**: for every
`C : ℝ`, there exists a prime `p ≥ 3` such that the coprime numerator `a = 1` violates the Korobov
bound (`C * (log p / log log p) < maxPartialQuotient (1 / p) = p`). -/
theorem exists_prime_not_maxPartialQuotient_one_div_le_korobov (C : ℝ) :
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧
      C * (Real.log p / Real.log (Real.log p)) <
        (Rat.maxPartialQuotient ((1 : ℚ) / p) : ℝ) := by
  set A : ℝ := max 1 C
  have hA1 : 1 ≤ A := le_max_left 1 C
  have hAC : C ≤ A := le_max_right 1 C
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one hA1
  set N : ℕ := max 27 (Nat.ceil (4 * A ^ 2) + 1)
  obtain ⟨p, hpN, hp_prime⟩ := Nat.exists_infinite_primes N
  have hp27 : 27 ≤ p := le_trans (le_max_left _ _) hpN
  have hp_gt_4A2 : 4 * A ^ 2 < (p : ℝ) := by
    have hceil : Nat.ceil (4 * A ^ 2) + 1 ≤ p := le_trans (le_max_right _ _) hpN
    have hle : 4 * A ^ 2 ≤ (Nat.ceil (4 * A ^ 2) : ℝ) := Nat.le_ceil _
    have hlt_nat : ((Nat.ceil (4 * A ^ 2) + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hceil
    push_cast at hlt_nat
    linarith
  have hll_gt1 : 1 < Real.log (Real.log (p : ℝ)) := by
    have hlog27 : Real.exp 1 < Real.log (27 : ℝ) := by
      have h27 : Real.log (27 : ℝ) = 3 * Real.log 3 := by
        rw [show (27 : ℝ) = 3 ^ 3 by norm_num, Real.log_pow]; norm_num
      linarith [Real.exp_one_lt_d9, Real.log_three_gt_d9]
    have hexp_lt : Real.exp 1 < Real.log (p : ℝ) :=
      hlog27.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hp27))
    have h1 : (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    rw [h1]
    exact Real.log_lt_log (Real.exp_pos 1) hexp_lt
  have hlogp_pos : 0 < Real.log (p : ℝ) :=
    zero_lt_one.trans (one_lt_log_natCast_of_three_le (by omega))
  have hdiv_lt : Real.log (p : ℝ) / Real.log (Real.log (p : ℝ)) < Real.log (p : ℝ) :=
    div_lt_self hlogp_pos hll_gt1
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have h2A_pos : 0 < 2 * A := by positivity
  have hlog_split : Real.log (p : ℝ) = Real.log (2 * A) + Real.log ((p : ℝ) / (2 * A)) := by
    rw [← Real.log_mul h2A_pos.ne' (div_pos hp_pos h2A_pos).ne',
      mul_div_cancel₀ _ h2A_pos.ne']
  have hlog_bound : A * Real.log (p : ℝ) < 2 * A ^ 2 + (p : ℝ) / 2 := by
    have h1 := Real.log_le_sub_one_of_pos h2A_pos
    have h2 := Real.log_le_sub_one_of_pos (div_pos hp_pos h2A_pos)
    have hsum : Real.log (p : ℝ) < 2 * A + (p : ℝ) / (2 * A) := by linarith
    have hmul : A * Real.log (p : ℝ) < A * (2 * A + (p : ℝ) / (2 * A)) :=
      mul_lt_mul_of_pos_left hsum hA_pos
    have hsimp : A * (2 * A + (p : ℝ) / (2 * A)) = 2 * A ^ 2 + (p : ℝ) / 2 := by
      have hA_ne : A ≠ 0 := hA_pos.ne'
      field_simp
    linarith
  refine ⟨p, hp_prime, by omega, ?_⟩
  rw [Rat.maxPartialQuotient_one_div (by omega)]
  have hCL_pos : 0 < Real.log (p : ℝ) / Real.log (Real.log (p : ℝ)) :=
    div_pos hlogp_pos (by linarith)
  calc C * (Real.log (p : ℝ) / Real.log (Real.log (p : ℝ)))
      ≤ A * (Real.log (p : ℝ) / Real.log (Real.log (p : ℝ))) :=
        mul_le_mul_of_nonneg_right hAC hCL_pos.le
    _ < A * Real.log (p : ℝ) := mul_lt_mul_of_pos_left hdiv_lt hA_pos
    _ < 2 * A ^ 2 + (p : ℝ) / 2 := hlog_bound
    _ < (p : ℝ) := by linarith

/-- **Fixed-prime eventual prime-power Korobov bound**, under standard Lean axioms.
The constant is absolute; the exponent threshold may depend on the prime. For `p ≥ 5`,
fold the continued fraction of `2 / p` to bound the partial quotients independently of
the exponent, then absorb this fixed bound into the growing Korobov scale. -/
theorem moshchevitin_murphy_shkredov_prime_pow :
    ∃ C > (0 : ℝ), ∀ p : ℕ, p.Prime → ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n → 3 ≤ p ^ n →
      HasBoundedZarembaNumerator (p ^ n)
        (C * (Real.log ((p ^ n : ℕ) : ℝ) / Real.log (Real.log ((p ^ n : ℕ) : ℝ)))) := by
  refine ⟨4, by norm_num, fun p hp ↦ ?_⟩
  by_cases hsmall : p = 2 ∨ p = 3
  · have hmem : p ∈ ({2, 3, 5} : Set ℕ) := by rcases hsmall with rfl | rfl <;> simp
    exact ⟨1, le_rfl, fun _ hn hq ↦
      hasBoundedZarembaNumerator_prime_pow_of_mem_two_three_five hmem hn hq⟩
  have hodd := hp.odd_of_ne_two (by omega)
  have hp5 : 5 ≤ p := by
    obtain ⟨k, hk⟩ := hodd
    have := hp.two_le
    omega
  let E := Rat.maxPartialQuotient ((2 : ℚ) / p)
  let M := max (E + 1) p
  have hMp : p ≤ M := le_max_right _ _
  have hEM : E + 1 ≤ M := le_max_left _ _
  have hM : 0 < M := hp.pos.trans_le hMp
  have hN : 1 ≤ M ^ 2 := Nat.one_le_pow _ _ hM
  refine ⟨M ^ 2, hN, fun n hn hq ↦ ?_⟩
  have hfixed : HasBoundedZarembaNumerator (p ^ n) (M : ℝ) := by
    have hseed : (2 : ℕ).Coprime p := Nat.coprime_two_left.mpr hodd
    obtain ⟨a, ha, halt, hcop, hfold⟩ :=
      Nat.exists_coprime_pow_isFoldableTail hp.two_le hEM (by omega) (n₀ := 1) le_rfl
        (fun k hk hk' ↦ by
          rw [show k = 1 by omega, pow_one]
          exact ⟨2, by omega, by omega, hseed,
            (Rat.isFoldableTail_of_two_mul_lt le_rfl (by omega) hseed).mono
              (le_refl E) (show E ≤ M by omega)⟩)
        (hN.trans hn)
    exact hasBoundedZarembaNumerator_iff_nat.mpr
      ⟨a, ha, halt, hcop, Rat.maxPartialQuotient_le_of_isFoldableTail hfold⟩
  -- If t = log (p ^ n) ≥ n ≥ M² then log t ≤ 2 log (t / M) ≤ 2t / M.
  apply hfixed.mono
  let t := Real.log ((p ^ n : ℕ) : ℝ)
  have ht : 0 < t := zero_lt_one.trans (one_lt_log_natCast_of_three_le hq)
  have hM' : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have hsq : (M : ℝ) ^ 2 ≤ t := by
    dsimp only [t]
    rw [Nat.cast_pow, Real.log_pow]
    have hp' := one_lt_log_natCast_of_three_le (show 3 ≤ p by omega)
    exact (show (M : ℝ) ^ 2 ≤ n by exact_mod_cast hn).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg n) hp'.le)
  have hlog := Real.log_le_log (pow_pos hM' 2) hsq
  rw [Real.log_pow, Nat.cast_ofNat] at hlog
  have hdiv := Real.log_le_sub_one_of_pos (div_pos ht hM')
  rw [Real.log_div ht.ne' hM'.ne'] at hdiv
  have hbound : Real.log t ≤ 4 * (t / (M : ℝ)) := by
    linarith only [hlog, hdiv, div_pos ht hM']
  rw [← mul_div_assoc, le_div_iff₀ (log_log_natCast_pos_of_three_le hq)]
  calc
    (M : ℝ) * Real.log t ≤ (M : ℝ) * (4 * (t / (M : ℝ))) :=
      mul_le_mul_of_nonneg_left hbound hM'.le
    _ = 4 * t := by rw [mul_left_comm, mul_div_cancel₀ _ hM'.ne']

end BaseCasesAndSharpness

/-! ### 3. Canonical Megatheorem: Moshchevitin–Murphy–Shkredov Korobov Bound (IMRN 2026) -/

section Megatheorem

/-- Moshchevitin–Murphy–Shkredov (IMRN 2026, Theorem 1 and §3.1): the eventual Korobov
bound for denominators with sufficiently large prime factors, and for squarefree denominators.
The eventual bound for powers of each fixed prime is proved separately by folding. -/
megatheorem moshchevitin_murphy_shkredov_rough_squarefree :
  ∃ C > (0 : ℝ), ∃ P₀ Q₀ : ℕ, 3 ≤ P₀ ∧ 3 ≤ Q₀ ∧
    (∀ q : ℕ, Q₀ ≤ q → (∀ p ∈ q.primeFactors, P₀ ≤ p) →
      HasBoundedZarembaNumerator q (C * (Real.log q / Real.log (Real.log q)))) ∧
    (∀ q : ℕ, Q₀ ≤ q → Squarefree q →
      HasBoundedZarembaNumerator q (C * (Real.log q / Real.log (Real.log q))))

/-- **Moshchevitin–Murphy–Shkredov Korobov Bound**:
there exist an absolute constant `C > 0` and thresholds `P₀, Q₀ ≥ 3` such that Korobov's
partial-quotient bound `HasBoundedZarembaNumerator q (C * (log q / log log q))` holds for:
1. every denominator `q ≥ Q₀` whose prime factors all satisfy `p ≥ P₀`;
2. every squarefree denominator `q ≥ Q₀`; and
3. for each fixed prime `p`, every prime power `p ^ n ≥ 3` with `n ≥ N₀(p)`.

Reference:
N. Moshchevitin, B. Murphy, and I. Shkredov, "On Korobov Bound Concerning Zaremba's Conjecture",
International Mathematics Research Notices (IMRN), Vol. 2026, Issue 6 (2026), rnag048,
DOI 10.1093/imrn/rnag048. -/
@[megatheorem_corollary]
theorem moshchevitin_murphy_shkredov_korobov_bound :
  ∃ C > (0 : ℝ), ∃ P₀ Q₀ : ℕ, 3 ≤ P₀ ∧ 3 ≤ Q₀ ∧
    (∀ q : ℕ, Q₀ ≤ q → (∀ p ∈ q.primeFactors, P₀ ≤ p) →
      HasBoundedZarembaNumerator q (C * (Real.log q / Real.log (Real.log q)))) ∧
    (∀ q : ℕ, Q₀ ≤ q → Squarefree q →
      HasBoundedZarembaNumerator q (C * (Real.log q / Real.log (Real.log q)))) ∧
    (∀ p : ℕ, p.Prime → ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n → 3 ≤ p ^ n →
      HasBoundedZarembaNumerator (p ^ n)
        (C * (Real.log ((p ^ n : ℕ) : ℝ) / Real.log (Real.log ((p ^ n : ℕ) : ℝ))))) := by
  obtain ⟨C, hC, P₀, Q₀, hP₀, hQ₀, hrough, hsqf⟩ :=
    moshchevitin_murphy_shkredov_rough_squarefree
  obtain ⟨D, _, hpow⟩ := moshchevitin_murphy_shkredov_prime_pow
  have enlarge {q : ℕ} (hq : 3 ≤ q) {E : ℝ} (hE : E ≤ max C D)
      (h : HasBoundedZarembaNumerator q (E * (Real.log q / Real.log (Real.log q)))) :
      HasBoundedZarembaNumerator q (max C D * (Real.log q / Real.log (Real.log q))) :=
    h.mono (mul_le_mul_of_nonneg_right hE
      (zero_le_one.trans (one_lt_log_div_log_log_of_three_le hq).le))
  refine ⟨max C D, hC.trans_le (le_max_left _ _), P₀, Q₀, hP₀, hQ₀, ?_, ?_, ?_⟩
  · intro q hq hf
    exact enlarge (hQ₀.trans hq) (le_max_left _ _) (hrough q hq hf)
  · intro q hq hf
    exact enlarge (hQ₀.trans hq) (le_max_left _ _) (hsqf q hq hf)
  · intro p hp
    obtain ⟨N₀, hN₀, hpowAt⟩ := hpow p hp
    exact ⟨N₀, hN₀, fun n hn hq ↦ enlarge hq (le_max_right _ _) (hpowAt n hn hq)⟩

end Megatheorem

/-! ### 4. Corollaries of `PaperLib.Zaremba.moshchevitin_murphy_shkredov_korobov_bound` -/

section Corollaries

/-- **Uniform large-prime-factor Korobov bound**: by
`PaperLib.Zaremba.moshchevitin_murphy_shkredov_korobov_bound`, there exist `C > 0` and `P₀ ≥ 3`
such that every `q ≥ 3` whose prime factors satisfy `p ≥ P₀` admits a coprime numerator bounded by
`C * (log q / log log q)`. -/
@[megatheorem_corollary]
theorem moshchevitin_murphy_shkredov_large_primeFactors :
    ∃ C > (0 : ℝ), ∃ P₀ : ℕ, 3 ≤ P₀ ∧ ∀ q : ℕ, 3 ≤ q → (∀ p ∈ q.primeFactors, P₀ ≤ p) →
      HasBoundedZarembaNumerator q (C * (Real.log q / Real.log (Real.log q))) := by
  obtain ⟨C, hC, P₀, Q₀, hP₀, _, h_large, _, _⟩ := moshchevitin_murphy_shkredov_korobov_bound
  obtain ⟨C', hC', hunif⟩ :=
    exists_pos_korobov_bound_of_eventually (P := fun q ↦ ∀ p ∈ q.primeFactors, P₀ ≤ p)
      ⟨C, hC, Q₀, fun q hQ _ hp ↦ h_large q hQ hp⟩
  exact ⟨C', hC', P₀, hP₀, hunif⟩

/-- **Eventual squarefree Korobov bound**: by
`PaperLib.Zaremba.moshchevitin_murphy_shkredov_korobov_bound`, there exist `C > 0` and `Q₀ ≥ 3`
such that every squarefree `q ≥ Q₀` satisfies
`HasBoundedZarembaNumerator q (C * (log q / log log q))`. -/
@[megatheorem_corollary]
theorem moshchevitin_murphy_shkredov_squarefree_eventually :
    ∃ C > (0 : ℝ), ∃ Q₀ : ℕ, 3 ≤ Q₀ ∧ ∀ q : ℕ, Q₀ ≤ q → Squarefree q →
      HasBoundedZarembaNumerator q (C * (Real.log q / Real.log (Real.log q))) := by
  obtain ⟨C, hC, _, Q₀, _, hQ₀, _, h_sqf, _⟩ := moshchevitin_murphy_shkredov_korobov_bound
  exact ⟨C, hC, Q₀, hQ₀, h_sqf⟩

/-- **Uniform squarefree Korobov bound for all `q ≥ 3`**: by
`PaperLib.Zaremba.moshchevitin_murphy_shkredov_korobov_bound`, there exists `C > 0` such that
every squarefree integer `q ≥ 3` satisfies
`HasBoundedZarembaNumerator q (C * (log q / log log q))`. -/
@[megatheorem_corollary]
theorem moshchevitin_murphy_shkredov_squarefree :
    ∃ C > (0 : ℝ), ∀ q : ℕ, 3 ≤ q → Squarefree q →
      HasBoundedZarembaNumerator q (C * (Real.log q / Real.log (Real.log q))) := by
  obtain ⟨C, hC, Q₀, _, h_sqf⟩ := moshchevitin_murphy_shkredov_squarefree_eventually
  exact exists_pos_korobov_bound_of_eventually ⟨C, hC, Q₀, fun q hQ _ hsq ↦ h_sqf q hQ hsq⟩

/-- **Uniform prime-power Korobov bound across ALL primes `p` and exponents `n ≥ 1` with
`3 ≤ p ^ n`**: combining the large-prime-factor regime (`p ≥ P₀`) from
`PaperLib.Zaremba.moshchevitin_murphy_shkredov_korobov_bound` with the finitely many small primes
(`p < P₀`) yields a single absolute constant `C > 0` covering every prime power `p ^ n ≥ 3`. -/
@[megatheorem_corollary]
theorem moshchevitin_murphy_shkredov_prime_pow_uniform :
    ∃ C > (0 : ℝ), ∀ p n : ℕ, p.Prime → 1 ≤ n → 3 ≤ p ^ n →
      HasBoundedZarembaNumerator (p ^ n)
        (C * (Real.log ((p ^ n : ℕ) : ℝ) / Real.log (Real.log ((p ^ n : ℕ) : ℝ)))) := by
  obtain ⟨C, hC, P₀, Q₀, _, _, h_large, _, h_ppow⟩ := moshchevitin_murphy_shkredov_korobov_bound
  have hfin : ∀ k : ℕ, ∃ N_max : ℕ, ∀ p : ℕ, p < k → p.Prime →
      ∀ n : ℕ, N_max ≤ n → 3 ≤ p ^ n →
        HasBoundedZarembaNumerator (p ^ n)
          (C * (Real.log ((p ^ n : ℕ) : ℝ) / Real.log (Real.log ((p ^ n : ℕ) : ℝ)))) := by
    intro k
    induction k with
    | zero => exact ⟨1, fun p hp ↦ absurd hp (Nat.not_lt_zero p)⟩
    | succ m ih =>
      obtain ⟨N₁, hN₁⟩ := ih
      by_cases hm : m.Prime
      · obtain ⟨N₂, _, hN₂⟩ := h_ppow m hm
        refine ⟨max N₁ N₂, fun p hp hpr n hn hp3 ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hlt | rfl
        · exact hN₁ p hlt hpr n (le_trans (le_max_left _ _) hn) hp3
        · exact hN₂ n (le_trans (le_max_right _ _) hn) hp3
      · refine ⟨N₁, fun p hp hpr n hn hp3 ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hlt | rfl
        · exact hN₁ p hlt hpr n hn hp3
        · exact absurd hpr hm
  obtain ⟨N_max, hN_max⟩ := hfin P₀
  set C' : ℝ := max C (max (Q₀ : ℝ) ((P₀ ^ N_max : ℕ) : ℝ))
  have hC'_pos : 0 < C' := lt_of_lt_of_le hC (le_max_left _ _)
  refine ⟨C', hC'_pos, fun p n hp _hn1 hp3 ↦ ?_⟩
  set L := Real.log ((p ^ n : ℕ) : ℝ) / Real.log (Real.log ((p ^ n : ℕ) : ℝ))
  have hL1 : 1 < L := one_lt_log_div_log_log_of_three_le hp3
  by_cases hpP : P₀ ≤ p
  · by_cases hQ : Q₀ ≤ p ^ n
    · have hpf : ∀ r ∈ (p ^ n).primeFactors, P₀ ≤ r := by
        intro r hr
        obtain ⟨hr_prime, hr_dvd, _⟩ := Nat.mem_primeFactors.mp hr
        have hr_dvd_p : r ∣ p := hr_prime.dvd_of_dvd_pow hr_dvd
        rcases (Nat.dvd_prime hp).mp hr_dvd_p with rfl | rfl
        · exact absurd rfl hr_prime.ne_one
        · exact hpP
      exact (HasBoundedZarembaNumerator.mono (h_large (p ^ n) hQ hpf)
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)))
    · have hself : HasBoundedZarembaNumerator (p ^ n) ((p ^ n : ℕ) : ℝ) :=
        hasBoundedZarembaNumerator_self (by omega)
      have hle_Q : ((p ^ n : ℕ) : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast (by omega : p ^ n ≤ Q₀)
      have hC'_ge_Q : (Q₀ : ℝ) ≤ C' := le_trans (le_max_left _ _) (le_max_right _ _)
      have hbound : ((p ^ n : ℕ) : ℝ) ≤ C' * L := by
        calc ((p ^ n : ℕ) : ℝ) ≤ (Q₀ : ℝ) * 1 := by linarith
          _ ≤ (Q₀ : ℝ) * L := mul_le_mul_of_nonneg_left hL1.le (Nat.cast_nonneg Q₀)
          _ ≤ C' * L := mul_le_mul_of_nonneg_right hC'_ge_Q (by linarith)
      exact hself.mono hbound
  · by_cases hnN : N_max ≤ n
    · exact (hN_max p (by omega) hp n hnN hp3).mono
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
    · have hself : HasBoundedZarembaNumerator (p ^ n) ((p ^ n : ℕ) : ℝ) :=
        hasBoundedZarembaNumerator_self (by omega)
      have hpow_le : p ^ n ≤ P₀ ^ N_max :=
        (Nat.pow_le_pow_right hp.pos (by omega : n ≤ N_max)).trans
          (Nat.pow_le_pow_left (by omega : p ≤ P₀) N_max)
      have hle_P : ((p ^ n : ℕ) : ℝ) ≤ ((P₀ ^ N_max : ℕ) : ℝ) := by exact_mod_cast hpow_le
      have hC'_ge_P : ((P₀ ^ N_max : ℕ) : ℝ) ≤ C' :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      have hbound : ((p ^ n : ℕ) : ℝ) ≤ C' * L := by
        calc ((p ^ n : ℕ) : ℝ) ≤ ((P₀ ^ N_max : ℕ) : ℝ) * 1 := by linarith
          _ ≤ ((P₀ ^ N_max : ℕ) : ℝ) * L :=
              mul_le_mul_of_nonneg_left hL1.le (Nat.cast_nonneg _)
          _ ≤ C' * L := mul_le_mul_of_nonneg_right hC'_ge_P (by linarith)
      exact hself.mono hbound

/-- **Prime Korobov bound (Bourgain–Kontorovich / Moshchevitin–Murphy–Shkredov)**: by
`PaperLib.Zaremba.moshchevitin_murphy_shkredov_korobov_bound`, there exists an absolute constant
`C > 0` such that every odd prime `p ≥ 3` admits a coprime numerator `1 ≤ a < p` with
`Rat.maxPartialQuotient (a / p) ≤ C * (log p / log log p)`. -/
@[megatheorem_corollary]
theorem moshchevitin_murphy_shkredov_prime :
    ∃ C > (0 : ℝ), ∀ p : ℕ, p.Prime → 3 ≤ p →
      HasBoundedZarembaNumerator p (C * (Real.log p / Real.log (Real.log p))) := by
  obtain ⟨C, hC, hunif⟩ := moshchevitin_murphy_shkredov_prime_pow_uniform
  exact ⟨C, hC, fun p hp hp3 ↦ by simpa using hunif p 1 hp le_rfl (by simpa using hp3)⟩

end Corollaries

end PaperLib.Zaremba

