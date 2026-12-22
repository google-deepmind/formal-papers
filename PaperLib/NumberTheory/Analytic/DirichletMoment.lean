module

public import PaperLib.NumberTheory.Analytic.HilbertInequality
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Composition Simplex, Exponential Polynomial $2q$-th Moments, and Prime-Log Spacing

Develops finite-set composition simplices, multinomial expansions, linear-combination spacing
coefficients, the Montgomery–Vaughan $2q$-th moment inequality for exponential polynomials over
arbitrary finite index sets, and the prime-logarithm linear spacing lower bound.

## Main declarations

- `AnalyticNumberTheory.compositionSimplex`, `AnalyticNumberTheory.offDiagCompositionSimplex`,
  `AnalyticNumberTheory.multinomialCoeff`, `AnalyticNumberTheory.sum_multinomialCoeff_mul_prod`,
  `AnalyticNumberTheory.sum_compositionSimplex_eq_pow`,
  `AnalyticNumberTheory.sum_sq_norm_multinomial_prod_le`: composition simplex and diagonal bound.
- `AnalyticNumberTheory.linearCombo`, `AnalyticNumberTheory.linearSpacingCoeff`,
  `AnalyticNumberTheory.isWellSpaced_linearCombo`: linear combinations and spacing coefficient.
- `AnalyticNumberTheory.expPoly`, `AnalyticNumberTheory.expPoly_pow_eq_sum`,
  `AnalyticNumberTheory.integral_norm_expPoly_pow_two_mul_le`,
  `AnalyticNumberTheory.intervalIntegral_norm_expPoly_pow_two_mul_le`,
  `AnalyticNumberTheory.integral_norm_expPoly_pow_two_mul_le_of_pos_spacing`,
  `AnalyticNumberTheory.integral_norm_expPoly_pow_two_mul_le_of_neg_freq`: $2q$-th moment bounds.
- `AnalyticNumberTheory.injOn_linearCombo_log_of_prime`,
  `AnalyticNumberTheory.one_div_pow_le_abs_linearCombo_log_sub`,
  `AnalyticNumberTheory.one_div_pow_le_linearSpacingCoeff_log`,
  `AnalyticNumberTheory.integral_norm_sum_prime_cpow_pow_two_mul_le`,
  `AnalyticNumberTheory.intervalIntegral_norm_sum_prime_cpow_pow_two_mul_le`,
  `AnalyticNumberTheory.linearSpacingCoeff_pair_two_three_one`,
  `AnalyticNumberTheory.exists_linearSpacingCoeff_eq_zero`: prime-log spacing and witnesses.
-/

@[expose] public section

namespace AnalyticNumberTheory

/-! ### Composition Simplex and Multinomial Coefficients -/

/-- The finite composition simplex of exponent functions $k : \iota \to \mathbb{N}$ supported in
$s$ with total weight $\sum_{i \in s} k_i = q$. -/
def compositionSimplex {ι : Type*} [DecidableEq ι] (s : Finset ι) (q : ℕ) :
    Finset (ι → ℕ) :=
  s.piAntidiag q

/-- Definitional equality for `AnalyticNumberTheory.compositionSimplex`. -/
theorem compositionSimplex_def {ι : Type*} [DecidableEq ι] (s : Finset ι) (q : ℕ) :
    compositionSimplex s q = s.piAntidiag q := rfl

/-- Membership characterization for `AnalyticNumberTheory.compositionSimplex`. -/
@[simp, grind =]
theorem mem_compositionSimplex {ι : Type*} [DecidableEq ι] {s : Finset ι} {q : ℕ}
    {k : ι → ℕ} :
    k ∈ compositionSimplex s q ↔ ∑ i ∈ s, k i = q ∧ ∀ i, k i ≠ 0 → i ∈ s :=
  Finset.mem_piAntidiag

/-- At weight $0$, `AnalyticNumberTheory.compositionSimplex` is the singleton $\{0\}$. -/
@[simp, grind =]
theorem compositionSimplex_zero {ι : Type*} [DecidableEq ι] (s : Finset ι) :
    compositionSimplex s 0 = {0} := Finset.piAntidiag_zero s

/-- On an empty support, `AnalyticNumberTheory.compositionSimplex` is empty for $q \ne 0$. -/
@[simp, grind =]
theorem compositionSimplex_empty_of_ne_zero {ι : Type*} [DecidableEq ι] {q : ℕ} (hq : q ≠ 0) :
    compositionSimplex (∅ : Finset ι) q = ∅ := Finset.piAntidiag_empty_of_ne_zero hq

/-- At weight $1$, `k ∈ compositionSimplex s 1` iff `k = Pi.single i 1` for some `i ∈ s`. -/
theorem mem_compositionSimplex_one {ι : Type*} [DecidableEq ι] {s : Finset ι} {k : ι → ℕ} :
    k ∈ compositionSimplex s 1 ↔ ∃ i ∈ s, k = Pi.single i 1 := by
  rw [mem_compositionSimplex]
  refine ⟨fun ⟨hsum, hsupp⟩ ↦ ?_, fun ⟨i, hi, hki⟩ ↦
    ⟨by simp [hki, Finset.sum_pi_single', hi], fun j hj ↦ by
      subst hki; by_cases hji : j = i <;> simp_all⟩⟩
  have hex : ∃ i ∈ s, k i ≠ 0 := by
    by_contra hall; push Not at hall; rw [Finset.sum_eq_zero hall] at hsum; omega
  obtain ⟨i, hi_mem, hi_ne⟩ := hex
  have hle := Finset.single_le_sum (f := k) (fun _ _ ↦ Nat.zero_le _) hi_mem
  have hki : k i = 1 := by omega
  refine ⟨i, hi_mem, funext fun j ↦ ?_⟩
  by_cases hji : j = i
  · subst hji; simp [hki]
  · rw [Pi.single_eq_of_ne hji]; by_contra hkj
    have hpair := Finset.add_sum_erase s k hi_mem
    have hle' := Finset.single_le_sum (f := k) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_erase.mpr ⟨hji, hsupp j hkj⟩)
    omega

/-- Off-diagonal pairs $(k, \ell)$ in `compositionSimplex s q` with $k \ne \ell$. -/
def offDiagCompositionSimplex {ι : Type*} [DecidableEq ι] (s : Finset ι) (q : ℕ) :
    Finset ((ι → ℕ) × (ι → ℕ)) :=
  (compositionSimplex s q).offDiag

/-- Definitional equality for `AnalyticNumberTheory.offDiagCompositionSimplex`. -/
theorem offDiagCompositionSimplex_def {ι : Type*} [DecidableEq ι] (s : Finset ι) (q : ℕ) :
    offDiagCompositionSimplex s q = (compositionSimplex s q).offDiag := rfl

/-- Filter characterization of `AnalyticNumberTheory.offDiagCompositionSimplex`. -/
theorem offDiagCompositionSimplex_eq_filter {ι : Type*} [DecidableEq ι] [DecidableEq (ι → ℕ)]
    (s : Finset ι) (q : ℕ) :
    offDiagCompositionSimplex s q =
      (compositionSimplex s q ×ˢ compositionSimplex s q).filter fun p ↦ p.1 ≠ p.2 := by
  ext p; simp [offDiagCompositionSimplex, and_assoc]

/-- Membership characterization for `AnalyticNumberTheory.offDiagCompositionSimplex`. -/
@[simp, grind =]
theorem mem_offDiagCompositionSimplex {ι : Type*} [DecidableEq ι] {s : Finset ι} {q : ℕ}
    {p : (ι → ℕ) × (ι → ℕ)} :
    p ∈ offDiagCompositionSimplex s q ↔
      p.1 ∈ compositionSimplex s q ∧ p.2 ∈ compositionSimplex s q ∧ p.1 ≠ p.2 :=
  Finset.mem_offDiag

/-- At weight $0$, `AnalyticNumberTheory.offDiagCompositionSimplex` is empty. -/
@[simp, grind =]
theorem offDiagCompositionSimplex_zero {ι : Type*} [DecidableEq ι] (s : Finset ι) :
    offDiagCompositionSimplex s 0 = ∅ := by simp [offDiagCompositionSimplex]

/-- When `s.card ≤ 1`, `AnalyticNumberTheory.offDiagCompositionSimplex s q` is empty. -/
theorem offDiagCompositionSimplex_eq_empty_of_card_le_one {ι : Type*} [DecidableEq ι]
    {s : Finset ι} (hs : s.card ≤ 1) (q : ℕ) :
    offDiagCompositionSimplex s q = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  rintro ⟨k, ℓ⟩ hmem
  rcases mem_offDiagCompositionSimplex.mp hmem with ⟨hk, hℓ, hne⟩
  dsimp only at hk hℓ hne; rw [mem_compositionSimplex] at hk hℓ
  refine hne (funext fun i ↦ ?_)
  by_cases his : i ∈ s
  · have hsum_eq : ∀ m : ι → ℕ, ∑ j ∈ s, m j = m i := fun m ↦
      Finset.sum_eq_single i (fun j hj hji ↦ absurd (Finset.card_le_one.mp hs j hj i his) hji)
        (fun hni ↦ absurd his hni)
    rw [← hsum_eq k, ← hsum_eq ℓ, hk.1, hℓ.1]
  · rw [not_imp_comm.mp (hk.2 i) his, not_imp_comm.mp (hℓ.2 i) his]

/-- When $s$ has at least two elements and $q \ge 1$,
`AnalyticNumberTheory.offDiagCompositionSimplex s q` is nonempty. -/
theorem offDiagCompositionSimplex_nonempty_of_two_le_card {ι : Type*} [DecidableEq ι]
    {s : Finset ι} (hs : 2 ≤ s.card) {q : ℕ} (hq : 1 ≤ q) :
    (offDiagCompositionSimplex s q).Nonempty := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le (by omega) hs)
  refine ⟨(Pi.single a q, Pi.single b q), mem_offDiagCompositionSimplex.mpr ⟨?_, ?_, ?_⟩⟩
  · refine mem_compositionSimplex.mpr ⟨by simp [Finset.sum_pi_single', ha], fun i hi ↦ ?_⟩
    by_cases hia : i = a <;> simp_all
  · refine mem_compositionSimplex.mpr ⟨by simp [Finset.sum_pi_single', hb], fun i hi ↦ ?_⟩
    by_cases hib : i = b <;> simp_all
  · intro heq; have haq := congr_fun heq a; simp [hab] at haq; omega

/-- The multinomial coefficient $q! / \prod_{i \in s} k_i!$ over a finite support $s$. -/
def multinomialCoeff {ι : Type*} (s : Finset ι) (k : ι → ℕ) : ℕ := Nat.multinomial s k

/-- Definitional equality for `AnalyticNumberTheory.multinomialCoeff`. -/
theorem multinomialCoeff_def {ι : Type*} (s : Finset ι) (k : ι → ℕ) :
    multinomialCoeff s k = Nat.multinomial s k := rfl

/-- Positivity of `AnalyticNumberTheory.multinomialCoeff`. -/
theorem multinomialCoeff_pos {ι : Type*} (s : Finset ι) (k : ι → ℕ) :
    0 < multinomialCoeff s k := Nat.multinomial_pos s k

/-- Upper bound `multinomialCoeff s k ≤ q.factorial` when `∑ i ∈ s, k i = q`. -/
theorem multinomialCoeff_le_factorial {ι : Type*} {s : Finset ι} {k : ι → ℕ} {q : ℕ}
    (hk : ∑ i ∈ s, k i = q) : multinomialCoeff s k ≤ q.factorial := by
  calc multinomialCoeff s k
      ≤ (∏ i ∈ s, (k i).factorial) * multinomialCoeff s k :=
        Nat.le_mul_of_pos_left _ (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _)
    _ = q.factorial := by rw [multinomialCoeff_def, Nat.multinomial_spec, hk]

/-- Multinomial expansion of $(\sum_{i \in s} f(i))^q$ over `compositionSimplex s q`. -/
theorem sum_multinomialCoeff_mul_prod {ι R : Type*} [DecidableEq ι] [CommSemiring R]
    (s : Finset ι) (f : ι → R) (q : ℕ) :
    (∑ i ∈ s, f i) ^ q =
      ∑ k ∈ compositionSimplex s q, (multinomialCoeff s k : R) * ∏ i ∈ s, f i ^ k i :=
  Finset.sum_pow_eq_sum_piAntidiag s f q

/-- Sum of multinomial coefficients over `compositionSimplex s q`: $\sum \binom{q}{k} = |s|^q$. -/
theorem sum_compositionSimplex_eq_pow {ι : Type*} [DecidableEq ι] (s : Finset ι) (q : ℕ) :
    ∑ k ∈ compositionSimplex s q, multinomialCoeff s k = s.card ^ q := by
  simpa using (sum_multinomialCoeff_mul_prod s (fun _ ↦ (1 : ℕ)) q).symm

/-- Weighted diagonal multinomial sum bound for nonnegative real weights. -/
theorem sum_sq_multinomialCoeff_mul_prod_le {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {q : ℕ} {a : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∑ k ∈ compositionSimplex s q, (multinomialCoeff s k : ℝ) ^ 2 * ∏ i ∈ s, a i ^ k i ≤
      (q.factorial : ℝ) * (∑ i ∈ s, a i) ^ q := by
  calc
    ∑ k ∈ compositionSimplex s q, (multinomialCoeff s k : ℝ) ^ 2 * ∏ i ∈ s, a i ^ k i
        ≤ ∑ k ∈ compositionSimplex s q,
            (q.factorial : ℝ) * ((multinomialCoeff s k : ℝ) * ∏ i ∈ s, a i ^ k i) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hle : (multinomialCoeff s k : ℝ) ≤ (q.factorial : ℝ) :=
            Nat.cast_le.mpr (multinomialCoeff_le_factorial (mem_compositionSimplex.mp hk).1)
          have hprod_nn : 0 ≤ ∏ i ∈ s, a i ^ k i :=
            Finset.prod_nonneg fun i hi ↦ pow_nonneg (ha i hi) _
          have hm_nn : (0 : ℝ) ≤ (multinomialCoeff s k : ℝ) := Nat.cast_nonneg _
          rw [sq, mul_assoc]; gcongr
    _ = (q.factorial : ℝ) *
          ∑ k ∈ compositionSimplex s q,
            (multinomialCoeff s k : ℝ) * ∏ i ∈ s, a i ^ k i := by rw [← Finset.mul_sum]
    _ = (q.factorial : ℝ) * (∑ i ∈ s, a i) ^ q := by rw [← sum_multinomialCoeff_mul_prod]

/-- Diagonal multinomial $L^2$ norm bound on `AnalyticNumberTheory.compositionSimplex s q`. -/
theorem sum_sq_norm_multinomial_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (q : ℕ)
    (c : ι → ℂ) :
    ∑ k ∈ compositionSimplex s q,
        ((multinomialCoeff s k : ℝ) * ‖∏ i ∈ s, c i ^ k i‖) ^ 2 ≤
      (q.factorial : ℝ) * (∑ i ∈ s, ‖c i‖ ^ 2) ^ q := by
  have hterm : ∀ k : ι → ℕ,
      ((multinomialCoeff s k : ℝ) * ‖∏ i ∈ s, c i ^ k i‖) ^ 2 =
        (multinomialCoeff s k : ℝ) ^ 2 * ∏ i ∈ s, (‖c i‖ ^ 2) ^ k i := fun k ↦ by
    rw [mul_pow, norm_prod, ← Finset.prod_pow]
    congr 1; exact Finset.prod_congr rfl fun i _ ↦ by rw [norm_pow, pow_right_comm]
  simp_rw [hterm]
  exact sum_sq_multinomialCoeff_mul_prod_le fun _ _ ↦ sq_nonneg _

/-! ### Linear Combinations and Spacing Coefficient -/

/-- The real linear combination $\sum_{i \in s} k_i \varphi_i$ of frequencies $\varphi$. -/
def linearCombo {ι : Type*} (s : Finset ι) (φ : ι → ℝ) (k : ι → ℕ) : ℝ :=
  ∑ i ∈ s, (k i : ℝ) * φ i

/-- Definitional equality for `AnalyticNumberTheory.linearCombo`. -/
theorem linearCombo_def {ι : Type*} (s : Finset ι) (φ : ι → ℝ) (k : ι → ℕ) :
    linearCombo s φ k = ∑ i ∈ s, (k i : ℝ) * φ i := rfl

/-- At multiplicity $0$, `AnalyticNumberTheory.linearCombo` vanishes. -/
@[simp, grind =]
theorem linearCombo_zero {ι : Type*} (s : Finset ι) (φ : ι → ℝ) :
    linearCombo s φ 0 = 0 := by simp [linearCombo]

/-- On an empty support, `AnalyticNumberTheory.linearCombo` vanishes. -/
@[simp, grind =]
theorem linearCombo_empty {ι : Type*} (φ : ι → ℝ) (k : ι → ℕ) :
    linearCombo ∅ φ k = 0 := by simp [linearCombo]

/-- Negating the frequency vector negates `AnalyticNumberTheory.linearCombo`. -/
@[simp, grind =]
theorem linearCombo_neg {ι : Type*} (s : Finset ι) (φ : ι → ℝ) (k : ι → ℕ) :
    linearCombo s (-φ) k = -linearCombo s φ k := by simp [linearCombo, Finset.sum_neg_distrib]

/-- Evaluation of `AnalyticNumberTheory.linearCombo` on `Pi.single i q` when $i \in s$. -/
theorem linearCombo_single {ι : Type*} [DecidableEq ι] {s : Finset ι} {i : ι} (hi : i ∈ s)
    (φ : ι → ℝ) (q : ℕ) : linearCombo s φ (Pi.single i q) = (q : ℝ) * φ i := by
  rw [linearCombo_def, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro hni; exact absurd hi hni

/-- Guarded minimum pairwise separation on `offDiagCompositionSimplex s q`, guarded to $0$ when
empty. -/
noncomputable def linearSpacingCoeff {ι : Type*} [DecidableEq ι] (s : Finset ι) (φ : ι → ℝ)
    (q : ℕ) : ℝ :=
  if h : (offDiagCompositionSimplex s q).Nonempty then
    (offDiagCompositionSimplex s q).inf' h fun p ↦ |linearCombo s φ p.1 - linearCombo s φ p.2|
  else 0

/-- Definitional equality for `AnalyticNumberTheory.linearSpacingCoeff`. -/
theorem linearSpacingCoeff_def {ι : Type*} [DecidableEq ι] (s : Finset ι) (φ : ι → ℝ)
    (q : ℕ) :
    linearSpacingCoeff s φ q =
      if h : (offDiagCompositionSimplex s q).Nonempty then
        (offDiagCompositionSimplex s q).inf' h fun p ↦
          |linearCombo s φ p.1 - linearCombo s φ p.2|
      else 0 := rfl

/-- When `offDiagCompositionSimplex s q = ∅`, `linearSpacingCoeff s φ q = 0`. -/
theorem linearSpacingCoeff_eq_zero_of_empty {ι : Type*} [DecidableEq ι] {s : Finset ι} {q : ℕ}
    (h : offDiagCompositionSimplex s q = ∅) (φ : ι → ℝ) : linearSpacingCoeff s φ q = 0 := by
  rw [linearSpacingCoeff_def]; split_ifs with hne
  · exact absurd hne (Finset.not_nonempty_iff_eq_empty.mpr h)
  · rfl

/-- Nonnegativity of `AnalyticNumberTheory.linearSpacingCoeff`. -/
theorem linearSpacingCoeff_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι) (φ : ι → ℝ)
    (q : ℕ) : 0 ≤ linearSpacingCoeff s φ q := by
  rw [linearSpacingCoeff_def]; split_ifs with h
  · exact Finset.le_inf' h _ fun _ _ ↦ abs_nonneg _
  · exact le_rfl

/-- Negating the frequency vector leaves `AnalyticNumberTheory.linearSpacingCoeff` unchanged. -/
@[simp, grind =]
theorem linearSpacingCoeff_neg {ι : Type*} [DecidableEq ι] (s : Finset ι) (φ : ι → ℝ)
    (q : ℕ) : linearSpacingCoeff s (-φ) q = linearSpacingCoeff s φ q := by
  rw [linearSpacingCoeff_def, linearSpacingCoeff_def]; split_ifs with h
  · refine Finset.inf'_congr h rfl fun p _ ↦ ?_
    rw [linearCombo_neg, linearCombo_neg, neg_sub_neg, abs_sub_comm]
  · rfl

/-- Pairwise separation bound: for distinct $k, \ell \in E_q(s)$,
`linearSpacingCoeff s φ q ≤ |linearCombo s φ k - linearCombo s φ ℓ|`. -/
theorem linearSpacingCoeff_le_abs_sub {ι : Type*} [DecidableEq ι] {s : Finset ι} {q : ℕ}
    (φ : ι → ℝ) {k ℓ : ι → ℕ} (hk : k ∈ compositionSimplex s q)
    (hℓ : ℓ ∈ compositionSimplex s q) (hne : k ≠ ℓ) :
    linearSpacingCoeff s φ q ≤ |linearCombo s φ k - linearCombo s φ ℓ| := by
  have hmem : (k, ℓ) ∈ offDiagCompositionSimplex s q :=
    mem_offDiagCompositionSimplex.mpr ⟨hk, hℓ, hne⟩
  rw [linearSpacingCoeff_def]; split_ifs with hne_set
  · exact Finset.inf'_le _ hmem
  · exact absurd ⟨(k, ℓ), hmem⟩ hne_set

/-- Equivalence characterizing lower bounds on `AnalyticNumberTheory.linearSpacingCoeff` when
`offDiagCompositionSimplex s q` is nonempty. -/
theorem le_linearSpacingCoeff_iff {ι : Type*} [DecidableEq ι] {s : Finset ι} {q : ℕ}
    (h : (offDiagCompositionSimplex s q).Nonempty) {φ : ι → ℝ} {δ : ℝ} :
    δ ≤ linearSpacingCoeff s φ q ↔
      ∀ k ∈ compositionSimplex s q, ∀ ℓ ∈ compositionSimplex s q, k ≠ ℓ →
        δ ≤ |linearCombo s φ k - linearCombo s φ ℓ| := by
  rw [linearSpacingCoeff_def]; split_ifs; rw [Finset.le_inf'_iff]
  refine ⟨fun hf k hk ℓ hℓ hkl ↦
      hf (k, ℓ) (mem_offDiagCompositionSimplex.mpr ⟨hk, hℓ, hkl⟩),
    fun hf p hp ↦ ?_⟩
  rcases mem_offDiagCompositionSimplex.mp hp with ⟨hk, hℓ, hkl⟩
  exact hf p.1 hk p.2 hℓ hkl

/-- Lower bound criterion for `AnalyticNumberTheory.linearSpacingCoeff` when
`offDiagCompositionSimplex s q` is nonempty. -/
theorem le_linearSpacingCoeff_of_forall {ι : Type*} [DecidableEq ι] {s : Finset ι} {q : ℕ}
    (h : (offDiagCompositionSimplex s q).Nonempty) {φ : ι → ℝ} {δ : ℝ}
    (hsep : ∀ k ∈ compositionSimplex s q, ∀ ℓ ∈ compositionSimplex s q, k ≠ ℓ →
      δ ≤ |linearCombo s φ k - linearCombo s φ ℓ|) : δ ≤ linearSpacingCoeff s φ q :=
  (le_linearSpacingCoeff_iff h).mpr hsep

/-- Positivity of `linearSpacingCoeff` whenever `linearCombo s φ` is injective on
`compositionSimplex s q` and `offDiagCompositionSimplex s q` is nonempty. -/
theorem linearSpacingCoeff_pos_of_injOn {ι : Type*} [DecidableEq ι] {s : Finset ι} {q : ℕ}
    (hne : (offDiagCompositionSimplex s q).Nonempty) {φ : ι → ℝ}
    (hinj : Set.InjOn (linearCombo s φ) (compositionSimplex s q)) :
    0 < linearSpacingCoeff s φ q := by
  rw [linearSpacingCoeff_def]; split_ifs; rw [Finset.lt_inf'_iff]
  rintro ⟨k, ℓ⟩ hmem; rcases mem_offDiagCompositionSimplex.mp hmem with ⟨hk, hℓ, hkl⟩
  exact abs_sub_pos.mpr fun heq ↦ hkl (hinj hk hℓ heq)

/-- Bridge to `AnalyticNumberTheory.IsWellSpaced`: whenever `0 < linearSpacingCoeff s φ q`, the
restriction of `linearCombo s φ` to `compositionSimplex s q` is well-spaced. -/
theorem isWellSpaced_linearCombo {ι : Type*} [DecidableEq ι] {s : Finset ι} {q : ℕ}
    {φ : ι → ℝ} (hξ : 0 < linearSpacingCoeff s φ q) :
    IsWellSpaced (fun k : compositionSimplex s q ↦ linearCombo s φ k.val)
      (linearSpacingCoeff s φ q) :=
  ⟨hξ, fun k ℓ hne ↦
    linearSpacingCoeff_le_abs_sub φ k.property ℓ.property (Subtype.coe_ne_coe.mpr hne)⟩

/-! ### Exponential Polynomials and $2q$-th Moment Inequality -/

/-- Finite-set exponential polynomial $P(\theta) = \sum_{i \in s} c_i e^{i\theta\varphi_i}$. -/
noncomputable def expPoly {ι : Type*} (s : Finset ι) (c : ι → ℂ) (φ : ι → ℝ) (θ : ℝ) :
    ℂ :=
  ∑ i ∈ s, c i * Complex.exp (Complex.I * (θ : ℂ) * (φ i : ℂ))

/-- Definitional equality for `AnalyticNumberTheory.expPoly`. -/
theorem expPoly_def {ι : Type*} (s : Finset ι) (c : ι → ℂ) (φ : ι → ℝ) (θ : ℝ) :
    expPoly s c φ θ = ∑ i ∈ s, c i * Complex.exp (Complex.I * (θ : ℂ) * (φ i : ℂ)) :=
  rfl

/-- On an empty support, `AnalyticNumberTheory.expPoly` vanishes. -/
@[simp, grind =]
theorem expPoly_empty {ι : Type*} (c : ι → ℂ) (φ : ι → ℝ) (θ : ℝ) :
    expPoly ∅ c φ θ = 0 := by simp [expPoly]

/-- At $\theta = 0$, `AnalyticNumberTheory.expPoly` equals $\sum_{i \in s} c_i$. -/
@[simp, grind =]
theorem expPoly_zero_right {ι : Type*} (s : Finset ι) (c : ι → ℂ) (φ : ι → ℝ) :
    expPoly s c φ 0 = ∑ i ∈ s, c i := by simp [expPoly]

/-- With zero coefficients, `AnalyticNumberTheory.expPoly` vanishes. -/
@[simp, grind =]
theorem expPoly_zero_left {ι : Type*} (s : Finset ι) (φ : ι → ℝ) (θ : ℝ) :
    expPoly s 0 φ θ = 0 := by simp [expPoly]

/-- Negating the frequency vector corresponds to negating $\theta$ in `expPoly`. -/
theorem expPoly_neg_freq {ι : Type*} (s : Finset ι) (c : ι → ℂ) (φ : ι → ℝ) (θ : ℝ) :
    expPoly s c (-φ) θ = expPoly s c φ (-θ) :=
  Finset.sum_congr rfl fun _ _ ↦ by congr 2; simp [mul_assoc]

/-- Continuity of `θ ↦ expPoly s c φ θ` on `ℝ`. -/
@[fun_prop]
theorem continuous_expPoly {ι : Type*} (s : Finset ι) (c : ι → ℂ) (φ : ι → ℝ) :
    Continuous (expPoly s c φ) := by
  rw [show expPoly s c φ =
      fun θ : ℝ ↦ ∑ i ∈ s, c i * Complex.exp (Complex.I * (θ : ℂ) * (φ i : ℂ))
    from funext (expPoly_def s c φ)]
  fun_prop

private lemma prod_exp_I_mul_pow_eq {ι : Type*} (s : Finset ι) (φ : ι → ℝ) (θ : ℝ)
    (k : ι → ℕ) :
    (∏ i ∈ s, Complex.exp (Complex.I * (θ : ℂ) * (φ i : ℂ)) ^ k i) =
      Complex.exp (Complex.I * (θ : ℂ) * (linearCombo s φ k : ℂ)) := by
  rw [Finset.prod_congr rfl fun i _ ↦ (Complex.exp_natCast_mul (k i) _).symm, ← Complex.exp_sum,
    linearCombo_def]
  congr 1; push_cast; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Multinomial expansion of `(expPoly s c φ θ) ^ q` over `compositionSimplex s q`. -/
theorem expPoly_pow_eq_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (c : ι → ℂ)
    (φ : ι → ℝ) (q : ℕ) (θ : ℝ) :
    expPoly s c φ θ ^ q =
      ∑ k ∈ compositionSimplex s q,
        (multinomialCoeff s k : ℂ) * (∏ i ∈ s, c i ^ k i) *
          Complex.exp (Complex.I * (θ : ℂ) * (linearCombo s φ k : ℂ)) := by
  rw [expPoly_def, sum_multinomialCoeff_mul_prod]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp_rw [mul_pow, Finset.prod_mul_distrib, prod_exp_I_mul_pow_eq, mul_assoc]

private lemma intervalIntegral_exp_I_mul_of_ne_zero {ω : ℝ} (hω : ω ≠ 0) (a b : ℝ) :
    (∫ θ in a..b, Complex.exp (Complex.I * (θ : ℂ) * (ω : ℂ))) =
      (Complex.exp (Complex.I * (b : ℂ) * (ω : ℂ)) -
        Complex.exp (Complex.I * (a : ℂ) * (ω : ℂ))) / (Complex.I * (ω : ℂ)) := by
  have hIω : Complex.I * (ω : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
  have hderiv : ∀ θ ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) /
          (Complex.I * (ω : ℂ)))
        (Complex.exp (Complex.I * (θ : ℂ) * (ω : ℂ))) θ := fun θ _ ↦ by
    have h0 : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 θ := by
      simpa using (hasDerivAt_id θ).ofReal_comp
    have h1 : HasDerivAt (fun x : ℝ ↦ Complex.I * (x : ℂ) * (ω : ℂ))
        (Complex.I * (ω : ℂ)) θ := by
      simpa using (h0.const_mul Complex.I).mul_const (ω : ℂ)
    convert h1.cexp.div_const (Complex.I * (ω : ℂ)) using 1
    exact (mul_div_cancel_right₀ _ hIω).symm
  have hint : IntervalIntegrable (fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ) * (ω : ℂ)))
      MeasureTheory.volume a b := (by fun_prop : Continuous _).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, sub_div]

private lemma exp_I_mul_mul_star (A B : ℂ) (x y θ : ℝ) :
    (A * Complex.exp (Complex.I * (θ : ℂ) * (x : ℂ))) *
        star (B * Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ))) =
      A * star B * Complex.exp (Complex.I * (θ : ℂ) * ((x - y : ℝ) : ℂ)) := by
  change (A * Complex.exp (Complex.I * (θ : ℂ) * (x : ℂ))) *
      starRingEnd ℂ (B * Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ))) = _
  rw [map_mul, ← Complex.exp_conj]
  have hconj : starRingEnd ℂ (Complex.I * (θ : ℂ) * (y : ℂ)) =
      -Complex.I * (θ : ℂ) * (y : ℂ) := by simp
  rw [hconj, show (A * Complex.exp (Complex.I * (θ : ℂ) * (x : ℂ))) *
      (starRingEnd ℂ B * Complex.exp (-Complex.I * (θ : ℂ) * (y : ℂ))) =
      A * starRingEnd ℂ B * (Complex.exp (Complex.I * (θ : ℂ) * (x : ℂ)) *
        Complex.exp (-Complex.I * (θ : ℂ) * (y : ℂ))) by ring, ← Complex.exp_add]
  congr 2; push_cast; ring

private noncomputable def offDiagHilbertSum {ι : Type*} [DecidableEq ι] (s : Finset ι) (q : ℕ)
    (φ : ι → ℝ) (A : (ι → ℕ) → ℂ) (t : ℝ) : ℂ :=
  ∑ p ∈ offDiagCompositionSimplex s q,
    (A p.1 * Complex.exp (Complex.I * (t : ℂ) * (linearCombo s φ p.1 : ℂ))) *
      star (A p.2 * Complex.exp (Complex.I * (t : ℂ) * (linearCombo s φ p.2 : ℂ))) /
      ((linearCombo s φ p.1 : ℂ) - (linearCombo s φ p.2 : ℂ))

private lemma norm_offDiagHilbertSum_le {ι : Type*} [DecidableEq ι] {s : Finset ι} {q : ℕ}
    {φ : ι → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ k ∈ compositionSimplex s q, ∀ ℓ ∈ compositionSimplex s q, k ≠ ℓ →
      δ ≤ |linearCombo s φ k - linearCombo s φ ℓ|)
    (A : (ι → ℕ) → ℂ) (t : ℝ) :
    ‖offDiagHilbertSum s q φ A t‖ ≤
      (Real.pi / δ) * ∑ k ∈ compositionSimplex s q, ‖A k‖ ^ 2 := by
  classical
  let S := compositionSimplex s q
  let f : S → ℝ := fun k ↦ linearCombo s φ k.val
  let u : S → ℂ := fun k ↦
    A k.val * Complex.exp (Complex.I * (t : ℂ) * (linearCombo s φ k.val : ℂ))
  have hf_ws : IsWellSpaced f δ :=
    ⟨hδ, fun k ℓ hne ↦ hsep k.val k.property ℓ.val ℓ.property (Subtype.coe_ne_coe.mpr hne)⟩
  have hhilb := norm_sum_hilbert_complex_conj_le hf_ws u u
  have hsum_u : ∑ k : S, ‖u k‖ ^ 2 = ∑ k ∈ S, ‖A k‖ ^ 2 := by
    have hnorm_u : ∀ k : S, ‖u k‖ = ‖A k.val‖ := fun k ↦ by
      dsimp [u]
      rw [norm_mul, show Complex.I * (t : ℂ) * (linearCombo s φ k.val : ℂ) =
        ((t * linearCombo s φ k.val : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    simp_rw [hnorm_u]; exact Finset.sum_coe_sort S (fun k ↦ ‖A k‖ ^ 2)
  let F : (ι → ℕ) × (ι → ℕ) → ℂ := fun p ↦ if h : p.1 ∈ S ∧ p.2 ∈ S then
    u ⟨p.1, h.1⟩ * star (u ⟨p.2, h.2⟩) * (hilbertKernel f ⟨p.1, h.1⟩ ⟨p.2, h.2⟩ : ℂ) else 0
  have hdiag_zero : ∑ p ∈ S.diag, F p = 0 := Finset.sum_eq_zero fun p hp ↦ by
    obtain ⟨_, heq⟩ := Finset.mem_diag.mp hp
    dsimp [F]; split_ifs with hmem
    · rw [show (⟨p.1, hmem.1⟩ : S) = ⟨p.2, hmem.2⟩ from Subtype.ext heq,
        hilbertKernel_self, Complex.ofReal_zero, mul_zero]
    · rfl
  have hoff_eq : offDiagHilbertSum s q φ A t = ∑ p ∈ S.offDiag, F p := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    obtain ⟨hp1, hp2, hne⟩ := Finset.mem_offDiag.mp hp
    dsimp [F]; split_ifs with hmem
    · rw [hilbertKernel_of_ne f (Subtype.coe_ne_coe.mp hne), Complex.ofReal_inv,
        Complex.ofReal_sub, div_eq_mul_inv]
    · exact absurd ⟨hp1, hp2⟩ hmem
  have hsum_eq : offDiagHilbertSum s q φ A t =
      ∑ k : S, ∑ ℓ : S, u k * star (u ℓ) * (hilbertKernel f k ℓ : ℂ) := by
    rw [hoff_eq, ← zero_add (∑ p ∈ S.offDiag, F p), ← hdiag_zero,
      ← Finset.sum_union (Finset.disjoint_diag_offDiag S), Finset.diag_union_offDiag,
      Finset.sum_product, ← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    dsimp [F]; split_ifs with hmem
    · rfl
    · exact absurd ⟨k.property, ℓ.property⟩ hmem
  rw [hsum_eq]; refine hhilb.trans_eq ?_
  rw [hsum_u, ← Real.sqrt_eq_rpow, mul_assoc,
    Real.mul_self_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

/-- **Montgomery–Vaughan $2q$-th moment inequality (interval integral form)**: for finite $s$,
$a \le b$, $\delta > 0$, and $\delta$-separated linear combinations on `compositionSimplex s q`,
$$\int_a^b \|P(\theta)\|^{2q}\,d\theta \le
  \Big((b - a) + \frac{2\pi}{\delta}\Big)\, q! \Big(\sum_{i \in s} \|c_i\|^2\Big)^q.$$ -/
theorem intervalIntegral_norm_expPoly_pow_two_mul_le {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {q : ℕ} {c : ι → ℂ} {φ : ι → ℝ} {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (hsep : ∀ k ∈ compositionSimplex s q, ∀ ℓ ∈ compositionSimplex s q, k ≠ ℓ →
      δ ≤ |linearCombo s φ k - linearCombo s φ ℓ|) :
    ∫ θ in a..b, ‖expPoly s c φ θ‖ ^ (2 * q) ≤
      ((b - a) + 2 * Real.pi / δ) * (q.factorial : ℝ) * (∑ i ∈ s, ‖c i‖ ^ 2) ^ q := by
  classical
  let S := compositionSimplex s q
  let A : (ι → ℕ) → ℂ := fun k ↦ (multinomialCoeff s k : ℂ) * ∏ i ∈ s, c i ^ k i
  let R : ℝ → ℂ := fun θ ↦ ∑ p ∈ offDiagCompositionSimplex s q, A p.1 * star (A p.2) *
    Complex.exp (Complex.I * (θ : ℂ) *
      ((linearCombo s φ p.1 - linearCombo s φ p.2 : ℝ) : ℂ))
  have hnorm2q : ∀ θ : ℝ, ((‖expPoly s c φ θ‖ ^ (2 * q) : ℝ) : ℂ) =
      (∑ k ∈ S, ((‖A k‖ ^ 2 : ℝ) : ℂ)) + R θ := fun θ ↦ by
    have h1 : ((‖expPoly s c φ θ‖ ^ (2 * q) : ℝ) : ℂ) =
        expPoly s c φ θ ^ q * star (expPoly s c φ θ ^ q) := by
      change ((‖expPoly s c φ θ‖ ^ (2 * q) : ℝ) : ℂ) =
        expPoly s c φ θ ^ q * starRingEnd ℂ (expPoly s c φ θ ^ q)
      rw [Complex.mul_conj', ← Complex.ofReal_pow, norm_pow, ← pow_mul, mul_comm q 2]
    rw [h1, expPoly_pow_eq_sum, star_sum, Finset.sum_mul]
    have hprod_eq :
        (∑ k ∈ S, (A k * Complex.exp (Complex.I * (θ : ℂ) * (linearCombo s φ k : ℂ))) *
            ∑ ℓ ∈ S, star (A ℓ * Complex.exp (Complex.I * (θ : ℂ) *
              (linearCombo s φ ℓ : ℂ)))) =
          ∑ p ∈ S ×ˢ S, A p.1 * star (A p.2) * Complex.exp (Complex.I * (θ : ℂ) *
            ((linearCombo s φ p.1 - linearCombo s φ p.2 : ℝ) : ℂ)) := by
      rw [Finset.sum_product]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ℓ _ ↦ exp_I_mul_mul_star (A k) (A ℓ) _ _ θ
    rw [hprod_eq, ← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag S)]
    congr 1; rw [Finset.diag, Finset.sum_map]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change A k * starRingEnd ℂ (A k) * _ = _; simp [Complex.mul_conj', ← Complex.ofReal_pow]
  have hR_int : ∀ p ∈ offDiagCompositionSimplex s q, IntervalIntegrable (fun θ : ℝ ↦
      A p.1 * star (A p.2) * Complex.exp (Complex.I * (θ : ℂ) *
        ((linearCombo s φ p.1 - linearCombo s φ p.2 : ℝ) : ℂ))) MeasureTheory.volume a b :=
    fun p _ ↦ (by fun_prop : Continuous _).intervalIntegrable a b
  have hint_eval : (∫ θ in a..b, ((‖expPoly s c φ θ‖ ^ (2 * q) : ℝ) : ℂ)) =
      ((b - a : ℝ) : ℂ) * (∑ k ∈ S, ((‖A k‖ ^ 2 : ℝ) : ℂ)) +
        (Complex.I)⁻¹ * (offDiagHilbertSum s q φ A b - offDiagHilbertSum s q φ A a) := by
    simp_rw [hnorm2q]
    have hR_sum_int : IntervalIntegrable R MeasureTheory.volume a b :=
      (by fun_prop : Continuous R).intervalIntegrable a b
    rw [intervalIntegral.integral_add intervalIntegrable_const hR_sum_int,
      intervalIntegral.integral_const, Complex.real_smul]
    congr 1
    change (∫ θ in a..b, ∑ p ∈ offDiagCompositionSimplex s q, A p.1 * star (A p.2) *
      Complex.exp (Complex.I * (θ : ℂ) *
        ((linearCombo s φ p.1 - linearCombo s φ p.2 : ℝ) : ℂ))) = _
    rw [intervalIntegral.integral_finsetSum hR_int, offDiagHilbertSum, offDiagHilbertSum,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rcases mem_offDiagCompositionSimplex.mp hp with ⟨hp1, hp2, hne⟩
    have hdiff_ne : linearCombo s φ p.1 - linearCombo s φ p.2 ≠ 0 :=
      sub_ne_zero.mpr (abs_sub_pos.mp (lt_of_lt_of_le hδ (hsep p.1 hp1 p.2 hp2 hne)))
    rw [intervalIntegral.integral_const_mul, intervalIntegral_exp_I_mul_of_ne_zero hdiff_ne a b,
      exp_I_mul_mul_star (A p.1) (A p.2) _ _ b, exp_I_mul_mul_star (A p.1) (A p.2) _ _ a,
      Complex.ofReal_sub]
    set D : ℂ := (linearCombo s φ p.1 : ℂ) - (linearCombo s φ p.2 : ℂ)
    set Eb : ℂ := Complex.exp (Complex.I * (b : ℂ) * D)
    set Ea : ℂ := Complex.exp (Complex.I * (a : ℂ) * D)
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
  have hint_nn : 0 ≤ ∫ θ in a..b, ‖expPoly s c φ θ‖ ^ (2 * q) :=
    intervalIntegral.integral_nonneg hab fun _ _ ↦ pow_nonneg (norm_nonneg _) _
  have hdiag_norm : ‖((b - a : ℝ) : ℂ) * ∑ k ∈ S, ((‖A k‖ ^ 2 : ℝ) : ℂ)‖ =
      (b - a) * ∑ k ∈ S, ‖A k‖ ^ 2 := by
    rw [← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg
      (mul_nonneg (sub_nonneg.mpr hab) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
  have hdiag_le : ∑ k ∈ S, ‖A k‖ ^ 2 ≤
      (q.factorial : ℝ) * (∑ i ∈ s, ‖c i‖ ^ 2) ^ q := by
    have heq : ∀ k : ι → ℕ, ‖A k‖ ^ 2 =
        ((multinomialCoeff s k : ℝ) * ‖∏ i ∈ s, c i ^ k i‖) ^ 2 := fun k ↦ by
      dsimp [A]; rw [norm_mul, Complex.norm_natCast]
    simp_rw [heq]; exact sum_sq_norm_multinomial_prod_le s q c
  have hb_le := norm_offDiagHilbertSum_le hδ hsep A b
  have ha_le := norm_offDiagHilbertSum_le hδ hsep A a
  have htri1 := norm_add_le (((b - a : ℝ) : ℂ) * ∑ k ∈ S, ((‖A k‖ ^ 2 : ℝ) : ℂ))
    ((Complex.I)⁻¹ * (offDiagHilbertSum s q φ A b - offDiagHilbertSum s q φ A a))
  rw [hdiag_norm, norm_mul, norm_inv, Complex.norm_I, inv_one, one_mul] at htri1
  have htri2 := norm_sub_le (offDiagHilbertSum s q φ A b) (offDiagHilbertSum s q φ A a)
  have hfac_nn : 0 ≤ (b - a) + 2 * Real.pi / δ :=
    add_nonneg (sub_nonneg.mpr hab) (div_nonneg (by positivity) hδ.le)
  calc
    ∫ θ in a..b, ‖expPoly s c φ θ‖ ^ (2 * q)
        = ‖∫ θ in a..b, ((‖expPoly s c φ θ‖ ^ (2 * q) : ℝ) : ℂ)‖ := by
          rw [intervalIntegral.integral_ofReal, Complex.norm_real, Real.norm_of_nonneg hint_nn]
    _ = ‖((b - a : ℝ) : ℂ) * ∑ k ∈ S, ((‖A k‖ ^ 2 : ℝ) : ℂ) +
          (Complex.I)⁻¹ * (offDiagHilbertSum s q φ A b - offDiagHilbertSum s q φ A a)‖ := by
          rw [hint_eval]
    _ ≤ (b - a) * ∑ k ∈ S, ‖A k‖ ^ 2 +
          ((Real.pi / δ) * ∑ k ∈ S, ‖A k‖ ^ 2 +
            (Real.pi / δ) * ∑ k ∈ S, ‖A k‖ ^ 2) := by linarith
    _ = ((b - a) + 2 * Real.pi / δ) * ∑ k ∈ S, ‖A k‖ ^ 2 := by ring
    _ ≤ ((b - a) + 2 * Real.pi / δ) * ((q.factorial : ℝ) * (∑ i ∈ s, ‖c i‖ ^ 2) ^ q) :=
          mul_le_mul_of_nonneg_left hdiag_le hfac_nn
    _ = ((b - a) + 2 * Real.pi / δ) * (q.factorial : ℝ) *
          (∑ i ∈ s, ‖c i‖ ^ 2) ^ q := by ring

/-- **Montgomery–Vaughan $2q$-th moment inequality (`Set.Icc` form)**. -/
theorem integral_norm_expPoly_pow_two_mul_le {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {q : ℕ} {c : ι → ℂ} {φ : ι → ℝ} {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (hsep : ∀ k ∈ compositionSimplex s q, ∀ ℓ ∈ compositionSimplex s q, k ≠ ℓ →
      δ ≤ |linearCombo s φ k - linearCombo s φ ℓ|) :
    ∫ θ in Set.Icc a b, ‖expPoly s c φ θ‖ ^ (2 * q) ≤
      ((b - a) + 2 * Real.pi / δ) * (q.factorial : ℝ) * (∑ i ∈ s, ‖c i‖ ^ 2) ^ q := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  exact intervalIntegral_norm_expPoly_pow_two_mul_le hab hδ hsep

/-- Specialization of `integral_norm_expPoly_pow_two_mul_le` to `linearSpacingCoeff`. -/
theorem integral_norm_expPoly_pow_two_mul_le_of_pos_spacing {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {q : ℕ} {c : ι → ℂ} {φ : ι → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hξ : 0 < linearSpacingCoeff s φ q) :
    ∫ θ in Set.Icc a b, ‖expPoly s c φ θ‖ ^ (2 * q) ≤
      ((b - a) + 2 * Real.pi / linearSpacingCoeff s φ q) * (q.factorial : ℝ) *
        (∑ i ∈ s, ‖c i‖ ^ 2) ^ q :=
  integral_norm_expPoly_pow_two_mul_le hab hξ fun _ hk _ hℓ hne ↦
    linearSpacingCoeff_le_abs_sub φ hk hℓ hne

/-- Interval-integral specialization of `intervalIntegral_norm_expPoly_pow_two_mul_le`. -/
theorem intervalIntegral_norm_expPoly_pow_two_mul_le_of_pos_spacing {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {q : ℕ} {c : ι → ℂ} {φ : ι → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hξ : 0 < linearSpacingCoeff s φ q) :
    ∫ θ in a..b, ‖expPoly s c φ θ‖ ^ (2 * q) ≤
      ((b - a) + 2 * Real.pi / linearSpacingCoeff s φ q) * (q.factorial : ℝ) *
        (∑ i ∈ s, ‖c i‖ ^ 2) ^ q :=
  intervalIntegral_norm_expPoly_pow_two_mul_le hab hξ fun _ hk _ hℓ hne ↦
    linearSpacingCoeff_le_abs_sub φ hk hℓ hne

/-- Negated-frequency version of `AnalyticNumberTheory.integral_norm_expPoly_pow_two_mul_le`. -/
theorem integral_norm_expPoly_pow_two_mul_le_of_neg_freq {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {q : ℕ} {c : ι → ℂ} {φ : ι → ℝ} {a b δ : ℝ} (hab : a ≤ b)
    (hδ : 0 < δ)
    (hsep : ∀ k ∈ compositionSimplex s q, ∀ ℓ ∈ compositionSimplex s q, k ≠ ℓ →
      δ ≤ |linearCombo s φ k - linearCombo s φ ℓ|) :
    ∫ θ in Set.Icc a b, ‖expPoly s c (-φ) θ‖ ^ (2 * q) ≤
      ((b - a) + 2 * Real.pi / δ) * (q.factorial : ℝ) * (∑ i ∈ s, ‖c i‖ ^ 2) ^ q :=
  integral_norm_expPoly_pow_two_mul_le hab hδ fun k hk ℓ hℓ hne ↦ by
    rw [linearCombo_neg, linearCombo_neg, neg_sub_neg, abs_sub_comm]; exact hsep k hk ℓ hℓ hne

/-- Interval-integral negated-frequency version of `intervalIntegral_norm_expPoly_pow_two_mul_le`.
-/
theorem intervalIntegral_norm_expPoly_pow_two_mul_le_of_neg_freq {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {q : ℕ} {c : ι → ℂ} {φ : ι → ℝ} {a b δ : ℝ} (hab : a ≤ b)
    (hδ : 0 < δ)
    (hsep : ∀ k ∈ compositionSimplex s q, ∀ ℓ ∈ compositionSimplex s q, k ≠ ℓ →
      δ ≤ |linearCombo s φ k - linearCombo s φ ℓ|) :
    ∫ θ in a..b, ‖expPoly s c (-φ) θ‖ ^ (2 * q) ≤
      ((b - a) + 2 * Real.pi / δ) * (q.factorial : ℝ) * (∑ i ∈ s, ‖c i‖ ^ 2) ^ q :=
  intervalIntegral_norm_expPoly_pow_two_mul_le hab hδ fun k hk ℓ hℓ hne ↦ by
    rw [linearCombo_neg, linearCombo_neg, neg_sub_neg, abs_sub_comm]; exact hsep k hk ℓ hℓ hne

/-! ### Prime-Logarithm Linear Spacing and Prime Dirichlet Moment -/

private lemma linearCombo_log_eq_log_prod {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime)
    (k : ℕ → ℕ) :
    linearCombo s (fun p : ℕ ↦ Real.log (p : ℝ)) k =
      Real.log ((∏ p ∈ s, p ^ k p : ℕ) : ℝ) := by
  have hne : ∀ p ∈ s, ((p ^ k p : ℕ) : ℝ) ≠ 0 := fun p hp ↦
    Nat.cast_ne_zero.mpr (pow_ne_zero _ (hs p hp).ne_zero)
  rw [Nat.cast_prod, Real.log_prod hne, linearCombo_def]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [Nat.cast_pow, Real.log_pow]

/-- Injectivity of `linearCombo s (fun p ↦ Real.log p)` on `compositionSimplex s q` for any
finite prime set $s \subseteq \mathbb{N}$. -/
theorem injOn_linearCombo_log_of_prime {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (q : ℕ) :
    Set.InjOn (linearCombo s (fun p : ℕ ↦ Real.log (p : ℝ))) (compositionSimplex s q) := by
  intro k hk ℓ hℓ heq
  let A : ℕ := ∏ p ∈ s, p ^ k p
  let B : ℕ := ∏ p ∈ s, p ^ ℓ p
  have hA_pos : (0 : ℝ) < (A : ℝ) :=
    Nat.cast_pos.mpr (Finset.prod_pos fun p hp ↦ pow_pos (hs p hp).pos _)
  have hB_pos : (0 : ℝ) < (B : ℝ) :=
    Nat.cast_pos.mpr (Finset.prod_pos fun p hp ↦ pow_pos (hs p hp).pos _)
  have hlog : Real.log (A : ℝ) = Real.log (B : ℝ) := by
    rw [← linearCombo_log_eq_log_prod hs k, ← linearCombo_log_eq_log_prod hs ℓ, heq]
  have hAB : A = B := Nat.cast_injective (Real.log_injOn_pos hA_pos hB_pos hlog)
  have hfac_eval : ∀ (m : ℕ → ℕ) {p₀ : ℕ}, p₀ ∈ s →
      (∏ p ∈ s, p ^ m p).factorization p₀ = m p₀ := fun m p₀ hp₀ ↦ by
    rw [Nat.factorization_prod fun p hp ↦ pow_ne_zero _ (hs p hp).ne_zero,
      sum_apply]
    have hterm : ∑ p ∈ s, (p ^ m p).factorization p₀ =
        ∑ p ∈ s, if p₀ = p then m p else 0 := Finset.sum_congr rfl fun p hp ↦ by
      rw [Nat.factorization_pow, smul_apply, smul_eq_mul, (hs p hp).factorization,
        Finsupp.single_apply]
      split_ifs <;> simp
    rw [hterm, Finset.sum_ite_eq s p₀]; simp [hp₀]
  ext p; by_cases hp : p ∈ s
  · have hfa := congrArg (fun n ↦ n.factorization p) hAB
    dsimp [A, B] at hfa; rwa [hfac_eval k hp, hfac_eval ℓ hp] at hfa
  · rw [not_imp_comm.mp ((mem_compositionSimplex.mp hk).2 p) hp,
      not_imp_comm.mp ((mem_compositionSimplex.mp hℓ).2 p) hp]

private lemma one_div_pow_le_log_sub_of_lt {a b M q : ℕ} (hb_pos : 0 < b) (hba : b < a)
    (ha_le : a ≤ M ^ q) (hM_pos : 0 < M) :
    (1 : ℝ) / (M : ℝ) ^ q ≤ Real.log (a : ℝ) - Real.log (b : ℝ) := by
  have hb_real : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb_pos
  have ha_real : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (lt_trans hb_pos hba)
  have hMq_pos : (0 : ℝ) < (M : ℝ) ^ q := pow_pos (Nat.cast_pos.mpr hM_pos) q
  have ha_le_real : (a : ℝ) ≤ (M : ℝ) ^ q := by exact_mod_cast ha_le
  have hdiff_ge : (1 : ℝ) ≤ (a : ℝ) - (b : ℝ) := by
    have : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast (hba : b + 1 ≤ a)
    linarith
  have hsub_eq : 1 - ((a : ℝ) / (b : ℝ))⁻¹ = ((a : ℝ) - (b : ℝ)) / (a : ℝ) := by
    field_simp [ha_real.ne', hb_real.ne']
  calc
    (1 : ℝ) / (M : ℝ) ^ q ≤ (1 : ℝ) / (a : ℝ) := by
      rw [div_le_div_iff₀ hMq_pos ha_real]; linarith
    _ ≤ ((a : ℝ) - (b : ℝ)) / (a : ℝ) := div_le_div_of_nonneg_right hdiff_ge ha_real.le
    _ = 1 - ((a : ℝ) / (b : ℝ))⁻¹ := hsub_eq.symm
    _ ≤ Real.log ((a : ℝ) / (b : ℝ)) :=
      Real.one_sub_inv_le_log_of_pos (div_pos ha_real hb_real)
    _ = Real.log (a : ℝ) - Real.log (b : ℝ) := Real.log_div ha_real.ne' hb_real.ne'

/-- Pairwise prime-logarithm separation lower bound on any finite prime set $s \subseteq [1, M]$:
for distinct $k, \ell \in E_q(s)$, $|\langle k - \ell, \log \rangle| \ge M^{-q}$. -/
theorem one_div_pow_le_abs_linearCombo_log_sub {s : Finset ℕ} {q M : ℕ}
    (hs : ∀ p ∈ s, p.Prime) (hM : ∀ p ∈ s, p ≤ M) (hM_pos : 0 < M) {k ℓ : ℕ → ℕ}
    (hk : k ∈ compositionSimplex s q) (hℓ : ℓ ∈ compositionSimplex s q) (hne : k ≠ ℓ) :
    (1 : ℝ) / (M : ℝ) ^ q ≤
      |linearCombo s (fun p : ℕ ↦ Real.log (p : ℝ)) k -
        linearCombo s (fun p : ℕ ↦ Real.log (p : ℝ)) ℓ| := by
  let A : ℕ := ∏ p ∈ s, p ^ k p
  let B : ℕ := ∏ p ∈ s, p ^ ℓ p
  have hA_pos : 0 < A := Finset.prod_pos fun p hp ↦ pow_pos (hs p hp).pos _
  have hB_pos : 0 < B := Finset.prod_pos fun p hp ↦ pow_pos (hs p hp).pos _
  have h_le_Mq : ∀ {m : ℕ → ℕ}, m ∈ compositionSimplex s q → ∏ p ∈ s, p ^ m p ≤ M ^ q := by
    intro m hm; calc ∏ p ∈ s, p ^ m p ≤ ∏ p ∈ s, M ^ m p :=
        Finset.prod_le_prod fun p hp ↦ Nat.pow_le_pow_left (hM p hp) _
      _ = M ^ ∑ p ∈ s, m p := by rw [Finset.prod_pow_eq_pow_sum]
      _ = M ^ q := by rw [(mem_compositionSimplex.mp hm).1]
  have hAB : A ≠ B := fun heq ↦ hne (injOn_linearCombo_log_of_prime hs q hk hℓ <| by
    rw [linearCombo_log_eq_log_prod hs k, linearCombo_log_eq_log_prod hs ℓ]
    dsimp only [A, B] at heq; rw [heq])
  rw [linearCombo_log_eq_log_prod hs k, linearCombo_log_eq_log_prod hs ℓ]
  rcases lt_or_gt_of_ne hAB with hlt | hgt
  · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr
      (Real.log_lt_log (Nat.cast_pos.mpr hA_pos) (Nat.cast_lt.mpr hlt)))]
    exact one_div_pow_le_log_sub_of_lt hA_pos hlt (h_le_Mq hℓ) hM_pos
  · rw [abs_of_pos (sub_pos.mpr
      (Real.log_lt_log (Nat.cast_pos.mpr hB_pos) (Nat.cast_lt.mpr hgt)))]
    exact one_div_pow_le_log_sub_of_lt hB_pos hgt (h_le_Mq hk) hM_pos

/-- Prime-logarithm linear spacing lower bound: `1 / M ^ q ≤ linearSpacingCoeff s log q`. -/
theorem one_div_pow_le_linearSpacingCoeff_log {s : Finset ℕ} {q M : ℕ}
    (hs : ∀ p ∈ s, p.Prime) (hM : ∀ p ∈ s, p ≤ M) (hM_pos : 0 < M)
    (hne : (offDiagCompositionSimplex s q).Nonempty) :
    (1 : ℝ) / (M : ℝ) ^ q ≤ linearSpacingCoeff s (fun p : ℕ ↦ Real.log (p : ℝ)) q :=
  le_linearSpacingCoeff_of_forall hne fun _ hk _ hℓ hne_kl ↦
    one_div_pow_le_abs_linearCombo_log_sub hs hM hM_pos hk hℓ hne_kl

/-- Negated prime-logarithm linear spacing lower bound. -/
theorem one_div_pow_le_linearSpacingCoeff_neg_log {s : Finset ℕ} {q M : ℕ}
    (hs : ∀ p ∈ s, p.Prime) (hM : ∀ p ∈ s, p ≤ M) (hM_pos : 0 < M)
    (hne : (offDiagCompositionSimplex s q).Nonempty) :
    (1 : ℝ) / (M : ℝ) ^ q ≤ linearSpacingCoeff s (fun p : ℕ ↦ -Real.log (p : ℝ)) q := by
  rw [show (fun p : ℕ ↦ -Real.log (p : ℝ)) = -(fun p : ℕ ↦ Real.log (p : ℝ)) from rfl,
    linearSpacingCoeff_neg]
  exact one_div_pow_le_linearSpacingCoeff_log hs hM hM_pos hne

private lemma expPoly_neg_log_eq_sum_prime_cpow {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime)
    (c : ℕ → ℂ) (θ : ℝ) :
    expPoly s c (fun p : ℕ ↦ -Real.log (p : ℝ)) θ =
      ∑ p ∈ s, c p * (p : ℂ) ^ (-(Complex.I * (θ : ℂ))) := by
  rw [expPoly_def]; refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hs p hp).ne_zero
  rw [Complex.cpow_def_of_ne_zero hp_ne, ← Complex.natCast_log]; congr 2; push_cast; ring

/-- Unconditional $2q$-th moment inequality (`Set.Icc` form) for any prime Dirichlet polynomial
$\sum_{p \in s} c_p p^{-i\theta}$ over a finite prime set $s \subseteq [1, M]$. -/
theorem integral_norm_sum_prime_cpow_pow_two_mul_le {s : Finset ℕ} {q M : ℕ}
    (hs : ∀ p ∈ s, p.Prime) (hM : ∀ p ∈ s, p ≤ M) (hM_pos : 0 < M) (c : ℕ → ℂ)
    {a b : ℝ} (hab : a ≤ b) :
    ∫ θ in Set.Icc a b,
        ‖∑ p ∈ s, c p * (p : ℂ) ^ (-(Complex.I * (θ : ℂ)))‖ ^ (2 * q) ≤
      ((b - a) + 2 * Real.pi * (M : ℝ) ^ q) * (q.factorial : ℝ) *
        (∑ p ∈ s, ‖c p‖ ^ 2) ^ q := by
  have hcongr :
      (fun θ : ℝ ↦ ‖∑ p ∈ s, c p * (p : ℂ) ^ (-(Complex.I * (θ : ℂ)))‖ ^ (2 * q)) =
        fun θ : ℝ ↦ ‖expPoly s c (-fun p : ℕ ↦ Real.log (p : ℝ)) θ‖ ^ (2 * q) :=
    funext fun θ ↦ by rw [← expPoly_neg_log_eq_sum_prime_cpow hs c θ]; rfl
  have hMq_pos : (0 : ℝ) < (1 : ℝ) / (M : ℝ) ^ q := by positivity
  have hbound := integral_norm_expPoly_pow_two_mul_le_of_neg_freq (c := c) hab hMq_pos
    fun k hk ℓ hℓ hne ↦ one_div_pow_le_abs_linearCombo_log_sub hs hM hM_pos hk hℓ hne
  rw [hcongr]; simpa [div_div_eq_mul_div] using hbound

/-- Unconditional $2q$-th moment inequality (interval integral form) for any prime Dirichlet
polynomial $\sum_{p \in s} c_p p^{-i\theta}$ over a finite prime set $s \subseteq [1, M]$. -/
theorem intervalIntegral_norm_sum_prime_cpow_pow_two_mul_le {s : Finset ℕ} {q M : ℕ}
    (hs : ∀ p ∈ s, p.Prime) (hM : ∀ p ∈ s, p ≤ M) (hM_pos : 0 < M) (c : ℕ → ℂ)
    {a b : ℝ} (hab : a ≤ b) :
    ∫ θ in a..b, ‖∑ p ∈ s, c p * (p : ℂ) ^ (-(Complex.I * (θ : ℂ)))‖ ^ (2 * q) ≤
      ((b - a) + 2 * Real.pi * (M : ℝ) ^ q) * (q.factorial : ℝ) *
        (∑ p ∈ s, ‖c p‖ ^ 2) ^ q := by
  rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  exact integral_norm_sum_prime_cpow_pow_two_mul_le hs hM hM_pos c hab

/-! ### Concrete Non-Vacuity and Collision Witnesses -/

/-- Non-vacuity witness: on $s = \{2, 3\}$ at weight $q = 1$, the prime-logarithm spacing
coefficient equals $\log 3 - \log 2 > 0$. -/
theorem linearSpacingCoeff_pair_two_three_one :
    linearSpacingCoeff ({2, 3} : Finset ℕ) (fun p : ℕ ↦ Real.log (p : ℝ)) 1 =
      Real.log 3 - Real.log 2 ∧
      0 < linearSpacingCoeff ({2, 3} : Finset ℕ) (fun p : ℕ ↦ Real.log (p : ℝ)) 1 := by
  have hne : (offDiagCompositionSimplex ({2, 3} : Finset ℕ) 1).Nonempty :=
    offDiagCompositionSimplex_nonempty_of_two_le_card (by decide) le_rfl
  let k2 : ℕ → ℕ := Pi.single 2 1
  let k3 : ℕ → ℕ := Pi.single 3 1
  have hk2 : k2 ∈ compositionSimplex ({2, 3} : Finset ℕ) 1 :=
    mem_compositionSimplex_one.mpr ⟨2, by simp, rfl⟩
  have hk3 : k3 ∈ compositionSimplex ({2, 3} : Finset ℕ) 1 :=
    mem_compositionSimplex_one.mpr ⟨3, by simp, rfl⟩
  have hk23 : k2 ≠ k3 := fun heq ↦ by have h2 := congr_fun heq 2; simp [k2, k3] at h2
  have hval2 : linearCombo ({2, 3} : Finset ℕ) (fun p : ℕ ↦ Real.log (p : ℝ)) k2 =
      Real.log 2 :=
    (linearCombo_single (by simp : (2 : ℕ) ∈ ({2, 3} : Finset ℕ)) _ 1).trans (by simp)
  have hval3 : linearCombo ({2, 3} : Finset ℕ) (fun p : ℕ ↦ Real.log (p : ℝ)) k3 =
      Real.log 3 :=
    (linearCombo_single (by simp : (3 : ℕ) ∈ ({2, 3} : Finset ℕ)) _ 1).trans (by simp)
  have hlog_lt : Real.log (2 : ℝ) < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  have hle : linearSpacingCoeff ({2, 3} : Finset ℕ) (fun p : ℕ ↦ Real.log (p : ℝ)) 1 ≤
      Real.log 3 - Real.log 2 := by
    have h := linearSpacingCoeff_le_abs_sub (fun p : ℕ ↦ Real.log (p : ℝ)) hk2 hk3 hk23
    rwa [hval2, hval3, abs_sub_comm, abs_of_pos (sub_pos.mpr hlog_lt)] at h
  have hge : Real.log 3 - Real.log 2 ≤
      linearSpacingCoeff ({2, 3} : Finset ℕ) (fun p : ℕ ↦ Real.log (p : ℝ)) 1 := by
    refine le_linearSpacingCoeff_of_forall hne fun a ha b hb hab ↦ ?_
    rcases mem_compositionSimplex_one.mp ha with ⟨i, hi, rfl⟩
    rcases mem_compositionSimplex_one.mp hb with ⟨j, hj, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact absurd rfl hab
    · change Real.log 3 - Real.log 2 ≤ |linearCombo _ _ k2 - linearCombo _ _ k3|
      rw [hval2, hval3, abs_sub_comm, abs_of_pos (sub_pos.mpr hlog_lt)]
    · change Real.log 3 - Real.log 2 ≤ |linearCombo _ _ k3 - linearCombo _ _ k2|
      rw [hval2, hval3, abs_of_pos (sub_pos.mpr hlog_lt)]
    · exact absurd rfl hab
  have heq := le_antisymm hle hge
  exact ⟨heq, heq.symm ▸ sub_pos.mpr hlog_lt⟩

/-- Non-tautology witness: on any nontrivial type $\iota$, there exist a finite support $s$ with
`offDiagCompositionSimplex s 1` nonempty and colliding frequencies with `linearSpacingCoeff = 0`. -/
theorem exists_linearSpacingCoeff_eq_zero {ι : Type*} [Nontrivial ι] [DecidableEq ι] :
    ∃ (s : Finset ι) (φ : ι → ℝ),
      (offDiagCompositionSimplex s 1).Nonempty ∧ linearSpacingCoeff s φ 1 = 0 := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne ι
  refine ⟨{a, b}, fun _ ↦ (1 : ℝ),
    offDiagCompositionSimplex_nonempty_of_two_le_card
      (by simp [Finset.card_pair hab]) le_rfl, ?_⟩
  have hka : (Pi.single a 1 : ι → ℕ) ∈ compositionSimplex ({a, b} : Finset ι) 1 :=
    mem_compositionSimplex_one.mpr ⟨a, by simp, rfl⟩
  have hkb : (Pi.single b 1 : ι → ℕ) ∈ compositionSimplex ({a, b} : Finset ι) 1 :=
    mem_compositionSimplex_one.mpr ⟨b, by simp, rfl⟩
  have hne : (Pi.single a 1 : ι → ℕ) ≠ Pi.single b 1 := fun heq ↦ by
    have ha := congr_fun heq a; simp [hab] at ha
  have hle := linearSpacingCoeff_le_abs_sub (fun _ ↦ (1 : ℝ)) hka hkb hne
  rw [linearCombo_single (by simp : a ∈ ({a, b} : Finset ι)),
    linearCombo_single (by simp : b ∈ ({a, b} : Finset ι))] at hle
  simp only [Nat.cast_one, mul_one, sub_self, abs_zero] at hle
  exact le_antisymm hle (linearSpacingCoeff_nonneg _ _ _)

end AnalyticNumberTheory
