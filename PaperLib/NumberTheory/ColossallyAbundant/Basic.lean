module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.AbundancyEulerProduct
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Colossally Abundant Numbers: Foundations, Alaoglu–Erdős Structure, and Supporting-Line Geometry

Foundational theory of colossally abundant (CA) numbers in `namespace Nat` on top of
`PaperLib.NumberTheory.ExplicitPrimeAbundancy.AbundancyEulerProduct`:
* the parametric score `Nat.caScore` ($I(n) / n^{\varepsilon} = \sigma_1(n) / n^{1+\varepsilon}$),
  the fixed-parameter maximizer predicate `Nat.IsColossallyAbundantAt`, and the global predicate
  `Nat.IsColossallyAbundant`;
* the critical transition parameters `Nat.caCriticalParam`
  ($\varepsilon(p, a) = \log((p^{a+1} - 1) / (p^{a+1} - p)) / \log p$) with closed-form
  abundancy-ratio identity, strict antitonicity in both $a$ and $p$, explicit upper bound
  $\varepsilon(p, 1) < 1 / (p \log p)$, vanishing as $a \to \infty$, exact rational comparison
  equivalences, and single prime-power threshold equivalences;
* the Alaoglu–Erdős prime-factorization characterization
  `Nat.isColossallyAbundantAt_iff_factorization`, existence and finiteness of maximizers at every
  $\varepsilon > 0$, prime-exponent antitonicity, no prime-factor gaps below the greatest prime
  factor, tied-prime structure (`Nat.caTiedPrimes`, subset parametrization, and specializations to
  $0$, $1$, and $2$ tied primes), and infinitude of CA numbers;
* Musin's lower supporting-line geometry (`Nat.caLogPoint`,
  `Nat.isColossallyAbundantAt_iff_supporting_line`) and incremental prime-multiplication update
  laws (`Nat.log_mul_prime`, `Nat.abundancyIndex_mul_prime`, `Nat.log_abundancyIndex_mul_prime`);
* concrete non-vacuity and sharpness witnesses ($1, 2, 6, 12, 60, 120, 360, 2520, 5040, 55440,
  367567200$ are CA; $0, 3, 4, 5$ are not CA).

## Main declarations

- Core definitions: `Nat.caScore`, `Nat.IsColossallyAbundantAt`, `Nat.IsColossallyAbundant`,
  `Nat.caCriticalParam`, `Nat.caTiedPrimes`, `Nat.caLogPoint`.
- Critical parameter API: `Nat.caCriticalParam_eq_abundancyIndex_ratio`,
  `Nat.caCriticalParam_strictAnti_right`, `Nat.caCriticalParam_strictAnti_left`,
  `Nat.caCriticalParam_one_lt_inv_mul_log`, `Nat.tendsto_caCriticalParam_atTop`,
  `Nat.rat_div_le_caCriticalParam_iff`, `Nat.caCriticalParam_le_rat_div_iff`,
  `Nat.caScore_prime_pow_lt_succ_iff`, `Nat.caScore_prime_pow_eq_succ_iff`,
  `Nat.caScore_prime_pow_succ_lt_iff`.
- Alaoglu–Erdős structure: `Nat.isColossallyAbundantAt_iff_factorization`,
  `Nat.not_mem_primeFactors_of_caCriticalParam_one_lt`, `Nat.exists_isColossallyAbundantAt`,
  `Nat.finite_isColossallyAbundantAt`, `Nat.factorization_antitone_of_isColossallyAbundantAt`,
  `Nat.mem_primeFactors_of_prime_le_greatestPrimeFactor`, `Nat.caTiedPrimes_finite`,
  `Nat.isColossallyAbundantAt_eq_image_powerset`, `Nat.existsUnique_isColossallyAbundantAt`,
  `Nat.isColossallyAbundantAt_of_caTiedPrimes_singleton`,
  `Nat.isColossallyAbundantAt_of_caTiedPrimes_pair`, `Nat.infinite_isColossallyAbundant`.
- Geometry & incremental laws: `Nat.isColossallyAbundantAt_iff_supporting_line`,
  `Nat.caLogPoint_fst_lt_of_lt`, `Nat.supporting_line_eq_of_isColossallyAbundantAt`,
  `Nat.supporting_line_segment_of_isColossallyAbundantAt`,
  `Nat.supporting_line_lt_of_unique_isColossallyAbundantAt`,
  `Nat.supporting_line_lt_of_caTiedPrimes_empty`, `Nat.log_mul_prime`,
  `Nat.abundancyIndex_mul_prime`, `Nat.log_abundancyIndex_mul_prime`.
- Concrete witnesses: `Nat.isColossallyAbundant_one` through `Nat.isColossallyAbundant_367567200`
  and `Nat.not_isColossallyAbundant_zero`, `Nat.not_isColossallyAbundant_three`,
  `Nat.not_isColossallyAbundant_four`, `Nat.not_isColossallyAbundant_five`.

## References

* Dmitry R. Leshchiner, Oleg R. Musin, James Thompson, *CA2 numbers and the Riemann hypothesis:
  a numerical investigation of Ramanujan's inequalities*, arXiv:2610.39120 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Nat

open Finset Filter
open scoped ArithmeticFunction.sigma Topology

section CoreDefinitions

/-- The colossally abundant objective $I(n) / n^{\varepsilon} = \sigma_1(n) / n^{1 + \varepsilon}$
at parameter $\varepsilon \in \mathbb{R}$. -/
noncomputable def caScore (ε : ℝ) (n : ℕ) : ℝ :=
  (n.abundancyIndex : ℝ) / (n : ℝ) ^ ε

/-- Definitional unfolding of `Nat.caScore`. -/
theorem caScore_def (ε : ℝ) (n : ℕ) :
    caScore ε n = (n.abundancyIndex : ℝ) / (n : ℝ) ^ ε := rfl

/-- For nonzero $n$, `caScore ε n = (σ 1 n : ℝ) / (n : ℝ) ^ (1 + ε)`. -/
theorem caScore_eq_sigma_div_rpow {ε : ℝ} {n : ℕ} (hn : n ≠ 0) :
    caScore ε n = (σ 1 n : ℝ) / (n : ℝ) ^ (1 + ε) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [caScore, abundancyIndex_eq_sigma_one_div, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
    div_div, Real.rpow_add hn_pos, Real.rpow_one]

@[simp] theorem caScore_zero (ε : ℝ) : caScore ε 0 = 0 := by
  simp [caScore]

@[simp] theorem caScore_one (ε : ℝ) : caScore ε 1 = 1 := by
  simp [caScore]

/-- For every positive natural number $n$ and real parameter $\varepsilon$, `0 < caScore ε n`. -/
theorem caScore_pos {ε : ℝ} {n : ℕ} (hn : 0 < n) : 0 < caScore ε n :=
  _root_.div_pos (by exact_mod_cast abundancyIndex_pos hn)
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) ε)

/-- Multiplicativity of `Nat.caScore` on coprime natural numbers. -/
theorem caScore_coprime_mul {ε : ℝ} {m n : ℕ} (h : m.Coprime n) :
    caScore ε (m * n) = caScore ε m * caScore ε n := by
  rw [caScore, caScore, caScore, h.abundancyIndex_mul, Rat.cast_mul, Nat.cast_mul,
    Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n), mul_div_mul_comm]

private lemma finset_prod_natCast_rpow {ι : Type*} (s : Finset ι) (f : ι → ℕ) (ε : ℝ) :
    ((∏ i ∈ s, f i : ℕ) : ℝ) ^ ε = ∏ i ∈ s, ((f i : ℕ) : ℝ) ^ ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ih]

/-- Prime-power product factorization of `Nat.caScore` for nonzero $n$. -/
theorem caScore_eq_prod_primeFactors (ε : ℝ) {n : ℕ} (hn : n ≠ 0) :
    caScore ε n = ∏ p ∈ n.primeFactors, caScore ε (p ^ n.factorization p) := by
  have hn_prod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    simpa [Finsupp.prod, support_factorization] using prod_factorization_pow_eq_self hn
  rw [caScore, abundancyIndex_eq_prod_primeFactors hn, Rat.cast_prod]
  have hpow : (n : ℝ) ^ ε = ∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℝ) ^ ε := by
    conv_lhs => rw [← hn_prod]
    exact finset_prod_natCast_rpow n.primeFactors (fun p ↦ p ^ n.factorization p) ε
  rw [hpow, ← Finset.prod_div_distrib]
  rfl

/-- A positive natural number $n$ is *colossally abundant at parameter $\varepsilon$* if it
maximizes `caScore ε m` over all positive natural numbers $m$. -/
def IsColossallyAbundantAt (ε : ℝ) (n : ℕ) : Prop :=
  0 < n ∧ ∀ m : ℕ, 0 < m → caScore ε m ≤ caScore ε n

/-- Unfolding characterization of `Nat.IsColossallyAbundantAt`. -/
@[grind =]
theorem isColossallyAbundantAt_def {ε : ℝ} {n : ℕ} :
    IsColossallyAbundantAt ε n ↔ 0 < n ∧ ∀ m : ℕ, 0 < m → caScore ε m ≤ caScore ε n :=
  Iff.rfl

/-- Every maximizer at parameter $\varepsilon$ is positive. -/
theorem IsColossallyAbundantAt.pos {ε : ℝ} {n : ℕ} (h : IsColossallyAbundantAt ε n) : 0 < n :=
  h.1

/-- Every maximizer at parameter $\varepsilon$ is nonzero. -/
theorem IsColossallyAbundantAt.ne_zero {ε : ℝ} {n : ℕ} (h : IsColossallyAbundantAt ε n) :
    n ≠ 0 := h.1.ne'

/-- Maximality bound `caScore ε m ≤ caScore ε n` for all positive $m$. -/
theorem IsColossallyAbundantAt.le_caScore {ε : ℝ} {n m : ℕ} (h : IsColossallyAbundantAt ε n)
    (hm : 0 < m) : caScore ε m ≤ caScore ε n := h.2 m hm

/-- Characterization of `Nat.IsColossallyAbundantAt` via $\sigma_1(m) / m^{1 + \varepsilon}$. -/
theorem isColossallyAbundantAt_iff_sigma {ε : ℝ} {n : ℕ} :
    IsColossallyAbundantAt ε n ↔
      0 < n ∧ ∀ m : ℕ, 0 < m →
        (σ 1 m : ℝ) / (m : ℝ) ^ (1 + ε) ≤ (σ 1 n : ℝ) / (n : ℝ) ^ (1 + ε) := by
  constructor
  · rintro ⟨hn, hmax⟩
    refine ⟨hn, fun m hm ↦ ?_⟩
    rw [← caScore_eq_sigma_div_rpow hm.ne', ← caScore_eq_sigma_div_rpow hn.ne']
    exact hmax m hm
  · rintro ⟨hn, hmax⟩
    refine ⟨hn, fun m hm ↦ ?_⟩
    rw [caScore_eq_sigma_div_rpow hm.ne', caScore_eq_sigma_div_rpow hn.ne']
    exact hmax m hm

@[simp] theorem not_isColossallyAbundantAt_zero (ε : ℝ) : ¬ IsColossallyAbundantAt ε 0 :=
  fun h ↦ by have := h.pos; omega

/-- A natural number $n$ is *colossally abundant* if it maximizes `caScore ε` for some
$\varepsilon > 0$. -/
def IsColossallyAbundant (n : ℕ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ IsColossallyAbundantAt ε n

/-- Unfolding characterization of `Nat.IsColossallyAbundant`. -/
@[grind =]
theorem isColossallyAbundant_def {n : ℕ} :
    n.IsColossallyAbundant ↔ ∃ ε : ℝ, 0 < ε ∧ IsColossallyAbundantAt ε n :=
  Iff.rfl

/-- Every colossally abundant number is positive. -/
theorem IsColossallyAbundant.pos {n : ℕ} (h : n.IsColossallyAbundant) : 0 < n := by
  obtain ⟨_, _, hεn⟩ := h; exact hεn.pos

/-- Every colossally abundant number is nonzero. -/
theorem IsColossallyAbundant.ne_zero {n : ℕ} (h : n.IsColossallyAbundant) : n ≠ 0 := h.pos.ne'

@[simp] theorem not_isColossallyAbundant_zero : ¬ (0 : ℕ).IsColossallyAbundant :=
  fun h ↦ by have := h.pos; omega

end CoreDefinitions

section CriticalParameters

/-- The critical parameter $\varepsilon(p, a) = \log((p^{a+1} - 1) / (p^{a+1} - p)) / \log p$
governing the transition of the exponent of a prime $p$ from $a - 1$ to $a$ (for $a \ge 1$). -/
noncomputable def caCriticalParam (p a : ℕ) : ℝ :=
  Real.log (((p : ℝ) ^ (a + 1) - 1) / ((p : ℝ) ^ (a + 1) - (p : ℝ))) / Real.log (p : ℝ)

/-- Definitional unfolding of `Nat.caCriticalParam`. -/
theorem caCriticalParam_def (p a : ℕ) :
    caCriticalParam p a =
      Real.log (((p : ℝ) ^ (a + 1) - 1) / ((p : ℝ) ^ (a + 1) - (p : ℝ))) / Real.log (p : ℝ) :=
  rfl

@[simp] theorem caCriticalParam_zero (p : ℕ) : caCriticalParam p 0 = 0 := by
  simp [caCriticalParam]

private lemma prime_pow_succ_sub_pos {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    0 < (p : ℝ) ^ (a + 1) - (p : ℝ) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hlt : (p : ℝ) ^ 1 < (p : ℝ) ^ (a + 1) := pow_lt_pow_right₀ hp1 (by omega)
  rw [pow_one] at hlt
  linarith

private lemma one_lt_criticalRatio {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    1 < ((p : ℝ) ^ (a + 1) - 1) / ((p : ℝ) ^ (a + 1) - (p : ℝ)) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  rw [one_lt_div (prime_pow_succ_sub_pos hp ha)]
  linarith

/-- For every prime $p$ and exponent $a \ge 1$, the critical parameter $\varepsilon(p, a)$ is
strictly positive. -/
theorem caCriticalParam_pos {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    0 < caCriticalParam p a :=
  _root_.div_pos (Real.log_pos (one_lt_criticalRatio hp ha))
    (Real.log_pos (by exact_mod_cast hp.one_lt))

/-- At $a = 1$, $\varepsilon(p, 1) = \log(1 + 1 / p) / \log p$ for every prime $p$. -/
theorem caCriticalParam_one {p : ℕ} (hp : p.Prime) :
    caCriticalParam p 1 = Real.log (1 + 1 / (p : ℝ)) / Real.log (p : ℝ) := by
  have hp_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hne0 : (p : ℝ) ≠ 0 := by linarith
  have hden : (p : ℝ) ^ 2 - (p : ℝ) ≠ 0 := by nlinarith
  rw [caCriticalParam]
  congr 2
  field_simp [hne0, hden]
  ring

private lemma abundancyIndex_prime_pow_succ_div {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ((p ^ (k + 1)).abundancyIndex : ℝ) / ((p ^ k).abundancyIndex : ℝ) =
      ((p : ℝ) ^ (k + 2) - 1) / ((p : ℝ) ^ (k + 2) - (p : ℝ)) := by
  have hp_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hpow_gt1 : (1 : ℝ) < (p : ℝ) ^ (k + 1) := one_lt_pow₀ (by linarith) (by omega)
  have hsub_ne : 1 - 1 / (p : ℝ) ^ (k + 1) ≠ 0 := by
    have : 1 / (p : ℝ) ^ (k + 1) < 1 := by rw [div_lt_one (by positivity)]; exact hpow_gt1
    linarith
  have hden : (p : ℝ) ^ (k + 2) - (p : ℝ) ≠ 0 := (prime_pow_succ_sub_pos hp (by omega)).ne'
  rw [hp.cast_abundancyIndex_pow_eq_mul_one_sub (k + 1),
    hp.cast_abundancyIndex_pow_eq_mul_one_sub k]
  field_simp [hp0, hp1, hsub_ne, hden]
  rw [pow_succ]
  ring

/-- Abundancy-ratio formula for the critical parameter:
$\varepsilon(p, k + 1) = \log(I(p^{k + 1}) / I(p^k)) / \log p$. -/
theorem caCriticalParam_eq_abundancyIndex_ratio {p : ℕ} (hp : p.Prime) (k : ℕ) :
    caCriticalParam p (k + 1) =
      Real.log (((p ^ (k + 1)).abundancyIndex : ℝ) / ((p ^ k).abundancyIndex : ℝ)) /
        Real.log (p : ℝ) := by
  rw [caCriticalParam, abundancyIndex_prime_pow_succ_div hp k]

/-- For a fixed prime $p$, $\varepsilon(p, a)$ is strictly decreasing in $a \ge 1$. -/
theorem caCriticalParam_strictAnti_right {p a b : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (hab : a < b) :
    caCriticalParam p b < caCriticalParam p a := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hda : 0 < (p : ℝ) ^ (a + 1) - (p : ℝ) := prime_pow_succ_sub_pos hp ha
  have hdb : 0 < (p : ℝ) ^ (b + 1) - (p : ℝ) := prime_pow_succ_sub_pos hp (by omega)
  have hpow : (p : ℝ) ^ (a + 1) < (p : ℝ) ^ (b + 1) := pow_lt_pow_right₀ hp1 (by omega)
  have hratio : ((p : ℝ) ^ (b + 1) - 1) / ((p : ℝ) ^ (b + 1) - (p : ℝ)) <
      ((p : ℝ) ^ (a + 1) - 1) / ((p : ℝ) ^ (a + 1) - (p : ℝ)) := by
    rw [div_lt_div_iff₀ hdb hda]
    nlinarith
  exact div_lt_div_of_pos_right
    (Real.log_lt_log (zero_lt_one.trans (one_lt_criticalRatio hp (by omega))) hratio)
    (Real.log_pos hp1)

private lemma criticalRatio_eq_one_add_inv_geom_sum {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    ((p : ℝ) ^ (a + 1) - 1) / ((p : ℝ) ^ (a + 1) - (p : ℝ)) =
      1 + 1 / ((p : ℝ) * ∑ i ∈ Finset.range a, (p : ℝ) ^ i) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hsub_ne : (p : ℝ) - 1 ≠ 0 := by linarith
  have hsum_pos : 0 < ∑ i ∈ Finset.range a, (p : ℝ) ^ i :=
    Finset.sum_pos (fun i _ ↦ by positivity) ⟨0, Finset.mem_range.mpr ha⟩
  have hgeom : (∑ i ∈ Finset.range a, (p : ℝ) ^ i) * ((p : ℝ) - 1) = (p : ℝ) ^ a - 1 :=
    geom_sum_mul (p : ℝ) a
  have hden : (p : ℝ) ^ (a + 1) - (p : ℝ) =
      ((p : ℝ) - 1) * ((p : ℝ) * ∑ i ∈ Finset.range a, (p : ℝ) ^ i) := by
    rw [pow_succ]; nlinarith [hgeom]
  have hnum : (p : ℝ) ^ (a + 1) - 1 =
      ((p : ℝ) - 1) * ((p : ℝ) * ∑ i ∈ Finset.range a, (p : ℝ) ^ i + 1) := by
    rw [pow_succ]; nlinarith [hgeom]
  have hprod_ne : (p : ℝ) * ∑ i ∈ Finset.range a, (p : ℝ) ^ i ≠ 0 := by positivity
  rw [hnum, hden]
  field_simp [hsub_ne, hprod_ne]

/-- For a fixed exponent $a \ge 1$, $\varepsilon(p, a)$ is strictly decreasing in the prime $p$. -/
theorem caCriticalParam_strictAnti_left {p q a : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (ha : 1 ≤ a) : caCriticalParam q a < caCriticalParam p a := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq.one_lt
  have hpq_r : (p : ℝ) < (q : ℝ) := by exact_mod_cast hpq
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos hq1
  have hlog_lt : Real.log (p : ℝ) < Real.log (q : ℝ) := Real.log_lt_log (by linarith) hpq_r
  have hsum_le : ∑ i ∈ Finset.range a, (p : ℝ) ^ i ≤ ∑ i ∈ Finset.range a, (q : ℝ) ^ i :=
    Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (by positivity) hpq_r.le i
  have hsum_p_pos : 0 < ∑ i ∈ Finset.range a, (p : ℝ) ^ i :=
    Finset.sum_pos (fun i _ ↦ by positivity) ⟨0, Finset.mem_range.mpr ha⟩
  have hmul_lt : (p : ℝ) * ∑ i ∈ Finset.range a, (p : ℝ) ^ i <
      (q : ℝ) * ∑ i ∈ Finset.range a, (q : ℝ) ^ i :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_right hpq_r hsum_p_pos)
      (mul_le_mul_of_nonneg_left hsum_le (by positivity))
  have hratio_lt : ((q : ℝ) ^ (a + 1) - 1) / ((q : ℝ) ^ (a + 1) - (q : ℝ)) <
      ((p : ℝ) ^ (a + 1) - 1) / ((p : ℝ) ^ (a + 1) - (p : ℝ)) := by
    rw [criticalRatio_eq_one_add_inv_geom_sum hq ha, criticalRatio_eq_one_add_inv_geom_sum hp ha]
    have := one_div_lt_one_div_of_lt (by positivity) hmul_lt
    linarith
  have hnum_lt : Real.log (((q : ℝ) ^ (a + 1) - 1) / ((q : ℝ) ^ (a + 1) - (q : ℝ))) <
      Real.log (((p : ℝ) ^ (a + 1) - 1) / ((p : ℝ) ^ (a + 1) - (p : ℝ))) :=
    Real.log_lt_log (zero_lt_one.trans (one_lt_criticalRatio hq ha)) hratio_lt
  have hnum_q_pos : 0 < Real.log (((q : ℝ) ^ (a + 1) - 1) / ((q : ℝ) ^ (a + 1) - (q : ℝ))) :=
    Real.log_pos (one_lt_criticalRatio hq ha)
  rw [caCriticalParam, caCriticalParam]
  exact (div_lt_div_of_pos_right hnum_lt hlogq).trans
    (div_lt_div_of_pos_left (hnum_q_pos.trans hnum_lt) hlogp hlog_lt)

/-- Elementary upper bound $\varepsilon(p, 1) < 1 / (p \log p)$ for every prime $p$. -/
theorem caCriticalParam_one_lt_inv_mul_log {p : ℕ} (hp : p.Prime) :
    caCriticalParam p 1 < 1 / ((p : ℝ) * Real.log (p : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hlog_lt : Real.log (1 + 1 / (p : ℝ)) < 1 / (p : ℝ) := by
    have hinv_pos : (0 : ℝ) < 1 / (p : ℝ) := by positivity
    have h := Real.log_lt_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + 1 / (p : ℝ))
      (by linarith : 1 + 1 / (p : ℝ) ≠ 1)
    linarith
  rw [caCriticalParam_one hp, div_lt_iff₀ hlogp]
  calc Real.log (1 + 1 / (p : ℝ))
      < 1 / (p : ℝ) := hlog_lt
    _ = 1 / ((p : ℝ) * Real.log (p : ℝ)) * Real.log (p : ℝ) := by
        field_simp [hp_pos.ne', hlogp.ne']

/-- For a fixed prime $p$, the critical parameters $\varepsilon(p, a)$ tend to $0$ as
$a \to \infty$. -/
theorem tendsto_caCriticalParam_atTop {p : ℕ} (hp : p.Prime) :
    Tendsto (caCriticalParam p) atTop (𝓝 0) := by
  have hp_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hinv_lt : 1 / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hpow0 : Tendsto (fun a : ℕ ↦ (1 / (p : ℝ)) ^ a) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hinv_lt
  have hpow1 : Tendsto (fun a : ℕ ↦ (1 / (p : ℝ)) ^ (a + 1)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr hpow0
  have hnum : Tendsto (fun a : ℕ ↦ 1 - (1 / (p : ℝ)) ^ (a + 1)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hpow1
  have hden : Tendsto (fun a : ℕ ↦ 1 - (1 / (p : ℝ)) ^ a) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hpow0
  have hratio : Tendsto (fun a : ℕ ↦
      ((p : ℝ) ^ (a + 1) - 1) / ((p : ℝ) ^ (a + 1) - (p : ℝ))) atTop (𝓝 1) := by
    have hev : (fun a : ℕ ↦ ((p : ℝ) ^ (a + 1) - 1) / ((p : ℝ) ^ (a + 1) - (p : ℝ))) =ᶠ[atTop]
        (fun a : ℕ ↦ (1 - (1 / (p : ℝ)) ^ (a + 1)) / (1 - (1 / (p : ℝ)) ^ a)) := by
      filter_upwards [eventually_ge_atTop 1] with a ha
      have hda : (p : ℝ) ^ (a + 1) - (p : ℝ) ≠ 0 := (prime_pow_succ_sub_pos hp ha).ne'
      have h1a : 1 - (1 / (p : ℝ)) ^ a ≠ 0 := by
        have : (1 / (p : ℝ)) ^ a < 1 := pow_lt_one₀ (by positivity) hinv_lt (by omega)
        linarith
      rw [div_eq_div_iff hda h1a, one_div_pow, one_div_pow]
      have hpa : (p : ℝ) ^ a ≠ 0 := pow_ne_zero a hp0
      have hpa1 : (p : ℝ) ^ (a + 1) ≠ 0 := pow_ne_zero (a + 1) hp0
      field_simp [hpa, hpa1]
      rw [pow_succ]
      ring
    rw [tendsto_congr' hev]
    have hdiv := hnum.div hden one_ne_zero
    simpa only [Pi.div_def, div_one] using hdiv
  have hlog : Tendsto (fun a : ℕ ↦
      Real.log (((p : ℝ) ^ (a + 1) - 1) / ((p : ℝ) ^ (a + 1) - (p : ℝ)))) atTop (𝓝 0) := by
    have hcomp := (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
    simpa only [Real.log_one, Function.comp_def] using hcomp
  change Tendsto (fun a : ℕ ↦
    Real.log (((p : ℝ) ^ (a + 1) - 1) / ((p : ℝ) ^ (a + 1) - (p : ℝ))) / Real.log (p : ℝ))
    atTop (𝓝 0)
  simpa only [zero_div] using hlog.div_const (Real.log (p : ℝ))

private lemma rat_div_cmp_core {p a r s : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    ((p : ℝ) ^ r ≤ (((p : ℝ) ^ (a + 1) - 1) / ((p : ℝ) ^ (a + 1) - (p : ℝ))) ^ s ↔
      p ^ r * (p ^ (a + 1) - p) ^ s ≤ (p ^ (a + 1) - 1) ^ s) ∧
    ((((p : ℝ) ^ (a + 1) - 1) / ((p : ℝ) ^ (a + 1) - (p : ℝ))) ^ s ≤ (p : ℝ) ^ r ↔
      (p ^ (a + 1) - 1) ^ s ≤ p ^ r * (p ^ (a + 1) - p) ^ s) := by
  have hda : 0 < (p : ℝ) ^ (a + 1) - (p : ℝ) := prime_pow_succ_sub_pos hp ha
  have hdas : 0 < ((p : ℝ) ^ (a + 1) - (p : ℝ)) ^ s := pow_pos hda s
  have hple : p ≤ p ^ (a + 1) := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (a + 1) := Nat.pow_le_pow_right hp.pos (by omega)
  have h1le : 1 ≤ p ^ (a + 1) := one_le_pow₀ hp.one_le
  have hcast_den : ((p ^ (a + 1) - p : ℕ) : ℝ) = (p : ℝ) ^ (a + 1) - (p : ℝ) := by
    rw [Nat.cast_sub hple, Nat.cast_pow]
  have hcast_num : ((p ^ (a + 1) - 1 : ℕ) : ℝ) = (p : ℝ) ^ (a + 1) - 1 := by
    rw [Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_one]
  have h1 : (p : ℝ) ^ r ≤ (((p : ℝ) ^ (a + 1) - 1) / ((p : ℝ) ^ (a + 1) - (p : ℝ))) ^ s ↔
      p ^ r * (p ^ (a + 1) - p) ^ s ≤ (p ^ (a + 1) - 1) ^ s := by
    rw [div_pow, le_div_iff₀ hdas, ← hcast_den, ← hcast_num]
    exact_mod_cast Iff.rfl
  have h2 : (((p : ℝ) ^ (a + 1) - 1) / ((p : ℝ) ^ (a + 1) - (p : ℝ))) ^ s ≤ (p : ℝ) ^ r ↔
      (p ^ (a + 1) - 1) ^ s ≤ p ^ r * (p ^ (a + 1) - p) ^ s := by
    rw [div_pow, div_le_iff₀ hdas, ← hcast_den, ← hcast_num]
    exact_mod_cast Iff.rfl
  exact ⟨h1, h2⟩

/-- Exact integer-power equivalence for testing $r / s \le \varepsilon(p, a)$. -/
theorem rat_div_le_caCriticalParam_iff {p a r s : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (hs : 0 < s) :
    (r : ℝ) / (s : ℝ) ≤ caCriticalParam p a ↔
      p ^ r * (p ^ (a + 1) - p) ^ s ≤ (p ^ (a + 1) - 1) ^ s := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hrat_pos : 0 < ((p : ℝ) ^ (a + 1) - 1) / ((p : ℝ) ^ (a + 1) - (p : ℝ)) :=
    zero_lt_one.trans (one_lt_criticalRatio hp ha)
  rw [caCriticalParam, div_le_div_iff₀ hs_pos hlogp, ← Real.log_pow,
    mul_comm (Real.log _) (s : ℝ), ← Real.log_pow,
    Real.log_le_log_iff (pow_pos hp_pos r) (pow_pos hrat_pos s)]
  exact (rat_div_cmp_core hp ha).1

/-- Exact integer-power equivalence for testing $\varepsilon(p, a) \le r / s$. -/
theorem caCriticalParam_le_rat_div_iff {p a r s : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (hs : 0 < s) :
    caCriticalParam p a ≤ (r : ℝ) / (s : ℝ) ↔
      (p ^ (a + 1) - 1) ^ s ≤ p ^ r * (p ^ (a + 1) - p) ^ s := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hrat_pos : 0 < ((p : ℝ) ^ (a + 1) - 1) / ((p : ℝ) ^ (a + 1) - (p : ℝ)) :=
    zero_lt_one.trans (one_lt_criticalRatio hp ha)
  rw [caCriticalParam, div_le_div_iff₀ hlogp hs_pos, ← Real.log_pow,
    mul_comm (Real.log _) (s : ℝ), ← Real.log_pow,
    Real.log_le_log_iff (pow_pos hrat_pos s) (pow_pos hp_pos r)]
  exact (rat_div_cmp_core hp ha).2

private lemma log_caScore_prime_pow_succ_sub {p : ℕ} (hp : p.Prime) (ε : ℝ) (k : ℕ) :
    Real.log (caScore ε (p ^ (k + 1))) - Real.log (caScore ε (p ^ k)) =
      (caCriticalParam p (k + 1) - ε) * Real.log (p : ℝ) := by
  have hlogp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
  have hI0 : (0 : ℝ) < ((p ^ k).abundancyIndex : ℝ) := by
    exact_mod_cast abundancyIndex_pos (pow_pos hp.pos k)
  have hI1 : (0 : ℝ) < ((p ^ (k + 1)).abundancyIndex : ℝ) := by
    exact_mod_cast abundancyIndex_pos (pow_pos hp.pos (k + 1))
  have hr0 : (0 : ℝ) < ((p ^ k : ℕ) : ℝ) ^ ε :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (pow_pos hp.pos k)) ε
  have hr1 : (0 : ℝ) < ((p ^ (k + 1) : ℕ) : ℝ) ^ ε :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (pow_pos hp.pos (k + 1))) ε
  have hlog_pow : Real.log (((p ^ (k + 1) : ℕ) : ℝ) ^ ε) -
      Real.log (((p ^ k : ℕ) : ℝ) ^ ε) = ε * Real.log (p : ℝ) := by
    rw [Real.log_rpow (Nat.cast_pos.mpr (pow_pos hp.pos (k + 1))),
      Real.log_rpow (Nat.cast_pos.mpr (pow_pos hp.pos k)),
      Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow, Nat.cast_add, Nat.cast_one]
    ring
  rw [caScore, caScore, Real.log_div hI1.ne' hr1.ne', Real.log_div hI0.ne' hr0.ne',
    caCriticalParam_eq_abundancyIndex_ratio hp k, sub_mul, div_mul_cancel₀ _ hlogp,
    Real.log_div hI1.ne' hI0.ne']
  linarith [hlog_pow]

/-- Threshold equivalence for strictly increasing prime-power score:
`caScore ε (p ^ k) < caScore ε (p ^ (k + 1))` iff `ε < caCriticalParam p (k + 1)`. -/
theorem caScore_prime_pow_lt_succ_iff {p : ℕ} (hp : p.Prime) (ε : ℝ) (k : ℕ) :
    caScore ε (p ^ k) < caScore ε (p ^ (k + 1)) ↔ ε < caCriticalParam p (k + 1) := by
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have h0 : 0 < caScore ε (p ^ k) := caScore_pos (pow_pos hp.pos k)
  have h1 : 0 < caScore ε (p ^ (k + 1)) := caScore_pos (pow_pos hp.pos (k + 1))
  rw [← Real.log_lt_log_iff h0 h1, ← sub_pos, log_caScore_prime_pow_succ_sub hp ε k,
    mul_pos_iff_of_pos_right hlogp, sub_pos]

/-- Threshold equivalence for tied prime-power scores:
`caScore ε (p ^ k) = caScore ε (p ^ (k + 1))` iff `ε = caCriticalParam p (k + 1)`. -/
theorem caScore_prime_pow_eq_succ_iff {p : ℕ} (hp : p.Prime) (ε : ℝ) (k : ℕ) :
    caScore ε (p ^ k) = caScore ε (p ^ (k + 1)) ↔ ε = caCriticalParam p (k + 1) := by
  have hlogp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
  have h0 : 0 < caScore ε (p ^ k) := caScore_pos (pow_pos hp.pos k)
  have h1 : 0 < caScore ε (p ^ (k + 1)) := caScore_pos (pow_pos hp.pos (k + 1))
  rw [← Real.log_injOn_pos.eq_iff h0 h1, eq_comm, ← sub_eq_zero,
    log_caScore_prime_pow_succ_sub hp ε k, _root_.mul_eq_zero, or_iff_left hlogp,
    sub_eq_zero, eq_comm]

/-- Threshold equivalence for strictly decreasing prime-power score:
`caScore ε (p ^ (k + 1)) < caScore ε (p ^ k)` iff `caCriticalParam p (k + 1) < ε`. -/
theorem caScore_prime_pow_succ_lt_iff {p : ℕ} (hp : p.Prime) (ε : ℝ) (k : ℕ) :
    caScore ε (p ^ (k + 1)) < caScore ε (p ^ k) ↔ caCriticalParam p (k + 1) < ε := by
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have h0 : 0 < caScore ε (p ^ k) := caScore_pos (pow_pos hp.pos k)
  have h1 : 0 < caScore ε (p ^ (k + 1)) := caScore_pos (pow_pos hp.pos (k + 1))
  rw [← Real.log_lt_log_iff h1 h0, ← sub_neg, log_caScore_prime_pow_succ_sub hp ε k]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_neg_of_pos (sub_neg.mpr h) hlogp⟩

private lemma caScore_prime_pow_le_succ_iff {p : ℕ} (hp : p.Prime) (ε : ℝ) (k : ℕ) :
    caScore ε (p ^ k) ≤ caScore ε (p ^ (k + 1)) ↔ ε ≤ caCriticalParam p (k + 1) := by
  rw [← not_lt, ← not_lt, caScore_prime_pow_succ_lt_iff hp ε k]

private lemma caScore_prime_pow_succ_le_iff {p : ℕ} (hp : p.Prime) (ε : ℝ) (k : ℕ) :
    caScore ε (p ^ (k + 1)) ≤ caScore ε (p ^ k) ↔ caCriticalParam p (k + 1) ≤ ε := by
  rw [← not_lt, ← not_lt, caScore_prime_pow_lt_succ_iff hp ε k]

private lemma caCriticalParam_antitone_right {p a b : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (hab : a ≤ b) :
    caCriticalParam p b ≤ caCriticalParam p a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact (caCriticalParam_strictAnti_right hp ha hlt).le

private lemma caScore_prime_pow_le_of_local {p a : ℕ} {ε : ℝ} (hp : p.Prime)
    (h1 : 1 ≤ a → ε ≤ caCriticalParam p a) (h2 : caCriticalParam p (a + 1) ≤ ε) (k : ℕ) :
    caScore ε (p ^ k) ≤ caScore ε (p ^ a) := by
  rcases le_total k a with hka | hak
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hka
    clear hka h2
    induction d with
    | zero => simp
    | succ m ih =>
      have hle_m : caScore ε (p ^ k) ≤ caScore ε (p ^ (k + m)) :=
        ih (fun hm ↦ (h1 (by omega)).trans
          (caCriticalParam_antitone_right hp hm (by omega)))
      have hstep : caScore ε (p ^ (k + m)) ≤ caScore ε (p ^ (k + m + 1)) :=
        (caScore_prime_pow_le_succ_iff hp ε (k + m)).mpr (h1 (by omega))
      exact hle_m.trans hstep
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hak
    clear hak
    induction d with
    | zero => simp
    | succ m ih =>
      have hstep : caScore ε (p ^ (a + m + 1)) ≤ caScore ε (p ^ (a + m)) :=
        (caScore_prime_pow_succ_le_iff hp ε (a + m)).mpr
          ((caCriticalParam_antitone_right hp (by omega) (by omega)).trans h2)
      exact hstep.trans ih

end CriticalParameters

section AlaogluErdosStructure

/-- **Alaoglu–Erdős prime-factorization characterization**: for $n > 0$ and
$\varepsilon \in \mathbb{R}$, `IsColossallyAbundantAt ε n` holds iff at every prime $p$ with
$a = v_p(n)$,
$(1 \le a \to \varepsilon \le \varepsilon(p, a)) \land \varepsilon(p, a + 1) \le \varepsilon$. -/
theorem isColossallyAbundantAt_iff_factorization {ε : ℝ} {n : ℕ} (hn : 0 < n) :
    IsColossallyAbundantAt ε n ↔
      ∀ p : ℕ, p.Prime →
        (1 ≤ n.factorization p → ε ≤ caCriticalParam p (n.factorization p)) ∧
        caCriticalParam p (n.factorization p + 1) ≤ ε := by
  constructor
  · intro h p hp
    set a := n.factorization p
    have hexact : TauCeti.Nat.IsExactDivisor (p ^ a) n := TauCeti.Nat.isExactDivisor_primePow
    set r := n / p ^ a
    have hr_pos : 0 < r := Nat.div_pos (Nat.le_of_dvd hn hexact.dvd) (pow_pos hp.pos a)
    have hn_eq : n = p ^ a * r := (Nat.mul_div_cancel' hexact.dvd).symm
    have hcop_pr : p.Coprime r := by
      rcases eq_or_ne a 0 with ha0 | ha0
      · have hndvd : ¬ p ∣ n := by
          intro hdvd
          have hmem : p ∈ n.primeFactors := mem_primeFactors.mpr ⟨hp, hdvd, hn.ne'⟩
          exact (Finsupp.mem_support_iff.mp (support_factorization n ▸ hmem)) ha0
        have hrn : r = n := by simp [r, ha0]
        rw [hrn]
        exact hp.coprime_iff_not_dvd.mpr hndvd
      · exact (Nat.coprime_pow_left_iff (Nat.pos_of_ne_zero ha0) p r).mp hexact.coprime
    have hmax_pow : ∀ k : ℕ, caScore ε (p ^ k) ≤ caScore ε (p ^ a) := fun k ↦ by
      have hcop_k : (p ^ k).Coprime r := hcop_pr.pow_left k
      have hcop_a : (p ^ a).Coprime r := hcop_pr.pow_left a
      have hm_pos : 0 < p ^ k * r := mul_pos (pow_pos hp.pos k) hr_pos
      have hle := h.le_caScore hm_pos
      rw [caScore_coprime_mul hcop_k, hn_eq, caScore_coprime_mul hcop_a] at hle
      exact le_of_mul_le_mul_right hle (caScore_pos hr_pos)
    refine ⟨fun ha1 ↦ ?_, ?_⟩
    · have := hmax_pow (a - 1)
      rw [show a = a - 1 + 1 by omega] at this
      have hstep := (caScore_prime_pow_le_succ_iff hp ε (a - 1)).mp this
      rwa [show a - 1 + 1 = a by omega] at hstep
    · exact (caScore_prime_pow_succ_le_iff hp ε a).mp (hmax_pow (a + 1))
  · intro hloc
    refine ⟨hn, fun m hm ↦ ?_⟩
    set S := m.primeFactors ∪ n.primeFactors
    have hm_prod : caScore ε m = ∏ p ∈ S, caScore ε (p ^ m.factorization p) := by
      rw [caScore_eq_prod_primeFactors ε hm.ne']
      refine Finset.prod_subset Finset.subset_union_left fun p _ hp_not ↦ ?_
      have hzero : m.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (support_factorization m ▸ hp_not)
      simp [hzero]
    have hn_prod : caScore ε n = ∏ p ∈ S, caScore ε (p ^ n.factorization p) := by
      rw [caScore_eq_prod_primeFactors ε hn.ne']
      refine Finset.prod_subset Finset.subset_union_right fun p _ hp_not ↦ ?_
      have hzero : n.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (support_factorization n ▸ hp_not)
      simp [hzero]
    rw [hm_prod, hn_prod]
    refine Finset.prod_le_prod₀ (fun p hpS ↦ ?_) fun p hpS ↦ ?_
    · have hp_pr : p.Prime := by
        rcases Finset.mem_union.mp hpS with h | h <;> exact prime_of_mem_primeFactors h
      exact (caScore_pos (pow_pos hp_pr.pos _)).le
    · have hp_pr : p.Prime := by
        rcases Finset.mem_union.mp hpS with h | h <;> exact prime_of_mem_primeFactors h
      exact caScore_prime_pow_le_of_local hp_pr (hloc p hp_pr).1 (hloc p hp_pr).2 _

/-- If $n$ maximizes `caScore ε` and $\varepsilon(p, 1) < \varepsilon$, then $p \nmid n$. -/
theorem not_mem_primeFactors_of_caCriticalParam_one_lt {ε : ℝ} {n p : ℕ}
    (hn : IsColossallyAbundantAt ε n) (hp : p.Prime) (h : caCriticalParam p 1 < ε) :
    p ∉ n.primeFactors := by
  intro hmem
  have ha1 : 1 ≤ n.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (support_factorization n ▸ hmem))
  have hle := ((isColossallyAbundantAt_iff_factorization hn.pos).mp hn p hp).1 ha1
  have hmono := caCriticalParam_antitone_right hp le_rfl ha1
  linarith

/-- Prime exponents of any maximizer at parameter $\varepsilon$ are antitone in the prime:
for primes $p \le q$, $v_q(n) \le v_p(n)$. -/
theorem factorization_antitone_of_isColossallyAbundantAt {ε : ℝ} {n p q : ℕ}
    (hn : IsColossallyAbundantAt ε n) (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q) :
    n.factorization q ≤ n.factorization p := by
  rcases eq_or_lt_of_le hpq with rfl | hlt
  · exact le_rfl
  · by_contra! hgt
    have hloc := (isColossallyAbundantAt_iff_factorization hn.pos).mp hn
    have hp_ub := (hloc p hp).2
    have hq_lb := (hloc q hq).1 (by omega)
    have hmono := caCriticalParam_antitone_right hq (by omega) hgt
    have hstrict := caCriticalParam_strictAnti_left hp hq hlt (by omega : 1 ≤ n.factorization p + 1)
    linarith

/-- Every colossally abundant number $n \ge 2$ is divisible by every prime $p \le P^+(n)$. -/
theorem mem_primeFactors_of_prime_le_greatestPrimeFactor {n p : ℕ} (hn : n.IsColossallyAbundant)
    (hn2 : 2 ≤ n) (hp : p.Prime) (hle : p ≤ n.greatestPrimeFactor) :
    p ∈ n.primeFactors := by
  obtain ⟨ε, _, hεn⟩ := hn
  have hq_mem : n.greatestPrimeFactor ∈ n.primeFactors := greatestPrimeFactor_mem_primeFactors hn2
  have hq_pr : n.greatestPrimeFactor.Prime := greatestPrimeFactor_prime hn2
  have hq_pos : 1 ≤ n.factorization n.greatestPrimeFactor :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (support_factorization n ▸ hq_mem))
  have hp_pos : 1 ≤ n.factorization p :=
    hq_pos.trans (factorization_antitone_of_isColossallyAbundantAt hεn hp hq_pr hle)
  exact support_factorization n ▸ Finsupp.mem_support_iff.mpr (by omega)

/-- The set of primes $p$ whose critical parameters hit $\varepsilon$:
$\{p \text{ prime} \mid \exists a \ge 1,\ \varepsilon(p, a) = \varepsilon\}$. -/
def caTiedPrimes (ε : ℝ) : Set ℕ :=
  {p : ℕ | p.Prime ∧ ∃ a : ℕ, 1 ≤ a ∧ caCriticalParam p a = ε}

/-- Definitional unfolding of `Nat.caTiedPrimes`. -/
@[grind =]
theorem caTiedPrimes_def (ε : ℝ) :
    caTiedPrimes ε = {p : ℕ | p.Prime ∧ ∃ a : ℕ, 1 ≤ a ∧ caCriticalParam p a = ε} := rfl

private lemma finite_primes_caCriticalParam_one_ge {ε : ℝ} (hε : 0 < ε) :
    {p : ℕ | p.Prime ∧ ε ≤ caCriticalParam p 1}.Finite := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine (Finset.finite_toSet (Finset.range (⌈1 / (ε * Real.log 2)⌉₊ + 1))).subset fun p hp ↦ ?_
  simp only [Finset.mem_coe, Finset.mem_range]
  have hpr : p.Prime := hp.1
  have hp_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
  have hlog_ge : Real.log 2 ≤ Real.log (p : ℝ) := Real.log_le_log (by norm_num) hp_r
  have hlt1 : ε < 1 / ((p : ℝ) * Real.log (p : ℝ)) :=
    hp.2.trans_lt (caCriticalParam_one_lt_inv_mul_log hpr)
  have hlt2 : 1 / ((p : ℝ) * Real.log (p : ℝ)) ≤ 1 / ((p : ℝ) * Real.log 2) :=
    one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hlog_ge (by positivity))
  have hp_lt : (p : ℝ) < 1 / (ε * Real.log 2) := by
    have hmul : ε * ((p : ℝ) * Real.log 2) < 1 :=
      (lt_div_iff₀ (by positivity)).mp (hlt1.trans_le hlt2)
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hceil : (p : ℝ) < (⌈1 / (ε * Real.log 2)⌉₊ : ℝ) + 1 :=
    hp_lt.trans_le ((Nat.le_ceil _).trans (by linarith))
  exact_mod_cast hceil

/-- For every $\varepsilon > 0$, only finitely many primes have a critical parameter equal to
$\varepsilon$. -/
theorem caTiedPrimes_finite {ε : ℝ} (hε : 0 < ε) : (caTiedPrimes ε).Finite := by
  refine (finite_primes_caCriticalParam_one_ge hε).subset fun p hp ↦ ?_
  obtain ⟨hpr, a, ha, heq⟩ := hp
  exact ⟨hpr, heq ▸ caCriticalParam_antitone_right hpr le_rfl ha⟩

private lemma exists_caCriticalParam_succ_le {p : ℕ} {ε : ℝ} (hp : p.Prime) (hε : 0 < ε) :
    ∃ a : ℕ, caCriticalParam p (a + 1) ≤ ε := by
  have hev := (tendsto_caCriticalParam_atTop hp).eventually (Iio_mem_nhds hε)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  exact ⟨N, (hN (N + 1) (by omega)).le⟩

private noncomputable def caMinExp (ε : ℝ) (p : ℕ) : ℕ :=
  if h : p.Prime ∧ 0 < ε then Nat.find (exists_caCriticalParam_succ_le h.1 h.2) else 0

private lemma caMinExp_spec {ε : ℝ} {p : ℕ} (hp : p.Prime) (hε : 0 < ε) :
    caCriticalParam p (caMinExp ε p + 1) ≤ ε ∧
      (1 ≤ caMinExp ε p → ε < caCriticalParam p (caMinExp ε p)) := by
  have hcond : p.Prime ∧ 0 < ε := ⟨hp, hε⟩
  rw [caMinExp, dite_eq_left hcond]
  refine ⟨Nat.find_spec (exists_caCriticalParam_succ_le hp hε), fun h1 ↦ ?_⟩
  have hmin := Nat.find_min (exists_caCriticalParam_succ_le hp hε) (by omega :
    Nat.find (exists_caCriticalParam_succ_le hp hε) - 1 <
      Nat.find (exists_caCriticalParam_succ_le hp hε))
  rw [show Nat.find (exists_caCriticalParam_succ_le hp hε) - 1 + 1 =
    Nat.find (exists_caCriticalParam_succ_le hp hε) by omega] at hmin
  exact lt_of_not_ge hmin

private lemma caMinExp_eq_zero_iff {ε : ℝ} {p : ℕ} (hp : p.Prime) (hε : 0 < ε) :
    caMinExp ε p = 0 ↔ caCriticalParam p 1 ≤ ε := by
  have hcond : p.Prime ∧ 0 < ε := ⟨hp, hε⟩
  rw [caMinExp, dite_eq_left hcond, Nat.find_eq_zero]

private lemma caMinExp_succ_eq_iff_mem_tied {ε : ℝ} {p : ℕ} (hp : p.Prime) (hε : 0 < ε) :
    caCriticalParam p (caMinExp ε p + 1) = ε ↔ p ∈ caTiedPrimes ε := by
  constructor
  · intro heq
    exact ⟨hp, caMinExp ε p + 1, by omega, heq⟩
  · rintro ⟨_, a, ha, heq⟩
    have hle := (caMinExp_spec hp hε).1
    have hgt := (caMinExp_spec hp hε).2
    have h_eq : caMinExp ε p + 1 = a := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have := caCriticalParam_strictAnti_right hp (by omega) hlt
        linarith
      · have h1 : 1 ≤ caMinExp ε p := by omega
        have hlt_eps := hgt h1
        have hmono := caCriticalParam_antitone_right hp ha (by omega : a ≤ caMinExp ε p)
        linarith
    rwa [h_eq]

private lemma local_opt_iff_caMinExp {ε : ℝ} {p b : ℕ} (hp : p.Prime) (hε : 0 < ε) :
    ((1 ≤ b → ε ≤ caCriticalParam p b) ∧ caCriticalParam p (b + 1) ≤ ε) ↔
      b = caMinExp ε p ∨ (p ∈ caTiedPrimes ε ∧ b = caMinExp ε p + 1) := by
  have hspec := caMinExp_spec hp hε
  constructor
  · rintro ⟨h1, h2⟩
    rcases lt_trichotomy b (caMinExp ε p) with hlt | rfl | hgt
    · have hcond : p.Prime ∧ 0 < ε := ⟨hp, hε⟩
      rw [caMinExp, dite_eq_left hcond] at hlt
      exact absurd h2 (Nat.find_min (exists_caCriticalParam_succ_le hp hε) hlt)
    · exact Or.inl rfl
    · have h_eps : ε ≤ caCriticalParam p b := h1 (by omega)
      have h_eq_b : b = caMinExp ε p + 1 := by
        by_contra hne
        have hlt_b : caMinExp ε p + 1 < b := by omega
        have := caCriticalParam_strictAnti_right hp (by omega) hlt_b
        linarith
      subst h_eq_b
      have h_eq_eps : caCriticalParam p (caMinExp ε p + 1) = ε := le_antisymm hspec.1 h_eps
      exact Or.inr ⟨(caMinExp_succ_eq_iff_mem_tied hp hε).mp h_eq_eps, rfl⟩
  · rintro (rfl | ⟨htied, rfl⟩)
    · exact ⟨fun h1 ↦ (hspec.2 h1).le, hspec.1⟩
    · have h_eq := (caMinExp_succ_eq_iff_mem_tied hp hε).mpr htied
      refine ⟨fun _ ↦ h_eq.ge, ?_⟩
      exact (caCriticalParam_strictAnti_right hp (by omega) (Nat.lt_succ_self _)).le.trans hspec.1

private lemma factorization_prod_prime_pow {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (f : ℕ → ℕ)
    (p : ℕ) :
    (∏ q ∈ S, q ^ f q).factorization p = if p ∈ S then f p else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert q t hqt ih =>
    have hq_pr : q.Prime := hS q (Finset.mem_insert_self q t)
    have ht_pr : ∀ r ∈ t, r.Prime := fun r hr ↦ hS r (Finset.mem_insert_of_mem hr)
    have hq_ne : q ^ f q ≠ 0 := pow_ne_zero _ hq_pr.ne_zero
    have ht_ne : ∏ r ∈ t, r ^ f r ≠ 0 :=
      (Finset.prod_pos fun r hr ↦ pow_pos (ht_pr r hr).pos _).ne'
    rw [Finset.prod_insert hqt, Nat.factorization_mul hq_ne ht_ne, add_apply,
      hq_pr.factorization_pow, Finsupp.single_apply, ih ht_pr]
    by_cases hpq : p = q
    · subst hpq; simp [hqt]
    · simp [hpq]

/-- **Tied-prime powerset parametrization**: for every $\varepsilon > 0$, there exists a least
maximizer $N_0$ such that the set of all maximizers at $\varepsilon$ is precisely
$\{N_0 \cdot \prod_{p \in T} p \mid T \subseteq \mathrm{caTiedPrimes}(\varepsilon)\}$. -/
theorem isColossallyAbundantAt_eq_image_powerset {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, IsColossallyAbundantAt ε N₀ ∧
      {m : ℕ | IsColossallyAbundantAt ε m} =
        (fun T : Finset ℕ ↦ N₀ * ∏ p ∈ T, p) ''
          {T : Finset ℕ | (T : Set ℕ) ⊆ caTiedPrimes ε} := by
  classical
  have hfin_pos : {p : ℕ | p.Prime ∧ ε < caCriticalParam p 1}.Finite :=
    (finite_primes_caCriticalParam_one_ge hε).subset fun p hp ↦ ⟨hp.1, hp.2.le⟩
  set P := hfin_pos.toFinset
  have hP_prime : ∀ p ∈ P, p.Prime := fun p hp ↦ (hfin_pos.mem_toFinset.mp hp).1
  set N₀ := ∏ p ∈ P, p ^ caMinExp ε p
  have hN₀_pos : 0 < N₀ := Finset.prod_pos fun p hp ↦ pow_pos (hP_prime p hp).pos _
  have hN₀_fac : ∀ p : ℕ, p.Prime → N₀.factorization p = caMinExp ε p := fun p hp ↦ by
    rw [factorization_prod_prime_pow hP_prime (caMinExp ε) p]
    split_ifs with hpP
    · rfl
    · have hnot : ¬ ε < caCriticalParam p 1 := fun hlt ↦
        hpP (hfin_pos.mem_toFinset.mpr ⟨hp, hlt⟩)
      exact ((caMinExp_eq_zero_iff hp hε).mpr (le_of_not_gt hnot)).symm
  have hN₀_ca : IsColossallyAbundantAt ε N₀ := by
    rw [isColossallyAbundantAt_iff_factorization hN₀_pos]
    intro p hp
    rw [hN₀_fac p hp]
    exact (local_opt_iff_caMinExp hp hε).mpr (Or.inl rfl)
  refine ⟨N₀, hN₀_ca, ?_⟩
  ext m
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · intro hm
    have hfin_tied := caTiedPrimes_finite hε
    set T := hfin_tied.toFinset.filter (fun p ↦ m.factorization p = caMinExp ε p + 1)
    have hT_sub : (T : Set ℕ) ⊆ caTiedPrimes ε := fun p hp ↦
      hfin_tied.mem_toFinset.mp (Finset.mem_filter.mp hp).1
    have hT_prime : ∀ p ∈ T, p.Prime := fun p hp ↦ (hT_sub hp).1
    have hprod_pos : 0 < ∏ p ∈ T, p := Finset.prod_pos fun p hp ↦ (hT_prime p hp).pos
    have hprod_fac : ∀ p : ℕ, (∏ q ∈ T, q).factorization p = if p ∈ T then 1 else 0 := fun p ↦ by
      simpa using factorization_prod_prime_pow hT_prime (fun _ ↦ 1) p
    refine ⟨T, hT_sub, ?_⟩
    symm
    refine Nat.eq_of_factorization_eq hm.ne_zero (mul_ne_zero hN₀_pos.ne' hprod_pos.ne') fun p ↦ ?_
    by_cases hp : p.Prime
    · rw [Nat.factorization_mul hN₀_pos.ne' hprod_pos.ne', add_apply, hN₀_fac p hp,
        hprod_fac p]
      have hloc := (local_opt_iff_caMinExp hp hε).mp
        ((isColossallyAbundantAt_iff_factorization hm.pos).mp hm p hp)
      rcases hloc with heq | ⟨htied, heq⟩
      · have hpT : p ∉ T := by
          intro hmem
          have := (Finset.mem_filter.mp hmem).2
          omega
        simp [heq, hpT]
      · have hpT : p ∈ T := Finset.mem_filter.mpr ⟨hfin_tied.mem_toFinset.mpr htied, heq⟩
        simp [heq, hpT]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  · rintro ⟨T, hT_sub, rfl⟩
    have hT_prime : ∀ p ∈ T, p.Prime := fun p hp ↦ (hT_sub hp).1
    have hprod_pos : 0 < ∏ p ∈ T, p := Finset.prod_pos fun p hp ↦ (hT_prime p hp).pos
    rw [isColossallyAbundantAt_iff_factorization (mul_pos hN₀_pos hprod_pos)]
    intro p hp
    have hprod_fac : (∏ q ∈ T, q).factorization p = if p ∈ T then 1 else 0 := by
      simpa using factorization_prod_prime_pow hT_prime (fun _ ↦ 1) p
    rw [Nat.factorization_mul hN₀_pos.ne' hprod_pos.ne', add_apply, hN₀_fac p hp,
      hprod_fac, local_opt_iff_caMinExp hp hε]
    split_ifs with hpT
    · exact Or.inr ⟨hT_sub hpT, rfl⟩
    · exact Or.inl (Nat.add_zero _)

/-- For every $\varepsilon > 0$, there exists a maximizer of `caScore ε`. -/
theorem exists_isColossallyAbundantAt {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, IsColossallyAbundantAt ε n := by
  obtain ⟨N₀, hN₀, _⟩ := isColossallyAbundantAt_eq_image_powerset hε
  exact ⟨N₀, hN₀⟩

/-- For every $\varepsilon > 0$, the set of maximizers of `caScore ε` is finite. -/
theorem finite_isColossallyAbundantAt {ε : ℝ} (hε : 0 < ε) :
    {n : ℕ | IsColossallyAbundantAt ε n}.Finite := by
  obtain ⟨N₀, _, hset⟩ := isColossallyAbundantAt_eq_image_powerset hε
  rw [hset]
  have hfin_tied := caTiedPrimes_finite hε
  have hsub_fin : {T : Finset ℕ | (T : Set ℕ) ⊆ caTiedPrimes ε}.Finite := by
    refine (Finset.finite_toSet hfin_tied.toFinset.powerset).subset fun T hT ↦ ?_
    simp only [Finset.mem_coe, Finset.mem_powerset]
    intro p hp
    exact hfin_tied.mem_toFinset.mpr (hT hp)
  exact hsub_fin.image _

/-- When no prime has a critical parameter equal to $\varepsilon > 0$, the maximizer of
`caScore ε` is unique. -/
theorem existsUnique_isColossallyAbundantAt {ε : ℝ} (hε : 0 < ε) (hS : caTiedPrimes ε = ∅) :
    ∃! n : ℕ, IsColossallyAbundantAt ε n := by
  obtain ⟨N₀, hN₀, hset⟩ := isColossallyAbundantAt_eq_image_powerset hε
  refine ⟨N₀, hN₀, fun m hm ↦ ?_⟩
  have hm_mem : m ∈ {k : ℕ | IsColossallyAbundantAt ε k} := hm
  rw [hset] at hm_mem
  obtain ⟨T, hT, rfl⟩ := hm_mem
  have hT_empty : T = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    have := hT hp
    rw [hS] at this
    exact this
  simp [hT_empty]

/-- When exactly one prime $p$ hits $\varepsilon > 0$, there are exactly two maximizers:
$N_0$ and $p N_0$. -/
theorem isColossallyAbundantAt_of_caTiedPrimes_singleton {ε : ℝ} {p : ℕ} (hε : 0 < ε)
    (hS : caTiedPrimes ε = {p}) :
    ∃ N₀ : ℕ, IsColossallyAbundantAt ε N₀ ∧ N₀ < p * N₀ ∧
      {m : ℕ | IsColossallyAbundantAt ε m} = {N₀, p * N₀} := by
  have hp_pr : p.Prime := (show p ∈ caTiedPrimes ε by rw [hS]; rfl).1
  obtain ⟨N₀, hN₀, hset⟩ := isColossallyAbundantAt_eq_image_powerset hε
  refine ⟨N₀, hN₀, lt_mul_of_one_lt_left hN₀.pos hp_pr.one_lt, ?_⟩
  rw [hset]
  ext m
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨T, hT, rfl⟩
    have hsub : T ⊆ {p} := fun q hq ↦ by
      have := hT hq
      rw [hS] at this
      exact Finset.mem_singleton.mpr this
    rcases Finset.subset_singleton_iff.mp hsub with rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inr (by simp [mul_comm])
  · rintro (rfl | rfl)
    · exact ⟨∅, by simp, by simp⟩
    · refine ⟨{p}, ?_, by simp [mul_comm]⟩
      rw [Finset.coe_singleton, hS]

/-- When exactly two primes $p < q$ hit $\varepsilon > 0$, there are four maximizers
$N_0 < p N_0 < q N_0 < p q N_0$, and the middle quotient is $(q N_0) / (p N_0) = q / p$. -/
theorem isColossallyAbundantAt_of_caTiedPrimes_pair {ε : ℝ} {p q : ℕ} (hε : 0 < ε)
    (hpq : p < q) (hS : caTiedPrimes ε = {p, q}) :
    ∃ N₀ : ℕ, IsColossallyAbundantAt ε N₀ ∧
      N₀ < p * N₀ ∧ p * N₀ < q * N₀ ∧ q * N₀ < p * q * N₀ ∧
      ((q * N₀ : ℕ) : ℝ) / ((p * N₀ : ℕ) : ℝ) = (q : ℝ) / (p : ℝ) ∧
      {m : ℕ | IsColossallyAbundantAt ε m} = {N₀, p * N₀, q * N₀, p * q * N₀} := by
  have hp_pr : p.Prime := (show p ∈ caTiedPrimes ε by rw [hS]; exact Or.inl rfl).1
  have hq_pr : q.Prime := (show q ∈ caTiedPrimes ε by rw [hS]; exact Or.inr rfl).1
  obtain ⟨N₀, hN₀, hset⟩ := isColossallyAbundantAt_eq_image_powerset hε
  have hN₀_pos : 0 < N₀ := hN₀.pos
  have hN₀_r : (N₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN₀.ne_zero
  refine ⟨N₀, hN₀, lt_mul_of_one_lt_left hN₀_pos hp_pr.one_lt,
    Nat.mul_lt_mul_of_pos_right hpq hN₀_pos, ?_, ?_, ?_⟩
  · calc q * N₀ = 1 * (q * N₀) := (one_mul _).symm
      _ < p * (q * N₀) := Nat.mul_lt_mul_of_pos_right hp_pr.one_lt (mul_pos hq_pr.pos hN₀_pos)
      _ = p * q * N₀ := (mul_assoc p q N₀).symm
  · push_cast
    exact mul_div_mul_right (q : ℝ) (p : ℝ) hN₀_r
  · rw [hset]
    ext m
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨T, hT, rfl⟩
      have hsub : T ⊆ {p, q} := fun r hr ↦ by
        have := hT hr
        rw [hS] at this
        simpa using this
      by_cases hpT : p ∈ T <;> by_cases hqT : q ∈ T
      · have hTeq : T = {p, q} :=
          Finset.Subset.antisymm hsub fun r hr ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with rfl | rfl <;> assumption
        subst hTeq
        rw [Finset.prod_pair hpq.ne]
        exact Or.inr (Or.inr (Or.inr (by ring)))
      · have hTeq : T = {p} := by
          ext r; simp only [Finset.mem_singleton]
          refine ⟨fun hr ↦ ?_, fun hr ↦ hr ▸ hpT⟩
          have hmem := hsub hr
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl
          · rfl
          · exact absurd hr hqT
        subst hTeq
        exact Or.inr (Or.inl (by simp [mul_comm]))
      · have hTeq : T = {q} := by
          ext r; simp only [Finset.mem_singleton]
          refine ⟨fun hr ↦ ?_, fun hr ↦ hr ▸ hqT⟩
          have hmem := hsub hr
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl
          · exact absurd hr hpT
          · rfl
        subst hTeq
        exact Or.inr (Or.inr (Or.inl (by simp [mul_comm])))
      · have hTeq : T = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro r hr
          have hmem := hsub hr
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl
          · exact hpT hr
          · exact hqT hr
        subst hTeq
        exact Or.inl (by simp)
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨∅, by simp, by simp⟩
      · refine ⟨{p}, ?_, by simp [mul_comm]⟩
        intro r hr
        rw [Finset.mem_coe, Finset.mem_singleton] at hr
        rw [hS, hr]; exact Or.inl rfl
      · refine ⟨{q}, ?_, by simp [mul_comm]⟩
        intro r hr
        rw [Finset.mem_coe, Finset.mem_singleton] at hr
        rw [hS, hr]; exact Or.inr rfl
      · refine ⟨{p, q}, ?_, by rw [Finset.prod_pair hpq.ne]; ring⟩
        intro r hr
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hr
        rw [hS]; exact hr

/-- There are infinitely many colossally abundant numbers. -/
theorem infinite_isColossallyAbundant : {n : ℕ | n.IsColossallyAbundant}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun B ↦ ?_
  obtain ⟨p, hpB, hp_pr⟩ := Nat.exists_infinite_primes (B + 1)
  have hε : 0 < caCriticalParam p 1 / 2 := half_pos (caCriticalParam_pos hp_pr le_rfl)
  obtain ⟨n, hn⟩ := exists_isColossallyAbundantAt hε
  have hp_dvd : p ∣ n := by
    by_contra hndvd
    have hfac0 : n.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hndvd
    have hle := ((isColossallyAbundantAt_iff_factorization hn.pos).mp hn p hp_pr).2
    rw [hfac0] at hle
    have hpos := caCriticalParam_pos hp_pr le_rfl
    linarith
  have hle_n : p ≤ n := Nat.le_of_dvd hn.pos hp_dvd
  exact ⟨n, ⟨caCriticalParam p 1 / 2, hε, hn⟩, by omega⟩

end AlaogluErdosStructure

section GeometryAndIncrementalLaws

/-- Musin's logarithmic plane point $(\log n, -\log I(n)) = (\log n, \log n - \log \sigma_1(n))$
associated to a natural number $n$. -/
noncomputable def caLogPoint (n : ℕ) : ℝ × ℝ :=
  (Real.log (n : ℝ), -Real.log (n.abundancyIndex : ℝ))

/-- Definitional unfolding of `Nat.caLogPoint`. -/
theorem caLogPoint_def (n : ℕ) :
    caLogPoint n = (Real.log (n : ℝ), -Real.log (n.abundancyIndex : ℝ)) := rfl

@[simp] theorem caLogPoint_zero : caLogPoint 0 = (0, 0) := by
  simp [caLogPoint]

@[simp] theorem caLogPoint_one : caLogPoint 1 = (0, 0) := by
  simp [caLogPoint]

/-- For nonzero $n$, the vertical coordinate of `caLogPoint n` is $\log n - \log \sigma_1(n)$. -/
theorem caLogPoint_snd_eq_sub_log_sigma {n : ℕ} (hn : n ≠ 0) :
    (caLogPoint n).2 = Real.log (n : ℝ) - Real.log (σ 1 n : ℝ) := by
  have hσ : (σ 1 n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ArithmeticFunction.sigma_pos 1 n hn).ne'
  have hn_r : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [caLogPoint, abundancyIndex_eq_sigma_one_div, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
    Real.log_div hσ hn_r]
  ring

/-- **Musin's lower supporting-line characterization**: for $n > 0$ and
$\varepsilon \in \mathbb{R}$, `IsColossallyAbundantAt ε n` holds iff `caLogPoint n` minimizes
the linear functional $y + \varepsilon x$ (i.e., lies on a lower supporting line of slope
$-\varepsilon$) over all positive integers. -/
theorem isColossallyAbundantAt_iff_supporting_line {ε : ℝ} {n : ℕ} (hn : 0 < n) :
    IsColossallyAbundantAt ε n ↔
      ∀ m : ℕ, 0 < m →
        (caLogPoint n).2 + ε * (caLogPoint n).1 ≤ (caLogPoint m).2 + ε * (caLogPoint m).1 := by
  rw [isColossallyAbundantAt_def, and_iff_right hn]
  refine forall₂_congr fun m hm ↦ ?_
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hIm : (0 : ℝ) < (m.abundancyIndex : ℝ) := by exact_mod_cast abundancyIndex_pos hm
  have hIn : (0 : ℝ) < (n.abundancyIndex : ℝ) := by exact_mod_cast abundancyIndex_pos hn
  have hrm : (0 : ℝ) < (m : ℝ) ^ ε := Real.rpow_pos_of_pos hm_pos ε
  have hrn : (0 : ℝ) < (n : ℝ) ^ ε := Real.rpow_pos_of_pos hn_pos ε
  rw [← Real.log_le_log_iff (caScore_pos hm) (caScore_pos hn), caScore, caScore,
    Real.log_div hIm.ne' hrm.ne', Real.log_div hIn.ne' hrn.ne',
    Real.log_rpow hm_pos, Real.log_rpow hn_pos, caLogPoint, caLogPoint]
  constructor <;> intro h <;> linarith

/-- The horizontal logarithmic coordinate of `caLogPoint` is strictly increasing on positive
integers. -/
theorem caLogPoint_fst_lt_of_lt {m n : ℕ} (hm : 0 < m) (hmn : m < n) :
    (caLogPoint m).1 < (caLogPoint n).1 := by
  rw [caLogPoint_def, caLogPoint_def]
  exact Real.log_lt_log (Nat.cast_pos.mpr hm) (Nat.cast_lt.mpr hmn)

/-- Tied maximizers at parameter $\varepsilon \in \mathbb{R}$ attain the exact same linear
functional value $y + \varepsilon x$ on Musin's lower supporting line of slope $-\varepsilon$. -/
theorem supporting_line_eq_of_isColossallyAbundantAt {ε : ℝ} {m n : ℕ}
    (hm : IsColossallyAbundantAt ε m) (hn : IsColossallyAbundantAt ε n) :
    (caLogPoint m).2 + ε * (caLogPoint m).1 = (caLogPoint n).2 + ε * (caLogPoint n).1 := by
  have hm_line := (isColossallyAbundantAt_iff_supporting_line hm.pos).mp hm n hn.pos
  have hn_line := (isColossallyAbundantAt_iff_supporting_line hn.pos).mp hn m hm.pos
  exact le_antisymm hm_line hn_line

/-- Every affine combination (and in particular every segment point $0 \le t \le 1$) between two
maximizers at parameter $\varepsilon \in \mathbb{R}$ lies on the same lower supporting line of
slope $-\varepsilon$. -/
theorem supporting_line_segment_of_isColossallyAbundantAt {ε : ℝ} {m n : ℕ}
    (hm : IsColossallyAbundantAt ε m) (hn : IsColossallyAbundantAt ε n) (t : ℝ) :
    let p := (1 - t) • caLogPoint m + t • caLogPoint n
    p.2 + ε * p.1 = (caLogPoint m).2 + ε * (caLogPoint m).1 ∧
      ∀ k : ℕ, 0 < k → p.2 + ε * p.1 ≤ (caLogPoint k).2 + ε * (caLogPoint k).1 := by
  have heq := supporting_line_eq_of_isColossallyAbundantAt hm hn
  have hm_line := (isColossallyAbundantAt_iff_supporting_line hm.pos).mp hm
  have hval : ((1 - t) • caLogPoint m + t • caLogPoint n).2 +
        ε * ((1 - t) • caLogPoint m + t • caLogPoint n).1 =
      (caLogPoint m).2 + ε * (caLogPoint m).1 := by
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.fst_add, Prod.smul_fst]
    linear_combination t * (-heq)
  exact ⟨hval, fun k hk ↦ hval ▸ hm_line k hk⟩

/-- **Exposed vertex property**: if $n$ is the unique maximizer of `caScore ε`, then
`caLogPoint n` lies strictly below the supporting line through `caLogPoint n` at every other
positive integer $m \ne n$. -/
theorem supporting_line_lt_of_unique_isColossallyAbundantAt {ε : ℝ} {n : ℕ}
    (hn : IsColossallyAbundantAt ε n) (huniq : ∀ m : ℕ, IsColossallyAbundantAt ε m → m = n)
    {m : ℕ} (hm : 0 < m) (hmn : m ≠ n) :
    (caLogPoint n).2 + ε * (caLogPoint n).1 < (caLogPoint m).2 + ε * (caLogPoint m).1 := by
  have hnot : ¬ IsColossallyAbundantAt ε m := fun hca ↦ hmn (huniq m hca)
  rw [isColossallyAbundantAt_iff_supporting_line hm] at hnot
  push Not at hnot
  obtain ⟨k, hk, hkm⟩ := hnot
  exact ((isColossallyAbundantAt_iff_supporting_line hn.pos).mp hn k hk).trans_lt hkm

/-- When no prime critical parameter hits $\varepsilon > 0$, any maximizer $n$ at $\varepsilon$
defines an exposed vertex of the lower convex hull of logarithmic points. -/
theorem supporting_line_lt_of_caTiedPrimes_empty {ε : ℝ} (hε : 0 < ε) (hS : caTiedPrimes ε = ∅)
    {n m : ℕ} (hn : IsColossallyAbundantAt ε n) (hm : 0 < m) (hmn : m ≠ n) :
    (caLogPoint n).2 + ε * (caLogPoint n).1 < (caLogPoint m).2 + ε * (caLogPoint m).1 := by
  obtain ⟨n₀, _, huniq⟩ := existsUnique_isColossallyAbundantAt hε hS
  exact supporting_line_lt_of_unique_isColossallyAbundantAt hn
    (fun k hk ↦ (huniq k hk).trans (huniq n hn).symm) hm hmn

/-- Incremental logarithm update upon multiplying a nonzero $n$ by a prime $p$:
$\log(p n) = \log n + \log p$. -/
theorem log_mul_prime {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
    Real.log ((p * n : ℕ) : ℝ) = Real.log (n : ℝ) + Real.log (p : ℝ) := by
  rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr hp.ne_zero) (Nat.cast_ne_zero.mpr hn),
    add_comm]

/-- Incremental abundancy-index update upon multiplying a nonzero $n$ by a prime $p$ with current
exponent $a = v_p(n)$:
$I(p n) = I(n) \cdot (p^{a + 2} - 1) / (p^{a + 2} - p)$. -/
theorem abundancyIndex_mul_prime {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
    ((p * n).abundancyIndex : ℝ) =
      (n.abundancyIndex : ℝ) *
        (((p : ℝ) ^ (n.factorization p + 2) - 1) /
          ((p : ℝ) ^ (n.factorization p + 2) - (p : ℝ))) := by
  set a := n.factorization p
  have hpn_ne : p * n ≠ 0 := mul_ne_zero hp.ne_zero hn
  have hp_mem : p ∈ (p * n).primeFactors :=
    mem_primeFactors.mpr ⟨hp, dvd_mul_right p n, hpn_ne⟩
  have hfac : (p * n).factorization p = a + 1 := by
    rw [Nat.factorization_mul hp.ne_zero hn, add_apply, hp.factorization_self]
    omega
  have hdiv : p * n / p = n := Nat.mul_div_cancel_left n hp.pos
  have hmul : ((p ^ a).abundancyIndex : ℝ) * ((p * n).abundancyIndex : ℝ) =
      ((p ^ (a + 1)).abundancyIndex : ℝ) * (n.abundancyIndex : ℝ) := by
    have hq := abundancyIndex_mul_div_prime hp_mem
    rw [hfac, hdiv, Nat.add_sub_cancel] at hq
    exact_mod_cast hq
  have hIa_pos : (0 : ℝ) < ((p ^ a).abundancyIndex : ℝ) := by
    exact_mod_cast abundancyIndex_pos (pow_pos hp.pos a)
  rw [← abundancyIndex_prime_pow_succ_div hp a]
  field_simp [hIa_pos.ne']
  linarith

/-- Incremental log-abundancy update upon multiplying a nonzero $n$ by a prime $p$ with current
exponent $a = v_p(n)$:
$\log I(p n) = \log I(n) + \varepsilon(p, a + 1) \log p$. -/
theorem log_abundancyIndex_mul_prime {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
    Real.log ((p * n).abundancyIndex : ℝ) =
      Real.log (n.abundancyIndex : ℝ) +
        caCriticalParam p (n.factorization p + 1) * Real.log (p : ℝ) := by
  have hIn : (0 : ℝ) < (n.abundancyIndex : ℝ) := by
    exact_mod_cast abundancyIndex_pos (Nat.pos_of_ne_zero hn)
  have hrat : 0 < ((p : ℝ) ^ (n.factorization p + 2) - 1) /
      ((p : ℝ) ^ (n.factorization p + 2) - (p : ℝ)) :=
    zero_lt_one.trans (one_lt_criticalRatio hp (by omega))
  have hlogp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
  rw [abundancyIndex_mul_prime hn hp, Real.log_mul hIn.ne' hrat.ne', caCriticalParam,
    show n.factorization p + 1 + 1 = n.factorization p + 2 by omega, div_mul_cancel₀ _ hlogp]

end GeometryAndIncrementalLaws

section ConcreteWitnesses

private lemma prod_prime_pow_list_pos {L : List (ℕ × ℕ)} (hL : ∀ x ∈ L, x.1.Prime) :
    0 < (L.map fun x : ℕ × ℕ ↦ x.1 ^ x.2).prod := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_pos (pow_pos (hL a (by simp)).pos _) (ih fun x hx ↦ hL x (by simp [hx]))

private lemma mem_map_fst_of_dvd_prod_prime_pow {L : List (ℕ × ℕ)} (hL : ∀ x ∈ L, x.1.Prime)
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ (L.map fun x : ℕ × ℕ ↦ x.1 ^ x.2).prod) :
    p ∈ L.map Prod.fst := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.prod_nil] at hdvd
    exact absurd (Nat.le_of_dvd zero_lt_one hdvd) hp.one_lt.not_ge
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons] at hdvd ⊢
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · have ha_pr : a.1.Prime := hL a (by simp)
      exact List.mem_cons.mpr (Or.inl ((prime_dvd_prime_iff_eq hp ha_pr).mp (hp.dvd_of_dvd_pow h1)))
    · exact List.mem_cons_of_mem _ (ih (fun x hx ↦ hL x (by simp [hx])) h2)

private lemma factorization_prod_prime_pow_list {L : List (ℕ × ℕ)} (hL : ∀ x ∈ L, x.1.Prime)
    (hnodup : (L.map Prod.fst).Nodup) {p k : ℕ} (hmem : (p, k) ∈ L) :
    ((L.map fun x : ℕ × ℕ ↦ x.1 ^ x.2).prod).factorization p = k := by
  induction L with
  | nil => cases hmem
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons]
    have ha_pr : a.1.Prime := hL a (by simp)
    have ht_pr : ∀ x ∈ t, x.1.Prime := fun x hx ↦ hL x (by simp [hx])
    have ha_ne : a.1 ^ a.2 ≠ 0 := pow_ne_zero _ ha_pr.ne_zero
    have ht_ne : (t.map fun x : ℕ × ℕ ↦ x.1 ^ x.2).prod ≠ 0 := (prod_prime_pow_list_pos ht_pr).ne'
    rw [List.map_cons, List.nodup_cons] at hnodup
    rw [Nat.factorization_mul ha_ne ht_ne, add_apply, ha_pr.factorization_pow,
      Finsupp.single_apply]
    rcases List.mem_cons.mp hmem with rfl | htail
    · have hndvd : ¬ p ∣ (t.map fun x : ℕ × ℕ ↦ x.1 ^ x.2).prod := fun hdvd ↦
        hnodup.1 (mem_map_fst_of_dvd_prod_prime_pow ht_pr ha_pr hdvd)
      simp [Nat.factorization_eq_zero_of_not_dvd hndvd]
    · have hne : p ≠ a.1 := fun heq ↦
        hnodup.1 (heq ▸ List.mem_map.mpr ⟨(p, k), htail, rfl⟩)
      simp [hne, ih ht_pr hnodup.2 htail]

private lemma isColossallyAbundant_of_factor_list {n q r s : ℕ} (L : List (ℕ × ℕ))
    (hn : n = (L.map fun x : ℕ × ℕ ↦ x.1 ^ x.2).prod)
    (hr : 0 < r) (hs : 0 < s) (hq : q.Prime)
    (hq_bound : (q ^ 2 - 1) ^ s ≤ q ^ r * (q ^ 2 - q) ^ s)
    (hL_prime : ∀ x ∈ L, x.1.Prime ∧ x.1 < q)
    (hL_nodup : (L.map Prod.fst).Nodup)
    (hL_cover : ∀ p < q, p.Prime → p ∈ L.map Prod.fst)
    (hL_check : ∀ x ∈ L,
      (1 ≤ x.2 → x.1 ^ r * (x.1 ^ (x.2 + 1) - x.1) ^ s ≤ (x.1 ^ (x.2 + 1) - 1) ^ s) ∧
      (x.1 ^ (x.2 + 2) - 1) ^ s ≤ x.1 ^ r * (x.1 ^ (x.2 + 2) - x.1) ^ s) :
    n.IsColossallyAbundant := by
  subst hn
  have hL_pr : ∀ x ∈ L, x.1.Prime := fun x hx ↦ (hL_prime x hx).1
  have hpos : 0 < (L.map fun x : ℕ × ℕ ↦ x.1 ^ x.2).prod := prod_prime_pow_list_pos hL_pr
  have hε : 0 < (r : ℝ) / (s : ℝ) := _root_.div_pos (Nat.cast_pos.mpr hr) (Nat.cast_pos.mpr hs)
  refine ⟨(r : ℝ) / (s : ℝ), hε, (isColossallyAbundantAt_iff_factorization hpos).mpr fun p hp ↦ ?_⟩
  by_cases hlt : p < q
  · obtain ⟨⟨p', k⟩, hmem, hp'⟩ := List.mem_map.mp (hL_cover p hlt hp)
    dsimp only at hp'
    subst hp'
    have hfac := factorization_prod_prime_pow_list hL_pr hL_nodup hmem
    obtain ⟨h1, h2⟩ := hL_check (p', k) hmem
    rw [hfac]
    exact ⟨fun ha1 ↦ (rat_div_le_caCriticalParam_iff hp ha1 hs).mpr (h1 ha1),
      (caCriticalParam_le_rat_div_iff hp (by omega) hs).mpr h2⟩
  · have hndvd : ¬ p ∣ (L.map fun x : ℕ × ℕ ↦ x.1 ^ x.2).prod := by
      intro hdvd
      obtain ⟨x, hxL, hxp⟩ := List.mem_map.mp (mem_map_fst_of_dvd_prod_prime_pow hL_pr hp hdvd)
      exact hlt (hxp ▸ (hL_prime x hxL).2)
    have hfac0 : ((L.map fun x : ℕ × ℕ ↦ x.1 ^ x.2).prod).factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd hndvd
    rw [hfac0, zero_add]
    refine ⟨fun ha1 ↦ by omega, ?_⟩
    have hq_le : caCriticalParam q 1 ≤ (r : ℝ) / (s : ℝ) :=
      (caCriticalParam_le_rat_div_iff hq le_rfl hs).mpr hq_bound
    rcases eq_or_lt_of_le (le_of_not_gt hlt) with rfl | hqp
    · exact hq_le
    · exact (caCriticalParam_strictAnti_left hq hp hqp le_rfl).le.trans hq_le

/-- $1$ is colossally abundant (witnessed at $\varepsilon = 1$). -/
theorem isColossallyAbundant_one : (1 : ℕ).IsColossallyAbundant :=
  isColossallyAbundant_of_factor_list [] (by norm_num) (r := 1) (s := 1) (q := 2)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by simp)

/-- $2$ is colossally abundant (witnessed at $\varepsilon = 1 / 2$). -/
theorem isColossallyAbundant_two : (2 : ℕ).IsColossallyAbundant :=
  isColossallyAbundant_of_factor_list [(2, 1)] (by norm_num) (r := 1) (s := 2) (q := 3)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]; norm_num)

/-- $6$ is colossally abundant (witnessed at $\varepsilon = 1 / 4$). -/
theorem isColossallyAbundant_six : (6 : ℕ).IsColossallyAbundant :=
  isColossallyAbundant_of_factor_list [(2, 1), (3, 1)] (by norm_num) (r := 1) (s := 4) (q := 5)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq];
        norm_num)

/-- $12$ is colossally abundant (witnessed at $\varepsilon = 1 / 5$). -/
theorem isColossallyAbundant_twelve : (12 : ℕ).IsColossallyAbundant :=
  isColossallyAbundant_of_factor_list [(2, 2), (3, 1)] (by norm_num) (r := 1) (s := 5) (q := 5)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq];
        norm_num)

/-- $60$ is colossally abundant (witnessed at $\varepsilon = 1 / 10$). -/
theorem isColossallyAbundant_60 : (60 : ℕ).IsColossallyAbundant :=
  isColossallyAbundant_of_factor_list [(2, 2), (3, 1), (5, 1)] (by norm_num) (r := 1) (s := 10)
    (q := 7) (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq];
        norm_num)

/-- $120$ is colossally abundant (witnessed at $\varepsilon = 1 / 12$). -/
theorem isColossallyAbundant_120 : (120 : ℕ).IsColossallyAbundant :=
  isColossallyAbundant_of_factor_list [(2, 3), (3, 1), (5, 1)] (by norm_num) (r := 1) (s := 12)
    (q := 7) (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq];
        norm_num)

/-- $360$ is colossally abundant (witnessed at $\varepsilon = 1 / 14$). -/
theorem isColossallyAbundant_360 : (360 : ℕ).IsColossallyAbundant :=
  isColossallyAbundant_of_factor_list [(2, 3), (3, 2), (5, 1)] (by norm_num) (r := 1) (s := 14)
    (q := 7) (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq];
        norm_num)

/-- $2520$ is colossally abundant (witnessed at $\varepsilon = 1 / 20$). -/
theorem isColossallyAbundant_2520 : (2520 : ℕ).IsColossallyAbundant :=
  isColossallyAbundant_of_factor_list [(2, 3), (3, 2), (5, 1), (7, 1)] (by norm_num) (r := 1)
    (s := 20) (q := 11) (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)
    (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq];
        norm_num)

/-- $5040$ is colossally abundant (witnessed at $\varepsilon = 1 / 25$). -/
theorem isColossallyAbundant_5040 : (5040 : ℕ).IsColossallyAbundant :=
  isColossallyAbundant_of_factor_list [(2, 4), (3, 2), (5, 1), (7, 1)] (by norm_num) (r := 1)
    (s := 25) (q := 11) (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)
    (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq];
        norm_num)

/-- $55440$ is colossally abundant (witnessed at $\varepsilon = 1 / 30$). -/
theorem isColossallyAbundant_55440 : (55440 : ℕ).IsColossallyAbundant :=
  isColossallyAbundant_of_factor_list [(2, 4), (3, 2), (5, 1), (7, 1), (11, 1)] (by norm_num)
    (r := 1) (s := 30) (q := 13) (by decide) (by decide) (by decide) (by norm_num) (by decide)
    (by decide) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq];
        norm_num)

/-- $367567200 = 2^5 \cdot 3^3 \cdot 5^2 \cdot 7 \cdot 11 \cdot 13 \cdot 17$ is colossally abundant
(witnessed at $\varepsilon = 1 / 50$). -/
theorem isColossallyAbundant_367567200 : (367567200 : ℕ).IsColossallyAbundant :=
  isColossallyAbundant_of_factor_list
    [(2, 5), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1)] (by norm_num)
    (r := 1) (s := 50) (q := 19) (by decide) (by decide) (by decide) (by norm_num) (by decide)
    (by decide) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq];
        norm_num)

private lemma factorization_eq_of_dvd_not_dvd {n p k : ℕ} (hn : n ≠ 0) (hp : p.Prime)
    (h1 : p ^ k ∣ n) (h2 : ¬ p ^ (k + 1) ∣ n) : n.factorization p = k := by
  have hle : k ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn).mp h1
  have hlt : ¬ k + 1 ≤ n.factorization p := fun h ↦
    h2 ((hp.pow_dvd_iff_le_factorization hn).mpr h)
  omega

/-- $3$ is not colossally abundant (its $2$-adic valuation is $0 < 1 = v_3(3)$). -/
theorem not_isColossallyAbundant_three : ¬ (3 : ℕ).IsColossallyAbundant := by
  rintro ⟨ε, _, hε⟩
  have h := factorization_antitone_of_isColossallyAbundantAt hε Nat.prime_two Nat.prime_three
    (by decide)
  have h2 : (3 : ℕ).factorization 2 = 0 :=
    factorization_eq_of_dvd_not_dvd (by decide) Nat.prime_two (by norm_num) (by norm_num)
  have h3 : (3 : ℕ).factorization 3 = 1 :=
    factorization_eq_of_dvd_not_dvd (by decide) Nat.prime_three (by norm_num) (by norm_num)
  omega

/-- $4$ is not colossally abundant, since $\varepsilon(2, 2) < \varepsilon(3, 1)$. -/
theorem not_isColossallyAbundant_four : ¬ (4 : ℕ).IsColossallyAbundant := by
  rintro ⟨ε, _, hε⟩
  have hloc := (isColossallyAbundantAt_iff_factorization hε.pos).mp hε
  have h2 : (4 : ℕ).factorization 2 = 2 :=
    factorization_eq_of_dvd_not_dvd (by decide) Nat.prime_two (by norm_num) (by norm_num)
  have h3 : (4 : ℕ).factorization 3 = 0 :=
    factorization_eq_of_dvd_not_dvd (by decide) Nat.prime_three (by norm_num) (by norm_num)
  have h_ub : ε ≤ caCriticalParam 2 2 := by
    have := (hloc 2 Nat.prime_two).1 (by omega)
    rwa [h2] at this
  have h_lb : caCriticalParam 3 1 ≤ ε := by
    have := (hloc 3 Nat.prime_three).2
    rwa [h3] at this
  have h22 : caCriticalParam 2 2 ≤ (3 : ℝ) / 13 :=
    (caCriticalParam_le_rat_div_iff (p := 2) (a := 2) (r := 3) (s := 13)
      Nat.prime_two (by decide) (by decide)).mpr (by norm_num)
  have h31 : (1 : ℝ) / 4 ≤ caCriticalParam 3 1 := by
    simpa using (rat_div_le_caCriticalParam_iff (p := 3) (a := 1) (r := 1) (s := 4)
      Nat.prime_three (by decide) (by decide)).mpr (by norm_num)
  linarith

/-- $5$ is not colossally abundant (its $2$-adic valuation is $0 < 1 = v_5(5)$). -/
theorem not_isColossallyAbundant_five : ¬ (5 : ℕ).IsColossallyAbundant := by
  rintro ⟨ε, _, hε⟩
  have h := factorization_antitone_of_isColossallyAbundantAt hε Nat.prime_two Nat.prime_five
    (by decide)
  have h2 : (5 : ℕ).factorization 2 = 0 :=
    factorization_eq_of_dvd_not_dvd (by decide) Nat.prime_two (by norm_num) (by norm_num)
  have h5 : (5 : ℕ).factorization 5 = 1 :=
    factorization_eq_of_dvd_not_dvd (by decide) Nat.prime_five (by norm_num) (by norm_num)
  omega

end ConcreteWitnesses

end Nat
