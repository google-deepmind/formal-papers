module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.NumberTheory.DirichletCharacter.RamanujanSum
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-!
# Ternary Goldbach Singular Series and Uniform Positive Lower Bound

This module develops the local factors, partial sums, arithmetic multiplicativity, uniform decay
estimates, complex exponential-sum representation, and uniform positive lower bound on odd integers
for the truncated ternary Goldbach singular series
$$\mathfrak{S}_3(N, Q) = \sum_{1 \le q \le Q} \frac{\mu(q)\,c_q(N)}{\varphi(q)^3}.$$
Every declaration in this module is proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `megatheorem` declarations, zero
`@[megatheorem_corollary]` tags, zero `sorry`, and zero `native_decide`.

## Main declarations

- **Local factors and truncated singular series** (`namespace Goldbach`):
  - `Goldbach.ternarySingularTerm`, `Goldbach.ternarySingularTerm_def`,
    `Goldbach.ternarySingularTerm_zero`, `Goldbach.ternarySingularTerm_one`: the $q$-th local
    factor $g_N(q) = \mu(q)\,c_q(N) / \varphi(q)^3$ for $q \ge 1$ (with $g_N(0) = 0$).
  - `Goldbach.ternarySingularSeriesPartial`, `Goldbach.ternarySingularSeriesPartial_def`:
    the truncated ternary singular series $\mathfrak{S}_3(N, Q) = \sum_{1 \le q \le Q} g_N(q)$.
- **Arithmetic properties** (`namespace Goldbach`):
  - `Goldbach.ternarySingularTerm_eq_zero_of_not_squarefree`,
    `Goldbach.ternarySingularTerm_mul_of_coprime`: squarefree support and multiplicativity across
    coprime moduli.
  - `Goldbach.ternarySingularTerm_prime_dvd`, `Goldbach.ternarySingularTerm_prime_not_dvd`,
    `Goldbach.ternarySingularTerm_two_of_odd`, `Goldbach.ternarySingularTerm_two_of_even`:
    explicit prime-modulus and $2$-adic parity evaluations.
- **Uniform decay bounds** (`namespace Goldbach`):
  - `Goldbach.abs_ternarySingularTerm_le_inv_totient_sq`,
    `Goldbach.pow_three_le_thirtySix_mul_totient_pow_four`,
    `Goldbach.abs_ternarySingularTerm_le`: uniform bound $|g_N(q)| \le \varphi(q)^{-2}$ via
    Hölder's formula, the lower bound $q^3 \le 36\,\varphi(q)^4$ on squarefree integers, and the
    convergent majorant $|g_N(q)| \le 6\,q^{-3/2}$.
- **Uniform positive lower bound and uniform boundedness** (`namespace Goldbach`):
  - `Goldbach.prod_one_sub_inv_sq_eq`, `Goldbach.one_le_prod_one_add_ternarySingularTerm`:
    telescoping Euler-product lower bound $\prod_{p \le Q} (1 + g_N(p)) \ge 1$ for odd $N$ and
    $Q \ge 2$.
  - `Goldbach.exists_half_le_ternarySingularSeriesPartial`,
    `Goldbach.exists_abs_ternarySingularSeriesPartial_le`: existence of a threshold $Q_0 \ge 2$
    such that $\mathfrak{S}_3(N, Q) \ge 1 / 2$ uniformly for all $Q \ge Q_0$ and all odd $N$,
    together with a uniform absolute upper bound $|\mathfrak{S}_3(N, Q)| \le C$.
- **Complex exponential-sum bridge** (`namespace Goldbach`):
  - `Goldbach.sum_coprime_stdExp_neg_mul_div_eq`,
    `Goldbach.sum_Icc_moebius_div_totient_cube_mul_sum_stdExp`: identification of the major-arc
    reduced-residue exponential sum with Ramanujan's sum $c_q(N)$ and of the complex singular
    series sum with `Goldbach.ternarySingularSeriesPartial N Q`.

## References

* John M. Campbell, *On a problem on partitions into distinct primes*, arXiv:2610.19534 (2026)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Goldbach

/-! ### 1. Local Factors and Truncated Ternary Singular Series -/

/-- The $q$-th local factor of the ternary Goldbach singular series for $N \in \mathbb{N}$:
$$g_N(q) = \frac{\mu(q)\,c_q(N)}{\varphi(q)^3} \qquad (q \ge 1),$$
extended by $g_N(0) = 0$. -/
noncomputable def ternarySingularTerm (N q : ℕ) : ℝ :=
  if q = 0 then 0
  else ((ArithmeticFunction.moebius q : ℝ) * (ZMod.intRamanujanSum q N : ℝ)) /
    (q.totient : ℝ) ^ 3

/-- Definitional unfolding of `Goldbach.ternarySingularTerm`. -/
theorem ternarySingularTerm_def (N q : ℕ) :
    ternarySingularTerm N q =
      if q = 0 then 0
      else ((ArithmeticFunction.moebius q : ℝ) * (ZMod.intRamanujanSum q N : ℝ)) /
        (q.totient : ℝ) ^ 3 := by
  rfl

/-- At $q = 0$, `Goldbach.ternarySingularTerm N 0` vanishes by convention. -/
@[simp, grind =]
theorem ternarySingularTerm_zero (N : ℕ) : ternarySingularTerm N 0 = 0 := by
  simp [ternarySingularTerm]

/-- At $q = 1$, `Goldbach.ternarySingularTerm N 1` evaluates to $1$ for every $N \in \mathbb{N}$. -/
@[simp, grind =]
theorem ternarySingularTerm_one (N : ℕ) : ternarySingularTerm N 1 = 1 := by
  simp [ternarySingularTerm]

/-- The truncated ternary Goldbach singular series
$$\mathfrak{S}_3(N, Q) = \sum_{1 \le q \le Q} \frac{\mu(q)\,c_q(N)}{\varphi(q)^3}.$$ -/
noncomputable def ternarySingularSeriesPartial (N Q : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 Q, ternarySingularTerm N q

/-- Definitional unfolding of `Goldbach.ternarySingularSeriesPartial`. -/
theorem ternarySingularSeriesPartial_def (N Q : ℕ) :
    ternarySingularSeriesPartial N Q = ∑ q ∈ Finset.Icc 1 Q, ternarySingularTerm N q := by
  rfl

/-! ### 2. Arithmetic Properties of the Local Factors -/

/-- If $q$ is not squarefree, then `Goldbach.ternarySingularTerm N q` vanishes. -/
theorem ternarySingularTerm_eq_zero_of_not_squarefree {N q : ℕ} (hq : ¬ Squarefree q) :
    ternarySingularTerm N q = 0 := by
  rcases eq_or_ne q 0 with rfl | hq0
  · exact ternarySingularTerm_zero N
  · rw [ternarySingularTerm_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hq0),
      ArithmeticFunction.moebius_eq_zero_of_not_squarefree hq]
    simp

/-- For coprime $m, n \in \mathbb{N}$, `Goldbach.ternarySingularTerm N` is multiplicative:
$g_N(mn) = g_N(m)\,g_N(n)$. -/
theorem ternarySingularTerm_mul_of_coprime {N m n : ℕ} (h : m.Coprime n) :
    ternarySingularTerm N (m * n) = ternarySingularTerm N m * ternarySingularTerm N n := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  have hmn0 : m * n ≠ 0 := mul_ne_zero hm0 hn0
  rw [ternarySingularTerm_def, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hmn0),
    ternarySingularTerm_def, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hm0),
    ternarySingularTerm_def, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hn0),
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h,
    ZMod.intRamanujanSum_mul_of_coprime h (N : ℤ), Nat.totient_mul h]
  push_cast
  ring

private lemma intRamanujanSum_prime_dvd {N p : ℕ} (hp : p.Prime) (hdvd : p ∣ N) :
    ZMod.intRamanujanSum p N = ((p - 1 : ℕ) : ℤ) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  apply Int.cast_injective (α := ℂ)
  rw [← ZMod.ramanujanSum_natCast_eq_intRamanujanSum p N,
    (ZMod.natCast_eq_zero_iff N p).mpr hdvd, ZMod.ramanujanSum_prime]
  simp

private lemma intRamanujanSum_prime_not_dvd {N p : ℕ} (hp : p.Prime) (hdvd : ¬ p ∣ N) :
    ZMod.intRamanujanSum p N = -1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  apply Int.cast_injective (α := ℂ)
  have hne : (N : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff N p).mp hdvd
  rw [← ZMod.ramanujanSum_natCast_eq_intRamanujanSum p N, ZMod.ramanujanSum_prime,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
  norm_num

/-- At a prime $p \mid N$, the local singular-series factor evaluates to
$g_N(p) = -(p - 1)^{-2}$. -/
theorem ternarySingularTerm_prime_dvd {N p : ℕ} (hp : p.Prime) (hdvd : p ∣ N) :
    ternarySingularTerm N p = -(1 / ((p - 1 : ℕ) : ℝ) ^ 2) := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hp1 : ((p - 1 : ℕ) : ℝ) ≠ 0 := by
    have : 1 ≤ p - 1 := Nat.le_sub_one_of_lt hp.one_lt
    positivity
  rw [ternarySingularTerm_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hp0),
    ArithmeticFunction.moebius_apply_prime hp, intRamanujanSum_prime_dvd hp hdvd,
    Nat.totient_prime hp]
  push_cast
  field_simp

/-- At a prime $p \nmid N$, the local singular-series factor evaluates to
$g_N(p) = (p - 1)^{-3}$. -/
theorem ternarySingularTerm_prime_not_dvd {N p : ℕ} (hp : p.Prime) (hdvd : ¬ p ∣ N) :
    ternarySingularTerm N p = 1 / ((p - 1 : ℕ) : ℝ) ^ 3 := by
  have hp0 : p ≠ 0 := hp.ne_zero
  rw [ternarySingularTerm_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hp0),
    ArithmeticFunction.moebius_apply_prime hp, intRamanujanSum_prime_not_dvd hp hdvd,
    Nat.totient_prime hp]
  push_cast
  ring

/-- For odd $N$, the $2$-adic local factor is $g_N(2) = 1$. -/
theorem ternarySingularTerm_two_of_odd {N : ℕ} (hodd : Odd N) :
    ternarySingularTerm N 2 = 1 := by
  have hndvd : ¬ 2 ∣ N := by
    rcases hodd with ⟨k, rfl⟩
    omega
  rw [ternarySingularTerm_prime_not_dvd Nat.prime_two hndvd]
  norm_num

/-- For even $N$, the $2$-adic local factor is $g_N(2) = -1$. -/
theorem ternarySingularTerm_two_of_even {N : ℕ} (heven : Even N) :
    ternarySingularTerm N 2 = -1 := by
  have hdvd : 2 ∣ N := even_iff_two_dvd.mp heven
  rw [ternarySingularTerm_prime_dvd Nat.prime_two hdvd]
  norm_num

/-! ### 3. Uniform Decay Bounds -/

private lemma abs_moebius_le_one (n : ℕ) : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
  by_cases hn : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hn]
    push_cast
    rw [abs_pow, abs_neg, abs_one, one_pow]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hn]
    simp

private lemma abs_intRamanujanSum_le_totient (N q : ℕ) (hq : 1 ≤ q) :
    |(ZMod.intRamanujanSum q N : ℝ)| ≤ (q.totient : ℝ) := by
  have : NeZero q := ⟨by omega⟩
  rw [ZMod.intRamanujanSum_eq_holder (N := q) (N : ℤ), Int.cast_mul, Int.cast_natCast, abs_mul]
  have hnonneg : (0 : ℝ) ≤ ((q.totient / (q / Int.gcd (N : ℤ) q).totient : ℕ) : ℝ) :=
    Nat.cast_nonneg _
  rw [abs_of_nonneg hnonneg]
  calc |(ArithmeticFunction.moebius (q / Int.gcd (N : ℤ) q) : ℝ)| *
        ((q.totient / (q / Int.gcd (N : ℤ) q).totient : ℕ) : ℝ)
      ≤ 1 * (q.totient : ℝ) := by
        apply mul_le_mul (abs_moebius_le_one _)
        · exact_mod_cast Nat.div_le_self q.totient _
        · positivity
        · norm_num
    _ = (q.totient : ℝ) := one_mul _

/-- Uniform totient-square decay bound: for all $q \ge 1$ and $N \in \mathbb{N}$,
$|g_N(q)| \le \varphi(q)^{-2}$. -/
theorem abs_ternarySingularTerm_le_inv_totient_sq {N q : ℕ} (hq : 1 ≤ q) :
    |ternarySingularTerm N q| ≤ 1 / (q.totient : ℝ) ^ 2 := by
  by_cases hsq : Squarefree q
  · have hq0 : q ≠ 0 := by omega
    have hphi_pos : (0 : ℝ) < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
    rw [ternarySingularTerm_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hq0),
      abs_div, abs_mul, abs_pow, abs_of_pos hphi_pos]
    have hnum : |(ArithmeticFunction.moebius q : ℝ)| * |(ZMod.intRamanujanSum q N : ℝ)| ≤
        1 * (q.totient : ℝ) :=
      mul_le_mul (abs_moebius_le_one q) (abs_intRamanujanSum_le_totient N q hq)
        (abs_nonneg _) zero_le_one
    calc |(ArithmeticFunction.moebius q : ℝ)| * |(ZMod.intRamanujanSum q N : ℝ)| /
          (q.totient : ℝ) ^ 3
        ≤ (1 * (q.totient : ℝ)) / (q.totient : ℝ) ^ 3 :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = 1 / (q.totient : ℝ) ^ 2 := by
          field_simp
  · rw [ternarySingularTerm_eq_zero_of_not_squarefree hsq, abs_zero]
    positivity

private lemma prime_pow_three_le_weight_mul_sub_one_pow_four {p : ℕ} (hp : p.Prime) :
    p ^ 3 ≤ (if p = 2 then 9 else if p = 3 then 4 else 1) * (p - 1) ^ 4 := by
  rcases eq_or_ne p 2 with rfl | hp2
  · norm_num
  rcases eq_or_ne p 3 with rfl | hp3
  · norm_num
  have hp4 : p ≠ 4 := by
    rintro rfl
    exact absurd hp (by decide)
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    omega
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 5 := ⟨p - 5, by omega⟩
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp2),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hp3), one_mul, show m + 5 - 1 = m + 4 by omega]
  zify
  have hdiff : ((m : ℤ) + 4) ^ 4 - ((m : ℤ) + 5) ^ 3 =
      (m : ℤ) ^ 4 + 15 * (m : ℤ) ^ 3 + 81 * (m : ℤ) ^ 2 + 181 * (m : ℤ) + 131 := by ring
  have hnonneg : (0 : ℤ) ≤
      (m : ℤ) ^ 4 + 15 * (m : ℤ) ^ 3 + 81 * (m : ℤ) ^ 2 + 181 * (m : ℤ) + 131 := by
    positivity
  linarith

private lemma prod_primeWeight_le_thirtySix (S : Finset ℕ) :
    ∏ p ∈ S, (if p = 2 then 9 else if p = 3 then 4 else 1) ≤ 36 := by
  let w : ℕ → ℕ := fun p ↦ if p = 2 then 9 else if p = 3 then 4 else 1
  have hw_pos : ∀ p, 1 ≤ w p := fun p ↦ by
    dsimp [w]
    split_ifs <;> omega
  have hsub : S.filter (fun p ↦ p = 2 ∨ p = 3) ⊆ ({2, 3} : Finset ℕ) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hp ⊢
    exact hp.2
  calc ∏ p ∈ S, w p
      = (∏ p ∈ S.filter (fun p ↦ p = 2 ∨ p = 3), w p) *
          (∏ p ∈ S.filter (fun p ↦ ¬ (p = 2 ∨ p = 3)), w p) :=
        (Finset.prod_filter_mul_prod_filter_not S (fun p ↦ p = 2 ∨ p = 3) w).symm
    _ = (∏ p ∈ S.filter (fun p ↦ p = 2 ∨ p = 3), w p) * 1 := by
        congr 1
        refine Finset.prod_eq_one fun p hp ↦ ?_
        simp only [Finset.mem_filter, not_or] at hp
        dsimp [w]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp.2.1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hp.2.2)]
    _ = ∏ p ∈ S.filter (fun p ↦ p = 2 ∨ p = 3), w p := mul_one _
    _ ≤ ∏ p ∈ ({2, 3} : Finset ℕ), w p :=
        Finset.prod_le_prod_of_subset_of_one_le hsub fun p _ _ ↦ hw_pos p
    _ = 36 := by norm_num [w]

private lemma coprime_prod_of_notMem {p : ℕ} {S : Finset ℕ} (hp : p.Prime)
    (hS : ∀ x ∈ S, x.Prime) (hpS : p ∉ S) :
    p.Coprime (∏ x ∈ S, x) :=
  Nat.Coprime.prod_right fun x hx ↦
    (Nat.coprime_primes hp (hS x hx)).mpr (fun h ↦ hpS (h ▸ hx))

private lemma prod_primes_hom {M : Type*} [CommMonoid M] (f : ℕ → M)
    (hf1 : f 1 = 1) (hfmul : ∀ a b : ℕ, a.Coprime b → f (a * b) = f a * f b)
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    f (∏ p ∈ S, p) = ∏ p ∈ S, f p := by
  induction S using Finset.induction_on with
  | empty => simp [hf1]
  | insert p S hpS ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ x ∈ S, x.Prime := fun x hx ↦ hS x (Finset.mem_insert_of_mem hx)
    rw [Finset.prod_insert hpS, Finset.prod_insert hpS,
      hfmul p _ (coprime_prod_of_notMem hp hS' hpS), ih hS']

private lemma totient_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).totient = ∏ p ∈ S, (p - 1) := by
  rw [prod_primes_hom Nat.totient Nat.totient_one (fun _ _ h ↦ Nat.totient_mul h) hS]
  exact Finset.prod_congr rfl fun p hp ↦ Nat.totient_prime (hS p hp)

/-- For every squarefree natural number $q$, $q^3 \le 36\,\varphi(q)^4$. -/
theorem pow_three_le_thirtySix_mul_totient_pow_four {q : ℕ} (hq : Squarefree q) :
    q ^ 3 ≤ 36 * q.totient ^ 4 := by
  let S := q.primeFactors
  have hS : ∀ p ∈ S, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors hp
  have hprod : ∏ p ∈ S, p = q := Nat.prod_primeFactors_of_squarefree hq
  have hphi : q.totient = ∏ p ∈ S, (p - 1) := by
    rw [← hprod]
    exact totient_prod_primes hS
  let w : ℕ → ℕ := fun p ↦ if p = 2 then 9 else if p = 3 then 4 else 1
  calc q ^ 3
      = (∏ p ∈ S, p) ^ 3 := by rw [hprod]
    _ = ∏ p ∈ S, p ^ 3 := (Finset.prod_pow S 3 id).symm
    _ ≤ ∏ p ∈ S, w p * (p - 1) ^ 4 :=
        Finset.prod_le_prod fun p hp ↦
          prime_pow_three_le_weight_mul_sub_one_pow_four (hS p hp)
    _ = (∏ p ∈ S, w p) * (∏ p ∈ S, (p - 1) ^ 4) := Finset.prod_mul_distrib
    _ = (∏ p ∈ S, w p) * (∏ p ∈ S, (p - 1)) ^ 4 := by rw [Finset.prod_pow S 4 (fun p ↦ p - 1)]
    _ = (∏ p ∈ S, w p) * q.totient ^ 4 := by rw [hphi]
    _ ≤ 36 * q.totient ^ 4 := Nat.mul_le_mul_right _ (prod_primeWeight_le_thirtySix S)

/-- Uniform convergent majorant: for all $q \ge 1$ and $N \in \mathbb{N}$,
$|g_N(q)| \le 6 / q^{3/2}$. -/
theorem abs_ternarySingularTerm_le {N q : ℕ} (hq : 1 ≤ q) :
    |ternarySingularTerm N q| ≤ 6 / (q : ℝ) ^ (3 / 2 : ℝ) := by
  by_cases hsq : Squarefree q
  · have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have hphi_pos : (0 : ℝ) < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
    have hnat : (q : ℝ) ^ 3 ≤ 36 * (q.totient : ℝ) ^ 4 := by
      exact_mod_cast pow_three_le_thirtySix_mul_totient_pow_four hsq
    have hrpow_sq : ((q : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (q : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast ((q : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hq_pos.le]
      norm_num
    have hsq_le : ((q : ℝ) ^ (3 / 2 : ℝ)) ^ 2 ≤ (6 * (q.totient : ℝ) ^ 2) ^ 2 := by
      calc ((q : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (q : ℝ) ^ 3 := hrpow_sq
        _ ≤ 36 * (q.totient : ℝ) ^ 4 := hnat
        _ = (6 * (q.totient : ℝ) ^ 2) ^ 2 := by ring
    have hrpow_le : (q : ℝ) ^ (3 / 2 : ℝ) ≤ 6 * (q.totient : ℝ) ^ 2 :=
      le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq_le
    have hrpow_pos : (0 : ℝ) < (q : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hq_pos _
    have hinv_le : 1 / (q.totient : ℝ) ^ 2 ≤ 6 / (q : ℝ) ^ (3 / 2 : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hrpow_pos]
      linarith
    exact (abs_ternarySingularTerm_le_inv_totient_sq hq).trans hinv_le
  · rw [ternarySingularTerm_eq_zero_of_not_squarefree hsq, abs_zero]
    positivity

/-! ### 4. Uniform Positive Lower Bound for Odd $N$ and Uniform Boundedness -/

/-- Telescoping finite product identity: for every $M \ge 2$,
$$\prod_{2 \le m \le M} \left(1 - \frac{1}{m^2}\right) = \frac{M + 1}{2M}.$$ -/
theorem prod_one_sub_inv_sq_eq {M : ℕ} (hM : 2 ≤ M) :
    ∏ m ∈ Finset.Icc 2 M, (1 - 1 / (m : ℝ) ^ 2) = ((M : ℝ) + 1) / (2 * (M : ℝ)) := by
  induction M, hM using Nat.le_induction with
  | base =>
    simp
    norm_num
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnot : k + 1 ∉ Finset.Icc 2 k := by
      simp only [Finset.mem_Icc, not_and, not_le]
      intro _
      omega
    have hIcc : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.prod_insert hnot, ih]
    push_cast
    field_simp
    ring

private lemma prod_le_one_of_nonneg_of_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    calc f a * ∏ i ∈ s, f i
        ≤ 1 * ∏ i ∈ s, f i :=
          mul_le_mul_of_nonneg_right (h1 a (Finset.mem_insert_self a s))
            (Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
      _ = ∏ i ∈ s, f i := one_mul _
      _ ≤ 1 := ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))

private lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
      (le_trans (h0 a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

/-- Finite Euler-product lower bound: for every odd $N \in \mathbb{N}$ and every $Q \ge 2$,
$$1 \le \prod_{\substack{p \le Q \\ p \text{ prime}}} \left(1 + g_N(p)\right).$$ -/
theorem one_le_prod_one_add_ternarySingularTerm {N Q : ℕ} (hodd : Odd N) (hQ : 2 ≤ Q) :
    (1 : ℝ) ≤ ∏ p ∈ (Finset.Icc 1 Q).filter Nat.Prime, (1 + ternarySingularTerm N p) := by
  set P := (Finset.Icc 1 Q).filter Nat.Prime
  have h2P : 2 ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hQ⟩, Nat.prime_two⟩
  have hP_eq : P = insert 2 (P.erase 2) := (Finset.insert_erase h2P).symm
  rw [hP_eq, Finset.prod_insert (Finset.notMem_erase 2 P), ternarySingularTerm_two_of_odd hodd]
  have hterm_le : ∀ p ∈ P.erase 2,
      1 - 1 / ((p - 1 : ℕ) : ℝ) ^ 2 ≤ 1 + ternarySingularTerm N p := by
    intro p hp
    rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc] at hp
    rcases hp with ⟨hp2, ⟨_, _⟩, hp_prime⟩
    have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
      have := hp_prime.two_le
      exact Nat.cast_pos.mpr (by omega)
    by_cases hdvd : p ∣ N
    · rw [ternarySingularTerm_prime_dvd hp_prime hdvd]
      linarith
    · rw [ternarySingularTerm_prime_not_dvd hp_prime hdvd]
      have hpos1 : 0 ≤ 1 / ((p - 1 : ℕ) : ℝ) ^ 2 := by positivity
      have hpos2 : 0 ≤ 1 / ((p - 1 : ℕ) : ℝ) ^ 3 := by positivity
      linarith
  have hsub_nonneg : ∀ p ∈ P.erase 2, (0 : ℝ) ≤ 1 - 1 / ((p - 1 : ℕ) : ℝ) ^ 2 := by
    intro p hp
    rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc] at hp
    rcases hp with ⟨hp2, ⟨_, _⟩, hp_prime⟩
    have hp1_ge : (1 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by have := hp_prime.two_le; omega : 1 ≤ p - 1)
    have hsq_ge : (1 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) ^ 2 := one_le_pow₀ hp1_ge
    rw [sub_nonneg, div_le_one (by positivity)]
    exact hsq_ge
  have hprod_le1 : ∏ p ∈ P.erase 2, (1 - 1 / ((p - 1 : ℕ) : ℝ) ^ 2) ≤
      ∏ p ∈ P.erase 2, (1 + ternarySingularTerm N p) :=
    prod_le_prod_of_nonneg _ _ _ hsub_nonneg hterm_le
  set S := (P.erase 2).image (fun p ↦ p - 1)
  have hinj : Set.InjOn (fun p ↦ p - 1) (P.erase 2 : Set ℕ) := by
    intro p₁ hp₁ p₂ hp₂ h
    dsimp only at h
    rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc] at hp₁ hp₂
    have hp₁_ge : 1 ≤ p₁ := hp₁.2.1.1
    have hp₂_ge : 1 ≤ p₂ := hp₂.2.1.1
    omega
  have hprod_img : ∏ m ∈ S, (1 - 1 / (m : ℝ) ^ 2) =
      ∏ p ∈ P.erase 2, (1 - 1 / ((p - 1 : ℕ) : ℝ) ^ 2) :=
    Finset.prod_image hinj
  have hS_sub : S ⊆ Finset.Icc 2 Q := by
    intro m hm
    rw [Finset.mem_image] at hm
    rcases hm with ⟨p, hp, rfl⟩
    rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc] at hp
    rcases hp with ⟨hp2, ⟨_, hpQ⟩, hp_prime⟩
    have hp3 : 3 ≤ p := by
      have := hp_prime.two_le
      omega
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hIcc_le_S : ∏ m ∈ Finset.Icc 2 Q, (1 - 1 / (m : ℝ) ^ 2) ≤
      ∏ m ∈ S, (1 - 1 / (m : ℝ) ^ 2) := by
    rw [← Finset.prod_sdiff hS_sub, mul_comm]
    have hS_nonneg : 0 ≤ ∏ m ∈ S, (1 - 1 / (m : ℝ) ^ 2) := by
      rw [hprod_img]
      exact Finset.prod_nonneg hsub_nonneg
    have hsdiff_le_one : ∏ m ∈ Finset.Icc 2 Q \ S, (1 - 1 / (m : ℝ) ^ 2) ≤ 1 := by
      refine prod_le_one_of_nonneg_of_le_one _ _ (fun m hm ↦ ?_) (fun m hm ↦ ?_)
      · rw [Finset.mem_sdiff, Finset.mem_Icc] at hm
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
        rw [sub_nonneg, div_le_one (by positivity)]
        exact one_le_pow₀ hm1
      · rw [Finset.mem_sdiff, Finset.mem_Icc] at hm
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        have : 0 ≤ 1 / (m : ℝ) ^ 2 := by positivity
        linarith
    calc (∏ m ∈ S, (1 - 1 / (m : ℝ) ^ 2)) * ∏ m ∈ Finset.Icc 2 Q \ S, (1 - 1 / (m : ℝ) ^ 2)
        ≤ (∏ m ∈ S, (1 - 1 / (m : ℝ) ^ 2)) * 1 :=
          mul_le_mul_of_nonneg_left hsdiff_le_one hS_nonneg
      _ = ∏ m ∈ S, (1 - 1 / (m : ℝ) ^ 2) := mul_one _
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hhalf_le : (1 / 2 : ℝ) ≤ ((Q : ℝ) + 1) / (2 * (Q : ℝ)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  calc (1 : ℝ) = (1 + 1) * (1 / 2) := by norm_num
    _ ≤ (1 + 1) * (((Q : ℝ) + 1) / (2 * (Q : ℝ))) := by linarith
    _ = (1 + 1) * ∏ m ∈ Finset.Icc 2 Q, (1 - 1 / (m : ℝ) ^ 2) := by
        rw [prod_one_sub_inv_sq_eq hQ]
    _ ≤ (1 + 1) * ∏ m ∈ S, (1 - 1 / (m : ℝ) ^ 2) := by linarith
    _ = (1 + 1) * ∏ p ∈ P.erase 2, (1 - 1 / ((p - 1 : ℕ) : ℝ) ^ 2) := by rw [hprod_img]
    _ ≤ (1 + 1) * ∏ p ∈ P.erase 2, (1 + ternarySingularTerm N p) := by linarith

private lemma prod_ternarySingularTerm_eq_prod (N : ℕ) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) :
    ∏ p ∈ S, ternarySingularTerm N p = ternarySingularTerm N (∏ p ∈ S, p) :=
  (prod_primes_hom (ternarySingularTerm N) (ternarySingularTerm_one N)
    (fun _ _ h ↦ ternarySingularTerm_mul_of_coprime h) hS).symm

private lemma squarefree_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hpS ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ x ∈ S, x.Prime := fun x hx ↦ hS x (Finset.mem_insert_of_mem hx)
    rw [Finset.prod_insert hpS, Nat.squarefree_mul (coprime_prod_of_notMem hp hS' hpS)]
    exact ⟨hp.squarefree, ih hS'⟩

private lemma primeFactors_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).primeFactors = S := by
  ext p
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hdvd, -⟩
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Nat.dvd_one] at hdvd
      exact absurd hdvd hp.ne_one
    | insert a s ha ih =>
      rw [Finset.prod_insert ha] at hdvd
      rcases hp.dvd_mul.mp hdvd with hpa | hps
      · rw [(Nat.prime_dvd_prime_iff_eq hp (hS a (Finset.mem_insert_self a s))).mp hpa]
        exact Finset.mem_insert_self a s
      · exact Finset.mem_insert_of_mem (ih (fun x hx ↦ hS x (Finset.mem_insert_of_mem hx)) hps)
  · intro hp
    have hprod_ne : ∏ p ∈ S, p ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp ↦ (hS p hp).ne_zero
    exact ⟨hS p hp, Finset.dvd_prod_of_mem id hp, hprod_ne⟩

private lemma prod_one_add_ternarySingularTerm_eq (N Q : ℕ) :
    ∏ p ∈ (Finset.Icc 1 Q).filter Nat.Prime, (1 + ternarySingularTerm N p) =
      ternarySingularSeriesPartial N Q +
        ∑ S ∈ ((Finset.Icc 1 Q).filter Nat.Prime).powerset.filter (fun S ↦ Q < ∏ p ∈ S, p),
          ternarySingularTerm N (∏ p ∈ S, p) := by
  set P := (Finset.Icc 1 Q).filter Nat.Prime
  have hP_prime : ∀ S ∈ P.powerset, ∀ p ∈ S, p.Prime := fun S hS p hp ↦
    (Finset.mem_filter.mp (Finset.mem_powerset.mp hS hp)).2
  rw [Finset.prod_one_add]
  have hcongr : ∑ S ∈ P.powerset, ∏ p ∈ S, ternarySingularTerm N p =
      ∑ S ∈ P.powerset, ternarySingularTerm N (∏ p ∈ S, p) :=
    Finset.sum_congr rfl fun S hS ↦ prod_ternarySingularTerm_eq_prod N (hP_prime S hS)
  rw [hcongr, ← Finset.sum_filter_add_sum_filter_not P.powerset (fun S ↦ ∏ p ∈ S, p ≤ Q)]
  simp_rw [not_le]
  congr 1
  rw [ternarySingularSeriesPartial_def,
    ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 Q) Squarefree]
  have hnsq_zero : ∑ q ∈ (Finset.Icc 1 Q).filter (fun q ↦ ¬ Squarefree q),
      ternarySingularTerm N q = 0 :=
    Finset.sum_eq_zero fun q hq ↦
      ternarySingularTerm_eq_zero_of_not_squarefree (Finset.mem_filter.mp hq).2
  rw [hnsq_zero, add_zero]
  refine Finset.sum_nbij' (fun S ↦ ∏ p ∈ S, p) Nat.primeFactors ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro S hS
    rw [Finset.mem_filter] at hS
    have hSp : ∀ p ∈ S, p.Prime := hP_prime S hS.1
    have hpos : 1 ≤ ∏ p ∈ S, p := Finset.one_le_prod fun p hp ↦ (hSp p hp).pos
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hS.2⟩, squarefree_prod_primes hSp⟩
  · intro q hq
    rw [Finset.mem_filter, Finset.mem_Icc] at hq
    rcases hq with ⟨⟨hq1, hqQ⟩, hsq⟩
    have hsub : q.primeFactors ⊆ P := by
      intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd : p ∣ q := Nat.dvd_of_mem_primeFactors hp
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hp_prime.pos, (Nat.le_of_dvd (by omega) hp_dvd).trans hqQ⟩,
          hp_prime⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr hsub, (Nat.prod_primeFactors_of_squarefree hsq).symm ▸ hqQ⟩
  · intro S hS
    exact primeFactors_prod_primes (hP_prime S (Finset.mem_filter.mp hS).1)
  · intro q hq
    exact Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp hq).2

private lemma summable_majorant :
    Summable (fun q : ℕ ↦ 6 / (q : ℝ) ^ (3 / 2 : ℝ)) := by
  have h1 : Summable (fun q : ℕ ↦ ((q : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  simpa only [div_eq_mul_inv] using h1.mul_left 6

/-- Uniform positive lower bound for the truncated ternary Goldbach singular series: there exists
$Q_0 \ge 2$ such that $\mathfrak{S}_3(N, Q) \ge 1 / 2$ for every $Q \ge Q_0$ and every odd
$N \in \mathbb{N}$. -/
theorem exists_half_le_ternarySingularSeriesPartial :
    ∃ Q₀ : ℕ, 2 ≤ Q₀ ∧
      ∀ Q : ℕ, Q₀ ≤ Q → ∀ N : ℕ, Odd N → (1 / 2 : ℝ) ≤ ternarySingularSeriesPartial N Q := by
  let f : ℕ → ℝ := fun q ↦ 6 / (q : ℝ) ^ (3 / 2 : ℝ)
  have hf_sum : Summable f := summable_majorant
  have hf_nonneg : ∀ q : ℕ, 0 ≤ f q := fun q ↦ by
    dsimp [f]
    positivity
  have htend : Filter.Tendsto (fun Q : ℕ ↦ ∑ q ∈ Finset.range (Q + 1), f q)
      Filter.atTop (nhds (∑' q : ℕ, f q)) :=
    hf_sum.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨Q₁, hQ₁⟩ := htend (1 / 2) (by norm_num)
  refine ⟨max 2 Q₁, le_max_left 2 Q₁, fun Q hQ N hodd ↦ ?_⟩
  have hQ2 : 2 ≤ Q := (le_max_left 2 Q₁).trans hQ
  have hQQ₁ : Q₁ ≤ Q := (le_max_right 2 Q₁).trans hQ
  have hdist : |(∑' q : ℕ, f q) - ∑ q ∈ Finset.range (Q + 1), f q| < 1 / 2 := by
    rw [abs_sub_comm]
    exact hQ₁ Q hQQ₁
  have htail_lt : (∑' q : ℕ, f q) - ∑ q ∈ Finset.range (Q + 1), f q < 1 / 2 :=
    (le_abs_self _).trans_lt hdist
  set P := (Finset.Icc 1 Q).filter Nat.Prime
  set B := P.powerset.filter (fun S ↦ Q < ∏ p ∈ S, p)
  have hP_prime : ∀ S ∈ P.powerset, ∀ p ∈ S, p.Prime := fun S hS p hp ↦
    (Finset.mem_filter.mp (Finset.mem_powerset.mp hS hp)).2
  have hinj : Set.InjOn (fun S : Finset ℕ ↦ ∏ p ∈ S, p) (B : Set (Finset ℕ)) := by
    intro S₁ hS₁ S₂ hS₂ h
    dsimp only at h
    have h1 := primeFactors_prod_primes (hP_prime S₁ (Finset.mem_filter.mp hS₁).1)
    have h2 := primeFactors_prod_primes (hP_prime S₂ (Finset.mem_filter.mp hS₂).1)
    rw [← h1, ← h2, h]
  set T := B.image (fun S : Finset ℕ ↦ ∏ p ∈ S, p)
  have hT_gt : ∀ q ∈ T, Q < q := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨S, hS, rfl⟩
    exact (Finset.mem_filter.mp hS).2
  have hdisj : Disjoint (Finset.range (Q + 1)) T := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    rw [Finset.mem_range] at hq1
    have := hT_gt q hq2
    omega
  have hsum_T_le : ∑ q ∈ T, f q ≤ (∑' q : ℕ, f q) - ∑ q ∈ Finset.range (Q + 1), f q := by
    have hle : (∑ q ∈ Finset.range (Q + 1), f q) + ∑ q ∈ T, f q ≤ ∑' q : ℕ, f q := by
      rw [← Finset.sum_union hdisj]
      exact hf_sum.sum_le_tsum (Finset.range (Q + 1) ∪ T) fun q _ ↦ hf_nonneg q
    linarith
  have herr_le : |∑ S ∈ B, ternarySingularTerm N (∏ p ∈ S, p)| ≤ 1 / 2 := by
    calc |∑ S ∈ B, ternarySingularTerm N (∏ p ∈ S, p)|
        ≤ ∑ S ∈ B, |ternarySingularTerm N (∏ p ∈ S, p)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ S ∈ B, f (∏ p ∈ S, p) := by
          refine Finset.sum_le_sum fun S hS ↦ ?_
          have hgt : Q < ∏ p ∈ S, p := (Finset.mem_filter.mp hS).2
          exact abs_ternarySingularTerm_le (by omega)
      _ = ∑ q ∈ T, f q := (Finset.sum_image hinj).symm
      _ ≤ (∑' q : ℕ, f q) - ∑ q ∈ Finset.range (Q + 1), f q := hsum_T_le
      _ ≤ 1 / 2 := htail_lt.le
  have hprod_ge : (1 : ℝ) ≤ ∏ p ∈ P, (1 + ternarySingularTerm N p) :=
    one_le_prod_one_add_ternarySingularTerm hodd hQ2
  have hexp := prod_one_add_ternarySingularTerm_eq N Q
  have herr_upper : ∑ S ∈ B, ternarySingularTerm N (∏ p ∈ S, p) ≤ 1 / 2 :=
    (le_abs_self _).trans herr_le
  linarith

/-- Uniform boundedness of the truncated ternary Goldbach singular series across all $N, Q \in
\mathbb{N}$. -/
theorem exists_abs_ternarySingularSeriesPartial_le :
    ∃ C : ℝ, 0 < C ∧ ∀ N Q : ℕ, |ternarySingularSeriesPartial N Q| ≤ C := by
  let f : ℕ → ℝ := fun q ↦ 6 / (q : ℝ) ^ (3 / 2 : ℝ)
  have hf_sum : Summable f := summable_majorant
  have hf_nonneg : ∀ q : ℕ, 0 ≤ f q := fun q ↦ by
    dsimp [f]
    positivity
  have htsum_nonneg : 0 ≤ ∑' q : ℕ, f q := tsum_nonneg hf_nonneg
  refine ⟨(∑' q : ℕ, f q) + 1, by linarith, fun N Q ↦ ?_⟩
  calc |ternarySingularSeriesPartial N Q|
      = |∑ q ∈ Finset.Icc 1 Q, ternarySingularTerm N q| := by
        rw [ternarySingularSeriesPartial_def]
    _ ≤ ∑ q ∈ Finset.Icc 1 Q, |ternarySingularTerm N q| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ q ∈ Finset.Icc 1 Q, f q :=
        Finset.sum_le_sum fun q hq ↦ abs_ternarySingularTerm_le (Finset.mem_Icc.mp hq).1
    _ ≤ ∑' q : ℕ, f q := hf_sum.sum_le_tsum (Finset.Icc 1 Q) fun q _ ↦ hf_nonneg q
    _ ≤ (∑' q : ℕ, f q) + 1 := by linarith

/-! ### 5. Complex Exponential-Sum Bridge -/

/-- For every $q \ge 1$ and $N \in \mathbb{N}$, the reduced-residue exponential sum
$\sum_{\substack{1 \le a \le q \\ \gcd(a, q) = 1}} e(-a N / q)$ equals the integer Ramanujan sum
$c_q(N)$. -/
theorem sum_coprime_stdExp_neg_mul_div_eq (N q : ℕ) (hq : 1 ≤ q) :
    ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
      CircleMethod.stdExp (-((a : ℝ) * (N : ℝ) / (q : ℝ))) =
      (ZMod.intRamanujanSum q N : ℂ) := by
  have : NeZero q := ⟨by omega⟩
  have hterm : ∀ a : ℕ,
      CircleMethod.stdExp (-((a : ℝ) * (N : ℝ) / (q : ℝ))) =
        ZMod.stdAddChar ((-(N : ZMod q)) * (a : ZMod q)) := by
    intro a
    rw [show -((a : ℝ) * (N : ℝ) / (q : ℝ)) =
        (((-((a : ℤ) * (N : ℤ)) : ℤ) : ℝ) / (q : ℝ)) by push_cast; ring,
      CircleMethod.stdExp_div_eq_stdAddChar]
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  rcases eq_or_lt_of_le hq with rfl | hq2
  · have hIcc1 : (Finset.Icc 1 1).filter (Nat.Coprime · 1) = {1} := by decide
    have hsub0 : (-(N : ZMod 1) * ((1 : ℕ) : ZMod 1)) = 0 := Subsingleton.elim _ _
    rw [hIcc1, Finset.sum_singleton, hsub0, AddChar.map_zero_eq_one,
      ZMod.intRamanujanSum_one_left, Int.cast_one]
  · have hfilter : (Finset.Icc 1 q).filter (Nat.Coprime · q) =
        (Finset.range q).filter (Nat.Coprime · q) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
      constructor
      · rintro ⟨⟨ha1, haq⟩, hcop⟩
        refine ⟨lt_of_le_of_ne haq ?_, hcop⟩
        rintro rfl
        rw [Nat.coprime_self] at hcop
        omega
      · rintro ⟨haq, hcop⟩
        refine ⟨⟨?_, le_of_lt haq⟩, hcop⟩
        by_contra ha0
        have ha0' : a = 0 := by omega
        subst ha0'
        rw [Nat.coprime_zero_left] at hcop
        omega
    rw [hfilter, ← ZMod.ramanujanSum_eq_sum_coprime, ZMod.ramanujanSum_neg,
      ZMod.ramanujanSum_natCast_eq_intRamanujanSum]

private lemma moebius_cube_eq (q : ℕ) :
    (ArithmeticFunction.moebius q : ℂ) ^ 3 = (ArithmeticFunction.moebius q : ℂ) := by
  by_cases hsq : Squarefree q
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
    push_cast
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
    simp

/-- Bridge from the major-arc complex singular series sum to the real-valued truncated singular
series `Goldbach.ternarySingularSeriesPartial N Q`. -/
theorem sum_Icc_moebius_div_totient_cube_mul_sum_stdExp (N Q : ℕ) :
    ∑ q ∈ Finset.Icc 1 Q,
      ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) ^ 3 *
        ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
          CircleMethod.stdExp (-((a : ℝ) * (N : ℝ) / (q : ℝ))) =
      (ternarySingularSeriesPartial N Q : ℂ) := by
  rw [ternarySingularSeriesPartial_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
  have hq0 : q ≠ 0 := by omega
  rw [sum_coprime_stdExp_neg_mul_div_eq N q hq1, ternarySingularTerm_def,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hq0)]
  push_cast
  rw [div_pow, moebius_cube_eq q]
  ring

end PaperLib.Goldbach
