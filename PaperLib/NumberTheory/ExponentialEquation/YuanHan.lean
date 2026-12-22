module

public import Mathlib.RingTheory.Radical.NatInt

import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.NumberTheory.Multiplicity

/-!
# The Yuan–Han Conjecture and Sun–Tang Exponent Ordering

This module formalizes the ternary purely exponential Diophantine equation
$(ak)^x + (bk)^y = ((a + b)k)^z$ in positive integers $x, y, z$, the open Yuan–Han conjecture
(2018), the Sun–Tang (2018) exponent ordering and radical-splitting theorems, and concrete
hypothesis-sharpness witnesses. All proofs in this module are under standard Lean axioms.

## Main declarations

- `Nat.IsTernaryExpSol`, `Nat.isTernaryExpSol_def`, `Nat.isTernaryExpSol_iff`,
  `Nat.isTernaryExpSol_one_one_one`, `Nat.IsTernaryExpSol.symm`: positive integer solutions
  $(x, y, z)$ to $(ak)^x + (bk)^y = ((a + b)k)^z$, the trivial solution $(1, 1, 1)$, and
  $(a, x) \leftrightarrow (b, y)$ symmetry.
- `Nat.IsExceptionalTernaryExpSol`, `Nat.isExceptionalTernaryExpSol_def`,
  `Nat.isExceptionalTernaryExpSol_iff`, `Nat.not_isExceptionalTernaryExpSol_one_one_one`,
  `Nat.IsExceptionalTernaryExpSol.symm`: exceptional solutions $(x, y, z) \ne (1, 1, 1)$.
- `Nat.YuanHanConjectureFor`, `Nat.yuanHanConjectureFor_def`, `Nat.yuanHanConjectureFor_iff`,
  `Nat.yuanHanConjectureFor_iff_eq_one`, `Nat.YuanHanConjectureFor.symm`,
  `Nat.YuanHanConjecture`, `Nat.yuanHanConjecture_def`, `Nat.yuanHanConjecture_iff`,
  `Nat.YuanHanConjecture.yuanHanConjectureFor`,
  `Nat.YuanHanConjecture.eq_one_of_isTernaryExpSol`: the open Yuan–Han conjecture (*Acta Arith.*
  **184**(1), 2018, 37–49) asserting that $(ak)^x + (bk)^y = ((a + b)k)^z$ has no exceptional
  solutions when $k > 0$, $\gcd(a, b) = 1$, and $\min\{a, b\} > 3$, together with conditional
  consequences.
- `Nat.ordering_of_isExceptionalTernaryExpSol`: the Sun–Tang (2018) exponent ordering theorem
  showing that any exceptional solution with $k > 1$, $\gcd(a, b) = 1$, and $a, b > 2$ satisfies
  either $y < z < x$ or $x < z < y$.
- `Nat.radical_dvd_and_exists_split_of_isTernaryExpSol`: the Sun–Tang (2018) radical divisibility
  $\mathrm{rad}(k) \mid b$ and coprime splitting $b = b_1 b_2$ with $b_1^y = k^{z - y}$ and
  $a^x k^{x - z} + b_2^y = (a + b)^z$ when $y < z < x$.
- `Nat.isExceptionalTernaryExpSol_two_three_three`,
  `Nat.isExceptionalTernaryExpSol_two_three_two`: concrete exceptional solutions demonstrating
  sharpness of the lower-bound hypotheses on $a$ and $b$.

## References

* Maohua Le, Gökhan Soydan, *On the Ternary Purely Exponential Diophantine Equation
  $(ak)^x+(bk)^y=((a+b)k)^z$ with Prime Powers $a$ and $b$*, arXiv:2308.12094 (2023) (source
  licensed under CC0 1.0).
-/

@[expose] public section

namespace Nat

section Definitions

/-- Positive integer solution $(x, y, z)$ to the ternary purely exponential Diophantine equation
$(ak)^x + (bk)^y = ((a + b)k)^z$. -/
def IsTernaryExpSol (a b k x y z : ℕ) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < z ∧ (a * k) ^ x + (b * k) ^ y = ((a + b) * k) ^ z

/-- Definitional unfolding of `Nat.IsTernaryExpSol`. -/
theorem isTernaryExpSol_def (a b k x y z : ℕ) :
    IsTernaryExpSol a b k x y z =
      (0 < x ∧ 0 < y ∧ 0 < z ∧ (a * k) ^ x + (b * k) ^ y = ((a + b) * k) ^ z) := rfl

/-- Characterizing equivalence for `Nat.IsTernaryExpSol`. -/
@[simp, grind =]
theorem isTernaryExpSol_iff (a b k x y z : ℕ) :
    IsTernaryExpSol a b k x y z ↔
      0 < x ∧ 0 < y ∧ 0 < z ∧ (a * k) ^ x + (b * k) ^ y = ((a + b) * k) ^ z := Iff.rfl

/-- For all $a, b, k \in \mathbb{N}$, $(1, 1, 1)$ is a solution to
$(ak)^x + (bk)^y = ((a + b)k)^z$. -/
@[simp high]
theorem isTernaryExpSol_one_one_one (a b k : ℕ) : IsTernaryExpSol a b k 1 1 1 := by
  simp [add_mul]

/-- Symmetry of solutions to $(ak)^x + (bk)^y = ((a + b)k)^z$ under exchanging $(a, x)$ and
$(b, y)$. -/
theorem IsTernaryExpSol.symm {a b k x y z : ℕ} (h : IsTernaryExpSol a b k x y z) :
    IsTernaryExpSol b a k y x z := by
  rw [isTernaryExpSol_iff] at h ⊢
  refine ⟨h.2.1, h.1, h.2.2.1, ?_⟩
  rw [add_comm ((b * k) ^ y), add_comm b a]
  exact h.2.2.2

/-- An exceptional solution to $(ak)^x + (bk)^y = ((a + b)k)^z$ is a positive integer solution
$(x, y, z) \ne (1, 1, 1)$. -/
def IsExceptionalTernaryExpSol (a b k x y z : ℕ) : Prop :=
  IsTernaryExpSol a b k x y z ∧ (x, y, z) ≠ (1, 1, 1)

/-- Definitional unfolding of `Nat.IsExceptionalTernaryExpSol`. -/
theorem isExceptionalTernaryExpSol_def (a b k x y z : ℕ) :
    IsExceptionalTernaryExpSol a b k x y z =
      (IsTernaryExpSol a b k x y z ∧ (x, y, z) ≠ (1, 1, 1)) := rfl

/-- Characterizing equivalence for `Nat.IsExceptionalTernaryExpSol`. -/
@[simp, grind =]
theorem isExceptionalTernaryExpSol_iff (a b k x y z : ℕ) :
    IsExceptionalTernaryExpSol a b k x y z ↔
      IsTernaryExpSol a b k x y z ∧ (x, y, z) ≠ (1, 1, 1) := Iff.rfl

/-- The trivial exponent triple $(1, 1, 1)$ is never an exceptional solution to
$(ak)^x + (bk)^y = ((a + b)k)^z$. -/
@[simp high]
theorem not_isExceptionalTernaryExpSol_one_one_one (a b k : ℕ) :
    ¬ IsExceptionalTernaryExpSol a b k 1 1 1 := by
  simp

/-- Symmetry of exceptional solutions to $(ak)^x + (bk)^y = ((a + b)k)^z$ under exchanging
$(a, x)$ and $(b, y)$. -/
theorem IsExceptionalTernaryExpSol.symm {a b k x y z : ℕ}
    (h : IsExceptionalTernaryExpSol a b k x y z) :
    IsExceptionalTernaryExpSol b a k y x z := by
  rw [isExceptionalTernaryExpSol_iff] at h ⊢
  refine ⟨h.1.symm, fun heq ↦ h.2 ?_⟩
  simp only [Prod.mk.injEq] at heq ⊢
  exact ⟨heq.2.1, heq.1, heq.2.2⟩

/-- Pointwise form of the Yuan–Han conjecture for fixed parameters $(a, b, k)$: the equation
$(ak)^x + (bk)^y = ((a + b)k)^z$ has no exceptional positive integer solutions. -/
def YuanHanConjectureFor (a b k : ℕ) : Prop :=
  ∀ x y z : ℕ, ¬ IsExceptionalTernaryExpSol a b k x y z

/-- Definitional unfolding of `Nat.YuanHanConjectureFor`. -/
theorem yuanHanConjectureFor_def (a b k : ℕ) :
    YuanHanConjectureFor a b k =
      (∀ x y z : ℕ, ¬ IsExceptionalTernaryExpSol a b k x y z) := rfl

/-- Characterizing equivalence for `Nat.YuanHanConjectureFor`. -/
@[simp, grind =]
theorem yuanHanConjectureFor_iff (a b k : ℕ) :
    YuanHanConjectureFor a b k ↔
      ∀ x y z : ℕ, ¬ IsExceptionalTernaryExpSol a b k x y z := Iff.rfl

/-- `Nat.YuanHanConjectureFor a b k` holds if and only if every positive integer solution
$(x, y, z)$ to $(ak)^x + (bk)^y = ((a + b)k)^z$ satisfies $x = 1$, $y = 1$, and $z = 1$. -/
theorem yuanHanConjectureFor_iff_eq_one (a b k : ℕ) :
    YuanHanConjectureFor a b k ↔
      ∀ x y z : ℕ, IsTernaryExpSol a b k x y z → x = 1 ∧ y = 1 ∧ z = 1 := by
  rw [yuanHanConjectureFor_iff]
  constructor
  · intro h x y z hsol
    by_contra hne
    refine h x y z ⟨hsol, fun heq ↦ hne ?_⟩
    simpa [Prod.mk.injEq] using heq
  · intro h x y z ⟨hsol, hne⟩
    obtain ⟨rfl, rfl, rfl⟩ := h x y z hsol
    exact hne rfl

/-- Symmetry of `Nat.YuanHanConjectureFor` in $a$ and $b$. -/
theorem YuanHanConjectureFor.symm {a b k : ℕ} (h : YuanHanConjectureFor a b k) :
    YuanHanConjectureFor b a k :=
  fun x y z hsol ↦ h y x z hsol.symm

/-- **The Yuan–Han conjecture (2018)**: for every positive integer $k$ and coprime natural numbers
$a, b$ with $\min\{a, b\} > 3$, the ternary purely exponential Diophantine equation
$(ak)^x + (bk)^y = ((a + b)k)^z$ has no exceptional positive integer solutions.
Reference: P. Z. Yuan and Q. Han, *Jeśmanowicz' conjecture and related equations*,
Acta Arith. **184**(1) (2018), 37–49. -/
def YuanHanConjecture : Prop :=
  ∀ a b k : ℕ, 0 < k → a.Coprime b → 3 < min a b → YuanHanConjectureFor a b k

/-- Definitional unfolding of `Nat.YuanHanConjecture`. -/
theorem yuanHanConjecture_def :
    YuanHanConjecture =
      (∀ a b k : ℕ, 0 < k → a.Coprime b → 3 < min a b → YuanHanConjectureFor a b k) := rfl

/-- Characterizing equivalence for `Nat.YuanHanConjecture`. -/
theorem yuanHanConjecture_iff :
    YuanHanConjecture ↔
      ∀ a b k : ℕ, 0 < k → a.Coprime b → 3 < min a b → YuanHanConjectureFor a b k := Iff.rfl

/-- Conditional specialization of `Nat.YuanHanConjecture` to fixed parameters $a, b, k$ with
$k > 0$, $\gcd(a, b) = 1$, and $\min\{a, b\} > 3$. -/
theorem YuanHanConjecture.yuanHanConjectureFor (h : YuanHanConjecture) {a b k : ℕ} (hk : 0 < k)
    (hcop : a.Coprime b) (hmin : 3 < min a b) : YuanHanConjectureFor a b k :=
  h a b k hk hcop hmin

/-- Assuming `Nat.YuanHanConjecture`, for any $k > 0$ and coprime natural numbers $a, b$ with
$\min\{a, b\} > 3$, every positive integer solution $(x, y, z)$ to
$(ak)^x + (bk)^y = ((a + b)k)^z$ satisfies $x = 1$, $y = 1$, and $z = 1$. -/
theorem YuanHanConjecture.eq_one_of_isTernaryExpSol (h : YuanHanConjecture) {a b k x y z : ℕ}
    (hk : 0 < k) (hcop : a.Coprime b) (hmin : 3 < min a b)
    (hsol : IsTernaryExpSol a b k x y z) : x = 1 ∧ y = 1 ∧ z = 1 :=
  (yuanHanConjectureFor_iff_eq_one a b k).mp (h.yuanHanConjectureFor hk hcop hmin) x y z hsol

end Definitions

section Helpers

private lemma add_pow_lt_pow_add {a b z : ℕ} (ha : 0 < a) (hb : 0 < b) (hz : 2 ≤ z) :
    a ^ z + b ^ z < (a + b) ^ z := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hz
  clear hz
  induction m with
  | zero =>
    simp only [zero_add]
    have hab : 0 < 2 * a * b := by positivity
    nlinarith
  | succ m ih =>
    have hpow : a ^ (m + 2) + b ^ (m + 2) ≤ (a + b) ^ (m + 2) := ih.le
    have hpos : 0 < a * b ^ (m + 2) + b * a ^ (m + 2) := by positivity
    have hmul : (a + b) * (a ^ (m + 2) + b ^ (m + 2)) ≤ (a + b) * (a + b) ^ (m + 2) :=
      Nat.mul_le_mul_left (a + b) hpow
    have hexp :
        (a + b) * (a ^ (m + 2) + b ^ (m + 2)) =
          a ^ (m + 1 + 2) + b ^ (m + 1 + 2) + (a * b ^ (m + 2) + b * a ^ (m + 2)) := by
      ring
    have hrhs : (a + b) ^ (m + 1 + 2) = (a + b) * (a + b) ^ (m + 2) := by ring
    omega

private lemma le_two_pow_sub_one {x : ℕ} (hx : 1 ≤ x) : x ≤ 2 ^ (x - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hx
  clear hx
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.add_sub_cancel] at ih ⊢
    rw [pow_succ]
    omega

private lemma lt_three_pow_sub_one {x : ℕ} (hx : 2 ≤ x) : x < 3 ^ (x - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hx
  clear hx
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n + 1 + 2 - 1 = n + 2 by omega, pow_succ]
    rw [show n + 2 - 1 = n + 1 by omega] at ih
    omega

private lemma factorization_pow_mul_pow_of_not_dvd {u k e f p : ℕ} (hu : u ≠ 0) (hk : k ≠ 0)
    (hpu : ¬ p ∣ u) : (u ^ e * k ^ f).factorization p = f * k.factorization p := by
  rw [Nat.factorization_mul (pow_ne_zero e hu) (pow_ne_zero f hk), add_apply,
    Nat.factorization_pow, Nat.factorization_pow, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, Nat.factorization_eq_zero_of_not_dvd hpu, mul_zero, zero_add]

private lemma factorization_eq_of_add_eq_of_lt_left {u v w p : ℕ} (hp : p.Prime)
    (hv : v ≠ 0) (hw : w ≠ 0) (heq : u + v = w)
    (hlt : w.factorization p < u.factorization p) :
    v.factorization p = w.factorization p := by
  have hu : u ≠ 0 := by
    intro h0
    simp [h0] at hlt
  have hle : w.factorization p ≤ v.factorization p := by
    rw [← hp.pow_dvd_iff_le_factorization hv]
    have hdw : p ^ w.factorization p ∣ w := Nat.ordProj_dvd w p
    have hdu : p ^ w.factorization p ∣ u :=
      (hp.pow_dvd_iff_le_factorization hu).mpr hlt.le
    exact (Nat.dvd_add_right hdu).mp (heq.symm ▸ hdw)
  have hlt_succ : ¬ w.factorization p + 1 ≤ v.factorization p := by
    intro hge
    have hdv : p ^ (w.factorization p + 1) ∣ v :=
      (hp.pow_dvd_iff_le_factorization hv).mpr hge
    have hdu : p ^ (w.factorization p + 1) ∣ u :=
      (hp.pow_dvd_iff_le_factorization hu).mpr (Nat.succ_le_of_lt hlt)
    have hdsum : p ^ (w.factorization p + 1) ∣ u + v := Nat.dvd_add hdu hdv
    rw [heq] at hdsum
    exact Nat.pow_succ_factorization_not_dvd hw hp hdsum
  omega

private lemma factorization_add_eq_right_of_lt {u v w p : ℕ} (hp : p.Prime)
    (hv : v ≠ 0) (hw : w ≠ 0) (heq : u + v = w)
    (hlt : v.factorization p < u.factorization p) :
    w.factorization p = v.factorization p := by
  have hu : u ≠ 0 := by
    intro h0
    simp [h0] at hlt
  have hle : v.factorization p ≤ w.factorization p := by
    rw [← hp.pow_dvd_iff_le_factorization hw]
    have hdv : p ^ v.factorization p ∣ v := Nat.ordProj_dvd v p
    have hdu : p ^ v.factorization p ∣ u :=
      (hp.pow_dvd_iff_le_factorization hu).mpr hlt.le
    exact heq ▸ Nat.dvd_add hdu hdv
  have hlt_succ : ¬ v.factorization p + 1 ≤ w.factorization p := by
    intro hge
    have hdw : p ^ (v.factorization p + 1) ∣ w :=
      (hp.pow_dvd_iff_le_factorization hw).mpr hge
    have hdu : p ^ (v.factorization p + 1) ∣ u :=
      (hp.pow_dvd_iff_le_factorization hu).mpr (Nat.succ_le_of_lt hlt)
    exact Nat.pow_succ_factorization_not_dvd hv hp ((Nat.dvd_add_right hdu).mp (heq.symm ▸ hdw))
  omega

private lemma exists_smooth_split {k n : ℕ} (hk : 1 < k) (hn : n ≠ 0)
    (hsub : k.primeFactors ⊆ n.primeFactors) :
    ∃ n₁ n₂ : ℕ, 0 < n₁ ∧ 0 < n₂ ∧ n = n₁ * n₂ ∧ 1 < n₁ ∧ n₁.Coprime n₂ ∧
      ∀ p : ℕ, n₁.factorization p = if p ∈ k.primeFactors then n.factorization p else 0 := by
  classical
  let n₁ := ∏ p ∈ k.primeFactors, p ^ n.factorization p
  let n₂ := ∏ p ∈ n.primeFactors \ k.primeFactors, p ^ n.factorization p
  have hn₁_pos : 0 < n₁ :=
    Finset.prod_pos fun p hp ↦ pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have hn₂_pos : 0 < n₂ :=
    Finset.prod_pos fun p hp ↦
      pow_pos (Nat.prime_of_mem_primeFactors (Finset.sdiff_subset hp)).pos _
  have hmul : n = n₁ * n₂ := by
    have hprod := Nat.prod_factorization_pow_eq_self hn
    rw [Finsupp.prod, Nat.support_factorization] at hprod
    rw [← hprod, ← Finset.prod_sdiff hsub, mul_comm]
  have hn₁_gt : 1 < n₁ := by
    obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr hk
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd_n : p ∣ n := Nat.dvd_of_mem_primeFactors (hsub hp)
    have hfac_pos : 0 < n.factorization p := hp_prime.factorization_pos_of_dvd hn hp_dvd_n
    have hpow_gt : 1 < p ^ n.factorization p := one_lt_pow₀ hp_prime.one_lt hfac_pos.ne'
    have hpow_dvd : p ^ n.factorization p ∣ n₁ := Finset.dvd_prod_of_mem _ hp
    exact lt_of_lt_of_le hpow_gt (Nat.le_of_dvd hn₁_pos hpow_dvd)
  have hcop : n₁.Coprime n₂ := by
    refine Nat.coprime_prod_left_iff.mpr fun p hp ↦ Nat.coprime_prod_right_iff.mpr fun q hq ↦ ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hq_mem := Finset.mem_sdiff.mp hq
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem.1
    have hne : p ≠ q := fun h ↦ hq_mem.2 (h ▸ hp)
    exact ((Nat.coprime_primes hp_prime hq_prime).mpr hne).pow _ _
  have hfac :
      ∀ p : ℕ, n₁.factorization p = if p ∈ k.primeFactors then n.factorization p else 0 := by
    intro p
    have hne : ∀ q ∈ k.primeFactors, q ^ n.factorization q ≠ 0 :=
      fun q hq ↦ pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero
    rw [Nat.factorization_prod hne, sum_apply]
    have hterm :
        ∀ q ∈ k.primeFactors,
          (q ^ n.factorization q).factorization p = if p = q then n.factorization q else 0 := by
      intro q hq
      rw [(Nat.prime_of_mem_primeFactors hq).factorization_pow, Finsupp.single_apply]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
  exact ⟨n₁, n₂, hn₁_pos, hn₂_pos, hmul, hn₁_gt, hcop, hfac⟩

private lemma exists_odd_prime_or_four_dvd {a : ℕ} (ha : 2 < a) :
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ a) ∨ 4 ∣ a := by
  by_cases hodd : ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ a
  · exact Or.inl hodd
  · right
    push Not at hodd
    have hq_eq : ordCompl[2] a = 1 := by
      by_contra hq1
      obtain ⟨p, hp, hpq⟩ := Nat.exists_prime_and_dvd hq1
      have hp_a : p ∣ a := dvd_trans hpq (Nat.ordCompl_dvd a 2)
      have hp2 : p = 2 := by
        by_contra hne
        exact hodd p hp hne hp_a
      subst hp2
      exact Nat.not_dvd_ordCompl Nat.prime_two (by omega) hpq
    have ha_pow : a = 2 ^ a.factorization 2 := by
      have h := Nat.ordProj_mul_ordCompl_eq_self a 2
      rw [hq_eq, mul_one] at h
      exact h.symm
    have hfac2 : 2 ≤ a.factorization 2 := by
      by_contra hlt
      push Not at hlt
      have hle : 2 ^ a.factorization 2 ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    rw [ha_pow]
    exact dvd_trans (by decide : 4 ∣ 2 ^ 2) (pow_dvd_pow 2 hfac2)

private lemma not_le_and_le_of_isExceptionalTernaryExpSol {a b k x y z : ℕ} (hk : 0 < k)
    (ha : 0 < a) (hb : 0 < b) (hsol : IsExceptionalTernaryExpSol a b k x y z)
    (hxz : x ≤ z) (hyz : y ≤ z) : False := by
  obtain ⟨⟨hx, hy, hz, heq⟩, hne⟩ := hsol
  have hz2 : 2 ≤ z := by
    by_contra hlt
    have hxyz : x = 1 ∧ y = 1 ∧ z = 1 := by omega
    exact hne (by simp [hxyz])
  have h1 : (a * k) ^ x ≤ (a * k) ^ z :=
    Nat.pow_le_pow_right (Nat.mul_pos ha hk) hxz
  have h2 : (b * k) ^ y ≤ (b * k) ^ z :=
    Nat.pow_le_pow_right (Nat.mul_pos hb hk) hyz
  have h3 : (a * k) ^ z + (b * k) ^ z < ((a + b) * k) ^ z := by
    rw [mul_pow, mul_pow, mul_pow, ← add_mul]
    exact Nat.mul_lt_mul_of_pos_right (add_pow_lt_pow_add ha hb hz2) (pow_pos hk z)
  omega

private lemma not_eq_and_lt_of_isTernaryExpSol {a b k x z : ℕ} (hk : 0 < k) (hcop : a.Coprime b)
    (ha : 2 < a) (hsol : IsTernaryExpSol a b k x z z) (hzx : z < x) : False := by
  obtain ⟨hx, _, hz, heq⟩ := hsol
  have hk_cancel : a ^ x * k ^ (x - z) + b ^ z = (a + b) ^ z := by
    have hpow : k ^ x = k ^ (x - z) * k ^ z := by
      rw [← pow_add, Nat.sub_add_cancel hzx.le]
    have hmul : (a ^ x * k ^ (x - z) + b ^ z) * k ^ z = (a + b) ^ z * k ^ z := by
      rw [add_mul, mul_assoc, ← hpow, ← mul_pow, ← mul_pow, ← mul_pow]
      exact heq
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hk z) hmul
  have hdvd_sub : a ^ x ∣ (a + b) ^ z - b ^ z := ⟨k ^ (x - z), by omega⟩
  have hsub_ne : (a + b) ^ z - b ^ z ≠ 0 := by
    have hlt : b ^ z < (a + b) ^ z := Nat.pow_lt_pow_left (by omega) hz.ne'
    omega
  have ha0 : a ≠ 0 := by omega
  rcases exists_odd_prime_or_four_dvd ha with ⟨p, hp, hp2, hpa⟩ | h4a
  · have : Fact p.Prime := ⟨hp⟩
    have hp_odd : Odd p := hp.odd_of_ne_two hp2
    have hp_nab : ¬ p ∣ a + b := by
      intro hpab
      have hpb : p ∣ b := (Nat.dvd_add_right hpa).mp hpab
      exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)
    have hlte : multiplicity p ((a + b) ^ z - b ^ z) = multiplicity p a + multiplicity p z := by
      have h := Nat.multiplicity_pow_sub_pow (p := p) hp_odd (x := a + b) (y := b)
        (by omega) (by simpa using hpa) hp_nab hz.ne'
      simpa using h
    have hle : multiplicity p (a ^ x) ≤ multiplicity p ((a + b) ^ z - b ^ z) := by
      rw [Nat.multiplicity_eq_factorization hp, Nat.multiplicity_eq_factorization hp]
      exact (Nat.factorization_le_iff_dvd (pow_ne_zero x ha0) hsub_ne).mpr hdvd_sub p
    rw [Nat.multiplicity_eq_factorization hp, Nat.factorization_pow, smul_apply,
      smul_eq_mul, ← Nat.multiplicity_eq_factorization hp, hlte] at hle
    have hva : 1 ≤ multiplicity p a := by
      rw [Nat.multiplicity_eq_factorization hp]
      exact hp.factorization_pos_of_dvd ha0 hpa
    have hvz : x - 1 ≤ multiplicity p z := by
      have h1 : (x - 1) * multiplicity p a ≤ multiplicity p z := by
        rw [Nat.sub_mul, one_mul]
        omega
      exact le_trans (Nat.le_mul_of_pos_right (x - 1) hva) h1
    have hpow_le : 2 ^ (x - 1) ≤ z := by
      calc 2 ^ (x - 1) ≤ p ^ (x - 1) := Nat.pow_le_pow_left hp.two_le (x - 1)
        _ ≤ p ^ multiplicity p z := Nat.pow_le_pow_right hp.one_lt.le hvz
        _ ≤ z := by
          rw [Nat.multiplicity_eq_factorization hp]
          exact Nat.le_of_dvd hz (Nat.ordProj_dvd z p)
    have hle_exp := le_two_pow_sub_one hx
    omega
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h2a : 2 ∣ a := dvd_trans (by decide : 2 ∣ 4) h4a
    have h2nab : ¬ 2 ∣ a + b := by
      intro h2ab
      have h2b : 2 ∣ b := (Nat.dvd_add_right h2a).mp h2ab
      exact Nat.prime_two.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h2a h2b)
    have h4z : (4 : ℤ) ∣ ((a + b : ℕ) : ℤ) - (b : ℤ) := by
      rw [Nat.cast_add, add_sub_cancel_right]
      exact_mod_cast h4a
    have h2z : ¬ (2 : ℤ) ∣ ((a + b : ℕ) : ℤ) := by exact_mod_cast h2nab
    have hem := Int.two_pow_sub_pow' z h4z h2z
    have hlte : multiplicity 2 ((a + b) ^ z - b ^ z) = multiplicity 2 a + multiplicity 2 z := by
      rw [← Nat.cast_inj (R := ℕ∞), Nat.cast_add,
        multiplicity_eq_emultiplicity hsub_ne, multiplicity_eq_emultiplicity ha0,
        multiplicity_eq_emultiplicity hz.ne']
      rw [← Int.natCast_emultiplicity, ← Int.natCast_emultiplicity, ← Int.natCast_emultiplicity]
      have hsub_cast :
          (((a + b) ^ z - b ^ z : ℕ) : ℤ) = ((a + b : ℕ) : ℤ) ^ z - (b : ℤ) ^ z := by
        rw [Nat.cast_sub (Nat.pow_le_pow_left (by omega) z), Nat.cast_pow, Nat.cast_pow]
      have ha_cast : (a : ℤ) = ((a + b : ℕ) : ℤ) - (b : ℤ) := by
        rw [Nat.cast_add, add_sub_cancel_right]
      rw [hsub_cast, ha_cast]
      exact hem
    have hle : multiplicity 2 (a ^ x) ≤ multiplicity 2 ((a + b) ^ z - b ^ z) := by
      rw [Nat.multiplicity_eq_factorization Nat.prime_two,
        Nat.multiplicity_eq_factorization Nat.prime_two]
      exact (Nat.factorization_le_iff_dvd (pow_ne_zero x ha0) hsub_ne).mpr hdvd_sub 2
    rw [Nat.multiplicity_eq_factorization Nat.prime_two, Nat.factorization_pow, smul_apply,
      smul_eq_mul, ← Nat.multiplicity_eq_factorization Nat.prime_two, hlte] at hle
    have hva : 1 ≤ multiplicity 2 a := by
      rw [Nat.multiplicity_eq_factorization Nat.prime_two]
      exact Nat.prime_two.factorization_pos_of_dvd ha0 h2a
    have hvz : x - 1 ≤ multiplicity 2 z := by
      have h1 : (x - 1) * multiplicity 2 a ≤ multiplicity 2 z := by
        rw [Nat.sub_mul, one_mul]
        omega
      exact le_trans (Nat.le_mul_of_pos_right (x - 1) hva) h1
    have hpow_le : 2 ^ (x - 1) ≤ z := by
      calc 2 ^ (x - 1) ≤ 2 ^ multiplicity 2 z := Nat.pow_le_pow_right (by decide) hvz
        _ ≤ z := by
          rw [Nat.multiplicity_eq_factorization Nat.prime_two]
          exact Nat.le_of_dvd hz (Nat.ordProj_dvd z 2)
    have hle_exp := le_two_pow_sub_one hx
    omega

private lemma not_eq_and_gt_of_isTernaryExpSol {a b k x z : ℕ} (hk : 0 < k) (hcop : a.Coprime b)
    (ha : 2 < a) (hb : 2 < b) (hsol : IsTernaryExpSol a b k x x z) (hzx : z < x) : False := by
  obtain ⟨hx, _, hz, heq⟩ := hsol
  have hx2 : 2 ≤ x := by omega
  have hdvd_pow : a ^ x + b ^ x ∣ (a + b) ^ z := by
    refine ⟨k ^ (x - z), ?_⟩
    have hpow : k ^ x = k ^ (x - z) * k ^ z := by
      rw [← pow_add, Nat.sub_add_cancel hzx.le]
    have hmul : ((a ^ x + b ^ x) * k ^ (x - z)) * k ^ z = (a + b) ^ z * k ^ z := by
      rw [mul_assoc, ← hpow, add_mul, ← mul_pow, ← mul_pow, ← mul_pow]
      exact heq
    exact (Nat.eq_of_mul_eq_mul_right (pow_pos hk z) hmul).symm
  have hsum_pos : 0 < a ^ x + b ^ x := by positivity
  rcases Nat.even_or_odd x with hx_even | hx_odd
  · have honly2 : ∀ p : ℕ, p.Prime → p ∣ a ^ x + b ^ x → p = 2 := by
      intro p hp hpdvd
      have hpab : p ∣ a + b := hp.dvd_of_dvd_pow (dvd_trans hpdvd hdvd_pow)
      have hpnb : ¬ p ∣ b := by
        intro hpb
        have hpa : p ∣ a := (Nat.dvd_add_left hpb).mp hpab
        exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)
      have hmod : (a : ℤ) ≡ -(b : ℤ) [ZMOD (p : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        have : -(b : ℤ) - (a : ℤ) = -((a + b : ℕ) : ℤ) := by push_cast; ring
        rw [this]
        exact dvd_neg.mpr (Int.natCast_dvd_natCast.mpr hpab)
      have hmod_pow : (a : ℤ) ^ x + (b : ℤ) ^ x ≡ 2 * (b : ℤ) ^ x [ZMOD (p : ℤ)] := by
        have hp1 := hmod.pow x
        rw [hx_even.neg_pow] at hp1
        have hp2 := hp1.add_right ((b : ℤ) ^ x)
        simpa [two_mul] using hp2
      have hp_dvd_z : (p : ℤ) ∣ (a : ℤ) ^ x + (b : ℤ) ^ x := by exact_mod_cast hpdvd
      have hp_2bx : (p : ℤ) ∣ 2 * (b : ℤ) ^ x :=
        (Int.ModEq.dvd_iff hmod_pow).mp hp_dvd_z
      have hp_2bx_nat : p ∣ 2 * b ^ x := by exact_mod_cast hp_2bx
      have hp2 : p ∣ 2 :=
        (hp.dvd_mul.mp hp_2bx_nat).resolve_right fun h ↦ hpnb (hp.dvd_of_dvd_pow h)
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
    have hgt2 : 2 < a ^ x + b ^ x := by
      have ha1 : 3 ≤ a ^ x := le_trans (by omega) (Nat.le_self_pow hx.ne' a)
      omega
    have h2dvd : 2 ∣ a ^ x + b ^ x := by
      obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (by omega : a ^ x + b ^ x ≠ 1)
      rwa [honly2 p hp hpdvd] at hpdvd
    have h2ab : 2 ∣ a + b := Nat.prime_two.dvd_of_dvd_pow (dvd_trans h2dvd hdvd_pow)
    have h2na : ¬ 2 ∣ a := by
      intro h2a
      have h2b : 2 ∣ b := (Nat.dvd_add_right h2a).mp h2ab
      exact Nat.prime_two.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h2a h2b)
    have h2nb : ¬ 2 ∣ b := by
      intro h2b
      have h2a : 2 ∣ a := (Nat.dvd_add_left h2b).mp h2ab
      exact Nat.prime_two.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h2a h2b)
    have hnot4 : ¬ 4 ∣ a ^ x + b ^ x := by
      obtain ⟨t, rfl⟩ := hx_even
      have hsq_mod : ∀ n : ℕ, ¬ 2 ∣ n → n ^ (t + t) % 4 = 1 := by
        intro n hn
        have hodd_n : Odd (n ^ t) := (Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp hn)).pow
        obtain ⟨m, hm⟩ := hodd_n
        rw [pow_add, hm, show (2 * m + 1) * (2 * m + 1) = 4 * (m ^ 2 + m) + 1 by ring]
        omega
      have ha4 := hsq_mod a h2na
      have hb4 := hsq_mod b h2nb
      omega
    have hq_eq : ordCompl[2] (a ^ x + b ^ x) = 1 := by
      by_contra hq1
      obtain ⟨p, hp, hpq⟩ := Nat.exists_prime_and_dvd hq1
      have hp2 := honly2 p hp (dvd_trans hpq (Nat.ordCompl_dvd _ 2))
      subst hp2
      exact Nat.not_dvd_ordCompl Nat.prime_two hsum_pos.ne' hpq
    have hpow2 : a ^ x + b ^ x = 2 ^ (a ^ x + b ^ x).factorization 2 := by
      have h := Nat.ordProj_mul_ordCompl_eq_self (a ^ x + b ^ x) 2
      rw [hq_eq, mul_one] at h
      exact h.symm
    have hfac_lt : (a ^ x + b ^ x).factorization 2 < 2 := by
      by_contra hge
      push Not at hge
      exact hnot4 (hpow2 ▸ dvd_trans (by decide : 4 ∣ 2 ^ 2) (pow_dvd_pow 2 hge))
    have hle2 : a ^ x + b ^ x ≤ 2 ^ 1 := by
      rw [hpow2]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · have hdvd_mul : a ^ x + b ^ x ∣ (a + b) * x := by
      rw [← Nat.factorization_le_iff_dvd hsum_pos.ne' (by positivity)]
      intro p
      by_cases hp : p.Prime
      · by_cases hpdvd : p ∣ a ^ x + b ^ x
        · have hpab : p ∣ a + b := hp.dvd_of_dvd_pow (dvd_trans hpdvd hdvd_pow)
          have hpna : ¬ p ∣ a := by
            intro hpa
            have hpb : p ∣ b := (Nat.dvd_add_right hpa).mp hpab
            exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)
          have : Fact p.Prime := ⟨hp⟩
          rw [Nat.factorization_mul (by omega) hx.ne', add_apply,
            Nat.factorization_def _ hp, Nat.factorization_def _ hp, Nat.factorization_def _ hp]
          by_cases hp2 : p = 2
          · subst hp2
            have hem :
                emultiplicity (2 : ℤ) ((a : ℤ) ^ x - (-(b : ℤ)) ^ x) =
                  emultiplicity (2 : ℤ) ((a : ℤ) - (-(b : ℤ))) :=
              emultiplicity_pow_sub_pow_of_prime Int.prime_two
                (by rw [sub_neg_eq_add]; exact_mod_cast hpab)
                (by exact_mod_cast hpna)
                (by exact_mod_cast hx_odd.not_two_dvd_nat)
            rw [hx_odd.neg_pow, sub_neg_eq_add, sub_neg_eq_add] at hem
            have heq_m : multiplicity 2 (a ^ x + b ^ x) = multiplicity 2 (a + b) := by
              rw [← Nat.cast_inj (R := ℕ∞), multiplicity_eq_emultiplicity hsum_pos.ne',
                multiplicity_eq_emultiplicity (by omega),
                ← Int.natCast_emultiplicity, ← Int.natCast_emultiplicity]
              push_cast
              exact hem
            omega
          · have hp_odd : Odd p := hp.odd_of_ne_two hp2
            rw [Nat.multiplicity_pow_add_pow hp_odd hpab hpna hx_odd]
        · rw [Nat.factorization_eq_zero_of_not_dvd hpdvd]
          exact Nat.zero_le _
      · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
        exact Nat.zero_le _
    have hle_mul : a ^ x + b ^ x ≤ (a + b) * x := Nat.le_of_dvd (by positivity) hdvd_mul
    have hx_lt : x < 3 ^ (x - 1) := lt_three_pow_sub_one hx2
    have ha_pow : a * x < a ^ x := by
      calc a * x < a * 3 ^ (x - 1) := Nat.mul_lt_mul_of_pos_left hx_lt (by omega)
        _ ≤ a * a ^ (x - 1) := Nat.mul_le_mul_left a (Nat.pow_le_pow_left (by omega) _)
        _ = a ^ x := by rw [← _root_.pow_succ', Nat.sub_add_cancel hx]
    have hb_pow : b * x < b ^ x := by
      calc b * x < b * 3 ^ (x - 1) := Nat.mul_lt_mul_of_pos_left hx_lt (by omega)
        _ ≤ b * b ^ (x - 1) := Nat.mul_le_mul_left b (Nat.pow_le_pow_left (by omega) _)
        _ = b ^ x := by rw [← _root_.pow_succ', Nat.sub_add_cancel hx]
    have hadd_mul : (a + b) * x = a * x + b * x := add_mul a b x
    omega

private lemma not_lt_and_lt_of_isTernaryExpSol {a b k x y z : ℕ} (hk : 1 < k) (hcop : a.Coprime b)
    (ha : 1 < a) (hb : 1 < b) (hsol : IsTernaryExpSol a b k x y z)
    (hzy : z < y) (hyx : y < x) : False := by
  obtain ⟨hx, hy, hz, heq⟩ := hsol
  have hk0 : k ≠ 0 := by omega
  have hab0 : a + b ≠ 0 := by omega
  have heq1 : a ^ x * k ^ (x - z) + b ^ y * k ^ (y - z) = (a + b) ^ z := by
    have hpx : k ^ x = k ^ (x - z) * k ^ z := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have hpy : k ^ y = k ^ (y - z) * k ^ z := by rw [← pow_add, Nat.sub_add_cancel hzy.le]
    have hmul : (a ^ x * k ^ (x - z) + b ^ y * k ^ (y - z)) * k ^ z = (a + b) ^ z * k ^ z := by
      rw [add_mul, mul_assoc, mul_assoc, ← hpx, ← hpy, ← mul_pow, ← mul_pow, ← mul_pow]
      exact heq
    exact Nat.eq_of_mul_eq_mul_right (pow_pos (by omega) z) hmul
  have heq2 : (a ^ x * k ^ (x - y) + b ^ y) * k ^ (y - z) = (a + b) ^ z := by
    have hpx : k ^ (x - z) = k ^ (x - y) * k ^ (y - z) := by
      rw [← pow_add, show x - y + (y - z) = x - z by omega]
    rw [add_mul, mul_assoc, ← hpx]
    exact heq1
  have hsub : k.primeFactors ⊆ (a + b).primeFactors := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpk : p ∣ k := Nat.dvd_of_mem_primeFactors hp
    have hpab_pow : p ∣ (a + b) ^ z :=
      heq2 ▸ dvd_mul_of_dvd_right (dvd_pow hpk (by omega)) _
    exact Nat.mem_primeFactors.mpr ⟨hp_prime, hp_prime.dvd_of_dvd_pow hpab_pow, hab0⟩
  obtain ⟨c₁, c₂, hc₁_pos, _, hc_mul, hc₁_gt, _, hc₁_fac⟩ := exists_smooth_split hk hab0 hsub
  have hc₁_pow : c₁ ^ z = k ^ (y - z) := by
    refine Nat.eq_of_factorization_eq (pow_ne_zero z hc₁_pos.ne') (pow_ne_zero _ hk0) fun p ↦ ?_
    rw [Nat.factorization_pow, Nat.factorization_pow, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, hc₁_fac p]
    by_cases hp : p ∈ k.primeFactors
    · simp only [hp, ↓reduceIte]
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpk : p ∣ k := Nat.dvd_of_mem_primeFactors hp
      have hpab : p ∣ a + b := Nat.dvd_of_mem_primeFactors (hsub hp)
      have hpna : ¬ p ∣ a := by
        intro hpa
        have hpb : p ∣ b := (Nat.dvd_add_right hpa).mp hpab
        exact hp_prime.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)
      have hpnb : ¬ p ∣ b := by
        intro hpb
        have hpa : p ∣ a := (Nat.dvd_add_left hpb).mp hpab
        exact hp_prime.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)
      have hfa := factorization_pow_mul_pow_of_not_dvd (by omega : a ≠ 0) hk0 hpna (e := x)
        (f := x - z)
      have hfb := factorization_pow_mul_pow_of_not_dvd (by omega : b ≠ 0) hk0 hpnb (e := y)
        (f := y - z)
      have hfk_pos : 0 < k.factorization p := hp_prime.factorization_pos_of_dvd hk0 hpk
      have hlt_fac :
          (b ^ y * k ^ (y - z)).factorization p < (a ^ x * k ^ (x - z)).factorization p := by
        rw [hfa, hfb]
        exact Nat.mul_lt_mul_of_pos_right (by omega) hfk_pos
      have hult := factorization_add_eq_right_of_lt hp_prime
        (mul_ne_zero (pow_ne_zero y (by omega)) (pow_ne_zero _ hk0))
        (pow_ne_zero z hab0) heq1 hlt_fac
      rw [Nat.factorization_pow, smul_apply, smul_eq_mul, hfb] at hult
      exact hult
    · simp only [hp, ↓reduceIte, mul_zero]
      have hfk0 : k.factorization p = 0 := by
        rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
      rw [hfk0, mul_zero]
  have heq3 : a ^ x * k ^ (x - y) + b ^ y = c₂ ^ z := by
    have hmul : (a ^ x * k ^ (x - y) + b ^ y) * k ^ (y - z) = c₂ ^ z * k ^ (y - z) := by
      rw [heq2, hc_mul, mul_pow, hc₁_pow, mul_comm]
    exact Nat.eq_of_mul_eq_mul_right (pow_pos (by omega) _) hmul
  have hab_ne : a ≠ b := by
    intro h
    subst h
    have h1 : a = 1 := by simpa using hcop.gcd_eq_one
    omega
  have hc₂_lt : c₂ < max a b := by
    have h2c : 2 * c₂ ≤ a + b := by
      calc 2 * c₂ ≤ c₁ * c₂ := Nat.mul_le_mul_right c₂ hc₁_gt
        _ = a + b := hc_mul.symm
    have hlt_max : a + b < 2 * max a b := by omega
    omega
  have hc₂_pow_lt : c₂ ^ z < (max a b) ^ z := Nat.pow_lt_pow_left hc₂_lt hz.ne'
  have hmax_lt : (max a b) ^ z < a ^ x * k ^ (x - y) + b ^ y := by
    rcases le_total b a with hba | hab_le
    · rw [max_eq_left hba]
      have h1 : a ^ z < a ^ x := Nat.pow_lt_pow_right ha (by omega)
      have h2 : a ^ x ≤ a ^ x * k ^ (x - y) :=
        Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
      have h3 : 0 < b ^ y := pow_pos (by omega) y
      omega
    · rw [max_eq_right hab_le]
      have h1 : b ^ z < b ^ y := Nat.pow_lt_pow_right hb hzy
      have h2 : 0 < a ^ x * k ^ (x - y) := by positivity
      omega
  omega

end Helpers

section ExponentOrdering

/-- **Sun–Tang exponent ordering theorem (2018)**: if $k > 1$, $\gcd(a, b) = 1$, $a > 2$, $b > 2$,
and $(x, y, z)$ is an exceptional positive integer solution to $(ak)^x + (bk)^y = ((a + b)k)^z$,
then either $y < z < x$ or $x < z < y$.
Reference: C. F. Sun and M. Tang, *On the Diophantine equation $(an)^x + (bn)^y = (cn)^z$*,
Chinese Ann. Math. Ser. A **39** (2018), 87–94. -/
theorem ordering_of_isExceptionalTernaryExpSol {a b k x y z : ℕ} (hk : 1 < k)
    (hcop : a.Coprime b) (ha : 2 < a) (hb : 2 < b)
    (hsol : IsExceptionalTernaryExpSol a b k x y z) :
    (y < z ∧ z < x) ∨ (x < z ∧ z < y) := by
  rcases lt_trichotomy x z with hxz | rfl | hzx
  · rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact (not_le_and_le_of_isExceptionalTernaryExpSol (by omega) (by omega) (by omega) hsol
        hxz.le hyz.le).elim
    · exact (not_le_and_le_of_isExceptionalTernaryExpSol (by omega) (by omega) (by omega) hsol
        hxz.le le_rfl).elim
    · exact Or.inr ⟨hxz, hzy⟩
  · rcases lt_trichotomy y x with hyx | rfl | hxy
    · exact (not_le_and_le_of_isExceptionalTernaryExpSol (by omega) (by omega) (by omega) hsol
        le_rfl hyx.le).elim
    · exact (not_le_and_le_of_isExceptionalTernaryExpSol (by omega) (by omega) (by omega) hsol
        le_rfl le_rfl).elim
    · exact (not_eq_and_lt_of_isTernaryExpSol (by omega) hcop.symm hb hsol.1.symm hxy).elim
  · rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact Or.inl ⟨hyz, hzx⟩
    · exact (not_eq_and_lt_of_isTernaryExpSol (by omega) hcop ha hsol.1 hzx).elim
    · rcases lt_trichotomy y x with hyx | rfl | hxy
      · exact (not_lt_and_lt_of_isTernaryExpSol hk hcop (by omega) (by omega) hsol.1 hzy hyx).elim
      · exact (not_eq_and_gt_of_isTernaryExpSol (by omega) hcop ha hb hsol.1 hzx).elim
      · exact (not_lt_and_lt_of_isTernaryExpSol hk hcop.symm (by omega) (by omega)
          hsol.1.symm hzx hxy).elim

end ExponentOrdering

section RadicalAndSplit

/-- **Sun–Tang radical-divisibility and coprime-splitting theorem (2018)**: if $k > 1$,
$\gcd(a, b) = 1$, $a > 1$, $b > 1$, and $(x, y, z)$ is a positive integer solution to
$(ak)^x + (bk)^y = ((a + b)k)^z$ with $y < z < x$, then $\mathrm{rad}(k) \mid b$ and $b$ factors
as $b = b_1 b_2$ with positive coprime integers $b_1 > 1$ and $b_2$ satisfying
$b_1^y = k^{z - y}$ and $a^x k^{x - z} + b_2^y = (a + b)^z$.
Reference: C. F. Sun and M. Tang, *Chinese Ann. Math. Ser. A* **39** (2018), 87–94. -/
theorem radical_dvd_and_exists_split_of_isTernaryExpSol {a b k x y z : ℕ} (hk : 1 < k)
    (hcop : a.Coprime b) (ha : 1 < a) (hb : 1 < b)
    (hsol : IsTernaryExpSol a b k x y z) (hyz : y < z) (hzx : z < x) :
    UniqueFactorizationMonoid.radical k ∣ b ∧
      ∃ b₁ b₂ : ℕ, 0 < b₁ ∧ 0 < b₂ ∧ b = b₁ * b₂ ∧ 1 < b₁ ∧ b₁.Coprime b₂ ∧
        b₁ ^ y = k ^ (z - y) ∧ a ^ x * k ^ (x - z) + b₂ ^ y = (a + b) ^ z := by
  obtain ⟨_, hy, _, heq⟩ := hsol
  have hk0 : k ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have ha0 : a ≠ 0 := by omega
  have hab0 : a + b ≠ 0 := by omega
  have heq1 : a ^ x * k ^ (x - y) + b ^ y = (a + b) ^ z * k ^ (z - y) := by
    have hpx : k ^ x = k ^ (x - y) * k ^ y := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have hpz : k ^ z = k ^ (z - y) * k ^ y := by rw [← pow_add, Nat.sub_add_cancel hyz.le]
    have hmul : (a ^ x * k ^ (x - y) + b ^ y) * k ^ y = ((a + b) ^ z * k ^ (z - y)) * k ^ y := by
      rw [add_mul, mul_assoc, mul_assoc, ← hpx, ← hpz, ← mul_pow, ← mul_pow, ← mul_pow]
      exact heq
    exact Nat.eq_of_mul_eq_mul_right (pow_pos (by omega) y) hmul
  have heq2 : a ^ x * k ^ (x - z) * k ^ (z - y) + b ^ y = (a + b) ^ z * k ^ (z - y) := by
    have hpx : k ^ (x - y) = k ^ (x - z) * k ^ (z - y) := by
      rw [← pow_add, show x - z + (z - y) = x - y by omega]
    rw [mul_assoc, ← hpx]
    exact heq1
  have hk_dvd_by : k ^ (z - y) ∣ b ^ y :=
    (Nat.dvd_add_right (dvd_mul_left (k ^ (z - y)) _)).mp (heq2.symm ▸ dvd_mul_left _ _)
  have hsub : k.primeFactors ⊆ b.primeFactors := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpk : p ∣ k := Nat.dvd_of_mem_primeFactors hp
    have hpby : p ∣ b ^ y := dvd_trans (dvd_pow hpk (by omega)) hk_dvd_by
    exact Nat.mem_primeFactors.mpr ⟨hp_prime, hp_prime.dvd_of_dvd_pow hpby, hb0⟩
  have hrad : UniqueFactorizationMonoid.radical k ∣ b := (Nat.radical_dvd_iff hb0).mpr hsub
  obtain ⟨b₁, b₂, hb₁_pos, hb₂_pos, hb_mul, hb₁_gt, hb_cop, hb₁_fac⟩ :=
    exists_smooth_split hk hb0 hsub
  have hb₁_pow : b₁ ^ y = k ^ (z - y) := by
    refine Nat.eq_of_factorization_eq (pow_ne_zero y hb₁_pos.ne') (pow_ne_zero _ hk0) fun p ↦ ?_
    rw [Nat.factorization_pow, Nat.factorization_pow, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, hb₁_fac p]
    by_cases hp : p ∈ k.primeFactors
    · simp only [hp, ↓reduceIte]
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpk : p ∣ k := Nat.dvd_of_mem_primeFactors hp
      have hpb : p ∣ b := Nat.dvd_of_mem_primeFactors (hsub hp)
      have hpna : ¬ p ∣ a := fun hpa ↦
        hp_prime.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)
      have hpnab : ¬ p ∣ a + b := fun hpab ↦ hpna ((Nat.dvd_add_left hpb).mp hpab)
      have hfa := factorization_pow_mul_pow_of_not_dvd ha0 hk0 hpna (e := x) (f := x - y)
      have hfw := factorization_pow_mul_pow_of_not_dvd hab0 hk0 hpnab (e := z) (f := z - y)
      have hfk_pos : 0 < k.factorization p := hp_prime.factorization_pos_of_dvd hk0 hpk
      have hlt_fac :
          ((a + b) ^ z * k ^ (z - y)).factorization p < (a ^ x * k ^ (x - y)).factorization p := by
        rw [hfa, hfw]
        exact Nat.mul_lt_mul_of_pos_right (by omega) hfk_pos
      have hult := factorization_eq_of_add_eq_of_lt_left hp_prime (pow_ne_zero y hb0)
        (mul_ne_zero (pow_ne_zero z hab0) (pow_ne_zero _ hk0)) heq1 hlt_fac
      rw [Nat.factorization_pow, smul_apply, smul_eq_mul, hfw] at hult
      exact hult
    · simp only [hp, ↓reduceIte, mul_zero]
      have hfk0 : k.factorization p = 0 := by
        rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
      rw [hfk0, mul_zero]
  have heq3 : a ^ x * k ^ (x - z) + b₂ ^ y = (a + b) ^ z := by
    have hmul : (a ^ x * k ^ (x - z) + b₂ ^ y) * k ^ (z - y) = (a + b) ^ z * k ^ (z - y) := by
      rw [add_mul, ← heq2, hb_mul, mul_pow, hb₁_pow, mul_comm (k ^ (z - y))]
    exact Nat.eq_of_mul_eq_mul_right (pow_pos (by omega) _) hmul
  exact ⟨hrad, b₁, b₂, hb₁_pos, hb₂_pos, hb_mul, hb₁_gt, hb_cop, hb₁_pow, heq3⟩

end RadicalAndSplit

section SharpnessWitnesses

/-- Concrete exceptional solution $(2 \cdot 3)^3 + (3 \cdot 3)^1 = ((2 + 3) \cdot 3)^2$ with
$y = 1 < z = 2 < x = 3$, demonstrating sharpness of the lower-bound conditions on $a$ and $b$. -/
theorem isExceptionalTernaryExpSol_two_three_three : IsExceptionalTernaryExpSol 2 3 3 3 1 2 := by
  rw [isExceptionalTernaryExpSol_iff, isTernaryExpSol_iff]
  decide

/-- Concrete exceptional solution $(2 \cdot 2)^3 + (3 \cdot 2)^2 = ((2 + 3) \cdot 2)^2$ with
$y = 2 = z < x = 3$, demonstrating sharpness of the condition $a, b > 2$ in
`Nat.ordering_of_isExceptionalTernaryExpSol`. -/
theorem isExceptionalTernaryExpSol_two_three_two : IsExceptionalTernaryExpSol 2 3 2 3 2 2 := by
  rw [isExceptionalTernaryExpSol_iff, isTernaryExpSol_iff]
  decide

end SharpnessWitnesses

end Nat

end
