module

public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Defs

/-!
# Sieve Dual Density and Single/Two-Sieve Euler-Product Convolution Identities

This module develops coprime multiplicativity on divisors of a modulus, the squarefree-supported
dual sieve density $h_g(d) = \prod_{p \mid d} g(p) / (1 - g(p))$, the conditional shifted local
density $\widetilde{g}_{g_0}(d) = \prod_{p \mid d} g(p) / (1 - g_0(p))$, and the exact ring-valued
and real-valued single-sieve, independent two-sieve, and coprime-support two-sieve Euler-product
divisor-sum convolution identities:

- **Multiplicativity on divisors and dual densities**: `Nat.IsMultiplicativeOnDivisors`,
  `Nat.sieveDualDensity`, and `Nat.shiftedSieveDensity`, with prime-factor product formulas on
  squarefree moduli, coprime multiplicativity, nonnegativity, prime evaluations, and the iterated
  shifted dual-density formula $g_1(p) / (1 - g_1(p) - g_2(p))$.
- **Ring-valued Euler-product convolution identities**: the three-way prime-factor partition of
  unity (`Nat.sum_coprime_divisors_mul_prod_one_sub_sub_eq_one`), the coprime two-sieve divisor-sum
  identity (`Nat.sum_coprime_divisors_mul_eq_sum_divisorSum_mul_prod`), and the single-sieve
  divisor-sum identity (`Nat.sum_divisors_mul_eq_sum_divisorSum_mul_prod`) over any commutative
  ring.
- **Real-valued dual-density decoupling identities**: the single-sieve dual-density factorization
  (`Nat.sum_divisors_mul_eq_prod_mul_sum_sieveDualDensity`), the independent two-sieve product
  identity (`Nat.sum_divisors_mul_mul_eq_prod_mul_prod_mul_sum_sieveDualDensity`), and the coprime
  two-sieve decoupling identity (`Nat.sum_coprime_divisors_mul_eq_prod_mul_sum_sieveDualDensity`).

## Main declarations

- `Nat.IsMultiplicativeOnDivisors`, `Nat.sieveDualDensity`, `Nat.shiftedSieveDensity`
- `Nat.sum_coprime_divisors_mul_prod_one_sub_sub_eq_one`,
  `Nat.sum_coprime_divisors_mul_eq_sum_divisorSum_mul_prod`,
  `Nat.sum_divisors_mul_eq_sum_divisorSum_mul_prod`
- `Nat.sum_divisors_mul_eq_prod_mul_sum_sieveDualDensity`,
  `Nat.sum_divisors_mul_mul_eq_prod_mul_prod_mul_sum_sieveDualDensity`,
  `Nat.sum_coprime_divisors_mul_eq_prod_mul_sum_sieveDualDensity`

## References

* John B. Friedlander, *A weaker but simpler sieve inequality*, arXiv:2607.05707 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Nat

/-- Multiplicativity of an arithmetic function $g : \mathbb{N} \to R$ on divisors of $P$:
$g(1) = 1$ and $g(a b) = g(a)\,g(b)$ whenever $a \mid P$, $b \mid P$, and $\gcd(a, b) = 1$. -/
def IsMultiplicativeOnDivisors {R : Type*} [MulOneClass R] (P : ℕ) (g : ℕ → R) : Prop :=
  g 1 = 1 ∧ ∀ ⦃a b : ℕ⦄, a ∣ P → b ∣ P → Nat.Coprime a b → g (a * b) = g a * g b

/-- Unfolding characterization of `Nat.IsMultiplicativeOnDivisors`. -/
@[simp, grind =]
lemma isMultiplicativeOnDivisors_iff {R : Type*} [MulOneClass R] {P : ℕ} {g : ℕ → R} :
    IsMultiplicativeOnDivisors P g ↔
      g 1 = 1 ∧ ∀ ⦃a b : ℕ⦄, a ∣ P → b ∣ P → Nat.Coprime a b → g (a * b) = g a * g b :=
  Iff.rfl

/-- Every globally multiplicative `ArithmeticFunction` is multiplicative on divisors of any
modulus $P$. -/
lemma _root_.ArithmeticFunction.IsMultiplicative.isMultiplicativeOnDivisors {R : Type*}
    [Semiring R] {g : ArithmeticFunction R} (hg : g.IsMultiplicative) (P : ℕ) :
    IsMultiplicativeOnDivisors P g :=
  ⟨hg.map_one, fun _ _ _ _ hcop ↦ hg.map_mul_of_coprime hcop⟩

/-- The constant unit function $n \mapsto 1$ is multiplicative on divisors of $P$. -/
lemma isMultiplicativeOnDivisors_const_one {R : Type*} [MulOneClass R] (P : ℕ) :
    IsMultiplicativeOnDivisors P (fun _ ↦ (1 : R)) :=
  ⟨rfl, fun _ _ _ _ _ ↦ (mul_one 1).symm⟩

/-- The unit indicator $n \mapsto \mathbf{1}_{n = 1}$ is multiplicative on divisors of $P$. -/
lemma isMultiplicativeOnDivisors_ite_one {R : Type*} [MulZeroOneClass R] (P : ℕ) :
    IsMultiplicativeOnDivisors P (fun n ↦ if n = 1 then (1 : R) else 0) := by
  refine ⟨by simp, fun a b _ _ _ ↦ ?_⟩
  by_cases ha : a = 1 <;> by_cases hb : b = 1 <;> simp [ha, hb, mul_eq_one]

/-- Non-constant satisfiability witness for `Nat.IsMultiplicativeOnDivisors` over any nontrivial
monoid with zero and one. -/
lemma exists_isMultiplicativeOnDivisors {R : Type*} [MulZeroOneClass R] [Nontrivial R] (P : ℕ) :
    ∃ g : ℕ → R, IsMultiplicativeOnDivisors P g ∧ g 2 ≠ g 1 :=
  ⟨fun n ↦ if n = 1 then 1 else 0, isMultiplicativeOnDivisors_ite_one P, by simp⟩

/-- Over a nontrivial monoid with zero, the identically zero function is not multiplicative on
divisors of $P$. -/
lemma not_isMultiplicativeOnDivisors_zero {R : Type*} [MulZeroOneClass R] [Nontrivial R] (P : ℕ) :
    ¬ IsMultiplicativeOnDivisors P (fun _ ↦ (0 : R)) :=
  fun h ↦ zero_ne_one h.1

/-- Non-tautology witness for `Nat.IsMultiplicativeOnDivisors` over any nontrivial monoid with
zero. -/
lemma exists_not_isMultiplicativeOnDivisors {R : Type*} [MulZeroOneClass R] [Nontrivial R]
    (P : ℕ) : ∃ g : ℕ → R, ¬ IsMultiplicativeOnDivisors P g :=
  ⟨fun _ ↦ 0, not_isMultiplicativeOnDivisors_zero P⟩

/-- Multiplicativity on divisors of $P$ restricts to any divisor $Q \mid P$. -/
lemma IsMultiplicativeOnDivisors.mono_dvd {R : Type*} [MulOneClass R] {P Q : ℕ} {g : ℕ → R}
    (hg : IsMultiplicativeOnDivisors P g) (hQP : Q ∣ P) :
    IsMultiplicativeOnDivisors Q g :=
  ⟨hg.1, fun _ _ ha hb hcop ↦ hg.2 (ha.trans hQP) (hb.trans hQP) hcop⟩

/-- On divisors $d \mid P$ of a squarefree modulus $P$, a function multiplicative on divisors of
$P$ factors as $\prod_{p \in d.\mathrm{primeFactors}} g(p)$. -/
lemma IsMultiplicativeOnDivisors.eq_prod_primeFactors {R : Type*} [CommMonoid R] {P d : ℕ}
    {g : ℕ → R} (hP : Squarefree P) (hg : IsMultiplicativeOnDivisors P g) (hd : d ∣ P) :
    g d = ∏ p ∈ d.primeFactors, g p := by
  have hd_sq : Squarefree d := hP.squarefree_of_dvd hd
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hd_sq]
  have hsub : ∀ p ∈ d.primeFactors, p.Prime ∧ p ∣ P := fun p hp ↦
    ⟨Nat.prime_of_mem_primeFactors hp, (Nat.dvd_of_mem_primeFactors hp).trans hd⟩
  have hprod : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p ∣ P) →
      (∏ p ∈ S, p) ∣ P ∧ g (∏ p ∈ S, p) = ∏ p ∈ S, g p := by
    intro S
    induction S using Finset.cons_induction with
    | empty => intro _; exact ⟨one_dvd P, hg.1⟩
    | cons p s hps ih =>
      intro hS
      have hp := hS p (Finset.mem_cons_self p s)
      obtain ⟨hsP, ihg⟩ := ih fun q hq ↦ hS q (Finset.mem_cons_of_mem hq)
      have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
        Nat.Coprime.prod_right fun q hq ↦ hp.1.coprime_iff_not_dvd.mpr fun hdvd ↦ hps <| by
          have hq' := (hS q (Finset.mem_cons_of_mem hq)).1
          exact (((Nat.dvd_prime hq').mp hdvd).resolve_left hp.1.ne_one) ▸ hq
      rw [Finset.prod_cons, Finset.prod_cons]
      exact ⟨hcop.mul_dvd_of_dvd_of_dvd hp.2 hsP, by rw [hg.2 hp.2 hsP hcop, ihg]⟩
  exact (hprod d.primeFactors hsub).2

/-- Squarefree-supported dual sieve density
$h_g(d) := \prod_{p \in d.\mathrm{primeFactors}} \frac{g(p)}{1 - g(p)}$ when $d$ is squarefree and
$g(p) \ne 1$ for every prime factor $p$ of $d$, and $0$ otherwise. -/
noncomputable def sieveDualDensity (g : ℕ → ℝ) (d : ℕ) : ℝ :=
  if Squarefree d ∧ ∀ p ∈ d.primeFactors, g p ≠ 1 then
    ∏ p ∈ d.primeFactors, (g p / (1 - g p))
  else 0

/-- Definitional unfolding of `Nat.sieveDualDensity`. -/
lemma sieveDualDensity_def (g : ℕ → ℝ) (d : ℕ) :
    sieveDualDensity g d =
      if Squarefree d ∧ ∀ p ∈ d.primeFactors, g p ≠ 1 then
        ∏ p ∈ d.primeFactors, (g p / (1 - g p))
      else 0 :=
  rfl

/-- At $d = 0$, `Nat.sieveDualDensity` vanishes. -/
@[simp, grind =]
lemma sieveDualDensity_zero (g : ℕ → ℝ) : sieveDualDensity g 0 = 0 := by
  simp [sieveDualDensity_def]

/-- At $d = 1$, `Nat.sieveDualDensity` equals $1$. -/
@[simp, grind =]
lemma sieveDualDensity_one (g : ℕ → ℝ) : sieveDualDensity g 1 = 1 := by
  simp [sieveDualDensity_def]

/-- On any non-squarefree integer $d$, `Nat.sieveDualDensity` vanishes. -/
lemma sieveDualDensity_of_not_squarefree (g : ℕ → ℝ) {d : ℕ} (hd : ¬ Squarefree d) :
    sieveDualDensity g d = 0 := by
  simp [sieveDualDensity_def, hd]

/-- Prime-factor product formula for `Nat.sieveDualDensity` on a squarefree integer $d$ with
$g(p) \ne 1$ for all $p \in d.\mathrm{primeFactors}$. -/
lemma sieveDualDensity_of_squarefree (g : ℕ → ℝ) {d : ℕ} (hd : Squarefree d)
    (hg : ∀ p ∈ d.primeFactors, g p ≠ 1) :
    sieveDualDensity g d = ∏ p ∈ d.primeFactors, (g p / (1 - g p)) := by
  rw [sieveDualDensity_def]
  split_ifs with h
  · rfl
  · exact False.elim (h ⟨hd, hg⟩)

/-- At a prime $p$ with $g(p) \ne 1$, `Nat.sieveDualDensity g p` evaluates to
$g(p) / (1 - g(p))$. -/
@[grind =]
lemma sieveDualDensity_prime (g : ℕ → ℝ) {p : ℕ} (hp : p.Prime) (hg : g p ≠ 1) :
    sieveDualDensity g p = g p / (1 - g p) := by
  rw [sieveDualDensity_of_squarefree g hp.squarefree (by simpa [hp.primeFactors] using hg),
    hp.primeFactors, Finset.prod_singleton]

/-- Coprime multiplicativity of `Nat.sieveDualDensity`. -/
theorem sieveDualDensity_mul_of_coprime (g : ℕ → ℝ) {a b : ℕ} (hcop : Nat.Coprime a b) :
    sieveDualDensity g (a * b) = sieveDualDensity g a * sieveDualDensity g b := by
  by_cases ha : Squarefree a ∧ ∀ p ∈ a.primeFactors, g p ≠ 1
  · by_cases hb : Squarefree b ∧ ∀ p ∈ b.primeFactors, g p ≠ 1
    · have hab_sq : Squarefree (a * b) := Nat.squarefree_mul_iff.mpr ⟨hcop, ha.1, hb.1⟩
      have hab_ne : ∀ p ∈ (a * b).primeFactors, g p ≠ 1 := fun p hp ↦ by
        rw [hcop.primeFactors_mul] at hp
        exact (Finset.mem_union.mp hp).elim (ha.2 p) (hb.2 p)
      rw [sieveDualDensity_of_squarefree g hab_sq hab_ne,
        sieveDualDensity_of_squarefree g ha.1 ha.2,
        sieveDualDensity_of_squarefree g hb.1 hb.2, hcop.primeFactors_mul,
        Finset.prod_union hcop.disjoint_primeFactors]
    · have hab : ¬ (Squarefree (a * b) ∧ ∀ p ∈ (a * b).primeFactors, g p ≠ 1) := fun h ↦
        hb ⟨(Nat.squarefree_mul_iff.mp h.1).2.2,
          fun p hp ↦ h.2 p (hcop.primeFactors_mul ▸ Finset.mem_union_right _ hp)⟩
      simp only [sieveDualDensity_def, hb, hab, ↓reduceIte, mul_zero]
  · have hab : ¬ (Squarefree (a * b) ∧ ∀ p ∈ (a * b).primeFactors, g p ≠ 1) := fun h ↦
      ha ⟨(Nat.squarefree_mul_iff.mp h.1).2.1,
        fun p hp ↦ h.2 p (hcop.primeFactors_mul ▸ Finset.mem_union_left _ hp)⟩
    simp only [sieveDualDensity_def, ha, hab, ↓reduceIte, zero_mul]

/-- `Nat.sieveDualDensity g` is multiplicative on divisors of every modulus $P$. -/
lemma isMultiplicativeOnDivisors_sieveDualDensity (g : ℕ → ℝ) (P : ℕ) :
    IsMultiplicativeOnDivisors P (sieveDualDensity g) :=
  ⟨sieveDualDensity_one g, fun _ _ _ _ hcop ↦ sieveDualDensity_mul_of_coprime g hcop⟩

/-- Nonnegativity of `Nat.sieveDualDensity g d` when $0 \le g(p) < 1$ on all prime factors of
$d$. -/
lemma sieveDualDensity_nonneg {g : ℕ → ℝ} {d : ℕ}
    (hg : ∀ p ∈ d.primeFactors, 0 ≤ g p ∧ g p < 1) : 0 ≤ sieveDualDensity g d := by
  by_cases hd : Squarefree d
  · rw [sieveDualDensity_of_squarefree g hd fun p hp ↦ (hg p hp).2.ne]
    exact Finset.prod_nonneg fun p hp ↦ div_nonneg (hg p hp).1 (by linarith [(hg p hp).2])
  · rw [sieveDualDensity_of_not_squarefree g hd]

/-- Conditional shifted local density
$\widetilde{g_1}_{g_2}(d) := \prod_{p \in d.\mathrm{primeFactors}} \frac{g_1(p)}{1 - g_2(p)}$ when
$d$ is squarefree and $g_2(p) \ne 1$ for every prime factor $p$ of $d$, and $0$ otherwise. -/
noncomputable def shiftedSieveDensity (g₁ g₂ : ℕ → ℝ) (d : ℕ) : ℝ :=
  if Squarefree d ∧ ∀ p ∈ d.primeFactors, g₂ p ≠ 1 then
    ∏ p ∈ d.primeFactors, (g₁ p / (1 - g₂ p))
  else 0

/-- Definitional unfolding of `Nat.shiftedSieveDensity`. -/
lemma shiftedSieveDensity_def (g₁ g₂ : ℕ → ℝ) (d : ℕ) :
    shiftedSieveDensity g₁ g₂ d =
      if Squarefree d ∧ ∀ p ∈ d.primeFactors, g₂ p ≠ 1 then
        ∏ p ∈ d.primeFactors, (g₁ p / (1 - g₂ p))
      else 0 :=
  rfl

/-- At $d = 0$, `Nat.shiftedSieveDensity` vanishes. -/
@[simp, grind =]
lemma shiftedSieveDensity_zero (g₁ g₂ : ℕ → ℝ) : shiftedSieveDensity g₁ g₂ 0 = 0 := by
  simp [shiftedSieveDensity_def]

/-- At $d = 1$, `Nat.shiftedSieveDensity` equals $1$. -/
@[simp, grind =]
lemma shiftedSieveDensity_one (g₁ g₂ : ℕ → ℝ) : shiftedSieveDensity g₁ g₂ 1 = 1 := by
  simp [shiftedSieveDensity_def]

/-- On any non-squarefree integer $d$, `Nat.shiftedSieveDensity` vanishes. -/
lemma shiftedSieveDensity_of_not_squarefree (g₁ g₂ : ℕ → ℝ) {d : ℕ} (hd : ¬ Squarefree d) :
    shiftedSieveDensity g₁ g₂ d = 0 := by
  simp [shiftedSieveDensity_def, hd]

/-- Prime-factor product formula for `Nat.shiftedSieveDensity` on a squarefree integer $d$ with
$g_2(p) \ne 1$ for all $p \in d.\mathrm{primeFactors}$. -/
lemma shiftedSieveDensity_of_squarefree (g₁ g₂ : ℕ → ℝ) {d : ℕ} (hd : Squarefree d)
    (hg₂ : ∀ p ∈ d.primeFactors, g₂ p ≠ 1) :
    shiftedSieveDensity g₁ g₂ d = ∏ p ∈ d.primeFactors, (g₁ p / (1 - g₂ p)) := by
  rw [shiftedSieveDensity_def]
  split_ifs with h
  · rfl
  · exact False.elim (h ⟨hd, hg₂⟩)

/-- At a prime $p$ with $g_2(p) \ne 1$, `Nat.shiftedSieveDensity g₁ g₂ p` evaluates to
$g_1(p) / (1 - g_2(p))$. -/
@[grind =]
lemma shiftedSieveDensity_prime (g₁ g₂ : ℕ → ℝ) {p : ℕ} (hp : p.Prime) (hg₂ : g₂ p ≠ 1) :
    shiftedSieveDensity g₁ g₂ p = g₁ p / (1 - g₂ p) := by
  rw [shiftedSieveDensity_of_squarefree g₁ g₂ hp.squarefree
    (by simpa [hp.primeFactors] using hg₂), hp.primeFactors, Finset.prod_singleton]

/-- Coprime multiplicativity of `Nat.shiftedSieveDensity`. -/
theorem shiftedSieveDensity_mul_of_coprime (g₁ g₂ : ℕ → ℝ) {a b : ℕ} (hcop : Nat.Coprime a b) :
    shiftedSieveDensity g₁ g₂ (a * b) =
      shiftedSieveDensity g₁ g₂ a * shiftedSieveDensity g₁ g₂ b := by
  by_cases ha : Squarefree a ∧ ∀ p ∈ a.primeFactors, g₂ p ≠ 1
  · by_cases hb : Squarefree b ∧ ∀ p ∈ b.primeFactors, g₂ p ≠ 1
    · have hab_sq : Squarefree (a * b) := Nat.squarefree_mul_iff.mpr ⟨hcop, ha.1, hb.1⟩
      have hab_ne : ∀ p ∈ (a * b).primeFactors, g₂ p ≠ 1 := fun p hp ↦ by
        rw [hcop.primeFactors_mul] at hp
        exact (Finset.mem_union.mp hp).elim (ha.2 p) (hb.2 p)
      rw [shiftedSieveDensity_of_squarefree g₁ g₂ hab_sq hab_ne,
        shiftedSieveDensity_of_squarefree g₁ g₂ ha.1 ha.2,
        shiftedSieveDensity_of_squarefree g₁ g₂ hb.1 hb.2, hcop.primeFactors_mul,
        Finset.prod_union hcop.disjoint_primeFactors]
    · have hab : ¬ (Squarefree (a * b) ∧ ∀ p ∈ (a * b).primeFactors, g₂ p ≠ 1) := fun h ↦
        hb ⟨(Nat.squarefree_mul_iff.mp h.1).2.2,
          fun p hp ↦ h.2 p (hcop.primeFactors_mul ▸ Finset.mem_union_right _ hp)⟩
      simp only [shiftedSieveDensity_def, hb, hab, ↓reduceIte, mul_zero]
  · have hab : ¬ (Squarefree (a * b) ∧ ∀ p ∈ (a * b).primeFactors, g₂ p ≠ 1) := fun h ↦
      ha ⟨(Nat.squarefree_mul_iff.mp h.1).2.1,
        fun p hp ↦ h.2 p (hcop.primeFactors_mul ▸ Finset.mem_union_left _ hp)⟩
    simp only [shiftedSieveDensity_def, ha, hab, ↓reduceIte, zero_mul]

/-- `Nat.shiftedSieveDensity g₁ g₂` is multiplicative on divisors of every modulus $P$. -/
lemma isMultiplicativeOnDivisors_shiftedSieveDensity (g₁ g₂ : ℕ → ℝ) (P : ℕ) :
    IsMultiplicativeOnDivisors P (shiftedSieveDensity g₁ g₂) :=
  ⟨shiftedSieveDensity_one g₁ g₂,
    fun _ _ _ _ hcop ↦ shiftedSieveDensity_mul_of_coprime g₁ g₂ hcop⟩

/-- Nonnegativity of `Nat.shiftedSieveDensity g₁ g₂ d` when $0 \le g_1(p)$ and $g_2(p) < 1$ on all
prime factors of $d$. -/
lemma shiftedSieveDensity_nonneg {g₁ g₂ : ℕ → ℝ} {d : ℕ}
    (hg : ∀ p ∈ d.primeFactors, 0 ≤ g₁ p ∧ g₂ p < 1) : 0 ≤ shiftedSieveDensity g₁ g₂ d := by
  by_cases hd : Squarefree d
  · rw [shiftedSieveDensity_of_squarefree g₁ g₂ hd fun p hp ↦ (hg p hp).2.ne]
    exact Finset.prod_nonneg fun p hp ↦ div_nonneg (hg p hp).1 (by linarith [(hg p hp).2])
  · rw [shiftedSieveDensity_of_not_squarefree g₁ g₂ hd]

/-- At a prime $p$ with $g_2(p) \ne 1$ and $1 - g_1(p) - g_2(p) \ne 0$, the dual density of
`Nat.shiftedSieveDensity g₁ g₂` evaluates to $g_1(p) / (1 - g_1(p) - g_2(p))$. -/
theorem sieveDualDensity_shiftedSieveDensity_prime {g₁ g₂ : ℕ → ℝ} {p : ℕ} (hp : p.Prime)
    (hg₂ : g₂ p ≠ 1) (hg₁₂ : 1 - g₁ p - g₂ p ≠ 0) :
    sieveDualDensity (shiftedSieveDensity g₁ g₂) p = g₁ p / (1 - g₁ p - g₂ p) := by
  have hsub : 1 - g₂ p ≠ 0 := sub_ne_zero.mpr hg₂.symm
  have hshift_ne : shiftedSieveDensity g₁ g₂ p ≠ 1 := by
    rw [shiftedSieveDensity_prime g₁ g₂ hp hg₂]
    intro heq
    have h1 : g₁ p = 1 - g₂ p := (div_eq_one_iff_eq hsub).mp heq
    exact hg₁₂ (by linarith)
  rw [sieveDualDensity_prime _ hp hshift_ne, shiftedSieveDensity_prime _ _ hp hg₂]
  have hden : 1 - g₁ p / (1 - g₂ p) = (1 - g₁ p - g₂ p) / (1 - g₂ p) := by
    rw [one_sub_div hsub]
    ring
  rw [hden, div_div_div_cancel_right₀ hsub]

/-- Induction principle on squarefree natural numbers: any predicate holding at $1$ and closed
under multiplying by a fresh prime $p \nmid m$ holds for every squarefree integer $Q$. -/
lemma squarefree_induction {P : ℕ → Prop} (h1 : P 1)
    (hmul : ∀ p m : ℕ, p.Prime → ¬ p ∣ m → Squarefree m → P m → P (p * m))
    {Q : ℕ} (hQ : Squarefree Q) : P Q := by
  rw [← Nat.prod_primeFactors_of_squarefree hQ]
  have hS : ∀ p ∈ Q.primeFactors, p.Prime := fun _ hp ↦ Nat.prime_of_mem_primeFactors hp
  revert hS
  induction Q.primeFactors using Finset.cons_induction with
  | empty => intro _; exact h1
  | cons p s hps ih =>
    intro hS
    have hp : p.Prime := hS p (Finset.mem_cons_self p s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq ↦ hS q (Finset.mem_cons_of_mem hq)
    have hndvd : ¬ p ∣ ∏ q ∈ s, q := by
      rw [Prime.dvd_finsetProd_iff hp.prime]
      rintro ⟨q, hq, hpq⟩
      exact hps ((((Nat.dvd_prime (hs_prime q hq)).mp hpq).resolve_left hp.ne_one) ▸ hq)
    have hsq_s : Squarefree (∏ q ∈ s, q) := by
      clear ih hps hp hndvd hS
      revert hs_prime
      induction s using Finset.cons_induction with
      | empty => intro _; exact squarefree_one
      | cons q t hqt iht =>
        intro hs_prime
        have hq : q.Prime := hs_prime q (Finset.mem_cons_self q t)
        have ht_prime : ∀ r ∈ t, r.Prime := fun r hr ↦ hs_prime r (Finset.mem_cons_of_mem hr)
        have hcop : Nat.Coprime q (∏ r ∈ t, r) :=
          Nat.Coprime.prod_right fun r hr ↦ hq.coprime_iff_not_dvd.mpr fun hd ↦
            hqt ((((Nat.dvd_prime (ht_prime r hr)).mp hd).resolve_left hq.ne_one) ▸ hr)
        rw [Finset.prod_cons, Nat.squarefree_mul_iff]
        exact ⟨hcop, hq.squarefree, iht ht_prime⟩
    rw [Finset.prod_cons]
    exact hmul p (∏ q ∈ s, q) hp hndvd hsq_s (ih hs_prime)

/-- Three-way prime-factor partition of unity over a squarefree modulus $Q$: summing
$g_1(c_1)\,g_2(c_2)\prod_{p \mid Q,\, p \nmid c_1 c_2} (1 - g_1(p) - g_2(p))$ over all coprime
divisor pairs $(c_1, c_2)$ of $Q$ yields $1$. -/
theorem sum_coprime_divisors_mul_prod_one_sub_sub_eq_one {R : Type*} [CommRing R] {Q : ℕ}
    (hQ : Squarefree Q) {g₁ g₂ : ℕ → R} (hg₁ : IsMultiplicativeOnDivisors Q g₁)
    (hg₂ : IsMultiplicativeOnDivisors Q g₂) :
    (∑ c ∈ (Q.divisors ×ˢ Q.divisors).filter (fun c ↦ Nat.Coprime c.1 c.2),
      g₁ c.1 * g₂ c.2 *
        ∏ p ∈ Q.primeFactors with ¬ p ∣ c.1 * c.2, (1 - g₁ p - g₂ p)) = 1 := by
  revert hg₁ hg₂
  refine squarefree_induction
    (P := fun Q ↦ ∀ {g₁ g₂ : ℕ → R},
      IsMultiplicativeOnDivisors Q g₁ → IsMultiplicativeOnDivisors Q g₂ →
        (∑ c ∈ (Q.divisors ×ˢ Q.divisors).filter (fun c ↦ Nat.Coprime c.1 c.2),
          g₁ c.1 * g₂ c.2 *
            ∏ p ∈ Q.primeFactors with ¬ p ∣ c.1 * c.2, (1 - g₁ p - g₂ p)) = 1)
    ?_ ?_ hQ
  · intro g₁ g₂ hg₁ hg₂
    have hflt1 : (({(1, 1)} : Finset (ℕ × ℕ)).filter fun c ↦ Nat.Coprime c.1 c.2) =
        {(1, 1)} := by decide
    simp only [Nat.divisors_one, Finset.singleton_product_singleton, hflt1,
      Finset.sum_singleton, Nat.primeFactors_one, Finset.filter_empty, Finset.prod_empty,
      hg₁.1, hg₂.1, mul_one]
  · intro p m hp hpm hm ih g₁ g₂ hg₁ hg₂
    have hcop_pm : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hpm
    have hm0 : m ≠ 0 := hm.ne_zero
    have hp0 : p ≠ 0 := hp.ne_zero
    have hpm0 : p * m ≠ 0 := mul_ne_zero hp0 hm0
    have hg₁m : IsMultiplicativeOnDivisors m g₁ := hg₁.mono_dvd (dvd_mul_left m p)
    have hg₂m : IsMultiplicativeOnDivisors m g₂ := hg₂.mono_dvd (dvd_mul_left m p)
    have hpf : (p * m).primeFactors = insert p m.primeFactors := by
      rw [hcop_pm.primeFactors_mul, hp.primeFactors, Finset.singleton_union]
    have hp_not_mem : p ∉ m.primeFactors := fun hmem ↦ hpm (Nat.dvd_of_mem_primeFactors hmem)
    let S := (m.divisors ×ˢ m.divisors).filter (fun c : ℕ × ℕ ↦ Nat.Coprime c.1 c.2)
    let f₀ : ℕ × ℕ → ℕ × ℕ := fun c ↦ (c.1, c.2)
    let f₁ : ℕ × ℕ → ℕ × ℕ := fun c ↦ (p * c.1, c.2)
    let f₂ : ℕ × ℕ → ℕ × ℕ := fun c ↦ (c.1, p * c.2)
    have hbij : ((p * m).divisors ×ˢ (p * m).divisors).filter (fun c ↦ Nat.Coprime c.1 c.2) =
        S.image f₀ ∪ S.image f₁ ∪ S.image f₂ := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Nat.mem_divisors, Finset.mem_union,
        Finset.mem_image, Prod.exists, S, f₀, f₁, f₂]
      constructor
      · rintro ⟨⟨⟨ha, _⟩, ⟨hb, _⟩⟩, hab⟩
        by_cases hpa : p ∣ a
        · rcases hpa with ⟨a', rfl⟩
          have ha'm : a' ∣ m := (Nat.mul_dvd_mul_iff_left hp.pos).mp ha
          have hpb : ¬ p ∣ b := fun hpb ↦
            Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, dvd_mul_right p a', hpb⟩ hab
          have hbm : b ∣ m := (hp.coprime_iff_not_dvd.mpr hpb).symm.dvd_of_dvd_mul_left hb
          exact Or.inl (Or.inr ⟨a', b,
            ⟨⟨⟨ha'm, hm0⟩, ⟨hbm, hm0⟩⟩, (Nat.coprime_mul_iff_left.mp hab).2⟩, rfl⟩)
        · have ham : a ∣ m := (hp.coprime_iff_not_dvd.mpr hpa).symm.dvd_of_dvd_mul_left ha
          by_cases hpb : p ∣ b
          · rcases hpb with ⟨b', rfl⟩
            have hb'm : b' ∣ m := (Nat.mul_dvd_mul_iff_left hp.pos).mp hb
            exact Or.inr ⟨a, b',
              ⟨⟨⟨ham, hm0⟩, ⟨hb'm, hm0⟩⟩, (Nat.coprime_mul_iff_right.mp hab).2⟩, rfl⟩
          · have hbm : b ∣ m := (hp.coprime_iff_not_dvd.mpr hpb).symm.dvd_of_dvd_mul_left hb
            exact Or.inl (Or.inl ⟨a, b, ⟨⟨⟨ham, hm0⟩, ⟨hbm, hm0⟩⟩, hab⟩, rfl⟩)
      · rintro ((⟨a', b', ⟨⟨⟨ha, _⟩, ⟨hb, _⟩⟩, hcop⟩, heq⟩ |
            ⟨a', b', ⟨⟨⟨ha, _⟩, ⟨hb, _⟩⟩, hcop⟩, heq⟩) |
            ⟨a', b', ⟨⟨⟨ha, _⟩, ⟨hb, _⟩⟩, hcop⟩, heq⟩) <;>
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        · exact ⟨⟨⟨ha.trans (dvd_mul_left m p), hpm0⟩, ⟨hb.trans (dvd_mul_left m p), hpm0⟩⟩, hcop⟩
        · exact ⟨⟨⟨mul_dvd_mul_left p ha, hpm0⟩, ⟨hb.trans (dvd_mul_left m p), hpm0⟩⟩,
            (hcop_pm.coprime_dvd_right hb).mul_left hcop⟩
        · exact ⟨⟨⟨ha.trans (dvd_mul_left m p), hpm0⟩, ⟨mul_dvd_mul_left p hb, hpm0⟩⟩,
            (hcop_pm.coprime_dvd_right ha).symm.mul_right hcop⟩
    have hndvd_m : ∀ {x : ℕ}, x ∈ m.divisors → ¬ p ∣ x := fun hx hpx ↦
      hpm (hpx.trans (Nat.dvd_of_mem_divisors hx))
    have hdisj₀₁ : Disjoint (S.image f₀) (S.image f₁) := by
      refine Finset.disjoint_left.mpr ?_
      rintro _ ha hb
      rcases Finset.mem_image.mp ha with ⟨c, hc, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨d, _, heq⟩
      exact hndvd_m (Finset.mem_product.mp (Finset.mem_filter.mp hc).1).1
        ⟨d.1, (Prod.mk.inj heq).1.symm⟩
    have hdisj₀₁_₂ : Disjoint (S.image f₀ ∪ S.image f₁) (S.image f₂) := by
      refine Finset.disjoint_left.mpr ?_
      rintro _ hab hc
      rcases Finset.mem_image.mp hc with ⟨d, _, heq⟩
      rcases Finset.mem_union.mp hab with ha | hb
      · rcases Finset.mem_image.mp ha with ⟨c, hc', rfl⟩
        exact hndvd_m (Finset.mem_product.mp (Finset.mem_filter.mp hc').1).2
          ⟨d.2, (Prod.mk.inj heq).2.symm⟩
      · rcases Finset.mem_image.mp hb with ⟨c, hc', rfl⟩
        exact hndvd_m (Finset.mem_product.mp (Finset.mem_filter.mp hc').1).2
          ⟨d.2, (Prod.mk.inj heq).2.symm⟩
    have hinj₀ : Set.InjOn f₀ S := fun _ _ _ _ h ↦ h
    have hinj₁ : Set.InjOn f₁ S := fun x _ y _ h ↦
      Prod.ext (mul_left_cancel₀ hp0 (Prod.mk.inj h).1) (Prod.mk.inj h).2
    have hinj₂ : Set.InjOn f₂ S := fun x _ y _ h ↦
      Prod.ext (Prod.mk.inj h).1 (mul_left_cancel₀ hp0 (Prod.mk.inj h).2)
    rw [hbij, Finset.sum_union hdisj₀₁_₂, Finset.sum_union hdisj₀₁,
      Finset.sum_image hinj₀, Finset.sum_image hinj₁, Finset.sum_image hinj₂,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hterm : ∀ c ∈ S,
        g₁ c.1 * g₂ c.2 * (∏ q ∈ (p * m).primeFactors with ¬ q ∣ c.1 * c.2, (1 - g₁ q - g₂ q)) +
        g₁ (p * c.1) * g₂ c.2 *
          (∏ q ∈ (p * m).primeFactors with ¬ q ∣ p * c.1 * c.2, (1 - g₁ q - g₂ q)) +
        g₁ c.1 * g₂ (p * c.2) *
          (∏ q ∈ (p * m).primeFactors with ¬ q ∣ c.1 * (p * c.2), (1 - g₁ q - g₂ q)) =
        g₁ c.1 * g₂ c.2 * (∏ q ∈ m.primeFactors with ¬ q ∣ c.1 * c.2, (1 - g₁ q - g₂ q)) := by
      intro c hc
      rcases Finset.mem_filter.mp hc with ⟨hcm, _⟩
      rcases Finset.mem_product.mp hcm with ⟨hc1, hc2⟩
      have hc1m := Nat.dvd_of_mem_divisors hc1
      have hc2m := Nat.dvd_of_mem_divisors hc2
      have hpc1 : ¬ p ∣ c.1 := hndvd_m hc1
      have hpc2 : ¬ p ∣ c.2 := hndvd_m hc2
      have hpc12 : ¬ p ∣ c.1 * c.2 := fun hdvd ↦
        (hp.dvd_mul.mp hdvd).elim hpc1 hpc2
      have hgm1 : g₁ (p * c.1) = g₁ p * g₁ c.1 :=
        hg₁.2 (dvd_mul_right p m) (hc1m.trans (dvd_mul_left m p)) (hcop_pm.coprime_dvd_right hc1m)
      have hgm2 : g₂ (p * c.2) = g₂ p * g₂ c.2 :=
        hg₂.2 (dvd_mul_right p m) (hc2m.trans (dvd_mul_left m p)) (hcop_pm.coprime_dvd_right hc2m)
      have hflt0 : ((p * m).primeFactors.filter fun q ↦ ¬ q ∣ c.1 * c.2) =
          insert p (m.primeFactors.filter fun q ↦ ¬ q ∣ c.1 * c.2) := by
        ext q; simp only [hpf, Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hqm, hqd⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hqm, hqd⟩
        · rintro (rfl | ⟨hqm, hqd⟩)
          · exact ⟨Or.inl rfl, hpc12⟩
          · exact ⟨Or.inr hqm, hqd⟩
      have hflt1 : ((p * m).primeFactors.filter fun q ↦ ¬ q ∣ p * c.1 * c.2) =
          m.primeFactors.filter fun q ↦ ¬ q ∣ c.1 * c.2 := by
        ext q; simp only [hpf, Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hqm, hqd⟩
          · exact False.elim (hqd (dvd_mul_of_dvd_left (dvd_mul_right q c.1) c.2))
          · exact ⟨hqm, fun hd ↦ hqd (mul_assoc p c.1 c.2 ▸ dvd_mul_of_dvd_right hd p)⟩
        · rintro ⟨hqm, hqd⟩
          have hqp : q ≠ p := fun h ↦ hp_not_mem (h ▸ hqm)
          have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hqm
          refine ⟨Or.inr hqm, fun hd ↦ hqd ?_⟩
          rw [mul_assoc] at hd
          exact (hqprime.dvd_mul.mp hd).resolve_left fun hqp' ↦
            hqp (((Nat.dvd_prime hp).mp hqp').resolve_left hqprime.ne_one)
      have hflt2 : ((p * m).primeFactors.filter fun q ↦ ¬ q ∣ c.1 * (p * c.2)) =
          m.primeFactors.filter fun q ↦ ¬ q ∣ c.1 * c.2 := by
        rw [show c.1 * (p * c.2) = p * c.1 * c.2 by ring]
        exact hflt1
      have hp_not_flt : p ∉ m.primeFactors.filter fun q ↦ ¬ q ∣ c.1 * c.2 :=
        fun h ↦ hp_not_mem (Finset.mem_filter.mp h).1
      rw [hgm1, hgm2, hflt0, Finset.prod_insert hp_not_flt, hflt1, hflt2]
      ring
    rw [Finset.sum_congr rfl hterm]
    exact ih hg₁m hg₂m

/-- Coprime two-sieve Euler-product divisor-sum convolution identity over a commutative ring. -/
theorem sum_coprime_divisors_mul_eq_sum_divisorSum_mul_prod {R : Type*} [CommRing R] {P : ℕ}
    (hP : Squarefree P) (w₁ w₂ : ℕ → R) {g₁ g₂ : ℕ → R}
    (hg₁ : IsMultiplicativeOnDivisors P g₁) (hg₂ : IsMultiplicativeOnDivisors P g₂) :
    (∑ d ∈ (P.divisors ×ˢ P.divisors).filter (fun d ↦ Nat.Coprime d.1 d.2),
      w₁ d.1 * w₂ d.2 * g₁ d.1 * g₂ d.2) =
    ∑ b ∈ (P.divisors ×ˢ P.divisors).filter (fun b ↦ Nat.Coprime b.1 b.2),
      (∑ d₁ ∈ b.1.divisors, w₁ d₁) * (∑ d₂ ∈ b.2.divisors, w₂ d₂) * g₁ b.1 * g₂ b.2 *
        ∏ p ∈ P.primeFactors with ¬ p ∣ b.1 * b.2, (1 - g₁ p - g₂ p) := by
  have hP0 : P ≠ 0 := hP.ne_zero
  let Pairs := (P.divisors ×ˢ P.divisors).filter (fun d : ℕ × ℕ ↦ Nat.Coprime d.1 d.2)
  symm
  calc ∑ b ∈ Pairs, (∑ d₁ ∈ b.1.divisors, w₁ d₁) * (∑ d₂ ∈ b.2.divisors, w₂ d₂) *
        g₁ b.1 * g₂ b.2 * ∏ p ∈ P.primeFactors with ¬ p ∣ b.1 * b.2, (1 - g₁ p - g₂ p)
      = ∑ b ∈ Pairs, ∑ d ∈ b.1.divisors ×ˢ b.2.divisors,
          w₁ d.1 * w₂ d.2 * g₁ b.1 * g₂ b.2 *
            ∏ p ∈ P.primeFactors with ¬ p ∣ b.1 * b.2, (1 - g₁ p - g₂ p) := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.sum_mul, Finset.sum_mul,
          Finset.sum_mul]
    _ = ∑ b ∈ Pairs, ∑ d ∈ Pairs with d.1 ∣ b.1 ∧ d.2 ∣ b.2,
          w₁ d.1 * w₂ d.2 * g₁ b.1 * g₂ b.2 *
            ∏ p ∈ P.primeFactors with ¬ p ∣ b.1 * b.2, (1 - g₁ p - g₂ p) := by
        refine Finset.sum_congr rfl fun b hb ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
        rcases Finset.mem_filter.mp hb with ⟨hbP, hbcop⟩
        rcases Finset.mem_product.mp hbP with ⟨hb1, hb2⟩
        have hb1P := Nat.dvd_of_mem_divisors hb1
        have hb2P := Nat.dvd_of_mem_divisors hb2
        have hb10 : b.1 ≠ 0 := fun h ↦ hP0 (zero_dvd_iff.mp (h ▸ hb1P))
        have hb20 : b.2 ≠ 0 := fun h ↦ hP0 (zero_dvd_iff.mp (h ▸ hb2P))
        ext ⟨d₁, d₂⟩
        simp only [Finset.mem_product, Nat.mem_divisors, Finset.mem_filter, Pairs]
        refine ⟨fun ⟨⟨hd1, _⟩, ⟨hd2, _⟩⟩ ↦ ⟨⟨⟨⟨hd1.trans hb1P, hP0⟩, ⟨hd2.trans hb2P, hP0⟩⟩,
          (hbcop.coprime_dvd_left hd1).coprime_dvd_right hd2⟩, hd1, hd2⟩,
          fun ⟨_, hd1, hd2⟩ ↦ ⟨⟨hd1, hb10⟩, ⟨hd2, hb20⟩⟩⟩
    _ = ∑ d ∈ Pairs, ∑ b ∈ Pairs with d.1 ∣ b.1 ∧ d.2 ∣ b.2,
          w₁ d.1 * w₂ d.2 * g₁ b.1 * g₂ b.2 *
            ∏ p ∈ P.primeFactors with ¬ p ∣ b.1 * b.2, (1 - g₁ p - g₂ p) := by
        simp only [Finset.sum_filter]
        rw [Finset.sum_comm]
    _ = ∑ d ∈ Pairs, w₁ d.1 * w₂ d.2 * g₁ d.1 * g₂ d.2 := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        rcases Finset.mem_filter.mp hd with ⟨hdP, hdcop⟩
        rcases Finset.mem_product.mp hdP with ⟨hd1, hd2⟩
        have hd1P := Nat.dvd_of_mem_divisors hd1
        have hd2P := Nat.dvd_of_mem_divisors hd2
        have hd10 : d.1 ≠ 0 := fun h ↦ hP0 (zero_dvd_iff.mp (h ▸ hd1P))
        have hd20 : d.2 ≠ 0 := fun h ↦ hP0 (zero_dvd_iff.mp (h ▸ hd2P))
        have hd12P : d.1 * d.2 ∣ P := hdcop.mul_dvd_of_dvd_of_dvd hd1P hd2P
        rcases hd12P with ⟨Q, hPQ⟩
        have hQ0 : Q ≠ 0 := fun h ↦ hP0 (by simp [hPQ, h])
        have hP_sq : Nat.Coprime (d.1 * d.2) Q ∧ Squarefree (d.1 * d.2) ∧ Squarefree Q :=
          Nat.squarefree_mul_iff.mp (hPQ ▸ hP)
        have hcop1Q : Nat.Coprime d.1 Q := (Nat.coprime_mul_iff_left.mp hP_sq.1).1
        have hcop2Q : Nat.Coprime d.2 Q := (Nat.coprime_mul_iff_left.mp hP_sq.1).2
        let SQ := (Q.divisors ×ˢ Q.divisors).filter (fun c : ℕ × ℕ ↦ Nat.Coprime c.1 c.2)
        let φ : ℕ × ℕ → ℕ × ℕ := fun c ↦ (d.1 * c.1, d.2 * c.2)
        have hbij : (Pairs.filter fun b ↦ d.1 ∣ b.1 ∧ d.2 ∣ b.2) = SQ.image φ := by
          ext ⟨b₁, b₂⟩
          simp only [Finset.mem_filter, Finset.mem_product, Nat.mem_divisors, Finset.mem_image,
            Prod.exists, Pairs, SQ, φ]
          constructor
          · rintro ⟨⟨⟨⟨hb1P, _⟩, ⟨hb2P, _⟩⟩, hbcop⟩, ⟨c₁, rfl⟩, ⟨c₂, rfl⟩⟩
            have hmulP : (d.1 * d.2) * (c₁ * c₂) ∣ (d.1 * d.2) * Q := by
              rw [← hPQ, show (d.1 * d.2) * (c₁ * c₂) = (d.1 * c₁) * (d.2 * c₂) by ring]
              exact hbcop.mul_dvd_of_dvd_of_dvd hb1P hb2P
            have hc12Q : c₁ * c₂ ∣ Q :=
              (Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero (mul_ne_zero hd10 hd20))).mp hmulP
            have hccop : Nat.Coprime c₁ c₂ :=
              (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_left.mp hbcop).2).2
            exact ⟨c₁, c₂, ⟨⟨⟨(dvd_mul_right c₁ c₂).trans hc12Q, hQ0⟩,
              ⟨(dvd_mul_left c₂ c₁).trans hc12Q, hQ0⟩⟩, hccop⟩, rfl⟩
          · rintro ⟨c₁, c₂, ⟨⟨⟨hc1Q, _⟩, ⟨hc2Q, _⟩⟩, hccop⟩, heq⟩
            rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            have hb1P : d.1 * c₁ ∣ P := by
              rcases hc1Q with ⟨u₁, h1⟩; rw [hPQ, h1]; exact ⟨d.2 * u₁, by ring⟩
            have hb2P : d.2 * c₂ ∣ P := by
              rcases hc2Q with ⟨u₂, h2⟩; rw [hPQ, h2]; exact ⟨d.1 * u₂, by ring⟩
            have hbcop : Nat.Coprime (d.1 * c₁) (d.2 * c₂) :=
              (hdcop.mul_right (hcop1Q.coprime_dvd_right hc2Q)).mul_left
                ((hcop2Q.coprime_dvd_right hc1Q).symm.mul_right hccop)
            exact ⟨⟨⟨⟨hb1P, hP0⟩, ⟨hb2P, hP0⟩⟩, hbcop⟩,
              dvd_mul_right d.1 c₁, dvd_mul_right d.2 c₂⟩
        have hinj : Set.InjOn φ SQ := fun x _ y _ h ↦
          Prod.ext (mul_left_cancel₀ hd10 (Prod.mk.inj h).1)
            (mul_left_cancel₀ hd20 (Prod.mk.inj h).2)
        rw [hbij, Finset.sum_image hinj]
        have hinner : ∀ c ∈ SQ,
            w₁ d.1 * w₂ d.2 * g₁ (d.1 * c.1) * g₂ (d.2 * c.2) *
              (∏ p ∈ P.primeFactors with ¬ p ∣ (d.1 * c.1) * (d.2 * c.2), (1 - g₁ p - g₂ p)) =
            (w₁ d.1 * w₂ d.2 * g₁ d.1 * g₂ d.2) *
              (g₁ c.1 * g₂ c.2 *
                ∏ p ∈ Q.primeFactors with ¬ p ∣ c.1 * c.2, (1 - g₁ p - g₂ p)) := by
          intro c hc
          rcases Finset.mem_filter.mp hc with ⟨hcQ, _⟩
          rcases Finset.mem_product.mp hcQ with ⟨hc1Q, hc2Q⟩
          have hc1d := Nat.dvd_of_mem_divisors hc1Q
          have hc2d := Nat.dvd_of_mem_divisors hc2Q
          have hg1_mul : g₁ (d.1 * c.1) = g₁ d.1 * g₁ c.1 :=
            hg₁.2 hd1P (hPQ ▸ hc1d.trans (dvd_mul_left Q (d.1 * d.2)))
              (hcop1Q.coprime_dvd_right hc1d)
          have hg2_mul : g₂ (d.2 * c.2) = g₂ d.2 * g₂ c.2 :=
            hg₂.2 hd2P (hPQ ▸ hc2d.trans (dvd_mul_left Q (d.1 * d.2)))
              (hcop2Q.coprime_dvd_right hc2d)
          have hflt : (P.primeFactors.filter fun p ↦ ¬ p ∣ (d.1 * c.1) * (d.2 * c.2)) =
              Q.primeFactors.filter fun p ↦ ¬ p ∣ c.1 * c.2 := by
            ext p
            rw [hPQ, hP_sq.1.primeFactors_mul]
            simp only [Finset.mem_filter, Finset.mem_union]
            constructor
            · rintro ⟨hpd | hpQ, hnd⟩
              · exfalso
                apply hnd
                exact (Nat.dvd_of_mem_primeFactors hpd).trans ⟨c.1 * c.2, by ring⟩
              · refine ⟨hpQ, fun hd ↦ hnd (hd.trans ⟨d.1 * d.2, by ring⟩)⟩
            · rintro ⟨hpQ, hnd⟩
              have hp_prime := Nat.prime_of_mem_primeFactors hpQ
              have hp_ndvd_d : ¬ p ∣ d.1 * d.2 := fun hd ↦
                Nat.Prime.not_coprime_iff_dvd.mpr
                  ⟨p, hp_prime, hd, Nat.dvd_of_mem_primeFactors hpQ⟩ hP_sq.1
              refine ⟨Or.inr hpQ, fun hd ↦ hnd ?_⟩
              rw [show (d.1 * c.1) * (d.2 * c.2) = (d.1 * d.2) * (c.1 * c.2) by ring] at hd
              exact (hp_prime.dvd_mul.mp hd).resolve_left hp_ndvd_d
          rw [hg1_mul, hg2_mul, hflt]
          ring
        rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum,
          sum_coprime_divisors_mul_prod_one_sub_sub_eq_one hP_sq.2.2
            (hg₁.mono_dvd (hPQ ▸ dvd_mul_left Q (d.1 * d.2)))
            (hg₂.mono_dvd (hPQ ▸ dvd_mul_left Q (d.1 * d.2))), mul_one]

/-- Single-sieve Euler-product divisor-sum convolution identity over a commutative ring. -/
theorem sum_divisors_mul_eq_sum_divisorSum_mul_prod {R : Type*} [CommRing R] {P : ℕ}
    (hP : Squarefree P) (w : ℕ → R) {g : ℕ → R} (hg : IsMultiplicativeOnDivisors P g) :
    ∑ d ∈ P.divisors, w d * g d =
      ∑ b ∈ P.divisors, (∑ d ∈ b.divisors, w d) * g b *
        ∏ p ∈ P.primeFactors with ¬ p ∣ b, (1 - g p) := by
  let δ : ℕ → R := fun n ↦ if n = 1 then 1 else 0
  have hδ : IsMultiplicativeOnDivisors P δ := isMultiplicativeOnDivisors_ite_one P
  have h2 := sum_coprime_divisors_mul_eq_sum_divisorSum_mul_prod hP w δ hg hδ
  have hP0 : P ≠ 0 := hP.ne_zero
  let Pairs := (P.divisors ×ˢ P.divisors).filter (fun d : ℕ × ℕ ↦ Nat.Coprime d.1 d.2)
  have hsub : P.divisors.image (fun x ↦ (x, 1)) ⊆ Pairs := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨d₁, hd₁, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ?_, Nat.coprime_one_right d₁⟩
    exact ⟨hd₁, Nat.mem_divisors.mpr ⟨one_dvd P, hP0⟩⟩
  have hlhs : (∑ d ∈ Pairs, w d.1 * δ d.2 * g d.1 * δ d.2) = ∑ d₁ ∈ P.divisors, w d₁ * g d₁ := by
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image fun _ _ _ _ h ↦ (Prod.mk.inj h).1]
      exact Finset.sum_congr rfl fun d₁ _ ↦ by simp [δ]
    · intro d hdP hdnot
      have hd2 : d.2 ≠ 1 := fun h2' ↦ hdnot <| Finset.mem_image.mpr
        ⟨d.1, (Finset.mem_product.mp (Finset.mem_filter.mp hdP).1).1, Prod.ext rfl h2'.symm⟩
      simp [δ, hd2]
  have hrhs : (∑ b ∈ Pairs, (∑ d₁ ∈ b.1.divisors, w d₁) * (∑ d₂ ∈ b.2.divisors, δ d₂) *
      g b.1 * δ b.2 * ∏ p ∈ P.primeFactors with ¬ p ∣ b.1 * b.2, (1 - g p - δ p)) =
      ∑ b₁ ∈ P.divisors, (∑ d₁ ∈ b₁.divisors, w d₁) * g b₁ *
        ∏ p ∈ P.primeFactors with ¬ p ∣ b₁, (1 - g p) := by
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image fun _ _ _ _ h ↦ (Prod.mk.inj h).1]
      refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
      have hprod_eq : (∏ p ∈ P.primeFactors with ¬ p ∣ b₁ * 1, (1 - g p - δ p)) =
          ∏ p ∈ P.primeFactors with ¬ p ∣ b₁, (1 - g p) := by
        rw [mul_one]
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        have hp1 : p ≠ 1 := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_one
        simp [δ, hp1]
      rw [hprod_eq]
      simp [δ]
    · intro b hbP hbnot
      have hb2 : b.2 ≠ 1 := fun h2' ↦ hbnot <| Finset.mem_image.mpr
        ⟨b.1, (Finset.mem_product.mp (Finset.mem_filter.mp hbP).1).1, Prod.ext rfl h2'.symm⟩
      simp [δ, hb2]
  rw [← hlhs, h2, hrhs]

/-- Single-sieve dual-density identity: for any squarefree modulus $P$, weight
$w : \mathbb{N} \to \mathbb{R}$, and $g : \mathbb{N} \to \mathbb{R}$ multiplicative on divisors of
$P$ with $g(p) \ne 1$ on all prime factors of $P$,
$\sum_{d \mid P} w(d)\,g(d) = \bigl(\prod_{p \mid P} (1 - g(p))\bigr) \sum_{b \mid P}
\bigl(\sum_{d \mid b} w(d)\bigr)\,h_g(b)$. -/
theorem sum_divisors_mul_eq_prod_mul_sum_sieveDualDensity {P : ℕ} (hP : Squarefree P)
    (w : ℕ → ℝ) {g : ℕ → ℝ} (hg : IsMultiplicativeOnDivisors P g)
    (hg1 : ∀ p ∈ P.primeFactors, g p ≠ 1) :
    ∑ d ∈ P.divisors, w d * g d =
      (∏ p ∈ P.primeFactors, (1 - g p)) *
        ∑ b ∈ P.divisors, (∑ d ∈ b.divisors, w d) * sieveDualDensity g b := by
  rw [sum_divisors_mul_eq_sum_divisorSum_mul_prod hP w hg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hbP : b ∣ P := Nat.dvd_of_mem_divisors hb
  have hb_sq : Squarefree b := hP.squarefree_of_dvd hbP
  have hgb : g b = ∏ p ∈ b.primeFactors, g p := hg.eq_prod_primeFactors hP hbP
  have hpart : P.primeFactors.filter (· ∣ b) = b.primeFactors := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primeFactors]
    exact ⟨fun ⟨⟨hp, _, _⟩, hpb⟩ ↦ ⟨hp, hpb, hb_sq.ne_zero⟩,
      fun ⟨hp, hpb, _⟩ ↦ ⟨⟨hp, hpb.trans hbP, hP.ne_zero⟩, hpb⟩⟩
  have hprod_split : (∏ p ∈ P.primeFactors, (1 - g p)) =
      (∏ p ∈ b.primeFactors, (1 - g p)) * ∏ p ∈ P.primeFactors with ¬ p ∣ b, (1 - g p) := by
    rw [← hpart, Finset.prod_filter_mul_prod_filter_not P.primeFactors (· ∣ b)]
  have hcancel : (∏ p ∈ b.primeFactors, (1 - g p)) * sieveDualDensity g b = g b := by
    have hgb_ne : ∀ p ∈ b.primeFactors, g p ≠ 1 := fun p hp ↦ by
      rw [← hpart] at hp
      exact hg1 p (Finset.mem_filter.mp hp).1
    rw [sieveDualDensity_of_squarefree g hb_sq hgb_ne, hgb, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hpP : p ∈ P.primeFactors := by
      rw [← hpart] at hp
      exact (Finset.mem_filter.mp hp).1
    exact mul_div_cancel₀ (g p) (sub_ne_zero.mpr (hg1 p hpP).symm)
  rw [hprod_split]
  calc (∑ d ∈ b.divisors, w d) * g b * ∏ p ∈ P.primeFactors with ¬ p ∣ b, (1 - g p)
      = (∑ d ∈ b.divisors, w d) * ((∏ p ∈ b.primeFactors, (1 - g p)) * sieveDualDensity g b) *
          ∏ p ∈ P.primeFactors with ¬ p ∣ b, (1 - g p) := by rw [hcancel]
    _ = ((∏ p ∈ b.primeFactors, (1 - g p)) * ∏ p ∈ P.primeFactors with ¬ p ∣ b, (1 - g p)) *
          ((∑ d ∈ b.divisors, w d) * sieveDualDensity g b) := by ring

/-- Independent two-sieve Euler-product dual-density identity across squarefree moduli
$P_1, P_2$. -/
theorem sum_divisors_mul_mul_eq_prod_mul_prod_mul_sum_sieveDualDensity {P₁ P₂ : ℕ}
    (hP₁ : Squarefree P₁) (hP₂ : Squarefree P₂) (w₁ w₂ : ℕ → ℝ) {g₁ g₂ : ℕ → ℝ}
    (hg₁ : IsMultiplicativeOnDivisors P₁ g₁) (hg₂ : IsMultiplicativeOnDivisors P₂ g₂)
    (hg₁_ne : ∀ p ∈ P₁.primeFactors, g₁ p ≠ 1) (hg₂_ne : ∀ p ∈ P₂.primeFactors, g₂ p ≠ 1) :
    (∑ d₁ ∈ P₁.divisors, ∑ d₂ ∈ P₂.divisors, w₁ d₁ * w₂ d₂ * g₁ d₁ * g₂ d₂) =
      (∏ p ∈ P₁.primeFactors, (1 - g₁ p)) * (∏ p ∈ P₂.primeFactors, (1 - g₂ p)) *
        ∑ b₁ ∈ P₁.divisors, ∑ b₂ ∈ P₂.divisors,
          (∑ d₁ ∈ b₁.divisors, w₁ d₁) * (∑ d₂ ∈ b₂.divisors, w₂ d₂) *
            sieveDualDensity g₁ b₁ * sieveDualDensity g₂ b₂ := by
  have hlhs : (∑ d₁ ∈ P₁.divisors, ∑ d₂ ∈ P₂.divisors, w₁ d₁ * w₂ d₂ * g₁ d₁ * g₂ d₂) =
      (∑ d₁ ∈ P₁.divisors, w₁ d₁ * g₁ d₁) * (∑ d₂ ∈ P₂.divisors, w₂ d₂ * g₂ d₂) := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hrhs : (∑ b₁ ∈ P₁.divisors, ∑ b₂ ∈ P₂.divisors,
      (∑ d₁ ∈ b₁.divisors, w₁ d₁) * (∑ d₂ ∈ b₂.divisors, w₂ d₂) *
        sieveDualDensity g₁ b₁ * sieveDualDensity g₂ b₂) =
      (∑ b₁ ∈ P₁.divisors, (∑ d₁ ∈ b₁.divisors, w₁ d₁) * sieveDualDensity g₁ b₁) *
        (∑ b₂ ∈ P₂.divisors, (∑ d₂ ∈ b₂.divisors, w₂ d₂) * sieveDualDensity g₂ b₂) := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlhs, sum_divisors_mul_eq_prod_mul_sum_sieveDualDensity hP₁ w₁ hg₁ hg₁_ne,
    sum_divisors_mul_eq_prod_mul_sum_sieveDualDensity hP₂ w₂ hg₂ hg₂_ne, hrhs]
  ring

/-- Coprime two-sieve Euler-product decoupling identity in terms of `Nat.shiftedSieveDensity` and
`Nat.sieveDualDensity`. -/
theorem sum_coprime_divisors_mul_eq_prod_mul_sum_sieveDualDensity {P : ℕ} (hP : Squarefree P)
    (w₁ w₂ : ℕ → ℝ) {g₁ g₂ : ℕ → ℝ} (hg₁ : IsMultiplicativeOnDivisors P g₁)
    (hg₂ : IsMultiplicativeOnDivisors P g₂) (hg₁_ne : ∀ p ∈ P.primeFactors, g₁ p ≠ 1)
    (hg₂_ne : ∀ p ∈ P.primeFactors, g₂ p ≠ 1)
    (hg₁₂_ne : ∀ p ∈ P.primeFactors, 1 - g₁ p - g₂ p ≠ 0) :
    (∑ d ∈ (P.divisors ×ˢ P.divisors).filter (fun d ↦ Nat.Coprime d.1 d.2),
      w₁ d.1 * w₂ d.2 * g₁ d.1 * g₂ d.2) =
    (∏ p ∈ P.primeFactors, (1 - g₁ p - g₂ p)) *
      ∑ b ∈ (P.divisors ×ˢ P.divisors).filter (fun b ↦ Nat.Coprime b.1 b.2),
        (∑ d₁ ∈ b.1.divisors, w₁ d₁) * (∑ d₂ ∈ b.2.divisors, w₂ d₂) *
          sieveDualDensity (shiftedSieveDensity g₁ g₂) b.1 *
          sieveDualDensity (shiftedSieveDensity g₂ g₁) b.2 := by
  rw [sum_coprime_divisors_mul_eq_sum_divisorSum_mul_prod hP w₁ w₂ hg₁ hg₂, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  rcases Finset.mem_filter.mp hb with ⟨hbP, hbcop⟩
  rcases Finset.mem_product.mp hbP with ⟨hb1, hb2⟩
  have hb1P := Nat.dvd_of_mem_divisors hb1
  have hb2P := Nat.dvd_of_mem_divisors hb2
  have hpart12 : P.primeFactors.filter (· ∣ b.1 * b.2) = b.1.primeFactors ∪ b.2.primeFactors := by
    rw [← hbcop.primeFactors_mul]
    have hb12P : b.1 * b.2 ∣ P := hbcop.mul_dvd_of_dvd_of_dvd hb1P hb2P
    have hb12_sq := hP.squarefree_of_dvd hb12P
    ext p
    simp only [Finset.mem_filter, Nat.mem_primeFactors]
    exact ⟨fun ⟨⟨hp, _, _⟩, hpb⟩ ↦ ⟨hp, hpb, hb12_sq.ne_zero⟩,
      fun ⟨hp, hpb, _⟩ ↦ ⟨⟨hp, hpb.trans hb12P, hP.ne_zero⟩, hpb⟩⟩
  have hprod_split : (∏ p ∈ P.primeFactors, (1 - g₁ p - g₂ p)) =
      (∏ p ∈ b.1.primeFactors, (1 - g₁ p - g₂ p)) *
        (∏ p ∈ b.2.primeFactors, (1 - g₁ p - g₂ p)) *
        ∏ p ∈ P.primeFactors with ¬ p ∣ b.1 * b.2, (1 - g₁ p - g₂ p) := by
    rw [← Finset.prod_union hbcop.disjoint_primeFactors, ← hpart12,
      Finset.prod_filter_mul_prod_filter_not P.primeFactors (· ∣ b.1 * b.2)]
  have hsub1 : b.1.primeFactors ⊆ P.primeFactors := fun p hp ↦ by
    have := hpart12.symm ▸ Finset.mem_union_left b.2.primeFactors hp
    exact (Finset.mem_filter.mp this).1
  have hsub2 : b.2.primeFactors ⊆ P.primeFactors := fun p hp ↦ by
    have := hpart12.symm ▸ Finset.mem_union_right b.1.primeFactors hp
    exact (Finset.mem_filter.mp this).1
  have hc1 : (∏ p ∈ b.1.primeFactors, (1 - g₁ p - g₂ p)) *
      sieveDualDensity (shiftedSieveDensity g₁ g₂) b.1 = g₁ b.1 := by
    rw [hg₁.eq_prod_primeFactors hP hb1P,
      (isMultiplicativeOnDivisors_sieveDualDensity _ P).eq_prod_primeFactors hP hb1P,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    rw [sieveDualDensity_shiftedSieveDensity_prime (Nat.prime_of_mem_primeFactors hp)
      (hg₂_ne p (hsub1 hp)) (hg₁₂_ne p (hsub1 hp))]
    exact mul_div_cancel₀ (g₁ p) (hg₁₂_ne p (hsub1 hp))
  have hc2 : (∏ p ∈ b.2.primeFactors, (1 - g₁ p - g₂ p)) *
      sieveDualDensity (shiftedSieveDensity g₂ g₁) b.2 = g₂ b.2 := by
    rw [hg₂.eq_prod_primeFactors hP hb2P,
      (isMultiplicativeOnDivisors_sieveDualDensity _ P).eq_prod_primeFactors hP hb2P,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hg₂₁_ne : 1 - g₂ p - g₁ p ≠ 0 := by
      rw [show 1 - g₂ p - g₁ p = 1 - g₁ p - g₂ p by ring]
      exact hg₁₂_ne p (hsub2 hp)
    rw [sieveDualDensity_shiftedSieveDensity_prime (Nat.prime_of_mem_primeFactors hp)
      (hg₁_ne p (hsub2 hp)) hg₂₁_ne, show 1 - g₂ p - g₁ p = 1 - g₁ p - g₂ p by ring]
    exact mul_div_cancel₀ (g₂ p) (hg₁₂_ne p (hsub2 hp))
  rw [hprod_split]
  calc (∑ d₁ ∈ b.1.divisors, w₁ d₁) * (∑ d₂ ∈ b.2.divisors, w₂ d₂) * g₁ b.1 * g₂ b.2 *
        ∏ p ∈ P.primeFactors with ¬ p ∣ b.1 * b.2, (1 - g₁ p - g₂ p)
      = (∑ d₁ ∈ b.1.divisors, w₁ d₁) * (∑ d₂ ∈ b.2.divisors, w₂ d₂) *
          ((∏ p ∈ b.1.primeFactors, (1 - g₁ p - g₂ p)) *
            sieveDualDensity (shiftedSieveDensity g₁ g₂) b.1) *
          ((∏ p ∈ b.2.primeFactors, (1 - g₁ p - g₂ p)) *
            sieveDualDensity (shiftedSieveDensity g₂ g₁) b.2) *
          ∏ p ∈ P.primeFactors with ¬ p ∣ b.1 * b.2, (1 - g₁ p - g₂ p) := by rw [hc1, hc2]
    _ = ((∏ p ∈ b.1.primeFactors, (1 - g₁ p - g₂ p)) *
          (∏ p ∈ b.2.primeFactors, (1 - g₁ p - g₂ p)) *
          ∏ p ∈ P.primeFactors with ¬ p ∣ b.1 * b.2, (1 - g₁ p - g₂ p)) *
        ((∑ d₁ ∈ b.1.divisors, w₁ d₁) * (∑ d₂ ∈ b.2.divisors, w₂ d₂) *
          sieveDualDensity (shiftedSieveDensity g₁ g₂) b.1 *
          sieveDualDensity (shiftedSieveDensity g₂ g₁) b.2) := by ring

end Nat
