module

public import PaperLib.Combinatorics.Enumerative.StirlingGenerating
public import PaperLib.NumberTheory.Padics.VolkenbornIntegral
public import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Higher-Order Bernoulli Polynomials, Formal Lagrange Inversion, and Volkenborn Moments

This module develops higher-order Bernoulli (Nörlund) numbers $B_n^{(\alpha)} \in \mathbb{Q}$,
higher-order Bernoulli polynomials $B_n^{(\alpha)}(X) \in \mathbb{Q}[X]$, and their formal
exponential generating series over Mathlib's `bernoulliPowerSeries`, together with multinomial
power expansions, formal Lagrange–Bürmann coefficient extraction along $\exp(X) - 1$, the
Nörlund–Carlitz logarithmic power identity, and multivariate $p$-adic Volkenborn power-moment
evaluations over $\mathbb{Z}_p^k$.

## References

* Dae San Kim, Taekyun Kim, *Higher-Order Daehee numbers and polynomials*, arXiv:1310.4637
  (2013) (source licensed under CC BY 3.0).
-/

public section

open Finset
open scoped Polynomial PowerSeries

/-! ### 1. Higher-order Bernoulli numbers, polynomials, and base cases -/

section HigherOrderBernoulliDefs

/-- The higher-order Bernoulli (Nörlund) number $B_n^{(\alpha)} \in \mathbb{Q}$ of order
$\alpha \in \mathbb{N}$ and index $n \in \mathbb{N}$, defined via `bernoulliPowerSeries ℚ ^ α`. -/
@[expose]
noncomputable def higherOrderBernoulli (α n : ℕ) : ℚ :=
  (n.factorial : ℚ) * PowerSeries.coeff n (bernoulliPowerSeries ℚ ^ α)

/-- Definitional formula for `higherOrderBernoulli`. -/
theorem higherOrderBernoulli_def (α n : ℕ) :
    higherOrderBernoulli α n =
      (n.factorial : ℚ) * PowerSeries.coeff n (bernoulliPowerSeries ℚ ^ α) :=
  rfl

/-- Dividing `higherOrderBernoulli α n` by $n!$ recovers the $n$-th coefficient of
`bernoulliPowerSeries ℚ ^ α`. -/
theorem higherOrderBernoulli_div_factorial (α n : ℕ) :
    higherOrderBernoulli α n / (n.factorial : ℚ) =
      PowerSeries.coeff n (bernoulliPowerSeries ℚ ^ α) := by
  rw [higherOrderBernoulli_def,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- The higher-order Bernoulli (Nörlund) polynomial $B_n^{(\alpha)}(X) \in \mathbb{Q}[X]$ of order
$\alpha \in \mathbb{N}$ and degree $n \in \mathbb{N}$. -/
@[expose]
noncomputable def Polynomial.higherOrderBernoulli (α n : ℕ) : ℚ[X] :=
  ∑ l ∈ Finset.range (n + 1),
    Polynomial.monomial (n - l) (_root_.higherOrderBernoulli α l * (n.choose l : ℚ))

/-- Definitional sum expansion of `Polynomial.higherOrderBernoulli`. -/
theorem Polynomial.higherOrderBernoulli_def (α n : ℕ) :
    Polynomial.higherOrderBernoulli α n =
      ∑ l ∈ Finset.range (n + 1),
        Polynomial.monomial (n - l) (_root_.higherOrderBernoulli α l * (n.choose l : ℚ)) :=
  rfl

/-- Reflected monomial-degree expansion
$B_n^{(\alpha)}(X) = \sum_{i=0}^n \binom{n}{i} B_{n-i}^{(\alpha)} X^i$ in $\mathbb{Q}[X]$. -/
theorem Polynomial.higherOrderBernoulli_eq_sum_monomial (α n : ℕ) :
    Polynomial.higherOrderBernoulli α n =
      ∑ i ∈ Finset.range (n + 1),
        Polynomial.monomial i (_root_.higherOrderBernoulli α (n - i) * (n.choose i : ℚ)) := by
  rw [Polynomial.higherOrderBernoulli_def, ← Finset.sum_range_reflect _ (n + 1)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Nat.add_sub_cancel, Nat.sub_sub_self hin, Nat.choose_symm hin]

/-- Coefficient of $X^i$ in `Polynomial.higherOrderBernoulli α n`. -/
theorem Polynomial.coeff_higherOrderBernoulli (α n i : ℕ) :
    (Polynomial.higherOrderBernoulli α n).coeff i =
      if i ≤ n then _root_.higherOrderBernoulli α (n - i) * (n.choose i : ℚ) else 0 := by
  rw [Polynomial.higherOrderBernoulli_eq_sum_monomial, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
  split_ifs with h
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; exact Finsupp.single_eq_of_ne hj.symm
    · intro hi; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le h)) hi
  · refine Finset.sum_eq_zero fun j hj ↦ Finsupp.single_eq_of_ne ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    omega

/-- Evaluation of `Polynomial.higherOrderBernoulli α n` at $x \in R$ in any commutative
$\mathbb{Q}$-algebra $R$. -/
theorem Polynomial.aeval_higherOrderBernoulli {R : Type*} [CommRing R] [Algebra ℚ R]
    (α n : ℕ) (x : R) :
    Polynomial.aeval x (Polynomial.higherOrderBernoulli α n) =
      ∑ l ∈ Finset.range (n + 1),
        (n.choose l : R) * algebraMap ℚ R (_root_.higherOrderBernoulli α l) * x ^ (n - l) := by
  rw [Polynomial.higherOrderBernoulli_def, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Polynomial.aeval_monomial, map_mul, map_natCast]
  ring

/-- Rational evaluation of `Polynomial.higherOrderBernoulli α n` at $x \in \mathbb{Q}$. -/
theorem Polynomial.eval_higherOrderBernoulli (α n : ℕ) (x : ℚ) :
    (Polynomial.higherOrderBernoulli α n).eval x =
      ∑ l ∈ Finset.range (n + 1),
        (n.choose l : ℚ) * _root_.higherOrderBernoulli α l * x ^ (n - l) := by
  simpa using Polynomial.aeval_higherOrderBernoulli (R := ℚ) α n x

/-- Real evaluation $B_n^{(\alpha)}(x) \in \mathbb{R}$ of the higher-order Bernoulli polynomial at
$x \in \mathbb{R}$. -/
@[expose]
noncomputable def higherOrderBernoulliFun (α n : ℕ) (x : ℝ) : ℝ :=
  Polynomial.aeval x (Polynomial.higherOrderBernoulli α n)

/-- Definitional formula for `higherOrderBernoulliFun` via `Polynomial.aeval`. -/
theorem higherOrderBernoulliFun_def (α n : ℕ) (x : ℝ) :
    higherOrderBernoulliFun α n x =
      Polynomial.aeval x (Polynomial.higherOrderBernoulli α n) := rfl

/-- Explicit binomial sum formula for `higherOrderBernoulliFun α n x` on $\mathbb{R}$. -/
theorem higherOrderBernoulliFun_eq_sum (α n : ℕ) (x : ℝ) :
    higherOrderBernoulliFun α n x =
      ∑ l ∈ Finset.range (n + 1),
        (n.choose l : ℝ) * (higherOrderBernoulli α l : ℝ) * x ^ (n - l) := by
  rw [higherOrderBernoulliFun_def, Polynomial.aeval_higherOrderBernoulli]
  exact sum_congr rfl fun l _ ↦ by simp [eq_ratCast]

/-- At order $\alpha = 0$, $B_n^{(0)} = \delta_{n,0}$. -/
@[simp, grind =]
theorem higherOrderBernoulli_zero_left (n : ℕ) :
    higherOrderBernoulli 0 n = if n = 0 then 1 else 0 := by
  rw [higherOrderBernoulli_def, pow_zero, PowerSeries.coeff_one]
  cases n <;> simp

/-- At order $\alpha = 0$, $B_n^{(0)}(X) = X^n$. -/
@[simp, grind =]
theorem Polynomial.higherOrderBernoulli_zero_left (n : ℕ) :
    Polynomial.higherOrderBernoulli 0 n = Polynomial.X ^ n := by
  rw [Polynomial.higherOrderBernoulli_def, Finset.sum_eq_single 0]
  · simp [Polynomial.monomial_one_right_eq_X_pow]
  · intro l _ hl; simp [hl]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0

/-- At order $\alpha = 1$, `higherOrderBernoulli 1 n` recovers the classical Bernoulli number
`bernoulli n`. -/
@[simp, grind =]
theorem higherOrderBernoulli_one_left (n : ℕ) :
    higherOrderBernoulli 1 n = _root_.bernoulli n := by
  rw [higherOrderBernoulli_def, pow_one, bernoulliPowerSeries, PowerSeries.coeff_mk,
    Algebra.algebraMap_self, RingHom.id_apply,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- At order $\alpha = 1$, `Polynomial.higherOrderBernoulli 1 n` recovers `Polynomial.bernoulli n`.
-/
@[simp, grind =]
theorem Polynomial.higherOrderBernoulli_one_left (n : ℕ) :
    Polynomial.higherOrderBernoulli 1 n = Polynomial.bernoulli n := by
  rw [Polynomial.higherOrderBernoulli_eq_sum_monomial, Polynomial.bernoulli_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [_root_.higherOrderBernoulli_one_left]

/-- At index $n = 0$, $B_0^{(\alpha)} = 1$ for every order $\alpha \in \mathbb{N}$. -/
@[simp, grind =]
theorem higherOrderBernoulli_zero_right (α : ℕ) : higherOrderBernoulli α 0 = 1 := by
  have h0 : PowerSeries.constantCoeff (bernoulliPowerSeries ℚ) = 1 := by
    simp [bernoulliPowerSeries]
  rw [higherOrderBernoulli_def, Nat.factorial_zero, Nat.cast_one, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff, map_pow, h0, one_pow]

/-- At degree $n = 0$, $B_0^{(\alpha)}(X) = 1$ for every order $\alpha \in \mathbb{N}$. -/
@[simp, grind =]
theorem Polynomial.higherOrderBernoulli_zero_right (α : ℕ) :
    Polynomial.higherOrderBernoulli α 0 = 1 := by
  simp [Polynomial.higherOrderBernoulli_def]

/-- At index $n = 1$, $B_1^{(\alpha)} = -\alpha / 2$ for every order $\alpha \in \mathbb{N}$. -/
@[simp, grind =]
theorem higherOrderBernoulli_one_right (α : ℕ) :
    higherOrderBernoulli α 1 = -(α : ℚ) / 2 := by
  rw [higherOrderBernoulli_def, Nat.factorial_one, Nat.cast_one, one_mul]
  have h0 : PowerSeries.constantCoeff (bernoulliPowerSeries ℚ) = 1 := by
    simp [bernoulliPowerSeries]
  have h1 : PowerSeries.coeff 1 (bernoulliPowerSeries ℚ) = -(1 : ℚ) / 2 := by
    simp [bernoulliPowerSeries, bernoulli_one]
    ring
  induction α with
  | zero => simp
  | succ α ih =>
    rw [pow_succ, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ PowerSeries.coeff i (bernoulliPowerSeries ℚ ^ α) *
          PowerSeries.coeff j (bernoulliPowerSeries ℚ)),
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
      h0, one_pow, one_mul, mul_one, ih, h1]
    push_cast
    ring

/-- At degree $n = 1$, $B_1^{(\alpha)}(X) = X - \alpha / 2$ in $\mathbb{Q}[X]$. -/
@[simp, grind =]
theorem Polynomial.higherOrderBernoulli_one_right (α : ℕ) :
    Polynomial.higherOrderBernoulli α 1 = Polynomial.X - Polynomial.C ((α : ℚ) / 2) := by
  rw [Polynomial.higherOrderBernoulli_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.sub_self, _root_.higherOrderBernoulli_zero_right,
    _root_.higherOrderBernoulli_one_right, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one,
    mul_one, ← Polynomial.C_mul_X_pow_eq_monomial, pow_one, pow_zero, map_one, one_mul, neg_div,
    map_neg, sub_eq_add_neg]

/-- Evaluation at $0 \in R$ in any commutative $\mathbb{Q}$-algebra $R$:
$B_n^{(\alpha)}(0) = B_n^{(\alpha)}$. -/
@[simp, grind =]
theorem Polynomial.aeval_higherOrderBernoulli_zero {R : Type*} [CommRing R] [Algebra ℚ R]
    (α n : ℕ) :
    Polynomial.aeval (0 : R) (Polynomial.higherOrderBernoulli α n) =
      algebraMap ℚ R (_root_.higherOrderBernoulli α n) := by
  rw [Polynomial.aeval_higherOrderBernoulli, Finset.sum_eq_single n]
  · simp
  · intro l hl hne
    have hlt : l < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)) hne
    rw [zero_pow (Nat.sub_ne_zero_of_lt hlt), mul_zero]
  · intro hn; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn

/-- Rational evaluation at $0$: $B_n^{(\alpha)}(0) = B_n^{(\alpha)}$. -/
@[simp, grind =]
theorem Polynomial.eval_zero_higherOrderBernoulli (α n : ℕ) :
    (Polynomial.higherOrderBernoulli α n).eval 0 = _root_.higherOrderBernoulli α n := by
  have h := Polynomial.aeval_higherOrderBernoulli_zero (R := ℚ) α n
  simpa only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id,
    RingHom.id_apply] using h

end HigherOrderBernoulliDefs

/-! ### 2. General EGF multinomial power expansion and Bernoulli multinomial formula -/

section MultinomialPowerExpansion

private lemma multinomial_univ_cons {k i j : ℕ} {x : Fin k → ℕ} (hx : ∑ r : Fin k, x r = j) :
    Nat.multinomial (Finset.univ : Finset (Fin (k + 1))) (Fin.cons (α := fun _ ↦ ℕ) i x) =
      (i + j).choose i * Nat.multinomial (Finset.univ : Finset (Fin k)) x := by
  let y : Fin (k + 1) → ℕ := Fin.cons i x
  change Nat.multinomial Finset.univ y = _
  have hpos : 0 < i.factorial * ∏ r : Fin k, (x r).factorial :=
    Nat.mul_pos (Nat.factorial_pos i) (Finset.prod_pos fun r _ ↦ Nat.factorial_pos (x r))
  apply Nat.eq_of_mul_eq_mul_left hpos
  have hspec1 := Nat.multinomial_spec (Finset.univ : Finset (Fin (k + 1))) y
  have hp : (∏ r : Fin (k + 1), (y r).factorial) = i.factorial * ∏ r : Fin k, (x r).factorial := by
    rw [Fin.prod_univ_succ]; rfl
  have hs : (∑ r : Fin (k + 1), y r) = i + j := by
    rw [Fin.sum_univ_succ, ← hx]; rfl
  rw [hp, hs] at hspec1
  have hspec2 := Nat.multinomial_spec (Finset.univ : Finset (Fin k)) x
  rw [hx] at hspec2
  have hch : (i + j).choose i * i.factorial * j.factorial = (i + j).factorial := by
    rw [Nat.choose_symm_add]
    exact Nat.add_choose_mul_factorial_mul_factorial i j
  calc
    (i.factorial * ∏ r : Fin k, (x r).factorial) * Nat.multinomial Finset.univ y =
        (i + j).factorial := hspec1
    _ = (i + j).choose i * i.factorial * j.factorial := hch.symm
    _ = (i + j).choose i * i.factorial *
          ((∏ r : Fin k, (x r).factorial) * Nat.multinomial Finset.univ x) := by rw [hspec2]
    _ = (i.factorial * ∏ r : Fin k, (x r).factorial) *
          ((i + j).choose i * Nat.multinomial Finset.univ x) := by ring

private lemma sum_antidiagonalTuple_succ {M : Type*} [AddCommMonoid M] (k n : ℕ)
    (F : (Fin (k + 1) → ℕ) → M) :
    ∑ l ∈ Finset.Nat.antidiagonalTuple (k + 1) n, F l =
      ∑ p ∈ Finset.antidiagonal n,
        ∑ x ∈ Finset.Nat.antidiagonalTuple k p.2, F (Fin.cons p.1 x) := by
  refine (Finset.sum_bij (fun s _ ↦ Fin.cons (α := fun _ ↦ ℕ) s.1.1 s.2) ?_ ?_ ?_
      fun _ _ ↦ rfl).symm.trans
    (Finset.sum_sigma (Finset.antidiagonal n) (fun p ↦ Finset.Nat.antidiagonalTuple k p.2)
      (fun s ↦ F (Fin.cons s.1.1 s.2)))
  · rintro ⟨⟨i, j⟩, x⟩ hs
    rw [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.Nat.mem_antidiagonalTuple] at hs
    rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_succ, Fin.cons_zero]
    dsimp only at hs ⊢
    have htail : (∑ r : Fin k, Fin.cons (α := fun _ ↦ ℕ) i x r.succ) = ∑ r : Fin k, x r := rfl
    omega
  · rintro ⟨⟨i₁, j₁⟩, x₁⟩ hs₁ ⟨⟨i₂, j₂⟩, x₂⟩ hs₂ heq
    rw [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.Nat.mem_antidiagonalTuple] at hs₁ hs₂
    obtain ⟨rfl, rfl⟩ := Fin.cons_inj.mp heq
    have hj : j₁ = j₂ := hs₁.2.symm.trans hs₂.2
    subst hj; rfl
  · intro l hl
    rw [Finset.Nat.mem_antidiagonalTuple] at hl
    refine ⟨⟨(l 0, ∑ r : Fin k, l r.succ), Fin.tail l⟩, ?_, Fin.cons_self_tail l⟩
    rw [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.Nat.mem_antidiagonalTuple]
    exact ⟨by simpa [Fin.sum_univ_succ] using hl, rfl⟩

/-- Multinomial coefficient expansion for the $k$-th power of any formal exponential generating
series $\sum_{m=0}^{\infty} \frac{a_m}{m!} X^m \in R\llbracket X \rrbracket$ over a commutative
$\mathbb{Q}$-algebra $R$. -/
theorem PowerSeries.factorial_smul_coeff_pow_mk {R : Type*} [CommRing R] [Algebra ℚ R]
    (a : ℕ → R) (k n : ℕ) :
    (n.factorial : ℚ) •
      PowerSeries.coeff n ((PowerSeries.mk fun m ↦ (m.factorial : ℚ)⁻¹ • a m) ^ k) =
      ∑ l ∈ Finset.Nat.antidiagonalTuple k n,
        (Nat.multinomial Finset.univ l : R) * ∏ i : Fin k, a (l i) := by
  let F : R⟦X⟧ := PowerSeries.mk fun m ↦ (m.factorial : ℚ)⁻¹ • a m
  change (n.factorial : ℚ) • PowerSeries.coeff n (F ^ k) = _
  induction k generalizing n with
  | zero =>
    cases n with
    | zero =>
      rw [pow_zero, PowerSeries.coeff_one]; simp
    | succ n =>
      rw [pow_zero, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n), smul_zero,
        Finset.Nat.antidiagonalTuple_zero_succ, Finset.sum_empty]
  | succ k ih =>
    rw [pow_succ', PowerSeries.coeff_mul, Finset.smul_sum, sum_antidiagonalTuple_succ]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rcases p with ⟨i, j⟩
    have hij : i + j = n := Finset.mem_antidiagonal.mp hp
    have hfac : ((i + j).factorial : ℚ) * (i.factorial : ℚ)⁻¹ =
        ((i + j).choose i : ℚ) * (j.factorial : ℚ) := by
      have hch : ((i + j).choose i : ℚ) * (i.factorial : ℚ) * (j.factorial : ℚ) =
          ((i + j).factorial : ℚ) := by
        rw [Nat.choose_symm_add]
        exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial i j
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)]
      linarith
    subst hij
    calc
      ((i + j).factorial : ℚ) • (PowerSeries.coeff i F * PowerSeries.coeff j (F ^ k))
          = (((i + j).factorial : ℚ) * (i.factorial : ℚ)⁻¹) •
              (a i * PowerSeries.coeff j (F ^ k)) := by
            rw [PowerSeries.coeff_mk, smul_mul_assoc, smul_smul]
      _ = (((i + j).choose i : ℚ) * (j.factorial : ℚ)) •
            (a i * PowerSeries.coeff j (F ^ k)) := by rw [hfac]
      _ = ((i + j).choose i : R) * a i * ((j.factorial : ℚ) • PowerSeries.coeff j (F ^ k)) := by
            rw [mul_smul, ← mul_smul_comm, Algebra.smul_def, map_natCast]; ring
      _ = ∑ x ∈ Finset.Nat.antidiagonalTuple k j,
            (Nat.multinomial Finset.univ (Fin.cons (α := fun _ ↦ ℕ) i x) : R) *
              ∏ r : Fin (k + 1), a (Fin.cons (α := fun _ ↦ ℕ) i x r) := by
            rw [ih j, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            have hxsum : ∑ r : Fin k, x r = j := Finset.Nat.mem_antidiagonalTuple.mp hx
            have hprod : (∏ r : Fin (k + 1), a (Fin.cons (α := fun _ ↦ ℕ) i x r)) =
                a i * ∏ r : Fin k, a (x r) := by
              rw [Fin.prod_univ_succ]; rfl
            rw [multinomial_univ_cons hxsum, hprod, Nat.cast_mul]; ring

/-- Multinomial expansion of higher-order Bernoulli numbers in terms of classical Bernoulli
numbers:
$B_n^{(\alpha)} = \sum_{l_1 + \cdots + l_{\alpha} = n} \binom{n}{l_1, \dots, l_{\alpha}}
\prod_{i=1}^{\alpha} B_{l_i}$. -/
theorem higherOrderBernoulli_eq_sum_multinomial (α n : ℕ) :
    higherOrderBernoulli α n =
      ∑ l ∈ Finset.Nat.antidiagonalTuple α n,
        (Nat.multinomial Finset.univ l : ℚ) * ∏ i : Fin α, _root_.bernoulli (l i) := by
  have hmk : bernoulliPowerSeries ℚ =
      PowerSeries.mk fun m ↦ (m.factorial : ℚ)⁻¹ • _root_.bernoulli m := by
    ext m
    rw [bernoulliPowerSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk, Algebra.algebraMap_self,
      RingHom.id_apply, smul_eq_mul, div_eq_inv_mul]
  rw [higherOrderBernoulli_def, hmk, ← smul_eq_mul]
  exact PowerSeries.factorial_smul_coeff_pow_mk _root_.bernoulli α n

end MultinomialPowerExpansion

/-! ### 3. Formal EGFs, order-addition convolution, Appell shift, reflection, and calculus -/

namespace PowerSeries

section GeneratingSeries

/-- Formal exponential generating series
$\mathcal{B}^{(\alpha)}(X) = \sum_{n=0}^{\infty} \frac{B_n^{(\alpha)}}{n!} X^n \in
R\llbracket X \rrbracket$ of higher-order Bernoulli numbers over a commutative
$\mathbb{Q}$-algebra $R$. -/
@[expose]
noncomputable def higherOrderBernoulli (R : Type*) [CommRing R] [Algebra ℚ R] (α : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    algebraMap ℚ R (_root_.higherOrderBernoulli α n / (n.factorial : ℚ))

/-- Definitional formula for `PowerSeries.higherOrderBernoulli`. -/
theorem higherOrderBernoulli_def {R : Type*} [CommRing R] [Algebra ℚ R] (α : ℕ) :
    higherOrderBernoulli R α =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R (_root_.higherOrderBernoulli α n / (n.factorial : ℚ)) :=
  rfl

/-- Coefficient of $X^n$ in `PowerSeries.higherOrderBernoulli R α`. -/
@[simp, grind =]
theorem coeff_higherOrderBernoulli {R : Type*} [CommRing R] [Algebra ℚ R] (α n : ℕ) :
    coeff n (higherOrderBernoulli R α) =
      algebraMap ℚ R (_root_.higherOrderBernoulli α n / (n.factorial : ℚ)) :=
  coeff_mk _ _

/-- Constant term of `PowerSeries.higherOrderBernoulli R α`. -/
@[simp, grind =]
theorem constantCoeff_higherOrderBernoulli {R : Type*} [CommRing R] [Algebra ℚ R] (α : ℕ) :
    constantCoeff (higherOrderBernoulli R α) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_higherOrderBernoulli]
  simp

/-- In $R\llbracket X \rrbracket$, `PowerSeries.higherOrderBernoulli R α` equals the $\alpha$-th
power `bernoulliPowerSeries R ^ α`. -/
theorem higherOrderBernoulli_eq_pow {R : Type*} [CommRing R] [Algebra ℚ R] (α : ℕ) :
    higherOrderBernoulli R α = bernoulliPowerSeries R ^ α := by
  have hmap : map (algebraMap ℚ R) (bernoulliPowerSeries ℚ) = bernoulliPowerSeries R := by
    ext n
    simp [bernoulliPowerSeries]
  ext n
  rw [coeff_higherOrderBernoulli, _root_.higherOrderBernoulli_div_factorial, ← coeff_map,
    map_pow, hmap]

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve
`PowerSeries.higherOrderBernoulli`. -/
@[simp, grind =]
theorem map_higherOrderBernoulli {R S : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing S] [Algebra ℚ S] (f : R →+* S) (α : ℕ) :
    map f (higherOrderBernoulli R α) = higherOrderBernoulli S α := by
  ext n
  simp [RingHom.map_rat_algebraMap]

/-- Formal exponential generating series
$\mathcal{B}^{(\alpha)}(x, X) = \sum_{n=0}^{\infty} B_n^{(\alpha)}(x) \frac{X^n}{n!} \in
R\llbracket X \rrbracket$ of higher-order Bernoulli polynomials evaluated at $x \in R$. -/
@[expose]
noncomputable def higherOrderBernoulliPoly {R : Type*} [CommRing R] [Algebra ℚ R]
    (α : ℕ) (x : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    (n.factorial : ℚ)⁻¹ • Polynomial.aeval x (Polynomial.higherOrderBernoulli α n)

/-- Coefficient of $X^n$ in `PowerSeries.higherOrderBernoulliPoly α x`. -/
@[simp, grind =]
theorem coeff_higherOrderBernoulliPoly {R : Type*} [CommRing R] [Algebra ℚ R]
    (α : ℕ) (x : R) (n : ℕ) :
    coeff n (higherOrderBernoulliPoly α x) =
      (n.factorial : ℚ)⁻¹ • Polynomial.aeval x (Polynomial.higherOrderBernoulli α n) :=
  coeff_mk _ _

/-- Definitional formula for `PowerSeries.higherOrderBernoulliPoly`. -/
theorem higherOrderBernoulliPoly_def {R : Type*} [CommRing R] [Algebra ℚ R] (α : ℕ) (x : R) :
    higherOrderBernoulliPoly α x =
      PowerSeries.mk fun n ↦
        (n.factorial : ℚ)⁻¹ • Polynomial.aeval x (Polynomial.higherOrderBernoulli α n) :=
  rfl

/-- Constant term of `PowerSeries.higherOrderBernoulliPoly α x`. -/
@[simp, grind =]
theorem constantCoeff_higherOrderBernoulliPoly {R : Type*} [CommRing R] [Algebra ℚ R]
    (α : ℕ) (x : R) :
    constantCoeff (higherOrderBernoulliPoly α x) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_higherOrderBernoulliPoly]
  simp

/-- Exponential factorization
$\mathcal{B}^{(\alpha)}(x, X) = B_R(X)^{\alpha} \exp(x X)$ in $R\llbracket X \rrbracket$ over any
commutative $\mathbb{Q}$-algebra $R$. -/
theorem higherOrderBernoulliPoly_eq_pow_mul_rescale_exp {R : Type*} [CommRing R] [Algebra ℚ R]
    (α : ℕ) (x : R) :
    higherOrderBernoulliPoly α x =
      bernoulliPowerSeries R ^ α * PowerSeries.rescale x (PowerSeries.exp R) := by
  rw [← higherOrderBernoulli_eq_pow]
  ext n
  rw [coeff_higherOrderBernoulliPoly, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ coeff i (higherOrderBernoulli R α) * coeff j (PowerSeries.rescale x (exp R))),
    Polynomial.aeval_higherOrderBernoulli, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  rw [coeff_higherOrderBernoulli, coeff_rescale, coeff_exp, Algebra.smul_def,
    ← map_natCast (algebraMap ℚ R) (n.choose l)]
  have hrat : (n.factorial : ℚ)⁻¹ * (n.choose l : ℚ) =
      (l.factorial : ℚ)⁻¹ * (1 / ((n - l).factorial : ℚ)) := by
    have hch : (n.choose l : ℚ) * (l.factorial : ℚ) * ((n - l).factorial : ℚ) =
        (n.factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hln
    have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hl0 : (l.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
    have hnl0 : ((n - l).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - l))
    field_simp [hn0, hl0, hnl0]
    linarith
  rw [show algebraMap ℚ R (_root_.higherOrderBernoulli α l / (l.factorial : ℚ)) =
      algebraMap ℚ R (l.factorial : ℚ)⁻¹ * algebraMap ℚ R (_root_.higherOrderBernoulli α l) by
    rw [← map_mul, inv_mul_eq_div]]
  calc
    algebraMap ℚ R (n.factorial : ℚ)⁻¹ *
        (algebraMap ℚ R (n.choose l : ℚ) * algebraMap ℚ R (_root_.higherOrderBernoulli α l) *
          x ^ (n - l))
        = algebraMap ℚ R ((n.factorial : ℚ)⁻¹ * (n.choose l : ℚ)) *
            algebraMap ℚ R (_root_.higherOrderBernoulli α l) * x ^ (n - l) := by
          rw [map_mul]; ring
    _ = algebraMap ℚ R ((l.factorial : ℚ)⁻¹ * (1 / ((n - l).factorial : ℚ))) *
          algebraMap ℚ R (_root_.higherOrderBernoulli α l) * x ^ (n - l) := by rw [hrat]
    _ = algebraMap ℚ R (l.factorial : ℚ)⁻¹ * algebraMap ℚ R (_root_.higherOrderBernoulli α l) *
          (x ^ (n - l) * algebraMap ℚ R (1 / ((n - l).factorial : ℚ))) := by
          rw [map_mul]; ring

/-- At $x = 0$, `PowerSeries.higherOrderBernoulliPoly α 0` coincides with
`PowerSeries.higherOrderBernoulli R α`. -/
@[simp, grind =]
theorem higherOrderBernoulliPoly_zero {R : Type*} [CommRing R] [Algebra ℚ R] (α : ℕ) :
    higherOrderBernoulliPoly α (0 : R) = higherOrderBernoulli R α := by
  ext n
  rw [coeff_higherOrderBernoulliPoly, coeff_higherOrderBernoulli,
    Polynomial.aeval_higherOrderBernoulli_zero, Algebra.smul_def, ← map_mul, inv_mul_eq_div]

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras intertwine
`PowerSeries.higherOrderBernoulliPoly`. -/
@[simp, grind =]
theorem map_higherOrderBernoulliPoly {R S : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing S] [Algebra ℚ S] (f : R →+* S) (α : ℕ) (x : R) :
    map f (higherOrderBernoulliPoly α x) = higherOrderBernoulliPoly α (f x) := by
  ext n
  simp only [coeff_map, coeff_higherOrderBernoulliPoly, Algebra.smul_def, map_mul,
    RingHom.map_rat_algebraMap, Polynomial.aeval_higherOrderBernoulli, map_sum, map_natCast,
    map_pow]

end GeneratingSeries

end PowerSeries

section ConvolutionShiftReflectionCalculus

/-- Order-addition binomial convolution for higher-order Bernoulli polynomials over any commutative
$\mathbb{Q}$-algebra $R$:
$B_n^{(\alpha + \beta)}(x + y) = \sum_{l=0}^n \binom{n}{l} B_l^{(\alpha)}(x)
B_{n-l}^{(\beta)}(y)$. -/
theorem Polynomial.aeval_higherOrderBernoulli_add_order {R : Type*} [CommRing R] [Algebra ℚ R]
    (α β n : ℕ) (x y : R) :
    Polynomial.aeval (x + y) (Polynomial.higherOrderBernoulli (α + β) n) =
      ∑ l ∈ Finset.range (n + 1),
        (n.choose l : R) * Polynomial.aeval x (Polynomial.higherOrderBernoulli α l) *
          Polynomial.aeval y (Polynomial.higherOrderBernoulli β (n - l)) := by
  have hseries : PowerSeries.higherOrderBernoulliPoly (α + β) (x + y) =
      PowerSeries.higherOrderBernoulliPoly α x * PowerSeries.higherOrderBernoulliPoly β y := by
    rw [PowerSeries.higherOrderBernoulliPoly_eq_pow_mul_rescale_exp,
      PowerSeries.higherOrderBernoulliPoly_eq_pow_mul_rescale_exp,
      PowerSeries.higherOrderBernoulliPoly_eq_pow_mul_rescale_exp,
      pow_add, ← PowerSeries.exp_mul_exp_eq_exp_add x y]
    ring
  have hc := congrArg (fun F ↦ (n.factorial : ℚ) • PowerSeries.coeff n F) hseries
  rw [PowerSeries.coeff_higherOrderBernoulliPoly,
    smul_inv_smul₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)),
    PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i (PowerSeries.higherOrderBernoulliPoly α x) *
        PowerSeries.coeff j (PowerSeries.higherOrderBernoulliPoly β y)),
    Finset.smul_sum] at hc
  rw [hc]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  rw [PowerSeries.coeff_higherOrderBernoulliPoly, PowerSeries.coeff_higherOrderBernoulliPoly,
    smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul]
  have hrat : (n.factorial : ℚ) * (l.factorial : ℚ)⁻¹ * ((n - l).factorial : ℚ)⁻¹ =
      (n.choose l : ℚ) := by
    have hch : (n.choose l : ℚ) * (l.factorial : ℚ) * ((n - l).factorial : ℚ) =
        (n.factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hln
    have hl0 : (l.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
    have hnl0 : ((n - l).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - l))
    field_simp [hl0, hnl0]
    linarith
  rw [hrat, Algebra.smul_def, map_natCast]
  ring

/-- Order-addition binomial convolution for higher-order Bernoulli numbers:
$B_n^{(\alpha + \beta)} = \sum_{l=0}^n \binom{n}{l} B_l^{(\alpha)} B_{n-l}^{(\beta)}$. -/
theorem higherOrderBernoulli_add_order (α β n : ℕ) :
    higherOrderBernoulli (α + β) n =
      ∑ l ∈ Finset.range (n + 1),
        (n.choose l : ℚ) * higherOrderBernoulli α l * higherOrderBernoulli β (n - l) := by
  simpa using Polynomial.aeval_higherOrderBernoulli_add_order (R := ℚ) α β n 0 0

/-- Appell binomial shift identity for higher-order Bernoulli polynomials over any commutative
$\mathbb{Q}$-algebra $R$:
$B_n^{(\alpha)}(x + y) = \sum_{l=0}^n \binom{n}{l} B_l^{(\alpha)}(x) y^{n-l}$. -/
theorem Polynomial.aeval_higherOrderBernoulli_add {R : Type*} [CommRing R] [Algebra ℚ R]
    (α n : ℕ) (x y : R) :
    Polynomial.aeval (x + y) (Polynomial.higherOrderBernoulli α n) =
      ∑ l ∈ Finset.range (n + 1),
        (n.choose l : R) * Polynomial.aeval x (Polynomial.higherOrderBernoulli α l) *
          y ^ (n - l) := by
  simpa using Polynomial.aeval_higherOrderBernoulli_add_order α 0 n x y

/-- Polynomial Appell translation identity in $\mathbb{Q}[X]$:
$B_n^{(\alpha)}(X + y) = \sum_{l=0}^n \binom{n}{l} y^{n-l} B_l^{(\alpha)}(X)$. -/
theorem Polynomial.higherOrderBernoulli_comp_X_add_C (α n : ℕ) (y : ℚ) :
    (Polynomial.higherOrderBernoulli α n).comp (Polynomial.X + Polynomial.C y) =
      ∑ l ∈ Finset.range (n + 1),
        Polynomial.C ((n.choose l : ℚ) * y ^ (n - l)) * Polynomial.higherOrderBernoulli α l := by
  apply Polynomial.funext
  intro q
  simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_finsetSum, Polynomial.eval_mul]
  have h := Polynomial.aeval_higherOrderBernoulli_add (R := ℚ) α n q y
  simp only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id] at h
  rw [h]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma rescale_neg_one_bernoulliPowerSeries (R : Type*) [CommRing R] [Algebra ℚ R] :
    PowerSeries.rescale (-1 : R) (bernoulliPowerSeries R) =
      bernoulliPowerSeries R * PowerSeries.exp R := by
  let G : R⟦X⟧ := bernoulliPowerSeries R
  let E : R⟦X⟧ := PowerSeries.exp R
  have h1 : G * (E - 1) = PowerSeries.X := bernoulliPowerSeries_mul_exp_sub_one R
  have hr := congrArg (PowerSeries.rescale (-1 : R)) h1
  rw [map_mul, map_sub, map_one, PowerSeries.rescale_X, map_neg, map_one, neg_one_mul] at hr
  have hEinv : PowerSeries.rescale (-1 : R) E * E = 1 := by
    have hE := PowerSeries.exp_mul_exp_eq_exp_add (-1 : R) 1
    simpa only [PowerSeries.rescale_one, RingHom.id_apply, neg_add_cancel,
      PowerSeries.rescale_zero, RingHom.comp_apply, PowerSeries.constantCoeff_exp, map_one] using hE
  have hmul : (E - 1) * PowerSeries.rescale (-1 : R) G = PowerSeries.X * E := by
    have h2 := congrArg (· * E) hr
    linear_combination -h2 + PowerSeries.rescale (-1 : R) G * hEinv
  rw [← PowerSeries.X_mul_inj]
  calc
    PowerSeries.X * PowerSeries.rescale (-1 : R) G
        = G * ((E - 1) * PowerSeries.rescale (-1 : R) G) := by rw [← h1, mul_assoc]
    _ = G * (PowerSeries.X * E) := by rw [hmul]
    _ = PowerSeries.X * (G * E) := by ring

/-- Reflection symmetry of higher-order Bernoulli polynomials over any commutative
$\mathbb{Q}$-algebra $R$: $B_n^{(\alpha)}(\alpha - x) = (-1)^n B_n^{(\alpha)}(x)$. -/
theorem Polynomial.aeval_higherOrderBernoulli_sub {R : Type*} [CommRing R] [Algebra ℚ R]
    (α n : ℕ) (x : R) :
    Polynomial.aeval ((α : R) - x) (Polynomial.higherOrderBernoulli α n) =
      (-1 : R) ^ n * Polynomial.aeval x (Polynomial.higherOrderBernoulli α n) := by
  have hE_pow : PowerSeries.exp R ^ α = PowerSeries.rescale (α : R) (PowerSeries.exp R) := by
    induction α with
    | zero =>
      rw [pow_zero, Nat.cast_zero, PowerSeries.rescale_zero, RingHom.comp_apply,
        PowerSeries.constantCoeff_exp, map_one]
    | succ α ih =>
      rw [pow_succ, ih]
      have hadd := PowerSeries.exp_mul_exp_eq_exp_add (α : R) 1
      simpa only [PowerSeries.rescale_one, RingHom.id_apply, Nat.cast_succ] using hadd
  have hseries : PowerSeries.rescale (-1 : R) (PowerSeries.higherOrderBernoulliPoly α x) =
      PowerSeries.higherOrderBernoulliPoly α ((α : R) - x) := by
    rw [PowerSeries.higherOrderBernoulliPoly_eq_pow_mul_rescale_exp,
      PowerSeries.higherOrderBernoulliPoly_eq_pow_mul_rescale_exp,
      map_mul, map_pow, rescale_neg_one_bernoulliPowerSeries, mul_pow, hE_pow,
      ← RingHom.comp_apply, ← PowerSeries.rescale_mul, mul_neg_one, mul_assoc,
      PowerSeries.exp_mul_exp_eq_exp_add, ← sub_eq_add_neg]
  have hc := congrArg (fun F ↦ (n.factorial : ℚ) • PowerSeries.coeff n F) hseries
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_higherOrderBernoulliPoly,
    PowerSeries.coeff_higherOrderBernoulliPoly, mul_smul_comm,
    smul_inv_smul₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)),
    smul_inv_smul₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))] at hc
  exact hc.symm

/-- Polynomial reflection symmetry in $\mathbb{Q}[X]$:
$B_n^{(\alpha)}(\alpha - X) = (-1)^n B_n^{(\alpha)}(X)$. -/
theorem Polynomial.higherOrderBernoulli_comp_C_sub_X (α n : ℕ) :
    (Polynomial.higherOrderBernoulli α n).comp (Polynomial.C (α : ℚ) - Polynomial.X) =
      (-1) ^ n * Polynomial.higherOrderBernoulli α n := by
  apply Polynomial.funext
  intro q
  simp only [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one]
  simpa [Polynomial.aeval_def] using Polynomial.aeval_higherOrderBernoulli_sub (R := ℚ) α n q

/-- Shifted reflection identity over any commutative $\mathbb{Q}$-algebra $R$:
$B_n^{(\alpha)}(x + \alpha) = (-1)^n B_n^{(\alpha)}(-x)$. -/
theorem Polynomial.aeval_higherOrderBernoulli_add_natCast {R : Type*} [CommRing R] [Algebra ℚ R]
    (α n : ℕ) (x : R) :
    Polynomial.aeval (x + (α : R)) (Polynomial.higherOrderBernoulli α n) =
      (-1 : R) ^ n * Polynomial.aeval (-x) (Polynomial.higherOrderBernoulli α n) := by
  have h := Polynomial.aeval_higherOrderBernoulli_sub α n (-x)
  rwa [sub_neg_eq_add, add_comm (α : R) x] at h

/-- Unit-step forward difference of higher-order Bernoulli polynomials in $\mathbb{Q}[X]$:
$B_n^{(\alpha + 1)}(X + 1) - B_n^{(\alpha + 1)}(X) = n B_{n-1}^{(\alpha)}(X)$ for $n \ge 1$ (and
$0$ for $n = 0$). -/
theorem Polynomial.higherOrderBernoulli_succ_comp_X_add_one_sub (α n : ℕ) :
    (Polynomial.higherOrderBernoulli (α + 1) n).comp (Polynomial.X + 1) -
      Polynomial.higherOrderBernoulli (α + 1) n =
      if n = 0 then 0 else Polynomial.C (n : ℚ) * Polynomial.higherOrderBernoulli α (n - 1) := by
  apply Polynomial.funext
  intro q
  have hseries : PowerSeries.higherOrderBernoulliPoly (α + 1) (q + 1) -
      PowerSeries.higherOrderBernoulliPoly (α + 1) q =
      PowerSeries.X * PowerSeries.higherOrderBernoulliPoly α q := by
    rw [PowerSeries.higherOrderBernoulliPoly_eq_pow_mul_rescale_exp,
      PowerSeries.higherOrderBernoulliPoly_eq_pow_mul_rescale_exp,
      PowerSeries.higherOrderBernoulliPoly_eq_pow_mul_rescale_exp,
      ← PowerSeries.exp_mul_exp_eq_exp_add q 1, PowerSeries.rescale_one, RingHom.id_apply,
      pow_succ]
    have h1 : bernoulliPowerSeries ℚ * (PowerSeries.exp ℚ - 1) = PowerSeries.X :=
      bernoulliPowerSeries_mul_exp_sub_one ℚ
    linear_combination
      (bernoulliPowerSeries ℚ ^ α * PowerSeries.rescale q (PowerSeries.exp ℚ)) * h1
  have hc := congrArg (fun F ↦ (n.factorial : ℚ) • PowerSeries.coeff n F) hseries
  rw [map_sub, PowerSeries.coeff_higherOrderBernoulliPoly,
    PowerSeries.coeff_higherOrderBernoulliPoly, smul_sub,
    smul_inv_smul₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)),
    smul_inv_smul₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))] at hc
  simp only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id] at hc
  simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one]
  rw [hc]
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Polynomial.eval_mul,
      Polynomial.eval_C, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_higherOrderBernoulliPoly,
      Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id, smul_eq_mul,
      Nat.factorial_succ, Nat.cast_mul]
    have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp [hm0]

/-- Unit-step forward difference of higher-order Bernoulli polynomials over any commutative
$\mathbb{Q}$-algebra $R$. -/
theorem Polynomial.aeval_higherOrderBernoulli_succ_add_one_sub {R : Type*} [CommRing R]
    [Algebra ℚ R] (α n : ℕ) (x : R) :
    Polynomial.aeval (x + 1) (Polynomial.higherOrderBernoulli (α + 1) n) -
      Polynomial.aeval x (Polynomial.higherOrderBernoulli (α + 1) n) =
      if n = 0 then 0
      else (n : R) * Polynomial.aeval x (Polynomial.higherOrderBernoulli α (n - 1)) := by
  cases n with
  | zero => simp
  | succ m =>
    simpa [aeval_comp] using congrArg (Polynomial.aeval x)
      (Polynomial.higherOrderBernoulli_succ_comp_X_add_one_sub α (m + 1))

/-- Formal derivative of `Polynomial.higherOrderBernoulli`:
$\frac{\mathrm{d}}{\mathrm{d}X} B_{n+1}^{(\alpha)}(X) = (n + 1) B_n^{(\alpha)}(X)$ in
$\mathbb{Q}[X]$. -/
theorem Polynomial.derivative_higherOrderBernoulli_succ (α n : ℕ) :
    Polynomial.derivative (Polynomial.higherOrderBernoulli α (n + 1)) =
      Polynomial.C ((n + 1 : ℕ) : ℚ) * Polynomial.higherOrderBernoulli α n := by
  rw [Polynomial.higherOrderBernoulli_eq_sum_monomial,
    Polynomial.higherOrderBernoulli_eq_sum_monomial, map_sum, Finset.mul_sum,
    Finset.sum_range_succ']
  simp only [Polynomial.derivative_monomial, Nat.cast_zero, mul_zero,
    Polynomial.monomial_zero_right, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Nat.add_sub_cancel, Nat.succ_sub_succ, Polynomial.C_mul_monomial]
  congr 1
  have hch : ((n + 1).choose (i + 1) : ℚ) * ((i + 1 : ℕ) : ℚ) =
      ((n + 1 : ℕ) : ℚ) * (n.choose i : ℚ) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq n i).symm
  calc
    _root_.higherOrderBernoulli α (n - i) * ((n + 1).choose (i + 1) : ℚ) * ((i + 1 : ℕ) : ℚ)
        = _root_.higherOrderBernoulli α (n - i) *
            (((n + 1).choose (i + 1) : ℚ) * ((i + 1 : ℕ) : ℚ)) := by ring
    _ = _root_.higherOrderBernoulli α (n - i) * (((n + 1 : ℕ) : ℚ) * (n.choose i : ℚ)) := by
          rw [hch]
    _ = ((n + 1 : ℕ) : ℚ) * (_root_.higherOrderBernoulli α (n - i) * (n.choose i : ℚ)) := by ring

end ConvolutionShiftReflectionCalculus

/-! ### 4. Formal Lagrange–Bürmann inversion for `exp X - 1` and Nörlund–Carlitz identity -/

namespace PowerSeries

section LagrangeInversion

/-- Lagrange–Bürmann orthogonality identity for `bernoulliPowerSeries`: over any commutative
$\mathbb{Q}$-algebra $R$, for every integer $r \ge 1$,
$[X^r]\bigl(B_R(X)^{r + 1} \exp(X)\bigr) = 0$. -/
theorem coeff_bernoulliPowerSeries_pow_succ_mul_exp {R : Type*} [CommRing R] [Algebra ℚ R]
    {r : ℕ} (hr : 1 ≤ r) :
    coeff r (bernoulliPowerSeries R ^ (r + 1) * exp R) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  let G : R⟦X⟧ := bernoulliPowerSeries R
  let E : R⟦X⟧ := exp R
  have h1 : G * (E - 1) = X := bernoulliPowerSeries_mul_exp_sub_one R
  have hderiv := congrArg (PowerSeries.derivative (R := R)) h1
  rw [Derivation.leibniz, map_sub, derivative_exp, Derivation.map_one_eq_zero, sub_zero,
    derivative_X, smul_eq_mul, smul_eq_mul] at hderiv
  have hG : X * d⁄dX G + G ^ 2 * E = G := by
    linear_combination G * hderiv - d⁄dX G * h1
  have hpow_deriv : d⁄dX (G ^ (m + 1)) = ((m + 1 : ℕ) : R⟦X⟧) * G ^ m * d⁄dX G := by
    rw [derivative_pow, Nat.add_sub_cancel]
  have hrel : X * d⁄dX (G ^ (m + 1)) + ((m + 1 : ℕ) : R⟦X⟧) * (G ^ (m + 2) * E) =
      ((m + 1 : ℕ) : R⟦X⟧) * G ^ (m + 1) := by
    rw [hpow_deriv]
    have hmul := congrArg (((m + 1 : ℕ) : R⟦X⟧) * G ^ m * ·) hG
    have hp1 : G ^ m * G = G ^ (m + 1) := (pow_succ G m).symm
    have hp2 : G ^ m * G ^ 2 = G ^ (m + 2) := (pow_add G m 2).symm
    linear_combination hmul + ((m + 1 : ℕ) : R⟦X⟧) * E * hp2 - ((m + 1 : ℕ) : R⟦X⟧) * hp1
  have hc := congrArg (coeff (m + 1)) hrel
  rw [map_add, coeff_succ_X_mul, coeff_derivative, ← map_natCast (C (R := R)), coeff_C_mul,
    coeff_C_mul, Nat.cast_add, Nat.cast_one] at hc
  have hzero : ((m + 1 : ℕ) : R) * coeff (m + 1) (G ^ (m + 2) * E) = 0 := by
    push_cast at hc ⊢
    linear_combination hc
  have hinv : algebraMap ℚ R (((m + 1 : ℕ) : ℚ)⁻¹) * ((m + 1 : ℕ) : R) = 1 := by
    rw [← map_natCast (algebraMap ℚ R) (m + 1), ← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)), map_one]
  calc
    coeff (m + 1) (G ^ (m + 2) * E)
        = (algebraMap ℚ R (((m + 1 : ℕ) : ℚ)⁻¹) * ((m + 1 : ℕ) : R)) *
            coeff (m + 1) (G ^ (m + 2) * E) := by rw [hinv, one_mul]
    _ = algebraMap ℚ R (((m + 1 : ℕ) : ℚ)⁻¹) *
          (((m + 1 : ℕ) : R) * coeff (m + 1) (G ^ (m + 2) * E)) := by ring
    _ = 0 := by rw [hzero, mul_zero]

private lemma coeff_pow_eq_zero_of_constantCoeff_zero {R : Type*} [CommRing R] {U : R⟦X⟧}
    (hU : constantCoeff U = 0) {j k : ℕ} (hjk : j < k) :
    coeff j (U ^ k) = 0 := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    rw [pow_succ', coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hp_sum : p.1 + p.2 = j := Finset.mem_antidiagonal.mp hp
    rcases eq_or_ne p.1 0 with hp0 | hp0
    · rw [hp0, coeff_zero_eq_constantCoeff, hU, zero_mul]
    · rw [ih (by omega), mul_zero]

/-- Formal Lagrange–Bürmann coefficient inversion for $\exp(X) - 1$: over any commutative
$\mathbb{Q}$-algebra $R$, for every formal power series $F \in R\llbracket X \rrbracket$ and every
$n \in \mathbb{N}$,
$[X^n] F(X) = [X^n]\bigl(F(\exp(X) - 1)\, \exp(X)\, B_R(X)^{n + 1}\bigr)$. -/
theorem coeff_eq_coeff_subst_exp_sub_one_mul {R : Type*} [CommRing R] [Algebra ℚ R]
    (F : R⟦X⟧) (n : ℕ) :
    coeff n F =
      coeff n (subst (exp R - 1) F * exp R * bernoulliPowerSeries R ^ (n + 1)) := by
  let U : R⟦X⟧ := exp R - 1
  let H : R⟦X⟧ := exp R * bernoulliPowerSeries R ^ (n + 1)
  have hU0 : constantCoeff U = 0 := by simp [U, constantCoeff_exp]
  have hsub : ∀ j ≤ n, coeff j (subst U F) =
      ∑ k ∈ Finset.range (n + 1), coeff k F * coeff j (U ^ k) := fun j hj ↦ by
    rw [coeff_subst' HasSubst.exp_sub_one,
      finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
    · exact Finset.sum_congr rfl fun _ _ ↦ smul_eq_mul _ _
    · intro k hk
      rw [Function.mem_support, smul_eq_mul] at hk
      rw [Finset.coe_range, Set.mem_Iio]
      by_contra hkn
      exact hk (by rw [coeff_pow_eq_zero_of_constantCoeff_zero hU0 (by omega), mul_zero])
  have htrunc : coeff n (subst U F * H) =
      ∑ k ∈ Finset.range (n + 1), coeff k F * coeff n (U ^ k * H) := by
    rw [coeff_mul, Finset.sum_congr rfl fun p hp ↦ by
      have hp1 : p.1 ≤ n := by have := Finset.mem_antidiagonal.mp hp; omega
      rw [hsub p.1 hp1, Finset.sum_mul]]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coeff_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  change coeff n F = coeff n (subst U F * exp R * bernoulliPowerSeries R ^ (n + 1))
  rw [mul_assoc (subst U F), htrunc, Finset.sum_range_succ]
  have hlow : ∑ k ∈ Finset.range n, coeff k F * coeff n (U ^ k * H) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkn : k < n := Finset.mem_range.mp hk
    have hprod : U ^ k * H =
        X ^ k * (bernoulliPowerSeries R ^ (n - k + 1) * exp R) := by
      dsimp only [U, H]
      have hpow : bernoulliPowerSeries R ^ (n + 1) =
          bernoulliPowerSeries R ^ k * bernoulliPowerSeries R ^ (n - k + 1) := by
        rw [← pow_add]; congr 1; omega
      calc
        (exp R - 1) ^ k * (exp R * bernoulliPowerSeries R ^ (n + 1))
            = (bernoulliPowerSeries R * (exp R - 1)) ^ k *
                (bernoulliPowerSeries R ^ (n - k + 1) * exp R) := by
              rw [hpow, mul_pow]; ring
        _ = X ^ k * (bernoulliPowerSeries R ^ (n - k + 1) * exp R) := by
              rw [bernoulliPowerSeries_mul_exp_sub_one]
    rw [hprod, coeff_X_pow_mul', ite_eq_left hkn.le,
      coeff_bernoulliPowerSeries_pow_succ_mul_exp (by omega : 1 ≤ n - k), mul_zero]
  have htop : coeff n (U ^ n * H) = 1 := by
    have hprod : U ^ n * H = X ^ n * (bernoulliPowerSeries R * exp R) := by
      dsimp only [U, H]
      calc
        (exp R - 1) ^ n * (exp R * bernoulliPowerSeries R ^ (n + 1))
            = (bernoulliPowerSeries R * (exp R - 1)) ^ n *
                (bernoulliPowerSeries R * exp R) := by
              rw [pow_succ, mul_pow]; ring
        _ = X ^ n * (bernoulliPowerSeries R * exp R) := by
              rw [bernoulliPowerSeries_mul_exp_sub_one]
    have hc1 : constantCoeff (bernoulliPowerSeries R) = 1 := by simp [bernoulliPowerSeries]
    rw [hprod, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff,
      map_mul, hc1, constantCoeff_exp, mul_one]
  rw [hlow, zero_add, htop, mul_one]

/-- The divided logarithmic formal power series
$\frac{\log(1 + X)}{X} = \sum_{n=0}^{\infty} \frac{(-1)^n}{n + 1} X^n \in R\llbracket X \rrbracket$
over a commutative $\mathbb{Q}$-algebra $R$. -/
@[expose]
noncomputable def logOverX (R : Type*) [CommRing R] [Algebra ℚ R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ algebraMap ℚ R ((-1 : ℚ) ^ n / ((n + 1 : ℕ) : ℚ))

/-- Definitional formula for `PowerSeries.logOverX`. -/
theorem logOverX_def {R : Type*} [CommRing R] [Algebra ℚ R] :
    logOverX R = PowerSeries.mk fun n ↦ algebraMap ℚ R ((-1 : ℚ) ^ n / ((n + 1 : ℕ) : ℚ)) := rfl

/-- Coefficient of $X^n$ in `PowerSeries.logOverX R`. -/
@[simp, grind =]
theorem coeff_logOverX {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    coeff n (logOverX R) = algebraMap ℚ R ((-1 : ℚ) ^ n / ((n + 1 : ℕ) : ℚ)) :=
  coeff_mk _ _

/-- Constant term of `PowerSeries.logOverX R`. -/
@[simp, grind =]
theorem constantCoeff_logOverX {R : Type*} [CommRing R] [Algebra ℚ R] :
    constantCoeff (logOverX R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_logOverX]
  simp

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `PowerSeries.logOverX`. -/
@[simp, grind =]
theorem map_logOverX {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (f : R →+* S) :
    map f (logOverX R) = logOverX S := by
  ext n
  simp [RingHom.map_rat_algebraMap]

/-- Multiplying `PowerSeries.logOverX R` by $X$ yields `PowerSeries.log R`. -/
theorem X_mul_logOverX {R : Type*} [CommRing R] [Algebra ℚ R] :
    PowerSeries.X * logOverX R = log R := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_succ_X_mul, coeff_logOverX, coeff_log, ite_eq_right (Nat.succ_ne_zero n)]
    congr 1
    have hpow : (-1 : ℚ) ^ (n + 1 + 1) = (-1 : ℚ) ^ n := by
      rw [add_assoc, pow_add]; norm_num
    rw [hpow]

/-- Substituting $X \mapsto \exp(X) - 1$ into `PowerSeries.logOverX R` yields
`bernoulliPowerSeries R`. -/
theorem subst_logOverX_exp_sub_one (R : Type*) [CommRing R] [Algebra ℚ R] :
    subst (exp R - 1) (logOverX R) = bernoulliPowerSeries R := by
  have hsub := congrArg (subst (exp R - 1)) (X_mul_logOverX (R := R))
  rw [subst_mul HasSubst.exp_sub_one, subst_X HasSubst.exp_sub_one, subst_log_exp_sub_one R] at hsub
  rw [← X_mul_inj]
  linear_combination bernoulliPowerSeries R * hsub -
    subst (exp R - 1) (logOverX R) * bernoulliPowerSeries_mul_exp_sub_one R

/-- Nörlund–Carlitz logarithmic power identity over any commutative $\mathbb{Q}$-algebra binomial
ring $R$:
$n!\, [X^n]\Bigl(\bigl(\frac{\log(1 + X)}{X}\bigr)^k (1 + X)^x\Bigr) =
B_n^{(n + k + 1)}(x + 1)$. -/
theorem factorial_smul_coeff_logOverX_pow_mul_binomialSeries {R : Type*} [CommRing R]
    [Algebra ℚ R] [BinomialRing R] (k n : ℕ) (x : R) :
    (n.factorial : ℚ) • coeff n (logOverX R ^ k * binomialSeries R x) =
      Polynomial.aeval (x + 1) (Polynomial.higherOrderBernoulli (n + k + 1) n) := by
  rw [coeff_eq_coeff_subst_exp_sub_one_mul (logOverX R ^ k * binomialSeries R x) n]
  have hprod :
      subst (exp R - 1) (logOverX R ^ k * binomialSeries R x) * exp R *
        bernoulliPowerSeries R ^ (n + 1) =
      higherOrderBernoulliPoly (n + k + 1) (x + 1) := by
    rw [subst_mul HasSubst.exp_sub_one, subst_pow HasSubst.exp_sub_one,
      subst_logOverX_exp_sub_one R, subst_binomialSeries_exp_sub_one x,
      higherOrderBernoulliPoly_eq_pow_mul_rescale_exp, ← exp_mul_exp_eq_exp_add x 1, rescale_one,
      RingHom.id_apply]
    have hpow : bernoulliPowerSeries R ^ (n + k + 1) =
        bernoulliPowerSeries R ^ k * bernoulliPowerSeries R ^ (n + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]; ring
  rw [hprod, coeff_higherOrderBernoulliPoly,
    smul_inv_smul₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- Unshifted Nörlund–Carlitz logarithmic power identity over any commutative
$\mathbb{Q}$-algebra $R$:
$n!\, [X^n]\Bigl(\bigl(\frac{\log(1 + X)}{X}\bigr)^k\Bigr) = B_n^{(n + k + 1)}(1)$. -/
theorem factorial_smul_coeff_logOverX_pow {R : Type*} [CommRing R] [Algebra ℚ R] (k n : ℕ) :
    (n.factorial : ℚ) • coeff n (logOverX R ^ k) =
      Polynomial.aeval (1 : R) (Polynomial.higherOrderBernoulli (n + k + 1) n) := by
  have : Module ℚ≥0 R := Module.compHom R (NNRat.castHom ℚ)
  simpa using factorial_smul_coeff_logOverX_pow_mul_binomialSeries k n (0 : R)

end LagrangeInversion

end PowerSeries

/-! ### 5. Iterated Volkenborn integral moments -/

namespace PadicInt

section VolkenbornMoments

/-- Iterated Volkenborn power-moment formula over any normed field extension $K / \mathbb{Q}_p$:
$\int_{\mathbb{Z}_p^k} (x + x_1 + \cdots + x_k)^n \,\mathrm{d}x_1 \cdots \mathrm{d}x_k =
B_n^{(k)}(x)$. -/
theorem iteratedVolkenbornIntegral_add_sum_pow_eq {p : ℕ} [Fact p.Prime] {K : Type*}
    [NormedField K] [NormedAlgebra ℚ_[p] K] [Algebra ℚ K] (k : ℕ) (x : K) (n : ℕ) :
    iteratedVolkenbornIntegral k
      (fun xs : Fin k → ℤ_[p] ↦ (x + ∑ j : Fin k, algebraMap ℚ_[p] K (xs j : ℚ_[p])) ^ n) =
      Polynomial.aeval x (Polynomial.higherOrderBernoulli k n) := by
  induction k generalizing n with
  | zero =>
    rw [iteratedVolkenbornIntegral_zero, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
      Polynomial.higherOrderBernoulli_zero_left, map_pow, Polynomial.aeval_X]
  | succ k ih =>
    rw [iteratedVolkenbornIntegral_add_sum_pow_succ k x n]
    have hconv := Polynomial.aeval_higherOrderBernoulli_add_order 1 k n (0 : K) x
    rw [zero_add, add_comm 1 k] at hconv
    rw [hconv]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ih (n - i), Polynomial.aeval_higherOrderBernoulli_zero, higherOrderBernoulli_one_left]

/-- Unshifted iterated Volkenborn power-moment formula over any normed field extension
$K / \mathbb{Q}_p$:
$\int_{\mathbb{Z}_p^k} (x_1 + \cdots + x_k)^n \,\mathrm{d}x_1 \cdots \mathrm{d}x_k =
B_n^{(k)}$. -/
theorem iteratedVolkenbornIntegral_sum_pow_eq {p : ℕ} [Fact p.Prime] {K : Type*}
    [NormedField K] [NormedAlgebra ℚ_[p] K] [Algebra ℚ K] (k n : ℕ) :
    iteratedVolkenbornIntegral k
      (fun xs : Fin k → ℤ_[p] ↦ (∑ j : Fin k, algebraMap ℚ_[p] K (xs j : ℚ_[p])) ^ n) =
      algebraMap ℚ K (higherOrderBernoulli k n) := by
  have h := iteratedVolkenbornIntegral_add_sum_pow_eq (p := p) k (0 : K) n
  rw [Polynomial.aeval_higherOrderBernoulli_zero] at h
  refine (iteratedVolkenbornIntegral_congr fun xs ↦ ?_).trans h
  rw [zero_add]

end VolkenbornMoments

end PadicInt

/-! ### 6. Low-index closed forms, concrete benchmarks, and sharpness witnesses -/

section BenchmarksAndSharpness

/-- Closed-form quadratic formula for index $n = 2$ across all orders $\alpha \in \mathbb{N}$:
$B_2^{(\alpha)} = \frac{\alpha(3\alpha - 1)}{12}$. -/
theorem higherOrderBernoulli_two_right (α : ℕ) :
    higherOrderBernoulli α 2 = (α : ℚ) * (3 * (α : ℚ) - 1) / 12 := by
  induction α with
  | zero => simp
  | succ α ih =>
    rw [higherOrderBernoulli_add_order α 1 2, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.sub_zero,
      Nat.sub_self, show 2 - 1 = 1 from rfl, higherOrderBernoulli_zero_right,
      higherOrderBernoulli_one_right, ih, higherOrderBernoulli_one_left, bernoulli_two]
    push_cast
    ring

/-- Closed-form cubic formula for index $n = 3$ across all orders $\alpha \in \mathbb{N}$:
$B_3^{(\alpha)} = -\frac{\alpha^2(\alpha - 1)}{8}$. -/
theorem higherOrderBernoulli_three_right (α : ℕ) :
    higherOrderBernoulli α 3 = -(α : ℚ) ^ 2 * ((α : ℚ) - 1) / 8 := by
  induction α with
  | zero => simp
  | succ α ih =>
    rw [higherOrderBernoulli_add_order α 1 3, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self,
      show Nat.choose 3 2 = 3 by decide, Nat.sub_zero, Nat.sub_self,
      show 3 - 1 = 2 from rfl, show 3 - 2 = 1 from rfl,
      higherOrderBernoulli_zero_right, higherOrderBernoulli_one_right,
      higherOrderBernoulli_two_right, ih, higherOrderBernoulli_one_left, bernoulli_three]
    push_cast
    ring

/-- Concrete benchmark evaluation $B_2^{(2)} = 5 / 6$. -/
theorem higherOrderBernoulli_two_two : higherOrderBernoulli 2 2 = 5 / 6 := by
  rw [higherOrderBernoulli_two_right]; norm_num

/-- Concrete benchmark evaluation $B_2^{(3)} = 2$. -/
theorem higherOrderBernoulli_three_two : higherOrderBernoulli 3 2 = 2 := by
  rw [higherOrderBernoulli_two_right]; norm_num

/-- Concrete benchmark evaluation $B_2^{(4)} = 11 / 3$. -/
theorem higherOrderBernoulli_four_two : higherOrderBernoulli 4 2 = 11 / 3 := by
  rw [higherOrderBernoulli_two_right]; norm_num

/-- Concrete benchmark evaluation $B_3^{(2)} = -1 / 2$. -/
theorem higherOrderBernoulli_two_three : higherOrderBernoulli 2 3 = -1 / 2 := by
  rw [higherOrderBernoulli_three_right]; norm_num

/-- Sharpness witness for odd-index vanishing: whereas classical Bernoulli numbers satisfy
$B_{2m+1} = 0$ for all $m \ge 1$, at order $\alpha = 2$ one has $B_3^{(2)} = -1/2 \neq 0$. -/
theorem higherOrderBernoulli_two_three_ne_zero : higherOrderBernoulli 2 3 ≠ 0 := by
  rw [higherOrderBernoulli_two_three]; norm_num

end BenchmarksAndSharpness
