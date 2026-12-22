module

public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.RingTheory.Coprime.Basic

import Mathlib.NumberTheory.FLT.Four
import PaperLib.Meta.Megatheorem
import PaperLib.NumberTheory.Diophantine.QuarticDescent

/-!
# Generalized Fermat Equation of Signature $(2, 4, n)$ and Quartic Power Sums

This module records the unconditional resolution of the generalized Fermat equation
$a^2 + b^4 = c^n$ ($n \ge 4$, $\gcd(a, b) = 1$, $a, b \neq 0$) due to Bruin (1999), Ellenberg
(2004), and Bennett–Ellenberg–Ng (2010) as a canonical `PaperLib` published `megatheorem` pillar,
together with unconditional coprimality promotion, base-case classifications, hypothesis-sharpness
counterexamples under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and
complete `@[megatheorem_corollary]` classifications of quartic power-sum equations over
$\mathbb{Z}$:

1. **Coprimality, base cases, and sharpness witnesses (under standard Lean axioms)**: pairwise
   coprimality promotion from $\gcd(\gcd(a, b), c) = 1$ to $\gcd(a, b) = 1$ on $a^2 + b^4 = c^n$
   ($n \ge 1$), Fermat's exponent-$2$ classification of coprime solutions to $A^4 + B^4 = C^2$,
   Lebesgue's unit-base case $a^2 + b^4 \neq c^n$ when $b = \pm 1$ ($n \ge 2$, $a \neq 0$), and
   concrete sharpness counterexamples witnessing the necessity of every exponent, coprimality, and
   nonvanishing hypothesis.
2. **Canonical megatheorem pillar**: `PaperLib.Int.sq_add_pow_four_ne_pow` asserting
   $a^2 + b^4 \neq c^n$ for all $n \ge 4$ and nonzero coprime $a, b \in \mathbb{Z}$.
3. **Complete classifications of quartic power sums** (`@[megatheorem_corollary]`):
   classifications of coprime solutions to $a^2 + b^4 = c^n$ ($n \ge 4$), $A^4 + B^4 = 2 C^n$
   ($n \ge 2$, via $(A^4 - B^4) / 2$ and $A B$), and $A^4 + B^4 = C^n$ ($n \ge 2$, combining
   Fermat's $n = 2$ descent, Lucas's $n = 3$ classification, and signature $(2, 4, n)$ for
   $n \ge 4$).

## Main results

- Coprimality, base cases, and sharpness counterexamples (under standard Lean axioms):
  - `PaperLib.Int.isCoprime_left_right_of_sq_add_pow_four_eq_pow`,
    `PaperLib.Int.isCoprime_iff_gcd_eq_one_of_sq_add_pow_four_eq_pow`: pairwise and triple-gcd
    coprimality characterizations on $a^2 + b^4 = c^n$ ($n \ge 1$).
  - `PaperLib.Int.pow_four_add_pow_four_eq_sq_iff`: Fermat's classification of coprime solutions to
    $A^4 + B^4 = C^2$.
  - `PaperLib.Int.sq_add_pow_four_ne_pow_of_isUnit_right`: impossibility of $a^2 + b^4 = c^n$
    ($n \ge 2$) when $b$ is a unit and $a \neq 0$.
  - `PaperLib.Int.exists_sq_add_pow_four_eq_pow_one`,
    `PaperLib.Int.exists_sq_add_pow_four_eq_pow_five_not_isCoprime`,
    `PaperLib.Int.exists_zero_sq_add_pow_four_eq_pow`,
    `PaperLib.Int.exists_sq_add_zero_pow_four_eq_pow`,
    `PaperLib.Int.exists_pow_four_add_pow_four_eq_two_mul_pow_one`,
    `PaperLib.Int.exists_pow_four_add_pow_four_eq_pow_one`: hypothesis-sharpness counterexamples.
- Canonical megatheorem pillar:
  - `PaperLib.Int.sq_add_pow_four_ne_pow`: Bruin–Ellenberg–Bennett–Ng theorem on
    $a^2 + b^4 \neq c^n$ ($n \ge 4$, $\gcd(a, b) = 1$, $a, b \neq 0$).
- Complete classifications (`@[megatheorem_corollary]`):
  - `PaperLib.Int.pow_four_add_sq_ne_pow`,
    `PaperLib.Int.sq_add_pow_four_ne_pow_of_gcd_eq_one`,
    `PaperLib.Int.mul_eq_zero_of_sq_add_pow_four_eq_pow`,
    `PaperLib.Int.eq_zero_or_eq_zero_of_sq_add_pow_four_eq_pow`,
    `PaperLib.Int.sq_add_pow_four_eq_pow_iff`: classifications for $a^2 + b^4 = c^n$ ($n \ge 4$).
  - `PaperLib.Int.eq_pm_one_of_pow_four_add_pow_four_eq_two_mul_pow`,
    `PaperLib.Int.pow_four_add_pow_four_eq_two_mul_pow_iff`: classifications for
    $A^4 + B^4 = 2 C^n$ ($n \ge 2$).
  - `PaperLib.Int.eq_zero_pm_one_of_pow_four_add_pow_four_eq_pow`,
    `PaperLib.Int.pow_four_add_pow_four_eq_pow_iff`: classifications for $A^4 + B^4 = C^n$
    ($n \ge 2$).

## References

- M. A. Bennett, J. S. Ellenberg, and N. C. Ng, *The Diophantine equation $A^4 + 2^\delta B^2 =
  C^n$*, Int. J. Number Theory **6** (2010), no. 2, 311–338, Theorem 1.1,
  DOI `10.1142/S1793042110002971`.
- J. S. Ellenberg, *Galois representations attached to $\mathbb{Q}$-curves and the generalized
  Fermat equation $A^4 + B^2 = C^p$*, Amer. J. Math. **126** (2004), no. 4, 763–787,
  DOI `10.1353/ajm.2004.0029`.
- N. Bruin, *The Diophantine equations $x^2 \pm y^4 = \pm z^6$ and $x^2 + y^8 = z^3$*,
  Compositio Math. **118** (1999), no. 3, 305–321, DOI `10.1023/A:1001529706709`.
- A. Kraus, *Majorations effectives pour l'équation de Fermat généralisée*, Canad. J. Math.
  **49** (1997), no. 6, 1139–1161, DOI `10.4153/CJM-1997-056-2`.
- H. Cohen, *Number Theory, Volume II: Analytic and Modern Tools*, Graduate Texts in Mathematics
  **240**, Springer, New York, 2007, Ch. 14, DOI `10.1007/978-0-387-49894-2`
  (Vol. I: DOI `10.1007/978-0-387-49923-9`).
- J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Graduate Texts in Mathematics
  **106**, Springer, 2009, DOI `10.1007/978-0-387-09494-6`.
* Katerina Santicola, *Reverse Engineered Diophantine Equations over $\mathbb{Q}$*,
  arXiv:2208.05145 (2022) (source licensed under CC BY 4.0).

## Tags

generalized Fermat equation, Diophantine equations, quartic power sums
-/

public section

namespace PaperLib.Int

/-! ### 1. Coprimality Promotion, Base Cases, and Sharpness Counterexamples (under standard Lean
axioms) -/

/-- Characterizes integer roots of $c^n = 1$ for nonzero exponents $n \neq 0$: either $c = 1$, or
$n$ is even and $c = -1$. -/
private lemma pow_eq_one_iff_of_ne_zero {n : ℕ} (hn : n ≠ 0) {c : ℤ} :
    c ^ n = 1 ↔ c = 1 ∨ Even n ∧ c = -1 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hc_abs : |c| = 1 :=
      (pow_left_inj₀ (abs_nonneg c) zero_le_one hn).mp (by rw [← abs_pow, h, abs_one, one_pow])
    rcases abs_eq (zero_le_one' ℤ) |>.mp hc_abs with rfl | rfl
    · exact Or.inl rfl
    · rcases Nat.even_or_odd n with hn_ev | hn_odd
      · exact Or.inr ⟨hn_ev, rfl⟩
      · rw [hn_odd.neg_one_pow] at h
        omega
  · rintro (rfl | ⟨hn_ev, rfl⟩)
    · exact one_pow n
    · exact hn_ev.neg_one_pow

/-- If $a^2 + b^4 = c^n$ with $n \ge 1$ and $\gcd(a, b) = 1$, then $a$ and $b$ are each coprime
to $c$. -/
theorem isCoprime_left_right_of_sq_add_pow_four_eq_pow {n : ℕ} (hn : 1 ≤ n) {a b c : ℤ}
    (hcop : IsCoprime a b) (h : a ^ 2 + b ^ 4 = c ^ n) :
    IsCoprime a c ∧ IsCoprime b c := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨u, v, huv⟩ := hcop.pow_right (n := 4)
  obtain ⟨u', v', huv'⟩ := hcop.symm.pow_right (n := 2)
  refine ⟨⟨u - v * a, v * c ^ k, ?_⟩, ⟨u' - v' * b ^ 3, v' * c ^ k, ?_⟩⟩
  · have hck : c ^ k * c = a ^ 2 + b ^ 4 := by rw [← pow_succ, ← h]
    linear_combination huv + v * hck
  · have hck : c ^ k * c = a ^ 2 + b ^ 4 := by rw [← pow_succ, ← h]
    linear_combination huv' + v' * hck

/-- On any solution to $a^2 + b^4 = c^n$ with $n \ge 1$, pairwise coprimality $\gcd(a, b) = 1$ is
equivalent to primitive triple coprimality $\gcd(\gcd(a, b), c) = 1$. -/
theorem isCoprime_iff_gcd_eq_one_of_sq_add_pow_four_eq_pow {n : ℕ} (hn : 1 ≤ n) {a b c : ℤ}
    (h : a ^ 2 + b ^ 4 = c ^ n) :
    IsCoprime a b ↔ _root_.Int.gcd (_root_.Int.gcd a b : ℤ) c = 1 := by
  refine ⟨fun hcop ↦ ?_, fun hgcd ↦ ?_⟩
  · rw [_root_.Int.isCoprime_iff_gcd_eq_one.mp hcop]
    simp
  · rw [_root_.Int.isCoprime_iff_gcd_eq_one]
    by_contra hne1
    rcases eq_or_ne (_root_.Int.gcd a b) 0 with h0 | _
    · obtain ⟨rfl, rfl⟩ := _root_.Int.gcd_eq_zero_iff.mp h0
      have hc0 : c = 0 := (pow_eq_zero_iff (by omega : n ≠ 0)).mp (by linear_combination -h)
      subst hc0
      rw [h0] at hgcd
      norm_num at hgcd
    · set p := (_root_.Int.gcd a b).minFac
      have hp : Nat.Prime p := Nat.minFac_prime hne1
      have hp_ab : (p : ℤ) ∣ (_root_.Int.gcd a b : ℤ) :=
        _root_.Int.natCast_dvd_natCast.mpr (Nat.minFac_dvd (_root_.Int.gcd a b))
      have hpa : (p : ℤ) ∣ a := hp_ab.trans (_root_.Int.gcd_dvd_left a b)
      have hpb : (p : ℤ) ∣ b := hp_ab.trans (_root_.Int.gcd_dvd_right a b)
      have hpcn : (p : ℤ) ∣ c ^ n :=
        h ▸ dvd_add (_root_.dvd_pow hpa two_ne_zero) (_root_.dvd_pow hpb (by decide))
      have hpc : (p : ℤ) ∣ c := _root_.Int.Prime.dvd_pow' hp hpcn
      have hp_one : p ∣ 1 :=
        hgcd ▸ Nat.dvd_gcd (_root_.Int.natCast_dvd.mp hp_ab) (_root_.Int.natCast_dvd.mp hpc)
      exact hp.ne_one (Nat.dvd_one.mp hp_one)

/-- **Fermat's classification of coprime solutions to $A^4 + B^4 = C^2$**: for coprime integers
$A, B \in \mathbb{Z}$, $A^4 + B^4 = C^2$ holds if and only if either $A = 0$ and $B = \pm 1$, or
$B = 0$ and $A = \pm 1$, together with $C = \pm 1$. -/
theorem pow_four_add_pow_four_eq_sq_iff {A B C : ℤ} (hcop : IsCoprime A B) :
    A ^ 4 + B ^ 4 = C ^ 2 ↔
      (A = 0 ∧ (B = 1 ∨ B = -1) ∨ B = 0 ∧ (A = 1 ∨ A = -1)) ∧ (C = 1 ∨ C = -1) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases eq_or_ne A 0 with rfl | hA
    · rcases _root_.Int.isUnit_iff.mp (isCoprime_zero_left.mp hcop) with rfl | rfl <;>
        exact ⟨Or.inl ⟨rfl, by simp⟩, sq_eq_one_iff.mp (by linear_combination -h)⟩
    · rcases eq_or_ne B 0 with rfl | hB
      · rcases _root_.Int.isUnit_iff.mp (isCoprime_zero_right.mp hcop) with rfl | rfl <;>
          exact ⟨Or.inr ⟨rfl, by simp⟩, sq_eq_one_iff.mp (by linear_combination -h)⟩
      · exact absurd h (_root_.not_fermat_42 hA hB)
  · rintro ⟨⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩, rfl | rfl⟩ <;> norm_num

/-- **Unit-base specialization via Lebesgue's theorem**: for every $n \ge 2$, every unit
$b = \pm 1$ in $\mathbb{Z}$, and every nonzero integer $a \neq 0$, one has $a^2 + b^4 \neq c^n$. -/
theorem sq_add_pow_four_ne_pow_of_isUnit_right {n : ℕ} (hn : 2 ≤ n) {a b c : ℤ}
    (hb : IsUnit b) (ha : a ≠ 0) :
    a ^ 2 + b ^ 4 ≠ c ^ n := by
  intro h
  have hb4 : b ^ 4 = 1 := by
    rcases _root_.Int.isUnit_iff.mp hb with rfl | rfl <;> norm_num
  rw [hb4] at h
  exact ha ((_root_.Int.sq_add_one_eq_pow_iff hn).mp h).1

/-- Sharpness of the exponent bound $n \ge 4$ in `PaperLib.Int.sq_add_pow_four_ne_pow` at $n = 1$:
$(a, b, c) = (1, 1, 2)$ satisfies $\gcd(1, 1) = 1$, $a \neq 0$, $b \neq 0$, and
$1^2 + 1^4 = 2^1$. -/
theorem exists_sq_add_pow_four_eq_pow_one :
    ∃ a b c : ℤ, IsCoprime a b ∧ a ≠ 0 ∧ b ≠ 0 ∧ a ^ 2 + b ^ 4 = c ^ 1 :=
  ⟨1, 1, 2, isCoprime_one_left, by decide, by decide, by norm_num⟩

/-- Sharpness of `IsCoprime a b` in `PaperLib.Int.sq_add_pow_four_ne_pow` at $n = 5 \ge 4$:
$(a, b, c) = (4, 2, 2)$ satisfies $\neg \mathrm{IsCoprime}\; 4\; 2$, $a \neq 0$, $b \neq 0$, and
$4^2 + 2^4 = 2^5$. -/
theorem exists_sq_add_pow_four_eq_pow_five_not_isCoprime :
    ∃ a b c : ℤ, ¬ IsCoprime a b ∧ a ≠ 0 ∧ b ≠ 0 ∧ a ^ 2 + b ^ 4 = c ^ 5 :=
  ⟨4, 2, 2,
    fun ⟨r, s, hrs⟩ ↦ (by decide : ¬ ((2 : ℤ) ∣ 1)) ⟨2 * r + s, by linear_combination -hrs⟩,
    by decide, by decide, by norm_num⟩

/-- Sharpness of $a \neq 0$ in `PaperLib.Int.sq_add_pow_four_ne_pow`: for every $n \in \mathbb{N}$,
$(b, c) = (1, 1)$ satisfies $\gcd(0, 1) = 1$, $b \neq 0$, and $0^2 + 1^4 = 1^n$. -/
theorem exists_zero_sq_add_pow_four_eq_pow (n : ℕ) :
    ∃ b c : ℤ, IsCoprime (0 : ℤ) b ∧ b ≠ 0 ∧ (0 : ℤ) ^ 2 + b ^ 4 = c ^ n :=
  ⟨1, 1, isCoprime_one_right, by decide, by simp⟩

/-- Sharpness of $b \neq 0$ in `PaperLib.Int.sq_add_pow_four_ne_pow`: for every $n \in \mathbb{N}$,
$(a, c) = (1, 1)$ satisfies $\gcd(1, 0) = 1$, $a \neq 0$, and $1^2 + 0^4 = 1^n$. -/
theorem exists_sq_add_zero_pow_four_eq_pow (n : ℕ) :
    ∃ a c : ℤ, IsCoprime a (0 : ℤ) ∧ a ≠ 0 ∧ a ^ 2 + (0 : ℤ) ^ 4 = c ^ n :=
  ⟨1, 1, isCoprime_one_left, by decide, by simp⟩

/-- Sharpness of $n \ge 2$ in `PaperLib.Int.eq_pm_one_of_pow_four_add_pow_four_eq_two_mul_pow`
at $n = 1$: $(A, B, C) = (3, 1, 41)$ satisfies $\gcd(3, 1) = 1$, $A \neq \pm 1$, and
$3^4 + 1^4 = 2 \cdot 41^1$. -/
theorem exists_pow_four_add_pow_four_eq_two_mul_pow_one :
    ∃ A B C : ℤ, IsCoprime A B ∧ A ≠ 1 ∧ A ≠ -1 ∧ A ^ 4 + B ^ 4 = 2 * C ^ 1 :=
  ⟨3, 1, 41, isCoprime_one_right, by decide, by decide, by norm_num⟩

/-- Sharpness of $n \ge 2$ in `PaperLib.Int.eq_zero_pm_one_of_pow_four_add_pow_four_eq_pow`
at $n = 1$: $(A, B, C) = (1, 2, 17)$ satisfies $\gcd(1, 2) = 1$, $A \neq 0$, $B \neq 0$, and
$1^4 + 2^4 = 17^1$. -/
theorem exists_pow_four_add_pow_four_eq_pow_one :
    ∃ A B C : ℤ, IsCoprime A B ∧ A ≠ 0 ∧ B ≠ 0 ∧ A ^ 4 + B ^ 4 = C ^ 1 :=
  ⟨1, 2, 17, isCoprime_one_left, by decide, by decide, by norm_num⟩

-- Intended-domain joint-hypothesis non-vacuity witness for `sq_add_pow_four_ne_pow`
-- under standard Lean axioms (`n = 5`, `a = 3`, `b = 2`, `c = 2`).
example :
    ∃ (n : ℕ) (a b c : ℤ),
      4 ≤ n ∧ IsCoprime a b ∧ a ≠ 0 ∧ b ≠ 0 ∧ a ^ 2 + b ^ 4 ≠ c ^ n :=
  ⟨5, 3, 2, 2, by decide, ⟨1, -1, by norm_num⟩, by decide, by decide, by norm_num⟩

-- Sharpness of the exponent threshold `4 ≤ n` right below `n = 4` at `n = 2` (`3^2 + 2^4 = 5^2`)
-- and `n = 3` (`46^2 + 3^4 = 13^3`) under standard Lean axioms.
example : ∃ a b c : ℤ, IsCoprime a b ∧ a ≠ 0 ∧ b ≠ 0 ∧ a ^ 2 + b ^ 4 = c ^ 2 :=
  ⟨3, 2, 5, ⟨1, -1, by norm_num⟩, by decide, by decide, by norm_num⟩

example : ∃ a b c : ℤ, IsCoprime a b ∧ a ≠ 0 ∧ b ≠ 0 ∧ a ^ 2 + b ^ 4 = c ^ 3 :=
  ⟨46, 3, 13, ⟨1, -15, by norm_num⟩, by decide, by decide, by norm_num⟩

/-! ### 2. Canonical Megatheorem Pillar (Bruin; Ellenberg; Bennett–Ellenberg–Ng) -/

/-- **Generalized Fermat Equation of Signature $(2, 4, n)$**: for every natural number $n \ge 4$,
all nonzero coprime integers $a, b \in \mathbb{Z}$, and every integer $c \in \mathbb{Z}$, one has
$a^2 + b^4 \neq c^n$.

Literature references:
- M. A. Bennett, J. S. Ellenberg, and N. C. Ng, *The Diophantine equation $A^4 + 2^\delta B^2 =
  C^n$*, Int. J. Number Theory **6** (2010), no. 2, 311–338, Theorem 1.1
  (DOI `10.1142/S1793042110002971`) — complete resolution of $A^4 + B^2 = C^n$ for all $n \ge 4$;
- J. S. Ellenberg, *Galois representations attached to $\mathbb{Q}$-curves and the generalized
  Fermat equation $A^4 + B^2 = C^p$*, Amer. J. Math. **126** (2004), no. 4, 763–787
  (DOI `10.1353/ajm.2004.0029`) — prime exponents $p \ge 211$;
- N. Bruin, *The Diophantine equations $x^2 \pm y^4 = \pm z^6$ and $x^2 + y^8 = z^3$*,
  Compositio Math. **118** (1999), no. 3, 305–321 (DOI `10.1023/A:1001529706709`) — exponent
  $n = 6$. -/
megatheorem sq_add_pow_four_ne_pow {n : ℕ} (hn : 4 ≤ n) {a b c : ℤ}
    (hcop : IsCoprime a b) (ha : a ≠ 0) (hb : b ≠ 0) :
    a ^ 2 + b ^ 4 ≠ c ^ n

/-! ### 3. Complete Classifications of Quartic Power Sums (`@[megatheorem_corollary]`) -/

/-- Swapped-summand form of `PaperLib.Int.sq_add_pow_four_ne_pow`: for every $n \ge 4$ and all
nonzero coprime integers $a, b \in \mathbb{Z}$, one has $a^4 + b^2 \neq c^n$. -/
@[megatheorem_corollary]
theorem pow_four_add_sq_ne_pow {n : ℕ} (hn : 4 ≤ n) {a b c : ℤ}
    (hcop : IsCoprime a b) (ha : a ≠ 0) (hb : b ≠ 0) :
    a ^ 4 + b ^ 2 ≠ c ^ n := by
  rw [add_comm]
  exact sq_add_pow_four_ne_pow hn hcop.symm hb ha

/-- Primitive triple-gcd form of `PaperLib.Int.sq_add_pow_four_ne_pow`: for every $n \ge 4$ and
all integers $a, b, c \in \mathbb{Z}$ with $\gcd(\gcd(a, b), c) = 1$, $a \neq 0$, and $b \neq 0$,
one has $a^2 + b^4 \neq c^n$. -/
@[megatheorem_corollary]
theorem sq_add_pow_four_ne_pow_of_gcd_eq_one {n : ℕ} (hn : 4 ≤ n) {a b c : ℤ}
    (hgcd : _root_.Int.gcd (_root_.Int.gcd a b : ℤ) c = 1) (ha : a ≠ 0) (hb : b ≠ 0) :
    a ^ 2 + b ^ 4 ≠ c ^ n := fun h ↦
  sq_add_pow_four_ne_pow hn
    ((isCoprime_iff_gcd_eq_one_of_sq_add_pow_four_eq_pow (by omega) h).mpr hgcd) ha hb h

/-- Every coprime integer solution to $a^2 + b^4 = c^n$ with $n \ge 4$ satisfies $a b c = 0$. -/
@[megatheorem_corollary]
theorem mul_eq_zero_of_sq_add_pow_four_eq_pow {n : ℕ} (hn : 4 ≤ n) {a b c : ℤ}
    (hcop : IsCoprime a b) (h : a ^ 2 + b ^ 4 = c ^ n) :
    a * b * c = 0 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · rcases eq_or_ne b 0 with rfl | hb
    · simp
    · exact absurd h (sq_add_pow_four_ne_pow hn hcop ha hb)

/-- Every coprime integer solution to $a^2 + b^4 = c^n$ with $n \ge 4$ has either $a = 0$ and
$b = \pm 1$, or $b = 0$ and $a = \pm 1$. -/
@[megatheorem_corollary]
theorem eq_zero_or_eq_zero_of_sq_add_pow_four_eq_pow {n : ℕ} (hn : 4 ≤ n) {a b c : ℤ}
    (hcop : IsCoprime a b) (h : a ^ 2 + b ^ 4 = c ^ n) :
    a = 0 ∧ (b = 1 ∨ b = -1) ∨ b = 0 ∧ (a = 1 ∨ a = -1) := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact Or.inl ⟨rfl, _root_.Int.isUnit_iff.mp (isCoprime_zero_left.mp hcop)⟩
  · rcases eq_or_ne b 0 with rfl | hb
    · exact Or.inr ⟨rfl, _root_.Int.isUnit_iff.mp (isCoprime_zero_right.mp hcop)⟩
    · exact absurd h (sq_add_pow_four_ne_pow hn hcop ha hb)

/-- **Complete classification of coprime solutions to $a^2 + b^4 = c^n$ ($n \ge 4$)**: for coprime
$a, b \in \mathbb{Z}$ and $n \ge 4$, $a^2 + b^4 = c^n$ holds if and only if either $(a = 0$ and
$b = \pm 1)$ or $(b = 0$ and $a = \pm 1)$, together with $c = 1$ or ($n$ even and $c = -1$). -/
@[megatheorem_corollary]
theorem sq_add_pow_four_eq_pow_iff {n : ℕ} (hn : 4 ≤ n) {a b c : ℤ} (hcop : IsCoprime a b) :
    a ^ 2 + b ^ 4 = c ^ n ↔
      (a = 0 ∧ (b = 1 ∨ b = -1) ∨ b = 0 ∧ (a = 1 ∨ a = -1)) ∧
        (c = 1 ∨ Even n ∧ c = -1) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hab := eq_zero_or_eq_zero_of_sq_add_pow_four_eq_pow hn hcop h
    have hcn : c ^ n = 1 := by
      rcases hab with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> linear_combination -h
    exact ⟨hab, (pow_eq_one_iff_of_ne_zero (by omega)).mp hcn⟩
  · rintro ⟨⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩, hc⟩ <;>
      rw [(pow_eq_one_iff_of_ne_zero (by omega)).mpr hc] <;> norm_num

/-- Every coprime integer solution to $A^4 + B^4 = 2 C^n$ with $n \ge 2$ satisfies $A = \pm 1$ and
$B = \pm 1$. -/
@[megatheorem_corollary]
theorem eq_pm_one_of_pow_four_add_pow_four_eq_two_mul_pow {n : ℕ} (hn : 2 ≤ n) {A B C : ℤ}
    (hcop : IsCoprime A B) (h : A ^ 4 + B ^ 4 = 2 * C ^ n) :
    (A = 1 ∨ A = -1) ∧ (B = 1 ∨ B = -1) := by
  have hA_ne : A ≠ 0 := by
    rintro rfl
    rcases _root_.Int.isUnit_iff.mp (isCoprime_zero_left.mp hcop) with rfl | rfl <;> omega
  have hB_ne : B ≠ 0 := by
    rintro rfl
    rcases _root_.Int.isUnit_iff.mp (isCoprime_zero_right.mp hcop) with rfl | rfl <;> omega
  obtain ⟨V, h2V⟩ : ∃ V : ℤ, 2 * V = A ^ 4 - B ^ 4 := ⟨C ^ n - B ^ 4, by linarith⟩
  set U : ℤ := A * B
  obtain ⟨r, s, hrs⟩ := (hcop.pow_left (m := 4)).pow_right (n := 4)
  have hVA : IsCoprime V A := ⟨-2 * s, (r + s) * A ^ 3, by linear_combination hrs - s * h2V⟩
  have hVB : IsCoprime V B := ⟨2 * r, (r + s) * B ^ 3, by linear_combination hrs + r * h2V⟩
  have hVU_cop : IsCoprime V U := hVA.mul_right hVB
  have hVU_eq : V ^ 2 + U ^ 4 = C ^ (2 * n) := by
    have h4 : 4 * (V ^ 2 + U ^ 4) = 4 * C ^ (2 * n) := by
      calc 4 * (V ^ 2 + U ^ 4)
          = (2 * V) ^ 2 + 4 * A ^ 4 * B ^ 4 := by dsimp [U]; ring
        _ = (A ^ 4 + B ^ 4) ^ 2 := by rw [h2V]; ring
        _ = (2 * C ^ n) ^ 2 := by rw [h]
        _ = 4 * (C ^ n) ^ 2 := by ring
        _ = 4 * C ^ (2 * n) := by rw [pow_mul']
    linarith
  have hV0 : V = 0 := by
    by_contra hV_ne
    exact sq_add_pow_four_ne_pow (by omega : 4 ≤ 2 * n) hVU_cop hV_ne (mul_ne_zero hA_ne hB_ne)
      hVU_eq
  have hAB4 : A ^ 4 = B ^ 4 := by linarith
  have hA_unit : IsUnit A :=
    isCoprime_zero_right.mp ⟨(r + s) * A ^ 3, 0, by linear_combination hrs + s * hAB4⟩
  have hB_unit : IsUnit B :=
    isCoprime_zero_right.mp ⟨(r + s) * B ^ 3, 0, by linear_combination hrs - r * hAB4⟩
  exact ⟨_root_.Int.isUnit_iff.mp hA_unit, _root_.Int.isUnit_iff.mp hB_unit⟩

/-- **Complete classification of coprime solutions to $A^4 + B^4 = 2 C^n$ ($n \ge 2$)**: for
coprime $A, B \in \mathbb{Z}$ and $n \ge 2$, $A^4 + B^4 = 2 C^n$ holds if and only if $A = \pm 1$,
$B = \pm 1$, and either $C = 1$ or ($n$ is even and $C = -1$). -/
@[megatheorem_corollary]
theorem pow_four_add_pow_four_eq_two_mul_pow_iff {n : ℕ} (hn : 2 ≤ n) {A B C : ℤ}
    (hcop : IsCoprime A B) :
    A ^ 4 + B ^ 4 = 2 * C ^ n ↔
      (A = 1 ∨ A = -1) ∧ (B = 1 ∨ B = -1) ∧ (C = 1 ∨ Even n ∧ C = -1) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨hA, hB⟩ := eq_pm_one_of_pow_four_add_pow_four_eq_two_mul_pow hn hcop h
    have hCn : C ^ n = 1 := by
      rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;> omega
    exact ⟨hA, hB, (pow_eq_one_iff_of_ne_zero (by omega)).mp hCn⟩
  · rintro ⟨rfl | rfl, rfl | rfl, hC⟩ <;>
      rw [(pow_eq_one_iff_of_ne_zero (by omega)).mpr hC] <;> norm_num

/-- Every coprime integer solution to $A^4 + B^4 = C^n$ with $n \ge 2$ satisfies either $A = 0$
and $B = \pm 1$, or $B = 0$ and $A = \pm 1$. -/
@[megatheorem_corollary]
theorem eq_zero_pm_one_of_pow_four_add_pow_four_eq_pow {n : ℕ} (hn : 2 ≤ n) {A B C : ℤ}
    (hcop : IsCoprime A B) (h : A ^ 4 + B ^ 4 = C ^ n) :
    A = 0 ∧ (B = 1 ∨ B = -1) ∨ B = 0 ∧ (A = 1 ∨ A = -1) := by
  rcases (by omega : n = 2 ∨ n = 3 ∨ 4 ≤ n) with rfl | rfl | hn4
  · exact ((pow_four_add_pow_four_eq_sq_iff hcop).mp h).1
  · rcases (_root_.Int.pow_four_add_pow_four_eq_pow_three_iff hcop).mp h with
      ⟨hA, hB, _⟩ | ⟨hB, hA, _⟩
    · exact Or.inl ⟨hA, hB⟩
    · exact Or.inr ⟨hB, hA⟩
  · have h24 : (A ^ 2) ^ 2 + B ^ 4 = C ^ n := by linear_combination h
    rcases eq_zero_or_eq_zero_of_sq_add_pow_four_eq_pow hn4 (hcop.pow_left (m := 2)) h24 with
      ⟨hA2, hB⟩ | ⟨rfl, _⟩
    · exact Or.inl ⟨sq_eq_zero_iff.mp hA2, hB⟩
    · exact Or.inr ⟨rfl, _root_.Int.isUnit_iff.mp (isCoprime_zero_right.mp hcop)⟩

/-- **Complete classification of coprime solutions to $A^4 + B^4 = C^n$ ($n \ge 2$)**: for coprime
$A, B \in \mathbb{Z}$ and $n \ge 2$, $A^4 + B^4 = C^n$ holds if and only if either $(A = 0$ and
$B = \pm 1)$ or $(B = 0$ and $A = \pm 1)$, together with $C = 1$ or ($n$ even and $C = -1$). -/
@[megatheorem_corollary]
theorem pow_four_add_pow_four_eq_pow_iff {n : ℕ} (hn : 2 ≤ n) {A B C : ℤ}
    (hcop : IsCoprime A B) :
    A ^ 4 + B ^ 4 = C ^ n ↔
      (A = 0 ∧ (B = 1 ∨ B = -1) ∨ B = 0 ∧ (A = 1 ∨ A = -1)) ∧
        (C = 1 ∨ Even n ∧ C = -1) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hAB := eq_zero_pm_one_of_pow_four_add_pow_four_eq_pow hn hcop h
    have hCn : C ^ n = 1 := by
      rcases hAB with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> linear_combination -h
    exact ⟨hAB, (pow_eq_one_iff_of_ne_zero (by omega)).mp hCn⟩
  · rintro ⟨⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩, hC⟩ <;>
      rw [(pow_eq_one_iff_of_ne_zero (by omega)).mpr hC] <;> norm_num

end PaperLib.Int
