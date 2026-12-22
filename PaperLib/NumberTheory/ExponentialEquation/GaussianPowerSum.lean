module

public import PaperLib.Data.Nat.Zeckendorf
public import PaperLib.NumberTheory.EulerBrick.PythagoreanProduct
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Gaussian Power-Sum Parametrization, Cohn's Odd Fibonacci Theorems, and Terai's Conjecture

This module develops foundational Diophantine infrastructure for exponential equations involving
sums of two squares, primitive Pythagorean triples, companion Lucas and Fibonacci sequences, and
quintic power sums. All declarations in this module are proved in Lean with standard Lean axioms.

1. **Sums of two consecutive squares and Terai's Pythagorean conjecture**:
   `Nat.IsSumOfConsecutiveSquares` ($y = a^2 + (a + 1)^2$), small positive and negative witnesses,
   positivity and parity, the signed integer Gaussian-sum characterization
   $y = c^2 + d^2 \land (|c - d| = 1 \lor |c + d| = 1)$, and the open Terai conjecture
   (`Nat.TeraiPythagoreanConjectureFor`, `Nat.TeraiPythagoreanConjecture`, *Acta Arith.* **63**(4),
   1993, 351–358) on positive primitive Pythagorean triples $(a, b, c)$ with $2 \mid a$.
2. **Mordell's Gaussian-integer power-sum parametrization**: unique-factorization descent in
   `GaussianInt` (`ℤ[i]`) parametrizing coprime solutions to $x^2 + y^2 = z^m$ ($z > 0$, $m \ge 1$,
   $2 \mid y$) as $x + i y = s_1 (u + s_2 i v)^m$ with $z = u^2 + v^2$, $\gcd(u, v) = 1$, and
   $2 \mid v$, its symmetric odd-exponent specialization $x + i y = (c + i d)^m$ for odd $z > 0$
   and odd $m$, and sharpness at $m = 0$.
3. **Negative Pell-$5$ descent, Cohn's odd-index Fibonacci theorems, and the $n = 5$ case of
   Zhu–Le–Togbé**: elementary strong-induction descent on $A^2 + 4 = 5 B^2$ ($B > 0$) to odd-index
   pairs $(L_{2j + 1}, F_{2j + 1})$, Cohn's (1964) theorems $F_n = 2 v^2 \iff (n, v) = (3, 1)$ and
   $F_n \ne 10 u^2$ for odd $n$ via $2$-adic Lucas congruences $L_{2^a} \equiv 7 \pmod{8}$ and
   Jacobi symbols, and the unconditional quintic nonexistence theorem $x^2 + p^{2m} \ne 2 y^5$ for
   prime $p$, coprime $x, y > 0$, $m > 0$, and $y$ not a sum of two consecutive squares.

## Main declarations

* `Nat.IsSumOfConsecutiveSquares`, `Nat.isSumOfConsecutiveSquares_def`,
  `Nat.isSumOfConsecutiveSquares_iff`, `Nat.isSumOfConsecutiveSquares_iff_exists_int_sq_add_sq`:
  sums of two consecutive squares $a^2 + (a + 1)^2$ and their signed integer characterization.
* `Nat.TeraiPythagoreanConjectureFor`, `Nat.TeraiPythagoreanConjecture`,
  `Nat.TeraiPythagoreanConjecture.teraiPythagoreanConjectureFor`,
  `Nat.TeraiPythagoreanConjecture.eq_of_sq_add_pow_eq_pow`: Terai's open conjecture on
  $x^2 + b^y = c^z$ for positive primitive Pythagorean triples $(a, b, c)$ with $2 \mid a$.
* `GaussianInt.exists_pow_of_sq_add_sq_eq_pow`, `Int.exists_gaussianInt_pow_of_sq_add_sq_eq_pow`,
  `GaussianInt.exists_odd_pow_of_sq_add_sq_eq_pow`,
  `Int.exists_gaussianInt_odd_pow_of_sq_add_sq_eq_pow`,
  `Int.not_exists_sq_add_sq_pow_zero_sharpness`: Mordell's Gaussian-integer power-sum
  parametrizations over `GaussianInt` and `ℂ`, and $m = 0$ sharpness.
* `Nat.lucas_odd_sq_add_four`, `Nat.exists_lucas_and_fib_odd_of_sq_add_four_eq_five_mul_sq`,
  `Nat.sq_add_four_eq_five_mul_sq_iff`: negative Pell-$5$ descent to $(L_{2j + 1}, F_{2j + 1})$.
* `Nat.fib_odd_eq_two_mul_sq_iff`, `Nat.fib_odd_ne_ten_mul_sq`: Cohn's odd-index Fibonacci
  classifications for $2 v^2$ and $10 u^2$.
* `Nat.sq_add_prime_even_pow_ne_two_mul_pow_five`: unconditional $n = 5$ case of Zhu–Le–Togbé.

## References

* Refik Keskin, Zafer Şiar, *A Note on Terai's Conjecture Concerning the Exponential Diophantine
  Equation x^{2}+b^{y}=c^{z}*, arXiv:2105.14814 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Section 1: Sums of Two Consecutive Squares and Terai's Conjecture -/

namespace Nat

/-- A natural number `y` is a sum of two consecutive squares if `y = a ^ 2 + (a + 1) ^ 2` for some
`a : ℕ`. -/
def IsSumOfConsecutiveSquares (y : ℕ) : Prop :=
  ∃ a : ℕ, y = a ^ 2 + (a + 1) ^ 2

/-- Definitional unfolding of `Nat.IsSumOfConsecutiveSquares`. -/
theorem isSumOfConsecutiveSquares_def (y : ℕ) :
    IsSumOfConsecutiveSquares y = ∃ a : ℕ, y = a ^ 2 + (a + 1) ^ 2 := rfl

/-- Characterizing equivalence for `Nat.IsSumOfConsecutiveSquares`. -/
@[simp, grind =]
theorem isSumOfConsecutiveSquares_iff {y : ℕ} :
    IsSumOfConsecutiveSquares y ↔ ∃ a : ℕ, y = a ^ 2 + (a + 1) ^ 2 := Iff.rfl

/-- `1 = 0 ^ 2 + 1 ^ 2` is a sum of two consecutive squares. -/
@[simp high]
theorem isSumOfConsecutiveSquares_one : IsSumOfConsecutiveSquares 1 := ⟨0, rfl⟩

/-- `5 = 1 ^ 2 + 2 ^ 2` is a sum of two consecutive squares. -/
@[simp high]
theorem isSumOfConsecutiveSquares_five : IsSumOfConsecutiveSquares 5 := ⟨1, rfl⟩

/-- `0` is not a sum of two consecutive squares. -/
@[simp high]
theorem not_isSumOfConsecutiveSquares_zero : ¬ IsSumOfConsecutiveSquares 0 := by
  rintro ⟨a, ha⟩; nlinarith

/-- `9` is not a sum of two consecutive squares ($1 < 5 < 9 < 13$). -/
theorem not_isSumOfConsecutiveSquares_nine : ¬ IsSumOfConsecutiveSquares 9 := by
  rintro ⟨a, ha⟩
  have hle : a ≤ 1 := by nlinarith
  interval_cases a <;> omega

/-- Every sum of two consecutive squares is strictly positive. -/
theorem IsSumOfConsecutiveSquares.pos {y : ℕ} (h : IsSumOfConsecutiveSquares y) : 0 < y := by
  rcases h with ⟨a, rfl⟩; positivity

/-- Every sum of two consecutive squares is odd ($a^2 + (a + 1)^2 = 2(a^2 + a) + 1$). -/
theorem IsSumOfConsecutiveSquares.odd {y : ℕ} (h : IsSumOfConsecutiveSquares y) : Odd y := by
  rcases h with ⟨a, rfl⟩; exact ⟨a ^ 2 + a, by ring⟩

/-- Signed integer Gaussian-sum characterization of `Nat.IsSumOfConsecutiveSquares`:
`y = a ^ 2 + (a + 1) ^ 2` for some `a : ℕ` if and only if `(y : ℤ) = c ^ 2 + d ^ 2` for some
`c d : ℤ` with `|c - d| = 1` or `|c + d| = 1`. -/
theorem isSumOfConsecutiveSquares_iff_exists_int_sq_add_sq {y : ℕ} :
    IsSumOfConsecutiveSquares y ↔
      ∃ c d : ℤ, (y : ℤ) = c ^ 2 + d ^ 2 ∧ (|c - d| = 1 ∨ |c + d| = 1) := by
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨a, a + 1, by push_cast; ring, Or.inl ?_⟩
    rw [show (a : ℤ) - ((a : ℤ) + 1) = -1 by ring]
    norm_num
  · rintro ⟨c, d, hy, hcd⟩
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at hcd
    have habs : c.natAbs = d.natAbs + 1 ∨ d.natAbs = c.natAbs + 1 := by
      rcases Int.natAbs_eq c with hc | hc <;> rcases Int.natAbs_eq d with hd | hd <;>
        rcases hcd with h | h <;> omega
    have hsum : (y : ℤ) = (c.natAbs : ℤ) ^ 2 + (d.natAbs : ℤ) ^ 2 := by
      rw [hy, ← Int.natAbs_sq c, ← Int.natAbs_sq d]
    have hnat : y = c.natAbs ^ 2 + d.natAbs ^ 2 := by exact_mod_cast hsum
    rcases habs with h1 | h1
    · exact ⟨d.natAbs, by rw [hnat, h1, add_comm]⟩
    · exact ⟨c.natAbs, by rw [hnat, h1]⟩

/-- Terai's Pythagorean uniqueness property for a triple `(a, b, c) : ℕ × ℕ × ℕ`: every positive
integer solution `(x, y, z)` to `x ^ 2 + b ^ y = c ^ z` equals `(a, 2, 2)`. -/
def TeraiPythagoreanConjectureFor (a b c : ℕ) : Prop :=
  ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z → x ^ 2 + b ^ y = c ^ z → x = a ∧ y = 2 ∧ z = 2

/-- Definitional unfolding of `Nat.TeraiPythagoreanConjectureFor`. -/
theorem teraiPythagoreanConjectureFor_def (a b c : ℕ) :
    TeraiPythagoreanConjectureFor a b c =
      (∀ x y z : ℕ, 0 < x → 0 < y → 0 < z → x ^ 2 + b ^ y = c ^ z → x = a ∧ y = 2 ∧ z = 2) := rfl

/-- Characterizing equivalence for `Nat.TeraiPythagoreanConjectureFor`. -/
@[simp, grind =]
theorem teraiPythagoreanConjectureFor_iff {a b c : ℕ} :
    TeraiPythagoreanConjectureFor a b c ↔
      ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z → x ^ 2 + b ^ y = c ^ z → x = a ∧ y = 2 ∧ z = 2 :=
  Iff.rfl

/-- **Terai's conjecture on primitive Pythagorean triples** (N. Terai, *The Diophantine equation
$x^2 + q^m = p^n$*, Acta Arith. **63**(4), 1993, 351–358): for every positive primitive Pythagorean
triple `(a, b, c)` with `2 ∣ a` (so `b` and `c` are odd), `(x, y, z) = (a, 2, 2)` is the unique
positive integer solution to `x ^ 2 + b ^ y = c ^ z`. -/
def TeraiPythagoreanConjecture : Prop :=
  ∀ a b c : ℕ, PythagoreanTriple.IsPosPrimitive (a : ℤ) (b : ℤ) (c : ℤ) → 2 ∣ a →
    TeraiPythagoreanConjectureFor a b c

/-- Definitional unfolding of `Nat.TeraiPythagoreanConjecture`. -/
theorem teraiPythagoreanConjecture_def :
    TeraiPythagoreanConjecture =
      (∀ a b c : ℕ, PythagoreanTriple.IsPosPrimitive (a : ℤ) (b : ℤ) (c : ℤ) → 2 ∣ a →
        TeraiPythagoreanConjectureFor a b c) := rfl

/-- Characterizing equivalence for `Nat.TeraiPythagoreanConjecture`. -/
theorem teraiPythagoreanConjecture_iff :
    TeraiPythagoreanConjecture ↔
      ∀ a b c : ℕ, PythagoreanTriple.IsPosPrimitive (a : ℤ) (b : ℤ) (c : ℤ) → 2 ∣ a →
        TeraiPythagoreanConjectureFor a b c := Iff.rfl

/-- Specialization of `Nat.TeraiPythagoreanConjecture` to a fixed positive primitive Pythagorean
triple `(a, b, c)` with `2 ∣ a`. -/
theorem TeraiPythagoreanConjecture.teraiPythagoreanConjectureFor
    (h : TeraiPythagoreanConjecture) {a b c : ℕ}
    (hprim : PythagoreanTriple.IsPosPrimitive (a : ℤ) (b : ℤ) (c : ℤ)) (ha : 2 ∣ a) :
    TeraiPythagoreanConjectureFor a b c :=
  h a b c hprim ha

/-- Direct eliminator for `Nat.TeraiPythagoreanConjecture` on a positive integer solution
`(x, y, z)` to `x ^ 2 + b ^ y = c ^ z`. -/
theorem TeraiPythagoreanConjecture.eq_of_sq_add_pow_eq_pow
    (h : TeraiPythagoreanConjecture) {a b c x y z : ℕ}
    (hprim : PythagoreanTriple.IsPosPrimitive (a : ℤ) (b : ℤ) (c : ℤ)) (ha : 2 ∣ a)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hsol : x ^ 2 + b ^ y = c ^ z) :
    x = a ∧ y = 2 ∧ z = 2 :=
  h a b c hprim ha x y z hx hy hz hsol

/-- For any positive primitive Pythagorean triple `(a, b, c)` in `ℕ` with `2 ∣ a`, `b` and `c` are
odd, `0 < a`, and `(a, 2, 2)` is a positive integer solution to `x ^ 2 + b ^ y = c ^ z`. -/
theorem odd_and_sq_eq_of_isPosPrimitive_even_left {a b c : ℕ}
    (hprim : PythagoreanTriple.IsPosPrimitive (a : ℤ) (b : ℤ) (c : ℤ)) (ha : 2 ∣ a) :
    0 < a ∧ Odd b ∧ Odd c ∧ a ^ 2 + b ^ 2 = c ^ 2 := by
  have hapos : 0 < a := by exact_mod_cast hprim.pos_left
  have hb2 : (b : ℤ) % 2 = 1 := by
    rcases hprim.even_odd with ⟨_, hb⟩ | ⟨ha', _⟩
    · exact hb
    · omega
  have hb_odd : Odd b := Nat.odd_iff.mpr (by omega)
  have hsq : a ^ 2 + b ^ 2 = c ^ 2 := by exact_mod_cast hprim.sq_add_sq
  have hc_odd : Odd c := by
    have hc2 : Odd (c ^ 2) := by
      rw [← hsq]
      rcases ha with ⟨k, rfl⟩
      rcases hb_odd with ⟨t, rfl⟩
      exact ⟨2 * k ^ 2 + 2 * t ^ 2 + 2 * t, by ring⟩
    by_contra hc_ev
    rw [Nat.not_odd_iff_even] at hc_ev
    rcases hc_ev with ⟨k, rfl⟩
    rcases hc2 with ⟨t, ht⟩
    have : (k + k) ^ 2 = 4 * k ^ 2 := by ring
    omega
  exact ⟨hapos, hb_odd, hc_odd, hsq⟩

/-- Concrete domain witness `(a, b, c) = (4, 3, 5)` satisfying the hypotheses of
`Nat.TeraiPythagoreanConjecture`. -/
theorem isPosPrimitive_four_three_five_even :
    PythagoreanTriple.IsPosPrimitive (4 : ℤ) 3 5 ∧ 2 ∣ (4 : ℕ) := by
  refine ⟨?_, ⟨2, rfl⟩⟩
  rw [PythagoreanTriple.isPosPrimitive_iff]
  exact ⟨by change (4 : ℤ) * 4 + 3 * 3 = 5 * 5; decide, by decide, by decide, by decide, by decide⟩

end Nat

/-! ### Section 2: Mordell's Gaussian-Integer Power-Sum Parametrization -/

namespace GaussianInt

private lemma isUnit_of_dvd_add_conj {x y : ℤ} (hcop : IsCoprime x y) (hodd : Odd (x ^ 2 + y ^ 2))
    {g : GaussianInt} (hg1 : g ∣ ⟨x, y⟩) (hg2 : g ∣ ⟨x, -y⟩) : IsUnit g := by
  rcases hcop with ⟨r, s, hrs⟩
  have hgx : g ∣ (2 * x : ℤ) := by
    have hsum : (⟨x, y⟩ : GaussianInt) + ⟨x, -y⟩ = ((2 * x : ℤ) : GaussianInt) := by
      ext
      · simp [two_mul]
      · simp
    exact hsum ▸ dvd_add hg1 hg2
  have hgy : g ∣ (2 * y : ℤ) := by
    have hdiff : (⟨0, -1⟩ : GaussianInt) * (⟨x, y⟩ - ⟨x, -y⟩) = ((2 * y : ℤ) : GaussianInt) := by
      ext
      · simp [two_mul]
      · simp
    exact hdiff ▸ dvd_mul_of_dvd_right (dvd_sub hg1 hg2) _
  have hg2_int : g ∣ (2 : GaussianInt) := by
    have hlin : ((r : GaussianInt) * ((2 * x : ℤ) : GaussianInt) +
        (s : GaussianInt) * ((2 * y : ℤ) : GaussianInt)) = (2 : GaussianInt) := by
      have hcast := congrArg (Int.cast (R := GaussianInt)) (show (2 : ℤ) * (r * x + s * y) = 2 by
        rw [hrs, mul_one])
      push_cast at hcast ⊢
      linear_combination hcast
    exact hlin ▸ dvd_add (dvd_mul_of_dvd_right hgx _) (dvd_mul_of_dvd_right hgy _)
  have hnorm_four : g.norm ∣ 4 := by
    rcases hg2_int with ⟨q, hq⟩
    have hn := congrArg Zsqrtd.norm hq
    rw [Zsqrtd.norm_mul] at hn
    exact ⟨q.norm, by simpa [Zsqrtd.norm] using hn⟩
  have hnorm_odd : Odd g.norm := by
    rcases hg1 with ⟨q, hq⟩
    have hn := congrArg Zsqrtd.norm hq
    rw [Zsqrtd.norm_mul] at hn
    have hxy : (⟨x, y⟩ : GaussianInt).norm = x ^ 2 + y ^ 2 := by simp [Zsqrtd.norm]; ring
    rw [hxy] at hn
    rcases hodd with ⟨t, ht⟩
    have hodd_prod : Odd (g.norm * q.norm) := ⟨t, by linarith⟩
    exact (Int.odd_mul.mp hodd_prod).1
  have hnonneg : 0 ≤ g.norm := GaussianInt.norm_nonneg g
  have hle4 : g.norm ≤ 4 := Int.le_of_dvd (by decide) hnorm_four
  have hg1_norm : g.norm = 1 := by
    rcases hnorm_odd with ⟨t, ht⟩
    have h13 : g.norm = 1 ∨ g.norm = 3 := by omega
    rcases h13 with h1 | h3
    · exact h1
    · rw [h3] at hnorm_four; norm_num at hnorm_four
  exact (Zsqrtd.norm_eq_one_iff' (d := -1) (by decide) g).mp hg1_norm

private lemma re_odd_im_even_pow (w : GaussianInt) (hre : Odd w.re) (him : 2 ∣ w.im) :
    ∀ k : ℕ, Odd (w ^ k).re ∧ 2 ∣ (w ^ k).im
  | 0 => ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
  | k + 1 => by
    obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := re_odd_im_even_pow w hre him k
    rcases hre with ⟨a, ha⟩
    rcases him with ⟨b, hb⟩
    rw [pow_succ]
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
    exact ⟨⟨2 * a * c + a + c - 2 * b * d, by rw [ha, hb, hc, hd]; ring⟩,
      ⟨(2 * c + 1) * b + d * (2 * a + 1), by rw [ha, hb, hc, hd]; ring⟩⟩

private lemma unit_cases (ε : GaussianInt) (hu : IsUnit ε) :
    ε = ⟨1, 0⟩ ∨ ε = ⟨-1, 0⟩ ∨ ε = ⟨0, 1⟩ ∨ ε = ⟨0, -1⟩ := by
  have hn : ε.re * ε.re + ε.im * ε.im = 1 := by
    simpa [Zsqrtd.norm] using (Zsqrtd.norm_eq_one_iff' (d := -1) (by decide) ε).mpr hu
  have hre_le : ε.re ≤ 1 ∧ -1 ≤ ε.re := ⟨by nlinarith [mul_self_nonneg ε.im],
    by nlinarith [mul_self_nonneg ε.im]⟩
  have him_le : ε.im ≤ 1 ∧ -1 ≤ ε.im := ⟨by nlinarith [mul_self_nonneg ε.re],
    by nlinarith [mul_self_nonneg ε.re]⟩
  rcases ε with ⟨r, i⟩
  change r * r + i * i = 1 at hn
  change r ≤ 1 ∧ -1 ≤ r at hre_le
  change i ≤ 1 ∧ -1 ≤ i at him_le
  have hr : r = -1 ∨ r = 0 ∨ r = 1 := by omega
  have hi : i = -1 ∨ i = 0 ∨ i = 1 := by omega
  rcases hr with rfl | rfl | rfl <;> rcases hi with rfl | rfl | rfl <;> simp_all

/-- **Mordell's Gaussian-integer power-sum parametrization** in `GaussianInt` (L. J. Mordell,
*Diophantine Equations*, Academic Press, 1969): if `x, y, z : ℤ` and `m ≥ 1` satisfy `z > 0`,
`IsCoprime x y`, `2 ∣ y`, and `x ^ 2 + y ^ 2 = z ^ m`, then `z = u ^ 2 + v ^ 2` with coprime
`u, v : ℕ`, `2 ∣ v`, and `⟨x, y⟩ = s₁ * ⟨u, s₂ * v⟩ ^ m` for signs `s₁, s₂ ∈ {1, -1}`. -/
theorem exists_pow_of_sq_add_sq_eq_pow {x y z : ℤ} {m : ℕ}
    (hz : 0 < z) (hm : 0 < m) (hcop : IsCoprime x y) (hy : 2 ∣ y)
    (heq : x ^ 2 + y ^ 2 = z ^ m) :
    ∃ u v : ℕ, ∃ s₁ s₂ : ℤ,
      z = (u : ℤ) ^ 2 + (v : ℤ) ^ 2 ∧
      Nat.Coprime u v ∧
      2 ∣ v ∧
      (s₁ = 1 ∨ s₁ = -1) ∧
      (s₂ = 1 ∨ s₂ = -1) ∧
      (⟨x, y⟩ : GaussianInt) =
        (s₁ : GaussianInt) * (⟨(u : ℤ), s₂ * (v : ℤ)⟩ : GaussianInt) ^ m := by
  have hx_odd : Odd x := by
    by_contra hx_even
    rw [Int.not_odd_iff_even] at hx_even
    rcases hx_even with ⟨k, rfl⟩; rcases hy with ⟨l, rfl⟩; rcases hcop with ⟨r, s, hrs⟩
    have : (2 : ℤ) ∣ 1 := ⟨r * k + s * l, by linear_combination -hrs⟩
    omega
  have hsum_odd : Odd (x ^ 2 + y ^ 2) := by
    rcases hx_odd with ⟨k, rfl⟩; rcases hy with ⟨l, rfl⟩
    exact ⟨2 * k ^ 2 + 2 * k + 2 * l ^ 2, by ring⟩
  have hz_odd : Odd z := by
    by_contra hz_even
    rw [Int.not_odd_iff_even] at hz_even
    rcases hz_even with ⟨k, rfl⟩
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    have h2 : (2 : ℤ) ∣ x ^ 2 + y ^ 2 := ⟨k * (2 * k) ^ m', by rw [heq, pow_succ']; ring⟩
    rcases hsum_odd with ⟨t, ht⟩; rcases h2 with ⟨q, hq⟩; omega
  have hcop_gauss : IsCoprime (⟨x, y⟩ : GaussianInt) ⟨x, -y⟩ :=
    isCoprime_of_dvd _ _
      (by
        rintro ⟨h1, _⟩
        have hx0 : x = 0 := congrArg Zsqrtd.re h1
        rcases hx_odd with ⟨k, hk⟩
        omega)
      fun g hnu _ hg1 hg2 ↦ hnu (isUnit_of_dvd_add_conj hcop hsum_odd hg1 hg2)
  have hmul : (⟨x, y⟩ : GaussianInt) * ⟨x, -y⟩ = (z : GaussianInt) ^ m := by
    rw [← Int.cast_pow, Zsqrtd.intCast_val]
    ext
    · simp; linear_combination heq
    · simp; ring
  obtain ⟨w₀, ε₀, hw₀⟩ := exists_associated_pow_of_mul_eq_pow' hcop_gauss hmul
  have hnorm_w₀ : w₀.norm = z := by
    have hn := congrArg Zsqrtd.normMonoidHom hw₀
    simp only [map_mul, map_pow, Zsqrtd.normMonoidHom] at hn
    change w₀.norm ^ m * (↑ε₀ : GaussianInt).norm = (⟨x, y⟩ : GaussianInt).norm at hn
    rw [(Zsqrtd.norm_eq_one_iff' (d := -1) (by decide) (↑ε₀ : GaussianInt)).mpr ε₀.isUnit,
      mul_one] at hn
    have hxy_norm : (⟨x, y⟩ : GaussianInt).norm = z ^ m := by
      simp only [Zsqrtd.norm]; linear_combination heq
    rw [hxy_norm] at hn
    obtain ⟨nw, hnw⟩ := Int.eq_ofNat_of_zero_le (GaussianInt.norm_nonneg w₀)
    obtain ⟨nz, hnz⟩ := Int.eq_ofNat_of_zero_le hz.le
    rw [hnw, hnz] at hn ⊢
    exact congrArg Nat.cast ((Nat.pow_left_inj hm.ne').mp (by exact_mod_cast hn))
  obtain ⟨w₁, ε₁, hw₁_eq, hnorm_w₁, hre_odd, him_even⟩ :
      ∃ (w₁ : GaussianInt) (ε₁ : GaussianIntˣ),
        w₁ ^ m * ↑ε₁ = ⟨x, y⟩ ∧ w₁.norm = z ∧ Odd w₁.re ∧ 2 ∣ w₁.im := by
    have hn : w₀.re ^ 2 + w₀.im ^ 2 = z := by simpa [Zsqrtd.norm, sq] using hnorm_w₀
    rcases Int.even_or_odd w₀.re with ⟨r, hr⟩ | hro
    · have hio : Odd w₀.im := by
        rcases Int.even_or_odd w₀.im with ⟨s, hs⟩ | h
        · exfalso
          rcases hz_odd with ⟨t, ht⟩
          have : 2 * (2 * r ^ 2 + 2 * s ^ 2) = 2 * t + 1 := by
            calc 2 * (2 * r ^ 2 + 2 * s ^ 2) = (r + r) ^ 2 + (s + s) ^ 2 := by ring
              _ = 2 * t + 1 := by rw [← hr, ← hs, hn, ht]
          omega
        · exact h
      let iu : GaussianIntˣ := ⟨⟨0, 1⟩, ⟨0, -1⟩, by ext <;> decide, by ext <;> decide⟩
      refine ⟨⟨w₀.im, -w₀.re⟩, iu ^ m * ε₀, ?_, ?_, hio, ?_⟩
      · have factor_w₀ : w₀ = (↑iu : GaussianInt) * ⟨w₀.im, -w₀.re⟩ := by ext <;> simp [iu]
        calc (⟨w₀.im, -w₀.re⟩ : GaussianInt) ^ m * ↑(iu ^ m * ε₀)
            = ((↑iu : GaussianInt) * ⟨w₀.im, -w₀.re⟩) ^ m * ↑ε₀ := by
              rw [Units.val_mul, Units.val_pow_eq_pow_val, mul_pow]; ring
          _ = ⟨x, y⟩ := by rw [← factor_w₀, hw₀]
      · calc (⟨w₀.im, -w₀.re⟩ : GaussianInt).norm = w₀.norm := by simp [Zsqrtd.norm]; ring
          _ = z := hnorm_w₀
      · change 2 ∣ -w₀.re
        exact ⟨-r, by omega⟩
    · refine ⟨w₀, ε₀, hw₀, hnorm_w₀, hro, ?_⟩
      rcases Int.even_or_odd w₀.im with ⟨s, hs⟩ | hio
      · exact ⟨s, by omega⟩
      · exfalso
        rcases hro with ⟨r, hr⟩; rcases hio with ⟨s, hs⟩; rcases hz_odd with ⟨t, ht⟩
        have : 2 * (2 * r ^ 2 + 2 * r + 2 * s ^ 2 + 2 * s + 1) = 2 * t + 1 := by
          calc 2 * (2 * r ^ 2 + 2 * r + 2 * s ^ 2 + 2 * s + 1)
              = (2 * r + 1) ^ 2 + (2 * s + 1) ^ 2 := by ring
            _ = 2 * t + 1 := by rw [← hr, ← hs, hn, ht]
        omega
  obtain ⟨hpow_re_odd, hpow_im_even⟩ := re_odd_im_even_pow w₁ hre_odd him_even m
  have hε₁_sign : (↑ε₁ : GaussianInt) = ⟨1, 0⟩ ∨ (↑ε₁ : GaussianInt) = ⟨-1, 0⟩ := by
    rcases unit_cases (↑ε₁) ε₁.isUnit with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exfalso
      have hre_eq := congrArg Zsqrtd.re hw₁_eq
      rw [h] at hre_eq; simp only [Zsqrtd.re_mul, mul_zero, mul_one] at hre_eq
      rcases hpow_im_even with ⟨k, hk⟩; rcases hx_odd with ⟨t, ht⟩; omega
    · exfalso
      have hre_eq := congrArg Zsqrtd.re hw₁_eq
      rw [h] at hre_eq
      simp only [Zsqrtd.re_mul, mul_zero, mul_neg, mul_one, zero_add] at hre_eq
      rcases hpow_im_even with ⟨k, hk⟩; rcases hx_odd with ⟨t, ht⟩; omega
  have hcop_w₁ : IsCoprime w₁.re w₁.im := by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    exact @Zsqrtd.isCoprime_of_dvd_isCoprime (-1) ⟨x, y⟩ w₁ hcop
      ⟨w₁ ^ m' * ↑ε₁, by rw [← hw₁_eq, pow_succ']; ring⟩
  let u : ℕ := w₁.re.natAbs
  let v : ℕ := w₁.im.natAbs
  have hz_uv : z = (u : ℤ) ^ 2 + (v : ℤ) ^ 2 := by
    have h1 : w₁.re ^ 2 + w₁.im ^ 2 = z := by simpa [Zsqrtd.norm, sq] using hnorm_w₁
    rw [← h1, Int.natAbs_sq, Int.natAbs_sq]
  have huv_cop : Nat.Coprime u v := Int.isCoprime_iff_gcd_eq_one.mp hcop_w₁
  have hv_even : 2 ∣ v := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr him_even)
  obtain ⟨σ₁, hσ₁, hre_σ⟩ : ∃ σ₁ : ℤ, (σ₁ = 1 ∨ σ₁ = -1) ∧ w₁.re = σ₁ * (u : ℤ) := by
    rcases Int.natAbs_eq w₁.re with h | h
    · exact ⟨1, Or.inl rfl, by dsimp [u]; linarith⟩
    · exact ⟨-1, Or.inr rfl, by dsimp [u]; linarith⟩
  obtain ⟨σ₂, hσ₂, him_σ⟩ : ∃ σ₂ : ℤ, (σ₂ = 1 ∨ σ₂ = -1) ∧ w₁.im = σ₂ * (v : ℤ) := by
    rcases Int.natAbs_eq w₁.im with h | h
    · exact ⟨1, Or.inl rfl, by dsimp [v]; linarith⟩
    · exact ⟨-1, Or.inr rfl, by dsimp [v]; linarith⟩
  obtain ⟨εs, hεs, hε_val⟩ :
      ∃ εs : ℤ, (εs = 1 ∨ εs = -1) ∧ (↑ε₁ : GaussianInt) = (εs : GaussianInt) := by
    rcases hε₁_sign with h | h
    · exact ⟨1, Or.inl rfl, h⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; ext <;> simp⟩
  let s₁ : ℤ := εs * σ₁ ^ m
  let s₂ : ℤ := σ₁ * σ₂
  have hσ₁_sq : σ₁ * σ₁ = 1 := by rcases hσ₁ with rfl | rfl <;> rfl
  have hs₁ : s₁ = 1 ∨ s₁ = -1 := by
    have hpow : σ₁ ^ m = 1 ∨ σ₁ ^ m = -1 := by
      rcases hσ₁ with rfl | rfl
      · exact Or.inl (one_pow m)
      · exact neg_one_pow_eq_or ℤ m
    rcases hεs with h1 | h1 <;> rcases hpow with h2 | h2 <;> simp [s₁, h1, h2]
  have hs₂ : s₂ = 1 ∨ s₂ = -1 := by
    rcases hσ₁ with rfl | rfl <;> rcases hσ₂ with rfl | rfl <;> simp [s₂]
  have hw₁_factor : w₁ = (σ₁ : GaussianInt) * ⟨(u : ℤ), s₂ * (v : ℤ)⟩ := by
    ext
    · simp [hre_σ]
    · simp only [Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast, zero_mul, add_zero, s₂]
      rw [him_σ]
      calc σ₂ * (v : ℤ) = (σ₁ * σ₁) * σ₂ * (v : ℤ) := by rw [hσ₁_sq, one_mul]
        _ = σ₁ * (σ₁ * σ₂ * (v : ℤ)) := by ring
  refine ⟨u, v, s₁, s₂, hz_uv, huv_cop, hv_even, hs₁, hs₂, ?_⟩
  calc (⟨x, y⟩ : GaussianInt)
      = ((σ₁ : GaussianInt) * ⟨(u : ℤ), s₂ * (v : ℤ)⟩) ^ m * (εs : GaussianInt) := by
        rw [← hw₁_eq, hw₁_factor, hε_val]
    _ = ((εs : GaussianInt) * (σ₁ : GaussianInt) ^ m) * ⟨(u : ℤ), s₂ * (v : ℤ)⟩ ^ m := by
        rw [mul_pow]; ring
    _ = (s₁ : GaussianInt) * ⟨(u : ℤ), s₂ * (v : ℤ)⟩ ^ m := by simp [s₁]

/-- **Mordell's symmetric odd-exponent power-sum parametrization** in `GaussianInt`: if
`x, y, z : ℤ` and odd `m` satisfy `z > 0` odd, `IsCoprime x y`, and `x ^ 2 + y ^ 2 = z ^ m`, then
`z = c ^ 2 + d ^ 2` with `IsCoprime c d` and `⟨x, y⟩ = ⟨c, d⟩ ^ m`. -/
theorem exists_odd_pow_of_sq_add_sq_eq_pow {x y z : ℤ} {m : ℕ}
    (hz : 0 < z) (hz_odd : Odd z) (hm : Odd m) (hcop : IsCoprime x y)
    (heq : x ^ 2 + y ^ 2 = z ^ m) :
    ∃ c d : ℤ, z = c ^ 2 + d ^ 2 ∧ IsCoprime c d ∧
      (⟨x, y⟩ : GaussianInt) = (⟨c, d⟩ : GaussianInt) ^ m := by
  have hm_pos : 0 < m := by rcases hm with ⟨k, rfl⟩; omega
  have hzm_odd : Odd (z ^ m) := hz_odd.pow
  have hpar : 2 ∣ y ∨ 2 ∣ x := by
    rcases Int.even_or_odd y with ⟨r, hr⟩ | hyo
    · exact Or.inl ⟨r, by omega⟩
    · rcases Int.even_or_odd x with ⟨r, hr⟩ | hxo
      · exact Or.inr ⟨r, by omega⟩
      · exfalso
        rcases hxo with ⟨r, hr⟩; rcases hyo with ⟨s, hs⟩; rcases hzm_odd with ⟨t, ht⟩
        have : 2 * (2 * r ^ 2 + 2 * r + 2 * s ^ 2 + 2 * s + 1) = 2 * t + 1 := by
          calc 2 * (2 * r ^ 2 + 2 * r + 2 * s ^ 2 + 2 * s + 1)
              = x ^ 2 + y ^ 2 := by rw [hr, hs]; ring
            _ = 2 * t + 1 := by rw [heq, ht]
        omega
  rcases hpar with hy_even | hx_even
  · obtain ⟨u, v, s₁, s₂, hz_eq, huv_cop, _, hs₁, hs₂, hpow⟩ :=
      exists_pow_of_sq_add_sq_eq_pow hz hm_pos hcop hy_even heq
    let c : ℤ := s₁ * u
    let d : ℤ := s₁ * s₂ * v
    have hs₁_sq : s₁ ^ 2 = 1 := by rcases hs₁ with rfl | rfl <;> rfl
    have hs₂_sq : s₂ ^ 2 = 1 := by rcases hs₂ with rfl | rfl <;> rfl
    have hs₁_pow : (s₁ : GaussianInt) ^ m = (s₁ : GaussianInt) := by
      rcases hm with ⟨k, rfl⟩
      rw [pow_succ, pow_mul, ← Int.cast_pow, hs₁_sq, Int.cast_one, one_pow, one_mul]
    refine ⟨c, d, ?_, ?_, ?_⟩
    · calc z = (u : ℤ) ^ 2 + (v : ℤ) ^ 2 := hz_eq
        _ = s₁ ^ 2 * (u : ℤ) ^ 2 + s₁ ^ 2 * s₂ ^ 2 * (v : ℤ) ^ 2 := by
          rw [hs₁_sq, hs₂_sq]; ring
        _ = c ^ 2 + d ^ 2 := by simp [c, d]; ring
    · refine Int.isCoprime_iff_gcd_eq_one.mpr ?_
      have hca : c.natAbs = u := by rcases hs₁ with rfl | rfl <;> simp [c]
      have hda : d.natAbs = v := by
        rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> simp [d]
      rw [Int.gcd, hca, hda]
      exact huv_cop
    · have hcd : (⟨c, d⟩ : GaussianInt) = (s₁ : GaussianInt) * ⟨(u : ℤ), s₂ * (v : ℤ)⟩ := by
        ext <;> simp [c, d, mul_assoc]
      rw [hcd, mul_pow, hs₁_pow, ← hpow]
  · obtain ⟨u, v, s₁, s₂, hz_eq, huv_cop, _, hs₁, hs₂, hpow⟩ :=
      exists_pow_of_sq_add_sq_eq_pow hz hm_pos hcop.symm hx_even (by linear_combination heq)
    let c' : ℤ := s₁ * u
    let d' : ℤ := s₁ * s₂ * v
    have hs₁_sq : s₁ ^ 2 = 1 := by rcases hs₁ with rfl | rfl <;> rfl
    have hs₂_sq : s₂ ^ 2 = 1 := by rcases hs₂ with rfl | rfl <;> rfl
    have hs₁_pow : (s₁ : GaussianInt) ^ m = (s₁ : GaussianInt) := by
      rcases hm with ⟨k, rfl⟩
      rw [pow_succ, pow_mul, ← Int.cast_pow, hs₁_sq, Int.cast_one, one_pow, one_mul]
    have hyx : (⟨y, x⟩ : GaussianInt) = (⟨c', d'⟩ : GaussianInt) ^ m := by
      have hcd : (⟨c', d'⟩ : GaussianInt) = (s₁ : GaussianInt) * ⟨(u : ℤ), s₂ * (v : ℤ)⟩ := by
        ext <;> simp [c', d', mul_assoc]
      rw [hcd, mul_pow, hs₁_pow, ← hpow]
    have hyx_conj : (⟨y, -x⟩ : GaussianInt) = (⟨c', -d'⟩ : GaussianInt) ^ m := by
      simpa [star_pow] using congrArg star hyx
    rcases hm with ⟨k, rfl⟩
    let s : ℤ := (-1) ^ k
    have hs_sq : s ^ 2 = 1 := by dsimp [s]; rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
    let ω : GaussianInt := ⟨0, s⟩
    have hω_sq : ω ^ 2 = -1 := by
      have h1 : ω ^ 2 = ⟨-(s ^ 2), 0⟩ := by ext <;> simp [ω, sq]
      rw [h1, hs_sq]; ext <;> decide
    have hω_pow : ω ^ (2 * k + 1) = ⟨0, 1⟩ := by
      rw [pow_succ, pow_mul, hω_sq, show ((-1 : GaussianInt) ^ k) = (s : GaussianInt) by simp [s]]
      ext
      · simp [ω]
      · simp only [Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast, zero_mul, add_zero, ω]
        linear_combination hs_sq
    let c : ℤ := s * d'
    let d : ℤ := s * c'
    refine ⟨c, d, ?_, ?_, ?_⟩
    · calc z = (u : ℤ) ^ 2 + (v : ℤ) ^ 2 := hz_eq
        _ = s₁ ^ 2 * s₂ ^ 2 * (v : ℤ) ^ 2 + s₁ ^ 2 * (u : ℤ) ^ 2 := by
          rw [hs₁_sq, hs₂_sq]; ring
        _ = s ^ 2 * d' ^ 2 + s ^ 2 * c' ^ 2 := by rw [hs_sq]; simp [c', d']; ring
        _ = c ^ 2 + d ^ 2 := by simp [c, d]; ring
    · refine Int.isCoprime_iff_gcd_eq_one.mpr ?_
      have hs_abs : s = 1 ∨ s = -1 := neg_one_pow_eq_or ℤ k
      have hca : c.natAbs = v := by
        rcases hs_abs with hs1 | hs1 <;> rcases hs₁ with rfl | rfl <;>
          rcases hs₂ with rfl | rfl <;> simp [c, d', hs1]
      have hda : d.natAbs = u := by
        rcases hs_abs with hs1 | hs1 <;> rcases hs₁ with rfl | rfl <;> simp [d, c', hs1]
      rw [Int.gcd, hca, hda]
      exact huv_cop.symm
    · have hcd : (⟨c, d⟩ : GaussianInt) = ω * ⟨c', -d'⟩ := by ext <;> simp [ω, c, d]
      calc (⟨x, y⟩ : GaussianInt)
          = (⟨0, 1⟩ : GaussianInt) * ⟨y, -x⟩ := by ext <;> simp
        _ = ω ^ (2 * k + 1) * (⟨c', -d'⟩ : GaussianInt) ^ (2 * k + 1) := by rw [hω_pow, hyx_conj]
        _ = (⟨c, d⟩ : GaussianInt) ^ (2 * k + 1) := by rw [← mul_pow, ← hcd]

end GaussianInt

namespace Int

/-- **Mordell's Gaussian-integer power-sum parametrization** over `ℂ` (L. J. Mordell,
*Diophantine Equations*, Academic Press, 1969): if `x, y, z : ℤ` and `m ≥ 1` satisfy `z > 0`,
`IsCoprime x y`, `2 ∣ y`, and `x ^ 2 + y ^ 2 = z ^ m`, then `z = u ^ 2 + v ^ 2` for coprime
`u, v : ℕ` with `2 ∣ v` and `x + y * I = s₁ * (u + s₂ * I * v) ^ m` for signs `s₁, s₂ ∈ {1, -1}`. -/
theorem exists_gaussianInt_pow_of_sq_add_sq_eq_pow {x y z : ℤ} {m : ℕ}
    (hz : 0 < z) (hm : 0 < m) (hcop : IsCoprime x y) (hy : 2 ∣ y)
    (heq : x ^ 2 + y ^ 2 = z ^ m) :
    ∃ u v : ℕ, ∃ s₁ s₂ : ℤ,
      z = (u : ℤ) ^ 2 + (v : ℤ) ^ 2 ∧
      Nat.Coprime u v ∧
      2 ∣ v ∧
      (s₁ = 1 ∨ s₁ = -1) ∧
      (s₂ = 1 ∨ s₂ = -1) ∧
      (x : ℂ) + (y : ℂ) * Complex.I =
        (s₁ : ℂ) * ((u : ℂ) + (s₂ : ℂ) * Complex.I * (v : ℂ)) ^ m := by
  obtain ⟨u, v, s₁, s₂, hz_eq, huv, hv, hs₁, hs₂, hpow⟩ :=
    GaussianInt.exists_pow_of_sq_add_sq_eq_pow hz hm hcop hy heq
  refine ⟨u, v, s₁, s₂, hz_eq, huv, hv, hs₁, hs₂, ?_⟩
  have hc := congrArg GaussianInt.toComplex hpow
  simp only [map_mul, map_pow, GaussianInt.toComplex_def] at hc
  simpa [mul_assoc, mul_comm Complex.I (v : ℂ)] using hc

/-- **Mordell's symmetric odd-exponent power-sum parametrization** over `ℂ`: if `x, y, z : ℤ` and
odd `m` satisfy `z > 0` odd, `IsCoprime x y`, and `x ^ 2 + y ^ 2 = z ^ m`, then
`z = c ^ 2 + d ^ 2` with `IsCoprime c d` and `x + y * I = (c + d * I) ^ m`. -/
theorem exists_gaussianInt_odd_pow_of_sq_add_sq_eq_pow {x y z : ℤ} {m : ℕ}
    (hz : 0 < z) (hz_odd : Odd z) (hm : Odd m) (hcop : IsCoprime x y)
    (heq : x ^ 2 + y ^ 2 = z ^ m) :
    ∃ c d : ℤ, z = c ^ 2 + d ^ 2 ∧ IsCoprime c d ∧
      (x : ℂ) + (y : ℂ) * Complex.I = ((c : ℂ) + (d : ℂ) * Complex.I) ^ m := by
  obtain ⟨c, d, hz_eq, hcd_cop, hpow⟩ :=
    GaussianInt.exists_odd_pow_of_sq_add_sq_eq_pow hz hz_odd hm hcop heq
  refine ⟨c, d, hz_eq, hcd_cop, ?_⟩
  have hc := congrArg GaussianInt.toComplex hpow
  simp only [map_pow, GaussianInt.toComplex_def] at hc
  exact hc

/-- Sharpness of `0 < m` in `Int.exists_gaussianInt_pow_of_sq_add_sq_eq_pow`: at
`(x, y, z, m) = (1, 0, 3, 0)`, one has `0 < 3`, `IsCoprime 1 0`, `2 ∣ 0`, and
`1 ^ 2 + 0 ^ 2 = 3 ^ 0`, whereas `3` is not a sum of two squares. -/
theorem not_exists_sq_add_sq_pow_zero_sharpness :
    (0 : ℤ) < 3 ∧ IsCoprime (1 : ℤ) 0 ∧ (2 : ℤ) ∣ 0 ∧ (1 : ℤ) ^ 2 + 0 ^ 2 = 3 ^ 0 ∧
      ¬ ∃ u v : ℕ, (3 : ℤ) = (u : ℤ) ^ 2 + (v : ℤ) ^ 2 := by
  refine ⟨by decide, isCoprime_one_left, dvd_zero 2, by decide, ?_⟩
  rintro ⟨u, v, huv⟩
  have hu : u ≤ 1 := by nlinarith
  have hv : v ≤ 1 := by nlinarith
  interval_cases u <;> interval_cases v <;> omega

end Int

/-! ### Section 3: Negative Pell-5 Descent, Cohn's Odd Fibonacci Theorems, and Quintic Sum -/

namespace Nat

/-- Odd-index companion Lucas–Fibonacci Pell identity:
`(lucas (2 * j + 1)) ^ 2 + 4 = 5 * (fib (2 * j + 1)) ^ 2`. -/
theorem lucas_odd_sq_add_four (j : ℕ) :
    (lucas (2 * j + 1)) ^ 2 + 4 = 5 * (fib (2 * j + 1)) ^ 2 := by
  have h := lucas_sq_sub_five_mul_fib_sq (2 * j + 1)
  rw [Odd.neg_one_pow ⟨j, rfl⟩] at h
  exact_mod_cast (show ((lucas (2 * j + 1)) ^ 2 + 4 : ℤ) = 5 * (fib (2 * j + 1) : ℤ) ^ 2 by
    linear_combination h)

/-- **Negative Pell-$5$ descent**: every natural-number solution `(A, B)` to `A ^ 2 + 4 = 5 * B ^ 2`
with `0 < B` has the form `A = lucas (2 * j + 1)` and `B = fib (2 * j + 1)` for some `j : ℕ`. -/
theorem exists_lucas_and_fib_odd_of_sq_add_four_eq_five_mul_sq {A B : ℕ}
    (hB : 0 < B) (h : A ^ 2 + 4 = 5 * B ^ 2) :
    ∃ j : ℕ, A = lucas (2 * j + 1) ∧ B = fib (2 * j + 1) := by
  induction B using Nat.strongRecOn generalizing A with
  | ind B ih =>
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hB) with hB1 | hB2
    · obtain rfl : B = 1 := hB1.symm
      refine ⟨0, ?_, rfl⟩
      rw [Nat.mul_zero, zero_add, lucas_one]
      nlinarith
    · have hBA : B < A := by nlinarith
      have h3A_gt : 5 * B < 3 * A := by nlinarith
      have h3B_gt : A < 3 * B := by nlinarith
      have hAB : A % 2 = B % 2 := by
        have hmod : A ^ 2 % 2 = B ^ 2 % 2 := by omega
        have hBmod : B ^ 2 % 2 = B % 2 := by
          rcases Nat.mod_two_eq_zero_or_one B with hb | hb <;> simp [sq, Nat.mul_mod, hb]
        have hAmod : A ^ 2 % 2 = A % 2 := by
          rcases Nat.mod_two_eq_zero_or_one A with ha | ha <;> simp [sq, Nat.mul_mod, ha]
        omega
      let A' : ℕ := (3 * A - 5 * B) / 2
      let B' : ℕ := (3 * B - A) / 2
      have hA'_mul : 2 * A' = 3 * A - 5 * B :=
        Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (by omega))
      have hB'_mul : 2 * B' = 3 * B - A :=
        Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (by omega))
      have h_pell' : A' ^ 2 + 4 = 5 * B' ^ 2 := by
        have hint : 4 * ((A' : ℤ) ^ 2 + 4 - 5 * (B' : ℤ) ^ 2) = 0 := by
          have hA'z : 2 * (A' : ℤ) = 3 * (A : ℤ) - 5 * (B : ℤ) := by omega
          have hB'z : 2 * (B' : ℤ) = 3 * (B : ℤ) - (A : ℤ) := by omega
          have hz : (A : ℤ) ^ 2 + 4 = 5 * (B : ℤ) ^ 2 := by exact_mod_cast h
          calc 4 * ((A' : ℤ) ^ 2 + 4 - 5 * (B' : ℤ) ^ 2)
              = (2 * (A' : ℤ)) ^ 2 + 16 - 5 * (2 * (B' : ℤ)) ^ 2 := by ring
            _ = 4 * ((A : ℤ) ^ 2 + 4 - 5 * (B : ℤ) ^ 2) := by rw [hA'z, hB'z]; ring
            _ = 0 := by rw [hz]; ring
        have h1 : (A' : ℤ) ^ 2 + 4 = 5 * (B' : ℤ) ^ 2 := by linarith
        exact_mod_cast h1
      obtain ⟨j, hjA, hjB⟩ := ih B' (by omega) (by omega) h_pell'
      have hL1 : 2 * fib (2 * j + 2) = fib (2 * j + 1) + lucas (2 * j + 1) :=
        two_mul_fib_succ (2 * j + 1)
      have hL2 : lucas (2 * j + 2) = fib (2 * j + 1) + fib (2 * j + 3) :=
        lucas_succ_eq_fib_add_fib_add_two (2 * j + 1)
      have hL3 : lucas (2 * j + 3) = lucas (2 * j + 1) + lucas (2 * j + 2) :=
        lucas_add_two (2 * j + 1)
      have hF3 : fib (2 * j + 3) = fib (2 * j + 1) + fib (2 * j + 2) := fib_add_two
      refine ⟨j + 1, ?_, ?_⟩
      · rw [show 2 * (j + 1) + 1 = 2 * j + 3 by omega]
        omega
      · rw [show 2 * (j + 1) + 1 = 2 * j + 3 by omega]
        omega

/-- Bidirectional characterization of positive solutions to `A ^ 2 + 4 = 5 * B ^ 2`. -/
theorem sq_add_four_eq_five_mul_sq_iff {A B : ℕ} (hB : 0 < B) :
    A ^ 2 + 4 = 5 * B ^ 2 ↔ ∃ j : ℕ, A = lucas (2 * j + 1) ∧ B = fib (2 * j + 1) :=
  ⟨exists_lucas_and_fib_odd_of_sq_add_four_eq_five_mul_sq hB,
    by rintro ⟨j, rfl, rfl⟩; exact lucas_odd_sq_add_four j⟩

private lemma two_dvd_fib_iff_three_dvd (n : ℕ) : 2 ∣ fib n ↔ 3 ∣ n := by
  rw [← Nat.gcd_eq_left_iff_dvd, ← Nat.gcd_eq_left_iff_dvd]
  change Nat.gcd (fib 3) (fib n) = 2 ↔ Nat.gcd 3 n = 3
  rw [← Nat.fib_gcd]
  refine ⟨fun h ↦ le_antisymm (Nat.gcd_le_left n (by decide)) ?_, fun h ↦ by rw [h]; rfl⟩
  by_contra hlt
  have : fib (Nat.gcd 3 n) ≤ fib 2 := fib_mono (by omega)
  rw [fib_two] at this
  omega

private lemma fib_add_twenty_four_mod_sixteen (m : ℕ) : fib (m + 24) % 16 = fib m % 16 := by
  induction m using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more m ih0 ih1 =>
    have hstep : fib (m + 2 + 24) = fib (m + 24) + fib (m + 1 + 24) := by
      simpa [show m + 2 + 24 = (m + 24) + 2 by omega,
        show m + 1 + 24 = (m + 24) + 1 by omega] using (fib_add_two (n := m + 24))
    rw [hstep, fib_add_two (n := m), Nat.add_mod, ih0, ih1, ← Nat.add_mod]

private lemma fib_add_mul_twenty_four_mod_sixteen (r q : ℕ) :
    fib (r + 24 * q) % 16 = fib r % 16 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show r + 24 * (q + 1) = (r + 24 * q) + 24 by omega, fib_add_twenty_four_mod_sixteen, ih]

private lemma fib_add_twenty_four_mod_six (m : ℕ) : fib (m + 24) % 6 = fib m % 6 := by
  induction m using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more m ih0 ih1 =>
    have hstep : fib (m + 2 + 24) = fib (m + 24) + fib (m + 1 + 24) := by
      simpa [show m + 2 + 24 = (m + 24) + 2 by omega,
        show m + 1 + 24 = (m + 24) + 1 by omega] using (fib_add_two (n := m + 24))
    rw [hstep, fib_add_two (n := m), Nat.add_mod, ih0, ih1, ← Nat.add_mod]

private lemma fib_add_mul_twenty_four_mod_six (r q : ℕ) :
    fib (r + 24 * q) % 6 = fib r % 6 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show r + 24 * (q + 1) = (r + 24 * q) + 24 by omega, fib_add_twenty_four_mod_six, ih]

/-- **Cohn's odd-index Fibonacci exclusion for $10 u^2$** (J. H. E. Cohn, *J. London Math. Soc.*
**39**, 1964, 537–540): for every odd index `n` and every `u : ℕ`, `fib n ≠ 10 * u ^ 2`. -/
theorem fib_odd_ne_ten_mul_sq {n : ℕ} (hn : Odd n) (u : ℕ) : fib n ≠ 10 * u ^ 2 := by
  intro heq
  rcases eq_or_ne u 0 with rfl | hu
  · have hpos : 0 < fib n := fib_pos.mpr (by rcases hn with ⟨k, rfl⟩; omega)
    omega
  · have h3 : 3 ∣ n := (two_dvd_fib_iff_three_dvd n).mp ⟨5 * u ^ 2, by omega⟩
    obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 6 * t + 3 := by
      rcases hn with ⟨k, hk⟩; rcases h3 with ⟨c, hc⟩; exact ⟨c / 2, by omega⟩
    have hfib16 : fib (6 * t + 3) % 16 = 2 := by
      let s : ℕ := t % 4
      have hs : s < 4 := Nat.mod_lt _ (by decide)
      rw [show 6 * t + 3 = (6 * s + 3) + 24 * (t / 4) by omega, fib_add_mul_twenty_four_mod_sixteen]
      interval_cases s <;> decide
    have hsq16 : (10 * u ^ 2) % 16 ≠ 2 := by
      let r : ℕ := u % 8
      have hr : r < 8 := Nat.mod_lt _ (by decide)
      have hmod : (10 * u ^ 2) % 16 = (10 * r ^ 2) % 16 := by
        conv_lhs => rw [(Nat.div_add_mod u 8).symm]
        rw [show 10 * (8 * (u / 8) + r) ^ 2 =
          16 * (40 * (u / 8) ^ 2 + 10 * (u / 8) * r) + 10 * r ^ 2 by ring, Nat.mul_add_mod]
      rw [hmod]
      interval_cases r <;> decide
    omega

private lemma exists_two_pow_mul_odd {m : ℕ} (hm : 0 < m) :
    ∃ a q : ℕ, m = 2 ^ a * q ∧ Odd q := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | hodd
    · obtain ⟨a, q, hkq, hq⟩ := ih k (by omega) (by omega)
      exact ⟨a + 1, q, by rw [hk, ← two_mul, hkq, pow_succ']; ring, hq⟩
    · exact ⟨0, m, by simp, hodd⟩

private lemma fib_add_two_mul_even_sub (k : ℕ) (hk : Even k) (r : ℕ) :
    (fib (r + 2 * k) : ℤ) = (lucas k : ℤ) * fib (r + k) - fib r := by
  induction r using Nat.twoStepInduction with
  | zero =>
    simp only [zero_add, fib_zero, Nat.cast_zero, sub_zero]
    rw [fib_two_mul_eq_fib_mul_lucas, Nat.cast_mul, mul_comm]
  | one =>
    have h1 : 2 * (fib (2 * k + 1) : ℤ) = fib (2 * k) + lucas (2 * k) := by
      exact_mod_cast two_mul_fib_succ (2 * k)
    have h2 : (fib (2 * k) : ℤ) = (fib k : ℤ) * lucas k := by
      exact_mod_cast fib_two_mul_eq_fib_mul_lucas k
    have h3 : 2 * (fib (k + 1) : ℤ) = fib k + lucas k := by
      exact_mod_cast two_mul_fib_succ k
    have h4 := lucas_two_mul_intCast k
    rw [hk.neg_one_pow] at h4
    rw [show 1 + 2 * k = 2 * k + 1 by omega, show 1 + k = k + 1 by omega, fib_one, Nat.cast_one]
    have hlin : 2 * ((fib (2 * k + 1) : ℤ) - ((lucas k : ℤ) * fib (k + 1) - 1)) = 0 := by
      linear_combination h1 + h2 - (lucas k : ℤ) * h3 + h4
    linarith
  | more r ih0 ih1 =>
    have hf1 : (fib (r + 2 + 2 * k) : ℤ) = fib (r + 2 * k) + fib (r + 1 + 2 * k) := by
      simpa [show (r + 2 * k) + 2 = r + 2 + 2 * k by omega,
        show (r + 2 * k) + 1 = r + 1 + 2 * k by omega] using
        congrArg (Nat.cast (R := ℤ)) (fib_add_two (n := r + 2 * k))
    have hf2 : (fib (r + 2 + k) : ℤ) = fib (r + k) + fib (r + 1 + k) := by
      simpa [show (r + k) + 2 = r + 2 + k by omega, show (r + k) + 1 = r + 1 + k by omega] using
        congrArg (Nat.cast (R := ℤ)) (fib_add_two (n := r + k))
    have hf3 : (fib (r + 2) : ℤ) = fib r + fib (r + 1) := by
      exact_mod_cast fib_add_two (n := r)
    rw [hf1, hf2, hf3, ih0, ih1]
    ring

private lemma fib_add_four_mul_even_modEq (k : ℕ) (hk : Even k) (r s : ℕ) :
    (fib (r + 4 * k * s) : ℤ) ≡ (fib r : ℤ) [ZMOD (lucas k : ℤ)] := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hstep1 := fib_add_two_mul_even_sub k hk (r + 4 * k * s)
    have hstep2 := fib_add_two_mul_even_sub k hk (r + 4 * k * s + 2 * k)
    rw [show r + 4 * k * (s + 1) = (r + 4 * k * s + 2 * k) + 2 * k by ring]
    have hdvd : ((lucas k : ℤ) ∣ (fib (r + 4 * k * s) : ℤ) -
        (fib ((r + 4 * k * s + 2 * k) + 2 * k) : ℤ)) :=
      ⟨(fib (r + 4 * k * s + k) : ℤ) - (fib (r + 4 * k * s + 2 * k + k) : ℤ),
        by linear_combination hstep1 - hstep2⟩
    exact (Int.modEq_iff_dvd.mpr hdvd).trans ih

private lemma lucas_two_pow_mod_eight {a : ℕ} (ha : 2 ≤ a) : lucas (2 ^ a) % 8 = 7 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' ha
  clear ha
  induction d with
  | zero => simp
  | succ d ih =>
    have hpow : 2 ^ (d + 1 + 2) = 2 * 2 ^ (d + 2) := by ring
    have heven : (-1 : ℤ) ^ (2 ^ (d + 2)) = 1 := Even.neg_one_pow ⟨2 ^ (d + 1), by ring⟩
    have hL := lucas_two_mul_intCast (2 ^ (d + 2))
    rw [← hpow, heven] at hL
    have hmod : (lucas (2 ^ (d + 1 + 2)) : ℤ) % 8 = 7 := by
      have ihz : (lucas (2 ^ (d + 2)) : ℤ) % 8 = 7 := by exact_mod_cast ih
      obtain ⟨q, hq⟩ : ∃ q : ℤ, (lucas (2 ^ (d + 2)) : ℤ) = 8 * q + 7 :=
        ⟨(lucas (2 ^ (d + 2)) : ℤ) / 8, by omega⟩
      rw [hL, hq, show (8 * q + 7) ^ 2 - 2 * 1 = 8 * (8 * q ^ 2 + 14 * q + 5) + 7 by ring]
      omega
    exact_mod_cast hmod

/-- **Cohn's odd-index Fibonacci square theorem for $2 v^2$** (J. H. E. Cohn, *J. London Math.
Soc.* **39**, 1964, 537–540): for every odd index `n` and every `v : ℕ`,
`fib n = 2 * v ^ 2 ↔ n = 3 ∧ v = 1`. -/
theorem fib_odd_eq_two_mul_sq_iff {n v : ℕ} (hn : Odd n) :
    fib n = 2 * v ^ 2 ↔ n = 3 ∧ v = 1 := by
  refine ⟨fun heq ↦ ?_, by rintro ⟨rfl, rfl⟩; decide⟩
  have hpos : 0 < fib n := fib_pos.mpr (by rcases hn with ⟨k, rfl⟩; omega)
  have h3 : 3 ∣ n := (two_dvd_fib_iff_three_dvd n).mp ⟨v ^ 2, heq⟩
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 6 * t + 3 := by
    rcases hn with ⟨k, hk⟩; rcases h3 with ⟨c, hc⟩; exact ⟨c / 2, by omega⟩
  have ht_mod : t % 4 = 0 ∨ t % 4 = 3 := by
    have hlt : t % 4 < 4 := Nat.mod_lt _ (by decide)
    by_contra hnot
    have h12 : t % 4 = 1 ∨ t % 4 = 2 := by omega
    have hfib6 : fib (6 * t + 3) % 6 = 4 := by
      let s : ℕ := t % 4
      rw [show 6 * t + 3 = (6 * s + 3) + 24 * (t / 4) by omega, fib_add_mul_twenty_four_mod_six]
      rcases h12 with hs | hs <;> change s = _ at hs <;> rw [hs] <;> decide
    have hv3 : (2 * v ^ 2) % 3 = 1 := by omega
    let r : ℕ := v % 3
    have hr : r < 3 := Nat.mod_lt _ (by decide)
    have hmod3 : (2 * v ^ 2) % 3 = (2 * r ^ 2) % 3 := by
      conv_lhs => rw [(Nat.div_add_mod v 3).symm]
      rw [show 2 * (3 * (v / 3) + r) ^ 2 =
        3 * (6 * (v / 3) ^ 2 + 4 * (v / 3) * r) + 2 * r ^ 2 by ring, Nat.mul_add_mod]
    rw [hmod3] at hv3
    interval_cases r <;> omega
  rcases eq_or_ne t 0 with rfl | ht_ne
  · simp only [mul_zero, zero_add, true_and] at heq ⊢
    change 2 = 2 * v ^ 2 at heq
    rcases v with _ | _ | v
    · omega
    · rfl
    · nlinarith
  · exfalso
    obtain ⟨m, hm4, hm_pos, hn_case⟩ :
        ∃ m : ℕ, 4 ∣ m ∧ 0 < m ∧ (6 * t + 3 = 2 * m + 3 ∨ 6 * t + 3 = 2 * m - 3) := by
      rcases ht_mod with ht0 | ht3
      · exact ⟨3 * t, ⟨3 * (t / 4), by omega⟩, by omega, Or.inl (by omega)⟩
      · exact ⟨3 * (t + 1), ⟨3 * ((t + 1) / 4), by omega⟩, by omega, Or.inr (by omega)⟩
    obtain ⟨a, q, hmq, hq_odd⟩ := exists_two_pow_mul_odd hm_pos
    have ha2 : 2 ≤ a := by
      by_contra ha_lt
      have ha01 : a = 0 ∨ a = 1 := by omega
      rcases hq_odd with ⟨u, rfl⟩; rcases hm4 with ⟨w, hw⟩
      rcases ha01 with rfl | rfl <;> simp at hmq <;> omega
    let k : ℕ := 2 ^ a
    have hk_even : Even k :=
      ⟨2 ^ (a - 1), by dsimp [k]; rw [← two_mul, ← pow_succ']; congr 1; omega⟩
    have hk_ge : 4 ≤ k := Nat.pow_le_pow_right (n := 2) (by decide) ha2
    let L : ℕ := lucas k
    have hL8 : L % 8 = 7 := lucas_two_pow_mod_eight ha2
    have hL2 : L % 2 = 1 := by omega
    have hL_odd : Odd L := Nat.odd_iff.mpr hL2
    have hF2k : (fib (2 * k) : ℤ) ≡ 0 [ZMOD (L : ℤ)] := by
      rw [fib_two_mul_eq_fib_mul_lucas, Nat.cast_mul]
      exact Int.modEq_zero_iff_dvd.mpr ⟨fib k, mul_comm _ _⟩
    have hF2k1 : (fib (2 * k + 1) : ℤ) ≡ -1 [ZMOD (L : ℤ)] := by
      have hsub := fib_add_two_mul_even_sub k hk_even 1
      rw [show 1 + 2 * k = 2 * k + 1 by omega, fib_one, Nat.cast_one] at hsub
      exact (Int.modEq_iff_dvd.mpr ⟨(fib (1 + k) : ℤ), by dsimp [L]; linear_combination hsub⟩).symm
    have hcong_plus : (fib (2 * k + 3) : ℤ) ≡ -2 [ZMOD (L : ℤ)] := by
      have hf2 : (fib (2 * k + 2) : ℤ) = fib (2 * k) + fib (2 * k + 1) := by
        exact_mod_cast (fib_add_two (n := 2 * k))
      have hf3 : (fib (2 * k + 3) : ℤ) = fib (2 * k + 1) + fib (2 * k + 2) := by
        exact_mod_cast (fib_add_two (n := 2 * k + 1))
      simpa using (hf3 ▸ hF2k1.add (hf2 ▸ hF2k.add hF2k1))
    have hcong_minus : (fib (2 * k - 3) : ℤ) ≡ -2 [ZMOD (L : ℤ)] := by
      have ha1 : (fib (2 * k - 1) : ℤ) + fib (2 * k) = fib (2 * k + 1) := by
        have hstep := fib_add_two (n := 2 * k - 1)
        rw [show 2 * k - 1 + 2 = 2 * k + 1 by omega,
          show 2 * k - 1 + 1 = 2 * k by omega] at hstep
        exact_mod_cast hstep.symm
      have ha2' : (fib (2 * k - 2) : ℤ) + fib (2 * k - 1) = fib (2 * k) := by
        have hstep := fib_add_two (n := 2 * k - 2)
        rw [show 2 * k - 2 + 2 = 2 * k by omega,
          show 2 * k - 2 + 1 = 2 * k - 1 by omega] at hstep
        exact_mod_cast hstep.symm
      have ha3 : (fib (2 * k - 3) : ℤ) + fib (2 * k - 2) = fib (2 * k - 1) := by
        have hstep := fib_add_two (n := 2 * k - 3)
        rw [show 2 * k - 3 + 2 = 2 * k - 1 by omega,
          show 2 * k - 3 + 1 = 2 * k - 2 by omega] at hstep
        exact_mod_cast hstep.symm
      rcases Int.modEq_iff_dvd.mp hF2k with ⟨c0, hc0⟩
      rcases Int.modEq_iff_dvd.mp hF2k1 with ⟨c1, hc1⟩
      exact (Int.modEq_iff_dvd.mpr ⟨3 * c0 - 2 * c1,
        by linear_combination ha3 - ha2' + 2 * ha1 + 3 * hc0 - 2 * hc1⟩).symm
    rcases hq_odd with ⟨s, rfl⟩
    have hfib_cong : (fib (6 * t + 3) : ℤ) ≡ -2 [ZMOD (L : ℤ)] := by
      rcases hn_case with hnp | hnm
      · rw [show 6 * t + 3 = (2 * k + 3) + 4 * k * s by
          rw [hnp, hmq]; change 2 * (k * (2 * s + 1)) + 3 = _; ring]
        exact (fib_add_four_mul_even_modEq k hk_even (2 * k + 3) s).trans hcong_plus
      · have hm_eq : 2 * m = 2 * k + 4 * k * s := by
          rw [hmq]; change 2 * (k * (2 * s + 1)) = _; ring
        rw [show 6 * t + 3 = (2 * k - 3) + 4 * k * s by omega]
        exact (fib_add_four_mul_even_modEq k hk_even (2 * k - 3) s).trans hcong_minus
    have h2v_cong : (2 * (v : ℤ) ^ 2) ≡ -2 [ZMOD (L : ℤ)] := by
      have heqz : (fib (6 * t + 3) : ℤ) = 2 * (v : ℤ) ^ 2 := by exact_mod_cast heq
      rwa [heqz] at hfib_cong
    have hcop_vL : Int.gcd (v : ℤ) (L : ℤ) = 1 := by
      rw [Int.gcd_natCast_natCast]
      let g : ℕ := Nat.gcd v L
      change g = 1
      rcases Nat.gcd_dvd_left v L with ⟨kv, hkv⟩
      rcases Nat.gcd_dvd_right v L with ⟨kL, hkL⟩
      rcases Int.modEq_iff_dvd.mp h2v_cong.symm with ⟨w, hw⟩
      have hg2_z : (g : ℤ) ∣ 2 := by
        refine ⟨(kL : ℤ) * w - 2 * (g : ℤ) * (kv : ℤ) ^ 2, ?_⟩
        have hvz : (v : ℤ) = (g : ℤ) * (kv : ℤ) := by exact_mod_cast hkv
        have hLz : (L : ℤ) = (g : ℤ) * (kL : ℤ) := by exact_mod_cast hkL
        rw [hvz, hLz] at hw
        linear_combination hw
      have hg2 : g ∣ 2 := Int.natCast_dvd_natCast.mp hg2_z
      change L = g * kL at hkL
      have hg0 : g ≠ 0 := by intro h0; rw [h0, zero_mul] at hkL; omega
      have hgle : g ≤ 2 := Nat.le_of_dvd (by decide) hg2
      have hg_ne2 : g ≠ 2 := by intro hg_eq; rw [hg_eq] at hkL; omega
      omega
    have hjac_neg : jacobiSym (2 * (v : ℤ) ^ 2) L = -1 := by
      rw [jacobiSym.mod_left, h2v_cong, ← jacobiSym.mod_left, jacobiSym.at_neg_two hL_odd,
        ZMod.χ₈'_nat_eq_if_mod_eight]
      simp [hL2, hL8]
    have hjac_pos : jacobiSym (2 * (v : ℤ) ^ 2) L = 1 := by
      rw [jacobiSym.mul_left, jacobiSym.at_two hL_odd, ZMod.χ₈_nat_eq_if_mod_eight,
        jacobiSym.sq_one' hcop_vL]
      simp [hL2, hL8]
    omega

private lemma eq_one_or_eq_one_of_coprime_mul_eq_prime_pow {a b p m : ℕ}
    (hp : p.Prime) (hcop : a.Coprime b) (hmul : a * b = p ^ m) : a = 1 ∨ b = 1 := by
  by_contra! h
  have hpos : 0 < a * b := hmul ▸ pow_pos hp.pos _
  have ha0 : a ≠ 0 := by rintro rfl; simp at hpos
  have hb0 : b ≠ 0 := by rintro rfl; simp at hpos
  have ha1 : 1 < a := by omega
  have hb1 : 1 < b := by omega
  have hqa : a.minFac.Prime := Nat.minFac_prime ha1.ne'
  have hqb : b.minFac.Prime := Nat.minFac_prime hb1.ne'
  have hpa : a.minFac = p := (Nat.prime_dvd_prime_iff_eq hqa hp).mp
    (hqa.dvd_of_dvd_pow (hmul ▸ dvd_mul_of_dvd_left (Nat.minFac_dvd a) b))
  have hpb : b.minFac = p := (Nat.prime_dvd_prime_iff_eq hqb hp).mp
    (hqb.dvd_of_dvd_pow (hmul ▸ dvd_mul_of_dvd_right (Nat.minFac_dvd b) a))
  exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd (hpa ▸ Nat.minFac_dvd a) (hpb ▸ Nat.minFac_dvd b))

private lemma not_int_pow_four_eq_four_mod_five (z : ℤ) : z ^ 4 % 5 ≠ 4 := by
  let r : ℤ := z % 5
  have hr0 : 0 ≤ r := Int.emod_nonneg z (by decide)
  have hr5 : r < 5 := Int.emod_lt_of_pos z (by decide)
  have hmod : z ^ 4 % 5 = r ^ 4 % 5 := by
    have hz : z = 5 * (z / 5) + r := by omega
    conv_lhs => rw [hz]
    rw [show (5 * (z / 5) + r) ^ 4 =
      5 * (125 * (z / 5) ^ 4 + 100 * (z / 5) ^ 3 * r + 30 * (z / 5) ^ 2 * r ^ 2 +
        4 * (z / 5) * r ^ 3) + r ^ 4 by ring, Int.mul_add_emod_self_left]
  rw [hmod]
  interval_cases r <;> decide

/-- **Unconditional $n = 5$ case of the theorem of Zhu, Le, and Togbé** (*Bull. Aust. Math. Soc.*
**86**, 2012, 303–314): if `p` is prime, `x, y, m > 0`, `x.Coprime y`, and `y` is not a sum of two
consecutive squares, then `x ^ 2 + p ^ (2 * m) ≠ 2 * y ^ 5`. -/
theorem sq_add_prime_even_pow_ne_two_mul_pow_five {p x y m : ℕ}
    (hp : p.Prime) (hx : 0 < x) (hy : 0 < y) (hm : 0 < m)
    (hcop : x.Coprime y) (hns : ¬ IsSumOfConsecutiveSquares y) :
    x ^ 2 + p ^ (2 * m) ≠ 2 * y ^ 5 := by
  intro heq
  have hp_odd : Odd p := by
    rcases hp.eq_two_or_odd' with rfl | hodd
    · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      have h4p : 4 ∣ 2 ^ (2 * (m' + 1)) := ⟨2 ^ (2 * m'), by
        rw [show 2 * (m' + 1) = 2 + 2 * m' by omega, pow_add]; rfl⟩
      have h2x2 : 2 ∣ x ^ 2 := by
        rcases h4p with ⟨t, ht⟩
        rw [ht] at heq
        exact ⟨y ^ 5 - 2 * t, by omega⟩
      have h2x : 2 ∣ x := Nat.prime_two.dvd_of_dvd_pow h2x2
      have h4sum : 4 ∣ 2 * y ^ 5 := by
        rw [← heq]; rcases h2x with ⟨k, rfl⟩; exact dvd_add ⟨k ^ 2, by ring⟩ h4p
      have h2y5 : 2 ∣ y ^ 5 := by
        rcases h4sum with ⟨k, hk⟩; exact ⟨k, by omega⟩
      have h2y : 2 ∣ y := Nat.prime_two.dvd_of_dvd_pow h2y5
      have h21 : 2 ∣ 1 := hcop ▸ Nat.dvd_gcd h2x h2y
      omega
    · exact hodd
  have hpm_odd : Odd (p ^ m) := hp_odd.pow
  have hx_odd : Odd x := by
    by_contra hx_ev
    rw [Nat.not_odd_iff_even] at hx_ev
    rcases hx_ev with ⟨k, rfl⟩; rcases hp_odd.pow (n := 2 * m) with ⟨t, ht⟩
    have : (k + k) ^ 2 + p ^ (2 * m) = 2 * (2 * k ^ 2 + t) + 1 := by rw [ht]; ring
    omega
  have hy_odd : Odd y := by
    rcases hx_odd with ⟨kx, hkx⟩; rcases hpm_odd with ⟨kp, hkp⟩
    have hmod4 : (2 * y ^ 5) % 4 = 2 := by
      rw [← heq, show p ^ (2 * m) = (p ^ m) ^ 2 by ring, hkx, hkp,
        show (2 * kx + 1) ^ 2 + (2 * kp + 1) ^ 2 =
          4 * (kx ^ 2 + kx + kp ^ 2 + kp) + 2 by ring]
      omega
    by_contra hy_ev
    rw [Nat.not_odd_iff_even] at hy_ev
    rcases hy_ev with ⟨ky, rfl⟩
    have : 2 * (ky + ky) ^ 5 = 4 * (16 * ky ^ 5) := by ring
    omega
  have hcop_xp : x.Coprime (p ^ m) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hpx
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    have hp2 : p ^ 2 ∣ 2 * y ^ 5 := by
      rw [← heq]
      rcases hpx with ⟨kx, rfl⟩
      exact dvd_add ⟨kx ^ 2, by ring⟩
        ⟨p ^ (2 * m'), by rw [show 2 * (m' + 1) = 2 + 2 * m' by omega, pow_add]⟩
    have hp_dvd_2y5 : p ∣ 2 * y ^ 5 := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hp2
    have hpy5 : p ∣ y ^ 5 := by
      rcases hp.dvd_mul.mp hp_dvd_2y5 with hp2' | hpy5
      · exfalso
        have hp_le : p ≤ 2 := Nat.le_of_dvd (by decide) hp2'
        have hp_ge : 2 ≤ p := hp.two_le
        rcases hp_odd with ⟨t, ht⟩
        omega
      · exact hpy5
    exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpx (hp.dvd_of_dvd_pow hpy5))
  let X : ℤ := ((x : ℤ) + (p : ℤ) ^ m) / 2
  let Y : ℤ := ((x : ℤ) - (p : ℤ) ^ m) / 2
  have hX_mul : 2 * X = (x : ℤ) + (p : ℤ) ^ m := by
    apply Int.mul_ediv_cancel'
    rcases hx_odd with ⟨kx, hkx⟩; rcases hpm_odd with ⟨kp, hkp⟩
    have hkpz : (p : ℤ) ^ m = 2 * (kp : ℤ) + 1 := by exact_mod_cast hkp
    exact ⟨(kx : ℤ) + (kp : ℤ) + 1, by rw [hkx, hkpz]; push_cast; ring⟩
  have hY_mul : 2 * Y = (x : ℤ) - (p : ℤ) ^ m := by
    apply Int.mul_ediv_cancel'
    rcases hx_odd with ⟨kx, hkx⟩; rcases hpm_odd with ⟨kp, hkp⟩
    have hkpz : (p : ℤ) ^ m = 2 * (kp : ℤ) + 1 := by exact_mod_cast hkp
    exact ⟨(kx : ℤ) - (kp : ℤ), by rw [hkx, hkpz]; push_cast; ring⟩
  have hXY_sq : X ^ 2 + Y ^ 2 = (y : ℤ) ^ 5 := by
    have heqz : (x : ℤ) ^ 2 + ((p : ℤ) ^ m) ^ 2 = 2 * (y : ℤ) ^ 5 := by
      exact_mod_cast (show x ^ 2 + (p ^ m) ^ 2 = 2 * y ^ 5 by
        simpa [show p ^ (2 * m) = (p ^ m) ^ 2 by ring] using heq)
    have h4 : 4 * (X ^ 2 + Y ^ 2 - (y : ℤ) ^ 5) = 0 := by
      calc 4 * (X ^ 2 + Y ^ 2 - (y : ℤ) ^ 5)
          = (2 * X) ^ 2 + (2 * Y) ^ 2 - 4 * (y : ℤ) ^ 5 := by ring
        _ = 2 * ((x : ℤ) ^ 2 + ((p : ℤ) ^ m) ^ 2 - 2 * (y : ℤ) ^ 5) := by
            rw [hX_mul, hY_mul]; ring
        _ = 0 := by rw [heqz]; ring
    linarith
  have hXY_cop : IsCoprime X Y := by
    have hcop_z : IsCoprime (x : ℤ) ((p : ℤ) ^ m) := by
      simpa only [Int.natCast_pow] using hcop_xp.isCoprime
    rcases hcop_z with ⟨rx, rp, hrxp⟩
    have hsum : X + Y = (x : ℤ) := by linarith
    have hdiff : X - Y = (p : ℤ) ^ m := by linarith
    exact ⟨rx + rp, rx - rp, by linear_combination hrxp + rx * hsum + rp * hdiff⟩
  have hy_odd_z : Odd (y : ℤ) := by rcases hy_odd with ⟨k, rfl⟩; exact ⟨k, by push_cast; ring⟩
  obtain ⟨c, d, hy_cd, hcd_cop, hcd_pow⟩ :=
    GaussianInt.exists_odd_pow_of_sq_add_sq_eq_pow (by exact_mod_cast hy) hy_odd_z
      (by decide : Odd 5) hXY_cop hXY_sq
  have hpow5 : (⟨c, d⟩ : GaussianInt) ^ 5 =
      ⟨c ^ 5 - 10 * c ^ 3 * d ^ 2 + 5 * c * d ^ 4,
       5 * c ^ 4 * d - 10 * c ^ 2 * d ^ 3 + d ^ 5⟩ := by
    ext <;> simp [pow_succ, pow_zero] <;> ring
  rw [hpow5, Zsqrtd.ext_iff] at hcd_pow
  rcases hcd_pow with ⟨hX_cd, hY_cd⟩
  dsimp at hX_cd hY_cd
  let u : ℤ := c - d
  let v : ℤ := c + d
  have huv_eq : -4 * (p : ℤ) ^ m = u * (u ^ 4 - 10 * u ^ 2 * v ^ 2 + 5 * v ^ 4) := by
    calc -4 * (p : ℤ) ^ m = 4 * (Y - X) := by linarith
      _ = u * (u ^ 4 - 10 * u ^ 2 * v ^ 2 + 5 * v ^ 4) := by
          rw [hX_cd, hY_cd]; dsimp [u, v]; ring
  have hu_odd : Odd u := by
    by_contra hu_ev
    rw [Int.not_odd_iff_even] at hu_ev
    rcases hu_ev with ⟨k, hk⟩
    have hc_eq : c = d + 2 * k := by dsimp [u] at hk; linarith
    rcases hy_odd_z with ⟨t, ht⟩
    have : 2 * t + 1 = 2 * (d ^ 2 + 2 * d * k + 2 * k ^ 2) := by rw [← ht, hy_cd, hc_eq]; ring
    omega
  have hv_odd : Odd v := by
    rcases hu_odd with ⟨k, hk⟩
    exact ⟨k + d, by dsimp [v]; dsimp [u] at hk; linarith⟩
  have huv_cop : IsCoprime u v := by
    rcases hcd_cop with ⟨rc, rd, hrcd⟩
    rcases hu_odd with ⟨ku, hku⟩
    refine ⟨1 - ku * (rc - rd), -ku * (rc + rd), ?_⟩
    dsimp [u, v] at hku ⊢
    linear_combination hku - 2 * ku * hrcd
  have h4_dvd : (4 : ℤ) ∣ u ^ 4 - 10 * u ^ 2 * v ^ 2 + 5 * v ^ 4 := by
    rcases hu_odd with ⟨ku, hku⟩; rcases hv_odd with ⟨kv, hkv⟩
    refine ⟨4 * ku ^ 4 + 8 * ku ^ 3 + 6 * ku ^ 2 + 2 * ku -
      40 * ku ^ 2 * kv ^ 2 - 40 * ku ^ 2 * kv - 10 * ku ^ 2 - 40 * ku * kv ^ 2 -
      40 * ku * kv - 10 * ku - 10 * kv ^ 2 - 10 * kv + 20 * kv ^ 4 + 40 * kv ^ 3 +
      30 * kv ^ 2 + 10 * kv - 1, ?_⟩
    rw [hku, hkv]; ring
  let W : ℤ := (u ^ 4 - 10 * u ^ 2 * v ^ 2 + 5 * v ^ 4) / 4
  have hW_mul : 4 * W = u ^ 4 - 10 * u ^ 2 * v ^ 2 + 5 * v ^ 4 := Int.mul_ediv_cancel' h4_dvd
  have huW_eq : u * W = -(p : ℤ) ^ m := by
    have h4 : 4 * (u * W + (p : ℤ) ^ m) = 0 := by linear_combination u * hW_mul - huv_eq
    linarith
  have huW_abs : u.natAbs * W.natAbs = p ^ m := by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs huW_eq
  by_cases h5u : (5 : ℤ) ∣ u
  · have hp5 : p = 5 := by
      have h5_abs : 5 ∣ u.natAbs :=
        Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h5u)
      have h5pm : 5 ∣ p ^ m := huW_abs ▸ dvd_mul_of_dvd_left h5_abs _
      exact ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).mp
        ((by decide : Nat.Prime 5).dvd_of_dvd_pow h5pm)).symm
    subst hp5
    rcases h5u with ⟨U, hU⟩
    have hU_odd : Odd U := by
      by_contra hU_ev; rw [Int.not_odd_iff_even] at hU_ev
      rcases hU_ev with ⟨k, rfl⟩; rcases hu_odd with ⟨t, ht⟩; omega
    have h5_ndvd_v : ¬ (5 : ℤ) ∣ v := by
      rintro ⟨kv, hkv⟩; rcases huv_cop with ⟨r, s, hrs⟩
      have : (5 : ℤ) ∣ 1 := ⟨r * U + s * kv, by rw [hU, hkv] at hrs; linear_combination -hrs⟩
      omega
    have h25_eq : 25 * U * (125 * U ^ 4 - 50 * U ^ 2 * v ^ 2 + v ^ 4) = -4 * (5 : ℤ) ^ m := by
      rw [hU] at huv_eq
      linear_combination -huv_eq
    have hm2 : 2 ≤ m := by
      by_contra hm_lt
      obtain rfl : m = 1 := by omega
      have : (25 : ℤ) ∣ -20 := ⟨U * (125 * U ^ 4 - 50 * U ^ 2 * v ^ 2 + v ^ 4),
        by linear_combination -h25_eq⟩
      omega
    obtain ⟨m2, rfl⟩ := Nat.exists_eq_add_of_le' hm2
    have hU_eq : -4 * (5 : ℤ) ^ m2 = U * (125 * U ^ 4 - 50 * U ^ 2 * v ^ 2 + v ^ 4) := by
      rw [show (5 : ℤ) ^ (m2 + 2) = 25 * (5 : ℤ) ^ m2 by ring] at h25_eq; linarith
    have h4_dvd' : (4 : ℤ) ∣ 125 * U ^ 4 - 50 * U ^ 2 * v ^ 2 + v ^ 4 := by
      rcases hU_odd with ⟨kU, hkU⟩; rcases hv_odd with ⟨kv, hkv⟩
      refine ⟨500 * kU ^ 4 + 1000 * kU ^ 3 + 750 * kU ^ 2 + 250 * kU -
        200 * kU ^ 2 * kv ^ 2 - 200 * kU ^ 2 * kv - 50 * kU ^ 2 - 200 * kU * kv ^ 2 -
        200 * kU * kv - 50 * kU - 50 * kv ^ 2 - 50 * kv + 4 * kv ^ 4 + 8 * kv ^ 3 +
        6 * kv ^ 2 + 2 * kv + 19, ?_⟩
      rw [hkU, hkv]; ring
    let W' : ℤ := (125 * U ^ 4 - 50 * U ^ 2 * v ^ 2 + v ^ 4) / 4
    have hW'_mul : 4 * W' = 125 * U ^ 4 - 50 * U ^ 2 * v ^ 2 + v ^ 4 :=
      Int.mul_ediv_cancel' h4_dvd'
    have hUW' : U * W' = -(5 : ℤ) ^ m2 := by
      have h4 : 4 * (U * W' + (5 : ℤ) ^ m2) = 0 := by linear_combination U * hW'_mul - hU_eq
      linarith
    have hUW'_abs : U.natAbs * W'.natAbs = 5 ^ m2 := by
      simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs hUW'
    have hW'_abs_eq_one : W'.natAbs = 1 := by
      by_contra hne1
      have hpos' : 0 < U.natAbs * W'.natAbs := hUW'_abs ▸ by positivity
      have hW0 : W'.natAbs ≠ 0 := by intro h0; rw [h0, mul_zero] at hpos'; omega
      have hgt1 : 1 < W'.natAbs := by omega
      have hq : W'.natAbs.minFac.Prime := Nat.minFac_prime hgt1.ne'
      have hq5 : W'.natAbs.minFac = 5 :=
        (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp (hq.dvd_of_dvd_pow
          (hUW'_abs ▸ dvd_mul_of_dvd_right (Nat.minFac_dvd W'.natAbs) _))
      have h5W'_nat : 5 ∣ W'.natAbs := by
        rw [← hq5]; exact Nat.minFac_dvd W'.natAbs
      have h5W' : (5 : ℤ) ∣ W' :=
        Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h5W'_nat)
      have h5v4 : (5 : ℤ) ∣ v ^ 4 := by
        rcases h5W' with ⟨k, hk⟩
        exact ⟨4 * k - 25 * U ^ 4 + 10 * U ^ 2 * v ^ 2, by linear_combination -hW'_mul + 4 * hk⟩
      have h5v_nat : 5 ∣ v.natAbs ^ 4 := by
        rw [← Int.natCast_dvd_natCast, Int.natCast_pow]
        have hv4 : (v.natAbs : ℤ) ^ 4 = v ^ 4 := by
          have h2 := Int.natAbs_sq v; linear_combination ((v.natAbs : ℤ) ^ 2 + v ^ 2) * h2
        rwa [hv4]
      exact h5_ndvd_v (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr
        ((by decide : Nat.Prime 5).dvd_of_dvd_pow h5v_nat)))
    have h4W'_cases : 125 * U ^ 4 - 50 * U ^ 2 * v ^ 2 + v ^ 4 = 4 ∨
        125 * U ^ 4 - 50 * U ^ 2 * v ^ 2 + v ^ 4 = -4 := by
      rcases Int.natAbs_eq W' with hW1 | hW1 <;> rw [hW'_abs_eq_one] at hW1 <;> push_cast at hW1
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rcases h4W'_cases with hpos4 | hneg4
    · exact not_int_pow_four_eq_four_mod_five v (by
        rw [show v ^ 4 = 5 * (-25 * U ^ 4 + 10 * U ^ 2 * v ^ 2) + 4 by linear_combination hpos4,
          Int.mul_add_emod_self_left]; decide)
    · let A : ℕ := (v ^ 2 - 25 * U ^ 2).natAbs
      let B : ℕ := 10 * U.natAbs ^ 2
      have hU_ne : U.natAbs ≠ 0 := by
        intro h0; rw [Int.natAbs_eq_zero] at h0; rcases hU_odd with ⟨k, hk⟩; omega
      have hB_pos : 0 < B := by dsimp [B]; positivity
      have hpell : A ^ 2 + 4 = 5 * B ^ 2 := by
        exact_mod_cast (show (A : ℤ) ^ 2 + 4 = 5 * (B : ℤ) ^ 2 by
          dsimp [A, B]; push_cast; rw [sq_abs, sq_abs]; linear_combination hneg4)
      obtain ⟨j, _, hjB⟩ := exists_lucas_and_fib_odd_of_sq_add_four_eq_five_mul_sq hB_pos hpell
      exact fib_odd_ne_ten_mul_sq ⟨j, rfl⟩ U.natAbs hjB.symm
  · have huW_cop : u.natAbs.Coprime W.natAbs := by
      by_contra hncop
      have hg0 : Nat.gcd u.natAbs W.natAbs ≠ 0 := by
        intro h0
        rw [Nat.gcd_eq_zero_iff] at h0
        rw [h0.1, zero_mul] at huW_abs
        have := pow_pos hp.pos m
        omega
      have hgt1 : 1 < Nat.gcd u.natAbs W.natAbs := by
        change Nat.gcd u.natAbs W.natAbs ≠ 1 at hncop
        omega
      let q : ℕ := (Nat.gcd u.natAbs W.natAbs).minFac
      have hq : q.Prime := Nat.minFac_prime hgt1.ne'
      have hqu : (q : ℤ) ∣ u :=
        Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr
          ((Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)))
      have hqW : (q : ℤ) ∣ W :=
        Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr
          ((Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)))
      have hq5v4 : (q : ℤ) ∣ 5 * v ^ 4 := by
        rcases hqu with ⟨ku, hku⟩; rcases hqW with ⟨kW, hkW⟩
        refine ⟨4 * kW - q ^ 3 * ku ^ 4 + 10 * q * ku ^ 2 * v ^ 2, ?_⟩
        rw [hku] at hW_mul; linear_combination -hW_mul + 4 * hkW
      have hqv_cop : q.Coprime v.natAbs := by
        rw [hq.coprime_iff_not_dvd]; intro hqv
        rcases huv_cop with ⟨r, s, hrs⟩; rcases hqu with ⟨ku, hku⟩
        rcases Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hqv) with ⟨kv, hkv⟩
        exact hq.not_dvd_one (Int.natCast_dvd_natCast.mp
          ⟨r * ku + s * kv, by rw [hku, hkv] at hrs; linear_combination -hrs⟩)
      have hq5 : q ∣ 5 := by
        refine (hqv_cop.pow_right 4).dvd_of_dvd_mul_right ?_
        have hv4 : (v.natAbs : ℤ) ^ 4 = v ^ 4 := by
          have h2 := Int.natAbs_sq v; linear_combination ((v.natAbs : ℤ) ^ 2 + v ^ 2) * h2
        rw [← Int.natCast_dvd_natCast, Int.natCast_mul, Int.natCast_pow, hv4]
        exact hq5v4
      have hq_eq_5 : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp hq5
      rw [hq_eq_5] at hqu
      exact h5u hqu
    rcases eq_one_or_eq_one_of_coprime_mul_eq_prime_pow hp huW_cop huW_abs with hu1 | hW1
    · apply hns
      rw [isSumOfConsecutiveSquares_iff_exists_int_sq_add_sq]
      refine ⟨c, d, hy_cd, Or.inl ?_⟩
      change |u| = 1
      rw [Int.abs_eq_natAbs]
      exact_mod_cast hu1
    · have h4W_cases : u ^ 4 - 10 * u ^ 2 * v ^ 2 + 5 * v ^ 4 = 4 ∨
          u ^ 4 - 10 * u ^ 2 * v ^ 2 + 5 * v ^ 4 = -4 := by
        rcases Int.natAbs_eq W with hW | hW <;> rw [hW1] at hW <;> push_cast at hW
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      rcases h4W_cases with hpos4 | hneg4
      · exact not_int_pow_four_eq_four_mod_five u (by
          rw [show u ^ 4 = 5 * (2 * u ^ 2 * v ^ 2 - v ^ 4) + 4 by linear_combination hpos4,
            Int.mul_add_emod_self_left]; decide)
      · let A : ℕ := (5 * v ^ 2 - u ^ 2).natAbs
        let B : ℕ := 2 * v.natAbs ^ 2
        have hv_ne : v.natAbs ≠ 0 := by
          intro h0; rw [Int.natAbs_eq_zero] at h0; rcases hv_odd with ⟨k, hk⟩; omega
        have hB_pos : 0 < B := by dsimp [B]; positivity
        have hpell : A ^ 2 + 4 = 5 * B ^ 2 := by
          exact_mod_cast (show (A : ℤ) ^ 2 + 4 = 5 * (B : ℤ) ^ 2 by
            dsimp [A, B]; push_cast; rw [sq_abs, sq_abs]; linear_combination hneg4)
        obtain ⟨j, _, hjB⟩ := exists_lucas_and_fib_odd_of_sq_add_four_eq_five_mul_sq hB_pos hpell
        have hv1 : v.natAbs = 1 := ((fib_odd_eq_two_mul_sq_iff ⟨j, rfl⟩).mp hjB.symm).2
        apply hns
        rw [isSumOfConsecutiveSquares_iff_exists_int_sq_add_sq]
        refine ⟨c, d, hy_cd, Or.inr ?_⟩
        change |v| = 1
        rw [Int.abs_eq_natAbs]
        exact_mod_cast hv1

end Nat
