module

public import PaperLib.Meta.Megatheorem
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.RingTheory.Coprime.Basic

import PaperLib.NumberTheory.Diophantine.LjunggrenQuartic
import PaperLib.NumberTheory.Diophantine.OddDyadicShift
import PaperLib.NumberTheory.Diophantine.PellPowerPrime
import PaperLib.NumberTheory.LehmerSequence.BiluHanrotVoutierExt
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.Int.Basic

/-!
# Powers-of-Two Lebesgue–Nagell and Perfect Pell Power Classifications

This module formalizes the Diophantine classifications for the $2$-power Lebesgue–Nagell equation
$x^2 + 2^k = y^n$ ($\gcd(x, 2^k) = 1$) and the Pell-power equation $x^2 + 1 = 2 y^n$:

1. **Lebesgue's theorem, elementary $2$-power cases, odd-shift prime impossibility, and complete
   Pell-power classification** (unmarked, proved under standard Lean axioms):
   `Nat.sq_add_one_ne_pow` ($x^2 + 1 \ne y^n$ for $x \ge 1$, $n \ge 2$),
   `Nat.sq_add_two_pow_eq_pow_two_mul_iff` ($x^2 + 2^k = y^{2 m}$ for $m \ge 2$),
   `Nat.sq_add_two_pow_eq_pow_three_iff` ($x^2 + 2^k = y^3$),
   `Nat.sq_add_two_pow_two_mul_ne_pow_of_mod_four_eq_one` ($x^2 + 2^{2 a} \ne y^p$ for primes
   $p \equiv 1 \pmod 4$), `Nat.sq_add_two_pow_two_mul_add_one_ne_pow_of_five_le`
   ($x^2 + 2^{2 a + 1} \ne y^p$ for primes $p \ge 5$, proved via
   `PaperLib.NumberTheory.Diophantine.OddDyadicShift`),
   `Nat.sq_add_one_eq_two_mul_pow_three_iff` ($x^2 + 1 = 2 y^3$),
   `Nat.sq_add_one_eq_two_mul_pow_four_cases` ($x^2 + 1 = 2 y^4$, via binomial Padé approximation in
   `PaperLib.NumberTheory.Diophantine.LjunggrenQuartic`),
   `Nat.sq_add_one_eq_two_mul_pow_prime_of_five_le` ($x^2 + 1 = 2 y^p$ for primes $p \ge 5$, via
   $2$-adic Gaussian-integer shift expansion in
   `PaperLib.NumberTheory.Diophantine.PellPowerPrime`), and the complete $n \ge 3$ Pell-power
   classifications `Nat.sq_add_one_eq_two_mul_pow_cases`, `Nat.sq_add_one_eq_two_mul_pow_iff`, and
   `Int.sq_add_one_eq_two_mul_pow_iff`.
2. **Hypothesis-sharpness counterexamples** (unmarked, proved under standard Lean axioms):
   witnesses and universal refutations establishing necessity of $1 \le x$, $\gcd(x, 2^k) = 1$,
   and $3 \le n$ in $x^2 + 2^k = y^n$, and of $3 \le n$ in $x^2 + 1 = 2 y^n$.
3. **Even-shift prime-exponent reduction and $2$-power Lebesgue–Nagell corollaries**
   (`@[megatheorem_corollary]` reductions to `LucasSequence.biluHanrotVoutier_defective` in
   `PaperLib.NumberTheory.LehmerSequence.BiluHanrotVoutierExt`):
   `Nat.sq_add_two_pow_two_mul_ne_pow_of_mod_four_eq_three` ($x^2 + 2^{2 a} \ne y^p$ for primes
   $p \ge 5$ with $p \equiv 3 \pmod 4$), `Nat.sq_add_two_pow_two_mul_eq_pow_iff`,
   `Nat.sq_add_two_pow_eq_pow_cases`, `Nat.sq_add_two_pow_eq_pow_iff`, and
   `Int.sq_add_two_pow_eq_pow_iff`.

## Main declarations

- `Nat.sq_add_one_ne_pow`, `Nat.sq_add_two_pow_eq_pow_two_mul_iff`,
  `Nat.sq_add_two_pow_eq_pow_three_iff`, `Nat.sq_add_two_pow_two_mul_ne_pow_of_mod_four_eq_one`,
  `Nat.sq_add_one_eq_two_mul_pow_three_iff`
- `Nat.exists_sq_add_two_pow_eq_pow_without_pos`,
  `Nat.not_forall_sq_add_two_pow_eq_pow_without_pos`,
  `Nat.exists_sq_add_two_pow_eq_pow_without_coprime`,
  `Nat.not_forall_sq_add_two_pow_eq_pow_without_coprime`,
  `Nat.exists_sq_add_two_pow_eq_pow_without_three_le`,
  `Nat.not_forall_sq_add_two_pow_eq_pow_without_three_le`,
  `Nat.exists_sq_add_one_eq_two_mul_pow_without_three_le`,
  `Nat.not_forall_sq_add_one_eq_two_mul_pow_without_three_le`
- `Nat.sq_add_two_pow_two_mul_add_one_ne_pow_of_five_le`,
  `Nat.sq_add_two_pow_two_mul_ne_pow_of_mod_four_eq_three`,
  `Nat.sq_add_one_eq_two_mul_pow_four_cases`,
  `Nat.sq_add_one_eq_two_mul_pow_prime_of_five_le`,
  `Nat.sq_add_two_pow_two_mul_eq_pow_iff`, `Nat.sq_add_two_pow_eq_pow_cases`,
  `Nat.sq_add_one_eq_two_mul_pow_cases`, `Nat.sq_add_two_pow_eq_pow_iff`,
  `Nat.sq_add_one_eq_two_mul_pow_iff`, `Int.sq_add_two_pow_eq_pow_iff`,
  `Int.sq_add_one_eq_two_mul_pow_iff`

## References

* Armengol Gasull, Florian Luca, Juan L. Varona, *Three essays on Machin's type formulas*,
  arXiv:2302.00154 (2023) (source licensed under CC BY 4.0).
-/

/-! ### 1. Gaussian-Integer Descent and 2-Adic Binomial Infrastructure -/

section Helpers

private lemma natAbs_sq_eq (z : ℤ) : ((z.natAbs ^ 2 : ℕ) : ℤ) = z ^ 2 := by
  rcases Int.natAbs_eq z with h | h <;> (have h2 := congrArg (· ^ 2) h; push_cast at h2 ⊢; linarith)

private lemma abs_eq_of_natAbs_eq {x : ℤ} {n : ℕ} (h : x.natAbs = n) : |x| = (n : ℤ) := by
  rcases Int.natAbs_eq_iff.mp h with rfl | rfl <;> simp

private lemma mul_mul_choose_add_two (p k : ℕ) :
    (k + 2) * (k + 1) * p.choose (k + 2) = p * (p - 1) * (p - 2).choose k := by
  rcases p with _ | _ | n
  · simp
  · simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 2)]
  · have h1 := Nat.add_one_mul_choose_eq (n + 1) (k + 1)
    have h2 := Nat.add_one_mul_choose_eq n k
    calc (k + 2) * (k + 1) * (n + 2).choose (k + 2)
        = ((n + 2).choose (k + 2) * (k + 2)) * (k + 1) := by ring
      _ = (n + 2) * ((n + 1).choose (k + 1) * (k + 1)) := by rw [← h1]; ring
      _ = (n + 2) * (n + 1) * n.choose k := by rw [← h2]; ring

private lemma two_mul_add_two_le_two_pow : ∀ m : ℕ, 2 * (m + 1) ≤ 2 ^ (2 * m + 1)
  | 0 => by decide
  | m + 1 => by
    have ih := two_mul_add_two_le_two_pow m
    rw [show 2 * (m + 1) + 1 = 2 + (2 * m + 1) by ring, pow_add]; omega

private lemma two_mul_add_four_le_two_pow : ∀ m : ℕ, 2 * (m + 2) ≤ 2 ^ (2 * (m + 1))
  | 0 => by decide
  | m + 1 => by
    have ih := two_mul_add_four_le_two_pow m
    rw [show 2 * (m + 1 + 1) = 2 + 2 * (m + 1) by ring, pow_add]; omega

private lemma two_pow_dvd_choose_of_even_factor {p s c k j e E : ℕ}
    (hp_sub : p - 1 = 2 ^ s * c) (hk : 2 ≤ k) (hj : 1 ≤ j)
    (hprod : ∃ q : ℕ, Odd q ∧ (k * (k - 1) = 2 * j * q)) (hje : 2 * j ≤ 2 ^ e) (heE : e ≤ E) :
    2 ^ (s + (E - e)) ∣ p.choose k * 2 ^ E := by
  obtain ⟨q, hq_odd, hk_eq⟩ := hprod
  obtain ⟨t, d, hd_odd, htd⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : 2 * j ≠ 0)
  have ht_le : t ≤ e := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.le_mul_of_pos_right _ hd_odd.pos).trans (htd.symm ▸ hje))
  have habs := mul_mul_choose_add_two p (k - 2)
  rw [show k - 2 + 2 = k by omega, show k - 2 + 1 = k - 1 by omega, hk_eq, htd, hp_sub] at habs
  have hexp : 2 ^ t * 2 ^ (s + (E - e)) * 2 ^ (e - t) = 2 ^ s * 2 ^ E := by
    rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
  have hmul : 2 ^ t * ((d * q) * (p.choose k * 2 ^ E)) =
      2 ^ t * (2 ^ (s + (E - e)) * (2 ^ (e - t) * p * c * (p - 2).choose (k - 2))) := by
    calc 2 ^ t * ((d * q) * (p.choose k * 2 ^ E))
        = (2 ^ t * d * q * p.choose k) * 2 ^ E := by ring
      _ = (p * (2 ^ s * c) * (p - 2).choose (k - 2)) * 2 ^ E := by rw [habs]
      _ = (2 ^ s * 2 ^ E) * (p * c * (p - 2).choose (k - 2)) := by ring
      _ = 2 ^ t * (2 ^ (s + (E - e)) * (2 ^ (e - t) * p * c * (p - 2).choose (k - 2))) := by
          rw [← hexp]; ring
  have hdvd : 2 ^ (s + (E - e)) ∣ (d * q) * (p.choose k * 2 ^ E) :=
    ⟨_, Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos t) hmul⟩
  exact ((Odd.mul hd_odd hq_odd).coprime_two_left.pow_left _).dvd_of_dvd_mul_left hdvd

private lemma two_pow_dvd_choose_two_mul_mul_two_pow {p s c r j : ℕ}
    (hp_sub : p - 1 = 2 ^ s * c) (hr : 1 ≤ r) (hj : 2 ≤ j) :
    2 ^ (s + 2 * r) ∣ p.choose (2 * j) * 2 ^ (2 * r * j) := by
  have he : 2 * r * (j - 1) + 2 * r = 2 * r * j := by
    calc 2 * r * (j - 1) + 2 * r = 2 * r * (j - 1 + 1) := by ring
      _ = 2 * r * j := by rw [Nat.sub_add_cancel (by omega)]
  have hje : 2 * j ≤ 2 ^ (2 * r * (j - 1)) := by
    calc 2 * j = 2 * ((j - 2) + 2) := by omega
      _ ≤ 2 ^ (2 * ((j - 2) + 1)) := two_mul_add_four_le_two_pow (j - 2)
      _ = 2 ^ (2 * (j - 1)) := by congr 1; omega
      _ ≤ 2 ^ (2 * r * (j - 1)) := Nat.pow_le_pow_right (by decide) (by nlinarith)
  have hd := two_pow_dvd_choose_of_even_factor hp_sub (k := 2 * j) (j := j)
    (e := 2 * r * (j - 1)) (E := 2 * r * j) (by omega) (by omega)
    ⟨2 * j - 1, ⟨j - 1, by omega⟩, rfl⟩ hje (by omega)
  rwa [show 2 * r * j - 2 * r * (j - 1) = 2 * r by omega] at hd

private lemma two_pow_dvd_choose_two_mul_add_one_mul_two_pow {p s c a j : ℕ}
    (hp_sub : p - 1 = 2 ^ s * c) (ha : 1 ≤ a) (hj : 1 ≤ j) :
    2 ^ (s + 1) ∣ p.choose (2 * j + 1) * 2 ^ (2 * a * j) := by
  have haj : 2 * j ≤ 2 * a * j := by nlinarith
  have hje : 2 * j ≤ 2 ^ (2 * a * j - 1) := by
    calc 2 * j = 2 * ((j - 1) + 1) := by omega
      _ ≤ 2 ^ (2 * (j - 1) + 1) := two_mul_add_two_le_two_pow (j - 1)
      _ ≤ 2 ^ (2 * a * j - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hd := two_pow_dvd_choose_of_even_factor hp_sub (k := 2 * j + 1) (j := j)
    (e := 2 * a * j - 1) (E := 2 * a * j) (by omega) hj
    ⟨2 * j + 1, ⟨j, rfl⟩, by rw [Nat.add_sub_cancel]; ring⟩ hje (by omega)
  rwa [show 2 * a * j - (2 * a * j - 1) = 1 by omega] at hd

private lemma sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∀ n : ℕ, ∑ k ∈ Finset.range (2 * n), f k = ∑ j ∈ Finset.range n, (f (2 * j) + f (2 * j + 1))
  | 0 => by simp
  | n + 1 => by
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      sum_range_two_mul f n, Finset.sum_range_succ, add_assoc]

private lemma zsqrtd_re_sum {ι : Type*} (s : Finset ι) (f : ι → GaussianInt) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | insert _ _ hni ih => rw [Finset.sum_insert hni, Finset.sum_insert hni, Zsqrtd.re_add, ih]

private lemma zsqrtd_im_sum {ι : Type*} (s : Finset ι) (f : ι → GaussianInt) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | insert _ _ hni ih => rw [Finset.sum_insert hni, Finset.sum_insert hni, Zsqrtd.im_add, ih]

private lemma zsqrtd_norm_pow (z : GaussianInt) : ∀ m : ℕ, Zsqrtd.norm (z ^ m) = Zsqrtd.norm z ^ m
  | 0 => by simp
  | m + 1 => by rw [pow_succ, pow_succ, Zsqrtd.norm_mul, zsqrtd_norm_pow z m]

private lemma gaussianInt_im_dvd_pow (u v : ℤ) : ∀ m : ℕ, v ∣ ((⟨u, v⟩ : GaussianInt) ^ m).im
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ, Zsqrtd.im_mul]
    exact dvd_add (dvd_mul_left v _) ((gaussianInt_im_dvd_pow u v m).mul_right u)

private lemma gaussianInt_unit_pow_four_eq_one (u : GaussianIntˣ) : (u : GaussianInt) ^ 4 = 1 := by
  have hn : Zsqrtd.norm (u : GaussianInt) = 1 ∨ Zsqrtd.norm (u : GaussianInt) = -1 :=
    Int.isUnit_iff.mp (u.isUnit.map Zsqrtd.normMonoidHom)
  have hnn := Zsqrtd.norm_nonneg (by decide : (-1 : ℤ) ≤ 0) (u : GaussianInt)
  have hnorm : Zsqrtd.norm (u : GaussianInt) = 1 := by omega
  rw [Zsqrtd.norm_def] at hnorm
  generalize (u : GaussianInt) = w at hnorm ⊢
  obtain ⟨ur, ui⟩ := w
  have hsq : ur ^ 2 + ui ^ 2 = 1 := by simp only at hnorm; linear_combination hnorm
  rcases eq_or_ne ui 0 with rfl | hui
  · rcases sq_eq_one_iff.mp (by linear_combination hsq : ur ^ 2 = 1) with rfl | rfl <;> decide
  · have hur0 : ur = 0 := by nlinarith [sq_abs ui, Int.one_le_abs hui, sq_nonneg ur]
    subst hur0
    rcases sq_eq_one_iff.mp (by linear_combination hsq : ui ^ 2 = 1) with rfl | rfl <;> decide

private lemma gaussianInt_pow_eq_of_sq_add_sq_eq_pow {x c y : ℤ} {n : ℕ}
    (hn : Odd n) (hy : Odd y) (hcop : IsCoprime x y) (heq : x ^ 2 + c ^ 2 = y ^ n) :
    ∃ u v : ℤ, (⟨u, v⟩ : GaussianInt) ^ n = ⟨x, c⟩ ∧ u ^ 2 + v ^ 2 = y ∧ v ∣ c := by
  set α : GaussianInt := ⟨x, c⟩ with hα
  have hprod : α * star α = (y : GaussianInt) ^ n := by
    rw [← Int.cast_pow, ← heq]; ext <;> simp [hα, -Int.cast_pow, -Int.cast_add] <;> ring
  obtain ⟨r, s, hrs⟩ := ((Int.isCoprime_two_left.mpr hy).mul_left hcop).pow_right (n := n)
  have hcop_α : IsCoprime α (star α) := by
    refine ⟨(r : GaussianInt) + (s : GaussianInt) * star α, (r : GaussianInt), ?_⟩
    ext <;> simp [hα, Zsqrtd.intCast_val]; · linear_combination hrs + s * heq
    · ring
  obtain ⟨δ, u_unit, hu⟩ := exists_associated_pow_of_mul_eq_pow' hcop_α hprod
  have hw4 := gaussianInt_unit_pow_four_eq_one u_unit
  have hex_root : ∃ ν : GaussianInt, ν ^ n = (u_unit : GaussianInt) := by
    obtain ⟨k, hk⟩ := hn
    rcases Int.even_or_odd (k : ℤ) with ⟨m, hm⟩ | ⟨m, hm⟩
    · refine ⟨(u_unit : GaussianInt), ?_⟩
      rw [hk, show k = 2 * m.toNat by omega, show 2 * (2 * m.toNat) + 1 = 4 * m.toNat + 1 by ring,
        pow_add, pow_mul, hw4, one_pow, one_mul, pow_one]
    · refine ⟨(u_unit : GaussianInt) ^ 3, ?_⟩
      rw [← pow_mul, hk, show k = 2 * m.toNat + 1 by omega,
        show 3 * (2 * (2 * m.toNat + 1) + 1) = 4 * (3 * m.toNat + 2) + 1 by ring,
        pow_add, pow_mul, hw4, one_pow, one_mul, pow_one]
  obtain ⟨ν, hν⟩ := hex_root
  have hpow : (δ * ν) ^ n = α := by rw [mul_pow, hν, hu]
  generalize δ * ν = ε at hpow
  obtain ⟨u, v⟩ := ε
  have hnorm_eq : (u ^ 2 + v ^ 2) ^ n = y ^ n := by
    have hn_z := congrArg Zsqrtd.norm hpow
    rw [zsqrtd_norm_pow, Zsqrtd.norm_def, Zsqrtd.norm_def] at hn_z
    simp only [hα] at hn_z; linear_combination hn_z + heq
  refine ⟨u, v, hpow, hn.strictMono_pow.injective hnorm_eq, ?_⟩
  have him : ((⟨u, v⟩ : GaussianInt) ^ n).im = c := congrArg Zsqrtd.im hpow
  exact him ▸ gaussianInt_im_dvd_pow u v n

private lemma gaussianInt_natCast (n : ℕ) : (n : GaussianInt) = ⟨(n : ℤ), 0⟩ := by ext <;> simp

private lemma gaussianInt_pure_re_pow (a : ℤ) :
    ∀ k : ℕ, (⟨a, 0⟩ : GaussianInt) ^ k = ⟨a ^ k, 0⟩
  | 0 => by ext <;> simp
  | k + 1 => by rw [pow_succ, pow_succ, gaussianInt_pure_re_pow a k]; ext <;> simp

private lemma gaussianInt_pure_im_pow_two_mul (b : ℤ) :
    ∀ j : ℕ, (⟨0, b⟩ : GaussianInt) ^ (2 * j) = ⟨(-1) ^ j * b ^ (2 * j), 0⟩
  | 0 => by ext <;> simp
  | j + 1 => by
    rw [Nat.mul_succ, pow_add, gaussianInt_pure_im_pow_two_mul b j]; ext <;> simp [pow_succ]; ring

private lemma gaussianInt_pure_im_pow_two_mul_add_one (b : ℤ) (j : ℕ) :
    (⟨0, b⟩ : GaussianInt) ^ (2 * j + 1) = ⟨0, (-1) ^ j * b ^ (2 * j + 1)⟩ := by
  rw [pow_succ, gaussianInt_pure_im_pow_two_mul, pow_succ]; ext <;> simp; ring

private lemma gaussianInt_one_im_pow_odd_re (w : ℤ) (m : ℕ) :
    ((⟨1, w⟩ : GaussianInt) ^ (2 * m + 1)).re = ∑ j ∈ Finset.range (m + 1),
      (-1) ^ j * (((2 * m + 1).choose (2 * j) : ℕ) : ℤ) * w ^ (2 * j) := by
  rw [show (⟨1, w⟩ : GaussianInt) = ⟨0, w⟩ + 1 by ext <;> simp, add_pow,
    show 2 * m + 1 + 1 = 2 * (m + 1) by ring, sum_range_two_mul, zsqrtd_re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Zsqrtd.re_add, one_pow, mul_one, one_pow, mul_one, gaussianInt_pure_im_pow_two_mul,
    gaussianInt_pure_im_pow_two_mul_add_one, gaussianInt_natCast, gaussianInt_natCast]
  simp only [Zsqrtd.re_mul, mul_zero, zero_mul, add_zero]; ring

private lemma gaussianInt_pow_odd_im (u v : ℤ) (m : ℕ) :
    ((⟨u, v⟩ : GaussianInt) ^ (2 * m + 1)).im = ∑ j ∈ Finset.range (m + 1),
      (-1) ^ j * (((2 * m + 1).choose (2 * j + 1) : ℕ) : ℤ) *
        u ^ (2 * (m - j)) * v ^ (2 * j + 1) := by
  rw [show (⟨u, v⟩ : GaussianInt) = ⟨0, v⟩ + ⟨u, 0⟩ by ext <;> simp, add_pow,
    show 2 * m + 1 + 1 = 2 * (m + 1) by ring, sum_range_two_mul, zsqrtd_im_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Zsqrtd.im_add, gaussianInt_pure_im_pow_two_mul, gaussianInt_pure_im_pow_two_mul_add_one,
    gaussianInt_pure_re_pow, gaussianInt_pure_re_pow,
    show 2 * m + 1 - (2 * j + 1) = 2 * (m - j) by omega, gaussianInt_natCast, gaussianInt_natCast]
  simp only [Zsqrtd.im_mul, Zsqrtd.re_mul, mul_zero, zero_mul, add_zero, zero_add]; ring

private lemma two_pow_add_two_dvd_pow_two_pow_sub_one {u : ℤ} (hu : Odd u) :
    ∀ k : ℕ, 1 ≤ k → (2 : ℤ) ^ (k + 2) ∣ u ^ (2 ^ k) - 1
  | 0, hk => absurd hk (by decide)
  | 1, _ => by simpa using Int.eight_dvd_sq_sub_one_of_odd hu
  | k + 2, _ => by
    have ih := two_pow_add_two_dvd_pow_two_pow_sub_one hu (k + 1) (by omega)
    obtain ⟨q, hq⟩ := hu.pow (n := 2 ^ (k + 1))
    rw [show u ^ (2 ^ (k + 2)) - 1 = (u ^ (2 ^ (k + 1)) - 1) * (u ^ (2 ^ (k + 1)) + 1) by
      rw [pow_succ, pow_mul]; ring, show k + 2 + 2 = (k + 1 + 2) + 1 by ring, pow_succ]
    exact mul_dvd_mul ih ⟨q + 1, by linarith⟩

private lemma eq_one_or_neg_one_of_mul_eq_two_pow_of_odd {v z : ℤ} {a : ℕ}
    (hz : Odd z) (h : v * z = (2 : ℤ) ^ a) :
    (z = 1 ∧ v = (2 : ℤ) ^ a) ∨ (z = -1 ∧ v = -(2 : ℤ) ^ a) := by
  have hdvd_nat : z.natAbs ∣ 2 ^ a :=
    by simpa using Int.natAbs_dvd_natAbs.mpr (⟨v, by linarith⟩ : z ∣ (2 : ℤ) ^ a)
  have hcop2 : Nat.Coprime z.natAbs (2 ^ a) :=
    (Int.natAbs_odd.mpr hz).coprime_two_right.pow_right a
  have habs1 : z.natAbs = 1 :=
    Nat.eq_one_of_dvd_one (hcop2.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hdvd_nat)
  rcases Int.natAbs_eq_iff.mp habs1 with rfl | rfl
  · exact Or.inl ⟨rfl, by simpa using h⟩
  · exact Or.inr ⟨rfl, by linear_combination -h⟩

private lemma odd_and_coprime_of_sq_add_two_pow_eq_pow {x k y n : ℕ}
    (hx : Odd x) (hk : 1 ≤ k) (hn : 1 ≤ n) (h : x ^ 2 + 2 ^ k = y ^ n) :
    Odd (y : ℤ) ∧ IsCoprime (x : ℤ) (y : ℤ) := by
  have hyn_odd : Odd (y ^ n) := by
    rw [← h]; rcases hx with ⟨qx, rfl⟩
    exact ⟨2 * qx ^ 2 + 2 * qx + 2 ^ (k - 1), by
      have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
      rw [h2k]; ring⟩
  have hy_odd : Odd (y : ℤ) := by
    rcases Nat.even_or_odd y with hev | ⟨qy, rfl⟩
    · exact absurd (hev.pow_of_ne_zero (by omega)) (Nat.not_even_iff_odd.mpr hyn_odd)
    · exact ⟨qy, by push_cast; ring⟩
  refine ⟨hy_odd, Int.isCoprime_iff_nat_coprime.mpr (Nat.coprime_of_dvd fun q hq hqx hqy ↦ ?_)⟩
  have hq_pow : q ∣ 2 ^ k := (h ▸ Nat.add_sub_cancel_left (x ^ 2) (2 ^ k)) ▸
    Nat.dvd_sub (dvd_pow hqy (by omega)) (dvd_pow hqx (by decide))
  have hq2 := ((Nat.dvd_prime Nat.prime_two).mp (hq.dvd_of_dvd_pow hq_pow)).resolve_left hq.ne_one
  exact (Nat.not_even_iff_odd.mpr hx) (even_iff_two_dvd.mpr (hq2 ▸ hqx))

private lemma gaussianInt_even_shift_pow_odd {p x a y : ℕ} (hp_odd : Odd p)
    (hx : Odd x) (ha : 1 ≤ a) (heq : x ^ 2 + 2 ^ (2 * a) = y ^ p) :
    ∃ u v : ℤ, Odd u ∧ v ^ 2 = (2 : ℤ) ^ (2 * a) ∧ u ^ 2 + v ^ 2 = (y : ℤ) ∧
      ((p : ℤ) * u ^ (2 * (p / 2)) + ∑ j ∈ Finset.Icc 1 (p / 2),
          (-1) ^ j * ((p.choose (2 * j + 1) : ℕ) : ℤ) * u ^ (2 * (p / 2 - j)) * v ^ (2 * j) = 1 ∨
        (p : ℤ) * u ^ (2 * (p / 2)) + ∑ j ∈ Finset.Icc 1 (p / 2),
          (-1) ^ j * ((p.choose (2 * j + 1) : ℕ) : ℤ) * u ^ (2 * (p / 2 - j)) * v ^ (2 * j) = -1) ∧
      (4 : ℤ) ∣ ∑ j ∈ Finset.Icc 1 (p / 2),
        (-1) ^ j * ((p.choose (2 * j + 1) : ℕ) : ℤ) * u ^ (2 * (p / 2 - j)) * v ^ (2 * j) ∧
      (⟨u, v⟩ : GaussianInt) ^ p = ⟨(x : ℤ), (2 : ℤ) ^ a⟩ := by
  obtain ⟨hy_odd, hcop_xy⟩ := odd_and_coprime_of_sq_add_two_pow_eq_pow hx (by omega) hp_odd.pos heq
  have hZ : (x : ℤ) ^ 2 + ((2 : ℤ) ^ a) ^ 2 = (y : ℤ) ^ p := by
    have h1 : (x : ℤ) ^ 2 + (2 : ℤ) ^ (2 * a) = (y : ℤ) ^ p := by exact_mod_cast heq
    rwa [mul_comm 2 a, pow_mul] at h1
  obtain ⟨u, v, huv, huv_norm, _⟩ := gaussianInt_pow_eq_of_sq_add_sq_eq_pow hp_odd hy_odd hcop_xy hZ
  set m : ℕ := p / 2
  have hm_eq : p = 2 * m + 1 := by rcases hp_odd with ⟨k, hk⟩; omega
  set S : ℤ := ∑ j ∈ Finset.range (m + 1),
    (-1) ^ j * ((p.choose (2 * j + 1) : ℕ) : ℤ) * u ^ (2 * (m - j)) * v ^ (2 * j)
  have him_sum : v * S = (2 : ℤ) ^ a := by
    have him := congrArg Zsqrtd.im huv
    dsimp only at him; rw [hm_eq, gaussianInt_pow_odd_im, ← hm_eq] at him
    rw [← him, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ]; ring
  have hv_even : Even v := by
    by_contra hv_not_even
    have hv_odd : Odd v := Int.not_even_iff_odd.mp hv_not_even
    have hu_even : Even u := (Int.even_pow.mp (by
      rcases hy_odd with ⟨qy, hqy⟩; rcases hv_odd with ⟨qv, hqv⟩
      exact ⟨qy - 2 * qv ^ 2 - 2 * qv, by rw [hqy, hqv] at huv_norm; linarith⟩ : Even (u ^ 2))).1
    have hS_split : S = ∑ j ∈ Finset.range m,
        (-1) ^ j * ((p.choose (2 * j + 1) : ℕ) : ℤ) * u ^ (2 * (m - j)) * v ^ (2 * j) +
        (-1) ^ m * v ^ (2 * m) := by
      dsimp only [S]
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, ← hm_eq, Nat.choose_self,
        Nat.cast_one, mul_one]
    have h2_init : (2 : ℤ) ∣ ∑ j ∈ Finset.range m,
        (-1) ^ j * ((p.choose (2 * j + 1) : ℕ) : ℤ) * u ^ (2 * (m - j)) * v ^ (2 * j) := by
      refine Finset.dvd_sum fun j hj ↦ ?_
      have hjm : j < m := Finset.mem_range.mp hj
      rcases hu_even with ⟨qu, hqu⟩
      exact dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (dvd_pow ⟨qu, by linarith⟩ (by omega : 2 * (m - j) ≠ 0)) _) _
    have hlast_odd : Odd ((-1 : ℤ) ^ m * v ^ (2 * m)) := by
      rcases neg_one_pow_eq_or ℤ m with hs | hs <;> rw [hs]
      · rw [one_mul]; exact hv_odd.pow
      · rw [neg_one_mul]; exact hv_odd.pow.neg
    obtain ⟨q1, hq1⟩ := h2_init; obtain ⟨q2, hq2⟩ := hlast_odd
    have hprod_odd : Odd (v * S) := Odd.mul hv_odd ⟨q1 + q2, by linarith [hS_split]⟩
    rw [him_sum] at hprod_odd
    exact (Int.not_even_iff_odd.mpr hprod_odd) (Even.pow_of_ne_zero even_two (by omega))
  have hu_odd : Odd u := by
    rw [← Int.not_even_iff_odd]; intro hu_ev
    exact (Int.not_even_iff_odd.mpr hy_odd)
      (huv_norm ▸ (hu_ev.pow_of_ne_zero (by decide)).add (hv_even.pow_of_ne_zero (by decide)))
  have hS_head : S = (p : ℤ) * u ^ (2 * m) + ∑ j ∈ Finset.Icc 1 m,
      (-1) ^ j * ((p.choose (2 * j + 1) : ℕ) : ℤ) * u ^ (2 * (m - j)) * v ^ (2 * j) := by
    have hrange : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    dsimp only [S]; rw [hrange, Finset.sum_insert (by simp)]; simp
  have h4_tail : (4 : ℤ) ∣ ∑ j ∈ Finset.Icc 1 m,
      (-1) ^ j * ((p.choose (2 * j + 1) : ℕ) : ℤ) * u ^ (2 * (m - j)) * v ^ (2 * j) := by
    refine Finset.dvd_sum fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    rcases hv_even with ⟨qv, hqv⟩
    exact dvd_mul_of_dvd_right
      (by rw [pow_mul]; exact dvd_trans ⟨qv ^ 2, by rw [hqv]; ring⟩ (dvd_pow_self _ (by omega))) _
  have hS_odd : Odd S := by
    obtain ⟨qt, hqt⟩ := h4_tail
    obtain ⟨qp, hqp⟩ := Odd.mul (⟨m, by omega⟩ : Odd (p : ℤ)) hu_odd.pow
    exact ⟨qp + 2 * qt, by linarith [hS_head]⟩
  rcases eq_one_or_neg_one_of_mul_eq_two_pow_of_odd hS_odd him_sum with ⟨h1, hv_val⟩ |
      ⟨hneg1, hv_val⟩
  · exact ⟨u, v, hu_odd, by rw [hv_val, ← pow_mul, mul_comm a 2], huv_norm,
      Or.inl (hS_head ▸ h1), h4_tail, huv⟩
  · exact ⟨u, v, hu_odd, by rw [hv_val, neg_sq, ← pow_mul, mul_comm a 2], huv_norm,
      Or.inr (hS_head ▸ hneg1), h4_tail, huv⟩

private lemma complex_gaussianInt_pow (u v : ℤ) :
    ∀ m : ℕ, ((u : ℂ) + (v : ℂ) * Complex.I) ^ m =
      (((⟨u, v⟩ : GaussianInt) ^ m).re : ℂ) +
        (((⟨u, v⟩ : GaussianInt) ^ m).im : ℂ) * Complex.I
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ, pow_succ, complex_gaussianInt_pow u v m, Zsqrtd.re_mul, Zsqrtd.im_mul]
    push_cast
    linear_combination ((((⟨u, v⟩ : GaussianInt) ^ m).im : ℂ) * (v : ℂ)) * Complex.I_sq

private lemma isSquare_of_mul_eq_sq_of_coprime {a b u : ℕ}
    (hcop : a.Coprime b) (h : a * b = u ^ 2) : ∃ w : ℕ, a = w ^ 2 := by
  have hZ : (a : ℤ) * (b : ℤ) = (u : ℤ) ^ 2 := by exact_mod_cast h
  have hcopZ : IsCoprime (a : ℤ) (b : ℤ) :=
    (Int.isCoprime_iff_nat_coprime (a := (a : ℤ)) (b := (b : ℤ))).mpr hcop
  obtain ⟨δ, unit_u, hδ⟩ := exists_associated_pow_of_mul_eq_pow' hcopZ hZ
  rcases Int.isUnit_iff.mp unit_u.isUnit with hu_pos | hu_neg
  · refine ⟨δ.natAbs, ?_⟩
    have hZ2 : (a : ℤ) = ((δ.natAbs ^ 2 : ℕ) : ℤ) := by
      rw [natAbs_sq_eq]; linear_combination -hδ + δ ^ 2 * hu_pos
    exact_mod_cast hZ2
  · rw [hu_neg] at hδ
    have ha0 : (a : ℤ) = 0 := by linarith [sq_nonneg δ, Int.natCast_nonneg a]
    exact ⟨0, by omega⟩

private lemma not_three_mul_sq_eq_four_pow_sub_one {u a : ℕ} (ha : 2 ≤ a) :
    3 * u ^ 2 ≠ 2 ^ (2 * a) - 1 := by
  intro h
  have h1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have hfac : 2 ^ (2 * a) - 1 = (2 ^ a - 1) * (2 ^ a + 1) := by
    zify [show 1 ≤ 2 ^ (2 * a) from Nat.one_le_two_pow, h1]; rw [mul_comm 2 a, pow_mul]; ring
  rw [hfac] at h
  have hcop : Nat.Coprime (2 ^ a - 1) (2 ^ a + 1) := by
    refine Nat.coprime_of_dvd fun p hp hd1 hd2 ↦ ?_
    have hp2 : p ∣ 2 := (show (2 ^ a + 1) - (2 ^ a - 1) = 2 by omega) ▸ Nat.dvd_sub hd2 hd1
    have hp_eq2 := ((Nat.dvd_prime Nat.prime_two).mp hp2).resolve_left hp.ne_one
    have h2_one : 2 ∣ 1 := (Nat.dvd_add_right (hp_eq2 ▸ hd1)).mp
      ((Nat.sub_add_cancel h1).symm ▸ dvd_pow_self 2 (by omega))
    omega
  rcases Nat.prime_three.dvd_mul.mp ⟨u ^ 2, h.symm⟩ with ⟨q, hq⟩ | ⟨q, hq⟩
  · have hcop_q : Nat.Coprime (2 ^ a + 1) q := ((Nat.coprime_mul_iff_left.mp (hq ▸ hcop)).2).symm
    obtain ⟨w, hw⟩ := isSquare_of_mul_eq_sq_of_coprime (u := u) hcop_q (by nlinarith)
    have hw_cases : w = 3 ∧ a = 3 := by
      have hw1 : 1 ≤ w := by
        rcases w with _ | w'
        · exfalso; norm_num at hw
        · omega
      have hw_odd : Odd w := by
        rw [← Nat.not_even_iff_odd]; intro hwe
        have h2w : 2 ∣ w ^ 2 := (even_iff_two_dvd.mp hwe).pow (by decide)
        have h2a : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
        have : 2 ∣ 1 :=
          (Nat.dvd_add_right h2a).mp (by rw [show 2 ^ a + 1 = w ^ 2 from hw]; exact h2w)
        omega
      have hfac_w : (w - 1) * (w + 1) = 2 ^ a := by
        zify [hw1]
        linear_combination (by exact_mod_cast hw.symm : (w : ℤ) ^ 2 = (2 : ℤ) ^ a + 1)
      obtain ⟨s, _, hs⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ⟨w + 1, hfac_w.symm⟩
      obtain ⟨t, _, ht⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ⟨w - 1, by rw [mul_comm, hfac_w]⟩
      have hs1 : s = 1 := by
        rcases s with _ | _ | s'
        · exfalso; rcases hw_odd with ⟨k, rfl⟩; omega
        · rfl
        · exfalso
          have hlt_w : 2 ^ (s' + 1 + 1) < 2 ^ t := by rw [← hs, ← ht]; omega
          have ht2 : 2 ≤ t := by
            have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt_w
            omega
          have h4_t : 4 ∣ w + 1 := ht ▸ (show 2 ^ 2 ∣ 2 ^ t from Nat.pow_dvd_pow 2 ht2)
          have h4_s : 4 ∣ w - 1 :=
            hs ▸ (show 2 ^ 2 ∣ 2 ^ (s' + 1 + 1) from Nat.pow_dvd_pow 2 (by omega))
          have h4_2 : 4 ∣ 2 := (show (w + 1) - (w - 1) = 2 by omega) ▸ Nat.dvd_sub h4_t h4_s
          omega
      subst hs1
      have hw3 : w = 3 := by omega
      subst hw3
      exact ⟨rfl, Nat.pow_right_injective (by decide : 2 ≤ 2) (by omega : 2 ^ a = 2 ^ 3)⟩
    obtain ⟨rfl, rfl⟩ := hw_cases
    have hu21 : u ^ 2 = 21 := by norm_num at h; omega
    have hlo : u ≤ 5 := by nlinarith
    interval_cases u <;> norm_num at hu21
  · have hcop_q : Nat.Coprime (2 ^ a - 1) q := (Nat.coprime_mul_iff_right.mp (hq ▸ hcop)).2
    obtain ⟨w, hw⟩ := isSquare_of_mul_eq_sq_of_coprime (u := u) hcop_q (by nlinarith)
    obtain ⟨r, hr⟩ := Nat.pow_dvd_pow 2 ha
    rcases (by omega : w % 2 = 0 ∨ w % 2 = 1) with hw0 | hw1
    · obtain ⟨t, rfl⟩ : ∃ t, w = 2 * t := ⟨w / 2, by omega⟩
      have : (2 * t) ^ 2 = 4 * t ^ 2 := by ring
      omega
    · obtain ⟨t, rfl⟩ : ∃ t, w = 2 * t + 1 := ⟨w / 2, by omega⟩
      have : (2 * t + 1) ^ 2 = 4 * (t ^ 2 + t) + 1 := by ring
      omega

private lemma sq_add_one_ne_pow_odd_prime {p x y : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hx : 1 ≤ x) : x ^ 2 + 1 ≠ y ^ p := by
  intro heq
  have ⟨m, hm_eq⟩ := hp_odd
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hm1 : 1 ≤ m := by omega
  have hy_odd : Odd (y : ℤ) := by
    rw [← Int.not_even_iff_odd]; rintro ⟨k, hk⟩
    have h4_yp : (4 : ℤ) ∣ (y : ℤ) ^ p := dvd_trans (by norm_num : (4 : ℤ) ∣ 2 ^ 2)
      (dvd_trans (pow_dvd_pow _ (by omega : 2 ≤ p)) (pow_dvd_pow_of_dvd ⟨k, by linarith⟩ p))
    have hZ0 : (x : ℤ) ^ 2 + 1 = (y : ℤ) ^ p := by exact_mod_cast heq
    have hmod : (((x : ℤ) ^ 2 + 1 : ℤ) : ZMod 4) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr (hZ0.symm ▸ h4_yp)
    push_cast at hmod; generalize (x : ZMod 4) = xm at hmod; revert hmod xm; decide
  have hZ : (x : ℤ) ^ 2 + 1 ^ 2 = (y : ℤ) ^ p := by
    have h1 : (x : ℤ) ^ 2 + 1 = (y : ℤ) ^ p := by exact_mod_cast heq
    linarith
  have hcop_xy : IsCoprime (x : ℤ) (y : ℤ) := ⟨-(x : ℤ), (y : ℤ) ^ (p - 1), by
    have hyp : (y : ℤ) ^ (p - 1) * (y : ℤ) = (y : ℤ) ^ p := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p)]
    linear_combination -hZ + hyp⟩
  obtain ⟨u, v, huv, huv_norm, hv_dvd⟩ :=
    gaussianInt_pow_eq_of_sq_add_sq_eq_pow hp_odd hy_odd hcop_xy hZ
  have hv_sq : v ^ 2 = 1 := by
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hv_dvd) with rfl | rfl <;> norm_num
  set w : ℤ := -v * u
  set δ : ℤ := (-1) ^ m * v
  have hδ_sq : δ ^ 2 = 1 := by
    dsimp only [δ]
    rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul, neg_one_sq, one_pow, one_mul, hv_sq]
  have h1w_pow : (⟨1, w⟩ : GaussianInt) ^ (2 * m + 1) = ⟨δ, -δ * (x : ℤ)⟩ := by
    have hfac : (⟨u, v⟩ : GaussianInt) = ⟨0, v⟩ * ⟨1, w⟩ := by
      ext <;> simp [w]; linear_combination -u * hv_sq
    have hpow_v : (⟨0, v⟩ : GaussianInt) ^ (2 * m + 1) = ⟨0, δ⟩ := by
      rw [gaussianInt_pure_im_pow_two_mul_add_one]; ext <;> simp [δ, pow_succ, pow_mul, hv_sq]
    have hp1 : (⟨0, δ⟩ : GaussianInt) * (⟨1, w⟩ : GaussianInt) ^ (2 * m + 1) = ⟨(x : ℤ), 1⟩ := by
      rw [← hpow_v, ← mul_pow, ← hfac, ← hm_eq, huv]
    have hunit : (⟨0, -δ⟩ : GaussianInt) * ⟨0, δ⟩ = 1 := by ext <;> simp; linear_combination hδ_sq
    calc (⟨1, w⟩ : GaussianInt) ^ (2 * m + 1)
        = (⟨0, -δ⟩ : GaussianInt) *
            ((⟨0, δ⟩ : GaussianInt) * (⟨1, w⟩ : GaussianInt) ^ (2 * m + 1)) := by
          rw [← mul_assoc, hunit, one_mul]
      _ = ⟨δ, -δ * (x : ℤ)⟩ := by rw [hp1]; ext <;> simp
  have hw_ne : w ≠ 0 := fun hw0 ↦ by
    rw [hw0, show (⟨1, 0⟩ : GaussianInt) = 1 from rfl, one_pow] at h1w_pow
    have him0 : (0 : ℤ) = -δ * (x : ℤ) := congrArg Zsqrtd.im h1w_pow
    have hδ_ne : δ ≠ 0 := fun h0 ↦ by rw [h0] at hδ_sq; norm_num at hδ_sq
    have hx0 : (x : ℤ) = 0 := (mul_eq_zero.mp him0.symm).resolve_left (neg_ne_zero.mpr hδ_ne)
    omega
  have hw_even : Even w := by
    obtain ⟨k, hk⟩ := (Int.even_pow.mp (by
      rcases hy_odd with ⟨q, hq⟩; exact ⟨q, by linarith [huv_norm, hv_sq]⟩ : Even (u ^ 2))).1
    exact ⟨-v * k, by rw [show w = -v * u from rfl, hk]; ring⟩
  have hre_sum : δ = 1 - ((p.choose 2 : ℕ) : ℤ) * w ^ 2 +
      ∑ j ∈ Finset.Icc 2 m, (-1) ^ j * ((p.choose (2 * j) : ℕ) : ℤ) * w ^ (2 * j) := by
    have h1 := congrArg Zsqrtd.re h1w_pow
    have hrange : Finset.range (m + 1) = insert 0 (insert 1 (Finset.Icc 2 m)) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    dsimp only at h1
    rw [gaussianInt_one_im_pow_odd_re, ← hm_eq, hrange, Finset.sum_insert (by simp),
      Finset.sum_insert (by simp)] at h1
    simp only [mul_zero, mul_one, pow_zero, pow_one, Nat.choose_zero_right, Nat.cast_one,
      neg_one_mul] at h1; linarith
  have hδ_one : δ = 1 := by
    rcases sq_eq_one_iff.mp hδ_sq with h1 | hneg1
    · exact h1
    · exfalso
      rcases hw_even with ⟨k, hk⟩
      have h4_tail : (4 : ℤ) ∣ ∑ j ∈ Finset.Icc 2 m,
          (-1) ^ j * ((p.choose (2 * j) : ℕ) : ℤ) * w ^ (2 * j) :=
        Finset.dvd_sum fun j hj ↦ dvd_mul_of_dvd_right (by
          have hj2 := (Finset.mem_Icc.mp hj).1; rw [pow_mul]
          exact dvd_trans ⟨k ^ 2, by rw [hk]; ring⟩ (dvd_pow_self _ (by omega))) _
      obtain ⟨q, hq⟩ := h4_tail
      have h4_w2 : (4 : ℤ) ∣ ((p.choose 2 : ℕ) : ℤ) * w ^ 2 :=
        ⟨((p.choose 2 : ℕ) : ℤ) * k ^ 2, by rw [hk]; ring⟩
      obtain ⟨q2, hq2⟩ := h4_w2
      omega
  have heq_main : ((p.choose 2 : ℕ) : ℤ) * w ^ 2 =
      ∑ j ∈ Finset.Icc 2 m, (-1) ^ j * ((p.choose (2 * j) : ℕ) : ℤ) * w ^ (2 * j) := by linarith
  obtain ⟨s, c, hc_odd, hp_sub⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : p - 1 ≠ 0)
  have hs1 : 1 ≤ s := by
    rcases eq_or_ne s 0 with rfl | hs0
    · exfalso; rw [pow_zero, one_mul] at hp_sub; rcases hc_odd with ⟨q, hq⟩; omega
    · omega
  obtain ⟨r, b, hb_odd, hw_abs⟩ := Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.mpr hw_ne)
  have hr1 : 1 ≤ r := by
    rcases eq_or_ne r 0 with rfl | hr0
    · exfalso; rw [pow_zero, one_mul] at hw_abs
      exact (Nat.not_even_iff_odd.mpr (hw_abs ▸ hb_odd)) (Int.natAbs_even.mpr hw_even)
    · omega
  have hrhs_dvd : ((2 ^ (s + 2 * r) : ℕ) : ℤ) ∣
      ∑ j ∈ Finset.Icc 2 m, (-1) ^ j * ((p.choose (2 * j) : ℕ) : ℤ) * w ^ (2 * j) := by
    refine Finset.dvd_sum fun j hj ↦ ?_
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    have hnat_dvd : 2 ^ (s + 2 * r) ∣ p.choose (2 * j) * w.natAbs ^ (2 * j) := by
      rw [hw_abs, mul_pow, ← pow_mul]
      exact dvd_trans (two_pow_dvd_choose_two_mul_mul_two_pow hp_sub hr1 hj2) ⟨b ^ (2 * j), by ring⟩
    have hint_dvd : ((2 ^ (s + 2 * r) : ℕ) : ℤ) ∣
        ((p.choose (2 * j) : ℕ) : ℤ) * (w.natAbs : ℤ) ^ (2 * j) := by exact_mod_cast hnat_dvd
    rw [mul_assoc, show w ^ (2 * j) = (w.natAbs : ℤ) ^ (2 * j) by
      rw [pow_mul, pow_mul, ← Nat.cast_pow, natAbs_sq_eq]]
    exact dvd_mul_of_dvd_right hint_dvd _
  rw [← heq_main] at hrhs_dvd
  have hlhs_nat : 2 ^ (s + 2 * r) ∣ p.choose 2 * w.natAbs ^ 2 := by
    exact_mod_cast (by rwa [Nat.cast_mul, natAbs_sq_eq] :
      ((2 ^ (s + 2 * r) : ℕ) : ℤ) ∣ ((p.choose 2 * w.natAbs ^ 2 : ℕ) : ℤ))
  have hp_choose2 : p.choose 2 = 2 ^ (s - 1) * (p * c) := by
    have h2c : 2 * p.choose 2 = p * (p - 1) := by simpa [mul_comm] using mul_mul_choose_add_two p 0
    have hpow_s : 2 ^ s = 2 * 2 ^ (s - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hs1, pow_succ']
    rw [hp_sub, hpow_s] at h2c
    linarith [show p * (2 * 2 ^ (s - 1) * c) = 2 * (2 ^ (s - 1) * (p * c)) by ring]
  rw [show p.choose 2 * w.natAbs ^ 2 = 2 ^ (s - 1 + 2 * r) * (p * c * b ^ 2) by
      rw [hp_choose2, hw_abs]; ring,
    show 2 ^ (s + 2 * r) = 2 ^ (s - 1 + 2 * r) * 2 by
      rw [← pow_succ, show s - 1 + 2 * r + 1 = s + 2 * r by omega]] at hlhs_nat
  have h2_dvd_odd : 2 ∣ p * c * b ^ 2 :=
    (mul_dvd_mul_iff_left (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _))).mp hlhs_nat
  exact (Nat.not_even_iff_odd.mpr (Odd.mul (Odd.mul hp_odd hc_odd) hb_odd.pow))
    (even_iff_two_dvd.mpr h2_dvd_odd)

end Helpers

public section

/-! ### 2. Lebesgue's Theorem and Elementary Cases of $x^2 + 2^k = y^n$ and $x^2 + 1 = 2 y^3$ -/

namespace Nat

/-- **Lebesgue's impossibility theorem** (1850) over $\mathbb{N}$: for all $x, y, n \in \mathbb{N}$
with $1 \le x$ and $2 \le n$, one has $x^2 + 1 \ne y^n$. -/
theorem sq_add_one_ne_pow {x y n : ℕ} (hx : 1 ≤ x) (hn : 2 ≤ n) : x ^ 2 + 1 ≠ y ^ n := by
  intro heq
  by_cases h2 : 2 ∣ n
  · obtain ⟨m, rfl⟩ := h2
    rw [mul_comm, pow_mul] at heq
    have hlt : x < y ^ m := by by_contra! hle; have := Nat.pow_le_pow_left hle 2; omega
    nlinarith [Nat.pow_le_pow_left hlt 2]
  · let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hp_dvd : p ∣ n := Nat.minFac_dvd n
    have hp_odd : Odd p := hp.eq_two_or_odd'.resolve_left fun hp2 ↦ h2 (hp2 ▸ hp_dvd)
    obtain ⟨q, hnq⟩ := hp_dvd
    rw [hnq, mul_comm, pow_mul] at heq
    exact sq_add_one_ne_pow_odd_prime hp hp_odd hx heq

/-- **Even-exponent classification of $x^2 + 2^k = y^{2 m}$**: for $x, k, y, m \in \mathbb{N}$ with
$1 \le x$, $2 \le m$, and $\gcd(x, 2^k) = 1$, $x^2 + 2^k = y^{2 m}$ holds iff
$(x, k, y, m) = (7, 5, 3, 2)$. -/
theorem sq_add_two_pow_eq_pow_two_mul_iff {x k y m : ℕ} (hx : 1 ≤ x) (hm : 2 ≤ m)
    (hcop : Nat.Coprime x (2 ^ k)) :
    x ^ 2 + 2 ^ k = y ^ (2 * m) ↔ x = 7 ∧ k = 5 ∧ y = 3 ∧ m = 2 := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl, rfl, rfl⟩; norm_num⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · exact absurd h (sq_add_one_ne_pow hx (by omega))
  · have hx_odd : Odd x := by
      rw [← Nat.not_even_iff_odd]; rintro ⟨q, rfl⟩
      have h2_dvd : 2 ∣ Nat.gcd (q + q) (2 ^ k) := Nat.dvd_gcd ⟨q, by ring⟩ (dvd_pow_self 2 hk0)
      rw [hcop.gcd_eq_one] at h2_dvd; omega
    obtain ⟨hy_odd_z, _⟩ := odd_and_coprime_of_sq_add_two_pow_eq_pow hx_odd (by omega) (by omega) h
    have hym_odd : Odd (y ^ m) := (Int.natAbs_odd.mpr hy_odd_z).pow
    rw [mul_comm, pow_mul] at h
    have hlt : x < y ^ m := by
      by_contra! hle; have := Nat.pow_le_pow_left hle 2
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega
    have hfac : (y ^ m - x) * (y ^ m + x) = 2 ^ k := by
      zify [hlt.le]
      linear_combination -((by exact_mod_cast h : (x : ℤ) ^ 2 + 2 ^ k = (y ^ m : ℤ) ^ 2))
    obtain ⟨a, _, ha_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ⟨y ^ m + x, hfac.symm⟩
    obtain ⟨b, _, hb_eq⟩ :=
      (Nat.dvd_prime_pow Nat.prime_two).mp ⟨y ^ m - x, by rw [mul_comm, hfac]⟩
    have ha1 : a = 1 := by
      rcases eq_or_ne a 0 with rfl | ha0
      · exfalso; rcases hx_odd with ⟨qx, hqx⟩; rcases hym_odd with ⟨qy, hqy⟩; omega
      · by_contra ha_ne1
        have ha2 : 2 ≤ a := by omega
        have hb2 : 2 ≤ b := by
          have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega : 2 ^ a < 2 ^ b)
          omega
        have h4_2x : 4 ∣ 2 * x := (show (y ^ m + x) - (y ^ m - x) = 2 * x by omega) ▸
          Nat.dvd_sub (hb_eq ▸ Nat.pow_dvd_pow 2 hb2) (ha_eq ▸ Nat.pow_dvd_pow 2 ha2)
        rcases h4_2x with ⟨q, hq⟩; rcases hx_odd with ⟨r, hr⟩; omega
    subst ha1
    have hbk : 1 + b = k := Nat.pow_right_injective (by decide : 2 ≤ 2)
      (show 2 ^ (1 + b) = 2 ^ k by rw [pow_add, ← ha_eq, ← hb_eq, hfac])
    have hb_ge2 : 2 ≤ b := by by_contra! hb1; interval_cases b <;> omega
    have hym_sub : y ^ m - 1 = 2 ^ (b - 1) := by
      have h2b_split : 2 ^ b = 2 * 2 ^ (b - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ b), pow_succ']
      omega
    have hy2 : 2 ≤ y := by
      rcases y with _ | _ | y'
      · rw [zero_pow (by omega)] at ha_eq; omega
      · simp at ha_eq; omega
      · omega
    have hym_cases : y = 3 ∧ m = 2 ∧ b - 1 = 3 := by
      have hpow_eq : y ^ m = 2 ^ (b - 1) + 1 := by omega
      have hy_odd : Odd y := by
        rw [← Nat.not_even_iff_odd]; intro hy_ev
        have h2y : 2 ∣ y ^ m := (even_iff_two_dvd.mp hy_ev).pow (by omega)
        have h2b : 2 ∣ 2 ^ (b - 1) := dvd_pow_self 2 (by omega)
        have : 2 ∣ 1 := (Nat.dvd_add_right h2b).mp (hpow_eq ▸ h2y)
        omega
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | hm_odd
      · have hyk_ge1 : 1 ≤ y ^ k := Nat.one_le_pow k y (by omega)
        have hfac' : (y ^ k - 1) * (y ^ k + 1) = 2 ^ (b - 1) := by
          zify [hyk_ge1]
          have h2 : (y : ℤ) ^ (k + k) = 2 ^ (b - 1) + 1 := by exact_mod_cast hpow_eq
          rw [pow_add] at h2; ring_nf at h2 ⊢; linarith
        obtain ⟨u, _, hu⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ⟨y ^ k + 1, hfac'.symm⟩
        obtain ⟨v, _, hv⟩ :=
          (Nat.dvd_prime_pow Nat.prime_two).mp ⟨y ^ k - 1, by rw [mul_comm, hfac']⟩
        have hu1 : u = 1 := by
          rcases u with _ | _ | u'
          · exfalso; rcases hy_odd.pow (n := k) with ⟨t, ht⟩; omega
          · rfl
          · exfalso
            have hv2 : 2 ≤ v := by
              have hlt_uv : 2 ^ (u' + 2) < 2 ^ v := by rw [← hu, ← hv]; omega
              have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt_uv
              omega
            have hsub : (y ^ k + 1) - (y ^ k - 1) = 2 := by omega
            have h4_2 : 4 ∣ 2 := hsub ▸ Nat.dvd_sub
              (hv ▸ (show 2 ^ 2 ∣ 2 ^ v from Nat.pow_dvd_pow 2 hv2))
              (hu ▸ (show 2 ^ 2 ∣ 2 ^ (u' + 2) from Nat.pow_dvd_pow 2 (by omega)))
            omega
        subst hu1
        have hyk3 : y ^ k = 3 := by omega
        have hk1 : k = 1 := by
          by_contra hk_ne
          have hk2 : 2 ≤ k := by omega
          have : 4 ≤ y ^ k := le_trans (by norm_num : 4 ≤ 2 ^ 2)
            (le_trans (Nat.pow_le_pow_left hy2 2) (Nat.pow_le_pow_right (by omega) hk2))
          omega
        subst hk1
        have hv2 : v = 2 := Nat.pow_right_injective (by decide : 2 ≤ 2) (by omega : 2 ^ v = 2 ^ 2)
        subst hv2
        have hbr : b - 1 = 3 := Nat.pow_right_injective (by decide : 2 ≤ 2)
          (by rw [← hfac', hu, hv]; norm_num : 2 ^ (b - 1) = 2 ^ 3)
        exact ⟨by simpa using hyk3, by omega, hbr⟩
      · exfalso
        have hgeom : (y - 1) * ∑ j ∈ Finset.range m, y ^ j = 2 ^ (b - 1) := by
          have h1 : (∑ j ∈ Finset.range m, y ^ j) * (y - 1) = y ^ m - 1 := by
            zify [show 1 ≤ y by omega, show 1 ≤ y ^ m from Nat.one_le_pow m y (by omega)]
            exact geom_sum_mul (y : ℤ) m
          rw [mul_comm, h1, hym_sub]
        obtain ⟨s, _, hs⟩ :=
          (Nat.dvd_prime_pow Nat.prime_two).mp ⟨y - 1, by rw [mul_comm, hgeom]⟩
        have hsum_odd : Odd (∑ j ∈ Finset.range m, y ^ j) := by
          have hmod : (∑ j ∈ Finset.range m, y ^ j) % 2 = m % 2 := by
            rw [Finset.sum_nat_mod]
            have h1 : ∀ j ∈ Finset.range m, y ^ j % 2 = 1 := fun j _ ↦
              Nat.odd_iff.mp (hy_odd.pow (n := j))
            rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
          rw [Nat.odd_iff, hmod, ← Nat.odd_iff]; exact hm_odd
        have hs0 : s = 0 := by
          rcases s with _ | s'
          · rfl
          · exfalso; rw [pow_succ'] at hs; rcases hsum_odd with ⟨t, ht⟩; omega
        subst hs0
        have hge3 : 3 ≤ ∑ j ∈ Finset.range m, y ^ j := by
          have h01 : ({0, 1} : Finset ℕ) ⊆ Finset.range m := by
            intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
            rw [Finset.mem_range]; omega
          calc 3 ≤ y ^ 0 + y ^ 1 := by simp only [pow_zero, pow_one]; omega
            _ = ∑ j ∈ ({0, 1} : Finset ℕ), y ^ j := by simp
            _ ≤ ∑ j ∈ Finset.range m, y ^ j := Finset.sum_le_sum_of_subset h01
        omega
    obtain ⟨rfl, rfl, hb_val⟩ := hym_cases
    exact ⟨by omega, by omega, rfl, rfl⟩

/-- **Cubic-exponent classification of $x^2 + 2^k = y^3$**: for $x, k, y \in \mathbb{N}$ with
$1 \le x$ and $\gcd(x, 2^k) = 1$,
$x^2 + 2^k = y^3 \iff (x, k, y) \in \{(5, 1, 3), (11, 2, 5)\}$. -/
theorem sq_add_two_pow_eq_pow_three_iff {x k y : ℕ} (hx : 1 ≤ x)
    (hcop : Nat.Coprime x (2 ^ k)) :
    x ^ 2 + 2 ^ k = y ^ 3 ↔ (x = 5 ∧ k = 1 ∧ y = 3) ∨ (x = 11 ∧ k = 2 ∧ y = 5) := by
  refine ⟨fun h ↦ ?_, by rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> norm_num⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · exact absurd h (sq_add_one_ne_pow hx (by decide))
  have hx_odd : Odd x := by
    rw [← Nat.not_even_iff_odd]; rintro ⟨q, rfl⟩
    have h2_dvd : 2 ∣ Nat.gcd (q + q) (2 ^ k) := Nat.dvd_gcd ⟨q, by ring⟩ (dvd_pow_self 2 hk0)
    rw [hcop.gcd_eq_one] at h2_dvd; omega
  rcases Nat.even_or_odd k with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · have ha1 : 1 ≤ a := by omega
    rw [show a + a = 2 * a by ring] at h
    obtain ⟨u, v, _, hv2, huv_norm, hsum, _, _⟩ :=
      gaussianInt_even_shift_pow_odd (by decide : Odd 3) hx_odd ha1 h
    have htail : ∑ j ∈ Finset.Icc 1 (3 / 2),
        (-1) ^ j * (((3 : ℕ).choose (2 * j + 1) : ℕ) : ℤ) * u ^ (2 * (3 / 2 - j)) * v ^ (2 * j) =
        -v ^ 2 := by simp
    rw [htail, show (2 * (3 / 2) : ℕ) = 2 by decide, hv2] at hsum
    rcases hsum with hpos | hneg
    · exfalso
      have hmod3 : (((3 : ℤ) * u ^ 2 + -(2 : ℤ) ^ (2 * a)) : ZMod 3) = (1 : ZMod 3) := by
        exact_mod_cast congrArg (Int.cast : ℤ → ZMod 3) hpos
      push_cast at hmod3
      rw [_root_.pow_mul, show (2 : ZMod 3) ^ 2 = 1 by decide, one_pow] at hmod3
      generalize (u : ZMod 3) = um at hmod3; revert hmod3 um; decide
    · rcases eq_or_ne a 1 with rfl | ha_ne1
      · have hu_sq : u ^ 2 = 1 := by norm_num at hneg; linarith
        have hy5 : y = 5 :=
          by exact_mod_cast (show (y : ℤ) = 5 by rw [← huv_norm, hu_sq, hv2]; norm_num)
        subst hy5
        exact Or.inr ⟨Nat.pow_left_injective (by decide : 2 ≠ 0) (by omega : x ^ 2 = 11 ^ 2),
          rfl, rfl⟩
      · exfalso
        have hnat_eq : 3 * u.natAbs ^ 2 = 2 ^ (2 * a) - 1 := by
          exact_mod_cast (show ((3 * u.natAbs ^ 2 : ℕ) : ℤ) = ((2 ^ (2 * a) - 1 : ℕ) : ℤ) by
            rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_mul, natAbs_sq_eq]
            push_cast at hneg ⊢; linarith)
        exact not_three_mul_sq_eq_four_pow_sub_one (by omega) hnat_eq
  · rcases (Nat.sq_add_two_pow_odd_eq_pow_iff hx_odd (by decide : 3 ≤ 3)).mp h with
        ⟨rfl, rfl, rfl, -⟩ | ⟨_, _, _, h34⟩
    · exact Or.inl ⟨rfl, rfl, rfl⟩
    · cases h34

/-- **Impossibility of $x^2 + 2^{2 a} = y^p$ for primes $p \equiv 1 \pmod 4$**: for every prime
$p \equiv 1 \pmod 4$ and all $x, a, y \in \mathbb{N}$ with $x$ odd and $1 \le a$,
$x^2 + 2^{2 a} \ne y^p$. -/
theorem sq_add_two_pow_two_mul_ne_pow_of_mod_four_eq_one {p x a y : ℕ} (hp : p.Prime)
    (hp4 : p % 4 = 1) (hx : Odd x) (ha : 1 ≤ a) :
    x ^ 2 + 2 ^ (2 * a) ≠ y ^ p := by
  intro heq
  have hp5 : 5 ≤ p := by have := hp.two_le; omega
  set m : ℕ := p / 2
  have hm_eq : p = 2 * m + 1 := by omega
  obtain ⟨u, v, hu_odd, hv_sq, _, hsum, h4_tail, _⟩ :=
    gaussianInt_even_shift_pow_odd ⟨m, hm_eq⟩ hx ha heq
  set T : ℤ := ∑ j ∈ Finset.Icc 1 m,
    (-1) ^ j * ((p.choose (2 * j + 1) : ℕ) : ℤ) * u ^ (2 * (m - j)) * v ^ (2 * j)
  have hS_one : (p : ℤ) * u ^ (2 * m) + T = 1 := by
    rcases hsum with h1 | hneg1
    · exact h1
    · exfalso
      have h4_u2m : (4 : ℤ) ∣ u ^ (2 * m) - 1 := by
        rw [_root_.pow_mul]
        exact dvd_trans (by norm_num : (4 : ℤ) ∣ 8) (dvd_trans
          (Int.eight_dvd_sq_sub_one_of_odd hu_odd) (by simpa using sub_dvd_pow_sub_pow (u ^ 2) 1 m))
      have h4_pu : (4 : ℤ) ∣ (p : ℤ) * u ^ (2 * m) - 1 := by
        rw [show (p : ℤ) * u ^ (2 * m) - 1 = (p : ℤ) * (u ^ (2 * m) - 1) + ((p : ℤ) - 1) by ring]
        exact dvd_add (dvd_mul_of_dvd_right h4_u2m _) ⟨p / 4, by omega⟩
      obtain ⟨q1, hq1⟩ := h4_pu; obtain ⟨q2, hq2⟩ := (h4_tail : (4 : ℤ) ∣ T)
      have hSn : (p : ℤ) * u ^ (2 * m) + T = -1 := hneg1
      omega
  obtain ⟨s, c, hc_odd, hp_sub⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : p - 1 ≠ 0)
  have hs2 : 2 ≤ s := by
    rcases eq_or_ne s 0 with rfl | hs0
    · exfalso; rw [pow_zero, one_mul] at hp_sub; rcases hc_odd with ⟨qc, hqc⟩; omega
    · rcases eq_or_ne s 1 with rfl | hs1
      · exfalso; rw [pow_one] at hp_sub; rcases hc_odd with ⟨qc, hqc⟩; omega
      · omega
  have hrhs_dvd : ((2 ^ (s + 1) : ℕ) : ℤ) ∣ T := by
    refine Finset.dvd_sum fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hv_2j : v ^ (2 * j) = ((2 ^ (2 * a * j) : ℕ) : ℤ) := by
      rw [_root_.pow_mul, hv_sq, ← _root_.pow_mul]; push_cast; rfl
    have hint_dvd : ((2 ^ (s + 1) : ℕ) : ℤ) ∣
        ((p.choose (2 * j + 1) : ℕ) : ℤ) * ((2 ^ (2 * a * j) : ℕ) : ℤ) := by
      exact_mod_cast two_pow_dvd_choose_two_mul_add_one_mul_two_pow hp_sub ha hj1
    rw [hv_2j]; convert dvd_mul_of_dvd_right hint_dvd ((-1) ^ j * u ^ (2 * (m - j))) using 1; ring
  have hlhs_dvd : ((2 ^ (s + 1) : ℕ) : ℤ) ∣ (p : ℤ) * u ^ (2 * m) - 1 := by
    rw [show (p : ℤ) * u ^ (2 * m) - 1 = -T by linarith [hS_one]]; exact dvd_neg.mpr hrhs_dvd
  have hu_pow_dvd : ((2 ^ (s + 1) : ℕ) : ℤ) ∣ u ^ (2 * m) - 1 := by
    rw [show 2 * m = 2 ^ s * c by omega, _root_.pow_mul]
    have hstep : ((2 ^ (s + 1) : ℕ) : ℤ) ∣ (2 : ℤ) ^ (s + 2) := by
      push_cast; exact pow_dvd_pow (2 : ℤ) (by omega)
    exact dvd_trans hstep (dvd_trans (two_pow_add_two_dvd_pow_two_pow_sub_one hu_odd s (by omega))
      (by simpa using sub_dvd_pow_sub_pow (u ^ (2 ^ s)) 1 c))
  have hp_sub_dvd : ((2 ^ (s + 1) : ℕ) : ℤ) ∣ (p : ℤ) - 1 := by
    rw [show (p : ℤ) - 1 = ((p : ℤ) * u ^ (2 * m) - 1) - (p : ℤ) * (u ^ (2 * m) - 1) by ring]
    exact _root_.dvd_sub hlhs_dvd (dvd_mul_of_dvd_right hu_pow_dvd (p : ℤ))
  have hp_sub_nat : 2 ^ (s + 1) ∣ p - 1 := by
    exact_mod_cast (by rwa [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] :
      ((2 ^ (s + 1) : ℕ) : ℤ) ∣ ((p - 1 : ℕ) : ℤ))
  rw [hp_sub, pow_succ] at hp_sub_nat
  have h2_c : 2 ∣ c :=
    (mul_dvd_mul_iff_left (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos s))).mp hp_sub_nat
  exact (Nat.not_even_iff_odd.mpr hc_odd) (even_iff_two_dvd.mpr h2_c)

/-- **Cubic Pell-power classification**: for all $x, y \in \mathbb{N}$, $x^2 + 1 = 2 y^3$ holds if
and only if $x = 1$ and $y = 1$. -/
theorem sq_add_one_eq_two_mul_pow_three_iff {x y : ℕ} :
    x ^ 2 + 1 = 2 * y ^ 3 ↔ x = 1 ∧ y = 1 :=
  sq_add_one_eq_two_mul_pow_odd_prime_iff Nat.prime_three (by decide)

/-! ### 3. Hypothesis-Sharpness Witnesses and Refutations -/

/-- Sharpness witness for `1 ≤ x` in $x^2 + 2^k = y^n$: $(x, k, y, n) = (0, 0, 1, 3)$ satisfies
$3 \le n$, $\gcd(0, 2^0) = 1$, and $0^2 + 2^0 = 1^3$ outside the positive-integer solution list. -/
theorem exists_sq_add_two_pow_eq_pow_without_pos :
    ∃ x k y n : ℕ, 3 ≤ n ∧ Nat.Coprime x (2 ^ k) ∧ x ^ 2 + 2 ^ k = y ^ n ∧
      ¬ ((x = 5 ∧ k = 1 ∧ y = 3 ∧ n = 3) ∨ (x = 11 ∧ k = 2 ∧ y = 5 ∧ n = 3) ∨
        (x = 7 ∧ k = 5 ∧ y = 3 ∧ n = 4)) :=
  ⟨0, 0, 1, 3, by decide, by decide, by decide, by decide⟩

/-- Refutation showing `1 ≤ x` cannot be dropped in the classification of $x^2 + 2^k = y^n$. -/
theorem not_forall_sq_add_two_pow_eq_pow_without_pos :
    ¬ ∀ x k y n : ℕ, 3 ≤ n → Nat.Coprime x (2 ^ k) → x ^ 2 + 2 ^ k = y ^ n →
      (x = 5 ∧ k = 1 ∧ y = 3 ∧ n = 3) ∨ (x = 11 ∧ k = 2 ∧ y = 5 ∧ n = 3) ∨
        (x = 7 ∧ k = 5 ∧ y = 3 ∧ n = 4) := fun h ↦ by
  obtain ⟨x, k, y, n, hn, hcop, heq, hnot⟩ := exists_sq_add_two_pow_eq_pow_without_pos
  exact hnot (h x k y n hn hcop heq)

/-- Sharpness witness for `Nat.Coprime x (2 ^ k)` in $x^2 + 2^k = y^n$:
$(x, k, y, n) = (2, 2, 2, 3)$ satisfies $1 \le x$, $3 \le n$, and $2^2 + 2^2 = 2^3$ outside the
coprime solution list. -/
theorem exists_sq_add_two_pow_eq_pow_without_coprime :
    ∃ x k y n : ℕ, 1 ≤ x ∧ 3 ≤ n ∧ x ^ 2 + 2 ^ k = y ^ n ∧
      ¬ ((x = 5 ∧ k = 1 ∧ y = 3 ∧ n = 3) ∨ (x = 11 ∧ k = 2 ∧ y = 5 ∧ n = 3) ∨
        (x = 7 ∧ k = 5 ∧ y = 3 ∧ n = 4)) :=
  ⟨2, 2, 2, 3, by decide, by decide, by decide, by decide⟩

/-- Refutation showing `Nat.Coprime x (2 ^ k)` cannot be dropped in the classification of
$x^2 + 2^k = y^n$. -/
theorem not_forall_sq_add_two_pow_eq_pow_without_coprime :
    ¬ ∀ x k y n : ℕ, 1 ≤ x → 3 ≤ n → x ^ 2 + 2 ^ k = y ^ n →
      (x = 5 ∧ k = 1 ∧ y = 3 ∧ n = 3) ∨ (x = 11 ∧ k = 2 ∧ y = 5 ∧ n = 3) ∨
        (x = 7 ∧ k = 5 ∧ y = 3 ∧ n = 4) := fun h ↦ by
  obtain ⟨x, k, y, n, hx, hn, heq, hnot⟩ := exists_sq_add_two_pow_eq_pow_without_coprime
  exact hnot (h x k y n hx hn heq)

/-- Sharpness witness for `3 ≤ n` in $x^2 + 2^k = y^n$: $(x, k, y, n) = (3, 4, 5, 2)$ satisfies
$1 \le x$, $2 \le n$, $\gcd(3, 2^4) = 1$, and $3^2 + 2^4 = 5^2$ outside the $n \ge 3$ list. -/
theorem exists_sq_add_two_pow_eq_pow_without_three_le :
    ∃ x k y n : ℕ, 1 ≤ x ∧ 2 ≤ n ∧ Nat.Coprime x (2 ^ k) ∧ x ^ 2 + 2 ^ k = y ^ n ∧
      ¬ ((x = 5 ∧ k = 1 ∧ y = 3 ∧ n = 3) ∨ (x = 11 ∧ k = 2 ∧ y = 5 ∧ n = 3) ∨
        (x = 7 ∧ k = 5 ∧ y = 3 ∧ n = 4)) :=
  ⟨3, 4, 5, 2, by decide, by decide, by decide, by decide, by decide⟩

/-- Refutation showing `3 ≤ n` cannot be weakened to `2 ≤ n` in the classification of
$x^2 + 2^k = y^n$. -/
theorem not_forall_sq_add_two_pow_eq_pow_without_three_le :
    ¬ ∀ x k y n : ℕ, 1 ≤ x → 2 ≤ n → Nat.Coprime x (2 ^ k) → x ^ 2 + 2 ^ k = y ^ n →
      (x = 5 ∧ k = 1 ∧ y = 3 ∧ n = 3) ∨ (x = 11 ∧ k = 2 ∧ y = 5 ∧ n = 3) ∨
        (x = 7 ∧ k = 5 ∧ y = 3 ∧ n = 4) := fun h ↦ by
  obtain ⟨x, k, y, n, hx, hn, hcop, heq, hnot⟩ := exists_sq_add_two_pow_eq_pow_without_three_le
  exact hnot (h x k y n hx hn hcop heq)

/-- Sharpness witness for `3 ≤ n` in $x^2 + 1 = 2 y^n$: $(x, y, n) = (7, 5, 2)$ satisfies
$2 \le n$ and $7^2 + 1 = 2 \cdot 5^2$ outside the $n \ge 3$ solution list. -/
theorem exists_sq_add_one_eq_two_mul_pow_without_three_le :
    ∃ x y n : ℕ, 2 ≤ n ∧ x ^ 2 + 1 = 2 * y ^ n ∧
      ¬ ((x = 1 ∧ y = 1) ∨ (x = 239 ∧ y = 13 ∧ n = 4)) :=
  ⟨7, 5, 2, by decide, by decide, by decide⟩

/-- Refutation showing `3 ≤ n` cannot be weakened to `2 ≤ n` in the classification of
$x^2 + 1 = 2 y^n$. -/
theorem not_forall_sq_add_one_eq_two_mul_pow_without_three_le :
    ¬ ∀ x y n : ℕ, 2 ≤ n → x ^ 2 + 1 = 2 * y ^ n →
      (x = 1 ∧ y = 1) ∨ (x = 239 ∧ y = 13 ∧ n = 4) := fun h ↦ by
  obtain ⟨x, y, n, hn, heq, hnot⟩ := exists_sq_add_one_eq_two_mul_pow_without_three_le
  exact hnot (h x y n hn heq)

/-! ### 4. Complete Classification Corollaries for $n \ge 3$ -/

/-- **Cohn's odd-shift $2$-power Lebesgue–Nagell theorem for prime exponents $p \ge 5$**
(J. H. E. Cohn 1992, *Arch. Math. (Basel)* 59, 341–344; F. Luca 2002, *Int. J. Math. Math. Sci.*
29, 239–244; Y. Bugeaud, M. Mignotte, and S. Siksek 2006, *Compos. Math.* 142, 31–62, Theorem 1;
proved unconditionally under standard Lean axioms in
`PaperLib.NumberTheory.Diophantine.OddDyadicShift`):
for every prime $p \ge 5$ and all $x, a, y \in \mathbb{N}$ with $x$ odd,
$x^2 + 2^{2 a + 1} \ne y^p$. -/
theorem sq_add_two_pow_two_mul_add_one_ne_pow_of_five_le {p x a y : ℕ} (hp : p.Prime)
    (hp5 : 5 ≤ p) (hx : Odd x) :
    x ^ 2 + 2 ^ (2 * a + 1) ≠ y ^ p :=
  sq_add_two_pow_odd_ne_pow_of_five_le hp hp5 hx

/-- **Even-shift $2$-power Lebesgue–Nagell theorem for primes $p \equiv 3 \pmod 4$, $p \ge 5$**
(S. A. Arif and F. S. Abu Muriefah 2001, *Arab J. Math. Sci.* 7, 1–7, Theorem 1; F. Luca 2002,
*Int. J. Math. Math. Sci.* 29, 239–244; Y. Bugeaud, M. Mignotte, and S. Siksek 2006,
*Compos. Math.* 142, 31–62, Theorem 1; proved via Gaussian-integer factorization and
`LucasSequence.biluHanrotVoutier_defective` in
`PaperLib.NumberTheory.LehmerSequence.BiluHanrotVoutierExt`): for every prime $p \ge 5$ with
$p \equiv 3 \pmod 4$ and all $x, a, y \in \mathbb{N}$ with $x$ odd and $1 \le a$,
$x^2 + 2^{2 a} \ne y^p$. -/
@[megatheorem_corollary]
theorem sq_add_two_pow_two_mul_ne_pow_of_mod_four_eq_three {p x a y : ℕ} (hp : p.Prime)
    (hp5 : 5 ≤ p) (hp4 : p % 4 = 3) (hx : Odd x) (ha : 1 ≤ a) :
    x ^ 2 + 2 ^ (2 * a) ≠ y ^ p := by
  intro heq
  have hp_odd : Odd p := hp.eq_two_or_odd'.resolve_left (by omega)
  obtain ⟨u, v, hu_odd, hv_sq, _, -, -, hpow⟩ :=
    gaussianInt_even_shift_pow_odd hp_odd hx ha heq
  set P : ℤ := 2 * u
  set Q : ℤ := u ^ 2 + v ^ 2
  have hP_ne : P ≠ 0 := by rcases hu_odd with ⟨qu, rfl⟩; omega
  have hQ_eq : Q = u ^ 2 + (2 : ℤ) ^ (2 * a) := by simp only [Q, hv_sq]
  have hQ_odd : Odd Q := by
    have h2_ev : Even ((2 : ℤ) ^ (2 * a)) := Even.pow_of_ne_zero even_two (by omega)
    rw [hQ_eq]
    exact hu_odd.pow.add_even h2_ev
  have hQ_gt1 : 1 < Q.natAbs := by
    have h4 : (4 : ℤ) ≤ (2 : ℤ) ^ (2 * a) := by
      have : (2 : ℕ) ^ 2 ≤ 2 ^ (2 * a) := Nat.pow_le_pow_right (by decide) (by omega)
      exact_mod_cast this
    have hu_sq1 : 1 ≤ u ^ 2 := by
      rcases hu_odd with ⟨qu, rfl⟩
      cases le_or_gt 0 qu <;> nlinarith
    have h5 : 5 ≤ Q := by linarith [hQ_eq]
    omega
  have hcop_u2 : IsCoprime u (2 : ℤ) := Int.isCoprime_two_right.mpr hu_odd
  have hcop_uv2 : IsCoprime u (v ^ 2) := by
    rw [hv_sq]
    exact hcop_u2.pow_right
  have hcop_uQ : IsCoprime u Q := by
    obtain ⟨r, s, hrs⟩ := hcop_uv2
    exact ⟨r - s * u, s, by dsimp only [Q]; linear_combination hrs⟩
  have hcop_PQ : IsCoprime P Q := (Int.isCoprime_two_left.mpr hQ_odd).mul_left hcop_uQ
  have hreg : LucasSequence.IsDeltaRegular P Q :=
    LucasSequence.isDeltaRegular_of_one_lt_natAbs_Q hP_ne hcop_PQ hQ_gt1
  set γ : ℂ := (u : ℂ) + (v : ℂ) * Complex.I
  set δ : ℂ := (u : ℂ) - (v : ℂ) * Complex.I
  have hadd : γ + δ = (P : ℂ) := by dsimp only [γ, δ, P]; push_cast; ring
  have hmul : γ * δ = (Q : ℂ) := by
    dsimp only [γ, δ, Q]; push_cast
    linear_combination -((v : ℂ) ^ 2) * Complex.I_sq
  have hγp : γ ^ p = (x : ℂ) + ((2 : ℤ) ^ a : ℂ) * Complex.I := by
    dsimp only [γ]
    rw [complex_gaussianInt_pow, hpow]
    push_cast; rfl
  have hconj_pow : (⟨u, -v⟩ : GaussianInt) ^ p = ⟨(x : ℤ), -(2 : ℤ) ^ a⟩ := by
    have hstar : (⟨u, -v⟩ : GaussianInt) = star (⟨u, v⟩ : GaussianInt) := by ext <;> simp
    rw [hstar, ← star_pow, hpow]
    ext <;> simp
  have hδp : δ ^ p = (x : ℂ) - ((2 : ℤ) ^ a : ℂ) * Complex.I := by
    have hδ_eq : δ = (u : ℂ) + ((-v : ℤ) : ℂ) * Complex.I := by
      dsimp only [δ]; push_cast; ring
    rw [hδ_eq, complex_gaussianInt_pow, hconj_pow]
    push_cast; ring
  have hsub := sub_mul_cast_lucasSeqInt hadd hmul p
  have hdiff_C : (2 * (v : ℂ) * Complex.I) * (lucasSeqInt P Q p : ℂ) =
      (2 * ((2 : ℤ) ^ a : ℂ) * Complex.I) := by
    calc (2 * (v : ℂ) * Complex.I) * (lucasSeqInt P Q p : ℂ)
        = (γ - δ) * (lucasSeqInt P Q p : ℂ) := by dsimp only [γ, δ]; ring
      _ = γ ^ p - δ ^ p := hsub
      _ = (2 * ((2 : ℤ) ^ a : ℂ) * Complex.I) := by rw [hγp, hδp]; ring
  have h2I_ne : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hv_mul_C : ((v * lucasSeqInt P Q p : ℤ) : ℂ) = (((2 : ℤ) ^ a : ℤ) : ℂ) := by
    push_cast
    apply mul_left_cancel₀ h2I_ne
    linear_combination hdiff_C
  have hv_mul : v * lucasSeqInt P Q p = (2 : ℤ) ^ a := Int.cast_injective hv_mul_C
  have hmul_sq : (2 : ℤ) ^ (2 * a) * lucasSeqInt P Q p ^ 2 = (2 : ℤ) ^ (2 * a) * 1 := by
    calc (2 : ℤ) ^ (2 * a) * lucasSeqInt P Q p ^ 2
        = (v * lucasSeqInt P Q p) ^ 2 := by rw [← hv_sq]; ring
      _ = ((2 : ℤ) ^ a) ^ 2 := by rw [hv_mul]
      _ = (2 : ℤ) ^ (2 * a) * 1 := by rw [← pow_mul, mul_comm a 2, mul_one]
  have hL_sq : lucasSeqInt P Q p ^ 2 = 1 :=
    mul_left_cancel₀ (pow_ne_zero (2 * a) two_ne_zero) hmul_sq
  have hL_pm1 : lucasSeqInt P Q p = 1 ∨ lucasSeqInt P Q p = -1 := sq_eq_one_iff.mp hL_sq
  have hdef : LucasSequence.IsDefective P Q p := by
    rw [LucasSequence.isDefective_iff]
    rintro ⟨ℓ, hprim⟩
    obtain ⟨hℓ_prime, hℓ_dvd, -⟩ := isLucasPrimitiveDivisor_iff.mp hprim
    have hℓ_dvd1 : (ℓ : ℤ) ∣ 1 := by
      rcases hL_pm1 with h1 | hneg1
      · rwa [h1] at hℓ_dvd
      · exact dvd_neg.mp (hneg1 ▸ hℓ_dvd)
    have hℓ_nat : ℓ ∣ 1 := by exact_mod_cast hℓ_dvd1
    exact hℓ_prime.ne_one (Nat.dvd_one.mp hℓ_nat)
  have hspor := LucasSequence.biluHanrotVoutier_defective hreg hp5 (by omega) hdef
  rw [LucasSequence.isSporadicDefective_iff] at hspor
  rcases hspor with ⟨rfl, _⟩ | ⟨rfl, h7⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
      ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · omega
  · rcases h7 with ⟨hP1, _⟩ | ⟨hP1, _⟩ <;>
      · have hP_abs : P.natAbs = 1 := by omega
        have h2_P : 2 ∣ P.natAbs := ⟨u.natAbs, by dsimp only [P]; rw [Int.natAbs_mul]; norm_num⟩
        omega
  all_goals omega

/-- **Ljunggren's quartic Pell-power theorem**: for all $x, y \in \mathbb{N}$, if
$x^2 + 1 = 2 y^4$, then either $(x, y) = (1, 1)$ or $(x, y) = (239, 13)$. -/
theorem sq_add_one_eq_two_mul_pow_four_cases {x y : ℕ} (h : x ^ 2 + 1 = 2 * y ^ 4) :
    (x = 1 ∧ y = 1) ∨ (x = 239 ∧ y = 13) :=
  ljunggren_sq_add_one_eq_two_mul_pow_four h

/-- **Størmer–Bennett–Skinner odd-prime Pell-power theorem**: for every prime $p \ge 5$ and all
$x, y \in \mathbb{N}$, if $x^2 + 1 = 2 y^p$, then $x = 1$ and $y = 1$. -/
theorem sq_add_one_eq_two_mul_pow_prime_of_five_le {p x y : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (h : x ^ 2 + 1 = 2 * y ^ p) :
    x = 1 ∧ y = 1 :=
  sq_add_one_eq_two_mul_pow_odd_prime hp (hp.odd_of_ne_two (by omega)) h

private lemma eq_and_eq_one_of_pow_eq_prime {y q p : ℕ} (hp : p.Prime) (h : y ^ q = p) :
    y = p ∧ q = 1 := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp only [pow_zero] at h; exact absurd h.symm hp.ne_one
  · rcases eq_or_ne q 1 with rfl | hq1
    · exact ⟨by simpa using h, rfl⟩
    · exfalso
      have hy2 : 2 ≤ y := by
        rcases y with _ | _ | y'
        · rw [zero_pow hq0] at h; exact (hp.ne_zero h.symm).elim
        · simp only [zero_add, _root_.one_pow] at h; exact (hp.ne_one h.symm).elim
        · omega
      have hyp : y = p :=
        (hp.eq_one_or_self_of_dvd y (h ▸ dvd_pow_self y hq0)).resolve_left (by omega)
      subst hyp
      have hlt : y ^ 1 < y ^ q := Nat.pow_lt_pow_right (by omega) (by omega)
      rw [pow_one, h] at hlt; omega

private lemma exists_prime_five_le_dvd {n : ℕ} (hn : 3 ≤ n) (h2 : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n) :
    ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ n := by
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ n := Nat.minFac_dvd n
  have hp_ne2 : p ≠ 2 := fun hp2 ↦ h2 (hp2 ▸ hp_dvd)
  have hp_ne3 : p ≠ 3 := fun hp3 ↦ h3 (hp3 ▸ hp_dvd)
  have hp5 : 5 ≤ p := by
    have hp2 := hp.two_le
    by_contra! hlt
    interval_cases p
    exacts [hp_ne2 rfl, hp_ne3 rfl, absurd hp (by decide)]
  exact ⟨p, hp, hp5, hp_dvd⟩

private lemma eq_one_of_pow_eq_one_pos {y q : ℕ} (hq : 1 ≤ q) (h : y ^ q = 1) : y = 1 := by
  rcases y with _ | _ | y'
  · rw [zero_pow (by omega)] at h; omega
  · rfl
  · have hlt := Nat.one_lt_pow (by omega : q ≠ 0) (by omega : 1 < y' + 2)
    rw [h] at hlt; omega

/-- Complete iff classification of even-shift $2$-power Lebesgue–Nagell equations
$x^2 + 2^{2 a} = y^n$ for odd $x$, $1 \le a$, and $3 \le n$: the sole solution is
$(x, a, y, n) = (11, 1, 5, 3)$. -/
@[megatheorem_corollary]
theorem sq_add_two_pow_two_mul_eq_pow_iff {x a y n : ℕ} (hx : Odd x) (ha : 1 ≤ a) (hn : 3 ≤ n) :
    x ^ 2 + 2 ^ (2 * a) = y ^ n ↔ x = 11 ∧ a = 1 ∧ y = 5 ∧ n = 3 := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl, rfl, rfl⟩; norm_num⟩
  have hcop : Nat.Coprime x (2 ^ (2 * a)) := hx.coprime_two_right.pow_right (2 * a)
  by_cases h2 : 2 ∣ n
  · obtain ⟨m, rfl⟩ := h2
    obtain ⟨_, hk, _, _⟩ := (sq_add_two_pow_eq_pow_two_mul_iff hx.pos (by omega) hcop).mp h
    omega
  · by_cases h3 : 3 ∣ n
    · obtain ⟨q, rfl⟩ := h3
      rw [mul_comm 3 q, _root_.pow_mul y q 3] at h
      rcases (sq_add_two_pow_eq_pow_three_iff hx.pos hcop).mp h with ⟨_, hk, _⟩ | ⟨rfl, hk, hyq⟩
      · omega
      · obtain ⟨rfl, rfl⟩ := eq_and_eq_one_of_pow_eq_prime (by decide : Nat.Prime 5) hyq
        exact ⟨rfl, by omega, rfl, rfl⟩
    · obtain ⟨p, hp, hp5, q, hnq⟩ := exists_prime_five_le_dvd hn h2 h3
      rw [hnq, mul_comm p q, _root_.pow_mul y q p] at h
      have hp_odd : Odd p := hp.eq_two_or_odd'.resolve_left (by omega)
      have hp_mod4 : p % 4 = 1 ∨ p % 4 = 3 := by rcases hp_odd with ⟨t, ht⟩; omega
      rcases hp_mod4 with hp1 | hp3
      · exact absurd h (sq_add_two_pow_two_mul_ne_pow_of_mod_four_eq_one hp hp1 hx ha)
      · exact absurd h (sq_add_two_pow_two_mul_ne_pow_of_mod_four_eq_three hp hp5 hp3 hx ha)

/-- Complete case classification of $x^2 + 2^k = y^n$ over $\mathbb{N}$ for $1 \le x$, $3 \le n$,
and $\gcd(x, 2^k) = 1$: if $x^2 + 2^k = y^n$, then
$(x, k, y, n) \in \{(5, 1, 3, 3), (11, 2, 5, 3), (7, 5, 3, 4)\}$. -/
@[megatheorem_corollary]
theorem sq_add_two_pow_eq_pow_cases {x k y n : ℕ} (hx : 1 ≤ x) (hn : 3 ≤ n)
    (hcop : Nat.Coprime x (2 ^ k)) (h : x ^ 2 + 2 ^ k = y ^ n) :
    (x = 5 ∧ k = 1 ∧ y = 3 ∧ n = 3) ∨ (x = 11 ∧ k = 2 ∧ y = 5 ∧ n = 3) ∨
      (x = 7 ∧ k = 5 ∧ y = 3 ∧ n = 4) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · exact absurd h (sq_add_one_ne_pow hx (by omega))
  have hx_odd : Odd x := by
    rw [← Nat.not_even_iff_odd]; rintro ⟨q, rfl⟩
    have h2_dvd : 2 ∣ Nat.gcd (q + q) (2 ^ k) := Nat.dvd_gcd ⟨q, by ring⟩ (dvd_pow_self 2 hk0)
    rw [hcop.gcd_eq_one] at h2_dvd; omega
  rcases Nat.even_or_odd k with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · rw [show a + a = 2 * a by ring] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ :=
      (sq_add_two_pow_two_mul_eq_pow_iff hx_odd (by omega) hn).mp h
    exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
  · by_cases h2 : 2 ∣ n
    · obtain ⟨m, rfl⟩ := h2
      obtain ⟨rfl, hk, rfl, rfl⟩ :=
        (sq_add_two_pow_eq_pow_two_mul_iff hx (by omega) hcop).mp h
      exact Or.inr (Or.inr ⟨rfl, hk, rfl, rfl⟩)
    · by_cases h3 : 3 ∣ n
      · obtain ⟨q, rfl⟩ := h3
        rw [mul_comm 3 q, _root_.pow_mul y q 3] at h
        rcases (sq_add_two_pow_eq_pow_three_iff hx hcop).mp h with ⟨rfl, hk, hyq⟩ | ⟨_, hk, _⟩
        · obtain ⟨rfl, rfl⟩ := eq_and_eq_one_of_pow_eq_prime Nat.prime_three hyq
          exact Or.inl ⟨rfl, hk, rfl, rfl⟩
        · omega
      · obtain ⟨p, hp, hp5, q, hnq⟩ := exists_prime_five_le_dvd hn h2 h3
        rw [hnq, mul_comm p q, _root_.pow_mul y q p] at h
        exact absurd h (sq_add_two_pow_two_mul_add_one_ne_pow_of_five_le hp hp5 hx_odd)

/-- Complete case classification of $x^2 + 1 = 2 y^n$ over $\mathbb{N}$ for $3 \le n$: if
$x^2 + 1 = 2 y^n$, then either $(x, y) = (1, 1)$ or $(x, y, n) = (239, 13, 4)$. -/
theorem sq_add_one_eq_two_mul_pow_cases {x y n : ℕ} (hn : 3 ≤ n)
    (h : x ^ 2 + 1 = 2 * y ^ n) :
    (x = 1 ∧ y = 1) ∨ (x = 239 ∧ y = 13 ∧ n = 4) := by
  by_cases h4 : 4 ∣ n
  · obtain ⟨q, rfl⟩ := h4
    have hq1 : 1 ≤ q := by omega
    rw [mul_comm 4 q, _root_.pow_mul y q 4] at h
    rcases sq_add_one_eq_two_mul_pow_four_cases h with ⟨rfl, hy1⟩ | ⟨rfl, hy13⟩
    · exact Or.inl ⟨rfl, eq_one_of_pow_eq_one_pos hq1 hy1⟩
    · obtain ⟨rfl, rfl⟩ := eq_and_eq_one_of_pow_eq_prime (by decide : Nat.Prime 13) hy13
      exact Or.inr ⟨rfl, rfl, rfl⟩
  · obtain ⟨k, m, hm_odd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
    have hm_ne1 : m ≠ 1 := fun hm1 ↦ h4 <| by
      subst hm1; rw [mul_one] at hn
      have hk2 : 2 ≤ k := by by_contra! hlt; interval_cases k <;> omega
      exact dvd_trans (by decide : 4 ∣ 2 ^ 2) (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hk2) 1)
    let p := m.minFac
    have hp : p.Prime := Nat.minFac_prime hm_ne1
    have hp_m : p ∣ m := Nat.minFac_dvd m
    have hp_ne2 : p ≠ 2 := fun hp2 ↦ hm_odd.not_two_dvd_nat (hp2 ▸ hp_m)
    obtain ⟨q, hnq⟩ : p ∣ 2 ^ k * m := dvd_mul_of_dvd_right hp_m _
    have hq1 : 1 ≤ q := by rcases eq_or_ne q 0 with rfl | _ <;> omega
    rw [hnq, mul_comm p q, _root_.pow_mul y q p] at h
    have hyq1 : x = 1 ∧ y ^ q = 1 := by
      rcases eq_or_ne p 3 with hp3 | hp_ne3
      · rw [hp3] at h; exact sq_add_one_eq_two_mul_pow_three_iff.mp h
      · have hp5 : 5 ≤ p := by
          have hp2 := hp.two_le
          by_contra! hlt
          interval_cases p
          exacts [hp_ne2 rfl, hp_ne3 rfl, absurd hp (by decide)]
        exact sq_add_one_eq_two_mul_pow_prime_of_five_le hp hp5 h
    exact Or.inl ⟨hyq1.1, eq_one_of_pow_eq_one_pos hq1 hyq1.2⟩

/-- Complete iff classification of $x^2 + 2^k = y^n$ over $\mathbb{N}$ for $1 \le x$, $3 \le n$,
and $\gcd(x, 2^k) = 1$. -/
@[megatheorem_corollary]
theorem sq_add_two_pow_eq_pow_iff {x k y n : ℕ} (hx : 1 ≤ x) (hn : 3 ≤ n)
    (hcop : Nat.Coprime x (2 ^ k)) :
    x ^ 2 + 2 ^ k = y ^ n ↔
      (x = 5 ∧ k = 1 ∧ y = 3 ∧ n = 3) ∨ (x = 11 ∧ k = 2 ∧ y = 5 ∧ n = 3) ∨
        (x = 7 ∧ k = 5 ∧ y = 3 ∧ n = 4) :=
  ⟨sq_add_two_pow_eq_pow_cases hx hn hcop,
    by rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩) <;> norm_num⟩

/-- Complete iff classification of $x^2 + 1 = 2 y^n$ over $\mathbb{N}$ for $3 \le n$. -/
theorem sq_add_one_eq_two_mul_pow_iff {x y n : ℕ} (hn : 3 ≤ n) :
    x ^ 2 + 1 = 2 * y ^ n ↔ (x = 1 ∧ y = 1) ∨ (x = 239 ∧ y = 13 ∧ n = 4) :=
  ⟨sq_add_one_eq_two_mul_pow_cases hn, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> norm_num⟩

end Nat

namespace Int

/-- Complete iff classification of $x^2 + 2^k = y^n$ over $\mathbb{Z}$ for $x \ne 0$, $0 \le y$,
$3 \le n$, and $\gcd(x, 2^k) = 1$. -/
@[megatheorem_corollary]
theorem sq_add_two_pow_eq_pow_iff {x y : ℤ} {k n : ℕ} (hx : x ≠ 0) (hy : 0 ≤ y)
    (hn : 3 ≤ n) (hcop : IsCoprime x ((2 : ℤ) ^ k)) :
    x ^ 2 + (2 : ℤ) ^ k = y ^ n ↔
      (|x| = 5 ∧ k = 1 ∧ y = 3 ∧ n = 3) ∨ (|x| = 11 ∧ k = 2 ∧ y = 5 ∧ n = 3) ∨
        (|x| = 7 ∧ k = 5 ∧ y = 3 ∧ n = 4) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hcop_nat : Nat.Coprime x.natAbs (2 ^ k) :=
      by simpa using Int.isCoprime_iff_nat_coprime.mp (show IsCoprime x ((2 ^ k : ℕ) : ℤ) by simpa)
    have hnat : x.natAbs ^ 2 + 2 ^ k = y.natAbs ^ n := by
      exact_mod_cast (show ((x.natAbs ^ 2 + 2 ^ k : ℕ) : ℤ) = ((y.natAbs ^ n : ℕ) : ℤ) by
        rw [Nat.cast_add, natAbs_sq_eq, Nat.cast_pow, Nat.cast_pow, Int.natAbs_of_nonneg hy]
        simpa using h)
    rcases (Nat.sq_add_two_pow_eq_pow_iff (Int.natAbs_pos.mpr hx) hn hcop_nat).mp hnat with
      ⟨hx5, rfl, hy3, rfl⟩ | ⟨hx11, rfl, hy5, rfl⟩ | ⟨hx7, rfl, hy3, rfl⟩
    · exact Or.inl ⟨abs_eq_of_natAbs_eq hx5, rfl,
        by rw [← Int.natAbs_of_nonneg hy, hy3]; rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨abs_eq_of_natAbs_eq hx11, rfl,
        by rw [← Int.natAbs_of_nonneg hy, hy5]; rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨abs_eq_of_natAbs_eq hx7, rfl,
        by rw [← Int.natAbs_of_nonneg hy, hy3]; rfl, rfl⟩)
  · rintro (⟨hx, rfl, rfl, rfl⟩ | ⟨hx, rfl, rfl, rfl⟩ | ⟨hx, rfl, rfl, rfl⟩) <;>
      (rw [← sq_abs, hx]; norm_num)

/-- Complete iff classification of $x^2 + 1 = 2 y^n$ over $\mathbb{Z}$ for $0 \le y$ and
$3 \le n$. -/
theorem sq_add_one_eq_two_mul_pow_iff {x y : ℤ} {n : ℕ} (hy : 0 ≤ y) (hn : 3 ≤ n) :
    x ^ 2 + 1 = 2 * y ^ n ↔
      (|x| = 1 ∧ y = 1) ∨ (|x| = 239 ∧ y = 13 ∧ n = 4) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hnat : x.natAbs ^ 2 + 1 = 2 * y.natAbs ^ n := by
      exact_mod_cast (show ((x.natAbs ^ 2 + 1 : ℕ) : ℤ) = ((2 * y.natAbs ^ n : ℕ) : ℤ) by
        rw [Nat.cast_add, natAbs_sq_eq, Nat.cast_one, Nat.cast_mul, Nat.cast_pow,
          Int.natAbs_of_nonneg hy]
        simpa using h)
    rcases (Nat.sq_add_one_eq_two_mul_pow_iff hn).mp hnat with ⟨hx1, hy1⟩ | ⟨hx239, hy13, rfl⟩
    · exact Or.inl ⟨abs_eq_of_natAbs_eq hx1, by rw [← Int.natAbs_of_nonneg hy, hy1]; rfl⟩
    · exact Or.inr ⟨abs_eq_of_natAbs_eq hx239, by rw [← Int.natAbs_of_nonneg hy, hy13]; rfl, rfl⟩
  · rintro (⟨hx, rfl⟩ | ⟨hx, rfl, rfl⟩) <;> (rw [← sq_abs, hx]; norm_num)

end Int
