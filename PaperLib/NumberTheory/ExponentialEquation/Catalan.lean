module

public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.ExponentialEquation.NagellLjunggren

import PaperLib.NumberTheory.Diophantine.ConsecutivePowers
import PaperLib.NumberTheory.ExponentialEquation.RepunitDivisibility
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Catalan's Equation, Mihăilescu's Theorem, and Even-Exponent Nagell–Ljunggren

This module formalizes:

1. **Mihăilescu's theorem (2004)** (`Nat.mihailescu_catalan`): canonical missing-pillar
   `megatheorem` asserting that $(X, Y, m, n) = (3, 2, 2, 3)$ is the unique solution to
   Catalan's equation $X^m = Y^n + 1$ in natural numbers $X, Y, m, n > 1$.
2. **`@[megatheorem_corollary]` consequences**: bidirectional natural-number forms
   (`Nat.mihailescu_catalan_iff`, `Nat.mihailescu_catalan_sub_iff`), signed integer form
   (`Int.catalan_sub_eq_one_iff`), symmetric difference forms (`Nat.abs_pow_sub_pow_eq_one_iff`,
   `Int.abs_pow_sub_pow_eq_one_iff`).
3. **Even-exponent Nagell–Ljunggren under standard Lean axioms**: for $m > 2$ with $m \ne 4$,
   `Nat.nagellLjunggren_even_of_ne_four` follows from the odd-length results
   `Nat.nagellLjunggren_sq_of_odd`, `Nat.nagellLjunggren_even_of_odd` and the quartic obstruction
   `Nat.pow_four_add_one_ne_two_mul_sq`.
4. **Unconditional base cases (under standard Lean axioms)**: equal-exponent impossibility
   (`Nat.pow_sub_pow_ne_one_of_eq`, `Int.abs_pow_sub_pow_ne_one_of_eq`), both-even-exponent
   impossibility (`Int.pow_sub_pow_ne_one_of_even`, `Int.abs_pow_sub_pow_ne_one_of_even`), and
   base-$2$ classifications (`Nat.two_pow_ne_pow_add_one`, `Nat.pow_sub_two_pow_eq_one_iff`,
   `Nat.abs_two_pow_sub_pow_eq_one_iff_gt`) built directly on
   `PaperLib.NumberTheory.Diophantine.ConsecutivePowers`.
5. **Sharpness witnesses (under standard Lean axioms)**: explicit arithmetic witnesses showing
   that none of the strict inequalities $m > 1$, $n > 1$, $X > 1$, $Y > 1$ can be relaxed
   (`Nat.catalan_sharpness_exp_one_left`, `Nat.catalan_sharpness_exp_one_right`,
   `Nat.catalan_sharpness_base_one_zero`).

## Main declarations

- `Nat.mihailescu_catalan`: canonical `megatheorem` for Catalan's equation.
- `Nat.mihailescu_catalan_iff`, `Nat.mihailescu_catalan_sub_iff`,
  `Nat.abs_pow_sub_pow_eq_one_iff`, `Int.catalan_sub_eq_one_iff`,
  `Int.abs_pow_sub_pow_eq_one_iff`: `@[megatheorem_corollary]` consequences.
- `Nat.nagellLjunggren_even_of_ne_four`: even-exponent classification for $m \ne 4$
  under standard Lean axioms.
- `Nat.pow_sub_pow_ne_one_of_eq`, `Int.abs_pow_sub_pow_ne_one_of_eq`,
  `Int.pow_sub_pow_ne_one_of_even`, `Int.abs_pow_sub_pow_ne_one_of_even`,
  `Nat.two_pow_ne_pow_add_one`, `Nat.pow_sub_two_pow_eq_one_iff`,
  `Nat.abs_two_pow_sub_pow_eq_one_iff_gt`: unconditional base cases under standard Lean axioms.
- `Nat.catalan_sharpness_exp_one_left`, `Nat.catalan_sharpness_exp_one_right`,
  `Nat.catalan_sharpness_base_one_zero`: hypothesis-sharpness witnesses in Lean with standard
  axioms.

## References

* Maohua Le, Gökhan Soydan, *On the Ternary Purely Exponential Diophantine Equation
  $(ak)^x+(bk)^y=((a+b)k)^z$ with Prime Powers $a$ and $b$*, arXiv:2308.12094 (2023) (source
  licensed under CC0 1.0).
-/

@[expose] public section

namespace Nat

/-! ### 1. Mihăilescu's Theorem (Canonical Megatheorem Pillar) -/

/-- **Mihăilescu's theorem (2004)** (Catalan's conjecture): the unique solution to
$X^m = Y^n + 1$ in natural numbers $X, Y, m, n > 1$ is $(X, Y, m, n) = (3, 2, 2, 3)$.
Reference: P. Mihăilescu, *J. Reine Angew. Math.* **572** (2004), 167–195;
R. Schoof, *Catalan's Conjecture*, Springer, 2008. -/
megatheorem mihailescu_catalan {X Y m n : ℕ} (hX : 1 < X) (hY : 1 < Y) (hm : 1 < m) (hn : 1 < n)
    (heq : X ^ m = Y ^ n + 1) : X = 3 ∧ Y = 2 ∧ m = 2 ∧ n = 3

/-! ### 2. `@[megatheorem_corollary]` Consequences -/

section Corollaries

/-- Bidirectional natural-number form of Mihăilescu's theorem: for $X, Y, m, n > 1$,
$X^m = Y^n + 1$ if and only if $(X, Y, m, n) = (3, 2, 2, 3)$. -/
@[megatheorem_corollary]
theorem mihailescu_catalan_iff {X Y m n : ℕ} (hX : 1 < X) (hY : 1 < Y) (hm : 1 < m) (hn : 1 < n) :
    X ^ m = Y ^ n + 1 ↔ X = 3 ∧ Y = 2 ∧ m = 2 ∧ n = 3 :=
  ⟨mihailescu_catalan hX hY hm hn, by rintro ⟨rfl, rfl, rfl, rfl⟩; decide⟩

/-- Bidirectional natural-number subtraction form of Mihăilescu's theorem: for $X, Y, m, n > 1$,
$X^m - Y^n = 1$ if and only if $(X, Y, m, n) = (3, 2, 2, 3)$. -/
@[megatheorem_corollary]
theorem mihailescu_catalan_sub_iff {X Y m n : ℕ} (hX : 1 < X) (hY : 1 < Y) (hm : 1 < m)
    (hn : 1 < n) :
    X ^ m - Y ^ n = 1 ↔ X = 3 ∧ Y = 2 ∧ m = 2 ∧ n = 3 := by
  constructor
  · intro heq
    have hY1 : 1 ≤ Y ^ n := Nat.one_le_pow n Y (by omega)
    exact mihailescu_catalan hX hY hm hn (by omega)
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    decide

/-- Symmetric natural-number form of Mihăilescu's theorem: for $X, Y, m, n > 1$,
$|X^m - Y^n| = 1$ if and only if $(X, Y, m, n) \in \{(3, 2, 2, 3), (2, 3, 3, 2)\}$. -/
@[megatheorem_corollary]
theorem abs_pow_sub_pow_eq_one_iff {X Y m n : ℕ} (hX : 1 < X) (hY : 1 < Y) (hm : 1 < m)
    (hn : 1 < n) :
    Int.natAbs ((X : ℤ) ^ m - (Y : ℤ) ^ n) = 1 ↔
      (X = 3 ∧ Y = 2 ∧ m = 2 ∧ n = 3) ∨ (X = 2 ∧ Y = 3 ∧ m = 3 ∧ n = 2) := by
  constructor
  · intro heq
    rw [Int.natAbs_eq_iff] at heq
    push_cast at heq
    rcases heq with hpos | hneg
    · left
      have heqN : X ^ m = Y ^ n + 1 := by
        exact_mod_cast (by linarith : (X : ℤ) ^ m = (Y : ℤ) ^ n + 1)
      exact mihailescu_catalan hX hY hm hn heqN
    · right
      have heqN : Y ^ n = X ^ m + 1 := by
        exact_mod_cast (by linarith : (Y : ℤ) ^ n = (X : ℤ) ^ m + 1)
      obtain ⟨rfl, rfl, rfl, rfl⟩ := mihailescu_catalan hY hX hn hm heqN
      exact ⟨rfl, rfl, rfl, rfl⟩
  · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩) <;> decide

@[megatheorem_corollary]
private lemma int_catalan_sub_eq_one_aux {X Y : ℤ} {m n : ℕ} (hX : 1 < |X|) (hY : 1 < |Y|)
    (hm : 1 < m) (hn : 1 < n) (heq : X ^ m - Y ^ n = 1) :
    (X = 3 ∨ X = -3) ∧ Y = 2 ∧ m = 2 ∧ n = 3 := by
  set a : ℕ := X.natAbs
  set b : ℕ := Y.natAbs
  have ha : 1 < a := by
    rw [← Int.ofNat_lt, ← Int.abs_eq_natAbs]
    exact hX
  have hb : 1 < b := by
    rw [← Int.ofNat_lt, ← Int.abs_eq_natAbs]
    exact hY
  have ham4 : (4 : ℤ) ≤ (a : ℤ) ^ m := by
    have h4 : 2 ^ 2 ≤ a ^ m :=
      le_trans (Nat.pow_le_pow_right (by decide) hm) (Nat.pow_le_pow_left ha m)
    exact_mod_cast h4
  have hbn4 : (4 : ℤ) ≤ (b : ℤ) ^ n := by
    have h4 : 2 ^ 2 ≤ b ^ n :=
      le_trans (Nat.pow_le_pow_right (by decide) hn) (Nat.pow_le_pow_left hb n)
    exact_mod_cast h4
  have sign_pow : ∀ (z : ℤ) (k : ℕ), z ^ k = (z.natAbs : ℤ) ^ k ∨
      (z < 0 ∧ Odd k ∧ z ^ k = -((z.natAbs : ℤ) ^ k)) := by
    intro z k
    rcases lt_or_ge z 0 with hz | hz
    · have hzn : z = -(z.natAbs : ℤ) := by
        rw [Int.ofNat_natAbs_of_nonpos hz.le, neg_neg]
      rcases Nat.even_or_odd k with hk | hk
      · left; nth_rw 1 [hzn]; exact hk.neg_pow (z.natAbs : ℤ)
      · right; refine ⟨hz, hk, ?_⟩; nth_rw 1 [hzn]; exact hk.neg_pow (z.natAbs : ℤ)
    · left; rw [Int.natAbs_of_nonneg hz]
  rcases sign_pow X m with hXm | ⟨hX_neg, hm_odd, hXm⟩ <;>
    rcases sign_pow Y n with hYn | ⟨hY_neg, hn_odd, hYn⟩
  · have heqN : a ^ m = b ^ n + 1 := by
      have : (a : ℤ) ^ m = (b : ℤ) ^ n + 1 := by linarith
      exact_mod_cast this
    obtain ⟨ha3, hb2, hm2, hn3⟩ := mihailescu_catalan ha hb hm hn heqN
    subst hm2; subst hn3
    have hX_abs : |X| = 3 := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast ha3
    have hY_abs : |Y| = 2 := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast hb2
    have hY2 : Y = 2 := by
      rcases (abs_eq (by decide : (0 : ℤ) ≤ 2)).mp hY_abs with h2 | h2
      · exact h2
      · subst h2; norm_num at hYn
    exact ⟨(abs_eq (by decide : (0 : ℤ) ≤ 3)).mp hX_abs, hY2, rfl, rfl⟩
  · rw [hXm, hYn] at heq; linarith
  · rw [hXm, hYn] at heq; linarith
  · have heqN : b ^ n = a ^ m + 1 := by
      have : (b : ℤ) ^ n = (a : ℤ) ^ m + 1 := by linarith
      exact_mod_cast this
    obtain ⟨hb3, ha2, hn2, hm3⟩ := mihailescu_catalan hb ha hn hm heqN
    rw [hn2] at hn_odd
    exact absurd hn_odd (by decide)

/-- Signed integer form of Mihăilescu's theorem: for $X, Y \in \mathbb{Z}$ with $|X|, |Y| > 1$
and $m, n \in \mathbb{N}$ with $m, n > 1$, $X^m - Y^n = 1$ if and only if
$(X, Y, m, n) \in \{(3, 2, 2, 3), (-3, 2, 2, 3)\}$. -/
@[megatheorem_corollary]
theorem _root_.Int.catalan_sub_eq_one_iff {X Y : ℤ} {m n : ℕ} (hX : 1 < |X|) (hY : 1 < |Y|)
    (hm : 1 < m) (hn : 1 < n) :
    X ^ m - Y ^ n = 1 ↔ (X = 3 ∨ X = -3) ∧ Y = 2 ∧ m = 2 ∧ n = 3 := by
  constructor
  · exact int_catalan_sub_eq_one_aux hX hY hm hn
  · rintro ⟨rfl | rfl, rfl, rfl, rfl⟩ <;> norm_num

/-- Signed symmetric integer form of Mihăilescu's theorem: for $X, Y \in \mathbb{Z}$ with
$|X|, |Y| > 1$ and $m, n > 1$, $|X^m - Y^n| = 1$ if and only if $(X, Y, m, n)$ is one of
$(3, 2, 2, 3)$, $(-3, 2, 2, 3)$, $(2, 3, 3, 2)$, or $(2, -3, 3, 2)$. -/
@[megatheorem_corollary]
theorem _root_.Int.abs_pow_sub_pow_eq_one_iff {X Y : ℤ} {m n : ℕ} (hX : 1 < |X|) (hY : 1 < |Y|)
    (hm : 1 < m) (hn : 1 < n) :
    |X ^ m - Y ^ n| = 1 ↔
      (X = 3 ∧ Y = 2 ∧ m = 2 ∧ n = 3) ∨ (X = -3 ∧ Y = 2 ∧ m = 2 ∧ n = 3) ∨
      (X = 2 ∧ Y = 3 ∧ m = 3 ∧ n = 2) ∨ (X = 2 ∧ Y = -3 ∧ m = 3 ∧ n = 2) := by
  constructor
  · intro heq
    rcases (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp heq with hpos | hneg
    · obtain ⟨rfl | rfl, rfl, rfl, rfl⟩ := int_catalan_sub_eq_one_aux hX hY hm hn hpos
      · exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    · have hrev : Y ^ n - X ^ m = 1 := by linarith
      obtain ⟨rfl | rfl, rfl, rfl, rfl⟩ := int_catalan_sub_eq_one_aux hY hX hn hm hrev
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))
  · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩) <;> norm_num

end Corollaries

/-! ### 3. Even-Exponent Nagell–Ljunggren (under standard Lean axioms) -/

section NagellLjunggren

private lemma coprime_sq_mul_eq_sq {u v w : ℕ} (hcop : u.Coprime v) (hmul : u * v = w ^ 2) :
    ∃ a b : ℕ, u = a ^ 2 ∧ v = b ^ 2 := by
  obtain ⟨a, ha⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.gcd_eq_one) hmul
  obtain ⟨b, hb⟩ :=
    exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.symm.gcd_eq_one) (mul_comm u v ▸ hmul)
  exact ⟨a, b, ha, hb⟩

/-- **Even-exponent Nagell–Ljunggren theorem for $m > 2$, $m \ne 4$**: for integers $X > 1$,
$Y > 1$, $m > 2$ with $m \ne 4$, and even $n > 1$, $(X^m - 1)/(X - 1) = Y^n$ if and only if
$(X, Y, m, n) = (3, 11, 5, 2)$. -/
theorem nagellLjunggren_even_of_ne_four {X Y m n : ℕ} (hX : 1 < X) (hY : 1 < Y) (hm : 2 < m)
    (hm4 : m ≠ 4) (hn : 1 < n) (heven : 2 ∣ n) :
    (X ^ m - 1) / (X - 1) = Y ^ n ↔ X = 3 ∧ Y = 11 ∧ m = 5 ∧ n = 2 := by
  constructor
  · intro heq
    rcases Nat.even_or_odd m with hm_ev | hm_odd
    · exfalso
      obtain ⟨k, rfl⟩ := even_iff_two_dvd.mp hm_ev
      have hk3 : 3 ≤ k := by omega
      obtain ⟨t, rfl⟩ := heven
      have ht1 : 0 < t := by omega
      set Y₁ : ℕ := Y ^ t
      have hY₁_gt : 1 < Y₁ := Nat.one_lt_pow ht1.ne' hY
      have hfac : ((X ^ k - 1) / (X - 1)) * (X ^ k + 1) = Y₁ ^ 2 := by
        have h1 : (X ^ (2 * k) - 1) / (X - 1) = ((X ^ k - 1) / (X - 1)) * (X ^ k + 1) := by
          apply Nat.mul_left_cancel (Nat.sub_pos_of_lt hX)
          have hmul1 : (X - 1) * ((X ^ (2 * k) - 1) / (X - 1)) = X ^ (2 * k) - 1 :=
            Nat.mul_pow_sub_one_div hX (2 * k)
          have hmul2 : (X - 1) * ((X ^ k - 1) / (X - 1)) = X ^ k - 1 :=
            Nat.mul_pow_sub_one_div hX k
          rw [hmul1, ← mul_assoc, hmul2]
          zify [Nat.one_le_pow k X (by omega), Nat.one_le_pow (2 * k) X (by omega)]
          rw [mul_comm 2 k, pow_mul]
          ring
        rw [← h1, heq, ← pow_mul, mul_comm 2 t]
      set Rk := (X ^ k - 1) / (X - 1)
      have hRk_dvd : Rk ∣ X ^ k - 1 :=
        ⟨X - 1, by rw [mul_comm]; exact (Nat.mul_pow_sub_one_div hX k).symm⟩
      have hgcd_dvd : Nat.gcd Rk (X ^ k + 1) ∣ 2 := by
        have h1 : Nat.gcd Rk (X ^ k + 1) ∣ X ^ k - 1 := dvd_trans (Nat.gcd_dvd_left _ _) hRk_dvd
        have h2 : Nat.gcd Rk (X ^ k + 1) ∣ X ^ k + 1 := Nat.gcd_dvd_right _ _
        have hsub := Nat.dvd_sub h2 h1
        have hXk_pos : 1 ≤ X ^ k := Nat.one_le_pow k X (by omega)
        rwa [show (X ^ k + 1) - (X ^ k - 1) = 2 by omega] at hsub
      rcases (Nat.dvd_prime Nat.prime_two).mp hgcd_dvd with hg1 | hg2
      · obtain ⟨a, b, ha, hb⟩ := coprime_sq_mul_eq_sq hg1 hfac
        -- For even k the second factor is one above a positive square. For odd k
        -- the first factor forces X = 3 and k = 5, so the second is 244.
        obtain ⟨u, hl, hu⟩ : ∃ u : ℕ, u ^ 2 < X ^ k + 1 ∧ X ^ k + 1 < (u + 1) ^ 2 := by
          rcases Nat.even_or_odd k with hk | hk
          · obtain ⟨j, hj⟩ := even_iff_two_dvd.mp hk
            rw [hj, mul_comm 2 j, pow_mul]
            refine ⟨X ^ j, Nat.lt_succ_self _, ?_⟩
            have hpos : 1 ≤ X ^ j := Nat.one_le_pow j X (by omega)
            nlinarith only [hpos]
          · have ha_gt : 1 < a := by
              have hRk_gt : 1 < Rk := Nat.one_lt_pow_sub_one_div hX (by omega)
              have ha2 : 1 < a ^ 2 := ha ▸ hRk_gt
              nlinarith
            obtain ⟨hx, _, hk5⟩ := (nagellLjunggren_sq_of_odd hX ha_gt hk3 hk).mp ha
            rw [hx, hk5]
            exact ⟨15, by decide, by decide⟩
        rw [hb] at hl hu
        rcases lt_or_ge u b with h | h
        · exact hu.not_ge (Nat.pow_le_pow_left h 2)
        · exact hl.not_ge (Nat.pow_le_pow_left h 2)
      · have h2_add : 2 ∣ X ^ k + 1 := hg2 ▸ Nat.gcd_dvd_right _ _
        have h2_Rk : 2 ∣ Rk := hg2 ▸ Nat.gcd_dvd_left _ _
        have hX_odd : Odd X := by
          by_contra hnot
          have hX_ev : Even X := Nat.not_odd_iff_even.mp hnot
          have hXk_ev : Even (X ^ k) := hX_ev.pow_of_ne_zero (by omega)
          have hXk1_odd : Odd (X ^ k + 1) := hXk_ev.add_one
          exact Nat.not_even_iff_odd.mpr hXk1_odd (even_iff_two_dvd.mpr h2_add)
        have hk_ev : 2 ∣ k := by
          have hX1 : X ≡ 1 [MOD 2] := by obtain ⟨u, rfl⟩ := hX_odd; rw [Nat.ModEq]; omega
          have hmod := Nat.pow_sub_one_div_modEq_of_modEq_one hX hX1 k
          exact Nat.modEq_zero_iff_dvd.mp (hmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr h2_Rk))
        have hcop_half : Nat.Coprime (Rk / 2) ((X ^ k + 1) / 2) := by
          have hg := Nat.gcd_mul_left 2 (Rk / 2) ((X ^ k + 1) / 2)
          rw [Nat.mul_div_cancel' h2_Rk, Nat.mul_div_cancel' h2_add, hg2] at hg
          exact Nat.mul_left_cancel (by decide : 0 < 2) (by simpa using hg.symm)
        have h2_Y1 : 2 ∣ Y₁ := by
          have h4_Y1 : 2 ^ 2 ∣ Y₁ ^ 2 := by
            rw [← hfac]
            exact Nat.mul_dvd_mul h2_Rk h2_add
          exact Nat.prime_two.dvd_of_dvd_pow (dvd_trans (by decide : 2 ∣ 2 ^ 2) h4_Y1)
        have hfac_half : (Rk / 2) * ((X ^ k + 1) / 2) = (Y₁ / 2) ^ 2 := by
          apply Nat.mul_left_cancel (by decide : 0 < 4)
          calc
            4 * ((Rk / 2) * ((X ^ k + 1) / 2)) = (2 * (Rk / 2)) * (2 * ((X ^ k + 1) / 2)) := by
              ring
            _ = Rk * (X ^ k + 1) := by rw [Nat.mul_div_cancel' h2_Rk, Nat.mul_div_cancel' h2_add]
            _ = Y₁ ^ 2 := hfac
            _ = (2 * (Y₁ / 2)) ^ 2 := by rw [Nat.mul_div_cancel' h2_Y1]
            _ = 4 * (Y₁ / 2) ^ 2 := by ring
        obtain ⟨a, b, ha, hb⟩ := coprime_sq_mul_eq_sq hcop_half hfac_half
        have hRk_2a : Rk = 2 * a ^ 2 := by rw [← ha, Nat.mul_div_cancel' h2_Rk]
        have hadd_2b : X ^ k + 1 = 2 * b ^ 2 := by rw [← hb, Nat.mul_div_cancel' h2_add]
        by_cases hk4 : 4 ∣ k
        · obtain ⟨r, rfl⟩ := hk4
          have hr_pos : 0 < r := by omega
          have hXr_gt : 1 < X ^ r := Nat.one_lt_pow hr_pos.ne' hX
          have heq4 : (X ^ r) ^ 4 + 1 = 2 * b ^ 2 := by
            rw [← pow_mul, mul_comm r 4]
            exact hadd_2b
          exact pow_four_add_one_ne_two_mul_sq hXr_gt heq4
        · obtain ⟨j, hj⟩ := hk_ev
          have hj_odd : Odd j := Nat.not_even_iff_odd.mp fun ⟨u, hu⟩ ↦ hk4 ⟨u, by omega⟩
          have hj_gt2 : 2 < j := by
            by_contra hle
            have hj1 : j = 1 := by obtain ⟨u, rfl⟩ := hj_odd; omega
            omega
          have hfac_j : ((X ^ j - 1) / (X - 1)) * (X ^ j + 1) = 2 * a ^ 2 := by
            have h1 : (X ^ (2 * j) - 1) / (X - 1) = ((X ^ j - 1) / (X - 1)) * (X ^ j + 1) := by
              apply Nat.mul_left_cancel (Nat.sub_pos_of_lt hX)
              have hmul1 : (X - 1) * ((X ^ (2 * j) - 1) / (X - 1)) = X ^ (2 * j) - 1 :=
                Nat.mul_pow_sub_one_div hX (2 * j)
              have hmul2 : (X - 1) * ((X ^ j - 1) / (X - 1)) = X ^ j - 1 :=
                Nat.mul_pow_sub_one_div hX j
              rw [hmul1, ← mul_assoc, hmul2]
              zify [Nat.one_le_pow j X (by omega), Nat.one_le_pow (2 * j) X (by omega)]
              rw [mul_comm 2 j, pow_mul]
              ring
            rw [← hj] at h1
            rw [← h1]
            exact hRk_2a
          set Rj := (X ^ j - 1) / (X - 1)
          have hRj_odd : Odd Rj := Nat.odd_pow_sub_one_div_of_odd hX hj_odd
          have hXj_add_even : 2 ∣ X ^ j + 1 := by
            have hXj_odd : Odd (X ^ j) := hX_odd.pow
            obtain ⟨u, hu⟩ := hXj_odd
            exact ⟨u + 1, by omega⟩
          have hRj_dvd : Rj ∣ X ^ j - 1 :=
            ⟨X - 1, by rw [mul_comm]; exact (Nat.mul_pow_sub_one_div hX j).symm⟩
          have hcop_j : Nat.Coprime Rj ((X ^ j + 1) / 2) := by
            have hg2_j : Nat.gcd Rj (X ^ j + 1) ∣ 2 := by
              have h1 := dvd_trans (Nat.gcd_dvd_left Rj (X ^ j + 1)) hRj_dvd
              have h2 := Nat.gcd_dvd_right Rj (X ^ j + 1)
              have hsub := Nat.dvd_sub h2 h1
              have hXj_pos : 1 ≤ X ^ j := Nat.one_le_pow j X (by omega)
              rwa [show (X ^ j + 1) - (X ^ j - 1) = 2 by omega] at hsub
            have hg_odd : Odd (Nat.gcd Rj (X ^ j + 1)) := hRj_odd.of_dvd_nat (Nat.gcd_dvd_left _ _)
            have hg1_j : Nat.gcd Rj (X ^ j + 1) = 1 := by
              rcases (Nat.dvd_prime Nat.prime_two).mp hg2_j with h1 | h2
              · exact h1
              · exact absurd (h2 ▸ even_two) (Nat.not_even_iff_odd.mpr hg_odd)
            exact (Nat.coprime_iff_gcd_eq_one.mpr hg1_j).coprime_dvd_right
              (Nat.div_dvd_of_dvd hXj_add_even)
          have hfac_j_half : Rj * ((X ^ j + 1) / 2) = a ^ 2 := by
            apply Nat.mul_left_cancel (by decide : 0 < 2)
            calc
              2 * (Rj * ((X ^ j + 1) / 2)) = Rj * (2 * ((X ^ j + 1) / 2)) := by ring
              _ = Rj * (X ^ j + 1) := by rw [Nat.mul_div_cancel' hXj_add_even]
              _ = 2 * a ^ 2 := hfac_j
          obtain ⟨c, d, hc, hd⟩ := coprime_sq_mul_eq_sq hcop_j hfac_j_half
          have hc_gt1 : 1 < c := by
            have hRj_gt1 : 1 < Rj := Nat.one_lt_pow_sub_one_div hX (by omega)
            have hc2 : 1 < c ^ 2 := hc ▸ hRj_gt1
            nlinarith
          obtain ⟨rfl, rfl, rfl, _⟩ :=
            (nagellLjunggren_even_of_odd hX hc_gt1 hj_gt2 (by decide : 1 < 2) (by decide)
              hj_odd).mp hc
          have hd_eq : 2 * d ^ 2 = 3 ^ 5 + 1 := by
            rw [← hd, Nat.mul_div_cancel' hXj_add_even]
          have hd_le : d ≤ 11 := by nlinarith
          interval_cases d <;> norm_num at hd_eq
    · exact (nagellLjunggren_even_of_odd hX hY hm hn heven hm_odd).mp heq
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    decide

end NagellLjunggren

/-! ### 4. Unconditional Base Cases (under standard Lean axioms) -/

section BaseCases

private lemma three_le_pow_sub_pow_of_lt {u v m : ℕ} (hu : 1 ≤ u) (huv : u < v) (hm : 2 ≤ m) :
    3 ≤ v ^ m - u ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  clear hm
  induction k with
  | zero =>
    simp only [zero_add]
    have hmul : (v - u) * (v + u) = v ^ 2 - u ^ 2 := by
      zify [huv.le, Nat.pow_le_pow_left huv.le 2]
      ring
    have hvu1 : 1 ≤ v - u := by omega
    have hvu3 : 3 ≤ v + u := by omega
    have hprod : 1 * 3 ≤ (v - u) * (v + u) := Nat.mul_le_mul hvu1 hvu3
    omega
  | succ k ih =>
    have hpow_le : u ^ (k + 2) ≤ v ^ (k + 2) := Nat.pow_le_pow_left huv.le _
    have hpow1_le : u ^ (k + 1 + 2) ≤ v ^ (k + 1 + 2) := Nat.pow_le_pow_left huv.le _
    have hstep : v ^ (k + 2) - u ^ (k + 2) ≤ v ^ (k + 1 + 2) - u ^ (k + 1 + 2) := by
      zify [hpow_le, hpow1_le]
      have h1 : (v : ℤ) ^ (k + 1 + 2) - (u : ℤ) ^ (k + 1 + 2) =
          (v : ℤ) * ((v : ℤ) ^ (k + 2) - (u : ℤ) ^ (k + 2)) +
            ((v : ℤ) - u) * (u : ℤ) ^ (k + 2) := by
        ring
      have h2 : (1 : ℤ) ≤ v := by omega
      have h3 : (0 : ℤ) ≤ (v : ℤ) - u := by omega
      have h4 : (0 : ℤ) ≤ (u : ℤ) ^ (k + 2) := by positivity
      have h5 : (0 : ℤ) ≤ (v : ℤ) ^ (k + 2) - (u : ℤ) ^ (k + 2) := by
        have hleZ : (u : ℤ) ^ (k + 2) ≤ (v : ℤ) ^ (k + 2) := by exact_mod_cast hpow_le
        omega
      nlinarith
    omega

/-- Unconditional equal-exponent Catalan impossibility over $\mathbb{N}$: for $Y \ge 1$ and
$m \ge 2$, $X^m - Y^m \ne 1$. -/
theorem pow_sub_pow_ne_one_of_eq {X Y m : ℕ} (hY : 1 ≤ Y) (hm : 2 ≤ m) :
    X ^ m - Y ^ m ≠ 1 := by
  intro heq
  have hXY : Y < X := by
    by_contra! hle
    have hpow : X ^ m ≤ Y ^ m := Nat.pow_le_pow_left hle m
    omega
  have h3 := three_le_pow_sub_pow_of_lt hY hXY hm
  omega

/-- Unconditional equal-exponent Catalan impossibility over $\mathbb{Z}$: for nonzero integers
$X, Y \in \mathbb{Z}$ and $m \ge 2$, $|X^m - Y^m| \ne 1$. -/
theorem _root_.Int.abs_pow_sub_pow_ne_one_of_eq {X Y : ℤ} {m : ℕ} (hX : X ≠ 0) (hY : Y ≠ 0)
    (hm : 2 ≤ m) : |X ^ m - Y ^ m| ≠ 1 := by
  intro heq
  rcases eq_or_ne |X| |Y| with h_abs | h_ne
  · have hpow_abs : |X ^ m| = |Y ^ m| := by rw [abs_pow, abs_pow, h_abs]
    rcases abs_eq_abs.mp hpow_abs with h1 | h1
    · rw [h1, sub_self, abs_zero] at heq; norm_num at heq
    · have h2 : X ^ m - Y ^ m = -(2 * Y ^ m) := by linarith
      rw [h2, abs_neg, abs_mul, abs_two, abs_pow] at heq
      have h1_le : (1 : ℤ) ≤ |Y| ^ m := one_le_pow₀ (Int.one_le_abs hY)
      omega
  · have ha : 1 ≤ X.natAbs := Int.natAbs_pos.mpr hX
    have hb : 1 ≤ Y.natAbs := Int.natAbs_pos.mpr hY
    have hne : X.natAbs ≠ Y.natAbs := fun h ↦
      h_ne (by simpa only [Int.abs_eq_natAbs] using congrArg (Nat.cast (R := ℤ)) h)
    have hgap : ∀ u v : ℕ, 1 ≤ u → 1 ≤ v → u < v → 3 ≤ v ^ m - u ^ m :=
      fun u v hu _ huv ↦ three_le_pow_sub_pow_of_lt hu huv hm
    have hnatAbs_ge : 2 ≤ (X ^ m - Y ^ m).natAbs := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hg := hgap X.natAbs Y.natAbs ha hb hlt
        have hpow_lt : X.natAbs ^ m < Y.natAbs ^ m := Nat.pow_lt_pow_left hlt (by omega)
        have htri : (Y.natAbs : ℤ) ^ m - (X.natAbs : ℤ) ^ m ≤ |X ^ m - Y ^ m| := by
          rw [← Int.abs_eq_natAbs X, ← Int.abs_eq_natAbs Y, ← abs_pow, ← abs_pow]
          calc
            |Y ^ m| - |X ^ m| ≤ |Y ^ m - X ^ m| := abs_sub_abs_le_abs_sub _ _
            _ = |X ^ m - Y ^ m| := abs_sub_comm _ _
        have htriZ : ((Y.natAbs ^ m - X.natAbs ^ m : ℕ) : ℤ) ≤ ((X ^ m - Y ^ m).natAbs : ℤ) := by
          rw [Nat.cast_sub hpow_lt.le, Nat.cast_pow, Nat.cast_pow,
            ← Int.abs_eq_natAbs (X ^ m - Y ^ m)]
          exact htri
        have htriN : Y.natAbs ^ m - X.natAbs ^ m ≤ (X ^ m - Y ^ m).natAbs := by exact_mod_cast htriZ
        omega
      · have hg := hgap Y.natAbs X.natAbs hb ha hgt
        have hpow_lt : Y.natAbs ^ m < X.natAbs ^ m := Nat.pow_lt_pow_left hgt (by omega)
        have htri : (X.natAbs : ℤ) ^ m - (Y.natAbs : ℤ) ^ m ≤ |X ^ m - Y ^ m| := by
          rw [← Int.abs_eq_natAbs X, ← Int.abs_eq_natAbs Y, ← abs_pow, ← abs_pow]
          exact abs_sub_abs_le_abs_sub _ _
        have htriZ : ((X.natAbs ^ m - Y.natAbs ^ m : ℕ) : ℤ) ≤ ((X ^ m - Y ^ m).natAbs : ℤ) := by
          rw [Nat.cast_sub hpow_lt.le, Nat.cast_pow, Nat.cast_pow,
            ← Int.abs_eq_natAbs (X ^ m - Y ^ m)]
          exact htri
        have htriN : X.natAbs ^ m - Y.natAbs ^ m ≤ (X ^ m - Y ^ m).natAbs := by exact_mod_cast htriZ
        omega
    rw [Int.abs_eq_natAbs] at heq
    have : (X ^ m - Y ^ m).natAbs = 1 := by exact_mod_cast heq
    omega

/-- Unconditional both-even-exponent Catalan impossibility over $\mathbb{Z}$: for $X, Y \in
\mathbb{Z}$ with $Y \ne 0$ and positive even exponents $m, n$, $X^m - Y^n \ne 1$. -/
theorem _root_.Int.pow_sub_pow_ne_one_of_even {X Y : ℤ} {m n : ℕ} (hm_pos : 0 < m)
    (hn_pos : 0 < n) (hm : 2 ∣ m) (hn : 2 ∣ n) (hY : Y ≠ 0) : X ^ m - Y ^ n ≠ 1 := by
  intro heq
  obtain ⟨a, ha⟩ := hm
  obtain ⟨b, hb⟩ := hn
  have ha_pos : 0 < a := by omega
  have hb_pos : 0 < b := by omega
  set U : ℤ := X ^ a
  set V : ℤ := Y ^ b
  have hV_ne : V ≠ 0 := pow_ne_zero b hY
  have hU : X ^ m = U ^ 2 := by rw [ha, mul_comm 2 a, pow_mul]
  have hV : Y ^ n = V ^ 2 := by rw [hb, mul_comm 2 b, pow_mul]
  have hdiff : (U - V) * (U + V) = 1 := by
    calc
      (U - V) * (U + V) = U ^ 2 - V ^ 2 := by ring
      _ = X ^ m - Y ^ n := by rw [← hU, ← hV]
      _ = 1 := heq
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdiff with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hV_ne (by linarith)
  · exact hV_ne (by linarith)

/-- Unconditional symmetric both-even-exponent Catalan impossibility over $\mathbb{Z}$: for nonzero
$X, Y \in \mathbb{Z}$ and positive even exponents $m, n$, $|X^m - Y^n| \ne 1$. -/
theorem _root_.Int.abs_pow_sub_pow_ne_one_of_even {X Y : ℤ} {m n : ℕ} (hm_pos : 0 < m)
    (hn_pos : 0 < n) (hm : 2 ∣ m) (hn : 2 ∣ n) (hX : X ≠ 0) (hY : Y ≠ 0) :
    |X ^ m - Y ^ n| ≠ 1 := by
  intro heq
  rcases (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp heq with hpos | hneg
  · exact Int.pow_sub_pow_ne_one_of_even hm_pos hn_pos hm hn hY hpos
  · exact Int.pow_sub_pow_ne_one_of_even hn_pos hm_pos hn hm hX (by linarith)

/-- Unconditional base-$2$ Catalan impossibility ($2^u = Y^v + 1$): for $Y > 1$ and $v > 1$,
$2^u \ne Y^v + 1$. -/
theorem two_pow_ne_pow_add_one {u Y v : ℕ} (hY : 1 < Y) (hv : 1 < v) : 2 ^ u ≠ Y ^ v + 1 :=
  (Nat.pow_add_one_ne_two_pow hY hv).symm

/-- Unconditional base-$2$ Catalan classification ($Y^v - 2^u = 1$): for $Y > 1$ and $v > 1$,
$Y^v - 2^u = 1$ if and only if $(u, Y, v) = (3, 3, 2)$. -/
theorem pow_sub_two_pow_eq_one_iff {u Y v : ℕ} (hY : 1 < Y) (hv : 1 < v) :
    Y ^ v - 2 ^ u = 1 ↔ u = 3 ∧ Y = 3 ∧ v = 2 := by
  have h1 : 1 ≤ Y ^ v := Nat.one_le_pow v Y (by omega)
  have h2 : 1 ≤ 2 ^ u := Nat.one_le_two_pow
  rw [show (Y ^ v - 2 ^ u = 1 ↔ Y ^ v - 1 = 2 ^ u) by omega,
    Nat.pow_sub_one_eq_two_pow_iff hY hv]
  tauto

/-- Unconditional symmetric base-$2$ Catalan classification ($|2^u - Y^v| = 1$): for $Y > 1$ and
$v > 1$, $|2^u - Y^v| = 1$ if and only if $(u, Y, v) = (3, 3, 2)$. -/
theorem abs_two_pow_sub_pow_eq_one_iff_gt {u Y v : ℕ} (hY : 1 < Y) (hv : 1 < v) :
    Int.natAbs ((2 ^ u : ℤ) - Y ^ v) = 1 ↔ u = 3 ∧ Y = 3 ∧ v = 2 :=
  Nat.abs_two_pow_sub_pow_eq_one_iff hY hv

end BaseCases

/-! ### 5. Hypothesis-Sharpness Witnesses (under standard Lean axioms) -/

section SharpnessWitnesses

/-- Sharpness of $m > 1$ in `Nat.mihailescu_catalan`: $9^1 = 2^3 + 1$. -/
theorem catalan_sharpness_exp_one_left :
    9 ^ 1 = 2 ^ 3 + 1 ∧ 1 < 9 ∧ 1 < 2 ∧ 1 < 3 ∧ (9, 2, 1, 3) ≠ (3, 2, 2, 3) := by
  decide

/-- Sharpness of $n > 1$ in `Nat.mihailescu_catalan`: $3^2 = 8^1 + 1$. -/
theorem catalan_sharpness_exp_one_right :
    3 ^ 2 = 8 ^ 1 + 1 ∧ 1 < 3 ∧ 1 < 8 ∧ 1 < 2 ∧ (3, 8, 2, 1) ≠ (3, 2, 2, 3) := by
  decide

/-- Sharpness of $X, Y > 1$ in `Nat.mihailescu_catalan`: $1^2 - 0^2 = 1$. -/
theorem catalan_sharpness_base_one_zero :
    1 ^ 2 - 0 ^ 2 = 1 ∧ 1 < 2 ∧ (1, 0, 2, 2) ≠ (3, 2, 2, 3) := by
  decide

end SharpnessWitnesses

end Nat

end
