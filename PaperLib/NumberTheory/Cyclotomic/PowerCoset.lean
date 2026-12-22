/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Cyclotomic.Coset

import TauCeti.Data.ZMod.Units

/-!
# Cyclotomic Cosets of $1 + p^i$ Modulo $p^m - 1$ and Minimal Polynomial Degrees

Building directly on `ZMod.cyclotomicCoset` in `PaperLib.NumberTheory.Cyclotomic.Coset` and
`Nat.coprime_pow_sub_one` / `ZMod.orderOf_unitOfCoprime_pow_sub_one` in `TauCeti`, this module
develops the multiplicative order of $p$ modulo $p^m - 1$, minimal-periodicity and reflection
criteria for cyclotomic cosets, exact sizes and disjointness of the quadratic-exponent
cyclotomic cosets $C_{p, p^m - 1}(1 + p^i)$, and degree formulas for minimal polynomials of
$\alpha^{1 + |F|^i}$ over finite fields, proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Order of $p$ modulo $p^m - 1$**: for $p \ge 2$ and $m \ge 1$, `p ^ m - 1` is nonzero
   (`NeZero`) and `orderOf (p : ZMod (p ^ m - 1)) = m`.
2. **Minimal-periodicity and reflection criteria**: any $\gamma \in \mathbb{Z}/n\mathbb{Z}$ whose
   $l$-power orbit closes at minimal positive step $d$ satisfies
   `#(ZMod.cyclotomicCoset n l γ) = d` (without requiring `l.Coprime n`); when `l.Coprime n`,
   stabilization at step $k \le \mathrm{ord}(l \bmod n)$ is invariant under
   $k \mapsto \mathrm{ord}(l \bmod n) - k$, yielding reflection invariance of
   $a (p^k - 1) \equiv 0 \pmod{p^m - 1}$.
3. **Exact sizes of $C_{p, p^m - 1}(1 + p^i)$**: for $p \ge 2$:
   - odd $m = 2 t + 1$ with $i \le t$: $|C_{p, p^{2t+1}-1}(1 + p^i)| = 2 t + 1$;
   - even $m = 2 t + 2$ with $i \le t$: $|C_{p, p^{2t+2}-1}(1 + p^i)| = 2 t + 2$;
   - even half-exponent $m = 2 t + 2$ with $i = t + 1$: $|C_{p, p^{2t+2}-1}(1 + p^{t+1})| = t + 1$.
4. **Non-membership and pairwise disjointness**: $1 + p^i \notin C_{p, p^m - 1}(1)$ (for
   $1 \le i < m$ when $p \ge 2$, and for all $0 \le i < m$ when $p \ge 3$), and the cosets
   $C_{p, p^m - 1}(1 + p^i)$ are pairwise disjoint for $0 \le i_1 < i_2 \le \lfloor m / 2 \rfloor$.
5. **Minimal polynomial degrees**: for a primitive $(|F|^m - 1)$-th root of unity $\alpha$ in an
   algebraic extension $E/F$ of a finite field $F$, `minpoly F (α ^ (1 + |F| ^ i))` has degree
   $2 t + 1$, $2 t + 2$, or $t + 1$ according to parity and whether $i \le t$ or $i = t + 1$.

## Main results

- `Nat.pow_sub_one_pos`, `Nat.neZero_pow_sub_one`, `ZMod.orderOf_natCast_pow_sub_one`,
  `ZMod.natCast_pow_eq_one_pow_sub_one`: positivity and exact order of $p$ modulo $p^m - 1$.
- `ZMod.cyclotomicCoset_eq_image_range_of_minimal`, `ZMod.card_cyclotomicCoset_eq_of_minimal`,
  `ZMod.card_cyclotomicCoset_eq_of_mul_pow_sub_one_eq_zero`,
  `ZMod.mul_pow_eq_self_iff_mul_pow_sub_eq_self`, `ZMod.mul_pow_sub_one_eq_zero_iff_sub`,
  `ZMod.modEq_zero_mul_pow_sub_one_iff_sub`: minimal-periodicity and reflection criteria for
  cyclotomic cosets.
- `ZMod.card_cyclotomicCoset_one_add_pow_odd`, `ZMod.card_cyclotomicCoset_one_add_pow_odd'`,
  `ZMod.card_cyclotomicCoset_one_add_pow_even_of_le`,
  `ZMod.card_cyclotomicCoset_one_add_pow_even_of_le'`,
  `ZMod.card_cyclotomicCoset_one_add_pow_even_half`,
  `ZMod.card_cyclotomicCoset_one_add_pow_even_half'`, `ZMod.card_cyclotomicCoset_one_add_pow`:
  exact coset sizes for $1 + p^i$ modulo $p^m - 1$.
- `ZMod.one_add_pow_notMem_cyclotomicCoset_one_of_pos`, `ZMod.two_notMem_cyclotomicCoset_one`,
  `ZMod.one_add_pow_notMem_cyclotomicCoset_one_of_three_le`,
  `ZMod.disjoint_cyclotomicCoset_one_add_pow`, `ZMod.disjoint_cyclotomicCoset_one_add_pow'`:
  non-membership in $C_{p, p^m - 1}(1)$ and pairwise disjointness across
  $0 \le i_1 < i_2 \le \lfloor m / 2 \rfloor$.
- `IsPrimitiveRoot.pow_val_natCast`, `FiniteField.natDegree_minpoly_pow_one_add_pow_odd`,
  `FiniteField.natDegree_minpoly_pow_one_add_pow_even_of_le`,
  `FiniteField.natDegree_minpoly_pow_one_add_pow_even_half`,
  `FiniteField.minpoly_pow_one_add_pow_ne_of_lt`, `ZMod.natDegree_minpoly_pow_one_add_pow_odd`,
  `ZMod.natDegree_minpoly_pow_one_add_pow_even_of_le`,
  `ZMod.natDegree_minpoly_pow_one_add_pow_even_half`: minimal polynomial degree formulas and
  distinctness over finite fields and $\mathbb{Z}/p\mathbb{Z}$.

## References

- R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Encyclopedia of Mathematics and Its
  Applications 20, Cambridge University Press, Cambridge, 1997, Ch. 2 and Ch. 4,
  ISBN 978-0-521-39231-0.
- F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland
  Mathematical Library 16, North-Holland, Amsterdam, 1977, Ch. 4, ISBN 978-0-444-85193-2.
* Xiaogang Liu, Yuan Luo, *The weight distributions of some cyclic codes with three or four
  nonzeros over F3*, arXiv:1302.0394 (2013) (source licensed under CC BY 3.0).

## Tags

cyclotomic coset, finite field, minimal polynomial, quadratic exponent, ZMod
-/

public section

open scoped Finset

namespace Nat

/-- For $p \ge 2$ and $m \ge 1$, $0 < p^m - 1$. -/
theorem pow_sub_one_pos {p m : ℕ} (hp : 2 ≤ p) (hm : 1 ≤ m) : 0 < p ^ m - 1 := by
  have h1 : 1 < p ^ m := one_lt_pow₀ (by omega) (by omega)
  omega

/-- For $p \ge 2$ and $m \ge 1$, `p ^ m - 1` satisfies `NeZero`. -/
theorem neZero_pow_sub_one {p m : ℕ} (hp : 2 ≤ p) (hm : 1 ≤ m) : NeZero (p ^ m - 1) :=
  ⟨(pow_sub_one_pos hp hm).ne'⟩

end Nat

namespace ZMod

section OrderPowSubOne

/-- For $p \ge 2$ and $m \ge 1$, the multiplicative order of $(p \bmod (p^m - 1))$ in
$\mathbb{Z}/(p^m - 1)\mathbb{Z}$ equals $m$. -/
theorem orderOf_natCast_pow_sub_one {p m : ℕ} (hp : 2 ≤ p) (hm : 1 ≤ m) :
    orderOf (p : ZMod (p ^ m - 1)) = m := by
  have hcop : p.Coprime (p ^ m - 1) := Nat.coprime_pow_sub_one (by omega) (by omega)
  rw [← ZMod.coe_unitOfCoprime p hcop, orderOf_units]
  exact ZMod.orderOf_unitOfCoprime_pow_sub_one p m hp (by omega)

/-- For $p \ge 2$ and $m \ge 1$, $(p \bmod (p^m - 1))^m = 1$ in
$\mathbb{Z}/(p^m - 1)\mathbb{Z}$. -/
theorem natCast_pow_eq_one_pow_sub_one {p m : ℕ} (hp : 2 ≤ p) (hm : 1 ≤ m) :
    (p : ZMod (p ^ m - 1)) ^ m = 1 := by
  have hpow := pow_orderOf_eq_one (p : ZMod (p ^ m - 1))
  rwa [orderOf_natCast_pow_sub_one hp hm] at hpow

end OrderPowSubOne

section MinimalPeriodicity

/-- If $0 < d$ and $\gamma (l \bmod n)^d = \gamma$ in $\mathbb{Z}/n\mathbb{Z}$ ($n \ge 1$), then
`ZMod.cyclotomicCoset n l γ` is the image of $\{0, \dots, d - 1\}$ under $k \mapsto \gamma l^k$. -/
theorem cyclotomicCoset_eq_image_range_of_minimal {n l : ℕ} [NeZero n] {γ : ZMod n} {d : ℕ}
    (hd0 : 0 < d) (hfix : γ * (l : ZMod n) ^ d = γ) :
    cyclotomicCoset n l γ = (Finset.range d).image (fun k ↦ γ * (l : ZMod n) ^ k) := by
  have hper : ∀ k : ℕ, γ * (l : ZMod n) ^ k = γ * (l : ZMod n) ^ (k % d) := by
    intro k
    have hq : ∀ q r : ℕ, γ * (l : ZMod n) ^ (d * q + r) = γ * (l : ZMod n) ^ r := by
      intro q
      induction q with
      | zero => intro r; simp
      | succ q ih =>
        intro r
        rw [show d * (q + 1) + r = (d * q + r) + d by ring, pow_add, ← mul_assoc, ih,
          mul_assoc, mul_comm ((l : ZMod n) ^ r), ← mul_assoc, hfix]
    conv_lhs => rw [← Nat.div_add_mod k d]
    exact hq (k / d) (k % d)
  ext x
  rw [mem_cyclotomicCoset, Finset.mem_image]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k % d, Finset.mem_range.mpr (Nat.mod_lt k hd0),
    (hper k).symm.trans hk.symm⟩, fun ⟨k, _, hk⟩ ↦ ⟨k, hk.symm⟩⟩

/-- **Minimal-periodicity criterion for cyclotomic cosets**: if $n \ge 1$, $d > 0$,
$\gamma (l \bmod n)^d = \gamma$, and $\gamma (l \bmod n)^k \ne \gamma$ for all $0 < k < d$, then
$|C_{l, n}(\gamma)| = d$. -/
theorem card_cyclotomicCoset_eq_of_minimal {n l : ℕ} [NeZero n] {γ : ZMod n} {d : ℕ}
    (hd0 : 0 < d) (hfix : γ * (l : ZMod n) ^ d = γ)
    (hmin : ∀ k : ℕ, 0 < k → k < d → γ * (l : ZMod n) ^ k ≠ γ) :
    #(cyclotomicCoset n l γ) = d := by
  rw [cyclotomicCoset_eq_image_range_of_minimal hd0 hfix]
  have hinj : Set.InjOn (fun k : ℕ ↦ γ * (l : ZMod n) ^ k) ↑(Finset.range d) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_range] at ha hb
    by_contra hne
    wlog hlt : a < b generalizing a b
    · exact this hab.symm hb ha (Ne.symm hne) (by omega)
    have hmul := congrArg (· * (l : ZMod n) ^ (d - a)) hab
    dsimp only at hmul
    rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add, Nat.add_sub_of_le ha.le, hfix,
      show b + (d - a) = d + (b - a) by omega, pow_add, ← mul_assoc, hfix] at hmul
    exact hmin (b - a) (by omega) (by omega) hmul.symm
  rw [Finset.card_image_of_injOn hinj, Finset.card_range]

/-- Difference-form minimal-periodicity criterion for cyclotomic cosets: if $n \ge 1$, $d > 0$,
$\gamma ((l \bmod n)^d - 1) = 0$, and $\gamma ((l \bmod n)^k - 1) \ne 0$ for all $0 < k < d$, then
$|C_{l, n}(\gamma)| = d$. -/
theorem card_cyclotomicCoset_eq_of_mul_pow_sub_one_eq_zero {n l : ℕ} [NeZero n] {γ : ZMod n}
    {d : ℕ} (hd0 : 0 < d) (hfix : γ * ((l : ZMod n) ^ d - 1) = 0)
    (hmin : ∀ k : ℕ, 0 < k → k < d → γ * ((l : ZMod n) ^ k - 1) ≠ 0) :
    #(cyclotomicCoset n l γ) = d :=
  card_cyclotomicCoset_eq_of_minimal hd0 (sub_eq_zero.mp (by simpa [mul_sub] using hfix))
    fun k hk0 hkd h ↦ hmin k hk0 hkd (by rw [mul_sub, mul_one, h, sub_self])

/-- When $k \le \mathrm{ord}_{\mathbb{Z}/n\mathbb{Z}}(l)$, stabilization of $\gamma$ under
$(l \bmod n)^k$ is equivalent to stabilization under
$(l \bmod n)^{\mathrm{ord}(l \bmod n) - k}$. -/
theorem mul_pow_eq_self_iff_mul_pow_sub_eq_self {n l : ℕ}
    (γ : ZMod n) {k : ℕ} (hk : k ≤ orderOf (l : ZMod n)) :
    γ * (l : ZMod n) ^ k = γ ↔ γ * (l : ZMod n) ^ (orderOf (l : ZMod n) - k) = γ := by
  have hord : (l : ZMod n) ^ orderOf (l : ZMod n) = 1 := pow_orderOf_eq_one _
  constructor
  · intro h
    calc γ * (l : ZMod n) ^ (orderOf (l : ZMod n) - k)
        = (γ * (l : ZMod n) ^ k) * (l : ZMod n) ^ (orderOf (l : ZMod n) - k) := by rw [h]
      _ = γ * (l : ZMod n) ^ (k + (orderOf (l : ZMod n) - k)) := by rw [mul_assoc, ← pow_add]
      _ = γ := by rw [Nat.add_sub_of_le hk, hord, mul_one]
  · intro h
    calc γ * (l : ZMod n) ^ k
        = (γ * (l : ZMod n) ^ (orderOf (l : ZMod n) - k)) * (l : ZMod n) ^ k := by rw [h]
      _ = γ * (l : ZMod n) ^ ((orderOf (l : ZMod n) - k) + k) := by rw [mul_assoc, ← pow_add]
      _ = γ := by rw [Nat.sub_add_cancel hk, hord, mul_one]

/-- Difference-form reflection symmetry for stabilization. -/
theorem mul_pow_sub_one_eq_zero_iff_sub {n l : ℕ}
    (γ : ZMod n) {k : ℕ} (hk : k ≤ orderOf (l : ZMod n)) :
    γ * ((l : ZMod n) ^ k - 1) = 0 ↔
      γ * ((l : ZMod n) ^ (orderOf (l : ZMod n) - k) - 1) = 0 := by
  simp only [mul_sub, mul_one, sub_eq_zero]
  exact mul_pow_eq_self_iff_mul_pow_sub_eq_self γ hk

/-- Congruence reflection lemma modulo $p^m - 1$: for $p \ge 2$, $m \ge 1$, and $k \le m$,
$a (p^k - 1) \equiv 0 \pmod{p^m - 1}$ if and only if
$a (p^{m - k} - 1) \equiv 0 \pmod{p^m - 1}$. -/
theorem modEq_zero_mul_pow_sub_one_iff_sub {p m a k : ℕ} (hp : 2 ≤ p) (hm : 1 ≤ m)
    (hk : k ≤ m) :
    a * (p ^ k - 1) ≡ 0 [MOD p ^ m - 1] ↔ a * (p ^ (m - k) - 1) ≡ 0 [MOD p ^ m - 1] := by
  have : NeZero (p ^ m - 1) := Nat.neZero_pow_sub_one hp hm
  have hcast (r : ℕ) :
      ((a * (p ^ r - 1) : ℕ) : ZMod (p ^ m - 1)) =
        (a : ZMod (p ^ m - 1)) * ((p : ZMod (p ^ m - 1)) ^ r - 1) := by
    have h1 : 1 ≤ p ^ r := Nat.one_le_pow r p (by omega)
    rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one]
  rw [← ZMod.natCast_eq_natCast_iff, ← ZMod.natCast_eq_natCast_iff, Nat.cast_zero,
    hcast k, hcast (m - k)]
  have hord := orderOf_natCast_pow_sub_one hp hm
  have hk' : k ≤ orderOf (p : ZMod (p ^ m - 1)) := by rw [hord]; exact hk
  have href := mul_pow_sub_one_eq_zero_iff_sub (a : ZMod (p ^ m - 1)) hk'
  rw [hord] at href
  exact href

end MinimalPeriodicity

section QuadraticExponentCosets

private lemma not_pow_sub_one_dvd_one_add_pow_mul_pow_sub_one {p m i k : ℕ}
    (hp : 2 ≤ p) (hk0 : 0 < k)
    (hlt : (1 + p ^ i) * (p ^ k - 1) < p ^ m - 1) :
    ((1 + p ^ i : ℕ) : ZMod (p ^ m - 1)) * ((p : ZMod (p ^ m - 1)) ^ k - 1) ≠ 0 := by
  have hpos_prod : 0 < (1 + p ^ i) * (p ^ k - 1) := by
    have hk1 : 1 < p ^ k := one_lt_pow₀ (by omega) hk0.ne'
    exact Nat.mul_pos (by positivity) (by omega)
  intro hzero
  have hcast : (((1 + p ^ i) * (p ^ k - 1) : ℕ) : ZMod (p ^ m - 1)) = 0 := by
    have hk1 : 1 ≤ p ^ k := Nat.one_le_pow k p (by omega)
    rw [Nat.cast_mul, Nat.cast_sub hk1, Nat.cast_pow, Nat.cast_one]
    exact hzero
  have hdvd : p ^ m - 1 ∣ (1 + p ^ i) * (p ^ k - 1) :=
    (ZMod.natCast_eq_zero_iff _ _).mp hcast
  exact Nat.not_dvd_of_pos_of_lt hpos_prod hlt hdvd

/-- For $p \ge 2$ and $0 \le i \le t$, the $p$-cyclotomic coset of $1 + p^i$ modulo
$p^{2t + 1} - 1$ has full size $2 t + 1$. -/
theorem card_cyclotomicCoset_one_add_pow_odd {p t i : ℕ} (hp : 2 ≤ p) (hi : i ≤ t) :
    #(cyclotomicCoset (p ^ (2 * t + 1) - 1) p
      ((1 + p ^ i : ℕ) : ZMod (p ^ (2 * t + 1) - 1))) = 2 * t + 1 := by
  have hm : 1 ≤ 2 * t + 1 := by omega
  have : NeZero (p ^ (2 * t + 1) - 1) := Nat.neZero_pow_sub_one hp hm
  have hord := orderOf_natCast_pow_sub_one hp hm
  have hfix : ((1 + p ^ i : ℕ) : ZMod (p ^ (2 * t + 1) - 1)) *
      ((p : ZMod (p ^ (2 * t + 1) - 1)) ^ (2 * t + 1) - 1) = 0 := by
    rw [natCast_pow_eq_one_pow_sub_one hp hm, sub_self, mul_zero]
  refine card_cyclotomicCoset_eq_of_mul_pow_sub_one_eq_zero (by omega) hfix fun k hk0 hkd ↦ ?_
  have hbound : ∀ r : ℕ, r ≤ t → (1 + p ^ i) * (p ^ r - 1) < p ^ (2 * t + 1) - 1 := by
    intro r hrt
    have h1 : 1 + p ^ i ≤ 1 + p ^ t :=
      Nat.add_le_add_left (Nat.pow_le_pow_right (by omega) hi) 1
    have h2 : p ^ r - 1 ≤ p ^ t - 1 := Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) hrt) 1
    have hmul : (1 + p ^ i) * (p ^ r - 1) ≤ (p ^ t + 1) * (p ^ t - 1) := by
      calc (1 + p ^ i) * (p ^ r - 1)
          ≤ (1 + p ^ t) * (p ^ t - 1) := Nat.mul_le_mul h1 h2
        _ = (p ^ t + 1) * (p ^ t - 1) := by ring
    have hpt1 : 1 ≤ p ^ t := Nat.one_le_pow t p (by omega)
    have hsq : (p ^ t + 1) * (p ^ t - 1) = p ^ (2 * t) - 1 := by
      zify [hpt1, Nat.one_le_pow (2 * t) p (by omega)]
      rw [pow_mul]
      ring
    have hlt : p ^ (2 * t) < p ^ (2 * t + 1) :=
      Nat.pow_lt_pow_right (by omega) (by omega)
    have h2t1 : 1 ≤ p ^ (2 * t) := Nat.one_le_pow (2 * t) p (by omega)
    omega
  rcases le_or_gt k t with hkt | hkt
  · exact not_pow_sub_one_dvd_one_add_pow_mul_pow_sub_one hp hk0 (hbound k hkt)
  · have hk' : k ≤ orderOf (p : ZMod (p ^ (2 * t + 1) - 1)) := by rw [hord]; exact hkd.le
    rw [ne_eq, mul_pow_sub_one_eq_zero_iff_sub _ hk', hord]
    exact not_pow_sub_one_dvd_one_add_pow_mul_pow_sub_one hp (by omega)
      (hbound (2 * t + 1 - k) (by omega))

/-- Cast-expression variant of `ZMod.card_cyclotomicCoset_one_add_pow_odd`. -/
theorem card_cyclotomicCoset_one_add_pow_odd' {p t i : ℕ} (hp : 2 ≤ p) (hi : i ≤ t) :
    #(cyclotomicCoset (p ^ (2 * t + 1) - 1) p
      (1 + (p : ZMod (p ^ (2 * t + 1) - 1)) ^ i)) = 2 * t + 1 := by
  simpa using card_cyclotomicCoset_one_add_pow_odd hp hi

/-- For $p \ge 2$ and $0 \le i \le t$, the $p$-cyclotomic coset of $1 + p^i$ modulo
$p^{2t + 2} - 1$ has full size $2 t + 2$. -/
theorem card_cyclotomicCoset_one_add_pow_even_of_le {p t i : ℕ} (hp : 2 ≤ p) (hi : i ≤ t) :
    #(cyclotomicCoset (p ^ (2 * t + 2) - 1) p
      ((1 + p ^ i : ℕ) : ZMod (p ^ (2 * t + 2) - 1))) = 2 * t + 2 := by
  have hm : 1 ≤ 2 * t + 2 := by omega
  have : NeZero (p ^ (2 * t + 2) - 1) := Nat.neZero_pow_sub_one hp hm
  have hord := orderOf_natCast_pow_sub_one hp hm
  have hfix : ((1 + p ^ i : ℕ) : ZMod (p ^ (2 * t + 2) - 1)) *
      ((p : ZMod (p ^ (2 * t + 2) - 1)) ^ (2 * t + 2) - 1) = 0 := by
    rw [natCast_pow_eq_one_pow_sub_one hp hm, sub_self, mul_zero]
  refine card_cyclotomicCoset_eq_of_mul_pow_sub_one_eq_zero (by omega) hfix fun k hk0 hkd ↦ ?_
  have hbound : ∀ r : ℕ, r ≤ t + 1 →
      (1 + p ^ i) * (p ^ r - 1) < p ^ (2 * t + 2) - 1 := by
    intro r hrt
    have h1 : 1 + p ^ i < 1 + p ^ (t + 1) :=
      Nat.add_lt_add_left (Nat.pow_lt_pow_right (by omega) (by omega)) 1
    have h2 : p ^ r - 1 ≤ p ^ (t + 1) - 1 :=
      Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) hrt) 1
    have hpos : 0 < p ^ (t + 1) - 1 := Nat.pow_sub_one_pos hp (by omega)
    have hpt1 : 1 ≤ p ^ (t + 1) := Nat.one_le_pow (t + 1) p (by omega)
    have hsq : (1 + p ^ (t + 1)) * (p ^ (t + 1) - 1) = p ^ (2 * t + 2) - 1 := by
      zify [hpt1, Nat.one_le_pow (2 * t + 2) p (by omega)]
      rw [show 2 * t + 2 = (t + 1) * 2 by ring, pow_mul]
      ring
    calc (1 + p ^ i) * (p ^ r - 1)
        ≤ (1 + p ^ i) * (p ^ (t + 1) - 1) := Nat.mul_le_mul_left _ h2
      _ < (1 + p ^ (t + 1)) * (p ^ (t + 1) - 1) := Nat.mul_lt_mul_of_pos_right h1 hpos
      _ = p ^ (2 * t + 2) - 1 := hsq
  rcases le_or_gt k (t + 1) with hkt | hkt
  · exact not_pow_sub_one_dvd_one_add_pow_mul_pow_sub_one hp hk0 (hbound k hkt)
  · have hk' : k ≤ orderOf (p : ZMod (p ^ (2 * t + 2) - 1)) := by rw [hord]; exact hkd.le
    rw [ne_eq, mul_pow_sub_one_eq_zero_iff_sub _ hk', hord]
    exact not_pow_sub_one_dvd_one_add_pow_mul_pow_sub_one hp (by omega)
      (hbound (2 * t + 2 - k) (by omega))

/-- Cast-expression variant of `ZMod.card_cyclotomicCoset_one_add_pow_even_of_le`. -/
theorem card_cyclotomicCoset_one_add_pow_even_of_le' {p t i : ℕ} (hp : 2 ≤ p) (hi : i ≤ t) :
    #(cyclotomicCoset (p ^ (2 * t + 2) - 1) p
      (1 + (p : ZMod (p ^ (2 * t + 2) - 1)) ^ i)) = 2 * t + 2 := by
  simpa using card_cyclotomicCoset_one_add_pow_even_of_le hp hi

/-- For $p \ge 2$ and $t \in \mathbb{N}$, the half-exponent $p$-cyclotomic coset of
$1 + p^{t + 1}$ modulo $p^{2t + 2} - 1$ has size $t + 1$. -/
theorem card_cyclotomicCoset_one_add_pow_even_half {p t : ℕ} (hp : 2 ≤ p) :
    #(cyclotomicCoset (p ^ (2 * t + 2) - 1) p
      ((1 + p ^ (t + 1) : ℕ) : ZMod (p ^ (2 * t + 2) - 1))) = t + 1 := by
  have hm : 1 ≤ 2 * t + 2 := by omega
  have : NeZero (p ^ (2 * t + 2) - 1) := Nat.neZero_pow_sub_one hp hm
  have hpt1 : 1 ≤ p ^ (t + 1) := Nat.one_le_pow (t + 1) p (by omega)
  have hsq : (1 + p ^ (t + 1)) * (p ^ (t + 1) - 1) = p ^ (2 * t + 2) - 1 := by
    zify [hpt1, Nat.one_le_pow (2 * t + 2) p (by omega)]
    rw [show 2 * t + 2 = (t + 1) * 2 by ring, pow_mul]
    ring
  have hfix : ((1 + p ^ (t + 1) : ℕ) : ZMod (p ^ (2 * t + 2) - 1)) *
      ((p : ZMod (p ^ (2 * t + 2) - 1)) ^ (t + 1) - 1) = 0 := by
    have hcast :
        ((1 + p ^ (t + 1) : ℕ) : ZMod (p ^ (2 * t + 2) - 1)) *
            ((p : ZMod (p ^ (2 * t + 2) - 1)) ^ (t + 1) - 1) =
          (((1 + p ^ (t + 1)) * (p ^ (t + 1) - 1) : ℕ) : ZMod (p ^ (2 * t + 2) - 1)) := by
      rw [Nat.cast_mul, Nat.cast_sub hpt1, Nat.cast_pow, Nat.cast_one]
    rw [hcast, hsq, ZMod.natCast_self]
  refine card_cyclotomicCoset_eq_of_mul_pow_sub_one_eq_zero (by omega) hfix fun k hk0 hkd ↦ ?_
  refine not_pow_sub_one_dvd_one_add_pow_mul_pow_sub_one hp hk0 ?_
  have hlt : p ^ k - 1 < p ^ (t + 1) - 1 := by
    have hklt : p ^ k < p ^ (t + 1) := Nat.pow_lt_pow_right (by omega) hkd
    have hk1 : 1 ≤ p ^ k := Nat.one_le_pow k p (by omega)
    omega
  rw [← hsq]
  exact Nat.mul_lt_mul_of_pos_left hlt (by positivity)

/-- Cast-expression variant of `ZMod.card_cyclotomicCoset_one_add_pow_even_half`. -/
theorem card_cyclotomicCoset_one_add_pow_even_half' {p t : ℕ} (hp : 2 ≤ p) :
    #(cyclotomicCoset (p ^ (2 * t + 2) - 1) p
      (1 + (p : ZMod (p ^ (2 * t + 2) - 1)) ^ (t + 1))) = t + 1 := by
  simpa using card_cyclotomicCoset_one_add_pow_even_half hp

/-- Unified cardinality formula for $C_{p, p^m - 1}(1 + p^i)$ when $p \ge 2$, $m \ge 1$, and
$i \le \lfloor m / 2 \rfloor$: the size is $i = m / 2$ if $m = 2 i$, and $m$ otherwise. -/
theorem card_cyclotomicCoset_one_add_pow {p m i : ℕ} (hp : 2 ≤ p) (hm : 1 ≤ m)
    (hi : i ≤ m / 2) :
    #(cyclotomicCoset (p ^ m - 1) p ((1 + p ^ i : ℕ) : ZMod (p ^ m - 1))) =
      if m = 2 * i then i else m := by
  rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
  · have ht1 : 1 ≤ t := by omega
    obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    have hm_eq : m = 2 * t' + 2 := by omega
    subst hm_eq
    rcases lt_or_eq_of_le (by omega : i ≤ t' + 1) with hit | hit
    · split_ifs
      · omega
      · exact card_cyclotomicCoset_one_add_pow_even_of_le hp (by omega)
    · subst hit
      split_ifs
      · exact card_cyclotomicCoset_one_add_pow_even_half hp
      · omega
  · have hm_eq : m = 2 * t + 1 := ht
    subst hm_eq
    split_ifs
    · omega
    · exact card_cyclotomicCoset_one_add_pow_odd hp (by omega)

end QuadraticExponentCosets

section NonMembershipAndDisjointness

private lemma pow_pred_lt_pow_sub_one {p m : ℕ} (hp : 2 ≤ p) (hm : 2 ≤ m) :
    p ^ (m - 1) < p ^ m - 1 := by
  have hm1 : 2 ≤ p ^ (m - 1) := hp.trans (Nat.le_self_pow (by omega) p)
  have hmul : p ^ m = p ^ (m - 1) * p := by
    conv_lhs => rw [show m = m - 1 + 1 by omega, pow_succ]
  have hlt : p ^ (m - 1) + 1 < p ^ m := by nlinarith
  have hpm1 : 1 ≤ p ^ m := Nat.one_le_pow m p (by omega)
  omega

private lemma two_mul_pow_pred_add_one_lt_pow {p m : ℕ} (hp : 3 ≤ p) (hm : 2 ≤ m) :
    2 * p ^ (m - 1) + 1 < p ^ m := by
  have hm1 : 3 ≤ p ^ (m - 1) := hp.trans (Nat.le_self_pow (by omega) p)
  have hmul : p ^ m = p ^ (m - 1) * p := by
    conv_lhs => rw [show m = m - 1 + 1 by omega, pow_succ]
  nlinarith

private lemma pow_add_pow_eq_one_add_pow_of_modEq {p m k r i₂ : ℕ}
    (hp : 2 ≤ p) (h_large : 2 < p ∨ 3 ≤ m) (hk : k < m) (hr : r < m)
    (hi₂_pos : 1 ≤ i₂) (hi₂ : i₂ ≤ m / 2)
    (hmod : p ^ k + p ^ r ≡ 1 + p ^ i₂ [MOD p ^ m - 1]) :
    p ^ k + p ^ r = 1 + p ^ i₂ := by
  have hm2 : 2 ≤ m := by omega
  have h_rhs_lt : 1 + p ^ i₂ < p ^ m - 1 := by
    rcases h_large with hp3 | hm3
    · have hle1 : 1 ≤ p ^ (m - 1) := Nat.one_le_pow (m - 1) p (by omega)
      have hle2 : p ^ i₂ ≤ p ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 := two_mul_pow_pred_add_one_lt_pow (p := p) (by omega) hm2
      have hpm1 : 1 ≤ p ^ m := Nat.one_le_pow m p (by omega)
      omega
    · have h1 : p ^ i₂ ≤ p ^ (m - 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have hm2_pow : 2 ≤ p ^ (m - 2) := hp.trans (Nat.le_self_pow (by omega) p)
      have hmul : p ^ m = p ^ (m - 2) * p ^ 2 := by
        conv_lhs => rw [show m = m - 2 + 2 by omega, pow_add]
      have hp2 : 4 ≤ p ^ 2 := by nlinarith
      have hpm1 : 1 ≤ p ^ m := Nat.one_le_pow m p (by omega)
      have hlt_m : p ^ (m - 2) + 2 < p ^ m := by nlinarith
      omega
  rcases h_large with hp3 | hm3
  · have hk_le : p ^ k ≤ p ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hr_le : p ^ r ≤ p ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 := two_mul_pow_pred_add_one_lt_pow (p := p) (by omega) hm2
    have hpm1 : 1 ≤ p ^ m := Nat.one_le_pow m p (by omega)
    exact Nat.ModEq.eq_of_lt_of_lt hmod (by omega) h_rhs_lt
  · rcases eq_or_ne p 2 with rfl | hp3
    · have hk_le : 2 ^ k ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hr_le : 2 ^ r ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hpowm : 2 ^ m = 2 * 2 ^ (m - 1) := by
        conv_lhs => rw [show m = m - 1 + 1 by omega, pow_succ']
      have hsum_le : 2 ^ k + 2 ^ r ≤ 2 ^ m := by omega
      rcases lt_trichotomy (2 ^ k + 2 ^ r) (2 ^ m - 1) with hlt | heq | hgt
      · exact Nat.ModEq.eq_of_lt_of_lt hmod hlt h_rhs_lt
      · exfalso
        have hm1_pow : 4 ≤ 2 ^ (m - 1) := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have hcases_kr : (k = 0 ∨ r = 0) ∨ (1 ≤ k ∧ 1 ≤ r) := by omega
        rcases hcases_kr with hk0 | hr0
        · rcases hk0 with hk0 | hr0 <;> (simp_all only [pow_zero]; omega)
        · have h2dvd : 2 ∣ 2 ^ k + 2 ^ r :=
            Nat.dvd_add (dvd_pow_self 2 (by omega)) (dvd_pow_self 2 (by omega))
          rw [heq] at h2dvd
          have hm_pos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
          have h2m : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
          have h2dvd1 := Nat.dvd_sub h2m h2dvd
          rw [Nat.sub_sub_self hm_pos] at h2dvd1
          exact absurd (Nat.le_of_dvd Nat.one_pos h2dvd1) (by omega)
      · exfalso
        have heq_m : 2 ^ k + 2 ^ r = 2 ^ m := by omega
        have hrem : 2 ^ k + 2 ^ r ≡ 1 [MOD 2 ^ m - 1] := by
          rw [heq_m]
          have hm1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
          exact ((Nat.modEq_iff_dvd' hm1).mpr dvd_rfl).symm
        have heq1 : 1 = 1 + 2 ^ i₂ :=
          Nat.ModEq.eq_of_lt_of_lt (hrem.symm.trans hmod)
            (by have : 4 ≤ 2 ^ m := by
                  calc 4 = 2 ^ 2 := by norm_num
                    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
                omega)
            h_rhs_lt
        have : 0 < 2 ^ i₂ := pow_pos (by omega) i₂
        omega
    · have hk_le : p ^ k ≤ p ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hr_le : p ^ r ≤ p ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 := two_mul_pow_pred_add_one_lt_pow (p := p) (by omega) hm2
      have hpm1 : 1 ≤ p ^ m := Nat.one_le_pow m p (by omega)
      exact Nat.ModEq.eq_of_lt_of_lt hmod (by omega) h_rhs_lt

/-- For $p \ge 2$ and $1 \le i < m$, $1 + p^i \notin C_{p, p^m - 1}(1)$. -/
theorem one_add_pow_notMem_cyclotomicCoset_one_of_pos {p m i : ℕ} (hp : 2 ≤ p)
    (hi0 : 1 ≤ i) (him : i < m) :
    ((1 + p ^ i : ℕ) : ZMod (p ^ m - 1)) ∉ cyclotomicCoset (p ^ m - 1) p 1 := by
  have hm : 1 ≤ m := by omega
  have hm2 : 2 ≤ m := by omega
  have : NeZero (p ^ m - 1) := Nat.neZero_pow_sub_one hp hm
  have hcop : p.Coprime (p ^ m - 1) := Nat.coprime_pow_sub_one (by omega) (by omega)
  rw [cyclotomicCoset_eq_image_range_orderOf hcop 1, orderOf_natCast_pow_sub_one hp hm,
    Finset.mem_image]
  rintro ⟨k, hk, hkeq⟩
  rw [Finset.mem_range] at hk
  rw [one_mul, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff] at hkeq
  have hpk_lt : p ^ k < p ^ m - 1 := lt_of_le_of_lt
    (Nat.pow_le_pow_right (by omega) (by omega)) (pow_pred_lt_pow_sub_one hp hm2)
  rcases eq_or_lt_of_le hm2 with rfl | hm3
  · have hi_eq : i = 1 := by omega
    subst hi_eq
    have hk_cases : k = 0 ∨ k = 1 := by omega
    have hsq_gt : p + 1 < p ^ 2 := by nlinarith
    have hp2_1 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p (by omega)
    rcases hk_cases with rfl | rfl
    · have hkeq' : 1 ≡ 1 + p [MOD p ^ 2 - 1] := by simpa using hkeq
      have hdvd : p ^ 2 - 1 ∣ (1 + p) - 1 := (Nat.modEq_iff_dvd' (by omega)).mp hkeq'
      have hsub : (1 + p) - 1 = p := by omega
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (hsub ▸ hdvd)
    · have hkeq' : p ≡ 1 + p [MOD p ^ 2 - 1] := by simpa using hkeq
      have hdvd : p ^ 2 - 1 ∣ (1 + p) - p := (Nat.modEq_iff_dvd' (by omega)).mp hkeq'
      have hsub : (1 + p) - p = 1 := by omega
      exact Nat.not_dvd_of_pos_of_lt Nat.one_pos (by omega) (hsub ▸ hdvd)
  · have hip_lt : 1 + p ^ i < p ^ m - 1 := by
      have h1 : p ^ i ≤ p ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hm1 : 4 ≤ p ^ (m - 1) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ p ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ ≤ p ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hmul : p ^ m = p ^ (m - 1) * p := by
        conv_lhs => rw [show m = m - 1 + 1 by omega, pow_succ]
      have hlt_mul : p ^ (m - 1) + 2 < p ^ m := by nlinarith
      have hpm1 : 1 ≤ p ^ m := Nat.one_le_pow m p (by omega)
      omega
    have heq_nat : p ^ k = 1 + p ^ i := Nat.ModEq.eq_of_lt_of_lt hkeq hpk_lt hip_lt
    have hk_ne : k ≠ 0 := by
      rintro rfl
      rw [pow_zero] at heq_nat
      have : 0 < p ^ i := pow_pos (by omega) i
      omega
    have hpdvd : p ∣ 1 := by
      have hsub : p ∣ p ^ k - p ^ i :=
        Nat.dvd_sub (dvd_pow_self p hk_ne) (dvd_pow_self p (by omega))
      rwa [heq_nat, Nat.add_sub_cancel] at hsub
    exact absurd (Nat.le_of_dvd Nat.one_pos hpdvd) (by omega)

/-- For $p \ge 3$ and $m \ge 1$, $2 \notin C_{p, p^m - 1}(1)$. -/
theorem two_notMem_cyclotomicCoset_one {p m : ℕ} (hp : 3 ≤ p) (hm : 1 ≤ m) :
    (2 : ZMod (p ^ m - 1)) ∉ cyclotomicCoset (p ^ m - 1) p 1 := by
  have : NeZero (p ^ m - 1) := Nat.neZero_pow_sub_one (by omega) hm
  have hcop : p.Coprime (p ^ m - 1) := Nat.coprime_pow_sub_one (by omega) (by omega)
  rw [cyclotomicCoset_eq_image_range_orderOf hcop 1, orderOf_natCast_pow_sub_one (by omega) hm,
    Finset.mem_image]
  rintro ⟨k, hk, hkeq⟩
  rw [Finset.mem_range] at hk
  rw [one_mul, ← Nat.cast_pow] at hkeq
  change ((p ^ k : ℕ) : ZMod (p ^ m - 1)) = ((2 : ℕ) : ZMod (p ^ m - 1)) at hkeq
  rw [ZMod.natCast_eq_natCast_iff] at hkeq
  have hpk_lt : p ^ k < p ^ m - 1 := by
    rcases eq_or_lt_of_le hm with rfl | hm2
    · have : k = 0 := by omega
      subst this
      simp only [pow_zero, pow_one]
      omega
    · exact lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega))
        (pow_pred_lt_pow_sub_one (by omega) hm2)
  have h2_lt : 2 < p ^ m - 1 ∨ (m = 1 ∧ p = 3) := by
    rcases eq_or_lt_of_le hm with rfl | hm2
    · rcases eq_or_lt_of_le hp with rfl | hp4
      · exact Or.inr ⟨rfl, rfl⟩
      · left; simp only [pow_one]; omega
    · left
      have hpm : 9 ≤ p ^ m := by
        calc 9 = 3 ^ 2 := by norm_num
          _ ≤ p ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ ≤ p ^ m := Nat.pow_le_pow_right (by omega) hm2
      omega
  rcases h2_lt with h2_lt | ⟨rfl, rfl⟩
  · have heq_nat : p ^ k = 2 := Nat.ModEq.eq_of_lt_of_lt hkeq hpk_lt h2_lt
    rcases eq_or_ne k 0 with rfl | hk0
    · simp at heq_nat
    · have : p ≤ p ^ k := Nat.le_self_pow hk0 p
      omega
  · revert hkeq
    have : k = 0 := by omega
    subst this
    decide

/-- For $p \ge 3$ and $0 \le i < m$, $1 + p^i \notin C_{p, p^m - 1}(1)$. -/
theorem one_add_pow_notMem_cyclotomicCoset_one_of_three_le {p m i : ℕ} (hp : 3 ≤ p)
    (him : i < m) :
    ((1 + p ^ i : ℕ) : ZMod (p ^ m - 1)) ∉ cyclotomicCoset (p ^ m - 1) p 1 := by
  rcases eq_or_ne i 0 with rfl | hi0
  · simpa using two_notMem_cyclotomicCoset_one hp (by omega)
  · exact one_add_pow_notMem_cyclotomicCoset_one_of_pos (by omega) (Nat.pos_of_ne_zero hi0) him

/-- **Pairwise disjointness of quadratic-exponent cyclotomic cosets**: for $p \ge 2$ and
$0 \le i_1 < i_2 \le \lfloor m / 2 \rfloor$, the cyclotomic cosets
$C_{p, p^m - 1}(1 + p^{i_1})$ and $C_{p, p^m - 1}(1 + p^{i_2})$ are disjoint. -/
theorem disjoint_cyclotomicCoset_one_add_pow {p m i₁ i₂ : ℕ} (hp : 2 ≤ p)
    (h12 : i₁ < i₂) (hi₂ : i₂ ≤ m / 2) :
    Disjoint (cyclotomicCoset (p ^ m - 1) p ((1 + p ^ i₁ : ℕ) : ZMod (p ^ m - 1)))
      (cyclotomicCoset (p ^ m - 1) p ((1 + p ^ i₂ : ℕ) : ZMod (p ^ m - 1))) := by
  -- Step 1: Rewrite an intersection witness as a congruence `p^k + p^r ≡ 1 + p^i₂ [MOD p^m - 1]`.
  have hm : 1 ≤ m := by omega
  have : NeZero (p ^ m - 1) := Nat.neZero_pow_sub_one hp hm
  have hcop : p.Coprime (p ^ m - 1) := Nat.coprime_pow_sub_one (by omega) (by omega)
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  have h12_mem : ((1 + p ^ i₂ : ℕ) : ZMod (p ^ m - 1)) ∈
      cyclotomicCoset (p ^ m - 1) p ((1 + p ^ i₁ : ℕ) : ZMod (p ^ m - 1)) := by
    rw [← cyclotomicCoset_eq_of_mem hcop hx₁, cyclotomicCoset_eq_of_mem hcop hx₂]
    exact self_mem_cyclotomicCoset _ _ _
  rw [cyclotomicCoset_eq_image_range_orderOf hcop, orderOf_natCast_pow_sub_one hp hm,
    Finset.mem_image] at h12_mem
  rcases h12_mem with ⟨k, hk, hk_eq⟩
  rw [Finset.mem_range] at hk
  set r := (k + i₁) % m
  have hr : r < m := Nat.mod_lt _ hm
  have hpow_r : (p : ZMod (p ^ m - 1)) ^ (k + i₁) = (p : ZMod (p ^ m - 1)) ^ r := by
    conv_lhs => rw [← Nat.div_add_mod (k + i₁) m]
    rw [pow_add, pow_mul, natCast_pow_eq_one_pow_sub_one hp hm, one_pow, one_mul]
  have hmod : p ^ k + p ^ r ≡ 1 + p ^ i₂ [MOD p ^ m - 1] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast at hk_eq ⊢
    rw [add_mul, one_mul, ← pow_add, add_comm i₁ k, hpow_r] at hk_eq
    exact hk_eq
  -- Step 2: Handle `(p, m) = (2, 2)` directly and lift to `ℕ` in all remaining cases.
  have hcases : (p = 2 ∧ m = 2) ∨ (2 < p ∨ 3 ≤ m) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | hlarge
  · have hi₁0 : i₁ = 0 := by omega
    have hi₂1 : i₂ = 1 := by omega
    subst hi₁0 hi₂1
    have hkr : k = 0 ∨ k = 1 := by omega
    rcases hkr with rfl | rfl <;> revert hmod <;> decide
  · have heq_nat : p ^ k + p ^ r = 1 + p ^ i₂ :=
      pow_add_pow_eq_one_add_pow_of_modEq hp hlarge hk hr (by omega) hi₂ hmod
    -- Step 3: Reduce modulo `p` to force `k = 0` or `r = 0`, contradicting `i₁ < i₂ ≤ m / 2`.
    have hk_or_r : k = 0 ∨ r = 0 := by
      by_contra hne
      have hk0 : k ≠ 0 := fun hk' ↦ hne (Or.inl hk')
      have hr0 : r ≠ 0 := fun hr' ↦ hne (Or.inr hr')
      have hdvd : p ∣ 1 := by
        have h1 : p ∣ p ^ k + p ^ r := Nat.dvd_add (dvd_pow_self p hk0) (dvd_pow_self p hr0)
        rw [heq_nat] at h1
        have h3 := Nat.dvd_sub h1 (dvd_pow_self p (n := i₂) (by omega))
        rwa [Nat.add_sub_cancel] at h3
      exact absurd (Nat.le_of_dvd Nat.one_pos hdvd) (by omega)
    rcases hk_or_r with rfl | hr0
    · have hr_eq : r = i₁ := by
        dsimp only [r]
        rw [zero_add, Nat.mod_eq_of_lt (by omega)]
      rw [hr_eq, pow_zero, add_left_cancel_iff] at heq_nat
      have hi_eq := Nat.pow_right_injective (by omega : 1 < p) heq_nat
      omega
    · have hk0 : k ≠ 0 := by
        rintro rfl
        have hr_eq : r = i₁ := by
          dsimp only [r]
          rw [zero_add, Nat.mod_eq_of_lt (by omega)]
        have hi₁0 : i₁ = 0 := hr_eq.symm.trans hr0
        rw [hr0, pow_zero] at heq_nat
        have : 1 < p ^ i₂ := one_lt_pow₀ (by omega) (by omega)
        omega
      have hk_eq : k = m - i₁ := by
        rcases Nat.dvd_of_mod_eq_zero hr0 with ⟨q, hq⟩
        have hq_pos : 0 < q := by
          by_contra h0
          have : q = 0 := by omega
          subst this
          omega
        have hlt2m : k + i₁ < 2 * m := by omega
        have hq_lt2 : q < 2 := by nlinarith
        have : q = 1 := by omega
        subst this
        omega
      rw [hr0, pow_zero, add_comm, add_left_cancel_iff] at heq_nat
      have : k = i₂ := Nat.pow_right_injective (by omega : 1 < p) heq_nat
      omega

/-- Cast-expression variant of `ZMod.disjoint_cyclotomicCoset_one_add_pow`. -/
theorem disjoint_cyclotomicCoset_one_add_pow' {p m i₁ i₂ : ℕ} (hp : 2 ≤ p)
    (h12 : i₁ < i₂) (hi₂ : i₂ ≤ m / 2) :
    Disjoint (cyclotomicCoset (p ^ m - 1) p (1 + (p : ZMod (p ^ m - 1)) ^ i₁))
      (cyclotomicCoset (p ^ m - 1) p (1 + (p : ZMod (p ^ m - 1)) ^ i₂)) := by
  simpa using disjoint_cyclotomicCoset_one_add_pow hp h12 hi₂

end NonMembershipAndDisjointness

end ZMod

section MinimalPolynomialBridge

/-- For a primitive $n$-th root of unity $\alpha$ ($n \ge 1$) in a commutative monoid,
$\alpha^{(k \bmod n).\mathrm{val}} = \alpha^k$ for every $k \in \mathbb{N}$. -/
theorem IsPrimitiveRoot.pow_val_natCast {M : Type*} [CommMonoid M] {n : ℕ}
    {α : M} (hα : IsPrimitiveRoot α n) (k : ℕ) :
    α ^ ((k : ZMod n).val) = α ^ k := by
  rw [ZMod.val_natCast]
  conv_rhs => rw [← Nat.div_add_mod k n]
  rw [pow_add, pow_mul, hα.pow_eq_one, one_pow, one_mul]

namespace FiniteField

/-- For a finite field $F$ of cardinality $q = |F|$, an algebraic extension $E/F$, a primitive
$(q^{2t + 1} - 1)$-th root of unity $\alpha \in E$, and $i \le t$,
$\deg(\mathrm{minpoly}_F(\alpha^{1 + q^i})) = 2 t + 1$. -/
theorem natDegree_minpoly_pow_one_add_pow_odd (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] [Algebra.IsAlgebraic F E] {t i : ℕ} {α : E}
    (hα : IsPrimitiveRoot α (Fintype.card F ^ (2 * t + 1) - 1)) (hi : i ≤ t) :
    (minpoly F (α ^ (1 + Fintype.card F ^ i))).natDegree = 2 * t + 1 := by
  have hp : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have : NeZero (Fintype.card F ^ (2 * t + 1) - 1) := Nat.neZero_pow_sub_one hp (by omega)
  rw [← hα.pow_val_natCast (1 + Fintype.card F ^ i),
    ZMod.natDegree_minpoly_pow_val_eq_card_cyclotomicCoset F hα]
  exact ZMod.card_cyclotomicCoset_one_add_pow_odd hp hi

/-- For a finite field $F$ of cardinality $q = |F|$, an algebraic extension $E/F$, a primitive
$(q^{2t + 2} - 1)$-th root of unity $\alpha \in E$, and $i \le t$,
$\deg(\mathrm{minpoly}_F(\alpha^{1 + q^i})) = 2 t + 2$. -/
theorem natDegree_minpoly_pow_one_add_pow_even_of_le (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] [Algebra.IsAlgebraic F E] {t i : ℕ} {α : E}
    (hα : IsPrimitiveRoot α (Fintype.card F ^ (2 * t + 2) - 1)) (hi : i ≤ t) :
    (minpoly F (α ^ (1 + Fintype.card F ^ i))).natDegree = 2 * t + 2 := by
  have hp : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have : NeZero (Fintype.card F ^ (2 * t + 2) - 1) := Nat.neZero_pow_sub_one hp (by omega)
  rw [← hα.pow_val_natCast (1 + Fintype.card F ^ i),
    ZMod.natDegree_minpoly_pow_val_eq_card_cyclotomicCoset F hα]
  exact ZMod.card_cyclotomicCoset_one_add_pow_even_of_le hp hi

/-- For a finite field $F$ of cardinality $q = |F|$, an algebraic extension $E/F$, and a primitive
$(q^{2t + 2} - 1)$-th root of unity $\alpha \in E$,
$\deg(\mathrm{minpoly}_F(\alpha^{1 + q^{t + 1}})) = t + 1$. -/
theorem natDegree_minpoly_pow_one_add_pow_even_half (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] [Algebra.IsAlgebraic F E] {t : ℕ} {α : E}
    (hα : IsPrimitiveRoot α (Fintype.card F ^ (2 * t + 2) - 1)) :
    (minpoly F (α ^ (1 + Fintype.card F ^ (t + 1)))).natDegree = t + 1 := by
  have hp : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have : NeZero (Fintype.card F ^ (2 * t + 2) - 1) := Nat.neZero_pow_sub_one hp (by omega)
  rw [← hα.pow_val_natCast (1 + Fintype.card F ^ (t + 1)),
    ZMod.natDegree_minpoly_pow_val_eq_card_cyclotomicCoset F hα]
  exact ZMod.card_cyclotomicCoset_one_add_pow_even_half hp

/-- For a finite field $F$ of cardinality $q = |F|$, an algebraic extension $E/F$, a primitive
$(q^m - 1)$-th root of unity $\alpha \in E$, and $0 \le i_1 < i_2 \le \lfloor m / 2 \rfloor$,
the minimal polynomials of $\alpha^{1 + q^{i_1}}$ and $\alpha^{1 + q^{i_2}}$ over $F$ are
distinct. -/
theorem minpoly_pow_one_add_pow_ne_of_lt (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] [Algebra.IsAlgebraic F E] {m i₁ i₂ : ℕ} {α : E}
    (hα : IsPrimitiveRoot α (Fintype.card F ^ m - 1)) (h12 : i₁ < i₂) (hi₂ : i₂ ≤ m / 2) :
    minpoly F (α ^ (1 + Fintype.card F ^ i₁)) ≠ minpoly F (α ^ (1 + Fintype.card F ^ i₂)) := by
  have hp : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have : NeZero (Fintype.card F ^ m - 1) := Nat.neZero_pow_sub_one hp (by omega)
  intro heq
  rw [← hα.pow_val_natCast (1 + Fintype.card F ^ i₁),
    ← hα.pow_val_natCast (1 + Fintype.card F ^ i₂),
    ZMod.minpoly_pow_val_eq_iff_mem_cyclotomicCoset F hα] at heq
  have hdisj := ZMod.disjoint_cyclotomicCoset_one_add_pow hp h12 hi₂
  exact (Finset.disjoint_right.mp hdisj) heq (ZMod.self_mem_cyclotomicCoset _ _ _)

end FiniteField

namespace ZMod

/-- Over $\mathbb{Z}/p\mathbb{Z}$ ($p$ prime), for an algebraic extension $E / \mathbb{F}_p$,
a primitive $(p^{2t + 1} - 1)$-th root of unity $\alpha \in E$, and $i \le t$,
$\deg(\mathrm{minpoly}_{\mathbb{F}_p}(\alpha^{1 + p^i})) = 2 t + 1$. -/
theorem natDegree_minpoly_pow_one_add_pow_odd (p : ℕ) [Fact p.Prime]
    {E : Type*} [Field E] [Algebra (ZMod p) E] [Algebra.IsAlgebraic (ZMod p) E] {t i : ℕ}
    {α : E} (hα : IsPrimitiveRoot α (p ^ (2 * t + 1) - 1)) (hi : i ≤ t) :
    (minpoly (ZMod p) (α ^ (1 + p ^ i))).natDegree = 2 * t + 1 := by
  simpa [ZMod.card p] using
    FiniteField.natDegree_minpoly_pow_one_add_pow_odd (ZMod p) (by simpa [ZMod.card p] using hα) hi

/-- Over $\mathbb{Z}/p\mathbb{Z}$ ($p$ prime), for an algebraic extension $E / \mathbb{F}_p$,
a primitive $(p^{2t + 2} - 1)$-th root of unity $\alpha \in E$, and $i \le t$,
$\deg(\mathrm{minpoly}_{\mathbb{F}_p}(\alpha^{1 + p^i})) = 2 t + 2$. -/
theorem natDegree_minpoly_pow_one_add_pow_even_of_le (p : ℕ) [Fact p.Prime]
    {E : Type*} [Field E] [Algebra (ZMod p) E] [Algebra.IsAlgebraic (ZMod p) E] {t i : ℕ}
    {α : E} (hα : IsPrimitiveRoot α (p ^ (2 * t + 2) - 1)) (hi : i ≤ t) :
    (minpoly (ZMod p) (α ^ (1 + p ^ i))).natDegree = 2 * t + 2 := by
  simpa [ZMod.card p] using
    FiniteField.natDegree_minpoly_pow_one_add_pow_even_of_le (ZMod p)
      (by simpa [ZMod.card p] using hα) hi

/-- Over $\mathbb{Z}/p\mathbb{Z}$ ($p$ prime), for an algebraic extension $E / \mathbb{F}_p$
and a primitive $(p^{2t + 2} - 1)$-th root of unity $\alpha \in E$,
$\deg(\mathrm{minpoly}_{\mathbb{F}_p}(\alpha^{1 + p^{t + 1}})) = t + 1$. -/
theorem natDegree_minpoly_pow_one_add_pow_even_half (p : ℕ) [Fact p.Prime]
    {E : Type*} [Field E] [Algebra (ZMod p) E] [Algebra.IsAlgebraic (ZMod p) E] {t : ℕ}
    {α : E} (hα : IsPrimitiveRoot α (p ^ (2 * t + 2) - 1)) :
    (minpoly (ZMod p) (α ^ (1 + p ^ (t + 1)))).natDegree = t + 1 := by
  simpa [ZMod.card p] using
    FiniteField.natDegree_minpoly_pow_one_add_pow_even_half (ZMod p)
      (by simpa [ZMod.card p] using hα)

end ZMod

end MinimalPolynomialBridge

namespace ZMod

section Witnesses

/-- Concrete witness for $p = 3, m = 5$ ($3^5 - 1 = 242$): the $3$-cyclotomic cosets of
$1, 2 = 1 + 3^0, 4 = 1 + 3^1, 10 = 1 + 3^2$ modulo $242$ all have size $5$ and are pairwise
disjoint. -/
theorem cyclotomicCoset_two_hundred_forty_two_witness :
    #(cyclotomicCoset 242 3 1) = 5 ∧ #(cyclotomicCoset 242 3 2) = 5 ∧
      #(cyclotomicCoset 242 3 4) = 5 ∧ #(cyclotomicCoset 242 3 10) = 5 ∧
      Disjoint (cyclotomicCoset 242 3 2) (cyclotomicCoset 242 3 4) ∧
      Disjoint (cyclotomicCoset 242 3 2) (cyclotomicCoset 242 3 10) ∧
      Disjoint (cyclotomicCoset 242 3 4) (cyclotomicCoset 242 3 10) ∧
      (2 : ZMod 242) ∉ cyclotomicCoset 242 3 1 ∧
      (4 : ZMod 242) ∉ cyclotomicCoset 242 3 1 ∧
      (10 : ZMod 242) ∉ cyclotomicCoset 242 3 1 := by
  have h242 : (242 : ℕ) = 3 ^ (2 * 2 + 1) - 1 := by norm_num
  have h1 : #(cyclotomicCoset 242 3 1) = 5 := by
    have hcop : (3 : ℕ).Coprime 242 := by decide
    rw [card_cyclotomicCoset_of_isUnit hcop isUnit_one, h242,
      orderOf_natCast_pow_sub_one (by decide) (by decide)]
  refine ⟨h1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := card_cyclotomicCoset_one_add_pow_odd (p := 3) (t := 2) (i := 0)
      (by decide) (by decide)
    norm_num at h
    exact h
  · have h := card_cyclotomicCoset_one_add_pow_odd (p := 3) (t := 2) (i := 1)
      (by decide) (by decide)
    norm_num at h
    exact h
  · have h := card_cyclotomicCoset_one_add_pow_odd (p := 3) (t := 2) (i := 2)
      (by decide) (by decide)
    norm_num at h
    exact h
  · have h := disjoint_cyclotomicCoset_one_add_pow (p := 3) (m := 5) (i₁ := 0) (i₂ := 1)
      (by decide) (by decide) (by decide)
    norm_num at h
    exact h
  · have h := disjoint_cyclotomicCoset_one_add_pow (p := 3) (m := 5) (i₁ := 0) (i₂ := 2)
      (by decide) (by decide) (by decide)
    norm_num at h
    exact h
  · have h := disjoint_cyclotomicCoset_one_add_pow (p := 3) (m := 5) (i₁ := 1) (i₂ := 2)
      (by decide) (by decide) (by decide)
    norm_num at h
    exact h
  · have h := one_add_pow_notMem_cyclotomicCoset_one_of_three_le (p := 3) (m := 5)
      (i := 0) (by decide) (by decide)
    norm_num at h
    exact h
  · have h := one_add_pow_notMem_cyclotomicCoset_one_of_three_le (p := 3) (m := 5)
      (i := 1) (by decide) (by decide)
    norm_num at h
    exact h
  · have h := one_add_pow_notMem_cyclotomicCoset_one_of_three_le (p := 3) (m := 5)
      (i := 2) (by decide) (by decide)
    norm_num at h
    exact h

/-- Concrete witness for even $m = 4$ over $p = 3$ ($3^4 - 1 = 80$): $C_{3, 80}(2)$ and
$C_{3, 80}(4)$ have size $4$, while the half-exponent coset $C_{3, 80}(10)$ ($10 = 1 + 3^2$)
collapses to size $2$. -/
theorem cyclotomicCoset_eighty_witness :
    #(cyclotomicCoset 80 3 2) = 4 ∧ #(cyclotomicCoset 80 3 4) = 4 ∧
      #(cyclotomicCoset 80 3 10) = 2 ∧
      Disjoint (cyclotomicCoset 80 3 4) (cyclotomicCoset 80 3 10) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := card_cyclotomicCoset_one_add_pow_even_of_le (p := 3) (t := 1) (i := 0)
      (by decide) (by decide)
    norm_num at h
    exact h
  · have h := card_cyclotomicCoset_one_add_pow_even_of_le (p := 3) (t := 1) (i := 1)
      (by decide) (by decide)
    norm_num at h
    exact h
  · have h := card_cyclotomicCoset_one_add_pow_even_half (p := 3) (t := 1) (by decide)
    norm_num at h
    exact h
  · have h := disjoint_cyclotomicCoset_one_add_pow (p := 3) (m := 4) (i₁ := 1) (i₂ := 2)
      (by decide) (by decide) (by decide)
    norm_num at h
    exact h

/-- Binary witness for $p = 2, m = 4$ ($2^4 - 1 = 15$): $|C_{2, 15}(3)| = 4$, $|C_{2, 15}(5)| = 2$,
and $1 + 2^0 = 2 \in C_{2, 15}(1)$ (showing the necessity of $i \ge 1$ when $p = 2$). -/
theorem cyclotomicCoset_fifteen_witness :
    #(cyclotomicCoset 15 2 3) = 4 ∧ #(cyclotomicCoset 15 2 5) = 2 ∧
      ((1 + 2 ^ 0 : ℕ) : ZMod 15) ∈ cyclotomicCoset 15 2 1 := by
  refine ⟨?_, ?_, mem_cyclotomicCoset.mpr ⟨1, by decide⟩⟩
  · have h := card_cyclotomicCoset_one_add_pow_even_of_le (p := 2) (t := 1) (i := 1)
      (by decide) (by decide)
    norm_num at h
    exact h
  · have h := card_cyclotomicCoset_one_add_pow_even_half (p := 2) (t := 1) (by decide)
    norm_num at h
    exact h

end Witnesses

end ZMod
