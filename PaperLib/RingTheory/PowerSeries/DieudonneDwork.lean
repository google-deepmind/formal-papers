/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Expand
public import TauCeti.RingTheory.PowerSeries.Log.Basic
public import TauCeti.RingTheory.PowerSeries.Log.Eval
public import TauCeti.RingTheory.PowerSeries.Log.PiTopology

import Mathlib.NumberTheory.Padics.PadicVal.Basic
import TauCeti.RingTheory.PowerSeries.SubringCoeff
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# $p$-Local Rational Subrings, the Dieudonné–Dwork Lemma, and Gauss Congruences

For a natural number $p \in \mathbb{N}$, let $\mathbb{Z}_{(p)} \subseteq \mathbb{Q}$
(`Rat.locSubring p`) denote the subring of rational numbers whose canonical positive denominator
`x.den` is coprime to $p$. When $p$ is prime, $\mathbb{Z}_{(p)}$ is the discrete valuation subring
of $\mathbb{Q}$ localizing $\mathbb{Z}$ at $(p)$, with maximal ideal $p \mathbb{Z}_{(p)}$ and
$\mathbb{Z} \cap p \mathbb{Z}_{(p)} = p \mathbb{Z}$.

This module develops:
1. **$p$-local rational subrings and scaled congruence ideals**: `Rat.locSubring p`,
   `Rat.MemLocMultiple p m x` ($x \in m \mathbb{Z}_{(p)}$), and `Rat.locIdeal p m`, together with
   unit inversion (`x.num.natAbs.Coprime p → x⁻¹ ∈ ℤ_{(p)}`), intersection with $\mathbb{Z}$, and
   prime cancellation ($p x \in p \mathbb{Z}_{(p)} \iff x \in \mathbb{Z}_{(p)}$).
2. **Frobenius and Gauss congruences**: `Rat.FrobeniusCongruence p a`, `Rat.GaussCongruence p a`,
   `Rat.HasFrobeniusProperty a`, and `Rat.HasGaussProperty a`, plus non-vacuity and sharpness
   witnesses separating Gauss congruence from Frobenius congruence at a single prime ($p = 2$).
3. **Legendre valuation bounds**: `multiplicity p k! ≤ k - 1` and `multiplicity p k ≤ k - 1` for
   prime $p$ and $k \ge 1$, giving $p^{k - 1} / k! \in \mathbb{Z}_{(p)}$,
   $p^k / k! \in p \mathbb{Z}_{(p)}$, $p^{k - 1} / k \in \mathbb{Z}_{(p)}$, and
   $p^k / k \in p \mathbb{Z}_{(p)}$.
4. **Dieudonné–Dwork lemma over $\mathbb{Z}_{(p)}$**: for prime $p$ and $g \in \mathbb{Q}\llbracket
   X \rrbracket$ with $g(0) = 0$ and $F = \exp(g)$, the three-way equivalence between
   $F \in \mathbb{Z}_{(p)}\llbracket X \rrbracket$,
   $F(X)^p F(X^p)^{-1} \in 1 + p X \mathbb{Z}_{(p)}\llbracket X \rrbracket$, and
   $p g(X) - g(X^p) \in p \mathbb{Z}_{(p)}\llbracket X \rrbracket$, together with the sequence
   specialization `PowerSeries.forall_coeff_exp_sum_mem_locSubring_iff` characterizing
   $\exp(\sum_{n \ge 1} a_n X^n / n) \in \mathbb{Z}_{(p)}\llbracket X \rrbracket$ via
   $(\forall n \ge 1, a_n \in \mathbb{Z}_{(p)}) \wedge \mathrm{GaussCongruence}\; p\; a$, and the
   positive witness $\exp(\sum_{n \ge 1} X^n / n) = (1 - X)^{-1} \in \mathbb{Z}_{(p)}\llbracket X
   \rrbracket$ alongside the negative witness $\exp(X) \notin \mathbb{Z}_{(p)}\llbracket X
   \rrbracket$.

## Main declarations

* `Rat.locSubring`, `Rat.mem_locSubring_iff`, `Rat.MemLocMultiple`, `Rat.memLocMultiple_def`,
  `Rat.locIdeal`, `Rat.mem_locIdeal_iff`: $p$-local subring $\mathbb{Z}_{(p)} \subseteq \mathbb{Q}$
  and $m \mathbb{Z}_{(p)}$.
* `Rat.FrobeniusCongruence`, `Rat.GaussCongruence`, `Rat.HasFrobeniusProperty`,
  `Rat.HasGaussProperty`: $p$-local Frobenius and Gauss congruence predicates and cofinite-prime
  properties.
* `Nat.multiplicity_factorial_le_sub_one`, `Rat.pow_sub_one_div_factorial_mem_locSubring`,
  `Rat.pow_div_factorial_memLocMultiple`, `Rat.pow_sub_one_div_natCast_mem_locSubring`,
  `Rat.pow_div_natCast_memLocMultiple`: Legendre bounds in $\mathbb{Z}_{(p)}$.
* `PowerSeries.dieudonne_dwork_tfae`, `PowerSeries.forall_coeff_subst_exp_mem_locSubring_iff`,
  `PowerSeries.expDivisorLog`, `PowerSeries.forall_coeff_exp_sum_mem_locSubring_iff`: the
  Dieudonné–Dwork lemma and Gauss-congruence characterization of $p$-integral exponentials.

## References

* Alin Bostan, *An arithmetic characterization of some algebraic functions and a new proof of an
  algebraicity prediction by Golyshev*, arXiv:2408.13951 (2024) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open scoped PowerSeries

/-! ### 1. The $p$-local rational subring $\mathbb{Z}_{(p)} \subseteq \mathbb{Q}$ -/

namespace Rat

/-- The subring $\mathbb{Z}_{(p)} = \{x \in \mathbb{Q} \mid \gcd(\mathrm{den}(x), p) = 1\}$ of
rational numbers whose canonical denominator is coprime to `p`. -/
def locSubring (p : ℕ) : Subring ℚ where
  carrier := {x : ℚ | x.den.Coprime p}
  mul_mem' {x y} hx hy := (hx.mul_left hy).coprime_dvd_left (Rat.mul_den_dvd x y)
  one_mem' := by change (1 : ℚ).den.Coprime p; simp
  add_mem' {x y} hx hy := (hx.mul_left hy).coprime_dvd_left (Rat.add_den_dvd x y)
  zero_mem' := by change (0 : ℚ).den.Coprime p; simp
  neg_mem' {x} hx := by change (-x).den.Coprime p; simpa using hx

/-- Unfolding lemma for `Rat.locSubring`. -/
theorem locSubring_def (p : ℕ) :
    locSubring p =
      { carrier := {x : ℚ | x.den.Coprime p}
        mul_mem' := fun {x y} hx hy ↦ (hx.mul_left hy).coprime_dvd_left (Rat.mul_den_dvd x y)
        one_mem' := by change (1 : ℚ).den.Coprime p; simp
        add_mem' := fun {x y} hx hy ↦ (hx.mul_left hy).coprime_dvd_left (Rat.add_den_dvd x y)
        zero_mem' := by change (0 : ℚ).den.Coprime p; simp
        neg_mem' := fun {x} hx ↦ by change (-x).den.Coprime p; simpa using hx } := by
  rw [locSubring]

@[simp, grind =]
theorem mem_locSubring_iff {p : ℕ} {x : ℚ} : x ∈ locSubring p ↔ x.den.Coprime p := by
  rw [locSubring]
  rfl

/-- For prime `p`, a rational number lies in `locSubring p` iff `p` does not divide `x.den`. -/
theorem mem_locSubring_iff_not_dvd {p : ℕ} (hp : p.Prime) {x : ℚ} :
    x ∈ locSubring p ↔ ¬ p ∣ x.den := by
  rw [mem_locSubring_iff, Nat.coprime_comm, hp.coprime_iff_not_dvd]

/-- If the numerator of `x : ℚ` is coprime to `p`, then `x⁻¹ ∈ locSubring p`. -/
theorem inv_mem_locSubring_of_coprime_num {p : ℕ} {x : ℚ} (hcop : x.num.natAbs.Coprime p) :
    x⁻¹ ∈ locSubring p := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [mem_locSubring_iff, Rat.den_inv_of_ne_zero hx]
    exact hcop

/-- If `n : ℕ` is coprime to `p`, then `(n : ℚ)⁻¹ ∈ locSubring p`. -/
theorem inv_natCast_mem_locSubring {p n : ℕ} (hcop : n.Coprime p) :
    (n : ℚ)⁻¹ ∈ locSubring p := by
  rw [mem_locSubring_iff, Rat.inv_natCast_den]
  split_ifs
  · exact Nat.coprime_one_left p
  · exact hcop

/-- If `n.Coprime p` and `x ∈ locSubring p`, then `x / n ∈ locSubring p`. -/
theorem div_natCast_mem_locSubring {p n : ℕ} {x : ℚ} (hx : x ∈ locSubring p) (hcop : n.Coprime p) :
    x / (n : ℚ) ∈ locSubring p := by
  rw [div_eq_mul_inv]
  exact (locSubring p).mul_mem hx (inv_natCast_mem_locSubring hcop)

/-- Every rational `x ∈ locSubring p` can be written as `a / b` with `a : ℤ`, `b : ℕ`, `0 < b`,
and `b.Coprime p`. -/
theorem exists_int_div_nat_of_mem_locSubring {p : ℕ} {x : ℚ} (hx : x ∈ locSubring p) :
    ∃ (a : ℤ) (b : ℕ), 0 < b ∧ b.Coprime p ∧ x = (a : ℚ) / (b : ℚ) :=
  ⟨x.num, x.den, x.pos, hx, x.num_div_den.symm⟩

/-- Membership in the scaled $p$-local additive subgroup $m \mathbb{Z}_{(p)} = \{m z \mid z \in
\mathbb{Z}_{(p)}\} \subseteq \mathbb{Q}$. -/
def MemLocMultiple (p m : ℕ) (x : ℚ) : Prop :=
  ∃ z ∈ locSubring p, x = (m : ℚ) * z

theorem memLocMultiple_def (p m : ℕ) (x : ℚ) :
    MemLocMultiple p m x ↔ ∃ z ∈ locSubring p, x = (m : ℚ) * z := by
  rw [MemLocMultiple]

@[simp, grind =]
theorem memLocMultiple_one_iff {p : ℕ} {x : ℚ} :
    MemLocMultiple p 1 x ↔ x ∈ locSubring p := by
  rw [memLocMultiple_def]
  exact ⟨fun ⟨z, hz, h⟩ ↦ by simpa [h] using hz, fun hx ↦ ⟨x, hx, by simp⟩⟩

@[simp]
theorem memLocMultiple_zero_right (p m : ℕ) : MemLocMultiple p m 0 :=
  ⟨0, (locSubring p).zero_mem, by simp⟩

@[simp]
theorem memLocMultiple_zero_iff {p : ℕ} {x : ℚ} :
    MemLocMultiple p 0 x ↔ x = 0 := by
  rw [memLocMultiple_def]
  exact ⟨fun ⟨_, _, hx⟩ ↦ by simpa using hx, fun hx ↦ ⟨0, (locSubring p).zero_mem, by simp [hx]⟩⟩

/-- For `m ≠ 0`, `x ∈ m ℤ_{(p)}` iff `x / m ∈ ℤ_{(p)}`. -/
theorem memLocMultiple_iff_div_mem {p m : ℕ} (hm : m ≠ 0) {x : ℚ} :
    MemLocMultiple p m x ↔ x / (m : ℚ) ∈ locSubring p := by
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  rw [memLocMultiple_def]
  refine ⟨fun ⟨z, hz, hx⟩ ↦ ?_, fun h ↦ ⟨x / (m : ℚ), h, (mul_div_cancel₀ x hm0).symm⟩⟩
  rwa [hx, mul_div_cancel_left₀ z hm0]

/-- Every element of $m \mathbb{Z}_{(p)}$ lies in $\mathbb{Z}_{(p)}$. -/
theorem MemLocMultiple.mem_locSubring {p m : ℕ} {x : ℚ} (h : MemLocMultiple p m x) :
    x ∈ locSubring p := by
  rcases h with ⟨z, hz, rfl⟩
  exact (locSubring p).mul_mem (natCast_mem (locSubring p) m) hz

/-- Additive closure of $m \mathbb{Z}_{(p)}$. -/
theorem MemLocMultiple.add {p m : ℕ} {x y : ℚ} (hx : MemLocMultiple p m x)
    (hy : MemLocMultiple p m y) : MemLocMultiple p m (x + y) := by
  rcases hx with ⟨z₁, hz₁, rfl⟩
  rcases hy with ⟨z₂, hz₂, rfl⟩
  exact ⟨z₁ + z₂, (locSubring p).add_mem hz₁ hz₂, (mul_add _ _ _).symm⟩

/-- Negation closure of $m \mathbb{Z}_{(p)}$. -/
theorem MemLocMultiple.neg {p m : ℕ} {x : ℚ} (hx : MemLocMultiple p m x) :
    MemLocMultiple p m (-x) := by
  rcases hx with ⟨z, hz, rfl⟩
  exact ⟨-z, (locSubring p).neg_mem hz, (mul_neg _ _).symm⟩

/-- Subtraction closure of $m \mathbb{Z}_{(p)}$. -/
theorem MemLocMultiple.sub {p m : ℕ} {x y : ℚ} (hx : MemLocMultiple p m x)
    (hy : MemLocMultiple p m y) : MemLocMultiple p m (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

/-- Right scalar-multiplication closure of $m \mathbb{Z}_{(p)}$ by elements of
$\mathbb{Z}_{(p)}$. -/
theorem MemLocMultiple.mul_mem_locSubring_right {p m : ℕ} {x y : ℚ} (hx : MemLocMultiple p m x)
    (hy : y ∈ locSubring p) : MemLocMultiple p m (x * y) := by
  rcases hx with ⟨z, hz, rfl⟩
  exact ⟨z * y, (locSubring p).mul_mem hz hy, mul_assoc _ _ _⟩

/-- Left scalar-multiplication closure of $m \mathbb{Z}_{(p)}$ by elements of
$\mathbb{Z}_{(p)}$. -/
theorem MemLocMultiple.mul_mem_locSubring_left {p m : ℕ} {x y : ℚ} (hx : x ∈ locSubring p)
    (hy : MemLocMultiple p m y) : MemLocMultiple p m (x * y) := by
  rw [mul_comm]
  exact hy.mul_mem_locSubring_right hx

/-- Monotonicity in the modulus: if `d ∣ m`, then `m ℤ_{(p)} ⊆ d ℤ_{(p)}`. -/
theorem MemLocMultiple.of_dvd {p d m : ℕ} (hd : d ∣ m) {x : ℚ} (hx : MemLocMultiple p m x) :
    MemLocMultiple p d x := by
  rcases hd with ⟨k, rfl⟩
  rcases hx with ⟨z, hz, rfl⟩
  refine ⟨(k : ℚ) * z, (locSubring p).mul_mem (natCast_mem (locSubring p) k) hz, ?_⟩
  push_cast
  ring

/-- For nonzero `k : ℕ`, `(k : ℚ) * x ∈ (k * m) ℤ_{(p)}` if and only if `x ∈ m ℤ_{(p)}`. -/
theorem natCast_mul_memLocMultiple_iff {p m k : ℕ} (hk : k ≠ 0) {x : ℚ} :
    MemLocMultiple p (k * m) ((k : ℚ) * x) ↔ MemLocMultiple p m x := by
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  rw [memLocMultiple_def, memLocMultiple_def]
  refine ⟨fun ⟨z, hz, h⟩ ↦ ⟨z, hz, ?_⟩,
    fun ⟨z, hz, hxz⟩ ↦ ⟨z, hz, by rw [hxz]; push_cast; ring⟩⟩
  apply mul_left_cancel₀ hk0
  calc
    (k : ℚ) * x = ((k * m : ℕ) : ℚ) * z := h
    _ = (k : ℚ) * ((m : ℚ) * z) := by push_cast; ring

@[simp]
theorem mul_self_memLocMultiple_iff {p m : ℕ} (hm : m ≠ 0) {x : ℚ} :
    MemLocMultiple p m ((m : ℚ) * x) ↔ x ∈ locSubring p := by
  simpa using natCast_mul_memLocMultiple_iff (p := p) (m := 1) hm (x := x)

/-- If `n.Coprime p`, then `(n : ℚ) * x ∈ p ℤ_{(p)} ↔ x ∈ p ℤ_{(p)}`. -/
theorem natCast_mul_memLocMultiple_prime_iff_of_coprime {p n : ℕ} (hcop : n.Coprime p)
    (hn : n ≠ 0) {x : ℚ} :
    MemLocMultiple p p ((n : ℚ) * x) ↔ MemLocMultiple p p x := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mul_mem_locSubring_left (natCast_mem (locSubring p) n)⟩
  have hinv : (n : ℚ)⁻¹ ∈ locSubring p := inv_natCast_mem_locSubring hcop
  have hmul := h.mul_mem_locSubring_left hinv
  rwa [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn), one_mul] at hmul

/-- Intersection with $\mathbb{Z}$: `(z : ℚ) ∈ p ℤ_{(p)} ↔ (p : ℤ) ∣ z` for every `p : ℕ`. -/
@[simp]
theorem intCast_memLocMultiple_self_iff {p : ℕ} {z : ℤ} :
    MemLocMultiple p p (z : ℚ) ↔ (p : ℤ) ∣ z := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [Int.cast_eq_zero]
  · refine ⟨fun ⟨w, hw, hz⟩ ↦ ?_,
      fun ⟨q, hq⟩ ↦ ⟨q, intCast_mem (locSubring p) q, by push_cast [hq]; rfl⟩⟩
    have hw0 : (w.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr w.pos.ne'
    have hwd : (w.den : ℚ) * w = (w.num : ℚ) := by
      have hdiv := w.num_div_den
      calc
        (w.den : ℚ) * w = (w.den : ℚ) * ((w.num : ℚ) / (w.den : ℚ)) := by rw [hdiv]
        _ = (w.num : ℚ) := mul_div_cancel₀ _ hw0
    have hmul : (w.den : ℤ) * z = (p : ℤ) * w.num := by
      have hq : (w.den : ℚ) * (z : ℚ) = (p : ℚ) * (w.num : ℚ) := by
        rw [hz, ← mul_assoc, mul_comm (w.den : ℚ) (p : ℚ), mul_assoc, hwd]
      exact_mod_cast hq
    have hdvd_abs : p ∣ w.den * z.natAbs := by
      have h1 : (p : ℤ) ∣ (w.den : ℤ) * z := ⟨w.num, hmul⟩
      have h2 := Int.natAbs_dvd_natAbs.mpr h1
      simpa [Int.natAbs_mul] using h2
    exact Int.ofNat_dvd_left.mpr (hw.symm.dvd_of_dvd_mul_left hdvd_abs)

/-- The principal ideal `(m) \subseteq \mathbb{Z}_{(p)}$ attached to $m \in \mathbb{N}$. -/
def locIdeal (p m : ℕ) : Ideal (locSubring p) :=
  Ideal.span {(m : locSubring p)}

theorem locIdeal_def (p m : ℕ) :
    locIdeal p m = Ideal.span {(m : locSubring p)} := by
  rw [locIdeal]

@[simp, grind =]
theorem mem_locIdeal_iff {p m : ℕ} {x : locSubring p} :
    x ∈ locIdeal p m ↔ MemLocMultiple p m (x : ℚ) := by
  rw [locIdeal_def, Ideal.mem_span_singleton, memLocMultiple_def]
  refine ⟨fun ⟨z, hz⟩ ↦ ⟨z.val, z.property, by exact_mod_cast hz⟩, fun ⟨z, hz, hx⟩ ↦ ⟨⟨z, hz⟩, ?_⟩⟩
  ext
  exact hx

/-- Finite sums in `m ℤ_{(p)}`. -/
theorem MemLocMultiple.sum {ι : Type*} {p m : ℕ} (s : Finset ι) {f : ι → ℚ}
    (hf : ∀ i ∈ s, MemLocMultiple p m (f i)) :
    MemLocMultiple p m (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 2. Frobenius and Gauss congruences on rational sequences -/

/-- A sequence $a : \mathbb{N} \to \mathbb{Q}$ satisfies the $p$-local *Frobenius congruence* at `p`
if $a_{n p} - a_n \in p \mathbb{Z}_{(p)}$ for every integer $n \ge 1$. -/
def FrobeniusCongruence (p : ℕ) (a : ℕ → ℚ) : Prop :=
  ∀ ⦃n : ℕ⦄, 1 ≤ n → MemLocMultiple p p (a (n * p) - a n)

theorem frobeniusCongruence_def (p : ℕ) (a : ℕ → ℚ) :
    FrobeniusCongruence p a ↔ ∀ ⦃n : ℕ⦄, 1 ≤ n → MemLocMultiple p p (a (n * p) - a n) := by
  rw [FrobeniusCongruence]

/-- A sequence $a : \mathbb{N} \to \mathbb{Q}$ satisfies the $p$-local *Gauss congruence* at `p`
if $a_{n p} - a_n \in n p \mathbb{Z}_{(p)}$ for every integer $n \ge 1$. -/
def GaussCongruence (p : ℕ) (a : ℕ → ℚ) : Prop :=
  ∀ ⦃n : ℕ⦄, 1 ≤ n → MemLocMultiple p (n * p) (a (n * p) - a n)

theorem gaussCongruence_def (p : ℕ) (a : ℕ → ℚ) :
    GaussCongruence p a ↔ ∀ ⦃n : ℕ⦄, 1 ≤ n → MemLocMultiple p (n * p) (a (n * p) - a n) := by
  rw [GaussCongruence]

/-- Every sequence satisfying the $p$-local Gauss congruence at `p` also satisfies the $p$-local
Frobenius congruence at `p`. -/
theorem GaussCongruence.frobeniusCongruence {p : ℕ} {a : ℕ → ℚ} (h : GaussCongruence p a) :
    FrobeniusCongruence p a :=
  fun _ hn ↦ (h hn).of_dvd (dvd_mul_left p _)

/-- Equivalent division form of the $p$-local Gauss congruence:
$\frac{1}{n}(a_{n p} - a_n) \in p \mathbb{Z}_{(p)}$ for all $n \ge 1$. -/
theorem gaussCongruence_iff_div {p : ℕ} {a : ℕ → ℚ} :
    GaussCongruence p a ↔
      ∀ ⦃n : ℕ⦄, 1 ≤ n → MemLocMultiple p p ((a (n * p) - a n) / (n : ℚ)) := by
  refine ⟨fun h n hn ↦ ?_, fun h n hn ↦ ?_⟩
  · have hn0 : n ≠ 0 := by omega
    have hnq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    rw [← natCast_mul_memLocMultiple_iff hn0, mul_div_cancel₀ _ hnq]
    exact h hn
  · have hn0 : n ≠ 0 := by omega
    have hnq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    have hmul := (natCast_mul_memLocMultiple_iff hn0).mpr (h hn)
    rwa [mul_div_cancel₀ _ hnq] at hmul

/-- For an integer sequence $z : \mathbb{N} \to \mathbb{Z}$, the $p$-local Frobenius congruence
holds iff $p \mid (z_{n p} - z_n)$ in $\mathbb{Z}$ for all $n \ge 1$. -/
theorem frobeniusCongruence_intCast_iff {p : ℕ} {z : ℕ → ℤ} :
    FrobeniusCongruence p (fun n ↦ (z n : ℚ)) ↔ ∀ ⦃n : ℕ⦄, 1 ≤ n → (p : ℤ) ∣ z (n * p) - z n := by
  simp only [frobeniusCongruence_def, ← Int.cast_sub, intCast_memLocMultiple_self_iff]

/-- A sequence $a : \mathbb{N} \to \mathbb{Q}$ has the *Frobenius congruence property* (for almost
all primes) if there exists a threshold $B \in \mathbb{N}$ such that $a$ satisfies
`FrobeniusCongruence p a` for every prime $p \ge B$. -/
def HasFrobeniusProperty (a : ℕ → ℚ) : Prop :=
  ∃ B : ℕ, ∀ p : ℕ, p.Prime → B ≤ p → FrobeniusCongruence p a

theorem hasFrobeniusProperty_def (a : ℕ → ℚ) :
    HasFrobeniusProperty a ↔ ∃ B : ℕ, ∀ p : ℕ, p.Prime → B ≤ p → FrobeniusCongruence p a := by
  rw [HasFrobeniusProperty]

/-- A sequence $a : \mathbb{N} \to \mathbb{Q}$ has the *Gauss property* if there exists a threshold
$B \in \mathbb{N}$ such that $a$ satisfies `GaussCongruence p a` for every prime $p \ge B$. -/
def HasGaussProperty (a : ℕ → ℚ) : Prop :=
  ∃ B : ℕ, ∀ p : ℕ, p.Prime → B ≤ p → GaussCongruence p a

theorem hasGaussProperty_def (a : ℕ → ℚ) :
    HasGaussProperty a ↔ ∃ B : ℕ, ∀ p : ℕ, p.Prime → B ≤ p → GaussCongruence p a := by
  rw [HasGaussProperty]

/-- The Gauss property implies the Frobenius congruence property for almost all primes. -/
theorem HasGaussProperty.hasFrobeniusProperty {a : ℕ → ℚ} (h : HasGaussProperty a) :
    HasFrobeniusProperty a := by
  rcases h with ⟨B, hB⟩
  exact ⟨B, fun p hp hBp ↦ (hB p hp hBp).frobeniusCongruence⟩

/-- Constant sequences satisfy `GaussCongruence p` at every `p` and `HasGaussProperty`. -/
theorem gaussCongruence_const (p : ℕ) (c : ℚ) : GaussCongruence p (fun _ ↦ c) :=
  fun _ _ ↦ by simp

/-- Every constant rational sequence has the Gauss property (`Rat.HasGaussProperty`). -/
theorem hasGaussProperty_const (c : ℚ) : HasGaussProperty (fun _ ↦ c) :=
  ⟨0, fun p _ _ ↦ gaussCongruence_const p c⟩

/-- Single-prime separation witness ($p = 2$): there exists an integer sequence satisfying
`FrobeniusCongruence 2 a` while failing `GaussCongruence 2 a`. -/
theorem exists_frobeniusCongruence_and_not_gaussCongruence :
    ∃ a : ℕ → ℚ, FrobeniusCongruence 2 a ∧ ¬ GaussCongruence 2 a := by
  refine ⟨fun n ↦ if n = 4 then 2 else 0, ?_, ?_⟩
  · intro n _
    change MemLocMultiple 2 2 ((if n * 2 = 4 then (2 : ℚ) else 0) - if n = 4 then 2 else 0)
    by_cases hn2 : n = 2
    · subst hn2
      norm_num
      exact ⟨1, (locSubring 2).one_mem, by norm_num⟩
    · by_cases hn4 : n = 4
      · subst hn4
        norm_num
        exact ⟨-1, (locSubring 2).neg_mem (locSubring 2).one_mem, by norm_num⟩
      · have hmul : n * 2 ≠ 4 := by omega
        simp [hn4, hmul]
  · intro h
    have h2 := h (by decide : 1 ≤ 2)
    rcases h2 with ⟨z, hz, hzq⟩
    have hz_half : z = (1 : ℚ) / 2 := by
      have h4 : (2 : ℚ) = 4 * z := by simpa using hzq
      linarith
    rw [hz_half, mem_locSubring_iff] at hz
    norm_num at hz

/-- Negative witness for `HasFrobeniusProperty`: the sequence $a_n = n$ does not satisfy
`HasFrobeniusProperty`. -/
theorem not_hasFrobeniusProperty_natCast : ¬ HasFrobeniusProperty (fun n : ℕ ↦ (n : ℚ)) := by
  rintro ⟨B, hB⟩
  obtain ⟨p, hBp, hp⟩ := Nat.exists_infinite_primes (max B 3)
  have hf := hB p hp ((le_max_left B 3).trans hBp) (by decide : 1 ≤ 1)
  have hcast : (((1 * p : ℕ) : ℚ) - ((1 : ℕ) : ℚ)) = ((p - 1 : ℤ) : ℚ) := by push_cast; ring
  rw [hcast, intCast_memLocMultiple_self_iff] at hf
  have hp3 : 3 ≤ p := (le_max_right B 3).trans hBp
  have hdvd1 : (p : ℤ) ∣ 1 := by
    have hp_self : (p : ℤ) ∣ (p : ℤ) := dvd_refl _
    have hsub := dvd_sub hp_self hf
    simpa using hsub
  have hp_le : (p : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hdvd1
  omega

/-- Negative witness for `HasGaussProperty`: the sequence $a_n = n$ does not satisfy
`HasGaussProperty`. -/
theorem not_hasGaussProperty_natCast : ¬ HasGaussProperty (fun n : ℕ ↦ (n : ℚ)) :=
  fun h ↦ not_hasFrobeniusProperty_natCast h.hasFrobeniusProperty

end Rat

/-! ### 3. Legendre valuation bounds for prime powers over factorials and integers -/

/-- **Legendre bound for factorials**: for any prime `p` and `k ≥ 1`,
`multiplicity p k.factorial ≤ k - 1`. -/
theorem Nat.multiplicity_factorial_le_sub_one {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    multiplicity p k.factorial ≤ k - 1 := by
  have hleg := hp.sub_one_mul_multiplicity_factorial (n := k)
  have hpos : 1 ≤ (p.digits k).sum :=
    (Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero p (by omega))).trans_le
      (List.le_sum_of_mem (List.getLast_mem (Nat.digits_ne_nil_iff_ne_zero.mpr (by omega))))
  have hp1 : 1 ≤ p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hmul : multiplicity p k.factorial ≤ (p - 1) * multiplicity p k.factorial :=
    Nat.le_mul_of_pos_left _ hp1
  omega

/-- For any prime `p` and `k ≥ 1`, `multiplicity p k ≤ k - 1`. -/
theorem Nat.multiplicity_le_sub_one {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    multiplicity p k ≤ k - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hdvd : p ^ multiplicity p k ∣ k.factorial :=
    (pow_multiplicity_dvd p k).trans (Nat.dvd_factorial hk (le_refl k))
  exact ((multiplicity_dvd_iff_le (Nat.factorial_ne_zero k)).mp hdvd).trans
    (Nat.multiplicity_factorial_le_sub_one hp hk)

namespace Rat

private lemma pow_div_natCast_mem_locSubring_of_multiplicity_le {p m e : ℕ} (hp : p.Prime)
    (hm : m ≠ 0) (hle : multiplicity p m ≤ e) :
    ((p : ℚ) ^ e) / (m : ℚ) ∈ locSubring p := by
  have : Fact p.Prime := ⟨hp⟩
  set v := multiplicity p m
  have hdvd : p ^ v ∣ m := pow_multiplicity_dvd p m
  rcases hdvd with ⟨q, hq⟩
  have hnotdvd : ¬ p ∣ q := by
    intro hpq
    rcases hpq with ⟨r, rfl⟩
    have hpv1 : p ^ (v + 1) ∣ m := ⟨r, by rw [hq, pow_succ]; ring⟩
    have hle' : v + 1 ≤ v := (multiplicity_dvd_iff_le hm).mp hpv1
    omega
  have hcop : q.Coprime p := Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr hnotdvd)
  have hpow : (p : ℚ) ^ e = (p : ℚ) ^ v * (p : ℚ) ^ (e - v) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  have hpv0 : (p : ℚ) ^ v ≠ 0 := pow_ne_zero v (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hrew : ((p : ℚ) ^ e) / (m : ℚ) = ((p ^ (e - v) : ℕ) : ℚ) / (q : ℚ) := by
    rw [hpow, hq, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      mul_div_mul_left _ _ hpv0]
  rw [hrew]
  exact div_natCast_mem_locSubring (natCast_mem (locSubring p) _) hcop

/-- For prime `p` and `k ≥ 1`, `p ^ (k - 1) / k! ∈ ℤ_{(p)}`. -/
theorem pow_sub_one_div_factorial_mem_locSubring {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    ((p : ℚ) ^ (k - 1)) / (k.factorial : ℚ) ∈ locSubring p :=
  pow_div_natCast_mem_locSubring_of_multiplicity_le hp (Nat.factorial_ne_zero k)
    (Nat.multiplicity_factorial_le_sub_one hp hk)

/-- For prime `p` and `k ≥ 1`, `p ^ k / k! ∈ p ℤ_{(p)}`. -/
theorem pow_div_factorial_memLocMultiple {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    MemLocMultiple p p (((p : ℚ) ^ k) / (k.factorial : ℚ)) := by
  refine ⟨((p : ℚ) ^ (k - 1)) / (k.factorial : ℚ),
    pow_sub_one_div_factorial_mem_locSubring hp hk, ?_⟩
  rw [← mul_div_assoc, ← pow_succ', show k - 1 + 1 = k by omega]

/-- For prime `p` and `k ≥ 1`, `p ^ (k - 1) / k ∈ ℤ_{(p)}`. -/
theorem pow_sub_one_div_natCast_mem_locSubring {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    ((p : ℚ) ^ (k - 1)) / (k : ℚ) ∈ locSubring p :=
  pow_div_natCast_mem_locSubring_of_multiplicity_le hp (by omega)
    (Nat.multiplicity_le_sub_one hp hk)

/-- For prime `p` and `k ≥ 1`, `p ^ k / k ∈ p ℤ_{(p)}`. -/
theorem pow_div_natCast_memLocMultiple {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    MemLocMultiple p p (((p : ℚ) ^ k) / (k : ℚ)) := by
  refine ⟨((p : ℚ) ^ (k - 1)) / (k : ℚ), pow_sub_one_div_natCast_mem_locSubring hp hk, ?_⟩
  rw [← mul_div_assoc, ← pow_succ', show k - 1 + 1 = k by omega]

end Rat

/-! ### 4. Formal exponential identities and the Dieudonné–Dwork lemma over $\mathbb{Z}_{(p)}$ -/

namespace PowerSeries

section ExpIdentities

private lemma expand_subst_exp {A : Type*} [CommRing A] [Algebra ℚ A] {g : A⟦X⟧}
    (hg : constantCoeff g = 0) {m : ℕ} (hm : m ≠ 0) :
    expand m hm ((exp A).subst g) = (exp A).subst (expand m hm g) := by
  rw [expand_apply, expand_apply, subst_comp_subst_apply (.of_constantCoeff_zero' hg) (.X_pow hm)]

end ExpIdentities

section LocSubringHelpers

private lemma coeff_pow_mem_subring {S : Type*} [CommRing S] {R : Subring S} {f : S⟦X⟧}
    (hf : ∀ n, coeff n f ∈ R) (k : ℕ) :
    ∀ n, coeff n (f ^ k) ∈ R := by
  induction k with
  | zero =>
    intro n
    rw [pow_zero, coeff_one]
    split_ifs
    · exact R.one_mem
    · exact R.zero_mem
  | succ k ih =>
    intro n
    rw [pow_succ, coeff_mul]
    exact R.sum_mem fun x _ ↦ R.mul_mem (ih x.1) (hf x.2)

private lemma coeff_inv_mem_subring_of_constantCoeff_eq_one {K : Type*} [Field K] {R : Subring K}
    {f : K⟦X⟧} (hf0 : constantCoeff f = 1) (hf : ∀ n, coeff n f ∈ R) :
    ∀ n, coeff n f⁻¹ ∈ R := by
  refine coeff_mem_of_coeff_mul_mem (m := 0) (D := f)
    (fun _ hi ↦ absurd hi (Nat.not_lt_zero _)) ?_ hf ?_
  · rwa [coeff_zero_eq_constantCoeff_apply]
  · intro n
    have hmul : f⁻¹ * f = 1 := f.inv_mul_cancel (by simp [hf0])
    rw [hmul, coeff_one]
    split_ifs
    · exact R.one_mem
    · exact R.zero_mem

private lemma coeff_pow_p_sub_expand_memLocMultiple {p : ℕ} (hp : p.Prime) {F : ℚ⟦X⟧}
    (hF : ∀ n, coeff n F ∈ Rat.locSubring p) (n : ℕ) :
    Rat.MemLocMultiple p p (coeff n (F ^ p - expand p hp.ne_zero F)) := by
  have : Fact p.Prime := ⟨hp⟩
  let G : (Rat.locSubring p)⟦X⟧ := mk fun m ↦ ⟨coeff m F, hF m⟩
  have hG : map (Rat.locSubring p).subtype G = F := by
    ext m
    simp [G]
  let red : Rat.locSubring p →+* ZMod p :=
    { toFun x := (x.val.num : ZMod p) * ((x.val.den : ZMod p))⁻¹
      map_one' := by simp
      map_zero' := by simp
      map_add' x y := by
        have hx_ne : (x.val.den : ZMod p) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]
          exact (Rat.mem_locSubring_iff_not_dvd hp).mp x.property
        have hy_ne : (y.val.den : ZMod p) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]
          exact (Rat.mem_locSubring_iff_not_dvd hp).mp y.property
        have hxy_ne : ((x + y).val.den : ZMod p) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]
          exact (Rat.mem_locSubring_iff_not_dvd hp).mp (x + y).property
        have hsum_q : ((x + y).val.num : ℚ) * (x.val.den : ℚ) * (y.val.den : ℚ) =
            ((x.val.num * y.val.den + y.val.num * x.val.den) : ℚ) * ((x + y).val.den : ℚ) := by
          have hx0 : (x.val.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.val.pos.ne'
          have hy0 : (y.val.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.val.pos.ne'
          have hxy0 : ((x + y).val.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (x + y).val.pos.ne'
          have eq1 : (x + y).val * ((x + y).val.den : ℚ) = ((x + y).val.num : ℚ) := by
            calc
              (x + y).val * ((x + y).val.den : ℚ) =
                  (((x + y).val.num : ℚ) / ((x + y).val.den : ℚ)) * ((x + y).val.den : ℚ) := by
                rw [(x + y).val.num_div_den]
              _ = ((x + y).val.num : ℚ) := div_mul_cancel₀ _ hxy0
          have eq2 : x.val * (x.val.den : ℚ) = (x.val.num : ℚ) := by
            calc
              x.val * (x.val.den : ℚ) = ((x.val.num : ℚ) / (x.val.den : ℚ)) * (x.val.den : ℚ) := by
                rw [x.val.num_div_den]
              _ = (x.val.num : ℚ) := div_mul_cancel₀ _ hx0
          have eq3 : y.val * (y.val.den : ℚ) = (y.val.num : ℚ) := by
            calc
              y.val * (y.val.den : ℚ) = ((y.val.num : ℚ) / (y.val.den : ℚ)) * (y.val.den : ℚ) := by
                rw [y.val.num_div_den]
              _ = (y.val.num : ℚ) := div_mul_cancel₀ _ hy0
          calc
            ((x + y).val.num : ℚ) * (x.val.den : ℚ) * (y.val.den : ℚ)
                = ((x.val + y.val) * ((x +
                  y).val.den : ℚ)) * (x.val.den : ℚ) * (y.val.den : ℚ) := by
                  rw [← eq1]; rfl
              _ = ((x.val * (x.val.den : ℚ)) * (y.val.den : ℚ) +
                    (y.val * (y.val.den : ℚ)) * (x.val.den : ℚ)) * ((x + y).val.den : ℚ) := by ring
              _ = ((x.val.num * y.val.den + y.val.num * x.val.den) : ℚ) * ((x +
                y).val.den : ℚ) := by
                  rw [eq2, eq3]
        have hsum_z : (x + y).val.num * (x.val.den : ℤ) * (y.val.den : ℤ) =
            (x.val.num * (y.val.den : ℤ) + y.val.num * (x.val.den : ℤ)) * ((x +
              y).val.den : ℤ) := by
          exact_mod_cast hsum_q
        have hsum_m := congrArg (Int.castRingHom (ZMod p)) hsum_z
        simp only [map_mul, map_add, eq_intCast, Int.cast_natCast] at hsum_m
        field_simp [hx_ne, hy_ne, hxy_ne]
        linear_combination hsum_m
      map_mul' x y := by
        have hx_ne : (x.val.den : ZMod p) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]
          exact (Rat.mem_locSubring_iff_not_dvd hp).mp x.property
        have hy_ne : (y.val.den : ZMod p) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]
          exact (Rat.mem_locSubring_iff_not_dvd hp).mp y.property
        have hxy_ne : ((x * y).val.den : ZMod p) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]
          exact (Rat.mem_locSubring_iff_not_dvd hp).mp (x * y).property
        have hmul_q : ((x * y).val.num : ℚ) * (x.val.den : ℚ) * (y.val.den : ℚ) =
            (x.val.num : ℚ) * (y.val.num : ℚ) * ((x * y).val.den : ℚ) := by
          have hx0 : (x.val.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.val.pos.ne'
          have hy0 : (y.val.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.val.pos.ne'
          have hxy0 : ((x * y).val.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (x * y).val.pos.ne'
          have eq1 : (x * y).val * ((x * y).val.den : ℚ) = ((x * y).val.num : ℚ) := by
            calc
              (x * y).val * ((x * y).val.den : ℚ) =
                  (((x * y).val.num : ℚ) / ((x * y).val.den : ℚ)) * ((x * y).val.den : ℚ) := by
                rw [(x * y).val.num_div_den]
              _ = ((x * y).val.num : ℚ) := div_mul_cancel₀ _ hxy0
          have eq2 : x.val * (x.val.den : ℚ) = (x.val.num : ℚ) := by
            calc
              x.val * (x.val.den : ℚ) = ((x.val.num : ℚ) / (x.val.den : ℚ)) * (x.val.den : ℚ) := by
                rw [x.val.num_div_den]
              _ = (x.val.num : ℚ) := div_mul_cancel₀ _ hx0
          have eq3 : y.val * (y.val.den : ℚ) = (y.val.num : ℚ) := by
            calc
              y.val * (y.val.den : ℚ) = ((y.val.num : ℚ) / (y.val.den : ℚ)) * (y.val.den : ℚ) := by
                rw [y.val.num_div_den]
              _ = (y.val.num : ℚ) := div_mul_cancel₀ _ hy0
          calc
            ((x * y).val.num : ℚ) * (x.val.den : ℚ) * (y.val.den : ℚ)
                = ((x.val * y.val) * ((x * y).val.den : ℚ)) * (x.val.den : ℚ) * (y.val.den : ℚ)
                  := by
                  rw [← eq1]; rfl
              _ = (x.val * (x.val.den : ℚ)) * (y.val * (y.val.den : ℚ)) * ((x * y).val.den : ℚ) :=
                by
                ring
              _ = (x.val.num : ℚ) * (y.val.num : ℚ) * ((x * y).val.den : ℚ) := by rw [eq2, eq3]
        have hmul_z : (x * y).val.num * (x.val.den : ℤ) * (y.val.den : ℤ) =
            x.val.num * y.val.num * ((x * y).val.den : ℤ) := by
          exact_mod_cast hmul_q
        have hmul_m := congrArg (Int.castRingHom (ZMod p)) hmul_z
        simp only [map_mul, eq_intCast, Int.cast_natCast] at hmul_m
        field_simp [hx_ne, hy_ne, hxy_ne]
        linear_combination hmul_m }
  have hred_ker : ∀ x : Rat.locSubring p, red x = 0 → Rat.MemLocMultiple p p x.val := by
    intro x hx0
    have hden_ne : (x.val.den : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact (Rat.mem_locSubring_iff_not_dvd hp).mp x.property
    have hnum0 : (x.val.num : ZMod p) = 0 := by
      have hm : (x.val.num : ZMod p) * (x.val.den : ZMod p)⁻¹ = 0 := hx0
      exact (mul_eq_zero.mp hm).resolve_right (inv_ne_zero hden_ne)
    obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x.val.num p).mp hnum0
    refine ⟨(q : ℚ) / (x.val.den : ℚ),
      Rat.div_natCast_mem_locSubring (intCast_mem (Rat.locSubring p) q) x.property, ?_⟩
    calc
      x.val = (x.val.num : ℚ) / (x.val.den : ℚ) := x.val.num_div_den.symm
      _ = (p : ℚ) * ((q : ℚ) / (x.val.den : ℚ)) := by
        rw [hq, Int.cast_mul, Int.cast_natCast, mul_div_assoc]
  have hmod : map red (G ^ p - expand p hp.ne_zero G) = 0 := by
    rw [map_sub, map_pow, map_expand]
    have hcard : Fintype.card (ZMod p) = p := ZMod.card p
    have hexp : expand p hp.ne_zero (map red G) = (map red G) ^ p := by
      have hfc := FiniteField.PowerSeries.expand_card (K := ZMod p) (map red G)
      simpa [hcard] using hfc
    rw [hexp, sub_self]
  have hcoeff0 : red (coeff n (G ^ p - expand p hp.ne_zero G)) = 0 := by
    rw [← coeff_map, hmod, map_zero]
  have hsub_eq : (coeff n (G ^ p - expand p hp.ne_zero G)).val =
      coeff n (F ^ p - expand p hp.ne_zero F) := by
    rw [← hG]
    change (Rat.locSubring p).subtype (coeff n (G ^ p - expand p hp.ne_zero G)) =
      coeff n (map (Rat.locSubring p).subtype G ^ p -
        expand p hp.ne_zero (map (Rat.locSubring p).subtype G))
    rw [← map_pow, ← map_expand, ← map_sub, coeff_map]
  rw [← hsub_eq]
  exact hred_ker _ hcoeff0

end LocSubringHelpers

/-! ### The Dieudonné–Dwork theorem -/

/-- Direction `(a) → (b)` of the Dieudonné–Dwork lemma: if $F \in \mathbb{Z}_{(p)}\llbracket X
\rrbracket$ has constant term $1$, then $F(X)^p F(X^p)^{-1} - 1 \in p X \mathbb{Z}_{(p)}\llbracket X
\rrbracket$. -/
theorem dieudonne_dwork_quotient_of_mem_locSubring {p : ℕ} (hp : p.Prime) {F : ℚ⟦X⟧}
    (hF0 : constantCoeff F = 1) (hF : ∀ n, coeff n F ∈ Rat.locSubring p) :
    ∀ n, 1 ≤ n → Rat.MemLocMultiple p p (coeff n (F ^ p * (expand p hp.ne_zero F)⁻¹ - 1)) := by
  intro n _
  have hexp0 : constantCoeff (expand p hp.ne_zero F) = 1 := by
    rw [constantCoeff_expand, hF0]
  have hexp_mem : ∀ k, coeff k (expand p hp.ne_zero F) ∈ Rat.locSubring p :=
    (forall_coeff_expand_mem_iff hp.ne_zero).mpr hF
  have hinv_mem : ∀ k, coeff k (expand p hp.ne_zero F)⁻¹ ∈ Rat.locSubring p :=
    coeff_inv_mem_subring_of_constantCoeff_eq_one hexp0 hexp_mem
  have hrew : F ^ p * (expand p hp.ne_zero F)⁻¹ - 1 =
      (F ^ p - expand p hp.ne_zero F) * (expand p hp.ne_zero F)⁻¹ := by
    rw [sub_mul, (expand p hp.ne_zero F).mul_inv_cancel (by simp [hexp0])]
  rw [hrew, coeff_mul]
  exact Rat.MemLocMultiple.sum _ fun x _ ↦
    (coeff_pow_p_sub_expand_memLocMultiple hp hF x.1).mul_mem_locSubring_right (hinv_mem x.2)

/-- Direction `(b) → (c)` of the Dieudonné–Dwork lemma: if $g \in \mathbb{Q}\llbracket X \rrbracket$
has $g(0) = 0$, $F = \exp(g)$, and $F(X)^p F(X^p)^{-1} - 1 \in p X \mathbb{Z}_{(p)}\llbracket X
\rrbracket$, then $p g(X) - g(X^p) \in p \mathbb{Z}_{(p)}\llbracket X \rrbracket$. -/
theorem dieudonne_dwork_log_of_quotient {p : ℕ} (hp : p.Prime) {g : ℚ⟦X⟧}
    (hg0 : constantCoeff g = 0)
    (hquot : ∀ n, 1 ≤ n → Rat.MemLocMultiple p p
      (coeff n (((exp ℚ).subst g) ^ p * (expand p hp.ne_zero ((exp ℚ).subst g))⁻¹ - 1))) :
    ∀ n, Rat.MemLocMultiple p p (coeff n ((p : ℚ) • g - expand p hp.ne_zero g)) := by
  set F := (exp ℚ).subst g
  have hF0 : constantCoeff F = 1 := constantCoeff_subst_exp hg0
  have hexp0 : constantCoeff (expand p hp.ne_zero g) = 0 := by rw [constantCoeff_expand, hg0]
  have hlin0 : constantCoeff ((p : ℚ) • g - expand p hp.ne_zero g) = 0 := by
    simp [hg0, hexp0]
  have hFpow : F ^ p * (expand p hp.ne_zero F)⁻¹ =
      (exp ℚ).subst ((p : ℚ) • g - expand p hp.ne_zero g) := by
    have hexpF : expand p hp.ne_zero F = (exp ℚ).subst (expand p hp.ne_zero g) :=
      expand_subst_exp hg0 hp.ne_zero
    have hFexp0 : constantCoeff (expand p hp.ne_zero F) = 1 := by
      rw [constantCoeff_expand, hF0]
    apply ((isUnit_iff_constantCoeff.mpr (hFexp0 ▸ isUnit_one)).mul_right_cancel)
    rw [mul_assoc, (expand p hp.ne_zero F).inv_mul_cancel (by simp [hFexp0]), mul_one,
      hexpF, ← subst_exp_add (.of_constantCoeff_zero' hlin0) (.of_constantCoeff_zero' hexp0),
      sub_add_cancel]
    have hpsmul : ((p : ℚ) • g : ℚ⟦X⟧) = p • g := by ext k; simp [nsmul_eq_mul]
    rw [hpsmul, TauCeti.subst_exp_nsmul (.of_constantCoeff_zero' hg0) p]
  set U := F ^ p * (expand p hp.ne_zero F)⁻¹ - 1
  have hU0 : constantCoeff U = 0 := by
    dsimp only [U]
    rw [hFpow, map_sub, constantCoeff_subst_exp hlin0, map_one, sub_self]
  let W : ℚ⟦X⟧ := mk fun n ↦ if n = 0 then 0 else coeff n U / (p : ℚ)
  have hW0 : constantCoeff W = 0 := by simp [W, ← coeff_zero_eq_constantCoeff_apply]
  have hW_mem : ∀ k, coeff k W ∈ Rat.locSubring p := by
    intro k
    rw [coeff_mk]
    split_ifs with hk
    · exact (Rat.locSubring p).zero_mem
    · exact (Rat.memLocMultiple_iff_div_mem hp.ne_zero).mp (hquot k (by omega))
  have hp0_q : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hU_eq : U = C (p : ℚ) * W := by
    ext k
    rcases eq_or_ne k 0 with rfl | hk
    · simp [coeff_zero_eq_constantCoeff_apply, hU0, hW0]
    · simp only [coeff_C_mul, W, coeff_mk, hk, ↓reduceIte]
      exact (mul_div_cancel₀ _ hp0_q).symm
  have hlog_eq : (p : ℚ) • g - expand p hp.ne_zero g = (log ℚ).subst U := by
    have h1 : logOf (F ^ p * (expand p hp.ne_zero F)⁻¹) =
        (p : ℚ) • g - expand p hp.ne_zero g := by
      rw [hFpow, logOf_subst_exp hlin0]
    rw [← h1, logOf_eq]
  intro n
  rw [hlog_eq, coeff_subst_eq_sum_range (log ℚ) hU0 n]
  refine Rat.MemLocMultiple.sum _ fun k _ ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · have hpowU : U ^ k = C ((p : ℚ) ^ k) * W ^ k := by
      rw [hU_eq, mul_pow, ← map_pow]
    simp only [smul_eq_mul, coeff_log, hk0, ↓reduceIte, Algebra.algebraMap_self, RingHom.id_apply,
      hpowU, coeff_C_mul]
    have hrew : ((-1 : ℚ) ^ (k + 1) / (k : ℚ)) * ((p : ℚ) ^ k * coeff n (W ^ k)) =
        (((p : ℚ) ^ k) / (k : ℚ)) * ((-1 : ℚ) ^ (k + 1) * coeff n (W ^ k)) := by ring
    rw [hrew]
    refine (Rat.pow_div_natCast_memLocMultiple hp (by omega)).mul_mem_locSubring_right ?_
    exact (Rat.locSubring p).mul_mem
      (by have : (-1 : ℚ) ^ (k + 1) = (((-1 : ℤ) ^ (k + 1) : ℤ) : ℚ) := by push_cast; rfl
          rw [this]; exact intCast_mem (Rat.locSubring p) _)
      (coeff_pow_mem_subring hW_mem k n)

private lemma coeff_exp_C_mul_memLocMultiple {p : ℕ} (hp : p.Prime) {h : ℚ⟦X⟧}
    (hh0 : constantCoeff h = 0) (hh_mem : ∀ n, coeff n h ∈ Rat.locSubring p)
    {k : ℕ} (hk : 1 ≤ k) :
    Rat.MemLocMultiple p p (coeff k ((exp ℚ).subst (C (p : ℚ) * h))) := by
  have hCh0 : constantCoeff (C (p : ℚ) * h) = 0 := by simp [hh0]
  rw [coeff_subst_eq_sum_range (exp ℚ) hCh0 k]
  have hmem0 : (0 : ℕ) ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
  rw [← Finset.add_sum_erase _ _ hmem0]
  have hk_ne : k ≠ 0 := by omega
  have ht0 : coeff 0 (exp ℚ) • coeff k ((C (p : ℚ) * h) ^ 0) = 0 := by
    simp [pow_zero, coeff_one, hk_ne]
  rw [ht0, zero_add]
  refine Rat.MemLocMultiple.sum _ fun j hj ↦ ?_
  have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
  have hpow : (C (p : ℚ) * h) ^ j = C ((p : ℚ) ^ j) * h ^ j := by
    rw [mul_pow, ← map_pow]
  rw [smul_eq_mul, coeff_exp, Algebra.algebraMap_self, RingHom.id_apply, hpow, coeff_C_mul]
  have hrew : (1 / (j.factorial : ℚ)) * ((p : ℚ) ^ j * coeff k (h ^ j)) =
      (((p : ℚ) ^ j) / (j.factorial : ℚ)) * coeff k (h ^ j) := by ring
  rw [hrew]
  exact (Rat.pow_div_factorial_memLocMultiple hp (by omega)).mul_mem_locSubring_right
    (coeff_pow_mem_subring hh_mem j k)

private lemma coeff_add_pow_p_split {p m : ℕ} (hp : p.Prime) (hm : 0 < m) {F P : ℚ⟦X⟧}
    (hP0 : constantCoeff P = 1) (hP_lt : ∀ k < m, coeff k P = coeff k F) (hPm : coeff m P = 0) :
    coeff m (F ^ p) = coeff m (P ^ p) + (p : ℚ) * coeff m F := by
  let R : ℚ⟦X⟧ := F - P
  have hR_lt : ∀ k < m, coeff k R = 0 := fun k hk ↦ by
    simp [R, hP_lt k hk]
  have hR_m : coeff m R = coeff m F := by
    simp [R, hPm]
  have hR2_mul : ∀ S : ℚ⟦X⟧, coeff m (R ^ 2 * S) = 0 := by
    intro S
    have hR2 : ∀ k ≤ m, coeff k (R ^ 2) = 0 := fun k hk ↦ by
      rw [sq, coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hsum : x.1 + x.2 = k := Finset.mem_antidiagonal.mp hx
      by_cases hx1 : x.1 < m
      · rw [hR_lt x.1 hx1, zero_mul]
      · rw [hR_lt x.2 (by omega), mul_zero]
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hsum : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
    rw [hR2 x.1 (by omega), zero_mul]
  have hsplit : F = R + P := by dsimp only [R]; ring
  conv_lhs => rw [hsplit, add_pow, map_sum]
  have h2p : 2 ≤ p := hp.two_le
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : 0 < p + 1)),
    ← Finset.add_sum_erase _ _
      (Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega : 1 < p + 1)⟩)]
  have hrest : ∑ i ∈ ((Finset.range (p + 1)).erase 0).erase 1,
      coeff m (R ^ i * P ^ (p - i) * (p.choose i : ℚ⟦X⟧)) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi1 : i ≠ 1 := (Finset.mem_erase.mp hi).1
    have hi0 : i ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have hfac : R ^ i * P ^ (p - i) * (p.choose i : ℚ⟦X⟧) =
        R ^ 2 * (R ^ (i - 2) * P ^ (p - i) * (p.choose i : ℚ⟦X⟧)) := by
      rw [← mul_assoc, ← mul_assoc, ← pow_add, show 2 + (i - 2) = i by omega]
    rw [hfac]
    exact hR2_mul _
  rw [hrest, add_zero]
  have ht0 : coeff m (R ^ 0 * P ^ (p - 0) * (p.choose 0 : ℚ⟦X⟧)) = coeff m (P ^ p) := by
    simp
  have ht1 : coeff m (R ^ 1 * P ^ (p - 1) * (p.choose 1 : ℚ⟦X⟧)) = (p : ℚ) * coeff m F := by
    rw [pow_one, Nat.choose_one_right, mul_comm _ (p : ℚ⟦X⟧),
      ← map_natCast (C (R := ℚ)) p, coeff_C_mul, coeff_mul, Finset.sum_eq_single (m, 0)]
    · rw [hR_m, coeff_zero_eq_constantCoeff_apply, map_pow, hP0, one_pow, mul_one]
    · intro x hx hne
      have hsum : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
      have hx1 : x.1 < m := by
        by_contra hge
        exact hne (Prod.ext (by omega) (by omega))
      rw [hR_lt x.1 hx1, zero_mul]
    · intro hm0
      exact absurd (Finset.mem_antidiagonal.mpr (add_zero m)) hm0
  rw [ht0, ht1]

/-- Direction `(c) → (a)` of the Dieudonné–Dwork lemma: if $g \in \mathbb{Q}\llbracket X \rrbracket$
has $g(0) = 0$ and $p g(X) - g(X^p) \in p \mathbb{Z}_{(p)}\llbracket X \rrbracket$, then
$F = \exp(g) \in \mathbb{Z}_{(p)}\llbracket X \rrbracket$. -/
theorem dieudonne_dwork_mem_locSubring_of_log {p : ℕ} (hp : p.Prime) {g : ℚ⟦X⟧}
    (hg0 : constantCoeff g = 0)
    (hlog : ∀ n, Rat.MemLocMultiple p p (coeff n ((p : ℚ) • g - expand p hp.ne_zero g))) :
    ∀ n, coeff n ((exp ℚ).subst g) ∈ Rat.locSubring p := by
  set F := (exp ℚ).subst g
  have hF0 : constantCoeff F = 1 := constantCoeff_subst_exp hg0
  have hexp0 : constantCoeff (expand p hp.ne_zero g) = 0 := by rw [constantCoeff_expand, hg0]
  have hlin0 : constantCoeff ((p : ℚ) • g - expand p hp.ne_zero g) = 0 := by
    simp [hg0, hexp0]
  let h : ℚ⟦X⟧ :=
    mk fun n ↦ if n = 0 then 0 else coeff n ((p : ℚ) • g - expand p hp.ne_zero g) / (p : ℚ)
  have hh0 : constantCoeff h = 0 := by simp [h, ← coeff_zero_eq_constantCoeff_apply]
  have hh_mem : ∀ n, coeff n h ∈ Rat.locSubring p := fun n ↦ by
    rw [coeff_mk]
    split_ifs with hn
    · exact (Rat.locSubring p).zero_mem
    · exact (Rat.memLocMultiple_iff_div_mem hp.ne_zero).mp (hlog n)
  have hph_eq : (p : ℚ) • g - expand p hp.ne_zero g = C (p : ℚ) * h := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [coeff_zero_eq_constantCoeff_apply, hlin0, hh0]
    · simp only [coeff_C_mul, h, coeff_mk, hn, ↓reduceIte]
      exact (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hp.ne_zero)).symm
  have hCh0 : constantCoeff (C (p : ℚ) * h) = 0 := by simp [hh0]
  set U := (exp ℚ).subst (C (p : ℚ) * h)
  have hU0 : constantCoeff U = 1 := constantCoeff_subst_exp hCh0
  have hF_eq : F ^ p = U * expand p hp.ne_zero F := by
    have hexpF : expand p hp.ne_zero F = (exp ℚ).subst (expand p hp.ne_zero g) :=
      expand_subst_exp hg0 hp.ne_zero
    rw [hexpF, ← subst_exp_add (.of_constantCoeff_zero' hCh0) (.of_constantCoeff_zero' hexp0),
      ← hph_eq, sub_add_cancel]
    have hpsmul : ((p : ℚ) • g : ℚ⟦X⟧) = p • g := by ext k; simp [nsmul_eq_mul]
    rw [hpsmul, TauCeti.subst_exp_nsmul (.of_constantCoeff_zero' hg0) p]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · rw [coeff_zero_eq_constantCoeff_apply, hF0]
      exact (Rat.locSubring p).one_mem
    · set m := n + 1
      let P : ℚ⟦X⟧ := mk fun k ↦ if k < m then coeff k F else 0
      have hP_mem : ∀ k, coeff k P ∈ Rat.locSubring p := fun k ↦ by
        rw [coeff_mk]
        split_ifs with hk
        · exact ih k hk
        · exact (Rat.locSubring p).zero_mem
      have hm_pos : 0 < m := Nat.succ_pos n
      have hP0 : constantCoeff P = 1 := by
        simp [P, ← coeff_zero_eq_constantCoeff_apply, hm_pos, hF0]
      have hlhs : coeff m (F ^ p) = coeff m (P ^ p) + (p : ℚ) * coeff m F :=
        coeff_add_pow_p_split hp hm_pos hP0 (fun k hk ↦ by simp [P, hk]) (by simp [P])
      have hexp_eq_P : coeff m (expand p hp.ne_zero F) = coeff m (expand p hp.ne_zero P) := by
        rw [coeff_expand, coeff_expand]
        split_ifs with hdvd
        · simp [P, Nat.div_lt_self (by omega) hp.one_lt]
        · rfl
      have hrhs : coeff m (F ^ p) =
          coeff m (expand p hp.ne_zero P) +
            ∑ x ∈ (Finset.antidiagonal m).erase (0, m),
              coeff x.1 U * coeff x.2 (expand p hp.ne_zero F) := by
        rw [hF_eq, coeff_mul,
          ← Finset.add_sum_erase _ _
            ((Finset.mem_antidiagonal (n := m) (a := (0, m))).mpr (zero_add m)),
          coeff_zero_eq_constantCoeff_apply, hU0, one_mul, hexp_eq_P]
      have hpF_eq : (p : ℚ) * coeff m F =
          (coeff m (expand p hp.ne_zero P) - coeff m (P ^ p)) +
            ∑ x ∈ (Finset.antidiagonal m).erase (0, m),
              coeff x.1 U * coeff x.2 (expand p hp.ne_zero F) := by
        linarith
      have hpF_mem : Rat.MemLocMultiple p p ((p : ℚ) * coeff m F) := by
        rw [hpF_eq]
        refine Rat.MemLocMultiple.add ?_ ?_
        · have hdiff := (coeff_pow_p_sub_expand_memLocMultiple hp hP_mem m).neg
          rwa [map_sub, neg_sub] at hdiff
        · refine Rat.MemLocMultiple.sum _ fun x hx ↦ ?_
          have hne : x ≠ (0, m) := (Finset.mem_erase.mp hx).1
          have hsum : x.1 + x.2 = m := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
          have hx1_pos : 1 ≤ x.1 := by
            by_contra h0
            exact hne (Prod.ext (by omega) (by omega))
          refine (coeff_exp_C_mul_memLocMultiple hp hh0 hh_mem hx1_pos).mul_mem_locSubring_right ?_
          rw [coeff_expand]
          split_ifs with hdvd
          · exact ih (x.2 / p) ((Nat.div_le_self x.2 p).trans_lt (by omega))
          · exact (Rat.locSubring p).zero_mem
      exact (Rat.mul_self_memLocMultiple_iff hp.ne_zero).mp hpF_mem

/-- **Dieudonné–Dwork Lemma over $\mathbb{Z}_{(p)}$** (three-way equivalence): for any prime `p` and
any $g \in \mathbb{Q}\llbracket X \rrbracket$ with $g(0) = 0$, setting $F = \exp(g)$, the following
are equivalent:
1. $F \in \mathbb{Z}_{(p)}\llbracket X \rrbracket$;
2. $F(X)^p F(X^p)^{-1} - 1 \in p X \mathbb{Z}_{(p)}\llbracket X \rrbracket$;
3. $p g(X) - g(X^p) \in p \mathbb{Z}_{(p)}\llbracket X \rrbracket$. -/
theorem dieudonne_dwork_tfae {p : ℕ} (hp : p.Prime) {g : ℚ⟦X⟧} (hg0 : constantCoeff g = 0) :
    List.TFAE
      [ ∀ n, coeff n ((exp ℚ).subst g) ∈ Rat.locSubring p,
        ∀ n, 1 ≤ n → Rat.MemLocMultiple p p
          (coeff n (((exp ℚ).subst g) ^ p * (expand p hp.ne_zero ((exp ℚ).subst g))⁻¹ - 1)),
        ∀ n, Rat.MemLocMultiple p p (coeff n ((p : ℚ) • g - expand p hp.ne_zero g)) ] := by
  tfae_have 1 → 2 := dieudonne_dwork_quotient_of_mem_locSubring hp (constantCoeff_subst_exp hg0)
  tfae_have 2 → 3 := dieudonne_dwork_log_of_quotient hp hg0
  tfae_have 3 → 1 := dieudonne_dwork_mem_locSubring_of_log hp hg0
  tfae_finish

/-- Direct equivalence `(a) ↔ (c)` of the Dieudonné–Dwork lemma over $\mathbb{Z}_{(p)}$. -/
theorem forall_coeff_subst_exp_mem_locSubring_iff {p : ℕ} (hp : p.Prime) {g : ℚ⟦X⟧}
    (hg0 : constantCoeff g = 0) :
    (∀ n, coeff n ((exp ℚ).subst g) ∈ Rat.locSubring p) ↔
      (∀ n, Rat.MemLocMultiple p p (coeff n ((p : ℚ) • g - expand p hp.ne_zero g))) :=
  ⟨fun h ↦ dieudonne_dwork_log_of_quotient hp hg0
      (dieudonne_dwork_quotient_of_mem_locSubring hp (constantCoeff_subst_exp hg0) h),
    dieudonne_dwork_mem_locSubring_of_log hp hg0⟩

/-! ### Sequence specialization: $\exp(\sum_{n \ge 1} a_n X^n / n)$ and Gauss congruences -/

/-- The logarithmic series $\sum_{n = 1}^\infty a_n \frac{X^n}{n} \in \mathbb{Q}\llbracket X
\rrbracket$ attached to a sequence $a : \mathbb{N} \to \mathbb{Q}$ (with zero constant term,
independent of $a_0$). -/
def expDivisorLog (a : ℕ → ℚ) : ℚ⟦X⟧ :=
  mk fun n ↦ if n = 0 then 0 else a n / (n : ℚ)

theorem expDivisorLog_def (a : ℕ → ℚ) :
    expDivisorLog a = mk fun n ↦ if n = 0 then 0 else a n / (n : ℚ) := by
  rw [expDivisorLog]

@[simp, grind =]
theorem coeff_expDivisorLog (a : ℕ → ℚ) (n : ℕ) :
    coeff n (expDivisorLog a) = if n = 0 then 0 else a n / (n : ℚ) := by
  rw [expDivisorLog_def, coeff_mk]

@[simp]
theorem constantCoeff_expDivisorLog (a : ℕ → ℚ) :
    constantCoeff (expDivisorLog a) = 0 := by
  simp [← coeff_zero_eq_constantCoeff_apply]

/-- **Dieudonné–Dwork Criterion for $\exp(\sum_{n \ge 1} a_n X^n / n)$**: for any prime `p` and any
rational sequence $a : \mathbb{N} \to \mathbb{Q}$, the exponential series
$\exp(\sum_{n \ge 1} a_n X^n / n)$ has all coefficients in $\mathbb{Z}_{(p)}$ if and only if
$a_n \in \mathbb{Z}_{(p)}$ for all $n \ge 1$ and $a$ satisfies `Rat.GaussCongruence p a`
($a_{n p} - a_n \in n p \mathbb{Z}_{(p)}$ for all $n \ge 1$). -/
theorem forall_coeff_exp_sum_mem_locSubring_iff {p : ℕ} (hp : p.Prime) (a : ℕ → ℚ) :
    (∀ n, coeff n ((exp ℚ).subst (expDivisorLog a)) ∈ Rat.locSubring p) ↔
      (∀ ⦃n : ℕ⦄, 1 ≤ n → a n ∈ Rat.locSubring p) ∧ Rat.GaussCongruence p a := by
  rw [forall_coeff_subst_exp_mem_locSubring_iff hp (constantCoeff_expDivisorLog a),
    Rat.gaussCongruence_iff_div]
  have hcoeff_not_dvd : ∀ {n : ℕ}, 1 ≤ n → ¬ p ∣ n →
      coeff n ((p : ℚ) • expDivisorLog a - expand p hp.ne_zero (expDivisorLog a)) =
        (p : ℚ) * (a n / (n : ℚ)) := by
    intro n hn hnd
    have hn0 : n ≠ 0 := by omega
    simp [coeff_expDivisorLog, hn0, coeff_expand_of_not_dvd p hp.ne_zero _ hnd]
  have hcoeff_mul : ∀ {k : ℕ}, 1 ≤ k →
      coeff (k * p) ((p : ℚ) • expDivisorLog a - expand p hp.ne_zero (expDivisorLog a)) =
        (a (k * p) - a k) / (k : ℚ) := by
    intro k hk
    have hk_ne : k ≠ 0 := by omega
    have hkp0 : k * p ≠ 0 := Nat.mul_ne_zero hk_ne hp.ne_zero
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk_ne
    rw [map_sub, coeff_smul, smul_eq_mul, coeff_expDivisorLog, ite_eq_right_iff.mpr fun h ↦
        (hkp0 h).elim,
      mul_comm k p, coeff_expand_mul p hp.ne_zero, mul_comm p k,
      coeff_expDivisorLog, ite_eq_right_iff.mpr fun h ↦ (hk_ne h).elim, Nat.cast_mul]
    field_simp [hp0, hk0]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hint, hgauss⟩ n ↦ ?_⟩
  · intro n hn
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hdvd : p ∣ n
      · rcases hdvd with ⟨k, rfl⟩
        have hk1 : 1 ≤ k := by
          rcases k with _ | k
          · simp at hn
          · omega
        have hk_lt : k < p * k := by
          have := hp.one_lt
          nlinarith
        have hak : a k ∈ Rat.locSubring p := ih k hk_lt hk1
        have hkp := h (k * p)
        rw [hcoeff_mul hk1] at hkp
        have hdiff : a (k * p) - a k ∈ Rat.locSubring p := by
          have hmul := hkp.mem_locSubring
          have hprod := (Rat.locSubring p).mul_mem hmul (natCast_mem (Rat.locSubring p) k)
          rwa [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))] at hprod
        have heq : a (p * k) = a k + (a (k * p) - a k) := by rw [mul_comm p k]; ring
        rw [heq]
        exact (Rat.locSubring p).add_mem hak hdiff
      · have hn_mem := h n
        rw [hcoeff_not_dvd hn hdvd, Rat.mul_self_memLocMultiple_iff hp.ne_zero] at hn_mem
        have hprod := (Rat.locSubring p).mul_mem hn_mem (natCast_mem (Rat.locSubring p) n)
        rwa [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))] at hprod
  · intro k hk
    have hkp := h (k * p)
    rwa [hcoeff_mul hk] at hkp
  · rcases eq_or_ne n 0 with rfl | hn0
    · simp [coeff_zero_eq_constantCoeff_apply]
    · by_cases hdvd : p ∣ n
      · rcases hdvd with ⟨k, rfl⟩
        have hk1 : 1 ≤ k := by
          rcases k with _ | k
          · simp at hn0
          · omega
        rw [mul_comm p k, hcoeff_mul hk1]
        exact hgauss hk1
      · have hn1 : 1 ≤ n := by omega
        rw [hcoeff_not_dvd hn1 hdvd, Rat.mul_self_memLocMultiple_iff hp.ne_zero]
        have hcop : n.Coprime p := Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr hdvd)
        exact Rat.div_natCast_mem_locSubring (hint hn1) hcop

/-! ### Non-vacuity and sharpness witnesses -/

/-- Positive witness: for the constant sequence $a_n = 1$, $\exp(\sum_{n \ge 1} X^n / n)$ lies in
$\mathbb{Z}_{(p)}\llbracket X \rrbracket$ for every prime `p`. -/
theorem coeff_exp_expDivisorLog_one_mem_locSubring {p : ℕ} (hp : p.Prime) (n : ℕ) :
    coeff n ((exp ℚ).subst (expDivisorLog fun _ ↦ 1)) ∈ Rat.locSubring p :=
  (forall_coeff_exp_sum_mem_locSubring_iff hp (fun _ ↦ 1)).mpr
    ⟨fun _ _ ↦ (Rat.locSubring p).one_mem, Rat.gaussCongruence_const p 1⟩ n

/-- Negative witness: for every prime `p`, the formal exponential $\exp(X) \in \mathbb{Q}\llbracket
X \rrbracket$ does *not* lie in $\mathbb{Z}_{(p)}\llbracket X \rrbracket$ (its $p$-th coefficient
$1 / p!$ has denominator divisible by `p`). -/
theorem not_forall_coeff_exp_mem_locSubring {p : ℕ} (hp : p.Prime) :
    ¬ ∀ n, coeff n (exp ℚ) ∈ Rat.locSubring p := by
  intro h
  have hp_mem := h p
  have hp_fac_ne : p.factorial ≠ 0 := Nat.factorial_ne_zero p
  rw [coeff_exp, Algebra.algebraMap_self, RingHom.id_apply, one_div,
    Rat.mem_locSubring_iff_not_dvd hp, Rat.inv_natCast_den,
    ite_eq_right_iff.mpr fun h0 ↦ (hp_fac_ne h0).elim] at hp_mem
  exact hp_mem (Nat.dvd_factorial hp.pos (le_refl p))

end PowerSeries
