module

public import PaperLib.NumberTheory.Supercongruence.PadicCongruence
public import Mathlib.RingTheory.AdjoinRoot

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Cyclotomic Pochhammer Perturbation Congruences and Monic Base-Change Descent

This module develops cyclotomic Pochhammer perturbation congruences over commutative rings,
the $p$-local rational subring $\mathbb{Z}_{(p)} \subseteq \mathbb{Q}$, and monic polynomial
base-change descent used in supercongruence proofs:

1. **Pure commutative-ring Pochhammer perturbation congruences**:
   for any commutative ring $R$ and root-of-unity factor identity
   $\prod_{r < m} (u + v \zeta^r) = u^m - (-v)^m$, the product of shifted rising Pochhammer
   values satisfies
   $t^m \mid \prod_{r < m} (a + b \zeta^r t)_k - ((a)_k)^m$
   (`NumberTheory.ascPochhammer_prod_roots_mod`), specializing to order-$2$ and order-$4$ Gaussian
   perturbations (`NumberTheory.ascPochhammer_mul_sub_add_mod`,
   `NumberTheory.ascPochhammer_mul_imag_mod`, `NumberTheory.ascPochhammer_prod_fourth_roots_mod`)
   and order-$5$ cyclotomic perturbations (`NumberTheory.ascPochhammer_prod_fifth_roots_mod`),
   together with the $5$th-cyclotomic triple product identity
   (`NumberTheory.fifth_root_triple_prod`).
2. **Local rational subring $\mathbb{Z}_{(p)}$ (`Rat.pLocalSubring`)**:
   packages `Rat.IsModIntegral p` as a `Subring ℚ`, characterizing units at prime $p$
   (`Rat.pLocalSubring_isUnit_iff`), unit lifting across congruence modulo $p$
   (`Rat.pLocalSubring_isUnit_of_dvd_sub`), and equivalence between divisibility by $p^m$ in
   $\mathbb{Z}_{(p)}$ and `Rat.QModEq (p ^ m)` (`Rat.pLocalSubring_pow_dvd_iff`).
3. **Monic polynomial extension descent**:
   establishes the injective base-change homomorphism
   `NumberTheory.monicAdjoinToRat` from $\mathbb{Z}_{(p)}[X]/(f)$ into $\mathbb{Q}[X]/(f)$
   (`NumberTheory.monicAdjoinToRat_injective`) and divisibility descent from monic extensions
   back to the base ring (`NumberTheory.monicAdjoin_dvd_of_dvd`,
   `NumberTheory.monicAdjoin_pow_dvd_of_dvd`).
4. **Concrete non-vacuity witness**:
   verifies $1/5 \in \mathbb{Z}_{(7)}$ and $1/7 \notin \mathbb{Z}_{(7)}$
   (`Rat.one_div_five_mem_pLocalSubring_seven_and_not_mem`).

## Main declarations

- `NumberTheory.ascPochhammer_prod_roots_mod`, `NumberTheory.ascPochhammer_mul_sub_add_mod`,
  `NumberTheory.ascPochhammer_mul_imag_mod`, `NumberTheory.ascPochhammer_prod_fourth_roots_mod`,
  `NumberTheory.ascPochhammer_prod_fifth_roots_mod`, `NumberTheory.fifth_root_triple_prod`:
  general and cyclotomic Pochhammer perturbation congruences over commutative rings.
- `Rat.pLocalSubring`, `Rat.pLocalSubring_def`, `Rat.mem_pLocalSubring_iff`,
  `Rat.one_div_five_mem_pLocalSubring_seven_and_not_mem`, `Rat.pLocalSubring_isUnit_iff`,
  `Rat.pLocalSubring_isUnit_of_dvd_sub`, `Rat.pLocalSubring_pow_dvd_iff`:
  the $p$-local rational subring and its unit and prime-power divisibility API.
- `NumberTheory.monicAdjoinToRat_eval₂`, `NumberTheory.monicAdjoinToRat`,
  `NumberTheory.monicAdjoinToRat_def`, `NumberTheory.monicAdjoinToRat_of`,
  `NumberTheory.monicAdjoinToRat_root`, `NumberTheory.monicAdjoinToRat_mk`,
  `NumberTheory.monicAdjoinToRat_injective`, `NumberTheory.monicAdjoin_dvd_of_dvd`,
  `NumberTheory.monicAdjoin_pow_dvd_of_dvd`:
  base-change injectivity and divisibility descent for monic extensions of $\mathbb{Z}_{(p)}$.

## References

* Victor J. W. Guo, Ji-Cai Liu, Michael J. Schlosser, *An extension of a supercongruence of Long
  and Ramakrishna*, arXiv:2012.13672 (2020) (source licensed under CC0 1.0).
-/

@[expose] public section

open Polynomial

namespace NumberTheory

/-! ### Pure Commutative-Ring Pochhammer Perturbation Congruences -/

private lemma dvd_sub_mul_of_dvd_sub {R : Type*} [CommRing R] {d a a₀ b b₀ : R}
    (ha : d ∣ a - a₀) (hb : d ∣ b - b₀) : d ∣ a * b - a₀ * b₀ := by
  have hsplit : a * b - a₀ * b₀ = (a - a₀) * b + a₀ * (b - b₀) := by ring
  rw [hsplit]
  exact dvd_add (dvd_mul_of_dvd_left ha b) (dvd_mul_of_dvd_right hb a₀)

/-- General $m$-th root-of-unity Pochhammer perturbation congruence: in any commutative ring $R$,
if $\prod_{r < m} (u + v \zeta^r) = u^m - (-v)^m$ for all $u, v \in R$, then
$t^m \mid \prod_{r < m} (a + b \zeta^r t)_k - ((a)_k)^m$ for all $a, b, t \in R$ and
$k \in \mathbb{N}$. -/
theorem ascPochhammer_prod_roots_mod {R : Type*} [CommRing R] {m : ℕ} {ζ : R}
    (hζ : ∀ u v : R, ∏ r ∈ Finset.range m, (u + v * ζ ^ r) = u ^ m - (-v) ^ m)
    (a b t : R) (k : ℕ) :
    t ^ m ∣ (∏ r ∈ Finset.range m, (ascPochhammer R k).eval (a + b * ζ ^ r * t)) -
      ((ascPochhammer R k).eval a) ^ m := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hprod :
        ∏ r ∈ Finset.range m, (ascPochhammer R (k + 1)).eval (a + b * ζ ^ r * t) =
          (∏ r ∈ Finset.range m, (ascPochhammer R k).eval (a + b * ζ ^ r * t)) *
            ∏ r ∈ Finset.range m, ((a + (k : R)) + (b * t) * ζ ^ r) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [ascPochhammer_succ_eval]
      ring
    have hstep :
        t ^ m ∣ (∏ r ∈ Finset.range m, ((a + (k : R)) + (b * t) * ζ ^ r)) -
          (a + (k : R)) ^ m := by
      rw [hζ (a + (k : R)) (b * t)]
      refine ⟨-((-b) ^ m), ?_⟩
      have hneg : (-(b * t)) ^ m = (-b) ^ m * t ^ m := by
        rw [show -(b * t) = (-b) * t by ring, mul_pow]
      rw [hneg]
      ring
    rw [hprod, ascPochhammer_succ_eval, mul_pow]
    exact dvd_sub_mul_of_dvd_sub ih hstep

/-- Second-order Pochhammer perturbation congruence: in any commutative ring $R$,
$t^2 \mid (a + b t)_k (a - b t)_k - ((a)_k)^2$. -/
theorem ascPochhammer_mul_sub_add_mod {R : Type*} [CommRing R] (a b t : R) (k : ℕ) :
    t ^ 2 ∣ (ascPochhammer R k).eval (a + b * t) * (ascPochhammer R k).eval (a - b * t) -
      ((ascPochhammer R k).eval a) ^ 2 := by
  have hζ : ∀ u v : R, ∏ r ∈ Finset.range 2, (u + v * (-1 : R) ^ r) = u ^ 2 - (-v) ^ 2 := by
    intro u v
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, pow_zero, pow_one]
    ring
  have h := ascPochhammer_prod_roots_mod hζ a b t k
  have hEq :
      (∏ r ∈ Finset.range 2, (ascPochhammer R k).eval (a + b * (-1 : R) ^ r * t)) =
        (ascPochhammer R k).eval (a + b * t) * (ascPochhammer R k).eval (a - b * t) := by
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, pow_zero, pow_one, one_mul, mul_one]
    congr 1
    ring_nf
  rwa [hEq] at h

/-- Second-order imaginary Pochhammer perturbation congruence: in any commutative ring $R$,
$t^2 \mid (a + b i t)_k (a - b i t)_k - ((a)_k)^2$. -/
theorem ascPochhammer_mul_imag_mod {R : Type*} [CommRing R] (a b i t : R) (k : ℕ) :
    t ^ 2 ∣ (ascPochhammer R k).eval (a + b * i * t) * (ascPochhammer R k).eval (a - b * i * t) -
      ((ascPochhammer R k).eval a) ^ 2 :=
  ascPochhammer_mul_sub_add_mod a (b * i) t k

/-- Fourth-order Gaussian Pochhammer perturbation congruence: in any commutative ring $R$ with
$i^2 = -1$, $t^4 \mid (a + b t)_k (a - b t)_k (a + b i t)_k (a - b i t)_k - ((a)_k)^4$. -/
theorem ascPochhammer_prod_fourth_roots_mod {R : Type*} [CommRing R] {i : R} (hi : i ^ 2 = -1)
    (a b t : R) (k : ℕ) :
    t ^ 4 ∣ (ascPochhammer R k).eval (a + b * t) * (ascPochhammer R k).eval (a - b * t) *
        (ascPochhammer R k).eval (a + b * i * t) * (ascPochhammer R k).eval (a - b * i * t) -
      ((ascPochhammer R k).eval a) ^ 4 := by
  have hi3 : i ^ 3 = -i := by linear_combination i * hi
  have hζ : ∀ u v : R, ∏ r ∈ Finset.range 4, (u + v * i ^ r) = u ^ 4 - (-v) ^ 4 := by
    intro u v
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, pow_zero, pow_one, one_mul, mul_one]
    rw [hi, hi3]
    linear_combination (v ^ 4 - u ^ 2 * v ^ 2) * hi
  have h := ascPochhammer_prod_roots_mod hζ a b t k
  have hEq :
      (∏ r ∈ Finset.range 4, (ascPochhammer R k).eval (a + b * i ^ r * t)) =
        (ascPochhammer R k).eval (a + b * t) * (ascPochhammer R k).eval (a - b * t) *
          (ascPochhammer R k).eval (a + b * i * t) * (ascPochhammer R k).eval (a - b * i * t) := by
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, pow_zero, pow_one, one_mul, mul_one]
    rw [hi, hi3]
    have h2 : a + b * (-1) * t = a - b * t := by ring
    have h3 : a + b * (-i) * t = a - b * i * t := by ring
    rw [h2, h3]
    ring
  rwa [hEq] at h

/-- Fifth-order cyclotomic Pochhammer perturbation congruence: in any commutative ring $R$ with
$1 + \zeta + \zeta^2 + \zeta^3 + \zeta^4 = 0$,
$t^5 \mid \prod_{r = 0}^{4} (a + b \zeta^r t)_k - ((a)_k)^5$. -/
theorem ascPochhammer_prod_fifth_roots_mod {R : Type*} [CommRing R] {ζ : R}
    (hζ : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0) (a b t : R) (k : ℕ) :
    t ^ 5 ∣ (ascPochhammer R k).eval (a + b * t) * (ascPochhammer R k).eval (a + b * ζ * t) *
        (ascPochhammer R k).eval (a + b * ζ ^ 2 * t) *
        (ascPochhammer R k).eval (a + b * ζ ^ 3 * t) *
        (ascPochhammer R k).eval (a + b * ζ ^ 4 * t) -
      ((ascPochhammer R k).eval a) ^ 5 := by
  have h5 : ζ ^ 5 = 1 := by linear_combination (ζ - 1) * hζ
  have h6 : ζ ^ 6 = ζ := by rw [show ζ ^ 6 = ζ ^ 5 * ζ by ring, h5, one_mul]
  have h7 : ζ ^ 7 = ζ ^ 2 := by rw [show ζ ^ 7 = ζ ^ 5 * ζ ^ 2 by ring, h5, one_mul]
  have h8 : ζ ^ 8 = ζ ^ 3 := by rw [show ζ ^ 8 = ζ ^ 5 * ζ ^ 3 by ring, h5, one_mul]
  have h9 : ζ ^ 9 = ζ ^ 4 := by rw [show ζ ^ 9 = ζ ^ 5 * ζ ^ 4 by ring, h5, one_mul]
  have h10 : ζ ^ 10 = 1 := by rw [show ζ ^ 10 = (ζ ^ 5) ^ 2 by ring, h5, one_pow]
  have hProd : ∀ u v : R, ∏ r ∈ Finset.range 5, (u + v * ζ ^ r) = u ^ 5 - (-v) ^ 5 := by
    intro u v
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, pow_zero, pow_one, one_mul, mul_one]
    ring_nf
    rw [h10, h9, h8, h7, h6, h5]
    linear_combination (u ^ 4 * v + 2 * u ^ 3 * v ^ 2 + 2 * u ^ 2 * v ^ 3 + u * v ^ 4) * hζ
  have h := ascPochhammer_prod_roots_mod hProd a b t k
  have hEq :
      (∏ r ∈ Finset.range 5, (ascPochhammer R k).eval (a + b * ζ ^ r * t)) =
        (ascPochhammer R k).eval (a + b * t) * (ascPochhammer R k).eval (a + b * ζ * t) *
          (ascPochhammer R k).eval (a + b * ζ ^ 2 * t) *
          (ascPochhammer R k).eval (a + b * ζ ^ 3 * t) *
          (ascPochhammer R k).eval (a + b * ζ ^ 4 * t) := by
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, pow_zero, pow_one, one_mul, mul_one]
  rwa [hEq] at h

/-- Fifth-cyclotomic triple product identity: in any commutative ring $R$ with
$1 + \zeta + \zeta^2 + \zeta^3 + \zeta^4 = 0$,
$(1 + 2 \zeta + 2 \zeta^2)(1 + 2 \zeta + 2 \zeta^3)(1 + 2 \zeta^2 + 2 \zeta^3) = 5$. -/
theorem fifth_root_triple_prod {R : Type*} [CommRing R] {ζ : R}
    (hζ : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0) :
    (1 + 2 * ζ + 2 * ζ ^ 2) * (1 + 2 * ζ + 2 * ζ ^ 3) * (1 + 2 * ζ ^ 2 + 2 * ζ ^ 3) = 5 := by
  have h5 : ζ ^ 5 = 1 := by linear_combination (ζ - 1) * hζ
  have h6 : ζ ^ 6 = ζ := by rw [show ζ ^ 6 = ζ ^ 5 * ζ by ring, h5, one_mul]
  have h7 : ζ ^ 7 = ζ ^ 2 := by rw [show ζ ^ 7 = ζ ^ 5 * ζ ^ 2 by ring, h5, one_mul]
  have h8 : ζ ^ 8 = ζ ^ 3 := by rw [show ζ ^ 8 = ζ ^ 5 * ζ ^ 3 by ring, h5, one_mul]
  ring_nf
  rw [h8, h7, h6, h5]
  linear_combination 24 * hζ

end NumberTheory

namespace Rat

/-! ### Local Rational Subring $\mathbb{Z}_{(p)}$ -/

/-- The subring $\mathbb{Z}_{(p)} \subseteq \mathbb{Q}$ of $p$-integral rationals, consisting of
all $q \in \mathbb{Q}$ whose reduced denominator is coprime to $p$. -/
def pLocalSubring (p : ℕ) : Subring ℚ where
  carrier := {q : ℚ | IsModIntegral p q}
  mul_mem' hx hy := hx.mul hy
  one_mem' := isModIntegral_one p
  add_mem' hx hy := hx.add hy
  zero_mem' := isModIntegral_zero p
  neg_mem' hx := hx.neg

/-- Carrier formula for `Rat.pLocalSubring`. -/
theorem pLocalSubring_def (p : ℕ) :
    (pLocalSubring p : Set ℚ) = {q : ℚ | IsModIntegral p q} :=
  rfl

/-- Membership characterization for `Rat.pLocalSubring`. -/
@[simp, grind =]
theorem mem_pLocalSubring_iff {p : ℕ} {q : ℚ} :
    q ∈ pLocalSubring p ↔ IsModIntegral p q :=
  Iff.rfl

/-- Concrete non-vacuity witness for `Rat.pLocalSubring 7`: $1/5 \in \mathbb{Z}_{(7)}$ while
$1/7 \notin \mathbb{Z}_{(7)}$. -/
theorem one_div_five_mem_pLocalSubring_seven_and_not_mem :
    (1 / 5 : ℚ) ∈ pLocalSubring 7 ∧ (1 / 7 : ℚ) ∉ pLocalSubring 7 := by
  constructor <;> norm_num [mem_pLocalSubring_iff, isModIntegral_iff]

/-- Unit characterization in $\mathbb{Z}_{(p)}$ for a prime $p$: an element $x \in \mathbb{Z}_{(p)}$
is a unit if and only if $(x : \mathbb{Q}) \ne 0$ and $p \nmid \mathrm{num}(x)$. -/
theorem pLocalSubring_isUnit_iff {p : ℕ} [hp : Fact p.Prime] {x : pLocalSubring p} :
    IsUnit x ↔ (x : ℚ) ≠ 0 ∧ ¬ (p : ℤ) ∣ (x : ℚ).num := by
  constructor
  · rintro ⟨u, rfl⟩
    have hmul : ((u : pLocalSubring p) : ℚ) * ((u⁻¹ : Units (pLocalSubring p)) : ℚ) = 1 := by
      exact_mod_cast u.mul_inv
    refine ⟨left_ne_zero_of_mul_eq_one hmul, fun hpdvd ↦ ?_⟩
    set a : ℚ := ((u : pLocalSubring p) : ℚ)
    set b : ℚ := (((u⁻¹ : Units (pLocalSubring p)) : pLocalSubring p) : ℚ)
    have haDen : a.den.Coprime p := isModIntegral_iff.mp (u : pLocalSubring p).property
    have hbDen : b.den.Coprime p :=
      isModIntegral_iff.mp ((u⁻¹ : Units (pLocalSubring p)) : pLocalSubring p).property
    have hCrossQ : (a.num : ℚ) * (b.num : ℚ) = (a.den : ℚ) * (b.den : ℚ) := by
      have ha0 : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_ne_zero
      have hb0 : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_ne_zero
      have h1 : (a.num : ℚ) / (a.den : ℚ) * ((b.num : ℚ) / (b.den : ℚ)) = 1 := by
        rw [num_div_den, num_div_den]
        exact hmul
      field_simp [ha0, hb0] at h1
      linear_combination h1
    have hCrossZ : a.num * b.num = (a.den : ℤ) * (b.den : ℤ) := by exact_mod_cast hCrossQ
    have hpProdZ : (p : ℤ) ∣ (a.den : ℤ) * (b.den : ℤ) := hCrossZ ▸ dvd_mul_of_dvd_left hpdvd b.num
    have hpProd : p ∣ a.den * b.den := by exact_mod_cast hpProdZ
    rcases hp.out.dvd_mul.mp hpProd with hpa | hpb
    · exact hp.out.not_dvd_one (haDen.gcd_eq_one ▸ Nat.dvd_gcd hpa (dvd_refl p))
    · exact hp.out.not_dvd_one (hbDen.gcd_eq_one ▸ Nat.dvd_gcd hpb (dvd_refl p))
  · rintro ⟨hx0, hndvd⟩
    have hndvdNat : ¬ p ∣ (x : ℚ).num.natAbs := fun hd ↦ hndvd (Int.natCast_dvd.mpr hd)
    have hCop : (x : ℚ).num.natAbs.Coprime p := (hp.out.coprime_iff_not_dvd.mpr hndvdNat).symm
    have hInvMem : (x : ℚ)⁻¹ ∈ pLocalSubring p :=
      mem_pLocalSubring_iff.mpr (isModIntegral_inv_of_coprime hx0 hCop)
    refine isUnit_iff_exists_inv.mpr ⟨⟨(x : ℚ)⁻¹, hInvMem⟩, ?_⟩
    exact Subtype.ext (mul_inv_cancel₀ hx0)

/-- Unit lifting modulo $p$ in $\mathbb{Z}_{(p)}$: for a prime $p$, if $u \in \mathbb{Z}_{(p)}$ is
a unit and $p \mid x - u$ in $\mathbb{Z}_{(p)}$, then $x$ is a unit in $\mathbb{Z}_{(p)}$. -/
theorem pLocalSubring_isUnit_of_dvd_sub {p : ℕ} [hp : Fact p.Prime] {u x : pLocalSubring p}
    (hu : IsUnit u) (h : (p : pLocalSubring p) ∣ x - u) : IsUnit x := by
  obtain ⟨_, huNotDvd⟩ := pLocalSubring_isUnit_iff.mp hu
  obtain ⟨z, hz⟩ := h
  have hSubQ : (x : ℚ) - (u : ℚ) = (p : ℚ) * (z : ℚ) := by
    have := congrArg Subtype.val hz
    simpa using this
  have hxNotDvd : ¬ (p : ℤ) ∣ (x : ℚ).num := by
    intro hpdvd
    set a : ℚ := (x : ℚ)
    set b : ℚ := (u : ℚ)
    set c : ℚ := (z : ℚ)
    have ha0 : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_ne_zero
    have hb0 : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_ne_zero
    have hc0 : (c.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr c.den_ne_zero
    have hCrossQ : (a.num : ℚ) * (b.den : ℚ) * (c.den : ℚ) -
        (b.num : ℚ) * (a.den : ℚ) * (c.den : ℚ) =
        (p : ℚ) * (c.num : ℚ) * (a.den : ℚ) * (b.den : ℚ) := by
      have h1 : (a.num : ℚ) / (a.den : ℚ) - (b.num : ℚ) / (b.den : ℚ) =
          (p : ℚ) * ((c.num : ℚ) / (c.den : ℚ)) := by
        rw [num_div_den, num_div_den, num_div_den]
        exact hSubQ
      field_simp [ha0, hb0, hc0] at h1
      linear_combination h1
    have hCrossZ : a.num * (b.den : ℤ) * (c.den : ℤ) - b.num * (a.den : ℤ) * (c.den : ℤ) =
        (p : ℤ) * c.num * (a.den : ℤ) * (b.den : ℤ) := by exact_mod_cast hCrossQ
    have hEq : b.num * ((a.den : ℤ) * (c.den : ℤ)) =
        a.num * (b.den : ℤ) * (c.den : ℤ) - (p : ℤ) * c.num * (a.den : ℤ) * (b.den : ℤ) := by
      linear_combination -hCrossZ
    have hpDvdProdZ : (p : ℤ) ∣ b.num * ((a.den : ℤ) * (c.den : ℤ)) := by
      rw [hEq]
      refine dvd_sub ?_ ?_
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpdvd _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _
    have hpDvdProdNat : p ∣ b.num.natAbs * (a.den * c.den) := by
      have hNat := Int.natCast_dvd.mp hpDvdProdZ
      simpa [Int.natAbs_mul] using hNat
    have haDen : a.den.Coprime p := isModIntegral_iff.mp x.property
    have hcDen : c.den.Coprime p := isModIntegral_iff.mp z.property
    rcases hp.out.dvd_mul.mp hpDvdProdNat with hpb | hpac
    · exact huNotDvd (Int.natCast_dvd.mpr hpb)
    · rcases hp.out.dvd_mul.mp hpac with hpa | hpc
      · exact hp.out.not_dvd_one (haDen.gcd_eq_one ▸ Nat.dvd_gcd hpa (dvd_refl p))
      · exact hp.out.not_dvd_one (hcDen.gcd_eq_one ▸ Nat.dvd_gcd hpc (dvd_refl p))
  have hx0 : (x : ℚ) ≠ 0 := by
    intro h0
    apply hxNotDvd
    rw [h0]
    simp
  exact pLocalSubring_isUnit_iff.mpr ⟨hx0, hxNotDvd⟩

/-- Equivalence between prime-power divisibility in $\mathbb{Z}_{(p)}$ and rational congruence:
for all $p, m \in \mathbb{N}$ and $x, y \in \mathbb{Z}_{(p)}$,
$(p : \mathbb{Z}_{(p)})^m \mid x - y$ if and only if `Rat.QModEq (p ^ m) (x : ℚ) (y : ℚ)`. -/
theorem pLocalSubring_pow_dvd_iff {p m : ℕ} {x y : pLocalSubring p} :
    ((p : pLocalSubring p) ^ m ∣ x - y) ↔ QModEq (p ^ m) (x : ℚ) (y : ℚ) := by
  constructor
  · rintro ⟨z, hz⟩
    have hEqQ : (x : ℚ) - (y : ℚ) = (p : ℚ) ^ m * (z : ℚ) := by
      have := congrArg Subtype.val hz
      simpa using this
    have hDiv : (x : ℚ) - (y : ℚ) =
        ((((p ^ m : ℕ) : ℤ) * (z : ℚ).num : ℤ) : ℚ) / ((z : ℚ).den : ℚ) := by
      rw [hEqQ]
      conv_lhs => rw [← num_div_den (z : ℚ)]
      push_cast
      ring
    have hzCop : (z : ℚ).den.Coprime (p ^ m) := (isModIntegral_iff.mp z.property).pow_right m
    have hPair := isModIntegral_and_dvd_num_of_eq_div (z : ℚ).den_ne_zero hzCop hDiv
    exact qModEq_iff.mpr ⟨isModIntegral_iff.mp hPair.1, hPair.2 (dvd_mul_right _ _)⟩
  · intro h
    obtain ⟨_, k, hk⟩ := qModEq_iff.mp h
    set r : ℚ := (x : ℚ) - (y : ℚ)
    have hrInt : r.den.Coprime p := isModIntegral_iff.mp (x - y).property
    have hqInt : IsModIntegral p ((k : ℚ) / (r.den : ℚ)) :=
      (isModIntegral_and_dvd_num_of_eq_div r.den_ne_zero hrInt rfl).1
    refine ⟨⟨(k : ℚ) / (r.den : ℚ), mem_pLocalSubring_iff.mpr hqInt⟩, ?_⟩
    apply Subtype.ext
    change (x : ℚ) - (y : ℚ) = (p : ℚ) ^ m * ((k : ℚ) / (r.den : ℚ))
    have hrNum : (r.num : ℚ) = (p : ℚ) ^ m * (k : ℚ) := by
      have := congrArg (Int.cast : ℤ → ℚ) hk
      simpa [Nat.cast_pow] using this
    calc
      (x : ℚ) - (y : ℚ) = (r.num : ℚ) / (r.den : ℚ) := (num_div_den r).symm
      _ = (p : ℚ) ^ m * (k : ℚ) / (r.den : ℚ) := by rw [hrNum]
      _ = (p : ℚ) ^ m * ((k : ℚ) / (r.den : ℚ)) := by ring

end Rat

namespace NumberTheory

/-! ### Monic Polynomial Extension Descent -/

/-- Vanishing of the base-changed polynomial $f \in \mathbb{Z}_{(p)}[X]$ at the adjoined root
in $\mathbb{Q}[X]/(f)$. -/
theorem monicAdjoinToRat_eval₂ (p : ℕ) (f : ℤ[X]) :
    (f.map (Int.castRingHom (Rat.pLocalSubring p))).eval₂
        ((AdjoinRoot.of (f.map (Int.castRingHom ℚ))).comp (Rat.pLocalSubring p).subtype)
        (AdjoinRoot.root (f.map (Int.castRingHom ℚ))) = 0 := by
  rw [Polynomial.eval₂_map,
    RingHom.ext_int
      (((AdjoinRoot.of (f.map (Int.castRingHom ℚ))).comp (Rat.pLocalSubring p).subtype).comp
        (Int.castRingHom (Rat.pLocalSubring p)))
      ((AdjoinRoot.of (f.map (Int.castRingHom ℚ))).comp (Int.castRingHom ℚ)),
    ← Polynomial.eval₂_map]
  exact AdjoinRoot.eval₂_root _

/-- Canonical ring homomorphism $\mathbb{Z}_{(p)}[X]/(f) \to \mathbb{Q}[X]/(f)$ induced by the
subring inclusion $\mathbb{Z}_{(p)} \hookrightarrow \mathbb{Q}$. -/
noncomputable def monicAdjoinToRat (p : ℕ) (f : ℤ[X]) :
    AdjoinRoot (f.map (Int.castRingHom (Rat.pLocalSubring p))) →+*
      AdjoinRoot (f.map (Int.castRingHom ℚ)) :=
  AdjoinRoot.lift
    ((AdjoinRoot.of (f.map (Int.castRingHom ℚ))).comp (Rat.pLocalSubring p).subtype)
    (AdjoinRoot.root (f.map (Int.castRingHom ℚ))) (monicAdjoinToRat_eval₂ p f)

/-- Definitional formula for `NumberTheory.monicAdjoinToRat`. -/
theorem monicAdjoinToRat_def (p : ℕ) (f : ℤ[X]) :
    monicAdjoinToRat p f =
      AdjoinRoot.lift
        ((AdjoinRoot.of (f.map (Int.castRingHom ℚ))).comp (Rat.pLocalSubring p).subtype)
        (AdjoinRoot.root (f.map (Int.castRingHom ℚ))) (monicAdjoinToRat_eval₂ p f) :=
  rfl

/-- Action of `NumberTheory.monicAdjoinToRat` on scalar elements from $\mathbb{Z}_{(p)}$. -/
@[simp, grind =]
theorem monicAdjoinToRat_of (p : ℕ) (f : ℤ[X]) (q : Rat.pLocalSubring p) :
    monicAdjoinToRat p f (AdjoinRoot.of _ q) = AdjoinRoot.of _ (q : ℚ) := by
  simp [monicAdjoinToRat]

/-- Action of `NumberTheory.monicAdjoinToRat` on the adjoined root. -/
@[simp, grind =]
theorem monicAdjoinToRat_root (p : ℕ) (f : ℤ[X]) :
    monicAdjoinToRat p f (AdjoinRoot.root _) = AdjoinRoot.root _ := by
  simp [monicAdjoinToRat]

/-- Action of `NumberTheory.monicAdjoinToRat` on polynomial quotient classes. -/
@[simp, grind =]
theorem monicAdjoinToRat_mk (p : ℕ) (f : ℤ[X]) (g : (Rat.pLocalSubring p)[X]) :
    monicAdjoinToRat p f (AdjoinRoot.mk _ g) =
      AdjoinRoot.mk _ (g.map (Rat.pLocalSubring p).subtype) := by
  rw [monicAdjoinToRat, AdjoinRoot.lift_mk, ← Polynomial.eval₂_map, ← AdjoinRoot.algebraMap_eq,
    ← Polynomial.aeval_def, AdjoinRoot.aeval_eq]

/-- For every monic $f \in \mathbb{Z}[X]$, the base-change homomorphism
`NumberTheory.monicAdjoinToRat p f` is injective. -/
theorem monicAdjoinToRat_injective {p : ℕ} {f : ℤ[X]} (hf : f.Monic) :
    Function.Injective (monicAdjoinToRat p f) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using AdjoinRoot.induction_on with
  | ih g =>
    rw [monicAdjoinToRat_mk, AdjoinRoot.mk_eq_zero] at hx
    rw [AdjoinRoot.mk_eq_zero]
    have hmap :
        (f.map (Int.castRingHom (Rat.pLocalSubring p))).map (Rat.pLocalSubring p).subtype =
          f.map (Int.castRingHom ℚ) := by
      rw [Polynomial.map_map, RingHom.ext_int
        ((Rat.pLocalSubring p).subtype.comp (Int.castRingHom (Rat.pLocalSubring p)))
        (Int.castRingHom ℚ)]
    rw [← hmap] at hx
    exact (Polynomial.map_dvd_map (Rat.pLocalSubring p).subtype Subtype.val_injective
      (hf.map _)).mp hx

/-- Divisibility descent from a monic quotient extension: if $f \in R[X]$ is monic of positive
degree over a nontrivial commutative ring $R$ and `AdjoinRoot.of f c ∣ AdjoinRoot.of f q`,
then $c \mid q$ in $R$. -/
theorem monicAdjoin_dvd_of_dvd {R : Type*} [CommRing R] [Nontrivial R] {f : R[X]}
    (hf : f.Monic) (hdeg : 0 < f.natDegree) {c q : R}
    (h : AdjoinRoot.of f c ∣ AdjoinRoot.of f q) : c ∣ q := by
  obtain ⟨y, hy⟩ := h
  set r : R[X] := AdjoinRoot.modByMonicHom hf y
  have hmk : AdjoinRoot.mk f r = y := AdjoinRoot.mk_leftInverse hf y
  have hrDeg : r.degree < f.degree := by
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective y
    dsimp only [r]
    rw [AdjoinRoot.modByMonicHom_mk]
    exact Polynomial.degree_modByMonic_lt g hf
  have hZeroMk : AdjoinRoot.mk f (C q - C c * r) = 0 := by
    rw [map_sub, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_C, hmk, hy, sub_self]
  have hfDegPos : (0 : WithBot ℕ) < f.degree := by
    rw [Polynomial.degree_eq_natDegree hf.ne_zero]
    exact WithBot.coe_lt_coe.mpr hdeg
  have hSubDeg : (C q - C c * r).degree < f.degree := by
    refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt Polynomial.degree_C_le hfDegPos
    · refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
      exact lt_of_le_of_lt (add_le_add Polynomial.degree_C_le le_rfl) (by simpa using hrDeg)
  have hPolyZero : C q - C c * r = 0 := by
    by_contra hne
    exact AdjoinRoot.mk_ne_zero_of_degree_lt hf hne hSubDeg hZeroMk
  have hPolyEq : C q = C c * r := sub_eq_zero.mp hPolyZero
  have hCoeff := congrArg (fun P : R[X] ↦ P.coeff 0) hPolyEq
  simp only [Polynomial.coeff_C_zero, Polynomial.coeff_C_mul] at hCoeff
  exact ⟨r.coeff 0, hCoeff⟩

/-- Prime-power divisibility descent from $\mathbb{Z}_{(p)}[X]/(f)$ to $\mathbb{Z}_{(p)}$:
for any monic $f \in \mathbb{Z}[X]$ with $\deg(f) > 0$, $q \in \mathbb{Z}_{(p)}$, and
$m \in \mathbb{N}$, if $p^m \mid \mathrm{of}(q)$ in $\mathbb{Z}_{(p)}[X]/(f)$, then
$p^m \mid q$ in $\mathbb{Z}_{(p)}$. -/
theorem monicAdjoin_pow_dvd_of_dvd {p : ℕ} {f : ℤ[X]} (hf : f.Monic) (hdeg : 0 < f.natDegree)
    (q : Rat.pLocalSubring p) (m : ℕ)
    (h : (p : AdjoinRoot (f.map (Int.castRingHom (Rat.pLocalSubring p)))) ^ m ∣
      AdjoinRoot.of _ q) :
    (p : Rat.pLocalSubring p) ^ m ∣ q := by
  have hfR : (f.map (Int.castRingHom (Rat.pLocalSubring p))).Monic := hf.map _
  have hdegR : 0 < (f.map (Int.castRingHom (Rat.pLocalSubring p))).natDegree := by
    rwa [hf.natDegree_map]
  have hCast :
      AdjoinRoot.of (f.map (Int.castRingHom (Rat.pLocalSubring p)))
          ((p : Rat.pLocalSubring p) ^ m) =
        (p : AdjoinRoot (f.map (Int.castRingHom (Rat.pLocalSubring p)))) ^ m := by
    simp
  exact monicAdjoin_dvd_of_dvd hfR hdegR (hCast.symm ▸ h)

end NumberTheory
