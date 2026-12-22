module

public import PaperLib.RingTheory.PowerSeries.Sqrt
public import Mathlib.RingTheory.PowerSeries.Catalan
public import Mathlib.RingTheory.PowerSeries.Substitution

import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.LinearCombination
import TauCeti.Combinatorics.Enumerative.Catalan.Basic

/-!
# Motzkin Numbers, Catalan Binomial Sums, and the Motzkin Generating Series

This module defines the Motzkin numbers `Nat.motzkin` via their classical quadratic convolution
recurrence, establishes their induction and interval-sum characterizations, positivity, strict
monotonicity, and closed Catalan-binomial sum formula
$M_n = \sum_{k=0}^{\lfloor n / 2 \rfloor} \binom{n}{2k} C_k$, and develops the Motzkin ordinary
generating series `PowerSeries.motzkinSeries` and its quadratic discriminant identity over arbitrary
semirings and rings.

## Main declarations

- `Nat.motzkin`, `Nat.motzkin_add_two`, `Nat.motzkin_succ`, `Nat.motzkin_eq_sum_antidiagonal`,
  `Nat.motzkin_eq_sum_Icc`: Motzkin numbers and their shifted, antidiagonal, and interval
  recurrences.
- `Nat.eq_natCast_motzkin_of_rec`, `Nat.eq_motzkin_of_rec`, `Nat.eq_motzkin_of_rec_Icc`:
  recurrence uniqueness principles over arbitrary semirings and $\mathbb{N}$.
- `Nat.motzkin_pos`, `Nat.motzkin_le_succ`, `Nat.motzkin_lt_succ`, `Nat.motzkin_mono`,
  `Nat.motzkin_le_three_pow`: positivity, strict monotonicity from $n \ge 1$, and exponential bound
  $M_n \le 3^n$.
- `Nat.motzkin_eq_sum_range_choose_mul_catalan`, `Nat.motzkin_eq_sum_choose_mul_catalan`:
  exact Catalan-binomial sum identity for Motzkin numbers.
- `PowerSeries.motzkinSeries`, `PowerSeries.motzkinSeries_eq`, `PowerSeries.eq_motzkinSeries_iff`,
  `PowerSeries.existsUnique_motzkinSeries`,
  `PowerSeries.motzkinSeries_eq_mk_one_mul_subst_catalanSeries`,
  `PowerSeries.subst_catalanSeries_eq_one_sub_X_mul_motzkinSeries`: Motzkin generating series,
  unique quadratic functional equation, and Catalan substitution relation.
- `PowerSeries.motzkinDiscriminant`, `PowerSeries.sq_one_sub_X_sub_two_mul_X_sq_mul_motzkinSeries`,
  `PowerSeries.one_sub_X_sub_two_mul_X_sq_mul_motzkinSeries_eq_posSqrt`,
  `PowerSeries.two_mul_X_sq_mul_motzkinSeries_eq_sub_posSqrt`: Motzkin discriminant
  $1 - 2X - 3X^2$, quadratic square identity $(1 - X - 2X^2 M_R(X))^2 = 1 - 2X - 3X^2$, and the
  explicit square-root formula $2 X^2 M_R(X) = 1 - X - \sqrt{1 - 2X - 3X^2}$.
-/

@[expose] public section

open Finset
open scoped PowerSeries

/-! ### Motzkin numbers, recurrences, and order properties -/

namespace Nat

/-- The `n`-th Motzkin number $M_n$ (OEIS A001006), defined recursively by $M_0 = 1$, $M_1 = 1$,
and $M_{n + 2} = M_{n + 1} + \sum_{k=0}^{n} M_k M_{n - k}$. -/
def motzkin : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => motzkin (n + 1) + ∑ k : Fin (n + 1), motzkin k * motzkin (n - k)

/-- The zeroth Motzkin number is `1`. -/
@[simp]
theorem motzkin_zero : motzkin 0 = 1 := by rw [motzkin]

/-- The first Motzkin number is `1`. -/
@[simp]
theorem motzkin_one : motzkin 1 = 1 := by rw [motzkin]

/-- Two-step convolution recurrence for `Nat.motzkin`:
$M_{n + 2} = M_{n + 1} + \sum_{k=0}^{n} M_k M_{n - k}$. -/
theorem motzkin_add_two (n : ℕ) :
    motzkin (n + 2) =
      motzkin (n + 1) + ∑ k ∈ Finset.range (n + 1), motzkin k * motzkin (n - k) := by
  rw [motzkin, Fin.sum_univ_eq_sum_range (fun k ↦ motzkin k * motzkin (n - k))]

/-- Pattern-matching characterization of `Nat.motzkin`. -/
theorem motzkin_def (n : ℕ) :
    motzkin n =
      match n with
      | 0 => 1
      | 1 => 1
      | m + 2 => motzkin (m + 1) + ∑ k ∈ Finset.range (m + 1), motzkin k * motzkin (m - k) := by
  rcases n with _ | _ | m
  · exact motzkin_zero
  · exact motzkin_one
  · exact motzkin_add_two m

/-- Successor form of the Motzkin recurrence valid for every $n \in \mathbb{N}$:
$M_{n + 1} = M_n + \sum_{k=0}^{n - 1} M_k M_{n - 1 - k}$. -/
theorem motzkin_succ (n : ℕ) :
    motzkin (n + 1) = motzkin n + ∑ k ∈ Finset.range n, motzkin k * motzkin (n - 1 - k) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [motzkin_add_two]
    simp

/-- Antidiagonal form of the two-step Motzkin recurrence:
$M_{n + 2} = M_{n + 1} + \sum_{i + j = n} M_i M_j$. -/
theorem motzkin_eq_sum_antidiagonal (n : ℕ) :
    motzkin (n + 2) =
      motzkin (n + 1) + ∑ p ∈ Finset.antidiagonal n, motzkin p.1 * motzkin p.2 := by
  rw [motzkin_add_two,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y ↦ motzkin x * motzkin y)]

private lemma sum_Icc_two_eq_sum_range (f : ℕ → ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ Finset.Icc 2 (n + 2), f (i - 2) (n + 2 - i) =
      ∑ k ∈ Finset.range (n + 1), f k (n - k) := by
  refine Finset.sum_bij (fun i _ ↦ i - 2) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢
    omega
  · intro i₁ hi₁ i₂ hi₂ h
    simp only [Finset.mem_Icc] at hi₁ hi₂
    omega
  · intro k hk
    simp only [Finset.mem_range] at hk
    exact ⟨k + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro i hi
    simp only [Finset.mem_Icc] at hi
    rw [show n + 2 - i = n - (i - 2) by omega]

/-- Closed-interval shifted form of the Motzkin recurrence for $s \ge 2$:
$M_s = M_{s - 1} + \sum_{i=2}^{s} M_{i - 2} M_{s - i}$. -/
theorem motzkin_eq_sum_Icc {s : ℕ} (hs : 2 ≤ s) :
    motzkin s = motzkin (s - 1) + ∑ i ∈ Finset.Icc 2 s, motzkin (i - 2) * motzkin (s - i) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hs
  rw [motzkin_add_two, show n + 2 - 1 = n + 1 by omega,
    sum_Icc_two_eq_sum_range (fun a b ↦ motzkin a * motzkin b) n]

/-- Recurrence uniqueness for Motzkin numbers over an arbitrary semiring $R$: any sequence
$f : \mathbb{N} \to R$ satisfying $f(0) = 1$, $f(1) = 1$, and
$f(n + 2) = f(n + 1) + \sum_{k=0}^{n} f(k) f(n - k)$ equals the cast of `Nat.motzkin`. -/
theorem eq_natCast_motzkin_of_rec {R : Type*} [Semiring R] {f : ℕ → R}
    (h0 : f 0 = 1) (h1 : f 1 = 1)
    (hrec : ∀ n : ℕ, f (n + 2) = f (n + 1) + ∑ k ∈ Finset.range (n + 1), f k * f (n - k))
    (n : ℕ) : f n = (motzkin n : R) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · simp [h0]
    · simp [h1]
    · rw [hrec, motzkin_add_two, Nat.cast_add, Nat.cast_sum, ih (n + 1) (by omega)]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [Nat.cast_mul, ih k (by omega), ih (n - k) (by omega)]

/-- Recurrence uniqueness for `Nat.motzkin` on $\mathbb{N}$. -/
theorem eq_motzkin_of_rec {f : ℕ → ℕ} (h0 : f 0 = 1) (h1 : f 1 = 1)
    (hrec : ∀ n : ℕ, f (n + 2) = f (n + 1) + ∑ k ∈ Finset.range (n + 1), f k * f (n - k))
    (n : ℕ) : f n = motzkin n :=
  eq_natCast_motzkin_of_rec h0 h1 hrec n

/-- Interval-recurrence uniqueness for `Nat.motzkin`: any $f : \mathbb{N} \to \mathbb{N}$ with
$f(0) = 1$, $f(1) = 1$, $f(2) = 2$, and $f(s) = f(s - 1) + \sum_{i=2}^{s} f(i - 2) f(s - i)$ for
all $s \ge 3$ agrees with `Nat.motzkin`. -/
theorem eq_motzkin_of_rec_Icc {f : ℕ → ℕ} (h0 : f 0 = 1) (h1 : f 1 = 1) (h2 : f 2 = 2)
    (hrec : ∀ s : ℕ, 3 ≤ s → f s = f (s - 1) + ∑ i ∈ Finset.Icc 2 s, f (i - 2) * f (s - i))
    (n : ℕ) : f n = motzkin n := by
  refine eq_motzkin_of_rec h0 h1 (fun m ↦ ?_) n
  cases m with
  | zero => simp [h0, h1, h2]
  | succ m =>
    have hstep := hrec (m + 3) (by omega)
    rw [show m + 3 - 1 = m + 2 by omega] at hstep
    rw [hstep, show m + 3 = (m + 1) + 2 by omega,
      sum_Icc_two_eq_sum_range (fun a b ↦ f a * f b) (m + 1)]

/-- The Motzkin sequence is weakly increasing: $M_n \le M_{n + 1}$. -/
theorem motzkin_le_succ (n : ℕ) : motzkin n ≤ motzkin (n + 1) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [motzkin_add_two]
    exact Nat.le_add_right _ _

/-- The Motzkin sequence is monotone on $\mathbb{N}$. -/
theorem motzkin_mono : Monotone motzkin :=
  monotone_nat_of_le_succ motzkin_le_succ

/-- Every Motzkin number is strictly positive. -/
theorem motzkin_pos (n : ℕ) : 0 < motzkin n :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (motzkin_zero ▸ motzkin_mono (Nat.zero_le n))

/-- For $n \ge 1$, the Motzkin sequence is strictly increasing: $M_n < M_{n + 1}$. -/
theorem motzkin_lt_succ {n : ℕ} (hn : 1 ≤ n) : motzkin n < motzkin (n + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [motzkin_add_two]
  have hsum_pos : 0 < ∑ k ∈ Finset.range (m + 1), motzkin k * motzkin (m - k) := by
    refine Finset.sum_pos (fun k _ ↦ ?_) ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩
    exact Nat.mul_pos (motzkin_pos k) (motzkin_pos (m - k))
  omega

/-- Small evaluation $M_2 = 2$. -/
theorem motzkin_two : motzkin 2 = 2 := by
  simp [motzkin_add_two]

/-- Small evaluation $M_3 = 4$. -/
theorem motzkin_three : motzkin 3 = 4 := by
  simp [motzkin_add_two, Finset.sum_range_succ]

/-- Small evaluation $M_4 = 9$. -/
theorem motzkin_four : motzkin 4 = 9 := by
  simp [motzkin_add_two, Finset.sum_range_succ]

/-- Small evaluation $M_5 = 21$. -/
theorem motzkin_five : motzkin 5 = 21 := by
  simp [motzkin_add_two, Finset.sum_range_succ]

/-- Small evaluation $M_6 = 51$. -/
theorem motzkin_six : motzkin 6 = 51 := by
  simp [motzkin_add_two, Finset.sum_range_succ]

end Nat

/-! ### Motzkin generating series, Catalan substitution, and discriminant identity -/

namespace PowerSeries

section Semiring

variable (R : Type*) [Semiring R]

/-- The ordinary generating series $\sum_{n \ge 0} M_n X^n \in R\llbracket X \rrbracket$ of the
Motzkin numbers over a semiring $R$. -/
def motzkinSeries : PowerSeries R :=
  PowerSeries.mk fun n ↦ (Nat.motzkin n : R)

/-- Unfolding formula for `PowerSeries.motzkinSeries`. -/
theorem motzkinSeries_def :
    motzkinSeries R = PowerSeries.mk fun n ↦ (Nat.motzkin n : R) := rfl

variable {R}

/-- The `n`-th coefficient of `PowerSeries.motzkinSeries R` is `(Nat.motzkin n : R)`. -/
@[simp]
theorem coeff_motzkinSeries (n : ℕ) : coeff n (motzkinSeries R) = (Nat.motzkin n : R) :=
  coeff_mk n _

/-- The constant coefficient of `PowerSeries.motzkinSeries R` is `1`. -/
@[simp]
theorem constantCoeff_motzkinSeries : constantCoeff (motzkinSeries R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_motzkinSeries, Nat.motzkin_zero, Nat.cast_one]

/-- Semiring homomorphisms preserve `PowerSeries.motzkinSeries`. -/
@[simp]
theorem map_motzkinSeries {S : Type*} [Semiring S] (f : R →+* S) :
    (motzkinSeries R).map f = motzkinSeries S := by
  ext n
  simp

private lemma coeff_add_two_quad (F : R⟦X⟧) (n : ℕ) :
    coeff (n + 2) (X ^ 2 * F ^ 2 + X * F + 1) =
      coeff (n + 1) F + ∑ k ∈ Finset.range (n + 1), coeff k F * coeff (n - k) F := by
  rw [map_add, map_add, coeff_X_pow_mul, coeff_succ_X_mul, coeff_one,
    ite_eq_right (Nat.add_one_ne_zero (n + 1)), add_zero, sq, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y ↦ coeff x F * coeff y F), add_comm]

variable (R)

/-- **Motzkin functional equation.** Over every semiring $R$, the Motzkin generating series
satisfies $X^2 M_R(X)^2 + X M_R(X) + 1 = M_R(X)$. -/
theorem motzkinSeries_eq :
    X ^ 2 * motzkinSeries R ^ 2 + X * motzkinSeries R + 1 = motzkinSeries R := by
  ext n
  rcases n with _ | _ | n
  · simp
  · simp [pow_two, mul_assoc]
  · rw [show n + 1 + 1 = n + 2 from rfl, coeff_add_two_quad]
    simp [Nat.motzkin_add_two]

variable {R}

/-- Over any semiring $R$, a formal power series $F \in R\llbracket X \rrbracket$ equals
`motzkinSeries R` if and only if it solves $X^2 F^2 + X F + 1 = F$. -/
theorem eq_motzkinSeries_iff {F : R⟦X⟧} :
    F = motzkinSeries R ↔ X ^ 2 * F ^ 2 + X * F + 1 = F := by
  constructor
  · rintro rfl
    exact motzkinSeries_eq R
  · intro hF
    have hc0 : coeff 0 F = 1 := by
      have h0 := congrArg (coeff 0) hF
      simpa using h0.symm
    have hc1 : coeff 1 F = 1 := by
      have h1 := congrArg (coeff 1) hF
      simpa [pow_two, mul_assoc, hc0] using h1.symm
    have hcoeff : ∀ n : ℕ, coeff n F = (Nat.motzkin n : R) := by
      refine Nat.eq_natCast_motzkin_of_rec hc0 hc1 (fun n ↦ ?_)
      have hn := congrArg (coeff (n + 2)) hF
      rw [coeff_add_two_quad] at hn
      exact hn.symm
    ext n
    rw [hcoeff n, coeff_motzkinSeries]

variable (R) in
/-- Existence and uniqueness of the solution to $X^2 F^2 + X F + 1 = F$ in $R\llbracket X
\rrbracket$ over any semiring $R$. -/
theorem existsUnique_motzkinSeries :
    ∃! F : R⟦X⟧, X ^ 2 * F ^ 2 + X * F + 1 = F :=
  ⟨motzkinSeries R, motzkinSeries_eq R, fun _ hF ↦ eq_motzkinSeries_iff.mpr hF⟩

end Semiring

section CommRing

private theorem hasSubst_X_mul_mk_one_sq (R : Type*) [CommRing R] :
    HasSubst (((X : R⟦X⟧) * mk 1) ^ 2) := by
  apply HasSubst.of_constantCoeff_zero'
  simp

/-- **Catalan substitution identity for `motzkinSeries`.** Over any commutative ring $R$,
substituting $(X / (1 - X))^2 = (X \sum_{n \ge 0} X^n)^2$ into the Catalan generating series and
multiplying by $(1 - X)^{-1} = \sum_{n \ge 0} X^n$ recovers `motzkinSeries R`. -/
theorem motzkinSeries_eq_mk_one_mul_subst_catalanSeries (R : Type*) [CommRing R] :
    (mk 1 : R⟦X⟧) * (catalanSeries.map (Nat.castRingHom R)).subst ((X * mk 1) ^ 2) =
      motzkinSeries R := by
  let C_R : R⟦X⟧ := catalanSeries.map (Nat.castRingHom R)
  let u : R⟦X⟧ := X * mk 1
  let S : R⟦X⟧ := C_R.subst (u ^ 2)
  let A : R⟦X⟧ := mk 1 * S
  have hu2 : HasSubst (u ^ 2) := hasSubst_X_mul_mk_one_sq R
  have hCeq : C_R ^ 2 * X + 1 = C_R := by
    have h := congrArg (PowerSeries.map (Nat.castRingHom R)) catalanSeries_sq_mul_X_add_one
    simpa [C_R] using h
  have hSeq : S ^ 2 * u ^ 2 + 1 = S := by
    have h := congrArg (substAlgHom hu2) hCeq
    simp only [map_add, map_mul, map_pow, map_one, coe_substAlgHom, subst_X hu2] at h
    exact h
  have hSu : S * u = X * A := by
    dsimp [A, u]
    ring
  have h1sub : (1 - X) * A = S := by
    calc
      (1 - X) * A = (mk 1 * (1 - X)) * S := by dsimp [A]; ring
      _ = S := by rw [mk_one_mul_one_sub_eq_one, one_mul]
  refine (eq_motzkinSeries_iff).mpr ?_
  have hsq : S ^ 2 * u ^ 2 = X ^ 2 * A ^ 2 := by
    calc
      S ^ 2 * u ^ 2 = (S * u) ^ 2 := by ring
      _ = (X * A) ^ 2 := by rw [hSu]
      _ = X ^ 2 * A ^ 2 := by ring
  rw [hsq, ← h1sub] at hSeq
  dsimp [A, S, C_R, u] at hSeq ⊢
  linear_combination hSeq

/-- Over any commutative ring $R$, substituting $(X / (1 - X))^2$ into the Catalan generating
series yields $(1 - X) M_R(X)$. -/
theorem subst_catalanSeries_eq_one_sub_X_mul_motzkinSeries (R : Type*) [CommRing R] :
    (catalanSeries.map (Nat.castRingHom R)).subst ((X * mk 1) ^ 2) =
      (1 - X) * motzkinSeries R := by
  rw [← motzkinSeries_eq_mk_one_mul_subst_catalanSeries R]
  calc
    (catalanSeries.map (Nat.castRingHom R)).subst ((X * mk 1) ^ 2)
        = ((mk 1 : R⟦X⟧) * (1 - X)) *
            (catalanSeries.map (Nat.castRingHom R)).subst ((X * mk 1) ^ 2) := by
      rw [mk_one_mul_one_sub_eq_one, one_mul]
    _ = (1 - X) *
          ((mk 1 : R⟦X⟧) * (catalanSeries.map (Nat.castRingHom R)).subst ((X * mk 1) ^ 2)) := by
      ring

end CommRing

section Discriminant

/-- The quadratic discriminant $1 - 2X - 3X^2 \in R\llbracket X \rrbracket$ of the Motzkin
functional equation over a ring $R$. -/
noncomputable def motzkinDiscriminant (R : Type*) [Ring R] : PowerSeries R :=
  1 - 2 * X - 3 * X ^ 2

/-- Unfolding formula for `PowerSeries.motzkinDiscriminant`. -/
theorem motzkinDiscriminant_def (R : Type*) [Ring R] :
    motzkinDiscriminant R = 1 - 2 * X - 3 * X ^ 2 := rfl

/-- The constant coefficient of `PowerSeries.motzkinDiscriminant R` is `1`. -/
@[simp]
theorem constantCoeff_motzkinDiscriminant {R : Type*} [Ring R] :
    constantCoeff (motzkinDiscriminant R) = 1 := by
  simp [motzkinDiscriminant_def]

/-- The degree-`1` coefficient of `PowerSeries.motzkinDiscriminant R` is `-2`. -/
@[simp]
theorem coeff_one_motzkinDiscriminant {R : Type*} [Ring R] :
    coeff 1 (motzkinDiscriminant R) = -2 := by
  simp [motzkinDiscriminant_def, coeff_X, coeff_X_pow]

/-- The degree-`2` coefficient of `PowerSeries.motzkinDiscriminant R` is `-3`. -/
@[simp]
theorem coeff_two_motzkinDiscriminant {R : Type*} [Ring R] :
    coeff 2 (motzkinDiscriminant R) = -3 := by
  simp [motzkinDiscriminant_def, coeff_X, coeff_X_pow]

/-- All coefficients of `PowerSeries.motzkinDiscriminant R` in degrees `n + 3` vanish. -/
@[simp]
theorem coeff_add_three_motzkinDiscriminant {R : Type*} [Ring R] (n : ℕ) :
    coeff (n + 3) (motzkinDiscriminant R) = 0 := by
  simp [motzkinDiscriminant_def, coeff_X, coeff_X_pow]

/-- Explicit coefficient formula for `PowerSeries.motzkinDiscriminant R`. -/
theorem coeff_motzkinDiscriminant {R : Type*} [Ring R] (n : ℕ) :
    coeff n (motzkinDiscriminant R) =
      if n = 0 then 1 else if n = 1 then -2 else if n = 2 then -3 else 0 := by
  rcases n with _ | _ | _ | n <;> simp

/-- Ring homomorphisms preserve `PowerSeries.motzkinDiscriminant`. -/
@[simp]
theorem map_motzkinDiscriminant {R S : Type*} [Ring R] [Ring S] (f : R →+* S) :
    (motzkinDiscriminant R).map f = motzkinDiscriminant S := by
  simp [motzkinDiscriminant_def, map_ofNat]

private theorem sq_one_sub_X_sub_two_mul_X_sq_mul_motzkinSeries_int :
    (1 - X - 2 * X ^ 2 * motzkinSeries ℤ) ^ 2 = motzkinDiscriminant ℤ := by
  have hm := motzkinSeries_eq ℤ
  rw [motzkinDiscriminant_def]
  linear_combination 4 * X ^ 2 * hm

/-- **Quadratic discriminant identity for the Motzkin generating series.** Over every ring $R$,
$(1 - X - 2X^2 M_R(X))^2 = 1 - 2X - 3X^2 = \Delta_{\mathrm{Mot}}(X)$. -/
theorem sq_one_sub_X_sub_two_mul_X_sq_mul_motzkinSeries (R : Type*) [Ring R] :
    (1 - X - 2 * X ^ 2 * motzkinSeries R) ^ 2 = motzkinDiscriminant R := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R))
    sq_one_sub_X_sub_two_mul_X_sq_mul_motzkinSeries_int
  simpa [map_ofNat] using h

section CommRing

variable (R : Type*) [CommRing R] [Invertible (2 : R)]

/-- **Principal radical identity for the Motzkin generating series.** Over any commutative ring
$R$ in which $2$ is invertible, $1 - X - 2X^2 M_R(X) = \sqrt{1 - 2X - 3X^2}$. -/
theorem one_sub_X_sub_two_mul_X_sq_mul_motzkinSeries_eq_posSqrt :
    1 - X - 2 * X ^ 2 * motzkinSeries R = posSqrt (motzkinDiscriminant R) :=
  eq_posSqrt_of_sq_eq (by simp [constantCoeff_X])
    (sq_one_sub_X_sub_two_mul_X_sq_mul_motzkinSeries R)

/-- **Closed radical formula for the Motzkin generating series.** Over any commutative ring $R$
in which $2$ is invertible, $2X^2 M_R(X) = 1 - X - \sqrt{1 - 2X - 3X^2}$. -/
theorem two_mul_X_sq_mul_motzkinSeries_eq_sub_posSqrt :
    2 * X ^ 2 * motzkinSeries R = 1 - X - posSqrt (motzkinDiscriminant R) := by
  linear_combination -(one_sub_X_sub_two_mul_X_sq_mul_motzkinSeries_eq_posSqrt R)

end CommRing

end Discriminant

end PowerSeries

/-! ### Catalan-binomial identity and exponential upper bound -/

namespace Nat

private theorem coeff_mk_one_mul_subst_catalan_int (n : ℕ) :
    PowerSeries.coeff n
        ((PowerSeries.mk 1 : ℤ⟦X⟧) *
          (PowerSeries.catalanSeries.map (Nat.castRingHom ℤ)).subst
            ((PowerSeries.X * PowerSeries.mk 1) ^ 2)) =
      ∑ k ∈ Finset.range (n + 1), (n.choose (2 * k) * catalan k : ℤ) := by
  let C_Z : ℤ⟦X⟧ := PowerSeries.catalanSeries.map (Nat.castRingHom ℤ)
  let u : ℤ⟦X⟧ := PowerSeries.X * PowerSeries.mk 1
  have hu2 : PowerSeries.HasSubst (u ^ 2) := by
    apply PowerSeries.HasSubst.of_constantCoeff_zero'
    simp [u]
  have hpow_coeff : ∀ k j : ℕ, n + 1 ≤ k → j ≤ n →
      PowerSeries.coeff j ((u ^ 2) ^ k) = 0 := by
    intro k j hk hj
    have hpow : (u ^ 2) ^ k =
        (PowerSeries.X : ℤ⟦X⟧) ^ (2 * k) * (PowerSeries.mk 1 : ℤ⟦X⟧) ^ (2 * k) := by
      dsimp [u]
      ring
    rw [hpow, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]
  have hsubst_sum : ∀ j ≤ n,
      PowerSeries.coeff j (C_Z.subst (u ^ 2)) =
        ∑ k ∈ Finset.range (n + 1), (catalan k : ℤ) * PowerSeries.coeff j ((u ^ 2) ^ k) := by
    intro j hj
    rw [PowerSeries.coeff_subst' hu2 C_Z j]
    rw [finsum_eq_sum_of_support_subset (s := Finset.range (n + 1))]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [C_Z]
    · intro k hk
      rw [Function.mem_support, ne_eq] at hk
      rw [Finset.coe_range, Set.mem_Iio]
      by_contra hge
      exact hk (by rw [hpow_coeff k j (not_lt.mp hge) hj, smul_zero])
  have hmul_mk_one : ∀ F : ℤ⟦X⟧,
      PowerSeries.coeff n ((PowerSeries.mk 1 : ℤ⟦X⟧) * F) =
        ∑ j ∈ Finset.range (n + 1), PowerSeries.coeff j F := by
    intro F
    rw [PowerSeries.coeff_mul,
      ← Finset.Nat.sum_antidiagonal_swap
        (f := fun p ↦ PowerSeries.coeff p.1 (PowerSeries.mk 1) * PowerSeries.coeff p.2 F)]
    dsimp only [Prod.swap]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun x y ↦ PowerSeries.coeff y (PowerSeries.mk 1) * PowerSeries.coeff x F)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  calc
    PowerSeries.coeff n ((PowerSeries.mk 1 : ℤ⟦X⟧) * C_Z.subst (u ^ 2))
        = ∑ j ∈ Finset.range (n + 1), PowerSeries.coeff j (C_Z.subst (u ^ 2)) := hmul_mk_one _
    _ = ∑ j ∈ Finset.range (n + 1),
          ∑ k ∈ Finset.range (n + 1), (catalan k : ℤ) * PowerSeries.coeff j ((u ^ 2) ^ k) := by
      refine Finset.sum_congr rfl fun j hj ↦
        hsubst_sum j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    _ = ∑ k ∈ Finset.range (n + 1),
          (catalan k : ℤ) * ∑ j ∈ Finset.range (n + 1), PowerSeries.coeff j ((u ^ 2) ^ k) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.mul_sum]
    _ = ∑ k ∈ Finset.range (n + 1),
          (catalan k : ℤ) * PowerSeries.coeff n ((PowerSeries.mk 1 : ℤ⟦X⟧) * (u ^ 2) ^ k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hmul_mk_one]
    _ = ∑ k ∈ Finset.range (n + 1), (n.choose (2 * k) * catalan k : ℤ) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hterm : (PowerSeries.mk 1 : ℤ⟦X⟧) * (u ^ 2) ^ k =
          (PowerSeries.X : ℤ⟦X⟧) ^ (2 * k) * (PowerSeries.mk 1 : ℤ⟦X⟧) ^ (2 * k + 1) := by
        dsimp [u]
        ring
      rw [hterm, PowerSeries.mk_one_pow_eq_mk_choose_add, PowerSeries.coeff_X_pow_mul']
      split_ifs with h
      · rw [PowerSeries.coeff_mk, Nat.add_sub_cancel' h, mul_comm]
      · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h), Nat.cast_zero, zero_mul, mul_zero]

/-- **Catalan-binomial formula (range $n + 1$ form):**
$M_n = \sum_{k=0}^{n} \binom{n}{2k} C_k$ for all $n \in \mathbb{N}$. -/
theorem motzkin_eq_sum_range_choose_mul_catalan (n : ℕ) :
    motzkin n = ∑ k ∈ Finset.range (n + 1), n.choose (2 * k) * catalan k := by
  have h1 := congrArg (PowerSeries.coeff n)
    (PowerSeries.motzkinSeries_eq_mk_one_mul_subst_catalanSeries ℤ)
  rw [coeff_mk_one_mul_subst_catalan_int n, PowerSeries.coeff_motzkinSeries] at h1
  exact_mod_cast h1.symm

/-- **Catalan-binomial formula:**
$M_n = \sum_{k=0}^{\lfloor n / 2 \rfloor} \binom{n}{2k} C_k$ for all $n \in \mathbb{N}$. -/
theorem motzkin_eq_sum_choose_mul_catalan (n : ℕ) :
    motzkin n = ∑ k ∈ Finset.range (n / 2 + 1), n.choose (2 * k) * catalan k := by
  rw [motzkin_eq_sum_range_choose_mul_catalan]
  refine (Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk ↦ ?_).symm
  rw [Finset.mem_range, not_lt] at hk
  rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]

/-- **Exponential upper bound:** $M_n \le 3^n$ for every $n \in \mathbb{N}$. -/
theorem motzkin_le_three_pow (n : ℕ) : motzkin n ≤ 3 ^ n := by
  rw [motzkin_eq_sum_choose_mul_catalan]
  have hsub : (Finset.range (n / 2 + 1)).image (fun k ↦ 2 * k) ⊆ Finset.range (n + 1) := by
    intro j hj
    rw [Finset.mem_image] at hj
    obtain ⟨k, hk, rfl⟩ := hj
    rw [Finset.mem_range] at hk ⊢
    omega
  calc
    ∑ k ∈ Finset.range (n / 2 + 1), n.choose (2 * k) * catalan k
        ≤ ∑ k ∈ Finset.range (n / 2 + 1), n.choose (2 * k) * 2 ^ (2 * k) := by
      refine Finset.sum_le_sum fun k _ ↦ Nat.mul_le_mul_left _ ?_
      calc
        catalan k ≤ 4 ^ k := catalan_le_four_pow k
        _ = 2 ^ (2 * k) := by rw [pow_mul]; norm_num
    _ = ∑ j ∈ (Finset.range (n / 2 + 1)).image (fun k ↦ 2 * k), n.choose j * 2 ^ j := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
    _ ≤ ∑ j ∈ Finset.range (n + 1), n.choose j * 2 ^ j :=
      Finset.sum_le_sum_of_subset hsub
    _ = 3 ^ n := by
      have hbin := (add_pow 2 1 n).symm
      simpa [mul_comm] using hbin

end Nat
