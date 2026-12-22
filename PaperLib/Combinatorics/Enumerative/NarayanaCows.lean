module

public import PaperLib.NumberTheory.Real.SupergoldenRatio
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Narayana's Cows Sequence and Generating Series

This module defines Narayana's cows sequence `Nat.narayanaCows` ($N_0 = N_1 = N_2 = 1$,
$N_{n+3} = N_{n+2} + N_n$, OEIS A000930), establishes its shifted recurrence, recurrence uniqueness
over additive commutative monoids with one and over $\mathbb{N}$, positivity, and monotonicity,
proves that its canonical cast solves `LinearRecurrence.narayanaRec`, and develops its ordinary
generating series `PowerSeries.narayanaCowsSeries` together with the two-sided functional equation
$(1 - X - X^3) N_R(X) = 1$, unit invertibility, rational closed form, and uniqueness over arbitrary
rings and fields.

## Main declarations

- `Nat.narayanaCows`, `Nat.narayanaCows_def`, `Nat.narayanaCows_zero`, `Nat.narayanaCows_one`,
  `Nat.narayanaCows_two`, `Nat.narayanaCows_add_three`, `Nat.narayanaCows_add_four`: Narayana's
  cows sequence, initial values, defining three-step recurrence $N_{n+3} = N_{n+2} + N_n$, and
  shifted four-step recurrence $N_{n+4} = N_{n+3} + N_{n+1}$.
- `Nat.eq_natCast_narayanaCows_of_rec`, `Nat.eq_narayanaCows_of_rec`: recurrence uniqueness over
  arbitrary additive commutative monoids with one and over $\mathbb{N}$.
- `Nat.narayanaCows_pos`, `Nat.one_le_narayanaCows`, `Nat.narayanaCows_le_succ`,
  `Nat.narayanaCows_mono`, `Nat.narayanaCows_lt_succ`, `Nat.narayanaCows_strictMonoOn`: strict
  positivity, weak monotonicity on $\mathbb{N}$, and strict monotonicity on $\{n \in \mathbb{N} :
  2 \le n\}$.
- `LinearRecurrence.isSolution_narayanaRec_narayanaCows`: verification that $n \mapsto (N_n)_R$
  solves `LinearRecurrence.narayanaRec R` over any commutative semiring $R$.
- `PowerSeries.narayanaCowsSeries`, `PowerSeries.narayanaCowsSeries_def`,
  `PowerSeries.coeff_narayanaCowsSeries`, `PowerSeries.constantCoeff_narayanaCowsSeries`,
  `PowerSeries.map_narayanaCowsSeries`, `PowerSeries.one_sub_X_sub_X_cube_mul_narayanaCowsSeries`,
  `PowerSeries.narayanaCowsSeries_mul_one_sub_X_sub_X_cube`,
  `PowerSeries.isUnit_one_sub_X_sub_X_cube`, `PowerSeries.narayanaCowsSeries_eq_invOfUnit`,
  `PowerSeries.eq_narayanaCowsSeries_iff`, `PowerSeries.existsUnique_narayanaCowsSeries`,
  `PowerSeries.narayanaCowsSeries_eq_inv`: ordinary generating series, functional identity
  $(1 - X - X^3) N_R(X) = 1$, unit invertibility, rational inverse formula, and uniqueness.

## References

* Tomislav Došlić, Luka Podrug, *Identities for full-history Horadam sequences*,
  arXiv:2212.06734 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped PowerSeries

/-! ### Narayana's cows sequence, recurrence uniqueness, positivity, and monotonicity -/

namespace Nat

/-- The `n`-th term $N_n$ of Narayana's cows sequence (OEIS A000930), defined recursively by
$N_0 = 1$, $N_1 = 1$, $N_2 = 1$, and $N_{n + 3} = N_{n + 2} + N_n$. -/
@[expose] def narayanaCows : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | n + 3 => narayanaCows (n + 2) + narayanaCows n

/-- The zeroth term of Narayana's cows sequence is `1`. -/
@[simp, grind =]
theorem narayanaCows_zero : narayanaCows 0 = 1 := rfl

/-- The first term of Narayana's cows sequence is `1`. -/
@[simp, grind =]
theorem narayanaCows_one : narayanaCows 1 = 1 := rfl

/-- The second term of Narayana's cows sequence is `1`. -/
@[simp, grind =]
theorem narayanaCows_two : narayanaCows 2 = 1 := rfl

/-- Three-step defining recurrence for `Nat.narayanaCows`: $N_{n + 3} = N_{n + 2} + N_n$. -/
theorem narayanaCows_add_three (n : ℕ) :
    narayanaCows (n + 3) = narayanaCows (n + 2) + narayanaCows n := rfl

/-- Pattern-matching characterization of `Nat.narayanaCows`. -/
theorem narayanaCows_def (n : ℕ) :
    narayanaCows n =
      match n with
      | 0 => 1
      | 1 => 1
      | 2 => 1
      | m + 3 => narayanaCows (m + 2) + narayanaCows m := by
  rcases n with _ | _ | _ | m <;> rfl

/-- Small evaluation $N_3 = 2$. -/
theorem narayanaCows_three : narayanaCows 3 = 2 := rfl

/-- Small evaluation $N_4 = 3$. -/
theorem narayanaCows_four : narayanaCows 4 = 3 := rfl

/-- Small evaluation $N_5 = 4$. -/
theorem narayanaCows_five : narayanaCows 5 = 4 := rfl

/-- Small evaluation $N_6 = 6$. -/
theorem narayanaCows_six : narayanaCows 6 = 6 := rfl

/-- Small evaluation $N_7 = 9$. -/
theorem narayanaCows_seven : narayanaCows 7 = 9 := rfl

/-- Small evaluation $N_8 = 13$. -/
theorem narayanaCows_eight : narayanaCows 8 = 13 := rfl

/-- Shifted four-step recurrence for `Nat.narayanaCows`: $N_{n + 4} = N_{n + 3} + N_{n + 1}$. -/
theorem narayanaCows_add_four (n : ℕ) :
    narayanaCows (n + 4) = narayanaCows (n + 3) + narayanaCows (n + 1) := rfl

/-- Recurrence uniqueness for Narayana's cows sequence over an additive commutative monoid with
one $R$: any sequence $f : \mathbb{N} \to R$ satisfying $f(0) = 1$, $f(1) = 1$, $f(2) = 1$, and
$f(n + 3) = f(n + 2) + f(n)$ equals the canonical cast of `Nat.narayanaCows`. -/
theorem eq_natCast_narayanaCows_of_rec {R : Type*} [AddCommMonoidWithOne R] {f : ℕ → R}
    (h0 : f 0 = 1) (h1 : f 1 = 1) (h2 : f 2 = 1)
    (hrec : ∀ n : ℕ, f (n + 3) = f (n + 2) + f n) (n : ℕ) :
    f n = (narayanaCows n : R) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | n
    · simp [h0]
    · simp [h1]
    · simp [h2]
    · rw [hrec, narayanaCows_add_three, Nat.cast_add, ih (n + 2) (by omega), ih n (by omega)]

/-- Recurrence uniqueness for `Nat.narayanaCows` on $\mathbb{N}$. -/
theorem eq_narayanaCows_of_rec {f : ℕ → ℕ} (h0 : f 0 = 1) (h1 : f 1 = 1) (h2 : f 2 = 1)
    (hrec : ∀ n : ℕ, f (n + 3) = f (n + 2) + f n) (n : ℕ) :
    f n = narayanaCows n :=
  eq_natCast_narayanaCows_of_rec h0 h1 h2 hrec n

/-- Every term $N_n$ of Narayana's cows sequence is strictly positive. -/
theorem narayanaCows_pos (n : ℕ) : 0 < narayanaCows n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | m
    · decide
    · decide
    · decide
    · rw [narayanaCows_add_three]
      have hm : 0 < narayanaCows m := ih m (by omega)
      omega

/-- Every term $N_n$ of Narayana's cows sequence is at least `1`. -/
theorem one_le_narayanaCows (n : ℕ) : 1 ≤ narayanaCows n :=
  narayanaCows_pos n

/-- One-step weak monotonicity for `Nat.narayanaCows`:
$N_n \le N_{n + 1}$ for all $n \in \mathbb{N}$. -/
theorem narayanaCows_le_succ (n : ℕ) : narayanaCows n ≤ narayanaCows (n + 1) := by
  rcases n with _ | _ | m
  · decide
  · decide
  · rw [show m + 2 + 1 = m + 3 from rfl, narayanaCows_add_three]
    exact Nat.le_add_right _ _

/-- `Nat.narayanaCows` is monotone on $\mathbb{N}$. -/
theorem narayanaCows_mono : Monotone narayanaCows :=
  monotone_nat_of_le_succ narayanaCows_le_succ

/-- One-step strict growth for `Nat.narayanaCows` starting at $n \ge 2$:
$N_n < N_{n + 1}$ whenever $2 \le n$. -/
theorem narayanaCows_lt_succ {n : ℕ} (hn : 2 ≤ n) : narayanaCows n < narayanaCows (n + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + 2 + 1 = m + 3 from rfl, narayanaCows_add_three]
  have hm : 0 < narayanaCows m := narayanaCows_pos m
  omega

/-- `Nat.narayanaCows` is strictly increasing on `{n : ℕ | 2 ≤ n}`. -/
theorem narayanaCows_strictMonoOn : StrictMonoOn narayanaCows (Set.Ici 2) := by
  intro a ha b hb hab
  simp only [Set.mem_Ici] at ha hb
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab.le
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
  clear hb hab
  induction d with
  | zero => exact narayanaCows_lt_succ ha
  | succ d ih =>
    have hstep : narayanaCows (a + (d + 1)) < narayanaCows (a + (d + 2)) := by
      rw [show a + (d + 2) = (a + (d + 1)) + 1 from by omega]
      exact narayanaCows_lt_succ (by omega)
    exact ih.trans hstep

end Nat

/-! ### Solution to `LinearRecurrence.narayanaRec` -/

namespace LinearRecurrence

/-- The sequence `n ↦ (Nat.narayanaCows n : R)` solves the homogeneous Narayana linear recurrence
`LinearRecurrence.narayanaRec R` over any commutative semiring $R$. -/
theorem isSolution_narayanaRec_narayanaCows (R : Type*) [CommSemiring R] :
    (narayanaRec R).IsSolution (fun n ↦ (Nat.narayanaCows n : R)) := by
  rw [isSolution_narayanaRec_iff]
  intro n
  simp [Nat.narayanaCows_add_three]

end LinearRecurrence

/-! ### Ordinary generating series and rational functional equation -/

namespace PowerSeries

section Semiring

variable (R : Type*) [Semiring R]

/-- The ordinary generating series $\sum_{n \ge 0} N_n X^n \in R\llbracket X \rrbracket$ of
Narayana's cows sequence over a semiring $R$. -/
@[expose] def narayanaCowsSeries : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (Nat.narayanaCows n : R)

/-- Unfolding formula for `PowerSeries.narayanaCowsSeries`. -/
theorem narayanaCowsSeries_def :
    narayanaCowsSeries R = PowerSeries.mk fun n ↦ (Nat.narayanaCows n : R) := rfl

variable {R}

/-- The `n`-th coefficient of `PowerSeries.narayanaCowsSeries R` is `(Nat.narayanaCows n : R)`. -/
@[simp, grind =]
theorem coeff_narayanaCowsSeries (n : ℕ) :
    coeff n (narayanaCowsSeries R) = (Nat.narayanaCows n : R) :=
  coeff_mk n _

/-- The constant coefficient of `PowerSeries.narayanaCowsSeries R` is `1`. -/
@[simp, grind =]
theorem constantCoeff_narayanaCowsSeries : constantCoeff (narayanaCowsSeries R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_narayanaCowsSeries, Nat.narayanaCows_zero,
    Nat.cast_one]

/-- Semiring homomorphisms preserve `PowerSeries.narayanaCowsSeries`. -/
@[simp]
theorem map_narayanaCowsSeries {S : Type*} [Semiring S] (f : R →+* S) :
    (narayanaCowsSeries R).map f = narayanaCowsSeries S := by
  ext n
  simp

end Semiring

section Ring

/-- **Left generating-series functional equation.** Over every ring $R$,
$(1 - X - X^3) N_R(X) = 1$ in $R\llbracket X \rrbracket$. -/
theorem one_sub_X_sub_X_cube_mul_narayanaCowsSeries (R : Type*) [Ring R] :
    (1 - X - X ^ 3) * narayanaCowsSeries R = 1 := by
  ext n
  have hmul :
      (1 - X - X ^ 3 : R⟦X⟧) * narayanaCowsSeries R =
        narayanaCowsSeries R - X ^ 1 * narayanaCowsSeries R - X ^ 3 * narayanaCowsSeries R := by
    rw [sub_mul, sub_mul, one_mul, pow_one]
  rw [hmul, map_sub, map_sub]
  rcases n with _ | _ | _ | m
  · simp [coeff_X_pow_mul']
  · simp [coeff_X_pow_mul']
  · simp [coeff_X_pow_mul']
  · rw [show m + 1 + 1 + 1 = m + 3 from rfl]
    simp [coeff_X_pow_mul', Nat.narayanaCows_add_three, add_sub_cancel_left]

/-- **Right generating-series functional equation.** Over every ring $R$,
$N_R(X) (1 - X - X^3) = 1$ in $R\llbracket X \rrbracket$. -/
theorem narayanaCowsSeries_mul_one_sub_X_sub_X_cube (R : Type*) [Ring R] :
    narayanaCowsSeries R * (1 - X - X ^ 3) = 1 := by
  have hZ : narayanaCowsSeries ℤ * (1 - X - X ^ 3) = 1 := by
    rw [mul_comm, one_sub_X_sub_X_cube_mul_narayanaCowsSeries]
  have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
  simpa using h

/-- The cubic polynomial series $1 - X - X^3$ is a unit in $R\llbracket X \rrbracket$ over any
ring $R$. -/
theorem isUnit_one_sub_X_sub_X_cube (R : Type*) [Ring R] :
    IsUnit (1 - X - X ^ 3 : R⟦X⟧) := by
  rw [isUnit_iff_constantCoeff]
  simp

/-- **Rational closed form of `narayanaCowsSeries` via `invOfUnit`.** Over any ring $R$,
$N_R(X) = (1 - X - X^3)^{-1}$ in $R\llbracket X \rrbracket$. -/
theorem narayanaCowsSeries_eq_invOfUnit (R : Type*) [Ring R] :
    narayanaCowsSeries R = (1 - X - X ^ 3 : R⟦X⟧).invOfUnit 1 := by
  have hu : constantCoeff (1 - X - X ^ 3 : R⟦X⟧) = ↑(1 : Rˣ) := by simp
  calc
    narayanaCowsSeries R
        = narayanaCowsSeries R *
            ((1 - X - X ^ 3 : R⟦X⟧) * (1 - X - X ^ 3 : R⟦X⟧).invOfUnit 1) := by
      rw [mul_invOfUnit _ 1 hu, mul_one]
    _ = (narayanaCowsSeries R * (1 - X - X ^ 3)) * (1 - X - X ^ 3 : R⟦X⟧).invOfUnit 1 := by
      rw [mul_assoc]
    _ = (1 - X - X ^ 3 : R⟦X⟧).invOfUnit 1 := by
      rw [narayanaCowsSeries_mul_one_sub_X_sub_X_cube, one_mul]

/-- Uniqueness characterization of `PowerSeries.narayanaCowsSeries`: over any ring $R$, a formal
power series $f \in R\llbracket X \rrbracket$ equals `narayanaCowsSeries R` if and only if
$(1 - X - X^3) f = 1$. -/
theorem eq_narayanaCowsSeries_iff {R : Type*} [Ring R] {f : R⟦X⟧} :
    f = narayanaCowsSeries R ↔ (1 - X - X ^ 3) * f = 1 := by
  constructor
  · rintro rfl
    exact one_sub_X_sub_X_cube_mul_narayanaCowsSeries R
  · intro hf
    have hu : constantCoeff (1 - X - X ^ 3 : R⟦X⟧) = ↑(1 : Rˣ) := by simp
    have hN := one_sub_X_sub_X_cube_mul_narayanaCowsSeries R
    calc
      f = (1 - X - X ^ 3 : R⟦X⟧).invOfUnit 1 * ((1 - X - X ^ 3) * f) := by
        rw [← mul_assoc, invOfUnit_mul _ 1 hu, one_mul]
      _ = (1 - X - X ^ 3 : R⟦X⟧).invOfUnit 1 * ((1 - X - X ^ 3) * narayanaCowsSeries R) := by
        rw [hf, hN]
      _ = narayanaCowsSeries R := by
        rw [← mul_assoc, invOfUnit_mul _ 1 hu, one_mul]

/-- Existence and uniqueness of the solution to $(1 - X - X^3) f = 1$ in
$R\llbracket X \rrbracket$ over any ring $R$. -/
theorem existsUnique_narayanaCowsSeries (R : Type*) [Ring R] :
    ∃! f : R⟦X⟧, (1 - X - X ^ 3) * f = 1 :=
  ⟨narayanaCowsSeries R, one_sub_X_sub_X_cube_mul_narayanaCowsSeries R,
    fun _ hf ↦ eq_narayanaCowsSeries_iff.mpr hf⟩

end Ring

section Field

/-- **Rational closed form of `narayanaCowsSeries` over a field.** Over any field $K$,
$N_K(X) = (1 - X - X^3)^{-1}$ in $K\llbracket X \rrbracket$. -/
theorem narayanaCowsSeries_eq_inv (K : Type*) [Field K] :
    narayanaCowsSeries K = (1 - X - X ^ 3)⁻¹ := by
  have hu : constantCoeff (1 - X - X ^ 3 : K⟦X⟧) = ↑(1 : Kˣ) := by simp
  rw [narayanaCowsSeries_eq_invOfUnit K, invOfUnit_eq' _ 1 hu]

end Field

end PowerSeries
