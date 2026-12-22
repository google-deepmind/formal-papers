module

public import PaperLib.Combinatorics.Enumerative.Padovan

/-!
# Perrin Numbers and Generating Series

This module defines the Perrin sequence `Nat.perrin` ($Q_0 = 3$, $Q_1 = 0$, $Q_2 = 2$,
$Q_{n+3} = Q_{n+1} + Q_n$, OEIS A001608), establishes its auxiliary five-step identity, recurrence
uniqueness, zero-index characterization, positivity, monotonicity, and exact linear shift
identities relating `Nat.perrin` to `Nat.padovan`, and develops the Perrin ordinary generating
series `PowerSeries.perrinSeries` and its rational functional equation over arbitrary rings and
fields.

All results are proved from the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Nat.perrin`, `Nat.perrin_def`, `Nat.perrin_zero`..`Nat.perrin_two`, `Nat.perrin_add_three`,
  `Nat.perrin_add_five`: Perrin numbers and defining/five-step recurrences.
- `Nat.eq_natCast_perrin_of_rec`, `Nat.eq_perrin_of_rec`: recurrence uniqueness.
- `Nat.perrin_pos_of_two_le`, `Nat.perrin_eq_zero_iff`, `Nat.perrin_pos_iff`, `Nat.perrin_pos`,
  `Nat.perrin_le_succ_of_five_le`, `Nat.perrin_mono_of_five_le`, `Nat.monotoneOn_perrin_Ici`,
  `Nat.perrin_lt_succ_of_six_le`: zero-index characterization, positivity, and monotonicity.
- `Nat.perrin_eq_three_mul_padovan_add_two_mul`, `Nat.perrin_eq_two_mul_padovan_add_three_add`,
  `Nat.perrin_eq_padovan_add_three_nat`, `Nat.perrin_eq_padovan_add_three`,
  `Nat.perrin_eq_padovan_shift_five`: linear shift identities relating `Nat.perrin` and
  `Nat.padovan`.
- `PowerSeries.perrinSeries`, `PowerSeries.one_sub_X_sq_sub_X_cube_mul_perrinSeries`,
  `PowerSeries.perrinSeries_mul_one_sub_X_sq_sub_X_cube`,
  `PowerSeries.perrinSeries_eq_mul_invOfUnit`, `PowerSeries.eq_perrinSeries_iff`,
  `PowerSeries.existsUnique_perrinSeries`, `PowerSeries.perrinSeries_eq_mul_inv`,
  `PowerSeries.X_cube_mul_perrinSeries_eq`: generating series, functional equation, closed form,
  and Padovan bridge.

## Source correspondence

Companion blueprint:
- `Nat.perrin`, `Nat.perrin_def`,
  `Nat.perrin_zero`..`Nat.perrin_eleven`, `Nat.perrin_add_three`.
- `Nat.perrin_add_five`, uniqueness, positivity, and
  monotonicity.
- `Nat.perrin_eq_*`.
- &: `PowerSeries.perrinSeries*`,
  `PowerSeries.*_perrinSeries*`, `PowerSeries.X_cube_mul_perrinSeries_eq`.

## References

* S. R. Mane, *Solutions for $k$-generalized Fibonacci numbers using Fuss-Catalan numbers*,
  arXiv:2410.07922 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped PowerSeries

/-! ### Perrin numbers, recurrence uniqueness, positivity, and monotonicity -/

namespace Nat

/-- The `n`-th Perrin number $Q_n$ (OEIS A001608), defined recursively by $Q_0 = 3$, $Q_1 = 0$,
$Q_2 = 2$, and $Q_{n + 3} = Q_{n + 1} + Q_n$. -/
@[expose] def perrin : ℕ → ℕ
  | 0 => 3
  | 1 => 0
  | 2 => 2
  | n + 3 => perrin (n + 1) + perrin n

/-- The zeroth Perrin number is `3`. -/
@[simp, grind =]
theorem perrin_zero : perrin 0 = 3 := rfl

/-- The first Perrin number is `0`. -/
@[simp, grind =]
theorem perrin_one : perrin 1 = 0 := rfl

/-- The second Perrin number is `2`. -/
@[simp, grind =]
theorem perrin_two : perrin 2 = 2 := rfl

/-- Three-step defining recurrence for `Nat.perrin`: $Q_{n + 3} = Q_{n + 1} + Q_n$. -/
@[simp, grind =]
theorem perrin_add_three (n : ℕ) : perrin (n + 3) = perrin (n + 1) + perrin n := rfl

/-- Pattern-matching characterization of `Nat.perrin`. -/
theorem perrin_def (n : ℕ) :
    perrin n =
      match n with
      | 0 => 3
      | 1 => 0
      | 2 => 2
      | m + 3 => perrin (m + 1) + perrin m := by
  rcases n with _ | _ | _ | m <;> rfl

/-- Small evaluation $Q_3 = 3$. -/
theorem perrin_three : perrin 3 = 3 := rfl

/-- Small evaluation $Q_4 = 2$. -/
theorem perrin_four : perrin 4 = 2 := rfl

/-- Small evaluation $Q_5 = 5$. -/
theorem perrin_five : perrin 5 = 5 := rfl

/-- Small evaluation $Q_6 = 5$. -/
theorem perrin_six : perrin 6 = 5 := rfl

/-- Small evaluation $Q_7 = 7$. -/
theorem perrin_seven : perrin 7 = 7 := rfl

/-- Small evaluation $Q_8 = 10$. -/
theorem perrin_eight : perrin 8 = 10 := rfl

/-- Small evaluation $Q_9 = 12$. -/
theorem perrin_nine : perrin 9 = 12 := rfl

/-- Small evaluation $Q_{10} = 17$. -/
theorem perrin_ten : perrin 10 = 17 := rfl

/-- Small evaluation $Q_{11} = 22$. -/
theorem perrin_eleven : perrin 11 = 22 := rfl

/-- Auxiliary five-step recurrence for `Nat.perrin`: $Q_{n + 5} = Q_{n + 4} + Q_n$. -/
theorem perrin_add_five (n : ℕ) : perrin (n + 5) = perrin (n + 4) + perrin n := by
  calc
    perrin (n + 5) = perrin ((n + 2) + 3) := rfl
    _ = perrin (n + 3) + perrin (n + 2) := perrin_add_three (n + 2)
    _ = (perrin (n + 1) + perrin n) + perrin (n + 2) := by rw [perrin_add_three]
    _ = (perrin (n + 2) + perrin (n + 1)) + perrin n := by omega
    _ = perrin ((n + 1) + 3) + perrin n := by rw [perrin_add_three]
    _ = perrin (n + 4) + perrin n := rfl

/-- Recurrence uniqueness for Perrin numbers over an additive commutative monoid with one $R$:
any sequence $f : \mathbb{N} \to R$ satisfying $f(0) = 3$, $f(1) = 0$, $f(2) = 2$, and
$f(n + 3) = f(n + 1) + f(n)$ equals the canonical cast of `Nat.perrin`. -/
theorem eq_natCast_perrin_of_rec {R : Type*} [AddCommMonoidWithOne R] {f : ℕ → R}
    (h0 : f 0 = 3) (h1 : f 1 = 0) (h2 : f 2 = 2)
    (hrec : ∀ n : ℕ, f (n + 3) = f (n + 1) + f n) (n : ℕ) :
    f n = (perrin n : R) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | n
    · simp [h0]
    · simp [h1]
    · simp [h2]
    · rw [hrec, perrin_add_three, Nat.cast_add, ih (n + 1) (by omega), ih n (by omega)]

/-- Recurrence uniqueness for `Nat.perrin` on $\mathbb{N}$. -/
theorem eq_perrin_of_rec {f : ℕ → ℕ} (h0 : f 0 = 3) (h1 : f 1 = 0) (h2 : f 2 = 2)
    (hrec : ∀ n : ℕ, f (n + 3) = f (n + 1) + f n) (n : ℕ) :
    f n = perrin n :=
  eq_natCast_perrin_of_rec h0 h1 h2 hrec n

/-- Every Perrin number $Q_n$ with $n \ge 2$ is strictly positive. -/
theorem perrin_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) : 0 < perrin n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | _ | _ | m
    · omega
    · omega
    · decide
    · decide
    · decide
    · rw [show m + 5 = (m + 2) + 3 from rfl, perrin_add_three]
      have hm : 0 < perrin (m + 2) := ih (m + 2) (by omega) (by omega)
      omega

/-- Exact characterization of the zero index of `Nat.perrin`: $Q_n = 0$ if and only if
$n = 1$. -/
theorem perrin_eq_zero_iff {n : ℕ} : perrin n = 0 ↔ n = 1 := by
  rcases n with _ | _ | m
  · decide
  · decide
  · have hpos : 0 < perrin (m + 2) := perrin_pos_of_two_le (Nat.le_add_left 2 m)
    rw [show m + 1 + 1 = m + 2 from rfl]
    omega

/-- Exact characterization of strict positivity for `Nat.perrin`: $0 < Q_n$ if and only if
$n \neq 1$. -/
theorem perrin_pos_iff {n : ℕ} : 0 < perrin n ↔ n ≠ 1 := by
  rw [Nat.pos_iff_ne_zero, not_iff_comm]
  simp only [ne_eq, perrin_eq_zero_iff, not_not]

/-- Strict positivity of `Nat.perrin n` for every $n \neq 1$. -/
theorem perrin_pos {n : ℕ} (hn : n ≠ 1) : 0 < perrin n :=
  perrin_pos_iff.mpr hn

/-- For $n \ge 5$, the Perrin sequence satisfies $Q_n \le Q_{n + 1}$. -/
theorem perrin_le_succ_of_five_le {n : ℕ} (hn : 5 ≤ n) : perrin n ≤ perrin (n + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  conv_rhs =>
    rw [show m + 5 + 1 = (m + 1) + 5 from rfl, perrin_add_five,
      show m + 1 + 4 = m + 5 from rfl]
  exact Nat.le_add_right _ _

/-- The Perrin sequence is weakly increasing on $\{n \in \mathbb{N} : 5 \le n\}$. -/
theorem perrin_mono_of_five_le {m n : ℕ} (hm : 5 ≤ m) (hmn : m ≤ n) :
    perrin m ≤ perrin n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction d with
  | zero => simp
  | succ d ih =>
    exact le_trans (ih (by omega)) (perrin_le_succ_of_five_le (by omega))

/-- `Nat.perrin` is monotone on the ray `Set.Ici 5`. -/
theorem monotoneOn_perrin_Ici : MonotoneOn perrin (Set.Ici 5) :=
  fun _ hm _ _ hmn ↦ perrin_mono_of_five_le hm hmn

/-- For $n \ge 6$, the Perrin sequence is strictly step-by-step increasing: $Q_n < Q_{n + 1}$. -/
theorem perrin_lt_succ_of_six_le {n : ℕ} (hn : 6 ≤ n) : perrin n < perrin (n + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  conv_rhs => rw [show m + 6 + 1 = (m + 2) + 5 from rfl, perrin_add_five,
    show m + 2 + 4 = m + 6 from rfl]
  have hpos : 0 < perrin (m + 2) := perrin_pos_of_two_le (by omega)
  omega

/-! ### Shift identities relating Perrin and Padovan numbers -/

/-- Exact representation of `Nat.perrin` in terms of `Nat.padovan`:
$Q_n = 3 P_n + 2 P_{n + 1}$ for all $n \in \mathbb{N}$. -/
theorem perrin_eq_three_mul_padovan_add_two_mul (n : ℕ) :
    perrin n = 3 * padovan n + 2 * padovan (n + 1) := by
  symm
  refine eq_perrin_of_rec (f := fun k ↦ 3 * padovan k + 2 * padovan (k + 1)) ?_ ?_ ?_
    (fun m ↦ ?_) n
  · decide
  · decide
  · decide
  · rw [padovan_add_three, show m + 1 + 3 = m + 4 from rfl,
      show m + 4 = (m + 1) + 3 from rfl, padovan_add_three]
    omega

/-- Exact positive shift identity relating `Nat.perrin` and `Nat.padovan`:
$Q_n = 2 P_{n + 3} + P_n$ for all $n \in \mathbb{N}$. -/
theorem perrin_eq_two_mul_padovan_add_three_add (n : ℕ) :
    perrin n = 2 * padovan (n + 3) + padovan n := by
  rw [perrin_eq_three_mul_padovan_add_two_mul, padovan_add_three]
  omega

/-- Natural-number shift identity relating `Nat.perrin` and `Nat.padovan`:
$Q_n = 3 P_{n + 3} - P_{n + 1}$ for all $n \in \mathbb{N}$. -/
theorem perrin_eq_padovan_add_three_nat (n : ℕ) :
    perrin n = 3 * padovan (n + 3) - padovan (n + 1) := by
  rw [perrin_eq_three_mul_padovan_add_two_mul, padovan_add_three]
  omega

/-- Integer shift identity relating `Nat.perrin` and `Nat.padovan`:
$Q_n = 3 P_{n + 3} - P_{n + 1}$ in $\mathbb{Z}$ for all $n \in \mathbb{N}$. -/
theorem perrin_eq_padovan_add_three (n : ℕ) :
    (perrin n : ℤ) = 3 * (padovan (n + 3) : ℤ) - (padovan (n + 1) : ℤ) := by
  have h := congrArg (Nat.cast : ℕ → ℤ) (perrin_eq_three_mul_padovan_add_two_mul n)
  have h3 := congrArg (Nat.cast : ℕ → ℤ) (padovan_add_three n)
  push_cast at h h3
  linarith

/-- Integer shift identity relating `Nat.perrin` to the shifted Padovan sequence
$P_{n + 5}, P_{n + 6}, P_{n + 7}$:
$Q_n = 4 P_{n + 5} + 2 P_{n + 6} - 3 P_{n + 7}$ in $\mathbb{Z}$ for all $n \in \mathbb{N}$. -/
theorem perrin_eq_padovan_shift_five (n : ℕ) :
    (perrin n : ℤ) =
      4 * (padovan (n + 5) : ℤ) + 2 * (padovan (n + 6) : ℤ) - 3 * (padovan (n + 7) : ℤ) := by
  symm
  refine eq_natCast_perrin_of_rec (R := ℤ)
    (f := fun k ↦ 4 * (padovan (k + 5) : ℤ) + 2 * (padovan (k + 6) : ℤ) -
      3 * (padovan (k + 7) : ℤ)) ?_ ?_ ?_ (fun m ↦ ?_) n
  · decide
  · decide
  · decide
  · have h5 := congrArg (Nat.cast : ℕ → ℤ) (padovan_add_three (m + 5))
    have h6 := congrArg (Nat.cast : ℕ → ℤ) (padovan_add_three (m + 6))
    have h7 := congrArg (Nat.cast : ℕ → ℤ) (padovan_add_three (m + 7))
    push_cast at h5 h6 h7
    linarith

end Nat

/-! ### Perrin ordinary generating series and rational functional equation -/

namespace PowerSeries

section Semiring

variable (R : Type*) [Semiring R]

/-- The ordinary generating series $\sum_{n \ge 0} Q_n X^n \in R\llbracket X \rrbracket$ of the
Perrin numbers over a semiring $R$. -/
@[expose] def perrinSeries : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (Nat.perrin n : R)

/-- Unfolding formula for `PowerSeries.perrinSeries`. -/
theorem perrinSeries_def :
    perrinSeries R = PowerSeries.mk fun n ↦ (Nat.perrin n : R) := rfl

variable {R}

/-- The `n`-th coefficient of `PowerSeries.perrinSeries R` is `(Nat.perrin n : R)`. -/
@[simp, grind =]
theorem coeff_perrinSeries (n : ℕ) : coeff n (perrinSeries R) = (Nat.perrin n : R) :=
  coeff_mk n _

/-- The constant coefficient of `PowerSeries.perrinSeries R` is `3`. -/
@[simp, grind =]
theorem constantCoeff_perrinSeries : constantCoeff (perrinSeries R) = 3 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_perrinSeries, Nat.perrin_zero, Nat.cast_ofNat]

/-- Semiring homomorphisms preserve `PowerSeries.perrinSeries`. -/
@[simp]
theorem map_perrinSeries {S : Type*} [Semiring S] (f : R →+* S) :
    (perrinSeries R).map f = perrinSeries S := by
  ext n
  simp

end Semiring

section Ring

/-- **Left Perrin functional equation.** Over every ring $R$,
$(1 - X^2 - X^3) Q_R(X) = 3 - X^2$ in $R\llbracket X \rrbracket$. -/
theorem one_sub_X_sq_sub_X_cube_mul_perrinSeries (R : Type*) [Ring R] :
    (1 - X ^ 2 - X ^ 3) * perrinSeries R = 3 - X ^ 2 := by
  ext n
  have hmul :
      (1 - X ^ 2 - X ^ 3 : R⟦X⟧) * perrinSeries R =
        perrinSeries R - X ^ 2 * perrinSeries R - X ^ 3 * perrinSeries R := by
    rw [sub_mul, sub_mul, one_mul]
  have hthree : (3 : R⟦X⟧) = C (3 : R) := (map_ofNat C 3).symm
  rw [hmul, hthree, map_sub, map_sub, map_sub]
  rcases n with _ | _ | _ | m
  · simp [coeff_X_pow, coeff_X_pow_mul']
  · simp [coeff_X_pow, coeff_X_pow_mul']
  · simp [coeff_X_pow, coeff_X_pow_mul']
    norm_num
  · rw [show m + 1 + 1 + 1 = m + 3 from rfl]
    simp [coeff_X_pow, coeff_X_pow_mul', add_sub_cancel_left]

/-- **Right Perrin functional equation.** Over every ring $R$,
$Q_R(X) (1 - X^2 - X^3) = 3 - X^2$ in $R\llbracket X \rrbracket$. -/
theorem perrinSeries_mul_one_sub_X_sq_sub_X_cube (R : Type*) [Ring R] :
    perrinSeries R * (1 - X ^ 2 - X ^ 3) = 3 - X ^ 2 := by
  have hZ : perrinSeries ℤ * (1 - X ^ 2 - X ^ 3) = 3 - X ^ 2 := by
    rw [mul_comm, one_sub_X_sq_sub_X_cube_mul_perrinSeries]
  have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
  simpa [map_ofNat] using h

/-- **Rational closed form of `perrinSeries` via `invOfUnit`.** Over any ring $R$,
$Q_R(X) = (3 - X^2) (1 - X^2 - X^3)^{-1}$ in $R\llbracket X \rrbracket$. -/
theorem perrinSeries_eq_mul_invOfUnit (R : Type*) [Ring R] :
    perrinSeries R = (3 - X ^ 2) * (1 - X ^ 2 - X ^ 3 : R⟦X⟧).invOfUnit 1 := by
  have hu : constantCoeff (1 - X ^ 2 - X ^ 3 : R⟦X⟧) = ↑(1 : Rˣ) := by simp
  calc
    perrinSeries R
        = perrinSeries R *
            ((1 - X ^ 2 - X ^ 3 : R⟦X⟧) * (1 - X ^ 2 - X ^ 3 : R⟦X⟧).invOfUnit 1) := by
      rw [mul_invOfUnit _ 1 hu, mul_one]
    _ = (perrinSeries R * (1 - X ^ 2 - X ^ 3)) * (1 - X ^ 2 - X ^ 3 : R⟦X⟧).invOfUnit 1 := by
      rw [mul_assoc]
    _ = (3 - X ^ 2) * (1 - X ^ 2 - X ^ 3 : R⟦X⟧).invOfUnit 1 := by
      rw [perrinSeries_mul_one_sub_X_sq_sub_X_cube]

/-- Uniqueness characterization of `PowerSeries.perrinSeries`: over any ring $R$, a formal power
series $f \in R\llbracket X \rrbracket$ equals `perrinSeries R` if and only if
$(1 - X^2 - X^3) f = 3 - X^2$. -/
theorem eq_perrinSeries_iff {R : Type*} [Ring R] {f : R⟦X⟧} :
    f = perrinSeries R ↔ (1 - X ^ 2 - X ^ 3) * f = 3 - X ^ 2 := by
  constructor
  · rintro rfl
    exact one_sub_X_sq_sub_X_cube_mul_perrinSeries R
  · intro hf
    have hu : constantCoeff (1 - X ^ 2 - X ^ 3 : R⟦X⟧) = ↑(1 : Rˣ) := by simp
    have hQ := one_sub_X_sq_sub_X_cube_mul_perrinSeries R
    calc
      f = (1 - X ^ 2 - X ^ 3 : R⟦X⟧).invOfUnit 1 * ((1 - X ^ 2 - X ^ 3) * f) := by
        rw [← mul_assoc, invOfUnit_mul _ 1 hu, one_mul]
      _ = (1 - X ^ 2 - X ^ 3 : R⟦X⟧).invOfUnit 1 * ((1 - X ^ 2 - X ^ 3) * perrinSeries R) := by
        rw [hf, hQ]
      _ = perrinSeries R := by
        rw [← mul_assoc, invOfUnit_mul _ 1 hu, one_mul]

/-- Existence and uniqueness of the solution to $(1 - X^2 - X^3) f = 3 - X^2$ in
$R\llbracket X \rrbracket$ over any ring $R$. -/
theorem existsUnique_perrinSeries (R : Type*) [Ring R] :
    ∃! f : R⟦X⟧, (1 - X ^ 2 - X ^ 3) * f = 3 - X ^ 2 :=
  ⟨perrinSeries R, one_sub_X_sq_sub_X_cube_mul_perrinSeries R,
    fun _ hf ↦ eq_perrinSeries_iff.mpr hf⟩

/-- Generating-series bridge between `perrinSeries` and `padovanSeries` over any ring $R$:
$X^3 Q_R(X) = (3 - X^2)(P_R(X) - 1)$. -/
theorem X_cube_mul_perrinSeries_eq (R : Type*) [Ring R] :
    X ^ 3 * perrinSeries R = (3 - X ^ 2) * (padovanSeries R - 1) := by
  have hu : constantCoeff (1 - X ^ 2 - X ^ 3 : R⟦X⟧) = ↑(1 : Rˣ) := by simp
  have h1 :
      (1 - X ^ 2 - X ^ 3) * (X ^ 3 * perrinSeries R) =
        (1 - X ^ 2 - X ^ 3) * ((3 - X ^ 2) * (padovanSeries R - 1)) := by
    have hZ :
        (1 - X ^ 2 - X ^ 3 : ℤ⟦X⟧) * (X ^ 3 * perrinSeries ℤ) =
          (1 - X ^ 2 - X ^ 3) * ((3 - X ^ 2) * (padovanSeries ℤ - 1)) := by
      have hP := one_sub_X_sq_sub_X_cube_mul_padovanSeries ℤ
      have hQ := one_sub_X_sq_sub_X_cube_mul_perrinSeries ℤ
      calc
        (1 - X ^ 2 - X ^ 3 : ℤ⟦X⟧) * (X ^ 3 * perrinSeries ℤ)
            = X ^ 3 * ((1 - X ^ 2 - X ^ 3 : ℤ⟦X⟧) * perrinSeries ℤ) := by ring
        _ = X ^ 3 * (3 - X ^ 2) := by rw [hQ]
        _ = (3 - X ^ 2) * ((1 - X ^ 2) - (1 - X ^ 2 - X ^ 3)) := by ring
        _ = (3 - X ^ 2) * ((1 - X ^ 2 - X ^ 3) * (padovanSeries ℤ - 1)) := by
          rw [mul_sub (1 - X ^ 2 - X ^ 3 : ℤ⟦X⟧), mul_one, hP]
        _ = (1 - X ^ 2 - X ^ 3) * ((3 - X ^ 2) * (padovanSeries ℤ - 1)) := by ring
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_ofNat] using h
  calc
    X ^ 3 * perrinSeries R
        = (1 - X ^ 2 - X ^ 3 : R⟦X⟧).invOfUnit 1 *
            ((1 - X ^ 2 - X ^ 3) * (X ^ 3 * perrinSeries R)) := by
      rw [← mul_assoc, invOfUnit_mul _ 1 hu, one_mul]
    _ = (1 - X ^ 2 - X ^ 3 : R⟦X⟧).invOfUnit 1 *
            ((1 - X ^ 2 - X ^ 3) * ((3 - X ^ 2) * (padovanSeries R - 1))) := by
      rw [h1]
    _ = (3 - X ^ 2) * (padovanSeries R - 1) := by
      rw [← mul_assoc, invOfUnit_mul _ 1 hu, one_mul]

end Ring

section Field

/-- **Rational closed form of `perrinSeries` over a field.** Over any field $K$,
$Q_K(X) = (3 - X^2) (1 - X^2 - X^3)^{-1}$ in $K\llbracket X \rrbracket$. -/
theorem perrinSeries_eq_mul_inv (K : Type*) [Field K] :
    perrinSeries K = (3 - X ^ 2) * (1 - X ^ 2 - X ^ 3)⁻¹ := by
  have hu : constantCoeff (1 - X ^ 2 - X ^ 3 : K⟦X⟧) = ↑(1 : Kˣ) := by simp
  rw [perrinSeries_eq_mul_invOfUnit K, invOfUnit_eq' _ 1 hu]

end Field

end PowerSeries
