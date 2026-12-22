module

public import TauCeti.NumberTheory.DedekindSum

import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Classical Dedekind Sum Corollaries

Classical Dedekind sums `TauCeti.dedekindSum`, their boundary evaluations, symmetries,
periodicity, modular-inverse invariance, unit-numerator closed form, and rational reciprocity law
are provided upstream by `TauCeti.NumberTheory.DedekindSum`.

This module preserves the additional `PaperLib` evaluations and cleared-denominator reciprocity
corollary over `TauCeti.dedekindSum`.

## Main declarations

- `GaussSum.dedekindSum_one_three`: explicit non-vanishing evaluation $s(1, 3) = 1 / 18$.
- `GaussSum.dedekindSum_reciprocity_nat`: cleared-denominator Dedekind reciprocity law
  $12 a c\,\bigl(s(a, c) + s(c, a)\bigr) = a^2 + c^2 + 1 - 3 a c$ for positive coprime
  $a, c \in \mathbb{N}$.
-/

@[expose] public section

namespace GaussSum

/-- Concrete non-vanishing evaluation $s(1, 3) = 1 / 18$. -/
theorem dedekindSum_one_three : TauCeti.dedekindSum 1 3 = 1 / 18 := by
  rw [TauCeti.dedekindSum_one_left (by decide)]
  norm_num

/-- Dedekind's reciprocity law in cleared-denominator form: for positive coprime natural numbers
$a, c > 0$,
$12 a c\,\bigl(s(a, c) + s(c, a)\bigr) = a^2 + c^2 + 1 - 3 a c$. -/
theorem dedekindSum_reciprocity_nat (a c : ℕ) (ha : 0 < a) (hc : 0 < c)
    (hcop : Nat.Coprime a c) :
    12 * (a : ℚ) * (c : ℚ) *
        (TauCeti.dedekindSum (a : ℤ) (c : ℤ) + TauCeti.dedekindSum (c : ℤ) (a : ℤ)) =
      (a : ℚ) ^ 2 + (c : ℚ) ^ 2 + 1 - 3 * (a : ℚ) * (c : ℚ) := by
  have hrec := TauCeti.dedekindSum_add_dedekindSum (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hc)
    (Nat.Coprime.isCoprime hcop)
  have haQ : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hcQ : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  rw [hrec]
  push_cast
  field_simp
  ring

end GaussSum
