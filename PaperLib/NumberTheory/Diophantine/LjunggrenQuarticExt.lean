module

public import PaperLib.NumberTheory.Diophantine.LjunggrenQuartic

/-!
# Compatibility Interface for Ljunggren's Quartic Theorem

This module re-exports `Nat.add_one_mul_sq_add_one_eq_sq_iff` from
`PaperLib.NumberTheory.Diophantine.LjunggrenQuartic` and provides the compatibility theorem
`Nat.sq_add_one_eq_two_mul_pow_four_iff` for Ljunggren's quartic Pell equation
`y ^ 2 + 1 = 2 * z ^ 4`.

## Main declarations

* `Nat.sq_add_one_eq_two_mul_pow_four_iff`: **Ljunggren's Quartic Theorem** —
  `y ^ 2 + 1 = 2 * z ^ 4 ↔ (y = 1 ∧ z = 1) ∨ (y = 239 ∧ z = 13)` for `y, z : ℕ`.
-/

public section

namespace Nat

/-- **Ljunggren's Quartic Theorem** (W. Ljunggren, *Zur Theorie der Gleichung
$x^2 + 1 = D y^4$*, Avh. Norske Vid.-Akad. Oslo I **5**, 1942): the only natural-number solutions
to `y ^ 2 + 1 = 2 * z ^ 4` are `(y, z) = (1, 1)` and `(y, z) = (239, 13)`. -/
theorem sq_add_one_eq_two_mul_pow_four_iff {y z : Nat} :
    y ^ 2 + 1 = 2 * z ^ 4 ↔ (y = 1 ∧ z = 1) ∨ (y = 239 ∧ z = 13) :=
  ljunggren_sq_add_one_eq_two_mul_pow_four_iff

private theorem add_one_mul_sq_add_one_eq_sq_one_witness : (1 + 1) * (1 ^ 2 + 1) = 2 ^ 2 := by
  decide

end Nat
