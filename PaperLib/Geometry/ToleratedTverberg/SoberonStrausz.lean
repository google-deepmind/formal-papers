/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.ToleratedTverberg.Basic
public import PaperLib.Meta.Megatheorem

import Mathlib.NumberTheory.Bertrand

/-!
# The Soberón–Strausz Prime-Power Tolerated Tverberg Theorem and Consequences

This module declares the canonical missing-pillar megatheorem for the prime-power tolerated
Tverberg bound of Soberón and Strausz (*Discrete & Computational Geometry* 47 (2012), no. 3,
455–460, Theorem 1) on `EuclideanSpace ℝ (Fin d)`
(`Convex.soberon_strausz_toleratedTverbergNumber_le`), and derives its tagged
`@[megatheorem_corollary]` consequences:

1. **Soberón–Strausz prime-power megatheorem**:
   for `1 ≤ d`, any prime power `r` (`IsPrimePow r`), and any `t : ℕ`,
   `toleratedTverbergNumber d t r ≤ (r - 1) * (t + 1) * (d + 1) + 1`.
2. **Finite-dimensional vector-space form**:
   `Convex.soberon_strausz_hasTolerantPartition`, transporting the Euclidean bound along a linear
   equivalence `E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))`.
3. **García-Colín (`r = 2`) and Larman (`r = 2, t = 1`) corollaries**:
   `Convex.garcia_colin_toleratedTverbergNumber_two_le` and
   `Convex.larman_toleratedTverbergNumber_one_two_le`.
4. **Unconditional composite-`r` bound via Bertrand's postulate**:
   `Convex.toleratedTverbergNumber_le_two_mul_sub_two`, proving
   `toleratedTverbergNumber d t r ≤ (2 * r - 2) * (t + 1) * (d + 1) + 1` for every `1 ≤ d` and
   every `2 ≤ r` (without assuming `r` is a prime power) by choosing a prime `r ≤ p ≤ 2 * (r - 1)`
   via `Nat.exists_prime_lt_and_le_two_mul` and merging `p` parts down to `r` parts.
5. **Integer-floor tolerance lower bounds**:
   `Convex.soberon_strausz_div_sub_one_le_setTolerance` and
   `Convex.soberon_strausz_div_sub_one_le_minTolerance`.

Base-case (under standard Lean axioms) witnesses (`t = 0`, `r = 1`, `d = 1`, and Mulzer–Stein
all-dimension halving)
and hypothesis-sharpness counterexamples (under standard Lean axioms) (`r = 1` and `d = 0`) are
proved unconditionally
in `PaperLib.Geometry.ToleratedTverberg.Basic` and
`PaperLib.Geometry.ToleratedTverberg.MulzerStein`.

## Main declarations

* `Convex.soberon_strausz_toleratedTverbergNumber_le`
* `Convex.soberon_strausz_hasTolerantPartition`
* `Convex.garcia_colin_toleratedTverbergNumber_two_le`
* `Convex.larman_toleratedTverbergNumber_one_two_le`
* `Convex.toleratedTverbergNumber_le_two_mul_sub_two`
* `Convex.soberon_strausz_div_sub_one_le_setTolerance`
* `Convex.soberon_strausz_div_sub_one_le_minTolerance`
-/

@[expose] public section

namespace Convex

/-- **Soberón–Strausz Prime-Power Tolerated Tverberg Theorem** (P. Soberón and R. Strausz,
*A generalisation of Tverberg's theorem*, Discrete & Computational Geometry 47 (2012), no. 3,
455–460, Theorem 1): for every dimension `1 ≤ d`, every prime power `r` (`IsPrimePow r`), and every
tolerance `t : ℕ`, the tolerated Tverberg number on `EuclideanSpace ℝ (Fin d)` satisfies
`toleratedTverbergNumber d t r ≤ (r - 1) * (t + 1) * (d + 1) + 1`. -/
megatheorem soberon_strausz_toleratedTverbergNumber_le {d r : ℕ} (hd : 1 ≤ d)
    (hr : IsPrimePow r) (t : ℕ) :
    toleratedTverbergNumber d t r ≤ (r - 1) * (t + 1) * (d + 1) + 1

/-- **Soberón–Strausz Theorem (finite-dimensional vector-space form)**: in any finite-dimensional
real vector space `E` with `1 ≤ Module.finrank ℝ E`, for every prime power `r` (`IsPrimePow r`) and
every `t : ℕ`, any finite set `X : Finset E` with
`(r - 1) * (t + 1) * (Module.finrank ℝ E + 1) + 1 ≤ X.card` admits a `t`-tolerant `r`-partition. -/
@[megatheorem_corollary]
theorem soberon_strausz_hasTolerantPartition {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {r t : ℕ} (hd : 1 ≤ Module.finrank ℝ E) (hr : IsPrimePow r)
    {X : Finset E}
    (hcard : (r - 1) * (t + 1) * (Module.finrank ℝ E + 1) + 1 ≤ X.card) :
    HasTolerantPartition X r t := by
  let d := Module.finrank ℝ E
  let e : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (Module.finBasis ℝ E).equivFun.trans (EuclideanSpace.equiv (Fin d) ℝ).symm.toLinearEquiv
  let X' : Finset (EuclideanSpace ℝ (Fin d)) := X.map e.toAffineEquiv.toEquiv.toEmbedding
  have hr1 : 1 ≤ r := Nat.le_of_lt hr.one_lt
  have hle : toleratedTverbergNumber d t r ≤ X'.card := by
    rw [Finset.card_map]
    exact (soberon_strausz_toleratedTverbergNumber_le hd hr t).trans hcard
  exact (hasTolerantPartition_map_affineEquiv_iff e.toAffineEquiv X).mp
    (hasTolerantPartition_of_toleratedTverbergNumber_le hr1 hle)

/-- **García-Colín two-part tolerated Radon bound (`r = 2`)**: for `1 ≤ d` and any `t : ℕ`,
`toleratedTverbergNumber d t 2 ≤ (t + 1) * (d + 1) + 1`. -/
@[megatheorem_corollary]
theorem garcia_colin_toleratedTverbergNumber_two_le {d : ℕ} (hd : 1 ≤ d) (t : ℕ) :
    toleratedTverbergNumber d t 2 ≤ (t + 1) * (d + 1) + 1 := by
  simpa using soberon_strausz_toleratedTverbergNumber_le hd Nat.prime_two.isPrimePow t

/-- **Larman's theorem (`r = 2, t = 1`)**: for `1 ≤ d`,
`toleratedTverbergNumber d 1 2 ≤ 2 * d + 3`. -/
@[megatheorem_corollary]
theorem larman_toleratedTverbergNumber_one_two_le {d : ℕ} (hd : 1 ≤ d) :
    toleratedTverbergNumber d 1 2 ≤ 2 * d + 3 := by
  have h := garcia_colin_toleratedTverbergNumber_two_le hd 1
  omega

/-- **Unconditional composite-`r` tolerated Tverberg bound**: for every `1 ≤ d`, every `2 ≤ r`
(without assuming `r` is a prime power), and every `t : ℕ`,
`toleratedTverbergNumber d t r ≤ (2 * r - 2) * (t + 1) * (d + 1) + 1`. -/
@[megatheorem_corollary]
theorem toleratedTverbergNumber_le_two_mul_sub_two {d r : ℕ} (hd : 1 ≤ d) (hr : 2 ≤ r) (t : ℕ) :
    toleratedTverbergNumber d t r ≤ (2 * r - 2) * (t + 1) * (d + 1) + 1 := by
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (r - 1) (by omega)
  have hr1 : 1 ≤ r := by omega
  have hrp : r ≤ p := by omega
  have hp_sub : p - 1 ≤ 2 * r - 2 := by omega
  calc toleratedTverbergNumber d t r
      ≤ toleratedTverbergNumber d t p := toleratedTverbergNumber_mono_right d t hr1 hrp
    _ ≤ (p - 1) * (t + 1) * (d + 1) + 1 :=
        soberon_strausz_toleratedTverbergNumber_le hd hp.isPrimePow t
    _ ≤ (2 * r - 2) * (t + 1) * (d + 1) + 1 := by
        gcongr

/-- **Soberón–Strausz integer-floor lower bound on `setTolerance`**: for `1 ≤ d`, any prime power
`r`, and any finite set `X : Finset (EuclideanSpace ℝ (Fin d))`,
`(X.card - 1) / ((r - 1) * (d + 1)) - 1 ≤ setTolerance X r`. -/
@[megatheorem_corollary]
theorem soberon_strausz_div_sub_one_le_setTolerance {d r : ℕ} (hd : 1 ≤ d) (hr : IsPrimePow r)
    (X : Finset (EuclideanSpace ℝ (Fin d))) :
    (X.card - 1) / ((r - 1) * (d + 1)) - 1 ≤ setTolerance X r := by
  have hr2 : 2 ≤ r := hr.two_le
  let m := (r - 1) * (d + 1)
  have hm : 0 < m := Nat.mul_pos (by omega) (by omega)
  set q := (X.card - 1) / m
  rcases Nat.eq_zero_or_pos q with hq | hq
  · simp [hq]
  · refine le_setTolerance (by omega)
      (hasTolerantPartition_of_toleratedTverbergNumber_le (by omega) (t := q - 1) ?_)
    have hstep := soberon_strausz_toleratedTverbergNumber_le hd hr (q - 1)
    rw [Nat.sub_add_cancel hq] at hstep
    have hmul : q * m ≤ X.card - 1 := (Nat.le_div_iff_mul_le hm).mp le_rfl
    have hpos : 1 ≤ X.card := by
      by_contra! hc0
      have hc : X.card = 0 := Nat.lt_one_iff.mp hc0
      simp [q, hc] at hq
    calc toleratedTverbergNumber d (q - 1) r
        ≤ (r - 1) * q * (d + 1) + 1 := hstep
      _ = q * m + 1 := by dsimp [m]; ring
      _ ≤ (X.card - 1) + 1 := Nat.add_le_add_right hmul 1
      _ = X.card := Nat.sub_add_cancel hpos

/-- **Soberón–Strausz integer-floor lower bound on `minTolerance`**: for `1 ≤ d`, any prime power
`r`, and any `n : ℕ`, `(n - 1) / ((r - 1) * (d + 1)) - 1 ≤ minTolerance n d r`. -/
@[megatheorem_corollary]
theorem soberon_strausz_div_sub_one_le_minTolerance {d r : ℕ} (hd : 1 ≤ d) (hr : IsPrimePow r)
    (n : ℕ) :
    (n - 1) / ((r - 1) * (d + 1)) - 1 ≤ minTolerance n d r := by
  obtain ⟨X, hX, htol⟩ := exists_setTolerance_eq_minTolerance n hd r
  rw [← htol, ← hX]
  exact soberon_strausz_div_sub_one_le_setTolerance hd hr X

end Convex
