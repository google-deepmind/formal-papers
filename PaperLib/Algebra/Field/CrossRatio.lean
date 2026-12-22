module

public import Mathlib.Algebra.Ring.Rat
public import Mathlib.Data.Set.Operations
public import TauCeti.Algebra.Field.LinearFractional

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Affine Cross-Ratios and Harmonic Quadruples over a Field

This module bridges `TauCeti.Algebra.Field.LinearFractional` and develops the algebraic theory of
the affine cross-ratio `(d - a) * (b - c) / ((d - c) * (b - a))`, its nonvanishing and non-unit
criteria, its Klein four-group invariance and anharmonic `S₃` symmetries, injectivity and
cross-ratio invariance under maps with factorized difference quotients and Möbius transformations,
harmonic quadruples `2 * (a * c + b * d) = (a + c) * (b + d)` and their classical characterizations
(cross-ratio `-1`, Newton's midpoint relation, Descartes' reciprocal relation), and the involutive
harmonic conjugate operator.

## Main declarations

* `Field.crossRatio`: affine cross-ratio `(d - a) * (b - c) / ((d - c) * (b - a))` over a field.
* `Field.crossRatio_def`: explicit formula for `Field.crossRatio`.
* `Field.crossRatio_self_fourth_first`, `Field.crossRatio_self_second_third`,
  `Field.crossRatio_fourth_eq_second`: boundary evaluations at `d = a`, `b = c`, and `d = b`.
* `Field.crossRatio_ne_zero_iff`, `Field.crossRatio_ne_zero`, `Field.crossRatio_ne_one_iff`,
  `Field.crossRatio_ne_one`: nonvanishing and non-unit criteria for `Field.crossRatio`.
* `Field.crossRatio_swap_pairs`, `Field.crossRatio_swap_both`, `Field.crossRatio_reverse`:
  Klein four-group symmetries preserving `Field.crossRatio`.
* `Field.crossRatio_swap_first_second`, `Field.crossRatio_swap_third_fourth`,
  `Field.crossRatio_swap_first_third`, `Field.crossRatio_swap_second_fourth`,
  `Field.crossRatio_swap_second_third`: anharmonic `S₃` transformations of `Field.crossRatio`.
* `Field.crossRatio_mul_crossRatio`: multiplicative cocycle identity in the second/fourth slots.
* `Field.injOn_of_sub_eq_div`, `Field.crossRatio_comp_of_sub_eq_div`, `Field.injOn_moebius`,
  `Field.moebius_ne_moebius`, `Field.crossRatio_moebius`: injectivity, distinctness preservation,
  and cross-ratio invariance under maps with factorized difference quotients and linear fractional
  transformations.
* `Field.IsHarmonicQuadruple`, `Field.isHarmonicQuadruple_def`, `Field.isHarmonicQuadruple_iff`:
  cleared-denominator harmonicity predicate `2 * (a * c + b * d) = (a + c) * (b + d)` over a
  commutative ring, together with dihedral symmetries
  `Field.IsHarmonicQuadruple.swap_first_third`, `Field.IsHarmonicQuadruple.swap_second_fourth`,
  and `Field.IsHarmonicQuadruple.swap_pairs`.
* `Field.crossRatio_eq_neg_one_iff`, `Field.isHarmonicQuadruple_iff_mul_sub_midpoint`,
  `Field.isHarmonicQuadruple_iff_inv_add_inv`, `Field.isHarmonicQuadruple_tfae`: equivalent
  characterizations of harmonic quadruples.
* `Field.harmonicConjugate`, `Field.harmonicConjugate_def`, `Field.harmonicConjugate_swap`,
  `Field.harmonicConjugate_zero_left`, `Field.isHarmonicQuadruple_harmonicConjugate`,
  `Field.eq_harmonicConjugate_iff`, `Field.two_mul_harmonicConjugate_ne_add`,
  `Field.harmonicConjugate_involutive`: affine harmonic conjugate and its involution property.
* `Field.exists_isHarmonicQuadruple_rat`, `Field.exists_not_isHarmonicQuadruple_rat`:
  non-vacuity and non-tautology witnesses over `ℚ`.

## References

* Keisuke Taga, Hiroya Nakao, *Watanabe-Strogatz Invariants in the Liouvillian Dynamics of
  Coupled Phase Oscillators via the Koopman Framework*, arXiv:2603.18809 (2026) (source licensed
  under CC BY 4.0).
-/

public section

namespace Field

section CrossRatio

variable {K : Type*} [Field K]

/-- The affine cross-ratio `(d - a) * (b - c) / ((d - c) * (b - a))` of four elements `a, b, c, d`
of a field `K`, normalized so that `crossRatio a b c a = 0` and `crossRatio a b c b = 1` for
distinct `a, b, c`. -/
def crossRatio (a b c d : K) : K :=
  (d - a) * (b - c) / ((d - c) * (b - a))

/-- Explicit defining formula for `Field.crossRatio`. -/
theorem crossRatio_def (a b c d : K) :
    crossRatio a b c d = (d - a) * (b - c) / ((d - c) * (b - a)) := by
  rfl

/-- Normalization of `Field.crossRatio`: when the fourth point equals the first, the cross-ratio
vanishes. -/
@[simp, grind =]
theorem crossRatio_self_fourth_first (a b c : K) : crossRatio a b c a = 0 := by
  simp [crossRatio_def]

/-- Degenerate evaluation of `Field.crossRatio`: when the second and third points coincide, the
cross-ratio vanishes. -/
@[simp, grind =]
theorem crossRatio_self_second_third (a b d : K) : crossRatio a b b d = 0 := by
  simp [crossRatio_def]

/-- When `b ≠ a` and `b ≠ c`, the affine cross-ratio `crossRatio a b c b` equals `1`. -/
theorem crossRatio_fourth_eq_second {a b c : K} (hba : b ≠ a) (hbc : b ≠ c) :
    crossRatio a b c b = 1 := by
  rw [crossRatio_def, mul_comm (b - a) (b - c)]
  exact div_self (mul_ne_zero (sub_ne_zero.mpr hbc) (sub_ne_zero.mpr hba))

/-- Klein four-group symmetry: swapping the first pair `(a, b)` with `(c, d)` preserves the
cross-ratio. -/
theorem crossRatio_swap_pairs (a b c d : K) :
    crossRatio c d a b = crossRatio a b c d := by
  rw [crossRatio_def, crossRatio_def]
  congr 1 <;> ring

/-- Klein four-group symmetry: simultaneously swapping `a ↔ b` and `c ↔ d` preserves the
cross-ratio. -/
theorem crossRatio_swap_both (a b c d : K) :
    crossRatio b a d c = crossRatio a b c d := by
  rw [crossRatio_def, crossRatio_def]
  congr 1 <;> ring

/-- Klein four-group symmetry: reversing the order `(a, b, c, d) ↦ (d, c, b, a)` preserves the
cross-ratio. -/
theorem crossRatio_reverse (a b c d : K) :
    crossRatio d c b a = crossRatio a b c d := by
  rw [crossRatio_swap_pairs, crossRatio_swap_both]

/-- Anharmonic transposition `(1 2)`: when `b ≠ a` and `d ≠ c`, swapping the first two points
replaces the cross-ratio `λ` by `1 - λ`. -/
theorem crossRatio_swap_first_second {a b c d : K} (hba : b ≠ a) (hdc : d ≠ c) :
    crossRatio b a c d = 1 - crossRatio a b c d := by
  have h1 : d - c ≠ 0 := sub_ne_zero.mpr hdc
  have h2 : b - a ≠ 0 := sub_ne_zero.mpr hba
  have h3 : a - b ≠ 0 := sub_ne_zero.mpr hba.symm
  rw [crossRatio_def, crossRatio_def, one_sub_div (mul_ne_zero h1 h2),
    div_eq_div_iff (mul_ne_zero h1 h3) (mul_ne_zero h1 h2)]
  ring

/-- Anharmonic transposition `(3 4)`: when `b ≠ a` and `d ≠ c`, swapping the last two points
replaces the cross-ratio `λ` by `1 - λ`. -/
theorem crossRatio_swap_third_fourth {a b c d : K} (hba : b ≠ a) (hdc : d ≠ c) :
    crossRatio a b d c = 1 - crossRatio a b c d := by
  rw [← crossRatio_swap_both, crossRatio_swap_first_second hba hdc]

/-- When `b ≠ a` and `d ≠ c`, the affine cross-ratio `crossRatio a b c d` is nonzero if and only
if `d ≠ a` and `b ≠ c`. -/
theorem crossRatio_ne_zero_iff {a b c d : K} (hba : b ≠ a) (hdc : d ≠ c) :
    crossRatio a b c d ≠ 0 ↔ d ≠ a ∧ b ≠ c := by
  have hden : (d - c) * (b - a) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hdc) (sub_ne_zero.mpr hba)
  rw [crossRatio_def, div_ne_zero_iff, and_iff_left hden, mul_ne_zero_iff, sub_ne_zero, sub_ne_zero]

/-- When `b ≠ a`, `d ≠ c`, `b ≠ c`, and `d ≠ a`, the affine cross-ratio `crossRatio a b c d` is
nonzero. -/
theorem crossRatio_ne_zero {a b c d : K} (hba : b ≠ a) (hdc : d ≠ c) (hbc : b ≠ c)
    (hda : d ≠ a) :
    crossRatio a b c d ≠ 0 :=
  (crossRatio_ne_zero_iff hba hdc).mpr ⟨hda, hbc⟩

/-- Anharmonic transposition `(1 3)`: swapping the first and third points inverts the
cross-ratio. -/
theorem crossRatio_swap_first_third (a b c d : K) :
    crossRatio c b a d = (crossRatio a b c d)⁻¹ := by
  rw [crossRatio_def, crossRatio_def, inv_div]

/-- Anharmonic transposition `(2 4)`: swapping the second and fourth points inverts the
cross-ratio. -/
theorem crossRatio_swap_second_fourth (a b c d : K) :
    crossRatio a d c b = (crossRatio a b c d)⁻¹ := by
  rw [crossRatio_swap_pairs, crossRatio_swap_first_third]

/-- When `b ≠ a` and `d ≠ c`, the affine cross-ratio `crossRatio a b c d` is distinct from `1` if
and only if `d ≠ b` and `c ≠ a`. -/
theorem crossRatio_ne_one_iff {a b c d : K} (hba : b ≠ a) (hdc : d ≠ c) :
    crossRatio a b c d ≠ 1 ↔ d ≠ b ∧ c ≠ a := by
  rw [← sub_ne_zero, ← neg_ne_zero, neg_sub, ← crossRatio_swap_first_second hba hdc,
    crossRatio_ne_zero_iff hba.symm hdc, ne_comm (a := a)]

/-- When `b ≠ a`, `d ≠ c`, `c ≠ a`, and `d ≠ b`, the affine cross-ratio `crossRatio a b c d` is
distinct from `1`. -/
theorem crossRatio_ne_one {a b c d : K} (hba : b ≠ a) (hdc : d ≠ c) (hca : c ≠ a)
    (hdb : d ≠ b) :
    crossRatio a b c d ≠ 1 :=
  (crossRatio_ne_one_iff hba hdc).mpr ⟨hdb, hca⟩

/-- Anharmonic transposition `(2 3)`: when `b ≠ a` and `d ≠ c`, swapping the middle two points
maps the cross-ratio `λ` to `λ / (λ - 1)`. -/
theorem crossRatio_swap_second_third {a b c d : K} (hba : b ≠ a) (hdc : d ≠ c) :
    crossRatio a c b d = crossRatio a b c d / (crossRatio a b c d - 1) := by
  have hden : (d - c) * (b - a) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hdc) (sub_ne_zero.mpr hba)
  rw [crossRatio_def, crossRatio_def, div_sub_one hden, div_div_div_cancel_right₀ hden]
  have hnum : (d - a) * (b - c) = -((d - a) * (c - b)) := by ring
  have hsub : (d - a) * (b - c) - (d - c) * (b - a) = -((d - b) * (c - a)) := by ring
  rw [hsub, hnum, neg_div_neg_eq]

/-- Multiplicative cocycle identity for the affine cross-ratio: when `d ≠ a` and `d ≠ c`,
`crossRatio a b c d * crossRatio a d c e = crossRatio a b c e`. -/
theorem crossRatio_mul_crossRatio {a b c d e : K} (hda : d ≠ a) (hdc : d ≠ c) :
    crossRatio a b c d * crossRatio a d c e = crossRatio a b c e := by
  have h1 : d - a ≠ 0 := sub_ne_zero.mpr hda
  have h2 : d - c ≠ 0 := sub_ne_zero.mpr hdc
  calc
    crossRatio a b c d * crossRatio a d c e
      = (e - a) * (b - c) * ((e - c)⁻¹ * (b - a)⁻¹) *
          ((d - a) * (d - a)⁻¹) * ((d - c) * (d - c)⁻¹) := by
        simp only [crossRatio_def, div_eq_mul_inv, mul_inv]
        ring
    _ = crossRatio a b c e := by
        rw [mul_inv_cancel₀ h1, mul_inv_cancel₀ h2, mul_one, mul_one, ← mul_inv,
          ← div_eq_mul_inv, crossRatio_def]

/-- A map `φ` satisfying a factorized difference formula `φ s - φ t = κ * (s - t) / (u s * u t)`
with `κ ≠ 0` and `u` nonvanishing on `S` is injective on `S`. -/
theorem injOn_of_sub_eq_div {φ u : K → K} {κ : K} {S : Set K}
    (hκ : κ ≠ 0) (hu : ∀ t ∈ S, u t ≠ 0)
    (hφ : ∀ s ∈ S, ∀ t ∈ S, φ s - φ t = κ * (s - t) / (u s * u t)) :
    Set.InjOn φ S := by
  intro s hs t ht hst
  have hzero : κ * (s - t) / (u s * u t) = 0 := by
    rw [← hφ s hs t ht, hst, sub_self]
  have hmul : κ * (s - t) = 0 :=
    (div_eq_zero_iff.mp hzero).resolve_right (mul_ne_zero (hu s hs) (hu t ht))
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hκ)

/-- Maps with factorized difference quotients `φ s - φ t = κ * (s - t) / (u s * u t)` (with `κ`
and `u` nonzero on `S`) preserve `Field.crossRatio`. -/
theorem crossRatio_comp_of_sub_eq_div {φ u : K → K} {κ : K} {S : Set K}
    (hκ : κ ≠ 0) (hu : ∀ t ∈ S, u t ≠ 0)
    (hφ : ∀ s ∈ S, ∀ t ∈ S, φ s - φ t = κ * (s - t) / (u s * u t))
    {a b c d : K} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) :
    crossRatio (φ a) (φ b) (φ c) (φ d) = crossRatio a b c d := by
  rw [crossRatio_def, crossRatio_def]
  exact TauCeti.crossRatio_comp_eq_of_sub_eq_div hκ hu hφ hd hb ha hc

/-- A linear fractional transformation `t ↦ (α * t + β) / (γ * t + δ)` with nonzero determinant
`α * δ - β * γ` is injective on `{t : K | γ * t + δ ≠ 0}`. -/
theorem injOn_moebius {α β γ δ : K} (hdet : α * δ - β * γ ≠ 0) :
    Set.InjOn (fun t ↦ (α * t + β) / (γ * t + δ)) {t : K | γ * t + δ ≠ 0} :=
  injOn_of_sub_eq_div hdet (fun _ ht ↦ ht)
    (fun _ hs _ ht ↦ TauCeti.moebius_sub_moebius ht hs)

/-- A linear fractional transformation `t ↦ (α * t + β) / (γ * t + δ)` with nonzero determinant
`α * δ - β * γ` maps distinct points with nonzero denominators to distinct values. -/
theorem moebius_ne_moebius {α β γ δ s t : K} (hdet : α * δ - β * γ ≠ 0)
    (hs : γ * s + δ ≠ 0) (ht : γ * t + δ ≠ 0) (hst : s ≠ t) :
    (α * s + β) / (γ * s + δ) ≠ (α * t + β) / (γ * t + δ) :=
  mt (injOn_moebius hdet hs ht) hst

/-- **Möbius invariance of the affine cross-ratio**: a linear fractional transformation
`t ↦ (α * t + β) / (γ * t + δ)` with nonzero determinant `α * δ - β * γ` preserves the cross-ratio
of any four points where its denominator `γ * t + δ` is nonzero. -/
theorem crossRatio_moebius {α β γ δ a b c d : K} (hdet : α * δ - β * γ ≠ 0)
    (ha : γ * a + δ ≠ 0) (hb : γ * b + δ ≠ 0) (hc : γ * c + δ ≠ 0) (hd : γ * d + δ ≠ 0) :
    crossRatio ((α * a + β) / (γ * a + δ)) ((α * b + β) / (γ * b + δ))
      ((α * c + β) / (γ * c + δ)) ((α * d + β) / (γ * d + δ)) =
      crossRatio a b c d :=
  crossRatio_comp_of_sub_eq_div (S := {t | γ * t + δ ≠ 0})
    (φ := fun t ↦ (α * t + β) / (γ * t + δ)) (u := fun t ↦ γ * t + δ) hdet (fun _ ht ↦ ht)
    (fun _ hs _ ht ↦ TauCeti.moebius_sub_moebius ht hs) ha hb hc hd

end CrossRatio

section HarmonicRing

variable {R : Type*} [CommRing R]

/-- Four elements `a, b, c, d` of a commutative ring form a **harmonic quadruple** (meaning the
pair `(a, c)` harmonically separates `(b, d)`) when `2 * (a * c + b * d) = (a + c) * (b + d)`. -/
def IsHarmonicQuadruple (a b c d : R) : Prop :=
  2 * (a * c + b * d) = (a + c) * (b + d)

/-- Explicit defining equation for `Field.IsHarmonicQuadruple`. -/
theorem isHarmonicQuadruple_def (a b c d : R) :
    IsHarmonicQuadruple a b c d = (2 * (a * c + b * d) = (a + c) * (b + d)) := by
  rfl

/-- Four elements `a, b, c, d` of a commutative ring form a harmonic quadruple if and only if
`2 * (a * c + b * d) = (a + c) * (b + d)`. -/
@[simp, grind =]
theorem isHarmonicQuadruple_iff {a b c d : R} :
    IsHarmonicQuadruple a b c d ↔ 2 * (a * c + b * d) = (a + c) * (b + d) :=
  Iff.rfl

/-- Swapping `a` and `c` within the first conjugate pair preserves harmonicity. -/
theorem IsHarmonicQuadruple.swap_first_third {a b c d : R} (h : IsHarmonicQuadruple a b c d) :
    IsHarmonicQuadruple c b a d := by
  rw [isHarmonicQuadruple_iff] at h ⊢
  linear_combination h

/-- Swapping `b` and `d` within the second conjugate pair preserves harmonicity. -/
theorem IsHarmonicQuadruple.swap_second_fourth {a b c d : R} (h : IsHarmonicQuadruple a b c d) :
    IsHarmonicQuadruple a d c b := by
  rw [isHarmonicQuadruple_iff] at h ⊢
  linear_combination h

/-- Swapping the two conjugate pairs `(a, c)` and `(b, d)` preserves harmonicity. -/
theorem IsHarmonicQuadruple.swap_pairs {a b c d : R} (h : IsHarmonicQuadruple a b c d) :
    IsHarmonicQuadruple b a d c := by
  rw [isHarmonicQuadruple_iff] at h ⊢
  linear_combination h

end HarmonicRing

section HarmonicField

variable {K : Type*} [Field K]

/-- When `b ≠ a` and `d ≠ c`, `crossRatio a b c d = -1` holds if and only if `(a, b, c, d)` is a
harmonic quadruple. -/
theorem crossRatio_eq_neg_one_iff {a b c d : K} (hba : b ≠ a) (hdc : d ≠ c) :
    crossRatio a b c d = -1 ↔ IsHarmonicQuadruple a b c d := by
  have hden : (d - c) * (b - a) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hdc) (sub_ne_zero.mpr hba)
  rw [crossRatio_def, div_eq_iff hden, isHarmonicQuadruple_iff]
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

/-- **Newton's midpoint relation**: in a field of characteristic not `2`, `(a, b, c, d)` is a
harmonic quadruple if and only if `(b - m) * (d - m) = (a - m) ^ 2` for `m = (a + c) / 2`. -/
theorem isHarmonicQuadruple_iff_mul_sub_midpoint [NeZero (2 : K)] {a b c d : K} :
    IsHarmonicQuadruple a b c d ↔
      (b - (a + c) / 2) * (d - (a + c) / 2) = (a - (a + c) / 2) ^ 2 := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  rw [isHarmonicQuadruple_iff]
  have hsub :
      (b - (a + c) / 2) * (d - (a + c) / 2) - (a - (a + c) / 2) ^ 2 =
        (2 * (a * c + b * d) - (a + c) * (b + d)) / 2 := by
    field_simp [h2]
    ring
  rw [← sub_eq_zero (a := (b - (a + c) / 2) * (d - (a + c) / 2)), hsub, div_eq_zero_iff,
    or_iff_left h2, sub_eq_zero]

/-- **Descartes' reciprocal relation**: when `b, c, d` are all distinct from `a`, `(a, b, c, d)`
is a harmonic quadruple if and only if `(b - a)⁻¹ + (d - a)⁻¹ = 2 / (c - a)`. -/
theorem isHarmonicQuadruple_iff_inv_add_inv {a b c d : K} (hba : b ≠ a) (hca : c ≠ a)
    (hda : d ≠ a) :
    IsHarmonicQuadruple a b c d ↔ (b - a)⁻¹ + (d - a)⁻¹ = 2 / (c - a) := by
  have hb : b - a ≠ 0 := sub_ne_zero.mpr hba
  have hc : c - a ≠ 0 := sub_ne_zero.mpr hca
  have hd : d - a ≠ 0 := sub_ne_zero.mpr hda
  rw [isHarmonicQuadruple_iff, inv_add_inv hb hd, div_eq_div_iff (mul_ne_zero hb hd) hc]
  exact ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩

/-- Equivalence of the four classical characterizations of a harmonic quadruple `(a, b, c, d)` in
a field of characteristic not `2`: cross-ratio `-1`, cleared polynomial relation, Newton's
midpoint formula, and Descartes' reciprocal sum formula. -/
theorem isHarmonicQuadruple_tfae [NeZero (2 : K)] {a b c d : K}
    (hba : b ≠ a) (hca : c ≠ a) (hda : d ≠ a) (hdc : d ≠ c) :
    List.TFAE [
      crossRatio a b c d = -1,
      IsHarmonicQuadruple a b c d,
      (b - (a + c) / 2) * (d - (a + c) / 2) = (a - (a + c) / 2) ^ 2,
      (b - a)⁻¹ + (d - a)⁻¹ = 2 / (c - a)] := by
  tfae_have 1 ↔ 2 := crossRatio_eq_neg_one_iff hba hdc
  tfae_have 2 ↔ 3 := isHarmonicQuadruple_iff_mul_sub_midpoint
  tfae_have 2 ↔ 4 := isHarmonicQuadruple_iff_inv_add_inv hba hca hda
  tfae_finish

/-- The affine **harmonic conjugate** `(b * (a + c) - 2 * a * c) / (2 * b - (a + c))` of `b` with
respect to the pair `(a, c)`. -/
def harmonicConjugate (a c b : K) : K :=
  (b * (a + c) - 2 * a * c) / (2 * b - (a + c))

/-- Explicit defining formula for `Field.harmonicConjugate`. -/
theorem harmonicConjugate_def (a c b : K) :
    harmonicConjugate a c b = (b * (a + c) - 2 * a * c) / (2 * b - (a + c)) := by
  rfl

/-- The harmonic conjugate with respect to `(a, c)` is symmetric in `a` and `c`. -/
theorem harmonicConjugate_swap (a c b : K) :
    harmonicConjugate c a b = harmonicConjugate a c b := by
  rw [harmonicConjugate_def, harmonicConjugate_def]
  congr 1 <;> ring

/-- Specialization of `Field.harmonicConjugate` when the first base point is `0`. -/
@[simp]
theorem harmonicConjugate_zero_left (c b : K) :
    harmonicConjugate 0 c b = b * c / (2 * b - c) := by
  simp [harmonicConjugate_def]

/-- Whenever `2 * b ≠ a + c`, `harmonicConjugate a c b` forms a harmonic quadruple with
`a, b, c`. -/
theorem isHarmonicQuadruple_harmonicConjugate {a c b : K} (hb : 2 * b ≠ a + c) :
    IsHarmonicQuadruple a b c (harmonicConjugate a c b) := by
  have hden : 2 * b - (a + c) ≠ 0 := sub_ne_zero.mpr hb
  rw [isHarmonicQuadruple_iff, harmonicConjugate_def]
  field_simp [hden]
  ring

/-- Whenever `2 * b ≠ a + c`, `d` equals `harmonicConjugate a c b` if and only if `(a, b, c, d)`
is a harmonic quadruple. -/
theorem eq_harmonicConjugate_iff {a c b d : K} (hb : 2 * b ≠ a + c) :
    d = harmonicConjugate a c b ↔ IsHarmonicQuadruple a b c d := by
  rw [harmonicConjugate_def, eq_div_iff (sub_ne_zero.mpr hb), isHarmonicQuadruple_iff]
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

/-- Whenever `a ≠ c` and `2 * b ≠ a + c`, the harmonic conjugate `d = harmonicConjugate a c b`
also satisfies `2 * d ≠ a + c`. -/
theorem two_mul_harmonicConjugate_ne_add {a c b : K} (hac : a ≠ c) (hb : 2 * b ≠ a + c) :
    2 * harmonicConjugate a c b ≠ a + c := by
  have hden : 2 * b - (a + c) ≠ 0 := sub_ne_zero.mpr hb
  rw [← sub_ne_zero, harmonicConjugate_def]
  have hdiff :
      2 * ((b * (a + c) - 2 * a * c) / (2 * b - (a + c))) - (a + c) =
        (a - c) ^ 2 / (2 * b - (a + c)) := by
    field_simp [hden]
    ring
  rw [hdiff]
  exact div_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hac)) hden

/-- Taking the harmonic conjugate with respect to distinct points `a ≠ c` is an involution away
from `2 * b = a + c`. -/
theorem harmonicConjugate_involutive {a c b : K} (hac : a ≠ c) (hb : 2 * b ≠ a + c) :
    harmonicConjugate a c (harmonicConjugate a c b) = b :=
  ((eq_harmonicConjugate_iff (two_mul_harmonicConjugate_ne_add hac hb)).mpr
    (isHarmonicQuadruple_harmonicConjugate hb).swap_second_fourth).symm

end HarmonicField

/-- Non-vacuity witness: four pairwise distinct rationals forming a harmonic quadruple. -/
theorem exists_isHarmonicQuadruple_rat :
    ∃ a b c d : ℚ, List.Pairwise (· ≠ ·) [a, b, c, d] ∧ IsHarmonicQuadruple a b c d := by
  refine ⟨0, 2, 3, 6, ?_, ?_⟩
  · simp
  · rw [isHarmonicQuadruple_iff]
    norm_num

/-- Non-tautology witness: four pairwise distinct rationals not forming a harmonic quadruple. -/
theorem exists_not_isHarmonicQuadruple_rat :
    ∃ a b c d : ℚ, List.Pairwise (· ≠ ·) [a, b, c, d] ∧ ¬ IsHarmonicQuadruple a b c d := by
  refine ⟨0, 1, 2, 3, ?_, ?_⟩
  · simp
  · rw [isHarmonicQuadruple_iff]
    norm_num

end Field

end
