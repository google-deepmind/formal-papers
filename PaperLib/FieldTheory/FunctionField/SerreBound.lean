/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.CurveZetaEuler
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Genus
public import TauCeti.AlgebraicGeometry.EllipticCurve.CurveX3SubX
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus

import PaperLib.NumberTheory.FunctionField.HasseWeilSerre
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.PointPlace
import TauCeti.FieldTheory.FunctionField.Place.ConstantField
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
import TauCeti.FieldTheory.FunctionField.RiemannRoch.RatFunc

/-!
# Serre's Improvement to the Hasse--Weil Bound for Algebraic Function Fields

This module develops Serre's improvement to the Hasse--Weil bound (Serre 1983; Stichtenoth,
*Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009, Theorem 5.3.1) for an
arbitrary algebraic function field `F / k` of one variable over an exact finite constant field `k`
(`q = |k|`, genus `g = TauCeti.genus k F`), under standard Lean axioms:

`|(N_1(F / k): ℝ) - (q + 1)| ≤ g * ⌊2 √q⌋`.

Building on the palindromic trace-polynomial and AM--GM proof in
`PaperLib.NumberTheory.FunctionField.HasseWeilSerre` and the constant-field extension place
splitting theory in `PaperLib.AlgebraicGeometry.LangWeilHypersurface.CurveZetaEuler`, this
module provides:

1. The Serre upper-bound function `FunctionField.serreBound q g = q + 1 + g * ⌊2 √q⌋`, its
   integer square-root identity `⌊2 √q⌋ = Nat.sqrt (4 * q)`, monotonicity, and the exact
   classification of strict improvement over the Hasse--Weil bound
   `(serreBound q g: ℝ) < q + 1 + 2 g √q ↔ 1 ≤ g ∧ ¬ IsSquare q`.
2. Serre's two-sided, upper, and lower bounds on rational places
   `{P: TauCeti.Place k F | P.degree = 1}` in both real-floor and natural-square-root forms,
   together with the genus-zero exact count and the rational-place existence criterion
   `g * ⌊2 √q⌋ ≤ q → ∃ P, P.degree = 1`.
3. Constant-extension Serre bounds for the degree-divisor place sums
   `N_n(F / k) = ∑_{deg P ∣ n} deg P` (`TauCeti.placeDegreeDivSum k F n`) for every `n ≥ 1`, and
   the corresponding existence criterion for places of degree dividing `n`.
4. Concrete non-vacuity, strict-improvement, and sharpness witnesses over `𝔽_3`:
   `RatFunc (ZMod 3)` (genus `0`, tight), `y^2 = x^3 - x` (genus `1`, demonstrating
   `⌊2 √3⌋ = 3 < 2 √3` and `serreBound 3 1 = 7 < 4 + 2 √3`), and the Serre-maximal and
   Serre-minimal elliptic curves `y^2 = x^3 - x ± 1` over `ZMod 3`.

## Main declarations

* `FunctionField.serreBound`, `FunctionField.serreBound_def`, `FunctionField.serreBound_eq_natSqrt`,
  `FunctionField.floor_two_mul_sqrt_eq_natSqrt`, `FunctionField.serreBound_zero_genus`,
  `FunctionField.serreBound_sq`, `FunctionField.serreBound_mono_genus`,
  `FunctionField.serreBound_mono_card`, `FunctionField.serreBound_cast_le_hasseWeil`,
  `FunctionField.floor_two_mul_sqrt_lt_two_mul_sqrt_iff`,
  `FunctionField.serreBound_cast_lt_hasseWeil_iff`.
* `FunctionField.abs_natCard_rationalPlaces_sub_le_genus_mul_floor_two_sqrt`,
  `FunctionField.natCard_rationalPlaces_le_serreBound`, `FunctionField.serre_bound_lower`,
  `FunctionField.natCard_rationalPlaces_le_add_mul_natSqrt`,
  `FunctionField.serre_bound_lower_natSqrt`,
  `FunctionField.natCard_rationalPlaces_eq_card_add_one_of_genus_eq_zero`,
  `FunctionField.exists_rationalPlace_of_genus_mul_floor_two_sqrt_le_card`.
* `FunctionField.abs_placeDegreeDivSum_sub_le_genus_mul_floor_two_sqrt_pow`,
  `FunctionField.placeDegreeDivSum_le_serreBound_pow`,
  `FunctionField.card_pow_add_one_le_placeDegreeDivSum_add`,
  `FunctionField.exists_place_degree_dvd_of_genus_mul_floor_two_sqrt_pow_le`.
* `FunctionField.ratFunc_zmod_three_serreBound_tight`,
  `FunctionField.curveX3SubX_zmod_three_serre_strict_improvement`,
  `FunctionField.weierstrass_zmod_three_attains_serreBound`,
  `FunctionField.weierstrass_zmod_three_attains_serre_bound_lower`.

## Source correspondence

* — `FunctionField.serreBound`, `FunctionField.serreBound_def`.
* — `FunctionField.floor_two_mul_sqrt_eq_natSqrt`,
  `FunctionField.serreBound_eq_natSqrt`, `FunctionField.serreBound_zero_genus`,
  `FunctionField.serreBound_sq`, `FunctionField.serreBound_mono_genus`,
  `FunctionField.serreBound_mono_card`, `FunctionField.serreBound_cast_le_hasseWeil`,
  `FunctionField.floor_two_mul_sqrt_lt_two_mul_sqrt_iff`,
  `FunctionField.serreBound_cast_lt_hasseWeil_iff`.
* —
  `FunctionField.abs_natCard_rationalPlaces_sub_le_genus_mul_floor_two_sqrt`,
  `FunctionField.natCard_rationalPlaces_le_serreBound`, `FunctionField.serre_bound_lower`,
  `FunctionField.natCard_rationalPlaces_le_add_mul_natSqrt`,
  `FunctionField.serre_bound_lower_natSqrt`.
* —
  `FunctionField.natCard_rationalPlaces_eq_card_add_one_of_genus_eq_zero`,
  `FunctionField.exists_rationalPlace_of_genus_mul_floor_two_sqrt_le_card`.
* —
  `FunctionField.abs_placeDegreeDivSum_sub_le_genus_mul_floor_two_sqrt_pow`,
  `FunctionField.placeDegreeDivSum_le_serreBound_pow`,
  `FunctionField.card_pow_add_one_le_placeDegreeDivSum_add`,
  `FunctionField.exists_place_degree_dvd_of_genus_mul_floor_two_sqrt_pow_le`.
* — `FunctionField.ratFunc_zmod_three_serreBound_tight`,
  `FunctionField.curveX3SubX_zmod_three_serre_strict_improvement`,
  `FunctionField.weierstrass_zmod_three_attains_serreBound`,
  `FunctionField.weierstrass_zmod_three_attains_serre_bound_lower`.

## References

* Cesar Hilario, Rodrigo Salomão, Renato Vidal Martins, *Maximal singular curves over finite
  fields from elliptic and hyperelliptic curves*, arXiv:2609.22557 (2026) (source licensed under
  CC BY 4.0).
-/

public section

namespace FunctionField

/-! ### 1. The Serre bound function and arithmetic properties -/

section Arithmetic

/-- **Serre's upper bound** on the number of rational places of an algebraic function field of
genus `g` over a finite constant field of cardinality `q`:
`serreBound q g = q + 1 + g * ⌊2 √q⌋`. -/
noncomputable def serreBound (q g : ℕ) : ℕ :=
  q + 1 + g * Nat.floor (2 * Real.sqrt (q : ℝ))

/-- Definitional expansion of `FunctionField.serreBound`. -/
theorem serreBound_def (q g : ℕ) :
    serreBound q g = q + 1 + g * Nat.floor (2 * Real.sqrt (q : ℝ)) := by
  rfl

/-- The floor `⌊2 √q⌋` coincides with the integer square root `Nat.sqrt (4 * q)`. -/
theorem floor_two_mul_sqrt_eq_natSqrt (q : ℕ) :
    Nat.floor (2 * Real.sqrt (q : ℝ)) = Nat.sqrt (4 * q) :=
  (TauCeti.natSqrt_four_mul_eq_floor_two_sqrt q).symm

/-- Integer square-root expression for `FunctionField.serreBound`:
`serreBound q g = q + 1 + g * Nat.sqrt (4 * q)`. -/
theorem serreBound_eq_natSqrt (q g : ℕ) :
    serreBound q g = q + 1 + g * Nat.sqrt (4 * q) := by
  rw [serreBound_def, floor_two_mul_sqrt_eq_natSqrt]

/-- At genus `0`, Serre's bound reduces to `q + 1`. -/
@[simp]
theorem serreBound_zero_genus (q : ℕ) : serreBound q 0 = q + 1 := by
  rw [serreBound_def, zero_mul, add_zero]

/-- Over a square field cardinality `q = m ^ 2`, Serre's bound agrees with Hasse--Weil:
`serreBound (m ^ 2) g = m ^ 2 + 1 + 2 * g * m`. -/
theorem serreBound_sq (m g : ℕ) :
    serreBound (m ^ 2) g = m ^ 2 + 1 + 2 * g * m := by
  rw [serreBound_eq_natSqrt, show 4 * m ^ 2 = (2 * m) ^ 2 by ring, Nat.sqrt_eq']
  ring

/-- `FunctionField.serreBound` is monotone in the genus `g`. -/
theorem serreBound_mono_genus {q g₁ g₂ : ℕ} (h : g₁ ≤ g₂) :
    serreBound q g₁ ≤ serreBound q g₂ := by
  rw [serreBound_eq_natSqrt, serreBound_eq_natSqrt]
  gcongr

/-- `FunctionField.serreBound` is monotone in the constant-field cardinality `q`. -/
theorem serreBound_mono_card {q₁ q₂ g : ℕ} (h : q₁ ≤ q₂) :
    serreBound q₁ g ≤ serreBound q₂ g := by
  rw [serreBound_eq_natSqrt, serreBound_eq_natSqrt]
  have hsqrt : Nat.sqrt (4 * q₁) ≤ Nat.sqrt (4 * q₂) := Nat.sqrt_le_sqrt (by omega)
  exact Nat.add_le_add (Nat.add_le_add_right h 1) (Nat.mul_le_mul_left g hsqrt)

/-- Serre's bound is always at most the Hasse--Weil bound `q + 1 + 2 g √q`. -/
theorem serreBound_cast_le_hasseWeil (q g : ℕ) :
    (serreBound q g : ℝ) ≤ (q : ℝ) + 1 + 2 * (g : ℝ) * Real.sqrt (q : ℝ) := by
  rw [serreBound_def]
  push_cast
  have hfl : (Nat.floor (2 * Real.sqrt (q : ℝ)) : ℝ) ≤ 2 * Real.sqrt (q : ℝ) :=
    Nat.floor_le (by positivity)
  have hmul : (g : ℝ) * (Nat.floor (2 * Real.sqrt (q : ℝ)) : ℝ) ≤
      (g : ℝ) * (2 * Real.sqrt (q : ℝ)) :=
    mul_le_mul_of_nonneg_left hfl (Nat.cast_nonneg g)
  linarith

/-- The floor `⌊2 √q⌋` is strictly smaller than `2 √q` if and only if `q` is not a square. -/
theorem floor_two_mul_sqrt_lt_two_mul_sqrt_iff (q : ℕ) :
    (Nat.floor (2 * Real.sqrt (q : ℝ)) : ℝ) < 2 * Real.sqrt (q : ℝ) ↔ ¬ IsSquare q := by
  have hle : (Nat.floor (2 * Real.sqrt (q : ℝ)) : ℝ) ≤ 2 * Real.sqrt (q : ℝ) :=
    Nat.floor_le (by positivity)
  rw [lt_iff_le_and_ne, and_iff_right hle, not_iff_not]
  constructor
  · intro heq
    set s : ℕ := Nat.floor (2 * Real.sqrt (q : ℝ))
    have hsqR : ((s ^ 2 : ℕ) : ℝ) = ((4 * q : ℕ) : ℝ) := by
      push_cast
      rw [heq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg q)]
      ring
    have hsq : s ^ 2 = 4 * q := by exact_mod_cast hsqR
    rcases Nat.even_or_odd s with ⟨m, hm⟩ | ⟨m, hm⟩
    · refine ⟨m, ?_⟩
      rw [hm] at hsq
      nlinarith
    · rw [hm] at hsq
      have hodd : (2 * m + 1) ^ 2 = 4 * (m ^ 2 + m) + 1 := by ring
      omega
  · rintro ⟨m, rfl⟩
    have hsqrt : 2 * Real.sqrt ((m * m : ℕ) : ℝ) = ((2 * m : ℕ) : ℝ) := by
      push_cast
      rw [Real.sqrt_mul_self (Nat.cast_nonneg m)]
    rw [hsqrt, Nat.floor_natCast]

/-- Serre's bound strictly improves the Hasse--Weil bound if and only if `g ≥ 1` and `q` is not a
perfect square. -/
theorem serreBound_cast_lt_hasseWeil_iff (q g : ℕ) :
    (serreBound q g : ℝ) < (q : ℝ) + 1 + 2 * (g : ℝ) * Real.sqrt (q : ℝ) ↔
      1 ≤ g ∧ ¬ IsSquare q := by
  rw [serreBound_def]
  push_cast
  have hfl : (Nat.floor (2 * Real.sqrt (q : ℝ)) : ℝ) ≤ 2 * Real.sqrt (q : ℝ) :=
    Nat.floor_le (by positivity)
  rw [← floor_two_mul_sqrt_lt_two_mul_sqrt_iff]
  constructor
  · intro hlt
    have hmul : (g : ℝ) * (Nat.floor (2 * Real.sqrt (q : ℝ)) : ℝ) <
        (g : ℝ) * (2 * Real.sqrt (q : ℝ)) := by linarith
    have hg : 1 ≤ g := by
      rcases Nat.eq_zero_or_pos g with rfl | hgpos
      · simp at hmul
      · omega
    have hgR : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (by omega)
    exact ⟨hg, lt_of_mul_lt_mul_left hmul hgR.le⟩
  · rintro ⟨hg, hlt⟩
    have hgR : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmul : (g : ℝ) * (Nat.floor (2 * Real.sqrt (q : ℝ)) : ℝ) <
        (g : ℝ) * (2 * Real.sqrt (q : ℝ)) :=
      mul_lt_mul_of_pos_left hlt hgR
    linarith

end Arithmetic

/-! ### 2. Serre's improvement to the Hasse--Weil bound -/

section SerreBoundTheorems

private lemma natCard_setOf_degree_eq_one_eq_subtype
    {k F : Type*} [Field k] [Field F] [Algebra k F] :
    Nat.card {P : TauCeti.Place k F | P.degree = 1} =
      Nat.card {P : TauCeti.Place k F // P.degree = 1} :=
  Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ Iff.rfl)

/-- **Serre's improvement to the Hasse--Weil bound** (Serre 1983): for any algebraic function
field `F / k` of one variable over an exact finite constant field `k` with `q = |k|` and genus
`g = TauCeti.genus k F`,

`|(N_1(F / k) : ℝ) - (q + 1)| ≤ g * ⌊2 √q⌋`. -/
theorem abs_natCard_rationalPlaces_sub_le_genus_mul_floor_two_sqrt
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : TauCeti.IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) :
    |(Nat.card {P : TauCeti.Place k F | P.degree = 1} : ℝ) - ((Nat.card k : ℝ) + 1)| ≤
      (TauCeti.genus k F : ℝ) * (Nat.floor (2 * Real.sqrt (Nat.card k : ℝ)) : ℝ) := by
  rw [natCard_setOf_degree_eq_one_eq_subtype, floor_two_mul_sqrt_eq_natSqrt]
  exact TauCeti.abs_natCard_rationalPlaces_sub_le_genus_mul_natSqrt_four_mul hF hex

/-- **Serre's upper bound** on rational places:
`N_1(F / k) ≤ FunctionField.serreBound (Nat.card k) (TauCeti.genus k F)`. -/
theorem natCard_rationalPlaces_le_serreBound
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : TauCeti.IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) :
    Nat.card {P : TauCeti.Place k F | P.degree = 1} ≤
      serreBound (Nat.card k) (TauCeti.genus k F) := by
  rw [natCard_setOf_degree_eq_one_eq_subtype, serreBound_eq_natSqrt]
  exact TauCeti.natCard_rationalPlaces_le_add_genus_mul_natSqrt_four_mul hF hex

/-- **Serre's lower bound** on rational places:
`|k| + 1 ≤ N_1(F / k) + g * ⌊2 √|k|⌋`. -/
theorem serre_bound_lower
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : TauCeti.IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) :
    Nat.card k + 1 ≤
      Nat.card {P : TauCeti.Place k F | P.degree = 1} +
        TauCeti.genus k F * Nat.floor (2 * Real.sqrt (Nat.card k : ℝ)) := by
  rw [natCard_setOf_degree_eq_one_eq_subtype, floor_two_mul_sqrt_eq_natSqrt]
  exact TauCeti.card_add_one_le_natCard_rationalPlaces_add_genus_mul_natSqrt_four_mul hF hex

/-- **Serre's upper bound in integer square-root form**:
`N_1(F / k) ≤ |k| + 1 + g * Nat.sqrt (4 * |k|)`. -/
theorem natCard_rationalPlaces_le_add_mul_natSqrt
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : TauCeti.IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) :
    Nat.card {P : TauCeti.Place k F | P.degree = 1} ≤
      Nat.card k + 1 + TauCeti.genus k F * Nat.sqrt (4 * Nat.card k) := by
  rw [← serreBound_eq_natSqrt]
  exact natCard_rationalPlaces_le_serreBound hF hex

/-- **Serre's lower bound in integer square-root form**:
`|k| + 1 ≤ N_1(F / k) + g * Nat.sqrt (4 * |k|)`. -/
theorem serre_bound_lower_natSqrt
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : TauCeti.IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) :
    Nat.card k + 1 ≤
      Nat.card {P : TauCeti.Place k F | P.degree = 1} +
        TauCeti.genus k F * Nat.sqrt (4 * Nat.card k) := by
  rw [← floor_two_mul_sqrt_eq_natSqrt]
  exact serre_bound_lower hF hex

/-- Any genus-zero algebraic function field over an exact finite constant field `k` has exactly
`|k| + 1` rational places. -/
theorem natCard_rationalPlaces_eq_card_add_one_of_genus_eq_zero
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : TauCeti.IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hg : TauCeti.genus k F = 0) :
    Nat.card {P : TauCeti.Place k F | P.degree = 1} = Nat.card k + 1 := by
  have hup := natCard_rationalPlaces_le_serreBound hF hex
  have hlo := serre_bound_lower hF hex
  rw [hg, serreBound_zero_genus] at hup
  rw [hg, zero_mul, add_zero] at hlo
  exact le_antisymm hup hlo

/-- **Serre rational-place existence criterion**: if `g * ⌊2 √|k|⌋ ≤ |k|`, then `F / k` admits at
least one rational place. -/
theorem exists_rationalPlace_of_genus_mul_floor_two_sqrt_le_card
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : TauCeti.IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (h : TauCeti.genus k F * Nat.floor (2 * Real.sqrt (Nat.card k : ℝ)) ≤ Nat.card k) :
    ∃ P : TauCeti.Place k F, P.degree = 1 := by
  have hlo := serre_bound_lower hF hex
  have hpos : 0 < Nat.card {P : TauCeti.Place k F | P.degree = 1} := by omega
  have hne : Nonempty {P : TauCeti.Place k F | P.degree = 1} := (Nat.card_pos_iff.mp hpos).1
  obtain ⟨⟨P, hP⟩⟩ := hne
  exact ⟨P, hP⟩

end SerreBoundTheorems

/-! ### 3. Serre bounds for constant-field extensions and higher-degree place sums -/

section ConstantExtensions

/-- **Serre's bound for the `n`-th degree-divisor place sum**
`N_n(F / k) = ∑_{deg P ∣ n} deg P` (`TauCeti.placeDegreeDivSum k F n`): for every `n ≥ 1`,

`|(N_n(F / k) : ℝ) - (|k|^n + 1)| ≤ g * ⌊2 √(|k|^n)⌋`. -/
theorem abs_placeDegreeDivSum_sub_le_genus_mul_floor_two_sqrt_pow
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : TauCeti.IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {n : ℕ} (hn : 0 < n) :
    |(TauCeti.placeDegreeDivSum k F n : ℝ) - ((Nat.card k : ℝ) ^ n + 1)| ≤
      (TauCeti.genus k F : ℝ) * (Nat.floor (2 * Real.sqrt ((Nat.card k : ℝ) ^ n)) : ℝ) := by
  obtain ⟨F', k', hfd, hnorm, hsplit, hcomp, hcard, -, hex', hF', hgenus⟩ :=
    TauCeti.exists_constantExtension_of_pos hF hex hn
  have _ : FiniteDimensional k k' := hfd
  have _ : Normal k k' := hnorm
  have _ : Finite k' := Module.finite_of_finite k
  have hcount :
      Nat.card {P' : TauCeti.Place k' F' | P'.degree = 1} = TauCeti.placeDegreeDivSum k F n := by
    rw [← TauCeti.rationalPlaceCount_def k' F']
    exact TauCeti.rationalPlaceCount_constantExtension hF hex hn hsplit hcomp
  have hb := abs_natCard_rationalPlaces_sub_le_genus_mul_floor_two_sqrt hF' hex'
  rw [hcount, hcard, hgenus, Nat.cast_pow] at hb
  exact hb

/-- **Upper Serre bound for the `n`-th degree-divisor place sum**:
`N_n(F / k) ≤ serreBound (|k|^n) (genus k F)` for every `n ≥ 1`. -/
theorem placeDegreeDivSum_le_serreBound_pow
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : TauCeti.IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {n : ℕ} (hn : 0 < n) :
    TauCeti.placeDegreeDivSum k F n ≤ serreBound (Nat.card k ^ n) (TauCeti.genus k F) := by
  have hb := (abs_le.mp
    (abs_placeDegreeDivSum_sub_le_genus_mul_floor_two_sqrt_pow hF hex hn)).2
  rw [serreBound_def]
  have hcast : (TauCeti.placeDegreeDivSum k F n : ℝ) ≤
      ((Nat.card k ^ n + 1 +
        TauCeti.genus k F * Nat.floor (2 * Real.sqrt ((Nat.card k ^ n : ℕ) : ℝ)) : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast hcast

/-- **Lower Serre bound for the `n`-th degree-divisor place sum**:
`|k|^n + 1 ≤ N_n(F / k) + g * ⌊2 √(|k|^n)⌋` for every `n ≥ 1`. -/
theorem card_pow_add_one_le_placeDegreeDivSum_add
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : TauCeti.IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {n : ℕ} (hn : 0 < n) :
    Nat.card k ^ n + 1 ≤
      TauCeti.placeDegreeDivSum k F n +
        TauCeti.genus k F * Nat.floor (2 * Real.sqrt ((Nat.card k : ℝ) ^ n)) := by
  have hb := (abs_le.mp
    (abs_placeDegreeDivSum_sub_le_genus_mul_floor_two_sqrt_pow hF hex hn)).1
  have hcast : ((Nat.card k ^ n + 1 : ℕ) : ℝ) ≤
      ((TauCeti.placeDegreeDivSum k F n +
        TauCeti.genus k F * Nat.floor (2 * Real.sqrt ((Nat.card k : ℝ) ^ n)) : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast hcast

/-- If `n ≥ 1` and `g * ⌊2 √(|k|^n)⌋ ≤ |k|^n`, then `F / k` admits a place of degree dividing
`n`. -/
theorem exists_place_degree_dvd_of_genus_mul_floor_two_sqrt_pow_le
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : TauCeti.IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {n : ℕ} (hn : 0 < n)
    (h : TauCeti.genus k F * Nat.floor (2 * Real.sqrt ((Nat.card k : ℝ) ^ n)) ≤
      Nat.card k ^ n) :
    ∃ P : TauCeti.Place k F, P.degree ∣ n := by
  have hlo := card_pow_add_one_le_placeDegreeDivSum_add hF hex hn
  have hpos : 0 < TauCeti.placeDegreeDivSum k F n := by omega
  by_contra hnone
  push Not at hnone
  have hzero : TauCeti.placeDegreeDivSum k F n = 0 := by
    rw [TauCeti.placeDegreeDivSum_def]
    have hfun : (fun P : TauCeti.Place k F ↦ if P.degree ∣ n then P.degree else 0) = 0 := by
      funext P
      simp [hnone P]
    rw [hfun]
    exact finsum_zero
  omega

end ConstantExtensions

/-! ### 4. Concrete non-vacuity, strict-improvement, and sharpness witnesses -/

section Witnesses

private lemma natCard_rationalPlaces_weierstrass_set {k : Type*} [Field k] [Fintype k]
    (W : WeierstrassCurve k) [W.IsElliptic] (P : k × k → Prop) [DecidablePred P]
    (hP : ∀ p : k × k, W.toAffine.Equation p.1 p.2 ↔ P p) :
    Nat.card {Q : TauCeti.Place k W.toAffine.FunctionField | Q.degree = 1} =
      1 + Fintype.card {p : k × k // P p} := by
  rw [natCard_setOf_degree_eq_one_eq_subtype]
  have _ : W.toAffine.IsElliptic := inferInstanceAs W.IsElliptic
  let e₁ : W.toAffine.Point ≃ {Q : TauCeti.Place k W.toAffine.FunctionField // Q.degree = 1} :=
    W.toAffine.pointEquivDegreeOnePlace
  let e₂ : W.toAffine.Point ≃ Option {p : k × k // P p} :=
    { toFun := fun Q ↦ match Q with
        | .zero => none
        | .some x y h => some ⟨(x, y), (hP (x, y)).mp h.1⟩
      invFun := fun o ↦ match o with
        | none => .zero
        | some p => .mk ((hP p.val).mpr p.property)
      left_inv := fun Q ↦ by cases Q <;> rfl
      right_inv := fun o ↦ by rcases o with _ | ⟨⟨x, y⟩, h⟩ <;> rfl }
  rw [← Nat.card_congr e₁, Nat.card_congr e₂, Nat.card_eq_fintype_card, Fintype.card_option,
    add_comm]

private lemma natSqrt_twelve_eq_three : Nat.sqrt 12 = 3 := by
  have hlt : Nat.sqrt 12 < 4 := Nat.sqrt_lt'.mpr (by decide)
  have hge : 3 ≤ Nat.sqrt 12 := Nat.le_sqrt.mpr (by decide)
  omega

private lemma not_isSquare_three : ¬ IsSquare (3 : ℕ) := by
  rintro ⟨m, hm⟩
  have hlt : m < 2 := by nlinarith
  interval_cases m <;> omega

/-- Genus-`0` non-vacuity and tightness witness on `RatFunc (ZMod 3)`: `RatFunc (ZMod 3)` is an
algebraic function field over exact constant field `ZMod 3` of genus `0`, with `4` rational places
attaining `serreBound (Nat.card (ZMod 3)) 0 = 4`. -/
theorem ratFunc_zmod_three_serreBound_tight :
    TauCeti.IsFunctionField (ZMod 3) (RatFunc (ZMod 3)) ∧
      IsIntegrallyClosedIn (ZMod 3) (RatFunc (ZMod 3)) ∧
      TauCeti.genus (ZMod 3) (RatFunc (ZMod 3)) = 0 ∧
      Nat.card {P : TauCeti.Place (ZMod 3) (RatFunc (ZMod 3)) | P.degree = 1} = 4 ∧
      serreBound (Nat.card (ZMod 3)) (TauCeti.genus (ZMod 3) (RatFunc (ZMod 3))) = 4 := by
  have hF : TauCeti.IsFunctionField (ZMod 3) (RatFunc (ZMod 3)) :=
    TauCeti.IsFunctionField.ratFunc (ZMod 3)
  have hex : IsIntegrallyClosedIn (ZMod 3) (RatFunc (ZMod 3)) :=
    (TauCeti.Place.infty (ZMod 3)).isIntegrallyClosedIn_of_degree_eq_one
      (TauCeti.Place.degree_infty (ZMod 3))
  have hg : TauCeti.genus (ZMod 3) (RatFunc (ZMod 3)) = 0 := TauCeti.genus_ratFunc (ZMod 3)
  have hN1 : Nat.card {P : TauCeti.Place (ZMod 3) (RatFunc (ZMod 3)) | P.degree = 1} = 4 := by
    rw [natCard_rationalPlaces_eq_card_add_one_of_genus_eq_zero hF hex hg, Nat.card_zmod]
  refine ⟨hF, hex, hg, hN1, ?_⟩
  rw [hg, serreBound_zero_genus, Nat.card_zmod]

/-- Genus-`1` non-vacuity and strict-improvement witness on `y^2 = x^3 - x` over `𝔽_3`:
this elliptic function field has genus `1`, `4` rational places, `⌊2 √3⌋ = 3`, and
`serreBound 3 1 = 7 < 3 + 1 + 2 * 1 * √3`, demonstrating that Serre's bound strictly sharpens the
Hasse--Weil bound. -/
theorem curveX3SubX_zmod_three_serre_strict_improvement :
    let F := (TauCeti.CurveX3SubX.curve (ZMod 3)).toAffine.FunctionField
    TauCeti.IsFunctionField (ZMod 3) F ∧
      IsIntegrallyClosedIn (ZMod 3) F ∧
      TauCeti.genus (ZMod 3) F = 1 ∧
      Nat.card {P : TauCeti.Place (ZMod 3) F | P.degree = 1} = 4 ∧
      Nat.floor (2 * Real.sqrt (Nat.card (ZMod 3) : ℝ)) = 3 ∧
      serreBound (Nat.card (ZMod 3)) (TauCeti.genus (ZMod 3) F) = 7 ∧
      (serreBound (Nat.card (ZMod 3)) (TauCeti.genus (ZMod 3) F) : ℝ) <
        (Nat.card (ZMod 3) : ℝ) + 1 +
          2 * (TauCeti.genus (ZMod 3) F : ℝ) * Real.sqrt (Nat.card (ZMod 3) : ℝ) := by
  have _ : NeZero (2 : ZMod 3) := ⟨by decide⟩
  have _ : (TauCeti.CurveX3SubX.curve (ZMod 3)).toAffine.IsElliptic :=
    inferInstanceAs (TauCeti.CurveX3SubX.curve (ZMod 3)).IsElliptic
  have hF := (TauCeti.CurveX3SubX.curve (ZMod 3)).toAffine.isFunctionField
  have hex := (TauCeti.CurveX3SubX.curve (ZMod 3)).toAffine.isIntegrallyClosedIn_functionField
  have hg := (TauCeti.CurveX3SubX.curve (ZMod 3)).toAffine.genus_functionField
  have hN1 :
      Nat.card {P : TauCeti.Place (ZMod 3)
        (TauCeti.CurveX3SubX.curve (ZMod 3)).toAffine.FunctionField | P.degree = 1} = 4 := by
    rw [natCard_rationalPlaces_weierstrass_set (TauCeti.CurveX3SubX.curve (ZMod 3))
      (fun p : ZMod 3 × ZMod 3 ↦ p.2 ^ 2 = p.1 ^ 3 - p.1)
      (fun p ↦ TauCeti.CurveX3SubX.equation_iff p.1 p.2)]
    decide
  have hfl : Nat.floor (2 * Real.sqrt (Nat.card (ZMod 3) : ℝ)) = 3 := by
    rw [floor_two_mul_sqrt_eq_natSqrt, Nat.card_zmod]
    exact natSqrt_twelve_eq_three
  have hsb :
      serreBound (Nat.card (ZMod 3))
        (TauCeti.genus (ZMod 3)
          (TauCeti.CurveX3SubX.curve (ZMod 3)).toAffine.FunctionField) = 7 := by
    rw [serreBound_def, hg, hfl, Nat.card_zmod]
  have hlt :
      (serreBound (Nat.card (ZMod 3))
        (TauCeti.genus (ZMod 3)
          (TauCeti.CurveX3SubX.curve (ZMod 3)).toAffine.FunctionField) : ℝ) <
      (Nat.card (ZMod 3) : ℝ) + 1 +
        2 * (TauCeti.genus (ZMod 3)
          (TauCeti.CurveX3SubX.curve (ZMod 3)).toAffine.FunctionField : ℝ) *
          Real.sqrt (Nat.card (ZMod 3) : ℝ) := by
    rw [serreBound_cast_lt_hasseWeil_iff, hg, Nat.card_zmod]
    exact ⟨le_rfl, not_isSquare_three⟩
  exact ⟨hF, hex, hg, hN1, hfl, hsb, hlt⟩

/-- Genus-`1` upper-bound sharpness witness over `𝔽_3`: the elliptic curve `y^2 = x^3 - x + 1`
has genus `1` and `7 = serreBound 3 1` rational places. -/
theorem weierstrass_zmod_three_attains_serreBound :
    let W : WeierstrassCurve (ZMod 3) := ⟨0, 0, 0, -1, 1⟩
    TauCeti.genus (ZMod 3) W.toAffine.FunctionField = 1 ∧
      Nat.card {P : TauCeti.Place (ZMod 3) W.toAffine.FunctionField | P.degree = 1} =
        serreBound (Nat.card (ZMod 3)) (TauCeti.genus (ZMod 3) W.toAffine.FunctionField) ∧
      serreBound (Nat.card (ZMod 3)) (TauCeti.genus (ZMod 3) W.toAffine.FunctionField) = 7 := by
  obtain ⟨hg, hmax⟩ := TauCeti.isSerreMaximal_weierstrass_zmod_three
  rw [TauCeti.isSerreMaximal_iff] at hmax
  refine ⟨hg, ?_, ?_⟩
  · rw [natCard_setOf_degree_eq_one_eq_subtype, serreBound_eq_natSqrt]
    exact hmax
  · rw [serreBound_eq_natSqrt, hg, Nat.card_zmod, show 4 * 3 = 12 by rfl,
      natSqrt_twelve_eq_three]

/-- Genus-`1` lower-bound sharpness witness over `𝔽_3`: the elliptic curve `y^2 = x^3 - x - 1`
has genus `1` and `1` rational place, attaining `1 + 1 * ⌊2 √3⌋ = 3 + 1`. -/
theorem weierstrass_zmod_three_attains_serre_bound_lower :
    let W : WeierstrassCurve (ZMod 3) := ⟨0, 0, 0, -1, -1⟩
    TauCeti.genus (ZMod 3) W.toAffine.FunctionField = 1 ∧
      Nat.card {P : TauCeti.Place (ZMod 3) W.toAffine.FunctionField | P.degree = 1} = 1 ∧
      Nat.card {P : TauCeti.Place (ZMod 3) W.toAffine.FunctionField | P.degree = 1} +
        TauCeti.genus (ZMod 3) W.toAffine.FunctionField *
          Nat.floor (2 * Real.sqrt (Nat.card (ZMod 3) : ℝ)) =
        Nat.card (ZMod 3) + 1 := by
  obtain ⟨hg, hmin⟩ := TauCeti.isSerreMinimal_weierstrass_zmod_three
  rw [TauCeti.isSerreMinimal_iff] at hmin
  have hfl : Nat.floor (2 * Real.sqrt (Nat.card (ZMod 3) : ℝ)) = 3 := by
    rw [floor_two_mul_sqrt_eq_natSqrt, Nat.card_zmod]
    exact natSqrt_twelve_eq_three
  have hEq :
      Nat.card {P : TauCeti.Place (ZMod 3)
        (⟨0, 0, 0, -1, -1⟩ : WeierstrassCurve (ZMod 3)).toAffine.FunctionField | P.degree = 1} +
        TauCeti.genus (ZMod 3)
          (⟨0, 0, 0, -1, -1⟩ : WeierstrassCurve (ZMod 3)).toAffine.FunctionField *
          Nat.floor (2 * Real.sqrt (Nat.card (ZMod 3) : ℝ)) =
        Nat.card (ZMod 3) + 1 := by
    rw [natCard_setOf_degree_eq_one_eq_subtype, floor_two_mul_sqrt_eq_natSqrt]
    exact hmin
  have hN1 :
      Nat.card {P : TauCeti.Place (ZMod 3)
        (⟨0, 0, 0, -1, -1⟩ : WeierstrassCurve (ZMod 3)).toAffine.FunctionField | P.degree = 1} =
        1 := by
    have hEq' := hEq
    rw [hg, hfl, Nat.card_zmod] at hEq'
    omega
  exact ⟨hg, hN1, hEq⟩

end Witnesses

end FunctionField
