/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.FieldTheory.FunctionField.Cartier
import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.FunctionField.HasseWeilSerre

import TauCeti.FieldTheory.FunctionField.RiemannRoch.Equiv

/-!
# Hasse–Weil Extremality and the Garcia–Tafazolian Cartier Criterion

Over a finite constant field `k` of cardinality `q = |k|`, an algebraic function field `F / k` of
genus `g = genus k F` is **Hasse–Weil maximal** if its number of rational places attains the
classical Hasse–Weil upper bound `q + 1 + 2 g √q`, and **Hasse–Weil minimal** if it attains the
lower bound `N_1(F / k) + 2 g √q = q + 1`.

This module develops the theory under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) of Hasse–Weil maximality and minimality (square-cardinality arithmetic
characterizations over `|k| = p ^ (2 * n)`, mutual exclusion in positive genus, comparisons with
Serre extremality and square-cardinality necessity, and `k`-algebra isomorphism invariance), states
the **Garcia–Tafazolian Cartier criterion** (Garcia–Tafazolian 2008, Theorem 3.3) as a canonical
`megatheorem` asserting that `C ^ n = 0` on global regular Weil differentials along any perfect
algebraic constant extension `Fbar = F · kbar` when `F / k` is Hasse–Weil maximal or minimal over
`|k| = p ^ (2 * n)` (`n ≥ 1`), derives its Cartier rank, self-extension, and `a`-number (`n = 1`)
corollaries, and proves unconditional genus-`0` base cases alongside explicit sharpness
counterexamples over `𝔽_9` demonstrating the necessity of both the Hasse–Weil extremality hypothesis
and the constant-compositum hypothesis `constantCompositum F kbar Fbar = ⊤`.

## Main definitions

* `PaperLib.FunctionField.IsHasseWeilMaximal`,
  `PaperLib.FunctionField.isHasseWeilMaximal_def`,
  `PaperLib.FunctionField.isHasseWeilMaximal_iff`,
  `PaperLib.FunctionField.IsHasseWeilMinimal`,
  `PaperLib.FunctionField.isHasseWeilMinimal_def`,
  `PaperLib.FunctionField.isHasseWeilMinimal_iff`: Hasse–Weil maximality and minimality predicates
  over finite constant fields.

## Main results

* `PaperLib.FunctionField.isHasseWeilMaximal_iff_of_card_eq_pow_two_mul`,
  `PaperLib.FunctionField.isHasseWeilMinimal_iff_of_card_eq_pow_two_mul`,
  `PaperLib.FunctionField.not_isHasseWeilMinimal_of_isHasseWeilMaximal`,
  `PaperLib.FunctionField.isHasseWeilMaximal_iff_isSerreMaximal_of_card_eq_pow_two_mul`,
  `PaperLib.FunctionField.isHasseWeilMinimal_iff_isSerreMinimal_of_card_eq_pow_two_mul`,
  `PaperLib.FunctionField.IsHasseWeilMaximal.isSerreMaximal`,
  `PaperLib.FunctionField.IsHasseWeilMinimal.isSerreMinimal`,
  `PaperLib.FunctionField.isSquare_card_of_isHasseWeilMaximal`,
  `PaperLib.FunctionField.isSquare_card_of_isHasseWeilMinimal`,
  `PaperLib.FunctionField.isHasseWeilMaximal_of_algEquiv`,
  `PaperLib.FunctionField.isHasseWeilMinimal_of_algEquiv`,
  `PaperLib.FunctionField.isHasseWeilMaximal_iff_of_algEquiv`,
  `PaperLib.FunctionField.isHasseWeilMinimal_iff_of_algEquiv`:
  square-field characterizations, positive-genus mutual exclusion, Serre bridges, square-cardinality
  necessity, and `k`-algebra isomorphism invariance.
* `PaperLib.FunctionField.garciaTafazolian_regularCartierIterate_eq_zero`: canonical `megatheorem`
  for the Garcia–Tafazolian Cartier vanishing criterion `C ^ n = 0` on `Ω_{Fbar}(0)`.
* `PaperLib.FunctionField.garciaTafazolian_cartierRank_eq_zero`,
  `PaperLib.FunctionField.garciaTafazolian_regularCartierIterate_self_eq_zero`,
  `PaperLib.FunctionField.garciaTafazolian_cartierRank_self_eq_zero`,
  `PaperLib.FunctionField.garciaTafazolian_aNumber_eq_genus_of_n_eq_one`: `@[megatheorem_corollary]`
  consequences for Cartier ranks, `F / k` itself, and maximal `a`-number over `|k| = p ^ 2`.
* `PaperLib.FunctionField.isHasseWeilMaximal_ratFunc`,
  `PaperLib.FunctionField.isHasseWeilMinimal_ratFunc`,
  `PaperLib.FunctionField.ratFunc_hasseWeil_and_regularCartierIterate_eq_zero`,
  `PaperLib.FunctionField.artinSchreier_three_five_not_hasseWeil_and_regularCartierIterate_ne_zero`,
  `PaperLib.FunctionField.ratFunc_to_artinSchreier_three_five_constantCompositum_sharpness`:
  unmarked genus-`0` base cases and hypothesis-sharpness counterexamples over `GaloisField 3 2`
  under standard Lean axioms.

## References

* A. Garcia and S. Tafazolian, *Certain maximal curves and Cartier operators*, *Acta Arithmetica*
  **135** (2008), no. 3, 199–218, Theorem 3.3, `doi:10.4064/aa135-3-1`.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Graduate Texts in Mathematics,
  vol. 254, Springer, Berlin, 2009, `doi:10.1007/978-3-540-76878-4`.
* Gilberto B. Almeida Filho, Saeed Tafazolian, Stéfani C. Vieira, *$a$-Numbers, higher Cartier
  ranks and maximality of van der Geer-van der Vlugt curves*, arXiv:2610.17476 (2026) (source
  licensed under CC BY 4.0).

## Tags

function field, Hasse-Weil bound, maximal curve, minimal curve, Cartier operator, a-number
-/

public section

noncomputable section

namespace PaperLib.FunctionField

open Module TauCeti
open scoped BigOperators _root_.IntermediateField

/-! ### 1. Hasse–Weil maximality and minimality predicates and standard Lean axioms API -/

section HasseWeilPredicates

/-- A function field `F / k` over a finite constant field `k` is **Hasse–Weil maximal** if its
number of degree-`1` places attains the Hasse–Weil upper bound `|k| + 1 + 2 g √|k|`. -/
@[expose]
def IsHasseWeilMaximal (k F : Type*) [Field k] [Finite k] [Field F] [Algebra k F] : Prop :=
  let _ : Finite k := inferInstance
  (Nat.card {P : Place k F // P.degree = 1} : ℝ) =
    (Nat.card k : ℝ) + 1 + 2 * (genus k F : ℝ) * Real.sqrt (Nat.card k : ℝ)

/-- Definitional characterization of `IsHasseWeilMaximal`. -/
theorem isHasseWeilMaximal_def (k F : Type*) [Field k] [Finite k] [Field F] [Algebra k F] :
    IsHasseWeilMaximal k F ↔
      (Nat.card {P : Place k F // P.degree = 1} : ℝ) =
        (Nat.card k : ℝ) + 1 + 2 * (genus k F : ℝ) * Real.sqrt (Nat.card k : ℝ) :=
  Iff.rfl

/-- Simp characterization of `IsHasseWeilMaximal`. -/
@[simp, grind =]
theorem isHasseWeilMaximal_iff (k F : Type*) [Field k] [Finite k] [Field F] [Algebra k F] :
    IsHasseWeilMaximal k F ↔
      (Nat.card {P : Place k F // P.degree = 1} : ℝ) =
        (Nat.card k : ℝ) + 1 + 2 * (genus k F : ℝ) * Real.sqrt (Nat.card k : ℝ) :=
  Iff.rfl

/-- A function field `F / k` over a finite constant field `k` is **Hasse–Weil minimal** if its
number of degree-`1` places attains the Hasse–Weil lower bound `N_1(F / k) + 2 g √|k| = |k| + 1`. -/
@[expose]
def IsHasseWeilMinimal (k F : Type*) [Field k] [Finite k] [Field F] [Algebra k F] : Prop :=
  let _ : Finite k := inferInstance
  (Nat.card {P : Place k F // P.degree = 1} : ℝ) +
      2 * (genus k F : ℝ) * Real.sqrt (Nat.card k : ℝ) =
    (Nat.card k : ℝ) + 1

/-- Definitional characterization of `IsHasseWeilMinimal`. -/
theorem isHasseWeilMinimal_def (k F : Type*) [Field k] [Finite k] [Field F] [Algebra k F] :
    IsHasseWeilMinimal k F ↔
      (Nat.card {P : Place k F // P.degree = 1} : ℝ) +
          2 * (genus k F : ℝ) * Real.sqrt (Nat.card k : ℝ) =
        (Nat.card k : ℝ) + 1 :=
  Iff.rfl

/-- Simp characterization of `IsHasseWeilMinimal`. -/
@[simp, grind =]
theorem isHasseWeilMinimal_iff (k F : Type*) [Field k] [Finite k] [Field F] [Algebra k F] :
    IsHasseWeilMinimal k F ↔
      (Nat.card {P : Place k F // P.degree = 1} : ℝ) +
          2 * (genus k F : ℝ) * Real.sqrt (Nat.card k : ℝ) =
        (Nat.card k : ℝ) + 1 :=
  Iff.rfl

private lemma realSqrt_card_eq_pow {k : Type*} {p n : ℕ}
    (hk : Nat.card k = p ^ (2 * n)) :
    Real.sqrt (Nat.card k : ℝ) = (p ^ n : ℝ) := by
  rw [hk, show p ^ (2 * n) = (p ^ n) ^ 2 by rw [← pow_mul, mul_comm], Nat.cast_pow,
    Real.sqrt_sq (by positivity), Nat.cast_pow]

private lemma natSqrt_four_mul_card_eq {k : Type*} {p n : ℕ} (hk : Nat.card k = p ^ (2 * n)) :
    Nat.sqrt (4 * Nat.card k) = 2 * p ^ n := by
  rw [hk, show 4 * p ^ (2 * n) = (2 * p ^ n) * (2 * p ^ n) by
    rw [show 2 * n = n + n from two_mul n, pow_add]; ring, Nat.sqrt_eq]

/-- Over a finite field of even prime-power cardinality `|k| = p ^ (2 * n)`, `IsHasseWeilMaximal`
is equivalent to the natural-number identity `N_1(F / k) = p ^ (2 * n) + 1 + 2 * genus k F * p ^ n`.
-/
theorem isHasseWeilMaximal_iff_of_card_eq_pow_two_mul
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    {p n : ℕ} (hk : Nat.card k = p ^ (2 * n)) :
    IsHasseWeilMaximal k F ↔
      Nat.card {P : Place k F // P.degree = 1} = p ^ (2 * n) + 1 + 2 * genus k F * p ^ n := by
  rw [isHasseWeilMaximal_iff, realSqrt_card_eq_pow hk, hk]
  exact ⟨fun h ↦ by exact_mod_cast h, fun h ↦ by exact_mod_cast h⟩

/-- Over a finite field of even prime-power cardinality `|k| = p ^ (2 * n)`, `IsHasseWeilMinimal`
is equivalent to the natural-number identity
`N_1(F / k) + 2 * genus k F * p ^ n = p ^ (2 * n) + 1`. -/
theorem isHasseWeilMinimal_iff_of_card_eq_pow_two_mul
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    {p n : ℕ} (hk : Nat.card k = p ^ (2 * n)) :
    IsHasseWeilMinimal k F ↔
      Nat.card {P : Place k F // P.degree = 1} + 2 * genus k F * p ^ n = p ^ (2 * n) + 1 := by
  rw [isHasseWeilMinimal_iff, realSqrt_card_eq_pow hk, hk]
  exact ⟨fun h ↦ by exact_mod_cast h, fun h ↦ by exact_mod_cast h⟩

/-- A function field of positive genus over a finite field cannot be simultaneously Hasse–Weil
maximal and Hasse–Weil minimal. -/
theorem not_isHasseWeilMinimal_of_isHasseWeilMaximal
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hg : 0 < genus k F) (hmax : IsHasseWeilMaximal k F) :
    ¬ IsHasseWeilMinimal k F := by
  intro hmin
  have hsqrt : 0 < Real.sqrt (Nat.card k : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr Finite.card_pos)
  have hg_pos : (0 : ℝ) < genus k F := Nat.cast_pos.mpr hg
  have hmax' := (isHasseWeilMaximal_iff k F).mp hmax
  have hmin' := (isHasseWeilMinimal_iff k F).mp hmin
  nlinarith

/-- Over a square finite field `|k| = p ^ (2 * n)`, Hasse–Weil maximality coincides with Serre
maximality (`IsSerreMaximal`). -/
theorem isHasseWeilMaximal_iff_isSerreMaximal_of_card_eq_pow_two_mul
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    {p n : ℕ} (hk : Nat.card k = p ^ (2 * n)) :
    IsHasseWeilMaximal k F ↔ IsSerreMaximal k F := by
  rw [isHasseWeilMaximal_iff_of_card_eq_pow_two_mul hk, isSerreMaximal_iff,
    natSqrt_four_mul_card_eq hk, hk,
    show genus k F * (2 * p ^ n) = 2 * genus k F * p ^ n by ring]

/-- Over a square finite field `|k| = p ^ (2 * n)`, Hasse–Weil minimality coincides with Serre
minimality (`IsSerreMinimal`). -/
theorem isHasseWeilMinimal_iff_isSerreMinimal_of_card_eq_pow_two_mul
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    {p n : ℕ} (hk : Nat.card k = p ^ (2 * n)) :
    IsHasseWeilMinimal k F ↔ IsSerreMinimal k F := by
  rw [isHasseWeilMinimal_iff_of_card_eq_pow_two_mul hk, isSerreMinimal_iff,
    natSqrt_four_mul_card_eq hk, hk,
    show genus k F * (2 * p ^ n) = 2 * genus k F * p ^ n by ring]

private lemma natSqrt_four_mul_le_two_sqrt (q : ℕ) :
    (Nat.sqrt (4 * q) : ℝ) ≤ 2 * Real.sqrt (q : ℝ) := by
  have hsq : ((Nat.sqrt (4 * q) : ℝ)) ^ 2 ≤ (2 * Real.sqrt (q : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg q), show (2 : ℝ) ^ 2 = 4 by norm_num]
    exact_mod_cast natSqrt_four_mul_sq_le q
  nlinarith [Real.sqrt_nonneg (q : ℝ), Nat.cast_nonneg (α := ℝ) (Nat.sqrt (4 * q))]

/-- Every Hasse–Weil maximal function field over an exact finite constant field is Serre-maximal. -/
theorem IsHasseWeilMaximal.isSerreMaximal
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hmax : IsHasseWeilMaximal k F) :
    IsSerreMaximal k F := by
  rw [isSerreMaximal_iff]
  have hle : (Nat.card {P : Place k F // P.degree = 1} : ℝ) ≤
      (Nat.card k : ℝ) + 1 + (genus k F : ℝ) * (Nat.sqrt (4 * Nat.card k) : ℝ) := by
    exact_mod_cast natCard_rationalPlaces_le_add_genus_mul_natSqrt_four_mul hF hex
  have hsqrt := natSqrt_four_mul_le_two_sqrt (Nat.card k)
  have hg_nn : (0 : ℝ) ≤ genus k F := Nat.cast_nonneg _
  have hmax' := (isHasseWeilMaximal_iff k F).mp hmax
  have heq : (Nat.card {P : Place k F // P.degree = 1} : ℝ) =
      (Nat.card k : ℝ) + 1 + (genus k F : ℝ) * (Nat.sqrt (4 * Nat.card k) : ℝ) := by
    nlinarith [hg_nn]
  exact_mod_cast heq

/-- Every Hasse–Weil minimal function field over an exact finite constant field is Serre-minimal. -/
theorem IsHasseWeilMinimal.isSerreMinimal
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hmin : IsHasseWeilMinimal k F) :
    IsSerreMinimal k F := by
  rw [isSerreMinimal_iff]
  have hle : (Nat.card k : ℝ) + 1 ≤
      (Nat.card {P : Place k F // P.degree = 1} : ℝ) +
        (genus k F : ℝ) * (Nat.sqrt (4 * Nat.card k) : ℝ) := by
    exact_mod_cast card_add_one_le_natCard_rationalPlaces_add_genus_mul_natSqrt_four_mul hF hex
  have hsqrt := natSqrt_four_mul_le_two_sqrt (Nat.card k)
  have hg_nn : (0 : ℝ) ≤ genus k F := Nat.cast_nonneg _
  have hmin' := (isHasseWeilMinimal_iff k F).mp hmin
  have heq : (Nat.card {P : Place k F // P.degree = 1} : ℝ) +
      (genus k F : ℝ) * (Nat.sqrt (4 * Nat.card k) : ℝ) = (Nat.card k : ℝ) + 1 := by
    nlinarith [hg_nn]
  exact_mod_cast heq

private lemma isSquare_of_two_mul_genus_mul_sqrt_eq_int {g q : ℕ} (hg : 0 < g) {m : ℤ}
    (h : 2 * (g : ℝ) * Real.sqrt (q : ℝ) = (m : ℝ)) :
    IsSquare q := by
  have hsq : (4 * g ^ 2 * q : ℤ) = m ^ 2 := by
    have hR : ((4 * g ^ 2 * q : ℤ) : ℝ) = ((m ^ 2 : ℤ) : ℝ) := by
      push_cast
      calc (4 : ℝ) * (g : ℝ) ^ 2 * (q : ℝ)
          = (2 * (g : ℝ) * Real.sqrt (q : ℝ)) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg q)]; ring
        _ = (m : ℝ) ^ 2 := by rw [h]
    exact Int.cast_injective hR
  have hdvd : ((2 * g : ℕ) ^ 2 : ℤ) ∣ m ^ 2 := ⟨q, by push_cast; linarith⟩
  have hdvd_m : ((2 * g : ℕ) : ℤ) ∣ m := Int.pow_dvd_pow_iff (by norm_num) |>.mp hdvd
  obtain ⟨r, hr⟩ := hdvd_m
  have h2g_ne : ((2 * g : ℕ) ^ 2 : ℤ) ≠ 0 := by positivity
  have hq : (q : ℤ) = r ^ 2 := mul_left_cancel₀ h2g_ne <| by
    calc ((2 * g : ℕ) ^ 2 : ℤ) * (q : ℤ) = 4 * (g : ℤ) ^ 2 * q := by push_cast; ring
      _ = m ^ 2 := hsq
      _ = ((2 * g : ℕ) ^ 2 : ℤ) * r ^ 2 := by rw [hr]; ring
  refine ⟨r.natAbs, ?_⟩
  have hq' : (q : ℤ) = (r.natAbs : ℤ) * (r.natAbs : ℤ) := by
    rw [hq, sq, ← Int.natAbs_mul_self']
  exact_mod_cast hq'

/-- If a function field of positive genus over a finite field `k` is Hasse–Weil maximal, then
`|k|` must be a square. -/
theorem isSquare_card_of_isHasseWeilMaximal
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hg : 0 < genus k F) (hmax : IsHasseWeilMaximal k F) :
    IsSquare (Nat.card k) := by
  refine isSquare_of_two_mul_genus_mul_sqrt_eq_int hg
    (m := (Nat.card {P : Place k F // P.degree = 1} : ℤ) - ((Nat.card k : ℤ) + 1)) ?_
  have hmax' := (isHasseWeilMaximal_iff k F).mp hmax
  push_cast
  linarith

/-- If a function field of positive genus over a finite field `k` is Hasse–Weil minimal, then
`|k|` must be a square. -/
theorem isSquare_card_of_isHasseWeilMinimal
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hg : 0 < genus k F) (hmin : IsHasseWeilMinimal k F) :
    IsSquare (Nat.card k) := by
  refine isSquare_of_two_mul_genus_mul_sqrt_eq_int hg
    (m := (Nat.card k : ℤ) + 1 - (Nat.card {P : Place k F // P.degree = 1} : ℤ)) ?_
  have hmin' := (isHasseWeilMinimal_iff k F).mp hmin
  push_cast
  linarith

private lemma natCard_degree_one_and_genus_of_algEquiv
    {k F F' : Type*} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
    (e : F ≃ₐ[k] F') :
    Nat.card {P : Place k F // P.degree = 1} = Nat.card {Q : Place k F' // Q.degree = 1} ∧
      genus k F = genus k F' := by
  have hcomm (c : k) : e.toRingEquiv (algebraMap k F c) = algebraMap k F' ((RingEquiv.refl k) c) :=
    e.commutes c
  let eqv := Place.equivOfRingEquiv (RingEquiv.refl k) e.toRingEquiv hcomm
  let eqv₁ : {P : Place k F // P.degree = 1} ≃ {Q : Place k F' // Q.degree = 1} :=
    Equiv.subtypeEquiv eqv fun P ↦ by rw [Place.degree_equivOfRingEquiv]
  exact ⟨Nat.card_congr eqv₁,
    (genus_eq_of_ringEquiv (RingEquiv.refl k) e.toRingEquiv hcomm).symm⟩

/-- Transport of `IsHasseWeilMaximal` along a `k`-algebra isomorphism of function fields. -/
theorem isHasseWeilMaximal_of_algEquiv
    {k F F' : Type*} [Field k] [Finite k] [Field F] [Field F']
    [Algebra k F] [Algebra k F'] (e : F ≃ₐ[k] F')
    (h : IsHasseWeilMaximal k F) :
    IsHasseWeilMaximal k F' := by
  obtain ⟨hcard, hgen⟩ := natCard_degree_one_and_genus_of_algEquiv e
  rw [isHasseWeilMaximal_iff] at h ⊢
  rwa [← hcard, ← hgen]

/-- Transport of `IsHasseWeilMinimal` along a `k`-algebra isomorphism of function fields. -/
theorem isHasseWeilMinimal_of_algEquiv
    {k F F' : Type*} [Field k] [Finite k] [Field F] [Field F']
    [Algebra k F] [Algebra k F'] (e : F ≃ₐ[k] F')
    (h : IsHasseWeilMinimal k F) :
    IsHasseWeilMinimal k F' := by
  obtain ⟨hcard, hgen⟩ := natCard_degree_one_and_genus_of_algEquiv e
  rw [isHasseWeilMinimal_iff] at h ⊢
  rwa [← hcard, ← hgen]

/-- Equivalence invariance of `IsHasseWeilMaximal` under a `k`-algebra isomorphism. -/
theorem isHasseWeilMaximal_iff_of_algEquiv
    {k F F' : Type*} [Field k] [Finite k] [Field F] [Field F']
    [Algebra k F] [Algebra k F'] (e : F ≃ₐ[k] F') :
    IsHasseWeilMaximal k F ↔ IsHasseWeilMaximal k F' :=
  ⟨isHasseWeilMaximal_of_algEquiv e, isHasseWeilMaximal_of_algEquiv e.symm⟩

/-- Equivalence invariance of `IsHasseWeilMinimal` under a `k`-algebra isomorphism. -/
theorem isHasseWeilMinimal_iff_of_algEquiv
    {k F F' : Type*} [Field k] [Finite k] [Field F] [Field F']
    [Algebra k F] [Algebra k F'] (e : F ≃ₐ[k] F') :
    IsHasseWeilMinimal k F ↔ IsHasseWeilMinimal k F' :=
  ⟨isHasseWeilMinimal_of_algEquiv e, isHasseWeilMinimal_of_algEquiv e.symm⟩

end HasseWeilPredicates

/-! ### 2. Canonical `megatheorem` — Garcia–Tafazolian Cartier Criterion -/

section GarciaTafazolianMegatheorem

/-- **The Garcia–Tafazolian Cartier Criterion for Maximal and Minimal Curves**
(A. Garcia and S. Tafazolian, *"Certain maximal curves and Cartier operators"*, *Acta Arithmetica*
**135** (2008), no. 3, 199–218, Theorem 3.3, `doi:10.4064/aa135-3-1`):

Let `k` be a finite field of prime characteristic `p` and cardinality `|k| = p ^ (2 * n)` with
`1 ≤ n`, let `F / k` be an algebraic function field of one variable with exact constant field `k`,
and let `Fbar = F · kbar` (`constantCompositum F kbar Fbar = ⊤`) be the constant-field compositum
with a perfect algebraic extension `kbar / k` of characteristic `p` (for instance `kbar = k` or an
algebraic closure of `k`). If `F / k` is Hasse–Weil maximal or Hasse–Weil minimal over `k`, then the
`n`-th iterate `C ^ n` of the regular Cartier operator vanishes identically on global regular Weil
differentials `Ω_{Fbar}(0)`.

When `F / k` is maximal or minimal over `𝔽_{p^{2n}}`, the `p ^ (2 * n)`-Frobenius endomorphism acts
on the Jacobian of the corresponding smooth projective curve as `∓ p ^ n = ∓ π_p ^ n V_p ^ n`;
cancelling the `p`-power Frobenius isogeny `π_p ^ n` gives `π_p ^ n = ∓ V_p ^ n`, so the `n`-th
iterate of the Hasse–Witt operator on `H ^ 1(X, 𝒪_X)` and its Serre-dual Cartier iterate `C ^ n` on
`H ^ 0(X, Ω ^ 1)` vanish over an algebraic closure and hence over every perfect algebraic constant
extension `Fbar = F · kbar`. (See `ratFunc_hasseWeil_and_regularCartierIterate_eq_zero` for the
unconditional genus-`0` base case, and
`artinSchreier_three_five_not_hasseWeil_and_regularCartierIterate_ne_zero` and
`ratFunc_to_artinSchreier_three_five_constantCompositum_sharpness` for sharpness counterexamples.)
-/
megatheorem garciaTafazolian_regularCartierIterate_eq_zero
    {k F kbar Fbar : Type*} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
    {n : ℕ} (hn : 1 ≤ n) (hk : Nat.card k = p ^ (2 * n))
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [Field kbar] [PerfectField kbar] [CharP kbar p] [Field Fbar]
    [Algebra k kbar] [Algebra k Fbar] [Algebra kbar Fbar] [Algebra F Fbar]
    [IsScalarTower k kbar Fbar] [IsScalarTower k F Fbar] [Algebra.IsAlgebraic k kbar]
    (hcc : constantCompositum F kbar Fbar = ⊤)
    (hMaxMin : IsHasseWeilMaximal k F ∨ IsHasseWeilMinimal k F) :
    regularCartierIterate (k := kbar) (F := Fbar) p n = 0

end GarciaTafazolianMegatheorem

/-! ### 3. Corollaries of the Garcia–Tafazolian Cartier Criterion -/

section GarciaTafazolianCorollaries

/-- **Garcia–Tafazolian Cartier-rank vanishing along algebraic constant extensions**: under the
hypotheses of `garciaTafazolian_regularCartierIterate_eq_zero`, the `n`-th Cartier rank
`cartierRank kbar Fbar p n` vanishes. -/
@[megatheorem_corollary]
theorem garciaTafazolian_cartierRank_eq_zero
    {k F kbar Fbar : Type*} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
    {n : ℕ} (hn : 1 ≤ n) (hk : Nat.card k = p ^ (2 * n))
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [Field kbar] [PerfectField kbar] [CharP kbar p] [Field Fbar]
    [Algebra k kbar] [Algebra k Fbar] [Algebra kbar Fbar] [Algebra F Fbar]
    [IsScalarTower k kbar Fbar] [IsScalarTower k F Fbar] [Algebra.IsAlgebraic k kbar]
    (hcc : constantCompositum F kbar Fbar = ⊤)
    (hMaxMin : IsHasseWeilMaximal k F ∨ IsHasseWeilMinimal k F) :
    cartierRank kbar Fbar p n = 0 := by
  rw [cartierRank_eq_zero_iff (hF.of_constantCompositum_eq_top hcc) p n]
  exact garciaTafazolian_regularCartierIterate_eq_zero p hn hk hF hex hcc hMaxMin

/-- **Garcia–Tafazolian Cartier criterion on `F / k` itself**: if `F / k` is Hasse–Weil maximal or
minimal over a finite field `k` of cardinality `p ^ (2 * n)` (`1 ≤ n`), then
`regularCartierIterate (k := k) (F := F) p n = 0`. -/
@[megatheorem_corollary]
theorem garciaTafazolian_regularCartierIterate_self_eq_zero
    {k F : Type*} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
    {n : ℕ} (hn : 1 ≤ n) (hk : Nat.card k = p ^ (2 * n))
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hMaxMin : IsHasseWeilMaximal k F ∨ IsHasseWeilMinimal k F) :
    regularCartierIterate (k := k) (F := F) p n = 0 :=
  garciaTafazolian_regularCartierIterate_eq_zero (kbar := k) (Fbar := F) p hn hk hF hex
    (eq_top_iff.mpr fun x _ ↦ (constantCompositum F k F).algebraMap_mem x) hMaxMin

/-- **Garcia–Tafazolian Cartier-rank vanishing on `F / k` itself**: if `F / k` is Hasse–Weil maximal
or minimal over a finite field `k` of cardinality `p ^ (2 * n)` (`1 ≤ n`), then
`cartierRank k F p n = 0`. -/
@[megatheorem_corollary]
theorem garciaTafazolian_cartierRank_self_eq_zero
    {k F : Type*} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
    {n : ℕ} (hn : 1 ≤ n) (hk : Nat.card k = p ^ (2 * n))
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hMaxMin : IsHasseWeilMaximal k F ∨ IsHasseWeilMinimal k F) :
    cartierRank k F p n = 0 := by
  rw [cartierRank_eq_zero_iff hF p n]
  exact garciaTafazolian_regularCartierIterate_self_eq_zero p hn hk hF hex hMaxMin

/-- **Maximal `a`-number over `𝔽_{p^2}` (`n = 1`)**: every Hasse–Weil maximal or minimal function
field `F / k` over a finite field `k` of cardinality `p ^ (2 * 1)` satisfies
`aNumber k F p = genus k F`. -/
@[megatheorem_corollary]
theorem garciaTafazolian_aNumber_eq_genus_of_n_eq_one
    {k F : Type*} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (hk : Nat.card k = p ^ (2 * 1))
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hMaxMin : IsHasseWeilMaximal k F ∨ IsHasseWeilMinimal k F) :
    aNumber k F p = genus k F := by
  rw [aNumber_eq_genus_sub_cartierRank_one hF hex p,
    garciaTafazolian_cartierRank_self_eq_zero p (le_refl 1) hk hF hex hMaxMin, Nat.sub_zero]

end GarciaTafazolianCorollaries

/-! ### 4. Unmarked base cases and hypothesis-sharpness counterexamples (under standard Lean axioms)
-/

section StandardLeanAxiomsBaseAndSharpness

/-- Every rational function field `RatFunc k` over a finite field `k` has genus `0` and is
Hasse–Weil maximal under standard Lean axioms. -/
theorem isHasseWeilMaximal_ratFunc (k : Type*) [Field k] [Finite k] :
    IsHasseWeilMaximal k (RatFunc k) := by
  rw [isHasseWeilMaximal_iff, genus_ratFunc, Nat.cast_zero, mul_zero, zero_mul, add_zero,
    ← Nat.card_congr (Place.ratFuncDegreeOneEquiv k)]
  let instFin : Fintype k := Fintype.ofFinite k
  simp [Nat.card_eq_fintype_card]

/-- Every rational function field `RatFunc k` over a finite field `k` has genus `0` and is
Hasse–Weil minimal under standard Lean axioms. -/
theorem isHasseWeilMinimal_ratFunc (k : Type*) [Field k] [Finite k] :
    IsHasseWeilMinimal k (RatFunc k) := by
  rw [isHasseWeilMinimal_iff, genus_ratFunc, Nat.cast_zero, mul_zero, zero_mul, add_zero,
    ← Nat.card_congr (Place.ratFuncDegreeOneEquiv k)]
  let instFin : Fintype k := Fintype.ofFinite k
  simp [Nat.card_eq_fintype_card]

/-- **Genus-`0` base case of the Garcia–Tafazolian criterion (under standard Lean axioms)**: over
`k = GaloisField p (2 * n)` (`p` prime, `1 ≤ n`), `RatFunc k` has cardinality `|k| = p ^ (2 * n)`,
is an exact function field that is both Hasse–Weil maximal and Hasse–Weil minimal, and satisfies
`regularCartierIterate (k := k) (F := RatFunc k) p n = 0` unconditionally under standard Lean
axioms. -/
theorem ratFunc_hasseWeil_and_regularCartierIterate_eq_zero
    (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) :
    let k := GaloisField p (2 * n)
    Nat.card k = p ^ (2 * n) ∧
      IsFunctionField k (RatFunc k) ∧
      IsIntegrallyClosedIn k (RatFunc k) ∧
      IsHasseWeilMaximal k (RatFunc k) ∧
      IsHasseWeilMinimal k (RatFunc k) ∧
      regularCartierIterate (k := k) (F := RatFunc k) p n = 0 := by
  set k := GaloisField p (2 * n)
  have hk : Nat.card k = p ^ (2 * n) := GaloisField.card p (2 * n) (by omega)
  refine ⟨hk, IsFunctionField.ratFunc k, isIntegrallyClosedIn_ratFunc,
    isHasseWeilMaximal_ratFunc k, isHasseWeilMinimal_ratFunc k, ?_⟩
  exact (cartierRank_eq_zero_iff (IsFunctionField.ratFunc k) p n).mp (cartierRank_ratFunc k p n)

private lemma natCard_degree_one_le_finrank_mul_ratFunc
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]
    [IsScalarTower k (RatFunc k) F] [FiniteDimensional (RatFunc k) F] :
    Nat.card {P : Place k F // P.degree = 1} ≤
      Module.finrank (RatFunc k) F * (Nat.card k + 1) := by
  let instFin : Fintype k := Fintype.ofFinite k
  have hdeg_rest (Q : {P : Place k F // P.degree = 1}) :
      (Q.val.restrict k (RatFunc k)).degree = 1 := by
    have hmul := Place.degree_eq_degree_restrict_mul_relativeDegree k (RatFunc k) Q.val
    rw [Q.property] at hmul
    exact (mul_eq_one.mp hmul.symm).1
  let fiber (o : Option k) :=
    {Q : Place k F // Q.restrict k (RatFunc k) = (Place.ratFuncDegreeOneEquiv k o).val ∧
        Q.degree = 1}
  let partEquiv : (Σ o : Option k, fiber o) ≃ {P : Place k F // P.degree = 1} :=
    Equiv.ofBijective (fun x ↦ ⟨x.2.val, x.2.property.2⟩)
      ⟨fun ⟨o₁, Q₁⟩ ⟨o₂, Q₂⟩ h ↦ by
          have hQ : Q₁.val = Q₂.val := congrArg Subtype.val h
          have ho : o₁ = o₂ :=
            (Place.ratFuncDegreeOneEquiv k).injective
              (Subtype.ext (by rw [← Q₁.property.1, ← Q₂.property.1, hQ]))
          subst ho
          exact congrArg (Sigma.mk o₁) (Subtype.ext hQ),
        fun Q ↦ ⟨⟨(Place.ratFuncDegreeOneEquiv k).symm ⟨Q.val.restrict k (RatFunc k), hdeg_rest Q⟩,
          ⟨Q.val, by simp, Q.property⟩⟩, rfl⟩⟩
  have hinj_fib (o : Option k) :
      Function.Injective (fun Q : fiber o ↦
        (⟨Q.val, Q.property.1⟩ :
          {Q : Place k F // Q.restrict k (RatFunc k) =
              (Place.ratFuncDegreeOneEquiv k o).val})) := by
    rintro ⟨Q₁, _⟩ ⟨Q₂, _⟩ h
    exact Subtype.ext (Subtype.mk.inj h)
  let instFinFib (o : Option k) : Finite (fiber o) := Finite.of_injective _ (hinj_fib o)
  have hfiber_le (o : Option k) : Nat.card (fiber o) ≤ Module.finrank (RatFunc k) F := by
    set P₀ : Place k (RatFunc k) := (Place.ratFuncDegreeOneEquiv k o).val
    have hcoe :
        Nat.card {Q : Place k F // Q.restrict k (RatFunc k) = P₀} =
          {Q : Place k F | Q.restrict k (RatFunc k) = P₀}.ncard :=
      Nat.card_coe_set_eq {Q : Place k F | Q.restrict k (RatFunc k) = P₀}
    calc Nat.card (fiber o)
        ≤ Nat.card {Q : Place k F // Q.restrict k (RatFunc k) = P₀} :=
          Nat.card_le_card_of_injective _ (hinj_fib o)
      _ = {Q : Place k F | Q.restrict k (RatFunc k) = P₀}.ncard := hcoe
      _ ≤ Module.finrank (RatFunc k) F :=
          Place.ncard_setOf_restrict_eq_le_finrank k (RatFunc k) P₀
  rw [Nat.card_congr partEquiv.symm, Nat.card_sigma]
  calc ∑ o : Option k, Nat.card (fiber o)
      ≤ ∑ _ : Option k, Module.finrank (RatFunc k) F :=
        Finset.sum_le_sum fun o _ ↦ hfiber_le o
    _ = Fintype.card (Option k) * Module.finrank (RatFunc k) F := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ = Module.finrank (RatFunc k) F * (Nat.card k + 1) := by
        rw [Fintype.card_option, Nat.card_eq_fintype_card, mul_comm]

/-- **Sharpness counterexample 1 (dropping `IsHasseWeilMaximal k F ∨ IsHasseWeilMinimal k F`)**:
over `k = GaloisField 3 2` (`p = 3`, `n = 1`, `|k| = 3 ^ (2 * 1) = 9`), the Artin–Schreier function
field `F = ArtinSchreierMonomial.FunctionField k 3 5` (`y ^ 3 - y = x ^ 5`, `g = 4`) satisfies
every structural hypothesis of the Garcia–Tafazolian criterion (`IsFunctionField k F`,
`IsIntegrallyClosedIn k F`, `constantCompositum F k F = ⊤`), fails Hasse–Weil maximality and
minimality, and has `1 ≤ cartierRank k F 3 1` and `regularCartierIterate (k := k) (F := F) 3 1 ≠ 0`
under standard Lean axioms. -/
theorem artinSchreier_three_five_not_hasseWeil_and_regularCartierIterate_ne_zero :
    let inst3 : Fact (Nat.Prime 3) := ⟨by decide⟩
    let inst35 : Fact (¬ 3 ∣ 5) := ⟨by decide⟩
    let k := GaloisField 3 2
    let F := ArtinSchreierMonomial.FunctionField k 3 5
    Nat.card k = 3 ^ (2 * 1) ∧
      IsFunctionField k F ∧
      IsIntegrallyClosedIn k F ∧
      constantCompositum F k F = ⊤ ∧
      ¬ (IsHasseWeilMaximal k F ∨ IsHasseWeilMinimal k F) ∧
      1 ≤ cartierRank k F 3 1 ∧
      regularCartierIterate (k := k) (F := F) 3 1 ≠ 0 := by
  let inst3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  let inst35 : Fact (¬ 3 ∣ 5) := ⟨by decide⟩
  set k := GaloisField 3 2
  set F := ArtinSchreierMonomial.FunctionField k 3 5
  have hk : Nat.card k = 3 ^ (2 * 1) := GaloisField.card 3 2 (by decide)
  have hF : IsFunctionField k F := ArtinSchreierMonomial.isFunctionField k 3 5
  have hex : IsIntegrallyClosedIn k F := ArtinSchreierMonomial.isIntegrallyClosedIn k 3 5
  have hg : genus k F = 4 := by
    have h2g : 2 * genus k F = (3 - 1) * (5 - 1) := ArtinSchreierMonomial.two_mul_genus k 3 5
    omega
  have hN1_le : Nat.card {P : Place k F // P.degree = 1} ≤ 30 := by
    have hle := natCard_degree_one_le_finrank_mul_ratFunc (k := k) (F := F)
    rw [ArtinSchreierMonomial.finrank_eq k 3 5, hk] at hle
    omega
  have hnot : ¬ (IsHasseWeilMaximal k F ∨ IsHasseWeilMinimal k F) := by
    rintro (hmax | hmin)
    · rw [isHasseWeilMaximal_iff_of_card_eq_pow_two_mul hk, hg] at hmax
      omega
    · rw [isHasseWeilMinimal_iff_of_card_eq_pow_two_mul hk, hg] at hmin
      omega
  have hrk : 1 ≤ cartierRank k F 3 1 :=
    ArtinSchreierMonomial.one_le_cartierRank_functionField_three_five k
  have hne : regularCartierIterate (k := k) (F := F) 3 1 ≠ 0 := fun h0 ↦ by
    have hrk0 := (cartierRank_eq_zero_iff hF 3 1).mpr h0
    omega
  exact ⟨hk, hF, hex, eq_top_iff.mpr fun x _ ↦ (constantCompositum F k F).algebraMap_mem x,
    hnot, hrk, hne⟩

/-- **Sharpness counterexample 2 (dropping `constantCompositum F kbar Fbar = ⊤`)**: over
`k = kbar = GaloisField 3 2` (`p = 3`, `n = 1`), taking `F = RatFunc k` (which is Hasse–Weil
maximal over `k`) and `Fbar = ArtinSchreierMonomial.FunctionField k 3 5` satisfies every other
hypothesis of `garciaTafazolian_regularCartierIterate_eq_zero`, has
`constantCompositum F k Fbar ≠ ⊤`, and satisfies
`regularCartierIterate (k := k) (F := Fbar) 3 1 ≠ 0` under standard Lean axioms. -/
theorem ratFunc_to_artinSchreier_three_five_constantCompositum_sharpness :
    let inst3 : Fact (Nat.Prime 3) := ⟨by decide⟩
    let inst35 : Fact (¬ 3 ∣ 5) := ⟨by decide⟩
    let k := GaloisField 3 2
    let F := RatFunc k
    let Fbar := ArtinSchreierMonomial.FunctionField k 3 5
    Nat.card k = 3 ^ (2 * 1) ∧
      IsFunctionField k F ∧
      IsIntegrallyClosedIn k F ∧
      (IsHasseWeilMaximal k F ∨ IsHasseWeilMinimal k F) ∧
      constantCompositum F k Fbar ≠ ⊤ ∧
      regularCartierIterate (k := k) (F := Fbar) 3 1 ≠ 0 := by
  let inst3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  let inst35 : Fact (¬ 3 ∣ 5) := ⟨by decide⟩
  set k := GaloisField 3 2
  set F := RatFunc k
  set Fbar := ArtinSchreierMonomial.FunctionField k 3 5
  have hk : Nat.card k = 3 ^ (2 * 1) := GaloisField.card 3 2 (by decide)
  have hcc_bot : constantCompositum F k Fbar = ⊥ :=
    le_bot_iff.mp <| (constantCompositum_le_iff F k Fbar).mpr fun c ↦ by
      rw [IsScalarTower.algebraMap_apply k F Fbar]
      exact (⊥ : IntermediateField F Fbar).algebraMap_mem (algebraMap k F c)
  have hcc_ne : constantCompositum F k Fbar ≠ ⊤ := fun htop ↦ by
    have hbot_top : (⊥ : IntermediateField F Fbar) = ⊤ := hcc_bot.symm.trans htop
    have hsurj : Function.Surjective (Algebra.ofId F Fbar).toLinearMap := fun y ↦ by
      have hy : y ∈ (⊥ : IntermediateField F Fbar) := by
        rw [hbot_top]
        exact IntermediateField.mem_top
      exact IntermediateField.mem_bot.mp hy
    let linEq : F ≃ₗ[F] Fbar :=
      LinearEquiv.ofBijective (Algebra.ofId F Fbar).toLinearMap
        ⟨(algebraMap F Fbar).injective, hsurj⟩
    have hfin1 : Module.finrank F Fbar = 1 := by
      rw [← linEq.finrank_eq, Module.finrank_self]
    have hfin3 : Module.finrank F Fbar = 3 := ArtinSchreierMonomial.finrank_eq k 3 5
    omega
  have hne : regularCartierIterate (k := k) (F := Fbar) 3 1 ≠ 0 := fun h0 ↦ by
    have hrk := ArtinSchreierMonomial.one_le_cartierRank_functionField_three_five k
    have hrk0 := (cartierRank_eq_zero_iff (ArtinSchreierMonomial.isFunctionField k 3 5) 3 1).mpr h0
    omega
  exact ⟨hk, IsFunctionField.ratFunc k, isIntegrallyClosedIn_ratFunc,
    Or.inl (isHasseWeilMaximal_ratFunc k), hcc_ne, hne⟩

end StandardLeanAxiomsBaseAndSharpness

end PaperLib.FunctionField
