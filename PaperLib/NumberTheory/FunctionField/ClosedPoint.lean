/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.FieldTheory.FunctionField.Gonality
public import PaperLib.NumberTheory.AlgebraicIntegers.ChebyshevTrace
public import PaperLib.NumberTheory.AlgebraicIntegers.JoukowskyWeil
public import PaperLib.NumberTheory.FunctionField.HasseWeilSerre
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Closed-Point Counts, Effective Divisors, Gonality Bounds, and Real Weil Descent

This module develops closed-point enumeration, Möbius inversion, effective-divisor decompositions,
Riemann--Roch gonality criteria over finite constant fields, Weil nonemptiness bounds, and the real
Weil polynomial bridge for algebraic function fields $F / k$ of one variable.

## Main declarations

* `TauCeti.closedPointCount`, `TauCeti.closedPointCount_def`, `TauCeti.closedPointCount_zero`,
  `TauCeti.finite_setOf_place_degree_eq`, `TauCeti.closedPointCount_eq_zero_iff`,
  `TauCeti.one_le_closedPointCount_iff`.
* `TauCeti.placeDegreeDivSum_eq_sum_divisors`, `TauCeti.mul_closedPointCount_eq_sum_moebius`,
  `TauCeti.placeDegreeDivSum_one`, `TauCeti.placeDegreeDivSum_two`,
  `TauCeti.placeDegreeDivSum_three`, `TauCeti.placeDegreeDivSum_four`,
  `TauCeti.nonneg_sum_moebius_mul_placeDegreeDivSum`.
* `TauCeti.exists_effective_divisor_degree_eq_iff`,
  `TauCeti.exists_effective_divisor_degree_eq_of_dvd`,
  `TauCeti.exists_effective_divisor_degree_eq_one_iff`,
  `TauCeti.exists_effective_divisor_degree_eq_two_iff`,
  `TauCeti.exists_effective_divisor_degree_eq_three_iff`,
  `TauCeti.exists_effective_divisor_degree_eq_four_iff`.
* `TauCeti.gonality_le_two_mul_genus_sub_two_sub_degree`,
  `TauCeti.gonality_le_genus_of_exists_effective_divisor_sub_two`,
  `TauCeti.not_exists_effective_divisor_sub_two_of_genus_add_one_le_gonality`,
  `TauCeti.closedPointCount_one_eq_zero_of_genus_add_one_le_gonality`,
  `TauCeti.closedPointCount_eq_zero_of_dvd_genus_sub_two_of_genus_add_one_le_gonality`,
  `TauCeti.gonality_le_genus_add_one_of_finite`,
  `TauCeti.exists_place_degree_eq_one_of_four_mul_sq_le_card`,
  `TauCeti.exists_place_degree_dvd_of_four_mul_sq_le_pow`.
* `TauCeti.weilRealPoly`, `TauCeti.weilRealPoly_def`,
  `TauCeti.isWeilPolynomial_reverse_zetaPolynomial`,
  `TauCeti.isRealWeilPolynomial_weilRealPoly`,
  `TauCeti.realWeilPointCount_weilRealPoly`.
* Concrete witnesses on `RatFunc (ZMod 2)`:
  `TauCeti.closedPointCount_ratFunc_zmod_two_one`,
  `TauCeti.closedPointCount_ratFunc_zmod_two_two`,
  `TauCeti.closedPointCount_ratFunc_zmod_two_three`,
  `TauCeti.placeDegreeDivSum_ratFunc_zmod_two_one`,
  `TauCeti.placeDegreeDivSum_ratFunc_zmod_two_two`,
  `TauCeti.placeDegreeDivSum_ratFunc_zmod_two_three`,
  `TauCeti.weilRealPoly_ratFunc_zmod_two`.
-/

@[expose] public section

open Polynomial
open scoped BigOperators ArithmeticFunction.Moebius

namespace TauCeti

open _root_.TauCeti.AlgebraicGeometry

/-! ### 1. Closed-point counts of fixed degree -/

section ClosedPointCount

/-- The number $a_d(F / k) = |\{P \in \mathbb{P}_F \mid \deg(P) = d\}|$ of places of degree $d$
of the extension $F / k$. -/
noncomputable def closedPointCount (k F : Type*) [Field k] [Field F] [Algebra k F] (d : ℕ) : ℕ :=
  Nat.card {P : Place k F // P.degree = d}

/-- Definitional unfolding of `closedPointCount`. -/
lemma closedPointCount_def (k F : Type*) [Field k] [Field F] [Algebra k F] (d : ℕ) :
    closedPointCount k F d = Nat.card {P : Place k F // P.degree = d} := rfl

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- Every place of a function field has positive degree, so there are no places of degree `0`. -/
@[simp] theorem closedPointCount_zero (hF : IsFunctionField k F) :
    closedPointCount k F 0 = 0 := by
  rw [closedPointCount_def]
  have _ : IsEmpty {P : Place k F // P.degree = 0} :=
    ⟨fun ⟨P, hP⟩ ↦ by have := P.one_le_degree_of_isFunctionField hF; omega⟩
  exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

/-- Over a finite constant field, the set of places of a fixed degree `d` is finite. -/
theorem finite_setOf_place_degree_eq (hF : IsFunctionField k F) [Finite k] (d : ℕ) :
    {P : Place k F | P.degree = d}.Finite :=
  (Place.finite_setOf_degree_le hF d).subset fun _ hP ↦ le_of_eq hP

/-- Over a finite constant field, `closedPointCount k F d = 0` iff no place has degree `d`. -/
theorem closedPointCount_eq_zero_iff (hF : IsFunctionField k F) [Finite k] (d : ℕ) :
    closedPointCount k F d = 0 ↔ ∀ P : Place k F, P.degree ≠ d := by
  rw [closedPointCount_def]
  have hfin : Finite {P : Place k F // P.degree = d} :=
    (finite_setOf_place_degree_eq hF d).to_subtype
  rw [Nat.card_eq_zero, or_iff_left (not_infinite_iff_finite.mpr hfin), isEmpty_subtype]

/-- Over a finite constant field, `1 ≤ closedPointCount k F d` iff some place has degree `d`. -/
theorem one_le_closedPointCount_iff (hF : IsFunctionField k F) [Finite k] (d : ℕ) :
    1 ≤ closedPointCount k F d ↔ ∃ P : Place k F, P.degree = d := by
  rw [Nat.one_le_iff_ne_zero, ne_eq, closedPointCount_eq_zero_iff hF d]
  push Not
  rfl

end ClosedPointCount

/-! ### 2. Divisor-sum identity and Möbius inversion -/

section MoebiusInversion

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- **Degree-divisor decomposition**: for every $r \ge 1$ over a finite constant field,
$N_r(F / k) = \sum_{d \mid r} d \, a_d(F / k)$. -/
theorem placeDegreeDivSum_eq_sum_divisors (hF : IsFunctionField k F) [Finite k]
    {r : ℕ} (hr : 1 ≤ r) :
    placeDegreeDivSum k F r = ∑ d ∈ r.divisors, d * closedPointCount k F d := by
  classical
  have hfinS : {P : Place k F | P.degree ∣ r}.Finite :=
    (Place.finite_setOf_degree_le hF r).subset fun P hP ↦ Nat.le_of_dvd hr hP
  have hsupp : (Function.support fun P : Place k F ↦ if P.degree ∣ r then P.degree else 0) ⊆
      hfinS.toFinset := fun P hP ↦ by
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hP
    exact hfinS.mem_toFinset.mpr hP.1
  rw [placeDegreeDivSum_def, finsum_eq_sum_of_support_subset _ hsupp]
  have hsum_deg : ∑ P ∈ hfinS.toFinset, (if P.degree ∣ r then P.degree else 0) =
      ∑ P ∈ hfinS.toFinset, P.degree :=
    Finset.sum_congr rfl fun P hP ↦ ite_eq_left (hfinS.mem_toFinset.mp hP)
  rw [hsum_deg]
  have hmaps : ∀ P ∈ hfinS.toFinset, P.degree ∈ r.divisors := fun P hP ↦
    Nat.mem_divisors.mpr ⟨hfinS.mem_toFinset.mp hP, by omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_dvd : d ∣ r := Nat.dvd_of_mem_divisors hd
  have hfib_sum : ∑ P ∈ hfinS.toFinset.filter (fun P ↦ P.degree = d), P.degree =
      (hfinS.toFinset.filter (fun P ↦ P.degree = d)).card * d := by
    rw [Finset.sum_congr rfl fun P hP ↦ (Finset.mem_filter.mp hP).2, Finset.sum_const, smul_eq_mul]
  rw [hfib_sum, mul_comm]
  congr 1
  have hfin_d := finite_setOf_place_degree_eq hF d
  have hset_eq : hfinS.toFinset.filter (fun P ↦ P.degree = d) = hfin_d.toFinset := by
    ext P
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨And.right, fun h ↦ ⟨h ▸ hd_dvd, h⟩⟩
  rw [hset_eq, closedPointCount_def, ← Set.ncard_eq_toFinset_card _ hfin_d, ← Nat.card_coe_set_eq]
  exact (Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ Iff.rfl)).symm

/-- **Möbius inversion for closed-point counts**: for every $d \ge 1$ over a finite constant field,
$d \, a_d(F / k) = \sum_{r \mid d} \mu(d / r) N_r(F / k)$. -/
theorem mul_closedPointCount_eq_sum_moebius (hF : IsFunctionField k F) [Finite k]
    {d : ℕ} (hd : 1 ≤ d) :
    (d : ℤ) * (closedPointCount k F d : ℤ) =
      ∑ r ∈ d.divisors, μ (d / r) * (placeDegreeDivSum k F r : ℤ) := by
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq (R := ℤ)
    (f := fun m ↦ (m : ℤ) * (closedPointCount k F m : ℤ))
    (g := fun m ↦ (placeDegreeDivSum k F m : ℤ))).mp (fun n hn ↦ by
      rw [placeDegreeDivSum_eq_sum_divisors hF hn, Nat.cast_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by push_cast; rfl) d hd
  rw [← hinv, Nat.sum_divisorsAntidiagonal' (f := fun x y ↦ μ x • (placeDegreeDivSum k F y : ℤ))]
  exact Finset.sum_congr rfl fun _ _ ↦ zsmul_eq_mul _ _

/-- Degree-$1$ divisor sum equals the count of rational places: $N_1(F / k) = a_1(F / k)$. -/
theorem placeDegreeDivSum_one (hF : IsFunctionField k F) [Finite k] :
    placeDegreeDivSum k F 1 = closedPointCount k F 1 := by
  rw [placeDegreeDivSum_eq_sum_divisors hF le_rfl]
  simp

/-- Degree-$2$ divisor sum: $N_2(F / k) = a_1(F / k) + 2 a_2(F / k)$. -/
theorem placeDegreeDivSum_two (hF : IsFunctionField k F) [Finite k] :
    placeDegreeDivSum k F 2 = closedPointCount k F 1 + 2 * closedPointCount k F 2 := by
  rw [placeDegreeDivSum_eq_sum_divisors hF (by decide : 1 ≤ 2)]
  have hdiv : (2 : ℕ).divisors = {1, 2} := by decide
  rw [hdiv, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), one_mul]

/-- Degree-$3$ divisor sum: $N_3(F / k) = a_1(F / k) + 3 a_3(F / k)$. -/
theorem placeDegreeDivSum_three (hF : IsFunctionField k F) [Finite k] :
    placeDegreeDivSum k F 3 = closedPointCount k F 1 + 3 * closedPointCount k F 3 := by
  rw [placeDegreeDivSum_eq_sum_divisors hF (by decide : 1 ≤ 3)]
  have hdiv : (3 : ℕ).divisors = {1, 3} := by decide
  rw [hdiv, Finset.sum_pair (by decide : (1 : ℕ) ≠ 3), one_mul]

/-- Degree-$4$ divisor sum: $N_4(F / k) = a_1(F / k) + 2 a_2(F / k) + 4 a_4(F / k)$. -/
theorem placeDegreeDivSum_four (hF : IsFunctionField k F) [Finite k] :
    placeDegreeDivSum k F 4 =
      closedPointCount k F 1 + 2 * closedPointCount k F 2 + 4 * closedPointCount k F 4 := by
  rw [placeDegreeDivSum_eq_sum_divisors hF (by decide : 1 ≤ 4)]
  have hdiv : (4 : ℕ).divisors = {1, 2, 4} := by decide
  rw [hdiv, Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 4} : Finset ℕ)),
    Finset.sum_pair (by decide : (2 : ℕ) ≠ 4), one_mul, add_assoc]

/-- Nonnegativity of the Möbius-inverted point-count sum for every $d \ge 1$. -/
theorem nonneg_sum_moebius_mul_placeDegreeDivSum (hF : IsFunctionField k F) [Finite k]
    {d : ℕ} (hd : 1 ≤ d) :
    0 ≤ ∑ r ∈ d.divisors, μ (d / r) * (placeDegreeDivSum k F r : ℤ) := by
  rw [← mul_closedPointCount_eq_sum_moebius hF hd]
  positivity

end MoebiusInversion

/-! ### 3. Effective divisor decompositions -/

section EffectiveDivisors

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- Every effective divisor of degree $m$ decomposes as a positive integer combination of distinct
places whose weighted degrees sum to $m$. -/
theorem exists_effective_divisor_degree_eq_iff (m : ℕ) :
    (∃ D : Divisor k F, 0 ≤ D ∧ D.degree = (m : ℤ)) ↔
      ∃ (s : Finset (Place k F)) (c : Place k F → ℕ),
        (∀ P ∈ s, 1 ≤ c P) ∧ ∑ P ∈ s, c P * P.degree = m := by
  classical
  constructor
  · rintro ⟨D, hD0, hDdeg⟩
    have hcoeff : ∀ P, 0 ≤ WeilDivisor.coeff D P := WeilDivisor.le_iff.mp hD0
    refine ⟨D.support, fun P ↦ (WeilDivisor.coeff D P).toNat, fun P hP ↦ ?_, ?_⟩
    · have hne : WeilDivisor.coeff D P ≠ 0 := WeilDivisor.mem_support_iff.mp hP
      have hge := hcoeff P
      have hpos : (1 : ℤ) ≤ WeilDivisor.coeff D P := by omega
      have hcast : ((1 : ℕ) : ℤ) ≤ ((WeilDivisor.coeff D P).toNat : ℤ) := by
        rw [Int.toNat_of_nonneg hge]; exact hpos
      exact_mod_cast hcast
    · have hsum := hDdeg
      rw [Divisor.degree_eq_sum_support] at hsum
      have hcast : ((∑ P ∈ D.support, (WeilDivisor.coeff D P).toNat * P.degree : ℕ) : ℤ) =
          (m : ℤ) := by
        rw [Nat.cast_sum, ← hsum]
        refine Finset.sum_congr rfl fun P _ ↦ ?_
        rw [Nat.cast_mul, Int.toNat_of_nonneg (hcoeff P)]
        rfl
      exact_mod_cast hcast
  · rintro ⟨s, c, -, hsum⟩
    refine ⟨∑ P ∈ s, (c P : ℤ) • WeilDivisor.ofPoint P, ?_, ?_⟩
    · exact Finset.sum_nonneg fun P _ ↦
        zsmul_nonneg (WeilDivisor.ofPoint_nonneg P) (Nat.cast_nonneg (c P))
    · rw [map_sum]
      have hdeg : ∑ P ∈ s, Divisor.degree ((c P : ℤ) • WeilDivisor.ofPoint P) =
          ((∑ P ∈ s, c P * P.degree : ℕ) : ℤ) := by
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun P _ ↦ ?_
        rw [Divisor.degree_zsmul, Divisor.degree_ofPoint, Nat.cast_mul]
      rw [hdeg, hsum]

/-- If $d \mid m$ and $F / k$ admits a place of degree $d$, then $F / k$ admits an effective divisor
of degree $m$. -/
theorem exists_effective_divisor_degree_eq_of_dvd {d m : ℕ} (hd : d ∣ m)
    (hP : ∃ P : Place k F, P.degree = d) :
    ∃ D : Divisor k F, 0 ≤ D ∧ D.degree = (m : ℤ) := by
  obtain ⟨q, rfl⟩ := hd
  obtain ⟨P, hPdeg⟩ := hP
  refine ⟨(q : ℤ) • WeilDivisor.ofPoint P,
    zsmul_nonneg (WeilDivisor.ofPoint_nonneg P) (Nat.cast_nonneg q), ?_⟩
  rw [Divisor.degree_zsmul, Divisor.degree_ofPoint, hPdeg, Nat.cast_mul, mul_comm]

/-- Existence of an effective divisor of degree `1` is equivalent to existence of a rational
place. -/
theorem exists_effective_divisor_degree_eq_one_iff (hF : IsFunctionField k F) :
    (∃ D : Divisor k F, 0 ≤ D ∧ D.degree = 1) ↔ ∃ P : Place k F, P.degree = 1 := by
  constructor
  · rintro ⟨D, hD0, hDdeg⟩
    obtain ⟨P, hP, -⟩ := Divisor.exists_eq_ofPoint_of_degree_eq_one hF hD0 hDdeg
    exact ⟨P, hP⟩
  · exact exists_effective_divisor_degree_eq_of_dvd (dvd_refl 1)

private lemma exists_place_degree_le_of_effective_divisor
    {s : Finset (Place k F)} {c : Place k F → ℕ} {m : ℕ}
    (hc : ∀ P ∈ s, 1 ≤ c P) (hsum : ∑ P ∈ s, c P * P.degree = m)
    {P : Place k F} (hP : P ∈ s) :
    P.degree ≤ m := by
  have h1 : P.degree ≤ c P * P.degree := Nat.le_mul_of_pos_left P.degree (hc P hP)
  have h2 : c P * P.degree ≤ ∑ Q ∈ s, c Q * Q.degree :=
    Finset.single_le_sum (f := fun Q ↦ c Q * Q.degree) (fun _ _ ↦ Nat.zero_le _) hP
  omega

/-- Existence of an effective divisor of degree `2` is equivalent to having a place of degree `1`
or a place of degree `2`. -/
theorem exists_effective_divisor_degree_eq_two_iff (hF : IsFunctionField k F) :
    (∃ D : Divisor k F, 0 ≤ D ∧ D.degree = 2) ↔
      (∃ P : Place k F, P.degree = 1) ∨ (∃ P : Place k F, P.degree = 2) := by
  constructor
  · intro h
    obtain ⟨s, c, hc, hsum⟩ := (exists_effective_divisor_degree_eq_iff (k := k) (F := F) 2).mp h
    have hsne : s.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at hsum
      omega
    obtain ⟨P, hPs⟩ := hsne
    have hle := exists_place_degree_le_of_effective_divisor hc hsum hPs
    have hge := P.one_le_degree_of_isFunctionField hF
    interval_cases hd : P.degree
    · exact Or.inl ⟨P, hd⟩
    · exact Or.inr ⟨P, hd⟩
  · rintro (h1 | h2)
    · exact exists_effective_divisor_degree_eq_of_dvd (one_dvd 2) h1
    · exact exists_effective_divisor_degree_eq_of_dvd (dvd_refl 2) h2

/-- Existence of an effective divisor of degree `3` is equivalent to having a place of degree `1`,
a place of degree `3`, or both a place of degree `1` and a place of degree `2` (which simplifies
to having a place of degree `1` or a place of degree `3`). -/
theorem exists_effective_divisor_degree_eq_three_iff (hF : IsFunctionField k F) :
    (∃ D : Divisor k F, 0 ≤ D ∧ D.degree = 3) ↔
      (∃ P : Place k F, P.degree = 1) ∨ (∃ P : Place k F, P.degree = 3) := by
  constructor
  · intro h
    obtain ⟨s, c, hc, hsum⟩ := (exists_effective_divisor_degree_eq_iff (k := k) (F := F) 3).mp h
    by_cases h1 : ∃ P ∈ s, P.degree = 1
    · obtain ⟨P, _, hP⟩ := h1; exact Or.inl ⟨P, hP⟩
    · by_cases h3 : ∃ P ∈ s, P.degree = 3
      · obtain ⟨P, _, hP⟩ := h3; exact Or.inr ⟨P, hP⟩
      · exfalso
        have hall2 : ∀ P ∈ s, P.degree = 2 := fun P hP ↦ by
          have hle := exists_place_degree_le_of_effective_divisor hc hsum hP
          have hge := P.one_le_degree_of_isFunctionField hF
          have hne1 : P.degree ≠ 1 := fun hd ↦ h1 ⟨P, hP, hd⟩
          have hne3 : P.degree ≠ 3 := fun hd ↦ h3 ⟨P, hP, hd⟩
          omega
        have heven : 2 ∣ ∑ P ∈ s, c P * P.degree :=
          Finset.dvd_sum fun P hP ↦ by rw [hall2 P hP]; exact dvd_mul_left 2 (c P)
        rw [hsum] at heven
        omega
  · rintro (h1 | h3)
    · exact exists_effective_divisor_degree_eq_of_dvd (one_dvd 3) h1
    · exact exists_effective_divisor_degree_eq_of_dvd (dvd_refl 3) h3

/-- Existence of an effective divisor of degree `4` is equivalent to having a place of degree `1`,
a place of degree `2`, or a place of degree `4`. -/
theorem exists_effective_divisor_degree_eq_four_iff (hF : IsFunctionField k F) :
    (∃ D : Divisor k F, 0 ≤ D ∧ D.degree = 4) ↔
      (∃ P : Place k F, P.degree = 1) ∨ (∃ P : Place k F, P.degree = 2) ∨
        (∃ P : Place k F, P.degree = 4) := by
  constructor
  · intro h
    obtain ⟨s, c, hc, hsum⟩ := (exists_effective_divisor_degree_eq_iff (k := k) (F := F) 4).mp h
    by_cases h1 : ∃ P ∈ s, P.degree = 1
    · obtain ⟨P, _, hP⟩ := h1; exact Or.inl ⟨P, hP⟩
    · by_cases h2 : ∃ P ∈ s, P.degree = 2
      · obtain ⟨P, _, hP⟩ := h2; exact Or.inr (Or.inl ⟨P, hP⟩)
      · by_cases h4 : ∃ P ∈ s, P.degree = 4
        · obtain ⟨P, _, hP⟩ := h4; exact Or.inr (Or.inr ⟨P, hP⟩)
        · exfalso
          have hall3 : ∀ P ∈ s, P.degree = 3 := fun P hP ↦ by
            have hle := exists_place_degree_le_of_effective_divisor hc hsum hP
            have hge := P.one_le_degree_of_isFunctionField hF
            have hne1 : P.degree ≠ 1 := fun hd ↦ h1 ⟨P, hP, hd⟩
            have hne2 : P.degree ≠ 2 := fun hd ↦ h2 ⟨P, hP, hd⟩
            have hne4 : P.degree ≠ 4 := fun hd ↦ h4 ⟨P, hP, hd⟩
            omega
          have hdvd3 : 3 ∣ ∑ P ∈ s, c P * P.degree :=
            Finset.dvd_sum fun P hP ↦ by rw [hall3 P hP]; exact dvd_mul_left 3 (c P)
          rw [hsum] at hdvd3
          omega
  · rintro (h1 | h2 | h4)
    · exact exists_effective_divisor_degree_eq_of_dvd (one_dvd 4) h1
    · exact exists_effective_divisor_degree_eq_of_dvd (by decide : 2 ∣ 4) h2
    · exact exists_effective_divisor_degree_eq_of_dvd (dvd_refl 4) h4

end EffectiveDivisors

/-! ### 4. Riemann--Roch gonality bounds and Weil nonemptiness -/

section GonalityAndWeil

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- **Canonical-complement gonality bound**: for an exact constant field and genus $g \ge 2$, any
effective divisor $D \ge 0$ of degree $d \le g - 2$ satisfies $\ell(W - D) \ge 2$ and hence
$\gamma(F / k) \le 2 g - 2 - d$. -/
theorem gonality_le_two_mul_genus_sub_two_sub_degree (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : 2 ≤ genus k F) {D : Divisor k F}
    (hD0 : 0 ≤ D) (hDdeg : D.degree ≤ (genus k F : ℤ) - 2) :
    gonality k F ≤ 2 * genus k F - 2 - D.degree.toNat := by
  obtain ⟨W, hW⟩ := exists_isRiemannRochDivisor hF hex
  have hRR := Divisor.isRiemannRochDivisor_iff.mp hW D
  have hD_dim : 1 ≤ D.dim := by
    have h0 : (0 : Divisor k F) ≤ D := hD0
    have h1 : Divisor.dim (0 : Divisor k F) ≤ D.dim := by
      have hsub : riemannRochSpace (0 : Divisor k F) ≤ riemannRochSpace D :=
        riemannRochSpace_mono h0
      have _ : FiniteDimensional k ↥(riemannRochSpace D) := finiteDimensional_riemannRochSpace hF D
      simpa [Divisor.dim_def] using Submodule.finrank_mono hsub
    rw [Divisor.dim_zero_of_isIntegrallyClosedIn hF hex] at h1
    exact h1
  have hW_deg : (W - D).degree = 2 * (genus k F : ℤ) - 2 - D.degree := by
    rw [Divisor.degree_sub, hW.degree_eq hF hex]
  have hD_nonneg : 0 ≤ D.degree := Divisor.degree_nonneg hD0
  have hWD_dim : 2 ≤ (W - D).dim := by omega
  have hbound : 1 ≤ 2 * genus k F - 2 - D.degree.toNat := by omega
  exact (gonality_le_iff_exists_divisor hF hex hbound).mpr ⟨W - D, by omega, hWD_dim⟩

/-- **Effective-divisor criterion for $\gamma \le g$**: if $g \ge 2$ and $F / k$ admits an
effective divisor of degree $g - 2$, then $\gamma(F / k) \le g$. -/
theorem gonality_le_genus_of_exists_effective_divisor_sub_two (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : 2 ≤ genus k F)
    (hD : ∃ D : Divisor k F, 0 ≤ D ∧ D.degree = (genus k F : ℤ) - 2) :
    gonality k F ≤ genus k F := by
  obtain ⟨D, hD0, hDdeg⟩ := hD
  have hle := gonality_le_two_mul_genus_sub_two_sub_degree hF hex hg hD0 hDdeg.le
  have htoNat : D.degree.toNat = genus k F - 2 := by omega
  rw [htoNat] at hle
  omega

/-- **Contrapositive obstruction for maximal gonality $\gamma \ge g + 1$**: when $g \ge 2$ and
$\gamma(F / k) \ge g + 1$, no effective divisor of degree $g - 2$ exists. -/
theorem not_exists_effective_divisor_sub_two_of_genus_add_one_le_gonality
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (hg : 2 ≤ genus k F)
    (hgon : genus k F + 1 ≤ gonality k F) :
    ¬ ∃ D : Divisor k F, 0 ≤ D ∧ D.degree = (genus k F : ℤ) - 2 :=
  fun hD ↦ by
    have := gonality_le_genus_of_exists_effective_divisor_sub_two hF hex hg hD
    omega

/-- When $g \ge 3$ and $\gamma(F / k) \ge g + 1$ over a finite exact constant field, $F / k$ has no
places of degree $d$ for any $d \mid (g - 2)$. -/
theorem closedPointCount_eq_zero_of_dvd_genus_sub_two_of_genus_add_one_le_gonality
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) [Finite k]
    (hg : 3 ≤ genus k F) (hgon : genus k F + 1 ≤ gonality k F)
    {d : ℕ} (hd : d ∣ genus k F - 2) :
    closedPointCount k F d = 0 := by
  rw [closedPointCount_eq_zero_iff hF d]
  intro P hP
  refine not_exists_effective_divisor_sub_two_of_genus_add_one_le_gonality hF hex (by omega) hgon ?_
  obtain ⟨D, hD0, hDdeg⟩ := exists_effective_divisor_degree_eq_of_dvd hd ⟨P, hP⟩
  exact ⟨D, hD0, by omega⟩

/-- When $g \ge 3$ and $\gamma(F / k) \ge g + 1$ over a finite exact constant field, $F / k$ has no
rational places ($a_1(F / k) = 0$). -/
theorem closedPointCount_one_eq_zero_of_genus_add_one_le_gonality
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) [Finite k]
    (hg : 3 ≤ genus k F) (hgon : genus k F + 1 ≤ gonality k F) :
    closedPointCount k F 1 = 0 :=
  closedPointCount_eq_zero_of_dvd_genus_sub_two_of_genus_add_one_le_gonality
    hF hex hg hgon (one_dvd _)

/-- **Finite-field gonality upper bound**: every algebraic function field $F / k$ over a finite
exact constant field $k$ satisfies $\gamma(F / k) \le g(F / k) + 1$ (via F. K. Schmidt's theorem
and Riemann--Roch). -/
theorem gonality_le_genus_add_one_of_finite (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) [Finite k] :
    gonality k F ≤ genus k F + 1 := by
  obtain ⟨_, hD⟩ := exists_divisor_degree_eq_one hF hex
  exact gonality_le_genus_add_one hF hex hD

/-- **Weil rational-place nonemptiness**: over a finite exact constant field of order $q$, if
$4 g^2 \le q$, then $F / k$ admits a rational place of degree $1$. -/
theorem exists_place_degree_eq_one_of_four_mul_sq_le_card (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) [Finite k]
    (hbound : 4 * genus k F ^ 2 ≤ Nat.card k) :
    ∃ P : Place k F, P.degree = 1 := by
  have hlow := card_add_one_le_natCard_rationalPlaces_add_genus_mul_natSqrt_four_mul hF hex
  have hsq : (genus k F * Nat.sqrt (4 * Nat.card k)) ^ 2 ≤ Nat.card k ^ 2 := by
    calc (genus k F * Nat.sqrt (4 * Nat.card k)) ^ 2
        = genus k F ^ 2 * Nat.sqrt (4 * Nat.card k) ^ 2 := by ring
      _ ≤ genus k F ^ 2 * (4 * Nat.card k) :=
          Nat.mul_le_mul_left _ (natSqrt_four_mul_sq_le (Nat.card k))
      _ = 4 * genus k F ^ 2 * Nat.card k := by ring
      _ ≤ Nat.card k * Nat.card k := Nat.mul_le_mul_right _ hbound
      _ = Nat.card k ^ 2 := by ring
  have hle : genus k F * Nat.sqrt (4 * Nat.card k) ≤ Nat.card k := by nlinarith
  have hpos : 1 ≤ closedPointCount k F 1 := by
    rw [closedPointCount_def]; omega
  exact (one_le_closedPointCount_iff hF 1).mp hpos

/-- **Weil divisor-place nonemptiness**: over a finite exact constant field of order $q$, if
$r \ge 1$ and $4 g^2 \le q^r$, then $N_r(F / k) \ge 1$ and hence $F / k$ admits a place whose
degree divides $r$. -/
theorem exists_place_degree_dvd_of_four_mul_sq_le_pow (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) [Finite k] {r : ℕ} (hr : 1 ≤ r)
    (hbound : 4 * genus k F ^ 2 ≤ Nat.card k ^ r) :
    ∃ P : Place k F, P.degree ∣ r := by
  obtain ⟨F', k', hfd, hnorm, hsplit, hcomp, hcard', -, hex', hF', hg'⟩ :=
    exists_constantExtension_of_pos hF hex hr
  have _ : FiniteDimensional k k' := hfd
  have _ : Normal k k' := hnorm
  have _ : Finite k' := Module.finite_of_finite k
  have hNr_eq : rationalPlaceCount k' F' = placeDegreeDivSum k F r :=
    rationalPlaceCount_constantExtension hF hex hr hsplit hcomp
  have hbound' : 4 * genus k' F' ^ 2 ≤ Nat.card k' := by rw [hg', hcard']; exact hbound
  obtain ⟨P', hP'⟩ := exists_place_degree_eq_one_of_four_mul_sq_le_card hF' hex' hbound'
  have hNr_pos : 1 ≤ placeDegreeDivSum k F r := by
    rw [← hNr_eq, rationalPlaceCount_def]
    have hfin := finite_setOf_degree_eq_one hF'
    have _ : Finite ↥{Q : Place k' F' | Q.degree = 1} := hfin.to_subtype
    exact Nat.one_le_iff_ne_zero.mpr
      (Nat.card_pos_iff.mpr ⟨⟨P', hP'⟩, inferInstance⟩).ne'
  rw [placeDegreeDivSum_eq_sum_divisors hF hr] at hNr_pos
  have hex_d : ∃ d ∈ r.divisors, 0 < d * closedPointCount k F d := by
    by_contra hall
    push Not at hall
    have h0 : ∑ d ∈ r.divisors, d * closedPointCount k F d = 0 :=
      Finset.sum_eq_zero fun d hd ↦ Nat.eq_zero_of_le_zero (hall d hd)
    omega
  obtain ⟨d, hd, hpos⟩ := hex_d
  have hcpos : 1 ≤ closedPointCount k F d := by
    by_contra hc0
    have : closedPointCount k F d = 0 := by omega
    rw [this, mul_zero] at hpos
    omega
  obtain ⟨P, hPdeg⟩ := (one_le_closedPointCount_iff hF d).mp hcpos
  exact ⟨P, hPdeg.symm ▸ Nat.dvd_of_mem_divisors hd⟩

end GonalityAndWeil

/-! ### 5. Real Weil polynomial of a function field -/

section RealWeilBridge

/-- The real $q$-Weil polynomial $h_{F/k} \in \mathbb{Z}[X]$ of a function field $F / k$ over a
finite constant field $k$, obtained by applying `Polynomial.realWeilDescentPoly` to the reversed
$L$-polynomial `(zetaPolynomial k F).reverse`. -/
noncomputable def weilRealPoly (k F : Type*) [Field k] [Field F] [Algebra k F] : ℤ[X] :=
  Polynomial.realWeilDescentPoly (Nat.card k) (genus k F) (zetaPolynomial k F).reverse

/-- Definitional unfolding of `weilRealPoly`. -/
lemma weilRealPoly_def (k F : Type*) [Field k] [Field F] [Algebra k F] :
    weilRealPoly k F =
      Polynomial.realWeilDescentPoly (Nat.card k) (genus k F) (zetaPolynomial k F).reverse := rfl

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- The reversed $L$-polynomial `(zetaPolynomial k F).reverse` is a $q$-Weil polynomial of
genus `genus k F`. -/
theorem isWeilPolynomial_reverse_zetaPolynomial (hF : IsFunctionField k F) [Finite k]
    (hex : IsIntegrallyClosedIn k F) :
    (zetaPolynomial k F).reverse.IsWeilPolynomial (Nat.card k) (genus k F) := by
  have hD₁ := exists_divisor_degree_eq_one hF hex
  have hLdeg : (zetaPolynomial k F).natDegree = 2 * genus k F :=
    natDegree_zetaPolynomial hF hD₁
  have hrev_eq : (zetaPolynomial k F).reverse =
      (zetaPolynomial k F).reflect (2 * genus k F) := by
    rw [Polynomial.reverse, hLdeg]
  rw [hrev_eq, Polynomial.isWeilPolynomial_reflect_two_mul_iff (Nat.card k) (genus k F) hLdeg.le]
  refine ⟨Finite.card_pos, coeff_zero_zetaPolynomial hF, fun i hi ↦ ?_, fun w hw ↦ ?_⟩
  · rw [mul_comm]
    exact pow_mul_coeff_zetaPolynomial_sub hF hD₁ hi
  · have hnorm := norm_eq_inv_sqrt_of_aeval_zetaPolynomial_eq_zero hF hex hw
    rw [Complex.normSq_eq_norm_sq, hnorm, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _),
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Finite.card_pos.ne')]

/-- The real Weil polynomial `weilRealPoly k F` satisfies `Polynomial.IsRealWeilPolynomial`. -/
theorem isRealWeilPolynomial_weilRealPoly (hF : IsFunctionField k F) [Finite k]
    (hex : IsIntegrallyClosedIn k F) :
    Polynomial.IsRealWeilPolynomial (Nat.card k) (genus k F) (weilRealPoly k F) := by
  rw [weilRealPoly_def]
  exact (isWeilPolynomial_reverse_zetaPolynomial hF hex).isRealWeilPolynomial_realWeilDescentPoly

private lemma map_reverse_zetaPolynomial_eq_prod_roots
    (hF : IsFunctionField k F) [Finite k] (hex : IsIntegrallyClosedIn k F)
    {R : Multiset ℂ} (hRcard : R.card = 2 * genus k F)
    (hRprod : (zetaPolynomial k F).map (Int.castRingHom ℂ) =
      (R.map fun α ↦ 1 - C α * X).prod) :
    ((zetaPolynomial k F).reverse).map (algebraMap ℤ ℂ) =
      (R.map fun α ↦ X - C α).prod := by
  have hD₁ := exists_divisor_degree_eq_one hF hex
  have hLdeg : (zetaPolynomial k F).natDegree = 2 * genus k F :=
    natDegree_zetaPolynomial hF hD₁
  have hrev_eq : (zetaPolynomial k F).reverse =
      (zetaPolynomial k F).reflect (2 * genus k F) := by
    rw [Polynomial.reverse, hLdeg]
  have hinf : (Set.univ \ ({0} : Set ℂ)).Infinite :=
    Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ))
  refine Polynomial.eq_of_infinite_eval_eq _ _ (hinf.mono fun z hz ↦ ?_)
  rw [Set.mem_ofPred_eq]
  have hz0 : z ≠ 0 := hz.2
  rw [Polynomial.eval_map, ← Polynomial.aeval_def, hrev_eq,
    Polynomial.aeval_reflect_two_mul (genus k F) hLdeg.le hz0,
    Polynomial.aeval_def, ← Polynomial.eval_map]
  have hmap_eq : (zetaPolynomial k F).map (algebraMap ℤ ℂ) =
      (zetaPolynomial k F).map (Int.castRingHom ℂ) := rfl
  rw [hmap_eq, hRprod, Polynomial.eval_multiset_prod, Polynomial.eval_multiset_prod,
    Multiset.map_map, Multiset.map_map, ← hRcard]
  have hprod_mul : ∀ s : Multiset ℂ,
      z ^ s.card * (s.map (Polynomial.eval (1 / z) ∘ fun α ↦ 1 - C α * X)).prod =
        (s.map (Polynomial.eval z ∘ fun α ↦ X - C α)).prod := fun s ↦ by
    refine Multiset.induction_on s (by simp) fun α t ih ↦ ?_
    rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons,
      Multiset.map_cons, Multiset.prod_cons]
    have hstep : z * ((Polynomial.eval (1 / z) ∘ fun β ↦ 1 - C β * X) α) =
        (Polynomial.eval z ∘ fun β ↦ X - C β) α := by
      simp only [Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      field_simp
    calc z * z ^ t.card *
            ((Polynomial.eval (1 / z) ∘ fun β ↦ 1 - C β * X) α *
              (t.map (Polynomial.eval (1 / z) ∘ fun β ↦ 1 - C β * X)).prod)
        = (z * (Polynomial.eval (1 / z) ∘ fun β ↦ 1 - C β * X) α) *
            (z ^ t.card * (t.map (Polynomial.eval (1 / z) ∘ fun β ↦ 1 - C β * X)).prod) := by ring
      _ = _ := by rw [hstep, ih]
  exact hprod_mul R

/-- **Real Weil point-count identity**: for every $r \ge 1$, the formal point count
`Polynomial.realWeilPointCount` attached to `weilRealPoly k F` equals the exact divisor sum
`placeDegreeDivSum k F r`. -/
theorem realWeilPointCount_weilRealPoly (hF : IsFunctionField k F) [Finite k]
    (hex : IsIntegrallyClosedIn k F) {r : ℕ} (hr : 1 ≤ r) :
    Polynomial.realWeilPointCount (Nat.card k) (genus k F) (weilRealPoly k F) r =
      (placeDegreeDivSum k F r : ℤ) := by
  have hWeil := isWeilPolynomial_reverse_zetaPolynomial hF hex
  have hReal := isRealWeilPolynomial_weilRealPoly hF hex
  have hlift : Polynomial.weilLiftPoly (Nat.card k) (genus k F) (weilRealPoly k F) =
      (zetaPolynomial k F).reverse :=
    Polynomial.weilLiftPoly_realWeilDescentPoly Finite.card_pos hWeil.isQReciprocalPoly
  obtain ⟨R, hRcard, -, hRprod, htrace⟩ := exists_reciprocalRoots_and_trace_formula hF hex
  have hP_prod := map_reverse_zetaPolynomial_eq_prod_roots hF hex hRcard hRprod
  have hroots_eq : (((zetaPolynomial k F).reverse).map (algebraMap ℤ ℂ)).roots = R := by
    rw [hP_prod, Polynomial.roots_multiset_prod_X_sub_C]
  have hsp : (((zetaPolynomial k F).reverse).map (algebraMap ℤ ℂ)).Splits :=
    IsAlgClosed.splits _
  have hfrob : (Polynomial.realWeilFrobTrace (Nat.card k) (genus k F) (weilRealPoly k F) r : ℂ) =
      (R.map (· ^ r)).sum := by
    rw [Polynomial.realWeilFrobTrace_eq_newtonPowerSum_weilLiftPoly (Nat.card k)
        hReal.monic hReal.natDegree_eq r,
      hlift,
      Polynomial.cast_newtonPowerSum_eq_sum_roots_map hsp hWeil.isQReciprocalPoly.monic
        hWeil.isQReciprocalPoly.natDegree_eq r,
      hroots_eq]
  have hcast :
      (Polynomial.realWeilPointCount (Nat.card k) (genus k F) (weilRealPoly k F) r : ℂ) =
        ((placeDegreeDivSum k F r : ℤ) : ℂ) := by
    rw [Polynomial.realWeilPointCount_def]
    push_cast
    rw [hfrob, htrace r hr]
  exact_mod_cast hcast

end RealWeilBridge

/-! ### 6. Concrete witnesses on `RatFunc (ZMod 2)` -/

section RatFuncZMod2Witnesses

private lemma closedPointCount_ratFunc_one (k : Type*) [Field k] [Finite k] :
    closedPointCount k (RatFunc k) 1 = Nat.card k + 1 := by
  rw [closedPointCount_def, ← Nat.card_congr (Place.ratFuncDegreeOneEquiv k)]
  simp

private lemma closedPointCount_ratFunc_eq_card_monic_irreducible (k : Type*) [Field k]
    {d : ℕ} (hd : 2 ≤ d) :
    closedPointCount k (RatFunc k) d =
      Nat.card {q : k[X] // q.Monic ∧ Irreducible q ∧ q.natDegree = d} := by
  rw [closedPointCount_def]
  let f : {q : k[X] // q.Monic ∧ Irreducible q ∧ q.natDegree = d} →
      {P : Place k (RatFunc k) // P.degree = d} := fun q ↦
    ⟨Place.adicOfIrreducible q.property.2.1, by rw [Place.degree_adicOfIrreducible]; exact
        q.property.2.2⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro q₁ q₂ h
      have hP : Place.adicOfIrreducible q₁.property.2.1 = Place.adicOfIrreducible q₂.property.2.1 :=
        congrArg Subtype.val h
      have hassoc : Associated q₁.val q₂.val :=
        (Place.adicOfIrreducible_eq_adicOfIrreducible_iff q₁.property.2.1 q₂.property.2.1).mp hP
      exact Subtype.ext (Polynomial.eq_of_monic_of_associated q₁.property.1 q₂.property.1 hassoc)
    · intro P
      rcases hopt : (Place.ratFuncEquivMonicIrreducible k).symm P.val with _ | q
      · exfalso
        have hinf : Place.infty k = P.val := by
          have h1 := congrArg (Place.ratFuncEquivMonicIrreducible k) hopt
          simpa using h1.symm
        have hdeg := P.property
        rw [← hinf, Place.degree_infty] at hdeg
        omega
      · have hP : Place.adicOfIrreducible q.property.2 = P.val := by
          have h1 := congrArg (Place.ratFuncEquivMonicIrreducible k) hopt
          simpa using h1.symm
        have hdeg : q.val.natDegree = d := by
          rw [← Place.degree_adicOfIrreducible q.property.2, hP, P.property]
        exact ⟨⟨q.val, q.property.1, q.property.2, hdeg⟩, Subtype.ext hP⟩
  exact (Nat.card_congr (Equiv.ofBijective f hbij)).symm

private lemma irreducible_of_natDegree_eq_two_or_three {F : Type*} [Field F] {f : F[X]}
    (hdeg : f.natDegree = 2 ∨ f.natDegree = 3) (hno : ∀ a : F, f.eval a ≠ 0) :
    Irreducible f := by
  have hf_ne : f ≠ 0 := by rintro rfl; simp at hdeg
  have hnu : ¬ IsUnit f := fun hu ↦ by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  refine ⟨hnu, fun a b hab ↦ ?_⟩
  have ha0 : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hf_ne)
  have hb0 : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hf_ne)
  have hsum : a.natDegree + b.natDegree = f.natDegree := by
    rw [hab, Polynomial.natDegree_mul ha0 hb0]
  have hlin : ∀ g : F[X], g ∣ f → g.natDegree ≠ 1 := fun g hg h1 ↦ by
    obtain ⟨r, hr⟩ := Polynomial.exists_root_of_degree_eq_one
      ((Polynomial.degree_eq_iff_natDegree_eq_of_pos one_pos).mpr h1)
    obtain ⟨u, hu⟩ := hg
    exact hno r (by rw [hu, Polynomial.eval_mul, Polynomial.IsRoot.def.mp hr, zero_mul])
  have ha1 : a.natDegree ≠ 1 := hlin a ⟨b, hab⟩
  have hb1 : b.natDegree ≠ 1 := hlin b ⟨a, by rw [mul_comm]; exact hab⟩
  by_cases ha0' : a.natDegree = 0
  · exact Or.inl (Polynomial.isUnit_iff_degree_eq_zero.mpr
      ((Polynomial.degree_eq_iff_natDegree_eq ha0).mpr ha0'))
  · by_cases hb0' : b.natDegree = 0
    · exact Or.inr (Polynomial.isUnit_iff_degree_eq_zero.mpr
        ((Polynomial.degree_eq_iff_natDegree_eq hb0).mpr hb0'))
    · omega

private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma eq_X_sq_add_X_add_one_of_monic_irreducible_deg_two {q : (ZMod 2)[X]}
    (hmon : q.Monic) (hirr : Irreducible q) (hdeg : q.natDegree = 2) :
    q = X ^ 2 + X + 1 := by
  have hno : ∀ a : ZMod 2, q.eval a ≠ 0 := fun a ha ↦ by
    have hdvd : X - C a ∣ q := Polynomial.dvd_iff_isRoot.mpr ha
    obtain ⟨u, hu⟩ := hdvd
    rcases hirr.isUnit_or_isUnit hu with h1 | h2
    · have := Polynomial.natDegree_eq_zero_of_isUnit h1; simp at this
    · have hu0 : u ≠ 0 := right_ne_zero_of_mul (hu ▸ hmon.ne_zero)
      have := Polynomial.natDegree_mul (Polynomial.monic_X_sub_C a).ne_zero hu0
      rw [← hu, hdeg, Polynomial.natDegree_X_sub_C,
        Polynomial.natDegree_eq_zero_of_isUnit h2] at this
      omega
  have h2 : q.coeff 2 = 1 := by
    have hm := hmon.coeff_natDegree
    rwa [hdeg] at hm
  have hq_exp : q = X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) := by
    ext i
    match i with
    | 0 => simp
    | 1 => simp
    | 2 => simp [h2]
    | i + 3 =>
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < i + 3)]
      simp [Polynomial.coeff_X_pow]
  have h0 : q.coeff 0 ≠ 0 := by simpa [Polynomial.coeff_zero_eq_eval_zero] using hno 0
  have h1 : q.eval 1 ≠ 0 := hno 1
  rw [hq_exp] at h1 ⊢
  rcases zmod_two_eq_zero_or_one (q.coeff 0) with hc0 | hc0
  · exact absurd hc0 h0
  · rcases zmod_two_eq_zero_or_one (q.coeff 1) with hc1 | hc1
    · exfalso
      rw [hc0, hc1] at h1
      simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, map_zero, zero_mul, add_zero, one_pow] at h1
      exact h1 (by decide)
    · rw [hc0, hc1]; simp

private lemma eq_deg_three_irred_zmod_two {q : (ZMod 2)[X]}
    (hmon : q.Monic) (hirr : Irreducible q) (hdeg : q.natDegree = 3) :
    q = X ^ 3 + X + 1 ∨ q = X ^ 3 + X ^ 2 + 1 := by
  have hno : ∀ a : ZMod 2, q.eval a ≠ 0 := fun a ha ↦ by
    have hdvd : X - C a ∣ q := Polynomial.dvd_iff_isRoot.mpr ha
    obtain ⟨u, hu⟩ := hdvd
    rcases hirr.isUnit_or_isUnit hu with h1 | h2
    · have := Polynomial.natDegree_eq_zero_of_isUnit h1; simp at this
    · have hu0 : u ≠ 0 := right_ne_zero_of_mul (hu ▸ hmon.ne_zero)
      have := Polynomial.natDegree_mul (Polynomial.monic_X_sub_C a).ne_zero hu0
      rw [← hu, hdeg, Polynomial.natDegree_X_sub_C,
        Polynomial.natDegree_eq_zero_of_isUnit h2] at this
      omega
  have h3 : q.coeff 3 = 1 := by
    have hm := hmon.coeff_natDegree
    rwa [hdeg] at hm
  have hq_exp : q = X ^ 3 + C (q.coeff 2) * X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) := by
    ext i
    match i with
    | 0 => simp
    | 1 => simp
    | 2 => simp
    | 3 => simp [h3]
    | i + 4 =>
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < i + 4)]
      simp [Polynomial.coeff_X_pow]
  have h0 : q.coeff 0 ≠ 0 := by simpa [Polynomial.coeff_zero_eq_eval_zero] using hno 0
  have h1 : q.eval 1 ≠ 0 := hno 1
  rw [hq_exp] at h1 ⊢
  rcases zmod_two_eq_zero_or_one (q.coeff 0) with hc0 | hc0
  · exact absurd hc0 h0
  · rcases zmod_two_eq_zero_or_one (q.coeff 2) with hc2 | hc2 <;>
      rcases zmod_two_eq_zero_or_one (q.coeff 1) with hc1 | hc1
    · exfalso
      rw [hc0, hc1, hc2] at h1
      simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, map_zero, zero_mul, add_zero, one_pow] at h1
      exact h1 (by decide)
    · left; rw [hc0, hc1, hc2]; simp
    · right; rw [hc0, hc1, hc2]; simp
    · exfalso
      rw [hc0, hc1, hc2] at h1
      simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one, map_one, one_mul, one_pow] at h1
      exact h1 (by decide)

/-- Concrete witness: `RatFunc (ZMod 2)` has exactly `3` rational places of degree `1`. -/
theorem closedPointCount_ratFunc_zmod_two_one :
    closedPointCount (ZMod 2) (RatFunc (ZMod 2)) 1 = 3 := by
  rw [closedPointCount_ratFunc_one, Nat.card_zmod]

/-- Concrete witness: `RatFunc (ZMod 2)` has exactly `1` closed point of degree `2`
(corresponding to $X^2 + X + 1 \in \mathbb{F}_2[X]$). -/
theorem closedPointCount_ratFunc_zmod_two_two :
    closedPointCount (ZMod 2) (RatFunc (ZMod 2)) 2 = 1 := by
  rw [closedPointCount_ratFunc_eq_card_monic_irreducible (ZMod 2) (by decide : 2 ≤ 2)]
  set p : (ZMod 2)[X] := X ^ 2 + X + 1
  have hp_mon : p.Monic := by dsimp only [p]; monicity!
  have hp_deg : p.natDegree = 2 := by dsimp only [p]; compute_degree!
  have hp_irr : Irreducible p := irreducible_of_natDegree_eq_two_or_three (Or.inl hp_deg) fun a ↦ by
    rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
      simp only [p, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one] <;>
      decide
  have _ : Unique {q : (ZMod 2)[X] // q.Monic ∧ Irreducible q ∧ q.natDegree = 2} :=
    { default := ⟨p, hp_mon, hp_irr, hp_deg⟩
      uniq := fun q ↦ Subtype.ext (eq_X_sq_add_X_add_one_of_monic_irreducible_deg_two
        q.property.1 q.property.2.1 q.property.2.2) }
  exact Nat.card_unique

/-- Concrete witness: `RatFunc (ZMod 2)` has exactly `2` closed points of degree `3`
(corresponding to $X^3 + X + 1$ and $X^3 + X^2 + 1$ in $\mathbb{F}_2[X]$). -/
theorem closedPointCount_ratFunc_zmod_two_three :
    closedPointCount (ZMod 2) (RatFunc (ZMod 2)) 3 = 2 := by
  rw [closedPointCount_ratFunc_eq_card_monic_irreducible (ZMod 2) (by decide : 2 ≤ 3)]
  set p₁ : (ZMod 2)[X] := X ^ 3 + X + 1
  set p₂ : (ZMod 2)[X] := X ^ 3 + X ^ 2 + 1
  have hp₁_mon : p₁.Monic := by dsimp only [p₁]; monicity!
  have hp₂_mon : p₂.Monic := by dsimp only [p₂]; monicity!
  have hp₁_deg : p₁.natDegree = 3 := by dsimp only [p₁]; compute_degree!
  have hp₂_deg : p₂.natDegree = 3 := by dsimp only [p₂]; compute_degree!
  have hp₁_irr : Irreducible p₁ := irreducible_of_natDegree_eq_two_or_three (Or.inr hp₁_deg)
    fun a ↦ by
      rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
        simp only [p₁, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_one] <;>
        decide
  have hp₂_irr : Irreducible p₂ := irreducible_of_natDegree_eq_two_or_three (Or.inr hp₂_deg)
    fun a ↦ by
      rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
        simp only [p₂, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_one] <;>
        decide
  have hne : p₁ ≠ p₂ := fun heq ↦ by
    have h2 := congrArg (fun f : (ZMod 2)[X] ↦ f.coeff 2) heq
    simp [p₁, p₂, Polynomial.coeff_X] at h2
  let e : Bool ≃ {q : (ZMod 2)[X] // q.Monic ∧ Irreducible q ∧ q.natDegree = 3} :=
    Equiv.ofBijective
      (fun b ↦ if b then ⟨p₁, hp₁_mon, hp₁_irr, hp₁_deg⟩ else ⟨p₂, hp₂_mon, hp₂_irr, hp₂_deg⟩)
      ⟨fun b₁ b₂ h ↦ by
          cases b₁ <;> cases b₂
          · rfl
          · exact absurd (congrArg Subtype.val h).symm hne
          · exact absurd (congrArg Subtype.val h) hne
          · rfl,
        fun q ↦ by
          rcases eq_deg_three_irred_zmod_two q.property.1 q.property.2.1 q.property.2.2 with h1 | h2
          · exact ⟨true, Subtype.ext h1.symm⟩
          · exact ⟨false, Subtype.ext h2.symm⟩⟩
  rw [← Nat.card_congr e]
  simp

/-- Concrete witness: $N_1(\mathbb{F}_2(X) / \mathbb{F}_2) = 3$. -/
theorem placeDegreeDivSum_ratFunc_zmod_two_one :
    placeDegreeDivSum (ZMod 2) (RatFunc (ZMod 2)) 1 = 3 := by
  rw [placeDegreeDivSum_one (IsFunctionField.ratFunc (ZMod 2)),
    closedPointCount_ratFunc_zmod_two_one]

/-- Concrete witness: $N_2(\mathbb{F}_2(X) / \mathbb{F}_2) = 5$. -/
theorem placeDegreeDivSum_ratFunc_zmod_two_two :
    placeDegreeDivSum (ZMod 2) (RatFunc (ZMod 2)) 2 = 5 := by
  rw [placeDegreeDivSum_two (IsFunctionField.ratFunc (ZMod 2)),
    closedPointCount_ratFunc_zmod_two_one, closedPointCount_ratFunc_zmod_two_two]

/-- Concrete witness: $N_3(\mathbb{F}_2(X) / \mathbb{F}_2) = 9$. -/
theorem placeDegreeDivSum_ratFunc_zmod_two_three :
    placeDegreeDivSum (ZMod 2) (RatFunc (ZMod 2)) 3 = 9 := by
  rw [placeDegreeDivSum_three (IsFunctionField.ratFunc (ZMod 2)),
    closedPointCount_ratFunc_zmod_two_one, closedPointCount_ratFunc_zmod_two_three]

/-- Concrete witness: the real Weil polynomial of $\mathbb{F}_2(X) / \mathbb{F}_2$ is `1`. -/
theorem weilRealPoly_ratFunc_zmod_two :
    weilRealPoly (ZMod 2) (RatFunc (ZMod 2)) = 1 := by
  rw [weilRealPoly_def, genus_ratFunc, zetaPolynomial_ratFunc,
    Polynomial.realWeilDescentPoly_def, Polynomial.realWeilDescentStep_zero]
  simp

end RatFuncZMod2Witnesses

end TauCeti
