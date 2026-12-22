/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.FieldTheory.FunctionField.Gonality
public import Mathlib.Algebra.Field.ZMod
public import TauCeti.FieldTheory.FunctionField.Consequences.WeierstrassGaps

import TauCeti.FieldTheory.FunctionField.Consequences.Clifford
import TauCeti.FieldTheory.FunctionField.Consequences.GenusZero
import TauCeti.FieldTheory.FunctionField.Divisor.ConstantField
import TauCeti.FieldTheory.FunctionField.Place.BoundedDegree
import TauCeti.FieldTheory.FunctionField.Place.ConstantField
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fibre
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Conorm
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Equiv
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Principal
import TauCeti.FieldTheory.FunctionField.RiemannRoch.RatFunc

/-!
# Higher Gonality and Finite-Field Rational-Place Gonality Bounds

This module develops the higher rational gonality sequence `γ_r(F / k)` for algebraic function
fields of one variable over a field `k`, defined as the least degree of an effective divisor `D`
whose Riemann--Roch space `L(D)` has dimension at least `r + 1`.

## Main definitions

* `FunctionField.higherGonality`: the `r`-th higher gonality `γ_r(F / k)` as the infimum of
  degrees of effective divisors `D` with `r + 1 ≤ D.dim`.

## Main results

* `FunctionField.higherGonality_def`, `FunctionField.higherGonality_zero`,
  `FunctionField.higherGonality_one`, `FunctionField.nonempty_higherGonalityDegreeSet`,
  `FunctionField.exists_effective_divisor_dim_and_degree_eq_higherGonality`,
  `FunctionField.higherGonality_le_iff_exists_effective_divisor`,
  `FunctionField.higherGonality_le_iff_exists_divisor`,
  `FunctionField.higherGonality_eq_sInf_degree`, `FunctionField.higherGonality_monotone`,
  `FunctionField.one_le_higherGonality_of_one_le`, `FunctionField.higherGonality_le_of_dim_le`:
  normalization, attainment, divisorial characterizations, and monotonicity.
* `FunctionField.higherGonality_eq_of_ringEquiv`, `FunctionField.higherGonality_eq_of_algEquiv`,
  `FunctionField.higherGonality_le_finrank_mul_higherGonality`: semilinear isomorphism invariance
  and tower subextension bounds.
* `FunctionField.higherGonality_le_of_isPoleNumber`,
  `FunctionField.higherGonality_le_of_card_gapNumbersUpTo`,
  `FunctionField.higherGonality_one_le_of_isPoleNumber`,
  `FunctionField.higherGonality_le_add_genus_mul_degree`,
  `FunctionField.higherGonality_le_add_genus_of_exists_degree_one`,
  `FunctionField.higherGonality_le_add_genus_of_place_degree_eq_one`,
  `FunctionField.higherGonality_two_le_two_of_genus_eq_zero`,
  `FunctionField.min_two_mul_add_genus_le_higherGonality`,
  `FunctionField.two_mul_le_higherGonality_of_le_genus`,
  `FunctionField.add_genus_le_higherGonality_of_genus_le`,
  `FunctionField.higherGonality_eq_add_genus_of_exists_degree_one`,
  `FunctionField.higherGonality_eq_add_genus_of_place_degree_eq_one`,
  `FunctionField.higherGonality_ratFunc`: Weierstrass pole-number bounds, Clifford--Riemann--Roch
  bounds (`min (2 * r) (r + g) ≤ γ_r ≤ r + g`), nonspecial exactness, and `γ_r(k(X) / k) = r`.
* `FunctionField.natCard_place_degree_eq_one_le_card_add_one_mul_gonality`,
  `FunctionField.ncard_setOf_place_degree_eq_one_le_card_add_one_mul_gonality`: the finite-field
  rational-place gonality bound `N_1(F / k) ≤ (|k| + 1) * γ(F / k)`.
* `FunctionField.higherGonality_ratFunc_rat`,
  `FunctionField.higherGonality_pointlessConic_rat_witness`,
  `FunctionField.natCard_place_degree_eq_one_ratFunc_zmod_two`: explicit rational, pointless-conic,
  and finite-field sharpness evaluations.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Graduate Texts in Mathematics
  254, Springer-Verlag Berlin Heidelberg, 2009, Ch. 1, Ch. 3, and Ch. 5.
* M. Rosen, *Number Theory in Function Fields*, Graduate Texts in Mathematics, Springer-Verlag
  New York, 2002, ISBN 978-0-387-95335-9, Ch. 5.
* Eliseo Sarmiento-Rosales, José Alberto Guzmán-Vega, Juan Carlos Jiménez-Cervantes,
  *Generalized Hamming Weights of AJ-Gorenstein One-Point Codes*, arXiv:2608.29508 (2026)
  (source licensed under CC BY 4.0).

## Tags

higher gonality, algebraic function field, Riemann-Roch, Clifford theorem, Weierstrass gaps,
rational places
-/

public section
noncomputable section

open scoped IntermediateField
open TauCeti TauCeti.AlgebraicGeometry

namespace FunctionField

section Definitions

variable (k F : Type*) [Field k] [Field F] [Algebra k F]

/-- The *`r`-th higher gonality* `γ_r(F / k)` of `F / k`: the least degree among effective
divisors `D` with `r + 1 ≤ D.dim` (`0` when no such divisor exists). -/
def higherGonality (r : ℕ) : ℕ :=
  sInf {n : ℕ | ∃ D : Divisor k F, 0 ≤ D ∧ r + 1 ≤ D.dim ∧ D.degree = n}

/-- Definitional unfolding of `higherGonality`. -/
theorem higherGonality_def (r : ℕ) :
    higherGonality k F r =
      sInf {n : ℕ | ∃ D : Divisor k F, 0 ≤ D ∧ r + 1 ≤ D.dim ∧ D.degree = n} := (rfl)

end Definitions

section BasicProperties

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- Any effective divisor `D` with `r + 1 ≤ D.dim` and `D.degree ≤ n` witnesses
`higherGonality k F r ≤ n`. -/
theorem higherGonality_le_of_dim_le {D : Divisor k F} (hD : 0 ≤ D) {r n : ℕ}
    (hdim : r + 1 ≤ D.dim) (hdeg : D.degree ≤ n) :
    higherGonality k F r ≤ n := by
  have hmem : D.degree.toNat ∈
      {m : ℕ | ∃ D : Divisor k F, 0 ≤ D ∧ r + 1 ≤ D.dim ∧ D.degree = m} :=
    ⟨D, hD, hdim, (Int.toNat_of_nonneg (Divisor.degree_nonneg hD)).symm⟩
  exact (Nat.sInf_le hmem).trans (by omega)

/-- Over an exact constant field, the `0`-th higher gonality vanishes: `γ_0(F / k) = 0`. -/
@[simp, grind =]
theorem higherGonality_zero (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) :
    higherGonality k F 0 = 0 :=
  Nat.eq_zero_of_le_zero <|
    higherGonality_le_of_dim_le (le_rfl : (0 : Divisor k F) ≤ 0)
      (by rw [Divisor.dim_zero_of_isIntegrallyClosedIn hF hex]) (by simp)

private lemma riemannRoch_nsmul_ofPoint_props (hF : IsFunctionField k F) (P : Place k F)
    (r : ℕ) :
    0 ≤ (r + genus k F) • WeilDivisor.ofPoint P ∧
      r + 1 ≤ Divisor.dim ((r + genus k F) • WeilDivisor.ofPoint P) ∧
      Divisor.degree ((r + genus k F) • WeilDivisor.ofPoint P) =
        ((r + genus k F) * P.degree : ℕ) := by
  have hP : 1 ≤ P.degree := P.one_le_degree_of_isFunctionField hF
  have hD : 0 ≤ (r + genus k F) • WeilDivisor.ofPoint P :=
    nsmul_nonneg (WeilDivisor.ofPoint_nonneg P) _
  have hdeg : Divisor.degree ((r + genus k F) • WeilDivisor.ofPoint P) =
      ((r + genus k F) * P.degree : ℕ) := by
    rw [map_nsmul, Divisor.degree_ofPoint, nsmul_eq_mul, Nat.cast_mul]
  have hR := Divisor.degree_add_one_sub_genus_le_dim hF ((r + genus k F) • WeilDivisor.ofPoint P)
  have hle : (r + genus k F : ℤ) ≤ ((r + genus k F : ℕ) : ℤ) * P.degree :=
    le_mul_of_one_le_right (by positivity) (by exact_mod_cast hP)
  rw [hdeg] at hR
  simp only [Nat.cast_mul, Nat.cast_add] at hR hle
  exact ⟨hD, by omega, hdeg⟩

private lemma nonempty_higherGonalityDegreeSet_of_isFunctionField (hF : IsFunctionField k F)
    (r : ℕ) :
    {n : ℕ | ∃ D : Divisor k F, 0 ≤ D ∧ r + 1 ≤ D.dim ∧ D.degree = n}.Nonempty := by
  obtain ⟨P⟩ := Place.nonempty hF
  obtain ⟨hD, hdim, hdeg⟩ := riemannRoch_nsmul_ofPoint_props hF P r
  exact ⟨(r + genus k F) * P.degree, _, hD, hdim, hdeg⟩

/-- For an algebraic function field over an exact constant field, the set of degrees of effective
divisors `D` with `r + 1 ≤ D.dim` is nonempty for every `r : ℕ`. -/
theorem nonempty_higherGonalityDegreeSet (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (r : ℕ) :
    {n : ℕ | ∃ D : Divisor k F, 0 ≤ D ∧ r + 1 ≤ D.dim ∧ D.degree = n}.Nonempty := by
  rcases Nat.eq_zero_or_pos r with rfl | _
  · exact ⟨0, 0, le_rfl, by rw [Divisor.dim_zero_of_isIntegrallyClosedIn hF hex],
      Divisor.degree_zero⟩
  · exact nonempty_higherGonalityDegreeSet_of_isFunctionField hF r

/-- Over an exact constant field, `higherGonality k F r` is attained by an effective divisor `D`
with `r + 1 ≤ D.dim` and `D.degree = higherGonality k F r`. -/
theorem exists_effective_divisor_dim_and_degree_eq_higherGonality (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (r : ℕ) :
    ∃ D : Divisor k F, 0 ≤ D ∧ r + 1 ≤ D.dim ∧ D.degree = higherGonality k F r :=
  Nat.sInf_mem (nonempty_higherGonalityDegreeSet hF hex r)

/-- Over an exact constant field, `γ_r(F / k) ≤ n` iff some effective divisor `D` has
`r + 1 ≤ D.dim` and `D.degree ≤ n`. -/
theorem higherGonality_le_iff_exists_effective_divisor (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (r n : ℕ) :
    higherGonality k F r ≤ n ↔ ∃ D : Divisor k F, 0 ≤ D ∧ r + 1 ≤ D.dim ∧ D.degree ≤ n := by
  refine ⟨fun hle ↦ ?_,
    fun ⟨D, hDeff, hDdim, hDdeg⟩ ↦ higherGonality_le_of_dim_le hDeff hDdim hDdeg⟩
  obtain ⟨D, hDeff, hDdim, hDdeg⟩ :=
    exists_effective_divisor_dim_and_degree_eq_higherGonality hF hex r
  exact ⟨D, hDeff, hDdim, by omega⟩

/-- Over an exact constant field, `γ_r(F / k) ≤ n` iff some divisor `D` (not necessarily
effective) has `r + 1 ≤ D.dim` and `D.degree ≤ n`. -/
theorem higherGonality_le_iff_exists_divisor (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (r n : ℕ) :
    higherGonality k F r ≤ n ↔ ∃ D : Divisor k F, r + 1 ≤ D.dim ∧ D.degree ≤ n := by
  rw [higherGonality_le_iff_exists_effective_divisor hF hex r n]
  refine ⟨fun ⟨D, _, hDdim, hDdeg⟩ ↦ ⟨D, hDdim, hDdeg⟩, fun ⟨D, hDdim, hDdeg⟩ ↦ ?_⟩
  obtain ⟨B, hBeff, hlin⟩ := (riemannRochSpace_ne_bot_iff hF).mp
    ((Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hF D).mp (by omega))
  have hBdeg : B.degree ≤ n := by rwa [← Divisor.degree_eq_of_linearlyEquivalent hF hlin]
  have hBdim : r + 1 ≤ B.dim := by rwa [← Divisor.dim_eq_of_linearlyEquivalent hF hlin]
  exact ⟨B, hBeff, hBdim, hBdeg⟩

/-- Over an exact constant field, `higherGonality k F r` is the least degree among all divisors `D`
with `r + 1 ≤ D.dim`. -/
theorem higherGonality_eq_sInf_degree (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (r : ℕ) :
    higherGonality k F r = sInf {n : ℕ | ∃ D : Divisor k F, r + 1 ≤ D.dim ∧ D.degree = n} := by
  obtain ⟨D₀, -, hdim₀, hdeg₀⟩ :=
    exists_effective_divisor_dim_and_degree_eq_higherGonality hF hex r
  refine le_antisymm (le_csInf ⟨_, D₀, hdim₀, hdeg₀⟩ fun n ⟨D, hdim, hdeg⟩ ↦ ?_)
    (Nat.sInf_le ⟨D₀, hdim₀, hdeg₀⟩)
  exact (higherGonality_le_iff_exists_divisor hF hex r n).mpr ⟨D, hdim, hdeg.le⟩

/-- Over an exact constant field, the first higher gonality equals the gonality:
`γ_1(F / k) = γ(F / k)`. -/
@[simp, grind =]
theorem higherGonality_one (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) :
    higherGonality k F 1 = gonality k F := by
  obtain ⟨D₀, hD₀eff, hD₀dim, hD₀deg⟩ :=
    exists_divisor_two_le_dim_and_degree_eq_gonality hF hex
  have hle : higherGonality k F 1 ≤ gonality k F :=
    higherGonality_le_of_dim_le hD₀eff (by omega) hD₀deg.le
  obtain ⟨D₁, -, hD₁dim, hD₁deg⟩ :=
    exists_effective_divisor_dim_and_degree_eq_higherGonality hF hex 1
  have h1 : 1 ≤ D₁.degree := one_le_degree_of_two_le_dim hF hex (by omega)
  have hge : gonality k F ≤ higherGonality k F 1 :=
    (gonality_le_iff_exists_divisor hF hex (by omega)).mpr ⟨D₁, by omega, by omega⟩
  exact le_antisymm hle hge

/-- Over an exact constant field, every positive-index higher gonality is at least `1`:
`1 ≤ r → 1 ≤ γ_r(F / k)`. -/
theorem one_le_higherGonality_of_one_le (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {r : ℕ} (hr : 1 ≤ r) :
    1 ≤ higherGonality k F r := by
  obtain ⟨D, -, hDdim, hDdeg⟩ :=
    exists_effective_divisor_dim_and_degree_eq_higherGonality hF hex r
  have h1 : 1 ≤ D.degree := one_le_degree_of_two_le_dim hF hex (by omega)
  omega

/-- Higher gonality `r ↦ γ_r(F / k)` is monotone on any algebraic function field `F / k`. -/
theorem higherGonality_monotone (hF : IsFunctionField k F) :
    Monotone (higherGonality k F) := fun _ _ hr ↦
  csInf_le_csInf (OrderBot.bddBelow _)
    (nonempty_higherGonalityDegreeSet_of_isFunctionField hF _)
    fun _ ⟨D, hDeff, hDdim, hDdeg⟩ ↦ ⟨D, hDeff, by omega, hDdeg⟩

end BasicProperties

section IsomorphismAndTower

private lemma mem_higherGonalityDegreeSet_of_ringEquiv {k k' F F' : Type*} [Field k] [Field k']
    [Field F] [Field F'] [Algebra k F] [Algebra k' F'] (σ : k ≃+* k') (τ : F ≃+* F')
    (h : ∀ c, τ (algebraMap k F c) = algebraMap k' F' (σ c)) {r n : ℕ}
    (hn : n ∈ {m : ℕ | ∃ D : Divisor k F, 0 ≤ D ∧ r + 1 ≤ D.dim ∧ D.degree = m}) :
    n ∈ {m : ℕ | ∃ D' : Divisor k' F', 0 ≤ D' ∧ r + 1 ≤ D'.dim ∧ D'.degree = m} := by
  obtain ⟨D, hDeff, hDdim, hDdeg⟩ := hn
  let φ := Place.equivOfRingEquiv σ τ h
  refine ⟨Finsupp.domCongr φ D, WeilDivisor.le_iff.mpr fun P' ↦ ?_, ?_, ?_⟩
  · have hP' := WeilDivisor.coeff_le_coeff hDeff (φ.symm P')
    simpa only [WeilDivisor.coeff, WeilDivisor.coeff_zero, zero_apply,
      Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply] using hP'
  · rwa [Divisor.dim_domCongr_equivOfRingEquiv]
  · rwa [Divisor.degree_domCongr_equivOfRingEquiv]

/-- Semilinear field isomorphisms `(σ, τ)` intertwining `k → F` and `k' → F'` preserve higher
gonality. -/
theorem higherGonality_eq_of_ringEquiv {k k' F F' : Type*} [Field k] [Field k'] [Field F]
    [Field F'] [Algebra k F] [Algebra k' F'] (σ : k ≃+* k') (τ : F ≃+* F')
    (h : ∀ c, τ (algebraMap k F c) = algebraMap k' F' (σ c)) (r : ℕ) :
    higherGonality k' F' r = higherGonality k F r := by
  have hsymm (c') : τ.symm (algebraMap k' F' c') = algebraMap k F (σ.symm c') :=
    τ.injective (by simp [h])
  rw [higherGonality_def, higherGonality_def]
  congr 1
  ext n
  exact ⟨fun hn ↦ mem_higherGonalityDegreeSet_of_ringEquiv σ.symm τ.symm hsymm hn,
    fun hn ↦ mem_higherGonalityDegreeSet_of_ringEquiv σ τ h hn⟩

/-- Any `k`-algebra isomorphism `e : F ≃ₐ[k] F'` preserves higher gonality. -/
theorem higherGonality_eq_of_algEquiv {k F F' : Type*} [Field k] [Field F] [Field F']
    [Algebra k F] [Algebra k F'] (e : F ≃ₐ[k] F') (r : ℕ) :
    higherGonality k F' r = higherGonality k F r :=
  higherGonality_eq_of_ringEquiv (RingEquiv.refl k) e.toRingEquiv (fun c ↦ e.commutes c) r

/-- **Tower subextension bound for higher gonality**: if `F / E` is finite over `k` and `F / k`
is an algebraic function field, then `E / k` is an algebraic function field and
`γ_r(F / k) ≤ [F : E] * γ_r(E / k)` for every `r : ℕ`. -/
theorem higherGonality_le_finrank_mul_higherGonality {k E F : Type*} [Field k] [Field E] [Field F]
    [Algebra k E] [Algebra k F] [Algebra E F] [IsScalarTower k E F] [FiniteDimensional E F]
    (hF : IsFunctionField k F) (r : ℕ) :
    IsFunctionField k E ∧ higherGonality k F r ≤ Module.finrank E F * higherGonality k E r := by
  have hE : IsFunctionField k E := hF.of_isAlgebraic_top
  refine ⟨hE, ?_⟩
  obtain ⟨D, hDeff, hDdim, hDdeg⟩ :=
    Nat.sInf_mem (nonempty_higherGonalityDegreeSet_of_isFunctionField hE r)
  let D' : Divisor k F := Divisor.conorm k F D
  have hD'eff : 0 ≤ D' := Divisor.conorm_nonneg k F hDeff
  have hD'deg : D'.degree = ((Module.finrank E F * higherGonality k E r : ℕ) : ℤ) := by
    have hmul := Divisor.finrank_mul_degree_conorm (k' := k) (F' := F) hE D
    rw [Module.finrank_self, Nat.cast_one, one_mul, hDdeg] at hmul
    push_cast
    exact hmul
  let f : riemannRochSpace D →ₗ[k] riemannRochSpace D' :=
    ((IsScalarTower.toAlgHom k E F).toLinearMap.domRestrict (riemannRochSpace D)).codRestrict
      (riemannRochSpace D') fun x ↦ (mem_riemannRochSpace_conorm_iff hF D x.val).mpr x.property
  have hinj : Function.Injective f := fun x y hxy ↦
    Subtype.ext ((algebraMap E F).injective (congrArg Subtype.val hxy))
  have _ : FiniteDimensional k (riemannRochSpace D') :=
    finiteDimensional_riemannRochSpace hF D'
  have hdim_le : D.dim ≤ D'.dim := by
    rw [Divisor.dim_def, Divisor.dim_def]
    exact LinearMap.finrank_le_finrank_of_injective hinj
  exact higherGonality_le_of_dim_le hD'eff (hDdim.trans hdim_le) hD'deg.le

end IsomorphismAndTower

section RiemannRochAndCliffordBounds

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- If the one-place Riemann--Roch space `L(n P)` at a rational place `P` has dimension at
least `r + 1`, then `higherGonality k F r ≤ n`. -/
theorem higherGonality_le_of_isPoleNumber (hF : IsFunctionField k F) {P : Place k F}
    (hP : P.degree = 1) {n r : ℕ}
    (hr : r + 1 ≤ Divisor.dim ((n : ℤ) • WeilDivisor.ofPoint P)) :
    higherGonality k F r ≤ n := by
  have hex := P.isIntegrallyClosedIn_of_degree_eq_one hP
  refine (higherGonality_le_iff_exists_effective_divisor hF hex r n).mpr
    ⟨(n : ℤ) • WeilDivisor.ofPoint P, zsmul_nonneg (WeilDivisor.ofPoint_nonneg P) (by omega),
      hr, ?_⟩
  rw [Divisor.degree_zsmul, Divisor.degree_ofPoint, hP]
  simp

/-- If at most `n - r` integers in `1, …, n` are Weierstrass gaps at a rational place `P`
(equivalently, at least `r` of them are pole numbers), then `higherGonality k F r ≤ n`. -/
theorem higherGonality_le_of_card_gapNumbersUpTo (hF : IsFunctionField k F) {P : Place k F}
    (hP : P.degree = 1) {n r : ℕ} (hgap : (P.gapNumbersUpTo n).card + r ≤ n) :
    higherGonality k F r ≤ n := by
  have hex := P.isIntegrallyClosedIn_of_degree_eq_one hP
  have hcount := P.card_gapNumbersUpTo_add_dim hF hex hP n
  exact higherGonality_le_of_isPoleNumber hF hP (by omega)

/-- Every positive pole number `n` at a rational place `P` bounds the first higher gonality:
`higherGonality k F 1 ≤ n`. -/
theorem higherGonality_one_le_of_isPoleNumber (hF : IsFunctionField k F) {P : Place k F}
    (hP : P.degree = 1) {n : ℕ} (hn : 0 < n) (hpole : P.IsPoleNumber n) :
    higherGonality k F 1 ≤ n := by
  have hex := P.isIntegrallyClosedIn_of_degree_eq_one hP
  have hlt := (P.isPoleNumber_iff_dim_lt hF hn).mp hpole
  have h0 : (0 : Divisor k F) ≤ ((n - 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P :=
    zsmul_nonneg (WeilDivisor.ofPoint_nonneg P) (Nat.cast_nonneg _)
  have hdim0 := Divisor.dim_mono hF h0
  rw [Divisor.dim_zero_of_isIntegrallyClosedIn hF hex] at hdim0
  exact higherGonality_le_of_isPoleNumber hF hP (by omega)

/-- **Place Riemann--Roch bound for higher gonality**: at any place `P` of `F / k`,
`γ_r(F / k) ≤ (r + g(F / k)) * P.degree`. -/
theorem higherGonality_le_add_genus_mul_degree (hF : IsFunctionField k F) (P : Place k F)
    (r : ℕ) : higherGonality k F r ≤ (r + genus k F) * P.degree := by
  obtain ⟨hD, hdim, hdeg⟩ := riemannRoch_nsmul_ofPoint_props hF P r
  exact higherGonality_le_of_dim_le hD hdim hdeg.le

/-- **Degree-one Riemann--Roch bound for higher gonality**: if `F / k` admits a divisor `E` of
degree `1`, then `γ_r(F / k) ≤ r + g(F / k)` for every `r : ℕ`. -/
theorem higherGonality_le_add_genus_of_exists_degree_one (hF : IsFunctionField k F)
    (hE : ∃ E : Divisor k F, E.degree = 1) (r : ℕ) :
    higherGonality k F r ≤ r + genus k F := by
  have hex := isIntegrallyClosedIn_of_exists_divisor_degree_eq_one hE
  obtain ⟨E, hEdeg⟩ := hE
  let D : Divisor k F := ((r + genus k F : ℕ) : ℤ) • E
  have hdeg : D.degree = ((r + genus k F : ℕ) : ℤ) := by
    dsimp only [D]
    rw [Divisor.degree_zsmul, hEdeg, mul_one]
  have hR := Divisor.degree_add_one_sub_genus_le_dim hF D
  rw [hdeg] at hR
  exact (higherGonality_le_iff_exists_divisor hF hex r (r + genus k F)).mpr
    ⟨D, by omega, by rw [hdeg]⟩

/-- **Rational-place Riemann--Roch bound for higher gonality**: if `F / k` admits a rational place
`P` (`P.degree = 1`), then `γ_r(F / k) ≤ r + g(F / k)` for every `r : ℕ`. -/
theorem higherGonality_le_add_genus_of_place_degree_eq_one (hF : IsFunctionField k F)
    {P : Place k F} (hP : P.degree = 1) (r : ℕ) :
    higherGonality k F r ≤ r + genus k F :=
  higherGonality_le_add_genus_of_exists_degree_one hF
    ⟨WeilDivisor.ofPoint P, by rw [Divisor.degree_ofPoint, hP]; rfl⟩ r

/-- Over an exact constant field, `genus k F = 0` implies `higherGonality k F 2 ≤ 2`. -/
theorem higherGonality_two_le_two_of_genus_eq_zero (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : genus k F = 0) :
    higherGonality k F 2 ≤ 2 := by
  obtain ⟨B, hBeff, hBdeg, hBdim⟩ :=
    exists_degree_eq_two_and_three_le_dim_of_genus_eq_zero hF hex hg
  exact higherGonality_le_of_dim_le hBeff (by omega) hBdeg.le

/-- **Clifford--Riemann--Roch lower bound for higher gonality**: over an exact constant field,
every `r : ℕ` satisfies `min (2 * r) (r + genus k F) ≤ higherGonality k F r`. -/
theorem min_two_mul_add_genus_le_higherGonality (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (r : ℕ) :
    min (2 * r) (r + genus k F) ≤ higherGonality k F r := by
  obtain ⟨D, hDeff, hDdim, hDdeg⟩ :=
    exists_effective_divisor_dim_and_degree_eq_higherGonality hF hex r
  by_cases hspec : D.degree ≤ 2 * (genus k F : ℤ) - 2
  · have hcliff := Divisor.two_mul_dim_le_degree_add_two hF hex
      (Divisor.degree_nonneg hDeff) hspec
    have h2r : 2 * r ≤ higherGonality k F r := by omega
    exact (min_le_left _ _).trans h2r
  · have hhigh := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
      hF hex (D := D) (by omega)
    have hrg : r + genus k F ≤ higherGonality k F r := by omega
    exact (min_le_right _ _).trans hrg

/-- **Clifford's lower bound in the special range**: over an exact constant field, if
`r ≤ genus k F`, then `2 * r ≤ higherGonality k F r`. -/
theorem two_mul_le_higherGonality_of_le_genus (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {r : ℕ} (hr : r ≤ genus k F) :
    2 * r ≤ higherGonality k F r := by
  have h := min_two_mul_add_genus_le_higherGonality hF hex r
  omega

/-- **Riemann--Roch lower bound in the nonspecial range**: over an exact constant field, if
`genus k F ≤ r`, then `r + genus k F ≤ higherGonality k F r`. -/
theorem add_genus_le_higherGonality_of_genus_le (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {r : ℕ} (hr : genus k F ≤ r) :
    r + genus k F ≤ higherGonality k F r := by
  have h := min_two_mul_add_genus_le_higherGonality hF hex r
  omega

/-- **Exact nonspecial higher gonality with a degree-one divisor**: if `F / k` admits a divisor of
degree `1` and `genus k F ≤ r`, then `higherGonality k F r = r + genus k F`. -/
theorem higherGonality_eq_add_genus_of_exists_degree_one (hF : IsFunctionField k F)
    (hE : ∃ E : Divisor k F, E.degree = 1) {r : ℕ} (hr : genus k F ≤ r) :
    higherGonality k F r = r + genus k F :=
  le_antisymm (higherGonality_le_add_genus_of_exists_degree_one hF hE r)
    (add_genus_le_higherGonality_of_genus_le hF
      (isIntegrallyClosedIn_of_exists_divisor_degree_eq_one hE) hr)

/-- **Exact nonspecial higher gonality with a rational place**: if `F / k` admits a rational place
`P` (`P.degree = 1`) and `genus k F ≤ r`, then `higherGonality k F r = r + genus k F`. -/
theorem higherGonality_eq_add_genus_of_place_degree_eq_one (hF : IsFunctionField k F)
    {P : Place k F} (hP : P.degree = 1) {r : ℕ} (hr : genus k F ≤ r) :
    higherGonality k F r = r + genus k F :=
  higherGonality_eq_add_genus_of_exists_degree_one hF
    ⟨WeilDivisor.ofPoint P, by rw [Divisor.degree_ofPoint, hP]; rfl⟩ hr

end RiemannRochAndCliffordBounds

section RationalFunctionFieldAndFiniteFields

/-- The rational function field `RatFunc k` has `r`-th higher gonality `r` over every field `k`
and for every `r : ℕ`. -/
@[simp, grind =]
theorem higherGonality_ratFunc (k : Type*) [Field k] (r : ℕ) :
    higherGonality k (_root_.RatFunc k) r = r := by
  have hle : higherGonality k (_root_.RatFunc k) r ≤ r :=
    higherGonality_le_of_isPoleNumber (IsFunctionField.ratFunc k) (Place.degree_infty k)
      (by rw [Divisor.dim_natCast_zsmul_ofPoint_infty])
  have hne : {n : ℕ | ∃ D : Divisor k (_root_.RatFunc k),
      0 ≤ D ∧ r + 1 ≤ D.dim ∧ D.degree = n}.Nonempty :=
    ⟨r, (r : ℤ) • WeilDivisor.ofPoint (Place.infty k),
      zsmul_nonneg (WeilDivisor.ofPoint_nonneg _) (Nat.cast_nonneg r),
      by rw [Divisor.dim_natCast_zsmul_ofPoint_infty],
      by simp [Divisor.degree_ofPoint, Place.degree_infty]⟩
  have hge : r ≤ higherGonality k (_root_.RatFunc k) r := by
    refine le_csInf hne ?_
    rintro n ⟨D, hDeff, hDdim, hDdeg⟩
    rw [Divisor.dim_ratFunc] at hDdim
    have h0 : 0 ≤ D.degree := Divisor.degree_nonneg hDeff
    omega
  exact le_antisymm hle hge

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

private lemma finite_and_natCard_place_degree_eq_one_le_finrank [Finite k]
    (hF : IsFunctionField k F) {x : F} (hx : Transcendental k x) :
    Finite {P : Place k F // P.degree = 1} ∧
      Nat.card {P : Place k F // P.degree = 1} ≤
        (Nat.card k + 1) * Module.finrank k⟮x⟯ F := by
  classical
  let _ : Fintype k := Fintype.ofFinite k
  let _ : FiniteDimensional k⟮x⟯ F := hF.finiteDimensional_adjoin hx
  -- Step 1: Parameterize rational places of `k(x)` via `k(X) ≃ₐ[k] k(x)` and `Option k`.
  let e : _root_.RatFunc k ≃ₐ[k] k⟮x⟯ := _root_.RatFunc.algEquivOfTranscendental x hx
  have hc : ∀ c : k, e.toRingEquiv (algebraMap k (_root_.RatFunc k) c) =
      algebraMap k k⟮x⟯ (RingEquiv.refl k c) := fun c ↦ e.commutes c
  let τ : Place k (_root_.RatFunc k) ≃ Place k k⟮x⟯ :=
    Place.equivOfRingEquiv (RingEquiv.refl k) e.toRingEquiv hc
  let basePlace (o : Option k) : Place k k⟮x⟯ := τ (Place.ratFuncDegreeOneEquiv k o).val
  have hbase_inj : Function.Injective basePlace := fun o₁ o₂ h ↦
    (Place.ratFuncDegreeOneEquiv k).injective (Subtype.ext (τ.injective h))
  have hdeg_rest (Q : {P : Place k F // P.degree = 1}) : (Q.val.restrict k k⟮x⟯).degree = 1 := by
    have hmul := Place.degree_eq_degree_restrict_mul_relativeDegree k k⟮x⟯ Q.val
    rw [Q.property] at hmul
    exact (mul_eq_one.mp hmul.symm).1
  have hbase_surj (Q : {P : Place k F // P.degree = 1}) :
      ∃ o : Option k, Q.val.restrict k k⟮x⟯ = basePlace o := by
    let P₀ : Place k (_root_.RatFunc k) := τ.symm (Q.val.restrict k k⟮x⟯)
    have hP₀ : P₀.degree = 1 := by
      have h1 := Place.degree_equivOfRingEquiv (RingEquiv.refl k) e.toRingEquiv hc P₀
      have hτP₀ : τ P₀ = Q.val.restrict k k⟮x⟯ := τ.apply_symm_apply _
      rw [hτP₀, hdeg_rest Q] at h1
      exact h1.symm
    refine ⟨(Place.ratFuncDegreeOneEquiv k).symm ⟨P₀, hP₀⟩, ?_⟩
    simp only [basePlace, P₀, Equiv.apply_symm_apply]
  -- Step 2: Partition degree-one places of `F / k` into fibers over `basePlace o`.
  let fiber (o : Option k) :=
    {Q : Place k F // Q.restrict k k⟮x⟯ = basePlace o ∧ Q.degree = 1}
  let partEquiv : (Σ o : Option k, fiber o) ≃ {P : Place k F // P.degree = 1} :=
    Equiv.ofBijective (fun p ↦ ⟨p.2.val, p.2.property.2⟩)
      ⟨fun ⟨o₁, Q₁⟩ ⟨o₂, Q₂⟩ h ↦ by
          have hQ : Q₁.val = Q₂.val := congrArg Subtype.val h
          have ho : o₁ = o₂ := hbase_inj (by rw [← Q₁.property.1, ← Q₂.property.1, hQ])
          subst ho
          exact congrArg (Sigma.mk o₁) (Subtype.ext hQ),
        fun Q ↦ by
          obtain ⟨o, ho⟩ := hbase_surj Q
          exact ⟨⟨o, ⟨Q.val, ho, Q.property⟩⟩, rfl⟩⟩
  have hinj_fib (o : Option k) :
      Function.Injective (fun Q : fiber o ↦
        (⟨Q.val, Q.property.1⟩ : {Q : Place k F // Q.restrict k k⟮x⟯ = basePlace o})) := by
    rintro ⟨Q₁, _⟩ ⟨Q₂, _⟩ h
    exact Subtype.ext (Subtype.mk.inj h)
  have _ (o : Option k) : Finite (fiber o) := Finite.of_injective _ (hinj_fib o)
  refine ⟨Finite.of_equiv _ partEquiv, ?_⟩
  -- Step 3: Bound each fiber by `[F : k(x)]` and sum over the `|k| + 1` base places.
  have hfiber_le (o : Option k) : Nat.card (fiber o) ≤ Module.finrank k⟮x⟯ F := by
    have hcoe : Nat.card {Q : Place k F // Q.restrict k k⟮x⟯ = basePlace o} =
        {Q : Place k F | Q.restrict k k⟮x⟯ = basePlace o}.ncard :=
      Nat.card_coe_set_eq {Q : Place k F | Q.restrict k k⟮x⟯ = basePlace o}
    calc Nat.card (fiber o)
        ≤ Nat.card {Q : Place k F // Q.restrict k k⟮x⟯ = basePlace o} :=
          Nat.card_le_card_of_injective _ (hinj_fib o)
      _ = {Q : Place k F | Q.restrict k k⟮x⟯ = basePlace o}.ncard := hcoe
      _ ≤ Module.finrank k⟮x⟯ F :=
          Place.ncard_setOf_restrict_eq_le_finrank k k⟮x⟯ (basePlace o)
  rw [Nat.card_congr partEquiv.symm, Nat.card_sigma]
  calc ∑ o : Option k, Nat.card (fiber o)
      ≤ ∑ _ : Option k, Module.finrank k⟮x⟯ F :=
        Finset.sum_le_sum fun o _ ↦ hfiber_le o
    _ = Fintype.card (Option k) * Module.finrank k⟮x⟯ F := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ = (Nat.card k + 1) * Module.finrank k⟮x⟯ F := by
        rw [Fintype.card_option, Nat.card_eq_fintype_card]

/-- **Rational-place gonality bound over a finite field**: over a finite constant field `k`, the
number of rational places of an algebraic function field `F / k` is at most
`(Nat.card k + 1) * gonality k F`. -/
theorem natCard_place_degree_eq_one_le_card_add_one_mul_gonality [Finite k]
    (hF : IsFunctionField k F) :
    Nat.card {P : Place k F // P.degree = 1} ≤ (Nat.card k + 1) * gonality k F := by
  obtain ⟨x, hx, hrank⟩ := exists_finrank_adjoin_eq_gonality hF
  simpa only [hrank] using
    (finite_and_natCard_place_degree_eq_one_le_finrank hF hx).2

/-- **Rational-place gonality bound over a finite field (set `ncard` form)**: over a finite
constant field `k`, `{P : Place k F | P.degree = 1}.ncard ≤ (Nat.card k + 1) * gonality k F`. -/
theorem ncard_setOf_place_degree_eq_one_le_card_add_one_mul_gonality [Finite k]
    (hF : IsFunctionField k F) :
    {P : Place k F | P.degree = 1}.ncard ≤ (Nat.card k + 1) * gonality k F := by
  rw [← Nat.card_coe_set_eq]
  exact natCard_place_degree_eq_one_le_card_add_one_mul_gonality hF

end RationalFunctionFieldAndFiniteFields

section Examples

open scoped TauCeti.PointlessConicModel

attribute [local instance 2000] _root_.RatFunc.instAlgebraOfPolynomial

/-- Concrete higher-gonality evaluation on `RatFunc ℚ`: `γ_r(ℚ(X) / ℚ) = r` for all `r : ℕ`,
and in particular `γ_0 = 0`, `γ_1 = 1`, `γ_2 = 2`. -/
theorem higherGonality_ratFunc_rat :
    (∀ r : ℕ, higherGonality ℚ (_root_.RatFunc ℚ) r = r) ∧
      higherGonality ℚ (_root_.RatFunc ℚ) 0 = 0 ∧
      higherGonality ℚ (_root_.RatFunc ℚ) 1 = 1 ∧
      higherGonality ℚ (_root_.RatFunc ℚ) 2 = 2 :=
  ⟨higherGonality_ratFunc ℚ, higherGonality_ratFunc ℚ 0,
    higherGonality_ratFunc ℚ 1, higherGonality_ratFunc ℚ 2⟩

/-- **Sharpness of monotonicity (`Monotone` vs. `StrictMono`) on the pointless conic over `ℚ`**:
on `PointlessConicModel.FunctionField ℚ` (`x^2 + y^2 + 1 = 0`, genus `0`, no `ℚ`-rational
places), `γ_0 = 0`, `γ_1 = 2`, and `γ_2 = 2`, so `r ↦ γ_r` is monotone but not strictly
monotone. -/
theorem higherGonality_pointlessConic_rat_witness :
    higherGonality ℚ (PointlessConicModel.FunctionField ℚ) 0 = 0 ∧
      higherGonality ℚ (PointlessConicModel.FunctionField ℚ) 1 = 2 ∧
      higherGonality ℚ (PointlessConicModel.FunctionField ℚ) 2 = 2 ∧
      ¬ StrictMono (higherGonality ℚ (PointlessConicModel.FunctionField ℚ)) := by
  obtain ⟨hF, hex, hg, hgon, -⟩ := PointlessConicModel.rat_witness
  have h0 : higherGonality ℚ (PointlessConicModel.FunctionField ℚ) 0 = 0 :=
    higherGonality_zero hF hex
  have h1 : higherGonality ℚ (PointlessConicModel.FunctionField ℚ) 1 = 2 :=
    (higherGonality_one hF hex).trans hgon
  have h2_le : higherGonality ℚ (PointlessConicModel.FunctionField ℚ) 2 ≤ 2 :=
    higherGonality_two_le_two_of_genus_eq_zero hF hex hg
  have h2_ge : 2 ≤ higherGonality ℚ (PointlessConicModel.FunctionField ℚ) 2 := by
    rw [← h1]
    exact higherGonality_monotone hF (by omega)
  have h2 : higherGonality ℚ (PointlessConicModel.FunctionField ℚ) 2 = 2 := le_antisymm h2_le h2_ge
  refine ⟨h0, h1, h2, fun hstrict ↦ ?_⟩
  have hlt := hstrict (by omega : 1 < 2)
  omega

/-- **Sharpness of the finite-field rational-place gonality bound**: `RatFunc (ZMod 2)` has
`3 = (2 + 1) * 1` rational places over `ZMod 2`, attaining equality in
`natCard_place_degree_eq_one_le_card_add_one_mul_gonality`. -/
theorem natCard_place_degree_eq_one_ratFunc_zmod_two :
    Nat.card {P : Place (ZMod 2) (_root_.RatFunc (ZMod 2)) // P.degree = 1} =
      (Nat.card (ZMod 2) + 1) * gonality (ZMod 2) (_root_.RatFunc (ZMod 2)) := by
  rw [Nat.card_congr (Place.ratFuncDegreeOneEquiv (ZMod 2)).symm, gonality_ratFunc, mul_one,
    Nat.card_eq_fintype_card, Fintype.card_option, Nat.card_eq_fintype_card]

example : higherGonality (ZMod 2) (_root_.RatFunc (ZMod 2)) 2 = 2 :=
  higherGonality_ratFunc (ZMod 2) 2

example : {P : Place (ZMod 2) (_root_.RatFunc (ZMod 2)) | P.degree = 1}.Finite :=
  Place.finite_setOf_degree_eq (IsFunctionField.ratFunc (ZMod 2)) 1

end Examples

end FunctionField
