/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Expand
public import PaperLib.RingTheory.PowerSeries.NaturalBoundary
public import TauCeti.FieldTheory.RatFunc.PowerTower
public import TauCeti.RingTheory.LaurentSeries.Ramified
public import TauCeti.RingTheory.LaurentSeries.RatFunc

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Subfield Descent, Modular Obstruction, and Expansion Invariants for Power Series

This module develops rationality descent along field extensions, denominator clearing and modular
reduction criteria for formal power series, and invariants of the substitution endomorphism
`X ↦ X ^ d` on rational functions and formal Laurent series:

1. **Subfield descent and modular obstruction for rational series**:
   * `PowerSeries.IsRational.of_map` and `PowerSeries.isRational_map_iff`: for any field
     homomorphism `ι : K →+* L`, a formal power series `f : K⟦X⟧` is rational over `K` if and only
     if `f.map ι : L⟦X⟧` is rational over `L`, proved via stabilization of shifted Hankel-type
     linear maps and left-invertibility over `K`.
   * `LaurentSeries.mem_range_ratFunc_map_iff`: subfield descent for `RatFunc` inside
     `LaurentSeries`.
   * `PowerSeries.IsRational.of_map_rat` and `PowerSeries.IsRational.map_zmod_of_map_rat`: clearing
     denominators from `ℚ` to `ℤ` and reducing modulo any prime `p`.
   * `PowerSeries.IsRational.exists_coprime_of_quadratic`: coprime polynomial fraction and divisor
     obstruction for rational solutions to quadratic equations `A f ^ 2 + B f + D = 0`.

2. **Expansion on `RatFunc`, constant-fixed series, and algebraic closedness of constants**:
   * `RatFunc.expand_def` and `RatFunc.expand_injective`: explicit fraction unfolding and
     injectivity for the upstream substitution endomorphism `RatFunc.expand` (from
     `TauCeti.FieldTheory.RatFunc.PowerTower`), which intertwines `LaurentSeries.expand` via
     `TauCeti.LaurentSeries.expand_algebraMap_ratFunc`.
   * `LaurentSeries.exists_eq_algebraMap_of_expand_eq` and `RatFunc.exists_eq_C_of_expand_eq`:
     when `2 ≤ d`, the only Laurent series or rational functions fixed by `X ↦ X ^ d` are
     constants.
   * `LaurentSeries.exists_eq_algebraMap_of_isAlgebraic`: any Laurent series in `L⸨X⸩` algebraic
     over the coefficient field `L` already belongs to `L`.

3. **Explicit positive and negative rationality witnesses**:
   * Positive witness: `PowerSeries.isRational_geomSeries_rat`, showing `(1 - X : ℚ⟦X⟧)⁻¹` is
     rational.
   * Negative witness: `PowerSeries.lacunaryTwoSeries := ∑ k ≥ 0, X ^ (2 ^ k)` over `ℤ` satisfies
     `F(X ^ 2) = F(X) - X` (`PowerSeries.expand_lacunaryTwoSeries`) and fails to be rational over
     `ℚ` (`PowerSeries.not_isRational_map_lacunaryTwoSeries_rat`) via mod-`2` reduction and the
     quadratic degree obstruction over `ZMod 2`.

## Main declarations

* `PowerSeries.IsRational.of_map`, `PowerSeries.isRational_map_iff`,
  `LaurentSeries.mem_range_ratFunc_map_iff`
* `PowerSeries.IsRational.of_map_rat`, `PowerSeries.IsRational.map_zmod_of_map_rat`,
  `PowerSeries.IsRational.exists_coprime_of_quadratic`
* `RatFunc.expand_def`, `RatFunc.expand_injective`
* `LaurentSeries.exists_eq_algebraMap_of_expand_eq`, `RatFunc.exists_eq_C_of_expand_eq`,
  `LaurentSeries.exists_eq_algebraMap_of_isAlgebraic`
* `PowerSeries.isRational_geomSeries_rat`, `PowerSeries.lacunaryTwoSeries`,
  `PowerSeries.lacunaryTwoSeries_def`, `PowerSeries.coeff_lacunaryTwoSeries`,
  `PowerSeries.expand_lacunaryTwoSeries`, `PowerSeries.not_isRational_map_lacunaryTwoSeries_rat`

## References

* Bartosz Sobolewski, Maciej Ulas, *Solutions of certain meta-Fibonacci recurrences*,
  arXiv:2204.04011 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial PowerSeries LaurentSeries RatFunc

private theorem coeff_sum_monomial {R : Type*} [CommRing R] (s : Finset ℕ) (g : ℕ → R) (n : ℕ) :
    (∑ i ∈ s, Polynomial.monomial i (g i)).coeff n = if n ∈ s then g n else 0 := by
  classical
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply]
  split_ifs with hn
  · rw [Finset.sum_eq_single n]
    · simp
    · intro i _ hin
      simp [hin.symm]
    · intro h
      exact absurd hn h
  · refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp only [ite_eq_right_iff]
    rintro rfl
    exact absurd hi hn

/-! ### Part 1: Subfield descent and modular obstruction for rational power series -/

namespace PowerSeries

section SubfieldDescent

private noncomputable def polyOfVec {R : Type*} [CommRing R] (d : ℕ) (c : Fin (d + 1) → R) :
    R[X] :=
  ∑ j : Fin (d + 1), Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)

private theorem coeff_polyOfVec {R : Type*} [CommRing R] {d : ℕ} (c : Fin (d + 1) → R)
    (j : Fin (d + 1)) : (polyOfVec d c).coeff (j : ℕ) = c j := by
  classical
  simp only [polyOfVec, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j (fun k _ hkj ↦ ite_eq_right_iff.mpr fun h ↦
    absurd (Fin.ext h.symm) hkj) (fun h ↦ absurd (Finset.mem_univ j) h)]
  simp

private theorem polyOfVec_eq_self {R : Type*} [CommRing R] {d : ℕ} {p : R[X]}
    (hp : p.natDegree ≤ d) : polyOfVec d (fun j : Fin (d + 1) ↦ p.coeff (j : ℕ)) = p := by
  ext n
  by_cases hn : n < d + 1
  · exact coeff_polyOfVec (fun k : Fin (d + 1) ↦ p.coeff (k : ℕ)) ⟨n, hn⟩
  · simp only [polyOfVec, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp only [ite_eq_right_iff]
    rintro rfl
    exact absurd k.isLt hn

private theorem coe_polyOfVec {R : Type*} [CommRing R] {d : ℕ} (c : Fin (d + 1) → R) :
    ((polyOfVec d c : R[X]) : R⟦X⟧) =
      ∑ j : Fin (d + 1),
        (Polynomial.C (c j) : R⟦X⟧) * ((Polynomial.X ^ (j : ℕ) : R[X]) : R⟦X⟧) := by
  ext n
  rw [Polynomial.coeff_coe, polyOfVec, Polynomial.finsetSum_coeff, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by rw [← Polynomial.coe_mul, Polynomial.coeff_coe]

private noncomputable def shiftMulLin {K : Type*} [Field K] (f : K⟦X⟧) (d M : ℕ) :
    (Fin (d + 1) → K) →ₗ[K] (Fin M → K) where
  toFun c i := (((polyOfVec d c : K[X]) : K⟦X⟧) * f).coeff (d + 1 + i)
  map_add' c₁ c₂ := by
    ext i
    simp only [polyOfVec, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib,
      Polynomial.coe_add, map_add]
  map_smul' a c := by
    ext i
    have hsm : polyOfVec d (a • c) = Polynomial.C a * polyOfVec d c := by
      simp only [polyOfVec, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]
    simp only [hsm, Polynomial.coe_mul, Polynomial.coe_C, mul_assoc, coeff_C_mul,
      Pi.smul_apply, smul_eq_mul, RingHom.id_apply]

private theorem ker_shiftMulLin_antitone {K : Type*} [Field K] (f : K⟦X⟧) (d : ℕ)
    {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) :
    LinearMap.ker (shiftMulLin f d M₂) ≤ LinearMap.ker (shiftMulLin f d M₁) := by
  intro c hc
  rw [LinearMap.mem_ker] at hc ⊢
  ext i
  exact congrFun hc ⟨i, lt_of_lt_of_le i.isLt hM⟩

/-- **Subfield descent for rational power series.** If `ι : K →+* L` is a field homomorphism and
the coefficientwise image `f.map ι : L⟦X⟧` is rational over `L`, then `f` is already rational
over `K`. -/
theorem IsRational.of_map {K L : Type*} [Field K] [Field L] (ι : K →+* L) {f : K⟦X⟧}
    (hf : (f.map ι).IsRational) : f.IsRational := by
  classical
  obtain ⟨p₀, q₀, hq₀, hmul₀⟩ := isRational_def.mp hf
  let d : ℕ := max q₀.natDegree p₀.natDegree
  have hqd : q₀.natDegree ≤ d := le_max_left _ _
  have hpd : p₀.natDegree ≤ d := le_max_right _ _
  let S : Set ℕ := Set.range fun M : ℕ ↦ Module.finrank K (LinearMap.ker (shiftMulLin f d M))
  have hS_ne : S.Nonempty := Set.range_nonempty _
  obtain ⟨M₀, hM₀⟩ := Nat.sInf_mem hS_ne
  dsimp only at hM₀
  have hker_stable : ∀ M : ℕ, M₀ ≤ M →
      LinearMap.ker (shiftMulLin f d M) = LinearMap.ker (shiftMulLin f d M₀) := fun M hM ↦
    Submodule.eq_of_le_of_finrank_le (ker_shiftMulLin_antitone f d hM)
      (hM₀ ▸ Nat.sInf_le ⟨M, rfl⟩)
  by_cases hker : LinearMap.ker (shiftMulLin f d M₀) = ⊥
  · exfalso
    obtain ⟨S_lin, hS_lin⟩ := (shiftMulLin f d M₀).exists_leftInverse_of_injective hker
    let A : Matrix (Fin M₀) (Fin (d + 1)) K := LinearMap.toMatrix' (shiftMulLin f d M₀)
    let B : Matrix (Fin (d + 1)) (Fin M₀) K := LinearMap.toMatrix' S_lin
    have hBA_L : B.map ι * A.map ι = 1 := by
      rw [← Matrix.map_mul, ← LinearMap.toMatrix'_comp, hS_lin, LinearMap.toMatrix'_id,
        Matrix.map_one ι (map_zero ι) (map_one ι)]
    let c₀ : Fin (d + 1) → L := fun j ↦ q₀.coeff (j : ℕ)
    have hmul_vec : (A.map ι).mulVec c₀ = 0 := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
      have hmap_coeff (j : Fin (d + 1)) :
          ι (A i j) = (((Polynomial.X ^ (j : ℕ) : L[X]) : L⟦X⟧) * f.map ι).coeff (d + 1 + i) := by
        have hpv : polyOfVec d (Pi.single j (1 : K)) = Polynomial.X ^ (j : ℕ) := by
          simp only [polyOfVec]
          rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Pi.single_eq_of_ne hkj])
            (fun h ↦ absurd (Finset.mem_univ j) h), Pi.single_eq_same, map_one, one_mul]
        have hAij : A i j = (((Polynomial.X ^ (j : ℕ) : K[X]) : K⟦X⟧) * f).coeff (d + 1 + i) := by
          simp only [A, LinearMap.toMatrix'_apply, shiftMulLin, LinearMap.coe_mk, AddHom.coe_mk,
            hpv]
        rw [hAij, ← PowerSeries.coeff_map ι, map_mul]
        congr 1; simp
      simp_rw [hmap_coeff]
      have hq₀_eq : (q₀ : L⟦X⟧) = ∑ j : Fin (d + 1),
          (Polynomial.C (c₀ j) : L⟦X⟧) * ((Polynomial.X ^ (j : ℕ) : L[X]) : L⟦X⟧) := by
        conv_lhs => rw [← polyOfVec_eq_self hqd]
        exact coe_polyOfVec c₀
      have hsum : (∑ j : Fin (d + 1),
          (((Polynomial.X ^ (j : ℕ) : L[X]) : L⟦X⟧) * f.map ι).coeff (d + 1 + i) * c₀ j) =
          ((q₀ : L⟦X⟧) * f.map ι).coeff (d + 1 + i) := by
        rw [hq₀_eq, Finset.sum_mul, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_assoc, Polynomial.coe_C, coeff_C_mul, mul_comm]
      rw [hsum, hmul₀, Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    have hc₀_zero : c₀ = 0 := by
      calc c₀ = (B.map ι * A.map ι).mulVec c₀ := by rw [hBA_L, Matrix.one_mulVec]
        _ = (B.map ι).mulVec ((A.map ι).mulVec c₀) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hmul_vec, Matrix.mulVec_zero]
    apply hq₀
    rw [← polyOfVec_eq_self hqd, show (fun j : Fin (d + 1) ↦ q₀.coeff (j : ℕ)) = 0 from hc₀_zero]
    simp [polyOfVec]
  · obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    let q : K[X] := polyOfVec d c
    have hq_ne : q ≠ 0 := fun hq0 ↦ hc_ne <| funext fun j ↦ by
      have := congrArg (fun p : K[X] ↦ p.coeff (j : ℕ)) hq0
      rwa [coeff_polyOfVec, Polynomial.coeff_zero] at this
    have hcoeff_zero (n : ℕ) : (((q : K[X]) : K⟦X⟧) * f).coeff (d + 1 + n) = 0 := by
      have hmem : c ∈ LinearMap.ker (shiftMulLin f d (max M₀ (n + 1))) :=
        (hker_stable _ (le_max_left _ _)).symm ▸ hc_mem
      exact congrFun ((LinearMap.mem_ker).mp hmem) ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n)
        (le_max_right _ _)⟩
    let p : K[X] := ∑ k ∈ Finset.range (d + 1),
      Polynomial.monomial k ((((q : K[X]) : K⟦X⟧) * f).coeff k)
    refine isRational_def.mpr ⟨p, q, hq_ne, ?_⟩
    ext n
    rw [Polynomial.coeff_coe, coeff_sum_monomial]
    split_ifs with hn
    · rfl
    · rw [Finset.mem_range] at hn
      rw [show n = d + 1 + (n - (d + 1)) by omega, hcoeff_zero]

/-- **Subfield invariance of rationality for power series.** For any field homomorphism
`ι : K →+* L`, `f : K⟦X⟧` is rational over `K` if and only if `f.map ι` is rational over `L`. -/
theorem isRational_map_iff {K L : Type*} [Field K] [Field L] (ι : K →+* L) (f : K⟦X⟧) :
    (f.map ι).IsRational ↔ f.IsRational :=
  ⟨IsRational.of_map ι, fun hf ↦ hf.map ι⟩

end SubfieldDescent

end PowerSeries

namespace LaurentSeries

open HahnSeries

private theorem mapRingHom_ratFunc_mem {K L : Type*} [Field K] [Field L] (ι : K →+* L)
    (r : RatFunc K) :
    mapRingHom ι (algebraMap (RatFunc K) K⸨X⸩ r) ∈ Set.range (algebraMap (RatFunc L) L⸨X⸩) := by
  induction r using RatFunc.induction_on with
  | f p q _ =>
    refine ⟨algebraMap L[X] (RatFunc L) (p.map ι) / algebraMap L[X] (RatFunc L) (q.map ι), ?_⟩
    rw [RatFunc.algebraMap_apply_div, RatFunc.algebraMap_apply_div, map_div₀]
    have hmap_poly (s : K[X]) :
        mapRingHom ι (algebraMap K[X] K⸨X⸩ s) = algebraMap L[X] L⸨X⸩ (s.map ι) := by
      change mapRingHom ι ((s : K⟦X⟧) : K⸨X⸩) = (((s.map ι : L[X]) : L⟦X⟧) : L⸨X⸩)
      rw [mapRingHom_apply, HahnSeries.map_ofPowerSeries]
      simp
    rw [hmap_poly p, hmap_poly q]

/-- **Subfield descent for rational Laurent series.** A Laurent series `f : K⸨X⸩` belongs to
`RatFunc K` if and only if its coefficientwise image `HahnSeries.mapRingHom ι f` along a field
homomorphism `ι : K →+* L` belongs to `RatFunc L`. -/
theorem mem_range_ratFunc_map_iff {K L : Type*} [Field K] [Field L] (ι : K →+* L) (f : K⸨X⸩) :
    mapRingHom ι f ∈ Set.range (algebraMap (RatFunc L) L⸨X⸩) ↔
      f ∈ Set.range (algebraMap (RatFunc K) K⸨X⸩) := by
  constructor
  · rintro ⟨r, hr⟩
    have hpart_mem :
        ((f.powerSeriesPart.map ι : L⟦X⟧) : L⸨X⸩) ∈ Set.range (algebraMap (RatFunc L) L⸨X⸩) := by
      have h1 : ((f.powerSeriesPart.map ι : L⟦X⟧) : L⸨X⸩) =
          mapRingHom ι (single (-f.order) 1 * f) := by
        rw [← ofPowerSeries_powerSeriesPart f, mapRingHom_apply, HahnSeries.map_ofPowerSeries]
      have hsingle : mapRingHom ι (single (-f.order) (1 : K)) = single (-f.order) (1 : L) := by
        ext n; simp [coeff_single]
      rw [h1, map_mul, hsingle, RatFunc.single_zpow (-f.order), ← RatFunc.coe_X, ← map_zpow₀,
        ← hr]
      exact ⟨RatFunc.X ^ (-f.order) * r, by rw [map_mul, map_zpow₀]⟩
    have hrat_K : f.powerSeriesPart.IsRational :=
      (PowerSeries.isRational_map_iff ι _).mp
        (PowerSeries.isRational_iff_mem_range_ratFunc.mpr hpart_mem)
    obtain ⟨r₀, hr₀⟩ := PowerSeries.isRational_iff_mem_range_ratFunc.mp hrat_K
    dsimp only at hr₀
    refine ⟨RatFunc.X ^ f.order * r₀, ?_⟩
    rw [map_mul, map_zpow₀]
    change algebraMap (RatFunc K) K⸨X⸩ RatFunc.X ^ f.order * algebraMap (RatFunc K) K⸨X⸩ r₀ = f
    rw [hr₀, RatFunc.coe_X, ← RatFunc.single_zpow, single_order_mul_powerSeriesPart]
  · rintro ⟨r, rfl⟩
    exact mapRingHom_ratFunc_mem ι r

end LaurentSeries

namespace PowerSeries

section ModularObstruction

/-- Clearing denominators from `ℚ` to `ℤ`: if `f : ℤ⟦X⟧` becomes rational after mapping
coefficients to `ℚ`, then `f` is already rational over `ℤ`. -/
theorem IsRational.of_map_rat {f : ℤ⟦X⟧}
    (hf : (f.map (Int.castRingHom ℚ)).IsRational) : f.IsRational := by
  classical
  obtain ⟨p, q, hq, hmul⟩ := isRational_def.mp hf
  let D : ℕ := (∏ i ∈ p.support, (p.coeff i).den) * (∏ j ∈ q.support, (q.coeff j).den)
  have hD_pos : 0 < D := Nat.mul_pos (Finset.prod_pos fun i _ ↦ (p.coeff i).pos)
    (Finset.prod_pos fun j _ ↦ (q.coeff j).pos)
  let clearDen (r : ℚ[X]) : ℤ[X] :=
    ∑ i ∈ r.support, Polynomial.monomial i (((D / (r.coeff i).den : ℕ) : ℤ) * (r.coeff i).num)
  have hclear (r : ℚ[X]) (hr : ∀ i ∈ r.support, (r.coeff i).den ∣ D) :
      (clearDen r).map (Int.castRingHom ℚ) = Polynomial.C (D : ℚ) * r := by
    ext n
    simp only [clearDen, Polynomial.map_sum, Polynomial.map_monomial, eq_intCast,
      coeff_sum_monomial, Polynomial.coeff_C_mul]
    split_ifs with hn
    · simp only [Int.cast_mul, Int.cast_natCast]
      rw [Nat.cast_div (hr n hn) (Nat.cast_ne_zero.mpr (r.coeff n).den_nz),
        div_mul_eq_mul_div, mul_div_assoc, Rat.num_div_den]
    · rw [Polynomial.notMem_support_iff.mp hn, mul_zero]
  have hp_dvd : ∀ i ∈ p.support, (p.coeff i).den ∣ D := fun i hi ↦
    dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ hi) _
  have hq_dvd : ∀ j ∈ q.support, (q.coeff j).den ∣ D := fun j hj ↦
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hj) _
  have hqZ_ne : clearDen q ≠ 0 := fun h0 ↦ by
    have hC := hclear q hq_dvd
    rw [h0, Polynomial.map_zero] at hC
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr hD_pos.ne')) hq hC.symm
  refine isRational_def.mpr ⟨clearDen p, clearDen q, hqZ_ne, ?_⟩
  apply PowerSeries.map_injective (Int.castRingHom ℚ) Int.cast_injective
  rw [map_mul, show PowerSeries.map (Int.castRingHom ℚ) (clearDen q : ℤ⟦X⟧) =
      (((clearDen q).map (Int.castRingHom ℚ) : ℚ[X]) : ℚ⟦X⟧) by simp,
    show PowerSeries.map (Int.castRingHom ℚ) (clearDen p : ℤ⟦X⟧) =
      (((clearDen p).map (Int.castRingHom ℚ) : ℚ[X]) : ℚ⟦X⟧) by simp,
    hclear p hp_dvd, hclear q hq_dvd, Polynomial.coe_mul, Polynomial.coe_C, mul_assoc, hmul,
    Polynomial.coe_mul, Polynomial.coe_C]

private theorem poly_eq_C_mul_of_coeff_dvd (c : ℤ) (r : ℤ[X]) (hr : ∀ j : ℕ, c ∣ r.coeff j) :
    ∃ r' : ℤ[X], r = Polynomial.C c * r' := by
  refine ⟨∑ j ∈ r.support, Polynomial.monomial j (r.coeff j / c), ?_⟩
  ext j
  rw [Polynomial.coeff_C_mul, coeff_sum_monomial]
  split_ifs with hj
  · exact (Int.mul_ediv_cancel' (hr j)).symm
  · rw [Polynomial.notMem_support_iff.mp hj, mul_zero]

private theorem IsRational.map_zmod_of_int {f : ℤ⟦X⟧} (hf : f.IsRational) (p : ℕ)
    [Fact p.Prime] : (f.map (Int.castRingHom (ZMod p))).IsRational := by
  have hp : p.Prime := Fact.out
  obtain ⟨p₀, q₀, hq₀, hmul₀⟩ := isRational_def.mp hf
  have aux : ∀ n : ℕ, ∀ p₁ q₁ : ℤ[X], q₁ ≠ 0 → q₁.leadingCoeff.natAbs = n →
      (q₁ : ℤ⟦X⟧) * f = (p₁ : ℤ⟦X⟧) → (f.map (Int.castRingHom (ZMod p))).IsRational := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro p₁ q₁ hq₁ hnat hmul₁
      by_cases hdvd : ∀ j : ℕ, (p : ℤ) ∣ q₁.coeff j
      · obtain ⟨q₂, rfl⟩ := poly_eq_C_mul_of_coeff_dvd (p : ℤ) q₁ hdvd
        have hp₁_dvd (j : ℕ) : (p : ℤ) ∣ p₁.coeff j := by
          have hc := congrArg (PowerSeries.coeff j) hmul₁
          rw [Polynomial.coe_mul, Polynomial.coe_C, mul_assoc, PowerSeries.coeff_C_mul,
            Polynomial.coeff_coe] at hc
          exact ⟨_, hc.symm⟩
        obtain ⟨p₂, rfl⟩ := poly_eq_C_mul_of_coeff_dvd (p : ℤ) p₁ hp₁_dvd
        have hq₂ : q₂ ≠ 0 := fun h0 ↦ hq₁ (by rw [h0, mul_zero])
        have hCp : (Polynomial.C (p : ℤ) : ℤ⟦X⟧) ≠ 0 := fun h0 ↦ by
          have h0' := congrArg constantCoeff h0
          simp only [Polynomial.coe_C, constantCoeff_C, map_zero] at h0'
          exact hp.ne_zero (by omega)
        have hmul₂ : (q₂ : ℤ⟦X⟧) * f = (p₂ : ℤ⟦X⟧) := by
          apply mul_left_cancel₀ hCp
          rw [← mul_assoc, ← Polynomial.coe_mul, hmul₁, Polynomial.coe_mul]
        have hnat_lt : q₂.leadingCoeff.natAbs < n := by
          rw [← hnat, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
            Int.natAbs_mul, Int.natAbs_natCast]
          exact lt_mul_of_one_lt_left
            (Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hq₂)) hp.one_lt
        exact ih q₂.leadingCoeff.natAbs hnat_lt p₂ q₂ hq₂ rfl hmul₂
      · push Not at hdvd
        obtain ⟨j, hj⟩ := hdvd
        have hq_mod : q₁.map (Int.castRingHom (ZMod p)) ≠ 0 := fun h0 ↦ by
          have hcj := congrArg (fun r : (ZMod p)[X] ↦ r.coeff j) h0
          rw [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast,
            ZMod.intCast_zmod_eq_zero_iff_dvd] at hcj
          exact hj hcj
        refine isRational_def.mpr ⟨p₁.map (Int.castRingHom (ZMod p)),
          q₁.map (Int.castRingHom (ZMod p)), hq_mod, ?_⟩
        have h := congrArg (PowerSeries.map (Int.castRingHom (ZMod p))) hmul₁
        rw [map_mul] at h
        simpa [Polynomial.coe_mapRingHom] using h
  exact aux q₀.leadingCoeff.natAbs p₀ q₀ hq₀ rfl hmul₀

/-- **Modular reduction of rationality.** If `f : ℤ⟦X⟧` becomes rational after mapping
coefficients to `ℚ`, then its reduction modulo any prime `p` is rational over `ZMod p`. -/
theorem IsRational.map_zmod_of_map_rat {f : ℤ⟦X⟧}
    (hf : (f.map (Int.castRingHom ℚ)).IsRational) (p : ℕ) [Fact p.Prime] :
    (f.map (Int.castRingHom (ZMod p))).IsRational :=
  (IsRational.of_map_rat hf).map_zmod_of_int p

/-- **Coprime quadratic obstruction for rational power series.** Over a field `K`, if a rational
power series `f : K⟦X⟧` satisfies `A f ^ 2 + B f + D = 0` with `A, B, D : K[X]`, then `f = P / Q`
for coprime polynomials `P, Q : K[X]` (`Q ≠ 0`) satisfying `A P ^ 2 + B P Q + D Q ^ 2 = 0`,
`Q ∣ A`, and `P ∣ D`. -/
theorem IsRational.exists_coprime_of_quadratic {K : Type*} [Field K] {f : K⟦X⟧}
    (hf : f.IsRational) {A B D : K[X]}
    (heq : (A : K⟦X⟧) * f ^ 2 + (B : K⟦X⟧) * f + (D : K⟦X⟧) = 0) :
    ∃ P Q : K[X], Q ≠ 0 ∧ IsCoprime P Q ∧ (Q : K⟦X⟧) * f = (P : K⟦X⟧) ∧
      A * P ^ 2 + B * P * Q + D * Q ^ 2 = 0 ∧ Q ∣ A ∧ P ∣ D := by
  classical
  obtain ⟨p, q, hq, hmul⟩ := isRational_def.mp hf
  let g := EuclideanDomain.gcd p q
  have hg_ne : g ≠ 0 := fun h0 ↦ hq (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right p q))
  obtain ⟨P, hP_eq⟩ := EuclideanDomain.gcd_dvd_left p q
  obtain ⟨Q, hQ_eq⟩ := EuclideanDomain.gcd_dvd_right p q
  have hQ : Q ≠ 0 := fun h0 ↦ hq (by rw [hQ_eq, h0, mul_zero])
  have hcop : IsCoprime P Q := ⟨EuclideanDomain.gcdA p q, EuclideanDomain.gcdB p q,
    mul_left_cancel₀ hg_ne <| by
      calc g * (EuclideanDomain.gcdA p q * P + EuclideanDomain.gcdB p q * Q)
          = (g * P) * EuclideanDomain.gcdA p q + (g * Q) * EuclideanDomain.gcdB p q := by ring
        _ = p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q := by
            rw [← hP_eq, ← hQ_eq]
        _ = g := (EuclideanDomain.gcd_eq_gcd_ab p q).symm
        _ = g * 1 := (mul_one g).symm⟩
  have hmul_Qf : (Q : K⟦X⟧) * f = (P : K⟦X⟧) := by
    have hg_ps : (g : K⟦X⟧) ≠ 0 := fun h0 ↦ hg_ne (Polynomial.coe_injective K (by simpa using h0))
    apply mul_left_cancel₀ hg_ps
    rw [← mul_assoc, ← Polynomial.coe_mul, ← hQ_eq, hmul, ← Polynomial.coe_mul, ← hP_eq]
  have hpoly_zero : A * P ^ 2 + B * P * Q + D * Q ^ 2 = 0 := by
    apply Polynomial.coe_injective K
    push_cast
    calc (A : K⟦X⟧) * (P : K⟦X⟧) ^ 2 + (B : K⟦X⟧) * (P : K⟦X⟧) * (Q : K⟦X⟧) +
          (D : K⟦X⟧) * (Q : K⟦X⟧) ^ 2
        = (Q : K⟦X⟧) ^ 2 * ((A : K⟦X⟧) * f ^ 2 + (B : K⟦X⟧) * f + (D : K⟦X⟧)) := by
            rw [← hmul_Qf]; ring
      _ = ((0 : K[X]) : K⟦X⟧) := by simp [heq]
  have hQ_dvd_AP2 : Q ∣ A * P ^ 2 := ⟨-(B * P + D * Q), by linear_combination hpoly_zero⟩
  have hP_dvd_DQ2 : P ∣ D * Q ^ 2 := ⟨-(A * P + B * Q), by linear_combination hpoly_zero⟩
  exact ⟨P, Q, hQ, hcop, hmul_Qf, hpoly_zero,
    hcop.pow_left.symm.dvd_of_dvd_mul_right hQ_dvd_AP2,
    hcop.pow_right.dvd_of_dvd_mul_right hP_dvd_DQ2⟩

end ModularObstruction

end PowerSeries

/-! ### Part 2: Expansion on `RatFunc`, constant-fixed lemma, and algebraic closedness -/

namespace RatFunc

section Expand

/-- Explicit fraction unfolding of `RatFunc.expand`. -/
theorem expand_def {K : Type*} [Field K] (d : ℕ+) (r : RatFunc K) :
    expand K d r =
      algebraMap K[X] (RatFunc K) (r.num.comp (Polynomial.X ^ (d : ℕ))) /
        algebraMap K[X] (RatFunc K) (r.denom.comp (Polynomial.X ^ (d : ℕ))) := by
  conv_lhs => rw [← RatFunc.num_div_denom r]
  rw [map_div₀, expand_algebraMap, expand_algebraMap]

/-- `RatFunc.expand` is injective. -/
theorem expand_injective {K : Type*} [CommRing K] [IsDomain K] (d : ℕ+) :
    Function.Injective (expand K d) :=
  RingHom.injective (expand K d).toRingHom

end Expand

end RatFunc

namespace LaurentSeries

open HahnSeries

/-- **Constant-fixed lemma for Laurent series.** If `2 ≤ (d : ℕ)` and `f : K⸨X⸩` satisfies
`LaurentSeries.expand K d f = f`, then `f = algebraMap K K⸨X⸩ c` for some `c : K`. -/
theorem exists_eq_algebraMap_of_expand_eq {K : Type*} [Field K] {d : ℕ+} (hd : 2 ≤ (d : ℕ))
    {f : K⸨X⸩} (hf : LaurentSeries.expand K d f = f) :
    ∃ c : K, f = algebraMap K K⸨X⸩ c := by
  have hord0 : ∀ g : K⸨X⸩, LaurentSeries.expand K d g = g → g.order = 0 := by
    intro g hg
    have h := congrArg HahnSeries.order hg
    rw [LaurentSeries.order_expand] at h
    have hsub : ((d : ℤ) - 1) * g.order = 0 := by linear_combination h
    have hd1 : (d : ℤ) - 1 ≠ 0 := by omega
    exact (mul_eq_zero.mp hsub).resolve_left hd1
  let c : K := f.coeff 0
  let f' : K⸨X⸩ := f - algebraMap K K⸨X⸩ c
  have hf'_exp : LaurentSeries.expand K d f' = f' := by
    simp only [f', map_sub, AlgHom.commutes, hf]
  have hf'_zero : f' = 0 := by
    by_contra hf'0
    have hcoeff0 : f'.coeff 0 = 0 := by
      have hc : (algebraMap K K⸨X⸩ c).coeff 0 = c := by
        rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C,
          HahnSeries.C_apply, coeff_single_same]
      simp [f', hc, c]
    have hnz : f'.coeff f'.order ≠ 0 := coeff_order_eq_zero.not.mpr hf'0
    rw [hord0 f' hf'_exp] at hnz
    exact hnz hcoeff0
  exact ⟨c, sub_eq_zero.mp hf'_zero⟩

end LaurentSeries

namespace RatFunc

/-- **Constant-fixed lemma for rational functions.** If `2 ≤ (d : ℕ)` and `r : RatFunc K`
satisfies `RatFunc.expand K d r = r`, then `r = RatFunc.C c` for some `c : K`. -/
theorem exists_eq_C_of_expand_eq {K : Type*} [Field K] {d : ℕ+} (hd : 2 ≤ (d : ℕ))
    {r : RatFunc K} (hr : RatFunc.expand K d r = r) :
    ∃ c : K, r = RatFunc.C c := by
  have hexp : LaurentSeries.expand K d (algebraMap (RatFunc K) K⸨X⸩ r) =
      algebraMap (RatFunc K) K⸨X⸩ r := by
    rw [TauCeti.LaurentSeries.expand_algebraMap_ratFunc, hr]
  obtain ⟨c, hc⟩ := LaurentSeries.exists_eq_algebraMap_of_expand_eq hd hexp
  refine ⟨c, (RingHom.injective (algebraMap (RatFunc K) K⸨X⸩)) ?_⟩
  rw [hc, ← RatFunc.algebraMap_C, ← IsScalarTower.algebraMap_apply K[X] (RatFunc K) K⸨X⸩,
    HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq]
  change ((PowerSeries.C c : K⟦X⟧) : K⸨X⸩) = ((Polynomial.C c : K[X]) : K⟦X⟧)
  rw [Polynomial.coe_C]

end RatFunc

namespace LaurentSeries

open HahnSeries
open scoped WithZero

/-- **Closedness of constants inside `L⸨X⸩`.** Over any field `L`, every Laurent series
`g : L⸨X⸩` that is algebraic over `L` already belongs to `L`. -/
theorem exists_eq_algebraMap_of_isAlgebraic {L : Type*} [Field L] {g : L⸨X⸩}
    (hg : IsAlgebraic L g) : ∃ c : L, g = algebraMap L L⸨X⸩ c := by
  obtain ⟨M, hM_ne, hM_eval⟩ := hg
  have hnonneg : ∀ n : ℤ, n < 0 → g.coeff n = 0 := by
    by_contra hneg
    push Not at hneg
    obtain ⟨n₀, hn₀_lt, hn₀_ne⟩ := hneg
    have hg0 : g ≠ 0 := fun h0 ↦ hn₀_ne (by simp [h0])
    have hord_neg : g.order < 0 := lt_of_le_of_lt (order_le_of_coeff_ne_zero hn₀_ne) hn₀_lt
    have hv_gt : (1 : ℤᵐ⁰) < Valued.v g := by
      rw [TauCeti.LaurentSeries.valuation_eq_exp_neg_order hg0, ← WithZero.exp_zero]
      exact WithZero.exp_lt_exp.mpr (by omega)
    let m : ℕ := M.natDegree
    have hm_pos : 0 < m := by
      by_contra hm0
      have hm' : m = 0 := by omega
      have hc0 : M.coeff 0 ≠ 0 := by
        rw [← hm', ← Polynomial.leadingCoeff]; exact Polynomial.leadingCoeff_ne_zero.mpr hM_ne
      rw [Polynomial.eq_C_of_natDegree_eq_zero hm', Polynomial.aeval_C] at hM_eval
      exact hc0 ((RingHom.injective (algebraMap L L⸨X⸩)) (hM_eval.trans (map_zero _).symm))
    have hlead_term : algebraMap L L⸨X⸩ M.leadingCoeff * g ^ m =
        - ∑ j ∈ Finset.range m, algebraMap L L⸨X⸩ (M.coeff j) * g ^ j := by
      have hsum : Polynomial.aeval g M =
          ∑ j ∈ Finset.range (m + 1), algebraMap L L⸨X⸩ (M.coeff j) * g ^ j := by
        rw [Polynomial.aeval_eq_sum_range]; simp_rw [Algebra.smul_def]; rfl
      rw [Finset.sum_range_succ, Polynomial.coeff_natDegree] at hsum
      exact eq_neg_of_add_eq_zero_right (hsum ▸ hM_eval)
    have hval_const (a : L) (ha : a ≠ 0) : Valued.v (algebraMap L L⸨X⸩ a) = 1 := by
      rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq]
      exact TauCeti.LaurentSeries.valuation_coe_of_isUnit
        (PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [ha]))
    have hv_lhs : Valued.v (algebraMap L L⸨X⸩ M.leadingCoeff * g ^ m) = (Valued.v g) ^ m := by
      rw [map_mul, map_pow, hval_const _ (Polynomial.leadingCoeff_ne_zero.mpr hM_ne), one_mul]
    have hv_pos : (0 : ℤᵐ⁰) < (Valued.v g) ^ m := pow_pos (lt_trans one_pos hv_gt) m
    have hv_rhs : Valued.v (- ∑ j ∈ Finset.range m, algebraMap L L⸨X⸩ (M.coeff j) * g ^ j) <
        (Valued.v g) ^ m := by
      rw [Valuation.map_neg]
      refine Valuation.map_sum_lt' Valued.v hv_pos fun j hj ↦ ?_
      by_cases hcj : M.coeff j = 0
      · simp [hcj, hv_pos]
      · rw [map_mul, map_pow, hval_const _ hcj, one_mul]
        exact pow_lt_pow_right₀ hv_gt (Finset.mem_range.mp hj)
    exact hv_rhs.ne (hlead_term ▸ hv_lhs)
  obtain ⟨f, hf_eq⟩ := TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff.mpr hnonneg
  have hf_eval : Polynomial.aeval f M = 0 := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := L)
    have hmap : ((Polynomial.aeval f M : L⟦X⟧) : L⸨X⸩) = Polynomial.aeval g M := by
      rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range,
        Polynomial.eval₂_eq_sum_range, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, map_pow, hf_eq]
      congr 1
    rw [hmap, hM_eval, PowerSeries.coe_zero]
  let c₀ : L := PowerSeries.constantCoeff f
  let f' : L⟦X⟧ := f - PowerSeries.C c₀
  let M' : L[X] := M.comp (Polynomial.X + Polynomial.C c₀)
  have hM'_ne : M' ≠ 0 := fun h0 ↦ hM_ne <| by
    have hcomp : M'.comp (Polynomial.X - Polynomial.C c₀) = M := by
      simp [M', Polynomial.comp_assoc]
    rw [h0, Polynomial.zero_comp] at hcomp
    exact hcomp.symm
  have hf'_eval : Polynomial.aeval f' M' = 0 := by
    rw [Polynomial.aeval_comp, map_add, Polynomial.aeval_X, Polynomial.aeval_C,
      PowerSeries.algebraMap_eq, show f' + PowerSeries.C c₀ = f by simp [f'], hf_eval]
  obtain ⟨N, hM'_eq, hN_ndvd⟩ := M'.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hM'_ne 0
  rw [Polynomial.C_0, sub_zero] at hM'_eq hN_ndvd
  have hf'_mul : f' ^ M'.rootMultiplicity 0 * Polynomial.aeval f' N = 0 := by
    have h := congrArg (Polynomial.aeval f') hM'_eq
    rw [hf'_eval, map_mul, map_pow, Polynomial.aeval_X] at h
    exact h.symm
  have hf'_zero : f' = 0 := by
    rcases mul_eq_zero.mp hf'_mul with hr0 | hN0
    · by_contra hf'0; exact pow_ne_zero _ hf'0 hr0
    · exfalso
      have hcc := congrArg PowerSeries.constantCoeff hN0
      rw [map_zero, show PowerSeries.constantCoeff (Polynomial.aeval f' N) =
          N.eval (PowerSeries.constantCoeff f') by
        rw [Polynomial.aeval_eq_sum_range, map_sum, Polynomial.eval_eq_sum_range]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [Algebra.smul_def, map_mul, map_pow, PowerSeries.algebraMap_eq,
            PowerSeries.constantCoeff_C, mul_comm]] at hcc
      rw [show PowerSeries.constantCoeff f' = 0 by simp [f', c₀]] at hcc
      exact hN_ndvd (by simpa using Polynomial.dvd_iff_isRoot.mpr hcc)
  refine ⟨c₀, ?_⟩
  rw [← hf_eq, sub_eq_zero.mp hf'_zero, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq]

end LaurentSeries

/-! ### Part 3: Explicit positive and negative rationality witnesses -/

namespace PowerSeries

section Witnesses

/-- Positive witness: the rational geometric series `(1 - X : ℚ⟦X⟧)⁻¹` is rational. -/
theorem isRational_geomSeries_rat : ((1 - X : ℚ⟦X⟧)⁻¹).IsRational := by
  simpa using isRational_inv_one_sub_C_mul_X (1 : ℚ)

/-- Mahler's lacunary power series `∑ k ≥ 0, X ^ (2 ^ k)` over `ℤ`. -/
noncomputable def lacunaryTwoSeries : ℤ⟦X⟧ :=
  mk fun n : ℕ ↦ if ∃ k ≤ n, n = 2 ^ k then (1 : ℤ) else 0

/-- Definitional unfolding of `PowerSeries.lacunaryTwoSeries`. -/
theorem lacunaryTwoSeries_def :
    lacunaryTwoSeries = mk fun n : ℕ ↦ if ∃ k ≤ n, n = 2 ^ k then (1 : ℤ) else 0 := by
  unfold lacunaryTwoSeries
  rfl

/-- Coefficient characterization of `PowerSeries.lacunaryTwoSeries`. -/
@[simp]
theorem coeff_lacunaryTwoSeries (n : ℕ) :
    coeff n lacunaryTwoSeries = if ∃ k ≤ n, n = 2 ^ k then 1 else 0 := by
  rw [lacunaryTwoSeries_def, coeff_mk]

private theorem exists_le_two_pow_iff (n : ℕ) :
    (∃ k ≤ n, n = 2 ^ k) ↔ ∃ k : ℕ, n = 2 ^ k :=
  ⟨fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨k, hk ▸ (Nat.lt_two_pow_self (n := k)).le, hk⟩⟩

private theorem coeff_lacunaryTwoSeries_of_exists {n : ℕ} (h : ∃ k : ℕ, n = 2 ^ k) :
    coeff n lacunaryTwoSeries = 1 := by
  rw [coeff_lacunaryTwoSeries]
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd ((exists_le_two_pow_iff n).mpr h) hnot

private theorem coeff_lacunaryTwoSeries_of_not_exists {n : ℕ} (h : ¬ ∃ k : ℕ, n = 2 ^ k) :
    coeff n lacunaryTwoSeries = 0 := by
  rw [coeff_lacunaryTwoSeries]
  exact ite_eq_right_iff.mpr fun hex ↦ absurd ((exists_le_two_pow_iff n).mp hex) h

/-- Functional equation of `PowerSeries.lacunaryTwoSeries` under `X ↦ X ^ 2`. -/
theorem expand_lacunaryTwoSeries :
    PowerSeries.expand 2 (by decide : (2 : ℕ) ≠ 0) lacunaryTwoSeries = lacunaryTwoSeries - X := by
  ext n
  rw [coeff_expand, map_sub, coeff_X]
  rcases n with _ | _ | m
  · have h0 : ¬ ∃ k : ℕ, 0 = 2 ^ k := by
      rintro ⟨k, hk⟩
      exact (pow_pos (by decide : 0 < 2) k).ne' hk.symm
    simp [coeff_lacunaryTwoSeries_of_not_exists h0]
  · have h1 : ∃ k : ℕ, 1 = 2 ^ k := ⟨0, rfl⟩
    simp [coeff_lacunaryTwoSeries_of_exists h1]
  · have hX : (if m + 2 = 1 then (1 : ℤ) else 0) = 0 := by simp
    rw [hX, sub_zero]
    by_cases hpow : ∃ k : ℕ, m + 2 = 2 ^ k
    · rw [coeff_lacunaryTwoSeries_of_exists hpow]
      obtain ⟨k, hk⟩ := hpow
      cases k with
      | zero => omega
      | succ j =>
        have h2 : m + 2 = 2 * 2 ^ j := by rw [pow_succ'] at hk; exact hk
        have hdvd : 2 ∣ m + 2 := ⟨2 ^ j, h2⟩
        have hdiv : (m + 2) / 2 = 2 ^ j := by omega
        rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hdvd hnot, hdiv,
          coeff_lacunaryTwoSeries_of_exists ⟨j, rfl⟩]
    · rw [coeff_lacunaryTwoSeries_of_not_exists hpow]
      split_ifs with hdvd
      · obtain ⟨q, hq⟩ := hdvd
        have hdiv : (m + 2) / 2 = q := by omega
        rw [hdiv]
        refine coeff_lacunaryTwoSeries_of_not_exists ?_
        rintro ⟨j, rfl⟩
        exact hpow ⟨j + 1, by rw [pow_succ']; exact hq⟩
      · rfl

/-- `PowerSeries.lacunaryTwoSeries`, mapped to `ℚ⟦X⟧`, is not rational (proved by mod-`2`
reduction and the coprime quadratic obstruction over `ZMod 2`). -/
theorem not_isRational_map_lacunaryTwoSeries_rat :
    ¬ (lacunaryTwoSeries.map (Int.castRingHom ℚ)).IsRational := by
  intro hrat
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmod : (lacunaryTwoSeries.map (Int.castRingHom (ZMod 2))).IsRational :=
    IsRational.map_zmod_of_map_rat hrat 2
  let G : (ZMod 2)⟦X⟧ := lacunaryTwoSeries.map (Int.castRingHom (ZMod 2))
  have hG_exp : PowerSeries.expand 2 (by decide : (2 : ℕ) ≠ 0) G = G - X := by
    have h := congrArg (PowerSeries.map (Int.castRingHom (ZMod 2))) expand_lacunaryTwoSeries
    rw [PowerSeries.map_expand, map_sub, map_X] at h
    exact h
  have hG_sq : G ^ 2 = G - X := by
    have hcard : PowerSeries.expand (Fintype.card (ZMod 2)) Fintype.card_ne_zero G =
        G ^ Fintype.card (ZMod 2) := FiniteField.PowerSeries.expand_card G
    have hexp_eq : PowerSeries.expand (Fintype.card (ZMod 2)) Fintype.card_ne_zero G =
        PowerSeries.expand 2 (by decide : (2 : ℕ) ≠ 0) G := by
      ext n; simp only [PowerSeries.coeff_expand, ZMod.card 2]
    rw [hexp_eq, ZMod.card 2] at hcard
    exact hcard.symm.trans hG_exp
  have hquad : ((1 : (ZMod 2)[X]) : (ZMod 2)⟦X⟧) * G ^ 2 +
      ((-1 : (ZMod 2)[X]) : (ZMod 2)⟦X⟧) * G +
      ((Polynomial.X : (ZMod 2)[X]) : (ZMod 2)⟦X⟧) = 0 := by
    rw [Polynomial.coe_one, one_mul, Polynomial.coe_neg, Polynomial.coe_one, neg_one_mul,
      Polynomial.coe_X, hG_sq]
    ring
  obtain ⟨P, Q, hQ, _, _, hpoly, hQ_dvd, _⟩ := hmod.exists_coprime_of_quadratic hquad
  have hQ_deg : Q.natDegree = 0 :=
    Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hQ_dvd)
  have hXQ_deg : (Polynomial.X * Q ^ 2).natDegree = 1 := by
    rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 hQ), Polynomial.natDegree_X,
      Polynomial.natDegree_pow, hQ_deg, mul_zero, add_zero]
  rcases eq_or_ne P 0 with rfl | hP
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
      zero_add] at hpoly
    exact mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero 2 hQ) hpoly
  · by_cases hP0 : P.natDegree = 0
    · have h1_deg : (1 * P ^ 2 + (-1) * P * Q).natDegree ≤ 0 := by
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · rw [one_mul, Polynomial.natDegree_pow, hP0, mul_zero]
        · rw [neg_one_mul, neg_mul, Polynomial.natDegree_neg]
          exact Polynomial.natDegree_mul_le.trans (by rw [hP0, hQ_deg])
      have hdeg := congrArg Polynomial.natDegree hpoly
      rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt (by omega), hXQ_deg,
        Polynomial.natDegree_zero] at hdeg
      omega
    · have h2_deg : ((-1) * P * Q + Polynomial.X * Q ^ 2).natDegree < (1 * P ^ 2).natDegree := by
        rw [one_mul, Polynomial.natDegree_pow]
        refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ?_ (by omega))
        rw [neg_one_mul, neg_mul, Polynomial.natDegree_neg]
        exact Polynomial.natDegree_mul_le.trans_lt (by rw [hQ_deg]; omega)
      have hdeg := congrArg Polynomial.natDegree hpoly
      rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt h2_deg, one_mul,
        Polynomial.natDegree_pow, Polynomial.natDegree_zero] at hdeg
      omega

end Witnesses

end PowerSeries
