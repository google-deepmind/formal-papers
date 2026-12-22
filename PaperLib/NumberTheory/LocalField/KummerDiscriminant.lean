module

public import Mathlib.FieldTheory.KummerExtension
public import TauCeti.NumberTheory.LocalField.WorkedExamples.DyadicSqrt.Five.Basic
public import TauCeti.NumberTheory.LocalField.WorkedExamples.DyadicSqrt.NegOne.Basic
public import TauCeti.NumberTheory.LocalField.WorkedExamples.TriadicSqrtThree

import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
import TauCeti.FieldTheory.Kummer.Cyclic
import TauCeti.FieldTheory.Kummer.Extension
import TauCeti.NumberTheory.LocalField.Different.Eisenstein
import TauCeti.NumberTheory.LocalField.MultiplicativeGroup
import TauCeti.NumberTheory.LocalField.UnitFiltration.Pow.Basic

/-!
# Hecke's Local Kummer Discriminant Theorem

This file establishes the exact ramification classification and discriminant exponent formula for
prime-degree Kummer extensions `L = K(γ^{1/ℓ})` over a nonarchimedean local field `K` with
`(ℓ : K) ≠ 0` and `ζ_ℓ ∈ K`, extending `Mathlib.FieldTheory.KummerExtension` and
`TauCeti.NumberTheory.LocalField`.

## Main declarations

* `TauCeti.kummerLevel`: normalized ramification level $e_1 = v_K(\ell) / (\ell - 1)$.
* `TauCeti.kummerDefect`: unit `ℓ`-power congruence defect $s_\ell(u) \in [0, \ell e_1]$.
* `TauCeti.hecke_kummer_discriminantExponent`: Hecke's complete local discriminant exponent and
  ramification dichotomy across tame (`ℓ ∤ v_K(γ)`), unramified (`s = ℓ e_1`), and wild
  (`s < ℓ e_1`) regimes.
* `TauCeti.triadic_tame_kummer_witness`, `TauCeti.dyadic_wild_kummer_witness`: concrete local
  witnesses over `ℚ_[3]` and `ℚ_[2]`.

## References

* Brody Lynch, *Equidistribution of realizable Steinitz classes for cyclic Kummer extensions*,
  arXiv:2506.12999 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Polynomial ValuativeRel IsLocalRing IsNonarchimedeanLocalField
open scoped IntermediateField

namespace TauCeti

section KummerLevelAndDefect

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- Normalized prime-degree Kummer ramification level $e_1 = v_K(\ell) / (\ell - 1)$. -/
@[expose] def kummerLevel (ℓ : ℕ) (hℓK : (ℓ : K) ≠ 0) : ℕ :=
  natCastValuation K ℓ hℓK / (ℓ - 1)

theorem kummerLevel_def (ℓ : ℕ) (hℓK : (ℓ : K) ≠ 0) :
    kummerLevel K ℓ hℓK = natCastValuation K ℓ hℓK / (ℓ - 1) := rfl

@[simp, grind =]
theorem kummerLevel_two (h2 : (2 : K) ≠ 0) :
    kummerLevel K 2 h2 = natCastValuation K 2 h2 := by
  simp [kummerLevel_def]

variable {K}

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem mem_integerRing_of_isPrimitiveRoot {n : ℕ} {ζ : K} (hn : 0 < n)
    (hζ : IsPrimitiveRoot ζ n) : ζ ∈ 𝒪[K] := by
  refine (Valuation.mem_integer_iff (valuation K) ζ).mpr ?_
  by_contra! hgt
  exact (one_lt_pow₀ hgt hn.ne').ne' (by rw [← map_pow, hζ.pow_eq_one, map_one])

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- A primitive `n`-th root of unity in `K` viewed as a unit of the integer ring `𝒪[K]`. -/
@[expose] def integerUnitOfIsPrimitiveRoot {n : ℕ} {ζ : K} (hn : 0 < n)
    (hζ : IsPrimitiveRoot ζ n) : 𝒪[K]ˣ where
  val := ⟨ζ, mem_integerRing_of_isPrimitiveRoot hn hζ⟩
  inv := (⟨ζ, mem_integerRing_of_isPrimitiveRoot hn hζ⟩ : 𝒪[K]) ^ (n - 1)
  val_inv := Subtype.ext <| by
    change ζ * ζ ^ (n - 1) = 1; rw [← pow_succ', Nat.sub_add_cancel hn, hζ.pow_eq_one]
  inv_val := Subtype.ext <| by
    change ζ ^ (n - 1) * ζ = 1; rw [← pow_succ, Nat.sub_add_cancel hn, hζ.pow_eq_one]

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
@[simp, grind =]
theorem coe_integerUnitOfIsPrimitiveRoot {n : ℕ} {ζ : K} (hn : 0 < n)
    (hζ : IsPrimitiveRoot ζ n) :
    ((integerUnitOfIsPrimitiveRoot hn hζ : 𝒪[K]) : K) = ζ := rfl

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private theorem one_sub_integerUnit_ne_zero {n : ℕ} (hn : 1 < n) {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) :
    1 - (integerUnitOfIsPrimitiveRoot (by omega) hζ : 𝒪[K]) ≠ 0 := fun h ↦
  hζ.ne_one hn (sub_eq_zero.mp (by simpa using congrArg (fun x : 𝒪[K] ↦ (x : K)) h)).symm

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private theorem associated_one_sub_pow_of_isPrimitiveRoot {ℓ : ℕ} (hℓ : ℓ.Prime)
    {ζ : K} (hζ : IsPrimitiveRoot ζ ℓ) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j < ℓ) :
    Associated (1 - (integerUnitOfIsPrimitiveRoot hℓ.pos hζ : 𝒪[K]))
      (1 - (integerUnitOfIsPrimitiveRoot hℓ.pos hζ : 𝒪[K]) ^ j) := by
  set ζ₀ : 𝒪[K] := (integerUnitOfIsPrimitiveRoot hℓ.pos hζ : 𝒪[K])
  have hζ₀_pow : ζ₀ ^ ℓ = 1 := Subtype.ext (by simp [ζ₀, hζ.pow_eq_one])
  have hcop := (hℓ.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hj1 hj2)).symm
  have : Fact ℓ.Prime := ⟨hℓ⟩
  let k : ℕ := (j : ZMod ℓ)⁻¹.val
  have hjk_mod : (j * k : ZMod ℓ) = 1 := by
    simpa [k] using ZMod.mul_inv_of_unit (j : ZMod ℓ) ((ZMod.isUnit_iff_coprime j ℓ).mpr hcop)
  have hk0 : k ≠ 0 := fun h0 ↦ by simp [h0] at hjk_mod
  have hjk_pos : 1 ≤ j * k := Nat.mul_pos hj1 (Nat.pos_of_ne_zero hk0)
  obtain ⟨q, hq⟩ : ℓ ∣ (j * k - 1) := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hjk_pos,
      Nat.cast_mul, hjk_mod, Nat.cast_one, sub_self]
  have hpow_eq : (ζ₀ ^ j) ^ k = ζ₀ := by
    rw [← pow_mul, ← Nat.sub_add_cancel hjk_pos, hq, pow_add, pow_mul, hζ₀_pow, one_pow, one_mul,
      pow_one]
  have hdvd2 : 1 - ζ₀ ^ j ∣ 1 - ζ₀ := by
    have h := one_sub_dvd_one_sub_pow (ζ₀ ^ j) k
    rwa [hpow_eq] at h
  exact associated_of_dvd_dvd (one_sub_dvd_one_sub_pow ζ₀ j) hdvd2

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem prod_one_sub_pow_eq_natCast {ℓ : ℕ} (hℓ : 1 < ℓ) {ζ : K}
    (hζ : IsPrimitiveRoot ζ ℓ) :
    ∏ j ∈ Finset.Ico 1 ℓ, (1 - ζ ^ j) = (ℓ : K) := by
  have hprod : (X ^ ℓ - 1 : K[X]) = ∏ j ∈ Finset.range ℓ, (X - C (ζ ^ j)) := by
    simpa [C_1, mul_one] using X_pow_sub_C_eq_prod hζ (by omega) (one_pow ℓ)
  have hsplit : ∏ j ∈ Finset.range ℓ, (X - C (ζ ^ j) : K[X]) =
      (X - 1) * ∏ j ∈ Finset.Ico 1 ℓ, (X - C (ζ ^ j)) := by
    rw [Finset.range_eq_Ico, Finset.prod_eq_prod_Ico_succ_bot (by omega)]; simp [C_1]
  have hpoly : ∏ j ∈ Finset.Ico 1 ℓ, (X - C (ζ ^ j) : K[X]) = ∑ i ∈ Finset.range ℓ, X ^ i :=
    mul_left_cancel₀ (sub_ne_zero.mpr (X_ne_C 1)) <| by
      calc (X - 1) * ∏ j ∈ Finset.Ico 1 ℓ, (X - C (ζ ^ j) : K[X])
          = ∏ j ∈ Finset.range ℓ, (X - C (ζ ^ j)) := hsplit.symm
        _ = X ^ ℓ - 1 := hprod.symm
        _ = (∑ i ∈ Finset.range ℓ, X ^ i) * (X - 1) := (geom_sum_mul X ℓ).symm
        _ = (X - 1) * ∑ i ∈ Finset.range ℓ, X ^ i := mul_comm _ _
  simpa [Polynomial.eval_prod, Polynomial.eval_sum] using congrArg (Polynomial.eval (1 : K)) hpoly

theorem sub_one_mul_addVal_one_sub_eq_natCastValuation {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓK : (ℓ : K) ≠ 0) {ζ : K} (hζ : IsPrimitiveRoot ζ ℓ) :
    ((ℓ - 1 : ℕ) : ℕ∞) *
        IsDiscreteValuationRing.addVal 𝒪[K]
          (1 - (integerUnitOfIsPrimitiveRoot hℓ.pos hζ : 𝒪[K])) =
      natCastValuation K ℓ hℓK := by
  set ζ₀ : 𝒪[K] := (integerUnitOfIsPrimitiveRoot hℓ.pos hζ : 𝒪[K])
  have hprod : ∏ j ∈ Finset.Ico 1 ℓ, (1 - ζ₀ ^ j) = (ℓ : 𝒪[K]) := Subtype.ext <| by
    push_cast; simpa [ζ₀] using prod_one_sub_pow_eq_natCast hℓ.one_lt hζ
  have hval_prod : IsDiscreteValuationRing.addVal 𝒪[K] (∏ j ∈ Finset.Ico 1 ℓ, (1 - ζ₀ ^ j)) =
      ∑ _j ∈ Finset.Ico 1 ℓ, IsDiscreteValuationRing.addVal 𝒪[K] (1 - ζ₀) := by
    rw [AddValuation.map_prod]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨u, hu⟩ := associated_one_sub_pow_of_isPrimitiveRoot hℓ hζ
      (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2
    rw [← hu, IsDiscreteValuationRing.addVal_mul,
      (IsDiscreteValuationRing.addVal_eq_zero_iff).mpr u.isUnit, add_zero]
  rw [hprod, TauCeti.IsDiscreteValuationRing.addVal_natCast K ℓ hℓK] at hval_prod
  simpa [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] using hval_prod.symm

theorem mul_kummerLevel_eq_natCastValuation {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓK : (ℓ : K) ≠ 0) {ζ : K} (hζ : IsPrimitiveRoot ζ ℓ) :
    (ℓ - 1) * kummerLevel K ℓ hℓK = natCastValuation K ℓ hℓK := by
  have h := sub_one_mul_addVal_one_sub_eq_natCastValuation hℓ hℓK hζ
  obtain ⟨e₁, he₁⟩ := ENat.ne_top_iff_exists.mp
    (IsDiscreteValuationRing.addVal_eq_top_iff.not.mpr (one_sub_integerUnit_ne_zero hℓ.one_lt hζ))
  rw [← he₁, ← Nat.cast_mul, Nat.cast_inj] at h
  rw [kummerLevel_def, ← h, Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt hℓ.one_lt)]

theorem addVal_one_sub_eq_kummerLevel {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓK : (ℓ : K) ≠ 0) {ζ : K} (hζ : IsPrimitiveRoot ζ ℓ) :
    IsDiscreteValuationRing.addVal 𝒪[K]
        (1 - (integerUnitOfIsPrimitiveRoot hℓ.pos hζ : 𝒪[K])) =
      (kummerLevel K ℓ hℓK : ℕ∞) := by
  have h := sub_one_mul_addVal_one_sub_eq_natCastValuation hℓ hℓK hζ
  rw [← mul_kummerLevel_eq_natCastValuation hℓ hℓK hζ, Nat.cast_mul] at h
  obtain ⟨e₁, he₁⟩ := ENat.ne_top_iff_exists.mp
    (IsDiscreteValuationRing.addVal_eq_top_iff.not.mpr (one_sub_integerUnit_ne_zero hℓ.one_lt hζ))
  rw [← he₁] at h ⊢
  exact congrArg Nat.cast
    (Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hℓ.one_lt) (by exact_mod_cast h))

theorem kummerLevel_eq_zero_iff {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓK : (ℓ : K) ≠ 0)
    {ζ : K} (hζ : IsPrimitiveRoot ζ ℓ) :
    kummerLevel K ℓ hℓK = 0 ↔ (ℓ : 𝒪[K]) ∉ 𝓂[K] := by
  rw [IsLocalRing.notMem_maximalIdeal, ← natCastValuation_eq_zero_iff K ℓ hℓK,
    ← mul_kummerLevel_eq_natCastValuation hℓ hℓK hζ, mul_eq_zero]
  simp [(Nat.sub_pos_of_lt hℓ.one_lt).ne']

theorem kummerLevel_pos_iff {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓK : (ℓ : K) ≠ 0)
    {ζ : K} (hζ : IsPrimitiveRoot ζ ℓ) :
    0 < kummerLevel K ℓ hℓK ↔ (ℓ : 𝒪[K]) ∈ 𝓂[K] := by
  rw [Nat.pos_iff_ne_zero, ne_eq, kummerLevel_eq_zero_iff hℓ hℓK hζ, not_not]

variable (K) in
/-- Maximal depth $s_\ell(u) \le \ell e_1$ with $u \equiv c^\ell \pmod{\mathfrak{m}_K^s}$. -/
@[expose] def kummerDefect (ℓ : ℕ) (hℓK : (ℓ : K) ≠ 0) (u : 𝒪[K]ˣ) : ℕ :=
  sSup {m : ℕ | m ≤ ℓ * kummerLevel K ℓ hℓK ∧
    ∃ c : 𝒪[K]ˣ, (u : 𝒪[K]) - (c : 𝒪[K]) ^ ℓ ∈ 𝓂[K] ^ m}

theorem kummerDefect_def (ℓ : ℕ) (hℓK : (ℓ : K) ≠ 0) (u : 𝒪[K]ˣ) :
    kummerDefect K ℓ hℓK u = sSup {m : ℕ | m ≤ ℓ * kummerLevel K ℓ hℓK ∧
      ∃ c : 𝒪[K]ˣ, (u : 𝒪[K]) - (c : 𝒪[K]) ^ ℓ ∈ 𝓂[K] ^ m} := rfl

private theorem kummerDefectSet_nonempty (ℓ : ℕ) (hℓK : (ℓ : K) ≠ 0) (u : 𝒪[K]ˣ) :
    {m : ℕ | m ≤ ℓ * kummerLevel K ℓ hℓK ∧
      ∃ c : 𝒪[K]ˣ, (u : 𝒪[K]) - (c : 𝒪[K]) ^ ℓ ∈ 𝓂[K] ^ m}.Nonempty :=
  ⟨0, Nat.zero_le _, 1, by simp⟩

private theorem kummerDefectSet_bddAbove (ℓ : ℕ) (hℓK : (ℓ : K) ≠ 0) (u : 𝒪[K]ˣ) :
    BddAbove {m : ℕ | m ≤ ℓ * kummerLevel K ℓ hℓK ∧
      ∃ c : 𝒪[K]ˣ, (u : 𝒪[K]) - (c : 𝒪[K]) ^ ℓ ∈ 𝓂[K] ^ m} :=
  ⟨ℓ * kummerLevel K ℓ hℓK, fun _ hm ↦ hm.1⟩

theorem kummerDefect_le (ℓ : ℕ) (hℓK : (ℓ : K) ≠ 0) (u : 𝒪[K]ˣ) :
    kummerDefect K ℓ hℓK u ≤ ℓ * kummerLevel K ℓ hℓK :=
  csSup_le (kummerDefectSet_nonempty ℓ hℓK u) fun _ hm ↦ hm.1

theorem exists_unit_sub_pow_mem_maximalIdeal_pow_iff {ℓ : ℕ} (hℓ : 0 < ℓ) (u : 𝒪[K]ˣ) (m : ℕ) :
    (∃ c : 𝒪[K]ˣ, (u : 𝒪[K]) - (c : 𝒪[K]) ^ ℓ ∈ 𝓂[K] ^ m) ↔
      ∃ c : 𝒪[K], (u : 𝒪[K]) - c ^ ℓ ∈ 𝓂[K] ^ m := by
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, hc⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  rcases eq_or_ne m 0 with rfl | hm
  · exact ⟨1, by simp⟩
  · have hcu : IsUnit c := by
      by_contra hnc
      have hcpow := Ideal.pow_mem_of_mem _ ((IsLocalRing.mem_maximalIdeal _).mpr hnc) _ hℓ
      exact (IsLocalRing.notMem_maximalIdeal.mpr u.isUnit)
        (by simpa using Ideal.add_mem _ (Ideal.pow_le_self hm hc) hcpow)
    exact ⟨hcu.unit, by simpa using hc⟩

theorem le_kummerDefect_iff {ℓ : ℕ} (hℓK : (ℓ : K) ≠ 0) {u : 𝒪[K]ˣ} {m : ℕ} :
    m ≤ kummerDefect K ℓ hℓK u ↔
      m ≤ ℓ * kummerLevel K ℓ hℓK ∧ ∃ c : 𝒪[K]ˣ, (u : 𝒪[K]) - (c : 𝒪[K]) ^ ℓ ∈ 𝓂[K] ^ m := by
  rw [kummerDefect_def]
  refine ⟨fun hm ↦ ?_, fun hm ↦ le_csSup (kummerDefectSet_bddAbove ℓ hℓK u) hm⟩
  have hs := Nat.sSup_mem (kummerDefectSet_nonempty ℓ hℓK u) (kummerDefectSet_bddAbove ℓ hℓK u)
  exact ⟨hm.trans hs.1, hs.2.imp fun _ hc ↦ Ideal.pow_le_pow_right hm hc⟩

theorem exists_unit_sub_pow_mem_maximalIdeal_pow_kummerDefect (ℓ : ℕ) (hℓK : (ℓ : K) ≠ 0)
    (u : 𝒪[K]ˣ) :
    ∃ c : 𝒪[K]ˣ, (u : 𝒪[K]) - (c : 𝒪[K]) ^ ℓ ∈ 𝓂[K] ^ kummerDefect K ℓ hℓK u :=
  ((le_kummerDefect_iff hℓK).mp le_rfl).2

@[simp, grind =]
theorem kummerDefect_mul_pow {ℓ : ℕ} (hℓK : (ℓ : K) ≠ 0) (u v : 𝒪[K]ˣ) :
    kummerDefect K ℓ hℓK (u * v ^ ℓ) = kummerDefect K ℓ hℓK u := by
  apply le_antisymm <;> rw [le_kummerDefect_iff hℓK]
  · obtain ⟨c, hc⟩ := exists_unit_sub_pow_mem_maximalIdeal_pow_kummerDefect ℓ hℓK (u * v ^ ℓ)
    have hv : (v : 𝒪[K]) * ((v⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) = 1 := by exact_mod_cast Units.mul_inv v
    refine ⟨kummerDefect_le ℓ hℓK _, c * v⁻¹, ?_⟩
    have heq : (u : 𝒪[K]) - ((c * v⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) ^ ℓ =
        ((v⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) ^ ℓ * (((u * v ^ ℓ : 𝒪[K]ˣ) : 𝒪[K]) - (c : 𝒪[K]) ^ ℓ) := by
      push_cast
      calc (u : 𝒪[K]) - ((c : 𝒪[K]) * ((v⁻¹ : 𝒪[K]ˣ) : 𝒪[K])) ^ ℓ
          = (u : 𝒪[K]) * ((v : 𝒪[K]) * ((v⁻¹ : 𝒪[K]ˣ) : 𝒪[K])) ^ ℓ -
            ((c : 𝒪[K]) * ((v⁻¹ : 𝒪[K]ˣ) : 𝒪[K])) ^ ℓ := by rw [hv, one_pow, mul_one]
        _ = ((v⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) ^ ℓ * ((u : 𝒪[K]) * (v : 𝒪[K]) ^ ℓ - (c : 𝒪[K]) ^ ℓ) := by ring
    exact heq ▸ Ideal.mul_mem_left _ _ hc
  · obtain ⟨c, hc⟩ := exists_unit_sub_pow_mem_maximalIdeal_pow_kummerDefect ℓ hℓK u
    refine ⟨kummerDefect_le ℓ hℓK _, c * v, ?_⟩
    exact (show ((u * v ^ ℓ : 𝒪[K]ˣ) : 𝒪[K]) - ((c * v : 𝒪[K]ˣ) : 𝒪[K]) ^ ℓ =
      (v : 𝒪[K]) ^ ℓ * ((u : 𝒪[K]) - (c : 𝒪[K]) ^ ℓ) by push_cast; ring) ▸
      Ideal.mul_mem_left _ _ hc

/-- When $0 < e_1$, Frobenius surjectivity on $k_K$ yields $1 \le s_\ell(u)$. -/
theorem one_le_kummerDefect {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓK : (ℓ : K) ≠ 0)
    (he : 0 < kummerLevel K ℓ hℓK) (u : 𝒪[K]ˣ) :
    1 ≤ kummerDefect K ℓ hℓK u := by
  have hvpos : 0 < natCastValuation K ℓ hℓK :=
    Nat.pos_of_ne_zero fun h ↦ by simp [kummerLevel_def, h] at he
  have : CharP 𝓀[K] ℓ :=
    ((natCastValuation_ne_zero_iff_ringChar_eq K hℓ hℓK).mp hvpos.ne') ▸ ringChar.charP 𝓀[K]
  have : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨r, hr⟩ := Finite.surjective_of_injective (frobenius_inj 𝓀[K] ℓ) (residue 𝒪[K] (u : 𝒪[K]))
  obtain ⟨c, hc⟩ := residue_surjective (R := 𝒪[K]) r
  have hmem1 : (u : 𝒪[K]) - c ^ ℓ ∈ 𝓂[K] ^ 1 := by
    rw [pow_one, ← IsLocalRing.residue_eq_zero_iff, map_sub, map_pow, hc, ← frobenius_def, hr,
      sub_self]
  obtain ⟨c', hc'⟩ := (exists_unit_sub_pow_mem_maximalIdeal_pow_iff hℓ.pos u 1).mpr ⟨c, hmem1⟩
  exact (le_kummerDefect_iff hℓK).mpr ⟨hℓ.one_lt.le.trans (Nat.le_mul_of_pos_right _ he), c', hc'⟩

theorem not_dvd_kummerDefect_of_lt {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓK : (ℓ : K) ≠ 0)
    {u : 𝒪[K]ˣ} (hlt : kummerDefect K ℓ hℓK u < ℓ * kummerLevel K ℓ hℓK) :
    ¬ ℓ ∣ kummerDefect K ℓ hℓK u := by
  set s := kummerDefect K ℓ hℓK u
  have he : 0 < kummerLevel K ℓ hℓK := Nat.pos_of_ne_zero fun h0 ↦ by simp [s, h0] at hlt
  have hs1 : 1 ≤ s := one_le_kummerDefect hℓ hℓK he u
  rintro ⟨k, hk⟩
  have hk_lt : k < kummerLevel K ℓ hℓK := by nlinarith [hlt, hk]
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hk; omega
  have hvpos : 0 < natCastValuation K ℓ hℓK :=
    Nat.pos_of_ne_zero fun h ↦ by simp [kummerLevel_def, h] at he
  have : CharP 𝓀[K] ℓ :=
    ((natCastValuation_ne_zero_iff_ringChar_eq K hℓ hℓK).mp hvpos.ne') ▸ ringChar.charP 𝓀[K]
  have : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨c, hc⟩ := exists_unit_sub_pow_mem_maximalIdeal_pow_kummerDefect ℓ hℓK u
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (R := 𝒪[K])
  have hc_inv : (c : 𝒪[K]) * ((c⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) = 1 := by exact_mod_cast Units.mul_inv c
  have hdiff_mem : ((u * (c⁻¹) ^ ℓ : 𝒪[K]ˣ) : 𝒪[K]) - 1 ∈ 𝓂[K] ^ s := by
    have heq : ((u * (c⁻¹) ^ ℓ : 𝒪[K]ˣ) : 𝒪[K]) - 1 =
        ((c⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) ^ ℓ * ((u : 𝒪[K]) - (c : 𝒪[K]) ^ ℓ) := by
      push_cast
      calc (u : 𝒪[K]) * ((c⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) ^ ℓ - 1
          = (u : 𝒪[K]) * ((c⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) ^ ℓ -
            ((c : 𝒪[K]) * ((c⁻¹ : 𝒪[K]ˣ) : 𝒪[K])) ^ ℓ := by rw [hc_inv, one_pow]
        _ = ((c⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) ^ ℓ * ((u : 𝒪[K]) - (c : 𝒪[K]) ^ ℓ) := by ring
    exact heq ▸ Ideal.mul_mem_left _ _ hc
  rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton, hk] at hdiff_mem
  obtain ⟨w, hw⟩ := hdiff_mem
  obtain ⟨r, hr⟩ := Finite.surjective_of_injective (frobenius_inj 𝓀[K] ℓ) (residue 𝒪[K] w)
  obtain ⟨b, hb⟩ := residue_surjective (R := 𝒪[K]) r
  have hbw : w - b ^ ℓ ∈ 𝓂[K] := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_pow, hb, ← frobenius_def, hr, sub_self]
  have hunit_shift : IsUnit (1 + π ^ k * b) := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, map_add, map_mul, map_pow,
      (IsLocalRing.residue_eq_zero_iff π).mpr hπ.not_isUnit, zero_pow hk_pos.ne', zero_mul,
      add_zero]
    exact one_ne_zero
  have hpow_exp : (1 + π ^ k * b) ^ ℓ = 1 + (π ^ k * b) ^ ℓ +
      ∑ j ∈ Finset.Ico 1 ℓ, (ℓ.choose j : 𝒪[K]) * (π ^ k * b) ^ j := by
    rw [add_comm 1 _, add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one,
      one_pow, mul_one, mul_one, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hℓ.pos]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_pow, mul_one, zero_add]
    rw [Finset.sum_congr rfl fun j _ ↦ mul_comm ((π ^ k * b) ^ j) (ℓ.choose j : 𝒪[K])]
    ring
  have hsum_mem : ∑ j ∈ Finset.Ico 1 ℓ, (ℓ.choose j : 𝒪[K]) * (π ^ k * b) ^ j ∈
      𝓂[K] ^ (ℓ * k + 1) := Ideal.sum_mem _ fun j hj ↦ by
    rw [Finset.mem_Ico] at hj
    obtain ⟨d, hd⟩ := hℓ.dvd_choose_self (by omega) hj.2
    rw [hd, Nat.cast_mul, mul_pow, ← pow_mul, show (ℓ : 𝒪[K]) * (d : 𝒪[K]) * (π ^ (k * j) * b ^ j) =
      ((ℓ : 𝒪[K]) * π ^ (k * j)) * ((d : 𝒪[K]) * b ^ j) by ring]
    refine Ideal.mul_mem_right _ _ ?_
    rw [TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal,
      IsDiscreteValuationRing.addVal_mul, TauCeti.IsDiscreteValuationRing.addVal_natCast K ℓ hℓK,
      IsDiscreteValuationRing.addVal_pow, IsDiscreteValuationRing.addVal_uniformizer hπ,
      nsmul_one, ← Nat.cast_add, Nat.cast_le]
    have hprod_le := Nat.mul_le_mul_left (ℓ - 1) hk_lt
    have hdiv_ell : (ℓ - 1) * kummerLevel K ℓ hℓK ≤ natCastValuation K ℓ hℓK := Nat.mul_div_le _ _
    have hkj : k ≤ k * j := Nat.le_mul_of_pos_right k hj.1
    zify [hℓ.pos] at hprod_le hdiv_ell ⊢
    nlinarith
  have hrem_mem : π ^ (ℓ * k) * (w - b ^ ℓ) ∈ 𝓂[K] ^ (ℓ * k + 1) := by
    rw [pow_succ]
    exact Ideal.mul_mem_mul
      (by rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]) hbw
  have hdiff1 : ((u * (c⁻¹) ^ ℓ : 𝒪[K]ˣ) : 𝒪[K]) - (1 + π ^ k * b) ^ ℓ ∈
      𝓂[K] ^ (ℓ * k + 1) := by
    rw [show ((u * (c⁻¹) ^ ℓ : 𝒪[K]ˣ) : 𝒪[K]) - (1 + π ^ k * b) ^ ℓ =
        π ^ (ℓ * k) * (w - b ^ ℓ) -
          ∑ j ∈ Finset.Ico 1 ℓ, (ℓ.choose j : 𝒪[K]) * (π ^ k * b) ^ j by
      rw [hpow_exp, show ((u * (c⁻¹) ^ ℓ : 𝒪[K]ˣ) : 𝒪[K]) = 1 + π ^ (ℓ * k) * w by
        rw [← hw]; ring, mul_pow, ← pow_mul, mul_comm k ℓ]; ring]
    exact Ideal.sub_mem _ hrem_mem hsum_mem
  have hs_succ : s + 1 ≤ s := (le_kummerDefect_iff hℓK).mpr
    ⟨by nlinarith [hk_lt, hℓ.two_le], c * hunit_shift.unit, by
      rw [show (u : 𝒪[K]) - ((c * hunit_shift.unit : 𝒪[K]ˣ) : 𝒪[K]) ^ ℓ =
          (c : 𝒪[K]) ^ ℓ * (((u * (c⁻¹) ^ ℓ : 𝒪[K]ˣ) : 𝒪[K]) - (1 + π ^ k * b) ^ ℓ) by
        rw [Units.val_mul, IsUnit.unit_spec, mul_pow]
        calc (u : 𝒪[K]) - (c : 𝒪[K]) ^ ℓ * (1 + π ^ k * b) ^ ℓ
            = (u : 𝒪[K]) * ((c : 𝒪[K]) * ((c⁻¹ : 𝒪[K]ˣ) : 𝒪[K])) ^ ℓ -
              (c : 𝒪[K]) ^ ℓ * (1 + π ^ k * b) ^ ℓ := by rw [hc_inv, one_pow, mul_one]
          _ = (c : 𝒪[K]) ^ ℓ * (((u * (c⁻¹) ^ ℓ : 𝒪[K]ˣ) : 𝒪[K]) - (1 + π ^ k * b) ^ ℓ) := by
              push_cast; ring, hk]
      exact Ideal.mul_mem_left _ _ hdiff1⟩
  omega

theorem unitFiltration_mul_kummerLevel_add_one_le_range_powMonoidHom {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓK : (ℓ : K) ≠ 0) {ζ : K} (hζ : IsPrimitiveRoot ζ ℓ) :
    unitFiltration K (ℓ * kummerLevel K ℓ hℓK + 1) ≤ (powMonoidHom ℓ : Kˣ →* Kˣ).range := by
  have hi : natCastValuation K ℓ hℓK < (ℓ - 1) * (kummerLevel K ℓ hℓK + 1) := by
    rw [mul_add, mul_one, mul_kummerLevel_eq_natCastValuation hℓ hℓK hζ]
    exact Nat.lt_add_of_pos_right (Nat.sub_pos_of_lt hℓ.one_lt)
  have hmap := map_powMonoidHom_unitFiltration_of_prime (K := K) hℓ hℓK hi
  have heq : kummerLevel K ℓ hℓK + 1 + natCastValuation K ℓ hℓK =
      ℓ * kummerLevel K ℓ hℓK + 1 := by
    rw [← mul_kummerLevel_eq_natCastValuation hℓ hℓK hζ]
    have h2 : 1 ≤ ℓ := hℓ.pos
    zify [h2]
    ring
  rw [heq] at hmap
  exact hmap.symm.le.trans (Subgroup.map_le_range _ _)

theorem mem_range_powMonoidHom_integerUnits_of_sub_one_mem {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓK : (ℓ : K) ≠ 0) {ζ : K} (hζ : IsPrimitiveRoot ζ ℓ) {u : 𝒪[K]ˣ}
    (hu : (u : 𝒪[K]) - 1 ∈ 𝓂[K] ^ (ℓ * kummerLevel K ℓ hℓK + 1)) :
    u ∈ (powMonoidHom ℓ : 𝒪[K]ˣ →* 𝒪[K]ˣ).range := by
  have hu_filt : Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) u ∈
      unitFiltration K (ℓ * kummerLevel K ℓ hℓK + 1) :=
    (mem_unitFiltration_succ_congr (ℓ * kummerLevel K ℓ hℓK) u).mpr hu
  obtain ⟨z, hz⟩ := unitFiltration_mul_kummerLevel_add_one_le_range_powMonoidHom hℓ hℓK hζ hu_filt
  have hz0 : z ∈ unitFiltration K 0 := by
    rw [← ker_normalizedValuation, MonoidHom.mem_ker]
    have hpow : normalizedValuation K z ^ ℓ = 1 := by
      rw [← map_pow, ← powMonoidHom_apply, hz, normalizedValuation_integerUnits]
    have htoAdd := congrArg Multiplicative.toAdd hpow
    rw [toAdd_pow, toAdd_one, nsmul_eq_mul, mul_eq_zero] at htoAdd
    exact Multiplicative.toAdd.injective (by simpa [hℓ.ne_zero] using htoAdd)
  refine ⟨unitFiltrationToIntegerUnits 0 ⟨z, hz0⟩, ?_⟩
  apply Units.map_injective (f := (Subring.subtype 𝒪[K] : 𝒪[K] →* K)) Subtype.coe_injective
  rw [powMonoidHom_apply, map_pow, unitsMap_subtype_unitFiltrationToIntegerUnits]
  simpa [powMonoidHom_apply] using hz

theorem kummerDefect_eq_of_mem_range_powMonoidHom {ℓ : ℕ} (hℓK : (ℓ : K) ≠ 0) {u : 𝒪[K]ˣ}
    (hu : u ∈ (powMonoidHom ℓ : 𝒪[K]ˣ →* 𝒪[K]ˣ).range) :
    kummerDefect K ℓ hℓK u = ℓ * kummerLevel K ℓ hℓK := by
  obtain ⟨c, rfl⟩ := hu
  refine le_antisymm (kummerDefect_le ℓ hℓK _) ?_
  exact (le_kummerDefect_iff hℓK).mpr ⟨le_rfl, c, by simp⟩

end KummerLevelAndDefect

section HeckeKummer

private theorem addVal_add_eq_left_of_lt {S : Type*} [CommRing S] [IsDomain S]
    [_root_.IsDiscreteValuationRing S] {a b : S}
    (h : IsDiscreteValuationRing.addVal S a < IsDiscreteValuationRing.addVal S b) :
    IsDiscreteValuationRing.addVal S (a + b) = IsDiscreteValuationRing.addVal S a := by
  refine le_antisymm ?_ (le_trans (le_min le_rfl h.le) (AddValuation.map_add _ a b))
  by_contra! hlt
  have h1 : min (IsDiscreteValuationRing.addVal S (a + b))
      (IsDiscreteValuationRing.addVal S b) ≤ IsDiscreteValuationRing.addVal S a := by
    simpa [add_sub_cancel_right] using
      AddValuation.map_add (IsDiscreteValuationRing.addVal S) (a + b) (-b)
  exact not_le_of_gt (lt_min hlt h) h1

private theorem addVal_sub_eq_of_mem_notMem {S : Type*} [CommRing S] [IsDomain S]
    [_root_.IsDiscreteValuationRing S] {x : S} {n : ℕ}
    (hx : x ∈ maximalIdeal S ^ n) (hx1 : x ∉ maximalIdeal S ^ (n + 1)) :
    IsDiscreteValuationRing.addVal S x = (n : ℕ∞) := by
  rw [TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal] at hx hx1
  push Not at hx1
  have hne : IsDiscreteValuationRing.addVal S x ≠ ⊤ := fun h ↦ by simp [h] at hx1
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
  rw [← hm] at hx hx1 ⊢
  norm_cast at hx hx1 ⊢
  omega

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

theorem kummerDefect_eq_of_pow_mul_eq {ℓ : ℕ} (hℓK : (ℓ : K) ≠ 0) {π₁ π₂ : 𝒪[K]}
    (hπ₁ : Irreducible π₁) (hπ₂ : Irreducible π₂) {k₁ k₂ : ℤ} {u₁ u₂ : 𝒪[K]ˣ}
    (heq : (π₁ : K) ^ ((ℓ : ℤ) * k₁) * (u₁ : K) = (π₂ : K) ^ ((ℓ : ℤ) * k₂) * (u₂ : K)) :
    kummerDefect K ℓ hℓK u₁ = kummerDefect K ℓ hℓK u₂ := by
  have hπ₁0 : (π₁ : K) ≠ 0 := fun h ↦ hπ₁.ne_zero (Subtype.ext h)
  have hπ₂0 : (π₂ : K) ≠ 0 := fun h ↦ hπ₂.ne_zero (Subtype.ext h)
  have hk_eq : k₁ = k₂ := by
    have hK : Units.mk0 (π₁ : K) hπ₁0 ^ ((ℓ : ℤ) * k₁) *
          Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) u₁ =
        Units.mk0 (π₂ : K) hπ₂0 ^ ((ℓ : ℤ) * k₂) *
          Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) u₂ := Units.ext (by simpa using heq)
    have h1 := congrArg (normalizedValuation K) hK
    rw [map_mul, map_mul, map_zpow, map_zpow, normalizedValuation_irreducible hπ₁,
      normalizedValuation_irreducible hπ₂, normalizedValuation_integerUnits,
      normalizedValuation_integerUnits, mul_one, mul_one] at h1
    have hadd := congrArg Multiplicative.toAdd h1
    simp only [toAdd_zpow, smul_eq_mul, toAdd_ofAdd, mul_one] at hadd
    have hℓ0 : (ℓ : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (by rintro rfl; simp at hℓK)
    exact mul_left_cancel₀ hℓ0 hadd
  subst hk_eq
  obtain ⟨v, hv⟩ := IsDiscreteValuationRing.associated_of_irreducible 𝒪[K] hπ₁ hπ₂
  have hvK : (π₁ : K) * (v : K) = (π₂ : K) := by exact_mod_cast hv
  have hu_eq : u₁ = u₂ * (v ^ k₁) ^ ℓ := by
    apply Units.ext; apply Subtype.ext
    apply mul_right_cancel₀ (zpow_ne_zero ((ℓ : ℤ) * k₁) hπ₁0)
    calc
      ((u₁ : 𝒪[K]) : K) * (π₁ : K) ^ ((ℓ : ℤ) * k₁)
          = (π₁ : K) ^ ((ℓ : ℤ) * k₁) * (u₁ : K) := mul_comm _ _
      _ = (π₂ : K) ^ ((ℓ : ℤ) * k₁) * (u₂ : K) := heq
      _ = ((π₁ : K) * (v : K)) ^ ((ℓ : ℤ) * k₁) * (u₂ : K) := by rw [hvK]
      _ = (u₂ : K) * (v : K) ^ ((ℓ : ℤ) * k₁) * (π₁ : K) ^ ((ℓ : ℤ) * k₁) := by
            rw [mul_zpow]; ring
      _ = (((u₂ * (v ^ k₁) ^ ℓ : 𝒪[K]ˣ) : 𝒪[K]) : K) * (π₁ : K) ^ ((ℓ : ℤ) * k₁) := by
            have hvz : (((v ^ k₁ : 𝒪[K]ˣ) : 𝒪[K]) : K) = ((v : 𝒪[K]) : K) ^ k₁ := by
              have h := congrArg Units.val
                (map_zpow (Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K)) v k₁)
              rwa [Units.coe_map, Units.val_zpow_eq_zpow_val, Units.coe_map] at h
            rw [Units.val_mul, MulMemClass.coe_mul, Units.val_pow_eq_pow_val,
              SubmonoidClass.coe_pow, hvz, ← zpow_natCast, ← zpow_mul, mul_comm k₁ (ℓ : ℤ)]
  rw [hu_eq, kummerDefect_mul_pow]

variable {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]

private theorem algebraMap_mem_maximalIdeal {x : 𝒪[K]} (hx : x ∈ 𝓂[K]) :
    algebraMap 𝒪[K] 𝒪[L] x ∈ 𝓂[L] := by
  have hx1 : (1 : ℕ∞) ≤ IsDiscreteValuationRing.addVal 𝒪[K] x :=
    (TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal (n := 1)).mp
      (by simpa [pow_one] using hx)
  have hxL : (1 : ℕ∞) ≤ IsDiscreteValuationRing.addVal 𝒪[L] (algebraMap 𝒪[K] 𝒪[L] x) := by
    rw [addVal_algebraMap, nsmul_eq_mul]
    calc
      (1 : ℕ∞) = 1 * 1 := (mul_one 1).symm
      _ ≤ (ramificationIndex K L : ℕ∞) * IsDiscreteValuationRing.addVal 𝒪[K] x :=
          mul_le_mul' (Nat.cast_le.mpr ramificationIndex_pos) hx1
  simpa [pow_one] using
    (TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal (n := 1)).mpr hxL

omit [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [ValuativeExtension K L] in
private theorem exists_normalized_unit_root {ℓ : ℕ} (hℓK : (ℓ : K) ≠ 0) {α : L} {γ : K}
    (hα : α ^ ℓ = algebraMap K L γ) (hgen : K⟮α⟯ = ⊤) {π : 𝒪[K]} (hπ : Irreducible π)
    {k : ℤ} {u : 𝒪[K]ˣ} (hγ_eq : γ = (π : K) ^ ((ℓ : ℤ) * k) * (u : K)) :
    ∃ (c : 𝒪[K]ˣ) (β : L),
      ((u * (c⁻¹) ^ ℓ : 𝒪[K]ˣ) : 𝒪[K]) - 1 ∈ 𝓂[K] ^ kummerDefect K ℓ hℓK u ∧
      β ^ ℓ = algebraMap K L (((u * (c⁻¹) ^ ℓ : 𝒪[K]ˣ) : 𝒪[K]) : K) ∧
      K⟮β⟯ = ⊤ := by
  obtain ⟨c, hc⟩ := exists_unit_sub_pow_mem_maximalIdeal_pow_kummerDefect ℓ hℓK u
  have hc_inv : (c : 𝒪[K]) * ((c⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) = 1 := by exact_mod_cast Units.mul_inv c
  have hu₁_mem : ((u * (c⁻¹) ^ ℓ : 𝒪[K]ˣ) : 𝒪[K]) - 1 ∈ 𝓂[K] ^ kummerDefect K ℓ hℓK u := by
    have heq : ((u * (c⁻¹) ^ ℓ : 𝒪[K]ˣ) : 𝒪[K]) - 1 =
        ((c⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) ^ ℓ * ((u : 𝒪[K]) - (c : 𝒪[K]) ^ ℓ) := by
      push_cast
      calc
        (u : 𝒪[K]) * ((c⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) ^ ℓ - 1
            = (u : 𝒪[K]) * ((c⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) ^ ℓ -
              ((c : 𝒪[K]) * ((c⁻¹ : 𝒪[K]ˣ) : 𝒪[K])) ^ ℓ := by rw [hc_inv, one_pow]
        _ = ((c⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) ^ ℓ * ((u : 𝒪[K]) - (c : 𝒪[K]) ^ ℓ) := by ring
    exact heq ▸ Ideal.mul_mem_left _ _ hc
  have hπ0 : (π : K) ≠ 0 := fun h ↦ hπ.ne_zero (Subtype.ext h)
  set β : L := α * algebraMap K L ((π : K) ^ (-k) * ((c⁻¹ : 𝒪[K]ˣ) : K))
  have hβ_pow : β ^ ℓ = algebraMap K L (((u * (c⁻¹) ^ ℓ : 𝒪[K]ˣ) : 𝒪[K]) : K) := by
    rw [mul_pow, hα, ← map_pow, ← map_mul, hγ_eq]
    congr 1
    rw [mul_pow, ← zpow_natCast ((π : K) ^ (-k)) ℓ, ← zpow_mul, mul_comm (-k) (ℓ : ℤ),
      mul_neg, mul_comm ((π : K) ^ ((ℓ : ℤ) * k)), mul_assoc,
      ← mul_assoc ((π : K) ^ ((ℓ : ℤ) * k)), ← zpow_add₀ hπ0, add_neg_cancel, zpow_zero, one_mul]
    push_cast; rfl
  have hβ_gen : K⟮β⟯ = ⊤ := by
    refine top_le_iff.mp (hgen ▸ IntermediateField.adjoin_simple_le_iff.mpr ?_)
    have hcK : ((c⁻¹ : 𝒪[K]ˣ) : K) * ((c : 𝒪[K]ˣ) : K) = 1 := by
      rw [← MulMemClass.coe_mul, ← Units.val_mul, inv_mul_cancel]; rfl
    have hα_eq : α = β * algebraMap K L ((π : K) ^ k * ((c : 𝒪[K]ˣ) : K)) := by
      dsimp only [β]
      rw [mul_assoc, ← map_mul, show ((π : K) ^ (-k) * ((c⁻¹ : 𝒪[K]ˣ) : K)) *
          ((π : K) ^ k * ((c : 𝒪[K]ˣ) : K)) =
          ((π : K) ^ (-k) * (π : K) ^ k) * (((c⁻¹ : 𝒪[K]ˣ) : K) * ((c : 𝒪[K]ˣ) : K)) by ring,
        ← zpow_add₀ hπ0, neg_add_cancel, zpow_zero, hcK, mul_one, map_one, mul_one]
    rw [hα_eq]
    exact mul_mem (IntermediateField.mem_adjoin_simple_self K β)
      (IntermediateField.algebraMap_mem _ _)
  exact ⟨c, β, hu₁_mem, hβ_pow, hβ_gen⟩

private theorem exists_eisenstein_of_pow_eq_of_not_dvd {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hfin : Module.finrank K L = ℓ) {α : L} {γ : K} (hγ : γ ≠ 0)
    (hα : α ^ ℓ = algebraMap K L γ)
    (hndvd : ¬ (ℓ : ℤ) ∣ (normalizedValuation K (Units.mk0 γ hγ)).toAdd) :
    ∃ (f : 𝒪[K][X]) (β₀ : 𝒪[L]), f.IsEisensteinAt 𝓂[K] ∧ f.natDegree = ℓ ∧
      (∀ i, f.coeff i = if i = ℓ then 1 else if i = 0 then f.coeff 0 else 0) ∧
      (f.map (algebraMap 𝒪[K] 𝒪[L])).IsRoot β₀ ∧ K⟮(β₀ : L)⟯ = ⊤ := by
  have : Module.Finite K L := finite_of_valuativeExtension K L
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (R := 𝒪[K])
  have hπ0 : (π : K) ≠ 0 := fun h ↦ hπ.ne_zero (Subtype.ext h)
  set γK : Kˣ := Units.mk0 γ hγ
  set v : ℤ := (normalizedValuation K γK).toAdd
  set u : 𝒪[K]ˣ := (unitsEquivProd hπ γK).2
  have hγ_eq : γ = (π : K) ^ v * (u : K) := by
    have h := congrArg Units.val ((unitsEquivProd hπ).symm_apply_apply γK)
    rw [unitsEquivProd_symm_apply, unitsProdHom_apply, fst_unitsEquivProd] at h
    rw [Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_mk0, Units.coe_map] at h
    exact h.symm
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hv_mod : (v : ZMod ℓ) ≠ 0 := fun h0 ↦ hndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd v ℓ).mp h0)
  let a : ℕ := ((v : ZMod ℓ)⁻¹).val
  obtain ⟨q, hq⟩ : (ℓ : ℤ) ∣ ((a : ℤ) * v - 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
    simp [a, inv_mul_cancel₀ hv_mod]
  set b : ℤ := -q
  have hbez : (a : ℤ) * v + b * (ℓ : ℤ) = 1 := by linarith
  set ϖ₁ : 𝒪[K] := π * (u : 𝒪[K]) ^ a
  have hϖ₁ : Irreducible ϖ₁ := by simpa [ϖ₁, mul_comm] using (irreducible_units_mul (u ^ a)).2 hπ
  set β : L := α ^ a * algebraMap K L ((π : K) ^ b)
  have hβ_pow : β ^ ℓ = algebraMap K L (ϖ₁ : K) := by
    dsimp only [β]
    rw [mul_pow, ← pow_mul, mul_comm a ℓ, pow_mul, hα, ← map_pow (algebraMap K L) γ a,
      ← map_pow (algebraMap K L) ((π : K) ^ b) ℓ, ← map_mul]
    congr 1
    rw [← zpow_natCast ((π : K) ^ b) ℓ, ← zpow_mul, hγ_eq, mul_pow,
      ← zpow_natCast ((π : K) ^ v) a, ← zpow_mul, mul_comm v (a : ℤ), mul_assoc,
      mul_comm ((u : K) ^ a), ← mul_assoc, ← zpow_add₀ hπ0, hbez, zpow_one]
    simp [ϖ₁]
  set f : 𝒪[K][X] := X ^ ℓ - C ϖ₁
  have hf_eis : f.IsEisensteinAt 𝓂[K] := isEisensteinAt_X_pow_sub_C_of_irreducible hϖ₁ hℓ.pos
  have hβ_int : β ∈ 𝒪[L] := by
    rw [integerRing_eq_integralClosure K L]
    refine ⟨f, monic_X_pow_sub_C ϖ₁ hℓ.ne_zero, ?_⟩
    rw [← aeval_def, map_sub, map_pow, aeval_X, aeval_C, hβ_pow]
    exact sub_self _
  set β₀ : 𝒪[L] := ⟨β, hβ_int⟩
  have hroot : (f.map (algebraMap 𝒪[K] 𝒪[L])).IsRoot β₀ := by
    rw [IsRoot, eval_map, ← aeval_def, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero]
    exact Subtype.ext (by simpa [β₀, IsScalarTower.algebraMap_apply 𝒪[K] K L] using hβ_pow)
  have hdeg : f.natDegree = ℓ := natDegree_X_pow_sub_C (a := ϖ₁) (n := ℓ)
  have hgen : K⟮(β₀ : L)⟯ = ⊤ :=
    adjoin_eq_top_of_eisenstein_of_natDegree_eq_finrank hf_eis (hdeg.trans hfin.symm) hroot
  refine ⟨f, β₀, hf_eis, hdeg, fun i ↦ ?_, hroot, hgen⟩
  by_cases hiℓ : i = ℓ
  · subst hiℓ; simp [f, coeff_C, hℓ.ne_zero]
  · by_cases hi0 : i = 0
    · subst hi0; simp [f, hiℓ]
    · simp [f, coeff_C, hiℓ, hi0]

theorem discriminantExponent_of_pow_eq_of_not_dvd {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓK : (ℓ : K) ≠ 0) (hfin : Module.finrank K L = ℓ) {α : L} {γ : K} (hγ : γ ≠ 0)
    (hα : α ^ ℓ = algebraMap K L γ)
    (hndvd : ¬ (ℓ : ℤ) ∣ (normalizedValuation K (Units.mk0 γ hγ)).toAdd)
    [Algebra.IsSeparable K L] :
    IsTotallyRamified K L ∧ discriminantExponent K L = (ℓ - 1) + ℓ * natCastValuation K ℓ hℓK := by
  obtain ⟨f, β₀, hf_eis, hdeg, hcoeff, hroot, hgen⟩ :=
    exists_eisenstein_of_pow_eq_of_not_dvd hℓ hfin hγ hα hndvd
  have htr : IsTotallyRamified K L :=
    isTotallyRamified_of_eisenstein_adjoin_eq_top hf_eis hroot hgen
  refine ⟨htr, ?_⟩
  rw [discriminantExponent_eq_inertiaDegree_mul_differentExponent, htr.inertiaDegree_eq_one,
    one_mul]
  have hdiff := natCast_differentExponent_eq_iInf_of_eisenstein_adjoin_eq_top f hf_eis β₀ hroot hgen
  have he : ramificationIndex K L = ℓ :=
    (isTotallyRamified_iff_ramificationIndex_eq_finrank K L).mp htr |>.trans hfin
  have hterm_eq : ∀ {m : ℕ}, m + 1 = ℓ → f.coeff (m + 1) = 1 →
      ramificationIndex K L •
          IsDiscreteValuationRing.addVal 𝒪[K] (f.coeff (m + 1) * ((m : 𝒪[K]) + 1)) + (m : ℕ∞) =
        ((ℓ - 1 + ℓ * natCastValuation K ℓ hℓK : ℕ) : ℕ∞) := by
    intro m hm hc
    have hm1 : m = ℓ - 1 := by omega
    have hcast : ((m : 𝒪[K]) + 1) = (ℓ : 𝒪[K]) := by
      rw [← Nat.cast_one, ← Nat.cast_add, hm]
    rw [hc, one_mul, hcast, he, TauCeti.IsDiscreteValuationRing.addVal_natCast K ℓ hℓK,
      nsmul_eq_mul, hm1]
    norm_cast; omega
  have hval : ∀ i : Fin f.natDegree,
      ((ℓ - 1 + ℓ * natCastValuation K ℓ hℓK : ℕ) : ℕ∞) ≤
        ramificationIndex K L •
          IsDiscreteValuationRing.addVal 𝒪[K] (f.coeff (i + 1) * (i + 1)) + (i : ℕ) := by
    intro i
    by_cases hil : (i : ℕ) + 1 = ℓ
    · exact (hterm_eq hil (by simp [hcoeff, hil])).symm.le
    · have hc : f.coeff ((i : ℕ) + 1) = 0 := by simp [hcoeff, hil]
      simp [hc, hℓ.ne_zero, he]
  let j : Fin f.natDegree := ⟨ℓ - 1, by rw [hdeg]; exact Nat.sub_lt hℓ.pos zero_lt_one⟩
  have hj1 : (j : ℕ) + 1 = ℓ := Nat.sub_add_cancel hℓ.pos
  have hj_eq := hterm_eq hj1 (by simp [hcoeff, hj1])
  have hinf : (differentExponent K L : ℕ∞) =
      ((ℓ - 1 + ℓ * natCastValuation K ℓ hℓK : ℕ) : ℕ∞) := by
    rw [hdiff]
    exact le_antisymm (hj_eq ▸ iInf_le _ j) (le_iInf hval)
  exact_mod_cast hinf

theorem discriminantExponent_of_pow_eq_of_not_dvd_of_isPrimitiveRoot {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓK : (ℓ : K) ≠ 0) (hfin : Module.finrank K L = ℓ) {α : L} {γ ζ : K} (hγ : γ ≠ 0)
    (hα : α ^ ℓ = algebraMap K L γ) (hζ : IsPrimitiveRoot ζ ℓ)
    (hndvd : ¬ (ℓ : ℤ) ∣ (normalizedValuation K (Units.mk0 γ hγ)).toAdd)
    [Algebra.IsSeparable K L] :
    IsTotallyRamified K L ∧
      discriminantExponent K L = (ℓ - 1) * (ℓ * kummerLevel K ℓ hℓK + 1) := by
  obtain ⟨htr, hd⟩ := discriminantExponent_of_pow_eq_of_not_dvd hℓ hℓK hfin hγ hα hndvd
  exact ⟨htr, by rw [hd, ← mul_kummerLevel_eq_natCastValuation hℓ hℓK hζ]; ring⟩

theorem discriminantExponent_of_pow_eq_of_not_dvd_of_notMem {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓK : (ℓ : K) ≠ 0) (hfin : Module.finrank K L = ℓ) {α : L} {γ : K} (hγ : γ ≠ 0)
    (hα : α ^ ℓ = algebraMap K L γ) (hnotMem : (ℓ : 𝒪[K]) ∉ 𝓂[K])
    (hndvd : ¬ (ℓ : ℤ) ∣ (normalizedValuation K (Units.mk0 γ hγ)).toAdd)
    [Algebra.IsSeparable K L] :
    IsTotallyRamified K L ∧ discriminantExponent K L = ℓ - 1 := by
  obtain ⟨htr, hd⟩ := discriminantExponent_of_pow_eq_of_not_dvd hℓ hℓK hfin hγ hα hndvd
  have hv0 : natCastValuation K ℓ hℓK = 0 :=
    (natCastValuation_eq_zero_iff K ℓ hℓK).mpr (IsLocalRing.notMem_maximalIdeal.mp hnotMem)
  exact ⟨htr, by rw [hd, hv0, mul_zero, add_zero]⟩

theorem isUnramified_of_pow_eq_of_dvd_of_notMem {ℓ : ℕ}
    {α : L} {γ : K} (hγ : γ ≠ 0) (hα : α ^ ℓ = algebraMap K L γ) (hgen : K⟮α⟯ = ⊤)
    (hdvd : (ℓ : ℤ) ∣ (normalizedValuation K (Units.mk0 γ hγ)).toAdd)
    (hnotMem : (ℓ : 𝒪[K]) ∉ 𝓂[K]) :
    IsUnramified K L := by
  have hchar : ¬ ringChar 𝓀[K] ∣ ℓ :=
    (IsLocalRing.isUnit_natCast_iff_not_dvd (R := 𝒪[K])).mp
      (IsLocalRing.notMem_maximalIdeal.mp hnotMem)
  exact isUnramified_of_adjoin_eq_top_of_pow_eq (a := Units.mk0 γ hγ) hchar hgen hα hdvd

theorem isUnramified_and_discriminantExponent_of_pow_eq_of_dvd_of_notMem {ℓ : ℕ}
    {α : L} {γ : K} (hγ : γ ≠ 0) (hα : α ^ ℓ = algebraMap K L γ) (hgen : K⟮α⟯ = ⊤)
    (hdvd : (ℓ : ℤ) ∣ (normalizedValuation K (Units.mk0 γ hγ)).toAdd)
    (hnotMem : (ℓ : 𝒪[K]) ∉ 𝓂[K]) [Algebra.IsSeparable K L] :
    IsUnramified K L ∧ discriminantExponent K L = 0 := by
  have hunr := isUnramified_of_pow_eq_of_dvd_of_notMem hγ hα hgen hdvd hnotMem
  exact ⟨hunr, (discriminantExponent_eq_zero_iff K L).mpr hunr⟩

theorem isUnramified_of_pow_eq_of_kummerDefect_eq {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓK : (ℓ : K) ≠ 0) (hfin : Module.finrank K L = ℓ) {α : L} {γ ζ : K}
    (hα : α ^ ℓ = algebraMap K L γ) (hgen : K⟮α⟯ = ⊤) (hζ : IsPrimitiveRoot ζ ℓ)
    {π : 𝒪[K]} (hπ : Irreducible π) {k : ℤ} {u : 𝒪[K]ˣ}
    (hγ_eq : γ = (π : K) ^ ((ℓ : ℤ) * k) * (u : K))
    (hs : kummerDefect K ℓ hℓK u = ℓ * kummerLevel K ℓ hℓK) :
    IsUnramified K L := by
  have : Module.Finite K L := finite_of_valuativeExtension K L
  rcases eq_or_ne (kummerLevel K ℓ hℓK) 0 with he0 | he_pos
  · have hnotMem : (ℓ : 𝒪[K]) ∉ 𝓂[K] := (kummerLevel_eq_zero_iff hℓ hℓK hζ).mp he0
    have hπ0 : (π : K) ≠ 0 := fun h ↦ hπ.ne_zero (Subtype.ext h)
    have hγ0 : γ ≠ 0 := by
      rw [hγ_eq]; exact mul_ne_zero (zpow_ne_zero _ hπ0) (fun h ↦ u.ne_zero (Subtype.ext h))
    have hdvd : (ℓ : ℤ) ∣ (normalizedValuation K (Units.mk0 γ hγ0)).toAdd := by
      refine ⟨k, ?_⟩
      have h1 : Units.mk0 γ hγ0 = Units.mk0 (π : K) hπ0 ^ ((ℓ : ℤ) * k) *
          Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) u := Units.ext (by simpa using hγ_eq)
      rw [h1, map_mul, map_zpow, normalizedValuation_irreducible hπ,
        normalizedValuation_integerUnits, mul_one]
      simp
    exact isUnramified_of_pow_eq_of_dvd_of_notMem hγ0 hα hgen hdvd hnotMem
  have he : 0 < kummerLevel K ℓ hℓK := Nat.pos_of_ne_zero he_pos
  have hℓ_mem : (ℓ : 𝒪[K]) ∈ 𝓂[K] := (kummerLevel_pos_iff hℓ hℓK hζ).mp he
  obtain ⟨c, β, hu₁_mem, hβ_pow, hβ_gen⟩ :=
    exists_normalized_unit_root hℓK hα hgen hπ hγ_eq
  set u₁ : 𝒪[K]ˣ := u * (c⁻¹) ^ ℓ
  rw [hs] at hu₁_mem
  have hu₁_not_pow : u₁ ∉ (powMonoidHom ℓ : 𝒪[K]ˣ →* 𝒪[K]ˣ).range := by
    rintro ⟨v, hv⟩
    have hv0 : ((v : 𝒪[K]) : K) ≠ 0 := fun h ↦ v.ne_zero (Subtype.ext h)
    have hβv : (β / algebraMap K L ((v : 𝒪[K]) : K)) ^ ℓ = 1 := by
      rw [div_pow, hβ_pow, ← hv, powMonoidHom_apply, Units.val_pow_eq_pow_val,
        SubmonoidClass.coe_pow, map_pow,
        div_self (pow_ne_zero _ ((map_ne_zero_iff _ (algebraMap K L).injective).mpr hv0))]
    have : NeZero ℓ := ⟨hℓ.ne_zero⟩
    obtain ⟨j, -, hj⟩ := (hζ.map_of_injective (algebraMap K L).injective).eq_pow_of_pow_eq_one hβv
    have hβ_mem : β ∈ (⊥ : IntermediateField K L) := by
      have hvL : algebraMap K L ((v : 𝒪[K]) : K) ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap K L).injective).mpr hv0
      rw [show β = algebraMap K L (ζ ^ j * (v : K)) by
        rw [map_mul, map_pow, hj, div_mul_cancel₀ _ hvL]]
      exact IntermediateField.algebraMap_mem _ _
    have hbot : (⊤ : IntermediateField K L) = ⊥ :=
      (top_le_iff.mp (hβ_gen ▸ IntermediateField.adjoin_simple_le_iff.mpr hβ_mem)).symm
    have hfin1 : Module.finrank K L = 1 := by
      rw [← IntermediateField.finrank_top', hbot, IntermediateField.finrank_bot]
    exact hℓ.one_lt.ne' (hfin.symm.trans hfin1)
  have hu₁_notMem : (u₁ : 𝒪[K]) - 1 ∉ 𝓂[K] ^ (ℓ * kummerLevel K ℓ hℓK + 1) :=
    fun h ↦ hu₁_not_pow (mem_range_powMonoidHom_integerUnits_of_sub_one_mem hℓ hℓK hζ h)
  set ζ₀ : 𝒪[K] := (integerUnitOfIsPrimitiveRoot hℓ.pos hζ : 𝒪[K])
  set lam : 𝒪[K] := 1 - ζ₀
  have hlam_ne : lam ≠ 0 := one_sub_integerUnit_ne_zero hℓ.one_lt hζ
  have hlam_val : IsDiscreteValuationRing.addVal 𝒪[K] lam = (kummerLevel K ℓ hℓK : ℕ∞) :=
    addVal_one_sub_eq_kummerLevel hℓ hℓK hζ
  have hlam_mem : lam ∈ 𝓂[K] := by
    rw [← pow_one 𝓂[K], TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal,
      hlam_val]
    exact_mod_cast he
  have hlam_pow_val : IsDiscreteValuationRing.addVal 𝒪[K] (lam ^ ℓ) =
      ((ℓ * kummerLevel K ℓ hℓK : ℕ) : ℕ∞) := by
    rw [IsDiscreteValuationRing.addVal_pow, hlam_val, nsmul_eq_mul, Nat.cast_mul]
  have hu₁_val : IsDiscreteValuationRing.addVal 𝒪[K] ((u₁ : 𝒪[K]) - 1) =
      ((ℓ * kummerLevel K ℓ hℓK : ℕ) : ℕ∞) :=
    addVal_sub_eq_of_mem_notMem hu₁_mem hu₁_notMem
  obtain ⟨w_raw, hw_raw⟩ := (IsDiscreteValuationRing.addVal_le_iff_dvd).mp
    (hlam_pow_val.trans hu₁_val.symm).le
  have hlam_sub_val : IsDiscreteValuationRing.addVal 𝒪[K] (lam ^ (ℓ - 1)) =
      ((natCastValuation K ℓ hℓK : ℕ) : ℕ∞) := by
    rw [IsDiscreteValuationRing.addVal_pow, hlam_val, nsmul_eq_mul, ← Nat.cast_mul,
      mul_kummerLevel_eq_natCastValuation hℓ hℓK hζ]
  have hℓ_val : IsDiscreteValuationRing.addVal 𝒪[K] (ℓ : 𝒪[K]) =
      ((natCastValuation K ℓ hℓK : ℕ) : ℕ∞) :=
    TauCeti.IsDiscreteValuationRing.addVal_natCast K ℓ hℓK
  obtain ⟨u₀_raw, hu₀_raw⟩ := (IsDiscreteValuationRing.addVal_le_iff_dvd).mp
    (hlam_sub_val.trans hℓ_val.symm).le
  have hu₀_unit : IsUnit u₀_raw := by
    by_contra hnc
    have hu0_pos : (1 : ℕ∞) ≤ IsDiscreteValuationRing.addVal 𝒪[K] u₀_raw := by
      simpa [pow_one] using (TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal
        (x := u₀_raw) (n := 1)).mp
        (by simpa [pow_one] using (IsLocalRing.mem_maximalIdeal _).mpr hnc)
    have hadd_le : (natCastValuation K ℓ hℓK : ℕ∞) + 1 ≤ (natCastValuation K ℓ hℓK : ℕ∞) := by
      calc
        (natCastValuation K ℓ hℓK : ℕ∞) + 1 ≤
            IsDiscreteValuationRing.addVal 𝒪[K] (lam ^ (ℓ - 1)) +
              IsDiscreteValuationRing.addVal 𝒪[K] u₀_raw := by
              rw [hlam_sub_val]; exact add_le_add le_rfl hu0_pos
        _ = (natCastValuation K ℓ hℓK : ℕ∞) := by
              rw [← IsDiscreteValuationRing.addVal_mul, ← hu₀_raw, hℓ_val]
    norm_cast at hadd_le; omega
  let c_coeff : ℕ → 𝒪[K] := fun j ↦
    if j = 0 then -w_raw else
    if j = 1 then u₀_raw else
    if j < ℓ then ((ℓ.choose j / ℓ : ℕ) : 𝒪[K]) * u₀_raw * lam ^ (j - 1) else 0
  set P : 𝒪[K][X] := X ^ ℓ + ∑ j ∈ Finset.range ℓ, C (c_coeff j) * X ^ j
  have hlam_poly : C (lam ^ ℓ) * P =
      (1 + C lam * X) ^ ℓ - 1 - C (w_raw * lam ^ ℓ) := by
    ext n : 2
    have hbinom_coeff : ((1 + C lam * X) ^ ℓ).coeff n = (ℓ.choose n : 𝒪[K]) * lam ^ n := by
      rw [add_comm 1 _, add_pow, ← lcoeff_apply, map_sum]
      simp only [lcoeff_apply, one_pow, mul_one, mul_pow, ← C_pow]
      rw [Finset.sum_eq_single n (fun b _ hbn ↦ ?_) (fun hn ↦ ?_)]
      · rw [coeff_mul_natCast, coeff_C_mul_X_pow, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
          mul_comm]
      · rw [coeff_mul_natCast, coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hbn,
          zero_mul]
      · rw [Finset.mem_range, not_lt, Nat.succ_le_iff] at hn
        rw [Nat.choose_eq_zero_of_lt hn, Nat.cast_zero, mul_zero, coeff_zero]
    have hsum_coeff : (∑ j ∈ Finset.range ℓ, C (c_coeff j) * X ^ j).coeff n =
        if n < ℓ then c_coeff n else 0 := by
      rw [← lcoeff_apply, map_sum]
      simp [lcoeff_apply]
    dsimp only [P]
    rw [mul_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_pow, hsum_coeff,
      coeff_sub, coeff_sub, hbinom_coeff, coeff_one, coeff_C]
    rcases lt_trichotomy n ℓ with hn | rfl | hn
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn.ne, mul_zero, zero_add,
        ite_eq_left_iff.mpr fun h ↦ absurd hn h]
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [c_coeff, mul_comm w_raw]
      · simp only [hn0, ↓reduceIte, sub_zero]
        rcases eq_or_ne n 1 with rfl | hn1
        · simp only [c_coeff, ↓reduceIte, one_ne_zero, Nat.choose_one_right, pow_one]
          calc
            lam ^ ℓ * u₀_raw = lam * (lam ^ (ℓ - 1) * u₀_raw) := by
              rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hℓ.pos]
            _ = (ℓ : 𝒪[K]) * lam := by rw [← hu₀_raw, mul_comm]
        · have hdvd_ch : ℓ ∣ ℓ.choose n := hℓ.dvd_choose_self hn0 hn
          have hch : (ℓ.choose n : 𝒪[K]) = ((ℓ.choose n / ℓ : ℕ) : 𝒪[K]) * (ℓ : 𝒪[K]) := by
            rw [← Nat.cast_mul, Nat.div_mul_cancel hdvd_ch]
          have hpow : lam ^ ℓ * lam ^ (n - 1) = lam ^ (ℓ - 1) * lam ^ n := by
            rw [← pow_add, ← pow_add, show ℓ + (n - 1) = (ℓ - 1) + n by omega]
          have hcn : c_coeff n = ((ℓ.choose n / ℓ : ℕ) : 𝒪[K]) * u₀_raw * lam ^ (n - 1) := by
            simp [c_coeff, hn0, hn1, hn]
          rw [hcn, hch, hu₀_raw]
          calc
            lam ^ ℓ * (((ℓ.choose n / ℓ : ℕ) : 𝒪[K]) * u₀_raw * lam ^ (n - 1))
                = ((ℓ.choose n / ℓ : ℕ) : 𝒪[K]) * u₀_raw * (lam ^ ℓ * lam ^ (n - 1)) := by ring
            _ = ((ℓ.choose n / ℓ : ℕ) : 𝒪[K]) * (lam ^ (ℓ - 1) * u₀_raw) * lam ^ n := by
                  rw [hpow]; ring
    · simp [hℓ.ne_zero]
    · have hn0 : n ≠ 0 := by omega
      simp [hn.ne', hn.not_gt, hn0, Nat.choose_eq_zero_of_lt hn]
  have hP_monic : P.Monic := monic_X_pow_add <| (degree_sum_le _ _).trans_lt <|
    (Finset.sup_lt_iff (WithBot.bot_lt_coe ℓ)).mpr fun j hj ↦
      (degree_C_mul_X_pow_le _ _).trans_lt (Nat.cast_lt.mpr (Finset.mem_range.mp hj))
  have hlam_K_ne : (lam : K) ≠ 0 := fun h ↦ hlam_ne (Subtype.ext h)
  set η : L := (β - 1) / algebraMap K L (lam : K)
  have hβ_eta : β = 1 + algebraMap K L (lam : K) * η := by
    dsimp only [η]
    rw [mul_div_cancel₀ _ ((map_ne_zero_iff _ (algebraMap K L).injective).mpr hlam_K_ne),
      add_sub_cancel]
  have hP_eta_OK : aeval η P = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero ℓ
      ((map_ne_zero_iff _ (algebraMap K L).injective).mpr hlam_K_ne))
    rw [mul_zero]
    have hev := congrArg (aeval η) hlam_poly
    simp only [map_mul, map_sub, map_add, map_pow, map_one, aeval_C, aeval_X] at hev
    have hcoe_L : ∀ x : 𝒪[K], algebraMap 𝒪[K] L x = algebraMap K L (x : K) := fun _ ↦ rfl
    simp only [hcoe_L] at hev
    rw [hev, ← hβ_eta, hβ_pow, ← map_pow, ← map_mul, ← map_one (algebraMap K L), ← map_sub]
    have hu₁_eq : ((u₁ : 𝒪[K]) : K) - 1 = (w_raw : K) * (lam : K) ^ ℓ := by
      have h := congrArg (fun x : 𝒪[K] ↦ (x : K)) hw_raw
      push_cast at h
      rw [h, mul_comm]
    rw [hu₁_eq, sub_self]
  have hη_int : η ∈ 𝒪[L] := by
    rw [integerRing_eq_integralClosure K L]
    exact ⟨P, hP_monic, aeval_def η P ▸ hP_eta_OK⟩
  set η₀ : 𝒪[L] := ⟨η, hη_int⟩
  have hP_eta : aeval η₀ P = 0 := Subtype.ext <| by
    have h1 : ((aeval η₀ P : 𝒪[L]) : L) = aeval (η₀ : L) P := by
      change algebraMap 𝒪[L] L (aeval η₀ P) = aeval (algebraMap 𝒪[L] L η₀) P
      exact (aeval_algebraMap_apply L η₀ P).symm
    exact h1.trans hP_eta_OK
  have hη_gen : IntermediateField.adjoin K {algebraMap 𝒪[L] L η₀} = ⊤ := by
    refine top_le_iff.mp (hβ_gen ▸ IntermediateField.adjoin_simple_le_iff.mpr ?_)
    change β ∈ K⟮(η₀ : L)⟯
    rw [show β = 1 + algebraMap K L (lam : K) * (η₀ : L) from hβ_eta]
    exact add_mem (one_mem _) (mul_mem (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.mem_adjoin_simple_self K _))
  have hder_unit : IsUnit (aeval η₀ (derivative P)) := by
    have hder : derivative P = C (ℓ : 𝒪[K]) * X ^ (ℓ - 1) +
        ∑ j ∈ Finset.range ℓ, C ((j : 𝒪[K]) * c_coeff j) * X ^ (j - 1) := by
      simp only [P, derivative_add, derivative_X_pow, derivative_sum, derivative_C_mul_X_pow,
        C_eq_natCast]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm (c_coeff j)]
    have hmem_mL : aeval η₀ (derivative P) - algebraMap 𝒪[K] 𝒪[L] u₀_raw ∈ 𝓂[L] := by
      rw [hder, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hℓ.one_lt)]
      have h1_term : C ((1 : ℕ) * c_coeff 1) * X ^ (1 - 1) = C u₀_raw := by simp [c_coeff]
      rw [h1_term, map_add, map_add, aeval_C]
      have hsub_eq : aeval η₀ (C (ℓ : 𝒪[K]) * X ^ (ℓ - 1)) +
          (algebraMap 𝒪[K] 𝒪[L] u₀_raw +
            aeval η₀ (∑ x ∈ (Finset.range ℓ).erase 1, C ((x : 𝒪[K]) * c_coeff x) * X ^ (x - 1))) -
          algebraMap 𝒪[K] 𝒪[L] u₀_raw =
          algebraMap 𝒪[K] 𝒪[L] (ℓ : 𝒪[K]) * η₀ ^ (ℓ - 1) +
            ∑ x ∈ (Finset.range ℓ).erase 1,
              algebraMap 𝒪[K] 𝒪[L] ((x : 𝒪[K]) * c_coeff x) * η₀ ^ (x - 1) := by
        simp only [map_mul, map_pow, map_sum, aeval_C, aeval_X]; ring
      rw [hsub_eq]
      refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ (algebraMap_mem_maximalIdeal hℓ_mem)) ?_
      refine Ideal.sum_mem _ fun j hj ↦ ?_
      obtain ⟨hj1, hjℓ⟩ := Finset.mem_erase.mp hj
      rw [Finset.mem_range] at hjℓ
      rcases eq_or_ne j 0 with rfl | hj0
      · simp
      · have hc_mem : c_coeff j ∈ 𝓂[K] := by
          have hcj : c_coeff j = ((ℓ.choose j / ℓ : ℕ) : 𝒪[K]) * u₀_raw * lam ^ (j - 1) := by
            simp [c_coeff, hj0, hj1, hjℓ]
          rw [hcj]
          exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ hlam_mem _ (by omega))
        exact Ideal.mul_mem_right _ _ (algebraMap_mem_maximalIdeal (Ideal.mul_mem_left _ _ hc_mem))
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit,
      show residue 𝒪[L] (aeval η₀ (derivative P)) = residue 𝒪[L] (algebraMap 𝒪[K] 𝒪[L] u₀_raw) by
        rwa [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff],
      IsLocalRing.residue_ne_zero_iff_isUnit]
    exact hu₀_unit.map (algebraMap 𝒪[K] 𝒪[L])
  exact isUnramified_of_adjoin_eq_top_of_isUnit_aeval_derivative hη_gen hP_eta hder_unit

theorem isUnramified_and_discriminantExponent_of_pow_eq_of_kummerDefect_eq {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓK : (ℓ : K) ≠ 0) (hfin : Module.finrank K L = ℓ) {α : L} {γ ζ : K}
    (hα : α ^ ℓ = algebraMap K L γ) (hgen : K⟮α⟯ = ⊤) (hζ : IsPrimitiveRoot ζ ℓ)
    {π : 𝒪[K]} (hπ : Irreducible π) {k : ℤ} {u : 𝒪[K]ˣ}
    (hγ_eq : γ = (π : K) ^ ((ℓ : ℤ) * k) * (u : K))
    (hs : kummerDefect K ℓ hℓK u = ℓ * kummerLevel K ℓ hℓK)
    [Algebra.IsSeparable K L] :
    IsUnramified K L ∧ discriminantExponent K L = 0 := by
  have hunr := isUnramified_of_pow_eq_of_kummerDefect_eq hℓ hℓK hfin hα hgen hζ hπ hγ_eq hs
  exact ⟨hunr, (discriminantExponent_eq_zero_iff K L).mpr hunr⟩

theorem isTotallyRamified_and_discriminantExponent_of_pow_eq_of_kummerDefect_lt {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hℓK : (ℓ : K) ≠ 0) (hfin : Module.finrank K L = ℓ) {α : L} {γ ζ : K}
    (hα : α ^ ℓ = algebraMap K L γ) (hgen : K⟮α⟯ = ⊤) (hζ : IsPrimitiveRoot ζ ℓ)
    {π : 𝒪[K]} (hπ : Irreducible π) {k : ℤ} {u : 𝒪[K]ˣ}
    (hγ_eq : γ = (π : K) ^ ((ℓ : ℤ) * k) * (u : K))
    (hlt : kummerDefect K ℓ hℓK u < ℓ * kummerLevel K ℓ hℓK)
    [Algebra.IsSeparable K L] :
    IsTotallyRamified K L ∧
      discriminantExponent K L =
        (ℓ - 1) * (ℓ * kummerLevel K ℓ hℓK - kummerDefect K ℓ hℓK u + 1) := by
  have : Module.Finite K L := finite_of_valuativeExtension K L
  set e₁ : ℕ := kummerLevel K ℓ hℓK
  set s : ℕ := kummerDefect K ℓ hℓK u
  have he : 0 < e₁ := Nat.pos_of_ne_zero fun h0 ↦ by simp [e₁, s, h0] at hlt
  have hs1 : 1 ≤ s := one_le_kummerDefect hℓ hℓK he u
  have hndvd_s : ¬ ℓ ∣ s := not_dvd_kummerDefect_of_lt hℓ hℓK hlt
  obtain ⟨c, β, hu₁_mem, hβ_pow, hβ_gen⟩ :=
    exists_normalized_unit_root hℓK hα hgen hπ hγ_eq
  set u₁ : 𝒪[K]ˣ := u * (c⁻¹) ^ ℓ
  have hc_inv : (c : 𝒪[K]) * ((c⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) = 1 := by exact_mod_cast Units.mul_inv c
  have hu₁_notMem : (u₁ : 𝒪[K]) - 1 ∉ 𝓂[K] ^ (s + 1) := fun hmem ↦ by
    have hs_succ : s + 1 ≤ s := (le_kummerDefect_iff hℓK).mpr ⟨hlt, c, by
      have heq : (u : 𝒪[K]) - (c : 𝒪[K]) ^ ℓ = (c : 𝒪[K]) ^ ℓ * ((u₁ : 𝒪[K]) - 1) := by
        push_cast [u₁]
        calc
          (u : 𝒪[K]) - (c : 𝒪[K]) ^ ℓ
              = (u : 𝒪[K]) * ((c : 𝒪[K]) * ((c⁻¹ : 𝒪[K]ˣ) : 𝒪[K])) ^ ℓ - (c : 𝒪[K]) ^ ℓ := by
                  rw [hc_inv, one_pow, mul_one]
          _ = (c : 𝒪[K]) ^ ℓ * ((u : 𝒪[K]) * ((c⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) ^ ℓ - 1) := by ring
      exact heq ▸ Ideal.mul_mem_left _ _ hmem⟩
    omega
  have hu₁_val : IsDiscreteValuationRing.addVal 𝒪[K] ((u₁ : 𝒪[K]) - 1) = (s : ℕ∞) :=
    addVal_sub_eq_of_mem_notMem hu₁_mem hu₁_notMem
  have hβ_int : β ∈ 𝒪[L] := by
    rw [integerRing_eq_integralClosure K L]
    refine ⟨X ^ ℓ - C (u₁ : 𝒪[K]), monic_X_pow_sub_C _ hℓ.ne_zero, ?_⟩
    rw [← aeval_def, map_sub, map_pow, aeval_X, aeval_C, hβ_pow]
    exact sub_self _
  have hβ_unit : IsUnit (⟨β, hβ_int⟩ : 𝒪[L]) := (isUnit_pow_iff hℓ.ne_zero).mp <| by
    have hpow_eq : (⟨β, hβ_int⟩ : 𝒪[L]) ^ ℓ = algebraMap 𝒪[K] 𝒪[L] (u₁ : 𝒪[K]) :=
      Subtype.ext (by simpa [IsScalarTower.algebraMap_apply 𝒪[K] K L] using hβ_pow)
    exact hpow_eq ▸ u₁.isUnit.map (algebraMap 𝒪[K] 𝒪[L])
  set β₀ : 𝒪[L] := (hβ_unit.unit : 𝒪[L])
  have hβ₀_coe : (β₀ : L) = β := rfl
  have hβ₀_pow : β₀ ^ ℓ = algebraMap 𝒪[K] 𝒪[L] (u₁ : 𝒪[K]) :=
    Subtype.ext (by simpa [β₀, IsScalarTower.algebraMap_apply 𝒪[K] K L] using hβ_pow)
  set ζ₀ : 𝒪[K] := (integerUnitOfIsPrimitiveRoot hℓ.pos hζ : 𝒪[K])
  have hζ₀L : IsPrimitiveRoot (algebraMap 𝒪[K] 𝒪[L] ζ₀) ℓ := by
    have h := hζ.map_of_injective (algebraMap K L).injective
    rw [IsPrimitiveRoot.iff_def] at h ⊢
    exact ⟨Subtype.ext (by simpa [ζ₀, IsScalarTower.algebraMap_apply 𝒪[K] K L] using h.1),
      fun l hl ↦ h.2 l (by
        simpa [ζ₀, IsScalarTower.algebraMap_apply 𝒪[K] K L] using
          congrArg (fun x : 𝒪[L] ↦ (x : L)) hl)⟩
  have hfact_prod : β₀ ^ ℓ - 1 =
      ∏ j ∈ Finset.range ℓ, (β₀ - algebraMap 𝒪[K] 𝒪[L] ζ₀ ^ j) := by
    simpa [Polynomial.eval_prod, map_pow] using
      congrArg (Polynomial.eval β₀) (X_pow_sub_C_eq_prod hζ₀L hℓ.pos (one_pow ℓ))
  have hprod_val : IsDiscreteValuationRing.addVal 𝒪[L]
      (∏ j ∈ Finset.range ℓ, (β₀ - algebraMap 𝒪[K] 𝒪[L] ζ₀ ^ j)) =
      ((ramificationIndex K L * s : ℕ) : ℕ∞) := by
    rw [← hfact_prod, hβ₀_pow, ← map_one (algebraMap 𝒪[K] 𝒪[L]), ← map_sub,
      addVal_algebraMap, hu₁_val, nsmul_eq_mul, Nat.cast_mul]
  have hζ_j_val : ∀ j ∈ Finset.Ico 1 ℓ,
      IsDiscreteValuationRing.addVal 𝒪[L] (1 - algebraMap 𝒪[K] 𝒪[L] ζ₀ ^ j) =
        ((ramificationIndex K L * e₁ : ℕ) : ℕ∞) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    obtain ⟨w, hw⟩ := associated_one_sub_pow_of_isPrimitiveRoot hℓ hζ hj.1 hj.2
    rw [← map_pow, ← map_one (algebraMap 𝒪[K] 𝒪[L]), ← map_sub, ← hw, map_mul,
      IsDiscreteValuationRing.addVal_mul, addVal_algebraMap,
      addVal_one_sub_eq_kummerLevel hℓ hℓK hζ,
      (IsDiscreteValuationRing.addVal_eq_zero_iff).mpr (w.isUnit.map _), add_zero, nsmul_eq_mul,
      Nat.cast_mul]
  set v_b : ℕ∞ := IsDiscreteValuationRing.addVal 𝒪[L] (β₀ - 1)
  have hv_lt : v_b < ((ramificationIndex K L * e₁ : ℕ) : ℕ∞) := by
    by_contra! hle
    have hterm_ge : ∀ j ∈ Finset.range ℓ,
        ((ramificationIndex K L * e₁ : ℕ) : ℕ∞) ≤
          IsDiscreteValuationRing.addVal 𝒪[L] (β₀ - algebraMap 𝒪[K] 𝒪[L] ζ₀ ^ j) := by
      intro j hj
      rcases eq_or_ne j 0 with rfl | hj0
      · simpa using hle
      · rw [show β₀ - algebraMap 𝒪[K] 𝒪[L] ζ₀ ^ j =
            (β₀ - 1) + (1 - algebraMap 𝒪[K] 𝒪[L] ζ₀ ^ j) by ring]
        refine le_trans (le_min hle ?_) (AddValuation.map_add _ _ _)
        rw [hζ_j_val j (Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hj0, Finset.mem_range.mp hj⟩)]
    have hsum_ge : ((ℓ * (ramificationIndex K L * e₁) : ℕ) : ℕ∞) ≤
        IsDiscreteValuationRing.addVal 𝒪[L]
          (∏ j ∈ Finset.range ℓ, (β₀ - algebraMap 𝒪[K] 𝒪[L] ζ₀ ^ j)) := by
      rw [AddValuation.map_prod, show ((ℓ * (ramificationIndex K L * e₁) : ℕ) : ℕ∞) =
          ∑ _j ∈ Finset.range ℓ, ((ramificationIndex K L * e₁ : ℕ) : ℕ∞) by
            simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_mul]]
      exact Finset.sum_le_sum hterm_ge
    rw [hprod_val] at hsum_ge
    norm_cast at hsum_ge
    have he_pos : 0 < ramificationIndex K L := ramificationIndex_pos
    nlinarith
  have hvb_ne_top : v_b ≠ ⊤ := fun h ↦ not_lt_of_ge le_top (h ▸ hv_lt)
  obtain ⟨v₀, hv₀⟩ := ENat.ne_top_iff_exists.mp hvb_ne_top
  have hfactor_val : ∀ j ∈ Finset.range ℓ,
      IsDiscreteValuationRing.addVal 𝒪[L] (β₀ - algebraMap 𝒪[K] 𝒪[L] ζ₀ ^ j) = (v₀ : ℕ∞) := by
    intro j hj
    rcases eq_or_ne j 0 with rfl | hj0
    · simpa [v_b] using hv₀.symm
    · rw [show β₀ - algebraMap 𝒪[K] 𝒪[L] ζ₀ ^ j =
          (β₀ - 1) + (1 - algebraMap 𝒪[K] 𝒪[L] ζ₀ ^ j) by ring]
      have hv_lt_j : IsDiscreteValuationRing.addVal 𝒪[L] (β₀ - 1) <
          IsDiscreteValuationRing.addVal 𝒪[L] (1 - algebraMap 𝒪[K] 𝒪[L] ζ₀ ^ j) := by
        rw [hζ_j_val j (Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hj0, Finset.mem_range.mp hj⟩)]
        exact hv_lt
      exact (addVal_add_eq_left_of_lt hv_lt_j).trans hv₀.symm
  have he_s_eq : ramificationIndex K L * s = ℓ * v₀ := by
    have h := hprod_val
    rw [AddValuation.map_prod, Finset.sum_congr rfl hfactor_val, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, ← Nat.cast_mul] at h
    exact_mod_cast h.symm
  have hdvd_e : ℓ ∣ ramificationIndex K L :=
    (hℓ.dvd_mul.mp ⟨v₀, he_s_eq⟩).resolve_right hndvd_s
  have he_le : ramificationIndex K L ≤ ℓ := by
    rw [← hfin, ← ramificationIndex_mul_inertiaDegree (K := K) (L := L)]
    exact Nat.le_mul_of_pos_right _ inertiaDegree_pos
  have he_eq : ramificationIndex K L = ℓ :=
    Nat.le_antisymm he_le (Nat.le_of_dvd ramificationIndex_pos hdvd_e)
  have hv₀_eq : v₀ = s := mul_left_cancel₀ hℓ.ne_zero (by rw [← he_s_eq, he_eq])
  have hβ₁_val : IsDiscreteValuationRing.addVal 𝒪[L] (β₀ - 1) = (s : ℕ∞) := hv₀_eq ▸ hv₀.symm
  have htr : IsTotallyRamified K L :=
    (isTotallyRamified_iff_ramificationIndex_eq_finrank K L).mpr (he_eq.trans hfin.symm)
  refine ⟨htr, ?_⟩
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hs_mod : (s : ZMod ℓ) ≠ 0 := fun h0 ↦ hndvd_s ((ZMod.natCast_eq_zero_iff s ℓ).mp h0)
  let a : ℕ := ((s : ZMod ℓ)⁻¹).val
  have ha_pos : 1 ≤ a := by
    by_contra! ha0
    exact hs_mod (inv_eq_zero.mp
      (by simpa [a] using congrArg ((↑) : ℕ → ZMod ℓ) (by omega : a = 0)))
  have ha_lt : a < ℓ := ZMod.val_lt _
  have has_pos : 1 ≤ a * s := Nat.mul_pos ha_pos hs1
  obtain ⟨b, hb⟩ : ℓ ∣ (a * s - 1) := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub has_pos]; push_cast
    simp [a, inv_mul_cancel₀ hs_mod]
  have hbez : a * s = 1 + b * ℓ := by linarith [Nat.sub_add_cancel has_pos, hb]
  have hdvd_pow : algebraMap 𝒪[K] 𝒪[L] (π ^ b) ∣ (β₀ - 1) ^ a := by
    rw [← IsDiscreteValuationRing.addVal_le_iff_dvd, addVal_algebraMap,
      IsDiscreteValuationRing.addVal_pow, IsDiscreteValuationRing.addVal_uniformizer hπ,
      nsmul_one, he_eq, IsDiscreteValuationRing.addVal_pow, hβ₁_val, nsmul_eq_mul, nsmul_eq_mul]
    exact_mod_cast (by linarith : ℓ * b ≤ a * s)
  obtain ⟨ϖ_L, hϖ_eq⟩ := hdvd_pow
  have hϖ_val : IsDiscreteValuationRing.addVal 𝒪[L] ϖ_L = 1 := by
    have h1 := congrArg (IsDiscreteValuationRing.addVal 𝒪[L]) hϖ_eq
    rw [IsDiscreteValuationRing.addVal_pow, hβ₁_val, IsDiscreteValuationRing.addVal_mul,
      addVal_algebraMap, IsDiscreteValuationRing.addVal_pow,
      IsDiscreteValuationRing.addVal_uniformizer hπ, nsmul_one, he_eq, nsmul_eq_mul,
      nsmul_eq_mul, ← Nat.cast_mul, ← Nat.cast_mul] at h1
    have hϖ_ne_top : IsDiscreteValuationRing.addVal 𝒪[L] ϖ_L ≠ ⊤ := fun htop ↦ by
      rw [htop, add_top] at h1; exact ENat.natCast_ne_top _ h1
    obtain ⟨vϖ, hvϖ⟩ := ENat.ne_top_iff_exists.mp hϖ_ne_top
    rw [← hvϖ, ← Nat.cast_add, Nat.cast_inj] at h1
    rw [← hvϖ]; exact_mod_cast (by linarith : vϖ = 1)
  have hϖ_gen : Algebra.adjoin 𝒪[K] {ϖ_L} = ⊤ :=
    htr.adjoin_eq_top_of_irreducible
      (TauCeti.IsDiscreteValuationRing.addVal_eq_one_iff_irreducible.mp hϖ_val)
  have hgal : IsGalois K L := isGalois_of_pow_eq_of_adjoin_eq_top hζ hβ_pow hβ_gen
  classical
  have hdiff_sum := natCast_differentExponent_eq_sum_addVal_smul_sub K L hϖ_gen
  have hchar : ringChar 𝓀[K] = ℓ := by
    have hvpos : 0 < natCastValuation K ℓ hℓK :=
      Nat.pos_of_ne_zero fun h ↦ by
        have : natCastValuation K ℓ hℓK / (ℓ - 1) ≠ 0 :=
          by simpa [kummerLevel_def, e₁] using he.ne'
        simp [h] at this
    exact (natCastValuation_ne_zero_iff_ringChar_eq K hℓ hℓK).mp hvpos.ne'
  have ha_unit : IsUnit (a : 𝒪[L]) := by
    simpa using ((IsLocalRing.isUnit_natCast_iff_not_dvd (R := 𝒪[K])).mpr
      (hchar ▸ Nat.not_dvd_of_pos_of_lt ha_pos ha_lt)).map (algebraMap 𝒪[K] 𝒪[L])
  have hterm_val : ∀ σ ∈ (Finset.univ : Finset (L ≃ₐ[K] L)).erase 1,
      IsDiscreteValuationRing.addVal 𝒪[L] (σ • ϖ_L - ϖ_L) = ((ℓ * e₁ - s + 1 : ℕ) : ℕ∞) := by
    intro σ hσ
    have hσ_ne : σ ≠ 1 := (Finset.mem_erase.mp hσ).1
    have hβ0 : β ≠ 0 := fun h ↦ by
      rw [h, zero_pow hℓ.ne_zero] at hβ_pow
      exact u₁.ne_zero (Subtype.ext ((algebraMap K L).injective (by simpa using hβ_pow.symm)))
    have hσβ_pow : (σ β / β) ^ ℓ = 1 := by
      rw [div_pow, ← map_pow, hβ_pow, AlgEquiv.commutes, ← hβ_pow, div_self (pow_ne_zero _ hβ0)]
    obtain ⟨m, hm_lt, hm_eq⟩ :=
      (hζ.map_of_injective (algebraMap K L).injective).eq_pow_of_pow_eq_one hσβ_pow
    have hm_pos : 1 ≤ m := by
      by_contra! hm0
      have hσβ : σ β = β := (div_eq_one_iff_eq hβ0).mp
        (by simpa [(by omega : m = 0)] using hm_eq.symm)
      have htop : Algebra.adjoin K {β} = ⊤ := by
        rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
          (IsIntegral.of_pow hℓ.pos (hβ_pow ▸ isIntegral_algebraMap)).isAlgebraic, hβ_gen,
          IntermediateField.top_toSubalgebra]
      exact hσ_ne (AlgEquiv.coe_toAlgHom_injective
        (AlgHom.ext_of_adjoin_eq_top htop (Set.eqOn_singleton.mpr hσβ)))
    set δ : 𝒪[L] := (algebraMap 𝒪[K] 𝒪[L] (ζ₀ ^ m) - 1) * β₀
    have hσ_sub : σ • β₀ - β₀ = δ := by
      apply Subtype.ext
      rw [AddSubgroupClass.coe_sub, AlgEquiv.coe_smul_integerRing, hβ₀_coe, MulMemClass.coe_mul,
        AddSubgroupClass.coe_sub, OneMemClass.coe_one, hβ₀_coe,
        show σ β = algebraMap K L (ζ ^ m) * β by rw [map_pow, hm_eq, div_mul_cancel₀ _ hβ0]]
      have hζm : ((algebraMap 𝒪[K] 𝒪[L] (ζ₀ ^ m) : 𝒪[L]) : L) = algebraMap K L (ζ ^ m) := by
        simp [ζ₀]
      rw [hζm]; ring
    have hδ_val : IsDiscreteValuationRing.addVal 𝒪[L] δ = ((ℓ * e₁ : ℕ) : ℕ∞) := by
      have hsub : algebraMap 𝒪[K] 𝒪[L] (ζ₀ ^ m) - 1 = -(1 - algebraMap 𝒪[K] 𝒪[L] ζ₀ ^ m) := by
        rw [map_pow]; ring
      rw [IsDiscreteValuationRing.addVal_mul, hsub, AddValuation.map_neg,
        hζ_j_val m (Finset.mem_Ico.mpr ⟨hm_pos, hm_lt⟩), he_eq,
        (IsDiscreteValuationRing.addVal_eq_zero_iff).mpr hβ_unit.unit.isUnit, add_zero]
    have hpow_sub_val : IsDiscreteValuationRing.addVal 𝒪[L]
        (σ • ((β₀ - 1) ^ a) - (β₀ - 1) ^ a) = (((a - 1) * s + ℓ * e₁ : ℕ) : ℕ∞) := by
      rw [smul_pow', show σ • (β₀ - 1) = (β₀ - 1) + δ by rw [smul_sub, smul_one, ← hσ_sub]; ring]
      by_cases ha1 : a = 1
      · simp [ha1, hδ_val]
      · have ha2 : 2 ≤ a := by omega
        have hbin : ((β₀ - 1) + δ) ^ a - (β₀ - 1) ^ a =
            (a : 𝒪[L]) * (β₀ - 1) ^ (a - 1) * δ +
              ∑ j ∈ Finset.Ico 2 (a + 1), (a.choose j : 𝒪[L]) * (β₀ - 1) ^ (a - j) * δ ^ j := by
          rw [add_comm (β₀ - 1) δ, add_pow, Finset.range_eq_Ico,
            Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos a),
            Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < a + 1)]
          simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one,
            Nat.sub_zero, Nat.choose_one_right, pow_one]
          have hsw : ∑ x ∈ Finset.Ico 2 (a + 1),
                δ ^ x * (β₀ - 1) ^ (a - x) * (a.choose x : 𝒪[L]) =
              ∑ j ∈ Finset.Ico 2 (a + 1),
                (a.choose j : 𝒪[L]) * (β₀ - 1) ^ (a - j) * δ ^ j :=
            Finset.sum_congr rfl fun j _ ↦ by ring
          rw [hsw]; ring
        have hlead_val : IsDiscreteValuationRing.addVal 𝒪[L]
            ((a : 𝒪[L]) * (β₀ - 1) ^ (a - 1) * δ) = (((a - 1) * s + ℓ * e₁ : ℕ) : ℕ∞) := by
          rw [IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_mul,
            (IsDiscreteValuationRing.addVal_eq_zero_iff).mpr ha_unit, zero_add,
            IsDiscreteValuationRing.addVal_pow, hβ₁_val, hδ_val, nsmul_eq_mul, ← Nat.cast_mul,
            ← Nat.cast_add]
        have hrem_mem : ∑ j ∈ Finset.Ico 2 (a + 1),
            (a.choose j : 𝒪[L]) * (β₀ - 1) ^ (a - j) * δ ^ j ∈
            𝓂[L] ^ ((a - 1) * s + ℓ * e₁ + 1) := by
          refine Ideal.sum_mem _ fun j hj ↦ ?_
          rw [Finset.mem_Ico] at hj
          rw [TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal,
            IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_mul,
            IsDiscreteValuationRing.addVal_pow, IsDiscreteValuationRing.addVal_pow,
            hβ₁_val, hδ_val, nsmul_eq_mul, nsmul_eq_mul]
          have hle_ineq : (a - 1) * s + ℓ * e₁ + 1 ≤ (a - j) * s + j * (ℓ * e₁) := by
            have hj2 : 2 ≤ j := hj.1
            have hja : j ≤ a := Nat.lt_succ_iff.mp hj.2
            zify [ha_pos, hja, le_trans hj2 hja]
            nlinarith [hlt]
          calc
            (((a - 1) * s + ℓ * e₁ + 1 : ℕ) : ℕ∞) ≤ (((a - j) * s + j * (ℓ * e₁) : ℕ) : ℕ∞) := by
                  exact_mod_cast hle_ineq
            _ = (a - j : ℕ∞) * s + j * (ℓ * e₁ : ℕ∞) := by push_cast; rfl
            _ ≤ IsDiscreteValuationRing.addVal 𝒪[L] (a.choose j : 𝒪[L]) +
                  ((a - j : ℕ∞) * s + j * (ℓ * e₁ : ℕ∞)) := le_add_self
            _ = IsDiscreteValuationRing.addVal 𝒪[L] (a.choose j : 𝒪[L]) +
                  (a - j : ℕ∞) * s + j * (ℓ * e₁ : ℕ∞) := (add_assoc _ _ _).symm
        have hrem_lt : IsDiscreteValuationRing.addVal 𝒪[L]
            ((a : 𝒪[L]) * (β₀ - 1) ^ (a - 1) * δ) <
            IsDiscreteValuationRing.addVal 𝒪[L] (∑ j ∈ Finset.Ico 2 (a + 1),
              (a.choose j : 𝒪[L]) * (β₀ - 1) ^ (a - j) * δ ^ j) := by
          rw [hlead_val]
          rw [TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal] at hrem_mem
          exact lt_of_lt_of_le (by norm_cast; omega) hrem_mem
        rw [hbin, addVal_add_eq_left_of_lt hrem_lt, hlead_val]
    have hmul_sub : algebraMap 𝒪[K] 𝒪[L] (π ^ b) * (σ • ϖ_L - ϖ_L) =
        σ • ((β₀ - 1) ^ a) - (β₀ - 1) ^ a := by
      rw [hϖ_eq, mul_sub, smul_mul', smul_algebraMap]
    have hval_eq := congrArg (IsDiscreteValuationRing.addVal 𝒪[L]) hmul_sub
    rw [IsDiscreteValuationRing.addVal_mul, addVal_algebraMap,
      IsDiscreteValuationRing.addVal_pow, IsDiscreteValuationRing.addVal_uniformizer hπ,
      nsmul_one, he_eq, nsmul_eq_mul, ← Nat.cast_mul, hpow_sub_val] at hval_eq
    have hsum_nat : ℓ * b + (ℓ * e₁ - s + 1) = (a - 1) * s + ℓ * e₁ := by
      zify [ha_pos, hlt.le]
      have hbezZ : (a : ℤ) * s = 1 + (b : ℤ) * ℓ := by exact_mod_cast hbez
      linarith
    have hne_top : IsDiscreteValuationRing.addVal 𝒪[L] (σ • ϖ_L - ϖ_L) ≠ ⊤ := fun htop ↦ by
      rw [htop, add_top] at hval_eq; exact ENat.natCast_ne_top _ hval_eq.symm
    obtain ⟨vσ, hvσ⟩ := ENat.ne_top_iff_exists.mp hne_top
    rw [← hvσ, ← Nat.cast_add, Nat.cast_inj] at hval_eq
    rw [← hvσ]; exact_mod_cast (by linarith : vσ = ℓ * e₁ - s + 1)
  have hcard : ((Finset.univ : Finset (L ≃ₐ[K] L)).erase 1).card = ℓ - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 1), Finset.card_univ, ← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank, hfin]
  rw [Finset.sum_congr rfl hterm_val, Finset.sum_const, hcard, nsmul_eq_mul, ← Nat.cast_mul,
    Nat.cast_inj] at hdiff_sum
  rw [discriminantExponent_eq_inertiaDegree_mul_differentExponent, htr.inertiaDegree_eq_one,
    one_mul, hdiff_sum]

/-- Hecke's complete local discriminant exponent formula for prime-degree Kummer extensions. -/
theorem hecke_kummer_discriminantExponent {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓK : (ℓ : K) ≠ 0)
    (hfin : Module.finrank K L = ℓ) {α : L} {γ ζ : K} (hγ : γ ≠ 0)
    (hα : α ^ ℓ = algebraMap K L γ) (hgen : K⟮α⟯ = ⊤) (hζ : IsPrimitiveRoot ζ ℓ)
    {π : 𝒪[K]} (hπ : Irreducible π) [Algebra.IsSeparable K L] :
    (¬ (ℓ : ℤ) ∣ (normalizedValuation K (Units.mk0 γ hγ)).toAdd →
      IsTotallyRamified K L ∧
        discriminantExponent K L = (ℓ - 1) * (ℓ * kummerLevel K ℓ hℓK + 1)) ∧
    (∀ (k : ℤ) (u : 𝒪[K]ˣ), γ = (π : K) ^ ((ℓ : ℤ) * k) * (u : K) →
      (kummerDefect K ℓ hℓK u = ℓ * kummerLevel K ℓ hℓK →
        IsUnramified K L ∧ discriminantExponent K L = 0) ∧
      (kummerDefect K ℓ hℓK u < ℓ * kummerLevel K ℓ hℓK →
        IsTotallyRamified K L ∧
          discriminantExponent K L =
            (ℓ - 1) * (ℓ * kummerLevel K ℓ hℓK - kummerDefect K ℓ hℓK u + 1))) := by
  refine ⟨fun hndvd ↦ discriminantExponent_of_pow_eq_of_not_dvd_of_isPrimitiveRoot
    hℓ hℓK hfin hγ hα hζ hndvd, fun k u hγ_eq ↦ ⟨fun hs ↦ ?_, fun hlt ↦ ?_⟩⟩
  · exact isUnramified_and_discriminantExponent_of_pow_eq_of_kummerDefect_eq
      hℓ hℓK hfin hα hgen hζ hπ hγ_eq hs
  · exact isTotallyRamified_and_discriminantExponent_of_pow_eq_of_kummerDefect_lt
      hℓ hℓK hfin hα hgen hζ hπ hγ_eq hlt

end HeckeKummer

section ConcreteWitnesses

local instance instFactPrimeTwoKummer : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

local instance instFactPrimeThreeKummer : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

private theorem isPrimitiveRoot_neg_one_of_two_ne_zero {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    IsPrimitiveRoot (-1 : F) 2 :=
  (IsPrimitiveRoot.iff_def (-1 : F) 2).mpr ⟨by norm_num, fun l hl ↦ by
    rcases Nat.even_or_odd l with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k, by ring⟩
    · rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one] at hl
      exact absurd (by linear_combination -hl : (2 : F) = 0) h2⟩

theorem triadic_tame_kummer_witness :
    kummerLevel ℚ_[3] 2 two_ne_zero = 0 ∧
      kummerDefect ℚ_[3] 2 two_ne_zero (-1) = 0 ∧
      IsTotallyRamified ℚ_[3] TriadicSqrtThree ∧
      discriminantExponent ℚ_[3] TriadicSqrtThree = 1 := by
  have he0 : kummerLevel ℚ_[3] 2 two_ne_zero = 0 := by
    rw [kummerLevel_two]; exact _root_.Padic.natCastValuation_two 3 (by decide)
  have hs0 : kummerDefect ℚ_[3] 2 two_ne_zero (-1) = 0 :=
    Nat.eq_zero_of_le_zero ((kummerDefect_le 2 two_ne_zero (-1)).trans (by simp [he0]))
  have hpow : TriadicSqrtThree.sqrtThree ^ 2 = algebraMap ℚ_[3] TriadicSqrtThree 3 := by
    rw [TriadicSqrtThree.sqrtThree_sq, map_ofNat]
  have : Algebra.IsSeparable ℚ_[3] TriadicSqrtThree :=
    isSeparable_of_pow_eq_of_adjoin_eq_top two_ne_zero hpow
      TriadicSqrtThree.adjoin_sqrtThree_eq_top
  have hndvd :
      ¬ (2 : ℤ) ∣ (normalizedValuation ℚ_[3] (Units.mk0 (3 : ℚ_[3]) (by norm_num))).toAdd := by
    rw [_root_.Padic.toAdd_normalizedValuation_eq_valuation, Units.val_mk0,
      show (3 : ℚ_[3]) = ((3 : ℕ) : ℚ_[3]) by norm_num, _root_.Padic.valuation_p]
    omega
  have hhecke := (hecke_kummer_discriminantExponent Nat.prime_two two_ne_zero
    TriadicSqrtThree.finrank_eq_two (by norm_num) hpow TriadicSqrtThree.adjoin_sqrtThree_eq_top
    (isPrimitiveRoot_neg_one_of_two_ne_zero two_ne_zero) (Padic.irreducible_natCast_self 3)).1 hndvd
  exact ⟨he0, hs0, hhecke.1, by simp [hhecke.2, he0]⟩

theorem dyadic_wild_kummer_witness :
    kummerLevel ℚ_[2] 2 two_ne_zero = 1 ∧
      kummerDefect ℚ_[2] 2 two_ne_zero (-1) = 1 ∧
      (IsTotallyRamified ℚ_[2] DyadicSqrtNegOne ∧
        discriminantExponent ℚ_[2] DyadicSqrtNegOne = 2) ∧
      ∃ u₅ : 𝒪[ℚ_[2]]ˣ, ((u₅ : 𝒪[ℚ_[2]]) : ℚ_[2]) = 5 ∧
        kummerDefect ℚ_[2] 2 two_ne_zero u₅ = 2 ∧
        IsUnramified ℚ_[2] DyadicSqrtFive ∧
        discriminantExponent ℚ_[2] DyadicSqrtFive = 0 := by
  have he1 : kummerLevel ℚ_[2] 2 two_ne_zero = 1 := by
    rw [kummerLevel_two]; exact _root_.Padic.natCastValuation_self 2
  have hπ2 : Irreducible (2 : 𝒪[ℚ_[2]]) := Padic.irreducible_natCast_self 2
  have hs_neg1 : kummerDefect ℚ_[2] 2 two_ne_zero (-1) = 1 := by
    have hge1 : 1 ≤ kummerDefect ℚ_[2] 2 two_ne_zero (-1) :=
      one_le_kummerDefect Nat.prime_two two_ne_zero (by omega) (-1)
    have hnot2 : ¬ 2 ≤ kummerDefect ℚ_[2] 2 two_ne_zero (-1) := by
      rw [le_kummerDefect_iff two_ne_zero]
      rintro ⟨-, c, hc⟩
      rw [hπ2.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hc
      obtain ⟨d, hd⟩ := hc
      let φ : 𝒪[ℚ_[2]] →+* ZMod 4 :=
        (PadicInt.toZModPow 2).comp (_root_.Padic.integerRingEquiv 2).toRingHom
      have hφ := congrArg φ hd
      have h4 : φ ((2 : 𝒪[ℚ_[2]]) ^ 2) = 0 := by rw [map_pow, map_ofNat]; decide
      rw [map_sub, map_pow, map_mul, h4, zero_mul] at hφ
      have hne : ∀ x : ZMod 4, φ (-1) - x ^ 2 ≠ 0 := by rw [map_neg, map_one]; decide
      exact hne (φ c) hφ
    omega
  have hi_pow : (DyadicSqrtNegOne.i : DyadicSqrtNegOne) ^ 2 =
      algebraMap ℚ_[2] DyadicSqrtNegOne (-1) := by
    change (QuadraticAlgebra.omega : DyadicSqrtNegOne) ^ 2 = _
    simp [QuadraticAlgebra.omega_pow_two_eq_add]
  have hi_gen : ℚ_[2]⟮DyadicSqrtNegOne.i⟯ = ⊤ := by
    apply IntermediateField.toSubalgebra_injective
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic DyadicSqrtNegOne.i)]
    exact QuadraticAlgebra.adjoin_omega_eq_top
  have hhecke_i := ((hecke_kummer_discriminantExponent Nat.prime_two two_ne_zero
    (QuadraticAlgebra.finrank_eq_two (-1 : ℚ_[2]) 0) (by norm_num) hi_pow hi_gen
    (isPrimitiveRoot_neg_one_of_two_ne_zero two_ne_zero) hπ2).2 0 (-1) (by simp)).2 (by omega)
  let u₅ : 𝒪[ℚ_[2]]ˣ := (_root_.Padic.isUnit_intCast_integerRing (p := 2) (m := 5) (by decide)).unit
  have hu₅_coe : ((u₅ : 𝒪[ℚ_[2]]) : ℚ_[2]) = 5 := by
    simpa [u₅, IsUnit.unit_spec] using map_ofNat (Subring.subtype 𝒪[ℚ_[2]]) 5
  have hs5 : kummerDefect ℚ_[2] 2 two_ne_zero u₅ = 2 := by
    refine le_antisymm ((kummerDefect_le 2 two_ne_zero u₅).trans (by simp [he1])) ?_
    refine (le_kummerDefect_iff two_ne_zero).mpr ⟨by simp [he1], 1, ?_⟩
    rw [hπ2.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact ⟨1, Subtype.ext (by
      simpa [hu₅_coe, map_ofNat (Subring.subtype 𝒪[ℚ_[2]]) 2] using
        (by norm_num : (5 : ℚ_[2]) - 1 = 2 ^ 2 * 1))⟩
  have h5_pow : DyadicSqrtFive.sqrtFive ^ 2 = algebraMap ℚ_[2] DyadicSqrtFive 5 := by
    rw [DyadicSqrtFive.sqrtFive_sq, map_ofNat]
  have : Algebra.IsSeparable ℚ_[2] DyadicSqrtFive :=
    isSeparable_of_pow_eq_of_adjoin_eq_top two_ne_zero h5_pow
      DyadicSqrtFive.adjoin_sqrtFive_eq_top
  have hhecke_5 := ((hecke_kummer_discriminantExponent Nat.prime_two two_ne_zero
    DyadicSqrtFive.finrank_eq_two (by norm_num) h5_pow DyadicSqrtFive.adjoin_sqrtFive_eq_top
    (isPrimitiveRoot_neg_one_of_two_ne_zero two_ne_zero) hπ2).2 0 u₅
    (by simp [hu₅_coe])).1 (by omega)
  exact ⟨he1, hs_neg1, ⟨hhecke_i.1, by simp [hhecke_i.2, he1, hs_neg1]⟩,
    u₅, hu₅_coe, hs5, hhecke_5⟩

end ConcreteWitnesses

end TauCeti
