/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ModularityLifting.RealCyclotomicUnits
public import Mathlib.NumberTheory.NumberField.Units.Regulator

import PaperLib.NumberTheory.ClassFieldHecke.DedekindZeta
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import TauCeti.NumberTheory.NumberField.Units.Regulator.Basic

/-!
# Real Cyclotomic Units and Sinnott's Class Number Formula

For an odd prime `p`, let `K = CyclotomicField p ℚ` and `K⁺ = realCyclotomicField p` be its
maximal real subfield, with Galois group `G = Gal(K⁺/ℚ)` of order `(p - 1) / 2`.

This module establishes:
1. **Explicit real cyclotomic units**: `Iwasawa.cyclotomicUnit p hp3 a ∈ (𝓞 K⁺)ˣ` for each
   `a : (ZMod p)ˣ`, satisfying `ξ_1 = 1`, `ξ_{-a} = -ξ_a`, `σ_b(ξ_a) = ξ_{ab} · ξ_b⁻¹`, and
   `|ι₀(ξ_a)| = ‖1 - e^{2πi a / p}‖ / ‖1 - e^{2πi / p}‖`, generating the Galois-invariant subgroup
   `Iwasawa.cyclotomicUnitSubgroup p hp3 ≤ (𝓞 K⁺)ˣ`.
2. **Kummer–Sinnott real class number formula**
   (`Iwasawa.classNumber_realCyclotomicField_eq_index_cyclotomicUnits`):
   combining the Dedekind group determinant identity for `G` with the analytic class number ratio
   and `RealCyclotomicUnits`,
   `NumberField.classNumber (realCyclotomicField p) = (cyclotomicUnitSubgroup p hp3).index`.

## References

- L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., Springer GTM 83, Ch. 8.
- K. Rubin, *The main conjecture* (Appendix to S. Lang, *Cyclotomic Fields I and II*, GTM 121).
-/

public section

noncomputable section

namespace Iwasawa

open Complex Matrix NumberField NumberField.InfinitePlace NumberField.Units
open IsCyclotomicExtension.Rat TauCeti TauCeti.ClassFieldTheory
open scoped ComplexConjugate nonZeroDivisors NumberField Pointwise Real

/-! ### 1. Canonical Complex Embedding and Explicit Real Cyclotomic Units -/

/-- The canonical complex embedding `CyclotomicField p ℚ →ₐ[ℚ] ℂ` sending `ζ_p` to
`Complex.exp (2 * π * I / p)`. -/
def cyclotomicComplexEmbedding (p : ℕ) [hp : Fact p.Prime] :
    CyclotomicField p ℚ →ₐ[ℚ] ℂ :=
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  ((IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)).embeddingsEquivPrimitiveRoots ℂ
    (Polynomial.cyclotomic.irreducible_rat hp.out.pos)).symm
    ⟨Complex.exp (2 * Real.pi * Complex.I / p),
      (mem_primitiveRoots hp.out.pos).mpr (Complex.isPrimitiveRoot_exp p hp.out.ne_zero)⟩

@[simp]
lemma cyclotomicComplexEmbedding_zeta (p : ℕ) [hp : Fact p.Prime]
    [IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ)] :
    cyclotomicComplexEmbedding p (IsCyclotomicExtension.zeta p ℚ (CyclotomicField p ℚ)) =
      Complex.exp (2 * Real.pi * Complex.I / p) := by
  let K := CyclotomicField p ℚ
  let hζ := IsCyclotomicExtension.zeta_spec p ℚ K
  have hirr := Polynomial.cyclotomic.irreducible_rat hp.out.pos
  have h1 := hζ.embeddingsEquivPrimitiveRoots_apply_coe ℂ hirr (cyclotomicComplexEmbedding p)
  rw [cyclotomicComplexEmbedding, Equiv.apply_symm_apply] at h1
  exact h1.symm

lemma cyclotomicComplexEmbedding_gal_zeta {p : ℕ} [Fact p.Prime]
    [IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ)] (a : (ZMod p)ˣ) :
    cyclotomicComplexEmbedding p
        (((galEquivZMod p (CyclotomicField p ℚ)).symm a)
          (IsCyclotomicExtension.zeta p ℚ (CyclotomicField p ℚ))) =
      Complex.exp (2 * Real.pi * Complex.I * (((a : ZMod p).val : ℝ) / p)) := by
  have hgal : ((galEquivZMod p (CyclotomicField p ℚ)).symm a)
      (IsCyclotomicExtension.zeta p ℚ (CyclotomicField p ℚ)) =
      (IsCyclotomicExtension.zeta p ℚ (CyclotomicField p ℚ)) ^ (a : ZMod p).val := by
    rw [galEquivZMod_apply_of_pow_eq p (CyclotomicField p ℚ) _
        (IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)).pow_eq_one,
      MulEquiv.apply_symm_apply]
  rw [hgal, map_pow, cyclotomicComplexEmbedding_zeta, ← exp_natCast_mul]
  congr 1; push_cast; ring

/-- Exponent `((p + 1) / 2) * (p + 1 - a.val)` making `ζ^e * (1 - ζ^a) / (1 - ζ)` totally real. -/
def cyclotomicUnitExp (p : ℕ) (a : (ZMod p)ˣ) : ℕ :=
  ((p + 1) / 2) * (p + 1 - (a : ZMod p).val)

lemma two_mul_cyclotomicUnitExp_cast {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    (a : (ZMod p)ˣ) :
    ((2 * cyclotomicUnitExp p a : ℕ) : ZMod p) = 1 - (a : ZMod p) := by
  have hodd : 2 * ((p + 1) / 2) = p + 1 := by
    rcases hp.out.odd_of_ne_two (by omega) with ⟨m, rfl⟩; omega
  have hle : (a : ZMod p).val ≤ p + 1 := le_trans (le_of_lt (ZMod.val_lt _)) (Nat.le_succ p)
  have hmul : 2 * cyclotomicUnitExp p a = (p + 1) * (p + 1 - (a : ZMod p).val) := by
    rw [cyclotomicUnitExp, ← mul_assoc, hodd]
  rw [hmul, Nat.cast_mul, Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, zero_add,
    Nat.cast_one, one_mul, ZMod.natCast_zmod_val]

private lemma zeta_pow_eq_of_two_mul_cast_eq {p : ℕ} [hp : Fact p.Prime]
    [IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ)] (hp3 : 3 ≤ p)
    {n₁ n₂ : ℕ} (h : ((2 * n₁ : ℕ) : ZMod p) = ((2 * n₂ : ℕ) : ZMod p)) :
    (IsCyclotomicExtension.zeta p ℚ (CyclotomicField p ℚ)) ^ n₁ =
      (IsCyclotomicExtension.zeta p ℚ (CyclotomicField p ℚ)) ^ n₂ := by
  let hζ := IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have := Nat.le_of_dvd (by decide) hdvd; omega
  have hcast : (n₁ : ZMod p) = (n₂ : ZMod p) := by
    apply mul_left_cancel₀ h2ne
    simpa [Nat.cast_mul] using h
  exact pow_eq_pow_of_modEq ((ZMod.natCast_eq_natCast_iff n₁ n₂ p).mp hcast) hζ.pow_eq_one

private lemma cyclotomicUnit_aux {p : ℕ} [hp : Fact p.Prime]
    [IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ)] (hp3 : 3 ≤ p) (a : (ZMod p)ˣ) :
    ∃ u : (𝓞 (realCyclotomicField p))ˣ,
      ((u : 𝓞 (realCyclotomicField p)) : CyclotomicField p ℚ) *
          (1 - IsCyclotomicExtension.zeta p ℚ (CyclotomicField p ℚ)) =
        (IsCyclotomicExtension.zeta p ℚ (CyclotomicField p ℚ)) ^ cyclotomicUnitExp p a *
          (1 - (IsCyclotomicExtension.zeta p ℚ (CyclotomicField p ℚ)) ^ (a : ZMod p).val) := by
  let K := CyclotomicField p ℚ
  let hζ := IsCyclotomicExtension.zeta_spec p ℚ K
  let ζO : 𝓞 K := hζ.toInteger
  let ζ : K := IsCyclotomicExtension.zeta p ℚ K
  have hζO_coe : (ζO : K) = ζ := rfl
  have hζ_ne1 : 1 - ζ ≠ 0 := sub_ne_zero.mpr (hζ.ne_one hp.out.one_lt).symm
  have hζ_ne0 : ζ ≠ 0 := hζ.ne_zero hp.out.ne_zero
  let k : ℕ := (a : ZMod p).val
  let e : ℕ := cyclotomicUnitExp p a
  let xO : 𝓞 K := ζO ^ e * ∑ j ∈ Finset.range k, ζO ^ j
  have hx_mul : (xO : K) * (1 - ζ) = ζ ^ e * (1 - ζ ^ k) := by
    have hgeom : (∑ j ∈ Finset.range k, ζ ^ j) * (1 - ζ) = 1 - ζ ^ k := by
      have := geom_sum_mul ζ k; linear_combination -this
    have hx_coe : (xO : K) = ζ ^ e * ∑ j ∈ Finset.range k, ζ ^ j := by
      simp [xO, hζO_coe]
    rw [hx_coe, mul_assoc, hgeom]
  -- Construct inverse in `𝓞 K` using `b = a⁻¹`.
  let m : ℕ := ((a⁻¹ : (ZMod p)ˣ) : ZMod p).val
  let f : ℕ := p - e % p
  let yO : 𝓞 K := ζO ^ f * ∑ j ∈ Finset.range m, (ζO ^ k) ^ j
  have hxy : xO * yO = 1 := by
    apply NumberField.RingOfIntegers.coe_injective
    apply mul_right_cancel₀ hζ_ne1
    have hy_coe : (yO : K) = ζ ^ f * ∑ j ∈ Finset.range m, (ζ ^ k) ^ j := by
      simp [yO, hζO_coe]
    have hgeom2 : (1 - ζ ^ k) * ∑ j ∈ Finset.range m, (ζ ^ k) ^ j = 1 - (ζ ^ k) ^ m := by
      have := geom_sum_mul (ζ ^ k) m; linear_combination -this
    have hef : ζ ^ e * ζ ^ f = 1 := by
      rw [← pow_add]
      have hdvd : p ∣ e + f := by
        have hlt : e % p < p := Nat.mod_lt e hp.out.pos
        refine ⟨e / p + 1, ?_⟩
        have hdm := Nat.div_add_mod e p
        rw [mul_add, mul_one]; omega
      obtain ⟨q, hq⟩ := hdvd
      rw [hq, pow_mul, hζ.pow_eq_one, one_pow]
    have hkm : (ζ ^ k) ^ m = ζ := by
      rw [← pow_mul]
      have hcast : ((k * m : ℕ) : ZMod p) = (1 : ℕ) := by
        simp only [k, m, Nat.cast_mul, ZMod.natCast_zmod_val, ← Units.val_mul, mul_inv_cancel,
          Units.val_one, Nat.cast_one]
      simpa using pow_eq_pow_of_modEq ((ZMod.natCast_eq_natCast_iff (k * m) 1 p).mp hcast)
        hζ.pow_eq_one
    calc ((xO * yO : 𝓞 K) : K) * (1 - ζ)
        = (xO : K) * (1 - ζ) * (yO : K) := by push_cast; ring
      _ = (ζ ^ e * (1 - ζ ^ k)) * (ζ ^ f * ∑ j ∈ Finset.range m, (ζ ^ k) ^ j) := by
          rw [hx_mul, hy_coe]
      _ = (ζ ^ e * ζ ^ f) * ((1 - ζ ^ k) * ∑ j ∈ Finset.range m, (ζ ^ k) ^ j) := by ring
      _ = 1 * (1 - ζ) := by rw [hef, hgeom2, hkm]
      _ = ((1 : 𝓞 K) : K) * (1 - ζ) := by simp
  -- Show `xO` and `yO` are fixed by complex conjugation `τ`.
  let τ : Gal(K/ℚ) := cyclotomicComplexConj p
  have hτ_val : ((-1 : (ZMod p)ˣ) : ZMod p).val = p - 1 := by
    rw [Units.val_neg, Units.val_one]
    have hlt : (-1 : ZMod p).val < p := ZMod.val_lt _
    have hne : (-1 : ZMod p).val ≠ 0 := fun h0 ↦
      (neg_ne_zero.mpr (one_ne_zero : (1 : ZMod p) ≠ 0)) ((ZMod.val_eq_zero _).mp h0)
    have h1 : (1 : ZMod p).val = 1 := by have : Fact (1 < p) := ⟨by omega⟩; exact ZMod.val_one p
    have hadd : ((-1 : ZMod p).val + 1) % p = 0 := by
      rw [← h1, ← ZMod.val_add, neg_add_cancel, ZMod.val_zero]
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hadd
    have hq1 : q = 1 := by nlinarith
    rw [hq1, mul_one] at hq; omega
  have hτζ : τ ζ = ζ ^ (p - 1) := by
    calc τ ζ = ζ ^ (galEquivZMod p K τ : ZMod p).val :=
          galEquivZMod_apply_of_pow_eq p K τ hζ.pow_eq_one
      _ = ζ ^ (p - 1) := by
          rw [show τ = cyclotomicComplexConj p from rfl, cyclotomicComplexConj_eq,
            MulEquiv.apply_symm_apply, hτ_val]
  have hτx : τ (xO : K) = (xO : K) := by
    have h1 := congrArg τ hx_mul
    simp only [map_mul, map_sub, map_one, map_pow, hτζ, ← pow_mul] at h1
    have hzp : ζ ^ p = 1 := hζ.pow_eq_one
    have hpow_eq : ζ ^ (1 + (p - 1) * e) = ζ ^ (k + e) := by
      refine zeta_pow_eq_of_two_mul_cast_eq hp3 ?_
      have hsub : ((p - 1 : ℕ) : ZMod p) = -1 := by
        rw [Nat.cast_sub hp.out.one_lt.le, ZMod.natCast_self, Nat.cast_one, zero_sub]
      have h2e := two_mul_cyclotomicUnitExp_cast hp3 a
      simp only [Nat.cast_mul, Nat.cast_ofNat] at h2e
      simp only [e, k, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, hsub,
        ZMod.natCast_zmod_val]
      linear_combination -2 * h2e
    have hstep : (-ζ ^ k) * (τ (xO : K) * (1 - ζ)) = (-ζ ^ k) * ((xO : K) * (1 - ζ)) := by
      have hL : (-ζ ^ k) * (1 - ζ) = ζ ^ (k + 1) * (1 - ζ ^ (p - 1)) := by
        calc (-ζ ^ k) * (1 - ζ) = ζ ^ k * (ζ - 1) := by ring
          _ = ζ ^ k * (ζ - ζ ^ p) := by rw [hzp]
          _ = ζ ^ (k + 1) * (1 - ζ ^ (p - 1)) := by
              conv_rhs =>
                rw [mul_sub, mul_one, ← pow_add, show k + 1 + (p - 1) = k + p by omega, pow_add]
              rw [pow_succ]; ring
      have hR : ζ ^ (k + 1) * (ζ ^ ((p - 1) * e) * (1 - ζ ^ ((p - 1) * k))) =
          (-ζ ^ k) * (ζ ^ e * (1 - ζ ^ k)) := by
        have hpk : ζ ^ (k + (p - 1) * k) = 1 := by
          rw [show k + (p - 1) * k = p * k by
            have : 1 + (p - 1) = p := by omega
            calc k + (p - 1) * k = (1 + (p - 1)) * k := by ring
              _ = p * k := by rw [this],
            pow_mul, hzp, one_pow]
        calc ζ ^ (k + 1) * (ζ ^ ((p - 1) * e) * (1 - ζ ^ ((p - 1) * k)))
            = ζ ^ (1 + (p - 1) * e) * (ζ ^ k - ζ ^ (k + (p - 1) * k)) := by
                rw [pow_add, pow_add, pow_add, pow_one]; ring
          _ = ζ ^ (k + e) * (ζ ^ k - 1) := by rw [hpow_eq, hpk]
          _ = (-ζ ^ k) * (ζ ^ e * (1 - ζ ^ k)) := by rw [pow_add]; ring
      calc (-ζ ^ k) * (τ (xO : K) * (1 - ζ))
          = τ (xO : K) * ((-ζ ^ k) * (1 - ζ)) := by ring
        _ = ζ ^ (k + 1) * (τ (xO : K) * (1 - ζ ^ (p - 1))) := by rw [hL]; ring
        _ = ζ ^ (k + 1) * (ζ ^ ((p - 1) * e) * (1 - ζ ^ ((p - 1) * k))) := by rw [h1]
        _ = (-ζ ^ k) * (ζ ^ e * (1 - ζ ^ k)) := hR
        _ = (-ζ ^ k) * ((xO : K) * (1 - ζ)) := by rw [hx_mul]
    have hmul_eq := mul_left_cancel₀ (neg_ne_zero.mpr (pow_ne_zero k hζ_ne0)) hstep
    exact mul_right_cancel₀ hζ_ne1 hmul_eq
  have hx_mem : (xO : K) ∈ realCyclotomicField p := by
    rw [IntermediateField.mem_fixedField_iff]
    rintro σ hσ
    rw [Subgroup.mem_zpowers_iff] at hσ
    obtain ⟨n, rfl⟩ := hσ
    have hiter : ∀ m : ℤ, (τ ^ m) (xO : K) = (xO : K) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [_root_.zpow_add_one, AlgEquiv.mul_apply, hτx, ih]
      | pred m ih =>
        have hinv : τ⁻¹ (xO : K) = (xO : K) := by
          apply τ.injective
          change (τ * τ⁻¹) (xO : K) = τ (xO : K)
          rw [mul_inv_cancel, hτx]; rfl
        rw [_root_.zpow_sub_one, AlgEquiv.mul_apply, hinv, ih]
    exact hiter n
  have hy_mem : (yO : K) ∈ realCyclotomicField p := by
    have hxyK : (xO : K) * (yO : K) = 1 := by
      simpa [map_mul, map_one] using congrArg (algebraMap (𝓞 K) K) hxy
    have hy_eq : (yO : K) = (xO : K)⁻¹ := eq_inv_of_mul_eq_one_right hxyK
    rw [hy_eq]
    exact (realCyclotomicField p).inv_mem hx_mem
  have hx_int : IsIntegral ℤ (⟨(xO : K), hx_mem⟩ : realCyclotomicField p) := by
    have hi : IsIntegral ℤ (((realCyclotomicField p).val.restrictScalars ℤ) ⟨(xO : K), hx_mem⟩) :=
      xO.property
    exact (isIntegral_algHom_iff ((realCyclotomicField p).val.restrictScalars ℤ)
      (realCyclotomicField p).val.injective).mp hi
  have hy_int : IsIntegral ℤ (⟨(yO : K), hy_mem⟩ : realCyclotomicField p) := by
    have hi : IsIntegral ℤ (((realCyclotomicField p).val.restrictScalars ℤ) ⟨(yO : K), hy_mem⟩) :=
      yO.property
    exact (isIntegral_algHom_iff ((realCyclotomicField p).val.restrictScalars ℤ)
      (realCyclotomicField p).val.injective).mp hi
  let xPlus : 𝓞 (realCyclotomicField p) := ⟨⟨(xO : K), hx_mem⟩, hx_int⟩
  let yPlus : 𝓞 (realCyclotomicField p) := ⟨⟨(yO : K), hy_mem⟩, hy_int⟩
  have hxyP : xPlus * yPlus = 1 := by
    apply NumberField.RingOfIntegers.coe_injective
    apply Subtype.ext
    change (xO : K) * (yO : K) = 1
    simpa only [map_mul, map_one] using congrArg (algebraMap (𝓞 K) K) hxy
  refine ⟨⟨xPlus, yPlus, hxyP, mul_comm xPlus yPlus ▸ hxyP⟩, ?_⟩
  exact hx_mul

/-- The explicit real cyclotomic unit `ξ_a = ζ^{e(a)} * (1 - ζ^a) / (1 - ζ) ∈ (𝓞 K⁺)ˣ`. -/
def cyclotomicUnit (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (a : (ZMod p)ˣ) :
    (𝓞 (realCyclotomicField p))ˣ :=
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  (cyclotomicUnit_aux hp3 a).choose

@[simp]
lemma cyclotomicUnit_coe_mul_one_sub_zeta {p : ℕ} [Fact p.Prime]
    [IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ)] (hp3 : 3 ≤ p) (a : (ZMod p)ˣ) :
    (((cyclotomicUnit p hp3 a : 𝓞 (realCyclotomicField p)) : realCyclotomicField p) :
        CyclotomicField p ℚ) *
        (1 - IsCyclotomicExtension.zeta p ℚ (CyclotomicField p ℚ)) =
      (IsCyclotomicExtension.zeta p ℚ (CyclotomicField p ℚ)) ^ cyclotomicUnitExp p a *
        (1 - (IsCyclotomicExtension.zeta p ℚ (CyclotomicField p ℚ)) ^ (a : ZMod p).val) :=
  (cyclotomicUnit_aux hp3 a).choose_spec

lemma cyclotomicUnit_one {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) :
    cyclotomicUnit p hp3 1 = 1 := by
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  let hζ := IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)
  have hζ_ne1 : 1 - IsCyclotomicExtension.zeta p ℚ (CyclotomicField p ℚ) ≠ 0 :=
    sub_ne_zero.mpr (hζ.ne_one hp.out.one_lt).symm
  apply Units.ext
  apply NumberField.RingOfIntegers.coe_injective
  apply Subtype.ext
  apply mul_right_cancel₀ hζ_ne1
  rw [cyclotomicUnit_coe_mul_one_sub_zeta]
  have h1val : ((1 : (ZMod p)ˣ) : ZMod p).val = 1 := by
    have : Fact (1 < p) := ⟨by omega⟩
    simpa using ZMod.val_one p
  have hexp : cyclotomicUnitExp p 1 = ((p + 1) / 2) * p := by
    rw [cyclotomicUnitExp, h1val, Nat.add_sub_cancel]
  rw [hexp, h1val, pow_one, mul_comm ((p + 1) / 2) p, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  simp

lemma cyclotomicUnit_neg {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) (a : (ZMod p)ˣ) :
    cyclotomicUnit p hp3 (-a) = -cyclotomicUnit p hp3 a := by
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  let hζ := IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)
  let ζ : CyclotomicField p ℚ := IsCyclotomicExtension.zeta p ℚ (CyclotomicField p ℚ)
  have hζ_ne1 : 1 - ζ ≠ 0 := sub_ne_zero.mpr (hζ.ne_one hp.out.one_lt).symm
  have hζ_ne0 : ζ ≠ 0 := hζ.ne_zero hp.out.ne_zero
  apply Units.ext
  apply NumberField.RingOfIntegers.coe_injective
  apply Subtype.ext
  apply mul_right_cancel₀ hζ_ne1
  apply mul_left_cancel₀ (pow_ne_zero (a : ZMod p).val hζ_ne0)
  have h1 := cyclotomicUnit_coe_mul_one_sub_zeta hp3 (-a)
  have h2 := cyclotomicUnit_coe_mul_one_sub_zeta hp3 a
  have hsum_val : (a : ZMod p).val + ((-a : (ZMod p)ˣ) : ZMod p).val = p := by
    have hlt1 : (a : ZMod p).val < p := ZMod.val_lt _
    have hlt2 : ((-a : (ZMod p)ˣ) : ZMod p).val < p := ZMod.val_lt _
    have hne1 : (a : ZMod p).val ≠ 0 := fun h0 ↦ a.ne_zero ((ZMod.val_eq_zero _).mp h0)
    have hmod : ((a : ZMod p).val + ((-a : (ZMod p)ˣ) : ZMod p).val) % p = 0 := by
      rw [← ZMod.val_add, Units.val_neg, add_neg_cancel, ZMod.val_zero]
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
    have hq1 : q = 1 := by
      rcases eq_or_ne q 0 with rfl | hq0
      · simp [hne1] at hq
      · have hqge : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq0
        nlinarith
    rw [hq1, mul_one] at hq; exact hq
  have hpow : ζ ^ cyclotomicUnitExp p (-a) = ζ ^ ((a : ZMod p).val + cyclotomicUnitExp p a) := by
    refine zeta_pow_eq_of_two_mul_cast_eq hp3 ?_
    have he1 := two_mul_cyclotomicUnitExp_cast hp3 (-a)
    have he2 := two_mul_cyclotomicUnitExp_cast hp3 a
    rw [Units.val_neg] at he1
    simp only [Nat.cast_mul, Nat.cast_ofNat] at he1 he2
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, ZMod.natCast_zmod_val]
    linear_combination he1 - he2
  have hzp_sum : ζ ^ (a : ZMod p).val * ζ ^ ((-a : (ZMod p)ˣ) : ZMod p).val = 1 := by
    rw [← pow_add, congrArg (ζ ^ ·) hsum_val, hζ.pow_eq_one]
  calc ζ ^ (a : ZMod p).val *
          (((((cyclotomicUnit p hp3 (-a) : 𝓞 (realCyclotomicField p)) :
            realCyclotomicField p) : CyclotomicField p ℚ)) * (1 - ζ))
      = ζ ^ (a : ZMod p).val * (ζ ^ cyclotomicUnitExp p (-a) *
          (1 - ζ ^ ((-a : (ZMod p)ˣ) : ZMod p).val)) := by rw [h1]
    _ = ζ ^ cyclotomicUnitExp p (-a) * (ζ ^ (a : ZMod p).val - 1) := by
        linear_combination -ζ ^ cyclotomicUnitExp p (-a) * hzp_sum
    _ = -ζ ^ ((a : ZMod p).val + cyclotomicUnitExp p a) * (1 - ζ ^ (a : ZMod p).val) := by
        rw [hpow]; ring
    _ = ζ ^ (a : ZMod p).val * (-(ζ ^ cyclotomicUnitExp p a * (1 - ζ ^ (a : ZMod p).val))) := by
        rw [pow_add]; ring
    _ = ζ ^ (a : ZMod p).val *
          ((((((-cyclotomicUnit p hp3 a : (𝓞 (realCyclotomicField p))ˣ) :
            𝓞 (realCyclotomicField p)) : realCyclotomicField p) : CyclotomicField p ℚ)) *
            (1 - ζ)) := by
        simp only [Units.val_neg, map_neg, NegMemClass.coe_neg, neg_mul]
        congr 2; exact h2.symm

lemma gal_cyclotomicUnit {p : ℕ} [hp : Fact p.Prime]
    [IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ)] (hp3 : 3 ≤ p)
    (σ : Gal(CyclotomicField p ℚ/ℚ)) (a : (ZMod p)ˣ) :
    Units.map (MulSemiringAction.toRingEquiv Gal(realCyclotomicField p/ℚ)
        (𝓞 (realCyclotomicField p))
        (AlgEquiv.restrictNormalHom (realCyclotomicField p) σ)).toRingHom
        (cyclotomicUnit p hp3 a) =
      cyclotomicUnit p hp3 (a * galEquivZMod p (CyclotomicField p ℚ) σ) *
        (cyclotomicUnit p hp3 (galEquivZMod p (CyclotomicField p ℚ) σ))⁻¹ := by
  let K := CyclotomicField p ℚ
  let hζ := IsCyclotomicExtension.zeta_spec p ℚ K
  let ζ : K := IsCyclotomicExtension.zeta p ℚ K
  let b : (ZMod p)ˣ := galEquivZMod p K σ
  have hζ_ne1 : 1 - ζ ≠ 0 := sub_ne_zero.mpr (hζ.ne_one hp.out.one_lt).symm
  have hσζ : σ ζ = ζ ^ (b : ZMod p).val := galEquivZMod_apply_of_pow_eq p K σ hζ.pow_eq_one
  rw [eq_mul_inv_iff_mul_eq]
  apply Units.ext
  apply NumberField.RingOfIntegers.coe_injective
  apply Subtype.ext
  apply mul_right_cancel₀ hζ_ne1
  have hcoe_gal :
      ((((Units.map (MulSemiringAction.toRingEquiv Gal(realCyclotomicField p/ℚ)
        (𝓞 (realCyclotomicField p))
        (AlgEquiv.restrictNormalHom (realCyclotomicField p) σ)).toRingHom
        (cyclotomicUnit p hp3 a) : (𝓞 (realCyclotomicField p))ˣ) :
          𝓞 (realCyclotomicField p)) : realCyclotomicField p) : K) =
      σ (((cyclotomicUnit p hp3 a : 𝓞 (realCyclotomicField p)) : realCyclotomicField p) : K) := by
    have hsm := congrArg (realCyclotomicField p).val
      (integralClosure.coe_smul (AlgEquiv.restrictNormalHom (realCyclotomicField p) σ)
        (cyclotomicUnit p hp3 a : 𝓞 (realCyclotomicField p)))
    exact hsm.trans (AlgEquiv.restrictNormalHom_apply (realCyclotomicField p) σ
      ((cyclotomicUnit p hp3 a : 𝓞 (realCyclotomicField p)) : realCyclotomicField p))
  have hσa := congrArg σ (cyclotomicUnit_coe_mul_one_sub_zeta hp3 a)
  simp only [map_mul, map_sub, map_one, map_pow] at hσa
  change σ (((cyclotomicUnit p hp3 a : 𝓞 (realCyclotomicField p)) :
      realCyclotomicField p) : K) * (1 - σ ζ) =
    σ ζ ^ cyclotomicUnitExp p a * (1 - σ ζ ^ (a : ZMod p).val) at hσa
  simp only [hσζ, ← pow_mul] at hσa
  have hpow_ab :
      ζ ^ ((b : ZMod p).val * (a : ZMod p).val) = ζ ^ ((a * b : (ZMod p)ˣ) : ZMod p).val := by
    have hcast : (((b : ZMod p).val * (a : ZMod p).val : ℕ) : ZMod p) =
        (((a * b : (ZMod p)ˣ) : ZMod p).val : ZMod p) := by
      simp [mul_comm]
    exact pow_eq_pow_of_modEq ((ZMod.natCast_eq_natCast_iff _ _ p).mp hcast) hζ.pow_eq_one
  have hpow_e : ζ ^ (cyclotomicUnitExp p b + (b : ZMod p).val * cyclotomicUnitExp p a) =
      ζ ^ cyclotomicUnitExp p (a * b) := by
    refine zeta_pow_eq_of_two_mul_cast_eq hp3 ?_
    have heb := two_mul_cyclotomicUnitExp_cast hp3 b
    have hea := two_mul_cyclotomicUnitExp_cast hp3 a
    have heab := two_mul_cyclotomicUnitExp_cast hp3 (a * b)
    simp only [Nat.cast_mul, Nat.cast_ofNat] at heb hea heab
    rw [Units.val_mul] at heab
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, ZMod.natCast_zmod_val]
    linear_combination heb + (b : ZMod p) * hea - heab
  have hb_mul := cyclotomicUnit_coe_mul_one_sub_zeta hp3 b
  have hab_mul := cyclotomicUnit_coe_mul_one_sub_zeta hp3 (a * b)
  calc ((((Units.map (MulSemiringAction.toRingEquiv Gal(realCyclotomicField p/ℚ)
            (𝓞 (realCyclotomicField p))
            (AlgEquiv.restrictNormalHom (realCyclotomicField p) σ)).toRingHom
            (cyclotomicUnit p hp3 a) * cyclotomicUnit p hp3 b :
              (𝓞 (realCyclotomicField p))ˣ) : 𝓞 (realCyclotomicField p)) :
                realCyclotomicField p) : K) * (1 - ζ)
      = σ (((cyclotomicUnit p hp3 a : 𝓞 (realCyclotomicField p)) :
          realCyclotomicField p) : K) *
          ((((cyclotomicUnit p hp3 b : 𝓞 (realCyclotomicField p)) :
            realCyclotomicField p) : K) * (1 - ζ)) := by
        push_cast; rw [hcoe_gal, mul_assoc]
    _ = σ (((cyclotomicUnit p hp3 a : 𝓞 (realCyclotomicField p)) :
          realCyclotomicField p) : K) * (1 - ζ ^ (b : ZMod p).val) *
          ζ ^ cyclotomicUnitExp p b := by rw [hb_mul]; ring
    _ = ζ ^ (cyclotomicUnitExp p b + (b : ZMod p).val * cyclotomicUnitExp p a) *
          (1 - ζ ^ ((b : ZMod p).val * (a : ZMod p).val)) := by
        rw [hσa, pow_add]; ring
    _ = ζ ^ cyclotomicUnitExp p (a * b) * (1 - ζ ^ ((a * b : (ZMod p)ˣ) : ZMod p).val) := by
        rw [hpow_e, hpow_ab]
    _ = (((cyclotomicUnit p hp3 (a * b) : 𝓞 (realCyclotomicField p)) :
          realCyclotomicField p) : K) * (1 - ζ) := hab_mul.symm

lemma norm_cyclotomicComplexEmbedding_cyclotomicUnit {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    (a : (ZMod p)ˣ) :
    ‖cyclotomicComplexEmbedding p
        (((cyclotomicUnit p hp3 a : 𝓞 (realCyclotomicField p)) : realCyclotomicField p) :
          CyclotomicField p ℚ)‖ =
      ‖1 - Complex.exp (2 * Real.pi * Complex.I * (((a : ZMod p).val : ℝ) / p))‖ /
        ‖1 - Complex.exp (2 * Real.pi * Complex.I / p)‖ := by
  let K := CyclotomicField p ℚ
  have : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  have h1 := congrArg (fun x ↦ ‖cyclotomicComplexEmbedding p x‖)
    (cyclotomicUnit_coe_mul_one_sub_zeta hp3 a)
  simp only [map_mul, map_sub, map_one, map_pow, cyclotomicComplexEmbedding_zeta, norm_mul,
    norm_pow] at h1
  have hnorm_exp : ‖Complex.exp (2 * Real.pi * Complex.I / p)‖ = 1 := by
    rw [show (2 * Real.pi * Complex.I / p : ℂ) = ((2 * Real.pi / p : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hpow_exp : Complex.exp (2 * Real.pi * Complex.I / p) ^ (a : ZMod p).val =
      Complex.exp (2 * Real.pi * Complex.I * (((a : ZMod p).val : ℝ) / p)) := by
    rw [← exp_natCast_mul]; congr 1; push_cast; ring
  rw [hnorm_exp, one_pow, one_mul, hpow_exp] at h1
  have hden_ne : ‖1 - Complex.exp (2 * Real.pi * Complex.I / p)‖ ≠ 0 := by
    refine norm_ne_zero_iff.mpr (sub_ne_zero.mpr ?_)
    exact ((Complex.isPrimitiveRoot_exp p hp.out.ne_zero).ne_one hp.out.one_lt).symm
  exact (eq_div_iff hden_ne).mpr h1

/-- The subgroup `C⁺ ≤ (𝓞 K⁺)ˣ` of real cyclotomic units, generated by `{ξ_a}` and `torsion K⁺`. -/
def cyclotomicUnitSubgroup (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) :
    Subgroup (𝓞 (realCyclotomicField p))ˣ :=
  Subgroup.closure (Set.range (cyclotomicUnit p hp3)) ⊔
    NumberField.Units.torsion (realCyclotomicField p)

lemma cyclotomicUnit_mem_cyclotomicUnitSubgroup {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (a : (ZMod p)ˣ) :
    cyclotomicUnit p hp3 a ∈ cyclotomicUnitSubgroup p hp3 :=
  Subgroup.mem_sup_left (Subgroup.subset_closure ⟨a, rfl⟩)

lemma cyclotomicUnitSubgroup_le_iff {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    {S : Subgroup (𝓞 (realCyclotomicField p))ˣ} :
    cyclotomicUnitSubgroup p hp3 ≤ S ↔
      (∀ a : (ZMod p)ˣ, cyclotomicUnit p hp3 a ∈ S) ∧
        NumberField.Units.torsion (realCyclotomicField p) ≤ S := by
  rw [cyclotomicUnitSubgroup, sup_le_iff, Subgroup.closure_le]
  simp [Set.range_subset_iff]

lemma neg_one_mem_cyclotomicUnitSubgroup {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    (-1 : (𝓞 (realCyclotomicField p))ˣ) ∈ cyclotomicUnitSubgroup p hp3 :=
  Subgroup.mem_sup_right <| by
    rw [torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
    exact ⟨2, by decide, by simp⟩

lemma cyclotomicUnitSubgroup_gal_invariant {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (σ : Gal(realCyclotomicField p/ℚ)) {u : (𝓞 (realCyclotomicField p))ˣ}
    (hu : u ∈ cyclotomicUnitSubgroup p hp3) :
    Units.map (MulSemiringAction.toRingEquiv Gal(realCyclotomicField p/ℚ)
        (𝓞 (realCyclotomicField p)) σ).toRingHom u ∈ cyclotomicUnitSubgroup p hp3 := by
  let K := CyclotomicField p ℚ
  have : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  have : IsAbelianGalois ℚ K := IsCyclotomicExtension.isAbelianGalois {p} ℚ K
  obtain ⟨σK, rfl⟩ := AlgEquiv.restrictNormalHom_surjective K σ
  let f : (𝓞 (realCyclotomicField p))ˣ →* (𝓞 (realCyclotomicField p))ˣ :=
    Units.map (MulSemiringAction.toRingEquiv Gal(realCyclotomicField p/ℚ)
      (𝓞 (realCyclotomicField p)) (AlgEquiv.restrictNormalHom (realCyclotomicField p) σK)).toRingHom
  change f u ∈ cyclotomicUnitSubgroup p hp3
  have hle : (cyclotomicUnitSubgroup p hp3).map f ≤ cyclotomicUnitSubgroup p hp3 := by
    rw [cyclotomicUnitSubgroup, Subgroup.map_sup, sup_le_iff]
    constructor
    · rw [MonoidHom.map_closure, Subgroup.closure_le]
      rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
      rw [show f (cyclotomicUnit p hp3 a) = _ from gal_cyclotomicUnit hp3 σK a]
      exact (cyclotomicUnitSubgroup p hp3).mul_mem
        (cyclotomicUnit_mem_cyclotomicUnitSubgroup hp3 _)
        ((cyclotomicUnitSubgroup p hp3).inv_mem (cyclotomicUnit_mem_cyclotomicUnitSubgroup hp3 _))
    · rintro _ ⟨v, hv, rfl⟩
      refine Subgroup.mem_sup_right ?_
      simp only [torsion, SetLike.mem_coe, CommGroup.mem_torsion,
        isOfFinOrder_iff_pow_eq_one] at hv ⊢
      obtain ⟨n, hn, hpow⟩ := hv
      exact ⟨n, hn, by rw [← map_pow, hpow, map_one]⟩
  exact hle ⟨u, hu, rfl⟩

/-! ### 2. Dedekind Group Determinant and Real Class Number Formula -/

section RealClassNumberFormula

private lemma sum_char_eq_zero_of_ne_one {G : Type*} [CommGroup G] [Fintype G]
    {χ : G →* ℂˣ} (hχ : χ ≠ 1) :
    ∑ σ : G, (χ σ : ℂ) = 0 := by
  have hne : ∃ τ : G, (χ τ : ℂ) ≠ 1 := by
    by_contra hall; push Not at hall
    exact hχ (MonoidHom.ext fun τ ↦ Units.ext (hall τ))
  obtain ⟨τ, hτ⟩ := hne
  have hmul : (χ τ : ℂ) * ∑ σ : G, (χ σ : ℂ) = ∑ σ : G, (χ σ : ℂ) := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ ↦ ?_
    simp [map_mul]
  have hsub : ((χ τ : ℂ) - 1) * ∑ σ : G, (χ σ : ℂ) = 0 := by linear_combination hmul
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hτ)

/-- **Dedekind group determinant lemma** for the unit regulator matrix: for a finite abelian group
`G` and `f : G → ℝ`, the matrix `M` with row `1` all `1`'s and row `τ ≠ 1` equal to
`f(τ * σ) - f(σ)` has `‖M.det‖ = |G| * ∏_{χ ≠ 1} ‖∑_{σ ∈ G} χ(σ) * f(σ)‖`. -/
private lemma norm_det_dedekind_matrix {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    [Fintype (G →* ℂˣ)] [DecidableEq (G →* ℂˣ)] (f : G → ℝ) :
    ‖(Matrix.of fun τ σ : G ↦
        if τ = 1 then (1 : ℂ) else ((f (τ * σ) - f σ : ℝ) : ℂ)).det‖ =
      (Fintype.card G : ℝ) *
        ∏ χ ∈ Finset.univ.erase (1 : G →* ℂˣ), ‖∑ σ : G, (χ σ : ℂ) * (f σ : ℂ)‖ := by
  have : NeZero (Monoid.exponent G) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent G) :=
    ⟨⟨_, Complex.isPrimitiveRoot_exp _ NeZero.out⟩, rootsOfUnity.isCyclic ℂ _⟩
  have hcard_dual : Fintype.card (G →* ℂˣ) = Fintype.card G := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G ℂ
  -- Pick a bijection `e : G ≃ (G →* ℂˣ)` with `e 1 = 1`.
  have he_ex : ∃ e : G ≃ (G →* ℂˣ), e 1 = 1 := by
    let e0 : G ≃ (G →* ℂˣ) := Fintype.equivOfCardEq hcard_dual.symm
    exact ⟨e0.trans (Equiv.swap (e0 1) 1), by simp⟩
  obtain ⟨e, he1⟩ := he_ex
  let M : Matrix G G ℂ := Matrix.of fun τ σ ↦
    if τ = 1 then (1 : ℂ) else ((f (τ * σ) - f σ : ℝ) : ℂ)
  let U : Matrix G G ℂ := Matrix.of fun σ ρ ↦ (e ρ σ : ℂ)
  let W : Matrix G G ℂ := Matrix.of fun τ ρ ↦ (e ρ τ⁻¹ : ℂ)
  let L : Matrix G G ℂ := Matrix.of fun τ ρ ↦ if τ = ρ then 1 else if ρ = 1 then -1 else 0
  let R : Matrix G G ℂ := Matrix.of fun ρ₁ ρ₂ ↦ if ρ₁ = ρ₂ then 1 else if ρ₁ = 1 then -1 else 0
  let D : G → ℂ := fun ρ ↦
    if ρ = 1 then (Fintype.card G : ℂ) else ∑ σ : G, (e ρ σ : ℂ) * (f σ : ℂ)
  -- Main factorization `M * U = L * W * R * diagonal D`.
  have hfact : M * U = L * W * R * Matrix.diagonal D := by
    ext τ ρ
    have hLWR : (L * W * R) τ ρ =
        if ρ = 1 then (if τ = 1 then 1 else 0)
        else if τ = 1 then 0 else (e ρ τ⁻¹ : ℂ) - 1 := by
      have hLW (τ' ρ' : G) : (L * W) τ' ρ' =
          if τ' = 1 then (1 : ℂ) else (e ρ' τ'⁻¹ : ℂ) - 1 := by
        rw [Matrix.mul_apply]
        by_cases hτ' : τ' = 1
        · subst hτ'
          rw [Finset.sum_eq_single (1 : G)]
          · simp [L, W]
          · intro x _ hx; simp [L, hx, Ne.symm hx]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hτ', ↓reduceIte]
          have hsum : ∑ x : G, L τ' x * W x ρ' = L τ' τ' * W τ' ρ' + L τ' 1 * W 1 ρ' := by
            rw [← Finset.sum_subset (Finset.subset_univ {τ', 1})]
            · rw [Finset.sum_pair hτ']
            · intro x _ hx
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
              simp [L, Ne.symm hx.1, hx.2]
          rw [hsum]; simp [L, W, hτ']; ring
      rw [Matrix.mul_apply]
      by_cases hρ : ρ = 1
      · subst hρ
        rw [Finset.sum_eq_single (1 : G)]
        · rw [hLW]; simp [R, he1]
        · intro x _ hx; simp [R, hx]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hρ, ↓reduceIte]
        have hsum : ∑ x : G, (L * W) τ x * R x ρ =
            (L * W) τ ρ * R ρ ρ + (L * W) τ 1 * R 1 ρ := by
          rw [← Finset.sum_subset (Finset.subset_univ {ρ, 1})]
          · rw [Finset.sum_pair hρ]
          · intro x _ hx
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
            simp [R, hx.1, hx.2]
        rw [hsum, hLW τ ρ, hLW τ 1]
        by_cases hτ : τ = 1
        · simp [R, hτ, Ne.symm hρ]
        · simp [R, hτ, he1, Ne.symm hρ]
    rw [Matrix.mul_diagonal, hLWR, Matrix.mul_apply]
    by_cases hρ : ρ = 1
    · subst hρ
      by_cases hτ : τ = 1
      · subst hτ; simp [M, U, D, he1]
      · simp only [M, U, D, Matrix.of_apply, he1, hτ, ↓reduceIte, MonoidHom.one_apply,
          Units.val_one, mul_one, zero_mul, Complex.ofReal_sub, Finset.sum_sub_distrib]
        have hshift : ∑ σ : G, (f (τ * σ) : ℂ) = ∑ σ : G, (f σ : ℂ) :=
          Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun _ ↦ rfl
        rw [hshift, sub_self]
    · have heρ_ne : e ρ ≠ 1 := fun h ↦ hρ (e.injective (h.trans he1.symm))
      by_cases hτ : τ = 1
      · subst hτ
        simp only [M, U, Matrix.of_apply, hρ, ↓reduceIte, one_mul, zero_mul]
        exact sum_char_eq_zero_of_ne_one heρ_ne
      · simp only [M, U, D, Matrix.of_apply, hτ, hρ, ↓reduceIte, Complex.ofReal_sub, sub_mul,
          Finset.sum_sub_distrib]
        have hshift : ∑ σ : G, (f (τ * σ) : ℂ) * (e ρ σ : ℂ) =
            (e ρ τ⁻¹ : ℂ) * ∑ σ : G, (e ρ σ : ℂ) * (f σ : ℂ) := by
          rw [Finset.mul_sum]
          refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ ↦ ?_
          simp only [Equiv.coe_mulLeft, map_mul, Units.val_mul]
          have hinv : (e ρ τ⁻¹ : ℂ) * (e ρ τ : ℂ) = 1 := by
            rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
          linear_combination (f (τ * σ) : ℂ) * (e ρ σ : ℂ) * hinv.symm
        rw [hshift, show ∑ σ : G, (f σ : ℂ) * (e ρ σ : ℂ) =
          ∑ σ : G, (e ρ σ : ℂ) * (f σ : ℂ) from Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
        ring
  -- Compute determinants: `det L = 1`, `det R = 1`, `‖det W‖ = ‖det U‖ ≠ 0`.
  have hdetL : L.det = 1 := by
    rw [L.twoBlockTriangular_det' (fun τ ↦ τ = 1) (fun i hi j hj ↦ by
      simp [L, hi, hj, Ne.symm hj])]
    have h1 : L.toBlock (fun τ ↦ τ = 1) (fun τ ↦ τ = 1) = 1 := by
      ext ⟨i, hi⟩ ⟨j, hj⟩; simp [Matrix.toBlock, L, hi, hj, Matrix.one_apply]
    have h2 : L.toBlock (fun τ ↦ ¬ τ = 1) (fun τ ↦ ¬ τ = 1) = 1 := by
      ext ⟨i, hi⟩ ⟨j, hj⟩; simp [Matrix.toBlock, L, hj, Matrix.one_apply]
    rw [h1, h2]
    convert (by rw [Matrix.det_one, Matrix.det_one, mul_one] :
      (1 : Matrix {τ : G // τ = 1} _ ℂ).det * (1 : Matrix {τ : G // ¬τ = 1} _ ℂ).det = 1)
  have hdetR : R.det = 1 := by
    rw [R.twoBlockTriangular_det (fun ρ ↦ ρ = 1) (fun i hi j hj ↦ by
      simp [R, hi, hj])]
    have h1 : R.toBlock (fun ρ ↦ ρ = 1) (fun ρ ↦ ρ = 1) = 1 := by
      ext ⟨i, hi⟩ ⟨j, hj⟩; simp [Matrix.toBlock, R, hi, hj, Matrix.one_apply]
    have h2 : R.toBlock (fun ρ ↦ ¬ ρ = 1) (fun ρ ↦ ¬ ρ = 1) = 1 := by
      ext ⟨i, hi⟩ ⟨j, hj⟩; simp [Matrix.toBlock, R, hi, Matrix.one_apply]
    rw [h1, h2]
    convert (by rw [Matrix.det_one, Matrix.det_one, mul_one] :
      (1 : Matrix {ρ : G // ρ = 1} _ ℂ).det * (1 : Matrix {ρ : G // ¬ρ = 1} _ ℂ).det = 1)
  have hnormW : ‖W.det‖ = ‖U.det‖ := by
    have hW : W = U.submatrix (Equiv.inv G) id := by ext τ ρ; rfl
    rw [hW, Matrix.det_permute, norm_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.inv G)) with h | h <;> simp [h]
  have hnormU_ne : ‖U.det‖ ≠ 0 := by
    have hUU : U.conjTranspose * U = (Fintype.card G : ℂ) • (1 : Matrix G G ℂ) := by
      ext ρ₁ ρ₂
      rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
      have hterm (σ : G) : U.conjTranspose ρ₁ σ * U σ ρ₂ = (((e ρ₁)⁻¹ * e ρ₂) σ : ℂ) := by
        simp only [Matrix.conjTranspose_apply, U, Matrix.of_apply, star_def,
          MonoidHom.mul_apply, MonoidHom.inv_apply, Units.val_mul, Units.val_inv_eq_inv_val]
        have hunit : ‖(e ρ₁ σ : ℂ)‖ = 1 := by
          have hpow : (e ρ₁ σ) ^ Fintype.card G = 1 := by
            rw [← map_pow, pow_card_eq_one, map_one]
          have h1 := congrArg (fun u : ℂˣ ↦ ‖(u : ℂ)‖) hpow
          simp only [Units.val_pow_eq_pow_val, Units.val_one, norm_pow, norm_one] at h1
          exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp h1
        have hconj : conj (e ρ₁ σ : ℂ) = (e ρ₁ σ : ℂ)⁻¹ := by
          have hmul : (e ρ₁ σ : ℂ) * conj (e ρ₁ σ : ℂ) = 1 := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hunit]; norm_num
          exact eq_inv_of_mul_eq_one_right hmul
        rw [hconj]
      simp_rw [hterm]
      by_cases hρ : ρ₁ = ρ₂
      · subst hρ; simp [inv_mul_cancel]
      · simp only [hρ, ↓reduceIte, smul_zero]
        exact sum_char_eq_zero_of_ne_one fun h ↦ hρ (e.injective (inv_mul_eq_one.mp h))
    have hdetUU := congrArg Matrix.det hUU
    rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_smul,
      Matrix.det_one, mul_one] at hdetUU
    intro h0
    have hU0 : U.det = 0 := norm_eq_zero.mp h0
    rw [hU0, mul_zero] at hdetUU
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hdetUU.symm
  have hdet_eq := congrArg (fun A ↦ ‖A.det‖) hfact
  simp only [Matrix.det_mul, Matrix.det_diagonal, hdetL, hdetR, one_mul, mul_one, norm_mul,
    hnormW, norm_prod] at hdet_eq
  rw [mul_comm ‖U.det‖] at hdet_eq
  have hM := mul_right_cancel₀ hnormU_ne hdet_eq
  rw [hM, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (1 : G))]
  have hD1 : ‖D 1‖ = (Fintype.card G : ℝ) := by simp [D]
  rw [hD1]
  congr 1
  refine Finset.prod_nbij' (fun ρ ↦ e ρ) (fun χ ↦ e.symm χ) ?_ ?_ ?_ ?_ ?_
  · intro ρ hρ
    refine Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_erase.mp hρ).1 (e.injective (h.trans he1.symm)),
        Finset.mem_univ _⟩
  · intro χ hχ
    refine Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hχ).1 (by rw [← he1, ← h,
      Equiv.apply_symm_apply]), Finset.mem_univ _⟩
  · intro ρ _; exact e.symm_apply_apply ρ
  · intro χ _; exact e.apply_symm_apply χ
  · intro ρ hρ
    have hρ1 : ρ ≠ 1 := (Finset.mem_erase.mp hρ).1
    simp [D, hρ1]

/-- Bijection `Gal(K⁺/ℚ) ≃ InfinitePlace K⁺` induced by `cyclotomicComplexEmbedding p`. -/
def galRealEquivInfinitePlace (p : ℕ) [Fact p.Prime] :
    Gal(realCyclotomicField p/ℚ) ≃ InfinitePlace (realCyclotomicField p) := by
  let φ0 : realCyclotomicField p →+* ℂ :=
    (cyclotomicComplexEmbedding p).toRingHom.comp (realCyclotomicField p).val.toRingHom
  let toPlace : Gal(realCyclotomicField p/ℚ) → InfinitePlace (realCyclotomicField p) :=
    fun σ ↦ InfinitePlace.mk (φ0.comp σ.toRingHom)
  have hinj : Function.Injective toPlace := by
    intro σ₁ σ₂ h
    rw [InfinitePlace.mk_eq_iff] at h
    have hreal : ComplexEmbedding.conjugate (φ0.comp σ₁.toRingHom) = φ0.comp σ₁.toRingHom :=
      ComplexEmbedding.isReal_iff.mp
        (IsTotallyReal.complexEmbedding_isReal (φ0.comp σ₁.toRingHom))
    have heq : φ0.comp σ₁.toRingHom = φ0.comp σ₂.toRingHom := by
      rcases h with h | h
      · exact h
      · rwa [hreal] at h
    ext x
    exact congrArg Subtype.val (φ0.injective (RingHom.congr_fun heq x))
  have hcard : Fintype.card Gal(realCyclotomicField p/ℚ) =
      Fintype.card (InfinitePlace (realCyclotomicField p)) := by
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      IsTotallyReal.nrComplexPlaces_eq_zero, add_zero, ← IsTotallyReal.finrank,
      ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
  exact Equiv.ofBijective toPlace ((Fintype.bijective_iff_injective_and_card toPlace).mpr
    ⟨hinj, hcard⟩)

@[simp]
lemma galRealEquivInfinitePlace_apply {p : ℕ} [Fact p.Prime]
    (σ : Gal(realCyclotomicField p/ℚ)) (x : realCyclotomicField p) :
    galRealEquivInfinitePlace p σ x =
      ‖cyclotomicComplexEmbedding p ((σ x : realCyclotomicField p) : CyclotomicField p ℚ)‖ := by
  rfl

/-- **Kummer–Sinnott Real Class Number Formula**: for every odd prime `p`, the class number of
`K⁺ = ℚ(ζ_p)⁺` equals the index of the real cyclotomic unit subgroup `C⁺` in `(𝓞 K⁺)ˣ`. -/
theorem classNumber_realCyclotomicField_eq_index_cyclotomicUnits {p : ℕ} [hp : Fact p.Prime]
    (hp3 : 3 ≤ p) :
    NumberField.classNumber (realCyclotomicField p) = (cyclotomicUnitSubgroup p hp3).index := by
  classical
  let K := CyclotomicField p ℚ
  let Kp := realCyclotomicField p
  have : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  have : IsAbelianGalois ℚ K := IsCyclotomicExtension.isAbelianGalois {p} ℚ K
  let G := Gal(Kp/ℚ)
  let cg : CommGroup G := { mul_comm := fun a b ↦ (algEquiv_commute_of_isAbelianGalois a b).eq }
  have : Fintype (G →* ℂˣ) := Fintype.ofFinite _
  -- Quotient map `q : (ZMod p)ˣ →* G` with kernel `{1, -1}`.
  let q : (ZMod p)ˣ →* G :=
    (AlgEquiv.restrictNormalHom Kp).comp (galEquivZMod p K).symm.toMonoidHom
  have hq_surj : Function.Surjective q :=
    (AlgEquiv.restrictNormalHom_surjective K).comp (galEquivZMod p K).symm.surjective
  have hq_neg (a : (ZMod p)ˣ) : q (-a) = q a := by
    have hneg1 : q (-1) = 1 := by
      dsimp only [q, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
      rw [← cyclotomicComplexConj_eq]
      ext ⟨x, hx⟩
      rw [AlgEquiv.restrictNormalHom_apply]
      exact hx ⟨cyclotomicComplexConj p, Subgroup.mem_zpowers _⟩
    rw [show -a = (-1) * a from Units.ext (by simp), map_mul, hneg1, one_mul]
  have hq_eq_iff (a b : (ZMod p)ˣ) : q a = q b ↔ a = b ∨ a = -b := by
    constructor
    · intro h
      have hker : a * b⁻¹ ∈ q.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]
      have hfix : (galEquivZMod p K).symm (a * b⁻¹) ∈ Kp.fixingSubgroup := by
        rw [IntermediateField.mem_fixingSubgroup_iff]
        intro x hx
        have h1 := AlgEquiv.restrictNormalHom_apply Kp ((galEquivZMod p K).symm (a * b⁻¹)) ⟨x, hx⟩
        have h2 : AlgEquiv.restrictNormalHom Kp ((galEquivZMod p K).symm (a * b⁻¹)) = 1 := hker
        rw [h2] at h1; exact h1.symm
      rw [IntermediateField.fixingSubgroup_fixedField, Subgroup.mem_zpowers_iff] at hfix
      obtain ⟨n, hn⟩ := hfix
      have hzn : a * b⁻¹ = (-1 : (ZMod p)ˣ) ^ n := by
        have := congrArg (galEquivZMod p K) hn
        rw [map_zpow, cyclotomicComplexConj_eq, MulEquiv.apply_symm_apply,
          MulEquiv.apply_symm_apply] at this
        exact this.symm
      rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · left
        rw [show m + m = 2 * m by ring, _root_.zpow_mul,
          show (-1 : (ZMod p)ˣ) ^ (2 : ℤ) = 1 by simp, _root_.one_zpow] at hzn
        exact mul_inv_eq_one.mp hzn
      · right
        rw [_root_.zpow_add, _root_.zpow_mul, show (-1 : (ZMod p)ˣ) ^ (2 : ℤ) = 1 by simp,
          _root_.one_zpow, one_mul, zpow_one] at hzn
        exact (mul_inv_eq_iff_eq_mul.mp hzn).trans (Units.ext (by simp))
    · rintro (rfl | rfl)
      · rfl
      · exact hq_neg b
  -- Choose a section `rep : G → (ZMod p)ˣ` of `q`, and define the unit family `u` on `G \ {1}`.
  let rep : G → (ZMod p)ˣ := Function.surjInv hq_surj
  have hrep (σ : G) : q (rep σ) = σ := Function.surjInv_eq hq_surj σ
  let ePlace : G ≃ InfinitePlace Kp := galRealEquivInfinitePlace p
  let w0 : InfinitePlace Kp := ePlace 1
  have hcard_compl : Fintype.card {w : InfinitePlace Kp // w ≠ w0} = NumberField.Units.rank Kp := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, NumberField.Units.rank]
  let eRank : {w : InfinitePlace Kp // w ≠ w0} ≃ Fin (NumberField.Units.rank Kp) :=
    Fintype.equivOfCardEq (hcard_compl.trans (Fintype.card_fin _).symm)
  let u : Fin (NumberField.Units.rank Kp) → (𝓞 Kp)ˣ :=
    fun i ↦ cyclotomicUnit p hp3 (rep (ePlace.symm (eRank.symm i).val))
  -- Step 1: Identify `Subgroup.closure (Set.range u) ⊔ torsion Kp = cyclotomicUnitSubgroup p hp3`.
  have hsub_eq : Subgroup.closure (Set.range u) ⊔ NumberField.Units.torsion Kp =
      cyclotomicUnitSubgroup p hp3 := by
    apply le_antisymm
    · refine sup_le ?_ le_sup_right
      rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      exact cyclotomicUnit_mem_cyclotomicUnitSubgroup hp3 _
    · refine sup_le ?_ le_sup_right
      rw [Subgroup.closure_le]
      rintro _ ⟨a, rfl⟩
      by_cases hqa : q a = 1
      · rcases (hq_eq_iff a 1).mp (hqa.trans (map_one q).symm) with rfl | rfl
        · rw [cyclotomicUnit_one]; exact one_mem _
        · rw [cyclotomicUnit_neg, cyclotomicUnit_one]
          refine Subgroup.mem_sup_right ?_
          rw [torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
          exact ⟨2, by decide, by simp⟩
      · have hw_ne : ePlace (q a) ≠ w0 := fun h ↦ hqa (ePlace.injective h)
        let i : Fin (NumberField.Units.rank Kp) := eRank ⟨ePlace (q a), hw_ne⟩
        have hui : u i = cyclotomicUnit p hp3 (rep (q a)) := by
          simp [u, i]
        rcases (hq_eq_iff a (rep (q a))).mp (hrep (q a)).symm with ha | ha
        · rw [ha, ← hui]
          exact Subgroup.mem_sup_left (Subgroup.subset_closure ⟨i, rfl⟩)
        · rw [ha, cyclotomicUnit_neg, ← hui, show -u i = (-1) * u i from Units.ext (by simp)]
          refine Subgroup.mul_mem _ ?_ (Subgroup.mem_sup_left (Subgroup.subset_closure ⟨i, rfl⟩))
          refine Subgroup.mem_sup_right ?_
          rw [torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
          exact ⟨2, by decide, by simp⟩
  -- Step 2: Define `f : G → ℝ` by `f σ = Real.log ‖1 - exp(2πi (rep σ).val / p)‖`.
  let f : G → ℝ := fun σ ↦
    Real.log ‖1 - Complex.exp (2 * Real.pi * Complex.I * (((rep σ : ZMod p).val : ℝ) / p))‖
  have hf_val (a : (ZMod p)ˣ) :
      Real.log ‖1 - Complex.exp (2 * Real.pi * Complex.I * (((a : ZMod p).val : ℝ) / p))‖ =
        f (q a) := by
    have hnorm_neg (b : (ZMod p)ˣ) :
        ‖1 - Complex.exp (2 * Real.pi * Complex.I * ((((-b : (ZMod p)ˣ) : ZMod p).val : ℝ) / p))‖ =
          ‖1 - Complex.exp (2 * Real.pi * Complex.I * (((b : ZMod p).val : ℝ) / p))‖ := by
      have hsum : (b : ZMod p).val + ((-b : (ZMod p)ˣ) : ZMod p).val = p := by
        have hlt1 := ZMod.val_lt (b : ZMod p)
        have hlt2 := ZMod.val_lt ((-b : (ZMod p)ˣ) : ZMod p)
        have hne1 : (b : ZMod p).val ≠ 0 := fun h0 ↦ b.ne_zero ((ZMod.val_eq_zero _).mp h0)
        have hmod : ((b : ZMod p).val + ((-b : (ZMod p)ˣ) : ZMod p).val) % p = 0 := by
          rw [← ZMod.val_add, Units.val_neg, add_neg_cancel, ZMod.val_zero]
        obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hmod
        have hk1 : k = 1 := by
          rcases eq_or_ne k 0 with rfl | hk0
          · simp [hne1] at hk
          · have hkge : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
            nlinarith
        rw [hk1, mul_one] at hk; exact hk
      have hexp : Complex.exp (2 * Real.pi * Complex.I *
            ((((-b : (ZMod p)ˣ) : ZMod p).val : ℝ) / p)) =
          conj (Complex.exp (2 * Real.pi * Complex.I * (((b : ZMod p).val : ℝ) / p))) := by
        rw [← Complex.exp_conj]
        have harg : (2 * Real.pi * Complex.I *
              ((((-b : (ZMod p)ˣ) : ZMod p).val : ℝ) / p)) =
            conj (2 * Real.pi * Complex.I * (((b : ZMod p).val : ℝ) / p)) +
              2 * Real.pi * Complex.I := by
          have hcast : ((((-b : (ZMod p)ˣ) : ZMod p).val : ℝ) : ℂ) =
              (p : ℂ) - (((b : ZMod p).val : ℝ) : ℂ) := by
            have : (((-b : (ZMod p)ˣ) : ZMod p).val : ℝ) = (p : ℝ) - (b : ZMod p).val := by
              have : (b : ZMod p).val ≤ p := by omega
              exact_mod_cast (show ((-b : (ZMod p)ˣ) : ZMod p).val = p - (b : ZMod p).val by omega)
            rw [this]; push_cast; rfl
          have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
          simp only [map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_I, map_ofNat,
            Complex.conj_natCast]
          rw [hcast]; field_simp; ring
        rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      calc ‖1 - Complex.exp (2 * Real.pi * Complex.I *
              ((((-b : (ZMod p)ˣ) : ZMod p).val : ℝ) / p))‖
          = ‖starRingEnd ℂ (1 - Complex.exp (2 * Real.pi * Complex.I *
              (((b : ZMod p).val : ℝ) / p)))‖ := by rw [map_sub, map_one, hexp]
        _ = ‖1 - Complex.exp (2 * Real.pi * Complex.I * (((b : ZMod p).val : ℝ) / p))‖ :=
            Complex.norm_conj _
    rcases (hq_eq_iff a (rep (q a))).mp (hrep (q a)).symm with ha | ha
    · dsimp only [f]; conv_lhs => rw [ha]
    · dsimp only [f]; conv_lhs => rw [ha]; rw [hnorm_neg]
  -- Step 3: Evaluate `finrank ℚ Kp * regOfFamily u` via `finrank_mul_regOfFamily_eq_det`.
  have hlog_place (τ σ : G) :
      Real.log (ePlace σ ((cyclotomicUnit p hp3 (rep τ) : 𝓞 Kp) : Kp)) = f (τ * σ) - f σ := by
    rw [show ePlace σ ((cyclotomicUnit p hp3 (rep τ) : 𝓞 Kp) : Kp) =
      ‖cyclotomicComplexEmbedding p ((σ ((cyclotomicUnit p hp3 (rep τ) : 𝓞 Kp) : Kp) : Kp) : K)‖
      from rfl]
    let σK : Gal(K/ℚ) := (galEquivZMod p K).symm (rep σ)
    have hσ_eq : AlgEquiv.restrictNormalHom Kp σK = σ := hrep σ
    have hgal := gal_cyclotomicUnit hp3 σK (rep τ)
    rw [hσ_eq, MulEquiv.apply_symm_apply] at hgal
    have hcoe_eq :
        ((σ ((cyclotomicUnit p hp3 (rep τ) : 𝓞 Kp) : Kp) : Kp) : K) =
          (((cyclotomicUnit p hp3 (rep τ * rep σ) : 𝓞 Kp) : Kp) : K) *
          ((((cyclotomicUnit p hp3 (rep σ) : 𝓞 Kp) : Kp) : K))⁻¹ := by
      have hne : ((((cyclotomicUnit p hp3 (rep σ) : 𝓞 Kp) : Kp) : K)) ≠ 0 := by
        intro h0
        have h1 : ((cyclotomicUnit p hp3 (rep σ) : 𝓞 Kp) : Kp) = 0 :=
          (realCyclotomicField p).val.injective (by simp [h0])
        have h2 : (cyclotomicUnit p hp3 (rep σ) : 𝓞 Kp) = 0 :=
          NumberField.RingOfIntegers.coe_eq_zero_iff.mp h1
        exact (cyclotomicUnit p hp3 (rep σ)).ne_zero h2
      rw [eq_mul_inv_iff_mul_eq₀ hne]
      rw [eq_mul_inv_iff_mul_eq] at hgal
      have h1 := congrArg (fun v : (𝓞 Kp)ˣ ↦ (((v : 𝓞 Kp) : Kp) : K)) hgal
      simp only [Units.val_mul, map_mul, MulMemClass.coe_mul] at h1
      have hsm : ((((σ • (cyclotomicUnit p hp3 (rep τ) : 𝓞 Kp) : 𝓞 Kp) : Kp) : K)) =
          ((σ ((cyclotomicUnit p hp3 (rep τ) : 𝓞 Kp) : Kp) : Kp) : K) :=
        congrArg (realCyclotomicField p).val
          (integralClosure.coe_smul σ (cyclotomicUnit p hp3 (rep τ) : 𝓞 Kp))
      exact (congrArg (· * _) hsm.symm).trans h1
    rw [hcoe_eq, map_mul, map_inv₀, norm_mul, norm_inv,
      norm_cyclotomicComplexEmbedding_cyclotomicUnit hp3 (rep τ * rep σ),
      norm_cyclotomicComplexEmbedding_cyclotomicUnit hp3 (rep σ)]
    have hne1 : ‖1 - Complex.exp (2 * Real.pi * Complex.I *
        ((((rep τ * rep σ : (ZMod p)ˣ) : ZMod p).val : ℝ) / p))‖ ≠ 0 := by
      refine norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun heq ↦ ?_)
      have hpow : Complex.exp (2 * Real.pi * Complex.I / p) ^
          ((rep τ * rep σ : (ZMod p)ˣ) : ZMod p).val = 1 := by
        rw [← exp_natCast_mul]
        convert heq.symm using 2; push_cast; ring
      have hdvd := (Complex.isPrimitiveRoot_exp p hp.out.ne_zero).dvd_of_pow_eq_one _ hpow
      have hlt := ZMod.val_lt ((rep τ * rep σ : (ZMod p)ˣ) : ZMod p)
      have hne0 : ((rep τ * rep σ : (ZMod p)ˣ) : ZMod p).val ≠ 0 := fun h0 ↦
        (rep τ * rep σ).ne_zero ((ZMod.val_eq_zero _).mp h0)
      exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hne0) hdvd) (not_le.mpr hlt)
    have hne2 : ‖1 - Complex.exp (2 * Real.pi * Complex.I *
        (((rep σ : ZMod p).val : ℝ) / p))‖ ≠ 0 := by
      refine norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun heq ↦ ?_)
      have hpow : Complex.exp (2 * Real.pi * Complex.I / p) ^ (rep σ : ZMod p).val = 1 := by
        rw [← exp_natCast_mul]
        convert heq.symm using 2; push_cast; ring
      have hdvd := (Complex.isPrimitiveRoot_exp p hp.out.ne_zero).dvd_of_pow_eq_one _ hpow
      have hlt := ZMod.val_lt (rep σ : ZMod p)
      have hne0 : (rep σ : ZMod p).val ≠ 0 := fun h0 ↦
        (rep σ).ne_zero ((ZMod.val_eq_zero _).mp h0)
      exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hne0) hdvd) (not_le.mpr hlt)
    have hden_ne : ‖1 - Complex.exp (2 * Real.pi * Complex.I / p)‖ ≠ 0 := by
      refine norm_ne_zero_iff.mpr (sub_ne_zero.mpr ?_)
      exact ((Complex.isPrimitiveRoot_exp p hp.out.ne_zero).ne_one hp.out.one_lt).symm
    rw [inv_div, div_mul_div_cancel₀ hden_ne, Real.log_div hne1 hne2, hf_val, hf_val, map_mul,
      hrep τ, hrep σ]
  have hreg_eq : regOfFamily u =
      ∏ χ ∈ Finset.univ.erase (1 : G →* ℂˣ), ‖∑ σ : G, (χ σ : ℂ) * (f σ : ℂ)‖ := by
    have hdet_reg := finrank_mul_regOfFamily_eq_det u w0 eRank
    let Mreal : Matrix G G ℝ := Matrix.of fun τ σ ↦
      if τ = 1 then (1 : ℝ) else f (τ * σ) - f σ
    have hMreal_eq : |(Matrix.of (fun i w : InfinitePlace Kp ↦
        if h : i = w0 then (w.mult : ℝ)
        else w.mult * Real.log (w (u (eRank ⟨i, h⟩))))).det| = |Mreal.det| := by
      rw [← Matrix.det_reindex_self ePlace.symm]
      congr 2; ext τ σ
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
        Equiv.symm_symm, IsTotallyReal.mult_eq, Nat.cast_one, one_mul, Mreal]
      by_cases hτ : τ = 1
      · subst hτ; simp [w0]
      · have hw_ne : ePlace τ ≠ w0 := fun h ↦ hτ (ePlace.injective h)
        simp only [hw_ne, hτ, ↓reduceDIte, ↓reduceIte, u, Equiv.symm_apply_apply]
        exact hlog_place τ σ
    have hM_norm : |Mreal.det| =
        ‖(Matrix.of fun τ σ : G ↦
          if τ = 1 then (1 : ℂ) else ((f (τ * σ) - f σ : ℝ) : ℂ)).det‖ := by
      have hcast : (Matrix.of fun τ σ : G ↦
            if τ = 1 then (1 : ℂ) else ((f (τ * σ) - f σ : ℝ) : ℂ)) =
          Complex.ofRealHom.mapMatrix Mreal := by
        ext τ σ; by_cases hτ : τ = 1 <;> simp [Mreal, hτ]
      rw [hcast, ← RingHom.map_det Complex.ofRealHom]
      change |Mreal.det| = ‖(Mreal.det : ℂ)‖
      rw [Complex.norm_real, Real.norm_eq_abs]
    have hded := @norm_det_dedekind_matrix G cg _ _ _ _ f
    have hcardG : (Module.finrank ℚ Kp : ℝ) = (Fintype.card G : ℝ) := by
      exact_mod_cast (IsGalois.card_aut_eq_finrank ℚ Kp).symm.trans (Nat.card_eq_fintype_card)
    rw [hMreal_eq, hM_norm, hded, ← hcardG] at hdet_reg
    have hfin_ne : (Module.finrank ℚ Kp : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
    convert mul_left_cancel₀ hfin_ne hdet_reg
  -- Step 4: Evaluate `h_{K⁺} * R_{K⁺}` via `classNumber_mul_regulator_div_torsionOrder_ratio`.
  have hprod_L :
      (NumberField.classNumber Kp : ℝ) * regulator Kp =
        ∏ χ ∈ Finset.univ.erase (1 : G →* ℂˣ), ‖∑ σ : G, (χ σ : ℂ) * (f σ : ℂ)‖ := by
    have hratio := classNumber_mul_regulator_div_torsionOrder_ratio ℚ Kp
    have htors_rat : torsionOrder ℚ = 2 := torsionOrder_eq_two_of_isTotallyReal ℚ
    have htors_Kp : torsionOrder Kp = 2 := torsionOrder_realCyclotomicField
    have hnrR_rat : nrRealPlaces ℚ = 1 :=
      (IsTotallyReal.finrank ℚ).symm.trans (Module.finrank_self ℚ)
    have hnrR_Kp : nrRealPlaces Kp = (p - 1) / 2 :=
      (IsTotallyReal.finrank Kp).symm.trans (finrank_realCyclotomicField hp3)
    have hnrC_rat : nrComplexPlaces ℚ = 0 := IsTotallyReal.nrComplexPlaces_eq_zero ℚ
    have hnrC_Kp : nrComplexPlaces Kp = 0 := IsTotallyReal.nrComplexPlaces_eq_zero Kp
    have hdiscr_Kp : |(NumberField.discr Kp : ℝ)| = (p : ℝ) ^ ((p - 3) / 2) :=
      abs_discr_realCyclotomicField hp3
    have hsub_r1 : ((nrRealPlaces Kp : ℤ) - nrRealPlaces ℚ) = ((p - 3) / 2 : ℕ) := by
      rw [hnrR_Kp, hnrR_rat]
      rcases hp.out.odd_of_ne_two (by omega) with ⟨m, rfl⟩; omega
    rw [Rat.classNumber_eq, regulator_rat_eq_one, htors_rat, htors_Kp, NumberField.discr_rat,
      hdiscr_Kp, hnrC_Kp, hnrC_rat, sub_self, zpow_zero, mul_one, hsub_r1, zpow_natCast] at hratio
    simp only [Nat.cast_one, Int.cast_one, abs_one, div_one, mul_one] at hratio
    have hlhs : ((NumberField.classNumber Kp : ℝ) * regulator Kp / (2 : ℕ)) / (1 / (2 : ℕ)) =
        (NumberField.classNumber Kp : ℝ) * regulator Kp := by push_cast; ring
    rw [hlhs] at hratio
    -- Convert `.re` of the real positive `L`-value product into its norm, then expand each factor.
    set P_L : ℂ := ∏ᶠ χ : {χ : G →* ℂˣ // χ ≠ 1},
      continuedLFunctionOfWeight
        (primitiveArtinCharacter ℚ Kp χ.val).character.toUnitaryIdealWeight 1
    have hP_re_eq_norm : P_L.re = ‖P_L‖ := by
      have him : P_L.im = 0 := im_finprod_continuedLFunction_primitiveArtinChar_one ℚ Kp
      have hpos : 0 < P_L.re := re_finprod_continuedLFunction_primitiveArtinChar_one_pos ℚ Kp
      rw [Complex.norm_eq_sqrt_sq_add_sq, him, sq (0 : ℝ), mul_zero, add_zero,
        Real.sqrt_sq hpos.le]
    have hP_finprod : P_L = ∏ χ ∈ Finset.univ.erase (1 : G →* ℂˣ),
        continuedLFunctionOfWeight
          (primitiveArtinCharacter ℚ Kp χ).character.toUnitaryIdealWeight 1 := by
      dsimp only [P_L]
      rw [finprod_eq_prod_of_fintype]
      exact (Finset.prod_subtype (Finset.univ.erase (1 : G →* ℂˣ))
        (p := fun χ : G →* ℂˣ ↦ χ ≠ 1) (fun χ ↦ by simp)
        (fun χ ↦ continuedLFunctionOfWeight
          (primitiveArtinCharacter ℚ Kp χ).character.toUnitaryIdealWeight 1)).symm
    rw [hP_re_eq_norm, hP_finprod, norm_prod] at hratio
    -- Rewrite each `‖L(1, ψ_χ)‖` using `norm_dirichletLFunction_one_of_even`.
    have hfactor (χ : G →* ℂˣ) (hχ : χ ≠ 1) :
        ‖continuedLFunctionOfWeight
            (primitiveArtinCharacter ℚ Kp χ).character.toUnitaryIdealWeight 1‖ =
          (2 / Real.sqrt p) * ‖∑ σ : G, (χ⁻¹ σ : ℂ) * (f σ : ℂ)‖ := by
      rw [continuedLFunction_realCyclotomicField_eq_dirichletLFunction hχ]
      set ψ := (galRealCharEquivEvenDirichlet p χ).val
      have hψ_even : ψ.Even :=
        mem_evenDirichletSubgroup_iff.mp (galRealCharEquivEvenDirichlet p χ).property
      have hψ_ne : ψ ≠ 1 := fun h ↦
        hχ ((galRealCharEquivEvenDirichlet p).injective (Subtype.ext (by simpa [ψ] using h)))
      rw [norm_dirichletLFunction_one_of_even hψ_even hψ_ne]
      have hsum2 : ∑ a : (ZMod p)ˣ,
          ψ⁻¹ (a : ZMod p) *
            ((Real.log ‖1 - Complex.exp (2 * Real.pi * Complex.I *
              (((a : ZMod p).val : ℝ) / p))‖ : ℝ) : ℂ) =
          (2 : ℂ) * ∑ σ : G, (χ⁻¹ σ : ℂ) * (f σ : ℂ) := by
        -- Each fiber of `q : (ZMod p)ˣ →* G` has size 2: `{rep σ, -rep σ}`.
        have hψ_eq (a : (ZMod p)ˣ) : ψ⁻¹ (a : ZMod p) = (χ⁻¹ (q a) : ℂ) := by
          have hinv : ψ⁻¹ = (galRealCharEquivEvenDirichlet p χ⁻¹).val := by
            change ((galRealCharEquivEvenDirichlet p χ)⁻¹).val = _
            rw [map_inv]
          rw [hinv]
          exact galRealCharEquivEvenDirichlet_apply_coe χ⁻¹ a
        simp_rw [hψ_eq, hf_val]
        have hfib : ∑ a : (ZMod p)ˣ, (χ⁻¹ (q a) : ℂ) * (f (q a) : ℂ) =
            ∑ σ : G, ∑ a ∈ Finset.univ.filter (fun a ↦ q a = σ),
              (χ⁻¹ (q a) : ℂ) * (f (q a) : ℂ) :=
          (Finset.sum_fiberwise_of_maps_to (g := q) (fun _ _ ↦ Finset.mem_univ _) _).symm
        rw [hfib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        have hfilt : Finset.univ.filter (fun a : (ZMod p)ˣ ↦ q a = σ) = {rep σ, -rep σ} := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          conv_lhs => rw [← hrep σ]
          exact hq_eq_iff a (rep σ)
        have hne_neg : rep σ ≠ -rep σ := by
          intro h
          have h1 := congrArg Units.val h
          rw [Units.val_neg] at h1
          have h2 : (2 : ZMod p) * (rep σ : ZMod p) = 0 := by linear_combination h1
          have h2ne : (2 : ZMod p) ≠ 0 := by
            intro h0; have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h0)
            omega
          exact (rep σ).ne_zero ((mul_eq_zero.mp h2).resolve_left h2ne)
        rw [hfilt, Finset.sum_pair hne_neg, hq_neg, hrep σ]; ring
      rw [hsum2, norm_mul, Complex.norm_ofNat]; ring
    have hprod_rewrite :
        ∏ χ ∈ Finset.univ.erase (1 : G →* ℂˣ),
            ‖continuedLFunctionOfWeight
              (primitiveArtinCharacter ℚ Kp χ).character.toUnitaryIdealWeight 1‖ =
          (2 / Real.sqrt p) ^ ((p - 3) / 2) *
            ∏ χ ∈ Finset.univ.erase (1 : G →* ℂˣ), ‖∑ σ : G, (χ σ : ℂ) * (f σ : ℂ)‖ := by
      rw [Finset.prod_congr rfl fun χ hχ ↦ hfactor χ (Finset.mem_erase.mp hχ).1,
        Finset.prod_mul_distrib, Finset.prod_const]
      have hcard_er : (Finset.univ.erase (1 : G →* ℂˣ)).card = (p - 3) / 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          ← Nat.card_eq_fintype_card, card_galRealChar hp3]
        rcases hp.out.odd_of_ne_two (by omega) with ⟨m, rfl⟩; omega
      rw [hcard_er]
      congr 1
      refine Finset.prod_nbij' (fun χ ↦ χ⁻¹) (fun χ ↦ χ⁻¹) ?_ ?_ ?_ ?_ ?_
      · intro χ hχ
        exact Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hχ).1 (inv_eq_one.mp h),
          Finset.mem_univ _⟩
      · intro χ hχ
        exact Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hχ).1 (inv_eq_one.mp h),
          Finset.mem_univ _⟩
      · intro χ _; exact inv_inv χ
      · intro χ _; exact inv_inv χ
      · intro χ _; rfl
    rw [hprod_rewrite] at hratio
    have hcancel : Real.sqrt ((p : ℝ) ^ ((p - 3) / 2)) / (2 : ℝ) ^ ((p - 3) / 2) *
        (2 / Real.sqrt p) ^ ((p - 3) / 2) = 1 := by
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
      have hsq_pos : (0 : ℝ) < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
      have hsqrt_pow : ∀ n : ℕ, Real.sqrt ((p : ℝ) ^ n) = (Real.sqrt p) ^ n := fun n ↦ by
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hp_pos.le _), ih]
      rw [hsqrt_pow, div_pow]
      field_simp
    rw [hratio, ← mul_assoc, hcancel, one_mul]
  -- Step 5: Combine `regOfFamily u = h_{K⁺} * R_{K⁺}` with `regOfFamily_div_regulator`.
  have hdiv : (NumberField.classNumber Kp : ℝ) = (cyclotomicUnitSubgroup p hp3).index := by
    rw [← hsub_eq, ← regOfFamily_div_regulator u, hreg_eq, ← hprod_L,
      mul_div_cancel_right₀ _ (regulator_ne_zero Kp)]
  exact_mod_cast hdiv

end RealClassNumberFormula

end Iwasawa
