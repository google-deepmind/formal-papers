/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ModularityLifting.RealClassFormula
public import TauCeti.NumberTheory.NumberField.ClassNumber.RingEquiv

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.RingTheory.Norm.Transitivity
import TauCeti.NumberTheory.DedekindDomain.RelNorm

/-!
# Teichmüller Eigenspace Decomposition for `K⁺ = ℚ(ζ_p)⁺`

For an odd prime `p`, let `K⁺ = realCyclotomicField p` with Galois group `G = Gal(K⁺/ℚ)` of order
`(p - 1) / 2`, which is coprime to `p`.

This module establishes:
1. **`p`-primary subgroups** (`Iwasawa.pPrimarySubgroup`) and their cardinality
   `Nat.card (pPrimarySubgroup p M) = p ^ (Nat.card M).factorization p` for any finite abelian
   group `M`.
2. **Mod-`p^N` Teichmüller lifts** (`Iwasawa.teichmullerModPow`) and the even Teichmüller
   character `Iwasawa.galRealTeichmullerSq : Gal(K⁺/ℚ) →* (ZMod (p ^ N))ˣ` representing `ω_p^2`.
3. **Eigenspace decomposition** (`Iwasawa.realGalEigenspace`): for any finite abelian `G`-module
   `M`, `pPrimarySubgroup p M` decomposes as the direct product of its eigenspaces for
   `ω_p^{2i}` (`0 ≤ i < (p - 1) / 2`), giving
   `Nat.card (pPrimarySubgroup p M) = ∏ i ∈ Finset.range ((p - 1) / 2), Nat.card (M[p^∞](ω^{2i}))`.
4. **Product identity for `A⁺` and `(E⁺ / C⁺)[p^∞]`**
   (`Iwasawa.prod_card_realClassGroupEigenspace_eq_prod_card_realUnitQuotEigenspace`): combining
   Kummer–Sinnott (`classNumber_realCyclotomicField_eq_index_cyclotomicUnits`) with norm triviality
   of the `i = 0` eigenspace for both `ClassGroup (𝓞 K⁺)` and `(𝓞 K⁺)ˣ ⧸ C⁺`,
   `∏_{1 ≤ i < (p-1)/2} |A⁺(ω^{2i})| = ∏_{1 ≤ i < (p-1)/2} |(E⁺ / C⁺)[p^∞](ω^{2i})|`.

## References

- L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., Springer GTM 83, Ch. 6 & Ch. 8.
- K. Rubin, *The main conjecture* (Appendix to S. Lang, *Cyclotomic Fields I and II*, GTM 121).
-/

public section

noncomputable section

namespace Iwasawa

open NumberField IsCyclotomicExtension.Rat
open scoped nonZeroDivisors NumberField Pointwise

/-! ### 1. `p`-Primary Subgroups of Finite Abelian Groups -/

/-- The `p`-primary subgroup `M[p^∞] = {x : M | ∃ n, x ^ (p ^ n) = 1}` of an abelian group `M`. -/
def pPrimarySubgroup (p : ℕ) (M : Type*) [CommGroup M] : Subgroup M where
  carrier := {x : M | ∃ n : ℕ, x ^ (p ^ n) = 1}
  mul_mem' := by
    rintro x y ⟨n₁, h₁⟩ ⟨n₂, h₂⟩
    refine ⟨n₁ + n₂, ?_⟩
    rw [mul_pow, pow_add, pow_mul, h₁, one_pow, one_mul, mul_comm (p ^ n₁), pow_mul, h₂, one_pow]
  one_mem' := ⟨0, one_pow _⟩
  inv_mem' := by
    rintro x ⟨n, hn⟩
    exact ⟨n, by rw [inv_pow, hn, inv_one]⟩

@[simp]
lemma mem_pPrimarySubgroup_iff {p : ℕ} {M : Type*} [CommGroup M] {x : M} :
    x ∈ pPrimarySubgroup p M ↔ ∃ n : ℕ, x ^ (p ^ n) = 1 :=
  Iff.rfl

/-- For a finite abelian group `M` and prime `p`, the cardinality of `pPrimarySubgroup p M` is
`p ^ (Nat.card M).factorization p`. -/
theorem card_pPrimarySubgroup (p : ℕ) [hp : Fact p.Prime] (M : Type*) [CommGroup M] [Finite M] :
    Nat.card (pPrimarySubgroup p M) = p ^ (Nat.card M).factorization p := by
  let _ : Fintype M := Fintype.ofFinite M
  let n : ℕ := Nat.card M
  have hn_pos : 0 < n := Nat.card_pos
  have hn_ne : n ≠ 0 := hn_pos.ne'
  let e : ℕ := n.factorization p
  let m : ℕ := n / p ^ e
  have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
  have hpe_m : p ^ e * m = n := Nat.mul_div_cancel' hpe_dvd
  have hp_ndvd_m : ¬ p ∣ m := by
    intro hpm
    have hdvd1 : p ^ (e + 1) ∣ n := by
      rw [pow_succ, ← hpe_m]
      exact mul_dvd_mul_left (p ^ e) hpm
    have hle := (hp.out.pow_dvd_iff_le_factorization hn_ne).mp hdvd1
    omega
  have hcop_pm : Nat.Coprime p m := (hp.out.coprime_iff_not_dvd).mpr hp_ndvd_m
  have hcop : Nat.Coprime (p ^ e) m := Nat.Coprime.pow_left e hcop_pm
  let P := pPrimarySubgroup p M
  let Q : Subgroup M :=
    { carrier := {x : M | x ^ m = 1}
      mul_mem' := fun hx hy ↦ show (_ * _) ^ m = 1 by rw [mul_pow, hx, hy, mul_one]
      one_mem' := one_pow _
      inv_mem' := fun hx ↦ show _⁻¹ ^ m = 1 by rw [inv_pow, hx, inv_one] }
  -- Bezout's identity yields a direct-product equivalence `P × Q ≃* M`.
  have hbez : ∃ a b : ℤ, ((p ^ e : ℕ) : ℤ) * a + (m : ℤ) * b = 1 := by
    refine ⟨Nat.gcdA (p ^ e) m, Nat.gcdB (p ^ e) m, ?_⟩
    have h := Nat.gcd_eq_gcd_ab (p ^ e) m
    rw [hcop.gcd_eq_one, Nat.cast_one] at h
    exact h.symm
  obtain ⟨a, b, hab⟩ := hbez
  have hpow_n (x : M) : x ^ n = 1 := by
    rw [show n = Fintype.card M from Nat.card_eq_fintype_card]; exact pow_card_eq_one
  let mulHom : P × Q →* M :=
    { toFun := fun pq ↦ pq.1.val * pq.2.val
      map_one' := by simp
      map_mul' := fun x y ↦ by simp [mul_left_comm, mul_assoc] }
  have hmul_bij : Function.Bijective mulHom := by
    constructor
    · intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
      have hxy : x₁.val * x₂.val⁻¹ = y₂.val * y₁.val⁻¹ := by
        have h1 : x₁.val * y₁.val = x₂.val * y₂.val := h
        calc x₁.val * x₂.val⁻¹ = (x₁.val * y₁.val) * (y₁.val⁻¹ * x₂.val⁻¹) := by group
          _ = (x₂.val * y₂.val) * (y₁.val⁻¹ * x₂.val⁻¹) := by rw [h1]
          _ = (x₂.val * x₂.val⁻¹) * (y₂.val * y₁.val⁻¹) := by
              rw [mul_comm y₁.val⁻¹, mul_mul_mul_comm]
          _ = y₂.val * y₁.val⁻¹ := by rw [mul_inv_cancel, one_mul]
      have hP : x₁.val * x₂.val⁻¹ ∈ P := P.mul_mem x₁.property (P.inv_mem x₂.property)
      have hQ : x₁.val * x₂.val⁻¹ ∈ Q := hxy ▸ Q.mul_mem y₂.property (Q.inv_mem y₁.property)
      obtain ⟨k, hk⟩ := hP
      have hcopk : Nat.Coprime (p ^ k) m := Nat.Coprime.pow_left k hcop_pm
      have hord : orderOf (x₁.val * x₂.val⁻¹) ∣ Nat.gcd (p ^ k) m :=
        Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hk) (orderOf_dvd_of_pow_eq_one hQ)
      rw [hcopk.gcd_eq_one, Nat.dvd_one, orderOf_eq_one_iff] at hord
      have hx : x₁ = x₂ := Subtype.ext (mul_inv_eq_one.mp hord)
      have hy : y₁ = y₂ := Subtype.ext (mul_inv_eq_one.mp (hxy.symm.trans hord)).symm
      exact Prod.ext hx hy
    · intro x
      have hxP : (x ^ m) ^ b ∈ P := by
        refine ⟨e, ?_⟩
        rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul,
          show (m : ℤ) * (b * ((p ^ e : ℕ) : ℤ)) = (n : ℤ) * b by
            rw [← hpe_m, Nat.cast_mul]; ring,
          zpow_mul, zpow_natCast, hpow_n, one_zpow]
      have hxQ : (x ^ (p ^ e)) ^ a ∈ Q := by
        change ((x ^ (p ^ e)) ^ a) ^ m = 1
        rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul,
          show ((p ^ e : ℕ) : ℤ) * (a * (m : ℤ)) = (n : ℤ) * a by
            rw [← hpe_m, Nat.cast_mul]; ring,
          zpow_mul, zpow_natCast, hpow_n, one_zpow]
      refine ⟨(⟨(x ^ m) ^ b, hxP⟩, ⟨(x ^ (p ^ e)) ^ a, hxQ⟩), ?_⟩
      change (x ^ m) ^ b * (x ^ (p ^ e)) ^ a = x
      rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul, ← zpow_add,
        add_comm, hab, zpow_one]
  have hcard_prod : Nat.card P * Nat.card Q = n := by
    rw [← Nat.card_prod]
    exact Nat.card_congr (Equiv.ofBijective mulHom hmul_bij)
  -- Every prime dividing `|P|` equals `p` (by Cauchy's theorem), and `p ∤ |Q|`.
  have hP_pow : Nat.card P = p ^ (Nat.card P).factorization p := by
    have hk : Nat.card P = p ^ (Nat.card P).primeFactorsList.length := by
      apply Nat.eq_prime_pow_of_unique_prime_dvd (Nat.card_pos (α := P)).ne'
      intro q hq hqdvd
      obtain ⟨g, hord⟩ := exists_prime_orderOf_dvd_card' q hqdvd (hp := ⟨hq⟩)
      obtain ⟨k, hk⟩ := g.property
      have hdvd : q ∣ p ^ k := by
        rw [← hord]
        exact orderOf_dvd_of_pow_eq_one (Subtype.ext hk)
      exact (Nat.prime_dvd_prime_iff_eq hq hp.out).mp (hq.dvd_of_dvd_pow hdvd)
    rw [hk, hp.out.factorization_pow, Finsupp.single_eq_same]
  have hQ_ndvd : ¬ p ∣ Nat.card Q := by
    intro hdvd
    obtain ⟨g, hord⟩ := exists_prime_orderOf_dvd_card' p hdvd
    have hgm : g ^ m = 1 := Subtype.ext g.property
    have hp_dvd_m : p ∣ m := hord ▸ orderOf_dvd_of_pow_eq_one hgm
    exact hp_ndvd_m hp_dvd_m
  have hfac_eq : (Nat.card P).factorization p = e := by
    have h1 := congrArg (fun k ↦ k.factorization p) hcard_prod
    rw [Nat.factorization_mul (Nat.card_pos (α := P)).ne' (Nat.card_pos (α := Q)).ne',
      add_apply, Nat.factorization_eq_zero_of_not_dvd hQ_ndvd, add_zero] at h1
    exact h1
  rw [hP_pow, hfac_eq]

lemma exists_pow_prime_pow_eq_one_pPrimary {p : ℕ} [Fact p.Prime] {M : Type*} [CommGroup M]
    [Finite M] :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ x : pPrimarySubgroup p M, x ^ (p ^ N) = 1 := by
  let e := (Nat.card M).factorization p
  refine ⟨e + 1, by omega, fun x ↦ ?_⟩
  let _ : Fintype (pPrimarySubgroup p M) := Fintype.ofFinite _
  have hcard : Fintype.card (pPrimarySubgroup p M) = p ^ e := by
    rw [← Nat.card_eq_fintype_card, card_pPrimarySubgroup]
  rw [pow_succ, pow_mul, ← hcard, pow_card_eq_one, one_pow]

/-! ### 2. Mod-`p^N` Teichmüller Lifts and Even Teichmüller Character on `Gal(K⁺/ℚ)` -/

private lemma int_pow_prime_pow_sub_dvd {p : ℕ} {x y : ℤ}
    (h : (p : ℤ) ∣ x - y) (k : ℕ) :
    ((p : ℤ) ^ (k + 1)) ∣ x ^ (p ^ k) - y ^ (p ^ k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    obtain ⟨d, hd⟩ := ih
    let a : ℤ := x ^ (p ^ k)
    let b : ℤ := y ^ (p ^ k)
    have ha : a = (p : ℤ) ^ (k + 1) * d + b := by linear_combination hd
    have hstep : x ^ (p ^ (k + 1)) - y ^ (p ^ (k + 1)) = a ^ p - b ^ p := by
      rw [pow_succ, pow_mul, pow_mul]
    rw [hstep, ha, add_pow, Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul, tsub_zero,
      add_sub_cancel_right]
    refine Finset.dvd_sum fun j _ ↦ ?_
    rcases j with _ | j
    · simp only [zero_add, Nat.choose_one_right, pow_one]
      refine ⟨b ^ (p - 1) * d, ?_⟩
      rw [pow_succ]; ring
    · have hexp : k + 2 ≤ (k + 1) * (j + 2) := by nlinarith
      have hdvd_pow : (p : ℤ) ^ (k + 2) ∣ ((p : ℤ) ^ (k + 1) * d) ^ (j + 2) := by
        rw [mul_pow, ← pow_mul]
        exact dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) hexp) _
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd_pow _) _

/-- The mod-`p^N` Teichmüller lift `ω_N : (ZMod p)ˣ →* (ZMod (p ^ N))ˣ`, defined on elements by
`a ↦ a.val ^ (p ^ (N - 1)) mod p^N`. -/
def teichmullerModPow (p N : ℕ) [hp : Fact p.Prime] : (ZMod p)ˣ →* (ZMod (p ^ N))ˣ where
  toFun a :=
    let hcop : ((a : ZMod p).val).Coprime (p ^ N) :=
      Nat.Coprime.pow_right N <|
        (hp.out.coprime_iff_not_dvd.mpr fun hdvd ↦ by
          have hlt : (a : ZMod p).val < p := ZMod.val_lt _
          have hne : (a : ZMod p).val ≠ 0 := fun h0 ↦ a.ne_zero ((ZMod.val_eq_zero _).mp h0)
          exact not_le.mpr hlt (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd)).symm
    (ZMod.unitOfCoprime (a : ZMod p).val hcop) ^ (p ^ (N - 1))
  map_one' := by
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one]
    have h1 : (1 : ZMod p).val = 1 := by
      have : Fact (1 < p) := ⟨hp.out.one_lt⟩
      exact ZMod.val_one p
    rw [h1, Nat.cast_one, one_pow]
  map_mul' a b := by
    rcases N with _ | N
    · apply Units.ext
      exact Subsingleton.elim (α := ZMod 1) _ _
    · apply Units.ext
      simp only [Units.val_mul, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, ← mul_pow,
        Nat.add_sub_cancel]
      have hdvd_p : (p : ℤ) ∣ (((a * b : (ZMod p)ˣ) : ZMod p).val : ℤ) -
          ((a : ZMod p).val : ℤ) * ((b : ZMod p).val : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp [Units.val_mul]
      have hdvd := int_pow_prime_pow_sub_dvd hdvd_p N
      rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at hdvd
      have heq : ((((a * b : (ZMod p)ˣ) : ZMod p).val : ℤ) ^ (p ^ N) : ZMod (p ^ (N + 1))) =
          ((((a : ZMod p).val : ℤ) * ((b : ZMod p).val : ℤ)) ^ (p ^ N) : ZMod (p ^ (N + 1))) :=
        sub_eq_zero.mp (by simpa using hdvd)
      simpa [Nat.cast_pow, Int.cast_pow, Int.cast_mul, Int.cast_natCast] using heq

lemma teichmullerModPow_pow_pred {p N : ℕ} [hp : Fact p.Prime] (a : (ZMod p)ˣ) :
    (teichmullerModPow p N a) ^ (p - 1) = 1 := by
  rw [← map_pow]
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
  rw [← hcard, pow_card_eq_one, map_one]

lemma teichmullerModPow_neg_one {p N : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) :
    teichmullerModPow p N (-1) = -1 := by
  rcases N with _ | N
  · apply Units.ext
    exact Subsingleton.elim (α := ZMod 1) _ _
  · apply Units.ext
    simp only [teichmullerModPow, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_pow_eq_pow_val,
      ZMod.coe_unitOfCoprime, Units.val_neg, Units.val_one, Nat.add_sub_cancel]
    have hdvd_p : (p : ℤ) ∣ (((-1 : (ZMod p)ˣ) : ZMod p).val : ℤ) - (-1 : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp
    have hdvd := int_pow_prime_pow_sub_dvd hdvd_p N
    rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at hdvd
    have hodd : Odd (p ^ N) := (hp.out.odd_of_ne_two (by omega)).pow
    have hneg : (-1 : ℤ) ^ (p ^ N) = -1 := hodd.neg_one_pow
    rw [hneg] at hdvd
    have heq : (((((-1 : (ZMod p)ˣ) : ZMod p).val : ℤ) ^ (p ^ N) : ℤ) : ZMod (p ^ (N + 1))) =
        ((-1 : ℤ) : ZMod (p ^ (N + 1))) :=
      sub_eq_zero.mp (by simpa using hdvd)
    simpa [Int.cast_pow, Int.cast_natCast] using heq

lemma teichmullerModPow_mod_p {p N : ℕ} [hp : Fact p.Prime] (hN : 1 ≤ N) (a : (ZMod p)ˣ) :
    ZMod.castHom (dvd_pow_self p (by omega : N ≠ 0)) (ZMod p)
      (teichmullerModPow p N a : ZMod (p ^ N)) = (a : ZMod p) := by
  simp only [teichmullerModPow, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_pow_eq_pow_val,
    ZMod.coe_unitOfCoprime, map_pow, map_natCast, ZMod.natCast_zmod_val]
  have hfermat : ∀ k : ℕ, (a : ZMod p) ^ (p ^ k) = (a : ZMod p) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
  exact hfermat (N - 1)

lemma teichmullerModPow_compat {p N₁ N₂ : ℕ} [hp : Fact p.Prime] (hN₁ : 1 ≤ N₁) (hle : N₁ ≤ N₂)
    (a : (ZMod p)ˣ) :
    ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ N₁))
      (teichmullerModPow p N₂ a : ZMod (p ^ N₂)) =
      (teichmullerModPow p N₁ a : ZMod (p ^ N₁)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN₁
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hle
  simp only [teichmullerModPow, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_pow_eq_pow_val,
    ZMod.coe_unitOfCoprime, map_pow, map_natCast]
  have hexp : 1 + m + r - 1 = r + m := by omega
  have hexp1 : 1 + m - 1 = m := by omega
  rw [hexp, hexp1, pow_add p r m, pow_mul]
  have hdvd_p : (p : ℤ) ∣ ((a : ZMod p).val : ℤ) ^ (p ^ r) - ((a : ZMod p).val : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  have hdvd := int_pow_prime_pow_sub_dvd hdvd_p m
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at hdvd
  have heq : (((((a : ZMod p).val : ℤ) ^ (p ^ r)) ^ (p ^ m) : ℤ) : ZMod (p ^ (1 + m))) =
      ((((a : ZMod p).val : ℤ) ^ (p ^ m) : ℤ) : ZMod (p ^ (1 + m))) := by
    rw [show 1 + m = m + 1 by omega]
    exact sub_eq_zero.mp (by simpa using hdvd)
  simpa [Int.cast_pow, Int.cast_natCast] using heq

private lemma isCyclotomicExtension_cyclotomicField (p : ℕ) [Fact p.Prime] :
    IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
  CyclotomicField.isCyclotomicExtension p ℚ

private lemma galReal_restrict_ker_eq {p : ℕ} [Fact p.Prime]
    [IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ)]
    (σ₁ σ₂ : @AlgEquiv ℚ (CyclotomicField p ℚ) (CyclotomicField p ℚ)
      _ _ _ _ Algebra.toSMul Algebra.toSMul)
    (h : AlgEquiv.restrictNormalHom (realCyclotomicField p) σ₁ =
      AlgEquiv.restrictNormalHom (realCyclotomicField p) σ₂) :
    galEquivZMod p (CyclotomicField p ℚ) σ₁ = galEquivZMod p (CyclotomicField p ℚ) σ₂ ∨
      galEquivZMod p (CyclotomicField p ℚ) σ₁ = -galEquivZMod p (CyclotomicField p ℚ) σ₂ := by
  let K := CyclotomicField p ℚ
  let Kp := realCyclotomicField p
  have hker : AlgEquiv.restrictNormalHom Kp (σ₁ * σ₂⁻¹) = 1 := by
    rw [map_mul, map_inv, h, mul_inv_cancel]
  have hfix : σ₁ * σ₂⁻¹ ∈ Kp.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have h1 := AlgEquiv.restrictNormalHom_apply Kp (σ₁ * σ₂⁻¹) ⟨x, hx⟩
    rw [hker] at h1
    exact h1.symm
  rw [IntermediateField.fixingSubgroup_fixedField, Subgroup.mem_zpowers_iff] at hfix
  obtain ⟨n, hn⟩ := hfix
  have hzn : galEquivZMod p K σ₁ * (galEquivZMod p K σ₂)⁻¹ = (-1 : (ZMod p)ˣ) ^ n := by
    have h1 := congrArg (galEquivZMod p K) hn
    rw [map_zpow, map_mul, map_inv, cyclotomicComplexConj_eq, MulEquiv.apply_symm_apply] at h1
    exact h1.symm
  rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · left
    rw [show m + m = 2 * m by ring, zpow_mul, show (-1 : (ZMod p)ˣ) ^ (2 : ℤ) = 1 by simp,
      one_zpow] at hzn
    exact mul_inv_eq_one.mp hzn
  · right
    rw [zpow_add, zpow_mul, show (-1 : (ZMod p)ˣ) ^ (2 : ℤ) = 1 by simp,
      one_zpow, one_mul, zpow_one] at hzn
    exact (mul_inv_eq_iff_eq_mul.mp hzn).trans (Units.ext (by dsimp only [K]; simp))

/-- The square of the mod-`p^N` Teichmüller character on `Gal(K⁺/ℚ)`, representing `ω_p^2`. -/
def galRealTeichmullerSq (p N : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) :
    Gal(realCyclotomicField p/ℚ) →* (ZMod (p ^ N))ˣ :=
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    isCyclotomicExtension_cyclotomicField p
  have : IsAbelianGalois ℚ (CyclotomicField p ℚ) :=
    IsCyclotomicExtension.isAbelianGalois {p} ℚ (CyclotomicField p ℚ)
  let q := AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := CyclotomicField p ℚ) (realCyclotomicField p)
  have hsurj : Function.Surjective q :=
    AlgEquiv.restrictNormalHom_surjective (CyclotomicField p ℚ)
  let sqHom : @AlgEquiv ℚ (CyclotomicField p ℚ) (CyclotomicField p ℚ)
      _ _ _ _ Algebra.toSMul Algebra.toSMul →* (ZMod (p ^ N))ˣ :=
    { toFun := fun σ ↦ (teichmullerModPow p N (galEquivZMod p (CyclotomicField p ℚ) σ)) ^ 2
      map_one' := by simp
      map_mul' := fun σ τ ↦ by simp [mul_pow] }
  have hwd : ∀ σ₁ σ₂, q σ₁ = q σ₂ → sqHom σ₁ = sqHom σ₂ := by
    intro σ₁ σ₂ hq
    rcases galReal_restrict_ker_eq σ₁ σ₂ hq with h | h
    · simp [sqHom, h]
    · simp only [sqHom, MonoidHom.coe_mk, OneHom.coe_mk, h,
        show -galEquivZMod p (CyclotomicField p ℚ) σ₂ =
          (-1) * galEquivZMod p (CyclotomicField p ℚ) σ₂ from Units.ext (by simp),
        map_mul, teichmullerModPow_neg_one hp3, mul_pow, neg_one_sq, one_mul]
  { toFun := fun σ ↦ sqHom (Function.surjInv hsurj σ)
    map_one' := by
      have h1 := hwd (Function.surjInv hsurj 1) 1
        ((Function.surjInv_eq hsurj 1).trans (map_one q).symm)
      rw [h1, map_one]
    map_mul' := fun σ τ ↦ by
      have h1 := hwd (Function.surjInv hsurj (σ * τ))
        (Function.surjInv hsurj σ * Function.surjInv hsurj τ)
        (by rw [Function.surjInv_eq hsurj, map_mul, Function.surjInv_eq hsurj,
          Function.surjInv_eq hsurj])
      rw [h1, map_mul] }

@[simp]
lemma galRealTeichmullerSq_restrictNormal {p N : ℕ} [Fact p.Prime]
    [IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ)] (hp3 : 3 ≤ p)
    (σ : @AlgEquiv ℚ (CyclotomicField p ℚ) (CyclotomicField p ℚ)
      _ _ _ _ Algebra.toSMul Algebra.toSMul) :
    galRealTeichmullerSq p N hp3 (AlgEquiv.restrictNormalHom (realCyclotomicField p) σ) =
      (teichmullerModPow p N (galEquivZMod p (CyclotomicField p ℚ) σ)) ^ 2 := by
  have : IsAbelianGalois ℚ (CyclotomicField p ℚ) :=
    IsCyclotomicExtension.isAbelianGalois {p} ℚ (CyclotomicField p ℚ)
  let q := AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := CyclotomicField p ℚ) (realCyclotomicField p)
  have hsurj : Function.Surjective q :=
    AlgEquiv.restrictNormalHom_surjective (CyclotomicField p ℚ)
  have hq : q (Function.surjInv hsurj (q σ)) = q σ := Function.surjInv_eq hsurj (q σ)
  rcases galReal_restrict_ker_eq _ σ hq with h | h
  · change (teichmullerModPow p N (galEquivZMod p (CyclotomicField p ℚ) _)) ^ 2 = _
    rw [h]
  · change (teichmullerModPow p N (galEquivZMod p (CyclotomicField p ℚ) _)) ^ 2 = _
    rw [h, show -galEquivZMod p (CyclotomicField p ℚ) σ =
      (-1) * galEquivZMod p (CyclotomicField p ℚ) σ from Units.ext (by simp),
      map_mul, teichmullerModPow_neg_one hp3, mul_pow, neg_one_sq, one_mul]

lemma galRealTeichmullerSq_compat {p N₁ N₂ : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (hN₁ : 1 ≤ N₁) (hle : N₁ ≤ N₂) (σ : Gal(realCyclotomicField p/ℚ)) :
    ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ N₁))
      (galRealTeichmullerSq p N₂ hp3 σ : ZMod (p ^ N₂)) =
      (galRealTeichmullerSq p N₁ hp3 σ : ZMod (p ^ N₁)) := by
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  have : IsAbelianGalois ℚ (CyclotomicField p ℚ) :=
    IsCyclotomicExtension.isAbelianGalois {p} ℚ (CyclotomicField p ℚ)
  obtain ⟨σK, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (CyclotomicField p ℚ) σ
  rw [galRealTeichmullerSq_restrictNormal, galRealTeichmullerSq_restrictNormal]
  simp only [Units.val_pow_eq_pow_val, map_pow, teichmullerModPow_compat hN₁ hle]

lemma galRealTeichmullerSq_pow_half_pred {p N : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    (σ : Gal(realCyclotomicField p/ℚ)) :
    (galRealTeichmullerSq p N hp3 σ) ^ ((p - 1) / 2) = 1 := by
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  have : IsAbelianGalois ℚ (CyclotomicField p ℚ) :=
    IsCyclotomicExtension.isAbelianGalois {p} ℚ (CyclotomicField p ℚ)
  obtain ⟨σK, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (CyclotomicField p ℚ) σ
  rw [galRealTeichmullerSq_restrictNormal, ← pow_mul]
  have h2 : 2 * ((p - 1) / 2) = p - 1 := by
    rcases hp.out.odd_of_ne_two (by omega) with ⟨m, rfl⟩; omega
  rw [h2, teichmullerModPow_pow_pred]

/-! ### 3. Teichmüller Eigenspaces and Cardinality Decomposition -/

/-- The `ω_p^{2i}`-eigenspace of the `p`-primary part of an abelian `Gal(K⁺/ℚ)`-module `M`. -/
def realGalEigenspace (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) {M : Type*} [CommGroup M]
    (act : Gal(realCyclotomicField p/ℚ) →* MulAut M) (i : ℕ) : Subgroup M where
  carrier := {x : M | ∃ N : ℕ, 1 ≤ N ∧ x ^ (p ^ N) = 1 ∧
    ∀ σ : Gal(realCyclotomicField p/ℚ),
      act σ x =
        x ^ (((galRealTeichmullerSq p N hp3 σ) ^ i : (ZMod (p ^ N))ˣ) : ZMod (p ^ N)).val}
  one_mem' := ⟨1, le_rfl, one_pow _, fun σ ↦ by simp⟩
  mul_mem' := by
    rintro x y ⟨N₁, hN₁, hxN, hxact⟩ ⟨N₂, hN₂, hyN, hyact⟩
    let N := max N₁ N₂
    have hN : 1 ≤ N := le_trans hN₁ (le_max_left _ _)
    have hxN' : x ^ (p ^ N) = 1 := by
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (le_max_left N₁ N₂)
      rw [show N = N₁ + r from hr, pow_add, pow_mul, hxN, one_pow]
    have hyN' : y ^ (p ^ N) = 1 := by
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (le_max_right N₁ N₂)
      rw [show N = N₂ + r from hr, pow_add, pow_mul, hyN, one_pow]
    refine ⟨N, hN, by rw [mul_pow, hxN', hyN', mul_one], fun σ ↦ ?_⟩
    have hx_eq : x ^ (((galRealTeichmullerSq p N hp3 σ) ^ i : (ZMod (p ^ N))ˣ) :
        ZMod (p ^ N)).val =
        x ^ (((galRealTeichmullerSq p N₁ hp3 σ) ^ i : (ZMod (p ^ N₁))ˣ) : ZMod (p ^ N₁)).val := by
      refine pow_eq_pow_of_modEq ?_ hxN
      rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
      have hcompat := congrArg (· ^ i)
        (galRealTeichmullerSq_compat hp3 hN₁ (le_max_left N₁ N₂) σ)
      rw [← map_pow] at hcompat
      simpa [Units.val_pow_eq_pow_val] using hcompat
    have hy_eq : y ^ (((galRealTeichmullerSq p N hp3 σ) ^ i : (ZMod (p ^ N))ˣ) :
        ZMod (p ^ N)).val =
        y ^ (((galRealTeichmullerSq p N₂ hp3 σ) ^ i : (ZMod (p ^ N₂))ˣ) : ZMod (p ^ N₂)).val := by
      refine pow_eq_pow_of_modEq ?_ hyN
      rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
      have hcompat := congrArg (· ^ i)
        (galRealTeichmullerSq_compat hp3 hN₂ (le_max_right N₁ N₂) σ)
      rw [← map_pow] at hcompat
      simpa [Units.val_pow_eq_pow_val] using hcompat
    rw [map_mul, hxact σ, hyact σ, mul_pow, hx_eq, hy_eq]
  inv_mem' := by
    rintro x ⟨N, hN, hxN, hxact⟩
    exact ⟨N, hN, by rw [inv_pow, hxN, inv_one], fun σ ↦ by rw [map_inv, hxact σ, inv_pow]⟩

@[simp]
lemma mem_realGalEigenspace_iff {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) {M : Type*} [CommGroup M]
    {act : Gal(realCyclotomicField p/ℚ) →* MulAut M} {i : ℕ} {x : M} :
    x ∈ realGalEigenspace p hp3 act i ↔
      ∃ N : ℕ, 1 ≤ N ∧ x ^ (p ^ N) = 1 ∧
        ∀ σ : Gal(realCyclotomicField p/ℚ),
          act σ x =
            x ^ (((galRealTeichmullerSq p N hp3 σ) ^ i : (ZMod (p ^ N))ˣ) : ZMod (p ^ N)).val :=
  Iff.rfl

lemma realGalEigenspace_le_pPrimarySubgroup {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    {M : Type*} [CommGroup M] (act : Gal(realCyclotomicField p/ℚ) →* MulAut M) (i : ℕ) :
    realGalEigenspace p hp3 act i ≤ pPrimarySubgroup p M := by
  rintro x ⟨N, _, hxN, _⟩
  exact ⟨N, hxN⟩

lemma mem_realGalEigenspace_iff_of_pow_eq_one {p N : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (hN : 1 ≤ N) {M : Type*} [CommGroup M]
    {act : Gal(realCyclotomicField p/ℚ) →* MulAut M} {i : ℕ} {x : M} (hxN : x ^ (p ^ N) = 1) :
    x ∈ realGalEigenspace p hp3 act i ↔
      ∀ σ : Gal(realCyclotomicField p/ℚ),
        act σ x =
          x ^ (((galRealTeichmullerSq p N hp3 σ) ^ i : (ZMod (p ^ N))ˣ) : ZMod (p ^ N)).val := by
  constructor
  · rintro ⟨N₁, hN₁, hxN₁, hact⟩ σ
    let N₂ := max N N₁
    have h1 : x ^ (((galRealTeichmullerSq p N₂ hp3 σ) ^ i : (ZMod (p ^ N₂))ˣ) :
        ZMod (p ^ N₂)).val =
        x ^ (((galRealTeichmullerSq p N hp3 σ) ^ i : (ZMod (p ^ N))ˣ) : ZMod (p ^ N)).val := by
      refine pow_eq_pow_of_modEq ?_ hxN
      rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
      have hcompat := congrArg (· ^ i) (galRealTeichmullerSq_compat hp3 hN (le_max_left N N₁) σ)
      rw [← map_pow] at hcompat
      simpa [Units.val_pow_eq_pow_val] using hcompat
    have h2 : x ^ (((galRealTeichmullerSq p N₂ hp3 σ) ^ i : (ZMod (p ^ N₂))ˣ) :
        ZMod (p ^ N₂)).val =
        x ^ (((galRealTeichmullerSq p N₁ hp3 σ) ^ i : (ZMod (p ^ N₁))ˣ) : ZMod (p ^ N₁)).val := by
      refine pow_eq_pow_of_modEq ?_ hxN₁
      rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
      have hcompat := congrArg (· ^ i) (galRealTeichmullerSq_compat hp3 hN₁ (le_max_right N N₁) σ)
      rw [← map_pow] at hcompat
      simpa [Units.val_pow_eq_pow_val] using hcompat
    rw [hact σ, ← h2, h1]
  · intro hact
    exact ⟨N, hN, hxN, hact⟩

private lemma isUnit_zmod_prime_pow_of_cast_ne_zero {p N : ℕ} [hp : Fact p.Prime] (hN : 1 ≤ N)
    {z : ZMod (p ^ N)}
    (hz : ZMod.castHom (dvd_pow_self p (by omega : N ≠ 0)) (ZMod p) z ≠ 0) :
    IsUnit z := by
  have hcop : z.val.Coprime (p ^ N) := by
    refine Nat.Coprime.pow_right N ?_
    refine (hp.out.coprime_iff_not_dvd.mpr fun hdvd ↦ hz ?_).symm
    have hcast : (z.val : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff z.val p).mpr hdvd
    have h1 : ZMod.castHom (dvd_pow_self p (by omega : N ≠ 0)) (ZMod p) (z.val : ZMod (p ^ N)) =
        (z.val : ZMod p) := map_natCast _ _
    rw [ZMod.natCast_zmod_val] at h1
    exact h1.trans hcast
  exact ⟨ZMod.unitOfCoprime z.val hcop, by simp⟩

/-- **Teichmüller eigenspace cardinality decomposition**: for any finite abelian
`Gal(K⁺/ℚ)`-module `M`, the cardinality of `pPrimarySubgroup p M` equals the product of the
cardinalities of its `(p - 1) / 2` eigenspaces `realGalEigenspace p hp3 act i`. -/
theorem card_pPrimarySubgroup_eq_prod_card_realGalEigenspace {p : ℕ} [hp : Fact p.Prime]
    (hp3 : 3 ≤ p) {M : Type*} [CommGroup M] [Finite M]
    (act : Gal(realCyclotomicField p/ℚ) →* MulAut M) :
    Nat.card (pPrimarySubgroup p M) =
      ∏ i ∈ Finset.range ((p - 1) / 2), Nat.card (realGalEigenspace p hp3 act i) := by
  classical
  let K := CyclotomicField p ℚ
  let Kp := realCyclotomicField p
  let G := Gal(Kp/ℚ)
  have : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  have : IsAbelianGalois ℚ K := IsCyclotomicExtension.isAbelianGalois {p} ℚ K
  obtain ⟨N, hN, hpowN⟩ := exists_pow_prime_pow_eq_one_pPrimary (p := p) (M := M)
  have : NeZero (p ^ N) := ⟨pow_ne_zero N hp.out.ne_zero⟩
  let d : ℕ := (p - 1) / 2
  have hcardG : Fintype.card G = d := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, finrank_realCyclotomicField hp3]
  have hd_pos : 0 < d := by
    rcases hp.out.odd_of_ne_two (by omega) with ⟨m, rfl⟩; omega
  have hd_lt : d < p := by omega
  have hd_cop : d.Coprime (p ^ N) :=
    Nat.Coprime.pow_right N
      (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd_pos hd_lt)).symm
  let dUnit : (ZMod (p ^ N))ˣ := ZMod.unitOfCoprime d hd_cop
  let dInv : ZMod (p ^ N) := (dUnit⁻¹ : (ZMod (p ^ N))ˣ)
  have hd_mul_inv : (d : ZMod (p ^ N)) * dInv = 1 := by
    change (dUnit : ZMod (p ^ N)) * (dUnit⁻¹ : (ZMod (p ^ N))ˣ) = 1
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  -- Helper: `x ^ c.val` respects `ZMod (p ^ N)` arithmetic whenever `x ^ (p ^ N) = 1`.
  have hpow_zmod (x : M) (hx : x ^ (p ^ N) = 1) (c₁ c₂ : ZMod (p ^ N)) :
      x ^ (c₁ + c₂).val = x ^ c₁.val * x ^ c₂.val := by
    rw [← pow_add]
    refine pow_eq_pow_of_modEq ?_ hx
    rw [← ZMod.natCast_eq_natCast_iff]
    simp
  have hpow_zmod_mul (x : M) (hx : x ^ (p ^ N) = 1) (c₁ c₂ : ZMod (p ^ N)) :
      (x ^ c₁.val) ^ c₂.val = x ^ (c₁ * c₂).val := by
    rw [← pow_mul]
    refine pow_eq_pow_of_modEq ?_ hx
    rw [← ZMod.natCast_eq_natCast_iff]
    simp
  have hpow_zmod_sum {ι : Type} (s : Finset ι) (x : M) (hx : x ^ (p ^ N) = 1)
      (c : ι → ZMod (p ^ N)) :
      ∏ k ∈ s, x ^ (c k).val = x ^ (∑ k ∈ s, c k).val := by
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, hpow_zmod x hx]
  -- Idempotent projector onto `realGalEigenspace p hp3 act i`.
  let ω : G →* (ZMod (p ^ N))ˣ := galRealTeichmullerSq p N hp3
  let projVal (i : ℕ) (x : pPrimarySubgroup p M) : M :=
    ∏ σ : G, (act σ x.val) ^ (dInv * ((ω σ ^ i)⁻¹ : (ZMod (p ^ N))ˣ)).val
  have hproj_powN (i : ℕ) (x : pPrimarySubgroup p M) : projVal i x ^ (p ^ N) = 1 := by
    dsimp only [projVal]
    rw [← Finset.prod_pow]
    refine Finset.prod_eq_one fun σ _ ↦ ?_
    rw [← pow_mul, mul_comm, pow_mul, ← map_pow, show x.val ^ (p ^ N) = 1 from congrArg Subtype.val
      (hpowN x), map_one, one_pow]
  have hproj_mem (i : ℕ) (x : pPrimarySubgroup p M) :
      projVal i x ∈ realGalEigenspace p hp3 act i := by
    rw [mem_realGalEigenspace_iff_of_pow_eq_one hp3 hN (hproj_powN i x)]
    intro τ
    dsimp only [projVal]
    rw [map_prod, ← Finset.prod_pow]
    refine Fintype.prod_equiv (Equiv.mulLeft τ) _ _ fun σ ↦ ?_
    simp only [Equiv.coe_mulLeft, map_pow, ← MulAut.mul_apply, ← map_mul]
    have hact_powN : (act (τ * σ) x.val) ^ (p ^ N) = 1 := by
      rw [← map_pow, show x.val ^ (p ^ N) = 1 from congrArg Subtype.val (hpowN x), map_one]
    rw [hpow_zmod_mul _ hact_powN]
    congr 2
    rw [map_mul, mul_pow, mul_inv, Units.val_mul]
    have hcancel :
        ((ω τ ^ i : (ZMod (p ^ N))ˣ) : ZMod (p ^ N)) *
          (((ω τ ^ i)⁻¹ : (ZMod (p ^ N))ˣ) : ZMod (p ^ N)) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    dsimp only [ω] at hcancel ⊢
    linear_combination -dInv * (((galRealTeichmullerSq p N hp3 σ) ^ i)⁻¹ : (ZMod (p ^ N))ˣ) *
      hcancel
  -- Character orthogonality in `ZMod (p ^ N)` for `0 ≤ i, j < d`.
  have hortho_char (i j : ℕ) (hi : i < d) (hj : j < d) (hij : i ≠ j) :
      ∑ σ : G, (((ω σ ^ j) * (ω σ ^ i)⁻¹ : (ZMod (p ^ N))ˣ) : ZMod (p ^ N)) = 0 := by
    -- Pick a generator `g` of `(ZMod p)ˣ` and let `τ` be the restriction of `σ_g` to `K⁺`.
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    let τ : G := AlgEquiv.restrictNormalHom Kp ((galEquivZMod p K).symm g)
    let χ : G →* (ZMod (p ^ N))ˣ :=
      { toFun := fun σ ↦ (ω σ ^ j) * (ω σ ^ i)⁻¹
        map_one' := by simp
        map_mul' := fun σ₁ σ₂ ↦ by
          rw [map_mul, mul_pow, mul_pow, mul_inv]
          exact mul_mul_mul_comm _ _ _ _ }
    have hshift : (χ τ : ZMod (p ^ N)) * ∑ σ : G, (χ σ : ZMod (p ^ N)) =
        ∑ σ : G, (χ σ : ZMod (p ^ N)) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ ↦ ?_
      simp [map_mul]
    have hunit : IsUnit ((χ τ : ZMod (p ^ N)) - 1) := by
      refine isUnit_zmod_prime_pow_of_cast_ne_zero hN ?_
      rw [map_sub, map_one, sub_ne_zero]
      have hωτ : ZMod.castHom (dvd_pow_self p (by omega : N ≠ 0)) (ZMod p)
          (ω τ : ZMod (p ^ N)) = ((g ^ 2 : (ZMod p)ˣ) : ZMod p) := by
        dsimp only [ω, τ]
        rw [galRealTeichmullerSq_restrictNormal, MulEquiv.apply_symm_apply]
        simp only [Units.val_pow_eq_pow_val, map_pow, teichmullerModPow_mod_p hN]
      have hcast_χ : ZMod.castHom (dvd_pow_self p (by omega : N ≠ 0)) (ZMod p)
          (χ τ : ZMod (p ^ N)) = (((g ^ 2) ^ j * ((g ^ 2) ^ i)⁻¹ : (ZMod p)ˣ) : ZMod p) := by
        have hinv : ZMod.castHom (dvd_pow_self p (by omega : N ≠ 0)) (ZMod p)
            (((ω τ ^ i)⁻¹ : (ZMod (p ^ N))ˣ) : ZMod (p ^ N)) =
            ((((g ^ 2) ^ i)⁻¹ : (ZMod p)ˣ) : ZMod p) := by
          apply mul_left_cancel₀ (a := (((g ^ 2) ^ i : (ZMod p)ˣ) : ZMod p))
            ((g ^ 2) ^ i).ne_zero
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
          have hmul : ZMod.castHom (dvd_pow_self p (by omega : N ≠ 0)) (ZMod p)
              (((ω τ ^ i : (ZMod (p ^ N))ˣ) : ZMod (p ^ N)) *
                (((ω τ ^ i)⁻¹ : (ZMod (p ^ N))ˣ) : ZMod (p ^ N))) = 1 := by
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
          rw [map_mul] at hmul
          simp only [Units.val_pow_eq_pow_val, map_pow, hωτ] at hmul ⊢
          exact hmul
        change ZMod.castHom (dvd_pow_self p (by omega : N ≠ 0)) (ZMod p)
          (((ω τ ^ j) * (ω τ ^ i)⁻¹ : (ZMod (p ^ N))ˣ) : ZMod (p ^ N)) = _
        rw [Units.val_mul, map_mul, hinv]
        simp [Units.val_pow_eq_pow_val, map_pow, hωτ]
      rw [hcast_χ]
      intro h1
      have h1u : (g ^ 2) ^ j * ((g ^ 2) ^ i)⁻¹ = 1 := Units.ext h1
      have heq_pow : g ^ (2 * j) = g ^ (2 * i) := by
        simpa [← pow_mul] using mul_inv_eq_one.mp h1u
      have hord_g : orderOf g = p - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
          ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
      have h2j_lt : 2 * j < p - 1 := by omega
      have h2i_lt : 2 * i < p - 1 := by omega
      rcases le_total (2 * i) (2 * j) with hle | hle
      · have hmod : p - 1 ∣ 2 * j - 2 * i := hord_g ▸ orderOf_dvd_of_pow_eq_one (by
          apply mul_right_cancel (b := g ^ (2 * i))
          rw [← pow_add, Nat.sub_add_cancel hle, one_mul, heq_pow])
        have hdvd_le := Nat.le_of_dvd (by omega : 0 < 2 * j - 2 * i) hmod
        omega
      · have hmod : p - 1 ∣ 2 * i - 2 * j := hord_g ▸ orderOf_dvd_of_pow_eq_one (by
          apply mul_right_cancel (b := g ^ (2 * j))
          rw [← pow_add, Nat.sub_add_cancel hle, one_mul, heq_pow.symm])
        have hdvd_le := Nat.le_of_dvd (by omega : 0 < 2 * i - 2 * j) hmod
        omega
    have hzero : ((χ τ : ZMod (p ^ N)) - 1) * ∑ σ : G, (χ σ : ZMod (p ^ N)) = 0 := by
      linear_combination hshift
    obtain ⟨u, hu⟩ := hunit
    rw [← hu] at hzero
    have hmul0 := congrArg (fun z : ZMod (p ^ N) ↦ (u⁻¹ : (ZMod (p ^ N))ˣ) * z) hzero
    rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, mul_zero] at hmul0
    exact hmul0
  -- Evaluate `projVal i` on elements of `realGalEigenspace p hp3 act j`.
  have hproj_on_eig (i j : ℕ) (hi : i < d) (hj : j < d)
      (x : realGalEigenspace p hp3 act j) :
      projVal i ⟨x.val, realGalEigenspace_le_pPrimarySubgroup hp3 act j x.property⟩ =
        if i = j then x.val else 1 := by
    have hxN : x.val ^ (p ^ N) = 1 :=
      congrArg Subtype.val
          (hpowN ⟨x.val, realGalEigenspace_le_pPrimarySubgroup hp3 act j x.property⟩)
    have hxact := (mem_realGalEigenspace_iff_of_pow_eq_one hp3 hN hxN).mp x.property
    dsimp only [projVal]
    have hterm (σ : G) :
        (act σ x.val) ^ (dInv * ((ω σ ^ i)⁻¹ : (ZMod (p ^ N))ˣ)).val =
          x.val ^ (dInv * (((ω σ ^ j) * (ω σ ^ i)⁻¹ : (ZMod (p ^ N))ˣ) : ZMod (p ^ N))).val := by
      rw [hxact σ, hpow_zmod_mul x.val hxN]
      congr 2; rw [Units.val_mul]; ring
    simp_rw [hterm]
    rw [hpow_zmod_sum Finset.univ x.val hxN, ← Finset.mul_sum]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, mul_inv_cancel, Units.val_one, Finset.sum_const, Finset.card_univ,
        hcardG, nsmul_eq_mul, mul_one, mul_comm dInv, hd_mul_inv]
      have h1val : (1 : ZMod (p ^ N)).val = 1 := by
        have : Fact (1 < p ^ N) := ⟨one_lt_pow₀ hp.out.one_lt (by omega)⟩
        exact ZMod.val_one (p ^ N)
      rw [h1val, pow_one]
    · simp only [hij, ↓reduceIte, hortho_char i j hi hj hij, mul_zero, ZMod.val_zero, pow_zero]
  -- Evaluate `∏ i ∈ Finset.range d, projVal i x = x`.
  have hprod_proj (x : pPrimarySubgroup p M) :
      ∏ i ∈ Finset.range d, projVal i x = x.val := by
    dsimp only [projVal]
    rw [Finset.prod_comm]
    have hsigma (σ : G) :
        ∏ i ∈ Finset.range d, (act σ x.val) ^ (dInv * ((ω σ ^ i)⁻¹ : (ZMod (p ^ N))ˣ)).val =
          if σ = 1 then x.val else 1 := by
      have hactN : (act σ x.val) ^ (p ^ N) = 1 := by
        rw [← map_pow, show x.val ^ (p ^ N) = 1 from congrArg Subtype.val (hpowN x), map_one]
      rw [hpow_zmod_sum (Finset.range d) (act σ x.val) hactN, ← Finset.mul_sum]
      by_cases hσ : σ = 1
      · subst hσ
        simp only [↓reduceIte, map_one, one_pow, inv_one, Units.val_one, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, mul_one, mul_comm dInv, hd_mul_inv]
        have h1val : (1 : ZMod (p ^ N)).val = 1 := by
          have : Fact (1 < p ^ N) := ⟨one_lt_pow₀ hp.out.one_lt (by omega)⟩
          exact ZMod.val_one (p ^ N)
        rw [h1val, pow_one]; rfl
      · simp only [hσ, ↓reduceIte]
        have hgeom : ∑ i ∈ Finset.range d, (((ω σ ^ i)⁻¹ : (ZMod (p ^ N))ˣ) : ZMod (p ^ N)) =
            0 := by
          let z : ZMod (p ^ N) := ((ω σ)⁻¹ : (ZMod (p ^ N))ˣ)
          have hpow_z : ∀ i : ℕ, (((ω σ ^ i)⁻¹ : (ZMod (p ^ N))ˣ) : ZMod (p ^ N)) = z ^ i := by
            intro i
            simp only [z, ← Units.val_pow_eq_pow_val, inv_pow]
          simp_rw [hpow_z]
          have hz_d : z ^ d = 1 := by
            dsimp only [z]
            rw [← Units.val_pow_eq_pow_val, inv_pow, galRealTeichmullerSq_pow_half_pred hp3 σ,
              inv_one, Units.val_one]
          have hmul : (z - 1) * ∑ i ∈ Finset.range d, z ^ i = 0 := by
            rw [mul_comm, geom_sum_mul, hz_d, sub_self]
          have hunit : IsUnit (z - 1) := by
            refine isUnit_zmod_prime_pow_of_cast_ne_zero hN ?_
            rw [map_sub, map_one, sub_ne_zero]
            obtain ⟨σK, rfl⟩ := AlgEquiv.restrictNormalHom_surjective K σ
            let a : (ZMod p)ˣ := galEquivZMod p K σK
            have hcast_z : ZMod.castHom (dvd_pow_self p (by omega : N ≠ 0)) (ZMod p) z =
                (((a ^ 2)⁻¹ : (ZMod p)ˣ) : ZMod p) := by
              have hωa : ZMod.castHom (dvd_pow_self p (by omega : N ≠ 0)) (ZMod p)
                  (ω (AlgEquiv.restrictNormalHom Kp σK) : ZMod (p ^ N)) =
                  ((a ^ 2 : (ZMod p)ˣ) : ZMod p) := by
                dsimp only [ω, a, K]
                rw [galRealTeichmullerSq_restrictNormal]
                simp only [Units.val_pow_eq_pow_val, map_pow, teichmullerModPow_mod_p hN]
              apply mul_left_cancel₀ (a := ((a ^ 2 : (ZMod p)ˣ) : ZMod p)) (a ^ 2).ne_zero
              rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
              have h1 : ZMod.castHom (dvd_pow_self p (by omega : N ≠ 0)) (ZMod p)
                  ((ω (AlgEquiv.restrictNormalHom Kp σK) : ZMod (p ^ N)) * z) = 1 := by
                dsimp only [z]
                rw [← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
              rw [map_mul, hωa] at h1
              exact h1
            rw [hcast_z]
            intro h1
            have ha2 : a ^ 2 = 1 := inv_eq_one.mp (Units.ext h1)
            have ha_pm : (a : ZMod p) = 1 ∨ (a : ZMod p) = -1 := by
              have h0 : ((a : ZMod p) - 1) * ((a : ZMod p) + 1) = 0 := by
                have h2 : (a : ZMod p) ^ 2 = 1 := by
                  simpa [Units.val_pow_eq_pow_val] using congrArg Units.val ha2
                linear_combination h2
              rcases mul_eq_zero.mp h0 with h | h
              · left; exact sub_eq_zero.mp h
              · right; exact eq_neg_of_add_eq_zero_left h
            rcases ha_pm with h | h
            · have hσK : σK = 1 := (galEquivZMod p K).injective (by
                rw [map_one]; exact Units.ext h)
              exact hσ (by rw [hσK, map_one])
            · have hσK : σK = cyclotomicComplexConj p := (galEquivZMod p K).injective (by
                rw [cyclotomicComplexConj_eq, MulEquiv.apply_symm_apply]
                exact Units.ext h)
              exact hσ (by
                rw [hσK]
                ext ⟨y, hy⟩
                rw [AlgEquiv.restrictNormalHom_apply]
                exact hy ⟨cyclotomicComplexConj p, Subgroup.mem_zpowers _⟩)
          obtain ⟨u, hu⟩ := hunit
          rw [← hu] at hmul
          have := congrArg (fun w : ZMod (p ^ N) ↦ (u⁻¹ : (ZMod (p ^ N))ˣ) * w) hmul
          simpa [← mul_assoc] using this
        rw [hgeom, mul_zero, ZMod.val_zero, pow_zero]
    simp_rw [hsigma]
    simp
  -- Assemble the bijection `(i : Fin d) → realGalEigenspace p hp3 act i.1 ≃ pPrimarySubgroup p M`.
  let toFun : ((i : Fin d) → realGalEigenspace p hp3 act i.val) → pPrimarySubgroup p M :=
    fun v ↦ ⟨∏ i : Fin d, (v i).val,
      Subgroup.prod_mem _ fun i _ ↦ realGalEigenspace_le_pPrimarySubgroup hp3 act i.val
          (v i).property⟩
  let invFun : pPrimarySubgroup p M → ((i : Fin d) → realGalEigenspace p hp3 act i.val) :=
    fun x i ↦ ⟨projVal i.val x, hproj_mem i.val x⟩
  have hleft : Function.LeftInverse invFun toFun := by
    intro v
    ext i
    change projVal i.val (toFun v) = (v i).val
    have hproj_mul : ∀ s : Finset (Fin d),
        projVal i.val ⟨∏ j ∈ s, (v j).val,
          Subgroup.prod_mem _ fun j _ ↦ realGalEigenspace_le_pPrimarySubgroup hp3 act j.val
              (v j).property⟩ =
          ∏ j ∈ s, projVal i.val ⟨(v j).val,
            realGalEigenspace_le_pPrimarySubgroup hp3 act j.val (v j).property⟩ := by
      intro s
      dsimp only [projVal]
      simp_rw [map_prod, ← Finset.prod_pow]
      rw [Finset.prod_comm]
    rw [hproj_mul Finset.univ]
    simp_rw [fun j : Fin d ↦ hproj_on_eig i.val j.val i.isLt j.isLt (v j)]
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hji
      have hne : i.val ≠ j.val := fun h ↦ hji (Fin.ext h.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hright : Function.RightInverse invFun toFun := by
    intro x
    apply Subtype.ext
    change ∏ i : Fin d, projVal i.val x = x.val
    rw [Fin.prod_univ_eq_prod_range (fun i ↦ projVal i x) d]
    exact hprod_proj x
  have heq_card : Nat.card (pPrimarySubgroup p M) =
      Nat.card ((i : Fin d) → realGalEigenspace p hp3 act i.val) :=
    (Nat.card_congr ⟨toFun, invFun, hleft, hright⟩).symm
  rw [heq_card, Nat.card_pi, Fin.prod_univ_eq_prod_range
    (fun i ↦ Nat.card (realGalEigenspace p hp3 act i)) d]

/-- If the Galois norm `∏ σ : Gal(K⁺/ℚ), act σ x` is trivial on `M`, then the trivial-character
eigenspace `realGalEigenspace p hp3 act 0` is a subsingleton. -/
theorem subsingleton_realGalEigenspace_zero_of_prod_eq_one {p : ℕ} [hp : Fact p.Prime]
    (hp3 : 3 ≤ p) {M : Type*} [CommGroup M]
    (act : Gal(realCyclotomicField p/ℚ) →* MulAut M)
    (hnorm : ∀ x : M, ∏ σ : Gal(realCyclotomicField p/ℚ), act σ x = 1) :
    Subsingleton (realGalEigenspace p hp3 act 0) := by
  let Kp := realCyclotomicField p
  let G := Gal(Kp/ℚ)
  constructor
  intro ⟨x, hx⟩ ⟨y, hy⟩
  suffices h1 : ∀ z : M, z ∈ realGalEigenspace p hp3 act 0 → z = 1 from
    Subtype.ext ((h1 x hx).trans (h1 y hy).symm)
  intro z ⟨N, hN, hzN, hzact⟩
  have hfix : ∀ σ : G, act σ z = z := fun σ ↦ by
    have h1val : (1 : ZMod (p ^ N)).val = 1 := by
      have : Fact (1 < p ^ N) := ⟨one_lt_pow₀ hp.out.one_lt (by omega)⟩
      exact ZMod.val_one (p ^ N)
    simpa [h1val] using hzact σ
  have hzd : z ^ ((p - 1) / 2) = 1 := by
    have hcard : Fintype.card G = (p - 1) / 2 := by
      rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, finrank_realCyclotomicField hp3]
    rw [← hcard, ← Finset.card_univ, ← Finset.prod_const]
    simpa [hfix] using hnorm z
  have hd_pos : 0 < (p - 1) / 2 := by
    rcases hp.out.odd_of_ne_two (by omega) with ⟨m, rfl⟩; omega
  have hcop : Nat.Coprime ((p - 1) / 2) (p ^ N) :=
    Nat.Coprime.pow_right N
      (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd_pos (by omega))).symm
  have hord : orderOf z ∣ Nat.gcd ((p - 1) / 2) (p ^ N) :=
    Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hzd) (orderOf_dvd_of_pow_eq_one hzN)
  rw [hcop.gcd_eq_one, Nat.dvd_one, orderOf_eq_one_iff] at hord
  exact hord

/-! ### 4. Galois Actions on `ClassGroup (𝓞 K⁺)` and `(𝓞 K⁺)ˣ ⧸ C⁺` and Product Identity -/

/-- The natural action of `Gal(K⁺/ℚ)` on `ClassGroup (𝓞 K⁺)`. -/
def realClassGroupAction (p : ℕ) [Fact p.Prime] :
    Gal(realCyclotomicField p/ℚ) →* MulAut (ClassGroup (𝓞 (realCyclotomicField p))) where
  toFun σ := RingEquiv.classGroupEquiv σ.toRingEquiv
  map_one' := RingEquiv.classGroupEquiv_refl
  map_mul' σ τ := by
    have hcomp : (σ * τ).toRingEquiv = τ.toRingEquiv.trans σ.toRingEquiv := rfl
    rw [hcomp, RingEquiv.classGroupEquiv_trans]
    rfl

@[simp]
lemma realClassGroupAction_apply {p : ℕ} [Fact p.Prime] (σ : Gal(realCyclotomicField p/ℚ))
    (c : ClassGroup (𝓞 (realCyclotomicField p))) :
    realClassGroupAction p σ c = RingEquiv.classGroupEquiv σ.toRingEquiv c := by
  rfl

lemma prod_realClassGroupAction_eq_one {p : ℕ} [Fact p.Prime]
    (c : ClassGroup (𝓞 (realCyclotomicField p))) :
    ∏ σ : Gal(realCyclotomicField p/ℚ), realClassGroupAction p σ c = 1 := by
  classical
  let Kp := realCyclotomicField p
  let G := Gal(Kp/ℚ)
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
  -- Compute the product ideal `J = ∏ σ : G, σ • I.1`.
  have hmap_eq (σ : G) :
      (NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv : 𝓞 Kp →+* 𝓞 Kp) =
        MulSemiringAction.toRingHom G (𝓞 Kp) σ := by
    ext x; rfl
  have hmk0_eq (σ : G) :
      realClassGroupAction p σ (ClassGroup.mk0 I) =
        ClassGroup.mk0 ⟨σ • I.val,
          mem_nonZeroDivisors_iff_ne_zero.mpr <| by
            rw [Ideal.zero_eq_bot, Ideal.pointwise_smul_def, ← hmap_eq]
            exact (Ideal.map_eq_bot_iff_of_injective
              (NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv).injective).not.mpr
              (mem_nonZeroDivisors_iff_ne_zero.mp I.property)⟩ := by
    rw [realClassGroupAction_apply, RingEquiv.classGroupEquiv_mk0]
    refine congrArg ClassGroup.mk0 (Subtype.ext ?_)
    change Ideal.map (NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv : 𝓞 Kp →+* 𝓞 Kp) I.val =
      σ • I.val
    rw [Ideal.pointwise_smul_def, ← hmap_eq]
  simp_rw [hmk0_eq]
  rw [← map_prod ClassGroup.mk0]
  let J : Ideal (𝓞 Kp) := ∏ σ : G, σ • I.val
  have hJ_eq : (Ideal.relNorm ℤ I.val).map (algebraMap ℤ (𝓞 Kp)) = J := by
    refine Ideal.eq_of_le_of_relNorm_eq (A := ℤ) ?_ ?_
    · rw [Ideal.map_relNorm, Ideal.span_le]
      rintro _ ⟨x, hxI, rfl⟩
      have hprod_x : algebraMap ℤ (𝓞 Kp) (Algebra.intNorm ℤ (𝓞 Kp) x) =
          ∏ σ : G, σ • x := by
        apply NumberField.RingOfIntegers.coe_injective
        rw [← IsScalarTower.algebraMap_apply ℤ (𝓞 Kp) Kp,
          IsScalarTower.algebraMap_apply ℤ ℚ Kp, Algebra.algebraMap_intNorm (L := Kp),
          Algebra.norm_eq_prod_automorphisms, map_prod]
        refine Finset.prod_congr rfl fun σ _ ↦ ?_
        exact (integralClosure.coe_smul σ x).symm
      rw [Function.comp_apply, hprod_x]
      have hmem : ∀ s : Finset G, (∏ σ ∈ s, σ • x) ∈ ∏ σ ∈ s, σ • I.val := fun s ↦ by
        induction s using Finset.induction with
        | empty => simp
        | insert σ s hσ ih =>
          rw [Finset.prod_insert hσ, Finset.prod_insert hσ]
          have hσx : σ • x ∈ σ • I.val := by
            rw [Ideal.pointwise_smul_def]
            exact Ideal.mem_map_of_mem _ hxI
          exact Ideal.mul_mem_mul hσx ih
      exact hmem Finset.univ
    · rw [Ideal.relNorm_algebraMap, map_prod]
      have hsmul : ∀ σ : G, Ideal.relNorm ℤ (σ • I.val) = Ideal.relNorm ℤ I.val := fun σ ↦
        Ideal.relNorm_smul ℤ σ I.val
      simp_rw [hsmul]
      rw [Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
        IsGalois.card_aut_eq_finrank, NumberField.RingOfIntegers.rank]
  -- Since `ℤ` is a PID, `Ideal.relNorm ℤ I.1` is principal, so `J` is principal.
  obtain ⟨d, hd⟩ := IsPrincipalIdealRing.principal (Ideal.relNorm ℤ I.val)
  have hJ_span : J = Ideal.span {algebraMap ℤ (𝓞 Kp) d} := by
    rw [← hJ_eq, hd, Ideal.map_span, Set.image_singleton]
  have hprod_val :
      (∏ σ : G, (⟨σ • I.val,
        mem_nonZeroDivisors_iff_ne_zero.mpr <| by
          rw [Ideal.zero_eq_bot, Ideal.pointwise_smul_def, ← hmap_eq]
          exact (Ideal.map_eq_bot_iff_of_injective
            (NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv).injective).not.mpr
            (mem_nonZeroDivisors_iff_ne_zero.mp I.property)⟩ : (Ideal (𝓞 Kp))⁰)).val =
      Ideal.span {algebraMap ℤ (𝓞 Kp) d} := by
    rw [Submonoid.coe_finsetProd]
    exact hJ_span
  exact (ClassGroup.mk0_eq_one_iff _).mpr ⟨⟨algebraMap ℤ (𝓞 Kp) d, hprod_val⟩⟩

/-- Finiteness of `(𝓞 K⁺)ˣ ⧸ C⁺`, deduced from Kummer–Sinnott. -/
lemma finite_realUnitQuot (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) :
    Finite ((𝓞 (realCyclotomicField p))ˣ ⧸ cyclotomicUnitSubgroup p hp3) := by
  have hcard : Nat.card ((𝓞 (realCyclotomicField p))ˣ ⧸ cyclotomicUnitSubgroup p hp3) =
      NumberField.classNumber (realCyclotomicField p) := by
    rw [← Subgroup.index_eq_card, classNumber_realCyclotomicField_eq_index_cyclotomicUnits hp3]
  have hpos : 0 < NumberField.classNumber (realCyclotomicField p) := Fintype.card_pos
  exact Nat.finite_of_card_ne_zero (hcard ▸ hpos.ne')

/-- The induced action of `Gal(K⁺/ℚ)` on `(𝓞 K⁺)ˣ ⧸ cyclotomicUnitSubgroup p hp3`. -/
def realUnitQuotAction (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) :
    Gal(realCyclotomicField p/ℚ) →*
      MulAut ((𝓞 (realCyclotomicField p))ˣ ⧸ cyclotomicUnitSubgroup p hp3) :=
  let C := cyclotomicUnitSubgroup p hp3
  let actUnit (σ : Gal(realCyclotomicField p/ℚ)) :
      (𝓞 (realCyclotomicField p))ˣ →* (𝓞 (realCyclotomicField p))ˣ :=
    Units.map (MulSemiringAction.toRingEquiv Gal(realCyclotomicField p/ℚ)
      (𝓞 (realCyclotomicField p)) σ).toRingHom
  have hle (σ : Gal(realCyclotomicField p/ℚ)) : C ≤ C.comap (actUnit σ) :=
    fun _ hu ↦ cyclotomicUnitSubgroup_gal_invariant hp3 σ hu
  let htoFun (σ : Gal(realCyclotomicField p/ℚ)) :
      MulAut ((𝓞 (realCyclotomicField p))ˣ ⧸ C) :=
    { toFun := QuotientGroup.map C C (actUnit σ) (hle σ)
      invFun := QuotientGroup.map C C (actUnit σ⁻¹) (hle σ⁻¹)
      left_inv := fun q ↦ QuotientGroup.induction_on q fun u ↦ by
        change QuotientGroup.mk (actUnit σ⁻¹ (actUnit σ u)) = QuotientGroup.mk u
        congr 1; apply Units.ext; exact inv_smul_smul σ (u : 𝓞 (realCyclotomicField p))
      right_inv := fun q ↦ QuotientGroup.induction_on q fun u ↦ by
        change QuotientGroup.mk (actUnit σ (actUnit σ⁻¹ u)) = QuotientGroup.mk u
        congr 1; apply Units.ext; exact smul_inv_smul σ (u : 𝓞 (realCyclotomicField p))
      map_mul' := (QuotientGroup.map C C (actUnit σ) (hle σ)).map_mul }
  { toFun := htoFun
    map_one' := by
      ext q
      refine QuotientGroup.induction_on q fun u ↦ ?_
      change QuotientGroup.mk (actUnit 1 u) = QuotientGroup.mk u
      congr 1
    map_mul' := fun σ τ ↦ by
      ext q
      refine QuotientGroup.induction_on q fun u ↦ ?_
      change QuotientGroup.mk (actUnit (σ * τ) u) = QuotientGroup.mk (actUnit σ (actUnit τ u))
      congr 1 }

@[simp]
lemma realUnitQuotAction_mk {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (σ : Gal(realCyclotomicField p/ℚ)) (u : (𝓞 (realCyclotomicField p))ˣ) :
    realUnitQuotAction p hp3 σ (QuotientGroup.mk u) =
      QuotientGroup.mk
        (Units.map (MulSemiringAction.toRingEquiv Gal(realCyclotomicField p/ℚ)
          (𝓞 (realCyclotomicField p)) σ).toRingHom u) := by
  rfl

lemma prod_realUnitQuotAction_eq_one {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (x : (𝓞 (realCyclotomicField p))ˣ ⧸ cyclotomicUnitSubgroup p hp3) :
    ∏ σ : Gal(realCyclotomicField p/ℚ), realUnitQuotAction p hp3 σ x = 1 := by
  let Kp := realCyclotomicField p
  let G := Gal(Kp/ℚ)
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
  simp_rw [realUnitQuotAction_mk]
  let prodU : (𝓞 Kp)ˣ :=
    ∏ σ : G, Units.map (MulSemiringAction.toRingEquiv G (𝓞 Kp) σ).toRingHom.toMonoidHom u
  change ∏ σ : G, QuotientGroup.mk' (cyclotomicUnitSubgroup p hp3)
    (Units.map (MulSemiringAction.toRingEquiv G (𝓞 Kp) σ).toRingHom.toMonoidHom u) = 1
  rw [← map_prod (QuotientGroup.mk' (cyclotomicUnitSubgroup p hp3))]
  change QuotientGroup.mk prodU = (1 : (𝓞 Kp)ˣ ⧸ cyclotomicUnitSubgroup p hp3)
  rw [QuotientGroup.eq_one_iff]
  -- The Galois norm of `u ∈ (𝓞 K⁺)ˣ` is `±1`, hence lies in `C⁺`.
  let N_int : ℤ := Algebra.intNorm ℤ (𝓞 Kp) (u : 𝓞 Kp)
  have hprod_coe : (prodU : 𝓞 Kp) = algebraMap ℤ (𝓞 Kp) N_int := by
    apply NumberField.RingOfIntegers.coe_injective
    change algebraMap (𝓞 Kp) Kp (Units.coeHom (𝓞 Kp) prodU) =
      algebraMap (𝓞 Kp) Kp (algebraMap ℤ (𝓞 Kp) N_int)
    dsimp only [prodU]
    rw [map_prod (Units.coeHom (𝓞 Kp)), map_prod,
      ← IsScalarTower.algebraMap_apply ℤ (𝓞 Kp) Kp,
      IsScalarTower.algebraMap_apply ℤ ℚ Kp, Algebra.algebraMap_intNorm (L := Kp),
      Algebra.norm_eq_prod_automorphisms]
    refine Finset.prod_congr rfl fun σ _ ↦ ?_
    exact integralClosure.coe_smul σ (u : 𝓞 Kp)
  have hunit_N : IsUnit N_int := by
    let M_int : ℤ := Algebra.intNorm ℤ (𝓞 Kp) ((u⁻¹ : (𝓞 Kp)ˣ) : 𝓞 Kp)
    have hmul : N_int * M_int = 1 := by
      dsimp only [N_int, M_int]
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    exact isUnit_iff_exists_inv.mpr ⟨M_int, hmul⟩
  rcases Int.isUnit_iff.mp hunit_N with h1 | hneg1
  · have hprod1 : prodU = 1 := by
      apply Units.ext
      rw [hprod_coe, h1, map_one, Units.val_one]
    rw [hprod1]
    exact one_mem _
  · have hprodneg : prodU = -1 := by
      apply Units.ext
      rw [hprod_coe, hneg1, map_neg, map_one, Units.val_neg, Units.val_one]
    rw [hprodneg]
    exact neg_one_mem_cyclotomicUnitSubgroup hp3

/-- **Eigenspace Product Identity**: for every odd prime `p`, the product over all nontrivial even
Teichmüller characters `ω^{2i}` (`1 ≤ i < (p - 1) / 2`) of the cardinalities of the eigenspaces
of `A⁺ = Cl(𝓞 K⁺)[p^∞]` equals the corresponding product for `(E⁺ / C⁺)[p^∞]`. -/
theorem prod_card_realClassGroupEigenspace_eq_prod_card_realUnitQuotEigenspace
    {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) :
    ∏ i ∈ Finset.Ico 1 ((p - 1) / 2),
        Nat.card (realGalEigenspace p hp3 (realClassGroupAction p) i) =
      ∏ i ∈ Finset.Ico 1 ((p - 1) / 2),
        Nat.card (realGalEigenspace p hp3 (realUnitQuotAction p hp3) i) := by
  let Kp := realCyclotomicField p
  have _ : Finite ((𝓞 Kp)ˣ ⧸ cyclotomicUnitSubgroup p hp3) := finite_realUnitQuot p hp3
  have hcard_eq :
      Nat.card (ClassGroup (𝓞 Kp)) =
        Nat.card ((𝓞 Kp)ˣ ⧸ cyclotomicUnitSubgroup p hp3) := by
    rw [← Subgroup.index_eq_card, ← classNumber_realCyclotomicField_eq_index_cyclotomicUnits hp3,
      NumberField.classNumber, Nat.card_eq_fintype_card]
  have hp_eq :
      Nat.card (pPrimarySubgroup p (ClassGroup (𝓞 Kp))) =
        Nat.card (pPrimarySubgroup p ((𝓞 Kp)ˣ ⧸ cyclotomicUnitSubgroup p hp3)) := by
    rw [card_pPrimarySubgroup, card_pPrimarySubgroup, hcard_eq]
  rw [card_pPrimarySubgroup_eq_prod_card_realGalEigenspace hp3 (realClassGroupAction p),
    card_pPrimarySubgroup_eq_prod_card_realGalEigenspace hp3 (realUnitQuotAction p hp3)] at hp_eq
  have hd_pos : 0 < (p - 1) / 2 := by
    rcases hp.out.odd_of_ne_two (by omega) with ⟨m, rfl⟩; omega
  have hsplit : Finset.range ((p - 1) / 2) = insert 0 (Finset.Ico 1 ((p - 1) / 2)) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have h0_nmem : (0 : ℕ) ∉ Finset.Ico 1 ((p - 1) / 2) := by simp
  rw [hsplit, Finset.prod_insert h0_nmem, Finset.prod_insert h0_nmem] at hp_eq
  have hsub1 : Subsingleton (realGalEigenspace p hp3 (realClassGroupAction p) 0) :=
    subsingleton_realGalEigenspace_zero_of_prod_eq_one hp3 (realClassGroupAction p)
      prod_realClassGroupAction_eq_one
  have hsub2 : Subsingleton (realGalEigenspace p hp3 (realUnitQuotAction p hp3) 0) :=
    subsingleton_realGalEigenspace_zero_of_prod_eq_one hp3 (realUnitQuotAction p hp3)
      (prod_realUnitQuotAction_eq_one hp3)
  have hcard1 : Nat.card (realGalEigenspace p hp3 (realClassGroupAction p) 0) = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨hsub1, ⟨1⟩⟩
  have hcard2 : Nat.card (realGalEigenspace p hp3 (realUnitQuotAction p hp3) 0) = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨hsub2, ⟨1⟩⟩
  rw [hcard1, hcard2, one_mul, one_mul] at hp_eq
  exact hp_eq

end Iwasawa
