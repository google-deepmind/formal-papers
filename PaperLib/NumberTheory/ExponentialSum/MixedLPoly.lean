module

public import PaperLib.NumberTheory.ExponentialSum.MonicEuler
public import Mathlib.NumberTheory.MulChar.Basic

import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Mixed Rational Character Weight and $L$-Polynomiality over Finite Fields

This module defines the mixed multiplicative-additive rational character weight
`ExponentialSum.ratMixedWeight` on $F[X]$ over an arbitrary finite field $F$, establishes the
character-sum vanishing identity $\sum_{r_0, r_1 \in F} \psi(r_0^2 + r_1^2) = 0$ for every
nontrivial $\psi : F^\times \to \mathbb{C}^\times$, and proves sharp polynomiality (exact degree
bounds) for the associated formal $L$-series `ExponentialSum.ratMixedLSeries`.

## Main declarations

- `ExponentialSum.ratMixedWeight`, `ExponentialSum.ratMixedWeight_one`,
  `ExponentialSum.ratMixedWeight_mul`, `ExponentialSum.ratMixedWeight_X_sub_C`,
  `ExponentialSum.ratMixedWeight_of_dvd_X_sq_add_one`
- `ExponentialSum.sum_mulChar_sq_add_sq_eq_zero`
- `ExponentialSum.ratMixedLSeries`, `ExponentialSum.coeff_zero_ratMixedLSeries`,
  `ExponentialSum.coeff_one_ratMixedLSeries`, `ExponentialSum.ratMixedLSeries_eq_seqZeta`,
  `ExponentialSum.coeff_ratMixedLSeries_eq_zero`
- `ExponentialSum.ratMixedLPoly`, `ExponentialSum.coeff_ratMixedLPoly`,
  `ExponentialSum.natDegree_ratMixedLPoly_le`, `ExponentialSum.coeff_zero_ratMixedLPoly`,
  `ExponentialSum.coeff_one_ratMixedLPoly`,
  `ExponentialSum.coe_ratMixedLPoly_eq_of_forall_coeff_eq_zero`
-/

@[expose] public section

open Polynomial Finset
open scoped BigOperators PowerSeries

namespace ExponentialSum

/-! ### 1. Mixed rational character weight on `F[X]` -/

section RatMixedWeightAPI

variable {F : Type*} [Field F]

private lemma coeff_mul_one_eq (h₁ h₂ : F[X]) :
    (h₁ * h₂).coeff 1 = h₁.coeff 0 * h₂.coeff 1 + h₁.coeff 1 * h₂.coeff 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ]; simp

private noncomputable def ratNoX2Weight (ψ : MulChar F ℂ) (χ : AddChar F ℂ) (u v : F)
    (h : F[X]) : ℂ :=
  let _ := Classical.decEq F
  if h.coeff 0 = 0 then 0
  else ψ ((-1 : F) ^ h.natDegree * h.coeff 0) *
    (χ (u * (-h.nextCoeff) + v * (-(h.coeff 1) * (h.coeff 0)⁻¹)) : ℂ)

private lemma ratNoX2Weight_one (ψ : MulChar F ℂ) (χ : AddChar F ℂ) (u v : F) :
    ratNoX2Weight ψ χ u v 1 = 1 := by
  classical simp [ratNoX2Weight, nextCoeff, coeff_one]

private lemma ratNoX2Weight_mul (ψ : MulChar F ℂ) (χ : AddChar F ℂ) (u v : F)
    {h₁ h₂ : F[X]} (hm₁ : h₁.Monic) (hm₂ : h₂.Monic) :
    ratNoX2Weight ψ χ u v (h₁ * h₂) =
      ratNoX2Weight ψ χ u v h₁ * ratNoX2Weight ψ χ u v h₂ := by
  classical
  simp only [ratNoX2Weight, mul_coeff_zero, mul_eq_zero]
  by_cases h01 : h₁.coeff 0 = 0
  · simp [h01]
  · by_cases h02 : h₂.coeff 0 = 0
    · simp [h02]
    · simp only [h01, h02, or_self, ↓reduceIte, hm₁.natDegree_mul hm₂, pow_add,
        hm₁.nextCoeff_mul hm₂, coeff_mul_one_eq]
      have h1 : (-1 : F) ^ h₁.natDegree * (-1 : F) ^ h₂.natDegree * (h₁.coeff 0 * h₂.coeff 0) =
          ((-1 : F) ^ h₁.natDegree * h₁.coeff 0) * ((-1 : F) ^ h₂.natDegree * h₂.coeff 0) := by
        ring
      have h2 : u * -(h₁.nextCoeff + h₂.nextCoeff) +
          v * (-(h₁.coeff 0 * h₂.coeff 1 + h₁.coeff 1 * h₂.coeff 0) *
            (h₁.coeff 0 * h₂.coeff 0)⁻¹) =
          (u * (-h₁.nextCoeff) + v * (-(h₁.coeff 1) * (h₁.coeff 0)⁻¹)) +
          (u * (-h₂.nextCoeff) + v * (-(h₂.coeff 1) * (h₂.coeff 0)⁻¹)) := by
        field_simp [h01, h02]; ring
      rw [h1, map_mul, h2, AddChar.map_add_eq_mul]; ring

/-- Mixed rational polynomial weight on $F[X]$ whose value on $X - C(x)$ ($x \ne 0$) is
$\chi(u x + v x^{-1}) \psi_1(x) \psi_2(x + x^{-1})$ and $0$ on $X$. -/
noncomputable def ratMixedWeight (ψ₁ ψ₂ : MulChar F ℂ) (χ : AddChar F ℂ) (u v : F) (h : F[X]) :
    ℂ :=
  let _ := Classical.decEq F
  if h.coeff 0 = 0 then 0
  else (ψ₁ * ψ₂⁻¹) ((-1 : F) ^ h.natDegree * h.coeff 0) * ψ₂ (evalXSqAddOneNorm h) *
    (χ (u * (-h.nextCoeff) + v * (-(h.coeff 1) * (h.coeff 0)⁻¹)) : ℂ)

lemma ratMixedWeight_def [DecidableEq F] (ψ₁ ψ₂ : MulChar F ℂ) (χ : AddChar F ℂ) (u v : F)
    (h : F[X]) :
    ratMixedWeight ψ₁ ψ₂ χ u v h =
      if h.coeff 0 = 0 then 0
      else (ψ₁ * ψ₂⁻¹) ((-1 : F) ^ h.natDegree * h.coeff 0) * ψ₂ (evalXSqAddOneNorm h) *
        (χ (u * (-h.nextCoeff) + v * (-(h.coeff 1) * (h.coeff 0)⁻¹)) : ℂ) := by
  classical unfold ratMixedWeight; split_ifs <;> rfl

private lemma ratMixedWeight_eq_noX2_mul (ψ₁ ψ₂ : MulChar F ℂ) (χ : AddChar F ℂ) (u v : F)
    (h : F[X]) :
    ratMixedWeight ψ₁ ψ₂ χ u v h =
      ratNoX2Weight (ψ₁ * ψ₂⁻¹) χ u v h * ψ₂ (evalXSqAddOneNorm h) := by
  classical rw [ratMixedWeight_def, ratNoX2Weight]; split_ifs <;> ring

@[simp, grind =]
theorem ratMixedWeight_one (ψ₁ ψ₂ : MulChar F ℂ) (χ : AddChar F ℂ) (u v : F) :
    ratMixedWeight ψ₁ ψ₂ χ u v 1 = 1 := by
  rw [ratMixedWeight_eq_noX2_mul, ratNoX2Weight_one, evalXSqAddOneNorm_one, map_one, mul_one]

/-- Multiplicativity of `ratMixedWeight` on monic polynomials in $F[X]$. -/
theorem ratMixedWeight_mul (ψ₁ ψ₂ : MulChar F ℂ) (χ : AddChar F ℂ) (u v : F)
    {h₁ h₂ : F[X]} (hm₁ : h₁.Monic) (hm₂ : h₂.Monic) :
    ratMixedWeight ψ₁ ψ₂ χ u v (h₁ * h₂) =
      ratMixedWeight ψ₁ ψ₂ χ u v h₁ * ratMixedWeight ψ₁ ψ₂ χ u v h₂ := by
  rw [ratMixedWeight_eq_noX2_mul, ratMixedWeight_eq_noX2_mul, ratMixedWeight_eq_noX2_mul,
    ratNoX2Weight_mul _ _ _ _ hm₁ hm₂, evalXSqAddOneNorm_mul, map_mul]; ring

/-- Value of `ratMixedWeight` on linear monic polynomials $X - C(x)$: zero at $x = 0$, and
$\chi(u x + v x^{-1}) \psi_1(x) \psi_2(x + x^{-1})$ for $x \ne 0$. -/
theorem ratMixedWeight_X_sub_C [DecidableEq F] (ψ₁ ψ₂ : MulChar F ℂ) (χ : AddChar F ℂ) (u v x : F) :
    ratMixedWeight ψ₁ ψ₂ χ u v (X - C x) =
      if x = 0 then 0 else (χ (u * x + v * x⁻¹) : ℂ) * ψ₁ x * ψ₂ (x + x⁻¹) := by
  rw [ratMixedWeight_def]
  have hnext : (X - C x : F[X]).nextCoeff = -x := by
    rw [nextCoeff_of_natDegree_pos (by simp), natDegree_X_sub_C]; simp
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hnx : (-x : F) ≠ 0 := neg_ne_zero.mpr hx
    simp only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, hnx, ↓reduceIte, hx,
      natDegree_X_sub_C, pow_one, neg_mul, one_mul, neg_neg, evalXSqAddOneNorm_X_sub_C,
      hnext, coeff_X_one, coeff_C_succ, sub_zero, inv_neg, mul_neg, neg_neg, one_mul]
    have hinv : ψ₂⁻¹ x = ψ₂ x⁻¹ := by
      have hu : IsUnit x := isUnit_iff_ne_zero.mpr hx
      rw [MulChar.inv_apply, ← hu.unit_spec, Ring.inverse_unit, Units.val_inv_eq_inv_val]
    have hmul_ψ2 : ψ₂ x⁻¹ * ψ₂ (x ^ 2 + 1) = ψ₂ (x + x⁻¹) := by
      rw [← map_mul]; congr 1; field_simp [hx]
    rw [MulChar.mul_apply, hinv]
    calc ψ₁ x * ψ₂ x⁻¹ * ψ₂ (x ^ 2 + 1) * (χ (u * x + v * x⁻¹) : ℂ)
        = (χ (u * x + v * x⁻¹) : ℂ) * ψ₁ x * (ψ₂ x⁻¹ * ψ₂ (x ^ 2 + 1)) := by ring
      _ = (χ (u * x + v * x⁻¹) : ℂ) * ψ₁ x * ψ₂ (x + x⁻¹) := by rw [hmul_ψ2]

/-- `ratMixedWeight` vanishes at every monic irreducible divisor of $X^2 + 1$. -/
theorem ratMixedWeight_of_dvd_X_sq_add_one (ψ₁ ψ₂ : MulChar F ℂ) (χ : AddChar F ℂ) (u v : F)
    {q : F[X]} (hqm : q.Monic) (hqi : Irreducible q) (hdvd : q ∣ X ^ 2 + 1) :
    ratMixedWeight ψ₁ ψ₂ χ u v q = 0 := by
  rw [ratMixedWeight_eq_noX2_mul, (evalXSqAddOneNorm_eq_zero_iff_dvd hqm hqi).mpr hdvd,
    MulChar.map_nonunit ψ₂ (not_isUnit_zero (M₀ := F)), mul_zero]

private lemma modByMonic_X_pow_X_sq_add_one (k : ℕ) :
    (X ^ k : F[X]) %ₘ (X ^ 2 + 1 : F[X]) =
      if Even k then C ((-1 : F) ^ (k / 2)) else C ((-1 : F) ^ (k / 2)) * X := by
  have hm : (X ^ 2 + 1 : F[X]).Monic := monic_X_sq_add_one
  induction k with
  | zero =>
    simpa using (modByMonic_eq_self_iff hm).mpr (by rw [degree_X_sq_add_one, degree_one]; decide)
  | succ k ih =>
    have hstep : (X ^ (k + 1) : F[X]) %ₘ (X ^ 2 + 1) =
        (((X ^ k : F[X]) %ₘ (X ^ 2 + 1)) * X) %ₘ (X ^ 2 + 1) := by
      have hdiv := modByMonic_add_div (X ^ k : F[X]) (X ^ 2 + 1)
      calc (X ^ (k + 1) : F[X]) %ₘ (X ^ 2 + 1)
          = ((X ^ k %ₘ (X ^ 2 + 1) + (X ^ 2 + 1) * (X ^ k /ₘ (X ^ 2 + 1))) * X) %ₘ
              (X ^ 2 + 1) := by rw [pow_succ, hdiv]
        _ = ((X ^ 2 + 1) * ((X ^ k /ₘ (X ^ 2 + 1)) * X) +
              (X ^ k %ₘ (X ^ 2 + 1)) * X) %ₘ (X ^ 2 + 1) := by ring_nf
        _ = _ := by
          rw [add_modByMonic, (modByMonic_eq_zero_iff_dvd hm).mpr (dvd_mul_right _ _), zero_add]
    rw [hstep, ih]
    by_cases he : Even k
    · have hodd : ¬ Even (k + 1) := by rwa [Nat.even_add_one, not_not]
      have hdiv : (k + 1) / 2 = k / 2 := by obtain ⟨t, rfl⟩ := he; omega
      simp only [he, ↓reduceIte, hodd, hdiv]
      exact (modByMonic_eq_self_iff hm).mpr (by
        rw [degree_X_sq_add_one]; exact (degree_C_mul_X_le _).trans_lt (by decide))
    · have he1 : Even (k + 1) := by rwa [Nat.even_add_one]
      have hdiv : (k + 1) / 2 = k / 2 + 1 := by
        rw [Nat.not_even_iff_odd] at he; obtain ⟨t, rfl⟩ := he; omega
      simp only [he, ↓reduceIte, he1, hdiv]
      have hrew : C ((-1 : F) ^ (k / 2)) * X * X =
          (X ^ 2 + 1) * C ((-1 : F) ^ (k / 2)) + C ((-1 : F) ^ (k / 2 + 1)) := by
        rw [pow_succ (-1 : F), map_mul, map_neg, map_one]; ring
      rw [hrew, add_modByMonic, (modByMonic_eq_zero_iff_dvd hm).mpr (dvd_mul_right _ _), zero_add,
        (modByMonic_eq_self_iff hm).mpr (by
          rw [degree_X_sq_add_one]; exact degree_C_le.trans_lt (by decide))]

private def finSplitOne {n : ℕ} (j : Fin n) :
    F × ({i : Fin n // i ≠ j} → F) ≃ (Fin n → F) where
  toFun p i := if h : i = j then p.1 else p.2 ⟨i, h⟩
  invFun c := (c j, fun i ↦ c i.val)
  left_inv p := Prod.ext (by simp) (funext fun ⟨i, hi⟩ ↦ by simp [hi])
  right_inv c := funext fun i ↦ by dsimp only; split_ifs with h <;> [rw [h]; rfl]

private def finSplitTwo {n : ℕ} {j₀ j₁ : Fin n} (hj : j₀ ≠ j₁) :
    (F × F) × ({i : Fin n // i ≠ j₀ ∧ i ≠ j₁} → F) ≃ (Fin n → F) where
  toFun p i := if h0 : i = j₀ then p.1.1 else if h1 : i = j₁ then p.1.2 else p.2 ⟨i, h0, h1⟩
  invFun c := ((c j₀, c j₁), fun i ↦ c i.val)
  left_inv p := Prod.ext (Prod.ext (by simp) (by simp [hj.symm]))
    (funext fun ⟨i, h0, h1⟩ ↦ by simp [h0, h1])
  right_inv c := funext fun i ↦ by dsimp only; split_ifs with h0 h1 <;> [rw [h0]; rw [h1]; rfl]

private lemma mkMonic_finSplitOne {n : ℕ} (j : Fin n) (a : F) (r : {i : Fin n // i ≠ j} → F) :
    mkMonic n (finSplitOne j (a, r)) = mkMonic n (finSplitOne j (0, r)) + C a * X ^ j.val := by
  ext k; rw [coeff_add, coeff_mkMonic, coeff_mkMonic, coeff_C_mul_X_pow]
  by_cases hkn : k < n
  · simp only [hkn, ↓reduceDIte, finSplitOne, Equiv.coe_fn_mk]
    by_cases hkj : k = j.val
    · subst hkj; simp
    · simp [hkj, show (⟨k, hkn⟩ : Fin n) ≠ j from fun h ↦ hkj (congrArg Fin.val h)]
  · simp [hkn, show k ≠ j.val by omega]

private lemma mkMonic_finSplitTwo {n : ℕ} {j₀ j₁ : Fin n} (hj : j₀ ≠ j₁) (a b : F)
    (r : {i : Fin n // i ≠ j₀ ∧ i ≠ j₁} → F) :
    mkMonic n (finSplitTwo hj ((a, b), r)) =
      mkMonic n (finSplitTwo hj ((0, 0), r)) + C a * X ^ j₀.val + C b * X ^ j₁.val := by
  ext k
  rw [coeff_add, coeff_add, coeff_mkMonic, coeff_mkMonic, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
  by_cases hkn : k < n
  · simp only [hkn, ↓reduceDIte, finSplitTwo, Equiv.coe_fn_mk]
    by_cases hk0 : k = j₀.val
    · subst hk0; simp [show j₀.val ≠ j₁.val from fun h ↦ hj (Fin.ext h)]
    · by_cases hk1 : k = j₁.val
      · subst hk1
        simp [show j₁ ≠ j₀ from hj.symm, show j₁.val ≠ j₀.val from fun h ↦ hj (Fin.ext h.symm)]
      · simp [hk0, hk1, show (⟨k, hkn⟩ : Fin n) ≠ j₀ from fun h ↦ hk0 (congrArg Fin.val h),
          show (⟨k, hkn⟩ : Fin n) ≠ j₁ from fun h ↦ hk1 (congrArg Fin.val h)]
  · simp [hkn, show k ≠ j₀.val by omega, show k ≠ j₁.val by omega]

end RatMixedWeightAPI

/-! ### 2. Orthogonality on `r₀ ^ 2 + r₁ ^ 2` and sharp `L`-series polynomiality -/

section RatMixedLSeries

variable {F : Type*} [Field F] [Fintype F]

private lemma mulChar_sq_ne_one_of_char_two {K : Type*} [Field K] [Finite K] {ψ : MulChar K ℂ}
    (hψ : ψ ≠ 1) (hc2 : ringChar K = 2) : ψ ^ 2 ≠ 1 := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  intro hsq; have _ : CharP K 2 := hc2 ▸ ringChar.charP K
  obtain ⟨m, hm⟩ := FiniteField.card K 2
  have hodd : Odd (Fintype.card K - 1) := by
    rw [hm.2]; obtain ⟨k, hk⟩ := dvd_pow_self 2 (PNat.ne_zero m)
    have hgt : 1 < 2 ^ (m : ℕ) := one_lt_pow₀ (by norm_num) (PNat.ne_zero m)
    exact ⟨k - 1, by omega⟩
  have hpow_card : ψ ^ (Fintype.card K - 1) = 1 := by
    ext u; rw [MulChar.pow_apply_coe, MulChar.one_apply_coe, ← map_pow]
    have hu : u ^ (Fintype.card K - 1) = 1 := by
      simpa [Fintype.card_units] using pow_card_eq_one (x := u)
    rw [show (u : K) ^ (Fintype.card K - 1) = 1 by
      rw [← Units.val_pow_eq_pow_val, hu, Units.val_one], map_one]
  obtain ⟨t, ht⟩ := hodd
  exact hψ <| by
    have : ψ ^ (2 * t + 1) = (ψ ^ 2) ^ t * ψ := by rw [pow_add, pow_mul, pow_one]
    rw [← ht, hpow_card, hsq, one_pow, one_mul] at this; exact this.symm

/-- Vanishing of $\sum_{r_0, r_1 \in F} \psi(r_0^2 + r_1^2) = 0$ for any nontrivial
multiplicative character $\psi : F^\times \to \mathbb{C}^\times$ over an arbitrary finite field
$F$. -/
theorem sum_mulChar_sq_add_sq_eq_zero {ψ : MulChar F ℂ} (hψ : ψ ≠ 1) :
    ∑ r₀ : F, ∑ r₁ : F, ψ (r₀ ^ 2 + r₁ ^ 2) = 0 := by
  classical
  by_cases hc2 : ringChar F = 2
  · have _ : CharP F 2 := hc2 ▸ ringChar.charP F
    have h20 : (2 : F) = 0 := CharP.cast_eq_zero F 2
    refine sum_eq_zero fun r₀ _ ↦ ?_
    calc ∑ r₁ : F, ψ (r₀ ^ 2 + r₁ ^ 2)
        = ∑ r₁ : F, (ψ ^ 2) (r₀ + r₁) := sum_congr rfl fun r₁ _ ↦ by
            rw [show r₀ ^ 2 + r₁ ^ 2 = (r₀ + r₁) ^ 2 by linear_combination -(r₀ * r₁) * h20,
              MulChar.pow_apply' ψ (by decide), map_pow]
      _ = ∑ y : F, (ψ ^ 2) y := Equiv.sum_comp (Equiv.addLeft r₀) (fun y ↦ (ψ ^ 2) y)
      _ = 0 := MulChar.sum_eq_zero_of_ne_one (mulChar_sq_ne_one_of_char_two hψ hc2)
  · have h2ne : (2 : F) ≠ 0 := fun h0 ↦ hc2 <|
      (Nat.prime_dvd_prime_iff_eq (CharP.char_is_prime F (ringChar F)) Nat.prime_two).mp
        ((ringChar.spec F 2).mp (by simpa using h0))
    by_cases hneg1 : ∃ ι : F, ι ^ 2 = -1
    · obtain ⟨ι, hι⟩ := hneg1
      have hι0 : ι ≠ 0 := fun h0 ↦ by simp [h0] at hι
      let e : F × F ≃ F × F :=
        { toFun := fun p ↦ (p.1 + ι * p.2, p.1 - ι * p.2)
          invFun := fun q ↦ ((q.1 + q.2) * (2 : F)⁻¹, (q.1 - q.2) * (2 * ι)⁻¹)
          left_inv := fun ⟨a, b⟩ ↦ by ext <;> dsimp only <;> field_simp [h2ne, hι0] <;> ring
          right_inv := fun ⟨a, b⟩ ↦ by ext <;> dsimp only <;> field_simp [h2ne, hι0] <;> ring }
      have hsum : (∑ r₀ : F, ∑ r₁ : F, ψ (r₀ ^ 2 + r₁ ^ 2)) =
          ∑ p : F × F, ψ ((e p).1 * (e p).2) := by
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun r₀ _ ↦ sum_congr rfl fun r₁ _ ↦ congrArg ψ ?_
        change r₀ ^ 2 + r₁ ^ 2 = (r₀ + ι * r₁) * (r₀ - ι * r₁)
        linear_combination r₁ ^ 2 * hι
      rw [hsum, Equiv.sum_comp e (fun q : F × F ↦ ψ (q.1 * q.2)), Fintype.sum_prod_type]
      simp_rw [map_mul, ← mul_sum, MulChar.sum_eq_zero_of_ne_one hψ, mul_zero, sum_const_zero]
    · push Not at hneg1
      have hirr : Irreducible (X ^ 2 + 1 : F[X]) := by
        refine ⟨fun hu ↦ by
            have := isUnit_iff_degree_eq_zero.mp hu
            rw [degree_X_sq_add_one] at this; norm_num at this,
          fun a b hab ↦ ?_⟩
        have ha0 : a ≠ 0 := fun h ↦ monic_X_sq_add_one.ne_zero (by rw [hab, h, zero_mul])
        have hb0 : b ≠ 0 := fun h ↦ monic_X_sq_add_one.ne_zero (by rw [hab, h, mul_zero])
        have hdeg : a.natDegree + b.natDegree = 2 := by
          rw [← natDegree_mul ha0 hb0, ← hab, natDegree_X_sq_add_one]
        by_cases ha : a.natDegree = 0
        · exact Or.inl (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree ha0, ha]; rfl))
        · by_cases hb : b.natDegree = 0
          · exact Or.inr (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hb0, hb]; rfl))
          · exfalso
            have ha1 : a.natDegree = 1 := by omega
            have halc : a.coeff 1 ≠ 0 := by rw [← ha1]; exact leadingCoeff_ne_zero.mpr ha0
            set x : F := -a.coeff 0 * (a.coeff 1)⁻¹
            have hax : a.eval x = 0 := by
              rw [eq_X_add_C_of_degree_le_one (p := a) (by rw [degree_eq_natDegree ha0, ha1]; rfl)]
              simp only [eval_add, eval_mul, eval_C, eval_X, x]; field_simp [halc]; ring
            have h0 := congrArg (eval x) hab
            rw [eval_mul, hax, zero_mul, eval_add, eval_pow, eval_X, eval_one] at h0
            exact hneg1 x (eq_neg_of_add_eq_zero_left h0)
      have _ : Fact (Irreducible (X ^ 2 + 1 : F[X])) := ⟨hirr⟩
      let L := AdjoinRoot (X ^ 2 + 1 : F[X])
      have _ : FiniteDimensional F L := (AdjoinRoot.powerBasis hirr.ne_zero).finite
      have _ : Finite L := Module.finite_of_finite F
      let _ : Fintype L := Fintype.ofFinite L
      have hcardL : Fintype.card L = (Fintype.card F) ^ 2 := by
        rw [Module.card_eq_pow_finrank (K := F) (V := L),
          (AdjoinRoot.powerBasis hirr.ne_zero).finrank, AdjoinRoot.powerBasis_dim hirr.ne_zero,
          natDegree_X_sq_add_one]
      let pb := AdjoinRoot.powerBasis' (monic_X_sq_add_one (R := F))
      have hdim : pb.dim = 2 := by simp [pb, AdjoinRoot.powerBasis'_dim]
      let b : Module.Basis (Fin 2) F L := pb.basis.reindex (finCongr hdim)
      have hb0 : b 0 = 1 := by simp [b, pb]
      have hb1 : b 1 = AdjoinRoot.root (X ^ 2 + 1 : F[X]) := by
        simp [b, pb, AdjoinRoot.powerBasis'_gen]
      let e : F × F ≃ L :=
        { toFun := fun p ↦ AdjoinRoot.mk (X ^ 2 + 1 : F[X]) (C p.1 + C p.2 * X)
          invFun := fun z ↦ (b.repr z 0, b.repr z 1)
          left_inv := fun ⟨a, c⟩ ↦ by
            dsimp only
            have hz : AdjoinRoot.mk (X ^ 2 + 1 : F[X]) (C a + C c * X) = a • b 0 + c • b 1 := by
              rw [hb0, hb1, map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
                Algebra.smul_def, Algebra.smul_def, mul_one]; rfl
            rw [hz, map_add, map_smul, map_smul, b.repr_self, b.repr_self]; ext <;> simp
          right_inv := fun z ↦ by
            dsimp only
            have hsum := b.sum_repr z
            rw [Fin.sum_univ_two, hb0, hb1] at hsum
            rw [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
            change algebraMap F L (b.repr z 0) +
              algebraMap F L (b.repr z 1) * AdjoinRoot.root (X ^ 2 + 1 : F[X]) = z
            simpa [Algebra.smul_def] using hsum }
      have he_norm : ∀ p : F × F, Algebra.norm F (e p) = p.1 ^ 2 + p.2 ^ 2 := fun ⟨a, c⟩ ↦ by
        change Algebra.norm F (AdjoinRoot.mk (X ^ 2 + 1 : F[X]) (C a + C c * X)) = a ^ 2 + c ^ 2
        rw [evalXSqAddOneNorm_eq_norm_adjoinRoot]
        have hlt : (C a + C c * X : F[X]).degree < (X ^ 2 + 1 : F[X]).degree := by
          rw [degree_X_sq_add_one]
          exact (degree_add_le _ _).trans_lt (max_lt (degree_C_le.trans_lt (by decide))
            ((degree_C_mul_X_le _).trans_lt (by decide)))
        rw [evalXSqAddOneNorm_def, (modByMonic_eq_self_iff monic_X_sq_add_one).mpr hlt]; simp
      let Ψ : MulChar L ℂ :=
        { toFun := fun z ↦ ψ (Algebra.norm F z)
          map_one' := by simp
          map_mul' := fun x y ↦ by rw [map_mul, map_mul]
          map_nonunit' := fun z hz ↦ by
            have hz0 : z = 0 := not_ne_iff.mp fun hne ↦ hz (isUnit_iff_ne_zero.mpr hne)
            rw [hz0, Algebra.norm_zero, MulChar.map_nonunit ψ (not_isUnit_zero (M₀ := F))] }
      let φ : Lˣ →* Fˣ :=
        { toFun := fun u ↦ Units.mk0 (Algebra.norm F (u : L))
            (Algebra.norm_ne_zero_iff.mpr u.ne_zero)
          map_one' := Units.ext (by simp)
          map_mul' := fun x y ↦ Units.ext (by simp [map_mul]) }
      have hq1 : 1 < Fintype.card F := Fintype.one_lt_card
      have hfac : Fintype.card F ^ 2 - 1 = (Fintype.card F + 1) * (Fintype.card F - 1) := by
        zify [hq1.le, (show 1 ≤ Fintype.card F ^ 2 by nlinarith)]; ring
      have hcardLu : Nat.card Lˣ = Fintype.card F ^ 2 - 1 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_units, hcardL]
      have hker_card : Nat.card φ.ker ≤ Fintype.card F + 1 := by
        have hle : φ.ker ≤ (powMonoidHom (Fintype.card F + 1) : Lˣ →* Lˣ).ker := fun u hu ↦ by
          rw [MonoidHom.mem_ker] at hu ⊢; apply Units.ext
          have h := FiniteField.algebraMap_norm_eq_pow (K := F) (K' := L) (x := (u : L))
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcardL, hfac,
            Nat.mul_div_cancel _ (by omega)] at h
          rw [show Algebra.norm F (u : L) = 1 from congrArg Units.val hu, map_one] at h
          simpa [Units.val_pow_eq_pow_val] using h.symm
        have hc := IsCyclic.card_powMonoidHom_ker (G := Lˣ) (Fintype.card F + 1)
        rw [hcardLu, Nat.gcd_eq_right ⟨Fintype.card F - 1, hfac⟩] at hc
        exact (Subgroup.card_le_of_le hle).trans_eq hc
      have hrange_top : φ.range = ⊤ := by
        have hmul := Subgroup.card_mul_index φ.ker
        have hidx : φ.ker.index = Nat.card φ.range := by
          rw [Subgroup.index_eq_card]
          exact Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
        rw [hidx, hcardLu, hfac] at hmul
        refine Subgroup.eq_top_of_card_eq _ (le_antisymm
          ((Subgroup.card_le_of_le (le_top : φ.range ≤ ⊤)).trans_eq Subgroup.card_top) ?_)
        rw [Nat.card_eq_fintype_card, Fintype.card_units]; nlinarith
      have hΨ : Ψ ≠ 1 := fun h1 ↦ hψ <| by
        ext u; obtain ⟨v, hv⟩ : u ∈ φ.range := hrange_top ▸ Subgroup.mem_top u
        have h1v := congrArg (fun ξ : MulChar L ℂ ↦ ξ v) h1
        rw [MulChar.one_apply v.isUnit] at h1v
        rw [MulChar.one_apply_coe, ← congrArg Units.val hv]; exact h1v
      have hsum : (∑ r₀ : F, ∑ r₁ : F, ψ (r₀ ^ 2 + r₁ ^ 2)) = ∑ z : L, Ψ z := by
        rw [← Fintype.sum_prod_type (f := fun p : F × F ↦ ψ (p.1 ^ 2 + p.2 ^ 2))]
        calc ∑ p : F × F, ψ (p.1 ^ 2 + p.2 ^ 2)
            = ∑ p : F × F, Ψ (e p) := sum_congr rfl fun p _ ↦ by
                change ψ (p.1 ^ 2 + p.2 ^ 2) = ψ (Algebra.norm F (e p)); rw [he_norm p]
          _ = ∑ z : L, Ψ z := Equiv.sum_comp e (fun z : L ↦ Ψ z)
      rw [hsum]; exact MulChar.sum_eq_zero_of_ne_one hΨ

/-- Formal mixed rational character $L$-series over $F[X]$. -/
noncomputable def ratMixedLSeries (ψ₁ ψ₂ : MulChar F ℂ) (χ : AddChar F ℂ) (u v : F) :
    PowerSeries ℂ :=
  monicLSeries (ratMixedWeight ψ₁ ψ₂ χ u v)

lemma ratMixedLSeries_def (ψ₁ ψ₂ : MulChar F ℂ) (χ : AddChar F ℂ) (u v : F) :
    ratMixedLSeries ψ₁ ψ₂ χ u v = monicLSeries (ratMixedWeight ψ₁ ψ₂ χ u v) := rfl

@[simp, grind =]
theorem coeff_zero_ratMixedLSeries (ψ₁ ψ₂ : MulChar F ℂ) (χ : AddChar F ℂ) (u v : F) :
    PowerSeries.coeff 0 (ratMixedLSeries ψ₁ ψ₂ χ u v) = 1 := by
  rw [ratMixedLSeries_def, coeff_zero_monicLSeries, ratMixedWeight_one]

/-- Linear coefficient of `ratMixedLSeries`: recovers the punctured mixed rational character sum
$\sum_{x \ne 0} \chi(u x + v x^{-1}) \psi_1(x) \psi_2(x + x^{-1})$. -/
theorem coeff_one_ratMixedLSeries [DecidableEq F] (ψ₁ ψ₂ : MulChar F ℂ) (χ : AddChar F ℂ)
    (u v : F) :
    PowerSeries.coeff 1 (ratMixedLSeries ψ₁ ψ₂ χ u v) =
      ∑ x ∈ univ.erase (0 : F), (χ (u * x + v * x⁻¹) : ℂ) * ψ₁ x * ψ₂ (x + x⁻¹) := by
  rw [ratMixedLSeries_def, coeff_monicLSeries, monicPolys_one,
    sum_image fun _ _ _ _ h ↦ by simpa using congrArg (fun g : F[X] ↦ g.coeff 0) h]
  simp_rw [ratMixedWeight_X_sub_C]
  rw [← add_sum_erase _ _ (mem_univ (0 : F))]
  simp only [↓reduceIte, zero_add]
  exact sum_congr rfl fun x hx ↦ by simp [(mem_erase.mp hx).1]

/-- `PowerSeries.seqZeta` Euler-product representation of `ratMixedLSeries`. -/
theorem ratMixedLSeries_eq_seqZeta (ψ₁ ψ₂ : MulChar F ℂ) (χ : AddChar F ℂ) (u v : F) :
    ratMixedLSeries ψ₁ ψ₂ χ u v =
      PowerSeries.seqZeta (monicTraceSum (ratMixedWeight ψ₁ ψ₂ χ u v)) :=
  monicLSeries_eq_seqZeta (ratMixedWeight_one ψ₁ ψ₂ χ u v)
    (fun _ _ h₁ h₂ ↦ ratMixedWeight_mul ψ₁ ψ₂ χ u v h₁ h₂)

private lemma coeff_ratMixedLSeries_eq_zero_of_free_pair {ψ₁ ψ₂ : MulChar F ℂ} (hψ₂ : ψ₂ ≠ 1)
    (χ : AddChar F ℂ) {u v : F} {n : ℕ} (j₀ j₁ : Fin n) (hj_ne : j₀ ≠ j₁)
    (he₀ : Even j₀.val) (ho₁ : ¬ Even j₁.val) (h0_j₀ : j₀.val ≠ 0) (h0_j₁ : j₁.val ≠ 0)
    (hv_j₀ : v = 0 ∨ j₀.val ≠ 1) (hv_j₁ : v = 0 ∨ j₁.val ≠ 1)
    (hu_j₀ : u = 0 ∨ j₀.val ≠ n - 1) (hu_j₁ : u = 0 ∨ j₁.val ≠ n - 1) :
    PowerSeries.coeff n (ratMixedLSeries ψ₁ ψ₂ χ u v) = 0 := by
  classical
  have hnpos : 0 < n := Nat.pos_of_ne_zero (by intro h0; subst h0; exact Fin.elim0 j₀)
  rw [ratMixedLSeries_def, coeff_monicLSeries, monicPolys_eq_image_mkMonic,
    sum_image (fun _ _ _ _ h ↦ mkMonic_injective n h),
    ← Equiv.sum_comp (finSplitTwo hj_ne), Fintype.sum_prod_type_right]
  refine sum_eq_zero fun r _ ↦ ?_
  set base : F[X] := mkMonic n (finSplitTwo hj_ne ((0, 0), r))
  have hc_eq : ∀ k : ℕ, k ≠ j₀.val → k ≠ j₁.val → ∀ p : F × F,
      (mkMonic n (finSplitTwo hj_ne (p, r))).coeff k = base.coeff k := fun k hk0 hk1 ⟨a, b⟩ ↦ by
    rw [mkMonic_finSplitTwo, coeff_add, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    simp [hk0, hk1]; rfl
  have hc0 : ∀ p, (mkMonic n (finSplitTwo hj_ne (p, r))).coeff 0 = base.coeff 0 :=
    hc_eq 0 h0_j₀.symm h0_j₁.symm
  have hnext : ∀ p, u * -(mkMonic n (finSplitTwo hj_ne (p, r))).nextCoeff = u * -base.nextCoeff :=
    fun p ↦ by
      rcases eq_or_ne u 0 with rfl | hu
      · simp
      · rw [nextCoeff_of_natDegree_pos (by rw [mkMonic_natDegree]; exact hnpos),
          nextCoeff_of_natDegree_pos (by rw [mkMonic_natDegree]; exact hnpos),
          mkMonic_natDegree, mkMonic_natDegree,
          hc_eq (n - 1) (hu_j₀.resolve_left hu).symm (hu_j₁.resolve_left hu).symm]
  have hc1 : ∀ p, v * (-(mkMonic n (finSplitTwo hj_ne (p, r))).coeff 1 * (base.coeff 0)⁻¹) =
      v * (-base.coeff 1 * (base.coeff 0)⁻¹) := fun p ↦ by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · rw [hc_eq 1 (hv_j₀.resolve_left hv).symm (hv_j₁.resolve_left hv).symm]
  by_cases hb0 : base.coeff 0 = 0
  · exact sum_eq_zero fun p _ ↦ by rw [ratMixedWeight_def, hc0, hb0]; simp
  · set b₀ := (base %ₘ (X ^ 2 + 1 : F[X])).coeff 0
    set b₁ := (base %ₘ (X ^ 2 + 1 : F[X])).coeff 1
    set s₀ : F := (-1 : F) ^ (j₀.val / 2); set s₁ : F := (-1 : F) ^ (j₁.val / 2)
    have hs0 : s₀ ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    have hs1 : s₁ ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    have hev : ∀ p : F × F, evalXSqAddOneNorm (mkMonic n (finSplitTwo hj_ne (p, r))) =
        (b₀ + p.1 * s₀) ^ 2 + (b₁ + p.2 * s₁) ^ 2 := fun ⟨a, b⟩ ↦ by
      rw [mkMonic_finSplitTwo, evalXSqAddOneNorm_def]
      have hmod : (base + C a * X ^ j₀.val + C b * X ^ j₁.val) %ₘ (X ^ 2 + 1) =
          C (b₀ + a * s₀) + C (b₁ + b * s₁) * X := by
        rw [add_modByMonic, add_modByMonic, ← smul_eq_C_mul, ← smul_eq_C_mul,
          smul_modByMonic, smul_modByMonic, modByMonic_X_pow_X_sq_add_one j₀.val,
          modByMonic_X_pow_X_sq_add_one j₁.val]
        simp only [he₀, ho₁, ↓reduceIte, smul_eq_C_mul]
        rw [modByMonic_X_sq_add_one_eq base]; simp only [b₀, b₁, s₀, s₁, map_add, map_mul]; ring
      rw [hmod]; simp
    set pref : ℂ := (ψ₁ * ψ₂⁻¹) ((-1 : F) ^ n * base.coeff 0) *
      (χ (u * (-base.nextCoeff) + v * (-base.coeff 1 * (base.coeff 0)⁻¹)) : ℂ)
    have hsum : (∑ p : F × F, ratMixedWeight ψ₁ ψ₂ χ u v (mkMonic n (finSplitTwo hj_ne (p, r)))) =
        pref * ∑ p : F × F, ψ₂ ((b₀ + p.1 * s₀) ^ 2 + (b₁ + p.2 * s₁) ^ 2) := by
      rw [mul_sum]; refine sum_congr rfl fun p _ ↦ ?_
      rw [ratMixedWeight_def, hc0, ite_eq_right hb0, mkMonic_natDegree, hnext, hc1, hev]; ring
    let e' : F × F ≃ F × F :=
      (Equiv.mulRight₀ s₀ hs0 |>.trans (Equiv.addLeft b₀)).prodCongr
        (Equiv.mulRight₀ s₁ hs1 |>.trans (Equiv.addLeft b₁))
    rw [hsum, show (∑ p : F × F, ψ₂ ((b₀ + p.1 * s₀) ^ 2 + (b₁ + p.2 * s₁) ^ 2)) =
        ∑ p : F × F, ψ₂ ((e' p).1 ^ 2 + (e' p).2 ^ 2) from rfl,
      Equiv.sum_comp e' (fun q : F × F ↦ ψ₂ (q.1 ^ 2 + q.2 ^ 2)), Fintype.sum_prod_type,
      sum_mulChar_sq_add_sq_eq_zero hψ₂, mul_zero]

private lemma coeff_ratMixedLSeries_eq_zero_of_char_two_free {ψ₁ ψ₂ : MulChar F ℂ} (hψ₂ : ψ₂ ≠ 1)
    (hc2 : ringChar F = 2) (χ : AddChar F ℂ) {u v : F} {n : ℕ} (j₀ : Fin n)
    (h0_j₀ : j₀.val ≠ 0) (hv_j₀ : v = 0 ∨ j₀.val ≠ 1) (hu_j₀ : u = 0 ∨ j₀.val ≠ n - 1) :
    PowerSeries.coeff n (ratMixedLSeries ψ₁ ψ₂ χ u v) = 0 := by
  classical
  have _ : CharP F 2 := hc2 ▸ ringChar.charP F
  have hnpos : 0 < n := Nat.pos_of_ne_zero (by intro h0; subst h0; exact Fin.elim0 j₀)
  rw [ratMixedLSeries_def, coeff_monicLSeries, monicPolys_eq_image_mkMonic,
    sum_image (fun _ _ _ _ h ↦ mkMonic_injective n h),
    ← Equiv.sum_comp (finSplitOne j₀), Fintype.sum_prod_type_right]
  refine sum_eq_zero fun r _ ↦ ?_
  set base : F[X] := mkMonic n (finSplitOne j₀ (0, r))
  have hc_eq : ∀ k : ℕ, k ≠ j₀.val → ∀ a : F,
      (mkMonic n (finSplitOne j₀ (a, r))).coeff k = base.coeff k := fun k hk a ↦ by
    rw [mkMonic_finSplitOne, coeff_add, coeff_C_mul_X_pow]; simp [hk]; rfl
  have hc0 : ∀ a, (mkMonic n (finSplitOne j₀ (a, r))).coeff 0 = base.coeff 0 :=
    hc_eq 0 h0_j₀.symm
  have hnext : ∀ a, u * -(mkMonic n (finSplitOne j₀ (a, r))).nextCoeff = u * -base.nextCoeff :=
    fun a ↦ by
      rcases eq_or_ne u 0 with rfl | hu
      · simp
      · rw [nextCoeff_of_natDegree_pos (by rw [mkMonic_natDegree]; exact hnpos),
          nextCoeff_of_natDegree_pos (by rw [mkMonic_natDegree]; exact hnpos),
          mkMonic_natDegree, mkMonic_natDegree, hc_eq (n - 1) (hu_j₀.resolve_left hu).symm]
  have hc1 : ∀ a, v * (-(mkMonic n (finSplitOne j₀ (a, r))).coeff 1 * (base.coeff 0)⁻¹) =
      v * (-base.coeff 1 * (base.coeff 0)⁻¹) := fun a ↦ by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · rw [hc_eq 1 (hv_j₀.resolve_left hv).symm]
  by_cases hb0 : base.coeff 0 = 0
  · exact sum_eq_zero fun a _ ↦ by rw [ratMixedWeight_def, hc0, hb0]; simp
  · set pref : ℂ := (ψ₁ * ψ₂⁻¹) ((-1 : F) ^ n * base.coeff 0) *
      (χ (u * (-base.nextCoeff) + v * (-base.coeff 1 * (base.coeff 0)⁻¹)) : ℂ)
    have hsum : (∑ a : F, ratMixedWeight ψ₁ ψ₂ χ u v (mkMonic n (finSplitOne j₀ (a, r)))) =
        pref * ∑ a : F, (ψ₂ ^ 2) (Equiv.addLeft (base.eval 1) a) := by
      rw [mul_sum]; refine sum_congr rfl fun a _ ↦ ?_
      rw [ratMixedWeight_def, hc0, ite_eq_right hb0, mkMonic_natDegree, hnext, hc1,
        evalXSqAddOneNorm_eq_eval_one_sq_of_char_two, mkMonic_finSplitOne, eval_add, eval_mul,
        eval_C, eval_pow, eval_X, one_pow, mul_one, MulChar.pow_apply' ψ₂ (by decide), map_pow]
      change (ψ₁ * ψ₂⁻¹) ((-1 : F) ^ n * base.coeff 0) * ψ₂ (base.eval 1 + a) ^ 2 *
          (χ (u * (-base.nextCoeff) + v * (-base.coeff 1 * (base.coeff 0)⁻¹)) : ℂ) =
        pref * ψ₂ (base.eval 1 + a) ^ 2; ring
    rw [hsum, Equiv.sum_comp (Equiv.addLeft (base.eval 1)) (fun y ↦ (ψ₂ ^ 2) y),
      MulChar.sum_eq_zero_of_ne_one (mulChar_sq_ne_one_of_char_two hψ₂ hc2), mul_zero]

private lemma coeff_monicLSeries_ratNoX2Weight_eq_zero {ψ₁ : MulChar F ℂ} (hψ₁ : ψ₁ ≠ 1)
    {χ : AddChar F ℂ} {u v : F} (hχ : (u = 0 ∧ v = 0) ∨ χ ≠ 1) {n : ℕ}
    (hn : 3 ≤ n ∨ (2 ≤ n ∧ (v = 0 ∨ u = 0)) ∨ (1 ≤ n ∧ u = 0 ∧ v = 0)) :
    PowerSeries.coeff n (monicLSeries (ratNoX2Weight ψ₁ χ u v)) = 0 := by
  classical
  have hnpos : 0 < n := by rcases hn with h | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  rw [coeff_monicLSeries, monicPolys_eq_image_mkMonic,
    sum_image (fun _ _ _ _ h ↦ mkMonic_injective n h)]
  by_cases huv : u = 0 ∧ v = 0
  · obtain ⟨rfl, rfl⟩ := huv
    rw [← Equiv.sum_comp (finSplitOne ⟨0, hnpos⟩), Fintype.sum_prod_type_right]
    refine sum_eq_zero fun r _ ↦ ?_
    have hsum : (∑ a : F, ratNoX2Weight ψ₁ χ 0 0 (mkMonic n (finSplitOne ⟨0, hnpos⟩ (a, r)))) =
        ψ₁ ((-1 : F) ^ n) * ∑ a : F, ψ₁ a := by
      rw [mul_sum]; refine sum_congr rfl fun a _ ↦ ?_
      dsimp only [ratNoX2Weight]; rw [coeff_mkMonic, mkMonic_natDegree]
      simp only [hnpos, ↓reduceDIte, finSplitOne, Equiv.coe_fn_mk, zero_mul, add_zero,
        AddChar.map_zero_eq_one, mul_one]
      rcases eq_or_ne a 0 with rfl | ha
      · rw [ite_eq_left rfl, MulChar.map_nonunit ψ₁ (not_isUnit_zero (M₀ := F)), mul_zero]
      · rw [ite_eq_right ha, map_mul]
    rw [hsum, MulChar.sum_eq_zero_of_ne_one hψ₁, mul_zero]
  · have hχne : χ ≠ 1 := hχ.resolve_left huv
    have hsum_add : ∀ c : F, c ≠ 0 → ∑ a : F, (χ (c * a) : ℂ) = 0 := fun c hc ↦ by
      have hne : χ.mulShift c ≠ 1 := fun h1 ↦ hχne <| by
        ext x; have hx := DFunLike.congr_fun h1 (c⁻¹ * x)
        simpa [AddChar.mulShift_apply, ← mul_assoc, mul_inv_cancel₀ hc] using hx
      simpa [AddChar.mulShift_apply] using AddChar.sum_eq_zero_of_ne_one hne
    by_cases hu : u ≠ 0
    · have hn2 : 2 ≤ n := by
        rcases hn with h | ⟨h, _⟩ | ⟨_, h0, _⟩ <;> [omega; omega; exact absurd h0 hu]
      have hj_ne1 : v = 0 ∨ n - 1 ≠ 1 := by
        rcases hn with h | ⟨_, h⟩ | ⟨_, h0, _⟩
        · exact Or.inr (by omega)
        · exact Or.inl (h.resolve_right hu)
        · exact absurd h0 hu
      set j : Fin n := ⟨n - 1, by omega⟩
      rw [← Equiv.sum_comp (finSplitOne j), Fintype.sum_prod_type_right]
      refine sum_eq_zero fun r _ ↦ ?_
      set base : F[X] := mkMonic n (finSplitOne j (0, r))
      have hc_eq : ∀ k : ℕ, k ≠ j.val → ∀ a : F,
          (mkMonic n (finSplitOne j (a, r))).coeff k = base.coeff k := fun k hk a ↦ by
        rw [mkMonic_finSplitOne, coeff_add, coeff_C_mul_X_pow]; simp [hk]; rfl
      have hc0 : ∀ a, (mkMonic n (finSplitOne j (a, r))).coeff 0 = base.coeff 0 :=
        hc_eq 0 (by dsimp [j]; omega)
      have hc1 : ∀ a, v * (-(mkMonic n (finSplitOne j (a, r))).coeff 1 * (base.coeff 0)⁻¹) =
          v * (-base.coeff 1 * (base.coeff 0)⁻¹) := fun a ↦ by
        rcases eq_or_ne v 0 with rfl | hv
        · simp
        · rw [hc_eq 1 (by dsimp [j]; exact (hj_ne1.resolve_left hv).symm)]
      have hcnext : ∀ a, (mkMonic n (finSplitOne j (a, r))).nextCoeff = a := fun a ↦ by
        rw [nextCoeff_of_natDegree_pos (by rw [mkMonic_natDegree]; exact hnpos),
          mkMonic_natDegree, coeff_mkMonic]
        simp [show n - 1 < n by omega, j, finSplitOne]
      by_cases hb0 : base.coeff 0 = 0
      · exact sum_eq_zero fun a _ ↦ by dsimp only [ratNoX2Weight]; rw [hc0, hb0]; simp
      · set pref : ℂ := ψ₁ ((-1 : F) ^ n * base.coeff 0) *
          (χ (v * (-base.coeff 1 * (base.coeff 0)⁻¹)) : ℂ)
        have hsum : (∑ a : F, ratNoX2Weight ψ₁ χ u v (mkMonic n (finSplitOne j (a, r)))) =
            pref * ∑ a : F, (χ ((-u) * a) : ℂ) := by
          rw [mul_sum]; refine sum_congr rfl fun a _ ↦ ?_
          dsimp only [ratNoX2Weight]
          rw [hc0, ite_eq_right hb0, mkMonic_natDegree, hc1, hcnext, AddChar.map_add_eq_mul,
            show u * -a = (-u) * a by ring]; ring
        rw [hsum, hsum_add (-u) (neg_ne_zero.mpr hu), mul_zero]
    · push Not at hu; subst hu
      have hv : v ≠ 0 := fun hv0 ↦ huv ⟨rfl, hv0⟩
      have hn2 : 2 ≤ n := by
        rcases hn with h | ⟨h, _⟩ | ⟨_, _, hv0⟩ <;> [omega; omega; exact absurd hv0 hv]
      set j : Fin n := ⟨1, by omega⟩
      rw [← Equiv.sum_comp (finSplitOne j), Fintype.sum_prod_type_right]
      refine sum_eq_zero fun r _ ↦ ?_
      set base : F[X] := mkMonic n (finSplitOne j (0, r))
      have hc0 : ∀ a, (mkMonic n (finSplitOne j (a, r))).coeff 0 = base.coeff 0 := fun a ↦ by
        rw [mkMonic_finSplitOne, coeff_add, coeff_C_mul_X_pow]; simp [j]; rfl
      have hc1 : ∀ a, (mkMonic n (finSplitOne j (a, r))).coeff 1 = a := fun a ↦ by
        rw [coeff_mkMonic]; simp [show 1 < n by omega, j, finSplitOne]
      by_cases hb0 : base.coeff 0 = 0
      · exact sum_eq_zero fun a _ ↦ by dsimp only [ratNoX2Weight]; rw [hc0, hb0]; simp
      · have hsum : (∑ a : F, ratNoX2Weight ψ₁ χ 0 v (mkMonic n (finSplitOne j (a, r)))) =
            ψ₁ ((-1 : F) ^ n * base.coeff 0) * ∑ a : F, (χ ((-v * (base.coeff 0)⁻¹) * a) : ℂ) := by
          rw [mul_sum]; refine sum_congr rfl fun a _ ↦ ?_
          dsimp only [ratNoX2Weight]
          rw [hc0, ite_eq_right hb0, mkMonic_natDegree, zero_mul, zero_add, hc1]
          congr 2; ring
        rw [hsum, hsum_add (-v * (base.coeff 0)⁻¹)
          (mul_ne_zero (neg_ne_zero.mpr hv) (inv_ne_zero hb0)), mul_zero]

variable (F) in
private noncomputable def xSqAddOneDivisors : Finset F[X] := by
  classical exact (monicIrredsLe F 2).filter (· ∣ (X ^ 2 + 1 : F[X]))

private lemma mem_xSqAddOneDivisors {q : F[X]} :
    q ∈ xSqAddOneDivisors F ↔ q.Monic ∧ Irreducible q ∧ q.natDegree ≤ 2 ∧ q ∣ (X ^ 2 + 1) := by
  classical simp only [xSqAddOneDivisors, mem_filter, mem_monicIrredsLe, and_assoc]

private lemma ratMixedLSeries_one_right_eq_mul_noX2 (ψ₁ : MulChar F ℂ) (χ : AddChar F ℂ)
    (u v : F) :
    ratMixedLSeries ψ₁ 1 χ u v =
      monicLSeries (ratNoX2Weight ψ₁ χ u v) *
        ∏ q ∈ xSqAddOneDivisors F,
          (1 - PowerSeries.C (ratNoX2Weight ψ₁ χ u v q) * PowerSeries.X ^ q.natDegree) := by
  classical
  set S := xSqAddOneDivisors F
  have hS_pos : ∀ q ∈ S, 0 < q.natDegree := fun q hq ↦
    natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible (mem_xSqAddOneDivisors.mp hq).2.1)
  have hL_rel : monicLSeries (ratNoX2Weight ψ₁ χ u v) =
      ratMixedLSeries ψ₁ 1 χ u v *
        ∏ q ∈ S, twistedEulerFactor q.natDegree (ratNoX2Weight ψ₁ χ u v q) := by
    rw [monicLSeries_eq_seqZeta (ratNoX2Weight_one ψ₁ χ u v)
        (fun _ _ h₁ h₂ ↦ ratNoX2Weight_mul ψ₁ χ u v h₁ h₂),
      ratMixedLSeries_eq_seqZeta,
      show (∏ q ∈ S, twistedEulerFactor q.natDegree (ratNoX2Weight ψ₁ χ u v q)) =
          PowerSeries.seqZeta (fun n ↦ ∑ q ∈ S,
            if q.natDegree ∣ n then
              (q.natDegree : ℂ) * (ratNoX2Weight ψ₁ χ u v q) ^ (n / q.natDegree) else 0) by
        rw [PowerSeries.seqZeta_sum]
        exact prod_congr rfl fun q hq ↦ twistedEulerFactor_eq_seqZeta (hS_pos q hq) _,
      ← PowerSeries.seqZeta_add_apply]
    refine PowerSeries.seqZeta_congr fun n hn0 ↦ ?_
    have hn : 0 < n := Nat.pos_of_ne_zero hn0
    rw [monicTraceSum_def, monicTraceSum_def,
      ← sum_filter_add_sum_filter_not (monicIrredsLe F n) (· ∣ (X ^ 2 + 1 : F[X])), add_comm]
    congr 1
    · calc (∑ q ∈ (monicIrredsLe F n).filter (fun q ↦ ¬ q ∣ (X ^ 2 + 1 : F[X])),
              if q.natDegree ∣ n then
                (q.natDegree : ℂ) * (ratNoX2Weight ψ₁ χ u v q) ^ (n / q.natDegree) else 0)
          = ∑ q ∈ (monicIrredsLe F n).filter (fun q ↦ ¬ q ∣ (X ^ 2 + 1 : F[X])),
              if q.natDegree ∣ n then
                (q.natDegree : ℂ) * (ratMixedWeight ψ₁ 1 χ u v q) ^ (n / q.natDegree) else 0 := by
            refine sum_congr rfl fun q hq ↦ ?_
            obtain ⟨hqm, hqi, _⟩ := mem_monicIrredsLe.mp (mem_filter.mp hq).1
            have hne0 : evalXSqAddOneNorm q ≠ 0 :=
              mt (evalXSqAddOneNorm_eq_zero_iff_dvd hqm hqi).mp (mem_filter.mp hq).2
            rw [ratMixedWeight_eq_noX2_mul, inv_one, mul_one,
              MulChar.one_apply (isUnit_iff_ne_zero.mpr hne0), mul_one]
        _ = ∑ q ∈ monicIrredsLe F n,
              if q.natDegree ∣ n then
                (q.natDegree : ℂ) * (ratMixedWeight ψ₁ 1 χ u v q) ^ (n / q.natDegree) else 0 := by
            refine sum_subset (fun q hq ↦ (mem_filter.mp hq).1) fun q hq hqnot ↦ ?_
            obtain ⟨hqm, hqi, _⟩ := mem_monicIrredsLe.mp hq
            have hdvd : q ∣ X ^ 2 + 1 := by by_contra hnd; exact hqnot (mem_filter.mpr ⟨hq, hnd⟩)
            have h0 := ratMixedWeight_of_dvd_X_sq_add_one ψ₁ 1 χ u v hqm hqi hdvd
            split_ifs with hd
            · have hpos : 0 < n / q.natDegree :=
                Nat.div_pos (Nat.le_of_dvd hn hd) (natDegree_pos_iff_degree_pos.mpr
                  (degree_pos_of_irreducible hqi))
              rw [h0, zero_pow hpos.ne', mul_zero]
            · rfl
    · refine sum_subset (fun q hq ↦ ?_) (fun q hq hqnot ↦ ?_)
      · obtain ⟨hq_ir, hdvd⟩ := mem_filter.mp hq; obtain ⟨hqm, hqi, _⟩ := mem_monicIrredsLe.mp hq_ir
        exact mem_xSqAddOneDivisors.mpr ⟨hqm, hqi,
          (natDegree_le_of_dvd hdvd monic_X_sq_add_one.ne_zero).trans_eq natDegree_X_sq_add_one,
          hdvd⟩
      · obtain ⟨hqm, hqi, _, hdvd⟩ := mem_xSqAddOneDivisors.mp hq
        have hnd : ¬ q.natDegree ∣ n := fun hdiv ↦ hqnot <|
          mem_filter.mpr ⟨mem_monicIrredsLe.mpr ⟨hqm, hqi, Nat.le_of_dvd hn hdiv⟩, hdvd⟩
        simp [hnd]
  rw [hL_rel, mul_assoc, ← prod_mul_distrib,
    prod_eq_one fun q hq ↦ twistedEulerFactor_mul_one_sub (hS_pos q hq) _, mul_one]

private lemma sum_natDegree_xSqAddOneDivisors_le :
    (∑ q ∈ xSqAddOneDivisors F, q.natDegree) ≤ if ringChar F = 2 then 1 else 2 := by
  classical
  by_cases hc2 : ringChar F = 2
  · simp only [hc2, ↓reduceIte]
    have _ : CharP F 2 := hc2 ▸ ringChar.charP F
    have h20 : (2 : F[X]) = 0 := by
      rw [← map_ofNat C 2, show (2 : F) = 0 from CharP.cast_eq_zero F 2, map_zero]
    have hsq : (X ^ 2 + 1 : F[X]) = (X + C 1) ^ 2 := by
      rw [map_one]; linear_combination -X * h20
    have hsub : xSqAddOneDivisors F ⊆ {X + C 1} := fun q hq ↦ by
      obtain ⟨hqm, hqi, _, hdvd⟩ := mem_xSqAddOneDivisors.mp hq
      rw [hsq] at hdvd; rw [mem_singleton]
      exact eq_of_monic_of_associated hqm (monic_X_add_C (1 : F))
        (hqi.associated_of_dvd (irreducible_of_degree_eq_one (degree_X_add_C (1 : F)))
          (hqi.prime.dvd_of_dvd_pow hdvd))
    exact (sum_le_sum_of_subset hsub).trans_eq (by simp)
  · simp only [hc2, ↓reduceIte]
    have hprod_dvd : (∏ q ∈ xSqAddOneDivisors F, q) ∣ (X ^ 2 + 1 : F[X]) := by
      refine Finset.prod_dvd_of_coprime (fun q₁ hq₁ q₂ hq₂ hne ↦ ?_)
        (fun q hq ↦ (mem_xSqAddOneDivisors.mp hq).2.2.2)
      obtain ⟨hq₁m, hq₁i, _, _⟩ := mem_xSqAddOneDivisors.mp hq₁
      obtain ⟨hq₂m, hq₂i, _, _⟩ := mem_xSqAddOneDivisors.mp hq₂
      exact hq₁i.prime.coprime_iff_not_dvd.mpr fun hd ↦
        hne (eq_of_monic_of_associated hq₁m hq₂m (hq₁i.associated_of_dvd hq₂i hd))
    rw [← natDegree_prod_of_monic _ (fun q ↦ q) fun q hq ↦ (mem_xSqAddOneDivisors.mp hq).1]
    exact (natDegree_le_of_dvd hprod_dvd monic_X_sq_add_one.ne_zero).trans_eq natDegree_X_sq_add_one

/-- **Polynomiality of `ratMixedLSeries`**: whenever $\psi_2 \ne 1$, or $\psi_1 \ne 1$ with
either $u = v = 0$ or $\chi \ne 1$, the $n$-th coefficient vanishes above the exact degree bound
(`4` general, `3` when $\mathrm{char}(F) = 2$ or $u = 0$ or $v = 0$, `2` when
$(\mathrm{char}(F) = 2 \land (u = 0 \lor v = 0))$ or $u = v = 0$, and `1` when
$\mathrm{char}(F) = 2 \land u = v = 0$). -/
theorem coeff_ratMixedLSeries_eq_zero {ψ₁ ψ₂ : MulChar F ℂ} {χ : AddChar F ℂ} {u v : F}
    (hchar : ψ₂ ≠ 1 ∨ (ψ₁ ≠ 1 ∧ ((u = 0 ∧ v = 0) ∨ χ ≠ 1))) {n : ℕ}
    (hn : 5 ≤ n ∨ (4 ≤ n ∧ (ringChar F = 2 ∨ u = 0 ∨ v = 0)) ∨
      (3 ≤ n ∧ ((ringChar F = 2 ∧ (u = 0 ∨ v = 0)) ∨ (u = 0 ∧ v = 0))) ∨
      (2 ≤ n ∧ ringChar F = 2 ∧ u = 0 ∧ v = 0)) :
    PowerSeries.coeff n (ratMixedLSeries ψ₁ ψ₂ χ u v) = 0 := by
  by_cases hψ₂ : ψ₂ ≠ 1
  · rcases hn with h5 | ⟨h4, hc2 | hu0 | hv0⟩ |
        ⟨h3, ⟨hc2, hu0 | hv0⟩ | ⟨hu0, hv0⟩⟩ | ⟨h2, hc2, hu0, hv0⟩
    · exact coeff_ratMixedLSeries_eq_zero_of_free_pair hψ₂ χ ⟨2, by omega⟩ ⟨3, by omega⟩
        (Fin.ne_of_val_ne (by norm_num)) ⟨1, rfl⟩ (by intro ⟨k, hk⟩; dsimp at hk; omega)
        (by norm_num) (by norm_num) (Or.inr (by norm_num)) (Or.inr (by norm_num))
        (Or.inr (by dsimp; omega)) (Or.inr (by dsimp; omega))
    · exact coeff_ratMixedLSeries_eq_zero_of_char_two_free hψ₂ hc2 χ ⟨2, by omega⟩
        (by norm_num) (Or.inr (by norm_num)) (Or.inr (by dsimp; omega))
    · exact coeff_ratMixedLSeries_eq_zero_of_free_pair hψ₂ χ ⟨2, by omega⟩ ⟨3, by omega⟩
        (Fin.ne_of_val_ne (by norm_num)) ⟨1, rfl⟩ (by intro ⟨k, hk⟩; dsimp at hk; omega)
        (by norm_num) (by norm_num) (Or.inr (by norm_num)) (Or.inr (by norm_num))
        (Or.inl hu0) (Or.inl hu0)
    · exact coeff_ratMixedLSeries_eq_zero_of_free_pair hψ₂ χ ⟨2, by omega⟩ ⟨1, by omega⟩
        (Fin.ne_of_val_ne (by norm_num)) ⟨1, rfl⟩ (by intro ⟨k, hk⟩; dsimp at hk; omega)
        (by norm_num) (by norm_num) (Or.inl hv0) (Or.inl hv0) (Or.inr (by dsimp; omega))
        (Or.inr (by dsimp; omega))
    · exact coeff_ratMixedLSeries_eq_zero_of_char_two_free hψ₂ hc2 χ ⟨2, by omega⟩
        (by norm_num) (Or.inr (by norm_num)) (Or.inl hu0)
    · exact coeff_ratMixedLSeries_eq_zero_of_char_two_free hψ₂ hc2 χ ⟨1, by omega⟩
        (by norm_num) (Or.inl hv0) (Or.inr (by dsimp; omega))
    · exact coeff_ratMixedLSeries_eq_zero_of_free_pair hψ₂ χ ⟨2, by omega⟩ ⟨1, by omega⟩
        (Fin.ne_of_val_ne (by norm_num)) ⟨1, rfl⟩ (by intro ⟨k, hk⟩; dsimp at hk; omega)
        (by norm_num) (by norm_num) (Or.inl hv0) (Or.inl hv0) (Or.inl hu0) (Or.inl hu0)
    · exact coeff_ratMixedLSeries_eq_zero_of_char_two_free hψ₂ hc2 χ ⟨1, by omega⟩
        (by norm_num) (Or.inl hv0) (Or.inl hu0)
  · push Not at hψ₂; subst hψ₂
    obtain ⟨hψ₁, hχ⟩ := hchar.resolve_left (not_not.mpr rfl)
    classical
    rw [ratMixedLSeries_one_right_eq_mul_noX2]
    set P : ℂ[X] :=
      ∏ q ∈ xSqAddOneDivisors F, (1 - C (ratNoX2Weight ψ₁ χ u v q) * X ^ q.natDegree)
    have hP_coe : ((P : ℂ[X]) : PowerSeries ℂ) =
        ∏ q ∈ xSqAddOneDivisors F,
          (1 - PowerSeries.C (ratNoX2Weight ψ₁ χ u v q) * PowerSeries.X ^ q.natDegree) := by
      change coeToPowerSeries.ringHom P = _
      simp [P, map_prod, map_sub, map_one, map_mul, map_pow, coe_C, coe_X]
    have hP_deg : P.natDegree ≤ if ringChar F = 2 then 1 else 2 :=
      (natDegree_prod_le _ _).trans ((sum_le_sum fun q _ ↦
        (natDegree_sub_le _ _).trans (max_le (by simp) (natDegree_C_mul_X_pow_le _ _))).trans
        sum_natDegree_xSqAddOneDivisors_le)
    rw [← hP_coe, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k l ↦ PowerSeries.coeff k (monicLSeries (ratNoX2Weight ψ₁ χ u v)) *
        PowerSeries.coeff l (P : PowerSeries ℂ))]
    refine sum_eq_zero fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [coeff_coe]
    by_cases hgt : (if ringChar F = 2 then 1 else 2) < n - k
    · rw [coeff_eq_zero_of_natDegree_lt (hP_deg.trans_lt hgt), mul_zero]
    · have hk_ge : n - (if ringChar F = 2 then 1 else 2) ≤ k := by omega
      have hcond : 3 ≤ k ∨ (2 ≤ k ∧ (v = 0 ∨ u = 0)) ∨ (1 ≤ k ∧ u = 0 ∧ v = 0) := by
        split_ifs at hk_ge with hc2
        · rcases hn with h5 | ⟨h4, _ | hu0 | hv0⟩ |
              ⟨h3, ⟨_, hu0 | hv0⟩ | ⟨hu0, hv0⟩⟩ | ⟨h2, _, hu0, hv0⟩
          · exact Or.inl (by omega)
          · exact Or.inl (by omega)
          · exact Or.inl (by omega)
          · exact Or.inl (by omega)
          · exact Or.inr (Or.inl ⟨by omega, Or.inr hu0⟩)
          · exact Or.inr (Or.inl ⟨by omega, Or.inl hv0⟩)
          · exact Or.inr (Or.inr ⟨by omega, hu0, hv0⟩)
          · exact Or.inr (Or.inr ⟨by omega, hu0, hv0⟩)
        · rcases hn with h5 | ⟨h4, hc2' | hu0 | hv0⟩ |
              ⟨h3, ⟨hc2', _⟩ | ⟨hu0, hv0⟩⟩ | ⟨_, hc2', _, _⟩
          · exact Or.inl (by omega)
          · exact absurd hc2' hc2
          · exact Or.inr (Or.inl ⟨by omega, Or.inr hu0⟩)
          · exact Or.inr (Or.inl ⟨by omega, Or.inl hv0⟩)
          · exact absurd hc2' hc2
          · exact Or.inr (Or.inr ⟨by omega, hu0, hv0⟩)
          · exact absurd hc2' hc2
      rw [coeff_monicLSeries_ratNoX2Weight_eq_zero hψ₁ hχ hcond, zero_mul]

/-- Truncated mixed rational character $L$-polynomial in $\mathbb{C}[X]$ up to degree `degBound`. -/
noncomputable def ratMixedLPoly (ψ₁ ψ₂ : MulChar F ℂ) (χ : AddChar F ℂ) (u v : F)
    (degBound : ℕ) : ℂ[X] :=
  ∑ i ∈ range (degBound + 1), monomial i (PowerSeries.coeff i (ratMixedLSeries ψ₁ ψ₂ χ u v))

lemma ratMixedLPoly_def (ψ₁ ψ₂ : MulChar F ℂ) (χ : AddChar F ℂ) (u v : F) (degBound : ℕ) :
    ratMixedLPoly ψ₁ ψ₂ χ u v degBound =
      ∑ i ∈ range (degBound + 1), monomial i (PowerSeries.coeff i (ratMixedLSeries ψ₁ ψ₂ χ u v)) :=
  rfl

@[simp, grind =]
theorem coeff_ratMixedLPoly (ψ₁ ψ₂ : MulChar F ℂ) (χ : AddChar F ℂ) (u v : F) (degBound k : ℕ) :
    (ratMixedLPoly ψ₁ ψ₂ χ u v degBound).coeff k =
      if k ≤ degBound then PowerSeries.coeff k (ratMixedLSeries ψ₁ ψ₂ χ u v) else 0 := by
  simp only [ratMixedLPoly_def, finsetSum_coeff, coeff_monomial_apply, sum_ite_eq, mem_range,
    Nat.lt_succ_iff]

/-- Degree bound `(ratMixedLPoly ψ₁ ψ₂ χ u v degBound).natDegree ≤ degBound`. -/
theorem natDegree_ratMixedLPoly_le (ψ₁ ψ₂ : MulChar F ℂ) (χ : AddChar F ℂ) (u v : F)
    (degBound : ℕ) : (ratMixedLPoly ψ₁ ψ₂ χ u v degBound).natDegree ≤ degBound :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ hk ↦ by rw [coeff_ratMixedLPoly]; simp [not_le.mpr hk]

theorem coeff_zero_ratMixedLPoly (ψ₁ ψ₂ : MulChar F ℂ) (χ : AddChar F ℂ) (u v : F) (degBound : ℕ) :
    (ratMixedLPoly ψ₁ ψ₂ χ u v degBound).coeff 0 = 1 := by
  rw [coeff_ratMixedLPoly]; simp

/-- When `1 ≤ degBound`, `[X^1] ratMixedLPoly` equals the punctured mixed rational character sum. -/
theorem coeff_one_ratMixedLPoly [DecidableEq F] (ψ₁ ψ₂ : MulChar F ℂ) (χ : AddChar F ℂ) (u v : F)
    {degBound : ℕ} (hd : 1 ≤ degBound) :
    (ratMixedLPoly ψ₁ ψ₂ χ u v degBound).coeff 1 =
      ∑ x ∈ univ.erase (0 : F), (χ (u * x + v * x⁻¹) : ℂ) * ψ₁ x * ψ₂ (x + x⁻¹) := by
  rw [coeff_ratMixedLPoly, ite_eq_left hd, coeff_one_ratMixedLSeries]

/-- If all coefficients of `ratMixedLSeries` strictly above `degBound` vanish, then
`ratMixedLPoly ... degBound` coerces in $\mathbb{C}\llbracket X \rrbracket$ to the full
`ratMixedLSeries`. -/
theorem coe_ratMixedLPoly_eq_of_forall_coeff_eq_zero (ψ₁ ψ₂ : MulChar F ℂ) (χ : AddChar F ℂ)
    (u v : F) (degBound : ℕ)
    (hvan : ∀ n, degBound < n → PowerSeries.coeff n (ratMixedLSeries ψ₁ ψ₂ χ u v) = 0) :
    ((ratMixedLPoly ψ₁ ψ₂ χ u v degBound : ℂ[X]) : PowerSeries ℂ) =
      ratMixedLSeries ψ₁ ψ₂ χ u v := by
  ext n; rw [coeff_coe, coeff_ratMixedLPoly]
  split_ifs with hle
  · rfl
  · exact (hvan n (not_le.mp hle)).symm

end RatMixedLSeries

end ExponentialSum
