module

public import PaperLib.Combinatorics.Riordan.Basic
public import PaperLib.RingTheory.PowerSeries.Aerated
public import PaperLib.RingTheory.PowerSeries.NthRoot

import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Multiple, Double, and Triple Riordan Arrays

This module develops $k$-multiple Riordan arrays `(g; f₀, ..., f_{k-1})` over a commutative ring
`R` (`k ≥ 1`), specializing to double (`k = 2`) and triple (`k = 3`) arrays under standard Lean
axioms.

## Main declarations

- Carriers: `Combinatorics.MultipleRiordanArray`, `DoubleRiordanArray`, `TripleRiordanArray`,
  `DoubleRiordanArray.{mk₂, ext₂, isEven_g, isOdd_f}`, `TripleRiordanArray.{mk₃, ext₃}`.
- Contractions, products, and matrices: `MultipleRiordanArray.{contractG, contractF, prodF,
  contractProdF, prefixProdF, colGen, entry, toMatrix, leadPrincipal, isLowerTriangular_toMatrix,
  entry_diag, isUnit_entry_diag, toMatrix_injective}`.
- FTMRA & FTDRA: `MultipleRiordanArray.{ltMulVec_toMatrix_of_isModSupported, ltMulVec_toMatrix,
  ltMulVec_toMatrix_of_isSupportedOnDvd, exists_root_prodF}`,
  `DoubleRiordanArray.{ltMulVec_toMatrix_even, h_mul_mk_ltMulVec_toMatrix_odd, sqrtRatio,
  sqrtRatio_sq_mul, mk_ltMulVec_toMatrix_odd_of_isUnit_coeff_one}`.

## References

* Shakuan Frankson, *Finding an Isomorphism between the Riordan Group and a Subgroup of the
  Double Riordan Group*, arXiv:2410.10709 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Combinatorics

open scoped PowerSeries
open PowerSeries (coeff constantCoeff shift expand slice contract subst HasSubst
  IsSupportedOnDvd IsModSupported posNthRoot isUnit_iff_constantCoeff isUnit_shift_iff
  isUnit_contract_iff coeff_zero_eq_constantCoeff_apply coeff_X_pow_mul'
  X_mul_shift_of_constantCoeff_zero shift_X_mul isModSupported_zero_mod_iff
  isModSupported_two_zero_iff_isEven isModSupported_two_one_iff_isOdd
  isOdd_iff_constantCoeff_zero_and_isSupportedOnDvd_two_shift coeff_contract
  constantCoeff_contract coeff_shift expand_X constantCoeff_X constantCoeff_C coeff_succ_X_mul
  coeff_mul coeff_expand_mul coeff_slice slice_X_pow_mul isSupportedOnDvd_expand posNthRoot_pow
  constantCoeff_posNthRoot coeff_X coeff_X_pow isOdd_X isEven_one isEven_X_pow)

/-! ### 1. Multiple, Double, and Triple Riordan Array Carriers -/

/-- A $k$-multiple Riordan array `(g; f₀, ..., f_{k-1})` over a commutative ring `R` (`k ≥ 1`),
where `g` is supported on multiples of `k` with `g(0) ∈ Rˣ`, and each `f i` satisfies
`(f i)(0) = 0`, `shift (f i)` supported on multiples of `k`, and `[X¹](f i) ∈ Rˣ`. -/
@[ext]
structure MultipleRiordanArray (R : Type*) [CommRing R] (k : ℕ) [NeZero k] where
  /-- Leading column generating series `g`, supported on multiples of `k`. -/
  g : R⟦X⟧
  /-- Indexed family of `k` multiplier generating series `f 0, ..., f (k - 1)`. -/
  f : Fin k → R⟦X⟧
  /-- Invertibility of the constant coefficient `g(0)` in `R`. -/
  isUnit_constantCoeff_g : IsUnit (constantCoeff g)
  /-- Support of `g` on degrees divisible by `k`. -/
  isSupportedOnDvd_g : IsSupportedOnDvd k g
  /-- Vanishing of the constant coefficient `(f i)(0)` for every `i : Fin k`. -/
  constantCoeff_f : ∀ i : Fin k, constantCoeff (f i) = 0
  /-- Support of `PowerSeries.shift (f i)` on degrees divisible by `k` for every `i : Fin k`. -/
  isSupportedOnDvd_shift_f : ∀ i : Fin k, IsSupportedOnDvd k (shift (f i))
  /-- Invertibility of the linear coefficient `[X¹](f i)` in `R` for every `i : Fin k`. -/
  isUnit_coeff_one_f : ∀ i : Fin k, IsUnit (coeff 1 (f i))

/-- A double Riordan array `(g; f₀, f₁)` over `R` (`k = 2`), with `g` even and `f₀, f₁` odd. -/
abbrev DoubleRiordanArray (R : Type*) [CommRing R] := MultipleRiordanArray R 2

/-- A triple Riordan array `(g; f₀, f₁, f₂)` over `R` (`k = 3`). -/
abbrev TripleRiordanArray (R : Type*) [CommRing R] := MultipleRiordanArray R 3

namespace DoubleRiordanArray

variable {R : Type*} [CommRing R]

section Mk2

variable (g f₁ f₂ : R⟦X⟧) (hg₀ : IsUnit (constantCoeff g)) (hge : g.IsEven)
  (hf₁o : f₁.IsOdd) (hf₁₁ : IsUnit (coeff 1 f₁)) (hf₂o : f₂.IsOdd)
  (hf₂₁ : IsUnit (coeff 1 f₂))

/-- Construct a double Riordan array `(g; f₁, f₂)` from even `g` and odd `f₁, f₂`. -/
def mk₂ : DoubleRiordanArray R where
  g := g; f := ![f₁, f₂]; isUnit_constantCoeff_g := hg₀
  isSupportedOnDvd_g :=
    (isModSupported_zero_mod_iff 2 g).mp ((isModSupported_two_zero_iff_isEven g).mpr hge)
  constantCoeff_f i := by
    fin_cases i <;> [exact hf₁o.constantCoeff_eq_zero; exact hf₂o.constantCoeff_eq_zero]
  isSupportedOnDvd_shift_f i := by
    fin_cases i
    · exact ((isOdd_iff_constantCoeff_zero_and_isSupportedOnDvd_two_shift f₁).mp hf₁o).2
    · exact ((isOdd_iff_constantCoeff_zero_and_isSupportedOnDvd_two_shift f₂).mp hf₂o).2
  isUnit_coeff_one_f i := by fin_cases i <;> assumption

/-- Leading column series of `DoubleRiordanArray.mk₂`. -/
@[simp] theorem mk₂_g : (mk₂ g f₁ f₂ hg₀ hge hf₁o hf₁₁ hf₂o hf₂₁).g = g := by rfl

/-- First multiplier series of `DoubleRiordanArray.mk₂`. -/
@[simp] theorem mk₂_f_zero : (mk₂ g f₁ f₂ hg₀ hge hf₁o hf₁₁ hf₂o hf₂₁).f 0 = f₁ := by rfl

/-- Second multiplier series of `DoubleRiordanArray.mk₂`. -/
@[simp] theorem mk₂_f_one : (mk₂ g f₁ f₂ hg₀ hge hf₁o hf₁₁ hf₂o hf₂₁).f 1 = f₂ := by rfl

end Mk2

/-- Extensionality for double Riordan arrays in terms of `g`, `f 0`, and `f 1`. -/
theorem ext₂ {D₁ D₂ : DoubleRiordanArray R} (hg : D₁.g = D₂.g) (hf₀ : D₁.f 0 = D₂.f 0)
    (hf₁ : D₁.f 1 = D₂.f 1) : D₁ = D₂ := by
  refine MultipleRiordanArray.ext hg ?_; funext i; fin_cases i <;> assumption

/-- The leading column series `D.g` of a double Riordan array is even. -/
theorem isEven_g (D : DoubleRiordanArray R) : D.g.IsEven := (isModSupported_two_zero_iff_isEven
  D.g).mp ((isModSupported_zero_mod_iff 2 D.g).mpr D.isSupportedOnDvd_g)

/-- Each multiplier series `D.f i` (`i : Fin 2`) of a double Riordan array is odd. -/
theorem isOdd_f (D : DoubleRiordanArray R) (i : Fin 2) : (D.f i).IsOdd :=
  (isOdd_iff_constantCoeff_zero_and_isSupportedOnDvd_two_shift (D.f i)).mpr
    ⟨D.constantCoeff_f i, D.isSupportedOnDvd_shift_f i⟩

end DoubleRiordanArray

namespace TripleRiordanArray

variable {R : Type*} [CommRing R]

section Mk3

variable (g f₁ f₂ f₃ : R⟦X⟧) (hg₀ : IsUnit (constantCoeff g)) (hgs : IsSupportedOnDvd 3 g)
  (hf₁₀ : constantCoeff f₁ = 0) (hf₁s : IsSupportedOnDvd 3 (shift f₁))
  (hf₁₁ : IsUnit (coeff 1 f₁)) (hf₂₀ : constantCoeff f₂ = 0)
  (hf₂s : IsSupportedOnDvd 3 (shift f₂)) (hf₂₁ : IsUnit (coeff 1 f₂))
  (hf₃₀ : constantCoeff f₃ = 0) (hf₃s : IsSupportedOnDvd 3 (shift f₃))
  (hf₃₁ : IsUnit (coeff 1 f₃))

/-- Construct a triple Riordan array `(g; f₁, f₂, f₃)` from `3`-supported `g` and `3`-aerated
`f₁, f₂, f₃`. -/
def mk₃ : TripleRiordanArray R where
  g := g; f := ![f₁, f₂, f₃]; isUnit_constantCoeff_g := hg₀; isSupportedOnDvd_g := hgs
  constantCoeff_f i := by fin_cases i <;> assumption
  isSupportedOnDvd_shift_f i := by fin_cases i <;> assumption
  isUnit_coeff_one_f i := by fin_cases i <;> assumption

/-- Leading column series of `TripleRiordanArray.mk₃`. -/
@[simp] theorem mk₃_g :
    (mk₃ g f₁ f₂ f₃ hg₀ hgs hf₁₀ hf₁s hf₁₁ hf₂₀ hf₂s hf₂₁ hf₃₀ hf₃s hf₃₁).g = g := by rfl

/-- First multiplier series of `TripleRiordanArray.mk₃`. -/
@[simp] theorem mk₃_f_zero :
    (mk₃ g f₁ f₂ f₃ hg₀ hgs hf₁₀ hf₁s hf₁₁ hf₂₀ hf₂s hf₂₁ hf₃₀ hf₃s hf₃₁).f 0 = f₁ := by rfl

/-- Second multiplier series of `TripleRiordanArray.mk₃`. -/
@[simp] theorem mk₃_f_one :
    (mk₃ g f₁ f₂ f₃ hg₀ hgs hf₁₀ hf₁s hf₁₁ hf₂₀ hf₂s hf₂₁ hf₃₀ hf₃s hf₃₁).f 1 = f₂ := by rfl

/-- Third multiplier series of `TripleRiordanArray.mk₃`. -/
@[simp] theorem mk₃_f_two :
    (mk₃ g f₁ f₂ f₃ hg₀ hgs hf₁₀ hf₁s hf₁₁ hf₂₀ hf₂s hf₂₁ hf₃₀ hf₃s hf₃₁).f 2 = f₃ := by rfl

end Mk3

/-- Extensionality for triple Riordan arrays in terms of `g`, `f 0`, `f 1`, and `f 2`. -/
theorem ext₃ {D₁ D₂ : TripleRiordanArray R} (hg : D₁.g = D₂.g) (hf₀ : D₁.f 0 = D₂.f 0)
    (hf₁ : D₁.f 1 = D₂.f 1) (hf₂ : D₁.f 2 = D₂.f 2) : D₁ = D₂ := by
  refine MultipleRiordanArray.ext hg ?_; funext i; fin_cases i <;> assumption

end TripleRiordanArray

/-! ### 2. Contractions, Multiplier Product, and Prefix Products -/

namespace MultipleRiordanArray

private lemma prod_ite_lt_succ {k : ℕ} {M : Type*} [CommMonoid M] (g : Fin k → M) {r : ℕ}
    (hr : r < k) : (∏ i : Fin k, if (i : ℕ) < r + 1 then g i else 1) =
      (∏ i : Fin k, if (i : ℕ) < r then g i else 1) * g ⟨r, hr⟩ := by
  let ir : Fin k := ⟨r, hr⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ ir),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ ir),
    ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.lt_succ_self r) h),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl r)), one_mul, mul_comm (g ir)]
  exact congrArg (· * g ir) (Finset.prod_congr rfl fun i hi ↦ by
    have hne : i.val ≠ r := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
    simp [show i.val < r + 1 ↔ i.val < r by omega])

section Contractions

variable {R : Type*} [CommRing R] {k : ℕ} [NeZero k] (D : MultipleRiordanArray R k)

/-- The leading column series `D.g` of a multiple Riordan array is a unit in `R⟦X⟧`. -/
theorem isUnit_g : IsUnit D.g := isUnit_iff_constantCoeff.mpr D.isUnit_constantCoeff_g

/-- Each multiplier series `D.f i` has zero constant term and is therefore substitutable. -/
theorem hasSubst_f (i : Fin k) : HasSubst (D.f i) := .of_constantCoeff_zero' (D.constantCoeff_f i)

/-- The shifted multiplier series `PowerSeries.shift (D.f i)` is a unit in `R⟦X⟧`. -/
theorem isUnit_shift_f (i : Fin k) : IsUnit (shift (D.f i)) :=
  (isUnit_shift_iff (D.f i)).mpr (D.isUnit_coeff_one_f i)

/-- The `k`-contraction `PowerSeries.contract k D.g` of `D.g`. -/
noncomputable def contractG : R⟦X⟧ := contract k D.g

/-- Unfolding formula for `Combinatorics.MultipleRiordanArray.contractG`. -/
theorem contractG_def : D.contractG = contract k D.g := by rfl

/-- The `k`-contraction `PowerSeries.contract k (PowerSeries.shift (D.f i))`. -/
noncomputable def contractF (i : Fin k) : R⟦X⟧ := contract k (shift (D.f i))

/-- Unfolding formula for `Combinatorics.MultipleRiordanArray.contractF`. -/
theorem contractF_def (i : Fin k) : D.contractF i = contract k (shift (D.f i)) := by rfl

/-- Expanding `D.contractG` by `X ↦ X ^ k` recovers `D.g`. -/
theorem expand_contractG : expand k (NeZero.ne k) D.contractG = D.g :=
  PowerSeries.expand_contract_of_isSupportedOnDvd (NeZero.ne k) D.isSupportedOnDvd_g

/-- Multiplying the `k`-expansion of `D.contractF i` by `X` recovers `D.f i`. -/
theorem X_mul_expand_contractF (i : Fin k) :
    PowerSeries.X * expand k (NeZero.ne k) (D.contractF i) = D.f i :=
  (PowerSeries.eq_X_mul_expand_contract_shift (NeZero.ne k) (D.constantCoeff_f i)
    (D.isSupportedOnDvd_shift_f i)).symm

/-- `D.contractG` is a unit in `R⟦X⟧`. -/
theorem isUnit_contractG : IsUnit D.contractG := (isUnit_contract_iff k D.g).mpr D.isUnit_g

/-- Each `D.contractF i` is a unit in `R⟦X⟧`. -/
theorem isUnit_contractF (i : Fin k) : IsUnit (D.contractF i) :=
  (isUnit_contract_iff k (shift (D.f i))).mpr (D.isUnit_shift_f i)

/-- Coefficient evaluation for `D.contractG`. -/
@[simp, grind =] theorem coeff_contractG (n : ℕ) : coeff n D.contractG = coeff (k * n) D.g :=
  coeff_contract k D.g n

/-- Coefficient evaluation for `D.contractF i`. -/
@[simp, grind =] theorem coeff_contractF (i : Fin k) (n : ℕ) :
    coeff n (D.contractF i) = coeff (k * n + 1) (D.f i) := by
  rw [contractF_def, coeff_contract, coeff_shift]

/-- The constant coefficient of `D.contractG` equals `constantCoeff D.g`. -/
@[simp, grind =] theorem constantCoeff_contractG :
    constantCoeff D.contractG = constantCoeff D.g := constantCoeff_contract k D.g

/-- The constant coefficient of `D.contractF i` equals `[X¹](D.f i)`. -/
@[simp, grind =] theorem constantCoeff_contractF (i : Fin k) :
    constantCoeff (D.contractF i) = coeff 1 (D.f i) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_contractF, mul_zero, zero_add]

/-- The full multiplier product `∏ i : Fin k, D.f i` of a $k$-multiple Riordan array. -/
noncomputable def prodF : R⟦X⟧ := ∏ i : Fin k, D.f i

/-- Unfolding formula for `Combinatorics.MultipleRiordanArray.prodF`. -/
theorem prodF_def : D.prodF = ∏ i : Fin k, D.f i := by rfl

/-- The constant coefficient of `D.prodF` is `0`. -/
@[simp, grind =] theorem constantCoeff_prodF : constantCoeff D.prodF = 0 := by
  rw [prodF_def, map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ (0 : Fin k)) (D.constantCoeff_f 0)

/-- The multiplier product `D.prodF` has zero constant term, hence is substitutable. -/
theorem hasSubst_prodF : HasSubst D.prodF := .of_constantCoeff_zero' D.constantCoeff_prodF

/-- The contracted multiplier product `X * ∏ i : Fin k, D.contractF i`. -/
noncomputable def contractProdF : R⟦X⟧ := PowerSeries.X * ∏ i : Fin k, D.contractF i

/-- Unfolding formula for `Combinatorics.MultipleRiordanArray.contractProdF`. -/
theorem contractProdF_def : D.contractProdF = PowerSeries.X * ∏ i : Fin k, D.contractF i := by rfl

/-- Expanding `D.contractProdF` by `X ↦ X ^ k` yields `D.prodF`. -/
theorem expand_contractProdF : expand k (NeZero.ne k) D.contractProdF = D.prodF := by
  rw [contractProdF_def, map_mul, expand_X, map_prod,
    show (PowerSeries.X : R⟦X⟧) ^ k = ∏ _i : Fin k, (PowerSeries.X : R⟦X⟧) by simp,
    ← Finset.prod_mul_distrib, prodF_def]
  exact Finset.prod_congr rfl fun i _ ↦ D.X_mul_expand_contractF i

/-- The multiplier product `D.prodF` is supported on degrees divisible by `k`. -/
theorem isSupportedOnDvd_prodF : IsSupportedOnDvd k D.prodF := by
  rw [← D.expand_contractProdF]; exact isSupportedOnDvd_expand (NeZero.ne k) _

/-- The constant coefficient of `D.contractProdF` is `0`. -/
@[simp, grind =] theorem constantCoeff_contractProdF : constantCoeff D.contractProdF = 0 := by
  rw [contractProdF_def, map_mul, constantCoeff_X, zero_mul]

/-- The linear coefficient of `D.contractProdF` equals the product `∏ i, [X¹](D.f i)`. -/
@[simp] theorem coeff_one_contractProdF :
    coeff 1 D.contractProdF = ∏ i : Fin k, coeff 1 (D.f i) := by
  rw [contractProdF_def, coeff_succ_X_mul 0, coeff_zero_eq_constantCoeff_apply, map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ D.constantCoeff_contractF i

/-- The linear coefficient `[X¹](D.contractProdF)` is a unit in `R`. -/
theorem isUnit_coeff_one_contractProdF : IsUnit (coeff 1 D.contractProdF) := by
  rw [D.coeff_one_contractProdF]; exact IsUnit.prod_iff.mpr fun i _ ↦ D.isUnit_coeff_one_f i

/-- `D.contractProdF` is substitutable in `R⟦X⟧`. -/
theorem hasSubst_contractProdF : HasSubst D.contractProdF :=
  .of_constantCoeff_zero' D.constantCoeff_contractProdF

/-- The shifted contracted multiplier product `PowerSeries.shift D.contractProdF` is a unit. -/
theorem isUnit_shift_contractProdF : IsUnit (shift D.contractProdF) :=
  (isUnit_shift_iff D.contractProdF).mpr D.isUnit_coeff_one_contractProdF

/-- The prefix multiplier product `∏ i < r, D.f i` (with factors past `k - 1` set to `1`). -/
noncomputable def prefixProdF (r : ℕ) : R⟦X⟧ :=
  ∏ i : Fin k, if (i : ℕ) < r then D.f i else 1

/-- Unfolding formula for `Combinatorics.MultipleRiordanArray.prefixProdF`. -/
theorem prefixProdF_def (r : ℕ) :
    D.prefixProdF r = ∏ i : Fin k, if (i : ℕ) < r then D.f i else 1 := by rfl

/-- At `r = 0`, the prefix multiplier product is `1`. -/
@[simp] theorem prefixProdF_zero : D.prefixProdF 0 = 1 := by
  rw [prefixProdF_def]
  exact Finset.prod_eq_one fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_lt_zero i.val)

/-- Inductive step: for `r < k`, `D.prefixProdF (r + 1) = D.prefixProdF r * D.f ⟨r, hr⟩`. -/
theorem prefixProdF_succ {r : ℕ} (hr : r < k) :
    D.prefixProdF (r + 1) = D.prefixProdF r * D.f ⟨r, hr⟩ := by
  rw [prefixProdF_def, prefixProdF_def]; exact prod_ite_lt_succ D.f hr

/-- At `r = k`, the prefix multiplier product equals the full product `D.prodF`. -/
@[simp] theorem prefixProdF_k : D.prefixProdF k = D.prodF := by
  rw [prefixProdF_def, prodF_def]
  exact Finset.prod_congr rfl fun i _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd i.isLt h

/-- For every positive `r > 0`, `D.prefixProdF r` has zero constant coefficient. -/
theorem constantCoeff_prefixProdF_eq_zero {r : ℕ} (hr : 0 < r) :
    constantCoeff (D.prefixProdF r) = 0 := by
  rw [prefixProdF_def, map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ (0 : Fin k)) (by
    rw [Fin.coe_ofNat_eq_mod, Nat.zero_mod, ite_eq_left_iff.mpr (by omega), D.constantCoeff_f 0])

/-- For `r ≤ k`, `X ^ r` divides `D.prefixProdF r` in `R⟦X⟧`. -/
theorem X_pow_dvd_prefixProdF {r : ℕ} (hr : r ≤ k) : PowerSeries.X ^ r ∣ D.prefixProdF r := by
  induction r with
  | zero => rw [pow_zero, prefixProdF_zero]
  | succ r ih =>
    rw [prefixProdF_succ D hr, pow_succ]
    exact mul_dvd_mul (ih (Nat.le_of_lt hr))
      (PowerSeries.X_dvd_iff.mpr (D.constantCoeff_f ⟨r, hr⟩))

private lemma prefixProdF_eq_X_pow_mul_shift {r : ℕ} (hr : r ≤ k) :
    D.prefixProdF r = PowerSeries.X ^ r *
      ∏ i : Fin k, if (i : ℕ) < r then shift (D.f i) else 1 := by
  induction r with
  | zero => simp [prefixProdF_zero]
  | succ r ih =>
    rw [prefixProdF_succ D hr, ih (Nat.le_of_lt hr),
      prod_ite_lt_succ (fun i ↦ shift (D.f i)) hr, pow_succ]
    conv_lhs => rw [← X_mul_shift_of_constantCoeff_zero (D.constantCoeff_f ⟨r, hr⟩)]
    ring

end Contractions

/-- For a double Riordan array, `D.prodF = D.f 0 * D.f 1`. -/
theorem prodF_double_eq {R : Type*} [CommRing R] (D : DoubleRiordanArray R) :
    D.prodF = D.f 0 * D.f 1 := by rw [prodF_def, Fin.prod_univ_two]

/-! ### 3. Column Generating Series, Matrix Representation, and Injectivity -/

section MatrixRep

variable {R : Type*} [CommRing R] {k : ℕ} [NeZero k] (D : MultipleRiordanArray R k)

/-- The `m`-th column generating series `D.g * D.prefixProdF (m % k) * D.prodF ^ (m / k)`. -/
noncomputable def colGen (m : ℕ) : R⟦X⟧ := D.g * D.prefixProdF (m % k) * D.prodF ^ (m / k)

/-- Unfolding formula for `Combinatorics.MultipleRiordanArray.colGen`. -/
theorem colGen_def (m : ℕ) :
    D.colGen m = D.g * D.prefixProdF (m % k) * D.prodF ^ (m / k) := by rfl

/-- Column `0` of `D` has generating series `D.g`. -/
@[simp] theorem colGen_zero : D.colGen 0 = D.g := by simp [colGen_def]

/-- Column generating series in arithmetic progression `m = k * q + r` with `r < k`. -/
theorem colGen_mul_add (q : ℕ) {r : ℕ} (hr : r < k) :
    D.colGen (k * q + r) = D.g * D.prefixProdF r * D.prodF ^ q := by
  rw [colGen_def, Nat.mul_add_mod, Nat.mod_eq_of_lt hr,
    Nat.mul_add_div (NeZero.pos k), Nat.div_eq_of_lt hr, add_zero]

/-- Column `i.1` (`i : Fin k`) has generating series `D.g * D.prefixProdF i.1`. -/
theorem colGen_cast (i : Fin k) : D.colGen i.val = D.g * D.prefixProdF i.val := by
  simpa using D.colGen_mul_add 0 i.isLt

/-- Column `k` has generating series `D.g * D.prodF`. -/
theorem colGen_k : D.colGen k = D.g * D.prodF := by simpa using D.colGen_mul_add 1 (NeZero.pos k)

/-- The `(n, m)`-entry `[Xⁿ](D.colGen m)` of a $k$-multiple Riordan array `D`. -/
noncomputable def entry (n m : ℕ) : R := coeff n (D.colGen m)

/-- Unfolding formula for `Combinatorics.MultipleRiordanArray.entry`. -/
theorem entry_def (n m : ℕ) : D.entry n m = coeff n (D.colGen m) := by rfl

/-- The infinite `ℕ × ℕ` matrix representation `Matrix.of D.entry` of `D`. -/
noncomputable def toMatrix : Matrix ℕ ℕ R := Matrix.of D.entry

/-- Unfolding formula for `Combinatorics.MultipleRiordanArray.toMatrix`. -/
theorem toMatrix_def : D.toMatrix = Matrix.of D.entry := by rfl

/-- Entry evaluation for `Combinatorics.MultipleRiordanArray.toMatrix`. -/
@[simp, grind =] theorem toMatrix_apply (n m : ℕ) : D.toMatrix n m = D.entry n m := by rfl

/-- The `(n + 1) × (n + 1)` leading principal submatrix of a $k$-multiple Riordan array `D`. -/
noncomputable def leadPrincipal (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  D.toMatrix.leadPrincipal n

/-- Unfolding formula for `Combinatorics.MultipleRiordanArray.leadPrincipal`. -/
theorem leadPrincipal_def (n : ℕ) : D.leadPrincipal n = D.toMatrix.leadPrincipal n := by rfl

/-- Entry evaluation for `Combinatorics.MultipleRiordanArray.leadPrincipal`. -/
@[simp, grind =] theorem leadPrincipal_apply (n : ℕ) (i j : Fin (n + 1)) :
    D.leadPrincipal n i j = D.entry i.val j.val := by rfl

private lemma colGen_eq_X_pow_mul (m : ℕ) :
    D.colGen m = PowerSeries.X ^ m *
      (D.g * (∏ i : Fin k, if (i : ℕ) < m % k then shift (D.f i) else 1) *
        (∏ i : Fin k, shift (D.f i)) ^ (m / k)) := by
  have hrem := D.prefixProdF_eq_X_pow_mul_shift (Nat.le_of_lt (Nat.mod_lt m (NeZero.pos k)))
  have hfull : D.prodF = PowerSeries.X ^ k * ∏ i : Fin k, shift (D.f i) := by
    simpa [D.prefixProdF_k] using D.prefixProdF_eq_X_pow_mul_shift le_rfl
  have hX : PowerSeries.X ^ (m % k) * (PowerSeries.X ^ k) ^ (m / k) =
      (PowerSeries.X ^ m : R⟦X⟧) := by rw [← pow_mul, ← pow_add, add_comm, Nat.div_add_mod]
  rw [colGen_def, hrem, hfull, mul_pow, ← hX]; ring

/-- Entries strictly above the main diagonal vanish: `D.entry n m = 0` whenever `n < m`. -/
theorem entry_eq_zero_of_lt {n m : ℕ} (h : n < m) : D.entry n m = 0 := by
  rw [entry_def, D.colGen_eq_X_pow_mul m, coeff_X_pow_mul',
    ite_eq_right_iff.mpr (fun hle ↦ absurd hle (not_le_of_gt h))]

/-- The infinite matrix `D.toMatrix` of a $k$-multiple Riordan array is lower triangular. -/
theorem isLowerTriangular_toMatrix : D.toMatrix.IsLowerTriangular :=
  fun _ _ hij ↦ D.entry_eq_zero_of_lt (OrderDual.toDual_lt_toDual.mp hij)

/-- Exact formula for the `m`-th diagonal entry of a $k$-multiple Riordan array `D`. -/
@[simp] theorem entry_diag (m : ℕ) :
    D.entry m m =
      constantCoeff D.g * (∏ i : Fin k, if (i : ℕ) < m % k then coeff 1 (D.f i) else 1) *
        (∏ i : Fin k, coeff 1 (D.f i)) ^ (m / k) := by
  rw [entry_def, D.colGen_eq_X_pow_mul m, coeff_X_pow_mul', ite_eq_left_iff.mpr (by omega),
    Nat.sub_self, coeff_zero_eq_constantCoeff_apply, map_mul, map_mul, map_prod, map_pow,
    map_prod]
  refine congrArg₂ (· * ·) (congrArg (constantCoeff D.g * ·) (Finset.prod_congr rfl fun i _ ↦ ?_))
    (congrArg (· ^ (m / k)) (Finset.prod_congr rfl fun i _ ↦ ?_))
  · split_ifs <;> simp [← coeff_zero_eq_constantCoeff_apply]
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_shift]

/-- Every diagonal entry of a $k$-multiple Riordan array is a unit in `R`. -/
theorem isUnit_entry_diag (m : ℕ) : IsUnit (D.entry m m) := by
  rw [D.entry_diag m]
  refine (D.isUnit_constantCoeff_g.mul (IsUnit.prod_iff.mpr fun i _ ↦ ?_)).mul
    ((IsUnit.prod_iff.mpr fun i _ ↦ D.isUnit_coeff_one_f i).pow _)
  split_ifs; exacts [D.isUnit_coeff_one_f i, isUnit_one]

private lemma colGen_succ_of_lt {r : ℕ} (hr : r < k) :
    D.colGen (r + 1) = D.g * D.prefixProdF r * D.f ⟨r, hr⟩ := by
  rcases Nat.lt_or_eq_of_le (by omega : r + 1 ≤ k) with hlt | heq
  · simpa [D.prefixProdF_succ hr, mul_assoc] using D.colGen_mul_add 0 hlt
  · rw [heq, D.colGen_k, ← D.prefixProdF_k, congrArg D.prefixProdF heq.symm,
      D.prefixProdF_succ hr, mul_assoc]

end MatrixRep

section DoubleColGen

variable {R : Type*} [CommRing R]

/-- Even-column generating series of a double Riordan array. -/
theorem colGen_double_even (D : DoubleRiordanArray R) (q : ℕ) :
    D.colGen (2 * q) = D.g * (D.f 0 * D.f 1) ^ q := by
  simpa [D.prodF_double_eq] using D.colGen_mul_add q (by decide : 0 < 2)

/-- Odd-column generating series of a double Riordan array. -/
theorem colGen_double_odd (D : DoubleRiordanArray R) (q : ℕ) :
    D.colGen (2 * q + 1) = D.g * D.f 0 * (D.f 0 * D.f 1) ^ q := by
  have h1 : D.prefixProdF 1 = D.f 0 := by simpa using D.prefixProdF_succ (by decide : 0 < 2)
  rw [D.colGen_mul_add q (by decide : 1 < 2), h1, D.prodF_double_eq]

private lemma X_pow_mul_left_cancel {r : ℕ} {a b : R⟦X⟧}
    (h : PowerSeries.X ^ r * a = PowerSeries.X ^ r * b) : a = b := by
  ext n; simpa [coeff_X_pow_mul'] using congrArg (coeff (n + r)) h

/-- A $k$-multiple Riordan array is uniquely determined by its infinite matrix representation. -/
theorem toMatrix_injective {k : ℕ} [NeZero k] :
    Function.Injective (MultipleRiordanArray.toMatrix (R := R) (k := k)) := by
  intro D₁ D₂ h
  have hcol : ∀ m : ℕ, D₁.colGen m = D₂.colGen m := fun m ↦ by
    ext n; simpa [toMatrix_apply, entry_def] using congrArg (fun M : Matrix ℕ ℕ R ↦ M n m) h
  have hg : D₁.g = D₂.g := by simpa using hcol 0
  have hf_lt : ∀ r : ℕ, (hr : r < k) → D₁.f ⟨r, hr⟩ = D₂.f ⟨r, hr⟩ := fun r ↦ by
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro hr
      have hpre : D₁.prefixProdF r = D₂.prefixProdF r := by
        rw [prefixProdF_def, prefixProdF_def]
        exact Finset.prod_congr rfl fun i _ ↦ by
          split_ifs with hir; exacts [by simpa using ih i.val hir i.isLt, rfl]
      let U := D₁.g * ∏ i : Fin k, if (i : ℕ) < r then shift (D₁.f i) else 1
      have hU : IsUnit U := D₁.isUnit_g.mul (IsUnit.prod_iff.mpr fun i _ ↦ by
        split_ifs; exacts [D₁.isUnit_shift_f i, isUnit_one])
      have hc := hcol (r + 1)
      rw [D₁.colGen_succ_of_lt hr, D₂.colGen_succ_of_lt hr, ← hg, ← hpre, show D₁.g *
        D₁.prefixProdF r = PowerSeries.X ^ r * U by
          rw [D₁.prefixProdF_eq_X_pow_mul_shift (Nat.le_of_lt hr)]; dsimp [U]; ring] at hc
      exact hU.mul_left_cancel (X_pow_mul_left_cancel (by simpa [mul_assoc] using hc))
  exact MultipleRiordanArray.ext hg (funext fun i ↦ hf_lt i.val i.isLt)

end DoubleColGen

/-! ### 4. Fundamental Theorem of Multiple and Double Riordan Arrays -/

section FTMRA

variable {R : Type*} [CommRing R] {k : ℕ} [NeZero k]

private lemma sum_X_pow_mul_expand_slice (A : R⟦X⟧) :
    (∑ r : Fin k, PowerSeries.X ^ r.val * expand k (NeZero.ne k) (slice k r.val A)) = A := by
  ext m; rw [map_sum, Finset.sum_eq_single ⟨m % k, Nat.mod_lt m (NeZero.pos k)⟩]
  · rw [coeff_X_pow_mul', ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.mod_le m k) h)]
    have hdiv := Nat.div_add_mod m k
    rw [show m - m % k = k * (m / k) by omega, coeff_expand_mul, coeff_slice, hdiv]
  · intro r _ hne; refine PowerSeries.isModSupported_iff.mp
      (PowerSeries.isModSupported_X_pow_mul_expand (NeZero.ne k) r.val (slice k r.val A)) m ?_
    rw [Nat.mod_eq_of_lt r.isLt]; exact fun heq ↦ hne (Fin.ext heq.symm)
  · intro hrm; exact False.elim (hrm (Finset.mem_univ _))

section FTMRAWithD

variable (D : MultipleRiordanArray R k)

private lemma ltMulVec_toMatrix_of_isModSupported_apply {r : ℕ} (hr : r < k) {A : R⟦X⟧}
    (hA : IsModSupported k r A) (n : ℕ) :
    D.toMatrix.ltMulVec (fun m ↦ coeff m A) n =
      coeff n (D.g * D.prefixProdF r * subst D.prodF (slice k r A)) := by
  let B := D.g * D.prefixProdF r; let S := slice k r A
  have hsub : ∀ p ≤ n, coeff p (subst D.prodF S) =
      ∑ q ∈ Finset.range (n + 1), coeff q S * coeff p (D.prodF ^ q) := fun p hp ↦ by
    rw [PowerSeries.coeff_subst_eq_sum_range S D.constantCoeff_prodF p]
    refine Finset.sum_subset (fun q hq ↦ Finset.mem_range.mpr
      (lt_of_lt_of_le (Finset.mem_range.mp hq) (Nat.succ_le_succ hp))) fun q _ hq2 ↦ ?_
    simp only [Finset.mem_range, not_lt] at hq2
    rw [PowerSeries.coeff_of_lt_order p (lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_of_succ_le hq2))
      (PowerSeries.le_order_pow_of_constantCoeff_eq_zero q D.constantCoeff_prodF)), smul_zero]
  have hrhs : coeff n (B * subst D.prodF S) =
      ∑ q ∈ Finset.range (n + 1), D.entry n (k * q + r) * coeff (k * q + r) A := by
    rw [coeff_mul, Finset.sum_congr rfl fun p hp ↦ congrArg (coeff p.1 B * ·)
      (hsub p.2 (by have := Finset.mem_antidiagonal.mp hp; omega))]
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [entry_def, D.colGen_mul_add q hr, ← show B = D.g * D.prefixProdF r from rfl,
      coeff_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [coeff_slice]; ring
  rw [hrhs, Matrix.ltMulVec_apply]
  have hS1 : ∑ q ∈ Finset.range (n + 1), D.entry n (k * q + r) * coeff (k * q + r) A =
      ∑ q ∈ (Finset.range (n + 1)).filter (fun q ↦ k * q + r < n + 1),
        D.entry n (k * q + r) * coeff (k * q + r) A :=
    Eq.symm (Finset.sum_subset (Finset.filter_subset _ _) fun q hq hq2 ↦ by
      simp only [Finset.mem_filter, not_and, not_lt] at hq2
      rw [D.entry_eq_zero_of_lt (by have := hq2 hq; omega), zero_mul])
  have hS2 : ∑ m ∈ Finset.range (n + 1), D.toMatrix n m * coeff m A =
      ∑ m ∈ (Finset.range (n + 1)).filter (fun m ↦ m % k = r), D.entry n m * coeff m A :=
    Eq.symm (Finset.sum_subset (Finset.filter_subset _ _) fun m hm hm2 ↦ by
      simp only [Finset.mem_filter, not_and] at hm2
      rw [PowerSeries.isModSupported_iff.mp hA m (by rw [Nat.mod_eq_of_lt hr]; exact hm2 hm),
        mul_zero])
  rw [hS1, hS2]; symm; refine Finset.sum_bij (fun q _ ↦ k * q + r) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro q hq; simp only [Finset.mem_filter, Finset.mem_range] at hq ⊢
    exact ⟨hq.2, by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]⟩
  · intro _ _ _ _ heq; exact mul_left_cancel₀ (NeZero.ne k) (Nat.add_right_cancel heq)
  · intro m hm; simp only [Finset.mem_filter, Finset.mem_range] at hm
    have hadd : k * (m / k) + r = m := by rw [← hm.2, Nat.div_add_mod]
    exact ⟨m / k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (lt_of_le_of_lt (Nat.div_le_self m k) hm.1), by rw [hadd]; exact hm.1⟩, hadd⟩

/-- Modular-slice Fundamental Theorem of Multiple Riordan Arrays (FTMRA): if `r < k` and `A`
is supported modulo `k` in residue class `r`, then `D.toMatrix.ltMulVec (fun m ↦ coeff m A)` is
the coefficient sequence of `D.g * D.prefixProdF r * (PowerSeries.slice k r A).subst D.prodF`.
-/
theorem ltMulVec_toMatrix_of_isModSupported {r : ℕ} (hr : r < k) {A : R⟦X⟧}
    (hA : IsModSupported k r A) :
    D.toMatrix.ltMulVec (fun m ↦ coeff m A) =
      fun n ↦ coeff n (D.g * D.prefixProdF r * subst D.prodF (slice k r A)) := by
  ext n; exact D.ltMulVec_toMatrix_of_isModSupported_apply hr hA n

/-- Generating-function form of `ltMulVec_toMatrix_of_isModSupported`. -/
theorem mk_ltMulVec_toMatrix_of_isModSupported {r : ℕ} (hr : r < k) {A : R⟦X⟧}
    (hA : IsModSupported k r A) :
    PowerSeries.mk (D.toMatrix.ltMulVec (fun m ↦ coeff m A)) =
      D.g * D.prefixProdF r * subst D.prodF (slice k r A) := by
  rw [D.ltMulVec_toMatrix_of_isModSupported hr hA]; ext n; simp

/-- Full Fundamental Theorem of Multiple Riordan Arrays (FTMRA): for any `A : R⟦X⟧`,
`D.toMatrix.ltMulVec (fun m ↦ coeff m A)` is the coefficient sequence of
`∑ r : Fin k, D.g * D.prefixProdF r.1 * (PowerSeries.slice k r.1 A).subst D.prodF`. -/
theorem ltMulVec_toMatrix (A : R⟦X⟧) :
    D.toMatrix.ltMulVec (fun m ↦ coeff m A) =
      fun n ↦ coeff n (∑ r : Fin k, D.g * D.prefixProdF r.val * subst D.prodF
          (slice k r.val A)) := by
  have hsum := sum_X_pow_mul_expand_slice (k := k) A
  ext n; rw [Matrix.ltMulVec_apply, map_sum,
    Finset.sum_congr rfl (fun m _ ↦ by rw [← hsum, map_sum, Finset.mul_sum]), Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hft := D.ltMulVec_toMatrix_of_isModSupported_apply r.isLt
    (PowerSeries.isModSupported_X_pow_mul_expand (NeZero.ne k) r.val (slice k r.val A)) n
  rw [Matrix.ltMulVec_apply] at hft; rw [hft, slice_X_pow_mul]

/-- Generating-function form of the full Fundamental Theorem of Multiple Riordan Arrays (FTMRA).
-/
theorem mk_ltMulVec_toMatrix (A : R⟦X⟧) :
    PowerSeries.mk (D.toMatrix.ltMulVec (fun m ↦ coeff m A)) =
      ∑ r : Fin k, D.g * D.prefixProdF r.val * subst D.prodF (slice k r.val A) := by
  rw [D.ltMulVec_toMatrix A]; ext n; simp

/-- Formal-root form of FTMRA in residue class `r < k`: if `h(0) = 0`, `h ^ k = D.prodF`, and
`A` is supported modulo `k` in residue class `r`, then
`h ^ r * mk (D.toMatrix.ltMulVec (fun m ↦ coeff m A)) = D.g * D.prefixProdF r * A.subst h`. -/
theorem pow_mul_mk_ltMulVec_toMatrix_of_isModSupported {r : ℕ} (hr : r < k) {h A : R⟦X⟧}
    (hh₀ : constantCoeff h = 0) (hhk : h ^ k = D.prodF) (hA : IsModSupported k r A) :
    h ^ r * PowerSeries.mk (D.toMatrix.ltMulVec (fun m ↦ coeff m A)) =
      D.g * D.prefixProdF r * subst h A := by
  have hs : HasSubst h := .of_constantCoeff_zero' hh₀
  have hsub : subst h A = h ^ r * subst D.prodF (slice k r A) := by
    conv_lhs => rw [hA.eq_X_pow_mul_expand_slice (NeZero.ne k) hr]
    rw [PowerSeries.subst_mul hs, PowerSeries.subst_pow hs, PowerSeries.subst_X hs,
      PowerSeries.subst_expand_eq_subst_pow (NeZero.ne k) _ hs, hhk]
  rw [D.mk_ltMulVec_toMatrix_of_isModSupported hr hA, hsub]; ring

/-- Formal-root form of FTMRA on `k`-divisibility-supported series: if `h(0) = 0`,
`h ^ k = D.prodF`, and `A` is supported on multiples of `k`, then
`D.toMatrix.ltMulVec (fun m ↦ coeff m A) = fun n ↦ coeff n (D.g * A.subst h)`. -/
theorem ltMulVec_toMatrix_of_isSupportedOnDvd {h A : R⟦X⟧} (hh₀ : constantCoeff h = 0)
    (hhk : h ^ k = D.prodF) (hA : IsSupportedOnDvd k A) :
    D.toMatrix.ltMulVec (fun m ↦ coeff m A) = fun n ↦ coeff n (D.g * subst h A) := by
  have hmk := D.pow_mul_mk_ltMulVec_toMatrix_of_isModSupported (NeZero.pos k) hh₀ hhk
    ((isModSupported_zero_mod_iff k A).mpr hA)
  simp only [pow_zero, one_mul, prefixProdF_zero, mul_one] at hmk
  ext n; simpa using congrArg (coeff n) hmk

/-- Generating-function formal-root form of FTMRA on `k`-divisibility-supported series. -/
theorem mk_ltMulVec_toMatrix_of_isSupportedOnDvd {h A : R⟦X⟧} (hh₀ : constantCoeff h = 0)
    (hhk : h ^ k = D.prodF) (hA : IsSupportedOnDvd k A) :
    PowerSeries.mk (D.toMatrix.ltMulVec (fun m ↦ coeff m A)) = D.g * subst h A := by
  rw [D.ltMulVec_toMatrix_of_isSupportedOnDvd hh₀ hhk hA]; ext n; simp

/-- Constructive existence of a formal `k`-th root `h` of `D.prodF` with `h(0) = 0` and
`[X¹] h = c` via `PowerSeries.posNthRoot`, whenever `k` is invertible in `R` and
`c ^ k = ∏ i : Fin k, [X¹](D.f i)`. -/
theorem exists_root_prodF [Invertible (k : R)] {c : R}
    (hc : c ^ k = ∏ i : Fin k, coeff 1 (D.f i)) :
    ∃ h : R⟦X⟧, constantCoeff h = 0 ∧ coeff 1 h = c ∧ h ^ k = D.prodF := by
  have hc_unit : IsUnit c := by
    have hpow : IsUnit (c ^ k) := hc ▸ IsUnit.prod_iff.mpr fun i _ ↦ D.isUnit_coeff_one_f i
    rw [← Nat.sub_add_cancel (NeZero.pos k), pow_succ'] at hpow
    exact isUnit_of_mul_isUnit_left hpow
  let uc := hc_unit.unit; have huc : (uc : R) = c := hc_unit.unit_spec
  let U := ∏ i : Fin k, shift (D.f i); let V := PowerSeries.C (((uc⁻¹ : Rˣ) : R) ^ k) * U
  have hU0 : constantCoeff U = c ^ k := by
    rw [hc, map_prod]; exact Finset.prod_congr rfl fun i _ ↦ by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_shift]
  have hV0 : constantCoeff V = 1 := by
    dsimp [V]; rw [map_mul, constantCoeff_C, hU0, ← huc, ← mul_pow, Units.inv_mul, one_pow]
  refine ⟨PowerSeries.X * (PowerSeries.C c * posNthRoot k V), by simp, by
    simp [coeff_succ_X_mul 0, coeff_zero_eq_constantCoeff_apply, constantCoeff_posNthRoot], ?_⟩
  rw [mul_pow, mul_pow, ← map_pow, posNthRoot_pow hV0]
  have hmul : PowerSeries.C (c ^ k) * PowerSeries.C (((uc⁻¹ : Rˣ) : R) ^ k) = (1 : R⟦X⟧) := by
    rw [← map_mul, ← huc, ← mul_pow, Units.mul_inv, one_pow, map_one]
  calc PowerSeries.X ^ k * (PowerSeries.C (c ^ k) * V)
      = PowerSeries.X ^ k * ((PowerSeries.C (c ^ k) * PowerSeries.C (((uc⁻¹ : Rˣ) : R) ^ k)) *
          U) := by dsimp [V]; ring
    _ = D.prodF := by
        rw [hmul, one_mul]; simpa [D.prefixProdF_k, U] using
          (D.prefixProdF_eq_X_pow_mul_shift le_rfl).symm

end FTMRAWithD

end FTMRA

end MultipleRiordanArray

namespace DoubleRiordanArray

section FTDRA

variable {R : Type*} [CommRing R] (D : DoubleRiordanArray R)

/-- Even Fundamental Theorem of Double Riordan Arrays (FTDRA): if `h(0) = 0`,
`h ^ 2 = D.f 0 * D.f 1`, and `A` is even, then
`D.toMatrix.ltMulVec (fun m ↦ coeff m A) = fun n ↦ coeff n (D.g * A.subst h)`. -/
theorem ltMulVec_toMatrix_even {h A : R⟦X⟧} (hh₀ : constantCoeff h = 0)
    (hh₂ : h ^ 2 = D.f 0 * D.f 1) (hA : A.IsEven) :
    D.toMatrix.ltMulVec (fun m ↦ coeff m A) = fun n ↦ coeff n (D.g * subst h A) :=
  D.ltMulVec_toMatrix_of_isSupportedOnDvd hh₀ (by rwa [D.prodF_double_eq])
    ((isModSupported_zero_mod_iff 2 A).mp ((isModSupported_two_zero_iff_isEven A).mpr hA))

/-- Generating-function form of `DoubleRiordanArray.ltMulVec_toMatrix_even`. -/
theorem mk_ltMulVec_toMatrix_even {h A : R⟦X⟧} (hh₀ : constantCoeff h = 0)
    (hh₂ : h ^ 2 = D.f 0 * D.f 1) (hA : A.IsEven) :
    PowerSeries.mk (D.toMatrix.ltMulVec (fun m ↦ coeff m A)) = D.g * subst h A := by
  rw [ltMulVec_toMatrix_even D hh₀ hh₂ hA]; ext n; simp

/-- Odd Fundamental Theorem of Double Riordan Arrays (cleared-denominator form): if `h(0) = 0`,
`h ^ 2 = D.f 0 * D.f 1`, and `A` is odd, then
`h * PowerSeries.mk (D.toMatrix.ltMulVec (fun m ↦ coeff m A)) = D.g * D.f 0 * A.subst h`. -/
theorem h_mul_mk_ltMulVec_toMatrix_odd {h A : R⟦X⟧} (hh₀ : constantCoeff h = 0)
    (hh₂ : h ^ 2 = D.f 0 * D.f 1) (hA : A.IsOdd) :
    h * PowerSeries.mk (D.toMatrix.ltMulVec (fun m ↦ coeff m A)) = D.g * D.f 0 * subst h A := by
  have h1 : D.prefixProdF 1 = D.f 0 := by simpa using D.prefixProdF_succ (by decide : 0 < 2)
  simpa [pow_one, h1] using D.pow_mul_mk_ltMulVec_toMatrix_of_isModSupported (by decide : 1 < 2)
    hh₀ (by rwa [D.prodF_double_eq]) ((isModSupported_two_one_iff_isOdd A).mpr hA)

/-- The formal square-root ratio `shift (D.f 0) * (shift h)⁻¹`, representing `(D.f 0) / h`
without division by `X` whenever `[X¹] h` is a unit in `R`. -/
noncomputable def sqrtRatio (h : R⟦X⟧) (hh₁ : IsUnit (coeff 1 h)) : R⟦X⟧ :=
  shift (D.f 0) * ↑((isUnit_shift_iff h).mpr hh₁).unit⁻¹

/-- Unfolding formula for `Combinatorics.DoubleRiordanArray.sqrtRatio`. -/
theorem sqrtRatio_def (h : R⟦X⟧) (hh₁ : IsUnit (coeff 1 h)) :
    sqrtRatio D h hh₁ = shift (D.f 0) * ↑((isUnit_shift_iff h).mpr hh₁).unit⁻¹ := by rfl

/-- Multiplying `DoubleRiordanArray.sqrtRatio D h hh₁` by `h` recovers `D.f 0` when `h(0) = 0`.
-/
theorem h_mul_sqrtRatio {h : R⟦X⟧} (hh₀ : constantCoeff h = 0) (hh₁ : IsUnit (coeff 1 h)) :
    h * sqrtRatio D h hh₁ = D.f 0 := by
  let u := ((isUnit_shift_iff h).mpr hh₁).unit
  have hu : (u : R⟦X⟧) = shift h := ((isUnit_shift_iff h).mpr hh₁).unit_spec
  calc h * sqrtRatio D h hh₁ = (PowerSeries.X * shift h) * (shift (D.f 0) * ↑u⁻¹) := by
        rw [X_mul_shift_of_constantCoeff_zero hh₀, sqrtRatio_def]
    _ = (PowerSeries.X * shift (D.f 0)) * ((u : R⟦X⟧) * ↑u⁻¹) := by rw [← hu]; ring
    _ = D.f 0 := by
        rw [Units.mul_inv, mul_one, X_mul_shift_of_constantCoeff_zero (D.constantCoeff_f 0)]

/-- Squaring `DoubleRiordanArray.sqrtRatio D h hh₁` and multiplying by `D.f 1` yields `D.f 0`
whenever `h(0) = 0` and `h ^ 2 = D.f 0 * D.f 1`. -/
theorem sqrtRatio_sq_mul {h : R⟦X⟧} (hh₀ : constantCoeff h = 0) (hh₁ : IsUnit (coeff 1 h))
    (hh₂ : h ^ 2 = D.f 0 * D.f 1) : sqrtRatio D h hh₁ ^ 2 * D.f 1 = D.f 0 := by
  let u := ((isUnit_shift_iff h).mpr hh₁).unit
  have hu : (u : R⟦X⟧) = shift h := ((isUnit_shift_iff h).mpr hh₁).unit_spec
  have hshift_sq : (u : R⟦X⟧) ^ 2 = shift (D.f 0) * shift (D.f 1) := by
    have hX2 : PowerSeries.X ^ 2 * (u : R⟦X⟧) ^ 2 =
        PowerSeries.X ^ 2 * (shift (D.f 0) * shift (D.f 1)) := by
      rw [hu, ← mul_pow, X_mul_shift_of_constantCoeff_zero hh₀, hh₂]
      conv_lhs => rw [← X_mul_shift_of_constantCoeff_zero (D.constantCoeff_f 0),
        ← X_mul_shift_of_constantCoeff_zero (D.constantCoeff_f 1)]
      ring
    ext n; simpa [coeff_X_pow_mul'] using congrArg (coeff (n + 2)) hX2
  calc sqrtRatio D h hh₁ ^ 2 * D.f 1
      = (PowerSeries.X * shift (D.f 0)) *
          ((shift (D.f 0) * shift (D.f 1)) * (↑u⁻¹ : R⟦X⟧) ^ 2) := by
        rw [sqrtRatio_def]; nth_rw 1 [← X_mul_shift_of_constantCoeff_zero (D.constantCoeff_f 1)]
        ring
    _ = D.f 0 * ((u : R⟦X⟧) * (↑u⁻¹ : R⟦X⟧)) ^ 2 := by
        rw [X_mul_shift_of_constantCoeff_zero (D.constantCoeff_f 0), ← hshift_sq, ← mul_pow]
    _ = D.f 0 := by simp

/-- Odd Fundamental Theorem of Double Riordan Arrays (unit-linear-coefficient form): when
`h(0) = 0`, `[X¹] h ∈ Rˣ`, `h ^ 2 = D.f 0 * D.f 1`, and `A` is odd,
`PowerSeries.mk (D.toMatrix.ltMulVec (fun m ↦ coeff m A)) = D.g * sqrtRatio D h hh₁ * A.subst h`.
-/
theorem mk_ltMulVec_toMatrix_odd_of_isUnit_coeff_one {h A : R⟦X⟧} (hh₀ : constantCoeff h = 0)
    (hh₁ : IsUnit (coeff 1 h)) (hh₂ : h ^ 2 = D.f 0 * D.f 1) (hA : A.IsOdd) :
    PowerSeries.mk (D.toMatrix.ltMulVec (fun m ↦ coeff m A)) =
      D.g * sqrtRatio D h hh₁ * subst h A := by
  have hmul := h_mul_mk_ltMulVec_toMatrix_odd D hh₀ hh₂ hA
  rw [← h_mul_sqrtRatio D hh₀ hh₁] at hmul
  have hshift := congrArg shift (show PowerSeries.X * (shift h *
      PowerSeries.mk (D.toMatrix.ltMulVec (fun m ↦ coeff m A))) =
      PowerSeries.X * (shift h * (D.g * sqrtRatio D h hh₁ * subst h A)) by
    calc PowerSeries.X * (shift h * PowerSeries.mk (D.toMatrix.ltMulVec (fun m ↦ coeff m A)))
        = h * PowerSeries.mk (D.toMatrix.ltMulVec (fun m ↦ coeff m A)) := by
          rw [← mul_assoc, X_mul_shift_of_constantCoeff_zero hh₀]
      _ = D.g * (h * sqrtRatio D h hh₁) * subst h A := hmul
      _ = (PowerSeries.X * shift h) * (D.g * sqrtRatio D h hh₁ * subst h A) := by
          rw [X_mul_shift_of_constantCoeff_zero hh₀]; ring
      _ = _ := by ring)
  rw [shift_X_mul, shift_X_mul] at hshift
  exact ((isUnit_shift_iff h).mpr hh₁).mul_left_cancel hshift

end FTDRA

end DoubleRiordanArray

/-! ### 5. Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity witness over `ℤ`: an explicit double Riordan array with distinct multipliers
`f 0 ≠ f 1`, explicit lower-triangular entries, and verified even FTDRA action. -/
theorem doubleRiordan_int_witness :
    ∃ D : DoubleRiordanArray ℤ,
      D.f 0 ≠ D.f 1 ∧ D.entry 3 1 = 1 ∧ D.entry 4 2 = 3 ∧
        D.toMatrix.ltMulVec (fun m ↦ coeff m (1 + PowerSeries.X ^ 2 : ℤ⟦X⟧)) =
          fun n ↦ coeff n
            (D.g * subst (PowerSeries.X + PowerSeries.X ^ 3) (1 + PowerSeries.X ^ 2 : ℤ⟦X⟧)) := by
  let g : ℤ⟦X⟧ := 1 + PowerSeries.X ^ 2; let f₀ : ℤ⟦X⟧ := PowerSeries.X
  let f₁ : ℤ⟦X⟧ := PowerSeries.X + 2 * PowerSeries.X ^ 3 + PowerSeries.X ^ 5
  have hf₁o : f₁.IsOdd := (isOdd_X.add (by
    rw [show (2 : ℤ⟦X⟧) * PowerSeries.X ^ 3 = (2 : ℕ) • PowerSeries.X ^ 3 from
      (nsmul_eq_mul 2 _).symm]
    exact (PowerSeries.IsOdd.X_pow_of_odd (by decide : Odd 3)).smul 2)).add
    (PowerSeries.IsOdd.X_pow_of_odd (by decide : Odd 5))
  let D := DoubleRiordanArray.mk₂ g f₀ f₁ (by simp [g]) (isEven_one.add (isEven_X_pow 1))
    isOdd_X (by simp [f₀]) hf₁o (by simp [f₁, coeff_X_pow])
  refine ⟨D, fun heq ↦ ?_, ?_, ?_, ?_⟩
  · have h3 := congrArg (coeff 3) heq; simp [D, f₀, f₁, coeff_X, coeff_X_pow] at h3
  · rw [MultipleRiordanArray.entry_def, MultipleRiordanArray.colGen_double_odd D 0]
    simp [D, g, f₀, coeff_X_pow]
  · have hc2 : D.colGen 2 = PowerSeries.X ^ 2 + 3 * PowerSeries.X ^ 4 +
        3 * PowerSeries.X ^ 6 + PowerSeries.X ^ 8 := by
      rw [MultipleRiordanArray.colGen_double_even D 1]; simp [D, g, f₀, f₁]; ring
    rw [MultipleRiordanArray.entry_def, hc2]; simp [coeff_X_pow]
  · refine DoubleRiordanArray.ltMulVec_toMatrix_even D (by simp) ?_
      (isEven_one.add (isEven_X_pow 1))
    simp only [D, DoubleRiordanArray.mk₂_f_zero, DoubleRiordanArray.mk₂_f_one, f₀, f₁]; ring

/-- Non-vacuity witness over `ℚ` for `exists_root_prodF`: a triple Riordan array over `ℚ` with
distinct multipliers admits a formal cube root `h` of `D.prodF` with `h(0) = 0` and `[X¹] h = 1`.
-/
theorem tripleRiordan_rat_exists_root_witness :
    ∃ D : TripleRiordanArray ℚ, D.f 0 ≠ D.f 1 ∧ ∃ h : ℚ⟦X⟧,
      constantCoeff h = 0 ∧ coeff 1 h = 1 ∧ h ^ 3 = D.prodF := by
  let g : ℚ⟦X⟧ := 1 + PowerSeries.X ^ 3; let f₁ : ℚ⟦X⟧ := PowerSeries.X
  let f₂ : ℚ⟦X⟧ := PowerSeries.X + PowerSeries.X ^ 4
  let f₃ : ℚ⟦X⟧ := PowerSeries.X - PowerSeries.X ^ 4
  have h3x : IsSupportedOnDvd 3 (expand 3 (by decide : 3 ≠ 0) (PowerSeries.X : ℚ⟦X⟧)) :=
    isSupportedOnDvd_expand (by decide : 3 ≠ 0) _
  have hgs : IsSupportedOnDvd 3 g := (IsSupportedOnDvd.one 3).add (by simpa [expand_X] using h3x)
  have hf₂s : IsSupportedOnDvd 3 (shift f₂) := by
    rw [show f₂ = PowerSeries.X * (1 + expand 3 (by decide) (PowerSeries.X : ℚ⟦X⟧)) by
      simp [f₂, expand_X]; ring, shift_X_mul]
    exact (IsSupportedOnDvd.one 3).add h3x
  have hf₃s : IsSupportedOnDvd 3 (shift f₃) := by
    rw [show f₃ = PowerSeries.X * (1 - expand 3 (by decide) (PowerSeries.X : ℚ⟦X⟧)) by
      simp [f₃, expand_X]; ring, shift_X_mul]
    exact (IsSupportedOnDvd.one 3).sub h3x
  let D := TripleRiordanArray.mk₃ g f₁ f₂ f₃ (by simp [g]) hgs (by simp [f₁]) (by simp [f₁])
    (by simp [f₁]) (by simp [f₂]) hf₂s (by simp [f₂, coeff_X_pow]) (by simp [f₃]) hf₃s
    (by simp [f₃, coeff_X_pow])
  refine ⟨D, fun heq ↦ ?_, D.exists_root_prodF (c := 1) (by
    rw [Fin.prod_univ_three]; simp [D, f₁, f₂, f₃])⟩
  have h4 := congrArg (coeff 4) heq; simp [D, f₁, f₂, coeff_X, coeff_X_pow] at h4

end Witnesses

end Combinatorics
