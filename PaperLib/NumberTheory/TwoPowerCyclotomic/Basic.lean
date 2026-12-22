module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import TauCeti.RingTheory.ZMod.UnitsTwoPow

import TauCeti.Data.ZMod.Pow
import TauCeti.FieldTheory.Galois.Abelian.Basic
import TauCeti.NumberTheory.NumberField.Cyclotomic.MaximalRealSubfield
import TauCeti.NumberTheory.NumberField.Units.Basic
import TauCeti.NumberTheory.NumberField.Units.Torsion

/-!
# Two-Power Cyclotomic Fields, Maximal Real Subfields, and Mod-2 Quotients

For `n : ℕ`, let `K = CyclotomicField (2 ^ n) ℚ` with canonical primitive `2 ^ n`-th root of unity
`α_n = twoPowZeta n`, and let `K⁺ = realCyclotomicFieldTwoPow n` be the fixed field of complex
conjugation `α_n ↦ α_n⁻¹`. This module develops the foundational algebraic, Galois-theoretic,
trace, mod-`2` quotient, and `2`-adic unit-group infrastructure for `K` and `K⁺`:

1. **Primitive `2 ^ n`-th roots and canonical complex embedding**: defines `twoPowZeta`,
   `twoPowZetaInt`, `twoPowZetaUnit`, and `twoPowComplexEmbedding`, and evaluates half-, quarter-,
   and eighth-period powers (`-1`, `I`, and `(√2 / 2) * (1 + I)`).
2. **Galois group, integral power basis, and trace formulas**: establishes
   `finrank_twoPowCyclotomic`, `card_gal_twoPowCyclotomic`, `twoPowIntegralPowerBasis`, and the
   exact field-trace formulas `trace_twoPowZeta_inv_pow` and `trace_mul_twoPowZeta_inv_pow`.
3. **Maximal real subfield `K⁺`**: defines `twoPowComplexConj` and `realCyclotomicFieldTwoPow`,
   equips `K⁺` with `NumberField`, `IsTotallyReal`, and `IsAbelianGalois ℚ` instances, computes
   its degree, infinite places, unit rank, and torsion order, and constructs
   `realRingOfIntegersMapTwoPow` and `realTwoPowEmbedding`.
4. **Mod-`2` quotient rings**: defines `twoPowFullModTwo`, `twoPowModTwo`, `twoPowFullModTwoMk`,
   `twoPowModTwoMk`, and `twoPowModTwoIncl`, proves `CharP _ 2` and injectivity of
   `twoPowModTwoIncl`, and proves the integral power-basis parity criteria
   `twoPowFullModTwoMk_eq_zero_iff` and `twoPowFullModTwoMk_eq_one_iff`.
5. **Gauss's `3`-power generator decomposition of `(ℤ / 2^n ℤ)ˣ`**: defines `unitThreeTwoPow`,
   proves `orderOf_unitThreeTwoPow` (`= 2 ^ (n - 2)` for `3 ≤ n`) and
   `neg_one_notMem_zpowers_unitThreeTwoPow`, and constructs `unitsTwoPowEquivThree`.
6. **Concrete `[Nontrivial]` witnesses**: separates `K⁺` inside `K` for `n ≥ 2`, evaluates
   `α_3 + α_3⁻¹` to `√2` in `ℝ`, exhibits nontrivial elements of `twoPowFullModTwo n`, and relates
   `unitThreeTwoPow 4` to `TauCeti.ZMod.unitsTwoPowEquiv` on `(ZMod 16)ˣ`.

## Main declarations

- `NumberField.TwoPowerCyclotomic.twoPowZeta`, `NumberField.TwoPowerCyclotomic.twoPowZeta_spec`,
  `NumberField.TwoPowerCyclotomic.twoPowZetaInt`, `NumberField.TwoPowerCyclotomic.twoPowZetaUnit`,
  `NumberField.TwoPowerCyclotomic.twoPowComplexEmbedding`,
  `NumberField.TwoPowerCyclotomic.twoPowZeta_pow_half`,
  `NumberField.TwoPowerCyclotomic.twoPowComplexEmbedding_zeta_pow_quarter`,
  `NumberField.TwoPowerCyclotomic.twoPowComplexEmbedding_zeta_pow_eighth`.
- `NumberField.TwoPowerCyclotomic.finrank_twoPowCyclotomic`,
  `NumberField.TwoPowerCyclotomic.finrank_twoPowCyclotomic_zero`,
  `NumberField.TwoPowerCyclotomic.card_gal_twoPowCyclotomic`,
  `NumberField.TwoPowerCyclotomic.gal_twoPowZeta_eq`,
  `NumberField.TwoPowerCyclotomic.twoPowComplexEmbedding_gal_zeta`,
  `NumberField.TwoPowerCyclotomic.twoPowIntegralPowerBasis`,
  `NumberField.TwoPowerCyclotomic.trace_twoPowZeta_inv_pow`,
  `NumberField.TwoPowerCyclotomic.trace_mul_twoPowZeta_inv_pow`.
- `NumberField.TwoPowerCyclotomic.twoPowComplexConj`,
  `NumberField.TwoPowerCyclotomic.realCyclotomicFieldTwoPow`,
  `NumberField.TwoPowerCyclotomic.finrank_over_realCyclotomicFieldTwoPow`,
  `NumberField.TwoPowerCyclotomic.finrank_realCyclotomicFieldTwoPow`,
  `NumberField.TwoPowerCyclotomic.nrRealPlaces_realCyclotomicFieldTwoPow`,
  `NumberField.TwoPowerCyclotomic.nrComplexPlaces_realCyclotomicFieldTwoPow`,
  `NumberField.TwoPowerCyclotomic.rank_units_realCyclotomicFieldTwoPow`,
  `NumberField.TwoPowerCyclotomic.torsionOrder_realCyclotomicFieldTwoPow`,
  `NumberField.TwoPowerCyclotomic.realRingOfIntegersMapTwoPow`,
  `NumberField.TwoPowerCyclotomic.realTwoPowEmbedding`.
- `NumberField.TwoPowerCyclotomic.twoPowFullModTwo`,
  `NumberField.TwoPowerCyclotomic.twoPowModTwo`,
  `NumberField.TwoPowerCyclotomic.twoPowFullModTwoMk`,
  `NumberField.TwoPowerCyclotomic.twoPowModTwoMk`,
  `NumberField.TwoPowerCyclotomic.twoPowModTwoIncl`,
  `NumberField.TwoPowerCyclotomic.twoPowModTwoIncl_injective`,
  `NumberField.TwoPowerCyclotomic.twoPowFullModTwoMk_eq_zero_iff`,
  `NumberField.TwoPowerCyclotomic.twoPowFullModTwoMk_eq_one_iff`.
- `NumberField.TwoPowerCyclotomic.unitThreeTwoPow`,
  `NumberField.TwoPowerCyclotomic.orderOf_unitThreeTwoPow`,
  `NumberField.TwoPowerCyclotomic.neg_one_notMem_zpowers_unitThreeTwoPow`,
  `NumberField.TwoPowerCyclotomic.unitsTwoPowEquivThree`.
- `NumberField.TwoPowerCyclotomic.twoPowZeta_notMem_realCyclotomicFieldTwoPow`,
  `NumberField.TwoPowerCyclotomic.exists_realCyclotomicFieldTwoPow_three_eq_sqrt_two`,
  `NumberField.TwoPowerCyclotomic.twoPowFullModTwo_one_ne_zero`,
  `NumberField.TwoPowerCyclotomic.twoPowFullModTwoMk_zetaInt_ne_zero_and_ne_one`,
  `NumberField.TwoPowerCyclotomic.unitsTwoPowEquiv_unitThreeTwoPow_four`.

## References

- L. C. Washington, *Introduction to Cyclotomic Fields* (2nd ed.), Chapters 1–4.
- C. F. Gauss, *Disquisitiones Arithmeticae*, Arts. 90–91.
-/

public section

namespace NumberField.TwoPowerCyclotomic

open Complex IntermediateField IsCyclotomicExtension.Rat Multiplicative NumberField
open NumberField.InfinitePlace NumberField.Units Polynomial
open scoped ComplexConjugate NumberField

/-- Typeclass instance witnessing `IsCyclotomicExtension {2 ^ n} ℚ (CyclotomicField (2 ^ n) ℚ)`
for every `n : ℕ`. -/
instance instIsCyclotomicExtensionTwoPow (n : ℕ) :
    IsCyclotomicExtension {2 ^ n} ℚ (CyclotomicField (2 ^ n) ℚ) :=
  CyclotomicField.isCyclotomicExtension (2 ^ n) ℚ

/-! ### 1. Two-Power Cyclotomic Field, Primitive Root, and Canonical Complex Embedding -/

/-- The canonical primitive `2 ^ n`-th root of unity in `CyclotomicField (2 ^ n) ℚ`. -/
@[expose] noncomputable def twoPowZeta (n : ℕ) : CyclotomicField (2 ^ n) ℚ :=
  IsCyclotomicExtension.zeta (2 ^ n) ℚ (CyclotomicField (2 ^ n) ℚ)

lemma twoPowZeta_def (n : ℕ) :
    twoPowZeta n = IsCyclotomicExtension.zeta (2 ^ n) ℚ (CyclotomicField (2 ^ n) ℚ) := rfl

/-- `twoPowZeta n` is a primitive `2 ^ n`-th root of unity in `CyclotomicField (2 ^ n) ℚ`. -/
theorem twoPowZeta_spec (n : ℕ) : IsPrimitiveRoot (twoPowZeta n) (2 ^ n) :=
  IsCyclotomicExtension.zeta_spec (2 ^ n) ℚ (CyclotomicField (2 ^ n) ℚ)

@[simp] theorem twoPowZeta_pow_two_pow (n : ℕ) : twoPowZeta n ^ (2 ^ n) = 1 :=
  (twoPowZeta_spec n).pow_eq_one

@[simp] theorem twoPowZeta_ne_zero (n : ℕ) : twoPowZeta n ≠ 0 :=
  (twoPowZeta_spec n).ne_zero (NeZero.ne (2 ^ n))

@[simp] theorem twoPowZeta_zero : twoPowZeta 0 = 1 := by simpa using twoPowZeta_pow_two_pow 0

/-- For `1 ≤ n`, the half-period power `twoPowZeta n ^ (2 ^ (n - 1))` equals `-1`. -/
theorem twoPowZeta_pow_half (n : ℕ) (hn : 1 ≤ n) : twoPowZeta n ^ (2 ^ (n - 1)) = -1 := by
  have hsq : (twoPowZeta n ^ (2 ^ (n - 1))) ^ 2 = 1 := by
    rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hn, twoPowZeta_pow_two_pow]
  exact (sq_eq_one_iff.mp hsq).resolve_left <|
    (twoPowZeta_spec n).pow_ne_one_of_pos_of_lt (Nat.two_pow_pos (n - 1)).ne'
      (Nat.pow_lt_pow_right Nat.one_lt_two (by omega))

@[simp] theorem twoPowZeta_one : twoPowZeta 1 = -1 := by simpa using twoPowZeta_pow_half 1 le_rfl

/-- Inverse of `twoPowZeta n` expressed as `twoPowZeta n ^ (2 ^ n - 1)`. -/
theorem twoPowZeta_inv_eq_pow_pred (n : ℕ) : (twoPowZeta n)⁻¹ = twoPowZeta n ^ (2 ^ n - 1) :=
  inv_eq_of_mul_eq_one_right
    (by rw [← pow_succ', Nat.sub_add_cancel (Nat.two_pow_pos n), twoPowZeta_pow_two_pow])

/-- The primitive `2 ^ n`-th root of unity viewed in `𝓞 (CyclotomicField (2 ^ n) ℚ)`. -/
@[expose] noncomputable def twoPowZetaInt (n : ℕ) : 𝓞 (CyclotomicField (2 ^ n) ℚ) :=
  (twoPowZeta_spec n).toInteger

lemma twoPowZetaInt_def (n : ℕ) : twoPowZetaInt n = (twoPowZeta_spec n).toInteger := rfl

@[simp] theorem coe_twoPowZetaInt (n : ℕ) :
    (twoPowZetaInt n : CyclotomicField (2 ^ n) ℚ) = twoPowZeta n := rfl

/-- `twoPowZetaInt n` is a primitive `2 ^ n`-th root of unity in
`𝓞 (CyclotomicField (2 ^ n) ℚ)`. -/
theorem twoPowZetaInt_isPrimitiveRoot (n : ℕ) : IsPrimitiveRoot (twoPowZetaInt n) (2 ^ n) :=
  (twoPowZeta_spec n).toInteger_isPrimitiveRoot

@[simp] theorem twoPowZetaInt_pow_two_pow (n : ℕ) : twoPowZetaInt n ^ (2 ^ n) = 1 :=
  (twoPowZetaInt_isPrimitiveRoot n).pow_eq_one

/-- For `1 ≤ n`, `twoPowZetaInt n ^ (2 ^ (n - 1)) = -1` in `𝓞 (CyclotomicField (2 ^ n) ℚ)`. -/
theorem twoPowZetaInt_pow_half (n : ℕ) (hn : 1 ≤ n) : twoPowZetaInt n ^ (2 ^ (n - 1)) = -1 :=
  RingOfIntegers.coe_injective (by simpa using twoPowZeta_pow_half n hn)

/-- The primitive `2 ^ n`-th root of unity bundled as a unit of
`𝓞 (CyclotomicField (2 ^ n) ℚ)`. -/
@[expose] noncomputable def twoPowZetaUnit (n : ℕ) : (𝓞 (CyclotomicField (2 ^ n) ℚ))ˣ where
  val := twoPowZetaInt n
  inv := twoPowZetaInt n ^ (2 ^ n - 1)
  val_inv := by rw [← pow_succ', Nat.sub_add_cancel (Nat.two_pow_pos n), twoPowZetaInt_pow_two_pow]
  inv_val := by rw [← pow_succ, Nat.sub_add_cancel (Nat.two_pow_pos n), twoPowZetaInt_pow_two_pow]

@[simp] theorem val_twoPowZetaUnit (n : ℕ) :
    (twoPowZetaUnit n : 𝓞 (CyclotomicField (2 ^ n) ℚ)) = twoPowZetaInt n := rfl

@[simp] theorem val_inv_twoPowZetaUnit (n : ℕ) :
    (((twoPowZetaUnit n)⁻¹ : (𝓞 (CyclotomicField (2 ^ n) ℚ))ˣ) :
        𝓞 (CyclotomicField (2 ^ n) ℚ)) = twoPowZetaInt n ^ (2 ^ n - 1) := rfl

@[simp] theorem twoPowZetaUnit_pow_two_pow (n : ℕ) : twoPowZetaUnit n ^ (2 ^ n) = 1 :=
  Units.ext (by simp)

/-- `twoPowZetaUnit n` has multiplicative order `2 ^ n`. -/
@[simp] theorem orderOf_twoPowZetaUnit (n : ℕ) : orderOf (twoPowZetaUnit n) = 2 ^ n := by
  rw [← orderOf_units, val_twoPowZetaUnit, ← (twoPowZetaInt_isPrimitiveRoot n).eq_orderOf]

/-- The canonical `ℚ`-algebra embedding `CyclotomicField (2 ^ n) ℚ →ₐ[ℚ] ℂ` sending
`twoPowZeta n` to `Complex.exp (2 * Real.pi * Complex.I / (2 ^ n : ℕ))`. -/
@[expose] noncomputable def twoPowComplexEmbedding (n : ℕ) : CyclotomicField (2 ^ n) ℚ →ₐ[ℚ] ℂ :=
  ((twoPowZeta_spec n).embeddingsEquivPrimitiveRoots ℂ
    (Polynomial.cyclotomic.irreducible_rat (Nat.two_pow_pos n))).symm
    ⟨Complex.exp (2 * Real.pi * Complex.I / (2 ^ n : ℕ)),
      (mem_primitiveRoots (Nat.two_pow_pos n)).mpr
        (Complex.isPrimitiveRoot_exp (2 ^ n) (NeZero.ne (2 ^ n)))⟩

lemma twoPowComplexEmbedding_def (n : ℕ) :
    twoPowComplexEmbedding n =
      ((twoPowZeta_spec n).embeddingsEquivPrimitiveRoots ℂ
        (Polynomial.cyclotomic.irreducible_rat (Nat.two_pow_pos n))).symm
        ⟨Complex.exp (2 * Real.pi * Complex.I / (2 ^ n : ℕ)),
          (mem_primitiveRoots (Nat.two_pow_pos n)).mpr
            (Complex.isPrimitiveRoot_exp (2 ^ n) (NeZero.ne (2 ^ n)))⟩ := rfl

@[simp] theorem twoPowComplexEmbedding_zeta (n : ℕ) :
    twoPowComplexEmbedding n (twoPowZeta n) =
      Complex.exp (2 * Real.pi * Complex.I / (2 ^ n : ℕ)) := by
  have hirr := Polynomial.cyclotomic.irreducible_rat (Nat.two_pow_pos n)
  have h1 := (twoPowZeta_spec n).embeddingsEquivPrimitiveRoots_apply_coe ℂ hirr
    (twoPowComplexEmbedding n)
  rw [twoPowComplexEmbedding_def, Equiv.apply_symm_apply] at h1
  exact h1.symm

/-- For `2 ≤ n`, `twoPowComplexEmbedding n` sends `twoPowZeta n ^ (2 ^ (n - 2))` to `I`. -/
theorem twoPowComplexEmbedding_zeta_pow_quarter (n : ℕ) (hn : 2 ≤ n) :
    twoPowComplexEmbedding n (twoPowZeta n ^ (2 ^ (n - 2))) = Complex.I := by
  rw [map_pow, twoPowComplexEmbedding_zeta, ← exp_natCast_mul]
  have hpow : ((2 ^ n : ℕ) : ℂ) = 4 * ((2 ^ (n - 2) : ℕ) : ℂ) := by
    exact_mod_cast (show 2 ^ n = 2 ^ 2 * 2 ^ (n - 2) by rw [← pow_add, Nat.add_sub_of_le hn])
  have hne : ((2 ^ (n - 2) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos (n - 2)).ne'
  have harg : (2 ^ (n - 2) : ℕ) * (2 * (Real.pi : ℂ) * Complex.I / (2 ^ n : ℕ)) =
      ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by rw [hpow]; push_cast; field_simp [hne]; ring
  rw [harg, Complex.exp_ofReal_mul_I]; simp [Real.cos_pi_div_two, Real.sin_pi_div_two]

/-- For `3 ≤ n`, `twoPowComplexEmbedding n` sends `twoPowZeta n ^ (2 ^ (n - 3))` to
`(√2 / 2) * (1 + I)`. -/
theorem twoPowComplexEmbedding_zeta_pow_eighth (n : ℕ) (hn : 3 ≤ n) :
    twoPowComplexEmbedding n (twoPowZeta n ^ (2 ^ (n - 3))) =
      (Real.sqrt 2 / 2) * (1 + Complex.I) := by
  rw [map_pow, twoPowComplexEmbedding_zeta, ← exp_natCast_mul]
  have hpow : ((2 ^ n : ℕ) : ℂ) = 8 * ((2 ^ (n - 3) : ℕ) : ℂ) := by
    exact_mod_cast (show 2 ^ n = 2 ^ 3 * 2 ^ (n - 3) by rw [← pow_add, Nat.add_sub_of_le hn])
  have hne : ((2 ^ (n - 3) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos (n - 3)).ne'
  have harg : (2 ^ (n - 3) : ℕ) * (2 * (Real.pi : ℂ) * Complex.I / (2 ^ n : ℕ)) =
      ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by rw [hpow]; push_cast; field_simp [hne]; ring
  rw [harg, Complex.exp_ofReal_mul_I, Real.cos_pi_div_four, Real.sin_pi_div_four]; push_cast; ring

/-! ### 2. Galois Group, Integral Power Basis, and Trace Formulas -/

/-- For `1 ≤ n`, `[CyclotomicField (2 ^ n) ℚ : ℚ] = 2 ^ (n - 1)`. -/
theorem finrank_twoPowCyclotomic (n : ℕ) (hn : 1 ≤ n) :
    Module.finrank ℚ (CyclotomicField (2 ^ n) ℚ) = 2 ^ (n - 1) := by
  rw [IsCyclotomicExtension.Rat.finrank (2 ^ n) (CyclotomicField (2 ^ n) ℚ),
    Nat.totient_prime_pow Nat.prime_two (by omega)]; simp

theorem finrank_twoPowCyclotomic_zero :
    Module.finrank ℚ (CyclotomicField (2 ^ 0) ℚ) = 1 := by
  rw [IsCyclotomicExtension.Rat.finrank (2 ^ 0) (CyclotomicField (2 ^ 0) ℚ)]; simp

/-- For `1 ≤ n`, `Gal(CyclotomicField (2 ^ n) ℚ / ℚ)` has order `2 ^ (n - 1)`. -/
theorem card_gal_twoPowCyclotomic (n : ℕ) (hn : 1 ≤ n) :
    Nat.card Gal(CyclotomicField (2 ^ n) ℚ/ℚ) = 2 ^ (n - 1) := by
  have : IsGalois ℚ (CyclotomicField (2 ^ n) ℚ) :=
    IsCyclotomicExtension.isGalois {2 ^ n} ℚ (CyclotomicField (2 ^ n) ℚ)
  exact (IsGalois.card_aut_eq_finrank ℚ (CyclotomicField (2 ^ n) ℚ)).trans
    (finrank_twoPowCyclotomic n hn)

/-- Action of a Galois automorphism on `twoPowZeta n`. -/
theorem gal_twoPowZeta_eq (n : ℕ) (σ : Gal(CyclotomicField (2 ^ n) ℚ/ℚ)) :
    σ (twoPowZeta n) =
      twoPowZeta n ^ (galEquivZMod (2 ^ n) (CyclotomicField (2 ^ n) ℚ) σ).val.val :=
  galEquivZMod_apply_of_pow_eq (2 ^ n) (CyclotomicField (2 ^ n) ℚ) σ (twoPowZeta_pow_two_pow n)

/-- Image of `σ (twoPowZeta n)` under the canonical complex embedding. -/
theorem twoPowComplexEmbedding_gal_zeta (n : ℕ) (σ : Gal(CyclotomicField (2 ^ n) ℚ/ℚ)) :
    twoPowComplexEmbedding n (σ (twoPowZeta n)) =
      Complex.exp (2 * Real.pi * Complex.I *
        ((galEquivZMod (2 ^ n) (CyclotomicField (2 ^ n) ℚ) σ).val.val : ℕ) / (2 ^ n : ℕ)) := by
  rw [gal_twoPowZeta_eq, map_pow, twoPowComplexEmbedding_zeta, ← exp_natCast_mul]; congr 1; ring

/-- The integral power basis of `𝓞 (CyclotomicField (2 ^ n) ℚ)` generated by `twoPowZetaInt n`. -/
@[expose] noncomputable def twoPowIntegralPowerBasis (n : ℕ) :
    PowerBasis ℤ (𝓞 (CyclotomicField (2 ^ n) ℚ)) :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  (twoPowZeta_spec n).integralPowerBasisOfPrimePow

lemma twoPowIntegralPowerBasis_def (n : ℕ) :
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    twoPowIntegralPowerBasis n = (twoPowZeta_spec n).integralPowerBasisOfPrimePow := rfl

@[simp] theorem twoPowIntegralPowerBasis_gen (n : ℕ) :
    (twoPowIntegralPowerBasis n).gen = twoPowZetaInt n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (twoPowZeta_spec n).integralPowerBasisOfPrimePow_gen

/-- Dimension of `twoPowIntegralPowerBasis n` as `φ(2 ^ n)`. -/
theorem twoPowIntegralPowerBasis_dim_eq_totient (n : ℕ) :
    (twoPowIntegralPowerBasis n).dim = Nat.totient (2 ^ n) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (twoPowZeta_spec n).integralPowerBasisOfPrimePow_dim

/-- `twoPowIntegralPowerBasis n` has positive dimension for every `n : ℕ`. -/
theorem twoPowIntegralPowerBasis_dim_pos (n : ℕ) : 0 < (twoPowIntegralPowerBasis n).dim := by
  rw [twoPowIntegralPowerBasis_dim_eq_totient]; exact Nat.totient_pos.mpr (Nat.two_pow_pos n)

/-- For `1 ≤ n`, `twoPowIntegralPowerBasis n` has dimension `2 ^ (n - 1)`. -/
theorem twoPowIntegralPowerBasis_dim (n : ℕ) (hn : 1 ≤ n) :
    (twoPowIntegralPowerBasis n).dim = 2 ^ (n - 1) := by
  rw [twoPowIntegralPowerBasis_dim_eq_totient, Nat.totient_prime_pow Nat.prime_two (by omega)]; simp

private lemma sum_units_zmod_two_pow_val {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : 1 ≤ n)
    (f : ℕ → M) :
    ∑ u : (ZMod (2 ^ n))ˣ, f (u : ZMod (2 ^ n)).val =
      ∑ k ∈ Finset.range (2 ^ (n - 1)), f (2 * k + 1) := by
  have hpow : 2 * 2 ^ (n - 1) = 2 ^ n := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hn]
  have hcop (k : ℕ) : (2 * k + 1).Coprime (2 ^ n) :=
    ((Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm).pow_right n
  have hu_odd (u : (ZMod (2 ^ n))ˣ) : ¬ 2 ∣ (u : ZMod (2 ^ n)).val := fun hdvd ↦ by
    have h1 : 2 ∣ Nat.gcd (u : ZMod (2 ^ n)).val (2 ^ n) :=
      Nat.dvd_gcd hdvd (dvd_pow_self 2 (by omega))
    rw [(ZMod.val_coe_unit_coprime u).gcd_eq_one] at h1; omega
  refine Finset.sum_nbij' (fun u ↦ (u : ZMod (2 ^ n)).val / 2)
    (fun k ↦ ZMod.unitOfCoprime (2 * k + 1) (hcop k))
    (fun u _ ↦ Finset.mem_range.mpr (by have := ZMod.val_lt (u : ZMod (2 ^ n)); omega))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun u _ ↦ Units.ext (by
      have := hu_odd u
      rw [ZMod.coe_unitOfCoprime,
        show 2 * ((u : ZMod (2 ^ n)).val / 2) + 1 = (u : ZMod (2 ^ n)).val by omega,
        ZMod.natCast_zmod_val]))
    (fun k hk ↦ by
      have hk_lt : k < 2 ^ (n - 1) := Finset.mem_range.mp hk
      rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega)
    (fun u _ ↦ by have := hu_odd u; congr 1; omega)

private lemma twoPowZeta_zpow_eq_one_iff {n : ℕ} {j : ℤ} :
    twoPowZeta n ^ j = 1 ↔ ((2 ^ n : ℕ) : ℤ) ∣ j := by
  let u : (CyclotomicField (2 ^ n) ℚ)ˣ := Units.mk0 (twoPowZeta n) (twoPowZeta_ne_zero n)
  have h1 : twoPowZeta n ^ j = 1 ↔ u ^ j = 1 := by
    rw [← Units.val_eq_one, Units.val_zpow_eq_zpow_val]; rfl
  have hord : orderOf u = 2 ^ n := by
    rw [← orderOf_units]; exact ((twoPowZeta_spec n).eq_orderOf).symm
  rw [h1, ← orderOf_dvd_iff_zpow_eq_one, hord]

private lemma twoPowZeta_zpow_eq_neg_one_iff {n : ℕ} (hn : 1 ≤ n) {j : ℤ} :
    twoPowZeta n ^ j = -1 ↔ ((2 ^ (n - 1) : ℕ) : ℤ) ∣ j ∧ ¬ ((2 ^ n : ℕ) : ℤ) ∣ j := by
  have hpow : (2 ^ n : ℤ) = 2 * (2 ^ (n - 1) : ℤ) := by
    exact_mod_cast (show 2 ^ n = 2 * 2 ^ (n - 1) by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hn])
  constructor
  · intro hj
    have hdvd2 : ((2 ^ n : ℕ) : ℤ) ∣ 2 * j :=
      twoPowZeta_zpow_eq_one_iff.mp (by rw [mul_comm, zpow_mul, hj]; norm_num)
    have hdvd_half : ((2 ^ (n - 1) : ℕ) : ℤ) ∣ j := by
      push_cast at hdvd2 ⊢; rw [hpow] at hdvd2
      exact (Int.mul_dvd_mul_iff_left (by decide : (2 : ℤ) ≠ 0)).mp hdvd2
    refine ⟨hdvd_half, fun hdvd ↦ ?_⟩
    have h1 := twoPowZeta_zpow_eq_one_iff.mpr hdvd; rw [hj] at h1
    exact (by norm_num : (-1 : CyclotomicField (2 ^ n) ℚ) ≠ 1) h1
  · rintro ⟨⟨k, rfl⟩, hndvd⟩
    have hk_odd : ¬ (2 : ℤ) ∣ k := fun ⟨m, hm⟩ ↦ hndvd ⟨m, by push_cast; rw [hm, hpow]; ring⟩
    rw [zpow_mul, zpow_natCast, twoPowZeta_pow_half n hn,
      show k = 2 * (k / 2) + 1 by omega, zpow_add₀ (by norm_num), zpow_mul]; norm_num

private lemma trace_twoPowZeta_zpow {n : ℕ} (hn : 1 ≤ n) (j : ℤ) :
    Algebra.trace ℚ (CyclotomicField (2 ^ n) ℚ) (twoPowZeta n ^ j) =
      if ((2 ^ n : ℕ) : ℤ) ∣ j then (2 : ℚ) ^ (n - 1)
      else if ((2 ^ (n - 1) : ℕ) : ℤ) ∣ j then -((2 : ℚ) ^ (n - 1)) else 0 := by
  have : IsGalois ℚ (CyclotomicField (2 ^ n) ℚ) :=
    IsCyclotomicExtension.isGalois {2 ^ n} ℚ (CyclotomicField (2 ^ n) ℚ)
  have h1 : Algebra.trace ℚ (CyclotomicField (2 ^ n) ℚ) 1 = (2 : ℚ) ^ (n - 1) := by
    rw [show (1 : CyclotomicField (2 ^ n) ℚ) = algebraMap ℚ _ 1 from (map_one _).symm,
      Algebra.trace_algebraMap, finrank_twoPowCyclotomic n hn]; simp
  split_ifs with hdiv hhalf
  · rw [twoPowZeta_zpow_eq_one_iff.mpr hdiv, h1]
  · rw [(twoPowZeta_zpow_eq_neg_one_iff hn).mpr ⟨hhalf, hdiv⟩, map_neg, h1]
  · apply (algebraMap ℚ (CyclotomicField (2 ^ n) ℚ)).injective
    rw [trace_eq_sum_automorphisms, map_zero]
    rw [Fintype.sum_equiv (galEquivZMod (2 ^ n) (CyclotomicField (2 ^ n) ℚ)).toEquiv _
      (fun u : (ZMod (2 ^ n))ˣ ↦ (twoPowZeta n ^ j) ^ (u : ZMod (2 ^ n)).val) fun σ ↦ by
        rw [map_zpow₀,
          galEquivZMod_apply_of_pow_eq (2 ^ n) (CyclotomicField (2 ^ n) ℚ) σ
            (twoPowZeta_pow_two_pow n),
          ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]; rfl,
      sum_units_zmod_two_pow_val hn]
    set z : CyclotomicField (2 ^ n) ℚ := twoPowZeta n ^ j
    have hz_sq_ne : z ^ 2 ≠ 1 := fun hsq ↦ hhalf (by
      have hdvd2 : ((2 ^ n : ℕ) : ℤ) ∣ 2 * j := by
        rw [← twoPowZeta_zpow_eq_one_iff, mul_comm, zpow_mul]; simpa [z] using hsq
      have hpow : (2 ^ n : ℤ) = 2 * (2 ^ (n - 1) : ℤ) := by
        exact_mod_cast (show 2 ^ n = 2 * 2 ^ (n - 1) by
          rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hn])
      push_cast at hdvd2 ⊢; rw [hpow] at hdvd2
      exact (Int.mul_dvd_mul_iff_left (by decide : (2 : ℤ) ≠ 0)).mp hdvd2)
    have hgeom : ∑ k ∈ Finset.range (2 ^ (n - 1)), z ^ (2 * k + 1) =
        z * ∑ k ∈ Finset.range (2 ^ (n - 1)), (z ^ 2) ^ k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_add, pow_one, pow_mul, mul_comm]
    have hpow_tot : (z ^ 2) ^ (2 ^ (n - 1)) = 1 := by
      rw [← pow_mul, ← pow_succ', Nat.sub_add_cancel hn]
      change (twoPowZeta n ^ j) ^ (2 ^ n) = 1
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
        twoPowZeta_pow_two_pow, one_zpow]
    have hmul : (z ^ 2 - 1) * ∑ k ∈ Finset.range (2 ^ (n - 1)), (z ^ 2) ^ k = 0 := by
      rw [mul_comm, geom_sum_mul, hpow_tot, sub_self]
    rw [hgeom, (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hz_sq_ne), mul_zero]

/-- Exact field-trace formula for negative powers `(twoPowZeta n) ^ (-j)` in
`CyclotomicField (2 ^ n) ℚ` (`1 ≤ n`): the trace is `2 ^ (n - 1)` when `2 ^ n ∣ j`,
`-2 ^ (n - 1)` when `2 ^ (n - 1) ∣ j` and `¬ 2 ^ n ∣ j`, and `0` otherwise. -/
theorem trace_twoPowZeta_inv_pow {n : ℕ} (hn : 1 ≤ n) (j : ℤ) :
    Algebra.trace ℚ (CyclotomicField (2 ^ n) ℚ) (twoPowZeta n ^ (-j)) =
      if ((2 ^ n : ℕ) : ℤ) ∣ j then (2 : ℚ) ^ (n - 1)
      else if ((2 ^ (n - 1) : ℕ) : ℤ) ∣ j then -((2 : ℚ) ^ (n - 1))
      else 0 := by
  simpa [dvd_neg] using trace_twoPowZeta_zpow hn (-j)

/-- Trace extraction of the `j`-th integral power-basis coordinate of an element
`x : 𝓞 (CyclotomicField (2 ^ n) ℚ)`: for `1 ≤ n` and `j : Fin (twoPowIntegralPowerBasis n).dim`,
`Tr(x * α_n^{-j}) = 2 ^ (n - 1) * b_j`. -/
theorem trace_mul_twoPowZeta_inv_pow {n : ℕ} (hn : 1 ≤ n)
    (x : 𝓞 (CyclotomicField (2 ^ n) ℚ)) (j : Fin (twoPowIntegralPowerBasis n).dim) :
    Algebra.trace ℚ (CyclotomicField (2 ^ n) ℚ)
        ((x : CyclotomicField (2 ^ n) ℚ) * twoPowZeta n ^ (-(j : ℤ))) =
      (2 : ℚ) ^ (n - 1) * (((twoPowIntegralPowerBasis n).basis.repr x j : ℤ) : ℚ) := by
  have hdim : (twoPowIntegralPowerBasis n).dim = 2 ^ (n - 1) := twoPowIntegralPowerBasis_dim n hn
  have hx : (x : CyclotomicField (2 ^ n) ℚ) =
      ∑ k : Fin (twoPowIntegralPowerBasis n).dim,
        (((twoPowIntegralPowerBasis n).basis.repr x k : ℤ) : CyclotomicField (2 ^ n) ℚ) *
          twoPowZeta n ^ (k : ℕ) := by
    have hmap := congrArg (algebraMap (𝓞 (CyclotomicField (2 ^ n) ℚ))
      (CyclotomicField (2 ^ n) ℚ)) ((twoPowIntegralPowerBasis n).basis.sum_repr x).symm
    rw [map_sum] at hmap
    refine hmap.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [zsmul_eq_mul, map_mul, map_intCast, (twoPowIntegralPowerBasis n).basis_eq_pow,
      twoPowIntegralPowerBasis_gen, map_pow]; rfl
  rw [hx, Finset.sum_mul, map_sum]
  have hterm (k : Fin (twoPowIntegralPowerBasis n).dim) :
      Algebra.trace ℚ (CyclotomicField (2 ^ n) ℚ)
          (((((twoPowIntegralPowerBasis n).basis.repr x k : ℤ) : CyclotomicField (2 ^ n) ℚ) *
            twoPowZeta n ^ (k : ℕ)) * twoPowZeta n ^ (-(j : ℤ))) =
        if k = j then
          (2 : ℚ) ^ (n - 1) * (((twoPowIntegralPowerBasis n).basis.repr x j : ℤ) : ℚ)
        else 0 := by
    rw [mul_assoc, ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul, ← zpow_natCast,
      ← zpow_add₀ (twoPowZeta_ne_zero n), trace_twoPowZeta_zpow hn]
    have hk_lt : (k : ℕ) < 2 ^ (n - 1) := hdim ▸ k.isLt
    have hj_lt : (j : ℕ) < 2 ^ (n - 1) := hdim ▸ j.isLt
    by_cases hkj : k = j
    · subst hkj; simp [mul_comm]
    · have hne : (k : ℤ) + -(j : ℤ) ≠ 0 := fun h0 ↦ hkj (Fin.ext (by omega))
      have hndvd_half : ¬ ((2 ^ (n - 1) : ℕ) : ℤ) ∣ ((k : ℤ) + -(j : ℤ)) := by
        rintro ⟨m, hm⟩
        have h1 : -((2 ^ (n - 1) : ℕ) : ℤ) < (k : ℤ) + -(j : ℤ) := by omega
        have h2 : (k : ℤ) + -(j : ℤ) < ((2 ^ (n - 1) : ℕ) : ℤ) := by omega
        exact hne (by rw [hm, show m = 0 by nlinarith, mul_zero])
      have hndvd_full : ¬ ((2 ^ n : ℕ) : ℤ) ∣ ((k : ℤ) + -(j : ℤ)) := fun hdvd ↦
        hndvd_half (dvd_trans (by exact_mod_cast pow_dvd_pow 2 (Nat.sub_le n 1)) hdvd)
      rw [ite_eq_right (fun h ↦ absurd h hkj), ite_eq_right (fun h ↦ absurd h hndvd_full),
        ite_eq_right (fun h ↦ absurd h hndvd_half), mul_zero]
  simp_rw [hterm]; simp

/-! ### 3. Maximal Real Subfield `K⁺` -/

/-- Complex conjugation on `CyclotomicField (2 ^ n) ℚ`, sending
`twoPowZeta n ↦ (twoPowZeta n)⁻¹`. -/
@[expose] noncomputable def twoPowComplexConj (n : ℕ) : Gal(CyclotomicField (2 ^ n) ℚ/ℚ) :=
  (galEquivZMod (2 ^ n) (CyclotomicField (2 ^ n) ℚ)).symm (-1)

lemma twoPowComplexConj_def (n : ℕ) :
    twoPowComplexConj n = (galEquivZMod (2 ^ n) (CyclotomicField (2 ^ n) ℚ)).symm (-1) := rfl

@[simp] theorem twoPowComplexConj_zeta (n : ℕ) :
    twoPowComplexConj n (twoPowZeta n) = (twoPowZeta n)⁻¹ :=
  TauCeti.IsCyclotomicExtension.Rat.galEquivZMod_symm_neg_one_apply_of_pow_eq_one
    (2 ^ n) (twoPowZeta_pow_two_pow n)

@[simp] theorem twoPowComplexConj_sq (n : ℕ) :
    twoPowComplexConj n * twoPowComplexConj n = 1 := by
  have h : (galEquivZMod (2 ^ n) (CyclotomicField (2 ^ n) ℚ)).symm (-1) *
      (galEquivZMod (2 ^ n) (CyclotomicField (2 ^ n) ℚ)).symm (-1) = 1 := by
    rw [← map_mul, neg_one_mul, neg_neg, map_one]
  exact h

/-- Under the canonical complex embedding, `twoPowComplexConj n` acts as complex conjugation. -/
@[simp] theorem twoPowComplexEmbedding_complexConj (n : ℕ) (x : CyclotomicField (2 ^ n) ℚ) :
    twoPowComplexEmbedding n (twoPowComplexConj n x) = conj (twoPowComplexEmbedding n x) :=
  TauCeti.IsCyclotomicExtension.Rat.complexEmbedding_galEquivZMod_symm_neg_one_apply
    (2 ^ n) (twoPowComplexEmbedding n).toRingHom x

/-- For `2 ≤ n`, `twoPowComplexConj n` has order `2`. -/
theorem orderOf_twoPowComplexConj (n : ℕ) (hn : 2 ≤ n) : orderOf (twoPowComplexConj n) = 2 := by
  have h : orderOf ((galEquivZMod (2 ^ n) (CyclotomicField (2 ^ n) ℚ)).symm (-1)) = 2 := by
    rw [MulEquiv.orderOf_eq]
    refine orderOf_eq_prime (by simp) fun h ↦ ?_
    have hval := congrArg Units.val h; simp only [Units.val_neg, Units.val_one] at hval
    have h2 : (2 : ZMod (2 ^ n)) = 0 := by linear_combination -hval
    have hle := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 (2 ^ n)).mp h2)
    have h4 : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
    omega
  exact h

/-- The maximal real subfield `K⁺ = ℚ(ζ_{2^n})⁺` of `CyclotomicField (2 ^ n) ℚ`, defined as
the fixed field of complex conjugation `twoPowComplexConj n`. -/
noncomputable abbrev realCyclotomicFieldTwoPow (n : ℕ) :
    IntermediateField ℚ (CyclotomicField (2 ^ n) ℚ) :=
  IntermediateField.fixedField (Subgroup.zpowers (twoPowComplexConj n))

/-- `realCyclotomicFieldTwoPow n` is a number field for every `n : ℕ`. -/
instance instNumberField_realCyclotomicFieldTwoPow (n : ℕ) :
    NumberField (realCyclotomicFieldTwoPow n) :=
  NumberField.of_intermediateField (realCyclotomicFieldTwoPow n)

/-- `realCyclotomicFieldTwoPow n` is totally real for every `n : ℕ`. -/
instance instIsTotallyReal_realCyclotomicFieldTwoPow (n : ℕ) :
    IsTotallyReal (realCyclotomicFieldTwoPow n) :=
  IsTotallyReal.ofRingEquiv (RingEquiv.subfieldCongr <|
    TauCeti.IsCyclotomicExtension.Rat.toSubfield_fixedField_zpowers_galEquivZMod_symm_neg_one
      (2 ^ n) (CyclotomicField (2 ^ n) ℚ)).symm

/-- `realCyclotomicFieldTwoPow n` is an abelian Galois extension of `ℚ` for every `n : ℕ`. -/
instance instIsAbelianGalois_realCyclotomicFieldTwoPow (n : ℕ) :
    IsAbelianGalois ℚ (realCyclotomicFieldTwoPow n) := by
  let K := CyclotomicField (2 ^ n) ℚ
  have : IsAbelianGalois ℚ K := IsCyclotomicExtension.isAbelianGalois {2 ^ n} ℚ K
  exact IsAbelianGalois.tower_bot ℚ (realCyclotomicFieldTwoPow n) K

/-- Membership in `realCyclotomicFieldTwoPow n` is equivalent to invariance under
`twoPowComplexConj n`. -/
theorem mem_realCyclotomicFieldTwoPow_iff (n : ℕ) (x : CyclotomicField (2 ^ n) ℚ) :
    x ∈ realCyclotomicFieldTwoPow n ↔ twoPowComplexConj n x = x := by
  rw [IntermediateField.mem_fixedField_iff]
  refine ⟨fun h ↦ h (twoPowComplexConj n) (Subgroup.mem_zpowers _), ?_⟩
  rintro hx σ ⟨k, rfl⟩
  change (twoPowComplexConj n ^ k) x = x
  rw [show k = 2 * (k / 2) + k % 2 by omega, zpow_add, zpow_mul,
    show twoPowComplexConj n ^ (2 : ℤ) = 1 by simp [sq], one_zpow, one_mul]
  rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with hmod | hmod <;> simp [hmod, hx]

/-- For `2 ≤ n`, `[CyclotomicField (2 ^ n) ℚ : realCyclotomicFieldTwoPow n] = 2`. -/
theorem finrank_over_realCyclotomicFieldTwoPow (n : ℕ) (hn : 2 ≤ n) :
    Module.finrank (realCyclotomicFieldTwoPow n) (CyclotomicField (2 ^ n) ℚ) = 2 := by
  have : IsGalois ℚ (CyclotomicField (2 ^ n) ℚ) :=
    IsCyclotomicExtension.isGalois {2 ^ n} ℚ (CyclotomicField (2 ^ n) ℚ)
  have hcard : Nat.card (Subgroup.zpowers (twoPowComplexConj n)) = 2 := by
    rw [Nat.card_zpowers, orderOf_twoPowComplexConj n hn]
  exact (IntermediateField.finrank_fixedField_eq_card
    (Subgroup.zpowers (twoPowComplexConj n))).trans hcard

/-- For `2 ≤ n`, `[realCyclotomicFieldTwoPow n : ℚ] = 2 ^ (n - 2)`. -/
theorem finrank_realCyclotomicFieldTwoPow (n : ℕ) (hn : 2 ≤ n) :
    Module.finrank ℚ (realCyclotomicFieldTwoPow n) = 2 ^ (n - 2) := by
  have hmul := Module.finrank_mul_finrank ℚ (realCyclotomicFieldTwoPow n)
    (CyclotomicField (2 ^ n) ℚ)
  rw [finrank_over_realCyclotomicFieldTwoPow n hn, finrank_twoPowCyclotomic n (by omega),
    show 2 ^ (n - 1) = 2 ^ (n - 2) * 2 by rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]] at hmul
  exact Nat.eq_of_mul_eq_mul_right (by decide) hmul

/-- `realCyclotomicFieldTwoPow n` has no complex infinite places. -/
theorem nrComplexPlaces_realCyclotomicFieldTwoPow (n : ℕ) :
    nrComplexPlaces (realCyclotomicFieldTwoPow n) = 0 :=
  IsTotallyReal.nrComplexPlaces_eq_zero (realCyclotomicFieldTwoPow n)

/-- For `2 ≤ n`, `realCyclotomicFieldTwoPow n` has `2 ^ (n - 2)` real infinite places. -/
theorem nrRealPlaces_realCyclotomicFieldTwoPow (n : ℕ) (hn : 2 ≤ n) :
    nrRealPlaces (realCyclotomicFieldTwoPow n) = 2 ^ (n - 2) := by
  rw [← IsTotallyReal.finrank, finrank_realCyclotomicFieldTwoPow n hn]

/-- For `2 ≤ n`, the Dirichlet unit rank of `realCyclotomicFieldTwoPow n` is
`2 ^ (n - 2) - 1`. -/
theorem rank_units_realCyclotomicFieldTwoPow (n : ℕ) (hn : 2 ≤ n) :
    NumberField.Units.rank (realCyclotomicFieldTwoPow n) = 2 ^ (n - 2) - 1 := by
  rw [NumberField.Units.rank, NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    nrRealPlaces_realCyclotomicFieldTwoPow n hn, nrComplexPlaces_realCyclotomicFieldTwoPow n,
    add_zero]

/-- The torsion unit order of `realCyclotomicFieldTwoPow n` is `2` for every `n : ℕ`. -/
theorem torsionOrder_realCyclotomicFieldTwoPow (n : ℕ) :
    NumberField.Units.torsionOrder (realCyclotomicFieldTwoPow n) = 2 :=
  TauCeti.NumberField.Units.torsionOrder_eq_two_of_isReal
    (IsTotallyReal.isReal (Classical.arbitrary (InfinitePlace (realCyclotomicFieldTwoPow n))))

/-- Ring homomorphism embedding `𝓞 (realCyclotomicFieldTwoPow n)` into
`𝓞 (CyclotomicField (2 ^ n) ℚ)`. -/
@[expose] noncomputable def realRingOfIntegersMapTwoPow (n : ℕ) :
    𝓞 (realCyclotomicFieldTwoPow n) →+* 𝓞 (CyclotomicField (2 ^ n) ℚ) :=
  NumberField.RingOfIntegers.mapRingHom (realCyclotomicFieldTwoPow n).val.toRingHom

lemma realRingOfIntegersMapTwoPow_def (n : ℕ) :
    realRingOfIntegersMapTwoPow n =
      NumberField.RingOfIntegers.mapRingHom (realCyclotomicFieldTwoPow n).val.toRingHom := rfl

@[simp] theorem coe_realRingOfIntegersMapTwoPow (n : ℕ) (x : 𝓞 (realCyclotomicFieldTwoPow n)) :
    ((realRingOfIntegersMapTwoPow n x : 𝓞 (CyclotomicField (2 ^ n) ℚ)) :
        CyclotomicField (2 ^ n) ℚ) =
      ((x : realCyclotomicFieldTwoPow n) : CyclotomicField (2 ^ n) ℚ) := rfl

/-- `realRingOfIntegersMapTwoPow n` is injective. -/
theorem realRingOfIntegersMapTwoPow_injective (n : ℕ) :
    Function.Injective (realRingOfIntegersMapTwoPow n) := fun _ _ h ↦
  NumberField.RingOfIntegers.coe_injective <| Subtype.ext <|
    congrArg (algebraMap (𝓞 (CyclotomicField (2 ^ n) ℚ)) (CyclotomicField (2 ^ n) ℚ)) h

/-- The canonical real embedding `realCyclotomicFieldTwoPow n →ₐ[ℚ] ℝ` induced by restricting
`twoPowComplexEmbedding n` and taking the real part. -/
@[expose] noncomputable def realTwoPowEmbedding (n : ℕ) : realCyclotomicFieldTwoPow n →ₐ[ℚ] ℝ where
  toFun x := (twoPowComplexEmbedding n x.val).re
  map_one' := by simp
  map_mul' x y := by
    have hxim : (twoPowComplexEmbedding n x.val).im = 0 := Complex.conj_eq_iff_im.mp (by
      rw [← twoPowComplexEmbedding_complexConj,
        (mem_realCyclotomicFieldTwoPow_iff n x.val).mp x.property])
    have hyim : (twoPowComplexEmbedding n y.val).im = 0 := Complex.conj_eq_iff_im.mp (by
      rw [← twoPowComplexEmbedding_complexConj,
        (mem_realCyclotomicFieldTwoPow_iff n y.val).mp y.property])
    simp [map_mul, Complex.mul_re, hxim, hyim]
  map_zero' := by simp
  map_add' _ _ := by simp
  commutes' r := by
    change (twoPowComplexEmbedding n (algebraMap ℚ (CyclotomicField (2 ^ n) ℚ) r)).re =
      algebraMap ℚ ℝ r
    rw [AlgHom.commutes]; simp

lemma realTwoPowEmbedding_apply (n : ℕ) (x : realCyclotomicFieldTwoPow n) :
    realTwoPowEmbedding n x = (twoPowComplexEmbedding n x.val).re := rfl

/-- Compatibility of `realTwoPowEmbedding n` with `twoPowComplexEmbedding n`. -/
@[simp] theorem ofReal_realTwoPowEmbedding (n : ℕ) (x : realCyclotomicFieldTwoPow n) :
    ((realTwoPowEmbedding n x : ℝ) : ℂ) = twoPowComplexEmbedding n x.val :=
  Complex.conj_eq_iff_re.mp (by
    rw [← twoPowComplexEmbedding_complexConj,
      (mem_realCyclotomicFieldTwoPow_iff n x.val).mp x.property])

/-! ### 4. Mod-2 Quotient Rings and Parity Criteria -/

/-- The mod-`2` quotient ring `𝓞 (CyclotomicField (2 ^ n) ℚ) ⧸ (2)`. -/
noncomputable abbrev twoPowFullModTwo (n : ℕ) : Type :=
  𝓞 (CyclotomicField (2 ^ n) ℚ) ⧸ Ideal.span {(2 : 𝓞 (CyclotomicField (2 ^ n) ℚ))}

/-- The mod-`2` quotient ring `𝓞 (realCyclotomicFieldTwoPow n) ⧸ (2)`. -/
noncomputable abbrev twoPowModTwo (n : ℕ) : Type :=
  𝓞 (realCyclotomicFieldTwoPow n) ⧸ Ideal.span {(2 : 𝓞 (realCyclotomicFieldTwoPow n))}

/-- The canonical quotient map `𝓞 (CyclotomicField (2 ^ n) ℚ) →+* twoPowFullModTwo n`. -/
@[expose] noncomputable def twoPowFullModTwoMk (n : ℕ) :
    𝓞 (CyclotomicField (2 ^ n) ℚ) →+* twoPowFullModTwo n :=
  Ideal.Quotient.mk (Ideal.span {(2 : 𝓞 (CyclotomicField (2 ^ n) ℚ))})

lemma twoPowFullModTwoMk_def (n : ℕ) :
    twoPowFullModTwoMk n =
      Ideal.Quotient.mk (Ideal.span {(2 : 𝓞 (CyclotomicField (2 ^ n) ℚ))}) := rfl

/-- The canonical quotient map `𝓞 (realCyclotomicFieldTwoPow n) →+* twoPowModTwo n`. -/
@[expose] noncomputable def twoPowModTwoMk (n : ℕ) :
    𝓞 (realCyclotomicFieldTwoPow n) →+* twoPowModTwo n :=
  Ideal.Quotient.mk (Ideal.span {(2 : 𝓞 (realCyclotomicFieldTwoPow n))})

lemma twoPowModTwoMk_def (n : ℕ) :
    twoPowModTwoMk n =
      Ideal.Quotient.mk (Ideal.span {(2 : 𝓞 (realCyclotomicFieldTwoPow n))}) := rfl

/-- The natural ring homomorphism `twoPowModTwo n →+* twoPowFullModTwo n` induced by
`realRingOfIntegersMapTwoPow n`. -/
@[expose] noncomputable def twoPowModTwoIncl (n : ℕ) : twoPowModTwo n →+* twoPowFullModTwo n :=
  Ideal.Quotient.lift (Ideal.span {(2 : 𝓞 (realCyclotomicFieldTwoPow n))})
    ((twoPowFullModTwoMk n).comp (realRingOfIntegersMapTwoPow n)) (fun a ha ↦ by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
      rw [RingHom.comp_apply, map_mul, map_ofNat, twoPowFullModTwoMk_def,
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))

@[simp] theorem twoPowModTwoIncl_mk (n : ℕ) (x : 𝓞 (realCyclotomicFieldTwoPow n)) :
    twoPowModTwoIncl n (twoPowModTwoMk n x) =
      twoPowFullModTwoMk n (realRingOfIntegersMapTwoPow n x) := rfl

/-- `twoPowFullModTwo n` has characteristic `2`. -/
instance instCharP_twoPowFullModTwo (n : ℕ) : CharP (twoPowFullModTwo n) 2 := by
  have h1_ne : (1 : twoPowFullModTwo n) ≠ 0 := fun h ↦ by
    rw [show (1 : twoPowFullModTwo n) = twoPowFullModTwoMk n 1 from (map_one _).symm,
      twoPowFullModTwoMk_def, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h
    obtain ⟨c, hc⟩ := h
    let i0 : Fin (twoPowIntegralPowerBasis n).dim := ⟨0, twoPowIntegralPowerBasis_dim_pos n⟩
    have hcoord := congrArg (fun z ↦ (twoPowIntegralPowerBasis n).basis.repr z i0) hc
    rw [show (1 : 𝓞 (CyclotomicField (2 ^ n) ℚ)) = (twoPowIntegralPowerBasis n).basis i0 by
        simp [i0, PowerBasis.basis_eq_pow],
      Module.Basis.repr_self, Finsupp.single_eq_same,
      show (2 : 𝓞 (CyclotomicField (2 ^ n) ℚ)) * c = (2 : ℤ) • c by simp [zsmul_eq_mul],
      map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at hcoord
    omega
  have h2_eq : ((2 : ℕ) : twoPowFullModTwo n) = 0 := by
    rw [show ((2 : ℕ) : twoPowFullModTwo n) = twoPowFullModTwoMk n 2 by rw [map_ofNat]; rfl,
      twoPowFullModTwoMk_def, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  refine ⟨fun k ↦ ⟨fun hk ↦ ?_, fun ⟨m, hm⟩ ↦ by rw [hm, Nat.cast_mul, h2_eq, zero_mul]⟩⟩
  by_contra hndvd
  rw [show k = 2 * (k / 2) + 1 by omega, Nat.cast_add, Nat.cast_mul, h2_eq, zero_mul, zero_add,
    Nat.cast_one] at hk
  exact h1_ne hk

/-- `twoPowModTwoIncl n : twoPowModTwo n →+* twoPowFullModTwo n` is injective. -/
theorem twoPowModTwoIncl_injective (n : ℕ) : Function.Injective (twoPowModTwoIncl n) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  change twoPowModTwoIncl n (twoPowModTwoMk n x) = 0 at hq
  rw [twoPowModTwoIncl_mk, twoPowFullModTwoMk_def, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton] at hq
  obtain ⟨y, hy⟩ := hq
  have hy_mem : (y : CyclotomicField (2 ^ n) ℚ) ∈ realCyclotomicFieldTwoPow n := by
    have hcoe : ((x : realCyclotomicFieldTwoPow n) : CyclotomicField (2 ^ n) ℚ) =
        2 * (y : CyclotomicField (2 ^ n) ℚ) := by
      have h := congrArg (algebraMap (𝓞 (CyclotomicField (2 ^ n) ℚ))
        (CyclotomicField (2 ^ n) ℚ)) hy
      rwa [map_mul, map_ofNat] at h
    have hx_fix := (mem_realCyclotomicFieldTwoPow_iff n
      ((x : realCyclotomicFieldTwoPow n) : CyclotomicField (2 ^ n) ℚ)).mp x.val.property
    have hconj := hx_fix.symm.trans (congrArg (twoPowComplexConj n) hcoe)
    rw [map_mul, map_ofNat] at hconj
    exact (mem_realCyclotomicFieldTwoPow_iff n _).mpr <|
      mul_left_cancel₀ (by norm_num : (2 : CyclotomicField (2 ^ n) ℚ) ≠ 0) (hconj.symm.trans hcoe)
  let y_real : realCyclotomicFieldTwoPow n := ⟨(y : CyclotomicField (2 ^ n) ℚ), hy_mem⟩
  have hy_int : IsIntegral ℤ y_real :=
    isIntegral_algebraMap_iff.mp (show IsIntegral ℤ (algebraMap (realCyclotomicFieldTwoPow n)
      (CyclotomicField (2 ^ n) ℚ) y_real) from y.isIntegral_coe)
  obtain ⟨y_int, hy_int_eq⟩ :=
    (IsIntegralClosure.isIntegral_iff (A := 𝓞 (realCyclotomicFieldTwoPow n))).mp hy_int
  have hx_eq : x = 2 * y_int := realRingOfIntegersMapTwoPow_injective n <| by
    rw [map_mul, map_ofNat, hy]; congr 1
    exact RingOfIntegers.ext (congrArg Subtype.val hy_int_eq).symm
  change twoPowModTwoMk n x = 0
  rw [twoPowModTwoMk_def, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact ⟨y_int, hx_eq⟩

/-- `twoPowModTwo n` has characteristic `2`. -/
instance instCharP_twoPowModTwo (n : ℕ) : CharP (twoPowModTwo n) 2 :=
  ⟨fun k ↦ by rw [← (twoPowModTwoIncl_injective n).eq_iff, map_natCast, map_zero,
    CharP.cast_eq_zero_iff _ 2]⟩

/-- Parity criterion for vanishing in `twoPowFullModTwo n`: an element
`x : 𝓞 (CyclotomicField (2 ^ n) ℚ)` maps to `0` mod `2` iff every coordinate in
`twoPowIntegralPowerBasis n` is even. -/
theorem twoPowFullModTwoMk_eq_zero_iff (n : ℕ) (x : 𝓞 (CyclotomicField (2 ^ n) ℚ)) :
    twoPowFullModTwoMk n x = 0 ↔
      ∀ j : Fin (twoPowIntegralPowerBasis n).dim,
        Even ((twoPowIntegralPowerBasis n).basis.repr x j) := by
  rw [twoPowFullModTwoMk_def, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  let pb := twoPowIntegralPowerBasis n
  constructor
  · rintro ⟨c, rfl⟩ j
    rw [show (2 : 𝓞 (CyclotomicField (2 ^ n) ℚ)) * c = (2 : ℤ) • c by simp [zsmul_eq_mul],
      map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, even_iff_two_dvd]
    exact dvd_mul_right 2 _
  · intro hev
    let f : Fin pb.dim → ℤ := fun j ↦ (pb.basis.repr x j) / 2
    refine ⟨∑ j : Fin pb.dim, f j • pb.basis j, ?_⟩
    rw [show (2 : 𝓞 (CyclotomicField (2 ^ n) ℚ)) * ∑ j : Fin pb.dim, f j • pb.basis j =
      (2 : ℤ) • ∑ j : Fin pb.dim, f j • pb.basis j by simp [zsmul_eq_mul], Finset.smul_sum]
    conv_lhs => rw [← pb.basis.sum_repr x]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul]; congr 1
    obtain ⟨m, hm⟩ := even_iff_two_dvd.mp (hev j)
    change pb.basis.repr x j = 2 * ((pb.basis.repr x j) / 2)
    rw [hm, Int.mul_ediv_cancel_left m (by decide)]

/-- Parity criterion for mapping to `1` in `twoPowFullModTwo n`: an element
`x : 𝓞 (CyclotomicField (2 ^ n) ℚ)` maps to `1` mod `2` iff its constant coordinate in
`twoPowIntegralPowerBasis n` is odd and all higher coordinates are even. -/
theorem twoPowFullModTwoMk_eq_one_iff (n : ℕ) (x : 𝓞 (CyclotomicField (2 ^ n) ℚ)) :
    twoPowFullModTwoMk n x = 1 ↔
      Odd ((twoPowIntegralPowerBasis n).basis.repr x ⟨0, twoPowIntegralPowerBasis_dim_pos n⟩) ∧
      ∀ j : Fin (twoPowIntegralPowerBasis n).dim, j.val ≠ 0 →
        Even ((twoPowIntegralPowerBasis n).basis.repr x j) := by
  let pb := twoPowIntegralPowerBasis n
  let i0 : Fin pb.dim := ⟨0, twoPowIntegralPowerBasis_dim_pos n⟩
  have h1_eq : (1 : 𝓞 (CyclotomicField (2 ^ n) ℚ)) = pb.basis i0 := by
    simp [i0, PowerBasis.basis_eq_pow]
  rw [show (twoPowFullModTwoMk n x = 1) ↔ (twoPowFullModTwoMk n (x - 1) = 0) by
    rw [map_sub, map_one, sub_eq_zero], twoPowFullModTwoMk_eq_zero_iff]
  have hrepr (j : Fin pb.dim) :
      pb.basis.repr (x - 1) j = pb.basis.repr x j - if j = i0 then 1 else 0 := by
    rw [map_sub, sub_apply, h1_eq, Module.Basis.repr_self, Finsupp.single_apply]
  refine ⟨fun h ↦ ⟨?_, fun j hj ↦ ?_⟩, fun ⟨hodd, hev⟩ j ↦ ?_⟩
  · have h0 := h i0; rwa [hrepr i0, ite_eq_left rfl, Int.even_sub_one, Int.not_even_iff_odd] at h0
  · have hj_ne : j ≠ i0 := fun heq ↦ hj (by simpa [i0] using congrArg Fin.val heq)
    have hj0 := h j; rwa [hrepr j, ite_eq_right (fun h ↦ absurd h hj_ne), sub_zero] at hj0
  · rw [hrepr j]
    by_cases hj : j = i0
    · subst hj; rwa [ite_eq_left rfl, Int.even_sub_one, Int.not_even_iff_odd]
    · rw [ite_eq_right (fun h ↦ absurd h hj), sub_zero]
      exact hev j (fun hval ↦ hj (Fin.ext hval))

/-! ### 5. Gauss's 3-Power Generator Decomposition of `(ZMod (2 ^ n))ˣ` -/

/-- The unit `3` of `ZMod (2 ^ n)`. -/
@[expose] def unitThreeTwoPow (n : ℕ) : (ZMod (2 ^ n))ˣ :=
  ZMod.unitOfCoprime 3 ((by decide : Nat.Coprime 3 2).pow_right n)

lemma unitThreeTwoPow_def (n : ℕ) :
    unitThreeTwoPow n = ZMod.unitOfCoprime 3 ((by decide : Nat.Coprime 3 2).pow_right n) := rfl

@[simp] theorem coe_unitThreeTwoPow (n : ℕ) :
    ((unitThreeTwoPow n : (ZMod (2 ^ n))ˣ) : ZMod (2 ^ n)) = 3 := by simp [unitThreeTwoPow]

/-- For `n ≤ 1`, `unitThreeTwoPow n = 1`. -/
theorem unitThreeTwoPow_eq_one {n : ℕ} (hn : n ≤ 1) : unitThreeTwoPow n = 1 := by
  interval_cases n <;> decide

/-- Reduction along `2 ^ m ∣ 2 ^ n` preserves `unitThreeTwoPow`. -/
theorem unitsMap_unitThreeTwoPow {m n : ℕ} (h : 2 ^ m ∣ 2 ^ n) :
    ZMod.unitsMap h (unitThreeTwoPow n) = unitThreeTwoPow m := by
  ext
  rw [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass, coe_unitThreeTwoPow,
    coe_unitThreeTwoPow, map_ofNat]

/-- For `3 ≤ n`, the unit `3` in `(ZMod (2 ^ n))ˣ` has multiplicative order `2 ^ (n - 2)`. -/
theorem orderOf_unitThreeTwoPow (n : ℕ) (hn : 3 ≤ n) :
    orderOf (unitThreeTwoPow n) = 2 ^ (n - 2) := by
  obtain ⟨e, rfl⟩ : ∃ e, n = e + 3 := ⟨n - 3, by omega⟩
  have hord_sq : orderOf ((unitThreeTwoPow (e + 3)) ^ 2) = 2 ^ e := by
    have h := ZMod.orderOf_one_add_mul_prime_pow Nat.prime_two 3 (by decide) 1 (by decide) e
    have h9 : (1 + (2 : ℕ) ^ 3 * (1 : ℤ) : ZMod (2 ^ (e + 3))) = 9 := by norm_num
    rw [h9] at h
    rwa [← orderOf_units, Units.val_pow_eq_pow_val, coe_unitThreeTwoPow,
      show (3 : ZMod (2 ^ (e + 3))) ^ 2 = 9 by norm_num]
  have hdvd_pow : orderOf (unitThreeTwoPow (e + 3)) ∣ 2 ^ (e + 1) :=
    orderOf_dvd_iff_pow_eq_one.mpr (by
      rw [show 2 ^ (e + 1) = 2 * 2 ^ e by rw [pow_succ'], pow_mul, ← hord_sq, pow_orderOf_eq_one])
  have hndvd : ¬ orderOf (unitThreeTwoPow (e + 3)) ∣ 2 ^ e := fun h ↦ by
    have h1 : (unitThreeTwoPow (e + 3)) ^ (2 ^ e) = 1 := orderOf_dvd_iff_pow_eq_one.mp h
    cases e with
    | zero =>
      simp only [pow_zero, pow_one] at h1
      exact (by decide : unitThreeTwoPow 3 ≠ 1) h1
    | succ e' =>
      have hdvd := orderOf_dvd_iff_pow_eq_one.mpr
        (show ((unitThreeTwoPow (e' + 1 + 3)) ^ 2) ^ (2 ^ e') = 1 by rwa [← pow_mul, ← pow_succ'])
      rw [hord_sq] at hdvd
      have hle := Nat.le_of_dvd (Nat.two_pow_pos e') hdvd
      have hlt : 2 ^ e' < 2 ^ (e' + 1) := Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
      omega
  obtain ⟨k, hkle, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd_pow
  have hk_eq : k = e + 1 := by by_contra hne; exact hndvd (hk ▸ pow_dvd_pow 2 (by omega))
  rw [hk, hk_eq]; congr 1

/-- For `3 ≤ n`, `-1` does not lie in the cyclic subgroup generated by `unitThreeTwoPow n`
(note that for `n = 2`, `3 = -1` in `(ZMod 4)ˣ`). -/
theorem neg_one_notMem_zpowers_unitThreeTwoPow (n : ℕ) (hn : 3 ≤ n) :
    (-1 : (ZMod (2 ^ n))ˣ) ∉ Subgroup.zpowers (unitThreeTwoPow n) := by
  rintro ⟨k, hk⟩
  have h8 : 2 ^ 3 ∣ 2 ^ n := pow_dvd_pow 2 hn
  have hmap := congrArg (ZMod.unitsMap h8) hk
  rw [map_zpow, unitsMap_unitThreeTwoPow h8, ZMod.unitsMap_def, Units.map_neg_one] at hmap
  have h3sq : (unitThreeTwoPow 3) ^ 2 = 1 := by decide
  have hk_pow : (unitThreeTwoPow 3) ^ k = 1 ∨ (unitThreeTwoPow 3) ^ k = unitThreeTwoPow 3 := by
    rw [show k = 2 * (k / 2) + k % 2 by omega, zpow_add, zpow_mul, zpow_ofNat, h3sq,
      one_zpow, one_mul]
    rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with h0 | h1
    · left; simp [h0]
    · right; simp [h1]
  rw [hmap] at hk_pow
  rcases hk_pow with h1 | h3
  · exact (by decide : (-1 : (ZMod (2 ^ 3))ˣ) ≠ 1) h1
  · exact (by decide : (-1 : (ZMod (2 ^ 3))ˣ) ≠ unitThreeTwoPow 3) h3

private noncomputable def unitsTwoPowThreeHom (n : ℕ) (hn : 3 ≤ n) :
    Multiplicative (ZMod 2 × ZMod (2 ^ (n - 2))) →* (ZMod (2 ^ n))ˣ :=
  AddMonoidHom.toMultiplicativeLeft <|
    (ZMod.lift 2 ⟨zmultiplesHom _ (Additive.ofMul (-1)), by simp [← ofMul_zpow]⟩).coprod
    (ZMod.lift (2 ^ (n - 2)) ⟨zmultiplesHom _ (Additive.ofMul (unitThreeTwoPow n)), by
      have hpow : (unitThreeTwoPow n) ^ 2 ^ (n - 2) = 1 := by
        rw [← orderOf_unitThreeTwoPow n hn]; exact pow_orderOf_eq_one _
      simp only [zmultiplesHom_apply, ← ofMul_zpow, zpow_natCast, hpow, ofMul_one]⟩)

private theorem unitsTwoPowThreeHom_apply (n : ℕ) (hn : 3 ≤ n)
    (x : ZMod 2 × ZMod (2 ^ (n - 2))) :
    unitsTwoPowThreeHom n hn (ofAdd x) = (-1) ^ x.1.val * unitThreeTwoPow n ^ x.2.val := by
  obtain ⟨s, k⟩ := x
  conv_lhs => rw [show s = ((s.val : ℤ) : ZMod 2) by simp,
    show k = ((k.val : ℤ) : ZMod (2 ^ (n - 2))) by simp]
  simp only [unitsTwoPowThreeHom, AddMonoidHom.toMultiplicativeLeft_apply_apply, toAdd_ofAdd,
    AddMonoidHom.coprod_apply, ZMod.lift_coe, zmultiplesHom_apply]
  simp [-ZMod.natCast_val]

private theorem unitsTwoPowThreeHom_injective (n : ℕ) (hn : 3 ≤ n) :
    Function.Injective (unitsTwoPowThreeHom n hn) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  obtain ⟨⟨s, k⟩, rfl⟩ : ∃ y, ofAdd y = x := ⟨x.toAdd, rfl⟩
  rw [unitsTwoPowThreeHom_apply] at hx
  obtain rfl | rfl := (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) s
  · simp only [ZMod.val_zero, pow_zero, one_mul] at hx
    rw [← orderOf_dvd_iff_pow_eq_one, orderOf_unitThreeTwoPow n hn] at hx
    simpa [← ZMod.natCast_eq_zero_iff] using hx
  · rw [ZMod.val_one'' (by decide), pow_one] at hx
    refine absurd ?_ (neg_one_notMem_zpowers_unitThreeTwoPow n hn)
    rw [eq_inv_of_mul_eq_one_left hx]
    exact Subgroup.inv_mem _ (Subgroup.npow_mem_zpowers _ _)

private theorem unitsTwoPowThreeHom_bijective (n : ℕ) (hn : 3 ≤ n) :
    Function.Bijective (unitsTwoPowThreeHom n hn) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨unitsTwoPowThreeHom_injective n hn, ?_⟩
  rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow Nat.prime_two (by omega)]
  have hcard : Fintype.card (Multiplicative (ZMod 2 × ZMod (2 ^ (n - 2)))) =
      2 * 2 ^ (n - 2) := by simp [ZMod.card]
  rw [hcard, show 2 * 2 ^ (n - 2) = 2 ^ (n - 1) by
    rw [mul_comm, ← pow_succ, show n - 2 + 1 = n - 1 by omega]]; simp

/-- **Gauss's `3`-power decomposition of `(ZMod (2 ^ n))ˣ`**: for `3 ≤ n`, the unit group
`(ZMod (2 ^ n))ˣ` is isomorphic to `Multiplicative (ZMod 2 × ZMod (2 ^ (n - 2)))`, sending `-1`
to `(1, 0)` and `3` to `(0, 1)`; its inverse sends `(s, k)` to `(-1) ^ s * 3 ^ k`. -/
noncomputable def unitsTwoPowEquivThree (n : ℕ) (hn : 3 ≤ n) :
    (ZMod (2 ^ n))ˣ ≃* Multiplicative (ZMod 2 × ZMod (2 ^ (n - 2))) :=
  (MulEquiv.ofBijective _ (unitsTwoPowThreeHom_bijective n hn)).symm

@[simp] theorem unitsTwoPowEquivThree_symm_apply (n : ℕ) (hn : 3 ≤ n)
    (x : ZMod 2 × ZMod (2 ^ (n - 2))) :
    (unitsTwoPowEquivThree n hn).symm (ofAdd x) =
      (-1) ^ x.1.val * unitThreeTwoPow n ^ x.2.val := by
  rw [unitsTwoPowEquivThree, MulEquiv.symm_symm, MulEquiv.ofBijective_apply,
    unitsTwoPowThreeHom_apply]

/-- The inverse of `unitsTwoPowEquivThree` sends the classes of `s, k : ℕ` to
`(-1) ^ s * 3 ^ k`. -/
theorem unitsTwoPowEquivThree_symm_ofAdd_natCast (n : ℕ) (hn : 3 ≤ n) (s k : ℕ) :
    (unitsTwoPowEquivThree n hn).symm (ofAdd ((s : ZMod 2), (k : ZMod (2 ^ (n - 2))))) =
      (-1) ^ s * unitThreeTwoPow n ^ k := by
  have h3 : (unitThreeTwoPow n) ^ 2 ^ (n - 2) = 1 := by
    rw [← orderOf_unitThreeTwoPow n hn]; exact pow_orderOf_eq_one _
  rw [unitsTwoPowEquivThree_symm_apply, TauCeti.pow_val_natCast neg_one_sq,
    TauCeti.pow_val_natCast h3]

@[simp] theorem unitsTwoPowEquivThree_neg_one (n : ℕ) (hn : 3 ≤ n) :
    unitsTwoPowEquivThree n hn (-1) = ofAdd (1, 0) := by
  rw [← MulEquiv.eq_symm_apply, unitsTwoPowEquivThree_symm_apply, ZMod.val_one'' (by decide)]; simp

@[simp] theorem unitsTwoPowEquivThree_three (n : ℕ) (hn : 3 ≤ n) :
    unitsTwoPowEquivThree n hn (unitThreeTwoPow n) = ofAdd (0, 1) := by
  rw [← MulEquiv.eq_symm_apply, ← Nat.cast_zero, ← Nat.cast_one (R := ZMod (2 ^ (n - 2))),
    unitsTwoPowEquivThree_symm_ofAdd_natCast]; simp

/-! ### 6. Concrete `[Nontrivial]` Witnesses -/

/-- For `2 ≤ n`, `twoPowZeta n` does not lie in `realCyclotomicFieldTwoPow n`, separating
`K⁺` strictly from `K`. -/
theorem twoPowZeta_notMem_realCyclotomicFieldTwoPow (n : ℕ) (hn : 2 ≤ n) :
    twoPowZeta n ∉ realCyclotomicFieldTwoPow n := by
  rw [mem_realCyclotomicFieldTwoPow_iff, twoPowComplexConj_zeta]
  intro h
  have hsq : twoPowZeta n ^ 2 = 1 := by
    rw [sq, ← inv_mul_cancel₀ (twoPowZeta_ne_zero n)]; congr 1; exact h.symm
  exact (twoPowZeta_spec n).pow_ne_one_of_pos_of_lt (by decide)
    (lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) hn)) hsq

/-- `twoPowZeta 3 + (twoPowZeta 3)⁻¹` belongs to `realCyclotomicFieldTwoPow 3` and maps to
`√2` under `realTwoPowEmbedding 3`. -/
theorem exists_realCyclotomicFieldTwoPow_three_eq_sqrt_two :
    ∃ x : realCyclotomicFieldTwoPow 3,
      (x : CyclotomicField (2 ^ 3) ℚ) = twoPowZeta 3 + (twoPowZeta 3)⁻¹ ∧
      realTwoPowEmbedding 3 x = Real.sqrt 2 := by
  have hmem : twoPowZeta 3 + (twoPowZeta 3)⁻¹ ∈ realCyclotomicFieldTwoPow 3 := by
    rw [mem_realCyclotomicFieldTwoPow_iff, map_add, map_inv₀, twoPowComplexConj_zeta, inv_inv,
      add_comm]
  refine ⟨⟨twoPowZeta 3 + (twoPowZeta 3)⁻¹, hmem⟩, rfl, ?_⟩
  rw [realTwoPowEmbedding_apply, map_add, map_inv₀]
  have h8 := twoPowComplexEmbedding_zeta_pow_eighth 3 le_rfl
  simp only [Nat.sub_self, pow_zero, pow_one] at h8; rw [h8]
  have hinv : ((Real.sqrt 2 / 2 : ℂ) * (1 + Complex.I))⁻¹ =
      (Real.sqrt 2 / 2 : ℂ) * (1 - Complex.I) := by
    refine inv_eq_of_mul_eq_one_right ?_
    have hsq : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    rw [show (Real.sqrt 2 / 2 : ℂ) * (1 + Complex.I) * ((Real.sqrt 2 / 2 : ℂ) * (1 - Complex.I)) =
        ((Real.sqrt 2 : ℂ) ^ 2 / 4) * (1 - Complex.I ^ 2) by ring, hsq, Complex.I_sq]; norm_num
  rw [hinv, show (Real.sqrt 2 / 2 : ℂ) * (1 + Complex.I) +
      (Real.sqrt 2 / 2 : ℂ) * (1 - Complex.I) = (Real.sqrt 2 : ℂ) by ring, Complex.ofReal_re]

/-- `twoPowFullModTwo n` is nontrivial: `1 ≠ 0` in `twoPowFullModTwo n` for every `n : ℕ`. -/
theorem twoPowFullModTwo_one_ne_zero (n : ℕ) : (1 : twoPowFullModTwo n) ≠ 0 := fun h ↦
  Int.not_even_iff_odd.mpr ((twoPowFullModTwoMk_eq_one_iff n 1).mp (map_one _)).1
    ((twoPowFullModTwoMk_eq_zero_iff n 1).mp (by simpa using h)
      ⟨0, twoPowIntegralPowerBasis_dim_pos n⟩)

/-- `twoPowFullModTwo n` is a `Nontrivial` ring for every `n : ℕ`. -/
instance instNontrivial_twoPowFullModTwo (n : ℕ) : Nontrivial (twoPowFullModTwo n) :=
  ⟨⟨1, 0, twoPowFullModTwo_one_ne_zero n⟩⟩

/-- `twoPowModTwo n` is a `Nontrivial` ring for every `n : ℕ`. -/
instance instNontrivial_twoPowModTwo (n : ℕ) : Nontrivial (twoPowModTwo n) :=
  (twoPowModTwoIncl n).domain_nontrivial

/-- For `2 ≤ n`, `twoPowFullModTwoMk n (twoPowZetaInt n)` is neither `0` nor `1`,
witnessing a third element in `twoPowFullModTwo n`. -/
theorem twoPowFullModTwoMk_zetaInt_ne_zero_and_ne_one (n : ℕ) (hn : 2 ≤ n) :
    twoPowFullModTwoMk n (twoPowZetaInt n) ≠ 0 ∧
    twoPowFullModTwoMk n (twoPowZetaInt n) ≠ 1 := by
  have hdim : 2 ^ 1 ≤ (twoPowIntegralPowerBasis n).dim := by
    rw [twoPowIntegralPowerBasis_dim n (by omega)]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  let i1 : Fin (twoPowIntegralPowerBasis n).dim := ⟨1, by omega⟩
  have hcoord : (twoPowIntegralPowerBasis n).basis.repr (twoPowZetaInt n) i1 = 1 := by
    rw [show twoPowZetaInt n = (twoPowIntegralPowerBasis n).basis i1 by
      simp [i1, PowerBasis.basis_eq_pow], Module.Basis.repr_self, Finsupp.single_eq_same]
  refine ⟨fun h0 ↦ (by decide : ¬ Even (1 : ℤ)) (hcoord ▸
    (twoPowFullModTwoMk_eq_zero_iff n (twoPowZetaInt n)).mp h0 i1),
    fun h1 ↦ (by decide : ¬ Even (1 : ℤ)) (hcoord ▸
      ((twoPowFullModTwoMk_eq_one_iff n (twoPowZetaInt n)).mp h1).2 i1 Nat.one_ne_zero)⟩

/-- Comparison of `unitThreeTwoPow 4` with `TauCeti.ZMod.unitsTwoPowEquiv 2` on `(ZMod 16)ˣ`:
`3 = (-1) * 5 ^ 3` in `(ZMod 16)ˣ`, so `unitsTwoPowEquiv 2 (unitThreeTwoPow 4) = (1, 3)`. -/
theorem unitsTwoPowEquiv_unitThreeTwoPow_four :
    TauCeti.ZMod.unitsTwoPowEquiv 2 (unitThreeTwoPow 4) = ofAdd ((1 : ZMod 2), (3 : ZMod 4)) := by
  rw [← MulEquiv.eq_symm_apply, TauCeti.ZMod.unitsTwoPowEquiv_symm_apply]
  apply Units.ext
  simp only [Nat.reducePow, coe_unitThreeTwoPow, Nat.reduceAdd, Units.val_mul,
    Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, ZMod.coe_unitFive]
  decide

end NumberField.TwoPowerCyclotomic
