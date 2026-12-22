module

public import PaperLib.NumberTheory.TwoPowerCyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import TauCeti.NumberTheory.DirichletCharacter.Even

import PaperLib.NumberTheory.ClassFieldHecke.DedekindZeta
import PaperLib.NumberTheory.TwoPowerCyclotomic.DedekindRegulator
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.KroneckerWeber
import TauCeti.NumberTheory.NumberField.ClassNumber.SmallDiscriminant
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.Units.Regulator.Basic
import TauCeti.NumberTheory.NumberField.Units.Basic
import TauCeti.NumberTheory.NumberField.Units.Torsion

/-!
# Real Cyclotomic Units, Sinnott's Class Number Formula, and Weber's Conjecture

Constructs the real cyclotomic units `realCyclotomicUnitTwoPow n a ∈ (𝓞 K_n⁺)ˣ` for
`K_n⁺ = realCyclotomicFieldTwoPow n`, identifies `Gal(K_n⁺ / ℚ) →* ℂˣ` with
`TauCeti.DirichletCharacter.evenSubgroup ℂ (2 ^ n)`, proves the conductor–discriminant formula
for `|discr K_n⁺|`, establishes Sinnott's real class number formula `h(K_n⁺) = [(𝓞 K_n⁺)ˣ : C_n⁺]`
unconditionally for all `n : ℕ`, and defines Weber's conjecture with base cases `n ≤ 3`.

## Main declarations

- `realCyclotomicUnitTwoPow`, `realCyclotomicUnitTwoPow_one`, `realCyclotomicUnitTwoPow_neg`,
  `norm_twoPowComplexEmbedding_realCyclotomicUnitTwoPow`, `gal_realCyclotomicUnitTwoPow_eq_or_neg`,
  `norm_twoPowComplexEmbedding_gal_realCyclotomicUnitTwoPow`, `realCyclotomicUnitSubgroup`,
  `torsion_realCyclotomicFieldTwoPow_eq_zpowers_neg_one`.
- `galRealTwoPowCharEquivEvenDirichlet`, `natAbs_discr_realCyclotomicFieldTwoPow`,
  `galRealTwoPowEquivInfinitePlace`, `classNumber_realCyclotomicFieldTwoPow_eq_index`,
  `index_realCyclotomicUnitSubgroup_ne_zero`, `finiteIndex_realCyclotomicUnitSubgroup`.
- `WeberClassNumberConjectureAt`, `WeberClassNumberConjecture`,
  `weberClassNumberConjectureAt_iff_index_eq_one`, `weberClassNumberConjectureAt_of_le_three`,
  `weberClassNumberConjectureAt_iff_realCyclotomicUnitSubgroup_eq_top`,
  `realTwoPowEmbedding_realCyclotomicUnitTwoPow_three_unitThree`.

## References

* Rifkhat Zh. Aleeev, Olga V. Mitina, Aleksandra D. Godova, *Units of integral group rings of
  cyclic $2$-groups*, arXiv:2109.00717 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace NumberField.TwoPowerCyclotomic

open Complex Filter IntermediateField IsCyclotomicExtension.Rat IsDedekindDomain
open NumberField NumberField.InfinitePlace NumberField.Units
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped ComplexConjugate nonZeroDivisors NumberField Pointwise Real Topology

/-! ### 1. Real Cyclotomic Units and the Circular Unit Subgroup -/

private noncomputable abbrev twoPowUnitAngle (n : ℕ) (a : (ZMod (2 ^ n))ˣ) : ℂ :=
  2 * Real.pi * Complex.I * (((a : ZMod (2 ^ n)).val : ℝ) / (2 ^ n))

private lemma odd_val_unit_twoPow {n : ℕ} (hn : 1 ≤ n) (a : (ZMod (2 ^ n))ˣ) :
    2 * ((a : ZMod (2 ^ n)).val / 2) + 1 = (a : ZMod (2 ^ n)).val := by
  have : ¬ 2 ∣ (a : ZMod (2 ^ n)).val := fun h ↦
    absurd ((ZMod.val_coe_unit_coprime a).gcd_eq_one ▸ Nat.dvd_gcd h (dvd_pow_self 2 (by omega)))
      (by decide)
  omega

private lemma one_sub_twoPowZeta_ne_zero {n : ℕ} (hn : 1 ≤ n) :
    (1 : CyclotomicField (2 ^ n) ℚ) - twoPowZeta n ≠ 0 :=
  sub_ne_zero.mpr ((twoPowZeta_spec n).ne_one (one_lt_pow₀ (by decide) (by omega))).symm

private lemma norm_one_sub_exp_unit_twoPow_ne_zero {n : ℕ} (hn : 1 ≤ n) (a : (ZMod (2 ^ n))ˣ) :
    ‖1 - Complex.exp (twoPowUnitAngle n a)‖ ≠ 0 := by
  have : Fact (1 < 2 ^ n) := ⟨one_lt_pow₀ (by decide) (by omega)⟩
  refine norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun heq ↦ ?_)
  have hdvd := (Complex.isPrimitiveRoot_exp (2 ^ n) (Nat.two_pow_pos n).ne').dvd_of_pow_eq_one
    (a : ZMod (2 ^ n)).val (by
      rw [← exp_natCast_mul]; convert heq.symm using 2; dsimp only [twoPowUnitAngle]
      push_cast; ring)
  exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero fun h0 ↦ a.ne_zero ((ZMod.val_eq_zero _).mp h0))
    hdvd) (not_le.mpr (ZMod.val_lt _))

private lemma norm_one_sub_exp_div_twoPow_ne_zero {n : ℕ} (hn : 1 ≤ n) :
    ‖1 - Complex.exp (2 * Real.pi * Complex.I / (2 ^ n : ℂ))‖ ≠ 0 :=
  norm_ne_zero_iff.mpr <| sub_ne_zero.mpr <| by
    simpa [Nat.cast_pow] using ((Complex.isPrimitiveRoot_exp (2 ^ n)
      (Nat.two_pow_pos n).ne').ne_one (one_lt_pow₀ (by decide) (by omega))).symm

private lemma realCyclotomicUnitTwoPow_aux {n : ℕ} (hn : 1 ≤ n) (a : (ZMod (2 ^ n))ˣ) :
    ∃ u : (𝓞 (realCyclotomicFieldTwoPow n))ˣ,
      (((u : 𝓞 (realCyclotomicFieldTwoPow n)) : realCyclotomicFieldTwoPow n) :
          CyclotomicField (2 ^ n) ℚ) * (1 - twoPowZeta n) =
        (twoPowZeta n)⁻¹ ^ ((a : ZMod (2 ^ n)).val / 2) *
          (1 - twoPowZeta n ^ (a : ZMod (2 ^ n)).val) := by
  let K := CyclotomicField (2 ^ n) ℚ; let Kp := realCyclotomicFieldTwoPow n
  let ζ : K := twoPowZeta n; let m := (a : ZMod (2 ^ n)).val; let l := m / 2
  have hm_odd : 2 * l + 1 = m := odd_val_unit_twoPow hn a; have hζ0 := twoPowZeta_ne_zero n
  have hζO : algebraMap (𝓞 K) K (twoPowZetaInt n) = ζ := rfl
  let xO : 𝓞 K := (((twoPowZetaUnit n)⁻¹ ^ l : (𝓞 K)ˣ) : 𝓞 K) *
    ∑ i ∈ Finset.range m, twoPowZetaInt n ^ i
  have hx_coe : (xO : K) = ζ⁻¹ ^ l * ∑ i ∈ Finset.range m, ζ ^ i := by
    have hinv : algebraMap (𝓞 K) K ((twoPowZetaUnit n)⁻¹ : (𝓞 K)ˣ) = ζ⁻¹ := by
      rw [val_inv_twoPowZetaUnit, map_pow, hζO, twoPowZeta_inv_eq_pow_pred]
    change algebraMap (𝓞 K) K xO = _
    simp only [xO, map_mul, Units.val_pow_eq_pow_val, map_pow, map_sum, hζO, hinv]
  have hx_mul : (xO : K) * (1 - ζ) = ζ⁻¹ ^ l * (1 - ζ ^ m) := by
    rw [hx_coe, mul_assoc]; linear_combination -(ζ⁻¹ ^ l) * geom_sum_mul ζ m
  let b := ((a⁻¹ : (ZMod (2 ^ n))ˣ) : ZMod (2 ^ n)).val
  let yO : 𝓞 K := ((twoPowZetaUnit n ^ l : (𝓞 K)ˣ) : 𝓞 K) *
    ∑ j ∈ Finset.range b, (twoPowZetaInt n ^ m) ^ j
  have hxy_K : (xO : K) * (yO : K) = 1 :=
    mul_right_cancel₀ (one_sub_twoPowZeta_ne_zero hn) <| by
      have hy_coe : (yO : K) = ζ ^ l * ∑ j ∈ Finset.range b, (ζ ^ m) ^ j := by
        change algebraMap (𝓞 K) K yO = _
        simp only [yO, map_mul, Units.val_pow_eq_pow_val, val_twoPowZetaUnit, map_pow, map_sum, hζO]
      have hmb : (ζ ^ m) ^ b = ζ := by
        rw [← pow_mul]
        simpa using pow_eq_pow_of_modEq ((ZMod.natCast_eq_natCast_iff _ _ _).mp
          (show ((m * b : ℕ) : ZMod (2 ^ n)) = (1 : ℕ) by simp [m, b, ← Units.val_mul]))
          (twoPowZeta_pow_two_pow n)
      rw [show (xO : K) * (yO : K) * (1 - ζ) = (xO : K) * (1 - ζ) * (yO : K) by ring,
        hx_mul, hy_coe, show ζ⁻¹ ^ l * (1 - ζ ^ m) * (ζ ^ l * ∑ j ∈ Finset.range b, (ζ ^ m) ^ j) =
          (ζ⁻¹ * ζ) ^ l * ((1 - ζ ^ m) * ∑ j ∈ Finset.range b, (ζ ^ m) ^ j) by rw [mul_pow]; ring,
        inv_mul_cancel₀ hζ0, one_pow, one_mul,
        show (1 - ζ ^ m) * ∑ j ∈ Finset.range b, (ζ ^ m) ^ j = 1 - (ζ ^ m) ^ b by
          linear_combination -(geom_sum_mul (ζ ^ m) b), hmb, one_mul]
  have hx_mem : (xO : K) ∈ Kp := by
    rw [mem_realCyclotomicFieldTwoPow_iff, hx_coe, map_mul, map_pow, map_inv₀, map_sum,
      twoPowComplexConj_zeta, inv_inv, Finset.mul_sum, Finset.mul_sum,
      show ∑ i ∈ Finset.range m, ζ ^ l * (twoPowComplexConj n (ζ ^ i)) =
          ∑ i ∈ Finset.range m, ζ ^ ((l : ℤ) - (i : ℤ)) from Finset.sum_congr rfl fun i _ ↦ by
        rw [map_pow, twoPowComplexConj_zeta, ← zpow_natCast, ← zpow_natCast, inv_zpow',
          ← zpow_add₀ hζ0, sub_eq_add_neg], ← hm_odd, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have := Finset.mem_range.mp hi
    rw [show (l : ℤ) - ((2 * l + 1 - 1 - i : ℕ) : ℤ) = -(l : ℤ) + (i : ℤ) by omega,
      zpow_add₀ hζ0, zpow_neg, zpow_natCast, zpow_natCast, inv_pow]
  have hy_mem : (yO : K) ∈ Kp := eq_inv_of_mul_eq_one_right hxy_K ▸ Kp.inv_mem hx_mem
  let mkP (z : 𝓞 K) (hz : (z : K) ∈ Kp) : 𝓞 Kp :=
    ⟨⟨(z : K), hz⟩, (isIntegral_algHom_iff
        (Kp.val.restrictScalars ℤ) Kp.val.injective).mp z.property⟩
  have hxyP : mkP xO hx_mem * mkP yO hy_mem = 1 :=
    NumberField.RingOfIntegers.coe_injective (Subtype.ext hxy_K)
  exact ⟨⟨mkP xO hx_mem, mkP yO hy_mem, hxyP, mul_comm (mkP xO hx_mem) (mkP yO hy_mem) ▸ hxyP⟩,
    hx_mul⟩

/-- The standard real cyclotomic unit `ξ_a = ζ^{-⌊a.val / 2⌋} · (1 - ζ^{a.val}) / (1 - ζ)`
in `(𝓞 (realCyclotomicFieldTwoPow n))ˣ` for `1 ≤ n`, and `1` for `n = 0`. -/
noncomputable def realCyclotomicUnitTwoPow (n : ℕ) (a : (ZMod (2 ^ n))ˣ) :
    (𝓞 (realCyclotomicFieldTwoPow n))ˣ :=
  if h : 1 ≤ n then (realCyclotomicUnitTwoPow_aux h a).choose else 1

@[simp] theorem realCyclotomicUnitTwoPow_zero (a : (ZMod (2 ^ 0))ˣ) :
    realCyclotomicUnitTwoPow 0 a = 1 := by simp [realCyclotomicUnitTwoPow]

/-- Defining multiplicative relation for `realCyclotomicUnitTwoPow n a` when `1 ≤ n`. -/
theorem realCyclotomicUnitTwoPow_coe_mul_one_sub_zeta {n : ℕ} (hn : 1 ≤ n) (a : (ZMod (2 ^ n))ˣ) :
    (((realCyclotomicUnitTwoPow n a : 𝓞 (realCyclotomicFieldTwoPow n)) :
        realCyclotomicFieldTwoPow n) : CyclotomicField (2 ^ n) ℚ) * (1 - twoPowZeta n) =
      (twoPowZeta n)⁻¹ ^ ((a : ZMod (2 ^ n)).val / 2) *
        (1 - twoPowZeta n ^ (a : ZMod (2 ^ n)).val) := by
  simp only [realCyclotomicUnitTwoPow, hn, ↓reduceDIte]
  exact (realCyclotomicUnitTwoPow_aux hn a).choose_spec

/-- `realCyclotomicUnitTwoPow n 1 = 1` for every `n : ℕ`. -/
@[simp] theorem realCyclotomicUnitTwoPow_one (n : ℕ) : realCyclotomicUnitTwoPow n 1 = 1 := by
  by_cases hn : 1 ≤ n
  · refine Units.ext <| NumberField.RingOfIntegers.coe_injective <| Subtype.ext <|
      mul_right_cancel₀ (one_sub_twoPowZeta_ne_zero hn) ?_
    have : Fact (1 < 2 ^ n) := ⟨one_lt_pow₀ (by decide) (by omega)⟩
    rw [realCyclotomicUnitTwoPow_coe_mul_one_sub_zeta hn 1,
      show ((1 : (ZMod (2 ^ n))ˣ) : ZMod (2 ^ n)).val = 1 by simpa using ZMod.val_one (2 ^ n)]
    simp
  · obtain rfl : n = 0 := by omega
    exact realCyclotomicUnitTwoPow_zero 1

/-- Negating the index leaves `realCyclotomicUnitTwoPow n` unchanged. -/
@[simp] theorem realCyclotomicUnitTwoPow_neg (n : ℕ) (a : (ZMod (2 ^ n))ˣ) :
    realCyclotomicUnitTwoPow n (-a) = realCyclotomicUnitTwoPow n a := by
  by_cases hn2 : 2 ≤ n
  · have hn1 : 1 ≤ n := by omega
    have : Fact (1 < 2 ^ n) := ⟨one_lt_pow₀ (by decide) (by omega)⟩
    let ζ : CyclotomicField (2 ^ n) ℚ := twoPowZeta n; have hζ0 := twoPowZeta_ne_zero n
    refine Units.ext <| NumberField.RingOfIntegers.coe_injective <| Subtype.ext <|
      mul_right_cancel₀ (one_sub_twoPowZeta_ne_zero hn1) ?_
    rw [realCyclotomicUnitTwoPow_coe_mul_one_sub_zeta hn1 (-a),
      realCyclotomicUnitTwoPow_coe_mul_one_sub_zeta hn1 a]
    set m := (a : ZMod (2 ^ n)).val; set l := m / 2
    have hm_odd := odd_val_unit_twoPow hn1 a; have hm_lt := ZMod.val_lt (a : ZMod (2 ^ n))
    have hneg : ((-a : (ZMod (2 ^ n))ˣ) : ZMod (2 ^ n)).val = 2 ^ n - m := by
      rw [Units.val_neg, ZMod.neg_val, ite_eq_right (fun h ↦ absurd h a.ne_zero)]
    have hpow2 : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hn1]
    rw [show ((-a : (ZMod (2 ^ n))ˣ) : ZMod (2 ^ n)).val / 2 = 2 ^ (n - 1) - 1 - l by
        rw [hneg]; omega, hneg]
    change ζ⁻¹ ^ (2 ^ (n - 1) - 1 - l) * (1 - ζ ^ (2 ^ n - m)) = ζ⁻¹ ^ l * (1 - ζ ^ m)
    rw [show ζ ^ (2 ^ n - m) = ζ ^ (-(m : ℤ)) by
        rw [← zpow_natCast, Nat.cast_sub hm_lt.le, sub_eq_add_neg, zpow_add₀ hζ0, zpow_natCast,
          twoPowZeta_pow_two_pow, one_mul],
      show ζ⁻¹ ^ (2 ^ (n - 1) - 1 - l) = -ζ ^ (l + 1) by
        rw [← zpow_natCast, inv_zpow', show -((2 ^ (n - 1) - 1 - l : ℕ) : ℤ) =
            -((2 ^ (n - 1) : ℕ) : ℤ) + ((l + 1 : ℕ) : ℤ) by omega,
          zpow_add₀ hζ0, zpow_neg, zpow_natCast, twoPowZeta_pow_half n hn1, inv_neg, inv_one,
          zpow_natCast, neg_one_mul],
      mul_sub, mul_one, neg_mul, sub_neg_eq_add, ← zpow_natCast ζ (l + 1), ← zpow_add₀ hζ0,
      show ((l + 1 : ℕ) : ℤ) + -(m : ℤ) = -(l : ℤ) by omega, mul_sub, mul_one, ← zpow_natCast,
      inv_zpow', ← zpow_natCast ζ m, ← zpow_add₀ hζ0,
      show -(l : ℤ) + (m : ℤ) = ((l + 1 : ℕ) : ℤ) by omega, zpow_natCast]; ring
  · rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
    · simp
    · exact congrArg (realCyclotomicUnitTwoPow 1) (Units.ext (by fin_cases a; decide))

/-- Complex absolute value of `realCyclotomicUnitTwoPow n a` under `twoPowComplexEmbedding n`. -/
theorem norm_twoPowComplexEmbedding_realCyclotomicUnitTwoPow {n : ℕ} (hn : 1 ≤ n)
    (a : (ZMod (2 ^ n))ˣ) :
    ‖twoPowComplexEmbedding n
        (((realCyclotomicUnitTwoPow n a : 𝓞 (realCyclotomicFieldTwoPow n)) :
          realCyclotomicFieldTwoPow n) : CyclotomicField (2 ^ n) ℚ)‖ =
      ‖1 - Complex.exp (2 * Real.pi * Complex.I * (((a : ZMod (2 ^ n)).val : ℝ) / (2 ^ n)))‖ /
        ‖1 - Complex.exp (2 * Real.pi * Complex.I / (2 ^ n))‖ := by
  have h1 := congrArg (fun x ↦ ‖twoPowComplexEmbedding n x‖)
    (realCyclotomicUnitTwoPow_coe_mul_one_sub_zeta hn a)
  simp only [map_mul, map_sub, map_one, map_pow, map_inv₀, twoPowComplexEmbedding_zeta,
    norm_mul, norm_pow, norm_inv] at h1
  rw [show ‖Complex.exp (2 * Real.pi * Complex.I / ((2 ^ n : ℕ) : ℂ))‖ = 1 by
        rw [show 2 * Real.pi * Complex.I / ((2 ^ n : ℕ) : ℂ) =
          ((2 * Real.pi / (2 ^ n : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _, inv_one, one_pow, one_mul,
      show Complex.exp (2 * Real.pi * Complex.I / ((2 ^ n : ℕ) : ℂ)) ^ (a : ZMod (2 ^ n)).val =
          Complex.exp (twoPowUnitAngle n a) by
        rw [← exp_natCast_mul]; congr 1; dsimp only [twoPowUnitAngle]; push_cast; ring,
      Nat.cast_pow, Nat.cast_ofNat] at h1
  exact (eq_div_iff (norm_one_sub_exp_div_twoPow_ne_zero hn)).mpr h1

/-- Galois action on `realCyclotomicUnitTwoPow n a`: `σ(ξ_a) = ± (ξ_{a * b} * ξ_b⁻¹)`. -/
theorem gal_realCyclotomicUnitTwoPow_eq_or_neg {n : ℕ} (hn : 1 ≤ n)
    (σ : Gal(CyclotomicField (2 ^ n) ℚ/ℚ)) (a : (ZMod (2 ^ n))ˣ) :
    let u := Units.map (MulSemiringAction.toRingEquiv Gal(realCyclotomicFieldTwoPow n/ℚ)
      (𝓞 (realCyclotomicFieldTwoPow n))
      (AlgEquiv.restrictNormalHom (realCyclotomicFieldTwoPow n) σ)).toRingHom
      (realCyclotomicUnitTwoPow n a)
    let v := realCyclotomicUnitTwoPow n (a * galEquivZMod (2 ^ n) (CyclotomicField (2 ^ n) ℚ) σ) *
      (realCyclotomicUnitTwoPow n (galEquivZMod (2 ^ n) (CyclotomicField (2 ^ n) ℚ) σ))⁻¹
    u = v ∨ u = -v := by
  intro u v; let K := CyclotomicField (2 ^ n) ℚ; let Kp := realCyclotomicFieldTwoPow n
  let ζ : K := twoPowZeta n; let b := galEquivZMod (2 ^ n) K σ
  have hcoe_u : (((u : 𝓞 Kp) : Kp) : K) = σ (((realCyclotomicUnitTwoPow n a : 𝓞 Kp) : Kp) : K) :=
    (congrArg Kp.val (integralClosure.coe_smul (AlgEquiv.restrictNormalHom Kp σ) _)).trans
      (AlgEquiv.restrictNormalHom_apply Kp σ _)
  set ma := (a : ZMod (2 ^ n)).val; set mb := (b : ZMod (2 ^ n)).val
  set mab := ((a * b : (ZMod (2 ^ n))ˣ) : ZMod (2 ^ n)).val
  set la := ma / 2; set lb := mb / 2; set lab := mab / 2
  have hσa : σ (((realCyclotomicUnitTwoPow n a : 𝓞 Kp) : Kp) : K) * (1 - ζ ^ mb) =
      (ζ ^ mb)⁻¹ ^ la * (1 - ζ ^ (mb * ma)) := by
    have h := congrArg σ (realCyclotomicUnitTwoPow_coe_mul_one_sub_zeta hn a)
    simp only [map_mul, map_sub, map_one, map_pow, map_inv₀] at h
    rwa [show σ (twoPowZeta n) = ζ ^ mb from gal_twoPowZeta_eq n σ, ← pow_mul] at h
  have hmod : mb * ma ≡ mab [MOD 2 ^ n] :=
    (ZMod.natCast_eq_natCast_iff _ _ (2 ^ n)).mp (by simp [ma, mb, mab, mul_comm])
  obtain ⟨k, hk⟩ : ((2 ^ (n - 1) : ℕ) : ℤ) ∣ ((lab : ℤ) - ((mb * la + lb : ℕ) : ℤ)) := by
    have hdvd := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hmod)
    have hpow2 : ((2 ^ n : ℕ) : ℤ) = 2 * ((2 ^ (n - 1) : ℕ) : ℤ) := by
      exact_mod_cast (show 2 ^ n = 2 * 2 ^ (n - 1) by
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hn])
    have : (2 : ℤ) * la + 1 = ma := by exact_mod_cast odd_val_unit_twoPow hn a
    have : (2 : ℤ) * lb + 1 = mb := by exact_mod_cast odd_val_unit_twoPow hn b
    have : (2 : ℤ) * lab + 1 = mab := by exact_mod_cast odd_val_unit_twoPow hn (a * b)
    rw [hpow2, show (mab : ℤ) - ((mb * ma : ℕ) : ℤ) = 2 * ((lab : ℤ) - ((mb * la + lb : ℕ) : ℤ))
      by push_cast; nlinarith] at hdvd
    exact (Int.mul_dvd_mul_iff_left (by decide : (2 : ℤ) ≠ 0)).mp hdvd
  have hprod' : (((u * realCyclotomicUnitTwoPow n b : (𝓞 Kp)ˣ) : 𝓞 Kp) : K) =
      (-1 : K) ^ k * (((realCyclotomicUnitTwoPow n (a * b) : 𝓞 Kp) : Kp) : K) :=
    mul_right_cancel₀ (one_sub_twoPowZeta_ne_zero hn) <| by
      rw [show (((u * realCyclotomicUnitTwoPow n b : (𝓞 Kp)ˣ) : 𝓞 Kp) : K) * (1 - ζ) =
          (ζ⁻¹ ^ lb * (ζ ^ mb)⁻¹ ^ la) * (1 - ζ ^ (mb * ma)) by
        push_cast; rw [hcoe_u, mul_assoc, realCyclotomicUnitTwoPow_coe_mul_one_sub_zeta hn b]
        linear_combination ζ⁻¹ ^ lb * hσa,
        show ζ⁻¹ ^ lb * (ζ ^ mb)⁻¹ ^ la = (-1 : K) ^ k * ζ⁻¹ ^ lab by
          rw [← inv_pow, ← pow_mul, ← pow_add, add_comm lb (mb * la), ← zpow_natCast, inv_zpow',
            show -((mb * la + lb : ℕ) : ℤ) = ((2 ^ (n - 1) : ℕ) : ℤ) * k + -(lab : ℤ) by linarith,
            zpow_add₀ (twoPowZeta_ne_zero n), zpow_mul, zpow_natCast, twoPowZeta_pow_half n hn,
            zpow_neg, zpow_natCast, inv_pow],
        pow_eq_pow_of_modEq hmod (twoPowZeta_pow_two_pow n), mul_assoc,
        ← realCyclotomicUnitTwoPow_coe_mul_one_sub_zeta hn (a * b)]; ring
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · left; rw [show (-1 : K) ^ (m + m) = 1 by rw [show m + m = 2 * m by ring, zpow_mul]; norm_num,
      one_mul] at hprod'
    exact eq_mul_inv_iff_mul_eq.mpr
      (Units.ext (NumberField.RingOfIntegers.coe_injective (Subtype.ext hprod')))
  · right; rw [show (-1 : K) ^ (2 * m + 1) = -1 by rw [zpow_add₀ (by norm_num), zpow_mul]; norm_num,
      neg_one_mul] at hprod'
    rw [show (-v : (𝓞 Kp)ˣ) = (-realCyclotomicUnitTwoPow n (a * b)) *
      (realCyclotomicUnitTwoPow n b)⁻¹ from Units.ext (by dsimp only [v, b, K]; simp)]
    exact eq_mul_inv_iff_mul_eq.mpr
      (Units.ext (NumberField.RingOfIntegers.coe_injective (Subtype.ext (by simpa using hprod'))))

/-- Norm of `twoPowComplexEmbedding n (σ (realCyclotomicUnitTwoPow n a))`. -/
theorem norm_twoPowComplexEmbedding_gal_realCyclotomicUnitTwoPow {n : ℕ} (hn : 1 ≤ n)
    (σ : Gal(CyclotomicField (2 ^ n) ℚ/ℚ)) (a : (ZMod (2 ^ n))ˣ) :
    ‖twoPowComplexEmbedding n
        ((AlgEquiv.restrictNormalHom (realCyclotomicFieldTwoPow n) σ
          ((realCyclotomicUnitTwoPow n a : 𝓞 (realCyclotomicFieldTwoPow n)) :
            realCyclotomicFieldTwoPow n) : realCyclotomicFieldTwoPow n) :
          CyclotomicField (2 ^ n) ℚ)‖ =
      ‖twoPowComplexEmbedding n
          (((realCyclotomicUnitTwoPow n (a * galEquivZMod (2 ^ n) (CyclotomicField (2 ^ n) ℚ) σ) :
            𝓞 (realCyclotomicFieldTwoPow n)) : realCyclotomicFieldTwoPow n) :
            CyclotomicField (2 ^ n) ℚ)‖ /
        ‖twoPowComplexEmbedding n
          (((realCyclotomicUnitTwoPow n (galEquivZMod (2 ^ n) (CyclotomicField (2 ^ n) ℚ) σ) :
            𝓞 (realCyclotomicFieldTwoPow n)) : realCyclotomicFieldTwoPow n) :
            CyclotomicField (2 ^ n) ℚ)‖ := by
  let K := CyclotomicField (2 ^ n) ℚ; let Kp := realCyclotomicFieldTwoPow n
  let f : (𝓞 Kp)ˣ → K := fun w ↦ (((w : 𝓞 Kp) : Kp) : K)
  have hf_mul (x y : (𝓞 Kp)ˣ) : f (x * y) = f x * f y := by simp [f]
  have hf_neg (x : (𝓞 Kp)ˣ) : f (-x) = -f x := by simp [f]
  have hf_inv (x : (𝓞 Kp)ˣ) : f x⁻¹ = (f x)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [← hf_mul, mul_inv_cancel]; simp [f])
  have hcoe : f (Units.map (MulSemiringAction.toRingEquiv Gal(Kp/ℚ) (𝓞 Kp)
      (AlgEquiv.restrictNormalHom Kp σ)).toRingHom (realCyclotomicUnitTwoPow n a)) =
      ((AlgEquiv.restrictNormalHom Kp σ ((realCyclotomicUnitTwoPow n a : 𝓞 Kp) : Kp) : Kp) : K) :=
    congrArg Kp.val (integralClosure.coe_smul (AlgEquiv.restrictNormalHom Kp σ) _)
  rw [← hcoe]
  rcases gal_realCyclotomicUnitTwoPow_eq_or_neg hn σ a with h | h
  · rw [h, hf_mul, hf_inv, map_mul, map_inv₀, norm_mul, norm_inv, div_eq_mul_inv]
  · rw [h, hf_neg, hf_mul, hf_inv, map_neg, norm_neg, map_mul, map_inv₀, norm_mul, norm_inv,
      div_eq_mul_inv]

/-- The subgroup of real cyclotomic units `C_n⁺ ≤ (𝓞 (realCyclotomicFieldTwoPow n))ˣ`. -/
@[expose] noncomputable def realCyclotomicUnitSubgroup (n : ℕ) :
    Subgroup (𝓞 (realCyclotomicFieldTwoPow n))ˣ :=
  Subgroup.closure (Set.range (realCyclotomicUnitTwoPow n)) ⊔
    NumberField.Units.torsion (realCyclotomicFieldTwoPow n)

lemma realCyclotomicUnitSubgroup_def (n : ℕ) :
    realCyclotomicUnitSubgroup n =
      Subgroup.closure (Set.range (realCyclotomicUnitTwoPow n)) ⊔
        NumberField.Units.torsion (realCyclotomicFieldTwoPow n) := rfl

theorem realCyclotomicUnitTwoPow_mem_realCyclotomicUnitSubgroup (n : ℕ) (a : (ZMod (2 ^ n))ˣ) :
    realCyclotomicUnitTwoPow n a ∈ realCyclotomicUnitSubgroup n :=
  Subgroup.mem_sup_left (Subgroup.subset_closure ⟨a, rfl⟩)

theorem neg_one_mem_realCyclotomicUnitSubgroup (n : ℕ) :
    (-1 : (𝓞 (realCyclotomicFieldTwoPow n))ˣ) ∈ realCyclotomicUnitSubgroup n :=
  Subgroup.mem_sup_right <| by
    rw [torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]; exact ⟨2, by decide, by simp⟩

theorem realCyclotomicUnitSubgroup_le_iff (n : ℕ)
    {S : Subgroup (𝓞 (realCyclotomicFieldTwoPow n))ˣ} :
    realCyclotomicUnitSubgroup n ≤ S ↔
      (∀ a : (ZMod (2 ^ n))ˣ, realCyclotomicUnitTwoPow n a ∈ S) ∧
        NumberField.Units.torsion (realCyclotomicFieldTwoPow n) ≤ S := by
  rw [realCyclotomicUnitSubgroup_def, sup_le_iff, Subgroup.closure_le]; simp [Set.range_subset_iff]

/-- The torsion unit subgroup of `realCyclotomicFieldTwoPow n` is `Subgroup.zpowers (-1)`. -/
theorem torsion_realCyclotomicFieldTwoPow_eq_zpowers_neg_one (n : ℕ) :
    NumberField.Units.torsion (realCyclotomicFieldTwoPow n) = Subgroup.zpowers (-1) := by
  ext u; refine ⟨fun hu ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · rcases TauCeti.NumberField.Units.torsion_eq_one_or_neg_one_of_torsionOrder_eq_two
        (torsionOrder_realCyclotomicFieldTwoPow n) ⟨u, hu⟩ with h | h
    · change u = 1 at h; rw [h]; exact one_mem _
    · change u = -1 at h; rw [h]; exact Subgroup.mem_zpowers (-1)
  · rw [← hk, torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
    exact ⟨2, by decide, by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; simp⟩

/-! ### 2. Galois Characters, Discriminant Product, and Infinite Places -/

private lemma span_natCast_absNorm_rat (k : ℕ) : Ideal.absNorm (Ideal.span {(k : 𝓞 ℚ)}) = k := by
  rw [show Ideal.span {(k : 𝓞 ℚ)} = Ideal.map (Rat.ringOfIntegersEquiv.symm : ℤ ≃+* 𝓞 ℚ)
        (Ideal.span {(k : ℤ)}) by rw [Ideal.map_span, Set.image_singleton, map_natCast],
    Ideal.absNorm_map_of_ringEquiv Rat.ringOfIntegersEquiv.symm, Int.absNorm_span_singleton,
    Int.natAbs_natCast]

private lemma ker_restrictNormalHom_realCyclotomicFieldTwoPow (n : ℕ) :
    (AlgEquiv.restrictNormalHom (realCyclotomicFieldTwoPow n) :
        Gal(CyclotomicField (2 ^ n) ℚ/ℚ) →* Gal(realCyclotomicFieldTwoPow n/ℚ)).ker =
      Subgroup.zpowers (twoPowComplexConj n) := by
  let K := CyclotomicField (2 ^ n) ℚ
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {2 ^ n} ℚ _
  let res : @AlgEquiv ℚ K K _ _ _ _ DivisionRing.toRatAlgebra.toSMul
      DivisionRing.toRatAlgebra.toSMul →* Gal(realCyclotomicFieldTwoPow n/ℚ) :=
    AlgEquiv.restrictNormalHom (realCyclotomicFieldTwoPow n)
  let c : @AlgEquiv ℚ K K _ _ _ _ DivisionRing.toRatAlgebra.toSMul
      DivisionRing.toRatAlgebra.toSMul := twoPowComplexConj n
  change res.ker = Subgroup.zpowers c
  ext σ; rw [MonoidHom.mem_ker, Subgroup.mem_zpowers_iff]
  refine ⟨fun hσ ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
  · have hmem : σ ∈ (realCyclotomicFieldTwoPow n).fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]; intro x hx
      have h := AlgEquiv.restrictNormal_commutes σ (realCyclotomicFieldTwoPow n) ⟨x, hx⟩
      rw [show AlgEquiv.restrictNormal σ (realCyclotomicFieldTwoPow n) = 1 from hσ] at h
      exact h.symm
    rw [IntermediateField.fixingSubgroup_fixedField] at hmem
    change σ ∈ Subgroup.zpowers c at hmem
    rwa [Subgroup.mem_zpowers_iff] at hmem
  · subst hm; ext ⟨x, hx⟩
    exact (AlgEquiv.restrictNormal_commutes _ (realCyclotomicFieldTwoPow n) ⟨x, hx⟩).trans
      (hx ⟨_, ⟨m, rfl⟩⟩)

/-- Multiplicative equivalence between complex characters of `Gal(realCyclotomicFieldTwoPow n / ℚ)`
and even Dirichlet characters modulo `2 ^ n`. -/
noncomputable def galRealTwoPowCharEquivEvenDirichlet (n : ℕ) :
    (Gal(realCyclotomicFieldTwoPow n/ℚ) →* ℂˣ) ≃*
      TauCeti.DirichletCharacter.evenSubgroup ℂ (2 ^ n) := by
  let K := CyclotomicField (2 ^ n) ℚ; let Kp := realCyclotomicFieldTwoPow n
  have : IsAbelianGalois ℚ K := IsCyclotomicExtension.isAbelianGalois {2 ^ n} ℚ K
  have hn0 : (2 ^ n : ℕ) ≠ 0 := (Nat.two_pow_pos n).ne'
  let res : @AlgEquiv ℚ K K _ _ _ _ DivisionRing.toRatAlgebra.toSMul
      DivisionRing.toRatAlgebra.toSMul →* Gal(Kp/ℚ) := AlgEquiv.restrictNormalHom Kp
  let eGal := ratModulusEquivGal (2 ^ n) K; let eDir := ratDirichletEquiv (2 ^ n) hn0
  have hres_surj : Function.Surjective res := AlgEquiv.restrictNormalHom_surjective K
  let c : @AlgEquiv ℚ K K _ _ _ _ DivisionRing.toRatAlgebra.toSMul
      DivisionRing.toRatAlgebra.toSMul := twoPowComplexConj n
  have hker : res.ker = Subgroup.zpowers c := ker_restrictNormalHom_realCyclotomicFieldTwoPow n
  let toDir (χ : Gal(Kp/ℚ) →* ℂˣ) := eDir ((χ.comp res).comp eGal.toMonoidHom)
  have hgal_neg : eGal ((ratModulusEquivZMod (2 ^ n) hn0).symm (-1)) = c := by
    rw [ratModulusEquivGal_apply, MulEquiv.apply_symm_apply]; rfl
  have htoDir_even (χ : Gal(Kp/ℚ) →* ℂˣ) :
      toDir χ ∈ TauCeti.DirichletCharacter.evenSubgroup ℂ (2 ^ n) := by
    rw [DirichletCharacter.mem_evenSubgroup_iff, DirichletCharacter.Even]
    have h1 := ratDirichletEquiv_apply_coe ((χ.comp res).comp eGal.toMonoidHom) (-1)
    rw [Units.val_neg, Units.val_one] at h1
    have htriv : res c = 1 :=
      MonoidHom.mem_ker.mp (hker ▸ Subgroup.mem_zpowers c)
    exact h1.trans (by change (χ (res (eGal _)) : ℂ) = 1; rw [hgal_neg, htriv, map_one]; rfl)
  let invFun (ψ : TauCeti.DirichletCharacter.evenSubgroup ℂ (2 ^ n)) : Gal(Kp/ℚ) →* ℂˣ :=
    res.liftOfSurjective hres_surj ⟨(eDir.symm ψ.val).comp eGal.symm.toMonoidHom, by
      rw [hker, Subgroup.zpowers_le, MonoidHom.mem_ker]
      change (eDir.symm ψ.val) (eGal.symm c) = 1
      rw [← hgal_neg, MulEquiv.symm_apply_apply, ratDirichletEquiv_symm_apply,
        MulEquiv.apply_symm_apply]
      refine Units.ext ?_
      rw [Units.val_one, MulChar.coe_toUnitHom, Units.val_neg, Units.val_one]
      exact (DirichletCharacter.mem_evenSubgroup_iff _).mp ψ.property⟩
  have hinv_comp (ψ : TauCeti.DirichletCharacter.evenSubgroup ℂ (2 ^ n))
      (σ' : @AlgEquiv ℚ K K _ _ _ _ DivisionRing.toRatAlgebra.toSMul
        DivisionRing.toRatAlgebra.toSMul) :
      invFun ψ (res σ') = ((eDir.symm ψ.val).comp eGal.symm.toMonoidHom) σ' :=
    res.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hres_surj) _ σ'
  exact
    { toFun := fun χ ↦ ⟨toDir χ, htoDir_even χ⟩, invFun := invFun
      left_inv := fun χ ↦ MonoidHom.ext fun σ ↦ by
        obtain ⟨σ', rfl⟩ := hres_surj σ
        rw [show invFun ⟨toDir χ, htoDir_even χ⟩ (res σ') = _ from hinv_comp _ σ']
        change (eDir.symm (toDir χ)) (eGal.symm σ') = χ (res σ')
        simp only [toDir, MulEquiv.symm_apply_apply, MonoidHom.comp_apply,
          MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
      right_inv := fun ψ ↦ Subtype.ext <| by
        change eDir (((invFun ψ).comp res).comp eGal.toMonoidHom) = ψ.val
        have hcomp : ((invFun ψ).comp res).comp eGal.toMonoidHom = eDir.symm ψ.val :=
          MonoidHom.ext fun x ↦ by
            simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hinv_comp,
              MulEquiv.symm_apply_apply]
        rw [hcomp, MulEquiv.apply_symm_apply]
      map_mul' := fun χ₁ χ₂ ↦ Subtype.ext <| by
        change toDir (χ₁ * χ₂) = toDir χ₁ * toDir χ₂; simp only [toDir, ← map_mul]; congr 1 }

/-- Explicit evaluation of `galRealTwoPowCharEquivEvenDirichlet n χ` on units modulo `2 ^ n`. -/
theorem galRealTwoPowCharEquivEvenDirichlet_apply_coe (n : ℕ)
    (χ : Gal(realCyclotomicFieldTwoPow n/ℚ) →* ℂˣ) (a : (ZMod (2 ^ n))ˣ) :
    (galRealTwoPowCharEquivEvenDirichlet n χ).val (a : ZMod (2 ^ n)) =
      (χ (AlgEquiv.restrictNormalHom (realCyclotomicFieldTwoPow n)
        ((galEquivZMod (2 ^ n) (CyclotomicField (2 ^ n) ℚ)).symm a)) : ℂ) := by
  let K := CyclotomicField (2 ^ n) ℚ
  have hn0 : (2 ^ n : ℕ) ≠ 0 := (Nat.two_pow_pos n).ne'
  change (ratDirichletEquiv (2 ^ n) hn0 _) (a : ZMod (2 ^ n)) = _
  rw [ratDirichletEquiv_apply_coe]
  change (χ (AlgEquiv.restrictNormalHom (realCyclotomicFieldTwoPow n)
    (ratModulusEquivGal (2 ^ n) K ((ratModulusEquivZMod (2 ^ n) hn0).symm a))) : ℂ) = _
  rw [ratModulusEquivGal_apply, MulEquiv.apply_symm_apply]

private lemma galRealTwoPowCharEquivEvenDirichlet_ne_one {n : ℕ}
    {χ : Gal(realCyclotomicFieldTwoPow n/ℚ) →* ℂˣ} (hχ : χ ≠ 1) :
    (galRealTwoPowCharEquivEvenDirichlet n χ).val ≠ 1 := fun h ↦
  hχ <| (galRealTwoPowCharEquivEvenDirichlet n).injective <| Subtype.ext <| by
    rw [map_one, OneMemClass.coe_one]; exact h

private lemma card_galRealTwoPowChar {n : ℕ} (hn : 2 ≤ n)
    [Fintype (Gal(realCyclotomicFieldTwoPow n/ℚ) →* ℂˣ)] :
    Fintype.card (Gal(realCyclotomicFieldTwoPow n/ℚ) →* ℂˣ) = 2 ^ (n - 2) := by
  let Kp := realCyclotomicFieldTwoPow n; let G := Gal(Kp/ℚ)
  let cg : CommGroup G := { mul_comm := fun a b ↦ (algEquiv_commute_of_isAbelianGalois a b).eq }
  have : NeZero (Monoid.exponent G) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent G) :=
    ⟨⟨_, Complex.isPrimitiveRoot_exp _ NeZero.out⟩, rootsOfUnity.isCyclic ℂ _⟩
  rw [← Nat.card_eq_fintype_card,
    @CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G ℂ cg inferInstance _ _,
    IsGalois.card_aut_eq_finrank ℚ Kp, finrank_realCyclotomicFieldTwoPow n hn]

private lemma artinHeckeCharacter_realCyclotomicFieldTwoPow_eq_ofDirichlet {n : ℕ}
    (χ : Gal(realCyclotomicFieldTwoPow n/ℚ) →* ℂˣ) :
    artinHeckeCharacter ℚ (realCyclotomicFieldTwoPow n) χ =
      HeckeCharacter.ofDirichletCharacter (2 ^ n) (Nat.two_pow_pos n).ne'
        (galRealTwoPowCharEquivEvenDirichlet n χ).val := by
  let K := CyclotomicField (2 ^ n) ℚ; let Kp := realCyclotomicFieldTwoPow n
  have hn0 : (2 ^ n : ℕ) ≠ 0 := (Nat.two_pow_pos n).ne'
  have : IsAbelianGalois ℚ K := IsCyclotomicExtension.isAbelianGalois {2 ^ n} ℚ K
  rw [← artinHeckeCharacter_comp_restrictNormalHom ℚ K Kp.val χ,
    show Kp.val.restrictNormalHom = AlgEquiv.restrictNormalHom Kp from MonoidHom.ext fun σ ↦
      AlgEquiv.ext fun x ↦ Subtype.ext <| (Kp.val.restrictNormalHom_commutes σ x).trans
        (AlgEquiv.restrictNormalHom_apply Kp σ x).symm]
  refine ContinuousMonoidHom.ext fun c ↦ ?_
  rw [artinHeckeCharacter_apply,
    ideleClassArtinMap_eq_ratModulusEquivGal_rayClassQuotient (2 ^ n) K,
    HeckeCharacter.ofDirichletCharacter_eq_ofRayClassCharacter,
    HeckeCharacter.ofRayClassCharacter_apply]
  change (χ.comp (AlgEquiv.restrictNormalHom Kp)) (ratModulusEquivGal (2 ^ n) K _) =
    ((ratDirichletEquiv (2 ^ n) hn0).symm (galRealTwoPowCharEquivEvenDirichlet n χ).val) _
  rw [show (ratDirichletEquiv (2 ^ n) hn0).symm (galRealTwoPowCharEquivEvenDirichlet n χ).val =
    (χ.comp (AlgEquiv.restrictNormalHom Kp)).comp (ratModulusEquivGal (2 ^ n) K).toMonoidHom from
    MulEquiv.symm_apply_apply (ratDirichletEquiv (2 ^ n) hn0) _]; rfl

private lemma LFunction_twoPow_eq_primitiveCharacter {n : ℕ}
    {ψ : DirichletCharacter ℂ (2 ^ n)} (hψ_even : ψ.Even) (hψ_ne : ψ ≠ 1) (s : ℂ) :
    DirichletCharacter.LFunction ψ s =
      @DirichletCharacter.LFunction ψ.conductor ⟨ψ.conductor_ne_zero⟩ ψ.primitiveCharacter s := by
  obtain ⟨m, hm3, _, hcond⟩ := DirichletCharacter.conductor_twoPow_even_ne_one hψ_even hψ_ne
  have : NeZero ψ.conductor := ⟨ψ.conductor_ne_zero⟩
  have hψ0_ne : ψ.primitiveCharacter ≠ 1 := fun h0 ↦
    hψ_ne (by rw [← ψ.changeLevel_primitiveCharacter, h0, map_one])
  conv_lhs => rw [← ψ.changeLevel_primitiveCharacter]
  rw [DirichletCharacter.LFunction_changeLevel ψ.conductor_dvd_level ψ.primitiveCharacter
    (Or.inl hψ0_ne), Finset.prod_eq_one fun p hp ↦ by
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      obtain rfl : p = 2 := (Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp
        (hp_prime.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hp))
      have hnu : ¬ IsUnit ((2 : ℕ) : ZMod ψ.conductor) := fun hcop ↦ by
        rw [ZMod.isUnit_iff_coprime, hcond] at hcop
        have := hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (dvd_pow_self 2 (by omega))
        omega
      rw [MulChar.map_nonunit _ hnu, zero_mul, sub_zero], mul_one]

private lemma continuedLFunction_realCyclotomicFieldTwoPow_eq_dirichletLFunction {n : ℕ}
    {χ : Gal(realCyclotomicFieldTwoPow n/ℚ) →* ℂˣ} (hχ : χ ≠ 1) :
    continuedLFunctionOfWeight
        (primitiveArtinCharacter ℚ (realCyclotomicFieldTwoPow n) χ).character.toUnitaryIdealWeight
        1 =
      DirichletCharacter.LFunction (galRealTwoPowCharEquivEvenDirichlet n χ).val 1 := by
  set ψ := (galRealTwoPowCharEquivEvenDirichlet n χ).val
  have hψ_even : ψ.Even :=
    (DirichletCharacter.mem_evenSubgroup_iff _).mp
        (galRealTwoPowCharEquivEvenDirichlet n χ).property
  have hψ_ne : ψ ≠ 1 := galRealTwoPowCharEquivEvenDirichlet_ne_one hχ
  obtain ⟨m, hm3, _, hcond⟩ := DirichletCharacter.conductor_twoPow_even_ne_one hψ_even hψ_ne
  set f := ψ.conductor; have hf_ne := ψ.conductor_ne_zero; have : NeZero f := ⟨hf_ne⟩
  have : Fact (1 < f) := ⟨hcond ▸ one_lt_pow₀ (by decide) (by omega)⟩
  set ψ₀ : DirichletCharacter ℂ f := ψ.primitiveCharacter
  have hψ₀_even : ψ₀.Even := by
    have heq := ψ.primitiveCharacter_apply_of_isCoprime
      (isCoprime_one_left.neg_left : IsCoprime (-1 : ℤ) (2 ^ n : ℕ))
    simp only [Int.cast_neg, Int.cast_one] at heq; exact heq.trans hψ_even
  have hψ₀_ne : ψ₀ ≠ 1 := fun h0 ↦ hψ_ne <| by
    rw [← ψ.changeLevel_primitiveCharacter, show ψ.primitiveCharacter = 1 from h0, map_one]
  set prim := primitiveArtinCharacter ℚ (realCyclotomicFieldTwoPow n) χ
  have hhecke : HeckeCharacter.ofRayClassCharacter prim.conductor prim.character =
      HeckeCharacter.ofDirichletCharacter f hf_ne ψ₀ := by
    rw [ofRayClassCharacter_character_primitiveArtinCharacter,
      artinHeckeCharacter_realCyclotomicFieldTwoPow_eq_ofDirichlet]
    conv_rhs => rw [← HeckeCharacter.ofDirichletCharacter_changeLevel (n := 2 ^ n)
      (hn := (Nat.two_pow_pos n).ne') ψ.conductor_dvd_level ψ₀]
    rw [ψ.changeLevel_primitiveCharacter]
  have hcond_eq : prim.conductor = Modulus.spanNat ℚ f := by
    rw [show prim.conductor = (HeckeCharacter.ofDirichletCharacter f hf_ne ψ₀).conductor
        (HeckeCharacter.isFiniteOrder_ofDirichletCharacter ψ₀) by
      rw [conductor_primitiveArtinCharacter, ← conductor_artinHeckeCharacter χ
        (isFiniteOrder_artinHeckeCharacter ℚ (realCyclotomicFieldTwoPow n) χ)]
      congr 1; rw [← ofRayClassCharacter_character_primitiveArtinCharacter, hhecke]]
    exact Modulus.ext
      (by rw [HeckeCharacter.conductor_ofDirichletCharacter_finitePart_eq_span,
        ψ.primitiveCharacter_isPrimitive, Modulus.spanNat_finitePart])
      (by rw [(HeckeCharacter.conductor_ofDirichletCharacter_infinitePart_eq_empty_iff ψ₀).mpr
        hψ₀_even, Modulus.spanNat_infinitePart])
  have hdvd_mod : prim.conductor ∣ ratModulus f hf_ne := hcond_eq ▸ spanNat_dvd_ratModulus
  have hind : prim.character.induced hdvd_mod = (ratDirichletEquiv f hf_ne).symm ψ₀ :=
    HeckeCharacter.ofRayClassCharacter_injective (ratModulus f hf_ne) <| by
      rw [HeckeCharacter.ofRayClassCharacter_induced, hhecke,
        HeckeCharacter.ofDirichletCharacter_eq_ofRayClassCharacter]
  have hsupp_eq : prim.conductor.support = (ratModulus f hf_ne).support := by
    ext v; simp only [Modulus.mem_support_iff, hcond_eq, Modulus.spanNat_finitePart,
      ratModulus_finitePart]
  have hweight_eq (I : (Ideal (𝓞 ℚ))⁰) :
      prim.character.toUnitaryIdealWeight.toIdealArithmeticFunction I =
          ψ₀ (Ideal.absNorm I.val) := by
    rw [UnitaryIdealWeight.toIdealArithmeticFunction_apply,
      RayClassCharacter.val_toUnitaryIdealWeight]
    by_cases hpr : Ideal.IsPrimeTo I.val (prim.conductor.support : Set _)
    · rw [RayClassCharacter.toMultiplicativeIdealWeight_apply_of_isPrimeTo _ hpr]
      let J' : integralIdealsPrimeTo (ratModulus f hf_ne) :=
        ⟨I.val, NumberFieldArithmetic.mem_integralIdealsAway_iff.mpr
          (Ideal.isPrimeTo_iff.mp (hsupp_eq ▸ hpr))⟩
      rw [show (prim.character.onIdeals ⟨I.val, NumberFieldArithmetic.mem_integralIdealsAway_iff.mpr
              (Ideal.isPrimeTo_iff.mp hpr)⟩ : ℂ) =
            (((prim.character.induced hdvd_mod).onIdeals J') : ℂ) by
          rw [RayClassCharacter.onIdeals_induced]
          exact congrArg (fun x ↦ (prim.character.onIdeals x : ℂ))
            (Subtype.ext (coe_integralIdealsPrimeToInclusion hdvd_mod J').symm),
        hind, onIdeals_ratDirichletEquiv_symm]
    · rw [RayClassCharacter.toMultiplicativeIdealWeight_apply_of_not_isPrimeTo _ hpr]
      rw [Ideal.isPrimeTo_iff] at hpr; push Not at hpr
      obtain ⟨v, hv_supp, hv_dvd⟩ := hpr (nonZeroDivisors.ne_zero I.property)
      have hv_dvd_f : v.asIdeal ∣ Ideal.span {(f : 𝓞 ℚ)} := by
        have hv' := (Modulus.mem_support_iff prim.conductor v).mp hv_supp
        rwa [hcond_eq, Modulus.spanNat_finitePart] at hv'
      refine (MulChar.map_nonunit _ fun hcop ↦ ?_).symm
      rw [ZMod.isUnit_iff_coprime] at hcop
      exact Ideal.absNorm_eq_one_iff.not.mpr v.isPrime.ne_top <| Nat.dvd_one.mp <|
        hcop.gcd_eq_one ▸ Nat.dvd_gcd (Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hv_dvd))
          (span_natCast_absNorm_rat f ▸ Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hv_dvd_f))
  have hseries_eq (s : ℂ) (hs : 1 < s.re) :
      continuedLFunctionOfWeight prim.character.toUnitaryIdealWeight s =
        DirichletCharacter.LFunction ψ₀ s := by
    rw [continuedLFunctionOfWeight_eq_LSeries _ hs, DirichletCharacter.LFunction_eq_LSeries _ hs]
    congr 1; ext k
    rcases eq_or_ne k 0 with rfl | hk
    · simp [MulChar.map_zero]
    · rw [normCoeff_eq_sum_absNormFiber]; have hIk_norm := span_natCast_absNorm_rat k
      let Ik0 : (Ideal (𝓞 ℚ))⁰ := ⟨Ideal.span {(k : 𝓞 ℚ)}, mem_nonZeroDivisors_of_ne_zero
        fun hbot ↦ hk (by simpa [hbot] using hIk_norm.symm)⟩
      rw [show Ideal.absNormFiber (𝓞 ℚ) k = {Ik0} by
          ext J; rw [Ideal.mem_absNormFiber, Finset.mem_singleton]
          exact ⟨fun hJ ↦ Subtype.ext
            ((Rat.RingOfIntegers.ideal_span_absNorm_eq_self _).symm.trans (hJ ▸ rfl)),
            fun h ↦ h ▸ hIk_norm⟩, Finset.sum_singleton, hweight_eq Ik0, hIk_norm]
  have hcont {g : ℂ → ℂ} (hg : ContinuousAt g 1) :
      Tendsto (fun σ : ℝ ↦ g σ) (𝓝[>] 1) (𝓝 (g 1)) :=
    (hg.tendsto.comp (Complex.ofReal_one ▸ Complex.continuous_ofReal.tendsto 1)).mono_left
      nhdsWithin_le_nhds
  rw [tendsto_nhds_unique
    (hcont ((differentiableOn_continuedLFunctionOfWeight_primitiveArtinCharacter
      hχ).differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by simp))).continuousAt)
    ((hcont (DirichletCharacter.differentiable_LFunction hψ₀_ne 1).continuousAt).congr' <| by
      filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
      exact (hseries_eq σ (by simpa using hσ)).symm),
    ← LFunction_twoPow_eq_primitiveCharacter hψ_even hψ_ne 1]

/-- **Conductor–discriminant formula for `realCyclotomicFieldTwoPow n`**. -/
theorem natAbs_discr_realCyclotomicFieldTwoPow (n : ℕ)
    [Fintype (Gal(realCyclotomicFieldTwoPow n/ℚ) →* ℂˣ)]
    [DecidableEq (Gal(realCyclotomicFieldTwoPow n/ℚ) →* ℂˣ)] :
    (NumberField.discr (realCyclotomicFieldTwoPow n)).natAbs =
      ∏ χ ∈ Finset.univ.erase (1 : Gal(realCyclotomicFieldTwoPow n/ℚ) →* ℂˣ),
        (galRealTwoPowCharEquivEvenDirichlet n χ).val.conductor := by
  rw [← show Ideal.absNorm (relDiscr (𝓞 ℚ) (𝓞 (realCyclotomicFieldTwoPow n))) =
      (NumberField.discr (realCyclotomicFieldTwoPow n)).natAbs by
    rw [relDiscr_def, Ideal.absNorm_relNorm, TauCeti.differentIdeal_ringOfIntegers_rat_eq_int,
      NumberField.absNorm_differentIdeal (realCyclotomicFieldTwoPow n)
        (𝓞 (realCyclotomicFieldTwoPow n))], relDiscr_eq_prod_finiteConductor_artinHeckeCharacter,
    map_prod]
  simp_rw [artinHeckeCharacter_realCyclotomicFieldTwoPow_eq_ofDirichlet,
    ← HeckeCharacter.finitePart_conductor (HeckeCharacter.isFiniteOrder_ofDirichletCharacter _),
    HeckeCharacter.conductor_ofDirichletCharacter_finitePart_eq_span, span_natCast_absNorm_rat]
  rw [← Finset.mul_prod_erase Finset.univ _
    (Finset.mem_univ (1 : Gal(realCyclotomicFieldTwoPow n/ℚ) →* ℂˣ))]
  simp only [map_one, OneMemClass.coe_one, DirichletCharacter.conductor_one, one_mul]

/-- Bijection `Gal(realCyclotomicFieldTwoPow n / ℚ) ≃ InfinitePlace (realCyclotomicFieldTwoPow n)`
induced by `twoPowComplexEmbedding n`. -/
noncomputable def galRealTwoPowEquivInfinitePlace (n : ℕ) :
    Gal(realCyclotomicFieldTwoPow n/ℚ) ≃ InfinitePlace (realCyclotomicFieldTwoPow n) := by
  let Kp := realCyclotomicFieldTwoPow n
  let φ0 : Kp →+* ℂ := (twoPowComplexEmbedding n).toRingHom.comp Kp.val.toRingHom
  let toPlace : Gal(Kp/ℚ) → InfinitePlace Kp := fun σ ↦ InfinitePlace.mk (φ0.comp σ.toRingHom)
  refine Equiv.ofBijective toPlace ((Fintype.bijective_iff_injective_and_card toPlace).mpr ⟨?_, ?_⟩)
  · intro σ₁ σ₂ h; rw [InfinitePlace.mk_eq_iff] at h
    have hreal := ComplexEmbedding.isReal_iff.mp
      (IsTotallyReal.complexEmbedding_isReal (φ0.comp σ₁.toRingHom))
    ext x; exact congrArg Subtype.val
      (φ0.injective (RingHom.congr_fun (h.elim id (by rw [hreal]; exact id)) x))
  · rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      IsTotallyReal.nrComplexPlaces_eq_zero, add_zero, ← IsTotallyReal.finrank,
      ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]

@[simp] theorem galRealTwoPowEquivInfinitePlace_apply (n : ℕ)
    (σ : Gal(realCyclotomicFieldTwoPow n/ℚ)) (x : realCyclotomicFieldTwoPow n) :
    galRealTwoPowEquivInfinitePlace n σ x =
      ‖twoPowComplexEmbedding n ((σ x : realCyclotomicFieldTwoPow n) :
        CyclotomicField (2 ^ n) ℚ)‖ := by rfl

/-! ### 3. Sinnott's Real Class Number Formula -/

private lemma finrank_realCyclotomicFieldTwoPow_of_le_two {n : ℕ} (hn : n ≤ 2) :
    Module.finrank ℚ (realCyclotomicFieldTwoPow n) = 1 := by
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl
  · have h := Module.finrank_mul_finrank ℚ (realCyclotomicFieldTwoPow 0) (CyclotomicField (2 ^ 0) ℚ)
    rw [finrank_twoPowCyclotomic_zero] at h; exact (mul_eq_one.mp h).1
  · have h := Module.finrank_mul_finrank ℚ (realCyclotomicFieldTwoPow 1) (CyclotomicField (2 ^ 1) ℚ)
    rw [finrank_twoPowCyclotomic 1 le_rfl] at h; exact (mul_eq_one.mp h).1
  · simpa using finrank_realCyclotomicFieldTwoPow 2 le_rfl

private lemma classNumber_realCyclotomicFieldTwoPow_eq_one_of_le_two {n : ℕ} (hn : n ≤ 2) :
    NumberField.classNumber (realCyclotomicFieldTwoPow n) = 1 := by
  classical
  let Kp := realCyclotomicFieldTwoPow n; have hfin := finrank_realCyclotomicFieldTwoPow_of_le_two hn
  have : Subsingleton Gal(Kp/ℚ) :=
    (Nat.card_eq_one_iff_unique.mp (by rw [IsGalois.card_aut_eq_finrank ℚ Kp, hfin])).1
  have : Subsingleton (Gal(Kp/ℚ) →* ℂˣ) :=
    ⟨fun _ _ ↦ MonoidHom.ext fun σ ↦ by rw [Subsingleton.elim σ 1, map_one, map_one]⟩
  have : Fintype (Gal(Kp/ℚ) →* ℂˣ) := Fintype.ofFinite _
  have hdiscr : (NumberField.discr Kp).natAbs = 1 := by
    rw [natAbs_discr_realCyclotomicFieldTwoPow n,
      show Finset.univ.erase (1 : Gal(Kp/ℚ) →* ℂˣ) = ∅ by ext χ; simp [Subsingleton.elim χ 1],
      Finset.prod_empty]
  rw [NumberField.classNumber_eq_one_iff]
  refine NumberField.RingOfIntegers.isPrincipalIdealRing_of_abs_discr_lt ?_
  rw [show ((|NumberField.discr Kp| : ℤ) : ℝ) = 1 by rw [← Nat.cast_natAbs]; exact_mod_cast hdiscr,
    hfin, nrComplexPlaces_realCyclotomicFieldTwoPow]; norm_num

private noncomputable abbrev twoPowGalQuot (n : ℕ) :
    (ZMod (2 ^ n))ˣ →* Gal(realCyclotomicFieldTwoPow n/ℚ) :=
  (AlgEquiv.restrictNormalHom (realCyclotomicFieldTwoPow n)).comp
    (galEquivZMod (2 ^ n) (CyclotomicField (2 ^ n) ℚ)).symm.toMonoidHom

private lemma quotientMap_realTwoPow_eq_iff (n : ℕ) (a b : (ZMod (2 ^ n))ˣ) :
    twoPowGalQuot n a = twoPowGalQuot n b ↔ a = b ∨ a = -b := by
  have hq_neg1 : twoPowGalQuot n (-1) = 1 := by
    simp only [twoPowGalQuot, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      ← twoPowComplexConj_def]
    exact MonoidHom.mem_ker.mp
      (ker_restrictNormalHom_realCyclotomicFieldTwoPow n ▸ Subgroup.mem_zpowers _)
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun e ↦ e ▸ rfl) (fun e ↦ by
    rw [e, show -b = (-1) * b from Units.ext (by simp), map_mul, hq_neg1, one_mul])⟩
  let K := CyclotomicField (2 ^ n) ℚ
  let c : @AlgEquiv ℚ K K _ _ _ _ DivisionRing.toRatAlgebra.toSMul
      DivisionRing.toRatAlgebra.toSMul := twoPowComplexConj n
  have hker : (galEquivZMod (2 ^ n) K).symm (a * b⁻¹) ∈
      (AlgEquiv.restrictNormalHom (realCyclotomicFieldTwoPow n)).ker := by
    rw [MonoidHom.mem_ker]; change twoPowGalQuot n (a * b⁻¹) = 1
    rw [map_mul, map_inv, h, mul_inv_cancel]
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp
    (show (galEquivZMod (2 ^ n) K).symm (a * b⁻¹) ∈ Subgroup.zpowers c from
      ker_restrictNormalHom_realCyclotomicFieldTwoPow n ▸ hker)
  have hzn : a * b⁻¹ = (-1 : (ZMod (2 ^ n))ˣ) ^ m := by
    have := congrArg (galEquivZMod (2 ^ n) K) hm
    rw [map_zpow] at this
    have hc : galEquivZMod (2 ^ n) K c = -1 := by
      change galEquivZMod (2 ^ n) K (twoPowComplexConj n) = -1
      rw [twoPowComplexConj_def, MulEquiv.apply_symm_apply]
    rwa [hc, MulEquiv.apply_symm_apply, eq_comm] at this
  rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · left; rw [show k + k = 2 * k by ring, zpow_mul,
      show (-1 : (ZMod (2 ^ n))ˣ) ^ (2 : ℤ) = 1 by simp, one_zpow] at hzn
    exact mul_inv_eq_one.mp hzn
  · right; rw [zpow_add, zpow_mul, show (-1 : (ZMod (2 ^ n))ˣ) ^ (2 : ℤ) = 1 by simp,
      one_zpow, one_mul, zpow_one] at hzn
    exact (mul_inv_eq_iff_eq_mul.mp hzn).trans (Units.ext (by simp))

private lemma norm_one_sub_exp_neg_twoPow {n : ℕ} (hn : 1 ≤ n) (b : (ZMod (2 ^ n))ˣ) :
    ‖1 - Complex.exp (twoPowUnitAngle n (-b))‖ = ‖1 - Complex.exp (twoPowUnitAngle n b)‖ := by
  have : Fact (1 < 2 ^ n) := ⟨one_lt_pow₀ (by decide) (by omega)⟩
  have hexp : Complex.exp (twoPowUnitAngle n (-b)) = conj (Complex.exp (twoPowUnitAngle n b)) := by
    rw [← Complex.exp_conj, show twoPowUnitAngle n (-b) =
        conj (twoPowUnitAngle n b) + 2 * Real.pi * Complex.I by
      have hcast : ((((-b : (ZMod (2 ^ n))ˣ) : ZMod (2 ^ n)).val : ℝ) : ℂ) =
          ((2 : ℂ) ^ n) - (((b : ZMod (2 ^ n)).val : ℝ) : ℂ) := by
        rw [Units.val_neg, ZMod.neg_val, ite_eq_right (fun h ↦ absurd h b.ne_zero),
          Nat.cast_sub (ZMod.val_lt _).le]; push_cast; rfl
      simp only [twoPowUnitAngle, map_mul, map_div₀, map_pow, Complex.conj_ofReal, Complex.conj_I,
        map_ofNat]
      rw [hcast]; field_simp [pow_ne_zero n (two_ne_zero : (2 : ℂ) ≠ 0)]; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  conv_lhs => rw [hexp, ← map_one (starRingEnd ℂ), ← map_sub, Complex.norm_conj]

private lemma log_norm_one_sub_exp_eq_of_quotient_eq {n : ℕ} (hn : 1 ≤ n) {a b : (ZMod (2 ^ n))ˣ}
    (h : twoPowGalQuot n a = twoPowGalQuot n b) :
    Real.log ‖1 - Complex.exp (twoPowUnitAngle n a)‖ =
      Real.log ‖1 - Complex.exp (twoPowUnitAngle n b)‖ :=
  ((quotientMap_realTwoPow_eq_iff n a b).mp h).elim (fun e ↦ e ▸ rfl)
    (fun e ↦ e ▸ by rw [norm_one_sub_exp_neg_twoPow hn])

private lemma regOfFamily_realCyclotomicUnits_eq_prod {n : ℕ} (hn : 3 ≤ n)
    [Fintype (Gal(realCyclotomicFieldTwoPow n/ℚ) →* ℂˣ)]
    [DecidableEq (Gal(realCyclotomicFieldTwoPow n/ℚ) →* ℂˣ)]
    (rep : Gal(realCyclotomicFieldTwoPow n/ℚ) → (ZMod (2 ^ n))ˣ)
    (hrep : ∀ σ, twoPowGalQuot n (rep σ) = σ)
    (eRank : {w : InfinitePlace (realCyclotomicFieldTwoPow n) //
        w ≠ galRealTwoPowEquivInfinitePlace n 1} ≃
      Fin (NumberField.Units.rank (realCyclotomicFieldTwoPow n))) :
    let Kp := realCyclotomicFieldTwoPow n; let G := Gal(Kp/ℚ)
    let u : Fin (NumberField.Units.rank Kp) → (𝓞 Kp)ˣ := fun i ↦
      realCyclotomicUnitTwoPow n (rep ((galRealTwoPowEquivInfinitePlace n).symm (eRank.symm i).val))
    let f : G → ℝ := fun σ ↦ Real.log ‖1 - Complex.exp (twoPowUnitAngle n (rep σ))‖
    Subgroup.closure (Set.range u) ⊔ NumberField.Units.torsion Kp = realCyclotomicUnitSubgroup n ∧
      regOfFamily u =
        ∏ χ ∈ Finset.univ.erase (1 : G →* ℂˣ), ‖∑ σ : G, (χ σ : ℂ) * (f σ : ℂ)‖ := by
  classical
  intro Kp G u f
  have hn1 : 1 ≤ n := by omega
  let ePlace := galRealTwoPowEquivInfinitePlace n
  let cg : CommGroup G := { mul_comm := fun a b ↦ (algEquiv_commute_of_isAbelianGalois a b).eq }
  have hf_val (a : (ZMod (2 ^ n))ˣ) :
      Real.log ‖1 - Complex.exp (twoPowUnitAngle n a)‖ = f (twoPowGalQuot n a) :=
    log_norm_one_sub_exp_eq_of_quotient_eq hn1 (hrep (twoPowGalQuot n a)).symm
  refine ⟨le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right), ?_⟩
  · rw [Subgroup.closure_le]; rintro _ ⟨i, rfl⟩
    exact realCyclotomicUnitTwoPow_mem_realCyclotomicUnitSubgroup n _
  · rw [Subgroup.closure_le]; rintro _ ⟨a, rfl⟩
    by_cases hqa : twoPowGalQuot n a = 1
    · rcases (quotientMap_realTwoPow_eq_iff n a 1).mp (hqa.trans (map_one _).symm) with
        rfl | rfl <;> simp [one_mem]
    · let i := eRank ⟨ePlace (twoPowGalQuot n a), fun h ↦ hqa (ePlace.injective h)⟩
      have hui : u i = realCyclotomicUnitTwoPow n (rep (twoPowGalQuot n a)) := by
        simp [u, i, ePlace]
      rcases (quotientMap_realTwoPow_eq_iff n a _).mp (hrep (twoPowGalQuot n a)).symm with ha | ha
      · rw [ha, ← hui]; exact Subgroup.mem_sup_left (Subgroup.subset_closure ⟨i, rfl⟩)
      · rw [ha, realCyclotomicUnitTwoPow_neg, ← hui]
        exact Subgroup.mem_sup_left (Subgroup.subset_closure ⟨i, rfl⟩)
  · have hlog_place (τ σ : G) :
        Real.log (ePlace σ ((realCyclotomicUnitTwoPow n (rep τ) : 𝓞 Kp) : Kp)) =
          f (τ * σ) - f σ := by
      let σK := (galEquivZMod (2 ^ n) (CyclotomicField (2 ^ n) ℚ)).symm (rep σ)
      have hnorm := norm_twoPowComplexEmbedding_gal_realCyclotomicUnitTwoPow hn1 σK (rep τ)
      rw [show AlgEquiv.restrictNormalHom Kp σK = σ from hrep σ, MulEquiv.apply_symm_apply] at hnorm
      rw [galRealTwoPowEquivInfinitePlace_apply, hnorm,
        norm_twoPowComplexEmbedding_realCyclotomicUnitTwoPow hn1 (rep τ * rep σ),
        norm_twoPowComplexEmbedding_realCyclotomicUnitTwoPow hn1 (rep σ),
        div_div_div_cancel_right₀ (norm_one_sub_exp_div_twoPow_ne_zero hn1),
        Real.log_div (norm_one_sub_exp_unit_twoPow_ne_zero hn1 _)
          (norm_one_sub_exp_unit_twoPow_ne_zero hn1 _), hf_val, hf_val, map_mul, hrep τ, hrep σ]
    have hdet_reg := finrank_mul_regOfFamily_eq_det u (ePlace 1) eRank
    let Mreal : Matrix G G ℝ := Matrix.of fun τ σ ↦ if τ = 1 then (1 : ℝ) else f (τ * σ) - f σ
    have hMreal_eq : |(Matrix.of (fun i w : InfinitePlace Kp ↦
        if h : i = ePlace 1 then (w.mult : ℝ)
        else w.mult * Real.log (w (u (eRank ⟨i, h⟩))))).det| = |Mreal.det| := by
      rw [← Matrix.det_reindex_self ePlace.symm]; congr 2; ext τ σ
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, Equiv.symm_symm,
        IsTotallyReal.mult_eq, Nat.cast_one, one_mul, Mreal]
      by_cases hτ : τ = 1
      · subst hτ; simp
      · simp only [show ePlace τ ≠ ePlace 1 from fun h ↦ hτ (ePlace.injective h), hτ,
          ↓reduceDIte, ↓reduceIte, u, ePlace, Equiv.symm_apply_apply]; exact hlog_place τ σ
    have hM_norm : |Mreal.det| =
        ‖(Matrix.of fun τ σ : G ↦ if τ = 1 then (1 : ℂ) else ((f (τ * σ) - f σ : ℝ) : ℂ)).det‖ := by
      rw [show (Matrix.of fun τ σ : G ↦ if τ = 1 then (1 : ℂ) else ((f (τ * σ) - f σ : ℝ) : ℂ)) =
            Complex.ofRealHom.mapMatrix Mreal by
          ext τ σ; by_cases hτ : τ = 1 <;> simp [Mreal, hτ], ← RingHom.map_det Complex.ofRealHom]
      change |Mreal.det| = ‖(Mreal.det : ℂ)‖; rw [Complex.norm_real, Real.norm_eq_abs]
    have hcardG : (Module.finrank ℚ Kp : ℝ) = (Fintype.card G : ℝ) := by
      exact_mod_cast (IsGalois.card_aut_eq_finrank ℚ Kp).symm.trans Nat.card_eq_fintype_card
    rw [hMreal_eq, hM_norm, @Matrix.norm_det_dedekind_matrix G cg _ _ _ _ f, ← hcardG] at hdet_reg
    convert mul_left_cancel₀ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne') hdet_reg

private lemma classNumber_mul_regulator_realCyclotomicFieldTwoPow_eq_prod {n : ℕ} (hn : 3 ≤ n)
    [Fintype (Gal(realCyclotomicFieldTwoPow n/ℚ) →* ℂˣ)]
    [DecidableEq (Gal(realCyclotomicFieldTwoPow n/ℚ) →* ℂˣ)]
    (rep : Gal(realCyclotomicFieldTwoPow n/ℚ) → (ZMod (2 ^ n))ˣ)
    (hrep : ∀ σ, twoPowGalQuot n (rep σ) = σ) :
    let Kp := realCyclotomicFieldTwoPow n; let G := Gal(Kp/ℚ)
    let f : G → ℝ := fun σ ↦ Real.log ‖1 - Complex.exp (twoPowUnitAngle n (rep σ))‖
    (NumberField.classNumber Kp : ℝ) * regulator Kp =
      ∏ χ ∈ Finset.univ.erase (1 : G →* ℂˣ), ‖∑ σ : G, (χ σ : ℂ) * (f σ : ℂ)‖ := by
  classical
  intro Kp G f; have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hf_val (a : (ZMod (2 ^ n))ˣ) :
      Real.log ‖1 - Complex.exp (twoPowUnitAngle n a)‖ = f (twoPowGalQuot n a) :=
    log_norm_one_sub_exp_eq_of_quotient_eq hn1 (hrep (twoPowGalQuot n a)).symm
  have hratio := classNumber_mul_regulator_div_torsionOrder_ratio ℚ Kp
  have hsub_r1 : ((nrRealPlaces Kp : ℤ) - nrRealPlaces ℚ) = (2 ^ (n - 2) - 1 : ℕ) := by
    rw [nrRealPlaces_realCyclotomicFieldTwoPow n hn2,
      (IsTotallyReal.finrank ℚ).symm.trans (Module.finrank_self ℚ)]
    have : 1 ≤ 2 ^ (n - 2) := Nat.one_le_pow _ 2 (by decide)
    omega
  rw [Rat.classNumber_eq, regulator_rat_eq_one,
    TauCeti.NumberField.Units.torsionOrder_eq_two_of_isReal
      (IsTotallyReal.isReal (Classical.arbitrary (InfinitePlace ℚ))),
    torsionOrder_realCyclotomicFieldTwoPow n, NumberField.discr_rat,
    nrComplexPlaces_realCyclotomicFieldTwoPow, IsTotallyReal.nrComplexPlaces_eq_zero ℚ,
    sub_self, zpow_zero, mul_one, hsub_r1, zpow_natCast] at hratio
  simp only [Nat.cast_one, Int.cast_one, abs_one, div_one, mul_one] at hratio
  rw [show ((NumberField.classNumber Kp : ℝ) * regulator Kp / (2 : ℕ)) / (1 / (2 : ℕ)) =
    (NumberField.classNumber Kp : ℝ) * regulator Kp by push_cast; ring] at hratio
  let Lval (χ : G →* ℂˣ) : ℂ :=
    continuedLFunctionOfWeight (primitiveArtinCharacter ℚ Kp χ).character.toUnitaryIdealWeight 1
  rw [show (∏ᶠ χ : {χ : G →* ℂˣ // χ ≠ 1}, continuedLFunctionOfWeight
      (primitiveArtinCharacter ℚ Kp χ.val).character.toUnitaryIdealWeight 1).re =
    ∏ χ ∈ Finset.univ.erase (1 : G →* ℂˣ), ‖Lval χ‖ by
    rw [← norm_prod, ← (Finset.prod_subtype (Finset.univ.erase (1 : G →* ℂˣ))
        (p := fun χ : G →* ℂˣ ↦ χ ≠ 1) (fun _ ↦ by simp) Lval).symm,
      ← finprod_eq_prod_of_fintype, Complex.norm_eq_sqrt_sq_add_sq,
      im_finprod_continuedLFunction_primitiveArtinChar_one ℚ Kp, sq (0 : ℝ), mul_zero, add_zero,
      Real.sqrt_sq (re_finprod_continuedLFunction_primitiveArtinChar_one_pos ℚ Kp).le]] at hratio
  have hsqrt_discr : Real.sqrt |(NumberField.discr Kp : ℝ)| =
      ∏ χ ∈ Finset.univ.erase (1 : G →* ℂˣ),
        Real.sqrt ((galRealTwoPowCharEquivEvenDirichlet n χ).val.conductor : ℝ) := by
    rw [show |(NumberField.discr Kp : ℝ)| = ∏ χ ∈ Finset.univ.erase (1 : G →* ℂˣ),
        ((galRealTwoPowCharEquivEvenDirichlet n χ).val.conductor : ℝ) by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast,
        natAbs_discr_realCyclotomicFieldTwoPow n, Nat.cast_prod]]
    exact Finset.induction_on (Finset.univ.erase (1 : G →* ℂˣ)) (by simp) fun a s ha ih ↦ by
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Real.sqrt_mul (Nat.cast_nonneg _), ih]
  have htwo_pow : (2 : ℝ) ^ (2 ^ (n - 2) - 1) =
      ∏ _χ ∈ Finset.univ.erase (1 : G →* ℂˣ), (2 : ℝ) := by
    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      card_galRealTwoPowChar hn2]
  have hfactor (χ : G →* ℂˣ) (hχ : χ ≠ 1) :
      Real.sqrt ((galRealTwoPowCharEquivEvenDirichlet n χ).val.conductor : ℝ) / 2 * ‖Lval χ‖ =
        ‖∑ σ : G, (χ⁻¹ σ : ℂ) * (f σ : ℂ)‖ := by
    change Real.sqrt _ / 2 * ‖continuedLFunctionOfWeight _ 1‖ = _
    rw [continuedLFunction_realCyclotomicFieldTwoPow_eq_dirichletLFunction hχ]
    set ψ := (galRealTwoPowCharEquivEvenDirichlet n χ).val
    have hψ_even : ψ.Even :=
      (DirichletCharacter.mem_evenSubgroup_iff _).mp
        (galRealTwoPowCharEquivEvenDirichlet n χ).property
    have hsum2 : ∑ a : (ZMod (2 ^ n))ˣ, ψ⁻¹ (a : ZMod (2 ^ n)) *
          ((Real.log ‖1 - Complex.exp (twoPowUnitAngle n a)‖ : ℝ) : ℂ) =
        (2 : ℂ) * ∑ σ : G, (χ⁻¹ σ : ℂ) * (f σ : ℂ) := by
      have hψ_eq (a : (ZMod (2 ^ n))ˣ) :
          ψ⁻¹ (a : ZMod (2 ^ n)) = (χ⁻¹ (twoPowGalQuot n a) : ℂ) := by
        rw [show ψ⁻¹ = (galRealTwoPowCharEquivEvenDirichlet n χ⁻¹).val by
          change ((galRealTwoPowCharEquivEvenDirichlet n χ)⁻¹).val = _; rw [map_inv]]
        exact galRealTwoPowCharEquivEvenDirichlet_apply_coe n χ⁻¹ a
      simp_rw [hψ_eq, hf_val]
      rw [(Finset.sum_fiberwise_of_maps_to (g := twoPowGalQuot n)
        (fun _ _ ↦ Finset.mem_univ _) _).symm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      have hfilt : Finset.univ.filter (fun a ↦ twoPowGalQuot n a = σ) = {rep σ, -rep σ} := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        conv_lhs => rw [← hrep σ]
        exact quotientMap_realTwoPow_eq_iff n a (rep σ)
      have hne_neg : rep σ ≠ -rep σ := fun h ↦ by
        have h1 : (1 : ZMod (2 ^ n)) = -1 := by
          simpa [mul_inv_cancel] using congrArg (fun x : (ZMod (2 ^ n))ˣ ↦ ((x * (rep σ)⁻¹ : _) :
            ZMod (2 ^ n))) h
        have h2 : (2 : ZMod (2 ^ n)) = 0 := by linear_combination h1
        have hle := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 (2 ^ n)).mp h2)
        have : 2 ^ 3 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
        omega
      have hq_neg : twoPowGalQuot n (-rep σ) = σ :=
        ((quotientMap_realTwoPow_eq_iff n (-rep σ) (rep σ)).mpr (Or.inr rfl)).trans (hrep σ)
      rw [hfilt, Finset.sum_pair hne_neg, hq_neg, hrep σ]; ring
    have hnorm := DirichletCharacter.norm_sum_log_norm_twoPow hψ_even
      (galRealTwoPowCharEquivEvenDirichlet_ne_one hχ)
    rw [hsum2, norm_mul, Complex.norm_ofNat] at hnorm; linarith
  rw [hratio, hsqrt_discr, htwo_pow, ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib,
    Finset.prod_congr rfl fun χ hχ ↦ hfactor χ (Finset.mem_erase.mp hχ).1]
  have hinv_mem (χ : G →* ℂˣ) (hχ : χ ∈ Finset.univ.erase 1) : χ⁻¹ ∈ Finset.univ.erase 1 :=
    Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hχ).1 (inv_eq_one.mp h), Finset.mem_univ _⟩
  exact Finset.prod_nbij' (·⁻¹) (·⁻¹) hinv_mem hinv_mem (fun _ _ ↦ inv_inv _)
    (fun _ _ ↦ inv_inv _) (fun _ _ ↦ rfl)

/-- **Sinnott's Real Class Number Formula for `2`-power cyclotomic fields**: for every `n : ℕ`,
the class number of `realCyclotomicFieldTwoPow n` equals the index of
`realCyclotomicUnitSubgroup n` in `(𝓞 (realCyclotomicFieldTwoPow n))ˣ`. -/
theorem classNumber_realCyclotomicFieldTwoPow_eq_index (n : ℕ) :
    NumberField.classNumber (realCyclotomicFieldTwoPow n) =
      (realCyclotomicUnitSubgroup n).index := by
  by_cases hn : n ≤ 2
  · have hrank := NumberField.Units.rank_eq_zero_of_finrank_eq_one (realCyclotomicFieldTwoPow n)
      (finrank_realCyclotomicFieldTwoPow_of_le_two hn)
    have htop : realCyclotomicUnitSubgroup n = ⊤ := top_le_iff.mp
      ((TauCeti.NumberField.Units.torsion_eq_top_iff_rank_eq_zero.mpr hrank) ▸ le_sup_right)
    rw [htop, Subgroup.index_top, classNumber_realCyclotomicFieldTwoPow_eq_one_of_le_two hn]
  · classical
    have hn3 : 3 ≤ n := by omega
    let K := CyclotomicField (2 ^ n) ℚ; let Kp := realCyclotomicFieldTwoPow n
    have : IsAbelianGalois ℚ K := IsCyclotomicExtension.isAbelianGalois {2 ^ n} ℚ K
    have : Fintype (Gal(Kp/ℚ) →* ℂˣ) := Fintype.ofFinite _
    have hq_surj : Function.Surjective (twoPowGalQuot n) :=
      (AlgEquiv.restrictNormalHom_surjective K).comp (galEquivZMod (2 ^ n) K).symm.surjective
    let eRank := Fintype.equivOfCardEq <| show Fintype.card
        {w : InfinitePlace Kp // w ≠ galRealTwoPowEquivInfinitePlace n 1} =
        Fintype.card (Fin (NumberField.Units.rank Kp)) by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, NumberField.Units.rank,
        Fintype.card_fin]
    obtain ⟨hsub_eq, hreg_eq⟩ := regOfFamily_realCyclotomicUnits_eq_prod hn3
      (Function.surjInv hq_surj) (Function.surjInv_eq hq_surj) eRank
    have hprod_L := classNumber_mul_regulator_realCyclotomicFieldTwoPow_eq_prod hn3
      (Function.surjInv hq_surj) (Function.surjInv_eq hq_surj)
    exact_mod_cast (show (NumberField.classNumber Kp : ℝ) = (realCyclotomicUnitSubgroup n).index by
      rw [← hsub_eq, ← regOfFamily_div_regulator, hreg_eq, ← hprod_L,
        mul_div_cancel_right₀ _ (regulator_ne_zero Kp)])

/-- The circular unit subgroup `realCyclotomicUnitSubgroup n` has nonzero index for every `n`. -/
theorem index_realCyclotomicUnitSubgroup_ne_zero (n : ℕ) :
    (realCyclotomicUnitSubgroup n).index ≠ 0 :=
  classNumber_realCyclotomicFieldTwoPow_eq_index n ▸
    (NumberField.classNumber_pos (realCyclotomicFieldTwoPow n)).ne'

/-- `realCyclotomicUnitSubgroup n` has finite index in `(𝓞 (realCyclotomicFieldTwoPow n))ˣ`. -/
instance finiteIndex_realCyclotomicUnitSubgroup (n : ℕ) :
    (realCyclotomicUnitSubgroup n).FiniteIndex := ⟨index_realCyclotomicUnitSubgroup_ne_zero n⟩

/-! ### 4. Weber's Class Number Conjecture and Small-`n` Verification -/

/-- **Weber's Class Number Conjecture at level `n`**: `ℚ(ζ_{2^n})⁺` has class number `1`. -/
def WeberClassNumberConjectureAt (n : ℕ) : Prop :=
  NumberField.classNumber (realCyclotomicFieldTwoPow n) = 1

lemma weberClassNumberConjectureAt_def (n : ℕ) :
    WeberClassNumberConjectureAt n ↔
      NumberField.classNumber (realCyclotomicFieldTwoPow n) = 1 := Iff.rfl

/-- **Weber's Class Number Conjecture**: `ℚ(ζ_{2^n})⁺` has class number `1` for all `n : ℕ`. -/
def WeberClassNumberConjecture : Prop := ∀ n : ℕ, WeberClassNumberConjectureAt n

lemma weberClassNumberConjecture_def :
    WeberClassNumberConjecture ↔ ∀ n : ℕ, WeberClassNumberConjectureAt n := Iff.rfl

theorem weberClassNumberConjectureAt_iff_index_eq_one (n : ℕ) :
    WeberClassNumberConjectureAt n ↔ (realCyclotomicUnitSubgroup n).index = 1 := by
  rw [weberClassNumberConjectureAt_def, classNumber_realCyclotomicFieldTwoPow_eq_index n]

theorem weberClassNumberConjectureAt_iff_realCyclotomicUnitSubgroup_eq_top (n : ℕ) :
    WeberClassNumberConjectureAt n ↔ realCyclotomicUnitSubgroup n = ⊤ := by
  rw [weberClassNumberConjectureAt_iff_index_eq_one n, Subgroup.index_eq_one]

/-- The discriminant of `realCyclotomicFieldTwoPow 3 = ℚ(√2)` has absolute value `8`. -/
theorem natAbs_discr_realCyclotomicFieldTwoPow_three :
    (NumberField.discr (realCyclotomicFieldTwoPow 3)).natAbs = 8 := by
  classical
  let G := Gal(realCyclotomicFieldTwoPow 3/ℚ)
  have : Fintype (G →* ℂˣ) := Fintype.ofFinite _
  rw [natAbs_discr_realCyclotomicFieldTwoPow 3]
  obtain ⟨χ₀, hχ₀⟩ := Finset.card_eq_one.mp <| show (Finset.univ.erase (1 : G →* ℂˣ)).card = 1 by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      card_galRealTwoPowChar (n := 3) (by decide)]; norm_num
  have hχ₀_ne : χ₀ ≠ 1 := (Finset.mem_erase.mp (hχ₀ ▸ Finset.mem_singleton_self χ₀)).1
  obtain ⟨m, hm3, hm_le, hcond⟩ := DirichletCharacter.conductor_twoPow_even_ne_one
    ((DirichletCharacter.mem_evenSubgroup_iff _).mp
        (galRealTwoPowCharEquivEvenDirichlet 3 χ₀).property)
    (galRealTwoPowCharEquivEvenDirichlet_ne_one hχ₀_ne)
  rw [hχ₀, Finset.prod_singleton, hcond, show m = 3 by omega]; norm_num

/-- Unconditional verification of Weber's class number conjecture for `n ≤ 3`. -/
theorem weberClassNumberConjectureAt_of_le_three {n : ℕ} (hn : n ≤ 3) :
    WeberClassNumberConjectureAt n := by
  rw [weberClassNumberConjectureAt_def]
  by_cases hn2 : n ≤ 2
  · exact classNumber_realCyclotomicFieldTwoPow_eq_one_of_le_two hn2
  · obtain rfl : n = 3 := by omega
    rw [NumberField.classNumber_eq_one_iff]
    open TauCeti.NumberField in
    exact
      isPrincipalIdealRing_of_finrank_eq_two_of_nrComplexPlaces_eq_zero_of_natAbs_discr_le_fifteen
        (by simpa using finrank_realCyclotomicFieldTwoPow 3 (by decide))
        (nrComplexPlaces_realCyclotomicFieldTwoPow 3)
        (by rw [natAbs_discr_realCyclotomicFieldTwoPow_three]; decide)

/-- Concrete `[Nontrivial]` witness at `n = 3`: `realCyclotomicUnitTwoPow 3 (unitThreeTwoPow 3)`
maps to `1 + √2` under `realTwoPowEmbedding 3`. -/
theorem realTwoPowEmbedding_realCyclotomicUnitTwoPow_three_unitThree :
    realTwoPowEmbedding 3
        ((realCyclotomicUnitTwoPow 3 (unitThreeTwoPow 3) : 𝓞 (realCyclotomicFieldTwoPow 3)) :
          realCyclotomicFieldTwoPow 3) =
      1 + Real.sqrt 2 := by
  obtain ⟨x, hx_coe, hx_emb⟩ := exists_realCyclotomicFieldTwoPow_three_eq_sqrt_two
  have hmul := realCyclotomicUnitTwoPow_coe_mul_one_sub_zeta (n := 3) (by decide)
    (unitThreeTwoPow 3)
  rw [show ((unitThreeTwoPow 3 : (ZMod (2 ^ 3))ˣ) : ZMod (2 ^ 3)).val = 3 by
    rw [coe_unitThreeTwoPow]; decide] at hmul
  norm_num at hmul
  rw [show ((realCyclotomicUnitTwoPow 3 (unitThreeTwoPow 3) : 𝓞 (realCyclotomicFieldTwoPow 3)) :
        realCyclotomicFieldTwoPow 3) = 1 + x from
      Subtype.ext <| mul_right_cancel₀ (one_sub_twoPowZeta_ne_zero (n := 3) (by decide)) <| by
        rw [hmul, IntermediateField.coe_add, OneMemClass.coe_one, hx_coe]
        linear_combination -(twoPowZeta 3 ^ 2 - 1) * inv_mul_cancel₀ (twoPowZeta_ne_zero 3),
    map_add, map_one, hx_emb]

/-- `realCyclotomicUnitTwoPow 3 (unitThreeTwoPow 3)` is neither `1` nor `-1`. -/
theorem realCyclotomicUnitTwoPow_three_unitThree_ne_one_and_ne_neg_one :
    realCyclotomicUnitTwoPow 3 (unitThreeTwoPow 3) ≠ 1 ∧
      realCyclotomicUnitTwoPow 3 (unitThreeTwoPow 3) ≠ -1 := by
  have hemb := realTwoPowEmbedding_realCyclotomicUnitTwoPow_three_unitThree
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨fun h1 ↦ ?_, fun hm1 ↦ ?_⟩
  · rw [h1] at hemb; simp [hs2.ne'] at hemb
  · rw [hm1] at hemb; simp only [Units.val_neg, Units.val_one, map_neg, map_one] at hemb; linarith

end NumberField.TwoPowerCyclotomic
