module

public import PaperLib.NumberTheory.TwoPowerCyclotomic.Basic

/-!
# Cyclotomic Sequences in Two-Power Maximal Real Rings of Integers

For `n : ℕ` and `j : ℤ`, let `K = CyclotomicField (2 ^ n) ℚ` with primitive `2 ^ n`-th root of
unity `α_n = twoPowZeta n` and maximal real subfield `K⁺ = realCyclotomicFieldTwoPow n`. This
module develops `twoPowS` (`s_j = α_n^j + α_n^{-j}`), `twoPowD` (`d_j = 1 + s_j`), `twoPowR`
(`r_j = s_j + s_{2^{n-2}-j}`), and `twoPowT` (`t_j = 1 + s_j + s_{2j}`) in `𝓞 K⁺`, their coercions,
real evaluations, Galois actions, exact algebraic identities, mod-`2` reductions, and non-vacuity
witnesses.

## Main declarations

- `NumberField.TwoPowerCyclotomic.twoPowS`, `NumberField.TwoPowerCyclotomic.twoPowD`,
  `NumberField.TwoPowerCyclotomic.twoPowR`, `NumberField.TwoPowerCyclotomic.twoPowT`.
- `NumberField.TwoPowerCyclotomic.realTwoPowEmbedding_twoPowS`,
  `NumberField.TwoPowerCyclotomic.realTwoPowEmbedding_twoPowD`,
  `NumberField.TwoPowerCyclotomic.realTwoPowEmbedding_twoPowR`,
  `NumberField.TwoPowerCyclotomic.realTwoPowEmbedding_twoPowT`,
  `NumberField.TwoPowerCyclotomic.restrictNormalHom_galEquivZMod_symm_smul_twoPowS`,
  `NumberField.TwoPowerCyclotomic.restrictNormalHom_galEquivZMod_symm_smul_twoPowD`.
- `NumberField.TwoPowerCyclotomic.twoPowS_mul_twoPowS`, `NumberField.TwoPowerCyclotomic.twoPowS_sq`,
  `NumberField.TwoPowerCyclotomic.twoPowD_sq`, `NumberField.TwoPowerCyclotomic.twoPowD_mul_twoPowD`,
  `NumberField.TwoPowerCyclotomic.two_sub_twoPowS_mul_twoPowD_sq`,
  `NumberField.TwoPowerCyclotomic.one_sub_twoPowZeta_zpow_three_mul`,
  `NumberField.TwoPowerCyclotomic.twoPowR_eq_twoPowS_eighth_mul`.
- `NumberField.TwoPowerCyclotomic.twoPowS_mul_twoPowD`,
  `NumberField.TwoPowerCyclotomic.twoPowS_mul_twoPowR`,
  `NumberField.TwoPowerCyclotomic.twoPowD_mul_twoPowR`,
  `NumberField.TwoPowerCyclotomic.twoPowD_mul_twoPowR_two_mul`.
- `NumberField.TwoPowerCyclotomic.twoPowModTwoMk_twoPowS_pow_two_pow`,
  `NumberField.TwoPowerCyclotomic.twoPowModTwoMk_twoPowD_pow_two_pow`,
  `NumberField.TwoPowerCyclotomic.twoPowModTwoMk_twoPowD_pow_quarter`,
  `NumberField.TwoPowerCyclotomic.twoPowModTwoMk_twoPowR_mul_twoPowR`,
  `NumberField.TwoPowerCyclotomic.twoPowModTwoMk_four_twoPowS_one_ne_zero`,
  `NumberField.TwoPowerCyclotomic.twoPowModTwoMk_four_twoPowR_one_ne_zero`,
  `NumberField.TwoPowerCyclotomic.twoPowD_three_one_mul_neg_one_add_twoPowS`.

## References

* Rifkhat Zh. Aleeev, Olga V. Mitina, Aleksandra D. Godova, *Units of integral group rings of
  cyclic $2$-groups*, arXiv:2109.00717 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace NumberField.TwoPowerCyclotomic

open Complex IntermediateField IsCyclotomicExtension.Rat NumberField
open scoped ComplexConjugate NumberField

/-! ### 1. Definitions, Canonical Bridges, Real Evaluations, and Galois Action -/

private lemma coe_twoPowZetaUnit_zpow (n : ℕ) (k : ℤ) :
    algebraMap (𝓞 (CyclotomicField (2 ^ n) ℚ)) (CyclotomicField (2 ^ n) ℚ)
      ((twoPowZetaUnit n ^ k : (𝓞 (CyclotomicField (2 ^ n) ℚ))ˣ) :
        𝓞 (CyclotomicField (2 ^ n) ℚ)) = twoPowZeta n ^ k := by
  have hf := congrArg Units.val (map_zpow (Units.map (algebraMap (𝓞 (CyclotomicField (2 ^ n) ℚ))
    (CyclotomicField (2 ^ n) ℚ)).toMonoidHom) (twoPowZetaUnit n) k)
  rwa [Units.coe_map, Units.val_zpow_eq_zpow_val, Units.coe_map] at hf

private lemma twoPowZeta_add_inv_mem_real (n : ℕ) (j : ℤ) :
    twoPowZeta n ^ j + twoPowZeta n ^ (-j) ∈ realCyclotomicFieldTwoPow n := by
  rw [mem_realCyclotomicFieldTwoPow_iff, map_add, map_zpow₀, map_zpow₀, twoPowComplexConj_zeta,
    inv_zpow, inv_zpow, zpow_neg, inv_inv, add_comm]

private lemma twoPowZeta_add_inv_isIntegral (n : ℕ) (j : ℤ) :
    IsIntegral ℤ (⟨twoPowZeta n ^ j + twoPowZeta n ^ (-j), twoPowZeta_add_inv_mem_real n j⟩ :
      realCyclotomicFieldTwoPow n) := by
  refine isIntegral_algebraMap_iff.mp (show IsIntegral ℤ (algebraMap (realCyclotomicFieldTwoPow n)
    (CyclotomicField (2 ^ n) ℚ) _) from ?_)
  have h (k : ℤ) : IsIntegral ℤ (twoPowZeta n ^ k) :=
    coe_twoPowZetaUnit_zpow n k ▸ (twoPowZetaUnit n ^ k).val.isIntegral_coe
  exact (h j).add (h (-j))

private lemma realCyclotomicInt_coe (n : ℕ) (x : 𝓞 (realCyclotomicFieldTwoPow n)) :
    ((x : realCyclotomicFieldTwoPow n) : CyclotomicField (2 ^ n) ℚ) =
      algebraMap (𝓞 (realCyclotomicFieldTwoPow n)) (CyclotomicField (2 ^ n) ℚ) x := rfl

private lemma realCyclotomicInt_ext {n : ℕ} {x y : 𝓞 (realCyclotomicFieldTwoPow n)}
    (h : ((x : realCyclotomicFieldTwoPow n) : CyclotomicField (2 ^ n) ℚ) =
      ((y : realCyclotomicFieldTwoPow n) : CyclotomicField (2 ^ n) ℚ)) : x = y :=
  RingOfIntegers.ext (Subtype.ext h)

private lemma realTwoPowEmbedding_int_eq (n : ℕ) (x : 𝓞 (realCyclotomicFieldTwoPow n)) :
    realTwoPowEmbedding n (x : realCyclotomicFieldTwoPow n) =
      ((realTwoPowEmbedding n).toRingHom.comp
        (algebraMap (𝓞 (realCyclotomicFieldTwoPow n)) (realCyclotomicFieldTwoPow n))) x := rfl

private lemma two_pow_int_split {a b c : ℕ} (h : a = b + c) :
    (2 : ℤ) ^ a = 2 ^ b * (2 : ℤ) ^ c := by rw [h, pow_add]

/-- Symmetric sequence `s_j(n) = α_n^j + α_n^{-j}` in `𝓞 (realCyclotomicFieldTwoPow n)`. -/
noncomputable def twoPowS (n : ℕ) (j : ℤ) : 𝓞 (realCyclotomicFieldTwoPow n) :=
  ⟨⟨twoPowZeta n ^ j + twoPowZeta n ^ (-j), twoPowZeta_add_inv_mem_real n j⟩,
    twoPowZeta_add_inv_isIntegral n j⟩

/-- Field-level characterization of `twoPowS n j` in `CyclotomicField (2 ^ n) ℚ`. -/
lemma twoPowS_def (n : ℕ) (j : ℤ) :
    ((twoPowS n j : realCyclotomicFieldTwoPow n) : CyclotomicField (2 ^ n) ℚ) =
      twoPowZeta n ^ j + twoPowZeta n ^ (-j) := by rfl

@[simp, grind =] theorem coe_twoPowS (n : ℕ) (j : ℤ) :
    ((twoPowS n j : realCyclotomicFieldTwoPow n) : CyclotomicField (2 ^ n) ℚ) =
      twoPowZeta n ^ j + twoPowZeta n ^ (-j) := by rfl

@[simp, grind =] theorem realRingOfIntegersMapTwoPow_twoPowS (n : ℕ) (j : ℤ) :
    realRingOfIntegersMapTwoPow n (twoPowS n j) =
      (twoPowZetaUnit n ^ j : (𝓞 (CyclotomicField (2 ^ n) ℚ))ˣ) +
        (twoPowZetaUnit n ^ (-j) : (𝓞 (CyclotomicField (2 ^ n) ℚ))ˣ) := by
  apply RingOfIntegers.coe_injective
  rw [map_add, coe_twoPowZetaUnit_zpow, coe_twoPowZetaUnit_zpow]; exact coe_twoPowS n j

/-- Shifted sequence `d_j(n) = 1 + s_j(n)` in `𝓞 (realCyclotomicFieldTwoPow n)`. -/
noncomputable def twoPowD (n : ℕ) (j : ℤ) : 𝓞 (realCyclotomicFieldTwoPow n) := 1 + twoPowS n j

/-- Defining equation `twoPowD n j = 1 + twoPowS n j`. -/
lemma twoPowD_def (n : ℕ) (j : ℤ) : twoPowD n j = 1 + twoPowS n j := by rfl

@[simp, grind =] theorem coe_twoPowD (n : ℕ) (j : ℤ) :
    ((twoPowD n j : realCyclotomicFieldTwoPow n) : CyclotomicField (2 ^ n) ℚ) =
      1 + (twoPowZeta n ^ j + twoPowZeta n ^ (-j)) := by simp [twoPowD_def]

@[simp, grind =] theorem realRingOfIntegersMapTwoPow_twoPowD (n : ℕ) (j : ℤ) :
    realRingOfIntegersMapTwoPow n (twoPowD n j) =
      1 + ((twoPowZetaUnit n ^ j : (𝓞 (CyclotomicField (2 ^ n) ℚ))ˣ) +
        (twoPowZetaUnit n ^ (-j) : (𝓞 (CyclotomicField (2 ^ n) ℚ))ˣ)) := by simp [twoPowD_def]

/-- Quarter-period sum `r_j(n) = s_j(n) + s_{2^{n-2}-j}(n)` in `𝓞 (realCyclotomicFieldTwoPow n)`. -/
noncomputable def twoPowR (n : ℕ) (j : ℤ) : 𝓞 (realCyclotomicFieldTwoPow n) :=
  twoPowS n j + twoPowS n ((2 : ℤ) ^ (n - 2) - j)

/-- Defining equation `twoPowR n j = twoPowS n j + twoPowS n (2 ^ (n - 2) - j)`. -/
lemma twoPowR_def (n : ℕ) (j : ℤ) :
    twoPowR n j = twoPowS n j + twoPowS n ((2 : ℤ) ^ (n - 2) - j) := by rfl

/-- Representation of `twoPowR n j` via `twoPowD`: `r_j = d_j + d_{2^{n-2} - j} - 2`. -/
theorem twoPowR_eq_twoPowD_add_sub_two (n : ℕ) (j : ℤ) :
    twoPowR n j = twoPowD n j + twoPowD n ((2 : ℤ) ^ (n - 2) - j) - 2 := by
  rw [twoPowR_def, twoPowD_def, twoPowD_def]; ring

@[simp, grind =] theorem coe_twoPowR (n : ℕ) (j : ℤ) :
    ((twoPowR n j : realCyclotomicFieldTwoPow n) : CyclotomicField (2 ^ n) ℚ) =
      twoPowZeta n ^ j + twoPowZeta n ^ (-j) +
        (twoPowZeta n ^ ((2 : ℤ) ^ (n - 2) - j) + twoPowZeta n ^ (j - (2 : ℤ) ^ (n - 2))) := by
  simp [twoPowR_def, neg_sub]

/-- Auxiliary sequence `t_j(n) = 1 + s_j(n) + s_{2j}(n)` in `𝓞 (realCyclotomicFieldTwoPow n)`. -/
noncomputable def twoPowT (n : ℕ) (j : ℤ) : 𝓞 (realCyclotomicFieldTwoPow n) :=
  1 + twoPowS n j + twoPowS n (2 * j)

/-- Defining equation `twoPowT n j = 1 + twoPowS n j + twoPowS n (2 * j)`. -/
lemma twoPowT_def (n : ℕ) (j : ℤ) : twoPowT n j = 1 + twoPowS n j + twoPowS n (2 * j) := by rfl

@[simp, grind =] theorem coe_twoPowT (n : ℕ) (j : ℤ) :
    ((twoPowT n j : realCyclotomicFieldTwoPow n) : CyclotomicField (2 ^ n) ℚ) =
      1 + (twoPowZeta n ^ j + twoPowZeta n ^ (-j)) +
        (twoPowZeta n ^ (2 * j) + twoPowZeta n ^ (-(2 * j))) := by simp [twoPowT_def]

/-- Under `realTwoPowEmbedding n`, `twoPowS n j` evaluates to `2 * cos(2 * π * j / 2 ^ n)`. -/
@[simp, grind =] theorem realTwoPowEmbedding_twoPowS (n : ℕ) (j : ℤ) :
    realTwoPowEmbedding n (twoPowS n j) = 2 * Real.cos (2 * Real.pi * (j : ℝ) / (2 ^ n : ℝ)) := by
  apply Complex.ofReal_injective
  rw [ofReal_realTwoPowEmbedding, coe_twoPowS, map_add, map_zpow₀, map_zpow₀,
    twoPowComplexEmbedding_zeta, ← exp_intCast_mul, ← exp_intCast_mul]
  have harg (k : ℤ) : (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / (2 ^ n : ℕ)) =
      ((2 * Real.pi * (k : ℝ) / (2 ^ n : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg j, harg (-j), Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
  have hneg : 2 * Real.pi * ((-j : ℤ) : ℝ) / (2 ^ n : ℝ) =
      -(2 * Real.pi * (j : ℝ) / (2 ^ n : ℝ)) := by push_cast; ring
  rw [hneg, Real.cos_neg, Real.sin_neg]; push_cast; ring

/-- For `1 ≤ n`, `realTwoPowEmbedding n (twoPowS n j) = 2 * cos(π * j / 2 ^ (n - 1))`. -/
theorem realTwoPowEmbedding_twoPowS_eq_two_mul_cos_pi_div_half {n : ℕ} (hn : 1 ≤ n) (j : ℤ) :
    realTwoPowEmbedding n (twoPowS n j) =
      2 * Real.cos (Real.pi * (j : ℝ) / (2 ^ (n - 1) : ℝ)) := by
  rw [realTwoPowEmbedding_twoPowS]; congr 2
  have hpow : (2 ^ n : ℝ) = 2 * (2 ^ (n - 1) : ℝ) := by
    exact_mod_cast (show 2 ^ n = 2 * 2 ^ (n - 1) by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hn])
  rw [hpow]; ring

/-- Under `realTwoPowEmbedding n`, `twoPowD n j` evaluates to `1 + 2 * cos(2 * π * j / 2 ^ n)`. -/
@[simp, grind =] theorem realTwoPowEmbedding_twoPowD (n : ℕ) (j : ℤ) :
    realTwoPowEmbedding n (twoPowD n j) =
      1 + 2 * Real.cos (2 * Real.pi * (j : ℝ) / (2 ^ n : ℝ)) := by
  rw [realTwoPowEmbedding_int_eq, twoPowD_def, map_add, map_one, ← realTwoPowEmbedding_int_eq,
    realTwoPowEmbedding_twoPowS]

/-- Under `realTwoPowEmbedding n`, `twoPowR n j` evaluates to the sum of quarter-shifted cosines. -/
@[simp, grind =] theorem realTwoPowEmbedding_twoPowR (n : ℕ) (j : ℤ) :
    realTwoPowEmbedding n (twoPowR n j) =
      2 * Real.cos (2 * Real.pi * (j : ℝ) / (2 ^ n : ℝ)) +
        2 * Real.cos (2 * Real.pi * (((2 : ℤ) ^ (n - 2) - j : ℤ) : ℝ) / (2 ^ n : ℝ)) := by
  rw [realTwoPowEmbedding_int_eq, twoPowR_def, map_add, ← realTwoPowEmbedding_int_eq,
    ← realTwoPowEmbedding_int_eq, realTwoPowEmbedding_twoPowS, realTwoPowEmbedding_twoPowS]

/-- For `2 ≤ n`, `realTwoPowEmbedding n (twoPowR n j) = 2 cos(πj/2^{n-1}) + 2 sin(πj/2^{n-1})`. -/
theorem realTwoPowEmbedding_twoPowR_eq_cos_add_sin {n : ℕ} (hn : 2 ≤ n) (j : ℤ) :
    realTwoPowEmbedding n (twoPowR n j) =
      2 * Real.cos (Real.pi * (j : ℝ) / (2 ^ (n - 1) : ℝ)) +
        2 * Real.sin (Real.pi * (j : ℝ) / (2 ^ (n - 1) : ℝ)) := by
  rw [realTwoPowEmbedding_int_eq, twoPowR_def, map_add, ← realTwoPowEmbedding_int_eq,
    ← realTwoPowEmbedding_int_eq,
    realTwoPowEmbedding_twoPowS_eq_two_mul_cos_pi_div_half (by omega) j,
    realTwoPowEmbedding_twoPowS_eq_two_mul_cos_pi_div_half (by omega) ((2 : ℤ) ^ (n - 2) - j)]
  have h2 : (2 ^ (n - 1) : ℝ) = 2 * (2 ^ (n - 2) : ℝ) := by
    exact_mod_cast (show 2 ^ (n - 1) = 2 * 2 ^ (n - 2) by
      rw [mul_comm, ← pow_succ, show n - 2 + 1 = n - 1 by omega])
  have hne : (2 ^ (n - 2) : ℝ) ≠ 0 := by positivity
  have harg : Real.pi * (((2 : ℤ) ^ (n - 2) - j : ℤ) : ℝ) / (2 ^ (n - 1) : ℝ) =
      Real.pi / 2 - Real.pi * (j : ℝ) / (2 ^ (n - 1) : ℝ) := by push_cast; rw [h2]; field_simp [hne]
  rw [harg, Real.cos_pi_div_two_sub]

/-- Under `realTwoPowEmbedding n`, `twoPowT n j` evaluates to `1 + 2 cos(...) + 2 cos(...)`. -/
@[simp, grind =] theorem realTwoPowEmbedding_twoPowT (n : ℕ) (j : ℤ) :
    realTwoPowEmbedding n (twoPowT n j) =
      1 + 2 * Real.cos (2 * Real.pi * (j : ℝ) / (2 ^ n : ℝ)) +
        2 * Real.cos (2 * Real.pi * ((2 * j : ℤ) : ℝ) / (2 ^ n : ℝ)) := by
  rw [realTwoPowEmbedding_int_eq, twoPowT_def, map_add, map_add, map_one,
    ← realTwoPowEmbedding_int_eq, ← realTwoPowEmbedding_int_eq,
    realTwoPowEmbedding_twoPowS, realTwoPowEmbedding_twoPowS]

/-- Galois action of `Gal(CyclotomicField (2 ^ n) ℚ / ℚ)` on `twoPowS n j` via `•`. -/
@[simp, grind =] theorem restrictNormalHom_galEquivZMod_symm_smul_twoPowS (n : ℕ)
    (a : (ZMod (2 ^ n))ˣ) (j : ℤ) :
    AlgEquiv.restrictNormalHom (realCyclotomicFieldTwoPow n)
        ((galEquivZMod (2 ^ n) (CyclotomicField (2 ^ n) ℚ)).symm a) • twoPowS n j =
      twoPowS n (((a : ZMod (2 ^ n)).val : ℤ) * j) := by
  apply realCyclotomicInt_ext
  change (((AlgEquiv.restrictNormalHom (realCyclotomicFieldTwoPow n)
    ((galEquivZMod (2 ^ n) (CyclotomicField (2 ^ n) ℚ)).symm a))
      (twoPowS n j : realCyclotomicFieldTwoPow n) : realCyclotomicFieldTwoPow n) :
        CyclotomicField (2 ^ n) ℚ) = _
  rw [AlgEquiv.restrictNormalHom_apply, coe_twoPowS, coe_twoPowS, map_add, map_zpow₀, map_zpow₀,
    galEquivZMod_apply_of_pow_eq (2 ^ n) (CyclotomicField (2 ^ n) ℚ) _ (twoPowZeta_pow_two_pow n),
    MulEquiv.apply_symm_apply, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_neg]

@[simp, grind =] theorem restrictNormalHom_galEquivZMod_symm_twoPowS (n : ℕ)
    (a : (ZMod (2 ^ n))ˣ) (j : ℤ) :
    AlgEquiv.restrictNormalHom (realCyclotomicFieldTwoPow n)
        ((galEquivZMod (2 ^ n) (CyclotomicField (2 ^ n) ℚ)).symm a)
        (twoPowS n j : realCyclotomicFieldTwoPow n) =
      (twoPowS n (((a : ZMod (2 ^ n)).val : ℤ) * j) : realCyclotomicFieldTwoPow n) :=
  congrArg RingOfIntegers.val (restrictNormalHom_galEquivZMod_symm_smul_twoPowS n a j)

@[simp, grind =] theorem mapAlgEquiv_restrictNormalHom_galEquivZMod_symm_twoPowS (n : ℕ)
    (a : (ZMod (2 ^ n))ˣ) (j : ℤ) :
    RingOfIntegers.mapAlgEquiv (AlgEquiv.restrictNormalHom (realCyclotomicFieldTwoPow n)
        ((galEquivZMod (2 ^ n) (CyclotomicField (2 ^ n) ℚ)).symm a)) (twoPowS n j) =
      twoPowS n (((a : ZMod (2 ^ n)).val : ℤ) * j) :=
  restrictNormalHom_galEquivZMod_symm_smul_twoPowS n a j

/-- Galois action of `Gal(CyclotomicField (2 ^ n) ℚ / ℚ)` on `twoPowD n j` via `•`. -/
@[simp, grind =] theorem restrictNormalHom_galEquivZMod_symm_smul_twoPowD (n : ℕ)
    (a : (ZMod (2 ^ n))ˣ) (j : ℤ) :
    AlgEquiv.restrictNormalHom (realCyclotomicFieldTwoPow n)
        ((galEquivZMod (2 ^ n) (CyclotomicField (2 ^ n) ℚ)).symm a) • twoPowD n j =
      twoPowD n (((a : ZMod (2 ^ n)).val : ℤ) * j) := by
  rw [twoPowD_def, twoPowD_def, smul_add, smul_one,
    restrictNormalHom_galEquivZMod_symm_smul_twoPowS]

@[simp, grind =] theorem restrictNormalHom_galEquivZMod_symm_twoPowD (n : ℕ)
    (a : (ZMod (2 ^ n))ˣ) (j : ℤ) :
    AlgEquiv.restrictNormalHom (realCyclotomicFieldTwoPow n)
        ((galEquivZMod (2 ^ n) (CyclotomicField (2 ^ n) ℚ)).symm a)
        (twoPowD n j : realCyclotomicFieldTwoPow n) =
      (twoPowD n (((a : ZMod (2 ^ n)).val : ℤ) * j) : realCyclotomicFieldTwoPow n) :=
  congrArg RingOfIntegers.val (restrictNormalHom_galEquivZMod_symm_smul_twoPowD n a j)

@[simp, grind =] theorem mapAlgEquiv_restrictNormalHom_galEquivZMod_symm_twoPowD (n : ℕ)
    (a : (ZMod (2 ^ n))ˣ) (j : ℤ) :
    RingOfIntegers.mapAlgEquiv (AlgEquiv.restrictNormalHom (realCyclotomicFieldTwoPow n)
        ((galEquivZMod (2 ^ n) (CyclotomicField (2 ^ n) ℚ)).symm a)) (twoPowD n j) =
      twoPowD n (((a : ZMod (2 ^ n)).val : ℤ) * j) :=
  restrictNormalHom_galEquivZMod_symm_smul_twoPowD n a j

/-! ### 2. Exact Algebraic Identities for `s_j`, `d_j`, `r_j`, and `t_j` -/

section SequenceTwoPowS

private lemma twoPowZeta_zpow_add_two_pow (n : ℕ) (j : ℤ) :
    twoPowZeta n ^ (j + (2 : ℤ) ^ n) = twoPowZeta n ^ j := by
  rw [zpow_add₀ (twoPowZeta_ne_zero n), show ((2 : ℤ) ^ n) = ((2 ^ n : ℕ) : ℤ) by push_cast; rfl,
    zpow_natCast, twoPowZeta_pow_two_pow, mul_one]

private lemma twoPowZeta_zpow_eq_of_modEq {n : ℕ} {j₁ j₂ : ℤ}
    (h : j₁ ≡ j₂ [ZMOD (2 : ℤ) ^ n]) : twoPowZeta n ^ j₁ = twoPowZeta n ^ j₂ := by
  obtain ⟨k, hk⟩ := h.symm.dvd
  rw [show j₁ = j₂ + ((2 ^ n : ℕ) : ℤ) * k by push_cast; linarith,
    zpow_add₀ (twoPowZeta_ne_zero n), zpow_mul, zpow_natCast, twoPowZeta_pow_two_pow,
    one_zpow, mul_one]

/-- Periodicity of `twoPowS n`: `s_{j + 2^n}(n) = s_j(n)`. -/
theorem twoPowS_add_two_pow (n : ℕ) (j : ℤ) : twoPowS n (j + (2 : ℤ) ^ n) = twoPowS n j := by
  apply realCyclotomicInt_ext; rw [coe_twoPowS, coe_twoPowS, twoPowZeta_zpow_add_two_pow]
  exact congrArg _ (twoPowZeta_zpow_eq_of_modEq (Int.modEq_iff_dvd.mpr ⟨1, by ring⟩))

/-- `twoPowS n` depends only on the index modulo `(2 : ℤ) ^ n`. -/
theorem twoPowS_eq_of_modEq {n : ℕ} {j₁ j₂ : ℤ} (h : j₁ ≡ j₂ [ZMOD (2 : ℤ) ^ n]) :
    twoPowS n j₁ = twoPowS n j₂ := realCyclotomicInt_ext (by
  rw [coe_twoPowS, coe_twoPowS, twoPowZeta_zpow_eq_of_modEq h, twoPowZeta_zpow_eq_of_modEq h.neg])

@[simp, grind =] theorem twoPowS_neg (n : ℕ) (j : ℤ) : twoPowS n (-j) = twoPowS n j :=
  realCyclotomicInt_ext (by rw [coe_twoPowS, coe_twoPowS, neg_neg, add_comm])

/-- Central symmetry of `twoPowS n`: `s_{2^n - j}(n) = s_j(n)`. -/
theorem twoPowS_two_pow_sub (n : ℕ) (j : ℤ) : twoPowS n ((2 : ℤ) ^ n - j) = twoPowS n j :=
  twoPowS_neg n j ▸ twoPowS_eq_of_modEq (Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩)

@[simp, grind =] theorem twoPowS_zero (n : ℕ) : twoPowS n 0 = 2 := realCyclotomicInt_ext (by
  rw [coe_twoPowS, realCyclotomicInt_coe, map_ofNat, neg_zero, zpow_zero]; norm_num)

private lemma twoPowZeta_zpow_add_half {n : ℕ} (hn : 1 ≤ n) (j : ℤ) :
    twoPowZeta n ^ (j + (2 : ℤ) ^ (n - 1)) = -twoPowZeta n ^ j := by
  rw [zpow_add₀ (twoPowZeta_ne_zero n),
    show ((2 : ℤ) ^ (n - 1)) = ((2 ^ (n - 1) : ℕ) : ℤ) by push_cast; rfl,
    zpow_natCast, twoPowZeta_pow_half n hn, mul_neg, mul_one]

/-- For `1 ≤ n`, `s_{j + 2^{n-1}}(n) = -s_j(n)`. -/
theorem twoPowS_add_half {n : ℕ} (hn : 1 ≤ n) (j : ℤ) :
    twoPowS n (j + (2 : ℤ) ^ (n - 1)) = -twoPowS n j := by
  apply realCyclotomicInt_ext
  have hneg : -(j + (2 : ℤ) ^ (n - 1)) ≡ -j + (2 : ℤ) ^ (n - 1) [ZMOD (2 : ℤ) ^ n] :=
    Int.modEq_iff_dvd.mpr ⟨1, by rw [two_pow_int_split (show n = 1 + (n - 1) by omega)]; ring⟩
  rw [coe_twoPowS, realCyclotomicInt_coe, map_neg, ← realCyclotomicInt_coe, coe_twoPowS,
    twoPowZeta_zpow_add_half hn j, twoPowZeta_zpow_eq_of_modEq hneg,
    twoPowZeta_zpow_add_half hn (-j)]; ring

/-- For `1 ≤ n`, `s_{2^{n-1} + j}(n) = -s_j(n)`. -/
theorem twoPowS_half_add {n : ℕ} (hn : 1 ≤ n) (j : ℤ) :
    twoPowS n ((2 : ℤ) ^ (n - 1) + j) = -twoPowS n j := by rw [add_comm, twoPowS_add_half hn]

/-- For `1 ≤ n`, `s_{2^{n-1} - j}(n) = -s_j(n)`. -/
theorem twoPowS_half_sub {n : ℕ} (hn : 1 ≤ n) (j : ℤ) :
    twoPowS n ((2 : ℤ) ^ (n - 1) - j) = -twoPowS n j := by
  rw [sub_eq_add_neg, twoPowS_half_add hn, twoPowS_neg]

/-- For `1 ≤ n`, `s_{2^{n-1} + j}(n) = s_{2^{n-1} - j}(n)`. -/
theorem twoPowS_half_add_eq_half_sub {n : ℕ} (hn : 1 ≤ n) (j : ℤ) :
    twoPowS n ((2 : ℤ) ^ (n - 1) + j) = twoPowS n ((2 : ℤ) ^ (n - 1) - j) := by
  rw [twoPowS_half_add hn, twoPowS_half_sub hn]

/-- Half-period value (`1 ≤ n`): `s_{2^{n-1}}(n) = -2`. -/
theorem twoPowS_half {n : ℕ} (hn : 1 ≤ n) : twoPowS n ((2 : ℤ) ^ (n - 1)) = -2 := by
  simpa using twoPowS_add_half hn 0

/-- Quarter-period reflection (`2 ≤ n`): `s_{2^{n-2} + j}(n) = -s_{2^{n-2} - j}(n)`. -/
theorem twoPowS_quarter_add {n : ℕ} (hn : 2 ≤ n) (j : ℤ) :
    twoPowS n ((2 : ℤ) ^ (n - 2) + j) = -twoPowS n ((2 : ℤ) ^ (n - 2) - j) := by
  rw [show (2 : ℤ) ^ (n - 2) + j = (2 : ℤ) ^ (n - 1) - ((2 : ℤ) ^ (n - 2) - j) by
    rw [two_pow_int_split (show n - 1 = 1 + (n - 2) by omega)]; ring, twoPowS_half_sub (by omega)]

/-- Quarter-period value (`2 ≤ n`): `s_{2^{n-2}}(n) = 0`. -/
theorem twoPowS_quarter {n : ℕ} (hn : 2 ≤ n) : twoPowS n ((2 : ℤ) ^ (n - 2)) = 0 := by
  have h := congrArg (algebraMap (𝓞 (realCyclotomicFieldTwoPow n)) (CyclotomicField (2 ^ n) ℚ))
    (twoPowS_quarter_add hn 0)
  simp only [add_zero, sub_zero, map_neg] at h
  exact realCyclotomicInt_ext (by
    rw [realCyclotomicInt_coe, realCyclotomicInt_coe, map_zero]; linear_combination h / 2)

/-- Three-quarter-period value (`2 ≤ n`): `s_{3 * 2^{n-2}}(n) = 0`. -/
theorem twoPowS_three_quarter {n : ℕ} (hn : 2 ≤ n) : twoPowS n (3 * (2 : ℤ) ^ (n - 2)) = 0 := by
  rw [show 3 * (2 : ℤ) ^ (n - 2) = (2 : ℤ) ^ (n - 2) + (2 : ℤ) ^ (n - 1) by
    rw [two_pow_int_split (show n - 1 = 1 + (n - 2) by omega)]; ring,
    twoPowS_add_half (by omega), twoPowS_quarter hn, neg_zero]

/-- Chebyshev-type product identity: `s_j(n) * s_k(n) = s_{j + k}(n) + s_{k - j}(n)`. -/
theorem twoPowS_mul_twoPowS (n : ℕ) (j k : ℤ) :
    twoPowS n j * twoPowS n k = twoPowS n (j + k) + twoPowS n (k - j) := by
  apply realCyclotomicInt_ext; have hz := twoPowZeta_ne_zero n
  rw [realCyclotomicInt_coe, realCyclotomicInt_coe, map_mul, map_add, ← realCyclotomicInt_coe,
    ← realCyclotomicInt_coe, ← realCyclotomicInt_coe, ← realCyclotomicInt_coe,
    coe_twoPowS, coe_twoPowS, coe_twoPowS, coe_twoPowS]
  have h (a b : ℤ) : twoPowZeta n ^ a * twoPowZeta n ^ b = twoPowZeta n ^ (a + b) :=
    (zpow_add₀ hz a b).symm
  rw [show -(j + k) = -j + -k by ring, show k - j = -j + k by ring, show -(-j + k) = j + -k by ring]
  linear_combination h j k + h (-j) (-k) + h (-j) k + h j (-k)

/-- Squaring identity for `twoPowS`: `s_j(n)^2 = s_{2j}(n) + 2`. -/
theorem twoPowS_sq (n : ℕ) (j : ℤ) : twoPowS n j ^ 2 = twoPowS n (2 * j) + 2 := by
  rw [sq, twoPowS_mul_twoPowS, sub_self, twoPowS_zero, two_mul]

/-- Eighth-period real evaluation (`3 ≤ n`): `realTwoPowEmbedding n (twoPowS n (2^(n-3))) = √2`. -/
theorem realTwoPowEmbedding_twoPowS_eighth {n : ℕ} (hn : 3 ≤ n) :
    realTwoPowEmbedding n (twoPowS n ((2 : ℤ) ^ (n - 3))) = Real.sqrt 2 := by
  rw [realTwoPowEmbedding_twoPowS_eq_two_mul_cos_pi_div_half (by omega)]
  have h4 : (2 ^ (n - 1) : ℝ) = 4 * (2 ^ (n - 3) : ℝ) := by
    exact_mod_cast (show 2 ^ (n - 1) = 2 ^ 2 * 2 ^ (n - 3) by
      rw [← pow_add, show 2 + (n - 3) = n - 1 by omega])
  have hne : (2 ^ (n - 3) : ℝ) ≠ 0 := by positivity
  have harg : Real.pi * (((2 : ℤ) ^ (n - 3) : ℤ) : ℝ) / (2 ^ (n - 1) : ℝ) = Real.pi / 4 := by
    push_cast; rw [h4]; field_simp [hne]
  rw [harg, Real.cos_pi_div_four]; ring

/-- Eighth-period symmetry (`3 ≤ n`): `s_{7 * 2^{n-3}}(n) = s_{2^{n-3}}(n)`. -/
theorem twoPowS_seven_eighth {n : ℕ} (hn : 3 ≤ n) :
    twoPowS n (7 * (2 : ℤ) ^ (n - 3)) = twoPowS n ((2 : ℤ) ^ (n - 3)) := by
  rw [show 7 * (2 : ℤ) ^ (n - 3) = (2 : ℤ) ^ n - (2 : ℤ) ^ (n - 3) by
    rw [two_pow_int_split (show n = 3 + (n - 3) by omega)]; ring, twoPowS_two_pow_sub]

/-- Three-eighth-period value (`3 ≤ n`): `s_{3 * 2^{n-3}}(n) = -s_{2^{n-3}}(n)`. -/
theorem twoPowS_three_eighth {n : ℕ} (hn : 3 ≤ n) :
    twoPowS n (3 * (2 : ℤ) ^ (n - 3)) = -twoPowS n ((2 : ℤ) ^ (n - 3)) := by
  rw [show 3 * (2 : ℤ) ^ (n - 3) = (2 : ℤ) ^ (n - 1) - (2 : ℤ) ^ (n - 3) by
    rw [two_pow_int_split (show n - 1 = 2 + (n - 3) by omega)]; ring, twoPowS_half_sub (by omega)]

/-- Five-eighth-period value (`3 ≤ n`): `s_{5 * 2^{n-3}}(n) = -s_{2^{n-3}}(n)`. -/
theorem twoPowS_five_eighth {n : ℕ} (hn : 3 ≤ n) :
    twoPowS n (5 * (2 : ℤ) ^ (n - 3)) = -twoPowS n ((2 : ℤ) ^ (n - 3)) := by
  rw [show 5 * (2 : ℤ) ^ (n - 3) = (2 : ℤ) ^ (n - 3) + (2 : ℤ) ^ (n - 1) by
    rw [two_pow_int_split (show n - 1 = 2 + (n - 3) by omega)]; ring, twoPowS_add_half (by omega)]

/-- Eighth-period square (`3 ≤ n`): `s_{2^{n-3}}(n)^2 = 2`. -/
theorem twoPowS_eighth_sq {n : ℕ} (hn : 3 ≤ n) : twoPowS n ((2 : ℤ) ^ (n - 3)) ^ 2 = 2 := by
  rw [twoPowS_sq, show 2 * (2 : ℤ) ^ (n - 3) = (2 : ℤ) ^ (n - 2) by
    rw [two_pow_int_split (show n - 2 = 1 + (n - 3) by omega)]; ring,
    twoPowS_quarter (by omega), zero_add]

/-- Concrete specialization `s_2(3) = 0`. -/
theorem twoPowS_three_two : twoPowS 3 2 = 0 := by simpa using twoPowS_quarter (n := 3) (by decide)

/-- Concrete specialization `t_1(3) = d_1(3)`. -/
theorem twoPowT_three_one_eq_twoPowD : twoPowT 3 1 = twoPowD 3 1 := by
  rw [twoPowT_def, twoPowD_def, show (2 * 1 : ℤ) = 2 by ring, twoPowS_three_two, add_zero]

/-- Scaling the index by `2 ^ m` (`m ≤ n`) matches level `n - m` under `realTwoPowEmbedding`. -/
theorem realTwoPowEmbedding_twoPowS_two_pow_mul {m n : ℕ} (hmn : m ≤ n) (j : ℤ) :
    realTwoPowEmbedding n (twoPowS n ((2 : ℤ) ^ m * j)) =
      realTwoPowEmbedding (n - m) (twoPowS (n - m) j) := by
  rw [realTwoPowEmbedding_twoPowS, realTwoPowEmbedding_twoPowS]; congr 2
  have hpow : (2 ^ n : ℝ) = (2 ^ m : ℝ) * (2 ^ (n - m) : ℝ) := by
    exact_mod_cast (show 2 ^ n = 2 ^ m * 2 ^ (n - m) by rw [← pow_add, Nat.add_sub_of_le hmn])
  have hne : (2 ^ m : ℝ) ≠ 0 := by positivity
  push_cast; rw [hpow]; field_simp [hne]

end SequenceTwoPowS

section SequenceTwoPowD

/-- Periodicity of `twoPowD n`: `d_{j + 2^n}(n) = d_j(n)`. -/
theorem twoPowD_add_two_pow (n : ℕ) (j : ℤ) : twoPowD n (j + (2 : ℤ) ^ n) = twoPowD n j := by
  rw [twoPowD_def, twoPowD_def, twoPowS_add_two_pow]

/-- `twoPowD n` depends only on the index modulo `(2 : ℤ) ^ n`. -/
theorem twoPowD_eq_of_modEq {n : ℕ} {j₁ j₂ : ℤ} (h : j₁ ≡ j₂ [ZMOD (2 : ℤ) ^ n]) :
    twoPowD n j₁ = twoPowD n j₂ := by rw [twoPowD_def, twoPowD_def, twoPowS_eq_of_modEq h]

@[simp, grind =] theorem twoPowD_neg (n : ℕ) (j : ℤ) : twoPowD n (-j) = twoPowD n j := by
  rw [twoPowD_def, twoPowD_def, twoPowS_neg]

/-- Central symmetry of `twoPowD n`: `d_{2^n - j}(n) = d_j(n)`. -/
theorem twoPowD_two_pow_sub (n : ℕ) (j : ℤ) : twoPowD n ((2 : ℤ) ^ n - j) = twoPowD n j := by
  rw [twoPowD_def, twoPowD_def, twoPowS_two_pow_sub]

@[simp, grind =] theorem twoPowD_zero (n : ℕ) : twoPowD n 0 = 3 := by
  rw [twoPowD_def, twoPowS_zero]; norm_num

/-- Half-period value (`1 ≤ n`): `d_{2^{n-1}}(n) = -1`. -/
theorem twoPowD_half {n : ℕ} (hn : 1 ≤ n) : twoPowD n ((2 : ℤ) ^ (n - 1)) = -1 := by
  rw [twoPowD_def, twoPowS_half hn]; norm_num

/-- Half-period subtraction (`1 ≤ n`): `d_{2^{n-1} - j}(n) = d_j(n) - 2 * s_j(n)`. -/
theorem twoPowD_half_sub {n : ℕ} (hn : 1 ≤ n) (j : ℤ) :
    twoPowD n ((2 : ℤ) ^ (n - 1) - j) = twoPowD n j - 2 * twoPowS n j := by
  rw [twoPowD_def, twoPowD_def, twoPowS_half_sub hn]; ring

/-- Half-period addition (`1 ≤ n`): `d_{2^{n-1} + j}(n) = d_j(n) - 2 * s_j(n)`. -/
theorem twoPowD_half_add {n : ℕ} (hn : 1 ≤ n) (j : ℤ) :
    twoPowD n ((2 : ℤ) ^ (n - 1) + j) = twoPowD n j - 2 * twoPowS n j := by
  rw [twoPowD_def, twoPowD_def, twoPowS_half_add hn]; ring

/-- Quarter-period value (`2 ≤ n`): `d_{2^{n-2}}(n) = 1`. -/
theorem twoPowD_quarter {n : ℕ} (hn : 2 ≤ n) : twoPowD n ((2 : ℤ) ^ (n - 2)) = 1 := by
  rw [twoPowD_def, twoPowS_quarter hn, add_zero]

/-- Three-quarter-period value (`2 ≤ n`): `d_{3 * 2^{n-2}}(n) = 1`. -/
theorem twoPowD_three_quarter {n : ℕ} (hn : 2 ≤ n) : twoPowD n (3 * (2 : ℤ) ^ (n - 2)) = 1 := by
  rw [twoPowD_def, twoPowS_three_quarter hn, add_zero]

/-- Eighth-period value: `d_{2^{n-3}}(n) = 1 + s_{2^{n-3}}(n)`. -/
theorem twoPowD_eighth (n : ℕ) :
    twoPowD n ((2 : ℤ) ^ (n - 3)) = 1 + twoPowS n ((2 : ℤ) ^ (n - 3)) := by rfl

/-- Seven-eighth-period value (`3 ≤ n`): `d_{7 * 2^{n-3}}(n) = 1 + s_{2^{n-3}}(n)`. -/
theorem twoPowD_seven_eighth {n : ℕ} (hn : 3 ≤ n) :
    twoPowD n (7 * (2 : ℤ) ^ (n - 3)) = 1 + twoPowS n ((2 : ℤ) ^ (n - 3)) := by
  rw [twoPowD_def, twoPowS_seven_eighth hn]

/-- Three-eighth-period value (`3 ≤ n`): `d_{3 * 2^{n-3}}(n) = 1 - s_{2^{n-3}}(n)`. -/
theorem twoPowD_three_eighth {n : ℕ} (hn : 3 ≤ n) :
    twoPowD n (3 * (2 : ℤ) ^ (n - 3)) = 1 - twoPowS n ((2 : ℤ) ^ (n - 3)) := by
  rw [twoPowD_def, twoPowS_three_eighth hn]; ring

/-- Five-eighth-period value (`3 ≤ n`): `d_{5 * 2^{n-3}}(n) = 1 - s_{2^{n-3}}(n)`. -/
theorem twoPowD_five_eighth {n : ℕ} (hn : 3 ≤ n) :
    twoPowD n (5 * (2 : ℤ) ^ (n - 3)) = 1 - twoPowS n ((2 : ℤ) ^ (n - 3)) := by
  rw [twoPowD_def, twoPowS_five_eighth hn]; ring

/-- Squaring identity for `twoPowD`: `d_j(n)^2 = d_{2j}(n) + 2 * d_j(n)`. -/
theorem twoPowD_sq (n : ℕ) (j : ℤ) : twoPowD n j ^ 2 = twoPowD n (2 * j) + 2 * twoPowD n j := by
  rw [twoPowD_def, twoPowD_def]; linear_combination twoPowS_sq n j

/-- Eighth-period square (`3 ≤ n`): `d_{2^{n-3}}(n)^2 = 3 + 2 * s_{2^{n-3}}(n)`. -/
theorem twoPowD_eighth_sq {n : ℕ} (hn : 3 ≤ n) :
    twoPowD n ((2 : ℤ) ^ (n - 3)) ^ 2 = 3 + 2 * twoPowS n ((2 : ℤ) ^ (n - 3)) := by
  rw [twoPowD_sq, show 2 * (2 : ℤ) ^ (n - 3) = (2 : ℤ) ^ (n - 2) by
    rw [two_pow_int_split (show n - 2 = 1 + (n - 3) by omega)]; ring,
    twoPowD_quarter (by omega), twoPowD_def]; ring

/-- Seven-eighth-period square (`3 ≤ n`): `d_{7 * 2^{n-3}}(n)^2 = 3 + 2 * s_{2^{n-3}}(n)`. -/
theorem twoPowD_seven_eighth_sq {n : ℕ} (hn : 3 ≤ n) :
    twoPowD n (7 * (2 : ℤ) ^ (n - 3)) ^ 2 = 3 + 2 * twoPowS n ((2 : ℤ) ^ (n - 3)) := by
  rw [twoPowD_seven_eighth hn, ← twoPowD_def, twoPowD_eighth_sq hn]

/-- Three-eighth-period square (`3 ≤ n`): `d_{3 * 2^{n-3}}(n)^2 = 3 - 2 * s_{2^{n-3}}(n)`. -/
theorem twoPowD_three_eighth_sq {n : ℕ} (hn : 3 ≤ n) :
    twoPowD n (3 * (2 : ℤ) ^ (n - 3)) ^ 2 = 3 - 2 * twoPowS n ((2 : ℤ) ^ (n - 3)) := by
  rw [twoPowD_three_eighth hn]; linear_combination twoPowS_eighth_sq hn

/-- Five-eighth-period square (`3 ≤ n`): `d_{5 * 2^{n-3}}(n)^2 = 3 - 2 * s_{2^{n-3}}(n)`. -/
theorem twoPowD_five_eighth_sq {n : ℕ} (hn : 3 ≤ n) :
    twoPowD n (5 * (2 : ℤ) ^ (n - 3)) ^ 2 = 3 - 2 * twoPowS n ((2 : ℤ) ^ (n - 3)) := by
  rw [twoPowD_five_eighth hn, ← twoPowD_three_eighth hn, twoPowD_three_eighth_sq hn]

/-- Expansion of `d_j * d_k` via `twoPowS`: `d_j * d_k = 1 + s_j + s_k + s_{k+j} + s_{k-j}`. -/
theorem twoPowD_mul_twoPowD_eq_one_add_twoPowS (n : ℕ) (j k : ℤ) :
    twoPowD n j * twoPowD n k =
      1 + twoPowS n j + twoPowS n k + twoPowS n (k + j) + twoPowS n (k - j) := by
  rw [twoPowD_def, twoPowD_def, add_comm k j]; linear_combination twoPowS_mul_twoPowS n j k

/-- Expansion of `d_j * d_k` via `twoPowD`: `d_j * d_k = -3 + d_j + d_k + d_{k+j} + d_{k-j}`. -/
theorem twoPowD_mul_twoPowD (n : ℕ) (j k : ℤ) :
    twoPowD n j * twoPowD n k =
      -3 + twoPowD n j + twoPowD n k + twoPowD n (k + j) + twoPowD n (k - j) := by
  rw [twoPowD_mul_twoPowD_eq_one_add_twoPowS]; simp only [twoPowD_def]; ring

/-- Cubic norm-like identity `(2 - s_j(n)) * d_j(n)^2 = 2 - s_{3j}(n)`. -/
theorem two_sub_twoPowS_mul_twoPowD_sq (n : ℕ) (j : ℤ) :
    (2 - twoPowS n j) * twoPowD n j ^ 2 = 2 - twoPowS n (3 * j) := by
  have hs3 : twoPowS n j * twoPowS n (2 * j) = twoPowS n (3 * j) + twoPowS n j := by
    have h := twoPowS_mul_twoPowS n j (2 * j)
    rwa [show j + 2 * j = 3 * j by ring, show 2 * j - j = j by ring] at h
  rw [twoPowD_sq, twoPowD_def, twoPowD_def]; linear_combination -hs3 - 2 * twoPowS_sq n j

/-- Cyclotomic cubic difference factorization in `CyclotomicField (2 ^ n) ℚ`. -/
theorem one_sub_twoPowZeta_zpow_three_mul (n : ℕ) (j : ℤ) :
    1 - twoPowZeta n ^ (3 * j) =
      (1 - twoPowZeta n ^ j) * (twoPowZeta n ^ j *
        ((twoPowD n j : realCyclotomicFieldTwoPow n) : CyclotomicField (2 ^ n) ℚ)) := by
  have hz := twoPowZeta_ne_zero n; rw [coe_twoPowD]
  have hinv : twoPowZeta n ^ j * twoPowZeta n ^ (-j) = 1 := by
    rw [← zpow_add₀ hz, add_neg_cancel, zpow_zero]
  have h3 : (twoPowZeta n ^ j) ^ 3 = twoPowZeta n ^ (3 * j) := by
    rw [← zpow_natCast, ← zpow_mul, Nat.cast_ofNat, mul_comm]
  linear_combination -(1 - twoPowZeta n ^ j) * hinv + h3

end SequenceTwoPowD

section SequenceTwoPowR

/-- Factorization of `twoPowR` for `3 ≤ n`: `r_j(n) = s_{2^{n-3}}(n) * s_{2^{n-3} - j}(n)`. -/
theorem twoPowR_eq_twoPowS_eighth_mul {n : ℕ} (hn : 3 ≤ n) (j : ℤ) :
    twoPowR n j = twoPowS n ((2 : ℤ) ^ (n - 3)) * twoPowS n ((2 : ℤ) ^ (n - 3) - j) := by
  rw [twoPowS_mul_twoPowS, show (2 : ℤ) ^ (n - 3) + ((2 : ℤ) ^ (n - 3) - j) =
    (2 : ℤ) ^ (n - 2) - j by rw [two_pow_int_split (show n - 2 = 1 + (n - 3) by omega)]; ring,
    show (2 : ℤ) ^ (n - 3) - j - (2 : ℤ) ^ (n - 3) = -j by ring,
    twoPowS_neg, add_comm, ← twoPowR_def]

/-- Periodicity of `twoPowR n`: `r_{j + 2^n}(n) = r_j(n)`. -/
theorem twoPowR_add_two_pow (n : ℕ) (j : ℤ) : twoPowR n (j + (2 : ℤ) ^ n) = twoPowR n j := by
  rw [twoPowR_def, twoPowR_def, twoPowS_add_two_pow]
  exact congrArg _ (twoPowS_eq_of_modEq (Int.modEq_iff_dvd.mpr ⟨1, by ring⟩))

/-- `twoPowR n` depends only on the index modulo `(2 : ℤ) ^ n`. -/
theorem twoPowR_eq_of_modEq {n : ℕ} {j₁ j₂ : ℤ} (h : j₁ ≡ j₂ [ZMOD (2 : ℤ) ^ n]) :
    twoPowR n j₁ = twoPowR n j₂ := by
  rw [twoPowR_def, twoPowR_def, twoPowS_eq_of_modEq h,
    twoPowS_eq_of_modEq ((Int.ModEq.refl _).sub h)]

/-- Quarter-period reflection of `twoPowR`: `r_{2^{n-2} - j}(n) = r_j(n)`. -/
theorem twoPowR_quarter_sub (n : ℕ) (j : ℤ) :
    twoPowR n ((2 : ℤ) ^ (n - 2) - j) = twoPowR n j := by
  rw [twoPowR_def, sub_sub_cancel, add_comm, ← twoPowR_def]

/-- Quarter-period shift identity `r_{-j}(n) = r_{2^{n-2} + j}(n)`. -/
theorem twoPowR_neg_eq_quarter_add (n : ℕ) (j : ℤ) :
    twoPowR n (-j) = twoPowR n ((2 : ℤ) ^ (n - 2) + j) := by
  rw [twoPowR_def, twoPowR_def, twoPowS_neg, sub_neg_eq_add,
    show (2 : ℤ) ^ (n - 2) - ((2 : ℤ) ^ (n - 2) + j) = -j by ring, twoPowS_neg, add_comm]

/-- For `1 ≤ n`, half-period negation `r_{j + 2^{n-1}}(n) = -r_j(n)`. -/
theorem twoPowR_add_half {n : ℕ} (hn : 1 ≤ n) (j : ℤ) :
    twoPowR n (j + (2 : ℤ) ^ (n - 1)) = -twoPowR n j := by
  rw [twoPowR_def, twoPowR_def, twoPowS_add_half hn]
  have h : (2 : ℤ) ^ (n - 2) - (j + (2 : ℤ) ^ (n - 1)) ≡
      ((2 : ℤ) ^ (n - 2) - j) + (2 : ℤ) ^ (n - 1) [ZMOD (2 : ℤ) ^ n] :=
    Int.modEq_iff_dvd.mpr ⟨1, by rw [two_pow_int_split (show n = 1 + (n - 1) by omega)]; ring⟩
  rw [twoPowS_eq_of_modEq h, twoPowS_add_half hn]; ring

/-- For `2 ≤ n`, `r_{2^{n-2} + j}(n) = r_j(n) - 2 * s_{2^{n-2} - j}(n)`. -/
theorem twoPowR_quarter_add {n : ℕ} (hn : 2 ≤ n) (j : ℤ) :
    twoPowR n ((2 : ℤ) ^ (n - 2) + j) =
      twoPowR n j - 2 * twoPowS n ((2 : ℤ) ^ (n - 2) - j) := by
  rw [← twoPowR_neg_eq_quarter_add, twoPowR_def n (-j), twoPowS_neg, sub_neg_eq_add,
    twoPowS_quarter_add hn, twoPowR_def]; ring

/-- Value `r_0(n) = 2` (`2 ≤ n`). -/
theorem twoPowR_zero {n : ℕ} (hn : 2 ≤ n) : twoPowR n 0 = 2 := by
  rw [twoPowR_def, sub_zero, twoPowS_zero, twoPowS_quarter hn, add_zero]

/-- Eighth-period value `r_{2^{n-3}}(n) = 2 * s_{2^{n-3}}(n)` (`3 ≤ n`). -/
theorem twoPowR_eighth {n : ℕ} (hn : 3 ≤ n) :
    twoPowR n ((2 : ℤ) ^ (n - 3)) = 2 * twoPowS n ((2 : ℤ) ^ (n - 3)) := by
  rw [twoPowR_eq_twoPowS_eighth_mul hn, sub_self, twoPowS_zero, mul_comm]

/-- Quarter-period value `r_{2^{n-2}}(n) = 2` (`2 ≤ n`). -/
theorem twoPowR_quarter {n : ℕ} (hn : 2 ≤ n) : twoPowR n ((2 : ℤ) ^ (n - 2)) = 2 := by
  simpa using (twoPowR_quarter_sub n 0).trans (twoPowR_zero hn)

/-- Three-eighth-period value `r_{3 * 2^{n-3}}(n) = 0` (`3 ≤ n`). -/
theorem twoPowR_three_eighth {n : ℕ} (hn : 3 ≤ n) : twoPowR n (3 * (2 : ℤ) ^ (n - 3)) = 0 := by
  rw [twoPowR_def, twoPowS_three_eighth hn,
    show (2 : ℤ) ^ (n - 2) - 3 * (2 : ℤ) ^ (n - 3) = -(2 : ℤ) ^ (n - 3) by
      rw [two_pow_int_split (show n - 2 = 1 + (n - 3) by omega)]; ring,
    twoPowS_neg, neg_add_cancel]

/-- Half-period value `r_{2^{n-1}}(n) = -2` (`2 ≤ n`). -/
theorem twoPowR_half {n : ℕ} (hn : 2 ≤ n) : twoPowR n ((2 : ℤ) ^ (n - 1)) = -2 := by
  simpa [twoPowR_zero hn] using twoPowR_add_half (n := n) (by omega) 0

/-- Five-eighth-period value `r_{5 * 2^{n-3}}(n) = -2 * s_{2^{n-3}}(n)` (`3 ≤ n`). -/
theorem twoPowR_five_eighth {n : ℕ} (hn : 3 ≤ n) :
    twoPowR n (5 * (2 : ℤ) ^ (n - 3)) = -2 * twoPowS n ((2 : ℤ) ^ (n - 3)) := by
  rw [show 5 * (2 : ℤ) ^ (n - 3) = (2 : ℤ) ^ (n - 3) + (2 : ℤ) ^ (n - 1) by
    rw [two_pow_int_split (show n - 1 = 2 + (n - 3) by omega)]; ring,
    twoPowR_add_half (by omega), twoPowR_eighth hn]; ring

/-- Three-quarter-period value `r_{3 * 2^{n-2}}(n) = -2` (`2 ≤ n`). -/
theorem twoPowR_three_quarter {n : ℕ} (hn : 2 ≤ n) : twoPowR n (3 * (2 : ℤ) ^ (n - 2)) = -2 := by
  rw [show 3 * (2 : ℤ) ^ (n - 2) = (2 : ℤ) ^ (n - 2) + (2 : ℤ) ^ (n - 1) by
    rw [two_pow_int_split (show n - 1 = 1 + (n - 2) by omega)]; ring,
    twoPowR_add_half (by omega), twoPowR_quarter hn]

/-- Seven-eighth-period value `r_{7 * 2^{n-3}}(n) = 0` (`3 ≤ n`). -/
theorem twoPowR_seven_eighth {n : ℕ} (hn : 3 ≤ n) : twoPowR n (7 * (2 : ℤ) ^ (n - 3)) = 0 := by
  rw [show 7 * (2 : ℤ) ^ (n - 3) = 3 * (2 : ℤ) ^ (n - 3) + (2 : ℤ) ^ (n - 1) by
    rw [two_pow_int_split (show n - 1 = 2 + (n - 3) by omega)]; ring,
    twoPowR_add_half (by omega), twoPowR_three_eighth hn, neg_zero]

/-- Central symmetry of blocks `R_0, R_2` (`3 ≤ n`, `k ∈ {0, 2}`). -/
theorem twoPowR_block_symm_even {n : ℕ} (hn : 3 ≤ n) {k : ℤ} (hk : k = 0 ∨ k = 2) (j : ℤ) :
    twoPowR n ((2 : ℤ) ^ (n - 3) * (2 * k + 1) + j) =
      twoPowR n ((2 : ℤ) ^ (n - 3) * (2 * k + 1) - j) := by
  have h0 : twoPowR n ((2 : ℤ) ^ (n - 3) + j) = twoPowR n ((2 : ℤ) ^ (n - 3) - j) := by
    rw [← twoPowR_quarter_sub n ((2 : ℤ) ^ (n - 3) + j)]; congr 1
    rw [two_pow_int_split (show n - 2 = 1 + (n - 3) by omega)]; ring
  rcases hk with rfl | rfl
  · simpa using h0
  · have h4 := two_pow_int_split (show n - 1 = 2 + (n - 3) by omega)
    rw [show (2 : ℤ) ^ (n - 3) * (2 * 2 + 1) + j = ((2 : ℤ) ^ (n - 3) + j) + (2 : ℤ) ^ (n - 1) by
          linarith,
      show (2 : ℤ) ^ (n - 3) * (2 * 2 + 1) - j = ((2 : ℤ) ^ (n - 3) - j) + (2 : ℤ) ^ (n - 1) by
          linarith,
      twoPowR_add_half (by omega), twoPowR_add_half (by omega), h0]

/-- Central antisymmetry of blocks `R_1, R_3` (`3 ≤ n`, `k ∈ {1, 3}`). -/
theorem twoPowR_block_antisymm_odd {n : ℕ} (hn : 3 ≤ n) {k : ℤ} (hk : k = 1 ∨ k = 3) (j : ℤ) :
    twoPowR n ((2 : ℤ) ^ (n - 3) * (2 * k + 1) + j) =
      -twoPowR n ((2 : ℤ) ^ (n - 3) * (2 * k + 1) - j) := by
  have h1 : twoPowR n ((2 : ℤ) ^ (n - 3) * 3 + j) =
      -twoPowR n ((2 : ℤ) ^ (n - 3) * 3 - j) := by
    rw [twoPowR_eq_twoPowS_eighth_mul hn, twoPowR_eq_twoPowS_eighth_mul hn]
    have h2 := two_pow_int_split (show n - 2 = 1 + (n - 3) by omega)
    rw [show (2 : ℤ) ^ (n - 3) - ((2 : ℤ) ^ (n - 3) * 3 + j) = -((2 : ℤ) ^ (n - 2) + j) by linarith,
      show (2 : ℤ) ^ (n - 3) - ((2 : ℤ) ^ (n - 3) * 3 - j) = -((2 : ℤ) ^ (n - 2) - j) by linarith,
      twoPowS_neg, twoPowS_neg, twoPowS_quarter_add (by omega), mul_neg]
  rcases hk with rfl | rfl
  · simpa using h1
  · have h4 := two_pow_int_split (show n - 1 = 2 + (n - 3) by omega)
    rw [show (2 : ℤ) ^ (n - 3) * (2 * 3 + 1) + j =
          ((2 : ℤ) ^ (n - 3) * 3 + j) + (2 : ℤ) ^ (n - 1) by linarith,
      show (2 : ℤ) ^ (n - 3) * (2 * 3 + 1) - j =
          ((2 : ℤ) ^ (n - 3) * 3 - j) + (2 : ℤ) ^ (n - 1) by linarith,
      twoPowR_add_half (by omega), twoPowR_add_half (by omega), h1, neg_neg]

end SequenceTwoPowR

section CrossSequenceProducts

/-- Exact cross-product `s_j(n) * d_k(n) = s_j(n) + s_{k - j}(n) + s_{k + j}(n)`. -/
theorem twoPowS_mul_twoPowD (n : ℕ) (j k : ℤ) :
    twoPowS n j * twoPowD n k = twoPowS n j + twoPowS n (k - j) + twoPowS n (k + j) := by
  rw [twoPowD_def, mul_add, mul_one, twoPowS_mul_twoPowS, add_comm j k]; ring

/-- Diagonal `SD` product: `s_k(n) * d_k(n) = 2 + s_k(n) + s_{2k}(n)`. -/
theorem twoPowS_mul_twoPowD_self (n : ℕ) (k : ℤ) :
    twoPowS n k * twoPowD n k = 2 + twoPowS n k + twoPowS n (2 * k) := by
  rw [twoPowS_mul_twoPowD, sub_self, twoPowS_zero, two_mul]; ring

/-- Diagonal `SD` product in terms of `twoPowD`: `s_k(n) * d_k(n) = d_k(n) + d_{2k}(n)`. -/
theorem twoPowS_mul_twoPowD_self_eq_twoPowD_add (n : ℕ) (k : ℤ) :
    twoPowS n k * twoPowD n k = twoPowD n k + twoPowD n (2 * k) := by
  rw [twoPowS_mul_twoPowD_self, twoPowD_def, twoPowD_def]; ring

/-- Exact cross-product `s_j(n) * r_k(n) = r_{k - j}(n) + r_{k + j}(n)`. -/
theorem twoPowS_mul_twoPowR (n : ℕ) (j k : ℤ) :
    twoPowS n j * twoPowR n k = twoPowR n (k - j) + twoPowR n (k + j) := by
  rw [twoPowR_def, mul_add, twoPowS_mul_twoPowS, twoPowS_mul_twoPowS, twoPowR_def, twoPowR_def,
    show j + ((2 : ℤ) ^ (n - 2) - k) = (2 : ℤ) ^ (n - 2) - (k - j) by ring,
    show (2 : ℤ) ^ (n - 2) - k - j = (2 : ℤ) ^ (n - 2) - (k + j) by ring, add_comm j k]; ring

/-- Diagonal `SR` product (`2 ≤ n`): `s_k(n) * r_k(n) = 2 + r_{2k}(n)`. -/
theorem twoPowS_mul_twoPowR_self {n : ℕ} (hn : 2 ≤ n) (k : ℤ) :
    twoPowS n k * twoPowR n k = 2 + twoPowR n (2 * k) := by
  rw [twoPowS_mul_twoPowR, sub_self, twoPowR_zero hn, two_mul]

/-- Exact cross-product `d_j(n) * r_k(n) = r_k(n) + r_{k + j}(n) + r_{k - j}(n)`. -/
theorem twoPowD_mul_twoPowR (n : ℕ) (j k : ℤ) :
    twoPowD n j * twoPowR n k = twoPowR n k + twoPowR n (k + j) + twoPowR n (k - j) := by
  rw [twoPowD_def, add_mul, one_mul, twoPowS_mul_twoPowR]; ring

/-- Diagonal `DR` product (`2 ≤ n`): `d_k(n) * r_k(n) = 2 + r_k(n) + r_{2k}(n)`. -/
theorem twoPowD_mul_twoPowR_self {n : ℕ} (hn : 2 ≤ n) (k : ℤ) :
    twoPowD n k * twoPowR n k = 2 + twoPowR n k + twoPowR n (2 * k) := by
  rw [twoPowD_mul_twoPowR, sub_self, twoPowR_zero hn, two_mul]; ring

/-- Double-index `DR` product: `d_{2k}(n) * r_k(n) = r_k(n) + r_{3k}(n) + r_{-k}(n)`. -/
theorem twoPowD_two_mul_mul_twoPowR (n : ℕ) (k : ℤ) :
    twoPowD n (2 * k) * twoPowR n k = twoPowR n k + twoPowR n (3 * k) + twoPowR n (-k) := by
  rw [twoPowD_mul_twoPowR, show k + 2 * k = 3 * k by ring, show k - 2 * k = -k by ring]

/-- Exact double-index `DR` product: `d_k(n) * r_{2k}(n) = r_{2k}(n) + r_{3k}(n) + r_k(n)`. -/
theorem twoPowD_mul_twoPowR_two_mul (n : ℕ) (k : ℤ) :
    twoPowD n k * twoPowR n (2 * k) = twoPowR n (2 * k) + twoPowR n (3 * k) + twoPowR n k := by
  rw [twoPowD_mul_twoPowR, show 2 * k + k = 3 * k by ring, show 2 * k - k = k by ring]

end CrossSequenceProducts

/-! ### 3. Mod-2 Reductions in `twoPowModTwo n` -/

private lemma charTwo_two_eq_zero (n : ℕ) : (2 : twoPowModTwo n) = 0 :=
  CharP.ofNat_eq_zero (twoPowModTwo n) 2

private lemma charTwo_neg_eq_self (n : ℕ) (x : twoPowModTwo n) : -x = x := CharTwo.neg_eq x

private lemma modEq_shift_congr {α : Type*} (f : ℤ → α) {P : ℤ}
    (hstep : ∀ x : ℤ, f (x + P) = f x) {j₁ j₂ : ℤ} (h : j₁ ≡ j₂ [ZMOD P]) : f j₁ = f j₂ := by
  obtain ⟨k, hk⟩ := h.symm.dvd
  have hmul : ∀ m : ℤ, f (j₂ + P * m) = f j₂ := fun m ↦ by
    induction m using Int.induction_on with
    | zero => simp
    | succ m ih => rw [show j₂ + P * ((m : ℤ) + 1) = (j₂ + P * (m : ℤ)) + P by ring, hstep, ih]
    | pred m ih => rw [← ih, ← hstep (j₂ + P * (-(m : ℤ) - 1))]; congr 1; ring
  rw [show j₁ = j₂ + P * k by linarith, hmul k]

section ModTwoSequenceS

/-- Half-periodicity of `twoPowS` modulo `2` (`1 ≤ n`): `s_{j + 2^{n-1}}(n) ≡ s_j(n)`. -/
theorem twoPowModTwoMk_twoPowS_add_half {n : ℕ} (hn : 1 ≤ n) (j : ℤ) :
    twoPowModTwoMk n (twoPowS n (j + (2 : ℤ) ^ (n - 1))) = twoPowModTwoMk n (twoPowS n j) := by
  rw [twoPowS_add_half hn, map_neg, charTwo_neg_eq_self]

/-- Congruence of `twoPowS` modulo `2` from index congruence modulo `2 ^ (n - 1)` (`1 ≤ n`). -/
theorem twoPowModTwoMk_twoPowS_eq_of_modEq {n : ℕ} (hn : 1 ≤ n) {j₁ j₂ : ℤ}
    (h : j₁ ≡ j₂ [ZMOD (2 : ℤ) ^ (n - 1)]) :
    twoPowModTwoMk n (twoPowS n j₁) = twoPowModTwoMk n (twoPowS n j₂) :=
  modEq_shift_congr (fun j ↦ twoPowModTwoMk n (twoPowS n j))
    (twoPowModTwoMk_twoPowS_add_half hn) h

/-- Modulo `2`, `s_0(n) ≡ 0`. -/
theorem twoPowModTwoMk_twoPowS_zero (n : ℕ) : twoPowModTwoMk n (twoPowS n 0) = 0 := by
  rw [twoPowS_zero, map_ofNat, charTwo_two_eq_zero]

/-- Modulo `2`, `s_{2^{n-2}}(n) ≡ 0` (`2 ≤ n`). -/
theorem twoPowModTwoMk_twoPowS_quarter {n : ℕ} (hn : 2 ≤ n) :
    twoPowModTwoMk n (twoPowS n ((2 : ℤ) ^ (n - 2))) = 0 := by rw [twoPowS_quarter hn, map_zero]

/-- Modulo `2`, `s_{3 * 2^{n-3}}(n) ≡ s_{2^{n-3}}(n)` (`3 ≤ n`). -/
theorem twoPowModTwoMk_twoPowS_three_eighth {n : ℕ} (hn : 3 ≤ n) :
    twoPowModTwoMk n (twoPowS n (3 * (2 : ℤ) ^ (n - 3))) =
      twoPowModTwoMk n (twoPowS n ((2 : ℤ) ^ (n - 3))) := by
  rw [twoPowS_three_eighth hn, map_neg, charTwo_neg_eq_self]

/-- Modulo `2`, `s_{2^{n-1} - j}(n) ≡ s_j(n)` (`1 ≤ n`). -/
theorem twoPowModTwoMk_twoPowS_half_sub {n : ℕ} (hn : 1 ≤ n) (j : ℤ) :
    twoPowModTwoMk n (twoPowS n ((2 : ℤ) ^ (n - 1) - j)) = twoPowModTwoMk n (twoPowS n j) := by
  rw [twoPowS_half_sub hn, map_neg, charTwo_neg_eq_self]

/-- Modulo `2`, `s_{2^{n-2} + j}(n) ≡ s_{2^{n-2} - j}(n)` (`2 ≤ n`). -/
theorem twoPowModTwoMk_twoPowS_quarter_add {n : ℕ} (hn : 2 ≤ n) (j : ℤ) :
    twoPowModTwoMk n (twoPowS n ((2 : ℤ) ^ (n - 2) + j)) =
      twoPowModTwoMk n (twoPowS n ((2 : ℤ) ^ (n - 2) - j)) := by
  rw [twoPowS_quarter_add hn, map_neg, charTwo_neg_eq_self]

/-- Squaring Frobenius for `twoPowS` modulo `2`: `s_k(n)^2 ≡ s_{2k}(n)`. -/
theorem twoPowModTwoMk_twoPowS_sq (n : ℕ) (k : ℤ) :
    twoPowModTwoMk n (twoPowS n k) ^ 2 = twoPowModTwoMk n (twoPowS n (2 * k)) := by
  rw [← map_pow, twoPowS_sq, map_add, map_ofNat, charTwo_two_eq_zero, add_zero]

/-- Iterated `2`-power Frobenius for `twoPowS` mod `2`: `(s_k)^{2^l} ≡ s_{2^l * k}`. -/
theorem twoPowModTwoMk_twoPowS_pow_two_pow (n : ℕ) (k : ℤ) (l : ℕ) :
    twoPowModTwoMk n (twoPowS n k) ^ (2 ^ l) =
      twoPowModTwoMk n (twoPowS n ((2 : ℤ) ^ l * k)) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ, pow_mul, ih, twoPowModTwoMk_twoPowS_sq,
      show 2 * ((2 : ℤ) ^ l * k) = (2 : ℤ) ^ (l + 1) * k by rw [pow_succ']; ring]

/-- Eighth-period nilpotency `(s_{2^{n-3}}(n))^2 ≡ 0 (mod 2)` (`3 ≤ n`). -/
theorem twoPowModTwoMk_twoPowS_eighth_sq {n : ℕ} (hn : 3 ≤ n) :
    twoPowModTwoMk n (twoPowS n ((2 : ℤ) ^ (n - 3))) ^ 2 = 0 := by
  rw [← map_pow, twoPowS_eighth_sq hn, map_ofNat, charTwo_two_eq_zero]

end ModTwoSequenceS

section ModTwoSequenceD

/-- Half-periodicity of `twoPowD` modulo `2` (`1 ≤ n`): `d_{j + 2^{n-1}}(n) ≡ d_j(n)`. -/
theorem twoPowModTwoMk_twoPowD_add_half {n : ℕ} (hn : 1 ≤ n) (j : ℤ) :
    twoPowModTwoMk n (twoPowD n (j + (2 : ℤ) ^ (n - 1))) = twoPowModTwoMk n (twoPowD n j) := by
  rw [twoPowD_def, twoPowD_def, map_add, map_add, twoPowModTwoMk_twoPowS_add_half hn]

/-- Congruence of `twoPowD` modulo `2` from index congruence modulo `2 ^ (n - 1)` (`1 ≤ n`). -/
theorem twoPowModTwoMk_twoPowD_eq_of_modEq {n : ℕ} (hn : 1 ≤ n) {j₁ j₂ : ℤ}
    (h : j₁ ≡ j₂ [ZMOD (2 : ℤ) ^ (n - 1)]) :
    twoPowModTwoMk n (twoPowD n j₁) = twoPowModTwoMk n (twoPowD n j₂) := by
  rw [twoPowD_def, twoPowD_def, map_add, map_add, twoPowModTwoMk_twoPowS_eq_of_modEq hn h]

/-- Modulo `2`, `d_0(n) ≡ 1`. -/
theorem twoPowModTwoMk_twoPowD_zero (n : ℕ) : twoPowModTwoMk n (twoPowD n 0) = 1 := by
  rw [twoPowD_def, map_add, map_one, twoPowModTwoMk_twoPowS_zero, add_zero]

/-- Modulo `2`, `d_{2^{n-2} * k}(n) ≡ 1` (`2 ≤ n`). -/
theorem twoPowModTwoMk_twoPowD_quarter_mul {n : ℕ} (hn : 2 ≤ n) (k : ℤ) :
    twoPowModTwoMk n (twoPowD n ((2 : ℤ) ^ (n - 2) * k)) = 1 := by
  have hmod : (2 : ℤ) ^ (n - 2) * k ≡ (2 : ℤ) ^ (n - 2) * (k % 2) [ZMOD (2 : ℤ) ^ (n - 1)] := by
    refine Int.modEq_iff_dvd.mpr ⟨-(k / 2), ?_⟩
    rw [two_pow_int_split (show n - 1 = 1 + (n - 2) by omega)]
    have hdiv : k - k % 2 = 2 * (k / 2) := by omega
    calc (2 : ℤ) ^ (n - 2) * (k % 2) - (2 : ℤ) ^ (n - 2) * k
      _ = -(2 : ℤ) ^ (n - 2) * (2 * (k / 2)) := by rw [← hdiv]; ring
      _ = 2 ^ 1 * (2 : ℤ) ^ (n - 2) * -(k / 2) := by ring
  rw [twoPowModTwoMk_twoPowD_eq_of_modEq (by omega) hmod]
  rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with h0 | h1
  · rw [h0, mul_zero, twoPowModTwoMk_twoPowD_zero]
  · rw [h1, mul_one, twoPowD_quarter hn, map_one]

/-- Modulo `2`, `d_{2^{n-1} - j}(n) ≡ d_j(n)` (`1 ≤ n`). -/
theorem twoPowModTwoMk_twoPowD_half_sub {n : ℕ} (hn : 1 ≤ n) (j : ℤ) :
    twoPowModTwoMk n (twoPowD n ((2 : ℤ) ^ (n - 1) - j)) = twoPowModTwoMk n (twoPowD n j) := by
  rw [twoPowD_def, twoPowD_def, map_add, map_add, twoPowModTwoMk_twoPowS_half_sub hn]

/-- Modulo `2`, `d_{2^{n-2} + j}(n) ≡ d_{2^{n-2} - j}(n)` (`2 ≤ n`). -/
theorem twoPowModTwoMk_twoPowD_quarter_add {n : ℕ} (hn : 2 ≤ n) (j : ℤ) :
    twoPowModTwoMk n (twoPowD n ((2 : ℤ) ^ (n - 2) + j)) =
      twoPowModTwoMk n (twoPowD n ((2 : ℤ) ^ (n - 2) - j)) := by
  rw [twoPowD_def, twoPowD_def, map_add, map_add, twoPowModTwoMk_twoPowS_quarter_add hn]

/-- Squaring Frobenius for `twoPowD` modulo `2`: `d_k(n)^2 ≡ d_{2k}(n)`. -/
theorem twoPowModTwoMk_twoPowD_sq (n : ℕ) (k : ℤ) :
    twoPowModTwoMk n (twoPowD n k) ^ 2 = twoPowModTwoMk n (twoPowD n (2 * k)) := by
  rw [← map_pow, twoPowD_sq, map_add, map_mul, map_ofNat, charTwo_two_eq_zero, zero_mul, add_zero]

/-- Iterated `2`-power Frobenius for `twoPowD` mod `2`: `(d_k)^{2^l} ≡ d_{2^l * k}`. -/
theorem twoPowModTwoMk_twoPowD_pow_two_pow (n : ℕ) (k : ℤ) (l : ℕ) :
    twoPowModTwoMk n (twoPowD n k) ^ (2 ^ l) =
      twoPowModTwoMk n (twoPowD n ((2 : ℤ) ^ l * k)) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ, pow_mul, ih, twoPowModTwoMk_twoPowD_sq,
      show 2 * ((2 : ℤ) ^ l * k) = (2 : ℤ) ^ (l + 1) * k by rw [pow_succ']; ring]

/-- Quarter-power congruence `(d_k(n) mod 2) ^ (2 ^ (n - 2)) = 1` (`2 ≤ n`). -/
theorem twoPowModTwoMk_twoPowD_pow_quarter {n : ℕ} (hn : 2 ≤ n) (k : ℤ) :
    twoPowModTwoMk n (twoPowD n k) ^ (2 ^ (n - 2)) = 1 := by
  rw [twoPowModTwoMk_twoPowD_pow_two_pow, twoPowModTwoMk_twoPowD_quarter_mul hn]

/-- Product expansion of `twoPowD` modulo `2`: `d_j * d_k ≡ 1 + d_j + d_k + d_{k+j} + d_{k-j}`. -/
theorem twoPowModTwoMk_twoPowD_mul_twoPowD (n : ℕ) (j k : ℤ) :
    twoPowModTwoMk n (twoPowD n j) * twoPowModTwoMk n (twoPowD n k) =
      1 + twoPowModTwoMk n (twoPowD n j) + twoPowModTwoMk n (twoPowD n k) +
        twoPowModTwoMk n (twoPowD n (k + j)) + twoPowModTwoMk n (twoPowD n (k - j)) := by
  rw [← map_mul, twoPowD_mul_twoPowD]
  have hneg3 : twoPowModTwoMk n (-3) = 1 := by
    rw [show (-3 : 𝓞 (realCyclotomicFieldTwoPow n)) = 1 - 2 * 2 by norm_num, map_sub, map_one,
      map_mul, map_ofNat, charTwo_two_eq_zero, zero_mul, sub_zero]
  simp only [map_add, hneg3]

end ModTwoSequenceD

section ModTwoSequenceR

/-- Representation of `twoPowR` modulo `2` via `twoPowD`: `r_j ≡ d_j + d_{2^{n-2} - j}`. -/
theorem twoPowModTwoMk_twoPowR_eq_twoPowD_add (n : ℕ) (j : ℤ) :
    twoPowModTwoMk n (twoPowR n j) =
      twoPowModTwoMk n (twoPowD n j) + twoPowModTwoMk n (twoPowD n ((2 : ℤ) ^ (n - 2) - j)) := by
  rw [twoPowR_eq_twoPowD_add_sub_two, map_sub, map_add, map_ofNat, charTwo_two_eq_zero, sub_zero]

/-- Quarter-periodicity of `twoPowR` modulo `2` (`2 ≤ n`): `r_{j + 2^{n-2}}(n) ≡ r_j(n)`. -/
theorem twoPowModTwoMk_twoPowR_add_quarter {n : ℕ} (hn : 2 ≤ n) (j : ℤ) :
    twoPowModTwoMk n (twoPowR n (j + (2 : ℤ) ^ (n - 2))) = twoPowModTwoMk n (twoPowR n j) := by
  rw [add_comm, twoPowR_quarter_add hn, map_sub, map_mul, map_ofNat, charTwo_two_eq_zero,
    zero_mul, sub_zero]

/-- Congruence of `twoPowR` modulo `2` from index congruence modulo `2 ^ (n - 2)` (`2 ≤ n`). -/
theorem twoPowModTwoMk_twoPowR_eq_of_modEq {n : ℕ} (hn : 2 ≤ n) {j₁ j₂ : ℤ}
    (h : j₁ ≡ j₂ [ZMOD (2 : ℤ) ^ (n - 2)]) :
    twoPowModTwoMk n (twoPowR n j₁) = twoPowModTwoMk n (twoPowR n j₂) :=
  modEq_shift_congr (fun j ↦ twoPowModTwoMk n (twoPowR n j))
    (twoPowModTwoMk_twoPowR_add_quarter hn) h

/-- Evenness of `twoPowR` modulo `2` (`2 ≤ n`): `r_{-j}(n) ≡ r_j(n)`. -/
theorem twoPowModTwoMk_twoPowR_neg {n : ℕ} (hn : 2 ≤ n) (j : ℤ) :
    twoPowModTwoMk n (twoPowR n (-j)) = twoPowModTwoMk n (twoPowR n j) := by
  rw [twoPowR_neg_eq_quarter_add, add_comm, twoPowModTwoMk_twoPowR_add_quarter hn]

/-- Modulo `2`, `r_0(n) ≡ 0` (`2 ≤ n`). -/
theorem twoPowModTwoMk_twoPowR_zero {n : ℕ} (hn : 2 ≤ n) :
    twoPowModTwoMk n (twoPowR n 0) = 0 := by rw [twoPowR_zero hn, map_ofNat, charTwo_two_eq_zero]

/-- Modulo `2`, `r_{2^{n-2}}(n) ≡ 0` (`2 ≤ n`). -/
theorem twoPowModTwoMk_twoPowR_quarter {n : ℕ} (hn : 2 ≤ n) :
    twoPowModTwoMk n (twoPowR n ((2 : ℤ) ^ (n - 2))) = 0 := by
  rw [twoPowR_quarter hn, map_ofNat, charTwo_two_eq_zero]

/-- Modulo `2`, `r_{2^{n-3}}(n) ≡ 0` (`3 ≤ n`). -/
theorem twoPowModTwoMk_twoPowR_eighth {n : ℕ} (hn : 3 ≤ n) :
    twoPowModTwoMk n (twoPowR n ((2 : ℤ) ^ (n - 3))) = 0 := by
  rw [twoPowR_eighth hn, map_mul, map_ofNat, charTwo_two_eq_zero, zero_mul]

/-- Central symmetry of `twoPowR` around `2^(n-3)` mod `2` (`3 ≤ n`). -/
theorem twoPowModTwoMk_twoPowR_eighth_add {n : ℕ} (hn : 3 ≤ n) (j : ℤ) :
    twoPowModTwoMk n (twoPowR n ((2 : ℤ) ^ (n - 3) + j)) =
      twoPowModTwoMk n (twoPowR n ((2 : ℤ) ^ (n - 3) - j)) :=
  congrArg (twoPowModTwoMk n) (by simpa using twoPowR_block_symm_even hn (Or.inl rfl) j)

/-- Mutual nilpotency of `twoPowR` modulo `2` (`2 ≤ n`). -/
theorem twoPowModTwoMk_twoPowR_mul_twoPowR {n : ℕ} (hn : 2 ≤ n) (j k : ℤ) :
    twoPowModTwoMk n (twoPowR n j) * twoPowModTwoMk n (twoPowR n k) = 0 := by
  rcases le_or_gt 3 n with hn3 | hn2
  · rw [twoPowR_eq_twoPowS_eighth_mul hn3 j, twoPowR_eq_twoPowS_eighth_mul hn3 k, map_mul, map_mul]
    linear_combination twoPowModTwoMk_twoPowS_eighth_sq hn3 *
      (twoPowModTwoMk n (twoPowS n ((2 : ℤ) ^ (n - 3) - j)) *
        twoPowModTwoMk n (twoPowS n ((2 : ℤ) ^ (n - 3) - k)))
  · obtain rfl : n = 2 := by omega
    have hj : j ≡ 0 [ZMOD (2 : ℤ) ^ (2 - 2)] := Int.modEq_iff_dvd.mpr ⟨-j, by ring⟩
    rw [twoPowModTwoMk_twoPowR_eq_of_modEq (by decide) hj,
      twoPowModTwoMk_twoPowR_zero (by decide), zero_mul]

end ModTwoSequenceR

section ModTwoCrossProducts

/-- Modulo `2`, `s_k(n) * d_k(n) ≡ s_k(n) + s_{2k}(n)`. -/
theorem twoPowModTwoMk_twoPowS_mul_twoPowD_self (n : ℕ) (k : ℤ) :
    twoPowModTwoMk n (twoPowS n k) * twoPowModTwoMk n (twoPowD n k) =
      twoPowModTwoMk n (twoPowS n k) + twoPowModTwoMk n (twoPowS n (2 * k)) := by
  rw [← map_mul, twoPowS_mul_twoPowD_self, map_add, map_add, map_ofNat, charTwo_two_eq_zero,
    zero_add]

/-- Modulo `2`, `s_k(n) * r_k(n) ≡ r_{2k}(n)` (`2 ≤ n`). -/
theorem twoPowModTwoMk_twoPowS_mul_twoPowR_self {n : ℕ} (hn : 2 ≤ n) (k : ℤ) :
    twoPowModTwoMk n (twoPowS n k) * twoPowModTwoMk n (twoPowR n k) =
      twoPowModTwoMk n (twoPowR n (2 * k)) := by
  rw [← map_mul, twoPowS_mul_twoPowR_self hn, map_add, map_ofNat, charTwo_two_eq_zero, zero_add]

/-- Modulo `2`, `d_k(n) * r_k(n) ≡ r_k(n) + r_{2k}(n)` (`2 ≤ n`). -/
theorem twoPowModTwoMk_twoPowD_mul_twoPowR_self {n : ℕ} (hn : 2 ≤ n) (k : ℤ) :
    twoPowModTwoMk n (twoPowD n k) * twoPowModTwoMk n (twoPowR n k) =
      twoPowModTwoMk n (twoPowR n k) + twoPowModTwoMk n (twoPowR n (2 * k)) := by
  rw [← map_mul, twoPowD_mul_twoPowR_self hn, map_add, map_add, map_ofNat, charTwo_two_eq_zero,
    zero_add]

/-- Modulo `2`, `d_{2k}(n) * r_k(n) ≡ r_{3k}(n)` (`2 ≤ n`). -/
theorem twoPowModTwoMk_twoPowD_two_mul_mul_twoPowR {n : ℕ} (hn : 2 ≤ n) (k : ℤ) :
    twoPowModTwoMk n (twoPowD n (2 * k)) * twoPowModTwoMk n (twoPowR n k) =
      twoPowModTwoMk n (twoPowR n (3 * k)) := by
  rw [← map_mul, twoPowD_two_mul_mul_twoPowR, map_add, map_add, twoPowModTwoMk_twoPowR_neg hn]
  have hdup : twoPowModTwoMk n (twoPowR n k) + twoPowModTwoMk n (twoPowR n k) = 0 := by
    rw [← two_mul, charTwo_two_eq_zero, zero_mul]
  linear_combination hdup

/-- Modulo `2`, `d_k(n) * r_{2k}(n) ≡ r_k(n) + r_{2k}(n) + r_{3k}(n)`. -/
theorem twoPowModTwoMk_twoPowD_mul_twoPowR_two_mul (n : ℕ) (k : ℤ) :
    twoPowModTwoMk n (twoPowD n k) * twoPowModTwoMk n (twoPowR n (2 * k)) =
      twoPowModTwoMk n (twoPowR n k) + twoPowModTwoMk n (twoPowR n (2 * k)) +
        twoPowModTwoMk n (twoPowR n (3 * k)) := by
  rw [← map_mul, twoPowD_mul_twoPowR_two_mul, map_add, map_add]; ring

end ModTwoCrossProducts

/-! ### 4. Concrete `[Nontrivial]` and Non-Vacuity Witnesses -/

private lemma twoPowModTwoMk_four_ne_zero_of_trace_one (x : 𝓞 (realCyclotomicFieldTwoPow 4))
    (htr : Algebra.trace ℚ (CyclotomicField (2 ^ 4) ℚ)
      (((x : realCyclotomicFieldTwoPow 4) : CyclotomicField (2 ^ 4) ℚ) *
        twoPowZeta 4 ^ (-1 : ℤ)) = 8) :
    twoPowModTwoMk 4 x ≠ 0 := fun h0 ↦ by
  have hfull : twoPowFullModTwoMk 4 (realRingOfIntegersMapTwoPow 4 x) = 0 := by
    rw [← twoPowModTwoIncl_mk, h0, map_zero]
  have hdim : (twoPowIntegralPowerBasis 4).dim = 8 := by
    simpa using twoPowIntegralPowerBasis_dim 4 (by decide)
  let i1 : Fin (twoPowIntegralPowerBasis 4).dim := ⟨1, by omega⟩
  have hev := (twoPowFullModTwoMk_eq_zero_iff 4 _).mp hfull i1
  have htr' := trace_mul_twoPowZeta_inv_pow (n := 4) (by decide)
    (realRingOfIntegersMapTwoPow 4 x) i1
  rw [coe_realRingOfIntegersMapTwoPow] at htr'
  change Algebra.trace ℚ (CyclotomicField (2 ^ 4) ℚ)
      (((x : realCyclotomicFieldTwoPow 4) : CyclotomicField (2 ^ 4) ℚ) * twoPowZeta 4 ^ (-1 : ℤ)) =
      (2 : ℚ) ^ (4 - 1) * (((twoPowIntegralPowerBasis 4).basis.repr
        (realRingOfIntegersMapTwoPow 4 x) i1 : ℤ) : ℚ) at htr'
  rw [htr, show ((2 : ℚ) ^ (4 - 1)) = 8 by norm_num] at htr'
  have hcoord : (twoPowIntegralPowerBasis 4).basis.repr (realRingOfIntegersMapTwoPow 4 x) i1 = 1 :=
    Int.cast_injective (by linarith :
      (((twoPowIntegralPowerBasis 4).basis.repr (realRingOfIntegersMapTwoPow 4 x) i1 : ℤ) : ℚ) = 1)
  exact (by decide : ¬ Even (1 : ℤ)) (hcoord ▸ hev)

private lemma trace_twoPowZeta_four_inv_zero :
    Algebra.trace ℚ (CyclotomicField (2 ^ 4) ℚ) (twoPowZeta 4 ^ (-(0 : ℤ))) = 8 := by
  rw [trace_twoPowZeta_inv_pow (by decide) 0]; norm_num

private lemma trace_twoPowZeta_four_inv_eq_zero {m : ℤ}
    (h16 : ¬ ((2 ^ 4 : ℕ) : ℤ) ∣ m) (h8 : ¬ ((2 ^ (4 - 1) : ℕ) : ℤ) ∣ m) :
    Algebra.trace ℚ (CyclotomicField (2 ^ 4) ℚ) (twoPowZeta 4 ^ (-m)) = 0 := by
  rw [trace_twoPowZeta_inv_pow (by decide) m,
    ite_eq_right (fun h ↦ absurd h h16), ite_eq_right (fun h ↦ absurd h h8)]

/-- Non-vacuity witness: `s_1(4) = α_4 + α_4⁻¹` is nonzero modulo `2` in `twoPowModTwo 4`. -/
theorem twoPowModTwoMk_four_twoPowS_one_ne_zero : twoPowModTwoMk 4 (twoPowS 4 1) ≠ 0 := by
  refine twoPowModTwoMk_four_ne_zero_of_trace_one (twoPowS 4 1) ?_
  have hz := twoPowZeta_ne_zero 4
  rw [coe_twoPowS, add_mul, ← zpow_add₀ hz, ← zpow_add₀ hz,
    show (1 + -1 : ℤ) = -(0 : ℤ) by norm_num, show (-1 + -1 : ℤ) = -(2 : ℤ) by norm_num,
    map_add, trace_twoPowZeta_four_inv_zero,
    trace_twoPowZeta_four_inv_eq_zero (by decide) (by decide), add_zero]

/-- Non-vacuity witness: `r_1(4) = s_1(4) + s_3(4)` is nonzero modulo `2` in `twoPowModTwo 4`. -/
theorem twoPowModTwoMk_four_twoPowR_one_ne_zero : twoPowModTwoMk 4 (twoPowR 4 1) ≠ 0 := by
  refine twoPowModTwoMk_four_ne_zero_of_trace_one (twoPowR 4 1) ?_
  have hz := twoPowZeta_ne_zero 4; rw [coe_twoPowR]
  have hmul : (twoPowZeta 4 ^ (1 : ℤ) + twoPowZeta 4 ^ (-1 : ℤ) +
        (twoPowZeta 4 ^ ((2 : ℤ) ^ (4 - 2) - 1) + twoPowZeta 4 ^ (1 - (2 : ℤ) ^ (4 - 2)))) *
        twoPowZeta 4 ^ (-1 : ℤ) =
      twoPowZeta 4 ^ (-(0 : ℤ)) + twoPowZeta 4 ^ (-(2 : ℤ)) +
        (twoPowZeta 4 ^ (-(-2 : ℤ)) + twoPowZeta 4 ^ (-(4 : ℤ))) := by
    simp only [add_mul, ← zpow_add₀ hz]; norm_num
  rw [hmul, map_add, map_add, map_add, trace_twoPowZeta_four_inv_zero,
    trace_twoPowZeta_four_inv_eq_zero (by decide) (by decide),
    trace_twoPowZeta_four_inv_eq_zero (by decide) (by decide),
    trace_twoPowZeta_four_inv_eq_zero (by decide) (by decide)]; norm_num

/-- Unit inverse witness: `d_1(3) * (-1 + s_1(3)) = 1` in `𝓞 (realCyclotomicFieldTwoPow 3)`. -/
theorem twoPowD_three_one_mul_neg_one_add_twoPowS :
    twoPowD 3 1 * (-1 + twoPowS 3 1) = 1 := by
  have hsq : twoPowS 3 1 ^ 2 = 2 := by simpa using twoPowS_eighth_sq (n := 3) (by decide)
  rw [twoPowD_def]; linear_combination hsq

end NumberField.TwoPowerCyclotomic
