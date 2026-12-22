module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
public import TauCeti.NumberTheory.NewtonPolygon.Irreducible
public import TauCeti.NumberTheory.Padics.LogGauge
public import TauCeti.RingTheory.Valuation.ToAdditive

import Mathlib.Algebra.Polynomial.SpecificDegree
import TauCeti.Analysis.Convex.Sequence.Rationality
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.Henselian.Basic

/-!
# Residual Polynomials over Discrete Valuation Rings and Henselian--Ore Lifting

For a discrete valuation ring `O` with fraction field `K`, residue field
`IsLocalRing.ResidueField O`,
and uniformizer `ϖ`, we construct the normalized real additive valuation
`IsDiscreteValuationRing.realAddVal O K`, the graded uniformizer residue maps
`IsDiscreteValuationRing.gradedResidue K ϖ m`, and the residual polynomial
`Polynomial.residualPolynomial f ϖ q` along the finite Newton face of any rational slope `q : ℚ`.
We establish degree, endpoint-unit, multiplicativity, and uniformizer-covariance laws, deduce Ore's
irreducibility criterion and factor-count bound on pure segments, and prove Henselian lifting of
nonzero simple residual roots at integer slopes `-m` to roots of exact valuation `m`.

## Main declarations

* `IsDiscreteValuationRing.realAddVal`, `PadicInt.realAddVal_eq_padicRealValuation`,
  `IsDiscreteValuationRing.gradedResidue`.
* `Polynomial.residualPolynomial`, `Polynomial.residualPolynomialHom`,
  `Polynomial.residualPolynomial_mul`, `Polynomial.residualPolynomial_mul_unit`.
* `Polynomial.irreducible_of_irreducible_residualPolynomial`,
  `Polynomial.card_normalizedFactors_le_residualPolynomial`,
  `Polynomial.exists_isRoot_realAddVal_eq_of_residualPolynomial`,
  `Polynomial.irreducible_X_sq_add_X_add_one_padic_two`,
  `Polynomial.exists_isRoot_one_add_p_X_add_p_cube_X_sq`.
-/

public section

open IsDiscreteValuationRing Polynomial TauCeti

/-! ### 1. Canonical Real Additive Valuation on the Fraction Field of a DVR -/

namespace IsDiscreteValuationRing

section RealAddVal
variable (O K : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field K] [Algebra O K] [IsFractionRing O K]

/-- Normalized real additive valuation on `Frac(O)`, sending `0 ↦ ⊤` and a uniformizer to `1`. -/
noncomputable def realAddVal : AddValuation K (WithTop ℝ) :=
  ((maximalIdeal O).valuation K).addVal.map
    { (Int.castAddHom ℝ).withTopMap with
      monotone' := WithTop.monotone_map_iff.mpr fun _ _ h ↦ Int.cast_le.mpr h } rfl

/-- `realAddVal O K` pushes `((maximalIdeal O).valuation K).addVal` forward along `ℤ → ℝ`. -/
theorem realAddVal_def : realAddVal O K = ((maximalIdeal O).valuation K).addVal.map
    { (Int.castAddHom ℝ).withTopMap with
      monotone' := WithTop.monotone_map_iff.mpr fun _ _ h ↦ Int.cast_le.mpr h } rfl := by rfl

variable {O K}

/-- Evaluating `realAddVal O K` casts the integer-valued discrete valuation to `WithTop ℝ`. -/
theorem realAddVal_apply (x : K) :
    realAddVal O K x = (((maximalIdeal O).valuation K).addVal x).map ((↑) : ℤ → ℝ) := by rfl

/-- The normalized real valuation of `0` is `⊤`. -/
@[grind =] theorem realAddVal_zero : realAddVal O K 0 = ⊤ := (realAddVal O K).map_zero

/-- The normalized real valuation of `1` is `0`. -/
@[grind =] theorem realAddVal_one : realAddVal O K 1 = 0 := (realAddVal O K).map_one

/-- An element of `K` has normalized real valuation `⊤` iff it is `0`. -/
@[grind =]
theorem realAddVal_eq_top_iff {x : K} : realAddVal O K x = ⊤ ↔ x = 0 := by simp [realAddVal_apply]

/-- On the ring of integers `O`, `realAddVal O K` restricts to the cast of `addVal O`. -/
@[simp, grind =]
theorem realAddVal_algebraMap (a : O) :
    realAddVal O K (algebraMap O K a) = (addVal O a).map ((↑) : ℕ → ℝ) := by
  rw [realAddVal_apply, Valuation.addVal_apply,
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, intValuation_maximalIdeal]
  cases addVal O a <;> simp [← WithZero.exp_eq_coe_ofAdd]

/-- Every uniformizer of `O` has normalized real valuation `1` in `K`. -/
theorem realAddVal_uniformizer {ϖ : O} (hϖ : Irreducible ϖ) :
    realAddVal O K (algebraMap O K ϖ) = 1 := by
  rw [realAddVal_algebraMap, addVal_uniformizer hϖ]; simp

/-- Integer powers of a uniformizer `ϖ` have normalized real valuation equal to the exponent. -/
theorem realAddVal_uniformizer_zpow {ϖ : O} (hϖ : Irreducible ϖ) (m : ℤ) :
    realAddVal O K (algebraMap O K ϖ ^ m) = ((m : ℝ) : WithTop ℝ) := by
  have hϖ0 : algebraMap O K ϖ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective O K)).mpr hϖ.ne_zero
  cases m with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, (realAddVal O K).map_pow,
      realAddVal_uniformizer hϖ, nsmul_one, Int.cast_natCast, WithTop.coe_natCast]
  | negSucc n =>
    have hval := congrArg (realAddVal O K) (show algebraMap O K ϖ ^ Int.negSucc n *
      algebraMap O K ϖ ^ (n + 1) = 1 by rw [← zpow_natCast, ← zpow_add₀ hϖ0]; simp [Int.negSucc_eq])
    rw [(realAddVal O K).map_mul, (realAddVal O K).map_pow, realAddVal_uniformizer hϖ,
      nsmul_one, (realAddVal O K).map_one] at hval
    cases hv : realAddVal O K (algebraMap O K ϖ ^ Int.negSucc n) with
    | top => rw [hv, top_add] at hval; exact absurd hval WithTop.top_ne_zero
    | coe r =>
      rw [hv, ← WithTop.coe_natCast, ← WithTop.coe_add, ← WithTop.coe_zero,
        WithTop.coe_eq_coe] at hval
      rw [WithTop.coe_eq_coe, Int.cast_negSucc]; push_cast at hval ⊢; linarith

/-- Every nonzero element of `K` has an integer value under `realAddVal O K`. -/
theorem exists_int_realAddVal (x : K) (hx : x ≠ 0) :
    ∃ n : ℤ, realAddVal O K x = ((n : ℝ) : WithTop ℝ) := by
  rw [realAddVal_apply, Valuation.addVal_apply]
  cases hv : (maximalIdeal O).valuation K x using WithZero.expRecOn with
  | zero => exact absurd (((maximalIdeal O).valuation K).zero_iff.mp hv) hx
  | exp m => exact ⟨-m, by rw [WithZero.negLog_exp, WithTop.map_coe, Int.cast_neg]⟩

/-- An element of `K` lies in the image of `O` iff its normalized real valuation is nonnegative. -/
theorem exists_algebraMap_eq_iff_nonneg_realAddVal {x : K} :
    (∃ a : O, algebraMap O K a = x) ↔ 0 ≤ realAddVal O K x := by
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun hx ↦ ?_⟩
  · subst ha; rw [realAddVal_algebraMap]; cases addVal O a <;> simp
  · rw [realAddVal_apply, Valuation.addVal_apply] at hx
    apply exists_lift_of_le_one
    cases hv : (maximalIdeal O).valuation K x using WithZero.expRecOn with
    | zero => simp
    | exp m =>
      rw [hv, WithZero.negLog_exp, WithTop.map_coe, ← WithTop.coe_zero, WithTop.coe_le_coe] at hx
      have hm : m ≤ 0 := by exact_mod_cast neg_nonneg.mp (by simpa using hx : (0 : ℝ) ≤ -(m : ℝ))
      rwa [← WithZero.exp_zero, WithZero.exp_le_exp]

/-- An element of `O` is a unit iff its image in `K` has normalized real valuation zero. -/
theorem isUnit_iff_realAddVal_algebraMap_eq_zero {a : O} :
    IsUnit a ↔ realAddVal O K (algebraMap O K a) = 0 := by
  rw [realAddVal_algebraMap, ← addVal_eq_zero_iff]; cases addVal O a <;> simp

end RealAddVal

/-! ### 2. Graded Uniformizer Residue Maps -/

section GradedResidueDef
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable (K : Type*) [Field K] [Algebra O K]

/-- For `ϖ : O` and integer grade `m : ℤ`, `gradedResidue K ϖ m x` sends `x : K` to the residue
class of `y : O` whenever `x * ϖ ^ (-m) = y` in `K`, and to `0` otherwise. -/
noncomputable def gradedResidue (ϖ : O) (m : ℤ) (x : K) : IsLocalRing.ResidueField O := by
  classical exact if h : ∃ y : O, x * (algebraMap O K ϖ) ^ (-m) = algebraMap O K y then
    IsLocalRing.residue O h.choose else 0

/-- Definitional unfolding equation for `gradedResidue`. -/
theorem gradedResidue_def (ϖ : O) (m : ℤ) (x : K) : gradedResidue K ϖ m x = by
    classical exact if h : ∃ y : O, x * (algebraMap O K ϖ) ^ (-m) = algebraMap O K y then
      IsLocalRing.residue O h.choose else 0 := by rfl

end GradedResidueDef

section GradedResidue
variable {O K : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field K] [Algebra O K] [IsFractionRing O K]

/-- If `x * ϖ ^ (-m) = y` in `K` for `y : O`, `gradedResidue K ϖ m x` equals `residue O y`. -/
theorem gradedResidue_eq_of_mul_zpow_eq {ϖ : O} (m : ℤ) {x : K} {y : O}
    (hy : x * (algebraMap O K ϖ) ^ (-m) = algebraMap O K y) :
    gradedResidue K ϖ m x = IsLocalRing.residue O y := by
  rw [gradedResidue_def]; split_ifs with h
  · exact congrArg _ (IsFractionRing.injective O K (h.choose_spec.symm.trans hy))
  · exact (h ⟨y, hy⟩).elim

/-- For a uniformizer `ϖ`, `x * ϖ ^ (-m)` lies in `O` iff `m ≤ realAddVal O K x`. -/
theorem exists_algebraMap_eq_mul_zpow_iff {ϖ : O} (hϖ : Irreducible ϖ) (m : ℤ) (x : K) :
    (∃ y : O, x * (algebraMap O K ϖ) ^ (-m) = algebraMap O K y) ↔
      ((m : ℝ) : WithTop ℝ) ≤ realAddVal O K x := by
  simp_rw [eq_comm (a := x * _)]
  rw [exists_algebraMap_eq_iff_nonneg_realAddVal, (realAddVal O K).map_mul,
    realAddVal_uniformizer_zpow hϖ, Int.cast_neg]
  cases realAddVal O K x with
  | top => simp
  | coe r =>
    rw [← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_le_coe, WithTop.coe_le_coe]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- The grade-`m` uniformizer residue of `0` is `0`. -/
@[simp, grind =] theorem gradedResidue_zero (ϖ : O) (m : ℤ) : gradedResidue K ϖ m 0 = 0 := by
  rw [gradedResidue_eq_of_mul_zpow_eq m (y := 0) (by simp), map_zero]

/-- On `y * ϖ ^ m` with `y : O` and uniformizer `ϖ`, `gradedResidue` recovers `residue O y`. -/
theorem gradedResidue_algebraMap_mul_zpow {ϖ : O} (hϖ : Irreducible ϖ) (m : ℤ) (y : O) :
    gradedResidue K ϖ m (algebraMap O K y * (algebraMap O K ϖ) ^ m) =
      IsLocalRing.residue O y := by
  have hϖ0 : algebraMap O K ϖ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective O K)).mpr hϖ.ne_zero
  exact gradedResidue_eq_of_mul_zpow_eq m
    (by rw [mul_assoc, ← zpow_add₀ hϖ0, add_neg_cancel, zpow_zero, mul_one])

/-- When `realAddVal O K x < m`, the grade-`m` uniformizer residue vanishes. -/
theorem gradedResidue_eq_zero_of_realAddVal_lt {ϖ : O} (hϖ : Irreducible ϖ) {m : ℤ} {x : K}
    (hx : realAddVal O K x < ((m : ℝ) : WithTop ℝ)) : gradedResidue K ϖ m x = 0 := by
  rw [gradedResidue_def]; split_ifs with h
  · exact absurd ((exists_algebraMap_eq_mul_zpow_iff hϖ m x).mp h) hx.not_ge
  · rfl

/-- When `m < realAddVal O K x`, the grade-`m` uniformizer residue vanishes. -/
theorem gradedResidue_eq_zero_of_lt {ϖ : O} (hϖ : Irreducible ϖ) {m : ℤ} {x : K}
    (hx : ((m : ℝ) : WithTop ℝ) < realAddVal O K x) : gradedResidue K ϖ m x = 0 := by
  obtain ⟨y, hy⟩ := (exists_algebraMap_eq_mul_zpow_iff hϖ m x).mpr hx.le
  rw [gradedResidue_eq_of_mul_zpow_eq m hy, IsLocalRing.residue_eq_zero_iff,
    IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    isUnit_iff_realAddVal_algebraMap_eq_zero (K := K), ← hy,
    (realAddVal O K).map_mul, realAddVal_uniformizer_zpow hϖ, Int.cast_neg]
  intro h0
  cases hv : realAddVal O K x with
  | top => rw [hv, top_add] at h0; exact WithTop.top_ne_zero h0
  | coe r =>
    rw [hv, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_eq_coe] at h0
    rw [hv, WithTop.coe_lt_coe] at hx; linarith

/-- The grade-`m` uniformizer residue of `x` is nonzero iff `x` has exact valuation `m`. -/
theorem gradedResidue_ne_zero_iff {ϖ : O} (hϖ : Irreducible ϖ) {m : ℤ} {x : K} :
    gradedResidue K ϖ m x ≠ 0 ↔ realAddVal O K x = ((m : ℝ) : WithTop ℝ) := by
  refine ⟨fun hne ↦ (lt_trichotomy (realAddVal O K x) ((m : ℝ) : WithTop ℝ)).elim
    (fun hlt ↦ absurd (gradedResidue_eq_zero_of_realAddVal_lt hϖ hlt) hne)
    (fun h ↦ h.elim id fun hgt ↦ absurd (gradedResidue_eq_zero_of_lt hϖ hgt) hne), fun heq ↦ ?_⟩
  · obtain ⟨y, hy⟩ := (exists_algebraMap_eq_mul_zpow_iff hϖ m x).mpr heq.ge
    rw [gradedResidue_eq_of_mul_zpow_eq m hy, IsLocalRing.residue_ne_zero_iff_isUnit,
      isUnit_iff_realAddVal_algebraMap_eq_zero (K := K), ← hy,
      (realAddVal O K).map_mul, heq, realAddVal_uniformizer_zpow hϖ, Int.cast_neg,
      ← WithTop.coe_add, add_neg_cancel, WithTop.coe_zero]

/-- On `{x : K | m ≤ realAddVal O K x}`, `gradedResidue K ϖ m` is additive. -/
theorem gradedResidue_add {ϖ : O} (hϖ : Irreducible ϖ) {m : ℤ} {x y : K}
    (hx : ((m : ℝ) : WithTop ℝ) ≤ realAddVal O K x)
    (hy : ((m : ℝ) : WithTop ℝ) ≤ realAddVal O K y) :
    gradedResidue K ϖ m (x + y) = gradedResidue K ϖ m x + gradedResidue K ϖ m y := by
  obtain ⟨a, ha⟩ := (exists_algebraMap_eq_mul_zpow_iff hϖ m x).mpr hx
  obtain ⟨b, hb⟩ := (exists_algebraMap_eq_mul_zpow_iff hϖ m y).mpr hy
  rw [gradedResidue_eq_of_mul_zpow_eq m (by rw [add_mul, ha, hb, map_add]),
    gradedResidue_eq_of_mul_zpow_eq m ha, gradedResidue_eq_of_mul_zpow_eq m hb, map_add]

/-- Finite sums in `{x : K | m ≤ realAddVal O K x}` commute with `gradedResidue K ϖ m`. -/
theorem gradedResidue_sum {ι : Type*} {ϖ : O} (hϖ : Irreducible ϖ) {m : ℤ}
    (s : Finset ι) (g : ι → K) (hg : ∀ i ∈ s, ((m : ℝ) : WithTop ℝ) ≤ realAddVal O K (g i)) :
    gradedResidue K ϖ m (∑ i ∈ s, g i) = ∑ i ∈ s, gradedResidue K ϖ m (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have has := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      gradedResidue_add hϖ (hg a (Finset.mem_insert_self a s)) ((realAddVal O K).map_le_sum has),
      ih has]

/-- Graded multiplicativity of `gradedResidue` across filtration steps `m₁` and `m₂`. -/
theorem gradedResidue_mul {ϖ : O} (hϖ : Irreducible ϖ) {m₁ m₂ : ℤ} {x y : K}
    (hx : ((m₁ : ℝ) : WithTop ℝ) ≤ realAddVal O K x)
    (hy : ((m₂ : ℝ) : WithTop ℝ) ≤ realAddVal O K y) :
    gradedResidue K ϖ (m₁ + m₂) (x * y) =
      gradedResidue K ϖ m₁ x * gradedResidue K ϖ m₂ y := by
  have hϖ0 : algebraMap O K ϖ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective O K)).mpr hϖ.ne_zero
  obtain ⟨a, ha⟩ := (exists_algebraMap_eq_mul_zpow_iff hϖ m₁ x).mpr hx
  obtain ⟨b, hb⟩ := (exists_algebraMap_eq_mul_zpow_iff hϖ m₂ y).mpr hy
  have hab : x * y * (algebraMap O K ϖ) ^ (-(m₁ + m₂)) = algebraMap O K (a * b) := by
    rw [neg_add, zpow_add₀ hϖ0,
      show x * y * (algebraMap O K ϖ ^ (-m₁) * algebraMap O K ϖ ^ (-m₂)) =
        (x * algebraMap O K ϖ ^ (-m₁)) * (y * algebraMap O K ϖ ^ (-m₂)) by ring, ha, hb, map_mul]
  rw [gradedResidue_eq_of_mul_zpow_eq _ hab, gradedResidue_eq_of_mul_zpow_eq _ ha,
    gradedResidue_eq_of_mul_zpow_eq _ hb, map_mul]

/-- Scaling `ϖ` by a unit `u : Oˣ` scales `gradedResidue` in grade `m` by `(residue O u) ^ (-m)`. -/
theorem gradedResidue_mul_unit {ϖ : O} (hϖ : Irreducible ϖ) (u : Oˣ) (m : ℤ) (x : K) :
    gradedResidue K (ϖ * u) m x =
      ↑((Units.map (IsLocalRing.residue O).toMonoidHom u) ^ (-m)) * gradedResidue K ϖ m x := by
  have hϖu : Irreducible (ϖ * (u : O)) := (irreducible_mul_isUnit u.isUnit).mpr hϖ
  by_cases hx : ((m : ℝ) : WithTop ℝ) ≤ realAddVal O K x
  · obtain ⟨y, hy⟩ := (exists_algebraMap_eq_mul_zpow_iff hϖ m x).mpr hx
    have hu_zpow : (algebraMap O K (u : O)) ^ (-m) = algebraMap O K ↑(u ^ (-m)) := by
      change ((Units.map (algebraMap O K).toMonoidHom u : Kˣ) : K) ^ (-m) = _
      rw [← Units.val_zpow_eq_zpow_val, ← map_zpow]; rfl
    have hyu : x * (algebraMap O K (ϖ * u)) ^ (-m) = algebraMap O K (↑(u ^ (-m)) * y) := by
      rw [map_mul, mul_zpow,
        show x * (algebraMap O K ϖ ^ (-m) * algebraMap O K ↑u ^ (-m)) =
          algebraMap O K ↑u ^ (-m) * (x * algebraMap O K ϖ ^ (-m)) by ring, hy, hu_zpow, ← map_mul]
    rw [gradedResidue_eq_of_mul_zpow_eq m hyu, gradedResidue_eq_of_mul_zpow_eq m hy, map_mul]
    congr 1; rw [← map_zpow]; rfl
  · rw [gradedResidue_eq_zero_of_realAddVal_lt hϖu (lt_of_not_ge hx),
      gradedResidue_eq_zero_of_realAddVal_lt hϖ (lt_of_not_ge hx), mul_zero]

end GradedResidue

end IsDiscreteValuationRing

namespace PadicInt

/-- Over `ℚ_[p]`, `IsDiscreteValuationRing.realAddVal ℤ_[p] ℚ_[p]` equals
`TauCeti.padicRealValuation p`. -/
theorem realAddVal_eq_padicRealValuation {p : ℕ} [Fact p.Prime] :
    IsDiscreteValuationRing.realAddVal ℤ_[p] ℚ_[p] = TauCeti.padicRealValuation p := by
  ext x
  rcases eq_or_ne x 0 with rfl | hx; · simp
  obtain ⟨u, hxu⟩ := Padic.exists_eq_zpow_valuation_mul hx
  have hpu : x = algebraMap ℤ_[p] ℚ_[p] (p : ℤ_[p]) ^ x.valuation *
      algebraMap ℤ_[p] ℚ_[p] (u : ℤ_[p]) := by simpa using hxu
  rw [TauCeti.padicRealValuation_eq_map, Padic.addValuation.apply hx, WithTop.map_coe]
  conv_lhs => rw [hpu]
  rw [(IsDiscreteValuationRing.realAddVal ℤ_[p] ℚ_[p]).map_mul,
    IsDiscreteValuationRing.realAddVal_uniformizer_zpow PadicInt.irreducible_p,
    (IsDiscreteValuationRing.isUnit_iff_realAddVal_algebraMap_eq_zero (K := ℚ_[p])).mp u.isUnit,
    add_zero]

end PadicInt

/-! ### 3. DVR Residual Polynomials and Exact Multiplicativity -/

namespace Polynomial

section ResidualPolynomial
variable {O K : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field K] [Algebra O K] [IsFractionRing O K]

/-- The residual polynomial `ℛ_{ϖ, q}(f) ∈ (ResidueField O)[X]` of `f : K[X]` at slope `q : ℚ`. -/
noncomputable def residualPolynomial (f : K[X]) (ϖ : O) (q : ℚ) :
    (IsLocalRing.ResidueField O)[X] := by
  classical exact if f = 0 then 0 else
    let l := f.natTrailingDegree + ((f.newtonSlopes (realAddVal O K)).filter (· < (q : ℝ))).card
    let M := (f.newtonSlopes (realAddVal O K)).count (q : ℝ) / q.den
    let c₀ := ⌊(f.newtonPolygon (realAddVal O K) l).untop₀⌋
    ∑ j ∈ Finset.range (M + 1),
      monomial j (gradedResidue K ϖ (c₀ + j * q.num) (f.coeff (l + j * q.den)))

/-- Definitional unfolding equation for `Polynomial.residualPolynomial`. -/
theorem residualPolynomial_def (f : K[X]) (ϖ : O) (q : ℚ) : f.residualPolynomial ϖ q = by
    classical exact if f = 0 then 0 else
      let l := f.natTrailingDegree + ((f.newtonSlopes (realAddVal O K)).filter (· < (q : ℝ))).card
      let M := (f.newtonSlopes (realAddVal O K)).count (q : ℝ) / q.den
      let c₀ := ⌊(f.newtonPolygon (realAddVal O K) l).untop₀⌋
      ∑ j ∈ Finset.range (M + 1),
        monomial j (gradedResidue K ϖ (c₀ + j * q.num) (f.coeff (l + j * q.den))) := by rfl

/-- The residual polynomial of `0` at any slope `q` is `0`. -/
@[simp, grind =] theorem residualPolynomial_zero (ϖ : O) (q : ℚ) :
    (0 : K[X]).residualPolynomial ϖ q = 0 := by simp [residualPolynomial_def]

private theorem exists_isFiniteFace_realAddVal {f : K[X]} (hf : f ≠ 0) (σ : ℝ) :
    ∃ l u : ℕ, IsFiniteFace (f.newtonPolygon (realAddVal O K)) σ l u :=
  exists_isFiniteFace_newtonPolygon
    (newtonPolygon_ne_top_of_ne_zero (fun _ ↦ realAddVal_eq_top_iff.mp) hf) σ

private theorem isFiniteFace_realAddVal_mul {f g : K[X]} {σ : ℝ} {l₁ u₁ l₂ u₂ : ℕ}
    (hf : IsFiniteFace (f.newtonPolygon (realAddVal O K)) σ l₁ u₁)
    (hg : IsFiniteFace (g.newtonPolygon (realAddVal O K)) σ l₂ u₂) :
    IsFiniteFace ((f * g).newtonPolygon (realAddVal O K)) σ (l₁ + l₂) (u₁ + u₂) := by
  rw [← newtonPolygon_coe, coe_mul]; exact PowerSeries.isFiniteFace_newtonPolygon_mul
    (realAddVal O K) (by rwa [newtonPolygon_coe]) (by rwa [newtonPolygon_coe])

private theorem den_dvd_width_of_isFiniteFace {f : K[X]} {q : ℚ} {l u : ℕ}
    (hface : IsFiniteFace (f.newtonPolygon (realAddVal O K)) (q : ℝ) l u) :
    q.den ∣ u - l := by
  rcases eq_or_lt_of_le hface.left_le_right with rfl | hlu; · simp
  have hint : ∀ n, realAddVal O K (f.coeff n) ≠ ⊤ →
      ∃ z : ℤ, realAddVal O K (f.coeff n) = ((z : ℝ) : WithTop ℝ) :=
    fun n hn ↦ exists_int_realAddVal _ (mt (fun h0 ↦ by simp [h0]) hn)
  obtain ⟨q', hq', hdvd⟩ := (f.isLowerConvexEnvelope_newtonPolygon (realAddVal O K))
    |>.exists_rat_eq_and_den_dvd_of_isFiniteFace hint hface hlu
  exact Rat.cast_injective hq' ▸ hdvd

private theorem exists_int_newtonPolygon_left_of_isFiniteFace {f : K[X]} {σ : ℝ} {l u : ℕ}
    (hface : IsFiniteFace (f.newtonPolygon (realAddVal O K)) σ l u) :
    ∃ c₀ : ℤ, f.newtonPolygon (realAddVal O K) l = ((c₀ : ℝ) : WithTop ℝ) ∧
      realAddVal O K (f.coeff l) = ((c₀ : ℝ) : WithTop ℝ) := by
  have heq := (f.isLowerConvexEnvelope_newtonPolygon (realAddVal O K)).eq_left_of_isFiniteFace hface
  have hne : f.coeff l ≠ 0 := fun h0 ↦ hface.left_ne_top (by rw [heq, h0, realAddVal_zero])
  obtain ⟨c₀, hc₀⟩ := exists_int_realAddVal (O := O) (f.coeff l) hne
  exact ⟨c₀, heq.trans hc₀, hc₀⟩

private theorem face_line_properties {f : K[X]} {q : ℚ} {l u : ℕ}
    (hface : IsFiniteFace (f.newtonPolygon (realAddVal O K)) (q : ℝ) l u)
    {c₀ : ℤ} (hc₀ : f.newtonPolygon (realAddVal O K) l = ((c₀ : ℝ) : WithTop ℝ)) :
    u = l + ((u - l) / q.den) * q.den ∧ realAddVal O K (f.coeff l) = ((c₀ : ℝ) : WithTop ℝ) ∧
      realAddVal O K (f.coeff u) = (((c₀ + ((u - l) / q.den : ℕ) * q.num : ℤ) : ℝ) : WithTop ℝ) ∧
      (∀ i : ℕ, (((c₀ : ℝ) + (q : ℝ) * ((i : ℝ) - l) : ℝ) : WithTop ℝ) ≤
        realAddVal O K (f.coeff i)) ∧
      (∀ i : ℕ, (i < l ∨ u < i) → (((c₀ : ℝ) + (q : ℝ) * ((i : ℝ) - l) : ℝ) : WithTop ℝ) <
        realAddVal O K (f.coeff i)) ∧
      (∀ i : ℕ, l ≤ i → i ≤ u → ¬ q.den ∣ (i - l) →
        (((c₀ : ℝ) + (q : ℝ) * ((i : ℝ) - l) : ℝ) : WithTop ℝ) < realAddVal O K (f.coeff i)) := by
  have hlu := hface.left_le_right
  have hmul : ((u - l) / q.den) * q.den = u - l :=
    Nat.div_mul_cancel (den_dvd_width_of_isFiniteFace hface)
  have hu_eq : u = l + ((u - l) / q.den) * q.den := by omega
  have hh := f.isLowerConvexEnvelope_newtonPolygon (realAddVal O K)
  obtain ⟨c, hc, hleast, hgreat⟩ :=
    hh.exists_isSupportingLine_isLeast_isGreatest_of_isFiniteFace hface
  have hfl : realAddVal O K (f.coeff l) = ((c₀ : ℝ) : WithTop ℝ) :=
    (hh.eq_left_of_isFiniteFace hface).symm.trans hc₀
  have hc_eq : c = (c₀ : ℝ) - (q : ℝ) * l := by
    linarith [WithTop.coe_injective ((mem_supportingFace.mp hleast.1).symm.trans hfl)]
  have hfu : realAddVal O K (f.coeff u) =
      (((c₀ + ((u - l) / q.den : ℕ) * q.num : ℤ) : ℝ) : WithTop ℝ) := by
    have hq : (q : ℝ) * q.den = q.num := by exact_mod_cast q.mul_den_eq_num
    have hu_cast : (u : ℝ) = (l : ℝ) + (((u - l) / q.den : ℕ) : ℝ) * q.den := by
      exact_mod_cast hu_eq
    rw [mem_supportingFace.mp hgreat.1, hc_eq, WithTop.coe_eq_coe, hu_cast,
      Int.cast_add, Int.cast_mul, Int.cast_natCast]
    linear_combination (((u - l) / q.den : ℕ) : ℝ) * hq
  have hline (i : ℕ) :
      (((c₀ : ℝ) + (q : ℝ) * ((i : ℝ) - l) : ℝ) : WithTop ℝ) ≤ realAddVal O K (f.coeff i) := by
    convert isSupportingLine_iff_forall.mp hc i using 2; rw [hc_eq]; ring
  have hout (i : ℕ) (hi : i < l ∨ u < i) :
      (((c₀ : ℝ) + (q : ℝ) * ((i : ℝ) - l) : ℝ) : WithTop ℝ) < realAddVal O K (f.coeff i) := by
    refine (hline i).lt_of_ne fun heq ↦ ?_
    have hmem : i ∈ supportingFace (fun n ↦ realAddVal O K (f.coeff n)) (q : ℝ) c :=
      mem_supportingFace.mpr (heq.symm.trans (by rw [hc_eq, WithTop.coe_eq_coe]; ring))
    exact hi.elim (fun hil ↦ hil.not_ge (hleast.2 hmem)) (fun hui ↦ hui.not_ge (hgreat.2 hmem))
  have hnondiv (i : ℕ) (hli : l ≤ i) (_hiu : i ≤ u) (hndvd : ¬ q.den ∣ (i - l)) :
      (((c₀ : ℝ) + (q : ℝ) * ((i : ℝ) - l) : ℝ) : WithTop ℝ) < realAddVal O K (f.coeff i) := by
    refine (hline i).lt_of_ne fun heq ↦ hndvd ?_
    have hci0 : f.coeff i ≠ 0 := fun h0 ↦ WithTop.coe_ne_top (by rwa [h0, realAddVal_zero] at heq)
    obtain ⟨z, hz⟩ := exists_int_realAddVal (O := O) (f.coeff i) hci0
    have hreal : (c₀ : ℝ) + (q : ℝ) * ((i : ℝ) - l) = z := WithTop.coe_injective (heq.trans hz)
    have hrat : ((z - c₀ : ℤ) : ℚ) = q * ((i - l : ℕ) : ℤ) := by
      exact_mod_cast (by rw [Nat.cast_sub hli]; push_cast; linarith :
        ((z - c₀ : ℤ) : ℝ) = (q : ℝ) * ((i - l : ℕ) : ℝ))
    exact Int.natCast_dvd_natCast.mp (Rat.den_dvd_of_intCast_eq_mul_intCast q hrat)
  exact ⟨hu_eq, hfl, hfu, hline, hout, hnondiv⟩

/-- Coefficients of `f.residualPolynomial ϖ q` read directly from the finite face `[l, u]` of
slope `q` and its initial integer height `c₀`. -/
theorem coeff_residualPolynomial_of_isFiniteFace {f : K[X]} {ϖ : O} {q : ℚ} {l u : ℕ}
    (hface : IsFiniteFace (f.newtonPolygon (realAddVal O K)) (q : ℝ) l u)
    {c₀ : ℤ} (hc₀ : f.newtonPolygon (realAddVal O K) l = ((c₀ : ℝ) : WithTop ℝ)) (j : ℕ) :
    (f.residualPolynomial ϖ q).coeff j =
      if j ≤ (u - l) / q.den then
        gradedResidue K ϖ (c₀ + j * q.num) (f.coeff (l + j * q.den))
      else 0 := by
  classical
  have hf : f ≠ 0 := by rintro rfl; exact hface.left_ne_top (by simp)
  have hl := left_eq_natTrailingDegree_add_card_filter_newtonSlopes_lt
    (fun _ ↦ realAddVal_eq_top_iff.mp) hface
  have hfloor : ⌊(f.newtonPolygon (realAddVal O K) l).untop₀⌋ = c₀ := by
    rw [hc₀, WithTop.untop₀_coe, Int.floor_intCast]
  rw [residualPolynomial_def, ite_eq_right_iff.mpr fun hf0 ↦ (hf hf0).elim]
  dsimp only
  rw [← hl, count_newtonSlopes_of_isFiniteFace hface, hfloor, finsetSum_coeff]
  split_ifs with hj
  · rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [coeff_monomial, hkj])
      fun h ↦ (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).elim, coeff_monomial_same]
  · exact Finset.sum_eq_zero fun k hk ↦ by
      have := Finset.mem_range.mp hk; simp [coeff_monomial, show k ≠ j by omega]

/-- For `f ≠ 0`, the constant coefficient of `f.residualPolynomial ϖ q` is nonzero. -/
theorem coeff_zero_residualPolynomial_ne_zero {f : K[X]} (hf : f ≠ 0) {ϖ : O}
    (hϖ : Irreducible ϖ) (q : ℚ) : (f.residualPolynomial ϖ q).coeff 0 ≠ 0 := by
  obtain ⟨l, u, hface⟩ := exists_isFiniteFace_realAddVal (O := O) hf q
  obtain ⟨c₀, hc₀, hfl⟩ := exists_int_newtonPolygon_left_of_isFiniteFace hface
  rw [coeff_residualPolynomial_of_isFiniteFace hface hc₀ 0,
    ite_eq_left_iff.mpr fun h ↦ (h (Nat.zero_le _)).elim]
  simpa using (gradedResidue_ne_zero_iff hϖ).mpr hfl

/-- A residual polynomial vanishes if and only if the original polynomial vanishes. -/
@[simp, grind =]
theorem residualPolynomial_eq_zero_iff {f : K[X]} {ϖ : O} (hϖ : Irreducible ϖ) {q : ℚ} :
    f.residualPolynomial ϖ q = 0 ↔ f = 0 :=
  ⟨fun h ↦ by_contra fun hf ↦ coeff_zero_residualPolynomial_ne_zero hf hϖ q (by simp [h]),
    fun hf ↦ hf ▸ residualPolynomial_zero ϖ q⟩

/-- For a nonzero polynomial `f`, `f.residualPolynomial ϖ q` is nonzero. -/
theorem residualPolynomial_ne_zero {f : K[X]} (hf : f ≠ 0) {ϖ : O} (hϖ : Irreducible ϖ) (q : ℚ) :
    f.residualPolynomial ϖ q ≠ 0 := mt (residualPolynomial_eq_zero_iff hϖ).mp hf

/-- For `f ≠ 0`, `(f.residualPolynomial ϖ q).natDegree` equals the primitive lattice multiplicity
`(f.newtonSlopes (realAddVal O K)).count q / q.den`. -/
theorem natDegree_residualPolynomial {f : K[X]} (hf : f ≠ 0) {ϖ : O} (hϖ : Irreducible ϖ)
    (q : ℚ) : (f.residualPolynomial ϖ q).natDegree =
      (f.newtonSlopes (realAddVal O K)).count (q : ℝ) / q.den := by
  obtain ⟨l, u, hface⟩ := exists_isFiniteFace_realAddVal (O := O) hf q
  obtain ⟨c₀, hc₀, _⟩ := exists_int_newtonPolygon_left_of_isFiniteFace hface
  obtain ⟨hu_eq, _, hfu, _, _, _⟩ := face_line_properties hface hc₀
  rw [count_newtonSlopes_of_isFiniteFace hface]
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_) ?_
  · rw [coeff_residualPolynomial_of_isFiniteFace hface hc₀ j,
      ite_eq_right_iff.mpr fun hle ↦ (hj.not_ge hle).elim]
  · rw [coeff_residualPolynomial_of_isFiniteFace hface hc₀ _,
      ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim, ← hu_eq]
    exact (gradedResidue_ne_zero_iff hϖ).mpr hfu

/-- For `f ≠ 0`, the leading coefficient of `f.residualPolynomial ϖ q` is nonzero. -/
theorem leadingCoeff_residualPolynomial_ne_zero {f : K[X]} (hf : f ≠ 0) {ϖ : O}
    (hϖ : Irreducible ϖ) (q : ℚ) : (f.residualPolynomial ϖ q).leadingCoeff ≠ 0 :=
  leadingCoeff_ne_zero.mpr (residualPolynomial_ne_zero hf hϖ q)

/-- Residual polynomial of a nonzero constant `C a`. -/
theorem residualPolynomial_C {a : K} (ha : a ≠ 0) {ϖ : O} (q : ℚ) :
    (C a).residualPolynomial ϖ q = C (gradedResidue K ϖ ⌊(realAddVal O K a).untop₀⌋ a) := by
  classical
  rw [residualPolynomial_def, ite_eq_right_iff.mpr fun h0 ↦ (C_ne_zero.mpr ha h0).elim]
  simp [natTrailingDegree_C, newtonSlopes_C]

/-- For any uniformizer `ϖ`, the residual polynomial of `1` at any slope `q` is `1`. -/
@[simp, grind =] theorem residualPolynomial_one {ϖ : O} (hϖ : Irreducible ϖ) (q : ℚ) :
    (1 : K[X]).residualPolynomial ϖ q = 1 := by
  rw [← C_1, residualPolynomial_C one_ne_zero q]
  have h1 := gradedResidue_algebraMap_mul_zpow (K := K) hϖ 0 (1 : O); simp at h1; simp [h1]

/-- **Exact multiplicativity of DVR residual polynomials.** -/
theorem residualPolynomial_mul (f g : K[X]) {ϖ : O} (hϖ : Irreducible ϖ) (q : ℚ) :
    (f * g).residualPolynomial ϖ q =
      f.residualPolynomial ϖ q * g.residualPolynomial ϖ q := by
  rcases eq_or_ne f 0 with rfl | hf; · simp
  rcases eq_or_ne g 0 with rfl | hg; · simp
  obtain ⟨l₁, u₁, hf_face⟩ := exists_isFiniteFace_realAddVal (O := O) hf q
  obtain ⟨l₂, u₂, hg_face⟩ := exists_isFiniteFace_realAddVal (O := O) hg q
  obtain ⟨c₁, hc₁, _⟩ := exists_int_newtonPolygon_left_of_isFiniteFace hf_face
  obtain ⟨c₂, hc₂, _⟩ := exists_int_newtonPolygon_left_of_isFiniteFace hg_face
  obtain ⟨hu₁, hfl₁, _, hf_line, hf_out, hf_ndvd⟩ := face_line_properties hf_face hc₁
  obtain ⟨hu₂, hfl₂, _, hg_line, hg_out, _⟩ := face_line_properties hg_face hc₂
  have hfg_face := isFiniteFace_realAddVal_mul hf_face hg_face
  obtain ⟨c₁₂, hc₁₂, hfg_l⟩ := exists_int_newtonPolygon_left_of_isFiniteFace hfg_face
  obtain rfl : c₁₂ = c₁ + c₂ := by
    obtain ⟨d₁, hd₁, hl₁, _⟩ := (f.isLowerConvexEnvelope_newtonPolygon (realAddVal O K))
      |>.exists_isSupportingLine_isLeast_isGreatest_of_isFiniteFace hf_face
    obtain ⟨d₂, hd₂, hl₂, _⟩ := (g.isLowerConvexEnvelope_newtonPolygon (realAddVal O K))
      |>.exists_isSupportingLine_isLeast_isGreatest_of_isFiniteFace hg_face
    have hmul_val := PowerSeries.addValuation_coeff_mul_eq_add_of_isLeast (realAddVal O K)
      (f := (f : PowerSeries K)) (g := (g : PowerSeries K))
      (by simpa only [coeff_coe] using hd₁) (by simpa only [coeff_coe] using hl₁)
      (by simpa only [coeff_coe] using hd₂) (by simpa only [coeff_coe] using hl₂)
    rw [← coe_mul, coeff_coe, coeff_coe, coeff_coe, hfg_l, hfl₁, hfl₂,
      ← WithTop.coe_add, WithTop.coe_eq_coe] at hmul_val
    exact_mod_cast hmul_val
  set m₁ := (u₁ - l₁) / q.den
  set m₂ := (u₂ - l₂) / q.den
  have hm₁₂ : (u₁ + u₂ - (l₁ + l₂)) / q.den = m₁ + m₂ := by
    have hsub : u₁ + u₂ - (l₁ + l₂) = (m₁ + m₂) * q.den := by
      have := hf_face.left_le_right; have := hg_face.left_le_right; rw [add_mul]; omega
    rw [hsub, Nat.mul_div_cancel _ q.den_pos]
  have hdeg_mul : (f.residualPolynomial ϖ q * g.residualPolynomial ϖ q).natDegree = m₁ + m₂ := by
    rw [natDegree_mul (residualPolynomial_ne_zero hf hϖ q) (residualPolynomial_ne_zero hg hϖ q),
      natDegree_residualPolynomial hf hϖ q, natDegree_residualPolynomial hg hϖ q,
      count_newtonSlopes_of_isFiniteFace hf_face, count_newtonSlopes_of_isFiniteFace hg_face]
  refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
  by_cases hk : k ≤ m₁ + m₂
  · rw [coeff_residualPolynomial_of_isFiniteFace hfg_face hc₁₂ k, hm₁₂,
      ite_eq_left_iff.mpr fun h ↦ (h hk).elim]
    set N := l₁ + l₂ + k * q.den
    set C_k : ℤ := c₁ + c₂ + k * q.num
    have hq_eq : (q : ℝ) * q.den = q.num := by exact_mod_cast q.mul_den_eq_num
    have hC_real (i n : ℕ) (hin : i + n = N) :
        ((c₁ : ℝ) + (q : ℝ) * ((i : ℝ) - l₁)) + ((c₂ : ℝ) + (q : ℝ) * ((n : ℝ) - l₂)) =
          (C_k : ℝ) := by
      have hcast : (i : ℝ) + n = l₁ + l₂ + k * q.den := by exact_mod_cast hin
      dsimp only [C_k]; push_cast; linear_combination (q : ℝ) * hcast + (k : ℝ) * hq_eq
    have hterm_le (x : ℕ × ℕ) (hx : x ∈ Finset.antidiagonal N) :
        ((C_k : ℝ) : WithTop ℝ) ≤ realAddVal O K (f.coeff x.1 * g.coeff x.2) := by
      rw [← hC_real x.1 x.2 (Finset.mem_antidiagonal.mp hx), WithTop.coe_add,
        (realAddVal O K).map_mul]
      exact add_le_add (hf_line x.1) (hg_line x.2)
    change gradedResidue K ϖ C_k ((f * g).coeff N) = _
    rw [coeff_mul, gradedResidue_sum hϖ _ _ hterm_le, coeff_mul]
    let S : Finset (ℕ × ℕ) := (Finset.antidiagonal k).filter fun p ↦ p.1 ≤ m₁ ∧ p.2 ≤ m₂
    let emb : ℕ × ℕ ↪ ℕ × ℕ := ⟨fun p ↦ (l₁ + p.1 * q.den, l₂ + p.2 * q.den), fun p₁ p₂ hp ↦ by
      dsimp only at hp; injection hp with hp1 hp2
      exact Prod.ext (Nat.eq_of_mul_eq_mul_right q.den_pos (Nat.add_left_cancel hp1))
        (Nat.eq_of_mul_eq_mul_right q.den_pos (Nat.add_left_cancel hp2))⟩
    have hsub_anti : S.map emb ⊆ Finset.antidiagonal N := fun x hx ↦ by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hx; rw [Finset.mem_antidiagonal]
      change (l₁ + p.1 * q.den) + (l₂ + p.2 * q.den) = l₁ + l₂ + k * q.den
      rw [← Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hp).1]; ring
    have hvanish_lhs : ∀ x ∈ Finset.antidiagonal N, x ∉ S.map emb →
        gradedResidue K ϖ C_k (f.coeff x.1 * g.coeff x.2) = 0 := fun x hx hnot ↦ by
      apply gradedResidue_eq_zero_of_lt hϖ
      rw [← hC_real x.1 x.2 (Finset.mem_antidiagonal.mp hx), WithTop.coe_add,
        (realAddVal O K).map_mul]
      by_cases hx1 : x.1 < l₁ ∨ u₁ < x.1
      · exact WithTop.add_lt_add_of_lt_of_le WithTop.coe_ne_top (hf_out x.1 hx1) (hg_line x.2)
      by_cases hx2 : x.2 < l₂ ∨ u₂ < x.2
      · exact WithTop.add_lt_add_of_le_of_lt WithTop.coe_ne_top (hf_line x.1) (hg_out x.2 hx2)
      push Not at hx1 hx2
      by_cases hdvd1 : q.den ∣ (x.1 - l₁)
      · obtain ⟨j₁, hj₁⟩ := hdvd1
        have hx1_eq : x.1 = l₁ + j₁ * q.den := by have := hx1.1; rw [mul_comm]; omega
        have hin : x.1 + x.2 = l₁ + l₂ + k * q.den := Finset.mem_antidiagonal.mp hx
        have hjk_le : j₁ ≤ k :=
          Nat.le_of_mul_le_mul_right (by have := hx2.1; omega : j₁ * q.den ≤ k * q.den) q.den_pos
        have hx2_eq : x.2 = l₂ + (k - j₁) * q.den := by rw [Nat.sub_mul]; have := hx2.1; omega
        exact (hnot (Finset.mem_map.mpr ⟨(j₁, k - j₁), Finset.mem_filter.mpr
          ⟨Finset.mem_antidiagonal.mpr (by omega),
            Nat.le_of_mul_le_mul_right (by omega : j₁ * q.den ≤ m₁ * q.den) q.den_pos,
            Nat.le_of_mul_le_mul_right (by omega : (k - j₁) * q.den ≤ m₂ * q.den) q.den_pos⟩,
          Prod.ext hx1_eq.symm hx2_eq.symm⟩)).elim
      · exact WithTop.add_lt_add_of_lt_of_le WithTop.coe_ne_top
          (hf_ndvd x.1 hx1.1 hx1.2 hdvd1) (hg_line x.2)
    rw [← Finset.sum_subset hsub_anti hvanish_lhs, Finset.sum_map]
    rw [← Finset.sum_subset (s₁ := S) (Finset.filter_subset _ _) fun p hp hnot ↦ by
      rcases not_and_or.mp ((mt (And.intro hp)) (Finset.mem_filter.not.mp hnot)) with hp1 | hp2
      · rw [coeff_residualPolynomial_of_isFiniteFace hf_face hc₁ p.1,
          ite_eq_right_iff.mpr fun h ↦ (hp1 h).elim, zero_mul]
      · rw [coeff_residualPolynomial_of_isFiniteFace hg_face hc₂ p.2,
          ite_eq_right_iff.mpr fun h ↦ (hp2 h).elim, mul_zero]]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    obtain ⟨hpk, hp1, hp2⟩ := Finset.mem_filter.mp hp
    rw [Finset.mem_antidiagonal] at hpk
    rw [coeff_residualPolynomial_of_isFiniteFace hf_face hc₁ p.1,
      ite_eq_left_iff.mpr fun h ↦ (h hp1).elim,
      coeff_residualPolynomial_of_isFiniteFace hg_face hc₂ p.2,
      ite_eq_left_iff.mpr fun h ↦ (h hp2).elim]
    change gradedResidue K ϖ C_k (f.coeff (l₁ + p.1 * q.den) * g.coeff (l₂ + p.2 * q.den)) = _
    rw [show C_k = (c₁ + p.1 * q.num) + (c₂ + p.2 * q.num) by
      dsimp [C_k]; rw [← hpk]; push_cast; ring]
    exact gradedResidue_mul hϖ
      (by convert hf_line (l₁ + p.1 * q.den) using 2; push_cast; rw [← hq_eq]; ring)
      (by convert hg_line (l₂ + p.2 * q.den) using 2; push_cast; rw [← hq_eq]; ring)
  · rw [coeff_residualPolynomial_of_isFiniteFace hfg_face hc₁₂ k, hm₁₂,
      ite_eq_right_iff.mpr fun h ↦ (hk h).elim,
      coeff_eq_zero_of_natDegree_lt (hdeg_mul.trans_lt (lt_of_not_ge hk))]

/-- Bundled `MonoidWithZeroHom` taking `f` to `f.residualPolynomial ϖ q`. -/
noncomputable def residualPolynomialHom (ϖ : O) (hϖ : Irreducible ϖ) (q : ℚ) :
    K[X] →*₀ (IsLocalRing.ResidueField O)[X] where
  toFun f := f.residualPolynomial ϖ q
  map_zero' := residualPolynomial_zero ϖ q
  map_one' := residualPolynomial_one hϖ q
  map_mul' f g := residualPolynomial_mul f g hϖ q

/-- Applying `residualPolynomialHom` evaluates `Polynomial.residualPolynomial`. -/
@[simp, grind =] theorem residualPolynomialHom_apply (ϖ : O) (hϖ : Irreducible ϖ) (q : ℚ)
    (f : K[X]) :
    residualPolynomialHom (K := K) ϖ hϖ q f = f.residualPolynomial ϖ q := by rfl

/-- **Uniformizer covariance of residual polynomials.** -/
theorem residualPolynomial_mul_unit {f : K[X]} {ϖ : O} (hϖ : Irreducible ϖ) (u : Oˣ) {q : ℚ}
    {l u_f : ℕ} (hface : IsFiniteFace (f.newtonPolygon (realAddVal O K)) (q : ℝ) l u_f)
    {c₀ : ℤ} (hc₀ : f.newtonPolygon (realAddVal O K) l = ((c₀ : ℝ) : WithTop ℝ)) :
    f.residualPolynomial (ϖ * u) q =
      C (((Units.map (IsLocalRing.residue O).toMonoidHom u) ^ (-c₀) :
          (IsLocalRing.ResidueField O)ˣ) : IsLocalRing.ResidueField O) *
        (f.residualPolynomial ϖ q).comp
          (C (((Units.map (IsLocalRing.residue O).toMonoidHom u) ^ (-q.num) :
              (IsLocalRing.ResidueField O)ˣ) : IsLocalRing.ResidueField O) * X) := by
  set ū : (IsLocalRing.ResidueField O)ˣ := Units.map (IsLocalRing.residue O).toMonoidHom u
  ext j
  rw [coeff_C_mul, comp_C_mul_X_coeff, coeff_residualPolynomial_of_isFiniteFace hface hc₀ j,
    coeff_residualPolynomial_of_isFiniteFace hface hc₀ j]
  split_ifs with hj
  · rw [gradedResidue_mul_unit hϖ u, show -(c₀ + (j : ℤ) * q.num) = -c₀ + (j : ℤ) * (-q.num)
      by ring, zpow_add, Units.val_mul, mul_comm (j : ℤ) (-q.num), zpow_mul, zpow_natCast,
      Units.val_pow_eq_pow_val]
    ring
  · ring

end ResidualPolynomial

/-! ### 4. Ore's Residual Irreducibility Criterion and Henselian Root Lifting -/

section OreAndHensel
variable {O K : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field K] [Algebra O K] [IsFractionRing O K]

private theorem natDegree_eq_natDegree_residualPolynomial_mul_den_of_pure {f : K[X]}
    (hf0 : f.coeff 0 ≠ 0) {ϖ : O} (hϖ : Irreducible ϖ) {q : ℚ}
    (hpure : ∀ s ∈ f.newtonSlopes (realAddVal O K), s = (q : ℝ)) :
    f.natDegree = (f.residualPolynomial ϖ q).natDegree * q.den := by
  have hv : ∀ x : K, realAddVal O K x = ⊤ → x = 0 := fun _ ↦ realAddVal_eq_top_iff.mp
  have hcard : (f.newtonSlopes (realAddVal O K)).card = f.natDegree := by
    rw [card_newtonSlopes _ _ hv, natTrailingDegree_eq_zero_of_constantCoeff_ne_zero hf0,
      Nat.sub_zero]
  rw [natDegree_residualPolynomial (fun h ↦ hf0 (by simp [h])) hϖ q,
    Multiset.eq_replicate_card.mpr hpure, Multiset.count_replicate_self, hcard,
    Nat.div_mul_cancel (hcard ▸ den_dvd_card_newtonSlopes (exists_int_realAddVal (O := O)) hpure)]

/-- **Ore's residual irreducibility theorem.** If `f ∈ K[X]` has `f.coeff 0 ≠ 0`, `0 < f.natDegree`,
all finite Newton slopes equal to `q : ℚ`, and `Irreducible (f.residualPolynomial ϖ q)` over the
residue field of `O`, then `Irreducible f`. -/
theorem irreducible_of_irreducible_residualPolynomial {f : K[X]} (hf0 : f.coeff 0 ≠ 0)
    (hdeg : 0 < f.natDegree) {ϖ : O} (hϖ : Irreducible ϖ) {q : ℚ}
    (hpure : ∀ s ∈ f.newtonSlopes (realAddVal O K), s = (q : ℝ))
    (hirr : Irreducible (f.residualPolynomial ϖ q)) : Irreducible f := by
  have hf_ne : f ≠ 0 := ne_zero_of_natDegree_gt hdeg
  have hv : ∀ x : K, realAddVal O K x = ⊤ → x = 0 := fun _ ↦ realAddVal_eq_top_iff.mp
  refine ⟨fun hu ↦ hdeg.ne' (natDegree_eq_zero_of_isUnit hu), fun g h hgh ↦ ?_⟩
  have hunit_of_dvd : ∀ {p : K[X]}, p ∣ f → IsUnit (p.residualPolynomial ϖ q) → IsUnit p := by
    intro p hpf hpu
    have hppure : ∀ s ∈ p.newtonSlopes (realAddVal O K), s = (q : ℝ) := fun s hs ↦
      hpure s (Multiset.subset_of_le
        (newtonSlopes_le_of_dvd (newtonPolygon_ne_top_of_ne_zero hv hf_ne) hpf) hs)
    obtain ⟨r, hr⟩ := hpf
    have hp0 : p.coeff 0 ≠ 0 := fun hp0 ↦ hf0 (by rw [hr, mul_coeff_zero, hp0, zero_mul])
    have hpdeg : p.natDegree = 0 := by
      rw [natDegree_eq_natDegree_residualPolynomial_mul_den_of_pure hp0 hϖ hppure,
        natDegree_eq_zero_of_isUnit hpu, zero_mul]
    exact isUnit_iff_degree_eq_zero.mpr
      ((degree_eq_natDegree fun hp ↦ hp0 (by simp [hp])).trans (by simp [hpdeg]))
  exact (hirr.isUnit_or_isUnit (hgh ▸ residualPolynomial_mul g h hϖ q)).imp (hunit_of_dvd ⟨h, hgh⟩)
    (hunit_of_dvd ⟨g, by rw [hgh, mul_comm]⟩)

/-- **Factor-count bound on pure segments.** For pure `f ∈ K[X]` of slope `q` with `f.coeff 0 ≠ 0`,
`(normalizedFactors f).card ≤ (normalizedFactors (f.residualPolynomial ϖ q)).card`. -/
theorem card_normalizedFactors_le_residualPolynomial
    [DecidableEq K] [DecidableEq (IsLocalRing.ResidueField O)]
    {f : K[X]} (hf0 : f.coeff 0 ≠ 0) {ϖ : O} (hϖ : Irreducible ϖ) {q : ℚ}
    (hpure : ∀ s ∈ f.newtonSlopes (realAddVal O K), s = (q : ℝ)) :
    (UniqueFactorizationMonoid.normalizedFactors f).card ≤
      (UniqueFactorizationMonoid.normalizedFactors (f.residualPolynomial ϖ q)).card := by
  have hf_ne : f ≠ 0 := fun h ↦ hf0 (by simp [h])
  have hv : ∀ x : K, realAddVal O K x = ⊤ → x = 0 := fun _ ↦ realAddVal_eq_top_iff.mp
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hf_ne
  have hu_res_unit : IsUnit ((u : K[X]).residualPolynomial ϖ q) := by
    have hu_slopes : (u : K[X]).newtonSlopes (realAddVal O K) = 0 := by
      rw [← Multiset.card_eq_zero, card_newtonSlopes _ _ hv,
        natDegree_eq_zero_of_isUnit u.isUnit, Nat.zero_sub]
    exact isUnit_iff_degree_eq_zero.mpr <|
      (degree_eq_natDegree (residualPolynomial_ne_zero u.ne_zero hϖ q)).trans <| by
        simp [natDegree_residualPolynomial u.ne_zero hϖ q, hu_slopes]
  have hassoc : Associated
      (((UniqueFactorizationMonoid.normalizedFactors f).map
        (residualPolynomialHom (K := K) ϖ hϖ q)).prod)
      (f.residualPolynomial ϖ q) :=
    ⟨hu_res_unit.unit, by
      simpa [map_mul, map_multiset_prod] using
        congrArg (residualPolynomialHom (K := K) ϖ hϖ q) hu⟩
  have hmem_props : ∀ p ∈ UniqueFactorizationMonoid.normalizedFactors f,
      p.residualPolynomial ϖ q ≠ 0 ∧ 1 ≤ (UniqueFactorizationMonoid.normalizedFactors
        (p.residualPolynomial ϖ q)).card := fun p hp ↦ by
    have hp_irr := UniqueFactorizationMonoid.irreducible_of_normalized_factor p hp
    have hp_dvd : p ∣ f := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hp
    have hp_pure : ∀ s ∈ p.newtonSlopes (realAddVal O K), s = (q : ℝ) := fun s hs ↦
      hpure s (Multiset.subset_of_le
        (newtonSlopes_le_of_dvd (newtonPolygon_ne_top_of_ne_zero hv hf_ne) hp_dvd) hs)
    obtain ⟨g, hg⟩ := hp_dvd
    have hp0 : p.coeff 0 ≠ 0 := fun h0 ↦ hf0 (by rw [hg, mul_coeff_zero, h0, zero_mul])
    have hdeg_eq := natDegree_eq_natDegree_residualPolynomial_mul_den_of_pure hp0 hϖ hp_pure
    have hp_pos : 0 < (p.residualPolynomial ϖ q).natDegree :=
      Nat.pos_of_ne_zero fun h0 ↦ hp_irr.natDegree_pos.ne' (by rw [hdeg_eq, h0, zero_mul])
    have hp_ne := residualPolynomial_ne_zero hp_irr.ne_zero hϖ q
    refine ⟨hp_ne, Nat.pos_of_ne_zero fun hcard0 ↦ not_isUnit_of_natDegree_pos _ hp_pos ?_⟩
    have hprod := UniqueFactorizationMonoid.prod_normalizedFactors hp_ne
    rw [Multiset.card_eq_zero.mp hcard0, Multiset.prod_zero] at hprod
    exact hprod.isUnit_iff.mp isUnit_one
  have hprod_nf : ∀ (M : Multiset K[X]),
      (∀ p ∈ M, p.residualPolynomial ϖ q ≠ 0 ∧
        1 ≤ (UniqueFactorizationMonoid.normalizedFactors (p.residualPolynomial ϖ q)).card) →
      M.card ≤ (UniqueFactorizationMonoid.normalizedFactors
        (M.map (residualPolynomialHom (K := K) ϖ hϖ q)).prod).card := fun M ↦ by
    induction M using Multiset.induction_on with
    | empty => simp
    | cons p M ih =>
      intro hM
      have hp1 := hM p (Multiset.mem_cons_self p M)
      have hM' := fun r hr ↦ hM r (Multiset.mem_cons_of_mem hr)
      have hprod_ne : (M.map (residualPolynomialHom (K := K) ϖ hϖ q)).prod ≠ 0 :=
        Multiset.prod_ne_zero fun h0 ↦ by
          obtain ⟨r, hr, hreq⟩ := Multiset.mem_map.mp h0; exact (hM' r hr).1 hreq
      rw [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, residualPolynomialHom_apply,
        UniqueFactorizationMonoid.normalizedFactors_mul hp1.1 hprod_ne, Multiset.card_add]
      have := ih hM'; omega
  exact hassoc.normalizedFactors_eq ▸ hprod_nf _ hmem_props

/-- **Henselian simple-root lifting at integer slopes.** Over a Henselian DVR `O`, every nonzero
simple root `αbar` of `f.residualPolynomial ϖ (-m)` lifts to a nonzero root `α ∈ K` of `f` with
`realAddVal O K α = m` and `gradedResidue K ϖ m α = αbar`. -/
theorem exists_isRoot_realAddVal_eq_of_residualPolynomial [HenselianLocalRing O]
    {ϖ : O} (hϖ : Irreducible ϖ) {f : K[X]} (hf : f ≠ 0) (m : ℤ)
    {αbar : IsLocalRing.ResidueField O} (hαbar0 : αbar ≠ 0)
    (hroot : (f.residualPolynomial ϖ (-m : ℚ)).IsRoot αbar)
    (hderiv : (derivative (f.residualPolynomial ϖ (-m : ℚ))).eval αbar ≠ 0) :
    ∃ α : K, α ≠ 0 ∧ f.IsRoot α ∧ realAddVal O K α = ((m : ℝ) : WithTop ℝ) ∧
      gradedResidue K ϖ m α = αbar := by
  have hϖK0 : algebraMap O K ϖ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective O K)).mpr hϖ.ne_zero
  obtain ⟨l, u, hface⟩ := exists_isFiniteFace_realAddVal (O := O) hf ((-m : ℚ) : ℝ)
  obtain ⟨c₀, hc₀, _⟩ := exists_int_newtonPolygon_left_of_isFiniteFace hface
  obtain ⟨_, _, _, hline, hout, _⟩ := face_line_properties hface hc₀
  choose g hg using fun i : ℕ ↦ (exists_algebraMap_eq_mul_zpow_iff hϖ _ (f.coeff i)).mpr
    (by convert hline i using 2; push_cast; ring :
      (((c₀ + ((i : ℤ) - l) * (-m) : ℤ) : ℝ) : WithTop ℝ) ≤ realAddVal O K (f.coeff i))
  set G : O[X] := ∑ i ∈ Finset.range (f.natDegree + 1), monomial i (g i)
  have hG_coeff (i : ℕ) : G.coeff i = if i ≤ f.natDegree then g i else 0 := by
    simp only [G, finsetSum_coeff]
    split_ifs with hi
    · rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [coeff_monomial, hki])
        fun h ↦ (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).elim, coeff_monomial_same]
    · exact Finset.sum_eq_zero fun k hk ↦ by
        have := Finset.mem_range.mp hk; simp [coeff_monomial, show k ≠ i by omega]
  have hG_eval (y : O) : algebraMap O K (G.eval y) = (algebraMap O K ϖ) ^ (-(c₀ + m * (l : ℤ))) *
      f.eval (algebraMap O K y * (algebraMap O K ϖ) ^ m) := by
    dsimp only [G]; rw [eval_finsetSum, f.eval_eq_sum_range, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [eval_monomial, map_mul, map_pow, ← hg i]
    rw [show -(c₀ + ((i : ℤ) - l) * (-m)) = -(c₀ + m * (l : ℤ)) + m * (i : ℤ) by ring,
      zpow_add₀ hϖK0, mul_pow, ← zpow_natCast (algebraMap O K ϖ ^ m), ← zpow_mul]
    ring
  have hG_map : G.map (IsLocalRing.residue O) = X ^ l * f.residualPolynomial ϖ (-m : ℚ) := by
    ext i
    rw [coeff_map, coeff_X_pow_mul', hG_coeff i]
    have hres_gi := gradedResidue_eq_of_mul_zpow_eq _ (hg i)
    have hout0 (hi : i < l ∨ u < i) : IsLocalRing.residue O (g i) = 0 :=
      hres_gi ▸ gradedResidue_eq_zero_of_lt hϖ (by convert hout i hi using 2; push_cast; ring)
    by_cases hli : l ≤ i
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hli).elim,
        coeff_residualPolynomial_of_isFiniteFace hface hc₀ (i - l)]
      simp only [Rat.neg_den, Rat.den_intCast, Nat.div_one, Rat.neg_num,
        Rat.num_intCast, mul_one, Nat.add_sub_of_le hli]
      by_cases hiu : i - l ≤ u - l
      · have hu_deg : u ≤ f.natDegree :=
          ((newtonPolygon_ne_top_iff (realAddVal O K) (fun _ ↦ realAddVal_eq_top_iff.mp) hf).mp
            hface.right_ne_top).2
        have hi_deg : i ≤ f.natDegree := (by omega : i ≤ u).trans hu_deg
        rw [ite_eq_left_iff.mpr fun h ↦ (h hi_deg).elim,
          ite_eq_left_iff.mpr fun h ↦ (h hiu).elim, ← hres_gi, Int.ofNat_sub hli]
      · rw [ite_eq_right_iff.mpr fun h ↦ (hiu h).elim]
        split_ifs; · exact hout0 (Or.inr (by omega))
        · exact map_zero _
    · rw [ite_eq_right_iff.mpr fun h ↦ (hli h).elim]
      split_ifs; · exact hout0 (Or.inl (lt_of_not_ge hli))
      · exact map_zero _
  obtain ⟨y₀, hy₀⟩ := IsLocalRing.residue_surjective αbar
  obtain ⟨y, hy_root, hy_sub⟩ := exists_isRoot_sub_mem G
    (by rw [← IsLocalRing.residue_eq_zero_iff, ← eval_map_apply, hG_map, hy₀, eval_mul, eval_pow,
          eval_X, hroot.eq_zero, mul_zero])
    (by change IsUnit (IsLocalRing.residue O (G.derivative.eval y₀))
        rw [← eval_map_apply, ← derivative_map, hG_map, hy₀, derivative_mul, eval_add, eval_mul,
          eval_mul, hroot.eq_zero, mul_zero, zero_add, eval_pow, eval_X]
        exact Ne.isUnit (mul_ne_zero (pow_ne_zero l hαbar0) hderiv))
  have hy_res : IsLocalRing.residue O y = αbar := by
    have hsub0 := (IsLocalRing.residue_eq_zero_iff _).mpr hy_sub
    rw [map_sub, sub_eq_zero] at hsub0; exact hsub0.trans hy₀
  have hy_unit : IsUnit y := (IsLocalRing.residue_ne_zero_iff_isUnit y).mp (hy_res ▸ hαbar0)
  refine ⟨algebraMap O K y * (algebraMap O K ϖ) ^ m,
    mul_ne_zero ((map_ne_zero_iff _ (IsFractionRing.injective O K)).mpr hy_unit.ne_zero)
      (zpow_ne_zero m hϖK0), ?_, ?_, by rw [gradedResidue_algebraMap_mul_zpow hϖ, hy_res]⟩
  · have h0 := hG_eval y; rw [hy_root.eq_zero, map_zero] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_left (zpow_ne_zero _ hϖK0)
  · rw [(realAddVal O K).map_mul, (isUnit_iff_realAddVal_algebraMap_eq_zero (K := K)).mp hy_unit,
      realAddVal_uniformizer_zpow hϖ, zero_add]

end OreAndHensel

/-! ### 5. Domain-Authentic `p`-adic Witnesses -/

section PadicWitnesses
/-- **Witness for Ore's residual irreducibility criterion**: `(X ^ 2 + X + 1 : ℚ_[2][X])` is pure of
slope `0` (denominator `1 < 2`) with irreducible residual polynomial `Y ^ 2 + Y + 1` over
`ResidueField ℤ_[2]`, hence is irreducible over `ℚ_[2]`. -/
theorem irreducible_X_sq_add_X_add_one_padic_two :
    Irreducible (X ^ 2 + X + 1 : ℚ_[2][X]) := by
  set f : ℚ_[2][X] := X ^ 2 + X + 1
  have hf_c : f.coeff 0 = 1 ∧ f.coeff 1 = 1 ∧ f.coeff 2 = 1 :=
    ⟨by simp [f], by simp [f, coeff_one], by simp [f, coeff_X, coeff_one]⟩
  have hf_deg : f.natDegree = 2 := by dsimp only [f]; compute_degree!
  have hf0 : f.coeff 0 ≠ 0 := by simp [hf_c.1]
  have htrail :=
    natTrailingDegree_eq_zero_of_constantCoeff_ne_zero (show constantCoeff f ≠ 0 from hf0)
  have hv0 : realAddVal ℤ_[2] ℚ_[2] (f.coeff 0) = 0 := by simp [hf_c.1]
  have hvlead : realAddVal ℤ_[2] ℚ_[2] f.leadingCoeff = 0 := by
    rw [leadingCoeff, hf_deg, hf_c.2.2, realAddVal_one]
  have hf_gt (k : ℕ) : f.coeff (k + 3) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hcoeff_nonneg (k : ℕ) : (0 : WithTop ℝ) ≤ realAddVal ℤ_[2] ℚ_[2] (f.coeff k) := by
    rcases k with _ | _ | _ | k <;> simp [hf_c.1, hf_c.2.1, hf_c.2.2, hf_gt]
  have hpure : ∀ s ∈ f.newtonSlopes (realAddVal ℤ_[2] ℚ_[2]), s = ((0 : ℚ) : ℝ) :=
    (forall_mem_newtonSlopes_eq_iff
      (by rw [trailingCoeff, htrail, hv0]; exact WithTop.zero_ne_top)
      (by rw [hvlead]; exact WithTop.zero_ne_top)).mpr
      ⟨by simp [trailingCoeff, htrail, hv0, hvlead],
        fun n ↦ by simpa [trailingCoeff, htrail, hv0] using hcoeff_nonneg n⟩
  have h2_irr : Irreducible (2 : ℤ_[2]) := PadicInt.irreducible_p
  have hv : ∀ x : ℚ_[2], realAddVal ℤ_[2] ℚ_[2] x = ⊤ → x = 0 := fun _ ↦ realAddVal_eq_top_iff.mp
  have hslopes : f.newtonSlopes (realAddVal ℤ_[2] ℚ_[2]) = Multiset.replicate 2 0 := by
    rw [Multiset.eq_replicate_card.mpr hpure, card_newtonSlopes _ _ hv, hf_deg, htrail,
      Nat.sub_zero, Rat.cast_zero]
  have hres1 := gradedResidue_algebraMap_mul_zpow (K := ℚ_[2]) h2_irr 0 (1 : ℤ_[2])
  simp only [map_one, zpow_zero, mul_one] at hres1
  have hres_eq : f.residualPolynomial (2 : ℤ_[2]) 0 = X ^ 2 + X + 1 := by
    classical
    rw [residualPolynomial_def, ite_eq_right_iff.mpr fun h0 ↦ (hf0 (by simp [h0])).elim]
    dsimp only
    rw [hslopes, htrail, show ((Multiset.replicate 2 (0 : ℝ)).filter (· < ((0 : ℚ) : ℝ))).card = 0
      by simp, add_zero, show (Multiset.replicate 2 (0 : ℝ)).count ((0 : ℚ) : ℝ) = 2 by simp,
      Rat.den_zero, Nat.div_one, newtonPolygon_apply_zero, hv0]
    simp only [WithTop.untop₀_zero, Int.floor_zero, Rat.num_zero, mul_zero, add_zero, zero_add,
      mul_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      hf_c.1, hf_c.2.1, hf_c.2.2,
      hres1, ← C_mul_X_pow_eq_monomial, map_one]
    ring
  refine irreducible_of_irreducible_residualPolynomial hf0 (by omega) h2_irr hpure ?_
  rw [hres_eq]
  set e := Polynomial.mapEquiv (PadicInt.residueField (p := 2))
  refine (MulEquiv.irreducible_iff e.toMulEquiv).mp ?_
  rw [show e.toMulEquiv (X ^ 2 + X + 1) = (X ^ 2 + X + 1 : (ZMod 2)[X]) by simp [e, mapEquiv_apply]]
  set g : (ZMod 2)[X] := X ^ 2 + X + 1
  have hg_deg : g.natDegree = 2 := by dsimp only [g]; compute_degree!
  have hg_monic : g.Monic := by
    rw [Monic, leadingCoeff, hg_deg]; simp [g, coeff_X_pow, coeff_X, coeff_one]
  rw [hg_monic.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    Multiset.eq_zero_iff_forall_notMem]
  intro a ha; have hroot : g.eval a = 0 := isRoot_of_mem_roots ha
  dsimp only [g] at hroot; simp only [eval_add, eval_pow, eval_X, eval_one] at hroot
  fin_cases a <;> revert hroot <;> decide

/-- **Witness for Henselian simple-root lifting**: for every prime `p`,
`(1 + C (p : ℚ_[p]) * X + C ((p : ℚ_[p]) ^ 3) * X ^ 2 : ℚ_[p][X])` has a root `α ∈ ℚ_[p]` with
`realAddVal ℤ_[p] ℚ_[p] α = -1` and `gradedResidue ℚ_[p] (p : ℤ_[p]) (-1) α = -1`. -/
theorem exists_isRoot_one_add_p_X_add_p_cube_X_sq (p : ℕ) [Fact p.Prime] :
    ∃ α : ℚ_[p], α ≠ 0 ∧
      (1 + C (p : ℚ_[p]) * X + C ((p : ℚ_[p]) ^ 3) * X ^ 2 : ℚ_[p][X]).IsRoot α ∧
      realAddVal ℤ_[p] ℚ_[p] α = ((-1 : ℝ) : WithTop ℝ) ∧
      gradedResidue ℚ_[p] (p : ℤ_[p]) (-1) α = -1 := by
  set f : ℚ_[p][X] := 1 + C (p : ℚ_[p]) * X + C ((p : ℚ_[p]) ^ 3) * X ^ 2
  have hp_irr : Irreducible (p : ℤ_[p]) := PadicInt.irreducible_p
  have hf_c0 : f.coeff 0 = 1 := by simp [f]
  have hf_c : f.coeff 1 = (p : ℚ_[p]) ∧ f.coeff 2 = (p : ℚ_[p]) ^ 3 := by
    simp only [f, coeff_add, coeff_one, coeff_C_mul, coeff_X, coeff_X_pow]; constructor <;> norm_num
  have hf_gt (k : ℕ) : f.coeff (k + 3) = 0 := coeff_eq_zero_of_natDegree_lt <|
    (by dsimp only [f]; compute_degree! : f.natDegree ≤ 2).trans_lt (by omega)
  have hp_val : realAddVal ℤ_[p] ℚ_[p] (p : ℚ_[p]) = 1 := by
    rw [PadicInt.realAddVal_eq_padicRealValuation, TauCeti.padicRealValuation_p]
  have hp3_val : realAddVal ℤ_[p] ℚ_[p] ((p : ℚ_[p]) ^ 3) = ((3 : ℝ) : WithTop ℝ) := by
    rw [(realAddVal ℤ_[p] ℚ_[p]).map_pow, hp_val, ← WithTop.coe_one, ← WithTop.coe_nsmul,
      nsmul_one]; rfl
  have hsupp : IsSupportingLine (fun n ↦ realAddVal ℤ_[p] ℚ_[p] (f.coeff n)) 1 0 :=
    isSupportingLine_iff_forall.mpr fun n ↦ by
      rcases n with _ | _ | _ | n
      · simp [hf_c0]
      · simp [hf_c.1, hp_val]
      · rw [hf_c.2, hp3_val, WithTop.coe_le_coe]; norm_num
      · simp [hf_gt n]
  have hminor2 := le_newtonPolygon (f := f) (v := realAddVal ℤ_[p] ℚ_[p])
    (isConvexSeq_affine (-1) 2) fun k ↦ by
      rcases k with _ | _ | _ | k
      · rw [hf_c0, realAddVal_one, ← WithTop.coe_zero, WithTop.coe_le_coe]; norm_num
      · rw [hf_c.1, hp_val, ← WithTop.coe_one, WithTop.coe_le_coe]; norm_num
      · rw [hf_c.2, hp3_val, WithTop.coe_le_coe]; norm_num
      · simp [hf_gt k]
  have hq_eq : (-((-1 : ℤ) : ℚ)) = (1 : ℚ) := by norm_num
  have hface : IsFiniteFace (f.newtonPolygon (realAddVal ℤ_[p] ℚ_[p]))
      ((-((-1 : ℤ) : ℚ) : ℚ) : ℝ) 0 1 := by
    rw [hq_eq, Rat.cast_one]
    have hh := f.isLowerConvexEnvelope_newtonPolygon (realAddVal ℤ_[p] ℚ_[p])
    refine isFiniteFace_iff.mpr ⟨by omega, 0, hh.isSupportingLine_iff.mpr hsupp,
      Set.Subset.antisymm (fun n hn ↦ ?_) (fun n hn ↦ ?_)⟩
    · have hle2 := hminor2 n; rw [mem_supportingFace.mp hn, WithTop.coe_le_coe] at hle2
      exact ⟨Nat.zero_le n, by exact_mod_cast (by linarith : (n : ℝ) ≤ 1)⟩
    · apply hh.supportingFace_subset hsupp; rw [mem_supportingFace]
      rcases (by have := hn.2; omega : n = 0 ∨ n = 1) with rfl | rfl <;>
        simp [hf_c0, hf_c.1, hp_val]
  have hres_eq : f.residualPolynomial (p : ℤ_[p]) (-((-1 : ℤ) : ℚ)) = 1 + X := by
    ext j; rw [coeff_residualPolynomial_of_isFiniteFace hface (c₀ := 0) (by simp [hf_c0]) j]
    simp only [hq_eq, Nat.sub_zero, Rat.den_one, Nat.div_one, Rat.num_one, mul_one, zero_add]
    rcases j with _ | _ | j
    · simpa [hf_c0] using gradedResidue_algebraMap_mul_zpow (K := ℚ_[p]) hp_irr 0 (1 : ℤ_[p])
    · simpa [hf_c.1, coeff_one] using
        gradedResidue_algebraMap_mul_zpow (K := ℚ_[p]) hp_irr 1 (1 : ℤ_[p])
    · rw [ite_eq_right_iff.mpr fun h ↦ (by omega : ¬ j + 2 ≤ 1) h |>.elim]
      simp [coeff_one, coeff_X]
  obtain ⟨α, hα0, hαroot, hαval, hαres⟩ :=
    exists_isRoot_realAddVal_eq_of_residualPolynomial (O := ℤ_[p]) (K := ℚ_[p])
      hp_irr (fun h0 ↦ one_ne_zero (hf_c0 ▸ h0 ▸ coeff_zero 0)) (-1) (αbar := -1)
      (neg_ne_zero.mpr one_ne_zero)
      (by rw [hres_eq, IsRoot]; simp) (by rw [hres_eq]; simp)
  exact ⟨α, hα0, hαroot, by simpa using hαval, hαres⟩

end PadicWitnesses

end Polynomial
