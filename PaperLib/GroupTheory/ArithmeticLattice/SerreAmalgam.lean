module

public import PaperLib.GroupTheory.Pushout.AmalgamExclusion
public import PaperLib.LinearAlgebra.GeneralLinearGroup.SpecialLinearElementary
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing

import TauCeti.RingTheory.DiscreteValuationRing.FractionRing
import TauCeti.RingTheory.Valuation.Discrete.IsDiscreteValuationRing

/-!
# Serre's Amalgam Decomposition for `SL_2` over a Discrete Valuation Ring and Abramenko's Bound

For a discrete valuation ring `O` with fraction field `K` and uniformizer `π : O`, this module
develops the standard integral subgroup `dvrIntegralSubgroup O K` (`SL_2(O) ≤ SL_2(K)`), its
uniformizer-conjugated counterpart `dvrConjSubgroup O K hπ` (`d⁻¹ SL_2(O) d` for `d = diag(π, 1)`),
the entrywise valuation and lift characterizations of both subgroups and their Iwahori intersection,
Abramenko's elementary subgroup bound over localizations away from an element, Serre's amalgam
decomposition `SL_2(K) ≃ SL_2(O) *_U SL_2(O)^d` via ping-pong on `(Fin 2 → K) \ {0}`, and
concrete witnesses over `ℚ⟦X⟧ ↪ ℚ⸨X⸩` and `ℚ[X] ↪ ℚ[T;T⁻¹]`.

## Main declarations

* `Matrix.SpecialLinearGroup.dvrIntegralSubgroup`,
  `Matrix.SpecialLinearGroup.mem_dvrIntegralSubgroup_iff`:
  the integral subgroup `SL_2(O) ≤ SL_2(K)` and its entrywise `v ≤ 1` valuation criterion.
* `Matrix.SpecialLinearGroup.uniformizerDiagGL`,
  `Matrix.SpecialLinearGroup.dvrConjSubgroup`,
  `Matrix.SpecialLinearGroup.mem_dvrConjSubgroup_iff_conjGL`,
  `Matrix.SpecialLinearGroup.mem_dvrConjSubgroup_iff`,
  `Matrix.SpecialLinearGroup.mem_dvrIntegral_inf_dvrConj_iff`:
  conjugation by `d = diag(π, 1) ∈ GL_2(K)` and valuation/congruence characterizations of
  `SL_2(O)^d` and the Iwahori intersection `SL_2(O) ⊓ SL_2(O)^d`.
* `Matrix.SpecialLinearGroup.elementaryGroup_le_sup_conjGL_elementaryGroup`,
  `Matrix.SpecialLinearGroup.elementaryGroup_le_sup_conjGL_of_even_pow_mul_mem`,
  `Matrix.SpecialLinearGroup.elementaryGroup_localizationAway_le_sup`,
  `Matrix.SpecialLinearGroup.map_elementaryGroup_le_sup_conjGL_of_even_pow_mul_mem`,
  `Matrix.SpecialLinearGroup.map_elementaryGroup_localizationAway_le_dvr_sup`,
  `Matrix.SpecialLinearGroup.elementaryGroup_le_sup_conj_diag`:
  Abramenko's elementary bound over commutative rings and localizations away from an element.
* `Matrix.SpecialLinearGroup.dvrIntegralSubgroup_sup_dvrConjSubgroup_eq_top`:
  generation of `SL_2(K)` by `SL_2(O)` and `SL_2(O)^d`.
* `Matrix.SpecialLinearGroup.serrePushoutMulEquiv`,
  `Matrix.SpecialLinearGroup.serre_isPushoutSquare_sl2_dvr`,
  `Matrix.SpecialLinearGroup.serre_conj_notMem_sup_inf`,
  `Matrix.SpecialLinearGroup.serre_conj_notMem_sup_inf_of_notMem_mul`:
  Serre's amalgamated free product isomorphism and universal pushout square for `SL_2(K)`,
  together with its amalgam exclusion specialization.
* `Matrix.SpecialLinearGroup.serre_isPushoutSquare_sl2_laurentSeries`,
  `Matrix.SpecialLinearGroup.serre_isPushoutSquare_sl2_laurentSeries_rat`,
  `Matrix.SpecialLinearGroup.elementaryGroup_laurentPolynomial_rat_le_sup`:
  concrete non-vacuity witnesses over `k⟦X⟧ ↪ k⸨X⸩` (`ℚ⟦X⟧ ↪ ℚ⸨X⸩`) and `ℚ[X] ↪ ℚ[T;T⁻¹]`.

## References

* Vasiliy Ionin, Artem Semidetnov, *An explicit non-elementary matrix over a bivariate Laurent
  polynomial ring*, arXiv:2609.04275 (2026) (source licensed under CC0 1.0).
-/

public section

open Matrix
open scoped WithZero

namespace Matrix.SpecialLinearGroup

section IntegralSubgroup

variable (O K : Type*) [CommRing O] [Field K] [Algebra O K]

/-- The integral special linear subgroup `SL_2(O)` inside `SL_2(K)`, defined as the range of
`Matrix.SpecialLinearGroup.map (algebraMap O K)`. -/
def dvrIntegralSubgroup : Subgroup (SpecialLinearGroup (Fin 2) K) :=
  (map (algebraMap O K)).range

/-- Unfolding equation for `Matrix.SpecialLinearGroup.dvrIntegralSubgroup`. -/
theorem dvrIntegralSubgroup_def :
    dvrIntegralSubgroup O K = (map (algebraMap O K)).range := by rfl

variable {O K}

/-- Every element of `SL_2(O)` maps into `dvrIntegralSubgroup O K`. -/
@[simp]
theorem map_mem_dvrIntegralSubgroup (g₀ : SpecialLinearGroup (Fin 2) O) :
    map (algebraMap O K) g₀ ∈ dvrIntegralSubgroup O K :=
  ⟨g₀, rfl⟩

/-- Every elementary transvection with parameter in the image of `O` lies in
`dvrIntegralSubgroup O K`. -/
@[simp]
theorem transvection_mem_dvrIntegralSubgroup {i j : Fin 2} (hij : i ≠ j) (r : O) :
    transvection hij (algebraMap O K r) ∈ dvrIntegralSubgroup O K := by
  rw [← map_transvection (algebraMap O K) hij r]
  exact map_mem_dvrIntegralSubgroup _

/-- An element of `SL_2(K)` lies in `dvrIntegralSubgroup O K` if and only if it is the image of
some element of `SL_2(O)`. -/
theorem mem_dvrIntegralSubgroup_iff_exists {g : SpecialLinearGroup (Fin 2) K} :
    g ∈ dvrIntegralSubgroup O K ↔
      ∃ g₀ : SpecialLinearGroup (Fin 2) O, map (algebraMap O K) g₀ = g :=
  Iff.rfl

/-- Over a discrete valuation ring `O` with fraction field `K`, an element `g ∈ SL_2(K)` lies in
`SL_2(O)` if and only if every matrix entry of `g` has valuation at most `1`. -/
theorem mem_dvrIntegralSubgroup_iff [IsDomain O] [IsDiscreteValuationRing O]
    [IsFractionRing O K] {g : SpecialLinearGroup (Fin 2) K} :
    g ∈ dvrIntegralSubgroup O K ↔
      ∀ i j : Fin 2, ((IsDiscreteValuationRing.maximalIdeal O).valuation K) (g i j) ≤ 1 := by
  constructor
  · rintro ⟨g₀, rfl⟩ i j; exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ (g₀ i j)
  · intro h
    classical
    choose lift hlift using fun i j ↦ IsDiscreteValuationRing.exists_lift_of_le_one (h i j)
    let M : Matrix (Fin 2) (Fin 2) O := Matrix.of lift
    have hM : (algebraMap O K).mapMatrix M = (g : Matrix (Fin 2) (Fin 2) K) := by
      ext i j; exact hlift i j
    have hdet : M.det = 1 := IsFractionRing.injective O K <| by
      rw [(algebraMap O K).map_det M, hM, g.det_coe, map_one]
    exact ⟨⟨M, hdet⟩, Subtype.ext hM⟩

end IntegralSubgroup

section ConjugatedSubgroup

variable {O : Type*} (K : Type*) [CommRing O] [Field K] [Algebra O K] [IsFractionRing O K]

/-- The diagonal matrix `diag(π, 1) ∈ GL_2(K)` attached to a nonzero element `π : O`. -/
def uniformizerDiagGL {π : O} (hπ : π ≠ 0) : GL (Fin 2) K :=
  GeneralLinearGroup.diagonal
    (Fin.cases (Units.mk0 (algebraMap O K π)
      ((map_ne_zero_iff _ (IsFractionRing.injective O K)).mpr hπ)) (fun _ ↦ 1))

/-- Unfolding equation for `Matrix.SpecialLinearGroup.uniformizerDiagGL`. -/
theorem uniformizerDiagGL_def {π : O} (hπ : π ≠ 0) :
    uniformizerDiagGL K hπ =
      GeneralLinearGroup.diagonal
        (Fin.cases (Units.mk0 (algebraMap O K π)
          ((map_ne_zero_iff _ (IsFractionRing.injective O K)).mpr hπ)) (fun _ ↦ 1)) := by
  rfl

variable {K}

/-- Underlying matrix of `uniformizerDiagGL K hπ`. -/
@[simp, grind =]
theorem uniformizerDiagGL_coe {π : O} (hπ : π ≠ 0) :
    (uniformizerDiagGL K hπ : Matrix (Fin 2) (Fin 2) K) =
      Matrix.diagonal (Fin.cases (algebraMap O K π) (fun _ : Fin 1 ↦ (1 : K))) := by
  rw [uniformizerDiagGL_def, GeneralLinearGroup.coe_diagonal_apply]
  congr 1; funext i; refine Fin.cases ?_ (fun _ ↦ ?_) i <;> rfl

/-- Underlying matrix of `(uniformizerDiagGL K hπ)⁻¹`. -/
@[grind =]
theorem uniformizerDiagGL_inv_coe {π : O} (hπ : π ≠ 0) :
    (((uniformizerDiagGL K hπ)⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) =
      Matrix.diagonal (Fin.cases (algebraMap O K π)⁻¹ (fun _ : Fin 1 ↦ (1 : K))) := by
  have hinv : (uniformizerDiagGL K hπ)⁻¹ =
      GeneralLinearGroup.diagonal
        (Fin.cases (Units.mk0 (algebraMap O K π)
          ((map_ne_zero_iff _ (IsFractionRing.injective O K)).mpr hπ))⁻¹ (fun _ ↦ 1)) := by
    rw [uniformizerDiagGL_def, ← map_inv]
    congr 1; funext i; refine Fin.cases ?_ (fun _ ↦ ?_) i <;> simp
  rw [hinv, GeneralLinearGroup.coe_diagonal_apply]
  congr 1; funext i; refine Fin.cases ?_ (fun _ ↦ ?_) i <;> simp

private lemma conjGL_uniformizerDiagGL_inv_coe {π : O} (hπ : π ≠ 0)
    (g : SpecialLinearGroup (Fin 2) K) (i j : Fin 2) :
    conjGL (uniformizerDiagGL K hπ)⁻¹ g i j =
      (Fin.cases (algebraMap O K π)⁻¹ (fun _ : Fin 1 ↦ (1 : K)) i) *
        (g : Matrix (Fin 2) (Fin 2) K) i j *
        (Fin.cases (algebraMap O K π) (fun _ : Fin 1 ↦ (1 : K)) j) := by
  rw [conjGL_apply_coe, inv_inv, uniformizerDiagGL_inv_coe, uniformizerDiagGL_coe]
  simp [Matrix.mul_diagonal, Matrix.diagonal_mul]

private lemma conjGL_uniformizerDiagGL_coe {π : O} (hπ : π ≠ 0)
    (g : SpecialLinearGroup (Fin 2) K) (i j : Fin 2) :
    conjGL (uniformizerDiagGL K hπ) g i j =
      (Fin.cases (algebraMap O K π) (fun _ : Fin 1 ↦ (1 : K)) i) *
        (g : Matrix (Fin 2) (Fin 2) K) i j *
        (Fin.cases (algebraMap O K π)⁻¹ (fun _ : Fin 1 ↦ (1 : K)) j) := by
  rw [conjGL_apply_coe, uniformizerDiagGL_coe, uniformizerDiagGL_inv_coe]
  simp [Matrix.mul_diagonal, Matrix.diagonal_mul]

@[simp, grind =]
theorem conjGL_uniformizerDiagGL_inv_apply_zero_zero {π : O} (hπ : π ≠ 0)
    (g : SpecialLinearGroup (Fin 2) K) : conjGL (uniformizerDiagGL K hπ)⁻¹ g 0 0 = g 0 0 := by
  have hπK : algebraMap O K π ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O K)).mpr hπ
  rw [conjGL_uniformizerDiagGL_inv_coe]
  change (algebraMap O K π)⁻¹ * g 0 0 * algebraMap O K π = g 0 0
  rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hπK, one_mul]

@[simp, grind =]
theorem conjGL_uniformizerDiagGL_inv_apply_zero_one {π : O} (hπ : π ≠ 0)
    (g : SpecialLinearGroup (Fin 2) K) :
    conjGL (uniformizerDiagGL K hπ)⁻¹ g 0 1 = (algebraMap O K π)⁻¹ * g 0 1 := by
  rw [conjGL_uniformizerDiagGL_inv_coe]
  change (algebraMap O K π)⁻¹ * g 0 1 * 1 = (algebraMap O K π)⁻¹ * g 0 1; rw [mul_one]

@[simp, grind =]
theorem conjGL_uniformizerDiagGL_inv_apply_one_zero {π : O} (hπ : π ≠ 0)
    (g : SpecialLinearGroup (Fin 2) K) :
    conjGL (uniformizerDiagGL K hπ)⁻¹ g 1 0 = algebraMap O K π * g 1 0 := by
  rw [conjGL_uniformizerDiagGL_inv_coe]
  change 1 * g 1 0 * algebraMap O K π = algebraMap O K π * g 1 0; rw [one_mul, mul_comm]

@[simp, grind =]
theorem conjGL_uniformizerDiagGL_inv_apply_one_one {π : O} (hπ : π ≠ 0)
    (g : SpecialLinearGroup (Fin 2) K) : conjGL (uniformizerDiagGL K hπ)⁻¹ g 1 1 = g 1 1 := by
  rw [conjGL_uniformizerDiagGL_inv_coe]; change 1 * g 1 1 * 1 = g 1 1; rw [one_mul, mul_one]

@[simp, grind =]
theorem conjGL_uniformizerDiagGL_apply_zero_zero {π : O} (hπ : π ≠ 0)
    (g : SpecialLinearGroup (Fin 2) K) : conjGL (uniformizerDiagGL K hπ) g 0 0 = g 0 0 := by
  have hπK : algebraMap O K π ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O K)).mpr hπ
  rw [conjGL_uniformizerDiagGL_coe]
  change algebraMap O K π * g 0 0 * (algebraMap O K π)⁻¹ = g 0 0
  rw [mul_comm, ← mul_assoc, inv_mul_cancel₀ hπK, one_mul]

@[simp, grind =]
theorem conjGL_uniformizerDiagGL_apply_zero_one {π : O} (hπ : π ≠ 0)
    (g : SpecialLinearGroup (Fin 2) K) :
    conjGL (uniformizerDiagGL K hπ) g 0 1 = algebraMap O K π * g 0 1 := by
  rw [conjGL_uniformizerDiagGL_coe]
  change algebraMap O K π * g 0 1 * 1 = algebraMap O K π * g 0 1; rw [mul_one]

@[simp, grind =]
theorem conjGL_uniformizerDiagGL_apply_one_zero {π : O} (hπ : π ≠ 0)
    (g : SpecialLinearGroup (Fin 2) K) :
    conjGL (uniformizerDiagGL K hπ) g 1 0 = (algebraMap O K π)⁻¹ * g 1 0 := by
  rw [conjGL_uniformizerDiagGL_coe]
  change 1 * g 1 0 * (algebraMap O K π)⁻¹ = (algebraMap O K π)⁻¹ * g 1 0; rw [one_mul, mul_comm]

@[simp, grind =]
theorem conjGL_uniformizerDiagGL_apply_one_one {π : O} (hπ : π ≠ 0)
    (g : SpecialLinearGroup (Fin 2) K) : conjGL (uniformizerDiagGL K hπ) g 1 1 = g 1 1 := by
  rw [conjGL_uniformizerDiagGL_coe]; change 1 * g 1 1 * 1 = g 1 1; rw [one_mul, mul_one]

variable (O K) in
/-- The conjugated subgroup `SL_2(O)^d = d⁻¹ SL_2(O) d ≤ SL_2(K)` for `d = diag(π, 1)`. -/
def dvrConjSubgroup {π : O} (hπ : π ≠ 0) : Subgroup (SpecialLinearGroup (Fin 2) K) :=
  (dvrIntegralSubgroup O K).map (conjGL (uniformizerDiagGL K hπ)⁻¹).toMonoidHom

/-- Unfolding equation for `Matrix.SpecialLinearGroup.dvrConjSubgroup`. -/
theorem dvrConjSubgroup_def {π : O} (hπ : π ≠ 0) :
    dvrConjSubgroup O K hπ =
      (dvrIntegralSubgroup O K).map (conjGL (uniformizerDiagGL K hπ)⁻¹).toMonoidHom := by
  rfl

/-- An element `g ∈ SL_2(K)` lies in `dvrConjSubgroup O K hπ` if and only if
`d * g * d⁻¹ ∈ dvrIntegralSubgroup O K`. -/
@[simp, grind =]
theorem mem_dvrConjSubgroup_iff_conjGL {π : O} (hπ : π ≠ 0)
    {g : SpecialLinearGroup (Fin 2) K} :
    g ∈ dvrConjSubgroup O K hπ ↔
      conjGL (uniformizerDiagGL K hπ) g ∈ dvrIntegralSubgroup O K := by
  rw [dvrConjSubgroup_def]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change conjGL (uniformizerDiagGL K hπ) (conjGL (uniformizerDiagGL K hπ)⁻¹ x) ∈ _
    rw [← conjGL_mul, mul_inv_cancel]
    have hone : conjGL (1 : GL (Fin 2) K) x = x := Subtype.ext (by simp)
    rwa [hone]
  · intro hg
    refine ⟨conjGL (uniformizerDiagGL K hπ) g, hg, ?_⟩
    change conjGL (uniformizerDiagGL K hπ)⁻¹ (conjGL (uniformizerDiagGL K hπ) g) = g
    rw [← conjGL_mul, inv_mul_cancel]; exact Subtype.ext (by simp)

private lemma valuation_uniformizer_eq_exp_neg_one [IsDomain O] [IsDiscreteValuationRing O]
    {π : O} (hπ : Irreducible π) :
    (IsDiscreteValuationRing.maximalIdeal O).valuation K (algebraMap O K π) =
      WithZero.exp (-1 : ℤ) := by
  rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
    (IsDiscreteValuationRing.maximalIdeal O).intValuation_singleton hπ.ne_zero hπ.maximalIdeal_eq]

private lemma le_exp_neg_one_iff_lt_one (γ : ℤᵐ⁰) : γ ≤ WithZero.exp (-1 : ℤ) ↔ γ < 1 := by
  induction γ using WithZero.expRecOn with
  | zero => simp
  | exp n => rw [← WithZero.exp_zero, WithZero.exp_le_exp, WithZero.exp_lt_exp]; omega

private lemma exp_one_le_iff_one_lt (γ : ℤᵐ⁰) : WithZero.exp (1 : ℤ) ≤ γ ↔ 1 < γ := by
  induction γ using WithZero.expRecOn with
  | zero => simp
  | exp n => rw [← WithZero.exp_zero, WithZero.exp_le_exp, WithZero.exp_lt_exp]; omega

/-- Entrywise valuation characterization of `dvrConjSubgroup O K hπ` over a DVR `O` with
fraction field `K`: `g ∈ d⁻¹ SL_2(O) d` if and only if `v(g₀₀) ≤ 1`, `v(g₀₁) ≤ v(π)⁻¹`,
`v(g₁₀) ≤ v(π)`, and `v(g₁₁) ≤ 1`. -/
theorem mem_dvrConjSubgroup_iff [IsDomain O] [IsDiscreteValuationRing O]
    {π : O} (hπ : π ≠ 0) {g : SpecialLinearGroup (Fin 2) K} :
    g ∈ dvrConjSubgroup O K hπ ↔
      (IsDiscreteValuationRing.maximalIdeal O).valuation K (g 0 0) ≤ 1 ∧
      (IsDiscreteValuationRing.maximalIdeal O).valuation K (g 0 1) ≤
        ((IsDiscreteValuationRing.maximalIdeal O).valuation K (algebraMap O K π))⁻¹ ∧
      (IsDiscreteValuationRing.maximalIdeal O).valuation K (g 1 0) ≤
        (IsDiscreteValuationRing.maximalIdeal O).valuation K (algebraMap O K π) ∧
      (IsDiscreteValuationRing.maximalIdeal O).valuation K (g 1 1) ≤ 1 := by
  let v := (IsDiscreteValuationRing.maximalIdeal O).valuation K
  let q := v (algebraMap O K π)
  have hπK : algebraMap O K π ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O K)).mpr hπ
  have hq0 : q ≠ 0 := (Valuation.ne_zero_iff v).mpr hπK
  have hqpos : 0 < q := pos_iff_ne_zero.mpr hq0
  have hqinv : 0 < q⁻¹ := inv_pos.mpr hqpos
  rw [mem_dvrConjSubgroup_iff_conjGL, mem_dvrIntegralSubgroup_iff, Fin.forall_fin_two]
  simp only [Fin.forall_fin_two, conjGL_uniformizerDiagGL_apply_zero_zero,
    conjGL_uniformizerDiagGL_apply_zero_one, conjGL_uniformizerDiagGL_apply_one_zero,
    conjGL_uniformizerDiagGL_apply_one_one, Valuation.map_mul, map_inv₀]
  have h01 : q * v (g 0 1) ≤ 1 ↔ v (g 0 1) ≤ q⁻¹ := by
    rw [← mul_le_mul_iff_right₀ hqinv, ← mul_assoc, inv_mul_cancel₀ hq0, one_mul, mul_one]
  have h10 : q⁻¹ * v (g 1 0) ≤ 1 ↔ v (g 1 0) ≤ q := by
    rw [← mul_le_mul_iff_right₀ hqpos, ← mul_assoc, mul_inv_cancel₀ hq0, one_mul, mul_one]
  rw [← and_assoc, ← and_assoc, ← and_assoc]
  change ((v (g 0 0) ≤ 1 ∧ q * v (g 0 1) ≤ 1) ∧ q⁻¹ * v (g 1 0) ≤ 1) ∧ v (g 1 1) ≤ 1 ↔
    ((v (g 0 0) ≤ 1 ∧ v (g 0 1) ≤ q⁻¹) ∧ v (g 1 0) ≤ q) ∧ v (g 1 1) ≤ 1
  rw [h01, h10]

/-- Exponential-order form of `mem_dvrConjSubgroup_iff` for a uniformizer `π` (`Irreducible π`):
`g ∈ SL_2(O)^d` if and only if `v(g₀₀) ≤ 1`, `v(g₀₁) ≤ exp(1)`, `v(g₁₀) ≤ exp(-1)`, and
`v(g₁₁) ≤ 1`. -/
theorem mem_dvrConjSubgroup_iff_exp [IsDomain O] [IsDiscreteValuationRing O]
    {π : O} (hπ : Irreducible π) {g : SpecialLinearGroup (Fin 2) K} :
    g ∈ dvrConjSubgroup O K hπ.ne_zero ↔
      (IsDiscreteValuationRing.maximalIdeal O).valuation K (g 0 0) ≤ 1 ∧
      (IsDiscreteValuationRing.maximalIdeal O).valuation K (g 0 1) ≤ WithZero.exp (1 : ℤ) ∧
      (IsDiscreteValuationRing.maximalIdeal O).valuation K (g 1 0) ≤ WithZero.exp (-1 : ℤ) ∧
      (IsDiscreteValuationRing.maximalIdeal O).valuation K (g 1 1) ≤ 1 := by
  rw [mem_dvrConjSubgroup_iff hπ.ne_zero, valuation_uniformizer_eq_exp_neg_one hπ,
    WithZero.inv_exp, neg_neg]

/-- Entrywise `O`-lift characterization of `dvrConjSubgroup O K hπ`. -/
theorem mem_dvrConjSubgroup_iff_exists [IsDomain O] [IsDiscreteValuationRing O]
    {π : O} (hπ : π ≠ 0) {g : SpecialLinearGroup (Fin 2) K} :
    g ∈ dvrConjSubgroup O K hπ ↔
      ∃ a b c d : O, g 0 0 = algebraMap O K a ∧
        g 0 1 = (algebraMap O K π)⁻¹ * algebraMap O K b ∧
        g 1 0 = algebraMap O K π * algebraMap O K c ∧ g 1 1 = algebraMap O K d := by
  have hπK : algebraMap O K π ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O K)).mpr hπ
  constructor
  · intro hg
    rw [mem_dvrConjSubgroup_iff_conjGL, mem_dvrIntegralSubgroup_iff] at hg
    obtain ⟨a, ha⟩ := IsDiscreteValuationRing.exists_lift_of_le_one
      (by simpa only [conjGL_uniformizerDiagGL_apply_zero_zero] using hg 0 0)
    obtain ⟨b, hb⟩ := IsDiscreteValuationRing.exists_lift_of_le_one
      (by simpa only [conjGL_uniformizerDiagGL_apply_zero_one] using hg 0 1)
    obtain ⟨c, hc⟩ := IsDiscreteValuationRing.exists_lift_of_le_one
      (by simpa only [conjGL_uniformizerDiagGL_apply_one_zero] using hg 1 0)
    obtain ⟨d, hd⟩ := IsDiscreteValuationRing.exists_lift_of_le_one
      (by simpa only [conjGL_uniformizerDiagGL_apply_one_one] using hg 1 1)
    refine ⟨a, b, c, d, ha.symm, ?_, ?_, hd.symm⟩
    · calc g 0 1 = (algebraMap O K π)⁻¹ * (algebraMap O K π * g 0 1) := by
            rw [← mul_assoc, inv_mul_cancel₀ hπK, one_mul]
        _ = (algebraMap O K π)⁻¹ * algebraMap O K b := by rw [hb]
    · calc g 1 0 = algebraMap O K π * ((algebraMap O K π)⁻¹ * g 1 0) := by
            rw [← mul_assoc, mul_inv_cancel₀ hπK, one_mul]
        _ = algebraMap O K π * algebraMap O K c := by rw [hc]
  · rintro ⟨a, b, c, d, h00, h01, h10, h11⟩
    rw [mem_dvrConjSubgroup_iff_conjGL, mem_dvrIntegralSubgroup_iff]
    intro i j; fin_cases i <;> fin_cases j
    · simp [h00, IsDedekindDomain.HeightOneSpectrum.valuation_le_one]
    · simp [h01, hπK, IsDedekindDomain.HeightOneSpectrum.valuation_le_one]
    · simp [h10, hπK, IsDedekindDomain.HeightOneSpectrum.valuation_le_one]
    · simp [h11, IsDedekindDomain.HeightOneSpectrum.valuation_le_one]

/-- Valuation characterization of the Iwahori intersection `SL_2(O) ⊓ SL_2(O)^d` for a
uniformizer `π : O`: `g ∈ SL_2(O) ⊓ SL_2(O)^d` if and only if `v(g₀₀) ≤ 1`, `v(g₀₁) ≤ 1`,
`v(g₁₀) ≤ v(π)`, and `v(g₁₁) ≤ 1`. -/
theorem mem_dvrIntegral_inf_dvrConj_iff [IsDomain O] [IsDiscreteValuationRing O]
    {π : O} (hπ : Irreducible π) {g : SpecialLinearGroup (Fin 2) K} :
    g ∈ dvrIntegralSubgroup O K ⊓ dvrConjSubgroup O K hπ.ne_zero ↔
      (IsDiscreteValuationRing.maximalIdeal O).valuation K (g 0 0) ≤ 1 ∧
      (IsDiscreteValuationRing.maximalIdeal O).valuation K (g 0 1) ≤ 1 ∧
      (IsDiscreteValuationRing.maximalIdeal O).valuation K (g 1 0) ≤
        (IsDiscreteValuationRing.maximalIdeal O).valuation K (algebraMap O K π) ∧
      (IsDiscreteValuationRing.maximalIdeal O).valuation K (g 1 1) ≤ 1 := by
  let v := (IsDiscreteValuationRing.maximalIdeal O).valuation K
  rw [Subgroup.mem_inf, mem_dvrIntegralSubgroup_iff, mem_dvrConjSubgroup_iff hπ.ne_zero]
  have hexp : v (algebraMap O K π) = WithZero.exp (-1 : ℤ) :=
    valuation_uniformizer_eq_exp_neg_one hπ
  constructor
  · rintro ⟨hg0, hg1⟩; exact ⟨hg0 0 0, hg0 0 1, hg1.2.2.1, hg0 1 1⟩
  · rintro ⟨h00, h01, h10, h11⟩
    have h10_le1 : v (g 1 0) ≤ 1 :=
      le_trans h10 (by rw [hexp]; exact WithZero.exp_le_one_iff.mpr (by omega))
    have h01_leinv : v (g 0 1) ≤ (v (algebraMap O K π))⁻¹ := le_trans h01 (by
      rw [hexp, WithZero.inv_exp, neg_neg]; exact WithZero.one_le_exp_iff.mpr (by omega))
    refine ⟨fun i j ↦ ?_, h00, h01_leinv, h10, h11⟩; fin_cases i <;> fin_cases j <;> assumption

/-- Strict-valuation characterization of the Iwahori intersection `SL_2(O) ⊓ SL_2(O)^d`:
`g ∈ SL_2(O) ⊓ SL_2(O)^d` if and only if `v(g₀₀) ≤ 1`, `v(g₀₁) ≤ 1`, `v(g₁₀) < 1`, and
`v(g₁₁) ≤ 1`. -/
theorem mem_dvrIntegral_inf_dvrConj_iff_lt_one [IsDomain O] [IsDiscreteValuationRing O]
    {π : O} (hπ : Irreducible π) {g : SpecialLinearGroup (Fin 2) K} :
    g ∈ dvrIntegralSubgroup O K ⊓ dvrConjSubgroup O K hπ.ne_zero ↔
      (IsDiscreteValuationRing.maximalIdeal O).valuation K (g 0 0) ≤ 1 ∧
      (IsDiscreteValuationRing.maximalIdeal O).valuation K (g 0 1) ≤ 1 ∧
      (IsDiscreteValuationRing.maximalIdeal O).valuation K (g 1 0) < 1 ∧
      (IsDiscreteValuationRing.maximalIdeal O).valuation K (g 1 1) ≤ 1 := by
  rw [mem_dvrIntegral_inf_dvrConj_iff hπ, valuation_uniformizer_eq_exp_neg_one hπ,
    le_exp_neg_one_iff_lt_one]

/-- Maximal-ideal congruence characterization of the Iwahori intersection
`SL_2(O) ⊓ SL_2(O)^d`: `g ∈ SL_2(O) ⊓ SL_2(O)^d` if and only if `g` lifts to an element
`g₀ ∈ SL_2(O)` whose `(1, 0)`-entry lies in `IsLocalRing.maximalIdeal O`. -/
theorem mem_dvrIntegral_inf_dvrConj_iff_mem_maximalIdeal [IsDomain O] [IsDiscreteValuationRing O]
    {π : O} (hπ : Irreducible π) {g : SpecialLinearGroup (Fin 2) K} :
    g ∈ dvrIntegralSubgroup O K ⊓ dvrConjSubgroup O K hπ.ne_zero ↔
      ∃ g₀ : SpecialLinearGroup (Fin 2) O,
        map (algebraMap O K) g₀ = g ∧ g₀ 1 0 ∈ IsLocalRing.maximalIdeal O := by
  constructor
  · intro hg
    obtain ⟨g₀, rfl⟩ := hg.1
    rw [mem_dvrIntegral_inf_dvrConj_iff_lt_one hπ] at hg
    exact ⟨g₀, rfl,
      (TauCeti.IsDiscreteValuationRing.valuation_algebraMap_lt_one_iff_mem K (g₀ 1 0)).mp
        hg.2.2.1⟩
  · rintro ⟨g₀, rfl, hm⟩
    rw [mem_dvrIntegral_inf_dvrConj_iff_lt_one hπ]
    refine ⟨IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ (g₀ 0 0),
      IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ (g₀ 0 1),
      (TauCeti.IsDiscreteValuationRing.valuation_algebraMap_lt_one_iff_mem K (g₀ 1 0)).mpr hm,
      IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ (g₀ 1 1)⟩

/-- Divisibility congruence characterization of the Iwahori intersection `SL_2(O) ⊓ SL_2(O)^d`:
`g ∈ SL_2(O) ⊓ SL_2(O)^d` if and only if `g` lifts to an element `g₀ ∈ SL_2(O)` with
`π ∣ g₀ 1 0`. -/
theorem mem_dvrIntegral_inf_dvrConj_iff_dvd [IsDomain O] [IsDiscreteValuationRing O]
    {π : O} (hπ : Irreducible π) {g : SpecialLinearGroup (Fin 2) K} :
    g ∈ dvrIntegralSubgroup O K ⊓ dvrConjSubgroup O K hπ.ne_zero ↔
      ∃ g₀ : SpecialLinearGroup (Fin 2) O, map (algebraMap O K) g₀ = g ∧ π ∣ g₀ 1 0 := by
  rw [mem_dvrIntegral_inf_dvrConj_iff_mem_maximalIdeal hπ]
  simp_rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton]

end ConjugatedSubgroup

section ElementaryBoundAndGeneration

private lemma diagGL_finCases_unit_inv {R : Type*} [CommRing R] (u : Rˣ) :
    (GeneralLinearGroup.diagonal (Fin.cases u (fun _ : Fin 1 ↦ (1 : Rˣ))))⁻¹ =
      GeneralLinearGroup.diagonal (Fin.cases u⁻¹ (fun _ : Fin 1 ↦ (1 : Rˣ))) := by
  rw [← map_inv]; congr 1; funext i; refine Fin.cases ?_ (fun _ ↦ ?_) i <;> rfl

private lemma even_pow_mul_mem_of_isLocalizationAway
    {B R : Type*} [CommRing B] [CommRing R] [Algebra B R] (π : B) [IsLocalization.Away π R]
    (r : R) : ∃ (n : ℕ) (b : B), algebraMap B R (π ^ (2 * n)) * r = algebraMap B R b := by
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj π r
  refine ⟨n, a * π ^ n, ?_⟩
  rw [map_mul, two_mul, pow_add, map_mul, map_pow]
  calc algebraMap B R π ^ n * algebraMap B R π ^ n * r
      = (r * algebraMap B R π ^ n) * algebraMap B R π ^ n := by ring
    _ = algebraMap B R a * algebraMap B R π ^ n := by rw [ha]

/-- Abramenko's elementary bound at `E_2`-level over arbitrary commutative rings: if `ι : B →+* R`,
`π : B` maps to a unit `u : Rˣ`, and every `r : R` satisfies `ι (π ^ (2 * n)) * r = ι b` for some
`n : ℕ` and `b : B`, then `elementaryGroup (Fin 2) R` is contained in the join of the images of
`elementaryGroup (Fin 2) B` and its conjugate by `diag(u, 1)⁻¹`. -/
theorem elementaryGroup_le_sup_conjGL_elementaryGroup
    {B R : Type*} [CommRing B] [CommRing R] (ι : B →+* R) (π : B) (u : Rˣ)
    (hu : (u : R) = ι π)
    (hsurj : ∀ r : R, ∃ (n : ℕ) (b : B), ι (π ^ (2 * n)) * r = ι b) :
    elementaryGroup (Fin 2) R ≤
      (elementaryGroup (Fin 2) B).map (map ι) ⊔
        ((elementaryGroup (Fin 2) B).map (map ι)).map
          (conjGL (GeneralLinearGroup.diagonal
            (Fin.cases u (fun _ : Fin 1 ↦ (1 : Rˣ))))⁻¹).toMonoidHom := by
  let E₀ : Subgroup (SpecialLinearGroup (Fin 2) R) := (elementaryGroup (Fin 2) B).map (map ι)
  let d : GL (Fin 2) R := GeneralLinearGroup.diagonal (Fin.cases u (fun _ : Fin 1 ↦ (1 : Rˣ)))
  let S : Subgroup (SpecialLinearGroup (Fin 2) R) := E₀ ⊔ E₀.map (conjGL d⁻¹).toMonoidHom
  have hmem_E₀ {i j : Fin 2} (hij : i ≠ j) (b : B) : transvection hij (ι b) ∈ E₀ := by
    rw [← map_transvection ι hij b]
    exact Subgroup.mem_map_of_mem _ (transvection_mem_elementaryGroup hij b)
  have h01_uinv : transvection (zero_ne_one : (0 : Fin 2) ≠ 1) ((u⁻¹ : Rˣ) : R) ∈
      E₀.map (conjGL d⁻¹).toMonoidHom := by
    have heq : conjGL d⁻¹ (map ι (transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (1 : B))) =
        transvection (zero_ne_one : (0 : Fin 2) ≠ 1) ((u⁻¹ : Rˣ) : R) := by
      rw [map_transvection, map_one]
      simpa only [d, diagGL_finCases_unit_inv, mul_one] using
        conjGL_transvection_zero_one_diag u⁻¹ (1 : R)
    rw [← heq]
    exact Subgroup.mem_map_of_mem _
      (Subgroup.mem_map_of_mem _ (transvection_mem_elementaryGroup zero_ne_one (1 : B)))
  have hdiag : diag2nUnit (zero_ne_one : (0 : Fin 2) ≠ 1) u⁻¹ ∈ S := by
    change diag2nUnit (zero_ne_one : (0 : Fin 2) ≠ 1) u⁻¹ ∈ E₀ ⊔ E₀.map (conjGL d⁻¹).toMonoidHom
    rw [diag2nUnit_inv_eq_transvection_word zero_ne_one u]
    have h10_negu : transvection (one_ne_zero : (1 : Fin 2) ≠ 0) (-(u : R)) ∈ E₀ := by
      rw [show -(u : R) = ι (-π) by rw [hu, map_neg]]; exact hmem_E₀ one_ne_zero (-π)
    have h01_neg1 : transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (-1 : R) ∈ E₀ := by
      rw [show (-1 : R) = ι (-1 : B) by simp]; exact hmem_E₀ zero_ne_one (-1)
    have h10_1 : transvection (one_ne_zero : (1 : Fin 2) ≠ 0) (1 : R) ∈ E₀ := by
      rw [show (1 : R) = ι (1 : B) by simp]; exact hmem_E₀ one_ne_zero 1
    exact mul_mem
      (mul_mem (mul_mem (Subgroup.mem_sup_right h01_uinv) (Subgroup.mem_sup_left h10_negu))
        (Subgroup.mem_sup_right h01_uinv))
      (mul_mem (mul_mem (Subgroup.mem_sup_left h01_neg1) (Subgroup.mem_sup_left h10_1))
        (Subgroup.mem_sup_left h01_neg1))
  refine elementaryGroup_le_iff.mpr fun i j hij r ↦ ?_
  obtain ⟨n, b, hb⟩ := hsurj r
  have hu2n : ((u ^ (2 * n) : Rˣ) : R) * r = ι b := by simpa [hu, map_pow] using hb
  have hr : r = (((u ^ (2 * (n : ℤ)))⁻¹ : Rˣ) : R) * ι b := by
    have hcast : ((u ^ (2 * (n : ℤ)) : Rˣ) : R) = ((u ^ (2 * n) : Rˣ) : R) := by norm_cast
    calc r = (((u ^ (2 * (n : ℤ)))⁻¹ : Rˣ) : R) * (((u ^ (2 * n) : Rˣ) : R) * r) := by
          rw [← hcast, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      _ = (((u ^ (2 * (n : ℤ)))⁻¹ : Rˣ) : R) * ι b := by rw [hu2n]
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · have hconj : transvection (zero_ne_one : (0 : Fin 2) ≠ 1) r =
        (diag2nUnit (zero_ne_one : (0 : Fin 2) ≠ 1) u⁻¹ ^ (n : ℤ)) *
          transvection zero_ne_one (ι b) *
          (diag2nUnit (zero_ne_one : (0 : Fin 2) ≠ 1) u⁻¹ ^ (n : ℤ))⁻¹ := by
      rw [diag2nUnit_inv_zpow_conj_transvection_same zero_ne_one u (n : ℤ) (ι b), ← hr]
    rw [hconj]
    exact mul_mem (mul_mem (zpow_mem hdiag _) (Subgroup.mem_sup_left (hmem_E₀ zero_ne_one b)))
      (inv_mem (zpow_mem hdiag _))
  · have hconj : transvection (one_ne_zero : (1 : Fin 2) ≠ 0) r =
        (diag2nUnit (zero_ne_one : (0 : Fin 2) ≠ 1) u⁻¹ ^ (-(n : ℤ))) *
          transvection one_ne_zero (ι b) *
          (diag2nUnit (zero_ne_one : (0 : Fin 2) ≠ 1) u⁻¹ ^ (-(n : ℤ)))⁻¹ := by
      rw [diag2nUnit_inv_zpow_conj_transvection_symm zero_ne_one u (-(n : ℤ)) (ι b)]
      rw [show u ^ (2 * (-(n : ℤ))) = (u ^ (2 * (n : ℤ)))⁻¹ by group, ← hr]
    rw [hconj]
    exact mul_mem (mul_mem (zpow_mem hdiag _) (Subgroup.mem_sup_left (hmem_E₀ one_ne_zero b)))
      (inv_mem (zpow_mem hdiag _))
  · exact absurd rfl hij

/-- Abramenko's elementary bound over arbitrary commutative rings: if `ι : B →+* R`, `π : B` maps
to a unit `u : Rˣ`, and every `r : R` satisfies `ι (π ^ (2 * n)) * r = ι b` for some `n : ℕ` and
`b : B`, then `elementaryGroup (Fin 2) R` lies in `(map ι).range ⊔ ((map ι).range)^d` where
`d = diag(u, 1)`. -/
theorem elementaryGroup_le_sup_conjGL_of_even_pow_mul_mem
    {B R : Type*} [CommRing B] [CommRing R] (ι : B →+* R) (π : B) (u : Rˣ)
    (hu : (u : R) = ι π)
    (hsurj : ∀ r : R, ∃ (n : ℕ) (b : B), ι (π ^ (2 * n)) * r = ι b) :
    elementaryGroup (Fin 2) R ≤
      (map ι).range ⊔
        ((map ι).range).map
          (conjGL (GeneralLinearGroup.diagonal
            (Fin.cases u (fun _ : Fin 1 ↦ (1 : Rˣ))))⁻¹).toMonoidHom := by
  have hle : (elementaryGroup (Fin 2) B).map (map ι) ≤ (map ι).range := Subgroup.map_le_range _ _
  exact le_trans (elementaryGroup_le_sup_conjGL_elementaryGroup ι π u hu hsurj)
    (sup_le_sup hle (Subgroup.map_mono hle))

/-- Abramenko's elementary bound for localizations away from an element `π : B`:
`elementaryGroup (Fin 2) R ≤ SL_2(B) ⊔ SL_2(B)^d` inside `SL_2(R)` where `d = diag(π, 1)`. -/
theorem elementaryGroup_localizationAway_le_sup
    {B R : Type*} [CommRing B] [CommRing R] [Algebra B R] (π : B) [IsLocalization.Away π R] :
    elementaryGroup (Fin 2) R ≤
      (map (algebraMap B R)).range ⊔
        ((map (algebraMap B R)).range).map
          (conjGL (GeneralLinearGroup.diagonal
            (Fin.cases (IsLocalization.Away.algebraMap_isUnit π).unit
              (fun _ : Fin 1 ↦ (1 : Rˣ))))⁻¹).toMonoidHom :=
  elementaryGroup_le_sup_conjGL_of_even_pow_mul_mem (algebraMap B R) π
    (IsLocalization.Away.algebraMap_isUnit π).unit (IsUnit.unit_spec _)
    (even_pow_mul_mem_of_isLocalizationAway π)

/-- Pushforward of Abramenko's elementary bound along an arbitrary ring homomorphism
`ψ : R →+* K`. -/
theorem map_elementaryGroup_le_sup_conjGL_of_even_pow_mul_mem
    {B R K : Type*} [CommRing B] [CommRing R] [CommRing K]
    (ι : B →+* R) (ψ : R →+* K) (π : B) (u : Rˣ)
    (hu : (u : R) = ι π)
    (hsurj : ∀ r : R, ∃ (n : ℕ) (b : B), ι (π ^ (2 * n)) * r = ι b) :
    (elementaryGroup (Fin 2) R).map (map ψ) ≤
      (map (ψ.comp ι)).range ⊔
        ((map (ψ.comp ι)).range).map
          (conjGL (GeneralLinearGroup.diagonal (Fin.cases (Units.map ψ u)
            (fun _ : Fin 1 ↦ (1 : Kˣ))))⁻¹).toMonoidHom := by
  let dR : GL (Fin 2) R := GeneralLinearGroup.diagonal (Fin.cases u (fun _ : Fin 1 ↦ (1 : Rˣ)))
  let dK : GL (Fin 2) K := GeneralLinearGroup.diagonal
    (Fin.cases (Units.map ψ u) (fun _ : Fin 1 ↦ (1 : Kˣ)))
  have hmap_d : Matrix.GeneralLinearGroup.map ψ dR = dK := by
    apply Units.ext; ext i j
    refine Fin.cases ?_ (fun _ ↦ ?_) i <;> refine Fin.cases ?_ (fun _ ↦ ?_) j <;>
      simp [dR, dK, GeneralLinearGroup.coe_diagonal_apply_apply]
  have hcomp :
      (map ψ : SpecialLinearGroup (Fin 2) R →* SpecialLinearGroup (Fin 2) K).comp (map ι) =
        map (ψ.comp ι) := MonoidHom.ext fun g ↦ Subtype.ext <| by ext i j; rfl
  have hpush := Subgroup.map_mono (f := (map ψ :
      SpecialLinearGroup (Fin 2) R →* SpecialLinearGroup (Fin 2) K))
    (elementaryGroup_le_sup_conjGL_of_even_pow_mul_mem ι π u hu hsurj)
  rw [Subgroup.map_sup, MonoidHom.map_range, hcomp] at hpush
  refine le_trans hpush (sup_le le_sup_left ?_)
  rintro _ ⟨_, ⟨_, ⟨g, rfl⟩, rfl⟩, rfl⟩
  refine Subgroup.mem_sup_right ⟨map (ψ.comp ι) g, ⟨g, rfl⟩, ?_⟩
  change conjGL dK⁻¹ (map (ψ.comp ι) g) = map ψ (conjGL dR⁻¹ (map ι g))
  rw [conjGL_map, Matrix.GeneralLinearGroup.map_inv, hmap_d, ← hcomp, MonoidHom.comp_apply]

/-- Image in `SL_2(K)` of `elementaryGroup (Fin 2) R` when `R` is a localization of a subring
`B ↪ O` away from `π : B` and `O` has fraction field `K`: `E_2(R)` embeds into
`SL_2(O) ⊔ SL_2(O)^d`. -/
theorem map_elementaryGroup_localizationAway_le_dvr_sup
    {B O R K : Type*} [CommRing B] [CommRing O] [CommRing R] [Field K]
    [Algebra B R] [Algebra O K] [IsFractionRing O K]
    (φ : B →+* O) (ψ : R →+* K) (hcomm : ψ.comp (algebraMap B R) = (algebraMap O K).comp φ)
    {π : B} (hφπ : φ π ≠ 0) [IsLocalization.Away π R] :
    (elementaryGroup (Fin 2) R).map (map ψ) ≤
      dvrIntegralSubgroup O K ⊔ dvrConjSubgroup O K hφπ := by
  let u : Rˣ := (IsLocalization.Away.algebraMap_isUnit π).unit
  have hpush := map_elementaryGroup_le_sup_conjGL_of_even_pow_mul_mem
    (algebraMap B R) ψ π u (IsUnit.unit_spec _) (even_pow_mul_mem_of_isLocalizationAway π)
  have hrange : (map (ψ.comp (algebraMap B R))).range ≤ dvrIntegralSubgroup O K := by
    rw [hcomm]
    have hcomp : (map ((algebraMap O K).comp φ) :
        SpecialLinearGroup (Fin 2) B →* SpecialLinearGroup (Fin 2) K) =
        (map (algebraMap O K)).comp (map φ) := MonoidHom.ext fun g ↦ Subtype.ext <| by ext i j; rfl
    rw [hcomp, MonoidHom.range_comp]; exact Subgroup.map_le_range _ _
  have huK : Units.map ψ u = Units.mk0 (algebraMap O K (φ π))
      ((map_ne_zero_iff _ (IsFractionRing.injective O K)).mpr hφπ) := by
    apply Units.ext; change ψ (u : R) = algebraMap O K (φ π)
    rw [IsUnit.unit_spec]; exact DFunLike.congr_fun hcomm π
  have hd : GeneralLinearGroup.diagonal (Fin.cases (Units.map ψ u) (fun _ : Fin 1 ↦ (1 : Kˣ))) =
      uniformizerDiagGL K hφπ := by rw [uniformizerDiagGL_def, huK]
  rw [hd] at hpush
  exact le_trans hpush (sup_le_sup hrange (Subgroup.map_mono hrange))

/-- Specialization of `map_elementaryGroup_localizationAway_le_dvr_sup` when `B = O` is a subring
of `K` (`[IsFractionRing O K]`) and `R` is the localization of `O` away from `π : O`. -/
theorem elementaryGroup_le_sup_conj_diag
    {O R K : Type*} [CommRing O] [CommRing R] [Field K]
    [Algebra O R] [Algebra O K] [IsFractionRing O K] [Algebra R K] [IsScalarTower O R K]
    {π : O} (hπ : π ≠ 0) [IsLocalization.Away π R] :
    (elementaryGroup (Fin 2) R).map (map (algebraMap R K)) ≤
      dvrIntegralSubgroup O K ⊔ dvrConjSubgroup O K hπ :=
  map_elementaryGroup_localizationAway_le_dvr_sup (RingHom.id O) (algebraMap R K)
    (by ext x; simp [IsScalarTower.algebraMap_apply O R K]) hπ

/-- Over the fraction field `K` of a discrete valuation ring `O` with uniformizer `π : O`, the
integral subgroup `SL_2(O)` and its conjugate `SL_2(O)^d` (`d = diag(π, 1)`) generate `SL_2(K)`. -/
theorem dvrIntegralSubgroup_sup_dvrConjSubgroup_eq_top
    {O K : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Field K] [Algebra O K] [IsFractionRing O K] {π : O} (hπ : Irreducible π) :
    dvrIntegralSubgroup O K ⊔ dvrConjSubgroup O K hπ.ne_zero = ⊤ := by
  have : IsLocalization.Away π K := hπ.isLocalizationAway_fractionRing
  have hle := elementaryGroup_le_sup_conj_diag (O := O) (R := K) (K := K) hπ.ne_zero
  have hid : (map (algebraMap K K) :
      SpecialLinearGroup (Fin 2) K →* SpecialLinearGroup (Fin 2) K) = MonoidHom.id _ :=
    MonoidHom.ext fun g ↦ Subtype.ext <| by ext i j; rfl
  rw [elementaryGroup_eq_top_of_field, hid, Subgroup.map_id] at hle
  exact top_unique hle

end ElementaryBoundAndGeneration

section SerreAmalgam

universe u

private abbrev serreCarrier (O : Type*) (K : Type u) [CommRing O] [Field K] [Algebra O K]
    [IsFractionRing O K] {π : O} (hπ : Irreducible π) (c : Bool) : Type u :=
  Bool.rec (motive := fun _ ↦ Type u)
    ↥(dvrIntegralSubgroup O K) ↥(dvrConjSubgroup O K hπ.ne_zero) c

private abbrev serreSpan (O : Type*) (K : Type u) [CommRing O] [Field K] [Algebra O K]
    [IsFractionRing O K] {π : O} (hπ : Irreducible π) :
    ∀ c : Bool, ↥(dvrIntegralSubgroup O K ⊓ dvrConjSubgroup O K hπ.ne_zero) →*
      serreCarrier O K hπ c :=
  Bool.rec (motive := fun c ↦ _ →* serreCarrier O K hπ c)
    (Subgroup.inclusion inf_le_left) (Subgroup.inclusion inf_le_right)

private abbrev serreCocone (O : Type*) (K : Type u) [CommRing O] [Field K] [Algebra O K]
    [IsFractionRing O K] {π : O} (hπ : Irreducible π) :
    ∀ c : Bool, serreCarrier O K hπ c →* SpecialLinearGroup (Fin 2) K :=
  Bool.rec (motive := fun c ↦ serreCarrier O K hπ c →* SpecialLinearGroup (Fin 2) K)
    (dvrIntegralSubgroup O K).subtype (dvrConjSubgroup O K hπ.ne_zero).subtype

private abbrev serreToSL {O : Type*} {K : Type u} [CommRing O] [Field K] [Algebra O K]
    [IsFractionRing O K] {π : O} (hπ : Irreducible π) (c : Bool)
    (g : serreCarrier O K hπ c) : SpecialLinearGroup (Fin 2) K :=
  serreCocone O K hπ c g

section PingPong

private lemma sl2_smul_zero {K : Type*} [Field K]
    (g : SpecialLinearGroup (Fin 2) K) (x : Fin 2 → K) :
    (g • x) 0 = g 0 0 * x 0 + g 0 1 * x 1 := by
  simp [Matrix.SpecialLinearGroup.smul_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma sl2_smul_one {K : Type*} [Field K]
    (g : SpecialLinearGroup (Fin 2) K) (x : Fin 2 → K) :
    (g • x) 1 = g 1 0 * x 0 + g 1 1 * x 1 := by
  simp [Matrix.SpecialLinearGroup.smul_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma sl2_smul_ne_zero {K : Type*} [Field K]
    (g : SpecialLinearGroup (Fin 2) K) {x : Fin 2 → K} (hx : x ≠ 0) : g • x ≠ 0 := fun h ↦ hx <| by
  calc x = g⁻¹ • (g • x) := (inv_smul_smul g x).symm
    _ = g⁻¹ • 0 := by rw [h]
    _ = 0 := smul_zero g⁻¹

private lemma val_mul_le_of_le_one {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰)
    {a b : K} (ha : v a ≤ 1) : v (a * b) ≤ v b := by
  rw [map_mul]; simpa using mul_le_mul_of_nonneg_right ha zero_le

private lemma val_mul_lt_of_lt_one {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰)
    {a b : K} (ha : v a < 1) (hb : 0 < v b) : v (a * b) < v b := by
  rw [map_mul]; simpa using mul_lt_mul_of_pos_right ha hb

variable (O : Type*) (K : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field K] [Algebra O K] [IsFractionRing O K]

private def pingSet₀ : Set (Fin 2 → K) :=
  {x | (IsDiscreteValuationRing.maximalIdeal O).valuation K (x 1) <
    (IsDiscreteValuationRing.maximalIdeal O).valuation K (x 0)}

private def pingSet₁ : Set (Fin 2 → K) :=
  {x | x ≠ 0 ∧ (IsDiscreteValuationRing.maximalIdeal O).valuation K (x 0) ≤
    (IsDiscreteValuationRing.maximalIdeal O).valuation K (x 1)}

private def pingSet (c : Bool) : Set (Fin 2 → K) :=
  Bool.rec (pingSet₀ O K) (pingSet₁ O K) c

private lemma disjoint_pingSet_not (c : Bool) :
    Disjoint (pingSet O K c) (pingSet O K (!c)) := by
  have h01 : Disjoint (pingSet₀ O K) (pingSet₁ O K) :=
    Set.disjoint_left.mpr fun _ hx0 hx1 ↦ not_le_of_gt hx0 hx1.2
  cases c <;> [exact h01; exact h01.symm]

private lemma pingSet_nonempty (c : Bool) : (pingSet O K c).Nonempty := by
  cases c
  · exact ⟨fun i ↦ if i = 0 then (1 : K) else 0, by simp [pingSet, pingSet₀]⟩
  · refine ⟨fun i ↦ if i = 0 then (0 : K) else 1, fun h ↦ ?_, by simp⟩
    have h1 := congrFun h 1; simp at h1

variable {O K}

private lemma pingSet₁_snd_ne_zero {x : Fin 2 → K} (hx : x ∈ pingSet₁ O K) : x 1 ≠ 0 := by
  intro hx1; apply hx.1; ext i; fin_cases i
  · have hle := hx.2; rw [hx1, map_zero] at hle
    exact (Valuation.zero_iff _).mp (le_antisymm hle zero_le)
  · exact hx1

private lemma valuation_diag_eq_one_of_mem_inf {π : O} (hπ : Irreducible π)
    {u : SpecialLinearGroup (Fin 2) K}
    (hu : u ∈ dvrIntegralSubgroup O K ⊓ dvrConjSubgroup O K hπ.ne_zero) :
    (IsDiscreteValuationRing.maximalIdeal O).valuation K (u 0 0) = 1 ∧
      (IsDiscreteValuationRing.maximalIdeal O).valuation K (u 1 1) = 1 := by
  let v := (IsDiscreteValuationRing.maximalIdeal O).valuation K
  rw [mem_dvrIntegral_inf_dvrConj_iff_lt_one hπ] at hu
  rcases hu with ⟨hu00, hu01, hu10, hu11⟩
  have hdet : u 0 0 * u 1 1 - u 0 1 * u 1 0 = 1 := by
    have h := u.det_coe; rwa [Matrix.det_fin_two] at h
  have hv_off : v (u 0 1 * u 1 0) < 1 := lt_of_le_of_lt (val_mul_le_of_le_one v hu01) hu10
  have hv_diag : v (u 0 0 * u 1 1) = 1 := by
    by_contra hne
    have hlt : v (u 0 0 * u 1 1) < 1 :=
      lt_of_le_of_ne (by rw [map_mul]; exact mul_le_one hu00 hu11) hne
    have h1 : v 1 < 1 := by
      calc v 1 = v (u 0 0 * u 1 1 - u 0 1 * u 1 0) := by rw [hdet]
        _ ≤ max (v (u 0 0 * u 1 1)) (v (u 0 1 * u 1 0)) := v.map_sub _ _
        _ < 1 := max_lt hlt hv_off
    exact lt_irrefl (1 : ℤᵐ⁰) (by simp at h1)
  rw [map_mul] at hv_diag
  refine ⟨le_antisymm hu00 ?_, le_antisymm hu11 ?_⟩
  · calc (1 : ℤᵐ⁰) = v (u 0 0) * v (u 1 1) := hv_diag.symm
      _ ≤ v (u 0 0) * 1 := mul_le_mul_of_nonneg_left hu11 zero_le
      _ = v (u 0 0) := mul_one _
  · calc (1 : ℤᵐ⁰) = v (u 0 0) * v (u 1 1) := hv_diag.symm
      _ ≤ 1 * v (u 1 1) := mul_le_mul_of_nonneg_right hu00 zero_le
      _ = v (u 1 1) := one_mul _

private lemma smul_mem_pingSet_of_mem_inf {π : O} (hπ : Irreducible π)
    {u : SpecialLinearGroup (Fin 2) K}
    (hu : u ∈ dvrIntegralSubgroup O K ⊓ dvrConjSubgroup O K hπ.ne_zero)
    (c : Bool) {x : Fin 2 → K} (hx : x ∈ pingSet O K c) : u • x ∈ pingSet O K c := by
  let v := (IsDiscreteValuationRing.maximalIdeal O).valuation K
  have h0_pres : ∀ {y : Fin 2 → K} (_ : y ∈ pingSet₀ O K)
      {w : SpecialLinearGroup (Fin 2) K}
      (_ : w ∈ dvrIntegralSubgroup O K ⊓ dvrConjSubgroup O K hπ.ne_zero),
      w • y ∈ pingSet₀ O K := by
    intro y hy w hw
    obtain ⟨hw00, hw11⟩ := valuation_diag_eq_one_of_mem_inf hπ hw
    rw [mem_dvrIntegral_inf_dvrConj_iff_lt_one hπ] at hw
    rcases hw with ⟨_, hw01, hw10, _⟩
    have hy0_pos : 0 < v (y 0) := lt_of_le_of_lt zero_le hy
    have h00 : v (w 0 0 * y 0) = v (y 0) := by rw [map_mul, hw00, one_mul]
    have h01 : v (w 0 1 * y 1) < v (w 0 0 * y 0) :=
      h00 ▸ lt_of_le_of_lt (val_mul_le_of_le_one v hw01) hy
    have hwy0 : v ((w • y) 0) = v (y 0) := by rw [sl2_smul_zero, v.map_add_eq_of_lt_left h01, h00]
    have h10 : v (w 1 0 * y 0) < v (y 0) := val_mul_lt_of_lt_one v hw10 hy0_pos
    have h11 : v (w 1 1 * y 1) < v (y 0) := by rw [map_mul, hw11, one_mul]; exact hy
    change v ((w • y) 1) < v ((w • y) 0)
    rw [hwy0, sl2_smul_one]; exact lt_of_le_of_lt (v.map_add _ _) (max_lt h10 h11)
  cases c
  · exact h0_pres hx hu
  · refine ⟨sl2_smul_ne_zero u hx.1, ?_⟩
    by_contra hlt; rw [not_le] at hlt
    exact not_le_of_gt (by simpa only [inv_smul_smul] using h0_pres hlt (inv_mem hu) :
      x ∈ pingSet₀ O K) hx.2

private lemma smul_mem_pingSet₁_of_mem_diff {π : O} (hπ : Irreducible π)
    {g : SpecialLinearGroup (Fin 2) K} (hg0 : g ∈ dvrIntegralSubgroup O K)
    (hgU : g ∉ dvrIntegralSubgroup O K ⊓ dvrConjSubgroup O K hπ.ne_zero)
    {x : Fin 2 → K} (hx : x ∈ pingSet₀ O K) : g • x ∈ pingSet₁ O K := by
  let v := (IsDiscreteValuationRing.maximalIdeal O).valuation K
  have hg0' := mem_dvrIntegralSubgroup_iff.mp hg0
  have hg10_eq1 : v (g 1 0) = 1 := by
    by_contra hne
    exact hgU ((mem_dvrIntegral_inf_dvrConj_iff_lt_one hπ).mpr
      ⟨hg0' 0 0, hg0' 0 1, lt_of_le_of_ne (hg0' 1 0) hne, hg0' 1 1⟩)
  have h10 : v (g 1 0 * x 0) = v (x 0) := by rw [map_mul, hg10_eq1, one_mul]
  have h11 : v (g 1 1 * x 1) < v (g 1 0 * x 0) :=
    h10 ▸ lt_of_le_of_lt (val_mul_le_of_le_one v (hg0' 1 1)) hx
  have hgy1 : v ((g • x) 1) = v (x 0) := by rw [sl2_smul_one, v.map_add_eq_of_lt_left h11, h10]
  have hgy1_ne0 : (g • x) 1 ≠ 0 := fun h0 ↦ by
    have hx0_pos : 0 < v (x 0) := lt_of_le_of_lt zero_le hx
    rw [h0, map_zero] at hgy1; exact hx0_pos.ne hgy1
  refine ⟨fun h ↦ hgy1_ne0 (congrFun h 1), ?_⟩
  change v ((g • x) 0) ≤ v ((g • x) 1); rw [hgy1, sl2_smul_zero]
  exact le_trans (v.map_add _ _) (max_le (val_mul_le_of_le_one v (hg0' 0 0))
    (le_trans (val_mul_le_of_le_one v (hg0' 0 1)) hx.le))

private lemma smul_mem_pingSet₀_of_mem_diff {π : O} (hπ : Irreducible π)
    {h : SpecialLinearGroup (Fin 2) K} (hh1 : h ∈ dvrConjSubgroup O K hπ.ne_zero)
    (hhU : h ∉ dvrIntegralSubgroup O K ⊓ dvrConjSubgroup O K hπ.ne_zero)
    {x : Fin 2 → K} (hx : x ∈ pingSet₁ O K) : h • x ∈ pingSet₀ O K := by
  let v := (IsDiscreteValuationRing.maximalIdeal O).valuation K
  obtain ⟨hh00, hh01, hh10, hh11⟩ := (mem_dvrConjSubgroup_iff_exp hπ).mp hh1
  have hh10_lt1 : v (h 1 0) < 1 := (le_exp_neg_one_iff_lt_one _).mp hh10
  have hh01_eq : v (h 0 1) = WithZero.exp (1 : ℤ) := by
    refine le_antisymm hh01 ((exp_one_le_iff_one_lt _).mpr ?_)
    by_contra hle; rw [not_lt] at hle
    exact hhU ((mem_dvrIntegral_inf_dvrConj_iff_lt_one hπ).mpr ⟨hh00, hle, hh10_lt1, hh11⟩)
  have hx1_pos : 0 < v (x 1) :=
    pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff v).mpr (pingSet₁_snd_ne_zero hx))
  have hexp_gt1 : (1 : ℤᵐ⁰) < WithZero.exp (1 : ℤ) := WithZero.one_lt_exp_iff.mpr (by omega)
  have h01 : v (h 0 1 * x 1) = WithZero.exp (1 : ℤ) * v (x 1) := by rw [map_mul, hh01_eq]
  have hx1_lt : v (x 1) < WithZero.exp (1 : ℤ) * v (x 1) := by
    simpa using mul_lt_mul_of_pos_right hexp_gt1 hx1_pos
  have h00 : v (h 0 0 * x 0) < v (h 0 1 * x 1) :=
    h01 ▸ lt_of_le_of_lt (le_trans (val_mul_le_of_le_one v hh00) hx.2) hx1_lt
  have hhy0 : v ((h • x) 0) = WithZero.exp (1 : ℤ) * v (x 1) := by
    rw [sl2_smul_zero, v.map_add_eq_of_lt_right h00, h01]
  change v ((h • x) 1) < v ((h • x) 0); rw [hhy0, sl2_smul_one]
  exact lt_of_le_of_lt (le_trans (v.map_add _ _) (max_le
    (le_trans (val_mul_le_of_le_one v hh10_lt1.le) hx.2) (val_mul_le_of_le_one v hh11))) hx1_lt

private lemma choose_notMem_pair {G : Type*} [Group G] (U : Subgroup G)
    {a₁ a₂ g : G} (ha₁ : a₁ ∉ U) (ha₂ : a₂ ∉ U) (hdiff : a₂ * a₁⁻¹ ∉ U) :
    (a₁ ∉ U ∧ a₁ * g ∉ U) ∨ (a₂ ∉ U ∧ a₂ * g ∉ U) := by
  by_cases h1 : a₁ * g ∈ U
  · refine Or.inr ⟨ha₂, fun h2 ↦ hdiff ?_⟩
    rw [show a₂ * a₁⁻¹ = (a₂ * g) * (a₁ * g)⁻¹ by group]; exact U.mul_mem h2 (U.inv_mem h1)
  · exact Or.inl ⟨ha₁, h1⟩

private lemma exists_notMem_inf_and_mul_notMem_inf {π : O} (hπ : Irreducible π)
    (c : Bool) (g : SpecialLinearGroup (Fin 2) K) :
    ∃ a : serreCarrier O K hπ c,
      serreToSL hπ c a ∉ dvrIntegralSubgroup O K ⊓ dvrConjSubgroup O K hπ.ne_zero ∧
      serreToSL hπ c a * g ∉ dvrIntegralSubgroup O K ⊓ dvrConjSubgroup O K hπ.ne_zero := by
  let U := dvrIntegralSubgroup O K ⊓ dvrConjSubgroup O K hπ.ne_zero
  let s₀ : SpecialLinearGroup (Fin 2) O :=
    transvection zero_ne_one (1 : O) * transvection one_ne_zero (-1 : O) *
      transvection zero_ne_one (1 : O)
  let s : SpecialLinearGroup (Fin 2) K := map (algebraMap O K) s₀
  have hs_entry : s 0 0 = 0 ∧ s 0 1 = 1 ∧ s 1 0 = -1 ∧ s 1 1 = 0 := by
    simp [s, s₀, map_mul, map_transvection, coe_mul, transvection_coe, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.one_apply, Matrix.single_apply]
  cases c
  · let a₁ : SpecialLinearGroup (Fin 2) K :=
      map (algebraMap O K) (transvection one_ne_zero (1 : O))
    have ha₁_not : a₁ ∉ U := fun h ↦ by
      have hlt := ((mem_dvrIntegral_inf_dvrConj_iff_lt_one hπ).mp h).2.2.1
      rw [show a₁ 1 0 = 1 by simp [a₁, map_transvection], map_one] at hlt
      exact lt_irrefl (1 : ℤᵐ⁰) hlt
    have hs_not : s ∉ U := fun h ↦ by
      have hlt := ((mem_dvrIntegral_inf_dvrConj_iff_lt_one hπ).mp h).2.2.1
      rw [hs_entry.2.2.1, Valuation.map_neg, map_one] at hlt; exact lt_irrefl (1 : ℤᵐ⁰) hlt
    have hdiff_not : s * a₁⁻¹ ∉ U := fun h ↦ by
      have hlt := ((mem_dvrIntegral_inf_dvrConj_iff_lt_one hπ).mp h).2.2.1
      have hdiff_10 : (s * a₁⁻¹) 1 0 = -1 := by
        rw [show a₁⁻¹ = transvection (one_ne_zero : (1 : Fin 2) ≠ 0) (-1 : K) by
          simp [a₁, map_transvection, transvection_inv]]
        change (s.val * (transvection (one_ne_zero : (1 : Fin 2) ≠ 0) (-1 : K)).val) 1 0 = -1
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        simp [transvection_coe, hs_entry.2.2.1, hs_entry.2.2.2]
      rw [hdiff_10, Valuation.map_neg, map_one] at hlt; exact lt_irrefl (1 : ℤᵐ⁰) hlt
    rcases choose_notMem_pair U ha₁_not hs_not hdiff_not with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨⟨a₁, map_mem_dvrIntegralSubgroup _⟩, h1, h2⟩
    · exact ⟨⟨s, map_mem_dvrIntegralSubgroup s₀⟩, h1, h2⟩
  · let d : GL (Fin 2) K := uniformizerDiagGL K hπ.ne_zero
    let e₁₂ : SpecialLinearGroup (Fin 2) K :=
      map (algebraMap O K) (transvection zero_ne_one (1 : O))
    let b₁ : SpecialLinearGroup (Fin 2) K := conjGL d⁻¹ e₁₂
    let b₂ : SpecialLinearGroup (Fin 2) K := conjGL d⁻¹ s
    have hπK_inv_val : (1 : ℤᵐ⁰) <
        (IsDiscreteValuationRing.maximalIdeal O).valuation K (algebraMap O K π)⁻¹ := by
      rw [map_inv₀, valuation_uniformizer_eq_exp_neg_one hπ, WithZero.inv_exp, neg_neg]
      exact WithZero.one_lt_exp_iff.mpr (by omega)
    have he₁₂_01 : e₁₂ 0 1 = 1 := by simp [e₁₂, map_transvection]
    have hb₁_not : b₁ ∉ U := fun h ↦ not_lt_of_ge (by
      have h01 := (mem_dvrIntegralSubgroup_iff.mp h.1) 0 1
      rw [show b₁ 0 1 = (algebraMap O K π)⁻¹ from by
        change conjGL d⁻¹ e₁₂ 0 1 = _
        rw [conjGL_uniformizerDiagGL_inv_apply_zero_one, he₁₂_01, mul_one]] at h01
      exact h01) hπK_inv_val
    have hb₂_not : b₂ ∉ U := fun h ↦ not_lt_of_ge (by
      have h01 := (mem_dvrIntegralSubgroup_iff.mp h.1) 0 1
      rw [show b₂ 0 1 = (algebraMap O K π)⁻¹ from by
        change conjGL d⁻¹ s 0 1 = _
        rw [conjGL_uniformizerDiagGL_inv_apply_zero_one, hs_entry.2.1, mul_one]] at h01
      exact h01) hπK_inv_val
    have hdiff_not : b₂ * b₁⁻¹ ∉ U := fun h ↦ not_lt_of_ge (by
      have h01 := (mem_dvrIntegralSubgroup_iff.mp h.1) 0 1
      have hse_01 : (s * e₁₂⁻¹) 0 1 = 1 := by
        rw [show e₁₂⁻¹ = transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (-1 : K) by
          simp [e₁₂, map_transvection, transvection_inv]]
        change (s.val * (transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (-1 : K)).val) 0 1 = 1
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        simp [transvection_coe, hs_entry.1, hs_entry.2.1]
      rw [show (b₂ * b₁⁻¹) 0 1 = (algebraMap O K π)⁻¹ from by
        rw [show b₂ * b₁⁻¹ = conjGL d⁻¹ (s * e₁₂⁻¹) by simp [b₁, b₂, map_mul, map_inv],
          conjGL_uniformizerDiagGL_inv_apply_zero_one, hse_01, mul_one]] at h01
      exact h01) hπK_inv_val
    rcases choose_notMem_pair U hb₁_not hb₂_not hdiff_not with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨⟨b₁, Subgroup.mem_map_of_mem _ (map_mem_dvrIntegralSubgroup _)⟩, h1, h2⟩
    · exact ⟨⟨b₂, Subgroup.mem_map_of_mem _ (map_mem_dvrIntegralSubgroup s₀)⟩, h1, h2⟩

private lemma pingPong_evalSLList {π : O} (hπ : Irreducible π)
    (L : List (Σ c : Bool, serreCarrier O K hπ c)) (hne : L ≠ [])
    (hchain : L.IsChain (fun p q ↦ p.1 ≠ q.1))
    (hout : ∀ p ∈ L, serreToSL hπ p.1 p.2 ∉
      dvrIntegralSubgroup O K ⊓ dvrConjSubgroup O K hπ.ne_zero) :
    ∀ x ∈ pingSet O K (L.getLast hne).1,
      (L.map fun p ↦ serreToSL hπ p.1 p.2).prod • x ∈ pingSet O K (!(L.head hne).1) := by
  induction L with
  | nil => exact (hne rfl).elim
  | cons p t ih =>
    cases t with
    | nil =>
      intro x hx; rcases p with ⟨c, g⟩
      have hg_out := hout ⟨c, g⟩ List.mem_cons_self
      cases c <;> rw [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      · exact smul_mem_pingSet₁_of_mem_diff hπ g.property hg_out hx
      · exact smul_mem_pingSet₀_of_mem_diff hπ g.property hg_out hx
    | cons q t' =>
      intro x hx
      have htne : q :: t' ≠ [] := List.cons_ne_nil _ _
      rw [List.getLast_cons htne] at hx
      have hy := ih htne (List.isChain_cons.mp hchain).2
        (fun r hr ↦ hout r (List.mem_cons_of_mem _ hr)) x hx
      have hpq : p.1 ≠ q.1 := (List.isChain_cons_cons.mp hchain).1
      have hq_eq : (!((q :: t').head htne).1) = p.1 := by
        change (!q.1) = p.1; cases hp : p.1 <;> cases hq : q.1 <;> simp_all
      rw [hq_eq] at hy; rw [List.map_cons, List.prod_cons, mul_smul]
      rcases p with ⟨c, g⟩
      have hg_out := hout ⟨c, g⟩ List.mem_cons_self
      cases c
      · exact smul_mem_pingSet₁_of_mem_diff hπ g.property hg_out hy
      · exact smul_mem_pingSet₀_of_mem_diff hπ g.property hg_out hy

end PingPong

section PushoutEquiv

section Hom

variable {O : Type*} {K : Type u} [CommRing O] [Field K] [Algebra O K] [IsFractionRing O K]
  {π : O} (hπ : Irreducible π)

private def serrePushoutHom :
    Monoid.PushoutI (serreSpan O K hπ) →* SpecialLinearGroup (Fin 2) K :=
  Monoid.PushoutI.lift (serreCocone O K hπ)
    (dvrIntegralSubgroup O K ⊓ dvrConjSubgroup O K hπ.ne_zero).subtype (Bool.rec rfl rfl)

private lemma serrePushoutHom_of (c : Bool) (g : serreCarrier O K hπ c) :
    serrePushoutHom (K := K) hπ (Monoid.PushoutI.of (G := serreCarrier O K hπ) c g) =
      serreCocone O K hπ c g :=
  Monoid.PushoutI.lift_of (serreCocone O K hπ)
    (dvrIntegralSubgroup O K ⊓ dvrConjSubgroup O K hπ.ne_zero).subtype (Bool.rec rfl rfl) g

private lemma serrePushoutHom_base
    (u : ↥(dvrIntegralSubgroup O K ⊓ dvrConjSubgroup O K hπ.ne_zero)) :
    serrePushoutHom (K := K) hπ (Monoid.PushoutI.base _ u) =
      (u : SpecialLinearGroup (Fin 2) K) :=
  Monoid.PushoutI.lift_base (serreCocone O K hπ)
    (dvrIntegralSubgroup O K ⊓ dvrConjSubgroup O K hπ.ne_zero).subtype (Bool.rec rfl rfl) u

end Hom

variable {O : Type*} {K : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field K] [Algebra O K] [IsFractionRing O K] {π : O} (hπ : Irreducible π)

private lemma serrePushoutHom_surjective : Function.Surjective (serrePushoutHom (K := K) hπ) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff,
    ← dvrIntegralSubgroup_sup_dvrConjSubgroup_eq_top (O := O) (K := K) hπ]
  refine sup_le ?_ ?_
  · intro g hg
    exact ⟨Monoid.PushoutI.of (G := serreCarrier O K hπ) false ⟨g, hg⟩,
      serrePushoutHom_of hπ false ⟨g, hg⟩⟩
  · intro g hg
    exact ⟨Monoid.PushoutI.of (G := serreCarrier O K hπ) true ⟨g, hg⟩,
      serrePushoutHom_of hπ true ⟨g, hg⟩⟩

private lemma serrePushoutHom_injective : Function.Injective (serrePushoutHom (K := K) hπ) := by
  classical
  let U := dvrIntegralSubgroup O K ⊓ dvrConjSubgroup O K hπ.ne_zero
  let eval : List (Σ c : Bool, serreCarrier O K hπ c) → SpecialLinearGroup (Fin 2) K :=
    fun L ↦ (L.map fun p ↦ serreToSL hπ p.1 p.2).prod
  have htoSL_mul (c : Bool) (x y : serreCarrier O K hπ c) :
      serreToSL hπ c (x * y) = serreToSL hπ c x * serreToSL hπ c y := by cases c <;> rfl
  have htoSL_inv (c : Bool) (x : serreCarrier O K hπ c) :
      serreToSL hπ c x⁻¹ = (serreToSL hπ c x)⁻¹ := by cases c <;> rfl
  have hφ : ∀ c, Function.Injective (serreSpan O K hπ c) :=
    Bool.rec (Subgroup.inclusion_injective _) (Subgroup.inclusion_injective _)
  obtain ⟨d⟩ := Monoid.PushoutI.NormalWord.transversal_nonempty (serreSpan O K hπ) hφ
  rw [injective_iff_map_eq_one]
  intro z hz
  let nw := Monoid.PushoutI.NormalWord.equiv (d := d) z
  have hnw_prod : nw.prod = z := Monoid.PushoutI.NormalWord.equiv.left_inv z
  have heval_ofCoprodI :
      serrePushoutHom hπ (Monoid.PushoutI.ofCoprodI nw.toWord.prod) = eval nw.toList := by
    change serrePushoutHom hπ
        (Monoid.PushoutI.ofCoprodI (List.prod (nw.toList.map fun l ↦ Monoid.CoprodI.of l.2))) =
      (nw.toList.map fun p ↦ serreToSL hπ p.1 p.2).prod
    rw [map_list_prod, map_list_prod, List.map_map, List.map_map]; rfl
  have hzw : serrePushoutHom hπ z = (nw.head : SpecialLinearGroup (Fin 2) K) * eval nw.toList := by
    rw [← hnw_prod, Monoid.PushoutI.NormalWord.prod, map_mul, heval_ofCoprodI,
      serrePushoutHom_base hπ nw.head]
  rcases hL : nw.toList with _ | ⟨⟨c, g⟩, L'⟩
  · have hhead1 : (nw.head : SpecialLinearGroup (Fin 2) K) = 1 := by
      have hzw0 : serrePushoutHom hπ z = (nw.head : SpecialLinearGroup (Fin 2) K) := by
        simpa [hL, eval] using hzw
      exact hzw0.symm.trans hz
    have hhead_eq : nw.head = 1 := Subtype.ext hhead1
    have hword1 : nw.toWord.prod = 1 := by simp [Monoid.CoprodI.Word.prod, hL]
    simp [← hnw_prod, Monoid.PushoutI.NormalWord.prod, hhead_eq, hword1]
  · exfalso
    let L : List (Σ c : Bool, serreCarrier O K hπ c) := ⟨c, g⟩ :: L'
    have hout : ∀ p ∈ L, serreToSL hπ p.1 p.2 ∉ U := by
      rintro ⟨c', g'⟩ hp hmemU
      have hset : g' ∈ d.set c' := nw.normalized c' g' (hL ▸ hp)
      have hne1 : g' ≠ 1 := nw.toWord.ne_one ⟨c', g'⟩ (hL ▸ hp)
      have hrange : g' ∈ (serreSpan O K hπ c').range := by
        refine ⟨⟨serreToSL hπ c' g', hmemU⟩, ?_⟩; cases c' <;> exact Subtype.ext rfl
      have h_eq := (Subgroup.IsComplement.equiv_snd_eq_self_iff_mem (d.compl c') (one_mem _)).mpr
        hset
      have hmem1 := (Subgroup.IsComplement.coe_equiv_snd_eq_one_iff_mem
        (d.compl c') (d.one_mem c')).mpr hrange
      exact hne1 (h_eq ▸ hmem1)
    have hchain : L.IsChain (fun a b ↦ a.1 ≠ b.1) := by simpa [L, ← hL] using nw.toWord.chain_ne
    have hLne : L ≠ [] := List.cons_ne_nil _ _
    have hzw' : (nw.head : SpecialLinearGroup (Fin 2) K) * eval L = 1 := by
      simpa [L, ← hL, hz] using hzw.symm
    by_cases hsame : c = (L.getLast hLne).1
    · obtain ⟨x₀, hx₀⟩ := pingSet_nonempty O K c
      have hx_eval : eval L • x₀ ∈ pingSet O K (!c) :=
        pingPong_evalSLList hπ L hLne hchain hout x₀ (hsame ▸ hx₀)
      have hx_head : ((nw.head : SpecialLinearGroup (Fin 2) K) * eval L) • x₀ ∈
          pingSet O K (!c) := by
        rw [mul_smul]; exact smul_mem_pingSet_of_mem_inf hπ nw.head.property (!c) hx_eval
      rw [hzw', one_smul] at hx_head; exact (disjoint_pingSet_not O K c).le_bot ⟨hx₀, hx_head⟩
    · have hL'ne : L' ≠ [] := fun hnil ↦ hsame (by simp [L, hnil])
      let ug : serreCarrier O K hπ c := serreSpan O K hπ c nw.head * g
      obtain ⟨a, ha_notU, hag_notU⟩ :=
        exists_notMem_inf_and_mul_notMem_inf hπ c (serreToSL hπ c ug)
      let Lconj : List (Σ c : Bool, serreCarrier O K hπ c) := ⟨c, a * ug⟩ :: (L' ++ [⟨c, a⁻¹⟩])
      have hLconj_ne : Lconj ≠ [] := List.cons_ne_nil _ _
      have hLconj_chain : Lconj.IsChain (fun r s ↦ r.1 ≠ s.1) := by
        have h1 : (⟨c, a * ug⟩ :: L').IsChain (fun r s ↦ r.1 ≠ s.1) := by
          obtain ⟨q, L'', hL'⟩ := List.exists_cons_of_ne_nil hL'ne
          have hchain' : (⟨c, g⟩ :: L').IsChain (fun a b ↦ a.1 ≠ b.1) := hchain
          rw [hL'] at hchain' ⊢; rw [List.isChain_cons_cons] at hchain' ⊢
          exact ⟨hchain'.1, hchain'.2⟩
        have hne_end : ((⟨c, a * ug⟩ :: L').getLast (List.cons_ne_nil _ _)).1 ≠ c := by
          rw [List.getLast_cons hL'ne]
          have hlast_L' : L'.getLast hL'ne = L.getLast hLne := by simp [L, List.getLast_cons hL'ne]
          rw [hlast_L']; exact Ne.symm hsame
        simpa [Lconj] using h1.append (List.isChain_singleton _) fun _ hx _ hy ↦ by
          rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), Option.mem_some_iff] at hx
          rw [List.head?_cons, Option.mem_some_iff] at hy
          subst hx; subst hy; exact hne_end
      have hLconj_out : ∀ r ∈ Lconj, serreToSL hπ r.1 r.2 ∉ U := by
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr'
        · rw [htoSL_mul]; exact hag_notU
        · rcases List.mem_append.mp hr' with hr1 | hr2
          · exact hout r (List.mem_cons_of_mem _ hr1)
          · rw [List.mem_singleton.mp hr2, htoSL_inv]
            exact fun hmem ↦ ha_notU (inv_mem_iff.mp hmem)
      have hLconj_eval : eval Lconj = 1 := by
        have hφ_eq : serreToSL hπ c (serreSpan O K hπ c nw.head) =
            (nw.head : SpecialLinearGroup (Fin 2) K) := by cases c <;> rfl
        have hg'_eq : serreToSL hπ c (a * ug) =
            serreToSL hπ c a * (nw.head : SpecialLinearGroup (Fin 2) K) * serreToSL hπ c g := by
          rw [htoSL_mul]; dsimp only [ug]; rw [htoSL_mul, hφ_eq, mul_assoc]
        have hL'_eq : eval L = serreToSL hπ c g * eval L' := by simp [L, eval]
        calc eval Lconj = serreToSL hπ c (a * ug) * (eval L' * serreToSL hπ c a⁻¹) := by
              simp [Lconj, eval]
          _ = serreToSL hπ c a * ((nw.head : SpecialLinearGroup (Fin 2) K) *
                (serreToSL hπ c g * eval L')) * (serreToSL hπ c a)⁻¹ := by
              rw [hg'_eq, htoSL_inv]; simp only [mul_assoc]
          _ = serreToSL hπ c a * ((nw.head : SpecialLinearGroup (Fin 2) K) * eval L) *
                (serreToSL hπ c a)⁻¹ := by rw [hL'_eq]
          _ = 1 := by rw [hzw', mul_one, mul_inv_cancel]
      obtain ⟨x₀, hx₀⟩ := pingSet_nonempty O K c
      have hx_eval : eval Lconj • x₀ ∈ pingSet O K (!c) := by
        have hlast : (Lconj.getLast hLconj_ne).1 = c := by simp [Lconj]
        exact pingPong_evalSLList hπ Lconj hLconj_ne hLconj_chain hLconj_out x₀ (hlast ▸ hx₀)
      rw [hLconj_eval, one_smul] at hx_eval
      exact (disjoint_pingSet_not O K c).le_bot ⟨hx₀, hx_eval⟩

/-- **Serre's Amalgam Decomposition Theorem** (`[Serre, Trees, Ch. II, §1.4, Theorem 6]`):
for any discrete valuation ring `O` with fraction field `K` and uniformizer `π : O`, the natural
homomorphism from `SL_2(O) *_{U} SL_2(O)^d` (`U = SL_2(O) ⊓ SL_2(O)^d`, `d = diag(π, 1)`) to
`SL_2(K)` is a group isomorphism. -/
noncomputable def serrePushoutMulEquiv :
    Monoid.PushoutI
      (Bool.rec (motive := fun c ↦
        ↥(dvrIntegralSubgroup O K ⊓ dvrConjSubgroup O K hπ.ne_zero) →*
          Bool.rec (motive := fun _ ↦ Type u)
            ↥(dvrIntegralSubgroup O K) ↥(dvrConjSubgroup O K hπ.ne_zero) c)
        (Subgroup.inclusion inf_le_left)
        (Subgroup.inclusion inf_le_right)) ≃*
      SpecialLinearGroup (Fin 2) K :=
  MulEquiv.ofBijective (serrePushoutHom (K := K) hπ)
    ⟨serrePushoutHom_injective (K := K) hπ, serrePushoutHom_surjective (K := K) hπ⟩

@[simp, grind =]
theorem serrePushoutMulEquiv_apply_of_false (g : ↥(dvrIntegralSubgroup O K)) :
    serrePushoutMulEquiv hπ
        (Monoid.PushoutI.of
          (G := Bool.rec (motive := fun _ ↦ Type u)
            ↥(dvrIntegralSubgroup O K) ↥(dvrConjSubgroup O K hπ.ne_zero)) false g) =
      (g : SpecialLinearGroup (Fin 2) K) := by
  have h : ∀ x, serrePushoutMulEquiv hπ x = serrePushoutHom (K := K) hπ x := fun _ ↦ rfl
  rw [h]; exact serrePushoutHom_of hπ false g

@[simp, grind =]
theorem serrePushoutMulEquiv_apply_of_true (g : ↥(dvrConjSubgroup O K hπ.ne_zero)) :
    serrePushoutMulEquiv hπ
        (Monoid.PushoutI.of
          (G := Bool.rec (motive := fun _ ↦ Type u)
            ↥(dvrIntegralSubgroup O K) ↥(dvrConjSubgroup O K hπ.ne_zero)) true g) =
      (g : SpecialLinearGroup (Fin 2) K) := by
  have h : ∀ x, serrePushoutMulEquiv hπ x = serrePushoutHom (K := K) hπ x := fun _ ↦ rfl
  rw [h]; exact serrePushoutHom_of hπ true g

@[simp, grind =]
theorem serrePushoutMulEquiv_apply_base
    (u : ↥(dvrIntegralSubgroup O K ⊓ dvrConjSubgroup O K hπ.ne_zero)) :
    serrePushoutMulEquiv hπ (Monoid.PushoutI.base _ u) = (u : SpecialLinearGroup (Fin 2) K) := by
  have h : ∀ x, serrePushoutMulEquiv hπ x = serrePushoutHom (K := K) hπ x := fun _ ↦ rfl
  rw [h]; exact serrePushoutHom_base hπ u

@[simp, grind =]
theorem serrePushoutMulEquiv_symm_apply_left (g : ↥(dvrIntegralSubgroup O K)) :
    (serrePushoutMulEquiv hπ).symm (g : SpecialLinearGroup (Fin 2) K) =
      Monoid.PushoutI.of
        (G := Bool.rec (motive := fun _ ↦ Type u)
          ↥(dvrIntegralSubgroup O K) ↥(dvrConjSubgroup O K hπ.ne_zero)) false g := by
  apply (serrePushoutMulEquiv hπ).injective
  rw [MulEquiv.apply_symm_apply, serrePushoutMulEquiv_apply_of_false]

@[simp, grind =]
theorem serrePushoutMulEquiv_symm_apply_right (g : ↥(dvrConjSubgroup O K hπ.ne_zero)) :
    (serrePushoutMulEquiv hπ).symm (g : SpecialLinearGroup (Fin 2) K) =
      Monoid.PushoutI.of
        (G := Bool.rec (motive := fun _ ↦ Type u)
          ↥(dvrIntegralSubgroup O K) ↥(dvrConjSubgroup O K hπ.ne_zero)) true g := by
  apply (serrePushoutMulEquiv hπ).injective
  rw [MulEquiv.apply_symm_apply, serrePushoutMulEquiv_apply_of_true]

end PushoutEquiv

section PushoutSquare

universe w

/-- **Serre's Amalgam Universal Pushout Square**: for any discrete valuation ring `O` with
fraction field `K` and uniformizer `π : O`, the subgroup inclusions of
`U = SL_2(O) ⊓ SL_2(O)^d` into `SL_2(O)` and `SL_2(O)^d` together with their inclusions into
`SL_2(K)` form a universal pushout square of groups. -/
theorem serre_isPushoutSquare_sl2_dvr {O : Type*} {K : Type u}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Field K] [Algebra O K] [IsFractionRing O K] {π : O} (hπ : Irreducible π) :
    Group.IsPushoutSquare.{w}
      (Subgroup.inclusion (inf_le_left :
        dvrIntegralSubgroup O K ⊓ dvrConjSubgroup O K hπ.ne_zero ≤ dvrIntegralSubgroup O K))
      (Subgroup.inclusion (inf_le_right :
        dvrIntegralSubgroup O K ⊓ dvrConjSubgroup O K hπ.ne_zero ≤
          dvrConjSubgroup O K hπ.ne_zero))
      (dvrIntegralSubgroup O K).subtype
      (dvrConjSubgroup O K hπ.ne_zero).subtype := by
  let G₀ := dvrIntegralSubgroup O K
  let G₁ := dvrConjSubgroup O K hπ.ne_zero
  let U := G₀ ⊓ G₁
  let φ : ∀ c : Bool, ↥U →* Bool.rec (motive := fun _ ↦ Type u) ↥G₀ ↥G₁ c :=
    Bool.rec (motive := fun c ↦ ↥U →* Bool.rec (motive := fun _ ↦ Type u) ↥G₀ ↥G₁ c)
      (Subgroup.inclusion inf_le_left) (Subgroup.inclusion inf_le_right)
  have hp := Group.isPushoutSquare_pushoutI.{w} (G := Bool.rec (motive := fun _ ↦ Type u) ↥G₀ ↥G₁) φ
  refine hp.of_mulEquiv (e₀ := MulEquiv.refl ↥U) (e₁ := MulEquiv.refl ↥G₀)
    (e₂ := MulEquiv.refl ↥G₁) (e := serrePushoutMulEquiv (K := K) hπ) rfl rfl ?_ ?_
  · apply MonoidHom.ext; intro x; exact serrePushoutMulEquiv_apply_of_false hπ x
  · apply MonoidHom.ext; intro y; exact serrePushoutMulEquiv_apply_of_true hπ y

/-- Amalgam exclusion specialization to Serre's decomposition of `SL_2(K)`: for any subgroup
`H ≤ SL_2(K)`, `a ∈ SL_2(O)` with `a ≠ h * y` for all `h ∈ H` and `y ∈ SL_2(O)^d`, and
`b ∈ SL_2(O)^d \ SL_2(O)`, the conjugate `a * b * a⁻¹` does not belong to
`(H ⊓ SL_2(O)) ⊔ (H ⊓ SL_2(O)^d)`. -/
theorem serre_conj_notMem_sup_inf {O : Type*} {K : Type u}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Field K] [Algebra O K] [IsFractionRing O K] {π : O} (hπ : Irreducible π)
    (H : Subgroup (SpecialLinearGroup (Fin 2) K)) {a b : SpecialLinearGroup (Fin 2) K}
    (ha₀ : a ∈ dvrIntegralSubgroup O K) (hb₁ : b ∈ dvrConjSubgroup O K hπ.ne_zero)
    (ha : ∀ h ∈ H, ∀ y ∈ dvrConjSubgroup O K hπ.ne_zero, a ≠ h * y)
    (hb : b ∉ dvrIntegralSubgroup O K) :
    a * b * a⁻¹ ∉
      (H ⊓ dvrIntegralSubgroup O K) ⊔ (H ⊓ dvrConjSubgroup O K hπ.ne_zero) :=
  (serre_isPushoutSquare_sl2_dvr hπ).subgroup_conj_notMem_sup_inf_inclusion
    inf_le_left inf_le_right H ha₀ hb₁ ha (fun h ↦ hb h.1)

section Pointwise

open scoped Pointwise

/-- Pointwise-product formulation of `Matrix.SpecialLinearGroup.serre_conj_notMem_sup_inf`. -/
theorem serre_conj_notMem_sup_inf_of_notMem_mul {O : Type*} {K : Type u}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Field K] [Algebra O K] [IsFractionRing O K] {π : O} (hπ : Irreducible π)
    (H : Subgroup (SpecialLinearGroup (Fin 2) K)) {a b : SpecialLinearGroup (Fin 2) K}
    (ha₀ : a ∈ dvrIntegralSubgroup O K) (hb₁ : b ∈ dvrConjSubgroup O K hπ.ne_zero)
    (ha : a ∉ (H : Set (SpecialLinearGroup (Fin 2) K)) *
      (dvrConjSubgroup O K hπ.ne_zero : Set (SpecialLinearGroup (Fin 2) K)))
    (hb : b ∉ dvrIntegralSubgroup O K) :
    a * b * a⁻¹ ∉
      (H ⊓ dvrIntegralSubgroup O K) ⊔ (H ⊓ dvrConjSubgroup O K hπ.ne_zero) :=
  serre_conj_notMem_sup_inf hπ H ha₀ hb₁ (fun h hh y hy heq ↦ ha ⟨h, hh, y, hy, heq.symm⟩) hb

end Pointwise

end PushoutSquare

end SerreAmalgam

section ConcreteWitnesses

universe w

/-- Serre's amalgam universal pushout square instantiated on formal power series `k⟦X⟧` and
formal Laurent series `k⸨X⸩` over an arbitrary field `k`, with uniformizer `PowerSeries.X`. -/
theorem serre_isPushoutSquare_sl2_laurentSeries (k : Type*) [Field k] :
    Group.IsPushoutSquare.{w}
      (Subgroup.inclusion (inf_le_left :
        dvrIntegralSubgroup (PowerSeries k) (LaurentSeries k) ⊓
            dvrConjSubgroup (PowerSeries k) (LaurentSeries k)
              (PowerSeries.irreducible_X (R := k)).ne_zero ≤
          dvrIntegralSubgroup (PowerSeries k) (LaurentSeries k)))
      (Subgroup.inclusion (inf_le_right :
        dvrIntegralSubgroup (PowerSeries k) (LaurentSeries k) ⊓
            dvrConjSubgroup (PowerSeries k) (LaurentSeries k)
              (PowerSeries.irreducible_X (R := k)).ne_zero ≤
          dvrConjSubgroup (PowerSeries k) (LaurentSeries k)
            (PowerSeries.irreducible_X (R := k)).ne_zero))
      (dvrIntegralSubgroup (PowerSeries k) (LaurentSeries k)).subtype
      (dvrConjSubgroup (PowerSeries k) (LaurentSeries k)
        (PowerSeries.irreducible_X (R := k)).ne_zero).subtype :=
  serre_isPushoutSquare_sl2_dvr (PowerSeries.irreducible_X (R := k))

/-- Concrete witness: Serre's amalgam universal pushout square for `SL_2(ℚ⸨X⸩)` over `ℚ⟦X⟧`. -/
theorem serre_isPushoutSquare_sl2_laurentSeries_rat :
    Group.IsPushoutSquare.{w}
      (Subgroup.inclusion (inf_le_left :
        dvrIntegralSubgroup (PowerSeries ℚ) (LaurentSeries ℚ) ⊓
            dvrConjSubgroup (PowerSeries ℚ) (LaurentSeries ℚ)
              (PowerSeries.irreducible_X (R := ℚ)).ne_zero ≤
          dvrIntegralSubgroup (PowerSeries ℚ) (LaurentSeries ℚ)))
      (Subgroup.inclusion (inf_le_right :
        dvrIntegralSubgroup (PowerSeries ℚ) (LaurentSeries ℚ) ⊓
            dvrConjSubgroup (PowerSeries ℚ) (LaurentSeries ℚ)
              (PowerSeries.irreducible_X (R := ℚ)).ne_zero ≤
          dvrConjSubgroup (PowerSeries ℚ) (LaurentSeries ℚ)
            (PowerSeries.irreducible_X (R := ℚ)).ne_zero))
      (dvrIntegralSubgroup (PowerSeries ℚ) (LaurentSeries ℚ)).subtype
      (dvrConjSubgroup (PowerSeries ℚ) (LaurentSeries ℚ)
        (PowerSeries.irreducible_X (R := ℚ)).ne_zero).subtype :=
  serre_isPushoutSquare_sl2_laurentSeries ℚ

/-- Concrete witness: Abramenko's elementary bound instantiated on the localization
`ℚ[X] ↪ ℚ[T;T⁻¹]` away from `Polynomial.X`. -/
theorem elementaryGroup_laurentPolynomial_rat_le_sup :
    elementaryGroup (Fin 2) (LaurentPolynomial ℚ) ≤
      (map (algebraMap (Polynomial ℚ) (LaurentPolynomial ℚ))).range ⊔
        ((map (algebraMap (Polynomial ℚ) (LaurentPolynomial ℚ))).range).map
          (conjGL (GeneralLinearGroup.diagonal
            (Fin.cases (IsLocalization.Away.algebraMap_isUnit (Polynomial.X : Polynomial ℚ)).unit
              (fun _ : Fin 1 ↦ (1 : (LaurentPolynomial ℚ)ˣ))))⁻¹).toMonoidHom :=
  elementaryGroup_localizationAway_le_sup (B := Polynomial ℚ) (R := LaurentPolynomial ℚ)
    Polynomial.X

end ConcreteWitnesses

end Matrix.SpecialLinearGroup
