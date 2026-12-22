/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.GaussSum
public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.ShiftedTheta
public import Mathlib.Basic.Real.Sign
public import TauCeti.NumberTheory.LFunctions.Theta.UnitFundamentalDomain

import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import TauCeti.Algebra.Group.Units.Countable
import TauCeti.NumberTheory.LFunctions.Theta.Surface.Cone
import TauCeti.NumberTheory.LFunctions.Theta.Surface.Invariance
import TauCeti.NumberTheory.NumberField.Countable

/-!
# Unit-Quotient Fundamental Domains and Canonical Root Numbers of Ray Class Characters

This module provides:
1. **Unit-quotient fundamental domain unfolding on `normOneSurface K`**: invariance of integrals
   over `IsUnitFundamentalDomain K D` and unfolding of `surfaceHaar K` integrals into sums over
   `(𝓞 K)ˣ ⧸ torsion K`.
2. **Canonical root number `rayClassRootNumber χ`** of a primitive ray class character
   `χ : PrimitiveRayClassCharacter K`: independence of the primitive trace-dual representative,
   unit modulus `‖W(χ)‖ = 1`, complex conjugation `conj W(χ) = W(χ⁻¹)`, involution
   `W(χ) * W(χ⁻¹) = 1`, trivial value `W(1) = 1`, and the ideal-class dual Gauss-sum identity
   needed for Poisson summation of character-weighted ideal theta series.

## Main definitions

* `TauCeti.LFunctions.rayClassRootNumber`: canonical Gauss-sum root number `W(χ)` of modulus `1`.
* `TauCeti.LFunctions.realSignProd`: product of real-embedding signs `∏ w ∈ S, sign(w(x))`.
-/

public noncomputable section

open Complex Filter MeasureTheory Set NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding NumberField.Units
  TauCeti.GlobalNumberFields
open scoped BigOperators ComplexConjugate Pointwise Real Topology nonZeroDivisors

namespace TauCeti.LFunctions

attribute [local instance] Classical.propDecidable

/-! ### 1. Unit-quotient action on the norm-one surface and fundamental domain unfolding -/

variable {K : Type*} [Field K] [NumberField K]

private instance instMulActionUnitQuotSurface :
    MulAction ((𝓞 K)ˣ ⧸ torsion K) (normOneSurface K) where
  smul g x := ⟨g • (x : realSpace K), QuotientGroup.induction_on g fun u ↦ by
    rw [mk_smul_realSpace]
    exact (unitScale_mem_normOneSurface u).mpr x.property⟩
  one_smul x := Subtype.ext (one_smul _ (x : realSpace K))
  mul_smul g h x := Subtype.ext (mul_smul g h (x : realSpace K))

private theorem coe_mk_smul_surface (u : (𝓞 K)ˣ) (x : normOneSurface K) :
    (((QuotientGroup.mk u : (𝓞 K)ˣ ⧸ torsion K) • x : normOneSurface K) : realSpace K) =
      unitScale u (x : realSpace K) :=
  rfl

private theorem mk_smul_eq_surfaceMul (u : (𝓞 K)ˣ) :
    (fun x : normOneSurface K ↦ (QuotientGroup.mk u : (𝓞 K)ˣ ⧸ torsion K) • x) =
      surfaceMul ⟨unitScale u 1,
        (unitScale_mem_normOneSurface u).mpr
          (mem_normOneSurface.mpr ⟨fun _ ↦ one_pos, map_one _⟩)⟩ := by
  funext x; apply Subtype.ext; ext w
  simp [coe_mk_smul_surface, surfaceMul_apply, unitScale_apply]

private instance instMeasurableConstSMulUnitQuotSurface :
    MeasurableConstSMul ((𝓞 K)ˣ ⧸ torsion K) (normOneSurface K) where
  measurable_const_smul g := QuotientGroup.induction_on g fun u ↦ by
    rw [mk_smul_eq_surfaceMul]
    exact (surfaceMul _).continuous.measurable

private instance instSMulInvariantMeasureUnitQuotSurface :
    SMulInvariantMeasure ((𝓞 K)ˣ ⧸ torsion K) (normOneSurface K) (surfaceHaar K) where
  measure_preimage_smul g s hs := QuotientGroup.induction_on g fun u ↦ by
    rw [mk_smul_eq_surfaceMul]
    exact (measurePreserving_surfaceMul _).measure_preimage hs.nullMeasurableSet

private theorem isFundamentalDomain_surfaceHaar {D : Set (realSpace K)}
    (hD : IsUnitFundamentalDomain K D) :
    IsFundamentalDomain ((𝓞 K)ˣ ⧸ torsion K) (Subtype.val ⁻¹' D : Set (normOneSurface K))
      (surfaceHaar K) := by
  refine IsFundamentalDomain.mk' (measurable_subtypeVal hD.measurableSet).nullMeasurableSet
    fun x ↦ ?_
  obtain ⟨u, hu⟩ := hD.exists_unitScale_mem x.val x.property
  refine ⟨QuotientGroup.mk u, by simpa only [mem_preimage, coe_mk_smul_surface] using hu, ?_⟩
  intro q hq
  induction q using QuotientGroup.induction_on with
  | H v =>
    simp only [mem_preimage, coe_mk_smul_surface] at hq
    have huv : v * u⁻¹ ∈ torsion K := by
      apply (hD.unitScale_mem_iff _ hu _).mp
      simpa only [unitScale_unitScale, inv_mul_cancel_right] using hq
    exact QuotientGroup.eq_iff_div_mem.mpr (by simpa only [div_eq_mul_inv] using huv)

/-- Any two unit fundamental domains on `normOneSurface K` yield the same integral for a
`unitScale`-invariant function. -/
theorem setIntegral_eq_of_isUnitFundamentalDomain {D₁ D₂ : Set (realSpace K)}
    (hD₁ : IsUnitFundamentalDomain K D₁) (hD₂ : IsUnitFundamentalDomain K D₂)
    {F : normOneSurface K → ℂ}
    (hF : ∀ (u : (𝓞 K)ˣ) (x : normOneSurface K),
      F ⟨unitScale u x.val, (unitScale_mem_normOneSurface u).mpr x.property⟩ = F x) :
    ∫ x in Subtype.val ⁻¹' D₁, F x ∂surfaceHaar K =
      ∫ x in Subtype.val ⁻¹' D₂, F x ∂surfaceHaar K := by
  refine (isFundamentalDomain_surfaceHaar hD₁).setIntegral_eq (isFundamentalDomain_surfaceHaar hD₂)
    fun q x ↦ ?_
  induction q using QuotientGroup.induction_on with
  | H u =>
    have hq : (QuotientGroup.mk u : (𝓞 K)ˣ ⧸ torsion K) • x =
        ⟨unitScale u x.val, (unitScale_mem_normOneSurface u).mpr x.property⟩ :=
      Subtype.ext (coe_mk_smul_surface u x)
    rw [hq, hF u x]

/-- Unfolding a Lebesgue integral on `normOneSurface K` over translates of a unit fundamental
domain `D` by `(𝓞 K)ˣ ⧸ torsion K`. -/
theorem lintegral_surfaceHaar_eq_tsum_unitQuot {D : Set (realSpace K)}
    (hD : IsUnitFundamentalDomain K D) (F : normOneSurface K → ENNReal) :
    ∫⁻ x : normOneSurface K, F x ∂surfaceHaar K =
      ∑' q : (𝓞 K)ˣ ⧸ torsion K,
        ∫⁻ x in Subtype.val ⁻¹' D,
          F ⟨unitScale q.out x.val, (unitScale_mem_normOneSurface q.out).mpr x.property⟩
            ∂surfaceHaar K := by
  rw [(isFundamentalDomain_surfaceHaar hD).lintegral_eq_tsum'' F]
  refine tsum_congr fun q ↦ setLIntegral_congr_fun (measurable_subtypeVal hD.measurableSet)
    fun x _ ↦ ?_
  congr 1
  apply Subtype.ext
  conv_lhs => rw [← QuotientGroup.out_eq' q]
  exact coe_mk_smul_surface q.out x

/-- Unfolding a Bochner integral on `normOneSurface K` over translates of a unit fundamental domain
`D` by `(𝓞 K)ˣ ⧸ torsion K`. -/
theorem integral_surfaceHaar_eq_tsum_unitQuot {D : Set (realSpace K)}
    (hD : IsUnitFundamentalDomain K D) {F : normOneSurface K → ℂ}
    (hF : Integrable F (surfaceHaar K)) :
    ∫ x : normOneSurface K, F x ∂surfaceHaar K =
      ∑' q : (𝓞 K)ˣ ⧸ torsion K,
        ∫ x in Subtype.val ⁻¹' D,
          F ⟨unitScale q.out x.val, (unitScale_mem_normOneSurface q.out).mpr x.property⟩
            ∂surfaceHaar K := by
  rw [(isFundamentalDomain_surfaceHaar hD).integral_eq_tsum'' F hF]
  refine tsum_congr fun q ↦ setIntegral_congr_fun (measurable_subtypeVal hD.measurableSet)
    fun x _ ↦ ?_
  congr 1
  apply Subtype.ext
  conv_lhs => rw [← QuotientGroup.out_eq' q]
  exact coe_mk_smul_surface q.out x

/-! ### 2. Sign character, canonical root number `rayClassRootNumber`, and Gauss-sum identity -/

/-- Every value of a ray class character has complex modulus `1`. -/
theorem norm_rayClassChar_val {𝔪 : Modulus K} (χ : RayClassCharacter 𝔪)
    (c : RayClassGroup 𝔪) : ‖((χ c : ℂˣ) : ℂ)‖ = 1 := by
  have hpow : ((χ c : ℂˣ) : ℂ) ^ Nat.card (RayClassGroup 𝔪) = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one, Units.val_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Nat.card_pos.ne').mp
    (by rw [← norm_pow, hpow, norm_one])

/-- Complex conjugation inverts the value of a ray class character. -/
theorem conj_rayClassChar_val {𝔪 : Modulus K} (χ : RayClassCharacter 𝔪)
    (c : RayClassGroup 𝔪) :
    starRingEnd ℂ ((χ c : ℂˣ) : ℂ) = (((χ c)⁻¹ : ℂˣ) : ℂ) := by
  have hmul : ((χ c : ℂˣ) : ℂ) * starRingEnd ℂ ((χ c : ℂˣ) : ℂ) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_rayClassChar_val, one_pow, ofReal_one]
  exact mul_left_cancel₀ (Units.ne_zero (χ c)) (hmul.trans (Units.mul_inv (χ c)).symm)

/-- Complex conjugation sends `finiteMulChar χ` to `finiteMulChar χ⁻¹`. -/
theorem conj_finiteMulChar {𝔪 : Modulus K} (χ : RayClassCharacter 𝔪)
    (a : 𝓞 K ⧸ 𝔪.finitePart) :
    starRingEnd ℂ (finiteMulChar χ a) = finiteMulChar χ⁻¹ a := by
  by_cases ha : IsUnit a
  · rw [← ha.unit_spec, finiteMulChar_coe_unit, finiteMulChar_coe_unit, finiteUnitChar_apply,
      conj_rayClassChar_val, finiteUnitChar_inv, MonoidHom.inv_apply, finiteUnitChar_apply]
  · rw [MulChar.map_nonunit _ ha, MulChar.map_nonunit _ ha, map_zero]

/-- Product of real-embedding signs `∏ w ∈ S, (Real.sign (embedding_of_isReal w.2 x) : ℂ)`. -/
def realSignProd (S : Finset {w : InfinitePlace K // w.IsReal}) (x : K) : ℂ :=
  ∏ w ∈ S, (Real.sign (embedding_of_isReal w.property x) : ℂ)

omit [NumberField K] in
theorem realSignProd_def (S : Finset {w : InfinitePlace K // w.IsReal}) (x : K) :
    realSignProd S x = ∏ w ∈ S, (Real.sign (embedding_of_isReal w.property x) : ℂ) := by
  rfl

omit [NumberField K] in
private theorem signHom_coe_eq_realSign (x : Kˣ) (w : {w : InfinitePlace K // w.IsReal}) :
    ((signHom x w : ℤ) : ℂ) = (Real.sign (embedding_of_isReal w.property (x : K)) : ℂ) := by
  have hne : embedding_of_isReal w.property (x : K) ≠ 0 :=
    (map_ne_zero_iff _ (embedding_of_isReal w.property).injective).mpr x.ne_zero
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [(signHom_apply_eq_neg_one_iff x w).mpr hlt, Real.sign_of_neg hlt]; simp
  · rw [(signHom_apply_eq_one_iff x w).mpr hgt, Real.sign_of_pos hgt]; simp

theorem infiniteSignChar_modulusSignHom_eq_realSignProd (χ : PrimitiveRayClassCharacter K)
    (x : Kˣ) :
    (infiniteSignChar χ.character (modulusSignHom χ.conductor x) : ℂ) =
      realSignProd χ.conductor.infinitePart (x : K) := by
  rw [infiniteSignChar_eq_prod, realSignProd_def]
  calc ∏ w : χ.conductor.infinitePart, ((modulusSignHom χ.conductor x w : ℤ) : ℂ)
      = ∏ w : χ.conductor.infinitePart, (Real.sign (embedding_of_isReal w.val.property
          (x : K)) : ℂ) :=
        Finset.prod_congr rfl fun w _ ↦ by rw [modulusSignHom_apply, signHom_coe_eq_realSign]
    _ = ∏ w ∈ χ.conductor.infinitePart, (Real.sign (embedding_of_isReal w.property (x : K)) : ℂ) :=
        Finset.prod_coe_sort χ.conductor.infinitePart
          (fun w ↦ (Real.sign (embedding_of_isReal w.property (x : K)) : ℂ))

omit [NumberField K] in
private theorem realSign_mul (a b : ℝ) : Real.sign (a * b) = Real.sign a * Real.sign b := by
  rcases lt_trichotomy a 0 with ha | rfl | ha <;> rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [Real.sign_of_neg ha, Real.sign_of_neg hb, Real.sign_of_pos (mul_pos_of_neg_of_neg ha hb)]
    norm_num
  · simp
  · rw [Real.sign_of_neg ha, Real.sign_of_pos hb, Real.sign_of_neg (mul_neg_of_neg_of_pos ha hb)]
    norm_num
  · simp
  · simp
  · simp
  · rw [Real.sign_of_pos ha, Real.sign_of_neg hb, Real.sign_of_neg (mul_neg_of_pos_of_neg ha hb)]
    norm_num
  · simp
  · rw [Real.sign_of_pos ha, Real.sign_of_pos hb, Real.sign_of_pos (mul_pos ha hb)]; norm_num

omit [NumberField K] in
@[simp]
theorem realSignProd_mul (S : Finset {w : InfinitePlace K // w.IsReal}) (x y : K) :
    realSignProd S (x * y) = realSignProd S x * realSignProd S y := by
  simp only [realSignProd_def, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun w _ ↦ by rw [map_mul, realSign_mul, ofReal_mul]

omit [NumberField K] in
theorem realSignProd_sq (S : Finset {w : InfinitePlace K // w.IsReal}) {x : K}
    (hx : x ≠ 0) : realSignProd S x * realSignProd S x = 1 := by
  simp only [realSignProd_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun w _ ↦ ?_
  have hne : embedding_of_isReal w.property x ≠ 0 :=
    (map_ne_zero_iff _ (embedding_of_isReal w.property).injective).mpr hx
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [Real.sign_of_neg hlt]; norm_num
  · rw [Real.sign_of_pos hgt]; norm_num

omit [NumberField K] in
theorem norm_realSignProd (S : Finset {w : InfinitePlace K // w.IsReal}) {x : K}
    (hx : x ≠ 0) : ‖realSignProd S x‖ = 1 := by
  rw [realSignProd_def, norm_prod]
  refine Finset.prod_eq_one fun w _ ↦ ?_
  have hne : embedding_of_isReal w.property x ≠ 0 :=
    (map_ne_zero_iff _ (embedding_of_isReal w.property).injective).mpr hx
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [Real.sign_of_neg hlt]; simp
  · rw [Real.sign_of_pos hgt]; simp

private theorem mem_primeTo_of_sup {𝔪 : Modulus K} {𝔟 : Ideal (𝓞 K)}
    (h𝔟 : 𝔟 ≠ ⊥) (hcop : 𝔟 ⊔ 𝔪.finitePart = ⊤) : 𝔟 ∈ integralIdealsPrimeTo 𝔪 :=
  Modulus.mem_integralIdealsPrimeTo.mpr (Modulus.isCoprimeTo_iff_sup_eq_top.mpr ⟨h𝔟, hcop⟩)

private theorem rayClassRootNumber_aux_eq (χ : PrimitiveRayClassCharacter K)
    {y₁ y₂ : Kˣ} {𝔟₁ 𝔟₂ : Ideal (𝓞 K)}
    (h𝔟₁ : 𝔟₁ ≠ ⊥) (hcop₁ : 𝔟₁ ⊔ χ.conductor.finitePart = ⊤)
    (hy₁ : (y₁ : K) ∈ FractionalIdeal.dual ℤ ℚ
      (χ.conductor.finitePart : FractionalIdeal (𝓞 K)⁰ K))
    (heq₁ : FractionalIdeal.spanSingleton (𝓞 K)⁰ (y₁ : K) *
        (χ.conductor.finitePart : FractionalIdeal (𝓞 K)⁰ K) *
        (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) =
      (𝔟₁ : FractionalIdeal (𝓞 K)⁰ K))
    (h𝔟₂ : 𝔟₂ ≠ ⊥) (hcop₂ : 𝔟₂ ⊔ χ.conductor.finitePart = ⊤)
    (hy₂ : (y₂ : K) ∈ FractionalIdeal.dual ℤ ℚ
      (χ.conductor.finitePart : FractionalIdeal (𝓞 K)⁰ K))
    (heq₂ : FractionalIdeal.spanSingleton (𝓞 K)⁰ (y₂ : K) *
        (χ.conductor.finitePart : FractionalIdeal (𝓞 K)⁰ K) *
        (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) =
      (𝔟₂ : FractionalIdeal (𝓞 K)⁰ K)) :
    rayClassGaussSum χ (y₁ : K) hy₁ *
        (χ.character.onIdeals ⟨𝔟₁, mem_primeTo_of_sup h𝔟₁ hcop₁⟩ : ℂ) *
        realSignProd χ.conductor.infinitePart (y₁ : K) =
      rayClassGaussSum χ (y₂ : K) hy₂ *
        (χ.character.onIdeals ⟨𝔟₂, mem_primeTo_of_sup h𝔟₂ hcop₂⟩ : ℂ) *
        realSignProd χ.conductor.infinitePart (y₂ : K) := by
  let 𝔪 := χ.conductor; let 𝔣 := 𝔪.finitePart
  let b₁ : integralIdealsPrimeTo 𝔪 := ⟨𝔟₁, mem_primeTo_of_sup h𝔟₁ hcop₁⟩
  let b₂ : integralIdealsPrimeTo 𝔪 := ⟨𝔟₂, mem_primeTo_of_sup h𝔟₂ hcop₂⟩
  let q : Kˣ := y₁ * y₂⁻¹
  have hq_y₂ : (q : K) * (y₂ : K) = (y₁ : K) := by simp [q]
  have hspan_q : FractionalIdeal.spanSingleton (𝓞 K)⁰ (q : K) =
      (𝔟₁ : FractionalIdeal (𝓞 K)⁰ K) * (𝔟₂ : FractionalIdeal (𝓞 K)⁰ K)⁻¹ := by
    have h𝔟₂_ne : (𝔟₂ : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr h𝔟₂
    refine mul_right_cancel₀ h𝔟₂_ne ?_
    rw [mul_assoc, inv_mul_cancel₀ h𝔟₂_ne, mul_one, ← heq₂, ← heq₁]
    have hmul : FractionalIdeal.spanSingleton (𝓞 K)⁰ (q : K) *
        FractionalIdeal.spanSingleton (𝓞 K)⁰ (y₂ : K) =
        FractionalIdeal.spanSingleton (𝓞 K)⁰ (y₁ : K) := by
      rw [← map_mul (FractionalIdeal.spanSingleton (𝓞 K)⁰), hq_y₂]
    calc _ = (FractionalIdeal.spanSingleton (𝓞 K)⁰ (q : K) *
              FractionalIdeal.spanSingleton (𝓞 K)⁰ (y₂ : K)) *
              (𝔣 : FractionalIdeal (𝓞 K)⁰ K) *
              (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) := by ring
      _ = _ := by rw [hmul]
  have hq_mem : q ∈ primeToSubgroup 𝔪 := by
    rw [← NumberFieldArithmetic.toPrincipalIdeal_mem_idealsAway_iff]
    have hprod := Subgroup.mul_mem _
        (NumberFieldArithmetic.integralIdealsAwayHom K 𝔪.support b₁).property
      (Subgroup.inv_mem _ (NumberFieldArithmetic.integralIdealsAwayHom K 𝔪.support b₂).property)
    have heq_u : toPrincipalIdeal (R := 𝓞 K) (K := K) q =
        (NumberFieldArithmetic.integralIdealsAwayHom K 𝔪.support b₁ :
          (FractionalIdeal (𝓞 K)⁰ K)ˣ) *
        (NumberFieldArithmetic.integralIdealsAwayHom K 𝔪.support b₂ :
          (FractionalIdeal (𝓞 K)⁰ K)ˣ)⁻¹ := Units.ext <| by
      simpa [coe_toPrincipalIdeal, NumberFieldArithmetic.coe_integralIdealsAwayHom, b₁, b₂] using
        hspan_q
    rwa [heq_u]
  let q' : primeToSubgroup 𝔪 := ⟨q, hq_mem⟩
  have hcl_q : principalRayClass 𝔪 q' = idealClass 𝔪 b₁ * (idealClass 𝔪 b₂)⁻¹ := by
    rw [principalRayClass_apply, idealClass_apply, idealClass_apply, ← map_inv, ← map_mul]
    congr 1; apply Subtype.ext; apply Units.ext
    simpa [NumberFieldArithmetic.coe_principalIdealAway,
      NumberFieldArithmetic.coe_integralIdealsAwayHom, q', b₁, b₂] using hspan_q
  have hchar_q : ((χ.character.onIdeals b₁ : ℂˣ) : ℂ) =
      (finiteUnitChar χ.character (residueHom 𝔪 q') : ℂ) *
        realSignProd 𝔪.infinitePart (q : K) * ((χ.character.onIdeals b₂ : ℂˣ) : ℂ) := by
    have h := congrArg (fun c : RayClassGroup 𝔪 ↦ ((χ.character c : ℂˣ) : ℂ)) hcl_q
    rw [apply_principalRayClass, Units.val_mul,
      infiniteSignChar_modulusSignHom_eq_realSignProd] at h
    have h' : ((χ.character.onIdeals b₁ : ℂˣ) : ℂ) * (((χ.character.onIdeals b₂)⁻¹ : ℂˣ) : ℂ) =
        (finiteUnitChar χ.character (residueHom 𝔪 q') : ℂ) *
          realSignProd 𝔪.infinitePart (q : K) := by
      rw [RayClassCharacter.onIdeals_apply, RayClassCharacter.onIdeals_apply, ← Units.val_mul,
        ← map_inv, ← map_mul]; exact h.symm
    have hbc : (((χ.character.onIdeals b₂)⁻¹ : ℂˣ) : ℂ) *
        ((χ.character.onIdeals b₂ : ℂˣ) : ℂ) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    linear_combination ((χ.character.onIdeals b₂ : ℂˣ) : ℂ) * h' -
      ((χ.character.onIdeals b₁ : ℂˣ) : ℂ) * hbc
  obtain ⟨r, s, hs_sub, hq_rs⟩ :=
    Ideal.exists_algebraMap_eq_mul_and_sub_one_mem_of_valuation_le_one (K := K) 𝔣
      (x := (q : K)) (fun v hv ↦ (mem_primeToSubgroup.mp q'.property v
          (by simpa [𝔣, 𝔪] using hv)).le)
  have hres_r : (residueHom 𝔪 q' : 𝓞 K ⧸ 𝔣) = Ideal.Quotient.mk 𝔣 r := by
    rw [coe_residueHom, residue_eq q' hs_sub hq_rs]
  have hs_mk : Ideal.Quotient.mk 𝔣 s = 1 := by
    rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk 𝔣), ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hs_sub
  have hsy₁ : algebraMap (𝓞 K) K s * (y₁ : K) = algebraMap (𝓞 K) K r * (y₂ : K) := by
    rw [← hq_y₂, ← mul_assoc, ← hq_rs]
  have hgs : rayClassGaussSum χ (y₁ : K) hy₁ =
      (((finiteUnitChar χ.character (residueHom 𝔪 q'))⁻¹ : ℂˣ) : ℂ) *
        rayClassGaussSum χ (y₂ : K) hy₂ := by
    have h1 := rayClassGaussSum_mul χ hy₁ s
    have h2 := rayClassGaussSum_mul_of_isUnit χ hy₂ hres_r
    have heq_gs :
        rayClassGaussSum χ (algebraMap (𝓞 K) K s * (y₁ : K)) (algebraMap_mul_mem_dual hy₁ s) =
          rayClassGaussSum χ (algebraMap (𝓞 K) K r * (y₂ : K)) (algebraMap_mul_mem_dual hy₂ r) :=
      by congr 1
    rw [h1, h2, hs_mk, map_one, one_mul] at heq_gs; exact heq_gs
  have hu_cancel : (((finiteUnitChar χ.character (residueHom 𝔪 q'))⁻¹ : ℂˣ) : ℂ) *
      (finiteUnitChar χ.character (residueHom 𝔪 q') : ℂ) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hsign_y₁ : realSignProd 𝔪.infinitePart (q : K) * realSignProd 𝔪.infinitePart (y₁ : K) =
      realSignProd 𝔪.infinitePart (y₂ : K) := by
    rw [← hq_y₂, realSignProd_mul, ← mul_assoc, realSignProd_sq _ q.ne_zero, one_mul]
  rw [hgs, hchar_q]
  calc _ = ((((finiteUnitChar χ.character (residueHom 𝔪 q'))⁻¹ : ℂˣ) : ℂ) *
            (finiteUnitChar χ.character (residueHom 𝔪 q') : ℂ)) *
          rayClassGaussSum χ (y₂ : K) hy₂ * ((χ.character.onIdeals b₂ : ℂˣ) : ℂ) *
          (realSignProd 𝔪.infinitePart (q : K) * realSignProd 𝔪.infinitePart (y₁ : K)) := by ring
    _ = _ := by rw [hu_cancel, one_mul, hsign_y₁]

/-- **Canonical root number `W(χ)`** of a primitive ray class character `χ` of a number field `K`:
`(-I)^{#𝔪_∞} * (τ(χ, y₀) / √N(𝔣)) * χ(𝔟₀) * ∏_{w ∈ 𝔪_∞} sign_w(y₀)` for any primitive trace-dual
element `y₀ ∈ 𝔣⁻¹ 𝔇⁻¹` with `(y₀) 𝔣 𝔇 = 𝔟₀` coprime to `𝔣`. -/
def rayClassRootNumber (χ : PrimitiveRayClassCharacter K) : ℂ :=
  let h := exists_dual_mul_coprime χ.conductor.finitePart χ.conductor.finitePart_ne_bot
  let y₀ : Kˣ := h.choose
  let 𝔟₀ : Ideal (𝓞 K) := h.choose_spec.choose
  let hs := h.choose_spec.choose_spec
  (-Complex.I) ^ χ.conductor.infinitePart.card *
    (rayClassGaussSum χ (y₀ : K) hs.2.2.1 /
      (Real.sqrt (Ideal.absNorm χ.conductor.finitePart : ℝ) : ℂ)) *
    (χ.character.onIdeals ⟨𝔟₀, mem_primeTo_of_sup hs.1 hs.2.1⟩ : ℂ) *
    realSignProd χ.conductor.infinitePart (y₀ : K)

/-- Formula for `rayClassRootNumber χ` using any `(y₀, 𝔟₀)` with `(y₀) 𝔣 𝔇 = 𝔟₀` coprime to `𝔣`. -/
theorem rayClassRootNumber_eq (χ : PrimitiveRayClassCharacter K)
    {y₀ : Kˣ} {𝔟₀ : Ideal (𝓞 K)} (h𝔟₀ : 𝔟₀ ≠ ⊥)
    (hcop : 𝔟₀ ⊔ χ.conductor.finitePart = ⊤)
    (hy₀ : (y₀ : K) ∈ FractionalIdeal.dual ℤ ℚ
      (χ.conductor.finitePart : FractionalIdeal (𝓞 K)⁰ K))
    (heq : FractionalIdeal.spanSingleton (𝓞 K)⁰ (y₀ : K) *
        (χ.conductor.finitePart : FractionalIdeal (𝓞 K)⁰ K) *
        (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) =
      (𝔟₀ : FractionalIdeal (𝓞 K)⁰ K)) :
    rayClassRootNumber χ =
      (-Complex.I) ^ χ.conductor.infinitePart.card *
        (rayClassGaussSum χ (y₀ : K) hy₀ /
          (Real.sqrt (Ideal.absNorm χ.conductor.finitePart : ℝ) : ℂ)) *
        (χ.character.onIdeals
          ⟨𝔟₀, Modulus.mem_integralIdealsPrimeTo.mpr
            (Modulus.isCoprimeTo_iff_sup_eq_top.mpr ⟨h𝔟₀, hcop⟩)⟩ : ℂ) *
        ∏ w ∈ χ.conductor.infinitePart, (Real.sign (embedding_of_isReal w.property
            (y₀ : K)) : ℂ) := by
  have h := exists_dual_mul_coprime χ.conductor.finitePart χ.conductor.finitePart_ne_bot
  have hs := h.choose_spec.choose_spec
  have haux := rayClassRootNumber_aux_eq χ hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 h𝔟₀ hcop hy₀ heq
  change (-Complex.I) ^ χ.conductor.infinitePart.card *
      (rayClassGaussSum χ (h.choose : K) hs.2.2.1 /
        (Real.sqrt (Ideal.absNorm χ.conductor.finitePart : ℝ) : ℂ)) *
      (χ.character.onIdeals ⟨h.choose_spec.choose, mem_primeTo_of_sup hs.1 hs.2.1⟩ : ℂ) *
      realSignProd χ.conductor.infinitePart (h.choose : K) = _
  rw [← realSignProd_def]
  linear_combination
    ((-Complex.I) ^ χ.conductor.infinitePart.card /
      (Real.sqrt (Ideal.absNorm χ.conductor.finitePart : ℝ) : ℂ)) * haux

/-- The canonical root number of any primitive ray class character has absolute value `1`. -/
@[simp]
theorem norm_rayClassRootNumber (χ : PrimitiveRayClassCharacter K) :
    ‖rayClassRootNumber χ‖ = 1 := by
  obtain ⟨y₀, 𝔟₀, h𝔟₀, hcop, hy₀, heq⟩ :=
    exists_dual_mul_coprime χ.conductor.finitePart χ.conductor.finitePart_ne_bot
  have hprim := isPrimitive_traceAddChar_of_coprime hy₀ hcop heq
  have hsqrt : 0 < Real.sqrt (Ideal.absNorm χ.conductor.finitePart : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero
      (Ideal.absNorm_eq_zero_iff.not.mpr χ.conductor.finitePart_ne_bot)))
  rw [rayClassRootNumber_eq χ h𝔟₀ hcop hy₀ heq, ← realSignProd_def, norm_mul, norm_mul, norm_mul,
    norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul, norm_div,
    norm_rayClassGaussSum χ hy₀ hprim, Complex.norm_real, Real.norm_of_nonneg hsqrt.le,
    div_self hsqrt.ne', one_mul, RayClassCharacter.onIdeals_apply, norm_rayClassChar_val, one_mul,
    norm_realSignProd _ y₀.ne_zero]

/-- The canonical root number is nonzero. -/
theorem rayClassRootNumber_ne_zero (χ : PrimitiveRayClassCharacter K) :
    rayClassRootNumber χ ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_rayClassRootNumber]; exact one_ne_zero)

/-- Complex conjugation sends `W(χ)` to `W(χ⁻¹)`. -/
@[simp]
theorem conj_rayClassRootNumber (χ : PrimitiveRayClassCharacter K) :
    starRingEnd ℂ (rayClassRootNumber χ) = rayClassRootNumber χ⁻¹ := by
  obtain ⟨y₀, 𝔟₀, h𝔟₀, hcop, hy₀, heq⟩ :=
    exists_dual_mul_coprime χ.conductor.finitePart χ.conductor.finitePart_ne_bot
  rw [rayClassRootNumber_eq χ h𝔟₀ hcop hy₀ heq,
    rayClassRootNumber_eq χ⁻¹ h𝔟₀ hcop hy₀ heq]
  simp only [map_mul, map_pow, map_neg, Complex.conj_I, neg_neg, map_div₀, Complex.conj_ofReal,
    map_prod, PrimitiveRayClassCharacter.conductor_inv, PrimitiveRayClassCharacter.character_inv]
  rw [conj_rayClassGaussSum_eq_neg_one_pow χ hy₀, RayClassCharacter.onIdeals_apply,
    RayClassCharacter.onIdeals_apply, conj_rayClassChar_val, MonoidHom.inv_apply]
  have hI : Complex.I ^ χ.conductor.infinitePart.card *
      (-1 : ℂ) ^ χ.conductor.infinitePart.card = (-Complex.I) ^ χ.conductor.infinitePart.card := by
    rw [← mul_pow]; simp
  have hc : (((χ.character (idealClass χ.conductor
      ⟨𝔟₀, mem_primeTo_of_sup h𝔟₀ hcop⟩))⁻¹ : ℂˣ) : ℂ) =
      (((χ.character (idealClass χ⁻¹.conductor
      ⟨𝔟₀, mem_primeTo_of_sup h𝔟₀ hcop⟩))⁻¹ : ℂˣ) : ℂ) := rfl
  rw [hc]; linear_combination
    (rayClassGaussSum χ⁻¹ (y₀ : K) hy₀ /
      (Real.sqrt (Ideal.absNorm χ.conductor.finitePart : ℝ) : ℂ)) *
    (((χ.character (idealClass χ⁻¹.conductor ⟨𝔟₀, mem_primeTo_of_sup h𝔟₀ hcop⟩))⁻¹ : ℂˣ) : ℂ) *
    (∏ w ∈ χ.conductor.infinitePart, (Real.sign (embedding_of_isReal w.property (y₀ : K)) : ℂ)) * hI

/-- Functional-equation involution: `W(χ) * W(χ⁻¹) = 1`. -/
@[simp]
theorem rayClassRootNumber_mul_inv (χ : PrimitiveRayClassCharacter K) :
    rayClassRootNumber χ * rayClassRootNumber χ⁻¹ = 1 := by
  rw [← conj_rayClassRootNumber, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    norm_rayClassRootNumber, one_pow, ofReal_one]

/-- The inverse of `W(χ)` is `W(χ⁻¹)`. -/
@[simp]
theorem inv_rayClassRootNumber (χ : PrimitiveRayClassCharacter K) :
    (rayClassRootNumber χ)⁻¹ = rayClassRootNumber χ⁻¹ :=
  inv_eq_of_mul_eq_one_right (rayClassRootNumber_mul_inv χ)

/-- The trivial primitive ray class character has root number `1`. -/
@[simp]
theorem rayClassRootNumber_one :
    rayClassRootNumber (1 : PrimitiveRayClassCharacter K) = 1 := by
  obtain ⟨y₀, 𝔟₀, h𝔟₀, hcop, hy₀, heq⟩ :=
    exists_dual_mul_coprime (1 : PrimitiveRayClassCharacter K).conductor.finitePart
      (1 : PrimitiveRayClassCharacter K).conductor.finitePart_ne_bot
  rw [rayClassRootNumber_eq (1 : PrimitiveRayClassCharacter K) h𝔟₀ hcop hy₀ heq]
  have htop : (1 : PrimitiveRayClassCharacter K).conductor.finitePart = ⊤ := by simp
  have hemp : (1 : PrimitiveRayClassCharacter K).conductor.infinitePart = ∅ := by simp
  have habs : Ideal.absNorm (1 : PrimitiveRayClassCharacter K).conductor.finitePart = 1 := by
    rw [htop, Ideal.absNorm_top]
  have hsub : Subsingleton (𝓞 K ⧸ (1 : PrimitiveRayClassCharacter K).conductor.finitePart) := by
    rw [htop]; infer_instance
  have hgs : rayClassGaussSum (1 : PrimitiveRayClassCharacter K) (y₀ : K) hy₀ = 1 := by
    let _ : Fintype (𝓞 K ⧸ (1 : PrimitiveRayClassCharacter K).conductor.finitePart)ˣ :=
      Fintype.ofSubsingleton 1
    rw [rayClassGaussSum_eq_sum]
    have huniv : Finset.univ =
        ({1} : Finset (𝓞 K ⧸ (1 : PrimitiveRayClassCharacter K).conductor.finitePart)ˣ) :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ _, fun x _ ↦ Subsingleton.elim x 1⟩
    rw [huniv, Finset.sum_singleton]
    have h1 : (1 : (𝓞 K ⧸ (1 : PrimitiveRayClassCharacter K).conductor.finitePart)ˣ).val = 0 :=
      Subsingleton.elim _ _
    rw [PrimitiveRayClassCharacter.character_one, finiteUnitChar_one, MonoidHom.one_apply,
      Units.val_one, one_mul, h1, AddChar.map_zero_eq_one]
  rw [hemp, Finset.card_empty, pow_zero, one_mul, hgs, habs, Nat.cast_one, Real.sqrt_one,
    ofReal_one, div_one, PrimitiveRayClassCharacter.character_one, RayClassCharacter.onIdeals_apply,
    MonoidHom.one_apply, Units.val_one, one_mul, Finset.prod_empty, mul_one]

omit [NumberField K] in
/-- Chinese-remainder representative: for coprime ideals `𝔞 ≠ ⊥` and `𝔣`, there is nonzero
`α ∈ 𝔞` with `α ≡ 1 (mod 𝔣)`. -/
theorem exists_ne_zero_mem_and_sub_one_mem {𝔞 𝔣 : Ideal (𝓞 K)}
    (h𝔞 : 𝔞 ≠ ⊥) (hcop : 𝔞 ⊔ 𝔣 = ⊤) : ∃ α : 𝓞 K, α ≠ 0 ∧ α ∈ 𝔞 ∧ α - 1 ∈ 𝔣 := by
  by_cases htop : 𝔣 = ⊤
  · obtain ⟨α, hα_mem, hα_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h𝔞
    exact ⟨α, hα_ne, hα_mem, htop ▸ Submodule.mem_top⟩
  · obtain ⟨α, hα_mem, f, hf_mem, hαf⟩ :=
      Submodule.mem_sup.mp (hcop ▸ Submodule.mem_top : (1 : 𝓞 K) ∈ 𝔞 ⊔ 𝔣)
    refine ⟨α, fun h0 ↦ ?_, hα_mem, ?_⟩
    · rw [h0, zero_add] at hαf
      exact htop (Ideal.eq_top_of_isUnit_mem 𝔣 (hαf ▸ hf_mem) isUnit_one)
    · rw [show α - 1 = -f by linear_combination hαf]; exact 𝔣.neg_mem hf_mem

private theorem onIdeals_mul_cofactor_eq_realSignProd (χ : PrimitiveRayClassCharacter K)
    (𝔞 : integralIdealsPrimeTo χ.conductor) {α : 𝓞 K} (hα_ne : α ≠ 0)
    (hα_mem : α ∈ (𝔞 : Ideal (𝓞 K))) (hα_sub : α - 1 ∈ χ.conductor.finitePart) :
    ∃ 𝔠 : integralIdealsPrimeTo χ.conductor,
      Ideal.span {α} = (𝔞 : Ideal (𝓞 K)) * (𝔠 : Ideal (𝓞 K)) ∧
      ((χ.character.onIdeals 𝔞 : ℂˣ) : ℂ) * ((χ.character.onIdeals 𝔠 : ℂˣ) : ℂ) =
        realSignProd χ.conductor.infinitePart (algebraMap (𝓞 K) K α) := by
  let 𝔪 := χ.conductor; let 𝔣 := 𝔪.finitePart
  have hα_mk : Ideal.Quotient.mk 𝔣 α = 1 := by
    rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk 𝔣), ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hα_sub
  obtain ⟨𝔠, h𝔠_eq⟩ := Ideal.dvd_iff_le.mpr
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hα_mem))
  have hα_cop : 𝔪.IsCoprimeTo (Ideal.span {α}) :=
    (isUnit_mk_iff_isCoprimeTo 𝔪 hα_ne).mp (by rw [hα_mk]; exact isUnit_one)
  have h𝔠_cop : 𝔪.IsCoprimeTo 𝔠 := by
    have hp : Ideal.IsPrimeTo ((𝔞 : Ideal (𝓞 K)) * 𝔠) (𝔪.support : Set _) :=
      Ideal.isPrimeTo_iff.mpr (Modulus.isCoprimeTo_iff.mp (h𝔠_eq ▸ hα_cop))
    exact Modulus.isCoprimeTo_iff.mpr (Ideal.isPrimeTo_iff.mp (Ideal.isPrimeTo_mul_iff.mp hp).2)
  have hαK : algebraMap (𝓞 K) K α ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr hα_ne
  refine ⟨⟨𝔠, Modulus.mem_integralIdealsPrimeTo.mpr h𝔠_cop⟩, h𝔠_eq, ?_⟩
  have hmul : (⟨Ideal.span {α}, Modulus.mem_integralIdealsPrimeTo.mpr hα_cop⟩ :
      integralIdealsPrimeTo 𝔪) = 𝔞 * ⟨𝔠, Modulus.mem_integralIdealsPrimeTo.mpr h𝔠_cop⟩ :=
    Subtype.ext h𝔠_eq
  have hon := onIdeals_span_singleton χ.character (Modulus.mem_integralIdealsPrimeTo.mpr hα_cop)
    hαK 1 (by simpa [𝔣, 𝔪] using hα_mk.symm)
  rw [hmul, map_mul, map_one, one_mul] at hon
  have hcast : ((χ.character.onIdeals 𝔞 : ℂˣ) : ℂ) *
      ((χ.character.onIdeals ⟨𝔠, Modulus.mem_integralIdealsPrimeTo.mpr h𝔠_cop⟩ : ℂˣ) : ℂ) =
      (infiniteSignChar χ.character (modulusSignHom 𝔪 (Units.mk0 (algebraMap (𝓞 K) K α) hαK)) :
        ℂ) := by exact_mod_cast hon
  rw [hcast, infiniteSignChar_modulusSignHom_eq_realSignProd]; rfl

/-- **Ideal-class dual Gauss-sum identity**: for prime-to ideals `𝔞, 𝔞'` and `z₀ ∈ Kˣ` with
`(z₀) * 𝔞 * 𝔞' * 𝔣 * 𝔇 = 1`, nonzero `α ∈ 𝔞` with `α - 1 ∈ 𝔣`, and any `b ∈ 𝔞'`, the dual Gauss
sum factors into `rayClassRootNumber χ * χ⁻¹(𝔞')⁻¹ * χ_f⁻¹(b mod 𝔣)`. -/
theorem dual_rayClassGaussSum_identity (χ : PrimitiveRayClassCharacter K)
    (𝔞 𝔞' : integralIdealsPrimeTo χ.conductor) (z₀ : Kˣ)
    (hz₀ : FractionalIdeal.spanSingleton (𝓞 K)⁰ (z₀ : K) *
        ((𝔞 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) *
        ((𝔞' : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) *
        (χ.conductor.finitePart : FractionalIdeal (𝓞 K)⁰ K) *
        (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) = 1)
    {α : 𝓞 K} (hα_ne : α ≠ 0) (hα_mem : α ∈ (𝔞 : Ideal (𝓞 K)))
    (hα_sub : α - 1 ∈ χ.conductor.finitePart)
    {b : 𝓞 K} (hb_mem : b ∈ (𝔞' : Ideal (𝓞 K)))
    (habz : algebraMap (𝓞 K) K α * (algebraMap (𝓞 K) K b * (z₀ : K)) ∈
      FractionalIdeal.dual ℤ ℚ (χ.conductor.finitePart : FractionalIdeal (𝓞 K)⁰ K)) :
    ((χ.character.onIdeals 𝔞 : ℂˣ) : ℂ)⁻¹ *
        (-Complex.I) ^ χ.conductor.infinitePart.card *
        (rayClassGaussSum χ (algebraMap (𝓞 K) K α * (algebraMap (𝓞 K) K b * (z₀ : K))) habz /
          (Real.sqrt (Ideal.absNorm χ.conductor.finitePart : ℝ) : ℂ)) *
        realSignProd χ.conductor.infinitePart (z₀ : K) =
      rayClassRootNumber χ * ((χ⁻¹.character.onIdeals 𝔞' : ℂˣ) : ℂ)⁻¹ *
        finiteMulChar χ⁻¹.character (Ideal.Quotient.mk χ.conductor.finitePart b) := by
  let 𝔪 := χ.conductor; let 𝔣 := 𝔪.finitePart
  let FI := FractionalIdeal (𝓞 K)⁰ K
  let sp : K →*₀ FI := FractionalIdeal.spanSingleton (𝓞 K)⁰
  have h𝔞'_cop :=
      Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp 𝔞'.property)
  obtain ⟨α', hα'_ne, hα'_mem, hα'_sub⟩ := exists_ne_zero_mem_and_sub_one_mem h𝔞'_cop.1 h𝔞'_cop.2
  obtain ⟨𝔠, h𝔠_eq, hchar_α⟩ := onIdeals_mul_cofactor_eq_realSignProd χ 𝔞 hα_ne hα_mem hα_sub
  obtain ⟨𝔠', h𝔠'_eq, hchar_α'⟩ := onIdeals_mul_cofactor_eq_realSignProd χ 𝔞' hα'_ne hα'_mem hα'_sub
  have h𝔠𝔠'_sup := Modulus.isCoprimeTo_iff_sup_eq_top.mp
    (Modulus.mem_integralIdealsPrimeTo.mp (𝔠 * 𝔠').property)
  have hαK : algebraMap (𝓞 K) K α ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr hα_ne
  have hα'K : algebraMap (𝓞 K) K α' ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr hα'_ne
  let y₀ : Kˣ := Units.mk0 (algebraMap (𝓞 K) K α * algebraMap (𝓞 K) K α' * (z₀ : K))
    (mul_ne_zero (mul_ne_zero hαK hα'K) z₀.ne_zero)
  have hy₀_mul : sp (y₀ : K) * (𝔣 : FI) * (differentIdeal ℤ (𝓞 K) : FI) =
      (((𝔠 * 𝔠' : integralIdealsPrimeTo 𝔪) : Ideal (𝓞 K)) : FI) := by
    have h1 : sp (algebraMap (𝓞 K) K α) =
        ((𝔞 : Ideal (𝓞 K)) : FI) * ((𝔠 : Ideal (𝓞 K)) : FI) := by
      rw [← FractionalIdeal.coeIdeal_span_singleton, h𝔠_eq, FractionalIdeal.coeIdeal_mul]
    have h2 : sp (algebraMap (𝓞 K) K α') =
        ((𝔞' : Ideal (𝓞 K)) : FI) * ((𝔠' : Ideal (𝓞 K)) : FI) := by
      rw [← FractionalIdeal.coeIdeal_span_singleton, h𝔠'_eq, FractionalIdeal.coeIdeal_mul]
    have hy : sp (y₀ : K) =
        sp (algebraMap (𝓞 K) K α) * sp (algebraMap (𝓞 K) K α') * sp (z₀ : K) := by
      change sp (algebraMap (𝓞 K) K α * algebraMap (𝓞 K) K α' * (z₀ : K)) = _
      rw [map_mul sp, map_mul sp]
    rw [hy, h1, h2, Submonoid.coe_mul, FractionalIdeal.coeIdeal_mul]
    calc _ = (sp (z₀ : K) * ((𝔞 : Ideal (𝓞 K)) : FI) * ((𝔞' : Ideal (𝓞 K)) : FI) * (𝔣 : FI) *
              (differentIdeal ℤ (𝓞 K) : FI)) *
              (((𝔠 : Ideal (𝓞 K)) : FI) * ((𝔠' : Ideal (𝓞 K)) : FI)) := by ring
      _ = _ := by rw [hz₀, one_mul]
  have hD_ne : FractionalIdeal.dual ℤ ℚ (1 : FI) ≠ 0 := FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero
  have hy₀_dual : (y₀ : K) ∈ FractionalIdeal.dual ℤ ℚ (𝔣 : FI) := by
    rw [← FractionalIdeal.spanSingleton_le_iff_mem, FractionalIdeal.dual_eq_mul_inv ℤ ℚ]
    have hF_ne : (𝔣 : FI) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr 𝔪.finitePart_ne_bot
    have hle : sp (y₀ : K) * (𝔣 : FI) * (FractionalIdeal.dual ℤ ℚ (1 : FI))⁻¹ ≤ 1 := by
      rw [← coeIdeal_differentIdeal ℤ ℚ K (𝓞 K), hy₀_mul]; exact FractionalIdeal.coeIdeal_le_one
    have hrew : sp (y₀ : K) = (sp (y₀ : K) * (𝔣 : FI) * (FractionalIdeal.dual ℤ ℚ (1 : FI))⁻¹) *
        (FractionalIdeal.dual ℤ ℚ (1 : FI) * (𝔣 : FI)⁻¹) := by
      calc sp (y₀ : K) = sp (y₀ : K) * ((𝔣 : FI) * (𝔣 : FI)⁻¹) *
              ((FractionalIdeal.dual ℤ ℚ (1 : FI))⁻¹ * FractionalIdeal.dual ℤ ℚ (1 : FI)) := by
            rw [mul_inv_cancel₀ hF_ne, inv_mul_cancel₀ hD_ne, mul_one, mul_one]
        _ = _ := by ring
    rw [hrew]; simpa only [one_mul] using mul_le_mul_left hle _
  have hdiff_dual : algebraMap (𝓞 K) K α * (algebraMap (𝓞 K) K b * (z₀ : K)) -
      algebraMap (𝓞 K) K b * (y₀ : K) ∈ FractionalIdeal.dual ℤ ℚ (1 : FI) := by
    have hdiff_eq : algebraMap (𝓞 K) K α * (algebraMap (𝓞 K) K b * (z₀ : K)) -
        algebraMap (𝓞 K) K b * (y₀ : K) =
        algebraMap (𝓞 K) K (1 - α') * algebraMap (𝓞 K) K α * algebraMap (𝓞 K) K b * (z₀ : K) := by
      change algebraMap (𝓞 K) K α * (algebraMap (𝓞 K) K b * (z₀ : K)) -
          algebraMap (𝓞 K) K b * (algebraMap (𝓞 K) K α * algebraMap (𝓞 K) K α' * (z₀ : K)) = _
      rw [map_sub, map_one]; ring
    rw [hdiff_eq, ← FractionalIdeal.spanSingleton_le_iff_mem]
    have hmem_le {x : 𝓞 K} {I : Ideal (𝓞 K)} (hx : x ∈ I) : sp (algebraMap (𝓞 K) K x) ≤ (I : FI) :=
      by rw [← FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.coeIdeal_le_coeIdeal,
          Ideal.span_le]; exact Set.singleton_subset_iff.mpr hx
    have hprod_le : sp (algebraMap (𝓞 K) K (1 - α') * algebraMap (𝓞 K) K α *
        algebraMap (𝓞 K) K b * (z₀ : K)) * (FractionalIdeal.dual ℤ ℚ (1 : FI))⁻¹ ≤ 1 := by
      rw [← coeIdeal_differentIdeal ℤ ℚ K (𝓞 K), map_mul sp, map_mul sp, map_mul sp]
      have h1 := hmem_le (show 1 - α' ∈ 𝔣 by simpa only [neg_sub] using 𝔣.neg_mem hα'_sub)
      have h2 := hmem_le hα_mem; have h3 := hmem_le hb_mem
      calc _ ≤ (𝔣 : FI) * ((𝔞 : Ideal (𝓞 K)) : FI) * ((𝔞' : Ideal (𝓞 K)) : FI) *
              sp (z₀ : K) * (differentIdeal ℤ (𝓞 K) : FI) := by gcongr
        _ = 1 := by rw [← hz₀]; ring
    have hrew : sp (algebraMap (𝓞 K) K (1 - α') * algebraMap (𝓞 K) K α *
        algebraMap (𝓞 K) K b * (z₀ : K)) =
        (sp (algebraMap (𝓞 K) K (1 - α') * algebraMap (𝓞 K) K α *
          algebraMap (𝓞 K) K b * (z₀ : K)) * (FractionalIdeal.dual ℤ ℚ (1 : FI))⁻¹) *
        FractionalIdeal.dual ℤ ℚ (1 : FI) := by
      calc sp _ = sp _ * ((FractionalIdeal.dual ℤ ℚ (1 : FI))⁻¹ *
              FractionalIdeal.dual ℤ ℚ (1 : FI)) := by rw [inv_mul_cancel₀ hD_ne, mul_one]
        _ = _ := by ring
    rw [hrew]; simpa only [one_mul] using mul_le_mul_left hprod_le _
  have hgs_eq :
      rayClassGaussSum χ (algebraMap (𝓞 K) K α * (algebraMap (𝓞 K) K b * (z₀ : K))) habz =
        finiteMulChar χ⁻¹.character (Ideal.Quotient.mk 𝔣 b) *
          rayClassGaussSum χ (y₀ : K) hy₀_dual := by
    rw [rayClassGaussSum_eq_of_sub_mem_dual_one χ habz (algebraMap_mul_mem_dual hy₀_dual b)
      hdiff_dual, rayClassGaussSum_mul χ hy₀_dual b, PrimitiveRayClassCharacter.character_inv,
      finiteMulChar_inv]
  have hW := rayClassRootNumber_eq χ h𝔠𝔠'_sup.1 h𝔠𝔠'_sup.2 hy₀_dual hy₀_mul
  rw [← realSignProd_def] at hW
  have hchar_cc' : ((χ.character.onIdeals
      ⟨((𝔠 * 𝔠' : integralIdealsPrimeTo 𝔪) : Ideal (𝓞 K)),
        mem_primeTo_of_sup h𝔠𝔠'_sup.1 h𝔠𝔠'_sup.2⟩ : ℂˣ) : ℂ) =
      ((χ.character.onIdeals 𝔠 : ℂˣ) : ℂ) * ((χ.character.onIdeals 𝔠' : ℂˣ) : ℂ) := by
    rw [← Units.val_mul, ← map_mul]
  have hinv_a' : ((χ⁻¹.character.onIdeals 𝔞' : ℂˣ) : ℂ)⁻¹ = ((χ.character.onIdeals 𝔞' : ℂˣ) : ℂ) :=
    by rw [PrimitiveRayClassCharacter.character_inv, RayClassCharacter.onIdeals_apply,
        RayClassCharacter.onIdeals_apply, MonoidHom.inv_apply, Units.val_inv_eq_inv_val, inv_inv]
       rfl
  have hsign_y₀ : realSignProd 𝔪.infinitePart (y₀ : K) =
      realSignProd 𝔪.infinitePart (algebraMap (𝓞 K) K α) *
      realSignProd 𝔪.infinitePart (algebraMap (𝓞 K) K α') *
      realSignProd 𝔪.infinitePart (z₀ : K) := by
    change realSignProd 𝔪.infinitePart (algebraMap (𝓞 K) K α * algebraMap (𝓞 K) K α' * (z₀ : K)) = _
    rw [realSignProd_mul, realSignProd_mul]
  have hprod_cancel : ((χ.character.onIdeals 𝔠 : ℂˣ) : ℂ) * ((χ.character.onIdeals 𝔠' : ℂˣ) : ℂ) *
      ((χ.character.onIdeals 𝔞' : ℂˣ) : ℂ) * realSignProd 𝔪.infinitePart (y₀ : K) =
      ((χ.character.onIdeals 𝔞 : ℂˣ) : ℂ)⁻¹ * realSignProd 𝔪.infinitePart (z₀ : K) := by
    have hα_ne0 : ((χ.character.onIdeals 𝔞 : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
    refine mul_left_cancel₀ hα_ne0 ?_
    rw [hsign_y₀]
    calc _ = (((χ.character.onIdeals 𝔞 : ℂˣ) : ℂ) * ((χ.character.onIdeals 𝔠 : ℂˣ) : ℂ) *
              realSignProd 𝔪.infinitePart (algebraMap (𝓞 K) K α)) *
            (((χ.character.onIdeals 𝔞' : ℂˣ) : ℂ) * ((χ.character.onIdeals 𝔠' : ℂˣ) : ℂ) *
              realSignProd 𝔪.infinitePart (algebraMap (𝓞 K) K α')) *
            realSignProd 𝔪.infinitePart (z₀ : K) := by ring
      _ = realSignProd 𝔪.infinitePart (z₀ : K) := by
            rw [hchar_α, hchar_α', realSignProd_sq _ hαK, realSignProd_sq _ hα'K, one_mul, one_mul]
      _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hα_ne0, one_mul]
  rw [hgs_eq, hW, hchar_cc', hinv_a']
  linear_combination (-Complex.I) ^ 𝔪.infinitePart.card *
    (rayClassGaussSum χ (y₀ : K) hy₀_dual / (Real.sqrt (Ideal.absNorm 𝔣 : ℝ) : ℂ)) *
    finiteMulChar χ⁻¹.character (Ideal.Quotient.mk 𝔣 b) * hprod_cancel.symm

end TauCeti.LFunctions
