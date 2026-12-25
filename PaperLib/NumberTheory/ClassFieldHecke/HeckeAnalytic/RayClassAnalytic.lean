/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.RayClassUnfolding
public import PaperLib.NumberTheory.LSeries.Uncompleted
public import TauCeti.NumberTheory.LFunctions.Data.Growth
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Basic
public import TauCeti.NumberTheory.LFunctions.Hecke.Basic
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.FiniteOrder

import PaperLib.NumberTheory.ClassFieldHecke.ArtinLFunction
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.LogDeriv
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
import TauCeti.NumberTheory.LFunctions.GammaFactor.Order
import TauCeti.NumberTheory.NumberField.DedekindZeta
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Completed

/-!
# Global Hecke–Tate Continuation and `AnalyticLFunctionData` for Ray Class Characters

This module constructs the canonical `AnalyticLFunctionData` record `rayClassLFunctionData χ`
attached to any primitive ray class character `χ : PrimitiveRayClassCharacter K` of an arbitrary
number field `K`, and proves its Dirichlet agreement, global meromorphic continuation with exact
polar divisor, functional equation with unit-modulus root number, average coefficient growth,
finite order (`OrderLE · 1`), and identification with `heckeLFunctionC` and `dedekindZetaC`.

## Main definitions

* `TauCeti.LFunctions.rayClassLFunctionData`: the `AnalyticLFunctionData` record of `χ`.

## Main results

* `TauCeti.LFunctions.rayClassLFunctionData_hasDirichletAgreement`,
  `TauCeti.LFunctions.rayClassLFunctionData_hasMeromorphicContinuation`,
  `TauCeti.LFunctions.rayClassLFunctionData_hasFunctionalEquation`,
  `TauCeti.LFunctions.rayClassLFunctionData_hasAverageCoefficientGrowth`,
  `TauCeti.LFunctions.rayClassLFunctionData_isFiniteOrder`.
* `TauCeti.LFunctions.heckeTate_rayClass_continuation`: bundled global Hecke–Tate continuation
  package for primitive ray class characters.
* `TauCeti.LFunctions.analyticOnNhd_dedekindZetaC_compl_one`,
  
  `TauCeti.LFunctions.differentiable_heckeLFunctionC`,
  `TauCeti.LFunctions.heckeLFunctionC_eq_LSeries`.
-/

public noncomputable section

open Complex Filter Set NumberField NumberField.InfinitePlace TauCeti.GlobalNumberFields
open scoped BigOperators ComplexConjugate Topology

namespace TauCeti.LFunctions

open PaperLib.LSeries

attribute [local instance] Classical.propDecidable

variable {K : Type*} [Field K] [NumberField K]

/-! ### 1. `AnalyticLFunctionData` record and basic accessors -/

/-- The completed L-function record `AnalyticLFunctionData` attached to a primitive ray class
character `χ : PrimitiveRayClassCharacter K`. -/
def rayClassLFunctionData (χ : PrimitiveRayClassCharacter K) : AnalyticLFunctionData where
  coeff := TauCeti.normCoeff K χ.character.toUnitaryIdealWeight.toIdealArithmeticFunction
  conductor := ⟨(NumberField.discr K).natAbs * Ideal.absNorm χ.conductor.finitePart,
    mul_pos (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K))
      (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr χ.conductor.finitePart_ne_bot))⟩
  gammaR := Multiset.replicate (nrRealPlaces K - χ.conductor.infinitePart.card) 0 +
    Multiset.replicate χ.conductor.infinitePart.card 1
  gammaC := Multiset.replicate (nrComplexPlaces K) 0
  rootNumber := rayClassRootNumber χ
  completed := (rayClassFEPair χ).Λ
  polarOrder := if χ = 1 then Finsupp.single 0 1 + Finsupp.single 1 1 else 0

@[simp]
theorem rayClassLFunctionData_coeff (χ : PrimitiveRayClassCharacter K) :
    (rayClassLFunctionData χ).coeff =
      TauCeti.normCoeff K χ.character.toUnitaryIdealWeight.toIdealArithmeticFunction := by rfl

@[simp]
theorem rayClassLFunctionData_conductor (χ : PrimitiveRayClassCharacter K) :
    ((rayClassLFunctionData χ).conductor : ℕ) =
      (NumberField.discr K).natAbs * Ideal.absNorm χ.conductor.finitePart := by rfl

@[simp]
theorem rayClassLFunctionData_gammaR (χ : PrimitiveRayClassCharacter K) :
    (rayClassLFunctionData χ).gammaR =
      Multiset.replicate (nrRealPlaces K - χ.conductor.infinitePart.card) 0 +
        Multiset.replicate χ.conductor.infinitePart.card 1 := by rfl

@[simp]
theorem rayClassLFunctionData_gammaC (χ : PrimitiveRayClassCharacter K) :
    (rayClassLFunctionData χ).gammaC = Multiset.replicate (nrComplexPlaces K) 0 := by rfl

@[simp]
theorem rayClassLFunctionData_rootNumber (χ : PrimitiveRayClassCharacter K) :
    (rayClassLFunctionData χ).rootNumber = rayClassRootNumber χ := by rfl

@[simp]
theorem rayClassLFunctionData_completed (χ : PrimitiveRayClassCharacter K) :
    (rayClassLFunctionData χ).completed = (rayClassFEPair χ).Λ := by rfl

@[simp]
theorem rayClassLFunctionData_polarOrder (χ : PrimitiveRayClassCharacter K) :
    (rayClassLFunctionData χ).polarOrder =
      if χ = 1 then Finsupp.single 0 1 + Finsupp.single 1 1 else 0 := by rfl

theorem primitive_character_eq_one_iff (χ : PrimitiveRayClassCharacter K) :
    χ.character = 1 ↔ χ = 1 :=
  PrimitiveRayClassCharacter.character_eq_one_iff χ

private theorem infinitePart_card_le_nrRealPlaces (χ : PrimitiveRayClassCharacter K) :
    χ.conductor.infinitePart.card ≤ nrRealPlaces K := by
  have h1 : χ.conductor.infinitePart.card ≤ Fintype.card {w : InfinitePlace K // w.IsReal} :=
    Finset.card_le_univ _
  simpa [nrRealPlaces, Nat.card_eq_fintype_card] using h1

@[simp]
theorem rayClassLFunctionData_degree (χ : PrimitiveRayClassCharacter K) :
    (rayClassLFunctionData χ).degree = Module.finrank ℚ K := by
  rw [AnalyticLFunctionData.degree_def, rayClassLFunctionData_gammaR, rayClassLFunctionData_gammaC,
    Multiset.card_add, Multiset.card_replicate, Multiset.card_replicate, Multiset.card_replicate,
    Nat.sub_add_cancel (infinitePart_card_le_nrRealPlaces χ)]
  simpa [nrRealPlaces, nrComplexPlaces, Nat.card_eq_fintype_card] using
    NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K

@[simp]
theorem rayClassLFunctionData_gammaFactor (χ : PrimitiveRayClassCharacter K) (s : ℂ) :
    (rayClassLFunctionData χ).gammaFactor s =
      Gammaℝ s ^ (nrRealPlaces K - χ.conductor.infinitePart.card) *
        Gammaℝ (s + 1) ^ χ.conductor.infinitePart.card *
        Gammaℂ s ^ nrComplexPlaces K := by
  rw [AnalyticLFunctionData.gammaFactor_def, rayClassLFunctionData_gammaR,
    rayClassLFunctionData_gammaC]
  simp [Multiset.map_add, Multiset.prod_add, Multiset.map_replicate, Multiset.prod_replicate]

theorem rayClassLFunctionData_gammaFactor_ne_zero (χ : PrimitiveRayClassCharacter K)
    {s : ℂ} (hs : 0 < s.re) : (rayClassLFunctionData χ).gammaFactor s ≠ 0 := by
  rw [rayClassLFunctionData_gammaFactor]
  have hs1 : 0 < (s + 1).re := by simp; linarith
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (Gammaℝ_ne_zero_of_re_pos hs))
    (pow_ne_zero _ (Gammaℝ_ne_zero_of_re_pos hs1)))
    (pow_ne_zero _ (Gammaℂ_ne_zero_of_re_pos hs))

/-! ### 2. Dirichlet agreement, meromorphic continuation, functional equation, finite order -/

/-- `rayClassLFunctionData χ` agrees with the Dirichlet series of `χ` on `Re s > 1`. -/
theorem rayClassLFunctionData_hasDirichletAgreement (χ : PrimitiveRayClassCharacter K) :
    (rayClassLFunctionData χ).HasDirichletAgreement where
  coeff_one := by
    rw [rayClassLFunctionData_coeff, TauCeti.normCoeff_apply_one,
      TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_apply]
    exact map_one _
  degree_pos := by
    rw [rayClassLFunctionData_degree]
    exact Module.finrank_pos
  completed_eq s hs := by
    rw [rayClassLFunctionData_completed, rayClassLFunctionData_conductor,
      rayClassLFunctionData_gammaFactor, rayClassLFunctionData_coeff]
    exact rayClassFEPair_Λ_eq_dirichlet χ hs

/-- `rayClassLFunctionData χ` has meromorphic continuation to `ℂ` with exact polar divisor
`0` (for `χ ≠ 1`) or `single 0 1 + single 1 1` (for `χ = 1`). -/
theorem rayClassLFunctionData_hasMeromorphicContinuation (χ : PrimitiveRayClassCharacter K) :
    (rayClassLFunctionData χ).HasMeromorphicContinuation := by
  have hΛ₀_diff : Differentiable ℂ (rayClassFEPair χ).Λ₀ := (rayClassFEPair χ).differentiable_Λ₀
  by_cases h1 : χ = 1
  · subst h1
    let f₀ : ℂ := (rayClassFEPair (1 : PrimitiveRayClassCharacter K)).f₀
    let εg₀ : ℂ := (rayClassFEPair (1 : PrimitiveRayClassCharacter K)).ε *
      (rayClassFEPair (1 : PrimitiveRayClassCharacter K)).g₀
    have hf₀_ne : f₀ ≠ 0 := by
      dsimp only [f₀]; rw [rayClassFEPair_f₀]
      exact mul_ne_zero two_ne_zero rayClassKernelConst_one_ne_zero
    have hεg₀_ne : εg₀ ≠ 0 := by
      dsimp only [εg₀]; rw [rayClassFEPair_ε, rayClassFEPair_g₀, PrimitiveRayClassCharacter.inv_one]
      exact mul_ne_zero (rayClassRootNumber_ne_zero _)
        (mul_ne_zero two_ne_zero rayClassKernelConst_one_ne_zero)
    have hΛ_eq (z : ℂ) : (rayClassFEPair (1 : PrimitiveRayClassCharacter K)).Λ z =
        (rayClassFEPair (1 : PrimitiveRayClassCharacter K)).Λ₀ z -
          f₀ * z⁻¹ + εg₀ * (z - 1)⁻¹ := by
      rw [WeakFEPair.Λ, rayClassFEPair_k]
      simp only [f₀, εg₀, smul_eq_mul, Complex.ofReal_one]
      have hneg : (1 - z)⁻¹ = -(z - 1)⁻¹ := by
        rw [show 1 - z = -(z - 1) by ring, inv_neg]
      rw [div_eq_mul_inv, div_eq_mul_inv, hneg]; ring
    have hmer : Meromorphic (rayClassFEPair (1 : PrimitiveRayClassCharacter K)).Λ := by
      intro z
      have heq : (rayClassFEPair (1 : PrimitiveRayClassCharacter K)).Λ =
          fun w ↦ (rayClassFEPair (1 : PrimitiveRayClassCharacter K)).Λ₀ w -
            f₀ * w⁻¹ + εg₀ * (w - 1)⁻¹ := funext hΛ_eq
      rw [heq]
      exact ((hΛ₀_diff.analyticAt z).meromorphicAt.sub
        (analyticAt_const.meromorphicAt.mul (analyticAt_id (𝕜 := ℂ)).meromorphicAt.inv)).add
        (analyticAt_const.meromorphicAt.mul
          ((analyticAt_id (𝕜 := ℂ)).sub analyticAt_const).meromorphicAt.inv)
    have hord_pole (c a : ℂ) (hc : c ≠ 0) :
        meromorphicOrderAt (fun w : ℂ ↦ c * (w - a)⁻¹) a = (-1 : ℤ) := by
      have h1 : MeromorphicAt (fun _ : ℂ ↦ c) a := analyticAt_const.meromorphicAt
      have h2 : MeromorphicAt (fun w : ℂ ↦ (w - a)⁻¹) a :=
        ((analyticAt_id (𝕜 := ℂ)).sub analyticAt_const).meromorphicAt.inv
      rw [fun_meromorphicOrderAt_mul h1 h2, meromorphicOrderAt_const,
        ite_eq_right (fun h ↦ (hc h).elim), zero_add]
      change meromorphicOrderAt (fun w : ℂ ↦ w - a)⁻¹ a = (-1 : ℤ)
      rw [meromorphicOrderAt_inv, meromorphicOrderAt_id_sub_const]
      rfl
    refine ⟨hmer, ?_, ?_⟩
    · intro p hp
      simp only [rayClassLFunctionData_polarOrder, ↓reduceIte] at hp ⊢
      by_cases hp0 : p = 0
      · subst hp0
        simp only [add_apply, Finsupp.single_apply, ↓reduceIte, zero_ne_one, add_zero,
          Nat.cast_one]
        have hdecomp : (rayClassLFunctionData (1 : PrimitiveRayClassCharacter K)).completed =
            (fun w : ℂ ↦ -f₀ * (w - 0)⁻¹) +
              (fun w : ℂ ↦ (rayClassFEPair (1 : PrimitiveRayClassCharacter K)).Λ₀ w +
                εg₀ * (w - 1)⁻¹) := by
          funext w; rw [rayClassLFunctionData_completed, hΛ_eq]; simp; ring
        rw [hdecomp]
        have hm1 : MeromorphicAt (fun w : ℂ ↦ -f₀ * (w - 0)⁻¹) 0 :=
          analyticAt_const.meromorphicAt.mul
            ((analyticAt_id (𝕜 := ℂ)).sub analyticAt_const).meromorphicAt.inv
        have ha2 : AnalyticAt ℂ
            (fun w : ℂ ↦ (rayClassFEPair (1 : PrimitiveRayClassCharacter K)).Λ₀ w +
              εg₀ * (w - 1)⁻¹) 0 :=
          (hΛ₀_diff.analyticAt 0).add
            (analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).inv (by norm_num)))
        have hord1 : meromorphicOrderAt (fun w : ℂ ↦ -f₀ * (w - 0)⁻¹) 0 = (-1 : ℤ) :=
          hord_pole (-f₀) 0 (neg_ne_zero.mpr hf₀_ne)
        have hne_ord : meromorphicOrderAt (fun w : ℂ ↦ -f₀ * (w - 0)⁻¹) 0 ≠
            meromorphicOrderAt (fun w : ℂ ↦
              (rayClassFEPair (1 : PrimitiveRayClassCharacter K)).Λ₀ w + εg₀ * (w - 1)⁻¹) 0 := by
          rw [hord1]
          have hge := ha2.meromorphicOrderAt_nonneg
          intro h; rw [← h] at hge
          have : (-1 : ℤ) ≥ 0 := WithTop.coe_le_coe.mp hge
          omega
        rw [meromorphicOrderAt_add_of_ne hm1 ha2.meromorphicAt hne_ord, hord1,
          min_eq_left (le_trans (WithTop.coe_le_coe.mpr (by omega)) ha2.meromorphicOrderAt_nonneg)]
        rfl
      · by_cases hp1 : p = 1
        · subst hp1
          simp only [add_apply, Finsupp.single_apply, one_ne_zero, ↓reduceIte, zero_add,
            Nat.cast_one]
          have hdecomp : (rayClassLFunctionData (1 : PrimitiveRayClassCharacter K)).completed =
              (fun w : ℂ ↦ εg₀ * (w - 1)⁻¹) +
                (fun w : ℂ ↦ (rayClassFEPair (1 : PrimitiveRayClassCharacter K)).Λ₀ w -
                  f₀ * w⁻¹) := by
            funext w; rw [rayClassLFunctionData_completed, hΛ_eq]; simp; ring
          rw [hdecomp]
          have hm1 : MeromorphicAt (fun w : ℂ ↦ εg₀ * (w - 1)⁻¹) 1 :=
            analyticAt_const.meromorphicAt.mul
              ((analyticAt_id (𝕜 := ℂ)).sub analyticAt_const).meromorphicAt.inv
          have ha2 : AnalyticAt ℂ
              (fun w : ℂ ↦ (rayClassFEPair (1 : PrimitiveRayClassCharacter K)).Λ₀ w -
                f₀ * w⁻¹) 1 :=
            (hΛ₀_diff.analyticAt 1).sub
              (analyticAt_const.mul (analyticAt_id.inv one_ne_zero))
          have hord1 : meromorphicOrderAt (fun w : ℂ ↦ εg₀ * (w - 1)⁻¹) 1 = (-1 : ℤ) :=
            hord_pole εg₀ 1 hεg₀_ne
          have hne_ord : meromorphicOrderAt (fun w : ℂ ↦ εg₀ * (w - 1)⁻¹) 1 ≠
              meromorphicOrderAt (fun w : ℂ ↦
                (rayClassFEPair (1 : PrimitiveRayClassCharacter K)).Λ₀ w - f₀ * w⁻¹) 1 := by
            rw [hord1]
            have hge := ha2.meromorphicOrderAt_nonneg
            intro h; rw [← h] at hge
            have : (-1 : ℤ) ≥ 0 := WithTop.coe_le_coe.mp hge
            omega
          rw [meromorphicOrderAt_add_of_ne hm1 ha2.meromorphicAt hne_ord, hord1,
            min_eq_left
              (le_trans (WithTop.coe_le_coe.mpr (by omega)) ha2.meromorphicOrderAt_nonneg)]
          rfl
        · simp [Ne.symm hp0, Ne.symm hp1] at hp
    · intro p hp
      simp only [rayClassLFunctionData_polarOrder, ↓reduceIte] at hp
      have hp0 : p ≠ 0 := by rintro rfl; simp at hp
      have hp1 : p ≠ 1 := by rintro rfl; simp at hp
      have heq : (rayClassLFunctionData (1 : PrimitiveRayClassCharacter K)).completed =
          fun w ↦ (rayClassFEPair (1 : PrimitiveRayClassCharacter K)).Λ₀ w -
            f₀ * w⁻¹ + εg₀ * (w - 1)⁻¹ := funext hΛ_eq
      rw [heq]
      exact ((hΛ₀_diff.analyticAt p).sub (analyticAt_const.mul (analyticAt_id.inv hp0))).add
        (analyticAt_const.mul
          ((analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hp1)))
  · have h1_inv : χ⁻¹ ≠ 1 := fun h ↦ h1 <| by
      calc χ = (χ⁻¹)⁻¹ := (inv_inv χ).symm
        _ = 1⁻¹ := by rw [h]
        _ = 1 := PrimitiveRayClassCharacter.inv_one
    have hΛ_eq : (rayClassLFunctionData χ).completed = (rayClassFEPair χ).Λ₀ := by
      funext z
      rw [rayClassLFunctionData_completed, WeakFEPair.Λ, rayClassFEPair_f₀, rayClassFEPair_g₀,
        rayClassKernelConst_of_ne_one h1, rayClassKernelConst_of_ne_one h1_inv]
      simp
    refine ⟨fun z ↦ hΛ_eq ▸ (hΛ₀_diff.analyticAt z).meromorphicAt, ?_, ?_⟩
    · intro p hp; simp [h1] at hp
    · intro p _; rw [hΛ_eq]; exact hΛ₀_diff.analyticAt p

/-- `rayClassLFunctionData χ` satisfies the completed functional equation
`Λ(s, χ) = W(χ) * Λ(1 - s, χ⁻¹)` with `‖W(χ)‖ = 1`. -/
theorem rayClassLFunctionData_hasFunctionalEquation (χ : PrimitiveRayClassCharacter K) :
    (rayClassLFunctionData χ).HasFunctionalEquation where
  norm_rootNumber := by
    rw [rayClassLFunctionData_rootNumber]
    exact norm_rayClassRootNumber χ
  polarOrder_one_sub_conj s := by
    by_cases h1 : χ = 1
    · subst h1
      have e0 : (1 - conj s : ℂ) = 0 ↔ s = 1 := by
        constructor
        · intro h
          have hc : conj s = 1 := (sub_eq_zero.mp h).symm
          have h2 := congrArg (starRingEnd ℂ) hc
          simpa using h2
        · rintro rfl; simp
      have e1 : (1 - conj s : ℂ) = 1 ↔ s = 0 := by
        rw [sub_eq_self, map_eq_zero]
      simp only [rayClassLFunctionData_polarOrder, ↓reduceIte, add_apply,
        Finsupp.single_apply, e0, e1]
      rw [add_comm]
    · simp [h1]
  completed_eq s _ _ := by
    rw [rayClassLFunctionData_completed, rayClassLFunctionData_rootNumber,
      AnalyticLFunctionData.dual_completed_apply, rayClassLFunctionData_completed,
      ← rayClassFEPair_symm_Λ]
    have hfe := (rayClassFEPair χ).functional_equation (1 - s)
    simpa [rayClassFEPair_k, sub_sub_cancel] using hfe

/-- The Dirichlet coefficients of `rayClassLFunctionData χ` satisfy average polynomial growth
(`abscissaOfAbsConv ≤ 1`). -/
theorem rayClassLFunctionData_hasAverageCoefficientGrowth (χ : PrimitiveRayClassCharacter K) :
    (rayClassLFunctionData χ).HasAverageCoefficientGrowth := by
  rw [AnalyticLFunctionData.hasAverageCoefficientGrowth_iff_abscissaOfAbsConv_le]
  refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable' fun s hs ↦ ?_
  have hs' : (1 : ℝ) < (s : ℂ).re := by
    simpa only [Complex.ofReal_re] using (EReal.coe_lt_coe_iff.mp (by simpa using hs))
  rw [rayClassLFunctionData_coeff]
  exact TauCeti.LSeriesSummable_normCoeff K
    (TauCeti.summable_idealTerm_of_unitary_of_one_lt_re χ.character.toUnitaryIdealWeight hs')

/-- `rayClassLFunctionData χ` has finite order (in fact, order at most `1`). -/
theorem rayClassLFunctionData_isFiniteOrder (χ : PrimitiveRayClassCharacter K) :
    (rayClassLFunctionData χ).IsFiniteOrder := by
  have hM := rayClassLFunctionData_hasMeromorphicContinuation χ
  have hord_Λ₀ : OrderLE (rayClassFEPair χ).Λ₀ 1 := orderLE_rayClassFEPair_Λ₀ χ
  rw [AnalyticLFunctionData.isFiniteOrder_def]
  refine ⟨1, ?_⟩
  by_cases h1 : χ = 1
  · subst h1
    let d := rayClassLFunctionData (1 : PrimitiveRayClassCharacter K)
    let f₀ : ℂ := (rayClassFEPair (1 : PrimitiveRayClassCharacter K)).f₀
    let εg₀ : ℂ := (rayClassFEPair (1 : PrimitiveRayClassCharacter K)).ε *
      (rayClassFEPair (1 : PrimitiveRayClassCharacter K)).g₀
    have hpol (z : ℂ) : d.polarPolynomial.eval z = z * (z - 1) := by
      rw [AnalyticLFunctionData.polarPolynomial_eval]
      have hsupp : d.polarOrder.support = {0, 1} := by
        ext p
        simp only [d, rayClassLFunctionData_polarOrder, ↓reduceIte, Finsupp.mem_support_iff,
          add_apply, Finsupp.single_apply, Finset.mem_insert, Finset.mem_singleton]
        by_cases hp0 : p = 0
        · subst hp0; simp
        · by_cases hp1 : p = 1
          · subst hp1; simp
          · simp [hp0, hp1]
      rw [hsupp, Finset.prod_pair (by norm_num : (0 : ℂ) ≠ 1)]
      simp [d]
    let G : ℂ → ℂ := fun z ↦
      z * (z - 1) * (rayClassFEPair (1 : PrimitiveRayClassCharacter K)).Λ₀ z -
        (z - 1) * f₀ + z * εg₀
    have hG_diff : Differentiable ℂ G := by
      have hΛ₀ := (rayClassFEPair (1 : PrimitiveRayClassCharacter K)).differentiable_Λ₀
      fun_prop
    have hEq_off (z : ℂ) (hz0 : z ≠ 0) (hz1 : z ≠ 1) : d.entireCompletion z = G z := by
      have hpz : d.polarOrder z = 0 := by simp [d, Ne.symm hz0, Ne.symm hz1]
      rw [hM.entireCompletion_eq hpz, hpol, rayClassLFunctionData_completed, WeakFEPair.Λ,
        rayClassFEPair_k]
      simp only [G, f₀, εg₀, smul_eq_mul, Complex.ofReal_one]
      have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
      field_simp; ring
    have hEq : d.entireCompletion = G := by
      funext z
      have hcont : Continuous d.entireCompletion := hM.differentiable_entireCompletion.continuous
      have hGcont : Continuous G := hG_diff.continuous
      have hmem : d.entireCompletion =ᶠ[𝓝[≠] z] G := by
        have hopen : IsOpen ({(0 : ℂ), 1}ᶜ : Set ℂ) :=
          (Set.Finite.isClosed (Set.toFinite _)).isOpen_compl
        have hnhds : ({(0 : ℂ), 1}ᶜ : Set ℂ) ∈ 𝓝[≠] z := by
          rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
          by_cases hz0 : z = 0
          · subst hz0
            refine ⟨{(1 : ℂ)}ᶜ, (isClosed_singleton.isOpen_compl).mem_nhds (by norm_num), ?_⟩
            intro w ⟨hw1, hw0⟩
            simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
            exact ⟨hw0, hw1⟩
          · by_cases hz1 : z = 1
            · subst hz1
              refine ⟨{(0 : ℂ)}ᶜ, (isClosed_singleton.isOpen_compl).mem_nhds (by norm_num), ?_⟩
              intro w ⟨hw0, hw1⟩
              simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
              exact ⟨hw0, hw1⟩
            · refine ⟨{(0 : ℂ), 1}ᶜ, hopen.mem_nhds (by simp [hz0, hz1]), Set.inter_subset_left⟩
        filter_upwards [hnhds] with w hw
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hw
        exact hEq_off w hw.1 hw.2
      have ht1 : Tendsto d.entireCompletion (𝓝[≠] z) (𝓝 (d.entireCompletion z)) :=
        hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have ht2 : Tendsto d.entireCompletion (𝓝[≠] z) (𝓝 (G z)) :=
        (hGcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hmem.symm
      exact tendsto_nhds_unique ht1 ht2
    rw [hEq]
    have hP1 : OrderLE (fun z : ℂ ↦ z * (z - 1)) 1 := by
      let p1 : Polynomial ℂ := Polynomial.X * (Polynomial.X - Polynomial.C 1)
      have h0 : OrderLE p1.eval 1 := p1.orderLE_eval.mono zero_le_one
      have hfun : p1.eval = fun z : ℂ ↦ z * (z - 1) := by
        funext z; simp [p1]
      rwa [hfun] at h0
    have hP2 : OrderLE (fun z : ℂ ↦ (z - 1) * f₀) 1 := by
      let p2 : Polynomial ℂ := (Polynomial.X - Polynomial.C 1) * Polynomial.C f₀
      have h0 : OrderLE p2.eval 1 := p2.orderLE_eval.mono zero_le_one
      have hfun : p2.eval = fun z : ℂ ↦ (z - 1) * f₀ := by
        funext z; simp [p2]
      rwa [hfun] at h0
    have hP3 : OrderLE (fun z : ℂ ↦ z * εg₀) 1 := by
      let p3 : Polynomial ℂ := Polynomial.X * Polynomial.C εg₀
      have h0 : OrderLE p3.eval 1 := p3.orderLE_eval.mono zero_le_one
      have hfun : p3.eval = fun z : ℂ ↦ z * εg₀ := by
        funext z; simp [p3]; ring
      rwa [hfun] at h0
    exact ((hP1.mul hord_Λ₀).sub hP2).add hP3
  · have h1_inv : χ⁻¹ ≠ 1 := fun h ↦ h1 <| by
      calc χ = (χ⁻¹)⁻¹ := (inv_inv χ).symm
        _ = 1⁻¹ := by rw [h]
        _ = 1 := PrimitiveRayClassCharacter.inv_one
    have hEq : (rayClassLFunctionData χ).entireCompletion = (rayClassFEPair χ).Λ₀ := by
      funext z
      have hp0 : (rayClassLFunctionData χ).polarOrder z = 0 := by simp [h1]
      rw [hM.entireCompletion_eq hp0]
      have hpol1 : (rayClassLFunctionData χ).polarPolynomial.eval z = 1 := by
        rw [AnalyticLFunctionData.polarPolynomial_eval]
        have hsupp : (rayClassLFunctionData χ).polarOrder.support = ∅ := by simp [h1]
        rw [hsupp, Finset.prod_empty]
      rw [hpol1, one_mul, rayClassLFunctionData_completed, WeakFEPair.Λ, rayClassFEPair_f₀,
        rayClassFEPair_g₀, rayClassKernelConst_of_ne_one h1, rayClassKernelConst_of_ne_one h1_inv]
      simp
    rw [hEq]; exact hord_Λ₀

/-! ### 3. Uncompleted L-functions and global Hecke–Tate continuation -/

private theorem multiset_countP_replicate {α : Type*} (p : α → Prop) [DecidablePred p]
    (n : ℕ) (a : α) : Multiset.countP p (Multiset.replicate n a) = if p a then n else 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
      by_cases h : p a
      · rw [Multiset.replicate_succ, Multiset.countP_cons_of_pos _ h, ih]; simp [h]
      · rw [Multiset.replicate_succ, Multiset.countP_cons_of_neg _ h, ih]; simp [h]

/-- For a nontrivial primitive ray class character `χ`, `(rayClassLFunctionData χ).lFunction` is
entire. -/
theorem differentiable_rayClassLFunctionData_lFunction {χ : PrimitiveRayClassCharacter K}
    (hχ : χ.character ≠ 1) : Differentiable ℂ (lFunction (rayClassLFunctionData χ)) := by
  have hM := rayClassLFunctionData_hasMeromorphicContinuation χ
  have h1 : χ ≠ 1 := (PrimitiveRayClassCharacter.character_eq_one_iff χ).not.mp hχ
  intro s
  exact (HasMeromorphicContinuation.analyticAt_lFunction_of_polarOrder_eq_zero hM
    (by simp [h1])).differentiableAt

/-- For the trivial primitive ray class character `1`, `(rayClassLFunctionData 1).lFunction` is
analytic everywhere except `s = 1`. -/
theorem analyticAt_rayClassLFunctionData_lFunction_one {s : ℂ} (hs : s ≠ 1) :
    AnalyticAt ℂ (lFunction (rayClassLFunctionData (1 : PrimitiveRayClassCharacter K))) s := by
  have hM := rayClassLFunctionData_hasMeromorphicContinuation (1 : PrimitiveRayClassCharacter K)
  rw [HasMeromorphicContinuation.analyticAt_lFunction_iff hM]
  by_cases hs0 : s = 0
  · subst hs0
    have hpol : (rayClassLFunctionData (1 : PrimitiveRayClassCharacter K)).polarOrder 0 = 1 := by
      simp
    rw [hpol]
    let d1 := rayClassLFunctionData (1 : PrimitiveRayClassCharacter K)
    have hord := d1.analyticOrderAt_invGammaFactor_eq_count 0
    have hnat : analyticOrderNatAt
        (rayClassLFunctionData (1 : PrimitiveRayClassCharacter K)).invGammaFactor 0 =
        Multiset.countP (fun μ : ℂ ↦ ∃ n : ℕ, (0 : ℂ) + μ = -(2 * (n : ℂ)))
          (rayClassLFunctionData (1 : PrimitiveRayClassCharacter K)).gammaR +
        Multiset.countP (fun ν : ℂ ↦ ∃ n : ℕ, (0 : ℂ) + ν = -(n : ℂ))
          (rayClassLFunctionData (1 : PrimitiveRayClassCharacter K)).gammaC := by
      rw [analyticOrderNatAt, hord]; rfl
    rw [hnat, rayClassLFunctionData_gammaR, rayClassLFunctionData_gammaC]
    have hS : (1 : PrimitiveRayClassCharacter K).conductor.infinitePart = ∅ := by
      simp [PrimitiveRayClassCharacter.conductor_one]
    rw [hS, Finset.card_empty, Nat.sub_zero, Multiset.replicate_zero, add_zero,
      multiset_countP_replicate, multiset_countP_replicate]
    have h0R : ∃ n : ℕ, (0 : ℂ) + 0 = -(2 * (n : ℂ)) := ⟨0, by simp⟩
    have h0C : ∃ n : ℕ, (0 : ℂ) + 0 = -(n : ℂ) := ⟨0, by simp⟩
    simp only [h0R, h0C, ↓reduceIte]
    have hdeg := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
    have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
    have hr1 : nrRealPlaces K = Fintype.card {w : InfinitePlace K // w.IsReal} := by
      simp [nrRealPlaces]
    have hr2 : nrComplexPlaces K = Fintype.card {w : InfinitePlace K // w.IsComplex} := by
      simp [nrComplexPlaces]
    omega
  · have hpol : (rayClassLFunctionData (1 : PrimitiveRayClassCharacter K)).polarOrder s = 0 := by
      simp [Ne.symm hs0, Ne.symm hs]
    rw [hpol]; exact Nat.zero_le _

/-- `(rayClassLFunctionData χ).lFunction` coincides globally with `heckeLFunctionC χ.character`. -/
theorem rayClassLFunctionData_lFunction_eq_heckeLFunctionC (χ : PrimitiveRayClassCharacter K) :
    lFunction (rayClassLFunctionData χ) = heckeLFunctionC χ.character := by
  have hD := rayClassLFunctionData_hasDirichletAgreement χ
  have hM := rayClassLFunctionData_hasMeromorphicContinuation χ
  rw [heckeLFunctionC_def, ← rayClassLFunctionData_coeff χ]
  refine HasDirichletAgreement.lFunction_eq_meromorphicContinuation hD hM (fun s hs ↦ ?_)
    (fun s hs ↦ rayClassLFunctionData_gammaFactor_ne_zero χ (zero_lt_one.trans hs))
  by_cases h1 : χ = 1
  · subst h1
    have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
    have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
    simp [Ne.symm hs0, Ne.symm hs1]
  · simp [h1]

/-- **Global Hecke–Tate analytic continuation, functional equation, and finite order** for every
primitive ray class character `χ` of any number field `K`. -/
theorem heckeTate_rayClass_continuation (χ : PrimitiveRayClassCharacter K) :
    ∃ d : AnalyticLFunctionData,
      d.degree = Module.finrank ℚ K ∧
      (d.conductor : ℕ) = (NumberField.discr K).natAbs * Ideal.absNorm χ.conductor.finitePart ∧
      d.coeff = TauCeti.normCoeff K χ.character.toUnitaryIdealWeight.toIdealArithmeticFunction ∧
      (∀ s : ℂ, 0 < s.re → d.gammaFactor s ≠ 0) ∧
      (χ.character ≠ 1 → d.polarOrder = 0) ∧
      (χ.character = 1 → d.polarOrder = Finsupp.single 0 1 + Finsupp.single 1 1) ∧
      d.HasDirichletAgreement ∧ d.HasMeromorphicContinuation ∧
      d.HasFunctionalEquation ∧ d.IsFiniteOrder ∧
      (χ.character ≠ 1 → Differentiable ℂ (lFunction d)) ∧
      (χ.character = 1 → ∀ s : ℂ, s ≠ 1 → AnalyticAt ℂ (lFunction d) s) := by
  refine ⟨rayClassLFunctionData χ, rayClassLFunctionData_degree χ,
    rayClassLFunctionData_conductor χ, rayClassLFunctionData_coeff χ,
    fun s hs ↦ rayClassLFunctionData_gammaFactor_ne_zero χ hs,
    fun hne ↦ by simp [(PrimitiveRayClassCharacter.character_eq_one_iff χ).not.mp hne],
    fun heq ↦ by simp [(PrimitiveRayClassCharacter.character_eq_one_iff χ).mp heq],
    rayClassLFunctionData_hasDirichletAgreement χ,
    rayClassLFunctionData_hasMeromorphicContinuation χ,
    rayClassLFunctionData_hasFunctionalEquation χ,
    rayClassLFunctionData_isFiniteOrder χ,
    fun hne ↦ differentiable_rayClassLFunctionData_lFunction hne,
    fun heq s hs ↦ ?_⟩
  have h1 : χ = 1 := (PrimitiveRayClassCharacter.character_eq_one_iff χ).mp heq
  subst h1
  exact analyticAt_rayClassLFunctionData_lFunction_one hs

private theorem heckeLFunctionC_one_modulus_one_eq_dedekindZetaC :
    heckeLFunctionC (1 : RayClassCharacter (Modulus.one K)) = dedekindZetaC K := by
  rw [heckeLFunctionC_def, dedekindZetaC_def,
    RayClassCharacter.toUnitaryIdealWeight_one,
    TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_one]
  congr 1; funext s; exact (TauCeti.dedekindZeta_eq_LSeries_normCoeff_one K s).symm

/-- Global analytic continuation of `dedekindZetaC K` to `ℂ \ {1}`. -/
theorem analyticOnNhd_dedekindZetaC_compl_one :
    AnalyticOnNhd ℂ (dedekindZetaC K) {(1 : ℂ)}ᶜ := by
  intro s hs
  rw [← heckeLFunctionC_one_modulus_one_eq_dedekindZetaC,
    ← PrimitiveRayClassCharacter.character_one,
    ← rayClassLFunctionData_lFunction_eq_heckeLFunctionC (1 : PrimitiveRayClassCharacter K)]
  exact analyticAt_rayClassLFunctionData_lFunction_one hs

/-- Every nontrivial ray class character (primitive or imprimitive) has an entire
`heckeLFunctionC`. -/
theorem differentiable_heckeLFunctionC {𝔪 : Modulus K} {χ : RayClassCharacter 𝔪} (hχ : χ ≠ 1) :
    Differentiable ℂ (heckeLFunctionC χ) := by
  have hprim_ne : (PrimitiveRayClassCharacter.of χ).character ≠ 1 := fun h1 ↦
    hχ (by rw [← PrimitiveRayClassCharacter.induced_character_of χ, h1, map_one])
  have hprim_diff :
      Differentiable ℂ (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character) := by
    rw [← rayClassLFunctionData_lFunction_eq_heckeLFunctionC]
    exact differentiable_rayClassLFunctionData_lFunction hprim_ne
  have hg_diff : Differentiable ℂ fun z ↦
      heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character z *
        (PrimitiveRayClassCharacter.of χ).character.eulerCorrection 𝔪 z :=
    hprim_diff.mul ((PrimitiveRayClassCharacter.of χ).character.differentiable_eulerCorrection 𝔪)
  rwa [show heckeLFunctionC χ = _ from funext fun s ↦
    (((meromorphicNFOn_heckeLFunctionC χ
        (Set.mem_univ s)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
      (hg_diff.analyticAt s).meromorphicNFAt).mp
      (heckeLFunctionC_eventuallyEq_primitive χ s)).eq_of_nhds]

/-- On `Re s > 1`, `heckeLFunctionC χ s` equals the Dirichlet series of `χ` (primitive or
imprimitive). -/
theorem heckeLFunctionC_eq_LSeries {𝔪 : Modulus K} (χ : RayClassCharacter 𝔪) {s : ℂ}
    (hs : 1 < s.re) :
    heckeLFunctionC χ s =
      LSeries (TauCeti.normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction) s := by
  let ψ := PrimitiveRayClassCharacter.of χ
  have hD := rayClassLFunctionData_hasDirichletAgreement ψ
  have hM := rayClassLFunctionData_hasMeromorphicContinuation ψ
  have hp : (rayClassLFunctionData ψ).polarOrder s = 0 := by
    by_cases h1 : ψ = 1
    · have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
      have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
      rw [rayClassLFunctionData_polarOrder, h1]
      simp [Ne.symm hs0, Ne.symm hs1]
    · simp [h1]
  have hγ := rayClassLFunctionData_gammaFactor_ne_zero ψ (zero_lt_one.trans hs)
  rw [heckeLFunctionC_eq_primitive χ hs,
    ← rayClassLFunctionData_lFunction_eq_heckeLFunctionC ψ,
    HasDirichletAgreement.lFunction_eq_LSeries hD hM hs hp hγ, rayClassLFunctionData_coeff,
    ← RayClassCharacter.LSeries_induced (PrimitiveRayClassCharacter.conductor_of_dvd χ)
      ψ.character hs,
    PrimitiveRayClassCharacter.induced_character_of χ]

end TauCeti.LFunctions
