/-
Copyright (c) 2026 The PaperLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeContinuation

import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.DeuringHeilbronn
import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.DeuringSieve
import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.ExplicitFormula
import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.HeilbronnStark
import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.RayClassAnalytic
import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.StarkBound
import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.UnitaryHeckePNT
import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.WeissZfr
import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.ZeroDensityCore
import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.ZeroDetector
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Assembled Global Proof of the Hecke–Tate Analytic Zeros, Explicit Formula, and Prime Ideal Theorem

This module combines the unconditional log-free zero density estimate
(`ZeroDensityCore.weiss_zero_density_unconditional`) with Deuring–Heilbronn zero repulsion
(`DeuringHeilbronn.deuring_heilbronn_repulsion`) to obtain the full Part 4 bound, and assembles
all seven conjuncts of `heckeTate_analyticZeros_explicitFormula_and_primeIdeal` in Lean with
standard Lean axioms.

## Main declarations

* `TauCeti.LFunctions.weiss_zero_density_with_repulsion`: unconditional log-free zero density
  bound with Deuring–Heilbronn exceptional-zero repulsion factor `min 1 ((1 - β₁) * log M)`.
* `TauCeti.LFunctions.heckeTate_master_proof`: complete assembly of all seven parts of
  `heckeTate_analyticZeros_explicitFormula_and_primeIdeal` under standard Lean axioms.
-/

public noncomputable section

open Asymptotics Complex Filter IsDedekindDomain _root_.NumberField Set
open scoped BigOperators NNReal NumberField Topology

namespace TauCeti.LFunctions

open PaperLib.LSeries

/-! ### 1. Strong Global Hecke–Tate Hypothesis on `Type 0` -/

private theorem heckeTate_strong :
    ∀ (K : Type) [Field K] [NumberField K] (χ : PrimitiveRayClassCharacter K),
      ∃ d : AnalyticLFunctionData,
        d.degree = Module.finrank ℚ K ∧
        (d.conductor : ℕ) = (NumberField.discr K).natAbs * Ideal.absNorm χ.conductor.finitePart ∧
        d.coeff = TauCeti.normCoeff K χ.character.toUnitaryIdealWeight.toIdealArithmeticFunction ∧
        (∀ μ ∈ d.gammaR, μ = 0 ∨ μ = 1) ∧
        (∀ ν ∈ d.gammaC, ν = 0) ∧
        (χ.character ≠ 1 → d.polarOrder = 0) ∧
        (χ.character = 1 → d.polarOrder = Finsupp.single 0 1 + Finsupp.single 1 1) ∧
        d.HasDirichletAgreement ∧ d.HasMeromorphicContinuation ∧
        d.HasFunctionalEquation ∧ d.IsFiniteOrder ∧
        (χ.character ≠ 1 → Differentiable ℂ (lFunction d)) ∧
        (χ.character = 1 → ∀ s : ℂ, s ≠ 1 → AnalyticAt ℂ (lFunction d) s) := by
  intro K _ _ χ
  refine ⟨rayClassLFunctionData χ, rayClassLFunctionData_degree χ,
    rayClassLFunctionData_conductor χ, rayClassLFunctionData_coeff χ, ?_, ?_,
    fun hne ↦ by simp [(primitive_character_eq_one_iff χ).not.mp hne],
    fun heq ↦ by simp [(primitive_character_eq_one_iff χ).mp heq],
    rayClassLFunctionData_hasDirichletAgreement χ,
    rayClassLFunctionData_hasMeromorphicContinuation χ,
    rayClassLFunctionData_hasFunctionalEquation χ,
    rayClassLFunctionData_isFiniteOrder χ,
    fun hne ↦ differentiable_rayClassLFunctionData_lFunction hne,
    fun heq s hs ↦ ?_⟩
  · intro μ hμ
    rw [rayClassLFunctionData_gammaR, Multiset.mem_add, Multiset.mem_replicate,
      Multiset.mem_replicate] at hμ
    rcases hμ with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro ν hν
    rw [rayClassLFunctionData_gammaC, Multiset.mem_replicate] at hν
    exact hν.2
  · have h1 : χ = 1 := (primitive_character_eq_one_iff χ).mp heq
    subst h1
    exact analyticAt_rayClassLFunctionData_lFunction_one hs

/-! ### 2. Combining Log-Free Zero Density with Deuring–Heilbronn Repulsion -/

private lemma finite_rayClassCharacter_hm {K : Type} [Field K] [NumberField K]
    (𝔪 : GlobalNumberFields.Modulus K) :
    Finite (GlobalNumberFields.RayClassCharacter 𝔪) := by
  let N : ℕ+ := ⟨Nat.card (GlobalNumberFields.RayClassGroup 𝔪), Nat.card_pos⟩
  have hmem (χ : GlobalNumberFields.RayClassCharacter 𝔪)
      (g : GlobalNumberFields.RayClassGroup 𝔪) : χ g ∈ rootsOfUnity N ℂ := by
    have hN : (N : ℕ) = Nat.card (GlobalNumberFields.RayClassGroup 𝔪) := rfl
    rw [_root_.mem_rootsOfUnity, ← map_pow, hN, pow_card_eq_one', map_one]
  refine Finite.of_injective
    (fun (χ : GlobalNumberFields.RayClassCharacter 𝔪)
      (g : GlobalNumberFields.RayClassGroup 𝔪) ↦ (⟨χ g, hmem χ g⟩ : rootsOfUnity N ℂ)) ?_
  intro χ₁ χ₂ h
  refine MonoidHom.ext fun g ↦ ?_
  exact congrArg Subtype.val (congrFun h g)

private lemma divisor_toNat_lFunction_one_eq_zero_hm {K : Type} [Field K] [NumberField K]
    {ψ : PrimitiveRayClassCharacter K} {d : AnalyticLFunctionData}
    (hspec : HeckeTateDataSpec K ψ d) :
    (MeromorphicOn.divisor (lFunction d) Set.univ 1).toNat = 0 := by
  have hE1 : d.entireCompletion 1 ≠ 0 :=
    entireCompletion_ne_zero_of_one_le_re_zd hspec (by norm_num)
  have hM := hspec.2.2.2.2.2.2.2.2.1
  rw [MeromorphicOn.divisor_apply (meromorphicOn_lFunction d) (mem_univ 1),
    HasMeromorphicContinuation.meromorphicOrderAt_lFunction hM 1]
  have hinv1_ne : d.invGammaFactor 1 ≠ 0 := by
    rw [Ne, d.invGammaFactor_eq_zero_iff]
    exact gammaFactor_ne_zero_of_re_pos hspec.2.2.2.1 hspec.2.2.2.2.1 (by norm_num)
  have hinv1_ord : meromorphicOrderAt d.invGammaFactor 1 = 0 := by
    rw [(d.analyticAt_invGammaFactor 1).meromorphicOrderAt_eq,
      (d.analyticAt_invGammaFactor 1).analyticOrderAt_eq_zero.mpr hinv1_ne]; rfl
  have hord_c : meromorphicOrderAt d.completed 1 ≤ 0 := by
    have hE_ord : meromorphicOrderAt d.entireCompletion 1 = 0 := by
      rw [(hM.differentiable_entireCompletion.analyticAt 1).meromorphicOrderAt_eq,
        (hM.differentiable_entireCompletion.analyticAt 1).analyticOrderAt_eq_zero.mpr hE1]; rfl
    have hpoly_an : AnalyticAt ℂ (fun z : ℂ ↦ d.polarPolynomial.eval z) 1 :=
      AnalyticOnNhd.eval_polynomial d.polarPolynomial 1 trivial
    have hev_ec : d.entireCompletion =ᶠ[𝓝[≠] (1 : ℂ)]
        fun z ↦ d.polarPolynomial.eval z * d.completed z := by
      have hopen : IsOpen (((d.polarOrder.support : Set ℂ) \ {1})ᶜ) :=
        (d.polarOrder.support.finite_toSet.subset Set.sdiff_subset).isClosed.isOpen_compl
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds (by simp)),
        self_mem_nhdsWithin] with z hz hz1
      exact hM.entireCompletion_eq
        (by by_contra hne; exact hz ⟨Finsupp.mem_support_iff.mpr hne, hz1⟩)
    have hmul_ord := meromorphicOrderAt_congr hev_ec
    rw [hE_ord, show (fun z ↦ d.polarPolynomial.eval z * d.completed z) =
        (fun z ↦ d.polarPolynomial.eval z) * d.completed from rfl,
      meromorphicOrderAt_mul hpoly_an.meromorphicAt (hM.meromorphic 1)] at hmul_ord
    have hpoly_nn : 0 ≤ meromorphicOrderAt (fun z : ℂ ↦ d.polarPolynomial.eval z) 1 := by
      rw [hpoly_an.meromorphicOrderAt_eq]
      cases analyticOrderAt (fun z : ℂ ↦ d.polarPolynomial.eval z) 1 with
      | top => exact le_top
      | coe m => exact WithTop.coe_le_coe.mpr (Int.natCast_nonneg m)
    cases hc : meromorphicOrderAt d.completed 1 with
    | top => rw [hc, add_top] at hmul_ord; exact absurd hmul_ord.symm WithTop.top_ne_zero
    | coe c =>
      cases hp : meromorphicOrderAt (fun z : ℂ ↦ d.polarPolynomial.eval z) 1 with
      | top => rw [hp, top_add] at hmul_ord; exact absurd hmul_ord.symm WithTop.top_ne_zero
      | coe p =>
        rw [hp] at hpoly_nn
        rw [hp, hc, ← WithTop.coe_add, eq_comm, WithTop.coe_eq_zero] at hmul_ord
        have hp0 : 0 ≤ p := WithTop.coe_le_coe.mp hpoly_nn
        exact WithTop.coe_le_coe.mpr (by omega)
  rw [hinv1_ord, zero_add]
  cases hc : meromorphicOrderAt d.completed 1 with
  | top => simp
  | coe c =>
    rw [hc] at hord_c
    have hc0 : c ≤ 0 := WithTop.coe_le_coe.mp hord_c
    simp [Int.toNat_of_nonpos hc0]

private lemma finite_support_zeroCount_of_bounded_hm {K : Type} [Field K] [NumberField K]
    {ψ : PrimitiveRayClassCharacter K} {d : AnalyticLFunctionData}
    (hspec : HeckeTateDataSpec K ψ d) {S : Set ℂ} (hS : Bornology.IsBounded S) :
    (S ∩ Function.support fun z ↦
      (MeromorphicOn.divisor (heckeLFunctionC ψ.character) Set.univ z).toNat).Finite := by
  rw [← heckeLFunctionC_eq_lFunction_zd hspec]
  exact TauCeti.zeroCount_support_finite
    (MeromorphicOn.divisor_finite_inter_support hS (subset_univ _))

private lemma mem_criticalStrip_and_eq_zero_of_divisor_pos_hm {K : Type} [Field K] [NumberField K]
    {ψ : PrimitiveRayClassCharacter K} {d : AnalyticLFunctionData}
    (hspec : HeckeTateDataSpec K ψ d) {σ T : ℝ} (hσ : 0 < σ) {z : ℂ}
    (hz : z ∈ zeroBox σ T)
    (hpos : (MeromorphicOn.divisor (heckeLFunctionC ψ.character) Set.univ z).toNat ≠ 0) :
    z ∈ criticalStrip ∧ heckeLFunctionC ψ.character z = 0 := by
  rw [mem_zeroBox_iff] at hz
  rw [← heckeLFunctionC_eq_lFunction_zd hspec] at hpos ⊢
  have hz0 : z ≠ 0 := fun h ↦ by subst h; simp at hz; linarith
  have hz1 : z ≠ 1 := fun h ↦ hpos (h ▸ divisor_toNat_lFunction_one_eq_zero_hm hspec)
  have hzp : d.polarOrder z = 0 := polarOrder_eq_zero_of_ne_zero_one hspec hz0 hz1
  have h0_ne : d.entireCompletion 0 ≠ 0 := fun h0 ↦ by
    have hre := (entireCompletion_zero_in_strip_zd hspec h0).1
    simp at hre
  have hord := analyticOrderNatAt_entireCompletion_eq_lFunction_zd
    hspec.2.2.2.1 hspec.2.2.2.2.1 hspec.2.2.2.2.2.2.2.2.1 h0_ne (by linarith [hz.1]) hzp
  have hE_ord_ne : analyticOrderNatAt d.entireCompletion z ≠ 0 := by
    rw [← hord.2.2]; exact hpos
  have hE_zero : d.entireCompletion z = 0 := by
    by_contra hne
    have hE_an : AnalyticAt ℂ d.entireCompletion z :=
      hspec.2.2.2.2.2.2.2.2.1.differentiable_entireCompletion.analyticAt z
    have h0 : analyticOrderAt d.entireCompletion z = 0 :=
      hE_an.analyticOrderAt_eq_zero.mpr hne
    exact hE_ord_ne (by simp [analyticOrderNatAt, h0])
  rw [mem_criticalStrip_iff]
  exact ⟨entireCompletion_zero_in_strip_zd hspec hE_zero, hord.1.mp hE_zero⟩

/-- **Full Part 4 Theorem**: Unconditional log-free zero density together with the
Deuring–Heilbronn exceptional-zero repulsion factor `min 1 ((1 - β₁) * log M)`. -/
theorem weiss_zero_density_with_repulsion :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 / 2 ∧
      ∃ C_ZDE > (0 : ℝ), ∃ c_ZDE : ℝ, 1 ≤ c_ZDE ∧
        ∀ (K : Type) [Field K] [NumberField K] (𝔪 : GlobalNumberFields.Modulus K) (σ T : ℝ),
          1 - δ₀ ≤ σ → σ < 1 → 1 ≤ T →
            (((∑ᶠ χ : GlobalNumberFields.RayClassCharacter 𝔪,
              TauCeti.zeroCount (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character)
                Set.univ (zeroBox σ T)) : ℕ) : ℝ) ≤
              C_ZDE * ((((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
                (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) *
                T ^ Module.finrank ℚ K) ^ (c_ZDE * (1 - σ)) ∧
            ∀ [DecidableEq (GlobalNumberFields.RayClassCharacter 𝔪)]
              (χ₁ : GlobalNumberFields.RayClassCharacter 𝔪) (β₁ : ℝ),
              ClassFieldTheory.IsRealGaloisChar χ₁ → 0 < β₁ → β₁ < 1 →
              heckeLFunctionC (PrimitiveRayClassCharacter.of χ₁).character (β₁ : ℂ) = 0 →
              (((∑ᶠ χ : GlobalNumberFields.RayClassCharacter 𝔪,
                if χ = χ₁ then
                  TauCeti.zeroCount (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character)
                    Set.univ (zeroBox σ T \ {(β₁ : ℂ)})
                else
                  TauCeti.zeroCount (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character)
                    Set.univ (zeroBox σ T)) : ℕ) : ℝ) ≤
                C_ZDE * min 1 ((1 - β₁) * Real.log ((((NumberField.discr K).natAbs *
                  Ideal.absNorm 𝔪.finitePart *
                  (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) *
                  T ^ Module.finrank ℚ K)) *
                ((((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
                  (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) *
                  T ^ Module.finrank ℚ K) ^ (c_ZDE * (1 - σ)) := by
  obtain ⟨δ₁, hδ₁_pos, hδ₁_lt, C₁, hC₁_pos, c₁, hc₁_ge1, hZD⟩ :=
    weiss_zero_density_unconditional
  obtain ⟨c_DH, C_DH, hc_DH_pos, hC_DH_ge1, hDH⟩ :=
    deuring_heilbronn_repulsion heckeTate_strong
  set δ₀ : ℝ := min δ₁ (c_DH / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min hδ₁_pos (half_pos hc_DH_pos)
  have hδ₀_le_δ₁ : δ₀ ≤ δ₁ := min_le_left _ _
  have hδ₀_lt_half : δ₀ < 1 / 2 := hδ₀_le_δ₁.trans_lt hδ₁_lt
  have hδ₀_lt_cDH : δ₀ < c_DH := (min_le_right _ _).trans_lt (half_lt_self hc_DH_pos)
  set C_ZDE : ℝ := C₁ * C_DH
  have hC_ZDE_pos : 0 < C_ZDE := mul_pos hC₁_pos (by linarith)
  have hC₁_le : C₁ ≤ C_ZDE := le_mul_of_one_le_right hC₁_pos.le hC_DH_ge1
  set c_ZDE : ℝ := c₁ + c_DH⁻¹
  have hc_ZDE_ge1 : 1 ≤ c_ZDE := by linarith [inv_pos.mpr hc_DH_pos]
  refine ⟨δ₀, hδ₀_pos, hδ₀_lt_half, C_ZDE, hC_ZDE_pos, c_ZDE, hc_ZDE_ge1, ?_⟩
  intro K _ _ 𝔪 σ T hσ_lo hσ_hi hT
  set Q : ℕ := (NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
    (Module.finrank ℚ K) ^ (Module.finrank ℚ K)
  set M : ℝ := (Q : ℝ) * T ^ Module.finrank ℚ K
  have hQ_ge1 : (1 : ℝ) ≤ (Q : ℝ) := by
    exact_mod_cast (Nat.mul_pos (Nat.mul_pos (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K))
      (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp 𝔪.finitePart_ne_zero)))
      (Nat.pow_pos Module.finrank_pos) : 0 < Q)
  have hTpow_ge1 : 1 ≤ T ^ Module.finrank ℚ K := one_le_pow₀ hT
  have hM_ge1 : 1 ≤ M := by
    calc (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ (Q : ℝ) * T ^ Module.finrank ℚ K := mul_le_mul hQ_ge1 hTpow_ge1 zero_le_one (by linarith)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
  have hσ_pos : 0 < σ := by linarith
  have hZD_inst : (((∑ᶠ χ : GlobalNumberFields.RayClassCharacter 𝔪,
      TauCeti.zeroCount (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character)
        Set.univ (zeroBox σ T)) : ℕ) : ℝ) ≤ C₁ * M ^ (c₁ * (1 - σ)) := by
    let _ : Finite (GlobalNumberFields.RayClassCharacter 𝔪) := finite_rayClassCharacter_hm 𝔪
    let _ : Fintype (GlobalNumberFields.RayClassCharacter 𝔪) := Fintype.ofFinite _
    have h0 := hZD K 𝔪 σ T (by linarith) hσ_hi hT
    rw [finsum_eq_sum_of_fintype] at h0 ⊢
    rw [Nat.cast_sum]
    exact h0
  refine ⟨?_, ?_⟩
  · have hrpow_le : M ^ (c₁ * (1 - σ)) ≤ M ^ (c_ZDE * (1 - σ)) :=
      Real.rpow_le_rpow_of_exponent_le hM_ge1
        (mul_le_mul_of_nonneg_right (by linarith [inv_pos.mpr hc_DH_pos]) (by linarith))
    exact hZD_inst.trans (mul_le_mul hC₁_le hrpow_le (Real.rpow_nonneg hM_pos.le _) hC_ZDE_pos.le)
  · intro _ χ₁ β₁ hreal hβ₀ hβ₁ hzero₁
    have hQ2 : 2 ≤ Q := two_le_modulusAnalyticConductor_of_real_zero K 𝔪 χ₁ β₁ hβ₀ hβ₁ hzero₁
    have hM_ge2 : 2 ≤ M := by
      have hQ2_r : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ2
      calc (2 : ℝ) = 2 * 1 := by norm_num
        _ ≤ (Q : ℝ) * T ^ Module.finrank ℚ K :=
          mul_le_mul hQ2_r hTpow_ge1 zero_le_one (by linarith)
    have hlogM_pos : 0 < Real.log M := Real.log_pos (by linarith)
    have hfac_pos : 0 < (1 - β₁) * Real.log M := mul_pos (by linarith) hlogM_pos
    have hmin_nn : 0 ≤ min 1 ((1 - β₁) * Real.log M) := le_min zero_le_one hfac_pos.le
    set N_exc : ℕ := ∑ᶠ χ : GlobalNumberFields.RayClassCharacter 𝔪,
      if χ = χ₁ then
        TauCeti.zeroCount (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character)
          Set.univ (zeroBox σ T \ {(β₁ : ℂ)})
      else
        TauCeti.zeroCount (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character)
          Set.univ (zeroBox σ T)
    by_cases hN0 : N_exc = 0
    · rw [hN0, Nat.cast_zero]
      exact mul_nonneg (mul_nonneg hC_ZDE_pos.le hmin_nn) (Real.rpow_nonneg hM_pos.le _)
    · have hex_χ : ∃ χ : GlobalNumberFields.RayClassCharacter 𝔪,
          (if χ = χ₁ then
            TauCeti.zeroCount (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character)
              Set.univ (zeroBox σ T \ {(β₁ : ℂ)})
          else
            TauCeti.zeroCount (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character)
              Set.univ (zeroBox σ T)) ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hN0 (by dsimp only [N_exc]; simp [hall])
      obtain ⟨χ, hχ_ne0⟩ := hex_χ
      let Sχ : Set ℂ := if χ = χ₁ then zeroBox σ T \ {(β₁ : ℂ)} else zeroBox σ T
      have hSχ_sub : Sχ ⊆ zeroBox σ T := by
        dsimp only [Sχ]; split_ifs
        · exact Set.sdiff_subset
        · exact Subset.rfl
      have hcnt_ne0 :
          TauCeti.zeroCount (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character)
            Set.univ Sχ ≠ 0 := by
        dsimp only [Sχ]; split_ifs at hχ_ne0 ⊢ <;> exact hχ_ne0
      obtain ⟨d, hspec⟩ := heckeTate_strong K (PrimitiveRayClassCharacter.of χ)
      have hfin_Sχ := finite_support_zeroCount_of_bounded_hm hspec
        ((isBounded_zeroBox σ T).subset hSχ_sub)
      rw [ne_eq, TauCeti.zeroCount_eq_zero_iff hfin_Sχ, not_forall] at hcnt_ne0
      obtain ⟨ρ, hρ⟩ := hcnt_ne0
      push Not at hρ
      obtain ⟨hρ_mem, hρ_div⟩ := hρ
      have hρ_box : ρ ∈ zeroBox σ T := hSχ_sub hρ_mem
      have hρ_b := (mem_zeroBox_iff σ T ρ).mp hρ_box
      obtain ⟨hρ_cs, hρ_zero⟩ :=
        mem_criticalStrip_and_eq_zero_of_divisor_pos_hm hspec hσ_pos hρ_box hρ_div
      have hρ_strip := (mem_criticalStrip_iff ρ).mp hρ_cs
      have hneq : χ ≠ χ₁ ∨ ρ ≠ (β₁ : ℂ) := by
        by_cases hEq : χ = χ₁
        · right
          dsimp only [Sχ] at hρ_mem
          simp only [hEq, ↓reduceIte] at hρ_mem
          exact fun hρβ ↦ hρ_mem.2 (Set.mem_singleton_iff.mpr hρβ)
        · exact Or.inl hEq
      have hrep := hDH K 𝔪 χ₁ β₁ ((ClassFieldTheory.isRealGaloisChar_iff _).mp hreal)
        hβ₀ hβ₁ hzero₁ χ ρ T hT hρ_strip.1 hρ_strip.2 hρ_b.2.2 hρ_zero hneq
      have h1sub_le : 1 - ρ.re ≤ 1 - σ := by linarith [hρ_b.1]
      have h1sub_lt_cDH : 1 - ρ.re < c_DH := by linarith
      have hlog_bound :
          c_DH * Real.log ((C_DH * (1 - β₁) * Real.log M)⁻¹) / Real.log M ≤ 1 - σ := by
        change min c_DH
            (c_DH * Real.log ((C_DH * (1 - β₁) * Real.log M)⁻¹) / Real.log M) ≤
          1 - ρ.re at hrep
        rcases min_cases c_DH
            (c_DH * Real.log ((C_DH * (1 - β₁) * Real.log M)⁻¹) / Real.log M) with
          ⟨hmin, _⟩ | ⟨hmin, _⟩
        · rw [hmin] at hrep; linarith
        · rw [hmin] at hrep; exact hrep.trans h1sub_le
      have hlog_le : Real.log ((C_DH * (1 - β₁) * Real.log M)⁻¹) ≤
          c_DH⁻¹ * (1 - σ) * Real.log M := by
        have h1 : c_DH * Real.log ((C_DH * (1 - β₁) * Real.log M)⁻¹) ≤ (1 - σ) * Real.log M :=
          (div_le_iff₀ hlogM_pos).mp hlog_bound
        have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hc_DH_pos).le
        rw [← mul_assoc, inv_mul_cancel₀ hc_DH_pos.ne', one_mul] at h2
        linarith
      have hprod_pos : 0 < C_DH * (1 - β₁) * Real.log M := by positivity
      have hinv_le : (C_DH * (1 - β₁) * Real.log M)⁻¹ ≤ M ^ (c_DH⁻¹ * (1 - σ)) := by
        calc (C_DH * (1 - β₁) * Real.log M)⁻¹
            = Real.exp (Real.log ((C_DH * (1 - β₁) * Real.log M)⁻¹)) :=
              (Real.exp_log (inv_pos.mpr hprod_pos)).symm
          _ ≤ Real.exp (c_DH⁻¹ * (1 - σ) * Real.log M) := Real.exp_le_exp.mpr hlog_le
          _ = M ^ (c_DH⁻¹ * (1 - σ)) := by rw [Real.rpow_def_of_pos hM_pos]; congr 1; ring
      have hone_le_rpow_DH : 1 ≤ M ^ (c_DH⁻¹ * (1 - σ)) :=
        Real.one_le_rpow hM_ge1 (mul_nonneg (inv_pos.mpr hc_DH_pos).le (by linarith))
      have hone_le_fac1 : 1 ≤ C_DH * ((1 - β₁) * Real.log M) * M ^ (c_DH⁻¹ * (1 - σ)) := by
        have h1 := mul_le_mul_of_nonneg_left hinv_le hprod_pos.le
        rw [mul_inv_cancel₀ hprod_pos.ne'] at h1
        linarith
      have hone_le_fac2 : 1 ≤ C_DH * 1 * M ^ (c_DH⁻¹ * (1 - σ)) := by
        rw [mul_one]; exact one_le_mul_of_one_le_of_one_le hC_DH_ge1 hone_le_rpow_DH
      have hone_le_min :
          1 ≤ C_DH * min 1 ((1 - β₁) * Real.log M) * M ^ (c_DH⁻¹ * (1 - σ)) := by
        rcases min_cases 1 ((1 - β₁) * Real.log M) with ⟨hm, _⟩ | ⟨hm, _⟩
        · rw [hm]; exact hone_le_fac2
        · rw [hm]; exact hone_le_fac1
      have hN_le_all : N_exc ≤ ∑ᶠ χ : GlobalNumberFields.RayClassCharacter 𝔪,
          TauCeti.zeroCount (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character)
            Set.univ (zeroBox σ T) := by
        let _ : Finite (GlobalNumberFields.RayClassCharacter 𝔪) := finite_rayClassCharacter_hm 𝔪
        let _ : Fintype (GlobalNumberFields.RayClassCharacter 𝔪) := Fintype.ofFinite _
        dsimp only [N_exc]
        rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
        refine Finset.sum_le_sum fun ψ _ ↦ ?_
        split_ifs
        · obtain ⟨dψ, hspecψ⟩ := heckeTate_strong K (PrimitiveRayClassCharacter.of ψ)
          exact TauCeti.zeroCount_mono Set.sdiff_subset
            (finite_support_zeroCount_of_bounded_hm hspecψ (isBounded_zeroBox σ T))
        · exact le_rfl
      have hN_cast : (N_exc : ℝ) ≤ (((∑ᶠ χ : GlobalNumberFields.RayClassCharacter 𝔪,
          TauCeti.zeroCount (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character)
            Set.univ (zeroBox σ T)) : ℕ) : ℝ) := by exact_mod_cast hN_le_all
      have hrpow_mul :
          M ^ (c₁ * (1 - σ)) * M ^ (c_DH⁻¹ * (1 - σ)) = M ^ (c_ZDE * (1 - σ)) := by
        rw [← Real.rpow_add hM_pos]; congr 1; dsimp only [c_ZDE]; ring
      calc (N_exc : ℝ)
          ≤ C₁ * M ^ (c₁ * (1 - σ)) := hN_cast.trans hZD_inst
        _ = (C₁ * M ^ (c₁ * (1 - σ))) * 1 := (mul_one _).symm
        _ ≤ (C₁ * M ^ (c₁ * (1 - σ))) *
              (C_DH * min 1 ((1 - β₁) * Real.log M) * M ^ (c_DH⁻¹ * (1 - σ))) :=
            mul_le_mul_of_nonneg_left hone_le_min
              (mul_nonneg hC₁_pos.le (Real.rpow_nonneg hM_pos.le _))
        _ = (C₁ * C_DH) * min 1 ((1 - β₁) * Real.log M) *
              (M ^ (c₁ * (1 - σ)) * M ^ (c_DH⁻¹ * (1 - σ))) := by ring
        _ = C_ZDE * min 1 ((1 - β₁) * Real.log M) * M ^ (c_ZDE * (1 - σ)) := by
            rw [hrpow_mul]

/-! ### 3. Master Seven-Part Assembly -/

/-- Complete proof under standard Lean axioms of all seven parts of
`TauCeti.LFunctions.heckeTate_analyticZeros_explicitFormula_and_primeIdeal`. -/
theorem heckeTate_master_proof.{u, v} :
    (∀ (K : Type u) [Field K] [NumberField K] (χ : PrimitiveRayClassCharacter K),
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
        (χ.character = 1 → ∀ s : ℂ, s ≠ 1 → AnalyticAt ℂ (lFunction d) s)) ∧
    (∀ (K : Type u) [Field K] [NumberField K] (ψ : GlobalNumberFields.HeckeCharacter K),
      ψ.shift = 0 →
      (∀ t : ℝ, ψ ≠ GlobalNumberFields.HeckeCharacter.normPow K (Complex.I * t)) →
      ∀ (S : Set (HeightOneSpectrum (𝓞 K))), S.Finite →
        (fun x : ℝ ↦ GlobalNumberFields.primeIdealHeckeSum ψ S x) =o[atTop]
          fun x : ℝ ↦ x / Real.log x) ∧
    (∃ c_ZFR > (0 : ℝ), ∃ C_LO > (0 : ℝ),
      ∀ (K : Type) [Field K] [NumberField K] (𝔪 : GlobalNumberFields.Modulus K),
        (∀ (χ : GlobalNumberFields.RayClassCharacter 𝔪) (t : ℝ),
          (TauCeti.zeroCount (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character)
              Set.univ (criticalHorizontalBand t 1) : ℝ) ≤
            C_LO * (Real.log ((NumberField.discr K).natAbs * Ideal.absNorm
                (PrimitiveRayClassCharacter.of χ).conductor.finitePart : ℝ) +
              (Module.finrank ℚ K : ℝ) * Real.log (|t| + 3))) ∧
        (∀ χ : GlobalNumberFields.RayClassCharacter 𝔪,
          (∀ s : ℂ, -1 / 2 ≤ s.re → s.re ≤ 0 → s ≠ 0 →
            heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character s ≠ 0) ∧
          analyticOrderNatAt (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character) 0 ≤
            Module.finrank ℚ K ∧
          ∀ t : ℝ,
            ‖-(deriv (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character)
                  (-1 / 2 + (t : ℂ) * Complex.I) /
                heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character
                  (-1 / 2 + (t : ℂ) * Complex.I))‖ ≤
              C_LO * (Real.log ((NumberField.discr K).natAbs * Ideal.absNorm
                  (PrimitiveRayClassCharacter.of χ).conductor.finitePart : ℝ) +
                (Module.finrank ℚ K : ℝ) * Real.log (|t| + 3))) ∧
        ∃ exc : Option (GlobalNumberFields.RayClassCharacter 𝔪 × ℝ),
          (∀ χ₁ β₁, exc = some (χ₁, β₁) →
            ClassFieldTheory.IsRealGaloisChar χ₁ ∧
            1 - c_ZFR / Real.log ((((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
              (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) *
              (3 : ℝ) ^ Module.finrank ℚ K) < β₁ ∧ β₁ < 1 ∧
            heckeLFunctionC (PrimitiveRayClassCharacter.of χ₁).character (β₁ : ℂ) = 0 ∧
            deriv (heckeLFunctionC (PrimitiveRayClassCharacter.of χ₁).character) (β₁ : ℂ) ≠ 0) ∧
          ∀ (χ : GlobalNumberFields.RayClassCharacter 𝔪) (ρ : ℂ),
            ρ ∈ criticalStrip →
            heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character ρ = 0 →
            exc ≠ some (χ, ρ.re) ∨ ρ.im ≠ 0 →
            c_ZFR / Real.log ((((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
              (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) *
              (|ρ.im| + 3) ^ Module.finrank ℚ K) ≤ 1 - ρ.re) ∧
    (∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 / 2 ∧
      ∃ C_ZDE > (0 : ℝ), ∃ c_ZDE : ℝ, 1 ≤ c_ZDE ∧
        ∀ (K : Type) [Field K] [NumberField K] (𝔪 : GlobalNumberFields.Modulus K) (σ T : ℝ),
          1 - δ₀ ≤ σ → σ < 1 → 1 ≤ T →
            (((∑ᶠ χ : GlobalNumberFields.RayClassCharacter 𝔪,
              TauCeti.zeroCount (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character)
                Set.univ (zeroBox σ T)) : ℕ) : ℝ) ≤
              C_ZDE * ((((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
                (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) *
                T ^ Module.finrank ℚ K) ^ (c_ZDE * (1 - σ)) ∧
            ∀ [DecidableEq (GlobalNumberFields.RayClassCharacter 𝔪)]
              (χ₁ : GlobalNumberFields.RayClassCharacter 𝔪) (β₁ : ℝ),
              ClassFieldTheory.IsRealGaloisChar χ₁ → 0 < β₁ → β₁ < 1 →
              heckeLFunctionC (PrimitiveRayClassCharacter.of χ₁).character (β₁ : ℂ) = 0 →
              (((∑ᶠ χ : GlobalNumberFields.RayClassCharacter 𝔪,
                if χ = χ₁ then
                  TauCeti.zeroCount (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character)
                    Set.univ (zeroBox σ T \ {(β₁ : ℂ)})
                else
                  TauCeti.zeroCount (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character)
                    Set.univ (zeroBox σ T)) : ℕ) : ℝ) ≤
                C_ZDE * min 1 ((1 - β₁) * Real.log ((((NumberField.discr K).natAbs *
                  Ideal.absNorm 𝔪.finitePart *
                  (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) *
                  T ^ Module.finrank ℚ K)) *
                ((((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
                  (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) *
                  T ^ Module.finrank ℚ K) ^ (c_ZDE * (1 - σ))) ∧
    (∀ (K : Type) [Field K] [NumberField K] (𝔪 : GlobalNumberFields.Modulus K)
      (χ : GlobalNumberFields.RayClassCharacter 𝔪) {f : ℝ → ℝ},
      IsAdmissibleContourWeight f → ∀ {x : ℝ}, 1 < x →
        Summable (criticalStrip.indicator fun ρ : ℂ ↦
          (analyticOrderNatAt (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character) ρ : ℂ) *
            bilatLaplace f (-ρ * (Real.log x : ℂ))) ∧
        MeasureTheory.Integrable (fun t : ℝ ↦
          (-(deriv (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character)
                (-1 / 2 + (t : ℂ) * Complex.I) /
              heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character
                (-1 / 2 + (t : ℂ) * Complex.I))) *
            bilatLaplace f (-(-1 / 2 + (t : ℂ) * Complex.I) * (Real.log x : ℂ))) ∧
        ((Real.log x : ℂ)⁻¹ *
          ∑ᶠ n : ℕ, TauCeti.normCoeff K
              ((PrimitiveRayClassCharacter.of
                χ).character.toUnitaryIdealWeight.toIdealArithmeticFunction.vonMangoldtTransform)
              n *
            (f (Real.log (n : ℝ) / Real.log x) : ℂ)) =
          Set.indicator ({1} : Set (GlobalNumberFields.RayClassCharacter 𝔪))
            (fun _ ↦ bilatLaplace f (-(Real.log x : ℂ))) χ -
            (∑' ρ : ℂ, criticalStrip.indicator (fun ρ : ℂ ↦
              (analyticOrderNatAt
                (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character) ρ : ℂ) *
                bilatLaplace f (-ρ * (Real.log x : ℂ))) ρ) -
            (analyticOrderNatAt
              (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character) 0 : ℂ) *
              bilatLaplace f 0 +
            ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
              ∫ t : ℝ,
                (-(deriv (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character)
                      (-1 / 2 + (t : ℂ) * Complex.I) /
                    heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character
                      (-1 / 2 + (t : ℂ) * Complex.I))) *
                  bilatLaplace f (-(-1 / 2 + (t : ℂ) * Complex.I) * (Real.log x : ℂ))) ∧
    (∃ c_Stark : ℝ, 0 < c_Stark ∧
      ∀ (L : Type u) [Field L] [NumberField L] (β₁ : ℝ),
        0 < β₁ → β₁ < 1 → dedekindZetaC L (β₁ : ℂ) = 0 →
          c_Stark / ((Nat.factorial (Module.finrank ℚ L) : ℝ) *
            ((NumberField.discr L).natAbs : ℝ) ^ (1 / (Module.finrank ℚ L : ℝ)) *
            Real.log (max ((NumberField.discr L).natAbs : ℝ) 3)) ≤ 1 - β₁) ∧
    (∀ {F : Type u} {L : Type v} [Field F] [NumberField F] [Field L] [NumberField L]
      [Algebra F L] [IsGalois F L] {β₁ : ℝ},
      0 < β₁ → β₁ < 1 →
      dedekindZetaC L (β₁ : ℂ) = 0 → deriv (dedekindZetaC L) (β₁ : ℂ) ≠ 0 →
      ∃ E : IntermediateField F L, Module.finrank F E ≤ 2 ∧ dedekindZetaC E (β₁ : ℂ) = 0) := by
  refine ⟨fun K _ _ χ ↦ heckeTate_rayClass_continuation χ,
    fun K _ _ ψ hψ hnt S hS ↦ isLittleO_primeIdealHeckeSum_unitary ψ hψ hnt S hS, ?_,
    weiss_zero_density_with_repulsion,
    fun K _ _ 𝔪 χ f hf x hx ↦ hecke_smooth_explicit_formula heckeTate_strong χ hf hx,
    stark_effective_siegel_bound.{u} heckeTate_strong,
    fun hβ0 hβ1 hzL hsimple ↦ heilbronnStark_quadratic_subfield_descent_univ.{u, v}
      (fun K _ _ ↦ analyticOnNhd_dedekindZetaC_compl_one (K := K))
      (fun K _ _ _ hs ↦ dedekindZetaC_eq_dedekindZeta K hs)
      (fun hχ ↦ differentiable_heckeLFunctionC hχ)
      (fun χ _ hs ↦ heckeLFunctionC_eq_LSeries χ hs) hβ0 hβ1 hzL hsimple⟩
  obtain ⟨C_LO, c_ZFR, hC_LO, hc_ZFR, hZFR⟩ :=
    weiss_zero_free_region_and_band_counts heckeTate_strong
  refine ⟨c_ZFR, hc_ZFR, C_LO, hC_LO, fun K _ _ 𝔪 ↦ ?_⟩
  obtain ⟨hBand, hNegHalf, hNoZero, hOrigin, hExc⟩ := hZFR K 𝔪
  exact ⟨hBand, fun χ ↦ ⟨hNoZero χ, hOrigin χ, hNegHalf χ⟩, hExc⟩

end TauCeti.LFunctions
