/-
Copyright (c) 2026 The PaperLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.DeuringSieve
public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.HadamardDeriv
public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.WeissZfr

import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.DeuringBounds
import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.GammaBounds
import TauCeti.NumberTheory.LFunctions.Hecke.Primitive.Basic
import TauCeti.NumberTheory.LFunctions.Hecke.Primitive.Rat

/-!
# Unconditional Deuring–Heilbronn Zero Repulsion for Hecke `L`-Functions

This file proves the unconditional Deuring–Heilbronn zero-repulsion phenomenon for Hecke
`L`-functions of ray class characters over arbitrary number fields `K` and moduli `𝔪`, by
combining the three pillars developed in the sibling modules:

1. **Higher-derivative Hadamard expansion and local zero counts** (`HadamardDeriv.lean`),
2. **Turán's second main theorem** (`TuranPowerSum.lean`), and
3. **Dyadic prime-ideal upper-bound sieve and Dirichlet-side upper bounds**
   (`DeuringSieve.lean`, `DeuringBounds.lean`).

## Main results

- `deuring_heilbronn_repulsion`: uniform unconditional Deuring–Heilbronn zero repulsion between a
  real zero `β₁ ∈ (0, 1)` of a real ray class character `χ₁ ^ 2 = 1` and any other zero `ρ` of any
  ray class character `χ` modulo `𝔪` with `|Im ρ| ≤ T`.
- `weiss_deuring_heilbronn_zero_free_region`: combined Weiss + Deuring–Heilbronn zero-free region
  in the standard single-constant form.
-/

public noncomputable section

open Complex Filter IsDedekindDomain Metric Set Topology TauCeti.GlobalNumberFields
open scoped BigOperators NumberField Real

attribute [local instance] Classical.propDecidable

namespace TauCeti.LFunctions

open PaperLib.LSeries

private abbrev HeckeTateSpecDH (K : Type) [Field K] [NumberField K]
    (χ : PrimitiveRayClassCharacter K) (d : AnalyticLFunctionData) : Prop :=
  d.degree = Module.finrank ℚ K ∧
  (d.conductor : ℕ) = (NumberField.discr K).natAbs * Ideal.absNorm χ.conductor.finitePart ∧
  d.coeff = TauCeti.normCoeff K χ.character.toUnitaryIdealWeight.toIdealArithmeticFunction ∧
  (∀ μ ∈ d.gammaR, μ = 0 ∨ μ = 1) ∧ (∀ ν ∈ d.gammaC, ν = 0) ∧
  (χ.character ≠ 1 → d.polarOrder = 0) ∧
  (χ.character = 1 → d.polarOrder = Finsupp.single 0 1 + Finsupp.single 1 1) ∧
  d.HasDirichletAgreement ∧ d.HasMeromorphicContinuation ∧
  d.HasFunctionalEquation ∧ d.IsFiniteOrder ∧
  (χ.character ≠ 1 → Differentiable ℂ (lFunction d)) ∧
  (χ.character = 1 → ∀ s : ℂ, s ≠ 1 → AnalyticAt ℂ (lFunction d) s)

/-! ### 1. Hadamard-Side Lower Bound via Turán's Power-Sum Theorem -/

private lemma analyticOrderNatAt_pos_of_hecke_zero {K : Type} [Field K] [NumberField K]
    {𝔪 : Modulus K} (ψ : RayClassCharacter 𝔪) {d : AnalyticLFunctionData}
    (hd : HeckeTateSpecDH K (PrimitiveRayClassCharacter.of ψ) d)
    {ρ : ℂ} (hρ0 : 0 < ρ.re) (hρ1 : ρ.re < 1)
    (hzero : heckeLFunctionC (PrimitiveRayClassCharacter.of ψ).character ρ = 0) :
    1 ≤ analyticOrderNatAt d.entireCompletion ρ := by
  have hM := hd.2.2.2.2.2.2.2.2.1
  obtain ⟨_, h0, _, hiff⟩ := entireCompletion_properties_of_spec ψ hd
  have hE0 : d.entireCompletion ρ = 0 := (hiff ρ hρ0 hρ1).1.mpr hzero
  have hE_an : AnalyticOnNhd ℂ d.entireCompletion Set.univ :=
    fun z _ ↦ hM.differentiable_entireCompletion.analyticAt z
  have hntop : analyticOrderAt d.entireCompletion ρ ≠ ⊤ := fun htop ↦
    h0 (hE_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (mem_univ ρ) (analyticOrderAt_eq_top.mp htop) (mem_univ 0))
  have hne0 : analyticOrderAt d.entireCompletion ρ ≠ 0 := by
    rw [(hM.differentiable_entireCompletion.analyticAt ρ).analyticOrderAt_ne_zero]; exact hE0
  cases ho : analyticOrderAt d.entireCompletion ρ with
  | top => exact absurd ho hntop
  | coe m =>
    have hm : m ≠ 0 := fun hm0 ↦ hne0 (by simp [ho, hm0])
    simp only [analyticOrderNatAt, ho, ENat.toNat_natCast]; omega

private lemma hadamard_medium_and_outer_single {d : AnalyticLFunctionData}
    {s₀ : ℂ} {α L C_Z : ℝ} {Nmax k : ℕ}
    (hα0 : 0 < α) (hα80 : α ≤ 1 / 80) (hCZ1 : 1 ≤ C_Z) (hL_half : 1 / 2 < L) (hk2 : 2 ≤ k)
    (hNmax_disk : 16 + 160 * C_Z * (α * L) ≤ (Nmax : ℝ))
    (hdisk : ∀ {R : ℝ}, α ≤ R → R ≤ 1 → ∀ S : Finset ℂ, (∀ ρ' ∈ S, ‖s₀ - ρ'‖ ≤ R) →
      (∑ ρ' ∈ S, (analyticOrderNatAt d.entireCompletion ρ' : ℝ)) ≤ 8 + 4 * C_Z * R * L)
    (houter_sum : Summable fun ρ' : ℂ ↦ if 1 < ‖s₀ - ρ'‖ then
      (analyticOrderNatAt d.entireCompletion ρ' : ℝ) / ‖s₀ - ρ'‖ ^ (k + 1) else 0)
    (houter_bd : (∑' ρ' : ℂ, if 1 < ‖s₀ - ρ'‖ then
      (analyticOrderNatAt d.entireCompletion ρ' : ℝ) / ‖s₀ - ρ'‖ ^ (k + 1) else 0) ≤
      4 * (2 + C_Z * L))
    (hsum_all : Summable fun ρ' : ℂ ↦
      (analyticOrderNatAt d.entireCompletion ρ' : ℝ) * (2 * α / ‖s₀ - ρ'‖) ^ (k + 1)) :
    (∑' ρ' : ℂ, if 20 * α < ‖s₀ - ρ'‖ then
      (analyticOrderNatAt d.entireCompletion ρ' : ℝ) * (2 * α / ‖s₀ - ρ'‖) ^ (k + 1) else 0) ≤
      (Nmax : ℝ) * (1 / 10 : ℝ) ^ k := by
  let f : ℂ → ℝ := fun ρ' ↦
    (analyticOrderNatAt d.entireCompletion ρ' : ℝ) * (2 * α / ‖s₀ - ρ'‖) ^ (k + 1)
  have hf_nn (ρ' : ℂ) : 0 ≤ f ρ' := mul_nonneg (Nat.cast_nonneg _) (by positivity)
  have hsum_gt : Summable fun ρ' ↦ if 20 * α < ‖s₀ - ρ'‖ then f ρ' else 0 :=
    hsum_all.of_nonneg_of_le (fun ρ' ↦ by split_ifs <;> [exact hf_nn ρ'; exact le_rfl])
      (fun ρ' ↦ by split_ifs <;> [exact le_rfl; exact hf_nn ρ'])
  refine hsum_gt.tsum_le_of_sum_le fun S ↦ ?_
  let S_med := S.filter fun ρ' ↦ 20 * α < ‖s₀ - ρ'‖ ∧ ‖s₀ - ρ'‖ ≤ 1
  let S_out := S.filter fun ρ' ↦ 1 < ‖s₀ - ρ'‖
  have hsplit_S : ∑ ρ' ∈ S, (if 20 * α < ‖s₀ - ρ'‖ then f ρ' else 0) =
      (∑ ρ' ∈ S_med, f ρ') + (∑ ρ' ∈ S_out, f ρ') := by
    simp only [S_med, S_out, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ρ' _ ↦ ?_
    by_cases h1 : 1 < ‖s₀ - ρ'‖
    · rw [ite_eq_left (lt_trans (by linarith) h1), ite_eq_right (fun h ↦ not_le.mpr h1 h.2),
        ite_eq_left h1, zero_add]
    · by_cases h20 : 20 * α < ‖s₀ - ρ'‖
      · rw [ite_eq_left h20, ite_eq_left ⟨h20, not_lt.mp h1⟩, ite_eq_right h1, add_zero]
      · rw [ite_eq_right h20, ite_eq_right (fun h ↦ h20 h.1), ite_eq_right h1, add_zero]
  have hmed_S : ∑ ρ' ∈ S_med, f ρ' ≤ (1 / 2 : ℝ) * (Nmax : ℝ) * (1 / 10 : ℝ) ^ k := by
    let J : ℕ := Nat.ceil (1 / (20 * α))
    have hJ : 1 ≤ (2 : ℝ) ^ (J + 1) * (20 * α) := by
      have h1 : 1 / (20 * α) ≤ (J : ℝ) := Nat.le_ceil _
      have h2 : (J : ℝ) ≤ (2 : ℝ) ^ J := by exact_mod_cast Nat.lt_two_pow_self.le
      have h3 : (2 : ℝ) ^ J ≤ (2 : ℝ) ^ (J + 1) := by
        rw [pow_succ]; linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := J)]
      have hle : 1 / (20 * α) ≤ (2 : ℝ) ^ (J + 1) := h1.trans (h2.trans h3)
      rwa [div_le_iff₀ (by positivity)] at hle
    have hcover (ρ' : ℂ) (hρ' : ρ' ∈ S_med) : f ρ' ≤ ∑ j ∈ Finset.range (J + 1),
        if (2 : ℝ) ^ j * (20 * α) < ‖s₀ - ρ'‖ ∧
          ‖s₀ - ρ'‖ ≤ min 1 ((2 : ℝ) ^ (j + 1) * (20 * α)) then f ρ' else 0 := by
      obtain ⟨_, h20, hle1⟩ := Finset.mem_filter.mp hρ'
      have hex : ∃ j : ℕ, ‖s₀ - ρ'‖ ≤ (2 : ℝ) ^ (j + 1) * (20 * α) := ⟨J, hle1.trans hJ⟩
      let j₀ : ℕ := Nat.find hex
      have hj₀_lo : (2 : ℝ) ^ j₀ * (20 * α) < ‖s₀ - ρ'‖ := by
        cases hj : j₀ with
        | zero => simpa using h20
        | succ m =>
          have hnot := Nat.find_min hex (show m < j₀ by omega); push Not at hnot; exact hnot
      refine le_trans ?_ (Finset.single_le_sum
        (fun _ _ ↦ by split_ifs <;> [exact hf_nn ρ'; exact le_rfl])
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.find_min' hex (hle1.trans hJ)))))
      rw [ite_eq_left ⟨hj₀_lo, le_min hle1 (Nat.find_spec hex)⟩]
    have hstep (j : ℕ) : ∑ ρ' ∈ S_med, (if (2 : ℝ) ^ j * (20 * α) < ‖s₀ - ρ'‖ ∧
          ‖s₀ - ρ'‖ ≤ min 1 ((2 : ℝ) ^ (j + 1) * (20 * α)) then f ρ' else 0) ≤
        (Nmax : ℝ) * (1 / 10 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ j := by
      set R : ℝ := min 1 ((2 : ℝ) ^ (j + 1) * (20 * α))
      have hαR : α ≤ R := le_min (by linarith) (by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num); nlinarith)
      let S_j := S_med.filter fun ρ' ↦ (2 : ℝ) ^ j * (20 * α) < ‖s₀ - ρ'‖ ∧ ‖s₀ - ρ'‖ ≤ R
      have hcnt : (∑ ρ' ∈ S_j, (analyticOrderNatAt d.entireCompletion ρ' : ℝ)) ≤
          (2 : ℝ) ^ (j + 1) * ((Nmax : ℝ) / 2) := by
        have hd1 := hdisk hαR (min_le_left _ _) S_j fun ρ' hρ' ↦ (Finset.mem_filter.mp hρ').2.2
        have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num)
        have hmul := mul_le_mul_of_nonneg_left (min_le_right 1 ((2 : ℝ) ^ (j + 1) * (20 * α)))
          (by positivity : (0 : ℝ) ≤ 4 * C_Z * L)
        nlinarith
      have hwt (ρ' : ℂ) (hρ' : ρ' ∈ S_j) : f ρ' ≤ (analyticOrderNatAt d.entireCompletion ρ' : ℝ) *
          ((1 / 10 : ℝ) ^ (k + 1) * (1 / ((2 : ℝ) ^ (k + 1))) ^ j) := by
        have hlo := (Finset.mem_filter.mp hρ').2.1
        have hdiv : 2 * α / ‖s₀ - ρ'‖ ≤ 1 / (10 * (2 : ℝ) ^ j) := by
          rw [div_le_div_iff₀ (lt_trans (by positivity) hlo) (by positivity)]
          have hring : 2 * α * (10 * (2 : ℝ) ^ j) = (2 : ℝ) ^ j * (20 * α) := by ring
          linarith
        refine mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity) hdiv _).trans_eq
          (by rw [one_div, mul_inv, mul_pow, ← one_div, inv_pow, ← pow_mul, mul_comm j,
            pow_mul, ← one_div, one_div_pow, one_div_pow])) (Nat.cast_nonneg _)
      rw [← Finset.sum_filter]
      calc ∑ ρ' ∈ S_j, f ρ'
          ≤ ((2 : ℝ) ^ (j + 1) * ((Nmax : ℝ) / 2)) *
              ((1 / 10 : ℝ) ^ (k + 1) * (1 / ((2 : ℝ) ^ (k + 1))) ^ j) :=
            ((Finset.sum_le_sum hwt).trans_eq (Finset.sum_mul ..).symm).trans
              (mul_le_mul_of_nonneg_right hcnt (by positivity))
        _ = (Nmax : ℝ) * (1 / 10 : ℝ) ^ (k + 1) *
              ((2 : ℝ) ^ j * (1 / (2 : ℝ) ^ (k + 1)) ^ j) := by rw [pow_succ]; ring
        _ = (Nmax : ℝ) * (1 / 10 : ℝ) ^ (k + 1) * (1 / (2 : ℝ) ^ k) ^ j := by
            congr 1; rw [← mul_pow, pow_succ]; congr 1; field_simp
        _ ≤ (Nmax : ℝ) * (1 / 10 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ j := by
            refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ j) (by positivity)
            exact one_div_le_one_div_of_le (by norm_num) (by
              simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 1 ≤ k by omega))
    have hgeom : ∑ j ∈ Finset.range (J + 1), (1 / 2 : ℝ) ^ j ≤ 2 := by
      rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1), show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num]
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (J + 1)]
    calc ∑ ρ' ∈ S_med, f ρ'
        ≤ (Nmax : ℝ) * (1 / 10 : ℝ) ^ (k + 1) * 2 :=
          (((Finset.sum_le_sum hcover).trans_eq Finset.sum_comm).trans
            ((Finset.sum_le_sum fun j _ ↦ hstep j).trans_eq (Finset.mul_sum ..).symm)).trans
            (mul_le_mul_of_nonneg_left hgeom (by positivity))
      _ ≤ (1 / 2 : ℝ) * (Nmax : ℝ) * (1 / 10 : ℝ) ^ k := by
          rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10) k,
            Nat.cast_nonneg (α := ℝ) Nmax]
  have hout_S : ∑ ρ' ∈ S_out, f ρ' ≤ (1 / 2 : ℝ) * (Nmax : ℝ) * (1 / 10 : ℝ) ^ k := by
    have h1 : ∑ ρ' ∈ S_out, f ρ' ≤ (2 * α) ^ (k + 1) * (4 * (2 + C_Z * L)) := by
      have hrew : ∑ ρ' ∈ S_out, f ρ' = (2 * α) ^ (k + 1) * ∑ ρ' ∈ S_out,
          (if 1 < ‖s₀ - ρ'‖ then
            (analyticOrderNatAt d.entireCompletion ρ' : ℝ) / ‖s₀ - ρ'‖ ^ (k + 1) else 0) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ρ' hρ' ↦ ?_
        rw [ite_eq_left (Finset.mem_filter.mp hρ').2]; dsimp only [f]; rw [div_pow]; ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left ((houter_sum.sum_le_tsum S_out fun ρ' _ ↦ by
        split_ifs <;> positivity).trans houter_bd) (pow_nonneg (by linarith) (k + 1))
    have h2 : (2 * α) ^ (k + 1) * (4 * (2 + C_Z * L)) = (8 * α * (2 + C_Z * L)) * (2 * α) ^ k := by
      rw [pow_succ']; ring
    have h3 : 8 * α * (2 + C_Z * L) ≤ (1 / 2 : ℝ) * (Nmax : ℝ) := by
      have h2le : 2 ≤ 4 * C_Z * L := by nlinarith
      have hcz : 2 + C_Z * L ≤ 5 * C_Z * L := by linarith
      have hm := mul_le_mul_of_nonneg_left hcz (by linarith : (0 : ℝ) ≤ 8 * α)
      linarith
    exact h1.trans (h2.symm ▸ mul_le_mul h3 (pow_le_pow_left₀ (by linarith) (by linarith) k)
      (by positivity) (by positivity))
  linarith only [hsplit_S, hmed_S, hout_S]

private lemma hadamard_turan_lower_bound {K : Type} [Field K] [NumberField K]
    {𝔪 : Modulus K} {χ₁ χ : RayClassCharacter 𝔪} (hsq : χ₁ ^ 2 = 1)
    {d d' : AnalyticLFunctionData}
    (hd : HeckeTateSpecDH K (PrimitiveRayClassCharacter.of χ) d)
    (hd' : HeckeTateSpecDH K (PrimitiveRayClassCharacter.of (χ * χ₁)) d')
    {Cγ C_Z β₁ α T L : ℝ} {ρ : ℂ} {Nmax : ℕ}
    (hCγ_pos : 0 < Cγ) (hCZ1 : 1 ≤ C_Z) (h1β_pos : 0 < 1 - β₁) (hβ₁0 : 0 < β₁)
    (hα0 : 0 < α) (hα80 : α ≤ 1 / 80) (hL_half : 1 / 2 < L) (hαL_lo : 1 / 160 ≤ α * L)
    (hρ0 : 0 < ρ.re) (hρ1 : ρ.re < 1) (hρ_im : |ρ.im| ≤ T)
    (h1β_le_α : 1 - ρ.re ≤ α)
    (hzero1 : heckeLFunctionC (PrimitiveRayClassCharacter.of χ₁).character (β₁ : ℂ) = 0)
    (hzero : heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character ρ = 0)
    (hneq : χ ≠ χ₁ ∨ ρ ≠ (β₁ : ℂ))
    (hlogm : Real.log (Ideal.absNorm 𝔪.finitePart : ℝ) ≤ L)
    (hlogT4 : (Module.finrank ℚ K : ℝ) * Real.log (T + 4) ≤ 3 * L)
    (hNmax_disk : 16 + 160 * C_Z * (α * L) ≤ (Nmax : ℝ))
    (hNmax_err : 4 * (3 * Cγ + 5) * (α * L) ≤ (Nmax : ℝ))
    (hγ_d : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 3 →
      ‖logDeriv d.gammaFactor s‖ ≤ Cγ * (d.degree : ℝ) * Real.log (|s.im| + 3))
    (hγ_d' : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 3 →
      ‖logDeriv d'.gammaFactor s‖ ≤ Cγ * (d'.degree : ℝ) * Real.log (|s.im| + 3))
    (hloc_d : let s₀ : ℂ := (1 + α : ℂ) + (ρ.im : ℂ) * Complex.I
      (∀ {R : ℝ}, α ≤ R → R ≤ 1 →
        Set.Finite {ρ' : ℂ | d.entireCompletion ρ' = 0 ∧ ‖s₀ - ρ'‖ ≤ R} ∧
        ∀ S : Finset ℂ, (∀ ρ' ∈ S, ‖s₀ - ρ'‖ ≤ R) →
          (∑ ρ' ∈ S, (analyticOrderNatAt d.entireCompletion ρ' : ℝ)) ≤ 8 + 4 * C_Z * R * L) ∧
      (∀ {k : ℕ}, 2 ≤ k →
        Summable (fun ρ' : ℂ ↦ if 1 < ‖s₀ - ρ'‖ then
          (analyticOrderNatAt d.entireCompletion ρ' : ℝ) / ‖s₀ - ρ'‖ ^ (k + 1) else 0) ∧
        (∑' ρ' : ℂ, if 1 < ‖s₀ - ρ'‖ then
          (analyticOrderNatAt d.entireCompletion ρ' : ℝ) / ‖s₀ - ρ'‖ ^ (k + 1) else 0) ≤
          4 * (2 + C_Z * L)))
    (hloc_d' : let s₀ : ℂ := (1 + α : ℂ) + (ρ.im : ℂ) * Complex.I
      (∀ {R : ℝ}, α ≤ R → R ≤ 1 →
        Set.Finite {ρ' : ℂ | d'.entireCompletion ρ' = 0 ∧ ‖s₀ - ρ'‖ ≤ R} ∧
        ∀ S : Finset ℂ, (∀ ρ' ∈ S, ‖s₀ - ρ'‖ ≤ R) →
          (∑ ρ' ∈ S, (analyticOrderNatAt d'.entireCompletion ρ' : ℝ)) ≤ 8 + 4 * C_Z * R * L) ∧
      (∀ {k : ℕ}, 2 ≤ k →
        Summable (fun ρ' : ℂ ↦ if 1 < ‖s₀ - ρ'‖ then
          (analyticOrderNatAt d'.entireCompletion ρ' : ℝ) / ‖s₀ - ρ'‖ ^ (k + 1) else 0) ∧
        (∑' ρ' : ℂ, if 1 < ‖s₀ - ρ'‖ then
          (analyticOrderNatAt d'.entireCompletion ρ' : ℝ) / ‖s₀ - ρ'‖ ^ (k + 1) else 0) ≤
          4 * (2 + C_Z * L))) :
    let s₀ : ℂ := (1 + α : ℂ) + (ρ.im : ℂ) * Complex.I
    let Jk : ℕ → RayClassCharacter 𝔪 → ℂ := fun k ψ ↦ (-1 : ℂ) ^ k * iteratedDeriv k (fun z ↦
      -logDeriv (LSeries (TauCeti.normCoeff K ψ.toUnitaryIdealWeight.toIdealArithmeticFunction)) z)
      s₀ / (k.factorial : ℂ)
    ∃ k : ℕ, 10 * Nmax ≤ k ∧ k + 1 ≤ 11 * Nmax ∧
      Real.exp (-11 * (Nmax : ℝ)) ≤
        (2 * α) ^ (k + 1) * ‖if χ₁ = 1 then Jk k χ else Jk k χ + Jk k (χ * χ₁)‖ +
        3 * (Nmax : ℝ) * (1 / 10 : ℝ) ^ k +
        160 * Real.exp (33 * (Nmax : ℝ)) * ((1 - β₁) * L) := by
  intro s₀ Jk
  have hs₀_re : s₀.re = 1 + α := by simp [s₀]
  have hs₀_im : s₀.im = ρ.im := by simp [s₀]
  have hs₀_gt1 : 1 < s₀.re := by rw [hs₀_re]; linarith
  have hβ₁1 : β₁ < 1 := by linarith
  have hβ₁0c : 0 < (β₁ : ℂ).re := by rw [Complex.ofReal_re]; exact hβ₁0
  have hβ₁1c : (β₁ : ℂ).re < 1 := by rw [Complex.ofReal_re]; exact hβ₁1
  have h2α_norm : ‖((2 * α : ℝ) : ℂ)‖ = 2 * α :=
    Complex.norm_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * α)
  let raw : ℂ → ℕ := fun ρ' ↦ analyticOrderNatAt d.entireCompletion ρ' +
    if χ₁ = 1 then 0 else analyticOrderNatAt d'.entireCompletion ρ'
  let hasPole : Prop := χ = 1 ∨ (χ₁ ≠ 1 ∧ χ = χ₁)
  let μ : ℂ → ℕ := fun ρ' ↦ if hasPole ∧ ρ' = (β₁ : ℂ) then raw ρ' - 1 else raw ρ'
  have hμ_le (ρ' : ℂ) : μ ρ' ≤ raw ρ' := by dsimp only [μ]; split_ifs <;> omega
  have hraw_β₁ (hp : hasPole) : 1 ≤ raw (β₁ : ℂ) := by
    rcases hp with hχ1 | ⟨_, hχeq⟩
    · by_cases h1 : χ₁ = 1
      · have hord := analyticOrderNatAt_pos_of_hecke_zero χ hd hβ₁0c hβ₁1c (by rwa [hχ1, ← h1])
        dsimp only [raw]; omega
      · have hord' := analyticOrderNatAt_pos_of_hecke_zero (χ * χ₁) hd' hβ₁0c hβ₁1c
          (by rwa [hχ1, one_mul])
        dsimp only [raw]; rw [ite_eq_right h1]; omega
    · have hord := analyticOrderNatAt_pos_of_hecke_zero χ hd hβ₁0c hβ₁1c (by rwa [hχeq])
      dsimp only [raw]; omega
  have hμ_ρ : 1 ≤ μ ρ := by
    have hord := analyticOrderNatAt_pos_of_hecke_zero χ hd hρ0 hρ1 hzero
    dsimp only [μ]; split_ifs with hc
    · obtain ⟨hp, hρβ⟩ := hc
      have hχ₁ne : χ₁ ≠ 1 := fun h1 ↦ hp.elim
        (fun hχ1 ↦ hneq.elim (fun h ↦ h (hχ1.trans h1.symm)) (fun h ↦ h hρβ)) (fun h ↦ h.1 h1)
      have hχ1 : χ = 1 := hp.resolve_right fun h ↦ hneq.elim (fun h' ↦ h' h.2) (fun h' ↦ h' hρβ)
      have hord' := analyticOrderNatAt_pos_of_hecke_zero (χ * χ₁) hd' hβ₁0c hβ₁1c
        (by rwa [hχ1, one_mul])
      dsimp only [raw]; rw [ite_eq_right hχ₁ne, hρβ]; rw [hρβ] at hord; omega
    · dsimp only [raw]; omega
  have hnorm_s₀ρ_eq : ‖s₀ - ρ‖ = 1 + α - ρ.re := by
    rw [show s₀ - ρ = ((1 + α - ρ.re : ℝ) : ℂ) from Complex.ext (by simp [s₀]) (by simp [s₀]),
      Complex.norm_of_nonneg (by linarith)]
  have hnorm_s₀ρ : ‖s₀ - ρ‖ ≤ 2 * α := by linarith
  have h20α_le1 : 20 * α ≤ 1 := by linarith
  let S_near : Finset ℂ := ((hloc_d.1 (by linarith) h20α_le1).1.union
    (hloc_d'.1 (by linarith) h20α_le1).1).toFinset
  have hmem_near {ρ' : ℂ} (hμ0 : μ ρ' ≠ 0) (hle : ‖s₀ - ρ'‖ ≤ 20 * α) : ρ' ∈ S_near := by
    have hraw0 : raw ρ' ≠ 0 := fun h0 ↦ hμ0 (Nat.eq_zero_of_le_zero (h0 ▸ hμ_le ρ'))
    have hzero_of {e : AnalyticLFunctionData} {ψ : PrimitiveRayClassCharacter K}
        (he : HeckeTateSpecDH K ψ e)
        (hm : analyticOrderNatAt e.entireCompletion ρ' ≠ 0) : e.entireCompletion ρ' = 0 := by
      by_contra hne
      exact hm (by rw [analyticOrderNatAt,
        (he.2.2.2.2.2.2.2.2.1.differentiable_entireCompletion.analyticAt
          ρ').analyticOrderAt_eq_zero.mpr hne]; simp)
    rw [Set.Finite.mem_toFinset]
    by_cases h1 : analyticOrderNatAt d.entireCompletion ρ' ≠ 0
    · exact Or.inl ⟨hzero_of hd h1, hle⟩
    · have h2 : analyticOrderNatAt d'.entireCompletion ρ' ≠ 0 := by
        dsimp only [raw] at hraw0; split_ifs at hraw0 <;> omega
      exact Or.inr ⟨hzero_of hd' h2, hle⟩
  let S_mult : Finset (Σ _ : ℂ, ℕ) := S_near.sigma fun ρ' ↦ Finset.range (μ ρ')
  have hρ_mem : ⟨ρ, 0⟩ ∈ S_mult := Finset.mem_sigma.mpr
    ⟨hmem_near (Nat.pos_iff_ne_zero.mp hμ_ρ) (hnorm_s₀ρ.trans (by linarith)),
     Finset.mem_range.mpr hμ_ρ⟩
  have hcard_le : S_mult.card ≤ Nmax := by
    have h2 : ∀ ρ' ∈ S_near, ‖s₀ - ρ'‖ ≤ 20 * α := fun ρ' hρ' ↦ by
      rw [Set.Finite.mem_toFinset] at hρ'; exact hρ'.elim And.right And.right
    have hd_cnt := (hloc_d.1 (by linarith : α ≤ 20 * α) h20α_le1).2 S_near h2
    have hd'_cnt := (hloc_d'.1 (by linarith : α ≤ 20 * α) h20α_le1).2 S_near h2
    have hsum_le : (S_mult.card : ℝ) ≤ (Nmax : ℝ) := by
      rw [Finset.card_sigma, Nat.cast_sum]
      calc ∑ ρ' ∈ S_near, ((Finset.range (μ ρ')).card : ℝ)
          ≤ ∑ ρ' ∈ S_near, ((analyticOrderNatAt d.entireCompletion ρ' : ℝ) +
              (analyticOrderNatAt d'.entireCompletion ρ' : ℝ)) :=
            Finset.sum_le_sum fun ρ' _ ↦ by
              rw [Finset.card_range]
              have hle : (μ ρ' : ℝ) ≤ (raw ρ' : ℝ) := Nat.cast_le.mpr (hμ_le ρ')
              dsimp only [raw] at hle; split_ifs at hle <;> push_cast at hle <;> linarith
        _ = _ := Finset.sum_add_distrib
        _ ≤ (Nmax : ℝ) := by linarith
    exact_mod_cast hsum_le
  have h1_le_zρ : 1 ≤ ‖((2 * α : ℝ) : ℂ) / (s₀ - ρ)‖ := by
    rw [norm_div, h2α_norm, one_le_div (by linarith)]; exact hnorm_s₀ρ
  obtain ⟨k', hk'_mem, hk'_turan⟩ := exists_turan_powerSum_ge S_mult ⟨⟨ρ, 0⟩, hρ_mem⟩
    (fun x ↦ ((2 * α : ℝ) : ℂ) / (s₀ - x.1)) hρ_mem h1_le_zρ (10 * Nmax)
  obtain ⟨hk'_lo, hk'_hi⟩ := Finset.mem_Icc.mp hk'_mem
  let k : ℕ := k' - 1
  have hk_add : k + 1 = k' := by omega
  have hk_lo : 10 * Nmax ≤ k := by omega
  have hk_hi : k + 1 ≤ 11 * Nmax := by omega
  have hk2 : 2 ≤ k := by omega
  refine ⟨k, hk_lo, hk_hi, ?_⟩
  have hTuran_exp : Real.exp (-11 * (Nmax : ℝ)) ≤
      ‖∑ ρ' ∈ S_near, (μ ρ' : ℂ) * (((2 * α : ℝ) : ℂ) / (s₀ - ρ')) ^ (k + 1)‖ := by
    rw [← show ∑ x ∈ S_mult, (((2 * α : ℝ) : ℂ) / (s₀ - x.1)) ^ k' =
        ∑ ρ' ∈ S_near, (μ ρ' : ℂ) * (((2 * α : ℝ) : ℂ) / (s₀ - ρ')) ^ (k + 1) by
      rw [Finset.sum_sigma, hk_add]; exact Finset.sum_congr rfl fun _ _ ↦ by simp]
    exact (turan_powerSum_exp_lower_bound (Finset.card_pos.mpr ⟨⟨ρ, 0⟩, hρ_mem⟩) hcard_le).trans
      hk'_turan
  obtain ⟨err1, herr1_bd, herr1_eq⟩ := hecke_kth_deriv_decomposition χ hd hCγ_pos.le hγ_d hs₀_gt1
    (by linarith) (by rw [hs₀_im]) (by omega : 1 ≤ k)
  obtain ⟨err2, herr2_bd, herr2_eq⟩ := hecke_kth_deriv_decomposition (χ * χ₁) hd' hCγ_pos.le hγ_d'
    hs₀_gt1 (by linarith) (by rw [hs₀_im]) (by omega : 1 ≤ k)
  have hsum_ent {e : AnalyticLFunctionData} {ψ : RayClassCharacter 𝔪}
      (he : HeckeTateSpecDH K (PrimitiveRayClassCharacter.of ψ) e) :
      Summable fun ρ' : ℂ ↦ ‖(analyticOrderNatAt e.entireCompletion ρ' : ℂ) *
        (s₀ - ρ')⁻¹ ^ (k + 1)‖ := by
    obtain ⟨hord, h0, hstrip, _⟩ := entireCompletion_properties_of_spec ψ he
    exact (iteratedDeriv_logDeriv_entireCompletion_eq_tsum he.2.2.2.2.2.2.2.2.1
      hord h0 hstrip hs₀_gt1 (by omega)).1
  have hsum_d_norm := hsum_ent hd
  have hsum_d'_norm := hsum_ent hd'
  have hnorm_term (e : AnalyticLFunctionData) (ρ' : ℂ) :
      (2 * α) ^ (k + 1) * ‖(analyticOrderNatAt e.entireCompletion ρ' : ℂ) *
        (s₀ - ρ')⁻¹ ^ (k + 1)‖ =
      (analyticOrderNatAt e.entireCompletion ρ' : ℝ) * (2 * α / ‖s₀ - ρ'‖) ^ (k + 1) := by
    rw [norm_mul, Complex.norm_natCast, norm_pow, norm_inv, div_pow, inv_pow]; ring
  have htail_d := hadamard_medium_and_outer_single hα0 hα80 hCZ1 hL_half hk2 hNmax_disk
    (fun hR1 hR2 ↦ (hloc_d.1 hR1 hR2).2) (hloc_d.2 hk2).1 (hloc_d.2 hk2).2
    ((hsum_d_norm.mul_left _).congr (hnorm_term d))
  have htail_d' := hadamard_medium_and_outer_single hα0 hα80 hCZ1 hL_half hk2 hNmax_disk
    (fun hR1 hR2 ↦ (hloc_d'.1 hR1 hR2).2) (hloc_d'.2 hk2).1 (hloc_d'.2 hk2).2
    ((hsum_d'_norm.mul_left _).congr (hnorm_term d'))
  let termμ : ℂ → ℂ := fun ρ' ↦ (μ ρ' : ℂ) * (((2 * α : ℝ) : ℂ) / (s₀ - ρ')) ^ (k + 1)
  have htermμ_le (ρ' : ℂ) : ‖termμ ρ'‖ ≤
      (analyticOrderNatAt d.entireCompletion ρ' : ℝ) * (2 * α / ‖s₀ - ρ'‖) ^ (k + 1) +
      (analyticOrderNatAt d'.entireCompletion ρ' : ℝ) * (2 * α / ‖s₀ - ρ'‖) ^ (k + 1) := by
    dsimp only [termμ]
    rw [norm_mul, Complex.norm_natCast, norm_pow, norm_div, h2α_norm]
    have hμ_raw : (μ ρ' : ℝ) ≤ (analyticOrderNatAt d.entireCompletion ρ' : ℝ) +
        (analyticOrderNatAt d'.entireCompletion ρ' : ℝ) := by
      have h1 : (μ ρ' : ℝ) ≤ (raw ρ' : ℝ) := Nat.cast_le.mpr (hμ_le ρ')
      dsimp only [raw] at h1; split_ifs at h1 <;> push_cast at h1 <;> linarith
    nlinarith [pow_nonneg (div_nonneg (by linarith : (0 : ℝ) ≤ 2 * α) (norm_nonneg (s₀ - ρ')))
      (k + 1)]
  have hsum_termμ_norm : Summable fun ρ' ↦ ‖termμ ρ'‖ :=
    (((hsum_d_norm.mul_left _).congr (hnorm_term d)).add
      ((hsum_d'_norm.mul_left _).congr (hnorm_term d'))).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) htermμ_le
  let w' : ℂ := if χ₁ = 1 then 0 else 1
  let err_tot : ℂ := err1 + w' * err2
  let pole_term : ℂ := if hasPole then
    (((2 * α : ℝ) : ℂ) / (s₀ - (β₁ : ℂ))) ^ (k + 1) - (((2 * α : ℝ) : ℂ) / (s₀ - 1)) ^ (k + 1)
    else 0
  have hG_ident : (((2 * α : ℝ) : ℂ) ^ (k + 1)) *
        (-(if χ₁ = 1 then Jk k χ else Jk k χ + Jk k (χ * χ₁))) =
      (∑' ρ' : ℂ, termμ ρ') + pole_term - (((2 * α : ℝ) : ℂ) ^ (k + 1)) * err_tot := by
    have hraw_tsum : (((2 * α : ℝ) : ℂ) ^ (k + 1)) *
          ((∑' ρ' : ℂ, (analyticOrderNatAt d.entireCompletion ρ' : ℂ) * (s₀ - ρ')⁻¹ ^ (k + 1)) +
          w' * ∑' ρ' : ℂ, (analyticOrderNatAt d'.entireCompletion ρ' : ℂ) *
            (s₀ - ρ')⁻¹ ^ (k + 1)) =
        ∑' ρ' : ℂ, (raw ρ' : ℂ) * (((2 * α : ℝ) : ℂ) / (s₀ - ρ')) ^ (k + 1) := by
      rw [← tsum_mul_left, ← hsum_d_norm.of_norm.tsum_add (hsum_d'_norm.of_norm.mul_left w'),
        ← tsum_mul_left]
      refine tsum_congr fun ρ' ↦ ?_
      dsimp only [raw, w']; split_ifs <;>
        simp [div_eq_mul_inv, mul_pow] <;> ring
    have hμ_diff : (∑' ρ' : ℂ, (raw ρ' : ℂ) * (((2 * α : ℝ) : ℂ) / (s₀ - ρ')) ^ (k + 1)) =
        (∑' ρ' : ℂ, termμ ρ') +
        if hasPole then (((2 * α : ℝ) : ℂ) / (s₀ - (β₁ : ℂ))) ^ (k + 1) else 0 := by
      have hpt_eq (ρ' : ℂ) : (raw ρ' : ℂ) * (((2 * α : ℝ) : ℂ) / (s₀ - ρ')) ^ (k + 1) =
          termμ ρ' + (if hasPole ∧ ρ' = (β₁ : ℂ) then
            (((2 * α : ℝ) : ℂ) / (s₀ - (β₁ : ℂ))) ^ (k + 1) else 0) := by
        dsimp only [termμ, μ]; split_ifs with hc
        · obtain ⟨hp, rfl⟩ := hc; rw [Nat.cast_sub (hraw_β₁ hp)]; push_cast; ring
        · ring
      rw [tsum_congr hpt_eq, hsum_termμ_norm.of_norm.tsum_add]
      · congr 1; by_cases hp : hasPole
        · rw [ite_eq_left hp]
          have hfn : (fun ρ' : ℂ ↦ if hasPole ∧ ρ' = (β₁ : ℂ) then
              (((2 * α : ℝ) : ℂ) / (s₀ - (β₁ : ℂ))) ^ (k + 1) else 0) =
              fun ρ' : ℂ ↦ if ρ' = (β₁ : ℂ) then
                (((2 * α : ℝ) : ℂ) / (s₀ - (β₁ : ℂ))) ^ (k + 1) else 0 :=
            funext fun ρ' ↦ by simp [hp]
          rw [hfn, tsum_ite_eq]
        · simp [hp]
      · exact summable_of_ne_finset_zero (s := {(β₁ : ℂ)}) fun ρ' hρ' ↦ by
          simp [Finset.mem_singleton.not.mp hρ']
    have hpole_eq : (if χ = 1 then (s₀ - 1)⁻¹ ^ (k + 1) else (0 : ℂ)) +
          w' * (if χ * χ₁ = 1 then (s₀ - 1)⁻¹ ^ (k + 1) else 0) =
        if hasPole then (s₀ - 1)⁻¹ ^ (k + 1) else 0 := by
      dsimp only [w', hasPole]; by_cases h1 : χ₁ = 1
      · simp [h1]
      · by_cases hχ1 : χ = 1
        · simp [h1, hχ1]
        · have hiff : χ * χ₁ = 1 ↔ χ = χ₁ :=
            ⟨fun h ↦ by calc χ = χ * χ₁ ^ 2 := by rw [hsq, mul_one]
                _ = (χ * χ₁) * χ₁ := by rw [sq, mul_assoc]
                _ = χ₁ := by rw [h, one_mul],
             fun h ↦ by rw [h, ← sq, hsq]⟩
          simp [h1, hχ1, hiff]
    have hJk_eq : -(if χ₁ = 1 then Jk k χ else Jk k χ + Jk k (χ * χ₁)) =
        ((∑' ρ' : ℂ, (analyticOrderNatAt d.entireCompletion ρ' : ℂ) * (s₀ - ρ')⁻¹ ^ (k + 1)) +
         w' * ∑' ρ' : ℂ, (analyticOrderNatAt d'.entireCompletion ρ' : ℂ) * (s₀ - ρ')⁻¹ ^ (k + 1)) -
        (if hasPole then (s₀ - 1)⁻¹ ^ (k + 1) else 0) - err_tot := by
      have h1 : (if χ₁ = 1 then Jk k χ else Jk k χ + Jk k (χ * χ₁)) =
          Jk k χ + w' * Jk k (χ * χ₁) := by dsimp only [w']; split_ifs <;> simp
      rw [h1, ← hpole_eq]; dsimp only [Jk, err_tot]; rw [herr1_eq, herr2_eq]; ring
    rw [hJk_eq, mul_sub, mul_sub, hraw_tsum, hμ_diff]
    dsimp only [pole_term]; split_ifs <;> [rw [div_eq_mul_inv, mul_pow]; skip] <;> ring
  have hsum_out_n : Summable fun ρ' : ℂ ↦ ‖if 20 * α < ‖s₀ - ρ'‖ then termμ ρ' else 0‖ :=
    hsum_termμ_norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun _ ↦ by split_ifs <;> [exact le_rfl; simp])
  have hsplit_near : (∑' ρ' : ℂ, termμ ρ') = (∑ ρ' ∈ S_near, termμ ρ') +
      (∑' ρ' : ℂ, if 20 * α < ‖s₀ - ρ'‖ then termμ ρ' else 0) := by
    have hsum_in : Summable fun ρ' : ℂ ↦ if ρ' ∈ S_near then termμ ρ' else 0 :=
      summable_of_ne_finset_zero (s := S_near) fun ρ' hρ' ↦ by simp [hρ']
    have hpt (ρ' : ℂ) : termμ ρ' = (if ρ' ∈ S_near then termμ ρ' else 0) +
        (if 20 * α < ‖s₀ - ρ'‖ then termμ ρ' else 0) := by
      by_cases hgt : 20 * α < ‖s₀ - ρ'‖
      · have hnot : ρ' ∉ S_near := fun hm ↦ by
          rw [Set.Finite.mem_toFinset] at hm; linarith [hm.elim And.right And.right]
        rw [ite_eq_right hnot, ite_eq_left hgt, zero_add]
      · by_cases hμ0 : μ ρ' = 0
        · simp [termμ, hμ0]
        · rw [ite_eq_left (hmem_near hμ0 (not_lt.mp hgt)), ite_eq_right hgt, add_zero]
    rw [tsum_congr hpt, hsum_in.tsum_add hsum_out_n.of_norm,
      tsum_eq_sum (s := S_near) (fun _ h ↦ ite_eq_right h)]
    congr 1; exact Finset.sum_congr rfl fun _ h ↦ ite_eq_left h
  have hout_norm : ‖∑' ρ' : ℂ, if 20 * α < ‖s₀ - ρ'‖ then termμ ρ' else 0‖ ≤
      2 * (Nmax : ℝ) * (1 / 10 : ℝ) ^ k := by
    have hsd : Summable fun ρ' : ℂ ↦ if 20 * α < ‖s₀ - ρ'‖ then
        (analyticOrderNatAt d.entireCompletion ρ' : ℝ) * (2 * α / ‖s₀ - ρ'‖) ^ (k + 1) else 0 :=
      ((hsum_d_norm.mul_left _).congr (hnorm_term d)).of_nonneg_of_le
        (fun _ ↦ by split_ifs <;> positivity) (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity])
    have hsd' : Summable fun ρ' : ℂ ↦ if 20 * α < ‖s₀ - ρ'‖ then
        (analyticOrderNatAt d'.entireCompletion ρ' : ℝ) * (2 * α / ‖s₀ - ρ'‖) ^ (k + 1) else 0 :=
      ((hsum_d'_norm.mul_left _).congr (hnorm_term d')).of_nonneg_of_le
        (fun _ ↦ by split_ifs <;> positivity) (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity])
    exact (norm_tsum_le_tsum_norm hsum_out_n).trans
      ((hsum_out_n.tsum_le_tsum (fun ρ' ↦ by split_ifs <;> [exact htermμ_le ρ'; simp])
        (hsd.add hsd')).trans (by rw [hsd.tsum_add hsd']; linarith))
  have herr_norm : (2 * α) ^ (k + 1) * ‖err_tot‖ ≤ (Nmax : ℝ) * (1 / 10 : ℝ) ^ k := by
    have hsingle {e : ℂ} (he : ‖e‖ ≤ (4 : ℝ) ^ k * (Cγ * (Module.finrank ℚ K : ℝ) *
        Real.log (|ρ.im| + 4) + 3 * Real.log (Ideal.absNorm 𝔪.finitePart : ℝ) + 1)) :
        ‖e‖ ≤ (4 : ℝ) ^ k * ((3 * Cγ + 5) * L) := by
      have hlog_im : Real.log (|ρ.im| + 4) ≤ Real.log (T + 4) :=
        Real.log_le_log (by linarith [abs_nonneg ρ.im]) (by linarith [hρ_im])
      have hm1 := mul_le_mul_of_nonneg_left hlog_im
        (mul_nonneg hCγ_pos.le (Nat.cast_nonneg (Module.finrank ℚ K)))
      have hm2 := mul_le_mul_of_nonneg_left hlogT4 hCγ_pos.le
      exact he.trans (mul_le_mul_of_nonneg_left
        (by linarith only [hm1, hm2, hlogm, hL_half]) (by positivity))
    have h1 : ‖err_tot‖ ≤ 2 * ((4 : ℝ) ^ k * ((3 * Cγ + 5) * L)) := by
      have hnn : 0 ≤ (4 : ℝ) ^ k * ((3 * Cγ + 5) * L) := by positivity
      dsimp only [err_tot, w']; split_ifs
      · rw [zero_mul, add_zero]; linarith only [hsingle herr1_bd, hnn]
      · rw [one_mul]
        exact (norm_add_le _ _).trans (by linarith only [hsingle herr1_bd, hsingle herr2_bd])
    calc (2 * α) ^ (k + 1) * ‖err_tot‖
        ≤ (2 * α) ^ (k + 1) * (2 * ((4 : ℝ) ^ k * ((3 * Cγ + 5) * L))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (4 * (3 * Cγ + 5) * (α * L)) * (8 * α) ^ k := by
          rw [pow_succ', mul_pow, mul_pow, show (8 : ℝ) ^ k = (2 : ℝ) ^ k * (4 : ℝ) ^ k by
            rw [← mul_pow]; norm_num]; ring
      _ ≤ (Nmax : ℝ) * (1 / 10 : ℝ) ^ k :=
          mul_le_mul hNmax_err (pow_le_pow_left₀ (by linarith) (by linarith) k)
            (by positivity) (Nat.cast_nonneg _)
  have hpole_norm : ‖pole_term‖ ≤ 160 * Real.exp (33 * (Nmax : ℝ)) * ((1 - β₁) * L) := by
    dsimp only [pole_term]; split_ifs
    · have hre1 : α ≤ ‖s₀ - 1‖ :=
        (by simp [s₀] : α ≤ (s₀ - 1).re).trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
      have hreβ : α ≤ ‖s₀ - (β₁ : ℂ)‖ :=
        (by simp [s₀]; linarith : α ≤ (s₀ - (β₁ : ℂ)).re).trans
          ((le_abs_self _).trans (Complex.abs_re_le_norm _))
      have hdiff_n : ‖(s₀ - (β₁ : ℂ)) - (s₀ - 1)‖ = 1 - β₁ := by
        rw [show (s₀ - (β₁ : ℂ)) - (s₀ - 1) = ((1 - β₁ : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_of_nonneg h1β_pos.le]
      rw [show (((2 * α : ℝ) : ℂ) / (s₀ - (β₁ : ℂ))) ^ (k + 1) -
            (((2 * α : ℝ) : ℂ) / (s₀ - 1)) ^ (k + 1) =
          (((2 * α : ℝ) : ℂ) ^ (k + 1)) * ((s₀ - (β₁ : ℂ))⁻¹ ^ (k + 1) - (s₀ - 1)⁻¹ ^ (k + 1)) by
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_pow, mul_pow]; ring, norm_mul, norm_pow, h2α_norm]
      have hnb := norm_inv_pow_sub_inv_pow_le hα0 hreβ hre1 k
      rw [hdiff_n] at hnb
      have hinvα : (1 - β₁) / α ≤ 160 * ((1 - β₁) * L) := by
        rw [div_le_iff₀ hα0]
        have hm := mul_le_mul_of_nonneg_left hαL_lo h1β_pos.le; linarith only [hm]
      calc _ ≤ (2 * α) ^ (k + 1) * (((k + 1 : ℕ) : ℝ) * (1 - β₁) / α ^ (k + 2)) :=
            mul_le_mul_of_nonneg_left hnb (by positivity)
        _ = ((2 : ℝ) ^ (k + 1) * ((k + 1 : ℕ) : ℝ)) * ((1 - β₁) / α) := by
            rw [mul_pow, show α ^ (k + 2) = α ^ (k + 1) * α by rw [pow_succ]]
            field_simp [hα0.ne']
        _ ≤ ((4 : ℝ) ^ (k + 1) * ((k + 1 : ℕ) : ℝ)) * ((1 - β₁) / α) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (Nat.cast_nonneg _)) (by positivity)
        _ ≤ Real.exp (33 * (Nmax : ℝ)) * (160 * ((1 - β₁) * L)) :=
            mul_le_mul (four_pow_k_add_one_mul_le_exp hk_hi) hinvα (by positivity) (by positivity)
        _ = 160 * Real.exp (33 * (Nmax : ℝ)) * ((1 - β₁) * L) := by ring
    · rw [norm_zero]; positivity
  have hsum_eq_alg : ∑ ρ' ∈ S_near, termμ ρ' =
      (((2 * α : ℝ) : ℂ) ^ (k + 1)) * (-(if χ₁ = 1 then Jk k χ else Jk k χ + Jk k (χ * χ₁))) -
      (∑' ρ' : ℂ, if 20 * α < ‖s₀ - ρ'‖ then termμ ρ' else 0) - pole_term +
      (((2 * α : ℝ) : ℂ) ^ (k + 1)) * err_tot := by
    linear_combination -hG_ident - hsplit_near
  have hsc (z : ℂ) : ‖(((2 * α : ℝ) : ℂ) ^ (k + 1)) * z‖ = (2 * α) ^ (k + 1) * ‖z‖ := by
    rw [norm_mul, norm_pow, h2α_norm]
  have htri : ‖∑ ρ' ∈ S_near, termμ ρ'‖ ≤
      (2 * α) ^ (k + 1) * ‖if χ₁ = 1 then Jk k χ else Jk k χ + Jk k (χ * χ₁)‖ +
      ‖∑' ρ' : ℂ, if 20 * α < ‖s₀ - ρ'‖ then termμ ρ' else 0‖ +
      ‖pole_term‖ + (2 * α) ^ (k + 1) * ‖err_tot‖ := by
    rw [hsum_eq_alg]
    have h1 := norm_add_le ((((2 * α : ℝ) : ℂ) ^ (k + 1)) *
      (-(if χ₁ = 1 then Jk k χ else Jk k χ + Jk k (χ * χ₁))) -
      (∑' ρ' : ℂ, if 20 * α < ‖s₀ - ρ'‖ then termμ ρ' else 0) - pole_term)
      ((((2 * α : ℝ) : ℂ) ^ (k + 1)) * err_tot)
    have h2 := norm_sub_le ((((2 * α : ℝ) : ℂ) ^ (k + 1)) *
      (-(if χ₁ = 1 then Jk k χ else Jk k χ + Jk k (χ * χ₁))) -
      (∑' ρ' : ℂ, if 20 * α < ‖s₀ - ρ'‖ then termμ ρ' else 0)) pole_term
    have h3 := norm_sub_le ((((2 * α : ℝ) : ℂ) ^ (k + 1)) *
      (-(if χ₁ = 1 then Jk k χ else Jk k χ + Jk k (χ * χ₁))))
      (∑' ρ' : ℂ, if 20 * α < ‖s₀ - ρ'‖ then termμ ρ' else 0)
    rw [hsc, norm_neg] at h3; rw [hsc] at h1
    linarith only [h1, h2, h3]
  linarith only [hTuran_exp, htri, hout_norm, herr_norm, hpole_norm]

/-! ### 2. Main Theorems: Deuring–Heilbronn Zero Repulsion & Combined Zero-Free Region -/

/-- **Unconditional Deuring–Heilbronn zero repulsion** for Hecke `L`-functions of ray class
characters: a real zero `β₁ ∈ (0, 1)` of any real character `χ₁` (`χ₁ ^ 2 = 1`) pushes every
other zero `ρ` of every character `χ` modulo `𝔪` with `|Im ρ| ≤ T` away from `Re s = 1` by
`min c_DH (c_DH * log ((C_DH * (1 - β₁) * log M)⁻¹) / log M)`, where
`M = |d_K| * N(𝔪_f) * [K : ℚ]^[K : ℚ] * T^[K : ℚ]`. -/
theorem deuring_heilbronn_repulsion
    (hHT : ∀ (K : Type) [Field K] [NumberField K] (χ : PrimitiveRayClassCharacter K),
      ∃ d : AnalyticLFunctionData,
        d.degree = Module.finrank ℚ K ∧
        (d.conductor : ℕ) = (NumberField.discr K).natAbs * Ideal.absNorm χ.conductor.finitePart ∧
        d.coeff = TauCeti.normCoeff K χ.character.toUnitaryIdealWeight.toIdealArithmeticFunction ∧
        (∀ μ ∈ d.gammaR, μ = 0 ∨ μ = 1) ∧ (∀ ν ∈ d.gammaC, ν = 0) ∧
        (χ.character ≠ 1 → d.polarOrder = 0) ∧
        (χ.character = 1 → d.polarOrder = Finsupp.single 0 1 + Finsupp.single 1 1) ∧
        d.HasDirichletAgreement ∧ d.HasMeromorphicContinuation ∧
        d.HasFunctionalEquation ∧ d.IsFiniteOrder ∧
        (χ.character ≠ 1 → Differentiable ℂ (lFunction d)) ∧
        (χ.character = 1 → ∀ s : ℂ, s ≠ 1 → AnalyticAt ℂ (lFunction d) s)) :
    ∃ (c_DH C_DH : ℝ), 0 < c_DH ∧ 1 ≤ C_DH ∧
      ∀ (K : Type) [Field K] [NumberField K] (𝔪 : GlobalNumberFields.Modulus K)
        (χ₁ : GlobalNumberFields.RayClassCharacter 𝔪) (β₁ : ℝ),
        χ₁ ^ 2 = 1 → 0 < β₁ → β₁ < 1 →
        heckeLFunctionC (PrimitiveRayClassCharacter.of χ₁).character (β₁ : ℂ) = 0 →
        ∀ (χ : GlobalNumberFields.RayClassCharacter 𝔪) (ρ : ℂ) (T : ℝ),
          1 ≤ T → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ T →
          heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character ρ = 0 →
          (χ ≠ χ₁ ∨ ρ ≠ (β₁ : ℂ)) →
          let M : ℝ := (((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
            (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) *
            T ^ (Module.finrank ℚ K)
          min c_DH (c_DH * Real.log ((C_DH * (1 - β₁) * Real.log M)⁻¹) / Real.log M) ≤
            1 - ρ.re := by
  obtain ⟨_, A, _, hA1, hStrip⟩ := hecke_strip_and_band_bounds hHT
  obtain ⟨Cγ, hCγ_pos, hCγ_bd⟩ := norm_logDeriv_gammaFactor_le
  obtain ⟨C_Z, hCZ1, hLocal⟩ := hecke_local_zero_sum_and_counts hHT
  obtain ⟨c₀, A_Y, C_Y, hc₀_pos, hAY1, hCY0, hSieve⟩ := deuring_prime_dyadic_bound hHT
  set C_N : ℝ := max (320 * C_Z) (max (320 * (3 * A + 1))
    (max (200 * (A_Y + 2 * C_Y)) (4 * (3 * Cγ + 5) + 32)))
  set B₀ : ℝ := 2 * (409760 + 4 * (9 + 3 * A))
  set C_DH : ℝ := max (2 * B₀ * Real.exp (44 * (C_N + 5120) / 160)) (max (1 / c₀) 48)
  set c_DH : ℝ := min (1 / 80) (1 / (44 * (C_N + 5120)))
  have hCN_CZ : 320 * C_Z ≤ C_N := le_max_left _ _
  have hCN_A : 320 * (3 * A + 1) ≤ C_N := (le_max_left _ _).trans (le_max_right _ _)
  have hCN_Y : 200 * (A_Y + 2 * C_Y) ≤ C_N :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hCN_err : 4 * (3 * Cγ + 5) + 32 ≤ C_N :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hCN_pos : 0 < C_N := by linarith only [hCZ1, hCN_CZ]
  have hCDH_48 : 48 ≤ C_DH := (le_max_right _ _).trans (le_max_right _ _)
  have hCDH_c0 : 1 / c₀ ≤ C_DH := (le_max_left _ _).trans (le_max_right _ _)
  have hCDH_exp : 2 * B₀ * Real.exp (44 * (C_N + 5120) / 160) ≤ C_DH := le_max_left _ _
  have hcDH_pos : 0 < c_DH := lt_min (by norm_num) (by positivity)
  refine ⟨c_DH, C_DH, hcDH_pos, by linarith only [hCDH_48],
    fun K _ _ 𝔪 χ₁ β₁ hsq hβ₁0 hβ₁1 hzero1 χ ρ T hT1 hρ0 hρ1 hρ_im hzero hneq ↦ ?_⟩
  intro M
  set L : ℝ := Real.log M
  have hQ2 := two_le_modulusAnalyticConductor_of_real_zero K 𝔪 χ₁ β₁ hβ₁0 hβ₁1 hzero1
  obtain ⟨hL_half, hlogQ_le, hlogm_le, hlogT4, hlogQ3⟩ := conductor_log_le_helpers 𝔪 hT1 hQ2
  have hL_pos : 0 < L := by linarith only [hL_half]
  have h1β₁_pos : 0 < 1 - β₁ := by linarith only [hβ₁1]
  by_cases hρ_far : c_DH ≤ 1 - ρ.re
  · exact (min_le_left _ _).trans hρ_far
  by_cases hβ₁_far : 1 ≤ C_DH * (1 - β₁) * L
  · refine (min_le_right _ _).trans ?_
    have hlog0 : Real.log ((C_DH * (1 - β₁) * L)⁻¹) ≤ 0 :=
      Real.log_nonpos (by positivity) (inv_le_one_of_one_le₀ hβ₁_far)
    have hneg : c_DH * Real.log ((C_DH * (1 - β₁) * L)⁻¹) / L ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hcDH_pos.le hlog0) hL_pos.le
    linarith only [hneg, hρ1]
  push Not at hρ_far hβ₁_far
  have h1β₁_lt24 : 1 - β₁ < 1 / 24 := by
    have h1 := mul_le_mul_of_nonneg_right hCDH_48 (mul_nonneg h1β₁_pos.le hL_pos.le)
    have h2 := mul_le_mul_of_nonneg_left hL_half.le h1β₁_pos.le
    linarith only [h1, h2, hβ₁_far]
  have hsmall_sieve : (1 - β₁) * Real.log (((NumberField.discr K).natAbs *
      Ideal.absNorm 𝔪.finitePart * (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) ≤ c₀ := by
    have h1 : (1 / c₀) * ((1 - β₁) * L) ≤ 1 := by
      have hm := mul_le_mul_of_nonneg_right hCDH_c0 (mul_nonneg h1β₁_pos.le hL_pos.le)
      linarith only [hm, hβ₁_far]
    have h2 : (1 - β₁) * L ≤ c₀ := by
      have hmul := mul_le_mul_of_nonneg_left h1 hc₀_pos.le
      rwa [← mul_assoc, mul_one_div_cancel hc₀_pos.ne', one_mul, mul_one] at hmul
    exact (mul_le_mul_of_nonneg_left hlogQ_le h1β₁_pos.le).trans h2
  obtain ⟨Y₀, hY2, _, hYm8, hlogY, hdyad⟩ := hSieve K 𝔪 χ₁ β₁ hsq (by linarith only [h1β₁_lt24])
    hβ₁1 h1β₁_lt24 hzero1 hsmall_sieve
  set α : ℝ := max (1 - ρ.re) (1 / (160 * L))
  have hα0 : 0 < α := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hα80 : α ≤ 1 / 80 := max_le (hρ_far.le.trans (min_le_left _ _)) (by
    rw [div_le_iff₀ (by positivity)]; linarith only [hL_half])
  have hαL_lo : 1 / 160 ≤ α * L := by
    have h2 := mul_le_mul_of_nonneg_right (le_max_right (1 - ρ.re) (1 / (160 * L))) hL_pos.le
    rwa [div_mul_eq_mul_div, one_mul, show L / (160 * L) = 1 / 160 by field_simp [hL_pos.ne']] at h2
  have hαL_nn : 0 ≤ α * L := by linarith only [hαL_lo]
  set Nmax : ℕ := max 32 (Nat.ceil (C_N * (α * L)))
  have hN16 : 16 ≤ Nmax := le_trans (by norm_num) (le_max_left _ _)
  have hN_ge32 : (32 : ℝ) ≤ (Nmax : ℝ) := by
    exact_mod_cast le_max_left 32 (Nat.ceil (C_N * (α * L)))
  have hN_geCN : C_N * (α * L) ≤ (Nmax : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 32 (Nat.ceil (C_N * (α * L))))
  have hN_le : (Nmax : ℝ) ≤ (C_N + 5120) * (α * L) := by
    rcases le_total 32 (Nat.ceil (C_N * (α * L))) with hle | hge
    · rw [show Nmax = Nat.ceil (C_N * (α * L)) from max_eq_right hle]
      have hceil : (Nat.ceil (C_N * (α * L)) : ℝ) < C_N * (α * L) + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg hCN_pos.le hαL_nn)
      linarith only [hceil, hαL_lo]
    · rw [show Nmax = 32 from max_eq_left hge]; push_cast
      have h0 := mul_nonneg hCN_pos.le hαL_nn; linarith only [hαL_lo, h0]
  have hNmax_disk : 16 + 160 * C_Z * (α * L) ≤ (Nmax : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hCN_CZ hαL_nn; linarith only [h1, hN_ge32, hN_geCN]
  have hNmax_zeta : 4 + 4 * (3 * A + 1) * (α * L) ≤ (Nmax : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hCN_A hαL_nn; linarith only [h1, hN_ge32, hN_geCN]
  have hNmax_err : 4 * (3 * Cγ + 5) * (α * L) ≤ (Nmax : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hCN_err hαL_nn; linarith only [h1, hN_geCN, hαL_nn]
  have hY_log_N : 20 * α * Real.log Y₀ ≤ (Nmax : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hCN_Y hαL_nn
    have h2 : Real.log Y₀ ≤ (A_Y + 2 * C_Y) * L := by
      have hm1 := mul_le_mul_of_nonneg_left hlogQ_le (by linarith only [hAY1] : (0 : ℝ) ≤ A_Y)
      have hm2 := mul_le_mul_of_nonneg_left hL_half.le hCY0
      linarith only [hlogY, hm1, hm2]
    have h3 := mul_le_mul_of_nonneg_left h2 (by linarith only [hα0] : (0 : ℝ) ≤ 20 * α)
    linarith only [h1, h3, hN_geCN]
  obtain ⟨d, hd⟩ := hHT K (PrimitiveRayClassCharacter.of χ)
  obtain ⟨d', hd'⟩ := hHT K (PrimitiveRayClassCharacter.of (χ * χ₁))
  have hloc_d := hLocal K 𝔪 χ d hd hQ2 hT1 hρ_im
  have hloc_d' := hLocal K 𝔪 (χ * χ₁) d' hd' hQ2 hT1 hρ_im
  obtain ⟨k, hk_lo, hk_hi, hTuran⟩ := hadamard_turan_lower_bound hsq hd hd' hCγ_pos hCZ1
    h1β₁_pos hβ₁0 hα0 hα80 hL_half hαL_lo hρ0 hρ1 hρ_im (le_max_left _ _) hzero1 hzero
    hneq hlogm_le hlogT4 hNmax_disk hNmax_err
    (hCγ_bd d hd.2.2.2.1 hd.2.2.2.2.1).1 (hCγ_bd d' hd'.2.2.2.1 hd'.2.2.2.2.1).1
    ⟨fun hR1 hR2 ↦ hloc_d.2.1 hα0 hR1 hR2, fun hk2 ↦ hloc_d.2.2 hα0 (by linarith) hk2⟩
    ⟨fun hR1 hR2 ↦ hloc_d'.2.1 hα0 hR1 hR2, fun hk2 ↦ hloc_d'.2.2 hα0 (by linarith) hk2⟩
  have hzeta_fn (σ : ℝ) (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) :=
    zeta_prime_pow_tsum_le 𝔪 hA1 hσ1 hlogm_le hlogQ3 (by
      have h1 := (hStrip K 𝔪).2.2.2.2.1 (1 : RayClassCharacter 𝔪)
        (σ := σ) (t := 0) (γ := 0) (P := (((σ : ℂ) - 1)⁻¹).re) hσ1 hσ2 (by simp)
        (fun _ ↦ by simp) (fun h ↦ absurd rfl h)
      simpa only [Complex.ofReal_zero, zero_mul, add_zero, abs_zero, zero_add] using h1)
  obtain ⟨hsum_α, hbd_α⟩ := hzeta_fn (1 + α) (by linarith only [hα0]) (by linarith only [hα80])
  obtain ⟨hsum_54, hbd_54⟩ := hzeta_fn (5 / 4) (by norm_num) (by norm_num)
  rw [show (1 + α - 1 : ℝ)⁻¹ = α⁻¹ by ring] at hbd_α
  rw [show (5 / 4 - 1 : ℝ)⁻¹ = 4 by norm_num] at hbd_54
  have hDir := dirichlet_kth_deriv_bound hsq χ h1β₁_pos (by linarith only [hβ₁0]) hα0 hα80
    hL_half hαL_lo hY2 hYm8 hdyad (by
      have hk10 : (10 * Nmax : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_lo
      linarith only [hk10, hY_log_N]) hNmax_zeta hk_hi hsum_α hbd_α hsum_54 hbd_54 ρ.im
  have hcrush := small_error_crushed_by_exp hN16 hk_lo
  have hcomb : Real.exp (-44 * (Nmax : ℝ)) ≤ B₀ * ((1 - β₁) * L) := by
    have h1 : (1 / 2 : ℝ) * Real.exp (-11 * (Nmax : ℝ)) ≤
        (409760 * Real.exp (33 * (Nmax : ℝ)) + 4 * (9 + 3 * A)) * ((1 - β₁) * L) := by
      linarith only [hTuran, hDir, hcrush]
    have h2 : 409760 * Real.exp (33 * (Nmax : ℝ)) + 4 * (9 + 3 * A) ≤
        (409760 + 4 * (9 + 3 * A)) * Real.exp (33 * (Nmax : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_left (Real.one_le_exp (by positivity : (0 : ℝ) ≤ 33 * Nmax))
        (by linarith only [hA1] : (0 : ℝ) ≤ 4 * (9 + 3 * A))
      linarith only [hm]
    have h3 : Real.exp (-11 * (Nmax : ℝ)) ≤
        B₀ * Real.exp (33 * (Nmax : ℝ)) * ((1 - β₁) * L) := by
      have hm := mul_le_mul_of_nonneg_right h2 (mul_nonneg h1β₁_pos.le hL_pos.le)
      dsimp only [B₀]; linarith only [h1, hm]
    have hmul := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (-33 * (Nmax : ℝ))).le
    rw [← Real.exp_add, show -33 * (Nmax : ℝ) + -11 * (Nmax : ℝ) = -44 * (Nmax : ℝ) by ring,
      show Real.exp (-33 * (Nmax : ℝ)) * (B₀ * Real.exp (33 * (Nmax : ℝ)) * ((1 - β₁) * L)) =
        B₀ * (Real.exp (-33 * (Nmax : ℝ)) * Real.exp (33 * (Nmax : ℝ))) * ((1 - β₁) * L) by ring,
      ← Real.exp_add, show -33 * (Nmax : ℝ) + 33 * (Nmax : ℝ) = 0 by ring, Real.exp_zero,
      mul_one] at hmul
    exact hmul
  rcases le_or_gt (1 - ρ.re) (1 / (160 * L)) with hcaseA | hcaseB
  · exfalso
    have hα_eq : α = 1 / (160 * L) := max_eq_right hcaseA
    have hαL_eq : α * L = 1 / 160 := by rw [hα_eq]; field_simp [hL_pos.ne']
    have hN_num : 44 * (Nmax : ℝ) ≤ 44 * (C_N + 5120) / 160 := by
      rw [hαL_eq] at hN_le; linarith only [hN_le]
    have hexp_ge : Real.exp (-(44 * (C_N + 5120) / 160)) ≤ B₀ * ((1 - β₁) * L) :=
      (Real.exp_le_exp.mpr (by linarith only [hN_num])).trans hcomb
    have hmul := mul_le_mul_of_nonneg_left hexp_ge
      (by positivity : (0 : ℝ) ≤ 2 * Real.exp (44 * (C_N + 5120) / 160))
    rw [show 2 * Real.exp (44 * (C_N + 5120) / 160) * Real.exp (-(44 * (C_N + 5120) / 160)) = 2 by
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]] at hmul
    have hup := mul_le_mul_of_nonneg_right hCDH_exp (mul_nonneg h1β₁_pos.le hL_pos.le)
    linarith only [hmul, hup, hβ₁_far]
  · refine (min_le_right _ _).trans ?_
    have hα_eq : α = 1 - ρ.re := max_eq_left hcaseB.le
    have hN_bd : 44 * (Nmax : ℝ) ≤ 44 * (C_N + 5120) * ((1 - ρ.re) * L) := by
      rw [hα_eq] at hN_le; linarith only [hN_le]
    have hB_le_CDH : B₀ ≤ C_DH := by
      have hexp1 : 1 ≤ Real.exp (44 * (C_N + 5120) / 160) := Real.one_le_exp (by positivity)
      have hB0_pos : 0 ≤ B₀ := by dsimp only [B₀]; linarith only [hA1]
      have hm := mul_le_mul_of_nonneg_left hexp1 (by linarith only [hB0_pos] : 0 ≤ 2 * B₀)
      linarith only [hm, hCDH_exp, hB0_pos]
    have hexp_le : Real.exp (-(44 * (C_N + 5120) * ((1 - ρ.re) * L))) ≤ C_DH * (1 - β₁) * L := by
      have h1 := (Real.exp_le_exp.mpr (show -(44 * (C_N + 5120) * ((1 - ρ.re) * L)) ≤
        -44 * (Nmax : ℝ) by linarith only [hN_bd])).trans hcomb
      have h2 := mul_le_mul_of_nonneg_right hB_le_CDH (mul_nonneg h1β₁_pos.le hL_pos.le)
      linarith only [h1, h2]
    have hlog_bd := Real.log_le_log (Real.exp_pos _) hexp_le
    rw [Real.log_exp] at hlog_bd
    rw [Real.log_inv, div_le_iff₀ hL_pos]
    have hc_le : c_DH ≤ 1 / (44 * (C_N + 5120)) := min_le_right _ _
    have hlog_pos : 0 ≤ -Real.log (C_DH * (1 - β₁) * L) :=
      neg_nonneg.mpr (Real.log_nonpos (by positivity) hβ₁_far.le)
    calc c_DH * -Real.log (C_DH * (1 - β₁) * L)
        ≤ (1 / (44 * (C_N + 5120))) * (44 * (C_N + 5120) * ((1 - ρ.re) * L)) :=
          mul_le_mul hc_le (by linarith only [hlog_bd]) hlog_pos (by positivity)
      _ = (1 - ρ.re) * L := by field_simp [show (44 * (C_N + 5120) : ℝ) ≠ 0 by positivity]

/-- **Combined Weiss + Deuring–Heilbronn zero-free region** for Hecke `L`-functions of ray class
characters: in addition to the classical Weiss zero-free region with at most one simple real
exceptional zero `β₁` of a real character `χ₁`, whenever `exc = some (χ₁, β₁)` exists, every
other zero `ρ ∈ criticalStrip` satisfies the single-constant repulsion bound
`min c_DH (c_DH * log (((1 - β₁) * log M_ρ)⁻¹) / log M_ρ) ≤ 1 - ρ.re`. -/
theorem weiss_deuring_heilbronn_zero_free_region
    (hHT : ∀ (K : Type) [Field K] [NumberField K] (χ : PrimitiveRayClassCharacter K),
      ∃ d : AnalyticLFunctionData,
        d.degree = Module.finrank ℚ K ∧
        (d.conductor : ℕ) = (NumberField.discr K).natAbs * Ideal.absNorm χ.conductor.finitePart ∧
        d.coeff = TauCeti.normCoeff K χ.character.toUnitaryIdealWeight.toIdealArithmeticFunction ∧
        (∀ μ ∈ d.gammaR, μ = 0 ∨ μ = 1) ∧ (∀ ν ∈ d.gammaC, ν = 0) ∧
        (χ.character ≠ 1 → d.polarOrder = 0) ∧
        (χ.character = 1 → d.polarOrder = Finsupp.single 0 1 + Finsupp.single 1 1) ∧
        d.HasDirichletAgreement ∧ d.HasMeromorphicContinuation ∧
        d.HasFunctionalEquation ∧ d.IsFiniteOrder ∧
        (χ.character ≠ 1 → Differentiable ℂ (lFunction d)) ∧
        (χ.character = 1 → ∀ s : ℂ, s ≠ 1 → AnalyticAt ℂ (lFunction d) s)) :
    ∃ (C_LO c_ZFR c_DH : ℝ), 0 < C_LO ∧ 0 < c_ZFR ∧ 0 < c_DH ∧
      ∀ (K : Type) [Field K] [NumberField K] (𝔪 : GlobalNumberFields.Modulus K),
        ∃ exc : Option (GlobalNumberFields.RayClassCharacter 𝔪 × ℝ),
          (∀ χ₁ β₁, exc = some (χ₁, β₁) →
            ClassFieldTheory.IsRealGaloisChar χ₁ ∧
            1 - c_ZFR / Real.log ((((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
              (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) *
              (3 : ℝ) ^ Module.finrank ℚ K) < β₁ ∧
            β₁ < 1 ∧
            heckeLFunctionC (PrimitiveRayClassCharacter.of χ₁).character (β₁ : ℂ) = 0 ∧
            deriv (heckeLFunctionC (PrimitiveRayClassCharacter.of χ₁).character) (β₁ : ℂ) ≠ 0) ∧
          (∀ (χ : GlobalNumberFields.RayClassCharacter 𝔪) (ρ : ℂ),
            ρ ∈ criticalStrip →
            heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character ρ = 0 →
            (exc ≠ some (χ, ρ.re) ∨ ρ.im ≠ 0) →
            let Lρ : ℝ := Real.log ((((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
              (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) *
              (|ρ.im| + 3) ^ Module.finrank ℚ K)
            c_ZFR / Lρ ≤ 1 - ρ.re ∧
            ∀ χ₁ β₁, exc = some (χ₁, β₁) →
              min c_DH (c_DH * Real.log (((1 - β₁) * Lρ)⁻¹) / Lρ) ≤ 1 - ρ.re) := by
  obtain ⟨C_LO, c_ZFR, hCLO, hcZFR, hWeiss⟩ := weiss_zero_free_region_and_band_counts hHT
  obtain ⟨c_DH0, C_DH, hcDH0, hCDH1, hDH⟩ := deuring_heilbronn_repulsion hHT
  set c_DH : ℝ := min (c_DH0 / 2) (c_ZFR / (2 * Real.log C_DH + 1))
  have hcDH_pos : 0 < c_DH := lt_min (by linarith) (div_pos hcZFR
    (by linarith [Real.log_nonneg hCDH1]))
  refine ⟨C_LO, c_ZFR, c_DH, hCLO, hcZFR, hcDH_pos, fun K _ _ 𝔪 ↦ ?_⟩
  obtain ⟨_, _, _, _, exc, hexc, hother⟩ := hWeiss K 𝔪
  refine ⟨exc, hexc, fun χ ρ hρ_strip hzero hne ↦ ?_⟩
  intro Lρ
  have hzfr := hother χ ρ hρ_strip hzero hne
  refine ⟨hzfr, fun χ₁ β₁ hsome ↦ ?_⟩
  obtain ⟨hreal, _, hβ₁1, hzero1, _⟩ := hexc χ₁ β₁ hsome
  have hsq : χ₁ ^ 2 = 1 := (ClassFieldTheory.isRealGaloisChar_iff χ₁).mp hreal
  obtain ⟨hρ0, hρ1⟩ := (mem_criticalStrip_iff ρ).mp hρ_strip
  have hLρ_ge1 : 1 ≤ Lρ := by
    have hQ1 : (1 : ℝ) ≤ (((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
        (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K)))
        (Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp 𝔪.finitePart_ne_bot)))
        (Nat.one_le_pow _ _ Module.finrank_pos)
    have h3n : (3 : ℝ) ≤ (|ρ.im| + 3) ^ Module.finrank ℚ K := by
      calc (3 : ℝ) = (3 : ℝ) ^ (1 : ℕ) := (pow_one _).symm
        _ ≤ (|ρ.im| + 3) ^ (1 : ℕ) := by simp [abs_nonneg]
        _ ≤ (|ρ.im| + 3) ^ Module.finrank ℚ K :=
            pow_le_pow_right₀ (by linarith [abs_nonneg ρ.im]) Module.finrank_pos
    rw [Real.le_log_iff_exp_le (by positivity)]
    exact (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 3)).trans (by nlinarith)
  have hLρ_pos : 0 < Lρ := by linarith only [hLρ_ge1]
  have h1ρ_pos : 0 < 1 - ρ.re := by linarith only [hρ1]
  by_cases hβ₁_le0 : β₁ ≤ 0
  · refine (min_le_right _ _).trans ?_
    have hge1 : 1 ≤ (1 - β₁) * Lρ := by nlinarith only [hβ₁_le0, hLρ_ge1]
    have hlog0 : Real.log (((1 - β₁) * Lρ)⁻¹) ≤ 0 :=
      Real.log_nonpos (by positivity) (inv_le_one_of_one_le₀ hge1)
    have hneg : c_DH * Real.log (((1 - β₁) * Lρ)⁻¹) / Lρ ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hcDH_pos.le hlog0) hLρ_pos.le
    linarith only [hneg, h1ρ_pos]
  push Not at hβ₁_le0
  have h1β₁_pos : 0 < 1 - β₁ := by linarith only [hβ₁1]
  by_cases hsmall : (1 - β₁) * Lρ ≤ (C_DH ^ 2)⁻¹
  · have hneq : χ ≠ χ₁ ∨ ρ ≠ (β₁ : ℂ) := by
      rcases hne with h1 | h2
      · by_cases hχeq : χ = χ₁
        · right; intro hρβ; exact h1 (by rw [hsome, hχeq, hρβ, Complex.ofReal_re])
        · exact Or.inl hχeq
      · exact Or.inr fun hρβ ↦ h2 (by rw [hρβ, Complex.ofReal_im])
    have hdh := hDH K 𝔪 χ₁ β₁ hsq hβ₁_le0 hβ₁1 hzero1 χ ρ (|ρ.im| + 3)
      (by linarith [abs_nonneg ρ.im]) hρ0 hρ1 (by linarith) hzero hneq
    have hCDH_pos : 0 < C_DH := by linarith only [hCDH1]
    have hle_sqrt : C_DH * (1 - β₁) * Lρ ≤ Real.sqrt ((1 - β₁) * Lρ) := by
      have hsq_le : (C_DH * ((1 - β₁) * Lρ)) ^ 2 ≤ (1 - β₁) * Lρ := by
        have h1 := mul_le_mul_of_nonneg_left hsmall (by positivity : (0 : ℝ) ≤ C_DH ^ 2)
        rw [mul_inv_cancel₀ (pow_ne_zero 2 hCDH_pos.ne')] at h1
        have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg h1β₁_pos.le hLρ_pos.le)
        rw [mul_pow]; linarith only [h2]
      calc C_DH * (1 - β₁) * Lρ = C_DH * ((1 - β₁) * Lρ) := by ring
        _ ≤ Real.sqrt ((1 - β₁) * Lρ) := Real.le_sqrt_of_sq_le hsq_le
    have hlog_ge : (1 / 2 : ℝ) * Real.log (((1 - β₁) * Lρ)⁻¹) ≤
        Real.log ((C_DH * (1 - β₁) * Lρ)⁻¹) := by
      rw [Real.log_inv, Real.log_inv]
      have h1 := Real.log_le_log (by positivity) hle_sqrt
      rw [Real.log_sqrt (by positivity)] at h1; linarith only [h1]
    have hc_le : c_DH ≤ c_DH0 / 2 := min_le_left _ _
    refine le_trans ?_ hdh
    refine le_min ((min_le_left _ _).trans (by linarith only [hc_le, hcDH0])) ?_
    refine (min_le_right _ _).trans ?_
    have hlog_nn : 0 ≤ Real.log (((1 - β₁) * Lρ)⁻¹) :=
      Real.log_nonneg ((one_le_inv₀ (by positivity)).mpr
        (hsmall.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hCDH1))))
    have hnum : c_DH * Real.log (((1 - β₁) * Lρ)⁻¹) ≤
        c_DH0 * Real.log ((C_DH * (1 - β₁) * Lρ)⁻¹) :=
      (mul_le_mul_of_nonneg_right hc_le hlog_nn).trans (by
        rw [show c_DH0 / 2 * Real.log (((1 - β₁) * Lρ)⁻¹) =
          c_DH0 * ((1 / 2 : ℝ) * Real.log (((1 - β₁) * Lρ)⁻¹)) by ring]
        exact mul_le_mul_of_nonneg_left hlog_ge hcDH0.le)
    exact div_le_div_of_nonneg_right hnum hLρ_pos.le
  · push Not at hsmall
    refine (min_le_right _ _).trans ?_
    have hinv_lt : ((1 - β₁) * Lρ)⁻¹ < C_DH ^ 2 := by
      rw [inv_lt_comm₀ (by positivity) (by positivity)]; exact hsmall
    have hlog_le : Real.log (((1 - β₁) * Lρ)⁻¹) ≤ 2 * Real.log C_DH + 1 := by
      have h1 := Real.log_le_log (by positivity) hinv_lt.le
      rw [Real.log_pow] at h1; push_cast at h1; linarith only [h1]
    have hc_le : c_DH ≤ c_ZFR / (2 * Real.log C_DH + 1) := min_le_right _ _
    have hden_pos : 0 < 2 * Real.log C_DH + 1 := by linarith [Real.log_nonneg hCDH1]
    have hnum : c_DH * Real.log (((1 - β₁) * Lρ)⁻¹) ≤ c_ZFR := by
      calc c_DH * Real.log (((1 - β₁) * Lρ)⁻¹)
          ≤ c_DH * (2 * Real.log C_DH + 1) := mul_le_mul_of_nonneg_left hlog_le hcDH_pos.le
        _ ≤ (c_ZFR / (2 * Real.log C_DH + 1)) * (2 * Real.log C_DH + 1) :=
            mul_le_mul_of_nonneg_right hc_le hden_pos.le
        _ = c_ZFR := div_mul_cancel₀ _ hden_pos.ne'
    exact (div_le_div_of_nonneg_right hnum hLρ_pos.le).trans hzfr

end TauCeti.LFunctions

end
