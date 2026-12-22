module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.RayClassAnalytic
public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.Hadamard
public import TauCeti.Analysis.Meromorphic.Counting.Basic

import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.GammaBounds
import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.HeckeCharacterL
import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.StripBounds
import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.TuranPowerSum
import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.WeissZfr
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.Deriv
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.PrimeSum
import TauCeti.NumberTheory.NumberField.DedekindZeta

/-!
# Local Disk Zero Counts and Higher Logarithmic-Derivative Identities for Hecke `L`-Functions

This module provides the unconditional completion/order interface (`HeckeTateDataSpec` and its
canonical realization `heckeTateDataSpec_rayClassLFunctionData`), local disk and slice zero-count
bounds (`zeroCount_disk_and_sum_inv_sq_le`), and the higher-derivative Dirichlet prime-power
series identity (`iteratedDeriv_neg_logDeriv_LSeries_eq_tsum`) supporting Weiss's log-free zero
density theorem.

## Main declarations

- `TauCeti.LFunctions.HeckeTateDataSpec`,
  `TauCeti.LFunctions.heckeTateDataSpec_rayClassLFunctionData`: analytic continuation,
  functional equation, and conductor specification for primitive ray-class characters, realized
  unconditionally by `rayClassLFunctionData`.
- `TauCeti.LFunctions.polarOrder_eq_zero_of_ne_zero_one`,
  `TauCeti.LFunctions.heckeLFunctionC_eq_lFunction_zd`,
  `TauCeti.LFunctions.entireCompletion_ne_zero_of_one_le_re_zd`,
  `TauCeti.LFunctions.entireCompletion_zero_in_strip_zd`,
  `TauCeti.LFunctions.orderLE_entireCompletion_of_heckeTateSpec`,
  `TauCeti.LFunctions.analyticOrderNatAt_entireCompletion_eq_lFunction_zd`,
  `TauCeti.LFunctions.finrank_mul_log_add_four_le`: completion, order, nonvanishing, and
  degree-weighted conductor height bounds.
- `TauCeti.LFunctions.zeroCount_disk_and_sum_inv_sq_le`: unconditional uniform local Hadamard
  real-part bound, disk zero count, horizontal-slice zero count, and `∑ m(ρ) / ‖s₀ - ρ‖²` bound
  for all primitive ray-class Hecke `L`-functions.
- `TauCeti.LFunctions.iteratedDeriv_neg_logDeriv_LSeries_eq_tsum`: exact `k`-th derivative of
  `-logDeriv (LSeries (normCoeff K w))` on `Re s > 1`.
-/

public section

open scoped NumberField ComplexConjugate nonZeroDivisors
open Complex Filter IsDedekindDomain MeasureTheory Metric Set Topology

namespace TauCeti.LFunctions

open PaperLib.LSeries

/-- Analytic continuation, functional equation, and conductor specification for a primitive
ray-class character `ψ` and its `AnalyticLFunctionData`. -/
abbrev HeckeTateDataSpec (K : Type*) [Field K] [NumberField K]
    (ψ : PrimitiveRayClassCharacter K) (d : AnalyticLFunctionData) : Prop :=
  d.degree = Module.finrank ℚ K ∧
  (d.conductor : ℕ) = (NumberField.discr K).natAbs * Ideal.absNorm ψ.conductor.finitePart ∧
  d.coeff = TauCeti.normCoeff K ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction ∧
  (∀ μ ∈ d.gammaR, μ = 0 ∨ μ = 1) ∧
  (∀ ν ∈ d.gammaC, ν = 0) ∧
  (ψ.character ≠ 1 → d.polarOrder = 0) ∧
  (ψ.character = 1 → d.polarOrder = Finsupp.single 0 1 + Finsupp.single 1 1) ∧
  d.HasDirichletAgreement ∧ d.HasMeromorphicContinuation ∧
  d.HasFunctionalEquation ∧ d.IsFiniteOrder ∧
  (ψ.character ≠ 1 → Differentiable ℂ (lFunction d)) ∧
  (ψ.character = 1 → ∀ s : ℂ, s ≠ 1 → AnalyticAt ℂ (lFunction d) s)

/-- Unconditional realization of `HeckeTateDataSpec` by the canonical `rayClassLFunctionData ψ`. -/
theorem heckeTateDataSpec_rayClassLFunctionData {K : Type*} [Field K] [NumberField K]
    (ψ : PrimitiveRayClassCharacter K) :
    HeckeTateDataSpec K ψ (rayClassLFunctionData ψ) := by
  refine ⟨rayClassLFunctionData_degree ψ, rayClassLFunctionData_conductor ψ,
    rayClassLFunctionData_coeff ψ, ?_, ?_,
    fun hne ↦ by simp [(primitive_character_eq_one_iff ψ).not.mp hne],
    fun heq ↦ by simp [(primitive_character_eq_one_iff ψ).mp heq],
    rayClassLFunctionData_hasDirichletAgreement ψ,
    rayClassLFunctionData_hasMeromorphicContinuation ψ,
    rayClassLFunctionData_hasFunctionalEquation ψ,
    rayClassLFunctionData_isFiniteOrder ψ,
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
  · have h1 : ψ = 1 := (primitive_character_eq_one_iff ψ).mp heq
    subst h1
    exact analyticAt_rayClassLFunctionData_lFunction_one hs

/-! ### 1. Basic Arithmetic & Completion Helpers -/

/-- Away from `0` and `1`, `d.polarOrder s = 0` under `HeckeTateDataSpec`. -/
theorem polarOrder_eq_zero_of_ne_zero_one {K : Type*} [Field K] [NumberField K]
    {ψ : PrimitiveRayClassCharacter K} {d : AnalyticLFunctionData} (h : HeckeTateDataSpec K ψ d)
    {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) : d.polarOrder s = 0 := by
  by_cases h1 : ψ.character = 1
  · rw [h.2.2.2.2.2.2.1 h1, add_apply, Finsupp.single_eq_of_ne hs0,
      Finsupp.single_eq_of_ne hs1, add_zero]
  · rw [h.2.2.2.2.2.1 h1]; simp

/-- Under `HeckeTateDataSpec`, `lFunction d = heckeLFunctionC ψ.character`. -/
theorem heckeLFunctionC_eq_lFunction_zd {K : Type*} [Field K] [NumberField K]
    {ψ : PrimitiveRayClassCharacter K} {d : AnalyticLFunctionData} (h : HeckeTateDataSpec K ψ d) :
    lFunction d = heckeLFunctionC ψ.character := by
  have hpole : ∀ s : ℂ, 1 < s.re → d.polarOrder s = 0 := fun s hs ↦
    polarOrder_eq_zero_of_ne_zero_one h (fun h0 ↦ by subst h0; norm_num at hs)
      (fun h1 ↦ by subst h1; norm_num at hs)
  rw [heckeLFunctionC_def, ← h.2.2.1]
  exact HasDirichletAgreement.lFunction_eq_meromorphicContinuation
    h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 hpole
    (fun s hs ↦ gammaFactor_ne_zero_of_re_pos h.2.2.2.1 h.2.2.2.2.1 (by linarith))

/-- Under `HeckeTateDataSpec`, `d.entireCompletion` does not vanish on `Re s ≥ 1`. -/
theorem entireCompletion_ne_zero_of_one_le_re_zd {K : Type*} [Field K] [NumberField K]
    {ψ : PrimitiveRayClassCharacter K} {d : AnalyticLFunctionData} (h : HeckeTateDataSpec K ψ d)
    {s : ℂ} (hs : 1 ≤ s.re) : d.entireCompletion s ≠ 0 := by
  have hspec := h
  obtain ⟨_, _, hcoeff, hR, hC, hP0, hP1, hD, hM, _, _, hL0, hL1⟩ := h
  have hγ : d.gammaFactor s ≠ 0 := gammaFactor_ne_zero_of_re_pos hR hC (by linarith)
  have hL_eq_dir : ∀ z : ℂ, 1 < z.re → lFunction d z = LSeries d.coeff z := fun z hz ↦
    HasDirichletAgreement.lFunction_eq_LSeries hD hM hz
      (polarOrder_eq_zero_of_ne_zero_one hspec (fun h0 ↦ by subst h0; norm_num at hz)
        (fun h1 ↦ by subst h1; norm_num at hz))
      (gammaFactor_ne_zero_of_re_pos hR hC (by linarith))
  have hfinish (hps : d.polarOrder s = 0) (hLs : lFunction d s ≠ 0) : d.entireCompletion s ≠ 0 := by
    rw [hM.entireCompletion_eq hps,
      HasMeromorphicContinuation.completed_eq_mul_lFunction hM hps hγ]
    have hpoly_ne : d.polarPolynomial.eval s ≠ 0 := by
      rwa [Ne, d.polarPolynomial_eval_eq_zero_iff, not_not]
    have hN0 : ((d.conductor : ℕ) : ℂ) ^ (s / 2) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr d.conductor.ne_zero))
    exact mul_ne_zero hpoly_ne (mul_ne_zero (mul_ne_zero hN0 hγ) hLs)
  by_cases h1 : ψ.character = 1
  · rcases eq_or_ne s 1 with rfl | hs1
    · exact hM.entireCompletion_ne_zero_of_pole (by rw [hP1 h1]; simp)
    · refine hfinish (polarOrder_eq_zero_of_ne_zero_one hspec
        (fun h0 ↦ by subst h0; norm_num at hs) hs1) ?_
      have hψ1 := (PrimitiveRayClassCharacter.character_eq_one_iff ψ).mp h1
      have hdir_zeta (z : ℂ) (hz : 1 < z.re) : lFunction d z = NumberField.dedekindZeta K z := by
        rw [hL_eq_dir z hz, hcoeff, hψ1, PrimitiveRayClassCharacter.character_one,
          GlobalNumberFields.RayClassCharacter.toUnitaryIdealWeight_one,
          TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_one,
          TauCeti.dedekindZeta_eq_LSeries_normCoeff_one]
      rcases hs.eq_or_lt with hre1 | hre_gt
      · exact TauCeti.ne_zero_of_eqOn_dedekindZeta hre1.symm hs1 (hL1 h1 s hs1).differentiableAt
          (fun z hz ↦ hdir_zeta z hz)
      · have hsum : Summable (TauCeti.idealTerm K
            ψ.character.toMultiplicativeIdealWeight.toIdealArithmeticFunction s) := by
          rw [← GlobalNumberFields.RayClassCharacter.val_toUnitaryIdealWeight,
            ← TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_eq_val]
          exact TauCeti.summable_idealTerm_of_unitary_of_one_lt_re
            ψ.character.toUnitaryIdealWeight hre_gt
        rw [hL_eq_dir s hre_gt, hcoeff, TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
          GlobalNumberFields.RayClassCharacter.val_toUnitaryIdealWeight]
        exact ψ.character.toMultiplicativeIdealWeight.LSeries_ne_zero_of_summable_idealTerm hsum
  · refine hfinish (by rw [hP0 h1]; simp) ?_
    let χ_H := GlobalNumberFields.HeckeCharacter.ofRayClassCharacter ψ.conductor ψ.character
    have hχ_shift : χ_H.shift = 0 :=
      GlobalNumberFields.HeckeCharacter.shift_ofRayClassCharacter ψ.character
    have hnt : ∀ t : ℝ, χ_H ≠ GlobalNumberFields.HeckeCharacter.normPow K (Complex.I * t) := by
      intro t ht
      by_cases ht0 : t = 0
      · subst ht0
        rw [Complex.ofReal_zero, mul_zero,
          GlobalNumberFields.HeckeCharacter.normPow_zero,
          GlobalNumberFields.HeckeCharacter.ofRayClassCharacter_eq_one_iff] at ht
        exact h1 ht
      · exact GlobalNumberFields.HeckeCharacter.not_isFiniteOrder_normCharacter (K := K) ht0
          (by rw [GlobalNumberFields.HeckeCharacter.normCharacter_def, ← ht]
              exact GlobalNumberFields.HeckeCharacter.isFiniteOrder_ofRayClassCharacter
                ψ.character)
    have hwt : unitaryHeckeWeight χ_H hχ_shift = ψ.character.toUnitaryIdealWeight := by
      apply Subtype.ext
      apply TauCeti.MultiplicativeIdealWeight.ext_heightOneSpectrum
      intro v
      have hcond_eq : χ_H.finiteConductor = ψ.conductor.finitePart := by
        have hfin : χ_H.IsFiniteOrder :=
          GlobalNumberFields.HeckeCharacter.isFiniteOrder_ofRayClassCharacter ψ.character
        rw [← GlobalNumberFields.HeckeCharacter.finitePart_conductor hfin,
          GlobalNumberFields.HeckeCharacter.conductor_ofRayClassCharacter,
          ψ.conductor_character]
      by_cases hv : v ∈ ψ.conductor.support
      · have hv_dvd : v.asIdeal ∣ χ_H.finiteConductor := by
          rw [hcond_eq]; exact (GlobalNumberFields.Modulus.mem_support_iff _ _).mp hv
        have hnot1 : ¬ (finiteConductorModulus χ_H).IsCoprimeTo v.asIdeal := fun hc ↦
          (GlobalNumberFields.Modulus.isCoprimeTo_iff.mp hc).2 v
            ((mem_support_finiteConductorModulus_iff χ_H v).mpr hv_dvd) dvd_rfl
        have hnot2 : ¬ Ideal.IsPrimeTo v.asIdeal ψ.conductor.support := fun hp ↦
          (Ideal.isPrimeTo_asIdeal_iff.mp hp) (by simpa using hv)
        rw [val_unitaryHeckeWeight, heckeMultiplicativeWeight_apply_of_not_isCoprimeTo χ_H hnot1,
          GlobalNumberFields.RayClassCharacter.val_toUnitaryIdealWeight,
          GlobalNumberFields.RayClassCharacter.toMultiplicativeIdealWeight_apply_of_not_isPrimeTo
            _ hnot2]
      · have hndvd : ¬ v.asIdeal ∣ χ_H.finiteConductor := by
          rw [hcond_eq]; exact (GlobalNumberFields.Modulus.mem_support_iff _ _).not.mp hv
        obtain ⟨u, hu⟩ := TauCeti.exists_isUniformizer (v.adicCompletion K)
        have hu' := v.isUniformizer_iff_valued_eq_exp_neg_one.mp hu
        rw [val_unitaryHeckeWeight, heckeMultiplicativeWeight_apply_prime χ_H hndvd u hu',
          GlobalNumberFields.HeckeCharacter.finiteComponent_ofRayClassCharacter_of_isUniformizer
            ψ.character hv hu,
          GlobalNumberFields.RayClassCharacter.val_toUnitaryIdealWeight,
          GlobalNumberFields.RayClassCharacter.toMultiplicativeIdealWeight_apply_of_isPrimeTo _
            (Ideal.isPrimeTo_asIdeal_iff.mpr hv)]
    have ha1 : AnalyticOnNhd ℂ (lFunction d) {z : ℂ | 0 < z.re} := fun z _ ↦ (hL0 h1).analyticAt z
    have heq_L : Set.EqOn (lFunction d)
        (LSeries (TauCeti.normCoeff K
          (unitaryHeckeWeight χ_H hχ_shift).toIdealArithmeticFunction))
        {z : ℂ | 1 < z.re} := fun z hz ↦ by
      rw [hL_eq_dir z hz, hcoeff, hwt]
    exact unitaryHeckeLFunction_ne_zero_of_one_le_re hχ_shift hnt ha1 heq_L hs

/-- Under `HeckeTateDataSpec`, every zero of `d.entireCompletion` lies in the open critical strip
`0 < Re ρ < 1`. -/
theorem entireCompletion_zero_in_strip_zd {K : Type*} [Field K] [NumberField K]
    {ψ : PrimitiveRayClassCharacter K} {d : AnalyticLFunctionData} (h : HeckeTateDataSpec K ψ d)
    {ρ : ℂ} (hρ : d.entireCompletion ρ = 0) : 0 < ρ.re ∧ ρ.re < 1 := by
  constructor
  · by_contra hle; push Not at hle
    have hne := entireCompletion_ne_zero_of_one_le_re_zd h (s := 1 - conj ρ) (by simp; linarith)
    rw [h.2.2.2.2.2.2.2.2.2.1.entireCompletion_one_sub_conj h.2.2.2.2.2.2.2.2.1 ρ,
      hρ, map_zero, mul_zero] at hne
    exact hne rfl
  · by_contra hge; push Not at hge
    exact entireCompletion_ne_zero_of_one_le_re_zd h hge hρ

/-- Under `HeckeTateDataSpec`, `d.entireCompletion` has order `≤ 1`. -/
theorem orderLE_entireCompletion_of_heckeTateSpec {K : Type*} [Field K] [NumberField K]
    {ψ : PrimitiveRayClassCharacter K} {d : AnalyticLFunctionData}
    (hspec : HeckeTateDataSpec K ψ d) : TauCeti.OrderLE d.entireCompletion 1 := by
  refine orderLE_entireCompletion_one hspec.2.2.2.1 hspec.2.2.2.2.1 hspec.2.2.2.2.2.2.2.1
    hspec.2.2.2.2.2.2.2.2.1 hspec.2.2.2.2.2.2.2.2.2.1 hspec.2.2.2.2.2.2.2.2.2.2.1
    (fun s hs ↦ polarOrder_eq_zero_of_ne_zero_one hspec
      (fun h0 ↦ by subst h0; norm_num at hs) (fun h1 ↦ by subst h1; norm_num at hs)) ?_
  have hsum1 : LSeriesSummable (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K)) 2 :=
    (TauCeti.LSeriesSummable_normCoeff_one_iff K (s := (2 : ℂ))).mpr (by norm_num)
  refine ⟨∑' m : ℕ, ‖LSeries.term (TauCeti.normCoeff K 1) 2 m‖, fun s hs ↦ ?_⟩
  have hterm (m : ℕ) :
      ‖LSeries.term d.coeff s m‖ ≤
        ‖LSeries.term (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K)) 2 m‖ := by
    rw [hspec.2.2.1]
    rcases eq_or_ne m 0 with rfl | hm
    · simp [LSeries.term]
    · simp only [LSeries.term_of_ne_zero hm, norm_div]
      have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
      rw [Complex.norm_natCast_cpow_of_pos hm_pos, Complex.norm_natCast_cpow_of_pos hm_pos]
      exact div_le_div₀ (norm_nonneg _)
        (TauCeti.UnitaryIdealWeight.norm_normCoeff_le_norm_normCoeff_one K
          ψ.character.toUnitaryIdealWeight m)
        (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm_pos) _)
        (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hm_pos) (by simpa using hs))
  have hsum_s : Summable (fun m : ℕ ↦ ‖LSeries.term d.coeff s m‖) :=
    hsum1.norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  exact (norm_tsum_le_tsum_norm hsum_s).trans (hsum_s.tsum_le_tsum hterm hsum1.norm)

/-- At a regular point in `Re ρ > 0`, `d.entireCompletion` and `lFunction d` have the same
vanishing order and divisor multiplicity. -/
theorem analyticOrderNatAt_entireCompletion_eq_lFunction_zd {d : AnalyticLFunctionData}
    (hR : ∀ μ ∈ d.gammaR, μ = 0 ∨ μ = 1) (hC : ∀ ν ∈ d.gammaC, ν = 0)
    (hM : d.HasMeromorphicContinuation) (h0 : d.entireCompletion 0 ≠ 0)
    {ρ : ℂ} (hρ_re : 0 < ρ.re) (hρp : d.polarOrder ρ = 0) :
    (d.entireCompletion ρ = 0 ↔ lFunction d ρ = 0) ∧
    analyticOrderNatAt d.entireCompletion ρ = analyticOrderNatAt (lFunction d) ρ ∧
    (MeromorphicOn.divisor (lFunction d) Set.univ ρ).toNat =
      analyticOrderNatAt d.entireCompletion ρ := by
  have hγ : d.gammaFactor ρ ≠ 0 := gammaFactor_ne_zero_of_re_pos hR hC hρ_re
  have hN0 : ((d.conductor : ℕ) : ℂ) ^ (ρ / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr d.conductor.ne_zero))
  have hpoly_ne : d.polarPolynomial.eval ρ ≠ 0 := by
    rwa [Ne, d.polarPolynomial_eval_eq_zero_iff, not_not]
  have hev_p : ∀ᶠ z in 𝓝 ρ, d.polarOrder z = 0 := by
    have hopen : IsOpen ((d.polarOrder.support : Set ℂ)ᶜ) :=
      d.polarOrder.support.finite_toSet.isClosed.isOpen_compl
    filter_upwards [hopen.mem_nhds (by simp [hρp])] with z hz; simpa using hz
  have hev_γ : ∀ᶠ z in 𝓝 ρ, d.gammaFactor z ≠ 0 :=
    (d.analyticAt_gammaFactor hγ).continuousAt.eventually_ne hγ
  let u : ℂ → ℂ := fun z ↦
    d.polarPolynomial.eval z * (((d.conductor : ℕ) : ℂ) ^ (z / 2) * d.gammaFactor z)
  have hcpow_an : AnalyticAt ℂ (fun z : ℂ ↦ ((d.conductor : ℕ) : ℂ) ^ (z / 2)) ρ :=
    ((differentiable_id.div_const 2).const_cpow
      (Or.inl (Nat.cast_ne_zero.mpr d.conductor.ne_zero))).analyticAt ρ
  have hu_an : AnalyticAt ℂ u ρ :=
    (AnalyticOnNhd.eval_polynomial d.polarPolynomial ρ trivial).mul
      (hcpow_an.mul (d.analyticAt_gammaFactor hγ))
  have hu_ne : u ρ ≠ 0 := mul_ne_zero hpoly_ne (mul_ne_zero hN0 hγ)
  have hev : d.entireCompletion =ᶠ[𝓝 ρ] fun z ↦ u z * lFunction d z := by
    filter_upwards [hev_p, hev_γ] with z hzp hzγ
    rw [hM.entireCompletion_eq hzp,
      HasMeromorphicContinuation.completed_eq_mul_lFunction hM hzp hzγ]
    dsimp only [u]; ring
  have hL_an : AnalyticAt ℂ (lFunction d) ρ :=
    HasMeromorphicContinuation.analyticAt_lFunction_of_polarOrder_eq_zero hM hρp
  have hE_ord : analyticOrderAt d.entireCompletion ρ = analyticOrderAt (lFunction d) ρ := by
    rw [analyticOrderAt_congr hev,
      show (fun z ↦ u z * lFunction d z) = u * lFunction d from rfl,
      analyticOrderAt_mul hu_an hL_an, hu_an.analyticOrderAt_eq_zero.mpr hu_ne, zero_add]
  have hE_an : AnalyticOnNhd ℂ d.entireCompletion Set.univ :=
    fun z _ ↦ hM.differentiable_entireCompletion.analyticAt z
  have hE_ntop : analyticOrderAt d.entireCompletion ρ ≠ ⊤ := fun htop ↦
    h0 (hE_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (mem_univ ρ) (analyticOrderAt_eq_top.mp htop) (mem_univ 0))
  have hdiv : (MeromorphicOn.divisor (lFunction d) Set.univ ρ).toNat =
      analyticOrderNatAt d.entireCompletion ρ := by
    rw [MeromorphicOn.divisor_apply (meromorphicOn_lFunction d) (mem_univ ρ),
      hL_an.meromorphicOrderAt_eq, ← hE_ord]
    cases ho : analyticOrderAt d.entireCompletion ρ with
    | top => exact absurd ho hE_ntop
    | coe n => simp [analyticOrderNatAt, ho]
  exact ⟨by rw [hev.eq_of_nhds, mul_eq_zero, or_iff_right hu_ne],
    by simp only [analyticOrderNatAt, hE_ord], hdiv⟩

private lemma five_pow_le_cube_of_ge_two {n : ℕ} (hn : 1 ≤ n) {M : ℝ} (hM2 : 2 ≤ M)
    (hnn : ((n ^ n : ℕ) : ℝ) ≤ M) : (5 : ℝ) ^ n ≤ M ^ 3 := by
  by_cases h5 : 5 ≤ n
  · have h1 : (5 : ℝ) ^ n ≤ ((n ^ n : ℕ) : ℝ) := by
      rw [Nat.cast_pow]
      exact pow_le_pow_left₀ (by norm_num) (Nat.cast_le.mpr h5) n
    have hM1 : 1 ≤ M := by linarith
    calc (5 : ℝ) ^ n ≤ M := h1.trans hnn
      _ ≤ M ^ 3 := le_self_pow₀ hM1 (by norm_num)
  · interval_cases n
    · calc (5 : ℝ) ^ 1 ≤ 2 ^ 3 := by norm_num
        _ ≤ M ^ 3 := pow_le_pow_left₀ (by norm_num) hM2 3
    · have h4 : (4 : ℝ) ≤ M := by simpa using hnn
      calc (5 : ℝ) ^ 2 ≤ 4 ^ 3 := by norm_num
        _ ≤ M ^ 3 := pow_le_pow_left₀ (by norm_num) h4 3
    · have h27 : (27 : ℝ) ≤ M := by simpa using hnn
      calc (5 : ℝ) ^ 3 ≤ 27 ^ 3 := by norm_num
        _ ≤ M ^ 3 := pow_le_pow_left₀ (by norm_num) h27 3
    · have h256 : (256 : ℝ) ≤ M := by simpa using hnn
      calc (5 : ℝ) ^ 4 ≤ 256 ^ 3 := by norm_num
        _ ≤ M ^ 3 := pow_le_pow_left₀ (by norm_num) h256 3

/-- Degree-weighted height logarithm bound `n * log (|t| + 4) ≤ 4 * log M` for
`M = Q * T ^ n ≥ 2`. -/
theorem finrank_mul_log_add_four_le {K : Type*} [Field K] [NumberField K]
    (𝔪 : GlobalNumberFields.Modulus K) {T t : ℝ} (hT : 1 ≤ T) (ht : |t| ≤ T)
    (hM2 : 2 ≤ (((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
      (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) * T ^ Module.finrank ℚ K) :
    (Module.finrank ℚ K : ℝ) * Real.log (|t| + 4) ≤
      4 * Real.log ((((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
        (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) * T ^ Module.finrank ℚ K) := by
  set n : ℕ := Module.finrank ℚ K
  set Q : ℕ := (NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart * n ^ n
  set M : ℝ := (Q : ℝ) * T ^ n
  have hn1 : 1 ≤ n := Module.finrank_pos
  have hd1 : 1 ≤ (NumberField.discr K).natAbs :=
    Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)
  have hm1 : 1 ≤ Ideal.absNorm 𝔪.finitePart :=
    Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp 𝔪.finitePart_ne_zero)
  have hQ_ge_nn : ((n ^ n : ℕ) : ℝ) ≤ (Q : ℝ) := by
    exact_mod_cast (show n ^ n ≤ Q by
      calc n ^ n = 1 * n ^ n := (one_mul _).symm
        _ ≤ ((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart) * n ^ n :=
          Nat.mul_le_mul_right _ (Nat.mul_pos hd1 hm1))
  have hM_ge_nn : ((n ^ n : ℕ) : ℝ) ≤ M :=
    hQ_ge_nn.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hT))
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by
    exact_mod_cast (Nat.mul_pos (Nat.mul_pos hd1 hm1) (Nat.pow_pos hn1) : 0 < Q)
  have h5 : (5 : ℝ) ^ n ≤ M ^ 3 := five_pow_le_cube_of_ge_two hn1 hM2 hM_ge_nn
  have hpow : (|t| + 4) ^ n ≤ M ^ 4 := by
    calc (|t| + 4) ^ n ≤ (5 * T) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
      _ = (5 : ℝ) ^ n * T ^ n := mul_pow _ _ _
      _ ≤ M ^ 3 * ((Q : ℝ) * T ^ n) :=
        mul_le_mul h5 (le_mul_of_one_le_left (pow_nonneg (by linarith) n) hQ1)
          (pow_nonneg (by linarith) n) (by positivity)
      _ = M ^ 4 := by ring
  rw [← Real.log_pow, show (4 : ℝ) * Real.log M = Real.log (M ^ 4) by rw [Real.log_pow]; norm_num]
  exact Real.log_le_log (by positivity) hpow

private lemma log_conductor_mul_add_three_le {K : Type*} [Field K] [NumberField K]
    (𝔪 : GlobalNumberFields.Modulus K) {T t : ℝ} (hT : 1 ≤ T) (ht : |t| ≤ T)
    (hM2 : 2 ≤ (((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
      (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) * T ^ Module.finrank ℚ K) :
    Real.log ((((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
      (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) *
      (|t| + 3) ^ Module.finrank ℚ K) ≤
      4 * Real.log ((((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
        (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) * T ^ Module.finrank ℚ K) := by
  set n : ℕ := Module.finrank ℚ K
  set Q : ℕ := (NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart * n ^ n
  set M : ℝ := (Q : ℝ) * T ^ n
  have hn1 : 1 ≤ n := Module.finrank_pos
  have hd1 : 1 ≤ (NumberField.discr K).natAbs :=
    Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)
  have hm1 : 1 ≤ Ideal.absNorm 𝔪.finitePart :=
    Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp 𝔪.finitePart_ne_zero)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos hd1 hm1) (Nat.pow_pos hn1))
  have hM_ge_nn : ((n ^ n : ℕ) : ℝ) ≤ M := by
    have hQ_ge_nn : ((n ^ n : ℕ) : ℝ) ≤ (Q : ℝ) := by
      exact_mod_cast (show n ^ n ≤ Q by
        calc n ^ n = 1 * n ^ n := (one_mul _).symm
          _ ≤ ((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart) * n ^ n :=
            Nat.mul_le_mul_right _ (Nat.mul_pos hd1 hm1))
    exact hQ_ge_nn.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hT))
  have h5 : (5 : ℝ) ^ n ≤ M ^ 3 := five_pow_le_cube_of_ge_two hn1 hM2 hM_ge_nn
  have hle : (Q : ℝ) * (|t| + 3) ^ n ≤ M ^ 4 := by
    calc (Q : ℝ) * (|t| + 3) ^ n
        ≤ (Q : ℝ) * (5 * T) ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) n) hQ_pos.le
      _ = (5 : ℝ) ^ n * M := by dsimp only [M]; rw [mul_pow]; ring
      _ ≤ M ^ 3 * M := mul_le_mul_of_nonneg_right h5 (by linarith)
      _ = M ^ 4 := by ring
  rw [show (4 : ℝ) * Real.log M = Real.log (M ^ 4) by rw [Real.log_pow]; norm_num]
  exact Real.log_le_log (by positivity) hle

/-! ### 2. Local Disk Zero Count and `∑ m(ρ) / ‖s₀ - ρ‖²` Bound -/

private lemma norm_neg_logDeriv_LSeries_le_one_real {K : Type} [Field K] [NumberField K]
    (w : TauCeti.UnitaryIdealWeight K) {s : ℂ} (hs : 1 < s.re) :
    ‖-logDeriv (LSeries (TauCeti.normCoeff K w.toIdealArithmeticFunction)) s‖ ≤
      (-logDeriv (LSeries (TauCeti.normCoeff K
        (1 : GlobalNumberFields.RayClassCharacter
          (GlobalNumberFields.Modulus.one K)).toUnitaryIdealWeight.toIdealArithmeticFunction))
        (s.re : ℂ)).re := by
  have hre_s : (1 : ℝ) < (s.re : ℂ).re := by simp [hs]
  have h1 := re_neg_logDeriv_LSeries_eq_tsum
    (1 : GlobalNumberFields.RayClassCharacter
      (GlobalNumberFields.Modulus.one K)).toUnitaryIdealWeight hre_s
  have hbdd : ∀ I : (Ideal (𝓞 K))⁰, ‖w.val.toIdealArithmeticFunction I‖ ≤ 1 := fun I ↦ by
    rw [← TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
      TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_apply]
    exact w.norm_le_one I
  have hsum_w : Summable (fun pe : HeightOneSpectrum (𝓞 K) × ℕ ↦
      Complex.log (Ideal.absNorm pe.1.asIdeal : ℂ) *
        (w.val pe.1.asIdeal / (Ideal.absNorm pe.1.asIdeal : ℂ) ^ s) ^ (pe.2 + 1)) := by
    have hlog := w.val.logDeriv_LSeries_eq_tsum_prime_pow
      (TauCeti.idealAbscissaOfAbsConv_lt_re_of_bounded hbdd hs)
    have hnorm : Summable (fun pe : HeightOneSpectrum (𝓞 K) × ℕ ↦
        Real.log (Ideal.absNorm pe.1.asIdeal) *
          ((1 : ℝ) / (Ideal.absNorm pe.1.asIdeal : ℝ) ^ s.re) ^ (pe.2 + 1)) := by
      refine h1.1.congr fun pe ↦ ?_
      have hNpos : (0 : ℝ) < (Ideal.absNorm pe.1.asIdeal : ℝ) := by
        linarith [TauCeti.two_le_absNorm_asIdeal_real pe.1]
      have hw1 : (1 : GlobalNumberFields.RayClassCharacter
          (GlobalNumberFields.Modulus.one K)).toUnitaryIdealWeight.val pe.1.asIdeal = 1 := by
        rw [GlobalNumberFields.RayClassCharacter.val_toUnitaryIdealWeight,
          GlobalNumberFields.RayClassCharacter.toMultiplicativeIdealWeight_apply_of_isPrimeTo _
            (by rw [GlobalNumberFields.Modulus.support_one, Finset.coe_empty]
                exact Ideal.isPrimeTo_empty.mpr pe.1.ne_bot)]
        simp
      rw [hw1, ← Complex.ofReal_natCast, ← Complex.ofReal_cpow hNpos.le,
        ← Complex.ofReal_one, ← Complex.ofReal_div, ← Complex.ofReal_pow, Complex.ofReal_re]
    refine Summable.of_norm (hnorm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun pe ↦ ?_)
    have hN2 : (2 : ℝ) ≤ (Ideal.absNorm pe.1.asIdeal : ℝ) :=
      TauCeti.two_le_absNorm_asIdeal_real pe.1
    rw [norm_mul, norm_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_log (by linarith),
      Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg (by linarith))]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ _)
      (Real.log_nonneg (by linarith))
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    exact div_le_div_of_nonneg_right (w.norm_le_one _) (Real.rpow_nonneg (by linarith) _)
  have hneg_eq : -logDeriv (LSeries (TauCeti.normCoeff K w.toIdealArithmeticFunction)) s =
      ∑' pe : HeightOneSpectrum (𝓞 K) × ℕ,
        Complex.log (Ideal.absNorm pe.1.asIdeal : ℂ) *
          (w.val pe.1.asIdeal / (Ideal.absNorm pe.1.asIdeal : ℂ) ^ s) ^ (pe.2 + 1) := by
    rw [TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
      w.val.logDeriv_LSeries_eq_tsum_prime_pow
        (TauCeti.idealAbscissaOfAbsConv_lt_re_of_bounded hbdd hs), ← tsum_neg]
    exact tsum_congr fun pe ↦ by ring
  rw [hneg_eq, h1.2]
  refine (norm_tsum_le_tsum_norm hsum_w.norm).trans (hsum_w.norm.tsum_le_tsum (fun pe ↦ ?_) h1.1)
  have hN2 : (2 : ℝ) ≤ (Ideal.absNorm pe.1.asIdeal : ℝ) :=
    TauCeti.two_le_absNorm_asIdeal_real pe.1
  have hw1 : (1 : GlobalNumberFields.RayClassCharacter
      (GlobalNumberFields.Modulus.one K)).toUnitaryIdealWeight.val pe.1.asIdeal = 1 := by
    rw [GlobalNumberFields.RayClassCharacter.val_toUnitaryIdealWeight,
      GlobalNumberFields.RayClassCharacter.toMultiplicativeIdealWeight_apply_of_isPrimeTo _
        (by rw [GlobalNumberFields.Modulus.support_one, Finset.coe_empty]
            exact Ideal.isPrimeTo_empty.mpr pe.1.ne_bot)]
    simp
  rw [hw1, ← Complex.ofReal_natCast, ← Complex.ofReal_cpow (by linarith : (0 : ℝ) ≤ _),
    ← Complex.ofReal_one, ← Complex.ofReal_div, ← Complex.ofReal_pow, Complex.ofReal_re,
    norm_mul, norm_pow, ← Complex.ofReal_log (by linarith),
    Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg (by linarith))]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ _)
    (Real.log_nonneg (by linarith))
  rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
  exact div_le_div_of_nonneg_right (w.norm_le_one _) (Real.rpow_nonneg (by linarith) _)

/-- **Local Hadamard zero-count and inverse-square sum bounds**: for every primitive ray-class
Hecke `L`-function `d` associated to `χ : RayClassCharacter 𝔪`, with `M = Q * T ^ n ≥ 2` and
`L = Real.log M`, there is a universal constant `C_loc ≥ 1` giving:
1. the positive Hadamard real-part upper bound `≤ 3 / r + C_loc * L` at `s = 1 + r + i t`,
2. the Dedekind logarithmic-derivative upper bound `(-ζ_K'/ζ_K)(1 + r) ≤ 1 / r + C_loc * L`,
3. the local closed-ball zero count `≤ 15 + 5 * C_loc * R * L` in `‖ρ - (1 + i t)‖ ≤ R`,
4. the horizontal-slice `zeroCount` bound `≤ 15 + 10 * C_loc * r * L`, and
5. the global inverse-square sum bound `∑' ρ, m(ρ) / ‖1 + η + i γ - ρ‖² ≤ (3 / η + C_loc * L) / η`.
-/
theorem zeroCount_disk_and_sum_inv_sq_le :
    ∃ C_loc : ℝ, 1 ≤ C_loc ∧
      ∀ (K : Type) [Field K] [NumberField K] (𝔪 : GlobalNumberFields.Modulus K)
        (χ : GlobalNumberFields.RayClassCharacter 𝔪) (T : ℝ),
        1 ≤ T →
        2 ≤ (((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
          (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) * T ^ Module.finrank ℚ K →
        ∀ (d : AnalyticLFunctionData),
          HeckeTateDataSpec K (PrimitiveRayClassCharacter.of χ) d →
          let L := Real.log ((((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
            (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) * T ^ Module.finrank ℚ K)
          (∀ {r : ℝ}, 0 < r → r ≤ 1 / 2 →
            (-logDeriv (LSeries (TauCeti.normCoeff K
              (1 : GlobalNumberFields.RayClassCharacter
                (GlobalNumberFields.Modulus.one K)).toUnitaryIdealWeight.toIdealArithmeticFunction))
              ((1 + r : ℝ) : ℂ)).re ≤ 1 / r + C_loc * L) ∧
          (∀ {r t : ℝ}, 0 < r → r ≤ 1 / 2 → |t| ≤ T →
            let s : ℂ := ((1 + r : ℝ) : ℂ) + (t : ℂ) * Complex.I
            Summable (fun ρ : ℂ ↦ (analyticOrderNatAt d.entireCompletion ρ : ℝ) * ((s - ρ)⁻¹).re) ∧
            (∑' ρ : ℂ, (analyticOrderNatAt d.entireCompletion ρ : ℝ) * ((s - ρ)⁻¹).re) ≤
              3 / r + C_loc * L) ∧
          (∀ {R t : ℝ}, 0 < R → R ≤ 1 / 2 → |t| ≤ T →
            let Z : Set ℂ := {ρ : ℂ | analyticOrderNatAt d.entireCompletion ρ ≠ 0 ∧
              ‖ρ - (1 + (t : ℂ) * Complex.I)‖ ≤ R}
            Z.Finite ∧
            ∀ (hZ : Z.Finite),
              (∑ ρ ∈ hZ.toFinset, (analyticOrderNatAt d.entireCompletion ρ : ℝ)) ≤
                15 + 5 * C_loc * R * L) ∧
          (∀ {σ r t : ℝ}, 1 / 2 ≤ σ → σ < 1 → 0 < r → r ≤ 1 / 4 → 1 - σ ≤ r → |t| ≤ T →
            (TauCeti.zeroCount (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character)
              Set.univ {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ |z.im - t| ≤ r} : ℝ) ≤
              15 + 10 * C_loc * r * L) ∧
          (∀ {η γ : ℝ}, 0 < η → η ≤ 1 / 2 → |γ| ≤ T →
            let s₀ : ℂ := ((1 + η : ℝ) : ℂ) + (γ : ℂ) * Complex.I
            Summable (fun ρ : ℂ ↦ (analyticOrderNatAt d.entireCompletion ρ : ℝ) / ‖s₀ - ρ‖ ^ 2) ∧
            (∑' ρ : ℂ, (analyticOrderNatAt d.entireCompletion ρ : ℝ) / ‖s₀ - ρ‖ ^ 2) ≤
              (3 / η + C_loc * L) / η) := by
  obtain ⟨_, A, _, hA1, hStrip⟩ := hecke_strip_and_band_bounds
    (fun _ _ _ χ ↦ ⟨rayClassLFunctionData χ, heckeTateDataSpec_rayClassLFunctionData χ⟩)
  obtain ⟨Cγ, hCγ, hGamma⟩ := norm_logDeriv_gammaFactor_le
  refine ⟨4 * A + 4 * Cγ + 4, by linarith, fun K _ _ 𝔪 χ T hT hM2 d hspec ↦ ?_⟩
  set n : ℕ := Module.finrank ℚ K
  set Q : ℕ := (NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart * n ^ n
  set M : ℝ := (Q : ℝ) * T ^ n
  set L : ℝ := Real.log M
  have hL_pos : 0 < L := Real.log_pos (by linarith)
  have hDrop_one := (hStrip K (GlobalNumberFields.Modulus.one K)).2.2.2.2.1
  have hzeta_bd : ∀ {r : ℝ}, 0 < r → r ≤ 1 / 2 →
      (-logDeriv (LSeries (TauCeti.normCoeff K
        (1 : GlobalNumberFields.RayClassCharacter
          (GlobalNumberFields.Modulus.one K)).toUnitaryIdealWeight.toIdealArithmeticFunction))
        ((1 + r : ℝ) : ℂ)).re ≤ 1 / r + 4 * A * L := by
    intro r hr0 hr12
    have hd := hDrop_one 1 (σ := 1 + r) (t := 0) (γ := 0) (P := r⁻¹)
      (by linarith) (by linarith) (by simp)
      (fun _ ↦ by simp) (fun h ↦ absurd rfl h)
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at hd
    have hlog_le : Real.log ((((NumberField.discr K).natAbs *
        Ideal.absNorm (GlobalNumberFields.Modulus.one K).finitePart * n ^ n : ℕ) : ℝ) *
        (|(0 : ℝ)| + 3) ^ n) ≤ 4 * L := by
      have h1_top : (GlobalNumberFields.Modulus.one K).finitePart = ⊤ :=
        GlobalNumberFields.Modulus.one_finitePart
      have h1 : Ideal.absNorm (GlobalNumberFields.Modulus.one K).finitePart ≤
          Ideal.absNorm 𝔪.finitePart := by
        rw [h1_top, Ideal.absNorm_top]
        exact Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp 𝔪.finitePart_ne_zero)
      have hle_Q : (((NumberField.discr K).natAbs *
          Ideal.absNorm (GlobalNumberFields.Modulus.one K).finitePart * n ^ n : ℕ) : ℝ) ≤
          (Q : ℝ) := by
        exact_mod_cast Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)
      have hpos_lhs : 0 < (((NumberField.discr K).natAbs *
          Ideal.absNorm (GlobalNumberFields.Modulus.one K).finitePart * n ^ n : ℕ) : ℝ) := by
        refine Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos
          (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)) ?_) (Nat.pow_pos Module.finrank_pos))
        rw [h1_top, Ideal.absNorm_top]; exact one_pos
      refine (Real.log_le_log (by positivity)
        (mul_le_mul_of_nonneg_right hle_Q (by positivity))).trans ?_
      exact log_conductor_mul_add_three_le 𝔪 hT (by simp; linarith) hM2
    have h1r : r⁻¹ = 1 / r := (one_div r).symm
    rw [h1r] at hd
    have h4A : A * Real.log ((((NumberField.discr K).natAbs *
        Ideal.absNorm (GlobalNumberFields.Modulus.one K).finitePart * n ^ n : ℕ) : ℝ) *
        (|(0 : ℝ)| + 3) ^ n) ≤ 4 * A * L := by
      have h := mul_le_mul_of_nonneg_left hlog_le (by linarith : (0 : ℝ) ≤ A)
      linarith [show A * (4 * L) = 4 * A * L by ring]
    dsimp only [n] at h4A
    exact hd.trans (add_le_add le_rfl h4A)
  have hord : TauCeti.OrderLE d.entireCompletion 1 :=
    orderLE_entireCompletion_of_heckeTateSpec hspec
  have h0_ne : d.entireCompletion 0 ≠ 0 := fun h0 ↦ by
    have := (entireCompletion_zero_in_strip_zd hspec h0).1; simp at this
  have hstrip_all : ∀ ρ : ℂ, d.entireCompletion ρ = 0 → 0 ≤ ρ.re ∧ ρ.re ≤ 1 := fun ρ hρ ↦
    ⟨(entireCompletion_zero_in_strip_zd hspec hρ).1.le,
     (entireCompletion_zero_in_strip_zd hspec hρ).2.le⟩
  have hhad_bd : ∀ {r t : ℝ}, 0 < r → r ≤ 1 / 2 → |t| ≤ T →
      let s : ℂ := ((1 + r : ℝ) : ℂ) + (t : ℂ) * Complex.I
      Summable (fun ρ : ℂ ↦ (analyticOrderNatAt d.entireCompletion ρ : ℝ) * ((s - ρ)⁻¹).re) ∧
      (∑' ρ : ℂ, (analyticOrderNatAt d.entireCompletion ρ : ℝ) * ((s - ρ)⁻¹).re) ≤
        3 / r + (4 * A + 4 * Cγ + 4) * L := by
    intro r t hr0 hr12 ht
    set s : ℂ := ((1 + r : ℝ) : ℂ) + (t : ℂ) * Complex.I
    have hs_re : s.re = 1 + r := by simp [s]
    have hs_im : s.im = t := by simp [s]
    have hs_gt1 : 1 < s.re := by linarith
    have hs_ne : d.entireCompletion s ≠ 0 :=
      entireCompletion_ne_zero_of_one_le_re_zd hspec hs_gt1.le
    obtain ⟨hsum, htsum⟩ := re_logDeriv_entireCompletion_eq_tsum hspec.2.2.2.2.2.2.2.2.1
      hspec.2.2.2.2.2.2.2.2.2.1 hord h0_ne hstrip_all hs_ne
    refine ⟨hsum, ?_⟩
    rw [← htsum]
    have hsp : d.polarOrder s = 0 := polarOrder_eq_zero_of_ne_zero_one hspec
      (fun h0 ↦ by have := congrArg Complex.re h0; rw [hs_re, zero_re] at this; linarith)
      (fun h1 ↦ by have := congrArg Complex.re h1; rw [hs_re, one_re] at this; linarith)
    have hsγ : d.gammaFactor s ≠ 0 :=
      gammaFactor_ne_zero_of_re_pos hspec.2.2.2.1 hspec.2.2.2.2.1 (by linarith)
    have hLs_eq : lFunction d =ᶠ[𝓝 s] LSeries d.coeff := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs_gt1] with z hz
      exact HasDirichletAgreement.lFunction_eq_LSeries hspec.2.2.2.2.2.2.2.1
        hspec.2.2.2.2.2.2.2.2.1 hz
        (polarOrder_eq_zero_of_ne_zero_one hspec (fun h0 ↦ by subst h0; norm_num at hz)
          (fun h1 ↦ by subst h1; norm_num at hz))
        (gammaFactor_ne_zero_of_re_pos hspec.2.2.2.1 hspec.2.2.2.2.1 (by linarith))
    have hLs_ne : lFunction d s ≠ 0 := by
      have hsum_id : Summable (TauCeti.idealTerm K
          (PrimitiveRayClassCharacter.of
            χ).character.toMultiplicativeIdealWeight.toIdealArithmeticFunction s) := by
        rw [← GlobalNumberFields.RayClassCharacter.val_toUnitaryIdealWeight,
          ← TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_eq_val]
        exact TauCeti.summable_idealTerm_of_unitary_of_one_lt_re _ hs_gt1
      rw [hLs_eq.eq_of_nhds, hspec.2.2.1,
        TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
        GlobalNumberFields.RayClassCharacter.val_toUnitaryIdealWeight]
      exact (PrimitiveRayClassCharacter.of
        χ).character.toMultiplicativeIdealWeight.LSeries_ne_zero_of_summable_idealTerm hsum_id
    have hdec := logDeriv_entireCompletion_eq_add_logDeriv_lFunction hspec.2.2.2.2.2.2.2.2.1
      hsp hsγ hLs_ne
    rw [← logDeriv_apply, hdec]
    simp only [add_re, div_ofNat_re, Complex.ofReal_re]
    have hpol_le : (∑ p ∈ d.polarOrder.support, (d.polarOrder p : ℂ) / (s - p)).re ≤ 2 / r := by
      by_cases h1 : (PrimitiveRayClassCharacter.of χ).character = 1
      · have hp1 := hspec.2.2.2.2.2.2.1 h1
        have hsupp : d.polarOrder.support = {0, 1} := by
          ext z; simp only [Finsupp.mem_support_iff, hp1, add_apply,
            Finset.mem_insert, Finset.mem_singleton]
          by_cases hz0 : z = 0
          · subst hz0; simp
          · by_cases hz1 : z = 1
            · subst hz1; simp
            · simp [hz0, hz1]
        rw [hsupp, Finset.sum_pair (by norm_num : (0 : ℂ) ≠ 1)]
        have hp0_val : d.polarOrder 0 = 1 := by rw [hp1]; simp
        have hp1_val : d.polarOrder 1 = 1 := by rw [hp1]; simp
        rw [hp0_val, hp1_val, Nat.cast_one, sub_zero, add_re, one_div, one_div]
        have h1_le : (s⁻¹).re ≤ 1 / r := (Complex.re_le_norm _).trans (by
          rw [norm_inv, one_div]
          exact inv_anti₀ hr0 ((by rw [hs_re, abs_of_pos (by linarith : 0 < 1 + r)]; linarith :
            r ≤ |s.re|).trans (Complex.abs_re_le_norm s)))
        have h2_le : ((s - 1)⁻¹).re ≤ 1 / r := (Complex.re_le_norm _).trans (by
          rw [norm_inv, one_div]
          have hre1 : (s - 1).re = r := by simp [hs_re]
          exact inv_anti₀ hr0 ((by rw [hre1, abs_of_pos hr0] : r ≤ |(s - 1).re|).trans
            (Complex.abs_re_le_norm (s - 1))))
        have hsum2 : (s⁻¹).re + ((s - 1)⁻¹).re ≤ 2 / r := by
          linarith [show 1 / r + 1 / r = 2 / r by ring]
        exact hsum2
      · rw [hspec.2.2.2.2.2.1 h1, Finsupp.support_zero, Finset.sum_empty, Complex.zero_re]
        positivity
    have hcond_le : Real.log (d.conductor : ℕ) / 2 ≤ L := by
      have hdvd : Ideal.absNorm (PrimitiveRayClassCharacter.of χ).conductor.finitePart ≤
          Ideal.absNorm 𝔪.finitePart :=
        Nat.le_of_dvd (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp 𝔪.finitePart_ne_zero))
          (Ideal.absNorm.map_dvd
            (GlobalNumberFields.Modulus.dvd_iff.mp
              (PrimitiveRayClassCharacter.conductor_of_dvd χ)).1)
      have hcle : ((d.conductor : ℕ) : ℝ) ≤ M := by
        have h1 : (d.conductor : ℕ) ≤ Q := by
          rw [hspec.2.1]
          exact (Nat.mul_le_mul_left _ hdvd).trans
            (Nat.le_mul_of_pos_right _ (Nat.pow_pos Module.finrank_pos))
        exact (Nat.cast_le.mpr h1).trans
          (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hT))
      have hlog : Real.log ((d.conductor : ℕ) : ℝ) ≤ L :=
        Real.log_le_log (Nat.cast_pos.mpr d.conductor.ne_zero.bot_lt) hcle
      linarith
    have hgam_le : (logDeriv d.gammaFactor s).re ≤ 4 * Cγ * L := by
      have hg := (hGamma d hspec.2.2.2.1 hspec.2.2.2.2.1).1 s (by linarith) (by linarith)
      rw [hspec.1, hs_im] at hg
      have hlog_m : (n : ℝ) * Real.log (|t| + 3) ≤ 4 * L := by
        refine (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith))
          (Nat.cast_nonneg _)).trans (finrank_mul_log_add_four_le 𝔪 hT ht hM2)
      calc (logDeriv d.gammaFactor s).re ≤ ‖logDeriv d.gammaFactor s‖ := Complex.re_le_norm _
        _ ≤ Cγ * (n : ℝ) * Real.log (|t| + 3) := hg
        _ = Cγ * ((n : ℝ) * Real.log (|t| + 3)) := by ring
        _ ≤ Cγ * (4 * L) := mul_le_mul_of_nonneg_left hlog_m hCγ.le
        _ = 4 * Cγ * L := by ring
    have hL_le : (logDeriv (lFunction d) s).re ≤ 1 / r + 4 * A * L := by
      have hld_eq : logDeriv (lFunction d) s = logDeriv (LSeries d.coeff) s := by
        rw [logDeriv_apply, logDeriv_apply, hLs_eq.deriv_eq, hLs_eq.eq_of_nhds]
      rw [hld_eq, hspec.2.2.1]
      have hnorm_le := norm_neg_logDeriv_LSeries_le_one_real
        (PrimitiveRayClassCharacter.of χ).character.toUnitaryIdealWeight hs_gt1
      rw [hs_re] at hnorm_le
      have hre_le : (logDeriv (LSeries (TauCeti.normCoeff K
          (PrimitiveRayClassCharacter.of
            χ).character.toUnitaryIdealWeight.toIdealArithmeticFunction)) s).re ≤
          ‖-logDeriv (LSeries (TauCeti.normCoeff K
          (PrimitiveRayClassCharacter.of
            χ).character.toUnitaryIdealWeight.toIdealArithmeticFunction)) s‖ := by
        rw [norm_neg]; exact Complex.re_le_norm _
      exact (hre_le.trans hnorm_le).trans (hzeta_bd hr0 hr12)
    have htot : (∑ p ∈ d.polarOrder.support, (d.polarOrder p : ℂ) / (s - p)).re +
        Real.log (d.conductor : ℕ) / 2 + (logDeriv d.gammaFactor s).re +
        (logDeriv (lFunction d) s).re ≤ 3 / r + (4 * A + 4 * Cγ + 4) * L := by
      have h3r : 2 / r + 1 / r = 3 / r := by ring
      have h4L : L + 4 * Cγ * L + 4 * A * L ≤ (4 * A + 4 * Cγ + 4) * L := by nlinarith [hL_pos]
      linarith
    exact htot
  have hdisk_bd : ∀ {R t : ℝ}, 0 < R → R ≤ 1 / 2 → |t| ≤ T →
      let Z : Set ℂ := {ρ : ℂ | analyticOrderNatAt d.entireCompletion ρ ≠ 0 ∧
        ‖ρ - (1 + (t : ℂ) * Complex.I)‖ ≤ R}
      Z.Finite ∧
      ∀ (hZ : Z.Finite),
        (∑ ρ ∈ hZ.toFinset, (analyticOrderNatAt d.entireCompletion ρ : ℝ)) ≤
          15 + 5 * (4 * A + 4 * Cγ + 4) * R * L := by
    intro R t hR0 hR12 ht
    set Z : Set ℂ := {ρ : ℂ | analyticOrderNatAt d.entireCompletion ρ ≠ 0 ∧
      ‖ρ - (1 + (t : ℂ) * Complex.I)‖ ≤ R}
    have hZ_fin : Z.Finite := by
      have hEm : MeromorphicOn d.entireCompletion Set.univ := fun z _ ↦
        (hspec.2.2.2.2.2.2.2.2.1.differentiable_entireCompletion.analyticAt z).meromorphicAt
      have hfin := MeromorphicOn.divisor_finite_inter_support (f := d.entireCompletion)
        (U := Set.univ) (R := closedBall (1 + (t : ℂ) * Complex.I) R) isBounded_closedBall
        (subset_univ _)
      refine hfin.subset fun ρ hρ ↦ ?_
      refine ⟨by rw [mem_closedBall, dist_eq_norm]; exact hρ.2, ?_⟩
      rw [Function.mem_support, MeromorphicOn.divisor_apply hEm (mem_univ ρ),
        (hspec.2.2.2.2.2.2.2.2.1.differentiable_entireCompletion.analyticAt
          ρ).meromorphicOrderAt_eq]
      have hE_ntop : analyticOrderAt d.entireCompletion ρ ≠ ⊤ := fun htop ↦
        h0_ne (AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          (fun z _ ↦ hspec.2.2.2.2.2.2.2.2.1.differentiable_entireCompletion.analyticAt z)
          isPreconnected_univ (mem_univ ρ) (analyticOrderAt_eq_top.mp htop) (mem_univ 0))
      cases ho : analyticOrderAt d.entireCompletion ρ with
      | top => exact absurd ho hE_ntop
      | coe m =>
        have hm : m ≠ 0 := by simpa [analyticOrderNatAt, ho] using hρ.1
        change ((m : ℤ) : WithTop ℤ).untop₀ ≠ 0
        simpa using hm
    refine ⟨hZ_fin, fun hZ ↦ ?_⟩
    obtain ⟨hsum, htsum⟩ := hhad_bd hR0 hR12 ht
    set s : ℂ := ((1 + R : ℝ) : ℂ) + (t : ℂ) * Complex.I
    have hnn (ρ : ℂ) : 0 ≤ (analyticOrderNatAt d.entireCompletion ρ : ℝ) * ((s - ρ)⁻¹).re := by
      by_cases hρ0 : d.entireCompletion ρ = 0
      · have hre : 0 < (s - ρ).re := by
          simp [s]; linarith [(hstrip_all ρ hρ0).2]
        refine mul_nonneg (Nat.cast_nonneg _) ?_
        rw [Complex.inv_re]; exact div_nonneg hre.le (Complex.normSq_nonneg _)
      · have hm0 : analyticOrderNatAt d.entireCompletion ρ = 0 := by
          rw [analyticOrderNatAt,
            (hspec.2.2.2.2.2.2.2.2.1.differentiable_entireCompletion.analyticAt
              ρ).analyticOrderAt_eq_zero.mpr hρ0]
          simp
        rw [hm0, Nat.cast_zero, zero_mul]
    have hterm_ge : ∀ ρ ∈ hZ.toFinset,
        (1 / (5 * R)) * (analyticOrderNatAt d.entireCompletion ρ : ℝ) ≤
          (analyticOrderNatAt d.entireCompletion ρ : ℝ) * ((s - ρ)⁻¹).re := by
      intro ρ hρ
      have hρZ := hZ.mem_toFinset.mp hρ
      have hρ0 : d.entireCompletion ρ = 0 := by
        by_contra hne
        exact hρZ.1 (by
          rw [analyticOrderNatAt,
            (hspec.2.2.2.2.2.2.2.2.1.differentiable_entireCompletion.analyticAt
              ρ).analyticOrderAt_eq_zero.mpr hne]; simp)
      have hre_ge : R ≤ (s - ρ).re := by
        simp [s]; linarith [(hstrip_all ρ hρ0).2]
      have hre_le : (s - ρ).re ≤ 2 * R := by
        have h1 : |(ρ - (1 + (t : ℂ) * Complex.I)).re| ≤ R :=
          (Complex.abs_re_le_norm _).trans hρZ.2
        have h1' : (ρ - (1 + (t : ℂ) * Complex.I)).re = ρ.re - 1 := by simp
        rw [h1'] at h1
        have h2 := (abs_le.mp h1).1
        simp [s]; linarith
      have him_le : |(s - ρ).im| ≤ R := by
        have h1 : |(ρ - (1 + (t : ℂ) * Complex.I)).im| ≤ R :=
          (Complex.abs_im_le_norm _).trans hρZ.2
        have h1' : (ρ - (1 + (t : ℂ) * Complex.I)).im = ρ.im - t := by simp
        rw [h1'] at h1
        have h2 : (s - ρ).im = -(ρ.im - t) := by simp [s]
        rw [h2, abs_neg]; exact h1
      have hsq : Complex.normSq (s - ρ) ≤ 5 * R ^ 2 := by
        rw [Complex.normSq_apply]
        have h1 : (s - ρ).re ^ 2 ≤ (2 * R) ^ 2 := by nlinarith
        have h2 : (s - ρ).im ^ 2 ≤ R ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (s - ρ).im]
        nlinarith
      have hinv : 1 / (5 * R) ≤ ((s - ρ)⁻¹).re := by
        rw [Complex.inv_re, div_le_div_iff₀ (by positivity)
          (by rw [Complex.normSq_apply]; nlinarith [sq_nonneg (s - ρ).im])]
        nlinarith
      calc (1 / (5 * R)) * (analyticOrderNatAt d.entireCompletion ρ : ℝ)
          = (analyticOrderNatAt d.entireCompletion ρ : ℝ) * (1 / (5 * R)) := mul_comm _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg _)
    have hsum_le :=
      (Finset.sum_le_sum hterm_ge).trans (hsum.sum_le_tsum hZ.toFinset fun ρ _ ↦ hnn ρ)
    rw [← Finset.mul_sum] at hsum_le
    have hmul := mul_le_mul_of_nonneg_left (hsum_le.trans htsum) (by positivity : (0 : ℝ) ≤ 5 * R)
    have hsimp : 5 * R * (1 / (5 * R) * ∑ ρ ∈ hZ.toFinset,
        (analyticOrderNatAt d.entireCompletion ρ : ℝ)) =
        ∑ ρ ∈ hZ.toFinset, (analyticOrderNatAt d.entireCompletion ρ : ℝ) := by
      field_simp [hR0.ne']
    rw [hsimp] at hmul
    calc (∑ ρ ∈ hZ.toFinset, (analyticOrderNatAt d.entireCompletion ρ : ℝ))
        ≤ 5 * R * (3 / R + (4 * A + 4 * Cγ + 4) * L) := hmul
      _ = 15 + 5 * (4 * A + 4 * Cγ + 4) * R * L := by field_simp [hR0.ne']; ring
  have hdiv1_zero : (MeromorphicOn.divisor (lFunction d) Set.univ 1).toNat = 0 := by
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
  refine ⟨fun hr0 hr12 ↦ (hzeta_bd hr0 hr12).trans (by nlinarith [hL_pos, hCγ]),
    hhad_bd, hdisk_bd, ?_, ?_⟩
  · intro σ r t hσ_lo hσ_hi hr0 hr14 hσr ht
    set S : Set ℂ := {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ |z.im - t| ≤ r}
    have hS_sub : S ⊆ closedBall (1 + (t : ℂ) * Complex.I) (2 * r) := by
      intro z hz
      rw [mem_closedBall, dist_eq_norm]
      have htri := Complex.norm_le_abs_re_add_abs_im (z - (1 + (t : ℂ) * Complex.I))
      have hre : |(z - (1 + (t : ℂ) * Complex.I)).re| ≤ r := by
        simp only [sub_re, add_re, one_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im,
          mul_one, sub_self, add_zero]
        exact abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2.1]⟩
      have him : |(z - (1 + (t : ℂ) * Complex.I)).im| ≤ r := by
        simp only [sub_im, add_im, one_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re,
          mul_zero, add_zero, zero_add]
        exact hz.2.2
      linarith
    have hfin_supp : (S ∩ Function.support fun z ↦
        (MeromorphicOn.divisor (lFunction d) Set.univ z).toNat).Finite :=
      TauCeti.zeroCount_support_finite
        (MeromorphicOn.divisor_finite_inter_support (isBounded_closedBall.subset hS_sub)
          (subset_univ _))
    obtain ⟨hZ_fin, hZ_le⟩ := hdisk_bd (R := 2 * r) (t := t) (by linarith) (by linarith) ht
    rw [← heckeLFunctionC_eq_lFunction_zd hspec, TauCeti.zeroCount_def, ← finsum_mem_inter_support,
      finsum_mem_eq_finite_toFinset_sum _ hfin_supp, Nat.cast_sum]
    have hsub_fin : hfin_supp.toFinset ⊆ hZ_fin.toFinset := by
      intro z hz
      have hzm := hfin_supp.mem_toFinset.mp hz
      rw [hZ_fin.mem_toFinset]
      have hzp : d.polarOrder z = 0 := polarOrder_eq_zero_of_ne_zero_one hspec
        (fun h0 ↦ by subst h0; simp [S] at hzm; linarith)
        (fun h1 ↦ hzm.2 (h1 ▸ hdiv1_zero))
      have hord := analyticOrderNatAt_entireCompletion_eq_lFunction_zd
        hspec.2.2.2.1 hspec.2.2.2.2.1 hspec.2.2.2.2.2.2.2.2.1 h0_ne
        (by linarith [hzm.1.1] : 0 < z.re) hzp
      refine ⟨by rw [← hord.2.2]; exact hzm.2, ?_⟩
      have := hS_sub hzm.1; rwa [mem_closedBall, dist_eq_norm] at this
    calc (∑ z ∈ hfin_supp.toFinset, ((MeromorphicOn.divisor (lFunction d) Set.univ z).toNat : ℝ))
        = ∑ z ∈ hfin_supp.toFinset, (analyticOrderNatAt d.entireCompletion z : ℝ) := by
          refine Finset.sum_congr rfl fun z hz ↦ ?_
          have hzm := hfin_supp.mem_toFinset.mp hz
          have hzp : d.polarOrder z = 0 := polarOrder_eq_zero_of_ne_zero_one hspec
            (fun h0 ↦ by subst h0; simp [S] at hzm; linarith)
            (fun h1 ↦ hzm.2 (h1 ▸ hdiv1_zero))
          rw [(analyticOrderNatAt_entireCompletion_eq_lFunction_zd
            hspec.2.2.2.1 hspec.2.2.2.2.1 hspec.2.2.2.2.2.2.2.2.1 h0_ne
            (by linarith [hzm.1.1] : 0 < z.re) hzp).2.2]
      _ ≤ ∑ z ∈ hZ_fin.toFinset, (analyticOrderNatAt d.entireCompletion z : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_fin fun _ _ _ ↦ Nat.cast_nonneg _
      _ ≤ 15 + 5 * (4 * A + 4 * Cγ + 4) * (2 * r) * L := hZ_le hZ_fin
      _ = 15 + 10 * (4 * A + 4 * Cγ + 4) * r * L := by ring
  · intro η γ hη0 hη12 hγ
    set s₀ : ℂ := ((1 + η : ℝ) : ℂ) + (γ : ℂ) * Complex.I
    obtain ⟨hsum, htsum⟩ := hhad_bd hη0 hη12 hγ
    have hpt (ρ : ℂ) :
        (analyticOrderNatAt d.entireCompletion ρ : ℝ) / ‖s₀ - ρ‖ ^ 2 ≤
          ((analyticOrderNatAt d.entireCompletion ρ : ℝ) * ((s₀ - ρ)⁻¹).re) / η := by
      by_cases hρ0 : d.entireCompletion ρ = 0
      · have hre_ge : η ≤ (s₀ - ρ).re := by simp [s₀]; linarith [(hstrip_all ρ hρ0).2]
        have hnsq_pos : 0 < Complex.normSq (s₀ - ρ) := by
          rw [Complex.normSq_apply]; nlinarith [sq_nonneg (s₀ - ρ).im]
        rw [Complex.inv_re, Complex.sq_norm, ← mul_div_assoc, div_div,
          div_le_div_iff₀ hnsq_pos (mul_pos hnsq_pos hη0)]
        have h1 : (analyticOrderNatAt d.entireCompletion ρ : ℝ) * η ≤
            (analyticOrderNatAt d.entireCompletion ρ : ℝ) * (s₀ - ρ).re :=
          mul_le_mul_of_nonneg_left hre_ge (Nat.cast_nonneg _)
        nlinarith [hnsq_pos]
      · have hm0 : analyticOrderNatAt d.entireCompletion ρ = 0 := by
          rw [analyticOrderNatAt,
            (hspec.2.2.2.2.2.2.2.2.1.differentiable_entireCompletion.analyticAt
              ρ).analyticOrderAt_eq_zero.mpr hρ0]
          simp
        simp [hm0]
    have hsum_inv : Summable (fun ρ : ℂ ↦
        (analyticOrderNatAt d.entireCompletion ρ : ℝ) / ‖s₀ - ρ‖ ^ 2) :=
      (hsum.div_const η).of_nonneg_of_le (fun ρ ↦ by positivity) hpt
    refine ⟨hsum_inv, ?_⟩
    calc (∑' ρ : ℂ, (analyticOrderNatAt d.entireCompletion ρ : ℝ) / ‖s₀ - ρ‖ ^ 2)
        ≤ ∑' ρ : ℂ, ((analyticOrderNatAt d.entireCompletion ρ : ℝ) * ((s₀ - ρ)⁻¹).re) / η :=
          hsum_inv.tsum_le_tsum hpt (hsum.div_const η)
      _ = (∑' ρ : ℂ, (analyticOrderNatAt d.entireCompletion ρ : ℝ) * ((s₀ - ρ)⁻¹).re) / η :=
          tsum_div_const
      _ ≤ (3 / η + (4 * A + 4 * Cγ + 4) * L) / η := div_le_div_of_nonneg_right htsum hη0.le

/-! ### 3. Higher Derivatives of `-logDeriv L(w, s)` on `Re s > 1` -/

/-- **Higher-derivative prime-power Dirichlet series identity**: for any unitary ideal weight `w`,
`Re s₀ > 1`, and `k : ℕ`, the normalized `k`-th derivative `((-1)^k / k!) (-L'/L)^{(k)}(s₀)`
equals the absolutely convergent prime-power sum
`∑'_{P, e} (log N(P)) * (((e + 1) log N(P))^k / k!) * (w(P) / N(P)^{s₀})^{e + 1}`. -/
theorem iteratedDeriv_neg_logDeriv_LSeries_eq_tsum {K : Type*} [Field K] [NumberField K]
    (w : TauCeti.UnitaryIdealWeight K) {s₀ : ℂ} (hs₀ : 1 < s₀.re) (k : ℕ) :
    Summable (fun pe : HeightOneSpectrum (𝓞 K) × ℕ ↦
        (Real.log (Ideal.absNorm pe.1.asIdeal) : ℂ) *
          (((((pe.2 + 1 : ℕ) : ℝ) * Real.log (Ideal.absNorm pe.1.asIdeal)) ^ k /
            (k.factorial : ℝ) : ℝ) : ℂ) *
          (w.val pe.1.asIdeal / (Ideal.absNorm pe.1.asIdeal : ℂ) ^ s₀) ^ (pe.2 + 1)) ∧
    (((-1 : ℂ) ^ k / (k.factorial : ℂ)) *
        iteratedDeriv k (fun z : ℂ ↦
          -logDeriv (LSeries (TauCeti.normCoeff K w.toIdealArithmeticFunction)) z) s₀) =
      ∑' pe : HeightOneSpectrum (𝓞 K) × ℕ,
        (Real.log (Ideal.absNorm pe.1.asIdeal) : ℂ) *
          (((((pe.2 + 1 : ℕ) : ℝ) * Real.log (Ideal.absNorm pe.1.asIdeal)) ^ k /
            (k.factorial : ℝ) : ℝ) : ℂ) *
          (w.val pe.1.asIdeal / (Ideal.absNorm pe.1.asIdeal : ℂ) ^ s₀) ^ (pe.2 + 1) := by
  set δ : ℝ := (s₀.re - 1) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  set U : Set ℂ := {z : ℂ | 1 + δ < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hs₀_U : s₀ ∈ U := by change 1 + δ < s₀.re; dsimp only [δ]; linarith
  let a : HeightOneSpectrum (𝓞 K) × ℕ → ℝ :=
    fun pe ↦ ((pe.2 + 1 : ℕ) : ℝ) * Real.log (Ideal.absNorm pe.1.asIdeal)
  let F : ℕ → HeightOneSpectrum (𝓞 K) × ℕ → ℂ → ℂ := fun j pe z ↦
    (Real.log (Ideal.absNorm pe.1.asIdeal) : ℂ) * (-(a pe : ℂ)) ^ j *
      w.val pe.1.asIdeal ^ (pe.2 + 1) * Complex.exp (-(a pe : ℂ) * z)
  have hterm_eq (pe : HeightOneSpectrum (𝓞 K) × ℕ) (z : ℂ) :
      (w.val pe.1.asIdeal / (Ideal.absNorm pe.1.asIdeal : ℂ) ^ z) ^ (pe.2 + 1) =
        w.val pe.1.asIdeal ^ (pe.2 + 1) * Complex.exp (-(a pe : ℂ) * z) := by
    have hNpos : (0 : ℝ) < (Ideal.absNorm pe.1.asIdeal : ℝ) := by
      linarith [TauCeti.two_le_absNorm_asIdeal_real pe.1]
    have hNne : ((Ideal.absNorm pe.1.asIdeal : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hNpos.ne'
    rw [div_pow, div_eq_mul_inv, ← Complex.ofReal_natCast,
      Complex.cpow_def_of_ne_zero hNne, ← exp_natCast_mul, ← Complex.exp_neg,
      ← Complex.ofReal_log hNpos.le]
    congr 2; dsimp only [a]; push_cast; ring
  have hbase : ∀ z ∈ U,
      -logDeriv (LSeries (TauCeti.normCoeff K w.toIdealArithmeticFunction)) z =
        ∑' pe : HeightOneSpectrum (𝓞 K) × ℕ, F 0 pe z := by
    intro z hz
    have hz1 : 1 < z.re := lt_trans (by linarith : (1 : ℝ) < 1 + δ) hz
    have hbdd : ∀ I : (Ideal (𝓞 K))⁰, ‖w.val.toIdealArithmeticFunction I‖ ≤ 1 := fun I ↦ by
      rw [← TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
        TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_apply]
      exact w.norm_le_one I
    rw [TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
      w.val.logDeriv_LSeries_eq_tsum_prime_pow
        (TauCeti.idealAbscissaOfAbsConv_lt_re_of_bounded hbdd hz1), ← tsum_neg]
    refine tsum_congr fun pe ↦ ?_
    have hNpos : (0 : ℝ) < (Ideal.absNorm pe.1.asIdeal : ℝ) := by
      linarith [TauCeti.two_le_absNorm_asIdeal_real pe.1]
    dsimp only [F]
    rw [pow_zero, mul_one, hterm_eq, ← Complex.ofReal_natCast, ← Complex.ofReal_log hNpos.le]
    ring
  have hnorm_sum_half : Summable (fun pe : HeightOneSpectrum (𝓞 K) × ℕ ↦
      Real.log (Ideal.absNorm pe.1.asIdeal) *
        ((1 : ℝ) / (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (1 + δ / 2)) ^ (pe.2 + 1)) := by
    have hsum0 : Summable (TauCeti.idealTerm K (1 : TauCeti.IdealArithmeticFunction K)
        ((1 + δ / 4 : ℝ) : ℂ)) :=
      (TauCeti.summable_idealTerm_one_iff (K := K)).mpr (by simp; linarith)
    have h1 := (1 : TauCeti.MultiplicativeIdealWeight K).summable_log_absNorm_mul_norm_prime_pow
      (s := ((1 + δ / 4 : ℝ) : ℂ)) (s' := ((1 + δ / 2 : ℝ) : ℂ))
      (by simp; linarith)
      (by simpa [TauCeti.MultiplicativeIdealWeight.toIdealArithmeticFunction_one] using hsum0)
    refine h1.congr fun pe ↦ ?_
    have hNpos : (0 : ℝ) < (Ideal.absNorm pe.1.asIdeal : ℝ) := by
      linarith [TauCeti.two_le_absNorm_asIdeal_real pe.1]
    have hw1 : (1 : TauCeti.MultiplicativeIdealWeight K) pe.1.asIdeal = 1 := by
      rw [TauCeti.MultiplicativeIdealWeight.one_apply]
      simp [pe.1.ne_bot]
    rw [hw1, norm_div, norm_one, ← Complex.ofReal_natCast, ← Complex.ofReal_cpow hNpos.le,
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hNpos.le _)]
  have hdom (j : ℕ) :
      let u : HeightOneSpectrum (𝓞 K) × ℕ → ℝ := fun pe ↦
        ((j.factorial : ℝ) * (2 / δ) ^ j) *
          (Real.log (Ideal.absNorm pe.1.asIdeal) *
            ((1 : ℝ) / (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (1 + δ / 2)) ^ (pe.2 + 1))
      Summable u ∧ ∀ (pe : HeightOneSpectrum (𝓞 K) × ℕ) (z : ℂ), z ∈ U → ‖F j pe z‖ ≤ u pe := by
    refine ⟨hnorm_sum_half.mul_left _, fun pe z hz ↦ ?_⟩
    have hz' : 1 + δ < z.re := hz
    have hN2 : (2 : ℝ) ≤ (Ideal.absNorm pe.1.asIdeal : ℝ) :=
      TauCeti.two_le_absNorm_asIdeal_real pe.1
    have hNpos : (0 : ℝ) < (Ideal.absNorm pe.1.asIdeal : ℝ) := by linarith
    have hlog_nn : 0 ≤ Real.log (Ideal.absNorm pe.1.asIdeal) := Real.log_nonneg (by linarith)
    have ha_nn : 0 ≤ a pe := mul_nonneg (Nat.cast_nonneg _) hlog_nn
    have hw_le : ‖w.val pe.1.asIdeal ^ (pe.2 + 1)‖ ≤ 1 := by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (w.norm_le_one _)
    have hexp_norm : ‖Complex.exp (-(a pe : ℂ) * z)‖ ≤ Real.exp (-a pe * (1 + δ)) := by
      rw [Complex.norm_exp]
      have hre : (-(a pe : ℂ) * z).re = -a pe * z.re := by simp
      rw [hre]; exact Real.exp_le_exp.mpr (by nlinarith [hz', ha_nn])
    have hx_le : (a pe * (δ / 2)) ^ j / (j.factorial : ℝ) ≤ Real.exp (a pe * (δ / 2)) :=
      Real.pow_div_factorial_le_exp _ (by positivity) j
    have ha_pow : a pe ^ j ≤ (j.factorial : ℝ) * (2 / δ) ^ j * Real.exp (a pe * (δ / 2)) := by
      have hfac : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
      have h1 : (a pe * (δ / 2)) ^ j ≤ Real.exp (a pe * (δ / 2)) * (j.factorial : ℝ) :=
        (div_le_iff₀ hfac).mp hx_le
      rw [mul_pow] at h1
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (2 / δ) ^ j)
      have h3 : a pe ^ j * (δ / 2) ^ j * (2 / δ) ^ j = a pe ^ j := by
        rw [mul_assoc, ← mul_pow, show (δ / 2) * (2 / δ) = 1 by field_simp [hδ.ne'],
          one_pow, mul_one]
      rw [h3] at h2
      linarith [show Real.exp (a pe * (δ / 2)) * (j.factorial : ℝ) * (2 / δ) ^ j =
        (j.factorial : ℝ) * (2 / δ) ^ j * Real.exp (a pe * (δ / 2)) by ring]
    have hexp_comb : Real.exp (a pe * (δ / 2)) * Real.exp (-a pe * (1 + δ)) =
        ((1 : ℝ) / (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (1 + δ / 2)) ^ (pe.2 + 1) := by
      rw [← Real.exp_add, show a pe * (δ / 2) + -a pe * (1 + δ) = -a pe * (1 + δ / 2) by ring,
        one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le,
        Real.rpow_def_of_pos hNpos, ← Real.exp_neg]
      congr 1; dsimp only [a]; ring
    dsimp only [F]
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg ha_nn]
    calc Real.log (Ideal.absNorm pe.1.asIdeal) * a pe ^ j * ‖w.val pe.1.asIdeal ^ (pe.2 + 1)‖ *
          ‖Complex.exp (-(a pe : ℂ) * z)‖
        ≤ Real.log (Ideal.absNorm pe.1.asIdeal) *
            ((j.factorial : ℝ) * (2 / δ) ^ j * Real.exp (a pe * (δ / 2))) * 1 *
            Real.exp (-a pe * (1 + δ)) := by
          gcongr
      _ = ((j.factorial : ℝ) * (2 / δ) ^ j) *
            (Real.log (Ideal.absNorm pe.1.asIdeal) *
              (Real.exp (a pe * (δ / 2)) * Real.exp (-a pe * (1 + δ)))) := by ring
      _ = ((j.factorial : ℝ) * (2 / δ) ^ j) *
            (Real.log (Ideal.absNorm pe.1.asIdeal) *
              ((1 : ℝ) / (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (1 + δ / 2)) ^ (pe.2 + 1)) := by
          rw [hexp_comb]
  have hderiv_step (j : ℕ) (pe : HeightOneSpectrum (𝓞 K) × ℕ) (z : ℂ) :
      HasDerivAt (F j pe) (F (j + 1) pe z) z := by
    have h1 : HasDerivAt (fun w : ℂ ↦ -(a pe : ℂ) * w) (-(a pe : ℂ) * 1) z :=
      (hasDerivAt_id z).const_mul (-(a pe : ℂ))
    rw [mul_one] at h1
    have h2 := h1.cexp.const_mul
      ((Real.log (Ideal.absNorm pe.1.asIdeal) : ℂ) * (-(a pe : ℂ)) ^ j *
        w.val pe.1.asIdeal ^ (pe.2 + 1))
    convert h2 using 1
    dsimp only [F]; rw [pow_succ]; ring
  have hind : ∀ j : ℕ, ∀ z ∈ U,
      iteratedDeriv j (fun w' : ℂ ↦
        -logDeriv (LSeries (TauCeti.normCoeff K w.toIdealArithmeticFunction)) w') z =
        ∑' pe : HeightOneSpectrum (𝓞 K) × ℕ, F j pe z := by
    intro j
    induction j with
    | zero => intro z hz; rw [iteratedDeriv_zero]; exact hbase z hz
    | succ j ih =>
      intro z hz
      rw [iteratedDeriv_succ]
      have hev : iteratedDeriv j (fun w' : ℂ ↦
          -logDeriv (LSeries (TauCeti.normCoeff K w.toIdealArithmeticFunction)) w') =ᶠ[𝓝 z]
          (fun w' : ℂ ↦ ∑' pe : HeightOneSpectrum (𝓞 K) × ℕ, F j pe w') :=
        Filter.eventuallyEq_of_mem (hU_open.mem_nhds hz) ih
      rw [hev.deriv_eq]
      obtain ⟨hu, hle⟩ := hdom j
      have hhs := Complex.hasSum_deriv_of_summable_norm hu
        (fun pe ↦ fun w' _ ↦ (hderiv_step j pe w').differentiableAt.differentiableWithinAt)
        hU_open hle hz
      have hcongr : (fun pe : HeightOneSpectrum (𝓞 K) × ℕ ↦ deriv (F j pe) z) =
          fun pe ↦ F (j + 1) pe z := funext fun pe ↦ (hderiv_step j pe z).deriv
      rw [hcongr] at hhs
      exact hhs.tsum_eq.symm
  have hsum_F : Summable (fun pe : HeightOneSpectrum (𝓞 K) × ℕ ↦ F k pe s₀) := by
    obtain ⟨hu, hle⟩ := hdom k
    exact Summable.of_norm (hu.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun pe ↦ hle pe s₀ hs₀_U)
  have hterm_simp (pe : HeightOneSpectrum (𝓞 K) × ℕ) :
      ((-1 : ℂ) ^ k / (k.factorial : ℂ)) * F k pe s₀ =
        (Real.log (Ideal.absNorm pe.1.asIdeal) : ℂ) *
          (((((pe.2 + 1 : ℕ) : ℝ) * Real.log (Ideal.absNorm pe.1.asIdeal)) ^ k /
            (k.factorial : ℝ) : ℝ) : ℂ) *
          (w.val pe.1.asIdeal / (Ideal.absNorm pe.1.asIdeal : ℂ) ^ s₀) ^ (pe.2 + 1) := by
    dsimp only [F]
    rw [hterm_eq, show (-(a pe : ℂ)) ^ k = (-1 : ℂ) ^ k * (a pe : ℂ) ^ k by
      rw [← mul_pow, neg_one_mul]]
    have hneg : ((-1 : ℂ) ^ k) * ((-1 : ℂ) ^ k) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    calc (-1 : ℂ) ^ k / (k.factorial : ℂ) *
          ((Real.log (Ideal.absNorm pe.1.asIdeal) : ℂ) * ((-1 : ℂ) ^ k * (a pe : ℂ) ^ k) *
            w.val pe.1.asIdeal ^ (pe.2 + 1) * Complex.exp (-(a pe : ℂ) * s₀))
        = (((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * (Real.log (Ideal.absNorm pe.1.asIdeal) : ℂ) *
            ((a pe : ℂ) ^ k / (k.factorial : ℂ))) *
            (w.val pe.1.asIdeal ^ (pe.2 + 1) * Complex.exp (-(a pe : ℂ) * s₀)) := by ring
      _ = _ := by rw [hneg, one_mul]; dsimp only [a]; push_cast; ring
  have hsum_out : Summable (fun pe : HeightOneSpectrum (𝓞 K) × ℕ ↦
      (Real.log (Ideal.absNorm pe.1.asIdeal) : ℂ) *
        (((((pe.2 + 1 : ℕ) : ℝ) * Real.log (Ideal.absNorm pe.1.asIdeal)) ^ k /
          (k.factorial : ℝ) : ℝ) : ℂ) *
        (w.val pe.1.asIdeal / (Ideal.absNorm pe.1.asIdeal : ℂ) ^ s₀) ^ (pe.2 + 1)) :=
    (hsum_F.mul_left _).congr hterm_simp
  refine ⟨hsum_out, ?_⟩
  rw [hind k s₀ hs₀_U, ← tsum_mul_left]
  exact tsum_congr hterm_simp

end TauCeti.LFunctions

