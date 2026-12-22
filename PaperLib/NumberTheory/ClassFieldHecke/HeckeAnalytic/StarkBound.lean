/-
Copyright (c) 2026 The PaperLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.HeilbronnStark
public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.StarkQuadratic
public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.StripBounds

import Mathlib.Algebra.Algebra.Shrink
import Mathlib.Algebra.Field.Shrink
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.LSeries.Convergence
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Analytic
import TauCeti.NumberTheory.NumberField.DedekindZeta

/-!
# Stark's Effective Lower Bound for Real Zeros of Dedekind Zeta Functions

This module proves **Part 6** of the global Hecke–Tate / Chebotarev pipeline: Stark's (1974)
effective lower bound on any real zero `β₁ ∈ (0, 1)` of `dedekindZetaC L` for a number field
`L : Type u` in an arbitrary universe, unconditionally from the parametric Hecke–Tate analytic
continuation hypothesis `hHT` on `Type 0`:

* `TauCeti.LFunctions.stark_effective_siegel_bound`: there exists an absolute constant
  `c_Stark > 0` such that every number field `L : Type u` and real zero `β₁ ∈ (0, 1)` of
  `dedekindZetaC L` satisfy
  `c_Stark / ([L : ℚ]! * |d_L| ^ (1 / [L : ℚ]) * log (max |d_L| 3)) ≤ 1 - β₁`.

## Proof Overview

1. Lower `L : Type u` to `L₀ : Type` via `Shrink.{0}` (`finrank`, `discr`, and `dedekindZetaC`
   are preserved under `ℚ`-algebra equivalences).
2. Embed `L₀` into a Galois normal closure `N / ℚ` with `[N : ℚ] ≤ [L : ℚ]!` and
   `|d_N| ≤ |d_L| ^ [N : ℚ]` (`exists_normalClosure_discr_le`), and let `L₁ ≤ N` be the image
   of `L₀`. By Aramata–Brauer (`aramataBrauer_analyticOrderNatAt_le`),
   `1 ≤ ord_{β₁}(ζ_{L₁}) ≤ ord_{β₁}(ζ_N)`.
3. If `1 - β₁ ≥ 1 / 2`, any `c_Stark ≤ 1 / 2` suffices immediately.
4. If `ord_{β₁}(ζ_N) ≥ 2` and `1 - β₁ < 1 / 2`, a sharp real-axis Hadamard inequality at
   `σ = 1 + 2 (1 - β₁)` (avoiding any extraneous `n_N log n_N` conductor loss) gives
   `(6 (1 - β₁))⁻¹ ≤ (Cγ + 2) (log |d_N| + n_N log 3) ≤ 2 (Cγ + 2) n_N log (max |d_L| 3)`.
5. If `ord_{β₁}(ζ_N) = 1`, Heilbronn–Stark descent (`heilbronnStark_quadratic_subfield_descent`)
   produces `E ≤ N` with `[E : ℚ] ≤ 2`, `ζ_E(β₁) = 0`, and `∀ K, ζ_K(β₁) = 0 ↔ E ≤ K`.
   Applying the characterization to `K = L₁` gives `E ≤ L₁`; ruling out `[E : ℚ] = 1` via
   `dedekindZetaC_rat_ne_zero_of_Ioo` gives `[E : ℚ] = 2`. Combining the quadratic discriminant
   tower bound `√|d_E| ≤ |d_L| ^ (1 / [L : ℚ])` (`sqrt_natAbs_discr_le_rpow_of_finrank_eq_two`)
   with Stark's quadratic bound `c_quad / √|d_E| ≤ 1 - β₁` (`stark_quadratic_lower_bound`)
   completes the proof.
-/

public noncomputable section

open Complex ComplexConjugate Filter IsDedekindDomain Metric Set Topology
open scoped BigOperators NumberField Real

namespace TauCeti.LFunctions

open PaperLib.LSeries

/-! ### 1. Analytic Continuation Extraction and Real-Axis Hadamard Bound for `ζ_N` -/

section RealAxisHadamard

private lemma one_le_log_three_stark : (1 : ℝ) ≤ Real.log 3 := by
  have he : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) he

private lemma heckeLFunctionC_one_modulus_one_stark (K : Type) [Field K] [NumberField K] :
    heckeLFunctionC
        (1 : GlobalNumberFields.RayClassCharacter (GlobalNumberFields.Modulus.one K)) =
      dedekindZetaC K := by
  rw [heckeLFunctionC_def, dedekindZetaC_def,
    GlobalNumberFields.RayClassCharacter.toUnitaryIdealWeight_one,
    TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_one]
  congr 1
  funext s
  exact (TauCeti.dedekindZeta_eq_LSeries_normCoeff_one K s).symm

private lemma norm_LSeries_normCoeff_one_le_of_two_le_re (K : Type) [Field K] [NumberField K] :
    ∃ M : ℝ, ∀ s : ℂ, 2 ≤ s.re →
      ‖LSeries (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K)) s‖ ≤ M := by
  have hsum1 : LSeriesSummable (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K)) 2 :=
    (TauCeti.LSeriesSummable_normCoeff_one_iff K (s := (2 : ℂ))).mpr (by norm_num)
  refine ⟨∑' n : ℕ, ‖LSeries.term (TauCeti.normCoeff K 1) 2 n‖, fun s hs ↦ ?_⟩
  have hterm (n : ℕ) :
      ‖LSeries.term (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K)) s n‖ ≤
        ‖LSeries.term (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K)) 2 n‖ := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, norm_div, norm_div,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
      have h1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)
      simpa using div_le_div_of_nonneg_left (norm_nonneg _)
        (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_le_rpow_of_exponent_le h1 hs)
  have hsum_s := hsum1.norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  exact (norm_tsum_le_tsum_norm hsum_s).trans (hsum_s.tsum_le_tsum hterm hsum1.norm)

private lemma re_neg_logDeriv_LSeries_one_nonneg (K : Type) [Field K] [NumberField K]
    {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ (-logDeriv (LSeries (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K)))
      (σ : ℂ)).re := by
  let χ : GlobalNumberFields.RayClassCharacter (GlobalNumberFields.Modulus.one K) := 1
  obtain ⟨_, heq⟩ := re_neg_logDeriv_LSeries_eq_tsum χ.toUnitaryIdealWeight (s := (σ : ℂ))
    (by simpa using hσ)
  rw [GlobalNumberFields.RayClassCharacter.toUnitaryIdealWeight_one,
    TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_one] at heq
  rw [heq]
  refine tsum_nonneg fun pe ↦ ?_
  have hN2 : (2 : ℝ) ≤ (Ideal.absNorm pe.1.asIdeal : ℝ) :=
    TauCeti.two_le_absNorm_asIdeal_real pe.1
  have hNpos : (0 : ℝ) < (Ideal.absNorm pe.1.asIdeal : ℝ) := by linarith
  have hlog_nn : 0 ≤ Real.log (Ideal.absNorm pe.1.asIdeal : ℝ) :=
    Real.log_nonneg (by linarith)
  have hval : (1 : TauCeti.UnitaryIdealWeight K).val pe.1.asIdeal = 1 := by
    rw [← GlobalNumberFields.RayClassCharacter.toUnitaryIdealWeight_one]
    have hgood : Ideal.IsPrimeTo pe.1.asIdeal (GlobalNumberFields.Modulus.one K).support :=
      Ideal.isPrimeTo_asIdeal_iff.mpr (by simp [GlobalNumberFields.Modulus.support_one])
    rw [GlobalNumberFields.RayClassCharacter.val_toUnitaryIdealWeight,
      GlobalNumberFields.RayClassCharacter.toMultiplicativeIdealWeight_apply_of_isPrimeTo _ hgood,
      GlobalNumberFields.RayClassCharacter.onIdeals_apply, MonoidHom.one_apply, Units.val_one]
  rw [hval, ← Complex.ofReal_natCast, ← Complex.ofReal_cpow hNpos.le,
    show (1 : ℂ) / (((Ideal.absNorm pe.1.asIdeal : ℝ) ^ σ : ℝ) : ℂ) =
      ((((Ideal.absNorm pe.1.asIdeal : ℝ) ^ σ)⁻¹ : ℝ) : ℂ) by
      rw [one_div, Complex.ofReal_inv],
    ← Complex.ofReal_pow, Complex.ofReal_re]
  exact mul_nonneg hlog_nn (pow_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hNpos.le _)) _)

private lemma heckeTate_analytic_and_LSeries_stark
    (hHT : ∀ (K : Type) [Field K] [NumberField K] (χ : PrimitiveRayClassCharacter K),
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
        (χ.character = 1 → ∀ s : ℂ, s ≠ 1 → AnalyticAt ℂ (lFunction d) s)) :
    (∀ (K : Type) [Field K] [NumberField K],
      AnalyticOnNhd ℂ (dedekindZetaC K) {(1 : ℂ)}ᶜ) ∧
    (∀ (K : Type) [Field K] [NumberField K] {s : ℂ},
      1 < s.re → dedekindZetaC K s = NumberField.dedekindZeta K s) ∧
    (∀ {K : Type} [Field K] [NumberField K]
      {𝔪 : GlobalNumberFields.Modulus K} {χ : GlobalNumberFields.RayClassCharacter 𝔪},
      χ ≠ 1 → Differentiable ℂ (heckeLFunctionC χ)) ∧
    (∀ {K : Type} [Field K] [NumberField K]
      {𝔪 : GlobalNumberFields.Modulus K} (χ : GlobalNumberFields.RayClassCharacter 𝔪) {s : ℂ},
      1 < s.re → heckeLFunctionC χ s =
        LSeries (TauCeti.normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction) s) := by
  have hprim (K : Type) [Field K] [NumberField K] (χ : PrimitiveRayClassCharacter K) :
      ∃ d : AnalyticLFunctionData,
        lFunction d = heckeLFunctionC χ.character ∧
        (∀ s : ℂ, 1 < s.re → lFunction d s =
          LSeries (TauCeti.normCoeff K χ.character.toUnitaryIdealWeight.toIdealArithmeticFunction)
            s) ∧
        (χ.character ≠ 1 → Differentiable ℂ (lFunction d)) ∧
        (χ.character = 1 → ∀ s : ℂ, s ≠ 1 → AnalyticAt ℂ (lFunction d) s) := by
    obtain ⟨d, _, _, hcoeff, hR, hC, hp_ne, hp_eq, hD, hM, _, _, hdiff, hana⟩ := hHT K χ
    have hp_gt (s : ℂ) (hs : 1 < s.re) : d.polarOrder s = 0 := by
      by_cases h1 : χ.character = 1
      · have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
        have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
        simp [hp_eq h1, Ne.symm hs0, Ne.symm hs1]
      · simp [hp_ne h1]
    have hγ_gt (s : ℂ) (hs : 1 < s.re) : d.gammaFactor s ≠ 0 :=
      gammaFactor_ne_zero_of_re_pos hR hC (zero_lt_one.trans hs)
    refine ⟨d, ?_, ?_, hdiff, hana⟩
    · rw [heckeLFunctionC_def, ← hcoeff]
      exact HasDirichletAgreement.lFunction_eq_meromorphicContinuation hD hM hp_gt hγ_gt
    · intro s hs
      rw [← hcoeff]
      exact HasDirichletAgreement.lFunction_eq_LSeries hD hM hs (hp_gt s hs) (hγ_gt s hs)
  refine ⟨fun K _ _ s hs ↦ ?_, fun K _ _ s hs ↦ ?_, fun {K} _ _ {𝔪} {χ} hχ ↦ ?_,
      fun {K} _ _ {𝔪} χ s hs ↦ ?_⟩
  · obtain ⟨d, hl, _, _, hana⟩ := hprim K (1 : PrimitiveRayClassCharacter K)
    rw [← hl.trans (heckeLFunctionC_one_modulus_one_stark K)]
    exact hana PrimitiveRayClassCharacter.character_one s hs
  · obtain ⟨d, hl, hL, _, _⟩ := hprim K (1 : PrimitiveRayClassCharacter K)
    rw [← hl.trans (heckeLFunctionC_one_modulus_one_stark K), hL s hs,
      PrimitiveRayClassCharacter.character_one,
      GlobalNumberFields.RayClassCharacter.toUnitaryIdealWeight_one,
      TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_one,
      TauCeti.dedekindZeta_eq_LSeries_normCoeff_one]
  · have hprim_ne : (PrimitiveRayClassCharacter.of χ).character ≠ 1 := fun h1 ↦
      hχ (by rw [← PrimitiveRayClassCharacter.induced_character_of χ, h1, map_one])
    obtain ⟨d, hl, _, hdiff, _⟩ := hprim K (PrimitiveRayClassCharacter.of χ)
    have hg_diff : Differentiable ℂ fun z ↦
        heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character z *
          (PrimitiveRayClassCharacter.of χ).character.eulerCorrection 𝔪 z :=
      (hl ▸ hdiff hprim_ne).mul
        ((PrimitiveRayClassCharacter.of χ).character.differentiable_eulerCorrection 𝔪)
    rwa [show heckeLFunctionC χ = _ from funext fun s ↦
      (((meromorphicNFOn_heckeLFunctionC χ
          (Set.mem_univ s)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
        (hg_diff.analyticAt s).meromorphicNFAt).mp
        (heckeLFunctionC_eventuallyEq_primitive χ s)).eq_of_nhds]
  · obtain ⟨d, hl, hL, _, _⟩ := hprim K (PrimitiveRayClassCharacter.of χ)
    rw [heckeLFunctionC_eq_primitive χ hs, ← hl, hL s hs,
      ← GlobalNumberFields.RayClassCharacter.LSeries_induced
        (PrimitiveRayClassCharacter.conductor_of_dvd χ) _ hs,
      PrimitiveRayClassCharacter.induced_character_of]

/-- Sharp real-axis Hadamard lower/upper inequality for `dedekindZetaC N` at `s = (σ : ℂ)` with
`1 < σ ≤ 2`, retaining the multiplicity `ord_{β₁}(ζ_N)` without any `n_N log n_N` loss. -/
private lemma dedekindZeta_real_hadamard_bound
    (N : Type) [Field N] [NumberField N]
    {d : AnalyticLFunctionData}
    (hdeg : d.degree = Module.finrank ℚ N)
    (hcond : (d.conductor : ℕ) = (NumberField.discr N).natAbs *
      Ideal.absNorm (1 : PrimitiveRayClassCharacter N).conductor.finitePart)
    (hcoeff : d.coeff = TauCeti.normCoeff N
      (1 : PrimitiveRayClassCharacter N).character.toUnitaryIdealWeight.toIdealArithmeticFunction)
    (hR : ∀ μ ∈ d.gammaR, μ = 0 ∨ μ = 1) (hC : ∀ ν ∈ d.gammaC, ν = 0)
    (hP1 : d.polarOrder = Finsupp.single 0 1 + Finsupp.single 1 1)
    (hD : d.HasDirichletAgreement) (hM : d.HasMeromorphicContinuation)
    (hFE : d.HasFunctionalEquation) (hFO : d.IsFiniteOrder)
    (hL1 : ∀ s : ℂ, s ≠ 1 → AnalyticAt ℂ (lFunction d) s)
    {Cγ : ℝ} (hCγ_pos : 0 < Cγ)
    (hCγ : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 3 →
      ‖logDeriv d.gammaFactor s‖ ≤ Cγ * (d.degree : ℝ) * Real.log (|s.im| + 3))
    {β₁ σ : ℝ} (hβ0 : 0 < β₁) (hβ1 : β₁ < 1) (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) :
    (analyticOrderNatAt (dedekindZetaC N) (β₁ : ℂ) : ℝ) * (σ - β₁)⁻¹ ≤
      (σ - 1)⁻¹ + (Cγ + 2) * (Real.log ((NumberField.discr N).natAbs : ℝ) +
        (Module.finrank ℚ N : ℝ) * Real.log 3) := by
  have hcond_eq : (d.conductor : ℕ) = (NumberField.discr N).natAbs := by
    rw [hcond]; simp
  have hcoeff1 : d.coeff = TauCeti.normCoeff N (1 : TauCeti.IdealArithmeticFunction N) := by
    rw [hcoeff, PrimitiveRayClassCharacter.character_one,
      GlobalNumberFields.RayClassCharacter.toUnitaryIdealWeight_one,
      TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_one]
  have hpole_ne : ∀ z : ℂ, z ≠ 0 → z ≠ 1 → d.polarOrder z = 0 := fun z hz0 hz1 ↦ by
    rw [hP1, add_apply, Finsupp.single_eq_of_ne hz0, Finsupp.single_eq_of_ne hz1, add_zero]
  have hpole_gt : ∀ z : ℂ, 1 < z.re → d.polarOrder z = 0 := fun z hz ↦
    hpole_ne z (fun h ↦ by subst h; norm_num at hz) (fun h ↦ by subst h; norm_num at hz)
  have hL_eq_dir : ∀ z : ℂ, 1 < z.re → lFunction d z = LSeries d.coeff z := fun z hz ↦
    HasDirichletAgreement.lFunction_eq_LSeries hD hM hz (hpole_gt z hz)
      (gammaFactor_ne_zero_of_re_pos hR hC (zero_lt_one.trans hz))
  have hL_eq_zetaC : lFunction d = dedekindZetaC N := by
    rw [← heckeLFunctionC_one_modulus_one_stark N, heckeLFunctionC_def,
      ← PrimitiveRayClassCharacter.character_one, ← hcoeff]
    exact HasDirichletAgreement.lFunction_eq_meromorphicContinuation hD hM hpole_gt
      (fun z hz ↦ gammaFactor_ne_zero_of_re_pos hR hC (zero_lt_one.trans hz))
  have hne_ge1 : ∀ z : ℂ, 1 ≤ z.re → d.entireCompletion z ≠ 0 := fun z hz ↦ by
    rcases eq_or_ne z 1 with rfl | hz1
    · exact hM.entireCompletion_ne_zero_of_pole (by rw [hP1]; simp)
    · have hzp : d.polarOrder z = 0 := hpole_ne z (fun h ↦ by subst h; norm_num at hz) hz1
      have hzγ : d.gammaFactor z ≠ 0 := gammaFactor_ne_zero_of_re_pos hR hC (by linarith)
      have hzL : lFunction d z ≠ 0 := by
        rcases hz.eq_or_lt with hre1 | hre_gt
        · refine TauCeti.ne_zero_of_eqOn_dedekindZeta (K := N) hre1.symm hz1
            (hL1 z hz1).differentiableAt fun w hw ↦ ?_
          rw [hL_eq_dir w hw, hcoeff1, TauCeti.dedekindZeta_eq_LSeries_normCoeff_one]
        · rw [hL_eq_dir z hre_gt, hcoeff1, ← TauCeti.dedekindZeta_eq_LSeries_normCoeff_one]
          exact TauCeti.dedekindZeta_ne_zero_of_one_lt_re hre_gt
      rw [hM.entireCompletion_eq hzp,
        HasMeromorphicContinuation.completed_eq_mul_lFunction hM hzp hzγ]
      have hpoly_ne : d.polarPolynomial.eval z ≠ 0 := by
        rwa [Ne, d.polarPolynomial_eval_eq_zero_iff, not_not]
      have hN0 : ((d.conductor : ℕ) : ℂ) ^ (z / 2) ≠ 0 :=
        Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr d.conductor.ne_zero))
      exact mul_ne_zero hpoly_ne (mul_ne_zero (mul_ne_zero hN0 hzγ) hzL)
  have hne_le0 : ∀ z : ℂ, z.re ≤ 0 → d.entireCompletion z ≠ 0 := fun _ hz ↦
    hFE.entireCompletion_ne_zero_of_re_nonpos hM hne_ge1 hz
  have hord := orderLE_entireCompletion_one hR hC hD hM hFE hFO
    (fun z hz ↦ hpole_gt z (by linarith)) (hcoeff1 ▸ norm_LSeries_normCoeff_one_le_of_two_le_re N)
  have h0 : d.entireCompletion 0 ≠ 0 := hne_le0 0 (by simp)
  have hzeros : ∀ ρ : ℂ, d.entireCompletion ρ = 0 → 0 < ρ.re ∧ ρ.re < 1 := fun ρ hρ ↦
    ⟨by by_contra hle; push Not at hle; exact hne_le0 ρ hle hρ,
     by by_contra hge; push Not at hge; exact hne_ge1 ρ hge hρ⟩
  obtain ⟨hsum, hre_had⟩ := re_logDeriv_entireCompletion_eq_tsum hM hFE hord h0
    (fun ρ hρ ↦ ⟨(hzeros ρ hρ).1.le, (hzeros ρ hρ).2.le⟩)
    (hne_ge1 (σ : ℂ) (by simpa using hσ1.le))
  have hnonneg : ∀ ρ : ℂ,
      0 ≤ (analyticOrderNatAt d.entireCompletion ρ : ℝ) * (((σ : ℂ) - ρ)⁻¹).re := fun ρ ↦ by
    by_cases hρ0 : d.entireCompletion ρ = 0
    · rw [Complex.inv_re]
      exact mul_nonneg (Nat.cast_nonneg _)
        (div_nonneg (by simp; linarith [(hzeros ρ hρ0).2]) (Complex.normSq_nonneg _))
    · have hord0 : analyticOrderNatAt d.entireCompletion ρ = 0 := by
        rw [analyticOrderNatAt,
          (hM.differentiable_entireCompletion.analyticAt ρ).analyticOrderAt_eq_zero.mpr hρ0]
        simp
      simp [hord0]
  have hord_eq : analyticOrderNatAt d.entireCompletion (β₁ : ℂ) =
      analyticOrderNatAt (dedekindZetaC N) (β₁ : ℂ) := by
    have hβ0' : (β₁ : ℂ) ≠ 0 := fun h ↦ hβ0.ne' (Complex.ofReal_inj.mp (by simpa using h))
    have hβ1' : (β₁ : ℂ) ≠ 1 := fun h ↦ hβ1.ne (Complex.ofReal_inj.mp (by simpa using h))
    have hβp : d.polarOrder (β₁ : ℂ) = 0 := hpole_ne (β₁ : ℂ) hβ0' hβ1'
    have hβγ : d.gammaFactor (β₁ : ℂ) ≠ 0 := gammaFactor_ne_zero_of_re_pos hR hC (by simpa)
    have hN0 : ((d.conductor : ℕ) : ℂ) ^ ((β₁ : ℂ) / 2) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr d.conductor.ne_zero))
    have hpoly_ne : d.polarPolynomial.eval (β₁ : ℂ) ≠ 0 := by
      rwa [Ne, d.polarPolynomial_eval_eq_zero_iff, not_not]
    let u : ℂ → ℂ := fun z ↦
      d.polarPolynomial.eval z * (((d.conductor : ℕ) : ℂ) ^ (z / 2) * d.gammaFactor z)
    have hcpow_an : AnalyticAt ℂ (fun z : ℂ ↦ ((d.conductor : ℕ) : ℂ) ^ (z / 2)) (β₁ : ℂ) :=
      ((differentiable_id.div_const 2).const_cpow
        (Or.inl (Nat.cast_ne_zero.mpr d.conductor.ne_zero))).analyticAt (β₁ : ℂ)
    have hu_an : AnalyticAt ℂ u (β₁ : ℂ) :=
      (AnalyticOnNhd.eval_polynomial d.polarPolynomial (β₁ : ℂ) trivial).mul
        (hcpow_an.mul (d.analyticAt_gammaFactor hβγ))
    have hu_ne : u (β₁ : ℂ) ≠ 0 := mul_ne_zero hpoly_ne (mul_ne_zero hN0 hβγ)
    have hev_p : ∀ᶠ z in 𝓝 (β₁ : ℂ), d.polarOrder z = 0 := by
      have hopen : IsOpen ((d.polarOrder.support : Set ℂ)ᶜ) :=
        d.polarOrder.support.finite_toSet.isClosed.isOpen_compl
      filter_upwards [hopen.mem_nhds (by simp [hβp])] with z hz; simpa using hz
    have hev_γ : ∀ᶠ z in 𝓝 (β₁ : ℂ), d.gammaFactor z ≠ 0 :=
      (d.analyticAt_gammaFactor hβγ).continuousAt.eventually_ne hβγ
    have hev : d.entireCompletion =ᶠ[𝓝 (β₁ : ℂ)] fun z ↦ u z * lFunction d z := by
      filter_upwards [hev_p, hev_γ] with z hzp hzγ
      rw [hM.entireCompletion_eq hzp,
        HasMeromorphicContinuation.completed_eq_mul_lFunction hM hzp hzγ]
      dsimp only [u]; ring
    have hE_ord : analyticOrderAt d.entireCompletion (β₁ : ℂ) =
        analyticOrderAt (lFunction d) (β₁ : ℂ) := by
      rw [analyticOrderAt_congr hev,
        show (fun z ↦ u z * lFunction d z) = u * lFunction d from rfl,
        analyticOrderAt_mul hu_an (hL1 (β₁ : ℂ) hβ1'),
        hu_an.analyticOrderAt_eq_zero.mpr hu_ne, zero_add]
    simp only [analyticOrderNatAt, hE_ord, hL_eq_zetaC]
  have hterm_le : (analyticOrderNatAt (dedekindZetaC N) (β₁ : ℂ) : ℝ) * (σ - β₁)⁻¹ ≤
      (deriv d.entireCompletion (σ : ℂ) / d.entireCompletion (σ : ℂ)).re := by
    rw [hre_had, ← hord_eq]
    have hre_inv : ((((σ : ℂ) - (β₁ : ℂ))⁻¹)).re = (σ - β₁)⁻¹ := by
      rw [← Complex.ofReal_sub, ← Complex.ofReal_inv, Complex.ofReal_re]
    rw [← hre_inv]
    exact hsum.le_tsum (β₁ : ℂ) fun ρ _ ↦ hnonneg ρ
  have hσp : d.polarOrder (σ : ℂ) = 0 := hpole_gt (σ : ℂ) (by simpa)
  have hσγ : d.gammaFactor (σ : ℂ) ≠ 0 := gammaFactor_ne_zero_of_re_pos hR hC (by simp; linarith)
  have hLσ_eq : lFunction d =ᶠ[𝓝 (σ : ℂ)] LSeries d.coeff := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by simpa : (1 : ℝ) < (σ : ℂ).re)] with z hz
    exact hL_eq_dir z hz
  have hLσ_ne : lFunction d (σ : ℂ) ≠ 0 := by
    rw [hLσ_eq.eq_of_nhds, hcoeff1, ← TauCeti.dedekindZeta_eq_LSeries_normCoeff_one]
    exact TauCeti.dedekindZeta_ne_zero_of_one_lt_re (by simpa)
  have hdecomp := logDeriv_entireCompletion_eq_add_logDeriv_lFunction hM hσp hσγ hLσ_ne
  rw [show logDeriv (lFunction d) (σ : ℂ) = logDeriv (LSeries d.coeff) (σ : ℂ) by
    rw [logDeriv_apply, logDeriv_apply, hLσ_eq.deriv_eq, hLσ_eq.eq_of_nhds]] at hdecomp
  have hre_decomp := congrArg Complex.re hdecomp
  rw [logDeriv_apply] at hre_decomp
  have hpolar_re : (∑ p ∈ d.polarOrder.support, (d.polarOrder p : ℂ) / ((σ : ℂ) - p)).re ≤
      (σ - 1)⁻¹ + 1 := by
    rw [hP1]
    have hsupp : (Finsupp.single (0 : ℂ) 1 + Finsupp.single (1 : ℂ) 1).support = {0, 1} := by
      ext p
      simp only [Finsupp.mem_support_iff, FunLike.coe_add, Pi.add_apply, Finsupp.single_apply,
        Finset.mem_insert, Finset.mem_singleton]
      by_cases hp0 : p = 0 <;> by_cases hp1 : p = 1 <;> simp [hp0, hp1, Ne.symm]
    rw [hsupp, Finset.sum_pair (by norm_num : (0 : ℂ) ≠ 1)]
    simp only [FunLike.coe_add, Pi.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by norm_num : (0 : ℂ) ≠ 1),
      Finsupp.single_eq_of_ne (by norm_num : (1 : ℂ) ≠ 0), add_zero, zero_add, Nat.cast_one,
      sub_zero, one_div, Complex.add_re]
    rw [← Complex.ofReal_inv, Complex.ofReal_re, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      ← Complex.ofReal_inv, Complex.ofReal_re]
    have hσinv : σ⁻¹ ≤ 1 := by rw [inv_le_one₀ (by linarith)]; exact hσ1.le
    linarith
  have hγ_re : (logDeriv d.gammaFactor (σ : ℂ)).re ≤
      Cγ * (Module.finrank ℚ N : ℝ) * Real.log 3 := by
    calc (logDeriv d.gammaFactor (σ : ℂ)).re
        ≤ ‖logDeriv d.gammaFactor (σ : ℂ)‖ := Complex.re_le_norm _
      _ ≤ Cγ * (d.degree : ℝ) * Real.log (|(σ : ℂ).im| + 3) :=
          hCγ (σ : ℂ) (by simp; linarith) (by simp; linarith)
      _ = Cγ * (Module.finrank ℚ N : ℝ) * Real.log 3 := by simp [hdeg]
  have hdir_nonpos : (logDeriv (LSeries d.coeff) (σ : ℂ)).re ≤ 0 := by
    have hnn := re_neg_logDeriv_LSeries_one_nonneg N hσ1
    rw [← hcoeff1, Complex.neg_re] at hnn
    linarith
  have h1_le : (1 : ℝ) ≤ (Module.finrank ℚ N : ℝ) * Real.log 3 := by
    have hn1 : (1 : ℝ) ≤ (Module.finrank ℚ N : ℝ) := Nat.one_le_cast.mpr Module.finrank_pos
    nlinarith [one_le_log_three_stark]
  have hlogN_nn : 0 ≤ Real.log ((NumberField.discr N).natAbs : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero N)))
  simp only [Complex.add_re, Complex.div_ofNat_re, Complex.ofReal_re, hcond_eq] at hre_decomp
  nlinarith

private lemma deriv_ne_zero_of_analyticOrderNatAt_eq_one_stark {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hfz : f z = 0) (hntop : analyticOrderAt f z ≠ ⊤)
    (h1 : analyticOrderNatAt f z = 1) : deriv f z ≠ 0 := by
  intro hd0
  have hord_f : analyticOrderAt f z = 1 := by
    cases ho : analyticOrderAt f z with
    | top => exact absurd ho hntop
    | coe n => simp only [analyticOrderNatAt, ho, ENat.toNat_natCast] at h1; simp [h1]
  have hderiv_ord := hf.analyticOrderAt_deriv_add_one
  simp only [hfz, sub_zero, hord_f] at hderiv_ord
  have hderiv_pos : 1 ≤ analyticOrderAt (deriv f) z :=
    Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr (by
      rw [Ne, hf.deriv.analyticOrderAt_eq_zero]; exact not_not.mpr hd0))
  have hge2 : (2 : ℕ∞) ≤ analyticOrderAt (deriv f) z + 1 := by
    simpa [one_add_one_eq_two, add_comm] using add_le_add_right hderiv_pos 1
  exact absurd (hderiv_ord ▸ hge2) (by decide)

end RealAxisHadamard

/-! ### 2. Stark's Effective Lower Bound for Real Zeros of `dedekindZetaC L` -/

section StarkBound

/-- **Part 6 Master Theorem (Stark's 1974 effective lower bound on real zeros of `dedekindZetaC`)**,
universe-polymorphic in `L : Type u`, proved unconditionally from the parametric Hecke–Tate
analytic continuation hypothesis `hHT` on `Type 0`. -/
theorem stark_effective_siegel_bound.{u}
    (hHT : ∀ (K : Type) [Field K] [NumberField K] (χ : PrimitiveRayClassCharacter K),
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
        (χ.character = 1 → ∀ s : ℂ, s ≠ 1 → AnalyticAt ℂ (lFunction d) s)) :
    ∃ c_Stark : ℝ, 0 < c_Stark ∧
      ∀ (L : Type u) [Field L] [NumberField L] (β₁ : ℝ),
        0 < β₁ → β₁ < 1 → dedekindZetaC L (β₁ : ℂ) = 0 →
          c_Stark / ((Nat.factorial (Module.finrank ℚ L) : ℝ) *
            ((NumberField.discr L).natAbs : ℝ) ^ (1 / (Module.finrank ℚ L : ℝ)) *
            Real.log (max ((NumberField.discr L).natAbs : ℝ) 3)) ≤ 1 - β₁ := by
  obtain ⟨hζ_ana, hζ_eq, hL_diff, hL_eq⟩ := heckeTate_analytic_and_LSeries_stark hHT
  obtain ⟨Cγ, hCγ_pos, hCγ_all⟩ := norm_logDeriv_gammaFactor_le
  obtain ⟨c_quad, hc_quad_pos, hquad_bound⟩ := stark_quadratic_lower_bound
  let c_Stark : ℝ := min (min (1 / 2 : ℝ) c_quad) (12 * (Cγ + 2))⁻¹
  have hc_pos : 0 < c_Stark := by dsimp only [c_Stark]; positivity
  refine ⟨c_Stark, hc_pos, fun L _ _ β₁ hβ0 hβ1 hzL ↦ ?_⟩
  -- Basic lower bounds on the denominator factors.
  set nL : ℕ := Module.finrank ℚ L
  set dL : ℕ := (NumberField.discr L).natAbs
  set denom : ℝ := (Nat.factorial nL : ℝ) * ((dL : ℝ) ^ (1 / (nL : ℝ))) * Real.log (max (dL : ℝ) 3)
  have hdL_pos : 0 < dL := Int.natAbs_pos.mpr (NumberField.discr_ne_zero L)
  have hdL_ge1 : (1 : ℝ) ≤ (dL : ℝ) := Nat.one_le_cast.mpr hdL_pos
  have hfac_ge1 : (1 : ℝ) ≤ (Nat.factorial nL : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos nL)
  have hrpow_ge1 : (1 : ℝ) ≤ (dL : ℝ) ^ (1 / (nL : ℝ)) :=
    Real.one_le_rpow hdL_ge1 (by positivity)
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (max (dL : ℝ) 3) :=
    one_le_log_three_stark.trans (Real.log_le_log (by norm_num) (le_max_right _ _))
  have hdenom_ge1 : 1 ≤ denom := by
    dsimp only [denom]
    have h12 : 1 ≤ (Nat.factorial nL : ℝ) * (dL : ℝ) ^ (1 / (nL : ℝ)) := by nlinarith
    nlinarith
  have hdenom_pos : 0 < denom := by linarith
  -- Step 3: Trivial case `1 / 2 ≤ 1 - β₁`.
  by_cases hhalf : (1 / 2 : ℝ) ≤ 1 - β₁
  · have hc_half : c_Stark ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
    calc c_Stark / denom ≤ c_Stark / 1 := div_le_div_of_nonneg_left hc_pos.le zero_lt_one hdenom_ge1
      _ = c_Stark := div_one c_Stark
      _ ≤ 1 - β₁ := hc_half.trans hhalf
  push Not at hhalf
  -- Step 0: Lower `L : Type u` to `L₀ : Type`.
  let _ : Small.{0} L := small_of_injective (Module.finBasis ℚ L).repr.injective
  let L₀ : Type := Shrink.{0} L
  let eL : L₀ ≃ₐ[ℚ] L := Shrink.algEquiv.{0} ℚ L
  let _ : NumberField L₀ :=
    { to_charZero := RingHom.charZero eL.toRingHom
      to_finiteDimensional := Module.Finite.equiv eL.symm.toLinearEquiv }
  have hfin_L₀ : Module.finrank ℚ L₀ = nL := eL.toLinearEquiv.finrank_eq
  have hdiscr_L₀ : (NumberField.discr L₀).natAbs = dL := by
    rw [NumberField.discr_eq_discr_of_algEquiv L₀ eL]
  have hzeta_L₀ : dedekindZetaC L₀ (β₁ : ℂ) = 0 := by
    rw [dedekindZetaC_eq_of_ringEquiv eL.toRingEquiv]; exact hzL
  -- Step 2: Embed `L₀` into its Galois normal closure `N / ℚ`.
  obtain ⟨N, _, _, _, _, hdegN_le, hdiscrN_le⟩ := exists_normalClosure_discr_le L₀
  let L₁ : IntermediateField ℚ N := (IsScalarTower.toAlgHom ℚ L₀ N).fieldRange
  let eL₁ : L₀ ≃ₐ[ℚ] L₁ := (IsScalarTower.toAlgHom ℚ L₀ N).equivFieldRange
  have hzeta_L₁ : dedekindZetaC L₁ (β₁ : ℂ) = 0 := by
    rw [← dedekindZetaC_eq_of_ringEquiv eL₁.toRingEquiv]; exact hzeta_L₀
  have hβne1 : (β₁ : ℂ) ≠ 1 := fun h ↦ hβ1.ne (Complex.ofReal_inj.mp (by simpa using h))
  have hL₁_two_ne : dedekindZetaC L₁ 2 ≠ 0 := by
    rw [hζ_eq L₁ (by norm_num)]
    exact TauCeti.dedekindZeta_ne_zero_of_one_lt_re (by norm_num)
  have hordL₁_ge1 : 1 ≤ analyticOrderNatAt (dedekindZetaC L₁) (β₁ : ℂ) := by
    have hntop := analyticOrderAt_ne_top_of_apply_two_ne_zero (hζ_ana L₁) hL₁_two_ne hβ1
    have hne0 : analyticOrderAt (dedekindZetaC L₁) (β₁ : ℂ) ≠ 0 := by
      rw [Ne, (hζ_ana L₁ (β₁ : ℂ) hβne1).analyticOrderAt_eq_zero]
      exact not_not.mpr hzeta_L₁
    cases ho : analyticOrderAt (dedekindZetaC L₁) (β₁ : ℂ) with
    | top => exact absurd ho hntop
    | coe k =>
      simp only [analyticOrderNatAt, ho, ENat.toNat_natCast]
      exact Nat.pos_of_ne_zero fun hk ↦ hne0 (by simp [ho, hk])
  have hordN_ge1 : 1 ≤ analyticOrderNatAt (dedekindZetaC N) (β₁ : ℂ) :=
    hordL₁_ge1.trans (aramataBrauer_analyticOrderNatAt_le ℚ N hζ_ana hζ_eq hL_diff hL_eq hβ0 hβ1 L₁)
  -- Split on whether `β₁` is a multiple zero (`≥ 2`) or a simple zero (`= 1`) of `ζ_N`.
  by_cases hmult : 2 ≤ analyticOrderNatAt (dedekindZetaC N) (β₁ : ℂ)
  · -- Step 4: Multiple zero case via the sharp real-axis Hadamard bound at `σ = 1 + 2 (1 - β₁)`.
    obtain ⟨d, hdeg, hcond, hcoeff, hR, hC, _, hP1, hD, hM, hFE, hFO, _, hL1⟩ :=
      hHT N (1 : PrimitiveRayClassCharacter N)
    set σ : ℝ := 1 + 2 * (1 - β₁)
    have h1β_pos : 0 < 1 - β₁ := sub_pos.mpr hβ1
    have hσ1 : 1 < σ := by dsimp only [σ]; linarith
    have hσ2 : σ ≤ 2 := by dsimp only [σ]; linarith
    have hhad := dedekindZeta_real_hadamard_bound N hdeg hcond hcoeff hR hC
      (hP1 PrimitiveRayClassCharacter.character_one) hD hM hFE hFO
      (hL1 PrimitiveRayClassCharacter.character_one) hCγ_pos (hCγ_all d hR hC).1 hβ0 hβ1 hσ1 hσ2
    have hlhs_ge : (6 * (1 - β₁))⁻¹ ≤
        (analyticOrderNatAt (dedekindZetaC N) (β₁ : ℂ) : ℝ) * (σ - β₁)⁻¹ - (σ - 1)⁻¹ := by
      have h2 : (2 : ℝ) ≤ (analyticOrderNatAt (dedekindZetaC N) (β₁ : ℂ) : ℝ) :=
        Nat.ofNat_le_cast.mpr hmult
      have hσβ_pos : 0 < σ - β₁ := by dsimp only [σ]; linarith
      have hmul2 : (2 : ℝ) * (σ - β₁)⁻¹ ≤
          (analyticOrderNatAt (dedekindZetaC N) (β₁ : ℂ) : ℝ) * (σ - β₁)⁻¹ :=
        mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr hσβ_pos.le)
      have hid : (2 : ℝ) * (σ - β₁)⁻¹ - (σ - 1)⁻¹ = (6 * (1 - β₁))⁻¹ := by
        have hσβ : σ - β₁ = 3 * (1 - β₁) := by dsimp only [σ]; ring
        have hσ1' : σ - 1 = 2 * (1 - β₁) := by dsimp only [σ]; ring
        rw [hσβ, hσ1']
        field_simp [h1β_pos.ne']
        ring
      linarith
    have hdiscrN_pos : 0 < (NumberField.discr N).natAbs :=
      Int.natAbs_pos.mpr (NumberField.discr_ne_zero N)
    have hlog_discrN : Real.log ((NumberField.discr N).natAbs : ℝ) ≤
        (Module.finrank ℚ N : ℝ) * Real.log (max (dL : ℝ) 3) := by
      have hle_cast : ((NumberField.discr N).natAbs : ℝ) ≤ (dL : ℝ) ^ Module.finrank ℚ N := by
        rw [← hdiscr_L₀]; exact_mod_cast hdiscrN_le
      calc Real.log ((NumberField.discr N).natAbs : ℝ)
          ≤ Real.log ((dL : ℝ) ^ Module.finrank ℚ N) :=
            Real.log_le_log (Nat.cast_pos.mpr hdiscrN_pos) hle_cast
        _ = (Module.finrank ℚ N : ℝ) * Real.log (dL : ℝ) := Real.log_pow _ _
        _ ≤ (Module.finrank ℚ N : ℝ) * Real.log (max (dL : ℝ) 3) :=
            mul_le_mul_of_nonneg_left
              (Real.log_le_log (Nat.cast_pos.mpr hdL_pos) (le_max_left _ _)) (Nat.cast_nonneg _)
    have hlog3_le : (Module.finrank ℚ N : ℝ) * Real.log 3 ≤
        (Module.finrank ℚ N : ℝ) * Real.log (max (dL : ℝ) 3) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) (le_max_right _ _))
        (Nat.cast_nonneg _)
    have hdegN_real : (Module.finrank ℚ N : ℝ) ≤ (Nat.factorial nL : ℝ) := by
      rw [← hfin_L₀]; exact_mod_cast hdegN_le
    have hdegN_denom : (Module.finrank ℚ N : ℝ) * Real.log (max (dL : ℝ) 3) ≤ denom := by
      dsimp only [denom]
      have h1 : (Module.finrank ℚ N : ℝ) ≤
          (Nat.factorial nL : ℝ) * (dL : ℝ) ^ (1 / (nL : ℝ)) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ N)]
      exact mul_le_mul_of_nonneg_right h1 (by linarith)
    have hinv_le : (6 * (1 - β₁))⁻¹ ≤ 2 * (Cγ + 2) * denom := by nlinarith
    have hbound_mult : (12 * (Cγ + 2))⁻¹ / denom ≤ 1 - β₁ := by
      rw [div_le_iff₀ hdenom_pos]
      have hmul := mul_le_mul_of_nonneg_right hinv_le (by positivity : (0 : ℝ) ≤ 6 * (1 - β₁))
      rw [inv_mul_cancel₀ (by positivity : 6 * (1 - β₁) ≠ 0)] at hmul
      have h12_pos : 0 < 12 * (Cγ + 2) := by positivity
      have hmul' : 1 ≤ (12 * (Cγ + 2)) * ((1 - β₁) * denom) := by linarith
      exact (inv_le_iff_one_le_mul₀' h12_pos).mpr hmul'
    exact (div_le_div_of_nonneg_right (min_le_right _ _) hdenom_pos.le).trans hbound_mult
  · -- Step 5: Simple zero case (`ord_{β₁}(ζ_N) = 1`) via Heilbronn–Stark descent.
    have hordN_eq1 : analyticOrderNatAt (dedekindZetaC N) (β₁ : ℂ) = 1 := by omega
    have hN_two_ne : dedekindZetaC N 2 ≠ 0 := by
      rw [hζ_eq N (by norm_num)]
      exact TauCeti.dedekindZeta_ne_zero_of_one_lt_re (by norm_num)
    have hN_ntop : analyticOrderAt (dedekindZetaC N) (β₁ : ℂ) ≠ ⊤ :=
      analyticOrderAt_ne_top_of_apply_two_ne_zero (hζ_ana N) hN_two_ne hβ1
    have hzN : dedekindZetaC N (β₁ : ℂ) = 0 := by
      by_contra hne
      have h0 : analyticOrderNatAt (dedekindZetaC N) (β₁ : ℂ) = 0 := by
        rw [analyticOrderNatAt, (hζ_ana N (β₁ : ℂ) hβne1).analyticOrderAt_eq_zero.mpr hne]; simp
      omega
    have hsimpleN : deriv (dedekindZetaC N) (β₁ : ℂ) ≠ 0 :=
      deriv_ne_zero_of_analyticOrderNatAt_eq_one_stark (hζ_ana N (β₁ : ℂ) hβne1) hzN hN_ntop
        hordN_eq1
    obtain ⟨E, hdegE_le2, hzE, hcharE⟩ :=
      heilbronnStark_quadratic_subfield_descent ℚ N hζ_ana hζ_eq hL_diff hL_eq hβ0 hβ1 hzN
        hsimpleN
    have hEL₁ : E ≤ L₁ := (hcharE L₁).mp hzeta_L₁
    have hdegE_ne1 : Module.finrank ℚ E ≠ 1 := by
      intro hdegE1
      have hsurj : Function.Surjective (Algebra.linearMap ℚ E) :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := Algebra.linearMap ℚ E)
          (by rw [Module.finrank_self, hdegE1])).mp (algebraMap ℚ E).injective
      have hbij : Function.Bijective (Algebra.ofId ℚ E) := ⟨(algebraMap ℚ E).injective, hsurj⟩
      let eQE : ℚ ≃ₐ[ℚ] E := AlgEquiv.ofBijective (Algebra.ofId ℚ E) hbij
      have hzQ : dedekindZetaC ℚ (β₁ : ℂ) = 0 := by
        rw [dedekindZetaC_eq_of_ringEquiv eQE.toRingEquiv]; exact hzE
      exact dedekindZetaC_rat_ne_zero_of_Ioo hβ0 hβ1 hzQ
    have hdegE2 : Module.finrank ℚ E = 2 := by
      have hpos : 0 < Module.finrank ℚ E := Module.finrank_pos
      omega
    let _ : Algebra E L₁ := (IntermediateField.inclusion hEL₁).toRingHom.toAlgebra
    have hsqrt_le : Real.sqrt ((NumberField.discr E).natAbs : ℝ) ≤
        ((NumberField.discr L₁).natAbs : ℝ) ^ ((Module.finrank ℚ L₁ : ℝ)⁻¹) :=
      sqrt_natAbs_discr_le_rpow_of_finrank_eq_two E L₁ hdegE2
    have hdiscr_L₁ : (NumberField.discr L₁).natAbs = dL := by
      rw [← NumberField.discr_eq_discr_of_algEquiv L₀ eL₁, hdiscr_L₀]
    have hfin_L₁ : Module.finrank ℚ L₁ = nL := by
      rw [← eL₁.toLinearEquiv.finrank_eq, hfin_L₀]
    rw [hdiscr_L₁, hfin_L₁, ← one_div] at hsqrt_le
    have hsqrt_pos : 0 < Real.sqrt ((NumberField.discr E).natAbs : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero E)))
    have hsqrt_le_denom : Real.sqrt ((NumberField.discr E).natAbs : ℝ) ≤ denom := by
      dsimp only [denom]
      have h1 : (dL : ℝ) ^ (1 / (nL : ℝ)) ≤
          (Nat.factorial nL : ℝ) * (dL : ℝ) ^ (1 / (nL : ℝ)) := by nlinarith
      nlinarith
    have hquad_E := hquad_bound E hdegE2 β₁ hβ0 hβ1 hzE
    have hc_quad_le : c_Stark ≤ c_quad := (min_le_left _ _).trans (min_le_right _ _)
    calc c_Stark / denom ≤ c_quad / denom :=
          div_le_div_of_nonneg_right hc_quad_le hdenom_pos.le
      _ ≤ c_quad / Real.sqrt ((NumberField.discr E).natAbs : ℝ) :=
          div_le_div_of_nonneg_left hc_quad_pos.le hsqrt_pos hsqrt_le_denom
      _ ≤ 1 - β₁ := hquad_E

end StarkBound

end TauCeti.LFunctions
