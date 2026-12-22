/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.WassersteinDRO.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Finite-Dimensional Strong Duality for Wasserstein Ambiguity Balls

Reusable duality theory for the worst-case expectation problem over a 1-Wasserstein
ambiguity ball centered at a finitely weighted empirical distribution
`P₀ = MeasureTheory.finiteProbMeasure ξHat w` (Mohajerin Esfahani–Kuhn, *Data-driven
distributionally robust optimization using the Wasserstein metric*, Theorem 4.2):

1. **Moment and linear-growth integrability**: probability measures inside
   `ChanceConstrained.wassersteinAmbiguityBall 1 S P₀ ε` inherit finite first moments from
   `P₀`, making any measurable function `f` of linear growth on `S` integrable throughout the
   ambiguity ball and making the worst-case primal supremum bounded above.
2. **One-dimensional Wasserstein Lagrangian dual objective and weak duality**:
   `Optimization.wassersteinDualObj` with unconditional pointwise and inf–sup weak duality for all
   radii `0 ≤ ε`, together with triangle-inequality equivalence ensuring boundedness of all sample
   suprema `ξ ↦ f ξ - lam * ‖ξ - ξHat i‖` on `S` once any single sample index is bounded above.
3. **Strong duality and dual attainment (`0 < ε` and `0 ≤ ε` Lipschitz)**: convex separation in
   `EuclideanSpace ℝ (Fin 2)` yields dual attainment `lam★ ≥ 0` and zero duality gap for arbitrary
   measurable linear-growth losses when `0 < ε`, and globally Lipschitz losses for all `0 ≤ ε`
   (covering zero-radius collapse as well).
4. **Non-vacuity and sharpness witnesses**: concrete `[Nontrivial]` witnesses on `ℝ` and
   `PiLp 1 (Fin 2 → ℝ)` exhibiting exact dual attainment at `lam★ = 1`, zero-radius collapse, and
   duality-gap separation when nonnegativity or radius conditions fail.

## Main declarations

- `Optimization.wassersteinDualObj`, `Optimization.wassersteinDualObj_def`,
  `Optimization.wassersteinDualObj_apply`.
- `Optimization.hasFiniteMoment_one_of_mem_wassersteinAmbiguityBall`,
  `Optimization.integrable_of_mem_wassersteinAmbiguityBall_of_linearGrowth`,
  `Optimization.bddAbove_sub_mul_norm_of_exists`,
  `Optimization.bddAbove_integral_wassersteinAmbiguityBall_of_linearGrowth`.
- `Optimization.integral_le_wassersteinDualObj`,
  `Optimization.sSup_integral_le_sInf_wassersteinDualObj`.
- `Optimization.exists_isLeast_wassersteinDualObj_of_pos_of_bddAbove`,
  `Optimization.exists_isLeast_wassersteinDualObj_of_pos`,
  `Optimization.sSup_integral_wassersteinAmbiguityBall_eq_sInf`,
  `Optimization.sInf_integral_wassersteinAmbiguityBall_eq_sSup`,
  `Optimization.exists_isLeast_wassersteinDualObj_of_lipschitz`,
  `Optimization.sSup_integral_wassersteinAmbiguityBall_eq_sInf_of_lipschitz`,
  `Optimization.sInf_integral_wassersteinAmbiguityBall_eq_sSup_of_lipschitz`.
- `Optimization.wasserstein_duality_real_witness`,
  `Optimization.wasserstein_duality_zero_radius_lipschitz_witness`.

## References

* Liviu Aolaritei, Boubacar Bangoura, Saverio Bolognani, Nicolas Lanzetti, Florian Dörfler,
  *Hedging against Black Swans in Day-Ahead Energy Markets*, arXiv:2510.14328 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace Optimization

/-! ### 1. Wasserstein dual objective and growth integrability -/

section DualObj

variable {κ E : Type*} [Fintype κ] [NormedAddCommGroup E]

/-- The finite-dimensional Lagrangian dual objective for worst-case expectation over a
1-Wasserstein ambiguity ball around `finiteProbMeasure ξHat w`:
`lam * ε + ∑ i, w i * sSup ((fun ξ ↦ f ξ - lam * ‖ξ - ξHat i‖) '' S)`. -/
def wassersteinDualObj (S : Set E) (ξHat : κ → E) (w : κ → ℝ) (ε : ℝ) (f : E → ℝ)
    (lam : ℝ) : ℝ :=
  lam * ε + ∑ i, w i * sSup ((fun ξ ↦ f ξ - lam * ‖ξ - ξHat i‖) '' S)

/-- Definitional unfolding of `Optimization.wassersteinDualObj`. -/
theorem wassersteinDualObj_def (S : Set E) (ξHat : κ → E) (w : κ → ℝ) (ε : ℝ) (f : E → ℝ)
    (lam : ℝ) :
    wassersteinDualObj S ξHat w ε f lam =
      lam * ε + ∑ i, w i * sSup ((fun ξ ↦ f ξ - lam * ‖ξ - ξHat i‖) '' S) :=
  rfl

/-- Evaluation formula for `Optimization.wassersteinDualObj`. -/
@[simp, grind =]
theorem wassersteinDualObj_apply (S : Set E) (ξHat : κ → E) (w : κ → ℝ) (ε : ℝ) (f : E → ℝ)
    (lam : ℝ) :
    wassersteinDualObj S ξHat w ε f lam =
      lam * ε + ∑ i, w i * sSup ((fun ξ ↦ f ξ - lam * ‖ξ - ξHat i‖) '' S) :=
  rfl

end DualObj

section GrowthBounds

variable {κ E : Type*} [NormedAddCommGroup E]

/-- Triangle-inequality invariance of upper boundedness: for `0 ≤ lam`, if
`ξ ↦ f ξ - lam * ‖ξ - ξHat i₀‖` is bounded above on `S` at a single sample index `i₀`, then
`ξ ↦ f ξ - lam * ‖ξ - ξHat i‖` is bounded above on `S` for every index `i : κ`. -/
theorem bddAbove_sub_mul_norm_of_exists {S : Set E} {ξHat : κ → E} {f : E → ℝ} {lam : ℝ}
    (hlam : 0 ≤ lam) (i₀ : κ)
    (hbdd : BddAbove ((fun ξ ↦ f ξ - lam * ‖ξ - ξHat i₀‖) '' S)) (i : κ) :
    BddAbove ((fun ξ ↦ f ξ - lam * ‖ξ - ξHat i‖) '' S) := by
  obtain ⟨M, hM⟩ := hbdd
  refine ⟨M + lam * ‖ξHat i - ξHat i₀‖, ?_⟩
  rintro _ ⟨ξ, hξ, rfl⟩
  have htri : ‖ξ - ξHat i₀‖ ≤ ‖ξ - ξHat i‖ + ‖ξHat i - ξHat i₀‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (ξ - ξHat i) (ξHat i - ξHat i₀)
  have h1 : f ξ - lam * ‖ξ - ξHat i₀‖ ≤ M := hM ⟨ξ, hξ, rfl⟩
  nlinarith [mul_le_mul_of_nonneg_left htri hlam]

/-- Linear growth `f ξ ≤ C₁ + C₂ * ‖ξ‖` on `S` implies boundedness of
`ξ ↦ f ξ - lam * ‖ξ - ξHat i‖` on `S` for all `lam ≥ max C₂ 0`. -/
theorem bddAbove_sub_mul_norm_of_linearGrowth {S : Set E} {ξHat : κ → E} {f : E → ℝ}
    {C₁ C₂ lam : ℝ} (hf : ∀ ξ ∈ S, f ξ ≤ C₁ + C₂ * ‖ξ‖) (hlam0 : 0 ≤ lam) (hlamC : C₂ ≤ lam)
    (i : κ) :
    BddAbove ((fun ξ ↦ f ξ - lam * ‖ξ - ξHat i‖) '' S) := by
  refine ⟨C₁ + lam * ‖ξHat i‖, ?_⟩
  rintro _ ⟨ξ, hξ, rfl⟩
  have hnorm : ‖ξ‖ ≤ ‖ξ - ξHat i‖ + ‖ξHat i‖ := by
    simpa [sub_add_cancel] using norm_add_le (ξ - ξHat i) (ξHat i)
  have hf_le : f ξ ≤ C₁ + C₂ * ‖ξ‖ := hf ξ hξ
  have hgrowth : C₂ * ‖ξ‖ ≤ lam * ‖ξ‖ := mul_le_mul_of_nonneg_right hlamC (norm_nonneg ξ)
  nlinarith [mul_le_mul_of_nonneg_left hnorm hlam0]

end GrowthBounds

section Integrability

variable {κ E : Type*} [Fintype κ] [NormedAddCommGroup E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Every probability measure in a 1-Wasserstein ambiguity ball centered at
`finiteProbMeasure ξHat w` (`IsWeightVec w`) has finite first moment. -/
theorem hasFiniteMoment_one_of_mem_wassersteinAmbiguityBall {S : Set E} {ξHat : κ → E}
    {w : κ → ℝ} (hw : IsWeightVec w) {ε : ℝ} {Q : Measure E}
    (hQ : Q ∈ ChanceConstrained.wassersteinAmbiguityBall 1 S (finiteProbMeasure ξHat w) ε) :
    TauCeti.HasFiniteMoment 1 Q := by
  have : IsProbabilityMeasure Q := hQ.1
  have : IsProbabilityMeasure (finiteProbMeasure ξHat w) :=
    isProbabilityMeasure_finiteProbMeasure ξHat hw
  have hne : TauCeti.wassersteinEDist 1 Q (finiteProbMeasure ξHat w) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hQ.2.2
  rw [TauCeti.wassersteinEDist_comm measurable_edist] at hne
  exact (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
    measurable_edist (hw.hasFiniteMoment_finiteProbMeasure ξHat 1)).2 hne

/-- Every measurable function `f : E → ℝ` with linear growth on `S` is integrable against every
measure `Q ∈ ChanceConstrained.wassersteinAmbiguityBall 1 S (finiteProbMeasure ξHat w) ε`. -/
theorem integrable_of_mem_wassersteinAmbiguityBall_of_linearGrowth {S : Set E} {ξHat : κ → E}
    {w : κ → ℝ} (hw : IsWeightVec w) {ε : ℝ} {Q : Measure E}
    (hQ : Q ∈ ChanceConstrained.wassersteinAmbiguityBall 1 S (finiteProbMeasure ξHat w) ε)
    {f : E → ℝ} (hf_meas : Measurable f) {C₁ C₂ : ℝ}
    (hgrowth : ∀ ξ ∈ S, |f ξ| ≤ C₁ + C₂ * ‖ξ‖) :
    Integrable f Q := by
  have : IsProbabilityMeasure Q := hQ.1
  have hmom := hasFiniteMoment_one_of_mem_wassersteinAmbiguityBall hw hQ
  have hint_id : Integrable (fun ξ : E ↦ ξ) Q := hmom.memLp_id.integrable le_rfl
  let A : ℝ := max C₁ 0
  let B : ℝ := max C₂ 0
  have hint_bound : Integrable (fun ξ : E ↦ A + B * ‖ξ‖) Q :=
    (integrable_const A).add (hint_id.norm.const_mul B)
  have hae : ∀ᵐ ξ ∂Q, ‖f ξ‖ ≤ ‖A + B * ‖ξ‖‖ := by
    refine (ae_iff.mpr hQ.2.1).mono fun ξ hξ ↦ ?_
    have hAB : 0 ≤ A + B * ‖ξ‖ :=
      add_nonneg (le_max_right _ _) (mul_nonneg (le_max_right _ _) (norm_nonneg _))
    rw [Real.norm_eq_abs, Real.norm_of_nonneg hAB]
    refine (hgrowth ξ hξ).trans ?_
    exact add_le_add (le_max_left _ _)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  exact hint_bound.mono hf_meas.aestronglyMeasurable hae

end Integrability

/-! ### 2. Weak Wasserstein duality -/

section WeakDuality

variable {κ E : Type*} [Fintype κ] [NormedAddCommGroup E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- **Pointwise weak Wasserstein duality**: for `hw : IsWeightVec w`, `0 ≤ ε`, `0 ≤ lam`, and
every `Q ∈ ChanceConstrained.wassersteinAmbiguityBall 1 S (finiteProbMeasure ξHat w) ε`, if `f`
is `Q`-integrable and every `ξ ↦ f ξ - lam * ‖ξ - ξHat i‖` is bounded above on `S`, then
`∫ ξ, f ξ ∂Q ≤ wassersteinDualObj S ξHat w ε f lam`. -/
theorem integral_le_wassersteinDualObj {S : Set E} {ξHat : κ → E} {w : κ → ℝ}
    (hw : IsWeightVec w) {ε : ℝ} (hε : 0 ≤ ε) {f : E → ℝ} {Q : Measure E}
    (hQ : Q ∈ ChanceConstrained.wassersteinAmbiguityBall 1 S (finiteProbMeasure ξHat w) ε)
    (hf : Integrable f Q) {lam : ℝ} (hlam : 0 ≤ lam)
    (hbdd : ∀ i, BddAbove ((fun ξ ↦ f ξ - lam * ‖ξ - ξHat i‖) '' S)) :
    ∫ ξ, f ξ ∂Q ≤ wassersteinDualObj S ξHat w ε f lam := by
  classical
  have : IsProbabilityMeasure Q := hQ.1
  let P₀ : Measure E := finiteProbMeasure ξHat w
  let h : E → ℝ := fun y ↦ sSup ((fun ξ ↦ f ξ - lam * ‖ξ - y‖) '' S)
  rw [wassersteinDualObj_apply]
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let δ' : ℝ := δ / (lam + 1)
  have hδ' : 0 < δ' := div_pos hδ (by linarith)
  have hlt : TauCeti.wassersteinEDist 1 Q P₀ < ENNReal.ofReal (ε + δ') :=
    hQ.2.2.trans_lt (ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr (by linarith))
  obtain ⟨π, hπ, hπ_lt⟩ := TauCeti.wassersteinEDist_lt_iff.mp hlt
  have hae_edist : AEStronglyMeasurable (fun z : E × E ↦ edist z.1 z.2) π :=
    measurable_edist.aestronglyMeasurable
  have hlin : ∫⁻ z, edist z.1 z.2 ∂π < ENNReal.ofReal (ε + δ') := by
    simpa [eLpNorm_one_eq_lintegral_eNorm hae_edist, eNorm_eq_self] using hπ_lt
  have hlin_dist : ∫⁻ z, ‖z.1 - z.2‖ₑ ∂π < ENNReal.ofReal (ε + δ') := by
    simpa only [eDist_eq_eNorm_sub] using hlin
  have hint_norm : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖) π := by
    refine ⟨((continuous_fst.sub continuous_snd).norm).measurable.aestronglyMeasurable, ?_⟩
    simpa [HasFiniteIntegral] using hlin_dist.trans_le le_top
  have hint_norm_le : ∫ z, ‖z.1 - z.2‖ ∂π ≤ ε + δ' := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all π fun z : E × E ↦ norm_nonneg (z.1 - z.2))
      hint_norm.aestronglyMeasurable]
    have hle_lint : (∫⁻ z, ENNReal.ofReal ‖z.1 - z.2‖ ∂π) ≤ ENNReal.ofReal (ε + δ') := by
      simpa only [ofReal_norm] using hlin_dist.le
    exact ENNReal.toReal_le_of_le_ofReal (by linarith) hle_lint
  have hint_fst : Integrable (fun z : E × E ↦ f z.1) π := hπ.integrable_comp_fst hf
  have hint_h : Integrable h P₀ := integrable_finiteProbMeasure ξHat w h
  have hint_snd : Integrable (fun z : E × E ↦ h z.2) π := hπ.integrable_comp_snd hint_h
  have hae_fst : ∀ᵐ z ∂π, z.1 ∈ S :=
    hπ.measurePreserving_fst.quasiMeasurePreserving.ae (ae_iff.mpr hQ.2.1)
  have hae_snd : ∀ᵐ z ∂π, z.2 ∈ Finset.univ.image ξHat :=
    hπ.measurePreserving_snd.quasiMeasurePreserving.ae (finiteProbMeasure_ae_mem_image ξHat w)
  have hae_ineq : ∀ᵐ z ∂π, f z.1 - lam * ‖z.1 - z.2‖ ≤ h z.2 := by
    filter_upwards [hae_fst, hae_snd] with z hz1 hz2
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hz2
    dsimp [h]
    rw [← hi]
    exact le_csSup (hbdd i) ⟨z.1, hz1, rfl⟩
  have hint_mono : ∫ z, (f z.1 - lam * ‖z.1 - z.2‖) ∂π ≤ ∫ z, h z.2 ∂π :=
    integral_mono_ae (hint_fst.sub (hint_norm.const_mul lam)) hint_snd hae_ineq
  rw [integral_sub hint_fst (hint_norm.const_mul lam), integral_const_mul,
    hπ.integral_comp_fst hf.aestronglyMeasurable,
    hπ.integral_comp_snd hint_h.aestronglyMeasurable] at hint_mono
  have hP0_eq : ∫ y, h y ∂P₀ = ∑ i, w i * h (ξHat i) := by
    simpa [P₀, smul_eq_mul] using integral_finiteProbMeasure ξHat hw.nonneg h
  rw [hP0_eq] at hint_mono
  have hmul_le : lam * ∫ z, ‖z.1 - z.2‖ ∂π ≤ lam * (ε + δ') :=
    mul_le_mul_of_nonneg_left hint_norm_le hlam
  have hlam_δ : lam * δ' ≤ δ := by
    have hle1 : lam / (lam + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    calc
      lam * δ' = (lam / (lam + 1)) * δ := by dsimp [δ']; ring
      _ ≤ 1 * δ := mul_le_mul_of_nonneg_right hle1 hδ.le
      _ = δ := one_mul δ
  have hf_le : ∫ ξ, f ξ ∂Q ≤ lam * ε + ∑ i, w i * h (ξHat i) + δ := by
    linarith [hint_mono, hmul_le, hlam_δ]
  simpa [h] using hf_le

/-- Boundedness of the primal worst-case expectation over
`ChanceConstrained.wassersteinAmbiguityBall 1 S (finiteProbMeasure ξHat w) ε` under linear
growth on `S` and `0 ≤ ε`. -/
theorem bddAbove_integral_wassersteinAmbiguityBall_of_linearGrowth {S : Set E} {ξHat : κ → E}
    {w : κ → ℝ} (hw : IsWeightVec w) {ε : ℝ} (hε : 0 ≤ ε) {f : E → ℝ} (hf_meas : Measurable f)
    {C₁ C₂ : ℝ} (hgrowth : ∀ ξ ∈ S, |f ξ| ≤ C₁ + C₂ * ‖ξ‖) :
    BddAbove ((fun Q ↦ ∫ ξ, f ξ ∂Q) ''
      ChanceConstrained.wassersteinAmbiguityBall 1 S (finiteProbMeasure ξHat w) ε) := by
  let lam : ℝ := max C₂ 0
  have hlam0 : 0 ≤ lam := le_max_right _ _
  have hlamC : C₂ ≤ lam := le_max_left _ _
  have hbdd : ∀ i, BddAbove ((fun ξ ↦ f ξ - lam * ‖ξ - ξHat i‖) '' S) :=
    fun i ↦ bddAbove_sub_mul_norm_of_linearGrowth
      (fun ξ hξ ↦ (le_abs_self (f ξ)).trans (hgrowth ξ hξ)) hlam0 hlamC i
  refine ⟨wassersteinDualObj S ξHat w ε f lam, ?_⟩
  rintro _ ⟨Q, hQ, rfl⟩
  exact integral_le_wassersteinDualObj hw hε hQ
    (integrable_of_mem_wassersteinAmbiguityBall_of_linearGrowth hw hQ hf_meas hgrowth)
    hlam0 hbdd

/-- **Weak Wasserstein duality (sup–inf inequality)**: when `∀ i, ξHat i ∈ S`, `0 ≤ ε`, the
dual feasible domain is nonempty, and `f` is integrable throughout the ball, the primal supremum
never exceeds the dual infimum. -/
theorem sSup_integral_le_sInf_wassersteinDualObj {S : Set E} {ξHat : κ → E}
    (hξ : ∀ i, ξHat i ∈ S) {w : κ → ℝ} (hw : IsWeightVec w) {ε : ℝ} (hε : 0 ≤ ε)
    {f : E → ℝ}
    (hf : ∀ Q ∈ ChanceConstrained.wassersteinAmbiguityBall 1 S (finiteProbMeasure ξHat w) ε,
      Integrable f Q)
    (hneD : {lam : ℝ | 0 ≤ lam ∧
      ∀ i, BddAbove ((fun ξ ↦ f ξ - lam * ‖ξ - ξHat i‖) '' S)}.Nonempty) :
    sSup ((fun Q ↦ ∫ ξ, f ξ ∂Q) ''
      ChanceConstrained.wassersteinAmbiguityBall 1 S (finiteProbMeasure ξHat w) ε) ≤
      sInf (wassersteinDualObj S ξHat w ε f ''
        {lam : ℝ | 0 ≤ lam ∧ ∀ i, BddAbove ((fun ξ ↦ f ξ - lam * ‖ξ - ξHat i‖) '' S)}) := by
  have hP₀_mem : finiteProbMeasure ξHat w ∈
      ChanceConstrained.wassersteinAmbiguityBall 1 S (finiteProbMeasure ξHat w) ε := by
    have : IsProbabilityMeasure (finiteProbMeasure ξHat w) :=
      isProbabilityMeasure_finiteProbMeasure ξHat hw
    refine ChanceConstrained.self_mem_wassersteinAmbiguityBall 1 S _ ε ?_
    rw [finiteProbMeasure_apply_of_measurableSingletonClass]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp [Set.indicator_of_notMem, hξ i]
  refine le_csInf (hneD.image _) ?_
  rintro _ ⟨lam, ⟨hlam, hbdd⟩, rfl⟩
  refine csSup_le (Set.Nonempty.image _ ⟨_, hP₀_mem⟩) ?_
  rintro _ ⟨Q, hQ, rfl⟩
  exact integral_le_wassersteinDualObj hw hε hQ (hf Q hQ) hlam hbdd

end WeakDuality

/-! ### 3. Strong Wasserstein duality (Mohajerin Esfahani–Kuhn Theorem 4.2) -/

section SepSet

variable {κ E : Type*} [Fintype κ] [NormedAddCommGroup E]

private def wdroSepSet (S : Set E) (ξHat : κ → E) (w : κ → ℝ) (ε pStar : ℝ) (f : E → ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | ∃ (m : κ → ℕ) (zPts : ∀ i, Fin (m i) → E) (α : ∀ i, Fin (m i) → ℝ) (t v : ℝ),
    (∀ i, IsWeightVec (α i)) ∧ (∀ i r, zPts i r ∈ S) ∧
    (∑ i, w i * ∑ r, α i r * ‖zPts i r - ξHat i‖ < t) ∧
    (v < ∑ i, w i * ∑ r, α i r * f (zPts i r)) ∧
    z = WithLp.toLp 2 ![t - ε, pStar - v]}

private lemma wdroSepSet_nonempty {S : Set E} {ξHat : κ → E} (hξ : ∀ i, ξHat i ∈ S)
    {w : κ → ℝ} (ε pStar : ℝ) (f : E → ℝ) :
    (wdroSepSet S ξHat w ε pStar f).Nonempty := by
  refine ⟨WithLp.toLp 2 ![1 - ε, pStar - (∑ i, w i * f (ξHat i) - 1)],
    fun _ ↦ 1, fun i _ ↦ ξHat i, fun _ _ ↦ 1, 1, (∑ i, w i * f (ξHat i)) - 1,
    fun _ ↦ ⟨fun _ ↦ zero_le_one, by simp⟩, fun i _ ↦ hξ i, ?_, ?_, rfl⟩ <;> simp

private lemma wdroSepSet_convex {S : Set E} {ξHat : κ → E} {w : κ → ℝ} (ε pStar : ℝ)
    (f : E → ℝ) :
    Convex ℝ (wdroSepSet S ξHat w ε pStar f) := by
  rintro _ ⟨m₁, z₁, α₁, t₁, v₁, hα₁, hz₁, ht₁, hv₁, rfl⟩
    _ ⟨m₂, z₂, α₂, t₂, v₂, hα₂, hz₂, ht₂, hv₂, rfl⟩ a b ha hb hab
  let m : κ → ℕ := fun i ↦ m₁ i + m₂ i
  let zPts : ∀ i, Fin (m i) → E := fun i ↦ Fin.append (z₁ i) (z₂ i)
  let α : ∀ i, Fin (m i) → ℝ := fun i ↦ Fin.append (fun r ↦ a * α₁ i r) (fun r ↦ b * α₂ i r)
  have hα_w : ∀ i, IsWeightVec (α i) := fun i ↦ by
    refine ⟨Fin.addCases (fun r₁ ↦ by simp [α, mul_nonneg ha ((hα₁ i).nonneg r₁)])
      (fun r₂ ↦ by simp [α, mul_nonneg hb ((hα₂ i).nonneg r₂)]), ?_⟩
    dsimp only [m, α]
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, ← Finset.mul_sum,
      (hα₁ i).sum_eq_one, (hα₂ i).sum_eq_one, mul_one, hab]
  have hz_S : ∀ i r, zPts i r ∈ S := fun i r ↦
    Fin.addCases (fun r₁ ↦ by simpa [zPts] using hz₁ i r₁)
      (fun r₂ ↦ by simpa [zPts] using hz₂ i r₂) r
  have hsplit (F : κ → E → ℝ) :
      ∑ i, w i * ∑ r, α i r * F i (zPts i r) =
        a * (∑ i, w i * ∑ r, α₁ i r * F i (z₁ i r)) +
          b * (∑ i, w i * ∑ r, α₂ i r * F i (z₂ i r)) := by
    have hterm : ∀ i, ∑ r, α i r * F i (zPts i r) =
        a * (∑ r, α₁ i r * F i (z₁ i r)) + b * (∑ r, α₂ i r * F i (z₂ i r)) := fun i ↦ by
      dsimp only [m, α, zPts]
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, mul_assoc, ← Finset.mul_sum]
    simp_rw [hterm, mul_add, Finset.sum_add_distrib]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine congrArg₂ (· + ·) ?_ ?_ <;> exact Finset.sum_congr rfl fun i _ ↦ by ring
  have ht_lt : ∑ i, w i * ∑ r, α i r * ‖zPts i r - ξHat i‖ < a * t₁ + b * t₂ := by
    rw [hsplit fun i z ↦ ‖z - ξHat i‖]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; simp [ht₂]
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left ht₁ ha_pos)
        (mul_le_mul_of_nonneg_left ht₂.le hb)
  have hv_lt : a * v₁ + b * v₂ < ∑ i, w i * ∑ r, α i r * f (zPts i r) := by
    rw [hsplit fun _ ↦ f]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; simp [hv₂]
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hv₁ ha_pos)
        (mul_le_mul_of_nonneg_left hv₂.le hb)
  refine ⟨m, zPts, α, a * t₁ + b * t₂, a * v₁ + b * v₂, hα_w, hz_S, ht_lt, hv_lt, ?_⟩
  apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
  funext k
  fin_cases k
  · simp only [Fin.isValue, Fin.zero_eta, WithLp.equiv_apply, PiLp.add_apply, PiLp.smul_apply,
      Matrix.cons_val_zero, smul_eq_mul]
    calc
      a * (t₁ - ε) + b * (t₂ - ε) = a * t₁ + b * t₂ - (a + b) * ε := by ring
      _ = a * t₁ + b * t₂ - ε := by rw [hab, one_mul]
  · simp only [Fin.isValue, Fin.mk_one, WithLp.equiv_apply, PiLp.add_apply, PiLp.smul_apply,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
    calc
      a * (pStar - v₁) + b * (pStar - v₂) = (a + b) * pStar - (a * v₁ + b * v₂) := by ring
      _ = pStar - (a * v₁ + b * v₂) := by rw [hab, one_mul]

private lemma wdroSepSet_isOpen {S : Set E} {ξHat : κ → E} {w : κ → ℝ} (ε pStar : ℝ)
    (f : E → ℝ) :
    IsOpen (wdroSepSet S ξHat w ε pStar f) := by
  rw [Metric.isOpen_iff]
  rintro z₀ ⟨m, zPts, α, t₀, v₀, hα, hz, ht₀, hv₀, rfl⟩
  let δ : ℝ := min (t₀ - ∑ i, w i * ∑ r, α i r * ‖zPts i r - ξHat i‖)
    ((∑ i, w i * ∑ r, α i r * f (zPts i r)) - v₀)
  refine ⟨δ, lt_min (sub_pos.mpr ht₀) (sub_pos.mpr hv₀), fun z hz_ball ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hz_ball
  have hcoord : ∀ k : Fin 2, |(z - WithLp.toLp 2 ![t₀ - ε, pStar - v₀]).ofLp k| < δ := fun k ↦
    lt_of_le_of_lt
      (by simpa [Real.norm_eq_abs] using
        PiLp.norm_apply_le (z - WithLp.toLp 2 ![t₀ - ε, pStar - v₀]) k)
      hz_ball
  have ht_lt : ∑ i, w i * ∑ r, α i r * ‖zPts i r - ξHat i‖ < ε + z.ofLp 0 := by
    have h0 := hcoord 0
    have hsub : t₀ - (ε + z.ofLp 0) = -(z - WithLp.toLp 2 ![t₀ - ε, pStar - v₀]).ofLp 0 := by
      simp only [PiLp.sub_apply, Matrix.cons_val_zero]
      ring
    have := (le_abs_self (t₀ - (ε + z.ofLp 0))).trans_lt
      (by rwa [hsub, abs_neg] : |t₀ - (ε + z.ofLp 0)| < δ) |>.trans_le (min_le_left _ _)
    linarith
  have hv_lt : pStar - z.ofLp 1 < ∑ i, w i * ∑ r, α i r * f (zPts i r) := by
    have h1 := hcoord 1
    have hsub : (pStar - z.ofLp 1) - v₀ = -(z - WithLp.toLp 2 ![t₀ - ε, pStar - v₀]).ofLp 1 := by
      simp only [PiLp.sub_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    have := (le_abs_self ((pStar - z.ofLp 1) - v₀)).trans_lt
      (by rwa [hsub, abs_neg] : |(pStar - z.ofLp 1) - v₀| < δ) |>.trans_le (min_le_right _ _)
    linarith
  refine ⟨m, zPts, α, ε + z.ofLp 0, pStar - z.ofLp 1, hα, hz, ht_lt, hv_lt, ?_⟩
  apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
  funext k; fin_cases k <;> simp

end SepSet

section StrongDuality

variable {κ E : Type*} [Fintype κ] [NormedAddCommGroup E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

private lemma finiteProbMeasure_center_mem_ball {S : Set E} {ξHat : κ → E}
    (hξ : ∀ i, ξHat i ∈ S) {w : κ → ℝ} (hw : IsWeightVec w) (ε : ℝ) :
    finiteProbMeasure ξHat w ∈
      ChanceConstrained.wassersteinAmbiguityBall 1 S (finiteProbMeasure ξHat w) ε := by
  have : IsProbabilityMeasure (finiteProbMeasure ξHat w) :=
    isProbabilityMeasure_finiteProbMeasure ξHat hw
  refine ChanceConstrained.self_mem_wassersteinAmbiguityBall 1 S _ ε ?_
  rw [finiteProbMeasure_apply_of_measurableSingletonClass]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp [Set.indicator_of_notMem, hξ i]

private lemma mixtureMeasure_mem_ball_of_fin {S : Set E} {ξHat : κ → E} {w : κ → ℝ}
    (hw : IsWeightVec w) (ε : ℝ) (m : κ → ℕ) (zPts : ∀ i, Fin (m i) → E)
    (α : ∀ i, Fin (m i) → ℝ) (hα : ∀ i, IsWeightVec (α i)) (hz : ∀ i r, zPts i r ∈ S)
    (ht : ∑ i, w i * ∑ r, α i r * ‖zPts i r - ξHat i‖ ≤ ε) :
    (∑ i : κ, ENNReal.ofReal (w i) • finiteProbMeasure (zPts i) (α i)) ∈
      ChanceConstrained.wassersteinAmbiguityBall 1 S (finiteProbMeasure ξHat w) ε := by
  let Q : Measure E := ∑ i : κ, ENNReal.ofReal (w i) • finiteProbMeasure (zPts i) (α i)
  have hQ_prob : IsProbabilityMeasure Q := by
    refine ⟨?_⟩
    rw [show Q = Measure.sum fun i : κ ↦ ENNReal.ofReal (w i) • finiteProbMeasure (zPts i) (α i)
      by simp [Q, Measure.sum_fintype], Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    have hunit : ∀ i, finiteProbMeasure (zPts i) (α i) Set.univ = 1 := fun i ↦
      (isProbabilityMeasure_finiteProbMeasure (zPts i) (hα i)).measure_univ
    simp_rw [smul_apply, smul_eq_mul, hunit, mul_one,
      ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hw.nonneg i), hw.sum_eq_one, ENNReal.ofReal_one]
  have hQ_supp : Q Sᶜ = 0 := by
    rw [show Q = Measure.sum fun i : κ ↦ ENNReal.ofReal (w i) • finiteProbMeasure (zPts i) (α i)
      by simp [Q, Measure.sum_fintype], Measure.sum_apply_eq_zero]
    intro i
    rw [smul_apply, smul_eq_mul, finiteProbMeasure_apply_of_measurableSingletonClass]
    have hsub : ∑ r : Fin (m i), ENNReal.ofReal (α i r) * (Sᶜ).indicator 1 (zPts i r) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by simp [Set.indicator_of_notMem, hz i r]
    rw [hsub, mul_zero]
  let π_i : κ → Measure (E × E) := fun i ↦
    ENNReal.ofReal (w i) • discreteCouplingMeasure (zPts i) (fun _ : Unit ↦ ξHat i)
      (fun r _ ↦ α i r)
  have hdisc : ∀ i, IsDiscreteCoupling (α i) (fun _ : Unit ↦ (1 : ℝ)) (fun r _ ↦ α i r) :=
    fun i ↦ ⟨fun r _ ↦ (hα i).nonneg r, fun r ↦ by simp, fun _ ↦ (hα i).sum_eq_one⟩
  have hright : ∀ i, finiteProbMeasure (fun _ : Unit ↦ ξHat i) (fun _ : Unit ↦ (1 : ℝ)) =
      Measure.dirac (ξHat i) := fun i ↦ by
    rw [finiteProbMeasure_def]
    simp
  have hπ_coup : ∀ i, TauCeti.IsCoupling (π_i i)
      (ENNReal.ofReal (w i) • finiteProbMeasure (zPts i) (α i))
      (ENNReal.ofReal (w i) • Measure.dirac (ξHat i)) := fun i ↦ by
    simpa only [hright i] using (isCoupling_discreteCouplingMeasure (zPts i) (fun _ : Unit ↦ ξHat i)
      (hdisc i)).smul (ENNReal.ofReal (w i))
  let π : Measure (E × E) := Measure.sum π_i
  have hπ : TauCeti.IsCoupling π Q (finiteProbMeasure ξHat w) := by
    have hsum := TauCeti.IsCoupling.sum hπ_coup
    simpa only [π, Q, finiteProbMeasure_def, Measure.sum_fintype] using hsum
  have hlint : ∫⁻ z, edist z.1 z.2 ∂π ≤ ENNReal.ofReal ε := by
    rw [lintegral_sum_measure, tsum_fintype]
    have hterm : ∀ i : κ, ∫⁻ z, edist z.1 z.2 ∂π_i i =
        ENNReal.ofReal (w i * ∑ r, α i r * ‖zPts i r - ξHat i‖) := fun i ↦ by
      rw [lintegral_smul_measure, lintegral_discreteCouplingMeasure]
      simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, smul_eq_mul,
        edist_dist, dist_eq_norm]
      rw [ENNReal.ofReal_mul (hw.nonneg i),
        ENNReal.ofReal_sum_of_nonneg fun r _ ↦ mul_nonneg ((hα i).nonneg r) (norm_nonneg _)]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [ENNReal.ofReal_mul ((hα i).nonneg r)]
    simp_rw [hterm, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦
      mul_nonneg (hw.nonneg i) (Finset.sum_nonneg fun r _ ↦
        mul_nonneg ((hα i).nonneg r) (norm_nonneg _)))]
    exact ENNReal.ofReal_le_ofReal ht
  have hW : TauCeti.wassersteinEDist 1 Q (finiteProbMeasure ξHat w) ≤ ENNReal.ofReal ε := by
    rw [TauCeti.wassersteinEDist_one_eq_transportCost measurable_edist Q _]
    exact (TauCeti.transportCost_le_lintegral hπ _).trans hlint
  exact ⟨hQ_prob, hQ_supp, hW⟩

private lemma exists_sep_vector_wassersteinDual {S : Set E} {ξHat : κ → E}
    (hξ : ∀ i, ξHat i ∈ S) {w : κ → ℝ} (hw : IsWeightVec w) (ε : ℝ) {f : E → ℝ}
    (hf : ∀ Q ∈ ChanceConstrained.wassersteinAmbiguityBall 1 S (finiteProbMeasure ξHat w) ε,
      Integrable f Q)
    (hbddP : BddAbove ((fun Q ↦ ∫ ξ, f ξ ∂Q) ''
      ChanceConstrained.wassersteinAmbiguityBall 1 S (finiteProbMeasure ξHat w) ε)) :
    let pStar : ℝ := sSup ((fun Q ↦ ∫ ξ, f ξ ∂Q) ''
      ChanceConstrained.wassersteinAmbiguityBall 1 S (finiteProbMeasure ξHat w) ε)
    ∃ c d : ℝ, (c ≠ 0 ∨ d ≠ 0) ∧
      ∀ (m : κ → ℕ) (zPts : ∀ i, Fin (m i) → E) (α : ∀ i, Fin (m i) → ℝ),
        (∀ i, IsWeightVec (α i)) → (∀ i r, zPts i r ∈ S) →
        ∀ (t v : ℝ), ∑ i, w i * ∑ r, α i r * ‖zPts i r - ξHat i‖ ≤ t →
        v < ∑ i, w i * ∑ r, α i r * f (zPts i r) →
        0 ≤ c * (t - ε) + d * (pStar - v) := by
  intro pStar
  let P := ChanceConstrained.wassersteinAmbiguityBall 1 S (finiteProbMeasure ξHat w) ε
  let W := wdroSepSet S ξHat w ε pStar f
  have hW_ne : W.Nonempty := wdroSepSet_nonempty hξ ε pStar f
  have h0_not_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∉ W := by
    rintro ⟨m, zPts, α, t, v, hα, hz, ht, hv, heq⟩
    have ht_eq : t = ε := sub_eq_zero.mp (by simpa using congrFun (congrArg WithLp.ofLp heq.symm) 0)
    have hv_eq : v = pStar :=
      (sub_eq_zero.mp (by simpa using congrFun (congrArg WithLp.ofLp heq.symm) 1)).symm
    let Q : Measure E := ∑ i : κ, ENNReal.ofReal (w i) • finiteProbMeasure (zPts i) (α i)
    have hQ_mem : Q ∈ P := mixtureMeasure_mem_ball_of_fin hw ε m zPts α hα hz (ht_eq ▸ ht.le)
    have hint_Q : Integrable f Q := hf Q hQ_mem
    have hQ_int : ∫ ξ, f ξ ∂Q = ∑ i, w i * ∑ r, α i r * f (zPts i r) := by
      rw [integral_finsetSum_measure (fun i _ ↦
        (integrable_finiteProbMeasure (zPts i) (α i) f).smul_measure ENNReal.ofReal_ne_top)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_smul_measure, ENNReal.toReal_ofReal (hw.nonneg i),
        integral_finiteProbMeasure (zPts i) (hα i).nonneg f]
      simp [smul_eq_mul]
    have hle : ∫ ξ, f ξ ∂Q ≤ pStar := le_csSup hbddP ⟨Q, hQ_mem, rfl⟩
    linarith [hQ_int, hv_eq, hv]
  obtain ⟨φ, hφW⟩ := geometric_hahn_banach_point_open (wdroSepSet_convex ε pStar f)
    (wdroSepSet_isOpen ε pStar f) h0_not_mem
  let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let c : ℝ := φ e0
  let d : ℝ := φ e1
  have hphi_eq : ∀ x y : ℝ, φ (WithLp.toLp 2 ![x, y]) = c * x + d * y := fun x y ↦ by
    have hvec : WithLp.toLp 2 ![x, y] = x • e0 + y • e1 := by
      apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
      funext k
      fin_cases k <;> simp [e0, e1]
    rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hne : c ≠ 0 ∨ d ≠ 0 := by
    by_contra h0
    rw [not_or, not_ne_iff, not_ne_iff] at h0
    obtain ⟨z₀, hz₀⟩ := hW_ne
    have hlt := hφW z₀ hz₀
    have hcomp : z₀ = WithLp.toLp 2 ![z₀.ofLp 0, z₀.ofLp 1] := by
      apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
      funext k
      fin_cases k <;> rfl
    rw [map_zero, hcomp, hphi_eq, h0.1, h0.2, zero_mul, zero_mul, add_zero] at hlt
    exact lt_irrefl _ hlt
  refine ⟨c, d, hne, fun m zPts α hα hz t v ht hv ↦ ?_⟩
  refine neg_nonpos.mp (le_of_forall_pos_le_add fun η hη ↦ ?_)
  have h_pos : ∀ δ : ℝ, 0 < δ → 0 ≤ c * (t - ε) + d * (pStar - v) + |c| * δ := fun δ hδ ↦ by
    have ht' : ∑ i, w i * ∑ r, α i r * ‖zPts i r - ξHat i‖ < t + δ :=
      ht.trans_lt (lt_add_of_pos_right t hδ)
    have hlt := hφW _ ⟨m, zPts, α, t + δ, v, hα, hz, ht', hv, rfl⟩
    rw [map_zero, hphi_eq] at hlt
    have hcδ : c * δ ≤ |c| * δ := mul_le_mul_of_nonneg_right (le_abs_self c) hδ.le
    linarith
  rcases eq_or_ne c 0 with hc0 | hc_ne
  · have h1 := h_pos 1 zero_lt_one
    rw [hc0] at h1 ⊢
    simp only [abs_zero, zero_mul, add_zero, zero_add] at h1 ⊢
    linarith
  · have hδ_pos : 0 < η / |c| := div_pos hη (abs_pos.mpr hc_ne)
    have hmul := h_pos (η / |c|) hδ_pos
    have hcab : |c| * (η / |c|) = η := mul_div_cancel₀ η (abs_pos.mpr hc_ne).ne'
    linarith

/-- **Strong Wasserstein duality and dual attainment (positive radius `0 < ε`, general bounded
primal)**: when all sample points `ξHat i` lie in `S`, `hw : IsWeightVec w`, `0 < ε`, `f` is
integrable throughout the ball, and the primal supremum `p★` is bounded above, there exists a
nonnegative dual multiplier `lam★` attaining `p★` with zero duality gap. -/
theorem exists_isLeast_wassersteinDualObj_of_pos_of_bddAbove {S : Set E} {ξHat : κ → E}
    (hξ : ∀ i, ξHat i ∈ S) {w : κ → ℝ} (hw : IsWeightVec w) {ε : ℝ} (hε : 0 < ε) {f : E → ℝ}
    (hf : ∀ Q ∈ ChanceConstrained.wassersteinAmbiguityBall 1 S (finiteProbMeasure ξHat w) ε,
      Integrable f Q)
    (hbddP : BddAbove ((fun Q ↦ ∫ ξ, f ξ ∂Q) ''
      ChanceConstrained.wassersteinAmbiguityBall 1 S (finiteProbMeasure ξHat w) ε)) :
    ∃ lam : ℝ,
      0 ≤ lam ∧
      (∀ i, BddAbove ((fun ξ ↦ f ξ - lam * ‖ξ - ξHat i‖) '' S)) ∧
      IsLeast (wassersteinDualObj S ξHat w ε f ''
          {mu : ℝ | 0 ≤ mu ∧ ∀ i, BddAbove ((fun ξ ↦ f ξ - mu * ‖ξ - ξHat i‖) '' S)})
        (wassersteinDualObj S ξHat w ε f lam) ∧
      wassersteinDualObj S ξHat w ε f lam =
        sSup ((fun Q ↦ ∫ ξ, f ξ ∂Q) ''
          ChanceConstrained.wassersteinAmbiguityBall 1 S (finiteProbMeasure ξHat w) ε) := by
  classical
  let P := ChanceConstrained.wassersteinAmbiguityBall 1 S (finiteProbMeasure ξHat w) ε
  let pStar : ℝ := sSup ((fun Q ↦ ∫ ξ, f ξ ∂Q) '' P)
  obtain ⟨c, d, hcd_ne, hsep⟩ := exists_sep_vector_wassersteinDual hξ hw ε hf hbddP
  let v₀ : ℝ := ∑ i, w i * f (ξHat i)
  have hc_nonneg : 0 ≤ c := by
    by_contra hc; push Not at hc
    let t : ℝ := ε + (|d * (pStar - (v₀ - 1))| + 1) / (-c)
    have ht0 : 0 ≤ t := add_nonneg hε.le (div_nonneg (by positivity) (neg_pos.mpr hc).le)
    have hle := hsep (fun _ ↦ 1) (fun i _ ↦ ξHat i) (fun _ _ ↦ 1)
      (fun _ ↦ ⟨fun _ ↦ zero_le_one, by simp⟩) (fun i _ ↦ hξ i) t (v₀ - 1)
      (by simpa using ht0) (by simp [v₀])
    have hneg : c * (t - ε) = -(|d * (pStar - (v₀ - 1))| + 1) := by
      have hsub : t - ε = (|d * (pStar - (v₀ - 1))| + 1) / (-c) := by dsimp [t]; ring
      have hne : c ≠ 0 := hc.ne
      rw [hsub]; field_simp
    linarith [le_abs_self (d * (pStar - (v₀ - 1)))]
  have hd_nonneg : 0 ≤ d := by
    by_contra hd; push Not at hd
    let A : ℝ := c * (0 - ε) + d * pStar
    let v : ℝ := min (v₀ - 1) (-((|A| + 1) / (-d)))
    have hv_lt : v < ∑ i, w i * ∑ _r : Fin 1, (1 : ℝ) * f (ξHat i) := by
      simp only [Fin.sum_univ_one, one_mul]
      exact (min_le_left _ _).trans_lt (sub_one_lt v₀)
    have hle := hsep (fun _ ↦ 1) (fun i _ ↦ ξHat i) (fun _ _ ↦ 1)
      (fun _ ↦ ⟨fun _ ↦ zero_le_one, by simp⟩) (fun i _ ↦ hξ i) 0 v (by simp) hv_lt
    have hdv : -d * v ≤ -(|A| + 1) := by
      have h1 : v ≤ -((|A| + 1) / (-d)) := min_le_right _ _
      have hmul := mul_le_mul_of_nonneg_left h1 (neg_pos.mpr hd).le
      have hne : d ≠ 0 := hd.ne
      have heq : (-d) * (-((|A| + 1) / (-d))) = -(|A| + 1) := by field_simp
      linarith
    have hrew : c * (0 - ε) + d * (pStar - v) = A + (-d) * v := by dsimp [A]; ring
    linarith [le_abs_self A, hrew, hdv, hle]
  have hd_pos : 0 < d := by
    refine lt_of_le_of_ne hd_nonneg fun hd0 ↦ ?_
    have hd_eq : d = 0 := hd0.symm
    have hc_ne : c ≠ 0 := hcd_ne.resolve_right (not_ne_iff.mpr hd_eq)
    have hc_pos : 0 < c := lt_of_le_of_ne hc_nonneg hc_ne.symm
    have hle := hsep (fun _ ↦ 1) (fun i _ ↦ ξHat i) (fun _ _ ↦ 1)
      (fun _ ↦ ⟨fun _ ↦ zero_le_one, by simp⟩) (fun i _ ↦ hξ i) 0 (v₀ - 1)
      (by simp) (by simp [v₀])
    rw [hd_eq, zero_mul, add_zero, zero_sub] at hle
    nlinarith
  let lam : ℝ := c / d
  have hlam : 0 ≤ lam := div_nonneg hc_nonneg hd_pos.le
  have hpointwise : ∀ y : κ → E, (∀ i, y i ∈ S) →
      lam * ε + ∑ i, w i * (f (y i) - lam * ‖y i - ξHat i‖) ≤ pStar := by
    intro y hy
    let t : ℝ := ∑ i, w i * ‖y i - ξHat i‖
    let sumf : ℝ := ∑ i, w i * f (y i)
    have hle_eta : ∀ η : ℝ, 0 < η → 0 ≤ lam * (t - ε) + (pStar - (sumf - η)) := by
      intro η hη
      have h0 := hsep (fun _ ↦ 1) (fun i _ ↦ y i) (fun _ _ ↦ 1)
        (fun _ ↦ ⟨fun _ ↦ zero_le_one, by simp⟩) (fun i _ ↦ hy i) t (sumf - η)
        (by simp [t]) (by simp [sumf, hη])
      have hdiv := mul_nonneg (inv_nonneg.mpr hd_pos.le) h0
      have hne : d ≠ 0 := hd_pos.ne'
      have hrew : d⁻¹ * (c * (t - ε) + d * (pStar - (sumf - η))) =
          lam * (t - ε) + (pStar - (sumf - η)) := by
        dsimp [lam]; field_simp
      rwa [hrew] at hdiv
    have hlim : 0 ≤ lam * (t - ε) + (pStar - sumf) :=
      neg_nonpos.mp (le_of_forall_pos_le_add fun η hη ↦ by linarith [hle_eta η hη])
    have hsum_eq : sumf - lam * t = ∑ i, w i * (f (y i) - lam * ‖y i - ξHat i‖) := by
      simp only [sumf, t, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith [hsum_eq]
  obtain ⟨i₀, hi₀_pos⟩ : ∃ i₀ : κ, 0 < w i₀ := by
    by_contra hall; push Not at hall
    have hle0 : ∑ i : κ, w i ≤ 0 := Finset.sum_nonpos fun i _ ↦ hall i
    linarith [hle0, hw.sum_eq_one]
  have hbdd_i0 : BddAbove ((fun ξ ↦ f ξ - lam * ‖ξ - ξHat i₀‖) '' S) := by
    let rest : ℝ := ∑ i ∈ Finset.univ.erase i₀, w i * f (ξHat i)
    refine ⟨(pStar - lam * ε - rest) / w i₀, ?_⟩
    rintro _ ⟨ξ, hξ_mem, rfl⟩
    let y : κ → E := fun i ↦ if i = i₀ then ξ else ξHat i
    have hy : ∀ i, y i ∈ S := fun i ↦ by dsimp [y]; split_ifs <;> [exact hξ_mem; exact hξ i]
    have hsum : ∑ i, w i * (f (y i) - lam * ‖y i - ξHat i‖) =
        w i₀ * (f ξ - lam * ‖ξ - ξHat i₀‖) + rest := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      congr 1
      · simp [y]
      · exact Finset.sum_congr rfl fun i hi ↦ by simp [y, Finset.ne_of_mem_erase hi]
    have hp := hpointwise y hy
    rw [hsum] at hp
    exact (le_div_iff₀ hi₀_pos).mpr (by linarith)
  have hbdd_all : ∀ i, BddAbove ((fun ξ ↦ f ξ - lam * ‖ξ - ξHat i‖) '' S) :=
    bddAbove_sub_mul_norm_of_exists hlam i₀ hbdd_i0
  have hdual_le : wassersteinDualObj S ξHat w ε f lam ≤ pStar := by
    rw [wassersteinDualObj_apply]
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    have hnear : ∀ i : κ, ∃ ξ ∈ S,
        sSup ((fun ζ ↦ f ζ - lam * ‖ζ - ξHat i‖) '' S) - η <
          f ξ - lam * ‖ξ - ξHat i‖ := fun i ↦ by
      obtain ⟨_, ⟨ξ, hξ_i, rfl⟩, hlt⟩ :=
        exists_lt_of_lt_csSup (s := (fun ζ ↦ f ζ - lam * ‖ζ - ξHat i‖) '' S)
          ⟨_, ⟨ξHat i, hξ i, rfl⟩⟩ (sub_lt_self _ hη)
      exact ⟨ξ, hξ_i, hlt⟩
    choose y hy_mem hy_lt using hnear
    have hp := hpointwise y hy_mem
    have hsum_near : ∑ i, w i * (sSup ((fun ζ ↦ f ζ - lam * ‖ζ - ξHat i‖) '' S) - η) ≤
        ∑ i, w i * (f (y i) - lam * ‖y i - ξHat i‖) :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hy_lt i).le (hw.nonneg i)
    have hsum_split : ∑ i, w i * (sSup ((fun ζ ↦ f ζ - lam * ‖ζ - ξHat i‖) '' S) - η) =
        (∑ i, w i * sSup ((fun ζ ↦ f ζ - lam * ‖ζ - ξHat i‖) '' S)) - η := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw.sum_eq_one, one_mul]
    linarith [hsum_split, hsum_near, hp]
  have hpStar_le_of : ∀ {mu : ℝ}, 0 ≤ mu →
      (∀ i, BddAbove ((fun ξ ↦ f ξ - mu * ‖ξ - ξHat i‖) '' S)) →
      pStar ≤ wassersteinDualObj S ξHat w ε f mu := fun {mu} hmu hmu_bdd ↦
    csSup_le (Set.Nonempty.image _ ⟨_, finiteProbMeasure_center_mem_ball hξ hw ε⟩)
      fun _ ⟨Q, hQ, hQeq⟩ ↦
        hQeq ▸ integral_le_wassersteinDualObj hw hε.le hQ (hf Q hQ) hmu hmu_bdd
  have heq : wassersteinDualObj S ξHat w ε f lam = pStar :=
    le_antisymm hdual_le (hpStar_le_of hlam hbdd_all)
  refine ⟨lam, hlam, hbdd_all, ⟨⟨lam, ⟨hlam, hbdd_all⟩, rfl⟩, ?_⟩, heq⟩
  rintro _ ⟨mu, ⟨hmu, hmu_bdd⟩, rfl⟩
  exact heq ▸ hpStar_le_of hmu hmu_bdd

omit [BorelSpace E] [SecondCountableTopology E] in
private lemma sSup_integral_neg_eq_neg_sInf {S : Set E} {P₀ : Measure E} {ε : ℝ} (f : E → ℝ) :
    sSup ((fun Q ↦ ∫ ξ, -f ξ ∂Q) '' ChanceConstrained.wassersteinAmbiguityBall 1 S P₀ ε) =
      -sInf ((fun Q ↦ ∫ ξ, f ξ ∂Q) '' ChanceConstrained.wassersteinAmbiguityBall 1 S P₀ ε) := by
  have himg : (fun Q ↦ ∫ ξ, -f ξ ∂Q) '' ChanceConstrained.wassersteinAmbiguityBall 1 S P₀ ε =
      Neg.neg '' ((fun Q ↦ ∫ ξ, f ξ ∂Q) ''
        ChanceConstrained.wassersteinAmbiguityBall 1 S P₀ ε) := by
    ext y; simp [integral_neg, neg_eq_iff_eq_neg]
  rw [himg, Set.image_neg_eq_neg, Real.sSup_neg]

/-- **Strong Wasserstein duality and dual attainment (positive radius `0 < ε`, measurable linear
growth)**: for any measurable objective `f` with linear growth on `S` and `0 < ε`, dual attainment
and zero duality gap hold against the finite-dimensional Wasserstein Lagrangian dual. -/
theorem exists_isLeast_wassersteinDualObj_of_pos {S : Set E} {ξHat : κ → E}
    (hξ : ∀ i, ξHat i ∈ S) {w : κ → ℝ} (hw : IsWeightVec w) {ε : ℝ} (hε : 0 < ε)
    {f : E → ℝ} (hf_meas : Measurable f) {C₁ C₂ : ℝ} (hgrowth : ∀ ξ ∈ S, |f ξ| ≤ C₁ + C₂ * ‖ξ‖) :
    ∃ lam : ℝ,
      0 ≤ lam ∧
      (∀ i, BddAbove ((fun ξ ↦ f ξ - lam * ‖ξ - ξHat i‖) '' S)) ∧
      IsLeast (wassersteinDualObj S ξHat w ε f ''
          {mu : ℝ | 0 ≤ mu ∧ ∀ i, BddAbove ((fun ξ ↦ f ξ - mu * ‖ξ - ξHat i‖) '' S)})
        (wassersteinDualObj S ξHat w ε f lam) ∧
      wassersteinDualObj S ξHat w ε f lam =
        sSup ((fun Q ↦ ∫ ξ, f ξ ∂Q) ''
          ChanceConstrained.wassersteinAmbiguityBall 1 S (finiteProbMeasure ξHat w) ε) :=
  exists_isLeast_wassersteinDualObj_of_pos_of_bddAbove hξ hw hε
    (fun _ hQ ↦ integrable_of_mem_wassersteinAmbiguityBall_of_linearGrowth hw hQ hf_meas hgrowth)
    (bddAbove_integral_wassersteinAmbiguityBall_of_linearGrowth hw hε.le hf_meas hgrowth)

/-- **Strong Wasserstein duality (`sup = inf`, positive radius `0 < ε`)**. -/
theorem sSup_integral_wassersteinAmbiguityBall_eq_sInf {S : Set E} {ξHat : κ → E}
    (hξ : ∀ i, ξHat i ∈ S) {w : κ → ℝ} (hw : IsWeightVec w) {ε : ℝ} (hε : 0 < ε)
    {f : E → ℝ} (hf_meas : Measurable f) {C₁ C₂ : ℝ} (hgrowth : ∀ ξ ∈ S, |f ξ| ≤ C₁ + C₂ * ‖ξ‖) :
    sSup ((fun Q ↦ ∫ ξ, f ξ ∂Q) ''
        ChanceConstrained.wassersteinAmbiguityBall 1 S (finiteProbMeasure ξHat w) ε) =
      sInf (wassersteinDualObj S ξHat w ε f ''
        {lam : ℝ | 0 ≤ lam ∧ ∀ i, BddAbove ((fun ξ ↦ f ξ - lam * ‖ξ - ξHat i‖) '' S)}) := by
  obtain ⟨_, _, _, hleast, heq⟩ := exists_isLeast_wassersteinDualObj_of_pos hξ hw hε hf_meas hgrowth
  exact heq.symm.trans hleast.csInf_eq.symm

/-- **Inf–sup minimization form of strong Wasserstein duality (`0 < ε`)** for expected profit /
utility objectives `sInf_{Q ∈ B_ε} ∫ f dQ = sSup_{lam ≥ 0} (...)`. -/
theorem sInf_integral_wassersteinAmbiguityBall_eq_sSup {S : Set E} {ξHat : κ → E}
    (hξ : ∀ i, ξHat i ∈ S) {w : κ → ℝ} (hw : IsWeightVec w) {ε : ℝ} (hε : 0 < ε)
    {f : E → ℝ} (hf_meas : Measurable f) {C₁ C₂ : ℝ} (hgrowth : ∀ ξ ∈ S, |f ξ| ≤ C₁ + C₂ * ‖ξ‖) :
    sInf ((fun Q ↦ ∫ ξ, f ξ ∂Q) ''
        ChanceConstrained.wassersteinAmbiguityBall 1 S (finiteProbMeasure ξHat w) ε) =
      -sInf (wassersteinDualObj S ξHat w ε (fun ξ ↦ -f ξ) ''
        {lam : ℝ | 0 ≤ lam ∧ ∀ i, BddAbove ((fun ξ ↦ -f ξ - lam * ‖ξ - ξHat i‖) '' S)}) := by
  have hsup := sSup_integral_wassersteinAmbiguityBall_eq_sInf hξ hw hε hf_meas.neg
    fun ξ hξ_mem ↦ by simpa [abs_neg] using hgrowth ξ hξ_mem
  simp only [Pi.neg_apply, sSup_integral_neg_eq_neg_sInf] at hsup
  exact neg_eq_iff_eq_neg.mp hsup

/-- **Strong Wasserstein duality and dual attainment for globally Lipschitz objectives across all
`0 ≤ ε`** (including `ε = 0`). -/
theorem exists_isLeast_wassersteinDualObj_of_lipschitz {S : Set E} {ξHat : κ → E}
    (hξ : ∀ i, ξHat i ∈ S) {w : κ → ℝ} (hw : IsWeightVec w) {ε : ℝ} (hε : 0 ≤ ε)
    {L : NNReal} {f : E → ℝ} (hf_lip : LipschitzWith L f) :
    ∃ lam : ℝ,
      0 ≤ lam ∧
      (∀ i, BddAbove ((fun ξ ↦ f ξ - lam * ‖ξ - ξHat i‖) '' S)) ∧
      IsLeast (wassersteinDualObj S ξHat w ε f ''
          {mu : ℝ | 0 ≤ mu ∧ ∀ i, BddAbove ((fun ξ ↦ f ξ - mu * ‖ξ - ξHat i‖) '' S)})
        (wassersteinDualObj S ξHat w ε f lam) ∧
      wassersteinDualObj S ξHat w ε f lam =
        sSup ((fun Q ↦ ∫ ξ, f ξ ∂Q) ''
          ChanceConstrained.wassersteinAmbiguityBall 1 S (finiteProbMeasure ξHat w) ε) := by
  have hf_meas : Measurable f := hf_lip.continuous.measurable
  have hgrowth : ∀ ξ ∈ S, |f ξ| ≤ |f 0| + (L : ℝ) * ‖ξ‖ := fun ξ _ ↦ by
    have hdiff : |f ξ - f 0| ≤ (L : ℝ) * ‖ξ‖ := by
      simpa [Real.dist_eq, dist_zero_right] using hf_lip.dist_le_mul ξ 0
    have := abs_sub_abs_le_abs_sub (f ξ) (f 0)
    linarith
  rcases lt_or_eq_of_le hε with hε_pos | rfl
  · exact exists_isLeast_wassersteinDualObj_of_pos hξ hw hε_pos hf_meas hgrowth
  · have hbdd_L : ∀ i, BddAbove ((fun ξ ↦ f ξ - (L : ℝ) * ‖ξ - ξHat i‖) '' S) := fun i ↦
      ⟨f (ξHat i), by
        rintro _ ⟨ξ, _, rfl⟩
        have hdiff : |f ξ - f (ξHat i)| ≤ (L : ℝ) * ‖ξ - ξHat i‖ := by
          simpa [Real.dist_eq, dist_eq_norm] using hf_lip.dist_le_mul ξ (ξHat i)
        linarith [(le_abs_self _).trans hdiff]⟩
    have hval_L : wassersteinDualObj S ξHat w 0 f (L : ℝ) = ∑ i, w i * f (ξHat i) := by
      rw [wassersteinDualObj_apply, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsSup : sSup ((fun ξ ↦ f ξ - (L : ℝ) * ‖ξ - ξHat i‖) '' S) = f (ξHat i) :=
        le_antisymm (csSup_le ⟨_, ⟨ξHat i, hξ i, rfl⟩⟩ (by
            rintro _ ⟨ξ, _, rfl⟩
            have hdiff : |f ξ - f (ξHat i)| ≤ (L : ℝ) * ‖ξ - ξHat i‖ := by
              simpa [Real.dist_eq, dist_eq_norm] using hf_lip.dist_le_mul ξ (ξHat i)
            linarith [(le_abs_self _).trans hdiff]))
          (le_csSup (hbdd_L i) ⟨ξHat i, hξ i, by simp⟩)
      rw [hsSup]
    have hP₀_mem := finiteProbMeasure_center_mem_ball hξ hw 0
    have hprimal_eq :
        sSup ((fun Q ↦ ∫ ξ, f ξ ∂Q) ''
          ChanceConstrained.wassersteinAmbiguityBall 1 S (finiteProbMeasure ξHat w) 0) =
        ∑ i, w i * f (ξHat i) := by
      refine le_antisymm (csSup_le (Set.Nonempty.image _ ⟨_, hP₀_mem⟩) (by
          rintro _ ⟨Q, hQ, rfl⟩
          have hle := integral_le_wassersteinDualObj hw le_rfl hQ
            (integrable_of_mem_wassersteinAmbiguityBall_of_linearGrowth hw hQ hf_meas hgrowth)
            L.coe_nonneg hbdd_L
          rwa [hval_L] at hle)) ?_
      have hbddP := bddAbove_integral_wassersteinAmbiguityBall_of_linearGrowth
        (ξHat := ξHat) hw le_rfl hf_meas hgrowth
      simpa [integral_finiteProbMeasure ξHat hw.nonneg f, smul_eq_mul] using
        le_csSup hbddP ⟨_, hP₀_mem, rfl⟩
    refine ⟨(L : ℝ), L.coe_nonneg, hbdd_L, ⟨⟨(L : ℝ), ⟨L.coe_nonneg, hbdd_L⟩, rfl⟩, ?_⟩,
      hval_L.trans hprimal_eq.symm⟩
    rintro _ ⟨mu, ⟨hmu, hmu_bdd⟩, rfl⟩
    rw [hval_L, ← hprimal_eq]
    refine csSup_le (Set.Nonempty.image _ ⟨_, hP₀_mem⟩) ?_
    rintro _ ⟨Q, hQ, rfl⟩
    exact integral_le_wassersteinDualObj hw le_rfl hQ
      (integrable_of_mem_wassersteinAmbiguityBall_of_linearGrowth hw hQ hf_meas hgrowth)
      hmu hmu_bdd

/-- **Strong Wasserstein duality (`sup = inf`) for globally Lipschitz objectives across `0 ≤ ε`**.
-/
theorem sSup_integral_wassersteinAmbiguityBall_eq_sInf_of_lipschitz {S : Set E} {ξHat : κ → E}
    (hξ : ∀ i, ξHat i ∈ S) {w : κ → ℝ} (hw : IsWeightVec w) {ε : ℝ} (hε : 0 ≤ ε)
    {L : NNReal} {f : E → ℝ} (hf_lip : LipschitzWith L f) :
    sSup ((fun Q ↦ ∫ ξ, f ξ ∂Q) ''
        ChanceConstrained.wassersteinAmbiguityBall 1 S (finiteProbMeasure ξHat w) ε) =
      sInf (wassersteinDualObj S ξHat w ε f ''
        {lam : ℝ | 0 ≤ lam ∧ ∀ i, BddAbove ((fun ξ ↦ f ξ - lam * ‖ξ - ξHat i‖) '' S)}) := by
  obtain ⟨_, _, _, hleast, heq⟩ :=
    exists_isLeast_wassersteinDualObj_of_lipschitz hξ hw hε hf_lip
  exact heq.symm.trans hleast.csInf_eq.symm

/-- **Inf–sup minimization form of strong Wasserstein duality for Lipschitz objectives
(`0 ≤ ε`)**. -/
theorem sInf_integral_wassersteinAmbiguityBall_eq_sSup_of_lipschitz {S : Set E} {ξHat : κ → E}
    (hξ : ∀ i, ξHat i ∈ S) {w : κ → ℝ} (hw : IsWeightVec w) {ε : ℝ} (hε : 0 ≤ ε)
    {L : NNReal} {f : E → ℝ} (hf_lip : LipschitzWith L f) :
    sInf ((fun Q ↦ ∫ ξ, f ξ ∂Q) ''
        ChanceConstrained.wassersteinAmbiguityBall 1 S (finiteProbMeasure ξHat w) ε) =
      -sInf (wassersteinDualObj S ξHat w ε (fun ξ ↦ -f ξ) ''
        {lam : ℝ | 0 ≤ lam ∧ ∀ i, BddAbove ((fun ξ ↦ -f ξ - lam * ‖ξ - ξHat i‖) '' S)}) := by
  have hsup := sSup_integral_wassersteinAmbiguityBall_eq_sInf_of_lipschitz hξ hw hε hf_lip.neg
  simp only [Pi.neg_apply, sSup_integral_neg_eq_neg_sInf] at hsup
  exact neg_eq_iff_eq_neg.mp hsup

end StrongDuality

/-! ### 4. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Active strong duality witness on `ℝ`: for `S = Set.Icc (-2) 2`, two samples `![0, 1]` with
weights `![1 / 2, 1 / 2]`, `ε = 1 / 2`, and `f ξ = ξ`, strong duality holds with value `1`,
attained at `lam★ = 1`. -/
theorem wasserstein_duality_real_witness :
    let S : Set ℝ := Set.Icc (-2 : ℝ) 2
    let ξHat : Fin 2 → ℝ := ![0, 1]
    let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let f : ℝ → ℝ := fun ξ ↦ ξ
    sSup ((fun Q ↦ ∫ ξ, f ξ ∂Q) ''
        ChanceConstrained.wassersteinAmbiguityBall 1 S (finiteProbMeasure ξHat w) (1 / 2)) = 1 ∧
      wassersteinDualObj S ξHat w (1 / 2) f 1 = 1 := by
  intro S ξHat w f
  have hw : IsWeightVec w := by
    refine ⟨fun i ↦ ?_, by simp [w, Fin.sum_univ_two]; norm_num⟩
    fin_cases i <;> norm_num [w]
  have hξ : ∀ i, ξHat i ∈ S := fun i ↦ by fin_cases i <;> norm_num [ξHat, S]
  have hdual : wassersteinDualObj S ξHat w (1 / 2) f 1 = 1 := by
    rw [wassersteinDualObj_apply]
    have hs0 : sSup ((fun ξ : ℝ ↦ ξ - 1 * ‖ξ - 0‖) '' S) = 0 := by
      refine le_antisymm (csSup_le ⟨0, ⟨0, ⟨by norm_num, by norm_num⟩, by simp⟩⟩ ?_)
        (le_csSup ⟨0, ?_⟩ ⟨0, ⟨by norm_num, by norm_num⟩, by simp⟩)
      · rintro _ ⟨ξ, _, rfl⟩
        dsimp only
        rw [sub_zero, one_mul, Real.norm_eq_abs]
        linarith [le_abs_self ξ]
      · rintro _ ⟨ξ, _, rfl⟩
        dsimp only
        rw [sub_zero, one_mul, Real.norm_eq_abs]
        linarith [le_abs_self ξ]
    have hs1 : sSup ((fun ξ : ℝ ↦ ξ - 1 * ‖ξ - 1‖) '' S) = 1 := by
      refine le_antisymm (csSup_le ⟨1, ⟨1, ⟨by norm_num, by norm_num⟩, by simp⟩⟩ ?_)
        (le_csSup ⟨1, ?_⟩ ⟨1, ⟨by norm_num, by norm_num⟩, by simp⟩)
      · rintro _ ⟨ξ, _, rfl⟩
        dsimp only
        rw [one_mul, Real.norm_eq_abs]
        linarith [le_abs_self (ξ - 1)]
      · rintro _ ⟨ξ, _, rfl⟩
        dsimp only
        rw [one_mul, Real.norm_eq_abs]
        linarith [le_abs_self (ξ - 1)]
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, ξHat, w]
    rw [hs0, hs1]
    norm_num
  have hbdd_1 : ∀ i, BddAbove ((fun ξ ↦ f ξ - (1 : ℝ) * ‖ξ - ξHat i‖) '' S) :=
    fun i ↦ bddAbove_sub_mul_norm_of_linearGrowth (C₁ := 0) (C₂ := 1)
      (fun ξ _ ↦ by simpa [f] using le_abs_self ξ) zero_le_one le_rfl i
  have hle : sSup ((fun Q ↦ ∫ ξ, f ξ ∂Q) ''
      ChanceConstrained.wassersteinAmbiguityBall 1 S (finiteProbMeasure ξHat w) (1 / 2)) ≤ 1 := by
    suffices hle_dual : sSup ((fun Q ↦ ∫ ξ, f ξ ∂Q) ''
        ChanceConstrained.wassersteinAmbiguityBall 1 S (finiteProbMeasure ξHat w) (1 / 2)) ≤
        wassersteinDualObj S ξHat w (1 / 2) f 1 by linarith [hdual]
    refine csSup_le (Set.Nonempty.image (fun Q ↦ ∫ ξ, f ξ ∂Q)
      ⟨_, finiteProbMeasure_center_mem_ball hξ hw (1 / 2)⟩) ?_
    rintro _ ⟨Q, hQ, rfl⟩
    exact integral_le_wassersteinDualObj hw (by norm_num) hQ
      (integrable_of_mem_wassersteinAmbiguityBall_of_linearGrowth (C₁ := 0) (C₂ := 1) hw hQ
        measurable_id fun ξ _ ↦ by dsimp [f]; simp) zero_le_one hbdd_1
  let Q₁ : Measure ℝ := finiteProbMeasure ![0, 2] w
  have hQ₁_mem : Q₁ ∈
      ChanceConstrained.wassersteinAmbiguityBall 1 S (finiteProbMeasure ξHat w) (1 / 2) := by
    have hprob : IsProbabilityMeasure Q₁ := isProbabilityMeasure_finiteProbMeasure _ hw
    have hsupp : Q₁ Sᶜ = 0 := by
      rw [finiteProbMeasure_apply_of_measurableSingletonClass]
      simp [Fin.sum_univ_two, Set.indicator_of_notMem, S]
    refine ⟨hprob, hsupp, ?_⟩
    rw [TauCeti.wassersteinEDist_one_eq_transportCost measurable_edist]
    let W : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then w i else 0
    have hW : IsDiscreteCoupling w w W := isDiscreteCoupling_diag hw.nonneg
    let target : Fin 2 → ℝ := ![0, 2]
    have hπ := isCoupling_discreteCouplingMeasure ξHat target hW
    rw [TauCeti.transportCost_comm (fun x y ↦ edist_comm x y)]
    refine (TauCeti.transportCost_le_lintegral hπ (fun z : ℝ × ℝ ↦ edist z.1 z.2)).trans ?_
    rw [lintegral_discreteCouplingMeasure]
    simp [W, w, ξHat, target, Fin.sum_univ_two, edist_dist, Real.dist_eq]
    norm_num
  have hbddP := bddAbove_integral_wassersteinAmbiguityBall_of_linearGrowth (S := S) (ξHat := ξHat)
    (ε := (1 / 2 : ℝ)) (C₁ := 0) (C₂ := 1) hw (by norm_num) measurable_id
    (fun ξ _ ↦ by dsimp [f]; simp)
  have hge : 1 ≤ sSup ((fun Q ↦ ∫ ξ, f ξ ∂Q) ''
      ChanceConstrained.wassersteinAmbiguityBall 1 S (finiteProbMeasure ξHat w) (1 / 2)) := by
    have hdir : ∫ ξ, f ξ ∂Q₁ ≤ sSup ((fun Q ↦ ∫ ξ, f ξ ∂Q) ''
        ChanceConstrained.wassersteinAmbiguityBall 1 S (finiteProbMeasure ξHat w) (1 / 2)) :=
      le_csSup hbddP ⟨Q₁, hQ₁_mem, rfl⟩
    have hQ₁_int : ∫ ξ, f ξ ∂Q₁ = 1 := by
      dsimp only [Q₁]
      rw [integral_finiteProbMeasure _ hw.nonneg]
      simp [w, f, Fin.sum_univ_two]
    linarith [hdir, hQ₁_int]
  exact ⟨le_antisymm hle hge, hdual⟩

/-- Zero-radius Lipschitz strong duality witness on `ℝ`: at `ε = 0`, the worst-case expectation of
`f ξ = max ξ 0` over `B_0(finiteProbMeasure ![0, -2] ![1 / 2, 1 / 2])` equals `0`, agreeing with
the dual infimum. -/
theorem wasserstein_duality_zero_radius_lipschitz_witness :
    let ξHat : Fin 2 → ℝ := ![0, -2]
    let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let f : ℝ → ℝ := fun ξ ↦ max ξ 0
    sInf (wassersteinDualObj Set.univ ξHat w 0 f ''
        {lam : ℝ | 0 ≤ lam ∧
          ∀ i, BddAbove ((fun ξ ↦ f ξ - lam * ‖ξ - ξHat i‖) '' Set.univ)}) = 0 := by
  intro ξHat w f
  have hw : IsWeightVec w := ⟨fun i ↦ by fin_cases i <;> norm_num [w],
    by simp [w, Fin.sum_univ_two]; norm_num⟩
  have hξ : ∀ i, ξHat i ∈ (Set.univ : Set ℝ) := fun _ ↦ Set.mem_univ _
  have hf_lip : LipschitzWith 1 f := by
    simpa using LipschitzWith.id.max (LipschitzWith.const (0 : ℝ))
  rw [← sSup_integral_wassersteinAmbiguityBall_eq_sInf_of_lipschitz hξ hw le_rfl hf_lip]
  have hball_eq : ChanceConstrained.wassersteinAmbiguityBall 1 (Set.univ : Set ℝ)
      (finiteProbMeasure ξHat w) 0 = {finiteProbMeasure ξHat w} := by
    have := isProbabilityMeasure_finiteProbMeasure ξHat hw
    exact ChanceConstrained.wassersteinAmbiguityBall_zero_eq_singleton 1 Set.univ _ one_ne_zero
      (by simp)
  rw [hball_eq, Set.image_singleton, csSup_singleton,
    integral_finiteProbMeasure ξHat hw.nonneg f]
  simp [ξHat, w, f, Fin.sum_univ_two]

end Witnesses

end Optimization
