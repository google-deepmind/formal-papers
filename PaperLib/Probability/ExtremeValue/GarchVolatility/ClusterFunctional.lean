/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.ExtremeValue.GarchVolatility.RegularVariation

import Mathlib.Probability.IdentDistribIndep
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# GARCH(1,1) Anti-Clustering and Extremal Cluster Functionals

Anti-clustering bound (`PaperLib.ProbabilityTheory.tendsto_garchVol_anticlustering`), exact
spectral-to-forward-product identity with tail index $2\alpha$ and per-index truncation
$\mathbf{1}_{|y_v| \le K}$ (`PaperLib.ProbabilityTheory.garchExtremalFunctional_eq_spectral`), and
a concrete $m = 1$ Bernoulli evaluation
(`PaperLib.ProbabilityTheory.garchExtremalFunctional_bernoulli_one`), all proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.ProbabilityTheory.garchForwardResid`: forward additive residual sum
  $W_v^{(0)} = \alpha_0 \sum_{r=0}^{v-1} \prod_{j=r+1}^{v-1} A_j$ for the causal GARCH(1,1)
  volatility recursion.

## Main results

- `PaperLib.ProbabilityTheory.garchForwardResid_zero`,
  `PaperLib.ProbabilityTheory.garchForwardResid_one`,
  `PaperLib.ProbabilityTheory.garchForwardResid_succ`,
  `PaperLib.ProbabilityTheory.garchForwardResid_nonneg`,
  `PaperLib.ProbabilityTheory.measurable_garchForwardResid`,
  `PaperLib.ProbabilityTheory.garchVol_sq_nat_eq_mul_add_garchForwardResid`,
  `PaperLib.ProbabilityTheory.garchForwardResid_le_garchVol_sq`: algebraic, measurability, and
  unrolling API for `garchForwardResid`.
- `PaperLib.ProbabilityTheory.tendsto_garchVol_anticlustering`: double-limit anti-clustering bound
  for stationary GARCH(1,1) volatility under fractional moment contraction and regular variation.
- `PaperLib.ProbabilityTheory.garchExtremalFunctional_eq_spectral`: exact spectral-to-forward
  representation of extremal cluster functionals.
- `PaperLib.ProbabilityTheory.garchExtremalFunctional_bernoulli_one`: concrete `m = 1` symmetric
  Bernoulli evaluation giving `1 / 4`.

## References

- Bojan Basrak, Richard A. Davis, and Thomas Mikosch, *Regular variation of GARCH processes*,
  Stochastic Process. Appl. **99** (2002), no. 1, 95–115,
  `doi:10.1016/s0304-4149(01)00156-9`.
- Thomas Mikosch and Cătălin Stărică, *Limit theory for the sample autocorrelations and extremes of
  a GARCH(1,1) process*, Ann. Statist. **28** (2000), no. 5, 1427–1451,
  `doi:10.1214/aos/1015957401`.
- Sidney I. Resnick, *Heavy-Tail Phenomena: Probabilistic and Statistical Modeling*, Springer, New
  York, 2007, `doi:10.1007/978-0-387-45024-7`.
- Malcolm R. Leadbetter, Georg Lindgren, and Holger Rootzén, *Extremes and Related Properties of
  Random Sequences and Processes*, Springer-Verlag, New York, 1983,
  `doi:10.1007/978-1-4612-5449-2`.
* Mads Stehr, Anders Rønn-Nielsen, *Extremes of regularly varying stochastic volatility fields*,
  arXiv:2301.10113 (2023) (source licensed under CC BY 4.0).

## Tags

GARCH(1,1), anti-clustering, extremal cluster functional, spectral measure, regular variation
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology TauCeti TauCeti.Probability _root_.ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. Forward Residual API and Anti-Clustering -/

section AntiClustering

variable {Ω : Type*}

/-- Forward residual sum `W_v^{(0)} = α₀ ∑_{r < v} ∏_{j ∈ Ico (r + 1) v} A_j` for `v : ℕ`. -/
@[expose] def garchForwardResid (α₀ α₁ β₁ : ℝ) (ξ : ℤ → Ω → ℝ) (v : ℕ) (ω : Ω) : ℝ :=
  α₀ * ∑ r ∈ Finset.range v, ∏ j ∈ Finset.Ico (r + 1) v, garchFactor α₁ β₁ ξ (j : ℤ) ω

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.garchForwardResid`. -/
theorem garchForwardResid_def (α₀ α₁ β₁ : ℝ) (ξ : ℤ → Ω → ℝ) (v : ℕ) (ω : Ω) :
    garchForwardResid α₀ α₁ β₁ ξ v ω =
      α₀ * ∑ r ∈ Finset.range v,
        ∏ j ∈ Finset.Ico (r + 1) v, garchFactor α₁ β₁ ξ (j : ℤ) ω := rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.garchForwardResid`. -/
@[grind =]
theorem garchForwardResid_apply (α₀ α₁ β₁ : ℝ) (ξ : ℤ → Ω → ℝ) (v : ℕ) (ω : Ω) :
    garchForwardResid α₀ α₁ β₁ ξ v ω =
      α₀ * ∑ r ∈ Finset.range v,
        ∏ j ∈ Finset.Ico (r + 1) v, garchFactor α₁ β₁ ξ (j : ℤ) ω := rfl

/-- Zero-step evaluation `garchForwardResid α₀ α₁ β₁ ξ 0 ω = 0`. -/
@[simp]
theorem garchForwardResid_zero (α₀ α₁ β₁ : ℝ) (ξ : ℤ → Ω → ℝ) (ω : Ω) :
    garchForwardResid α₀ α₁ β₁ ξ 0 ω = 0 := by
  simp [garchForwardResid_apply]

/-- One-step evaluation `garchForwardResid α₀ α₁ β₁ ξ 1 ω = α₀`. -/
@[simp]
theorem garchForwardResid_one (α₀ α₁ β₁ : ℝ) (ξ : ℤ → Ω → ℝ) (ω : Ω) :
    garchForwardResid α₀ α₁ β₁ ξ 1 ω = α₀ := by
  simp [garchForwardResid_apply]

/-- One-step forward recurrence for `PaperLib.ProbabilityTheory.garchForwardResid`. -/
theorem garchForwardResid_succ (α₀ α₁ β₁ : ℝ) (ξ : ℤ → Ω → ℝ) (v : ℕ) (ω : Ω) :
    garchForwardResid α₀ α₁ β₁ ξ (v + 1) ω =
      α₀ + garchFactor α₁ β₁ ξ (v : ℤ) ω * garchForwardResid α₀ α₁ β₁ ξ v ω := by
  simp only [garchForwardResid_apply, Finset.sum_range_succ, Finset.Ico_self, Finset.prod_empty]
  have hterm (r : ℕ) (hr : r ∈ Finset.range v) :
      ∏ j ∈ Finset.Ico (r + 1) (v + 1), garchFactor α₁ β₁ ξ (j : ℤ) ω =
        garchFactor α₁ β₁ ξ (v : ℤ) ω *
          ∏ j ∈ Finset.Ico (r + 1) v, garchFactor α₁ β₁ ξ (j : ℤ) ω := by
    have hrv : r + 1 ≤ v := Finset.mem_range.mp hr
    rw [Finset.prod_Ico_succ_top hrv, mul_comm]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  ring

/-- Nonnegativity of `PaperLib.ProbabilityTheory.garchForwardResid` for nonnegative parameters. -/
theorem garchForwardResid_nonneg {α₀ α₁ β₁ : ℝ} (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hβ₁ : 0 ≤ β₁)
    (ξ : ℤ → Ω → ℝ) (v : ℕ) (ω : Ω) :
    0 ≤ garchForwardResid α₀ α₁ β₁ ξ v ω := by
  rw [garchForwardResid_apply]
  refine mul_nonneg hα₀ (Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ ?_)
  exact hβ₁.trans (garchFactor_ge hα₁ ξ _ ω)

/-- Unrolled squared-volatility identity `Z_v^2 = (∏_{j < v} A_j) * Z_0^2 + W_v^{(0)}`. -/
theorem garchVol_sq_nat_eq_mul_add_garchForwardResid {α₀ α₁ β₁ : ℝ} (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁)
    (hβ₁ : 0 ≤ β₁) {ξ : ℤ → Ω → ℝ} {ω : Ω}
    (hω : ∀ u : ℤ, Summable (fun k : ℕ ↦
      ∏ j ∈ Finset.range (k + 1), garchFactor α₁ β₁ ξ (u - 1 - (j : ℤ)) ω))
    (v : ℕ) :
    (garchVol α₀ α₁ β₁ ξ (v : ℤ) ω) ^ 2 =
      (∏ j ∈ Finset.range v, garchFactor α₁ β₁ ξ (j : ℤ) ω) *
        (garchVol α₀ α₁ β₁ ξ 0 ω) ^ 2 + garchForwardResid α₀ α₁ β₁ ξ v ω := by
  rw [garchVol_sq hα₀ hα₁ hβ₁, show (v : ℤ) = -(0 : ℤ) + v by ring,
    garchSqSeries_unroll_nat hω 0 v, garchVol_sq hα₀ hα₁ hβ₁, garchForwardResid_apply]
  simp only [neg_zero, zero_add]

/-- Forward residual lower bound `W_v^{(0)} ≤ Z_v^2` under causal perpetuity summability. -/
theorem garchForwardResid_le_garchVol_sq {α₀ α₁ β₁ : ℝ} (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁)
    (hβ₁ : 0 ≤ β₁) {ξ : ℤ → Ω → ℝ} {ω : Ω}
    (hω : ∀ u : ℤ, Summable (fun k : ℕ ↦
      ∏ j ∈ Finset.range (k + 1), garchFactor α₁ β₁ ξ (u - 1 - (j : ℤ)) ω))
    (v : ℕ) :
    garchForwardResid α₀ α₁ β₁ ξ v ω ≤ (garchVol α₀ α₁ β₁ ξ (v : ℤ) ω) ^ 2 := by
  rw [garchVol_sq_nat_eq_mul_add_garchForwardResid hα₀ hα₁ hβ₁ hω v]
  exact le_add_of_nonneg_left (mul_nonneg
    (Finset.prod_nonneg fun _ _ ↦ hβ₁.trans (garchFactor_ge hα₁ ξ _ ω))
    (sq_nonneg _))

variable [MeasurableSpace Ω]

/-- Measurability of `PaperLib.ProbabilityTheory.garchForwardResid` for measurable innovations. -/
@[fun_prop]
theorem measurable_garchForwardResid (α₀ : ℝ) {α₁ β₁ : ℝ} {ξ : ℤ → Ω → ℝ}
    (hξ : ∀ u, Measurable (ξ u)) (v : ℕ) : Measurable (garchForwardResid α₀ α₁ β₁ ξ v) :=
  (Finset.measurable_fun_sum _ fun _ _ ↦ Finset.measurable_fun_prod _ fun _ _ ↦
    measurable_garchFactor α₁ β₁ hξ _).const_mul α₀

omit [MeasurableSpace Ω] in
private lemma measurable_garchFactor_blockSigma (α₁ β₁ : ℝ) {ξ : ℤ → Ω → ℝ} {S : Set ℤ}
    {u : ℤ} (hu : u ∈ S) :
    Measurable[TauCeti.Probability.blockSigma ξ S] (garchFactor α₁ β₁ ξ u) := by
  let _ : MeasurableSpace Ω := TauCeti.Probability.blockSigma ξ S
  have hξu : Measurable (ξ u) := TauCeti.Probability.measurable_blockSigma_of_mem hu
  exact ((hξu.pow_const 2).const_mul α₁).add_const β₁

omit [MeasurableSpace Ω] in
private lemma measurable_garchForward_blockSigma (α₀ α₁ β₁ : ℝ) {ξ : ℤ → Ω → ℝ} (v : ℕ) :
    Measurable[TauCeti.Probability.blockSigma ξ {u : ℤ | 0 ≤ u}]
      (fun ω ↦ (Real.sqrt (∏ j ∈ Finset.range v, garchFactor α₁ β₁ ξ (j : ℤ) ω),
        garchForwardResid α₀ α₁ β₁ ξ v ω)) := by
  let _ : MeasurableSpace Ω := TauCeti.Probability.blockSigma ξ {u : ℤ | 0 ≤ u}
  have hA (j : ℕ) : Measurable (garchFactor α₁ β₁ ξ (j : ℤ)) :=
    measurable_garchFactor_blockSigma α₁ β₁ (by simp : (j : ℤ) ∈ {u : ℤ | 0 ≤ u})
  exact ((Finset.measurable_fun_prod _ fun j _ ↦ hA j).sqrt).prodMk
    ((Finset.measurable_fun_sum _ fun _ _ ↦
      Finset.measurable_fun_prod _ fun j _ ↦ hA j).const_mul α₀)

private lemma indepFun_garchVol_zero_forward {P : Measure Ω} (α₀ : ℝ) {α₁ β₁ : ℝ}
    (hα₁ : 0 ≤ α₁) (hβ₁ : 0 ≤ β₁) {ξ : ℤ → Ω → ℝ}
    (hξ_meas : ∀ u, Measurable (ξ u)) (hξ_ind : iIndepFun ξ P) (v : ℕ) :
    IndepFun (garchVol α₀ α₁ β₁ ξ 0)
      (fun ω ↦ (Real.sqrt (∏ j ∈ Finset.range v, garchFactor α₁ β₁ ξ (j : ℤ) ω),
        garchForwardResid α₀ α₁ β₁ ξ v ω)) P :=
  TauCeti.Probability.indepFun_of_measurable_blockSigma
    (hξ_ind.precomp Subtype.val_injective) (fun u _ ↦ hξ_meas u)
    (Set.disjoint_left.mpr fun u (huS : u < 0) (huT : 0 ≤ u) ↦ huS.not_ge huT)
    (measurable_garchVol_blockSigma α₀ hα₁ hβ₁ 0)
    (measurable_garchForward_blockSigma α₀ α₁ β₁ v)

omit [MeasurableSpace Ω] in
private lemma sqrt_prod_garchFactor_rpow {α₁ β₁ γ : ℝ} (hα₁ : 0 ≤ α₁) (hβ₁ : 0 < β₁)
    (ξ : ℤ → Ω → ℝ) (v : ℕ) (ω : Ω) :
    (Real.sqrt (∏ j ∈ Finset.range v, garchFactor α₁ β₁ ξ (j : ℤ) ω)) ^ γ =
      ∏ j ∈ Finset.range v, (garchFactor α₁ β₁ ξ (j : ℤ) ω) ^ (γ / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Finset.prod_nonneg fun _ _ ↦
      (garchFactor_pos hα₁ hβ₁ ξ _ ω).le),
    show (1 / 2 : ℝ) * γ = γ / 2 by ring,
    finset_prod_rpow_of_pos _ (fun _ _ ↦ garchFactor_pos hα₁ hβ₁ ξ _ ω)]

private lemma anticlustering_lag_bound {P : Measure Ω} {α₀ α₁ β₁ α A_pot T_pot : ℝ}
    (hα₀ : 0 < α₀) (hα₁ : 0 ≤ α₁) (hβ₁ : 0 < β₁) (hα : 0 < α)
    (hT_pot : 0 < T_pot)
    {ξ : ℤ → Ω → ℝ} (hξ_meas : ∀ u, Measurable (ξ u)) (hξ_ind : iIndepFun ξ P)
    (hξ_id : ∀ u w, IdentDistrib (ξ u) (ξ w) P P)
    (hA_int : Integrable (fun ω ↦ (garchFactor α₁ β₁ ξ 0 ω) ^ (α / 2)) P)
    (haesum : ∀ᵐ ω ∂P, ∀ v : ℤ, Summable (fun k : ℕ ↦
      ∏ j ∈ Finset.range (k + 1), garchFactor α₁ β₁ ξ (v - 1 - (j : ℤ)) ω))
    (hf_pos : ∀ t ≥ T_pot, 0 < P.real {ω | t < garchVol α₀ α₁ β₁ ξ 0 ω})
    (hpot : ∀ t ≥ T_pot, ∀ y ≥ T_pot,
      P.real {ω | y < garchVol α₀ α₁ β₁ ξ 0 ω} / P.real {ω | t < garchVol α₀ α₁ β₁ ξ 0 ω} ≤
        A_pot * (y / t) ^ (-(2 * α)) * max ((y / t) ^ α) ((y / t) ^ (-α)))
    (v : ℕ) {u : ℝ} (hu : T_pot ≤ u) :
    P.real {ω | u < garchVol α₀ α₁ β₁ ξ (v : ℤ) ω ∧ u < garchVol α₀ α₁ β₁ ξ 0 ω} ≤
      (max A_pot 1 * (Real.sqrt 2) ^ α) *
          (∫ ω, (garchFactor α₁ β₁ ξ 0 ω) ^ (α / 2) ∂P) ^ v *
          P.real {ω | u < garchVol α₀ α₁ β₁ ξ 0 ω} +
        P.real {ω | u / Real.sqrt 2 < garchVol α₀ α₁ β₁ ξ 0 ω} *
          P.real {ω | u < garchVol α₀ α₁ β₁ ξ 0 ω} := by
  have := hξ_ind.isProbabilityMeasure
  let A := garchFactor α₁ β₁ ξ
  let Z := garchVol α₀ α₁ β₁ ξ
  let f : ℝ → ℝ := fun t ↦ P.real {ω | t < Z 0 ω}
  let P_v : Ω → ℝ := fun ω ↦ Real.sqrt (∏ j ∈ Finset.range v, A (j : ℤ) ω)
  let W_v : Ω → ℝ := garchForwardResid α₀ α₁ β₁ ξ v
  set ρ : ℝ := ∫ ω, (A 0 ω) ^ (α / 2) ∂P
  set C_pot : ℝ := max A_pot 1 * (Real.sqrt 2) ^ α
  have hmA : Measurable (fun x : ℝ ↦ (α₁ * x ^ 2 + β₁) ^ (α / 2)) := by fun_prop
  have hA_pow_int (j : ℕ) : Integrable (fun ω ↦ (A (j : ℤ) ω) ^ (α / 2)) P :=
    ((hξ_id (j : ℤ) 0).comp hmA).integrable_iff.mpr hA_int
  have hA_pow_eq (j : ℕ) : ∫ ω, (A (j : ℤ) ω) ^ (α / 2) ∂P = ρ :=
    ((hξ_id (j : ℤ) 0).comp hmA).integral_eq
  have hP_int : ∫ ω, (P_v ω) ^ α ∂P = ρ ^ v := by
    have heq : (fun ω ↦ (P_v ω) ^ α) = fun ω ↦ ∏ j : Fin v, (A (j : ℤ) ω) ^ (α / 2) := by
      ext ω
      rw [sqrt_prod_garchFactor_rpow hα₁ hβ₁ ξ v ω, ← Fin.prod_univ_eq_prod_range]
    rw [heq]
    have hInd : iIndepFun (fun j : Fin v ↦ fun ω ↦ (A (j : ℤ) ω) ^ (α / 2)) P :=
      (hξ_ind.precomp (fun _ _ h ↦ Fin.ext (Int.ofNat.inj h))).comp
        (fun _ x ↦ (α₁ * x ^ 2 + β₁) ^ (α / 2)) (fun _ ↦ hmA)
    have hmeas_j (j : Fin v) : AEStronglyMeasurable (fun ω ↦ (A (j : ℤ) ω) ^ (α / 2)) P :=
      ((measurable_garchFactor α₁ β₁ hξ_meas (j : ℤ)).pow_const _).aestronglyMeasurable
    rw [iIndepFun.integral_fun_prod_eq_prod_integral hInd hmeas_j]
    simp [hA_pow_eq]
  have hP_v_meas : Measurable P_v := (Finset.measurable_fun_prod (Finset.range v) fun j _ ↦
    measurable_garchFactor α₁ β₁ hξ_meas (j : ℤ)).sqrt
  -- Step 1: Split `{u < Z_v, u < Z_0}` into the multiplicative and forward-residual events.
  have hsub_ae : ({ω | u < Z (v : ℤ) ω ∧ u < Z 0 ω} : Set Ω) ≤ᵐ[P]
      ({ω | u / Real.sqrt 2 < P_v ω * Z 0 ω ∧ u < Z 0 ω} ∪
        {ω | u / Real.sqrt 2 < Real.sqrt (W_v ω) ∧ u < Z 0 ω}) := by
    filter_upwards [haesum] with ω hω hmem
    rcases hmem with ⟨hZv, hZ0⟩
    have hsq_eq : (Z (v : ℤ) ω) ^ 2 = (P_v ω * Z 0 ω) ^ 2 + W_v ω := by
      dsimp only [Z, P_v, W_v, A]
      rw [garchVol_sq_nat_eq_mul_add_garchForwardResid hα₀.le hα₁ hβ₁.le hω v, mul_pow,
        Real.sq_sqrt (Finset.prod_nonneg fun _ _ ↦ (garchFactor_pos hα₁ hβ₁ ξ _ ω).le)]
    have hu_sq : u ^ 2 < (P_v ω * Z 0 ω) ^ 2 + W_v ω := by
      have := pow_lt_pow_left₀ hZv (hT_pot.le.trans hu) two_ne_zero; linarith
    by_cases h1 : u / Real.sqrt 2 < P_v ω * Z 0 ω
    · exact Or.inl ⟨h1, hZ0⟩
    · refine Or.inr ⟨?_, hZ0⟩
      by_contra! h2
      have hp1 : (P_v ω * Z 0 ω) ^ 2 ≤ u ^ 2 / 2 := by
        have := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _)
          (garchVol_nonneg _ _ _ _ _ _)) (not_lt.mp h1) 2
        rwa [div_pow, Real.sq_sqrt zero_le_two] at this
      have hp2 : W_v ω ≤ u ^ 2 / 2 := by
        have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
        rwa [div_pow, Real.sq_sqrt zero_le_two,
          Real.sq_sqrt (garchForwardResid_nonneg hα₀.le hα₁ hβ₁.le ξ v ω)] at this
      linarith
  have hle_union : P.real {ω | u < Z (v : ℤ) ω ∧ u < Z 0 ω} ≤
      P.real {ω | u / Real.sqrt 2 < P_v ω * Z 0 ω ∧ u < Z 0 ω} +
        P.real {ω | u / Real.sqrt 2 < Real.sqrt (W_v ω) ∧ u < Z 0 ω} :=
    (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub_ae)).trans
      (measureReal_union_le _ _)
  have hind_base := indepFun_garchVol_zero_forward α₀ hα₁ hβ₁.le hξ_meas hξ_ind v
  -- Step 2: Bound the forward-residual term using independence and stationarity `Z_v ≃ Z_0`.
  have hpart2 : P.real {ω | u / Real.sqrt 2 < Real.sqrt (W_v ω) ∧ u < Z 0 ω} ≤
      f (u / Real.sqrt 2) * f u := by
    have hind_W : IndepFun (fun ω ↦ Real.sqrt (W_v ω)) (Z 0) P :=
      (hind_base.comp measurable_id measurable_snd.sqrt).symm
    have hinter : P.real {ω | u / Real.sqrt 2 < Real.sqrt (W_v ω) ∧ u < Z 0 ω} =
        P.real {ω | u / Real.sqrt 2 < Real.sqrt (W_v ω)} * f u := by
      have hm := hind_W.measure_inter_preimage_eq_mul (Set.Ioi (u / Real.sqrt 2)) (Set.Ioi u)
        measurableSet_Ioi measurableSet_Ioi
      have htr := congrArg ENNReal.toReal hm
      rwa [ENNReal.toReal_mul] at htr
    rw [hinter]
    have hW_le_Z : P.real {ω | u / Real.sqrt 2 < Real.sqrt (W_v ω)} ≤ f (u / Real.sqrt 2) := by
      have hsub : ({ω | u / Real.sqrt 2 < Real.sqrt (W_v ω)} : Set Ω) ≤ᵐ[P]
          {ω | u / Real.sqrt 2 < Z (v : ℤ) ω} := by
        filter_upwards [haesum] with ω hω hlt
        have hW_le : W_v ω ≤ (Z (v : ℤ) ω) ^ 2 :=
          garchForwardResid_le_garchVol_sq hα₀.le hα₁ hβ₁.le hω v
        have hsq : Real.sqrt (W_v ω) ≤ Z (v : ℤ) ω :=
          (Real.sqrt_le_sqrt hW_le).trans_eq (Real.sqrt_sq (garchVol_nonneg α₀ α₁ β₁ ξ (v : ℤ) ω))
        exact lt_of_lt_of_le hlt hsq
      have hid_v' : IdentDistrib (Z (v : ℤ)) (Z 0) P P := by
        have h := (identDistrib_garchVol_shift α₀ hα₁ hβ₁.le hξ_ind hξ_id (v : ℤ)).comp
          (measurable_pi_apply (0 : ℤ))
        simpa only [Function.comp_def, Z, zero_add] using h
      calc P.real {ω | u / Real.sqrt 2 < Real.sqrt (W_v ω)}
          ≤ P.real {ω | u / Real.sqrt 2 < Z (v : ℤ) ω} :=
            ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub)
        _ = f (u / Real.sqrt 2) := by
            have hm := hid_v'.measure_mem_eq (s := Set.Ioi (u / Real.sqrt 2)) measurableSet_Ioi
            exact congrArg ENNReal.toReal hm
    exact mul_le_mul_of_nonneg_right hW_le_Z measureReal_nonneg
  -- Step 3: Disintegrate the multiplicative term by conditioning on `P_v` and apply Potter's bound.
  have hpart1 : P.real {ω | u / Real.sqrt 2 < P_v ω * Z 0 ω ∧ u < Z 0 ω} ≤
      C_pot * ρ ^ v * f u := by
    have hind_P : IndepFun (Z 0) P_v P := hind_base.comp measurable_id measurable_fst
    let ψ : ℝ → ℝ → ℝ := fun z r ↦ if u / Real.sqrt 2 < r * z ∧ u < z then 1 else 0
    have hψ_meas : Measurable (Function.uncurry ψ) := Measurable.ite
      ((measurableSet_lt measurable_const (measurable_snd.mul measurable_fst)).inter
        (measurableSet_lt measurable_const measurable_fst))
      measurable_const measurable_const
    have hψ_int : Integrable (Function.uncurry ψ) ((P.map (Z 0)).prod (P.map P_v)) :=
      Integrable.of_bound hψ_meas.aestronglyMeasurable 1 (ae_of_all _ fun ⟨_, _⟩ ↦ by
        dsimp [ψ]; split_ifs <;> norm_num)
    have hZ_meas : Measurable (Z 0) := measurable_garchVol α₀ hα₁ hβ₁.le hξ_meas 0
    have hinner_eval (ω : Ω) : ∫ z : ℝ, ψ z (P_v ω) ∂(P.map (Z 0)) =
        P.real {ω' | u / Real.sqrt 2 < P_v ω * Z 0 ω' ∧ u < Z 0 ω'} := by
      let Sx : Set ℝ := {z : ℝ | u / Real.sqrt 2 < P_v ω * z} ∩ Set.Ioi u
      have hSx : MeasurableSet Sx :=
        (measurableSet_lt measurable_const (measurable_const.mul measurable_id)).inter
          measurableSet_Ioi
      have hind_x : (fun z : ℝ ↦ ψ z (P_v ω)) = Sx.indicator (fun _ ↦ (1 : ℝ)) := by
        ext z; dsimp [ψ, Sx, Set.mem_Ioi]; split_ifs with h <;> simp [h]
      rw [hind_x, integral_indicator hSx, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real_def, Measure.map_apply hZ_meas hSx]
      rfl
    have hrew : P.real {ω | u / Real.sqrt 2 < P_v ω * Z 0 ω ∧ u < Z 0 ω} =
        ∫ ω, P.real {ω' | u / Real.sqrt 2 < P_v ω * Z 0 ω' ∧ u < Z 0 ω'} ∂P := by
      have hS_meas : MeasurableSet {ω | u / Real.sqrt 2 < P_v ω * Z 0 ω ∧ u < Z 0 ω} :=
        (measurableSet_lt measurable_const (hP_v_meas.mul hZ_meas)).inter
          (measurableSet_lt measurable_const hZ_meas)
      have h1 : P.real {ω | u / Real.sqrt 2 < P_v ω * Z 0 ω ∧ u < Z 0 ω} =
          ∫ ω, Function.uncurry ψ (Z 0 ω, P_v ω) ∂P := by
        have hc : ∫ _ in {ω | u / Real.sqrt 2 < P_v ω * Z 0 ω ∧ u < Z 0 ω}, (1 : ℝ) ∂P =
            P.real {ω | u / Real.sqrt 2 < P_v ω * Z 0 ω ∧ u < Z 0 ω} := by
          rw [setIntegral_const, smul_eq_mul, mul_one]
        rw [← hc, ← integral_indicator hS_meas]
        exact integral_congr_ae (ae_of_all P fun ω ↦ by
          dsimp only [Function.uncurry, ψ]
          by_cases hω : u / Real.sqrt 2 < P_v ω * Z 0 ω ∧ u < Z 0 ω <;> simp [hω])
      rw [h1, ← integral_map (hZ_meas.prodMk hP_v_meas).aemeasurable hψ_meas.aestronglyMeasurable,
        hind_P.map_prod_eq_prod_map_map hZ_meas.aemeasurable hP_v_meas.aemeasurable,
        integral_prod_symm (Function.uncurry ψ) hψ_int]
      simp only [Function.uncurry]
      rw [integral_map hP_v_meas.aemeasurable
          hψ_meas.stronglyMeasurable.integral_prod_left.aestronglyMeasurable]
      exact integral_congr_ae (ae_of_all P hinner_eval)
    have hpt_r : ∀ ω, P.real {ω' | u / Real.sqrt 2 < P_v ω * Z 0 ω' ∧ u < Z 0 ω'} ≤
        C_pot * (P_v ω) ^ α * f u := fun ω ↦ by
      have hr_nn : 0 ≤ P_v ω := Real.sqrt_nonneg _
      have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
      rcases le_or_gt 1 (P_v ω * Real.sqrt 2) with hge1 | hlt1
      · have hle_f : P.real {ω' | u / Real.sqrt 2 < P_v ω * Z 0 ω' ∧ u < Z 0 ω'} ≤ f u :=
          measureReal_mono fun _ h ↦ h.2
        have h1_le : 1 ≤ (P_v ω * Real.sqrt 2) ^ α := Real.one_le_rpow hge1 hα.le
        have hA_le : 1 ≤ max A_pot 1 := le_max_right _ _
        have hfu_nn : 0 ≤ f u := measureReal_nonneg
        have hmul : f u ≤ (max A_pot 1 * (Real.sqrt 2) ^ α) * (P_v ω) ^ α * f u := by
          calc f u = 1 * (1 * f u) := by ring
            _ ≤ max A_pot 1 * ((P_v ω * Real.sqrt 2) ^ α * f u) :=
                mul_le_mul hA_le (mul_le_mul_of_nonneg_right h1_le hfu_nn)
                  (by linarith) (by positivity)
            _ = (max A_pot 1 * (Real.sqrt 2) ^ α) * (P_v ω) ^ α * f u := by
                rw [Real.mul_rpow hr_nn hsqrt2.le]; ring
        exact hle_f.trans (hmul.trans_eq (by dsimp [C_pot]))
      · rcases eq_or_lt_of_le hr_nn with hr0 | hr_pos
        · have h0 : {ω' | u / Real.sqrt 2 < P_v ω * Z 0 ω' ∧ u < Z 0 ω'} = ∅ := by
            ext ω'; simp [← hr0, div_nonneg (hT_pot.le.trans hu) hsqrt2.le]
          rw [h0, measureReal_empty]; positivity
        · have hrs_pos : 0 < P_v ω * Real.sqrt 2 := mul_pos hr_pos hsqrt2
          have hy_gt : u < u / (P_v ω * Real.sqrt 2) :=
            (lt_div_iff₀ hrs_pos).mpr (by nlinarith [hT_pot.trans_le hu])
          have hsub : {ω' | u / Real.sqrt 2 < P_v ω * Z 0 ω' ∧ u < Z 0 ω'} ⊆
              {ω' | u / (P_v ω * Real.sqrt 2) < Z 0 ω'} := fun ω' h ↦ by
            change u / (P_v ω * Real.sqrt 2) < Z 0 ω'
            rw [div_lt_iff₀ hrs_pos]
            have := (div_lt_iff₀ hsqrt2).mp h.1
            linarith
          have hpot1 := hpot u hu (u / (P_v ω * Real.sqrt 2)) (hu.trans hy_gt.le)
          have hdiv : (u / (P_v ω * Real.sqrt 2)) / u = (P_v ω * Real.sqrt 2)⁻¹ := by
            have hu_pos : 0 < u := hT_pot.trans_le hu
            field_simp [hu_pos.ne', hrs_pos.ne']
          have hle1 : (P_v ω * Real.sqrt 2) ^ α ≤ (P_v ω * Real.sqrt 2) ^ (-α) :=
            (Real.rpow_le_one hrs_pos.le hlt1.le hα.le).trans
              (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hrs_pos hlt1.le
                (neg_nonpos.mpr hα.le))
          simp only [hdiv, Real.inv_rpow hrs_pos.le, ← Real.rpow_neg hrs_pos.le, neg_neg,
            max_eq_left hle1] at hpot1
          have hf_u : 0 < f u := hf_pos u hu
          have hle_f : f (u / (P_v ω * Real.sqrt 2)) ≤
              A_pot * (P_v ω * Real.sqrt 2) ^ α * f u := by
            have h1 := (div_le_iff₀ hf_u).mp hpot1
            refine h1.trans_eq ?_
            have hpow : (P_v ω * Real.sqrt 2) ^ (2 * α) * (P_v ω * Real.sqrt 2) ^ (-α) =
                (P_v ω * Real.sqrt 2) ^ α := by
              rw [← Real.rpow_add hrs_pos]; congr 1; ring
            calc A_pot * (P_v ω * Real.sqrt 2) ^ (2 * α) * (P_v ω * Real.sqrt 2) ^ (-α) * f u
                = A_pot * ((P_v ω * Real.sqrt 2) ^ (2 * α) * (P_v ω * Real.sqrt 2) ^ (-α)) *
                    f u := by ring
              _ = A_pot * (P_v ω * Real.sqrt 2) ^ α * f u := by rw [hpow]
          calc P.real {ω' | u / Real.sqrt 2 < P_v ω * Z 0 ω' ∧ u < Z 0 ω'}
              ≤ f (u / (P_v ω * Real.sqrt 2)) := measureReal_mono hsub
            _ ≤ A_pot * (P_v ω * Real.sqrt 2) ^ α * f u := hle_f
            _ ≤ max A_pot 1 * (P_v ω * Real.sqrt 2) ^ α * f u := by gcongr; exact le_max_left _ _
            _ = C_pot * (P_v ω) ^ α * f u := by
                rw [Real.mul_rpow hr_nn hsqrt2.le]; dsimp [C_pot]; ring
    have hP_int_m : Integrable (fun ω ↦ (P_v ω) ^ α) P := by
      have heq : (fun ω ↦ (P_v ω) ^ α) =
          fun ω ↦ ∏ j ∈ Finset.range v, (A (j : ℤ) ω) ^ (α / 2) := by
        ext ω; exact sqrt_prod_garchFactor_rpow hα₁ hβ₁ ξ v ω
      rw [heq]
      exact integrable_finset_prod_of_iIndepFun (Finset.range v)
        ((hξ_ind.precomp Nat.cast_injective).comp (fun _ x ↦ (α₁ * x ^ 2 + β₁) ^ (α / 2))
          (fun _ ↦ hmA))
        (fun j ↦ (measurable_garchFactor α₁ β₁ hξ_meas (j : ℤ)).pow_const _)
        (fun j _ ↦ hA_pow_int j)
    have hmaj_int : Integrable (fun ω ↦ C_pot * (P_v ω) ^ α * f u) P :=
      (hP_int_m.const_mul C_pot).mul_const (f u)
    have h_int_lhs : Integrable
        (fun ω ↦ P.real {ω' | u / Real.sqrt 2 < P_v ω * Z 0 ω' ∧ u < Z 0 ω'}) P :=
      Integrable.of_bound (Measurable.aestronglyMeasurable <| by
        have hm1 : Measurable (fun r : ℝ ↦ ∫ z : ℝ, ψ z r ∂(P.map (Z 0))) :=
          hψ_meas.stronglyMeasurable.integral_prod_left.measurable
        have heq_m : (fun ω ↦ P.real {ω' | u / Real.sqrt 2 < P_v ω * Z 0 ω' ∧ u < Z 0 ω'}) =
            fun ω ↦ ∫ z : ℝ, ψ z (P_v ω) ∂(P.map (Z 0)) := by
          ext ω; exact (hinner_eval ω).symm
        rw [heq_m]; exact hm1.comp hP_v_meas) 1 (ae_of_all P fun ω ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]
        exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ)
    rw [hrew]
    refine (integral_mono h_int_lhs hmaj_int hpt_r).trans_eq ?_
    rw [integral_mul_const, integral_const_mul, hP_int]
  linarith

/-- **Anti-clustering for GARCH(1,1) volatility (following Mikosch–Rezapour (2013))**:
if `E[A₀^(α/2)] < 1`, `Z₀` has `-2α`-regularly varying tail, and `t_n * P(Z₀ > a_n) → 0` with
`a_n → ∞`, then the conditional exceedance-sum ratio
`(∑_{v = m + 1}^{t_n} P(Z_v > s a_n, Z₀ > s a_n)) / P(Z₀ > s a_n)` vanishes as `n → ∞` then
`m → ∞`, and likewise for the union event `∃ v ∈ [m + 1, t_n], Z_v > s a_n`. -/
theorem tendsto_garchVol_anticlustering {P : Measure Ω} {α₀ α₁ β₁ α : ℝ}
    (hα₀ : 0 < α₀) (hα₁ : 0 ≤ α₁) (hβ₁ : 0 < β₁) (hα : 0 < α)
    {ξ : ℤ → Ω → ℝ} (hξ_meas : ∀ u, Measurable (ξ u)) (hξ_ind : iIndepFun ξ P)
    (hξ_id : ∀ u w, IdentDistrib (ξ u) (ξ w) P P)
    (hA_int : Integrable (fun ω ↦ (garchFactor α₁ β₁ ξ 0 ω) ^ (α / 2)) P)
    (hA_lt : ∫ ω, (garchFactor α₁ β₁ ξ 0 ω) ^ (α / 2) ∂P < 1)
    (haesum : ∀ᵐ ω ∂P, ∀ v : ℤ, Summable (fun k : ℕ ↦
      ∏ j ∈ Finset.range (k + 1), garchFactor α₁ β₁ ξ (v - 1 - (j : ℤ)) ω))
    (hrv : Asymptotics.IsRegularlyVarying
      (fun t ↦ P.real {ω | t < garchVol α₀ α₁ β₁ ξ 0 ω}) (-(2 * α)))
    {s : ℝ} (hs : 0 < s) {a_n : ℕ → ℝ} {t_n : ℕ → ℕ}
    (ha_top : Tendsto a_n atTop atTop)
    (ht_o : Tendsto (fun n ↦ (t_n n : ℝ) * P.real {ω | a_n n < garchVol α₀ α₁ β₁ ξ 0 ω})
      atTop (𝓝 0)) :
    ∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M, ∃ N : ℕ, ∀ n ≥ N,
      (∑ v ∈ Finset.Icc (m + 1) (t_n n),
        P.real {ω | s * a_n n < garchVol α₀ α₁ β₁ ξ (v : ℤ) ω ∧
          s * a_n n < garchVol α₀ α₁ β₁ ξ 0 ω}) /
        P.real {ω | s * a_n n < garchVol α₀ α₁ β₁ ξ 0 ω} < ε ∧
      P.real {ω | (∃ v ∈ Finset.Icc (m + 1) (t_n n),
          s * a_n n < garchVol α₀ α₁ β₁ ξ (v : ℤ) ω) ∧
          s * a_n n < garchVol α₀ α₁ β₁ ξ 0 ω} /
        P.real {ω | s * a_n n < garchVol α₀ α₁ β₁ ξ 0 ω} < ε := by
  have := hξ_ind.isProbabilityMeasure
  let A := garchFactor α₁ β₁ ξ
  let Z := garchVol α₀ α₁ β₁ ξ
  let f : ℝ → ℝ := fun t ↦ P.real {ω | t < Z 0 ω}
  -- Step 1: Extract Potter constants and pick `M` bounding `C_pot * ρ^(M+1) / (1 - ρ)`.
  have hf_meas : Measurable f :=
    Antitone.measurable fun _ _ ht ↦ measureReal_mono fun _ hω ↦ lt_of_le_of_lt ht hω
  obtain ⟨A_pot, _, T_pot, hT_pot, hf_pos, hpot⟩ := (hrv.hasPotterBound hf_meas) α hα
  set ρ : ℝ := ∫ ω, (A 0 ω) ^ (α / 2) ∂P
  have hρ_nn : 0 ≤ ρ :=
    integral_nonneg fun ω ↦ Real.rpow_nonneg (garchFactor_pos hα₁ hβ₁ ξ 0 ω).le _
  have hρ_lt1 : ρ < 1 := hA_lt
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ_lt1
  set C_pot : ℝ := max A_pot 1 * (Real.sqrt 2) ^ α
  have hC_pot_pos : 0 < C_pot := by positivity
  have hterm_bd (v : ℕ) (u : ℝ) (hu : T_pot ≤ u) :
      P.real {ω | u < Z (v : ℤ) ω ∧ u < Z 0 ω} ≤
        C_pot * ρ ^ v * f u + f (u / Real.sqrt 2) * f u :=
    anticlustering_lag_bound hα₀ hα₁ hβ₁ hα hT_pot hξ_meas hξ_ind hξ_id hA_int haesum
      hf_pos hpot v hu
  intro ε hε
  have hgeom : Tendsto (fun m : ℕ ↦ C_pot * (ρ ^ (m + 1) / (1 - ρ))) atTop (𝓝 0) := by
    simpa [zero_div, mul_zero] using (((tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt1).comp
      (tendsto_add_atTop_nat 1)).div_const (1 - ρ)).const_mul C_pot
  obtain ⟨M, hM⟩ := (hgeom.eventually (Iio_mem_nhds (half_pos hε))).exists_forall_of_atTop
  refine ⟨M, fun m hm ↦ ?_⟩
  have hm_bd : C_pot * (ρ ^ (m + 1) / (1 - ρ)) < ε / 2 := hM m hm
  -- Step 2: Show the residual sum term `t_n * f(s * a_n / √2)` tends to `0`.
  have hs_top : Tendsto (fun n ↦ s * a_n n) atTop atTop :=
    ha_top.const_mul_atTop hs
  have hrat1 : Tendsto (fun n ↦ f (s * a_n n / Real.sqrt 2) / f (a_n n)) atTop
      (𝓝 ((s / Real.sqrt 2) ^ (-(2 * α)))) := by
    refine ((hrv.2 (s / Real.sqrt 2)
      (div_pos hs (Real.sqrt_pos.mpr zero_lt_two))).comp ha_top).congr fun n ↦ ?_
    dsimp only [Function.comp_apply, f, Z]
    rw [mul_div_right_comm]
  have hrem_zero : Tendsto (fun n ↦ (t_n n : ℝ) * f (s * a_n n / Real.sqrt 2)) atTop (𝓝 0) := by
    have h1 := ht_o.mul hrat1
    rw [zero_mul] at h1
    refine h1.congr' ?_
    filter_upwards [(ha_top.eventually (eventually_ge_atTop T_pot)),
      (hs_top.eventually (eventually_ge_atTop T_pot))] with n hn1 _
    have hf1 : f (a_n n) ≠ 0 := (hf_pos _ hn1).ne'
    dsimp only [f, Z] at hf1 ⊢
    field_simp [hf1]
  obtain ⟨N, hN⟩ := ((hs_top.eventually (eventually_ge_atTop T_pot)).and
    (hrem_zero.eventually (Iio_mem_nhds (half_pos hε)))).exists_forall_of_atTop
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hu_T, hrem_bd⟩ := hN n hn
  -- Step 3: Sum the single-lag bound over `v ∈ Icc (m + 1) (t_n n)` and deduce the union bound.
  have hsum_le : (∑ v ∈ Finset.Icc (m + 1) (t_n n),
      P.real {ω | s * a_n n < Z (v : ℤ) ω ∧ s * a_n n < Z 0 ω}) / f (s * a_n n) < ε := by
    have hft_pos : 0 < f (s * a_n n) := hf_pos _ hu_T
    rw [div_lt_iff₀ hft_pos]
    calc ∑ v ∈ Finset.Icc (m + 1) (t_n n),
          P.real {ω | s * a_n n < Z (v : ℤ) ω ∧ s * a_n n < Z 0 ω}
        ≤ ∑ v ∈ Finset.Icc (m + 1) (t_n n),
            (C_pot * ρ ^ v * f (s * a_n n) + f (s * a_n n / Real.sqrt 2) * f (s * a_n n)) :=
          Finset.sum_le_sum fun v _ ↦ hterm_bd v (s * a_n n) hu_T
      _ = (C_pot * (∑ v ∈ Finset.Icc (m + 1) (t_n n), ρ ^ v) +
            ((Finset.Icc (m + 1) (t_n n)).card : ℝ) * f (s * a_n n / Real.sqrt 2)) *
          f (s * a_n n) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const,
            nsmul_eq_mul]; ring
      _ ≤ (C_pot * (ρ ^ (m + 1) / (1 - ρ)) + (t_n n : ℝ) * f (s * a_n n / Real.sqrt 2)) *
          f (s * a_n n) := by
          have hcard : ((Finset.Icc (m + 1) (t_n n)).card : ℝ) ≤ (t_n n : ℝ) := by
            rw [Nat.card_Icc]; exact_mod_cast (by omega : t_n n + 1 - (m + 1) ≤ t_n n)
          have hgeom_sum : ∑ v ∈ Finset.Icc (m + 1) (t_n n), ρ ^ v ≤ ρ ^ (m + 1) / (1 - ρ) := by
            rcases lt_or_ge (t_n n) (m + 1) with hlt | hle
            · simp [Finset.Icc_eq_empty_of_lt hlt, div_nonneg (pow_nonneg hρ_nn _) h1mρ.le]
            · have hsum1 : ∑ v ∈ Finset.Icc (m + 1) (t_n n), ρ ^ v =
                  ∑ k ∈ Finset.range (t_n n - m), ρ ^ (m + 1) * ρ ^ k := by
                refine Finset.sum_bij (fun v _ ↦ v - (m + 1)) (fun v hv ↦ ?_)
                  (fun a ha b hb h ↦ ?_) (fun k hk ↦ ⟨m + 1 + k, ?_, by omega⟩)
                  (fun v hv ↦ ?_)
                · rw [Finset.mem_Icc] at hv; rw [Finset.mem_range]; omega
                · rw [Finset.mem_Icc] at ha hb; omega
                · rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
                · rw [Finset.mem_Icc] at hv; rw [← pow_add]; congr 1; omega
              have htsum : ∑ k ∈ Finset.range (t_n n - m), ρ ^ k ≤ (1 - ρ)⁻¹ :=
                (Summable.sum_le_tsum _ (fun _ _ ↦ pow_nonneg hρ_nn _)
                  (summable_geometric_of_lt_one hρ_nn hρ_lt1)).trans_eq
                  (tsum_geometric_of_lt_one hρ_nn hρ_lt1)
              calc ∑ v ∈ Finset.Icc (m + 1) (t_n n), ρ ^ v
                  = ρ ^ (m + 1) * ∑ k ∈ Finset.range (t_n n - m), ρ ^ k := by
                    rw [hsum1, ← Finset.mul_sum]
                _ ≤ ρ ^ (m + 1) * (1 - ρ)⁻¹ :=
                    mul_le_mul_of_nonneg_left htsum (pow_nonneg hρ_nn _)
                _ = ρ ^ (m + 1) / (1 - ρ) := (div_eq_mul_inv _ _).symm
          exact mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left hgeom_sum
            hC_pot_pos.le) (mul_le_mul_of_nonneg_right hcard measureReal_nonneg)) hft_pos.le
      _ < ε * f (s * a_n n) := mul_lt_mul_of_pos_right (by linarith) hft_pos
  refine ⟨hsum_le, lt_of_le_of_lt ?_ hsum_le⟩
  refine div_le_div_of_nonneg_right ?_ measureReal_nonneg
  have hcov : {ω | (∃ v ∈ Finset.Icc (m + 1) (t_n n), s * a_n n < Z (v : ℤ) ω) ∧
      s * a_n n < Z 0 ω} =
      ⋃ v ∈ Finset.Icc (m + 1) (t_n n), {ω | s * a_n n < Z (v : ℤ) ω ∧ s * a_n n < Z 0 ω} := by
    ext ω; simp only [mem_ofPred_eq, mem_iUnion, exists_prop]; tauto
  rw [hcov]
  exact measureReal_biUnion_finset_le _ _

end AntiClustering

/-! ### 2. Exact GARCH(1,1) Extremal Cluster Functional -/

section ExtremalFunctional

variable {Ω : Type*} [MeasurableSpace Ω]

omit [MeasurableSpace Ω] in
private lemma measurable_garchScale_center_blockSigma (α₁ β₁ α : ℝ) {ξ : ℤ → Ω → ℝ} (m : ℕ) :
    Measurable[TauCeti.Probability.blockSigma ξ {u : ℤ | u < 0}]
      (fun ω ↦ (Real.sqrt (∏ j : Fin m, garchFactor α₁ β₁ ξ (-(m : ℤ) + j) ω)) ^ (2 * α)) := by
  let _ : MeasurableSpace Ω := TauCeti.Probability.blockSigma ξ {u : ℤ | u < 0}
  have hA (j : Fin m) : Measurable (garchFactor α₁ β₁ ξ (-(m : ℤ) + j)) :=
    measurable_garchFactor_blockSigma α₁ β₁ (by simp : -(m : ℤ) + j ∈ {u : ℤ | u < 0})
  exact ((Finset.measurable_fun_prod _ fun j _ ↦ hA j).sqrt).pow_const (2 * α)

omit [MeasurableSpace Ω] in
private lemma measurable_garchForwardMax_blockSigma (α₁ β₁ α : ℝ) {ξ : ℤ → Ω → ℝ}
    {m : ℕ} (hne : (Finset.Icc 1 m).Nonempty) (yK : ℤ → ℝ) :
    Measurable[TauCeti.Probability.blockSigma ξ {u : ℤ | 0 ≤ u}]
      (fun ω ↦ max ((max (yK 0) 0) ^ (2 * α) -
        (max ((Finset.Icc 1 m).sup' hne fun v ↦
          yK (v : ℤ) * Real.sqrt (∏ i ∈ Finset.range v, garchFactor α₁ β₁ ξ (i : ℤ) ω))
          0) ^ (2 * α)) 0) := by
  let _ : MeasurableSpace Ω := TauCeti.Probability.blockSigma ξ {u : ℤ | 0 ≤ u}
  have hA (i : ℕ) : Measurable (garchFactor α₁ β₁ ξ (i : ℤ)) :=
    measurable_garchFactor_blockSigma α₁ β₁ (by simp : (i : ℤ) ∈ {u : ℤ | 0 ≤ u})
  have hv (v : ℕ) : Measurable (fun ω ↦ yK (v : ℤ) *
      Real.sqrt (∏ i ∈ Finset.range v, garchFactor α₁ β₁ ξ (i : ℤ) ω)) :=
    ((Finset.measurable_fun_prod _ fun i _ ↦ hA i).sqrt).const_mul _
  have hsup : Measurable (fun ω ↦ (Finset.Icc 1 m).sup' hne fun v ↦
      yK (v : ℤ) * Real.sqrt (∏ i ∈ Finset.range v, garchFactor α₁ β₁ ξ (i : ℤ) ω)) :=
    (funext fun ω ↦ Finset.sup'_apply hne (fun v ω ↦ yK (v : ℤ) *
      Real.sqrt (∏ i ∈ Finset.range v, garchFactor α₁ β₁ ξ (i : ℤ) ω)) ω) ▸
      Finset.measurable_sup' hne fun v _ ↦ hv v
  exact (measurable_const.sub ((hsup.max measurable_const).pow_const (2 * α))).max measurable_const

private lemma integral_garchScale_center_rpow_eq_one {P : Measure Ω}
    {α₁ β₁ α : ℝ} (hα₁ : 0 ≤ α₁) (hβ₁ : 0 < β₁)
    {ξ : ℤ → Ω → ℝ} (hξ_meas : ∀ u, Measurable (ξ u)) (hξ_ind : iIndepFun ξ P)
    (hξ_id : ∀ u w, IdentDistrib (ξ u) (ξ w) P P)
    (hA_eq : kestenMomentFun (garchFactor α₁ β₁ ξ 0) P α = 1) (m : ℕ) :
    ∫ ω, (garchScaleVec α₁ β₁ ξ m ω ⟨m, by omega⟩) ^ (2 * α) ∂P = 1 := by
  have := hξ_ind.isProbabilityMeasure
  let A := garchFactor α₁ β₁ ξ
  have hmA : Measurable (fun u : ℝ ↦ (α₁ * u ^ 2 + β₁) ^ α) := by fun_prop
  have hA_α_eq_u (u : ℤ) : ∫ ω, (A u ω) ^ α ∂P = 1 := by
    have h1 : ∫ ω, (A u ω) ^ α ∂P = ∫ ω, (A 0 ω) ^ α ∂P := by
      simpa only [Function.comp_def, A, garchFactor_apply] using
        ((hξ_id u 0).comp hmA).integral_eq
    rw [h1, ← kestenMomentFun_apply]; exact hA_eq
  have heq : (fun ω ↦ (garchScaleVec α₁ β₁ ξ m ω ⟨m, by omega⟩) ^ (2 * α)) =
      fun ω ↦ ∏ j : Fin m, (A (-(m : ℤ) + j) ω) ^ α := by
    ext ω
    rw [garchScaleVec_apply, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (Finset.prod_nonneg fun _ _ ↦ (garchFactor_pos hα₁ hβ₁ ξ _ ω).le),
      show (1 / 2 : ℝ) * (2 * α) = α by ring,
      finset_prod_rpow_of_pos _ (fun _ _ ↦ garchFactor_pos hα₁ hβ₁ ξ _ ω),
      ← Fin.prod_univ_eq_prod_range]
  rw [heq]
  have hInd : iIndepFun (fun j : Fin m ↦ fun ω ↦ (A (-(m : ℤ) + j) ω) ^ α) P :=
    (hξ_ind.precomp (fun a b h ↦ by
      have hab : (a.val : ℤ) = (b.val : ℤ) := by linarith
      exact Fin.ext (Int.ofNat.inj hab))).comp
      (fun _ u ↦ (α₁ * u ^ 2 + β₁) ^ α) (fun _ ↦ hmA)
  have hmeas_j (j : Fin m) : AEStronglyMeasurable (fun ω ↦ (A (-(m : ℤ) + j) ω) ^ α) P :=
    ((measurable_garchFactor α₁ β₁ hξ_meas _).pow_const α).aestronglyMeasurable
  rw [iIndepFun.integral_fun_prod_eq_prod_integral hInd hmeas_j]
  simp [hA_α_eq_u]

/-- **Exact GARCH(1,1) extremal cluster functional identity**: for any $m \ge 1$, deterministic
sequence $y : \mathbb{Z} \to \mathbb{R}$, and threshold $K \in \mathbb{R}$, evaluating the cluster
functional against `PaperLib.ProbabilityTheory.garchSpectralMeasure` with exponent $2\alpha$ and
per-index truncation $\mathbf{1}_{|y_v| \le K}$ equals the forward-product expectation
$\mathbb{E}\bigl[((y_0 \mathbf{1}_{|y_0| \le K})_+^{2\alpha} -
(\max_{1 \le v \le m} y_v \mathbf{1}_{|y_v| \le K} \prod_{i=1}^v \sqrt{A_i})_+^{2\alpha})_+\bigr]$.
-/
theorem garchExtremalFunctional_eq_spectral {P : Measure Ω} {α₀ α₁ β₁ α κ₀ : ℝ}
    (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hβ₁ : 0 < β₁) (hα : 0 < α) (hκ₀ : α < κ₀)
    {ξ : ℤ → Ω → ℝ} (hξ_meas : ∀ u, Measurable (ξ u)) (hξ_ind : iIndepFun ξ P)
    (hξ_id : ∀ u w, IdentDistrib (ξ u) (ξ w) P P)
    (hA_int : Integrable (fun ω ↦ (garchFactor α₁ β₁ ξ 0 ω) ^ κ₀) P)
    (hA_eq : kestenMomentFun (garchFactor α₁ β₁ ξ 0) P α = 1)
    {m : ℕ} (hm : 1 ≤ m) (y : ℤ → ℝ) (K : ℝ) :
    let hne : (Finset.Icc 1 m).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩
    let yK : ℤ → ℝ := fun v ↦ if |y v| ≤ K then y v else 0
    let Θ := garchSpectralMeasure α₁ β₁ α ξ P m
    (∫ θ : Fin (2 * m + 1) → ℝ, (max (θ ⟨m, by omega⟩) 0) ^ (2 * α) ∂Θ)⁻¹ *
      ∫ θ : Fin (2 * m + 1) → ℝ,
        max ((max (yK 0 * θ ⟨m, by omega⟩) 0) ^ (2 * α) -
          (max ((Finset.Icc 1 m).sup' hne fun v ↦
            yK (v : ℤ) * θ ⟨m + min v m, by omega⟩) 0) ^ (2 * α))
          0 ∂Θ =
      ∫ ω, max ((max (yK 0) 0) ^ (2 * α) -
        (max ((Finset.Icc 1 m).sup' hne fun v ↦
          yK (v : ℤ) * Real.sqrt (∏ i ∈ Finset.Icc 1 v, garchFactor α₁ β₁ ξ (i : ℤ) ω))
          0) ^ (2 * α)) 0 ∂P := by
  have := hξ_ind.isProbabilityMeasure
  dsimp only
  let hne : (Finset.Icc 1 m).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩
  let yK : ℤ → ℝ := fun v ↦ if |y v| ≤ K then y v else 0
  let R := garchScaleVec α₁ β₁ ξ m
  let A := garchFactor α₁ β₁ ξ
  let Θ := garchSpectralMeasure α₁ β₁ α ξ P m
  -- Step 1: Verify `‖R‖^{2α}` integrability and measurability of the denominator/numerator tests.
  obtain ⟨hR_int, _⟩ := integrable_norm_garchScale_and_resid_rpow α₀ hα₀ hα₁ hβ₁ hξ_meas
    hξ_ind hξ_id (by linarith) hA_int m
  have hR_int2α : Integrable (fun ω ↦ ‖R ω‖ ^ (2 * α)) P :=
    integrable_rpow_of_mem_Icc (measurable_garchScaleVec α₁ β₁ hξ_meas m).norm
      (fun _ ↦ norm_nonneg _) hR_int ⟨by linarith, by linarith⟩
  let φ_den : (Fin (2 * m + 1) → ℝ) → ℝ := fun θ ↦ (max (θ ⟨m, by omega⟩) 0) ^ (2 * α)
  let φ_num : (Fin (2 * m + 1) → ℝ) → ℝ := fun θ ↦
    max ((max (yK 0 * θ ⟨m, by omega⟩) 0) ^ (2 * α) -
      (max ((Finset.Icc 1 m).sup' hne fun v ↦
        yK (v : ℤ) * θ ⟨m + min v m, by omega⟩) 0) ^ (2 * α)) 0
  have hden_cont : Continuous φ_den := by fun_prop (disch := positivity)
  have hnum_meas : Measurable φ_num := by
    have hsup_m : Measurable (fun θ : Fin (2 * m + 1) → ℝ ↦
        (Finset.Icc 1 m).sup' hne fun v ↦ yK (v : ℤ) * θ ⟨m + min v m, by omega⟩) :=
      (funext fun θ ↦ Finset.sup'_apply hne
        (fun v (θ : Fin (2 * m + 1) → ℝ) ↦ yK (v : ℤ) * θ ⟨m + min v m, by omega⟩) θ) ▸
        Finset.measurable_sup' hne
          (f := fun v (θ : Fin (2 * m + 1) → ℝ) ↦ yK (v : ℤ) * θ ⟨m + min v m, by omega⟩)
          fun v _ ↦ (measurable_pi_apply (⟨m + min v m, by omega⟩ : Fin (2 * m + 1)) :
            Measurable fun θ : Fin (2 * m + 1) → ℝ ↦ θ ⟨m + min v m, by omega⟩).const_mul
              (yK (v : ℤ))
    have hm0 : Measurable (fun θ : Fin (2 * m + 1) → ℝ ↦
        (max (yK 0 * θ ⟨m, by omega⟩) 0) ^ (2 * α)) :=
      (((measurable_pi_apply (⟨m, by omega⟩ : Fin (2 * m + 1))).const_mul (yK 0)).max
        (measurable_const : Measurable fun _ : Fin (2 * m + 1) → ℝ ↦ (0 : ℝ))).pow_const (2 * α)
    have hm1 : Measurable (fun θ : Fin (2 * m + 1) → ℝ ↦
        (max ((Finset.Icc 1 m).sup' hne fun v ↦ yK (v : ℤ) * θ ⟨m + min v m, by omega⟩) 0) ^
          (2 * α)) :=
      (hsup_m.max
        (measurable_const : Measurable fun _ : Fin (2 * m + 1) → ℝ ↦ (0 : ℝ))).pow_const (2 * α)
    exact (hm0.sub hm1).max measurable_const
  -- Step 2: Evaluate the denominator integral `∫ φ_den ∂Θ = E[‖R‖^{2α}]⁻¹` via `E[R_m^{2α}] = 1`.
  have hRm_meas : Measurable (fun ω ↦ R ω ⟨m, by omega⟩) :=
    (measurable_pi_iff.mp (measurable_garchScaleVec α₁ β₁ hξ_meas m)) ⟨m, by omega⟩
  have hRm_nn (ω : Ω) : 0 ≤ R ω ⟨m, by omega⟩ := Real.sqrt_nonneg _
  have hRm_int_1 : ∫ ω, (R ω ⟨m, by omega⟩) ^ (2 * α) ∂P = 1 :=
    integral_garchScale_center_rpow_eq_one hα₁ hβ₁ hξ_meas hξ_ind hξ_id hA_eq m
  have hden_val : ∫ θ, φ_den θ ∂Θ = (∫ ω, ‖R ω‖ ^ (2 * α) ∂P)⁻¹ := by
    rw [integral_garchSpectralMeasure hξ_meas hR_int2α hden_cont.measurable]
    suffices hint1 : ∫ ω, ‖R ω‖ ^ (2 * α) * φ_den (‖R ω‖⁻¹ • R ω) ∂P = 1 by
      rw [hint1, mul_one]
    refine (integral_congr_ae (ae_of_all P fun ω ↦ ?_)).trans hRm_int_1
    have hR_pos : 0 < ‖R ω‖ := zero_lt_one.trans_le (one_le_norm_garchScaleVec α₁ β₁ ξ m ω)
    dsimp only [φ_den, Pi.smul_apply, smul_eq_mul]
    rw [max_eq_left (mul_nonneg (inv_nonneg.mpr hR_pos.le) (hRm_nn ω)),
      Real.mul_rpow (inv_nonneg.mpr hR_pos.le) (hRm_nn ω), Real.inv_rpow hR_pos.le,
      ← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hR_pos _).ne', one_mul]
  -- Step 3: Factor `‖R‖^{2α} * φ_num (R / ‖R‖) = R_m^{2α} * G_fwd` and split by independence.
  let G_fwd : Ω → ℝ := fun ω ↦
    max ((max (yK 0) 0) ^ (2 * α) -
      (max ((Finset.Icc 1 m).sup' hne fun v ↦
        yK (v : ℤ) * Real.sqrt (∏ i ∈ Finset.range v, A (i : ℤ) ω)) 0) ^ (2 * α)) 0
  have hR_split (v : ℕ) (hv : v ∈ Finset.Icc 1 m) (ω : Ω) :
      R ω ⟨m + min v m, by omega⟩ =
        R ω ⟨m, by omega⟩ * Real.sqrt (∏ i ∈ Finset.range v, A (i : ℤ) ω) := by
    have hvm : min v m = v := Nat.min_eq_left (Finset.mem_Icc.mp hv).2
    dsimp only [R]
    rw [garchScaleVec_apply, garchScaleVec_apply]
    dsimp only
    rw [hvm, ← Real.sqrt_mul (Finset.prod_nonneg fun _ _ ↦ (garchFactor_pos hα₁ hβ₁ ξ _ ω).le)]
    congr 1
    rw [Finset.prod_range_add]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    change garchFactor α₁ β₁ ξ (-(m : ℤ) + ↑(m + i)) ω = garchFactor α₁ β₁ ξ (i : ℤ) ω
    congr 1; push_cast; ring
  have hnum_val : ∫ θ, φ_num θ ∂Θ = (∫ ω, ‖R ω‖ ^ (2 * α) ∂P)⁻¹ * ∫ ω, G_fwd ω ∂P := by
    rw [integral_garchSpectralMeasure hξ_meas hR_int2α hnum_meas]
    congr 1
    have hpt_eq : (fun ω ↦ ‖R ω‖ ^ (2 * α) * φ_num (‖R ω‖⁻¹ • R ω)) =
        fun ω ↦ (R ω ⟨m, by omega⟩) ^ (2 * α) * G_fwd ω := by
      ext ω
      have hR_pos : 0 < ‖R ω‖ := zero_lt_one.trans_le (one_le_norm_garchScaleVec α₁ β₁ ξ m ω)
      have hRm_n : 0 ≤ R ω ⟨m, by omega⟩ := hRm_nn ω
      have h_inner : φ_num (‖R ω‖⁻¹ • R ω) =
          (‖R ω‖⁻¹ * R ω ⟨m, by omega⟩) ^ (2 * α) * G_fwd ω := by
        dsimp only [φ_num, G_fwd, Pi.smul_apply, smul_eq_mul]
        set c : ℝ := ‖R ω‖⁻¹ * R ω ⟨m, by omega⟩
        set S : ℝ := (Finset.Icc 1 m).sup' hne fun v ↦
          yK (v : ℤ) * Real.sqrt (∏ i ∈ Finset.range v, A (i : ℤ) ω)
        have hc_nn : 0 ≤ c := mul_nonneg (inv_nonneg.mpr hR_pos.le) hRm_n
        have hsup_eq : ((Finset.Icc 1 m).sup' hne fun v ↦
            yK (v : ℤ) * (‖R ω‖⁻¹ * R ω ⟨m + min v m, by omega⟩)) = c * S := by
          dsimp only [S]
          rw [Finset.apply_sup'_eq_sup'_comp hne (HMul.hMul c)
            (fun x y ↦ mul_max_of_nonneg x y hc_nn)]
          refine Finset.sup'_congr hne rfl fun v hv ↦ ?_
          change yK (v : ℤ) * (‖R ω‖⁻¹ * R ω ⟨m + min v m, _⟩) =
            c * (yK (v : ℤ) * Real.sqrt (∏ i ∈ Finset.range v, A (i : ℤ) ω))
          rw [hR_split v hv ω]; dsimp only [c]; ring
        have h0_eq : yK 0 * (‖R ω‖⁻¹ * R ω ⟨m, by omega⟩) = c * yK 0 := by dsimp only [c]; ring
        have hm1 : max (c * yK 0) 0 = c * max (yK 0) 0 := by
          simpa using (mul_max_of_nonneg (yK 0) 0 hc_nn).symm
        have hm2 : max (c * S) 0 = c * max S 0 := by
          simpa using (mul_max_of_nonneg S 0 hc_nn).symm
        rw [hsup_eq, h0_eq, hm1, hm2,
          Real.mul_rpow hc_nn (le_max_right _ _), Real.mul_rpow hc_nn (le_max_right _ _),
          ← mul_sub]
        simpa using (mul_max_of_nonneg
          (max (yK 0) 0 ^ (2 * α) - max S 0 ^ (2 * α)) 0 (Real.rpow_nonneg hc_nn _)).symm
      rw [h_inner, Real.mul_rpow (inv_nonneg.mpr hR_pos.le) hRm_n, Real.inv_rpow hR_pos.le,
        ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hR_pos _).ne', one_mul]
    rw [hpt_eq]
    have h_ind_split : IndepFun (fun ω ↦ (R ω ⟨m, by omega⟩) ^ (2 * α)) G_fwd P := by
      have h_eq_neg : (fun ω ↦ (R ω ⟨m, by omega⟩) ^ (2 * α)) =
          fun ω ↦ (Real.sqrt (∏ j : Fin m, A (-(m : ℤ) + j) ω)) ^ (2 * α) := by
        ext ω; dsimp only [R]; rw [garchScaleVec_apply, ← Fin.prod_univ_eq_prod_range]
      rw [h_eq_neg]
      exact TauCeti.Probability.indepFun_of_measurable_blockSigma
        (hξ_ind.precomp Subtype.val_injective) (fun u _ ↦ hξ_meas u)
        (Set.disjoint_left.mpr fun u (hu1 : u < 0) (hu2 : 0 ≤ u) ↦ hu1.not_ge hu2)
        (measurable_garchScale_center_blockSigma α₁ β₁ α m)
        (measurable_garchForwardMax_blockSigma α₁ β₁ α hne yK)
    have hRm_meas' : AEStronglyMeasurable (fun ω ↦ (R ω ⟨m, by omega⟩) ^ (2 * α)) P :=
      (hRm_meas.pow_const _).aestronglyMeasurable
    have hGf_meas' : AEStronglyMeasurable G_fwd P := by
      have h1 : Measurable (fun ω ↦ (Finset.Icc 1 m).sup' hne
          fun v ↦ yK (v : ℤ) * Real.sqrt (∏ i ∈ Finset.range v, A (i : ℤ) ω)) :=
        (funext fun ω ↦ Finset.sup'_apply hne
          (fun v ω ↦ yK (v : ℤ) * Real.sqrt (∏ i ∈ Finset.range v, A (i : ℤ) ω)) ω) ▸
          Finset.measurable_sup' hne fun v _ ↦
            ((Finset.measurable_fun_prod (Finset.range v) fun i _ ↦
              measurable_garchFactor α₁ β₁ hξ_meas (i : ℤ)).sqrt).const_mul (yK (v : ℤ))
      exact (Measurable.max (measurable_const.sub ((h1.max measurable_const).pow_const _))
        measurable_const).aestronglyMeasurable
    rw [h_ind_split.integral_fun_mul_eq_mul_integral hRm_meas' hGf_meas', hRm_int_1, one_mul]
  -- Step 4: Cancel the positive normalizing constant `E[‖R‖^{2α}]⁻¹`.
  have hnorm_pos : 0 < ∫ ω, ‖R ω‖ ^ (2 * α) ∂P := by
    have h1 : ∫ _ : Ω, (1 : ℝ) ∂P ≤ ∫ ω, ‖R ω‖ ^ (2 * α) ∂P :=
      integral_mono (integrable_const 1) hR_int2α fun ω ↦
        Real.one_le_rpow (one_le_norm_garchScaleVec α₁ β₁ ξ m ω) (by linarith)
    exact zero_lt_one.trans_le (by simpa [Measure.real] using h1)
  rw [hden_val, hnum_val, inv_inv, ← mul_assoc, mul_inv_cancel₀ hnorm_pos.ne', one_mul]
  -- Step 5: Shift indices `(0 .. v-1) ↦ (1 .. v)` by i.i.d. stationarity of `(ξ_i)_{i ≥ 0}`.
  let g_path : (ℕ → ℝ) → ℝ := fun x ↦
    max ((max (yK 0) 0) ^ (2 * α) -
      (max ((Finset.Icc 1 m).sup' hne fun v ↦
        yK (v : ℤ) * Real.sqrt (∏ i ∈ Finset.range v, (α₁ * (x i) ^ 2 + β₁))) 0) ^ (2 * α)) 0
  have hg_meas : Measurable g_path := by
    have hterm (i : ℕ) : Measurable (fun x : ℕ → ℝ ↦ α₁ * (x i) ^ 2 + β₁) :=
      (((measurable_pi_apply i : Measurable fun x : ℕ → ℝ ↦ x i).pow_const 2).const_mul
        α₁).add_const β₁
    have hsup : Measurable (fun x : ℕ → ℝ ↦ (Finset.Icc 1 m).sup' hne fun v ↦
        yK (v : ℤ) * Real.sqrt (∏ i ∈ Finset.range v, (α₁ * (x i) ^ 2 + β₁))) :=
      (funext fun x ↦ Finset.sup'_apply hne
        (fun v (x : ℕ → ℝ) ↦
          yK (v : ℤ) * Real.sqrt (∏ i ∈ Finset.range v, (α₁ * (x i) ^ 2 + β₁))) x) ▸
        Finset.measurable_sup' hne fun v _ ↦
          ((Finset.measurable_fun_prod (Finset.range v) fun i _ ↦ hterm i).sqrt).const_mul
            (yK (v : ℤ))
    exact Measurable.max (measurable_const.sub ((hsup.max measurable_const).pow_const _))
      measurable_const
  have hId_seq : IdentDistrib (fun ω (i : ℕ) ↦ ξ (i : ℤ) ω)
      (fun ω (i : ℕ) ↦ ξ ((i : ℤ) + 1) ω) P P :=
    IdentDistrib.pi (fun i ↦ hξ_id (i : ℤ) ((i : ℤ) + 1))
      (hξ_ind.precomp Nat.cast_injective)
      (hξ_ind.precomp (fun a b h ↦ by omega))
  have hid_eq := (hId_seq.comp hg_meas).integral_eq
  refine hid_eq.trans (integral_congr_ae (ae_of_all P fun ω ↦ ?_))
  dsimp only [Function.comp_apply, g_path, yK]
  congr 4; refine Finset.sup'_congr hne rfl fun v _ ↦ ?_
  congr 2
  have himg : Finset.Icc 1 v = (Finset.range v).image (fun i ↦ i + 1) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨i - 1, by omega, by omega⟩, fun ⟨j, _, _⟩ ↦ ⟨by omega, by omega⟩⟩
  rw [himg, Finset.prod_image (fun a _ b _ h ↦ by omega)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [garchFactor_apply]; push_cast; ring_nf

private lemma integral_infinitePi_eval_bool (P₀ : Measure Bool) [IsProbabilityMeasure P₀]
    (k : ℤ) (f : Bool → ℝ) :
    ∫ ω : ℤ → Bool, f (ω k) ∂(Measure.infinitePi fun _ ↦ P₀) = ∫ b, f b ∂P₀ := by
  have hf_meas : Measurable f := measurable_of_finite f
  have hmap : P₀ = (Measure.infinitePi fun _ : ℤ ↦ P₀).map (fun ω : ℤ → Bool ↦ ω k) :=
    (Measure.infinitePi_map_eval (fun _ : ℤ ↦ P₀) k).symm
  conv_rhs => rw [hmap]
  exact (integral_map (measurable_pi_apply k).aemeasurable hf_meas.aestronglyMeasurable).symm

/-- Concrete `m = 1` evaluation of `PaperLib.ProbabilityTheory.garchExtremalFunctional_eq_spectral`
for symmetric Bernoulli innovations `ξ_u ∈ {0, 1}` with `α₀ = 1`, `α₁ = 1`, `β₁ = 1 / 2`, `α = 1`,
`y = const 1`, and `K = 1`: the extremal cluster functional evaluates to `1 / 4`. -/
theorem garchExtremalFunctional_bernoulli_one :
    let P₀ : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac true +
      (2⁻¹ : ℝ≥0∞) • Measure.dirac false
    let P : Measure (ℤ → Bool) := Measure.infinitePi fun _ ↦ P₀
    let ξ : ℤ → (ℤ → Bool) → ℝ := fun u ω ↦ if ω u then 1 else 0
    let Θ := garchSpectralMeasure 1 (1 / 2) 1 ξ P 1
    let hne : (Finset.Icc 1 1).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩
    (∫ θ : Fin (2 * 1 + 1) → ℝ, (max (θ ⟨1, by omega⟩) 0) ^ (2 * (1 : ℝ)) ∂Θ)⁻¹ *
      ∫ θ : Fin (2 * 1 + 1) → ℝ,
        max ((max (θ ⟨1, by omega⟩) 0) ^ (2 * (1 : ℝ)) -
          (max ((Finset.Icc 1 1).sup' hne fun v ↦
            θ ⟨1 + min v 1, by omega⟩) 0) ^ (2 * (1 : ℝ)))
          0 ∂Θ = 1 / 4 := by
  let P₀ : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
  have : IsProbabilityMeasure P₀ := ⟨by simp [P₀, ENNReal.inv_two_add_inv_two]⟩
  let P : Measure (ℤ → Bool) := Measure.infinitePi fun _ ↦ P₀
  let b2r : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hb2r_meas : Measurable b2r := measurable_of_finite b2r
  let ξ : ℤ → (ℤ → Bool) → ℝ := fun u ω ↦ b2r (ω u)
  have hξ_meas : ∀ u, Measurable (ξ u) := fun u ↦ hb2r_meas.comp (measurable_pi_apply u)
  have hξ_ind : iIndepFun ξ P :=
    iIndepFun_infinitePi (P := fun _ : ℤ ↦ P₀) (X := fun _ ↦ b2r) (fun _ ↦ hb2r_meas)
  have hξ_id : ∀ u w, IdentDistrib (ξ u) (ξ w) P P := fun u w ↦ by
    have hmap (k : ℤ) : P.map (ξ k) = P₀.map b2r := by
      have heq : ξ k = b2r ∘ (fun ω : ℤ → Bool ↦ ω k) := rfl
      dsimp only [P]
      rw [heq, ← Measure.map_map hb2r_meas (measurable_pi_apply k),
        Measure.infinitePi_map_eval (fun _ : ℤ ↦ P₀) k]
    exact ⟨(hξ_meas u).aemeasurable, (hξ_meas w).aemeasurable, by rw [hmap u, hmap w]⟩
  have hA_int : Integrable (fun ω ↦ (garchFactor 1 (1 / 2) ξ 0 ω) ^ (2 : ℝ)) P :=
    Integrable.of_bound ((measurable_garchFactor 1 (1 / 2) hξ_meas 0).pow_const
      2 |>.aestronglyMeasurable) 4 (ae_of_all P fun ω ↦ by
      rw [garchFactor_apply]; dsimp only [ξ, b2r]; split_ifs <;> norm_num)
  have hA_eq : kestenMomentFun (garchFactor 1 (1 / 2) ξ 0) P 1 = 1 := by
    rw [kestenMomentFun_apply]
    let f0 : Bool → ℝ := fun b ↦ if b then (3 / 2 : ℝ) else 1 / 2
    have heq : (fun ω : ℤ → Bool ↦ (garchFactor 1 (1 / 2) ξ 0 ω) ^ (1 : ℝ)) =
        fun ω ↦ f0 (ω 0) := by
      ext ω; rw [garchFactor_apply]; dsimp only [ξ, b2r, f0]; split_ifs <;> norm_num
    rw [heq, integral_infinitePi_eval_bool P₀ 0 f0, integral_fintype Integrable.of_finite,
      Fintype.sum_bool]
    simp [P₀, f0, Measure.real_def]
    norm_num
  have hspec := garchExtremalFunctional_eq_spectral (P := P) zero_le_one zero_le_one
    one_half_pos one_pos one_lt_two hξ_meas hξ_ind hξ_id hA_int hA_eq (le_refl 1) (fun _ ↦ 1) 1
  dsimp only at hspec
  simp only [abs_one, le_refl, ↓reduceIte, one_mul] at hspec
  refine hspec.trans ?_
  simp only [Finset.Icc_self, Finset.sup'_singleton, Finset.prod_singleton, Nat.cast_one]
  let f1 : Bool → ℝ := fun b ↦ if b then 0 else 1 / 2
  have heq_f : (fun ω : ℤ → Bool ↦
      max (max (1 : ℝ) 0 ^ (2 * (1 : ℝ)) -
        max (Real.sqrt (garchFactor 1 (1 / 2) ξ 1 ω)) 0 ^ (2 * (1 : ℝ))) 0) =
      fun ω ↦ f1 (ω 1) := by
    ext ω; rw [garchFactor_apply]; dsimp only [ξ, b2r, f1]; split_ifs <;>
      · rw [max_eq_left (Real.sqrt_nonneg _), show (2 : ℝ) * 1 = 2 by norm_num, Real.rpow_two,
          Real.rpow_two, Real.sq_sqrt (by norm_num)]; norm_num
  rw [heq_f, integral_infinitePi_eval_bool P₀ 1 f1, integral_fintype Integrable.of_finite,
    Fintype.sum_bool]
  simp [P₀, f1, Measure.real_def]
  norm_num

end ExtremalFunctional

end PaperLib.ProbabilityTheory
