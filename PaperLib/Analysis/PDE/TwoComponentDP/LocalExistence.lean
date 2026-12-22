/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.TwoComponentDP.GalerkinFlow

import PaperLib.Analysis.PDE.TwoComponentDP.DifferenceEnergy
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Two-Component Degasperis–Procesi System: Quantitative Local Existence and Tame Energy Bound

Unconditional quantitative local existence of strong `C([a, b]; H³(ℝ) × H²(ℝ))` solutions to the
two-component Degasperis–Procesi system with `(k₁, k₂, k₃) = (1, 1, 1)` on any closed interval
`[a, b]` around an initial time `t₀ ∈ [a, b]` of half-width at most `localHalfWidth u₀ ρ₀`,
together with the two-sided tame exponential `H³(ℝ) × H²(ℝ)` energy bound, proved by passing the
band-limited Galerkin flows to the limit `R → ∞` under standard Lean axioms.

## Main declarations

* `PaperLib.PDE.TwoComponentDP.exists_solution_on_Icc_with_tame_energy`: unconditional existence on
  any closed interval `[a, b]` around `t₀ ∈ [a, b]` of half-width at most `localHalfWidth u₀ ρ₀`,
  giving a strong solution in `C([a, b]; H³(ℝ) × H²(ℝ))` with `H²(ℝ) × H¹(ℝ)` time derivatives and
  the two-sided tame exponential energy bound.
* `PaperLib.PDE.TwoComponentDP.exists_hamiltonianSolutionOn_Icc_with_tame_energy`: specialization to
  `[0, localHalfWidth u₀ ρ₀]` yielding `IsHamiltonianSolutionOn` and the one-sided tame exponential
  energy bound.

## Formalization notes

None.

## References

* Jinlu Li, Min Li, Weipeng Zhu, *Ill-posedness for the two component Degasperis-Procesi
  equation in critical Besov space*, arXiv:2204.14151 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open PDE.TwoComponentDP

namespace PaperLib.PDE.TwoComponentDP

open Filter Function MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace Real Topology

/-! ### 1. Auxiliary Sobolev, Continuity, and Calculus Helpers -/

private lemma lowerOrder_injective (k : ℕ) :
    Function.Injective (TauCeti.Wkp.lowerOrder k : RealHk (k + 1) → RealHk k) := fun u v h ↦ by
  apply TauCeti.wkpValue1D_injective (k + 1)
  rw [← TauCeti.wkpValue1D_lowerOrder k, ← TauCeti.wkpValue1D_lowerOrder k, h]

private lemma lowerOrder_sub (k : ℕ) (u v : RealHk (k + 1)) :
    TauCeti.Wkp.lowerOrder k (u - v) =
      TauCeti.Wkp.lowerOrder k u - TauCeti.Wkp.lowerOrder k v := by
  rw [← TauCeti.Wkp.lowerOrderL_apply, map_sub, TauCeti.Wkp.lowerOrderL_apply,
    TauCeti.Wkp.lowerOrderL_apply]

private lemma lowerOrder_add (k : ℕ) (u v : RealHk (k + 1)) :
    TauCeti.Wkp.lowerOrder k (u + v) =
      TauCeti.Wkp.lowerOrder k u + TauCeti.Wkp.lowerOrder k v := by
  rw [← TauCeti.Wkp.lowerOrderL_apply, map_add, TauCeti.Wkp.lowerOrderL_apply,
    TauCeti.Wkp.lowerOrderL_apply]

private lemma continuous_dpRhsU :
    Continuous fun p : RealHk 3 × RealHk 2 ↦ dpRhsU p.1 p.2 := by
  have h1 : Continuous fun p : RealHk 3 × RealHk 2 ↦
      -wkpMulH2 (TauCeti.Wkp.lowerOrderL 2 p.1) (TauCeti.wkpDeriv1D 2 p.1) :=
    (continuous_wkpMulH2.comp
      (((TauCeti.Wkp.lowerOrderL 2).continuous.comp continuous_fst).prodMk
        ((TauCeti.wkpDeriv1D 2).continuous.comp continuous_fst))).neg
  have h2 : Continuous fun p : RealHk 3 × RealHk 2 ↦
      TauCeti.Wkp.lowerOrderL 2 (dpNonlinF p.1) := by
    have hF : Continuous fun u : RealHk 3 ↦ dpNonlinF u := by
      have h' : Continuous fun u : RealHk 3 ↦
          -(3 / 2 : ℝ) • TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 2
            (wkpSqH2 (TauCeti.Wkp.lowerOrderL 2 u)) :=
        ((TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 2).continuous.comp
          (continuous_wkpSqH2.comp (TauCeti.Wkp.lowerOrderL 2).continuous)).const_smul
            (-(3 / 2 : ℝ))
      exact h'.congr fun u ↦ by rw [dpNonlinF_def, TauCeti.Wkp.lowerOrderL_apply]
    exact (TauCeti.Wkp.lowerOrderL 2).continuous.comp (hF.comp continuous_fst)
  have h3 : Continuous fun p : RealHk 3 × RealHk 2 ↦
      TauCeti.Wkp.lowerOrderL 2 (dpNonlinE p.2) := by
    have hE : Continuous fun ρ : RealHk 2 ↦ dpNonlinE ρ := by
      have h' : Continuous fun ρ : RealHk 2 ↦
          -(1 / 2 : ℝ) • TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 2 (wkpSqH2 ρ) :=
        ((TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 2).continuous.comp
          continuous_wkpSqH2).const_smul (-(1 / 2 : ℝ))
      exact h'.congr fun ρ ↦ (dpNonlinE_def ρ).symm
    exact (TauCeti.Wkp.lowerOrderL 2).continuous.comp (hE.comp continuous_snd)
  exact ((h1.add h2).add h3).congr fun p ↦ by
    dsimp only [Pi.add_apply]
    rw [dpRhsU_def, TauCeti.Wkp.lowerOrderL_apply, TauCeti.Wkp.lowerOrderL_apply,
      TauCeti.Wkp.lowerOrderL_apply]

private lemma continuous_dpRhsRho :
    Continuous fun p : RealHk 3 × RealHk 2 ↦ dpRhsRho p.1 p.2 := by
  have h1 : Continuous fun p : RealHk 3 × RealHk 2 ↦
      -wkpMulH1 (TauCeti.Wkp.lowerOrderL 1 (TauCeti.Wkp.lowerOrderL 2 p.1))
        (TauCeti.wkpDeriv1D 1 p.2) :=
    (continuous_wkpMulH1.comp
      ((((TauCeti.Wkp.lowerOrderL 1).continuous.comp
        ((TauCeti.Wkp.lowerOrderL 2).continuous.comp continuous_fst))).prodMk
        ((TauCeti.wkpDeriv1D 1).continuous.comp continuous_snd))).neg
  have h2 : Continuous fun p : RealHk 3 × RealHk 2 ↦
      (2 : ℝ) • wkpMulH1 (TauCeti.Wkp.lowerOrderL 1 (TauCeti.wkpDeriv1D 2 p.1))
        (TauCeti.Wkp.lowerOrderL 1 p.2) :=
    (continuous_wkpMulH1.comp
      ((((TauCeti.Wkp.lowerOrderL 1).continuous.comp
        ((TauCeti.wkpDeriv1D 2).continuous.comp continuous_fst))).prodMk
        ((TauCeti.Wkp.lowerOrderL 1).continuous.comp continuous_snd))).const_smul (2 : ℝ)
  exact (h1.sub h2).congr fun p ↦ by
    dsimp only [Pi.sub_apply]
    rw [dpRhsRho_def, TauCeti.Wkp.lowerOrderL_apply, TauCeti.Wkp.lowerOrderL_apply,
      TauCeti.Wkp.lowerOrderL_apply, TauCeti.Wkp.lowerOrderL_apply]

private def tameWeightLow (p : RealHk 2 × RealHk 1) : ℝ :=
  lInftyNormHk (Nat.le_succ 1) p.1 +
    lInftyNormHk le_rfl (TauCeti.wkpDeriv1D 1 p.1) +
    lInftyNormHk le_rfl p.2

private lemma tameWeightLow_eq (u : RealHk 3) (ρ : RealHk 2) :
    w1InftyNormH3 u + lInftyNormHk (Nat.le_succ 1) ρ =
      tameWeightLow (TauCeti.Wkp.lowerOrder 2 u, TauCeti.Wkp.lowerOrder 1 ρ) := by
  dsimp only [tameWeightLow]
  rw [w1InftyNormH3_def, ← TauCeti.lowerOrder_wkpDeriv1D 1 u,
    lInftyNormHk_lowerOrder (Nat.le_succ 1) u,
    lInftyNormHk_lowerOrder le_rfl (TauCeti.wkpDeriv1D 2 u),
    lInftyNormHk_lowerOrder le_rfl ρ]

private lemma abs_tameWeightLow_sub_le (p q : RealHk 2 × RealHk 1) :
    |tameWeightLow p - tameWeightLow q| ≤ 2 * ‖p.1 - q.1‖ + ‖p.2 - q.2‖ := by
  have hL : ∀ {k : ℕ} (hk : 1 ≤ k) (x y : RealHk k),
      |lInftyNormHk hk x - lInftyNormHk hk y| ≤ ‖x - y‖ := fun {k} hk x y ↦ by
    rw [lInftyNormHk_def, lInftyNormHk_def]
    calc |‖TauCeti.wkpEval1D k hk x‖ - ‖TauCeti.wkpEval1D k hk y‖|
        ≤ ‖TauCeti.wkpEval1D k hk x - TauCeti.wkpEval1D k hk y‖ := abs_norm_sub_norm_le _ _
      _ = ‖TauCeti.wkpEval1D k hk (x - y)‖ := by rw [map_sub]
      _ = lInftyNormHk hk (x - y) := (lInftyNormHk_def hk (x - y)).symm
      _ ≤ ‖x - y‖ := lInftyNormHk_le_norm hk (x - y)
  have h1 := hL (Nat.le_succ 1) p.1 q.1
  have h2 : |lInftyNormHk le_rfl (TauCeti.wkpDeriv1D 1 p.1) -
      lInftyNormHk le_rfl (TauCeti.wkpDeriv1D 1 q.1)| ≤ ‖p.1 - q.1‖ := by
    calc |lInftyNormHk le_rfl (TauCeti.wkpDeriv1D 1 p.1) -
            lInftyNormHk le_rfl (TauCeti.wkpDeriv1D 1 q.1)|
        ≤ ‖TauCeti.wkpDeriv1D 1 p.1 - TauCeti.wkpDeriv1D 1 q.1‖ := hL le_rfl _ _
      _ = ‖TauCeti.wkpDeriv1D 1 (p.1 - q.1)‖ := by rw [map_sub]
      _ ≤ ‖p.1 - q.1‖ := TauCeti.norm_wkpDeriv1D_le 1 (p.1 - q.1)
  have h3 := hL le_rfl p.2 q.2
  have hsplit : tameWeightLow p - tameWeightLow q =
      (lInftyNormHk (Nat.le_succ 1) p.1 - lInftyNormHk (Nat.le_succ 1) q.1) +
        (lInftyNormHk le_rfl (TauCeti.wkpDeriv1D 1 p.1) -
          lInftyNormHk le_rfl (TauCeti.wkpDeriv1D 1 q.1)) +
        (lInftyNormHk le_rfl p.2 - lInftyNormHk le_rfl q.2) := by
    dsimp only [tameWeightLow]; ring
  rw [hsplit]
  have habs1 := abs_add_le
    ((lInftyNormHk (Nat.le_succ 1) p.1 - lInftyNormHk (Nat.le_succ 1) q.1) +
      (lInftyNormHk le_rfl (TauCeti.wkpDeriv1D 1 p.1) -
        lInftyNormHk le_rfl (TauCeti.wkpDeriv1D 1 q.1)))
    (lInftyNormHk le_rfl p.2 - lInftyNormHk le_rfl q.2)
  have habs2 := abs_add_le
    (lInftyNormHk (Nat.le_succ 1) p.1 - lInftyNormHk (Nat.le_succ 1) q.1)
    (lInftyNormHk le_rfl (TauCeti.wkpDeriv1D 1 p.1) -
      lInftyNormHk le_rfl (TauCeti.wkpDeriv1D 1 q.1))
  linarith

private lemma continuous_tameWeightLow : Continuous tameWeightLow :=
  ((continuous_lInftyNormHk (Nat.le_succ 1)).comp continuous_fst).add
    ((continuous_lInftyNormHk le_rfl).comp
      ((TauCeti.wkpDeriv1D 1).continuous.comp continuous_fst)) |>.add
    ((continuous_lInftyNormHk le_rfl).comp continuous_snd)

private def diffStateVecCLM : DPState →L[ℝ] DiffEnergySpace :=
  let c₀ : DPState →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
    ((TauCeti.wkpValue1D 2).comp (TauCeti.Wkp.lowerOrderL 2)).comp
      (ContinuousLinearMap.fst ℝ (RealHk 3) (RealHk 2))
  let c₁ : DPState →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
    ((TauCeti.wkpValue1D 1).comp ((TauCeti.wkpDeriv1D 1).comp (TauCeti.Wkp.lowerOrderL 2))).comp
      (ContinuousLinearMap.fst ℝ (RealHk 3) (RealHk 2))
  let c₂ : DPState →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
    ((TauCeti.wkpValue1D 1).comp (TauCeti.Wkp.lowerOrderL 1)).comp
      (ContinuousLinearMap.snd ℝ (RealHk 3) (RealHk 2))
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ Lp ℝ 2 (volume : Measure ℝ))).symm
  e.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 3 ↦ match i with | 0 => c₀ | 1 => c₁ | 2 => c₂)

private lemma diffStateVecCLM_apply (z : DPState) :
    diffStateVecCLM z = diffStateVec z.1 z.2 := by
  refine PiLp.ext fun i ↦ ?_
  fin_cases i
  · change (diffStateVecCLM z).ofLp 0 = (diffStateVec z.1 z.2).ofLp 0
    rw [diffStateVec_ofLp_zero]
    dsimp only [diffStateVecCLM]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      PiLp.continuousLinearEquiv_symm_apply, ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.coe_fst']
    rw [TauCeti.Wkp.lowerOrderL_apply]
  · change (diffStateVecCLM z).ofLp 1 = (diffStateVec z.1 z.2).ofLp 1
    rw [diffStateVec_ofLp_one]
    dsimp only [diffStateVecCLM]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      PiLp.continuousLinearEquiv_symm_apply, ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.coe_fst']
    rw [TauCeti.Wkp.lowerOrderL_apply]
  · change (diffStateVecCLM z).ofLp 2 = (diffStateVec z.1 z.2).ofLp 2
    rw [diffStateVec_ofLp_two]
    dsimp only [diffStateVecCLM]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      PiLp.continuousLinearEquiv_symm_apply, ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.coe_snd']
    rw [TauCeti.Wkp.lowerOrderL_apply]

private lemma hasDerivWithinAt_Icc_of_integral_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b) {g f : ℝ → E}
    (hf : ContinuousOn f (Set.Icc a b))
    (hg : ∀ t ∈ Set.Icc a b, g t = g t₀ + ∫ s in t₀..t, f s) :
    ∀ t ∈ Set.Icc a b, HasDerivWithinAt g (f t) (Set.Icc a b) t := by
  rcases eq_or_lt_of_le (ht₀.1.trans ht₀.2) with rfl | hab
  · intro t ht
    have hta : t = a := le_antisymm ht.2 ht.1
    subst hta
    rw [Set.Icc_self, hasDerivWithinAt_iff_tendsto_slope, Set.sdiff_self, nhdsWithin_empty]
    exact tendsto_bot
  · intro t ht
    have hint : IntervalIntegrable f volume t₀ t :=
      (hf.mono (Set.uIcc_subset_Icc ht₀ ht)).intervalIntegrable
    have hderiv_int : HasDerivWithinAt (fun x ↦ ∫ s in t₀..x, f s) (f t) (Set.Icc a b) t := by
      by_cases hta : t = a
      · subst hta
        have hnhds' : Set.Ioo t b ∈ 𝓝[Set.Ioi t] t := Ioo_mem_nhdsGT hab
        have hmeas : StronglyMeasurableAtFilter f (𝓝[Set.Ioi t] t) volume :=
          ((hf.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter_nhdsWithin
            measurableSet_Ioo t).filter_mono
              (le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr hnhds'))
        have hcont_r : ContinuousWithinAt f (Set.Ioi t) t :=
          ((hf t ht).mono Set.Ioo_subset_Icc_self).mono_of_mem_nhdsWithin hnhds'
        have hdr := intervalIntegral.integral_hasDerivWithinAt_right (s := Set.Ici t)
          hint hmeas hcont_r
        exact hdr.mono fun x hx ↦ hx.1
      · by_cases htb : t = b
        · subst htb
          have hnhds : Set.Icc a t ∈ 𝓝[Set.Iic t] t := Icc_mem_nhdsLE hab
          have hmeas : StronglyMeasurableAtFilter f (𝓝[Set.Iic t] t) volume :=
            (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t).filter_mono
              (le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr hnhds))
          have hcont_l : ContinuousWithinAt f (Set.Iic t) t :=
            (hf t ht).mono_of_mem_nhdsWithin hnhds
          have hdl := intervalIntegral.integral_hasDerivWithinAt_right (s := Set.Iic t)
            hint hmeas hcont_l
          exact hdl.mono fun x hx ↦ hx.2
        · have ht_oo : t ∈ Set.Ioo a b :=
            ⟨lt_of_le_of_ne ht.1 (Ne.symm hta), lt_of_le_of_ne ht.2 htb⟩
          have hnhds : Set.Icc a b ∈ 𝓝 t := Icc_mem_nhds ht_oo.1 ht_oo.2
          have hmeas : StronglyMeasurableAtFilter f (𝓝 t) volume :=
            (hf.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht_oo
          exact (intervalIntegral.integral_hasDerivAt_right hint hmeas
            (hf.continuousAt hnhds)).hasDerivWithinAt
    have hadd := (hasDerivWithinAt_const t (Set.Icc a b) (g t₀)).add hderiv_int
    rw [zero_add] at hadd
    exact hadd.congr hg (hg t ht)

private lemma exists_uniformLimit_of_cauchy_sqrt
    {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {s : Set ℝ} {f : ℕ → ℝ → E} {C : ℝ} (hC : 0 ≤ C)
    (hcauchy : ∀ m n : ℕ, m ≤ n → ∀ t ∈ s,
      ‖f n t - f m t‖ ≤ C / Real.sqrt ((m + 1 : ℕ) : ℝ)) :
    ∃ g : ℝ → E, TendstoUniformlyOn f g atTop s := by
  have htend_rate : Tendsto (fun m : ℕ ↦ C / Real.sqrt ((m + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ Real.sqrt ((m + 1 : ℕ) : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    exact tendsto_const_nhds.div_atTop h1
  have hpoint : ∀ t ∈ s, ∃ y : E, Tendsto (fun n ↦ f n t) atTop (𝓝 y) := fun t ht ↦ by
    apply cauchySeq_tendsto_of_complete
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hsmall := (Metric.tendsto_atTop.mp htend_rate) (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := hsmall
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hbound : ∀ k ≥ N, ‖f k t - f N t‖ < ε / 2 := fun k hk ↦ by
      have h1 := hcauchy N k hk t ht
      have h2 := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
      linarith
    rw [dist_eq_norm]
    have htri : ‖f m t - f n t‖ ≤ ‖f m t - f N t‖ + ‖f n t - f N t‖ := by
      have hEq : f m t - f n t = (f m t - f N t) - (f n t - f N t) := by abel
      rw [hEq]
      exact norm_sub_le _ _
    linarith [hbound m hm, hbound n hn]
  classical
  let g : ℝ → E := fun t ↦ if ht : t ∈ s then (hpoint t ht).choose else 0
  have hg_tend : ∀ t ∈ s, Tendsto (fun n ↦ f n t) atTop (𝓝 (g t)) := fun t ht ↦ by
    dsimp only [g]
    simp only [ht, ↓reduceDIte]
    exact (hpoint t ht).choose_spec
  refine ⟨g, Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_⟩
  have hsmall := (Metric.tendsto_atTop.mp htend_rate) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := hsmall
  filter_upwards [Filter.eventually_ge_atTop N] with m hm t ht
  have hdist : ‖g t - f m t‖ ≤ C / Real.sqrt ((m + 1 : ℕ) : ℝ) := by
    have hcont : Tendsto (fun n ↦ ‖f n t - f m t‖) atTop (𝓝 ‖g t - f m t‖) :=
      ((hg_tend t ht).sub tendsto_const_nhds).norm
    exact le_of_tendsto hcont (Filter.eventually_atTop.mpr ⟨m, fun n hn ↦ hcauchy m n hn t ht⟩)
  have hrate := hN m hm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hrate
  rw [dist_eq_norm]
  linarith

private lemma tendsto_integral_freqProj {k : ℕ} {a b t₀ t M : ℝ}
    (ht₀ : t₀ ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b)
    {fn : ℕ → ℝ → RealHk k} {f : ℝ → RealHk k}
    (hcont : ∀ n, ContinuousOn (fn n) (Set.Icc a b))
    (hbdd : ∀ n, ∀ s ∈ Set.Icc a b, ‖fn n s‖ ≤ M)
    (hpt : ∀ s ∈ Set.Icc a b, Tendsto (fun n ↦ fn n s) atTop (𝓝 (f s))) :
    Tendsto (fun n : ℕ ↦ ∫ s in t₀..t, freqProj ((n + 1 : ℕ) : ℝ) k k (fn n s))
      atTop (𝓝 (∫ s in t₀..t, f s)) := by
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ M) ?_ ?_ intervalIntegrable_const ?_
  · refine Filter.Eventually.of_forall fun n ↦ ?_
    have hc : ContinuousOn (fun s ↦ freqProj ((n + 1 : ℕ) : ℝ) k k (fn n s)) (Set.Icc a b) :=
      (freqProj ((n + 1 : ℕ) : ℝ) k k).continuous.comp_continuousOn (hcont n)
    exact (hc.mono (Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc ht₀ ht))).aestronglyMeasurable
      measurableSet_uIoc
  · refine Filter.Eventually.of_forall fun n ↦ Filter.Eventually.of_forall fun s hs ↦ ?_
    have hs_ab : s ∈ Set.Icc a b := Set.uIcc_subset_Icc ht₀ ht (Set.uIoc_subset_uIcc hs)
    exact (norm_freqProj_le _ k _).trans (hbdd n s hs_ab)
  · refine Filter.Eventually.of_forall fun s hs ↦ ?_
    have hs_ab : s ∈ Set.Icc a b := Set.uIcc_subset_Icc ht₀ ht (Set.uIoc_subset_uIcc hs)
    have htail : Tendsto (fun n : ℕ ↦ ‖freqProj ((n + 1 : ℕ) : ℝ) k k (f s) - f s‖)
        atTop (𝓝 0) := by
      have h1 := ((tendsto_freqProj k (f s)).comp (tendsto_add_atTop_nat 1)).sub
        (tendsto_const_nhds (x := f s))
      simpa only [Function.comp_apply, sub_self, norm_zero] using h1.norm
    have hdiff : Tendsto (fun n ↦ ‖fn n s - f s‖) atTop (𝓝 0) := by
      have h1 := (hpt s hs_ab).sub (tendsto_const_nhds (x := f s))
      simpa only [sub_self, norm_zero] using h1.norm
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa only [add_zero] using hdiff.add htail)
    have hsplit : freqProj ((n + 1 : ℕ) : ℝ) k k (fn n s) - f s =
        freqProj ((n + 1 : ℕ) : ℝ) k k (fn n s - f s) +
          (freqProj ((n + 1 : ℕ) : ℝ) k k (f s) - f s) := by
      rw [map_sub]; abel
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add (norm_freqProj_le _ k _) le_rfl)

/-! ### 2. Step 1: Uniform Cauchy Estimates for Band-Limited Galerkin Flows -/

private lemma galerkinFlow_diffStateVec_bound
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b) (u₀ : RealHk 3) (ρ₀ : RealHk 2)
    (hwidth : ∀ t ∈ Set.Icc a b, |t - t₀| ≤ localHalfWidth u₀ ρ₀) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ m n : ℕ, m ≤ n → ∀ t ∈ Set.Icc a b,
      ‖diffStateVec
        ((galerkinFlow ((n + 1 : ℕ) : ℝ) (localRadius u₀ ρ₀) a b t₀ u₀ ρ₀ t).1 -
          (galerkinFlow ((m + 1 : ℕ) : ℝ) (localRadius u₀ ρ₀) a b t₀ u₀ ρ₀ t).1)
        ((galerkinFlow ((n + 1 : ℕ) : ℝ) (localRadius u₀ ρ₀) a b t₀ u₀ ρ₀ t).2 -
          (galerkinFlow ((m + 1 : ℕ) : ℝ) (localRadius u₀ ρ₀) a b t₀ u₀ ρ₀ t).2)‖ ≤
        C₁ / ((m + 1 : ℕ) : ℝ) := by
  set B : ℝ := localRadius u₀ ρ₀
  have hB_pos : 0 < B := localRadius_pos u₀ ρ₀
  have hB_nn : 0 ≤ B := hB_pos.le
  set W : ℝ := localHalfWidth u₀ ρ₀
  have hW_nn : 0 ≤ W := (localHalfWidth_pos u₀ ρ₀).le
  set C₁ : ℝ := Real.exp (diffEnergyConst * B * W) *
    ((‖u₀‖ + ‖ρ₀‖) + galerkinRemConst * B ^ 2 * W)
  have hC₁_nn : 0 ≤ C₁ := by
    have hrem : 0 ≤ galerkinRemConst := by rw [galerkinRemConst_def]; norm_num
    positivity
  refine ⟨C₁, hC₁_nn, fun m n hmn t ht ↦ ?_⟩
  set R₁ : ℝ := ((m + 1 : ℕ) : ℝ)
  set R₂ : ℝ := ((n + 1 : ℕ) : ℝ)
  have hR₁_pos : 0 < R₁ := by positivity
  have hR_le : R₁ ≤ R₂ := by
    dsimp only [R₁, R₂]
    exact_mod_cast Nat.add_le_add_right hmn 1
  set zm : ℝ → DPState := galerkinFlow R₁ B a b t₀ u₀ ρ₀
  set zn : ℝ → DPState := galerkinFlow R₂ B a b t₀ u₀ ρ₀
  set Z : ℝ → DiffEnergySpace := fun τ ↦ diffStateVec ((zn τ).1 - (zm τ).1) ((zn τ).2 - (zm τ).2)
  set Z' : ℝ → DiffEnergySpace :=
    fun τ ↦ galerkinStateDerivVec R₁ R₂ (zm τ).1 (zn τ).1 (zm τ).2 (zn τ).2
  have hZ_eq : ∀ τ, Z τ = diffStateVecCLM (zn τ - zm τ) := fun τ ↦ by
    rw [diffStateVecCLM_apply]; rfl
  have hZ_deriv : ∀ τ ∈ Set.Icc a b, HasDerivWithinAt Z (Z' τ) (Set.Icc a b) τ := fun τ hτ ↦ by
    have hdm := hasDerivWithinAt_galerkinFlow_unmodified (R := R₁) ht₀ hwidth hτ
    have hdn := hasDerivWithinAt_galerkinFlow_unmodified (R := R₂) ht₀ hwidth hτ
    have hdp : HasDerivWithinAt (fun s ↦ zn s - zm s)
        (freqProj R₂ 2 3 (dpRhsU (zn τ).1 (zn τ).2) - freqProj R₁ 2 3 (dpRhsU (zm τ).1 (zm τ).2),
          freqProj R₂ 1 2 (dpRhsRho (zn τ).1 (zn τ).2) -
            freqProj R₁ 1 2 (dpRhsRho (zm τ).1 (zm τ).2))
        (Set.Icc a b) τ := (hdn.1.sub hdm.1).prodMk (hdn.2.sub hdm.2)
    have hcomp := diffStateVecCLM.hasFDerivAt.comp_hasDerivWithinAt τ hdp
    refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall hZ_eq)
      (hZ_eq τ)).congr_deriv ?_
    dsimp only [Z']
    rw [diffStateVecCLM_apply, galerkinStateDerivVec_def]
  have hZ_cont : ContinuousOn Z (Set.Icc a b) := fun τ hτ ↦ (hZ_deriv τ hτ).continuousWithinAt
  have hZ0 : ‖Z t₀‖ ≤ (‖u₀‖ + ‖ρ₀‖) / R₁ := by
    have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hinv : (2 * Real.pi * R₁)⁻¹ ≤ R₁⁻¹ := by
      have hle : R₁ ≤ 2 * Real.pi * R₁ := by nlinarith
      exact inv_anti₀ hR₁_pos hle
    have hu_init : ‖TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2
        ((zn t₀).1 - (zm t₀).1))‖ ≤ ‖u₀‖ / R₁ := by
      have hz0_n : (zn t₀).1 = freqProj R₂ 3 3 u₀ := by
        dsimp only [zn]; rw [galerkinFlow_init ht₀]
      have hz0_m : (zm t₀).1 = freqProj R₁ 3 3 u₀ := by
        dsimp only [zm]; rw [galerkinFlow_init ht₀]
      rw [hz0_n, hz0_m, lowerOrder_sub, lowerOrder_sub, lowerOrder_freqProj, lowerOrder_freqProj,
        lowerOrder_freqProj, lowerOrder_freqProj, ← freqProj_lowerOrder R₂ 2 1 u₀,
        ← freqProj_lowerOrder R₁ 2 1 u₀, ← freqProj_lowerOrder R₂ 1 1 _,
        ← freqProj_lowerOrder R₁ 1 1 _]
      calc ‖freqProj R₂ 1 1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 u₀)) -
              freqProj R₁ 1 1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 u₀))‖
          ≤ (2 * Real.pi * R₁)⁻¹ * ‖TauCeti.Wkp.lowerOrder 2 u₀‖ :=
            norm_freqProj_sub_le hR₁_pos hR_le 1 (TauCeti.Wkp.lowerOrder 2 u₀)
        _ ≤ R₁⁻¹ * ‖u₀‖ := mul_le_mul hinv (TauCeti.Wkp.norm_lowerOrder_le 2 u₀)
            (norm_nonneg _) (inv_nonneg.mpr hR₁_pos.le)
        _ = ‖u₀‖ / R₁ := by rw [div_eq_inv_mul]
    have hρ_init : ‖TauCeti.Wkp.lowerOrder 0 (TauCeti.Wkp.lowerOrder 1
        ((zn t₀).2 - (zm t₀).2))‖ ≤ ‖ρ₀‖ / R₁ := by
      have hz0_n : (zn t₀).2 = freqProj R₂ 2 2 ρ₀ := by
        dsimp only [zn]; rw [galerkinFlow_init ht₀]
      have hz0_m : (zm t₀).2 = freqProj R₁ 2 2 ρ₀ := by
        dsimp only [zm]; rw [galerkinFlow_init ht₀]
      rw [hz0_n, hz0_m, lowerOrder_sub, lowerOrder_sub, lowerOrder_freqProj, lowerOrder_freqProj,
        lowerOrder_freqProj, lowerOrder_freqProj, ← freqProj_lowerOrder R₂ 1 0 ρ₀,
        ← freqProj_lowerOrder R₁ 1 0 ρ₀, ← freqProj_lowerOrder R₂ 0 0 _,
        ← freqProj_lowerOrder R₁ 0 0 _]
      calc ‖freqProj R₂ 0 0 (TauCeti.Wkp.lowerOrder 0 (TauCeti.Wkp.lowerOrder 1 ρ₀)) -
              freqProj R₁ 0 0 (TauCeti.Wkp.lowerOrder 0 (TauCeti.Wkp.lowerOrder 1 ρ₀))‖
          ≤ (2 * Real.pi * R₁)⁻¹ * ‖TauCeti.Wkp.lowerOrder 1 ρ₀‖ :=
            norm_freqProj_sub_le hR₁_pos hR_le 0 (TauCeti.Wkp.lowerOrder 1 ρ₀)
        _ ≤ R₁⁻¹ * ‖ρ₀‖ := mul_le_mul hinv (TauCeti.Wkp.norm_lowerOrder_le 1 ρ₀)
            (norm_nonneg _) (inv_nonneg.mpr hR₁_pos.le)
        _ = ‖ρ₀‖ / R₁ := by rw [div_eq_inv_mul]
    have hsq : ‖Z t₀‖ ^ 2 ≤ ((‖u₀‖ + ‖ρ₀‖) / R₁) ^ 2 := by
      dsimp only [Z]
      rw [norm_sq_diffStateVec]
      have h1 : ‖TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2
          ((zn t₀).1 - (zm t₀).1))‖ ^ 2 ≤ (‖u₀‖ / R₁) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hu_init 2
      have h2 : ‖TauCeti.Wkp.lowerOrder 0 (TauCeti.Wkp.lowerOrder 1
          ((zn t₀).2 - (zm t₀).2))‖ ^ 2 ≤ (‖ρ₀‖ / R₁) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hρ_init 2
      have h3 : (‖u₀‖ / R₁) ^ 2 + (‖ρ₀‖ / R₁) ^ 2 ≤ ((‖u₀‖ + ‖ρ₀‖) / R₁) ^ 2 := by
        have hcross : 0 ≤ 2 * (‖u₀‖ / R₁) * (‖ρ₀‖ / R₁) := by positivity
        have halg : ((‖u₀‖ + ‖ρ₀‖) / R₁) ^ 2 =
            (‖u₀‖ / R₁) ^ 2 + (‖ρ₀‖ / R₁) ^ 2 + 2 * (‖u₀‖ / R₁) * (‖ρ₀‖ / R₁) := by ring
        linarith
      linarith
    have hrhs_nn : 0 ≤ (‖u₀‖ + ‖ρ₀‖) / R₁ := by positivity
    nlinarith [norm_nonneg (Z t₀)]
  have hinner : ∀ τ ∈ Set.Icc a b,
      |⟪Z τ, Z' τ⟫_ℝ| ≤
        (diffEnergyConst * B) * ‖Z τ‖ ^ 2 + (galerkinRemConst * B ^ 2 / R₁) * ‖Z τ‖ :=
    fun τ hτ ↦ by
      have hm_proj := freqProj_galerkinFlow (R := R₁) hB_nn ht₀ u₀ ρ₀ hτ
      have hn_proj := freqProj_galerkinFlow (R := R₂) hB_nn ht₀ u₀ ρ₀ hτ
      have hm_lt := norm_galerkinFlow_lt_localRadius (R := R₁) ht₀ hwidth τ hτ
      have hn_lt := norm_galerkinFlow_lt_localRadius (R := R₂) ht₀ hwidth τ hτ
      have hm1 : ‖(zm τ).1‖ ≤ B := (le_max_left _ _).trans hm_lt.le
      have hm2 : ‖(zm τ).2‖ ≤ B := (le_max_right _ _).trans hm_lt.le
      have hn1 : ‖(zn τ).1‖ ≤ B := (le_max_left _ _).trans hn_lt.le
      have hn2 : ‖(zn τ).2‖ ≤ B := (le_max_right _ _).trans hn_lt.le
      exact abs_inner_galerkinStateDeriv_le hR₁_pos hR_le hm_proj.1 hm_proj.2 hn_proj.1 hn_proj.2
        hm1 hn1 hm2 hn2
  have hα : 0 ≤ diffEnergyConst * B := mul_nonneg diffEnergyConst_nonneg hB_nn
  have hε : 0 ≤ galerkinRemConst * B ^ 2 / R₁ := by
    have hrem : 0 ≤ galerkinRemConst := by rw [galerkinRemConst_def]; norm_num
    positivity
  have hgr := norm_le_exp_mul_add_twoSided ht₀ hα hε hZ_cont hZ_deriv hZ0 hinner t ht
  have htw : |t - t₀| ≤ W := hwidth t ht
  have hexp_le : Real.exp (diffEnergyConst * B * |t - t₀|) ≤
      Real.exp (diffEnergyConst * B * W) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htw hα)
  have hfac_le : (‖u₀‖ + ‖ρ₀‖) / R₁ + (galerkinRemConst * B ^ 2 / R₁) * |t - t₀| ≤
      ((‖u₀‖ + ‖ρ₀‖) + galerkinRemConst * B ^ 2 * W) / R₁ := by
    have h1 : (galerkinRemConst * B ^ 2 / R₁) * |t - t₀| ≤
        (galerkinRemConst * B ^ 2 / R₁) * W :=
      mul_le_mul_of_nonneg_left htw hε
    have halg : ((‖u₀‖ + ‖ρ₀‖) + galerkinRemConst * B ^ 2 * W) / R₁ =
        (‖u₀‖ + ‖ρ₀‖) / R₁ + (galerkinRemConst * B ^ 2 / R₁) * W := by ring
    linarith
  calc ‖Z t‖
      ≤ Real.exp (diffEnergyConst * B * |t - t₀|) *
          ((‖u₀‖ + ‖ρ₀‖) / R₁ + (galerkinRemConst * B ^ 2 / R₁) * |t - t₀|) := hgr
    _ ≤ Real.exp (diffEnergyConst * B * W) *
          (((‖u₀‖ + ‖ρ₀‖) + galerkinRemConst * B ^ 2 * W) / R₁) :=
        mul_le_mul hexp_le hfac_le (by positivity) (Real.exp_nonneg _)
    _ = C₁ / R₁ := by dsimp only [C₁]; ring

private lemma galerkinFlow_cauchy_lowerOrder
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b) (u₀ : RealHk 3) (ρ₀ : RealHk 2)
    (hwidth : ∀ t ∈ Set.Icc a b, |t - t₀| ≤ localHalfWidth u₀ ρ₀) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ m n : ℕ, m ≤ n → ∀ t ∈ Set.Icc a b,
      ‖TauCeti.Wkp.lowerOrder 2
          (galerkinFlow ((n + 1 : ℕ) : ℝ) (localRadius u₀ ρ₀) a b t₀ u₀ ρ₀ t).1 -
        TauCeti.Wkp.lowerOrder 2
          (galerkinFlow ((m + 1 : ℕ) : ℝ) (localRadius u₀ ρ₀) a b t₀ u₀ ρ₀ t).1‖ ≤
        C₂ / Real.sqrt ((m + 1 : ℕ) : ℝ) ∧
      ‖TauCeti.Wkp.lowerOrder 1
          (galerkinFlow ((n + 1 : ℕ) : ℝ) (localRadius u₀ ρ₀) a b t₀ u₀ ρ₀ t).2 -
        TauCeti.Wkp.lowerOrder 1
          (galerkinFlow ((m + 1 : ℕ) : ℝ) (localRadius u₀ ρ₀) a b t₀ u₀ ρ₀ t).2‖ ≤
        C₂ / Real.sqrt ((m + 1 : ℕ) : ℝ) := by
  obtain ⟨C₁, hC₁, hZ⟩ := galerkinFlow_diffStateVec_bound ht₀ u₀ ρ₀ hwidth
  set B : ℝ := localRadius u₀ ρ₀
  have hB : 0 ≤ B := (localRadius_pos u₀ ρ₀).le
  set C₂ : ℝ := Real.sqrt (4 * B * C₁)
  refine ⟨C₂, Real.sqrt_nonneg _, fun m n hmn t ht ↦ ?_⟩
  set zm := galerkinFlow ((m + 1 : ℕ) : ℝ) B a b t₀ u₀ ρ₀ t
  set zn := galerkinFlow ((n + 1 : ℕ) : ℝ) B a b t₀ u₀ ρ₀ t
  have hm_lt := norm_galerkinFlow_lt_localRadius (R := ((m + 1 : ℕ) : ℝ)) ht₀ hwidth t ht
  have hn_lt := norm_galerkinFlow_lt_localRadius (R := ((n + 1 : ℕ) : ℝ)) ht₀ hwidth t ht
  have hZt := hZ m n hmn t ht
  have hR₁_nn : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by positivity
  have hC₂_sq : (C₂ / Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ 2 =
      4 * B * C₁ / ((m + 1 : ℕ) : ℝ) := by
    rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hR₁_nn]
  have hdiff_u : ‖zn.1 - zm.1‖ ≤ 2 * B := by
    have h1 : ‖zn.1‖ ≤ B := (le_max_left _ _).trans hn_lt.le
    have h2 : ‖zm.1‖ ≤ B := (le_max_left _ _).trans hm_lt.le
    linarith [norm_sub_le zn.1 zm.1]
  have hdiff_ρ : ‖zn.2 - zm.2‖ ≤ 2 * B := by
    have h1 : ‖zn.2‖ ≤ B := (le_max_right _ _).trans hn_lt.le
    have h2 : ‖zm.2‖ ≤ B := (le_max_right _ _).trans hm_lt.le
    linarith [norm_sub_le zn.2 zm.2]
  constructor
  · have hsq : ‖TauCeti.Wkp.lowerOrder 2 zn.1 - TauCeti.Wkp.lowerOrder 2 zm.1‖ ^ 2 ≤
        (C₂ / Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ 2 := by
      rw [← lowerOrder_sub, hC₂_sq]
      calc ‖TauCeti.Wkp.lowerOrder 2 (zn.1 - zm.1)‖ ^ 2
          ≤ 2 * ‖TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (zn.1 - zm.1))‖ *
              ‖zn.1 - zm.1‖ := norm_lowerOrder_sq_le_two_mul 1 (zn.1 - zm.1)
        _ ≤ 2 * (C₁ / ((m + 1 : ℕ) : ℝ)) * (2 * B) := by
            have hlo : ‖TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (zn.1 - zm.1))‖ ≤
                C₁ / ((m + 1 : ℕ) : ℝ) :=
              (norm_lowerOrder_w_le_diffStateVec _ _).trans hZt
            have hstep1 : 2 * ‖TauCeti.Wkp.lowerOrder 1
                (TauCeti.Wkp.lowerOrder 2 (zn.1 - zm.1))‖ ≤ 2 * (C₁ / ((m + 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hlo (by norm_num)
            exact mul_le_mul hstep1 hdiff_u (norm_nonneg _) (by positivity)
        _ = 4 * B * C₁ / ((m + 1 : ℕ) : ℝ) := by ring
    have hrhs_nn : 0 ≤ C₂ / Real.sqrt ((m + 1 : ℕ) : ℝ) := by positivity
    nlinarith [norm_nonneg (TauCeti.Wkp.lowerOrder 2 zn.1 - TauCeti.Wkp.lowerOrder 2 zm.1)]
  · have hsq : ‖TauCeti.Wkp.lowerOrder 1 zn.2 - TauCeti.Wkp.lowerOrder 1 zm.2‖ ^ 2 ≤
        (C₂ / Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ 2 := by
      rw [← lowerOrder_sub, hC₂_sq]
      calc ‖TauCeti.Wkp.lowerOrder 1 (zn.2 - zm.2)‖ ^ 2
          ≤ 2 * ‖TauCeti.Wkp.lowerOrder 0 (TauCeti.Wkp.lowerOrder 1 (zn.2 - zm.2))‖ *
              ‖zn.2 - zm.2‖ := norm_lowerOrder_sq_le_two_mul 0 (zn.2 - zm.2)
        _ ≤ 2 * (C₁ / ((m + 1 : ℕ) : ℝ)) * (2 * B) := by
            have hlo : ‖TauCeti.Wkp.lowerOrder 0 (TauCeti.Wkp.lowerOrder 1 (zn.2 - zm.2))‖ ≤
                C₁ / ((m + 1 : ℕ) : ℝ) :=
              (norm_lowerOrder_eta_le_diffStateVec _ _).trans hZt
            have hstep1 : 2 * ‖TauCeti.Wkp.lowerOrder 0
                (TauCeti.Wkp.lowerOrder 1 (zn.2 - zm.2))‖ ≤ 2 * (C₁ / ((m + 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hlo (by norm_num)
            exact mul_le_mul hstep1 hdiff_ρ (norm_nonneg _) (by positivity)
        _ = 4 * B * C₁ / ((m + 1 : ℕ) : ℝ) := by ring
    have hrhs_nn : 0 ≤ C₂ / Real.sqrt ((m + 1 : ℕ) : ℝ) := by positivity
    nlinarith [norm_nonneg (TauCeti.Wkp.lowerOrder 1 zn.2 - TauCeti.Wkp.lowerOrder 1 zm.2)]

/-! ### 3. Step 2: Limit Extraction, Lift to `H³ × H²`, Tame Bound, and Continuity at `t₀` -/

private lemma exists_limit_integral_solution_Icc
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b) (u₀ : RealHk 3) (ρ₀ : RealHk 2)
    (hwidth : ∀ t ∈ Set.Icc a b, |t - t₀| ≤ localHalfWidth u₀ ρ₀) :
    ∃ u : ℝ → RealHk 3, ∃ ρ : ℝ → RealHk 2,
      u t₀ = u₀ ∧ ρ t₀ = ρ₀ ∧
      (∀ t ∈ Set.Icc a b, ‖u t‖ ≤ localRadius u₀ ρ₀ ∧ ‖ρ t‖ ≤ localRadius u₀ ρ₀) ∧
      ContinuousOn (fun t ↦ TauCeti.Wkp.lowerOrder 2 (u t)) (Set.Icc a b) ∧
      ContinuousOn (fun t ↦ TauCeti.Wkp.lowerOrder 1 (ρ t)) (Set.Icc a b) ∧
      ContinuousWithinAt u (Set.Icc a b) t₀ ∧
      ContinuousWithinAt ρ (Set.Icc a b) t₀ ∧
      (∀ t ∈ Set.Icc a b,
        TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (u t)) =
          TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (u t₀)) +
            ∫ s in t₀..t, TauCeti.Wkp.lowerOrder 1 (dpRhsU (u s) (ρ s))) ∧
      (∀ t ∈ Set.Icc a b,
        TauCeti.Wkp.lowerOrder 0 (TauCeti.Wkp.lowerOrder 1 (ρ t)) =
          TauCeti.Wkp.lowerOrder 0 (TauCeti.Wkp.lowerOrder 1 (ρ t₀)) +
            ∫ s in t₀..t, TauCeti.Wkp.lowerOrder 0 (dpRhsRho (u s) (ρ s))) ∧
      (∀ t ∈ Set.Icc a b, ‖u t‖ ^ 2 + ‖ρ t‖ ^ 2 ≤
        (‖u₀‖ ^ 2 + ‖ρ₀‖ ^ 2) * Real.exp (2 * tameEnergyConst *
          |∫ s in t₀..t, (w1InftyNormH3 (u s) + lInftyNormHk (Nat.le_succ 1) (ρ s))|)) := by
  set B : ℝ := localRadius u₀ ρ₀
  have hB_pos : 0 < B := localRadius_pos u₀ ρ₀
  have hB_nn : 0 ≤ B := hB_pos.le
  set z : ℕ → ℝ → DPState := fun n t ↦ galerkinFlow ((n + 1 : ℕ) : ℝ) B a b t₀ u₀ ρ₀ t
  obtain ⟨C₂, hC₂, hcauchy⟩ := galerkinFlow_cauchy_lowerOrder ht₀ u₀ ρ₀ hwidth
  obtain ⟨u₂, hu₂_unif⟩ := exists_uniformLimit_of_cauchy_sqrt hC₂
    (fun m n hmn t ht ↦ (hcauchy m n hmn t ht).1)
  obtain ⟨ρ₁, hρ₁_unif⟩ := exists_uniformLimit_of_cauchy_sqrt hC₂
    (fun m n hmn t ht ↦ (hcauchy m n hmn t ht).2)
  have hz_cont : ∀ n, ContinuousOn (z n) (Set.Icc a b) := fun n ↦
    continuousOn_galerkinFlow hB_nn ht₀ u₀ ρ₀
  have hu₂_cont : ContinuousOn u₂ (Set.Icc a b) :=
    hu₂_unif.continuousOn (Filter.Frequently.of_forall fun n ↦
      ((TauCeti.Wkp.lowerOrderL 2).continuous.comp_continuousOn
        (continuous_fst.comp_continuousOn (hz_cont n))).congr fun s _ ↦
        (TauCeti.Wkp.lowerOrderL_apply 2 _).symm)
  have hρ₁_cont : ContinuousOn ρ₁ (Set.Icc a b) :=
    hρ₁_unif.continuousOn (Filter.Frequently.of_forall fun n ↦
      ((TauCeti.Wkp.lowerOrderL 1).continuous.comp_continuousOn
        (continuous_snd.comp_continuousOn (hz_cont n))).congr fun s _ ↦
        (TauCeti.Wkp.lowerOrderL_apply 1 _).symm)
  have hu₂_pt : ∀ t ∈ Set.Icc a b,
      Tendsto (fun n ↦ TauCeti.Wkp.lowerOrder 2 (z n t).1) atTop (𝓝 (u₂ t)) := fun t ht ↦
    hu₂_unif.tendsto_at ht
  have hρ₁_pt : ∀ t ∈ Set.Icc a b,
      Tendsto (fun n ↦ TauCeti.Wkp.lowerOrder 1 (z n t).2) atTop (𝓝 (ρ₁ t)) := fun t ht ↦
    hρ₁_unif.tendsto_at ht
  have hu₂_init : u₂ t₀ = TauCeti.Wkp.lowerOrder 2 u₀ := by
    have h1 : Tendsto (fun n : ℕ ↦ TauCeti.Wkp.lowerOrder 2 (z n t₀).1) atTop
        (𝓝 (TauCeti.Wkp.lowerOrder 2 u₀)) := by
      have h2 := (tendsto_freqProj 2 (TauCeti.Wkp.lowerOrder 2 u₀)).comp
        (tendsto_add_atTop_nat 1)
      refine h2.congr fun n ↦ ?_
      change freqProj ((n + 1 : ℕ) : ℝ) 2 2 (TauCeti.Wkp.lowerOrder 2 u₀) =
        TauCeti.Wkp.lowerOrder 2 (z n t₀).1
      rw [freqProj_lowerOrder, ← lowerOrder_freqProj]
      dsimp only [z]
      rw [galerkinFlow_init ht₀]
    exact tendsto_nhds_unique (hu₂_pt t₀ ht₀) h1
  have hρ₁_init : ρ₁ t₀ = TauCeti.Wkp.lowerOrder 1 ρ₀ := by
    have h1 : Tendsto (fun n : ℕ ↦ TauCeti.Wkp.lowerOrder 1 (z n t₀).2) atTop
        (𝓝 (TauCeti.Wkp.lowerOrder 1 ρ₀)) := by
      have h2 := (tendsto_freqProj 1 (TauCeti.Wkp.lowerOrder 1 ρ₀)).comp
        (tendsto_add_atTop_nat 1)
      refine h2.congr fun n ↦ ?_
      change freqProj ((n + 1 : ℕ) : ℝ) 1 1 (TauCeti.Wkp.lowerOrder 1 ρ₀) =
        TauCeti.Wkp.lowerOrder 1 (z n t₀).2
      rw [freqProj_lowerOrder, ← lowerOrder_freqProj]
      dsimp only [z]
      rw [galerkinFlow_init ht₀]
    exact tendsto_nhds_unique (hρ₁_pt t₀ ht₀) h1
  -- Pointwise lift from `H² × H¹` to `H³ × H²`
  have hlift_u : ∀ t ∈ Set.Icc a b,
      ∃ v : RealHk 3, TauCeti.Wkp.lowerOrder 2 v = u₂ t ∧ ‖v‖ ≤ B := fun t ht ↦ by
    refine exists_lift_of_freqProj_norm_le hB_nn fun K ↦ ?_
    have htend : Tendsto (fun n ↦ ‖freqProj (K : ℝ) 2 3 (TauCeti.Wkp.lowerOrder 2 (z n t).1)‖)
        atTop (𝓝 ‖freqProj (K : ℝ) 2 3 (u₂ t)‖) :=
      ((freqProj (K : ℝ) 2 3).continuous.tendsto (u₂ t) |>.comp (hu₂_pt t ht)).norm
    exact le_of_tendsto htend (Filter.Eventually.of_forall fun n ↦ by
      rw [freqProj_lowerOrder]
      exact (norm_freqProj_le _ 3 _).trans
        ((le_max_left _ _).trans (norm_galerkinFlow_lt_localRadius ht₀ hwidth t ht).le))
  have hlift_ρ : ∀ t ∈ Set.Icc a b,
      ∃ σ : RealHk 2, TauCeti.Wkp.lowerOrder 1 σ = ρ₁ t ∧ ‖σ‖ ≤ B := fun t ht ↦ by
    refine exists_lift_of_freqProj_norm_le hB_nn fun K ↦ ?_
    have htend : Tendsto (fun n ↦ ‖freqProj (K : ℝ) 1 2 (TauCeti.Wkp.lowerOrder 1 (z n t).2)‖)
        atTop (𝓝 ‖freqProj (K : ℝ) 1 2 (ρ₁ t)‖) :=
      ((freqProj (K : ℝ) 1 2).continuous.tendsto (ρ₁ t) |>.comp (hρ₁_pt t ht)).norm
    exact le_of_tendsto htend (Filter.Eventually.of_forall fun n ↦ by
      rw [freqProj_lowerOrder]
      exact (norm_freqProj_le _ 2 _).trans
        ((le_max_right _ _).trans (norm_galerkinFlow_lt_localRadius ht₀ hwidth t ht).le))
  classical
  let u : ℝ → RealHk 3 := fun t ↦ if ht : t ∈ Set.Icc a b then (hlift_u t ht).choose else 0
  let ρ : ℝ → RealHk 2 := fun t ↦ if ht : t ∈ Set.Icc a b then (hlift_ρ t ht).choose else 0
  have hu_lo : ∀ t ∈ Set.Icc a b, TauCeti.Wkp.lowerOrder 2 (u t) = u₂ t := fun t ht ↦ by
    dsimp only [u]; simp only [ht, ↓reduceDIte]; exact (hlift_u t ht).choose_spec.1
  have hρ_lo : ∀ t ∈ Set.Icc a b, TauCeti.Wkp.lowerOrder 1 (ρ t) = ρ₁ t := fun t ht ↦ by
    dsimp only [ρ]; simp only [ht, ↓reduceDIte]; exact (hlift_ρ t ht).choose_spec.1
  have hu_bdd : ∀ t ∈ Set.Icc a b, ‖u t‖ ≤ B := fun t ht ↦ by
    dsimp only [u]; simp only [ht, ↓reduceDIte]; exact (hlift_u t ht).choose_spec.2
  have hρ_bdd : ∀ t ∈ Set.Icc a b, ‖ρ t‖ ≤ B := fun t ht ↦ by
    dsimp only [ρ]; simp only [ht, ↓reduceDIte]; exact (hlift_ρ t ht).choose_spec.2
  have hu0 : u t₀ = u₀ := lowerOrder_injective 2 ((hu_lo t₀ ht₀).trans hu₂_init)
  have hρ0 : ρ t₀ = ρ₀ := lowerOrder_injective 1 ((hρ_lo t₀ ht₀).trans hρ₁_init)
  have hu_lo_cont : ContinuousOn (fun t ↦ TauCeti.Wkp.lowerOrder 2 (u t)) (Set.Icc a b) :=
    hu₂_cont.congr hu_lo
  have hρ_lo_cont : ContinuousOn (fun t ↦ TauCeti.Wkp.lowerOrder 1 (ρ t)) (Set.Icc a b) :=
    hρ₁_cont.congr hρ_lo
  -- Tame weight convergence and tame exponential energy bound
  let gn : ℕ → ℝ → ℝ := fun n s ↦
    w1InftyNormH3 (z n s).1 + lInftyNormHk (Nat.le_succ 1) (z n s).2
  let g : ℝ → ℝ := fun s ↦ w1InftyNormH3 (u s) + lInftyNormHk (Nat.le_succ 1) (ρ s)
  have hg_cont : ContinuousOn g (Set.Icc a b) := by
    have hc : ContinuousOn (fun s ↦ tameWeightLow (u₂ s, ρ₁ s)) (Set.Icc a b) :=
      continuous_tameWeightLow.comp_continuousOn (hu₂_cont.prodMk hρ₁_cont)
    exact hc.congr fun s hs ↦ by
      dsimp only [g]
      rw [tameWeightLow_eq, hu_lo s hs, hρ_lo s hs]
  have hgn_unif : TendstoUniformlyOn gn g atTop (Set.Icc a b) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hu_ev := Metric.tendstoUniformlyOn_iff.mp hu₂_unif (ε / 3) (by positivity)
    have hρ_ev := Metric.tendstoUniformlyOn_iff.mp hρ₁_unif (ε / 3) (by positivity)
    filter_upwards [hu_ev, hρ_ev] with n hnu hnρ s hs
    have h1 := hnu s hs
    have h2 := hnρ s hs
    rw [dist_eq_norm] at h1 h2
    rw [Real.dist_eq]
    have heq : g s - gn n s =
        tameWeightLow (u₂ s, ρ₁ s) -
          tameWeightLow (TauCeti.Wkp.lowerOrder 2 (z n s).1,
            TauCeti.Wkp.lowerOrder 1 (z n s).2) := by
      dsimp only [g, gn]
      rw [tameWeightLow_eq, tameWeightLow_eq, hu_lo s hs, hρ_lo s hs]
    rw [heq]
    have hlip := abs_tameWeightLow_sub_le (u₂ s, ρ₁ s)
      (TauCeti.Wkp.lowerOrder 2 (z n s).1, TauCeti.Wkp.lowerOrder 1 (z n s).2)
    dsimp only at hlip
    linarith
  have hgn_int_tend : ∀ t ∈ Set.Icc a b,
      Tendsto (fun n ↦ ∫ s in t₀..t, gn n s) atTop (𝓝 (∫ s in t₀..t, g s)) := fun t ht ↦ by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set δ : ℝ := ε / (|t - t₀| + 1)
    have hδ : 0 < δ := by positivity
    have hev := Metric.tendstoUniformlyOn_iff.mp hgn_unif δ hδ
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
    refine ⟨N, fun n hn ↦ ?_⟩
    have hgn_cont_n : ContinuousOn (gn n) (Set.Icc a b) :=
      (continuous_w1InftyNormH3.comp_continuousOn
        (continuous_fst.comp_continuousOn (hz_cont n))).add
        ((continuous_lInftyNormHk (Nat.le_succ 1)).comp_continuousOn
          (continuous_snd.comp_continuousOn (hz_cont n)))
    have hsub_int : (∫ s in t₀..t, gn n s) - (∫ s in t₀..t, g s) =
        ∫ s in t₀..t, (gn n s - g s) :=
      (intervalIntegral.integral_sub
        (hgn_cont_n.mono (Set.uIcc_subset_Icc ht₀ ht)).intervalIntegrable
        (hg_cont.mono (Set.uIcc_subset_Icc ht₀ ht)).intervalIntegrable).symm
    rw [Real.dist_eq, hsub_int]
    have hbd : ∀ s ∈ Set.uIoc t₀ t, ‖gn n s - g s‖ ≤ δ := fun s hs ↦ by
      have hs_ab : s ∈ Set.Icc a b := Set.uIcc_subset_Icc ht₀ ht (Set.uIoc_subset_uIcc hs)
      have h' := hN n hn s hs_ab
      rw [Real.dist_eq, abs_sub_comm] at h'
      exact h'.le
    have hint_le : ‖∫ s in t₀..t, (gn n s - g s)‖ ≤ δ * |t - t₀| :=
      intervalIntegral.norm_integral_le_of_norm_le_const hbd
    have hlt : δ * |t - t₀| < ε := by
      dsimp only [δ]
      have hpos : (0 : ℝ) < |t - t₀| + 1 := by positivity
      rw [div_mul_eq_mul_div, div_lt_iff₀ hpos]
      nlinarith
    exact lt_of_le_of_lt (by simpa only [Real.norm_eq_abs] using hint_le) hlt
  have htame : ∀ t ∈ Set.Icc a b, ‖u t‖ ^ 2 + ‖ρ t‖ ^ 2 ≤
      (‖u₀‖ ^ 2 + ‖ρ₀‖ ^ 2) * Real.exp (2 * tameEnergyConst * |∫ s in t₀..t, g s|) := by
    intro t ht
    have hK_bound : ∀ K : ℕ, ‖freqProj (K : ℝ) 3 3 (u t)‖ ^ 2 + ‖freqProj (K : ℝ) 2 2 (ρ t)‖ ^ 2 ≤
        (‖u₀‖ ^ 2 + ‖ρ₀‖ ^ 2) * Real.exp (2 * tameEnergyConst * |∫ s in t₀..t, g s|) := fun K ↦ by
      have hlhs : Tendsto
          (fun n ↦ ‖freqProj (K : ℝ) 3 3 (z n t).1‖ ^ 2 + ‖freqProj (K : ℝ) 2 2 (z n t).2‖ ^ 2)
          atTop (𝓝 (‖freqProj (K : ℝ) 3 3 (u t)‖ ^ 2 + ‖freqProj (K : ℝ) 2 2 (ρ t)‖ ^ 2)) := by
        have h1 : Tendsto (fun n ↦ ‖freqProj (K : ℝ) 3 3 (z n t).1‖ ^ 2) atTop
            (𝓝 (‖freqProj (K : ℝ) 3 3 (u t)‖ ^ 2)) := by
          have ht1 := ((freqProj (K : ℝ) 2 3).continuous.tendsto (u₂ t) |>.comp
            (hu₂_pt t ht)).norm.pow 2
          rw [← hu_lo t ht, freqProj_lowerOrder] at ht1
          exact ht1.congr fun n ↦ by
            dsimp only [Function.comp_apply]
            rw [freqProj_lowerOrder]
        have h2 : Tendsto (fun n ↦ ‖freqProj (K : ℝ) 2 2 (z n t).2‖ ^ 2) atTop
            (𝓝 (‖freqProj (K : ℝ) 2 2 (ρ t)‖ ^ 2)) := by
          have ht2 := ((freqProj (K : ℝ) 1 2).continuous.tendsto (ρ₁ t) |>.comp
            (hρ₁_pt t ht)).norm.pow 2
          rw [← hρ_lo t ht, freqProj_lowerOrder] at ht2
          exact ht2.congr fun n ↦ by
            dsimp only [Function.comp_apply]
            rw [freqProj_lowerOrder]
        exact h1.add h2
      have hrhs : Tendsto
          (fun n ↦ (‖u₀‖ ^ 2 + ‖ρ₀‖ ^ 2) *
            Real.exp (2 * tameEnergyConst * |∫ s in t₀..t, gn n s|))
          atTop
          (𝓝 ((‖u₀‖ ^ 2 + ‖ρ₀‖ ^ 2) *
            Real.exp (2 * tameEnergyConst * |∫ s in t₀..t, g s|))) :=
        tendsto_const_nhds.mul
          (Real.continuous_exp.continuousAt.tendsto.comp
            (tendsto_const_nhds.mul ((hgn_int_tend t ht).abs)))
      refine le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall fun n ↦ ?_)
      have h1 : ‖freqProj (K : ℝ) 3 3 (z n t).1‖ ^ 2 ≤ ‖(z n t).1‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_freqProj_le _ 3 _) 2
      have h2 : ‖freqProj (K : ℝ) 2 2 (z n t).2‖ ^ 2 ≤ ‖(z n t).2‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_freqProj_le _ 2 _) 2
      exact (add_le_add h1 h2).trans (galerkinFlow_energy_le_tame ht₀ hwidth ht)
    have hK_tend : Tendsto
        (fun K : ℕ ↦ ‖freqProj (K : ℝ) 3 3 (u t)‖ ^ 2 + ‖freqProj (K : ℝ) 2 2 (ρ t)‖ ^ 2)
        atTop (𝓝 (‖u t‖ ^ 2 + ‖ρ t‖ ^ 2)) :=
      ((tendsto_freqProj 3 (u t)).norm.pow 2).add ((tendsto_freqProj 2 (ρ t)).norm.pow 2)
    exact le_of_tendsto hK_tend (Filter.Eventually.of_forall hK_bound)
  -- `H¹ × L²` integral equations via dominated convergence
  have hu_int : ∀ t ∈ Set.Icc a b,
      TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (u t)) =
        TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (u t₀)) +
          ∫ s in t₀..t, TauCeti.Wkp.lowerOrder 1 (dpRhsU (u s) (ρ s)) := by
    intro t ht
    let L₁₃ : RealHk 3 →L[ℝ] RealHk 1 :=
      (TauCeti.Wkp.lowerOrderL 1).comp (TauCeti.Wkp.lowerOrderL 2)
    let fnU : ℕ → ℝ → RealHk 1 := fun n s ↦ TauCeti.Wkp.lowerOrder 1 (dpRhsU (z n s).1 (z n s).2)
    let fU : ℝ → RealHk 1 := fun s ↦ TauCeti.Wkp.lowerOrder 1 (dpRhsU (u s) (ρ s))
    have h_eq_n : ∀ n : ℕ, L₁₃ (z n t).1 =
        freqProj ((n + 1 : ℕ) : ℝ) 1 1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 u₀)) +
          ∫ s in t₀..t, freqProj ((n + 1 : ℕ) : ℝ) 1 1 (fnU n s) := fun n ↦ by
      have hgal := (galerkinFlow_integral_eq (R := ((n + 1 : ℕ) : ℝ)) ht₀ hwidth ht).1
      have hcont_n : ContinuousOn
          (fun s ↦ freqProj ((n + 1 : ℕ) : ℝ) 2 3 (dpRhsU (z n s).1 (z n s).2)) (Set.Icc a b) :=
        (freqProj ((n + 1 : ℕ) : ℝ) 2 3).continuous.comp_continuousOn
          (continuous_dpRhsU.comp_continuousOn (hz_cont n))
      have hint_n : IntervalIntegrable
          (fun s ↦ freqProj ((n + 1 : ℕ) : ℝ) 2 3 (dpRhsU (z n s).1 (z n s).2)) volume t₀ t :=
        (hcont_n.mono (Set.uIcc_subset_Icc ht₀ ht)).intervalIntegrable
      have hL := congrArg L₁₃ hgal
      rw [map_add, ← L₁₃.intervalIntegral_comp_comm hint_n] at hL
      refine hL.trans ?_
      congr 1
      · dsimp only [L₁₃, ContinuousLinearMap.comp_apply]
        rw [TauCeti.Wkp.lowerOrderL_apply, TauCeti.Wkp.lowerOrderL_apply, lowerOrder_freqProj,
          lowerOrder_freqProj, ← freqProj_lowerOrder _ 2 1 u₀, ← freqProj_lowerOrder _ 1 1 _]
      · refine intervalIntegral.integral_congr fun s _ ↦ ?_
        dsimp only [L₁₃, fnU, ContinuousLinearMap.comp_apply]
        rw [TauCeti.Wkp.lowerOrderL_apply, TauCeti.Wkp.lowerOrderL_apply, lowerOrder_freqProj,
          lowerOrder_freqProj, ← freqProj_lowerOrder _ 1 1 _]
    have hlhs : Tendsto (fun n ↦ L₁₃ (z n t).1) atTop
        (𝓝 (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (u t)))) := by
      have h1 := ((TauCeti.Wkp.lowerOrderL 1).continuous.tendsto (u₂ t)).comp (hu₂_pt t ht)
      rw [TauCeti.Wkp.lowerOrderL_apply, ← hu_lo t ht] at h1
      exact h1.congr fun n ↦ by
        dsimp only [L₁₃, ContinuousLinearMap.comp_apply, Function.comp_apply]
        rw [TauCeti.Wkp.lowerOrderL_apply, TauCeti.Wkp.lowerOrderL_apply,
          TauCeti.Wkp.lowerOrderL_apply]
    have hinit : Tendsto
        (fun n : ℕ ↦ freqProj ((n + 1 : ℕ) : ℝ) 1 1
          (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 u₀)))
        atTop (𝓝 (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (u t₀)))) := by
      rw [hu0]
      exact (tendsto_freqProj 1 _).comp (tendsto_add_atTop_nat 1)
    have hint_tend : Tendsto (fun n : ℕ ↦ ∫ s in t₀..t, freqProj ((n + 1 : ℕ) : ℝ) 1 1 (fnU n s))
        atTop (𝓝 (∫ s in t₀..t, fU s)) := by
      refine tendsto_integral_freqProj (M := 400 * B ^ 2) ht₀ ht
        (fun n ↦ ((TauCeti.Wkp.lowerOrderL 1).continuous.comp_continuousOn
          (continuous_dpRhsU.comp_continuousOn (hz_cont n))).congr fun s _ ↦
            (TauCeti.Wkp.lowerOrderL_apply 1 _).symm)
        (fun n s hs ↦ ?_) (fun s hs ↦ ?_)
      · have hlt := norm_galerkinFlow_lt_localRadius (R := ((n + 1 : ℕ) : ℝ)) ht₀ hwidth s hs
        have h1 : ‖(z n s).1‖ ≤ B := (le_max_left _ _).trans hlt.le
        have h2 : ‖(z n s).2‖ ≤ B := (le_max_right _ _).trans hlt.le
        calc ‖fnU n s‖
            ≤ ‖dpRhsU (z n s).1 (z n s).2‖ := TauCeti.Wkp.norm_lowerOrder_le 1 _
          _ ≤ 100 * (‖(z n s).1‖ + ‖(z n s).2‖) ^ 2 := norm_dpRhsU_le _ _
          _ ≤ 100 * (2 * B) ^ 2 := by
              have hsum : ‖(z n s).1‖ + ‖(z n s).2‖ ≤ 2 * B := by linarith
              have hsq := pow_le_pow_left₀ (by positivity) hsum 2
              linarith
          _ = 400 * B ^ 2 := by ring
      · have hc := (continuous_dpRhsULow.tendsto (u₂ s, ρ₁ s)).comp
          ((hu₂_pt s hs).prodMk_nhds (hρ₁_pt s hs))
        have hfU_eq : dpRhsULow (u₂ s) (ρ₁ s) = fU s := by
          dsimp only [fU]
          rw [lowerOrder_dpRhsU_eq_dpRhsULow, hu_lo s hs, hρ_lo s hs]
        rw [hfU_eq] at hc
        exact hc.congr fun n ↦ (lowerOrder_dpRhsU_eq_dpRhsULow _ _).symm
    exact tendsto_nhds_unique hlhs ((hinit.add hint_tend).congr fun n ↦ (h_eq_n n).symm)
  have hρ_int : ∀ t ∈ Set.Icc a b,
      TauCeti.Wkp.lowerOrder 0 (TauCeti.Wkp.lowerOrder 1 (ρ t)) =
        TauCeti.Wkp.lowerOrder 0 (TauCeti.Wkp.lowerOrder 1 (ρ t₀)) +
          ∫ s in t₀..t, TauCeti.Wkp.lowerOrder 0 (dpRhsRho (u s) (ρ s)) := by
    intro t ht
    let L₀₂ : RealHk 2 →L[ℝ] RealHk 0 :=
      (TauCeti.Wkp.lowerOrderL 0).comp (TauCeti.Wkp.lowerOrderL 1)
    let fnρ : ℕ → ℝ → RealHk 0 := fun n s ↦ TauCeti.Wkp.lowerOrder 0 (dpRhsRho (z n s).1 (z n s).2)
    let fρ : ℝ → RealHk 0 := fun s ↦ TauCeti.Wkp.lowerOrder 0 (dpRhsRho (u s) (ρ s))
    have h_eq_n : ∀ n : ℕ, L₀₂ (z n t).2 =
        freqProj ((n + 1 : ℕ) : ℝ) 0 0 (TauCeti.Wkp.lowerOrder 0 (TauCeti.Wkp.lowerOrder 1 ρ₀)) +
          ∫ s in t₀..t, freqProj ((n + 1 : ℕ) : ℝ) 0 0 (fnρ n s) := fun n ↦ by
      have hgal := (galerkinFlow_integral_eq (R := ((n + 1 : ℕ) : ℝ)) ht₀ hwidth ht).2
      have hcont_n : ContinuousOn
          (fun s ↦ freqProj ((n + 1 : ℕ) : ℝ) 1 2 (dpRhsRho (z n s).1 (z n s).2)) (Set.Icc a b) :=
        (freqProj ((n + 1 : ℕ) : ℝ) 1 2).continuous.comp_continuousOn
          (continuous_dpRhsRho.comp_continuousOn (hz_cont n))
      have hint_n : IntervalIntegrable
          (fun s ↦ freqProj ((n + 1 : ℕ) : ℝ) 1 2 (dpRhsRho (z n s).1 (z n s).2)) volume t₀ t :=
        (hcont_n.mono (Set.uIcc_subset_Icc ht₀ ht)).intervalIntegrable
      have hL := congrArg L₀₂ hgal
      rw [map_add, ← L₀₂.intervalIntegral_comp_comm hint_n] at hL
      refine hL.trans ?_
      congr 1
      · dsimp only [L₀₂, ContinuousLinearMap.comp_apply]
        rw [TauCeti.Wkp.lowerOrderL_apply, TauCeti.Wkp.lowerOrderL_apply, lowerOrder_freqProj,
          lowerOrder_freqProj, ← freqProj_lowerOrder _ 1 0 ρ₀, ← freqProj_lowerOrder _ 0 0 _]
      · refine intervalIntegral.integral_congr fun s _ ↦ ?_
        dsimp only [L₀₂, fnρ, ContinuousLinearMap.comp_apply]
        rw [TauCeti.Wkp.lowerOrderL_apply, TauCeti.Wkp.lowerOrderL_apply, lowerOrder_freqProj,
          lowerOrder_freqProj, ← freqProj_lowerOrder _ 0 0 _]
    have hlhs : Tendsto (fun n ↦ L₀₂ (z n t).2) atTop
        (𝓝 (TauCeti.Wkp.lowerOrder 0 (TauCeti.Wkp.lowerOrder 1 (ρ t)))) := by
      have h1 := ((TauCeti.Wkp.lowerOrderL 0).continuous.tendsto (ρ₁ t)).comp (hρ₁_pt t ht)
      rw [TauCeti.Wkp.lowerOrderL_apply, ← hρ_lo t ht] at h1
      exact h1.congr fun n ↦ by
        dsimp only [L₀₂, ContinuousLinearMap.comp_apply, Function.comp_apply]
        rw [TauCeti.Wkp.lowerOrderL_apply, TauCeti.Wkp.lowerOrderL_apply,
          TauCeti.Wkp.lowerOrderL_apply]
    have hinit : Tendsto
        (fun n : ℕ ↦ freqProj ((n + 1 : ℕ) : ℝ) 0 0
          (TauCeti.Wkp.lowerOrder 0 (TauCeti.Wkp.lowerOrder 1 ρ₀)))
        atTop (𝓝 (TauCeti.Wkp.lowerOrder 0 (TauCeti.Wkp.lowerOrder 1 (ρ t₀)))) := by
      rw [hρ0]
      exact (tendsto_freqProj 0 _).comp (tendsto_add_atTop_nat 1)
    have hint_tend : Tendsto (fun n : ℕ ↦ ∫ s in t₀..t, freqProj ((n + 1 : ℕ) : ℝ) 0 0 (fnρ n s))
        atTop (𝓝 (∫ s in t₀..t, fρ s)) := by
      refine tendsto_integral_freqProj (M := 400 * B ^ 2) ht₀ ht
        (fun n ↦ ((TauCeti.Wkp.lowerOrderL 0).continuous.comp_continuousOn
          (continuous_dpRhsRho.comp_continuousOn (hz_cont n))).congr fun s _ ↦
            (TauCeti.Wkp.lowerOrderL_apply 0 _).symm)
        (fun n s hs ↦ ?_) (fun s hs ↦ ?_)
      · have hlt := norm_galerkinFlow_lt_localRadius (R := ((n + 1 : ℕ) : ℝ)) ht₀ hwidth s hs
        have h1 : ‖(z n s).1‖ ≤ B := (le_max_left _ _).trans hlt.le
        have h2 : ‖(z n s).2‖ ≤ B := (le_max_right _ _).trans hlt.le
        calc ‖fnρ n s‖
            ≤ ‖dpRhsRho (z n s).1 (z n s).2‖ := TauCeti.Wkp.norm_lowerOrder_le 0 _
          _ ≤ 100 * (‖(z n s).1‖ + ‖(z n s).2‖) ^ 2 := norm_dpRhsRho_le _ _
          _ ≤ 100 * (2 * B) ^ 2 := by
              have hsum : ‖(z n s).1‖ + ‖(z n s).2‖ ≤ 2 * B := by linarith
              have hsq := pow_le_pow_left₀ (by positivity) hsum 2
              linarith
          _ = 400 * B ^ 2 := by ring
      · have hc := (continuous_dpRhsRhoLow.tendsto (u₂ s, ρ₁ s)).comp
          ((hu₂_pt s hs).prodMk_nhds (hρ₁_pt s hs))
        have hfρ_eq : dpRhsRhoLow (u₂ s) (ρ₁ s) = fρ s := by
          dsimp only [fρ]
          rw [lowerOrder_dpRhsRho_eq_dpRhsRhoLow, hu_lo s hs, hρ_lo s hs]
        rw [hfρ_eq] at hc
        exact hc.congr fun n ↦ (lowerOrder_dpRhsRho_eq_dpRhsRhoLow _ _).symm
    exact tendsto_nhds_unique hlhs ((hinit.add hint_tend).congr fun n ↦ (h_eq_n n).symm)
  -- Strong continuity at `t₀` via weak-to-strong convergence
  have hcont_t0 : ContinuousWithinAt u (Set.Icc a b) t₀ ∧
    ContinuousWithinAt ρ (Set.Icc a b) t₀ := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
    have hg_int_zero : Tendsto (fun t ↦ |∫ s in t₀..t, g s|) (𝓝[Set.Icc a b] t₀) (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ ↦ max M 0 * |t - t₀|) (𝓝[Set.Icc a b] t₀) (𝓝 0) := by
        have hsub : Tendsto (fun t : ℝ ↦ |t - t₀|) (𝓝[Set.Icc a b] t₀) (𝓝 0) := by
          have hc : Continuous (fun t : ℝ ↦ |t - t₀|) :=
            (continuous_id.sub continuous_const).abs
          have ht0 := hc.continuousWithinAt (s := Set.Icc a b) (x := t₀)
          simpa only [ContinuousWithinAt, sub_self, abs_zero] using ht0
        simpa only [mul_zero] using (tendsto_const_nhds (x := max M 0)).mul hsub
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ h0
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (f := g) (C := max M 0)
        fun s hs ↦ (hM s (Set.uIcc_subset_Icc ht₀ ht (Set.uIoc_subset_uIcc hs))).trans
          (le_max_left M 0)
      simpa only [Real.norm_eq_abs] using hle
    have hexp_tend : Tendsto
        (fun t ↦ (‖u₀‖ ^ 2 + ‖ρ₀‖ ^ 2) * Real.exp (2 * tameEnergyConst * |∫ s in t₀..t, g s|))
        (𝓝[Set.Icc a b] t₀) (𝓝 (‖u₀‖ ^ 2 + ‖ρ₀‖ ^ 2)) := by
      have harg : Tendsto (fun t ↦ 2 * tameEnergyConst * |∫ s in t₀..t, g s|)
          (𝓝[Set.Icc a b] t₀) (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_const_nhds (x := 2 * tameEnergyConst)).mul hg_int_zero
      have h1 : Tendsto (fun t ↦ Real.exp (2 * tameEnergyConst * |∫ s in t₀..t, g s|))
          (𝓝[Set.Icc a b] t₀) (𝓝 1) := by
        simpa only [Function.comp_def, Real.exp_zero] using
          Real.continuous_exp.continuousAt.tendsto.comp harg
      simpa only [mul_one] using (tendsto_const_nhds (x := ‖u₀‖ ^ 2 + ‖ρ₀‖ ^ 2)).mul h1
    have hnorm_usc : ∀ ε > 0, ∀ᶠ t in 𝓝[Set.Icc a b] t₀,
        ‖u t‖ ^ 2 + ‖ρ t‖ ^ 2 ≤ ‖u₀‖ ^ 2 + ‖ρ₀‖ ^ 2 + ε := fun ε hε ↦ by
      have hev := (Metric.tendsto_nhds.mp hexp_tend) ε hε
      filter_upwards [self_mem_nhdsWithin, hev] with t ht hdist
      rw [Real.dist_eq] at hdist
      have hlt := (abs_lt.mp hdist).2
      linarith [htame t ht]
    have hlo_u0 : Tendsto (fun t ↦ TauCeti.Wkp.lowerOrder 2 (u t)) (𝓝[Set.Icc a b] t₀)
        (𝓝 (TauCeti.Wkp.lowerOrder 2 u₀)) := by
      rw [← hu0]; exact hu_lo_cont t₀ ht₀
    have hlo_ρ0 : Tendsto (fun t ↦ TauCeti.Wkp.lowerOrder 1 (ρ t)) (𝓝[Set.Icc a b] t₀)
        (𝓝 (TauCeti.Wkp.lowerOrder 1 ρ₀)) := by
      rw [← hρ0]; exact hρ_lo_cont t₀ ht₀
    have hbdd_ev : ∀ᶠ t in 𝓝[Set.Icc a b] t₀, ‖u t‖ ≤ B ∧ ‖ρ t‖ ≤ B := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact ⟨hu_bdd t ht, hρ_bdd t ht⟩
    have hres := tendsto_prod_of_tendsto_lowerOrder_of_sum_norm_sq_le
      hlo_u0 hlo_ρ0 hbdd_ev hnorm_usc
    rw [← hu0, ← hρ0] at hres
    exact hres
  exact ⟨u, ρ, hu0, hρ0, fun t ht ↦ ⟨hu_bdd t ht, hρ_bdd t ht⟩,
    hu_lo_cont, hρ_lo_cont, hcont_t0.1, hcont_t0.2, hu_int, hρ_int, htame⟩

/-! ### 4. Step 3: Global-in-`[a, b]` Strong Continuity and `H² × H¹` Differentiability -/

/-- **Unconditional quantitative local existence with two-sided tame energy bound**:
on any closed interval `[a, b]` around an initial time `t₀ ∈ [a, b]` whose half-width satisfies
`|t - t₀| ≤ localHalfWidth u₀ ρ₀` for all `t ∈ [a, b]`, there exists a strong solution
`(u, ρ) ∈ C([a, b]; H³(ℝ) × H²(ℝ))` with `(u(t₀), ρ(t₀)) = (u₀, ρ₀)`, satisfying the nonlocal
hyperbolic two-component Degasperis–Procesi evolution equations in `H²(ℝ) × H¹(ℝ)` and the
exact two-sided tame exponential `H³(ℝ) × H²(ℝ)` energy bound. -/
theorem exists_solution_on_Icc_with_tame_energy
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b) (u₀ : RealHk 3) (ρ₀ : RealHk 2)
    (hwidth : ∀ t ∈ Set.Icc a b, |t - t₀| ≤ localHalfWidth u₀ ρ₀) :
    ∃ u : ℝ → RealHk 3, ∃ ρ : ℝ → RealHk 2,
      ContinuousOn u (Set.Icc a b) ∧ ContinuousOn ρ (Set.Icc a b) ∧
      u t₀ = u₀ ∧ ρ t₀ = ρ₀ ∧
      (∀ t ∈ Set.Icc a b, HasDerivWithinAt (fun τ ↦ TauCeti.Wkp.lowerOrder 2 (u τ))
        (dpRhsU (u t) (ρ t)) (Set.Icc a b) t) ∧
      (∀ t ∈ Set.Icc a b, HasDerivWithinAt (fun τ ↦ TauCeti.Wkp.lowerOrder 1 (ρ τ))
        (dpRhsRho (u t) (ρ t)) (Set.Icc a b) t) ∧
      (∀ t ∈ Set.Icc a b, ‖u t‖ ^ 2 + ‖ρ t‖ ^ 2 ≤
        (‖u₀‖ ^ 2 + ‖ρ₀‖ ^ 2) * Real.exp (2 * tameEnergyConst *
          |∫ s in t₀..t, (w1InftyNormH3 (u s) + lInftyNormHk (Nat.le_succ 1) (ρ s))|)) := by
  obtain ⟨u, ρ, hu0, hρ0, hbdd, hu_lo_c, hρ_lo_c, _, _, hu_int, hρ_int, htame⟩ :=
    exists_limit_integral_solution_Icc ht₀ u₀ ρ₀ hwidth
  -- Upgrade continuity at every `t_* ∈ [a, b]` by uniqueness against the re-centered limit
  have hfU_low_c : ContinuousOn (fun s ↦ TauCeti.Wkp.lowerOrder 1 (dpRhsU (u s) (ρ s)))
      (Set.Icc a b) :=
    (continuous_dpRhsULow.comp_continuousOn (hu_lo_c.prodMk hρ_lo_c)).congr fun s _ ↦
      lowerOrder_dpRhsU_eq_dpRhsULow (u s) (ρ s)
  have hfρ_low_c : ContinuousOn (fun s ↦ TauCeti.Wkp.lowerOrder 0 (dpRhsRho (u s) (ρ s)))
      (Set.Icc a b) :=
    (continuous_dpRhsRhoLow.comp_continuousOn (hu_lo_c.prodMk hρ_lo_c)).congr fun s _ ↦
      lowerOrder_dpRhsRho_eq_dpRhsRhoLow (u s) (ρ s)
  have hcont_all : ContinuousOn u (Set.Icc a b) ∧ ContinuousOn ρ (Set.Icc a b) := by
    have hpt : ∀ tstar ∈ Set.Icc a b,
        ContinuousWithinAt u (Set.Icc a b) tstar ∧ ContinuousWithinAt ρ (Set.Icc a b) tstar := by
      intro tstar htstar
      set hstar : ℝ := localHalfWidth (u tstar) (ρ tstar)
      have hhstar : 0 < hstar := localHalfWidth_pos (u tstar) (ρ tstar)
      set a' : ℝ := max a (tstar - hstar)
      set b' : ℝ := min b (tstar + hstar)
      have hsub : Set.Icc a' b' ⊆ Set.Icc a b :=
        Set.Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
      have htstar' : tstar ∈ Set.Icc a' b' :=
        ⟨max_le htstar.1 (by linarith), le_min htstar.2 (by linarith)⟩
      have hw' : ∀ t ∈ Set.Icc a' b', |t - tstar| ≤ hstar := fun t ht ↦ by
        rw [abs_le]
        exact ⟨by linarith [(le_max_right a (tstar - hstar)).trans ht.1],
          by linarith [ht.2.trans (min_le_right b (tstar + hstar))]⟩
      obtain ⟨uT, ρT, huT0, hρT0, hbdd', huT_lo_c, hρT_lo_c, huT_ct, hρT_ct,
          huT_int, hρT_int, _⟩ :=
        exists_limit_integral_solution_Icc htstar' (u tstar) (ρ tstar) hw'
      set B' : ℝ := max (localRadius u₀ ρ₀) (localRadius (u tstar) (ρ tstar))
      have hu_int' : ∀ t ∈ Set.Icc a' b',
          TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (u t)) =
            TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (u tstar)) +
              ∫ s in tstar..t, TauCeti.Wkp.lowerOrder 1 (dpRhsU (u s) (ρ s)) := fun t ht ↦ by
        have ht_ab : t ∈ Set.Icc a b := hsub ht
        have hi1 : IntervalIntegrable (fun s ↦ TauCeti.Wkp.lowerOrder 1 (dpRhsU (u s) (ρ s)))
            volume t₀ tstar :=
          (hfU_low_c.mono (Set.uIcc_subset_Icc ht₀ htstar)).intervalIntegrable
        have hi2 : IntervalIntegrable (fun s ↦ TauCeti.Wkp.lowerOrder 1 (dpRhsU (u s) (ρ s)))
            volume tstar t :=
          (hfU_low_c.mono (Set.uIcc_subset_Icc htstar ht_ab)).intervalIntegrable
        rw [hu_int t ht_ab, hu_int tstar htstar, add_assoc,
          intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      have hρ_int' : ∀ t ∈ Set.Icc a' b',
          TauCeti.Wkp.lowerOrder 0 (TauCeti.Wkp.lowerOrder 1 (ρ t)) =
            TauCeti.Wkp.lowerOrder 0 (TauCeti.Wkp.lowerOrder 1 (ρ tstar)) +
              ∫ s in tstar..t, TauCeti.Wkp.lowerOrder 0 (dpRhsRho (u s) (ρ s)) := fun t ht ↦ by
        have ht_ab : t ∈ Set.Icc a b := hsub ht
        have hi1 : IntervalIntegrable (fun s ↦ TauCeti.Wkp.lowerOrder 0 (dpRhsRho (u s) (ρ s)))
            volume t₀ tstar :=
          (hfρ_low_c.mono (Set.uIcc_subset_Icc ht₀ htstar)).intervalIntegrable
        have hi2 : IntervalIntegrable (fun s ↦ TauCeti.Wkp.lowerOrder 0 (dpRhsRho (u s) (ρ s)))
            volume tstar t :=
          (hfρ_low_c.mono (Set.uIcc_subset_Icc htstar ht_ab)).intervalIntegrable
        rw [hρ_int t ht_ab, hρ_int tstar htstar, add_assoc,
          intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      have heq := eqOn_of_integral_solution_Icc (B := B') htstar'
        (fun t ht ↦ (hbdd t (hsub ht)).1.trans (le_max_left _ _))
        (fun t ht ↦ (hbdd' t ht).1.trans (le_max_right _ _))
        (fun t ht ↦ (hbdd t (hsub ht)).2.trans (le_max_left _ _))
        (fun t ht ↦ (hbdd' t ht).2.trans (le_max_right _ _))
        (hu_lo_c.mono hsub) huT_lo_c (hρ_lo_c.mono hsub) hρT_lo_c
        huT0.symm hρT0.symm hu_int' huT_int hρ_int' hρT_int
      have hnhds : Set.Icc a' b' ∈ 𝓝[Set.Icc a b] tstar := by
        have hIcc_eq : Set.Icc a' b' = Set.Icc a b ∩ Set.Icc (tstar - hstar) (tstar + hstar) :=
          (Set.Icc_inter_Icc (a₁ := a) (b₁ := b)
            (a₂ := tstar - hstar) (b₂ := tstar + hstar)).symm
        rw [hIcc_eq]
        exact inter_mem_nhdsWithin (Set.Icc a b) (Icc_mem_nhds (by linarith) (by linarith))
      have hu_ct_sub : ContinuousWithinAt u (Set.Icc a' b') tstar :=
        huT_ct.congr (fun t ht ↦ heq.1 ht) (heq.1 htstar')
      have hρ_ct_sub : ContinuousWithinAt ρ (Set.Icc a' b') tstar :=
        hρT_ct.congr (fun t ht ↦ heq.2 ht) (heq.2 htstar')
      exact ⟨hu_ct_sub.mono_of_mem_nhdsWithin hnhds, hρ_ct_sub.mono_of_mem_nhdsWithin hnhds⟩
    exact ⟨fun t ht ↦ (hpt t ht).1, fun t ht ↦ (hpt t ht).2⟩
  -- Upgrade `H¹ × L²` integral equations to `H² × H¹` integral equations and derivatives
  have hfU_cont : ContinuousOn (fun s ↦ dpRhsU (u s) (ρ s)) (Set.Icc a b) :=
    continuous_dpRhsU.comp_continuousOn (hcont_all.1.prodMk hcont_all.2)
  have hfρ_cont : ContinuousOn (fun s ↦ dpRhsRho (u s) (ρ s)) (Set.Icc a b) :=
    continuous_dpRhsRho.comp_continuousOn (hcont_all.1.prodMk hcont_all.2)
  have hu_int_H2 : ∀ t ∈ Set.Icc a b,
      TauCeti.Wkp.lowerOrder 2 (u t) =
        TauCeti.Wkp.lowerOrder 2 (u t₀) + ∫ s in t₀..t, dpRhsU (u s) (ρ s) := fun t ht ↦ by
    apply lowerOrder_injective 1
    have hint : IntervalIntegrable (fun s ↦ dpRhsU (u s) (ρ s)) volume t₀ t :=
      (hfU_cont.mono (Set.uIcc_subset_Icc ht₀ ht)).intervalIntegrable
    rw [lowerOrder_add, ← TauCeti.Wkp.lowerOrderL_apply 1 (∫ s in t₀..t, dpRhsU (u s) (ρ s)),
      ← (TauCeti.Wkp.lowerOrderL 1).intervalIntegral_comp_comm hint]
    refine (hu_int t ht).trans ?_
    congr 1
    exact intervalIntegral.integral_congr fun s _ ↦ (TauCeti.Wkp.lowerOrderL_apply 1 _).symm
  have hρ_int_H1 : ∀ t ∈ Set.Icc a b,
      TauCeti.Wkp.lowerOrder 1 (ρ t) =
        TauCeti.Wkp.lowerOrder 1 (ρ t₀) + ∫ s in t₀..t, dpRhsRho (u s) (ρ s) := fun t ht ↦ by
    apply lowerOrder_injective 0
    have hint : IntervalIntegrable (fun s ↦ dpRhsRho (u s) (ρ s)) volume t₀ t :=
      (hfρ_cont.mono (Set.uIcc_subset_Icc ht₀ ht)).intervalIntegrable
    rw [lowerOrder_add, ← TauCeti.Wkp.lowerOrderL_apply 0 (∫ s in t₀..t, dpRhsRho (u s) (ρ s)),
      ← (TauCeti.Wkp.lowerOrderL 0).intervalIntegral_comp_comm hint]
    refine (hρ_int t ht).trans ?_
    congr 1
    exact intervalIntegral.integral_congr fun s _ ↦ (TauCeti.Wkp.lowerOrderL_apply 0 _).symm
  have hdu := hasDerivWithinAt_Icc_of_integral_eq ht₀ hfU_cont hu_int_H2
  have hdρ := hasDerivWithinAt_Icc_of_integral_eq ht₀ hfρ_cont hρ_int_H1
  exact ⟨u, ρ, hcont_all.1, hcont_all.2, hu0, hρ0, hdu, hdρ, htame⟩

/-- **Unconditional quantitative local existence on `[0, localHalfWidth u₀ ρ₀]`**:
for every initial datum `(u₀, ρ₀) ∈ H³(ℝ) × H²(ℝ)`, there exists a strong nonlocal hyperbolic
solution `(u, ρ)` satisfying `IsHamiltonianSolutionOn (Set.Icc 0 (localHalfWidth u₀ ρ₀)) u₀ ρ₀ u ρ`
together with the exact one-sided tame exponential `H³(ℝ) × H²(ℝ)` energy bound. -/
theorem exists_hamiltonianSolutionOn_Icc_with_tame_energy (u₀ : RealHk 3) (ρ₀ : RealHk 2) :
    ∃ u : ℝ → RealHk 3, ∃ ρ : ℝ → RealHk 2,
      IsHamiltonianSolutionOn (Set.Icc 0 (localHalfWidth u₀ ρ₀)) u₀ ρ₀ u ρ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) (localHalfWidth u₀ ρ₀),
        ‖u t‖ ^ 2 + ‖ρ t‖ ^ 2 ≤
          (‖u₀‖ ^ 2 + ‖ρ₀‖ ^ 2) * Real.exp (2 * tameEnergyConst *
            ∫ s in (0 : ℝ)..t, (w1InftyNormH3 (u s) + lInftyNormHk (Nat.le_succ 1) (ρ s))) := by
  have ht₀ : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (localHalfWidth u₀ ρ₀) :=
    ⟨le_rfl, (localHalfWidth_pos u₀ ρ₀).le⟩
  have hwidth : ∀ t ∈ Set.Icc (0 : ℝ) (localHalfWidth u₀ ρ₀),
      |t - 0| ≤ localHalfWidth u₀ ρ₀ := fun t ht ↦ by
    rw [sub_zero, abs_of_nonneg ht.1]
    exact ht.2
  obtain ⟨u, ρ, hu_c, hρ_c, hu0, hρ0, hdu, hdρ, htame⟩ :=
    exists_solution_on_Icc_with_tame_energy ht₀ u₀ ρ₀ hwidth
  refine ⟨u, ρ, ⟨hu_c, hρ_c, hu0, hρ0, ?_, ?_⟩, ?_⟩
  · intro t ht
    simpa only [dpRhsU_def] using hdu t ht
  · intro t ht
    simpa only [dpRhsRho_def] using hdρ t ht
  · intro t ht
    have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t,
        (w1InftyNormH3 (u s) + lInftyNormHk (Nat.le_succ 1) (ρ s)) :=
      intervalIntegral.integral_nonneg ht.1 fun s _ ↦
        add_nonneg (w1InftyNormH3_nonneg _) (lInftyNormHk_nonneg _ _)
    simpa only [abs_of_nonneg hint_nn] using htame t ht

end PaperLib.PDE.TwoComponentDP
