/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Decision.Risk.Basic

import PaperLib.Statistics.HighDimensional.MetricFano

/-!
# Tsybakov's Likelihood-Ratio Fano Minimax Lower Bounds

Likelihood-ratio lower bounds for multiple-hypothesis testing and minimax risk estimation
(Tsybakov 2009, Chapter 2, Theorem 2.5), proved under standard Lean axioms: given `M + 1`
hypotheses (`1 ≤ M`) separated by `2 * s` under an extended semimetric `ρ : Θ → Θ → ℝ≥0∞`, if
under `P j.succ` the Radon–Nikodym derivative `(P 0).rnDeriv (P j.succ)` exceeds `M ^ (-λ_j j)`
(`λ_j j < λ < 1`) with probability strictly larger than `pStar`, then every Markov-kernel
estimator incurs worst-case miss probability at least
`((M : ℝ) ^ (1 - λ) / (1 + (M : ℝ) ^ (1 - λ))) * pStar ≥ pStar / 2`.

By using `Measure.withDensity_rnDeriv_le` (`(P j).withDensity ((P 0).rnDeriv (P j)) ≤ P 0`), no
absolute continuity hypothesis `P 0 ≪ P j` is needed. We also establish a σ-finiteness-free
density-ratio Radon–Nikodym formula `rnDeriv_withDensity_div_ae`, `PseudoMetricSpace`
Markov-kernel, deterministic, moment-risk (Markov inequality), squared-distance (`r = 2`),
Bochner-integral (`r = 1`), and `ProbabilityTheory.minimaxRisk` specializations, together with a
nontrivial `M = 2`, `Fin 3` positive sanity example and a `λ > 1` sharpness counterexample on
`Fin 5`.

## Main results

- `PaperLib.ProbabilityTheory.rnDeriv_withDensity_div_ae`: Radon–Nikodym ratio
  `(μ.withDensity f₀).rnDeriv (μ.withDensity f₁) =ᵐ[μ.withDensity f₁] fun x ↦ f₀ x / f₁ x`
  without `SigmaFinite μ`.
- `PaperLib.ProbabilityTheory.tsybakov_likelihoodRatio_miss_ge_emetric_sharp`,
  `PaperLib.ProbabilityTheory.tsybakov_likelihoodRatio_miss_ge_emetric`: extended-semimetric
  Markov-kernel miss-probability lower bounds (`M^(1 - λ) / (1 + M^(1 - λ)) * pStar` and
  `pStar / 2`).
- `PaperLib.ProbabilityTheory.tsybakov_likelihoodRatio_miss_ge_sharp`,
  `PaperLib.ProbabilityTheory.tsybakov_likelihoodRatio_miss_ge`,
  `PaperLib.ProbabilityTheory.tsybakov_likelihoodRatio_det_miss_ge_sharp`,
  `PaperLib.ProbabilityTheory.tsybakov_likelihoodRatio_det_miss_ge`: `PseudoMetricSpace`
  randomized Markov-kernel and deterministic miss-probability bounds.
- `PaperLib.ProbabilityTheory.tsybakov_likelihoodRatio_det_moment_ge`,
  `PaperLib.ProbabilityTheory.tsybakov_likelihoodRatio_det_moment_risk_ge`,
  `PaperLib.ProbabilityTheory.tsybakov_likelihoodRatio_det_sq_erisk_ge`,
  `PaperLib.ProbabilityTheory.tsybakov_likelihoodRatio_det_sq_risk_ge`,
  `PaperLib.ProbabilityTheory.tsybakov_likelihoodRatio_det_risk_ge`: Markov-inequality moment,
  squared distance (`r = 2`), and Bochner-integral (`r = 1`) deterministic risk bounds.
- `PaperLib.ProbabilityTheory.tsybakov_likelihoodRatio_kernel_moment_ge`,
  `PaperLib.ProbabilityTheory.tsybakov_likelihoodRatio_minimaxRisk_ge_of_param`,
  `PaperLib.ProbabilityTheory.tsybakov_likelihoodRatio_minimaxRisk_ge`,
  `PaperLib.ProbabilityTheory.tsybakov_likelihoodRatio_minimaxRisk_miss_ge`:
  `ProbabilityTheory.minimaxRisk` lower bounds.
- `PaperLib.ProbabilityTheory.tsybakov_likelihoodRatio_sharpness_lambda_gt_one`: `λ > 1`
  sharpness counterexample on `Fin 5`.

## References

- A. B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer, New York (2009),
  Chapter 2, Theorem 2.5, doi:10.1007/b13794.
- M. J. Wainwright, *High-Dimensional Statistics*, Cambridge University Press (2019),
  doi:10.1017/9781108627771.
- P. Massart and J. Picard, *Concentration Inequalities and Model Selection*, Springer, Berlin
  (2007), doi:10.1007/978-3-540-48503-2.
* Reihaneh Malekian, Hao Xing, Arian Maleki, *Is speckle noise more challenging to mitigate than
  additive noise?*, arXiv:2409.16585 (2025) (source licensed under CC BY 4.0).

## Tags

Fano inequality, likelihood ratio, minimax risk, Radon-Nikodym derivative, Tsybakov
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. Radon–Nikodym ratio of densities without σ-finiteness -/

section RadonNikodymRatio

/-- For two measures `μ.withDensity f₀` and `μ.withDensity f₁` sharing a common reference measure
`μ`, if `f₀` and `f₁` are measurable with `0 < f₁ x < ⊤` everywhere and `μ.withDensity f₀` is a
finite measure, then `(μ.withDensity f₀).rnDeriv (μ.withDensity f₁)` agrees
`(μ.withDensity f₁)`-almost everywhere with `fun x ↦ f₀ x / f₁ x`, without assuming `SigmaFinite μ`
or `SigmaFinite (μ.withDensity f₁)`. -/
theorem rnDeriv_withDensity_div_ae {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f₀ f₁ : X → ℝ≥0∞} (hf₀ : Measurable f₀) (hf₁ : Measurable f₁)
    (hf₁_top : ∀ x, f₁ x < ⊤) (hf₁_pos : ∀ x, 0 < f₁ x)
    [IsFiniteMeasure (μ.withDensity f₀)] :
    ((μ.withDensity f₀).rnDeriv (μ.withDensity f₁)) =ᵐ[μ.withDensity f₁]
      fun x ↦ f₀ x / f₁ x := by
  let g : X → ℝ≥0∞ := fun x ↦ f₀ x / f₁ x
  have hg : Measurable g := hf₀.div hf₁
  have hmul_eq : f₁ * g = f₀ := by
    ext x
    simp only [Pi.mul_apply, g, div_eq_mul_inv]
    rw [mul_left_comm, ENNReal.mul_inv_cancel (hf₁_pos x).ne' (hf₁_top x).ne, mul_one]
  have hwd : (μ.withDensity f₁).withDensity g = μ.withDensity f₀ := by
    rw [← withDensity_mul μ hf₁ hg, hmul_eq]
  have hwd_rn :
      (μ.withDensity f₁).withDensity g =
        (μ.withDensity f₁).withDensity ((μ.withDensity f₀).rnDeriv (μ.withDensity f₁)) :=
    Measure.eq_withDensity_rnDeriv hg Measure.MutuallySingular.zero_left (by rw [zero_add, hwd])
  have hlint_ne_top : ∫⁻ x, g x ∂(μ.withDensity f₁) ≠ ⊤ := by
    rw [← setLIntegral_univ, ← withDensity_apply g .univ, hwd]
    exact measure_ne_top (μ.withDensity f₀) Set.univ
  exact ((withDensity_eq_iff hg.aemeasurable (Measure.measurable_rnDeriv _ _).aemeasurable
    hlint_ne_top).1 hwd_rn).symm

end RadonNikodymRatio

/-! ### 2. Tsybakov's likelihood-ratio Fano inequality for extended semimetrics -/

section ExtendedSemimetric

private lemma half_le_rpow_div_one_add {M : ℕ} (hM : 1 ≤ M) {lam : ℝ} (hlam : lam ≤ 1) :
    (1 / 2 : ℝ) ≤ (M : ℝ) ^ (1 - lam) / (1 + (M : ℝ) ^ (1 - lam)) := by
  have hM_one : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hu : 1 ≤ (M : ℝ) ^ (1 - lam) := Real.one_le_rpow hM_one (sub_nonneg.2 hlam)
  rw [div_le_div_iff₀ zero_lt_two (by positivity)]
  linarith

private lemma half_mul_le_of_sharp {M : ℕ} (hM : 1 ≤ M) {lam pStar B : ℝ}
    (hlam : lam < 1)
    (hsharp : (M : ℝ) ^ (1 - lam) / (1 + (M : ℝ) ^ (1 - lam)) * pStar ≤ B)
    (hB_nn : 0 ≤ B) :
    pStar / 2 ≤ B := by
  rcases le_or_gt 0 pStar with hp | hp
  · have hhalf := mul_le_mul_of_nonneg_right (half_le_rpow_div_one_add hM hlam.le) hp
    linarith
  · linarith

private lemma sum_bind_ball_le_compl_zero {Θ : Type*} [MeasurableSpace Θ] {M : ℕ}
    (μ : Measure Θ) {B : Fin (M + 1) → Set Θ}
    (hB_meas : ∀ j : Fin (M + 1), MeasurableSet (B j))
    (hB_disj : (Set.univ : Set (Fin (M + 1))).PairwiseDisjoint B) :
    ∑ j : Fin M, μ (B j.succ) ≤ μ (B 0)ᶜ := by
  have hdisj_succ :
      ((Finset.univ : Finset (Fin M)) : Set (Fin M)).PairwiseDisjoint fun j ↦ B j.succ :=
    fun j _ k _ hne ↦ hB_disj (mem_univ _) (mem_univ _) (fun h ↦ hne (Fin.succ_inj.1 h))
  have hsub_compl : (⋃ j ∈ (Finset.univ : Finset (Fin M)), B j.succ) ⊆ (B 0)ᶜ := by
    intro y hy
    simp only [Finset.mem_univ, iUnion_true, mem_iUnion] at hy
    obtain ⟨j, hj⟩ := hy
    have h0j : Disjoint (B 0) (B j.succ) :=
      hB_disj (mem_univ _) (mem_univ _) (Fin.succ_ne_zero j).symm
    exact fun hy0 ↦ (Set.disjoint_left.1 h0j) hy0 hj
  calc
    ∑ j : Fin M, μ (B j.succ)
        = μ (⋃ j ∈ (Finset.univ : Finset (Fin M)), B j.succ) :=
          (measure_biUnion_finset hdisj_succ fun j _ ↦ hB_meas j.succ).symm
    _ ≤ μ (B 0)ᶜ := measure_mono hsub_compl

private lemma tau_mul_pStar_sub_le_bind_ball {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    (P₀ Pj : Measure X) [IsProbabilityMeasure P₀] [IsProbabilityMeasure Pj]
    (κ : Kernel X Θ) [IsMarkovKernel κ]
    {A : Set Θ} (hA : MeasurableSet A) {E : Set X} (hE : MeasurableSet E)
    {τ thr pStar pMax : ℝ} (hτ_pos : 0 < τ) (hτ_le : τ ≤ thr)
    (hE_eq : E = {x : X | ENNReal.ofReal thr < P₀.rnDeriv Pj x})
    (hpStar : pStar ≤ Pj.real E) (hmiss : (κ ∘ₘ Pj).real Aᶜ ≤ pMax) :
    τ * (pStar - pMax) ≤ (κ ∘ₘ P₀).real A := by
  let I₁ : ℝ≥0∞ := ∫⁻ x in E, κ x A ∂Pj
  let I₂ : ℝ≥0∞ := ∫⁻ x in Eᶜ, κ x A ∂Pj
  have hI_sum : I₁ + I₂ = (κ ∘ₘ Pj) A := by
    rw [Measure.bind_apply hA κ.measurable.aemeasurable]
    exact lintegral_add_compl (fun x ↦ κ x A) hE
  have hI₁_ne_top : I₁ ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_ne_top (κ ∘ₘ Pj) A) (le_self_add.trans_eq hI_sum)
  have hI₂_ne_top : I₂ ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_ne_top (κ ∘ₘ Pj) A) (le_add_self.trans_eq hI_sum)
  have hI₂_le : I₂ ≤ Pj Eᶜ := by
    calc
      I₂ ≤ ∫⁻ _x in Eᶜ, (1 : ℝ≥0∞) ∂Pj :=
        setLIntegral_mono' hE.compl fun x _ ↦
          (measure_mono (subset_univ A)).trans_eq measure_univ
      _ = Pj Eᶜ := by simp
  have hI₂_real_le : I₂.toReal ≤ 1 - Pj.real E := by
    have h := ENNReal.toReal_mono (measure_ne_top Pj Eᶜ) hI₂_le
    rwa [← measureReal_def, measureReal_compl hE, probReal_univ] at h
  have hsum_real : I₁.toReal + I₂.toReal = 1 - (κ ∘ₘ Pj).real Aᶜ := by
    have hcompl := measureReal_compl (μ := κ ∘ₘ Pj) hA
    rw [probReal_univ] at hcompl
    rw [← ENNReal.toReal_add hI₁_ne_top hI₂_ne_top, hI_sum, ← measureReal_def]
    linarith
  have hI₁_real_ge : pStar - pMax ≤ I₁.toReal := by linarith
  have hP0_ge : ENNReal.ofReal τ * I₁ ≤ (κ ∘ₘ P₀) A := by
    rw [Measure.bind_apply hA κ.measurable.aemeasurable]
    calc
      ENNReal.ofReal τ * I₁
          = ∫⁻ x in E, ENNReal.ofReal τ * κ x A ∂Pj :=
            (lintegral_const_mul _ (Kernel.measurable_coe κ hA)).symm
      _ ≤ ∫⁻ x in E, P₀.rnDeriv Pj x * κ x A ∂Pj := by
          refine setLIntegral_mono_ae' hE (ae_of_all _ fun x hx ↦ ?_)
          rw [hE_eq] at hx
          have hlt : ENNReal.ofReal τ < P₀.rnDeriv Pj x :=
            (ENNReal.ofReal_le_ofReal hτ_le).trans_lt hx
          exact mul_le_mul_of_nonneg_right hlt.le zero_le
      _ ≤ ∫⁻ x, P₀.rnDeriv Pj x * κ x A ∂Pj := setLIntegral_le_lintegral E _
      _ = ∫⁻ x, κ x A ∂(Pj.withDensity (P₀.rnDeriv Pj)) :=
          (lintegral_withDensity_eq_lintegral_mul _ (Measure.measurable_rnDeriv _ _)
            (Kernel.measurable_coe κ hA)).symm
      _ ≤ ∫⁻ x, κ x A ∂P₀ :=
          lintegral_mono' (Measure.withDensity_rnDeriv_le P₀ Pj) le_rfl
  have hP0_real_ge : τ * I₁.toReal ≤ (κ ∘ₘ P₀).real A := by
    have h := ENNReal.toReal_mono (measure_ne_top (κ ∘ₘ P₀) A) hP0_ge
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hτ_pos.le] at h
  exact (mul_le_mul_of_nonneg_left hI₁_real_ge hτ_pos.le).trans hP0_real_ge

/-- **Tsybakov's likelihood-ratio Fano inequality (extended semimetric, sharp ratio form)**:
for `1 ≤ M`, an extended semimetric `ρ : Θ → Θ → ℝ≥0∞` (`hsymm`, `htri`), `M + 1` probability
measures `P : Fin (M + 1) → Measure X`, hypotheses `θ : Fin (M + 1) → Θ` with `y ↦ ρ (θ j) y`
measurable and `ENNReal.ofReal (2 * s) ≤ ρ (θ j) (θ k)` (`j ≠ k`), exponents `lamj j ≤ lam`, and
`pStar ≤ (P j.succ).real {x | ENNReal.ofReal ((M : ℝ) ^ (-lamj j)) < (P 0).rnDeriv (P j.succ) x}`,
every Markov kernel `κ : Kernel X Θ` satisfies
`((M : ℝ) ^ (1 - lam) / (1 + (M : ℝ) ^ (1 - lam))) * pStar ≤`
`⨆ j, (κ ∘ₘ P j).real {y | ENNReal.ofReal s ≤ ρ (θ j) y}`, without assuming `P 0 ≪ P j.succ`,
`0 ≤ s`, or `lam < 1`. -/
theorem tsybakov_likelihoodRatio_miss_ge_emetric_sharp {X Θ : Type*}
    [MeasurableSpace X] [MeasurableSpace Θ] {M : ℕ} (hM : 1 ≤ M)
    {ρ : Θ → Θ → ℝ≥0∞} (hsymm : ∀ x y, ρ x y = ρ y x)
    (htri : ∀ x y z, ρ x z ≤ ρ x y + ρ y z)
    {P : Fin (M + 1) → Measure X} [∀ j, IsProbabilityMeasure (P j)]
    {θ : Fin (M + 1) → Θ} (hmeas : ∀ j : Fin (M + 1), Measurable fun y ↦ ρ (θ j) y)
    {s : ℝ}
    (hsep : ∀ j k : Fin (M + 1), j ≠ k → ENNReal.ofReal (2 * s) ≤ ρ (θ j) (θ k))
    {lam : ℝ} {lamj : Fin M → ℝ} (hlamj : ∀ j : Fin M, lamj j ≤ lam)
    {pStar : ℝ}
    (hpStar : ∀ j : Fin M, pStar ≤
      (P j.succ).real {x | ENNReal.ofReal ((M : ℝ) ^ (-lamj j)) < (P 0).rnDeriv (P j.succ) x})
    (κ : Kernel X Θ) [IsMarkovKernel κ] :
    (M : ℝ) ^ (1 - lam) / (1 + (M : ℝ) ^ (1 - lam)) * pStar ≤
      ⨆ j : Fin (M + 1), (κ ∘ₘ P j).real {y : Θ | ENNReal.ofReal s ≤ ρ (θ j) y} := by
  -- Step 1: Set up disjoint half-radius balls `B j` and likelihood-ratio events `E j`.
  let B : Fin (M + 1) → Set Θ := fun j ↦ {y : Θ | ρ (θ j) y < ENNReal.ofReal s}
  let E : Fin M → Set X := fun j ↦
    {x : X | ENNReal.ofReal ((M : ℝ) ^ (-lamj j)) < (P 0).rnDeriv (P j.succ) x}
  have hB_meas : ∀ j : Fin (M + 1), MeasurableSet (B j) :=
    fun j ↦ measurableSet_lt (hmeas j) measurable_const
  have hB_compl : ∀ j : Fin (M + 1), (B j)ᶜ = {y : Θ | ENNReal.ofReal s ≤ ρ (θ j) y} := by
    intro j; ext y; simp only [mem_compl_iff, mem_ofPred_eq, B, not_lt]
  have hE_meas : ∀ j : Fin M, MeasurableSet (E j) :=
    fun j ↦ measurableSet_lt measurable_const (Measure.measurable_rnDeriv (P 0) (P j.succ))
  have hB_disj : (Set.univ : Set (Fin (M + 1))).PairwiseDisjoint B := by
    simpa only [B, mul_div_cancel_left₀ s two_ne_zero] using
      pairwiseDisjoint_openBall_of_symm_triangle hsymm htri (I := Set.univ) (θ := θ)
        (fun j _ k _ hne ↦ hsep j k hne)
  -- Step 2: Compare `pMax` with each alternative ball measure under `κ ∘ₘ P 0`.
  let miss : Fin (M + 1) → ℝ := fun j ↦ (κ ∘ₘ P j).real {y : Θ | ENNReal.ofReal s ≤ ρ (θ j) y}
  let pMax : ℝ := ⨆ j : Fin (M + 1), miss j
  have hbdd : BddAbove (Set.range miss) := Set.Finite.bddAbove (Set.finite_range miss)
  have hmiss_le : ∀ j : Fin (M + 1), miss j ≤ pMax := fun j ↦ le_ciSup hbdd j
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hM_one : (1 : ℝ) ≤ M := by exact_mod_cast hM
  let τ : ℝ := (M : ℝ) ^ (-lam)
  have hτ_pos : 0 < τ := Real.rpow_pos_of_pos hM_pos (-lam)
  have hτ_le : ∀ j : Fin M, τ ≤ (M : ℝ) ^ (-lamj j) :=
    fun j ↦ Real.rpow_le_rpow_of_exponent_le hM_one (neg_le_neg (hlamj j))
  have hterm : ∀ j : Fin M, τ * (pStar - pMax) ≤ (κ ∘ₘ P 0).real (B j.succ) := fun j ↦
    tau_mul_pStar_sub_le_bind_ball (P 0) (P j.succ) κ (hB_meas j.succ) (hE_meas j) hτ_pos
      (hτ_le j) rfl (hpStar j) (by simpa only [miss, hB_compl j.succ] using hmiss_le j.succ)
  -- Step 3: Sum over `j : Fin M` and rearrange to obtain the sharp prefactor.
  have hsum_P0_le : ∑ j : Fin M, (κ ∘ₘ P 0) (B j.succ) ≤ (κ ∘ₘ P 0) (B 0)ᶜ :=
    sum_bind_ball_le_compl_zero (κ ∘ₘ P 0) hB_meas hB_disj
  have hpMax_ge_sum : ∑ j : Fin M, (κ ∘ₘ P 0).real (B j.succ) ≤ pMax := by
    have htoReal : ∑ j : Fin M, (κ ∘ₘ P 0).real (B j.succ) ≤ (κ ∘ₘ P 0).real (B 0)ᶜ := by
      simp only [measureReal_def]
      rw [← ENNReal.toReal_sum fun j _ ↦ measure_ne_top (κ ∘ₘ P 0) (B j.succ)]
      exact ENNReal.toReal_mono (measure_ne_top (κ ∘ₘ P 0) (B 0)ᶜ) hsum_P0_le
    refine htoReal.trans ?_
    simpa only [miss, hB_compl 0] using hmiss_le 0
  have hsum_terms : (M : ℝ) * τ * (pStar - pMax) ≤ pMax := by
    calc
      (M : ℝ) * τ * (pStar - pMax)
          = ∑ _j : Fin M, τ * (pStar - pMax) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
      _ ≤ ∑ j : Fin M, (κ ∘ₘ P 0).real (B j.succ) := Finset.sum_le_sum fun j _ ↦ hterm j
      _ ≤ pMax := hpMax_ge_sum
  have hMτ : (M : ℝ) * τ = (M : ℝ) ^ (1 - lam) := by
    dsimp only [τ]
    nth_rw 1 [← Real.rpow_one (M : ℝ)]
    rw [← Real.rpow_add hM_pos, sub_eq_add_neg]
  rw [hMτ] at hsum_terms
  have hden_pos : 0 < 1 + (M : ℝ) ^ (1 - lam) := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
  linarith

/-- **Tsybakov's likelihood-ratio Fano inequality (extended semimetric form)**: under the
hypotheses of `tsybakov_likelihoodRatio_miss_ge_emetric_sharp` with `lam < 1`, `∀ j, lamj j < lam`,
and `∀ j, pStar < (P j.succ).real {x | ENNReal.ofReal ((M : ℝ) ^ (-lamj j)) <`
`(P 0).rnDeriv (P j.succ) x}`, every Markov kernel `κ : Kernel X Θ` satisfies
`pStar / 2 ≤ ⨆ j : Fin (M + 1), (κ ∘ₘ P j).real {y : Θ | ENNReal.ofReal s ≤ ρ (θ j) y}`. -/
theorem tsybakov_likelihoodRatio_miss_ge_emetric {X Θ : Type*}
    [MeasurableSpace X] [MeasurableSpace Θ] {M : ℕ} (hM : 1 ≤ M)
    {ρ : Θ → Θ → ℝ≥0∞} (hsymm : ∀ x y, ρ x y = ρ y x)
    (htri : ∀ x y z, ρ x z ≤ ρ x y + ρ y z)
    {P : Fin (M + 1) → Measure X} [∀ j, IsProbabilityMeasure (P j)]
    {θ : Fin (M + 1) → Θ} (hmeas : ∀ j : Fin (M + 1), Measurable fun y ↦ ρ (θ j) y)
    {s : ℝ}
    (hsep : ∀ j k : Fin (M + 1), j ≠ k → ENNReal.ofReal (2 * s) ≤ ρ (θ j) (θ k))
    {lam : ℝ} (hlam : lam < 1) {lamj : Fin M → ℝ} (hlamj : ∀ j : Fin M, lamj j < lam)
    {pStar : ℝ}
    (hpStar : ∀ j : Fin M, pStar <
      (P j.succ).real {x | ENNReal.ofReal ((M : ℝ) ^ (-lamj j)) < (P 0).rnDeriv (P j.succ) x})
    (κ : Kernel X Θ) [IsMarkovKernel κ] :
    pStar / 2 ≤
      ⨆ j : Fin (M + 1), (κ ∘ₘ P j).real {y : Θ | ENNReal.ofReal s ≤ ρ (θ j) y} := by
  have hsharp := tsybakov_likelihoodRatio_miss_ge_emetric_sharp hM hsymm htri hmeas hsep
    (fun j ↦ (hlamj j).le) (fun j ↦ (hpStar j).le) κ
  have hbdd : BddAbove (Set.range fun j : Fin (M + 1) ↦
      (κ ∘ₘ P j).real {y : Θ | ENNReal.ofReal s ≤ ρ (θ j) y}) :=
    Set.Finite.bddAbove (Set.finite_range _)
  exact half_mul_le_of_sharp hM hlam hsharp (measureReal_nonneg.trans (le_ciSup hbdd 0))

end ExtendedSemimetric

/-! ### 3. `PseudoMetricSpace` specializations, moment risks, and `minimaxRisk` -/

section PseudoMetric

private lemma ofReal_dist_symm {Θ : Type*} [PseudoMetricSpace Θ] (x y : Θ) :
    ENNReal.ofReal (dist x y) = ENNReal.ofReal (dist y x) := by rw [dist_comm]

private lemma ofReal_dist_tri {Θ : Type*} [PseudoMetricSpace Θ] (x y z : Θ) :
    ENNReal.ofReal (dist x z) ≤ ENNReal.ofReal (dist x y) + ENNReal.ofReal (dist y z) := by
  rw [← ENNReal.ofReal_add dist_nonneg dist_nonneg]
  exact ENNReal.ofReal_le_ofReal (dist_triangle x y z)

private lemma lintegral_ofReal_rpow_ge_of_miss_ge {α : Type*} [MeasurableSpace α] {M : ℕ}
    {Q : Fin (M + 1) → Measure α} [∀ j, IsFiniteMeasure (Q j)]
    {g : Fin (M + 1) → α → ℝ} (hmeas : ∀ j, Measurable (g j))
    {s r pStar : ℝ} (hs : 0 ≤ s) (hr : 0 < r)
    (hmiss : pStar / 2 ≤ ⨆ j : Fin (M + 1), (Q j).real {x : α | s ≤ g j x}) :
    ENNReal.ofReal (pStar / 2 * s ^ r) ≤
      ⨆ j : Fin (M + 1), ∫⁻ x, ENNReal.ofReal (g j x ^ r) ∂(Q j) := by
  obtain ⟨j₀, hj₀⟩ := exists_eq_ciSup_of_finite (f := fun j : Fin (M + 1) ↦
    (Q j).real {x : α | s ≤ g j x})
  rw [← hj₀] at hmiss
  let A : Set α := {x : α | s ≤ g j₀ x}
  have hA : MeasurableSet A := measurableSet_le measurable_const (hmeas j₀)
  have hsr : 0 ≤ s ^ r := Real.rpow_nonneg hs r
  have hmul : pStar / 2 * s ^ r ≤ s ^ r * (Q j₀).real A := by
    have := mul_le_mul_of_nonneg_right hmiss hsr; linarith
  refine (ENNReal.ofReal_le_ofReal hmul).trans ?_
  rw [ENNReal.ofReal_mul hsr, ofReal_measureReal (measure_ne_top (Q j₀) A),
    ← lintegral_indicator_const hA]
  refine (lintegral_mono fun x ↦ ?_).trans
    (le_iSup (fun j ↦ ∫⁻ x, ENNReal.ofReal (g j x ^ r) ∂(Q j)) j₀)
  by_cases hx : x ∈ A
  · simp only [Set.indicator_of_mem hx]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hs hx hr.le)
  · simp only [Set.indicator_of_notMem hx, zero_le]

private lemma real_moment_risk_le_of_erisk_le {X Θ : Type*} [MeasurableSpace X]
    [PseudoMetricSpace Θ] {M : ℕ} {P : Fin (M + 1) → Measure X} {θ : Fin (M + 1) → Θ}
    {νHat : X → Θ} {r : ℝ}
    (hint : ∀ j : Fin (M + 1), Integrable (fun x ↦ dist (νHat x) (θ j) ^ r) (P j))
    {B : ℝ}
    (hbound : ENNReal.ofReal B ≤
      ⨆ j : Fin (M + 1), ∫⁻ x, ENNReal.ofReal (dist (νHat x) (θ j) ^ r) ∂(P j)) :
    B ≤ ⨆ j : Fin (M + 1), ∫ x, dist (νHat x) (θ j) ^ r ∂(P j) := by
  let f : Fin (M + 1) → ℝ := fun j ↦ ∫ x, dist (νHat x) (θ j) ^ r ∂(P j)
  have hbdd : BddAbove (Set.range f) := Set.Finite.bddAbove (Set.finite_range f)
  have hsup_nn : 0 ≤ ⨆ j : Fin (M + 1), f j :=
    (integral_nonneg fun _ ↦ Real.rpow_nonneg dist_nonneg r).trans (le_ciSup hbdd 0)
  refine (ENNReal.ofReal_le_ofReal_iff hsup_nn).1 (hbound.trans (iSup_le fun j ↦ ?_))
  rw [← ofReal_integral_eq_lintegral_ofReal (hint j)
    (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg dist_nonneg r)]
  exact ENNReal.ofReal_le_ofReal (le_ciSup hbdd j)

/-- **Tsybakov's likelihood-ratio Fano inequality (`PseudoMetricSpace`, sharp Markov-kernel miss
form)**: specializes `tsybakov_likelihoodRatio_miss_ge_emetric_sharp` to `dist` on a
`PseudoMetricSpace Θ`. -/
theorem tsybakov_likelihoodRatio_miss_ge_sharp {X Θ : Type*}
    [MeasurableSpace X] [MeasurableSpace Θ] [PseudoMetricSpace Θ] {M : ℕ} (hM : 1 ≤ M)
    {P : Fin (M + 1) → Measure X} [∀ j, IsProbabilityMeasure (P j)]
    {θ : Fin (M + 1) → Θ} (hmeas : ∀ j : Fin (M + 1), Measurable fun y ↦ dist y (θ j))
    {s : ℝ}
    (hsep : ∀ j k : Fin (M + 1), j ≠ k → 2 * s ≤ dist (θ j) (θ k))
    {lam : ℝ} {lamj : Fin M → ℝ} (hlamj : ∀ j : Fin M, lamj j ≤ lam)
    {pStar : ℝ}
    (hpStar : ∀ j : Fin M, pStar ≤
      (P j.succ).real {x | ENNReal.ofReal ((M : ℝ) ^ (-lamj j)) < (P 0).rnDeriv (P j.succ) x})
    (κ : Kernel X Θ) [IsMarkovKernel κ] :
    (M : ℝ) ^ (1 - lam) / (1 + (M : ℝ) ^ (1 - lam)) * pStar ≤
      ⨆ j : Fin (M + 1), (κ ∘ₘ P j).real {y : Θ | s ≤ dist y (θ j)} := by
  have hmeas' : ∀ j : Fin (M + 1), Measurable fun y ↦ ENNReal.ofReal (dist (θ j) y) := fun j ↦ by
    simpa only [dist_comm] using (hmeas j).ennreal_ofReal
  have h := tsybakov_likelihoodRatio_miss_ge_emetric_sharp hM ofReal_dist_symm ofReal_dist_tri
    hmeas' (fun j k hne ↦ ENNReal.ofReal_le_ofReal (hsep j k hne)) hlamj hpStar κ
  refine h.trans_eq (iSup_congr fun j ↦ ?_)
  congr 1; ext y
  simp only [mem_ofPred_eq, dist_comm (θ j) y, ENNReal.ofReal_le_ofReal_iff dist_nonneg]

/-- **Tsybakov's likelihood-ratio Fano inequality (`PseudoMetricSpace`, Markov-kernel miss form)**:
under the hypotheses of `tsybakov_likelihoodRatio_miss_ge_sharp` with `lam < 1`, `lamj j < lam`, and
`pStar < (P j.succ).real {x | ENNReal.ofReal ((M : ℝ) ^ (-lamj j)) < (P 0).rnDeriv (P j.succ) x}`,
every Markov kernel `κ : Kernel X Θ` satisfies
`pStar / 2 ≤ ⨆ j : Fin (M + 1), (κ ∘ₘ P j).real {y : Θ | s ≤ dist y (θ j)}`. -/
theorem tsybakov_likelihoodRatio_miss_ge {X Θ : Type*}
    [MeasurableSpace X] [MeasurableSpace Θ] [PseudoMetricSpace Θ] {M : ℕ} (hM : 1 ≤ M)
    {P : Fin (M + 1) → Measure X} [∀ j, IsProbabilityMeasure (P j)]
    {θ : Fin (M + 1) → Θ} (hmeas : ∀ j : Fin (M + 1), Measurable fun y ↦ dist y (θ j))
    {s : ℝ}
    (hsep : ∀ j k : Fin (M + 1), j ≠ k → 2 * s ≤ dist (θ j) (θ k))
    {lam : ℝ} (hlam : lam < 1) {lamj : Fin M → ℝ} (hlamj : ∀ j : Fin M, lamj j < lam)
    {pStar : ℝ}
    (hpStar : ∀ j : Fin M, pStar <
      (P j.succ).real {x | ENNReal.ofReal ((M : ℝ) ^ (-lamj j)) < (P 0).rnDeriv (P j.succ) x})
    (κ : Kernel X Θ) [IsMarkovKernel κ] :
    pStar / 2 ≤ ⨆ j : Fin (M + 1), (κ ∘ₘ P j).real {y : Θ | s ≤ dist y (θ j)} := by
  have hmeas' : ∀ j : Fin (M + 1), Measurable fun y ↦ ENNReal.ofReal (dist (θ j) y) := fun j ↦ by
    simpa only [dist_comm] using (hmeas j).ennreal_ofReal
  have h := tsybakov_likelihoodRatio_miss_ge_emetric hM ofReal_dist_symm ofReal_dist_tri
    hmeas' (fun j k hne ↦ ENNReal.ofReal_le_ofReal (hsep j k hne)) hlam hlamj hpStar κ
  refine h.trans_eq (iSup_congr fun j ↦ ?_)
  congr 1; ext y
  simp only [mem_ofPred_eq, dist_comm (θ j) y, ENNReal.ofReal_le_ofReal_iff dist_nonneg]

/-- **Tsybakov's likelihood-ratio Fano inequality (deterministic sharp form on
`PseudoMetricSpace`)**: requires no `[MeasurableSpace Θ]` instance, only measurability of
`x ↦ dist (νHat x) (θ j)` for each `j : Fin (M + 1)`. -/
theorem tsybakov_likelihoodRatio_det_miss_ge_sharp {X Θ : Type*}
    [MeasurableSpace X] [PseudoMetricSpace Θ] {M : ℕ} (hM : 1 ≤ M)
    {P : Fin (M + 1) → Measure X} [∀ j, IsProbabilityMeasure (P j)]
    {θ : Fin (M + 1) → Θ} {s : ℝ}
    (hsep : ∀ j k : Fin (M + 1), j ≠ k → 2 * s ≤ dist (θ j) (θ k))
    {lam : ℝ} {lamj : Fin M → ℝ} (hlamj : ∀ j : Fin M, lamj j ≤ lam)
    {pStar : ℝ}
    (hpStar : ∀ j : Fin M, pStar ≤
      (P j.succ).real {x | ENNReal.ofReal ((M : ℝ) ^ (-lamj j)) < (P 0).rnDeriv (P j.succ) x})
    (νHat : X → Θ) (hmeas : ∀ j : Fin (M + 1), Measurable fun x ↦ dist (νHat x) (θ j)) :
    (M : ℝ) ^ (1 - lam) / (1 + (M : ℝ) ^ (1 - lam)) * pStar ≤
      ⨆ j : Fin (M + 1), (P j).real {x : X | s ≤ dist (νHat x) (θ j)} := by
  let mΘ : MeasurableSpace Θ :=
    ⨆ j : Fin (M + 1), MeasurableSpace.comap (fun y ↦ dist (θ j) y) inferInstance
  have hmΘ_dist : ∀ j : Fin (M + 1), Measurable[mΘ] (fun y ↦ dist y (θ j)) := fun j ↦ by
    simpa only [dist_comm] using measurable_iff_comap_le.2
      (le_iSup (fun k ↦ MeasurableSpace.comap (fun y ↦ dist (θ k) y) inferInstance) j)
  have hν_meas : @Measurable X Θ _ mΘ νHat := by
    rw [measurable_iff_comap_le, MeasurableSpace.comap_iSup]
    refine iSup_le fun j ↦ ?_
    rw [MeasurableSpace.comap_comp]
    exact measurable_iff_comap_le.1 (by simpa only [Function.comp_def, dist_comm] using hmeas j)
  let _ : MeasurableSpace Θ := mΘ
  let κ : Kernel X Θ := Kernel.deterministic νHat hν_meas
  have h := tsybakov_likelihoodRatio_miss_ge_sharp hM (P := P) hmΘ_dist hsep
    hlamj hpStar κ
  refine h.trans_eq (iSup_congr fun j ↦ ?_)
  have hA : MeasurableSet {y : Θ | s ≤ dist y (θ j)} :=
    measurableSet_le measurable_const (hmΘ_dist j)
  rw [Measure.deterministic_comp_eq_map hν_meas, Measure.real, Measure.map_apply hν_meas hA]
  rfl

/-- **Tsybakov's likelihood-ratio Fano inequality (deterministic miss-probability form on
`PseudoMetricSpace`)**: requires no `[MeasurableSpace Θ]` instance, only measurability of
`x ↦ dist (νHat x) (θ j)` for each `j : Fin (M + 1)`. -/
theorem tsybakov_likelihoodRatio_det_miss_ge {X Θ : Type*}
    [MeasurableSpace X] [PseudoMetricSpace Θ] {M : ℕ} (hM : 1 ≤ M)
    {P : Fin (M + 1) → Measure X} [∀ j, IsProbabilityMeasure (P j)]
    {θ : Fin (M + 1) → Θ} {s : ℝ}
    (hsep : ∀ j k : Fin (M + 1), j ≠ k → 2 * s ≤ dist (θ j) (θ k))
    {lam : ℝ} (hlam : lam < 1) {lamj : Fin M → ℝ} (hlamj : ∀ j : Fin M, lamj j < lam)
    {pStar : ℝ}
    (hpStar : ∀ j : Fin M, pStar <
      (P j.succ).real {x | ENNReal.ofReal ((M : ℝ) ^ (-lamj j)) < (P 0).rnDeriv (P j.succ) x})
    (νHat : X → Θ) (hmeas : ∀ j : Fin (M + 1), Measurable fun x ↦ dist (νHat x) (θ j)) :
    pStar / 2 ≤ ⨆ j : Fin (M + 1), (P j).real {x : X | s ≤ dist (νHat x) (θ j)} := by
  have hsharp := tsybakov_likelihoodRatio_det_miss_ge_sharp hM hsep
    (fun j ↦ (hlamj j).le) (fun j ↦ (hpStar j).le) νHat hmeas
  have hbdd : BddAbove (Set.range fun j : Fin (M + 1) ↦
      (P j).real {x : X | s ≤ dist (νHat x) (θ j)}) :=
    Set.Finite.bddAbove (Set.finite_range _)
  exact half_mul_le_of_sharp hM hlam hsharp (measureReal_nonneg.trans (le_ciSup hbdd 0))

/-- **Markov-inequality moment risk lower bound (deterministic extended-real form)**: for any
exponent `r > 0` and any estimator `νHat : X → Θ` with `x ↦ dist (νHat x) (θ j)` measurable,
`ENNReal.ofReal (pStar / 2 * s ^ r) ≤ ⨆ j, ∫⁻ x, ENNReal.ofReal (dist (νHat x) (θ j) ^ r) ∂(P j)`.
-/
theorem tsybakov_likelihoodRatio_det_moment_ge {X Θ : Type*}
    [MeasurableSpace X] [PseudoMetricSpace Θ] {M : ℕ} (hM : 1 ≤ M)
    {P : Fin (M + 1) → Measure X} [∀ j, IsProbabilityMeasure (P j)]
    {θ : Fin (M + 1) → Θ} {s r : ℝ} (hs : 0 ≤ s) (hr : 0 < r)
    (hsep : ∀ j k : Fin (M + 1), j ≠ k → 2 * s ≤ dist (θ j) (θ k))
    {lam : ℝ} (hlam : lam < 1) {lamj : Fin M → ℝ} (hlamj : ∀ j : Fin M, lamj j < lam)
    {pStar : ℝ}
    (hpStar : ∀ j : Fin M, pStar <
      (P j.succ).real {x | ENNReal.ofReal ((M : ℝ) ^ (-lamj j)) < (P 0).rnDeriv (P j.succ) x})
    (νHat : X → Θ) (hmeas : ∀ j : Fin (M + 1), Measurable fun x ↦ dist (νHat x) (θ j)) :
    ENNReal.ofReal (pStar / 2 * s ^ r) ≤
      ⨆ j : Fin (M + 1), ∫⁻ x, ENNReal.ofReal (dist (νHat x) (θ j) ^ r) ∂(P j) :=
  lintegral_ofReal_rpow_ge_of_miss_ge hmeas hs hr
    (tsybakov_likelihoodRatio_det_miss_ge hM hsep hlam hlamj hpStar νHat hmeas)

/-- **Markov-inequality moment risk lower bound (deterministic real Bochner-integral form)**: under
`P j`-integrability of `dist (νHat ·) (θ j) ^ r`,
`pStar / 2 * s ^ r ≤ ⨆ j, ∫ x, dist (νHat x) (θ j) ^ r ∂(P j)`. -/
theorem tsybakov_likelihoodRatio_det_moment_risk_ge {X Θ : Type*}
    [MeasurableSpace X] [PseudoMetricSpace Θ] {M : ℕ} (hM : 1 ≤ M)
    {P : Fin (M + 1) → Measure X} [∀ j, IsProbabilityMeasure (P j)]
    {θ : Fin (M + 1) → Θ} {s r : ℝ} (hs : 0 ≤ s) (hr : 0 < r)
    (hsep : ∀ j k : Fin (M + 1), j ≠ k → 2 * s ≤ dist (θ j) (θ k))
    {lam : ℝ} (hlam : lam < 1) {lamj : Fin M → ℝ} (hlamj : ∀ j : Fin M, lamj j < lam)
    {pStar : ℝ}
    (hpStar : ∀ j : Fin M, pStar <
      (P j.succ).real {x | ENNReal.ofReal ((M : ℝ) ^ (-lamj j)) < (P 0).rnDeriv (P j.succ) x})
    (νHat : X → Θ) (hmeas : ∀ j : Fin (M + 1), Measurable fun x ↦ dist (νHat x) (θ j))
    (hint : ∀ j : Fin (M + 1), Integrable (fun x ↦ dist (νHat x) (θ j) ^ r) (P j)) :
    pStar / 2 * s ^ r ≤ ⨆ j : Fin (M + 1), ∫ x, dist (νHat x) (θ j) ^ r ∂(P j) :=
  real_moment_risk_le_of_erisk_le hint
    (tsybakov_likelihoodRatio_det_moment_ge hM hs hr hsep hlam hlamj hpStar νHat hmeas)

/-- **Squared-distance (`r = 2`) deterministic extended-real risk lower bound**. -/
theorem tsybakov_likelihoodRatio_det_sq_erisk_ge {X Θ : Type*}
    [MeasurableSpace X] [PseudoMetricSpace Θ] {M : ℕ} (hM : 1 ≤ M)
    {P : Fin (M + 1) → Measure X} [∀ j, IsProbabilityMeasure (P j)]
    {θ : Fin (M + 1) → Θ} {s : ℝ} (hs : 0 ≤ s)
    (hsep : ∀ j k : Fin (M + 1), j ≠ k → 2 * s ≤ dist (θ j) (θ k))
    {lam : ℝ} (hlam : lam < 1) {lamj : Fin M → ℝ} (hlamj : ∀ j : Fin M, lamj j < lam)
    {pStar : ℝ}
    (hpStar : ∀ j : Fin M, pStar <
      (P j.succ).real {x | ENNReal.ofReal ((M : ℝ) ^ (-lamj j)) < (P 0).rnDeriv (P j.succ) x})
    (νHat : X → Θ) (hmeas : ∀ j : Fin (M + 1), Measurable fun x ↦ dist (νHat x) (θ j)) :
    ENNReal.ofReal (pStar / 2 * s ^ 2) ≤
      ⨆ j : Fin (M + 1), ∫⁻ x, ENNReal.ofReal (dist (νHat x) (θ j) ^ 2) ∂(P j) := by
  simpa only [Real.rpow_two] using
    tsybakov_likelihoodRatio_det_moment_ge hM hs zero_lt_two hsep hlam hlamj hpStar νHat hmeas

/-- **Squared-distance (`r = 2`) deterministic real Bochner-integral risk lower bound**. -/
theorem tsybakov_likelihoodRatio_det_sq_risk_ge {X Θ : Type*}
    [MeasurableSpace X] [PseudoMetricSpace Θ] {M : ℕ} (hM : 1 ≤ M)
    {P : Fin (M + 1) → Measure X} [∀ j, IsProbabilityMeasure (P j)]
    {θ : Fin (M + 1) → Θ} {s : ℝ} (hs : 0 ≤ s)
    (hsep : ∀ j k : Fin (M + 1), j ≠ k → 2 * s ≤ dist (θ j) (θ k))
    {lam : ℝ} (hlam : lam < 1) {lamj : Fin M → ℝ} (hlamj : ∀ j : Fin M, lamj j < lam)
    {pStar : ℝ}
    (hpStar : ∀ j : Fin M, pStar <
      (P j.succ).real {x | ENNReal.ofReal ((M : ℝ) ^ (-lamj j)) < (P 0).rnDeriv (P j.succ) x})
    (νHat : X → Θ) (hmeas : ∀ j : Fin (M + 1), Measurable fun x ↦ dist (νHat x) (θ j))
    (hint : ∀ j : Fin (M + 1), Integrable (fun x ↦ dist (νHat x) (θ j) ^ 2) (P j)) :
    pStar / 2 * s ^ 2 ≤ ⨆ j : Fin (M + 1), ∫ x, dist (νHat x) (θ j) ^ 2 ∂(P j) := by
  have hint' : ∀ j : Fin (M + 1), Integrable (fun x ↦ dist (νHat x) (θ j) ^ (2 : ℝ)) (P j) := by
    simpa only [Real.rpow_two] using hint
  simpa only [Real.rpow_two] using
    tsybakov_likelihoodRatio_det_moment_risk_ge hM hs zero_lt_two hsep hlam hlamj hpStar νHat hmeas
      hint'

/-- **First-moment (`r = 1`) deterministic real Bochner-integral risk lower bound**. -/
theorem tsybakov_likelihoodRatio_det_risk_ge {X Θ : Type*}
    [MeasurableSpace X] [PseudoMetricSpace Θ] {M : ℕ} (hM : 1 ≤ M)
    {P : Fin (M + 1) → Measure X} [∀ j, IsProbabilityMeasure (P j)]
    {θ : Fin (M + 1) → Θ} {s : ℝ} (hs : 0 ≤ s)
    (hsep : ∀ j k : Fin (M + 1), j ≠ k → 2 * s ≤ dist (θ j) (θ k))
    {lam : ℝ} (hlam : lam < 1) {lamj : Fin M → ℝ} (hlamj : ∀ j : Fin M, lamj j < lam)
    {pStar : ℝ}
    (hpStar : ∀ j : Fin M, pStar <
      (P j.succ).real {x | ENNReal.ofReal ((M : ℝ) ^ (-lamj j)) < (P 0).rnDeriv (P j.succ) x})
    (νHat : X → Θ) (hmeas : ∀ j : Fin (M + 1), Measurable fun x ↦ dist (νHat x) (θ j))
    (hint : ∀ j : Fin (M + 1), Integrable (fun x ↦ dist (νHat x) (θ j)) (P j)) :
    pStar / 2 * s ≤ ⨆ j : Fin (M + 1), ∫ x, dist (νHat x) (θ j) ∂(P j) := by
  have hint' : ∀ j : Fin (M + 1), Integrable (fun x ↦ dist (νHat x) (θ j) ^ (1 : ℝ)) (P j) := by
    simpa only [Real.rpow_one] using hint
  simpa only [Real.rpow_one] using
    tsybakov_likelihoodRatio_det_moment_risk_ge hM hs zero_lt_one hsep hlam hlamj hpStar νHat hmeas
      hint'

/-- **Markov-kernel moment risk lower bound (`PseudoMetricSpace`)**: for any Markov kernel
`κ : Kernel X Θ` and exponent `r > 0`,
`ENNReal.ofReal (pStar / 2 * s ^ r) ≤ ⨆ j, ∫⁻ y, ENNReal.ofReal (dist y (θ j) ^ r) ∂(κ ∘ₘ P j)`. -/
theorem tsybakov_likelihoodRatio_kernel_moment_ge {X Θ : Type*}
    [MeasurableSpace X] [MeasurableSpace Θ] [PseudoMetricSpace Θ] {M : ℕ} (hM : 1 ≤ M)
    {P : Fin (M + 1) → Measure X} [∀ j, IsProbabilityMeasure (P j)]
    {θ : Fin (M + 1) → Θ} (hmeas : ∀ j : Fin (M + 1), Measurable fun y ↦ dist y (θ j))
    {s r : ℝ} (hs : 0 ≤ s) (hr : 0 < r)
    (hsep : ∀ j k : Fin (M + 1), j ≠ k → 2 * s ≤ dist (θ j) (θ k))
    {lam : ℝ} (hlam : lam < 1) {lamj : Fin M → ℝ} (hlamj : ∀ j : Fin M, lamj j < lam)
    {pStar : ℝ}
    (hpStar : ∀ j : Fin M, pStar <
      (P j.succ).real {x | ENNReal.ofReal ((M : ℝ) ^ (-lamj j)) < (P 0).rnDeriv (P j.succ) x})
    (κ : Kernel X Θ) [IsMarkovKernel κ] :
    ENNReal.ofReal (pStar / 2 * s ^ r) ≤
      ⨆ j : Fin (M + 1), ∫⁻ y, ENNReal.ofReal (dist y (θ j) ^ r) ∂(κ ∘ₘ P j) :=
  lintegral_ofReal_rpow_ge_of_miss_ge hmeas hs hr
    (tsybakov_likelihoodRatio_miss_ge hM hmeas hsep hlam hlamj hpStar κ)

/-- **Tsybakov likelihood-ratio minimax lower bound (parameterized action space)**: for a Markov
observation kernel `P : Kernel Ω X`, embedded hypotheses `ω : Fin (M + 1) → Ω`, targets
`θ : Fin (M + 1) → Θ` in `[PseudoMetricSpace Θ]`, and loss `ℓ : Ω → Θ → ℝ≥0∞` satisfying
`ENNReal.ofReal (dist y (θ j) ^ r) ≤ ℓ (ω j) y` (`r > 0`),
`ENNReal.ofReal (pStar / 2 * s ^ r) ≤ ProbabilityTheory.minimaxRisk ℓ P`. -/
theorem tsybakov_likelihoodRatio_minimaxRisk_ge_of_param {Ω X Θ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Θ] [PseudoMetricSpace Θ]
    {M : ℕ} (hM : 1 ≤ M) (P : Kernel Ω X) [IsMarkovKernel P]
    (ω : Fin (M + 1) → Ω) (θ : Fin (M + 1) → Θ)
    (ℓ : Ω → Θ → ℝ≥0∞) (hmeas : ∀ j : Fin (M + 1), Measurable fun y ↦ dist y (θ j))
    {s r : ℝ} (hs : 0 ≤ s) (hr : 0 < r) (hℓ : ∀ j y, ENNReal.ofReal (dist y (θ j) ^ r) ≤ ℓ (ω j) y)
    (hsep : ∀ j k : Fin (M + 1), j ≠ k → 2 * s ≤ dist (θ j) (θ k))
    {lam : ℝ} (hlam : lam < 1) {lamj : Fin M → ℝ} (hlamj : ∀ j : Fin M, lamj j < lam)
    {pStar : ℝ}
    (hpStar : ∀ j : Fin M, pStar < (P (ω j.succ)).real
      {x | ENNReal.ofReal ((M : ℝ) ^ (-lamj j)) < (P (ω 0)).rnDeriv (P (ω j.succ)) x}) :
    ENNReal.ofReal (pStar / 2 * s ^ r) ≤ minimaxRisk ℓ P := by
  refine le_minimaxRisk_iff.2 fun κ _ ↦ ?_
  have hcore := tsybakov_likelihoodRatio_kernel_moment_ge hM (P := fun j ↦ P (ω j)) hmeas hs hr
    hsep hlam hlamj hpStar κ
  refine hcore.trans (iSup_le fun j ↦ ?_)
  have hle : ∫⁻ y, ENNReal.ofReal (dist y (θ j) ^ r) ∂(κ ∘ₘ P (ω j)) ≤
      estimatorRisk ℓ P κ (ω j) := by
    rw [estimatorRisk_def, Kernel.comp_apply]
    exact lintegral_mono fun y ↦ hℓ j y
  exact hle.trans (le_iSup (estimatorRisk ℓ P κ) (ω j))

/-- **Tsybakov likelihood-ratio minimax lower bound**: specialization of
`tsybakov_likelihoodRatio_minimaxRisk_ge_of_param` when the parameter space and action space
coincide (`Ω = Θ`, `ω = θ`). -/
theorem tsybakov_likelihoodRatio_minimaxRisk_ge {X Θ : Type*}
    [MeasurableSpace X] [MeasurableSpace Θ] [PseudoMetricSpace Θ]
    {M : ℕ} (hM : 1 ≤ M) (P : Kernel Θ X) [IsMarkovKernel P]
    (θ : Fin (M + 1) → Θ) (ℓ : Θ → Θ → ℝ≥0∞)
    (hmeas : ∀ j : Fin (M + 1), Measurable fun y ↦ dist y (θ j))
    {s r : ℝ} (hs : 0 ≤ s) (hr : 0 < r) (hℓ : ∀ j y, ENNReal.ofReal (dist y (θ j) ^ r) ≤ ℓ (θ j) y)
    (hsep : ∀ j k : Fin (M + 1), j ≠ k → 2 * s ≤ dist (θ j) (θ k))
    {lam : ℝ} (hlam : lam < 1) {lamj : Fin M → ℝ} (hlamj : ∀ j : Fin M, lamj j < lam)
    {pStar : ℝ}
    (hpStar : ∀ j : Fin M, pStar < (P (θ j.succ)).real
      {x | ENNReal.ofReal ((M : ℝ) ^ (-lamj j)) < (P (θ 0)).rnDeriv (P (θ j.succ)) x}) :
    ENNReal.ofReal (pStar / 2 * s ^ r) ≤ minimaxRisk ℓ P :=
  tsybakov_likelihoodRatio_minimaxRisk_ge_of_param hM P θ θ ℓ hmeas hs hr hℓ hsep hlam hlamj hpStar

/-- **Tsybakov likelihood-ratio minimax lower bound for indicator/miss losses**: for any loss
`ℓ : Θ → Θ → ℝ≥0∞` satisfying `s ≤ dist y (θ j) → 1 ≤ ℓ (θ j) y`,
`ENNReal.ofReal (pStar / 2) ≤ ProbabilityTheory.minimaxRisk ℓ P`. -/
theorem tsybakov_likelihoodRatio_minimaxRisk_miss_ge {X Θ : Type*}
    [MeasurableSpace X] [MeasurableSpace Θ] [PseudoMetricSpace Θ]
    {M : ℕ} (hM : 1 ≤ M) (P : Kernel Θ X) [IsMarkovKernel P]
    (θ : Fin (M + 1) → Θ) (ℓ : Θ → Θ → ℝ≥0∞)
    (hmeas : ∀ j : Fin (M + 1), Measurable fun y ↦ dist y (θ j))
    {s : ℝ} (hℓ : ∀ j y, s ≤ dist y (θ j) → 1 ≤ ℓ (θ j) y)
    (hsep : ∀ j k : Fin (M + 1), j ≠ k → 2 * s ≤ dist (θ j) (θ k))
    {lam : ℝ} (hlam : lam < 1) {lamj : Fin M → ℝ} (hlamj : ∀ j : Fin M, lamj j < lam)
    {pStar : ℝ}
    (hpStar : ∀ j : Fin M, pStar < (P (θ j.succ)).real
      {x | ENNReal.ofReal ((M : ℝ) ^ (-lamj j)) < (P (θ 0)).rnDeriv (P (θ j.succ)) x}) :
    ENNReal.ofReal (pStar / 2) ≤ minimaxRisk ℓ P := by
  refine le_minimaxRisk_iff.2 fun κ _ ↦ ?_
  have hmiss := tsybakov_likelihoodRatio_miss_ge hM (P := fun j ↦ P (θ j)) hmeas hsep hlam hlamj
    hpStar κ
  obtain ⟨j₀, hj₀⟩ := exists_eq_ciSup_of_finite (f := fun j : Fin (M + 1) ↦
    (κ ∘ₘ P (θ j)).real {y : Θ | s ≤ dist y (θ j)})
  rw [← hj₀] at hmiss
  let A : Set Θ := {y : Θ | s ≤ dist y (θ j₀)}
  have hA : MeasurableSet A := measurableSet_le measurable_const (hmeas j₀)
  refine (ENNReal.ofReal_le_ofReal hmiss).trans ?_
  rw [ofReal_measureReal (measure_ne_top (κ ∘ₘ P (θ j₀)) A), ← one_mul ((κ ∘ₘ P (θ j₀)) A),
    ← lintegral_indicator_const hA]
  refine (lintegral_mono (g := fun y ↦ ℓ (θ j₀) y) fun y ↦ ?_).trans ?_
  · by_cases hy : y ∈ A
    · simp only [Set.indicator_of_mem hy]; exact hℓ j₀ y hy
    · simp only [Set.indicator_of_notMem hy, zero_le]
  · rw [← Kernel.comp_apply κ P (θ j₀), ← estimatorRisk_def]
    exact le_iSup (estimatorRisk ℓ P κ) (θ j₀)

end PseudoMetric

/-! ### 4. Sharpness counterexample and sanity example -/

section Examples

private lemma rnDeriv_dirac_at {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (P : Measure X) (x₀ : X) : P.rnDeriv (Measure.dirac x₀) x₀ = P {x₀} := by
  let f : X → ℝ≥0∞ := fun _ ↦ P {x₀}
  have hwd : (Measure.dirac x₀).withDensity f = P.restrict {x₀} := by
    rw [withDensity_const, Measure.restrict_singleton]
  have hadd : P = P.restrict {x₀}ᶜ + (Measure.dirac x₀).withDensity f := by
    rw [hwd, add_comm, Measure.restrict_add_restrict_compl (measurableSet_singleton x₀)]
  have hsing : P.restrict {x₀}ᶜ ⟂ₘ Measure.dirac x₀ :=
    ⟨{x₀}, measurableSet_singleton x₀, by simp, by simp⟩
  have hae : f =ᵐ[Measure.dirac x₀] P.rnDeriv (Measure.dirac x₀) :=
    Measure.eq_rnDeriv measurable_const hsing hadd
  rw [Filter.EventuallyEq, MeasureTheory.ae_dirac_iff (measurableSet_eq_fun measurable_const
    (Measure.measurable_rnDeriv P (Measure.dirac x₀)))] at hae
  exact hae.symm

-- Positive `[Nontrivial]` sanity example (`M = 2`, `X = Fin 3`, `Θ = ℝ`): under the three distinct
-- non-Dirac probability measures `P 0 = (1/2, 1/4, 1/4)`, `P 1 = (1/4, 1/2, 1/4)`,
-- `P 2 = (1/4, 1/4, 1/2)` on `Fin 3`, `rnDeriv_withDensity_div_ae` yields the likelihood-ratio
-- condition with `λ_j = 1/2 < λ = 3/4 < 1` and `pStar = 1/3`, giving a positive miss-probability
-- bound `1 / 6` and a positive squared-error minimax risk lower bound
-- `1 / 24 ≤ minimaxRisk ℓ Pker`.
example :
    let f : Fin 3 → Fin 3 → ℝ≥0∞ := fun j x ↦ if x = j then (1 / 2 : ℝ≥0∞) else 1 / 4
    let P : Fin 3 → Measure (Fin 3) := fun j ↦ Measure.count.withDensity (f j)
    let Pker : Kernel ℝ (Fin 3) :=
      ⟨fun r : ℝ ↦ if r = 0 then P 0 else if r = 1 then P 1 else P 2, by
        refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
        have h_eq : (fun r : ℝ ↦ (if r = 0 then P 0 else if r = 1 then P 1 else P 2) s) =
            fun r : ℝ ↦ if r = 0 then P 0 s else if r = 1 then P 1 s else P 2 s :=
          funext fun r ↦ by split_ifs <;> rfl
        rw [h_eq]
        refine Measurable.ite (measurableSet_singleton (0 : ℝ)) measurable_const ?_
        exact Measurable.ite (measurableSet_singleton (1 : ℝ)) measurable_const measurable_const⟩
    let ℓ : ℝ → ℝ → ℝ≥0∞ := fun r y ↦ ENNReal.ofReal (dist y r ^ (2 : ℝ))
    Nontrivial (Fin 3) ∧ P 0 ≠ P 1 ∧ P 0 ≠ P 2 ∧ P 1 ≠ P 2 ∧
      (∀ j : Fin 2, 1 / 3 < (P j.succ).real
        {x | ENNReal.ofReal ((2 : ℝ) ^ (-(1 / 2 : ℝ))) < (P 0).rnDeriv (P j.succ) x}) ∧
      (∀ (κ : Kernel (Fin 3) ℝ), IsMarkovKernel κ →
        (1 / 6 : ℝ) ≤ ⨆ j : Fin 3, (κ ∘ₘ P j).real {y : ℝ | (1 / 2 : ℝ) ≤ dist y (j.val : ℝ)}) ∧
      ((0 : ℝ≥0∞) < ENNReal.ofReal (1 / 24) ∧ ENNReal.ofReal (1 / 24) ≤ minimaxRisk ℓ Pker) := by
  intro f P Pker ℓ
  have hP_eval : ∀ j x : Fin 3, P j {x} = f j x := fun j x ↦ by
    rw [show P j {x} = ∫⁻ a in ({x} : Set (Fin 3)), f j a ∂Measure.count from
      withDensity_apply (f j) (measurableSet_singleton x)]
    rw [Measure.restrict_singleton, Measure.count_singleton, one_smul, lintegral_dirac]
  have hP_prob : ∀ j : Fin 3, IsProbabilityMeasure (P j) := fun j ↦ ⟨by
    rw [show (P j) Set.univ = ∫⁻ a, f j a ∂Measure.count by
      rw [withDensity_apply _ .univ, Measure.restrict_univ]]
    rw [lintegral_count, tsum_fintype, Fin.sum_univ_three]
    have hsum1 : (1 / 2 : ℝ≥0∞) + 1 / 4 + 1 / 4 = 1 := by
      rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by simp)]
      norm_num [ENNReal.toReal_add, ENNReal.toReal_div]
    fin_cases j
    · change (1 / 2 : ℝ≥0∞) + 1 / 4 + 1 / 4 = 1; exact hsum1
    · change (1 / 4 : ℝ≥0∞) + 1 / 2 + 1 / 4 = 1
      rw [add_comm (1 / 4 : ℝ≥0∞)]; exact hsum1
    · change (1 / 4 : ℝ≥0∞) + 1 / 4 + 1 / 2 = 1
      rw [add_comm _ (1 / 2 : ℝ≥0∞), ← add_assoc]; exact hsum1⟩
  have hne01 : P 0 ≠ P 1 := fun h ↦ by
    have h0 := congrArg (fun μ ↦ μ {0}) h
    simp only [hP_eval] at h0; norm_num [f] at h0
  have hne02 : P 0 ≠ P 2 := fun h ↦ by
    have h0 := congrArg (fun μ ↦ μ {0}) h
    simp only [hP_eval] at h0; norm_num [f] at h0
  have hne12 : P 1 ≠ P 2 := fun h ↦ by
    have h0 := congrArg (fun μ ↦ μ {1}) h
    simp only [hP_eval] at h0; norm_num [f] at h0
  have hf_top : ∀ j x, f j x < ⊤ := fun j x ↦ by
    dsimp only [f]; split_ifs <;> exact ENNReal.div_lt_top (by norm_num) (by norm_num)
  have hf_pos : ∀ j x, 0 < f j x := fun j x ↦ by
    dsimp only [f]; split_ifs
    · exact ENNReal.div_pos one_ne_zero (by norm_num)
    · exact ENNReal.div_pos one_ne_zero (by norm_num)
  have hpow_lt : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  have hpStar : ∀ j : Fin 2, (1 / 3 : ℝ) < (P j.succ).real
      {x | ENNReal.ofReal ((2 : ℝ) ^ (-(1 / 2 : ℝ))) < (P 0).rnDeriv (P j.succ) x} := by
    intro j
    have hae : (P 0).rnDeriv (P j.succ) =ᵐ[P j.succ] fun x ↦ f 0 x / f j.succ x :=
      rnDeriv_withDensity_div_ae Measure.count .of_discrete .of_discrete
        (hf_top j.succ) (hf_pos j.succ)
    have hae_mem : {x : Fin 3 | ENNReal.ofReal ((2 : ℝ) ^ (-(1 / 2 : ℝ))) < f 0 x / f j.succ x}
        =ᵐ[P j.succ]
        {x : Fin 3 | ENNReal.ofReal ((2 : ℝ) ^ (-(1 / 2 : ℝ))) < (P 0).rnDeriv (P j.succ) x} :=
      hae.symm.preimage (Set.Ioi _)
    rw [← measureReal_congr hae_mem]
    have hsub : ({j.succ}ᶜ : Set (Fin 3)) ⊆
        {x : Fin 3 | ENNReal.ofReal ((2 : ℝ) ^ (-(1 / 2 : ℝ))) < f 0 x / f j.succ x} := by
      intro x hx
      simp only [mem_compl_iff, mem_singleton_iff] at hx
      simp only [mem_ofPred_eq]
      have h1_le : (1 : ℝ≥0∞) ≤ f 0 x / f j.succ x := by
        fin_cases j <;> fin_cases x <;> simp_all only [f, Fin.isValue, Fin.reduceFinMk,
          Fin.succ_zero_eq_one, Fin.succ_one_eq_two, not_true_eq_false, one_ne_zero, ↓reduceIte,
          Fin.reduceEq, not_false_eq_true] <;>
          rw [← ENNReal.toReal_le_toReal (by simp) (ENNReal.div_ne_top (by simp) (by simp))] <;>
          norm_num [ENNReal.toReal_div]
      exact ((ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 hpow_lt).trans_le
        (by simpa only [ENNReal.ofReal_one] using h1_le)
    have hcompl_real : (P j.succ).real ({j.succ}ᶜ : Set (Fin 3)) = 1 / 2 := by
      rw [measureReal_compl (measurableSet_singleton j.succ), probReal_univ, Measure.real,
        hP_eval j.succ j.succ]
      simp only [f, ↓reduceIte, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
      norm_num
    have hle := measureReal_mono (μ := P j.succ) hsub (h₂ := measure_ne_top _ _)
    rw [hcompl_real] at hle
    linarith
  have hmeas_dist : ∀ j : Fin 3, Measurable fun y : ℝ ↦ dist y (j.val : ℝ) :=
    fun j ↦ (continuous_id.dist continuous_const).measurable
  have hsep : ∀ j k : Fin 3, j ≠ k → 2 * (1 / 2 : ℝ) ≤ dist (j.val : ℝ) (k.val : ℝ) := by
    intro j k hne
    have hne' : j.val ≠ k.val := fun h ↦ hne (Fin.ext h)
    rw [Real.dist_eq]
    fin_cases j <;> fin_cases k <;> simp_all <;> norm_num
  refine ⟨inferInstance, hne01, hne02, hne12, hpStar, ?_,
    ENNReal.ofReal_pos.2 (by norm_num), ?_⟩
  · intro κ hκ
    have hmiss := tsybakov_likelihoodRatio_miss_ge (M := 2) (by omega)
      (P := P) (θ := fun j : Fin 3 ↦ (j.val : ℝ)) hmeas_dist (s := 1 / 2) hsep
      (lam := 3 / 4) (by norm_num) (lamj := fun _ ↦ 1 / 2) (fun _ ↦ by norm_num) hpStar κ
    linarith
  · have hPker_markov : IsMarkovKernel Pker := ⟨fun r ↦ by
      change IsProbabilityMeasure (if r = 0 then P 0 else if r = 1 then P 1 else P 2)
      split_ifs <;> exact hP_prob _⟩
    have hPker_eval : ∀ j : Fin 3, Pker (j.val : ℝ) = P j := fun j ↦ by
      change (if (j.val : ℝ) = 0 then P 0 else if (j.val : ℝ) = 1 then P 1 else P 2) = P j
      fin_cases j <;> simp
    have hpStar' : ∀ j : Fin 2, (1 / 3 : ℝ) < (Pker (j.succ.val : ℝ)).real
        {x | ENNReal.ofReal ((2 : ℝ) ^ (-(1 / 2 : ℝ))) <
          (Pker ((0 : Fin 3).val : ℝ)).rnDeriv (Pker (j.succ.val : ℝ)) x} := by
      intro j
      rw [hPker_eval 0, hPker_eval j.succ]
      exact hpStar j
    have hmr := tsybakov_likelihoodRatio_minimaxRisk_ge_of_param (M := 2) (by omega)
      Pker (fun j : Fin 3 ↦ (j.val : ℝ)) (fun j : Fin 3 ↦ (j.val : ℝ)) ℓ hmeas_dist
      (s := 1 / 2) (r := 2) (by norm_num) zero_lt_two (fun _ _ ↦ le_rfl) hsep
      (lam := 3 / 4) (by norm_num) (lamj := fun _ ↦ 1 / 2) (fun _ ↦ by norm_num) hpStar'
    have hnum : (1 / 3 : ℝ) / 2 * (1 / 2 : ℝ) ^ (2 : ℝ) = 1 / 24 := by
      rw [Real.rpow_two]; norm_num
    rwa [hnum] at hmr

/-- **Sharpness counterexample for `λ < 1` (`M = 4`, `X = Fin 5`, `λ = 2 > 1`)**: let `P₀` assign
mass `3/5` to `0` and `1/10` to each `1..4`, and let `P j.succ = Measure.dirac j.succ`
(`j : Fin 4`). With `λ_j = 7/4 < λ = 2`, `(P₀).rnDeriv (P j.succ) (j.succ) = 1/10 > 4^(-7/4) >`
`1/16`, so `(P j.succ).real {x | ENNReal.ofReal (4^(-7/4)) < (P₀).rnDeriv (P j.succ) x} = 1 >`
`9/10` (and likewise for threshold `1/16`), yet the identity estimator `νHat = id` achieves
worst-case error `⨆ j : Fin 5, (P j).real {x | id x ≠ j} = 2/5 < 9/20 = pStar / 2`. -/
theorem tsybakov_likelihoodRatio_sharpness_lambda_gt_one :
    let P : Fin 5 → Measure (Fin 5) := fun j ↦
      if j = 0 then (3 / 5 : ℝ≥0∞) • Measure.dirac 0 +
        ∑ k : Fin 4, (1 / 10 : ℝ≥0∞) • Measure.dirac k.succ
      else Measure.dirac j
    let ρ : Fin 5 → Fin 5 → ℝ≥0∞ := fun a b ↦ if a = b then 0 else 2
    let lamj : Fin 4 → ℝ := fun _ ↦ 7 / 4
    (∀ a b, ρ a b = ρ b a) ∧ (∀ a b c, ρ a c ≤ ρ a b + ρ b c) ∧
      (∀ j k : Fin 5, j ≠ k → ENNReal.ofReal (2 * 1) ≤ ρ j k) ∧
      (∀ j : Fin 5, IsProbabilityMeasure (P j)) ∧
      (1 : ℝ) < 2 ∧ (∀ j : Fin 4, lamj j < 2) ∧
      (∀ j : Fin 4, (9 / 10 : ℝ) < (P j.succ).real
        {x | ENNReal.ofReal ((4 : ℝ) ^ (-lamj j)) < (P 0).rnDeriv (P j.succ) x}) ∧
      (∀ j : Fin 4, (9 / 10 : ℝ) < (P j.succ).real
        {x | ENNReal.ofReal (1 / 16 : ℝ) < (P 0).rnDeriv (P j.succ) x}) ∧
      ⨆ j : Fin 5, (P j).real {x : Fin 5 | id x ≠ j} < (9 / 10 : ℝ) / 2 := by
  intro P ρ lamj
  have hP_prob : ∀ j : Fin 5, IsProbabilityMeasure (P j) := fun j ↦ by
    by_cases hj : j = 0
    · subst hj
      refine ⟨?_⟩
      simp only [P, ↓reduceIte, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
        sum_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by simp),
        ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
        ENNReal.toReal_div, ENNReal.toReal_div]
      norm_num
    · simp only [P, hj, ↓reduceIte]; infer_instance
  have hP0_succ : ∀ k : Fin 4, P 0 {k.succ} = 1 / 10 := fun k ↦ by
    simp only [P, ↓reduceIte, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _
      (measurableSet_singleton _), sum_apply]
    have h0k' : (0 : Fin 5) ∉ ({k.succ} : Set (Fin 5)) := by
      simp only [mem_singleton_iff]; exact (Fin.succ_ne_zero k).symm
    rw [Set.indicator_of_notMem h0k', mul_zero, zero_add]
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk
      have hne : b.succ ∉ ({k.succ} : Set (Fin 5)) := by
        simp only [mem_singleton_iff]
        exact fun h ↦ hbk (Fin.succ_injective _ h)
      simp [Set.indicator_of_notMem hne]
    · simp
  have hpow_lt : (4 : ℝ) ^ (-(7 / 4 : ℝ)) < 1 / 10 := by
    have hsq_lt : ((4 : ℝ) ^ (-(7 / 4 : ℝ))) ^ (2 : ℕ) < (1 / 10 : ℝ) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
      have hexp : -(7 / 4 : ℝ) * (2 : ℕ) = -(7 / 2 : ℝ) := by norm_num
      rw [hexp, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    nlinarith [sq_nonneg ((1 / 10 : ℝ) - (4 : ℝ) ^ (-(7 / 4 : ℝ)))]
  have hrn : ∀ j : Fin 4, (P 0).rnDeriv (P j.succ) j.succ = 1 / 10 := fun j ↦ by
    have hdir : P j.succ = Measure.dirac j.succ := by simp [P, Fin.succ_ne_zero j]
    rw [hdir, rnDeriv_dirac_at, hP0_succ j]
  have hevent : ∀ {c : ℝ}, c < 1 / 10 → ∀ j : Fin 4,
      (P j.succ).real {x | ENNReal.ofReal c < (P 0).rnDeriv (P j.succ) x} = 1 := by
    intro c hc j
    have hj_mem : j.succ ∈ {x | ENNReal.ofReal c < (P 0).rnDeriv (P j.succ) x} := by
      simp only [mem_ofPred_eq, hrn j]
      have hlt : ENNReal.ofReal c < ENNReal.ofReal (1 / 10 : ℝ) :=
        (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 hc
      rwa [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one,
        ENNReal.ofReal_ofNat] at hlt
    have hdir : P j.succ = Measure.dirac j.succ := by simp [P, Fin.succ_ne_zero j]
    nth_rw 1 [hdir]
    rw [Measure.real, Measure.dirac_apply_of_mem hj_mem]; simp
  refine ⟨fun a b ↦ ?_, fun a b c ↦ ?_, fun j k hne ↦ ?_, hP_prob, by norm_num, fun _ ↦ by norm_num,
    fun j ↦ by rw [hevent hpow_lt j]; norm_num,
    fun j ↦ by rw [hevent (by norm_num) j]; norm_num, ?_⟩
  · dsimp only [ρ]; split_ifs with h1 h2 <;> simp_all [eq_comm]
  · dsimp only [ρ]; by_cases hac : a = c
    · simp [hac]
    · by_cases hab : a = b
      · subst hab; simp [hac]
      · simp [hac, hab]
  · simp [ρ, hne]
  · have hterm : ∀ j : Fin 5, (P j).real {x : Fin 5 | id x ≠ j} ≤ 2 / 5 := by
      intro j
      by_cases hj : j = 0
      · subst hj
        have hcompl : {x : Fin 5 | id x ≠ 0} = ({0} : Set (Fin 5))ᶜ := by ext x; simp
        rw [hcompl, measureReal_compl (measurableSet_singleton 0), probReal_univ, Measure.real]
        have hP0_zero : P 0 {0} = 3 / 5 := by
          simp only [P, ↓reduceIte, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _
            (measurableSet_singleton _), sum_apply, mem_singleton_iff,
            Set.indicator_of_mem, Pi.one_apply, mul_one]
          have hsum0 : ∑ k : Fin 4, (1 / 10 : ℝ≥0∞) *
              ({0} : Set (Fin 5)).indicator 1 k.succ = 0 :=
            Finset.sum_eq_zero fun k _ ↦ by
              have h0 : k.succ ∉ ({0} : Set (Fin 5)) := by
                simp only [mem_singleton_iff]; exact Fin.succ_ne_zero k
              rw [Set.indicator_of_notMem h0, mul_zero]
          rw [hsum0, add_zero]
        rw [hP0_zero]
        norm_num [ENNReal.toReal_div]
      · have hdir : P j = Measure.dirac j := by simp [P, hj]
        have hcompl : {x : Fin 5 | id x ≠ j} = ({j} : Set (Fin 5))ᶜ := by ext x; simp
        rw [hdir, hcompl, Measure.real, Measure.dirac_apply' _ (measurableSet_singleton j).compl]
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff, not_true_eq_false,
          Set.indicator_of_notMem, not_false_eq_true, ENNReal.toReal_zero]
        norm_num
    exact (ciSup_le hterm).trans_lt (by norm_num)

end Examples

end PaperLib.ProbabilityTheory
