/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.SingularSPDE.WholeLineSHE.OrthoDensity

import PaperLib.Probability.SingularSPDE.WholeLineSHE.DyadicChaining
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshMoments
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Continuous Modifications of Martingale Stochastic Integrals and Time-Step Approximation

This module provides the sample-path continuity and $L^2(\nu)$ time-step approximation
building blocks needed for the Lévy characterization of the martingale-problem white noise:

* `exists_continuous_mod_of_martingale_approx`: Doob $L^2$ maximal inequality plus
  Borel–Cantelli yields a globally continuous measurable modification of any $L^2$ martingale
  approximable in $L^2$ at every integer time $N$ by continuous $L^2$ martingales.
* `exists_continuous_mod_whiteNoise_time`: continuous modification of
  $t \mapsto W'(\mathbf{1}_{(0, t]} \otimes \varphi)$ on $\mathbb{R}_{\ge 0}$ via dyadic chaining.
* `exists_continuous_mod_walsh_time`: continuous modification of
  $t \mapsto J'(\mathbf{1}_{\{r \le t\}} u)$ for $u \in \mathcal{P}_T$.
* `exists_continuous_mod_ortho_time`: continuous modification of
  $t \mapsto \mathrm{orthoIntegralIsometry}(hZ)(\mathbf{1}_{\{r \le t\}} u)$ for
  $u \in \mathrm{orthoSubspace}(hZ)$.
* `exists_time_step_approx_L2`: approximation in $L^2(\nu)$ of any future test function
  $\psi \in L^2(\nu)$ vanishing on $\{r \le s\}$ by uniform time-step functions.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal ContDiff

namespace ProbabilityTheory

section MartingaleContinuousModification

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}

private lemma integral_sq_martingale_le_of_le
    {𝒢 : Filtration ℝ≥0 mΩ} {D : ℝ≥0 → Ω → ℝ}
    (hD : Martingale D 𝒢 μ) {s t : ℝ≥0} (hst : s ≤ t) (hDt : MemLp (D t) 2 μ) :
    ∫ om, (D s om) ^ 2 ∂μ ≤ ∫ om, (D t om) ^ 2 ∂μ := by
  have hle : eLpNorm (D s) 2 μ ≤ eLpNorm (D t) 2 μ := by
    calc eLpNorm (D s) 2 μ = eLpNorm (μ[D t | 𝒢 s]) 2 μ :=
          eLpNorm_congr_ae (hD.condExp_ae_eq hst).symm
      _ ≤ eLpNorm (D t) 2 μ := eLpNorm_condExp_le_eLpNorm (D t) one_le_two
  have hDs : MemLp (D s) 2 μ :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr (hle.trans_lt hDt.eLpNorm_lt_top)
  have hnorm : ‖hDs.toLp (D s)‖ ≤ ‖hDt.toLp (D t)‖ := by
    rw [Lp.norm_toLp, Lp.norm_toLp]
    exact ENNReal.toReal_mono hDt.eLpNorm_ne_top hle
  have hsq_s : ∫ om, (D s om) ^ 2 ∂μ = ‖hDs.toLp (D s)‖ ^ 2 := by
    rw [lp_norm_sq_eq_integral_sq]
    exact integral_congr_ae (hDs.coeFn_toLp.mono fun _ h ↦ by dsimp only; rw [h])
  have hsq_t : ∫ om, (D t om) ^ 2 ∂μ = ‖hDt.toLp (D t)‖ ^ 2 := by
    rw [lp_norm_sq_eq_integral_sq]
    exact integral_congr_ae (hDt.coeFn_toLp.mono fun _ h ↦ by dsimp only; rw [h])
  rw [hsq_s, hsq_t]
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2

/-- **Continuous modification of an $L^2$ martingale from continuous approximations**: if `B` is
an `L²` martingale on `nnrealAugFiltration ℱ μ` that can be approximated in `L²` at every integer
time `N` by sample-path continuous `L²` martingales, then `B` admits an everywhere-continuous
ambient-measurable modification. -/
theorem exists_continuous_mod_of_martingale_approx [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ}
    (hB_lp : ∀ t : ℝ≥0, MemLp (B t) 2 μ)
    (hB_mart : Martingale B (nnrealAugFiltration ℱ μ) μ)
    (happrox : ∀ (N : ℕ) (ε : ℝ), 0 < ε →
      ∃ M : ℝ≥0 → Ω → ℝ,
        (∀ om, Continuous (fun t : ℝ≥0 ↦ M t om)) ∧
        (∀ t : ℝ≥0, Measurable (M t)) ∧
        (∀ t : ℝ≥0, MemLp (M t) 2 μ) ∧
        Martingale M (nnrealAugFiltration ℱ μ) μ ∧
        ∫ om, (B (N : ℝ≥0) om - M (N : ℝ≥0) om) ^ 2 ∂μ ≤ ε) :
    ∃ B' : ℝ≥0 → Ω → ℝ,
      (∀ om, Continuous (fun t : ℝ≥0 ↦ B' t om)) ∧
      (∀ t : ℝ≥0, Measurable (B' t)) ∧
      (∀ t : ℝ≥0, B' t =ᵐ[μ] B t) := by
  classical
  choose M hMc hMm hMlp hMmart hMest using
    fun k : ℕ ↦ happrox k ((1 / 64 : ℝ) ^ k) (by positivity)
  have hBM_le : ∀ (k : ℕ) (t : ℝ≥0), t ≤ (k : ℝ≥0) →
      ∫ om, (B t om - M k t om) ^ 2 ∂μ ≤ (1 / 64 : ℝ) ^ k := by
    intro k t htk
    have hD_mart : Martingale (B - M k) (nnrealAugFiltration ℱ μ) μ := hB_mart.sub (hMmart k)
    have h1 := integral_sq_martingale_le_of_le hD_mart htk
      ((hB_lp (k : ℝ≥0)).sub (hMlp k (k : ℝ≥0)))
    exact h1.trans (hMest k)
  let S : ℕ → ℕ → Ω → ℝ := fun N k om ↦
    sSup ((fun t : ℝ≥0 ↦ |M (k + 1) t om - M k t om|) '' Icc 0 (N : ℝ≥0))
  have hS_bound : ∀ (N k : ℕ), N ≤ k →
      MemLp (S N k) 2 μ ∧ ∫ om, (S N k om) ^ 2 ∂μ ≤ 16 * (1 / 64 : ℝ) ^ k := by
    intro N k hNk
    have hD : Martingale (M (k + 1) - M k) (nnrealAugFiltration ℱ μ) μ :=
      (hMmart (k + 1)).sub (hMmart k)
    have hDc : ∀ᵐ om ∂μ, Continuous (fun t : ℝ≥0 ↦ (M (k + 1) - M k) t om) :=
      .of_forall fun om ↦ (hMc (k + 1) om).sub (hMc k om)
    have hDN : MemLp ((M (k + 1) - M k) (N : ℝ≥0)) 2 μ :=
      (hMlp (k + 1) (N : ℝ≥0)).sub (hMlp k (N : ℝ≥0))
    have hS_lp := hD.memLp_sSup_abs_Icc hDc (N : ℝ≥0) hDN
    have hS_int := hD.integral_sq_sSup_abs_Icc_le hDc (N : ℝ≥0) hDN
    have hN_le1 : (N : ℝ≥0) ≤ (k : ℝ≥0) := Nat.cast_le.mpr hNk
    have hN_le2 : (N : ℝ≥0) ≤ ((k + 1 : ℕ) : ℝ≥0) := Nat.cast_le.mpr (hNk.trans (Nat.le_succ k))
    have hDN_int : ∫ om, ((M (k + 1) - M k) (N : ℝ≥0) om) ^ 2 ∂μ ≤ 4 * (1 / 64 : ℝ) ^ k := by
      have hpt : ∀ om, (M (k + 1) (N : ℝ≥0) om - M k (N : ℝ≥0) om) ^ 2 ≤
          2 * (B (N : ℝ≥0) om - M (k + 1) (N : ℝ≥0) om) ^ 2 +
            2 * (B (N : ℝ≥0) om - M k (N : ℝ≥0) om) ^ 2 := fun om ↦ by
        nlinarith [sq_nonneg ((B (N : ℝ≥0) om - M (k + 1) (N : ℝ≥0) om) +
          (B (N : ℝ≥0) om - M k (N : ℝ≥0) om))]
      have h1 := hBM_le (k + 1) (N : ℝ≥0) hN_le2
      have h2 := hBM_le k (N : ℝ≥0) hN_le1
      have hi1 : Integrable (fun om ↦ 2 * (B (N : ℝ≥0) om - M (k + 1) (N : ℝ≥0) om) ^ 2) μ :=
        ((hB_lp (N : ℝ≥0)).sub (hMlp (k + 1) (N : ℝ≥0))).integrable_sq.const_mul 2
      have hi2 : Integrable (fun om ↦ 2 * (B (N : ℝ≥0) om - M k (N : ℝ≥0) om) ^ 2) μ :=
        ((hB_lp (N : ℝ≥0)).sub (hMlp k (N : ℝ≥0))).integrable_sq.const_mul 2
      have hmono := integral_mono hDN.integrable_sq (hi1.add hi2) hpt
      simp only [Pi.add_apply] at hmono
      rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul] at hmono
      have hstep : (1 / 64 : ℝ) ^ (k + 1) ≤ (1 / 64 : ℝ) ^ k :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ k)
      linarith
    exact ⟨hS_lp, hS_int.trans (by linarith)⟩
  let E : ℕ → ℕ → Set Ω := fun N k ↦
    toMeasurable μ {om : Ω | (1 / 2 : ℝ) ^ k ≤ S N k om}
  have hE_meas : ∀ N k, MeasurableSet (E N k) := fun N k ↦ measurableSet_toMeasurable μ _
  have hE_sub : ∀ N k, {om : Ω | (1 / 2 : ℝ) ^ k ≤ S N k om} ⊆ E N k := fun N k ↦
    subset_toMeasurable μ _
  have hE_null : ∀ N : ℕ, μ (limsup (E N) atTop) = 0 := by
    intro N
    refine measure_limsup_atTop_eq_zero ?_
    have hμ_le : ∀ k : ℕ, N ≤ k → μ (E N k) ≤ ENNReal.ofReal (16 * (1 / 16 : ℝ) ^ k) := by
      intro k hNk
      rw [measure_toMeasurable]
      obtain ⟨hS_lp, hS_int⟩ := hS_bound N k hNk
      have hS2_aem : AEMeasurable (fun om ↦ ENNReal.ofReal ((S N k om) ^ 2)) μ :=
        (hS_lp.aestronglyMeasurable.pow 2).aemeasurable.ennreal_ofReal
      have hsub : {om : Ω | (1 / 2 : ℝ) ^ k ≤ S N k om} ⊆
          {om : Ω | ENNReal.ofReal (((1 / 2 : ℝ) ^ k) ^ 2) ≤ ENNReal.ofReal ((S N k om) ^ 2)} := by
        intro om hom
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hom 2)
      have hmarkov := mul_meas_ge_le_lintegral₀ hS2_aem (ENNReal.ofReal (((1 / 2 : ℝ) ^ k) ^ 2))
      have hlint : ∫⁻ om, ENNReal.ofReal ((S N k om) ^ 2) ∂μ ≤
          ENNReal.ofReal (16 * (1 / 64 : ℝ) ^ k) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hS_lp.integrable_sq
          (.of_forall fun _ ↦ sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal hS_int
      have hmul : ENNReal.ofReal (((1 / 2 : ℝ) ^ k) ^ 2) *
          μ {om : Ω | (1 / 2 : ℝ) ^ k ≤ S N k om} ≤ ENNReal.ofReal (16 * (1 / 64 : ℝ) ^ k) :=
        (mul_le_mul_right (measure_mono hsub) _).trans (hmarkov.trans hlint)
      have hpos : (0 : ℝ) < ((1 / 2 : ℝ) ^ k) ^ 2 := by positivity
      have hne0 : ENNReal.ofReal (((1 / 2 : ℝ) ^ k) ^ 2) ≠ 0 := by positivity
      have hne_top : ENNReal.ofReal (((1 / 2 : ℝ) ^ k) ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
      rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl hne_top),
        ← ENNReal.ofReal_div_of_pos hpos] at hmul
      refine hmul.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
      have hdiv : ((1 / 64 : ℝ) ^ k) / (((1 / 2 : ℝ) ^ k) ^ 2) = (1 / 16 : ℝ) ^ k := by
        rw [← pow_mul, mul_comm k 2, pow_mul, ← div_pow]; norm_num
      rw [mul_div_assoc, hdiv]
    have hne_top_bound : ∑' k : ℕ, (if k < N then (1 : ℝ≥0∞) else
        ENNReal.ofReal (16 * (1 / 16 : ℝ) ^ k)) ≠ ⊤ := by
      have hle_sum : ∀ k : ℕ, (if k < N then (1 : ℝ≥0∞) else
          ENNReal.ofReal (16 * (1 / 16 : ℝ) ^ k)) ≤
          (if k < N then (1 : ℝ≥0∞) else 0) + ENNReal.ofReal (16 * (1 / 16 : ℝ) ^ k) := by
        intro k; split_ifs <;> simp
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle_sum)
      rw [Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]
      refine ENNReal.add_ne_top.mpr ⟨?_, ?_⟩
      · have hfin : (∑' k : ℕ, if k < N then (1 : ℝ≥0∞) else 0) =
            ∑ k ∈ Finset.range N, if k < N then (1 : ℝ≥0∞) else 0 :=
          tsum_eq_sum fun k hk ↦ ite_eq_right (by simpa [Finset.mem_range] using hk)
        rw [hfin]
        exact (ENNReal.sum_lt_top.mpr fun k _ ↦ by split_ifs <;> simp).ne
      · have hgeo : Summable (fun k : ℕ ↦ 16 * (1 / 16 : ℝ) ^ k) :=
          (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 16
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hgeo]
        exact ENNReal.ofReal_ne_top
    refine ne_top_of_le_ne_top hne_top_bound (tsum_le_tsum fun k ↦ ?_)
    by_cases hk : k < N
    · rw [ite_eq_left hk]; exact prob_le_one
    · rw [ite_eq_right hk]; exact hμ_le k (not_lt.mp hk)
  let G : Set Ω := ⋂ N : ℕ, (limsup (E N) atTop)ᶜ
  have hG_meas : MeasurableSet G := by
    refine MeasurableSet.iInter fun N ↦ MeasurableSet.compl ?_
    rw [limsup_eq_iInf_iSup_of_nat]
    simpa only [iInf_eq_iInter, iSup_eq_iUnion] using
      MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun i ↦
        MeasurableSet.iUnion fun _ ↦ hE_meas N i
  have hG_ae : ∀ᵐ om ∂μ, om ∈ G := by
    rw [ae_iff]
    have hcompl : {om : Ω | om ∉ G} = ⋃ N : ℕ, limsup (E N) atTop := by
      ext om; simp [G]
    rw [hcompl]
    exact measure_iUnion_null hE_null
  let B' : ℝ≥0 → Ω → ℝ := fun t om ↦ if om ∈ G then limUnder atTop (fun k ↦ M k t om) else 0
  have hG_conv : ∀ om ∈ G, ∀ N : ℕ,
      ∃ K : ℕ, ∀ k ≥ K, ∀ t ∈ Icc (0 : ℝ≥0) (N : ℝ≥0),
        |M (k + 1) t om - M k t om| ≤ (1 / 2 : ℝ) ^ k := by
    intro om hom N
    have hnot : om ∉ limsup (E N) atTop := (mem_iInter.mp hom N)
    simp only [limsup_eq_iInf_iSup_of_nat, iInf_eq_iInter, iSup_eq_iUnion, mem_iInter] at hnot
    obtain ⟨K, hK⟩ := not_forall.mp hnot
    refine ⟨K, fun k hk t ht ↦ ?_⟩
    have hnotE : om ∉ E N k := fun hmem ↦ hK (mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hk, hmem⟩⟩)
    have hlt : S N k om < (1 / 2 : ℝ) ^ k :=
      not_le.mp fun hle ↦ hnotE (hE_sub N k hle)
    have hbdd : BddAbove ((fun s : ℝ≥0 ↦ |M (k + 1) s om - M k s om|) '' Icc 0 (N : ℝ≥0)) :=
      (isCompact_Icc.image ((hMc (k + 1) om).sub (hMc k om)).abs).bddAbove
    exact (le_csSup hbdd ⟨t, ht, rfl⟩).trans hlt.le
  have hG_unif : ∀ om ∈ G, ∀ N : ℕ,
      TendstoUniformlyOn (fun k t ↦ M k t om) (fun t ↦ B' t om) atTop
        (Icc (0 : ℝ≥0) (N : ℝ≥0)) := by
    intro om hom N
    obtain ⟨K, hK⟩ := hG_conv om hom N
    have hgeom : ∀ k ≥ K, ∀ m ≥ k, ∀ t ∈ Icc (0 : ℝ≥0) (N : ℝ≥0),
        |M m t om - M k t om| ≤ 2 * (1 / 2 : ℝ) ^ k := by
      intro k hk m hkm t ht
      have htel : M m t om - M k t om =
          ∑ j ∈ Finset.Ico k m, (M (j + 1) t om - M j t om) :=
        (Finset.sum_Ico_sub (fun j ↦ M j t om) hkm).symm
      rw [htel]
      have hsum_le : |∑ j ∈ Finset.Ico k m, (M (j + 1) t om - M j t om)| ≤
          ∑ j ∈ Finset.Ico k m, (1 / 2 : ℝ) ^ j :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j hj ↦ hK j (hk.trans (Finset.mem_Ico.mp hj).1) t ht)
      have hgeo_le : ∑ j ∈ Finset.Ico k m, (1 / 2 : ℝ) ^ j ≤ 2 * (1 / 2 : ℝ) ^ k := by
        have hsub : Finset.Ico k m = (Finset.range (m - k)).image (fun r ↦ k + r) := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
          constructor
          · intro ⟨h1, h2⟩; exact ⟨j - k, by omega, by omega⟩
          · rintro ⟨r, hr, rfl⟩; omega
        rw [hsub, Finset.sum_image (fun _ _ _ _ h ↦ Nat.add_left_cancel h)]
        have hfac : ∑ r ∈ Finset.range (m - k), (1 / 2 : ℝ) ^ (k + r) =
            (1 / 2 : ℝ) ^ k * ∑ r ∈ Finset.range (m - k), (1 / 2 : ℝ) ^ r := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ pow_add _ _ _
        rw [hfac, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        have hle2 : ((1 / 2 : ℝ) ^ (m - k) - 1) / (1 / 2 - 1) ≤ 2 := by
          have heq : ((1 / 2 : ℝ) ^ (m - k) - 1) / (1 / 2 - 1) =
              2 - 2 * (1 / 2 : ℝ) ^ (m - k) := by ring
          have hnn : 0 ≤ (1 / 2 : ℝ) ^ (m - k) := by positivity
          linarith
        nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k by positivity]
      exact hsum_le.trans hgeo_le
    have hpt_tend : ∀ t ∈ Icc (0 : ℝ≥0) (N : ℝ≥0),
        Tendsto (fun k ↦ M k t om) atTop (𝓝 (B' t om)) := by
      intro t ht
      have hcauchy : CauchySeq (fun k ↦ M k t om) := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        obtain ⟨K', hK'⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 4 by positivity)
          (show (1 / 2 : ℝ) < 1 by norm_num)
        refine ⟨max K K', fun m hm n hn ↦ ?_⟩
        rw [Real.dist_eq]
        have h1 := hgeom (max K K') (le_max_left _ _) m hm t ht
        have h2 := hgeom (max K K') (le_max_left _ _) n hn t ht
        have h3 : (1 / 2 : ℝ) ^ max K K' ≤ (1 / 2 : ℝ) ^ K' :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (le_max_right _ _)
        calc |M m t om - M n t om|
            ≤ |M m t om - M (max K K') t om| + |M n t om - M (max K K') t om| := by
              rw [show M m t om - M n t om = (M m t om - M (max K K') t om) -
                (M n t om - M (max K K') t om) by ring]
              exact abs_sub _ _
          _ ≤ 2 * (1 / 2 : ℝ) ^ max K K' + 2 * (1 / 2 : ℝ) ^ max K K' := add_le_add h1 h2
          _ < ε := by linarith
      simpa only [B', ite_eq_left hom] using hcauchy.tendsto_limUnder
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨K', hK'⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 4 by positivity)
      (show (1 / 2 : ℝ) < 1 by norm_num)
    refine Filter.eventually_atTop.mpr ⟨max K K', fun k hk t ht ↦ ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    have hle : |M k t om - B' t om| ≤ 2 * (1 / 2 : ℝ) ^ k := by
      have htend_abs : Tendsto (fun m ↦ |M m t om - M k t om|) atTop (𝓝 |B' t om - M k t om|) :=
        ((hpt_tend t ht).sub_const (M k t om)).abs
      rw [abs_sub_comm]
      exact le_of_tendsto htend_abs
        (Filter.eventually_atTop.mpr
          ⟨k, fun m hkm ↦ hgeom k ((le_max_left _ _).trans hk) m hkm t ht⟩)
    have hpow : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ K' :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) ((le_max_right _ _).trans hk)
    linarith
  have hB'm : ∀ t : ℝ≥0, Measurable (B' t) := fun t ↦
    ((StronglyMeasurable.limUnder fun k ↦ (hMm k t).stronglyMeasurable).measurable).ite
      hG_meas measurable_const
  refine ⟨B', ?_, hB'm, ?_⟩
  · intro om
    by_cases hom : om ∈ G
    · rw [continuous_iff_continuousAt]
      intro t
      let N : ℕ := ⌊(t : ℝ)⌋₊ + 1
      have hcontOn : ContinuousOn (fun s : ℝ≥0 ↦ B' s om) (Icc 0 (N : ℝ≥0)) :=
        (hG_unif om hom N).continuousOn (.of_forall fun k ↦ (hMc k om).continuousOn)
      have hmem : Icc (0 : ℝ≥0) (N : ℝ≥0) ∈ 𝓝 t := by
        refine mem_of_superset (Iio_mem_nhds (show t < (N : ℝ≥0) from ?_))
          (fun s hs ↦ ⟨zero_le, le_of_lt hs⟩)
        exact_mod_cast Nat.lt_floor_add_one (t : ℝ)
      exact hcontOn.continuousAt hmem
    · have h0 : (fun t : ℝ≥0 ↦ B' t om) = fun _ ↦ 0 := funext fun t ↦ by simp [B', hom]
      rw [h0]; exact continuous_const
  · intro t
    let N : ℕ := ⌊(t : ℝ)⌋₊ + 1
    have htN : t ≤ (N : ℝ≥0) := by exact_mod_cast (Nat.lt_floor_add_one (t : ℝ)).le
    have hlim_ae : ∀ᵐ om ∂μ, Tendsto (fun k ↦ (B t om - M k t om) ^ 2) atTop
        (𝓝 ((B t om - B' t om) ^ 2)) := by
      filter_upwards [hG_ae] with om hom
      have hpt := (hG_unif om hom N).tendsto_at ⟨zero_le, htN⟩
      exact (tendsto_const_nhds.sub hpt).pow 2
    have hfatou : ∫⁻ om, ENNReal.ofReal ((B t om - B' t om) ^ 2) ∂μ ≤
        liminf (fun k ↦ ∫⁻ om, ENNReal.ofReal ((B t om - M k t om) ^ 2) ∂μ) atTop := by
      have hae : ∀ᵐ om ∂μ, ENNReal.ofReal ((B t om - B' t om) ^ 2) =
          liminf (fun k ↦ ENNReal.ofReal ((B t om - M k t om) ^ 2)) atTop := by
        filter_upwards [hlim_ae] with om hom
        exact ((ENNReal.continuous_ofReal.tendsto _).comp hom).liminf_eq.symm
      rw [lintegral_congr_ae hae]
      exact lintegral_liminf_le' fun k ↦
        (((hB_lp t).sub (hMlp k t)).aestronglyMeasurable.pow 2).aemeasurable.ennreal_ofReal
    have hlim0 : Tendsto (fun k ↦ ∫⁻ om, ENNReal.ofReal ((B t om - M k t om) ^ 2) ∂μ)
        atTop (𝓝 0) := by
      have hgeo0 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((1 / 64 : ℝ) ^ k)) atTop (𝓝 0) := by
        have h1 := (ENNReal.continuous_ofReal.tendsto 0).comp
          (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 64 by norm_num)
            (show (1 / 64 : ℝ) < 1 by norm_num))
        simpa only [Function.comp_def, ENNReal.ofReal_zero] using h1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgeo0
        (.of_forall fun _ ↦ zero_le)
        (Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
      have hint_sq : Integrable (fun om ↦ (B t om - M k t om) ^ 2) μ :=
        ((hB_lp t).sub (hMlp k t)).integrable_sq
      rw [← ofReal_integral_eq_lintegral_ofReal hint_sq (.of_forall fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hBM_le k t (htN.trans (Nat.cast_le.mpr hk)))
    have hzero : ∫⁻ om, ENNReal.ofReal ((B t om - B' t om) ^ 2) ∂μ = 0 :=
      le_antisymm (hfatou.trans_eq hlim0.liminf_eq) zero_le
    have hae0 := (lintegral_eq_zero_iff'
      ((((hB_lp t).aestronglyMeasurable.sub
        (hB'm t).aestronglyMeasurable).pow 2).aemeasurable.ennreal_ofReal)).mp hzero
    filter_upwards [hae0] with om hom
    have hsq0 : (B t om - B' t om) ^ 2 = 0 :=
      le_antisymm (ENNReal.ofReal_eq_zero.mp hom) (sq_nonneg _)
    linarith [sq_eq_zero_iff.mp hsq0]

end MartingaleContinuousModification

section WhiteNoiseAndIntegralContinuity

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}

private lemma memLp_two_rect_Ioc {a b : ℝ} {φ : ℝ → ℝ}
    (hφ : MemLp φ 2 (volume : Measure ℝ)) :
    MemLp (fun z : ℝ × ℝ ↦ if a < z.1 ∧ z.1 ≤ b then φ z.2 else 0) 2
      posHalfLineSpaceTimeMeasure :=
  memLp_two_rect_spaceTime hφ

private lemma integral_sq_rect_Ioc_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {φ : ℝ → ℝ} (_hφ : MemLp φ 2 (volume : Measure ℝ)) :
    ∫ z : ℝ × ℝ,
      ((if 0 < z.1 ∧ z.1 ≤ a then φ z.2 else 0) -
        (if 0 < z.1 ∧ z.1 ≤ b then φ z.2 else 0)) ^ 2 ∂posHalfLineSpaceTimeMeasure =
      |a - b| * ∫ y : ℝ, φ y ^ 2 := by
  have hrew : (fun z : ℝ × ℝ ↦
      ((if 0 < z.1 ∧ z.1 ≤ a then φ z.2 else 0) -
        (if 0 < z.1 ∧ z.1 ≤ b then φ z.2 else 0)) ^ 2) =
      fun z ↦ ((Ioc (min a b) (max a b)).indicator (fun _ ↦ (1 : ℝ)) z.1) * φ z.2 ^ 2 := by
    ext z
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab, max_eq_right hab]
      by_cases h1 : 0 < z.1 ∧ z.1 ≤ a
      · have h2 : 0 < z.1 ∧ z.1 ≤ b := ⟨h1.1, h1.2.trans hab⟩
        have hnot : z.1 ∉ Ioc a b := fun h ↦ not_lt.mpr h1.2 h.1
        rw [ite_eq_left h1, ite_eq_left h2, sub_self, zero_pow two_ne_zero,
          indicator_of_notMem hnot, zero_mul]
      · by_cases h2 : a < z.1 ∧ z.1 ≤ b
        · have h3 : 0 < z.1 ∧ z.1 ≤ b := ⟨ha.trans_lt h2.1, h2.2⟩
          rw [ite_eq_right h1, ite_eq_left h3, zero_sub, neg_sq,
            indicator_of_mem (mem_Ioc.mpr h2), one_mul]
        · have hnot : z.1 ∉ Ioc a b := fun h ↦ h2 (mem_Ioc.mp h)
          have h3 : ¬ (0 < z.1 ∧ z.1 ≤ b) := fun h ↦
            (le_or_gt z.1 a).elim (fun hle ↦ h1 ⟨h.1, hle⟩) (fun hgt ↦ h2 ⟨hgt, h.2⟩)
          rw [ite_eq_right h1, ite_eq_right h3, sub_self, zero_pow two_ne_zero,
            indicator_of_notMem hnot, zero_mul]
    · rw [min_eq_right hba, max_eq_left hba]
      by_cases h1 : 0 < z.1 ∧ z.1 ≤ b
      · have h2 : 0 < z.1 ∧ z.1 ≤ a := ⟨h1.1, h1.2.trans hba⟩
        have hnot : z.1 ∉ Ioc b a := fun h ↦ not_lt.mpr h1.2 h.1
        rw [ite_eq_left h2, ite_eq_left h1, sub_self, zero_pow two_ne_zero,
          indicator_of_notMem hnot, zero_mul]
      · by_cases h2 : b < z.1 ∧ z.1 ≤ a
        · have h3 : 0 < z.1 ∧ z.1 ≤ a := ⟨hb.trans_lt h2.1, h2.2⟩
          rw [ite_eq_left h3, ite_eq_right h1, sub_zero,
            indicator_of_mem (mem_Ioc.mpr h2), one_mul]
        · have hnot : z.1 ∉ Ioc b a := fun h ↦ h2 (mem_Ioc.mp h)
          have h3 : ¬ (0 < z.1 ∧ z.1 ≤ a) := fun h ↦
            (le_or_gt z.1 b).elim (fun hle ↦ h1 ⟨h.1, hle⟩) (fun hgt ↦ h2 ⟨hgt, h.2⟩)
          rw [ite_eq_right h3, ite_eq_right h1, sub_self, zero_pow two_ne_zero,
            indicator_of_notMem hnot, zero_mul]
  rw [hrew, posHalfLineSpaceTimeMeasure_def, integral_prod_mul
    (f := (Ioc (min a b) (max a b)).indicator (fun _ ↦ (1 : ℝ))) (g := fun y ↦ φ y ^ 2),
    integral_indicator measurableSet_Ioc, setIntegral_const, Measure.real_def,
    Measure.restrict_apply measurableSet_Ioc,
    inter_eq_self_of_subset_left (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (le_min ha hb))),
    Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr (min_le_max)), smul_eq_mul, mul_one,
    max_sub_min_eq_abs, abs_sub_comm]

/-- **Continuous modification of white-noise time marginals**: for any space-time white noise $W'$
and $\varphi \in L^2(\mathbb{R})$, the process $t \mapsto W'(\mathbf{1}_{(0, t]} \otimes \varphi)$
admits an everywhere-continuous measurable modification on $\mathbb{R}_{\ge 0}$. -/
theorem exists_continuous_mod_whiteNoise_time {Ω' : Type*} [MeasurableSpace Ω']
    {μ' : Measure Ω'} {W' : (ℝ × ℝ → ℝ) → Ω' → ℝ}
    (hW' : IsLineSpaceTimeWhiteNoise μ' W') (hW'm : ∀ ψ : ℝ × ℝ → ℝ, Measurable (W' ψ))
    {φ : ℝ → ℝ} (hφ : MemLp φ 2 (volume : Measure ℝ)) :
    ∃ X : ℝ≥0 → Ω' → ℝ,
      (∀ om', Continuous (fun t : ℝ≥0 ↦ X t om')) ∧
      (∀ t : ℝ≥0, Measurable (X t)) ∧
      (∀ t : ℝ≥0, X t =ᵐ[μ'] W' (fun z ↦ if 0 < z.1 ∧ z.1 ≤ (t : ℝ) then φ z.2 else 0)) := by
  classical
  have : IsProbabilityMeasure μ' := hW'.isProbabilityMeasure
  let Iφ : ℝ := ∫ y : ℝ, φ y ^ 2
  have hIφ_nn : 0 ≤ Iφ := integral_nonneg fun _ ↦ sq_nonneg _
  have hpiece : ∀ N : ℕ, ∃ Y : Ω' → C(Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1, ℝ),
      Measurable Y ∧
      ∀ p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1,
        (fun om' ↦ Y om' p) =ᵐ[μ']
          W' (fun z ↦ if 0 < z.1 ∧ z.1 ≤ ((N + 1 : ℕ) : ℝ) * p.1.val then φ z.2 else 0) := by
    intro N
    let XN : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → Ω' → ℝ := fun p ↦
      W' (fun z ↦ if 0 < z.1 ∧ z.1 ≤ ((N + 1 : ℕ) : ℝ) * p.1.val then φ z.2 else 0)
    let AN : ℝ := gaussEvenMoment 3 * (((N + 1 : ℕ) : ℝ) * Iφ) ^ 3
    have hAN_nn : 0 ≤ AN := mul_nonneg (gaussEvenMoment_pos 3).le (by positivity)
    obtain ⟨Y, hYm, hYae, _⟩ := exists_continuous_modification_unitSquare (μ := μ') (m := 3)
      (by omega) (q := 3) (by norm_num) hAN_nn (X := XN)
      (fun p ↦ hW'm _)
      (fun p ↦ hW'.memLp_nat (memLp_two_rect_Ioc hφ) 6)
      (fun p₁ p₂ ↦ by
        dsimp only [XN]
        let f₁ : ℝ × ℝ → ℝ :=
          fun z ↦ if 0 < z.1 ∧ z.1 ≤ ((N + 1 : ℕ) : ℝ) * p₁.1.val then φ z.2 else 0
        let f₂ : ℝ × ℝ → ℝ :=
          fun z ↦ if 0 < z.1 ∧ z.1 ≤ ((N + 1 : ℕ) : ℝ) * p₂.1.val then φ z.2 else 0
        have hf₁ : MemLp f₁ 2 posHalfLineSpaceTimeMeasure :=
          memLp_two_rect_Ioc (a := 0) (b := ((N + 1 : ℕ) : ℝ) * p₁.1.val) hφ
        have hf₂ : MemLp f₂ 2 posHalfLineSpaceTimeMeasure :=
          memLp_two_rect_Ioc (a := 0) (b := ((N + 1 : ℕ) : ℝ) * p₂.1.val) hφ
        have hsub_ae := hW'.map_sub hf₁ hf₂
        have heq_int : ∫ om', (W' f₁ om' - W' f₂ om') ^ (2 * 3) ∂μ' =
            ∫ om', (W' (f₁ - f₂) om') ^ (2 * 3) ∂μ' :=
          integral_congr_ae (hsub_ae.mono fun om' hom' ↦ by dsimp only; rw [hom', Pi.sub_apply])
        rw [heq_int, hW'.integral_pow_even (hf₁.sub hf₂) 3]
        have hsq_eq : ∫ z, (f₁ z - f₂ z) ^ 2 ∂posHalfLineSpaceTimeMeasure =
            ((N + 1 : ℕ) : ℝ) * |p₁.1.val - p₂.1.val| * Iφ := by
          rw [integral_sq_rect_Ioc_sub (mul_nonneg (Nat.cast_nonneg _) p₁.1.property.1)
            (mul_nonneg (Nat.cast_nonneg _) p₂.1.property.1) hφ, ← mul_sub, abs_mul,
            abs_of_nonneg (Nat.cast_nonneg (N + 1))]
        have hpow_eq : (∫ z, ((f₁ - f₂) z) ^ 2 ∂posHalfLineSpaceTimeMeasure) ^ 3 =
            (((N + 1 : ℕ) : ℝ) * Iφ) ^ 3 * |p₁.1.val - p₂.1.val| ^ 3 := by
          simp only [Pi.sub_apply]; rw [hsq_eq]; ring
        rw [hpow_eq, ← mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hAN_nn
        have hle_abs : |p₁.1.val - p₂.1.val| ≤ |p₁.1.val - p₂.1.val| + |p₁.2.val - p₂.2.val| :=
          le_add_of_nonneg_right (abs_nonneg _)
        rw [show (|p₁.1.val - p₂.1.val| + |p₁.2.val - p₂.2.val|) ^ (3 : ℝ) =
            (|p₁.1.val - p₂.1.val| + |p₁.2.val - p₂.2.val|) ^ (3 : ℕ) by
          exact_mod_cast Real.rpow_natCast _ 3]
        exact pow_le_pow_left₀ (abs_nonneg _) hle_abs 3)
    exact ⟨Y, hYm, hYae⟩
  choose Y hYm hYae using hpiece
  let z0 : Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let fN : ℕ → Ω' → ℝ → ℝ := fun N om' t ↦
    Y N om' (⟨min 1 (max 0 (t / ((N + 1 : ℕ) : ℝ))),
      le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩, z0)
  have hfN_cont : ∀ N om', Continuous (fN N om') := fun N om' ↦ by
    refine (Y N om').continuous.comp (Continuous.prodMk ?_ continuous_const)
    exact Continuous.subtype_mk
      (continuous_const.min (continuous_const.max (continuous_id.div_const _))) _
  have hfN_meas : ∀ N t, Measurable (fun om' ↦ fN N om' t) := fun N t ↦
    (continuous_eval_const _).measurable.comp (hYm N)
  have hfN_ae : ∀ N t, 0 ≤ t → t ≤ ((N + 1 : ℕ) : ℝ) →
      (fun om' ↦ fN N om' t) =ᵐ[μ']
        W' (fun z ↦ if 0 < z.1 ∧ z.1 ≤ t then φ z.2 else 0) := by
    intro N t ht0 htN
    have hdiv_mem : t / ((N + 1 : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg ht0 (by positivity), (div_le_one (by positivity)).mpr htN⟩
    have hpt : (⟨min 1 (max 0 (t / ((N + 1 : ℕ) : ℝ))),
        le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩ : Icc (0 : ℝ) 1) =
        ⟨t / ((N + 1 : ℕ) : ℝ), hdiv_mem⟩ :=
      Subtype.ext (by simp only [max_eq_right hdiv_mem.1, min_eq_right hdiv_mem.2])
    have hmul : ((N + 1 : ℕ) : ℝ) * (t / ((N + 1 : ℕ) : ℝ)) = t :=
      mul_div_cancel₀ t (by positivity)
    simpa only [fN, hpt, hmul] using hYae N (⟨t / ((N + 1 : ℕ) : ℝ), hdiv_mem⟩, z0)
  let badPair : ℕ → ℚ → Set Ω' := fun N q ↦
    if 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ ((N + 1 : ℕ) : ℝ) then
      {om' : Ω' | fN N om' (q : ℝ) ≠ fN (N + 1) om' (q : ℝ)} else ∅
  have hbad_meas : ∀ N q, MeasurableSet (badPair N q) := fun N q ↦ by
    dsimp only [badPair]; split_ifs
    · exact (measurableSet_eq_fun (hfN_meas N (q : ℝ)) (hfN_meas (N + 1) (q : ℝ))).compl
    · exact MeasurableSet.empty
  have hbad_null : ∀ N q, μ' (badPair N q) = 0 := fun N q ↦ by
    dsimp only [badPair]
    by_cases hq : 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ ((N + 1 : ℕ) : ℝ)
    · rw [ite_eq_left hq]
      have h1 := hfN_ae N (q : ℝ) hq.1 hq.2
      have h2 := hfN_ae (N + 1) (q : ℝ) hq.1 (hq.2.trans (by exact_mod_cast Nat.le_succ (N + 1)))
      exact ae_iff.mp (h1.trans h2.symm)
    · rw [ite_eq_right hq, measure_empty]
  let G : Set Ω' := (⋃ N : ℕ, ⋃ q : ℚ, badPair N q)ᶜ
  have hG_meas : MeasurableSet G :=
    (MeasurableSet.iUnion fun N ↦ MeasurableSet.iUnion fun q ↦ hbad_meas N q).compl
  have hG_ae : ∀ᵐ om' ∂μ', om' ∈ G := by
    rw [ae_iff]
    have hcompl : {a : Ω' | a ∉ G} = ⋃ N : ℕ, ⋃ q : ℚ, badPair N q := by ext om'; simp [G]
    rw [hcompl]
    exact measure_iUnion_null fun N ↦ measure_iUnion_null fun q ↦ hbad_null N q
  have hG_agree : ∀ om' ∈ G, ∀ N : ℕ, ∀ t ∈ Icc (0 : ℝ) ((N + 1 : ℕ) : ℝ),
      fN N om' t = fN (N + 1) om' t := by
    intro om' hom' N t ht
    have hclosed : IsClosed {s : ℝ | fN N om' s = fN (N + 1) om' s} :=
      isClosed_eq (hfN_cont N om') (hfN_cont (N + 1) om')
    have hq_eq : ∀ q : ℚ, (q : ℝ) ∈ Icc (0 : ℝ) ((N + 1 : ℕ) : ℝ) →
        fN N om' (q : ℝ) = fN (N + 1) om' (q : ℝ) := by
      intro q hq
      by_contra hne
      have hmem : om' ∈ badPair N q := by
        dsimp only [badPair]; rw [ite_eq_left (mem_Icc.mp hq)]; exact hne
      exact hom' (mem_iUnion.mpr ⟨N, mem_iUnion.mpr ⟨q, hmem⟩⟩)
    have ht_cl : t ∈ closure {s : ℝ | fN N om' s = fN (N + 1) om' s} := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      let a : ℝ := max 0 (t - ε / 2)
      let b : ℝ := min ((N + 1 : ℕ) : ℝ) (t + ε / 2)
      have hab : a < b := by
        dsimp only [a, b]
        rw [max_lt_iff, lt_min_iff, lt_min_iff]
        exact ⟨⟨hpos, by linarith [ht.1]⟩, ⟨by linarith [ht.2], by linarith⟩⟩
      obtain ⟨q, haq, hqb⟩ := exists_rat_btwn hab
      have hq_mem : (q : ℝ) ∈ Icc (0 : ℝ) ((N + 1 : ℕ) : ℝ) :=
        ⟨(le_max_left _ _).trans haq.le, hqb.le.trans (min_le_left _ _)⟩
      refine ⟨(q : ℝ), hq_eq q hq_mem, ?_⟩
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hqb, min_le_right ((N + 1 : ℕ) : ℝ) (t + ε / 2)],
        by linarith [haq, le_max_right (0 : ℝ) (t - ε / 2)]⟩
    rwa [hclosed.closure_eq] at ht_cl
  have hG_agree_le : ∀ om' ∈ G, ∀ {M N : ℕ}, M ≤ N → ∀ t ∈ Icc (0 : ℝ) ((M + 1 : ℕ) : ℝ),
      fN M om' t = fN N om' t := by
    intro om' hom' M N hMN t ht
    induction hMN with
    | refl => rfl
    | @step K hMK ih =>
      have htK : t ∈ Icc (0 : ℝ) ((K + 1 : ℕ) : ℝ) :=
        ⟨ht.1, ht.2.trans (by exact_mod_cast Nat.add_le_add_right hMK 1)⟩
      exact ih.trans (hG_agree om' hom' K t htK)
  let X : ℝ≥0 → Ω' → ℝ := fun t om' ↦ if om' ∈ G then fN ⌊(t : ℝ)⌋₊ om' (t : ℝ) else 0
  refine ⟨X, ?_, ?_, ?_⟩
  · intro om'
    by_cases hom' : om' ∈ G
    · rw [continuous_iff_continuousAt]
      intro t
      let N : ℕ := ⌊(t : ℝ)⌋₊ + 1
      have hloc : (fun s : ℝ≥0 ↦ X s om') =ᶠ[𝓝 t] fun s : ℝ≥0 ↦ fN N om' (s : ℝ) := by
        filter_upwards [Iio_mem_nhds
          (show t < (N : ℝ≥0) by exact_mod_cast Nat.lt_floor_add_one (t : ℝ))] with s hs
        have hs_lt : (s : ℝ) < (N : ℝ) := by exact_mod_cast hs
        have hfl_le : ⌊(s : ℝ)⌋₊ ≤ N :=
          Nat.floor_le_of_le (by exact_mod_cast hs_lt.le)
        have hs_mem : (s : ℝ) ∈ Icc (0 : ℝ) ((⌊(s : ℝ)⌋₊ + 1 : ℕ) : ℝ) :=
          ⟨s.coe_nonneg, by push_cast; exact (Nat.lt_floor_add_one (s : ℝ)).le⟩
        simp only [X, ite_eq_left hom']
        exact hG_agree_le om' hom' hfl_le (s : ℝ) hs_mem
      exact (((hfN_cont N om').comp NNReal.continuous_coe).continuousAt).congr hloc.symm
    · have h0 : (fun t : ℝ≥0 ↦ X t om') = fun _ ↦ 0 := funext fun t ↦ by simp [X, hom']
      rw [h0]; exact continuous_const
  · intro t
    exact (hfN_meas ⌊(t : ℝ)⌋₊ (t : ℝ)).ite hG_meas measurable_const
  · intro t
    filter_upwards [hG_ae, hfN_ae ⌊(t : ℝ)⌋₊ (t : ℝ) t.coe_nonneg
      (by push_cast; exact (Nat.lt_floor_add_one (t : ℝ)).le)] with om' hom' hf
    simpa only [X, ite_eq_left hom'] using hf

/-- Multiplication by $\mathbf{1}_{\{r \le t\}}$ preserves `lineWalshPredictableSubspace`. -/
lemma walshMulBddL2_Iic_mem_predictable [IsProbabilityMeasure μ] {T : ℝ}
    (t : ℝ) (u : lineWalshPredictableSubspace μ ℱ T) :
    walshMulBddL2 (memLp_top_Iic_spaceTime (μ := μ) t) u.val ∈
      lineWalshPredictableSubspace μ ℱ T := by
  have hpred := isLinePredictableWalshIntegrand_restrict_Iic t
    (isLinePredictableWalshIntegrand_curry_coe u)
  have heq : walshMulBddL2 (memLp_top_Iic_spaceTime (μ := μ) t) u.val = hpred.memLp.toLp _ := by
    refine Lp.ext ?_
    filter_upwards [walshMulBddL2_coeFn_ae (memLp_top_Iic_spaceTime (μ := μ) t) u.val,
      hpred.memLp.coeFn_toLp] with p h1 h2
    rw [h1, h2]
    change (if p.1.1 ≤ t then (1 : ℝ) else 0) * (u.val : (ℝ × ℝ) × Ω → ℝ) p =
      if p.1.1 ≤ t then (u.val : (ℝ × ℝ) × Ω → ℝ) p else 0
    by_cases hp : p.1.1 ≤ t <;> simp [hp]
  rw [heq]; exact hpred.choose_spec

/-- **Continuous modification of Walsh-integral time trajectories**: for any predictable integrand
$u \in \mathcal{P}_T$ on the lifted space $(\Omega \times \Omega', \mu \otimes \mu')$ integrated
against a lifted causal white noise $W_{\mathrm{lift}}(\psi)(p) = W'(\psi)(p.2)$, the process
$t \mapsto J'(\mathbf{1}_{\{r \le t\}} u)$ admits a globally continuous measurable modification. -/
theorem exists_continuous_mod_walsh_time {Ω' : Type*} [mΩ' : MeasurableSpace Ω']
    [IsProbabilityMeasure μ] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {ℱ' : Filtration ℝ mΩ'} {T : ℝ} {W' : (ℝ × ℝ → ℝ) → Ω' → ℝ}
    (hW' : IsLineSpaceTimeWhiteNoise μ' W') (hW'm : ∀ ψ : ℝ × ℝ → ℝ, Measurable (W' ψ))
    {J' : (ℝ × ℝ → Ω × Ω' → ℝ) → Ω × Ω' → ℝ}
    (hJ' : IsLineWalshIntegralFor (μ.prod μ') (prodFiltration ℱ ℱ') T (fun ψ p ↦ W' ψ p.2) J')
    (u : lineWalshPredictableSubspace (μ.prod μ') (prodFiltration ℱ ℱ') T) :
    ∃ B : ℝ≥0 → Ω × Ω' → ℝ,
      (∀ p, Continuous (fun t : ℝ≥0 ↦ B t p)) ∧
      (∀ t : ℝ≥0, Measurable (B t)) ∧
      (∀ t : ℝ≥0, B t =ᵐ[μ.prod μ']
        (hJ'.toLpIsometry ⟨walshMulBddL2 (memLp_top_Iic_spaceTime (μ := μ.prod μ') (t : ℝ)) u.val,
          walshMulBddL2_Iic_mem_predictable (t : ℝ) u⟩ : Ω × Ω' → ℝ)) := by
  classical
  let μp := μ.prod μ'
  let ℱp := prodFiltration ℱ ℱ'
  let ν := posHalfLineSpaceTimeMeasure
  let P := lineWalshPredictableSubspace μp ℱp T
  let trunc : ℝ≥0 → P → P := fun t v ↦
    ⟨walshMulBddL2 (memLp_top_Iic_spaceTime (μ := μp) (t : ℝ)) v.val,
      walshMulBddL2_Iic_mem_predictable (t : ℝ) v⟩
  have hmart_of_ae : ∀ (v : P) (X : ℝ≥0 → Ω × Ω' → ℝ),
      (∀ t, Measurable (X t)) →
      (∀ t, X t =ᵐ[μp] (hJ'.toLpIsometry (trunc t v) : Ω × Ω' → ℝ)) →
      (∀ t, MemLp (X t) 2 μp) ∧ Martingale X (nnrealAugFiltration ℱp μp) μp := by
    intro v X hXm hXae
    have hXlp : ∀ t, MemLp (X t) 2 μp := fun t ↦
      (Lp.memLp (hJ'.toLpIsometry (trunc t v))).ae_eq (hXae t).symm
    refine ⟨hXlp, martingale_nnrealAugFiltration_of_isAeMartingale hXm
      (fun t ↦ (hXlp t).integrable one_le_two) (fun t ↦ ?_) (fun s t hst ↦ ?_)⟩
    · have hpred := isLinePredictableWalshIntegrand_restrict_Iic (t : ℝ)
        (isLinePredictableWalshIntegrand_curry_coe v)
      obtain ⟨Y, hYm, hYae⟩ := hJ'.adapted_restrict t.coe_nonneg
        (isLinePredictableWalshIntegrand_curry_coe v)
      have hJv : (hJ'.toLpIsometry (trunc t v) : Ω × Ω' → ℝ) =ᵐ[μp]
          J' (fun z p ↦ if z.1 ≤ (t : ℝ) then (v.val : (ℝ × ℝ) × Ω × Ω' → ℝ) (z, p) else 0) := by
        have hsub : trunc t v = ⟨hpred.memLp.toLp _, hpred.choose_spec⟩ := by
          refine Subtype.ext (Lp.ext ?_)
          filter_upwards [walshMulBddL2_coeFn_ae (memLp_top_Iic_spaceTime (μ := μp) (t : ℝ)) v.val,
            hpred.memLp.coeFn_toLp] with q h1 h2
          rw [h1, h2]
          change (if q.1.1 ≤ (t : ℝ) then (1 : ℝ) else 0) * (v.val : (ℝ × ℝ) × Ω × Ω' → ℝ) q =
            if q.1.1 ≤ (t : ℝ) then (v.val : (ℝ × ℝ) × Ω × Ω' → ℝ) q else 0
          by_cases hq : q.1.1 ≤ (t : ℝ) <;> simp [hq]
        rw [hsub]
        exact hJ'.toLpIsometry_coeFn_ae hpred.memLp hpred.choose_spec
      exact ⟨Y, hYm, (hXae t).trans (hJv.trans hYae)⟩
    · refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱp.le (s : ℝ))
        ((hXlp t).integrable one_le_two)
        (fun _ _ _ ↦ ((hXlp s).integrable one_le_two).integrableOn) (fun A hA _ ↦ ?_)
        ?_).symm
      · have hpred_diff := isLinePredictableWalshIntegrand_restrict_Ioi (s : ℝ)
          (isLinePredictableWalshIntegrand_restrict_Iic (t : ℝ)
            (isLinePredictableWalshIntegrand_curry_coe v))
        have hdiff_ae : (fun p ↦ X t p - X s p) =ᵐ[μp]
            J' (fun z p ↦ if (s : ℝ) < z.1 then
              (if z.1 ≤ (t : ℝ) then (v.val : (ℝ × ℝ) × Ω × Ω' → ℝ) (z, p) else 0) else 0) := by
          have hsub_lp : trunc t v - trunc s v =
              ⟨hpred_diff.memLp.toLp _, hpred_diff.choose_spec⟩ := by
            refine Subtype.ext (Lp.ext ?_)
            filter_upwards [Lp.coeFn_sub (trunc t v).val (trunc s v).val,
              walshMulBddL2_coeFn_ae (memLp_top_Iic_spaceTime (μ := μp) (t : ℝ)) v.val,
              walshMulBddL2_coeFn_ae (memLp_top_Iic_spaceTime (μ := μp) (s : ℝ)) v.val,
              hpred_diff.memLp.coeFn_toLp] with q hsub ht_ae hs_ae hp_ae
            change (((trunc t v).val -
                (trunc s v).val : Lp ℝ 2 (ν.prod μp)) : (ℝ × ℝ) × Ω × Ω' → ℝ) q
              = _
            rw [hsub, Pi.sub_apply, ht_ae, hs_ae, hp_ae]
            change (if q.1.1 ≤ (t : ℝ) then (1 : ℝ) else 0) * (v.val : (ℝ × ℝ) × Ω × Ω' → ℝ) q -
                (if q.1.1 ≤ (s : ℝ) then (1 : ℝ) else 0) * (v.val : (ℝ × ℝ) × Ω × Ω' → ℝ) q =
              if (s : ℝ) < q.1.1 then
                (if q.1.1 ≤ (t : ℝ) then (v.val : (ℝ × ℝ) × Ω × Ω' → ℝ) q else 0) else 0
            by_cases hqs : q.1.1 ≤ (s : ℝ)
            · have hqt : q.1.1 ≤ (t : ℝ) := hqs.trans (NNReal.coe_le_coe.mpr hst)
              simp [hqs, hqt, not_lt.mpr hqs]
            · have hsq : (s : ℝ) < q.1.1 := not_le.mp hqs
              by_cases hqt : q.1.1 ≤ (t : ℝ) <;> simp [hqs, hsq, hqt]
          have hlin : hJ'.toLpIsometry (trunc t v) - hJ'.toLpIsometry (trunc s v) =
              hJ'.toLpIsometry (trunc t v - trunc s v) := (map_sub _ _ _).symm
          filter_upwards [hXae t, hXae s,
            Lp.coeFn_sub (hJ'.toLpIsometry (trunc t v)) (hJ'.toLpIsometry (trunc s v)),
            hJ'.toLpIsometry_coeFn_ae hpred_diff.memLp hpred_diff.choose_spec] with p h1 h2 h3 h4
          rw [h1, h2, ← Pi.sub_apply, ← h3, hlin, hsub_lp, h4]; rfl
        have hzero : ∫ p in A, (X t p - X s p) ∂μp = 0 := by
          rw [setIntegral_congr_ae (ℱp.le (s : ℝ) A hA) (hdiff_ae.mono fun _ h _ ↦ h)]
          exact hJ'.setIntegral_future_eq_zero s.coe_nonneg hA hpred_diff
            (fun z p hz ↦ ite_eq_right (not_lt.mpr hz))
        rw [integral_sub ((hXlp t).integrable one_le_two).integrableOn
          ((hXlp s).integrable one_le_two).integrableOn] at hzero
        linarith
      · have hpred := isLinePredictableWalshIntegrand_restrict_Iic (s : ℝ)
          (isLinePredictableWalshIntegrand_curry_coe v)
        obtain ⟨Y, hYm, hYae⟩ := hJ'.adapted_restrict s.coe_nonneg
          (isLinePredictableWalshIntegrand_curry_coe v)
        have hJv : (hJ'.toLpIsometry (trunc s v) : Ω × Ω' → ℝ) =ᵐ[μp]
            J' (fun z p ↦ if z.1 ≤ (s : ℝ) then (v.val : (ℝ × ℝ) × Ω × Ω' → ℝ) (z, p) else 0) := by
          have hsub : trunc s v = ⟨hpred.memLp.toLp _, hpred.choose_spec⟩ := by
            refine Subtype.ext (Lp.ext ?_)
            filter_upwards [walshMulBddL2_coeFn_ae (memLp_top_Iic_spaceTime (μ :=
                μp) (s : ℝ)) v.val,
              hpred.memLp.coeFn_toLp] with q h1 h2
            rw [h1, h2]
            change (if q.1.1 ≤ (s : ℝ) then (1 : ℝ) else 0) * (v.val : (ℝ × ℝ) × Ω × Ω' → ℝ) q =
              if q.1.1 ≤ (s : ℝ) then (v.val : (ℝ × ℝ) × Ω × Ω' → ℝ) q else 0
            by_cases hq : q.1.1 ≤ (s : ℝ) <;> simp [hq]
          rw [hsub]; exact hJ'.toLpIsometry_coeFn_ae hpred.memLp hpred.choose_spec
        exact hYm.stronglyMeasurable.aestronglyMeasurable.congr
          ((hXae s).trans (hJv.trans hYae)).symm
  -- Continuous-modification property on `niceRect` generators, extended to their span
  let NiceSet : Set (Lp ℝ 2 (ν.prod μp)) :=
    {w | ∃ (a b : ℝ) (_ : 0 < a) (_ : a < b) (_ : b ≤ T) (φ : ℝ → ℝ)
      (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) (Y : Ω × Ω' → ℝ)
      (_ : Measurable[ℱp a] Y) (hYinf : MemLp Y ⊤ μp),
      w = (memLp_two_rect_prod (hφ.continuous.memLp_of_hasCompactSupport hsupp) hYinf).toLp
        (fun q : (ℝ × ℝ) × Ω × Ω' ↦ if a < q.1.1 ∧ q.1.1 ≤ b then φ q.1.2 * Y q.2 else 0)}
  have hNice_sub_P : NiceSet ⊆ (P : Set (Lp ℝ 2 (ν.prod μp))) := by
    rintro w ⟨a, b, ha, hab, hb, φ, hφ, hsupp, Y, hYm, hYinf, rfl⟩
    dsimp only [P]; rw [lineWalshPredictableSubspace_def]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span (Or.inr
      ⟨a, b, φ, Y, memLp_two_rect_prod (hφ.continuous.memLp_of_hasCompactSupport hsupp) hYinf,
        ha.le, hab.le, hb, hφ.continuous.memLp_of_hasCompactSupport hsupp, hYm, hYinf, rfl⟩))
  have hspan_sub_P : Submodule.span ℝ NiceSet ≤ P := Submodule.span_le.mpr hNice_sub_P
  have hP_sub_cl : P ≤ (Submodule.span ℝ NiceSet).topologicalClosure := by
    intro w hw
    exact mem_closed_submodule_of_niceRect (Submodule.isClosed_topologicalClosure _)
      (fun a b ha hab hb φ hφ hsupp Y hYm hYinf ↦
        Submodule.le_topologicalClosure (Submodule.span ℝ NiceSet) (Submodule.subset_span
          ⟨a, b, ha, hab, hb, φ, hφ, hsupp, Y, hYm, hYinf, rfl⟩)) hw
  have hspan_cont : ∀ w (hw : w ∈ Submodule.span ℝ NiceSet),
      ∃ M : ℝ≥0 → Ω × Ω' → ℝ,
        (∀ p, Continuous (fun t : ℝ≥0 ↦ M t p)) ∧
        (∀ t : ℝ≥0, Measurable (M t)) ∧
        (∀ t : ℝ≥0, M t =ᵐ[μp]
          (hJ'.toLpIsometry (trunc t ⟨w, hspan_sub_P hw⟩) : Ω × Ω' → ℝ)) := by
    intro w hw
    refine Submodule.span_induction (p := fun w hw ↦
      ∃ M : ℝ≥0 → Ω × Ω' → ℝ,
        (∀ p, Continuous (fun t : ℝ≥0 ↦ M t p)) ∧
        (∀ t : ℝ≥0, Measurable (M t)) ∧
        (∀ t : ℝ≥0, M t =ᵐ[μp]
          (hJ'.toLpIsometry (trunc t ⟨w, hspan_sub_P hw⟩) : Ω × Ω' → ℝ))) ?_ ?_ ?_ ?_ hw
    · rintro w ⟨a, b, ha, hab, hb, φ, hφ, hsupp, Y, hYm, hYinf, rfl⟩
      have hφ_lp : MemLp φ 2 (volume : Measure ℝ) :=
        hφ.continuous.memLp_of_hasCompactSupport hsupp
      obtain ⟨Xφ, hXφc, hXφm, hXφae⟩ := exists_continuous_mod_whiteNoise_time hW' hW'm hφ_lp
      let clamp : ℝ≥0 → ℝ≥0 := fun t ↦
        ⟨min (max (t : ℝ) a) b, le_min (le_max_of_le_right ha.le) (ha.le.trans hab.le)⟩
      have hclamp_c : Continuous clamp := Continuous.nonnegMk
        ((NNReal.continuous_coe.max continuous_const).min continuous_const) _
      let M : ℝ≥0 → Ω × Ω' → ℝ := fun t p ↦
        Y p * (Xφ (clamp t) p.2 - Xφ ⟨a, ha.le⟩ p.2)
      refine ⟨M, fun p ↦ continuous_const.mul
          (((hXφc p.2).comp hclamp_c).sub continuous_const),
        fun t ↦ (hYm.mono (ℱp.le a) le_rfl).mul
          (((hXφm (clamp t)).comp measurable_snd).sub ((hXφm ⟨a, ha.le⟩).comp measurable_snd)),
        fun t ↦ ?_⟩
      let w0 : P := ⟨(memLp_two_rect_prod hφ_lp hYinf).toLp _, hNice_sub_P
        ⟨a, b, ha, hab, hb, φ, hφ, hsupp, Y, hYm, hYinf, rfl⟩⟩
      by_cases hta : (t : ℝ) ≤ a
      · have hcl : clamp t = ⟨a, ha.le⟩ := by
          ext; change min (max (t : ℝ) a) b = a; rw [max_eq_right hta, min_eq_left hab.le]
        have hM0 : M t = 0 := funext fun p ↦ by simp [M, hcl]
        have htr0 : trunc t w0 = 0 := by
          refine Subtype.ext (Lp.ext ?_)
          filter_upwards [walshMulBddL2_coeFn_ae (memLp_top_Iic_spaceTime (μ := μp) (t : ℝ)) w0.val,
            (memLp_two_rect_prod (a := a) (b := b) hφ_lp hYinf).coeFn_toLp,
            Lp.coeFn_zero ℝ 2 (ν.prod μp)] with q h1 h2 h0
          change ((walshMulBddL2 _ w0.val : Lp ℝ 2 (ν.prod μp)) : (ℝ × ℝ) × Ω × Ω' → ℝ) q =
            ((0 : Lp ℝ 2 (ν.prod μp)) : (ℝ × ℝ) × Ω × Ω' → ℝ) q
          rw [h1, h0, Pi.zero_apply, show (w0.val : (ℝ × ℝ) × Ω × Ω' → ℝ) q = _ from h2]
          by_cases hqt : q.1.1 ≤ (t : ℝ)
          · rw [ite_eq_left hqt, ite_eq_right (fun hc ↦ not_lt.mpr (hqt.trans hta) hc.1), mul_zero]
          · rw [ite_eq_right hqt, zero_mul]
        rw [hM0, htr0, map_zero]
        exact (Lp.coeFn_zero ℝ 2 μp).symm
      · have hat : a < (t : ℝ) := not_le.mp hta
        let c : ℝ := min (t : ℝ) b
        have hac : a ≤ c := le_min hat.le hab.le
        have hcT : c ≤ T := (min_le_right _ _).trans hb
        have hcl : (clamp t : ℝ) = c := by
          change min (max (t : ℝ) a) b = min (t : ℝ) b; rw [max_eq_left hat.le]
        have hpred_c : IsLinePredictableWalshIntegrand μp ℱp T
            (fun z p ↦ if a < z.1 ∧ z.1 ≤ c then φ z.2 * Y p else 0) :=
          ⟨memLp_two_rect_prod hφ_lp hYinf, by
            rw [lineWalshPredictableSubspace_def]
            exact Submodule.le_topologicalClosure _ (Submodule.subset_span (Or.inr
              ⟨a, c, φ, Y, memLp_two_rect_prod hφ_lp hYinf, ha.le, hac, hcT, hφ_lp,
                hYm, hYinf, rfl⟩))⟩
        have htr_eq : trunc t w0 = ⟨hpred_c.memLp.toLp _, hpred_c.choose_spec⟩ := by
          refine Subtype.ext (Lp.ext ?_)
          filter_upwards [walshMulBddL2_coeFn_ae (memLp_top_Iic_spaceTime (μ := μp) (t : ℝ)) w0.val,
            (memLp_two_rect_prod hφ_lp hYinf).coeFn_toLp, hpred_c.memLp.coeFn_toLp] with q h1 h2 h3
          change ((walshMulBddL2 _ w0.val : Lp ℝ 2 (ν.prod μp)) : (ℝ × ℝ) × Ω × Ω' → ℝ) q = _
          rw [h1, h3]
          dsimp only [Function.uncurry]
          rw [show (w0.val : (ℝ × ℝ) × Ω × Ω' → ℝ) q = _ from h2]
          by_cases hqt : q.1.1 ≤ (t : ℝ)
          · rw [ite_eq_left hqt, one_mul]
            by_cases hqb : a < q.1.1 ∧ q.1.1 ≤ b
            · rw [ite_eq_left hqb, ite_eq_left ⟨hqb.1, le_min hqt hqb.2⟩]
            · rw [ite_eq_right hqb, ite_eq_right fun hc ↦ hqb ⟨hc.1, hc.2.trans (min_le_right _ _)⟩]
          · rw [ite_eq_right hqt, zero_mul,
              ite_eq_right fun hc ↦ hqt (hc.2.trans (min_le_left _ _))]
        have hJ_rect := hJ'.rect_eq a c ha.le hac hcT φ hφ_lp Y hYm hYinf
        have hW_sub := hW'.map_sub (memLp_two_rect_Ioc (a := 0) (b := c) hφ_lp)
          (memLp_two_rect_Ioc (a := 0) (b := a) hφ_lp)
        have hW_ac : W' (fun z ↦ (if 0 < z.1 ∧ z.1 ≤ c then φ z.2 else 0) -
            (if 0 < z.1 ∧ z.1 ≤ a then φ z.2 else 0)) =ᵐ[μ']
            W' (fun z ↦ if a < z.1 ∧ z.1 ≤ c then φ z.2 else 0) :=
          hW'.ae_eq_of_ae_eq
            ((memLp_two_rect_Ioc hφ_lp).sub (memLp_two_rect_Ioc hφ_lp))
            (memLp_two_rect_Ioc hφ_lp) (.of_forall fun z ↦ by
              dsimp only
              by_cases h1 : 0 < z.1 ∧ z.1 ≤ a
              · rw [ite_eq_left ⟨h1.1, h1.2.trans hac⟩, ite_eq_left h1, sub_self,
                  ite_eq_right fun hc ↦ not_lt.mpr h1.2 hc.1]
              · by_cases h2 : a < z.1 ∧ z.1 ≤ c
                · rw [ite_eq_left ⟨ha.trans h2.1, h2.2⟩, ite_eq_right h1, sub_zero, ite_eq_left h2]
                · have h3 : ¬ (0 < z.1 ∧ z.1 ≤ c) := fun h ↦
                    (le_or_gt z.1 a).elim (fun hle ↦ h1 ⟨h.1, hle⟩) (fun hgt ↦ h2 ⟨hgt, h.2⟩)
                  rw [ite_eq_right h3, ite_eq_right h1, sub_self, ite_eq_right h2])
        have hqmp := measurePreserving_snd (μ := μ) (ν := μ') |>.quasiMeasurePreserving
        rw [htr_eq]
        let ann : ℝ≥0 := ⟨a, ha.le⟩
        filter_upwards [hqmp.ae_eq_comp (hXφae (clamp t)), hqmp.ae_eq_comp (hXφae ann),
          hqmp.ae_eq_comp hW_sub, hqmp.ae_eq_comp hW_ac,
          hJ_rect, hJ'.toLpIsometry_coeFn_ae hpred_c.memLp hpred_c.choose_spec]
          with p h1 h2 h3 h4 h5 h6
        dsimp only [Function.comp_apply, Pi.sub_apply] at h1 h2 h3 h4
        change Y p * (Xφ (clamp t) p.2 - Xφ ann p.2) = _
        have hsub_eq : W' (fun z ↦ if 0 < z.1 ∧ z.1 ≤ c then φ z.2 else 0) p.2 -
            W' (fun z ↦ if 0 < z.1 ∧ z.1 ≤ a then φ z.2 else 0) p.2 =
            W' (fun z ↦ if a < z.1 ∧ z.1 ≤ c then φ z.2 else 0) p.2 := by
          rw [← h3]; exact h4
        rw [h6, h5, h1, h2, hcl]; exact congrArg (Y p * ·) hsub_eq
    · refine ⟨fun _ _ ↦ 0, fun _ ↦ continuous_const, fun _ ↦ measurable_const, fun t ↦ ?_⟩
      have h0 : trunc t ⟨0, hspan_sub_P (Submodule.zero_mem _)⟩ = 0 := Subtype.ext (map_zero _)
      rw [h0, map_zero]; exact (Lp.coeFn_zero ℝ 2 μp).symm
    · rintro w₁ w₂ hw₁ hw₂ ⟨M₁, hc₁, hm₁, hae₁⟩ ⟨M₂, hc₂, hm₂, hae₂⟩
      refine ⟨fun t p ↦ M₁ t p + M₂ t p, fun p ↦ (hc₁ p).add (hc₂ p),
        fun t ↦ (hm₁ t).add (hm₂ t), fun t ↦ ?_⟩
      have hadd : trunc t ⟨w₁ + w₂, hspan_sub_P (Submodule.add_mem _ hw₁ hw₂)⟩ =
          trunc t ⟨w₁, hspan_sub_P hw₁⟩ + trunc t ⟨w₂, hspan_sub_P hw₂⟩ :=
        Subtype.ext (map_add _ w₁ w₂)
      rw [hadd, map_add]
      filter_upwards [hae₁ t, hae₂ t,
        Lp.coeFn_add (hJ'.toLpIsometry (trunc t ⟨w₁, hspan_sub_P hw₁⟩))
          (hJ'.toLpIsometry (trunc t ⟨w₂, hspan_sub_P hw₂⟩))] with p h1 h2 ha
      rw [ha, Pi.add_apply, h1, h2]
    · rintro c w hw ⟨M, hc, hm, hae⟩
      refine ⟨fun t p ↦ c * M t p, fun p ↦ continuous_const.mul (hc p),
        fun t ↦ measurable_const.mul (hm t), fun t ↦ ?_⟩
      have hsmul : trunc t ⟨c • w, hspan_sub_P (Submodule.smul_mem _ c hw)⟩ =
          c • trunc t ⟨w, hspan_sub_P hw⟩ :=
        Subtype.ext (map_smul _ c w)
      rw [hsmul, map_smul]
      filter_upwards [hae t, Lp.coeFn_smul c (hJ'.toLpIsometry (trunc t ⟨w, hspan_sub_P hw⟩))]
        with p h1 hs
      rw [hs, Pi.smul_apply, smul_eq_mul, h1]
  -- Apply `exists_continuous_mod_of_martingale_approx` to a measurable version of `trunc · u`
  let B0 : ℝ≥0 → Ω × Ω' → ℝ := fun t ↦
    (Lp.aestronglyMeasurable (hJ'.toLpIsometry (trunc t u))).mk _
  have hB0m : ∀ t, Measurable (B0 t) := fun t ↦
    (Lp.aestronglyMeasurable _).stronglyMeasurable_mk.measurable
  have hB0ae : ∀ t, B0 t =ᵐ[μp] (hJ'.toLpIsometry (trunc t u) : Ω × Ω' → ℝ) := fun t ↦
    (Lp.aestronglyMeasurable _).ae_eq_mk.symm
  obtain ⟨hB0lp, hB0mart⟩ := hmart_of_ae u B0 hB0m hB0ae
  obtain ⟨B, hBc, hBm, hBae⟩ := exists_continuous_mod_of_martingale_approx hB0lp hB0mart
    fun N ε hε ↦ by
      have hu_cl : u.val ∈ closure (Submodule.span ℝ NiceSet : Set (Lp ℝ 2 (ν.prod μp))) :=
        hP_sub_cl u.property
      obtain ⟨w, hw, hdist⟩ := Metric.mem_closure_iff.mp hu_cl (√ε) (Real.sqrt_pos.mpr hε)
      obtain ⟨M, hMc, hMm, hMae⟩ := hspan_cont w hw
      obtain ⟨hMlp, hMmart⟩ := hmart_of_ae ⟨w, hspan_sub_P hw⟩ M hMm hMae
      refine ⟨M, hMc, hMm, hMlp, hMmart, ?_⟩
      have hsq : ∫ p, (B0 (N : ℝ≥0) p - M (N : ℝ≥0) p) ^ 2 ∂μp =
          ‖trunc (N : ℝ≥0) u - trunc (N : ℝ≥0) ⟨w, hspan_sub_P hw⟩‖ ^ 2 := by
        have h1 : (fun p ↦ (B0 (N : ℝ≥0) p - M (N : ℝ≥0) p) ^ 2) =ᵐ[μp]
            fun p ↦ ((hJ'.toLpIsometry (trunc (N : ℝ≥0) u -
              trunc (N : ℝ≥0) ⟨w, hspan_sub_P hw⟩) : Ω × Ω' → ℝ) p) ^ 2 := by
          filter_upwards [hB0ae (N : ℝ≥0), hMae (N : ℝ≥0),
            Lp.coeFn_sub (hJ'.toLpIsometry (trunc (N : ℝ≥0) u))
              (hJ'.toLpIsometry (trunc (N : ℝ≥0) ⟨w, hspan_sub_P hw⟩))] with p h1 h2 hs
          rw [map_sub, hs, Pi.sub_apply, h1, h2]
        rw [integral_congr_ae h1, ← lp_norm_sq_eq_integral_sq, hJ'.toLpIsometry.norm_map]
      rw [hsq]
      have hle_norm : ‖trunc (N : ℝ≥0) u - trunc (N : ℝ≥0) ⟨w, hspan_sub_P hw⟩‖ ≤ ‖u.val - w‖ := by
        have hsub_tr : (trunc (N : ℝ≥0) u - trunc (N : ℝ≥0) ⟨w, hspan_sub_P hw⟩).val =
            walshMulBddL2 (memLp_top_Iic_spaceTime (μ := μp) (N : ℝ)) (u.val - w) :=
          (map_sub _ u.val w).symm
        change ‖(trunc (N : ℝ≥0) u - trunc (N : ℝ≥0) ⟨w, hspan_sub_P hw⟩).val‖ ≤ ‖u.val - w‖
        rw [hsub_tr]
        have hsq_le : ‖walshMulBddL2 (memLp_top_Iic_spaceTime (μ := μp) (N : ℝ)) (u.val - w)‖ ^ 2 ≤
            ‖u.val - w‖ ^ 2 := by
          rw [lp_norm_sq_eq_integral_sq, lp_norm_sq_eq_integral_sq]
          refine integral_mono_ae
            (Lp.memLp _).integrable_sq (Lp.memLp _).integrable_sq ?_
          filter_upwards [walshMulBddL2_coeFn_ae
            (memLp_top_Iic_spaceTime (μ := μp) (N : ℝ)) (u.val - w)] with q hq
          rw [hq]; by_cases hqn : q.1.1 ≤ (N : ℝ) <;> simp [hqn, sq_nonneg]
        nlinarith [norm_nonneg
          (walshMulBddL2 (memLp_top_Iic_spaceTime (μ := μp) (N : ℝ)) (u.val - w)),
          norm_nonneg (u.val - w)]
      calc ‖trunc (N : ℝ≥0) u - trunc (N : ℝ≥0) ⟨w, hspan_sub_P hw⟩‖ ^ 2
          ≤ ‖u.val - w‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle_norm 2
        _ ≤ (√ε) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (by simpa [dist_eq_norm] using hdist.le) 2
        _ = ε := Real.sq_sqrt hε.le
  exact ⟨B, hBc, hBm, fun t ↦ (hBae t).trans (hB0ae t)⟩

/-- **Continuous modification of orthogonal-integral time trajectories**: for any
$u \in \mathrm{orthoSubspace}(hZ)$, the process
$t \mapsto \mathrm{orthoIntegralIsometry}(hZ)(\mathbf{1}_{\{r \le t\}} u)$ admits an
everywhere-continuous measurable modification on $\mathbb{R}_{\ge 0}$. -/
theorem exists_continuous_mod_ortho_time {T α lam : ℝ}
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))} (hZ : IsPosTimeSheMartingale μ ℱ T α lam Z)
    (u : orthoSubspace hZ) :
    ∃ B : ℝ≥0 → Ω → ℝ,
      (∀ om, Continuous (fun t : ℝ≥0 ↦ B t om)) ∧
      (∀ t : ℝ≥0, Measurable (B t)) ∧
      (∀ t : ℝ≥0, B t =ᵐ[μ]
        (orthoIntegralIsometry hZ
          ⟨walshMulBddL2 (memLp_top_Iic_spaceTime (μ := μ) (t : ℝ)) u.val,
            walshMulBddL2_Iic_mem_orthoSubspace hZ (t : ℝ) u⟩ : Ω → ℝ)) := by
  classical
  have : IsProbabilityMeasure μ := hZ.isProbabilityMeasure
  let ν := posHalfLineSpaceTimeMeasure
  let trunc : ℝ≥0 → orthoSubspace hZ → orthoSubspace hZ := fun t v ↦
    ⟨walshMulBddL2 (memLp_top_Iic_spaceTime (μ := μ) (t : ℝ)) v.val,
      walshMulBddL2_Iic_mem_orthoSubspace hZ (t : ℝ) v⟩
  have hmart_of_ae : ∀ (v : orthoSubspace hZ) (X : ℝ≥0 → Ω → ℝ),
      (∀ t, Measurable (X t)) →
      (∀ t, X t =ᵐ[μ] (orthoIntegralIsometry hZ (trunc t v) : Ω → ℝ)) →
      (∀ t, MemLp (X t) 2 μ) ∧ Martingale X (nnrealAugFiltration ℱ μ) μ := by
    intro v X hXm hXae
    have hXlp : ∀ t, MemLp (X t) 2 μ := fun t ↦
      (Lp.memLp (orthoIntegralIsometry hZ (trunc t v))).ae_eq (hXae t).symm
    refine ⟨hXlp, martingale_nnrealAugFiltration_of_isAeMartingale hXm
      (fun t ↦ (hXlp t).integrable one_le_two) (fun t ↦ ?_) (fun s t hst ↦ ?_)⟩
    · obtain ⟨Y, hYm, hYae⟩ := orthoIntegralIsometry_adapted_Iic hZ (t : ℝ) v
      exact ⟨Y, hYm, (hXae t).trans hYae⟩
    · have hsub_eq : trunc t v - trunc s v =
          ⟨walshMulBddL2 (memLp_top_Ioi_spaceTime (μ := μ) (s : ℝ)) (trunc t v).val,
            walshMulBddL2_Ioi_mem_orthoSubspace hZ (s : ℝ) (trunc t v)⟩ := by
        refine Subtype.ext (Lp.ext ?_)
        filter_upwards [Lp.coeFn_sub (trunc t v).val (trunc s v).val,
          walshMulBddL2_coeFn_ae (memLp_top_Iic_spaceTime (μ := μ) (t : ℝ)) v.val,
          walshMulBddL2_coeFn_ae (memLp_top_Iic_spaceTime (μ := μ) (s : ℝ)) v.val,
          walshMulBddL2_coeFn_ae (memLp_top_Ioi_spaceTime (μ := μ) (s : ℝ)) (trunc t v).val]
          with p hsub ht_ae hs_ae hioi
        change (((trunc t v).val - (trunc s v).val : Lp ℝ 2 (ν.prod μ)) : (ℝ × ℝ) × Ω → ℝ) p = _
        rw [hsub, Pi.sub_apply, hioi, ht_ae, hs_ae]
        by_cases hps : p.1.1 ≤ (s : ℝ)
        · have hpt : p.1.1 ≤ (t : ℝ) := hps.trans (NNReal.coe_le_coe.mpr hst)
          simp [hps, hpt, not_lt.mpr hps]
        · have hsp : (s : ℝ) < p.1.1 := not_le.mp hps
          by_cases hpt : p.1.1 ≤ (t : ℝ) <;> simp [hps, hsp, hpt]
      have hce0 := condExp_orthoIntegralIsometry_Ioi_eq_zero hZ (s : ℝ) (trunc t v)
      have hdiff_ae : (fun om ↦ X t om - X s om) =ᵐ[μ]
          (orthoIntegralIsometry hZ (trunc t v - trunc s v) : Ω → ℝ) := by
        filter_upwards [hXae t, hXae s,
          Lp.coeFn_sub (orthoIntegralIsometry hZ (trunc t v))
            (orthoIntegralIsometry hZ (trunc s v))] with om h1 h2 hs
        rw [map_sub, hs, Pi.sub_apply, h1, h2]
      have hce_sub : μ[fun om ↦ X t om - X s om | ℱ (s : ℝ)] =ᵐ[μ] 0 := by
        refine (condExp_congr_ae hdiff_ae).trans ?_
        rw [hsub_eq]; exact hce0
      obtain ⟨Ys, hYsm, hYsae⟩ := orthoIntegralIsometry_adapted_Iic hZ (s : ℝ) v
      have hce_s : μ[X s | ℱ (s : ℝ)] =ᵐ[μ] X s :=
        (condExp_congr_ae ((hXae s).trans hYsae)).trans
          ((condExp_of_stronglyMeasurable (ℱ.le (s : ℝ)) hYsm.stronglyMeasurable
            (((hXlp s).integrable one_le_two).congr ((hXae s).trans hYsae))).eventuallyEq.trans
            ((hXae s).trans hYsae).symm)
      have hce_add := condExp_sub ((hXlp t).integrable one_le_two)
        ((hXlp s).integrable one_le_two) (ℱ (s : ℝ))
      filter_upwards [hce_add, hce_sub, hce_s] with om h1 h2 h3
      have h1' : μ[X t | ℱ (s : ℝ)] om - μ[X s | ℱ (s : ℝ)] om = 0 := by
        rw [← Pi.sub_apply, ← h1]; exact h2
      linarith
  have hgen_cont : ∀ g : OrthoGen μ ℱ T α lam Z,
      ∃ M : ℝ≥0 → Ω → ℝ,
        (∀ om, Continuous (fun t : ℝ≥0 ↦ M t om)) ∧
        (∀ t : ℝ≥0, Measurable (M t)) ∧
        (∀ t : ℝ≥0, M t =ᵐ[μ] (orthoIntegralIsometry hZ (trunc t (g.toSub hZ)) : Ω → ℝ)) := by
    intro g
    let M : ℝ≥0 → Ω → ℝ := fun t om ↦ g.Y om * shePosLinearMartingaleExt α g.a g.b Z g.φ t om
    refine ⟨M, fun om ↦ continuous_const.mul
        (continuous_shePosLinearMartingaleExt g.ha g.hab g.hb Z g.hφ g.hsupp om),
      fun t ↦ ?_, fun t ↦ ?_⟩
    · refine (g.hYm.mono (ℱ.le g.a) le_rfl).mul ?_
      by_cases hta : (t : ℝ) ≤ g.a
      · have h0 : shePosLinearMartingaleExt α g.a g.b Z g.φ t = 0 :=
          funext fun om ↦ shePosLinearMartingaleExt_of_le α g.a g.b Z g.φ hta om
        rw [h0]; exact measurable_const
      · have hat : g.a < (t : ℝ) := not_le.mp hta
        have heq : shePosLinearMartingaleExt α g.a g.b Z g.φ t =
            shePosLinearMartingale α g.a Z g.φ (min (t : ℝ) g.b) :=
          funext fun om ↦ by rw [shePosLinearMartingaleExt_def, ite_eq_right hta]
        rw [heq]
        exact measurable_shePosLinearMartingale g.ha (le_min hat.le g.hab)
          ((min_le_right _ _).trans g.hb) hZ.measurable g.hφ g.hsupp
    · by_cases hta : (t : ℝ) ≤ g.a
      · have hM0 : M t = 0 := funext fun om ↦ by
          simp [M, shePosLinearMartingaleExt_of_le α g.a g.b Z g.φ hta om]
        have htr0 : trunc t (g.toSub hZ) = 0 := by
          refine Subtype.ext (Lp.ext ?_)
          filter_upwards [walshMulBddL2_coeFn_ae (memLp_top_Iic_spaceTime (μ := μ) (t : ℝ))
              (g.toLp hZ), (g.fnMemLp hZ).coeFn_toLp,
            Lp.coeFn_zero ℝ 2 (ν.prod μ)] with p h1 h2 h0
          change ((walshMulBddL2 _ (g.toLp hZ) : Lp ℝ 2 (ν.prod μ)) : (ℝ × ℝ) × Ω → ℝ) p =
            ((0 : Lp ℝ 2 (ν.prod μ)) : (ℝ × ℝ) × Ω → ℝ) p
          rw [h1, h0, Pi.zero_apply, show (g.toLp hZ) p = g.fn p from h2, OrthoGen.fn_def]
          by_cases hpt : p.1.1 ≤ (t : ℝ)
          · rw [ite_eq_left hpt, dite_eq_right fun h ↦ not_lt.mpr (hpt.trans hta) h.1, mul_zero]
          · rw [ite_eq_right hpt, zero_mul]
        rw [hM0, htr0, map_zero]; exact (Lp.coeFn_zero ℝ 2 μ).symm
      · have hat : g.a < (t : ℝ) := not_le.mp hta
        let g' : OrthoGen μ ℱ T α lam Z :=
          ⟨g.a, min g.b (t : ℝ), g.ha, le_min g.hab hat.le, (min_le_left _ _).trans g.hb,
            g.φ, g.hφ, g.hsupp, g.Y, g.hYm, g.hYinf⟩
        have htr_eq : trunc t (g.toSub hZ) = g'.toSub hZ := by
          refine Subtype.ext (Lp.ext ?_)
          filter_upwards [walshMulBddL2_coeFn_ae (memLp_top_Iic_spaceTime (μ := μ) (t : ℝ))
              (g.toLp hZ), (g.fnMemLp hZ).coeFn_toLp, (g'.fnMemLp hZ).coeFn_toLp] with p h1 h2 h3
          change ((walshMulBddL2 _ (g.toLp hZ) : Lp ℝ 2 (ν.prod μ)) : (ℝ × ℝ) × Ω → ℝ) p =
            ((g'.toLp hZ : Lp ℝ 2 (ν.prod μ)) : (ℝ × ℝ) × Ω → ℝ) p
          rw [h1, show (g.toLp hZ) p = g.fn p from h2, show (g'.toLp hZ) p = g'.fn p from h3,
            OrthoGen.fn_def, OrthoGen.fn_def]
          dsimp only [g']
          by_cases hpt : p.1.1 ≤ (t : ℝ)
          · rw [ite_eq_left hpt, one_mul]
            by_cases h1p : p.1.1 ∈ Ioc g.a g.b
            · have h2p : p.1.1 ∈ Ioc g.a (min g.b (t : ℝ)) := ⟨h1p.1, le_min h1p.2 hpt⟩
              rw [dite_eq_left h1p, dite_eq_left h2p]
            · have h2p : p.1.1 ∉ Ioc g.a (min g.b (t : ℝ)) :=
                fun h ↦ h1p ⟨h.1, h.2.trans (min_le_left _ _)⟩
              rw [dite_eq_right h1p, dite_eq_right h2p]
          · have h2p : p.1.1 ∉ Ioc g.a (min g.b (t : ℝ)) :=
              fun h ↦ hpt (h.2.trans (min_le_right _ _))
            rw [ite_eq_right hpt, zero_mul, dite_eq_right h2p]
        rw [htr_eq]
        filter_upwards [orthoIntegralIsometry_coeFn_gen hZ g'] with om hom
        rw [hom, OrthoGen.val_def]
        dsimp only [M, g']; rw [shePosLinearMartingaleExt_def, ite_eq_right hta, min_comm]
  have hfinsupp_cont : ∀ c : OrthoGen μ ℱ T α lam Z →₀ ℝ,
      ∃ M : ℝ≥0 → Ω → ℝ,
        (∀ om, Continuous (fun t : ℝ≥0 ↦ M t om)) ∧
        (∀ t : ℝ≥0, Measurable (M t)) ∧
        (∀ t : ℝ≥0, M t =ᵐ[μ]
          (orthoIntegralIsometry hZ
            (trunc t (Finsupp.linearCombination ℝ (OrthoGen.toSub hZ) c)) : Ω → ℝ)) := by
    intro c
    choose Mg hMgc hMgm hMgae using hgen_cont
    let M : ℝ≥0 → Ω → ℝ := fun t om ↦ ∑ g ∈ c.support, c g * Mg g t om
    refine ⟨M, fun om ↦ continuous_finsetSum _ fun g _ ↦ continuous_const.mul (hMgc g om),
      fun t ↦ Finset.measurable_sum _ fun g _ ↦ measurable_const.mul (hMgm g t), fun t ↦ ?_⟩
    have hlin : orthoIntegralIsometry hZ
        (trunc t (Finsupp.linearCombination ℝ (OrthoGen.toSub hZ) c)) =
        ∑ g ∈ c.support, c g • orthoIntegralIsometry hZ (trunc t (g.toSub hZ)) := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
      have htr_sum : trunc t (∑ g ∈ c.support, c g • g.toSub hZ) =
          ∑ g ∈ c.support, c g • trunc t (g.toSub hZ) := by
        apply Subtype.ext
        dsimp only [trunc]
        rw [Submodule.coe_sum, Submodule.coe_sum, map_sum]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        rw [Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower, map_smul]
      rw [htr_sum, map_sum]
      exact Finset.sum_congr rfl fun g _ ↦ map_smul _ _ _
    rw [hlin]
    have hsum_ae : ∀ s : Finset (OrthoGen μ ℱ T α lam Z),
        (fun om ↦ ∑ g ∈ s, c g * Mg g t om) =ᵐ[μ]
          ((∑ g ∈ s, c g • orthoIntegralIsometry hZ (trunc t (g.toSub hZ)) :
            Lp ℝ 2 μ) : Ω → ℝ) := by
      intro s; induction s using Finset.induction_on with
      | empty =>
        filter_upwards [Lp.coeFn_zero ℝ 2 μ] with om hom
        simpa only [Finset.sum_empty, Pi.zero_apply] using hom.symm
      | insert g s hg ih =>
        rw [Finset.sum_insert hg]
        filter_upwards [hMgae g t, ih,
          Lp.coeFn_add (c g • orthoIntegralIsometry hZ (trunc t (g.toSub hZ)))
            (∑ g' ∈ s, c g' • orthoIntegralIsometry hZ (trunc t (g'.toSub hZ))),
          Lp.coeFn_smul (c g) (orthoIntegralIsometry hZ (trunc t (g.toSub hZ)))]
          with om h1 h2 ha hs
        rw [Finset.sum_insert hg, ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul, h1, h2]
    exact hsum_ae c.support
  let B0 : ℝ≥0 → Ω → ℝ := fun t ↦
    (Lp.aestronglyMeasurable (orthoIntegralIsometry hZ (trunc t u))).mk _
  have hB0m : ∀ t, Measurable (B0 t) := fun t ↦
    (Lp.aestronglyMeasurable _).stronglyMeasurable_mk.measurable
  have hB0ae : ∀ t, B0 t =ᵐ[μ] (orthoIntegralIsometry hZ (trunc t u) : Ω → ℝ) := fun t ↦
    (Lp.aestronglyMeasurable _).ae_eq_mk.symm
  obtain ⟨hB0lp, hB0mart⟩ := hmart_of_ae u B0 hB0m hB0ae
  obtain ⟨B, hBc, hBm, hBae⟩ := exists_continuous_mod_of_martingale_approx hB0lp hB0mart
    fun N ε hε ↦ by
      obtain ⟨c, hdist⟩ := Metric.denseRange_iff.mp (denseRange_orthoGen_linearCombination hZ) u
        (√ε) (Real.sqrt_pos.mpr hε)
      let v := Finsupp.linearCombination ℝ (OrthoGen.toSub hZ) c
      obtain ⟨M, hMc, hMm, hMae⟩ := hfinsupp_cont c
      obtain ⟨hMlp, hMmart⟩ := hmart_of_ae v M hMm hMae
      refine ⟨M, hMc, hMm, hMlp, hMmart, ?_⟩
      have hsq : ∫ om, (B0 (N : ℝ≥0) om - M (N : ℝ≥0) om) ^ 2 ∂μ =
          ‖trunc (N : ℝ≥0) u - trunc (N : ℝ≥0) v‖ ^ 2 := by
        have h1 : (fun om ↦ (B0 (N : ℝ≥0) om - M (N : ℝ≥0) om) ^ 2) =ᵐ[μ]
            fun om ↦ ((orthoIntegralIsometry hZ (trunc (N : ℝ≥0) u -
              trunc (N : ℝ≥0) v) : Ω → ℝ) om) ^ 2 := by
          filter_upwards [hB0ae (N : ℝ≥0), hMae (N : ℝ≥0),
            Lp.coeFn_sub (orthoIntegralIsometry hZ (trunc (N : ℝ≥0) u))
              (orthoIntegralIsometry hZ (trunc (N : ℝ≥0) v))] with om h1 h2 hs
          rw [map_sub, hs, Pi.sub_apply, h1, h2]
        rw [integral_congr_ae h1, ← lp_norm_sq_eq_integral_sq, (orthoIntegralIsometry hZ).norm_map]
      rw [hsq]
      have hle_norm : ‖trunc (N : ℝ≥0) u - trunc (N : ℝ≥0) v‖ ≤ ‖u - v‖ := by
        have hsub_tr : (trunc (N : ℝ≥0) u - trunc (N : ℝ≥0) v).val =
            walshMulBddL2 (memLp_top_Iic_spaceTime (μ := μ) (N : ℝ)) (u.val - v.val) := by
          rw [Submodule.coe_sub]; exact (map_sub _ u.val v.val).symm
        change ‖(trunc (N : ℝ≥0) u - trunc (N : ℝ≥0) v).val‖ ≤ ‖u.val - v.val‖
        rw [hsub_tr]
        have hsq_le : ‖walshMulBddL2 (memLp_top_Iic_spaceTime (μ :=
            μ) (N : ℝ)) (u.val - v.val)‖ ^ 2 ≤
            ‖u.val - v.val‖ ^ 2 := by
          rw [lp_norm_sq_eq_integral_sq, lp_norm_sq_eq_integral_sq]
          refine integral_mono_ae (Lp.memLp _).integrable_sq (Lp.memLp _).integrable_sq ?_
          filter_upwards [walshMulBddL2_coeFn_ae
            (memLp_top_Iic_spaceTime (μ := μ) (N : ℝ)) (u.val - v.val)] with q hq
          rw [hq]; by_cases hqn : q.1.1 ≤ (N : ℝ) <;> simp [hqn, sq_nonneg]
        nlinarith [norm_nonneg (walshMulBddL2 (memLp_top_Iic_spaceTime (μ := μ) (N : ℝ))
          (u.val - v.val)), norm_nonneg (u.val - v.val)]
      calc ‖trunc (N : ℝ≥0) u - trunc (N : ℝ≥0) v‖ ^ 2
          ≤ ‖u - v‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle_norm 2
        _ ≤ (√ε) ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
            (by simpa [dist_eq_norm, norm_sub_rev] using hdist.le) 2
        _ = ε := Real.sq_sqrt hε.le
  exact ⟨B, hBc, hBm, fun t ↦ (hBae t).trans (hB0ae t)⟩

end WhiteNoiseAndIntegralContinuity

section TimeStepApproximation

/-- **Uniform time-step approximation in $L^2(\nu)$**: every future test function
$\psi \in L^2(\nu)$ vanishing on $\{r \le s\}$ ($s \ge 0$) can be approximated arbitrarily
closely in $L^2(\nu)$ by a finite uniform time-step function
$\sum_{k=0}^{m} \mathbf{1}_{(t_k, t_{k+1}]}(r) \varphi_k(y)$ with $s = t_0 < t_1 < \dots < t_{m+1}$
and $\varphi_k \in L^2(\mathbb{R})$. -/
theorem exists_time_step_approx_L2 {s : ℝ} (hs : 0 ≤ s) {ψ : ℝ × ℝ → ℝ}
    (hψ : MemLp ψ 2 posHalfLineSpaceTimeMeasure) (hsupp : ∀ z : ℝ × ℝ, z.1 ≤ s → ψ z = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (b : ℝ) (m : ℕ) (φ : Fin (m + 1) → ℝ → ℝ),
      s < b ∧
      (∀ k, MemLp (φ k) 2 (volume : Measure ℝ)) ∧
      let t : Fin (m + 2) → ℝ := fun k ↦ s + (k.val : ℝ) * (b - s) / (m + 1 : ℝ)
      ∫ z : ℝ × ℝ,
        (ψ z - ∑ k : Fin (m + 1),
          if z.1 ∈ Ioc (t k.castSucc) (t k.succ) then φ k z.2 else 0) ^ 2
          ∂posHalfLineSpaceTimeMeasure ≤ ε := by
  let ν : Measure (ℝ × ℝ) := posHalfLineSpaceTimeMeasure
  -- Extend ψ by 0 on {z.1 ≤ 0} to apply compact-support continuous approximation on ℝ × ℝ
  have hψ_vol : MemLp ψ 2 (volume : Measure (ℝ × ℝ)) := by
    have hvol_eq : (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod (volume : Measure ℝ) :=
      Measure.volume_eq_prod ℝ ℝ
    have hIoi : MeasurableSet {z : ℝ × ℝ | 0 < z.1} :=
      measurableSet_lt measurable_const measurable_fst
    have hν_eq : posHalfLineSpaceTimeMeasure =
        (volume : Measure (ℝ × ℝ)).restrict {z : ℝ × ℝ | 0 < z.1} := by
      rw [posHalfLineSpaceTimeMeasure_def, hvol_eq]
      have h1 : ((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ) =
          ((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).prod
            ((volume : Measure ℝ).restrict Set.univ) := by rw [Measure.restrict_univ]
      rw [h1, Measure.prod_restrict]
      congr 1; ext z; simp
    have hsupp0 : ∀ z : ℝ × ℝ, z ∉ {z : ℝ × ℝ | 0 < z.1} → ψ z = 0 := fun z hz ↦
      hsupp z ((not_lt.mp hz).trans hs)
    have haesm : AEStronglyMeasurable ψ (volume : Measure (ℝ × ℝ)) := by
      rw [hν_eq] at hψ
      let f := hψ.aestronglyMeasurable.mk ψ
      have hfm : StronglyMeasurable ({z : ℝ × ℝ | 0 < z.1}.indicator f) :=
        hψ.aestronglyMeasurable.stronglyMeasurable_mk.indicator hIoi
      refine hfm.aestronglyMeasurable.congr ?_
      have hae_res : ∀ᵐ z ∂((volume : Measure (ℝ × ℝ)).restrict {z : ℝ × ℝ | 0 < z.1}),
          f z = ψ z := hψ.aestronglyMeasurable.ae_eq_mk.symm
      rw [ae_restrict_iff' hIoi] at hae_res
      filter_upwards [hae_res] with z hz
      by_cases hpos : 0 < z.1
      · have hm : z ∈ {z : ℝ × ℝ | 0 < z.1} := hpos
        rw [indicator_of_mem hm]; exact hz hm
      · have hm : z ∉ {z : ℝ × ℝ | 0 < z.1} := hpos
        rw [indicator_of_notMem hm, hsupp0 z hm]
    refine (memLp_two_iff_integrable_sq haesm).mpr ⟨haesm.pow 2, ?_⟩
    rw [HasFiniteIntegral]
    have hfin := hψ.integrable_sq.2
    rw [HasFiniteIntegral, hν_eq, ← lintegral_indicator hIoi] at hfin
    refine (lintegral_mono fun z ↦ ?_).trans_lt hfin
    by_cases hz : 0 < z.1
    · have hm : z ∈ {z : ℝ × ℝ | 0 < z.1} := hz; rw [indicator_of_mem hm]
    · have hm : z ∉ {z : ℝ × ℝ | 0 < z.1} := hz
      rw [indicator_of_notMem hm, hsupp0 z hm]; simp
  let δ : ℝ≥0∞ := ENNReal.ofReal (√(ε / 4))
  have hδ : δ ≠ 0 := by positivity
  obtain ⟨g, hg_supp, hg_dist, hg_cont, hg_lp⟩ :=
    hψ_vol.exists_hasCompactSupport_eLpNorm_sub_le ENNReal.ofNat_ne_top hδ
  have hψg_ν : ∫ z : ℝ × ℝ, (ψ z - if s < z.1 then g z else 0) ^ 2 ∂ν ≤ ε / 4 := by
    have hvol_eq : (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod (volume : Measure ℝ) :=
      Measure.volume_eq_prod ℝ ℝ
    have hν_le : ν ≤ (volume : Measure (ℝ × ℝ)) := by
      dsimp only [ν]; rw [posHalfLineSpaceTimeMeasure_def, hvol_eq]
      exact Measure.prod_mono Measure.restrict_le_self le_rfl
    have hg_ν : MemLp (fun z : ℝ × ℝ ↦ if s < z.1 then g z else 0) 2 ν := by
      have hm : MeasurableSet {z : ℝ × ℝ | s < z.1} :=
        measurableSet_lt measurable_const measurable_fst
      exact ((hg_lp.mono_measure hν_le).indicator hm.nullMeasurableSet).ae_eq (.of_forall fun z ↦ by
        by_cases hz : s < z.1 <;> simp [hz])
    have hpt : ∀ z : ℝ × ℝ, (ψ z - if s < z.1 then g z else 0) ^ 2 ≤ (ψ z - g z) ^ 2 := by
      intro z; by_cases hz : s < z.1
      · rw [ite_eq_left hz]
      · rw [ite_eq_right hz, hsupp z (not_lt.mp hz), sub_self, zero_pow two_ne_zero]
        exact sq_nonneg _
    have hle_vol : ∫ z, (ψ z - g z) ^ 2 ∂ν ≤ ∫ z, (ψ z - g z) ^ 2 ∂(volume : Measure (ℝ × ℝ)) :=
      integral_mono_measure hν_le (.of_forall fun _ ↦ sq_nonneg _) (hψ_vol.sub hg_lp).integrable_sq
    have hvol_bd : ∫ z, (ψ z - g z) ^ 2 ∂(volume : Measure (ℝ × ℝ)) ≤ ε / 4 := by
      have hnorm : ‖(hψ_vol.sub hg_lp).toLp (ψ - g)‖ ≤ √(ε / 4) := by
        rw [Lp.norm_toLp]; exact ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg _) hg_dist
      have hsq := lp_norm_sq_eq_integral_sq ((hψ_vol.sub hg_lp).toLp (ψ - g))
      have hae : (fun z ↦ ((hψ_vol.sub hg_lp).toLp (ψ - g) z) ^ 2) =ᵐ[volume]
          fun z ↦ (ψ z - g z) ^ 2 := by
        filter_upwards [(hψ_vol.sub hg_lp).coeFn_toLp] with z hz; rw [hz]; rfl
      rw [integral_congr_ae hae] at hsq
      rw [← hsq]
      calc ‖(hψ_vol.sub hg_lp).toLp (ψ - g)‖ ^ 2 ≤ (√(ε / 4)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        _ = ε / 4 := Real.sq_sqrt (by linarith)
    exact (integral_mono (hψ.sub hg_ν).integrable_sq
      ((hψ_vol.sub hg_lp).mono_measure hν_le).integrable_sq hpt).trans (hle_vol.trans hvol_bd)
  -- Bound the support of g inside a box [-R, R] × [-R, R]
  obtain ⟨R₀, hR₀⟩ := hg_supp.isBounded.subset_closedBall (0 : ℝ × ℝ)
  let R : ℝ := max R₀ (s + 1) + 1
  have hR_pos : 0 < R := by positivity
  have hs_lt_R : s < R := by dsimp only [R]; linarith [le_max_right R₀ (s + 1)]
  have hg_zero : ∀ z : ℝ × ℝ, R < |z.1| ∨ R < |z.2| → g z = 0 := by
    intro z hz
    by_contra hne
    have hmem : z ∈ Metric.closedBall (0 : ℝ × ℝ) R₀ := hR₀ (subset_tsupport g hne)
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff] at hmem
    rcases hz with h1 | h2
    · linarith [hmem.1, le_max_left R₀ (s + 1), Real.norm_eq_abs z.1]
    · linarith [hmem.2, le_max_left R₀ (s + 1), Real.norm_eq_abs z.2]
  -- Uniform continuity of g on [s, R] × [-R, R]
  let K : Set (ℝ × ℝ) := Icc s R ×ˢ Icc (-R) R
  have huc : UniformContinuousOn g K :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hg_cont.continuousOn
  let η : ℝ := √(ε / (4 * ((R - s) * (2 * R))))
  have hη_pos : 0 < η := by
    have : 0 < R - s := sub_pos.mpr hs_lt_R
    positivity
  obtain ⟨δu, hδu_pos, hδu⟩ := Metric.uniformContinuousOn_iff.mp huc η hη_pos
  obtain ⟨m, hm⟩ := exists_nat_gt ((R - s) / δu)
  let t : Fin (m + 2) → ℝ := fun k ↦ s + (k.val : ℝ) * (R - s) / (m + 1 : ℝ)
  let φ : Fin (m + 1) → ℝ → ℝ := fun k y ↦ g (t k.castSucc, y)
  have hφ_lp : ∀ k, MemLp (φ k) 2 (volume : Measure ℝ) := fun k ↦ by
    refine (hg_cont.comp (continuous_const.prodMk continuous_id)).memLp_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
      fun y hy ↦ ?_
    by_contra hnot
    have hgt : R < |y| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    exact hy (hg_zero (t k.castSucc, y) (Or.inr hgt))
  refine ⟨R, m, φ, hs_lt_R, hφ_lp, ?_⟩
  let step : ℝ × ℝ → ℝ := fun z ↦
    ∑ k : Fin (m + 1), if z.1 ∈ Ioc (t k.castSucc) (t k.succ) then φ k z.2 else 0
  have hstep_lp : MemLp step 2 ν := by
    have hsum_lp : ∀ s : Finset (Fin (m + 1)),
        MemLp (fun z : ℝ × ℝ ↦ ∑ k ∈ s,
          if z.1 ∈ Ioc (t k.castSucc) (t k.succ) then φ k z.2 else 0) 2 ν := by
      intro s; induction s using Finset.induction_on with
      | empty =>
        exact (MemLp.zero (p := 2) (μ := ν)).ae_eq (.of_forall fun _ ↦ by simp)
      | insert k s hk ih =>
        have hterm : MemLp (fun z : ℝ × ℝ ↦
            if z.1 ∈ Ioc (t k.castSucc) (t k.succ) then φ k z.2 else 0) 2 ν :=
          (memLp_two_rect_Ioc (a := t k.castSucc) (b := t k.succ) (hφ_lp k)).ae_eq
            (.of_forall fun z ↦ by
              dsimp only
              by_cases h : z.1 ∈ Ioc (t k.castSucc) (t k.succ)
              · rw [ite_eq_left (mem_Ioc.mp h), ite_eq_left h]
              · rw [ite_eq_right (fun hc ↦ h (mem_Ioc.mpr hc)), ite_eq_right h])
        exact (hterm.add ih).ae_eq
          (.of_forall fun z ↦ by simp only [Pi.add_apply, Finset.sum_insert hk])
    exact hsum_lp Finset.univ
  have hg_ν : MemLp (fun z : ℝ × ℝ ↦ if s < z.1 then g z else 0) 2 ν := by
    have hvol_eq : (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod (volume : Measure ℝ) :=
      Measure.volume_eq_prod ℝ ℝ
    have hν_le : ν ≤ (volume : Measure (ℝ × ℝ)) := by
      dsimp only [ν]; rw [posHalfLineSpaceTimeMeasure_def, hvol_eq]
      exact Measure.prod_mono Measure.restrict_le_self le_rfl
    have hm : MeasurableSet {z : ℝ × ℝ | s < z.1} :=
      measurableSet_lt measurable_const measurable_fst
    exact ((hg_lp.mono_measure hν_le).indicator hm.nullMeasurableSet).ae_eq (.of_forall fun z ↦ by
      by_cases hz : s < z.1 <;> simp [hz])
  -- Pointwise bound |(if s < z.1 then g z else 0) - step z| ≤ η on (s, R] × [-R, R], 0 outside
  have hstep_bd : ∀ z : ℝ × ℝ,
      ((if s < z.1 then g z else 0) - step z) ^ 2 ≤
        (Ioc s R).indicator (fun _ ↦ η ^ 2) z.1 * (Icc (-R) R).indicator (fun _ ↦ (1 : ℝ)) z.2 := by
    intro z
    by_cases hz1 : z.1 ∈ Ioc s R
    · have hex : ∃! k : Fin (m + 1), z.1 ∈ Ioc (t k.castSucc) (t k.succ) := by
        -- Use floor index of (z.1 - s) * (m + 1) / (R - s)
        let u : ℝ := (z.1 - s) * (m + 1 : ℝ) / (R - s)
        have hu_pos : 0 < u := by
          have : 0 < z.1 - s := sub_pos.mpr hz1.1
          have : 0 < R - s := sub_pos.mpr hs_lt_R
          positivity
        have hu_le : u ≤ (m + 1 : ℝ) := by
          dsimp only [u]; rw [div_le_iff₀ (sub_pos.mpr hs_lt_R)]
          have hmul := mul_le_mul_of_nonneg_right (sub_le_sub_right hz1.2 s)
            (show (0 : ℝ) ≤ m + 1 by positivity)
          linarith
        let q : ℕ := ⌈u⌉₊
        have hq_pos : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hu_pos).ne'
        have hq_le : q ≤ m + 1 := Nat.ceil_le.mpr (by exact_mod_cast hu_le)
        refine ⟨⟨q - 1, by omega⟩, ⟨?_, ?_⟩, ?_⟩
        · dsimp only [t, Fin.val_castSucc]
          have hlt : ((q - 1 : ℕ) : ℝ) < u := by
            have := Nat.lt_ceil.mp (show q - 1 < q by omega); exact this
          have hRS : 0 < R - s := sub_pos.mpr hs_lt_R
          have hm1 : (0 : ℝ) < m + 1 := by positivity
          dsimp only [u] at hlt
          rw [lt_div_iff₀ hRS] at hlt
          have : ((q - 1 : ℕ) : ℝ) * (R - s) / (m + 1 : ℝ) < z.1 - s := by
            rw [div_lt_iff₀ hm1]; linarith
          linarith
        · dsimp only [t, Fin.val_succ]
          have hle : u ≤ (q : ℝ) := Nat.le_ceil u
          have hRS : 0 < R - s := sub_pos.mpr hs_lt_R
          have hm1 : (0 : ℝ) < m + 1 := by positivity
          dsimp only [u] at hle
          rw [div_le_iff₀ hRS] at hle
          have hqeq : ((q - 1 + 1 : ℕ) : ℝ) = (q : ℝ) := by exact_mod_cast Nat.sub_add_cancel hq_pos
          rw [hqeq]
          have : z.1 - s ≤ (q : ℝ) * (R - s) / (m + 1 : ℝ) := by
            rw [le_div_iff₀ hm1]; linarith
          linarith
        · intro k' hk'
          ext; dsimp only
          have hRS : 0 < R - s := sub_pos.mpr hs_lt_R
          have hm1 : (0 : ℝ) < m + 1 := by positivity
          have hk1 : (k'.val : ℝ) < u := by
            dsimp only [t, Fin.val_castSucc] at hk'
            have h1 : (k'.val : ℝ) * (R - s) / (m + 1 : ℝ) < z.1 - s := by linarith [hk'.1]
            rw [div_lt_iff₀ hm1] at h1
            dsimp only [u]; rw [lt_div_iff₀ hRS]; linarith
          have hk2 : u ≤ ((k'.val + 1 : ℕ) : ℝ) := by
            dsimp only [t, Fin.val_succ] at hk'
            have h2 : z.1 - s ≤ ((k'.val + 1 : ℕ) : ℝ) * (R - s) / (m + 1 : ℝ) := by
                linarith [hk'.2]
            rw [le_div_iff₀ hm1] at h2
            dsimp only [u]; rw [div_le_iff₀ hRS]; linarith
          have hq1 : k'.val < q := Nat.lt_ceil.mpr hk1
          have hq2 : q ≤ k'.val + 1 := Nat.ceil_le.mpr (by exact_mod_cast hk2)
          omega
      obtain ⟨k, hk, hk_uniq⟩ := hex
      have hstep_eq : step z = g (t k.castSucc, z.2) := by
        dsimp only [step]
        rw [Finset.sum_eq_single k]
        · rw [ite_eq_left hk]
        · intro j _ hjk
          exact ite_eq_right fun hj ↦ hjk (hk_uniq j hj)
        · intro h; exact absurd (Finset.mem_univ k) h
      rw [ite_eq_left hz1.1, hstep_eq, indicator_of_mem hz1]
      by_cases hz2 : z.2 ∈ Icc (-R) R
      · rw [indicator_of_mem hz2, mul_one]
        have htk_mem : (t k.castSucc, z.2) ∈ K :=
          ⟨⟨grid_pt_ge_start hs_lt_R.le m k.val, grid_pt_le_end hs_lt_R.le k.isLt.le⟩, hz2⟩
        have hz_mem : z ∈ K := ⟨⟨hz1.1.le, hz1.2⟩, hz2⟩
        have hdist_lt : dist z (t k.castSucc, z.2) < δu := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
            abs_of_pos (sub_pos.mpr hk.1)]
          have hstep_len : t k.succ - t k.castSucc = (R - s) / (m + 1 : ℝ) := by
            dsimp only [t, Fin.val_succ, Fin.val_castSucc]; push_cast; ring
          have hm1 : (R - s) / (m + 1 : ℝ) < δu := by
            rw [div_lt_iff₀ (by positivity)]
            have hm' : (R - s) / δu < (m : ℝ) + 1 := lt_trans hm (by linarith)
            rw [div_lt_iff₀ hδu_pos] at hm'; linarith
          linarith [hk.2]
        have hclose := hδu z hz_mem (t k.castSucc, z.2) htk_mem hdist_lt
        rw [Real.dist_eq] at hclose
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hclose.le 2
      · have hgt : R < |z.2| := by
          rw [mem_Icc, not_and_or, not_le, not_le] at hz2
          rcases hz2 with h1 | h2
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        rw [hg_zero z (Or.inr hgt), hg_zero (t k.castSucc, z.2) (Or.inr hgt), sub_self,
          zero_pow two_ne_zero, indicator_of_notMem hz2, mul_zero]
    · have hstep0 : step z = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun hk ↦ hz1
          ⟨(grid_pt_ge_start hs_lt_R.le m k.val).trans_lt hk.1,
            hk.2.trans (grid_pt_le_end hs_lt_R.le k.isLt)⟩
      have hg0 : (if s < z.1 then g z else 0) = 0 := by
        by_cases hsz : s < z.1
        · rw [ite_eq_left hsz]
          have hgtR : R < z.1 := not_le.mp fun hle ↦ hz1 ⟨hsz, hle⟩
          exact hg_zero z (Or.inl (by rw [abs_of_pos (by linarith)]; exact hgtR))
        · exact ite_eq_right hsz
      rw [hg0, hstep0, sub_self, zero_pow two_ne_zero, indicator_of_notMem hz1, zero_mul]
  have hbox_int : Integrable (fun z : ℝ × ℝ ↦
      (Ioc s R).indicator (fun _ ↦ η ^ 2) z.1 *
        (Icc (-R) R).indicator (fun _ ↦ (1 : ℝ)) z.2) ν := by
    dsimp only [ν]; rw [posHalfLineSpaceTimeMeasure_def]
    refine Integrable.mul_prod ?_ ?_
    · refine (integrableOn_const (hs := ?_)).integrable_indicator measurableSet_Ioc
      rw [Measure.restrict_apply measurableSet_Ioc,
        inter_eq_self_of_subset_left (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hs)),
        Real.volume_Ioc]
      exact ENNReal.ofReal_ne_top
    · exact (integrableOn_const (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
        ).integrable_indicator measurableSet_Icc
  have hg_step : ∫ z : ℝ × ℝ, ((if s < z.1 then g z else 0) - step z) ^ 2 ∂ν ≤ ε / 4 := by
    refine (integral_mono (hg_ν.sub hstep_lp).integrable_sq hbox_int hstep_bd).trans (le_of_eq ?_)
    dsimp only [ν]; rw [posHalfLineSpaceTimeMeasure_def, integral_prod_mul
      (f := (Ioc s R).indicator (fun _ ↦ η ^ 2)) (g := (Icc (-R) R).indicator (fun _ ↦ (1 : ℝ))),
      integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Icc,
      setIntegral_const, setIntegral_const, Measure.real_def, Measure.real_def,
      Measure.restrict_apply measurableSet_Ioc,
      inter_eq_self_of_subset_left (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hs)),
      Real.volume_Ioc, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hs_lt_R.le),
      ENNReal.toReal_ofReal (by linarith : 0 ≤ R - -R), smul_eq_mul, smul_eq_mul, mul_one]
    have hη2 : η ^ 2 = ε / (4 * ((R - s) * (2 * R))) := by
      dsimp only [η]; exact Real.sq_sqrt (by have := sub_pos.mpr hs_lt_R; positivity)
    rw [hη2]
    have hne : (R - s) * (2 * R) ≠ 0 := by have := sub_pos.mpr hs_lt_R; positivity
    field_simp [hne]; ring
  have htri : ∀ z : ℝ × ℝ, (ψ z - step z) ^ 2 ≤
      2 * (ψ z - if s < z.1 then g z else 0) ^ 2 +
        2 * ((if s < z.1 then g z else 0) - step z) ^ 2 := fun z ↦ by
    nlinarith [sq_nonneg ((ψ z - if s < z.1 then g z else 0) -
      ((if s < z.1 then g z else 0) - step z))]
  have hfinal := integral_mono (hψ.sub hstep_lp).integrable_sq
    (((hψ.sub hg_ν).integrable_sq.const_mul 2).add
      ((hg_ν.sub hstep_lp).integrable_sq.const_mul 2)) htri
  simp only [Pi.add_apply] at hfinal
  rw [integral_add ((hψ.sub hg_ν).integrable_sq.const_mul 2)
      ((hg_ν.sub hstep_lp).integrable_sq.const_mul 2),
    integral_const_mul, integral_const_mul] at hfinal
  simp only [Pi.sub_apply] at hfinal
  dsimp only [ν, step, t] at hψg_ν hg_step hfinal ⊢
  linarith

end TimeStepApproximation

end ProbabilityTheory
