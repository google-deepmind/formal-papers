module

public import PaperLib.Probability.StochasticDifferentialEquation.LipschitzWellPosedness.Uniqueness

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import TauCeti.Probability.Process.ExitExhaustion
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.Progressive

/-!
# Continuous `L²` Dependence and A Priori `L²` Supremum Moment Bounds for Strong SDE Solutions

This module establishes quantitative `L²` stability in initial data and a priori `L²` supremum
moment bounds for strong solutions of multidimensional Itô SDEs on `EuclideanSpace ℝ ι`:

1. **Continuous `L²` dependence on initial conditions (`integral_sq_sSup_sub_le_of_lipschitz`)**:
   exponential Grönwall bound on `E[sup_{t ≤ T} ‖X₁ t - X₂ t‖^2]` in terms of `E[‖ξ₁ - ξ₂‖^2]`
   when `(b, σ)` are globally Lipschitz on `[0, T]` and `X₁, X₂` have `HasContinuousSupMoment`.
2. **A priori `L²` supremum moment bound (`hasContinuousSupMoment_and_integral_sq_sSup_le`)**:
   stopping at exits from expanding balls `Metric.ball 0 ((R: ℝ) + 1)` and applying
   `integral_sq_sSup_le_of_ito_bound` uniformly in `R`, followed by Fatou's lemma as `R → ∞`,
   upgrades any strong solution with `MemLp ξ 2 P` under linear growth to:
   - `HasContinuousSupMoment (ℱ.ambientNullAugmentation P) P T 2 X`
   - the explicit exponential `L²` supremum moment bound
   - `BrownianIntegrable` diffusion and the `L²` `itoIntegral` representation.
3. **Global version (`hasContinuousSupMoment_and_integral_sq_sSup_le_of_global`)**:
   same conclusions on every horizon `[0, T]` for global `IsLocalStrongItoSDESolution`.

## Main declarations

* `ProbabilityTheory.integral_sq_sSup_sub_le_of_lipschitz`
* `ProbabilityTheory.hasContinuousSupMoment_and_integral_sq_sSup_le`
* `ProbabilityTheory.hasContinuousSupMoment_and_integral_sq_sSup_le_of_global`

## Source correspondence

* Companion TeX (
.

## References

* A. Leroy, B. Leimkuhler, J. Latz, D. J. Higham, *Adaptive Stepsize Algorithms for Langevin
  Dynamics*, arXiv:2403.11993 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

private lemma sSup_norm_image_Iic_nonneg {E : Type*} [NormedAddCommGroup E] {T : ℝ≥0}
    (f : ℝ≥0 → E) : 0 ≤ sSup ((fun t : ℝ≥0 ↦ ‖f t‖) '' Set.Iic T) :=
  Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _

/-- **Continuous `L²` dependence on initial data**: if `X₁, X₂` have `HasContinuousSupMoment`
on `[0, T]` and `(b, σ)` are globally Lipschitz on `[0, T]`, then
`E[sup_{t ≤ T} ‖X₁ t - X₂ t‖^2] ≤ 3 * E[‖ξ₁ - ξ₂‖^2] * exp((6 * C₁^2 * T + 12 * C₂^2) * T)`. -/
theorem integral_sq_sSup_sub_le_of_lipschitz
    {ι κ Ω : Type*} [Fintype ι] [Fintype κ] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : κ → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ j : κ, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω)) {T : ℝ≥0}
    {ξ₁ ξ₂ : Ω → EuclideanSpace ℝ ι}
    {b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σ : ℝ≥0 → EuclideanSpace ℝ ι → ι → κ → ℝ}
    {X₁ X₂ : ℝ≥0 → Ω → EuclideanSpace ℝ ι}
    (hX₁ : IsLocalStrongItoSDESolutionOn hB T ξ₁ b σ X₁)
    (hX₂ : IsLocalStrongItoSDESolutionOn hB T ξ₂ b σ X₂)
    (hX₁_sup : HasContinuousSupMoment (ℱ.ambientNullAugmentation P) P T 2 X₁)
    (hX₂_sup : HasContinuousSupMoment (ℱ.ambientNullAugmentation P) P T 2 X₂)
    (hξ₁ : MemLp ξ₁ 2 P) (hξ₂ : MemLp ξ₂ 2 P)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hb_lip : ∀ t ≤ T, ∀ x y, ‖b t x - b t y‖ ≤ C₁ * ‖x - y‖)
    (hσ_lip : ∀ t ≤ T, ∀ x y,
      ∑ i : ι, ∑ j : κ, (σ t x i j - σ t y i j) ^ 2 ≤ C₂ ^ 2 * ‖x - y‖ ^ 2) :
    ∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖X₁ t ω - X₂ t ω‖) '' Set.Iic T)) ^ 2 ∂P ≤
      (3 * ∫ ω, ‖ξ₁ ω - ξ₂ ω‖ ^ 2 ∂P) *
        Real.exp ((6 * C₁ ^ 2 * (T : ℝ) + 12 * C₂ ^ 2) * (T : ℝ)) := by
  have := hB.isProbabilityMeasure
  let 𝒢 := ℱ.ambientNullAugmentation P
  let hB𝒢 := hB.ambientNullAugmentation
  let Δ : ℝ≥0 → Ω → EuclideanSpace ℝ ι := fun t ω ↦ X₁ t ω - X₂ t ω
  have hΔ_sup : HasContinuousSupMoment 𝒢 P T 2 Δ := hX₁_sup.sub hX₂_sup
  let H₁ : ι → κ → ℝ≥0 → Ω → ℝ :=
    fun i j s ω ↦ if s ≤ T then σ s (X₁ (min s T) ω) i j else 0
  let H₂ : ι → κ → ℝ≥0 → Ω → ℝ :=
    fun i j s ω ↦ if s ≤ T then σ s (X₂ (min s T) ω) i j else 0
  let ΔH : ι → κ → ℝ≥0 → Ω → ℝ := fun i j s ω ↦ H₁ i j s ω - H₂ i j s ω
  have hΔH_pt (s : ℝ≥0) (ω : Ω) :
      ∑ i : ι, ∑ j : κ, (ΔH i j s ω) ^ 2 ≤ C₂ ^ 2 * ‖Δ (min s T) ω‖ ^ 2 := by
    by_cases hs : s ≤ T
    · have heq (i : ι) (j : κ) : ΔH i j s ω = σ s (X₁ s ω) i j - σ s (X₂ s ω) i j := by
        simp [ΔH, H₁, H₂, hs]
      simp_rw [heq, min_eq_left hs]
      exact hσ_lip s hs (X₁ s ω) (X₂ s ω)
    · have h0 (i : ι) (j : κ) : ΔH i j s ω = 0 := by simp [ΔH, H₁, H₂, hs]
      simp [h0, mul_nonneg (sq_nonneg C₂) (sq_nonneg _)]
  have hΔH_bi (i : ι) (j : κ) : BrownianIntegrable 𝒢 P (ΔH i j) := by
    have hpred : IsStronglyPredictable 𝒢 (ΔH i j) :=
      (hX₁.locallyBrownianIntegrable_diffusion i j).isStronglyPredictable.sub
        (hX₂.locallyBrownianIntegrable_diffusion i j).isStronglyPredictable
    refine ⟨hpred, fun R ↦ ?_⟩
    rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← nnvolume_def]
    have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) R)) := ⟨by simp⟩
    let S : Ω → ℝ := fun ω ↦ C₂ * sSup ((fun t : ℝ≥0 ↦ ‖Δ t ω‖) '' Set.Iic T)
    have hS_lp : MemLp (fun q : ℝ≥0 × Ω ↦ S q.2) 2
        ((nnvolume.restrict (Set.Ioc (0 : ℝ≥0) R)).prod P) :=
      (hΔ_sup.memLp_sSup_norm.const_mul C₂).comp_snd _
    have hsm : AEStronglyMeasurable (Function.uncurry (ΔH i j))
        ((nnvolume.restrict (Set.Ioc (0 : ℝ≥0) R)).prod P) :=
      (hpred.mono 𝒢.predictable_le_prod).aestronglyMeasurable
    refine hS_lp.mono hsm (.of_forall fun ⟨s, ω⟩ ↦ ?_)
    dsimp only [Function.uncurry, S]
    have hS_nn : 0 ≤ sSup ((fun t : ℝ≥0 ↦ ‖Δ t ω‖) '' Set.Iic T) :=
      sSup_norm_image_Iic_nonneg (T := T) (fun t ↦ Δ t ω)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg hC₂ hS_nn)]
    have hsq_ij : (ΔH i j s ω) ^ 2 ≤ (C₂ * sSup ((fun t : ℝ≥0 ↦ ‖Δ t ω‖) '' Set.Iic T)) ^ 2 := by
      have h1s : (ΔH i j s ω) ^ 2 ≤ ∑ j' : κ, (ΔH i j' s ω) ^ 2 :=
        Finset.single_le_sum (fun j' _ ↦ sq_nonneg (ΔH i j' s ω)) (Finset.mem_univ j)
      have h2s : ∑ j' : κ, (ΔH i j' s ω) ^ 2 ≤ ∑ i' : ι, ∑ j' : κ, (ΔH i' j' s ω) ^ 2 :=
        Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ sq_nonneg (ΔH i' j' s ω))
          (Finset.mem_univ i)
      have h3s : C₂ ^ 2 * ‖Δ (min s T) ω‖ ^ 2 ≤
          (C₂ * sSup ((fun t : ℝ≥0 ↦ ‖Δ t ω‖) '' Set.Iic T)) ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
          (norm_le_sSup_image_Iic_of_le (min_le_right s T) (hΔ_sup.continuousOn_path ω)) 2)
          (sq_nonneg _)
      exact (h1s.trans h2s).trans ((hΔH_pt s ω).trans h3s)
    rwa [← abs_of_nonneg (mul_nonneg hC₂ hS_nn), ← sq_le_sq]
  have hsub_ind (i : ι) (j : κ) :=
    (hB𝒢.coord_isFilteredPreBrownianReal j).localItoIntegral_sub_indist (hcB j)
      (hX₁.locallyBrownianIntegrable_diffusion i j) (hX₂.locallyBrownianIntegrable_diffusion i j)
  have hito_ind (i : ι) (j : κ) :=
    (hB𝒢.coord_isFilteredPreBrownianReal j).localItoIntegral_eq_itoIntegral_indist (hcB j)
      (hΔH_bi i j)
  have hΔ_bd : ∀ᵐ ω ∂P, ∀ t ≤ T,
      ‖Δ t ω‖ ≤ ‖ξ₁ ω - ξ₂ ω‖ + (∫ s in Set.Icc (0 : ℝ) t, 0 + C₁ * ‖Δ s.toNNReal ω‖) +
        ‖WithLp.toLp 2 (fun i : ι ↦ indepMultiIto hB𝒢 (fun j ↦ ΔH i j) t ω)‖ := by
    filter_upwards [hX₁.ae_eq_integral, hX₂.ae_eq_integral, hX₁.ae_integrableOn_drift,
      hX₂.ae_integrableOn_drift,
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hsub_ind i j,
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hito_ind i j]
      with ω h1 h2 hb1 hb2 hsub hito t ht
    have hsub_cc : Set.Icc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) T :=
      Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht)
    have hb1_t := hb1.mono_set hsub_cc
    have hb2_t := hb2.mono_set hsub_cc
    let g : ℝ → EuclideanSpace ℝ ι :=
      fun s ↦ b s.toNNReal (X₁ s.toNNReal ω) - b s.toNNReal (X₂ s.toNNReal ω)
    let Vω : EuclideanSpace ℝ ι :=
      WithLp.toLp 2 (fun i : ι ↦ indepMultiIto hB𝒢 (fun j ↦ ΔH i j) t ω)
    have hΔ_vec : Δ t ω = (ξ₁ ω - ξ₂ ω) + (∫ s in Set.Icc (0 : ℝ) t, g s) + Vω := by
      ext i
      dsimp only [Δ, Vω]
      change X₁ t ω i - X₂ t ω i =
        (ξ₁ ω i - ξ₂ ω i) + (∫ s in Set.Icc (0 : ℝ) t, g s) i +
          indepMultiIto hB𝒢 (fun j ↦ ΔH i j) t ω
      rw [h1 t ht i, h2 t ht i]
      have hcoord_g : (∫ s in Set.Icc (0 : ℝ) t, g s) i =
          (∫ s in Set.Icc (0 : ℝ) t, b s.toNNReal (X₁ s.toNNReal ω) i) -
            (∫ s in Set.Icc (0 : ℝ) t, b s.toNNReal (X₂ s.toNNReal ω) i) := by
        let L : EuclideanSpace ℝ ι →L[ℝ] ℝ := EuclideanSpace.proj i
        change L (∫ s in Set.Icc (0 : ℝ) t,
            ((fun s : ℝ ↦ b s.toNNReal (X₁ s.toNNReal ω)) -
              fun s : ℝ ↦ b s.toNNReal (X₂ s.toNNReal ω)) s) =
          (∫ s in Set.Icc (0 : ℝ) t, L (b s.toNNReal (X₁ s.toNNReal ω))) -
            (∫ s in Set.Icc (0 : ℝ) t, L (b s.toNNReal (X₂ s.toNNReal ω)))
        rw [(ContinuousLinearMap.integral_comp_comm L (hb1_t.sub hb2_t)).symm]
        simp_rw [Pi.sub_apply, map_sub]
        rw [integral_sub (L.integrable_comp hb1_t) (L.integrable_comp hb2_t)]
      have hsum_ito :
          (∑ j : κ, (hB𝒢.coord_isFilteredPreBrownianReal j).localItoIntegral (H₁ i j) t ω) -
            (∑ j : κ, (hB𝒢.coord_isFilteredPreBrownianReal j).localItoIntegral (H₂ i j) t ω) =
            indepMultiIto hB𝒢 (fun j ↦ ΔH i j) t ω := by
        rw [indepMultiIto_apply, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hsub_t := hsub i j t
        have hito_t := hito i j t
        dsimp only [Pi.sub_apply] at hsub_t
        rw [← hsub_t]
        exact hito_t
      linarith only [hcoord_g, hsum_ito]
    have hnorm_g :
        ∫ s in Set.Icc (0 : ℝ) t, ‖g s‖ ≤
          ∫ s in Set.Icc (0 : ℝ) t, 0 + C₁ * ‖Δ s.toNNReal ω‖ := by
      have hΔ_cont_on : ContinuousOn (fun s : ℝ ↦ 0 + C₁ * ‖Δ s.toNNReal ω‖) (Set.Icc (0 : ℝ) t) :=
        continuousOn_const.add (continuousOn_const.mul ((continuous_norm.comp_continuousOn
          (hΔ_sup.continuousOn_path ω)).comp
          (continuous_real_toNNReal.continuousOn : ContinuousOn Real.toNNReal (Set.Icc (0 : ℝ) t))
          fun s hs ↦ (Real.toNNReal_le_iff_le_coe.mpr hs.2).trans ht))
      refine setIntegral_mono_on (hb1_t.sub hb2_t).norm hΔ_cont_on.integrableOn_Icc
        measurableSet_Icc fun s hs ↦ ?_
      have hsT : s.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.mpr hs.2).trans ht
      simpa [g, Δ] using hb_lip s.toNNReal hsT (X₁ s.toNNReal ω) (X₂ s.toNNReal ω)
    calc ‖Δ t ω‖ = ‖(ξ₁ ω - ξ₂ ω) + (∫ s in Set.Icc (0 : ℝ) t, g s) + Vω‖ := by rw [hΔ_vec]
      _ ≤ ‖ξ₁ ω - ξ₂ ω‖ + ‖∫ s in Set.Icc (0 : ℝ) t, g s‖ + ‖Vω‖ :=
            (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ ≤ ‖ξ₁ ω - ξ₂ ω‖ + (∫ s in Set.Icc (0 : ℝ) t, ‖g s‖) + ‖Vω‖ := by
            gcongr; exact norm_integral_le_integral_norm _
      _ ≤ ‖ξ₁ ω - ξ₂ ω‖ + (∫ s in Set.Icc (0 : ℝ) t, 0 + C₁ * ‖Δ s.toNNReal ω‖) + ‖Vω‖ := by
            gcongr
  have hgron := integral_sq_sSup_le_of_ito_bound hB𝒢 hcB hΔ_sup hΔH_bi
    (hξ₁.sub hξ₂).norm (.of_forall fun _ ↦ norm_nonneg _)
    le_rfl hC₁ le_rfl (sq_nonneg C₂) hΔ_bd
    (.of_forall fun ω s _ hsT ↦ by simpa [min_eq_left hsT] using hΔH_pt s ω)
  simpa [Δ] using hgron

/-- **A priori `L²` supremum moment bound on `[0, T]`** for ANY `IsLocalStrongItoSDESolutionOn` with
`MemLp ξ 2 P` under linear growth of `(b, σ)` (via exit-time stopping and Fatou's lemma):
1. `HasContinuousSupMoment (ℱ.ambientNullAugmentation P) P T 2 X`
2. Explicit exponential `L²` supremum moment bound
3. `BrownianIntegrable` diffusion on `[0, T]` and `itoIntegral` equality. -/
theorem hasContinuousSupMoment_and_integral_sq_sSup_le
    {ι κ Ω : Type*} [Fintype ι] [Fintype κ] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : κ → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ j : κ, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω)) {T : ℝ≥0}
    {ξ : Ω → EuclideanSpace ℝ ι}
    {b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σ : ℝ≥0 → EuclideanSpace ℝ ι → ι → κ → ℝ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι}
    (hX : IsLocalStrongItoSDESolutionOn hB T ξ b σ X) (hξ_lp : MemLp ξ 2 P)
    {K : ℝ} (hK : 0 ≤ K)
    (hb_growth : ∀ t ≤ T, ∀ x, ‖b t x‖ ≤ K * (1 + ‖x‖))
    (hσ_growth : ∀ t ≤ T, ∀ x,
      ∑ i : ι, ∑ j : κ, (σ t x i j) ^ 2 ≤ K ^ 2 * (1 + ‖x‖) ^ 2) :
    HasContinuousSupMoment (ℱ.ambientNullAugmentation P) P T 2 X ∧
      ∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Set.Iic T)) ^ 2 ∂P ≤
        (3 * ∫ ω, ‖ξ ω‖ ^ 2 ∂P + 6 * K ^ 2 * (T : ℝ) * ((T : ℝ) + 4)) *
          Real.exp (6 * K ^ 2 * ((T : ℝ) + 4) * (T : ℝ)) ∧
      (∀ (i : ι) (j : κ), BrownianIntegrable (ℱ.ambientNullAugmentation P) P
        (fun s ω ↦ if s ≤ T then σ s (X (min s T) ω) i j else 0)) ∧
      (∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i : ι,
        X t ω i = ξ ω i +
          (∫ s in Set.Icc (0 : ℝ) t, b s.toNNReal (X s.toNNReal ω) i) +
          ∑ j : κ, (hB.ambientNullAugmentation.coord_isFilteredPreBrownianReal j).itoIntegral
            (fun s ω' ↦ if s ≤ T then σ s (X (min s T) ω') i j else 0) t ω) := by
  have := hB.isProbabilityMeasure
  let 𝒢 := ℱ.ambientNullAugmentation P
  let hB𝒢 := hB.ambientNullAugmentation
  let Y : ℝ≥0 → Ω → EuclideanSpace ℝ ι := fun s ω ↦ X (min s T) ω
  have hY_ad : StronglyAdapted 𝒢 Y := fun t ↦
    (hX.stronglyMeasurable (min_le_right t T)).mono (𝒢.mono (min_le_left t T))
  have hY_cont (ω : Ω) : Continuous (fun t ↦ Y t ω) :=
    (hX.continuousOn_path ω).comp_continuous (continuous_id.min continuous_const)
      fun t ↦ min_le_right t T
  let Z : ℝ≥0 → Ω → ℝ := fun s ω ↦ ‖Y s ω‖
  have hZ_ad : Adapted 𝒢 Z := fun t ↦ (hY_ad t).norm.measurable
  have hZ_cont (ω : Ω) : Continuous (fun t ↦ Z t ω) := continuous_norm.comp (hY_cont ω)
  let C_bd : ℝ :=
    (3 * ∫ ω, ‖ξ ω‖ ^ 2 ∂P + 6 * K ^ 2 * (T : ℝ) * ((T : ℝ) + 4)) *
      Real.exp (6 * K ^ 2 * ((T : ℝ) + 4) * (T : ℝ))
  have hcoe_min (t : ℝ≥0) (τ : WithTop ℝ≥0) :
      (((min (t : WithTop ℝ≥0) τ).untopA : ℝ≥0) : WithTop ℝ≥0) = min (t : WithTop ℝ≥0) τ := by
    have hne : min (t : WithTop ℝ≥0) τ ≠ ⊤ :=
      ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
    cases h : min (t : WithTop ℝ≥0) τ with
    | top => exact absurd h hne
    | coe a => rfl
  have hstop_bd (R : ℕ) :
      let r : ℝ := (R : ℝ) + 1
      let τ : Ω → WithTop ℝ≥0 := fun ω ↦ Function.hittingAfter (Z · ω) (Metric.ball (0 : ℝ) r)ᶜ 0
      Integrable (fun ω ↦ (sSup ((fun t : ℝ≥0 ↦ ‖stoppedProcess Y τ t ω‖) '' Set.Iic T)) ^ 2) P ∧
        ∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖stoppedProcess Y τ t ω‖) '' Set.Iic T)) ^ 2 ∂P ≤ C_bd := by
    intro r τ
    have hr : (1 : ℝ) ≤ r := by dsimp only [r]; linarith only [Nat.cast_nonneg (α := ℝ) R]
    have hτ : IsStoppingTime 𝒢 τ :=
      hZ_ad.isStoppingTime_hittingAfter_compl_of_isOpen hZ_cont Metric.isOpen_ball 0
    let Yτ : ℝ≥0 → Ω → EuclideanSpace ℝ ι := stoppedProcess Y τ
    have hYτ_ad : StronglyAdapted 𝒢 Yτ :=
      ((hY_ad.isStronglyProgressive_of_isRightContinuous
        (fun ω ↦ (hY_cont ω).isRightContinuous)).stoppedProcess hτ).stronglyAdapted
    have hYτ_cont (ω : Ω) : Continuous (fun t ↦ Yτ t ω) := continuous_stoppedProcess (hY_cont ω) τ
    have hY_bd {u : ℝ≥0} {ω : Ω} (hu : (u : WithTop ℝ≥0) ≤ τ ω)
        (hpos : (0 : WithTop ℝ≥0) < τ ω) : ‖Y u ω‖ ≤ r :=
      hittingAfter_ball_norm_le (hZ_cont ω) (fun t ↦ norm_nonneg _) hu hpos
    have hYτ_bd_ae : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ‖Yτ t ω‖ ≤ max ‖ξ ω‖ r := by
      filter_upwards [hX.eval_zero_ae_eq hcB] with ω h0 t
      rcases eq_or_lt_of_le (zero_le : (0 : WithTop ℝ≥0) ≤ τ ω) with h0τ | hpos
      · have hτ0 : τ ω = 0 := h0τ.symm
        have hmin : (min (t : WithTop ℝ≥0) (τ ω)).untopA = 0 := by
          rw [hτ0, min_eq_right (zero_le : (0 : WithTop ℝ≥0) ≤ t)]; rfl
        rw [show Yτ t ω = Y 0 ω from by dsimp only [Yτ]; rw [stoppedProcess_apply_min_untopA, hmin]]
        dsimp only [Y]
        rw [min_eq_left (zero_le : (0 : ℝ≥0) ≤ T), h0]
        exact le_max_left _ _
      · let u : ℝ≥0 := (min (t : WithTop ℝ≥0) (τ ω)).untopA
        have huτ : (u : WithTop ℝ≥0) ≤ τ ω := (hcoe_min t (τ ω)).symm ▸ min_le_right _ _
        rw [show Yτ t ω = Y u ω from stoppedProcess_apply_min_untopA Y τ t ω]
        exact (hY_bd huτ hpos).trans (le_max_right _ _)
    have hB_mem : MemLp (fun ω ↦ max ‖ξ ω‖ r) 2 P := by
      have hmax_le (ω : Ω) : ‖max ‖ξ ω‖ r‖ ≤ ‖(‖ξ ω‖ + r)‖ := by
        rw [Real.norm_of_nonneg (le_max_of_le_left (norm_nonneg _)),
          Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (by linarith only [hr]))]
        exact max_le (by linarith only [hr]) (by linarith only [norm_nonneg (ξ ω)])
      have hmeas : AEStronglyMeasurable (fun ω ↦ max ‖ξ ω‖ r) P :=
        (hξ_lp.aestronglyMeasurable.norm.aemeasurable.sup aemeasurable_const).aestronglyMeasurable
      exact (hξ_lp.norm.add (memLp_const r)).mono hmeas (.of_forall hmax_le)
    have hYτ_sup : HasContinuousSupMoment 𝒢 P T 2 Yτ :=
      hasContinuousSupMoment_of_continuous_ae_bdd T hYτ_ad hYτ_cont hB_mem
        (hYτ_bd_ae.mono fun ω hω t _ ↦ hω t)
    let H : ι → κ → ℝ≥0 → Ω → ℝ :=
      fun i j s ω ↦ if s ≤ T then σ s (Y s ω) i j else 0
    let Hτ : ι → κ → ℝ≥0 → Ω → ℝ :=
      fun i j s ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then H i j s ω else 0
    have hH_loc (i : ι) (j : κ) : LocallyBrownianIntegrable 𝒢 P (H i j) :=
      hX.locallyBrownianIntegrable_diffusion i j
    have hHτ_pt (s : ℝ≥0) (hs0 : 0 < s) (ω : Ω) :
        (s ≤ T → ∑ i : ι, ∑ j : κ, (Hτ i j s ω) ^ 2 ≤ 2 * K ^ 2 + 2 * K ^ 2 * ‖Yτ s ω‖ ^ 2) ∧
          ∀ i j, |Hτ i j s ω| ≤ K * (1 + r) := by
      by_cases hsτ : (s : WithTop ℝ≥0) ≤ τ ω
      · by_cases hsT : s ≤ T
        · have hpos : (0 : WithTop ℝ≥0) < τ ω :=
            lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hs0) hsτ
          have hY_le := hY_bd hsτ hpos
          have hY_eq : Y s ω = Yτ s ω := (stoppedProcess_eq_of_le hsτ).symm
          have hsig := hσ_growth s hsT (Y s ω)
          have heq (i : ι) (j : κ) : Hτ i j s ω = σ s (Y s ω) i j := by
            simp only [Hτ, H, hsτ, hsT, ↓reduceIte]
          have hsum_le :
              ∑ i : ι, ∑ j : κ, (Hτ i j s ω) ^ 2 ≤ 2 * K ^ 2 + 2 * K ^ 2 * ‖Yτ s ω‖ ^ 2 := by
            simp_rw [heq]
            refine hsig.trans ?_
            rw [hY_eq]
            have h1y : (1 + ‖Yτ s ω‖) ^ 2 ≤ 2 + 2 * ‖Yτ s ω‖ ^ 2 := by
              have hsq := sq_nonneg (1 - ‖Yτ s ω‖)
              linarith only [hsq]
            have hmul := mul_le_mul_of_nonneg_left h1y (sq_nonneg K)
            linarith only [hmul]
          refine ⟨fun _ ↦ hsum_le, fun i j ↦ ?_⟩
          have hsq_ij : (Hτ i j s ω) ^ 2 ≤ (K * (1 + r)) ^ 2 := by
            have h1s : (Hτ i j s ω) ^ 2 ≤ ∑ j' : κ, (Hτ i j' s ω) ^ 2 :=
              Finset.single_le_sum (fun j' _ ↦ sq_nonneg (Hτ i j' s ω)) (Finset.mem_univ j)
            have h2s : ∑ j' : κ, (Hτ i j' s ω) ^ 2 ≤ ∑ i' : ι, ∑ j' : κ, (Hτ i' j' s ω) ^ 2 :=
              Finset.single_le_sum
                (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ sq_nonneg (Hτ i' j' s ω))
                (Finset.mem_univ i)
            have h3s : ∑ i' : ι, ∑ j' : κ, (Hτ i' j' s ω) ^ 2 ≤ K ^ 2 * (1 + r) ^ 2 := by
              simp_rw [heq]
              exact hsig.trans (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by linarith only [norm_nonneg (Y s ω)])
                  (by linarith only [hY_le]) 2) (sq_nonneg K))
            exact (h1s.trans h2s).trans (h3s.trans_eq (mul_pow K (1 + r) 2).symm)
          have hr_nn : 0 ≤ K * (1 + r) := mul_nonneg hK (by linarith only [hr])
          rwa [← abs_of_nonneg hr_nn, ← sq_le_sq]
        · have h0 (i : ι) (j : κ) : Hτ i j s ω = 0 := by
            simp only [Hτ, H, hsT, ↓reduceIte, ite_self]
          exact ⟨fun h ↦ absurd h hsT, fun i j ↦ by
            rw [h0 i j, abs_zero]; exact mul_nonneg hK (by linarith only [hr])⟩
      · have h0 (i : ι) (j : κ) : Hτ i j s ω = 0 := by
          simp only [Hτ, hsτ, ↓reduceIte]
        refine ⟨fun _ ↦ ?_, fun i j ↦ by
          rw [h0 i j, abs_zero]; exact mul_nonneg hK (by linarith only [hr])⟩
        simp only [h0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          Finset.sum_const_zero]
        positivity
    have hHτ_bi (i : ι) (j : κ) : BrownianIntegrable 𝒢 P (Hτ i j) := by
      have hpred : IsStronglyPredictable 𝒢 (Hτ i j) :=
        ((hH_loc i j).ite_le hτ).isStronglyPredictable
      refine ⟨hpred, fun R' ↦ ?_⟩
      rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← nnvolume_def]
      have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) R')) := ⟨by simp⟩
      have hconst : MemLp (fun _ : ℝ≥0 × Ω ↦ K * (1 + r)) 2
          ((nnvolume.restrict (Set.Ioc (0 : ℝ≥0) R')).prod P) := memLp_const _
      have hsm : AEStronglyMeasurable (Function.uncurry (Hτ i j))
          ((nnvolume.restrict (Set.Ioc (0 : ℝ≥0) R')).prod P) :=
        (hpred.mono 𝒢.predictable_le_prod).aestronglyMeasurable
      refine hconst.mono hsm ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
        with ⟨s, ω⟩ hs
      dsimp only [Function.uncurry]
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg hK (by linarith only [hr]))]
      exact (hHτ_pt s hs.1 ω).2 i j
    have hstop_ind (i : ι) (j : κ) :=
      (hB𝒢.coord_isFilteredPreBrownianReal j).stoppedProcess_localItoIntegral_indist (hcB j)
        (hH_loc i j) hτ
    have hito_ind (i : ι) (j : κ) :=
      (hB𝒢.coord_isFilteredPreBrownianReal j).localItoIntegral_eq_itoIntegral_indist (hcB j)
        (hHτ_bi i j)
    have hYτ_bd : ∀ᵐ ω ∂P, ∀ t ≤ T,
        ‖Yτ t ω‖ ≤ ‖ξ ω‖ + (∫ s in Set.Icc (0 : ℝ) t, K + K * ‖Yτ s.toNNReal ω‖) +
          ‖WithLp.toLp 2 (fun i : ι ↦ indepMultiIto hB𝒢 (fun j ↦ Hτ i j) t ω)‖ := by
      filter_upwards [hX.ae_eq_integral, hX.ae_integrableOn_drift,
        ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hstop_ind i j,
        ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hito_ind i j]
        with ω hω hbw hs_ind hito t ht
      let u : ℝ≥0 := (min (t : WithTop ℝ≥0) (τ ω)).untopA
      have hut : u ≤ t :=
        WithTop.coe_le_coe.mp ((hcoe_min t (τ ω)).symm ▸ min_le_left _ _)
      have huT : u ≤ T := hut.trans ht
      have hsub_u : Set.Icc (0 : ℝ) u ⊆ Set.Icc (0 : ℝ) T :=
        Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr huT)
      have hb_u := hbw.mono_set hsub_u
      let g : ℝ → EuclideanSpace ℝ ι := fun s ↦ b s.toNNReal (X s.toNNReal ω)
      let Vω : EuclideanSpace ℝ ι :=
        WithLp.toLp 2 (fun i : ι ↦ indepMultiIto hB𝒢 (fun j ↦ Hτ i j) t ω)
      have hYτ_vec : Yτ t ω = ξ ω + (∫ s in Set.Icc (0 : ℝ) u, g s) + Vω := by
        ext i
        dsimp only [Yτ, Vω]
        rw [stoppedProcess_apply_min_untopA]
        dsimp only [Y]
        rw [min_eq_left huT]
        change X u ω i = ξ ω i + (∫ s in Set.Icc (0 : ℝ) u, g s) i +
          indepMultiIto hB𝒢 (fun j ↦ Hτ i j) t ω
        rw [hω u huT i]
        have hcoord_g : (∫ s in Set.Icc (0 : ℝ) u, g s) i =
            ∫ s in Set.Icc (0 : ℝ) u, b s.toNNReal (X s.toNNReal ω) i := by
          change (EuclideanSpace.proj i) (∫ s in Set.Icc (0 : ℝ) u, g s) = _
          exact (ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj i) hb_u).symm
        have hsum_ito :
            (∑ j : κ, (hB𝒢.coord_isFilteredPreBrownianReal j).localItoIntegral (H i j) u ω) =
              indepMultiIto hB𝒢 (fun j ↦ Hτ i j) t ω := by
          rw [indepMultiIto_apply]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hst := hs_ind i j t
          rw [stoppedProcess_apply_min_untopA] at hst
          rw [hst, hito i j t]
        have hcongr_sum :
            (∑ j : κ, (hB𝒢.coord_isFilteredPreBrownianReal j).localItoIntegral
              (fun s ω' ↦ if s ≤ T then σ s (X (min s T) ω') i j else 0) u ω) =
              ∑ j : κ, (hB𝒢.coord_isFilteredPreBrownianReal j).localItoIntegral (H i j) u ω := rfl
        rw [hcongr_sum]
        linarith only [hcoord_g, hsum_ito]
      have hnorm_g :
          ∫ s in Set.Icc (0 : ℝ) u, ‖g s‖ ≤
            ∫ s in Set.Icc (0 : ℝ) t, K + K * ‖Yτ s.toNNReal ω‖ := by
        have hYτ_int : IntegrableOn (fun s : ℝ ↦ K + K * ‖Yτ s.toNNReal ω‖) (Set.Icc (0 : ℝ) t) :=
          ((continuousOn_const.add (continuousOn_const.mul ((continuous_norm.comp
            (hYτ_cont ω)).comp_continuousOn
            continuous_real_toNNReal.continuousOn))).integrableOn_Icc)
        have h1 : ∫ s in Set.Icc (0 : ℝ) u, ‖g s‖ ≤
            ∫ s in Set.Icc (0 : ℝ) u, (K + K * ‖Yτ s.toNNReal ω‖) := by
          have h0_null : (volume.restrict (Set.Icc (0 : ℝ) u)) ({0} : Set ℝ) = 0 := by
            rw [Measure.restrict_apply (measurableSet_singleton 0)]; simp
          refine setIntegral_mono_ae_restrict hb_u.norm (hYτ_int.mono_set
            (Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hut))) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc, compl_mem_ae_iff.mpr h0_null]
            with s hs _
          have hsu_coe : s.toNNReal ≤ u := Real.toNNReal_le_iff_le_coe.mpr hs.2
          have hsT : s.toNNReal ≤ T := hsu_coe.trans huT
          have hsτ : (s.toNNReal : WithTop ℝ≥0) ≤ τ ω := by
            have huτ : (u : WithTop ℝ≥0) ≤ τ ω :=
              (hcoe_min t (τ ω)).symm ▸ min_le_right _ _
            exact (WithTop.coe_le_coe.mpr hsu_coe).trans huτ
          have hYτ_eq : Yτ s.toNNReal ω = X s.toNNReal ω := by
            dsimp only [Yτ]
            rw [stoppedProcess_eq_of_le hsτ]
            simp [Y, min_eq_left hsT]
          rw [hYτ_eq]
          exact (hb_growth s.toNNReal hsT (X s.toNNReal ω)).trans (by
            linarith only [mul_le_mul_of_nonneg_left (norm_nonneg (X s.toNNReal ω)) hK])
        have h2 : ∫ s in Set.Icc (0 : ℝ) u, (K + K * ‖Yτ s.toNNReal ω‖) ≤
            ∫ s in Set.Icc (0 : ℝ) t, (K + K * ‖Yτ s.toNNReal ω‖) :=
          setIntegral_mono_set hYτ_int (.of_forall fun _ ↦ by positivity)
            (Eventually.of_forall (Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hut)))
        exact h1.trans h2
      calc ‖Yτ t ω‖ = ‖ξ ω + (∫ s in Set.Icc (0 : ℝ) u, g s) + Vω‖ := by rw [hYτ_vec]
        _ ≤ ‖ξ ω‖ + ‖∫ s in Set.Icc (0 : ℝ) u, g s‖ + ‖Vω‖ :=
              (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
        _ ≤ ‖ξ ω‖ + (∫ s in Set.Icc (0 : ℝ) u, ‖g s‖) + ‖Vω‖ := by
              gcongr; exact norm_integral_le_integral_norm _
        _ ≤ ‖ξ ω‖ + (∫ s in Set.Icc (0 : ℝ) t, K + K * ‖Yτ s.toNNReal ω‖) + ‖Vω‖ := by
              gcongr
    have hgron := integral_sq_sSup_le_of_ito_bound hB𝒢 hcB hYτ_sup hHτ_bi
      hξ_lp.norm (.of_forall fun _ ↦ norm_nonneg _) hK hK
      (by positivity : 0 ≤ 2 * K ^ 2) (by positivity : 0 ≤ 2 * K ^ 2) hYτ_bd
      (.of_forall fun ω s hs0 hsT ↦ (hHτ_pt s hs0 ω).1 hsT)
    refine ⟨hYτ_sup.memLp_sSup_norm.integrable_sq, hgron.trans_eq ?_⟩
    have h1 : 3 * ∫ ω, ‖ξ ω‖ ^ 2 ∂P + 6 * K ^ 2 * (T : ℝ) ^ 2 + 12 * (2 * K ^ 2) * (T : ℝ) =
        3 * ∫ ω, ‖ξ ω‖ ^ 2 ∂P + 6 * K ^ 2 * (T : ℝ) * ((T : ℝ) + 4) := by ring
    have h2 : (6 * K ^ 2 * (T : ℝ) + 12 * (2 * K ^ 2)) * (T : ℝ) =
        6 * K ^ 2 * ((T : ℝ) + 4) * (T : ℝ) := by ring
    rw [h1, h2]
  let S_X : Ω → ℝ := fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Set.Iic T)
  let S_R : ℕ → Ω → ℝ := fun R ω ↦
    sSup ((fun t : ℝ≥0 ↦ ‖stoppedProcess Y
      (fun ω' ↦ Function.hittingAfter (Z · ω') (Metric.ball (0 : ℝ) ((R : ℝ) + 1))ᶜ 0)
      t ω‖) '' Set.Iic T)
  have hSX_meas : Measurable S_X := measurable_sSup_norm_image_Iic (T := T)
    (fun t ht ↦ (hX.stronglyMeasurable ht).mono (𝒢.le t)) hX.continuousOn_path
  have hSR_meas (R : ℕ) : Measurable (S_R R) := measurable_sSup_norm_image_Iic (T := T)
    (fun t _ ↦ ((((hY_ad.isStronglyProgressive_of_isRightContinuous
      (fun ω ↦ (hY_cont ω).isRightContinuous)).stoppedProcess
      (hZ_ad.isStoppingTime_hittingAfter_compl_of_isOpen
        hZ_cont Metric.isOpen_ball 0)).stronglyAdapted t).mono
      (𝒢.le t)))
    (fun ω ↦ (continuous_stoppedProcess (hY_cont ω) _).continuousOn)
  have hSR_lim (ω : Ω) : Tendsto (fun R ↦ S_R R ω) atTop (𝓝 (S_X ω)) := by
    have hev : ∀ᶠ R : ℕ in atTop,
        (T : WithTop ℝ≥0) <
          Function.hittingAfter (Z · ω) (Metric.ball (0 : ℝ) ((R : ℝ) + 1))ᶜ 0 :=
      (hZ_cont ω).eventually_lt_hittingAfter_compl
        (U := fun R : ℕ ↦ Metric.ball (0 : ℝ) ((R : ℝ) + 1))
        (fun _ ↦ Metric.isOpen_ball)
        (fun m n hmn x hx ↦ by
          simp only [Metric.mem_ball, dist_zero_right] at hx ⊢
          have : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
          linarith only [hx, this])
        (fun s ↦ by
          obtain ⟨N, hN⟩ := exists_nat_gt |Z s ω|
          exact ⟨N, by
            simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; linarith only [hN]⟩)
        T
    refine tendsto_const_nhds.congr' (hev.mono fun R hR ↦ ?_)
    dsimp only [S_R, S_X]
    congr 1
    ext v
    simp only [Set.mem_image]
    constructor <;> rintro ⟨t, ht, rfl⟩
    · have ht_lt : (t : WithTop ℝ≥0) ≤
          Function.hittingAfter (Z · ω) (Metric.ball (0 : ℝ) ((R : ℝ) + 1))ᶜ 0 :=
        (WithTop.coe_le_coe.mpr ht : (t : WithTop ℝ≥0) ≤ T).trans hR.le
      have hmin : min t T = t := min_eq_left (Set.mem_Iic.mp ht)
      exact ⟨t, ht, by
        rw [stoppedProcess_eq_of_le
          (τ := fun ω' ↦ Function.hittingAfter (Z · ω') (Metric.ball (0 : ℝ) ((R : ℝ) + 1))ᶜ 0)
          ht_lt]
        dsimp only [Y]; rw [hmin]⟩
    · have ht_lt : (t : WithTop ℝ≥0) ≤
          Function.hittingAfter (Z · ω) (Metric.ball (0 : ℝ) ((R : ℝ) + 1))ᶜ 0 :=
        (WithTop.coe_le_coe.mpr ht : (t : WithTop ℝ≥0) ≤ T).trans hR.le
      have hmin : min t T = t := min_eq_left (Set.mem_Iic.mp ht)
      exact ⟨t, ht, by
        rw [stoppedProcess_eq_of_le
          (τ := fun ω' ↦ Function.hittingAfter (Z · ω') (Metric.ball (0 : ℝ) ((R : ℝ) + 1))ᶜ 0)
          ht_lt]
        dsimp only [Y]; rw [hmin]⟩
  have hC_nn : 0 ≤ C_bd := by
    have hi : 0 ≤ ∫ ω, ‖ξ ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    exact mul_nonneg (by positivity) (Real.exp_pos _).le
  have hfatou : ∫⁻ ω, ENNReal.ofReal (S_X ω ^ 2) ∂P ≤ ENNReal.ofReal C_bd := by
    have hliminf_eq (ω : Ω) :
        ENNReal.ofReal (S_X ω ^ 2) =
          liminf (fun R ↦ ENNReal.ofReal (S_R R ω ^ 2)) atTop := by
      exact ((ENNReal.continuous_ofReal.tendsto _).comp
        (((continuous_pow 2).tendsto _).comp (hSR_lim ω))).liminf_eq.symm
    calc ∫⁻ ω, ENNReal.ofReal (S_X ω ^ 2) ∂P
        = ∫⁻ ω, liminf (fun R ↦ ENNReal.ofReal (S_R R ω ^ 2)) atTop ∂P := by
            simp_rw [← hliminf_eq]
      _ ≤ liminf (fun R ↦ ∫⁻ ω, ENNReal.ofReal (S_R R ω ^ 2) ∂P) atTop :=
            lintegral_liminf_le fun R ↦ ((hSR_meas R).pow_const 2).ennreal_ofReal
      _ ≤ ENNReal.ofReal C_bd := by
            refine liminf_le_of_frequently_le
              (Filter.Eventually.of_forall fun R ↦ ?_).frequently
            obtain ⟨hSR_int, hSR_le⟩ := hstop_bd R
            rw [← ofReal_integral_eq_lintegral_ofReal hSR_int (.of_forall fun _ ↦ sq_nonneg _)]
            exact ENNReal.ofReal_le_ofReal hSR_le
  have hSX2_int : Integrable (fun ω ↦ S_X ω ^ 2) P :=
    ⟨(hSX_meas.pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)).mpr
        (hfatou.trans_lt ENNReal.ofReal_lt_top)⟩
  have hSX_mem : MemLp S_X 2 P :=
    (memLp_two_iff_integrable_sq_norm hSX_meas.aestronglyMeasurable).mpr
      (hSX2_int.congr (.of_forall fun ω ↦ by
        dsimp only; rw [Real.norm_of_nonneg (sSup_norm_image_Iic_nonneg (T := T) (fun t ↦ X t ω))]))
  have hX_sup : HasContinuousSupMoment 𝒢 P T 2 X :=
    ⟨fun _ ht ↦ hX.stronglyMeasurable ht, hX.continuousOn_path, hSX_mem⟩
  have hX_bd : ∫ ω, S_X ω ^ 2 ∂P ≤ C_bd := by
    rw [← ENNReal.ofReal_le_ofReal_iff hC_nn,
      ofReal_integral_eq_lintegral_ofReal hSX2_int (.of_forall fun _ ↦ sq_nonneg _)]
    exact hfatou
  have hbi (i : ι) (j : κ) : BrownianIntegrable 𝒢 P
      (fun s ω ↦ if s ≤ T then σ s (X (min s T) ω) i j else 0) := by
    refine ⟨(hX.locallyBrownianIntegrable_diffusion i j).isStronglyPredictable, fun R ↦ ?_⟩
    rw [show (volume.restrict (Set.Ioc (0 : ℝ) (R : ℝ))).comap ((↑) : ℝ≥0 → ℝ) =
        nnvolume.restrict (Set.Ioc 0 R) by
      rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← nnvolume_def]]
    have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) R)) := ⟨by simp⟩
    have hS_prod : MemLp (fun q : ℝ≥0 × Ω ↦ K * (1 + S_X q.2)) 2
        ((nnvolume.restrict (Set.Ioc (0 : ℝ≥0) R)).prod P) :=
      ((memLp_const (1 : ℝ)).add hSX_mem).const_mul K |>.comp_snd _
    have hsm : AEStronglyMeasurable
        (Function.uncurry fun s (ω : Ω) ↦ if s ≤ T then σ s (X (min s T) ω) i j else 0)
        ((nnvolume.restrict (Set.Ioc (0 : ℝ≥0) R)).prod P) :=
      ((hX.locallyBrownianIntegrable_diffusion i j).isStronglyPredictable.mono
        𝒢.predictable_le_prod).aestronglyMeasurable
    refine hS_prod.mono hsm (.of_forall fun ⟨s, ω⟩ ↦ ?_)
    dsimp only [Function.uncurry]
    have hSX_nn : 0 ≤ S_X ω := sSup_norm_image_Iic_nonneg (T := T) (fun t ↦ X t ω)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg hK (by linarith only [hSX_nn]))]
    by_cases hs : s ≤ T
    · simp only [hs, ↓reduceIte, min_eq_left]
      have hsq_ij : (σ s (X s ω) i j) ^ 2 ≤ (K * (1 + S_X ω)) ^ 2 := by
        have h1s : (σ s (X s ω) i j) ^ 2 ≤ ∑ j' : κ, (σ s (X s ω) i j') ^ 2 :=
          Finset.single_le_sum (fun j' _ ↦ sq_nonneg (σ s (X s ω) i j')) (Finset.mem_univ j)
        have h2s : ∑ j' : κ, (σ s (X s ω) i j') ^ 2 ≤
            ∑ i' : ι, ∑ j' : κ, (σ s (X s ω) i' j') ^ 2 :=
          Finset.single_le_sum
            (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ sq_nonneg (σ s (X s ω) i' j'))
            (Finset.mem_univ i)
        have h3s : ∑ i' : ι, ∑ j' : κ, (σ s (X s ω) i' j') ^ 2 ≤ K ^ 2 * (1 + S_X ω) ^ 2 :=
          (hσ_growth s hs (X s ω)).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by linarith only [norm_nonneg (X s ω)])
              (by linarith only [norm_le_sSup_image_Iic_of_le hs (hX.continuousOn_path ω)]) 2)
            (sq_nonneg K))
        exact (h1s.trans h2s).trans (h3s.trans_eq (mul_pow K (1 + S_X ω) 2).symm)
      rwa [← abs_of_nonneg (mul_nonneg hK (by linarith only [hSX_nn])), ← sq_le_sq]
    · simp only [hs, ↓reduceIte, abs_zero]
      exact mul_nonneg hK (by linarith only [hSX_nn])
  exact ⟨hX_sup, hX_bd, hbi, hX.ae_eq_add_itoIntegral hcB hbi⟩

/-- **Global `HasContinuousSupMoment`, `L²` supremum moment bound, `BrownianIntegrable` diffusion,
and `itoIntegral` representation** for ANY global `IsLocalStrongItoSDESolution` with `MemLp ξ 2 P`
under linear growth on every finite horizon `[0, T]`. -/
theorem hasContinuousSupMoment_and_integral_sq_sSup_le_of_global
    {ι κ Ω : Type*} [Fintype ι] [Fintype κ] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : κ → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ j : κ, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {ξ : Ω → EuclideanSpace ℝ ι}
    {b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σ : ℝ≥0 → EuclideanSpace ℝ ι → ι → κ → ℝ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι}
    (hX : IsLocalStrongItoSDESolution hB ξ b σ X) (hξ_lp : MemLp ξ 2 P)
    (h_growth : ∀ T : ℝ≥0, ∃ K ≥ 0,
      (∀ t ≤ T, ∀ x, ‖b t x‖ ≤ K * (1 + ‖x‖)) ∧
      (∀ t ≤ T, ∀ x, ∑ i : ι, ∑ j : κ, (σ t x i j) ^ 2 ≤ K ^ 2 * (1 + ‖x‖) ^ 2)) :
    (∀ T : ℝ≥0, HasContinuousSupMoment (ℱ.ambientNullAugmentation P) P T 2 X) ∧
      (∀ T : ℝ≥0, ∀ {K : ℝ}, 0 ≤ K →
        (∀ t ≤ T, ∀ x, ‖b t x‖ ≤ K * (1 + ‖x‖)) →
        (∀ t ≤ T, ∀ x, ∑ i : ι, ∑ j : κ, (σ t x i j) ^ 2 ≤ K ^ 2 * (1 + ‖x‖) ^ 2) →
        ∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Set.Iic T)) ^ 2 ∂P ≤
          (3 * ∫ ω, ‖ξ ω‖ ^ 2 ∂P + 6 * K ^ 2 * (T : ℝ) * ((T : ℝ) + 4)) *
            Real.exp (6 * K ^ 2 * ((T : ℝ) + 4) * (T : ℝ))) ∧
      (∀ (i : ι) (j : κ), BrownianIntegrable (ℱ.ambientNullAugmentation P) P
        (fun s ω ↦ σ s (X s ω) i j)) ∧
      (∀ᵐ ω ∂P, ∀ (t : ℝ≥0) (i : ι),
        X t ω i = ξ ω i +
          (∫ s in Set.Icc (0 : ℝ) t, b s.toNNReal (X s.toNNReal ω) i) +
          ∑ j : κ, (hB.ambientNullAugmentation.coord_isFilteredPreBrownianReal j).itoIntegral
            (fun s ω' ↦ σ s (X s ω') i j) t ω) := by
  have hsup (T : ℝ≥0) : HasContinuousSupMoment (ℱ.ambientNullAugmentation P) P T 2 X := by
    obtain ⟨K, hK, hb, hσ⟩ := h_growth T
    exact (hasContinuousSupMoment_and_integral_sq_sSup_le hB hcB (hX.toOn hcB T) hξ_lp hK hb hσ).1
  have hbd (T : ℝ≥0) (K : ℝ) (hK : 0 ≤ K)
      (hb : ∀ t ≤ T, ∀ x, ‖b t x‖ ≤ K * (1 + ‖x‖))
      (hσ : ∀ t ≤ T, ∀ x, ∑ i : ι, ∑ j : κ, (σ t x i j) ^ 2 ≤ K ^ 2 * (1 + ‖x‖) ^ 2) :=
    (hasContinuousSupMoment_and_integral_sq_sSup_le hB hcB (hX.toOn hcB T) hξ_lp hK hb hσ).2.1
  have hbi (i : ι) (j : κ) :
      BrownianIntegrable (ℱ.ambientNullAugmentation P) P (fun s ω ↦ σ s (X s ω) i j) := by
    refine ⟨(hX.locallyBrownianIntegrable_diffusion i j).isStronglyPredictable, fun T ↦ ?_⟩
    obtain ⟨K, hK, hb, hσ⟩ := h_growth T
    have hbiT := (hasContinuousSupMoment_and_integral_sq_sSup_le hB hcB (hX.toOn hcB T)
      hξ_lp hK hb hσ).2.2.1 i j
    have hmem := hbiT.memLp T
    rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← nnvolume_def] at hmem ⊢
    refine hmem.ae_eq ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
      with ⟨s, ω⟩ hs
    dsimp only [Function.uncurry]
    have hsT : s ≤ T := hs.2
    simp [hsT]
  exact ⟨hsup, fun T {K} hK hb hσ ↦ hbd T K hK hb hσ, hbi, hX.ae_eq_add_itoIntegral hcB hbi⟩

end ProbabilityTheory

end
