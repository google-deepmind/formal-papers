module

public import PaperLib.Probability.StochasticDifferentialEquation.LipschitzWellPosedness.MomentBounds

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Picard Iteration and Finite-Horizon Strong Existence under Global Lipschitz Continuity

This module constructs strong solutions on `[0, T]` to multidimensional Itô SDEs on
`EuclideanSpace ℝ ι` under global Lipschitz continuity and origin boundedness on `[0, T]`, for
initial data `ξ ∈ L²(P)` measurable with respect to `(ℱ.ambientNullAugmentation P) 0`:

1. **Picard operator (`exists_picardNext`)**:
   maps any everywhere-continuous adapted process `Y` with `HasContinuousSupMoment 𝒢 P T 2 Y`
   to an everywhere-continuous adapted process `Z` with `HasContinuousSupMoment 𝒢 P T 2 Z`
   satisfying the SDE integral identity with `Y` inserted in the drift and diffusion.
2. **Power-factorial contraction & Borel–Cantelli convergence
   (`exists_strongItoSDESolutionOn_of_lipschitz`)**:
   iterates `X_{n+1} = Picard(X_n)` from `X_0 ≡ ξ`, proves
   `E[sup_{r ≤ t} ‖X_{n+1} r - X_n r‖^2] ≤ C₀ * (M * t)^n / n!` by induction on `n`, deduces
   almost-sure uniform Cauchy convergence on `[0, T]` via the first Borel–Cantelli lemma
   (`MeasureTheory.ae_eventually_notMem`), and passes to the `L²`-supremum limit via the
   multidimensional Doob `L²` inequality (`integral_sq_sSup_norm_indepMultiIto_le`).

## Main declarations

* `ProbabilityTheory.exists_strongItoSDESolutionOn_of_lipschitz`

## References

* A. Leroy, B. Leimkuhler, J. Latz, D. J. Higham, *Adaptive Stepsize Algorithms for Langevin
  Dynamics*, arXiv:2403.11993 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### Continuity from Lipschitz Hypotheses and Single Picard Step -/

section PicardStep

private lemma sSup_norm_image_Iic_nonneg {E : Type*} [NormedAddCommGroup E] {T : ℝ≥0}
    (f : ℝ≥0 → E) : 0 ≤ sSup ((fun t : ℝ≥0 ↦ ‖f t‖) '' Set.Iic T) :=
  Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _

private lemma continuous_of_norm_lip {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {f : E → F} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x y, ‖f x - f y‖ ≤ L * ‖x - y‖) : Continuous f := by
  refine Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε / (L + 1), by positivity, fun y hy ↦ ?_⟩
  rw [dist_eq_norm] at hy ⊢
  refine (hlip y x).trans_lt ?_
  have h1 : L * ‖y - x‖ < (L + 1) * (ε / (L + 1)) :=
    (mul_le_mul_of_nonneg_right (by linarith only) (norm_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_left hy (by positivity))
  rwa [mul_div_cancel₀ _ (by linarith only [hL] : L + 1 ≠ 0)] at h1

private lemma abs_sigma_sub_le_of_sq_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    {σ : EuclideanSpace ℝ ι → ι → κ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hσ_lip : ∀ x y, ∑ i : ι, ∑ j : κ, (σ x i j - σ y i j) ^ 2 ≤ C ^ 2 * ‖x - y‖ ^ 2)
    (i : ι) (j : κ) (x y : EuclideanSpace ℝ ι) : |σ x i j - σ y i j| ≤ C * ‖x - y‖ := by
  have h1s : (σ x i j - σ y i j) ^ 2 ≤ ∑ j' : κ, (σ x i j' - σ y i j') ^ 2 :=
    Finset.single_le_sum (fun j' _ ↦ sq_nonneg (σ x i j' - σ y i j')) (Finset.mem_univ j)
  have h2s : ∑ j' : κ, (σ x i j' - σ y i j') ^ 2 ≤
      ∑ i' : ι, ∑ j' : κ, (σ x i' j' - σ y i' j') ^ 2 :=
    Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ sq_nonneg (σ x i' j' - σ y i' j'))
      (Finset.mem_univ i)
  have hsq : (σ x i j - σ y i j) ^ 2 ≤ (C * ‖x - y‖) ^ 2 :=
    (h1s.trans h2s).trans ((hσ_lip x y).trans_eq (mul_pow C ‖x - y‖ 2).symm)
  rwa [← abs_of_nonneg (mul_nonneg hC (norm_nonneg _)), ← sq_le_sq]

private lemma continuous_sigma_coord {ι κ : Type*} [Fintype ι] [Fintype κ]
    {σ : EuclideanSpace ℝ ι → ι → κ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hσ_lip : ∀ x y, ∑ i : ι, ∑ j : κ, (σ x i j - σ y i j) ^ 2 ≤ C ^ 2 * ‖x - y‖ ^ 2)
    (i : ι) (j : κ) : Continuous (fun x ↦ σ x i j) :=
  continuous_of_norm_lip hC fun x y ↦ by
    simpa [Real.norm_eq_abs] using abs_sigma_sub_le_of_sq_sum hC hσ_lip i j x y

private lemma setIntegral_Ioc_nnvolume_eq_Icc_real {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ≥0 → E) (t : ℝ≥0) :
    (∫ s in Set.Ioc (0 : ℝ≥0) t, f s ∂nnvolume) = ∫ s in Set.Icc (0 : ℝ) t, f s.toNNReal := by
  rw [setIntegral_congr_set (ae_eq_set.mpr ⟨?_, ?_⟩), setIntegral_Icc_real_eq_nnvolume_Iic]
  · have hsub : Set.Ioc (0 : ℝ≥0) t \ Set.Iic t = ∅ := by
      ext s; simp only [Set.mem_sdiff, Set.mem_Ioc, Set.mem_Iic, Set.mem_empty_iff_false,
        iff_false, not_and, not_not]; exact fun h ↦ h.2
    simp [hsub]
  · have hsub : Set.Iic t \ Set.Ioc (0 : ℝ≥0) t ⊆ ({0} : Set ℝ≥0) := by
      intro s hs; simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_Ioc, not_and] at hs
      by_contra h0; exact hs.2 (pos_iff_ne_zero.mpr h0) hs.1
    exact measure_mono_null hsub (measure_singleton 0)

private lemma exists_picardNext
    {ι κ Ω : Type*} [Fintype ι] [Fintype κ] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : κ → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ j : κ, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω)) {T : ℝ≥0}
    {ξ : Ω → EuclideanSpace ℝ ι}
    (hξ_sm : StronglyMeasurable[(ℱ.ambientNullAugmentation P) 0] ξ)
    (hξ_lp : MemLp ξ 2 P)
    {b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σ : ℝ≥0 → EuclideanSpace ℝ ι → ι → κ → ℝ}
    (hb_meas : ∀ x, Measurable (fun t : ℝ≥0 ↦ b t x))
    (hσ_meas : ∀ x i j, Measurable (fun t : ℝ≥0 ↦ σ t x i j))
    {K : ℝ} (hK : 0 ≤ K)
    (hb_growth : ∀ t ≤ T, ∀ x, ‖b t x‖ ≤ K * (1 + ‖x‖))
    (hσ_growth : ∀ t ≤ T, ∀ x, ∑ i : ι, ∑ j : κ, (σ t x i j) ^ 2 ≤ K ^ 2 * (1 + ‖x‖) ^ 2)
    (hb_cont : ∀ t ≤ T, Continuous (b t))
    (hσ_cont : ∀ t ≤ T, ∀ i j, Continuous (fun x ↦ σ t x i j))
    (Y : ℝ≥0 → Ω → EuclideanSpace ℝ ι)
    (hY_sup : HasContinuousSupMoment (ℱ.ambientNullAugmentation P) P T 2 Y)
    (hY_cont : ∀ ω, Continuous (fun t ↦ Y t ω)) :
    ∃ Z : ℝ≥0 → Ω → EuclideanSpace ℝ ι,
      HasContinuousSupMoment (ℱ.ambientNullAugmentation P) P T 2 Z ∧
      (∀ ω, Continuous (fun t ↦ Z t ω)) ∧
      (∀ (i : ι) (j : κ), BrownianIntegrable (ℱ.ambientNullAugmentation P) P
        (fun s ω ↦ if s ≤ T then σ s (Y (min s T) ω) i j else 0)) ∧
      (∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i : ι,
        Z t ω i = ξ ω i +
          (∫ s in Set.Icc (0 : ℝ) t, b s.toNNReal (Y s.toNNReal ω) i) +
          ∑ j : κ, (hB.ambientNullAugmentation.coord_isFilteredPreBrownianReal j).itoIntegral
            (fun s ω' ↦ if s ≤ T then σ s (Y (min s T) ω') i j else 0) t ω) := by
  have := hB.isProbabilityMeasure
  let 𝒢 := ℱ.ambientNullAugmentation P
  let hB𝒢 := hB.ambientNullAugmentation
  have hY_pred : IsStronglyPredictable 𝒢 (fun s ω ↦ Y (min s T) ω) :=
    isStronglyPredictable_stopAt (fun t ht ↦ hY_sup.stronglyAdapted ht)
      fun ω ↦ (hY_cont ω).continuousOn
  let bY : ι → ℝ≥0 → Ω → ℝ := fun i s ω ↦ if s ≤ T then b s (Y (min s T) ω) i else 0
  have hbY_pred (i : ι) : IsStronglyPredictable 𝒢 (bY i) := by
    let f : ℝ≥0 → EuclideanSpace ℝ ι → ℝ := fun s x ↦ if s ≤ T then b s x i else 0
    have hf_meas (x : EuclideanSpace ℝ ι) : StronglyMeasurable (fun s : ℝ≥0 ↦ f s x) := by
      have hm : Measurable (fun s : ℝ≥0 ↦ b s x i) :=
        (EuclideanSpace.proj i).continuous.measurable.comp (hb_meas x)
      exact (hm.ite measurableSet_Iic measurable_const).stronglyMeasurable
    have hf_cont (s : ℝ≥0) : Continuous (f s) := by
      by_cases hs : s ≤ T
      · simp only [f, hs, ↓reduceIte]
        exact (EuclideanSpace.proj i).continuous.comp (hb_cont s hs)
      · simp only [f, hs, ↓reduceIte]; exact continuous_const
    exact isStronglyPredictable_comp_caratheodory hf_meas hf_cont hY_pred
  let D : ι → ℝ≥0 → Ω → ℝ := fun i t ω ↦ ∫ s in Set.Ioc 0 t, bY i s ω ∂nnvolume
  have hD_pred (i : ι) : IsStronglyPredictable 𝒢 (D i) :=
    isStronglyPredictable_integral_Ioc (hbY_pred i)
  have hD_ad (i : ι) : StronglyAdapted 𝒢 (D i) := (hD_pred i).stronglyAdapted
  let S_Y : Ω → ℝ := fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖Y t ω‖) '' Set.Iic T)
  have hSY_nn (ω : Ω) : 0 ≤ S_Y ω := sSup_norm_image_Iic_nonneg (T := T) (fun t ↦ Y t ω)
  have hbY_bd (i : ι) (s : ℝ≥0) (ω : Ω) : |bY i s ω| ≤ K * (1 + S_Y ω) := by
    by_cases hs : s ≤ T
    · simp only [bY, hs, ↓reduceIte]
      have hcoord : |b s (Y (min s T) ω) i| ≤ ‖b s (Y (min s T) ω)‖ := by
        rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le (b s (Y (min s T) ω)) i
      have hy : ‖Y (min s T) ω‖ ≤ S_Y ω :=
        norm_le_sSup_image_Iic_of_le (min_le_right s T) (hY_cont ω).continuousOn
      exact hcoord.trans ((hb_growth s hs (Y (min s T) ω)).trans
        (mul_le_mul_of_nonneg_left (by linarith only [hy]) hK))
    · simp only [bY, hs, ↓reduceIte, abs_zero]
      exact mul_nonneg hK (by linarith only [hSY_nn ω])
  have hbY_int (i : ι) (ω : Ω) (R : ℝ≥0) :
      IntegrableOn (fun s ↦ bY i s ω) (Set.Ioc 0 R) nnvolume := by
    have hsm : StronglyMeasurable (fun s ↦ bY i s ω) :=
      ((hbY_pred i).mono 𝒢.predictable_le_prod).comp_measurable
        (measurable_id.prodMk measurable_const)
    have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 R)) := ⟨by simp⟩
    refine (integrable_const (K * (1 + S_Y ω))).mono' hsm.aestronglyMeasurable
      (.of_forall fun s ↦ by rw [Real.norm_eq_abs]; exact hbY_bd i s ω)
  have hD_cont (i : ι) (ω : Ω) : Continuous (fun t ↦ D i t ω) :=
    continuous_integral_Ioc_of_forall_integrable (hbY_int i ω)
  have hσ_abs_bd : ∀ t ≤ T, ∀ x, ∀ i j, |σ t x i j| ≤ K * (1 + ‖x‖) := by
    intro t ht x i j
    have h1s : (σ t x i j) ^ 2 ≤ ∑ j' : κ, (σ t x i j') ^ 2 :=
      Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
    have h2s : ∑ j' : κ, (σ t x i j') ^ 2 ≤ ∑ i' : ι, ∑ j' : κ, (σ t x i' j') ^ 2 :=
      Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ i)
    have hsq : (σ t x i j) ^ 2 ≤ (K * (1 + ‖x‖)) ^ 2 :=
      (h1s.trans h2s).trans ((hσ_growth t ht x).trans_eq (mul_pow K (1 + ‖x‖) 2).symm)
    have hr : 0 ≤ K * (1 + ‖x‖) := mul_nonneg hK (by linarith only [norm_nonneg x])
    rwa [← abs_of_nonneg hr, ← sq_le_sq]
  have hσ_bi (i : ι) (j : κ) : BrownianIntegrable 𝒢 P
      (fun s ω ↦ if s ≤ T then σ s (Y (min s T) ω) i j else 0) :=
    brownianIntegrable_diffusion_of_hasContinuousSupMoment hσ_meas hσ_cont hK hσ_abs_bd hY_sup i j
  let H : ι → κ → ℝ≥0 → Ω → ℝ := fun i j s ω ↦ if s ≤ T then σ s (Y (min s T) ω) i j else 0
  let I_vec : ℝ≥0 → Ω → EuclideanSpace ℝ ι :=
    fun t ω ↦ WithLp.toLp 2 (fun i : ι ↦ indepMultiIto hB𝒢 (H i) t ω)
  have hI_ad : Adapted 𝒢 I_vec := fun t ↦ by
    let : MeasurableSpace Ω := 𝒢 t
    exact (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦
        ((hB𝒢.martingale_indepMultiIto hcB (hσ_bi i)).stronglyAdapted t).measurable)
  have hI_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ I_vec t ω) := by
    filter_upwards [ae_all_iff.mpr fun i ↦ hB𝒢.ae_continuous_indepMultiIto hcB (hσ_bi i)]
      with ω hω
    exact (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp (continuous_pi hω)
  obtain ⟨I_cont, hIc_ad, hIc_cont, hIc_ind⟩ :=
    exists_continuous_adapted_ambientNullAugmentation hI_ad hI_cont
  rw [show Filtration.ambientNullAugmentation P 𝒢 = 𝒢 from
    (Filtration.ambientNullAugmentation P).idempotent ℱ] at hIc_ad
  let Z : ℝ≥0 → Ω → EuclideanSpace ℝ ι :=
    fun t ω ↦ ξ ω + WithLp.toLp 2 (fun i : ι ↦ D i t ω) + I_cont t ω
  have hZ_ad : StronglyAdapted 𝒢 Z := fun t ↦ by
    let : MeasurableSpace Ω := 𝒢 t
    exact ((hξ_sm.mono (𝒢.mono bot_le)).add
      ((PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp_stronglyMeasurable
        ((measurable_pi_iff.mpr fun i ↦ (hD_ad i t).measurable).stronglyMeasurable))).add
      (hIc_ad t).stronglyMeasurable
  have hZ_cont (ω : Ω) : Continuous (fun t ↦ Z t ω) :=
    (continuous_const.add
      ((PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp (continuous_pi fun i ↦ hD_cont i ω))).add
      (hIc_cont ω)
  let S_I : Ω → ℝ := fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖I_vec t ω‖) '' Set.Iic T)
  have hSI_mem : MemLp S_I 2 P := (integral_sq_sSup_norm_indepMultiIto_le hB𝒢 hcB hσ_bi T).1
  let B_bd : Ω → ℝ := fun ω ↦
    ‖ξ ω‖ + Real.sqrt (Fintype.card ι) * K * (T : ℝ) * (1 + S_Y ω) + S_I ω
  have hB_mem : MemLp B_bd 2 P :=
    (hξ_lp.norm.add (((memLp_const (1 : ℝ)).add hY_sup.memLp_sSup_norm).const_mul
      (Real.sqrt (Fintype.card ι) * K * (T : ℝ)))).add hSI_mem
  have hZ_bd : ∀ᵐ ω ∂P, ∀ t ≤ T, ‖Z t ω‖ ≤ B_bd ω := by
    filter_upwards [hIc_ind, hI_cont] with ω hIc hIω t ht
    have hD_coord (i : ι) : |D i t ω| ≤ K * (T : ℝ) * (1 + S_Y ω) := by
      have h1 : |D i t ω| ≤ ∫ s in Set.Ioc 0 t, |bY i s ω| ∂nnvolume := by
        simpa [D, Real.norm_eq_abs] using norm_integral_le_integral_norm (fun s ↦ bY i s ω)
      have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 t)) := ⟨by simp⟩
      have h2 : ∫ s in Set.Ioc 0 t, |bY i s ω| ∂nnvolume ≤
          ∫ _ in Set.Ioc 0 t, K * (1 + S_Y ω) ∂nnvolume := by
        refine integral_mono (hbY_int i ω t).norm (integrable_const _) fun s ↦ ?_
        simpa [Real.norm_eq_abs] using hbY_bd i s ω
      have h3 : ∫ _ in Set.Ioc 0 t, K * (1 + S_Y ω) ∂nnvolume = (t : ℝ) * (K * (1 + S_Y ω)) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, nnvolume_Ioc, tsub_zero,
          ENNReal.coe_toReal]
      have h4 : (t : ℝ) * (K * (1 + S_Y ω)) ≤ K * (T : ℝ) * (1 + S_Y ω) := by
        have hK_sy : 0 ≤ K * (1 + S_Y ω) := mul_nonneg hK (by linarith only [hSY_nn ω])
        have htu := mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr ht) hK_sy
        linarith only [htu]
      exact h1.trans ((h2.trans_eq h3).trans h4)
    have hD_norm : ‖WithLp.toLp 2 (fun i : ι ↦ D i t ω)‖ ≤
        Real.sqrt (Fintype.card ι) * K * (T : ℝ) * (1 + S_Y ω) := by
      have hsq : ‖WithLp.toLp 2 (fun i : ι ↦ D i t ω)‖ ^ 2 ≤
          (Real.sqrt (Fintype.card ι) * K * (T : ℝ) * (1 + S_Y ω)) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hterm (i : ι) : ‖D i t ω‖ ^ 2 ≤ (K * (T : ℝ) * (1 + S_Y ω)) ^ 2 := by
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hD_coord i) 2
        refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hsqrt : (Real.sqrt (Fintype.card ι)) ^ 2 = (Fintype.card ι : ℝ) :=
          Real.sq_sqrt (Nat.cast_nonneg _)
        have heq : (Real.sqrt (Fintype.card ι) * K * (T : ℝ) * (1 + S_Y ω)) ^ 2 =
            (Fintype.card ι : ℝ) * (K * (T : ℝ) * (1 + S_Y ω)) ^ 2 := by
          calc (Real.sqrt (Fintype.card ι) * K * (T : ℝ) * (1 + S_Y ω)) ^ 2
              = (Real.sqrt (Fintype.card ι)) ^ 2 * (K * (T : ℝ) * (1 + S_Y ω)) ^ 2 := by ring
            _ = (Fintype.card ι : ℝ) * (K * (T : ℝ) * (1 + S_Y ω)) ^ 2 := by rw [hsqrt]
        exact heq.symm.le
      have hr : 0 ≤ Real.sqrt (Fintype.card ι) * K * (T : ℝ) * (1 + S_Y ω) :=
        mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hK) T.coe_nonneg)
          (by linarith only [hSY_nn ω])
      rwa [← abs_of_nonneg hr, ← abs_of_nonneg (norm_nonneg _), ← sq_le_sq]
    have hI_norm : ‖I_cont t ω‖ ≤ S_I ω := by
      rw [hIc t]; exact norm_le_sSup_image_Iic_of_le ht hIω.continuousOn
    calc ‖Z t ω‖ = ‖ξ ω + WithLp.toLp 2 (fun i : ι ↦ D i t ω) + I_cont t ω‖ := rfl
      _ ≤ ‖ξ ω‖ + ‖WithLp.toLp 2 (fun i : ι ↦ D i t ω)‖ + ‖I_cont t ω‖ :=
            (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ ≤ B_bd ω := by dsimp only [B_bd]; linarith only [hD_norm, hI_norm]
  have hZ_sup : HasContinuousSupMoment 𝒢 P T 2 Z :=
    hasContinuousSupMoment_of_continuous_ae_bdd T hZ_ad hZ_cont hB_mem hZ_bd
  refine ⟨Z, hZ_sup, hZ_cont, hσ_bi, ?_⟩
  filter_upwards [hIc_ind] with ω hIc t ht i
  have hD_eq : D i t ω = ∫ s in Set.Icc (0 : ℝ) t, b s.toNNReal (Y s.toNNReal ω) i := by
    dsimp only [D]; rw [setIntegral_Ioc_nnvolume_eq_Icc_real]
    refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
    simp [bY, (Real.toNNReal_le_iff_le_coe.mpr hs.2).trans ht]
  have hIc_coord : I_cont t ω i = indepMultiIto hB𝒢 (H i) t ω := by
    simpa [I_vec] using congrArg (fun v : EuclideanSpace ℝ ι ↦ v i) (hIc t)
  change ξ ω i + D i t ω + I_cont t ω i =
    ξ ω i + (∫ s in Set.Icc (0 : ℝ) t, b s.toNNReal (Y s.toNNReal ω) i) +
      ∑ j : κ, (hB𝒢.coord_isFilteredPreBrownianReal j).itoIntegral (H i j) t ω
  rw [hD_eq, hIc_coord, indepMultiIto_apply]

end PicardStep

/-! ### Finite-Horizon Picard Iteration and Borel–Cantelli Convergence -/

section PicardExistence

/-- **Finite-horizon strong existence under global Lipschitz continuity**:
for any filtered independent Brownian motion `B` with a.s. continuous paths, any `(ℱ 0)`-augmented
measurable `ξ ∈ L²(P)`, and globally Lipschitz `(b, σ)` on `[0, T]` with bounded values at `0`,
there exists an everywhere-continuous `(ℱ.ambientNullAugmentation P)`-adapted strong solution
`X` on `[0, T]` satisfying `HasContinuousSupMoment (ℱ.ambientNullAugmentation P) P T 2 X`. -/
theorem exists_strongItoSDESolutionOn_of_lipschitz
    {ι κ Ω : Type*} [Fintype ι] [Fintype κ] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : κ → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ j : κ, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω)) (T : ℝ≥0)
    {ξ : Ω → EuclideanSpace ℝ ι}
    (hξ_sm : StronglyMeasurable[(ℱ.ambientNullAugmentation P) 0] ξ)
    (hξ_lp : MemLp ξ 2 P)
    {b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σ : ℝ≥0 → EuclideanSpace ℝ ι → ι → κ → ℝ}
    (hb_meas : ∀ x, Measurable (fun t : ℝ≥0 ↦ b t x))
    (hσ_meas : ∀ x i j, Measurable (fun t : ℝ≥0 ↦ σ t x i j))
    (hb_bdd0 : ∃ C₀ ≥ 0, ∀ t ≤ T, ‖b t 0‖ ≤ C₀)
    (hσ_bdd0 : ∃ C₀ ≥ 0, ∀ t ≤ T, ∑ i : ι, ∑ j : κ, (σ t 0 i j) ^ 2 ≤ C₀ ^ 2)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hb_lip : ∀ t ≤ T, ∀ x y, ‖b t x - b t y‖ ≤ C₁ * ‖x - y‖)
    (hσ_lip : ∀ t ≤ T, ∀ x y,
      ∑ i : ι, ∑ j : κ, (σ t x i j - σ t y i j) ^ 2 ≤ C₂ ^ 2 * ‖x - y‖ ^ 2) :
    ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ ι,
      IsLocalStrongItoSDESolutionOn hB T ξ b σ X ∧
      HasContinuousSupMoment (ℱ.ambientNullAugmentation P) P T 2 X ∧
      (∀ ω, Continuous (fun t ↦ X t ω)) := by
  classical
  have := hB.isProbabilityMeasure
  let 𝒢 := ℱ.ambientNullAugmentation P
  let hB𝒢 := hB.ambientNullAugmentation
  obtain ⟨C₀b, hC₀b, hb0⟩ := hb_bdd0
  obtain ⟨C₀σ, hC₀σ, hσ0⟩ := hσ_bdd0
  let C₀ : ℝ := max C₀b C₀σ
  have hC₀ : 0 ≤ C₀ := le_max_of_le_left hC₀b
  let K : ℝ := max C₀ (max C₁ C₂)
  have hK : 0 ≤ K := le_max_of_le_left hC₀
  have hb_growth : ∀ t ≤ T, ∀ x, ‖b t x‖ ≤ K * (1 + ‖x‖) := fun t ht x ↦
    (linearGrowth_of_lipschitz_at_zero hC₀ hC₁ hC₂
      ((hb0 t ht).trans (le_max_left _ _))
      ((hσ0 t ht).trans (pow_le_pow_left₀ hC₀σ (le_max_right _ _) 2))
      (hb_lip t ht) (hσ_lip t ht) x).1
  have hσ_growth : ∀ t ≤ T, ∀ x, ∑ i : ι, ∑ j : κ, (σ t x i j) ^ 2 ≤ K ^ 2 * (1 + ‖x‖) ^ 2 :=
    fun t ht x ↦
      (linearGrowth_of_lipschitz_at_zero hC₀ hC₁ hC₂
        ((hb0 t ht).trans (le_max_left _ _))
        ((hσ0 t ht).trans (pow_le_pow_left₀ hC₀σ (le_max_right _ _) 2))
        (hb_lip t ht) (hσ_lip t ht) x).2
  have hb_cont : ∀ t ≤ T, Continuous (b t) := fun t ht ↦
    continuous_of_norm_lip hC₁ (hb_lip t ht)
  have hσ_cont : ∀ t ≤ T, ∀ i j, Continuous (fun x ↦ σ t x i j) := fun t ht i j ↦
    continuous_sigma_coord hC₂ (hσ_lip t ht) i j
  let PState := { Y : ℝ≥0 → Ω → EuclideanSpace ℝ ι //
    HasContinuousSupMoment 𝒢 P T 2 Y ∧ ∀ ω, Continuous (fun t ↦ Y t ω) }
  let p0 : PState := ⟨fun _ ω ↦ ξ ω,
    hasContinuousSupMoment_of_continuous_ae_bdd T (fun t ↦ hξ_sm.mono (𝒢.mono bot_le))
      (fun _ ↦ continuous_const) hξ_lp.norm (.of_forall fun _ _ _ ↦ le_rfl),
    fun _ ↦ continuous_const⟩
  let step (Y : PState) := exists_picardNext hB hcB hξ_sm hξ_lp hb_meas hσ_meas
    hK hb_growth hσ_growth hb_cont hσ_cont Y.val Y.property.1 Y.property.2
  let seq : ℕ → PState := Nat.rec p0 fun _ Y ↦
    ⟨(step Y).choose, (step Y).choose_spec.1, (step Y).choose_spec.2.1⟩
  let Xn : ℕ → ℝ≥0 → Ω → EuclideanSpace ℝ ι := fun n ↦ (seq n).val
  have hXn_sup (n : ℕ) : HasContinuousSupMoment 𝒢 P T 2 (Xn n) := (seq n).property.1
  have hXn_cont (n : ℕ) (ω : Ω) : Continuous (fun t ↦ Xn n t ω) := (seq n).property.2 ω
  have hXn_bi (n : ℕ) (i : ι) (j : κ) : BrownianIntegrable 𝒢 P
      (fun s ω ↦ if s ≤ T then σ s (Xn n (min s T) ω) i j else 0) :=
    (step (seq n)).choose_spec.2.2.1 i j
  have hXn_eq (n : ℕ) : ∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i : ι,
      Xn (n + 1) t ω i = ξ ω i +
        (∫ s in Set.Icc (0 : ℝ) t, b s.toNNReal (Xn n s.toNNReal ω) i) +
        ∑ j : κ, (hB𝒢.coord_isFilteredPreBrownianReal j).itoIntegral
          (fun s ω' ↦ if s ≤ T then σ s (Xn n (min s T) ω') i j else 0) t ω :=
    (step (seq n)).choose_spec.2.2.2
  let Δ : ℕ → ℝ≥0 → Ω → EuclideanSpace ℝ ι := fun n t ω ↦ Xn (n + 1) t ω - Xn n t ω
  have hΔ_sup (n : ℕ) : HasContinuousSupMoment 𝒢 P T 2 (Δ n) :=
    (hXn_sup (n + 1)).sub (hXn_sup n)
  have hΔ_cont (n : ℕ) (ω : Ω) : Continuous (fun t ↦ Δ n t ω) :=
    (hXn_cont (n + 1) ω).sub (hXn_cont n ω)
  let φ : ℕ → ℝ → ℝ := fun n r ↦
    ∫ ω, (sSup ((fun s : ℝ≥0 ↦ ‖Δ n s ω‖) '' Set.Iic r.toNNReal)) ^ 2 ∂P
  have hφ_mono (n : ℕ) : MonotoneOn (φ n) (Set.Icc (0 : ℝ) T) := by
    intro r₁ hr₁ r₂ hr₂ hr12
    have hnn12 : r₁.toNNReal ≤ r₂.toNNReal := Real.toNNReal_le_toNNReal hr12
    have hr2T : r₂.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hr₂.2
    have hS_int (r : ℝ≥0) (hr : r ≤ T) :
        Integrable (fun ω ↦ (sSup ((fun s : ℝ≥0 ↦ ‖Δ n s ω‖) '' Set.Iic r)) ^ 2) P := by
      have hm := measurable_sSup_norm_image_Iic (T := r)
        (fun s hs ↦ ((hΔ_sup n).stronglyAdapted (hs.trans hr)).mono (𝒢.le s))
        (fun ω ↦ (hΔ_cont n ω).continuousOn)
      refine ((hΔ_sup n).memLp_sSup_norm.mono hm.aestronglyMeasurable
        (.of_forall fun ω ↦ ?_)).integrable_sq
      rw [Real.norm_of_nonneg (sSup_norm_image_Iic_nonneg (T := r) _),
        Real.norm_of_nonneg (sSup_norm_image_Iic_nonneg (T := T) _)]
      refine csSup_le ((Set.nonempty_Iic (a := r)).image _) ?_
      rintro _ ⟨s, hs, rfl⟩
      exact norm_le_sSup_image_Iic_of_le (hs.trans hr) (hΔ_cont n ω).continuousOn
    refine integral_mono (hS_int _ (hnn12.trans hr2T)) (hS_int _ hr2T) fun ω ↦ ?_
    have hle : sSup ((fun s : ℝ≥0 ↦ ‖Δ n s ω‖) '' Set.Iic r₁.toNNReal) ≤
        sSup ((fun s : ℝ≥0 ↦ ‖Δ n s ω‖) '' Set.Iic r₂.toNNReal) := by
      refine csSup_le ((Set.nonempty_Iic (a := r₁.toNNReal)).image _) ?_
      rintro _ ⟨s, hs, rfl⟩
      exact norm_le_sSup_image_Iic_of_le (hs.trans hnn12) (hΔ_cont n ω).continuousOn
    exact pow_le_pow_left₀ (sSup_norm_image_Iic_nonneg (T := r₁.toNNReal) _) hle 2
  have hφ_int (n : ℕ) : IntervalIntegrable (φ n) volume 0 (T : ℝ) :=
    ((hφ_mono n).mono (Set.uIcc_of_le T.coe_nonneg).subset).intervalIntegrable
  let M : ℝ := 2 * C₁ ^ 2 * (T : ℝ) + 8 * C₂ ^ 2
  have hM : 0 ≤ M := by positivity
  have hcontract (n : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
      φ (n + 1) t ≤ M * ∫ s in (0 : ℝ)..t, φ n s := by
    let u : ℝ≥0 := t.toNNReal
    have hu_coe : (u : ℝ) = t := Real.coe_toNNReal t ht.1
    have huT : u ≤ T := Real.toNNReal_le_iff_le_coe.mpr ht.2
    have hΔ_sub_sup : HasContinuousSupMoment 𝒢 P u 2 (Δ n) :=
      ⟨fun s hs ↦ (hΔ_sup n).stronglyAdapted (hs.trans huT),
        fun ω ↦ (hΔ_cont n ω).continuousOn, by
          have hm := measurable_sSup_norm_image_Iic (T := u)
            (fun s hs ↦ ((hΔ_sup n).stronglyAdapted (hs.trans huT)).mono (𝒢.le s))
            (fun ω ↦ (hΔ_cont n ω).continuousOn)
          refine (hΔ_sup n).memLp_sSup_norm.mono hm.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
          rw [Real.norm_of_nonneg (sSup_norm_image_Iic_nonneg (T := u) _),
            Real.norm_of_nonneg (sSup_norm_image_Iic_nonneg (T := T) _)]
          refine csSup_le ((Set.nonempty_Iic (a := u)).image _) ?_
          rintro _ ⟨s, hs, rfl⟩
          exact norm_le_sSup_image_Iic_of_le (hs.trans huT) (hΔ_cont n ω).continuousOn⟩
    have hΔ1_sub_sup : HasContinuousSupMoment 𝒢 P u 2 (Δ (n + 1)) :=
      ⟨fun s hs ↦ (hΔ_sup (n + 1)).stronglyAdapted (hs.trans huT),
        fun ω ↦ (hΔ_cont (n + 1) ω).continuousOn, by
          have hm := measurable_sSup_norm_image_Iic (T := u)
            (fun s hs ↦ ((hΔ_sup (n + 1)).stronglyAdapted (hs.trans huT)).mono (𝒢.le s))
            (fun ω ↦ (hΔ_cont (n + 1) ω).continuousOn)
          refine (hΔ_sup (n + 1)).memLp_sSup_norm.mono hm.aestronglyMeasurable
            (.of_forall fun ω ↦ ?_)
          rw [Real.norm_of_nonneg (sSup_norm_image_Iic_nonneg (T := u) _),
            Real.norm_of_nonneg (sSup_norm_image_Iic_nonneg (T := T) _)]
          refine csSup_le ((Set.nonempty_Iic (a := u)).image _) ?_
          rintro _ ⟨s, hs, rfl⟩
          exact norm_le_sSup_image_Iic_of_le (hs.trans huT) (hΔ_cont (n + 1) ω).continuousOn⟩
    let Hn : ℕ → ι → κ → ℝ≥0 → Ω → ℝ :=
      fun m i j s ω ↦ if s ≤ T then σ s (Xn m (min s T) ω) i j else 0
    let ΔH : ι → κ → ℝ≥0 → Ω → ℝ := fun i j s ω ↦ Hn (n + 1) i j s ω - Hn n i j s ω
    have hΔH_bi (i : ι) (j : κ) : BrownianIntegrable 𝒢 P (ΔH i j) :=
      (hXn_bi (n + 1) i j).sub (hXn_bi n i j)
    let V : ℝ≥0 → Ω → EuclideanSpace ℝ ι :=
      fun r ω ↦ WithLp.toLp 2 (fun i : ι ↦ indepMultiIto hB𝒢 (ΔH i) r ω)
    have hdoob := integral_sq_sSup_norm_indepMultiIto_le hB𝒢 hcB hΔH_bi u
    let S_V : Ω → ℝ := fun ω ↦ sSup ((fun r : ℝ≥0 ↦ ‖V r ω‖) '' Set.Iic u)
    let D : Ω → ℝ := fun ω ↦ ∫ s in Set.Icc (0 : ℝ) u, C₁ * ‖Δ n s.toNNReal ω‖
    have hV_cont : ∀ᵐ ω ∂P, Continuous (fun r ↦ V r ω) := by
      filter_upwards [ae_all_iff.mpr fun i ↦ hB𝒢.ae_continuous_indepMultiIto hcB (hΔH_bi i)]
        with ω hω
      exact (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp (continuous_pi hω)
    have hsub_ind (i : ι) :
        indepMultiIto hB𝒢 (ΔH i) ≡ᵐ[P]
          indepMultiIto hB𝒢 (Hn (n + 1) i) - indepMultiIto hB𝒢 (Hn n i) := by
      have hcoord (j : κ) :=
        (hB𝒢.coord_isFilteredPreBrownianReal j).itoIntegral_sub_indist (hcB j)
          (hXn_bi (n + 1) i j) (hXn_bi n i j)
      have hcont_sub : ∀ᵐ ω ∂P, Continuous (fun t ↦
          (indepMultiIto hB𝒢 (Hn (n + 1) i) - indepMultiIto hB𝒢 (Hn n i)) t ω) := by
        filter_upwards [hB𝒢.ae_continuous_indepMultiIto hcB (hXn_bi (n + 1) i),
          hB𝒢.ae_continuous_indepMultiIto hcB (hXn_bi n i)] with ω h1 h2
        exact h1.sub h2
      refine indist_iff_forall_ae_eq
        (hB𝒢.ae_continuous_indepMultiIto hcB (hΔH_bi i)) hcont_sub |>.mpr fun r ↦ ?_
      filter_upwards [ae_all_iff.mpr fun j ↦ (hcoord j).ae_eq_eval r] with ω hω
      simp only [Pi.sub_apply, indepMultiIto_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ hω j
    have hpt_sup : ∀ᵐ ω ∂P,
        (sSup ((fun r : ℝ≥0 ↦ ‖Δ (n + 1) r ω‖) '' Set.Iic u)) ^ 2 ≤
          2 * D ω ^ 2 + 2 * S_V ω ^ 2 := by
      have hb_int_w (m : ℕ) (ω : Ω) :
          IntegrableOn (fun s : ℝ ↦ b s.toNNReal (Xn m s.toNNReal ω)) (Set.Icc (0 : ℝ) T) :=
        integrableOn_drift_of_continuousOn hb_meas hb_cont
          (fun R hR ↦ ⟨K * (1 + R), mul_nonneg hK (by linarith only [hR]),
            fun s hs x hx ↦ (hb_growth s hs x).trans (mul_le_mul_of_nonneg_left
              (by linarith only [hx]) hK)⟩)
          (fun s hs ↦ (hXn_sup m).stronglyAdapted hs) (fun ω' ↦ (hXn_cont m ω').continuousOn) ω
      filter_upwards [hXn_eq (n + 1), hXn_eq n, hV_cont,
        ae_all_iff.mpr hsub_ind] with ω h1 h2 hVc hsub
      have hS_le : sSup ((fun r : ℝ≥0 ↦ ‖Δ (n + 1) r ω‖) '' Set.Iic u) ≤ D ω + S_V ω := by
        refine csSup_le ((Set.nonempty_Iic (a := u)).image _) ?_
        rintro _ ⟨r, hr, rfl⟩
        have hrT : r ≤ T := hr.trans huT
        have hsub_r : Set.Icc (0 : ℝ) r ⊆ Set.Icc (0 : ℝ) T :=
          Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hrT)
        have hb1_r := (hb_int_w (n + 1) ω).mono_set hsub_r
        have hb2_r := (hb_int_w n ω).mono_set hsub_r
        let g : ℝ → EuclideanSpace ℝ ι :=
          fun s ↦ b s.toNNReal (Xn (n + 1) s.toNNReal ω) - b s.toNNReal (Xn n s.toNNReal ω)
        have hvec : Δ (n + 1) r ω = (∫ s in Set.Icc (0 : ℝ) r, g s) + V r ω := by
          ext i
          dsimp only [Δ, V]
          change Xn (n + 2) r ω i - Xn (n + 1) r ω i =
            ((∫ s in Set.Icc (0 : ℝ) r, g s) i) + indepMultiIto hB𝒢 (ΔH i) r ω
          rw [h1 r hrT i, h2 r hrT i]
          have hcoord : (∫ s in Set.Icc (0 : ℝ) r, g s) i =
              (∫ s in Set.Icc (0 : ℝ) r, b s.toNNReal (Xn (n + 1) s.toNNReal ω) i) -
                (∫ s in Set.Icc (0 : ℝ) r, b s.toNNReal (Xn n s.toNNReal ω) i) := by
            let L : EuclideanSpace ℝ ι →L[ℝ] ℝ := EuclideanSpace.proj i
            change L (∫ s in Set.Icc (0 : ℝ) r,
                ((fun s : ℝ ↦ b s.toNNReal (Xn (n + 1) s.toNNReal ω)) -
                  fun s : ℝ ↦ b s.toNNReal (Xn n s.toNNReal ω)) s) =
              (∫ s in Set.Icc (0 : ℝ) r, L (b s.toNNReal (Xn (n + 1) s.toNNReal ω))) -
                (∫ s in Set.Icc (0 : ℝ) r, L (b s.toNNReal (Xn n s.toNNReal ω)))
            rw [(ContinuousLinearMap.integral_comp_comm L (hb1_r.sub hb2_r)).symm]
            simp_rw [Pi.sub_apply, map_sub]
            rw [integral_sub (L.integrable_comp hb1_r) (L.integrable_comp hb2_r)]
          have hito :
              (∑ j : κ, (hB𝒢.coord_isFilteredPreBrownianReal j).itoIntegral (Hn (n + 1) i j) r ω) -
                (∑ j : κ, (hB𝒢.coord_isFilteredPreBrownianReal j).itoIntegral (Hn n i j) r ω) =
                indepMultiIto hB𝒢 (ΔH i) r ω := by
            have hsub_r' := hsub i r
            dsimp only [Pi.sub_apply] at hsub_r'
            rw [← indepMultiIto_apply hB𝒢 (Hn (n + 1) i) r ω,
              ← indepMultiIto_apply hB𝒢 (Hn n i) r ω, ← hsub_r']
          linarith only [hcoord, hito]
        have hD_r_int : IntegrableOn (fun s : ℝ ↦ C₁ * ‖Δ n s.toNNReal ω‖) (Set.Icc (0 : ℝ) r) :=
          (continuousOn_const.mul ((continuous_norm.comp (hΔ_cont n ω)).comp_continuousOn
            continuous_real_toNNReal.continuousOn)).integrableOn_Icc
        have hD_u_int : IntegrableOn (fun s : ℝ ↦ C₁ * ‖Δ n s.toNNReal ω‖) (Set.Icc (0 : ℝ) u) :=
          (continuousOn_const.mul ((continuous_norm.comp (hΔ_cont n ω)).comp_continuousOn
            continuous_real_toNNReal.continuousOn)).integrableOn_Icc
        have hnorm_g : ‖∫ s in Set.Icc (0 : ℝ) r, g s‖ ≤ D ω := by
          refine (norm_integral_le_integral_norm _).trans ?_
          have h1g : ∫ s in Set.Icc (0 : ℝ) r, ‖g s‖ ≤
              ∫ s in Set.Icc (0 : ℝ) r, C₁ * ‖Δ n s.toNNReal ω‖ := by
            refine setIntegral_mono_on (hb1_r.sub hb2_r).norm hD_r_int measurableSet_Icc
              fun s hs ↦ ?_
            have hsT : s.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.mpr hs.2).trans hrT
            simpa [g, Δ] using hb_lip s.toNNReal hsT (Xn (n + 1) s.toNNReal ω) (Xn n s.toNNReal ω)
          have h2g : ∫ s in Set.Icc (0 : ℝ) r, C₁ * ‖Δ n s.toNNReal ω‖ ≤ D ω :=
            setIntegral_mono_set hD_u_int (.of_forall fun _ ↦ mul_nonneg hC₁ (norm_nonneg _))
              (Eventually.of_forall (Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hr)))
          exact h1g.trans h2g
        have hV_le : ‖V r ω‖ ≤ S_V ω := norm_le_sSup_image_Iic_of_le hr hVc.continuousOn
        calc ‖Δ (n + 1) r ω‖ = ‖(∫ s in Set.Icc (0 : ℝ) r, g s) + V r ω‖ := by rw [hvec]
          _ ≤ ‖∫ s in Set.Icc (0 : ℝ) r, g s‖ + ‖V r ω‖ := norm_add_le _ _
          _ ≤ D ω + S_V ω := add_le_add hnorm_g hV_le
      have hnn1 : 0 ≤ sSup ((fun r : ℝ≥0 ↦ ‖Δ (n + 1) r ω‖) '' Set.Iic u) :=
        sSup_norm_image_Iic_nonneg (T := u) _
      have hsq1 := pow_le_pow_left₀ hnn1 hS_le 2
      have hsq2 : (D ω + S_V ω) ^ 2 ≤ 2 * D ω ^ 2 + 2 * S_V ω ^ 2 := by
        have hsq := sq_nonneg (D ω - S_V ω)
        linarith only [hsq]
      exact hsq1.trans hsq2
    have hD_le (ω : Ω) :
        D ω ^ 2 ≤ C₁ ^ 2 * (T : ℝ) * ∫ s in Set.Icc (0 : ℝ) u, ‖Δ n s.toNNReal ω‖ ^ 2 := by
      have h2 : IntegrableOn (fun s : ℝ ↦ (C₁ * ‖Δ n s.toNNReal ω‖) ^ 2) (Set.Icc (0 : ℝ) u) :=
        (((continuousOn_const.mul ((continuous_norm.comp (hΔ_cont n ω)).comp_continuousOn
          continuous_real_toNNReal.continuousOn))).pow 2).integrableOn_Icc
      have hcs : D ω ^ 2 ≤ (u : ℝ) * ∫ s in Set.Icc (0 : ℝ) u, (C₁ * ‖Δ n s.toNNReal ω‖) ^ 2 := by
        have h := sq_setIntegral_le_measureReal_mul_setIntegral_sq
          (fun s : ℝ ↦ C₁ * ‖Δ n s.toNNReal ω‖) (Set.Icc (0 : ℝ) u) measure_Icc_lt_top.ne h2
        rw [Measure.real, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal u.coe_nonneg] at h
        exact h
      have hmul : ∫ s in Set.Icc (0 : ℝ) u, (C₁ * ‖Δ n s.toNNReal ω‖) ^ 2 =
          C₁ ^ 2 * ∫ s in Set.Icc (0 : ℝ) u, ‖Δ n s.toNNReal ω‖ ^ 2 := by
        simp_rw [mul_pow, integral_const_mul]
      have hnn : 0 ≤ ∫ s in Set.Icc (0 : ℝ) u, ‖Δ n s.toNNReal ω‖ ^ 2 :=
        setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
      have hu_le_T : (u : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr huT
      rw [hmul] at hcs
      have h3 : (u : ℝ) * (C₁ ^ 2 * ∫ s in Set.Icc (0 : ℝ) u, ‖Δ n s.toNNReal ω‖ ^ 2) ≤
          (T : ℝ) * (C₁ ^ 2 * ∫ s in Set.Icc (0 : ℝ) u, ‖Δ n s.toNNReal ω‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hu_le_T (mul_nonneg (sq_nonneg C₁) hnn)
      exact hcs.trans (h3.trans_eq (by ring))
    have hX2_swap := integral_setIntegral_norm_sq_swap_of_hasContinuousSupMoment huT (hΔ_sup n)
    have hΔ2_int_omega :
        Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) u, ‖Δ n s.toNNReal ω‖ ^ 2) P := by
      let μu := volume.restrict (Set.Icc (0 : ℝ) u)
      have : IsFiniteMeasure μu := ⟨by simp [μu, Real.volume_Icc]⟩
      let g : Ω × ℝ → ℝ :=
        fun q ↦ ‖(Set.Icc (0 : ℝ) T).indicator (fun s ↦ Δ n s.toNNReal q.1) q.2‖ ^ 2
      have hg_sm : StronglyMeasurable g :=
        ((((hΔ_sup n).isStronglyProgressiveOn.stronglyMeasurable_indicator_Icc).comp_measurable
          measurable_swap).norm).pow 2
      have hg_int : Integrable g (P.prod μu) := by
        refine Integrable.mono'
          (((hΔ_sup n).memLp_sSup_norm.integrable_sq).mul_prod (integrable_const (1 : ℝ) (μ := μu)))
          hg_sm.aestronglyMeasurable (.of_forall fun q ↦ ?_)
        dsimp only [g]
        rw [Real.norm_of_nonneg (sq_nonneg _), mul_one]
        by_cases hs : q.2 ∈ Set.Icc (0 : ℝ) T
        · rw [Set.indicator_of_mem hs]
          exact pow_le_pow_left₀ (norm_nonneg _)
            (norm_le_sSup_image_Iic_of_le (Real.toNNReal_le_iff_le_coe.mpr hs.2)
              (hΔ_cont n q.1).continuousOn) 2
        · rw [Set.indicator_of_notMem hs, norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _
      refine hg_int.integral_prod_left.congr (.of_forall fun ω ↦ setIntegral_congr_fun
        measurableSet_Icc fun s hs ↦ ?_)
      have hsT : s ∈ Set.Icc (0 : ℝ) T := Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr huT) hs
      simp [g, Set.indicator_of_mem hsT]
    have hD_aem : AEStronglyMeasurable D P := by
      let μu := volume.restrict (Set.Icc (0 : ℝ) u)
      have : IsFiniteMeasure μu := ⟨by simp [μu, Real.volume_Icc]⟩
      let g : Ω × ℝ → ℝ :=
        fun q ↦ C₁ * ‖(Set.Icc (0 : ℝ) T).indicator (fun s ↦ Δ n s.toNNReal q.1) q.2‖
      have hg_sm : StronglyMeasurable g :=
        stronglyMeasurable_const.mul
          (((hΔ_sup n).isStronglyProgressiveOn.stronglyMeasurable_indicator_Icc).comp_measurable
            measurable_swap).norm
      have hS_int1 : Integrable (fun ω ↦
          C₁ * sSup ((fun s : ℝ≥0 ↦ ‖Δ n s ω‖) '' Set.Iic T)) P :=
        ((hΔ_sup n).memLp_sSup_norm.integrable one_le_two).const_mul C₁
      have hg_int : Integrable g (P.prod μu) := by
        refine Integrable.mono' (hS_int1.mul_prod (integrable_const (1 : ℝ) (μ := μu)))
          hg_sm.aestronglyMeasurable (.of_forall fun q ↦ ?_)
        dsimp only [g]
        have hS_nn := sSup_norm_image_Iic_nonneg (T := T) (fun s ↦ Δ n s q.1)
        rw [Real.norm_of_nonneg (mul_nonneg hC₁ (norm_nonneg _)), mul_one]
        by_cases hs : q.2 ∈ Set.Icc (0 : ℝ) T
        · rw [Set.indicator_of_mem hs]
          exact mul_le_mul_of_nonneg_left
            (norm_le_sSup_image_Iic_of_le (Real.toNNReal_le_iff_le_coe.mpr hs.2)
              (hΔ_cont n q.1).continuousOn) hC₁
        · rw [Set.indicator_of_notMem hs, norm_zero, mul_zero]
          exact mul_nonneg hC₁ hS_nn
      refine hg_int.integral_prod_left.aestronglyMeasurable.congr (.of_forall fun ω ↦
        setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_)
      have hsT : s ∈ Set.Icc (0 : ℝ) T := Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr huT) hs
      simp [g, Set.indicator_of_mem hsT]
    have hD2_int : Integrable (fun ω ↦ D ω ^ 2) P := by
      refine (hΔ2_int_omega.const_mul (C₁ ^ 2 * (T : ℝ))).mono' (hD_aem.pow 2)
        (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hD_le ω)
    have hSV2_int : Integrable (fun ω ↦ S_V ω ^ 2) P := hdoob.1.integrable_sq
    have hX2_int_bd :
        ∫ s in Set.Icc (0 : ℝ) u, (∫ ω, ‖Δ n s.toNNReal ω‖ ^ 2 ∂P) ≤ ∫ s in (0 : ℝ)..t, φ n s := by
      rw [← hu_coe, intervalIntegral.integral_of_le u.coe_nonneg, ← integral_Icc_eq_integral_Ioc]
      refine setIntegral_mono_on ?_ ?_ measurableSet_Icc fun s hs ↦ ?_
      · exact ((continuousOn_integral_norm_sq_of_hasContinuousSupMoment (hΔ_sup n)).mono
          (Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr huT))).integrableOn_Icc
      · exact ((hφ_int n).mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
          (Set.mem_uIcc_of_le u.coe_nonneg (hu_coe.symm ▸ ht.2)))).1.congr_set_ae
          Ioc_ae_eq_Icc.symm
      · have hsT : s.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.mpr hs.2).trans huT
        have hS_r : Integrable (fun ω ↦ (sSup ((fun r : ℝ≥0 ↦ ‖Δ n r ω‖) ''
            Set.Iic s.toNNReal)) ^ 2) P := by
          have hm := measurable_sSup_norm_image_Iic (T := s.toNNReal)
            (fun r hr ↦ ((hΔ_sup n).stronglyAdapted (hr.trans hsT)).mono (𝒢.le r))
            (fun ω ↦ (hΔ_cont n ω).continuousOn)
          refine ((hΔ_sup n).memLp_sSup_norm.mono hm.aestronglyMeasurable
            (.of_forall fun ω ↦ ?_)).integrable_sq
          rw [Real.norm_of_nonneg (sSup_norm_image_Iic_nonneg (T := s.toNNReal) _),
            Real.norm_of_nonneg (sSup_norm_image_Iic_nonneg (T := T) _)]
          refine csSup_le ((Set.nonempty_Iic (a := s.toNNReal)).image _) ?_
          rintro _ ⟨r, hr, rfl⟩
          exact norm_le_sSup_image_Iic_of_le (hr.trans hsT) (hΔ_cont n ω).continuousOn
        refine integral_mono ((hΔ_sup n).memLp_eval hsT).norm.integrable_sq hS_r fun ω ↦ ?_
        exact pow_le_pow_left₀ (norm_nonneg _)
          (norm_le_sSup_image_Iic_of_le le_rfl (hΔ_cont n ω).continuousOn) 2
    have hD_int_bd :
        ∫ ω, D ω ^ 2 ∂P ≤ C₁ ^ 2 * (T : ℝ) * ∫ s in (0 : ℝ)..t, φ n s := by
      have h1 := integral_mono hD2_int (hΔ2_int_omega.const_mul _) hD_le
      rw [integral_const_mul, hX2_swap] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hX2_int_bd (by positivity))
    have hSV_int_bd :
        ∫ ω, S_V ω ^ 2 ∂P ≤ 4 * C₂ ^ 2 * ∫ s in (0 : ℝ)..t, φ n s := by
      have hmi (i : ι) (j : κ) :
          Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) u, (ΔH i j s.toNNReal ω) ^ 2) P := by
        have hint_quad : Integrable (itoQuadVar (ΔH i j) u) P := by
          have hsq : Integrable (fun ω ↦
              ((hB𝒢.coord_isFilteredPreBrownianReal j).itoIntegral (ΔH i j) u ω) ^ 2) P :=
            ((hB𝒢.coord_isFilteredPreBrownianReal j).memLp_itoIntegral
              (hcB j) (hΔH_bi i j) u).integrable_sq
          have hm :=
            ((hB𝒢.coord_isFilteredPreBrownianReal j).martingale_sq_itoIntegral_sub_itoQuadVar
              (hcB j) (hΔH_bi i j)).integrable u
          have heq : itoQuadVar (ΔH i j) u = fun ω ↦
              ((hB𝒢.coord_isFilteredPreBrownianReal j).itoIntegral (ΔH i j) u ω) ^ 2 -
              (((hB𝒢.coord_isFilteredPreBrownianReal j).itoIntegral (ΔH i j) u ω) ^ 2 -
                itoQuadVar (ΔH i j) u ω) := by ext ω; ring
          rw [heq]; exact hsq.sub hm
        refine hint_quad.congr (.of_forall fun ω ↦ ?_)
        rw [itoQuadVar_apply, setIntegral_Ioc_nnvolume_eq_Icc_real (fun s ↦ (ΔH i j s ω) ^ 2) u]
      have hsum_int :
          Integrable (fun ω ↦ ∑ i : ι, ∑ j : κ,
            ∫ s in Set.Icc (0 : ℝ) u, (ΔH i j s.toNNReal ω) ^ 2) P :=
        integrable_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦ hmi i j
      have hae_H : ∀ᵐ ω ∂P,
          ∑ i : ι, ∑ j : κ, ∫ s in Set.Icc (0 : ℝ) u, (ΔH i j s.toNNReal ω) ^ 2 ≤
            C₂ ^ 2 * ∫ s in Set.Icc (0 : ℝ) u, ‖Δ n s.toNNReal ω‖ ^ 2 := by
        have hmem_ae (i : ι) (j : κ) : ∀ᵐ ω ∂P,
            IntegrableOn (fun s : ℝ ↦ (ΔH i j s.toNNReal ω) ^ 2) (Set.Icc (0 : ℝ) u) := by
          filter_upwards [(hΔH_bi i j).locallyBrownianIntegrable.ae_memLp] with ω hω
          have hm := (hω u).integrable_sq
          rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← nnvolume_def] at hm
          have hmem_Iic : IntegrableOn (fun s : ℝ≥0 ↦ (ΔH i j s ω) ^ 2) (Set.Iic u) nnvolume := by
            refine MeasureTheory.IntegrableOn.congr_set_ae hm (MeasureTheory.ae_eq_set.mpr ⟨?_, ?_⟩)
            · have hsub : Set.Iic u \ Set.Ioc (0 : ℝ≥0) u ⊆ ({0} : Set ℝ≥0) := by
                intro s hs
                simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_Ioc, not_and] at hs
                by_contra h0; exact hs.2 (pos_iff_ne_zero.mpr h0) hs.1
              exact measure_mono_null hsub (measure_singleton 0)
            · have hsub : Set.Ioc (0 : ℝ≥0) u \ Set.Iic u = ∅ := by
                ext s; simp only [Set.mem_sdiff, Set.mem_Ioc, Set.mem_Iic, Set.mem_empty_iff_false,
                  iff_false, not_and, not_not]; exact fun h ↦ h.2
              simp [hsub]
          simpa using (integrableOn_Icc_real_iff_nnvolume_Iic
            (fun s : ℝ≥0 ↦ (ΔH i j s ω) ^ 2) u).mpr hmem_Iic
        filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hmem_ae i j]
          with ω hmemω
        have hsum_sw :
            ∑ i : ι, ∑ j : κ, ∫ s in Set.Icc (0 : ℝ) u, (ΔH i j s.toNNReal ω) ^ 2 =
              ∫ s in Set.Icc (0 : ℝ) u, ∑ i : ι, ∑ j : κ, (ΔH i j s.toNNReal ω) ^ 2 := by
          simp_rw [← integral_finsetSum Finset.univ fun j _ ↦ hmemω _ j]
          exact (integral_finsetSum Finset.univ fun i _ ↦
            integrable_finsetSum Finset.univ fun j _ ↦ hmemω i j).symm
        rw [hsum_sw, ← integral_const_mul]
        have h_rhs : IntegrableOn (fun s : ℝ ↦ C₂ ^ 2 * ‖Δ n s.toNNReal ω‖ ^ 2)
            (Set.Icc (0 : ℝ) u) :=
          (((continuous_norm.comp (hΔ_cont n ω)).comp_continuousOn
            continuous_real_toNNReal.continuousOn).pow 2).const_mul _ |>.integrableOn_Icc
        refine setIntegral_mono_on
          (integrable_finsetSum Finset.univ fun i _ ↦
            integrable_finsetSum Finset.univ fun j _ ↦ hmemω i j)
          h_rhs measurableSet_Icc fun s hs ↦ ?_
        have hsT : s.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.mpr hs.2).trans huT
        have heq_ij (i : ι) (j : κ) :
            ΔH i j s.toNNReal ω =
              σ s.toNNReal (Xn (n + 1) s.toNNReal ω) i j -
                σ s.toNNReal (Xn n s.toNNReal ω) i j := by
          simp [ΔH, Hn, hsT]
        simp_rw [heq_ij]
        exact hσ_lip s.toNNReal hsT (Xn (n + 1) s.toNNReal ω) (Xn n s.toNNReal ω)
      have h1 :
          ∑ i : ι, ∑ j : κ, ∫ ω, (∫ s in Set.Icc (0 : ℝ) u, (ΔH i j s.toNNReal ω) ^ 2) ∂P =
            ∫ ω, (∑ i : ι, ∑ j : κ, ∫ s in Set.Icc (0 : ℝ) u, (ΔH i j s.toNNReal ω) ^ 2) ∂P := by
        simp_rw [← integral_finsetSum Finset.univ fun j _ ↦ hmi _ j]
        exact (integral_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦ hmi i j).symm
      have h2 := integral_mono_ae hsum_int (hΔ2_int_omega.const_mul (C₂ ^ 2)) hae_H
      rw [← h1, integral_const_mul, hX2_swap] at h2
      have h3 : 4 * ∑ i : ι, ∑ j : κ,
          ∫ ω, (∫ s in Set.Icc (0 : ℝ) u, (ΔH i j s.toNNReal ω) ^ 2) ∂P ≤
            4 * C₂ ^ 2 * ∫ s in (0 : ℝ)..t, φ n s := by
        have h4 := mul_le_mul_of_nonneg_left (h2.trans
          (mul_le_mul_of_nonneg_left hX2_int_bd (sq_nonneg C₂))) (by norm_num : (0 : ℝ) ≤ 4)
        linarith only [h4]
      exact hdoob.2.trans h3
    have hmain := integral_mono_ae hΔ1_sub_sup.memLp_sSup_norm.integrable_sq
      ((hD2_int.const_mul 2).add (hSV2_int.const_mul 2)) hpt_sup
    dsimp only [Pi.add_apply] at hmain
    rw [integral_add (hD2_int.const_mul 2) (hSV2_int.const_mul 2),
      integral_const_mul, integral_const_mul] at hmain
    have hφ_eq : φ (n + 1) t =
        ∫ ω, (sSup ((fun r : ℝ≥0 ↦ ‖Δ (n + 1) r ω‖) '' Set.Iic u)) ^ 2 ∂P := rfl
    rw [hφ_eq]
    have hmul_sum : 2 * (C₁ ^ 2 * (T : ℝ) * ∫ s in (0 : ℝ)..t, φ n s) +
        2 * (4 * C₂ ^ 2 * ∫ s in (0 : ℝ)..t, φ n s) = M * ∫ s in (0 : ℝ)..t, φ n s := by
      dsimp only [M]; ring
    linarith only [hmain, hD_int_bd, hSV_int_bd, hmul_sum]
  let A₀ : ℝ := φ 0 (T : ℝ)
  have hA₀ : 0 ≤ A₀ := integral_nonneg fun _ ↦ sq_nonneg _
  have hdecay : ∀ (n : ℕ) (t : ℝ), t ∈ Set.Icc (0 : ℝ) T →
      φ n t ≤ A₀ * (M * t) ^ n / (n.factorial : ℝ) := by
    intro n
    induction n with
    | zero =>
        intro t ht
        simpa using hφ_mono 0 ht ⟨T.coe_nonneg, le_rfl⟩ ht.2
    | succ n ih =>
        intro t ht
        have hint_rhs : IntervalIntegrable (fun s : ℝ ↦ A₀ * (M * s) ^ n / (n.factorial : ℝ))
            volume 0 t :=
          ((continuous_const.mul ((continuous_const.mul continuous_id).pow n)).div_const
            _).intervalIntegrable 0 t
        have hint_mono :
            ∫ s in (0 : ℝ)..t, φ n s ≤
              ∫ s in (0 : ℝ)..t, A₀ * (M * s) ^ n / (n.factorial : ℝ) :=
          intervalIntegral.integral_mono_on ht.1
            ((hφ_int n).mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
              (Set.mem_uIcc_of_le ht.1 ht.2))) hint_rhs fun s hs ↦
            ih s ⟨hs.1, hs.2.trans ht.2⟩
        have heval :
            ∫ s in (0 : ℝ)..t, A₀ * (M * s) ^ n / (n.factorial : ℝ) =
              (A₀ * M ^ n / (n.factorial : ℝ)) * (t ^ (n + 1) / (n + 1 : ℝ)) := by
          have hfn : (fun s : ℝ ↦ A₀ * (M * s) ^ n / (n.factorial : ℝ)) =
              fun s ↦ (A₀ * M ^ n / (n.factorial : ℝ)) * s ^ n := by
            ext s; rw [mul_pow]; ring
          rw [hfn, intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n),
            sub_zero]
        have hstep_eq :
            M * ((A₀ * M ^ n / (n.factorial : ℝ)) * (t ^ (n + 1) / (n + 1 : ℝ))) =
              A₀ * (M * t) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul, pow_succ, mul_pow]
          field_simp [Nat.factorial_ne_zero n, (Nat.cast_add_one_pos n).ne']
          rw [Nat.cast_add, Nat.cast_one]; ring
        exact (hcontract n t ht).trans
          ((mul_le_mul_of_nonneg_left hint_mono hM).trans_eq (by rw [heval, hstep_eq]))
  let S_n : ℕ → Ω → ℝ := fun n ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖Δ n t ω‖) '' Set.Iic T)
  let E_n : ℕ → Set Ω := fun n ↦ {ω : Ω | (1 / 2 : ℝ) ^ n ≤ S_n n ω}
  have hSn_meas (n : ℕ) : Measurable (S_n n) := measurable_sSup_norm_image_Iic (T := T)
    (fun t ht ↦ ((hΔ_sup n).stronglyAdapted ht).mono (𝒢.le t)) (fun ω ↦ (hΔ_cont n ω).continuousOn)
  have hbc : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, S_n n ω < (1 / 2 : ℝ) ^ n := by
    let a : ℕ → ℝ := fun n ↦ A₀ * (4 * M * (T : ℝ)) ^ n / (n.factorial : ℝ)
    have ha_nn (n : ℕ) : 0 ≤ a n := by dsimp only [a]; positivity
    have ha_sum : Summable a := by
      simpa [a, mul_div_assoc] using (Real.summable_pow_div_factorial (4 * M * (T : ℝ))).mul_left A₀
    have hmeas_bd (n : ℕ) : P (E_n n) ≤ ENNReal.ofReal (a n) := by
      have hsub : E_n n ⊆ {ω : Ω | ((1 / 2 : ℝ) ^ n) ^ 2 ≤ S_n n ω ^ 2} :=
        fun _ (hω : (1 / 2 : ℝ) ^ n ≤ S_n n _) ↦ pow_le_pow_left₀ (by positivity) hω 2
      have hmarkov := mul_meas_ge_le_integral_of_nonneg
        (.of_forall fun ω ↦ sq_nonneg (S_n n ω)) (hΔ_sup n).memLp_sSup_norm.integrable_sq
        (((1 / 2 : ℝ) ^ n) ^ 2)
      have hpos_eps : (0 : ℝ) < ((1 / 2 : ℝ) ^ n) ^ 2 := by positivity
      have hreal_le : P.real (E_n n) ≤ a n := by
        have h1 : ((1 / 2 : ℝ) ^ n) ^ 2 * P.real (E_n n) ≤
            ((1 / 2 : ℝ) ^ n) ^ 2 * P.real {ω : Ω | ((1 / 2 : ℝ) ^ n) ^ 2 ≤ S_n n ω ^ 2} :=
          mul_le_mul_of_nonneg_left (measureReal_mono hsub) hpos_eps.le
        have h2 : ((1 / 2 : ℝ) ^ n) ^ 2 * P.real {ω : Ω | ((1 / 2 : ℝ) ^ n) ^ 2 ≤ S_n n ω ^ 2} ≤
            A₀ * (M * (T : ℝ)) ^ n / (n.factorial : ℝ) := by
          have hd := hdecay n (T : ℝ) ⟨T.coe_nonneg, le_rfl⟩
          dsimp only [φ] at hd; rw [Real.toNNReal_coe] at hd; exact hmarkov.trans hd
        have h3 := h1.trans h2
        have heq : (4 : ℝ) ^ n * (((1 / 2 : ℝ) ^ n) ^ 2) = 1 := by
          rw [← pow_mul, mul_comm n 2, pow_mul, ← mul_pow]; norm_num
        have hinv : P.real (E_n n) ≤
            (4 : ℝ) ^ n * (A₀ * (M * (T : ℝ)) ^ n / (n.factorial : ℝ)) := by
          have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 4 ^ n)
          calc P.real (E_n n) = ((4 : ℝ) ^ n * ((1 / 2 : ℝ) ^ n) ^ 2) * P.real (E_n n) := by
                rw [heq, one_mul]
            _ ≤ (4 : ℝ) ^ n * (A₀ * (M * (T : ℝ)) ^ n / (n.factorial : ℝ)) := by
                linarith only [h4]
        refine hinv.trans_eq ?_
        dsimp only [a]
        rw [mul_div_assoc', mul_left_comm ((4 : ℝ) ^ n) A₀, ← mul_pow,
          show (4 : ℝ) * (M * (T : ℝ)) = 4 * M * (T : ℝ) by ring]
      rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal hreal_le
    have hsum_ne_top : (∑' n : ℕ, P (E_n n)) ≠ ⊤ := by
      have h1 : (∑' n : ℕ, P (E_n n)) ≤ ∑' n : ℕ, ENNReal.ofReal (a n) := tsum_le_tsum hmeas_bd
      have h2 : (∑' n : ℕ, ENNReal.ofReal (a n)) = ENNReal.ofReal (∑' n : ℕ, a n) :=
        (ENNReal.ofReal_tsum_of_nonneg ha_nn ha_sum).symm
      exact (h1.trans_lt (h2 ▸ ENNReal.ofReal_lt_top)).ne
    exact (ae_eventually_notMem hsum_ne_top).mono fun ω hω ↦ hω.mono fun n hn ↦ lt_of_not_ge hn
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null hbc
  have hN_good {ω : Ω} (hω : ω ∉ N) : ∀ᶠ n in atTop, S_n n ω < (1 / 2 : ℝ) ^ n :=
    not_not.mp fun hc ↦ hω (hN_sub hc)
  have h_cauchy {ω : Ω} (hω : ω ∉ N) :
      ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ m ≥ n, ∀ t ≤ T, ‖Xn m t ω - Xn n t ω‖ ≤ 2 * (1 / 2 : ℝ) ^ n := by
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hN_good hω)
    refine ⟨N₀, fun n hn m hnm t ht ↦ ?_⟩
    have hsum_bd : ‖Xn m t ω - Xn n t ω‖ ≤ ∑ k ∈ Finset.Ico n m, (1 / 2 : ℝ) ^ k := by
      have htel : Xn m t ω - Xn n t ω = ∑ k ∈ Finset.Ico n m, Δ k t ω := by
        have hsub_eq (m' : ℕ) (hm' : n ≤ m') :
            Xn m' t ω - Xn n t ω = ∑ k ∈ Finset.Ico n m', Δ k t ω := by
          induction m', hm' using Nat.le_induction with
          | base => simp
          | succ m' hm' ih => rw [Finset.sum_Ico_succ_top hm', ← ih]; dsimp [Δ]; abel
        exact hsub_eq m hnm
      rw [htel]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
      exact (norm_le_sSup_image_Iic_of_le ht (hΔ_cont k ω).continuousOn).trans
        (hN₀ k (hn.trans (Finset.mem_Ico.mp hk).1)).le
    refine hsum_bd.trans ?_
    have hshift : ∑ k ∈ Finset.Ico n m, (1 / 2 : ℝ) ^ k =
        (1 / 2 : ℝ) ^ n * ∑ j ∈ Finset.range (m - n), (1 / 2 : ℝ) ^ j := by
      rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [add_comm n j, pow_add, mul_comm]
    rw [hshift, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have h1 : ((1 / 2 : ℝ) ^ (m - n) - 1) / (1 / 2 - 1 : ℝ) ≤ 2 := by
      have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m - n) := by positivity
      have hdiv : ((1 / 2 : ℝ) ^ (m - n) - 1) / (1 / 2 - 1 : ℝ) =
          2 * (1 - (1 / 2 : ℝ) ^ (m - n)) := by ring
      linarith only [hpos, hdiv]
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n)
    linarith only [h2]
  let X_lim : ℝ≥0 → Ω → EuclideanSpace ℝ ι := fun t ω ↦
    if ω ∈ N then 0 else limUnder atTop (fun n ↦ Xn n (min t T) ω)
  have hX_lim_unif {ω : Ω} (hω : ω ∉ N) :
      ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ t ≤ T, ‖X_lim t ω - Xn n t ω‖ ≤ 2 * (1 / 2 : ℝ) ^ n := by
    obtain ⟨N₀, hN₀⟩ := h_cauchy hω
    refine ⟨N₀, fun n hn t ht ↦ ?_⟩
    have hcau : CauchySeq (fun m ↦ Xn m (min t T) ω) := by
      refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
      obtain ⟨N₁, hN₁⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨max N₀ N₁, fun p hp q hq ↦ ?_⟩
      wlog hpq : q ≤ p generalizing p q
      · rw [dist_comm]; exact this q hq p hp (le_of_not_ge hpq)
      rw [dist_eq_norm]
      have hbd := hN₀ q (le_trans (le_max_left _ _) hq) p hpq (min t T) (min_le_right _ _)
      have hpow : (1 / 2 : ℝ) ^ q ≤ (1 / 2 : ℝ) ^ N₁ :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_trans (le_max_right _ _) hq)
      linarith only [hbd, hpow, hN₁]
    have hlim : Tendsto (fun m ↦ Xn m (min t T) ω) atTop (𝓝 (X_lim t ω)) := by
      simp only [X_lim, hω, ↓reduceIte]; exact hcau.tendsto_limUnder
    refine le_of_tendsto
      ((continuous_norm.comp (continuous_id.sub continuous_const)).tendsto _ |>.comp hlim)
      (eventually_atTop.mpr ⟨n, fun m hm ↦ ?_⟩)
    simpa [min_eq_left ht] using hN₀ n hn m hm t ht
  have hX_lim_cont (ω : Ω) : Continuous (fun t ↦ X_lim t ω) := by
    by_cases hω : ω ∈ N
    · simp only [X_lim, hω, ↓reduceIte]; exact continuous_const
    · obtain ⟨N₀, hN₀⟩ := hX_lim_unif hω
      refine Metric.continuous_iff.mpr fun t ε hε ↦ ?_
      obtain ⟨N₁, hN₁⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε / 6)
        (by norm_num : (1 / 2 : ℝ) < 1)
      let n : ℕ := max N₀ N₁
      have hcont_n : Continuous (fun s : ℝ≥0 ↦ Xn n (min s T) ω) :=
        (hXn_cont n ω).comp (continuous_id.min continuous_const)
      obtain ⟨δ, hδ, hδ_unif⟩ := Metric.continuous_iff.mp hcont_n t (ε / 3) (by linarith only [hε])
      refine ⟨δ, hδ, fun s hs ↦ ?_⟩
      have h1 : ‖X_lim s ω - Xn n (min s T) ω‖ ≤ 2 * (1 / 2 : ℝ) ^ n := by
        have := hN₀ n (le_max_left _ _) (min s T) (min_le_right _ _)
        simpa [X_lim, hω, min_eq_left (min_le_right s T)] using this
      have h2 : ‖X_lim t ω - Xn n (min t T) ω‖ ≤ 2 * (1 / 2 : ℝ) ^ n := by
        have := hN₀ n (le_max_left _ _) (min t T) (min_le_right _ _)
        simpa [X_lim, hω, min_eq_left (min_le_right t T)] using this
      have hpow : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N₁ :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right _ _)
      have h3 : ‖Xn n (min s T) ω - Xn n (min t T) ω‖ < ε / 3 := by
        simpa [dist_eq_norm] using hδ_unif s hs
      rw [dist_eq_norm]
      have htri : ‖X_lim s ω - X_lim t ω‖ ≤
          ‖X_lim s ω - Xn n (min s T) ω‖ +
            ‖Xn n (min s T) ω - Xn n (min t T) ω‖ +
            ‖X_lim t ω - Xn n (min t T) ω‖ := by
        have hsub_eq : X_lim s ω - X_lim t ω =
            (X_lim s ω - Xn n (min s T) ω) +
              (Xn n (min s T) ω - Xn n (min t T) ω) -
              (X_lim t ω - Xn n (min t T) ω) := by abel
        exact hsub_eq ▸ (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
      linarith only [htri, h1, h2, h3, hpow, hN₁]
  have hX_lim_ad : StronglyAdapted 𝒢 X_lim := by
    intro t
    have hsm_lim : StronglyMeasurable[𝒢 t] (X_lim t) := by
      have hlim_ae : ∀ ω ∉ N, Tendsto (fun n ↦ Xn n (min t T) ω) atTop
          (𝓝 (limUnder atTop (fun n ↦ Xn n (min t T) ω))) := fun ω hω ↦ by
        obtain ⟨N₀, hN₀⟩ := hX_lim_unif hω
        have h1 : Tendsto (fun n ↦ Xn n (min t T) ω) atTop (𝓝 (X_lim (min t T) ω)) := by
          refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
          obtain ⟨N₁, hN₁⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε / 2)
            (by norm_num : (1 / 2 : ℝ) < 1)
          refine ⟨max N₀ N₁, fun n hn ↦ ?_⟩
          rw [dist_eq_norm, norm_sub_rev]
          have hpow : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N₁ :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_trans (le_max_right _ _) hn)
          have hbd := hN₀ n (le_trans (le_max_left _ _) hn) (min t T) (min_le_right _ _)
          linarith only [hbd, hpow, hN₁]
        simpa [X_lim, hω, min_eq_left (min_le_right t T)] using h1
      let f : ℕ → Ω → EuclideanSpace ℝ ι := fun n ω ↦
        if ω ∈ N then 0 else Xn n (min t T) ω
      have hf_sm (n : ℕ) : StronglyMeasurable[𝒢 t] (f n) := by
        let : MeasurableSpace Ω := 𝒢 t
        exact stronglyMeasurable_const.ite
          (ℱ.measurableSet_ambientNullAugmentation_of_null P t hN_meas hN_null)
          (((hXn_sup n).stronglyAdapted (min_le_right t T)).mono (𝒢.mono (min_le_left t T)))
      have hf_lim (ω : Ω) : Tendsto (fun n ↦ f n ω) atTop (𝓝 (X_lim t ω)) := by
        by_cases hω : ω ∈ N
        · simp [f, X_lim, hω]
        · simp only [f, X_lim, hω, ↓reduceIte]
          simpa [X_lim, hω, min_eq_left (min_le_right t T)] using hlim_ae ω hω
      exact stronglyMeasurable_of_tendsto atTop hf_sm (tendsto_pi_nhds.mpr hf_lim)
    exact hsm_lim
  let b_seq : ℕ → ℝ := fun k ↦ Real.sqrt (A₀ * (M * (T : ℝ)) ^ k / (k.factorial : ℝ))
  have hb_nn (k : ℕ) : 0 ≤ b_seq k := Real.sqrt_nonneg _
  have hb_sum : Summable b_seq := by
    have htend : Tendsto (fun k : ℕ ↦ 4 * M * (T : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds one_pos))
    have hstep_le (k : ℕ) (hk : K₀ ≤ k) : b_seq (k + 1) ≤ (1 / 2 : ℝ) * b_seq k := by
      have h1 : A₀ * (M * (T : ℝ)) ^ (k + 1) / ((k + 1).factorial : ℝ) =
          (A₀ * (M * (T : ℝ)) ^ k / (k.factorial : ℝ)) *
            (M * (T : ℝ) / ((k : ℝ) + 1)) := by
        rw [Nat.factorial_succ, Nat.cast_mul, pow_succ, Nat.cast_add, Nat.cast_one]
        field_simp [Nat.factorial_ne_zero k, (Nat.cast_add_one_pos k).ne']
      have h2 : M * (T : ℝ) / ((k : ℝ) + 1) ≤ (1 / 2 : ℝ) ^ 2 := by
        have h4 : 4 * (M * (T : ℝ) / ((k : ℝ) + 1)) = 4 * M * (T : ℝ) / ((k : ℝ) + 1) := by ring
        linarith only [hK₀ k hk, h4]
      have h3 : A₀ * (M * (T : ℝ)) ^ (k + 1) / ((k + 1).factorial : ℝ) ≤
          ((1 / 2 : ℝ) ^ 2) * (A₀ * (M * (T : ℝ)) ^ k / (k.factorial : ℝ)) := by
        rw [h1]
        exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (mul_comm _ _)
      calc b_seq (k + 1) ≤ Real.sqrt (((1 / 2 : ℝ) ^ 2) *
            (A₀ * (M * (T : ℝ)) ^ k / (k.factorial : ℝ))) := Real.sqrt_le_sqrt h3
        _ = (1 / 2 : ℝ) * b_seq k := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    have hshift_bd (j : ℕ) : b_seq (K₀ + j) ≤ b_seq K₀ * (1 / 2 : ℝ) ^ j := by
      induction j with
      | zero => simp
      | succ j ih =>
          have h1 := hstep_le (K₀ + j) (Nat.le_add_right _ _)
          calc b_seq (K₀ + (j + 1)) = b_seq ((K₀ + j) + 1) := by ring_nf
            _ ≤ (1 / 2 : ℝ) * b_seq (K₀ + j) := h1
            _ ≤ (1 / 2 : ℝ) * (b_seq K₀ * (1 / 2 : ℝ) ^ j) :=
                  mul_le_mul_of_nonneg_left ih (by norm_num)
            _ = b_seq K₀ * (1 / 2 : ℝ) ^ (j + 1) := by rw [pow_succ']; ring
    have hshift_sum : Summable (fun j : ℕ ↦ b_seq (K₀ + j)) :=
      Summable.of_nonneg_of_le (fun j ↦ hb_nn _) hshift_bd
        (summable_geometric_two.mul_left (b_seq K₀))
    exact (summable_nat_add_iff K₀).mp (by simpa [add_comm] using hshift_sum)
  let S_diff : ℕ → Ω → ℝ := fun n ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖Xn n t ω - X_lim t ω‖) '' Set.Iic T)
  have hS_diff_meas (n : ℕ) : Measurable (S_diff n) := measurable_sSup_norm_image_Iic (T := T)
    (fun t ht ↦ (((hXn_sup n).stronglyAdapted ht).sub (hX_lim_ad t)).mono (𝒢.le t))
    (fun ω ↦ ((hXn_cont n ω).sub (hX_lim_cont ω)).continuousOn)
  have hS_diff_bd : ∀ n : ℕ, MemLp (S_diff n) 2 P ∧
      ∫ ω, S_diff n ω ^ 2 ∂P ≤ (∑' k : ℕ, b_seq (n + k)) ^ 2 := by
    intro n
    let D_nm : ℕ → Ω → ℝ := fun m ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖Xn m t ω - Xn n t ω‖) '' Set.Iic T)
    have hD_meas (m : ℕ) : Measurable (D_nm m) := measurable_sSup_norm_image_Iic (T := T)
      (fun t ht ↦ (((hXn_sup m).stronglyAdapted ht).sub
        ((hXn_sup n).stronglyAdapted ht)).mono (𝒢.le t))
      (fun ω ↦ ((hXn_cont m ω).sub (hXn_cont n ω)).continuousOn)
    have hD_le_sum (m : ℕ) (hnm : n ≤ m) (ω : Ω) : D_nm m ω ≤ ∑ k ∈ Finset.Ico n m, S_n k ω := by
      refine csSup_le ((Set.nonempty_Iic (a := T)).image _) ?_
      rintro _ ⟨t, ht, rfl⟩
      have htel : Xn m t ω - Xn n t ω = ∑ k ∈ Finset.Ico n m, Δ k t ω := by
        have hsub_eq (m' : ℕ) (hm' : n ≤ m') :
            Xn m' t ω - Xn n t ω = ∑ k ∈ Finset.Ico n m', Δ k t ω := by
          induction m', hm' using Nat.le_induction with
          | base => simp
          | succ m' hm' ih => rw [Finset.sum_Ico_succ_top hm', ← ih]; dsimp [Δ]; abel
        exact hsub_eq m hnm
      dsimp only; rw [htel]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦
        norm_le_sSup_image_Iic_of_le ht (hΔ_cont k ω).continuousOn)
    have hD_eLp (m : ℕ) (hnm : n ≤ m) :
        eLpNorm (D_nm m) 2 P ≤ ENNReal.ofReal (∑' k : ℕ, b_seq (n + k)) := by
      have hD_nonneg (ω : Ω) : 0 ≤ D_nm m ω := sSup_norm_image_Iic_nonneg (T := T) _
      have h1 : eLpNorm (D_nm m) 2 P ≤ eLpNorm (∑ k ∈ Finset.Ico n m, S_n k) 2 P := by
        refine eLpNorm_mono (hD_meas m).aestronglyMeasurable fun ω ↦ ?_
        rw [Real.norm_of_nonneg (hD_nonneg ω), Real.norm_of_nonneg (by
          simpa using Finset.sum_nonneg fun k _ ↦
            sSup_norm_image_Iic_nonneg (T := T) (fun t ↦ Δ k t ω))]
        simpa using hD_le_sum m hnm ω
      have h2 : eLpNorm (∑ k ∈ Finset.Ico n m, S_n k) 2 P ≤
          ∑ k ∈ Finset.Ico n m, eLpNorm (S_n k) 2 P :=
        eLpNorm_sum_le one_le_two
      have hSn_eLp (k : ℕ) : eLpNorm (S_n k) 2 P ≤ ENNReal.ofReal (b_seq k) := by
        have hsq : ∫⁻ ω, ‖S_n k ω‖ₑ ^ (2 : ℝ) ∂P ≤ ENNReal.ofReal (b_seq k) ^ (2 : ℝ) := by
          have hnorm : ∀ ω, ‖S_n k ω‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (S_n k ω ^ 2) := fun ω ↦ by
            rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sSup_norm_image_Iic_nonneg (T := T) _),
              ENNReal.ofReal_rpow_of_nonneg (sSup_norm_image_Iic_nonneg (T := T) _) (by norm_num)]
            norm_cast
          simp_rw [hnorm]
          rw [← ofReal_integral_eq_lintegral_ofReal (hΔ_sup k).memLp_sSup_norm.integrable_sq
            (.of_forall fun _ ↦ sq_nonneg _), ENNReal.ofReal_rpow_of_nonneg (hb_nn k) (by norm_num)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hdec := hdecay k (T : ℝ) ⟨T.coe_nonneg, le_rfl⟩
          have hle_sq : A₀ * (M * (T : ℝ)) ^ k / (k.factorial : ℝ) = b_seq k ^ 2 := by
            dsimp only [b_seq]; rw [Real.sq_sqrt (by positivity)]
          rw [show b_seq k ^ (2 : ℝ) = b_seq k ^ (2 : ℕ) by norm_cast, ← hle_sq]
          simpa [φ, Real.toNNReal_coe, S_n] using hdec
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
          (hSn_meas k).aestronglyMeasurable]
        have hpow_le := ENNReal.rpow_le_rpow hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
        have hr : (ENNReal.ofReal (b_seq k) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) =
            ENNReal.ofReal (b_seq k) := by rw [← ENNReal.rpow_mul]; norm_num
        simpa [one_div, ENNReal.toReal_ofNat] using hpow_le.trans_eq hr
      have h3 : ∑ k ∈ Finset.Ico n m, eLpNorm (S_n k) 2 P ≤
          ENNReal.ofReal (∑' k : ℕ, b_seq (n + k)) := by
        have hle1 : ∑ k ∈ Finset.Ico n m, eLpNorm (S_n k) 2 P ≤
            ∑ k ∈ Finset.Ico n m, ENNReal.ofReal (b_seq k) :=
          Finset.sum_le_sum fun k _ ↦ hSn_eLp k
        rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hb_nn k)] at hle1
        refine hle1.trans (ENNReal.ofReal_le_ofReal ?_)
        have hsum_tail : Summable (fun k : ℕ ↦ b_seq (n + k)) := by
          simpa [add_comm] using (summable_nat_add_iff n).mpr hb_sum
        rw [Finset.sum_Ico_eq_sum_range _ _]
        exact hsum_tail.sum_le_tsum (Finset.range (m - n)) (fun j _ ↦ hb_nn _)
      exact (h1.trans h2).trans h3
    have hD_lim_ae : ∀ᵐ ω ∂P, Tendsto (fun m ↦ D_nm m ω) atTop (𝓝 (S_diff n ω)) := by
      filter_upwards [compl_mem_ae_iff.mpr hN_null] with ω hω
      obtain ⟨N₀, hN₀⟩ := hX_lim_unif hω
      refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
      obtain ⟨N₁, hN₁⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨max N₀ N₁, fun m hm ↦ ?_⟩
      have hbd := hN₀ m (le_trans (le_max_left _ _) hm)
      have hpow : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ N₁ :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_trans (le_max_right _ _) hm)
      have hdiff_le (t : ℝ≥0) (ht : t ≤ T) :
          |‖Xn m t ω - Xn n t ω‖ - ‖Xn n t ω - X_lim t ω‖| ≤ 2 * (1 / 2 : ℝ) ^ m := by
        have h1 : ‖Xn m t ω - Xn n t ω‖ - ‖Xn n t ω - X_lim t ω‖ ≤ ‖X_lim t ω - Xn m t ω‖ := by
          have := norm_sub_norm_le (Xn n t ω - Xn m t ω) (Xn n t ω - X_lim t ω)
          have heq : (Xn n t ω - Xn m t ω) - (Xn n t ω - X_lim t ω) =
              X_lim t ω - Xn m t ω := by abel
          rwa [heq, norm_sub_rev (Xn n t ω) (Xn m t ω)] at this
        have h2 : ‖Xn n t ω - X_lim t ω‖ - ‖Xn m t ω - Xn n t ω‖ ≤ ‖X_lim t ω - Xn m t ω‖ := by
          have := norm_sub_norm_le (Xn n t ω - X_lim t ω) (Xn n t ω - Xn m t ω)
          have heq : (Xn n t ω - X_lim t ω) - (Xn n t ω - Xn m t ω) =
              Xn m t ω - X_lim t ω := by abel
          rwa [heq, norm_sub_rev (Xn m t ω) (X_lim t ω), norm_sub_rev (Xn n t ω) (Xn m t ω)] at this
        exact abs_le.mpr ⟨by linarith only [h2, hbd t ht], by linarith only [h1, hbd t ht]⟩
      have hD_up : D_nm m ω ≤ S_diff n ω + 2 * (1 / 2 : ℝ) ^ m := by
        refine csSup_le ((Set.nonempty_Iic (a := T)).image _) ?_
        rintro _ ⟨t, ht, rfl⟩
        have hs := norm_le_sSup_image_Iic_of_le ht ((hXn_cont n ω).sub (hX_lim_cont ω)).continuousOn
        dsimp only [Pi.sub_apply] at hs
        have ha := abs_le.mp (hdiff_le t ht)
        linarith only [hs, ha.2]
      have hS_up : S_diff n ω ≤ D_nm m ω + 2 * (1 / 2 : ℝ) ^ m := by
        refine csSup_le ((Set.nonempty_Iic (a := T)).image _) ?_
        rintro _ ⟨t, ht, rfl⟩
        have hs := norm_le_sSup_image_Iic_of_le ht ((hXn_cont m ω).sub (hXn_cont n ω)).continuousOn
        dsimp only [Pi.sub_apply] at hs
        have ha := abs_le.mp (hdiff_le t ht)
        linarith only [hs, ha.1]
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith only [hD_up, hS_up, hpow, hN₁]
    have hlint :
        ∫⁻ ω, ENNReal.ofReal (S_diff n ω ^ 2) ∂P ≤
          ENNReal.ofReal ((∑' k : ℕ, b_seq (n + k)) ^ 2) := by
      have hae_liminf : (fun ω ↦ ENNReal.ofReal (S_diff n ω ^ 2)) =ᵐ[P]
          fun ω ↦ liminf (fun m ↦ ENNReal.ofReal (D_nm m ω ^ 2)) atTop :=
        hD_lim_ae.mono fun ω hω ↦
          ((ENNReal.continuous_ofReal.tendsto _).comp
            (((continuous_pow 2).tendsto _).comp hω)).liminf_eq.symm
      rw [lintegral_congr_ae hae_liminf]
      refine (lintegral_liminf_le fun m ↦ ((hD_meas m).pow_const 2).ennreal_ofReal).trans ?_
      refine liminf_le_of_frequently_le (eventually_atTop.mpr ⟨n, fun m hm ↦ ?_⟩).frequently
      have h1 : (∫⁻ ω, ENNReal.ofReal (D_nm m ω ^ 2) ∂P) = (eLpNorm (D_nm m) 2 P) ^ (2 : ℝ) := by
        have heq : ∀ ω, ENNReal.ofReal (D_nm m ω ^ 2) = ‖D_nm m ω‖ₑ ^ (2 : ℝ) := fun ω ↦ by
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sSup_norm_image_Iic_nonneg (T := T) _),
            ENNReal.ofReal_rpow_of_nonneg (sSup_norm_image_Iic_nonneg (T := T) _) (by norm_num)]
          norm_cast
        simp_rw [heq]
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
          (hD_meas m).aestronglyMeasurable, ← ENNReal.rpow_mul]
        norm_num
      rw [h1]
      have h2 := ENNReal.rpow_le_rpow (hD_eLp m hm) (by norm_num : (0 : ℝ) ≤ 2)
      refine h2.trans_eq ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg fun k ↦ hb_nn _) (by norm_num)]
      norm_cast
    have hint_sq : Integrable (fun ω ↦ S_diff n ω ^ 2) P :=
      ⟨((hS_diff_meas n).pow_const 2).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)).mpr
          (hlint.trans_lt ENNReal.ofReal_lt_top)⟩
    have hmem : MemLp (S_diff n) 2 P :=
      (memLp_two_iff_integrable_sq_norm (hS_diff_meas n).aestronglyMeasurable).mpr
        (hint_sq.congr (.of_forall fun ω ↦ by
          dsimp only; rw [Real.norm_of_nonneg (sSup_norm_image_Iic_nonneg (T := T) _)]))
    refine ⟨hmem, ?_⟩
    rw [← ENNReal.ofReal_le_ofReal_iff (sq_nonneg _),
      ofReal_integral_eq_lintegral_ofReal hint_sq (.of_forall fun _ ↦ sq_nonneg _)]
    exact hlint
  have hX_lim_sup : HasContinuousSupMoment 𝒢 P T 2 X_lim := by
    let B_lim : Ω → ℝ := fun ω ↦ ‖ξ ω‖ + S_diff 0 ω
    have hB_lim : MemLp B_lim 2 P := hξ_lp.norm.add (hS_diff_bd 0).1
    refine hasContinuousSupMoment_of_continuous_ae_bdd T hX_lim_ad hX_lim_cont hB_lim
      (.of_forall fun ω t ht ↦ ?_)
    have h1 : ‖X_lim t ω‖ ≤ ‖Xn 0 t ω‖ + ‖Xn 0 t ω - X_lim t ω‖ := by
      calc ‖X_lim t ω‖ = ‖Xn 0 t ω - (Xn 0 t ω - X_lim t ω)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖Xn 0 t ω‖ + ‖Xn 0 t ω - X_lim t ω‖ := norm_sub_le _ _
    have h2 : ‖Xn 0 t ω‖ = ‖ξ ω‖ := rfl
    have h3 : ‖Xn 0 t ω - X_lim t ω‖ ≤ S_diff 0 ω :=
      norm_le_sSup_image_Iic_of_le ht ((hXn_cont 0 ω).sub (hX_lim_cont ω)).continuousOn
    dsimp only [B_lim]
    linarith only [h1, h2, h3]
  have hσ_abs_bd : ∀ t ≤ T, ∀ x, ∀ i j, |σ t x i j| ≤ K * (1 + ‖x‖) := by
    intro t ht x i j
    have h1s : (σ t x i j) ^ 2 ≤ ∑ j' : κ, (σ t x i j') ^ 2 :=
      Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
    have h2s : ∑ j' : κ, (σ t x i j') ^ 2 ≤ ∑ i' : ι, ∑ j' : κ, (σ t x i' j') ^ 2 :=
      Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ i)
    have hsq : (σ t x i j) ^ 2 ≤ (K * (1 + ‖x‖)) ^ 2 :=
      (h1s.trans h2s).trans ((hσ_growth t ht x).trans_eq (mul_pow K (1 + ‖x‖) 2).symm)
    have hr : 0 ≤ K * (1 + ‖x‖) := mul_nonneg hK (by linarith only [norm_nonneg x])
    rwa [← abs_of_nonneg hr, ← sq_le_sq]
  have hH_lim_bi (i : ι) (j : κ) : BrownianIntegrable 𝒢 P
      (fun s ω ↦ if s ≤ T then σ s (X_lim (min s T) ω) i j else 0) :=
    brownianIntegrable_diffusion_of_hasContinuousSupMoment
      hσ_meas hσ_cont hK hσ_abs_bd hX_lim_sup i j
  let H_lim : ι → κ → ℝ≥0 → Ω → ℝ :=
    fun i j s ω ↦ if s ≤ T then σ s (X_lim (min s T) ω) i j else 0
  let Hn : ℕ → ι → κ → ℝ≥0 → Ω → ℝ :=
    fun n i j s ω ↦ if s ≤ T then σ s (Xn n (min s T) ω) i j else 0
  let ΔH_lim : ℕ → ι → κ → ℝ≥0 → Ω → ℝ := fun n i j s ω ↦ Hn n i j s ω - H_lim i j s ω
  have hΔH_lim_bi (n : ℕ) (i : ι) (j : κ) : BrownianIntegrable 𝒢 P (ΔH_lim n i j) :=
    (hXn_bi n i j).sub (hH_lim_bi i j)
  let V_diff : ℕ → ℝ≥0 → Ω → EuclideanSpace ℝ ι := fun n t ω ↦
    WithLp.toLp 2 (fun i : ι ↦ indepMultiIto hB𝒢 (ΔH_lim n i) t ω)
  let SV_diff : ℕ → Ω → ℝ := fun n ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖V_diff n t ω‖) '' Set.Iic T)
  have hSV_bd (n : ℕ) : MemLp (SV_diff n) 2 P ∧
      ∫ ω, SV_diff n ω ^ 2 ∂P ≤ 4 * C₂ ^ 2 * (T : ℝ) * (∑' k : ℕ, b_seq (n + k)) ^ 2 := by
    have hdoob := integral_sq_sSup_norm_indepMultiIto_le hB𝒢 hcB (hΔH_lim_bi n) T
    refine ⟨hdoob.1, hdoob.2.trans ?_⟩
    have hmi (i : ι) (j : κ) :
        Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) T, (ΔH_lim n i j s.toNNReal ω) ^ 2) P := by
      have hint_quad : Integrable (itoQuadVar (ΔH_lim n i j) T) P := by
        have hsq : Integrable (fun ω ↦
            ((hB𝒢.coord_isFilteredPreBrownianReal j).itoIntegral (ΔH_lim n i j) T ω) ^ 2) P :=
          ((hB𝒢.coord_isFilteredPreBrownianReal j).memLp_itoIntegral (hcB j)
            (hΔH_lim_bi n i j) T).integrable_sq
        have hm := ((hB𝒢.coord_isFilteredPreBrownianReal j).martingale_sq_itoIntegral_sub_itoQuadVar
          (hcB j) (hΔH_lim_bi n i j)).integrable T
        have heq : itoQuadVar (ΔH_lim n i j) T = fun ω ↦
            ((hB𝒢.coord_isFilteredPreBrownianReal j).itoIntegral (ΔH_lim n i j) T ω) ^ 2 -
            (((hB𝒢.coord_isFilteredPreBrownianReal j).itoIntegral (ΔH_lim n i j) T ω) ^ 2 -
              itoQuadVar (ΔH_lim n i j) T ω) := by ext ω; ring
        rw [heq]; exact hsq.sub hm
      refine hint_quad.congr (.of_forall fun ω ↦ ?_)
      rw [itoQuadVar_apply, setIntegral_Ioc_nnvolume_eq_Icc_real (fun s ↦ (ΔH_lim n i j s ω) ^ 2) T]
    have hsum_int :
        Integrable (fun ω ↦ ∑ i : ι, ∑ j : κ,
          ∫ s in Set.Icc (0 : ℝ) T, (ΔH_lim n i j s.toNNReal ω) ^ 2) P :=
      integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hmi i j
    have hae_H : ∀ᵐ ω ∂P,
        ∑ i : ι, ∑ j : κ, ∫ s in Set.Icc (0 : ℝ) T, (ΔH_lim n i j s.toNNReal ω) ^ 2 ≤
          C₂ ^ 2 * (T : ℝ) * S_diff n ω ^ 2 := by
      have hmem_ae (i : ι) (j : κ) : ∀ᵐ ω ∂P,
          IntegrableOn (fun s : ℝ ↦ (ΔH_lim n i j s.toNNReal ω) ^ 2) (Set.Icc (0 : ℝ) T) := by
        filter_upwards [(hΔH_lim_bi n i j).locallyBrownianIntegrable.ae_memLp] with ω hω
        have hm := (hω T).integrable_sq
        rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← nnvolume_def] at hm
        have hmem_Iic : IntegrableOn (fun s : ℝ≥0 ↦ (ΔH_lim n i j s ω) ^ 2)
            (Set.Iic T) nnvolume := by
          refine MeasureTheory.IntegrableOn.congr_set_ae hm (MeasureTheory.ae_eq_set.mpr ⟨?_, ?_⟩)
          · have hsub : Set.Iic T \ Set.Ioc (0 : ℝ≥0) T ⊆ ({0} : Set ℝ≥0) := by
              intro s hs; simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_Ioc, not_and] at hs
              by_contra h0; exact hs.2 (pos_iff_ne_zero.mpr h0) hs.1
            exact measure_mono_null hsub (measure_singleton 0)
          · have hsub : Set.Ioc (0 : ℝ≥0) T \ Set.Iic T = ∅ := by
              ext s; simp only [Set.mem_sdiff, Set.mem_Ioc, Set.mem_Iic, Set.mem_empty_iff_false,
                iff_false, not_and, not_not]; exact fun h ↦ h.2
            simp [hsub]
        simpa using (integrableOn_Icc_real_iff_nnvolume_Iic
          (fun s : ℝ≥0 ↦ (ΔH_lim n i j s ω) ^ 2) T).mpr hmem_Iic
      filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hmem_ae i j]
        with ω hmemω
      have hsum_sw :
          ∑ i : ι, ∑ j : κ, ∫ s in Set.Icc (0 : ℝ) T, (ΔH_lim n i j s.toNNReal ω) ^ 2 =
            ∫ s in Set.Icc (0 : ℝ) T, ∑ i : ι, ∑ j : κ, (ΔH_lim n i j s.toNNReal ω) ^ 2 := by
        simp_rw [← integral_finsetSum Finset.univ fun j _ ↦ hmemω _ j]
        exact (integral_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦ hmemω i j).symm
      rw [hsum_sw]
      have h_rhs : IntegrableOn (fun _ : ℝ ↦ C₂ ^ 2 * S_diff n ω ^ 2) (Set.Icc (0 : ℝ) T) :=
        integrableOn_const measure_Icc_lt_top.ne
      have hle_int := setIntegral_mono_on
        (integrable_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦ hmemω i j)
        h_rhs measurableSet_Icc fun s hs ↦ by
          have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
          have heq_ij (i : ι) (j : κ) :
              ΔH_lim n i j s.toNNReal ω =
                σ s.toNNReal (Xn n s.toNNReal ω) i j -
                  σ s.toNNReal (X_lim s.toNNReal ω) i j := by simp [ΔH_lim, Hn, H_lim, hsT]
          simp_rw [heq_ij]
          have h1 := hσ_lip s.toNNReal hsT (Xn n s.toNNReal ω) (X_lim s.toNNReal ω)
          have h2 : ‖Xn n s.toNNReal ω - X_lim s.toNNReal ω‖ ^ 2 ≤ S_diff n ω ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_le_sSup_image_Iic_of_le hsT
              ((hXn_cont n ω).sub (hX_lim_cont ω)).continuousOn) 2
          exact h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg C₂))
      have hval_rhs :
          ∫ _ in Set.Icc (0 : ℝ) T, C₂ ^ 2 * S_diff n ω ^ 2 =
            C₂ ^ 2 * (T : ℝ) * S_diff n ω ^ 2 := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
          ENNReal.toReal_ofReal T.coe_nonneg]; ring
      exact hle_int.trans_eq hval_rhs
    have h1 :
        ∑ i : ι, ∑ j : κ, ∫ ω, (∫ s in Set.Icc (0 : ℝ) T, (ΔH_lim n i j s.toNNReal ω) ^ 2) ∂P =
          ∫ ω, (∑ i : ι, ∑ j : κ,
            ∫ s in Set.Icc (0 : ℝ) T, (ΔH_lim n i j s.toNNReal ω) ^ 2) ∂P := by
      simp_rw [← integral_finsetSum Finset.univ fun j _ ↦ hmi _ j]
      exact (integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hmi i j).symm
    have h2 := integral_mono_ae hsum_int
      ((hS_diff_bd n).1.integrable_sq.const_mul (C₂ ^ 2 * (T : ℝ))) hae_H
    rw [← h1, integral_const_mul] at h2
    have h3 : 4 * ∑ i : ι, ∑ j : κ,
        ∫ ω, (∫ s in Set.Icc (0 : ℝ) T, (ΔH_lim n i j s.toNNReal ω) ^ 2) ∂P ≤
          4 * (C₂ ^ 2 * (T : ℝ) * ∫ ω, S_diff n ω ^ 2 ∂P) :=
      mul_le_mul_of_nonneg_left h2 (by norm_num)
    have h4 := mul_le_mul_of_nonneg_left (hS_diff_bd n).2
      (by positivity : 0 ≤ 4 * C₂ ^ 2 * (T : ℝ))
    linarith only [h3, h4]
  have htail_zero : Tendsto (fun n : ℕ ↦ ∑' k : ℕ, b_seq (n + k)) atTop (𝓝 0) := by
    have hsum_eq (n : ℕ) :
        (∑' k : ℕ, b_seq (n + k)) = (∑' k : ℕ, b_seq k) - ∑ k ∈ Finset.range n, b_seq k := by
      have heq := hb_sum.sum_add_tsum_nat_add n
      have hcomm : (∑' i : ℕ, b_seq (n + i)) = ∑' i : ℕ, b_seq (i + n) := by
        congr 1; ext i; rw [add_comm]
      linarith only [heq, hcomm]
    simp_rw [hsum_eq]
    simpa [sub_self] using
      (tendsto_const_nhds (x := ∑' k : ℕ, b_seq k)).sub hb_sum.hasSum.tendsto_sum_nat
  have hSV_tendsto :
      Tendsto (fun n : ℕ ↦ ∫ ω, SV_diff n ω ^ 2 ∂P) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (fun n ↦ (hSV_bd n).2) ?_
    simpa using (htail_zero.pow 2).const_mul (4 * C₂ ^ 2 * (T : ℝ))
  let choose_sub : ∀ k : ℕ,
      { n : ℕ // k ≤ n ∧ ∫ ω, SV_diff n ω ^ 2 ∂P ≤ (1 / 8 : ℝ) ^ k } := fun k ↦
    have hex : ∃ n : ℕ, k ≤ n ∧ ∫ ω, SV_diff n ω ^ 2 ∂P ≤ (1 / 8 : ℝ) ^ k :=
      let ⟨N, hN⟩ := eventually_atTop.mp (hSV_tendsto.eventually
        (gt_mem_nhds (by positivity : 0 < (1 / 8 : ℝ) ^ k)))
      ⟨max k N, le_max_left _ _, (hN _ (le_max_right _ _)).le⟩
    ⟨hex.choose, hex.choose_spec⟩
  let ψ : ℕ → ℕ := fun k ↦ (choose_sub k).val
  have hψ_ge (k : ℕ) : k ≤ ψ k := (choose_sub k).property.1
  have hψ_bd (k : ℕ) : ∫ ω, SV_diff (ψ k) ω ^ 2 ∂P ≤ (1 / 8 : ℝ) ^ k := (choose_sub k).property.2
  have hψ_atTop : Tendsto ψ atTop atTop := tendsto_atTop_mono hψ_ge tendsto_id
  have hSV_ae_zero : ∀ᵐ ω ∂P, Tendsto (fun k ↦ SV_diff (ψ k) ω) atTop (𝓝 0) := by
    let F_k : ℕ → Set Ω := fun k ↦ {ω : Ω | (1 / 2 : ℝ) ^ k ≤ SV_diff (ψ k) ω}
    have hF_bd (k : ℕ) : P (F_k k) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
      have hsub : F_k k ⊆ {ω : Ω | ((1 / 2 : ℝ) ^ k) ^ 2 ≤ SV_diff (ψ k) ω ^ 2} :=
        fun _ (hω : (1 / 2 : ℝ) ^ k ≤ SV_diff (ψ k) _) ↦ pow_le_pow_left₀ (by positivity) hω 2
      have hmarkov := mul_meas_ge_le_integral_of_nonneg
        (.of_forall fun ω ↦ sq_nonneg (SV_diff (ψ k) ω)) (hSV_bd (ψ k)).1.integrable_sq
        (((1 / 2 : ℝ) ^ k) ^ 2)
      have hpos : (0 : ℝ) < ((1 / 2 : ℝ) ^ k) ^ 2 := by positivity
      have h1 : ((1 / 2 : ℝ) ^ k) ^ 2 * P.real (F_k k) ≤ (1 / 8 : ℝ) ^ k :=
        (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hpos.le).trans (hmarkov.trans (hψ_bd k))
      have heq : (4 : ℝ) ^ k * (((1 / 2 : ℝ) ^ k) ^ 2) = 1 := by
        rw [← pow_mul, mul_comm k 2, pow_mul, ← mul_pow]; norm_num
      have h2 : P.real (F_k k) ≤ (4 : ℝ) ^ k * (1 / 8 : ℝ) ^ k := by
        have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 4 ^ k)
        calc P.real (F_k k) = ((4 : ℝ) ^ k * ((1 / 2 : ℝ) ^ k) ^ 2) * P.real (F_k k) := by
              rw [heq, one_mul]
          _ ≤ (4 : ℝ) ^ k * (1 / 8 : ℝ) ^ k := by linarith only [hmul]
      have h3 : (4 : ℝ) ^ k * (1 / 8 : ℝ) ^ k = (1 / 2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (h2.trans_eq h3)
    have hsum_ne_top : (∑' k : ℕ, P (F_k k)) ≠ ⊤ := by
      have h1 : (∑' k : ℕ, P (F_k k)) ≤ ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ k) :=
        tsum_le_tsum hF_bd
      have h2 : (∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ k)) =
          ENNReal.ofReal (∑' k : ℕ, (1 / 2 : ℝ) ^ k) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) summable_geometric_two).symm
      exact (h1.trans_lt (h2 ▸ ENNReal.ofReal_lt_top)).ne
    filter_upwards [ae_eventually_notMem hsum_ne_top] with ω hω
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨N₁, hN₁⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hω
    refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
    have hlt : SV_diff (ψ k) ω < (1 / 2 : ℝ) ^ k :=
      lt_of_not_ge (hN₂ k (le_trans (le_max_right _ _) hk))
    have hpow : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ N₁ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_trans (le_max_left _ _) hk)
    have hnn : 0 ≤ SV_diff (ψ k) ω := sSup_norm_image_Iic_nonneg (T := T) _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    linarith only [hlt, hpow, hN₁]
  have hsub_ito (n : ℕ) (i : ι) :
      indepMultiIto hB𝒢 (ΔH_lim n i) ≡ᵐ[P]
        indepMultiIto hB𝒢 (Hn n i) - indepMultiIto hB𝒢 (H_lim i) := by
    have hcoord (j : κ) :=
      (hB𝒢.coord_isFilteredPreBrownianReal j).itoIntegral_sub_indist (hcB j)
        (hXn_bi n i j) (hH_lim_bi i j)
    have hcont_sub : ∀ᵐ ω ∂P,
        Continuous (fun t ↦ (indepMultiIto hB𝒢 (Hn n i) - indepMultiIto hB𝒢 (H_lim i)) t ω) := by
      filter_upwards [hB𝒢.ae_continuous_indepMultiIto hcB (hXn_bi n i),
        hB𝒢.ae_continuous_indepMultiIto hcB (hH_lim_bi i)] with ω h1 h2
      exact h1.sub h2
    refine indist_iff_forall_ae_eq
      (hB𝒢.ae_continuous_indepMultiIto hcB (hΔH_lim_bi n i)) hcont_sub |>.mpr fun t ↦ ?_
    filter_upwards [ae_all_iff.mpr fun j ↦ (hcoord j).ae_eq_eval t] with ω hω
    simp only [Pi.sub_apply, indepMultiIto_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ hω j
  have hb_lim_int : ∀ᵐ ω ∂P,
      IntegrableOn (fun s : ℝ ↦ b s.toNNReal (X_lim s.toNNReal ω)) (Set.Icc 0 T) :=
    .of_forall fun ω ↦ integrableOn_drift_of_continuousOn hb_meas hb_cont
      (fun R hR ↦ ⟨K * (1 + R), mul_nonneg hK (by linarith only [hR]),
        fun s hs x hx ↦ (hb_growth s hs x).trans (mul_le_mul_of_nonneg_left
          (by linarith only [hx]) hK)⟩)
      (fun t ht ↦ hX_lim_ad t) (fun ω' ↦ (hX_lim_cont ω').continuousOn) ω
  have h_ae_sol : ∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i : ι,
      X_lim t ω i = ξ ω i +
        (∫ s in Set.Icc (0 : ℝ) t, b s.toNNReal (X_lim s.toNNReal ω) i) +
        ∑ j : κ, (hB𝒢.coord_isFilteredPreBrownianReal j).itoIntegral
          (fun s ω' ↦ if s ≤ T then σ s (X_lim (min s T) ω') i j else 0) t ω := by
    have hV_cont_all : ∀ n : ℕ, ∀ᵐ ω ∂P, Continuous (fun t ↦ V_diff n t ω) := fun n ↦ by
      filter_upwards [ae_all_iff.mpr fun i ↦ hB𝒢.ae_continuous_indepMultiIto hcB (hΔH_lim_bi n i)]
        with ω hω
      exact (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp (continuous_pi hω)
    have hb_int_w (m : ℕ) (ω : Ω) :
        IntegrableOn (fun s : ℝ ↦ b s.toNNReal (Xn m s.toNNReal ω)) (Set.Icc 0 T) :=
      integrableOn_drift_of_continuousOn hb_meas hb_cont
        (fun R hR ↦ ⟨K * (1 + R), mul_nonneg hK (by linarith only [hR]),
          fun s hs x hx ↦ (hb_growth s hs x).trans (mul_le_mul_of_nonneg_left
            (by linarith only [hx]) hK)⟩)
        (fun s hs ↦ (hXn_sup m).stronglyAdapted hs) (fun ω' ↦ (hXn_cont m ω').continuousOn) ω
    filter_upwards [compl_mem_ae_iff.mpr hN_null, hSV_ae_zero,
      ae_all_iff.mpr fun k ↦ hXn_eq (ψ k),
      ae_all_iff.mpr fun k ↦ hV_cont_all (ψ k),
      ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun i ↦ hsub_ito (ψ k) i,
      hb_lim_int]
      with ω hω hSV_lim hX_eq_k hV_cont_k hsub_k hblim t ht i
    obtain ⟨N₀, hN₀⟩ := hX_lim_unif hω
    have hXn_tendsto : ∀ s ≤ T, Tendsto (fun n ↦ Xn n s ω) atTop (𝓝 (X_lim s ω)) := by
      intro s hs
      refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
      obtain ⟨N₁, hN₁⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨max N₀ N₁, fun n hn ↦ ?_⟩
      rw [dist_eq_norm, norm_sub_rev]
      have hbd := hN₀ n (le_trans (le_max_left _ _) hn) s hs
      have hpow : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N₁ :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_trans (le_max_right _ _) hn)
      linarith only [hbd, hpow, hN₁]
    have hlim_L : Tendsto (fun k ↦ Xn (ψ k + 1) t ω i) atTop (𝓝 (X_lim t ω i)) := by
      have hshift : Tendsto (fun k ↦ ψ k + 1) atTop atTop :=
        (tendsto_add_atTop_nat 1).comp hψ_atTop
      exact ((EuclideanSpace.proj i).continuous.tendsto _).comp ((hXn_tendsto t ht).comp hshift)
    have hlim_D :
        Tendsto (fun k ↦ ∫ s in Set.Icc (0 : ℝ) t, b s.toNNReal (Xn (ψ k) s.toNNReal ω) i)
          atTop (𝓝 (∫ s in Set.Icc (0 : ℝ) t, b s.toNNReal (X_lim s.toNNReal ω) i)) := by
      refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
      obtain ⟨N₁, hN₁⟩ := exists_pow_lt_of_lt_one
        (by positivity : 0 < ε / (2 * (C₁ + 1) * ((T : ℝ) + 1))) (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨max N₀ N₁, fun k hk ↦ ?_⟩
      have hψk_ge : max N₀ N₁ ≤ ψ k := hk.trans (hψ_ge k)
      have hsub_t : Set.Icc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) T :=
        Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht)
      have hb_k := (hb_int_w (ψ k) ω).mono_set hsub_t
      have hb_l := hblim.mono_set hsub_t
      have hdiff_i :
          (∫ s in Set.Icc (0 : ℝ) t, b s.toNNReal (Xn (ψ k) s.toNNReal ω) i) -
            (∫ s in Set.Icc (0 : ℝ) t, b s.toNNReal (X_lim s.toNNReal ω) i) =
            (∫ s in Set.Icc (0 : ℝ) t,
              (b s.toNNReal (Xn (ψ k) s.toNNReal ω) - b s.toNNReal (X_lim s.toNNReal ω))) i := by
        let L : EuclideanSpace ℝ ι →L[ℝ] ℝ := EuclideanSpace.proj i
        change (∫ s in Set.Icc (0 : ℝ) t, L (b s.toNNReal (Xn (ψ k) s.toNNReal ω))) -
            (∫ s in Set.Icc (0 : ℝ) t, L (b s.toNNReal (X_lim s.toNNReal ω))) =
          L (∫ s in Set.Icc (0 : ℝ) t,
            ((fun s : ℝ ↦ b s.toNNReal (Xn (ψ k) s.toNNReal ω)) -
              fun s : ℝ ↦ b s.toNNReal (X_lim s.toNNReal ω)) s)
        rw [(ContinuousLinearMap.integral_comp_comm L (hb_k.sub hb_l)).symm]
        simp_rw [Pi.sub_apply, map_sub]
        rw [integral_sub (L.integrable_comp hb_k) (L.integrable_comp hb_l)]
      have hnorm_coord :
          ‖(∫ s in Set.Icc (0 : ℝ) t,
              (b s.toNNReal (Xn (ψ k) s.toNNReal ω) - b s.toNNReal (X_lim s.toNNReal ω))) i‖ ≤
            ‖∫ s in Set.Icc (0 : ℝ) t,
              (b s.toNNReal (Xn (ψ k) s.toNNReal ω) - b s.toNNReal (X_lim s.toNNReal ω))‖ :=
        PiLp.norm_apply_le _ i
      have h_rhs : IntegrableOn (fun _ : ℝ ↦ C₁ * (2 * (1 / 2 : ℝ) ^ (ψ k))) (Set.Icc (0 : ℝ) t) :=
        integrableOn_const measure_Icc_lt_top.ne
      have hint_le :
          ‖∫ s in Set.Icc (0 : ℝ) t,
              (b s.toNNReal (Xn (ψ k) s.toNNReal ω) - b s.toNNReal (X_lim s.toNNReal ω))‖ ≤
            (t : ℝ) * (C₁ * (2 * (1 / 2 : ℝ) ^ (ψ k))) := by
        refine (norm_integral_le_integral_norm _).trans ?_
        have h1 : ∫ s in Set.Icc (0 : ℝ) t,
            ‖b s.toNNReal (Xn (ψ k) s.toNNReal ω) - b s.toNNReal (X_lim s.toNNReal ω)‖ ≤
            ∫ _ in Set.Icc (0 : ℝ) t, C₁ * (2 * (1 / 2 : ℝ) ^ (ψ k)) := by
          refine setIntegral_mono_on (hb_k.sub hb_l).norm h_rhs measurableSet_Icc fun s hs ↦ ?_
          have hsT : s.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.mpr hs.2).trans ht
          have hlip := hb_lip s.toNNReal hsT (Xn (ψ k) s.toNNReal ω) (X_lim s.toNNReal ω)
          have hbd := hN₀ (ψ k) (le_trans (le_max_left _ _) hψk_ge) s.toNNReal hsT
          rw [norm_sub_rev (X_lim s.toNNReal ω)] at hbd
          exact hlip.trans (mul_le_mul_of_nonneg_left hbd hC₁)
        have h2 : ∫ _ in Set.Icc (0 : ℝ) t, C₁ * (2 * (1 / 2 : ℝ) ^ (ψ k)) =
            (t : ℝ) * (C₁ * (2 * (1 / 2 : ℝ) ^ (ψ k))) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
            ENNReal.toReal_ofReal t.coe_nonneg]
        exact h1.trans_eq h2
      have hpow : (1 / 2 : ℝ) ^ (ψ k) ≤ (1 / 2 : ℝ) ^ N₁ :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_trans (le_max_right _ _) hψk_ge)
      have hfin : (t : ℝ) * (C₁ * (2 * (1 / 2 : ℝ) ^ (ψ k))) < ε := by
        have hle1 : (t : ℝ) * (C₁ * (2 * (1 / 2 : ℝ) ^ (ψ k))) ≤
            ((T : ℝ) + 1) * ((C₁ + 1) * (2 * (1 / 2 : ℝ) ^ N₁)) := by
          gcongr
          · linarith only [NNReal.coe_le_coe.mpr ht]
          · linarith only [hC₁]
        have hlt2 : ((T : ℝ) + 1) * ((C₁ + 1) * (2 * (1 / 2 : ℝ) ^ N₁)) < ε := by
          have hpos : 0 < 2 * (C₁ + 1) * ((T : ℝ) + 1) := by positivity
          linarith only [(lt_div_iff₀' hpos).mp hN₁]
        exact hle1.trans_lt hlt2
      rw [Real.dist_eq, hdiff_i]
      exact (hnorm_coord.trans hint_le).trans_lt hfin
    have hlim_I :
        Tendsto (fun k ↦ ∑ j : κ, (hB𝒢.coord_isFilteredPreBrownianReal j).itoIntegral
            (Hn (ψ k) i j) t ω)
          atTop (𝓝 (∑ j : κ, (hB𝒢.coord_isFilteredPreBrownianReal j).itoIntegral
            (H_lim i j) t ω)) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hSV_lim
      have hsub_t := hsub_k k i t
      dsimp only [Pi.sub_apply] at hsub_t
      rw [← indepMultiIto_apply hB𝒢 (Hn (ψ k) i) t ω,
        ← indepMultiIto_apply hB𝒢 (H_lim i) t ω, ← hsub_t]
      have hV_coord : ‖indepMultiIto hB𝒢 (ΔH_lim (ψ k) i) t ω‖ ≤ ‖V_diff (ψ k) t ω‖ :=
        PiLp.norm_apply_le (V_diff (ψ k) t ω) i
      exact hV_coord.trans (norm_le_sSup_image_Iic_of_le ht (hV_cont_k k).continuousOn)
    have hlim_R :
        Tendsto (fun k ↦ ξ ω i +
            (∫ s in Set.Icc (0 : ℝ) t, b s.toNNReal (Xn (ψ k) s.toNNReal ω) i) +
            ∑ j : κ, (hB𝒢.coord_isFilteredPreBrownianReal j).itoIntegral (Hn (ψ k) i j) t ω)
          atTop (𝓝 (ξ ω i +
            (∫ s in Set.Icc (0 : ℝ) t, b s.toNNReal (X_lim s.toNNReal ω) i) +
            ∑ j : κ, (hB𝒢.coord_isFilteredPreBrownianReal j).itoIntegral (H_lim i j) t ω)) :=
      (tendsto_const_nhds.add hlim_D).add hlim_I
    have heq_fn : (fun k ↦ Xn (ψ k + 1) t ω i) = (fun k ↦ ξ ω i +
        (∫ s in Set.Icc (0 : ℝ) t, b s.toNNReal (Xn (ψ k) s.toNNReal ω) i) +
        ∑ j : κ, (hB𝒢.coord_isFilteredPreBrownianReal j).itoIntegral (Hn (ψ k) i j) t ω) := by
      ext k; exact hX_eq_k k t ht i
    rw [← heq_fn] at hlim_R; exact tendsto_nhds_unique hlim_L hlim_R
  exact ⟨X_lim, isLocalStrongItoSDESolutionOn_of_itoIntegral hcB (fun t _ ↦ hX_lim_ad t)
    (fun ω ↦ (hX_lim_cont ω).continuousOn) hb_lim_int hH_lim_bi h_ae_sol, hX_lim_sup, hX_lim_cont⟩

end PicardExistence
end ProbabilityTheory
end
