module

public import PaperLib.Probability.StochasticDifferentialEquation.LipschitzWellPosedness.Solution

import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import PaperLib.Probability.SPDE.StochasticWave.Gronwall
import TauCeti.Probability.Process.ExitExhaustion
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.Progressive

/-!
# Multidimensional Doob Inequality, Grönwall Engine, and Pathwise Uniqueness

This module proves the core uniqueness infrastructure for strong solutions of multidimensional Itô
SDEs on `EuclideanSpace ℝ ι`:

1. **Multidimensional Doob `L²` maximal inequality (`integral_sq_sSup_norm_indepMultiIto_le`)**:
   `E[(sup_{t ≤ T} ‖∑ j, ∫₀^t H_{·,j}(s) dB^j_s‖)^2] ≤ 4 ∑ i ∑ j E[∫₀^T H_{i,j}(s)^2 ds]`.
2. **Grönwall `L²` supremum moment engine (`integral_sq_sSup_le_of_ito_bound`)**:
   reusable stopped/unstopped integral Grönwall estimate for Itô integral inequalities on `[0, T]`,
   shared with `MomentBounds` and `Picard`.
3. **Pathwise uniqueness without a priori moment bounds**:
   stopping at combined exit times from closed balls `closedBall 0 ((R: ℝ) + 1)` and applying
   the Doob `L²` inequality plus integral Grönwall
   (`PaperLib.ProbabilityTheory.le_mul_exp_of_integrable_integral_gronwall`)
   yields `pathwise_unique_on_of_localLipschitz` and global `pathwise_unique_of_localLipschitz`
   (as well as global-Lipschitz corollaries `pathwise_unique_on_of_lipschitz` and
   `pathwise_unique_of_lipschitz`) for all continuous adapted strong solutions, without assuming
   `L²` integrability of `ξ` or `X`.

## Main declarations

* `ProbabilityTheory.linearGrowth_of_lipschitz_at_zero`
* `ProbabilityTheory.integral_sq_sSup_norm_indepMultiIto_le`
* `ProbabilityTheory.integral_sq_sSup_le_of_ito_bound`
* `ProbabilityTheory.pathwise_unique_on_of_localLipschitz`,
  `ProbabilityTheory.pathwise_unique_of_localLipschitz`,
  `ProbabilityTheory.pathwise_unique_on_of_lipschitz`,
  `ProbabilityTheory.pathwise_unique_of_lipschitz`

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

/-! ### Elementary Integral and Norm Helpers -/

section Helpers

private lemma sSup_norm_image_Iic_nonneg {E : Type*} [NormedAddCommGroup E] {T : ℝ≥0}
    (f : ℝ≥0 → E) : 0 ≤ sSup ((fun t : ℝ≥0 ↦ ‖f t‖) '' Set.Iic T) :=
  Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _

/-- Pointwise domination of `‖f t‖` by `sSup ((fun s ↦ ‖f s‖) '' Set.Iic T)` for `t ≤ T`
when `f` is continuous on `Set.Iic T`. -/
theorem norm_le_sSup_image_Iic_of_le {E : Type*} [NormedAddCommGroup E] {T t : ℝ≥0}
    {f : ℝ≥0 → E} (ht : t ≤ T) (hcont : ContinuousOn f (Set.Iic T)) :
    ‖f t‖ ≤ sSup ((fun s : ℝ≥0 ↦ ‖f s‖) '' Set.Iic T) := by
  have hcomp : IsCompact (Set.Iic T) := by rw [← Set.Icc_bot]; exact isCompact_Icc
  have hbdd : BddAbove ((fun s : ℝ≥0 ↦ ‖f s‖) '' Set.Iic T) :=
    (hcomp.image_of_continuousOn (continuous_norm.comp_continuousOn hcont)).bddAbove
  exact le_csSup hbdd (Set.mem_image_of_mem _ ht)

/-- Cauchy–Schwarz bound `(∫_{Icc 0 t} g)^2 ≤ t * ∫_{Icc 0 t} g^2` on `[0, t]`. -/
theorem sq_setIntegral_Icc_le_mul {t : ℝ≥0} {g : ℝ → ℝ}
    (hg : IntegrableOn g (Set.Icc (0 : ℝ) t))
    (hg2 : IntegrableOn (fun s ↦ g s ^ 2) (Set.Icc (0 : ℝ) t)) :
    (∫ s in Set.Icc (0 : ℝ) t, g s) ^ 2 ≤ (t : ℝ) * ∫ s in Set.Icc (0 : ℝ) t, g s ^ 2 := by
  rcases eq_or_lt_of_le (NNReal.coe_nonneg t) with ht0 | htpos
  · have hvol : volume (Set.Icc (0 : ℝ) t) = 0 := by rw [← ht0, Real.volume_Icc, sub_self]; simp
    simp [Measure.restrict_eq_zero.mpr hvol]
  · let c : ℝ := (∫ s in Set.Icc (0 : ℝ) t, g s) / (t : ℝ)
    have hnn : 0 ≤ ∫ s in Set.Icc (0 : ℝ) t, (g s - c) ^ 2 :=
      setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
    have hexp : (fun s : ℝ ↦ (g s - c) ^ 2) = fun s ↦ g s ^ 2 - (2 * c) * g s + c ^ 2 := by
      funext s; ring
    have hconst : IntegrableOn (fun _ : ℝ ↦ c ^ 2) (Set.Icc (0 : ℝ) t) :=
      integrableOn_const measure_Icc_lt_top.ne
    have hval : ∫ s in Set.Icc (0 : ℝ) t, (g s - c) ^ 2 =
        (∫ s in Set.Icc (0 : ℝ) t, g s ^ 2) - (2 * c) * (∫ s in Set.Icc (0 : ℝ) t, g s) +
          (t : ℝ) * c ^ 2 := by
      rw [hexp, integral_add (hg2.fun_sub (hg.const_mul (2 * c))) hconst,
        integral_sub hg2 (hg.const_mul (2 * c)), integral_const_mul,
        setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
        ENNReal.toReal_ofReal (NNReal.coe_nonneg t)]
    rw [hval] at hnn
    have hmul : (t : ℝ) * c = ∫ s in Set.Icc (0 : ℝ) t, g s := mul_div_cancel₀ _ htpos.ne'
    have hcalc : (t : ℝ) * ((∫ s in Set.Icc (0 : ℝ) t, g s ^ 2) -
        (2 * c) * (∫ s in Set.Icc (0 : ℝ) t, g s) + (t : ℝ) * c ^ 2) =
        (t : ℝ) * (∫ s in Set.Icc (0 : ℝ) t, g s ^ 2) -
          (∫ s in Set.Icc (0 : ℝ) t, g s) ^ 2 := by
      have hsq : ((t : ℝ) * c) ^ 2 = (∫ s in Set.Icc (0 : ℝ) t, g s) ^ 2 := by rw [hmul]
      nlinarith
    have hprod : 0 ≤ (t : ℝ) * ((∫ s in Set.Icc (0 : ℝ) t, g s ^ 2) -
        (2 * c) * (∫ s in Set.Icc (0 : ℝ) t, g s) + (t : ℝ) * c ^ 2) :=
      mul_nonneg htpos.le hnn
    linarith

private lemma itoQuadVar_eq_setIntegral_Icc {Ω : Type*} (f : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) :
    itoQuadVar f T ω = ∫ s in Set.Icc (0 : ℝ) T, (f s.toNNReal ω) ^ 2 := by
  rw [itoQuadVar_apply]
  refine Eq.trans (setIntegral_congr_set ?_)
    (setIntegral_Icc_real_eq_nnvolume_Iic (fun s ↦ (f s ω) ^ 2) T).symm
  rw [MeasureTheory.ae_eq_set]
  constructor
  · have hsub : Set.Ioc (0 : ℝ≥0) T \ Set.Iic T = ∅ := by
      ext s; simp only [Set.mem_sdiff, Set.mem_Ioc, Set.mem_Iic, Set.mem_empty_iff_false,
        iff_false, not_and, not_not]; exact fun h ↦ h.2
    simp [hsub]
  · have hsub : Set.Iic T \ Set.Ioc (0 : ℝ≥0) T ⊆ ({0} : Set ℝ≥0) := by
      intro s hs
      simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_Ioc, not_and] at hs
      by_contra h0
      exact hs.2 (pos_iff_ne_zero.mpr h0) hs.1
    exact measure_mono_null hsub (measure_singleton 0)

private lemma integrable_itoQuadVar_of_brownianIntegrable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W H : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : BrownianIntegrable ℱ P H) (T : ℝ≥0) :
    Integrable (itoQuadVar H T) P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hsq : Integrable (fun ω ↦ (hW.itoIntegral H T ω) ^ 2) P :=
    (hW.memLp_itoIntegral hc hH T).integrable_sq
  have hmart := (hW.martingale_sq_itoIntegral_sub_itoQuadVar hc hH).integrable T
  have heq : itoQuadVar H T = fun ω ↦
      (hW.itoIntegral H T ω) ^ 2 - ((hW.itoIntegral H T ω) ^ 2 - itoQuadVar H T ω) := by
    ext ω; ring
  rw [heq]; exact hsq.sub hmart

/-- Linear growth of `(b, σ)` at all states follows from Lipschitz continuity and boundedness at
the origin: taking `K = max C₀ (max C₁ C₂)` gives `‖b t x‖ ≤ K * (1 + ‖x‖)` and
`∑ i, ∑ j, (σ t x i j)^2 ≤ K^2 * (1 + ‖x‖)^2`. -/
theorem linearGrowth_of_lipschitz_at_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σ : EuclideanSpace ℝ ι → ι → κ → ℝ} {C₀ C₁ C₂ : ℝ}
    (hC₀ : 0 ≤ C₀) (_hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hb0 : ‖b 0‖ ≤ C₀) (hσ0 : ∑ i : ι, ∑ j : κ, (σ 0 i j) ^ 2 ≤ C₀ ^ 2)
    (hb_lip : ∀ x y, ‖b x - b y‖ ≤ C₁ * ‖x - y‖)
    (hσ_lip : ∀ x y, ∑ i : ι, ∑ j : κ, (σ x i j - σ y i j) ^ 2 ≤ C₂ ^ 2 * ‖x - y‖ ^ 2)
    (x : EuclideanSpace ℝ ι) :
    ‖b x‖ ≤ max C₀ (max C₁ C₂) * (1 + ‖x‖) ∧
      ∑ i : ι, ∑ j : κ, (σ x i j) ^ 2 ≤ (max C₀ (max C₁ C₂)) ^ 2 * (1 + ‖x‖) ^ 2 := by
  let K : ℝ := max C₀ (max C₁ C₂)
  have hK₀ : C₀ ≤ K := le_max_left _ _
  have hK₁ : C₁ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK₂ : C₂ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hb_bd : ‖b x‖ ≤ K * (1 + ‖x‖) := by
    have htri : ‖b x‖ ≤ ‖b 0‖ + ‖b x - b 0‖ := by
      simpa [sub_add_cancel] using norm_add_le (b 0) (b x - b 0)
    have h1 : ‖b x - b 0‖ ≤ C₁ * ‖x‖ := by simpa [sub_zero] using hb_lip x 0
    have hcx : C₁ * ‖x‖ ≤ K * ‖x‖ := mul_le_mul_of_nonneg_right hK₁ (norm_nonneg _)
    linarith [hK₀, hb0]
  have hσ_bd : ∑ i : ι, ∑ j : κ, (σ x i j) ^ 2 ≤ K ^ 2 * (1 + ‖x‖) ^ 2 := by
    let u : EuclideanSpace ℝ (ι × κ) := WithLp.toLp 2 fun p : ι × κ ↦ σ 0 p.1 p.2
    let v : EuclideanSpace ℝ (ι × κ) := WithLp.toLp 2 fun p : ι × κ ↦ σ x p.1 p.2 - σ 0 p.1 p.2
    let w : EuclideanSpace ℝ (ι × κ) := WithLp.toLp 2 fun p : ι × κ ↦ σ x p.1 p.2
    have hw : w = u + v := by ext ⟨i, j⟩; simp [w, u, v]
    have hu_sq : ‖u‖ ^ 2 ≤ C₀ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa [u, Fintype.sum_prod_type] using hσ0
    have hv_sq : ‖v‖ ^ 2 ≤ (C₂ * ‖x‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hlip := hσ_lip x 0
      rw [sub_zero] at hlip
      rw [mul_pow]
      simpa [v, Fintype.sum_prod_type, Real.norm_eq_abs, sq_abs] using hlip
    have hu_le : ‖u‖ ≤ C₀ := by nlinarith [norm_nonneg u, hC₀]
    have hv_le : ‖v‖ ≤ C₂ * ‖x‖ := by
      have hnn : 0 ≤ C₂ * ‖x‖ := mul_nonneg hC₂ (norm_nonneg x)
      nlinarith [norm_nonneg v]
    have hw_le : ‖w‖ ≤ K * (1 + ‖x‖) := by
      rw [hw]
      exact (norm_add_le u v).trans (by
        have h1 : C₂ * ‖x‖ ≤ K * ‖x‖ := mul_le_mul_of_nonneg_right hK₂ (norm_nonneg x)
        linarith)
    have hw_sq := pow_le_pow_left₀ (norm_nonneg w) hw_le 2
    rw [EuclideanSpace.norm_sq_eq, mul_pow] at hw_sq
    simpa [w, Fintype.sum_prod_type] using hw_sq
  exact ⟨hb_bd, hσ_bd⟩

end Helpers

/-! ### Multidimensional Doob `L²` Maximal Inequality -/

section MultidimDoob

/-- **Multidimensional Doob `L²` maximal inequality** for `indepMultiIto`:
`E[(sup_{t ≤ T} ‖V t‖)^2] ≤ 4 * ∑ i, ∑ j, E[∫₀^T H_{i,j}(s)^2 ds]`. -/
theorem integral_sq_sSup_norm_indepMultiIto_le
    {ι κ Ω : Type*} [Fintype ι] [Fintype κ] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {B : κ → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ j : κ, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {H : ι → κ → ℝ≥0 → Ω → ℝ} (hH : ∀ i j, BrownianIntegrable ℱ P (H i j)) (T : ℝ≥0) :
    MemLp (fun ω ↦ sSup ((fun t : ℝ≥0 ↦
        ‖WithLp.toLp 2 (fun i : ι ↦ indepMultiIto hB (H i) t ω)‖) '' Set.Iic T)) 2 P ∧
      ∫ ω, (sSup ((fun t : ℝ≥0 ↦
        ‖WithLp.toLp 2 (fun i : ι ↦ indepMultiIto hB (H i) t ω)‖) '' Set.Iic T)) ^ 2 ∂P ≤
        4 * ∑ i : ι, ∑ j : κ,
          ∫ ω, (∫ s in Set.Icc (0 : ℝ) T, (H i j s.toNNReal ω) ^ 2) ∂P := by
  have := hB.isProbabilityMeasure
  let V : ℝ≥0 → Ω → EuclideanSpace ℝ ι :=
    fun t ω ↦ WithLp.toLp 2 (fun i : ι ↦ indepMultiIto hB (H i) t ω)
  let R : Ω → ℝ := fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖V t ω‖) '' Set.Iic T)
  let S : ι → Ω → ℝ := fun i ω ↦
    sSup ((fun t : ℝ≥0 ↦ |indepMultiIto hB (H i) t ω|) '' Set.Icc (0 : ℝ≥0) T)
  have hS_mem (i : ι) : MemLp (S i) 2 P :=
    (hB.martingale_indepMultiIto hcB (hH i)).memLp_sSup_abs_Icc
      (hB.ae_continuous_indepMultiIto hcB (hH i)) T (hB.memLp_indepMultiIto hcB (hH i) T)
  have hS_int (i : ι) : Integrable (fun ω ↦ S i ω ^ 2) P := (hS_mem i).integrable_sq
  have hS_doob (i : ι) : ∫ ω, S i ω ^ 2 ∂P ≤ 4 * ∫ ω, multiItoQuadVar (H i) T ω ∂P := by
    have hdoob := (hB.martingale_indepMultiIto hcB (hH i)).integral_sq_sSup_abs_Icc_le
      (hB.ae_continuous_indepMultiIto hcB (hH i)) T (hB.memLp_indepMultiIto hcB (hH i) T)
    exact hdoob.trans_eq (by rw [hB.integral_sq_indepMultiIto hcB (hH i) T])
  have hV_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ V t ω) := by
    filter_upwards [ae_all_iff.mpr fun i ↦ hB.ae_continuous_indepMultiIto hcB (hH i)] with ω hω
    exact (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp (continuous_pi hω)
  have hR_aem : AEStronglyMeasurable R P := by
    have : Nonempty (Set.Iic T) := (Set.nonempty_Iic (a := T)).to_subtype
    obtain ⟨q, hq_dense⟩ := TopologicalSpace.exists_dense_seq (Set.Iic T)
    have hV_sm (t : ℝ≥0) : StronglyMeasurable (V t) :=
      (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp_stronglyMeasurable
        (measurable_pi_iff.mpr fun i ↦
          (((hB.martingale_indepMultiIto hcB (hH i)).stronglyAdapted t).mono
            (ℱ.le t)).measurable).stronglyMeasurable
    have hsup_meas : Measurable (fun ω ↦ ⨆ n : ℕ, ‖V (q n) ω‖) :=
      Measurable.iSup fun n ↦ (hV_sm (q n)).norm.measurable
    refine hsup_meas.aestronglyMeasurable.congr ?_
    filter_upwards [hV_cont] with ω hω
    have hbdd : BddAbove ((fun t : ℝ≥0 ↦ ‖V t ω‖) '' Set.Iic T) :=
      ((isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).of_isClosed_subset isClosed_Iic
        fun _ h ↦ ⟨bot_le, h⟩).image_of_continuousOn
        (continuous_norm.comp hω).continuousOn |>.bddAbove
    have hbdd_q : BddAbove (Set.range fun n : ℕ ↦ ‖V (q n) ω‖) :=
      hbdd.mono (by rintro _ ⟨n, rfl⟩; exact Set.mem_image_of_mem _ (q n).property)
    symm
    refine le_antisymm (csSup_le ((Set.nonempty_Iic (a := T)).image _) ?_)
      (ciSup_le fun n ↦ le_csSup hbdd (Set.mem_image_of_mem _ (q n).property))
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp (hq_dense ⟨t, ht⟩)
    have hlim : Tendsto (fun k ↦ ‖V (u k) ω‖) atTop (𝓝 ‖V t ω‖) :=
      ((continuous_norm.comp hω).tendsto t).comp
        ((continuous_subtypeVal.tendsto ⟨t, ht⟩).comp hu_lim)
    refine le_of_tendsto hlim (Eventually.of_forall fun k ↦ ?_)
    obtain ⟨n, hn⟩ := hu_mem k
    exact hn ▸ le_ciSup hbdd_q n
  have hpt_ae : ∀ᵐ ω ∂P, R ω ^ 2 ≤ ∑ i : ι, S i ω ^ 2 := by
    filter_upwards [hV_cont] with ω hω
    have hR_le : R ω ≤ Real.sqrt (∑ i : ι, S i ω ^ 2) := by
      refine csSup_le ((Set.nonempty_Iic (a := T)).image _) ?_
      rintro _ ⟨t, ht, rfl⟩
      have ht_Icc : t ∈ Set.Icc (0 : ℝ≥0) T := ⟨bot_le, ht⟩
      have hsq : ‖V t ω‖ ^ 2 ≤ ∑ i : ι, S i ω ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hci : Continuous (fun s ↦ |indepMultiIto hB (H i) s ω|) :=
          continuous_abs.comp ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).comp hω)
        have hbdd_i : BddAbove ((fun s : ℝ≥0 ↦ |indepMultiIto hB (H i) s ω|) ''
            Set.Icc (0 : ℝ≥0) T) :=
          (isCompact_Icc.image_of_continuousOn hci.continuousOn).bddAbove
        have hle_i : |indepMultiIto hB (H i) t ω| ≤ S i ω :=
          le_csSup hbdd_i (Set.mem_image_of_mem _ ht_Icc)
        simpa [V, Real.norm_eq_abs, sq_abs] using
          pow_le_pow_left₀ (abs_nonneg _) hle_i 2
      exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hsq)
    have hR_nn : 0 ≤ R ω := sSup_norm_image_Iic_nonneg (T := T) (fun t ↦ V t ω)
    exact (pow_le_pow_left₀ hR_nn hR_le 2).trans_eq
      (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hsum_int : Integrable (fun ω ↦ ∑ i : ι, S i ω ^ 2) P :=
    integrable_finsetSum Finset.univ fun i _ ↦ hS_int i
  have hR2_int : Integrable (fun ω ↦ R ω ^ 2) P :=
    hsum_int.mono' (hR_aem.pow 2) (hpt_ae.mono fun ω hω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hω)
  have hR_mem : MemLp R 2 P :=
    (memLp_two_iff_integrable_sq_norm hR_aem).mpr
      (hR2_int.congr (.of_forall fun ω ↦ by
        dsimp only
        rw [Real.norm_of_nonneg (sSup_norm_image_Iic_nonneg (T := T) (fun t ↦ V t ω))]))
  have hquad_eq (i : ι) :
      ∫ ω, multiItoQuadVar (H i) T ω ∂P =
        ∑ j : κ, ∫ ω, (∫ s in Set.Icc (0 : ℝ) T, (H i j s.toNNReal ω) ^ 2) ∂P := by
    have hmi (j : κ) :
        Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) T, (H i j s.toNNReal ω) ^ 2) P :=
      (integrable_itoQuadVar_of_brownianIntegrable (hB.coord_isFilteredPreBrownianReal j)
        (hcB j) (hH i j) T).congr (.of_forall fun ω ↦ itoQuadVar_eq_setIntegral_Icc _ T ω)
    simp_rw [multiItoQuadVar_apply, itoQuadVar_eq_setIntegral_Icc]
    exact integral_finsetSum Finset.univ fun j _ ↦ hmi j
  refine ⟨hR_mem, ?_⟩
  calc ∫ ω, R ω ^ 2 ∂P
      ≤ ∫ ω, ∑ i : ι, S i ω ^ 2 ∂P := integral_mono_ae hR2_int hsum_int hpt_ae
    _ = ∑ i : ι, ∫ ω, S i ω ^ 2 ∂P := integral_finsetSum Finset.univ fun i _ ↦ hS_int i
    _ ≤ ∑ i : ι, 4 * ∫ ω, multiItoQuadVar (H i) T ω ∂P := Finset.sum_le_sum fun i _ ↦ hS_doob i
    _ = 4 * ∑ i : ι, ∑ j : κ,
          ∫ ω, (∫ s in Set.Icc (0 : ℝ) T, (H i j s.toNNReal ω) ^ 2) ∂P := by
        rw [← Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ hquad_eq i

end MultidimDoob

/-! ### Shared Grönwall Engine and Pathwise Uniqueness / Stability / Moment Bounds -/

section UniquenessAndStability

/-- Reusable Grönwall `L²` supremum moment estimate for Itô integral inequalities on `[0, T]`. -/
theorem integral_sq_sSup_le_of_ito_bound
    {ι κ Ω : Type*} [Fintype ι] [Fintype κ] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : κ → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ j : κ, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω)) {T : ℝ≥0}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι} (hX : HasContinuousSupMoment ℱ P T 2 X)
    {H : ι → κ → ℝ≥0 → Ω → ℝ} (hH : ∀ i j, BrownianIntegrable ℱ P (H i j))
    {η : Ω → ℝ} (hη : MemLp η 2 P) (hη_nn : ∀ᵐ ω ∂P, 0 ≤ η ω)
    {a₀ c₁ c₂ c₃ : ℝ} (ha₀ : 0 ≤ a₀) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hbound : ∀ᵐ ω ∂P, ∀ t ≤ T,
      ‖X t ω‖ ≤ η ω + (∫ s in Set.Icc (0 : ℝ) t, a₀ + c₁ * ‖X s.toNNReal ω‖) +
        ‖WithLp.toLp 2 (fun i : ι ↦ indepMultiIto hB (H i) t ω)‖)
    (hH_bd : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, 0 < s → s ≤ T →
      ∑ i : ι, ∑ j : κ, (H i j s ω) ^ 2 ≤ c₂ + c₃ * ‖X s ω‖ ^ 2) :
    ∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Set.Iic T)) ^ 2 ∂P ≤
      (3 * ∫ ω, η ω ^ 2 ∂P + 6 * a₀ ^ 2 * (T : ℝ) ^ 2 + 12 * c₂ * (T : ℝ)) *
        Real.exp ((6 * c₁ ^ 2 * (T : ℝ) + 12 * c₃) * (T : ℝ)) := by
  have := hB.isProbabilityMeasure
  let V : ℝ≥0 → Ω → EuclideanSpace ℝ ι :=
    fun t ω ↦ WithLp.toLp 2 (fun i : ι ↦ indepMultiIto hB (H i) t ω)
  let φ : ℝ → ℝ := fun r ↦ ∫ ω, (sSup ((fun s : ℝ≥0 ↦ ‖X s ω‖) '' Set.Iic r.toNNReal)) ^ 2 ∂P
  let S_T : Ω → ℝ := fun ω ↦ sSup ((fun s : ℝ≥0 ↦ ‖X s ω‖) '' Set.Iic T)
  have hST_int : Integrable (fun ω ↦ S_T ω ^ 2) P := hX.memLp_sSup_norm.integrable_sq
  have hS_int {r : ℝ≥0} (hr : r ≤ T) :
      Integrable (fun ω ↦ (sSup ((fun s : ℝ≥0 ↦ ‖X s ω‖) '' Set.Iic r)) ^ 2) P := by
    have hr_sub : HasContinuousSupMoment ℱ P r 2 X := by
      refine ⟨fun s hs ↦ hX.stronglyAdapted (hs.trans hr),
        fun ω ↦ (hX.continuousOn_path ω).mono (Set.Iic_subset_Iic.mpr hr), ?_⟩
      have hm := measurable_sSup_norm_image_Iic (T := r)
        (fun s hs ↦ (hX.stronglyAdapted (hs.trans hr)).mono (ℱ.le s))
        (fun ω ↦ (hX.continuousOn_path ω).mono (Set.Iic_subset_Iic.mpr hr))
      refine hX.memLp_sSup_norm.mono hm.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sSup_norm_image_Iic_nonneg (T := r) (fun s ↦ X s ω)),
        Real.norm_of_nonneg (sSup_norm_image_Iic_nonneg (T := T) (fun s ↦ X s ω))]
      refine csSup_le ((Set.nonempty_Iic (a := r)).image _) ?_
      rintro _ ⟨s, hs, rfl⟩
      exact norm_le_sSup_image_Iic_of_le (hs.trans hr) (hX.continuousOn_path ω)
    exact hr_sub.memLp_sSup_norm.integrable_sq
  have hφ_mono : MonotoneOn φ (Set.Icc (0 : ℝ) T) := by
    intro r₁ hr₁ r₂ hr₂ hr12
    have hnn12 : r₁.toNNReal ≤ r₂.toNNReal := Real.toNNReal_le_toNNReal hr12
    have hr2T : r₂.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hr₂.2
    refine integral_mono (hS_int (hnn12.trans hr2T)) (hS_int hr2T) fun ω ↦ ?_
    have hle : sSup ((fun s : ℝ≥0 ↦ ‖X s ω‖) '' Set.Iic r₁.toNNReal) ≤
        sSup ((fun s : ℝ≥0 ↦ ‖X s ω‖) '' Set.Iic r₂.toNNReal) := by
      refine csSup_le ((Set.nonempty_Iic (a := r₁.toNNReal)).image _) ?_
      rintro _ ⟨s, hs, rfl⟩
      exact norm_le_sSup_image_Iic_of_le (hs.trans hnn12)
        ((hX.continuousOn_path ω).mono (Set.Iic_subset_Iic.mpr hr2T))
    exact pow_le_pow_left₀ (sSup_norm_image_Iic_nonneg (T := r₁.toNNReal) (fun s ↦ X s ω)) hle 2
  have hφ_int : IntervalIntegrable φ volume 0 (T : ℝ) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le T.coe_nonneg).mpr
      (hφ_mono.integrableOn_isCompact isCompact_Icc)
  have hV_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ V t ω) := by
    filter_upwards [ae_all_iff.mpr fun i ↦ hB.ae_continuous_indepMultiIto hcB (hH i)] with ω hω
    exact (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp (continuous_pi hω)
  have hgron : ∀ t ∈ Set.Icc (0 : ℝ) T,
      φ t ≤ (3 * ∫ ω, η ω ^ 2 ∂P + 6 * a₀ ^ 2 * (T : ℝ) ^ 2 + 12 * c₂ * (T : ℝ)) +
        (6 * c₁ ^ 2 * (T : ℝ) + 12 * c₃) * ∫ s in (0 : ℝ)..t, φ s := by
    intro t ht
    let u : ℝ≥0 := t.toNNReal
    have hu_coe : (u : ℝ) = t := Real.coe_toNNReal t ht.1
    have huT : u ≤ T := Real.toNNReal_le_iff_le_coe.mpr ht.2
    have hXu : HasContinuousSupMoment ℱ P u 2 X :=
      ⟨fun s hs ↦ hX.stronglyAdapted (hs.trans huT),
        fun ω ↦ (hX.continuousOn_path ω).mono (Set.Iic_subset_Iic.mpr huT),
        (memLp_two_iff_integrable_sq_norm
          (measurable_sSup_norm_image_Iic (T := u)
            (fun s hs ↦ (hX.stronglyAdapted (hs.trans huT)).mono (ℱ.le s))
            (fun ω ↦ (hX.continuousOn_path ω).mono (Set.Iic_subset_Iic.mpr huT))
          ).aestronglyMeasurable).mpr (by
          simpa only [Real.norm_of_nonneg (sSup_norm_image_Iic_nonneg (T := u) (fun s ↦ X s _))]
            using hS_int huT)⟩
    have hdoob := integral_sq_sSup_norm_indepMultiIto_le hB hcB hH u
    let S_V : Ω → ℝ := fun ω ↦ sSup ((fun r : ℝ≥0 ↦ ‖V r ω‖) '' Set.Iic u)
    let D : Ω → ℝ := fun ω ↦ ∫ s in Set.Icc (0 : ℝ) u, a₀ + c₁ * ‖X s.toNNReal ω‖
    have hX_cont_Icc (ω : Ω) : ContinuousOn (fun s : ℝ ↦ ‖X s.toNNReal ω‖) (Set.Icc (0 : ℝ) u) :=
      (continuous_norm.comp_continuousOn (hXu.continuousOn_path ω)).comp
        continuous_real_toNNReal.continuousOn fun s hs ↦ Real.toNNReal_le_iff_le_coe.mpr hs.2
    have hD_int_w (ω : Ω) :
        IntegrableOn (fun s : ℝ ↦ a₀ + c₁ * ‖X s.toNNReal ω‖) (Set.Icc (0 : ℝ) u) :=
      (continuousOn_const.add (continuousOn_const.mul (hX_cont_Icc ω))).integrableOn_Icc
    have hD2_int_w (ω : Ω) :
        IntegrableOn (fun s : ℝ ↦ (a₀ + c₁ * ‖X s.toNNReal ω‖) ^ 2) (Set.Icc (0 : ℝ) u) :=
      ((hX_cont_Icc ω).const_mul c₁ |>.const_add a₀ |>.pow 2).integrableOn_Icc
    have hD_le (ω : Ω) :
        D ω ^ 2 ≤ 2 * a₀ ^ 2 * (T : ℝ) ^ 2 +
          2 * c₁ ^ 2 * (T : ℝ) * ∫ s in Set.Icc (0 : ℝ) u, ‖X s.toNNReal ω‖ ^ 2 := by
      have hcs := sq_setIntegral_Icc_le_mul (hD_int_w ω) (hD2_int_w ω)
      have hpt : (∫ s in Set.Icc (0 : ℝ) u, (a₀ + c₁ * ‖X s.toNNReal ω‖) ^ 2) ≤
          ∫ s in Set.Icc (0 : ℝ) u, (2 * a₀ ^ 2 + 2 * c₁ ^ 2 * ‖X s.toNNReal ω‖ ^ 2) := by
        refine setIntegral_mono_on (hD2_int_w ω)
          (((continuousOn_const.add
            (continuousOn_const.mul ((hX_cont_Icc ω).pow 2)))).integrableOn_Icc)
          measurableSet_Icc fun s _ ↦ ?_
        have hsq := sq_nonneg (a₀ - c₁ * ‖X s.toNNReal ω‖)
        have hmp := mul_pow c₁ ‖X s.toNNReal ω‖ 2
        linarith only [hsq, hmp]
      have hsplit : (∫ s in Set.Icc (0 : ℝ) u, (2 * a₀ ^ 2 + 2 * c₁ ^ 2 * ‖X s.toNNReal ω‖ ^ 2)) =
          2 * a₀ ^ 2 * (u : ℝ) +
            2 * c₁ ^ 2 * ∫ s in Set.Icc (0 : ℝ) u, ‖X s.toNNReal ω‖ ^ 2 := by
        have h1 : IntegrableOn (fun _ : ℝ ↦ 2 * a₀ ^ 2) (Set.Icc (0 : ℝ) u) :=
          integrableOn_const measure_Icc_lt_top.ne
        have h2 : IntegrableOn (fun s : ℝ ↦ 2 * c₁ ^ 2 * ‖X s.toNNReal ω‖ ^ 2)
            (Set.Icc (0 : ℝ) u) := ((hX_cont_Icc ω).pow 2).const_mul _ |>.integrableOn_Icc
        rw [integral_add h1 h2, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
          sub_zero, ENNReal.toReal_ofReal u.coe_nonneg, integral_const_mul]
        ring
      have hu_le_T : (u : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr huT
      have hsq_nn : 0 ≤ ∫ s in Set.Icc (0 : ℝ) u, ‖X s.toNNReal ω‖ ^ 2 :=
        setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
      have hu2 : (u : ℝ) ^ 2 ≤ (T : ℝ) ^ 2 := pow_le_pow_left₀ u.coe_nonneg hu_le_T 2
      have h3 := hcs.trans (mul_le_mul_of_nonneg_left (hpt.trans_eq hsplit) u.coe_nonneg)
      have h4 : (u : ℝ) * ∫ s in Set.Icc (0 : ℝ) u, ‖X s.toNNReal ω‖ ^ 2 ≤
          (T : ℝ) * ∫ s in Set.Icc (0 : ℝ) u, ‖X s.toNNReal ω‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hu_le_T hsq_nn
      have h5 : (u : ℝ) * (2 * a₀ ^ 2 * (u : ℝ) +
          2 * c₁ ^ 2 * ∫ s in Set.Icc (0 : ℝ) u, ‖X s.toNNReal ω‖ ^ 2) =
          2 * a₀ ^ 2 * (u : ℝ) ^ 2 +
            2 * c₁ ^ 2 * ((u : ℝ) * ∫ s in Set.Icc (0 : ℝ) u, ‖X s.toNNReal ω‖ ^ 2) := by ring
      have h6 : 2 * a₀ ^ 2 * (u : ℝ) ^ 2 ≤ 2 * a₀ ^ 2 * (T : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hu2 (by positivity)
      have h7 : 2 * c₁ ^ 2 * ((u : ℝ) * ∫ s in Set.Icc (0 : ℝ) u, ‖X s.toNNReal ω‖ ^ 2) ≤
          2 * c₁ ^ 2 * ((T : ℝ) * ∫ s in Set.Icc (0 : ℝ) u, ‖X s.toNNReal ω‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
      linarith only [h3, h5, h6, h7]
    have hpt_sup : ∀ᵐ ω ∂P,
        (sSup ((fun r : ℝ≥0 ↦ ‖X r ω‖) '' Set.Iic u)) ^ 2 ≤
          3 * η ω ^ 2 + 3 * D ω ^ 2 + 3 * S_V ω ^ 2 := by
      filter_upwards [hbound, hη_nn, hV_cont] with ω hω hηω hVc
      have hS_le : sSup ((fun r : ℝ≥0 ↦ ‖X r ω‖) '' Set.Iic u) ≤ η ω + D ω + S_V ω := by
        refine csSup_le ((Set.nonempty_Iic (a := u)).image _) ?_
        rintro _ ⟨r, hr, rfl⟩
        have h1 := hω r (hr.trans huT)
        have hD_mono : (∫ s in Set.Icc (0 : ℝ) r, a₀ + c₁ * ‖X s.toNNReal ω‖) ≤ D ω :=
          setIntegral_mono_set (hD_int_w ω) (.of_forall fun s ↦ by positivity)
            (Eventually.of_forall (Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hr)))
        have hbdd_V : BddAbove ((fun q : ℝ≥0 ↦ ‖V q ω‖) '' Set.Iic u) :=
          ((isCompact_Icc (a := (0 : ℝ≥0)) (b := u)).of_isClosed_subset isClosed_Iic
            fun _ h ↦ ⟨bot_le, h⟩).image_of_continuousOn
            (continuous_norm.comp hVc).continuousOn |>.bddAbove
        have hV_le : ‖V r ω‖ ≤ S_V ω := le_csSup hbdd_V (Set.mem_image_of_mem _ hr)
        linarith only [h1, hD_mono, hV_le]
      have hnn1 : 0 ≤ sSup ((fun r : ℝ≥0 ↦ ‖X r ω‖) '' Set.Iic u) :=
        sSup_norm_image_Iic_nonneg (T := u) (fun r ↦ X r ω)
      have hsq1 := pow_le_pow_left₀ hnn1 hS_le 2
      have hsq2 : (η ω + D ω + S_V ω) ^ 2 ≤ 3 * η ω ^ 2 + 3 * D ω ^ 2 + 3 * S_V ω ^ 2 := by
        have h1 := sq_nonneg (η ω - D ω)
        have h2 := sq_nonneg (D ω - S_V ω)
        have h3 := sq_nonneg (η ω - S_V ω)
        linarith only [h1, h2, h3]
      exact hsq1.trans hsq2
    have hX2_swap := integral_setIntegral_norm_sq_swap_of_hasContinuousSupMoment huT hX
    have hX2_int_omega : Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) u, ‖X s.toNNReal ω‖ ^ 2) P := by
      let μu := volume.restrict (Set.Icc (0 : ℝ) u)
      have : IsFiniteMeasure μu := ⟨by simp [μu, Real.volume_Icc]⟩
      let g : Ω × ℝ → ℝ :=
        fun q ↦ ‖(Set.Icc (0 : ℝ) T).indicator (fun s ↦ X s.toNNReal q.1) q.2‖ ^ 2
      have hg_sm : StronglyMeasurable g :=
        (((hX.isStronglyProgressiveOn.stronglyMeasurable_indicator_Icc).comp_measurable
          measurable_swap).norm).pow 2
      have hg_int : Integrable g (P.prod μu) := by
        refine Integrable.mono' (hST_int.mul_prod (integrable_const (1 : ℝ) (μ := μu)))
          hg_sm.aestronglyMeasurable (.of_forall fun q ↦ ?_)
        dsimp only [g]
        rw [Real.norm_of_nonneg (sq_nonneg _), mul_one]
        by_cases hs : q.2 ∈ Set.Icc (0 : ℝ) T
        · rw [Set.indicator_of_mem hs]
          exact pow_le_pow_left₀ (norm_nonneg _)
            (norm_le_sSup_image_Iic_of_le (Real.toNNReal_le_iff_le_coe.mpr hs.2)
              (hX.continuousOn_path q.1)) 2
        · rw [Set.indicator_of_notMem hs, norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _
      refine hg_int.integral_prod_left.congr (.of_forall fun ω ↦ setIntegral_congr_fun
        measurableSet_Icc fun s hs ↦ ?_)
      have hsT : s ∈ Set.Icc (0 : ℝ) T := Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr huT) hs
      simp [g, Set.indicator_of_mem hsT]
    have hD_aem : AEStronglyMeasurable D P := by
      let μu := volume.restrict (Set.Icc (0 : ℝ) u)
      have : IsFiniteMeasure μu := ⟨by simp [μu, Real.volume_Icc]⟩
      let g : Ω × ℝ → ℝ :=
        fun q ↦ a₀ + c₁ * ‖(Set.Icc (0 : ℝ) T).indicator (fun s ↦ X s.toNNReal q.1) q.2‖
      have hg_sm : StronglyMeasurable g :=
        stronglyMeasurable_const.add (stronglyMeasurable_const.mul
          (((hX.isStronglyProgressiveOn.stronglyMeasurable_indicator_Icc).comp_measurable
            measurable_swap).norm))
      have hS_int1 : Integrable (fun ω ↦ a₀ + c₁ * S_T ω) P :=
        (integrable_const a₀).add (hX.memLp_sSup_norm.integrable one_le_two |>.const_mul c₁)
      have hg_int : Integrable g (P.prod μu) := by
        refine Integrable.mono' (hS_int1.mul_prod (integrable_const (1 : ℝ) (μ := μu)))
          hg_sm.aestronglyMeasurable (.of_forall fun q ↦ ?_)
        dsimp only [g]
        have hS_nn : 0 ≤ S_T q.1 := sSup_norm_image_Iic_nonneg (T := T) (fun s ↦ X s q.1)
        rw [Real.norm_of_nonneg (by positivity), mul_one]
        by_cases hs : q.2 ∈ Set.Icc (0 : ℝ) T
        · rw [Set.indicator_of_mem hs]
          have hle := mul_le_mul_of_nonneg_left
            (norm_le_sSup_image_Iic_of_le (Real.toNNReal_le_iff_le_coe.mpr hs.2)
              (hX.continuousOn_path q.1)) hc₁
          linarith
        · rw [Set.indicator_of_notMem hs, norm_zero, mul_zero, add_zero]
          linarith [mul_nonneg hc₁ hS_nn]
      refine hg_int.integral_prod_left.aestronglyMeasurable.congr (.of_forall fun ω ↦
        setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_)
      have hsT : s ∈ Set.Icc (0 : ℝ) T := Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr huT) hs
      simp [g, Set.indicator_of_mem hsT]
    have hD2_int : Integrable (fun ω ↦ D ω ^ 2) P := by
      have hbd := (integrable_const (2 * a₀ ^ 2 * (T : ℝ) ^ 2)).add
        (hX2_int_omega.const_mul (2 * c₁ ^ 2 * (T : ℝ)))
      refine hbd.mono' (hD_aem.pow 2) (.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hD_le ω
    have hSV2_int : Integrable (fun ω ↦ S_V ω ^ 2) P := hdoob.1.integrable_sq
    have hsum_rhs_int : Integrable (fun ω ↦ 3 * η ω ^ 2 + 3 * D ω ^ 2 + 3 * S_V ω ^ 2) P :=
      ((hη.integrable_sq.const_mul 3).add (hD2_int.const_mul 3)).add (hSV2_int.const_mul 3)
    have hX2_int_bd :
        ∫ s in Set.Icc (0 : ℝ) u, (∫ ω, ‖X s.toNNReal ω‖ ^ 2 ∂P) ≤ ∫ s in (0 : ℝ)..t, φ s := by
      rw [← hu_coe, intervalIntegral.integral_of_le u.coe_nonneg, integral_Icc_eq_integral_Ioc]
      refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc fun s hs ↦ ?_
      · exact (((continuousOn_integral_norm_sq_of_hasContinuousSupMoment hX).mono
          (Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr huT))).integrableOn_Icc).mono_set
          Set.Ioc_subset_Icc_self
      · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp hφ_int).mono_set
          (Set.Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr huT))
      · have hsT : s.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.mpr hs.2).trans huT
        refine integral_mono ((hX.memLp_eval hsT).norm.integrable_sq) (hS_int hsT) fun ω ↦ ?_
        exact pow_le_pow_left₀ (norm_nonneg _)
          (norm_le_sSup_image_Iic_of_le le_rfl
            ((hX.continuousOn_path ω).mono (Set.Iic_subset_Iic.mpr hsT))) 2
    have hH_int_bd :
        4 * ∑ i : ι, ∑ j : κ, ∫ ω, (∫ s in Set.Icc (0 : ℝ) u, (H i j s.toNNReal ω) ^ 2) ∂P ≤
          4 * c₂ * (T : ℝ) + 4 * c₃ * ∫ s in (0 : ℝ)..t, φ s := by
      have hmi (i : ι) (j : κ) :
          Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) u, (H i j s.toNNReal ω) ^ 2) P :=
        (integrable_itoQuadVar_of_brownianIntegrable (hB.coord_isFilteredPreBrownianReal j)
          (hcB j) (hH i j) u).congr (.of_forall fun ω ↦ itoQuadVar_eq_setIntegral_Icc _ u ω)
      have hsum_int_o :
          Integrable (fun ω ↦ ∑ i : ι, ∑ j : κ,
            ∫ s in Set.Icc (0 : ℝ) u, (H i j s.toNNReal ω) ^ 2) P :=
        integrable_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦ hmi i j
      have hbound_int_o :
          Integrable (fun ω ↦
            c₂ * (T : ℝ) + c₃ * ∫ s in Set.Icc (0 : ℝ) u, ‖X s.toNNReal ω‖ ^ 2) P :=
        (integrable_const _).add (hX2_int_omega.const_mul _)
      have hae_H : ∀ᵐ ω ∂P,
          ∑ i : ι, ∑ j : κ, ∫ s in Set.Icc (0 : ℝ) u, (H i j s.toNNReal ω) ^ 2 ≤
            c₂ * (T : ℝ) + c₃ * ∫ s in Set.Icc (0 : ℝ) u, ‖X s.toNNReal ω‖ ^ 2 := by
        have hmem_ae (i : ι) (j : κ) : ∀ᵐ ω ∂P,
            IntegrableOn (fun s : ℝ ↦ (H i j s.toNNReal ω) ^ 2) (Set.Icc (0 : ℝ) u) := by
          filter_upwards [(hH i j).locallyBrownianIntegrable.ae_memLp] with ω hω
          have hm := (hω u).integrable_sq
          rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← nnvolume_def] at hm
          have hmem_Iic : IntegrableOn (fun s : ℝ≥0 ↦ (H i j s ω) ^ 2) (Set.Iic u) nnvolume := by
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
            (fun s : ℝ≥0 ↦ (H i j s ω) ^ 2) u).mpr hmem_Iic
        filter_upwards [hH_bd, ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hmem_ae i j]
          with ω hHω hmemω
        have hsum_sw :
            ∑ i : ι, ∑ j : κ, ∫ s in Set.Icc (0 : ℝ) u, (H i j s.toNNReal ω) ^ 2 =
              ∫ s in Set.Icc (0 : ℝ) u, ∑ i : ι, ∑ j : κ, (H i j s.toNNReal ω) ^ 2 := by
          simp_rw [← integral_finsetSum Finset.univ fun j _ ↦ hmemω _ j]
          exact (integral_finsetSum Finset.univ fun i _ ↦
            integrable_finsetSum Finset.univ fun j _ ↦ hmemω i j).symm
        rw [hsum_sw]
        have hpt_s : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) u)),
            ∑ i : ι, ∑ j : κ, (H i j s.toNNReal ω) ^ 2 ≤ c₂ + c₃ * ‖X s.toNNReal ω‖ ^ 2 := by
          have h0_null : (volume.restrict (Set.Icc (0 : ℝ) u)) ({0} : Set ℝ) = 0 := by
            rw [Measure.restrict_apply (measurableSet_singleton 0)]; simp
          filter_upwards [ae_restrict_mem measurableSet_Icc, compl_mem_ae_iff.mpr h0_null]
            with s hs hne
          have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hne)
          exact hHω s.toNNReal (Real.toNNReal_pos.mpr hs_pos)
            ((Real.toNNReal_le_iff_le_coe.mpr hs.2).trans huT)
        have hcr : ContinuousOn (fun s : ℝ ↦ c₃ * ‖X s.toNNReal ω‖ ^ 2) (Set.Icc (0 : ℝ) u) :=
          continuousOn_const.mul ((hX_cont_Icc ω).pow 2)
        have hint_rhs :
            IntegrableOn (fun s : ℝ ↦ c₂ + c₃ * ‖X s.toNNReal ω‖ ^ 2) (Set.Icc (0 : ℝ) u) :=
          (integrableOn_const measure_Icc_lt_top.ne).add hcr.integrableOn_Icc
        have hle_int := setIntegral_mono_ae_restrict
          (integrable_finsetSum Finset.univ fun i _ ↦
            integrable_finsetSum Finset.univ fun j _ ↦ hmemω i j)
          hint_rhs hpt_s
        have hval_rhs :
            ∫ s in Set.Icc (0 : ℝ) u, (c₂ + c₃ * ‖X s.toNNReal ω‖ ^ 2) =
              c₂ * (u : ℝ) + c₃ * ∫ s in Set.Icc (0 : ℝ) u, ‖X s.toNNReal ω‖ ^ 2 := by
          rw [integral_add (f := fun _ : ℝ ↦ c₂) (g := fun s : ℝ ↦ c₃ * ‖X s.toNNReal ω‖ ^ 2)
            (integrableOn_const measure_Icc_lt_top.ne) hcr.integrableOn_Icc,
            setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
            ENNReal.toReal_ofReal u.coe_nonneg, integral_const_mul]
          ring
        refine hle_int.trans (hval_rhs.le.trans ?_)
        linarith only [mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr huT) hc₂]
      have h1 :
          ∑ i : ι, ∑ j : κ, ∫ ω, (∫ s in Set.Icc (0 : ℝ) u, (H i j s.toNNReal ω) ^ 2) ∂P =
            ∫ ω, (∑ i : ι, ∑ j : κ, ∫ s in Set.Icc (0 : ℝ) u, (H i j s.toNNReal ω) ^ 2) ∂P := by
        simp_rw [← integral_finsetSum Finset.univ fun j _ ↦ hmi _ j]
        exact (integral_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦ hmi i j).symm
      rw [h1]
      have h2 := integral_mono_ae hsum_int_o hbound_int_o hae_H
      have h3 : ∫ ω, (c₂ * (T : ℝ) + c₃ * ∫ s in Set.Icc (0 : ℝ) u, ‖X s.toNNReal ω‖ ^ 2) ∂P =
          c₂ * (T : ℝ) + c₃ * ∫ s in Set.Icc (0 : ℝ) u, (∫ ω, ‖X s.toNNReal ω‖ ^ 2 ∂P) := by
        rw [integral_add (f := fun _ ↦ c₂ * (T : ℝ))
          (g := fun ω ↦ c₃ * ∫ s in Set.Icc (0 : ℝ) u, ‖X s.toNNReal ω‖ ^ 2)
          (integrable_const _) (hX2_int_omega.const_mul _),
          integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul,
          integral_const_mul, hX2_swap]
      have hmul := mul_le_mul_of_nonneg_left hX2_int_bd hc₃
      linarith only [h2, h3, hmul]
    have hD_int_bd :
        ∫ ω, D ω ^ 2 ∂P ≤
          2 * a₀ ^ 2 * (T : ℝ) ^ 2 + 2 * c₁ ^ 2 * (T : ℝ) * ∫ s in (0 : ℝ)..t, φ s := by
      have hbd_int :
          Integrable (fun ω ↦ 2 * a₀ ^ 2 * (T : ℝ) ^ 2 +
            2 * c₁ ^ 2 * (T : ℝ) * ∫ s in Set.Icc (0 : ℝ) u, ‖X s.toNNReal ω‖ ^ 2) P :=
        (integrable_const _).add (hX2_int_omega.const_mul _)
      have h1 := integral_mono hD2_int hbd_int hD_le
      have h2 : ∫ ω, (2 * a₀ ^ 2 * (T : ℝ) ^ 2 +
          2 * c₁ ^ 2 * (T : ℝ) * ∫ s in Set.Icc (0 : ℝ) u, ‖X s.toNNReal ω‖ ^ 2) ∂P =
          2 * a₀ ^ 2 * (T : ℝ) ^ 2 +
            2 * c₁ ^ 2 * (T : ℝ) * ∫ s in Set.Icc (0 : ℝ) u, (∫ ω, ‖X s.toNNReal ω‖ ^ 2 ∂P) := by
        rw [integral_add (f := fun _ ↦ 2 * a₀ ^ 2 * (T : ℝ) ^ 2)
          (g := fun ω ↦ 2 * c₁ ^ 2 * (T : ℝ) * ∫ s in Set.Icc (0 : ℝ) u, ‖X s.toNNReal ω‖ ^ 2)
          (integrable_const _) (hX2_int_omega.const_mul _),
          integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul,
          integral_const_mul, hX2_swap]
      have hmul := mul_le_mul_of_nonneg_left hX2_int_bd (by positivity : 0 ≤ 2 * c₁ ^ 2 * (T : ℝ))
      linarith only [h1, h2, hmul]
    have hmain := integral_mono_ae (hS_int huT) hsum_rhs_int hpt_sup
    have hrhs_eq :
        ∫ ω, (3 * η ω ^ 2 + 3 * D ω ^ 2 + 3 * S_V ω ^ 2) ∂P =
          3 * ∫ ω, η ω ^ 2 ∂P + 3 * ∫ ω, D ω ^ 2 ∂P + 3 * ∫ ω, S_V ω ^ 2 ∂P := by
      rw [integral_add (f := fun ω ↦ 3 * η ω ^ 2 + 3 * D ω ^ 2) (g := fun ω ↦ 3 * S_V ω ^ 2)
        ((hη.integrable_sq.const_mul 3).add (hD2_int.const_mul 3)) (hSV2_int.const_mul 3),
        integral_add (f := fun ω ↦ 3 * η ω ^ 2) (g := fun ω ↦ 3 * D ω ^ 2)
        (hη.integrable_sq.const_mul 3) (hD2_int.const_mul 3),
        integral_const_mul, integral_const_mul, integral_const_mul]
    have hSV_le : ∫ ω, S_V ω ^ 2 ∂P ≤ 4 * c₂ * (T : ℝ) + 4 * c₃ * ∫ s in (0 : ℝ)..t, φ s :=
      hdoob.2.trans hH_int_bd
    have hφ_eq : φ t = ∫ ω, (sSup ((fun r : ℝ≥0 ↦ ‖X r ω‖) '' Set.Iic u)) ^ 2 ∂P := rfl
    rw [hφ_eq]
    linarith only [hmain, hrhs_eq, hD_int_bd, hSV_le]
  have hB_nn : 0 ≤ 6 * c₁ ^ 2 * (T : ℝ) + 12 * c₃ := by positivity
  have hgron_T := PaperLib.ProbabilityTheory.le_mul_exp_of_integrable_integral_gronwall
    hφ_int hB_nn hgron (T : ℝ) ⟨T.coe_nonneg, le_rfl⟩
  simpa [φ, Real.toNNReal_coe] using hgron_T

/-- Pointwise bound on a continuous nonnegative process prior to hitting `(Metric.ball 0 r)ᶜ`. -/
theorem hittingAfter_ball_norm_le {Ω : Type*} {Z : ℝ≥0 → Ω → ℝ} {ω : Ω} {r : ℝ}
    (hZ_cont : Continuous (fun t ↦ Z t ω)) (hZ_nn : ∀ t, 0 ≤ Z t ω)
    {u : ℝ≥0} (hu : (u : WithTop ℝ≥0) ≤ Function.hittingAfter (Z · ω) (Metric.ball (0 : ℝ) r)ᶜ 0)
    (hpos : (0 : WithTop ℝ≥0) < Function.hittingAfter (Z · ω) (Metric.ball (0 : ℝ) r)ᶜ 0) :
    Z u ω ≤ r := by
  have hlt_le (v : ℝ≥0)
      (hv : (v : WithTop ℝ≥0) < Function.hittingAfter (Z · ω) (Metric.ball (0 : ℝ) r)ᶜ 0) :
      Z v ω < r := by
    by_contra hge
    push Not at hge
    have hmem : Z v ω ∈ (Metric.ball (0 : ℝ) r)ᶜ := by
      simp only [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right,
        Real.norm_of_nonneg (hZ_nn v), not_lt]
      exact hge
    exact hv.not_ge (Function.hittingAfter_le_of_mem bot_le hmem)
  rcases hu.eq_or_lt with heq | hlt
  · have hu_pos : 0 < u := by rw [← WithTop.coe_lt_coe, heq]; exact hpos
    let seq : ℕ → ℝ≥0 := fun k ↦ u * ((k : ℝ≥0) / ((k : ℝ≥0) + 1))
    have hseq_lt (k : ℕ) : seq k < u := by
      have hk : (k : ℝ≥0) / ((k : ℝ≥0) + 1) < 1 := by
        rw [div_lt_one (by positivity)]; simp
      simpa [seq] using mul_lt_mul_of_pos_left hk hu_pos
    have hseq_tendsto : Tendsto seq atTop (𝓝 u) := by
      apply NNReal.tendsto_coe.mp
      have hratio : Tendsto (fun k : ℕ ↦ (k : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 1) := by
        have hinv : Tendsto (fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        have hinv' : Tendsto (fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 1)) atTop (𝓝 1) := by
          simpa using hinv
        refine hinv'.congr fun k ↦ ?_
        have hk : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hk]; ring
      simpa [seq] using (tendsto_const_nhds (x := (u : ℝ))).mul hratio
    refine le_of_tendsto (hZ_cont.tendsto u |>.comp hseq_tendsto) (.of_forall fun k ↦ ?_)
    exact (hlt_le (seq k) ((WithTop.coe_lt_coe.mpr (hseq_lt k)).trans_eq heq)).le
  · exact (hlt_le u hlt).le

private lemma coe_min_untopA (t : ℝ≥0) (τ : WithTop ℝ≥0) :
    (((min (t : WithTop ℝ≥0) τ).untopA : ℝ≥0) : WithTop ℝ≥0) = min (t : WithTop ℝ≥0) τ := by
  have hne : min (t : WithTop ℝ≥0) τ ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
  cases h : min (t : WithTop ℝ≥0) τ with
  | top => exact absurd h hne
  | coe a => rfl

private lemma setIntegral_stopped_ite_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (t : ℝ≥0) (τ : WithTop ℝ≥0) :
    (∫ s in Set.Icc (0 : ℝ) ((min (t : WithTop ℝ≥0) τ).untopA : ℝ), f s) =
      ∫ s in Set.Icc (0 : ℝ) t,
        if 0 < s.toNNReal ∧ (s.toNNReal : WithTop ℝ≥0) ≤ τ then f s else 0 := by
  let u : ℝ≥0 := (min (t : WithTop ℝ≥0) τ).untopA
  have hu_coe : (u : WithTop ℝ≥0) = min (t : WithTop ℝ≥0) τ := coe_min_untopA t τ
  have hut : u ≤ t := WithTop.coe_le_coe.mp (hu_coe.symm ▸ min_le_left _ _)
  have huτ : (u : WithTop ℝ≥0) ≤ τ := hu_coe.symm ▸ min_le_right _ _
  have hsub : Set.Icc (0 : ℝ) (u : ℝ) ⊆ Set.Icc (0 : ℝ) (t : ℝ) :=
    Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hut)
  have h0u : (volume.restrict (Set.Icc (0 : ℝ) t)) ({0, (u : ℝ)} : Set ℝ) = 0 := by
    rw [Measure.restrict_apply (MeasurableSet.insert (measurableSet_singleton (u : ℝ)) 0)]
    refine measure_mono_null Set.inter_subset_left ?_
    rw [Set.insert_eq]
    exact measure_union_null (measure_singleton 0) (measure_singleton _)
  have hae : (Set.Icc (0 : ℝ) (u : ℝ)).indicator f =ᵐ[volume.restrict (Set.Icc (0 : ℝ) t)]
      fun s ↦ if 0 < s.toNNReal ∧ (s.toNNReal : WithTop ℝ≥0) ≤ τ then f s else 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, compl_mem_ae_iff.mpr h0u] with s hs hne
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
    rcases lt_or_gt_of_ne hne.2 with hsu | hus
    · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hne.1)
      have hs_mem : s ∈ Set.Icc (0 : ℝ) (u : ℝ) := ⟨hs_pos.le, hsu.le⟩
      have hs_nn_pos : 0 < s.toNNReal := Real.toNNReal_pos.mpr hs_pos
      have hs_nn_le : (s.toNNReal : WithTop ℝ≥0) ≤ τ :=
        (WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr hsu.le)).trans huτ
      simp only [Set.indicator_of_mem hs_mem, hs_nn_pos, hs_nn_le, and_self, ↓reduceIte]
    · have hnot1 : s ∉ Set.Icc (0 : ℝ) (u : ℝ) := fun h ↦ hus.not_ge h.2
      have hu_lt_t : u < t := lt_of_lt_of_le (Real.lt_toNNReal_iff_coe_lt.mpr hus)
        (Real.toNNReal_le_iff_le_coe.mpr hs.2)
      have hmin_lt : min (t : WithTop ℝ≥0) τ < (t : WithTop ℝ≥0) := by
        rw [← hu_coe]; exact WithTop.coe_lt_coe.mpr hu_lt_t
      have hτ_eq : τ = (u : WithTop ℝ≥0) := by
        have hnot_le : ¬ (t : WithTop ℝ≥0) ≤ τ := fun h ↦ hmin_lt.ne (min_eq_left h)
        rw [hu_coe, min_eq_right (le_of_not_ge hnot_le)]
      have hτ_lt : τ < (s.toNNReal : WithTop ℝ≥0) := by
        rw [hτ_eq]; exact WithTop.coe_lt_coe.mpr (Real.lt_toNNReal_iff_coe_lt.mpr hus)
      simp only [Set.indicator_of_notMem hnot1, hτ_lt.not_ge, and_false, ↓reduceIte]
  calc ∫ s in Set.Icc (0 : ℝ) (u : ℝ), f s
      = ∫ s in Set.Icc (0 : ℝ) (t : ℝ), (Set.Icc (0 : ℝ) (u : ℝ)).indicator f s := by
          rw [setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.mpr hsub]
    _ = ∫ s in Set.Icc (0 : ℝ) t,
          if 0 < s.toNNReal ∧ (s.toNNReal : WithTop ℝ≥0) ≤ τ then f s else 0 :=
          integral_congr_ae hae

/-- Evaluation of `stoppedProcess` via `(min t τ).untopA`. -/
theorem stoppedProcess_apply_min_untopA {Ω E : Type*} (Y : ℝ≥0 → Ω → E)
    (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    stoppedProcess Y τ t ω = Y (min (t : WithTop ℝ≥0) (τ ω)).untopA ω := by
  by_cases ht : (t : WithTop ℝ≥0) ≤ τ ω
  · rw [stoppedProcess_eq_of_le ht, min_eq_left ht]; rfl
  · have hlt := lt_of_not_ge ht
    rw [stoppedProcess_eq_of_ge hlt.le, min_eq_right hlt.le]

/-- Constructing `HasContinuousSupMoment` for an adapted path-continuous process dominated
`P`-a.e. on `[0, T]` by an `L²(P)` envelope. -/
theorem hasContinuousSupMoment_of_continuous_ae_bdd {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [NormedAddCommGroup E]
    (T : ℝ≥0) {X : ℝ≥0 → Ω → E} (hX_ad : StronglyAdapted ℱ X)
    (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω))
    {B : Ω → ℝ} (hB_mem : MemLp B 2 P) (hbd : ∀ᵐ ω ∂P, ∀ t ≤ T, ‖X t ω‖ ≤ B ω) :
    HasContinuousSupMoment ℱ P T 2 X := by
  refine ⟨fun t _ ↦ hX_ad t, fun ω ↦ (hX_cont ω).continuousOn, ?_⟩
  have hmeas := measurable_sSup_norm_image_Iic (T := T)
    (fun t _ ↦ (hX_ad t).mono (ℱ.le t)) (fun ω ↦ (hX_cont ω).continuousOn)
  refine hB_mem.mono hmeas.aestronglyMeasurable (hbd.mono fun ω hω ↦ ?_)
  have hS_nn := sSup_norm_image_Iic_nonneg (T := T) (fun t ↦ X t ω)
  have hle : sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Set.Iic T) ≤ B ω :=
    csSup_le ((Set.nonempty_Iic (a := T)).image _) fun _ ⟨t, ht, hr⟩ ↦ hr ▸ hω t ht
  rw [Real.norm_of_nonneg hS_nn, Real.norm_of_nonneg (hS_nn.trans hle)]
  exact hle

private lemma stopped_diff_gronwall_zero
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
    (hξ : ξ₁ =ᵐ[P] ξ₂)
    {r L : ℝ} (hr : 1 ≤ r) (hL : 0 ≤ L)
    (hb_lip : ∀ t ≤ T, ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖b t x - b t y‖ ≤ L * ‖x - y‖)
    (hσ_lip : ∀ t ≤ T, ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ∑ i : ι, ∑ j : κ, (σ t x i j - σ t y i j) ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2) :
    ∀ᵐ ω ∂P, ∀ t ≤ T,
      let Y₁ : ℝ≥0 → Ω → EuclideanSpace ℝ ι := fun s ω' ↦ X₁ (min s T) ω'
      let Y₂ : ℝ≥0 → Ω → EuclideanSpace ℝ ι := fun s ω' ↦ X₂ (min s T) ω'
      let τ := fun ω' ↦
        Function.hittingAfter (fun s ↦ max ‖Y₁ s ω'‖ ‖Y₂ s ω'‖) (Metric.ball (0 : ℝ) r)ᶜ 0
      stoppedProcess Y₁ τ t ω = stoppedProcess Y₂ τ t ω := by
  have := hB.isProbabilityMeasure
  let 𝒢 := ℱ.ambientNullAugmentation P
  let hB𝒢 := hB.ambientNullAugmentation
  let Y₁ : ℝ≥0 → Ω → EuclideanSpace ℝ ι := fun s ω ↦ X₁ (min s T) ω
  let Y₂ : ℝ≥0 → Ω → EuclideanSpace ℝ ι := fun s ω ↦ X₂ (min s T) ω
  let Z : ℝ≥0 → Ω → ℝ := fun s ω ↦ max ‖Y₁ s ω‖ ‖Y₂ s ω‖
  let τ : Ω → WithTop ℝ≥0 := fun ω ↦ Function.hittingAfter (Z · ω) (Metric.ball (0 : ℝ) r)ᶜ 0
  have hY₁_ad : StronglyAdapted 𝒢 Y₁ := fun t ↦
    (hX₁.stronglyMeasurable (min_le_right t T)).mono (𝒢.mono (min_le_left t T))
  have hY₂_ad : StronglyAdapted 𝒢 Y₂ := fun t ↦
    (hX₂.stronglyMeasurable (min_le_right t T)).mono (𝒢.mono (min_le_left t T))
  have hY₁_cont (ω : Ω) : Continuous (fun t ↦ Y₁ t ω) :=
    (hX₁.continuousOn_path ω).comp_continuous (continuous_id.min continuous_const)
      fun t ↦ min_le_right t T
  have hY₂_cont (ω : Ω) : Continuous (fun t ↦ Y₂ t ω) :=
    (hX₂.continuousOn_path ω).comp_continuous (continuous_id.min continuous_const)
      fun t ↦ min_le_right t T
  have hZ_ad : Adapted 𝒢 Z := fun t ↦
    (hY₁_ad t).norm.measurable.max (hY₂_ad t).norm.measurable
  have hZ_cont (ω : Ω) : Continuous (fun t ↦ Z t ω) :=
    (continuous_norm.comp (hY₁_cont ω)).max (continuous_norm.comp (hY₂_cont ω))
  have hτ : IsStoppingTime 𝒢 τ :=
    hZ_ad.isStoppingTime_hittingAfter_compl_of_isOpen hZ_cont Metric.isOpen_ball 0
  let Δ : ℝ≥0 → Ω → EuclideanSpace ℝ ι :=
    fun t ω ↦ stoppedProcess Y₁ τ t ω - stoppedProcess Y₂ τ t ω
  have hΔ_ad : StronglyAdapted 𝒢 Δ := fun t ↦
    (((hY₁_ad.isStronglyProgressive_of_isRightContinuous
        (fun ω ↦ (hY₁_cont ω).isRightContinuous)).stoppedProcess hτ).stronglyAdapted t).sub
      (((hY₂_ad.isStronglyProgressive_of_isRightContinuous
        (fun ω ↦ (hY₂_cont ω).isRightContinuous)).stoppedProcess hτ).stronglyAdapted t)
  have hΔ_cont (ω : Ω) : Continuous (fun t ↦ Δ t ω) :=
    (continuous_stoppedProcess (hY₁_cont ω) τ).sub (continuous_stoppedProcess (hY₂_cont ω) τ)
  have hZ_nn (t : ℝ≥0) (ω : Ω) : 0 ≤ Z t ω := le_max_of_le_left (norm_nonneg _)
  have hY_bd {u : ℝ≥0} {ω : Ω} (hu : (u : WithTop ℝ≥0) ≤ τ ω) (hpos : (0 : WithTop ℝ≥0) < τ ω) :
      ‖Y₁ u ω‖ ≤ r ∧ ‖Y₂ u ω‖ ≤ r := by
    have hZle := hittingAfter_ball_norm_le (hZ_cont ω) (fun t ↦ hZ_nn t ω) hu hpos
    exact ⟨(le_max_left _ _).trans hZle, (le_max_right _ _).trans hZle⟩
  have hΔ_bd_ae : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ‖Δ t ω‖ ≤ 2 * r := by
    filter_upwards [hX₁.eval_zero_ae_eq hcB, hX₂.eval_zero_ae_eq hcB, hξ] with ω h01 h02 hξω t
    rcases eq_or_lt_of_le (zero_le : (0 : WithTop ℝ≥0) ≤ τ ω) with h0 | hpos
    · have hτ0 : τ ω = 0 := h0.symm
      have hmin : (min (t : WithTop ℝ≥0) (τ ω)).untopA = 0 := by
        rw [hτ0, min_eq_right (zero_le : (0 : WithTop ℝ≥0) ≤ t)]; rfl
      have hΔ0 : Δ t ω = 0 := by
        dsimp only [Δ]
        rw [stoppedProcess_apply_min_untopA, stoppedProcess_apply_min_untopA, hmin]
        dsimp only [Y₁, Y₂]
        rw [min_eq_left (zero_le : (0 : ℝ≥0) ≤ T), h01, h02, hξω, sub_self]
      rw [hΔ0, norm_zero]; exact mul_nonneg (by norm_num) (by linarith only [hr])
    · let u : ℝ≥0 := (min (t : WithTop ℝ≥0) (τ ω)).untopA
      have huτ : (u : WithTop ℝ≥0) ≤ τ ω := (coe_min_untopA t (τ ω)).symm ▸ min_le_right _ _
      obtain ⟨h1, h2⟩ := hY_bd huτ hpos
      dsimp only [Δ]
      rw [stoppedProcess_apply_min_untopA, stoppedProcess_apply_min_untopA]
      exact (norm_sub_le _ _).trans (by linarith only [h1, h2])
  have hΔ_sup : HasContinuousSupMoment 𝒢 P T 2 Δ :=
    hasContinuousSupMoment_of_continuous_ae_bdd T hΔ_ad hΔ_cont (memLp_const (2 * r))
      (hΔ_bd_ae.mono fun ω hω t _ ↦ hω t)
  let H₁ : ι → κ → ℝ≥0 → Ω → ℝ :=
    fun i j s ω ↦ if s ≤ T then σ s (Y₁ s ω) i j else 0
  let H₂ : ι → κ → ℝ≥0 → Ω → ℝ :=
    fun i j s ω ↦ if s ≤ T then σ s (Y₂ s ω) i j else 0
  let Hτ₁ : ι → κ → ℝ≥0 → Ω → ℝ :=
    fun i j s ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then H₁ i j s ω else 0
  let Hτ₂ : ι → κ → ℝ≥0 → Ω → ℝ :=
    fun i j s ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then H₂ i j s ω else 0
  let ΔH : ι → κ → ℝ≥0 → Ω → ℝ := fun i j s ω ↦ Hτ₁ i j s ω - Hτ₂ i j s ω
  have hH₁_loc (i : ι) (j : κ) : LocallyBrownianIntegrable 𝒢 P (H₁ i j) :=
    hX₁.locallyBrownianIntegrable_diffusion i j
  have hH₂_loc (i : ι) (j : κ) : LocallyBrownianIntegrable 𝒢 P (H₂ i j) :=
    hX₂.locallyBrownianIntegrable_diffusion i j
  have hΔH_pt (s : ℝ≥0) (hs0 : 0 < s) (ω : Ω) :
      ∑ i : ι, ∑ j : κ, (ΔH i j s ω) ^ 2 ≤ L ^ 2 * ‖Δ s ω‖ ^ 2 ∧
        ∀ i j, |ΔH i j s ω| ≤ L * (2 * r) := by
    by_cases hsτ : (s : WithTop ℝ≥0) ≤ τ ω
    · by_cases hsT : s ≤ T
      · have hpos : (0 : WithTop ℝ≥0) < τ ω :=
          lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hs0) hsτ
        obtain ⟨h1, h2⟩ := hY_bd hsτ hpos
        have hY_eq₁ : Y₁ s ω = stoppedProcess Y₁ τ s ω := (stoppedProcess_eq_of_le hsτ).symm
        have hY_eq₂ : Y₂ s ω = stoppedProcess Y₂ τ s ω := (stoppedProcess_eq_of_le hsτ).symm
        have hlip := hσ_lip s hsT (Y₁ s ω) (Y₂ s ω) h1 h2
        have hsum_le : ∑ i : ι, ∑ j : κ, (ΔH i j s ω) ^ 2 ≤ L ^ 2 * ‖Δ s ω‖ ^ 2 := by
          have heq (i : ι) (j : κ) :
              ΔH i j s ω = σ s (Y₁ s ω) i j - σ s (Y₂ s ω) i j := by
            simp only [ΔH, Hτ₁, Hτ₂, H₁, H₂, hsτ, hsT, ↓reduceIte]
          simp_rw [heq]
          rwa [show Y₁ s ω - Y₂ s ω = Δ s ω from by dsimp [Δ]; rw [hY_eq₁, hY_eq₂]] at hlip
        have hΔ_s : ‖Δ s ω‖ ≤ 2 * r := by
          rw [show Δ s ω = Y₁ s ω - Y₂ s ω from by dsimp [Δ]; rw [hY_eq₁, hY_eq₂]]
          exact (norm_sub_le _ _).trans (by linarith only [h1, h2])
        refine ⟨hsum_le, fun i j ↦ ?_⟩
        have hsq_ij : (ΔH i j s ω) ^ 2 ≤ (L * (2 * r)) ^ 2 := by
          have h1s : (ΔH i j s ω) ^ 2 ≤ ∑ j' : κ, (ΔH i j' s ω) ^ 2 :=
            Finset.single_le_sum (fun j' _ ↦ sq_nonneg (ΔH i j' s ω)) (Finset.mem_univ j)
          have h2s : ∑ j' : κ, (ΔH i j' s ω) ^ 2 ≤ ∑ i' : ι, ∑ j' : κ, (ΔH i' j' s ω) ^ 2 :=
            Finset.single_le_sum
              (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ sq_nonneg (ΔH i' j' s ω))
              (Finset.mem_univ i)
          have h3s : L ^ 2 * ‖Δ s ω‖ ^ 2 ≤ (L * (2 * r)) ^ 2 := by
            rw [mul_pow]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) hΔ_s 2) (sq_nonneg _)
          exact (h1s.trans h2s).trans (hsum_le.trans h3s)
        have hr_nn : 0 ≤ L * (2 * r) := mul_nonneg hL (by linarith only [hr])
        rwa [← abs_of_nonneg hr_nn, ← sq_le_sq]
      · have h0 (i : ι) (j : κ) : ΔH i j s ω = 0 := by
          simp only [ΔH, Hτ₁, Hτ₂, H₁, H₂, hsT, ↓reduceIte, ite_self, sub_self]
        simp [h0, mul_nonneg (sq_nonneg L) (sq_nonneg _),
          mul_nonneg hL (by linarith only [hr] : 0 ≤ 2 * r)]
    · have h0 (i : ι) (j : κ) : ΔH i j s ω = 0 := by
        simp only [ΔH, Hτ₁, Hτ₂, hsτ, ↓reduceIte, sub_self]
      simp [h0, mul_nonneg (sq_nonneg L) (sq_nonneg _),
        mul_nonneg hL (by linarith only [hr] : 0 ≤ 2 * r)]
  have hΔH_bi (i : ι) (j : κ) : BrownianIntegrable 𝒢 P (ΔH i j) := by
    have hpred : IsStronglyPredictable 𝒢 (ΔH i j) :=
      ((hH₁_loc i j).ite_le hτ).isStronglyPredictable.sub
        ((hH₂_loc i j).ite_le hτ).isStronglyPredictable
    refine ⟨hpred, fun R ↦ ?_⟩
    rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← nnvolume_def]
    have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) R)) := ⟨by simp⟩
    have hconst : MemLp (fun _ : ℝ≥0 × Ω ↦ L * (2 * r)) 2
        ((nnvolume.restrict (Set.Ioc (0 : ℝ≥0) R)).prod P) := memLp_const _
    have hsm : AEStronglyMeasurable (Function.uncurry (ΔH i j))
        ((nnvolume.restrict (Set.Ioc (0 : ℝ≥0) R)).prod P) :=
      (hpred.mono 𝒢.predictable_le_prod).aestronglyMeasurable
    refine hconst.mono hsm ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
      with ⟨s, ω⟩ hs
    dsimp only [Function.uncurry]
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg hL (by linarith only [hr]))]
    exact (hΔH_pt s hs.1 ω).2 i j
  have hstop₁ (i : ι) (j : κ) :=
    (hB𝒢.coord_isFilteredPreBrownianReal j).stoppedProcess_localItoIntegral_indist (hcB j)
      (hH₁_loc i j) hτ
  have hstop₂ (i : ι) (j : κ) :=
    (hB𝒢.coord_isFilteredPreBrownianReal j).stoppedProcess_localItoIntegral_indist (hcB j)
      (hH₂_loc i j) hτ
  have hsub_ind (i : ι) (j : κ) :=
    (hB𝒢.coord_isFilteredPreBrownianReal j).localItoIntegral_sub_indist (hcB j)
      ((hH₁_loc i j).ite_le hτ) ((hH₂_loc i j).ite_le hτ)
  have hito_ind (i : ι) (j : κ) :=
    (hB𝒢.coord_isFilteredPreBrownianReal j).localItoIntegral_eq_itoIntegral_indist (hcB j)
      (hΔH_bi i j)
  have hΔ_bound : ∀ᵐ ω ∂P, ∀ t ≤ T,
      ‖Δ t ω‖ ≤ (0 : ℝ) + (∫ s in Set.Icc (0 : ℝ) t, 0 + L * ‖Δ s.toNNReal ω‖) +
        ‖WithLp.toLp 2 (fun i : ι ↦ indepMultiIto hB𝒢 (fun j ↦ ΔH i j) t ω)‖ := by
    filter_upwards [hX₁.ae_eq_integral, hX₂.ae_eq_integral, hX₁.ae_integrableOn_drift,
      hX₂.ae_integrableOn_drift, hξ,
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hstop₁ i j,
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hstop₂ i j,
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hsub_ind i j,
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hito_ind i j]
      with ω h1 h2 hb1 hb2 hξω hs1 hs2 hsub hito t ht
    let u : ℝ≥0 := (min (t : WithTop ℝ≥0) (τ ω)).untopA
    have hut : u ≤ t := WithTop.coe_le_coe.mp ((coe_min_untopA t (τ ω)).symm ▸ min_le_left _ _)
    have huT : u ≤ T := hut.trans ht
    have hsub_cc : Set.Icc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) T :=
      Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht)
    have hsub_u : Set.Icc (0 : ℝ) u ⊆ Set.Icc (0 : ℝ) T :=
      Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr huT)
    have hb1_t := hb1.mono_set hsub_cc
    have hb2_t := hb2.mono_set hsub_cc
    have hb1_u := hb1.mono_set hsub_u
    have hb2_u := hb2.mono_set hsub_u
    let g : ℝ → EuclideanSpace ℝ ι := fun s ↦
      if 0 < s.toNNReal ∧ (s.toNNReal : WithTop ℝ≥0) ≤ τ ω then
        b s.toNNReal (Y₁ s.toNNReal ω) - b s.toNNReal (Y₂ s.toNNReal ω) else 0
    have hg_int : IntegrableOn g (Set.Icc (0 : ℝ) t) := by
      have hm_set : MeasurableSet {s : ℝ | 0 < s.toNNReal ∧ (s.toNNReal : WithTop ℝ≥0) ≤ τ ω} :=
        (measurableSet_lt measurable_const continuous_real_toNNReal.measurable).inter
          (measurableSet_le
            (WithTop.continuous_coe.measurable.comp continuous_real_toNNReal.measurable)
            measurable_const)
      have hb1_y : IntegrableOn (fun s : ℝ ↦ b s.toNNReal (Y₁ s.toNNReal ω)) (Set.Icc (0 : ℝ) t) :=
        hb1_t.congr_fun (fun s hs ↦ by
          simp [Y₁, Real.toNNReal_le_iff_le_coe.mpr (hsub_cc hs).2]) measurableSet_Icc
      have hb2_y : IntegrableOn (fun s : ℝ ↦ b s.toNNReal (Y₂ s.toNNReal ω)) (Set.Icc (0 : ℝ) t) :=
        hb2_t.congr_fun (fun s hs ↦ by
          simp [Y₂, Real.toNNReal_le_iff_le_coe.mpr (hsub_cc hs).2]) measurableSet_Icc
      refine (hb1_y.sub hb2_y).indicator hm_set |>.congr_fun (fun s _ ↦ ?_) measurableSet_Icc
      dsimp only [g, Pi.sub_apply]
      by_cases hc : s ∈ {s : ℝ | 0 < s.toNNReal ∧ (s.toNNReal : WithTop ℝ≥0) ≤ τ ω}
      · have hc' : 0 < s.toNNReal ∧ (s.toNNReal : WithTop ℝ≥0) ≤ τ ω := hc
        rw [Set.indicator_of_mem hc]; exact (ite_eq_left_iff.mpr fun hn ↦ absurd hc' hn).symm
      · have hc' : ¬(0 < s.toNNReal ∧ (s.toNNReal : WithTop ℝ≥0) ≤ τ ω) := hc
        rw [Set.indicator_of_notMem hc]; exact (ite_eq_right_iff.mpr fun hp ↦ absurd hp hc').symm
    let Vω : EuclideanSpace ℝ ι :=
      WithLp.toLp 2 (fun i : ι ↦ indepMultiIto hB𝒢 (fun j ↦ ΔH i j) t ω)
    have hΔ_vec : Δ t ω = (∫ s in Set.Icc (0 : ℝ) t, g s) + Vω := by
      ext i
      dsimp only [Δ, Vω]
      rw [stoppedProcess_apply_min_untopA, stoppedProcess_apply_min_untopA]
      dsimp only [Y₁, Y₂]
      rw [min_eq_left huT]
      change (X₁ u ω i) - (X₂ u ω i) =
        ((∫ s in Set.Icc (0 : ℝ) t, g s) i) + indepMultiIto hB𝒢 (fun j ↦ ΔH i j) t ω
      rw [h1 u huT i, h2 u huT i, hξω]
      have hcoord_g : (∫ s in Set.Icc (0 : ℝ) t, g s) i =
          (∫ s in Set.Icc (0 : ℝ) u, b s.toNNReal (X₁ s.toNNReal ω) i) -
            (∫ s in Set.Icc (0 : ℝ) u, b s.toNNReal (X₂ s.toNNReal ω) i) := by
        change (EuclideanSpace.proj i) (∫ s in Set.Icc (0 : ℝ) t, g s) = _
        rw [(ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj i) hg_int).symm]
        have hsub_proj :
            (∫ s in Set.Icc (0 : ℝ) u, b s.toNNReal (X₁ s.toNNReal ω) i) -
              (∫ s in Set.Icc (0 : ℝ) u, b s.toNNReal (X₂ s.toNNReal ω) i) =
              ∫ s in Set.Icc (0 : ℝ) u,
                (b s.toNNReal (Y₁ s.toNNReal ω) i - b s.toNNReal (Y₂ s.toNNReal ω) i) := by
          let L : EuclideanSpace ℝ ι →L[ℝ] ℝ := EuclideanSpace.proj i
          change (∫ s in Set.Icc (0 : ℝ) u, L (b s.toNNReal (X₁ s.toNNReal ω))) -
              (∫ s in Set.Icc (0 : ℝ) u, L (b s.toNNReal (X₂ s.toNNReal ω))) = _
          rw [← integral_sub (L.integrable_comp hb1_u) (L.integrable_comp hb2_u)]
          refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
          have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr (hsub_u hs).2
          dsimp only [L, Y₁, Y₂]
          simp [hsT]
        rw [hsub_proj, setIntegral_stopped_ite_eq _ t (τ ω)]
        refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
        dsimp only [g]
        split_ifs <;> simp
      have hsum_ito :
          (∑ j : κ, (hB𝒢.coord_isFilteredPreBrownianReal j).localItoIntegral (H₁ i j) u ω) -
            (∑ j : κ, (hB𝒢.coord_isFilteredPreBrownianReal j).localItoIntegral (H₂ i j) u ω) =
            indepMultiIto hB𝒢 (fun j ↦ ΔH i j) t ω := by
        rw [indepMultiIto_apply, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hst1 : (hB𝒢.coord_isFilteredPreBrownianReal j).localItoIntegral (H₁ i j) u ω =
            (hB𝒢.coord_isFilteredPreBrownianReal j).localItoIntegral (Hτ₁ i j) t ω := by
          have hs1_t := hs1 i j t
          rw [stoppedProcess_apply_min_untopA] at hs1_t
          exact hs1_t
        have hst2 : (hB𝒢.coord_isFilteredPreBrownianReal j).localItoIntegral (H₂ i j) u ω =
            (hB𝒢.coord_isFilteredPreBrownianReal j).localItoIntegral (Hτ₂ i j) t ω := by
          have hs2_t := hs2 i j t
          rw [stoppedProcess_apply_min_untopA] at hs2_t
          exact hs2_t
        have hsub_t := hsub i j t
        have hito_t := hito i j t
        dsimp only [Pi.sub_apply] at hsub_t
        rw [hst1, hst2, ← hsub_t]
        exact hito_t
      have hcongr_sum1 :
          (∑ j : κ, (hB𝒢.coord_isFilteredPreBrownianReal j).localItoIntegral
            (fun s ω' ↦ if s ≤ T then σ s (X₁ (min s T) ω') i j else 0) u ω) =
            ∑ j : κ, (hB𝒢.coord_isFilteredPreBrownianReal j).localItoIntegral (H₁ i j) u ω := rfl
      have hcongr_sum2 :
          (∑ j : κ, (hB𝒢.coord_isFilteredPreBrownianReal j).localItoIntegral
            (fun s ω' ↦ if s ≤ T then σ s (X₂ (min s T) ω') i j else 0) u ω) =
            ∑ j : κ, (hB𝒢.coord_isFilteredPreBrownianReal j).localItoIntegral (H₂ i j) u ω := rfl
      rw [hcongr_sum1, hcongr_sum2]
      linarith only [hcoord_g, hsum_ito]
    have hnorm_g :
        ∫ s in Set.Icc (0 : ℝ) t, ‖g s‖ ≤
          ∫ s in Set.Icc (0 : ℝ) t, 0 + L * ‖Δ s.toNNReal ω‖ := by
      have hΔ_int : IntegrableOn (fun s : ℝ ↦ 0 + L * ‖Δ s.toNNReal ω‖) (Set.Icc (0 : ℝ) t) :=
        ((continuousOn_const.add (continuousOn_const.mul ((continuous_norm.comp
          (hΔ_cont ω)).comp_continuousOn continuous_real_toNNReal.continuousOn))).integrableOn_Icc)
      refine setIntegral_mono_on hg_int.norm hΔ_int measurableSet_Icc fun s hs ↦ ?_
      dsimp only [g]
      split_ifs with hcond
      · have hsT : s.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.mpr hs.2).trans ht
        have hpos : (0 : WithTop ℝ≥0) < τ ω :=
          lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hcond.1) hcond.2
        obtain ⟨hb1_r, hb2_r⟩ := hY_bd hcond.2 hpos
        have hlip := hb_lip s.toNNReal hsT (Y₁ s.toNNReal ω) (Y₂ s.toNNReal ω) hb1_r hb2_r
        have hΔ_eq_s : Y₁ s.toNNReal ω - Y₂ s.toNNReal ω = Δ s.toNNReal ω := by
          dsimp [Δ]; rw [stoppedProcess_eq_of_le hcond.2, stoppedProcess_eq_of_le hcond.2]
        rw [hΔ_eq_s] at hlip
        linarith only [hlip]
      · rw [norm_zero, zero_add]; exact mul_nonneg hL (norm_nonneg _)
    calc ‖Δ t ω‖ = ‖(∫ s in Set.Icc (0 : ℝ) t, g s) + Vω‖ := by rw [hΔ_vec]
      _ ≤ ‖∫ s in Set.Icc (0 : ℝ) t, g s‖ + ‖Vω‖ := norm_add_le _ _
      _ ≤ (∫ s in Set.Icc (0 : ℝ) t, ‖g s‖) + ‖Vω‖ := by
            gcongr; exact norm_integral_le_integral_norm _
      _ ≤ (0 : ℝ) + (∫ s in Set.Icc (0 : ℝ) t, 0 + L * ‖Δ s.toNNReal ω‖) + ‖Vω‖ := by
            linarith only [hnorm_g]
  have hgron := integral_sq_sSup_le_of_ito_bound hB𝒢 hcB hΔ_sup (fun i j ↦ hΔH_bi i j)
    (MemLp.zero : MemLp (fun _ : Ω ↦ (0 : ℝ)) 2 P) (.of_forall fun _ ↦ le_rfl)
    le_rfl hL le_rfl (sq_nonneg L) hΔ_bound
    (.of_forall fun ω s hs0 _ ↦ by simpa using (hΔH_pt s hs0 ω).1)
  have hzero_int : ∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖Δ t ω‖) '' Set.Iic T)) ^ 2 ∂P = 0 := by
    have hnn : 0 ≤ ∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖Δ t ω‖) '' Set.Iic T)) ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hle0 : ∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖Δ t ω‖) '' Set.Iic T)) ^ 2 ∂P ≤ 0 := by
      simpa using hgron
    linarith only [hnn, hle0]
  have hae0 : (fun ω ↦ (sSup ((fun t : ℝ≥0 ↦ ‖Δ t ω‖) '' Set.Iic T)) ^ 2) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hΔ_sup.memLp_sSup_norm.integrable_sq).mp
      hzero_int
  filter_upwards [hae0] with ω hω t ht
  have hsq0 : (sSup ((fun r' : ℝ≥0 ↦ ‖Δ r' ω‖) '' Set.Iic T)) ^ 2 = 0 := hω
  have hsup0 : sSup ((fun r' : ℝ≥0 ↦ ‖Δ r' ω‖) '' Set.Iic T) = 0 := sq_eq_zero_iff.mp hsq0
  have hle0 : ‖Δ t ω‖ ≤ 0 := hsup0 ▸ norm_le_sSup_image_Iic_of_le ht (hΔ_cont ω).continuousOn
  have hΔ_eq0 : Δ t ω = 0 := norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _))
  exact sub_eq_zero.mp hΔ_eq0

/-- **Finite-horizon pathwise uniqueness under local Lipschitz continuity** (for ALL continuous
adapted strong solutions on `[0, T]`, without any a priori `L²` moment assumption on `ξ`, `X₁`,
or `X₂`). -/
theorem pathwise_unique_on_of_localLipschitz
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
    (hξ : ξ₁ =ᵐ[P] ξ₂)
    (h_loc_lip : ∀ R : ℝ, 0 ≤ R → ∃ L ≥ 0, ∀ t ≤ T, ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R →
      ‖b t x - b t y‖ ≤ L * ‖x - y‖ ∧
        ∑ i : ι, ∑ j : κ, (σ t x i j - σ t y i j) ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, X₁ t ω = X₂ t ω := by
  let Y₁ : ℝ≥0 → Ω → EuclideanSpace ℝ ι := fun s ω ↦ X₁ (min s T) ω
  let Y₂ : ℝ≥0 → Ω → EuclideanSpace ℝ ι := fun s ω ↦ X₂ (min s T) ω
  let Z : ℝ≥0 → Ω → ℝ := fun s ω ↦ max ‖Y₁ s ω‖ ‖Y₂ s ω‖
  have hY₁_cont (ω : Ω) : Continuous (fun t ↦ Y₁ t ω) :=
    (hX₁.continuousOn_path ω).comp_continuous (continuous_id.min continuous_const)
      fun t ↦ min_le_right t T
  have hY₂_cont (ω : Ω) : Continuous (fun t ↦ Y₂ t ω) :=
    (hX₂.continuousOn_path ω).comp_continuous (continuous_id.min continuous_const)
      fun t ↦ min_le_right t T
  have hZ_cont (ω : Ω) : Continuous (fun t ↦ Z t ω) :=
    (continuous_norm.comp (hY₁_cont ω)).max (continuous_norm.comp (hY₂_cont ω))
  have hstop_R (R : ℕ) : ∀ᵐ ω ∂P, ∀ t ≤ T,
      stoppedProcess Y₁
          (fun ω' ↦ Function.hittingAfter (Z · ω') (Metric.ball (0 : ℝ) ((R : ℝ) + 1))ᶜ 0) t ω =
        stoppedProcess Y₂
          (fun ω' ↦ Function.hittingAfter (Z · ω') (Metric.ball (0 : ℝ) ((R : ℝ) + 1))ᶜ 0) t ω := by
    obtain ⟨L, hL, hLip⟩ := h_loc_lip ((R : ℝ) + 1) (by positivity)
    exact stopped_diff_gronwall_zero hB hcB hX₁ hX₂ hξ (by linarith : (1 : ℝ) ≤ (R : ℝ) + 1) hL
      (fun t ht x y hx hy ↦ (hLip t ht x y hx hy).1)
      (fun t ht x y hx hy ↦ (hLip t ht x y hx hy).2)
  filter_upwards [ae_all_iff.mpr hstop_R] with ω hω t ht
  let U : ℕ → Set ℝ := fun R ↦ Metric.ball (0 : ℝ) ((R : ℝ) + 1)
  have hev : ∀ᶠ R in atTop,
      (T : WithTop ℝ≥0) < Function.hittingAfter (Z · ω) (U R)ᶜ 0 :=
    (hZ_cont ω).eventually_lt_hittingAfter_compl (fun _ ↦ Metric.isOpen_ball)
      (fun m n hmn x hx ↦ by
        simp only [Metric.mem_ball, dist_zero_right] at hx ⊢
        have : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
        linarith)
      (fun s ↦ by
        obtain ⟨N, hN⟩ := exists_nat_gt |Z s ω|
        exact ⟨N, by simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; linarith⟩)
      T
  obtain ⟨R, hR⟩ := hev.exists
  have ht_lt : (t : WithTop ℝ≥0) ≤ Function.hittingAfter (Z · ω) (U R)ᶜ 0 :=
    (WithTop.coe_le_coe.mpr ht).trans hR.le
  have hst := hω R t ht
  rw [stoppedProcess_eq_of_le (τ := fun ω' ↦ Function.hittingAfter (Z · ω') (U R)ᶜ 0) ht_lt,
    stoppedProcess_eq_of_le (τ := fun ω' ↦ Function.hittingAfter (Z · ω') (U R)ᶜ 0) ht_lt] at hst
  simpa [Y₁, Y₂, min_eq_left ht] using hst

/-- **Global pathwise uniqueness under local Lipschitz continuity** (for ALL continuous adapted
strong solutions on `[0, ∞)`, without any a priori `L²` moment assumption). -/
theorem pathwise_unique_of_localLipschitz
    {ι κ Ω : Type*} [Fintype ι] [Fintype κ] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : κ → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ j : κ, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {ξ₁ ξ₂ : Ω → EuclideanSpace ℝ ι}
    {b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σ : ℝ≥0 → EuclideanSpace ℝ ι → ι → κ → ℝ}
    {X₁ X₂ : ℝ≥0 → Ω → EuclideanSpace ℝ ι}
    (hX₁ : IsLocalStrongItoSDESolution hB ξ₁ b σ X₁)
    (hX₂ : IsLocalStrongItoSDESolution hB ξ₂ b σ X₂)
    (hξ : ξ₁ =ᵐ[P] ξ₂)
    (h_loc_lip : ∀ T : ℝ≥0, ∀ R : ℝ, 0 ≤ R → ∃ L ≥ 0, ∀ t ≤ T, ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R →
      ‖b t x - b t y‖ ≤ L * ‖x - y‖ ∧
        ∑ i : ι, ∑ j : κ, (σ t x i j - σ t y i j) ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2) :
    X₁ ≡ᵐ[P] X₂ := by
  have hN (N : ℕ) : ∀ᵐ ω ∂P, ∀ t ≤ (N : ℝ≥0), X₁ t ω = X₂ t ω :=
    pathwise_unique_on_of_localLipschitz hB hcB (hX₁.toOn hcB N) (hX₂.toOn hcB N) hξ
      (h_loc_lip N)
  filter_upwards [ae_all_iff.mpr hN] with ω hω t
  obtain ⟨N, hNt⟩ := exists_nat_ge t
  exact hω N t hNt

/-- Finite-horizon pathwise uniqueness under global Lipschitz continuity on `[0, T]`. -/
theorem pathwise_unique_on_of_lipschitz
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
    (hξ : ξ₁ =ᵐ[P] ξ₂) {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hb_lip : ∀ t ≤ T, ∀ x y, ‖b t x - b t y‖ ≤ C₁ * ‖x - y‖)
    (hσ_lip : ∀ t ≤ T, ∀ x y,
      ∑ i : ι, ∑ j : κ, (σ t x i j - σ t y i j) ^ 2 ≤ C₂ ^ 2 * ‖x - y‖ ^ 2) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, X₁ t ω = X₂ t ω :=
  pathwise_unique_on_of_localLipschitz hB hcB hX₁ hX₂ hξ fun _ _ ↦
    ⟨max C₁ C₂, le_max_of_le_left hC₁, fun t ht x y _ _ ↦
      ⟨(hb_lip t ht x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
       (hσ_lip t ht x y).trans (mul_le_mul_of_nonneg_right
         (pow_le_pow_left₀ hC₂ (le_max_right _ _) 2) (sq_nonneg _))⟩⟩

/-- Global pathwise uniqueness under global Lipschitz continuity on every `[0, T]`. -/
theorem pathwise_unique_of_lipschitz
    {ι κ Ω : Type*} [Fintype ι] [Fintype κ] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : κ → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ j : κ, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {ξ₁ ξ₂ : Ω → EuclideanSpace ℝ ι}
    {b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σ : ℝ≥0 → EuclideanSpace ℝ ι → ι → κ → ℝ}
    {X₁ X₂ : ℝ≥0 → Ω → EuclideanSpace ℝ ι}
    (hX₁ : IsLocalStrongItoSDESolution hB ξ₁ b σ X₁)
    (hX₂ : IsLocalStrongItoSDESolution hB ξ₂ b σ X₂)
    (hξ : ξ₁ =ᵐ[P] ξ₂)
    (h_lip : ∀ T : ℝ≥0, ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      (∀ t ≤ T, ∀ x y, ‖b t x - b t y‖ ≤ C₁ * ‖x - y‖) ∧
      (∀ t ≤ T, ∀ x y, ∑ i : ι, ∑ j : κ, (σ t x i j - σ t y i j) ^ 2 ≤ C₂ ^ 2 * ‖x - y‖ ^ 2)) :
    X₁ ≡ᵐ[P] X₂ :=
  pathwise_unique_of_localLipschitz hB hcB hX₁ hX₂ hξ fun T _ _ ↦ by
    obtain ⟨C₁, C₂, hC₁, hC₂, hb, hσ⟩ := h_lip T
    exact ⟨max C₁ C₂, le_max_of_le_left hC₁, fun t ht x y _ _ ↦
      ⟨(hb t ht x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
       (hσ t ht x y).trans (mul_le_mul_of_nonneg_right
         (pow_le_pow_left₀ hC₂ (le_max_right _ _) 2) (sq_nonneg _))⟩⟩

end UniquenessAndStability

end ProbabilityTheory

end
