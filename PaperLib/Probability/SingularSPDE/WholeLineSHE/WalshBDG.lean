module

public import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshCellApprox

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Whole-Line Walsh Burkholder–Davis–Gundy $L^{2m}$ Inequality

Extends the discrete Walsh martingale BDG inequality from `WalshMoments` to every predictable
integrand $H \in \mathcal{P}_T$ via shifted dyadic cell averages, truncated quantization, and
convergence in measure:

* `ProbabilityTheory.walsh_integral_bdg_moment`: for all $m \ge 1$ and $H \in \mathcal{P}_T$ with
  $\mathbb{E}[(\int H^2 \, d\nu)^m] < \infty$, $J(H) \in L^{2m}(\mu)$ and
  $\mathbb{E}[J(H)^{2m}] \le C_m \, \mathbb{E}[(\int H^2 \, d\nu)^m]$.
* `ProbabilityTheory.walsh_integral_bdg_kernel_mul`: weighted-kernel corollary combining BDG with
  weighted Jensen and Tonelli for integrands of the form $f(z) Z(z, \omega)$.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators

namespace ProbabilityTheory


/-! ### 3. General Walsh Burkholder–Davis–Gundy $L^{2m}$ Inequality -/

section WalshBDG

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}

private noncomputable def shiftAvg (T : ℝ) (n : ℕ) (H : ℝ × ℝ → Ω → ℝ)
    (z : ℝ × ℝ) (om : Ω) : ℝ :=
  shiftAvgDet T n (fun w ↦ H w om) z

private lemma ae_memLp_slice [IsProbabilityMeasure μ]
    {f : (ℝ × ℝ) × Ω → ℝ} (hf : MemLp f 2 (posHalfLineSpaceTimeMeasure.prod μ)) :
    ∀ᵐ om ∂μ, MemLp (fun w ↦ f (w, om)) 2 posHalfLineSpaceTimeMeasure := by
  let ν := posHalfLineSpaceTimeMeasure
  obtain ⟨g, hg_sm, hfg⟩ := hf.aestronglyMeasurable
  have hfg_om : ∀ᵐ om ∂μ, (fun w ↦ f (w, om)) =ᵐ[ν] (fun w ↦ g (w, om)) :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := μ) (ν := ν)).quasiMeasurePreserving.ae hfg)
  filter_upwards [hfg_om, hf.integrable_sq.prod_left_ae] with om heq hint
  have hm : AEStronglyMeasurable (fun w ↦ f (w, om)) ν :=
    (hg_sm.comp_measurable measurable_prodMk_right).aestronglyMeasurable.congr heq.symm
  exact (memLp_two_iff_integrable_sq hm).mpr hint

private lemma shiftAvg_ae_congr [IsProbabilityMeasure μ] {T : ℝ} (n : ℕ)
    {H₁ H₂ : ℝ × ℝ → Ω → ℝ}
    (hae : Function.uncurry H₁ =ᵐ[posHalfLineSpaceTimeMeasure.prod μ] Function.uncurry H₂) :
    Function.uncurry (shiftAvg T n H₁) =ᵐ[posHalfLineSpaceTimeMeasure.prod μ]
      Function.uncurry (shiftAvg T n H₂) := by
  let ν := posHalfLineSpaceTimeMeasure
  have hae_om : ∀ᵐ om ∂μ, ∀ᵐ w ∂ν, H₁ w om = H₂ w om :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := μ) (ν := ν)).quasiMeasurePreserving.ae hae)
  have h1 : ∀ᵐ om ∂μ, ∀ z, shiftAvg T n H₁ z om = shiftAvg T n H₂ z om := by
    filter_upwards [hae_om] with om hom
    intro z
    dsimp only [shiftAvg]
    rw [shiftAvgDet_eq_sum_indicator, shiftAvgDet_eq_sum_indicator]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    congr 1; ext _; congr 1
    exact integral_congr_ae (ae_restrict_of_ae hom)
  exact Measure.quasiMeasurePreserving_snd.ae h1 |>.mono fun p hp ↦ hp p.1

private lemma shiftAvg_contraction [IsProbabilityMeasure μ] {T : ℝ} (hT : 0 < T) (n : ℕ)
    {H : ℝ × ℝ → Ω → ℝ}
    (hH : MemLp (Function.uncurry H) 2 (posHalfLineSpaceTimeMeasure.prod μ)) :
    MemLp (Function.uncurry (shiftAvg T n H)) 2 (posHalfLineSpaceTimeMeasure.prod μ) ∧
      ∫ p, (shiftAvg T n H p.1 p.2) ^ 2 ∂(posHalfLineSpaceTimeMeasure.prod μ) ≤
        ∫ p, (H p.1 p.2) ^ 2 ∂(posHalfLineSpaceTimeMeasure.prod μ) := by
  let ν := posHalfLineSpaceTimeMeasure
  have hdt : 0 < bdgDt T n := bdgDt_pos hT n
  have hdx : 0 < bdgDx n := bdgDx_pos n
  have hvol_pos : 0 < bdgDt T n * bdgDx n := mul_pos hdt hdx
  have hslice : ∀ᵐ om ∂μ, MemLp (fun w ↦ H w om) 2 ν := ae_memLp_slice hH
  have hcell_lp : ∀ p : Fin (n + 1) × Fin (bdgSpaceCount n),
      MemLp (fun om ↦ (bdgDt T n * bdgDx n)⁻¹ * ∫ w in bdgAvgCell T n p.1 p.2, H w om ∂ν)
        2 μ := fun p ↦ by
    let B := bdgAvgCell T n p.1 p.2
    have hB_meas : MeasurableSet B := measurableSet_Ioc.prod measurableSet_Ioc
    have hB_fin : ν B ≠ ∞ := by rw [(bdgCell_vol hT n p.1 p.2).1]; exact ENNReal.ofReal_ne_top
    have h1B : MemLp (fun q : (ℝ × ℝ) × Ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) q.1) 2 (ν.prod μ) :=
      (memLp_indicator_const 2 hB_meas.nullMeasurableSet 1 (Or.inr hB_fin)).comp_fst μ
    have hintB : Integrable (fun q : (ℝ × ℝ) × Ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) q.1 * H q.1 q.2)
        (ν.prod μ) := h1B.integrable_mul hH
    have hmeas_Y : AEStronglyMeasurable
        (fun om ↦ (bdgDt T n * bdgDx n)⁻¹ * ∫ w in B, H w om ∂ν) μ := by
      refine (hintB.integral_prod_right.1.congr (.of_forall fun om ↦ ?_)).const_mul _
      rw [← integral_indicator hB_meas]
      refine integral_congr_ae (.of_forall fun w ↦ ?_)
      dsimp only
      by_cases hw : w ∈ B
      · rw [indicator_of_mem hw, indicator_of_mem hw, one_mul]
      · rw [indicator_of_notMem hw, indicator_of_notMem hw, zero_mul]
    refine (memLp_two_iff_integrable_sq hmeas_Y).mpr ?_
    have hdom : Integrable (fun om ↦ (bdgDt T n * bdgDx n)⁻¹ * ∫ w, H w om ^ 2 ∂ν) μ :=
      hH.integrable_sq.integral_prod_right.const_mul _
    refine hdom.mono' (hmeas_Y.pow 2) ?_
    filter_upwards [hslice] with om hom
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
    have hcs := sq_setIntegral_le_mul_setIntegral_sq hB_fin hom
    rw [Measure.real_def, (bdgCell_vol hT n p.1 p.2).1, ENNReal.toReal_ofReal hvol_pos.le] at hcs
    have hle1 : ∫ w in B, H w om ^ 2 ∂ν ≤ ∫ w, H w om ^ 2 ∂ν :=
      setIntegral_le_integral hom.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)
    have hsq : ((bdgDt T n * bdgDx n)⁻¹) ^ 2 * (∫ w in B, H w om ∂ν) ^ 2 ≤
        (bdgDt T n * bdgDx n)⁻¹ * ∫ w in B, H w om ^ 2 ∂ν := by
      have h1 : ((bdgDt T n * bdgDx n)⁻¹) ^ 2 * (∫ w in B, H w om ∂ν) ^ 2 ≤
          ((bdgDt T n * bdgDx n)⁻¹) ^ 2 * ((bdgDt T n * bdgDx n) * ∫ w in B, H w om ^ 2 ∂ν) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      exact h1.trans_eq (by field_simp [hvol_pos.ne'])
    exact hsq.trans (mul_le_mul_of_nonneg_left hle1 (inv_nonneg.mpr hvol_pos.le))
  have hmem : MemLp (Function.uncurry (shiftAvg T n H)) 2 (ν.prod μ) := by
    have heq : Function.uncurry (shiftAvg T n H) =
        fun q : (ℝ × ℝ) × Ω ↦ ∑ p : Fin (n + 1) × Fin (bdgSpaceCount n),
          (bdgOutCell T n p.1 p.2).indicator (fun _ ↦ (1 : ℝ)) q.1 *
            ((bdgDt T n * bdgDx n)⁻¹ * ∫ w in bdgAvgCell T n p.1 p.2, H w q.2 ∂ν) := by
      ext ⟨z, om⟩
      dsimp only [Function.uncurry, shiftAvg]
      rw [shiftAvgDet_eq_sum_indicator]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hm : z ∈ bdgOutCell T n p.1 p.2
      · rw [indicator_of_mem hm, indicator_of_mem hm, one_mul]
      · rw [indicator_of_notMem hm, indicator_of_notMem hm, zero_mul]
    rw [heq]
    refine memLp_finset_sum_fun Finset.univ fun p _ ↦ ?_
    have hmo : MeasurableSet (bdgOutCell T n p.1 p.2) := measurableSet_Ioc.prod measurableSet_Ioc
    have h1out : MemLp ((bdgOutCell T n p.1 p.2).indicator fun _ ↦ (1 : ℝ)) 2 ν :=
      memLp_indicator_const 2 hmo.nullMeasurableSet 1
        (Or.inr (by rw [(bdgCell_vol hT n p.1 p.2).2]; exact ENNReal.ofReal_ne_top))
    exact memLp_two_prod_mul h1out (hcell_lp p)
  refine ⟨hmem, ?_⟩
  change ∫ p, Function.uncurry (shiftAvg T n H) p ^ 2 ∂(ν.prod μ) ≤
    ∫ p, Function.uncurry H p ^ 2 ∂(ν.prod μ)
  rw [integral_prod_symm _ hmem.integrable_sq, integral_prod_symm _ hH.integrable_sq]
  refine integral_mono_ae hmem.integrable_sq.integral_prod_right
    hH.integrable_sq.integral_prod_right ?_
  filter_upwards [hslice] with om hom
  exact (shiftAvgDet_contraction hT n hom).2

private lemma integral_sq_sum_bdgOutCell {T : ℝ} (hT : 0 < T) (n : ℕ)
    (c : Fin (n + 1) × Fin (bdgSpaceCount n) → ℝ) :
    ∫ z, (∑ p : Fin (n + 1) × Fin (bdgSpaceCount n),
        (bdgOutCell T n p.1 p.2).indicator (fun _ ↦ c p) z) ^ 2 ∂posHalfLineSpaceTimeMeasure =
      ∑ p : Fin (n + 1) × Fin (bdgSpaceCount n), (bdgDt T n * bdgDx n) * (c p) ^ 2 := by
  let ν := posHalfLineSpaceTimeMeasure
  have hvol_pos : 0 < bdgDt T n * bdgDx n := mul_pos (bdgDt_pos hT n) (bdgDx_pos n)
  have hsq : ∀ z, (∑ p : Fin (n + 1) × Fin (bdgSpaceCount n),
        (bdgOutCell T n p.1 p.2).indicator (fun _ ↦ c p) z) ^ 2 =
      ∑ p : Fin (n + 1) × Fin (bdgSpaceCount n),
        (bdgOutCell T n p.1 p.2).indicator (fun _ ↦ (c p) ^ 2) z := fun z ↦ by
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_eq_single p]
    · by_cases hm : z ∈ bdgOutCell T n p.1 p.2
      · rw [indicator_of_mem hm, indicator_of_mem hm, sq]
      · rw [indicator_of_notMem hm, indicator_of_notMem hm, zero_mul]
    · intro q _ hqp
      by_cases hm : z ∈ bdgOutCell T n p.1 p.2
      · have hnot := Set.disjoint_left.mp (bdgOutCell_pairwiseDisjoint hT n hqp.symm) hm
        rw [indicator_of_mem hm, indicator_of_notMem hnot, mul_zero]
      · rw [indicator_of_notMem hm, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hsq]
  have hmo : ∀ p : Fin (n + 1) × Fin (bdgSpaceCount n),
      MeasurableSet (bdgOutCell T n p.1 p.2) := fun _ ↦ measurableSet_Ioc.prod measurableSet_Ioc
  rw [integral_finsetSum _ fun p _ ↦ (integrable_indicator_iff (hmo p)).mpr
    (integrableOn_const (by rw [(bdgCell_vol hT n p.1 p.2).2]; exact ENNReal.ofReal_ne_top))]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [integral_indicator (hmo p), setIntegral_const, smul_eq_mul, Measure.real_def,
    (bdgCell_vol hT n p.1 p.2).2, ENNReal.toReal_ofReal hvol_pos.le]

private lemma shiftAvg_tendsto_L2_predictable [IsProbabilityMeasure μ] {T : ℝ} (hT : 0 < T)
    {H : ℝ × ℝ → Ω → ℝ} (hH : IsLinePredictableWalshIntegrand μ ℱ T H) :
    Tendsto (fun n ↦ ∫ p, (shiftAvg T n H p.1 p.2 - H p.1 p.2) ^ 2
        ∂(posHalfLineSpaceTimeMeasure.prod μ)) atTop (𝓝 0) := by
  let ν := posHalfLineSpaceTimeMeasure
  let shiftLp : ℕ → Lp ℝ 2 (ν.prod μ) → (ℝ × ℝ) → Ω → ℝ :=
    fun n u ↦ shiftAvg T n (fun z om ↦ (u : (ℝ × ℝ) × Ω → ℝ) (z, om))
  have hshift_mem : ∀ n (u : Lp ℝ 2 (ν.prod μ)),
      MemLp (Function.uncurry (shiftLp n u)) 2 (ν.prod μ) ∧
      ∫ p, (shiftLp n u p.1 p.2) ^ 2 ∂(ν.prod μ) ≤ ∫ p, (u p) ^ 2 ∂(ν.prod μ) := fun n u ↦
    shiftAvg_contraction hT n (H := fun z om ↦ (u : (ℝ × ℝ) × Ω → ℝ) (z, om)) (Lp.memLp u)
  have hlin_u : ∀ n (u v : Lp ℝ 2 (ν.prod μ)),
      Function.uncurry (shiftLp n (u + v)) =ᵐ[ν.prod μ]
        fun p ↦ shiftLp n u p.1 p.2 + shiftLp n v p.1 p.2 := fun n u v ↦ by
    have hae := shiftAvg_ae_congr (T := T) n (H₁ := fun z om ↦ ((u + v : Lp ℝ 2 (ν.prod μ)) :
      (ℝ × ℝ) × Ω → ℝ) (z, om))
      (H₂ := fun z om ↦ (u : (ℝ × ℝ) × Ω → ℝ) (z, om) + (v : (ℝ × ℝ) × Ω → ℝ) (z, om))
      (Lp.coeFn_add u v)
    have hslice_u : ∀ᵐ om ∂μ, MemLp (fun w ↦ (u : (ℝ × ℝ) × Ω → ℝ) (w, om)) 2 ν :=
      ae_memLp_slice (Lp.memLp u)
    have hslice_v : ∀ᵐ om ∂μ, MemLp (fun w ↦ (v : (ℝ × ℝ) × Ω → ℝ) (w, om)) 2 ν :=
      ae_memLp_slice (Lp.memLp v)
    have hadd_om : ∀ᵐ om ∂μ, ∀ z,
        shiftAvgDet T n (fun w ↦ (u : (ℝ × ℝ) × Ω → ℝ) (w, om) +
          (v : (ℝ × ℝ) × Ω → ℝ) (w, om)) z =
        shiftLp n u z om + shiftLp n v z om := by
      filter_upwards [hslice_u, hslice_v] with om hu hv
      intro z
      dsimp only [shiftLp, shiftAvg]
      rw [shiftAvgDet_eq_sum_indicator, shiftAvgDet_eq_sum_indicator,
        shiftAvgDet_eq_sum_indicator, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hm : z ∈ bdgOutCell T n p.1 p.2
      · rw [indicator_of_mem hm, indicator_of_mem hm, indicator_of_mem hm, ← mul_add]
        congr 1
        have hfin : ν (bdgAvgCell T n p.1 p.2) ≠ ∞ := by
          rw [(bdgCell_vol hT n p.1 p.2).1]; exact ENNReal.ofReal_ne_top
        have hma : MeasurableSet (bdgAvgCell T n p.1 p.2) :=
          measurableSet_Ioc.prod measurableSet_Ioc
        have h1B : MemLp ((bdgAvgCell T n p.1 p.2).indicator fun _ ↦ (1 : ℝ)) 2 ν :=
          memLp_indicator_const 2 hma.nullMeasurableSet 1 (Or.inr hfin)
        have hiu : IntegrableOn (fun w ↦ (u : (ℝ × ℝ) × Ω → ℝ) (w, om))
            (bdgAvgCell T n p.1 p.2) ν := by
          rw [← integrable_indicator_iff hma]
          refine (h1B.integrable_mul hu).congr (.of_forall fun w ↦ ?_)
          dsimp only [Pi.mul_apply]
          by_cases hw : w ∈ bdgAvgCell T n p.1 p.2
          · rw [indicator_of_mem hw, indicator_of_mem hw, one_mul]
          · rw [indicator_of_notMem hw, indicator_of_notMem hw, zero_mul]
        have hiv : IntegrableOn (fun w ↦ (v : (ℝ × ℝ) × Ω → ℝ) (w, om))
            (bdgAvgCell T n p.1 p.2) ν := by
          rw [← integrable_indicator_iff hma]
          refine (h1B.integrable_mul hv).congr (.of_forall fun w ↦ ?_)
          dsimp only [Pi.mul_apply]
          by_cases hw : w ∈ bdgAvgCell T n p.1 p.2
          · rw [indicator_of_mem hw, indicator_of_mem hw, one_mul]
          · rw [indicator_of_notMem hw, indicator_of_notMem hw, zero_mul]
        exact integral_add hiu hiv
      · rw [indicator_of_notMem hm, indicator_of_notMem hm, indicator_of_notMem hm, add_zero]
    filter_upwards [hae, Measure.quasiMeasurePreserving_snd.ae hadd_om] with p h1 h2
    exact h1.trans (h2 p.1)
  have hsmul_u : ∀ n (c : ℝ) (u : Lp ℝ 2 (ν.prod μ)),
      Function.uncurry (shiftLp n (c • u)) =ᵐ[ν.prod μ]
        fun p ↦ c * shiftLp n u p.1 p.2 := fun n c u ↦ by
    have hae := shiftAvg_ae_congr (T := T) n (H₁ := fun z om ↦ ((c • u : Lp ℝ 2 (ν.prod μ)) :
      (ℝ × ℝ) × Ω → ℝ) (z, om))
      (H₂ := fun z om ↦ c * (u : (ℝ × ℝ) × Ω → ℝ) (z, om))
      (Lp.coeFn_smul c u)
    filter_upwards [hae] with p h1
    refine h1.trans ?_
    dsimp only [Function.uncurry, shiftLp, shiftAvg]
    rw [shiftAvgDet_eq_sum_indicator, shiftAvgDet_eq_sum_indicator, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hm : p.1 ∈ bdgOutCell T n q.1 q.2
    · rw [indicator_of_mem hm, indicator_of_mem hm, integral_const_mul]; ring
    · rw [indicator_of_notMem hm, indicator_of_notMem hm, mul_zero]
  let C_set : Set (Lp ℝ 2 (ν.prod μ)) :=
    {u | Tendsto (fun n ↦ ∫ p, (shiftLp n u p.1 p.2 - u p) ^ 2 ∂(ν.prod μ)) atTop (𝓝 0)}
  let C_sub : Submodule ℝ (Lp ℝ 2 (ν.prod μ)) :=
    { carrier := C_set
      zero_mem' := by
        have h0 : ∀ n, ∫ p, (shiftLp n 0 p.1 p.2 - (0 : Lp ℝ 2 (ν.prod μ)) p) ^ 2
            ∂(ν.prod μ) = 0 := fun n ↦ by
          have hae := shiftAvg_ae_congr (T := T) n
            (H₁ := fun z om ↦ ((0 : Lp ℝ 2 (ν.prod μ)) : (ℝ × ℝ) × Ω → ℝ) (z, om))
            (H₂ := fun _ _ ↦ (0 : ℝ)) (Lp.coeFn_zero ℝ 2 (ν.prod μ))
          have hzero : ∀ p : (ℝ × ℝ) × Ω, shiftAvg T n (fun _ _ ↦ (0 : ℝ)) p.1 p.2 = 0 := fun p ↦ by
            dsimp only [shiftAvg]; rw [shiftAvgDet_eq_sum_indicator]
            exact Finset.sum_eq_zero fun q _ ↦ by
              by_cases hm : p.1 ∈ bdgOutCell T n q.1 q.2
              · rw [indicator_of_mem hm, integral_zero, mul_zero]
              · rw [indicator_of_notMem hm]
          have hcongr : (fun p ↦ (shiftLp n 0 p.1 p.2 - (0 : Lp ℝ 2 (ν.prod μ)) p) ^ 2) =ᵐ[ν.prod μ]
              fun _ ↦ (0 : ℝ) := by
            filter_upwards [hae, Lp.coeFn_zero ℝ 2 (ν.prod μ)] with p h1 h2
            dsimp only [Function.uncurry, shiftLp] at h1 ⊢
            rw [h1, hzero p, h2]; simp
          rw [integral_congr_ae hcongr, integral_zero]
        change Tendsto (fun n ↦ ∫ p, (shiftLp n 0 p.1 p.2 - (0 : Lp ℝ 2 (ν.prod μ)) p) ^ 2
          ∂(ν.prod μ)) atTop (𝓝 0)
        simp_rw [h0]; exact tendsto_const_nhds
      add_mem' := fun {u v} hu hv ↦ by
        refine squeeze_zero (fun n ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
          (by simpa using (hu.const_mul 2).add (hv.const_mul 2))
        have h1 : ∫ p, (shiftLp n (u + v) p.1 p.2 - (u + v) p) ^ 2 ∂(ν.prod μ) =
            ∫ p, ((shiftLp n u p.1 p.2 - u p) + (shiftLp n v p.1 p.2 - v p)) ^ 2 ∂(ν.prod μ) := by
          refine integral_congr_ae ?_
          filter_upwards [hlin_u n u v, Lp.coeFn_add u v] with p h1 h2
          dsimp only [Function.uncurry] at h1
          rw [h1, h2, Pi.add_apply]; ring
        rw [h1]
        have hiu : Integrable (fun p ↦ (shiftLp n u p.1 p.2 - u p) ^ 2) (ν.prod μ) :=
          ((hshift_mem n u).1.sub (Lp.memLp u)).integrable_sq
        have hiv : Integrable (fun p ↦ (shiftLp n v p.1 p.2 - v p) ^ 2) (ν.prod μ) :=
          ((hshift_mem n v).1.sub (Lp.memLp v)).integrable_sq
        have hiuv : Integrable
            (fun p ↦ ((shiftLp n u p.1 p.2 - u p) + (shiftLp n v p.1 p.2 - v p)) ^ 2)
            (ν.prod μ) :=
          (((hshift_mem n u).1.sub (Lp.memLp u)).add
            ((hshift_mem n v).1.sub (Lp.memLp v))).integrable_sq
        calc ∫ p, ((shiftLp n u p.1 p.2 - u p) + (shiftLp n v p.1 p.2 - v p)) ^ 2 ∂(ν.prod μ)
            ≤ ∫ p, (2 * (shiftLp n u p.1 p.2 - u p) ^ 2 +
                2 * (shiftLp n v p.1 p.2 - v p) ^ 2) ∂(ν.prod μ) :=
              integral_mono hiuv ((hiu.const_mul 2).add (hiv.const_mul 2)) fun p ↦ by
                nlinarith [sq_nonneg ((shiftLp n u p.1 p.2 - u p) - (shiftLp n v p.1 p.2 - v p))]
          _ = 2 * ∫ p, (shiftLp n u p.1 p.2 - u p) ^ 2 ∂(ν.prod μ) +
              2 * ∫ p, (shiftLp n v p.1 p.2 - v p) ^ 2 ∂(ν.prod μ) := by
              rw [integral_add (hiu.const_mul 2) (hiv.const_mul 2),
                integral_const_mul, integral_const_mul]
      smul_mem' := fun c {u} hu ↦ by
        have heq : ∀ n, ∫ p, (shiftLp n (c • u) p.1 p.2 - (c • u) p) ^ 2 ∂(ν.prod μ) =
            c ^ 2 * ∫ p, (shiftLp n u p.1 p.2 - u p) ^ 2 ∂(ν.prod μ) := fun n ↦ by
          rw [← integral_const_mul]
          refine integral_congr_ae ?_
          filter_upwards [hsmul_u n c u, Lp.coeFn_smul c u] with p h1 h2
          dsimp only [Function.uncurry] at h1
          rw [h1, h2, Pi.smul_apply, smul_eq_mul]; ring
        change Tendsto (fun n ↦ ∫ p, (shiftLp n (c • u) p.1 p.2 - (c • u) p) ^ 2
          ∂(ν.prod μ)) atTop (𝓝 0)
        simp_rw [heq]
        simpa using hu.const_mul (c ^ 2) }
  have hC_closed : IsClosed (C_sub : Set (Lp ℝ 2 (ν.prod μ))) := by
    rw [← closure_subset_iff_isClosed]
    intro u hu
    change Tendsto (fun n ↦ ∫ p, (shiftLp n u p.1 p.2 - u p) ^ 2 ∂(ν.prod μ)) atTop (𝓝 0)
    rw [Metric.tendsto_atTop]
    intro ε hε
    let η : ℝ := Real.sqrt (ε / 10)
    have hη_pos : 0 < η := Real.sqrt_pos.mpr (by positivity)
    have hη_sq : 9 * η ^ 2 < ε := by
      have hsq : η ^ 2 = ε / 10 := Real.sq_sqrt (by positivity)
      linarith
    obtain ⟨v, hv_mem, hdist⟩ := Metric.mem_closure_iff.mp hu η hη_pos
    have huv_sq : ∫ p, (u p - v p) ^ 2 ∂(ν.prod μ) < η ^ 2 := by
      have hnorm : ‖u - v‖ < η := by rwa [dist_eq_norm] at hdist
      have hsq_eq : ∫ p, (u p - v p) ^ 2 ∂(ν.prod μ) = ‖u - v‖ ^ 2 := by
        rw [lp_norm_sq_eq_integral_sq]
        exact integral_congr_ae ((Lp.coeFn_sub u v).mono fun p hp ↦ by dsimp only; rw [hp]; rfl)
      rw [hsq_eq]
      exact pow_lt_pow_left₀ hnorm (norm_nonneg _) (by norm_num)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hv_mem) (η ^ 2) (sq_pos_of_pos hη_pos)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    have hmid : ∫ p, (shiftLp n v p.1 p.2 - v p) ^ 2 ∂(ν.prod μ) < η ^ 2 := by
      have hlt := hN n hn
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hlt
    have hSdiff : ∫ p, (shiftLp n (u - v) p.1 p.2) ^ 2 ∂(ν.prod μ) ≤
        ∫ p, (u p - v p) ^ 2 ∂(ν.prod μ) := by
      have hcon := (hshift_mem n (u - v)).2
      refine hcon.trans_eq ?_
      exact integral_congr_ae ((Lp.coeFn_sub u v).mono fun p hp ↦ by dsimp only; rw [hp]; rfl)
    have hsub_ae : Function.uncurry (shiftLp n u) =ᵐ[ν.prod μ]
        fun p ↦ shiftLp n (u - v) p.1 p.2 + shiftLp n v p.1 p.2 := by
      have heq_u : u = (u - v) + v := (sub_add_cancel u v).symm
      simpa [← heq_u] using hlin_u n (u - v) v
    have h1 : ∫ p, (shiftLp n u p.1 p.2 - u p) ^ 2 ∂(ν.prod μ) ≤
        3 * ∫ p, (shiftLp n (u - v) p.1 p.2) ^ 2 ∂(ν.prod μ) +
        3 * ∫ p, (shiftLp n v p.1 p.2 - v p) ^ 2 ∂(ν.prod μ) +
        3 * ∫ p, (u p - v p) ^ 2 ∂(ν.prod μ) := by
      have hi1 : Integrable (fun p ↦ (shiftLp n u p.1 p.2 - u p) ^ 2) (ν.prod μ) :=
        ((hshift_mem n u).1.sub (Lp.memLp u)).integrable_sq
      have hi2 : Integrable (fun p ↦ 3 * (shiftLp n (u - v) p.1 p.2) ^ 2) (ν.prod μ) :=
        (hshift_mem n (u - v)).1.integrable_sq.const_mul 3
      have hi3 : Integrable (fun p ↦ 3 * (shiftLp n v p.1 p.2 - v p) ^ 2) (ν.prod μ) :=
        ((hshift_mem n v).1.sub (Lp.memLp v)).integrable_sq.const_mul 3
      have hi4 : Integrable (fun p ↦ 3 * (u p - v p) ^ 2) (ν.prod μ) :=
        ((Lp.memLp u).sub (Lp.memLp v)).integrable_sq.const_mul 3
      calc ∫ p, (shiftLp n u p.1 p.2 - u p) ^ 2 ∂(ν.prod μ)
          ≤ ∫ p, (3 * (shiftLp n (u - v) p.1 p.2) ^ 2 +
              3 * (shiftLp n v p.1 p.2 - v p) ^ 2 + 3 * (u p - v p) ^ 2) ∂(ν.prod μ) := by
            refine integral_mono_ae hi1 ((hi2.add hi3).add hi4) ?_
            filter_upwards [hsub_ae] with p hp
            dsimp only [Function.uncurry] at hp
            rw [hp]
            nlinarith [sq_nonneg (shiftLp n (u - v) p.1 p.2 - (shiftLp n v p.1 p.2 - v p)),
              sq_nonneg (shiftLp n (u - v) p.1 p.2 + (u p - v p)),
              sq_nonneg ((shiftLp n v p.1 p.2 - v p) + (u p - v p))]
        _ = 3 * ∫ p, (shiftLp n (u - v) p.1 p.2) ^ 2 ∂(ν.prod μ) +
            3 * ∫ p, (shiftLp n v p.1 p.2 - v p) ^ 2 ∂(ν.prod μ) +
            3 * ∫ p, (u p - v p) ^ 2 ∂(ν.prod μ) := by
            have hi23 : Integrable (fun p ↦ 3 * (shiftLp n (u - v) p.1 p.2) ^ 2 +
                3 * (shiftLp n v p.1 p.2 - v p) ^ 2) (ν.prod μ) := hi2.add hi3
            rw [integral_add hi23 hi4, integral_add hi2 hi3,
              integral_const_mul, integral_const_mul, integral_const_mul]
    linarith
  have hgen :
      {u : Lp ℝ 2 (ν.prod μ) |
        (∃ (ψ : ℝ × ℝ → ℝ) (_ : MemLp ψ 2 ν)
          (h_lp : MemLp (fun p : (ℝ × ℝ) × Ω ↦ ψ p.1) 2 (ν.prod μ)),
          (∀ z : ℝ × ℝ, z.1 ∉ Ioc 0 T → ψ z = 0) ∧ u = h_lp.toLp _) ∨
        ∃ (a b : ℝ) (φ : ℝ → ℝ) (Y : Ω → ℝ)
          (h_lp : MemLp (fun p : (ℝ × ℝ) × Ω ↦
            if a < p.1.1 ∧ p.1.1 ≤ b then φ p.1.2 * Y p.2 else 0) 2 (ν.prod μ)),
          0 ≤ a ∧ a ≤ b ∧ b ≤ T ∧ MemLp φ 2 (volume : Measure ℝ) ∧
            Measurable[ℱ a] Y ∧ MemLp Y ⊤ μ ∧ u = h_lp.toLp _} ⊆
      (C_sub : Set (Lp ℝ 2 (ν.prod μ))) := by
    rintro u (⟨ψ, hψ_lp, h_lp, hsupp, rfl⟩ |
      ⟨a, b, φ, Y, h_lp, ha, hab, hbT, hφ_lp, _, hY_top, rfl⟩)
    · have heq : ∀ n, ∫ p, (shiftLp n (h_lp.toLp _) p.1 p.2 - h_lp.toLp _ p) ^ 2 ∂(ν.prod μ) =
          ∫ z, (shiftAvgDet T n ψ z - ψ z) ^ 2 ∂ν := fun n ↦ by
        have hae := shiftAvg_ae_congr (T := T) n
          (H₁ := fun z om ↦ (h_lp.toLp _ : (ℝ × ℝ) × Ω → ℝ) (z, om))
          (H₂ := fun z _ ↦ ψ z) h_lp.coeFn_toLp
        have h1 : ∫ p, (shiftLp n (h_lp.toLp _) p.1 p.2 - h_lp.toLp _ p) ^ 2 ∂(ν.prod μ) =
            ∫ p, (shiftAvgDet T n ψ p.1 - ψ p.1) ^ 2 * (1 : ℝ) ∂(ν.prod μ) := by
          refine integral_congr_ae ?_
          filter_upwards [hae, h_lp.coeFn_toLp] with p h1 h2
          dsimp only [Function.uncurry, shiftLp, shiftAvg] at h1 ⊢
          rw [h1, h2, mul_one]
        rw [h1, integral_prod_mul (f := fun z ↦ (shiftAvgDet T n ψ z - ψ z) ^ 2)
          (g := fun _ : Ω ↦ (1 : ℝ))]
        simp
      change Tendsto (fun n ↦ ∫ p, (shiftLp n (h_lp.toLp _) p.1 p.2 - h_lp.toLp _ p) ^ 2
        ∂(ν.prod μ)) atTop (𝓝 0)
      simp_rw [heq]
      exact shiftAvgDet_tendsto_L2 hT hψ_lp hsupp
    · let ψ : ℝ × ℝ → ℝ := fun z ↦ if a < z.1 ∧ z.1 ≤ b then φ z.2 else 0
      have hψ_supp : ∀ z : ℝ × ℝ, z.1 ∉ Ioc 0 T → ψ z = 0 := fun z hz ↦ by
        dsimp only [ψ]
        exact ite_eq_right fun h ↦ hz ⟨lt_of_le_of_lt ha h.1, h.2.trans hbT⟩
      have hψ_lp : MemLp ψ 2 ν := by
        have h1 : MemLp ((Ioc a b).indicator fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Ioi 0)) := by
          refine memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet 1 (Or.inr ?_)
          rw [Measure.restrict_apply measurableSet_Ioc,
            inter_eq_self_of_subset_left (show Ioc a b ⊆ Ioi 0 from
              fun x hx ↦ lt_of_le_of_lt ha hx.1), Real.volume_Ioc]
          exact ENNReal.ofReal_ne_top
        have hmul := memLp_two_prod_mul h1 hφ_lp
        have heq_ψ : (fun z : ℝ × ℝ ↦ (Ioc a b).indicator (fun _ ↦ (1 : ℝ)) z.1 * φ z.2) = ψ := by
          ext z; dsimp only [ψ]
          by_cases h : a < z.1 ∧ z.1 ≤ b
          · have hm : z.1 ∈ Ioc a b := h
            simp [h, hm]
          · have hm : z.1 ∉ Ioc a b := h
            simp [h, hm]
        dsimp only [ν]
        rw [posHalfLineSpaceTimeMeasure_def]
        exact heq_ψ ▸ hmul
      have hY2 : MemLp Y 2 μ := hY_top.mono_exponent le_top
      have heq : ∀ n, ∫ p, (shiftLp n (h_lp.toLp _) p.1 p.2 - h_lp.toLp _ p) ^ 2 ∂(ν.prod μ) =
          (∫ z, (shiftAvgDet T n ψ z - ψ z) ^ 2 ∂ν) * ∫ om, Y om ^ 2 ∂μ := fun n ↦ by
        have hH2 : ∀ p : (ℝ × ℝ) × Ω,
            ψ p.1 * Y p.2 = if a < p.1.1 ∧ p.1.1 ≤ b then φ p.1.2 * Y p.2 else 0 := fun p ↦ by
          dsimp only [ψ]; split_ifs <;> ring
        have hae := shiftAvg_ae_congr (T := T) n
          (H₁ := fun z om ↦ (h_lp.toLp _ : (ℝ × ℝ) × Ω → ℝ) (z, om))
          (H₂ := fun z om ↦ ψ z * Y om)
          (h_lp.coeFn_toLp.mono fun p hp ↦ by
            dsimp only [Function.uncurry]; rw [hp]; dsimp only; exact (hH2 p).symm)
        have hpull : ∀ z om, shiftAvg T n (fun w om' ↦ ψ w * Y om') z om =
            shiftAvgDet T n ψ z * Y om := fun z om ↦ by
          dsimp only [shiftAvg]
          rw [shiftAvgDet_eq_sum_indicator, shiftAvgDet_eq_sum_indicator, Finset.sum_mul]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          by_cases hm : z ∈ bdgOutCell T n q.1 q.2
          · rw [indicator_of_mem hm, indicator_of_mem hm, integral_mul_const]; ring
          · rw [indicator_of_notMem hm, indicator_of_notMem hm, zero_mul]
        have h1 : ∫ p, (shiftLp n (h_lp.toLp _) p.1 p.2 - h_lp.toLp _ p) ^ 2 ∂(ν.prod μ) =
            ∫ p, (shiftAvgDet T n ψ p.1 - ψ p.1) ^ 2 * Y p.2 ^ 2 ∂(ν.prod μ) := by
          refine integral_congr_ae ?_
          filter_upwards [hae, h_lp.coeFn_toLp] with p h1 h2
          dsimp only [Function.uncurry, shiftLp] at h1 ⊢
          rw [h1, hpull, h2, ← hH2 p]; ring
        rw [h1, integral_prod_mul (f := fun z ↦ (shiftAvgDet T n ψ z - ψ z) ^ 2)
          (g := fun om ↦ Y om ^ 2)]
      change Tendsto (fun n ↦ ∫ p, (shiftLp n (h_lp.toLp _) p.1 p.2 - h_lp.toLp _ p) ^ 2
        ∂(ν.prod μ)) atTop (𝓝 0)
      simp_rw [heq]
      simpa using (shiftAvgDet_tendsto_L2 hT hψ_lp hψ_supp).mul_const (∫ om, Y om ^ 2 ∂μ)
  have hsub : lineWalshPredictableSubspace μ ℱ T ≤ C_sub := by
    rw [lineWalshPredictableSubspace_def]
    exact Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr hgen) hC_closed
  rcases hH with ⟨hH_lp, hH_mem⟩
  have htend_u : Tendsto (fun n ↦ ∫ p, (shiftLp n (hH_lp.toLp (Function.uncurry H)) p.1 p.2 -
      (hH_lp.toLp (Function.uncurry H) : (ℝ × ℝ) × Ω → ℝ) p) ^ 2 ∂(ν.prod μ)) atTop (𝓝 0) :=
    hsub hH_mem
  refine htend_u.congr fun n ↦ ?_
  have hae := shiftAvg_ae_congr (T := T) n
    (H₁ := fun z om ↦ (hH_lp.toLp (Function.uncurry H) : (ℝ × ℝ) × Ω → ℝ) (z, om))
    (H₂ := H) hH_lp.coeFn_toLp
  refine integral_congr_ae ?_
  filter_upwards [hae, hH_lp.coeFn_toLp] with p h1 h2
  dsimp only [Function.uncurry, shiftLp] at h1 h2 ⊢
  rw [h1, h2]

/-- **General Walsh Burkholder–Davis–Gundy $L^{2m}$ Inequality**: for every $m \ge 1$ and every
predictable Walsh integrand $H \in \mathcal{P}_T$ with $\mathbb{E}[(\int H^2\,d\nu)^m] < \infty$,
the Walsh integral $J(H)$ lies in $L^{2m}(\mu)$ and satisfies
$\mathbb{E}[J(H)^{2m}] \le C_m\,\mathbb{E}[(\int H^2\,d\nu)^m]$. -/
theorem walsh_integral_bdg_moment [IsProbabilityMeasure μ]
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) {m : ℕ} (hm : 1 ≤ m)
    {H : ℝ × ℝ → Ω → ℝ} (hH : IsLinePredictableWalshIntegrand μ ℱ T H)
    (hH_mom : Integrable (fun om ↦ (∫ z, (H z om) ^ 2 ∂posHalfLineSpaceTimeMeasure) ^ m) μ) :
    MemLp (J H) ((2 * m : ℕ) : ℝ≥0∞) μ ∧
      ∫ om, (J H om) ^ (2 * m) ∂μ ≤
        walshBdgConst m *
          ∫ om, (∫ z, (H z om) ^ 2 ∂posHalfLineSpaceTimeMeasure) ^ m ∂μ := by
  let ν := posHalfLineSpaceTimeMeasure
  have hm2_pos : (0 : ℝ) < (2 * m : ℕ) := by positivity
  have hm2_ne : ((2 * m : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
  have hm2_top : ((2 * m : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  by_cases hT : 0 < T
  · -- Construct quantized finite-range step approximations H'_n → H in L²(ν × μ)
    have hstep_exists : ∀ n : ℕ, ∃ H' : ℝ × ℝ → Ω → ℝ,
        IsLinePredictableWalshIntegrand μ ℱ T H' ∧
        MemLp (J H') ((2 * m : ℕ) : ℝ≥0∞) μ ∧
        (∫ om, (J H' om) ^ (2 * m) ∂μ ≤
          walshBdgConst m * ∫ om, (∫ z, (H z om) ^ 2 ∂ν) ^ m ∂μ) ∧
        (∫ p, (H' p.1 p.2 - shiftAvg T n H p.1 p.2) ^ 2 ∂(ν.prod μ) ≤
          ((n + 1 : ℝ))⁻¹) := by
      intro n
      have hdt : 0 < bdgDt T n := bdgDt_pos hT n
      have hdx : 0 < bdgDx n := bdgDx_pos n
      have hvol_pos : 0 < bdgDt T n * bdgDx n := mul_pos hdt hdx
      let t_n : Fin (n + 2) → ℝ := fun i ↦ bdgTPt T n (i.val + 1)
      have ht0 : 0 ≤ t_n 0 := bdgTPt_nonneg hT n 1
      have ht_mono : ∀ k : Fin (n + 1), t_n k.castSucc ≤ t_n k.succ := fun k ↦
        bdgTPt_mono hT n (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
      have htT : t_n (Fin.last (n + 1)) ≤ T := (bdgTPt_last n).le
      let φ_n : Fin (bdgSpaceCount n) → ℝ → ℝ := fun j y ↦
        (Ioc (bdgXPt n j.val) (bdgXPt n (j.val + 1))).indicator (fun _ ↦ (1 : ℝ)) y
      have hφ_lp : ∀ j, MemLp (φ_n j) 2 (volume : Measure ℝ) := fun j ↦
        memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet 1
          (Or.inr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
      have hφ_orth : ∀ i j : Fin (bdgSpaceCount n), i ≠ j → ∫ y, φ_n i y * φ_n j y = 0 := by
        intro i j hij
        refine integral_eq_zero_of_ae (.of_forall fun y ↦ ?_)
        dsimp only [φ_n, Pi.zero_apply]
        by_cases hi : y ∈ Ioc (bdgXPt n i.val) (bdgXPt n (i.val + 1))
        · have hj := Set.disjoint_left.mp (bdgXPt_Ioc_disjoint n hij) hi
          rw [indicator_of_mem hi, indicator_of_notMem hj, mul_zero]
        · rw [indicator_of_notMem hi, zero_mul]
      have hcell_raw : ∀ (k : Fin (n + 1)) (j : Fin (bdgSpaceCount n)),
          ∃ Z : Ω → ℝ, Measurable[ℱ (t_n k.castSucc)] Z ∧
            (fun om ↦ (bdgDt T n * bdgDx n)⁻¹ * ∫ w in bdgAvgCell T n k j, H w om ∂ν) =ᵐ[μ] Z ∧
            MemLp Z 2 μ := fun k j ↦ by
        have hka : 0 ≤ bdgTPt T n k.val := bdgTPt_nonneg hT n k.val
        obtain ⟨Z₀, hZ₀m, hZ₀e⟩ := adapted_setIntegral_of_predictable
          (c := bdgXPt n j.val) (d := bdgXPt n (j.val + 1)) hka le_rfl hH
        let Z : Ω → ℝ := fun om ↦ (bdgDt T n * bdgDx n)⁻¹ * Z₀ om
        have hZm : Measurable[ℱ (t_n k.castSucc)] Z := measurable_const.mul hZ₀m
        have hZe : (fun om ↦ (bdgDt T n * bdgDx n)⁻¹ *
            ∫ w in bdgAvgCell T n k j, H w om ∂ν) =ᵐ[μ] Z :=
          hZ₀e.mono fun om hom ↦ by
            have hom' : ∫ w in bdgAvgCell T n k j, H w om ∂ν = Z₀ om := hom
            dsimp only [Z]; rw [hom']
        have hslice : ∀ᵐ om ∂μ, MemLp (fun w ↦ H w om) 2 ν := ae_memLp_slice hH.memLp
        have hZ_lp : MemLp Z 2 μ := by
          refine (memLp_two_iff_integrable_sq
            (hZm.mono (ℱ.le _) le_rfl).aestronglyMeasurable).mpr ?_
          have hdom : Integrable (fun om ↦ (bdgDt T n * bdgDx n)⁻¹ * ∫ w, H w om ^ 2 ∂ν) μ :=
            hH.memLp.integrable_sq.integral_prod_right.const_mul _
          refine hdom.mono' ((hZm.mono (ℱ.le _) le_rfl).pow_const 2).aestronglyMeasurable ?_
          filter_upwards [hslice, hZe] with om hom hze
          rw [← hze, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
          have hfin : ν (bdgAvgCell T n k j) ≠ ∞ := by
            rw [(bdgCell_vol hT n k j).1]; exact ENNReal.ofReal_ne_top
          have hcs := sq_setIntegral_le_mul_setIntegral_sq hfin hom
          rw [Measure.real_def, (bdgCell_vol hT n k j).1, ENNReal.toReal_ofReal hvol_pos.le] at hcs
          have hle1 : ∫ w in bdgAvgCell T n k j, H w om ^ 2 ∂ν ≤ ∫ w, H w om ^ 2 ∂ν :=
            setIntegral_le_integral hom.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)
          have hsq : ((bdgDt T n * bdgDx n)⁻¹) ^ 2 *
              (∫ w in bdgAvgCell T n k j, H w om ∂ν) ^ 2 ≤
              (bdgDt T n * bdgDx n)⁻¹ * ∫ w in bdgAvgCell T n k j, H w om ^ 2 ∂ν := by
            have h1 := mul_le_mul_of_nonneg_left hcs (sq_nonneg (bdgDt T n * bdgDx n)⁻¹)
            exact h1.trans_eq (by field_simp [hvol_pos.ne'])
          exact hsq.trans (mul_le_mul_of_nonneg_left hle1 (inv_nonneg.mpr hvol_pos.le))
        exact ⟨Z, hZm, hZe, hZ_lp⟩
      choose Z hZm hZe hZlp using hcell_raw
      let ε_cell : ℝ :=
        ((n + 1 : ℝ) * (((n + 1) * bdgSpaceCount n : ℕ) : ℝ) * (bdgDt T n * bdgDx n))⁻¹
      have hsc_pos : 0 < bdgSpaceCount n := bdgSpaceCount_pos n
      have hε_cell_pos : 0 < ε_cell := by
        dsimp only [ε_cell]; positivity
      have hM_exists : ∀ (k : Fin (n + 1)) (j : Fin (bdgSpaceCount n)),
          ∃ M : ℕ, ∫ om, (truncQuantize M (Z k j om) - Z k j om) ^ 2 ∂μ ≤ ε_cell := fun k j ↦
        exists_quantize_approx_L2 ((hZm k j).mono (ℱ.le _) le_rfl) (hZlp k j) hε_cell_pos
      choose M hM using hM_exists
      let Y : Fin (n + 1) → Fin (bdgSpaceCount n) → Ω → ℝ := fun k j om ↦
        truncQuantize (M k j) (Z k j om)
      have hY_meas : ∀ k j, Measurable[ℱ (t_n k.castSucc)] (Y k j) := fun k j ↦
        (measurable_truncQuantize (M k j)).comp (hZm k j)
      have hY_fin : ∀ k j, ∃ S : Finset ℝ, ∀ om, Y k j om ∈ S := fun k j ↦ by
        obtain ⟨S, hS⟩ := truncQuantize_mem_finset (M k j)
        exact ⟨S, fun om ↦ hS (Z k j om)⟩
      obtain ⟨hH'_pred, hJH'_mem, hJH'_bdg⟩ :=
        walsh_bdg_step_finite_range hJ hm ht0 ht_mono htT hφ_lp hφ_orth hY_meas hY_fin
      let H' : ℝ × ℝ → Ω → ℝ := fun z om ↦
        ∑ k : Fin (n + 1), ∑ j : Fin (bdgSpaceCount n),
          if t_n k.castSucc < z.1 ∧ z.1 ≤ t_n k.succ then φ_n j z.2 * Y k j om else 0
      have hH'_ind : ∀ z om, H' z om =
          ∑ p : Fin (n + 1) × Fin (bdgSpaceCount n),
            (bdgOutCell T n p.1 p.2).indicator (fun _ ↦ Y p.1 p.2 om) z := fun z om ↦ by
        dsimp only [H']
        rw [← Fintype.sum_prod_type']
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        by_cases h1 : t_n p.1.castSucc < z.1 ∧ z.1 ≤ t_n p.1.succ
        · rw [ite_eq_left h1]; dsimp only [φ_n]
          by_cases h2 : z.2 ∈ Ioc (bdgXPt n p.2.val) (bdgXPt n (p.2.val + 1))
          · have hm : z ∈ bdgOutCell T n p.1 p.2 := ⟨h1, h2⟩
            rw [indicator_of_mem h2, one_mul, indicator_of_mem hm]
          · have hm : z ∉ bdgOutCell T n p.1 p.2 := fun h ↦ h2 h.2
            rw [indicator_of_notMem h2, zero_mul, indicator_of_notMem hm]
        · have hm : z ∉ bdgOutCell T n p.1 p.2 := fun h ↦ h1 h.1
          rw [ite_eq_right h1, indicator_of_notMem hm]
      have hae_Z : ∀ᵐ om ∂μ, ∀ (k : Fin (n + 1)) (j : Fin (bdgSpaceCount n)),
          (bdgDt T n * bdgDx n)⁻¹ * ∫ w in bdgAvgCell T n k j, H w om ∂ν = Z k j om := by
        rw [ae_all_iff]; intro k; rw [ae_all_iff]; intro j; exact hZe k j
      have hslice : ∀ᵐ om ∂μ, MemLp (fun w ↦ H w om) 2 ν := ae_memLp_slice hH.memLp
      have hH'_int_z : ∀ om, ∫ z, (H' z om) ^ 2 ∂ν =
          ∑ p : Fin (n + 1) × Fin (bdgSpaceCount n),
            (bdgDt T n * bdgDx n) * (Y p.1 p.2 om) ^ 2 := fun om ↦ by
        simp_rw [hH'_ind]
        exact integral_sq_sum_bdgOutCell hT n (fun p ↦ Y p.1 p.2 om)
      have hH'_mom_le : ∫ om, (∫ z, (H' z om) ^ 2 ∂ν) ^ m ∂μ ≤
          ∫ om, (∫ z, (H z om) ^ 2 ∂ν) ^ m ∂μ := by
        have hH'_meas_m : Measurable (fun om ↦ (∫ z, (H' z om) ^ 2 ∂ν) ^ m) := by
          simp_rw [hH'_int_z]
          exact (Finset.measurable_sum Finset.univ fun p _ ↦
            measurable_const.mul (((hY_meas p.1 p.2).mono (ℱ.le _) le_rfl).pow_const 2)).pow_const m
        have hH'_ae_le : ∀ᵐ om ∂μ, (∫ z, (H' z om) ^ 2 ∂ν) ^ m ≤
            (∫ z, (H z om) ^ 2 ∂ν) ^ m := by
          filter_upwards [hae_Z, hslice] with om homZ homH
          refine pow_le_pow_left₀ (integral_nonneg fun _ ↦ sq_nonneg _) ?_ m
          have h1 : ∫ z, (H' z om) ^ 2 ∂ν ≤ ∫ z, (shiftAvg T n H z om) ^ 2 ∂ν := by
            have hS_eq : ∀ z, shiftAvg T n H z om =
                ∑ p : Fin (n + 1) × Fin (bdgSpaceCount n),
                  (bdgOutCell T n p.1 p.2).indicator (fun _ ↦ Z p.1 p.2 om) z := fun z ↦ by
              dsimp only [shiftAvg]; rw [shiftAvgDet_eq_sum_indicator]
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              by_cases hm : z ∈ bdgOutCell T n p.1 p.2
              · rw [indicator_of_mem hm, indicator_of_mem hm, homZ p.1 p.2]
              · rw [indicator_of_notMem hm, indicator_of_notMem hm]
            have hS_int : ∫ z, (shiftAvg T n H z om) ^ 2 ∂ν =
                ∑ p : Fin (n + 1) × Fin (bdgSpaceCount n),
                  (bdgDt T n * bdgDx n) * (Z p.1 p.2 om) ^ 2 := by
              simp_rw [hS_eq]
              exact integral_sq_sum_bdgOutCell hT n (fun p ↦ Z p.1 p.2 om)
            rw [hH'_int_z, hS_int]
            refine Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left ?_ hvol_pos.le
            have hle := pow_le_pow_left₀ (abs_nonneg _)
              (abs_truncQuantize_le (M p.1 p.2) (Z p.1 p.2 om)) 2
            rwa [sq_abs, sq_abs] at hle
          exact h1.trans (shiftAvgDet_contraction hT n homH).2
        have hH'_mom_int : Integrable (fun om ↦ (∫ z, (H' z om) ^ 2 ∂ν) ^ m) μ :=
          hH_mom.mono' hH'_meas_m.aestronglyMeasurable (hH'_ae_le.mono fun om hom ↦ by
            rw [Real.norm_eq_abs,
            abs_of_nonneg (pow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _)]
            exact hom)
        exact integral_mono_ae hH'_mom_int hH_mom hH'_ae_le
      have hdiff_err : ∫ p, (H' p.1 p.2 - shiftAvg T n H p.1 p.2) ^ 2 ∂(ν.prod μ) ≤
          ((n + 1 : ℝ))⁻¹ := by
        have hdiff_lp : MemLp (Function.uncurry fun z om ↦ H' z om - shiftAvg T n H z om) 2
            (ν.prod μ) :=
          hH'_pred.memLp.sub (shiftAvg_contraction hT n hH.memLp).1
        change ∫ p, Function.uncurry (fun z om ↦ H' z om - shiftAvg T n H z om) p ^ 2
          ∂(ν.prod μ) ≤ ((n + 1 : ℝ))⁻¹
        rw [integral_prod_symm _ hdiff_lp.integrable_sq]
        have hinner : ∀ᵐ om ∂μ, ∫ z, (H' z om - shiftAvg T n H z om) ^ 2 ∂ν =
            ∑ p : Fin (n + 1) × Fin (bdgSpaceCount n),
              (bdgDt T n * bdgDx n) * (Y p.1 p.2 om - Z p.1 p.2 om) ^ 2 := by
          filter_upwards [hae_Z] with om homZ
          have hsub : ∀ z, H' z om - shiftAvg T n H z om =
              ∑ p : Fin (n + 1) × Fin (bdgSpaceCount n),
                (bdgOutCell T n p.1 p.2).indicator (fun _ ↦ Y p.1 p.2 om - Z p.1 p.2 om) z :=
            fun z ↦ by
              rw [hH'_ind]
              dsimp only [shiftAvg]
              rw [shiftAvgDet_eq_sum_indicator, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              by_cases hm : z ∈ bdgOutCell T n p.1 p.2
              · rw [indicator_of_mem hm, indicator_of_mem hm, indicator_of_mem hm, homZ p.1 p.2]
              · rw [indicator_of_notMem hm, indicator_of_notMem hm, indicator_of_notMem hm,
                  sub_self]
          simp_rw [hsub]
          exact integral_sq_sum_bdgOutCell hT n (fun p ↦ Y p.1 p.2 om - Z p.1 p.2 om)
        dsimp only [Function.uncurry]
        rw [integral_congr_ae hinner]
        have hi_p : ∀ p : Fin (n + 1) × Fin (bdgSpaceCount n),
            Integrable (fun om ↦ (bdgDt T n * bdgDx n) * (Y p.1 p.2 om - Z p.1 p.2 om) ^ 2) μ := by
          intro p
          have hY_lp : MemLp (Y p.1 p.2) 2 μ :=
            (hZlp p.1 p.2).norm.mono'
              ((hY_meas p.1 p.2).mono (ℱ.le _) le_rfl).aestronglyMeasurable
              (.of_forall fun om ↦ by
                simpa [Real.norm_eq_abs] using abs_truncQuantize_le (M p.1 p.2) (Z p.1 p.2 om))
          exact (hY_lp.sub (hZlp p.1 p.2)).integrable_sq.const_mul _
        rw [integral_finsetSum _ fun p _ ↦ hi_p p]
        calc ∑ p : Fin (n + 1) × Fin (bdgSpaceCount n),
              ∫ om, (bdgDt T n * bdgDx n) * (Y p.1 p.2 om - Z p.1 p.2 om) ^ 2 ∂μ
            = ∑ p : Fin (n + 1) × Fin (bdgSpaceCount n),
              (bdgDt T n * bdgDx n) * ∫ om, (Y p.1 p.2 om - Z p.1 p.2 om) ^ 2 ∂μ := by
                refine Finset.sum_congr rfl fun p _ ↦ integral_const_mul _ _
          _ ≤ ∑ _p : Fin (n + 1) × Fin (bdgSpaceCount n), (bdgDt T n * bdgDx n) * ε_cell :=
              Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (hM p.1 p.2) hvol_pos.le
          _ = ((n + 1 : ℝ))⁻¹ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
                Fintype.card_fin, nsmul_eq_mul]
              dsimp only [ε_cell]
              have hne1 : (((n + 1) * bdgSpaceCount n : ℕ) : ℝ) ≠ 0 := by positivity
              have hne2 : (n + 1 : ℝ) ≠ 0 := by positivity
              field_simp [hne1, hne2, hvol_pos.ne']
      refine ⟨H', hH'_pred, hJH'_mem, ?_, hdiff_err⟩
      exact hJH'_bdg.trans (mul_le_mul_of_nonneg_left hH'_mom_le ((walshBdgConst_pos m).le))
    choose Hseq hHseq_pred hJHseq_mem hJHseq_bdg hHseq_err using hstep_exists
    -- Hseq → H in L²(ν × μ)
    have hL2_conv : Tendsto (fun n ↦ ∫ p, (Hseq n p.1 p.2 - H p.1 p.2) ^ 2 ∂(ν.prod μ))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ 2 * ((n + 1 : ℝ))⁻¹ +
          2 * ∫ p, (shiftAvg T n H p.1 p.2 - H p.1 p.2) ^ 2 ∂(ν.prod μ)) atTop (𝓝 0) := by
        have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using (hinv.const_mul 2).add ((shiftAvg_tendsto_L2_predictable hT hH).const_mul 2)
      refine squeeze_zero (fun n ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun n ↦ ?_) h1
      have hi1 : Integrable (fun p ↦ (Hseq n p.1 p.2 - H p.1 p.2) ^ 2) (ν.prod μ) :=
        ((hHseq_pred n).memLp.sub hH.memLp).integrable_sq
      have hi2 : Integrable (fun p ↦ 2 * (Hseq n p.1 p.2 - shiftAvg T n H p.1 p.2) ^ 2)
          (ν.prod μ) :=
        ((hHseq_pred n).memLp.sub (shiftAvg_contraction hT n hH.memLp).1).integrable_sq.const_mul 2
      have hi3 : Integrable (fun p ↦ 2 * (shiftAvg T n H p.1 p.2 - H p.1 p.2) ^ 2)
          (ν.prod μ) :=
        ((shiftAvg_contraction hT n hH.memLp).1.sub hH.memLp).integrable_sq.const_mul 2
      have hle : ∫ p, (Hseq n p.1 p.2 - H p.1 p.2) ^ 2 ∂(ν.prod μ) ≤
          2 * ∫ p, (Hseq n p.1 p.2 - shiftAvg T n H p.1 p.2) ^ 2 ∂(ν.prod μ) +
          2 * ∫ p, (shiftAvg T n H p.1 p.2 - H p.1 p.2) ^ 2 ∂(ν.prod μ) := by
        calc ∫ p, (Hseq n p.1 p.2 - H p.1 p.2) ^ 2 ∂(ν.prod μ)
            ≤ ∫ p, (2 * (Hseq n p.1 p.2 - shiftAvg T n H p.1 p.2) ^ 2 +
                2 * (shiftAvg T n H p.1 p.2 - H p.1 p.2) ^ 2) ∂(ν.prod μ) :=
              integral_mono hi1 (hi2.add hi3) fun p ↦ by
                nlinarith [sq_nonneg ((Hseq n p.1 p.2 - shiftAvg T n H p.1 p.2) -
                  (shiftAvg T n H p.1 p.2 - H p.1 p.2))]
          _ = 2 * ∫ p, (Hseq n p.1 p.2 - shiftAvg T n H p.1 p.2) ^ 2 ∂(ν.prod μ) +
              2 * ∫ p, (shiftAvg T n H p.1 p.2 - H p.1 p.2) ^ 2 ∂(ν.prod μ) := by
              rw [integral_add hi2 hi3, integral_const_mul, integral_const_mul]
      linarith [hHseq_err n]
    -- Apply J.tendsto_L2 → TendstoInMeasure → eLpNorm_le_of_tendstoInMeasure
    have hJL2 := hJ.tendsto_L2 hHseq_pred hH hL2_conv
    have heLp_tend : Tendsto (fun n ↦ eLpNorm (J (Hseq n) - J H) 2 μ) atTop (𝓝 0) := by
      have heq : ∀ n, eLpNorm (J (Hseq n) - J H) 2 μ =
          ENNReal.ofReal (Real.sqrt (∫ om, (J (Hseq n) om - J H om) ^ 2 ∂μ)) := fun n ↦ by
        have hdiff_lp : MemLp (J (Hseq n) - J H) 2 μ :=
          (hJ.isometry _ (hHseq_pred n)).1.sub (hJ.isometry _ hH).1
        have hsq : ∫ om, (J (Hseq n) om - J H om) ^ 2 ∂μ =
            ‖hdiff_lp.toLp (J (Hseq n) - J H)‖ ^ 2 := by
          rw [lp_norm_sq_eq_integral_sq]
          exact integral_congr_ae
            (hdiff_lp.coeFn_toLp.mono fun om hom ↦ by dsimp only; rw [hom]; rfl)
        rw [hsq, Real.sqrt_sq (norm_nonneg _), Lp.norm_toLp,
          ENNReal.ofReal_toReal hdiff_lp.eLpNorm_ne_top]
      simp_rw [heq]
      have hrt : Tendsto (fun n ↦ Real.sqrt (∫ om, (J (Hseq n) om - J H om) ^ 2 ∂μ))
          atTop (𝓝 0) := by
        simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hJL2
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hrt
    have htim : TendstoInMeasure μ (fun n ↦ J (Hseq n)) atTop (J H) :=
      tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) heLp_tend
    let C_rhs : ℝ := walshBdgConst m * ∫ om, (∫ z, (H z om) ^ 2 ∂ν) ^ m ∂μ
    have hC_nn : 0 ≤ C_rhs :=
      mul_nonneg ((walshBdgConst_pos m).le)
        (integral_nonneg fun _ ↦ pow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _)
    have hbound : ∀ n, eLpNorm (J (Hseq n)) ((2 * m : ℕ) : ℝ≥0∞) μ ≤
        (ENNReal.ofReal C_rhs) ^ (1 / ((2 * m : ℕ) : ℝ)) := fun n ↦ by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hm2_ne hm2_top
        (hJHseq_mem n).aestronglyMeasurable, ENNReal.toReal_natCast]
      refine ENNReal.rpow_le_rpow ?_ (by positivity)
      have hint_2m : Integrable (fun om ↦ (J (Hseq n) om) ^ (2 * m)) μ := by
        have h1 := (hJHseq_mem n).integrable_norm_pow (by positivity : (2 * m : ℕ) ≠ 0)
        refine h1.congr (.of_forall fun om ↦ ?_)
        dsimp only
        rw [Real.norm_eq_abs, pow_mul, sq_abs, ← pow_mul]
      have hlint : ∫⁻ om, ‖J (Hseq n) om‖ₑ ^ ((2 * m : ℕ) : ℝ) ∂μ =
          ENNReal.ofReal (∫ om, (J (Hseq n) om) ^ (2 * m) ∂μ) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_2m (.of_forall fun om ↦ by
          dsimp only [Pi.zero_apply]; rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)]
        refine lintegral_congr fun om ↦ ?_
        rw [ENNReal.rpow_natCast, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
          pow_mul, sq_abs, ← pow_mul]
      rw [hlint]
      exact ENNReal.ofReal_le_ofReal (hJHseq_bdg n)
    have heLp_le : eLpNorm (J H) ((2 * m : ℕ) : ℝ≥0∞) μ ≤
        (ENNReal.ofReal C_rhs) ^ (1 / ((2 * m : ℕ) : ℝ)) :=
      eLpNorm_le_of_tendstoInMeasure (.of_forall hbound) htim
        (fun n ↦ (hJ.isometry _ (hHseq_pred n)).1.aestronglyMeasurable)
    have hJH_mem : MemLp (J H) ((2 * m : ℕ) : ℝ≥0∞) μ :=
      (memLp_iff_eLpNorm_of_ne_zero hm2_ne).mpr <|
        lt_of_le_of_lt heLp_le
          (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
    refine ⟨hJH_mem, ?_⟩
    have hpow := ENNReal.rpow_le_rpow heLp_le hm2_pos.le
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hm2_ne hm2_top hJH_mem.aestronglyMeasurable,
      ENNReal.toReal_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div_mul_cancel hm2_pos.ne', ENNReal.rpow_one, ENNReal.rpow_one] at hpow
    have hint_2m : Integrable (fun om ↦ (J H om) ^ (2 * m)) μ := by
      have h1 := hJH_mem.integrable_norm_pow (by positivity : (2 * m : ℕ) ≠ 0)
      refine h1.congr (.of_forall fun om ↦ ?_)
      dsimp only
      rw [Real.norm_eq_abs, pow_mul, sq_abs, ← pow_mul]
    have hlint : ∫⁻ om, ‖J H om‖ₑ ^ ((2 * m : ℕ) : ℝ) ∂μ =
        ENNReal.ofReal (∫ om, (J H om) ^ (2 * m) ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_2m (.of_forall fun om ↦ by
        dsimp only [Pi.zero_apply]; rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)]
      refine lintegral_congr fun om ↦ ?_
      rw [ENNReal.rpow_natCast, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
        pow_mul, sq_abs, ← pow_mul]
    rw [hlint] at hpow
    exact (ENNReal.ofReal_le_ofReal_iff hC_nn).mp hpow
  · -- Case T ≤ 0: lineWalshPredictableSubspace μ ℱ T = ⊥, so H =ᵐ 0 and J H =ᵐ 0
    have hTle : T ≤ 0 := le_of_not_gt hT
    have hgen_bot :
        {u : Lp ℝ 2 (ν.prod μ) |
          (∃ (ψ : ℝ × ℝ → ℝ) (_ : MemLp ψ 2 ν)
            (h_lp : MemLp (fun p : (ℝ × ℝ) × Ω ↦ ψ p.1) 2 (ν.prod μ)),
            (∀ z : ℝ × ℝ, z.1 ∉ Ioc 0 T → ψ z = 0) ∧ u = h_lp.toLp _) ∨
          ∃ (a b : ℝ) (φ : ℝ → ℝ) (Y : Ω → ℝ)
            (h_lp : MemLp (fun p : (ℝ × ℝ) × Ω ↦
              if a < p.1.1 ∧ p.1.1 ≤ b then φ p.1.2 * Y p.2 else 0) 2 (ν.prod μ)),
            0 ≤ a ∧ a ≤ b ∧ b ≤ T ∧ MemLp φ 2 (volume : Measure ℝ) ∧
              Measurable[ℱ a] Y ∧ MemLp Y ⊤ μ ∧ u = h_lp.toLp _} ⊆
        ((⊥ : Submodule ℝ (Lp ℝ 2 (ν.prod μ))) : Set (Lp ℝ 2 (ν.prod μ))) := by
      rintro u (⟨ψ, _, h_lp, hsupp, rfl⟩ | ⟨a, b, φ, Y, h_lp, ha, hab, hbT, _, _, _, rfl⟩)
      · rw [SetLike.mem_coe, Submodule.mem_bot]; refine Lp.ext ?_
        filter_upwards [h_lp.coeFn_toLp, Lp.coeFn_zero ℝ 2 (ν.prod μ)] with p h1 h2
        rw [h1, h2, Pi.zero_apply]
        exact hsupp p.1 fun h ↦ by linarith [h.1, h.2]
      · rw [SetLike.mem_coe, Submodule.mem_bot]; refine Lp.ext ?_
        filter_upwards [h_lp.coeFn_toLp, Lp.coeFn_zero ℝ 2 (ν.prod μ)] with p h1 h2
        rw [h1, h2, Pi.zero_apply]
        exact ite_eq_right fun h ↦ by linarith [h.1, h.2]
    have hsub_bot : lineWalshPredictableSubspace μ ℱ T ≤ ⊥ := by
      rw [lineWalshPredictableSubspace_def]
      exact Submodule.topologicalClosure_minimal _
        (Submodule.span_le.mpr hgen_bot) isClosed_singleton
    have hH_zero : Function.uncurry H =ᵐ[ν.prod μ] 0 := by
      have hu0 : hH.memLp.toLp (Function.uncurry H) = 0 := (Submodule.mem_bot ℝ).mp (hsub_bot hH.2)
      filter_upwards [hH.memLp.coeFn_toLp, hu0 ▸ Lp.coeFn_zero ℝ 2 (ν.prod μ)] with p h1 h2
      rw [← h1, h2]
    have hJH_sq0 : ∫ om, (J H om) ^ 2 ∂μ = 0 := by
      rw [(hJ.isometry H hH).2.2]
      have hcon : (fun p : (ℝ × ℝ) × Ω ↦ (H p.1 p.2) ^ 2) =ᵐ[ν.prod μ] fun _ ↦ (0 : ℝ) :=
        hH_zero.mono fun p hp ↦ by
          dsimp only [Function.uncurry, Pi.zero_apply] at hp ⊢; rw [hp]; simp
      rw [integral_congr_ae hcon, integral_zero]
    have hJH_zero : J H =ᵐ[μ] 0 := by
      have hsq_ae := (integral_eq_zero_iff_of_nonneg (fun om ↦ sq_nonneg (J H om))
        (hJ.isometry H hH).1.integrable_sq).mp hJH_sq0
      exact hsq_ae.mono fun om hom ↦ sq_eq_zero_iff.mp hom
    have hJH_mem : MemLp (J H) ((2 * m : ℕ) : ℝ≥0∞) μ :=
      (MemLp.zero : MemLp (0 : Ω → ℝ) _ μ).ae_eq hJH_zero.symm
    refine ⟨hJH_mem, ?_⟩
    have h0 : ∫ om, (J H om) ^ (2 * m) ∂μ = 0 := by
      have hcon : (fun om ↦ (J H om) ^ (2 * m)) =ᵐ[μ] fun _ ↦ (0 : ℝ) :=
        hJH_zero.mono fun om hom ↦ by
          dsimp only [Pi.zero_apply] at hom ⊢; rw [hom, zero_pow (by omega)]
      rw [integral_congr_ae hcon, integral_zero]
    rw [h0]
    exact mul_nonneg ((walshBdgConst_pos m).le)
      (integral_nonneg fun _ ↦ pow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _)

/-- **Weighted-Kernel Walsh BDG Corollary**: for a deterministic kernel $f \in L^2(\nu)$ and
random field $Z$ with $f \cdot Z \in \mathcal{P}_T$, combining `walsh_integral_bdg_moment`,
`weighted_jensen_pow`, and Tonelli yields
$\mathbb{E}[J(f Z)^{2m}] \le C_m (\int f^2\,d\nu)^{m-1}
\int f(z)^2 \mathbb{E}[Z(z)^{2m}]\,d\nu(z)$. -/
theorem walsh_integral_bdg_kernel_mul [IsProbabilityMeasure μ]
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) {m : ℕ} (hm : 1 ≤ m)
    {f : ℝ × ℝ → ℝ} {Z : ℝ × ℝ → Ω → ℝ}
    (hf_int : Integrable (fun z ↦ f z ^ 2) posHalfLineSpaceTimeMeasure)
    (hH : IsLinePredictableWalshIntegrand μ ℱ T fun z om ↦ f z * Z z om)
    (hZ_meas : AEStronglyMeasurable (Function.uncurry Z) (posHalfLineSpaceTimeMeasure.prod μ))
    (hZ_mom : ∀ᵐ z ∂posHalfLineSpaceTimeMeasure,
      f z ≠ 0 → Integrable (fun om ↦ (Z z om) ^ (2 * m)) μ)
    (hZ_int : Integrable (fun z ↦ f z ^ 2 * ∫ om, (Z z om) ^ (2 * m) ∂μ)
      posHalfLineSpaceTimeMeasure) :
    MemLp (J fun z om ↦ f z * Z z om) ((2 * m : ℕ) : ℝ≥0∞) μ ∧
      ∫ om, (J (fun z om ↦ f z * Z z om) om) ^ (2 * m) ∂μ ≤
        walshBdgConst m * (∫ z, f z ^ 2 ∂posHalfLineSpaceTimeMeasure) ^ (m - 1) *
          ∫ z, f z ^ 2 * ∫ om, (Z z om) ^ (2 * m) ∂μ ∂posHalfLineSpaceTimeMeasure := by
  let ν := posHalfLineSpaceTimeMeasure
  let F : (ℝ × ℝ) × Ω → ℝ := fun p ↦ f p.1 ^ 2 * (Z p.1 p.2) ^ (2 * m)
  have hF_nn : ∀ p, 0 ≤ F p := fun p ↦
    mul_nonneg (sq_nonneg _) (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)
  have hF_meas : AEStronglyMeasurable F (ν.prod μ) :=
    hf_int.1.comp_fst.mul (hZ_meas.pow (2 * m))
  have hF_lint : ∫⁻ p, ENNReal.ofReal (F p) ∂(ν.prod μ) =
      ENNReal.ofReal (∫ z, f z ^ 2 * ∫ om, (Z z om) ^ (2 * m) ∂μ ∂ν) := by
    rw [lintegral_prod _ hF_meas.aemeasurable.ennreal_ofReal]
    have hinner : (fun z ↦ ∫⁻ om, ENNReal.ofReal (F (z, om)) ∂μ) =ᵐ[ν]
        fun z ↦ ENNReal.ofReal (f z ^ 2 * ∫ om, (Z z om) ^ (2 * m) ∂μ) := by
      filter_upwards [hZ_mom] with z hz
      by_cases hfz : f z = 0
      · simp [F, hfz]
      · have hint_z : Integrable (fun om ↦ f z ^ 2 * (Z z om) ^ (2 * m)) μ :=
          (hz hfz).const_mul (f z ^ 2)
        rw [← ofReal_integral_eq_lintegral_ofReal hint_z (.of_forall fun om ↦ hF_nn (z, om)),
          integral_const_mul]
    rw [lintegral_congr_ae hinner, ← ofReal_integral_eq_lintegral_ofReal hZ_int
      (.of_forall fun z ↦ mul_nonneg (sq_nonneg _)
        (integral_nonneg fun om ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _))]
  have hF_int : Integrable F (ν.prod μ) := by
    refine ⟨hF_meas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall hF_nn), hF_lint]
    exact ENNReal.ofReal_lt_top
  have hF_right : Integrable (fun om ↦ ∫ z, F (z, om) ∂ν) μ := hF_int.integral_prod_right
  have hF_tonelli : ∫ om, ∫ z, F (z, om) ∂ν ∂μ =
      ∫ z, f z ^ 2 * ∫ om, (Z z om) ^ (2 * m) ∂μ ∂ν := by
    rw [← integral_prod_symm _ hF_int, integral_prod _ hF_int]
    refine integral_congr_ae (.of_forall fun z ↦ by dsimp only [F]; exact integral_const_mul _ _)
  have hjen_ae : ∀ᵐ om ∂μ,
      (∫ z, (f z * Z z om) ^ 2 ∂ν) ^ m ≤
        (∫ z, f z ^ 2 ∂ν) ^ (m - 1) * ∫ z, F (z, om) ∂ν := by
    filter_upwards [hH.memLp.integrable_sq.prod_left_ae, hF_int.prod_left_ae] with om h1 h2
    have h1' : Integrable (fun z ↦ f z ^ 2 * (Z z om) ^ 2) ν :=
      h1.congr (.of_forall fun z ↦ by dsimp only [Function.uncurry]; ring)
    have h2' : Integrable (fun z ↦ f z ^ 2 * ((Z z om) ^ 2) ^ m) ν :=
      h2.congr (.of_forall fun z ↦ by dsimp only [F]; rw [← pow_mul])
    have hj := weighted_jensen_pow hm (fun z ↦ sq_nonneg (f z)) (fun z ↦ sq_nonneg (Z z om))
      hf_int h1' h2'
    have hL : ∫ z, (f z * Z z om) ^ 2 ∂ν = ∫ z, f z ^ 2 * (Z z om) ^ 2 ∂ν :=
      integral_congr_ae (.of_forall fun z ↦ by ring)
    have hR : ∫ z, f z ^ 2 * ((Z z om) ^ 2) ^ m ∂ν = ∫ z, F (z, om) ∂ν :=
      integral_congr_ae (.of_forall fun z ↦ by dsimp only [F]; rw [← pow_mul])
    rw [hL, ← hR]; exact hj
  have hH_mom : Integrable (fun om ↦ (∫ z, (f z * Z z om) ^ 2 ∂ν) ^ m) μ := by
    refine (hF_right.const_mul ((∫ z, f z ^ 2 ∂ν) ^ (m - 1))).mono'
      (hH.memLp.integrable_sq.integral_prod_right.1.pow m) ?_
    filter_upwards [hjen_ae] with om hom
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _)]
    exact hom
  obtain ⟨hmem, hbdg⟩ := walsh_integral_bdg_moment hJ hm hH hH_mom
  refine ⟨hmem, hbdg.trans ?_⟩
  have hint_le : ∫ om, (∫ z, (f z * Z z om) ^ 2 ∂ν) ^ m ∂μ ≤
      (∫ z, f z ^ 2 ∂ν) ^ (m - 1) * ∫ z, f z ^ 2 * ∫ om, (Z z om) ^ (2 * m) ∂μ ∂ν := by
    calc ∫ om, (∫ z, (f z * Z z om) ^ 2 ∂ν) ^ m ∂μ
        ≤ ∫ om, (∫ z, f z ^ 2 ∂ν) ^ (m - 1) * ∫ z, F (z, om) ∂ν ∂μ :=
          integral_mono_ae hH_mom (hF_right.const_mul _) hjen_ae
      _ = (∫ z, f z ^ 2 ∂ν) ^ (m - 1) * ∫ z, f z ^ 2 * ∫ om, (Z z om) ^ (2 * m) ∂μ ∂ν := by
          rw [integral_const_mul, hF_tonelli]
  calc walshBdgConst m * ∫ om, (∫ z, (f z * Z z om) ^ 2 ∂ν) ^ m ∂μ
      ≤ walshBdgConst m *
          ((∫ z, f z ^ 2 ∂ν) ^ (m - 1) *
            ∫ z, f z ^ 2 * ∫ om, (Z z om) ^ (2 * m) ∂μ ∂ν) :=
        mul_le_mul_of_nonneg_left hint_le ((walshBdgConst_pos m).le)
    _ = walshBdgConst m * (∫ z, f z ^ 2 ∂ν) ^ (m - 1) *
          ∫ z, f z ^ 2 * ∫ om, (Z z om) ^ (2 * m) ∂μ ∂ν := by ring

end WalshBDG

end ProbabilityTheory
