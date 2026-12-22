module

public import PaperLib.Probability.StochasticCalculus.MultiIto
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.Dual
public import TauCeti.Probability.BrownianMotion.UsualFiltration

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.TwoDimIto
import PaperLib.Probability.StochasticCalculus.StochasticExpSDE
import PaperLib.Probability.StochasticIntegration.Elementary
import TauCeti.Probability.BrownianMotion.GridExponential.Basic
import TauCeti.Probability.BrownianMotion.GridExponential.Congruence
import TauCeti.Probability.BrownianMotion.GridExponential.Girsanov
import TauCeti.Probability.BrownianMotion.GridExponential.Limit
import TauCeti.Probability.BrownianMotion.GridExponential.Process
import TauCeti.Probability.BrownianMotion.GridExponential.Stability
import TauCeti.Probability.Moments.Determinacy

/-!
# Multidimensional Scalar Brownian Martingale Representation

This module establishes the multidimensional scalar Brownian $L^2$-martingale representation theorem
(`ProbabilityTheory.IsFilteredIndepPreBrownian.`
`exists_brownianIntegrable_martingale_ae_eq_indepMultiIto`)
on finite and infinite horizons together with uniqueness of the predictable integrand
(`ProbabilityTheory.IsFilteredIndepPreBrownian.eq_and_ae_eq_of_const_add_indepMultiIto_ae_eq`).

## References

* Luc Tri Tuyen, Vu Thai Luan, *A representation theorem for set-valued submartingales*,
  arXiv:2312.04006 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace

/-! ### Section 1: Multidimensional Scalar Brownian Martingale Representation -/

section MultiScalarPrivate

variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}

private lemma norm_sq_Lp_two {α : Type*} [MeasurableSpace α] {ν : Measure α} (u : Lp ℝ 2 ν) :
    ‖u‖ ^ 2 = ∫ z, (u : α → ℝ) z ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp [sq]

private lemma brownianIntegrable_zero_const [IsProbabilityMeasure P] :
    BrownianIntegrable ℱ P (0 : ℝ≥0 → Ω → ℝ) :=
  ⟨stronglyMeasurable_const, fun _ ↦ memLp_const 0⟩

private lemma exists_brownianIntegrable_ae_eq_of_tendsto_eLpNorm_multi [IsProbabilityMeasure P]
    {T : ℝ≥0} {Z : ℕ → ℝ≥0 → Ω → ℝ} (hZ : ∀ k, BrownianIntegrable ℱ P (Z k))
    {g : Lp ℝ 2 ((timeMeasure T).prod P)}
    (hg_eLp : Tendsto (fun k ↦ eLpNorm (Function.uncurry (Z k) - (g : ℝ≥0 × Ω → ℝ)) 2
      ((timeMeasure T).prod P)) atTop (𝓝 0)) :
    ∃ ZLim : ℝ≥0 → Ω → ℝ, BrownianIntegrable ℱ P ZLim ∧
      Function.uncurry ZLim =ᵐ[(timeMeasure T).prod P] (g : ℝ≥0 × Ω → ℝ) := by
  let μ : Measure (ℝ≥0 × Ω) := (timeMeasure T).prod P
  obtain ⟨φ, _, hφ_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (OfNat.ofNat_ne_zero 2) hg_eLp).exists_seq_tendsto_ae
  let ZLim : ℝ≥0 → Ω → ℝ := fun t ω ↦
    if t ≤ T then (Filter.limsup (fun j ↦ (Z (φ j) t ω : EReal)) atTop).toReal else 0
  have hZLim_pred : IsStronglyPredictable ℱ ZLim := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hmeas_seq (j : ℕ) : Measurable (fun q : ℝ≥0 × Ω ↦ (Z (φ j) q.1 q.2 : EReal)) :=
      continuous_coe_real_ereal.measurable.comp (hZ (φ j)).isStronglyPredictable.measurable
    have hmeas_lim : Measurable
        (fun q : ℝ≥0 × Ω ↦ (Filter.limsup (fun j ↦ (Z (φ j) q.1 q.2 : EReal)) atTop).toReal) :=
      (Measurable.limsup hmeas_seq).ereal_toReal
    exact (Measurable.ite (ℱ.measurable_fst_predictable measurableSet_Iic)
      hmeas_lim measurable_const).stronglyMeasurable
  have hZLim_ae : Function.uncurry ZLim =ᵐ[μ] (g : ℝ≥0 × Ω → ℝ) := by
    have hnull : μ ((Ioc 0 T)ᶜ ×ˢ (Set.univ : Set Ω)) = 0 := by
      rw [Measure.prod_prod, timeMeasure_def, Measure.restrict_apply measurableSet_Ioc.compl,
        compl_inter_self, measure_empty, zero_mul]
    have hle_ae : ∀ᵐ q ∂μ, q.1 ≤ T := by
      filter_upwards [compl_mem_ae_iff.mpr hnull] with q hq
      exact (by by_contra hnot; exact hq ⟨hnot, trivial⟩ : q.1 ∈ Ioc 0 T).2
    filter_upwards [hφ_ae, hle_ae] with q hlim hqle
    change (if q.1 ≤ T then (Filter.limsup (fun j ↦ (Z (φ j) q.1 q.2 : EReal)) atTop).toReal
      else 0) = g q
    have hlim_e : Tendsto (fun j ↦ (Z (φ j) q.1 q.2 : EReal)) atTop (𝓝 (g q : EReal)) :=
      (continuous_coe_real_ereal.tendsto (g q)).comp hlim
    rw [ite_eq_left hqle, hlim_e.limsup_eq, EReal.toReal_coe]
  refine ⟨ZLim, ⟨hZLim_pred, fun S' ↦ ?_⟩, hZLim_ae⟩
  rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← timeMeasure_def]
  have hg_mem : MemLp (Function.uncurry ZLim) 2 μ := (Lp.memLp g).ae_eq hZLim_ae.symm
  have haesm (S'' : ℝ≥0) :
      AEStronglyMeasurable (Function.uncurry ZLim) ((timeMeasure S'').prod P) :=
    (hZLim_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero]
  refine lt_of_le_of_lt ?_ hg_mem.eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top (haesm S'),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top (haesm T)]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  have hsub_meas : ((timeMeasure S').prod P).restrict (Iic T ×ˢ Set.univ) ≤ μ := by
    rw [← Measure.prod_restrict]
    refine Measure.prod_mono ?_ Measure.restrict_le_self
    rw [timeMeasure_def, timeMeasure_def, Measure.restrict_restrict measurableSet_Iic]
    exact Measure.restrict_mono (s := Iic T ∩ Ioc 0 S') (s' := Ioc 0 T)
      (fun _ ht ↦ ⟨ht.2.1, ht.1⟩) le_rfl
  calc ∫⁻ q, ‖Function.uncurry ZLim q‖ₑ ^ (2 : ℝ≥0∞).toReal ∂((timeMeasure S').prod P)
      = ∫⁻ q in Iic T ×ˢ Set.univ, ‖Function.uncurry ZLim q‖ₑ ^ (2 : ℝ≥0∞).toReal
          ∂((timeMeasure S').prod P) := by
        symm
        refine setLIntegral_eq_of_support_subset fun q hq ↦ ?_
        rw [Set.mem_prod]
        refine ⟨?_, trivial⟩
        simp only [Function.mem_support, ne_eq] at hq
        by_contra hnot; apply hq
        have hnot' : ¬ q.1 ≤ T := hnot
        have h0 : Function.uncurry ZLim q = 0 := by
          change (if q.1 ≤ T then _ else 0) = 0; rw [ite_eq_right hnot']
        rw [h0, eNorm_zero, ENNReal.zero_rpow_of_pos (by norm_num)]
    _ ≤ ∫⁻ q, ‖Function.uncurry ZLim q‖ₑ ^ (2 : ℝ≥0∞).toReal ∂μ :=
        lintegral_mono' hsub_meas le_rfl

private lemma memLp_prod_of_uniform_L2_multi [IsProbabilityMeasure P]
    {H : ℝ≥0 → Ω → ℝ} (hpred : IsStronglyPredictable ℱ H) (T : ℝ≥0) {C : ℝ}
    (hL2 : ∀ s ≤ T, MemLp (H s) 2 P ∧ ∫ ω, (H s ω) ^ 2 ∂P ≤ C) :
    MemLp (Function.uncurry H) 2 ((timeMeasure T).prod P) := by
  have hm : AEStronglyMeasurable (Function.uncurry H) ((timeMeasure T).prod P) :=
    (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hm).mpr ⟨hm.pow 2, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod (fun a ↦ ‖Function.uncurry H a ^ 2‖ₑ) (hm.pow 2).eNorm]
  have hle_tot :
      ∫⁻ t, ∫⁻ ω, ‖(H t ω) ^ 2‖ₑ ∂P ∂(timeMeasure T) ≤
        ENNReal.ofReal (max 0 C) * (timeMeasure T) Set.univ := by
    rw [← lintegral_const]; refine lintegral_mono_ae ?_
    rw [timeMeasure_def, ← nnvolume_def]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    obtain ⟨hmem, hle⟩ := hL2 s hs.2
    rw [show ∫⁻ ω, ‖(H s ω) ^ 2‖ₑ ∂P = ENNReal.ofReal (∫ ω, (H s ω) ^ 2 ∂P) by
      rw [ofReal_integral_eq_lintegral_ofReal hmem.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)]
      exact lintegral_congr fun _ ↦ Real.eNorm_eq_ofReal (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hle.trans (le_max_right _ _))
  exact hle_tot.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))

end MultiScalarPrivate

namespace ProbabilityTheory.IsFilteredIndepPreBrownian

section MultiItoLinearityAndUniqueness

variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}

/-- `indepMultiIto hB 0` is `P`-indistinguishable from `0`. -/
theorem indepMultiIto_zero_indist (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω)) :
    indepMultiIto hB (0 : ι → ℝ≥0 → Ω → ℝ) ≡ᵐ[P] 0 := by
  filter_upwards [ae_all_iff.mpr fun i ↦
    (hB.coord_isFilteredPreBrownianReal i).itoIntegral_zero_indist (hc i)] with ω hω t
  simp [indepMultiIto_apply, Finset.sum_eq_zero fun i _ ↦ hω i t]

/-- Additivity of `indepMultiIto` up to `P`-indistinguishability. -/
theorem indepMultiIto_add_indist (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {H K : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ i, BrownianIntegrable ℱ P (H i))
    (hK : ∀ i, BrownianIntegrable ℱ P (K i)) :
    indepMultiIto hB (H + K) ≡ᵐ[P] indepMultiIto hB H + indepMultiIto hB K := by
  filter_upwards [ae_all_iff.mpr fun i ↦
    (hB.coord_isFilteredPreBrownianReal i).itoIntegral_add_indist (hc i) (hH i) (hK i)]
    with ω hω t
  simp only [indepMultiIto_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ hω i t

/-- Subtraction linearity of `indepMultiIto` up to `P`-indistinguishability. -/
theorem indepMultiIto_sub_indist (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {H K : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ i, BrownianIntegrable ℱ P (H i))
    (hK : ∀ i, BrownianIntegrable ℱ P (K i)) :
    indepMultiIto hB (H - K) ≡ᵐ[P] indepMultiIto hB H - indepMultiIto hB K := by
  filter_upwards [ae_all_iff.mpr fun i ↦
    (hB.coord_isFilteredPreBrownianReal i).itoIntegral_sub_indist (hc i) (hH i) (hK i)]
    with ω hω t
  simp only [indepMultiIto_apply, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ hω i t

/-- Scalar homogeneity of `indepMultiIto` up to `P`-indistinguishability. -/
theorem indepMultiIto_const_mul_indist (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ i, BrownianIntegrable ℱ P (H i)) (c : ℝ) :
    indepMultiIto hB (fun i t ω ↦ c * H i t ω) ≡ᵐ[P]
      fun t ω ↦ c * indepMultiIto hB H t ω := by
  filter_upwards [ae_all_iff.mpr fun i ↦
    (hB.coord_isFilteredPreBrownianReal i).itoIntegral_const_mul_indist (hc i) (hH i) c]
    with ω hω t
  simp only [indepMultiIto_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ hω i t

/-- Horizon-cutoff consistency for `indepMultiIto` on `[0, S]`. -/
theorem indepMultiIto_indicator_Iic_indist (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ i, BrownianIntegrable ℱ P (H i)) (S : ℝ≥0) :
    indepMultiIto hB (fun i t ω ↦ if t ≤ S then H i t ω else 0) ≡ᵐ[P]
      fun t ω ↦ indepMultiIto hB H (min t S) ω := by
  filter_upwards [ae_all_iff.mpr fun i ↦
    (hB.coord_isFilteredPreBrownianReal i).itoIntegral_indicator_Iic_indist (hc i) (hH i) S]
    with ω hω t
  simp only [indepMultiIto_apply]
  exact Finset.sum_congr rfl fun i _ ↦ hω i t

/-- **Coordinate-sum form of the multidimensional Itô isometry**:
`∫ ω, (indepMultiIto hB H T ω) ^ 2 ∂P =`
`∑ i : ι, ∫ p, (H i p.1 p.2) ^ 2 ∂((timeMeasure T).prod P)`. -/
theorem integral_sq_indepMultiIto_eq_sum (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ i, BrownianIntegrable ℱ P (H i)) (T : ℝ≥0) :
    ∫ ω, (indepMultiIto hB H T ω) ^ 2 ∂P =
      ∑ i : ι, ∫ p, (H i p.1 p.2) ^ 2 ∂((timeMeasure T).prod P) := by
  have := hB.isProbabilityMeasure
  rw [hB.integral_sq_indepMultiIto hc hH T]
  have hcoord_int (i : ι) : Integrable (itoQuadVar (H i) T) P := by
    have hsq := ((hH i).memLp_timeMeasure T).integrable_sq
    simpa only [itoQuadVar_def, timeMeasure_def, ← nnvolume_def, Function.uncurry_def] using
      hsq.integral_prod_right
  simp_rw [multiItoQuadVar_apply]
  rw [integral_finsetSum Finset.univ fun i _ ↦ hcoord_int i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsq := ((hH i).memLp_timeMeasure T).integrable_sq
  have hfub := integral_prod_symm (fun p : ℝ≥0 × Ω ↦ (H i p.1 p.2) ^ 2) hsq
  simpa only [itoQuadVar_apply, timeMeasure_def, ← nnvolume_def] using hfub.symm

/-- **Uniqueness of the multidimensional representing integrand**: if two `BrownianIntegrable`
integrand families have `P`-a.e. equal `indepMultiIto` integrals at horizon `T`, then each
coordinate agrees `((timeMeasure T).prod P)`-a.e. -/
theorem brownianIntegrable_ae_eq_of_indepMultiIto_ae_eq (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {Z₁ Z₂ : ι → ℝ≥0 → Ω → ℝ} (hZ₁ : ∀ i, BrownianIntegrable ℱ P (Z₁ i))
    (hZ₂ : ∀ i, BrownianIntegrable ℱ P (Z₂ i)) {T : ℝ≥0}
    (heq : indepMultiIto hB Z₁ T =ᵐ[P] indepMultiIto hB Z₂ T) (i : ι) :
    Function.uncurry (Z₁ i) =ᵐ[(timeMeasure T).prod P] Function.uncurry (Z₂ i) := by
  have hsub0 : indepMultiIto hB (Z₁ - Z₂) T =ᵐ[P] 0 := by
    filter_upwards [(hB.indepMultiIto_sub_indist hc hZ₁ hZ₂).ae_eq_eval T, heq] with ω hsub h
    simp only [Pi.sub_apply] at hsub; rw [hsub, h, sub_self]; rfl
  have hsum0 : ∑ j : ι, ∫ p, ((Z₁ - Z₂) j p.1 p.2) ^ 2 ∂((timeMeasure T).prod P) = 0 := by
    have hsq := hB.integral_sq_indepMultiIto_eq_sum hc (fun j ↦ (hZ₁ j).sub (hZ₂ j)) T
    change _ = ∑ j : ι, ∫ p, ((Z₁ - Z₂) j p.1 p.2) ^ 2 ∂((timeMeasure T).prod P) at hsq
    rw [← hsq]
    refine (integral_congr_ae (hsub0.mono fun ω hω ↦ ?_)).trans (integral_zero _ _)
    change (indepMultiIto hB (Z₁ - Z₂) T ω) ^ 2 = 0
    rw [hω, Pi.zero_apply, zero_pow two_ne_zero]
  have hi0 : ∫ p, ((Z₁ i p.1 p.2 - Z₂ i p.1 p.2)) ^ 2 ∂((timeMeasure T).prod P) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ integral_nonneg fun _ ↦ sq_nonneg _).mp hsum0 i
      (Finset.mem_univ i)
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
    (((hZ₁ i).sub (hZ₂ i)).memLp_timeMeasure T).integrable_sq).mp hi0
  exact hae0.mono fun _ hp ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp hp)

/-- **Joint uniqueness of constant and multidimensional integrand**: if
`c₁ + indepMultiIto hB Z₁ T =ᵐ[P] c₂ + indepMultiIto hB Z₂ T`, then `c₁ = c₂` and each coordinate
`Z₁ i` agrees `((timeMeasure T).prod P)`-a.e. with `Z₂ i`. -/
theorem eq_and_ae_eq_of_const_add_indepMultiIto_ae_eq (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {c₁ c₂ : ℝ} {Z₁ Z₂ : ι → ℝ≥0 → Ω → ℝ}
    (hZ₁ : ∀ i, BrownianIntegrable ℱ P (Z₁ i)) (hZ₂ : ∀ i, BrownianIntegrable ℱ P (Z₂ i))
    {T : ℝ≥0}
    (heq : (fun ω ↦ c₁ + indepMultiIto hB Z₁ T ω) =ᵐ[P]
      fun ω ↦ c₂ + indepMultiIto hB Z₂ T ω) :
    c₁ = c₂ ∧ ∀ i,
      Function.uncurry (Z₁ i) =ᵐ[(timeMeasure T).prod P] Function.uncurry (Z₂ i) := by
  have := hB.isProbabilityMeasure
  have hc_eq : c₁ = c₂ := by
    have hint := integral_congr_ae heq
    rw [integral_add (integrable_const c₁)
        ((hB.memLp_indepMultiIto hc hZ₁ T).integrable one_le_two),
      integral_add (integrable_const c₂)
        ((hB.memLp_indepMultiIto hc hZ₂ T).integrable one_le_two),
      integral_const, integral_const, probReal_univ, smul_eq_mul, smul_eq_mul, one_mul, one_mul,
      hB.integral_indepMultiIto_eq_zero hc hZ₁ T, hB.integral_indepMultiIto_eq_zero hc hZ₂ T,
      add_zero, add_zero] at hint
    exact hint
  refine ⟨hc_eq, hB.brownianIntegrable_ae_eq_of_indepMultiIto_ae_eq hc hZ₁ hZ₂ ?_⟩
  filter_upwards [heq] with ω hω
  exact sub_eq_zero.mp (by linarith : indepMultiIto hB Z₁ T ω - indepMultiIto hB Z₂ T ω = 0)

end MultiItoLinearityAndUniqueness

end ProbabilityTheory.IsFilteredIndepPreBrownian

section MultiScalarReprProof

variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}

private def multiReprSubmodule (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω)) (T : ℝ≥0) : Submodule ℝ (Lp ℝ 2 P) where
  carrier := {x : Lp ℝ 2 P | ∃ (c : ℝ) (Z : ι → ℝ≥0 → Ω → ℝ),
    (∀ i, BrownianIntegrable ℱ P (Z i)) ∧ (x : Ω → ℝ) =ᵐ[P] fun ω ↦ c + indepMultiIto hB Z T ω}
  zero_mem' := by
    have := hB.isProbabilityMeasure
    refine ⟨0, 0, fun _ ↦ brownianIntegrable_zero_const, ?_⟩
    filter_upwards [Lp.coeFn_zero ℝ 2 P, (hB.indepMultiIto_zero_indist hc).ae_eq_eval T]
      with ω h0 hI
    rw [h0, hI]; simp
  add_mem' := by
    rintro x y ⟨c₁, Z₁, hZ₁, hx⟩ ⟨c₂, Z₂, hZ₂, hy⟩
    refine ⟨c₁ + c₂, Z₁ + Z₂, fun i ↦ (hZ₁ i).add (hZ₂ i), ?_⟩
    filter_upwards [Lp.coeFn_add x y, hx, hy,
      (hB.indepMultiIto_add_indist hc hZ₁ hZ₂).ae_eq_eval T] with ω hadd h1 h2 hI
    simp only [Pi.add_apply] at hadd hI
    rw [hadd, h1, h2, hI]; ring
  smul_mem' := by
    rintro r x ⟨c, Z, hZ, hx⟩
    refine ⟨r * c, fun i t ω ↦ r * Z i t ω, fun i ↦ (hZ i).const_mul r, ?_⟩
    filter_upwards [Lp.coeFn_smul r x, hx,
      (hB.indepMultiIto_const_mul_indist hc hZ r).ae_eq_eval T] with ω hsmul h1 hI
    simp only [Pi.smul_apply, smul_eq_mul] at hsmul
    rw [hsmul, h1, hI]; ring

/-- Step 1: `multiReprSubmodule hB hc T` is closed in `Lp ℝ 2 P`. -/
private lemma isClosed_multiReprSubmodule (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω)) (T : ℝ≥0) :
    IsClosed (multiReprSubmodule hB hc T : Set (Lp ℝ 2 P)) := by
  classical
  have := hB.isProbabilityMeasure
  rw [← isSeqClosed_iff_isClosed]
  intro x y hx htend
  have hex (k : ℕ) : ∃ p : ℝ × (ι → ℝ≥0 → Ω → ℝ), (∀ i, BrownianIntegrable ℱ P (p.2 i)) ∧
      ((x k : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P] fun ω ↦ p.1 + indepMultiIto hB p.2 T ω := by
    obtain ⟨c, Z, hZ, hEq⟩ := hx k; exact ⟨⟨c, Z⟩, hZ, hEq⟩
  choose p hp_bi hp_eq using hex
  let c (k : ℕ) : ℝ := (p k).1
  let Z (k : ℕ) : ι → ℝ≥0 → Ω → ℝ := (p k).2
  let oneLp : Lp ℝ 2 P := (memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ))
  have hone_ae : (oneLp : Ω → ℝ) =ᵐ[P] fun _ ↦ (1 : ℝ) := (memLp_const (1 : ℝ)).coeFn_toLp
  have hc_eq (k : ℕ) : c k = ∫ ω, (x k : Ω → ℝ) ω ∂P := by
    rw [integral_congr_ae (hp_eq k),
      integral_add (integrable_const _)
        ((hB.memLp_indepMultiIto hc (hp_bi k) T).integrable one_le_two),
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      hB.integral_indepMultiIto_eq_zero hc (hp_bi k) T, add_zero]
  have hinner_eq (u : Lp ℝ 2 P) : ⟪oneLp, u⟫_ℝ = ∫ ω, (u : Ω → ℝ) ω ∂P := by
    rw [L2.inner_def]
    refine integral_congr_ae (hone_ae.mono fun ω h1 ↦ ?_)
    dsimp only at h1 ⊢
    rw [h1, RCLike.inner_apply, conj_trivial, mul_one]
  let cLim : ℝ := ∫ ω, (y : Ω → ℝ) ω ∂P
  have hc_tend : Tendsto c atTop (𝓝 cLim) := by
    have hcont : Continuous (fun u : Lp ℝ 2 P ↦ ⟪oneLp, u⟫_ℝ) :=
      continuous_const.inner continuous_id
    change Tendsto c atTop (𝓝 (∫ ω, (y : Ω → ℝ) ω ∂P))
    rw [← hinner_eq y]
    exact ((hcont.tendsto y).comp htend).congr fun k ↦ (hinner_eq (x k)).trans (hc_eq k).symm
  let ILp (k : ℕ) : Lp ℝ 2 P :=
    (hB.memLp_indepMultiIto hc (hp_bi k) T).toLp (indepMultiIto hB (Z k) T)
  have hILp_eq (k : ℕ) : ILp k = x k - c k • oneLp := by
    apply Lp.ext
    filter_upwards [hp_eq k, (hB.memLp_indepMultiIto hc (hp_bi k) T).coeFn_toLp,
      Lp.coeFn_sub (x k) (c k • oneLp), Lp.coeFn_smul (c k) oneLp, hone_ae]
      with ω hxk hI hsub hsmul h1
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hsub hsmul
    rw [hI, hsub, hxk, hsmul, h1]; ring
  have hILp_tend : Tendsto ILp atTop (𝓝 (y - cLim • oneLp)) :=
    (htend.sub (hc_tend.smul (tendsto_const_nhds (x := oneLp)))).congr fun k ↦ (hILp_eq k).symm
  let μ : Measure (ℝ≥0 × Ω) := (timeMeasure T).prod P
  let gLp (i : ι) (k : ℕ) : Lp ℝ 2 μ :=
    ((hp_bi k i).memLp_timeMeasure T).toLp (Function.uncurry (Z k i))
  have hdist_sq (m k : ℕ) :
      dist (ILp m) (ILp k) ^ 2 = ∑ i : ι, dist (gLp i m) (gLp i k) ^ 2 := by
    rw [dist_eq_norm, norm_sq_Lp_two]
    have hsub_I : ∀ᵐ ω ∂P,
        ((ILp m - ILp k : Lp ℝ 2 P) : Ω → ℝ) ω ^ 2 =
          (indepMultiIto hB (fun i ↦ Z m i - Z k i) T ω) ^ 2 := by
      filter_upwards [Lp.coeFn_sub (ILp m) (ILp k),
        (hB.memLp_indepMultiIto hc (hp_bi m) T).coeFn_toLp,
        (hB.memLp_indepMultiIto hc (hp_bi k) T).coeFn_toLp,
        (hB.indepMultiIto_sub_indist hc (hp_bi m) (hp_bi k)).ae_eq_eval T] with ω hsub hm hk hI
      simp only [Pi.sub_apply] at hsub hI
      rw [hsub, hm, hk]
      exact congrArg (· ^ 2) hI.symm
    rw [integral_congr_ae hsub_I,
      hB.integral_sq_indepMultiIto_eq_sum hc (fun i ↦ (hp_bi m i).sub (hp_bi k i)) T]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dist_eq_norm, norm_sq_Lp_two]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (gLp i m) (gLp i k),
      ((hp_bi m i).memLp_timeMeasure T).coeFn_toLp,
      ((hp_bi k i).memLp_timeMeasure T).coeFn_toLp] with q hsub hm hk
    simp only [Pi.sub_apply] at hsub
    change (Z m i q.1 q.2 - Z k i q.1 q.2) ^ 2 = ((gLp i m - gLp i k : Lp ℝ 2 μ) : _ → ℝ) q ^ 2
    rw [hsub, hm, hk]; rfl
  have hg_cauchy (i : ι) : CauchySeq (gLp i) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hILp_tend.cauchySeq ε hε
    refine ⟨N, fun m hm k hk ↦ ?_⟩
    have hle_sq : dist (gLp i m) (gLp i k) ^ 2 ≤ dist (ILp m) (ILp k) ^ 2 := by
      rw [hdist_sq]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (dist (gLp j m) (gLp j k)))
        (Finset.mem_univ i)
    have hle : dist (gLp i m) (gLp i k) ≤ dist (ILp m) (ILp k) := by
      nlinarith [dist_nonneg (x := gLp i m) (y := gLp i k), dist_nonneg (x := ILp m) (y := ILp k)]
    exact hle.trans_lt (hN m hm k hk)
  have hex_g (i : ι) : ∃ g : Lp ℝ 2 μ, Tendsto (gLp i) atTop (𝓝 g) :=
    cauchySeq_tendsto_of_complete (hg_cauchy i)
  choose g hg_tend using hex_g
  have hg_eLp (i : ι) : Tendsto (fun k ↦ eLpNorm (Function.uncurry (Z k i) - (g i : ℝ≥0 × Ω → ℝ))
      2 μ) atTop (𝓝 0) := by
    refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' (gLp i) (g i)).mp (hg_tend i)).congr fun k ↦
      eLpNorm_congr_ae ?_
    filter_upwards [((hp_bi k i).memLp_timeMeasure T).coeFn_toLp] with q hq
    change (gLp i k : ℝ≥0 × Ω → ℝ) q - g i q = Z k i q.1 q.2 - g i q; rw [hq]; rfl
  have hex_ZLim (i : ι) :=
    exists_brownianIntegrable_ae_eq_of_tendsto_eLpNorm_multi (fun k ↦ hp_bi k i) (hg_eLp i)
  choose ZLim hZLim_bi hZLim_ae using hex_ZLim
  have hILim_sq : Tendsto (fun k ↦
      ∫ ω, (indepMultiIto hB (Z k) T ω - indepMultiIto hB ZLim T ω) ^ 2 ∂P) atTop (𝓝 0) := by
    have hrew (k : ℕ) : ∫ ω, (indepMultiIto hB (Z k) T ω - indepMultiIto hB ZLim T ω) ^ 2 ∂P =
        ∑ i : ι, ‖gLp i k - g i‖ ^ 2 := by
      have hsub : ∀ᵐ ω ∂P,
          (indepMultiIto hB (Z k) T ω - indepMultiIto hB ZLim T ω) ^ 2 =
            (indepMultiIto hB (fun i ↦ Z k i - ZLim i) T ω) ^ 2 := by
        filter_upwards [(hB.indepMultiIto_sub_indist hc (hp_bi k) hZLim_bi).ae_eq_eval T]
          with ω hω
        simp only [Pi.sub_apply] at hω
        exact congrArg (· ^ 2) hω.symm
      rw [integral_congr_ae hsub,
        hB.integral_sq_indepMultiIto_eq_sum hc (fun i ↦ (hp_bi k i).sub (hZLim_bi i)) T]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [norm_sq_Lp_two]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (gLp i k) (g i),
        ((hp_bi k i).memLp_timeMeasure T).coeFn_toLp, hZLim_ae i] with q hsubq hqk hqLim
      simp only [Pi.sub_apply] at hsubq
      have hqLim' : ZLim i q.1 q.2 = g i q := hqLim
      change (Z k i q.1 q.2 - ZLim i q.1 q.2) ^ 2 = ((gLp i k - g i : Lp ℝ 2 μ) : _ → ℝ) q ^ 2
      rw [hsubq, hqk, hqLim']; rfl
    simp_rw [hrew]
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum (s := Finset.univ) (f := fun i k ↦ ‖gLp i k - g i‖ ^ 2)
        (a := fun _ ↦ (0 : ℝ)) (x := atTop) fun i _ ↦ by
          simpa only [zero_pow two_ne_zero] using
            ((tendsto_iff_norm_sub_tendsto_zero.mp (hg_tend i)).pow 2)
  let ILimLp : Lp ℝ 2 P := (hB.memLp_indepMultiIto hc hZLim_bi T).toLp (indepMultiIto hB ZLim T)
  have hILp_to_Lim : Tendsto ILp atTop (𝓝 ILimLp) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_eq (k : ℕ) : ‖ILp k - ILimLp‖ =
        Real.sqrt (∫ ω, (indepMultiIto hB (Z k) T ω - indepMultiIto hB ZLim T ω) ^ 2 ∂P) := by
      rw [← Real.sqrt_sq (norm_nonneg (ILp k - ILimLp)), norm_sq_Lp_two]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (ILp k) ILimLp,
        (hB.memLp_indepMultiIto hc (hp_bi k) T).coeFn_toLp,
        (hB.memLp_indepMultiIto hc hZLim_bi T).coeFn_toLp] with ω hsub hk hlim
      simp only [Pi.sub_apply] at hsub; rw [hsub, hk, hlim]
    simp_rw [hnorm_eq]
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hILim_sq
  have hLp_eq : y - cLim • oneLp = ILimLp := tendsto_nhds_unique hILp_tend hILp_to_Lim
  refine ⟨cLim, ZLim, hZLim_bi, ?_⟩
  filter_upwards [Lp.ext_iff.mp hLp_eq, (hB.memLp_indepMultiIto hc hZLim_bi T).coeFn_toLp,
    Lp.coeFn_sub y (cLim • oneLp), Lp.coeFn_smul cLim oneLp, hone_ae]
    with ω hEq hI hsub hsmul h1
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hsub hsmul
  rw [h1, mul_one] at hsmul
  linarith

private lemma prod_sq_le_sum_pow {α : Type*} (s : Finset α)
    (hs : s.Nonempty) (x : α → ℝ) (hx : ∀ a ∈ s, 0 ≤ x a) :
    (∏ a ∈ s, x a) ^ 2 ≤ ∑ a ∈ s, (x a) ^ (2 * s.card) := by
  classical
  obtain ⟨a₀, ha₀_mem, ha₀_max⟩ := Finset.exists_max_image s x hs
  have hprod : ∏ a ∈ s, x a ≤ (x a₀) ^ s.card := by
    have hsub (t : Finset α) (ht : t ⊆ s) : ∏ a ∈ t, x a ≤ (x a₀) ^ t.card := by
      induction t using Finset.induction with
      | empty => simp
      | insert b t hb ih =>
        rw [Finset.prod_insert hb, Finset.card_insert_of_notMem hb, pow_succ']
        have hbs : b ∈ s := ht (Finset.mem_insert_self b t)
        exact mul_le_mul (ha₀_max b hbs) (ih (Finset.Subset.trans (Finset.subset_insert b t) ht))
          (Finset.prod_nonneg fun a ha ↦ hx a (ht (Finset.mem_insert_of_mem ha)))
          (hx a₀ ha₀_mem)
    exact hsub s Finset.Subset.rfl
  calc (∏ a ∈ s, x a) ^ 2
      ≤ ((x a₀) ^ s.card) ^ 2 :=
        pow_le_pow_left₀ (Finset.prod_nonneg fun a ha ↦ hx a ha) hprod 2
    _ = (x a₀) ^ (2 * s.card) := by rw [← pow_mul, mul_comm]
    _ ≤ ∑ a ∈ s, (x a) ^ (2 * s.card) :=
        Finset.single_le_sum (fun a ha ↦ pow_nonneg (hx a ha) _) ha₀_mem

private lemma locallyBrownianIntegrable_continuous_mul
    {X σ : ℝ≥0 → Ω → ℝ} (hX_pred : IsStronglyPredictable ℱ X)
    (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hσ : LocallyBrownianIntegrable ℱ P σ) :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ X s ω * σ s ω) := by
  refine ⟨hX_pred.mul hσ.isStronglyPredictable, ?_⟩
  filter_upwards [hX_cont, hσ.ae_memLp] with ω hcX hσlp S
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := S)).exists_bound_of_continuousOn
    hcX.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, zero_le⟩)
  rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← nnvolume_def]
  have hmem' : MemLp (fun s ↦ σ s ω) 2 (nnvolume.restrict (Ioc 0 S)) := by
    simpa only [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← nnvolume_def]
      using hσlp S
  refine (hmem'.const_mul C).mono
    (((hX_pred.mul hσ.isStronglyPredictable).mono ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hC0]
  exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hC s ⟨hs.1.le, hs.2⟩)
    (abs_nonneg _)

private lemma locallyBrownianIntegrable_finsetSum {κ : Type*} (s : Finset κ)
    [IsProbabilityMeasure P] {f : κ → ℝ≥0 → Ω → ℝ}
    (hf : ∀ k ∈ s, LocallyBrownianIntegrable ℱ P (f k)) :
    LocallyBrownianIntegrable ℱ P (fun u ω ↦ ∑ k ∈ s, f k u ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show (fun u ω ↦ ∑ k ∈ (∅ : Finset κ), f k u ω) = 0 from rfl]
    exact (brownianIntegrable_zero_const (P := P) (ℱ := ℱ)).locallyBrownianIntegrable
  | insert b t hb iht =>
    have hfb := hf b (Finset.mem_insert_self b t)
    have hft := iht (fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))
    have hsum_fn : (fun u ω ↦ ∑ k ∈ insert b t, f k u ω) =
        f b + (fun u ω ↦ ∑ k ∈ t, f k u ω) := by
      ext u ω; simp [Finset.sum_insert hb]
    rw [hsum_fn]; exact hfb.add hft

private lemma localItoIntegral_finsetSum_indist {κ : Type*} (s : Finset κ)
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {f : κ → ℝ≥0 → Ω → ℝ}
    (hf : ∀ k ∈ s, LocallyBrownianIntegrable ℱ P (f k)) :
    hW.localItoIntegral (fun u ω ↦ ∑ k ∈ s, f k u ω) ≡ᵐ[P]
      fun t ω ↦ ∑ k ∈ s, hW.localItoIntegral (f k) t ω := by
  classical
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  induction s using Finset.induction_on with
  | empty =>
    rw [show (fun u ω ↦ ∑ k ∈ (∅ : Finset κ), f k u ω) = 0 from rfl,
      show (fun t ω ↦ ∑ k ∈ (∅ : Finset κ), hW.localItoIntegral (f k) t ω) = 0 from rfl]
    exact hW.localItoIntegral_zero_indist hc
  | insert a s ha ih =>
    have hf_a := hf a (Finset.mem_insert_self a s)
    have hf_s : LocallyBrownianIntegrable ℱ P (fun u ω ↦ ∑ k ∈ s, f k u ω) :=
      locallyBrownianIntegrable_finsetSum s fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    have hfn : (fun u ω ↦ ∑ k ∈ insert a s, f k u ω) =
        f a + (fun u ω ↦ ∑ k ∈ s, f k u ω) := by
      ext u ω; simp [Finset.sum_insert ha]
    rw [hfn]
    filter_upwards [hW.localItoIntegral_add_indist hc hf_a hf_s,
      ih (fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))] with ω hadd hih t
    simp only [Pi.add_apply] at hadd
    rw [hadd t, hih t, Finset.sum_insert ha]

private lemma itoIntegral_mul_indist_local_of_ne
    {ι' Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'}
    {ℱ' : Filtration ℝ≥0 mΩ'} {B' : ι' → ℝ≥0 → Ω' → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ' B' P')
    {i j : ι'} (hij : i ≠ j)
    (hci : ∀ᵐ ω ∂P', Continuous (fun t ↦ B' i t ω))
    (hcj : ∀ᵐ ω ∂P', Continuous (fun t ↦ B' j t ω))
    {U V : ℝ≥0 → Ω' → ℝ} (hU : BrownianIntegrable ℱ' P' U) (hV : BrownianIntegrable ℱ' P' V) :
    (fun t ω ↦ (hB.coord_isFilteredPreBrownianReal i).itoIntegral U t ω *
        (hB.coord_isFilteredPreBrownianReal j).itoIntegral V t ω) ≡ᵐ[P']
      fun t ω ↦
        (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
          (fun s ω' ↦ (hB.coord_isFilteredPreBrownianReal j).itoIntegral V s ω' * U s ω') t ω +
        (hB.coord_isFilteredPreBrownianReal j).localItoIntegral
          (fun s ω' ↦ (hB.coord_isFilteredPreBrownianReal i).itoIntegral U s ω' * V s ω') t ω := by
  have := hB.isProbabilityMeasure
  let hBi := hB.coord_isFilteredPreBrownianReal i
  let hBj := hB.coord_isFilteredPreBrownianReal j
  let X := hBi.itoIntegral U
  let Y := hBj.itoIntegral V
  have hF : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ p.1 * p.2) := contDiff_fst.mul contDiff_snd
  have hd1 (x y : ℝ) : deriv (fun u : ℝ ↦ u * y) x = y := by simp
  have hd2 (x y : ℝ) : deriv (fun v : ℝ ↦ x * v) y = x := by simp
  have hX_rep (T : ℝ≥0) : ∀ᵐ ω ∂P', ∀ t ≤ T,
      X t ω = X 0 ω + hBi.localItoIntegral U t ω + ∫ _s in Iic t, (0 : ℝ) ∂nnvolume := by
    filter_upwards [hBi.itoIntegral_zero_ae_eq hci hU,
      hBi.localItoIntegral_eq_itoIntegral_indist hci hU] with ω h0 hloc t _
    have h0' : X 0 ω = 0 := h0
    simp [X, h0', hloc t]
  have hY_rep (T : ℝ≥0) : ∀ᵐ ω ∂P', ∀ t ≤ T,
      Y t ω = Y 0 ω + hBj.localItoIntegral V t ω + ∫ _s in Iic t, (0 : ℝ) ∂nnvolume := by
    filter_upwards [hBj.itoIntegral_zero_ae_eq hcj hV,
      hBj.localItoIntegral_eq_itoIntegral_indist hcj hV] with ω h0 hloc t _
    have h0' : Y 0 ω = 0 := h0
    simp [Y, h0', hloc t]
  have hN (N : ℕ) := hB.ito_formula_contDiff_twoDim_predictable hij hci hcj hF
    (hBi.isStronglyPredictable_itoIntegral hci hU) (hBi.ae_continuous_itoIntegral hci hU)
    (hBj.isStronglyPredictable_itoIntegral hcj hV) (hBj.ae_continuous_itoIntegral hcj hV)
    hU.locallyBrownianIntegrable hV.locallyBrownianIntegrable
    (.of_forall fun _ ↦ integrableOn_zero) (.of_forall fun _ ↦ integrableOn_zero)
    (hX_rep N) (hY_rep N)
  filter_upwards [ae_all_iff.mpr hN, hBi.itoIntegral_zero_ae_eq hci hU] with ω hito hX0 t
  obtain ⟨N, hle⟩ := exists_nat_ge (t : ℝ)
  have htN : t ≤ (N : ℝ≥0) := NNReal.coe_le_coe.mp hle
  have h0' : hBi.itoIntegral U 0 ω = 0 := hX0
  have heq := hito N t htN
  simp only [hd1, hd2] at heq
  have hzero_int :
      ∫ s in Iic t,
        (hBj.itoIntegral V s ω * 0 + hBi.itoIntegral U s ω * 0 +
          1 / 2 * deriv (fun _ ↦ hBj.itoIntegral V s ω) (hBi.itoIntegral U s ω) * U s ω ^ 2 +
          1 / 2 * deriv (fun _ ↦ hBi.itoIntegral U s ω) (hBj.itoIntegral V s ω) * V s ω ^ 2)
        ∂nnvolume = 0 := by
    simp [deriv_const]
  rw [h0', zero_mul, sub_zero, hzero_int, add_zero] at heq
  exact heq

/-- Step 2: Any product of bounded-drift coordinatewise stochastic exponentials lies in the
multidimensional Itô representable class. -/
private lemma prod_stochasticExp_indist_one_add_sum
    {ι' Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'}
    {ℱ' : Filtration ℝ≥0 mΩ'} {B' : ι' → ℝ≥0 → Ω' → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ' B' P')
    (hc : ∀ i, ∀ᵐ ω ∂P', Continuous (fun t ↦ B' i t ω))
    {H : ι' → ℝ≥0 → Ω' → ℝ} (hH_pred : ∀ i, IsStronglyPredictable ℱ' (H i))
    {K : ℝ} (hK0 : 0 ≤ K) (hHb : ∀ i s ω, |H i s ω| ≤ K) (s : Finset ι') :
    let E : ι' → ℝ≥0 → Ω' → ℝ :=
      fun i ↦ (hB.coord_isFilteredPreBrownianReal i).stochasticExp (H i)
    (∀ i, BrownianIntegrable ℱ' P' (fun u ω ↦ (∏ r ∈ s, E r u ω) * H i u ω)) ∧
      ((fun t ω ↦ ∏ r ∈ s, E r t ω) ≡ᵐ[P'] fun t ω ↦
        1 + ∑ r ∈ s, (hB.coord_isFilteredPreBrownianReal r).itoIntegral
          (fun u ω' ↦ (∏ q ∈ s, E q u ω') * H r u ω') t ω) := by
  classical
  have := hB.isProbabilityMeasure
  intro E
  have hH_bi (i : ι') : BrownianIntegrable ℱ' P' (H i) := ⟨hH_pred i, fun _ ↦
    MemLp.of_bound ((hH_pred i).mono ℱ'.predictable_le_prod).aestronglyMeasurable K
      (.of_forall fun p ↦ by simpa [Real.norm_eq_abs, Function.uncurry] using hHb i p.1 p.2)⟩
  have hE_pred (i : ι') : IsStronglyPredictable ℱ' (E i) :=
    (hB.coord_isFilteredPreBrownianReal i).isStronglyPredictable_stochasticExp (hH_pred i)
  have hE_pow_mem (i : ι') (m : ℕ) (hm : 1 ≤ m) (T : ℝ≥0) :
      ∀ u ≤ T, MemLp (E i u) (m : ℝ≥0) P' ∧
        ∫ ω, (E i u ω) ^ m ∂P' ≤
          Real.exp (((m : ℝ) * ((m : ℝ) - 1) / 2) * (K ^ 2 * (T : ℝ))) := by
    intro u hu
    have hqv : ∀ᵐ ω ∂P', itoQuadVar (H i) u ω ≤ K ^ 2 * (T : ℝ) :=
      (hH_bi i).locallyBrownianIntegrable.ae_integrableOn_sq.mono fun ω hsq ↦ by
        rw [itoQuadVar_apply]
        calc ∫ r in Ioc 0 u, (H i r ω) ^ 2 ∂nnvolume
            ≤ ∫ _ in Ioc 0 u, K ^ 2 ∂nnvolume :=
              setIntegral_mono_on (hsq u)
                (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
                measurableSet_Ioc fun r _ ↦
                  sq_le_sq.mpr (by rw [abs_of_nonneg hK0]; exact hHb i r ω)
          _ = K ^ 2 * (u : ℝ) := by
              rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
                ENNReal.coe_toReal, mul_comm]
          _ ≤ K ^ 2 * (T : ℝ) :=
              mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hu) (sq_nonneg K)
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hmp := (hB.coord_isFilteredPreBrownianReal i).memLp_stochasticExp_of_itoQuadVar_le
      (hc i) (hH_bi i).locallyBrownianIntegrable hqv (p := (m : ℝ)) hm1
    refine ⟨?_, by simpa only [Real.rpow_natCast] using hmp.2⟩
    simpa only [ENNReal.coe_natCast, ENNReal.ofReal_natCast] using hmp.1
  have hprod_L2 (a : Finset ι') (T : ℝ≥0) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u ≤ T,
      MemLp (fun ω ↦ ∏ r ∈ a, E r u ω) 2 P' ∧
        ∫ ω, (∏ r ∈ a, E r u ω) ^ 2 ∂P' ≤ C := by
    by_cases ha : a.Nonempty
    · let m : ℕ := 2 * a.card
      have hm : 1 ≤ m := by have := Finset.card_pos.mpr ha; omega
      let B₀ : ℝ := Real.exp (((m : ℝ) * ((m : ℝ) - 1) / 2) * (K ^ 2 * (T : ℝ)))
      refine ⟨a.card * B₀, by positivity, fun u hu ↦ ?_⟩
      have hsm : AEStronglyMeasurable (fun ω ↦ ∏ r ∈ a, E r u ω) P' :=
        ((Finset.stronglyMeasurable_fun_prod a fun r _ ↦ (hE_pred r).stronglyAdapted u).mono
          (ℱ'.le u)).aestronglyMeasurable
      have hdom_int : Integrable (fun ω ↦ ∑ r ∈ a, (E r u ω) ^ m) P' :=
        integrable_finsetSum a fun r _ ↦ by
          have hmem := (hE_pow_mem r m hm T u hu).1
          have hn := hmem.integrable_norm_rpow (by positivity) ENNReal.coe_ne_top
          refine hn.congr (.of_forall fun ω ↦ ?_)
          dsimp only
          have htoReal : ((m : ℝ≥0) : ℝ≥0∞).toReal = (m : ℝ) := by simp
          rw [htoReal, Real.rpow_natCast, Real.norm_of_nonneg
            ((hB.coord_isFilteredPreBrownianReal r).stochasticExp_nonneg _ _ _)]
      have hpow2_int : Integrable (fun ω ↦ (∏ r ∈ a, E r u ω) ^ 2) P' :=
        hdom_int.mono' (hsm.pow 2) (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact prod_sq_le_sum_pow a ha (fun r ↦ E r u ω) fun r _ ↦
            (hB.coord_isFilteredPreBrownianReal r).stochasticExp_nonneg _ _ _)
      refine ⟨(memLp_two_iff_integrable_sq hsm).mpr hpow2_int, ?_⟩
      calc ∫ ω, (∏ r ∈ a, E r u ω) ^ 2 ∂P'
          ≤ ∫ ω, ∑ r ∈ a, (E r u ω) ^ m ∂P' :=
            integral_mono hpow2_int hdom_int fun ω ↦ prod_sq_le_sum_pow a ha _ fun r _ ↦
              (hB.coord_isFilteredPreBrownianReal r).stochasticExp_nonneg _ _ _
        _ = ∑ r ∈ a, ∫ ω, (E r u ω) ^ m ∂P' :=
            integral_finsetSum a fun r _ ↦ by
              have hmem := (hE_pow_mem r m hm T u hu).1
              have hn := hmem.integrable_norm_rpow (by positivity) ENNReal.coe_ne_top
              refine hn.congr (.of_forall fun ω ↦ ?_)
              dsimp only
              have htoReal : ((m : ℝ≥0) : ℝ≥0∞).toReal = (m : ℝ) := by simp
              rw [htoReal, Real.rpow_natCast, Real.norm_of_nonneg
                ((hB.coord_isFilteredPreBrownianReal r).stochasticExp_nonneg _ _ _)]
        _ ≤ ∑ _r ∈ a, B₀ := Finset.sum_le_sum fun r _ ↦ (hE_pow_mem r m hm T u hu).2
        _ = a.card * B₀ := by simp
    · rw [Finset.not_nonempty_iff_eq_empty.mp ha]
      refine ⟨1, zero_le_one, fun u _ ↦ ⟨by simpa using memLp_const (1 : ℝ), by simp⟩⟩
  have hprod_mul_bi (a : Finset ι') (i : ι') :
      BrownianIntegrable ℱ' P' (fun u ω ↦ (∏ r ∈ a, E r u ω) * H i u ω) := by
    have hpred : IsStronglyPredictable ℱ' (fun u ω ↦ (∏ r ∈ a, E r u ω) * H i u ω) :=
      (Finset.stronglyMeasurable_fun_prod a fun r _ ↦ hE_pred r).mul (hH_pred i)
    refine ⟨hpred, fun T ↦ ?_⟩
    rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← timeMeasure_def]
    obtain ⟨C, _, hC⟩ := hprod_L2 a T
    refine memLp_prod_of_uniform_L2_multi hpred T (C := K ^ 2 * C) fun u hu ↦ ?_
    obtain ⟨hm2, hbd2⟩ := hC u hu
    have hsm : AEStronglyMeasurable (fun ω ↦ (∏ r ∈ a, E r u ω) * H i u ω) P' :=
      ((hpred.stronglyAdapted u).mono (ℱ'.le u)).aestronglyMeasurable
    have hpw (ω : Ω') : ((∏ r ∈ a, E r u ω) * H i u ω) ^ 2 ≤
        K ^ 2 * (∏ r ∈ a, E r u ω) ^ 2 := by
      have hH_sq : (H i u ω) ^ 2 ≤ K ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg hK0]; exact hHb i u ω)
      rw [mul_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right hH_sq (sq_nonneg _)
    have hsq_int : Integrable (fun ω ↦ ((∏ r ∈ a, E r u ω) * H i u ω) ^ 2) P' :=
      (hm2.integrable_sq.const_mul (K ^ 2)).mono' (hsm.pow 2) (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpw ω)
    refine ⟨(memLp_two_iff_integrable_sq hsm).mpr hsq_int, ?_⟩
    calc ∫ ω, ((∏ r ∈ a, E r u ω) * H i u ω) ^ 2 ∂P'
        ≤ ∫ ω, K ^ 2 * (∏ r ∈ a, E r u ω) ^ 2 ∂P' :=
          integral_mono hsq_int (hm2.integrable_sq.const_mul (K ^ 2)) hpw
      _ = K ^ 2 * ∫ ω, (∏ r ∈ a, E r u ω) ^ 2 ∂P' := integral_const_mul _ _
      _ ≤ K ^ 2 * C := mul_le_mul_of_nonneg_left hbd2 (sq_nonneg K)
  refine ⟨hprod_mul_bi s, ?_⟩
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards with ω t; simp
  | insert i₀ a hi₀ ih =>
    have hbi_i₀ : BrownianIntegrable ℱ' P' (fun u ω ↦ E i₀ u ω * H i₀ u ω) := by
      simpa using hprod_mul_bi {i₀} i₀
    have hEa_ind : E i₀ ≡ᵐ[P'] fun t ω ↦
        1 + (hB.coord_isFilteredPreBrownianReal i₀).itoIntegral
          (fun u ω' ↦ E i₀ u ω' * H i₀ u ω') t ω := by
      filter_upwards [
        (hB.coord_isFilteredPreBrownianReal i₀).stochasticExp_eq_one_add_localItoIntegral_indist
          (hc i₀) (hH_bi i₀).locallyBrownianIntegrable,
        (hB.coord_isFilteredPreBrownianReal i₀).localItoIntegral_eq_itoIntegral_indist
          (hc i₀) hbi_i₀] with ω hsde hloc t
      exact (hsde t).trans (congrArg (1 + ·) (hloc t))
    let Pa (u : ℝ≥0) (ω : Ω') : ℝ := ∏ r ∈ a, E r u ω
    let Pi₀ (u : ℝ≥0) (ω : Ω') : ℝ := ∏ r ∈ insert i₀ a, E r u ω
    have hPi₀_eq (u : ℝ≥0) (ω : Ω') : Pi₀ u ω = E i₀ u ω * Pa u ω := Finset.prod_insert hi₀
    let Ji₀ := (hB.coord_isFilteredPreBrownianReal i₀).itoIntegral (fun u ω ↦ E i₀ u ω * H i₀ u ω)
    let Ir (r : ι') :=
      (hB.coord_isFilteredPreBrownianReal r).itoIntegral (fun u ω ↦ Pa u ω * H r u ω)
    have hloc_r (r : ι') : LocallyBrownianIntegrable ℱ' P'
        (fun u ω ↦ Ji₀ u ω * (Pa u ω * H r u ω)) :=
      locallyBrownianIntegrable_continuous_mul
        ((hB.coord_isFilteredPreBrownianReal i₀).isStronglyPredictable_itoIntegral (hc i₀) hbi_i₀)
        ((hB.coord_isFilteredPreBrownianReal i₀).ae_continuous_itoIntegral (hc i₀) hbi_i₀)
        (hprod_mul_bi a r).locallyBrownianIntegrable
    have hloc_i₀ (r : ι') : LocallyBrownianIntegrable ℱ' P'
        (fun u ω ↦ Ir r u ω * (E i₀ u ω * H i₀ u ω)) :=
      locallyBrownianIntegrable_continuous_mul
        ((hB.coord_isFilteredPreBrownianReal r).isStronglyPredictable_itoIntegral
          (hc r) (hprod_mul_bi a r))
        ((hB.coord_isFilteredPreBrownianReal r).ae_continuous_itoIntegral
          (hc r) (hprod_mul_bi a r))
        hbi_i₀.locallyBrownianIntegrable
    have hcongr_r (r : ι') :
        (hB.coord_isFilteredPreBrownianReal r).localItoIntegral
          (fun u ω ↦ Ji₀ u ω * (Pa u ω * H r u ω)) ≡ᵐ[P']
        (hB.coord_isFilteredPreBrownianReal r).itoIntegral
          (fun u ω ↦ Pi₀ u ω * H r u ω - Pa u ω * H r u ω) := by
      have hbi_diff := (hprod_mul_bi (insert i₀ a) r).sub (hprod_mul_bi a r)
      refine ((hB.coord_isFilteredPreBrownianReal r).localItoIntegral_congr_indist (hc r)
        (hloc_r r) hbi_diff.isStronglyPredictable fun T ↦ ?_).trans
        ((hB.coord_isFilteredPreBrownianReal r).localItoIntegral_eq_itoIntegral_indist
          (hc r) hbi_diff)
      filter_upwards [hEa_ind] with ω hω
      refine .of_forall fun u ↦ ?_
      have hu : E i₀ u ω = 1 + Ji₀ u ω := hω u
      change Ji₀ u ω * (Pa u ω * H r u ω) = Pi₀ u ω * H r u ω - Pa u ω * H r u ω
      rw [hPi₀_eq, hu]; ring
    have hsum_i₀ :
        (fun t ω ↦ ∑ r ∈ a, (hB.coord_isFilteredPreBrownianReal i₀).localItoIntegral
          (fun u ω' ↦ Ir r u ω' * (E i₀ u ω' * H i₀ u ω')) t ω) ≡ᵐ[P']
        (hB.coord_isFilteredPreBrownianReal i₀).itoIntegral
          (fun u ω ↦ Pi₀ u ω * H i₀ u ω - E i₀ u ω * H i₀ u ω) := by
      have hbi_diff := (hprod_mul_bi (insert i₀ a) i₀).sub hbi_i₀
      refine (localItoIntegral_finsetSum_indist a (hB.coord_isFilteredPreBrownianReal i₀) (hc i₀)
        fun r _ ↦ hloc_i₀ r).symm.trans ?_
      have hloc_sum : LocallyBrownianIntegrable ℱ' P'
          (fun u ω ↦ ∑ r ∈ a, Ir r u ω * (E i₀ u ω * H i₀ u ω)) := by
        have hfn : (fun u ω ↦ ∑ r ∈ a, Ir r u ω * (E i₀ u ω * H i₀ u ω)) =
            fun u ω ↦ (∑ r ∈ a, Ir r u ω) * (E i₀ u ω * H i₀ u ω) := by
          ext u ω; rw [Finset.sum_mul]
        rw [hfn]
        exact locallyBrownianIntegrable_continuous_mul
          (Finset.stronglyMeasurable_fun_sum a fun r _ ↦
            (hB.coord_isFilteredPreBrownianReal r).isStronglyPredictable_itoIntegral
              (hc r) (hprod_mul_bi a r))
          (by
            have h_all : ∀ᵐ ω ∂P', ∀ r ∈ a, Continuous (fun t ↦ Ir r t ω) :=
              (eventually_all_finset a).mpr fun r _ ↦
                (hB.coord_isFilteredPreBrownianReal r).ae_continuous_itoIntegral
                  (hc r) (hprod_mul_bi a r)
            exact h_all.mono fun ω hω ↦ continuous_finsetSum a fun r hr ↦ hω r hr)
          hbi_i₀.locallyBrownianIntegrable
      refine ((hB.coord_isFilteredPreBrownianReal i₀).localItoIntegral_congr_indist (hc i₀)
        hloc_sum hbi_diff.isStronglyPredictable fun T ↦ ?_).trans
        ((hB.coord_isFilteredPreBrownianReal i₀).localItoIntegral_eq_itoIntegral_indist
          (hc i₀) hbi_diff)
      filter_upwards [ih] with ω hih
      refine .of_forall fun u ↦ ?_
      have hu : Pa u ω = 1 + ∑ r ∈ a, Ir r u ω := hih u
      change ∑ r ∈ a, Ir r u ω * (E i₀ u ω * H i₀ u ω) =
        Pi₀ u ω * H i₀ u ω - E i₀ u ω * H i₀ u ω
      rw [← Finset.sum_mul, hPi₀_eq, hu]; ring
    have hprod_pair : ∀ᵐ ω ∂P', ∀ r ∈ a, ∀ t : ℝ≥0,
        Ir r t ω * Ji₀ t ω =
          (hB.coord_isFilteredPreBrownianReal r).localItoIntegral
            (fun u ω' ↦ Ji₀ u ω' * (Pa u ω' * H r u ω')) t ω +
          (hB.coord_isFilteredPreBrownianReal i₀).localItoIntegral
            (fun u ω' ↦ Ir r u ω' * (E i₀ u ω' * H i₀ u ω')) t ω := by
      rw [eventually_all_finset]
      intro r hr
      have hne : r ≠ i₀ := fun h ↦ hi₀ (h ▸ hr)
      exact itoIntegral_mul_indist_local_of_ne hB hne (hc r) (hc i₀) (hprod_mul_bi a r) hbi_i₀
    have hcongr_r_all : ∀ᵐ ω ∂P', ∀ r ∈ a, ∀ t : ℝ≥0,
        (hB.coord_isFilteredPreBrownianReal r).localItoIntegral
          (fun u ω' ↦ Ji₀ u ω' * (Pa u ω' * H r u ω')) t ω =
        (hB.coord_isFilteredPreBrownianReal r).itoIntegral
          (fun u ω' ↦ Pi₀ u ω' * H r u ω' - Pa u ω' * H r u ω') t ω :=
      (eventually_all_finset a).mpr fun r _ ↦ hcongr_r r
    have hsub_r : ∀ᵐ ω ∂P', ∀ r ∈ a, ∀ t : ℝ≥0,
        (hB.coord_isFilteredPreBrownianReal r).itoIntegral
          (fun u ω' ↦ Pi₀ u ω' * H r u ω' - Pa u ω' * H r u ω') t ω =
        (hB.coord_isFilteredPreBrownianReal r).itoIntegral
          (fun u ω' ↦ Pi₀ u ω' * H r u ω') t ω - Ir r t ω :=
      (eventually_all_finset a).mpr fun r _ ↦
        (hB.coord_isFilteredPreBrownianReal r).itoIntegral_sub_indist (hc r)
          (hprod_mul_bi (insert i₀ a) r) (hprod_mul_bi a r)
    filter_upwards [ih, hEa_ind, hprod_pair, hcongr_r_all, hsum_i₀, hsub_r,
      (hB.coord_isFilteredPreBrownianReal i₀).itoIntegral_sub_indist (hc i₀)
        (hprod_mul_bi (insert i₀ a) i₀) hbi_i₀] with ω hih hEi₀ hpair hcr hsi₀ hsubr hsubi₀ t
    have hPa_t : Pa t ω = 1 + ∑ r ∈ a, Ir r t ω := hih t
    have hEi₀_t : E i₀ t ω = 1 + Ji₀ t ω := hEi₀ t
    change Pi₀ t ω = 1 + ∑ r ∈ insert i₀ a,
      (hB.coord_isFilteredPreBrownianReal r).itoIntegral
        (fun u ω' ↦ Pi₀ u ω' * H r u ω') t ω
    rw [hPi₀_eq, hEi₀_t, hPa_t, Finset.sum_insert hi₀]
    have hexpand : (1 + Ji₀ t ω) * (1 + ∑ r ∈ a, Ir r t ω) =
        1 + Ji₀ t ω + (∑ r ∈ a, Ir r t ω) + ∑ r ∈ a, Ir r t ω * Ji₀ t ω := by
      rw [add_mul, one_mul, mul_add, mul_one, Finset.mul_sum]
      simp_rw [mul_comm (Ji₀ t ω) (Ir _ t ω)]
      ring
    have hsum_pair : (∑ r ∈ a, Ir r t ω * Ji₀ t ω) =
        (∑ r ∈ a, ((hB.coord_isFilteredPreBrownianReal r).itoIntegral
            (fun u ω' ↦ Pi₀ u ω' * H r u ω') t ω - Ir r t ω)) +
        ((hB.coord_isFilteredPreBrownianReal i₀).itoIntegral
            (fun u ω' ↦ Pi₀ u ω' * H i₀ u ω') t ω - Ji₀ t ω) := by
      calc ∑ r ∈ a, Ir r t ω * Ji₀ t ω
          = ∑ r ∈ a, ((hB.coord_isFilteredPreBrownianReal r).localItoIntegral
                (fun u ω' ↦ Ji₀ u ω' * (Pa u ω' * H r u ω')) t ω +
              (hB.coord_isFilteredPreBrownianReal i₀).localItoIntegral
                (fun u ω' ↦ Ir r u ω' * (E i₀ u ω' * H i₀ u ω')) t ω) :=
            Finset.sum_congr rfl fun r hr ↦ hpair r hr t
        _ = (∑ r ∈ a, (hB.coord_isFilteredPreBrownianReal r).localItoIntegral
              (fun u ω' ↦ Ji₀ u ω' * (Pa u ω' * H r u ω')) t ω) +
            (∑ r ∈ a, (hB.coord_isFilteredPreBrownianReal i₀).localItoIntegral
              (fun u ω' ↦ Ir r u ω' * (E i₀ u ω' * H i₀ u ω')) t ω) :=
            Finset.sum_add_distrib
        _ = (∑ r ∈ a, ((hB.coord_isFilteredPreBrownianReal r).itoIntegral
              (fun u ω' ↦ Pi₀ u ω' * H r u ω') t ω - Ir r t ω)) +
            ((hB.coord_isFilteredPreBrownianReal i₀).itoIntegral
              (fun u ω' ↦ Pi₀ u ω' * H i₀ u ω') t ω - Ji₀ t ω) := by
            congr 1
            · refine Finset.sum_congr rfl fun r hr ↦ ?_
              rw [hcr r hr t]; exact hsubr r hr t
            · rw [hsi₀ t]; exact hsubi₀ t
    rw [hsum_pair, Finset.sum_sub_distrib] at hexpand
    linarith [hexpand]

private lemma abs_simpleHolding_const_le_multi {n : ℕ} {τ : ℕ → ℝ≥0} (hτ : Monotone τ)
    (c : ℕ → ℝ) (s : ℝ≥0) (ω : Ω) :
    |simpleHolding τ n (fun j _ ↦ c j) s ω| ≤ ∑ j ∈ range n, |c j| := by
  by_cases hex : ∃ j ∈ range n, s ∈ Ioc (τ j) (τ (j + 1))
  · obtain ⟨j, hj, hsj⟩ := hex
    rw [simpleHolding_of_mem_Ioc (hτ.monotoneOn _) (Finset.mem_range.mp hj) hsj ω]
    exact Finset.single_le_sum (f := fun k ↦ |c k|) (fun _ _ ↦ abs_nonneg _) hj
  · rw [show simpleHolding τ n (fun j _ ↦ c j) s ω = 0 by
      rw [simpleHolding_def]
      exact Finset.sum_eq_zero fun j hj ↦ indicator_of_notMem (fun hsj ↦ hex ⟨j, hj, hsj⟩) _,
      abs_zero]
    exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private lemma prod_gridExponential_eq_one_add_indepMultiIto
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {T : ℝ≥0} {n : ℕ} {τ : ℕ → ℝ≥0} (hτ_mono : Monotone τ) (hτ_le : τ n ≤ T)
    (c : ι → ℕ → ℝ) :
    ∃ G : ι → ℝ≥0 → Ω → ℝ, (∀ i, BrownianIntegrable ℱ P (G i)) ∧
      (fun ω ↦ ∏ i : ι, gridExponential τ (fun j _ ↦ c i j) (B i) n ω) =ᵐ[P]
        fun ω ↦ 1 + indepMultiIto hB G T ω := by
  have := hB.isProbabilityMeasure
  let H : ι → ℝ≥0 → Ω → ℝ := fun i ↦ simpleHolding τ n (fun j _ ↦ c i j)
  let K : ℝ := ∑ i : ι, ∑ j ∈ range n, |c i j|
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hHb (i : ι) (s : ℝ≥0) (ω : Ω) : |H i s ω| ≤ K :=
    (abs_simpleHolding_const_le_multi hτ_mono (c i) s ω).trans
      (Finset.single_le_sum (f := fun r ↦ ∑ j ∈ range n, |c r j|)
        (fun r _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
  have hH_bi (i : ι) : BrownianIntegrable ℱ P (H i) :=
    brownianIntegrable_simpleHolding (fun _ _ ↦ stronglyMeasurable_const)
      (fun j _ ↦ memLp_const (c i j))
  obtain ⟨hG_bi, hG_ind⟩ := prod_stochasticExp_indist_one_add_sum hB hc
    (fun i ↦ (hH_bi i).isStronglyPredictable) hK0 hHb Finset.univ
  refine ⟨_, hG_bi, ?_⟩
  have hlocH : ∀ᵐ ω ∂P, ∀ i : ι,
      (hB.coord_isFilteredPreBrownianReal i).localItoIntegral (H i) T ω =
        (hB.coord_isFilteredPreBrownianReal i).itoIntegral (H i) T ω :=
    ae_all_iff.mpr fun i ↦
      ((hB.coord_isFilteredPreBrownianReal i).localItoIntegral_eq_itoIntegral_indist
        (hc i) (hH_bi i)).ae_eq_eval T
  have hsimp : ∀ᵐ ω ∂P, ∀ i : ι,
      (hB.coord_isFilteredPreBrownianReal i).itoIntegral (H i) T ω =
        simpleGains τ n (fun j _ ↦ c i j) (B i) T ω :=
    ae_all_iff.mpr fun i ↦
      ((hB.coord_isFilteredPreBrownianReal i).itoIntegral_simpleHolding_indist
        (hc i) (n := n) (hτ_mono.monotoneOn (Set.Iic n))
        (fun _ _ ↦ stronglyMeasurable_const) (fun j _ ↦ memLp_const (c i j))).ae_eq_eval T
  filter_upwards [hG_ind.ae_eq_eval T, hlocH, hsimp] with ω h1 h2 h3
  rw [indepMultiIto_apply, ← h1]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [(hB.coord_isFilteredPreBrownianReal i).stochasticExp_apply, h2 i, h3 i, itoQuadVar_apply,
    nnvolume_def, setIntegral_sq_simpleHolding (hτ_mono.monotoneOn (Set.Iic n)), simpleGains_def,
    gridExponential_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : j < n := Finset.mem_range.mp hj
  have h1' : τ j ≤ T := (hτ_mono hj'.le).trans hτ_le
  have h2' : τ (j + 1) ≤ T := (hτ_mono hj').trans hτ_le
  rw [min_eq_left h1', min_eq_left h2', min_eq_left (NNReal.coe_le_coe.mpr h1'),
    min_eq_left (NNReal.coe_le_coe.mpr h2')]
  ring

private lemma memLp_exp_sum_and_integral_mul_eq_zero_multi
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {T : ℝ≥0} {η : Ω → ℝ} (hη2 : MemLp η 2 P)
    (hη_const : ∫ ω, η ω ∂P = 0)
    (hη_ito : ∀ Z : ι → ℝ≥0 → Ω → ℝ, (∀ i, BrownianIntegrable ℱ P (Z i)) →
      ∫ ω, η ω * indepMultiIto hB Z T ω ∂P = 0)
    {n : ℕ} {τ : ℕ → ℝ≥0} (hτ_mono : Monotone τ) (hτ_le : τ n ≤ T) (c : ι → ℕ → ℝ) :
    MemLp (fun ω ↦ Real.exp (∑ i : ι, ∑ j ∈ range n,
        c i j * (B i (τ (j + 1)) ω - B i (τ j) ω))) 2 P ∧
      ∫ ω, η ω * Real.exp (∑ i : ι, ∑ j ∈ range n,
        c i j * (B i (τ (j + 1)) ω - B i (τ j) ω)) ∂P = 0 := by
  have := hB.isProbabilityMeasure
  let Q : ℝ := ∑ i : ι, ∑ j ∈ range n, (c i j) ^ 2 * ((τ (j + 1) : ℝ) - τ j) / 2
  have hexp_eq (ω : Ω) :
      Real.exp (∑ i : ι, ∑ j ∈ range n, c i j * (B i (τ (j + 1)) ω - B i (τ j) ω)) =
        Real.exp Q * ∏ i : ι, gridExponential τ (fun j _ ↦ c i j) (B i) n ω := by
    have hsum_eq :
        (∏ i : ι, Real.exp (∑ j ∈ range n, c i j * (B i (τ (j + 1)) ω - B i (τ j) ω))) =
          Real.exp Q * ∏ i : ι, gridExponential τ (fun j _ ↦ c i j) (B i) n ω := by
      simp_rw [gridExponential_def]
      have hq : Real.exp Q = ∏ i : ι,
          Real.exp (∑ j ∈ range n, (c i j) ^ 2 * ((τ (j + 1) : ℝ) - τ j) / 2) := by
        dsimp only [Q]; rw [Real.exp_sum]
      rw [hq, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Real.exp_add]
      refine congrArg Real.exp ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [Real.exp_sum, hsum_eq]
  obtain ⟨G, hG_bi, hG_ae⟩ :=
    prod_gridExponential_eq_one_add_indepMultiIto hB hc hτ_mono hτ_le c
  have hprod_L2 : MemLp (fun ω ↦ ∏ i : ι, gridExponential τ (fun j _ ↦ c i j) (B i) n ω) 2 P :=
    ((memLp_const (1 : ℝ)).add (hB.memLp_indepMultiIto hc hG_bi T)).ae_eq hG_ae.symm
  refine ⟨by simpa only [← hexp_eq] using hprod_L2.const_mul (Real.exp Q), ?_⟩
  have hint_prod : ∫ ω, η ω * (∏ i : ι, gridExponential τ (fun j _ ↦ c i j) (B i) n ω) ∂P = 0 := by
    have hae : (fun ω ↦ η ω * ∏ i : ι, gridExponential τ (fun j _ ↦ c i j) (B i) n ω) =ᵐ[P]
        fun ω ↦ η ω + η ω * indepMultiIto hB G T ω :=
      hG_ae.mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω]; ring
    have hmul_int : Integrable (fun ω ↦ η ω * indepMultiIto hB G T ω) P :=
      hη2.integrable_mul (hB.memLp_indepMultiIto hc hG_bi T)
    rw [integral_congr_ae hae, integral_add (hη2.integrable one_le_two) hmul_int,
      hη_const, hη_ito G hG_bi, add_zero]
  have hrew : (fun ω ↦ η ω * Real.exp (∑ i : ι, ∑ j ∈ range n,
        c i j * (B i (τ (j + 1)) ω - B i (τ j) ω))) =
      fun ω ↦ Real.exp Q * (η ω * ∏ i : ι, gridExponential τ (fun j _ ↦ c i j) (B i) n ω) := by
    ext ω; rw [hexp_eq ω]; ring
  rw [hrew, integral_const_mul, hint_prod, mul_zero]

/-- Step 3a: `η dP` vanishes on every joint increment cylinder on `[0, T]`. -/
private lemma setIntegral_preimage_increments_eq_zero_multi
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hmeas : ∀ t, StronglyMeasurable (fun ω (i : ι) ↦ B i t ω)) {T : ℝ≥0} {η : Ω → ℝ}
    (hη2 : MemLp η 2 P) (hη_const : ∫ ω, η ω ∂P = 0)
    (hη_ito : ∀ Z : ι → ℝ≥0 → Ω → ℝ, (∀ i, BrownianIntegrable ℱ P (Z i)) →
      ∫ ω, η ω * indepMultiIto hB Z T ω ∂P = 0)
    {n : ℕ} {τ : ℕ → ℝ≥0} (hτ_mono : Monotone τ) (hτ_le : τ n ≤ T)
    {S : Set (EuclideanSpace ℝ (ι × Fin n))} (hS : MeasurableSet S) :
    let ΔB : Ω → EuclideanSpace ℝ (ι × Fin n) :=
      fun ω ↦ WithLp.toLp 2 (fun p : ι × Fin n ↦ B p.1 (τ (p.2.val + 1)) ω - B p.1 (τ p.2.val) ω)
    ∫ ω in ΔB ⁻¹' S, η ω ∂P = 0 := by
  intro ΔB
  have := hB.isProbabilityMeasure
  let ηp : Ω → ℝ := fun ω ↦ max (η ω) 0
  let ηm : Ω → ℝ := fun ω ↦ max (-η ω) 0
  have hηp_L2 : MemLp ηp 2 P := hη2.sup (memLp_const 0)
  have hηm_L2 : MemLp ηm 2 P := hη2.neg.sup (memLp_const 0)
  have hηp_int : Integrable ηp P := hηp_L2.integrable one_le_two
  have hηm_int : Integrable ηm P := hηm_L2.integrable one_le_two
  let dp : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (ηp ω)
  let dm : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (ηm ω)
  have hdp_aem : AEMeasurable dp P :=
    ENNReal.measurable_ofReal.comp_aemeasurable hηp_int.aemeasurable
  have hdm_aem : AEMeasurable dm P :=
    ENNReal.measurable_ofReal.comp_aemeasurable hηm_int.aemeasurable
  let Pp : Measure Ω := P.withDensity dp
  let Pm : Measure Ω := P.withDensity dm
  have hPp_fin : IsFiniteMeasure Pp := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hηp_int (.of_forall fun _ ↦ le_max_right _ _)]
    exact ENNReal.ofReal_lt_top⟩
  have hPm_fin : IsFiniteMeasure Pm := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hηm_int (.of_forall fun _ ↦ le_max_right _ _)]
    exact ENNReal.ofReal_lt_top⟩
  have hcoord_meas (i : ι) (t : ℝ≥0) : Measurable (B i t) :=
    (measurable_pi_apply i).comp (hmeas t).measurable
  have hΔB_meas : Measurable ΔB :=
    (EuclideanSpace.equiv (ι × Fin n) ℝ).symm.continuous.measurable.comp
      (measurable_pi_iff.mpr fun p ↦ (hcoord_meas p.1 (τ (p.2.val + 1))).sub
        (hcoord_meas p.1 (τ p.2.val)))
  have hsplit_pt (ω : Ω) : ηp ω - ηm ω = η ω := by
    dsimp only [ηp, ηm]
    by_cases h : 0 ≤ η ω
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · push Not at h; rw [max_eq_right h.le, max_eq_left (neg_nonneg.mpr h.le)]; ring
  have hchar : charFun (Pp.map ΔB) = charFun (Pm.map ΔB) := by
    ext v
    rw [charFun_map_eq_charFun_map_inner_one hΔB_meas.aemeasurable v,
      charFun_map_eq_charFun_map_inner_one hΔB_meas.aemeasurable v]
    let X : Ω → ℝ := fun ω ↦ ⟪ΔB ω, v⟫_ℝ
    have hX_meas : Measurable X :=
      (continuous_id.inner continuous_const).measurable.comp hΔB_meas
    have hX_eq (ω : Ω) : X ω = ∑ i : ι, ∑ j ∈ range n,
        (if h : j < n then v (i, ⟨j, h⟩) else 0) * (B i (τ (j + 1)) ω - B i (τ j) ω) := by
      dsimp only [X, ΔB]
      rw [PiLp.inner_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hterm (j : Fin n) :
          ⟪(WithLp.toLp 2 fun p : ι × Fin n ↦
              B p.1 (τ (p.2.val + 1)) ω - B p.1 (τ p.2.val) ω).ofLp (i, j), v.ofLp (i, j)⟫_ℝ =
            (if h : j.val < n then v (i, ⟨j.val, h⟩) else 0) *
              (B i (τ (j.val + 1)) ω - B i (τ j.val) ω) := by
        simp only [j.isLt, ↓reduceDIte, RCLike.inner_apply, conj_trivial]
      simp_rw [hterm]
      exact Fin.sum_univ_eq_sum_range
        (fun j ↦ (if h : j < n then v (i, ⟨j, h⟩) else 0) * (B i (τ (j + 1)) ω - B i (τ j) ω)) n
    have hexp_all (t : ℝ) :
        MemLp (fun ω ↦ Real.exp (t * X ω)) 2 P ∧
          ∫ ω, η ω * Real.exp (t * X ω) ∂P = 0 := by
      let ct : ι → ℕ → ℝ := fun i j ↦ t * (if h : j < n then v (i, ⟨j, h⟩) else 0)
      have hsum_eq (ω : Ω) : t * X ω = ∑ i : ι, ∑ j ∈ range n,
          ct i j * (B i (τ (j + 1)) ω - B i (τ j) ω) := by
        rw [hX_eq ω, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [ct]; ring
      simpa only [← hsum_eq] using
        memLp_exp_sum_and_integral_mul_eq_zero_multi hB hc hη2 hη_const hη_ito hτ_mono hτ_le ct
    have hcont_exp (t : ℝ) : Continuous (fun x : ℝ ↦ Real.exp (t * x)) := by fun_prop
    have hmem_exp (t : ℝ) : t ∈ integrableExpSet id (Pp.map X) := by
      change Integrable (fun x : ℝ ↦ Real.exp (t * x)) (Pp.map X)
      rw [integrable_map_measure (hcont_exp t).aestronglyMeasurable hX_meas.aemeasurable]
      refine (integrable_withDensity_iff_integrable_smul₀' hdp_aem
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mpr ?_
      exact (hηp_L2.integrable_mul (hexp_all t).1).congr (.of_forall fun ω ↦ by
        dsimp only [dp, ηp, Pi.mul_apply, Function.comp_apply]
        rw [ENNReal.toReal_ofReal (le_max_right (η ω) 0), smul_eq_mul])
    have h0_int : (0 : ℝ) ∈ interior (integrableExpSet id (Pp.map X)) := by
      rw [show integrableExpSet id (Pp.map X) = Set.univ from eq_univ_of_forall hmem_exp,
        interior_univ]
      trivial
    have hmgf_eq : mgf id (Pp.map X) = mgf id (Pm.map X) := by
      ext t
      rw [mgf, mgf]
      simp only [id_eq]
      rw [integral_map hX_meas.aemeasurable (hcont_exp t).aestronglyMeasurable,
        integral_map hX_meas.aemeasurable (hcont_exp t).aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul₀ hdp_aem
          (.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
        integral_withDensity_eq_integral_toReal_smul₀ hdm_aem
          (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      have hp_eq : (fun ω ↦ (dp ω).toReal • Real.exp (t * X ω)) =
          fun ω ↦ ηp ω * Real.exp (t * X ω) := by
        ext ω; dsimp only [dp, ηp]
        rw [ENNReal.toReal_ofReal (le_max_right (η ω) 0), smul_eq_mul]
      have hm_eq : (fun ω ↦ (dm ω).toReal • Real.exp (t * X ω)) =
          fun ω ↦ ηm ω * Real.exp (t * X ω) := by
        ext ω; dsimp only [dm, ηm]
        rw [ENNReal.toReal_ofReal (le_max_right (-η ω) 0), smul_eq_mul]
      rw [hp_eq, hm_eq]
      have hp_int : Integrable (fun ω ↦ ηp ω * Real.exp (t * X ω)) P :=
        hηp_L2.integrable_mul (hexp_all t).1
      have hm_int : Integrable (fun ω ↦ ηm ω * Real.exp (t * X ω)) P :=
        hηm_L2.integrable_mul (hexp_all t).1
      have hdiff : (∫ ω, ηp ω * Real.exp (t * X ω) ∂P) -
          (∫ ω, ηm ω * Real.exp (t * X ω) ∂P) = 0 := by
        rw [← integral_sub hp_int hm_int]
        have hsub : (fun ω ↦ ηp ω * Real.exp (t * X ω) - ηm ω * Real.exp (t * X ω)) =
            fun ω ↦ η ω * Real.exp (t * X ω) := by
          ext ω; rw [← sub_mul, hsplit_pt ω]
        rw [hsub, (hexp_all t).2]
      linarith
    exact congrFun (TauCeti.charFun_eq_of_mgf_eq h0_int (EventuallyEq.of_eq hmgf_eq)) 1
  have hmeas_eq : Pp (ΔB ⁻¹' S) = Pm (ΔB ⁻¹' S) := by
    rw [← Measure.map_apply hΔB_meas hS, ← Measure.map_apply hΔB_meas hS,
      Measure.ext_of_charFun hchar]
  rw [withDensity_apply _ (hΔB_meas hS), withDensity_apply _ (hΔB_meas hS),
    ← ofReal_integral_eq_lintegral_ofReal hηp_int.integrableOn
      (.of_forall fun _ ↦ le_max_right _ _),
    ← ofReal_integral_eq_lintegral_ofReal hηm_int.integrableOn
      (.of_forall fun _ ↦ le_max_right _ _)] at hmeas_eq
  have hpos_eq : ∫ ω in ΔB ⁻¹' S, ηp ω ∂P = ∫ ω in ΔB ⁻¹' S, ηm ω ∂P :=
    (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ le_max_right _ _)
      (integral_nonneg fun _ ↦ le_max_right _ _)).mp hmeas_eq
  rw [show η = fun ω ↦ ηp ω - ηm ω from funext fun ω ↦ (hsplit_pt ω).symm,
    integral_sub hηp_int.integrableOn hηm_int.integrableOn, hpos_eq, sub_self]

/-- Step 3b: `η dP` vanishes on every finite cylinder `⋂ t ∈ s, (fun ω i ↦ B i t ω) ⁻¹' A t`. -/
private lemma setIntegral_iInter_eq_zero_multi
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hmeas : ∀ t, StronglyMeasurable (fun ω (i : ι) ↦ B i t ω)) {T : ℝ≥0} {η : Ω → ℝ}
    (hη2 : MemLp η 2 P) (hη_const : ∫ ω, η ω ∂P = 0)
    (hη_ito : ∀ Z : ι → ℝ≥0 → Ω → ℝ, (∀ i, BrownianIntegrable ℱ P (Z i)) →
      ∫ ω, η ω * indepMultiIto hB Z T ω ∂P = 0)
    {s : Finset ℝ≥0} (hsT : ∀ t ∈ s, t ≤ T) {A : ℝ≥0 → Set (ι → ℝ)}
    (hA : ∀ t ∈ s, MeasurableSet (A t)) :
    ∫ ω in ⋂ t ∈ s, (fun ω' (i : ι) ↦ B i t ω') ⁻¹' A t, η ω ∂P = 0 := by
  classical
  let s' : Finset ℝ≥0 := insert 0 s
  have hs'_pos : 0 < s'.card := Finset.card_pos.mpr ⟨0, Finset.mem_insert_self 0 s⟩
  let n : ℕ := s'.card - 1
  have hcard : s'.card = n + 1 := (Nat.sub_add_cancel hs'_pos).symm
  let e : Fin (n + 1) ↪o ℝ≥0 := s'.orderEmbOfFin hcard
  have he_mem (k : Fin (n + 1)) : e k ∈ s' := Finset.orderEmbOfFin_mem s' hcard k
  have he0 : e 0 = 0 := by
    obtain ⟨k, hk⟩ : ∃ k : Fin (n + 1), e k = 0 := by
      have : (0 : ℝ≥0) ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]; exact Finset.mem_insert_self 0 s
      exact this
    exact le_antisymm (hk ▸ e.monotone (Fin.zero_le k)) zero_le
  have he_le_T (k : Fin (n + 1)) : e k ≤ T := by
    rcases Finset.mem_insert.mp (he_mem k) with h0 | hmem
    · rw [h0]; exact zero_le
    · exact hsT _ hmem
  let τ : ℕ → ℝ≥0 := fun j ↦
    if h : j ≤ n then e ⟨j, Nat.lt_succ_of_le h⟩ else e ⟨n, Nat.lt_succ_self n⟩
  have hτ_mono : Monotone τ := by
    intro a b hab; dsimp only [τ]
    split_ifs with ha hb hb
    · exact e.monotone (Fin.mk_le_mk.mpr hab)
    · exact e.monotone (Fin.mk_le_mk.mpr ha)
    · omega
    · exact le_rfl
  have hτ_le : τ n ≤ T := by
    dsimp only [τ]; rw [dite_eq_left le_rfl]; exact he_le_T ⟨n, Nat.lt_succ_self n⟩
  let ΔB : Ω → EuclideanSpace ℝ (ι × Fin n) :=
    fun ω ↦ WithLp.toLp 2 (fun p : ι × Fin n ↦ B p.1 (τ (p.2.val + 1)) ω - B p.1 (τ p.2.val) ω)
  let L : EuclideanSpace ℝ (ι × Fin n) → (Fin (n + 1) → ι → ℝ) :=
    fun x k i ↦ ∑ j : Fin n, if j.val < k.val then x (i, j) else 0
  have hL_meas : Measurable L :=
    measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun i ↦
      Finset.measurable_sum Finset.univ fun j _ ↦ by
        by_cases hjk : j.val < k.val
        · simp only [hjk, ↓reduceIte]; exact (EuclideanSpace.proj (i, j)).continuous.measurable
        · simp only [hjk, ↓reduceIte]; exact measurable_const
  let C : Set (Fin (n + 1) → ι → ℝ) := ⋂ k : Fin (n + 1),
    if e k ∈ s then (fun y : Fin (n + 1) → ι → ℝ ↦ y k) ⁻¹' A (e k) else Set.univ
  have hC_meas : MeasurableSet C := MeasurableSet.iInter fun k ↦ by
    split_ifs with hk
    · exact (measurable_pi_apply k) (hA (e k) hk)
    · exact MeasurableSet.univ
  have hB0_ae : ∀ᵐ ω ∂P, ∀ i : ι, B i 0 ω = 0 :=
    ae_all_iff.mpr fun i ↦ (hB.coord_isFilteredPreBrownianReal i).eval_zero_ae_eq_zero
  have hset_ae : (⋂ t ∈ s, (fun ω' (i : ι) ↦ B i t ω') ⁻¹' A t) =ᵐ[P] ΔB ⁻¹' (L ⁻¹' C) := by
    filter_upwards [hB0_ae] with ω hB0
    have hLΔ (k : Fin (n + 1)) : L (ΔB ω) k = fun i : ι ↦ B i (e k) ω := by
      ext i; dsimp only [L, ΔB]
      have hsum :
          (∑ j : Fin n, if j.val < k.val then B i (τ (j.val + 1)) ω - B i (τ j.val) ω else 0) =
            ∑ j ∈ range k.val, (B i (τ (j + 1)) ω - B i (τ j) ω) := by
        rw [Fin.sum_univ_eq_sum_range
          (fun j ↦ if j < k.val then B i (τ (j + 1)) ω - B i (τ j) ω else 0)]
        rw [← Finset.sum_subset (Finset.range_mono (Nat.lt_succ_iff.mp k.isLt)) (fun j _ hj ↦ by
          rw [ite_eq_right (by simpa [Finset.mem_range] using hj)])]
        exact Finset.sum_congr rfl fun j hj ↦ by rw [ite_eq_left (Finset.mem_range.mp hj)]
      rw [hsum, Finset.sum_range_sub (fun j ↦ B i (τ j) ω)]
      have hτ0 : τ 0 = 0 := by dsimp only [τ]; rw [dite_eq_left (Nat.zero_le n)]; exact he0
      have hτk : τ k.val = e k := by dsimp only [τ]; rw [dite_eq_left (Nat.lt_succ_iff.mp k.isLt)]
      rw [hτk, hτ0, hB0 i, sub_zero]
    simp only [Set.mem_preimage, C, Set.mem_iInter]
    constructor
    · intro hmem k
      by_cases hk : e k ∈ s
      · rw [ite_eq_left hk]; simpa only [Set.mem_preimage, hLΔ k] using hmem (e k) hk
      · rw [ite_eq_right hk]; trivial
    · intro hmem t ht
      obtain ⟨k, rfl⟩ : t ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]; exact Finset.mem_insert_of_mem ht
      have hk := hmem k
      rw [ite_eq_left ht] at hk
      simpa only [Set.mem_preimage, hLΔ k] using hk
  rw [setIntegral_congr_set hset_ae]
  exact setIntegral_preimage_increments_eq_zero_multi hB hc hmeas hη2 hη_const hη_ito hτ_mono hτ_le
    (hL_meas hC_meas)

/-- Step 3c: `η dP` vanishes on `Filtration.natural (fun u ω i ↦ B i u ω) hmeas T`. -/
private lemma setIntegral_eq_zero_of_measurableSet_natural_multi
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hmeas : ∀ t, StronglyMeasurable (fun ω (i : ι) ↦ B i t ω)) {T : ℝ≥0} {η : Ω → ℝ}
    (hη2 : MemLp η 2 P) (hη_const : ∫ ω, η ω ∂P = 0)
    (hη_ito : ∀ Z : ι → ℝ≥0 → Ω → ℝ, (∀ i, BrownianIntegrable ℱ P (Z i)) →
      ∫ ω, η ω * indepMultiIto hB Z T ω ∂P = 0)
    {E : Set Ω} (hE : MeasurableSet[Filtration.natural (fun u ω (i : ι) ↦ B i u ω) hmeas T] E) :
    ∫ ω in E, η ω ∂P = 0 := by
  classical
  have := hB.isProbabilityMeasure
  let Bvec : ℝ≥0 → Ω → (ι → ℝ) := fun u ω i ↦ B i u ω
  let 𝒞 : Set (Set Ω) := {E | ∃ (s : Finset ℝ≥0) (A : ℝ≥0 → Set (ι → ℝ)),
    (∀ t ∈ s, t ≤ T) ∧ (∀ t ∈ s, MeasurableSet (A t)) ∧ E = ⋂ t ∈ s, Bvec t ⁻¹' A t}
  have hpi : IsPiSystem 𝒞 := by
    rintro _ ⟨s₁, A₁, hs₁, hA₁, rfl⟩ _ ⟨s₂, A₂, hs₂, hA₂, rfl⟩ _
    refine ⟨s₁ ∪ s₂, fun t ↦ (if t ∈ s₁ then A₁ t else Set.univ) ∩
        (if t ∈ s₂ then A₂ t else Set.univ),
      fun t ht ↦ (Finset.mem_union.mp ht).elim (hs₁ t) (hs₂ t),
      fun t _ ↦ MeasurableSet.inter
        (by by_cases h1 : t ∈ s₁ <;> [rw [ite_eq_left h1]; rw [ite_eq_right h1]] <;>
          [exact hA₁ t h1; exact MeasurableSet.univ])
        (by by_cases h2 : t ∈ s₂ <;> [rw [ite_eq_left h2]; rw [ite_eq_right h2]] <;>
          [exact hA₂ t h2; exact MeasurableSet.univ]), ?_⟩
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩ t (ht1 | ht2)
      · refine ⟨by rw [ite_eq_left ht1]; exact h1 t ht1, ?_⟩
        by_cases ht2' : t ∈ s₂
        · rw [ite_eq_left ht2']; exact h2 t ht2'
        · rw [ite_eq_right ht2']; trivial
      · refine ⟨?_, by rw [ite_eq_left ht2]; exact h2 t ht2⟩
        by_cases ht1' : t ∈ s₁
        · rw [ite_eq_left ht1']; exact h1 t ht1'
        · rw [ite_eq_right ht1']; trivial
    · intro h
      refine ⟨fun t ht1 ↦ ?_, fun t ht2 ↦ ?_⟩
      · have := (h t (Or.inl ht1)).1; rwa [ite_eq_left ht1] at this
      · have := (h t (Or.inr ht2)).2; rwa [ite_eq_left ht2] at this
  have hgen : Filtration.natural Bvec hmeas T = MeasurableSpace.generateFrom 𝒞 := by
    apply le_antisymm
    · refine iSup₂_le fun t ht ↦ ?_
      rintro _ ⟨U, hU, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom ⟨{t}, fun _ ↦ U,
        fun u hu ↦ by rw [Finset.mem_singleton.mp hu]; exact ht, fun _ _ ↦ hU, by ext ω; simp⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨s, A, hsT, hA, rfl⟩
      refine MeasurableSet.biInter s.countable_toSet fun t ht ↦ ?_
      exact ((Filtration.stronglyAdapted_natural hmeas t).measurable.mono
        ((Filtration.natural Bvec hmeas).mono (hsT t ht)) le_rfl) (hA t ht)
  refine MeasurableSpace.induction_on_inter hgen hpi (C := fun s _ ↦ ∫ ω in s, η ω ∂P = 0)
    (by simp) ?_ ?_ ?_ E hE
  · rintro _ ⟨s, A, hsT, hA, rfl⟩
    exact setIntegral_iInter_eq_zero_multi hB hc hmeas hη2 hη_const hη_ito hsT hA
  · intro s hs hzero
    have hadd := integral_add_compl ((Filtration.natural Bvec hmeas).le T s hs)
      (hη2.integrable one_le_two)
    linarith
  · intro f hdisj hf hzero
    rw [integral_iUnion (fun n ↦ (Filtration.natural Bvec hmeas).le T (f n) (hf n)) hdisj
      (hη2.integrable one_le_two).integrableOn]
    simp [hzero]

/-- Step 3d: Orthogonal `ℱ T`-measurable `η ∈ L²(P)` vanishes `P`-a.e. under `hnat`. -/
private lemma ae_eq_zero_of_orthogonal_to_multiRepr
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hmeas : ∀ t, StronglyMeasurable (fun ω (i : ι) ↦ B i t ω)) {T : ℝ≥0}
    (hnat : ℱ T ≤ (Filtration.natural (fun u ω (i : ι) ↦ B i u ω) hmeas).nullAugment P T)
    {η : Ω → ℝ} (hηm : StronglyMeasurable[ℱ T] η) (hη2 : MemLp η 2 P)
    (hη_const : ∫ ω, η ω ∂P = 0)
    (hη_ito : ∀ Z : ι → ℝ≥0 → Ω → ℝ, (∀ i, BrownianIntegrable ℱ P (Z i)) →
      ∫ ω, η ω * indepMultiIto hB Z T ω ∂P = 0) :
    η =ᵐ[P] 0 := by
  have := hB.isProbabilityMeasure
  have hset (E : Set Ω) (hE : MeasurableSet[ℱ T] E) : ∫ ω in E, η ω ∂P = 0 := by
    obtain ⟨E', hE', hEE'⟩ := (Filtration.measurableSet_nullAugment_iff _ P T E).mp (hnat E hE)
    rw [setIntegral_congr_set hEE']
    exact setIntegral_eq_zero_of_measurableSet_natural_multi hB hc hmeas hη2 hη_const hη_ito hE'
  have hpos_set : MeasurableSet[ℱ T] {ω | 0 ≤ η ω} := hηm.measurable measurableSet_Ici
  have hneg_set : MeasurableSet[ℱ T] {ω | η ω ≤ 0} := hηm.measurable measurableSet_Iic
  have hpos_ae : ∀ᵐ ω ∂P.restrict {ω | 0 ≤ η ω}, η ω = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_mem (ℱ.le T _ hpos_set)).mono fun _ hω ↦ hω)
      (hη2.integrable one_le_two).integrableOn).mp (hset _ hpos_set)
  have hneg_ae : ∀ᵐ ω ∂P.restrict {ω | η ω ≤ 0}, -η ω = 0 := by
    refine (integral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_mem (ℱ.le T _ hneg_set)).mono fun _ hω ↦ neg_nonneg.mpr hω)
      (hη2.integrable one_le_two).neg.integrableOn).mp ?_
    rw [integral_neg, hset _ hneg_set, neg_zero]
  rw [ae_restrict_iff' (ℱ.le T _ hpos_set)] at hpos_ae
  rw [ae_restrict_iff' (ℱ.le T _ hneg_set)] at hneg_ae
  filter_upwards [hpos_ae, hneg_ae] with ω hp hn
  rcases le_total 0 (η ω) with h | h
  · exact hp h
  · exact neg_eq_zero.mp (hn h)

end MultiScalarReprProof

namespace ProbabilityTheory.IsFilteredIndepPreBrownian

section MultiScalarRepresentation

variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}

/-- **Multidimensional Brownian Martingale Representation Theorem (terminal form)**: for a finite
family `B` of mutually independent continuous filtered Brownian motions satisfying
`ℱ T ≤ (Filtration.natural (fun u ω i ↦ B i u ω) hmeas).nullAugment P T`, every `ℱ T`-strongly
measurable `ξ ∈ L²(P)` is `P`-a.e. equal to `(∫ ω', ξ ω' ∂P) + indepMultiIto hB Z T` for some
`BrownianIntegrable` family `Z` vanishing for `t > T`. -/
theorem exists_brownianIntegrable_ae_eq_integral_add_indepMultiIto
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hmeas : ∀ t, StronglyMeasurable (fun ω (i : ι) ↦ B i t ω)) {T : ℝ≥0}
    (hnat : ℱ T ≤ (Filtration.natural (fun u ω (i : ι) ↦ B i u ω) hmeas).nullAugment P T)
    {ξ : Ω → ℝ} (hξm : StronglyMeasurable[ℱ T] ξ) (hξ2 : MemLp ξ 2 P) :
    ∃ Z : ι → ℝ≥0 → Ω → ℝ, (∀ i, BrownianIntegrable ℱ P (Z i)) ∧
      (∀ i t ω, T < t → Z i t ω = 0) ∧
      ξ =ᵐ[P] fun ω ↦ (∫ ω', ξ ω' ∂P) + indepMultiIto hB Z T ω := by
  have := hB.isProbabilityMeasure
  let S : Submodule ℝ (Lp ℝ 2 P) := multiReprSubmodule hB hc T
  have : CompleteSpace S := (isClosed_multiReprSubmodule hB hc T).completeSpace_coe
  have : S.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace S
  let x : Lp ℝ 2 P := hξ2.toLp ξ
  obtain ⟨u, huS, hxu_orth⟩ := Submodule.HasOrthogonalProjection.exists_orthogonal (K := S) x
  obtain ⟨c, Z, hZ, hu_ae⟩ := huS
  let η : Ω → ℝ := fun ω ↦ ξ ω - (c + indepMultiIto hB Z T ω)
  have hηm : StronglyMeasurable[ℱ T] η :=
    hξm.sub (stronglyMeasurable_const.add ((hB.martingale_indepMultiIto hc hZ).stronglyAdapted T))
  have hη2 : MemLp η 2 P := hξ2.sub ((memLp_const c).add (hB.memLp_indepMultiIto hc hZ T))
  have hxu_ae : ((x - u : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P] η := by
    filter_upwards [Lp.coeFn_sub x u, hξ2.coeFn_toLp, hu_ae] with ω hsub hx hu
    simp only [Pi.sub_apply] at hsub; rw [hsub, hx, hu]
  have horth_inner (v : Lp ℝ 2 P) (hv : v ∈ S) : ∫ ω, η ω * (v : Ω → ℝ) ω ∂P = 0 := by
    have h0 : ⟪v, x - u⟫_ℝ = 0 := hxu_orth v hv
    rw [L2.inner_def] at h0
    rw [← h0]
    refine integral_congr_ae (hxu_ae.mono fun ω hω ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, conj_trivial, hω]
  have hη_const : ∫ ω, η ω ∂P = 0 := by
    let oneLp : Lp ℝ 2 P := (memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ))
    have hone_ae : (oneLp : Ω → ℝ) =ᵐ[P] fun _ ↦ (1 : ℝ) := (memLp_const (1 : ℝ)).coeFn_toLp
    have hone_mem : oneLp ∈ S := ⟨1, 0, fun _ ↦ brownianIntegrable_zero_const, by
      filter_upwards [hone_ae, (hB.indepMultiIto_zero_indist hc).ae_eq_eval T] with ω h1 h0
      rw [h1, h0]; simp⟩
    rw [← horth_inner oneLp hone_mem]
    exact integral_congr_ae (hone_ae.mono fun ω h1 ↦ by dsimp only at h1 ⊢; rw [h1, mul_one])
  have hη_ito (H : ι → ℝ≥0 → Ω → ℝ) (hH : ∀ i, BrownianIntegrable ℱ P (H i)) :
      ∫ ω, η ω * indepMultiIto hB H T ω ∂P = 0 := by
    let HLp : Lp ℝ 2 P := (hB.memLp_indepMultiIto hc hH T).toLp (indepMultiIto hB H T)
    have hH_ae : (HLp : Ω → ℝ) =ᵐ[P] indepMultiIto hB H T :=
      (hB.memLp_indepMultiIto hc hH T).coeFn_toLp
    have hH_mem : HLp ∈ S := ⟨0, H, hH, hH_ae.mono fun _ hω ↦ by dsimp only; rw [hω, zero_add]⟩
    rw [← horth_inner HLp hH_mem]
    exact integral_congr_ae (hH_ae.mono fun _ hω ↦ by dsimp only; rw [hω])
  have hη0 : η =ᵐ[P] 0 :=
    ae_eq_zero_of_orthogonal_to_multiRepr hB hc hmeas hnat hηm hη2 hη_const hη_ito
  have hξ_eq : ξ =ᵐ[P] fun ω ↦ c + indepMultiIto hB Z T ω :=
    hη0.mono fun _ hω ↦ sub_eq_zero.mp hω
  have hc_eq : c = ∫ ω', ξ ω' ∂P := by
    rw [integral_congr_ae hξ_eq,
      integral_add (integrable_const c) ((hB.memLp_indepMultiIto hc hZ T).integrable one_le_two),
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      hB.integral_indepMultiIto_eq_zero hc hZ T, add_zero]
  refine ⟨fun i t ω ↦ if t ≤ T then Z i t ω else 0, fun i ↦ (hZ i).ite_le_const T,
    fun _ _ _ ht ↦ ite_eq_right (not_le_of_gt ht), ?_⟩
  have hcut := (hB.indepMultiIto_indicator_Iic_indist hc hZ T).ae_eq_eval T
  simp only [min_self] at hcut
  filter_upwards [hξ_eq, hcut] with ω hξω hcutω
  rw [hξω, hc_eq, hcutω]

/-- **Multidimensional conditional expectation representation**: under the natural filtration
bound at horizon `T`, `P[ξ | ℱ t] =ᵐ[P] (∫ ω', ξ ω' ∂P) + indepMultiIto hB Z t` for all `t ≤ T`. -/
theorem exists_brownianIntegrable_condExp_ae_eq_indepMultiIto
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hmeas : ∀ t, StronglyMeasurable (fun ω (i : ι) ↦ B i t ω)) {T : ℝ≥0}
    (hnat : ℱ T ≤ (Filtration.natural (fun u ω (i : ι) ↦ B i u ω) hmeas).nullAugment P T)
    {ξ : Ω → ℝ} (hξm : StronglyMeasurable[ℱ T] ξ) (hξ2 : MemLp ξ 2 P) :
    ∃ Z : ι → ℝ≥0 → Ω → ℝ, (∀ i, BrownianIntegrable ℱ P (Z i)) ∧
      (∀ i t ω, T < t → Z i t ω = 0) ∧
      ∀ t ≤ T, P[ξ | ℱ t] =ᵐ[P] fun ω ↦ (∫ ω', ξ ω' ∂P) + indepMultiIto hB Z t ω := by
  have := hB.isProbabilityMeasure
  obtain ⟨Z, hZ, hZ0, hrepr⟩ :=
    hB.exists_brownianIntegrable_ae_eq_integral_add_indepMultiIto hc hmeas hnat hξm hξ2
  refine ⟨Z, hZ, hZ0, fun t ht ↦ ?_⟩
  let c : ℝ := ∫ ω', ξ ω' ∂P
  have hI_int : Integrable (indepMultiIto hB Z T) P :=
    (hB.memLp_indepMultiIto hc hZ T).integrable one_le_two
  have h1 := condExp_congr_ae (m := ℱ t) hrepr
  have h2 : P[fun ω ↦ c + indepMultiIto hB Z T ω | ℱ t] =ᵐ[P]
      P[fun _ ↦ c | ℱ t] + P[indepMultiIto hB Z T | ℱ t] :=
    condExp_add (m := ℱ t) (integrable_const (μ := P) c) hI_int
  have h3 := (hB.martingale_indepMultiIto hc hZ).condExp_ae_eq ht
  filter_upwards [h1, h2, h3] with ω h1ω h2ω h3ω
  rw [h1ω, h2ω, Pi.add_apply, condExp_const (ℱ.le t) c, h3ω]

/-- **Multidimensional `L²`-martingale representation on `[0, T]`**: every `(ℱ, P)`-martingale `M`
with `M T ∈ L²(P)` is represented on `[0, T]` as `(∫ ω', M 0 ω' ∂P) + indepMultiIto hB Z t`. -/
theorem exists_brownianIntegrable_martingale_ae_eq_indepMultiIto
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hmeas : ∀ t, StronglyMeasurable (fun ω (i : ι) ↦ B i t ω)) {T : ℝ≥0}
    (hnat : ℱ T ≤ (Filtration.natural (fun u ω (i : ι) ↦ B i u ω) hmeas).nullAugment P T)
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ P) (hMT2 : MemLp (M T) 2 P) :
    ∃ Z : ι → ℝ≥0 → Ω → ℝ, (∀ i, BrownianIntegrable ℱ P (Z i)) ∧
      (∀ i t ω, T < t → Z i t ω = 0) ∧
      ∀ t ≤ T, M t =ᵐ[P] fun ω ↦ (∫ ω', M 0 ω' ∂P) + indepMultiIto hB Z t ω := by
  have := hB.isProbabilityMeasure
  obtain ⟨Z, hZ, hZ0, hce⟩ :=
    hB.exists_brownianIntegrable_condExp_ae_eq_indepMultiIto hc hmeas hnat (hM.stronglyAdapted T)
      hMT2
  have hmean : ∫ ω', M T ω' ∂P = ∫ ω', M 0 ω' ∂P := by
    have hset := hM.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ T) MeasurableSet.univ
    simpa only [Measure.restrict_univ] using hset.symm
  refine ⟨Z, hZ, hZ0, fun t ht ↦ ?_⟩
  filter_upwards [(hM.condExp_ae_eq ht).symm, hce t ht] with ω h1 h2
  rw [h1, h2, hmean]

end MultiScalarRepresentation

end ProbabilityTheory.IsFilteredIndepPreBrownian

end
end
