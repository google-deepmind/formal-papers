module

public import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
public import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
public import PaperLib.Probability.StochasticCalculus.MultiIto
public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.OneDimIto
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Probability.BrownianMotion.UsualFiltration

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.MultiExponentialCLT
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.MultiChannelIto
import PaperLib.Probability.StochasticIntegration.Elementary
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.Probability.BrownianMotion.Integral.Elementary
import TauCeti.Probability.Finance.SimpleStrategy.Approximation
import TauCeti.Probability.Moments.Determinacy
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Multidimensional Brownian Martingale Representation Theorem

This module proves the **Multidimensional Brownian Martingale Representation Theorem** on a finite
horizon `[0, T]` under standard Lean axioms for a finite family of independent continuous filtered
Brownian motions `hB : ProbabilityTheory.IsFilteredIndepPreBrownian ℱ B P` (`[Fintype ι]`,
`B : ι → ℝ≥0 → Ω → ℝ`), without ambient completeness or right-continuity hypotheses on `ℱ`.

Given `ℱ T ≤ (Filtration.natural (fun u ω i ↦ B i u ω) hmeas).nullAugment P T`, every
`ℱ T`-strongly measurable `ξ ∈ L²(P)` admits a coordinatewise `((timeMeasure T).prod P)`-a.e.
unique family `Z : ι → ℝ≥0 → Ω → ℝ` with `∀ i, BrownianIntegrable ℱ P (Z i)` vanishing after `T`
such that
$$\xi = \mathbb{E}[\xi] + \sum_{i \in \iota} \int_0^T Z^{(i)}_s\,\mathrm{d}B^{(i)}_s
  \quad P\text{-a.s.},$$
and hence `P[ξ | ℱ t] =ᵐ[P] E[ξ] + indepMultiIto hB Z t` for all `t ≤ T`.

## Main declarations

* `ProbabilityTheory.IsFilteredIndepPreBrownian.brownianIntegrable_ae_eq_of_indepMultiIto_ae_eq`,
  `ProbabilityTheory.IsFilteredIndepPreBrownian.eq_and_ae_eq_of_const_add_indepMultiIto_ae_eq`
* `ProbabilityTheory.IsFilteredIndepPreBrownian.integral_sq_sub_integral_eq_of_repr`,
  `ProbabilityTheory.IsFilteredIndepPreBrownian.integral_sq_eq_sq_integral_add_of_repr`,
  `ProbabilityTheory.IsFilteredIndepPreBrownian.condExp_ae_eq_integral_add_indepMultiIto_of_repr`
* `ProbabilityTheory.IsFilteredIndepPreBrownian`:
  `exists_brownianIntegrable_ae_eq_integral_add_indepMultiIto`,
  `exists_brownianIntegrable_condExp_ae_eq`, `exists_brownianIntegrable_martingale_ae_eq`,
  `exists_vector_martingale_repr`
* `ProbabilityTheory.IsFilteredIndepPreBrownian.multiMartingaleReprIntegrand`,
  `multiMartingaleReprIntegrand_def`, `brownianIntegrable_multiMartingaleReprIntegrand`,
  `multiMartingaleReprIntegrand_eq_zero_of_gt`, `multiMartingaleReprIntegrand_ae_eq`,
  `multiMartingaleReprIntegrand_condExp_ae_eq`, `multiMartingaleReprIntegrand_ae_eq_of_repr`,
  `multiMartingaleReprIntegrand_congr_ae`, `multiMartingaleReprIntegrand_const_ae_eq`,
  `multiMartingaleReprIntegrand_add_ae_eq`, `multiMartingaleReprIntegrand_const_mul_ae_eq`
* `TauCeti.Probability.IsPreBrownianVector`:
  `exists_brownianIntegrable_natural`,
  `exists_brownianIntegrable_ambientNullAugmentation_natural`
* `ProbabilityTheory.exists_multi_brownian_martingale_repr_multiWienerSpace`,
  `ProbabilityTheory.exists_not_representable_multi_enlarged_filtration`

## References

* Shaolin Ji, Shige Peng, Ying Peng, Xichuan Zhang, *A Novel Control Method for Solving
  High-Dimensional Hamiltonian Systems Through Deep Neural Networks*, arXiv:2111.02636 (2021)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace

namespace ProbabilityTheory

/-! ### Private Helpers: Step 1 (Closedness of the Representable Subspace) -/

section Step1Closedness

variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

private lemma brownianIntegrable_zero [IsProbabilityMeasure P] :
    BrownianIntegrable ℱ P (0 : ℝ≥0 → Ω → ℝ) :=
  ⟨stronglyMeasurable_const, fun _ ↦ memLp_const 0⟩

private lemma indepMultiIto_zero_ae_eq (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω)) (t : ℝ≥0) :
    indepMultiIto hB (0 : ι → ℝ≥0 → Ω → ℝ) t =ᵐ[P] 0 :=
  (ae_all_iff.mpr fun i ↦ ((hB.coord_isFilteredPreBrownianReal i).itoIntegral_zero_indist
    (hc i)).ae_eq_eval t).mono fun _ hω ↦ by
      simp [indepMultiIto_apply, Finset.sum_eq_zero fun i _ ↦ hω i]

private lemma indepMultiIto_add_ae_eq (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {H K : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ i, BrownianIntegrable ℱ P (H i))
    (hK : ∀ i, BrownianIntegrable ℱ P (K i)) (t : ℝ≥0) :
    indepMultiIto hB (H + K) t =ᵐ[P] fun ω ↦ indepMultiIto hB H t ω + indepMultiIto hB K t ω :=
  (ae_all_iff.mpr fun i ↦ ((hB.coord_isFilteredPreBrownianReal i).itoIntegral_add_indist
    (hc i) (hH i) (hK i)).ae_eq_eval t).mono fun _ hω ↦ by
      simp only [indepMultiIto_apply, Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ hω i

private lemma indepMultiIto_sub_ae_eq (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {H K : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ i, BrownianIntegrable ℱ P (H i))
    (hK : ∀ i, BrownianIntegrable ℱ P (K i)) (t : ℝ≥0) :
    indepMultiIto hB (H - K) t =ᵐ[P] fun ω ↦ indepMultiIto hB H t ω - indepMultiIto hB K t ω :=
  (ae_all_iff.mpr fun i ↦ ((hB.coord_isFilteredPreBrownianReal i).itoIntegral_sub_indist
    (hc i) (hH i) (hK i)).ae_eq_eval t).mono fun _ hω ↦ by
      simp only [indepMultiIto_apply, Pi.sub_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ hω i

private lemma indepMultiIto_const_mul_ae_eq (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ i, BrownianIntegrable ℱ P (H i)) (r : ℝ) (t : ℝ≥0) :
    indepMultiIto hB (fun i s ω ↦ r * H i s ω) t =ᵐ[P]
      fun ω ↦ r * indepMultiIto hB H t ω :=
  (ae_all_iff.mpr fun i ↦ ((hB.coord_isFilteredPreBrownianReal i).itoIntegral_const_mul_indist
    (hc i) (hH i) r).ae_eq_eval t).mono fun _ hω ↦ by
      simp only [indepMultiIto_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ hω i

private lemma indepMultiIto_indicator_Iic_ae_eq (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ i, BrownianIntegrable ℱ P (H i)) (T : ℝ≥0) :
    indepMultiIto hB (fun i s ω ↦ if s ≤ T then H i s ω else 0) T =ᵐ[P]
      indepMultiIto hB H T :=
  (ae_all_iff.mpr fun i ↦ ((hB.coord_isFilteredPreBrownianReal i).itoIntegral_indicator_Iic_indist
    (hc i) (hH i) T).ae_eq_eval T).mono fun _ hω ↦ by
      simp only [indepMultiIto_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by simpa only [min_self] using hω i

private lemma integral_sq_indepMultiIto_eq_sum_prod (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ i, BrownianIntegrable ℱ P (H i)) (t : ℝ≥0) :
    ∫ ω, (indepMultiIto hB H t ω) ^ 2 ∂P =
      ∑ i : ι, ∫ p, (H i p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) := by
  have := hB.isProbabilityMeasure
  rw [hB.integral_sq_indepMultiIto hc hH t]; simp_rw [multiItoQuadVar_apply]
  rw [integral_finsetSum Finset.univ fun i _ ↦ by
    simpa only [itoQuadVar_def, timeMeasure_def, ← nnvolume_def, Function.uncurry_def] using
      ((hH i).memLp_timeMeasure t).integrable_sq.integral_prod_right]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfub := integral_prod_symm (fun p : ℝ≥0 × Ω ↦ (H i p.1 p.2) ^ 2)
    ((hH i).memLp_timeMeasure t).integrable_sq
  simpa only [itoQuadVar_apply, timeMeasure_def, ← nnvolume_def] using hfub.symm

private lemma Lp_norm_sq_eq_integral_sq {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (u : Lp ℝ 2 ν) : ‖u‖ ^ 2 = ∫ x, (u x) ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (.of_forall fun _ ↦ by
    dsimp only; rw [RCLike.inner_apply, conj_trivial, sq])

private def multiReprSubmodule (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω)) (T : ℝ≥0) : Submodule ℝ (Lp ℝ 2 P) where
  carrier := {x : Lp ℝ 2 P | ∃ (c : ℝ) (Z : ι → ℝ≥0 → Ω → ℝ),
    (∀ i, BrownianIntegrable ℱ P (Z i)) ∧ (x : Ω → ℝ) =ᵐ[P] fun ω ↦ c + indepMultiIto hB Z T ω}
  zero_mem' := by
    have := hB.isProbabilityMeasure
    refine ⟨0, 0, fun _ ↦ brownianIntegrable_zero, ?_⟩
    filter_upwards [Lp.coeFn_zero ℝ 2 P, indepMultiIto_zero_ae_eq hB hc T] with ω h0 hI
    rw [h0, hI]; simp
  add_mem' := by
    rintro x y ⟨c₁, Z₁, hZ₁, hx⟩ ⟨c₂, Z₂, hZ₂, hy⟩
    refine ⟨c₁ + c₂, Z₁ + Z₂, fun i ↦ (hZ₁ i).add (hZ₂ i), ?_⟩
    filter_upwards [Lp.coeFn_add x y, hx, hy,
      indepMultiIto_add_ae_eq hB hc hZ₁ hZ₂ T] with ω hadd h1 h2 hI
    simp only [Pi.add_apply] at hadd; rw [hadd, h1, h2, hI]; ring
  smul_mem' := by
    rintro r x ⟨c, Z, hZ, hx⟩
    refine ⟨r * c, fun i t ω ↦ r * Z i t ω, fun i ↦ (hZ i).const_mul r, ?_⟩
    filter_upwards [Lp.coeFn_smul r x, hx,
      indepMultiIto_const_mul_ae_eq hB hc hZ r T] with ω hsmul h1 hI
    simp only [Pi.smul_apply, smul_eq_mul] at hsmul; rw [hsmul, h1, hI]; ring

private lemma exists_brownianIntegrable_ae_eq_of_tendsto_eLpNorm [IsProbabilityMeasure P]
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
    exact (Measurable.ite (ℱ.measurable_fst_predictable measurableSet_Iic)
      (Measurable.limsup hmeas_seq).ereal_toReal measurable_const).stronglyMeasurable
  have hZLim_ae : Function.uncurry ZLim =ᵐ[μ] (g : ℝ≥0 × Ω → ℝ) := by
    have hnull : μ ((Ioc 0 T)ᶜ ×ˢ (Set.univ : Set Ω)) = 0 := by
      rw [Measure.prod_prod, timeMeasure_def, Measure.restrict_apply measurableSet_Ioc.compl,
        compl_inter_self, measure_empty, zero_mul]
    have hle_ae : ∀ᵐ q ∂μ, q.1 ≤ T := by
      filter_upwards [compl_mem_ae_iff.mpr hnull] with q hq
      exact (by by_contra hnot; exact hq ⟨hnot, trivial⟩ : q.1 ∈ Ioc 0 T).2
    filter_upwards [hφ_ae, hle_ae] with q hlim hqle
    change (if q.1 ≤ T then _ else 0) = g q
    have hlim_e : Tendsto (fun j ↦ (Z (φ j) q.1 q.2 : EReal)) atTop (𝓝 (g q : EReal)) :=
      (continuous_coe_real_ereal.tendsto (g q)).comp hlim
    rw [ite_eq_left hqle, hlim_e.limsup_eq, EReal.toReal_coe]
  refine ⟨ZLim, ⟨hZLim_pred, fun S' ↦ ?_⟩, hZLim_ae⟩
  rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← timeMeasure_def]
  have haesm (S'' : ℝ≥0) :
      AEStronglyMeasurable (Function.uncurry ZLim) ((timeMeasure S'').prod P) :=
    (hZLim_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top (haesm S')]
  refine lt_of_le_of_lt ?_ ((memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    (haesm T)).mp ((Lp.memLp g).ae_eq hZLim_ae.symm))
  have hsub_meas : ((timeMeasure S').prod P).restrict (Iic T ×ˢ Set.univ) ≤ μ := by
    rw [← Measure.prod_restrict]; refine Measure.prod_mono ?_ Measure.restrict_le_self
    rw [timeMeasure_def, timeMeasure_def, Measure.restrict_restrict measurableSet_Iic]
    exact Measure.restrict_mono (s := Iic T ∩ Ioc 0 S') (s' := Ioc 0 T)
      (fun _ ht ↦ ⟨ht.2.1, ht.1⟩) le_rfl
  calc ∫⁻ q, ‖Function.uncurry ZLim q‖ₑ ^ (2 : ℝ≥0∞).toReal ∂((timeMeasure S').prod P)
      = ∫⁻ q in Iic T ×ˢ Set.univ, ‖Function.uncurry ZLim q‖ₑ ^ (2 : ℝ≥0∞).toReal
          ∂((timeMeasure S').prod P) := by
        symm; refine setLIntegral_eq_of_support_subset fun q hq ↦ ⟨?_, trivial⟩
        by_contra hnot; apply hq; dsimp only
        rw [show Function.uncurry ZLim q = 0 from ite_eq_right (show ¬ q.1 ≤ T from hnot),
          eNorm_zero, ENNReal.zero_rpow_of_pos (by norm_num)]
    _ ≤ ∫⁻ q, ‖Function.uncurry ZLim q‖ₑ ^ (2 : ℝ≥0∞).toReal ∂μ :=
        lintegral_mono' hsub_meas le_rfl

private lemma isClosed_multiReprSubmodule (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω)) (T : ℝ≥0) :
    IsClosed (multiReprSubmodule hB hc T : Set (Lp ℝ 2 P)) := by
  classical
  have := hB.isProbabilityMeasure
  rw [← isSeqClosed_iff_isClosed]; intro x y hx htend; choose c Z hp_bi hp_eq using hx
  let oneLp : Lp ℝ 2 P := (memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ))
  have hone_ae : (oneLp : Ω → ℝ) =ᵐ[P] fun _ ↦ (1 : ℝ) := (memLp_const (1 : ℝ)).coeFn_toLp
  have hc_eq (k : ℕ) : c k = ∫ ω, (x k : Ω → ℝ) ω ∂P := by
    rw [integral_congr_ae (hp_eq k), integral_add (integrable_const _)
        ((hB.memLp_indepMultiIto hc (hp_bi k) T).integrable one_le_two),
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      hB.integral_indepMultiIto_eq_zero hc (hp_bi k) T, add_zero]
  have hinner_eq (u : Lp ℝ 2 P) : ⟪oneLp, u⟫_ℝ = ∫ ω, (u : Ω → ℝ) ω ∂P := by
    rw [L2.inner_def]
    exact integral_congr_ae (hone_ae.mono fun _ h1 ↦ by
      dsimp only at h1 ⊢; rw [h1, RCLike.inner_apply, conj_trivial, mul_one])
  let cLim : ℝ := ∫ ω, (y : Ω → ℝ) ω ∂P
  have hc_tend : Tendsto c atTop (𝓝 cLim) := by
    change Tendsto c atTop (𝓝 (∫ ω, (y : Ω → ℝ) ω ∂P)); rw [← hinner_eq y]
    exact (((continuous_const.inner continuous_id).tendsto y).comp htend).congr fun k ↦
      (hinner_eq (x k)).trans (hc_eq k).symm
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
  have hdist_sq {H₁ H₂ : ι → ℝ≥0 → Ω → ℝ} (hH₁ : ∀ i, BrownianIntegrable ℱ P (H₁ i))
      (hH₂ : ∀ i, BrownianIntegrable ℱ P (H₂ i)) {u₁ u₂ : Lp ℝ 2 P} {v₁ v₂ : ι → Lp ℝ 2 μ}
      (hu₁ : (u₁ : Ω → ℝ) =ᵐ[P] indepMultiIto hB H₁ T)
      (hu₂ : (u₂ : Ω → ℝ) =ᵐ[P] indepMultiIto hB H₂ T)
      (hv₁ : ∀ i, (v₁ i : ℝ≥0 × Ω → ℝ) =ᵐ[μ] Function.uncurry (H₁ i))
      (hv₂ : ∀ i, (v₂ i : ℝ≥0 × Ω → ℝ) =ᵐ[μ] Function.uncurry (H₂ i)) :
      dist u₁ u₂ ^ 2 = ∑ i : ι, dist (v₁ i) (v₂ i) ^ 2 := by
    rw [dist_eq_norm, Lp_norm_sq_eq_integral_sq]
    have hsub_I : ((u₁ - u₂ : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P] indepMultiIto hB (H₁ - H₂) T := by
      filter_upwards [Lp.coeFn_sub u₁ u₂, hu₁, hu₂,
        indepMultiIto_sub_ae_eq hB hc hH₁ hH₂ T] with ω hs h1 h2 hI
      simp only [Pi.sub_apply] at hs; rw [hs, h1, h2, hI]
    rw [integral_congr_ae (show (fun ω ↦ ((u₁ - u₂ : Lp ℝ 2 P) ω) ^ 2) =ᵐ[P]
          fun ω ↦ indepMultiIto hB (H₁ - H₂) T ω ^ 2 from
        hsub_I.mono fun _ h ↦ by dsimp only at h ⊢; rw [h]),
      integral_sq_indepMultiIto_eq_sum_prod hB hc (H := H₁ - H₂) (fun i ↦ (hH₁ i).sub (hH₂ i)) T]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dist_eq_norm, Lp_norm_sq_eq_integral_sq]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (v₁ i) (v₂ i), hv₁ i, hv₂ i] with q hs h1 h2
    simp only [Pi.sub_apply] at hs
    change (H₁ i q.1 q.2 - H₂ i q.1 q.2) ^ 2 = ((v₁ i - v₂ i : Lp ℝ 2 μ) q) ^ 2
    rw [hs, h1, h2]; rfl
  have hg_cauchy (i : ι) : CauchySeq (gLp i) := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hILp_tend.cauchySeq ε hε
    refine ⟨N, fun m hm k hk ↦ ?_⟩
    have hsq_eq := hdist_sq (hp_bi m) (hp_bi k)
      (hB.memLp_indepMultiIto hc (hp_bi m) T).coeFn_toLp
      (hB.memLp_indepMultiIto hc (hp_bi k) T).coeFn_toLp
      (fun j ↦ ((hp_bi m j).memLp_timeMeasure T).coeFn_toLp)
      (fun j ↦ ((hp_bi k j).memLp_timeMeasure T).coeFn_toLp)
    have hle_sq : dist (gLp i m) (gLp i k) ^ 2 ≤ dist (ILp m) (ILp k) ^ 2 :=
      hsq_eq ▸ Finset.single_le_sum (f := fun j ↦ dist (gLp j m) (gLp j k) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have hle : dist (gLp i m) (gLp i k) ≤ dist (ILp m) (ILp k) := by
      nlinarith [dist_nonneg (x := gLp i m) (y := gLp i k), dist_nonneg (x := ILp m) (y := ILp k)]
    exact hle.trans_lt (hN m hm k hk)
  choose g hg_tend using fun i ↦ cauchySeq_tendsto_of_complete (hg_cauchy i)
  have hg_eLp (i : ι) : Tendsto (fun k ↦ eLpNorm
      (Function.uncurry (Z k i) - (g i : ℝ≥0 × Ω → ℝ)) 2 μ) atTop (𝓝 0) := by
    refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' (gLp i) (g i)).mp (hg_tend i)).congr fun k ↦
      eLpNorm_congr_ae ?_
    filter_upwards [((hp_bi k i).memLp_timeMeasure T).coeFn_toLp] with q hq
    change (gLp i k : ℝ≥0 × Ω → ℝ) q - g i q = Z k i q.1 q.2 - g i q; rw [hq]; rfl
  choose ZLim hZLim_bi hZLim_ae using fun i ↦
    exists_brownianIntegrable_ae_eq_of_tendsto_eLpNorm (fun k ↦ hp_bi k i) (hg_eLp i)
  let ILimLp : Lp ℝ 2 P :=
    (hB.memLp_indepMultiIto hc hZLim_bi T).toLp (indepMultiIto hB ZLim T)
  have hILim_tend : Tendsto ILp atTop (𝓝 ILimLp) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hsq_eq (k : ℕ) : dist (ILp k) ILimLp ^ 2 = ∑ i : ι, dist (gLp i k) (g i) ^ 2 :=
      hdist_sq (hp_bi k) hZLim_bi (hB.memLp_indepMultiIto hc (hp_bi k) T).coeFn_toLp
        (hB.memLp_indepMultiIto hc hZLim_bi T).coeFn_toLp
        (fun i ↦ ((hp_bi k i).memLp_timeMeasure T).coeFn_toLp) (fun i ↦ (hZLim_ae i).symm)
    have hsq_tend : Tendsto (fun k ↦ dist (ILp k) ILimLp ^ 2) atTop (𝓝 0) := by
      simp_rw [hsq_eq]
      simpa using tendsto_finsetSum (s := Finset.univ)
        (f := fun (i : ι) (k : ℕ) ↦ dist (gLp i k) (g i) ^ 2)
        fun i _ ↦ (tendsto_iff_dist_tendsto_zero.mp (hg_tend i)).pow 2
    simpa [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq dist_nonneg] using
      (Real.continuous_sqrt.tendsto 0).comp hsq_tend
  have hEqLp : y - cLim • oneLp = ILimLp := tendsto_nhds_unique hILp_tend hILim_tend
  refine ⟨cLim, ZLim, hZLim_bi, ?_⟩
  have hI_ae : ((y - cLim • oneLp : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P] indepMultiIto hB ZLim T := by
    rw [hEqLp]; exact (hB.memLp_indepMultiIto hc hZLim_bi T).coeFn_toLp
  filter_upwards [hI_ae, Lp.coeFn_sub y (cLim • oneLp), Lp.coeFn_smul cLim oneLp, hone_ae]
    with ω hI hsub hsmul h1
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hsub hsmul
  rw [h1, mul_one] at hsmul; linarith

end Step1Closedness

/-! ### Private Helpers: Step 2/3 (Vanishing of the Orthogonal Complement on `ℱ T`) -/

section Step3OrthogonalComplement

variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

private lemma memLp_exp_sum_and_integral_mul_eq_zero
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {T : ℝ≥0} {η : Ω → ℝ} (hη2 : MemLp η 2 P)
    (hη_const : ∫ ω, η ω ∂P = 0)
    (hη_ito : ∀ Z : ι → ℝ≥0 → Ω → ℝ, (∀ i, BrownianIntegrable ℱ P (Z i)) →
      ∫ ω, η ω * indepMultiIto hB Z T ω ∂P = 0)
    {n : ℕ} {τ : ℕ → ℝ≥0} (hτ_mono : Monotone τ) (hτ_le : τ n ≤ T) (c : ℕ → ι → ℝ) :
    MemLp (fun ω ↦
        Real.exp (∑ j ∈ range n, ∑ i : ι, c j i * (B i (τ (j + 1)) ω - B i (τ j) ω))) 2 P ∧
      ∫ ω, η ω *
        Real.exp (∑ j ∈ range n, ∑ i : ι, c j i * (B i (τ (j + 1)) ω - B i (τ j) ω)) ∂P = 0 := by
  have := hB.isProbabilityMeasure
  let H : ι → ℝ≥0 → Ω → ℝ := fun i ↦ simpleHolding τ n (fun j _ ↦ c j i)
  let K : ℝ := ∑ j ∈ range n, ∑ i : ι, |c j i|
  let Q : ℝ := ∑ j ∈ range n, ∑ i : ι, c j i ^ 2 * ((τ (j + 1) : ℝ) - τ j) / 2
  have hH_bi (i : ι) : BrownianIntegrable ℱ P (H i) :=
    brownianIntegrable_simpleHolding (fun _ _ ↦ stronglyMeasurable_const) fun _ _ ↦ memLp_const _
  have hH_bdd (i : ι) (s : ℝ≥0) (ω : Ω) : ‖H i s ω‖ ≤ K := by
    rw [Real.norm_eq_abs]; dsimp only [H]; rw [simpleHolding_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    exact (by by_cases hs : s ∈ Ioc (τ j) (τ (j + 1)) <;> simp [hs] :
      |(Ioc (τ j) (τ (j + 1))).indicator (fun _ ↦ c j i) s| ≤ |c j i|).trans
      (Finset.single_le_sum (f := fun i ↦ |c j i|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
  let Z : ℝ≥0 → Ω → ℝ := doleansDadeExp (indepMultiIto hB H) (multiItoQuadVar H)
  have hZ_pred : IsStronglyPredictable ℱ Z := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable; dsimp only [Z]; rw [doleansDadeExp_def]
    exact Real.continuous_exp.comp_stronglyMeasurable
      ((hB.isStronglyPredictable_indepMultiIto hc hH_bi).sub (stronglyMeasurable_const.mul
        (isStronglyPredictable_multiItoQuadVar fun i ↦ (hH_bi i).isStronglyPredictable)))
  have hQ_eq (s : ℝ≥0) (ω : Ω) : multiItoQuadVar H s ω =
      ∑ j ∈ range n, ∑ i : ι, c j i ^ 2 * ((min (τ (j + 1)) s : ℝ) - (min (τ j) s : ℝ)) := by
    rw [multiItoQuadVar_apply]
    simp_rw [itoQuadVar_apply, nnvolume_def, H, setIntegral_sq_simpleHolding (hτ_mono.monotoneOn _)]
    rw [Finset.sum_comm]
  have hQ_le (s : ℝ≥0) (ω : Ω) : multiItoQuadVar H s ω ≤ 2 * Q := by
    rw [hQ_eq s ω, Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hle : (min (τ (j + 1)) s : ℝ) - (min (τ j) s : ℝ) ≤ (τ (j + 1) : ℝ) - τ j := by
      have := NNReal.coe_le_coe.mpr (hτ_mono (Nat.le_succ j))
      simp only [min_def]; split_ifs <;> linarith
    have := mul_le_mul_of_nonneg_left hle (sq_nonneg (c j i)); linarith
  have hQ_T (ω : Ω) : multiItoQuadVar H T ω = 2 * Q := by
    rw [hQ_eq T ω, Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; have hj' := Finset.mem_range.mp hj
    rw [min_eq_left (NNReal.coe_le_coe.mpr ((hτ_mono hj').trans hτ_le)),
      min_eq_left (NNReal.coe_le_coe.mpr ((hτ_mono hj'.le).trans hτ_le))]; ring
  have hZ_sq_lint (s : ℝ≥0) : ∫⁻ ω, ‖Z s ω‖ₑ ^ (2 : ℝ) ∂P ≤ ENNReal.ofReal (Real.exp (2 * Q)) := by
    let c₀ := ENNReal.ofReal (Real.exp (2 * Q))
    let g (ω : Ω) := ENNReal.ofReal (Real.exp
      (2 * multiLocalItoIntegral hB H s ω - 2 ^ 2 / 2 * multiItoQuadVar H s ω))
    have hsup : ∫⁻ ω, g ω ∂P ≤ 1 := hB.lintegral_exp_multiLocalItoIntegral_sub_half_quadVar_le_one
      hc (fun i ↦ (hH_bi i).locallyBrownianIntegrable) 2 s
    refine (lintegral_mono_ae
      (((hB.multiLocalItoIntegral_eq_indepMultiIto_indist hc hH_bi).ae_eq_eval s).mono
        fun ω hω ↦ ?_)).trans (by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact (show c₀ * ∫⁻ ω, g ω ∂P ≤ c₀ * 1 by gcongr).trans_eq (mul_one c₀))
    rw [Real.eNorm_eq_ofReal (doleansDadeExp_nonneg _ _ s ω), ENNReal.rpow_two,
      ← ENNReal.ofReal_pow (doleansDadeExp_nonneg _ _ s ω) 2,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [doleansDadeExp_apply, ← hω, ← Real.exp_natCast_mul, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by have := hQ_le s ω; push_cast; linarith)
  have hZ_bi : BrownianIntegrable ℱ P Z := ⟨hZ_pred, fun S ↦ by
    rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← timeMeasure_def]
    have hsm := (hZ_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable
      (μ := (timeMeasure S).prod P)
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hsm,
      ENNReal.toReal_ofNat, lintegral_prod _ (hsm.eNorm.pow_const 2)]
    exact (lintegral_mono hZ_sq_lint).trans_lt (by
      rw [lintegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top (timeMeasure S) Set.univ))⟩
  let G : ι → ℝ≥0 → Ω → ℝ := fun i s ω ↦ Z s ω * H i s ω
  have hG_bi (i : ι) := hZ_bi.mul_of_bound (hH_bi i).isStronglyPredictable K (hH_bdd i)
  have hZ_sde : Z T =ᵐ[P] fun ω ↦ 1 + indepMultiIto hB G T ω :=
    ((hB.doleansDadeExp_indepMultiIto_sde hc hH_bi).and
      (hB.multiLocalItoIntegral_eq_indepMultiIto_indist hc hG_bi)).mono fun _ ⟨hsde, hloc⟩ ↦
      (hsde T).trans (congrArg (1 + ·) (hloc T))
  have hM_T : indepMultiIto hB H T =ᵐ[P]
      fun ω ↦ ∑ j ∈ range n, ∑ i : ι, c j i * (B i (τ (j + 1)) ω - B i (τ j) ω) := by
    filter_upwards [ae_all_iff.mpr fun i ↦
      ((hB.coord_isFilteredPreBrownianReal i).itoIntegral_simpleHolding_indist (hc i)
        (hτ_mono.monotoneOn _) (fun _ _ ↦ stronglyMeasurable_const)
        (fun _ _ ↦ memLp_const _)).ae_eq_eval T] with ω hω
    rw [indepMultiIto_apply]; dsimp only [H]
    rw [Finset.sum_congr rfl fun i _ ↦ hω i]; simp_rw [simpleGains_def]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hj' := Finset.mem_range.mp hj
    rw [min_eq_left ((hτ_mono hj').trans hτ_le), min_eq_left ((hτ_mono hj'.le).trans hτ_le)]
  have hexp_ae : (fun ω ↦ Real.exp (∑ j ∈ range n, ∑ i : ι,
        c j i * (B i (τ (j + 1)) ω - B i (τ j) ω))) =ᵐ[P] fun ω ↦ Real.exp Q * Z T ω :=
    hM_T.mono fun ω hω ↦ by
      dsimp only [Z]; rw [doleansDadeExp_apply, hω, hQ_T ω, ← Real.exp_add]; congr 1; ring
  have hZ_L2 : MemLp (Z T) 2 P :=
    ((memLp_const (1 : ℝ)).add (hB.memLp_indepMultiIto hc hG_bi T)).ae_eq hZ_sde.symm
  refine ⟨(hZ_L2.const_mul (Real.exp Q)).ae_eq hexp_ae.symm, ?_⟩
  have hint_Z : ∫ ω, η ω * Z T ω ∂P = 0 := by
    have hmul : Integrable (fun ω ↦ η ω * indepMultiIto hB G T ω) P :=
      hη2.integrable_mul (hB.memLp_indepMultiIto hc hG_bi T)
    rw [integral_congr_ae (show (fun ω ↦ η ω * Z T ω) =ᵐ[P]
          fun ω ↦ η ω + η ω * indepMultiIto hB G T ω from
        hZ_sde.mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω]; ring),
      integral_add (hη2.integrable one_le_two) hmul, hη_const, hη_ito G hG_bi, add_zero]
  rw [integral_congr_ae (show (fun ω ↦ η ω * Real.exp (∑ j ∈ range n, ∑ i : ι,
        c j i * (B i (τ (j + 1)) ω - B i (τ j) ω))) =ᵐ[P] fun ω ↦ Real.exp Q * (η ω * Z T ω) from
      hexp_ae.mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω]; ring),
    integral_const_mul, hint_Z, mul_zero]

private lemma setIntegral_preimage_increments_eq_zero
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hmeas : ∀ t, StronglyMeasurable (fun ω (i : ι) ↦ B i t ω)) {T : ℝ≥0} {η : Ω → ℝ}
    (hη2 : MemLp η 2 P) (hη_const : ∫ ω, η ω ∂P = 0)
    (hη_ito : ∀ Z : ι → ℝ≥0 → Ω → ℝ, (∀ i, BrownianIntegrable ℱ P (Z i)) →
      ∫ ω, η ω * indepMultiIto hB Z T ω ∂P = 0)
    {n : ℕ} {τ : ℕ → ℝ≥0} (hτ_mono : Monotone τ) (hτ_le : τ n ≤ T)
    {U : Set (EuclideanSpace ℝ (Fin n × ι))} (hU : MeasurableSet U) :
    let ΔB : Ω → EuclideanSpace ℝ (Fin n × ι) :=
      fun ω ↦ WithLp.toLp 2 (fun p : Fin n × ι ↦ B p.2 (τ (p.1.val + 1)) ω - B p.2 (τ p.1.val) ω)
    ∫ ω in ΔB ⁻¹' U, η ω ∂P = 0 := by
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
  have hcoord_meas (i : ι) (t : ℝ≥0) : Measurable (fun ω ↦ B i t ω) :=
    (measurable_pi_apply i).comp (hmeas t).measurable
  have hΔB_meas : Measurable ΔB :=
    (EuclideanSpace.equiv (Fin n × ι) ℝ).symm.continuous.measurable.comp
      (measurable_pi_iff.mpr fun p ↦ (hcoord_meas p.2 (τ (p.1.val + 1))).sub
        (hcoord_meas p.2 (τ p.1.val)))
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
    have hX_meas : Measurable X := (continuous_id.inner continuous_const).measurable.comp hΔB_meas
    have hX_eq (ω : Ω) : X ω = ∑ j ∈ range n, ∑ i : ι,
        (if h : j < n then v.ofLp (⟨j, h⟩, i) else 0) *
          (B i (τ (j + 1)) ω - B i (τ j) ω) := by
      dsimp only [X, ΔB]
      rw [PiLp.inner_apply, Fintype.sum_prod_type]
      have hterm (k : Fin n) :
          (∑ i : ι, ⟪(WithLp.toLp 2 (fun p : Fin n × ι ↦
              B p.2 (τ (p.1.val + 1)) ω - B p.2 (τ p.1.val) ω)).ofLp (k, i), v.ofLp (k, i)⟫_ℝ) =
            ∑ i : ι, (if h : k.val < n then v.ofLp (⟨k.val, h⟩, i) else 0) *
              (B i (τ (k.val + 1)) ω - B i (τ k.val) ω) :=
        Finset.sum_congr rfl fun i _ ↦ by
          simp only [k.isLt, ↓reduceDIte, RCLike.inner_apply, conj_trivial]
      simp_rw [hterm]
      exact Fin.sum_univ_eq_sum_range (fun j ↦ ∑ i : ι,
        (if h : j < n then v.ofLp (⟨j, h⟩, i) else 0) * (B i (τ (j + 1)) ω - B i (τ j) ω)) n
    have hexp_all (t : ℝ) :
        MemLp (fun ω ↦ Real.exp (t * X ω)) 2 P ∧ ∫ ω, η ω * Real.exp (t * X ω) ∂P = 0 := by
      let ct : ℕ → ι → ℝ := fun j i ↦ t * (if h : j < n then v.ofLp (⟨j, h⟩, i) else 0)
      have hsum_eq (ω : Ω) :
          t * X ω = ∑ j ∈ range n, ∑ i : ι, ct j i * (B i (τ (j + 1)) ω - B i (τ j) ω) := by
        rw [hX_eq ω, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [ct]; ring
      simpa only [← hsum_eq] using
        memLp_exp_sum_and_integral_mul_eq_zero hB hc hη2 hη_const hη_ito hτ_mono hτ_le ct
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
        ext ω; dsimp only [dp, ηp]; rw [ENNReal.toReal_ofReal (le_max_right (η ω) 0), smul_eq_mul]
      have hm_eq : (fun ω ↦ (dm ω).toReal • Real.exp (t * X ω)) =
          fun ω ↦ ηm ω * Real.exp (t * X ω) := by
        ext ω; dsimp only [dm, ηm]; rw [ENNReal.toReal_ofReal (le_max_right (-η ω) 0), smul_eq_mul]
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
  have hmeas_eq : Pp (ΔB ⁻¹' U) = Pm (ΔB ⁻¹' U) := by
    rw [← Measure.map_apply hΔB_meas hU, ← Measure.map_apply hΔB_meas hU,
      Measure.ext_of_charFun hchar]
  rw [withDensity_apply _ (hΔB_meas hU), withDensity_apply _ (hΔB_meas hU),
    ← ofReal_integral_eq_lintegral_ofReal hηp_int.integrableOn
      (.of_forall fun _ ↦ le_max_right _ _),
    ← ofReal_integral_eq_lintegral_ofReal hηm_int.integrableOn
      (.of_forall fun _ ↦ le_max_right _ _)]
    at hmeas_eq
  have hpos_eq : ∫ ω in ΔB ⁻¹' U, ηp ω ∂P = ∫ ω in ΔB ⁻¹' U, ηm ω ∂P :=
    (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ le_max_right _ _)
      (integral_nonneg fun _ ↦ le_max_right _ _)).mp hmeas_eq
  rw [show η = fun ω ↦ ηp ω - ηm ω from funext fun ω ↦ (hsplit_pt ω).symm,
    integral_sub hηp_int.integrableOn hηm_int.integrableOn, hpos_eq, sub_self]

private lemma setIntegral_iInter_eq_zero
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hmeas : ∀ t, StronglyMeasurable (fun ω (i : ι) ↦ B i t ω)) {T : ℝ≥0} {η : Ω → ℝ}
    (hη2 : MemLp η 2 P) (hη_const : ∫ ω, η ω ∂P = 0)
    (hη_ito : ∀ Z : ι → ℝ≥0 → Ω → ℝ, (∀ i, BrownianIntegrable ℱ P (Z i)) →
      ∫ ω, η ω * indepMultiIto hB Z T ω ∂P = 0)
    {s : Finset ℝ≥0} (hsT : ∀ t ∈ s, t ≤ T) {A : ℝ≥0 → Set (ι → ℝ)}
    (hA : ∀ t ∈ s, MeasurableSet (A t)) :
    ∫ ω in ⋂ t ∈ s, (fun ω' i ↦ B i t ω') ⁻¹' A t, η ω ∂P = 0 := by
  classical
  let s' : Finset ℝ≥0 := insert 0 s
  have hs'_pos : 0 < s'.card := Finset.card_pos.mpr ⟨0, Finset.mem_insert_self 0 s⟩
  let n : ℕ := s'.card - 1
  have hcard : s'.card = n + 1 := (Nat.sub_add_cancel hs'_pos).symm
  let e : Fin (n + 1) ↪o ℝ≥0 := s'.orderEmbOfFin hcard
  have he_mem (k : Fin (n + 1)) : e k ∈ s' := Finset.orderEmbOfFin_mem s' hcard k
  have he0 : e 0 = 0 := by
    obtain ⟨k, hk⟩ : (0 : ℝ≥0) ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_insert_self 0 s
    exact le_antisymm (hk ▸ e.monotone (Fin.zero_le k)) zero_le
  have he_le_T (k : Fin (n + 1)) : e k ≤ T :=
    (Finset.mem_insert.mp (he_mem k)).elim (· ▸ zero_le) (hsT _)
  let τ : ℕ → ℝ≥0 := fun j ↦
    if h : j ≤ n then e ⟨j, Nat.lt_succ_of_le h⟩ else e ⟨n, Nat.lt_succ_self n⟩
  have hτ_mono : Monotone τ := fun a b hab ↦ by
    dsimp only [τ]; split_ifs with ha hb hb
    · exact e.monotone (Fin.mk_le_mk.mpr hab)
    · exact e.monotone (Fin.mk_le_mk.mpr ha)
    · omega
    · exact le_rfl
  have hτ_le : τ n ≤ T := by
    dsimp only [τ]; rw [dite_eq_left le_rfl]; exact he_le_T ⟨n, Nat.lt_succ_self n⟩
  let ΔB : Ω → EuclideanSpace ℝ (Fin n × ι) :=
    fun ω ↦ WithLp.toLp 2 (fun p : Fin n × ι ↦ B p.2 (τ (p.1.val + 1)) ω - B p.2 (τ p.1.val) ω)
  let L : EuclideanSpace ℝ (Fin n × ι) → (Fin (n + 1) → ι → ℝ) :=
    fun x k i ↦ ∑ j : Fin n, if j.val < k.val then x.ofLp (j, i) else 0
  have hL_meas : Measurable L :=
    measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun i ↦
      Finset.measurable_sum Finset.univ fun j _ ↦ by
        by_cases hjk : j.val < k.val
        · simp only [hjk, ↓reduceIte]; exact (EuclideanSpace.proj (j, i)).continuous.measurable
        · simp only [hjk, ↓reduceIte]; exact measurable_const
  let C : Set (Fin (n + 1) → ι → ℝ) := ⋂ k : Fin (n + 1),
    if e k ∈ s then (fun y : Fin (n + 1) → ι → ℝ ↦ y k) ⁻¹' A (e k) else Set.univ
  have hC_meas : MeasurableSet C := MeasurableSet.iInter fun k ↦ by
    split_ifs with hk
    · exact (measurable_pi_apply k) (hA (e k) hk)
    · exact MeasurableSet.univ
  have hset_ae : (⋂ t ∈ s, (fun ω i ↦ B i t ω) ⁻¹' A t) =ᵐ[P] ΔB ⁻¹' (L ⁻¹' C) := by
    filter_upwards [ae_all_iff.mpr fun i ↦
      (hB.coord_isFilteredPreBrownianReal i).eval_zero_ae_eq_zero] with ω hB0
    have hLΔ (k : Fin (n + 1)) : L (ΔB ω) k = fun i ↦ B i (e k) ω := by
      ext i; dsimp only [L, ΔB]
      have hsum : (∑ j : Fin n, if j.val < k.val then B i (τ (j.val +
          1)) ω - B i (τ j.val) ω else 0) =
          ∑ j ∈ range k.val, (B i (τ (j + 1)) ω - B i (τ j) ω) := by
        rw [Fin.sum_univ_eq_sum_range
          (fun j ↦ if j < k.val then B i (τ (j + 1)) ω - B i (τ j) ω else 0),
          ← Finset.sum_subset (Finset.range_mono (Nat.lt_succ_iff.mp k.isLt)) fun j _ hj ↦ by
            rw [ite_eq_right (by simpa [Finset.mem_range] using hj)]]
        exact Finset.sum_congr rfl fun j hj ↦ by rw [ite_eq_left (Finset.mem_range.mp hj)]
      rw [hsum, Finset.sum_range_sub (fun j ↦ B i (τ j) ω),
        show τ 0 = 0 by dsimp only [τ]; rw [dite_eq_left (Nat.zero_le n)]; exact he0,
        show τ k.val = e k by dsimp only [τ]; rw [dite_eq_left (Nat.lt_succ_iff.mp k.isLt)],
        hB0 i, sub_zero]
    simp only [Set.mem_preimage, C, Set.mem_iInter]
    constructor
    · intro hmem k; split_ifs with hk
      · simpa only [Set.mem_preimage, hLΔ k] using hmem (e k) hk
      · trivial
    · intro hmem t ht
      obtain ⟨k, rfl⟩ : t ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]; exact Finset.mem_insert_of_mem ht
      have hk := hmem k; rw [ite_eq_left ht] at hk
      simpa only [Set.mem_preimage, hLΔ k] using hk
  rw [setIntegral_congr_set hset_ae]
  exact setIntegral_preimage_increments_eq_zero hB hc hmeas hη2 hη_const hη_ito hτ_mono hτ_le
    (hL_meas hC_meas)

private lemma setIntegral_eq_zero_of_measurableSet_natural
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hmeas : ∀ t, StronglyMeasurable (fun ω (i : ι) ↦ B i t ω)) {T : ℝ≥0} {η : Ω → ℝ}
    (hη2 : MemLp η 2 P) (hη_const : ∫ ω, η ω ∂P = 0)
    (hη_ito : ∀ Z : ι → ℝ≥0 → Ω → ℝ, (∀ i, BrownianIntegrable ℱ P (Z i)) →
      ∫ ω, η ω * indepMultiIto hB Z T ω ∂P = 0)
    {E : Set Ω} (hE : MeasurableSet[Filtration.natural (fun u ω i ↦ B i u ω) hmeas T] E) :
    ∫ ω in E, η ω ∂P = 0 := by
  classical
  have := hB.isProbabilityMeasure
  let 𝒞 : Set (Set Ω) := {E | ∃ (s : Finset ℝ≥0) (A : ℝ≥0 → Set (ι → ℝ)),
    (∀ t ∈ s, t ≤ T) ∧ (∀ t ∈ s, MeasurableSet (A t)) ∧
    E = ⋂ t ∈ s, (fun ω i ↦ B i t ω) ⁻¹' A t}
  have hpi : IsPiSystem 𝒞 := by
    rintro _ ⟨s₁, A₁, hs₁, hA₁, rfl⟩ _ ⟨s₂, A₂, hs₂, hA₂, rfl⟩ _
    refine ⟨s₁ ∪ s₂, fun t ↦ (if t ∈ s₁ then A₁ t else Set.univ) ∩
        (if t ∈ s₂ then A₂ t else Set.univ),
      fun t ht ↦ (Finset.mem_union.mp ht).elim (hs₁ t) (hs₂ t),
      fun t _ ↦ MeasurableSet.inter
        (by split_ifs with h1 <;> [exact hA₁ t h1; exact MeasurableSet.univ])
        (by split_ifs with h2 <;> [exact hA₂ t h2; exact MeasurableSet.univ]), ?_⟩
    ext ω; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Finset.mem_union]
    refine ⟨fun ⟨h1, h2⟩ t _ ↦ ⟨?_, ?_⟩, fun h ↦ ⟨fun t ht1 ↦ ?_, fun t ht2 ↦ ?_⟩⟩
    · split_ifs with h1' <;> [exact h1 t h1'; trivial]
    · split_ifs with h2' <;> [exact h2 t h2'; trivial]
    · simpa [ht1] using (h t (Or.inl ht1)).1
    · simpa [ht2] using (h t (Or.inr ht2)).2
  have hgen : Filtration.natural (fun u ω i ↦ B i u ω) hmeas T =
      MeasurableSpace.generateFrom 𝒞 := by
    apply le_antisymm
    · refine iSup₂_le fun t ht ↦ ?_
      rintro _ ⟨U, hU, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom ⟨{t}, fun _ ↦ U,
        fun u hu ↦ by rw [Finset.mem_singleton.mp hu]; exact ht, fun _ _ ↦ hU, by ext ω; simp⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨s, A, hsT, hA, rfl⟩
      refine MeasurableSet.biInter s.countable_toSet fun t ht ↦ ?_
      exact ((Filtration.stronglyAdapted_natural hmeas t).measurable.mono
        ((Filtration.natural (fun u ω i ↦ B i u ω) hmeas).mono (hsT t ht)) le_rfl) (hA t ht)
  refine MeasurableSpace.induction_on_inter hgen hpi (C := fun s _ ↦ ∫ ω in s, η ω ∂P = 0)
    (by simp) ?_ ?_ ?_ E hE
  · rintro _ ⟨s, A, hsT, hA, rfl⟩
    exact setIntegral_iInter_eq_zero hB hc hmeas hη2 hη_const hη_ito hsT hA
  · intro s hs hzero
    have hadd := integral_add_compl
      ((Filtration.natural (fun u ω i ↦ B i u ω) hmeas).le T s hs) (hη2.integrable one_le_two)
    linarith
  · intro f hdisj hf hzero
    rw [integral_iUnion (fun k ↦
      (Filtration.natural (fun u ω i ↦ B i u ω) hmeas).le T (f k) (hf k)) hdisj
      (hη2.integrable one_le_two).integrableOn]
    simp [hzero]

private lemma ae_eq_zero_of_orthogonal_to_repr
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hmeas : ∀ t, StronglyMeasurable (fun ω (i : ι) ↦ B i t ω)) {T : ℝ≥0}
    (hnat : ℱ T ≤ (Filtration.natural (fun u ω i ↦ B i u ω) hmeas).nullAugment P T)
    {η : Ω → ℝ} (hηm : StronglyMeasurable[ℱ T] η) (hη2 : MemLp η 2 P)
    (hη_const : ∫ ω, η ω ∂P = 0)
    (hη_ito : ∀ Z : ι → ℝ≥0 → Ω → ℝ, (∀ i, BrownianIntegrable ℱ P (Z i)) →
      ∫ ω, η ω * indepMultiIto hB Z T ω ∂P = 0) :
    η =ᵐ[P] 0 := by
  have := hB.isProbabilityMeasure
  have hset (E : Set Ω) (hE : MeasurableSet[ℱ T] E) : ∫ ω in E, η ω ∂P = 0 := by
    obtain ⟨E', hE', hEE'⟩ := (Filtration.measurableSet_nullAugment_iff _ P T E).mp (hnat E hE)
    rw [setIntegral_congr_set hEE']
    exact setIntegral_eq_zero_of_measurableSet_natural hB hc hmeas hη2 hη_const hη_ito hE'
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

end Step3OrthogonalComplement

/-! ### Public API: Multidimensional Brownian Martingale Representation Theorem -/

namespace IsFilteredIndepPreBrownian

variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- **Uniqueness of the multidimensional representing integrand family**: if two coordinatewise
`BrownianIntegrable` families have `P`-a.e. equal `indepMultiIto` integrals at horizon `T`,
they agree `((timeMeasure T).prod P)`-a.e. in every coordinate. -/
private theorem brownianIntegrable_ae_eq_of_indepMultiIto_ae_eq
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {Z₁ Z₂ : ι → ℝ≥0 → Ω → ℝ} (hZ₁ : ∀ i, BrownianIntegrable ℱ P (Z₁ i))
    (hZ₂ : ∀ i, BrownianIntegrable ℱ P (Z₂ i)) {T : ℝ≥0}
    (heq : indepMultiIto hB Z₁ T =ᵐ[P] indepMultiIto hB Z₂ T) :
    ∀ i : ι, Function.uncurry (Z₁ i) =ᵐ[(timeMeasure T).prod P] Function.uncurry (Z₂ i) := by
  have := hB.isProbabilityMeasure
  have hsub0 : indepMultiIto hB (Z₁ - Z₂) T =ᵐ[P] 0 := by
    filter_upwards [indepMultiIto_sub_ae_eq hB hc hZ₁ hZ₂ T, heq] with ω hsub h
    simp only [Pi.zero_apply]; linarith
  have hsq_zero : ∫ ω, (indepMultiIto hB (Z₁ - Z₂) T ω) ^ 2 ∂P = 0 := by
    rw [integral_congr_ae
      (hsub0.mono fun _ h ↦ show _ = (0 : ℝ) by rw [h, Pi.zero_apply, zero_pow two_ne_zero]),
      integral_zero]
  rw [integral_sq_indepMultiIto_eq_sum_prod hB hc (H := Z₁ - Z₂)
    (fun i ↦ (hZ₁ i).sub (hZ₂ i)) T] at hsq_zero
  intro i
  have hterm0 :
      ∫ p, ((Z₁ i p.1 p.2 - Z₂ i p.1 p.2) ^ 2) ∂((timeMeasure T).prod P) = 0 :=
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) |>.mp
      hsq_zero i (Finset.mem_univ i)
  have hmem := ((hZ₁ i).sub (hZ₂ i)).memLp_timeMeasure T
  have heLp0 : eLpNorm (Function.uncurry (Z₁ i - Z₂ i)) 2 ((timeMeasure T).prod P) = 0 := by
    have h2 : eLpNorm (Function.uncurry (Z₁ i - Z₂ i)) 2 ((timeMeasure T).prod P) =
        ENNReal.ofReal (Real.sqrt (∫ p, ((Z₁ i p.1 p.2 - Z₂ i p.1 p.2) ^ 2)
          ∂((timeMeasure T).prod P))) := by
      have hnorm : ‖hmem.toLp (Function.uncurry (Z₁ i - Z₂ i))‖ ^ 2 =
          ∫ p, ((Z₁ i p.1 p.2 - Z₂ i p.1 p.2) ^ 2) ∂((timeMeasure T).prod P) := by
        rw [Lp_norm_sq_eq_integral_sq]
        exact integral_congr_ae (hmem.coeFn_toLp.mono fun _ hp ↦ by
          dsimp only at hp ⊢; rw [hp]; rfl)
      rw [← ENNReal.ofReal_toReal hmem.eLpNorm_ne_top,
        ← Lp.norm_toLp (Function.uncurry (Z₁ i - Z₂ i)) hmem, ← hnorm, Real.sqrt_sq (norm_nonneg _)]
    rw [h2, hterm0, Real.sqrt_zero, ENNReal.ofReal_zero]
  exact ((eLpNorm_eq_zero_iff two_ne_zero).mp heLp0).mono fun _ hp ↦ sub_eq_zero.mp hp

/-- **Joint uniqueness of constant and multidimensional integrand family**:
if `c₁ + indepMultiIto hB Z₁ T =ᵐ[P] c₂ + indepMultiIto hB Z₂ T`, then `c₁ = c₂` and
`Z₁ i = Z₂ i` `((timeMeasure T).prod P)`-a.e. for every coordinate `i`. -/
private theorem eq_and_ae_eq_of_const_add_indepMultiIto_ae_eq
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {c₁ c₂ : ℝ} {Z₁ Z₂ : ι → ℝ≥0 → Ω → ℝ} (hZ₁ : ∀ i, BrownianIntegrable ℱ P (Z₁ i))
    (hZ₂ : ∀ i, BrownianIntegrable ℱ P (Z₂ i)) {T : ℝ≥0}
    (heq : (fun ω ↦ c₁ + indepMultiIto hB Z₁ T ω) =ᵐ[P]
      fun ω ↦ c₂ + indepMultiIto hB Z₂ T ω) :
    c₁ = c₂ ∧
      ∀ i : ι, Function.uncurry (Z₁ i) =ᵐ[(timeMeasure T).prod P] Function.uncurry (Z₂ i) := by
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
  filter_upwards [heq] with ω hω; linarith

/-- **Variance / multidimensional Itô-isometry identity** for a representation on `[0, T]`. -/
theorem integral_sq_sub_integral_eq_of_repr
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {ξ : Ω → ℝ} {Z : ι → ℝ≥0 → Ω → ℝ} (hZ : ∀ i, BrownianIntegrable ℱ P (Z i)) {T : ℝ≥0}
    (hrepr : ξ =ᵐ[P] fun ω ↦ (∫ ω', ξ ω' ∂P) + indepMultiIto hB Z T ω) :
    ∫ ω, (ξ ω - ∫ ω', ξ ω' ∂P) ^ 2 ∂P =
      ∑ i : ι, ∫ p, (Z i p.1 p.2) ^ 2 ∂((timeMeasure T).prod P) := by
  rw [← integral_sq_indepMultiIto_eq_sum_prod hB hc hZ T]
  exact integral_congr_ae (hrepr.mono fun _ hω ↦ by
    dsimp only at hω ⊢; rw [hω, add_sub_cancel_left])

/-- **Second-moment Pythagoras identity** for a multidimensional representation on `[0, T]`. -/
theorem integral_sq_eq_sq_integral_add_of_repr
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {ξ : Ω → ℝ} {Z : ι → ℝ≥0 → Ω → ℝ} (hZ : ∀ i, BrownianIntegrable ℱ P (Z i)) {T : ℝ≥0}
    (hrepr : ξ =ᵐ[P] fun ω ↦ (∫ ω', ξ ω' ∂P) + indepMultiIto hB Z T ω) :
    ∫ ω, ξ ω ^ 2 ∂P =
      (∫ ω, ξ ω ∂P) ^ 2 + ∑ i : ι, ∫ p, (Z i p.1 p.2) ^ 2 ∂((timeMeasure T).prod P) := by
  have := hB.isProbabilityMeasure
  let c : ℝ := ∫ ω', ξ ω' ∂P
  have hI_L2 := hB.memLp_indepMultiIto hc hZ T
  have h12 : Integrable (fun ω ↦ c ^ 2 + 2 * c * indepMultiIto hB Z T ω) P :=
    (integrable_const (c ^ 2)).add ((hI_L2.integrable one_le_two).const_mul (2 * c))
  have hsq_ae : (fun ω ↦ ξ ω ^ 2) =ᵐ[P]
      fun ω ↦ (c ^ 2 + 2 * c * indepMultiIto hB Z T ω) + indepMultiIto hB Z T ω ^ 2 :=
    hrepr.mono fun ω hω ↦ by change ξ ω ^ 2 = _; rw [hω]; ring
  rw [integral_congr_ae hsq_ae, integral_add h12 hI_L2.integrable_sq,
    integral_add (integrable_const (c ^ 2)) ((hI_L2.integrable one_le_two).const_mul (2 * c)),
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
    hB.integral_indepMultiIto_eq_zero hc hZ T, mul_zero, add_zero,
    integral_sq_indepMultiIto_eq_sum_prod hB hc hZ T]

/-- **Conditional expectation process form**: if `ξ =ᵐ[P] E[ξ] + indepMultiIto hB Z T`, then
for every `t ≤ T`, `P[ξ | ℱ t] =ᵐ[P] E[ξ] + indepMultiIto hB Z t`. -/
theorem condExp_ae_eq_integral_add_indepMultiIto_of_repr
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {ξ : Ω → ℝ} {Z : ι → ℝ≥0 → Ω → ℝ} (hZ : ∀ i, BrownianIntegrable ℱ P (Z i)) {T : ℝ≥0}
    (hrepr : ξ =ᵐ[P] fun ω ↦ (∫ ω', ξ ω' ∂P) + indepMultiIto hB Z T ω)
    {t : ℝ≥0} (ht : t ≤ T) :
    P[ξ | ℱ t] =ᵐ[P] fun ω ↦ (∫ ω', ξ ω' ∂P) + indepMultiIto hB Z t ω := by
  have := hB.isProbabilityMeasure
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

/-- **Multidimensional Brownian Martingale Representation Theorem (terminal form)**: for an
independent continuous filtered pre-Brownian family `(ℱ, B, P)` satisfying
`ℱ T ≤ (Filtration.natural (fun u ω i ↦ B i u ω) hmeas).nullAugment P T`, every `ℱ T`-strongly
measurable `ξ ∈ L²(P)` is `P`-a.e. equal to `E[ξ] + ∑ i, ∫_0^T Z i s d(B i)_s` for some
coordinatewise `BrownianIntegrable ℱ P` family `Z` vanishing for `t > T`. -/
private theorem exists_brownianIntegrable_ae_eq_integral_add_indepMultiIto
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hmeas : ∀ t, StronglyMeasurable (fun ω (i : ι) ↦ B i t ω)) {T : ℝ≥0}
    (hnat : ℱ T ≤ (Filtration.natural (fun u ω i ↦ B i u ω) hmeas).nullAugment P T)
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
    exact integral_congr_ae (hxu_ae.mono fun _ hω ↦ by
      dsimp only; rw [RCLike.inner_apply, conj_trivial, hω])
  have hη_const : ∫ ω, η ω ∂P = 0 := by
    let oneLp : Lp ℝ 2 P := (memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ))
    have hone_ae : (oneLp : Ω → ℝ) =ᵐ[P] fun _ ↦ (1 : ℝ) := (memLp_const (1 : ℝ)).coeFn_toLp
    have hone_mem : oneLp ∈ S := ⟨1, 0, fun _ ↦ brownianIntegrable_zero, by
      filter_upwards [hone_ae, indepMultiIto_zero_ae_eq hB hc T] with ω h1 h0
      rw [h1, h0]; simp⟩
    rw [← horth_inner oneLp hone_mem]
    exact integral_congr_ae (hone_ae.mono fun _ h1 ↦ by dsimp only at h1 ⊢; rw [h1, mul_one])
  have hη_ito (H : ι → ℝ≥0 → Ω → ℝ) (hH : ∀ i, BrownianIntegrable ℱ P (H i)) :
      ∫ ω, η ω * indepMultiIto hB H T ω ∂P = 0 := by
    let HLp : Lp ℝ 2 P := (hB.memLp_indepMultiIto hc hH T).toLp (indepMultiIto hB H T)
    have hH_ae : (HLp : Ω → ℝ) =ᵐ[P] indepMultiIto hB H T :=
      (hB.memLp_indepMultiIto hc hH T).coeFn_toLp
    have hH_mem : HLp ∈ S := ⟨0, H, hH, hH_ae.mono fun _ hω ↦ by dsimp only; rw [hω, zero_add]⟩
    rw [← horth_inner HLp hH_mem]
    exact integral_congr_ae (hH_ae.mono fun _ hω ↦ by dsimp only; rw [hω])
  have hη0 : η =ᵐ[P] 0 :=
    ae_eq_zero_of_orthogonal_to_repr hB hc hmeas hnat hηm hη2 hη_const hη_ito
  have hξ_eq : ξ =ᵐ[P] fun ω ↦ c + indepMultiIto hB Z T ω :=
    hη0.mono fun _ hω ↦ sub_eq_zero.mp hω
  have hc_eq : c = ∫ ω', ξ ω' ∂P := by
    rw [integral_congr_ae hξ_eq,
      integral_add (integrable_const c) ((hB.memLp_indepMultiIto hc hZ T).integrable one_le_two),
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      hB.integral_indepMultiIto_eq_zero hc hZ T, add_zero]
  refine ⟨fun i t ω ↦ if t ≤ T then Z i t ω else 0, fun i ↦ (hZ i).ite_le_const T,
    fun _ _ _ ht ↦ ite_eq_right (not_le_of_gt ht), ?_⟩
  have hcut := indepMultiIto_indicator_Iic_ae_eq hB hc hZ T
  filter_upwards [hξ_eq, hcut] with ω hξω hcutω
  rw [hξω, hc_eq, hcutω]

/-- **Multidimensional Brownian Martingale Representation Theorem (conditional expectation form)**:
for all `t ≤ T`, `P[ξ | ℱ t] =ᵐ[P] E[ξ] + indepMultiIto hB Z t`. -/
theorem exists_brownianIntegrable_condExp_ae_eq
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hmeas : ∀ t, StronglyMeasurable (fun ω (i : ι) ↦ B i t ω)) {T : ℝ≥0}
    (hnat : ℱ T ≤ (Filtration.natural (fun u ω i ↦ B i u ω) hmeas).nullAugment P T)
    {ξ : Ω → ℝ} (hξm : StronglyMeasurable[ℱ T] ξ) (hξ2 : MemLp ξ 2 P) :
    ∃ Z : ι → ℝ≥0 → Ω → ℝ, (∀ i, BrownianIntegrable ℱ P (Z i)) ∧
      (∀ i t ω, T < t → Z i t ω = 0) ∧
      ∀ t ≤ T, P[ξ | ℱ t] =ᵐ[P] fun ω ↦ (∫ ω', ξ ω' ∂P) + indepMultiIto hB Z t ω := by
  obtain ⟨Z, hZ, hZ0, hrepr⟩ :=
    hB.exists_brownianIntegrable_ae_eq_integral_add_indepMultiIto hc hmeas hnat hξm hξ2
  exact ⟨Z, hZ, hZ0,
    fun _ ht ↦ hB.condExp_ae_eq_integral_add_indepMultiIto_of_repr hc hZ hrepr ht⟩

/-- **Multidimensional Brownian Martingale Representation Theorem (`L²`-martingale form)**: every
`(ℱ, P)`-martingale `M` with `M T ∈ L²(P)` is `P`-a.e. represented on `[0, T]` as
`E[M 0] + indepMultiIto hB Z t`. -/
theorem exists_brownianIntegrable_martingale_ae_eq
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hmeas : ∀ t, StronglyMeasurable (fun ω (i : ι) ↦ B i t ω)) {T : ℝ≥0}
    (hnat : ℱ T ≤ (Filtration.natural (fun u ω i ↦ B i u ω) hmeas).nullAugment P T)
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ P) (hMT2 : MemLp (M T) 2 P) :
    ∃ Z : ι → ℝ≥0 → Ω → ℝ, (∀ i, BrownianIntegrable ℱ P (Z i)) ∧
      (∀ i t ω, T < t → Z i t ω = 0) ∧
      ∀ t ≤ T, M t =ᵐ[P] fun ω ↦ (∫ ω', M 0 ω' ∂P) + indepMultiIto hB Z t ω := by
  have := hB.isProbabilityMeasure
  obtain ⟨Z, hZ, hZ0, hce⟩ :=
    hB.exists_brownianIntegrable_condExp_ae_eq hc hmeas hnat (hM.stronglyAdapted T) hMT2
  have hmean : ∫ ω', M T ω' ∂P = ∫ ω', M 0 ω' ∂P := by
    have hset := hM.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ T) MeasurableSet.univ
    simpa only [Measure.restrict_univ] using hset.symm
  refine ⟨Z, hZ, hZ0, fun t ht ↦ ?_⟩
  filter_upwards [(hM.condExp_ae_eq ht).symm, hce t ht] with ω h1 h2
  rw [h1, h2, hmean]

/-- **Vector-valued multidimensional Brownian martingale representation theorem**: every
`EuclideanSpace ℝ n`-valued `(ℱ, P)`-martingale `M` with `M T ∈ L²(P)` admits a matrix-valued
integrand `Z : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n` vanishing after `T` such that `M t` equals
`E[M 0] + ∑ i, ∫_0^t Z i s d(B i)_s` `P`-a.e. for every `t ≤ T`. -/
theorem exists_vector_martingale_repr {n : Type*} [Fintype n]
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hmeas : ∀ t, StronglyMeasurable (fun ω (i : ι) ↦ B i t ω)) {T : ℝ≥0}
    (hnat : ℱ T ≤ (Filtration.natural (fun u ω i ↦ B i u ω) hmeas).nullAugment P T)
    {M : ℝ≥0 → Ω → EuclideanSpace ℝ n} (hM : Martingale M ℱ P) (hMT2 : MemLp (M T) 2 P) :
    ∃ Z : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n,
      (∀ i k, BrownianIntegrable ℱ P (fun t ω ↦ (Z i t ω).ofLp k)) ∧
      (∀ i t ω, T < t → Z i t ω = 0) ∧
      ∀ t ≤ T, M t =ᵐ[P] fun ω ↦
        (∫ ω', M 0 ω' ∂P) +
          WithLp.toLp 2 fun k : n ↦
            indepMultiIto hB (fun i s ω' ↦ (Z i s ω').ofLp k) t ω := by
  have := hB.isProbabilityMeasure
  have hMk (k : n) : Martingale (fun t ω ↦ (M t ω).ofLp k) ℱ P := by
    let projk := (EuclideanSpace.proj k : EuclideanSpace ℝ n →L[ℝ] ℝ)
    refine ⟨fun t ↦ projk.continuous.comp_stronglyMeasurable (hM.stronglyAdapted t),
      fun {s t} hst ↦ ?_⟩
    have hcomp := projk.comp_condExp_comm (hM.integrable t) (m := ℱ s)
    filter_upwards [hcomp, hM.condExp_ae_eq hst] with ω hcω hce
    change P[projk ∘ M t | ℱ s] ω = projk (M s ω)
    rw [← hcω, Function.comp_apply, hce]
  have hMk2 (k : n) : MemLp (fun ω ↦ (M T ω).ofLp k) 2 P :=
    hMT2.continuousLinearMap_comp (EuclideanSpace.proj k : EuclideanSpace ℝ n →L[ℝ] ℝ)
  choose Zk hZk_bi hZk_zero hZk_eq using fun k : n ↦
    hB.exists_brownianIntegrable_martingale_ae_eq hc hmeas hnat (hMk k) (hMk2 k)
  let Z : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n := fun i t ω ↦ WithLp.toLp 2 fun k ↦ Zk k i t ω
  have hmean_k (k : n) : ∫ ω', (M 0 ω').ofLp k ∂P = (∫ ω', M 0 ω' ∂P).ofLp k := by
    simpa [EuclideanSpace.proj] using
      ((EuclideanSpace.proj k : EuclideanSpace ℝ n →L[ℝ] ℝ).integral_comp_comm (hM.integrable 0))
  refine ⟨Z, fun i k ↦ hZk_bi k i, fun i t ω ht ↦ ?_, fun t ht ↦ ?_⟩
  · ext k; simp [Z, hZk_zero k i t ω ht]
  · filter_upwards [ae_all_iff.mpr fun k ↦ hZk_eq k t ht] with ω hω
    ext k
    simp only [PiLp.add_apply, ← hmean_k k]
    exact hω k

/-! ### Canonical Multidimensional Representing Integrand API -/

/-- Canonical multidimensional Brownian martingale representation integrand family for `ξ` on
`[0, T]` (returns a coordinatewise `BrownianIntegrable ℱ P` family vanishing after `T` representing
`ξ` when one exists, and `0` otherwise). -/
@[expose] noncomputable def multiMartingaleReprIntegrand
    (hB : IsFilteredIndepPreBrownian ℱ B P) (T : ℝ≥0) (ξ : Ω → ℝ) :
    ι → ℝ≥0 → Ω → ℝ := by
  classical
  exact if h : ∃ Z : ι → ℝ≥0 → Ω → ℝ, (∀ i, BrownianIntegrable ℱ P (Z i)) ∧
      (∀ i t ω, T < t → Z i t ω = 0) ∧
      ξ =ᵐ[P] fun ω ↦ (∫ ω', ξ ω' ∂P) + indepMultiIto hB Z T ω then
    h.choose
  else 0

/-- Definitional unfolding lemma for `multiMartingaleReprIntegrand`. -/
theorem multiMartingaleReprIntegrand_def
    (hB : IsFilteredIndepPreBrownian ℱ B P) (T : ℝ≥0) (ξ : Ω → ℝ) :
    hB.multiMartingaleReprIntegrand T ξ = by
      classical
      exact if h : ∃ Z : ι → ℝ≥0 → Ω → ℝ, (∀ i, BrownianIntegrable ℱ P (Z i)) ∧
          (∀ i t ω, T < t → Z i t ω = 0) ∧
          ξ =ᵐ[P] fun ω ↦ (∫ ω', ξ ω' ∂P) + indepMultiIto hB Z T ω then
        h.choose
      else 0 := by rfl

/-- Every coordinate of `hB.multiMartingaleReprIntegrand T ξ` is `BrownianIntegrable ℱ P`. -/
theorem brownianIntegrable_multiMartingaleReprIntegrand
    (hB : IsFilteredIndepPreBrownian ℱ B P) (T : ℝ≥0) (ξ : Ω → ℝ) (i : ι) :
    BrownianIntegrable ℱ P (hB.multiMartingaleReprIntegrand T ξ i) := by
  classical
  have := hB.isProbabilityMeasure
  rw [multiMartingaleReprIntegrand_def]
  split_ifs with h
  · exact h.choose_spec.1 i
  · exact brownianIntegrable_zero

/-- `hB.multiMartingaleReprIntegrand T ξ` vanishes identically strictly after horizon `T`. -/
theorem multiMartingaleReprIntegrand_eq_zero_of_gt
    (hB : IsFilteredIndepPreBrownian ℱ B P) (T : ℝ≥0) (ξ : Ω → ℝ) (i : ι)
    {t : ℝ≥0} (ht : T < t) (ω : Ω) :
    hB.multiMartingaleReprIntegrand T ξ i t ω = 0 := by
  classical
  rw [multiMartingaleReprIntegrand_def]
  split_ifs with h
  · exact h.choose_spec.2.1 i t ω ht
  · rfl

/-- Terminal representation identity for `hB.multiMartingaleReprIntegrand T ξ`. -/
theorem multiMartingaleReprIntegrand_ae_eq
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hmeas : ∀ t, StronglyMeasurable (fun ω (i : ι) ↦ B i t ω)) {T : ℝ≥0}
    (hnat : ℱ T ≤ (Filtration.natural (fun u ω i ↦ B i u ω) hmeas).nullAugment P T)
    {ξ : Ω → ℝ} (hξm : StronglyMeasurable[ℱ T] ξ) (hξ2 : MemLp ξ 2 P) :
    ξ =ᵐ[P] fun ω ↦
      (∫ ω', ξ ω' ∂P) + indepMultiIto hB (hB.multiMartingaleReprIntegrand T ξ) T ω := by
  classical
  have hex := hB.exists_brownianIntegrable_ae_eq_integral_add_indepMultiIto hc hmeas hnat hξm hξ2
  rw [multiMartingaleReprIntegrand_def, dite_eq_left hex]
  exact hex.choose_spec.2.2

/-- Conditional expectation process identity for `hB.multiMartingaleReprIntegrand T ξ` (`t ≤ T`).
-/
theorem multiMartingaleReprIntegrand_condExp_ae_eq
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hmeas : ∀ t, StronglyMeasurable (fun ω (i : ι) ↦ B i t ω)) {T : ℝ≥0}
    (hnat : ℱ T ≤ (Filtration.natural (fun u ω i ↦ B i u ω) hmeas).nullAugment P T)
    {ξ : Ω → ℝ} (hξm : StronglyMeasurable[ℱ T] ξ) (hξ2 : MemLp ξ 2 P)
    {t : ℝ≥0} (ht : t ≤ T) :
    P[ξ | ℱ t] =ᵐ[P] fun ω ↦
      (∫ ω', ξ ω' ∂P) + indepMultiIto hB (hB.multiMartingaleReprIntegrand T ξ) t ω :=
  hB.condExp_ae_eq_integral_add_indepMultiIto_of_repr hc
    (hB.brownianIntegrable_multiMartingaleReprIntegrand T ξ)
    (hB.multiMartingaleReprIntegrand_ae_eq hc hmeas hnat hξm hξ2) ht

/-- Coordinatewise uniqueness of `multiMartingaleReprIntegrand` against any representing
`BrownianIntegrable` family. -/
theorem multiMartingaleReprIntegrand_ae_eq_of_repr
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {T : ℝ≥0} {ξ : Ω → ℝ} {Z : ι → ℝ≥0 → Ω → ℝ} (hZ : ∀ i, BrownianIntegrable ℱ P (Z i))
    (hrepr : ξ =ᵐ[P] fun ω ↦ (∫ ω', ξ ω' ∂P) + indepMultiIto hB Z T ω) (i : ι) :
    Function.uncurry (hB.multiMartingaleReprIntegrand T ξ i) =ᵐ[(timeMeasure T).prod P]
      Function.uncurry (Z i) := by
  classical
  have hcut := indepMultiIto_indicator_Iic_ae_eq hB hc hZ T
  have hex : ∃ Z' : ι → ℝ≥0 → Ω → ℝ, (∀ j, BrownianIntegrable ℱ P (Z' j)) ∧
      (∀ j t ω, T < t → Z' j t ω = 0) ∧
      ξ =ᵐ[P] fun ω ↦ (∫ ω', ξ ω' ∂P) + indepMultiIto hB Z' T ω :=
    ⟨fun j t ω ↦ if t ≤ T then Z j t ω else 0, fun j ↦ (hZ j).ite_le_const T,
      fun _ _ _ ht ↦ ite_eq_right (not_le_of_gt ht),
      hrepr.trans (hcut.symm.mono fun _ hω ↦ by dsimp only at hω ⊢; rw [hω])⟩
  have hspec : ξ =ᵐ[P] fun ω ↦
      (∫ ω', ξ ω' ∂P) + indepMultiIto hB (hB.multiMartingaleReprIntegrand T ξ) T ω := by
    rw [multiMartingaleReprIntegrand_def, dite_eq_left hex]; exact hex.choose_spec.2.2
  exact (hB.eq_and_ae_eq_of_const_add_indepMultiIto_ae_eq hc
    (hB.brownianIntegrable_multiMartingaleReprIntegrand T ξ) hZ
    (hspec.symm.trans hrepr)).2 i

/-- `P`-a.e. equal terminal functionals have `((timeMeasure T).prod P)`-a.e. equal canonical
representing integrands in every coordinate. -/
theorem multiMartingaleReprIntegrand_congr_ae
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hmeas : ∀ t, StronglyMeasurable (fun ω (i : ι) ↦ B i t ω)) {T : ℝ≥0}
    (hnat : ℱ T ≤ (Filtration.natural (fun u ω i ↦ B i u ω) hmeas).nullAugment P T)
    {ξ₁ ξ₂ : Ω → ℝ} (hξ₁m : StronglyMeasurable[ℱ T] ξ₁) (hξ₁2 : MemLp ξ₁ 2 P)
    (heq : ξ₁ =ᵐ[P] ξ₂) (i : ι) :
    Function.uncurry (hB.multiMartingaleReprIntegrand T ξ₁ i) =ᵐ[(timeMeasure T).prod P]
      Function.uncurry (hB.multiMartingaleReprIntegrand T ξ₂ i) := by
  have hrepr₂ : ξ₂ =ᵐ[P] fun ω ↦
      (∫ ω', ξ₂ ω' ∂P) + indepMultiIto hB (hB.multiMartingaleReprIntegrand T ξ₁) T ω := by
    rw [← integral_congr_ae heq]
    exact heq.symm.trans (hB.multiMartingaleReprIntegrand_ae_eq hc hmeas hnat hξ₁m hξ₁2)
  exact (hB.multiMartingaleReprIntegrand_ae_eq_of_repr hc
    (hB.brownianIntegrable_multiMartingaleReprIntegrand T ξ₁) hrepr₂ i).symm

/-- Constant terminal payoffs have zero canonical representing integrand in every coordinate. -/
theorem multiMartingaleReprIntegrand_const_ae_eq
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (T : ℝ≥0) (c : ℝ) (i : ι) :
    Function.uncurry (hB.multiMartingaleReprIntegrand T (fun _ ↦ c) i) =ᵐ[(timeMeasure T).prod P]
      0 := by
  have := hB.isProbabilityMeasure
  have hrepr : (fun _ : Ω ↦ c) =ᵐ[P] fun ω ↦
      (∫ _ : Ω, c ∂P) + indepMultiIto hB (0 : ι → ℝ≥0 → Ω → ℝ) T ω :=
    (indepMultiIto_zero_ae_eq hB hc T).mono fun _ h0 ↦ by
      dsimp only; rw [h0]; simp
  exact hB.multiMartingaleReprIntegrand_ae_eq_of_repr hc
    (fun _ ↦ brownianIntegrable_zero) hrepr i

/-- Additivity of `multiMartingaleReprIntegrand` in each coordinate `((timeMeasure T).prod P)`-a.e.
-/
theorem multiMartingaleReprIntegrand_add_ae_eq
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hmeas : ∀ t, StronglyMeasurable (fun ω (i : ι) ↦ B i t ω)) {T : ℝ≥0}
    (hnat : ℱ T ≤ (Filtration.natural (fun u ω i ↦ B i u ω) hmeas).nullAugment P T)
    {ξ₁ ξ₂ : Ω → ℝ} (hξ₁m : StronglyMeasurable[ℱ T] ξ₁) (hξ₁2 : MemLp ξ₁ 2 P)
    (hξ₂m : StronglyMeasurable[ℱ T] ξ₂) (hξ₂2 : MemLp ξ₂ 2 P) (i : ι) :
    Function.uncurry (hB.multiMartingaleReprIntegrand T (ξ₁ + ξ₂) i) =ᵐ[(timeMeasure T).prod P]
      Function.uncurry ((hB.multiMartingaleReprIntegrand T ξ₁ +
        hB.multiMartingaleReprIntegrand T ξ₂) i) := by
  have := hB.isProbabilityMeasure
  have hZ₁ := hB.brownianIntegrable_multiMartingaleReprIntegrand T ξ₁
  have hZ₂ := hB.brownianIntegrable_multiMartingaleReprIntegrand T ξ₂
  have hrepr : (ξ₁ + ξ₂) =ᵐ[P] fun ω ↦
      (∫ ω', (ξ₁ + ξ₂) ω' ∂P) +
        indepMultiIto hB (hB.multiMartingaleReprIntegrand T ξ₁ +
          hB.multiMartingaleReprIntegrand T ξ₂) T ω := by
    rw [show (∫ ω', (ξ₁ + ξ₂) ω' ∂P) = (∫ ω', ξ₁ ω' ∂P) + ∫ ω', ξ₂ ω' ∂P from
      integral_add (hξ₁2.integrable one_le_two) (hξ₂2.integrable one_le_two)]
    filter_upwards [hB.multiMartingaleReprIntegrand_ae_eq hc hmeas hnat hξ₁m hξ₁2,
      hB.multiMartingaleReprIntegrand_ae_eq hc hmeas hnat hξ₂m hξ₂2,
      indepMultiIto_add_ae_eq hB hc hZ₁ hZ₂ T] with ω h1ω h2ω hI
    simp only [Pi.add_apply] at hI ⊢; rw [h1ω, h2ω, hI]; ring
  exact hB.multiMartingaleReprIntegrand_ae_eq_of_repr hc
    (fun j ↦ (hZ₁ j).add (hZ₂ j)) hrepr i

/-- Scalar-multiplication linearity of `multiMartingaleReprIntegrand` in each coordinate. -/
theorem multiMartingaleReprIntegrand_const_mul_ae_eq
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hmeas : ∀ t, StronglyMeasurable (fun ω (i : ι) ↦ B i t ω)) {T : ℝ≥0}
    (hnat : ℱ T ≤ (Filtration.natural (fun u ω i ↦ B i u ω) hmeas).nullAugment P T)
    {ξ : Ω → ℝ} (hξm : StronglyMeasurable[ℱ T] ξ) (hξ2 : MemLp ξ 2 P) (a : ℝ) (i : ι) :
    Function.uncurry (hB.multiMartingaleReprIntegrand T (fun ω ↦ a * ξ ω) i)
        =ᵐ[(timeMeasure T).prod P]
      Function.uncurry (fun t ω ↦ a * hB.multiMartingaleReprIntegrand T ξ i t ω) := by
  have hZ := hB.brownianIntegrable_multiMartingaleReprIntegrand T ξ
  have hrepr : (fun ω ↦ a * ξ ω) =ᵐ[P] fun ω ↦
      (∫ ω', a * ξ ω' ∂P) +
        indepMultiIto hB (fun j t ω' ↦ a * hB.multiMartingaleReprIntegrand T ξ j t ω') T ω := by
    rw [integral_const_mul]
    filter_upwards [hB.multiMartingaleReprIntegrand_ae_eq hc hmeas hnat hξm hξ2,
      indepMultiIto_const_mul_ae_eq hB hc hZ a T] with ω h1ω hI
    rw [h1ω, hI]; ring
  exact hB.multiMartingaleReprIntegrand_ae_eq_of_repr hc (fun j ↦ (hZ j).const_mul a) hrepr i

end IsFilteredIndepPreBrownian
end ProbabilityTheory

/-! ### Convenience Corollaries for Natural and Ambient-Null-Augmented Filtrations -/

namespace TauCeti.Probability.IsPreBrownianVector

variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
  {B : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Multidimensional Brownian Martingale Representation Theorem for the raw joint natural
filtration `Filtration.natural (fun u ω i ↦ B i u ω) hmeas`. -/
theorem exists_brownianIntegrable_natural
    (hB : IsPreBrownianVector B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hmeas : ∀ t, StronglyMeasurable (fun ω (i : ι) ↦ B i t ω)) {T : ℝ≥0}
    {ξ : Ω → ℝ} (hξm : StronglyMeasurable[Filtration.natural (fun u ω i ↦ B i u ω) hmeas T] ξ)
    (hξ2 : MemLp ξ 2 P) :
    ∃ Z : ι → ℝ≥0 → Ω → ℝ,
      (∀ i, BrownianIntegrable (Filtration.natural (fun u ω j ↦ B j u ω) hmeas) P (Z i)) ∧
      (∀ i t ω, T < t → Z i t ω = 0) ∧
      ξ =ᵐ[P] fun ω ↦ (∫ ω', ξ ω' ∂P) +
        indepMultiIto (hB.isFilteredIndepPreBrownian_natural hmeas) Z T ω :=
  (hB.isFilteredIndepPreBrownian_natural
    hmeas).exists_brownianIntegrable_ae_eq_integral_add_indepMultiIto
    hc hmeas ((Filtration.natural (fun u ω i ↦ B i u ω) hmeas).le_nullAugment P T) hξm hξ2

/-- Multidimensional Brownian Martingale Representation Theorem for the ambient-measurable null
augmentation `(Filtration.natural (fun u ω i ↦ B i u ω) hmeas).ambientNullAugmentation P`. -/
theorem exists_brownianIntegrable_ambientNullAugmentation_natural
    (hB : IsPreBrownianVector B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hmeas : ∀ t, StronglyMeasurable (fun ω (i : ι) ↦ B i t ω)) {T : ℝ≥0}
    {ξ : Ω → ℝ}
    (hξm : StronglyMeasurable[(Filtration.natural
      (fun u ω i ↦ B i u ω) hmeas).ambientNullAugmentation P T] ξ)
    (hξ2 : MemLp ξ 2 P) :
    ∃ Z : ι → ℝ≥0 → Ω → ℝ,
      (∀ i, BrownianIntegrable ((Filtration.natural
        (fun u ω j ↦ B j u ω) hmeas).ambientNullAugmentation P) P (Z i)) ∧
      (∀ i t ω, T < t → Z i t ω = 0) ∧
      ξ =ᵐ[P] fun ω ↦ (∫ ω', ξ ω' ∂P) +
        indepMultiIto (hB.isFilteredIndepPreBrownian_natural hmeas).ambientNullAugmentation
          Z T ω :=
  (hB.isFilteredIndepPreBrownian_natural
    hmeas).ambientNullAugmentation.exists_brownianIntegrable_ae_eq_integral_add_indepMultiIto
    hc hmeas (by rw [Filtration.ambientNullAugmentation_apply]; exact inf_le_right) hξm hξ2

end TauCeti.Probability.IsPreBrownianVector
namespace ProbabilityTheory

/-! ### Domain-Authentic `[Nontrivial]` Positive and Negative Witnesses -/

section Witnesses

/-- **Positive witness**: on the 2-dimensional product Wiener space `MultiWienerSpace (Fin 2)`
equipped with its joint natural filtration, `ξ ω = B 0 T ω + 2 * B 1 T ω` has mean `0` and
explicit canonical representing integrands `1` and `2` in coordinates `0` and `1`. -/
theorem exists_multi_brownian_martingale_repr_multiWienerSpace (T : ℝ≥0) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (B : Fin 2 → ℝ≥0 → Ω → ℝ) (hB : IsFilteredIndepPreBrownian ℱ B P) (ξ : Ω → ℝ),
      Nontrivial Ω ∧ (∀ i ω, Continuous (fun t ↦ B i t ω)) ∧
      (∀ t, StronglyMeasurable (fun ω (i : Fin 2) ↦ B i t ω)) ∧
      StronglyMeasurable[ℱ T] ξ ∧ MemLp ξ 2 P ∧ (∫ ω, ξ ω ∂P = 0) ∧
      (Function.uncurry (hB.multiMartingaleReprIntegrand T ξ 0) =ᵐ[(timeMeasure T).prod P]
        (fun _ ↦ (1 : ℝ))) ∧
      (Function.uncurry (hB.multiMartingaleReprIntegrand T ξ 1) =ᵐ[(timeMeasure T).prod P]
        (fun _ ↦ (2 : ℝ))) ∧
      ξ =ᵐ[P] fun ω ↦ (∫ ω', ξ ω' ∂P) +
        indepMultiIto hB (hB.multiMartingaleReprIntegrand T ξ) T ω := by
  let Ω := Fin 2 → ℕ → C(unitInterval, ℝ)
  let P : Measure Ω := piGluedWienerMeasure (Fin 2)
  let B : Fin 2 → ℝ≥0 → Ω → ℝ := piGluedWienerProcess (Fin 2)
  have hm : ∀ t, StronglyMeasurable (fun ω (i : Fin 2) ↦ B i t ω) := fun t ↦
    (Measurable.of_eval fun i ↦
      (measurable_gluedWienerProcess t).comp (measurable_pi_apply i)).stronglyMeasurable
  let ℱ := Filtration.natural (fun u ω (i : Fin 2) ↦ B i u ω) hm
  let hB : IsFilteredIndepPreBrownian ℱ B P :=
    isFilteredIndepPreBrownian_piGluedWienerProcess (Fin 2)
  have hc_pw : ∀ i ω, Continuous (fun t ↦ B i t ω) := fun i ω ↦
    continuous_gluedWienerProcess (ω i)
  have hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω) := fun i ↦ .of_forall (hc_pw i)
  let H : Fin 2 → ℝ≥0 → Ω → ℝ :=
    fun i ↦ if i = 0 then (1 : ℝ≥0 → Ω → ℝ) else fun _ _ ↦ (2 : ℝ)
  have hH_bi (i : Fin 2) : BrownianIntegrable ℱ P (H i) := by
    by_cases hi : i = 0 <;> simp only [H, hi, ↓reduceIte] <;>
      exact (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const _⟩
  let ξ : Ω → ℝ := fun ω ↦ B 0 T ω + 2 * B 1 T ω
  have hI0 : (hB.coord_isFilteredPreBrownianReal 0).itoIntegral (H 0) T =ᵐ[P] fun ω ↦ B 0 T ω := by
    have h1 := ((hB.coord_isFilteredPreBrownianReal 0).itoIntegral_one_indist (hc 0)).ae_eq_eval T
    rw [show H 0 = (1 : ℝ≥0 → Ω → ℝ) from rfl]
    filter_upwards [h1] with ω hω
    simpa [B, piGluedWienerProcess_apply, gluedWienerProcess_zero] using hω
  have hI1 : (hB.coord_isFilteredPreBrownianReal 1).itoIntegral (H 1) T =ᵐ[P]
      fun ω ↦ 2 * B 1 T ω := by
    have h1 := ((hB.coord_isFilteredPreBrownianReal 1).itoIntegral_one_indist (hc 1)).ae_eq_eval T
    have hcm := ((hB.coord_isFilteredPreBrownianReal 1).itoIntegral_const_mul_indist (hc 1)
      (brownianIntegrable_const_iff.mpr ⟨stronglyMeasurable_const, memLp_const 1⟩) 2).ae_eq_eval T
    rw [show H 1 = fun t ω ↦ (2 : ℝ) * (1 : ℝ≥0 → Ω → ℝ) t ω by ext; norm_num [H]]
    filter_upwards [h1, hcm] with ω h1ω hcmω
    rw [show (hB.coord_isFilteredPreBrownianReal 1).itoIntegral
        (fun t ω ↦ (2 : ℝ) * (1 : ℝ≥0 → Ω → ℝ) t ω) T ω =
        2 * (hB.coord_isFilteredPreBrownianReal 1).itoIntegral 1 T ω from hcmω,
      show (hB.coord_isFilteredPreBrownianReal 1).itoIntegral 1 T ω = B 1 T ω by
        simpa [B, gluedWienerProcess_zero (ω 1)] using h1ω]
  have hI_ξ : indepMultiIto hB H T =ᵐ[P] ξ := by
    filter_upwards [hI0, hI1] with ω h0 h1
    rw [indepMultiIto_apply, Fin.sum_univ_two, h0, h1]
  have hmean : ∫ ω, ξ ω ∂P = 0 := by
    rw [← integral_congr_ae hI_ξ]; exact hB.integral_indepMultiIto_eq_zero hc hH_bi T
  have hrepr : ξ =ᵐ[P] fun ω ↦ (∫ ω', ξ ω' ∂P) + indepMultiIto hB H T ω := by
    rw [hmean]; exact hI_ξ.symm.mono fun _ hω ↦ by dsimp only; rw [zero_add, hω]
  have hξm : StronglyMeasurable[ℱ T] ξ :=
    ((continuous_apply (0 : Fin 2)).comp_stronglyMeasurable
      (Filtration.stronglyAdapted_natural hm T)).add
      (((continuous_apply (1 : Fin 2)).comp_stronglyMeasurable
        (Filtration.stronglyAdapted_natural hm T)).const_mul 2)
  have hξ2 : MemLp ξ 2 P := (hB.memLp_indepMultiIto hc hH_bi T).ae_eq hI_ξ
  refine ⟨Ω, inferInstance, P, inferInstance, ℱ, B, hB, ξ, inferInstance, hc_pw, hm, hξm, hξ2,
    hmean, hB.multiMartingaleReprIntegrand_ae_eq_of_repr hc hH_bi hrepr 0,
    hB.multiMartingaleReprIntegrand_ae_eq_of_repr hc hH_bi hrepr 1,
    hB.multiMartingaleReprIntegrand_ae_eq hc hm (ℱ.le_nullAugment P T) hξm hξ2⟩

/-- **Sharpness counterexample (negative witness)**: enlarging the two-dimensional Brownian
filtration by an independent fair coin flip breaks multidimensional martingale representation. -/
theorem exists_not_representable_multi_enlarged_filtration :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (B : Fin 2 → ℝ≥0 → Ω → ℝ) (hB : IsFilteredIndepPreBrownian ℱ B P) (ξ : Ω → ℝ),
      Nontrivial Ω ∧ (∀ i ω, Continuous (fun t ↦ B i t ω)) ∧
      StronglyMeasurable[ℱ 1] ξ ∧ MemLp ξ 2 P ∧
      ¬ ∃ (c : ℝ) (Z : Fin 2 → ℝ≥0 → Ω → ℝ), (∀ i, BrownianIntegrable ℱ P (Z i)) ∧
        ξ =ᵐ[P] fun ω ↦ c + indepMultiIto hB Z 1 ω := by
  let Ω₁ := Fin 2 → ℕ → C(unitInterval, ℝ)
  let P₁ : Measure Ω₁ := piGluedWienerMeasure (Fin 2)
  let P₂ : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hP₂_prob : IsProbabilityMeasure P₂ := ⟨by
    simp only [P₂, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two⟩
  let Ω := Ω₁ × Bool
  let P : Measure Ω := P₁.prod P₂
  let B₁ : Fin 2 → ℝ≥0 → Ω₁ → ℝ := piGluedWienerProcess (Fin 2)
  have hm₁ : ∀ t, StronglyMeasurable (fun ω (i : Fin 2) ↦ B₁ i t ω) := fun t ↦
    (Measurable.of_eval fun i ↦
      (measurable_gluedWienerProcess t).comp (measurable_pi_apply i)).stronglyMeasurable
  let ℱ₁ := Filtration.natural (fun u ω (i : Fin 2) ↦ B₁ i u ω) hm₁
  let hB₁ := isFilteredIndepPreBrownian_piGluedWienerProcess (Fin 2)
  let B : Fin 2 → ℝ≥0 → Ω → ℝ := fun i t p ↦ B₁ i t p.1
  let ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω) :=
    { seq := fun t ↦ (ℱ₁ t).comap Prod.fst ⊔ MeasurableSpace.comap Prod.snd inferInstance
      mono' := fun _ _ hst ↦ sup_le_sup_right (MeasurableSpace.comap_mono (ℱ₁.mono hst)) _
      le' := fun t ↦ sup_le ((MeasurableSpace.comap_mono (ℱ₁.le t)).trans measurable_fst.comap_le)
        measurable_snd.comap_le }
  have hmap : Measure.map Prod.fst P = P₁ := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hB_pre_coord (i : Fin 2) : IsPreBrownianReal (B i) P := by
    refine ⟨fun I ↦ ?_⟩
    have hm_i : ∀ t, StronglyMeasurable (B₁ i t) := fun t ↦
      ((continuous_apply i).comp_stronglyMeasurable (hm₁ t))
    have hmeas_res : Measurable (fun ω : Ω₁ ↦ I.restrict fun x ↦ B₁ i x ω) :=
      measurable_pi_iff.mpr fun t ↦ (hm_i t).measurable
    refine ⟨hmeas_res.aemeasurable.comp_measurable measurable_fst, ?_⟩
    rw [show (fun p : Ω ↦ I.restrict fun x ↦ B i x p) =
        (fun ω : Ω₁ ↦ I.restrict fun x ↦ B₁ i x ω) ∘ Prod.fst from rfl,
      ← Measure.map_map hmeas_res measurable_fst, hmap]
    exact ((hB₁.2.1 i).hasLaw I).map_eq
  have hB_adp (i : Fin 2) : Adapted ℱ (B i) := fun t ↦
    ((hB₁.2.2.1 i t).comp (comap_measurable Prod.fst)).mono le_sup_left le_rfl
  have hB : IsFilteredIndepPreBrownian ℱ B P := by
    refine ⟨inferInstance, hB_pre_coord, hB_adp, fun s t hst ↦ ⟨?_, ?_⟩⟩
    · have hind₁ := (hB₁.2.2.2 hst).1
      rw [iIndepFun_iff] at hind₁
      rw [iIndepFun_iff]
      intro S f hf
      have hU' (i : Fin 2) : ∃ V : Set ℝ, MeasurableSet V ∧
          (i ∈ S → (fun p ↦ B i t p - B i s p) ⁻¹' V = f i) := by
        by_cases hi : i ∈ S
        · obtain ⟨V, hV, hVf⟩ := hf i hi; exact ⟨V, hV, fun _ ↦ hVf⟩
        · exact ⟨Set.univ, MeasurableSet.univ, fun h ↦ absurd h hi⟩
      choose U hU hfU using hU'
      have hpre (A : Set Ω₁) (hA : MeasurableSet A) : P (Prod.fst ⁻¹' A) = P₁ A := by
        rw [← hmap, Measure.map_apply measurable_fst hA]
      have hcoord₁ (i : Fin 2) : Measurable (fun ω ↦ B₁ i t ω - B₁ i s ω) :=
        ((continuous_apply i).comp_stronglyMeasurable (hm₁ t)).measurable.sub
          ((continuous_apply i).comp_stronglyMeasurable (hm₁ s)).measurable
      have hmeas_int : MeasurableSet
          (⋂ i ∈ S, (fun ω ↦ B₁ i t ω - B₁ i s ω) ⁻¹' U i) :=
        MeasurableSet.biInter S.countable_toSet fun i _ ↦ (hcoord₁ i) (hU i)
      have hfi (i : Fin 2) (hi : i ∈ S) :
          f i = Prod.fst ⁻¹' ((fun ω ↦ B₁ i t ω - B₁ i s ω) ⁻¹' U i) := (hfU i hi).symm
      have hint_eq : (⋂ i ∈ S, f i) =
          Prod.fst ⁻¹' (⋂ i ∈ S, (fun ω ↦ B₁ i t ω - B₁ i s ω) ⁻¹' U i) := by
        ext p; simp only [Set.mem_iInter, Set.mem_preimage]
        exact ⟨fun h i hi ↦ by simpa [hfi i hi] using h i hi,
          fun h i hi ↦ by rw [hfi i hi]; exact h i hi⟩
      rw [hint_eq, hpre _ hmeas_int,
        hind₁ S (f' := fun i ↦ (fun ω ↦ B₁ i t ω - B₁ i s ω) ⁻¹' U i)
          (fun i _ ↦ ⟨U i, hU i, rfl⟩)]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [hfi i hi, hpre _ ((hcoord₁ i) (hU i))]
    · let 𝒞₁ : Set (Set Ω) := {E | ∃ A, MeasurableSet[MeasurableSpace.comap
          (fun ω i ↦ B₁ i t ω - B₁ i s ω) inferInstance] A ∧ E = Prod.fst ⁻¹' A}
      let 𝒞₂ : Set (Set Ω) := {E | ∃ A C, MeasurableSet[ℱ₁ s] A ∧ MeasurableSet C ∧ E = A ×ˢ C}
      have hgen₁ : MeasurableSpace.comap (fun p i ↦ B i t p - B i s p) inferInstance =
          MeasurableSpace.generateFrom 𝒞₁ := by
        apply le_antisymm
        · rintro _ ⟨U, hU, rfl⟩
          exact MeasurableSpace.measurableSet_generateFrom
            ⟨(fun ω i ↦ B₁ i t ω - B₁ i s ω) ⁻¹' U, ⟨U, hU, rfl⟩, rfl⟩
        · refine MeasurableSpace.generateFrom_le ?_
          rintro _ ⟨_, ⟨U, hU, rfl⟩, rfl⟩; exact ⟨U, hU, rfl⟩
      have hgen₂ : ℱ s = MeasurableSpace.generateFrom 𝒞₂ := by
        apply le_antisymm
        · refine sup_le ?_ ?_
          · rintro _ ⟨A, hA, rfl⟩
            exact MeasurableSpace.measurableSet_generateFrom
              ⟨A, Set.univ, hA, MeasurableSet.univ, (Set.prod_univ).symm⟩
          · rintro _ ⟨C, hC, rfl⟩
            exact MeasurableSpace.measurableSet_generateFrom
              ⟨Set.univ, C, @MeasurableSet.univ Ω₁ (ℱ₁ s), hC, (Set.univ_prod).symm⟩
        · refine MeasurableSpace.generateFrom_le ?_
          rintro _ ⟨A, C, hA, hC, rfl⟩
          have hA' : MeasurableSet[ℱ s] (Prod.fst ⁻¹' A) :=
            (le_sup_left : (ℱ₁ s).comap Prod.fst ≤ ℱ s) _ ⟨A, hA, rfl⟩
          have hC' : MeasurableSet[ℱ s] (Prod.snd ⁻¹' C) :=
            (le_sup_right : MeasurableSpace.comap Prod.snd inferInstance ≤ ℱ s) _ ⟨C, hC, rfl⟩
          exact hA'.inter hC'
      have hpi₁ : IsPiSystem 𝒞₁ := by
        rintro _ ⟨A₁, hA₁, rfl⟩ _ ⟨A₂, hA₂, rfl⟩ _; exact ⟨A₁ ∩ A₂, hA₁.inter hA₂, rfl⟩
      have hpi₂ : IsPiSystem 𝒞₂ := by
        rintro _ ⟨A₁, C₁, hA₁, hC₁, rfl⟩ _ ⟨A₂, C₂, hA₂, hC₂, rfl⟩ _
        exact ⟨A₁ ∩ A₂, C₁ ∩ C₂, hA₁.inter hA₂, hC₁.inter hC₂, Set.prod_inter_prod⟩
      have hind_sets : IndepSets 𝒞₁ 𝒞₂ P := by
        rw [IndepSets_iff]
        rintro _ _ ⟨A₁, hA₁, rfl⟩ ⟨A₂, C₂, hA₂, hC₂, rfl⟩
        have hind_eq : P₁ (A₁ ∩ A₂) = P₁ A₁ * P₁ A₂ :=
          (Indep_iff _ _ _).mp (hB₁.2.2.2 hst).2 A₁ A₂ hA₁ hA₂
        rw [show Prod.fst ⁻¹' A₁ ∩ (A₂ ×ˢ C₂) = (A₁ ∩ A₂) ×ˢ C₂ by ext ⟨_, _⟩; simp [and_assoc],
          show Prod.fst ⁻¹' A₁ = A₁ ×ˢ (Set.univ : Set Bool) by ext ⟨_, _⟩; simp,
          Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, hind_eq, measure_univ, mul_one]
        ring
      have hsub_meas : Measurable (fun p : Ω ↦ fun i : Fin 2 ↦ B i t p - B i s p) :=
        measurable_pi_iff.mpr fun i ↦
          (((continuous_apply i).comp_stronglyMeasurable (hm₁ t)).measurable.sub
            ((continuous_apply i).comp_stronglyMeasurable (hm₁ s)).measurable).comp measurable_fst
      exact hind_sets.indep hsub_meas.comap_le (ℱ.le s) hpi₁ hpi₂ hgen₁ hgen₂
  have hc_pw : ∀ i p, Continuous (fun t ↦ B i t p) := fun i p ↦
    continuous_gluedWienerProcess (p.1 i)
  have hc : ∀ i, ∀ᵐ p ∂P, Continuous (fun t ↦ B i t p) := fun i ↦ .of_forall (hc_pw i)
  let ξ : Ω → ℝ := fun p ↦ if p.2 then 1 else -1
  have hξ0 : StronglyMeasurable[ℱ 0] ξ :=
    (((measurable_of_countable (fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp
      (comap_measurable Prod.snd)).stronglyMeasurable).mono le_sup_right
  have hξ1 : StronglyMeasurable[ℱ 1] ξ := hξ0.mono (ℱ.mono (zero_le : (0 : ℝ≥0) ≤ 1))
  have hξ2 : MemLp ξ 2 P := MemLp.of_bound (hξ1.mono (ℱ.le 1)).aestronglyMeasurable 1
    (.of_forall fun ⟨_, b⟩ ↦ by cases b <;> simp [ξ])
  refine ⟨Ω, inferInstance, P, inferInstance, ℱ, B, hB, ξ,
    ⟨⟨fun _ _ ↦ 0, false⟩, ⟨fun _ _ ↦ 0, true⟩, fun h ↦ by cases congrArg Prod.snd h⟩,
    hc_pw, hξ1, hξ2, ?_⟩
  rintro ⟨c, Z, hZ, hrepr⟩
  have hξ_mean : ∫ p, ξ p ∂P = 0 := by
    have hval : ∫ p, ξ p ∂P = ∫ b, (if b then (1 : ℝ) else -1) ∂P₂ := by
      have hprod := integral_prod_mul (μ := P₁) (ν := P₂)
        (f := fun _ : Ω₁ ↦ (1 : ℝ)) (g := fun b : Bool ↦ if b then (1 : ℝ) else -1)
      simpa [P, ξ, integral_const, probReal_univ] using hprod
    have hfin1 : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
    have hfin2 : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
    rw [hval, integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    norm_num
  have hc0 : c = 0 := by
    have hint := integral_congr_ae hrepr
    rw [hξ_mean, integral_add (integrable_const c)
      ((hB.memLp_indepMultiIto hc hZ 1).integrable one_le_two),
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      hB.integral_indepMultiIto_eq_zero hc hZ 1, add_zero] at hint
    exact hint.symm
  have hξ_sq : ∫ p, ξ p ^ 2 ∂P = 1 := by
    have : (fun p : Ω ↦ ξ p ^ 2) = fun _ ↦ (1 : ℝ) := by ext ⟨_, b⟩; cases b <;> norm_num [ξ]
    rw [this, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have horth : ∫ p, ξ p * indepMultiIto hB Z 1 p ∂P = 0 := by
    have hI_int := (hB.memLp_indepMultiIto hc hZ 1).integrable one_le_two
    have hmul_int := hξ2.integrable_mul (hB.memLp_indepMultiIto hc hZ 1)
    have hce0 : P[ξ * indepMultiIto hB Z 1 | ℱ 0] =ᵐ[P] fun _ ↦ (0 : ℝ) := by
      filter_upwards [condExp_mul_of_stronglyMeasurable_left (m := ℱ 0) hξ0 hmul_int hI_int,
        (hB.martingale_indepMultiIto hc hZ).condExp_ae_eq (zero_le : (0 : ℝ≥0) ≤ 1),
        hB.indepMultiIto_zero_time_ae_eq hc hZ] with p h1 h2 h0
      rw [h1, Pi.mul_apply, h2, h0, Pi.zero_apply, mul_zero]
    change ∫ p, (ξ * indepMultiIto hB Z 1) p ∂P = 0
    rw [← integral_condExp (ℱ.le 0), integral_congr_ae hce0, integral_const, smul_zero]
  have hsq0 : ∫ p, ξ p ^ 2 ∂P = 0 := by
    rw [← horth]
    exact integral_congr_ae (hrepr.mono fun p hp ↦ by
      dsimp only at hp ⊢; rw [hp, hc0, zero_add]; ring)
  linarith

end Witnesses

end ProbabilityTheory

end
end
