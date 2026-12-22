module

public import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import PaperLib.Probability.CentralLimitTheorem.StableConvergence

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Kernel.Composition.Prod
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Stable Slutsky Theorems, Stable Cramér–Wold, and Matrix Whitening

This module extends `PaperLib.Probability.CentralLimitTheorem.StableConvergence` with joint
Slutsky and Cramér–Wold transfers for random-scale and random-covariance martingale limit theorems:

1. **Joint stable Slutsky theorems**: if `X i → κ` (resp. `X i → Z`) `mG`-stably along a countably
   generated filter `l`, and `Y i → YLim` in `P`-probability with `YLim` measurable with respect to
   `mG`, then `(X i, Y i)` converges `mG`-stably (`prodMk_of_tendstoInMeasure`), yielding joint
   continuous mapping, scalar/real multiplication, nonzero-limit division, and rectangular matrix
   Slutsky transfers.
2. **Gaussian mixing Slutsky and Stable Cramér–Wold**: random-scale Gaussian multiplication and
   standardizing division (`ProbabilityTheory.mul_gaussianReal_stably`,
   `ProbabilityTheory.div_gaussianReal_std_mixing`), finite-dimensional inner-product Cramér–Wold
   characterization (`ProbabilityTheory.tendstoStablyKernel_iff_forall_inner`,
   `ProbabilityTheory.tendstoStablyKernel_multivariateGaussian_iff`), and positive-definite matrix
   square-root whitening (`ProbabilityTheory.tendstoInMeasure_cfc_sqrt_of_isHermitian`,
   `ProbabilityTheory.cfc_sqrt_multivariateGaussian_mixing`,
   `ProbabilityTheory.cfc_sqrt_multivariateGaussian_mixing_of_tendsto_ae`).
3. **Non-vacuity witness**: an explicit non-constant random-variance Markov kernel witness on
   `ℝ × ℝ` verifying `TendstoStablyKernel` and `div_gaussianReal_std_mixing`.

## Main declarations

* `MeasureTheory.TendstoStablyKernel.prodMk_of_tendstoInMeasure`,
  `MeasureTheory.TendstoStablyKernel.continuous_comp_prodMk_of_tendstoInMeasure`,
  `MeasureTheory.TendstoStablyKernel.smul_of_tendstoInMeasure`,
  `MeasureTheory.TendstoStablyKernel.mul_of_tendstoInMeasure`,
  `MeasureTheory.TendstoStablyKernel.div_of_tendstoInMeasure`,
  `MeasureTheory.TendstoStablyKernel.matrix_toEuclideanLin_of_tendstoInMeasure`: kernel-valued
  stable Slutsky pair, continuous-mapping, arithmetic, and matrix-linear transfers.
* `MeasureTheory.TendstoStably.prodMk_of_tendstoInMeasure`,
  `MeasureTheory.TendstoStably.continuous_comp_prodMk_of_tendstoInMeasure`,
  `MeasureTheory.TendstoStably.mul_of_tendstoInMeasure`,
  `MeasureTheory.TendstoStably.div_of_tendstoInMeasure`: random-variable stable Slutsky transfers.
* `ProbabilityTheory.mul_gaussianReal_stably`,
  `ProbabilityTheory.div_gaussianReal_std_mixing`: univariate random-variance Gaussian stable
  multiplication and mixing standardization.
* `ProbabilityTheory.tendstoStablyKernel_iff_forall_inner`,
  `ProbabilityTheory.tendstoStablyKernel_multivariateGaussian_iff`: stable Cramér–Wold theorem and
  multivariate Gaussian projection characterization.
* `ProbabilityTheory.matrix_toEuclideanLin_multivariateGaussian_stably`,
  `ProbabilityTheory.tendstoInMeasure_cfc_sqrt_of_isHermitian`,
  `ProbabilityTheory.cfc_sqrt_multivariateGaussian_mixing`,
  `ProbabilityTheory.cfc_sqrt_multivariateGaussian_mixing_of_tendsto_ae`: multivariate Gaussian
  matrix Slutsky and positive-definite `CFC.sqrt` whitening theorems.
* `ProbabilityTheory.exists_tendstoStablyKernel_nonconst_witness`: non-vacuity witness with a
  genuinely non-constant Markov limit kernel.

## References

* Edwin Fong, Andrew Yiu, *Asymptotics for parametric martingale posteriors*, arXiv:2410.17692
  (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory Set WithLp
open scoped BoundedContinuousFunction ENNReal MatrixOrder NNReal RealInnerProductSpace Topology

/-! ### 1. Joint Stable Slutsky Theorems -/

namespace MeasureTheory

section StableSlutskyHelpers

private lemma measurable_kernel_map_prodMk_right {Ω E E' : Type*}
    [mG : MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace E']
    {κ : Ω → Measure E} (hκp : ∀ ω, IsProbabilityMeasure (κ ω))
    (hκm : ∀ s : Set E, MeasurableSet s → Measurable[mG] (fun ω ↦ κ ω s))
    {YLim : Ω → E'} (hYL : Measurable[mG] YLim) :
    ∀ s : Set (E × E'), MeasurableSet s →
      Measurable[mG] (fun ω ↦ ((κ ω).map (fun x ↦ (x, YLim ω))) s) := by
  let κ₀ : Kernel Ω E := ⟨κ, Measure.measurable_of_measurable_coe κ hκm⟩
  have _ : IsMarkovKernel κ₀ := ⟨hκp⟩
  let η : Kernel Ω E' := Kernel.deterministic YLim hYL
  let π : Kernel Ω (E × E') := κ₀ ×ₖ η
  have h_eq : ∀ ω, π ω = (κ ω).map (fun x ↦ (x, YLim ω)) := fun ω ↦ by
    change (κ₀ ×ₖ η) ω = _
    rw [Kernel.prod_apply κ₀ η ω]
    exact Measure.prod_dirac (YLim ω)
  intro s hs
  simpa only [h_eq] using Kernel.measurable_coe π hs

private lemma stronglyMeasurable_kernel_integral {Ω α : Type*}
    [mG : MeasurableSpace Ω] [MeasurableSpace α]
    {κ : Ω → Measure α} (hκm : ∀ s : Set α, MeasurableSet s → Measurable[mG] (fun ω ↦ κ ω s))
    {f : α → ℝ} (hf : StronglyMeasurable f) :
    StronglyMeasurable[mG] (fun ω ↦ ∫ y, f y ∂κ ω) := by
  let κ₀ : Kernel Ω α := ⟨κ, Measure.measurable_of_measurable_coe κ hκm⟩
  exact StronglyMeasurable.integral_kernel (κ := κ₀) hf

private lemma setIntegral_condExp_eq_setIntegral {Ω : Type*} {mG : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] (hm : mG ≤ m₀)
    {S : Set Ω} (hS : MeasurableSet[mG] S) {g : Ω → ℝ} {C : ℝ}
    (hg : AEStronglyMeasurable g P) (hg_bdd : ∀ ω, ‖g ω‖ ≤ C) :
    ∫ ω, S.indicator (fun _ ↦ (1 : ℝ)) ω * P[g | mG] ω ∂P = ∫ ω in S, g ω ∂P := by
  have hintS : Integrable (S.indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator (hm S hS)
  have hg_int : Integrable g P := Integrable.of_bound hg C (ae_of_all _ hg_bdd)
  have hcg_sm : StronglyMeasurable[mG] (P[g | mG]) := stronglyMeasurable_condExp (m := mG)
  have hcg_bdd : ∀ᵐ ω ∂P, ‖P[g | mG] ω‖ ≤ C := by
    filter_upwards [ae_bdd_abs_condExp_of_ae_bdd_abs (m := mG) (ae_of_all _ fun ω ↦ by
      simpa only [Real.norm_eq_abs] using hg_bdd ω)] with ω hω
    simpa only [Real.norm_eq_abs] using hω
  have h1 : P[S.indicator (fun _ ↦ (1 : ℝ)) * P[g | mG] | mG] =ᵐ[P]
      P[S.indicator (fun _ ↦ (1 : ℝ)) | mG] * P[g | mG] :=
    condExp_mul_of_stronglyMeasurable_right hcg_sm
      (Integrable.mul_bdd hintS (hcg_sm.mono hm).aestronglyMeasurable hcg_bdd) hintS
  have h2 : P[P[S.indicator (fun _ ↦ (1 : ℝ)) | mG] * g | mG] =ᵐ[P]
      P[S.indicator (fun _ ↦ (1 : ℝ)) | mG] * P[g | mG] :=
    condExp_mul_of_stronglyMeasurable_left (stronglyMeasurable_condExp (m := mG))
      (Integrable.mul_bdd integrable_condExp hg (ae_of_all _ hg_bdd)) hg_int
  have h_lhs : ∫ ω, S.indicator (fun _ ↦ (1 : ℝ)) ω * P[g | mG] ω ∂P =
      ∫ ω, P[S.indicator (fun _ ↦ (1 : ℝ)) | mG] ω * g ω ∂P := by
    rw [← integral_condExp (μ := P) (m := mG) hm]
    have h_l : ∫ ω, P[S.indicator (fun _ ↦ (1 : ℝ)) * P[g | mG] | mG] ω ∂P =
        ∫ ω, P[S.indicator (fun _ ↦ (1 : ℝ)) | mG] ω * P[g | mG] ω ∂P :=
      integral_congr_ae h1
    have h_r : ∫ ω, P[S.indicator (fun _ ↦ (1 : ℝ)) | mG] ω * g ω ∂P =
        ∫ ω, P[S.indicator (fun _ ↦ (1 : ℝ)) | mG] ω * P[g | mG] ω ∂P := by
      rw [← integral_condExp (μ := P) (m := mG) hm]
      exact integral_congr_ae h2
    exact h_l.trans h_r.symm
  rw [h_lhs, condExp_of_stronglyMeasurable hm
    ((stronglyMeasurable_const (b := (1 : ℝ))).indicator hS) hintS,
    ← integral_indicator (hm S hS)]
  congr 1; ext ω
  by_cases hω : ω ∈ S <;> simp [hω]

private lemma tendsto_setIntegral_prodMk_of_piecewise {ι Ω E E' : Type*}
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [PseudoMetricSpace E'] [SecondCountableTopology E'] [MeasurableSpace E'] [BorelSpace E']
    {mG : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hm : mG ≤ m₀) {l : Filter ι}
    {X : ι → Ω → E} (hX : ∀ i, AEMeasurable (X i) P)
    {Y : ι → Ω → E'} (hY : ∀ i, AEMeasurable (Y i) P)
    {YLim : Ω → E'} (hYL : Measurable[mG] YLim)
    (hY_prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ P.real {ω | ε ≤ dist (Y i ω) (YLim ω)}) l (𝓝 0))
    {F : Set Ω} (hF : MeasurableSet[mG] F)
    {h : E × E' → ℝ} {L : ℝ≥0} {M₀ : ℝ} (h_lip : LipschitzWith L h)
    (h_bdd : ∀ p, |h p| ≤ M₀)
    {G_lim : Ω → ℝ} (hG_int : Integrable G_lim P) (hG_bdd : ∀ᵐ ω ∂P, |G_lim ω| ≤ M₀)
    {G_d : E' → Ω → ℝ}
    (hG_approx : ∀ (S : Set Ω) (d₀ : E') (r : ℝ), 0 ≤ r →
      (∀ ω ∈ S, dist (YLim ω) d₀ ≤ r) → MeasurableSet[mG] S →
      |∫ ω in S, G_lim ω ∂P - ∫ ω in S, G_d d₀ ω ∂P| ≤ (L : ℝ) * r * P.real S)
    (h_slice : ∀ (S : Set Ω) (d₀ : E'), MeasurableSet[mG] S →
      Tendsto (fun i ↦ ∫ ω in S, h (X i ω, d₀) ∂P) l (𝓝 (∫ ω in S, G_d d₀ ω ∂P))) :
    Tendsto (fun i ↦ ∫ ω in F, h (X i ω, Y i ω) ∂P) l (𝓝 (∫ ω in F, G_lim ω ∂P)) := by
  have _ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have _ : Nonempty E' := ⟨YLim (Classical.arbitrary Ω)⟩
  obtain ⟨ω₀, hω₀⟩ := hG_bdd.exists
  have hM₀_nn : 0 ≤ M₀ := (abs_nonneg _).trans hω₀
  have h_cont : Continuous h := h_lip.continuous
  have hYL_amb : Measurable YLim := hYL.mono hm le_rfl
  rw [Metric.tendsto_nhds]; intro ε hε
  let r : ℝ := ε / (8 * ((L : ℝ) + 1))
  have hr_pos : 0 < r := by positivity
  let d : ℕ → E' := TopologicalSpace.denseSeq E'
  let B : ℕ → Set E' := fun k ↦ Metric.closedBall (d k) r
  have hB_meas : ∀ k, MeasurableSet (B k) := fun k ↦ Metric.isClosed_closedBall.measurableSet
  have hB_cover : ⋃ k : ℕ, B k = Set.univ := by
    ext y; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq E').exists_mem_open
      Metric.isOpen_ball ⟨y, Metric.mem_ball_self hr_pos⟩
    exact ⟨k, Metric.mem_closedBall.mpr (Metric.mem_ball'.mp hk).le⟩
  let D : ℕ → Set E' := disjointed B
  have hD_meas : ∀ k, MeasurableSet (D k) := MeasurableSet.disjointed hB_meas
  have hD_disj : Pairwise (Function.onFun Disjoint D) := disjoint_disjointed B
  have hD_union : ⋃ k, D k = Set.univ := by rw [iUnion_disjointed, hB_cover]
  let A : ℕ → Set Ω := fun k ↦ YLim ⁻¹' D k
  have hA_measG : ∀ k, MeasurableSet[mG] (A k) := fun k ↦ hYL (hD_meas k)
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k ↦ hm _ (hA_measG k)
  have hA_disj : Pairwise (Function.onFun Disjoint A) := fun i j hij ↦
    (hD_disj hij).preimage YLim
  have hA_union : ⋃ k, A k = Set.univ := by rw [← Set.preimage_iUnion, hD_union, Set.preimage_univ]
  have hsum_F : HasSum (fun k ↦ P (F ∩ A k)) (P F) := by
    have hFA_disj : Pairwise (Function.onFun Disjoint fun k ↦ F ∩ A k) := fun i j hij ↦
      (hA_disj hij).mono Set.inter_subset_right Set.inter_subset_right
    have hFA_union : ⋃ k, F ∩ A k = F := by
      rw [← Set.inter_iUnion, hA_union, Set.inter_univ]
    have h1 := measure_iUnion hFA_disj (fun k ↦ (hm F hF).inter (hA_meas k)) (μ := P)
    rw [hFA_union] at h1
    rw [h1]
    exact CompleteLattice.summable.hasSum
  have htend_tail : Tendsto (fun K ↦ P.real (F \ ⋃ k ∈ Finset.range K, A k)) atTop (𝓝 0) := by
    have heq : ∀ K, P.real (F \ ⋃ k ∈ Finset.range K, A k) =
        P.real F - ∑ k ∈ Finset.range K, P.real (F ∩ A k) := fun K ↦ by
      have hmU : MeasurableSet (F ∩ ⋃ k ∈ Finset.range K, A k) :=
        (hm F hF).inter (Finset.measurableSet_biUnion _ fun k _ ↦ hA_meas k)
      have hdiff_eq : F \ ⋃ k ∈ Finset.range K, A k = F \ (F ∩ ⋃ k ∈ Finset.range K, A k) := by
        ext ω; simp only [Set.mem_sdiff, Set.mem_inter_iff]; tauto
      rw [hdiff_eq, measureReal_sdiff Set.inter_subset_left hmU, Set.inter_iUnion₂]
      rw [measureReal_biUnion_finset
        (fun i _ j _ hij ↦ (hA_disj hij).mono Set.inter_subset_right Set.inter_subset_right)
        (fun k _ ↦ (hm F hF).inter (hA_meas k))]
    simp_rw [heq]
    have hts : Tendsto (fun K ↦ ∑ k ∈ Finset.range K, P.real (F ∩ A k)) atTop (𝓝 (P.real F)) := by
      have hts_enn := hsum_F.tendsto_sum_nat
      have hcomp : Tendsto (fun K ↦ (∑ k ∈ Finset.range K, P (F ∩ A k)).toReal) atTop
          (𝓝 (P.real F)) :=
        (ENNReal.tendsto_toReal (measure_ne_top P F)).comp hts_enn
      refine hcomp.congr fun K ↦ ?_
      rw [ENNReal.toReal_sum (fun k _ ↦ measure_ne_top P (F ∩ A k))]
      rfl
    simpa only [sub_self] using (tendsto_const_nhds (x := P.real F)).sub hts
  obtain ⟨K, hK⟩ := ((tendsto_order.mp htend_tail).2 (ε / (8 * (M₀ + 1))) (by positivity)).exists
  let U_K : Set Ω := ⋃ k ∈ Finset.range K, A k
  let R_K : Set Ω := F \ U_K
  have hU_meas : MeasurableSet U_K := Finset.measurableSet_biUnion _ fun k _ ↦ hA_meas k
  have hR_meas : MeasurableSet R_K := (hm F hF).diff hU_meas
  have hFk_meas : ∀ k, MeasurableSet (F ∩ A k) := fun k ↦ (hm F hF).inter (hA_meas k)
  have hFk_disj : Pairwise (Function.onFun Disjoint fun k ↦ F ∩ A k) := fun i j hij ↦
    (hA_disj hij).mono Set.inter_subset_right Set.inter_subset_right
  have hsplit_F : F = (⋃ k ∈ Finset.range K, F ∩ A k) ∪ R_K := by
    ext ω
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff, R_K, U_K, Set.mem_sdiff]
    constructor
    · intro hFω
      by_cases h2 : ∃ k ∈ Finset.range K, ω ∈ A k
      · obtain ⟨k, hk, hAk⟩ := h2
        exact Or.inl ⟨k, hk, hFω, hAk⟩
      · exact Or.inr ⟨hFω, fun ⟨k, hk, hAk⟩ ↦ h2 ⟨k, hk, hAk⟩⟩
    · rintro (⟨_, _, hFω, _⟩ | ⟨hFω, _⟩) <;> exact hFω
  have hdisj_UR : Disjoint (⋃ k ∈ Finset.range K, F ∩ A k) R_K := by
    rw [Set.disjoint_left]; intro ω h1 h2
    simp only [Set.mem_iUnion, Set.mem_inter_iff] at h1
    simp only [R_K, U_K, Set.mem_sdiff, Set.mem_iUnion] at h2
    rcases h1 with ⟨k, hk, _, hAk⟩; exact h2.2 ⟨k, hk, hAk⟩
  have h_sum_real : ∑ k ∈ Finset.range K, P.real (F ∩ A k) ≤ 1 := by
    rw [← measureReal_biUnion_finset (fun i _ j _ hij ↦ hFk_disj hij) (fun k _ ↦ hFk_meas k)]
    exact measureReal_le_one
  have h_int_pair (i : ι) : Integrable (fun ω ↦ h (X i ω, Y i ω)) P :=
    Integrable.of_bound
      (h_cont.measurable.comp_aemeasurable ((hX i).prodMk (hY i))).aestronglyMeasurable
      M₀ (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using h_bdd (X i ω, Y i ω))
  have h_int_YL (i : ι) : Integrable (fun ω ↦ h (X i ω, YLim ω)) P :=
    Integrable.of_bound
      (h_cont.measurable.comp_aemeasurable
        ((hX i).prodMk hYL_amb.aemeasurable)).aestronglyMeasurable
      M₀ (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using h_bdd (X i ω, YLim ω))
  have h_int_dk (i : ι) (k : ℕ) : Integrable (fun ω ↦ h (X i ω, d k)) P :=
    Integrable.of_bound
      (h_cont.measurable.comp_aemeasurable ((hX i).prodMk aemeasurable_const)).aestronglyMeasurable
      M₀ (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using h_bdd (X i ω, d k))
  have h_split_int (f : Ω → ℝ) (hf : Integrable f P) :
      ∫ ω in F, f ω ∂P = (∑ k ∈ Finset.range K, ∫ ω in F ∩ A k, f ω ∂P) + ∫ ω in R_K, f ω ∂P := by
    conv_lhs => rw [hsplit_F]
    rw [setIntegral_union hdisj_UR hR_meas hf.integrableOn hf.integrableOn,
      integral_biUnion_finset (Finset.range K) (fun k _ ↦ hFk_meas k)
        (fun i _ j _ hij ↦ hFk_disj hij) (fun _ _ ↦ hf.integrableOn)]
  have h_RK_bound (f : Ω → ℝ) (hfb : ∀ᵐ ω ∂P, |f ω| ≤ M₀) :
      |∫ ω in R_K, f ω ∂P| ≤ M₀ * P.real R_K := by
    rw [← Real.norm_eq_abs]
    refine norm_setIntegral_le_of_norm_le_const_ae' (measure_lt_top P R_K)
      (hfb.mono fun _ hω _ ↦ by simpa only [Real.norm_eq_abs] using hω)
  have h_stepA (i : ι) (k : ℕ) :
      |∫ ω in F ∩ A k, h (X i ω, Y i ω) ∂P - ∫ ω in F ∩ A k, h (X i ω, YLim ω) ∂P| ≤
        (L : ℝ) * r * P.real (F ∩ A k) +
          (2 * M₀) * P.real {ω | r ≤ dist (Y i ω) (YLim ω)} := by
    have hdiff := (h_int_pair i).sub (h_int_YL i)
    rw [← integral_sub (h_int_pair i).integrableOn (h_int_YL i).integrableOn, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    let E_bad : Set Ω := {ω | r ≤ dist (Y i ω) (YLim ω)}
    have hEm : NullMeasurableSet E_bad P :=
      nullMeasurableSet_le aemeasurable_const
        (continuous_dist.measurable.comp_aemeasurable ((hY i).prodMk hYL_amb.aemeasurable))
    have hEm_rest : NullMeasurableSet E_bad (P.restrict (F ∩ A k)) :=
      hEm.mono_ac Measure.restrict_le_self.absolutelyContinuous
    have hsplit : (∫ ω in F ∩ A k, ‖h (X i ω, Y i ω) - h (X i ω, YLim ω)‖ ∂P) =
        (∫ ω in (F ∩ A k) ∩ E_badᶜ, ‖h (X i ω, Y i ω) - h (X i ω, YLim ω)‖ ∂P) +
        (∫ ω in (F ∩ A k) ∩ E_bad, ‖h (X i ω, Y i ω) - h (X i ω, YLim ω)‖ ∂P) := by
      have h1 := (integral_add_compl₀ hEm_rest hdiff.norm.integrableOn).symm
      rw [add_comm] at h1
      dsimp only [Pi.sub_apply] at h1
      simpa only [Measure.restrict_restrict₀ hEm_rest.compl, Measure.restrict_restrict₀ hEm_rest,
        Set.inter_comm (E_badᶜ), Set.inter_comm E_bad] using h1
    rw [hsplit]
    have hgood : (∫ ω in (F ∩ A k) ∩ E_badᶜ,
        ‖h (X i ω, Y i ω) - h (X i ω, YLim ω)‖ ∂P) ≤ (L : ℝ) * r * P.real (F ∩ A k) := by
      calc (∫ ω in (F ∩ A k) ∩ E_badᶜ, ‖h (X i ω, Y i ω) - h (X i ω, YLim ω)‖ ∂P)
          ≤ ∫ _ in (F ∩ A k) ∩ E_badᶜ, ((L : ℝ) * r) ∂P := by
            refine setIntegral_mono_on₀ hdiff.norm.integrableOn integrableOn_const
              ((hFk_meas k).nullMeasurableSet.inter hEm.compl) fun ω ⟨_, hωc⟩ ↦ ?_
            have hlt : dist (Y i ω) (YLim ω) < r := lt_of_not_ge (by simpa [E_bad] using hωc)
            rw [Real.norm_eq_abs, ← Real.dist_eq]
            refine (h_lip.dist_le_mul (X i ω, Y i ω) (X i ω, YLim ω)).trans ?_
            have hpd : dist (X i ω, Y i ω) (X i ω, YLim ω) ≤ r := by
              rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact hlt.le
            exact mul_le_mul_of_nonneg_left hpd L.coe_nonneg
        _ = (L : ℝ) * r * P.real ((F ∩ A k) ∩ E_badᶜ) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ (L : ℝ) * r * P.real (F ∩ A k) :=
            mul_le_mul_of_nonneg_left (measureReal_mono Set.inter_subset_left) (by positivity)
    have hbad : (∫ ω in (F ∩ A k) ∩ E_bad,
        ‖h (X i ω, Y i ω) - h (X i ω, YLim ω)‖ ∂P) ≤ (2 * M₀) * P.real E_bad := by
      calc (∫ ω in (F ∩ A k) ∩ E_bad, ‖h (X i ω, Y i ω) - h (X i ω, YLim ω)‖ ∂P)
          ≤ ∫ _ in (F ∩ A k) ∩ E_bad, (2 * M₀) ∂P := by
            refine setIntegral_mono hdiff.norm.integrableOn integrableOn_const fun ω ↦ ?_
            rw [Real.norm_eq_abs]
            linarith [abs_sub (h (X i ω, Y i ω)) (h (X i ω, YLim ω)),
              h_bdd (X i ω, Y i ω), h_bdd (X i ω, YLim ω)]
        _ = (2 * M₀) * P.real ((F ∩ A k) ∩ E_bad) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ (2 * M₀) * P.real E_bad :=
            mul_le_mul_of_nonneg_left (measureReal_mono Set.inter_subset_right) (by positivity)
    exact add_le_add hgood hbad
  have h_stepB (i : ι) (k : ℕ) :
      |∫ ω in F ∩ A k, h (X i ω, YLim ω) ∂P - ∫ ω in F ∩ A k, h (X i ω, d k) ∂P| ≤
        (L : ℝ) * r * P.real (F ∩ A k) := by
    rw [← integral_sub (h_int_YL i).integrableOn (h_int_dk i k).integrableOn, ← Real.norm_eq_abs]
    refine norm_setIntegral_le_of_norm_le_const (C := (L : ℝ) * r) (measure_lt_top P (F ∩ A k))
      fun ω hω ↦ ?_
    rw [Real.norm_eq_abs, ← Real.dist_eq]
    refine (h_lip.dist_le_mul (X i ω, YLim ω) (X i ω, d k)).trans ?_
    have hdk : dist (YLim ω) (d k) ≤ r := Metric.mem_closedBall.mp (disjointed_subset B k hω.2)
    have hpd : dist (X i ω, YLim ω) (X i ω, d k) ≤ r := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact hdk
    exact mul_le_mul_of_nonneg_left hpd L.coe_nonneg
  have h_stepD (k : ℕ) :
      |∫ ω in F ∩ A k, G_lim ω ∂P - ∫ ω in F ∩ A k, G_d (d k) ω ∂P| ≤
        (L : ℝ) * r * P.real (F ∩ A k) :=
    hG_approx (F ∩ A k) (d k) r hr_pos.le
      (fun ω hω ↦ Metric.mem_closedBall.mp (disjointed_subset B k hω.2)) (hF.inter (hA_measG k))
  have h_Lr : (L : ℝ) * r ≤ ε / 8 := by
    dsimp only [r]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : (0 : ℝ) < 8 * ((L : ℝ) + 1))]
    nlinarith [L.coe_nonneg]
  have h_bad_ev : ∀ᶠ i in l,
      (K : ℝ) * (2 * M₀) * P.real {ω | r ≤ dist (Y i ω) (YLim ω)} < ε / 8 := by
    have h0 : Tendsto (fun i ↦ (K : ℝ) * (2 * M₀) * P.real {ω | r ≤ dist (Y i ω) (YLim ω)})
        l (𝓝 0) := by
      simpa only [mul_zero] using (hY_prob r hr_pos).const_mul ((K : ℝ) * (2 * M₀))
    exact (tendsto_order.mp h0).2 (ε / 8) (by positivity)
  have h_slice_ev : ∀ᶠ i in l,
      ∑ k ∈ Finset.range K, |∫ ω in F ∩ A k, h (X i ω, d k) ∂P -
        ∫ ω in F ∩ A k, G_d (d k) ω ∂P| < ε / 8 := by
    have h0 : Tendsto (fun i ↦ ∑ k ∈ Finset.range K,
        |∫ ω in F ∩ A k, h (X i ω, d k) ∂P - ∫ ω in F ∩ A k, G_d (d k) ω ∂P|) l (𝓝 0) := by
      simpa only [Finset.sum_const_zero, Real.norm_eq_abs] using
        tendsto_finsetSum (Finset.range K) fun k _ ↦
          tendsto_iff_norm_sub_tendsto_zero.mp (h_slice (F ∩ A k) (d k) (hF.inter (hA_measG k)))
    exact (tendsto_order.mp h0).2 (ε / 8) (by positivity)
  filter_upwards [h_bad_ev, h_slice_ev] with i hbi hsi
  rw [Real.dist_eq, h_split_int _ (h_int_pair i), h_split_int G_lim hG_int]
  have hpiece_tri (k : ℕ) :
      |∫ ω in F ∩ A k, h (X i ω, Y i ω) ∂P - ∫ ω in F ∩ A k, G_lim ω ∂P| ≤
        3 * ((L : ℝ) * r * P.real (F ∩ A k)) +
          (2 * M₀) * P.real {ω | r ≤ dist (Y i ω) (YLim ω)} +
          |∫ ω in F ∩ A k, h (X i ω, d k) ∂P - ∫ ω in F ∩ A k, G_d (d k) ω ∂P| := by
    have hA := h_stepA i k
    have hB := h_stepB i k
    have hD := h_stepD k
    have t1 := abs_sub_le (∫ ω in F ∩ A k, h (X i ω, Y i ω) ∂P)
      (∫ ω in F ∩ A k, h (X i ω, YLim ω) ∂P) (∫ ω in F ∩ A k, G_lim ω ∂P)
    have t2 := abs_sub_le (∫ ω in F ∩ A k, h (X i ω, YLim ω) ∂P)
      (∫ ω in F ∩ A k, h (X i ω, d k) ∂P) (∫ ω in F ∩ A k, G_lim ω ∂P)
    have t3 := abs_sub_le (∫ ω in F ∩ A k, h (X i ω, d k) ∂P)
      (∫ ω in F ∩ A k, G_d (d k) ω ∂P) (∫ ω in F ∩ A k, G_lim ω ∂P)
    rw [abs_sub_comm (∫ ω in F ∩ A k, G_d (d k) ω ∂P) _] at t3
    linarith
  have hsum_pieces :
      |∑ k ∈ Finset.range K, (∫ ω in F ∩ A k, h (X i ω, Y i ω) ∂P -
          ∫ ω in F ∩ A k, G_lim ω ∂P)| ≤
        3 * (L : ℝ) * r * (∑ k ∈ Finset.range K, P.real (F ∩ A k)) +
          (K : ℝ) * (2 * M₀) * P.real {ω | r ≤ dist (Y i ω) (YLim ω)} +
          ∑ k ∈ Finset.range K, |∫ ω in F ∩ A k, h (X i ω, d k) ∂P -
            ∫ ω in F ∩ A k, G_d (d k) ω ∂P| := by
    calc _ ≤ ∑ k ∈ Finset.range K,
            |∫ ω in F ∩ A k, h (X i ω, Y i ω) ∂P - ∫ ω in F ∩ A k, G_lim ω ∂P| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range K, (3 * ((L : ℝ) * r * P.real (F ∩ A k)) +
            (2 * M₀) * P.real {ω | r ≤ dist (Y i ω) (YLim ω)} +
            |∫ ω in F ∩ A k, h (X i ω, d k) ∂P - ∫ ω in F ∩ A k, G_d (d k) ω ∂P|) :=
          Finset.sum_le_sum fun k _ ↦ hpiece_tri k
      _ = _ := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← Finset.mul_sum]; ring
  have h1 : 3 * (L : ℝ) * r * (∑ k ∈ Finset.range K, P.real (F ∩ A k)) ≤ 3 * (ε / 8) := by
    calc 3 * (L : ℝ) * r * (∑ k ∈ Finset.range K, P.real (F ∩ A k))
        ≤ 3 * ((L : ℝ) * r) * 1 := by
          rw [mul_assoc 3]
          exact mul_le_mul_of_nonneg_left h_sum_real (by positivity)
      _ ≤ 3 * (ε / 8) := by linarith
  have hR1 : |∫ ω in R_K, h (X i ω, Y i ω) ∂P| ≤ M₀ * P.real R_K :=
    h_RK_bound _ (ae_of_all _ fun ω ↦ h_bdd (X i ω, Y i ω))
  have hR2 : |∫ ω in R_K, G_lim ω ∂P| ≤ M₀ * P.real R_K := h_RK_bound G_lim hG_bdd
  have hRK_err : 2 * M₀ * P.real R_K < ε / 4 := by
    have hK_le : P.real R_K < ε / (8 * (M₀ + 1)) := hK
    calc 2 * M₀ * P.real R_K ≤ 2 * (M₀ + 1) * P.real R_K := by
          nlinarith [measureReal_nonneg (μ := P) (s := R_K)]
      _ < 2 * (M₀ + 1) * (ε / (8 * (M₀ + 1))) := mul_lt_mul_of_pos_left hK_le (by positivity)
      _ = ε / 4 := by field_simp; norm_num
  have h_tot_sub :
      |(∑ k ∈ Finset.range K, ∫ ω in F ∩ A k, h (X i ω, Y i ω) ∂P +
          ∫ ω in R_K, h (X i ω, Y i ω) ∂P) -
        (∑ k ∈ Finset.range K, ∫ ω in F ∩ A k, G_lim ω ∂P +
          ∫ ω in R_K, G_lim ω ∂P)| ≤
        |∑ k ∈ Finset.range K, (∫ ω in F ∩ A k, h (X i ω, Y i ω) ∂P -
          ∫ ω in F ∩ A k, G_lim ω ∂P)| +
        |∫ ω in R_K, h (X i ω, Y i ω) ∂P| + |∫ ω in R_K, G_lim ω ∂P| := by
    have heq : (∑ k ∈ Finset.range K, ∫ ω in F ∩ A k, h (X i ω, Y i ω) ∂P +
          ∫ ω in R_K, h (X i ω, Y i ω) ∂P) -
        (∑ k ∈ Finset.range K, ∫ ω in F ∩ A k, G_lim ω ∂P +
          ∫ ω in R_K, G_lim ω ∂P) =
        (∑ k ∈ Finset.range K, (∫ ω in F ∩ A k, h (X i ω, Y i ω) ∂P -
          ∫ ω in F ∩ A k, G_lim ω ∂P)) +
        (∫ ω in R_K, h (X i ω, Y i ω) ∂P - ∫ ω in R_K, G_lim ω ∂P) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [heq]
    linarith [abs_add_le
      (∑ k ∈ Finset.range K, (∫ ω in F ∩ A k, h (X i ω, Y i ω) ∂P - ∫ ω in F ∩ A k, G_lim ω ∂P))
      (∫ ω in R_K, h (X i ω, Y i ω) ∂P - ∫ ω in R_K, G_lim ω ∂P),
      abs_sub (∫ ω in R_K, h (X i ω, Y i ω) ∂P) (∫ ω in R_K, G_lim ω ∂P)]
  linarith

end StableSlutskyHelpers

section StableSlutsky

variable {ι Ω E E' F : Type*}

/-- **Joint kernel-valued stable Slutsky theorem**: if `X i → κ` `mG`-stably along a countably
generated filter `l`, each `Y i : Ω → E'` is `P`-a.e. measurable, `YLim : Ω → E'` is
`mG`-measurable, and `Y i → YLim` in `P`-probability, then `(X i, Y i)` converges `mG`-stably
to `ω ↦ (κ ω).map (fun x ↦ (x, YLim ω))`. -/
theorem TendstoStablyKernel.prodMk_of_tendstoInMeasure
    [PseudoMetricSpace E] [mE : MeasurableSpace E] [BorelSpace E]
    [PseudoMetricSpace E'] [SecondCountableTopology E'] [mE' : MeasurableSpace E'] [BorelSpace E']
    {X : ι → Ω → E} {l : Filter ι} [l.IsCountablyGenerated] {κ : Ω → Measure E}
    {Y : ι → Ω → E'} {YLim : Ω → E'}
    {mG : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : TendstoStablyKernel X l κ mG P) (hY : ∀ i, AEMeasurable (Y i) P)
    (hYL : Measurable[mG] YLim)
    (hY_prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ P.real {ω | ε ≤ dist (Y i ω) (YLim ω)}) l (𝓝 0)) :
    TendstoStablyKernel (fun i ω ↦ (X i ω, Y i ω)) l
      (fun ω ↦ (κ ω).map (fun x ↦ (x, YLim ω))) mG P := by
  obtain ⟨hm, hX_aem, hκp, hκm, hX_lim⟩ := tendstoStablyKernel_iff.mp hX
  let κ' : Ω → Measure (E × E') := fun ω ↦ (κ ω).map (fun x ↦ (x, YLim ω))
  have hκ'p : ∀ ω, IsProbabilityMeasure (κ' ω) := fun ω ↦ by
    let _ : IsProbabilityMeasure (κ ω) := hκp ω
    have hmf : Measurable (fun x : E ↦ (x, YLim ω)) := measurable_id.prodMk measurable_const
    exact ⟨by dsimp only [κ']; rw [Measure.map_apply hmf MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hκ'm : ∀ s : Set (E × E'), MeasurableSet s → Measurable[mG] (fun ω ↦ κ' ω s) :=
    @measurable_kernel_map_prodMk_right Ω E E' mG mE mE' κ hκp hκm YLim hYL
  have hκ'_amb : Measurable κ' :=
    (@Measure.measurable_of_measurable_coe (E × E') Ω (mE.prod mE') mG κ' hκ'm).mono hm le_rfl
  rw [tendstoStablyKernel_iff_forall_cond]
  refine ⟨hm, fun i ↦ (hX_aem i).prodMk (hY i), hκ'p, hκ'm, fun F hF hFP ↦ ?_⟩
  let _ : IsProbabilityMeasure (P[|F]) := cond_isProbabilityMeasure hFP
  let _ : IsProbabilityMeasure ((P[|F]).bind κ') :=
    isProbabilityMeasure_bind hκ'_amb.aemeasurable (ae_of_all _ hκ'p)
  rw [tendsto_iff_forall_lipschitz_integral_tendsto]
  rintro h ⟨M, h_osc⟩ ⟨L, h_lip⟩
  have h_cont : Continuous h := h_lip.continuous
  have _ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have _ : Nonempty E := by
    by_contra! hne
    have hu := measure_univ (μ := κ (Classical.arbitrary Ω))
    let _ := hκp (Classical.arbitrary Ω)
    rw [Set.univ_eq_empty_iff.mpr hne, measure_empty] at hu
    exact zero_ne_one hu
  have _ : Nonempty E' := ⟨YLim (Classical.arbitrary Ω)⟩
  let p₀ : E × E' := Classical.arbitrary (E × E')
  let M₀ : ℝ := |h p₀| + M + 1
  have h_bdd : ∀ p : E × E', |h p| ≤ M₀ := fun p ↦ by
    have hd : |h p - h p₀| ≤ M := Real.dist_eq (h p) (h p₀) ▸ h_osc p p₀
    linarith [abs_sub_abs_le_abs_sub (h p) (h p₀)]
  let G_lim : Ω → ℝ := fun ω ↦ ∫ p, h p ∂κ' ω
  let G_d : E' → Ω → ℝ := fun d₀ ω ↦ ∫ x, h (x, d₀) ∂κ ω
  have hG_bdd : ∀ ω, |G_lim ω| ≤ M₀ := fun ω ↦ by
    let _ := hκ'p ω
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ p, ‖h p‖ ∂κ' ω ≤ ∫ _, M₀ ∂κ' ω :=
          integral_mono (Integrable.of_bound h_cont.aestronglyMeasurable M₀
            (ae_of_all _ fun p ↦ by simpa only [Real.norm_eq_abs] using h_bdd p)).norm
            (integrable_const M₀) (fun p ↦ by simpa only [Real.norm_eq_abs] using h_bdd p)
      _ = M₀ := by simp
  have hG_sm : StronglyMeasurable[mG] G_lim :=
    @stronglyMeasurable_kernel_integral Ω (E × E') mG (mE.prod mE') κ' hκ'm h
      h_cont.measurable.stronglyMeasurable
  have hG_int : Integrable G_lim P :=
    Integrable.of_bound (hG_sm.mono hm).aestronglyMeasurable M₀
      (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using hG_bdd ω)
  have hGd_sm (d₀ : E') : StronglyMeasurable[mG] (G_d d₀) :=
    @stronglyMeasurable_kernel_integral Ω E mG mE κ hκm (fun x ↦ h (x, d₀))
      (h_cont.comp (continuous_id.prodMk continuous_const)).measurable.stronglyMeasurable
  have hGd_bdd (d₀ : E') (ω : Ω) : |G_d d₀ ω| ≤ M₀ := by
    let _ := hκp ω
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ x, ‖h (x, d₀)‖ ∂κ ω ≤ ∫ _, M₀ ∂κ ω :=
          integral_mono (Integrable.of_bound
            (h_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable M₀
            (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact h_bdd (x, d₀))).norm
            (integrable_const M₀) (fun x ↦ by rw [Real.norm_eq_abs]; exact h_bdd (x, d₀))
      _ = M₀ := by simp
  have hGd_int (d₀ : E') : Integrable (G_d d₀) P :=
    Integrable.of_bound ((hGd_sm d₀).mono hm).aestronglyMeasurable M₀
      (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using hGd_bdd d₀ ω)
  have hG_approx : ∀ (S : Set Ω) (d₀ : E') (r : ℝ), 0 ≤ r →
      (∀ ω ∈ S, dist (YLim ω) d₀ ≤ r) → MeasurableSet[mG] S →
      |∫ ω in S, G_lim ω ∂P - ∫ ω in S, G_d d₀ ω ∂P| ≤ (L : ℝ) * r * P.real S := by
    intro S d₀ r hr hSr hSm
    rw [← integral_sub hG_int.integrableOn (hGd_int d₀).integrableOn, ← Real.norm_eq_abs]
    refine norm_setIntegral_le_of_norm_le_const (C := (L : ℝ) * r) (measure_lt_top P S)
      fun ω hω ↦ ?_
    let _ := hκp ω
    have hG_eq : G_lim ω = ∫ x, h (x, YLim ω) ∂κ ω := by
      dsimp only [G_lim, κ']
      exact integral_map (measurable_id.prodMk measurable_const).aemeasurable
        h_cont.aestronglyMeasurable
    have h_int_YL : Integrable (fun x ↦ h (x, YLim ω)) (κ ω) :=
      Integrable.of_bound
        (h_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable M₀
        (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact h_bdd (x, YLim ω))
    have h_int_d0 : Integrable (fun x ↦ h (x, d₀)) (κ ω) :=
      Integrable.of_bound
        (h_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable M₀
        (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact h_bdd (x, d₀))
    rw [Real.norm_eq_abs, hG_eq]
    dsimp only [G_d]
    rw [← integral_sub h_int_YL h_int_d0, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ x, ‖h (x, YLim ω) - h (x, d₀)‖ ∂κ ω
        ≤ ∫ _, (L : ℝ) * r ∂κ ω := by
          refine integral_mono (h_int_YL.sub h_int_d0).norm (integrable_const _) fun x ↦ ?_
          rw [Real.norm_eq_abs, ← Real.dist_eq]
          refine (h_lip.dist_le_mul (x, YLim ω) (x, d₀)).trans ?_
          have hpd : dist (x, YLim ω) (x, d₀) ≤ r := by
            rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact hSr ω hω
          exact mul_le_mul_of_nonneg_left hpd L.coe_nonneg
      _ = (L : ℝ) * r := by simp
  have h_slice : ∀ (S : Set Ω) (d₀ : E'), MeasurableSet[mG] S →
      Tendsto (fun i ↦ ∫ ω in S, h (X i ω, d₀) ∂P) l (𝓝 (∫ ω in S, G_d d₀ ω ∂P)) := by
    intro S d₀ hSm
    let hd₀ : E →ᵇ ℝ :=
      { toFun := fun x ↦ h (x, d₀)
        continuous_toFun := h_cont.comp (continuous_id.prodMk continuous_const)
        map_bounded' := ⟨M, fun x₁ x₂ ↦ h_osc (x₁, d₀) (x₂, d₀)⟩ }
    have hintS : Integrable (S.indicator (fun _ ↦ (1 : ℝ))) P :=
      (integrable_const (1 : ℝ)).indicator (hm S hSm)
    have hst := hX_lim (S.indicator (fun _ ↦ (1 : ℝ))) hintS hd₀
    have hlhs : ∀ i, ∫ ω, S.indicator (fun _ ↦ (1 : ℝ)) ω * P[fun ω' ↦ hd₀ (X i ω') | mG] ω ∂P =
        ∫ ω in S, h (X i ω, d₀) ∂P := fun i ↦
      setIntegral_condExp_eq_setIntegral hm hSm
        (hd₀.continuous.measurable.comp_aemeasurable (hX_aem i)).aestronglyMeasurable
        (fun ω ↦ by dsimp only [hd₀]; rw [Real.norm_eq_abs]; exact h_bdd (X i ω, d₀))
    have hrhs : ∫ ω, S.indicator (fun _ ↦ (1 : ℝ)) ω * (∫ y, hd₀ y ∂κ ω) ∂P =
        ∫ ω in S, G_d d₀ ω ∂P := by
      rw [← integral_indicator (hm S hSm)]
      congr 1; ext ω; by_cases hω : ω ∈ S <;> simp [hω, G_d, hd₀]
    simpa only [hlhs, hrhs] using hst
  have ht_set := tendsto_setIntegral_prodMk_of_piecewise hm hX_aem hY hYL hY_prob hF h_lip
    h_bdd hG_int (ae_of_all _ hG_bdd) hG_approx h_slice
  have hlhs_cond (i : ι) :
      ∫ p, h p ∂(@Measure.toProbabilityMeasure (E × E') _
        ((P[|F]).map (fun ω ↦ (X i ω, Y i ω))) inferInstance : Measure (E × E')) =
      (P.real F)⁻¹ * ∫ ω in F, h (X i ω, Y i ω) ∂P := by
    rw [Measure.coe_toProbabilityMeasure, integral_map
      (((hX_aem i).prodMk (hY i)).mono_ac cond_absolutelyContinuous) h_cont.aestronglyMeasurable]
    unfold ProbabilityTheory.cond
    rw [integral_smul_measure, ENNReal.toReal_inv, ← Measure.real_def, smul_eq_mul]
  have hrhs_cond :
      ∫ p, h p ∂(@Measure.toProbabilityMeasure (E × E') _
        ((P[|F]).bind (fun ω ↦ (κ ω).map (fun x ↦ (x, YLim ω))))
        (isProbabilityMeasure_bind hκ'_amb.aemeasurable (ae_of_all _ hκ'p)) : Measure (E × E')) =
      (P.real F)⁻¹ * ∫ ω in F, G_lim ω ∂P := by
    rw [Measure.coe_toProbabilityMeasure, Measure.integral_bind hκ'_amb.aemeasurable
      (Integrable.of_bound h_cont.aestronglyMeasurable M₀
        (ae_of_all _ fun p ↦ by simpa only [Real.norm_eq_abs] using h_bdd p))]
    unfold ProbabilityTheory.cond
    rw [integral_smul_measure, ENNReal.toReal_inv, ← Measure.real_def, smul_eq_mul]
  simp_rw [hlhs_cond, hrhs_cond]
  exact ht_set.const_mul (P.real F)⁻¹

/-- **Continuous joint kernel-valued stable Slutsky theorem**: if `X i → κ` `mG`-stably along
a countably generated filter `l`, `Y i → YLim` in `P`-probability with `YLim` `mG`-measurable,
and `g : E × E' → F` is continuous, then `g (X i ω, Y i ω) → ω ↦ (κ ω).map (fun x ↦ g (x, YLim ω))`
`mG`-stably along `l`. -/
theorem TendstoStablyKernel.continuous_comp_prodMk_of_tendstoInMeasure
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [PseudoMetricSpace E'] [SecondCountableTopology E'] [MeasurableSpace E'] [BorelSpace E']
    [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F]
    {X : ι → Ω → E} {l : Filter ι} [l.IsCountablyGenerated] {κ : Ω → Measure E}
    {Y : ι → Ω → E'} {YLim : Ω → E'}
    {mG : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {g : E × E' → F} (hg : Continuous g)
    (hX : TendstoStablyKernel X l κ mG P) (hY : ∀ i, AEMeasurable (Y i) P)
    (hYL : Measurable[mG] YLim)
    (hY_prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ P.real {ω | ε ≤ dist (Y i ω) (YLim ω)}) l (𝓝 0)) :
    TendstoStablyKernel (fun i ω ↦ g (X i ω, Y i ω)) l
      (fun ω ↦ (κ ω).map (fun x ↦ g (x, YLim ω))) mG P := by
  have hprod := (hX.prodMk_of_tendstoInMeasure hY hYL hY_prob).continuous_comp hg
  have hmap_eq : ∀ ω, ((κ ω).map (fun x ↦ (x, YLim ω))).map g =
      (κ ω).map (fun x ↦ g (x, YLim ω)) := fun ω ↦
    Measure.map_map hg.measurable (measurable_id.prodMk measurable_const)
  simpa only [hmap_eq] using hprod

/-- **Almost-everywhere continuous joint kernel-valued stable Slutsky theorem**: if `g : E × E' → F`
is measurable and continuous almost everywhere under `P.bind (fun ω ↦ (κ ω).map (·, YLim ω))`,
then `g (X i ω, Y i ω) → ω ↦ (κ ω).map (fun x ↦ g (x, YLim ω))` `mG`-stably. -/
theorem TendstoStablyKernel.ae_continuousAt_comp_prodMk_of_tendstoInMeasure
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [PseudoMetricSpace E'] [SecondCountableTopology E'] [MeasurableSpace E'] [BorelSpace E']
    [TopologicalSpace F] [MeasurableSpace F] [OpensMeasurableSpace F]
    {X : ι → Ω → E} {l : Filter ι} [l.IsCountablyGenerated] {κ : Ω → Measure E}
    {Y : ι → Ω → E'} {YLim : Ω → E'}
    {mG : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {g : E × E' → F} (hg_meas : Measurable g)
    (hg_cont : ∀ᵐ p ∂(P.bind (fun ω ↦ (κ ω).map (fun x ↦ (x, YLim ω)))), ContinuousAt g p)
    (hX : TendstoStablyKernel X l κ mG P) (hY : ∀ i, AEMeasurable (Y i) P)
    (hYL : Measurable[mG] YLim)
    (hY_prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ P.real {ω | ε ≤ dist (Y i ω) (YLim ω)}) l (𝓝 0)) :
    TendstoStablyKernel (fun i ω ↦ g (X i ω, Y i ω)) l
      (fun ω ↦ (κ ω).map (fun x ↦ g (x, YLim ω))) mG P := by
  have hprod := (hX.prodMk_of_tendstoInMeasure hY hYL hY_prob).continuous_comp_of_ae_continuousAt
    hg_meas hg_cont
  have hmap_eq : ∀ ω, ((κ ω).map (fun x ↦ (x, YLim ω))).map g =
      (κ ω).map (fun x ↦ g (x, YLim ω)) := fun ω ↦
    Measure.map_map hg_meas (measurable_id.prodMk measurable_const)
  simpa only [hmap_eq] using hprod

/-- **Scalar-multiplication stable Slutsky theorem**: if `X i → κ` `mG`-stably in a real normed
Borel space `E` and `c i → cLim` in `P`-probability with `cLim` `mG`-measurable, then
`c i ω • X i ω → ω ↦ (κ ω).map (fun x ↦ cLim ω • x)` `mG`-stably. -/
theorem TendstoStablyKernel.smul_of_tendstoInMeasure
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] {X : ι → Ω → E} {l : Filter ι} [l.IsCountablyGenerated] {κ : Ω → Measure E}
    {c : ι → Ω → ℝ} {cLim : Ω → ℝ}
    {mG : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : TendstoStablyKernel X l κ mG P) (hc : ∀ i, AEMeasurable (c i) P)
    (hcL : Measurable[mG] cLim)
    (hc_prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ P.real {ω | ε ≤ |c i ω - cLim ω|}) l (𝓝 0)) :
    TendstoStablyKernel (fun i ω ↦ c i ω • X i ω) l
      (fun ω ↦ (κ ω).map (fun x ↦ cLim ω • x)) mG P :=
  hX.continuous_comp_prodMk_of_tendstoInMeasure (g := fun p : E × ℝ ↦ p.2 • p.1)
    (continuous_snd.smul continuous_fst) hc hcL
    fun ε hε ↦ by simpa only [Real.dist_eq] using hc_prob ε hε

/-- **Real-multiplication stable Slutsky theorem**: if `X i → κ` `mG`-stably in `ℝ` and
`Y i → YLim` in `P`-probability with `YLim` `mG`-measurable, then
`X i ω * Y i ω → ω ↦ (κ ω).map (fun x ↦ x * YLim ω)` `mG`-stably. -/
theorem TendstoStablyKernel.mul_of_tendstoInMeasure
    {X Y : ι → Ω → ℝ} {l : Filter ι} [l.IsCountablyGenerated] {κ : Ω → Measure ℝ} {YLim : Ω → ℝ}
    {mG : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : TendstoStablyKernel X l κ mG P) (hY : ∀ i, AEMeasurable (Y i) P)
    (hYL : Measurable[mG] YLim)
    (hY_prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ P.real {ω | ε ≤ |Y i ω - YLim ω|}) l (𝓝 0)) :
    TendstoStablyKernel (fun i ω ↦ X i ω * Y i ω) l
      (fun ω ↦ (κ ω).map (fun x ↦ x * YLim ω)) mG P :=
  hX.continuous_comp_prodMk_of_tendstoInMeasure (g := fun p : ℝ × ℝ ↦ p.1 * p.2)
    (continuous_fst.mul continuous_snd) hY hYL
    fun ε hε ↦ by simpa only [Real.dist_eq] using hY_prob ε hε

/-- **Real-division stable Slutsky theorem**: if `X i → κ` `mG`-stably in `ℝ`, `Y i → YLim` in
`P`-probability with `YLim` `mG`-measurable and `∀ᵐ ω ∂P, YLim ω ≠ 0`, then
`X i ω / Y i ω → ω ↦ (κ ω).map (fun x ↦ x / YLim ω)` `mG`-stably. -/
theorem TendstoStablyKernel.div_of_tendstoInMeasure
    {X Y : ι → Ω → ℝ} {l : Filter ι} [l.IsCountablyGenerated] {κ : Ω → Measure ℝ} {YLim : Ω → ℝ}
    {mG : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : TendstoStablyKernel X l κ mG P) (hY : ∀ i, AEMeasurable (Y i) P)
    (hYL : Measurable[mG] YLim) (hYL_nz : ∀ᵐ ω ∂P, YLim ω ≠ 0)
    (hY_prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ P.real {ω | ε ≤ |Y i ω - YLim ω|}) l (𝓝 0)) :
    TendstoStablyKernel (fun i ω ↦ X i ω / Y i ω) l
      (fun ω ↦ (κ ω).map (fun x ↦ x / YLim ω)) mG P := by
  obtain ⟨hm, _, hκp, hκm, _⟩ := tendstoStablyKernel_iff.mp hX
  let κ' : Ω → Measure (ℝ × ℝ) := fun ω ↦ (κ ω).map (fun x ↦ (x, YLim ω))
  have hκ'_m : Measurable κ' :=
    (@Measure.measurable_of_measurable_coe (ℝ × ℝ) Ω _ mG κ'
      (@measurable_kernel_map_prodMk_right Ω ℝ ℝ mG _ _ κ hκp hκm YLim hYL)).mono hm le_rfl
  have h_ae_nz : ∀ᵐ p ∂(P.bind κ'), ContinuousAt (fun q : ℝ × ℝ ↦ q.1 / q.2) p := by
    have h_snd_nz : ∀ᵐ p ∂(P.bind κ'), p.2 ≠ 0 := by
      rw [ae_iff]
      have heq : {p : ℝ × ℝ | ¬ p.2 ≠ 0} = Prod.snd ⁻¹' ({0} : Set ℝ) := by ext p; simp
      have hs : MeasurableSet (Prod.snd ⁻¹' ({0} : Set ℝ)) :=
        measurable_snd (α := ℝ) (measurableSet_singleton (0 : ℝ))
      have h_bind_zero : (P.bind κ') (Prod.snd ⁻¹' ({0} : Set ℝ)) = 0 := by
        rw [Measure.bind_apply hs hκ'_m.aemeasurable]
        refine (lintegral_eq_zero_iff
          ((Measure.measurable_coe hs).comp hκ'_m)).mpr ?_
        filter_upwards [hYL_nz] with ω hω
        have hmf : Measurable (fun x : ℝ ↦ (x, YLim ω)) := measurable_id.prodMk measurable_const
        dsimp only [Function.comp_apply, κ', Pi.zero_apply]
        rw [Measure.map_apply hmf hs]
        have hemp : (fun x : ℝ ↦ (x, YLim ω)) ⁻¹' (Prod.snd ⁻¹' ({0} : Set ℝ)) = ∅ := by
          ext x; simp [hω]
        rw [hemp, measure_empty]
      rw [heq, h_bind_zero]
    exact h_snd_nz.mono fun p hp ↦ continuousAt_fst.div continuousAt_snd hp
  exact hX.ae_continuousAt_comp_prodMk_of_tendstoInMeasure (measurable_fst.div measurable_snd)
    h_ae_nz hY hYL fun ε hε ↦ by simpa only [Real.dist_eq] using hY_prob ε hε

/-- **Rectangular matrix stable Slutsky theorem**: if `W i → κ` `mG`-stably in
`EuclideanSpace ℝ ι`, `A i : Ω → Matrix κ' ι ℝ` are `P`-a.e. measurable, `ALim : Ω → Matrix κ' ι ℝ`
is `mG`-measurable, and `A i → ALim` entrywise in `P`-probability, then
`(A i ω).toEuclideanLin (W i ω) → ω ↦ (κ ω).map (fun x ↦ (ALim ω).toEuclideanLin x)` `mG`-stably. -/
theorem TendstoStablyKernel.matrix_toEuclideanLin_of_tendstoInMeasure
    {κ' ι' : Type*} [Finite κ'] [Fintype ι'] [DecidableEq ι']
    {W : ι → Ω → EuclideanSpace ℝ ι'} {l : Filter ι} [l.IsCountablyGenerated]
    {κ : Ω → Measure (EuclideanSpace ℝ ι')} {A : ι → Ω → Matrix κ' ι' ℝ} {ALim : Ω → Matrix κ' ι' ℝ}
    {mG : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hW : TendstoStablyKernel W l κ mG P) (hA : ∀ i, AEMeasurable (A i) P)
    (hAL : Measurable[mG] ALim)
    (hA_prob : ∀ (r : κ') (c : ι') (ε : ℝ), 0 < ε →
      Tendsto (fun i ↦ P.real {ω | ε ≤ |A i ω r c - ALim ω r c|}) l (𝓝 0)) :
    TendstoStablyKernel (fun i ω ↦ (A i ω).toEuclideanLin (W i ω)) l
      (fun ω ↦ (κ ω).map (fun x ↦ (ALim ω).toEuclideanLin x)) mG P := by
  cases nonempty_fintype κ'
  let φ : Matrix κ' ι' ℝ → EuclideanSpace ℝ (κ' × ι') := fun M ↦
    WithLp.toLp 2 (fun p : κ' × ι' ↦ M p.1 p.2)
  have hφ_cont : Continuous φ :=
    (PiLp.continuous_toLp 2 (fun _ : κ' × ι' ↦ ℝ)).comp
      (continuous_pi fun p ↦ Continuous.matrix_elem continuous_id p.1 p.2)
  have hφA : ∀ i, AEMeasurable (fun ω ↦ φ (A i ω)) P := fun i ↦
    hφ_cont.measurable.comp_aemeasurable (hA i)
  have hφAL : Measurable[mG] (fun ω ↦ φ (ALim ω)) := hφ_cont.measurable.comp hAL
  have hφ_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ P.real {ω | ε ≤ dist (φ (A i ω)) (φ (ALim ω))}) l (𝓝 0) := by
    intro ε hε
    have hN_pos : (0 : ℝ) < (Fintype.card (κ' × ι') : ℝ) + 1 := by positivity
    have hδ : 0 < ε / Real.sqrt ((Fintype.card (κ' × ι') : ℝ) + 1) :=
      div_pos hε (Real.sqrt_pos.mpr hN_pos)
    have hsub (i : ι) : {ω | ε ≤ dist (φ (A i ω)) (φ (ALim ω))} ⊆
        ⋃ p : κ' × ι', {ω | ε / Real.sqrt ((Fintype.card (κ' × ι') : ℝ) + 1) ≤
          |A i ω p.1 p.2 - ALim ω p.1 p.2|} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hω ⊢
      by_contra! hlt
      have hsq : dist (φ (A i ω)) (φ (ALim ω)) ^ 2 < ε ^ 2 := by
        rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        have hsum : ∑ p : κ' × ι', dist (A i ω p.1 p.2) (ALim ω p.1 p.2) ^ 2 ≤
            (Fintype.card (κ' × ι') : ℝ) *
              (ε / Real.sqrt ((Fintype.card (κ' × ι') : ℝ) + 1)) ^ 2 := by
          calc
            ∑ p : κ' × ι', dist (A i ω p.1 p.2) (ALim ω p.1 p.2) ^ 2
                ≤ ∑ _ : κ' × ι', (ε / Real.sqrt ((Fintype.card (κ' × ι') : ℝ) + 1)) ^ 2 := by
              refine Finset.sum_le_sum fun p _ ↦ ?_
              have hp : dist (A i ω p.1 p.2) (ALim ω p.1 p.2) <
                  ε / Real.sqrt ((Fintype.card (κ' × ι') : ℝ) + 1) := by
                simpa only [Real.dist_eq] using hlt p
              exact pow_le_pow_left₀ dist_nonneg hp.le 2
            _ = (Fintype.card (κ' × ι') : ℝ) *
                (ε / Real.sqrt ((Fintype.card (κ' × ι') : ℝ) + 1)) ^ 2 := by
              simp [nsmul_eq_mul]
        have hstrict : (Fintype.card (κ' × ι') : ℝ) *
            (ε / Real.sqrt ((Fintype.card (κ' × ι') : ℝ) + 1)) ^ 2 < ε ^ 2 := by
          rw [div_pow, Real.sq_sqrt hN_pos.le, mul_div_assoc', div_lt_iff₀ hN_pos]
          nlinarith [sq_pos_of_pos hε]
        exact hsum.trans_lt hstrict
      have hlt_dist : dist (φ (A i ω)) (φ (ALim ω)) < ε := by
        nlinarith [dist_nonneg (x := φ (A i ω)) (y := φ (ALim ω))]
      exact not_le_of_gt hlt_dist hω
    have hle (i : ι) : P.real {ω | ε ≤ dist (φ (A i ω)) (φ (ALim ω))} ≤
        ∑ p : κ' × ι', P.real {ω | ε / Real.sqrt ((Fintype.card (κ' × ι') : ℝ) + 1) ≤
          |A i ω p.1 p.2 - ALim ω p.1 p.2|} :=
      (measureReal_mono (hsub i)).trans (measureReal_iUnion_fintype_le _)
    have hsum_lim : Tendsto (fun i ↦ ∑ p : κ' × ι', P.real
        {ω | ε / Real.sqrt ((Fintype.card (κ' × ι') : ℝ) + 1) ≤
          |A i ω p.1 p.2 - ALim ω p.1 p.2|})
        l (𝓝 0) := by
      simpa only [Finset.sum_const, nsmul_zero] using
        tendsto_finsetSum (Finset.univ : Finset (κ' × ι')) fun p _ ↦ hA_prob p.1 p.2 _ hδ
    exact squeeze_zero (fun _ ↦ measureReal_nonneg) hle hsum_lim
  let g : EuclideanSpace ℝ ι' × EuclideanSpace ℝ (κ' × ι') → EuclideanSpace ℝ κ' :=
    fun q ↦ (Matrix.of (fun r c ↦ q.2.ofLp (r, c))).toEuclideanLin q.1
  have hg_cont : Continuous g := by
    have hpi : Continuous (fun q : EuclideanSpace ℝ ι' × EuclideanSpace ℝ (κ' × ι') ↦
        fun k : κ' ↦ ∑ j : ι', q.2.ofLp (k, j) * q.1.ofLp j) := by
      refine continuous_pi fun k ↦ continuous_finsetSum Finset.univ fun j _ ↦ ?_
      have hA_c : Continuous
          (fun q : EuclideanSpace ℝ ι' × EuclideanSpace ℝ (κ' × ι') ↦ q.2.ofLp (k, j)) :=
        (continuous_apply (k, j)).comp ((PiLp.continuous_ofLp 2 (fun _ : κ' × ι' ↦ ℝ)).comp
          continuous_snd)
      have hx_c : Continuous
          (fun q : EuclideanSpace ℝ ι' × EuclideanSpace ℝ (κ' × ι') ↦ q.1.ofLp j) :=
        (continuous_apply j).comp ((PiLp.continuous_ofLp 2 (fun _ : ι' ↦ ℝ)).comp continuous_fst)
      exact hA_c.mul hx_c
    have heq : g = fun q ↦ WithLp.toLp 2 (fun k : κ' ↦ ∑ j : ι', q.2.ofLp (k, j) * q.1.ofLp j) := by
      ext ⟨x, A⟩ k
      simp [g, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [heq]
    exact (PiLp.continuous_toLp 2 (fun _ : κ' ↦ ℝ)).comp hpi
  have hres := hW.continuous_comp_prodMk_of_tendstoInMeasure hg_cont hφA hφAL hφ_prob
  have heq_fn : (fun i ω ↦ g (W i ω, φ (A i ω))) =
      fun i ω ↦ (A i ω).toEuclideanLin (W i ω) := by
    ext i ω k; rfl
  have heq_lim : (fun ω ↦ (κ ω).map (fun x ↦ g (x, φ (ALim ω)))) =
      fun ω ↦ (κ ω).map (fun x ↦ (ALim ω).toEuclideanLin x) := by
    ext ω s _; rfl
  simpa only [heq_fn, heq_lim] using hres

/-- **Joint random-variable stable Slutsky theorem**: if `X i → Z` `mG`-stably along a countably
generated filter `l`, each `Y i : Ω → E'` is `P`-a.e. measurable, `YLim : Ω → E'` is
`mG`-measurable, and `Y i → YLim` in `P`-probability, then `(X i, Y i) → (Z, YLim)` `mG`-stably. -/
theorem TendstoStably.prodMk_of_tendstoInMeasure
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [PseudoMetricSpace E'] [SecondCountableTopology E'] [MeasurableSpace E'] [BorelSpace E']
    {X : ι → Ω → E} {l : Filter ι} [l.IsCountablyGenerated] {Z : Ω → E}
    {Y : ι → Ω → E'} {YLim : Ω → E'}
    {mG : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : TendstoStably X l Z mG P) (hY : ∀ i, AEMeasurable (Y i) P)
    (hYL : Measurable[mG] YLim)
    (hY_prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ P.real {ω | ε ≤ dist (Y i ω) (YLim ω)}) l (𝓝 0)) :
    TendstoStably (fun i ω ↦ (X i ω, Y i ω)) l (fun ω ↦ (Z ω, YLim ω)) mG P := by
  obtain ⟨hm, hX_aem, hZ, hX_lim⟩ := tendstoStably_iff.mp hX
  have hYL_amb : Measurable YLim := hYL.mono hm le_rfl
  rw [tendstoStably_iff_forall_cond]
  refine ⟨hm, fun i ↦ (hX_aem i).prodMk (hY i), hZ.prodMk hYL_amb.aemeasurable, fun F hF hFP ↦ ?_⟩
  let _ : IsProbabilityMeasure (P[|F]) := cond_isProbabilityMeasure hFP
  rw [tendsto_iff_forall_lipschitz_integral_tendsto]
  rintro h ⟨M, h_osc⟩ ⟨L, h_lip⟩
  have h_cont : Continuous h := h_lip.continuous
  have _ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  let p₀ : E × E' := (Z (Classical.arbitrary Ω), YLim (Classical.arbitrary Ω))
  let M₀ : ℝ := |h p₀| + M + 1
  have h_bdd : ∀ p : E × E', |h p| ≤ M₀ := fun p ↦ by
    have hd : |h p - h p₀| ≤ M := Real.dist_eq (h p) (h p₀) ▸ h_osc p p₀
    linarith [abs_sub_abs_le_abs_sub (h p) (h p₀)]
  let G_lim : Ω → ℝ := fun ω ↦ h (Z ω, YLim ω)
  let G_d : E' → Ω → ℝ := fun d₀ ω ↦ h (Z ω, d₀)
  have hG_int : Integrable G_lim P :=
    Integrable.of_bound
      (h_cont.measurable.comp_aemeasurable (hZ.prodMk hYL_amb.aemeasurable)).aestronglyMeasurable
      M₀ (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using h_bdd (Z ω, YLim ω))
  have hGd_int (d₀ : E') : Integrable (G_d d₀) P :=
    Integrable.of_bound
      (h_cont.measurable.comp_aemeasurable (hZ.prodMk aemeasurable_const)).aestronglyMeasurable
      M₀ (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using h_bdd (Z ω, d₀))
  have hG_approx : ∀ (S : Set Ω) (d₀ : E') (r : ℝ), 0 ≤ r →
      (∀ ω ∈ S, dist (YLim ω) d₀ ≤ r) → MeasurableSet[mG] S →
      |∫ ω in S, G_lim ω ∂P - ∫ ω in S, G_d d₀ ω ∂P| ≤ (L : ℝ) * r * P.real S := by
    intro S d₀ r hr hSr hSm
    rw [← integral_sub hG_int.integrableOn (hGd_int d₀).integrableOn, ← Real.norm_eq_abs]
    refine norm_setIntegral_le_of_norm_le_const (C := (L : ℝ) * r) (measure_lt_top P S)
      fun ω hω ↦ ?_
    rw [Real.norm_eq_abs, ← Real.dist_eq]
    refine (h_lip.dist_le_mul (Z ω, YLim ω) (Z ω, d₀)).trans ?_
    have hpd : dist (Z ω, YLim ω) (Z ω, d₀) ≤ r := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact hSr ω hω
    exact mul_le_mul_of_nonneg_left hpd L.coe_nonneg
  have h_slice : ∀ (S : Set Ω) (d₀ : E'), MeasurableSet[mG] S →
      Tendsto (fun i ↦ ∫ ω in S, h (X i ω, d₀) ∂P) l (𝓝 (∫ ω in S, G_d d₀ ω ∂P)) := by
    intro S d₀ hSm
    let hd₀ : E →ᵇ ℝ :=
      { toFun := fun x ↦ h (x, d₀)
        continuous_toFun := h_cont.comp (continuous_id.prodMk continuous_const)
        map_bounded' := ⟨M, fun x₁ x₂ ↦ h_osc (x₁, d₀) (x₂, d₀)⟩ }
    have hintS : Integrable (S.indicator (fun _ ↦ (1 : ℝ))) P :=
      (integrable_const (1 : ℝ)).indicator (hm S hSm)
    have hst := hX_lim (S.indicator (fun _ ↦ (1 : ℝ))) hintS hd₀
    have hlhs : ∀ i, ∫ ω, S.indicator (fun _ ↦ (1 : ℝ)) ω * P[fun ω' ↦ hd₀ (X i ω') | mG] ω ∂P =
        ∫ ω in S, h (X i ω, d₀) ∂P := fun i ↦
      setIntegral_condExp_eq_setIntegral hm hSm
        (hd₀.continuous.measurable.comp_aemeasurable (hX_aem i)).aestronglyMeasurable
        (fun ω ↦ by dsimp only [hd₀]; rw [Real.norm_eq_abs]; exact h_bdd (X i ω, d₀))
    have hrhs : ∫ ω, S.indicator (fun _ ↦ (1 : ℝ)) ω * P[fun ω' ↦ hd₀ (Z ω') | mG] ω ∂P =
        ∫ ω in S, G_d d₀ ω ∂P :=
      setIntegral_condExp_eq_setIntegral hm hSm
        (hd₀.continuous.measurable.comp_aemeasurable hZ).aestronglyMeasurable
        (fun ω ↦ by dsimp only [hd₀]; rw [Real.norm_eq_abs]; exact h_bdd (Z ω, d₀))
    simpa only [hlhs, hrhs] using hst
  have ht_set := tendsto_setIntegral_prodMk_of_piecewise hm hX_aem hY hYL hY_prob hF h_lip
    h_bdd hG_int (ae_of_all _ fun ω ↦ h_bdd (Z ω, YLim ω)) hG_approx h_slice
  have hlhs_cond (i : ι) :
      ∫ p, h p ∂(@Measure.toProbabilityMeasure (E × E') _
        ((P[|F]).map (fun ω ↦ (X i ω, Y i ω))) inferInstance : Measure (E × E')) =
      (P.real F)⁻¹ * ∫ ω in F, h (X i ω, Y i ω) ∂P := by
    rw [Measure.coe_toProbabilityMeasure, integral_map
      (((hX_aem i).prodMk (hY i)).mono_ac cond_absolutelyContinuous) h_cont.aestronglyMeasurable]
    unfold ProbabilityTheory.cond
    rw [integral_smul_measure, ENNReal.toReal_inv, ← Measure.real_def, smul_eq_mul]
  have hrhs_cond :
      ∫ p, h p ∂(@Measure.toProbabilityMeasure (E × E') _
        ((P[|F]).map (fun ω ↦ (Z ω, YLim ω))) inferInstance : Measure (E × E')) =
      (P.real F)⁻¹ * ∫ ω in F, G_lim ω ∂P := by
    rw [Measure.coe_toProbabilityMeasure, integral_map
      ((hZ.prodMk hYL_amb.aemeasurable).mono_ac cond_absolutelyContinuous)
      h_cont.aestronglyMeasurable]
    unfold ProbabilityTheory.cond
    rw [integral_smul_measure, ENNReal.toReal_inv, ← Measure.real_def, smul_eq_mul]
  simp_rw [hlhs_cond, hrhs_cond]
  exact ht_set.const_mul (P.real F)⁻¹

/-- **Continuous joint random-variable stable Slutsky theorem**. -/
theorem TendstoStably.continuous_comp_prodMk_of_tendstoInMeasure
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [PseudoMetricSpace E'] [SecondCountableTopology E'] [MeasurableSpace E'] [BorelSpace E']
    [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F]
    {X : ι → Ω → E} {l : Filter ι} [l.IsCountablyGenerated] {Z : Ω → E}
    {Y : ι → Ω → E'} {YLim : Ω → E'}
    {mG : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {g : E × E' → F} (hg : Continuous g)
    (hX : TendstoStably X l Z mG P) (hY : ∀ i, AEMeasurable (Y i) P)
    (hYL : Measurable[mG] YLim)
    (hY_prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ P.real {ω | ε ≤ dist (Y i ω) (YLim ω)}) l (𝓝 0)) :
    TendstoStably (fun i ω ↦ g (X i ω, Y i ω)) l (fun ω ↦ g (Z ω, YLim ω)) mG P :=
  (hX.prodMk_of_tendstoInMeasure hY hYL hY_prob).continuous_comp hg

/-- **Real-multiplication random-variable stable Slutsky theorem**. -/
theorem TendstoStably.mul_of_tendstoInMeasure
    {X Y : ι → Ω → ℝ} {l : Filter ι} [l.IsCountablyGenerated] {Z YLim : Ω → ℝ}
    {mG : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : TendstoStably X l Z mG P) (hY : ∀ i, AEMeasurable (Y i) P)
    (hYL : Measurable[mG] YLim)
    (hY_prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ P.real {ω | ε ≤ |Y i ω - YLim ω|}) l (𝓝 0)) :
    TendstoStably (fun i ω ↦ X i ω * Y i ω) l (fun ω ↦ Z ω * YLim ω) mG P :=
  hX.continuous_comp_prodMk_of_tendstoInMeasure (g := fun p : ℝ × ℝ ↦ p.1 * p.2)
    (continuous_fst.mul continuous_snd) hY hYL
    fun ε hε ↦ by simpa only [Real.dist_eq] using hY_prob ε hε

/-- **Real-division random-variable stable Slutsky theorem** when `∀ᵐ ω ∂P, YLim ω ≠ 0`. -/
theorem TendstoStably.div_of_tendstoInMeasure
    {X Y : ι → Ω → ℝ} {l : Filter ι} [l.IsCountablyGenerated] {Z YLim : Ω → ℝ}
    {mG : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : TendstoStably X l Z mG P) (hY : ∀ i, AEMeasurable (Y i) P)
    (hYL : Measurable[mG] YLim) (hYL_nz : ∀ᵐ ω ∂P, YLim ω ≠ 0)
    (hY_prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ P.real {ω | ε ≤ |Y i ω - YLim ω|}) l (𝓝 0)) :
    TendstoStably (fun i ω ↦ X i ω / Y i ω) l (fun ω ↦ Z ω / YLim ω) mG P := by
  obtain ⟨hm, _, hZ, _⟩ := tendstoStably_iff.mp hX
  have hYL_amb : Measurable YLim := hYL.mono hm le_rfl
  have hprod := hX.prodMk_of_tendstoInMeasure hY hYL
    fun ε hε ↦ by simpa only [Real.dist_eq] using hY_prob ε hε
  have hcont : ∀ᵐ p ∂(P.map (fun ω ↦ (Z ω, YLim ω))),
      ContinuousAt (fun q : ℝ × ℝ ↦ q.1 / q.2) p := by
    have h_snd_nz : ∀ᵐ p ∂(P.map (fun ω ↦ (Z ω, YLim ω))), p.2 ≠ 0 := by
      rw [ae_iff]
      have heq : {p : ℝ × ℝ | ¬ p.2 ≠ 0} = Prod.snd ⁻¹' ({0} : Set ℝ) := by ext p; simp
      have hs : MeasurableSet (Prod.snd ⁻¹' ({0} : Set ℝ)) :=
        measurable_snd (α := ℝ) (measurableSet_singleton (0 : ℝ))
      rw [heq, Measure.map_apply_of_aemeasurable (hZ.prodMk hYL_amb.aemeasurable) hs]
      have hpre : (fun ω ↦ (Z ω, YLim ω)) ⁻¹' (Prod.snd ⁻¹' ({0} : Set ℝ)) =
          {ω | ¬ YLim ω ≠ 0} := by
        ext ω; simp
      rw [hpre]
      exact ae_iff.mp hYL_nz
    exact h_snd_nz.mono fun p hp ↦ continuousAt_fst.div continuousAt_snd hp
  exact hprod.continuous_comp_of_ae_continuousAt (measurable_fst.div measurable_snd) hcont

end StableSlutsky

end MeasureTheory

/-! ### 2. Gaussian Mixing Slutsky, Stable Cramér–Wold, and Matrix Whitening -/

namespace ProbabilityTheory

section GaussianStableSlutsky

/-- **Univariate Gaussian random-scale multiplication**: if `W i → Z` `mG`-mixing where
`HasLaw Z (gaussianReal 0 1) P'`, `D i → DLim` in `P`-probability with `DLim` `mG`-measurable, then
`D i ω * W i ω → ω ↦ gaussianReal 0 ⟨DLim ω ^ 2, sq_nonneg (DLim ω)⟩` `mG`-stably. -/
theorem mul_gaussianReal_stably {ι Ω Ω' : Type*} {W D : ι → Ω → ℝ} {l : Filter ι}
    [l.IsCountablyGenerated] {Z : Ω' → ℝ} {DLim : Ω → ℝ} {mG : MeasurableSpace Ω}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'}
    (hW : TendstoMixing W l Z mG P P') (hZ : HasLaw Z (gaussianReal 0 1) P')
    (hD : ∀ i, AEMeasurable (D i) P) (hDL : Measurable[mG] DLim)
    (hD_prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ P.real {ω | ε ≤ |D i ω - DLim ω|}) l (𝓝 0)) :
    TendstoStablyKernel (fun i ω ↦ D i ω * W i ω) l
      (fun ω ↦ gaussianReal 0 (NNReal.mk (DLim ω ^ 2) (sq_nonneg (DLim ω)))) mG P := by
  have hmul := (tendstoMixing_iff.mp hW).1.mul_of_tendstoInMeasure hD hDL hD_prob
  have hlim_eq : (fun ω ↦ (P'.map Z).map (fun x ↦ x * DLim ω)) =
      fun ω ↦ gaussianReal 0 (NNReal.mk (DLim ω ^ 2) (sq_nonneg (DLim ω))) := by
    ext ω s hs
    have hmap : (P'.map Z).map (fun x ↦ x * DLim ω) =
        (gaussianReal 0 1).map (fun x ↦ 0 + DLim ω * x) := by
      rw [hZ.map_eq]; congr 1; ext x; ring
    rw [hmap, TauCeti.Probability.gaussianReal_map_const_add_const_mul]
    simp only [zero_add, mul_zero, mul_one]
  have hcomm : (fun i ω ↦ D i ω * W i ω) = fun i ω ↦ W i ω * D i ω := by
    ext i ω; exact mul_comm _ _
  simpa only [hcomm, hlim_eq] using hmul

/-- **Univariate Gaussian random-scale standardization (mixing)**: if `X i → ω ↦ gaussianReal 0
⟨v ω, hv ω⟩` `mG`-stably (`v` `mG`-measurable), `D i → DLim` in `P`-probability with `DLim`
`mG`-measurable, `∀ᵐ ω ∂P, DLim ω ≠ 0`, and `∀ᵐ ω ∂P, v ω = DLim ω ^ 2`, then
`X i ω / D i ω → Z` (`HasLaw Z (gaussianReal 0 1) P'`) `mG`-mixing. -/
theorem div_gaussianReal_std_mixing {ι Ω Ω' : Type*} {X D : ι → Ω → ℝ} {l : Filter ι}
    [l.IsCountablyGenerated] {Z : Ω' → ℝ} {v : Ω → ℝ} {hv : ∀ ω, 0 ≤ v ω} {DLim : Ω → ℝ}
    {mG : MeasurableSpace Ω} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    (hX : TendstoStablyKernel X l (fun ω ↦ gaussianReal 0 (NNReal.mk (v ω) (hv ω))) mG P)
    (hD : ∀ i, AEMeasurable (D i) P) (hDL : Measurable[mG] DLim)
    (hDL_nz : ∀ᵐ ω ∂P, DLim ω ≠ 0) (hv_ae : ∀ᵐ ω ∂P, v ω = DLim ω ^ 2)
    (hD_prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ P.real {ω | ε ≤ |D i ω - DLim ω|}) l (𝓝 0))
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoMixing (fun i ω ↦ X i ω / D i ω) l Z mG P P' := by
  have hdiv := hX.div_of_tendstoInMeasure hD hDL hDL_nz hD_prob
  have hae : ∀ᵐ ω ∂P,
      (gaussianReal 0 (NNReal.mk (v ω) (hv ω))).map (fun x ↦ x / DLim ω) = P'.map Z := by
    filter_upwards [hDL_nz, hv_ae] with ω hnz hveq
    have hmap : (gaussianReal 0 (NNReal.mk (v ω) (hv ω))).map (fun x ↦ x / DLim ω) =
        (gaussianReal 0 (NNReal.mk (v ω) (hv ω))).map (fun x ↦ 0 + (DLim ω)⁻¹ * x) := by
      congr 1; ext x; ring
    rw [hmap, TauCeti.Probability.gaussianReal_map_const_add_const_mul, hZ.map_eq]
    simp only [zero_add, mul_zero]
    congr 1
    apply NNReal.coe_injective
    simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, hveq]
    field_simp [hnz]
  exact tendstoMixing_iff.mpr
    ⟨hdiv.congr_kernel_ae (fun _ ↦ inferInstance) (fun _ _ ↦ measurable_const) hae,
      hZ.aemeasurable⟩

end GaussianStableSlutsky

section StableCramerWold

variable {ι Ω E : Type*}

private lemma measurable_multivariateGaussian_pair {Ω ι' : Type*}
    [Fintype ι'] [DecidableEq ι'] [mG : MeasurableSpace Ω]
    {m : Ω → EuclideanSpace ℝ ι'} {S : Ω → Matrix ι' ι' ℝ}
    (hm_meas : Measurable[mG] m) (hS_meas : Measurable[mG] S)
    {s : Set (EuclideanSpace ℝ ι')} (hs : MeasurableSet s) :
    Measurable[mG] (fun ω ↦ multivariateGaussian (m ω) (S ω) s) :=
  (Measure.measurable_coe hs).comp (measurable_multivariateGaussian.comp (hm_meas.prodMk hS_meas))

/-- **Stable Cramér–Wold theorem**: on a finite-dimensional real inner product Borel space `E` along
a countably generated filter `l`, `X i → κ` `mG`-stably if and only if `mG ≤ m₀`, each `X i` is
`P`-a.e. measurable, `κ` is an `mG`-measurable Markov kernel, and for every `u : E`, the scalar
projections `ω ↦ ⟪X i ω, u⟫` converge `mG`-stably to `ω ↦ (κ ω).map (fun z ↦ ⟪z, u⟫)`. -/
theorem tendstoStablyKernel_iff_forall_inner
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [mE : MeasurableSpace E] [BorelSpace E]
    {X : ι → Ω → E} {l : Filter ι} [l.IsCountablyGenerated] {κ : Ω → Measure E}
    {mG : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] :
    TendstoStablyKernel X l κ mG P ↔
      mG ≤ m₀ ∧ (∀ i, AEMeasurable (X i) P) ∧ (∀ ω, IsProbabilityMeasure (κ ω)) ∧
        (∀ s : Set E, MeasurableSet s → Measurable[mG] (fun ω ↦ κ ω s)) ∧
        ∀ u : E, TendstoStablyKernel (fun i ω ↦ ⟪X i ω, u⟫) l
          (fun ω ↦ (κ ω).map (fun z : E ↦ ⟪z, u⟫)) mG P := by
  constructor
  · intro h
    obtain ⟨hm, hX, hκp, hκm, _⟩ := tendstoStablyKernel_iff.mp h
    refine ⟨hm, hX, hκp, hκm, fun u ↦ ?_⟩
    exact h.continuous_comp (g := fun z : E ↦ ⟪z, u⟫) (continuous_id.inner continuous_const)
  · rintro ⟨hm, hX, hκp, hκm, hinner⟩
    rw [tendstoStablyKernel_iff_forall_cond_charFun]
    refine ⟨hm, hX, hκp, hκm, fun F hF hFP u ↦ ?_⟩
    have hu := (tendstoStablyKernel_iff_forall_cond_charFun.mp (hinner u)).2.2.2.2 F hF hFP (1 : ℝ)
    let _ : IsProbabilityMeasure (P[|F]) := cond_isProbabilityMeasure hFP
    have hκ_amb : Measurable κ :=
      (@Measure.measurable_of_measurable_coe E Ω mE mG κ hκm).mono hm le_rfl
    have hproj_meas : Measurable (fun z : E ↦ ⟪z, u⟫) :=
      (continuous_id.inner continuous_const).measurable
    have h_lhs (i : ι) :
        charFun ((P[|F]).map (X i)) u = charFun ((P[|F]).map (fun ω ↦ ⟪X i ω, u⟫)) 1 := by
      have hmap : (P[|F]).map (fun ω ↦ ⟪X i ω, u⟫) = ((P[|F]).map (X i)).map (fun z ↦ ⟪z, u⟫) :=
        (AEMeasurable.map_map_of_aemeasurable hproj_meas.aemeasurable
          ((hX i).mono_ac cond_absolutelyContinuous)).symm
      rw [hmap, ← charFun_map_eq_charFun_map_inner_one (aemeasurable_id' : AEMeasurable id _) u,
        Measure.map_id']
    have h_rhs :
        charFun ((P[|F]).bind κ) u =
          charFun ((P[|F]).bind (fun ω ↦ (κ ω).map (fun z ↦ ⟪z, u⟫))) 1 := by
      have hmap : (P[|F]).bind (fun ω ↦ (κ ω).map (fun z ↦ ⟪z, u⟫)) =
          ((P[|F]).bind κ).map (fun z ↦ ⟪z, u⟫) :=
        (Measure.map_bind hκ_amb.aemeasurable hproj_meas.aemeasurable).symm
      rw [hmap, ← charFun_map_eq_charFun_map_inner_one (aemeasurable_id' : AEMeasurable id _) u,
        Measure.map_id']
    simpa only [h_lhs, h_rhs] using hu

/-- **Gaussian stable Cramér–Wold characterization**: on `EuclideanSpace ℝ ι'`, random vectors
`X i : Ω → EuclideanSpace ℝ ι'` converge `mG`-stably to `ω ↦ multivariateGaussian (m ω) (S ω)`
(with `m`, `S` `mG`-measurable and `∀ ω, (S ω).PosSemidef`) if and only if `mG ≤ m₀`, each `X i`
is `P`-a.e. measurable, and for every `u : EuclideanSpace ℝ ι'`,
`ω ↦ ⟪X i ω, u⟫` converges `mG`-stably to
`ω ↦ gaussianReal ⟪m ω, u⟫ ⟨u.ofLp ⬝ᵥ (S ω).mulVec u.ofLp, ...⟩`. -/
theorem tendstoStablyKernel_multivariateGaussian_iff
    {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    {X : ι → Ω → EuclideanSpace ℝ ι'} {l : Filter ι} [l.IsCountablyGenerated]
    {m : Ω → EuclideanSpace ℝ ι'} {S : Ω → Matrix ι' ι' ℝ}
    {mG : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hm_meas : Measurable[mG] m) (hS_meas : Measurable[mG] S) (hS_psd : ∀ ω, (S ω).PosSemidef) :
    TendstoStablyKernel X l (fun ω ↦ multivariateGaussian (m ω) (S ω)) mG P ↔
      mG ≤ m₀ ∧ (∀ i, AEMeasurable (X i) P) ∧
        ∀ u : EuclideanSpace ℝ ι',
          TendstoStablyKernel (fun i ω ↦ ⟪X i ω, u⟫) l
            (fun ω ↦ gaussianReal ⟪m ω, u⟫
              (NNReal.mk (u.ofLp ⬝ᵥ (S ω).mulVec u.ofLp)
                ((hS_psd ω).dotProduct_mulVec_nonneg u.ofLp)))
            mG P := by
  have hκm : ∀ s : Set (EuclideanSpace ℝ ι'), MeasurableSet s →
      Measurable[mG] (fun ω ↦ multivariateGaussian (m ω) (S ω) s) := fun s hs ↦
    @measurable_multivariateGaussian_pair Ω ι' _ _ mG m S hm_meas hS_meas s hs
  have hmap_proj (u : EuclideanSpace ℝ ι') (ω : Ω) :
      (multivariateGaussian (m ω) (S ω)).map (fun z : EuclideanSpace ℝ ι' ↦ ⟪z, u⟫) =
        gaussianReal ⟪m ω, u⟫
          (NNReal.mk (u.ofLp ⬝ᵥ (S ω).mulVec u.ofLp)
            ((hS_psd ω).dotProduct_mulVec_nonneg u.ofLp)) :=
    map_inner_right_multivariateGaussian (m ω) u (hS_psd ω)
  rw [tendstoStablyKernel_iff_forall_inner]
  refine ⟨fun ⟨hm, hX, _, _, hu⟩ ↦ ⟨hm, hX, fun u ↦ by simpa only [hmap_proj u] using hu u⟩,
    fun ⟨hm, hX, hu⟩ ↦ ⟨hm, hX, fun _ ↦ inferInstance, hκm,
      fun u ↦ by simpa only [hmap_proj u] using hu u⟩⟩

end StableCramerWold

section MatrixWhitening

open scoped Matrix.Norms.L2Operator

private lemma measurable_matrix_hmul {Ω α β γ : Type*} [Fintype β] [mG : MeasurableSpace Ω]
    {A : Ω → Matrix α β ℝ} {B : Ω → Matrix β γ ℝ}
    (hA : Measurable[mG] A) (hB : Measurable[mG] B) :
    Measurable[mG] (fun ω ↦ A ω * B ω) := by
  change Measurable[mG] (fun ω (r : α) (c : γ) ↦ ∑ k : β, A ω r k * B ω k c)
  refine Measurable.of_eval fun r ↦ Measurable.of_eval fun c ↦
    Finset.measurable_sum Finset.univ fun k _ ↦ ?_
  exact ((measurable_pi_apply k).comp ((measurable_pi_apply r).comp hA)).mul
    ((measurable_pi_apply c).comp ((measurable_pi_apply k).comp hB))

private lemma measurable_matrix_transpose {Ω α β : Type*} [mG : MeasurableSpace Ω]
    {A : Ω → Matrix α β ℝ} (hA : Measurable[mG] A) :
    Measurable[mG] (fun ω ↦ (A ω)ᵀ) :=
  Measurable.of_eval fun r ↦ Measurable.of_eval fun c ↦
    (measurable_pi_apply r).comp ((measurable_pi_apply c).comp hA)

private lemma measurable_matrix_inv_mul_prod {Ω κ' ι' : Type*}
    [Fintype κ'] [DecidableEq κ'] [Fintype ι'] [mG : MeasurableSpace Ω]
    {S : Ω → Matrix ι' ι' ℝ} {ALim : Ω → Matrix κ' ι' ℝ}
    (hS_meas : Measurable[mG] S) (hAL : Measurable[mG] ALim)
    {s : Set (EuclideanSpace ℝ κ')} (hs : MeasurableSet s) :
    Measurable[mG] (fun ω ↦ multivariateGaussian 0 (ALim ω * S ω * (ALim ω)ᵀ) s) :=
  (Measure.measurable_coe hs).comp (measurable_multivariateGaussian.comp (measurable_const.prodMk
    (measurable_matrix_hmul (measurable_matrix_hmul hAL hS_meas)
      (measurable_matrix_transpose hAL))))

/-- **Gaussian forward matrix stable Slutsky theorem**: if `W i → ω ↦ multivariateGaussian 0 (S ω)`
`mG`-stably along a countably generated filter `l` (`S` `mG`-measurable), `A i → ALim` entrywise
in `P`-probability with `ALim` `mG`-measurable, and `∀ᵐ ω ∂P, (S ω).PosSemidef`, then
`(A i ω).toEuclideanLin (W i ω) → ω ↦ multivariateGaussian 0 (ALim ω * S ω * (ALim ω)ᵀ)`
`mG`-stably. -/
theorem matrix_toEuclideanLin_multivariateGaussian_stably
    {ι κ' ι' Ω : Type*} [Fintype κ'] [DecidableEq κ'] [Fintype ι'] [DecidableEq ι']
    {W : ι → Ω → EuclideanSpace ℝ ι'} {l : Filter ι} [l.IsCountablyGenerated]
    {S : Ω → Matrix ι' ι' ℝ} {A : ι → Ω → Matrix κ' ι' ℝ} {ALim : Ω → Matrix κ' ι' ℝ}
    {mG : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hS_meas : Measurable[mG] S) (hS_psd : ∀ᵐ ω ∂P, (S ω).PosSemidef)
    (hW : TendstoStablyKernel W l (fun ω ↦ multivariateGaussian 0 (S ω)) mG P)
    (hA : ∀ i, AEMeasurable (A i) P) (hAL : Measurable[mG] ALim)
    (hA_prob : ∀ (r : κ') (c : ι') (ε : ℝ), 0 < ε →
      Tendsto (fun i ↦ P.real {ω | ε ≤ |A i ω r c - ALim ω r c|}) l (𝓝 0)) :
    TendstoStablyKernel (fun i ω ↦ (A i ω).toEuclideanLin (W i ω)) l
      (fun ω ↦ multivariateGaussian 0 (ALim ω * S ω * (ALim ω)ᵀ)) mG P := by
  have hfwd := hW.matrix_toEuclideanLin_of_tendstoInMeasure hA hAL hA_prob
  have hκ₂m : ∀ s : Set (EuclideanSpace ℝ κ'), MeasurableSet s →
      Measurable[mG] (fun ω ↦ multivariateGaussian 0 (ALim ω * S ω * (ALim ω)ᵀ) s) :=
    fun s hs ↦ @measurable_matrix_inv_mul_prod Ω κ' ι' _ _ _ mG S ALim hS_meas hAL s hs
  have hae : ∀ᵐ ω ∂P,
      (multivariateGaussian 0 (S ω)).map (fun x ↦ (ALim ω).toEuclideanLin x) =
        multivariateGaussian 0 (ALim ω * S ω * (ALim ω)ᵀ) := by
    filter_upwards [hS_psd] with ω hSω
    simpa only [add_zero, map_zero] using
      TauCeti.Probability.map_affine_multivariateGaussian (0 : EuclideanSpace ℝ ι') hSω
        (ALim ω) 0
  exact hfwd.congr_kernel_ae (fun _ ↦ inferInstance) hκ₂m hae

/-- **Convergence in probability of `CFC.sqrt` for Hermitian matrices with a.e. positive-definite
limit**: on a finite measure space `(Ω, P)`, if `M_seq n → M_lim` in `P`-measure, each `M_seq n`
is `P`-a.e. measurable and `P`-a.e. Hermitian, and `M_lim` is `P`-a.e. positive definite, then
`CFC.sqrt (M_seq n ω) → CFC.sqrt (M_lim ω)` in `P`-measure. -/
theorem tendstoInMeasure_cfc_sqrt_of_isHermitian
    {Ω ι' : Type*} [Fintype ι'] [DecidableEq ι'] [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {M_seq : ℕ → Ω → Matrix ι' ι' ℝ} {M_lim : Ω → Matrix ι' ι' ℝ}
    (hM_meas : ∀ n, AEMeasurable (M_seq n) P)
    (hM_herm : ∀ n, ∀ᵐ ω ∂P, (M_seq n ω).IsHermitian)
    (hML_pd : ∀ᵐ ω ∂P, (M_lim ω).PosDef)
    (hM_prob : TendstoInMeasure P M_seq atTop M_lim) :
    TendstoInMeasure P (fun n ω ↦ CFC.sqrt (M_seq n ω)) atTop (fun ω ↦ CFC.sqrt (M_lim ω)) := by
  have hsqrt_meas : Measurable (CFC.sqrt : Matrix ι' ι' ℝ → Matrix ι' ι' ℝ) := CFC.measurable_sqrt
  refine (exists_seq_tendstoInMeasure_atTop_iff
    (fun n ↦ (hsqrt_meas.comp_aemeasurable (hM_meas n)).aestronglyMeasurable)).mpr ?_
  intro ns hns
  obtain ⟨ns', hns', hae⟩ := (hM_prob.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ns', hns', ?_⟩
  have hherm_all : ∀ᵐ ω ∂P, ∀ k, (M_seq (ns (ns' k)) ω).IsHermitian :=
    ae_all_iff.mpr fun k ↦ hM_herm (ns (ns' k))
  filter_upwards [hae, hML_pd, hherm_all] with ω hω hpd hherm
  exact hpd.tendsto_cfc_sqrt_of_isHermitian hω (.of_forall hherm)

/-- **Multivariate Gaussian matrix square-root whitening (mixing, convergence in probability
form)**: if `W n → ω ↦ multivariateGaussian 0 ((M_inf ω)⁻¹)` `mG`-stably (`M_inf` `mG`-measurable
and a.e. positive definite), `M_seq n → M_inf` in `P`-probability (`P`-a.e. measurable and
`P`-a.e. Hermitian), and `HasLaw Z (multivariateGaussian 0 1) P'`, then
`(CFC.sqrt (M_seq n ω)).toEuclideanLin (W n ω) → Z` `mG`-mixing. -/
theorem cfc_sqrt_multivariateGaussian_mixing
    {Ω Ω' ι' : Type*} [Fintype ι'] [DecidableEq ι'] {mG : MeasurableSpace Ω}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : ℕ → Ω → EuclideanSpace ℝ ι'} {M_seq : ℕ → Ω → Matrix ι' ι' ℝ}
    {M_inf : Ω → Matrix ι' ι' ℝ} {Z : Ω' → EuclideanSpace ℝ ι'}
    (hM_inf_meas : Measurable[mG] M_inf) (hM_inf_pd : ∀ᵐ ω ∂P, (M_inf ω).PosDef)
    (hW : TendstoStablyKernel W atTop (fun ω ↦ multivariateGaussian 0 (M_inf ω)⁻¹) mG P)
    (hM_meas : ∀ n, AEMeasurable (M_seq n) P)
    (hM_herm : ∀ n, ∀ᵐ ω ∂P, (M_seq n ω).IsHermitian)
    (hM_prob : TendstoInMeasure P M_seq atTop M_inf)
    (hZ : HasLaw Z (multivariateGaussian 0 1) P') :
    TendstoMixing (fun n ω ↦ (CFC.sqrt (M_seq n ω)).toEuclideanLin (W n ω)) atTop Z mG P P' := by
  have hsqrt_meas : Measurable (CFC.sqrt : Matrix ι' ι' ℝ → Matrix ι' ι' ℝ) := CFC.measurable_sqrt
  have hinv_meas : Measurable (Inv.inv : Matrix ι' ι' ℝ → Matrix ι' ι' ℝ) :=
    TauCeti.measurable_matrix_inv
  have hS_meas : Measurable[mG] (fun ω ↦ (M_inf ω)⁻¹) := fun _ hs ↦
    hM_inf_meas (hinv_meas hs)
  have hS_psd : ∀ᵐ ω ∂P, ((M_inf ω)⁻¹).PosSemidef := hM_inf_pd.mono fun _ h ↦ h.inv.posSemidef
  have hA_meas : ∀ n, AEMeasurable (fun ω ↦ CFC.sqrt (M_seq n ω)) P := fun n ↦
    hsqrt_meas.comp_aemeasurable (hM_meas n)
  have hAL_meas : Measurable[mG] (fun ω ↦ CFC.sqrt (M_inf ω)) := fun _ hs ↦
    hM_inf_meas (hsqrt_meas hs)
  have hsqrt_prob := tendstoInMeasure_cfc_sqrt_of_isHermitian hM_meas hM_herm hM_inf_pd hM_prob
  have hA_entry : ∀ (r c : ι') (ε : ℝ), 0 < ε →
      Tendsto (fun n ↦ P.real {ω | ε ≤ |CFC.sqrt (M_seq n ω) r c - CFC.sqrt (M_inf ω) r c|})
        atTop (𝓝 0) := by
    intro r c ε hε
    have hrc : TendstoInMeasure P (fun n ω ↦ CFC.sqrt (M_seq n ω) r c) atTop
        (fun ω ↦ CFC.sqrt (M_inf ω) r c) := by
      refine (exists_seq_tendstoInMeasure_atTop_iff fun n ↦
        (Matrix.measurable_apply.comp_aemeasurable (hsqrt_meas.comp_aemeasurable
          (hM_meas n))).aestronglyMeasurable).mpr fun ns hns ↦ ?_
      obtain ⟨ns', hns', hae⟩ := (hsqrt_prob.comp hns.tendsto_atTop).exists_seq_tendsto_ae
      refine ⟨ns', hns', hae.mono fun ω hω ↦ ?_⟩
      exact (Continuous.matrix_elem continuous_id r c).continuousAt.tendsto.comp hω
    simpa only [Real.dist_eq] using (tendstoInMeasure_iff_measureReal_dist.mp hrc) ε hε
  have hst := matrix_toEuclideanLin_multivariateGaussian_stably hS_meas hS_psd hW hA_meas
    hAL_meas hA_entry
  have hae : ∀ᵐ ω ∂P,
      multivariateGaussian 0 (CFC.sqrt (M_inf ω) * (M_inf ω)⁻¹ * (CFC.sqrt (M_inf ω))ᵀ) =
        P'.map Z := by
    filter_upwards [hM_inf_pd] with ω hω
    have htr : (CFC.sqrt (M_inf ω))ᵀ = CFC.sqrt (M_inf ω) := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hω.posDef_cfc_sqrt.isHermitian.eq]
    rw [htr, Matrix.mul_assoc, hω.inv_mul_cfc_sqrt, hω.cfc_sqrt_mul_inv_cfc_sqrt, hZ.map_eq]
  exact tendstoMixing_iff.mpr
    ⟨hst.congr_kernel_ae (fun _ ↦ inferInstance) (fun _ _ ↦ measurable_const) hae,
      hZ.aemeasurable⟩

/-- **Multivariate Gaussian matrix square-root whitening (almost-sure convergence form)**. -/
theorem cfc_sqrt_multivariateGaussian_mixing_of_tendsto_ae
    {Ω Ω' ι' : Type*} [Fintype ι'] [DecidableEq ι'] {mG : MeasurableSpace Ω}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : ℕ → Ω → EuclideanSpace ℝ ι'} {M_seq : ℕ → Ω → Matrix ι' ι' ℝ}
    {M_inf : Ω → Matrix ι' ι' ℝ} {Z : Ω' → EuclideanSpace ℝ ι'}
    (hM_inf_meas : Measurable[mG] M_inf) (hM_inf_pd : ∀ᵐ ω ∂P, (M_inf ω).PosDef)
    (hW : TendstoStablyKernel W atTop (fun ω ↦ multivariateGaussian 0 (M_inf ω)⁻¹) mG P)
    (hM_meas : ∀ n, AEMeasurable (M_seq n) P)
    (hM_herm : ∀ n, ∀ᵐ ω ∂P, (M_seq n ω).IsHermitian)
    (hM_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ M_seq n ω) atTop (𝓝 (M_inf ω)))
    (hZ : HasLaw Z (multivariateGaussian 0 1) P') :
    TendstoMixing (fun n ω ↦ (CFC.sqrt (M_seq n ω)).toEuclideanLin (W n ω)) atTop Z mG P P' := by
  have hM_prob : TendstoInMeasure P M_seq atTop M_inf :=
    tendstoInMeasure_of_tendsto_ae (fun n ↦ (hM_meas n).aestronglyMeasurable) hM_ae
  exact cfc_sqrt_multivariateGaussian_mixing hM_inf_meas hM_inf_pd hW hM_meas hM_herm hM_prob hZ

end MatrixWhitening

/-! ### 3. Non-Vacuity Witness with Non-Constant Random Limit Kernel -/

section Witnesses

@[instance_reducible]
private def fstComapMeasurableSpace : MeasurableSpace (ℝ × ℝ) :=
  MeasurableSpace.comap Prod.fst inferInstance

private lemma witness_gaussianReal_measurable {Ω : Type*} [mG : MeasurableSpace Ω]
    {v : Ω → ℝ} (hv : Measurable[mG] v) (hv_nn : ∀ p, 0 ≤ v p)
    {s : Set ℝ} (hs : MeasurableSet s) :
    Measurable[mG] (fun p ↦ gaussianReal 0 (NNReal.mk (v p) (hv_nn p)) s) := by
  have h1 : Measurable[mG] (fun p ↦ ((0 : ℝ), NNReal.mk (v p) (hv_nn p))) :=
    measurable_const.prodMk hv.nnreal_mk
  have h2 : Measurable (fun q : ℝ × ℝ≥0 ↦ gaussianReal q.1 q.2 s) :=
    (Measure.measurable_coe hs).comp measurable_gaussianReal
  exact @Measurable.comp Ω (ℝ × ℝ≥0) ℝ≥0∞ mG _ _
    (fun q : ℝ × ℝ≥0 ↦ gaussianReal q.1 q.2 s)
    (fun p ↦ ((0 : ℝ), NNReal.mk (v p) (hv_nn p))) h2 h1

/-- **Non-vacuity witness for stable Slutsky**: on `ℝ × ℝ` equipped with `P = N(0, 1) ⊗ N(0, 1)`
and `mG = comap Prod.fst`, the non-constant random-variance kernel
`κ (x, _) = N(0, x ^ 2 + 1)` arises as a genuine `mG`-stable limit of
`X n (x, y) = √(x ^ 2 + 1) * y` and standardizes via
`ProbabilityTheory.div_gaussianReal_std_mixing` along `D n (x, _) = √(x ^ 2 + 1) + (n + 1)⁻¹`
to `N(0, 1)` `mG`-mixing, with `κ (0, 0) ≠ κ (1, 0)`. -/
theorem exists_tendstoStablyKernel_nonconst_witness :
    Nontrivial (ℝ × ℝ) ∧
      ∃ (P : ProbabilityMeasure (ℝ × ℝ)) (mG : MeasurableSpace (ℝ × ℝ))
        (X D : ℕ → (ℝ × ℝ) → ℝ) (κ : (ℝ × ℝ) → Measure ℝ),
        κ (0, 0) ≠ κ (1, 0) ∧
        TendstoStablyKernel X atTop κ mG (m₀ := Prod.instMeasurableSpace)
          (@ProbabilityMeasure.toMeasure (ℝ × ℝ) Prod.instMeasurableSpace P) ∧
        @TendstoMixing ℕ (ℝ × ℝ) ℝ ℝ _ _ (fun n p ↦ X n p / D n p) atTop (id : ℝ → ℝ) mG
          Prod.instMeasurableSpace Real.measurableSpace
          (@ProbabilityMeasure.toMeasure (ℝ × ℝ) Prod.instMeasurableSpace P)
          (gaussianReal 0 1) := by
  let P_meas : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
  let P : ProbabilityMeasure (ℝ × ℝ) := ⟨P_meas, inferInstance⟩
  have hm : fstComapMeasurableSpace ≤ Prod.instMeasurableSpace :=
    measurable_fst.comap_le
  let v : (ℝ × ℝ) → ℝ := fun p ↦ p.1 ^ 2 + 1
  have hv_nn : ∀ p, 0 ≤ v p := fun p ↦ by positivity
  let DLim : (ℝ × ℝ) → ℝ := fun p ↦ √(v p)
  let X : ℕ → (ℝ × ℝ) → ℝ := fun _ p ↦ DLim p * p.2
  let D : ℕ → (ℝ × ℝ) → ℝ := fun n p ↦ DLim p + 1 / ((n : ℝ) + 1)
  let κ : (ℝ × ℝ) → Measure ℝ := fun p ↦ gaussianReal 0 (NNReal.mk (v p) (hv_nn p))
  have hDL_mG : Measurable[fstComapMeasurableSpace] DLim := by
    have hcont : Continuous (fun x : ℝ ↦ √(x ^ 2 + 1)) := by fun_prop
    exact hcont.measurable.comp (@comap_measurable (ℝ × ℝ) ℝ Real.measurableSpace Prod.fst)
  have hv_mG : Measurable[fstComapMeasurableSpace] v := by
    have hcont : Continuous (fun x : ℝ ↦ x ^ 2 + 1) := by fun_prop
    exact hcont.measurable.comp (@comap_measurable (ℝ × ℝ) ℝ Real.measurableSpace Prod.fst)
  have hκ_mG : ∀ s : Set ℝ, MeasurableSet s →
      Measurable[fstComapMeasurableSpace] (fun p ↦ κ p s) := fun s hs ↦
    @witness_gaussianReal_measurable (ℝ × ℝ) fstComapMeasurableSpace v hv_mG hv_nn s hs
  have hW_mix : TendstoMixing (fun (_ : ℕ) (p : ℝ × ℝ) ↦ p.2) atTop (id : ℝ → ℝ)
      fstComapMeasurableSpace P_meas (gaussianReal 0 1) := by
    have hm_snd : AEMeasurable (Prod.snd : ℝ × ℝ → ℝ) P_meas := measurable_snd.aemeasurable
    refine tendstoMixing_iff.mpr ⟨tendstoStablyKernel_iff.mpr
      ⟨hm, fun _ ↦ hm_snd, fun _ ↦ inferInstance,
        fun _ _ ↦ @measurable_const ℝ≥0∞ (ℝ × ℝ) _ fstComapMeasurableSpace _,
        fun f hf h ↦ ?_⟩, aemeasurable_id⟩
    have hce_snd : P_meas[fun p : ℝ × ℝ ↦ h p.2 | fstComapMeasurableSpace] =ᵐ[P_meas]
        fun _ ↦ ∫ x, h x ∂gaussianReal 0 1 := by
      refine (ae_eq_condExp_of_forall_setIntegral_eq hm
        (Integrable.of_bound (h.continuous.measurable.comp measurable_snd).aestronglyMeasurable
          ‖h‖ (ae_of_all _ fun p ↦ h.norm_coe_le_norm p.2))
        (fun s _ _ ↦ (integrable_const _).integrableOn) (fun s hs _ ↦ ?_)
        aestronglyMeasurable_const).symm
      rcases hs with ⟨t, ht, rfl⟩
      have h_lhs : ∫ p in (Prod.fst ⁻¹' t), h p.2 ∂P_meas =
          (gaussianReal 0 1).real t * ∫ x, h x ∂gaussianReal 0 1 := by
        have hpre : Prod.fst ⁻¹' t = t ×ˢ (Set.univ : Set ℝ) := by ext; simp
        dsimp only [P_meas]
        have h_int : Integrable (fun p : ℝ × ℝ ↦ h p.2)
            (((gaussianReal 0 1).restrict t).prod (gaussianReal 0 1)) :=
          Integrable.of_bound (h.continuous.measurable.comp measurable_snd).aestronglyMeasurable
            ‖h‖ (ae_of_all _ fun p ↦ h.norm_coe_le_norm p.2)
        rw [hpre, ← Measure.restrict_prod_eq_prod_univ, integral_prod _ h_int]
        dsimp only
        rw [integral_const, smul_eq_mul, Measure.real_def,
          Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
        rfl
      have h_rhs : ∫ _ in (Prod.fst ⁻¹' t), (∫ x, h x ∂gaussianReal 0 1) ∂P_meas =
          (gaussianReal 0 1).real t * ∫ x, h x ∂gaussianReal 0 1 := by
        rw [setIntegral_const, smul_eq_mul]
        have hm_eq : P_meas.real (Prod.fst ⁻¹' t) = (gaussianReal 0 1).real t := by
          have hpre : Prod.fst ⁻¹' t = t ×ˢ (Set.univ : Set ℝ) := by ext; simp
          dsimp only [P_meas]
          rw [hpre, Measure.real_def, Measure.prod_prod, measure_univ, mul_one]; rfl
        rw [hm_eq]
      exact (h_lhs.trans h_rhs.symm).symm
    have hlim_eq : ∫ p, f p * P_meas[fun p' ↦ h p'.2 | fstComapMeasurableSpace] p ∂P_meas =
        ∫ p, f p * ∫ x, h x ∂((gaussianReal 0 1).map id) ∂P_meas := by
      refine integral_congr_ae (hce_snd.mono fun p hp ↦ ?_)
      simp [hp, Measure.map_id]
    rw [hlim_eq]
    exact tendsto_const_nhds
  have hDL_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun (_ : ℕ) ↦ P_meas.real {p | ε ≤ |DLim p - DLim p|}) atTop (𝓝 0) := by
    intro ε hε
    refine tendsto_const_nhds.congr fun _ ↦ ?_
    rw [show {p : ℝ × ℝ | ε ≤ |DLim p - DLim p|} = ∅ by ext; simp [not_le_of_gt hε],
      measureReal_empty]
  have hX_st : TendstoStablyKernel X atTop κ fstComapMeasurableSpace P_meas := by
    have hmul := mul_gaussianReal_stably hW_mix HasLaw.id
      (fun _ ↦ (hDL_mG.mono hm le_rfl).aemeasurable) hDL_mG hDL_prob
    have hae_k : ∀ᵐ p ∂P_meas,
        gaussianReal 0 (NNReal.mk (DLim p ^ 2) (sq_nonneg (DLim p))) = κ p :=
      ae_of_all _ fun p ↦ by
        congr 1; apply NNReal.coe_injective
        simp only [NNReal.coe_mk, DLim, Real.sq_sqrt (hv_nn p)]
    exact hmul.congr_kernel_ae (fun _ ↦ inferInstance) hκ_mG hae_k
  have hD_meas : ∀ n, AEMeasurable (D n) P_meas := fun n ↦
    ((hDL_mG.mono hm le_rfl).add_const _).aemeasurable
  have hD_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P_meas.real {p | ε ≤ |D n p - DLim p|}) atTop (𝓝 0) := by
    intro ε hε
    have ht : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    refine tendsto_const_nhds.congr' ((ht.eventually (gt_mem_nhds hε)).mono fun n hn ↦ ?_)
    have hemp : {p : ℝ × ℝ | ε ≤ |D n p - DLim p|} = ∅ := by
      ext p; simp only [D, add_sub_cancel_left, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false, not_le]
      rwa [abs_of_pos (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))]
    dsimp only; rw [hemp, measureReal_empty]
  have h_mix := div_gaussianReal_std_mixing hX_st hD_meas hDL_mG
    (ae_of_all _ fun p ↦ (Real.sqrt_pos.mpr (by dsimp [v]; positivity)).ne')
    (ae_of_all _ fun p ↦ (Real.sq_sqrt (hv_nn p)).symm) hD_prob HasLaw.id
  have hκ_ne : κ (0, 0) ≠ κ (1, 0) := by
    intro heq
    have hcf := congrArg (fun μ ↦ (charFun μ (1 : ℝ)).re) heq
    simp only [κ, charFun_gaussianReal, NNReal.coe_mk] at hcf
    norm_num [v, Complex.exp_re] at hcf
  exact ⟨inferInstance, P, fstComapMeasurableSpace, X, D, κ, hκ_ne, hX_st, h_mix⟩

end Witnesses

end ProbabilityTheory
