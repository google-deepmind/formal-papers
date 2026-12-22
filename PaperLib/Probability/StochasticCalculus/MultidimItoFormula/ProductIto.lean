module

public import PaperLib.Probability.StochasticCalculus.MultiItoExpectation
public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.OneDimIto

import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary

/-!
# Multidimensional Product Itô Calculus, Separable Product Formula, and Expectation Identities

This module develops multidimensional pathwise Itô calculus and expectation increment identities on
raw filtrations `ℱ` (without right-continuity or null-completion hypotheses) for a finite family
`ι` (`[Fintype ι]`) of independent filtered Brownian motions
`hB : ProbabilityTheory.IsFilteredIndepPreBrownian ℱ B P` with `P`-a.s. continuous paths:

1. **Cross-orthogonality and algebraic helpers for `multiLocalItoIntegral`**:
   `isCrossOrthogonalBrownian`, `multiLocalItoIntegral_add_indist`,
   `multiLocalItoIntegral_sub_indist`, `multiLocalItoIntegral_congr_indist`, and
   `multiLocalItoIntegral_eq_indepMultiIto_on_Iic`.
2. **Pathwise square and product rules for multi-Brownian semimartingales**:
   `ito_sq_multiLocal` (via dyadic Riemann–Itô convergence and quadratic-variation limits in
   `P`-measure) and `ito_mul_multiLocal` (by polarization from `ito_sq_multiLocal`).
3. **Finite separable product `C²` Itô formula**:
   `ito_finsetProd_comp_contDiff` for `∏ i ∈ s, g i (X i t)` driven by independent coordinate
   Brownian semimartingales, proved by `Finset.induction_on` from `ito_formula_contDiff_predictable`
   and `ito_mul_multiLocal`.
4. **Expectation increment identities**:
   `integral_multiLocal_sub_eq`, `integral_multiLocal_sub_zero_eq`,
   `integral_multiLocal_sub_eq_intervalIntegral`, `integral_finsetProd_comp_contDiff_sub_eq`,
   `integral_sum_sq_sub_eq`, and `integral_sum_sq_sq_sub_eq`.

## Main declarations

* `ProbabilityTheory.IsFilteredIndepPreBrownian.isCrossOrthogonalBrownian`
* `ProbabilityTheory.IsFilteredIndepPreBrownian.multiLocalItoIntegral_add_indist`,
  `ProbabilityTheory.IsFilteredIndepPreBrownian.multiLocalItoIntegral_sub_indist`,
  `ProbabilityTheory.IsFilteredIndepPreBrownian.multiLocalItoIntegral_congr_indist`,
  `ProbabilityTheory.IsFilteredIndepPreBrownian.multiLocalItoIntegral_eq_indepMultiIto_on_Iic`
* `ProbabilityTheory.IsFilteredIndepPreBrownian.ito_sq_multiLocal`,
  `ProbabilityTheory.IsFilteredIndepPreBrownian.ito_mul_multiLocal`
* `ProbabilityTheory.IsFilteredIndepPreBrownian.ito_finsetProd_comp_contDiff`
* `ProbabilityTheory.IsFilteredIndepPreBrownian.integral_multiLocal_sub_eq`,
  `ProbabilityTheory.IsFilteredIndepPreBrownian.integral_multiLocal_sub_zero_eq`,
  `ProbabilityTheory.IsFilteredIndepPreBrownian.integral_multiLocal_sub_eq_intervalIntegral`,
  `ProbabilityTheory.IsFilteredIndepPreBrownian.integral_finsetProd_comp_contDiff_sub_eq`,
  `ProbabilityTheory.IsFilteredIndepPreBrownian.integral_sum_sq_sub_eq`,
  `ProbabilityTheory.IsFilteredIndepPreBrownian.integral_sum_sq_sq_sub_eq`

## References

* Giacomo Borghi, Hui Huang, Jinniao Qiu, *A particle consensus approach to solving
  nonconvex-nonconcave min-max problems*, arXiv:2407.17373 (2024) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory.IsFilteredIndepPreBrownian

/-! ### Section 1: Cross-orthogonality and algebraic helpers for `multiLocalItoIntegral` -/

section CrossOrthAndLinearity

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}

/-- Independent filtered Brownian motions with `P`-almost surely continuous sample paths satisfy
`ProbabilityTheory.IsCrossOrthogonalBrownian`. -/
theorem isCrossOrthogonalBrownian (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω)) :
    IsCrossOrthogonalBrownian ℱ B P (fun i ↦ hB.coord_isFilteredPreBrownianReal i) :=
  isCrossOrthogonalBrownian_iff.mpr fun i j hij _ _ hH₁ hH₂ t ↦
    hB.integral_itoIntegral_mul_of_ne hij (hc i) (hc j) hH₁ hH₂ t

variable [Fintype ι]

/-- Additivity of `multiLocalItoIntegral` up to `P`-indistinguishability. -/
theorem multiLocalItoIntegral_add_indist (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {H K : ι → ℝ≥0 → Ω → ℝ}
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i))
    (hK : ∀ i, LocallyBrownianIntegrable ℱ P (K i)) :
    multiLocalItoIntegral hB (fun i s ω ↦ H i s ω + K i s ω) ≡ᵐ[P]
      fun t ω ↦ multiLocalItoIntegral hB H t ω + multiLocalItoIntegral hB K t ω := by
  filter_upwards [ae_all_iff.mpr fun i ↦
    (hB.coord_isFilteredPreBrownianReal i).localItoIntegral_add_indist (hc i) (hH i) (hK i)]
    with ω hω t
  simp only [multiLocalItoIntegral_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ hω i t

/-- Subtraction linearity of `multiLocalItoIntegral` up to `P`-indistinguishability. -/
theorem multiLocalItoIntegral_sub_indist (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {H K : ι → ℝ≥0 → Ω → ℝ}
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i))
    (hK : ∀ i, LocallyBrownianIntegrable ℱ P (K i)) :
    multiLocalItoIntegral hB (fun i s ω ↦ H i s ω - K i s ω) ≡ᵐ[P]
      fun t ω ↦ multiLocalItoIntegral hB H t ω - multiLocalItoIntegral hB K t ω := by
  filter_upwards [ae_all_iff.mpr fun i ↦
    (hB.coord_isFilteredPreBrownianReal i).localItoIntegral_sub_indist (hc i) (hH i) (hK i)]
    with ω hω t
  simp only [multiLocalItoIntegral_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ hω i t

/-- Coordinatewise `a.e.` congruence of `multiLocalItoIntegral` up to `P`-indistinguishability. -/
theorem multiLocalItoIntegral_congr_indist (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {H K : ι → ℝ≥0 → Ω → ℝ}
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i))
    (hK : ∀ i, IsStronglyPredictable ℱ (K i))
    (heq : ∀ i, ∀ T : ℝ≥0, ∀ᵐ ω ∂P, ∀ᵐ s ∂(nnvolume.restrict (Ioc 0 T)), H i s ω = K i s ω) :
    multiLocalItoIntegral hB H ≡ᵐ[P] multiLocalItoIntegral hB K := by
  filter_upwards [ae_all_iff.mpr fun i ↦
    (hB.coord_isFilteredPreBrownianReal i).localItoIntegral_congr_indist
      (hc i) (hH i) (hK i) (heq i)] with ω hω t
  simp only [multiLocalItoIntegral_apply]
  exact Finset.sum_congr rfl fun i _ ↦ hω i t

end CrossOrthAndLinearity

/-! ### Section 2: Pathwise square and product rules for multi-Brownian semimartingales -/

section SquareAndProductRule

private lemma nnvolume_restrict_Iic_eq_Ioc (t : ℝ≥0) :
    nnvolume.restrict (Iic t) = nnvolume.restrict (Ioc 0 t) := by
  rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl

private lemma integral_Iic_eq_Ioc {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    ∫ s in Iic t, f s ∂nnvolume = ∫ s in Ioc 0 t, f s ∂nnvolume := by
  rw [nnvolume_restrict_Iic_eq_Ioc]

private lemma integrableOn_Iic_iff_Ioc {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    IntegrableOn f (Iic t) nnvolume ↔ IntegrableOn f (Ioc 0 t) nnvolume := by
  simp only [IntegrableOn, nnvolume_restrict_Iic_eq_Ioc]

private lemma timeMeasure_eq_nnvolume_restrict (t : ℝ≥0) :
    timeMeasure t = nnvolume.restrict (Ioc 0 t) := by
  rw [timeMeasure_def, ← nnvolume_def]

private lemma integrableOn_mul_continuousOn_Iic {g h : ℝ≥0 → ℝ} {t : ℝ≥0}
    (hg : ContinuousOn g (Icc 0 t)) (hh : IntegrableOn h (Iic t) nnvolume) :
    IntegrableOn (fun s ↦ g s * h s) (Iic t) nnvolume := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine (hh.norm.const_mul C).mono'
    (((hg.mono fun _ hs ↦ ⟨zero_le, hs⟩).aestronglyMeasurable measurableSet_Iic).mul
      hh.aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_Iic).mono fun s hs ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right
        (by simpa [Real.norm_eq_abs] using hC s ⟨zero_le, hs⟩) (abs_nonneg _))

private lemma exists_joint_localizing_finset {ι Ω : Type*} [Finite ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {σ : ι → ℝ≥0 → Ω → ℝ}
    (hσ : ∀ i, LocallyBrownianIntegrable ℱ P (σ i)) :
    ∃ ν : ℕ → Ω → WithTop ℝ≥0, (∀ R, IsStoppingTime ℱ (ν R)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun R ↦ ν R ω) atTop (𝓝 ⊤)) ∧
      ∀ R i, BrownianIntegrable ℱ P
        (fun s ω ↦ if (s : WithTop ℝ≥0) ≤ ν R ω then σ i s ω else 0) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  choose τ hτ_loc _ _ hτ_bi using fun i ↦ (hσ i).exists_isLocalizingSequence_brownianIntegrable
  let ν : ℕ → Ω → WithTop ℝ≥0 := fun R ω ↦ Finset.univ.inf (fun i ↦ τ i R ω)
  have hlt_iff {R : ℕ} {ω : Ω} {a : WithTop ℝ≥0} :
      a < ν R ω ↔ a < ⊤ ∧ ∀ i : ι, a < τ i R ω := by
    by_cases ha : a = ⊤
    · subst ha; simp [not_top_lt]
    · simp only [ha, lt_top_iff_ne_top, ne_eq, not_false_eq_true, true_and]
      refine ⟨fun h i ↦ h.trans_le (Finset.inf_le (Finset.mem_univ i)), fun h ↦ ?_⟩
      by_cases hne : (Finset.univ : Finset ι).Nonempty
      · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ (fun i ↦ τ i R ω) hne
        have hinf : ν R ω = τ i₀ R ω := le_antisymm (Finset.inf_le (Finset.mem_univ i₀))
          (Finset.le_inf fun i _ ↦ hi₀ i (Finset.mem_univ i))
        exact hinf.symm ▸ h i₀
      · dsimp only [ν]; rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.inf_empty]
        exact lt_top_iff_ne_top.mpr ha
  have hν_stop (R : ℕ) : IsStoppingTime ℱ (ν R) := fun t ↦ by
    have heq : {ω | ν R ω ≤ (t : WithTop ℝ≥0)} = ⋃ i : ι, {ω | τ i R ω ≤ (t : WithTop ℝ≥0)} := by
      ext ω; simp only [mem_ofPred_eq, mem_iUnion]
      refine ⟨fun h ↦ by_contra fun hno ↦ ?_,
        fun ⟨i, hi⟩ ↦ (Finset.inf_le (Finset.mem_univ i)).trans hi⟩
      push Not at hno; exact (hlt_iff.mpr ⟨WithTop.coe_lt_top t, hno⟩).not_ge h
    rw [heq]; exact MeasurableSet.iUnion fun i ↦ (hτ_loc i).isStoppingTime R t
  refine ⟨ν, hν_stop, ?_, fun R i ↦ ?_⟩
  · filter_upwards [ae_all_iff.mpr fun i ↦ (hτ_loc i).tendsto_top] with ω hω
    refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun _ h ↦ absurd h not_top_lt⟩
    filter_upwards [Filter.eventually_all.mpr fun i ↦ (tendsto_order.mp (hω i)).1 a ha] with R hR
    exact hlt_iff.mpr ⟨ha, hR⟩
  · rw [show (fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ ν R ω then σ i s ω else 0) =
        fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ ν R ω then
          (if (s : WithTop ℝ≥0) ≤ τ i R ω then σ i s ω else 0) else 0 by
      ext s ω; by_cases h : (s : WithTop ℝ≥0) ≤ ν R ω
      · rw [ite_eq_left h, ite_eq_left h,
          ite_eq_left (h.trans (Finset.inf_le (f := fun j ↦ τ j R ω) (Finset.mem_univ i)))]
      · rw [ite_eq_right h, ite_eq_right h]]
    exact (hτ_bi i R).ite_le (hν_stop R)

private lemma ae_continuousOn_multiLocal_rhs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M d : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω))
    (hd : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ d s ω) (Iic T) nnvolume) :
    ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ M t ω + ∫ s in Iic t, d s ω ∂nnvolume) (Icc 0 T) := by
  filter_upwards [hMc, hd] with ω hcM hdω
  have h := (continuousOn_and_boundedVariationOn_integral_Ioc
    ((integrableOn_Iic_iff_Ioc T).mp hdω)).1
  exact hcM.continuousOn.add (h.congr fun t ht ↦ by
    dsimp only; rw [min_eq_left ht.2, integral_Iic_eq_Ioc])

private lemma ito_sq_multiLocal_fixed_time {ι Ω : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {Z b : ℝ≥0 → Ω → ℝ} {σ : ι → ℝ≥0 → Ω → ℝ} (t : ℝ≥0)
    (hZ_pred : IsStronglyPredictable ℱ Z) (hZ_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ Z s ω))
    (hσ : ∀ i, LocallyBrownianIntegrable ℱ P (σ i))
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic t) nnvolume)
    (hZ : ∀ᵐ ω ∂P, ∀ s ≤ t,
      Z s ω = Z 0 ω + multiLocalItoIntegral hB σ s ω + ∫ u in Iic s, b u ω ∂nnvolume) :
    (fun ω ↦ Z t ω ^ 2 - Z 0 ω ^ 2) =ᵐ[P] fun ω ↦
      multiLocalItoIntegral hB (fun i s ω' ↦ 2 * Z s ω' * σ i s ω') t ω +
      ∫ s in Iic t, (2 * Z s ω * b s ω + ∑ i : ι, (σ i s ω) ^ 2) ∂nnvolume := by
  classical
  have := hB.isProbabilityMeasure
  have hZ_ad : Adapted ℱ Z := fun s ↦ (hZ_pred.stronglyAdapted s).measurable
  have hZσ_loc (i : ι) : LocallyBrownianIntegrable ℱ P (fun s ω ↦ Z s ω * σ i s ω) :=
    (hσ i).mul_continuous_predictable hZ_pred hZ_cont
  have hS_raw := hB.tendstoInMeasure_dyadic_riemannIto_multiLocal hc hZ_ad hZ_cont hZ_ad hσ hb hZ
  have hpred_eq :
      multiLocalItoIntegral hB (fun i s ω' ↦ predictableLeftSample Z s ω' * σ i s ω') ≡ᵐ[P]
        multiLocalItoIntegral hB (fun i s ω' ↦ Z s ω' * σ i s ω') :=
    hB.multiLocalItoIntegral_congr_indist hc
      (fun i ↦ (hσ i).mul_continuous_predictable
        (isStronglyPredictable_predictableLeftSample hZ_pred.stronglyAdapted)
        (hZ_cont.mono fun _ hcZ ↦ hcZ.congr fun s ↦
          (predictableLeftSample_eq_of_continuous hcZ s).symm))
      (fun i ↦ (hZσ_loc i).isStronglyPredictable)
      (fun i _ ↦ hZ_cont.mono fun _ hcZ ↦ .of_forall fun s ↦ by
        rw [predictableLeftSample_eq_of_continuous hcZ s])
  have hS : TendstoInMeasure P
      (fun m ω ↦ leftItoSum (fun s ↦ Z s ω) (fun s ↦ Z s ω) (uniformNNRealGrid t m)) atTop
      (fun ω ↦ multiLocalItoIntegral hB (fun i s ω' ↦ Z s ω' * σ i s ω') t ω +
        ∫ s in Iic t, Z s ω * b s ω ∂nnvolume) :=
    (hS_raw.congr_right ((hpred_eq.ae_eq_eval t).mono fun ω hω ↦
      congrArg (· + ∫ s in Iic t, Z s ω * b s ω ∂nnvolume) hω)).congr_left fun m ↦
        .of_forall fun ω ↦ by
          dsimp only
          rw [leftItoSum_def, ← Fin.sum_univ_eq_sum_range]
          exact Finset.sum_congr rfl fun k _ ↦ by
            simp only [uniformNNRealGrid_apply, Fin.val_castSucc, Fin.val_succ]
  have h2_eq : multiLocalItoIntegral hB (fun i s ω' ↦ 2 * Z s ω' * σ i s ω') ≡ᵐ[P]
      fun s ω ↦ 2 * multiLocalItoIntegral hB (fun i u ω' ↦ Z u ω' * σ i u ω') s ω := by
    have heq : (fun i s ω' ↦ 2 * Z s ω' * σ i s ω') = fun i s ω' ↦ 2 * (Z s ω' * σ i s ω') := by
      ext i s ω'; ring
    rw [heq]; exact hB.multiLocalItoIntegral_const_mul_indist hc 2 hZσ_loc
  obtain ⟨ν, hν_stop, hν_top, hν_bi⟩ := exists_joint_localizing_finset hσ
  have hπ (m : ℕ) := isGridPartition_uniformNNRealGrid t m
  have hmesh : Tendsto (fun m ↦ (partitionMesh (uniformNNRealGrid t m) : ℝ)) atTop (𝓝 0) := by
    simpa only [NNReal.coe_zero] using
      NNReal.tendsto_coe.mpr (tendsto_partitionMesh_uniformNNRealGrid t)
  have hon_R (R : ℕ) : ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < ν R ω →
      Z t ω ^ 2 - Z 0 ω ^ 2 =
        multiLocalItoIntegral hB (fun i s ω' ↦ 2 * Z s ω' * σ i s ω') t ω +
        ∫ s in Iic t, (2 * Z s ω * b s ω + ∑ i : ι, (σ i s ω) ^ 2) ∂nnvolume := by
    let σR : ι → ℝ≥0 → Ω → ℝ := fun i s ω ↦ if (s : WithTop ℝ≥0) ≤ ν R ω then σ i s ω else 0
    have hQV := hB.tendstoInMeasure_covariationSum_indepMultiIto hc (hν_bi R) hπ hmesh
    obtain ⟨φ, hφ, hQV_ae⟩ := hQV.exists_seq_tendsto_ae
    obtain ⟨ψ, hψ, hS_ae⟩ := (hS.comp hφ.tendsto_atTop).exists_seq_tendsto_ae
    filter_upwards [hZ_cont, hb, hZ, ae_all_iff.mpr fun i ↦ (hσ i).ae_integrableOn_sq,
      hQV_ae, hS_ae, h2_eq.ae_eq_eval t,
      hB.stoppedProcess_multiLocalItoIntegral_indist hc hσ (hν_stop R),
      hB.multiLocalItoIntegral_eq_indepMultiIto_indist hc (hν_bi R)]
      with ω hcZ hbω hZω hσsq hQVω hSω h2ω hstop hloc htν
    have hQV_sub : Tendsto (fun k ↦ covariationSum (fun s ↦ indepMultiIto hB σR s ω)
        (fun s ↦ indepMultiIto hB σR s ω) (uniformNNRealGrid t (φ (ψ k))))
        atTop (𝓝 (multiItoQuadVar σR t ω)) := hQVω.comp hψ.tendsto_atTop
    have hAbv := continuousOn_and_bv_real_integral (Z 0 ω) ((integrableOn_Iic_iff_Ioc t).mp hbω)
    let M_real (r : ℝ) : ℝ := indepMultiIto hB σR r.toNNReal ω
    let A_real (r : ℝ) : ℝ := Z 0 ω + ∫ u in Ioc 0 (min r.toNNReal t), b u ω ∂nnvolume
    let τ_real (k : ℕ) (j : Fin (2 ^ (φ (ψ k)) + 1)) : ℝ :=
      (uniformNNRealGrid t (φ (ψ k)) j : ℝ)
    have hτ_mono (k : ℕ) : Monotone (τ_real k) := fun _ _ hij ↦
      NNReal.coe_le_coe.mpr ((hπ (φ (ψ k))).monotone hij)
    have hτ_zero (k : ℕ) : τ_real k 0 = 0 := by simp [τ_real]
    have hτ_last (k : ℕ) : τ_real k (Fin.last _) = (t : ℝ) := by simp [τ_real]
    have hτ_mesh (k : ℕ) (j : Fin (2 ^ (φ (ψ k)))) :
        τ_real k j.succ - τ_real k j.castSucc ≤
          (partitionMesh (uniformNNRealGrid t (φ (ψ k))) : ℝ) :=
      coe_sub_coe_le_partitionMesh (hπ (φ (ψ k))).monotone j
    have hδ_lim : Tendsto (fun k ↦ (partitionMesh (uniformNNRealGrid t (φ (ψ k))) : ℝ))
        atTop (𝓝 0) := (hmesh.comp hφ.tendsto_atTop).comp hψ.tendsto_atTop
    have hM_cov_real (k : ℕ) :
        covariationSum M_real M_real (τ_real k) =
          covariationSum (fun s ↦ indepMultiIto hB σR s ω)
            (fun s ↦ indepMultiIto hB σR s ω) (uniformNNRealGrid t (φ (ψ k))) := by
      simp only [covariationSum_def, M_real, τ_real, Real.toNNReal_coe]
    have hM_bdd : ∃ C : ℝ, ∀ᶠ k in atTop, covariationSum M_real M_real (τ_real k) ≤ C := by
      refine ⟨multiItoQuadVar σR t ω + 1, ?_⟩
      filter_upwards [hQV_sub.eventually (Iio_mem_nhds (lt_add_one _))] with k hk
      rw [hM_cov_real k]; exact hk.le
    have hAA := tendsto_covariationSum_self_of_boundedVariationOn hAbv.1 hAbv.2
      hτ_mono hτ_zero hτ_last hτ_mesh hδ_lim
    have hMA := tendsto_covariationSum_of_boundedVariationOn_right hAbv.1 hAbv.2
      hτ_mono hτ_zero hτ_last hτ_mesh hδ_lim hM_bdd
    have hZ_on (s : ℝ≥0) (hs : s ≤ t) : Z s ω = M_real (s : ℝ) + A_real (s : ℝ) := by
      have hst := hstop s
      rw [stoppedProcess_eq_of_le ((WithTop.coe_le_coe.mpr hs).trans htν.le), hloc s] at hst
      dsimp only [M_real, A_real]
      rw [Real.toNNReal_coe, min_eq_left hs, ← hst, hZω s hs, integral_Iic_eq_Ioc]; ring
    have hcov_Z_eq (k : ℕ) :
        covariationSum (fun s ↦ Z s ω) (fun s ↦ Z s ω) (uniformNNRealGrid t (φ (ψ k))) =
          covariationSum (fun s ↦ indepMultiIto hB σR s ω) (fun s ↦ indepMultiIto hB σR s ω)
            (uniformNNRealGrid t (φ (ψ k))) +
          2 * covariationSum M_real A_real (τ_real k) +
          covariationSum A_real A_real (τ_real k) := by
      have hcov_sum : covariationSum (fun s ↦ Z s ω) (fun s ↦ Z s ω)
          (uniformNNRealGrid t (φ (ψ k))) =
          covariationSum (M_real + A_real) (M_real + A_real) (τ_real k) := by
        simp only [covariationSum_def, Pi.add_apply, τ_real]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [hZ_on _ ((hπ (φ (ψ k))).mem_Icc j.succ).2,
            hZ_on _ ((hπ (φ (ψ k))).mem_Icc j.castSucc).2]
      rw [hcov_sum, covariationSum_add_left, covariationSum_add_right, covariationSum_add_right,
        covariationSum_comm A_real M_real, hM_cov_real k]
      ring
    have hcov_Z_lim : Tendsto (fun k ↦ covariationSum (fun s ↦ Z s ω) (fun s ↦ Z s ω)
        (uniformNNRealGrid t (φ (ψ k)))) atTop (𝓝 (multiItoQuadVar σR t ω)) := by
      simp_rw [hcov_Z_eq]
      simpa using (hQV_sub.add (hMA.const_mul 2)).add hAA
    have hident (k : ℕ) :
        Z t ω ^ 2 - Z 0 ω ^ 2 =
          2 * leftItoSum (fun s ↦ Z s ω) (fun s ↦ Z s ω) (uniformNNRealGrid t (φ (ψ k))) +
          covariationSum (fun s ↦ Z s ω) (fun s ↦ Z s ω) (uniformNNRealGrid t (φ (ψ k))) := by
      have hs := leftItoSum_self (fun s ↦ Z s ω) (uniformNNRealGrid t (φ (ψ k)))
      rw [(hπ (φ (ψ k))).last_eq, (hπ (φ (ψ k))).zero_eq] at hs
      linarith
    have hconst_lim : Tendsto (fun _ : ℕ ↦ Z t ω ^ 2 - Z 0 ω ^ 2) atTop
        (𝓝 (2 * (multiLocalItoIntegral hB (fun i s ω' ↦ Z s ω' * σ i s ω') t ω +
            ∫ s in Iic t, Z s ω * b s ω ∂nnvolume) + multiItoQuadVar σR t ω)) := by
      refine ((hSω.const_mul 2).add hcov_Z_lim).congr fun k ↦ (hident k).symm
    have heq := tendsto_nhds_unique tendsto_const_nhds hconst_lim
    have hQ_eq : multiItoQuadVar σR t ω = ∫ s in Iic t, ∑ i : ι, (σ i s ω) ^ 2 ∂nnvolume := by
      rw [multiItoQuadVar_apply, integral_Iic_eq_Ioc,
        integral_finsetSum Finset.univ fun i _ ↦ hσsq i t]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [itoQuadVar_apply]
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        dsimp only [σR]; rw [ite_eq_left ((WithTop.coe_le_coe.mpr hs.2).trans htν.le)]
    have hZb_int : IntegrableOn (fun s ↦ 2 * Z s ω * b s ω) (Iic t) nnvolume :=
      integrableOn_mul_continuousOn_Iic (g := fun s ↦ 2 * Z s ω)
        (continuous_const.mul hcZ).continuousOn hbω
    have hsum_int : IntegrableOn (fun s ↦ ∑ i : ι, (σ i s ω) ^ 2) (Iic t) nnvolume :=
      integrable_finsetSum Finset.univ fun i _ ↦ (integrableOn_Iic_iff_Ioc t).mpr (hσsq i t)
    have h2Zb : ∫ s in Iic t, 2 * Z s ω * b s ω ∂nnvolume =
        2 * ∫ s in Iic t, Z s ω * b s ω ∂nnvolume := by
      simp_rw [mul_assoc]; exact integral_const_mul 2 _
    rw [hQ_eq] at heq
    rw [h2ω, integral_add hZb_int hsum_int, h2Zb]
    linarith
  filter_upwards [hν_top, ae_all_iff.mpr hon_R] with ω htop hR
  obtain ⟨R, hR'⟩ := (htop.eventually (eventually_gt_nhds (WithTop.coe_lt_top t))).exists
  exact hR R hR'

/-- **Pathwise square formula for multi-Brownian continuous semimartingales** on a raw filtration
`ℱ`: simultaneous `P`-almost-sure identity for all `t ≤ T`. -/
theorem ito_sq_multiLocal {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {Z b : ℝ≥0 → Ω → ℝ} {σ : ι → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hZ_pred : IsStronglyPredictable ℱ Z) (hZ_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Z t ω))
    (hσ : ∀ i, LocallyBrownianIntegrable ℱ P (σ i))
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hZ : ∀ᵐ ω ∂P, ∀ t ≤ T,
      Z t ω = Z 0 ω + multiLocalItoIntegral hB σ t ω + ∫ s in Iic t, b s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T,
      Z t ω ^ 2 - Z 0 ω ^ 2 =
        multiLocalItoIntegral hB (fun i s ω' ↦ 2 * Z s ω' * σ i s ω') t ω +
        ∫ s in Iic t, (2 * Z s ω * b s ω + ∑ i : ι, (σ i s ω) ^ 2) ∂nnvolume := by
  have h2Zσ_loc (i : ι) : LocallyBrownianIntegrable ℱ P (fun s ω ↦ 2 * Z s ω * σ i s ω) := by
    have heq : (fun s ω ↦ 2 * Z s ω * σ i s ω) = fun s ω ↦ 2 * (Z s ω * σ i s ω) := by
      ext s ω; ring
    rw [heq]; exact ((hσ i).mul_continuous_predictable hZ_pred hZ_cont).const_mul 2
  have hd_int : ∀ᵐ ω ∂P, IntegrableOn
      (fun s ↦ 2 * Z s ω * b s ω + ∑ i : ι, (σ i s ω) ^ 2) (Iic T) nnvolume := by
    filter_upwards [hZ_cont, hb, ae_all_iff.mpr fun i ↦ (hσ i).ae_integrableOn_sq]
      with ω hcZ hbω hσsq
    exact (integrableOn_mul_continuousOn_Iic (continuous_const.mul hcZ).continuousOn hbω).add
      (integrable_finsetSum Finset.univ fun i _ ↦ (integrableOn_Iic_iff_Ioc T).mpr (hσsq i T))
  have hfix (t : ℝ≥0) (ht : t ≤ T) := ito_sq_multiLocal_fixed_time hB hc t hZ_pred hZ_cont hσ
    (hb.mono fun _ h ↦ h.mono_set (Iic_subset_Iic.mpr ht))
    (hZ.mono fun _ h s hs ↦ h s (hs.trans ht))
  exact ae_forall_Iic_of_rat_and_T
    (hZ_cont.mono fun _ h ↦ ((h.pow 2).sub continuous_const).continuousOn)
    (ae_continuousOn_multiLocal_rhs (hB.ae_continuous_multiLocalItoIntegral hc h2Zσ_loc) hd_int)
    (hfix T le_rfl) (hfix 0 zero_le) fun q hq ↦ hfix ⟨q, hq.1⟩ (NNReal.coe_le_coe.mp hq.2)

/-- **Pathwise product rule for multi-Brownian continuous semimartingales** on a raw filtration
`ℱ`: simultaneous `P`-almost-sure identity for all `t ≤ T`, derived by polarization from
`ito_sq_multiLocal`. -/
theorem ito_mul_multiLocal {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {X Y bX bY : ℝ≥0 → Ω → ℝ} {σX σY : ι → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hX_pred : IsStronglyPredictable ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hY_pred : IsStronglyPredictable ℱ Y) (hY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω))
    (hσX : ∀ i, LocallyBrownianIntegrable ℱ P (σX i))
    (hσY : ∀ i, LocallyBrownianIntegrable ℱ P (σY i))
    (hbX : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ bX s ω) (Iic T) nnvolume)
    (hbY : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ bY s ω) (Iic T) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω = X 0 ω + multiLocalItoIntegral hB σX t ω + ∫ s in Iic t, bX s ω ∂nnvolume)
    (hY : ∀ᵐ ω ∂P, ∀ t ≤ T,
      Y t ω = Y 0 ω + multiLocalItoIntegral hB σY t ω + ∫ s in Iic t, bY s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω * Y t ω - X 0 ω * Y 0 ω =
        multiLocalItoIntegral hB (fun i s ω' ↦ X s ω' * σY i s ω' + Y s ω' * σX i s ω') t ω +
        ∫ s in Iic t,
          (X s ω * bY s ω + Y s ω * bX s ω + ∑ i : ι, σX i s ω * σY i s ω) ∂nnvolume := by
  let S : ℝ≥0 → Ω → ℝ := fun t ω ↦ X t ω + Y t ω
  let bS : ℝ≥0 → Ω → ℝ := fun t ω ↦ bX t ω + bY t ω
  let σS : ι → ℝ≥0 → Ω → ℝ := fun i t ω ↦ σX i t ω + σY i t ω
  have hS_pred : IsStronglyPredictable ℱ S := hX_pred.add hY_pred
  have hS_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ S t ω) := by
    filter_upwards [hX_cont, hY_cont] with _ hcX hcY; exact hcX.add hcY
  have hσS (i : ι) : LocallyBrownianIntegrable ℱ P (σS i) := (hσX i).add (hσY i)
  have hbS : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ bS s ω) (Iic T) nnvolume := by
    filter_upwards [hbX, hbY] with _ hx hy; exact hx.add hy
  have hS_eq : ∀ᵐ ω ∂P, ∀ t ≤ T,
      S t ω = S 0 ω + multiLocalItoIntegral hB σS t ω + ∫ s in Iic t, bS s ω ∂nnvolume := by
    filter_upwards [hX, hY, hbX, hbY, hB.multiLocalItoIntegral_add_indist hc hσX hσY]
      with ω hXω hYω hbXω hbYω hadd t ht
    have hXint := hbXω.mono_set (Iic_subset_Iic.mpr ht)
    have hYint := hbYω.mono_set (Iic_subset_Iic.mpr ht)
    dsimp only [S, bS, σS]
    rw [hXω t ht, hYω t ht, hadd t, integral_add hXint hYint]; ring
  have hsqS := hB.ito_sq_multiLocal hc hS_pred hS_cont hσS hbS hS_eq
  have hsqX := hB.ito_sq_multiLocal hc hX_pred hX_cont hσX hbX hX
  have hsqY := hB.ito_sq_multiLocal hc hY_pred hY_cont hσY hbY hY
  have h2Sσ_loc (i : ι) : LocallyBrownianIntegrable ℱ P (fun s ω ↦ 2 * S s ω * σS i s ω) := by
    rw [show (fun s ω ↦ 2 * S s ω * σS i s ω) = fun s ω ↦ 2 * (S s ω * σS i s ω) by ext; ring]
    exact ((hσS i).mul_continuous_predictable hS_pred hS_cont).const_mul 2
  have h2Xσ_loc (i : ι) : LocallyBrownianIntegrable ℱ P (fun s ω ↦ 2 * X s ω * σX i s ω) := by
    rw [show (fun s ω ↦ 2 * X s ω * σX i s ω) = fun s ω ↦ 2 * (X s ω * σX i s ω) by ext; ring]
    exact ((hσX i).mul_continuous_predictable hX_pred hX_cont).const_mul 2
  have h2Yσ_loc (i : ι) : LocallyBrownianIntegrable ℱ P (fun s ω ↦ 2 * Y s ω * σY i s ω) := by
    rw [show (fun s ω ↦ 2 * Y s ω * σY i s ω) = fun s ω ↦ 2 * (Y s ω * σY i s ω) by ext; ring]
    exact ((hσY i).mul_continuous_predictable hY_pred hY_cont).const_mul 2
  have hdiff1_loc (i : ι) :
      LocallyBrownianIntegrable ℱ P (fun s ω ↦ 2 * S s ω * σS i s ω - 2 * X s ω * σX i s ω) :=
    (h2Sσ_loc i).sub (h2Xσ_loc i)
  have hprod_loc (i : ι) :
      LocallyBrownianIntegrable ℱ P (fun s ω ↦ X s ω * σY i s ω + Y s ω * σX i s ω) :=
    ((hσY i).mul_continuous_predictable hX_pred hX_cont).add
      ((hσX i).mul_continuous_predictable hY_pred hY_cont)
  have hdiff_alg : (fun i s ω ↦ 2 * S s ω * σS i s ω - 2 * X s ω * σX i s ω -
      2 * Y s ω * σY i s ω) =
      fun i s ω ↦ 2 * (X s ω * σY i s ω + Y s ω * σX i s ω) := by
    ext i s ω; dsimp only [S, σS]; ring
  have hI_lin : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      multiLocalItoIntegral hB (fun i s ω' ↦ 2 * S s ω' * σS i s ω') t ω -
      multiLocalItoIntegral hB (fun i s ω' ↦ 2 * X s ω' * σX i s ω') t ω -
      multiLocalItoIntegral hB (fun i s ω' ↦ 2 * Y s ω' * σY i s ω') t ω =
      2 * multiLocalItoIntegral hB (fun i s ω' ↦ X s ω' * σY i s ω' + Y s ω' * σX i s ω') t ω := by
    have hsub1 := hB.multiLocalItoIntegral_sub_indist hc h2Sσ_loc h2Xσ_loc
    have hsub2 := hB.multiLocalItoIntegral_sub_indist hc hdiff1_loc h2Yσ_loc
    have hcm := hB.multiLocalItoIntegral_const_mul_indist hc 2 hprod_loc
    filter_upwards [hsub1, hsub2, hcm] with ω hs1 hs2 hcmω t
    have h1 := hs1 t; have h2 := hs2 t; have hc2 := hcmω t
    rw [hdiff_alg] at h2
    linarith
  filter_upwards [hsqS, hsqX, hsqY, hI_lin, hX_cont, hY_cont, hbX, hbY,
    ae_all_iff.mpr fun i ↦ (hσX i).ae_integrableOn_sq,
    ae_all_iff.mpr fun i ↦ (hσY i).ae_integrableOn_sq,
    ae_all_iff.mpr fun i ↦ (hσS i).ae_integrableOn_sq]
    with ω hSω hXω hYω hIω hcX hcY hbXω hbYω hσXsq hσYsq hσSsq t ht
  have hint_sq {W bW : ℝ≥0 → ℝ} {σW : ι → ℝ≥0 → ℝ}
      (hcW : Continuous W) (hbW : IntegrableOn bW (Iic T) nnvolume)
      (hσW : ∀ i, IntegrableOn (fun s ↦ (σW i s) ^ 2) (Ioc 0 T) nnvolume) :
      IntegrableOn (fun s ↦ 2 * W s * bW s + ∑ i : ι, (σW i s) ^ 2) (Iic t) nnvolume :=
    ((integrableOn_mul_continuousOn_Iic (continuous_const.mul hcW).continuousOn hbW).add
      (integrable_finsetSum Finset.univ fun i _ ↦ (integrableOn_Iic_iff_Ioc T).mpr (hσW i)))
      |>.mono_set (Iic_subset_Iic.mpr ht)
  have hIntX := hint_sq hcX hbXω (fun i ↦ hσXsq i T)
  have hIntY := hint_sq hcY hbYω (fun i ↦ hσYsq i T)
  have hIntS : IntegrableOn
      (fun s ↦ 2 * S s ω * bS s ω + ∑ i : ι, (σS i s ω) ^ 2) (Iic t) nnvolume :=
    hint_sq (W := fun s ↦ S s ω) (bW := fun s ↦ bS s ω) (hcX.add hcY) (hbXω.add hbYω)
      (fun i ↦ hσSsq i T)
  have hIntSX : IntegrableOn (fun s ↦
      (2 * S s ω * bS s ω + ∑ i : ι, (σS i s ω) ^ 2) -
      (2 * X s ω * bX s ω + ∑ i : ι, (σX i s ω) ^ 2)) (Iic t) nnvolume := hIntS.sub hIntX
  have hInt_diff :
      (∫ s in Iic t, (2 * S s ω * bS s ω + ∑ i : ι, (σS i s ω) ^ 2) ∂nnvolume) -
      (∫ s in Iic t, (2 * X s ω * bX s ω + ∑ i : ι, (σX i s ω) ^ 2) ∂nnvolume) -
      (∫ s in Iic t, (2 * Y s ω * bY s ω + ∑ i : ι, (σY i s ω) ^ 2) ∂nnvolume) =
      2 * ∫ s in Iic t,
        (X s ω * bY s ω + Y s ω * bX s ω + ∑ i : ι, σX i s ω * σY i s ω) ∂nnvolume := by
    rw [← integral_sub hIntS hIntX, ← integral_sub hIntSX hIntY, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Iic fun s _ ↦ ?_
    have hsum : ∑ i : ι, (σS i s ω) ^ 2 - ∑ i : ι, (σX i s ω) ^ 2 - ∑ i : ι, (σY i s ω) ^ 2 =
        2 * ∑ i : ι, σX i s ω * σY i s ω := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [σS]; ring
    dsimp only [S, bS]; linarith
  have h1 := hSω t ht; have h2 := hXω t ht; have h3 := hYω t ht; have h4 := hIω t
  have hpol : 2 * (X t ω * Y t ω - X 0 ω * Y 0 ω) =
      (S t ω ^ 2 - S 0 ω ^ 2) - (X t ω ^ 2 - X 0 ω ^ 2) - (Y t ω ^ 2 - Y 0 ω ^ 2) := by
    dsimp only [S]; ring
  linarith

end SquareAndProductRule

/-! ### Section 3: Finite separable product `C²` Itô formula -/

section SeparableProductIto

private lemma locallyBrownianIntegrable_finsetProd_deriv_mul {ι Ω : Type*} [Finite ι]
    [DecidableEq ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {X σ : ι → ℝ≥0 → Ω → ℝ} {g : ι → ℝ → ℝ} (hg : ∀ i, ContDiff ℝ 2 (g i))
    (hX_pred : ∀ i, IsStronglyPredictable ℱ (X i))
    (hX_cont : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ X i t ω))
    (hσ : ∀ i, LocallyBrownianIntegrable ℱ P (σ i)) (r : Finset ι) (i : ι) :
    LocallyBrownianIntegrable ℱ P (fun u ω ↦ if i ∈ r then
      (∏ j ∈ r.erase i, g j (X j u ω)) * deriv (g i) (X i u ω) * σ i u ω else 0) := by
  by_cases hi : i ∈ r
  · simp only [hi, ↓reduceIte]
    have hg_cont (j : ι) : Continuous (g j) := (hg j).continuous
    have hdg_cont : Continuous (deriv (g i)) := (hg i).continuous_deriv (by norm_num)
    have hfac_pred : IsStronglyPredictable ℱ
        (fun u ω ↦ (∏ j ∈ r.erase i, g j (X j u ω)) * deriv (g i) (X i u ω)) := by
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      refine (Finset.stronglyMeasurable_fun_prod (r.erase i) fun j _ ↦
          (hg_cont j).stronglyMeasurable.comp_measurable (hX_pred j).measurable).mul
        (hdg_cont.stronglyMeasurable.comp_measurable (hX_pred i).measurable)
    have hfac_cont : ∀ᵐ ω ∂P,
        Continuous (fun u ↦ (∏ j ∈ r.erase i, g j (X j u ω)) * deriv (g i) (X i u ω)) := by
      filter_upwards [ae_all_iff.mpr hX_cont] with ω hcω
      exact (continuous_finsetProd (r.erase i) fun j _ ↦ (hg_cont j).comp (hcω j)).mul
        (hdg_cont.comp (hcω i))
    exact (hσ i).mul_continuous_predictable hfac_pred hfac_cont
  · simp only [hi, ↓reduceIte]
    exact (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const

/-- **Finite separable product `C²` Itô formula** on a raw filtration `ℱ`: for coordinatewise
continuous Brownian semimartingales `X i` driven by independent filtered Brownian motions `B i`
and `C²` functions `g i : ℝ → ℝ`, the product `∏ i ∈ s, g i (X i t)` obeys the exact
multi-Brownian Itô formula simultaneously for all `t ≤ T`, `P`-almost surely. -/
theorem ito_finsetProd_comp_contDiff {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (s : Finset ι) {X b σ : ι → ℝ≥0 → Ω → ℝ} {g : ι → ℝ → ℝ} {T : ℝ≥0}
    (hg : ∀ i, ContDiff ℝ 2 (g i))
    (hX_pred : ∀ i, IsStronglyPredictable ℱ (X i))
    (hX_cont : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ X i t ω))
    (hσ : ∀ i, LocallyBrownianIntegrable ℱ P (σ i))
    (hb : ∀ i, ∀ᵐ ω ∂P, IntegrableOn (fun u ↦ b i u ω) (Iic T) nnvolume)
    (hX : ∀ i, ∀ᵐ ω ∂P, ∀ t ≤ T,
      X i t ω = X i 0 ω + (hB.coord_isFilteredPreBrownianReal i).localItoIntegral (σ i) t ω +
        ∫ u in Iic t, b i u ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T,
      (∏ i ∈ s, g i (X i t ω)) - (∏ i ∈ s, g i (X i 0 ω)) =
        multiLocalItoIntegral hB
          (fun i u ω' ↦ if i ∈ s then
            (∏ j ∈ s.erase i, g j (X j u ω')) * deriv (g i) (X i u ω') * σ i u ω' else 0) t ω +
        ∫ u in Iic t, ∑ i ∈ s, (∏ j ∈ s.erase i, g j (X j u ω)) *
          (deriv (g i) (X i u ω) * b i u ω +
            (1 / 2) * deriv (deriv (g i)) (X i u ω) * (σ i u ω) ^ 2) ∂nnvolume := by
  have hg_cont (i : ι) : Continuous (g i) := (hg i).continuous
  have hdg_cont (i : ι) : Continuous (deriv (g i)) := (hg i).continuous_deriv (by norm_num)
  have hddg_cont (i : ι) : Continuous (deriv (deriv (g i))) :=
    (show ContDiff ℝ 1 (deriv (g i)) from ((hg i) : ContDiff ℝ ((1 : ℕ) + 1) (g i)).deriv')
      |>.continuous_deriv le_rfl
  have hgX_pred (i : ι) : IsStronglyPredictable ℱ (fun u ω ↦ g i (X i u ω)) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact (hg_cont i).stronglyMeasurable.comp_measurable (hX_pred i).measurable
  have hdgX_pred (i : ι) : IsStronglyPredictable ℱ (fun u ω ↦ deriv (g i) (X i u ω)) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact (hdg_cont i).stronglyMeasurable.comp_measurable (hX_pred i).measurable
  have hprod_pred (r : Finset ι) :
      IsStronglyPredictable ℱ (fun u ω ↦ ∏ j ∈ r, g j (X j u ω)) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    change StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ ∏ j ∈ r, g j (X j p.1 p.2))
    exact Finset.stronglyMeasurable_fun_prod r fun j _ ↦ hgX_pred j
  have hprod_cont (r : Finset ι) :
      ∀ᵐ ω ∂P, Continuous (fun u ↦ ∏ j ∈ r, g j (X j u ω)) := by
    filter_upwards [ae_all_iff.mpr hX_cont] with ω hcω
    exact continuous_finsetProd r fun j _ ↦ (hg_cont j).comp (hcω j)
  have hb_term_int (r : Finset ι) : ∀ᵐ ω ∂P, IntegrableOn
      (fun u ↦ ∑ i ∈ r, (∏ j ∈ r.erase i, g j (X j u ω)) *
        (deriv (g i) (X i u ω) * b i u ω +
          (1 / 2) * deriv (deriv (g i)) (X i u ω) * (σ i u ω) ^ 2)) (Iic T) nnvolume := by
    filter_upwards [ae_all_iff.mpr hX_cont, ae_all_iff.mpr hb,
      ae_all_iff.mpr fun i ↦ (hσ i).ae_integrableOn_sq] with ω hcω hbω hσsq
    refine integrable_finsetSum r fun i _ ↦ ?_
    have hp_cont : Continuous (fun u ↦ ∏ j ∈ r.erase i, g j (X j u ω)) :=
      continuous_finsetProd (r.erase i) fun j _ ↦ (hg_cont j).comp (hcω j)
    have h1 := integrableOn_mul_continuousOn_Iic
      ((hp_cont.mul ((hdg_cont i).comp (hcω i))).continuousOn) (hbω i)
    have h2 := integrableOn_mul_continuousOn_Iic
      (g := fun u ↦ (∏ j ∈ r.erase i, g j (X j u ω)) *
        ((1 / 2 : ℝ) * deriv (deriv (g i)) (X i u ω)))
      ((hp_cont.mul (continuous_const.mul ((hddg_cont i).comp (hcω i)))).continuousOn)
      ((integrableOn_Iic_iff_Ioc T).mpr (hσsq i T))
    exact (h1.add h2).congr_fun
      (fun u _ ↦ by simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply]; ring)
      measurableSet_Iic
  induction s using Finset.induction_on with
  | empty =>
    have h0_loc : multiLocalItoIntegral hB (fun _ _ _ ↦ (0 : ℝ)) ≡ᵐ[P] 0 := by
      filter_upwards [ae_all_iff.mpr fun i ↦
        (hB.coord_isFilteredPreBrownianReal i).localItoIntegral_zero_indist (hc i)] with ω hω t
      simp only [multiLocalItoIntegral_apply, Pi.zero_apply]
      exact Finset.sum_eq_zero fun i _ ↦ hω i t
    filter_upwards [h0_loc] with ω h0 t _
    have ht0 : multiLocalItoIntegral hB (fun _ _ _ ↦ (0 : ℝ)) t ω = 0 := h0 t
    simp only [Finset.prod_empty, sub_self, Finset.sum_empty, integral_zero, add_zero,
      Finset.notMem_empty, ↓reduceIte, ht0]
  | @insert a s' ha ih =>
    let Y : ℝ≥0 → Ω → ℝ := fun u ω ↦ g a (X a u ω)
    let Z : ℝ≥0 → Ω → ℝ := fun u ω ↦ ∏ j ∈ s', g j (X j u ω)
    let bY : ℝ≥0 → Ω → ℝ := fun u ω ↦
      deriv (g a) (X a u ω) * b a u ω +
      (1 / 2) * deriv (deriv (g a)) (X a u ω) * (σ a u ω) ^ 2
    let bZ : ℝ≥0 → Ω → ℝ := fun u ω ↦
      ∑ i ∈ s', (∏ j ∈ s'.erase i, g j (X j u ω)) *
        (deriv (g i) (X i u ω) * b i u ω +
          (1 / 2) * deriv (deriv (g i)) (X i u ω) * (σ i u ω) ^ 2)
    let σY : ι → ℝ≥0 → Ω → ℝ := fun i u ω ↦
      if i = a then deriv (g a) (X a u ω) * σ a u ω else 0
    let σZ : ι → ℝ≥0 → Ω → ℝ := fun i u ω ↦
      if i ∈ s' then (∏ j ∈ s'.erase i, g j (X j u ω)) * deriv (g i) (X i u ω) * σ i u ω else 0
    have hY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω) :=
      (hX_cont a).mono fun _ h ↦ (hg_cont a).comp h
    have hσY (i : ι) : LocallyBrownianIntegrable ℱ P (σY i) := by
      by_cases hia : i = a
      · subst hia; simp only [σY, ↓reduceIte]
        exact (hσ i).mul_continuous_predictable (hdgX_pred i)
          ((hX_cont i).mono fun _ h ↦ (hdg_cont i).comp h)
      · simp only [σY, hia, ↓reduceIte]
        exact (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const
    have hbY : ∀ᵐ ω ∂P, IntegrableOn (fun u ↦ bY u ω) (Iic T) nnvolume := by
      filter_upwards [hX_cont a, hb a, (hσ a).ae_integrableOn_sq] with ω hcω hbω hσsq
      have h1 := integrableOn_mul_continuousOn_Iic ((hdg_cont a).comp hcω).continuousOn hbω
      have h2 := integrableOn_mul_continuousOn_Iic
        (g := fun u ↦ (1 / 2 : ℝ) * deriv (deriv (g a)) (X a u ω))
        (continuous_const.mul ((hddg_cont a).comp hcω)).continuousOn
        ((integrableOn_Iic_iff_Ioc T).mpr (hσsq T))
      exact (h1.add h2).congr_fun
        (fun u _ ↦ by dsimp only [bY]; simp only [Pi.add_apply, Function.comp_apply])
        measurableSet_Iic
    have hY_multi : ∀ᵐ ω ∂P, ∀ t ≤ T,
        Y t ω = Y 0 ω + multiLocalItoIntegral hB σY t ω + ∫ u in Iic t, bY u ω ∂nnvolume := by
      have h1d := (hB.coord_isFilteredPreBrownianReal a).ito_formula_contDiff_predictable
        (hc a) (hg a) (hX_pred a) (hX_cont a) (hσ a) (hb a) (hX a)
      filter_upwards [h1d, ae_all_iff.mpr fun i ↦
        (hB.coord_isFilteredPreBrownianReal i).localItoIntegral_zero_indist (hc i)]
        with ω h1dω hzero t ht
      have hsum : multiLocalItoIntegral hB σY t ω =
          (hB.coord_isFilteredPreBrownianReal a).localItoIntegral
            (fun u ω' ↦ deriv (g a) (X a u ω') * σ a u ω') t ω := by
        rw [multiLocalItoIntegral_apply, Finset.sum_eq_single a]
        · simp [σY]
        · intro i _ hia; simp only [σY, hia, ↓reduceIte]; exact hzero i t
        · intro h; exact absurd (Finset.mem_univ a) h
      rw [hsum]; linarith [h1dω t ht]
    have hZ_multi : ∀ᵐ ω ∂P, ∀ t ≤ T,
        Z t ω = Z 0 ω + multiLocalItoIntegral hB σZ t ω + ∫ u in Iic t, bZ u ω ∂nnvolume := by
      filter_upwards [ih] with ω hω t ht; linarith [hω t ht]
    have hmul := hB.ito_mul_multiLocal hc (hgX_pred a) hY_cont (hprod_pred s') (hprod_cont s')
      hσY (locallyBrownianIntegrable_finsetProd_deriv_mul hg hX_pred hX_cont hσ s')
      hbY (hb_term_int s') hY_multi hZ_multi
    have hdiff_eq : (fun i u ω' ↦ Y u ω' * σZ i u ω' + Z u ω' * σY i u ω') =
        fun i u ω' ↦ if i ∈ insert a s' then
          (∏ j ∈ (insert a s').erase i, g j (X j u ω')) * deriv (g i) (X i u ω') * σ i u ω'
        else 0 := by
      ext i u ω'
      by_cases hia : i = a
      · subst hia
        simp only [Finset.mem_insert_self, ↓reduceIte, Finset.erase_insert ha, σY, σZ, ha,
          mul_zero, zero_add, Y, Z, mul_assoc]
      · by_cases his : i ∈ s'
        · have hins : i ∈ insert a s' := Finset.mem_insert_of_mem his
          have herase : (insert a s').erase i = insert a (s'.erase i) :=
            Finset.erase_insert_of_ne (Ne.symm hia)
          have hna : a ∉ s'.erase i := fun h ↦ ha (Finset.mem_of_mem_erase h)
          simp only [hins, ↓reduceIte, σY, hia, mul_zero, add_zero, σZ, his, Y, herase,
            Finset.prod_insert hna]
          ring
        · have hins : i ∉ insert a s' := by simp [hia, his]
          simp [hins, σY, hia, σZ, his]
    filter_upwards [hmul] with ω hmulω t ht
    have hmt := hmulω t ht
    rw [hdiff_eq] at hmt
    have hprod_t : ∏ i ∈ insert a s', g i (X i t ω) = Y t ω * Z t ω := Finset.prod_insert ha
    have hprod_0 : ∏ i ∈ insert a s', g i (X i 0 ω) = Y 0 ω * Z 0 ω := Finset.prod_insert ha
    rw [hprod_t, hprod_0, hmt]
    congr 1
    refine setIntegral_congr_fun measurableSet_Iic fun u _ ↦ ?_
    have hcross : ∑ i : ι, σY i u ω * σZ i u ω = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        by_cases hia : i = a
        · subst hia; simp [σZ, ha]
        · simp [σY, hia]
    rw [hcross, add_zero, Finset.sum_insert ha, Finset.erase_insert ha]
    have hrest : Y u ω * bZ u ω = ∑ i ∈ s',
        (∏ j ∈ (insert a s').erase i, g j (X j u ω)) *
          (deriv (g i) (X i u ω) * b i u ω +
            (1 / 2) * deriv (deriv (g i)) (X i u ω) * (σ i u ω) ^ 2) := by
      dsimp only [bZ]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hia : a ≠ i := fun h ↦ ha (h ▸ hi)
      have hna : a ∉ s'.erase i := fun h ↦ ha (Finset.mem_of_mem_erase h)
      rw [Finset.erase_insert_of_ne hia, Finset.prod_insert hna]
      dsimp only [Y]; ring
    rw [hrest]; dsimp only [bY, Z]; ring

end SeparableProductIto

/-! ### Section 4: Expectation increment identities -/

section ExpectationIdentities

private lemma map_coe_nnvolume_Ioc (u v : ℝ≥0) :
    (nnvolume.restrict (Ioc u v)).map (fun s : ℝ≥0 ↦ (s : ℝ)) =
      volume.restrict (Ioc (u : ℝ) v) := by
  have h1 : nnvolume.restrict (Ioc u v) = (timeMeasure v).restrict (Ioc u v) := by
    rw [timeMeasure_eq_nnvolume_restrict,
      Measure.restrict_restrict_of_subset (Set.Ioc_subset_Ioc_left zero_le)]
  have hpre : ((fun s : ℝ≥0 ↦ (s : ℝ)) ⁻¹' Ioc (u : ℝ) v) = Ioc u v := by
    ext s; simp only [Set.mem_preimage, Set.mem_Ioc, NNReal.coe_lt_coe, NNReal.coe_le_coe]
  rw [h1, ← hpre, ← Measure.restrict_map NNReal.continuous_coe.measurable measurableSet_Ioc,
    map_coe_timeMeasure v,
    Measure.restrict_restrict_of_subset (Set.Ioc_subset_Ioc_left u.coe_nonneg)]

private lemma integral_Ioc_eq_intervalIntegral {f : ℝ≥0 → ℝ} {u v : ℝ≥0} (huv : u ≤ v) :
    ∫ s in Ioc u v, f s ∂nnvolume = ∫ r in (u : ℝ)..(v : ℝ), f r.toNNReal := by
  rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr huv), ← map_coe_nnvolume_Ioc u v,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map]
  simp only [Real.toNNReal_coe]

/-- On `t ≤ T`, `multiLocalItoIntegral hB σ t` agrees `P`-almost surely with
`indepMultiIto hB` of the horizon-`T` truncated integrand family whenever each truncated coordinate
lies in `BrownianIntegrable ℱ P`. -/
theorem multiLocalItoIntegral_eq_indepMultiIto_on_Iic {ι Ω : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {σ : ι → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hσ : ∀ i, LocallyBrownianIntegrable ℱ P (σ i))
    (hσ_bi : ∀ i, BrownianIntegrable ℱ P (fun u ω ↦ if u ≤ T then σ i u ω else 0)) :
    ∀ᵐ ω ∂P, ∀ t ≤ T,
      multiLocalItoIntegral hB σ t ω =
        indepMultiIto hB (fun i u ω' ↦ if u ≤ T then σ i u ω' else 0) t ω := by
  have hstop := hB.stoppedProcess_multiLocalItoIntegral_indist hc hσ
    (τ := fun _ ↦ (T : WithTop ℝ≥0)) (isStoppingTime_const ℱ T)
  have hloc := hB.multiLocalItoIntegral_eq_indepMultiIto_indist hc hσ_bi
  have hite : (fun i (u : ℝ≥0) ω ↦ if (u : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0) then σ i u ω else 0) =
      fun i u ω ↦ if u ≤ T then σ i u ω else 0 := by
    ext i u ω; simp only [WithTop.coe_le_coe]
  rw [hite] at hstop
  filter_upwards [hstop, hloc] with ω hs hl t ht
  have hst := hs t
  rw [stoppedProcess_eq_of_le (τ := fun _ ↦ (T : WithTop ℝ≥0))
    (WithTop.coe_le_coe.mpr ht)] at hst
  exact hst.trans (hl t)

/-- **Expectation increment identity for multi-Brownian continuous semimartingales**: if
`Z t = Z 0 + multiLocalItoIntegral hB σ t + ∫ u in Iic t, b u` for all `t ≤ T` `P`-a.s.,
the horizon-`T` truncated diffusions lie in `BrownianIntegrable ℱ P`, `Integrable (Z 0) P`, and
`Integrable (Function.uncurry b) ((timeMeasure T).prod P)`, then for every `u ≤ v ≤ T`,
`Z v` is `P`-integrable and
`∫ ω, Z v ω ∂P - ∫ ω, Z u ω ∂P = ∫ s in Ioc u v, (∫ ω, b s ω ∂P) ∂nnvolume`. -/
theorem integral_multiLocal_sub_eq {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {Z b : ℝ≥0 → Ω → ℝ} {σ : ι → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hσ : ∀ i, LocallyBrownianIntegrable ℱ P (σ i))
    (hσ_bi : ∀ i, BrownianIntegrable ℱ P (fun u ω ↦ if u ≤ T then σ i u ω else 0))
    (hZ0_int : Integrable (Z 0) P)
    (hb_prod : Integrable (Function.uncurry b) ((timeMeasure T).prod P))
    (hZ : ∀ᵐ ω ∂P, ∀ t ≤ T,
      Z t ω = Z 0 ω + multiLocalItoIntegral hB σ t ω + ∫ s in Iic t, b s ω ∂nnvolume)
    {u v : ℝ≥0} (huv : u ≤ v) (hvT : v ≤ T) :
    Integrable (Z v) P ∧
      (∫ ω, Z v ω ∂P) - (∫ ω, Z u ω ∂P) = ∫ s in Ioc u v, (∫ ω, b s ω ∂P) ∂nnvolume := by
  have := hB.isProbabilityMeasure
  let σT : ι → ℝ≥0 → Ω → ℝ := fun i s ω ↦ if s ≤ T then σ i s ω else 0
  have hM_int (t : ℝ≥0) : Integrable (indepMultiIto hB σT t) P :=
    (hB.memLp_indepMultiIto hc hσ_bi t).integrable one_le_two
  have hM_zero (t : ℝ≥0) : ∫ ω, indepMultiIto hB σT t ω ∂P = 0 :=
    hB.integral_indepMultiIto_eq_zero hc hσ_bi t
  have hprod_le (t : ℝ≥0) (ht : t ≤ T) :
      Integrable (Function.uncurry b) ((timeMeasure t).prod P) :=
    hb_prod.mono_measure (Measure.prod_mono (by
      rw [timeMeasure_eq_nnvolume_restrict, timeMeasure_eq_nnvolume_restrict]
      exact Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht) le_rfl) le_rfl)
  have hZ_eval (t : ℝ≥0) (ht : t ≤ T) :
      Integrable (Z t) P ∧
        ∫ ω, Z t ω ∂P =
          (∫ ω, Z 0 ω ∂P) + ∫ s in Ioc 0 t, (∫ ω, b s ω ∂P) ∂nnvolume := by
    have hbt := hprod_le t ht
    have hA_int : Integrable (fun ω ↦ ∫ s in Ioc 0 t, b s ω ∂nnvolume) P := by
      simpa only [timeMeasure_eq_nnvolume_restrict, Function.uncurry_apply_pair] using
        hbt.integral_prod_right
    have hae : Z t =ᵐ[P] fun ω ↦
        Z 0 ω + indepMultiIto hB σT t ω + ∫ s in Ioc 0 t, b s ω ∂nnvolume := by
      filter_upwards [hZ, hB.multiLocalItoIntegral_eq_indepMultiIto_on_Iic hc hσ hσ_bi]
        with ω hZω hMω
      rw [hZω t ht, hMω t ht, integral_Iic_eq_Ioc]
    have hZM_int : Integrable (fun ω ↦ Z 0 ω + indepMultiIto hB σT t ω) P :=
      hZ0_int.add (hM_int t)
    have hsum_int : Integrable (fun ω ↦
        Z 0 ω + indepMultiIto hB σT t ω + ∫ s in Ioc 0 t, b s ω ∂nnvolume) P :=
      hZM_int.add hA_int
    refine ⟨hsum_int.congr hae.symm, ?_⟩
    have hfub : ∫ ω, (∫ s in Ioc 0 t, b s ω ∂nnvolume) ∂P =
        ∫ s in Ioc 0 t, (∫ ω, b s ω ∂P) ∂nnvolume := by
      have heq := (integral_prod_symm (Function.uncurry b) hbt).symm.trans
        (integral_prod (Function.uncurry b) hbt)
      simpa only [timeMeasure_eq_nnvolume_restrict, Function.uncurry_apply_pair] using heq
    rw [integral_congr_ae hae, integral_add hZM_int hA_int,
      integral_add hZ0_int (hM_int t), hM_zero t, add_zero, hfub]
  obtain ⟨hZv_int, hZv_eq⟩ := hZ_eval v hvT
  obtain ⟨_, hZu_eq⟩ := hZ_eval u (huv.trans hvT)
  have hEb_int : IntegrableOn (fun s ↦ ∫ ω, b s ω ∂P) (Ioc 0 T) nnvolume := by
    simpa only [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict, Function.uncurry_apply_pair] using
      hb_prod.integral_prod_left
  have hsplit : ∫ s in Ioc 0 v, (∫ ω, b s ω ∂P) ∂nnvolume =
      (∫ s in Ioc 0 u, (∫ ω, b s ω ∂P) ∂nnvolume) +
      ∫ s in Ioc u v, (∫ ω, b s ω ∂P) ∂nnvolume := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc zero_le huv,
      setIntegral_union
        (Set.disjoint_left.mpr fun _ (h1 : _ ∈ Ioc 0 u) (h2 : _ ∈ Ioc u v) ↦ h1.2.not_gt h2.1)
        measurableSet_Ioc
        (hEb_int.mono_set (Set.Ioc_subset_Ioc_right (huv.trans hvT)))
        (hEb_int.mono_set (Set.Ioc_subset_Ioc zero_le hvT))]
  refine ⟨hZv_int, ?_⟩
  rw [hZv_eq, hZu_eq, hsplit]; ring

/-- Specialization of `integral_multiLocal_sub_eq` to increments starting at `u = 0`. -/
theorem integral_multiLocal_sub_zero_eq {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {Z b : ℝ≥0 → Ω → ℝ} {σ : ι → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hσ : ∀ i, LocallyBrownianIntegrable ℱ P (σ i))
    (hσ_bi : ∀ i, BrownianIntegrable ℱ P (fun u ω ↦ if u ≤ T then σ i u ω else 0))
    (hZ0_int : Integrable (Z 0) P)
    (hb_prod : Integrable (Function.uncurry b) ((timeMeasure T).prod P))
    (hZ : ∀ᵐ ω ∂P, ∀ t ≤ T,
      Z t ω = Z 0 ω + multiLocalItoIntegral hB σ t ω + ∫ s in Iic t, b s ω ∂nnvolume)
    {t : ℝ≥0} (htT : t ≤ T) :
    Integrable (Z t) P ∧
      (∫ ω, Z t ω ∂P) - (∫ ω, Z 0 ω ∂P) = ∫ s in Ioc 0 t, (∫ ω, b s ω ∂P) ∂nnvolume :=
  hB.integral_multiLocal_sub_eq hc hσ hσ_bi hZ0_int hb_prod hZ zero_le htT

/-- Real `intervalIntegral` form of `integral_multiLocal_sub_eq`:
`∫ ω, Z v ω ∂P - ∫ ω, Z u ω ∂P = ∫ s in (u : ℝ)..(v : ℝ), (∫ ω, b s.toNNReal ω ∂P)`. -/
theorem integral_multiLocal_sub_eq_intervalIntegral {ι Ω : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {Z b : ℝ≥0 → Ω → ℝ} {σ : ι → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hσ : ∀ i, LocallyBrownianIntegrable ℱ P (σ i))
    (hσ_bi : ∀ i, BrownianIntegrable ℱ P (fun u ω ↦ if u ≤ T then σ i u ω else 0))
    (hZ0_int : Integrable (Z 0) P)
    (hb_prod : Integrable (Function.uncurry b) ((timeMeasure T).prod P))
    (hZ : ∀ᵐ ω ∂P, ∀ t ≤ T,
      Z t ω = Z 0 ω + multiLocalItoIntegral hB σ t ω + ∫ s in Iic t, b s ω ∂nnvolume)
    {u v : ℝ≥0} (huv : u ≤ v) (hvT : v ≤ T) :
    Integrable (Z v) P ∧
      (∫ ω, Z v ω ∂P) - (∫ ω, Z u ω ∂P) =
        ∫ s in (u : ℝ)..(v : ℝ), (∫ ω, b s.toNNReal ω ∂P) := by
  obtain ⟨hint, heq⟩ := hB.integral_multiLocal_sub_eq hc hσ hσ_bi hZ0_int hb_prod hZ huv hvT
  exact ⟨hint, heq.trans (integral_Ioc_eq_intervalIntegral huv)⟩

/-- **Expectation increment identity for finite separable products `∏ i ∈ s, g i (X i t)`**:
combines `ito_finsetProd_comp_contDiff` with `integral_multiLocal_sub_eq`. -/
theorem integral_finsetProd_comp_contDiff_sub_eq {ι Ω : Type*} [Finite ι] [DecidableEq ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (s : Finset ι) {X b σ : ι → ℝ≥0 → Ω → ℝ} {g : ι → ℝ → ℝ} {T : ℝ≥0}
    (hg : ∀ i, ContDiff ℝ 2 (g i))
    (hX_pred : ∀ i, IsStronglyPredictable ℱ (X i))
    (hX_cont : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ X i t ω))
    (hσ : ∀ i, LocallyBrownianIntegrable ℱ P (σ i))
    (hb : ∀ i, ∀ᵐ ω ∂P, IntegrableOn (fun u ↦ b i u ω) (Iic T) nnvolume)
    (hX : ∀ i, ∀ᵐ ω ∂P, ∀ t ≤ T,
      X i t ω = X i 0 ω + (hB.coord_isFilteredPreBrownianReal i).localItoIntegral (σ i) t ω +
        ∫ u in Iic t, b i u ω ∂nnvolume)
    (hσ_bi : ∀ i, BrownianIntegrable ℱ P (fun u ω ↦ if u ≤ T then
      (if i ∈ s then
        (∏ j ∈ s.erase i, g j (X j u ω)) * deriv (g i) (X i u ω) * σ i u ω else 0) else 0))
    (h0_int : Integrable (fun ω ↦ ∏ i ∈ s, g i (X i 0 ω)) P)
    (hd_prod : Integrable (Function.uncurry fun u ω ↦
      ∑ i ∈ s, (∏ j ∈ s.erase i, g j (X j u ω)) *
        (deriv (g i) (X i u ω) * b i u ω +
          (1 / 2) * deriv (deriv (g i)) (X i u ω) * (σ i u ω) ^ 2))
      ((timeMeasure T).prod P))
    {u v : ℝ≥0} (huv : u ≤ v) (hvT : v ≤ T) :
    Integrable (fun ω ↦ ∏ i ∈ s, g i (X i v ω)) P ∧
      (∫ ω, (∏ i ∈ s, g i (X i v ω)) ∂P) - (∫ ω, (∏ i ∈ s, g i (X i u ω)) ∂P) =
        ∫ r in Ioc u v, (∫ ω, ∑ i ∈ s, (∏ j ∈ s.erase i, g j (X j r ω)) *
          (deriv (g i) (X i r ω) * b i r ω +
            (1 / 2) * deriv (deriv (g i)) (X i r ω) * (σ i r ω) ^ 2) ∂P) ∂nnvolume := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hZ : ∀ᵐ ω ∂P, ∀ t ≤ T,
      (∏ i ∈ s, g i (X i t ω)) = (∏ i ∈ s, g i (X i 0 ω)) +
        multiLocalItoIntegral hB
          (fun i r ω' ↦ if i ∈ s then
            (∏ j ∈ s.erase i, g j (X j r ω')) * deriv (g i) (X i r ω') * σ i r ω' else 0) t ω +
        ∫ r in Iic t, ∑ i ∈ s, (∏ j ∈ s.erase i, g j (X j r ω)) *
          (deriv (g i) (X i r ω) * b i r ω +
            (1 / 2) * deriv (deriv (g i)) (X i r ω) * (σ i r ω) ^ 2) ∂nnvolume :=
    (hB.ito_finsetProd_comp_contDiff hc s hg hX_pred hX_cont hσ hb hX).mono
      fun ω hω t ht ↦ by linarith [hω t ht]
  exact hB.integral_multiLocal_sub_eq hc
    (locallyBrownianIntegrable_finsetProd_deriv_mul hg hX_pred hX_cont hσ s)
    hσ_bi h0_int hd_prod hZ huv hvT

private lemma sum_sq_multiLocal_decomp {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {X b σ : ι → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hX_pred : ∀ i, IsStronglyPredictable ℱ (X i))
    (hX_cont : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ X i t ω))
    (hσ : ∀ i, LocallyBrownianIntegrable ℱ P (σ i))
    (hb : ∀ i, ∀ᵐ ω ∂P, IntegrableOn (fun u ↦ b i u ω) (Iic T) nnvolume)
    (hX : ∀ i, ∀ᵐ ω ∂P, ∀ t ≤ T,
      X i t ω = X i 0 ω + (hB.coord_isFilteredPreBrownianReal i).localItoIntegral (σ i) t ω +
        ∫ u in Iic t, b i u ω ∂nnvolume) :
    (∀ i, LocallyBrownianIntegrable ℱ P (fun r ω ↦ 2 * X i r ω * σ i r ω)) ∧
      (∀ᵐ ω ∂P, ∀ t ≤ T,
        (∑ i : ι, (X i t ω) ^ 2) = (∑ i : ι, (X i 0 ω) ^ 2) +
          multiLocalItoIntegral hB (fun i r ω' ↦ 2 * X i r ω' * σ i r ω') t ω +
          ∫ r in Iic t, (∑ i : ι, (2 * X i r ω * b i r ω + (σ i r ω) ^ 2)) ∂nnvolume) := by
  classical
  have h2Xσ_loc (i : ι) : LocallyBrownianIntegrable ℱ P (fun r ω ↦ 2 * X i r ω * σ i r ω) := by
    rw [show (fun r ω ↦ 2 * X i r ω * σ i r ω) = fun r ω ↦ 2 * (X i r ω * σ i r ω) by ext; ring]
    exact ((hσ i).mul_continuous_predictable (hX_pred i) (hX_cont i)).const_mul 2
  have hsq_coord (i : ι) : ∀ᵐ ω ∂P, ∀ t ≤ T,
      (X i t ω) ^ 2 - (X i 0 ω) ^ 2 =
        (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
          (fun r ω' ↦ 2 * X i r ω' * σ i r ω') t ω +
        ∫ r in Iic t, (2 * X i r ω * b i r ω + (σ i r ω) ^ 2) ∂nnvolume := by
    have hsq := (hB.coord_isFilteredPreBrownianReal i).ito_formula_contDiff_predictable
      (hc i) (f := fun x : ℝ ↦ x ^ 2) (contDiff_id.pow 2) (hX_pred i) (hX_cont i) (hσ i) (hb i)
      (hX i)
    have hd1 : deriv (fun x : ℝ ↦ x ^ 2) = fun x ↦ 2 * x := by ext x; simp [mul_comm]
    have hd2 : deriv (deriv (fun x : ℝ ↦ x ^ 2)) = fun _ ↦ (2 : ℝ) := by rw [hd1]; ext x; simp
    filter_upwards [hsq] with ω hω t ht
    have ht' := hω t ht; rw [hd2, hd1] at ht'
    simpa only [show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul] using ht'
  refine ⟨h2Xσ_loc, ?_⟩
  filter_upwards [ae_all_iff.mpr hsq_coord, ae_all_iff.mpr hX_cont, ae_all_iff.mpr hb,
    ae_all_iff.mpr fun i ↦ (hσ i).ae_integrableOn_sq] with ω hsqω hcω hbω hσsq t ht
  have hint_i (i : ι) :
      IntegrableOn (fun r ↦ 2 * X i r ω * b i r ω + (σ i r ω) ^ 2) (Iic t) nnvolume :=
    ((integrableOn_mul_continuousOn_Iic (continuous_const.mul (hcω i)).continuousOn (hbω i)).add
      ((integrableOn_Iic_iff_Ioc T).mpr (hσsq i T))).mono_set (Iic_subset_Iic.mpr ht)
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint_i i, multiLocalItoIntegral_apply]
  have hsum : (∑ i : ι, (X i t ω) ^ 2) - (∑ i : ι, (X i 0 ω) ^ 2) =
      ∑ i : ι, ((hB.coord_isFilteredPreBrownianReal i).localItoIntegral
          (fun r ω' ↦ 2 * X i r ω' * σ i r ω') t ω +
        ∫ r in Iic t, (2 * X i r ω * b i r ω + (σ i r ω) ^ 2) ∂nnvolume) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ hsqω i t ht
  rw [Finset.sum_add_distrib] at hsum; linarith

/-- **Expectation increment identity for the sum of squares `S t = ∑ i, (X i t) ^ 2`**:
applies the 1D `C²` Itô formula to each coordinate `X i` driven by `B i` and averages via
`integral_multiLocal_sub_eq`. -/
theorem integral_sum_sq_sub_eq {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {X b σ : ι → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hX_pred : ∀ i, IsStronglyPredictable ℱ (X i))
    (hX_cont : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ X i t ω))
    (hσ : ∀ i, LocallyBrownianIntegrable ℱ P (σ i))
    (hb : ∀ i, ∀ᵐ ω ∂P, IntegrableOn (fun u ↦ b i u ω) (Iic T) nnvolume)
    (hX : ∀ i, ∀ᵐ ω ∂P, ∀ t ≤ T,
      X i t ω = X i 0 ω + (hB.coord_isFilteredPreBrownianReal i).localItoIntegral (σ i) t ω +
        ∫ u in Iic t, b i u ω ∂nnvolume)
    (hσ_bi : ∀ i, BrownianIntegrable ℱ P (fun u ω ↦ if u ≤ T then 2 * X i u ω * σ i u ω else 0))
    (h0_int : Integrable (fun ω ↦ ∑ i : ι, (X i 0 ω) ^ 2) P)
    (hd_prod : Integrable (Function.uncurry fun u ω ↦
      ∑ i : ι, (2 * X i u ω * b i u ω + (σ i u ω) ^ 2)) ((timeMeasure T).prod P))
    {u v : ℝ≥0} (huv : u ≤ v) (hvT : v ≤ T) :
    Integrable (fun ω ↦ ∑ i : ι, (X i v ω) ^ 2) P ∧
      (∫ ω, (∑ i : ι, (X i v ω) ^ 2) ∂P) - (∫ ω, (∑ i : ι, (X i u ω) ^ 2) ∂P) =
        ∫ r in Ioc u v, (∫ ω, ∑ i : ι, (2 * X i r ω * b i r ω + (σ i r ω) ^ 2) ∂P) ∂nnvolume := by
  obtain ⟨h2Xσ_loc, hS_eq⟩ := sum_sq_multiLocal_decomp hB hc hX_pred hX_cont hσ hb hX
  exact hB.integral_multiLocal_sub_eq hc h2Xσ_loc hσ_bi h0_int hd_prod hS_eq huv hvT

/-- **Expectation increment identity for `(∑ i, (X i t) ^ 2) ^ 2`**:
applies `ito_sq_multiLocal` to `S t = ∑ i, (X i t) ^ 2` and averages via
`integral_multiLocal_sub_eq`. -/
theorem integral_sum_sq_sq_sub_eq {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {X b σ : ι → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hX_pred : ∀ i, IsStronglyPredictable ℱ (X i))
    (hX_cont : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ X i t ω))
    (hσ : ∀ i, LocallyBrownianIntegrable ℱ P (σ i))
    (hb : ∀ i, ∀ᵐ ω ∂P, IntegrableOn (fun u ↦ b i u ω) (Iic T) nnvolume)
    (hX : ∀ i, ∀ᵐ ω ∂P, ∀ t ≤ T,
      X i t ω = X i 0 ω + (hB.coord_isFilteredPreBrownianReal i).localItoIntegral (σ i) t ω +
        ∫ u in Iic t, b i u ω ∂nnvolume)
    (hσ_bi : ∀ i, BrownianIntegrable ℱ P (fun u ω ↦ if u ≤ T then
      4 * (∑ j : ι, (X j u ω) ^ 2) * X i u ω * σ i u ω else 0))
    (h0_int : Integrable (fun ω ↦ (∑ i : ι, (X i 0 ω) ^ 2) ^ 2) P)
    (hd_prod : Integrable (Function.uncurry fun u ω ↦
      2 * (∑ j : ι, (X j u ω) ^ 2) * (∑ i : ι, (2 * X i u ω * b i u ω + (σ i u ω) ^ 2)) +
      4 * ∑ i : ι, (X i u ω) ^ 2 * (σ i u ω) ^ 2) ((timeMeasure T).prod P))
    {u v : ℝ≥0} (huv : u ≤ v) (hvT : v ≤ T) :
    Integrable (fun ω ↦ (∑ i : ι, (X i v ω) ^ 2) ^ 2) P ∧
      (∫ ω, (∑ i : ι, (X i v ω) ^ 2) ^ 2 ∂P) - (∫ ω, (∑ i : ι, (X i u ω) ^ 2) ^ 2 ∂P) =
        ∫ r in Ioc u v, (∫ ω,
          (2 * (∑ j : ι, (X j r ω) ^ 2) * (∑ i : ι, (2 * X i r ω * b i r ω + (σ i r ω) ^ 2)) +
          4 * ∑ i : ι, (X i r ω) ^ 2 * (σ i r ω) ^ 2) ∂P) ∂nnvolume := by
  let S : ℝ≥0 → Ω → ℝ := fun t ω ↦ ∑ i : ι, (X i t ω) ^ 2
  let bS : ℝ≥0 → Ω → ℝ := fun r ω ↦ ∑ i : ι, (2 * X i r ω * b i r ω + (σ i r ω) ^ 2)
  let σS : ι → ℝ≥0 → Ω → ℝ := fun i r ω ↦ 2 * X i r ω * σ i r ω
  obtain ⟨hσS, hS_eq⟩ := sum_sq_multiLocal_decomp hB hc hX_pred hX_cont hσ hb hX
  have hS_pred : IsStronglyPredictable ℱ S := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    change StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ ∑ i : ι, (X i p.1 p.2) ^ 2)
    exact Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦ (hX_pred i).pow 2
  have hS_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ S t ω) := by
    filter_upwards [ae_all_iff.mpr hX_cont] with ω hcω
    exact continuous_finsetSum Finset.univ fun i _ ↦ (hcω i).pow 2
  have hbS : ∀ᵐ ω ∂P, IntegrableOn (fun r ↦ bS r ω) (Iic T) nnvolume := by
    filter_upwards [ae_all_iff.mpr hX_cont, ae_all_iff.mpr hb,
      ae_all_iff.mpr fun i ↦ (hσ i).ae_integrableOn_sq] with ω hcω hbω hσsq
    exact integrable_finsetSum Finset.univ fun i _ ↦
      (integrableOn_mul_continuousOn_Iic (continuous_const.mul (hcω i)).continuousOn (hbω i)).add
        ((integrableOn_Iic_iff_Ioc T).mpr (hσsq i T))
  have hS2 := hB.ito_sq_multiLocal hc hS_pred hS_cont hσS hbS hS_eq
  have hdiff_rew : (fun i r ω' ↦ 2 * S r ω' * σS i r ω') =
      fun i r ω' ↦ 4 * (∑ j : ι, (X j r ω') ^ 2) * X i r ω' * σ i r ω' := by
    ext i r ω'; dsimp only [S, σS]; ring
  have hdrift_rew (r : ℝ≥0) (ω : Ω) :
      2 * S r ω * bS r ω + ∑ i : ι, (σS i r ω) ^ 2 =
        2 * (∑ j : ι, (X j r ω) ^ 2) * (∑ i : ι, (2 * X i r ω * b i r ω + (σ i r ω) ^ 2)) +
        4 * ∑ i : ι, (X i r ω) ^ 2 * (σ i r ω) ^ 2 := by
    dsimp only [S, bS, σS]
    congr 1; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hσ2_loc (i : ι) :
      LocallyBrownianIntegrable ℱ P
        (fun r ω ↦ 4 * (∑ j : ι, (X j r ω) ^ 2) * X i r ω * σ i r ω) := by
    have heq : (fun r ω ↦ 4 * (∑ j : ι, (X j r ω) ^ 2) * X i r ω * σ i r ω) =
        fun r ω ↦ 2 * (S r ω * σS i r ω) := by ext r ω; dsimp only [S, σS]; ring
    rw [heq]; exact ((hσS i).mul_continuous_predictable hS_pred hS_cont).const_mul 2
  have hS2_eq : ∀ᵐ ω ∂P, ∀ t ≤ T,
      (∑ i : ι, (X i t ω) ^ 2) ^ 2 = (∑ i : ι, (X i 0 ω) ^ 2) ^ 2 +
        multiLocalItoIntegral hB
          (fun i r ω' ↦ 4 * (∑ j : ι, (X j r ω') ^ 2) * X i r ω' * σ i r ω') t ω +
        ∫ r in Iic t,
          (2 * (∑ j : ι, (X j r ω) ^ 2) * (∑ i : ι, (2 * X i r ω * b i r ω + (σ i r ω) ^ 2)) +
          4 * ∑ i : ι, (X i r ω) ^ 2 * (σ i r ω) ^ 2) ∂nnvolume := by
    filter_upwards [hS2] with ω hω t ht
    have ht' := hω t ht
    rw [hdiff_rew] at ht'
    have hint_eq : ∫ r in Iic t, (2 * S r ω * bS r ω + ∑ i : ι, (σS i r ω) ^ 2) ∂nnvolume =
        ∫ r in Iic t,
          (2 * (∑ j : ι, (X j r ω) ^ 2) * (∑ i : ι, (2 * X i r ω * b i r ω + (σ i r ω) ^ 2)) +
          4 * ∑ i : ι, (X i r ω) ^ 2 * (σ i r ω) ^ 2) ∂nnvolume :=
      setIntegral_congr_fun measurableSet_Iic fun r _ ↦ hdrift_rew r ω
    rw [hint_eq] at ht'
    dsimp only [S] at ht'; linarith
  exact hB.integral_multiLocal_sub_eq hc hσ2_loc hσ_bi h0_int hd_prod hS2_eq huv hvT

end ExpectationIdentities

end ProbabilityTheory.IsFilteredIndepPreBrownian

end
end
