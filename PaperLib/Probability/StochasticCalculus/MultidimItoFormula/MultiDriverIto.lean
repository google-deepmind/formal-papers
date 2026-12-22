module

public import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.OneDimIto
public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.VectorIto
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.ProductIto
import PaperLib.Probability.StochasticCalculus.StieltjesIntegral.ProcessIntegral
import TauCeti.Algebra.BigOperators.Fin

/-!
# One-Dimensional `C²` Itô Formula and Time-Scaling Product Rule for Multi-Driver Semimartingales

Stochastic calculus for scalar continuous Brownian semimartingales driven by a finite family of
mutually independent filtered Brownian motions
`hB : ProbabilityTheory.IsFilteredIndepPreBrownian ℱ B P` (`ι : Type*` `[Fintype ι]`) on a raw
filtration `ℱ` without right-continuity or null-completion hypotheses:

1. **Deterministic-multiplier local Brownian integrability**:
   `locallyBrownianIntegrable_mul_continuous` and `locallyBrownianIntegrable_mul_continuousOn`.
2. **One-dimensional `C²(ℝ)` Itô formulas (`ContDiff ℝ 2 f`)**:
   simultaneous `P`-almost-sure identities for finite horizons (`ito_formula_contDiff`,
   `ito_formula_contDiff_predictable`) and all nonnegative times (`ito_formula_contDiff_all_time`,
   `ito_formula_contDiff_predictable_all_time`), with quadratic-variation drift
   `(1 / 2) * f''(X_s) * ∑ i, (σ_i(s))²`.
3. **Deterministic absolutely continuous time-scaling product rule and integrating factors**:
   `mul_ac_semimartingale`, `mul_ac_semimartingale_all_time`, `exp_integral_mul_semimartingale`,
   and `exp_integral_mul_semimartingale_all_time`.
4. **Concrete non-vacuity witness on product Wiener space**:
   `exists_multiWiener_ito_formula_exp` on `MultiWienerSpace (Fin 2)`.

## Main declarations

* `ProbabilityTheory.locallyBrownianIntegrable_mul_continuous`,
  `ProbabilityTheory.locallyBrownianIntegrable_mul_continuousOn`.
* `ProbabilityTheory.IsFilteredIndepPreBrownian.ito_formula_contDiff`,
  `ProbabilityTheory.IsFilteredIndepPreBrownian.ito_formula_contDiff_predictable`,
  `ProbabilityTheory.IsFilteredIndepPreBrownian.ito_formula_contDiff_all_time`,
  `ProbabilityTheory.IsFilteredIndepPreBrownian.ito_formula_contDiff_predictable_all_time`.
* `ProbabilityTheory.IsFilteredIndepPreBrownian.mul_ac_semimartingale`,
  `ProbabilityTheory.IsFilteredIndepPreBrownian.mul_ac_semimartingale_all_time`,
  `ProbabilityTheory.IsFilteredIndepPreBrownian.exp_integral_mul_semimartingale`,
  `ProbabilityTheory.IsFilteredIndepPreBrownian.exp_integral_mul_semimartingale_all_time`.
* `ProbabilityTheory.exists_multiWiener_ito_formula_exp`.

## References

* Saber Jafarpour, Zishun Liu, Yongxin Chen, *Probabilistic Reachability Analysis of Stochastic
  Control Systems*, arXiv:2407.12225 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### Section 1: Deterministic multipliers and multi-driver congruence -/

section MultiplierAndCongruence

private lemma nnvolume_restrict_Iic_eq_Ioc (t : ℝ≥0) :
    nnvolume.restrict (Iic t) = nnvolume.restrict (Ioc 0 t) := by
  rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl

private lemma integral_Iic_eq_Ioc {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    ∫ s in Iic t, f s ∂nnvolume = ∫ s in Ioc 0 t, f s ∂nnvolume := by
  rw [nnvolume_restrict_Iic_eq_Ioc]

private lemma integrableOn_Iic_iff_Ioc {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    IntegrableOn f (Iic t) nnvolume ↔ IntegrableOn f (Ioc 0 t) nnvolume := by
  simp only [IntegrableOn, nnvolume_restrict_Iic_eq_Ioc]

/-- Multiplying a `LocallyBrownianIntegrable` integrand `σ` by a globally continuous deterministic
function `α : ℝ≥0 → ℝ` preserves `LocallyBrownianIntegrable` on any raw filtration `ℱ`. -/
theorem locallyBrownianIntegrable_mul_continuous
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {α : ℝ≥0 → ℝ} {σ : ℝ≥0 → Ω → ℝ} (hα : Continuous α)
    (hσ : LocallyBrownianIntegrable ℱ P σ) :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ α s * σ s ω) :=
  hσ.mul_continuous_adapted (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ hα)

/-- Multiplying a `LocallyBrownianIntegrable` integrand `σ` by a deterministic function `α`
continuous on `Iic T` and truncated via `(Iic T).indicator` preserves
`LocallyBrownianIntegrable` on any raw filtration `ℱ`. -/
theorem locallyBrownianIntegrable_mul_continuousOn
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {α : ℝ≥0 → ℝ} {σ : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} (hα : ContinuousOn α (Iic T))
    (hσ : LocallyBrownianIntegrable ℱ P σ) :
    LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ (Iic T).indicator (fun u ↦ α u * σ u ω) s) := by
  have hcl : Continuous (fun s : ℝ≥0 ↦ α (min s T)) :=
    hα.comp_continuous (continuous_id.min continuous_const) fun s ↦ min_le_right s T
  have hcl_pred : IsStronglyPredictable ℱ (fun s (_ : Ω) ↦ α (min s T)) :=
    (show StronglyAdapted ℱ (fun s (_ : Ω) ↦ α (min s T)) from fun _ ↦ stronglyMeasurable_const)
      |>.isStronglyPredictable_of_continuous fun _ ↦ hcl
  have hIic_set : MeasurableSet[ℱ.predictable] (Iic T ×ˢ (Set.univ : Set Ω)) := by
    have heq : (Iic T : Set ℝ≥0) ×ˢ (Set.univ : Set Ω) =
        ({0} ×ˢ (Set.univ : Set Ω)) ∪ (Ioc 0 T ×ˢ (Set.univ : Set Ω)) := by
      ext ⟨s, _⟩
      simp only [Set.mem_prod, Set.mem_Iic, Set.mem_univ, and_true, Set.mem_union,
        Set.mem_singleton_iff, Set.mem_Ioc]
      exact ⟨fun h ↦ (eq_or_lt_of_le (zero_le : 0 ≤ s)).imp Eq.symm fun h0 ↦ ⟨h0, h⟩,
        fun h ↦ h.elim (fun h0 ↦ h0 ▸ zero_le) fun h1 ↦ h1.2⟩
    rw [heq]
    exact (measurableSet_predictable_singleton_bot_prod MeasurableSet.univ).union
      (measurableSet_predictable_Ioc_prod 0 T MeasurableSet.univ)
  let g (s : ℝ≥0) (_ : Ω) : ℝ := (Iic T).indicator α s
  have hg_pred : IsStronglyPredictable ℱ g := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hg_eq : Function.uncurry g =
        (Iic T ×ˢ (Set.univ : Set Ω)).indicator (fun p : ℝ≥0 × Ω ↦ α (min p.1 T)) := by
      ext ⟨s, ω⟩; by_cases hs : s ≤ T <;> simp [Function.uncurry, g, hs]
    change StronglyMeasurable[ℱ.predictable] (Function.uncurry g)
    rw [hg_eq]; exact hcl_pred.indicator hIic_set
  have hprod_eq : (fun s ω ↦ (Iic T).indicator (fun u ↦ α u * σ u ω) s) =
      fun s ω ↦ g s ω * σ s ω := by
    ext s ω; by_cases hs : s ≤ T <;> simp [g, hs]
  rw [hprod_eq]; refine ⟨hg_pred.mul hσ.isStronglyPredictable, ?_⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    (hα.mono fun _ hs ↦ hs.2)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, zero_le⟩)
  filter_upwards [hσ.ae_memLp] with ω hσlp S
  rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← nnvolume_def]
  have hmem' : MemLp (fun s ↦ σ s ω) 2 (nnvolume.restrict (Ioc 0 S)) := by
    simpa only [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← nnvolume_def]
      using hσlp S
  refine (hmem'.const_mul C).mono
    (((hg_pred.mul hσ.isStronglyPredictable).mono ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono fun s _ ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hC0]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  dsimp only [g]; by_cases hs : s ≤ T
  · rw [indicator_of_mem (show s ∈ Iic T from hs)]
    simpa [Real.norm_eq_abs] using hC s ⟨zero_le, hs⟩
  · rw [indicator_of_notMem (show s ∉ Iic T from hs), abs_zero]; exact hC0

private lemma integrableOn_mul_continuousOn {g b : ℝ≥0 → ℝ} {t : ℝ≥0}
    (hg : ContinuousOn g (Icc 0 t)) (hb : IntegrableOn b (Iic t) nnvolume) :
    IntegrableOn (fun s ↦ g s * b s) (Iic t) nnvolume := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hsm : AEStronglyMeasurable g (nnvolume.restrict (Iic t)) :=
    (hg.mono fun _ hs ↦ ⟨zero_le, hs⟩).aestronglyMeasurable measurableSet_Iic
  refine (hb.norm.const_mul C).mono' (hsm.mul hb.aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_Iic).mono fun s hs ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right
    (by simpa [Real.norm_eq_abs] using hC s ⟨zero_le, hs⟩) (abs_nonneg _)

end MultiplierAndCongruence

/-! ### Section 2: One-dimensional `C²` Itô formulas for multi-driver semimartingales -/

namespace IsFilteredIndepPreBrownian

section MultiDriverIto

private lemma ae_continuousOn_ito_rhs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M d : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω))
    (hd : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ d s ω) (Iic T) nnvolume) :
    ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ M t ω + ∫ s in Iic t, d s ω ∂nnvolume) (Icc 0 T) := by
  filter_upwards [hMc, hd] with ω hcM hdω
  have h := (continuousOn_and_boundedVariationOn_integral_Ioc
    ((integrableOn_Iic_iff_Ioc T).mp hdω)).1
  exact hcM.continuousOn.add (h.congr fun t ht ↦ by
    dsimp only; rw [min_eq_left ht.2, integral_Iic_eq_Ioc])

private lemma exists_common_localizing_brownianIntegrable
    {ι Ω : Type*} [Finite ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝒢 : Filtration ℝ≥0 mΩ} {σ : ι → ℝ≥0 → Ω → ℝ}
    (hσ : ∀ i, LocallyBrownianIntegrable 𝒢 P (σ i)) :
    ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence 𝒢 τ P ∧
      ∀ R i, BrownianIntegrable 𝒢 P
        (fun s ω ↦ if (s : WithTop ℝ≥0) ≤ τ R ω then σ i s ω else 0) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  choose τi hτi_loc hτi_mono _ hτi_bi using fun i ↦
    (hσ i).exists_isLocalizingSequence_brownianIntegrable
  let τ : ℕ → Ω → WithTop ℝ≥0 := fun R ω ↦ Finset.univ.inf fun i : ι ↦ τi i R ω
  have hlt_inf {R : ℕ} {ω : Ω} {a : WithTop ℝ≥0} :
      a < τ R ω ↔ a < ⊤ ∧ ∀ i : ι, a < τi i R ω := by
    by_cases ha : a = ⊤
    · subst ha; simp [not_top_lt]
    · simp only [ha, lt_top_iff_ne_top, ne_eq, not_false_eq_true, true_and]
      refine ⟨fun h i ↦ h.trans_le (Finset.inf_le (Finset.mem_univ i)), fun h ↦ ?_⟩
      by_cases hne : (Finset.univ : Finset ι).Nonempty
      · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ (fun i ↦ τi i R ω) hne
        have hinf : τ R ω = τi i₀ R ω :=
          le_antisymm (Finset.inf_le (Finset.mem_univ i₀))
            (Finset.le_inf fun i _ ↦ hi₀ i (Finset.mem_univ i))
        exact hinf.symm ▸ h i₀
      · have hempty : (Finset.univ : Finset ι) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        dsimp only [τ]; rw [hempty, Finset.inf_empty]; exact lt_top_iff_ne_top.mpr ha
  have hτ_stop (R : ℕ) : IsStoppingTime 𝒢 (τ R) := fun t ↦ by
    have heq : {ω | τ R ω ≤ (t : WithTop ℝ≥0)} =
        ⋃ i : ι, {ω | τi i R ω ≤ (t : WithTop ℝ≥0)} := by
      ext ω; simp only [mem_ofPred_eq, mem_iUnion]
      refine ⟨fun h ↦ ?_, fun ⟨i, hi⟩ ↦ (Finset.inf_le (Finset.mem_univ i)).trans hi⟩
      by_contra hno; push Not at hno
      exact (hlt_inf.mpr ⟨WithTop.coe_lt_top t, hno⟩).not_ge h
    rw [heq]; exact MeasurableSet.iUnion fun i ↦ (hτi_loc i).isStoppingTime R t
  have hτ_top : ∀ᵐ ω ∂P, Tendsto (fun R ↦ τ R ω) atTop (𝓝 ⊤) := by
    filter_upwards [ae_all_iff.mpr fun i ↦ (hτi_loc i).tendsto_top] with ω hω
    refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun _ h ↦ absurd h not_top_lt⟩
    filter_upwards [Filter.eventually_all.mpr fun i ↦ (tendsto_order.mp (hω i)).1 a ha]
      with R hR
    exact hlt_inf.mpr ⟨ha, hR⟩
  have hτ_loc : IsLocalizingSequence 𝒢 τ P :=
    ⟨⟨hτ_stop, hτ_top⟩, .of_forall fun ω _ _ hnm ↦
      Finset.le_inf fun i _ ↦ (Finset.inf_le (Finset.mem_univ i)).trans (hτi_mono i hnm ω)⟩
  refine ⟨τ, hτ_loc, fun R i ↦ ?_⟩
  have heq : (fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ τ R ω then σ i s ω else 0) =
      fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ τ R ω then
        (if (s : WithTop ℝ≥0) ≤ τi i R ω then σ i s ω else 0) else 0 := by
    ext s ω; by_cases h : (s : WithTop ℝ≥0) ≤ τ R ω
    · rw [ite_eq_left h, ite_eq_left h,
        ite_eq_left (h.trans (Finset.inf_le (f := fun j ↦ τi j R ω) (Finset.mem_univ i)))]
    · rw [ite_eq_right h, ite_eq_right h]
  rw [heq]; exact (hτi_bi i R).ite_le (hτ_stop R)

private lemma ito_formula_contDiff_fixed_time
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B σ : ι → ℝ≥0 → Ω → ℝ} {X b : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (t : ℝ≥0)
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ X s ω))
    (hσ : ∀ i, LocallyBrownianIntegrable ℱ P (σ i))
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic t) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ s ≤ t,
      X s ω = X 0 ω + multiLocalItoIntegral hB σ s ω + ∫ u in Iic s, b u ω ∂nnvolume) :
    (fun ω ↦ f (X t ω) - f (X 0 ω)) =ᵐ[P] fun ω ↦
      multiLocalItoIntegral hB
        (fun i s ω' ↦ deriv f (predictableLeftSample X s ω') * σ i s ω') t ω +
      ∫ s in Iic t, (deriv f (X s ω) * b s ω +
        (1 / 2) * deriv (deriv f) (X s ω) * (∑ i : ι, (σ i s ω) ^ 2)) ∂nnvolume := by
  classical
  have := hB.isProbabilityMeasure
  let hB' := hB.ambientNullAugmentation
  have hle := (Filtration.ambientNullAugmentation P).le_closure ℱ
  have hσ' (i : ι) := locallyBrownianIntegrable_mono hle (hσ i)
  have hdf_cont : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  have hddf_cont : Continuous (deriv (deriv f)) :=
    (show ContDiff ℝ 1 (deriv f) from (hf : ContDiff ℝ ((1 : ℕ) + 1) f).deriv').continuous_deriv
      le_rfl
  have hG_loc (i : ι) := locallyBrownianIntegrable_deriv_comp_mul hf hX_ad hX_cont (hσ i)
  have hS := hB.tendstoInMeasure_dyadic_riemannIto_multiLocal hc
    (G := fun s ω ↦ deriv f (X s ω))
    (fun s ↦ hdf_cont.measurable.comp (hX_ad s)) (hX_cont.mono fun _ h ↦ hdf_cont.comp h)
    hX_ad hσ hb hX
  have hG_pred_eq : multiLocalItoIntegral hB
      (fun i s ω' ↦ predictableLeftSample (fun u ω'' ↦ deriv f (X u ω'')) s ω' * σ i s ω') ≡ᵐ[P]
      multiLocalItoIntegral hB
        (fun i s ω' ↦ deriv f (predictableLeftSample X s ω') * σ i s ω') :=
    hB.multiLocalItoIntegral_congr_indist hc
      (fun i ↦ (hσ i).mul_continuous_predictable
        (isStronglyPredictable_predictableLeftSample (X := fun u ω ↦ deriv f (X u ω))
          fun u ↦ (hdf_cont.measurable.comp (hX_ad u)).stronglyMeasurable)
        (hX_cont.mono fun ω hcω ↦ (hdf_cont.comp hcω).congr fun s ↦ by
          dsimp only [Function.comp_apply]
          exact (predictableLeftSample_eq_of_continuous (X := fun u ω' ↦ deriv f (X u ω'))
            (hdf_cont.comp hcω) s).symm))
      (fun i ↦ (hG_loc i).isStronglyPredictable)
      fun _ _ ↦ hX_cont.mono fun ω hcω ↦ .of_forall fun s ↦ by
        rw [predictableLeftSample_eq_of_continuous (X := fun u ω' ↦ deriv f (X u ω'))
          (hdf_cont.comp hcω) s, predictableLeftSample_eq_of_continuous hcω s]
  obtain ⟨τ, hτ_loc, hτ_bi⟩ := exists_common_localizing_brownianIntegrable hσ'
  have hπ (m : ℕ) := isGridPartition_uniformNNRealGrid t m
  have hmesh : Tendsto (fun m ↦ (partitionMesh (uniformNNRealGrid t m) : ℝ)) atTop (𝓝 0) := by
    simpa only [NNReal.coe_zero] using
      NNReal.tendsto_coe.mpr (tendsto_partitionMesh_uniformNNRealGrid t)
  have hon_R (R : ℕ) : ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < τ R ω →
      f (X t ω) - f (X 0 ω) =
        multiLocalItoIntegral hB
          (fun i s ω' ↦ deriv f (predictableLeftSample X s ω') * σ i s ω') t ω +
        ∫ s in Iic t, (deriv f (X s ω) * b s ω +
          (1 / 2) * deriv (deriv f) (X s ω) * (∑ i : ι, (σ i s ω) ^ 2)) ∂nnvolume := by
    let σR (i : ι) (s : ℝ≥0) (ω : Ω) : ℝ := if (s : WithTop ℝ≥0) ≤ τ R ω then σ i s ω else 0
    have hσR_sq : ∀ᵐ ω ∂P, ∀ S : ℝ≥0,
        IntegrableOn (fun s ↦ ∑ i : ι, (σR i s ω) ^ 2) (Ioc 0 S) nnvolume := by
      filter_upwards [ae_all_iff.mpr fun i ↦
        (hτ_bi R i).locallyBrownianIntegrable.ae_integrableOn_sq] with ω hω S
      exact integrable_finsetSum Finset.univ fun i _ ↦ hω i S
    have hclip (u : ℝ≥0) (hu : u ≤ t) : TendstoInMeasure P
        (fun m ω ↦ covariationSum (fun s ↦ indepMultiIto hB' σR s ω)
          (fun s ↦ indepMultiIto hB' σR s ω) (fun j ↦ min (uniformNNRealGrid t m j) u))
        atTop (fun ω ↦ ∫ s in Ioc 0 u, (∑ i : ι, (σR i s ω) ^ 2) ∂nnvolume) := by
      refine (hB'.tendstoInMeasure_covariationSum_indepMultiIto hc (hτ_bi R)
        (fun m ↦ isGridPartition_min hu (hπ m))
        (squeeze_zero (fun _ ↦ NNReal.coe_nonneg _)
          (fun m ↦ NNReal.coe_le_coe.mpr (partitionMesh_min_le (hπ m).monotone u))
          hmesh)).congr_right ?_
      filter_upwards [ae_all_iff.mpr fun i ↦
        (hτ_bi R i).locallyBrownianIntegrable.ae_integrableOn_sq] with ω hω
      simp only [multiItoQuadVar_apply, itoQuadVar_def]
      exact (integral_finsetSum Finset.univ fun i _ ↦ hω i u).symm
    obtain ⟨φ, hφ, hqv⟩ := exists_strictMono_ae_hasPathwiseQuadVarAlong_of_tendstoInMeasure
      (M := indepMultiIto hB' σR) (g := fun s ω ↦ ∑ i : ι, (σR i s ω) ^ 2)
      (hB'.ae_continuous_indepMultiIto hc (hτ_bi R))
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      hσR_sq hπ hmesh hclip
    obtain ⟨ψ, hψ, hS_ae⟩ := (hS.comp hφ.tendsto_atTop).exists_seq_tendsto_ae
    filter_upwards [hX_cont, hb, hX,
      ae_all_iff.mpr fun i ↦ (hσ i).ae_integrableOn_sq, hqv, hS_ae,
      ae_all_iff.mpr fun i ↦
        (hB.coord_isFilteredPreBrownianReal i).localItoIntegral_ambientNullAugmentation_indist
          (hc i) (hσ i),
      ae_all_iff.mpr fun i ↦
        (hB'.coord_isFilteredPreBrownianReal i)
          |>.stoppedProcess_localItoIntegral_eq_itoIntegral_indist
            (hc i) (hσ' i) (hτ_loc.isStoppingTime R) (hτ_bi R i),
      hG_pred_eq.ae_eq_eval t]
      with ω hcX hbω hXω hσsq ⟨hgω, hqvω⟩ hSω hloc_aug hstop hGeq htτ
    have hAbv := continuousOn_and_bv_real_integral (X 0 ω) ((integrableOn_Iic_iff_Ioc t).mp hbω)
    have hqv_X : HasPathwiseQuadVarAlong (fun r ↦ X r.toNNReal ω)
        (densityStieltjes (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hgω) 0 (t : ℝ) atTop
        (fun k j ↦ (uniformNNRealGrid t (φ (ψ k)) j : ℝ)) := by
      refine hasPathwiseQuadVarAlong_congr_Icc
        ((hasPathwiseQuadVarAlong_comp_nat hqvω hψ).add_of_boundedVariationOn t.coe_nonneg
          hAbv.1 hAbv.2) fun r hr ↦ ?_
      have hr_le : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hr.2
      have hM_eq : indepMultiIto hB' σR r.toNNReal ω = multiLocalItoIntegral hB σ r.toNNReal ω := by
        simp only [indepMultiIto_apply, multiLocalItoIntegral_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hst := hstop i r.toNNReal
        rw [stoppedProcess_eq_of_le ((WithTop.coe_le_coe.mpr hr_le).trans htτ.le)] at hst
        exact hst.symm.trans (hloc_aug i r.toNNReal)
      dsimp only [Pi.add_apply]
      rw [hXω r.toNNReal hr_le, hM_eq, min_eq_left hr_le, integral_Iic_eq_Ioc]; ring
    have hpath := hqv_X.tendsto_leftItoSum_comp t.coe_nonneg hf
    rw [Real.toNNReal_coe, Real.toNNReal_zero, setIntegral_densityStieltjes_eq _ hgω t
      (h := fun r ↦ deriv (deriv f) (X r.toNNReal ω))
      ((hddf_cont.comp (hcX.comp continuous_real_toNNReal)).continuousOn)] at hpath
    have hSω' : Tendsto (fun k ↦ leftItoSum (deriv f ∘ fun r : ℝ ↦ X r.toNNReal ω)
        (fun r : ℝ ↦ X r.toNNReal ω) (fun j ↦ (uniformNNRealGrid t (φ (ψ k)) j : ℝ))) atTop
        (𝓝 (multiLocalItoIntegral hB
              (fun i s ω' ↦ deriv f (predictableLeftSample X s ω') * σ i s ω') t ω +
            ∫ s in Iic t, deriv f (X s ω) * b s ω ∂nnvolume)) := by
      rw [← hGeq]; refine hSω.congr fun k ↦ ?_
      dsimp only [Function.comp_apply]
      rw [leftItoSum_def, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Function.comp_apply, Real.toNNReal_coe, uniformNNRealGrid_apply,
        Fin.val_castSucc, Fin.val_succ]
    have heq := tendsto_nhds_unique hSω' hpath
    have hsq_eq : ∫ s in Ioc 0 t, deriv (deriv f) (X s ω) *
        (∑ i : ι, (σR i s ω) ^ 2) ∂nnvolume =
        ∫ s in Iic t, deriv (deriv f) (X s ω) * (∑ i : ι, (σ i s ω) ^ 2) ∂nnvolume := by
      rw [integral_Iic_eq_Ioc]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ congrArg _ ?_
      exact Finset.sum_congr rfl fun i _ ↦ by
        dsimp only [σR]; rw [ite_eq_left ((WithTop.coe_le_coe.mpr hs.2).trans htτ.le)]
    have hq_int : IntegrableOn (fun s ↦ ∑ i : ι, (σ i s ω) ^ 2) (Iic t) nnvolume :=
      (integrableOn_Iic_iff_Ioc t).mpr (integrable_finsetSum Finset.univ fun i _ ↦ hσsq i t)
    have hI1 := integrableOn_mul_continuousOn (g := fun s ↦ deriv f (X s ω))
      (hdf_cont.comp hcX).continuousOn hbω
    have hI2 := integrableOn_mul_continuousOn (g := fun s ↦ (1 / 2) * deriv (deriv f) (X s ω))
      ((continuousOn_const (c := (1 / 2 : ℝ))).mul (hddf_cont.comp hcX).continuousOn) hq_int
    simp_rw [Real.toNNReal_coe] at heq; rw [hsq_eq] at heq
    rw [integral_add hI1 hI2, show ∫ s in Iic t,
        (1 / 2) * deriv (deriv f) (X s ω) * (∑ i : ι, (σ i s ω) ^ 2) ∂nnvolume =
        (1 / 2) * ∫ s in Iic t, deriv (deriv f) (X s ω) * (∑ i : ι, (σ i s ω) ^ 2) ∂nnvolume by
      simp_rw [mul_assoc]; exact integral_const_mul _ _]
    linarith
  filter_upwards [hτ_loc.tendsto_top, ae_all_iff.mpr hon_R] with ω htop hR
  obtain ⟨R, hR'⟩ := (htop.eventually (eventually_gt_nhds (WithTop.coe_lt_top t))).exists
  exact hR R hR'

/-- **One-dimensional `C²` Itô formula for multi-driver continuous Brownian semimartingales**
on a raw filtration `ℱ`, simultaneous `P`-almost surely for all `t ≤ T`. -/
theorem ito_formula_contDiff
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B σ : ι → ℝ≥0 → Ω → ℝ} {X b : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {T : ℝ≥0}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hσ : ∀ i, LocallyBrownianIntegrable ℱ P (σ i))
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω = X 0 ω + multiLocalItoIntegral hB σ t ω + ∫ s in Iic t, b s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, f (X t ω) - f (X 0 ω) =
      multiLocalItoIntegral hB
        (fun i s ω' ↦ deriv f (predictableLeftSample X s ω') * σ i s ω') t ω +
      ∫ s in Iic t, (deriv f (X s ω) * b s ω +
        (1 / 2) * deriv (deriv f) (X s ω) * (∑ i : ι, (σ i s ω) ^ 2)) ∂nnvolume := by
  have hdf_cont : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  have hddf_cont : Continuous (deriv (deriv f)) :=
    (show ContDiff ℝ 1 (deriv f) from (hf : ContDiff ℝ ((1 : ℕ) + 1) f).deriv').continuous_deriv
      le_rfl
  have hG_loc (i : ι) := locallyBrownianIntegrable_deriv_comp_mul hf hX_ad hX_cont (hσ i)
  have hd_int : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ deriv f (X s ω) * b s ω +
      (1 / 2) * deriv (deriv f) (X s ω) * (∑ i : ι, (σ i s ω) ^ 2)) (Iic T) nnvolume := by
    filter_upwards [hX_cont, hb, ae_all_iff.mpr fun i ↦ (hσ i).ae_integrableOn_sq]
      with ω hcX hbω hσsq
    have hq_int : IntegrableOn (fun s ↦ ∑ i : ι, (σ i s ω) ^ 2) (Iic T) nnvolume :=
      (integrableOn_Iic_iff_Ioc T).mpr (integrable_finsetSum Finset.univ fun i _ ↦ hσsq i T)
    exact (integrableOn_mul_continuousOn (g := fun s ↦ deriv f (X s ω))
        (hdf_cont.comp hcX).continuousOn hbω).add
      (integrableOn_mul_continuousOn (g := fun s ↦ (1 / 2) * deriv (deriv f) (X s ω))
        ((continuousOn_const (c := (1 / 2 : ℝ))).mul (hddf_cont.comp hcX).continuousOn) hq_int)
  have hfix (t : ℝ≥0) (ht : t ≤ T) := ito_formula_contDiff_fixed_time hB hc hf t hX_ad hX_cont hσ
    (hb.mono fun _ h ↦ h.mono_set (Iic_subset_Iic.mpr ht))
    (hX.mono fun _ h s hs ↦ h s (hs.trans ht))
  exact ae_forall_Iic_of_rat_and_T
    (hX_cont.mono fun _ h ↦ ((hf.continuous.comp h).sub continuous_const).continuousOn)
    (ae_continuousOn_ito_rhs (hB.ae_continuous_multiLocalItoIntegral hc hG_loc) hd_int)
    (hfix T le_rfl) (hfix 0 zero_le) fun q hq ↦ hfix ⟨q, hq.1⟩ (NNReal.coe_le_coe.mp hq.2)

/-- Strongly predictable specialization of `ito_formula_contDiff` where `deriv f (X s ω')`
appears directly inside `multiLocalItoIntegral hB`. -/
theorem ito_formula_contDiff_predictable
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B σ : ι → ℝ≥0 → Ω → ℝ} {X b : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {T : ℝ≥0}
    (hX_pred : IsStronglyPredictable ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hσ : ∀ i, LocallyBrownianIntegrable ℱ P (σ i))
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω = X 0 ω + multiLocalItoIntegral hB σ t ω + ∫ s in Iic t, b s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, f (X t ω) - f (X 0 ω) =
      multiLocalItoIntegral hB (fun i s ω' ↦ deriv f (X s ω') * σ i s ω') t ω +
      ∫ s in Iic t, (deriv f (X s ω) * b s ω +
        (1 / 2) * deriv (deriv f) (X s ω) * (∑ i : ι, (σ i s ω) ^ 2)) ∂nnvolume := by
  have hdf_pred (i : ι) : IsStronglyPredictable ℱ (fun s ω ↦ deriv f (X s ω) * σ i s ω) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact ((hf.continuous_deriv (by norm_num)).stronglyMeasurable.comp_measurable
      hX_pred.measurable).mul (hσ i).isStronglyPredictable
  have hcongr := hB.multiLocalItoIntegral_congr_indist hc
    (fun i ↦ locallyBrownianIntegrable_deriv_comp_mul hf
      (fun t ↦ (hX_pred.stronglyAdapted t).measurable) hX_cont (hσ i))
    hdf_pred fun _ _ ↦ hX_cont.mono fun _ hcω ↦ .of_forall fun s ↦ by
      rw [predictableLeftSample_eq_of_continuous hcω s]
  filter_upwards [hB.ito_formula_contDiff hc hf (fun t ↦ (hX_pred.stronglyAdapted t).measurable)
    hX_cont hσ hb hX, hcongr] with ω hito heq t ht
  rw [← heq t]; exact hito t ht

/-- Global all-time one-dimensional `C²` Itô formula (`∀ᵐ ω ∂P, ∀ t : ℝ≥0, ...`) for
multi-driver continuous Brownian semimartingales. -/
theorem ito_formula_contDiff_all_time
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B σ : ι → ℝ≥0 → Ω → ℝ} {X b : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hσ : ∀ i, LocallyBrownianIntegrable ℱ P (σ i))
    (hb : ∀ T : ℝ≥0, ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      X t ω = X 0 ω + multiLocalItoIntegral hB σ t ω + ∫ s in Iic t, b s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, f (X t ω) - f (X 0 ω) =
      multiLocalItoIntegral hB
        (fun i s ω' ↦ deriv f (predictableLeftSample X s ω') * σ i s ω') t ω +
      ∫ s in Iic t, (deriv f (X s ω) * b s ω +
        (1 / 2) * deriv (deriv f) (X s ω) * (∑ i : ι, (σ i s ω) ^ 2)) ∂nnvolume := by
  filter_upwards [ae_all_iff.mpr fun N : ℕ ↦ hB.ito_formula_contDiff hc hf hX_ad hX_cont hσ
    (hb (N : ℝ≥0)) (hX.mono fun _ h t _ ↦ h t)] with ω hN t
  obtain ⟨N, hle⟩ := exists_nat_ge (t : ℝ)
  exact hN N t (NNReal.coe_le_coe.mp hle)

/-- Strongly predictable global all-time one-dimensional `C²` Itô formula for multi-driver
continuous Brownian semimartingales. -/
theorem ito_formula_contDiff_predictable_all_time
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B σ : ι → ℝ≥0 → Ω → ℝ} {X b : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hX_pred : IsStronglyPredictable ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hσ : ∀ i, LocallyBrownianIntegrable ℱ P (σ i))
    (hb : ∀ T : ℝ≥0, ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      X t ω = X 0 ω + multiLocalItoIntegral hB σ t ω + ∫ s in Iic t, b s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, f (X t ω) - f (X 0 ω) =
      multiLocalItoIntegral hB (fun i s ω' ↦ deriv f (X s ω') * σ i s ω') t ω +
      ∫ s in Iic t, (deriv f (X s ω) * b s ω +
        (1 / 2) * deriv (deriv f) (X s ω) * (∑ i : ι, (σ i s ω) ^ 2)) ∂nnvolume := by
  filter_upwards [ae_all_iff.mpr fun N : ℕ ↦
    hB.ito_formula_contDiff_predictable hc hf hX_pred hX_cont hσ (hb (N : ℝ≥0))
      (hX.mono fun _ h t _ ↦ h t)] with ω hN t
  obtain ⟨N, hle⟩ := exists_nat_ge (t : ℝ)
  exact hN N t (NNReal.coe_le_coe.mp hle)

end MultiDriverIto

/-! ### Section 3: Deterministic absolutely continuous time-scaling and integrating factors -/

section DeterministicTimeScaling

private lemma tendsto_covariationSum_continuousOn_bv
    {Y A : ℝ≥0 → ℝ} {t : ℝ≥0}
    (hY : ContinuousOn Y (Icc 0 t)) (hA_bv : BoundedVariationOn A (Icc 0 t)) :
    Tendsto (fun m ↦ covariationSum A Y (uniformNNRealGrid t m)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  let V : ℝ := (eVariationOn A (Icc 0 t)).toReal
  have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
  obtain ⟨η, hη, hosc⟩ := Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hY) (ε / (V + 1))
    (div_pos hε (by positivity))
  have hmesh : Tendsto (fun m ↦ (partitionMesh (uniformNNRealGrid t m) : ℝ)) atTop (𝓝 0) := by
    simpa only [NNReal.coe_zero] using
      NNReal.tendsto_coe.mpr (tendsto_partitionMesh_uniformNNRealGrid t)
  filter_upwards [hmesh.eventually (Iio_mem_nhds hη)] with m hm
  let g := uniformNNRealGrid t m
  have hg := isGridPartition_uniformNNRealGrid t m
  have hstep_osc (k : Fin (2 ^ m)) : |Y (g k.succ) - Y (g k.castSucc)| ≤ ε / (V + 1) := by
    have hdist : dist (g k.succ) (g k.castSucc) ≤ η := by
      rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr
        (NNReal.coe_le_coe.mpr (hg.monotone (Fin.castSucc_le_succ k))))]
      exact (coe_sub_coe_le_partitionMesh hg.monotone k).trans hm.le
    have h1 := hosc (g k.succ) (hg.mem_Icc k.succ) (g k.castSucc) (hg.mem_Icc k.castSucc) hdist
    rwa [Real.dist_eq] at h1
  have hsum_abs : ∑ k : Fin (2 ^ m), |A (g k.succ) - A (g k.castSucc)| ≤ V := by
    let u (j : ℕ) : ℝ≥0 := g (Fin.ofNat (2 ^ m + 1) (min j (2 ^ m)))
    have hu_eq (j : Fin (2 ^ m + 1)) : u j = g j := by
      simp [u, min_eq_left (Nat.le_of_lt_succ j.isLt)]
    have hu_mono : Monotone u := fun m₁ m₂ hle ↦
      hg.monotone (by
        simp [Fin.ofNat, Nat.mod_eq_of_lt (Nat.lt_succ_of_le (min_le_right _ _)),
          min_le_min_right (2 ^ m) hle])
    have hreal := ENNReal.toReal_mono hA_bv
      (eVariationOn.sum_le (f := A) (s := Icc 0 t) (n := 2 ^ m) hu_mono fun _ ↦ hg.mem_Icc _)
    rw [ENNReal.toReal_sum (fun _ _ ↦ edist_ne_top _ _), ← Fin.sum_univ_eq_sum_range] at hreal
    refine (Finset.sum_le_sum fun k _ ↦ ?_).trans hreal
    rw [show u (k + 1) = g k.succ from hu_eq k.succ,
      show u k = g k.castSucc from hu_eq k.castSucc,
      edist_dist, Real.dist_eq, ENNReal.toReal_ofReal (abs_nonneg _)]
  rw [Real.dist_eq, sub_zero, covariationSum_def]
  calc |∑ k : Fin (2 ^ m), (A (g k.succ) - A (g k.castSucc)) * (Y (g k.succ) - Y (g k.castSucc))|
      ≤ ∑ k : Fin (2 ^ m), |A (g k.succ) - A (g k.castSucc)| * (ε / (V + 1)) := by
        refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hstep_osc k) (abs_nonneg _)
    _ = (∑ k : Fin (2 ^ m), |A (g k.succ) - A (g k.castSucc)|) * (ε / (V + 1)) := by
        rw [← Finset.sum_mul]
    _ ≤ V * (ε / (V + 1)) := mul_le_mul_of_nonneg_right hsum_abs (div_nonneg hε.le (by positivity))
    _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; linarith

private lemma mul_ac_semimartingale_fixed_time
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B σ : ι → ℝ≥0 → Ω → ℝ} {X b : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {α α' : ℝ≥0 → ℝ} (t : ℝ≥0) (hα_cont : Continuous α)
    (hα' : IntegrableOn α' (Iic t) nnvolume)
    (hα : ∀ u ≤ t, α u = α 0 + ∫ s in Iic u, α' s ∂nnvolume)
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ X s ω))
    (hσ : ∀ i, LocallyBrownianIntegrable ℱ P (σ i))
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic t) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ s ≤ t,
      X s ω = X 0 ω + multiLocalItoIntegral hB σ s ω + ∫ u in Iic s, b u ω ∂nnvolume) :
    (fun ω ↦ α t * X t ω - α 0 * X 0 ω) =ᵐ[P] fun ω ↦
      multiLocalItoIntegral hB (fun i s ω' ↦ α s * σ i s ω') t ω +
      ∫ s in Iic t, (α' s * X s ω + α s * b s ω) ∂nnvolume := by
  have := hB.isProbabilityMeasure
  have hS₁ := hB.tendstoInMeasure_dyadic_riemannIto_multiLocal hc
    (G := fun s (_ : Ω) ↦ α s) (fun _ ↦ measurable_const) (.of_forall fun _ ↦ hα_cont)
    hX_ad hσ hb hX
  have hpred_α : (fun i s (ω' : Ω) ↦
      predictableLeftSample (fun u (_ : Ω) ↦ α u) s ω' * σ i s ω') =
      fun i s ω' ↦ α s * σ i s ω' := by
    ext i s ω'; rw [predictableLeftSample_eq_of_continuous hα_cont s]
  rw [hpred_α] at hS₁
  obtain ⟨φ, hφ, hS₁_ae⟩ := hS₁.exists_seq_tendsto_ae
  have hα'_ioc : IntegrableOn α' (Ioc 0 t) nnvolume := (integrableOn_Iic_iff_Ioc t).mp hα'
  let A₀ (s : ℝ≥0) : ℝ := ∫ u in Ioc 0 (min s t), α' u ∂nnvolume
  have hA₀_bv := continuousOn_and_boundedVariationOn_integral_Ioc hα'_ioc
  have hα_bv : BoundedVariationOn α (Icc 0 t) := by
    have hconst_bv : BoundedVariationOn (fun _ : ℝ≥0 ↦ α 0) (Icc 0 t) :=
      (monotoneOn_const (c := α 0) (s := Icc 0 t)).boundedVariationOn (C := |α 0|) fun _ _ ↦ le_rfl
    exact (hconst_bv.add hA₀_bv.2).congr fun s hs ↦ by
      dsimp only [Pi.add_apply, A₀]; rw [hα s hs.2, min_eq_left hs.2, integral_Iic_eq_Ioc]
  have hπ (m : ℕ) := isGridPartition_uniformNNRealGrid t m
  have hmesh : Tendsto (fun m ↦ (partitionMesh (uniformNNRealGrid t m) : ℝ)) atTop (𝓝 0) := by
    simpa only [NNReal.coe_zero] using
      NNReal.tendsto_coe.mpr (tendsto_partitionMesh_uniformNNRealGrid t)
  filter_upwards [hX_cont, hb, hS₁_ae] with ω hcX hbω hS₁ω
  have hS₂ : Tendsto (fun m ↦ leftItoSum (fun s ↦ X s ω) α (uniformNNRealGrid t m)) atTop
      (𝓝 (∫ s in Iic t, α' s * X s ω ∂nnvolume)) := by
    let Y_u (s : ℝ≥0) (_ : Unit) : ℝ := X s ω
    let A_u (s : ℝ≥0) (_ : Unit) : ℝ := A₀ s
    have hlim := tendsto_leftItoSum_stieltjesProcessIntegral (Y := Y_u) (A := A_u) (ω := ())
      hcX.continuousOn hA₀_bv.1 hA₀_bv.2 (fun m ↦ (hπ m).monotone) (fun m ↦ (hπ m).zero_eq)
      (fun m ↦ (hπ m).last_eq)
      (fun m k ↦ coe_sub_coe_le_partitionMesh (hπ m).monotone k) hmesh
    rw [stieltjesProcessIntegral_eq_integral_mul Y_u (b := fun s _ ↦ α' s) hα'_ioc
      (fun u hu ↦ by dsimp only [A_u, A₀]; rw [min_eq_left hu.2]), ← integral_Iic_eq_Ioc] at hlim
    have hcomm : ∫ s in Iic t, Y_u s () * α' s ∂nnvolume =
        ∫ s in Iic t, α' s * X s ω ∂nnvolume :=
      setIntegral_congr_fun measurableSet_Iic fun s _ ↦ mul_comm (X s ω) (α' s)
    rw [hcomm] at hlim
    refine hlim.congr fun m ↦ ?_
    simp only [leftItoSum_def]
    refine Finset.sum_congr rfl fun k _ ↦ congrArg (X _ ω * ·) ?_
    dsimp only [A_u, A₀]
    rw [hα _ ((hπ m).mem_Icc k.succ).2, hα _ ((hπ m).mem_Icc k.castSucc).2,
      min_eq_left ((hπ m).mem_Icc k.succ).2, min_eq_left ((hπ m).mem_Icc k.castSucc).2,
      integral_Iic_eq_Ioc, integral_Iic_eq_Ioc]; ring
  have hS₃ := tendsto_covariationSum_continuousOn_bv hcX.continuousOn hα_bv
  have hS₁' : Tendsto (fun k ↦ leftItoSum α (fun s ↦ X s ω) (uniformNNRealGrid t (φ k))) atTop
      (𝓝 (multiLocalItoIntegral hB (fun i s ω' ↦ α s * σ i s ω') t ω +
        ∫ s in Iic t, α s * b s ω ∂nnvolume)) := by
    refine hS₁ω.congr fun k ↦ ?_
    rw [leftItoSum_def, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [uniformNNRealGrid_apply, Fin.val_castSucc, Fin.val_succ]
  have htot := (hS₁'.add (hS₂.comp hφ.tendsto_atTop)).add (hS₃.comp hφ.tendsto_atTop)
  have hconst : Tendsto (fun k : ℕ ↦ leftItoSum α (fun s ↦ X s ω) (uniformNNRealGrid t (φ k)) +
      leftItoSum (fun s ↦ X s ω) α (uniformNNRealGrid t (φ k)) +
      covariationSum α (fun s ↦ X s ω) (uniformNNRealGrid t (φ k))) atTop
      (𝓝 (α t * X t ω - α 0 * X 0 ω)) := by
    refine tendsto_const_nhds.congr fun k ↦ ?_
    have htel := mul_sub_mul_eq_leftItoSum_add_covariationSum α (fun s ↦ X s ω)
      (uniformNNRealGrid t (φ k))
    rwa [(hπ (φ k)).last_eq, (hπ (φ k)).zero_eq] at htel
  have heq := tendsto_nhds_unique hconst htot
  have hI1 : IntegrableOn (fun s ↦ α' s * X s ω) (Iic t) nnvolume := by
    simpa only [mul_comm] using integrableOn_mul_continuousOn hcX.continuousOn hα'
  have hI2 := integrableOn_mul_continuousOn hα_cont.continuousOn hbω
  rw [integral_add hI1 hI2]; linarith

/-- **Deterministic absolutely continuous time-scaling product rule** for multi-driver continuous
Brownian semimartingales on `[0, T]`. -/
theorem mul_ac_semimartingale
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B σ : ι → ℝ≥0 → Ω → ℝ} {X b : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {α α' : ℝ≥0 → ℝ} {T : ℝ≥0} (hα_cont : Continuous α)
    (hα' : IntegrableOn α' (Iic T) nnvolume)
    (hα : ∀ t ≤ T, α t = α 0 + ∫ s in Iic t, α' s ∂nnvolume)
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hσ : ∀ i, LocallyBrownianIntegrable ℱ P (σ i))
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω = X 0 ω + multiLocalItoIntegral hB σ t ω + ∫ s in Iic t, b s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, α t * X t ω - α 0 * X 0 ω =
      multiLocalItoIntegral hB (fun i s ω' ↦ α s * σ i s ω') t ω +
      ∫ s in Iic t, (α' s * X s ω + α s * b s ω) ∂nnvolume := by
  have hασ (i : ι) := locallyBrownianIntegrable_mul_continuous hα_cont (hσ i)
  have hd_int : ∀ᵐ ω ∂P,
      IntegrableOn (fun s ↦ α' s * X s ω + α s * b s ω) (Iic T) nnvolume := by
    filter_upwards [hX_cont, hb] with ω hcX hbω
    have hI1 : IntegrableOn (fun s ↦ α' s * X s ω) (Iic T) nnvolume := by
      simpa only [mul_comm] using integrableOn_mul_continuousOn hcX.continuousOn hα'
    exact hI1.add (integrableOn_mul_continuousOn hα_cont.continuousOn hbω)
  have hfix (t : ℝ≥0) (ht : t ≤ T) := mul_ac_semimartingale_fixed_time hB hc t hα_cont
    (hα'.mono_set (Iic_subset_Iic.mpr ht)) (fun u hu ↦ hα u (hu.trans ht)) hX_ad hX_cont hσ
    (hb.mono fun _ h ↦ h.mono_set (Iic_subset_Iic.mpr ht))
    (hX.mono fun _ h s hs ↦ h s (hs.trans ht))
  exact ae_forall_Iic_of_rat_and_T
    (hX_cont.mono fun _ h ↦ ((hα_cont.mul h).sub continuous_const).continuousOn)
    (ae_continuousOn_ito_rhs (hB.ae_continuous_multiLocalItoIntegral hc hασ) hd_int)
    (hfix T le_rfl) (hfix 0 zero_le) fun q hq ↦ hfix ⟨q, hq.1⟩ (NNReal.coe_le_coe.mp hq.2)

/-- Global all-time deterministic absolutely continuous time-scaling product rule for multi-driver
continuous Brownian semimartingales. -/
theorem mul_ac_semimartingale_all_time
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B σ : ι → ℝ≥0 → Ω → ℝ} {X b : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {α α' : ℝ≥0 → ℝ} (hα' : ∀ T : ℝ≥0, IntegrableOn α' (Iic T) nnvolume)
    (hα : ∀ t : ℝ≥0, α t = α 0 + ∫ s in Iic t, α' s ∂nnvolume)
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hσ : ∀ i, LocallyBrownianIntegrable ℱ P (σ i))
    (hb : ∀ T : ℝ≥0, ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      X t ω = X 0 ω + multiLocalItoIntegral hB σ t ω + ∫ s in Iic t, b s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, α t * X t ω - α 0 * X 0 ω =
      multiLocalItoIntegral hB (fun i s ω' ↦ α s * σ i s ω') t ω +
      ∫ s in Iic t, (α' s * X s ω + α s * b s ω) ∂nnvolume := by
  have hα_cont : Continuous α :=
    (continuous_const.add (continuous_integral_Ioc_of_forall_integrable fun S ↦
      (integrableOn_Iic_iff_Ioc S).mp (hα' S))).congr fun t ↦ by
      rw [Pi.add_apply, hα t, integral_Iic_eq_Ioc]
  filter_upwards [ae_all_iff.mpr fun N : ℕ ↦ hB.mul_ac_semimartingale hc hα_cont (hα' (N : ℝ≥0))
    (fun t _ ↦ hα t) hX_ad hX_cont hσ (hb (N : ℝ≥0)) (hX.mono fun _ h t _ ↦ h t)] with ω hN t
  obtain ⟨N, hle⟩ := exists_nat_ge (t : ℝ)
  exact hN N t (NNReal.coe_le_coe.mp hle)

private lemma exp_integral_eq_one_add_integral {c : ℝ≥0 → ℝ} {T : ℝ≥0}
    (hc : IntegrableOn c (Iic T) nnvolume) {t : ℝ≥0} (ht : t ≤ T) :
    Real.exp (∫ s in Iic t, c s ∂nnvolume) =
      1 + ∫ s in Iic t, c s * Real.exp (∫ u in Iic s, c u ∂nnvolume) ∂nnvolume := by
  have hc_t : IntegrableOn c (Ioc 0 t) nnvolume :=
    (integrableOn_Iic_iff_Ioc t).mp (hc.mono_set (Iic_subset_Iic.mpr ht))
  let C (s : ℝ≥0) : ℝ := ∫ u in Ioc 0 (min s t), c u ∂nnvolume
  have hC_eq {s : ℝ≥0} (hs : s ≤ t) : C s = ∫ u in Iic s, c u ∂nnvolume := by
    dsimp only [C]; rw [min_eq_left hs, integral_Iic_eq_Ioc]
  have hCbv := continuousOn_and_bv_real_integral 0 hc_t
  let V₀ := densityStieltjes (g := fun _ : ℝ≥0 ↦ (0 : ℝ)) (fun _ ↦ le_rfl)
    (fun _ ↦ integrableOn_zero)
  have hπ (m : ℕ) := isGridPartition_uniformNNRealGrid t m
  have hmesh : Tendsto (fun m ↦ (partitionMesh (uniformNNRealGrid t m) : ℝ)) atTop (𝓝 0) := by
    simpa only [NNReal.coe_zero] using
      NNReal.tendsto_coe.mpr (tendsto_partitionMesh_uniformNNRealGrid t)
  have hqv0 : HasPathwiseQuadVarAlong (fun _ : ℝ ↦ (0 : ℝ)) V₀ 0 (t : ℝ) atTop
      (fun m k ↦ (uniformNNRealGrid t m k : ℝ)) := by
    rw [hasPathwiseQuadVarAlong_iff]
    refine ⟨continuousOn_const, (continuous_densityStieltjes _ _).continuousOn,
      ⟨fun m _ _ h ↦ NNReal.coe_le_coe.mpr ((hπ m).monotone h),
        fun _ ↦ by simp, fun _ ↦ by simp⟩,
      ⟨_, fun m k ↦ coe_sub_coe_le_partitionMesh (hπ m).monotone k, hmesh⟩, fun h hh ↦ ?_⟩
    dsimp only [V₀]
    rw [setIntegral_densityStieltjes_eq _ _ t hh]
    simpa only [mul_zero, integral_zero] using (tendsto_const_nhds (x := (0 : ℝ))).congr
      fun m ↦ (Finset.sum_eq_zero fun _ _ ↦ by simp).symm
  have hqvC : HasPathwiseQuadVarAlong (fun r : ℝ ↦ C r.toNNReal) V₀ 0 (t : ℝ) atTop
      (fun m k ↦ (uniformNNRealGrid t m k : ℝ)) :=
    hasPathwiseQuadVarAlong_congr_Icc
      (hqv0.add_of_boundedVariationOn t.coe_nonneg hCbv.1 hCbv.2)
      fun r _ ↦ by simp [C]
  have hpath := hqvC.tendsto_leftItoSum_comp t.coe_nonneg Real.contDiff_exp
  have hCr_cont : ContinuousOn (fun r : ℝ ↦ C r.toNNReal) (Icc 0 (t : ℝ)) :=
    hCbv.1.congr fun r _ ↦ (zero_add _).symm
  have hC0 : C 0 = 0 := by
    dsimp only [C]; rw [zero_min, Set.Ioc_self, Measure.restrict_empty, integral_zero_measure]
  dsimp only [V₀] at hpath
  rw [Real.deriv_exp, Real.deriv_exp, Real.toNNReal_coe, Real.toNNReal_zero,
    setIntegral_densityStieltjes_eq _ _ t (h := fun r ↦ Real.exp (C r.toNNReal))
      (Real.continuous_exp.comp_continuousOn hCr_cont),
    hC_eq le_rfl, hC0, Real.exp_zero] at hpath
  simp only [mul_zero, integral_zero, sub_zero] at hpath
  have hC_nn := continuousOn_and_boundedVariationOn_integral_Ioc hc_t
  let Y_u (s : ℝ≥0) (_ : Unit) : ℝ := Real.exp (C s)
  let A_u (s : ℝ≥0) (_ : Unit) : ℝ := C s
  have hst := tendsto_leftItoSum_stieltjesProcessIntegral (Y := Y_u) (A := A_u) (ω := ())
    (Real.continuous_exp.comp_continuousOn hC_nn.1) hC_nn.1 hC_nn.2
    (fun m ↦ (hπ m).monotone) (fun m ↦ (hπ m).zero_eq) (fun m ↦ (hπ m).last_eq)
    (fun m k ↦ coe_sub_coe_le_partitionMesh (hπ m).monotone k) hmesh
  rw [stieltjesProcessIntegral_eq_integral_mul Y_u (b := fun s _ ↦ c s) hc_t
    (fun u hu ↦ by dsimp only [A_u, C]; rw [min_eq_left hu.2]), ← integral_Iic_eq_Ioc] at hst
  have hpath' : Tendsto (fun m ↦ leftItoSum (fun s ↦ Y_u s ()) (fun s ↦ A_u s ())
      (uniformNNRealGrid t m)) atTop (𝓝 (Real.exp (∫ s in Iic t, c s ∂nnvolume) - 1)) := by
    refine hpath.congr fun m ↦ ?_
    simp only [leftItoSum_def, Y_u, A_u, C, Function.comp_apply, Real.toNNReal_coe]
  have heq := tendsto_nhds_unique hpath' hst
  have hint_eq : ∫ s in Iic t, Y_u s () * c s ∂nnvolume =
      ∫ s in Iic t, c s * Real.exp (∫ u in Iic s, c u ∂nnvolume) ∂nnvolume :=
    setIntegral_congr_fun measurableSet_Iic fun s hs ↦ by
      dsimp only [Y_u]; rw [hC_eq hs, mul_comm]
  linarith [heq, hint_eq]

/-- **Exponential integrating-factor product rule** on `[0, T]` for multi-driver continuous
Brownian semimartingales and locally integrable deterministic rate `c : ℝ≥0 → ℝ`. -/
theorem exp_integral_mul_semimartingale
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B σ : ι → ℝ≥0 → Ω → ℝ} {X b : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {c : ℝ≥0 → ℝ} {T : ℝ≥0} (hc_int : ∀ S : ℝ≥0, IntegrableOn c (Iic S) nnvolume)
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hσ : ∀ i, LocallyBrownianIntegrable ℱ P (σ i))
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω = X 0 ω + multiLocalItoIntegral hB σ t ω + ∫ s in Iic t, b s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T,
      Real.exp (∫ s in Iic t, c s ∂nnvolume) * X t ω - X 0 ω =
        multiLocalItoIntegral hB
          (fun i s ω' ↦ Real.exp (∫ u in Iic s, c u ∂nnvolume) * σ i s ω') t ω +
        ∫ s in Iic t, Real.exp (∫ u in Iic s, c u ∂nnvolume) * (c s * X s ω + b s ω) ∂nnvolume := by
  let α (t : ℝ≥0) : ℝ := Real.exp (∫ s in Iic t, c s ∂nnvolume)
  have hα_cont : Continuous α :=
    Real.continuous_exp.comp <|
      (continuous_integral_Ioc_of_forall_integrable fun S ↦
        (integrableOn_Iic_iff_Ioc S).mp (hc_int S)).congr fun s ↦ (integral_Iic_eq_Ioc s).symm
  have hα0 : α 0 = 1 := by
    dsimp only [α]; rw [integral_Iic_eq_Ioc, Set.Ioc_self, Measure.restrict_empty,
      integral_zero_measure, Real.exp_zero]
  have hα'_int : IntegrableOn (fun s ↦ c s * α s) (Iic T) nnvolume := by
    simpa only [mul_comm] using integrableOn_mul_continuousOn hα_cont.continuousOn (hc_int T)
  have hα_ac (t : ℝ≥0) (ht : t ≤ T) : α t = α 0 + ∫ s in Iic t, c s * α s ∂nnvolume := by
    rw [hα0]; exact exp_integral_eq_one_add_integral (hc_int T) ht
  filter_upwards [hB.mul_ac_semimartingale hc hα_cont hα'_int hα_ac hX_ad hX_cont hσ hb hX]
    with ω hω t ht
  have ht_eq := hω t ht
  rw [hα0, one_mul] at ht_eq
  refine ht_eq.trans (congrArg _ (setIntegral_congr_fun measurableSet_Iic fun s _ ↦ ?_))
  dsimp only [α]; ring

/-- Global all-time exponential integrating-factor product rule for multi-driver continuous
Brownian semimartingales and locally integrable deterministic rate `c : ℝ≥0 → ℝ`. -/
theorem exp_integral_mul_semimartingale_all_time
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B σ : ι → ℝ≥0 → Ω → ℝ} {X b : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {c : ℝ≥0 → ℝ} (hc_int : ∀ S : ℝ≥0, IntegrableOn c (Iic S) nnvolume)
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hσ : ∀ i, LocallyBrownianIntegrable ℱ P (σ i))
    (hb : ∀ T : ℝ≥0, ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      X t ω = X 0 ω + multiLocalItoIntegral hB σ t ω + ∫ s in Iic t, b s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      Real.exp (∫ s in Iic t, c s ∂nnvolume) * X t ω - X 0 ω =
        multiLocalItoIntegral hB
          (fun i s ω' ↦ Real.exp (∫ u in Iic s, c u ∂nnvolume) * σ i s ω') t ω +
        ∫ s in Iic t, Real.exp (∫ u in Iic s, c u ∂nnvolume) * (c s * X s ω + b s ω) ∂nnvolume := by
  filter_upwards [ae_all_iff.mpr fun N : ℕ ↦
    hB.exp_integral_mul_semimartingale hc hc_int hX_ad hX_cont hσ (hb (N : ℝ≥0))
      (hX.mono fun _ h t _ ↦ h t)] with ω hN t
  obtain ⟨N, hle⟩ := exists_nat_ge (t : ℝ)
  exact hN N t (NNReal.coe_le_coe.mp hle)

end DeterministicTimeScaling

end IsFilteredIndepPreBrownian

/-! ### Section 4: Product Wiener space instantiation and exponential witness -/

section WienerWitness

/-- Domain-authentic non-vacuity witness on two-dimensional canonical Wiener space
`MultiWienerSpace (Fin 2)`: for `X_t = W^{(0)}_t + W^{(1)}_t`, `exp(X_t)` obeys the two-driver
Itô formula with full unit drift `∫₀^t exp(X_s) ds` (`1/2 + 1/2 = 1`), and multiplying by the
exponential integrating factor `exp(∫₀^t (-1) ds)` cancels the drift identically. -/
theorem exists_multiWiener_ito_formula_exp :
    Nontrivial (MultiWienerSpace (Fin 2)) ∧
    ∀ᵐ ω ∂multiWienerMeasure (Fin 2), ∀ t : ℝ≥0,
      Real.exp (multiWienerCoord 0 t ω + multiWienerCoord 1 t ω) - 1 =
        multiLocalItoIntegral (isFilteredIndepPreBrownian_multiWiener (Fin 2))
          (fun _ s ω' ↦ Real.exp (multiWienerCoord 0 s ω' + multiWienerCoord 1 s ω')) t ω +
        ∫ s in Iic t, Real.exp (multiWienerCoord 0 s ω + multiWienerCoord 1 s ω) ∂nnvolume ∧
      Real.exp (∫ _ in Iic t, (-1 : ℝ) ∂nnvolume) *
          Real.exp (multiWienerCoord 0 t ω + multiWienerCoord 1 t ω) - 1 =
        multiLocalItoIntegral (isFilteredIndepPreBrownian_multiWiener (Fin 2))
          (fun _ s ω' ↦ Real.exp (∫ _ in Iic s, (-1 : ℝ) ∂nnvolume) *
            Real.exp (multiWienerCoord 0 s ω' + multiWienerCoord 1 s ω')) t ω := by
  let Ω := MultiWienerSpace (Fin 2)
  let P := multiWienerMeasure (Fin 2)
  let ℱ := multiWienerFiltration (Fin 2)
  let B := multiWienerCoord (κ := Fin 2)
  let hB := isFilteredIndepPreBrownian_multiWiener (Fin 2)
  let X (t : ℝ≥0) (ω : Ω) : ℝ := B 0 t ω + B 1 t ω
  have hnt : Nontrivial Ω :=
    ⟨fun _ _ ↦ 0, fun _ _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun f : Ω ↦ f 0 0 0) h)⟩
  have hc (i : Fin 2) : ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω) :=
    .of_forall (continuous_multiWienerCoord i)
  have hX_cont (ω : Ω) : Continuous (fun t ↦ X t ω) :=
    (continuous_multiWienerCoord 0 ω).add (continuous_multiWienerCoord 1 ω)
  have hX_ad : Adapted ℱ X :=
    fun t ↦ (adapted_multiWienerCoord 0 t).add (adapted_multiWienerCoord 1 t)
  have hX_pred : IsStronglyPredictable ℱ X :=
    (show StronglyAdapted ℱ X from fun t ↦ (hX_ad t).stronglyMeasurable)
      |>.isStronglyPredictable_of_continuous hX_cont
  have h1_loc : LocallyBrownianIntegrable ℱ P (1 : ℝ≥0 → Ω → ℝ) :=
    (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const
  have hX_decomp : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      X t ω = X 0 ω + multiLocalItoIntegral hB (fun _ ↦ 1) t ω +
        ∫ _ in Iic t, (0 : ℝ) ∂nnvolume := by
    filter_upwards [(hB.coord_isFilteredPreBrownianReal 0).localItoIntegral_one_indist (hc 0),
      (hB.coord_isFilteredPreBrownianReal 1).localItoIntegral_one_indist (hc 1)]
      with ω h0 h1 t
    simp only [X, B, multiWienerCoord_zero, add_zero, zero_add, integral_zero,
      multiLocalItoIntegral_apply, Fin.sum_univ_two, h0 t, h1 t]
  have hito := hB.ito_formula_contDiff_predictable_all_time hc Real.contDiff_exp hX_pred
    (.of_forall hX_cont) (fun _ ↦ h1_loc) (fun _ ↦ .of_forall fun _ ↦ integrableOn_zero) hX_decomp
  have hito_clean : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      Real.exp (X t ω) - 1 =
        multiLocalItoIntegral hB (fun _ s ω' ↦ Real.exp (X s ω')) t ω +
        ∫ s in Iic t, Real.exp (X s ω) ∂nnvolume := by
    filter_upwards [hito] with ω hω t
    have ht := hω t
    simp only [X, B, multiWienerCoord_zero, add_zero, Real.exp_zero, Real.deriv_exp,
      Pi.one_apply, mul_one, mul_zero, zero_add, Fin.sum_univ_two, one_pow] at ht
    exact ht.trans (congrArg _ (setIntegral_congr_fun measurableSet_Iic fun s _ ↦ by ring))
  let Z (t : ℝ≥0) (ω : Ω) : ℝ := Real.exp (X t ω)
  have hZ_ad : Adapted ℱ Z := fun t ↦ Real.continuous_exp.measurable.comp (hX_ad t)
  have hZ_cont (ω : Ω) : Continuous (fun t ↦ Z t ω) := Real.continuous_exp.comp (hX_cont ω)
  have hZ_loc : LocallyBrownianIntegrable ℱ P Z := by
    rw [show Z = fun s ω ↦ Z s ω * (1 : ℝ≥0 → Ω → ℝ) s ω by ext; simp]
    exact h1_loc.mul_continuous_adapted (fun t ↦ (hZ_ad t).stronglyMeasurable) hZ_cont
  have hc_minus (S : ℝ≥0) : IntegrableOn (fun _ : ℝ≥0 ↦ (-1 : ℝ)) (Iic S) nnvolume := by
    rw [integrableOn_Iic_iff_Ioc, IntegrableOn, nnvolume_def, ← timeMeasure_def]
    exact integrable_const (-1 : ℝ)
  have hZ_int (T : ℝ≥0) : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ Z s ω) (Iic T) nnvolume :=
    .of_forall fun ω ↦ by
      rw [show (fun s ↦ Z s ω) = fun s ↦ Z s ω * (1 : ℝ) by ext s; ring]
      exact integrableOn_mul_continuousOn (t := T) (hZ_cont ω).continuousOn
        (by rw [integrableOn_Iic_iff_Ioc, IntegrableOn, nnvolume_def, ← timeMeasure_def]
            exact integrable_const (1 : ℝ))
  have hZ_decomp : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      Z t ω = Z 0 ω + multiLocalItoIntegral hB (fun _ ↦ Z) t ω +
        ∫ s in Iic t, Z s ω ∂nnvolume := by
    filter_upwards [hito_clean] with ω hω t
    have hZ0 : Z 0 ω = 1 := by simp [Z, X, B]
    rw [hZ0]; linarith [hω t]
  have hexp_prod := hB.exp_integral_mul_semimartingale_all_time hc hc_minus hZ_ad
    (.of_forall hZ_cont) (fun _ ↦ hZ_loc) hZ_int hZ_decomp
  refine ⟨hnt, ?_⟩
  filter_upwards [hito_clean, hexp_prod] with ω h1 h2 t
  refine ⟨h1 t, ?_⟩
  have ht2 := h2 t
  have hZ0 : Z 0 ω = 1 := by simp [Z, X, B]
  rw [hZ0] at ht2
  have hzero_drift : ∫ s in Iic t,
      Real.exp (∫ _ in Iic s, (-1 : ℝ) ∂nnvolume) * ((-1 : ℝ) * Z s ω + Z s ω) ∂nnvolume = 0 := by
    simp only [neg_one_mul, neg_add_cancel, mul_zero, integral_zero]
  rw [hzero_drift, add_zero] at ht2
  exact ht2

end WienerWitness

end ProbabilityTheory

end
end
