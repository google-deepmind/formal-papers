/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
public import PaperLib.Probability.StochasticCalculus.ItoFormula.FilteredMultiItoProcess.Basic
public import PaperLib.Probability.StochasticDifferentialEquation.LipschitzPicard
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.OneDimIto
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# One-Dimensional `C²` Itô Formulas for Filtered Multi-Brownian Itô Processes

This module establishes the global, open-domain, and stopped one-dimensional `C²` Itô formulas,
product rule, exponential time-multiplier, and `[Nontrivial]` separation witnesses for general
filtered multi-Brownian Itô processes (`ProbabilityTheory.IsFilteredMultiItoProcess`) on arbitrary
filtered probability spaces, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Multi-Brownian `C²` Itô formulas** (`IsFilteredMultiItoProcess.comp_contDiffOn`,
   `IsFilteredMultiItoProcess.comp_contDiff`,
   `IsFilteredMultiItoProcess.stoppedProcess_comp_contDiffOn`): proved directly by adapting the
   subsequence pathwise quadratic-variation and dyadic Riemann–Itô convergence method via
   `IsFilteredIndepPreBrownian.ambientNullAugmentation`,
   `IsFilteredIndepPreBrownian.tendstoInMeasure_covariationSum_indepMultiIto`, and
   `IsFilteredIndepPreBrownian.tendstoInMeasure_dyadic_riemannIto_multiLocal`, together with
   smooth open-domain exhaustions.
2. **Squaring, product rule, and exponential time-multiplication**:
   `IsFilteredMultiItoProcess.sq`, `IsFilteredMultiItoProcess.mul` (by polarization), and
   `IsFilteredMultiItoProcess.exp_mul`.
3. **Witnesses on `MultiWienerSpace (Fin 2)`**:
   `exists_isFilteredMultiItoProcess_sum_sq` and
   `exists_not_isFilteredMultiItoProcess_wrong_drift`.

## Main results

* `ProbabilityTheory.IsFilteredMultiItoProcess.comp_contDiffOn`,
  `ProbabilityTheory.IsFilteredMultiItoProcess.comp_contDiff`,
  `ProbabilityTheory.IsFilteredMultiItoProcess.stoppedProcess_comp_contDiffOn`.
* `ProbabilityTheory.IsFilteredMultiItoProcess.sq`,
  `ProbabilityTheory.IsFilteredMultiItoProcess.mul`,
  `ProbabilityTheory.IsFilteredMultiItoProcess.exp_mul`.
* `ProbabilityTheory.exists_isFilteredMultiItoProcess_sum_sq`,
  `ProbabilityTheory.exists_not_isFilteredMultiItoProcess_wrong_drift`.

## References

* H. Föllmer, *Calcul d'Itô sans probabilités*, Séminaire de Probabilités XV, Lecture Notes in
  Math. 850, Springer, 1981, pp. 143–150 (`doi:10.1007/BFb0088364`).
* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, Graduate Texts in
  Mathematics 113, Springer, 2nd ed., 1991, Section 3.3 (`ISBN 978-0-387-97655-6`).
* D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, Grundlehren der
  mathematischen Wissenschaften 293, Springer, 3rd ed., 1999, Chapter IV
  (`ISBN 978-3-540-64325-8`).
* Zishun Liu, Liqian Ma, Hongzhe Yu, Yongxin Chen, *Concentration of Stochastic System
  Trajectories with Time-varying Contraction Conditions*, arXiv:2604.01403 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### 1. Localizing, Stieltjes, and dyadic Riemann–Itô helpers -/

section PrivateHelpers

private lemma nnvolume_restrict_Iic_eq_Ioc (t : ℝ≥0) :
    nnvolume.restrict (Iic t) = nnvolume.restrict (Ioc 0 t) := by
  rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]
  rfl

private lemma integral_Iic_eq_Ioc {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    ∫ s in Iic t, f s ∂nnvolume = ∫ s in Ioc 0 t, f s ∂nnvolume := by
  rw [nnvolume_restrict_Iic_eq_Ioc]

private lemma integrableOn_Iic_iff_Ioc {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    IntegrableOn f (Iic t) nnvolume ↔ IntegrableOn f (Ioc 0 t) nnvolume := by
  simp only [IntegrableOn, nnvolume_restrict_Iic_eq_Ioc]

private lemma ite_le_inf {Ω : Type*}
    [DecidableRel ((· ≤ ·) : WithTop ℝ≥0 → WithTop ℝ≥0 → Prop)]
    (H : ℝ≥0 → Ω → ℝ) (σ τ : Ω → WithTop ℝ≥0) :
    (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ (σ ⊓ τ) ω then H t ω else 0) =
      fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then
        (if (t : WithTop ℝ≥0) ≤ σ ω then H t ω else 0) else 0 := by
  ext t ω
  change (if (t : WithTop ℝ≥0) ≤ σ ω ⊓ τ ω then H t ω else 0) = _
  by_cases h1 : (t : WithTop ℝ≥0) ≤ σ ω <;> by_cases h2 : (t : WithTop ℝ≥0) ≤ τ ω
  · rw [ite_eq_left (le_inf h1 h2), ite_eq_left h2, ite_eq_left h1]
  · rw [ite_eq_right (fun h ↦ h2 (h.trans inf_le_right)), ite_eq_right h2]
  · rw [ite_eq_right (fun h ↦ h1 (h.trans inf_le_left)), ite_eq_left h2, ite_eq_right h1]
  · rw [ite_eq_right (fun h ↦ h1 (h.trans inf_le_left)), ite_eq_right h2]

private lemma exists_joint_localizing_bi {ι Ω : Type*} [Finite ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {b : ι → ℝ≥0 → Ω → ℝ} (hb : ∀ i : ι, LocallyBrownianIntegrable ℱ P (b i)) :
    ∃ σ : ℕ → Ω → WithTop ℝ≥0,
      IsLocalizingSequence ℱ σ P ∧
      ∀ n : ℕ, ∀ i : ι, BrownianIntegrable ℱ P
        (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ σ n ω then b i t ω else 0) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hex : ∀ s : Finset ι, ∃ σ : ℕ → Ω → WithTop ℝ≥0,
      IsLocalizingSequence ℱ σ P ∧
      ∀ n : ℕ, ∀ i ∈ s, BrownianIntegrable ℱ P
        (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ σ n ω then b i t ω else 0) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨fun _ _ ↦ ⊤, isLocalizingSequence_const_top ℱ P, fun _ _ hi ↦ absurd hi (by simp)⟩
    | insert j s' _ ih =>
      obtain ⟨σ', hσ'_loc, hσ'_bi⟩ := ih
      obtain ⟨τ, hτ_loc, -, -, hτ_bi⟩ := (hb j).exists_isLocalizingSequence_brownianIntegrable
      refine ⟨min τ σ', hτ_loc.min hσ'_loc, fun n i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · change BrownianIntegrable ℱ P
          (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ (τ n ⊓ σ' n) ω then b i t ω else 0)
        rw [ite_le_inf (b i) (τ n) (σ' n)]
        exact (hτ_bi n).ite_le (hσ'_loc.isStoppingTime n)
      · change BrownianIntegrable ℱ P
          (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ (τ n ⊓ σ' n) ω then b i t ω else 0)
        rw [inf_comm, ite_le_inf (b i) (σ' n) (τ n)]
        exact (hσ'_bi n i his).ite_le (hτ_loc.isStoppingTime n)
  obtain ⟨σ, hσ_loc, hσ_bi⟩ := hex Finset.univ
  exact ⟨σ, hσ_loc, fun n i ↦ hσ_bi n i (Finset.mem_univ i)⟩

private lemma ae_continuousOn_ito_rhs_multi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M d : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω))
    (hd : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ d s ω) (Iic T) nnvolume) :
    ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ M t ω + ∫ s in Iic t, d s ω ∂nnvolume) (Icc 0 T) := by
  filter_upwards [hMc, hd] with ω hcM hdω
  have h := (continuousOn_and_boundedVariationOn_integral_Ioc
    ((integrableOn_Iic_iff_Ioc T).mp hdω)).1
  exact hcM.continuousOn.add (h.congr fun t ht ↦ by
    dsimp only
    rw [min_eq_left ht.2, integral_Iic_eq_Ioc])

private lemma integrableOn_ito_multi_drift {ι : Type*} [Fintype ι] {g₁ g₂ b : ℝ≥0 → ℝ}
    {σ : ι → ℝ≥0 → ℝ} {t : ℝ≥0}
    (hg₁ : ContinuousOn g₁ (Icc 0 t)) (hg₂ : ContinuousOn g₂ (Icc 0 t))
    (hb : IntegrableOn b (Iic t) nnvolume)
    (hσ : ∀ i : ι, IntegrableOn (fun s ↦ (σ i s) ^ 2) (Ioc 0 t) nnvolume) :
    IntegrableOn (fun s ↦ g₁ s * b s) (Iic t) nnvolume ∧
      IntegrableOn (fun s ↦ (1 / 2 : ℝ) * g₂ s * ∑ i : ι, (σ i s) ^ 2) (Iic t) nnvolume := by
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hg₁
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hg₂
  have hσt : IntegrableOn (fun s ↦ ∑ i : ι, (σ i s) ^ 2) (Iic t) nnvolume :=
    (integrableOn_Iic_iff_Ioc t).mpr (integrable_finsetSum Finset.univ fun i _ ↦ hσ i)
  have hsm₁ : AEStronglyMeasurable g₁ (nnvolume.restrict (Iic t)) :=
    (hg₁.mono fun _ hs ↦ ⟨zero_le, hs⟩).aestronglyMeasurable measurableSet_Iic
  have hsm₂ : AEStronglyMeasurable g₂ (nnvolume.restrict (Iic t)) :=
    (hg₂.mono fun _ hs ↦ ⟨zero_le, hs⟩).aestronglyMeasurable measurableSet_Iic
  refine ⟨(hb.norm.const_mul C₁).mono' (hsm₁.mul hb.aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Iic).mono fun s hs ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (by simpa [Real.norm_eq_abs] using hC₁ s ⟨zero_le, hs⟩) (abs_nonneg _)),
    (hσt.const_mul ((1 / 2 : ℝ) * C₂)).mono'
      ((aestronglyMeasurable_const.mul hsm₂).mul hσt.aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Iic).mono fun s hs ↦ by
        have hsum_nn : 0 ≤ ∑ i : ι, (σ i s) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
          abs_of_nonneg hsum_nn]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (by simpa [Real.norm_eq_abs] using hC₂ s ⟨zero_le, hs⟩) (by positivity)) hsum_nn)⟩

private lemma isStronglyPredictable_sum {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {f : ι → ℝ≥0 → Ω → ℝ}
    (hf : ∀ i : ι, IsStronglyPredictable ℱ (f i)) :
    IsStronglyPredictable ℱ (fun t ω ↦ ∑ i : ι, f i t ω) := by
  change StronglyMeasurable[ℱ.predictable] _
  rw [show Function.uncurry (fun t ω ↦ ∑ i : ι, f i t ω) =
      ∑ i : ι, Function.uncurry (fun t ω ↦ f i t ω) by ext ⟨t, ω⟩; simp]
  exact Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦ hf i

private lemma ito_formula_contDiff_fixed_time_multiLocal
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
        (1 / 2 : ℝ) * deriv (deriv f) (X s ω) * ∑ i : ι, (σ i s ω) ^ 2) ∂nnvolume := by
  classical
  -- Step 1: Pass to the ambient null augmentation and apply dyadic Riemann–Itô convergence.
  have hprob := hB.isProbabilityMeasure
  let 𝒢 := ℱ.ambientNullAugmentation P
  let hB' := hB.ambientNullAugmentation
  have hσ' (i : ι) :=
    locallyBrownianIntegrable_mono ((Filtration.ambientNullAugmentation P).le_closure ℱ) (hσ i)
  have hdf_cont : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  have hddf_cont : Continuous (deriv (deriv f)) :=
    (show ContDiff ℝ 1 (deriv f) from (hf : ContDiff ℝ ((1 : ℕ) + 1) f).deriv').continuous_deriv
      le_rfl
  have hG_loc (i : ι) := locallyBrownianIntegrable_deriv_comp_mul hf hX_ad hX_cont (hσ i)
  have hS := hB.tendstoInMeasure_dyadic_riemannIto_multiLocal hc
    (G := fun s ω ↦ deriv f (X s ω))
    (fun s ↦ hdf_cont.measurable.comp (hX_ad s))
    (hX_cont.mono fun _ h ↦ hdf_cont.comp h) hX_ad hσ hb hX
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
      fun i _ ↦ hX_cont.mono fun ω hcω ↦ .of_forall fun s ↦ by
        rw [predictableLeftSample_eq_of_continuous (X := fun u ω' ↦ deriv f (X u ω'))
          (hdf_cont.comp hcω) s, predictableLeftSample_eq_of_continuous hcω s]
  -- Step 2: Take a joint localizing sequence `τ` reducing every `σ i` to Brownian-integrable.
  obtain ⟨τ, hτ_loc, hτ_bi⟩ := exists_joint_localizing_bi hσ'
  have hπ (m : ℕ) := isGridPartition_uniformNNRealGrid t m
  have hmesh : Tendsto (fun m ↦ (partitionMesh (uniformNNRealGrid t m) : ℝ)) atTop (𝓝 0) := by
    simpa only [NNReal.coe_zero] using
      NNReal.tendsto_coe.mpr (tendsto_partitionMesh_uniformNNRealGrid t)
  -- Step 3: On each localized event `{t < τ R ω}`, extract a.s. subsequences and apply Föllmer.
  have hon_R (R : ℕ) : ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < τ R ω →
      f (X t ω) - f (X 0 ω) =
        multiLocalItoIntegral hB
          (fun i s ω' ↦ deriv f (predictableLeftSample X s ω') * σ i s ω') t ω +
        ∫ s in Iic t, (deriv f (X s ω) * b s ω +
          (1 / 2 : ℝ) * deriv (deriv f) (X s ω) * ∑ i : ι, (σ i s ω) ^ 2) ∂nnvolume := by
    let σR (i : ι) (s : ℝ≥0) (ω : Ω) : ℝ := if (s : WithTop ℝ≥0) ≤ τ R ω then σ i s ω else 0
    let gR (s : ℝ≥0) (ω : Ω) : ℝ := ∑ i : ι, (σR i s ω) ^ 2
    have hgR_sq : ∀ᵐ ω ∂P, ∀ S : ℝ≥0, IntegrableOn (fun s ↦ gR s ω) (Ioc 0 S) nnvolume := by
      filter_upwards [ae_all_iff.mpr fun i : ι ↦
        (hτ_bi R i).locallyBrownianIntegrable.ae_integrableOn_sq] with ω hω S
      exact integrable_finsetSum Finset.univ fun i _ ↦ hω i S
    have hclip (u : ℝ≥0) (hu : u ≤ t) : TendstoInMeasure P
        (fun m ω ↦ covariationSum (fun s ↦ indepMultiIto hB' σR s ω)
          (fun s ↦ indepMultiIto hB' σR s ω) (fun k ↦ min (uniformNNRealGrid t m k) u))
        atTop (fun ω ↦ ∫ s in Ioc 0 u, gR s ω ∂nnvolume) := by
      have hqv_eq : multiItoQuadVar σR u =ᵐ[P] fun ω ↦ ∫ s in Ioc 0 u, gR s ω ∂nnvolume := by
        filter_upwards [ae_all_iff.mpr fun i : ι ↦
          (hτ_bi R i).locallyBrownianIntegrable.ae_integrableOn_sq] with ω hω
        simp only [multiItoQuadVar_apply, itoQuadVar_apply, gR]
        exact (integral_finsetSum Finset.univ fun i _ ↦ hω i u).symm
      exact (hB'.tendstoInMeasure_covariationSum_indepMultiIto hc (hτ_bi R)
        (fun m ↦ isGridPartition_min hu (hπ m))
        (squeeze_zero (fun _ ↦ NNReal.coe_nonneg _)
          (fun m ↦ NNReal.coe_le_coe.mpr (partitionMesh_min_le (hπ m).monotone u))
          hmesh)).congr_right hqv_eq
    obtain ⟨φ, hφ, hqv⟩ := exists_strictMono_ae_hasPathwiseQuadVarAlong_of_tendstoInMeasure
      (M := indepMultiIto hB' σR) (g := gR)
      (hB'.ae_continuous_indepMultiIto hc (hτ_bi R))
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      hgR_sq hπ hmesh hclip
    obtain ⟨ψ, hψ, hS_ae⟩ := (hS.comp hφ.tendsto_atTop).exists_seq_tendsto_ae
    filter_upwards [hX_cont, hb, hX,
      ae_all_iff.mpr fun i : ι ↦ (hσ i).ae_integrableOn_sq, hqv, hS_ae,
      ae_all_iff.mpr fun i : ι ↦
        (hB.coord_isFilteredPreBrownianReal i).localItoIntegral_ambientNullAugmentation_indist
          (hc i) (hσ i),
      ae_all_iff.mpr fun i : ι ↦
        (hB'.coord_isFilteredPreBrownianReal
          i).stoppedProcess_localItoIntegral_eq_itoIntegral_indist
          (hc i) (hσ' i) (hτ_loc.isStoppingTime R) (hτ_bi R i),
      hG_pred_eq.ae_eq_eval t]
      with ω hcX hbω hXω hσsq ⟨hgω, hqvω⟩ hSω hloc_aug hstop hGeq htτ
    have hAbv := continuousOn_and_bv_real_integral (X 0 ω) ((integrableOn_Iic_iff_Ioc t).mp hbω)
    have hqv_X : HasPathwiseQuadVarAlong (fun r ↦ X r.toNNReal ω)
        (densityStieltjes (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hgω) 0 (t : ℝ)
        atTop (fun k i ↦ (uniformNNRealGrid t (φ (ψ k)) i : ℝ)) := by
      refine hasPathwiseQuadVarAlong_congr_Icc
        ((hasPathwiseQuadVarAlong_comp_nat hqvω hψ).add_of_boundedVariationOn t.coe_nonneg
          hAbv.1 hAbv.2) fun r hr ↦ ?_
      have hr_le : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hr.2
      have hmi_eq :
          multiLocalItoIntegral hB σ r.toNNReal ω = indepMultiIto hB' σR r.toNNReal ω := by
        simp only [multiLocalItoIntegral_apply, indepMultiIto_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hst := hstop i r.toNNReal
        rw [stoppedProcess_eq_of_le ((WithTop.coe_le_coe.mpr hr_le).trans htτ.le)] at hst
        exact (hloc_aug i r.toNNReal).symm.trans hst
      dsimp only [Pi.add_apply]
      rw [hXω r.toNNReal hr_le, hmi_eq, min_eq_left hr_le, integral_Iic_eq_Ioc]
      ring
    have hpath := hqv_X.tendsto_leftItoSum_comp t.coe_nonneg hf
    rw [Real.toNNReal_coe, Real.toNNReal_zero, setIntegral_densityStieltjes_eq _ hgω t
      (h := fun r ↦ deriv (deriv f) (X r.toNNReal ω))
      ((hddf_cont.comp (hcX.comp continuous_real_toNNReal)).continuousOn)] at hpath
    have hSω' : Tendsto (fun k ↦ leftItoSum (deriv f ∘ fun r : ℝ ↦ X r.toNNReal ω)
        (fun r : ℝ ↦ X r.toNNReal ω) (fun i ↦ (uniformNNRealGrid t (φ (ψ k)) i : ℝ))) atTop
        (𝓝 (multiLocalItoIntegral hB
          (fun i s ω' ↦ deriv f (predictableLeftSample X s ω') * σ i s ω') t ω +
          ∫ s in Iic t, deriv f (X s ω) * b s ω ∂nnvolume)) := by
      rw [← hGeq]
      refine hSω.congr fun k ↦ ?_
      dsimp only [Function.comp_apply]
      rw [leftItoSum_def, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Function.comp_apply, Real.toNNReal_coe, uniformNNRealGrid_apply,
        Fin.val_castSucc, Fin.val_succ]
    have heq := tendsto_nhds_unique hSω' hpath
    have hsq_eq : ∫ s in Ioc 0 t, deriv (deriv f) (X s ω) * gR s ω ∂nnvolume =
        ∫ s in Iic t, deriv (deriv f) (X s ω) * ∑ i : ι, (σ i s ω) ^ 2 ∂nnvolume := by
      rw [integral_Iic_eq_Ioc]
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        dsimp only [gR]
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ by
          dsimp only [σR]
          rw [ite_eq_left ((WithTop.coe_le_coe.mpr hs.2).trans htτ.le)]
    obtain ⟨hI1, hI2⟩ := integrableOn_ito_multi_drift (g₁ := fun s ↦ deriv f (X s ω))
      (g₂ := fun s ↦ deriv (deriv f) (X s ω))
      (hdf_cont.comp hcX).continuousOn (hddf_cont.comp hcX).continuousOn hbω
      (fun i ↦ hσsq i t)
    simp_rw [Real.toNNReal_coe] at heq
    rw [hsq_eq] at heq
    rw [integral_add hI1 hI2, show ∫ s in Iic t,
        (1 / 2 : ℝ) * deriv (deriv f) (X s ω) * ∑ i : ι, (σ i s ω) ^ 2 ∂nnvolume =
        (1 / 2 : ℝ) * ∫ s in Iic t, deriv (deriv f) (X s ω) * ∑ i : ι, (σ i s ω) ^ 2
          ∂nnvolume by
      simp_rw [mul_assoc]
      exact integral_const_mul _ _]
    linarith
  -- Step 4: Exhaust `Ω` almost surely as `τ R → ⊤`.
  filter_upwards [hτ_loc.tendsto_top, ae_all_iff.mpr hon_R] with ω htop hR
  obtain ⟨R, hR'⟩ := (htop.eventually (eventually_gt_nhds (WithTop.coe_lt_top t))).exists
  exact hR R hR'

private lemma ito_formula_contDiff_multiLocal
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
        (1 / 2 : ℝ) * deriv (deriv f) (X s ω) * ∑ i : ι, (σ i s ω) ^ 2) ∂nnvolume := by
  have hdf_cont : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  have hddf_cont : Continuous (deriv (deriv f)) :=
    (show ContDiff ℝ 1 (deriv f) from (hf : ContDiff ℝ ((1 : ℕ) + 1) f).deriv').continuous_deriv
      le_rfl
  have hG_loc (i : ι) := locallyBrownianIntegrable_deriv_comp_mul hf hX_ad hX_cont (hσ i)
  have hd_int : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ deriv f (X s ω) * b s ω +
      (1 / 2 : ℝ) * deriv (deriv f) (X s ω) * ∑ i : ι, (σ i s ω) ^ 2) (Iic T) nnvolume := by
    filter_upwards [hX_cont, hb,
      ae_all_iff.mpr fun i : ι ↦ (hσ i).ae_integrableOn_sq] with ω hcX hbω hσsq
    have h := integrableOn_ito_multi_drift (hdf_cont.comp hcX).continuousOn
      (hddf_cont.comp hcX).continuousOn hbω (fun i ↦ hσsq i T)
    exact h.1.add h.2
  have hfix (t : ℝ≥0) (ht : t ≤ T) := ito_formula_contDiff_fixed_time_multiLocal hB hc hf t
    hX_ad hX_cont hσ (hb.mono fun _ h ↦ h.mono_set (Iic_subset_Iic.mpr ht))
    (hX.mono fun _ h s hs ↦ h s (hs.trans ht))
  exact ae_forall_Iic_of_rat_and_T
    (hX_cont.mono fun _ h ↦ ((hf.continuous.comp h).sub continuous_const).continuousOn)
    (ae_continuousOn_ito_rhs_multi (hB.ae_continuous_multiLocalItoIntegral hc hG_loc) hd_int)
    (hfix T le_rfl) (hfix 0 zero_le) fun q hq ↦ hfix ⟨q, hq.1⟩ (NNReal.coe_le_coe.mp hq.2)

private lemma ito_formula_contDiffOn_multiLocal
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B σ : ι → ℝ≥0 → Ω → ℝ} {X b : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f U) {T : ℝ≥0}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hX_mem : ∀ᵐ ω ∂P, ∀ t ≤ T, X t ω ∈ U) (hσ : ∀ i, LocallyBrownianIntegrable ℱ P (σ i))
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω = X 0 ω + multiLocalItoIntegral hB σ t ω + ∫ s in Iic t, b s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, f (X t ω) - f (X 0 ω) =
      multiLocalItoIntegral hB (fun i s ω' ↦ (Iic T).indicator (fun _ ↦
        U.indicator (deriv f) (predictableLeftSample X s ω') * σ i s ω') s) t ω +
      ∫ s in Iic t, (deriv f (X s ω) * b s ω +
        (1 / 2 : ℝ) * deriv (deriv f) (X s ω) * ∑ i : ι, (σ i s ω) ^ 2) ∂nnvolume := by
  -- Step 1: Exhaust `U` by compactly contained open sets `W_n` with global `C²` extensions `g_n`.
  have hHf (i : ι) := locallyBrownianIntegrable_deriv_comp_mul_on hU hf hX_ad hX_cont hX_mem (hσ i)
  have hext (n : ℕ) := exists_contDiff_two_eq_on_open_nhds_of_isCompact hU
    (isCompact_closure_openExhaustion U n) (closure_openExhaustion_subset hU n) hf
  choose W_n g_n hWn_open hKn_sub hWn_sub hgn_c2 hgn_eq using hext
  have hloc_eq (n : ℕ) (t : ℝ≥0) (ht : t ≤ T) : ∀ᵐ ω ∂P, (∀ s ≤ T, X s ω ∈ W_n n) →
      multiLocalItoIntegral hB (fun i s ω' ↦ (Iic T).indicator (fun _ ↦
        U.indicator (deriv f) (predictableLeftSample X s ω') * σ i s ω') s) t ω =
      multiLocalItoIntegral hB
        (fun i s ω' ↦ deriv (g_n n) (predictableLeftSample X s ω') * σ i s ω') t ω := by
    have hHg (i : ι) := locallyBrownianIntegrable_deriv_comp_mul (hgn_c2 n) hX_ad hX_cont (hσ i)
    filter_upwards [hX_cont,
      ae_all_iff.mpr fun i : ι ↦ ((hB.coord_isFilteredPreBrownianReal i).localItoIntegral_sub_indist
        (hc i) (hHf i) (hHg i)).ae_eq_eval t,
      ae_all_iff.mpr fun i : ι ↦
        (hB.coord_isFilteredPreBrownianReal i).localItoIntegral_eq_zero_on_event_ae (hc i)
          ((hHf i).sub (hHg i)) t] with ω hcX hsub hzero hmemW
    simp only [multiLocalItoIntegral_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h0 : (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        ((fun s ω' ↦ (Iic T).indicator (fun _ ↦
          U.indicator (deriv f) (predictableLeftSample X s ω') * σ i s ω') s) -
          fun s ω' ↦ deriv (g_n n) (predictableLeftSample X s ω') * σ i s ω') t ω = 0 :=
      hzero i fun s hs ↦ by
        have hsT : s ∈ Iic T := hs.2.trans ht
        have hxW : X s ω ∈ W_n n := hmemW s hsT
        have hdg : deriv (g_n n) (X s ω) = deriv f (X s ω) :=
          Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem ((hWn_open n).mem_nhds hxW)
            fun y hy ↦ hgn_eq n y hy)
        simp only [Pi.sub_apply, predictableLeftSample_eq_of_continuous hcX s,
          indicator_of_mem hsT, indicator_of_mem (hWn_sub n hxW), hdg, sub_self]
    have hsub_i := hsub i
    dsimp only [Pi.sub_apply] at hsub_i
    linarith
  -- Step 2: Establish path continuity on `[0, T]` and drift integrability.
  have hcont_f : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ f (X t ω) - f (X 0 ω)) (Icc 0 T) :=
    (hX_cont.and hX_mem).mono fun _ ⟨hcX, hmem⟩ ↦
      ((hf.continuousOn.comp hcX.continuousOn fun s (hs : s ∈ Icc 0 T) ↦ hmem s hs.2).sub
        continuousOn_const)
  have hd_int : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ deriv f (X s ω) * b s ω +
      (1 / 2 : ℝ) * deriv (deriv f) (X s ω) * ∑ i : ι, (σ i s ω) ^ 2) (Iic T) nnvolume := by
    have hdf1 : ContDiffOn ℝ 1 (deriv f) U := hf.deriv_of_isOpen (m := 1) hU le_rfl
    have hddf0 : ContDiffOn ℝ 0 (deriv (deriv f)) U := hdf1.deriv_of_isOpen (m := 0) hU le_rfl
    filter_upwards [hX_cont, hX_mem, hb,
      ae_all_iff.mpr fun i : ι ↦ (hσ i).ae_integrableOn_sq] with ω hcX hmem hbω hσsq
    have h := integrableOn_ito_multi_drift
      (hdf1.continuousOn.comp hcX.continuousOn fun s (hs : s ∈ Icc 0 T) ↦ hmem s hs.2)
      (hddf0.continuousOn.comp hcX.continuousOn fun s (hs : s ∈ Icc 0 T) ↦ hmem s hs.2)
      hbω (fun i ↦ hσsq i T)
    exact h.1.add h.2
  -- Step 3: Cover the compact path image `X(·, ω) '' [0, T]` by some `W_n` and extend to `[0, T]`.
  have hpoint (t : ℝ≥0) (ht : t ≤ T) : (fun ω ↦ f (X t ω) - f (X 0 ω)) =ᵐ[P] fun ω ↦
      multiLocalItoIntegral hB (fun i s ω' ↦ (Iic T).indicator (fun _ ↦
        U.indicator (deriv f) (predictableLeftSample X s ω') * σ i s ω') s) t ω +
      ∫ s in Iic t, (deriv f (X s ω) * b s ω +
        (1 / 2 : ℝ) * deriv (deriv f) (X s ω) * ∑ i : ι, (σ i s ω) ^ 2) ∂nnvolume := by
    filter_upwards [hX_cont, hX_mem, ae_all_iff.mpr fun n ↦
        ito_formula_contDiff_multiLocal hB hc (hgn_c2 n) hX_ad hX_cont hσ hb hX,
      ae_all_iff.mpr fun n ↦ hloc_eq n t ht] with ω hcX hmem hgn_ito hlocω
    have hK_cpct : IsCompact ((fun s ↦ X s ω) '' Icc 0 T) :=
      isCompact_Icc.image_of_continuousOn hcX.continuousOn
    obtain ⟨F, hF⟩ := hK_cpct.elim_finite_subcover (openExhaustion U) (isOpen_openExhaustion U)
      fun x ⟨s, hs, hxs⟩ ↦ Set.mem_iUnion.mpr (hxs ▸ mem_openExhaustion_eventually hU (hmem s hs.2))
    let n := F.sup id
    have hmemW (s : ℝ≥0) (hs : s ≤ T) : X s ω ∈ W_n n := by
      obtain ⟨k, hkF, hxk⟩ := Set.mem_iUnion₂.mp (hF ⟨s, ⟨zero_le, hs⟩, rfl⟩)
      exact hKn_sub n (subset_closure (monotone_openExhaustion U (Finset.le_sup (f := id) hkF) hxk))
    have h1 := hgn_ito n t ht
    rw [hgn_eq n _ (hmemW t ht), hgn_eq n _ (hmemW 0 zero_le), ← hlocω n hmemW] at h1
    refine h1.trans (congrArg _ (setIntegral_congr_fun measurableSet_Iic fun s hs ↦ ?_))
    have hxW : X s ω ∈ W_n n := hmemW s (hs.trans ht)
    have hge_ev : g_n n =ᶠ[𝓝 (X s ω)] f :=
      Filter.eventually_of_mem ((hWn_open n).mem_nhds hxW) fun y hy ↦ hgn_eq n y hy
    have hdg_ev : deriv (g_n n) =ᶠ[𝓝 (X s ω)] deriv f := hge_ev.deriv
    rw [hdg_ev.self_of_nhds, hdg_ev.deriv_eq]
  exact ae_forall_Iic_of_rat_and_T hcont_f
    (ae_continuousOn_ito_rhs_multi (hB.ae_continuous_multiLocalItoIntegral hc hHf) hd_int)
    (hpoint T le_rfl) (hpoint 0 zero_le) fun q hq ↦ hpoint ⟨q, hq.1⟩ (NNReal.coe_le_coe.mp hq.2)

private lemma ae_integrableOn_of_locallyBounded {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {g μ : ℝ≥0 → Ω → ℝ}
    (hg_pred : IsStronglyPredictable ℱ g) (hμ_pred : IsStronglyPredictable ℱ μ)
    (hg_bdd : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∃ C : ℝ, ∀ s ∈ Ioc 0 T, |g s ω| ≤ C)
    (hμ_int : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦ μ s ω) (Ioc 0 T) nnvolume) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦ g s ω * μ s ω) (Ioc 0 T) nnvolume := by
  filter_upwards [hg_bdd, hμ_int] with ω hgb hμi T
  obtain ⟨C, hC⟩ := hgb T
  refine ((hμi T).norm.const_mul (max C 0)).mono'
    ((((hg_pred.mul hμ_pred).mono ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right ((hC s hs).trans (le_max_left _ _)) (abs_nonneg _))

private lemma locallyBrownianIntegrable_mul_of_ae_bdd {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {g σ : ℝ≥0 → Ω → ℝ}
    (hg_pred : IsStronglyPredictable ℱ g)
    (hg_bdd : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∃ C : ℝ, ∀ s ∈ Ioc 0 T, |g s ω| ≤ C)
    (hσ : LocallyBrownianIntegrable ℱ P σ) :
    LocallyBrownianIntegrable ℱ P (fun t ω ↦ g t ω * σ t ω) := by
  refine ⟨hg_pred.mul hσ.isStronglyPredictable, ?_⟩
  filter_upwards [hg_bdd, hσ.ae_memLp] with ω hgb hm T
  obtain ⟨C, hC⟩ := hgb T
  rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← nnvolume_def]
  have hm' : MemLp (fun s ↦ σ s ω) 2 (nnvolume.restrict (Ioc 0 T)) := by
    simpa only [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← nnvolume_def]
      using hm T
  refine (hm'.const_mul (max C 0)).mono
    ((((hg_pred.mul hσ.isStronglyPredictable).mono ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right C 0)]
      exact mul_le_mul_of_nonneg_right ((hC s hs).trans (le_max_left _ _)) (abs_nonneg _))

end PrivateHelpers

namespace ProbabilityTheory

/-! ### 2. `C²` Itô formulas, product rule, and exponential time-multiplication -/

section ItoFormulas

variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
  {X Y : ℝ≥0 → Ω → ℝ} {X₀ Y₀ : Ω → ℝ}
  {a c : ℝ≥0 → Ω → ℝ} {b d : ι → ℝ≥0 → Ω → ℝ}

/-- **Open-domain one-dimensional `C²` Itô formula** for `IsFilteredMultiItoProcess`: if `X`
takes values in an open set `U ⊆ ℝ` almost surely and `F : ℝ → ℝ` is measurable and `C²` on `U`,
then `F ∘ X` is a filtered multi-Brownian Itô process with initial value `F ∘ X₀`, drift
`F'(X) a + (1 / 2) F''(X) ∑_i (b_i)²`, and diffusions `i ↦ F'(X) b_i`. -/
theorem IsFilteredMultiItoProcess.comp_contDiffOn
    (hX : IsFilteredMultiItoProcess ℱ B P X X₀ a b)
    {U : Set ℝ} (hU : IsOpen U) {F : ℝ → ℝ} (hF : ContDiffOn ℝ 2 F U) (hF_meas : Measurable F)
    (hXU : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω ∈ U) :
    IsFilteredMultiItoProcess ℱ B P (fun t ω ↦ F (X t ω)) (fun ω ↦ F (X₀ ω))
      (fun t ω ↦ deriv F (X t ω) * a t ω +
        (1 / 2 : ℝ) * deriv (deriv F) (X t ω) * ∑ i : ι, (b i t ω) ^ 2)
      (fun i t ω ↦ deriv F (X t ω) * b i t ω) := by
  -- Step 1: Establish strong predictability and local boundedness of `F'(X)` and `F''(X)`.
  have hB := hX.isFilteredIndepPreBrownian
  have hprob := hB.isProbabilityMeasure
  have hF'_pred : IsStronglyPredictable ℱ (fun s ω ↦ deriv F (X s ω)) :=
    ((measurable_deriv F).comp hX.isStronglyPredictable_X.measurable).stronglyMeasurable
  have hF''_pred : IsStronglyPredictable ℱ (fun s ω ↦ deriv (deriv F) (X s ω)) :=
    ((measurable_deriv (deriv F)).comp hX.isStronglyPredictable_X.measurable).stronglyMeasurable
  have hdf1 : ContinuousOn (deriv F) U := (hF.deriv_of_isOpen (m := 1) hU le_rfl).continuousOn
  have hddf0 : ContinuousOn (deriv (deriv F)) U :=
    ((hF.deriv_of_isOpen (m := 1) hU le_rfl).deriv_of_isOpen (m := 0) hU le_rfl).continuousOn
  have hbdd : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∃ C : ℝ, ∀ s ∈ Ioc 0 T,
      |deriv F (X s ω)| ≤ C ∧ |deriv (deriv F) (X s ω)| ≤ C := by
    filter_upwards [hX.ae_continuous_X, hXU] with ω hcX hUω T
    obtain ⟨C₁, hC₁⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
      (hdf1.comp hcX.continuousOn fun s _ ↦ hUω s)
    obtain ⟨C₂, hC₂⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
      (hddf0.comp hcX.continuousOn fun s _ ↦ hUω s)
    refine ⟨max C₁ C₂, fun s hs ↦ ⟨?_, ?_⟩⟩
    · have h1 : |deriv F (X s ω)| ≤ C₁ := by
        simpa only [Real.norm_eq_abs, Function.comp_apply] using hC₁ s ⟨zero_le, hs.2⟩
      exact h1.trans (le_max_left _ _)
    · have h2 : |deriv (deriv F) (X s ω)| ≤ C₂ := by
        simpa only [Real.norm_eq_abs, Function.comp_apply] using hC₂ s ⟨zero_le, hs.2⟩
      exact h2.trans (le_max_right _ _)
  -- Step 2: Verify local Brownian integrability of `F'(X) b_i` and integrability of the drift.
  have hsum_pred : IsStronglyPredictable ℱ (fun s ω ↦ ∑ i : ι, (b i s ω) ^ 2) :=
    isStronglyPredictable_sum fun i ↦
      (hX.locallyBrownianIntegrable_diff i).isStronglyPredictable.pow 2
  have hsum_int : ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      IntegrableOn (fun s ↦ ∑ i : ι, (b i s ω) ^ 2) (Ioc 0 T) nnvolume := by
    filter_upwards [ae_all_iff.mpr fun i : ι ↦
      (hX.locallyBrownianIntegrable_diff i).ae_integrableOn_sq] with ω hω T
    exact integrable_finsetSum Finset.univ fun i _ ↦ hω i T
  have hF'b_loc (i : ι) : LocallyBrownianIntegrable ℱ P (fun s ω ↦ deriv F (X s ω) * b i s ω) :=
    locallyBrownianIntegrable_mul_of_ae_bdd hF'_pred
      (hbdd.mono fun _ h T ↦ let ⟨C, hC⟩ := h T; ⟨C, fun s hs ↦ (hC s hs).1⟩)
      (hX.locallyBrownianIntegrable_diff i)
  have hdrift_int : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn
      (fun s ↦ deriv F (X s ω) * a s ω +
        (1 / 2 : ℝ) * deriv (deriv F) (X s ω) * ∑ i : ι, (b i s ω) ^ 2) (Ioc 0 T) nnvolume := by
    have h1 := ae_integrableOn_of_locallyBounded hF'_pred hX.isStronglyPredictable_drift
      (hbdd.mono fun _ h T ↦ let ⟨C, hC⟩ := h T; ⟨C, fun s hs ↦ (hC s hs).1⟩)
      hX.ae_integrableOn_drift
    have h2 := ae_integrableOn_of_locallyBounded (hF''_pred.const_mul (1 / 2)) hsum_pred
      (hbdd.mono fun _ h T ↦ let ⟨C, hC⟩ := h T; ⟨(1 / 2 : ℝ) * max C 0, fun s hs ↦ by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact mul_le_mul_of_nonneg_left ((hC s hs).2.trans (le_max_left _ _)) (by norm_num)⟩)
      hsum_int
    filter_upwards [h1, h2] with _ i1 i2 T
    exact (i1 T).add (i2 T)
  have hFX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ F (X t ω)) := by
    filter_upwards [hX.ae_continuous_X, hXU] with _ hcX hUω
    exact hF.continuousOn.comp_continuous hcX hUω
  refine ⟨hB, hX.ae_continuous_B,
    (hF_meas.comp hX.isStronglyPredictable_X.measurable).stronglyMeasurable, hFX_cont,
    (hF'_pred.mul hX.isStronglyPredictable_drift).add
      ((hF''_pred.const_mul (1 / 2)).mul hsum_pred),
    hdrift_int, hF'b_loc, ?_⟩
  -- Step 3: Reduce indistinguishability to fixed times `T` via `ito_formula_contDiffOn_multiLocal`.
  rw [indist_iff_forall_ae_eq hFX_cont (by
    filter_upwards [hdrift_int,
      hB.ae_continuous_multiLocalItoIntegral hX.ae_continuous_B hF'b_loc] with _ hi hcI
    exact (continuous_const.add (continuous_integral_Ioc_of_forall_integrable hi)).add hcI)]
  intro T
  have hX_rep : ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω = X 0 ω + multiLocalItoIntegral hB b t ω + ∫ s in Iic t, a s ω ∂nnvolume := by
    filter_upwards [hX.eq_indist, hX.zero_ae_eq] with ω hω h0 t _
    have ht := hω t
    have h0' : X 0 ω = X₀ ω := h0
    rw [integral_Iic_eq_Ioc]
    linarith
  have hito := ito_formula_contDiffOn_multiLocal hB hX.ae_continuous_B hU hF (T := T)
    (fun t ↦ (hX.stronglyAdapted_X t).measurable) hX.ae_continuous_X
    (hXU.mono fun _ h t _ ↦ h t) hX.locallyBrownianIntegrable_diff
    (hX.ae_integrableOn_drift.mono fun _ hi ↦ (integrableOn_Iic_iff_Ioc T).mpr (hi T)) hX_rep
  have hHf (i : ι) := locallyBrownianIntegrable_deriv_comp_mul_on hU hF (T := T)
    (fun t ↦ (hX.stronglyAdapted_X t).measurable) hX.ae_continuous_X
    (hXU.mono fun _ h t _ ↦ h t) (hX.locallyBrownianIntegrable_diff i)
  filter_upwards [hito, hX.ae_continuous_X, hXU, hX.zero_ae_eq,
    ae_all_iff.mpr fun i : ι ↦ ((hB.coord_isFilteredPreBrownianReal i).localItoIntegral_sub_indist
      (hX.ae_continuous_B i) (hHf i) (hF'b_loc i)).ae_eq_eval T,
    ae_all_iff.mpr fun i : ι ↦
      (hB.coord_isFilteredPreBrownianReal i).localItoIntegral_eq_zero_on_event_ae
        (hX.ae_continuous_B i) ((hHf i).sub (hF'b_loc i)) T]
    with ω hitoω hcX hUω hX0 hsub hzero
  have hmi_eq : multiLocalItoIntegral hB (fun i s ω' ↦ (Iic T).indicator (fun _ ↦
      U.indicator (deriv F) (predictableLeftSample X s ω') * b i s ω') s) T ω =
      multiLocalItoIntegral hB (fun i s ω' ↦ deriv F (X s ω') * b i s ω') T ω := by
    simp only [multiLocalItoIntegral_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h0 : (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        ((fun s ω' ↦ (Iic T).indicator (fun _ ↦
          U.indicator (deriv F) (predictableLeftSample X s ω') * b i s ω') s) -
          fun s ω' ↦ deriv F (X s ω') * b i s ω') T ω = 0 :=
      hzero i fun s hs ↦ by
        simp only [Pi.sub_apply, indicator_of_mem (show s ∈ Iic T from hs.2),
          predictableLeftSample_eq_of_continuous hcX s, indicator_of_mem (hUω s), sub_self]
    have hsub_i := hsub i
    dsimp only [Pi.sub_apply] at hsub_i
    linarith
  have h1 := hitoω T le_rfl
  rw [hX0, hmi_eq, integral_Iic_eq_Ioc] at h1
  linarith

/-- **Global one-dimensional `C²` Itô formula** for `IsFilteredMultiItoProcess`. -/
theorem IsFilteredMultiItoProcess.comp_contDiff
    (hX : IsFilteredMultiItoProcess ℱ B P X X₀ a b) {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) :
    IsFilteredMultiItoProcess ℱ B P (fun t ω ↦ F (X t ω)) (fun ω ↦ F (X₀ ω))
      (fun t ω ↦ deriv F (X t ω) * a t ω +
        (1 / 2 : ℝ) * deriv (deriv F) (X t ω) * ∑ i : ι, (b i t ω) ^ 2)
      (fun i t ω ↦ deriv F (X t ω) * b i t ω) :=
  hX.comp_contDiffOn isOpen_univ hF.contDiffOn hF.continuous.measurable
    (.of_forall fun _ _ ↦ trivial)

/-- **Stopped one-dimensional `C²` Itô formula on an open set `U ⊆ ℝ`** for
`IsFilteredMultiItoProcess`. -/
theorem IsFilteredMultiItoProcess.stoppedProcess_comp_contDiffOn
    (hX : IsFilteredMultiItoProcess ℱ B P X X₀ a b)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {U : Set ℝ} (hU : IsOpen U) {F : ℝ → ℝ} (hF : ContDiffOn ℝ 2 F U) (hF_meas : Measurable F)
    (hXU : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → X t ω ∈ U) :
    IsFilteredMultiItoProcess ℱ B P (MeasureTheory.stoppedProcess (fun t ω ↦ F (X t ω)) τ)
      (fun ω ↦ F (X₀ ω))
      (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then
        deriv F (X t ω) * a t ω +
          (1 / 2 : ℝ) * deriv (deriv F) (X t ω) * ∑ i : ι, (b i t ω) ^ 2 else 0)
      (fun i t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then deriv F (X t ω) * b i t ω else 0) := by
  have hstop_mem : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, MeasureTheory.stoppedProcess X τ t ω ∈ U := by
    filter_upwards [hXU] with ω hω t
    by_cases hle : (t : WithTop ℝ≥0) ≤ τ ω
    · rw [MeasureTheory.stoppedProcess_eq_of_le hle]
      exact hω t hle
    · cases hτw : τ ω with
      | top => exact absurd (hτw ▸ le_top) hle
      | coe u =>
        rw [MeasureTheory.stoppedProcess_eq_of_ge (lt_of_not_ge hle).le,
          show (τ ω).untopA = u by rw [hτw]; rfl]
        exact hω u (hτw ▸ le_rfl)
  have hbase := (hX.stoppedProcess hτ).comp_contDiffOn hU hF hF_meas hstop_mem
  have hX_eq : (fun (t : ℝ≥0) ω ↦ F (MeasureTheory.stoppedProcess X τ t ω)) =
      MeasureTheory.stoppedProcess (fun t ω ↦ F (X t ω)) τ := by
    ext t ω
    by_cases hle : (t : WithTop ℝ≥0) ≤ τ ω
    · rw [MeasureTheory.stoppedProcess_eq_of_le hle, MeasureTheory.stoppedProcess_eq_of_le hle]
    · have hge := (lt_of_not_ge hle).le
      rw [MeasureTheory.stoppedProcess_eq_of_ge hge, MeasureTheory.stoppedProcess_eq_of_ge hge]
  have ha_eq : (fun (t : ℝ≥0) ω ↦ deriv F (MeasureTheory.stoppedProcess X τ t ω) *
        (if (t : WithTop ℝ≥0) ≤ τ ω then a t ω else 0) +
      (1 / 2 : ℝ) * deriv (deriv F) (MeasureTheory.stoppedProcess X τ t ω) *
        ∑ i : ι, (if (t : WithTop ℝ≥0) ≤ τ ω then b i t ω else 0) ^ 2) =
      fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then
        deriv F (X t ω) * a t ω +
          (1 / 2 : ℝ) * deriv (deriv F) (X t ω) * ∑ i : ι, (b i t ω) ^ 2 else 0 := by
    ext t ω
    by_cases hle : (t : WithTop ℝ≥0) ≤ τ ω
    · simp only [hle, ↓reduceIte, MeasureTheory.stoppedProcess_eq_of_le hle]
    · simp only [hle, ↓reduceIte, mul_zero, zero_pow two_ne_zero, Finset.sum_const_zero, add_zero]
  have hb_eq : (fun (i : ι) (t : ℝ≥0) ω ↦ deriv F (MeasureTheory.stoppedProcess X τ t ω) *
        (if (t : WithTop ℝ≥0) ≤ τ ω then b i t ω else 0)) =
      fun (i : ι) (t : ℝ≥0) ω ↦
        if (t : WithTop ℝ≥0) ≤ τ ω then deriv F (X t ω) * b i t ω else 0 := by
    ext i t ω
    by_cases hle : (t : WithTop ℝ≥0) ≤ τ ω
    · simp only [hle, ↓reduceIte, MeasureTheory.stoppedProcess_eq_of_le hle]
    · simp only [hle, ↓reduceIte, mul_zero]
  rwa [hX_eq, ha_eq, hb_eq] at hbase

private lemma deriv_sq_and_second :
    deriv (fun x : ℝ ↦ x ^ 2) = (fun x : ℝ ↦ 2 * x) ∧
    deriv (deriv (fun x : ℝ ↦ x ^ 2)) = fun _ : ℝ ↦ (2 : ℝ) := by
  have hd1 : deriv (fun x : ℝ ↦ x ^ 2) = fun x : ℝ ↦ 2 * x := by
    ext x
    simp [pow_one, mul_comm]
  exact ⟨hd1, by rw [hd1]; ext x; simp⟩

/-- **Squaring rule** for `IsFilteredMultiItoProcess`: `X^2` has initial value `X₀^2`, drift
`2 X a + ∑_i (b_i)^2`, and diffusions `i ↦ 2 X b_i`. -/
theorem IsFilteredMultiItoProcess.sq
    (hX : IsFilteredMultiItoProcess ℱ B P X X₀ a b) :
    IsFilteredMultiItoProcess ℱ B P (fun t ω ↦ (X t ω) ^ 2) (fun ω ↦ (X₀ ω) ^ 2)
      (fun t ω ↦ 2 * X t ω * a t ω + ∑ i : ι, (b i t ω) ^ 2)
      (fun i t ω ↦ 2 * X t ω * b i t ω) := by
  have hcomp := hX.comp_contDiff (show ContDiff ℝ 2 (fun x : ℝ ↦ x ^ 2) by
    simpa only [id_eq] using (contDiff_id (𝕜 := ℝ) (E := ℝ)).pow 2)
  obtain ⟨hd1, hd2⟩ := deriv_sq_and_second
  have hsum_pred : IsStronglyPredictable ℱ (fun t ω ↦ ∑ i : ι, (b i t ω) ^ 2) :=
    isStronglyPredictable_sum fun i ↦
      (hX.locallyBrownianIntegrable_diff i).isStronglyPredictable.pow 2
  refine hcomp.congr_ae hcomp.isStronglyPredictable_X
    (((hX.isStronglyPredictable_X.const_mul 2).mul hX.isStronglyPredictable_drift).add hsum_pred)
    (fun i ↦ (hX.isStronglyPredictable_X.const_mul 2).mul
      (hX.locallyBrownianIntegrable_diff i).isStronglyPredictable)
    (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ ↦ rfl)
    (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by rw [hd2, hd1]; ring)
    (fun _ _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by rw [hd1])

/-- **Itô product rule** for two `IsFilteredMultiItoProcess`es driven by the same `(ℱ, B, P)`,
derived by polarizing `(((hX.add hY).sq.sub hX.sq).sub hY.sq).smul (1 / 2)`. -/
theorem IsFilteredMultiItoProcess.mul
    (hX : IsFilteredMultiItoProcess ℱ B P X X₀ a b)
    (hY : IsFilteredMultiItoProcess ℱ B P Y Y₀ c d) :
    IsFilteredMultiItoProcess ℱ B P (fun t ω ↦ X t ω * Y t ω) (fun ω ↦ X₀ ω * Y₀ ω)
      (fun t ω ↦ X t ω * c t ω + Y t ω * a t ω + ∑ i : ι, b i t ω * d i t ω)
      (fun i t ω ↦ X t ω * d i t ω + Y t ω * b i t ω) := by
  have hpol := (((hX.add hY).sq.sub hX.sq).sub hY.sq).smul (1 / 2)
  have hsum_bd_pred : IsStronglyPredictable ℱ (fun t ω ↦ ∑ i : ι, b i t ω * d i t ω) :=
    isStronglyPredictable_sum fun i ↦
      (hX.locallyBrownianIntegrable_diff i).isStronglyPredictable.mul
        (hY.locallyBrownianIntegrable_diff i).isStronglyPredictable
  refine hpol.congr_ae (hX.isStronglyPredictable_X.mul hY.isStronglyPredictable_X)
    (((hX.isStronglyPredictable_X.mul hY.isStronglyPredictable_drift).add
      (hY.isStronglyPredictable_X.mul hX.isStronglyPredictable_drift)).add hsum_bd_pred)
    (fun i ↦ (hX.isStronglyPredictable_X.mul
        (hY.locallyBrownianIntegrable_diff i).isStronglyPredictable).add
      (hY.isStronglyPredictable_X.mul
        (hX.locallyBrownianIntegrable_diff i).isStronglyPredictable))
    (.of_forall fun _ _ ↦ by simp only [Pi.sub_apply, Pi.add_apply]; ring)
    (.of_forall fun _ ↦ by simp only [Pi.sub_apply, Pi.add_apply]; ring)
    (fun _ ↦ .of_forall fun ω ↦ .of_forall fun s ↦ by
      simp only [Pi.sub_apply, Pi.add_apply]
      have hsum : ∑ i : ι, (b i s ω + d i s ω) ^ 2 - ∑ i : ι, (b i s ω) ^ 2 -
          ∑ i : ι, (d i s ω) ^ 2 = 2 * ∑ i : ι, b i s ω * d i s ω := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      linarith)
    (fun _ _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by
      simp only [Pi.add_apply]
      ring)

/-- **Exponential time-multiplication rule** (`t ↦ e^{c t} X_t`) for
`IsFilteredMultiItoProcess`, giving drift `e^{c t} (c X_t + a_t)` and diffusions
`i ↦ e^{c t} b^{(i)}_t`. -/
theorem IsFilteredMultiItoProcess.exp_mul (c : ℝ)
    (hX : IsFilteredMultiItoProcess ℱ B P X X₀ a b) :
    IsFilteredMultiItoProcess ℱ B P (fun t ω ↦ Real.exp (c * (t : ℝ)) * X t ω) X₀
      (fun t ω ↦ Real.exp (c * (t : ℝ)) * (c * X t ω + a t ω))
      (fun i t ω ↦ Real.exp (c * (t : ℝ)) * b i t ω) := by
  have hE_cont : Continuous (fun r : ℝ ↦ Real.exp (c * r)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hE := IsFilteredMultiItoProcess.of_hasDerivAt hX.isFilteredIndepPreBrownian
    hX.ae_continuous_B (fun r ↦ Real.exp (c * r)) (fun r ↦ c * Real.exp (c * r))
    (fun r ↦ by simpa [mul_comm] using ((hasDerivAt_id r).const_mul c).exp)
    (continuous_const.mul hE_cont)
  have hE_pred : IsStronglyPredictable ℱ (fun t (_ : Ω) ↦ Real.exp (c * (t : ℝ))) :=
    hE.isStronglyPredictable_X
  refine (hE.mul hX).congr_ae (hE_pred.mul hX.isStronglyPredictable_X)
    (hE_pred.mul ((hX.isStronglyPredictable_X.const_mul c).add hX.isStronglyPredictable_drift))
    (fun i ↦ hE_pred.mul (hX.locallyBrownianIntegrable_diff i).isStronglyPredictable)
    (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ ↦ by simp)
    (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by
      simp only [zero_mul, Finset.sum_const_zero, add_zero]
      ring)
    (fun _ _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by simp)

end ItoFormulas

/-! ### 3. Domain-authentic `[Nontrivial]` witnesses on `MultiWienerSpace (Fin 2)` -/

section Witnesses

private lemma nontrivial_multiWienerSpace_fin2 : Nontrivial (MultiWienerSpace (Fin 2)) :=
  ⟨fun _ _ ↦ 0, fun _ _ ↦ ContinuousMap.const unitInterval 1,
    fun h ↦ zero_ne_one (congrArg (fun f : MultiWienerSpace (Fin 2) ↦ f 0 0 0) h)⟩

private lemma sum_sq_multiWienerCoord_isFilteredMultiItoProcess :
    IsFilteredMultiItoProcess (multiWienerFiltration (Fin 2))
      (multiWienerCoord (κ := Fin 2)) (multiWienerMeasure (Fin 2))
      (fun t (ω : MultiWienerSpace (Fin 2)) ↦
        (multiWienerCoord 0 t ω) ^ 2 + (multiWienerCoord 1 t ω) ^ 2)
      (fun _ ↦ 0) (fun _ _ ↦ 2) (fun k t ω ↦ 2 * multiWienerCoord k t ω) := by
  have hB : IsFilteredIndepPreBrownian (multiWienerFiltration (Fin 2))
      (multiWienerCoord (κ := Fin 2)) (multiWienerMeasure (Fin 2)) :=
    isFilteredIndepPreBrownian_multiWienerCoord
  have hc : ∀ k : Fin 2, ∀ᵐ ω ∂(multiWienerMeasure (Fin 2)),
      Continuous (fun t ↦ multiWienerCoord k t ω) :=
    fun k ↦ .of_forall (continuous_multiWienerCoord k)
  have hW_pred (k : Fin 2) :
      IsStronglyPredictable (multiWienerFiltration (Fin 2)) (multiWienerCoord k) :=
    (adapted_multiWienerCoord k).stronglyAdapted.isStronglyPredictable_of_continuous
      (continuous_multiWienerCoord k)
  have hsum := ((IsFilteredMultiItoProcess.of_brownian hB hc (hW_pred 0)).sq).add
    ((IsFilteredMultiItoProcess.of_brownian hB hc (hW_pred 1)).sq)
  refine hsum.congr_ae hsum.isStronglyPredictable_X stronglyMeasurable_const
    (fun k ↦ (hW_pred k).const_mul 2) (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ ↦ by simp)
    (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by
      simp only [Pi.add_apply, Fin.sum_univ_two]
      norm_num)
    (fun k _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by fin_cases k <;> simp)

/-- **Positive witness on `MultiWienerSpace (Fin 2)`**: on the nontrivial two-dimensional product
Wiener space, the radial squared norm `(W^{(0)}_t)^2 + (W^{(1)}_t)^2` is an
`IsFilteredMultiItoProcess` with initial value `0`, constant Itô drift `2`, and coordinate
diffusions `k ↦ 2 * W^{(k)}_t`. -/
theorem exists_isFilteredMultiItoProcess_sum_sq :
    Nontrivial (MultiWienerSpace (Fin 2)) ∧
    IsFilteredMultiItoProcess (multiWienerFiltration (Fin 2))
      (multiWienerCoord (κ := Fin 2)) (multiWienerMeasure (Fin 2))
      (fun t (ω : MultiWienerSpace (Fin 2)) ↦
        (multiWienerCoord 0 t ω) ^ 2 + (multiWienerCoord 1 t ω) ^ 2)
      (fun _ ↦ 0) (fun _ _ ↦ 2) (fun k t ω ↦ 2 * multiWienerCoord k t ω) ∧
    ((fun t (ω : MultiWienerSpace (Fin 2)) ↦
        (multiWienerCoord 0 t ω) ^ 2 + (multiWienerCoord 1 t ω) ^ 2) ≡ᵐ[multiWienerMeasure (Fin 2)]
      fun t ω ↦ 2 * (t : ℝ) +
        multiLocalItoIntegral (isFilteredIndepPreBrownian_multiWienerCoord (κ := Fin 2))
          (fun k s ω' ↦ 2 * multiWienerCoord k s ω') t ω) := by
  have hito := sum_sq_multiWienerCoord_isFilteredMultiItoProcess
  refine ⟨nontrivial_multiWienerSpace_fin2, hito, ?_⟩
  filter_upwards [hito.eq_indist] with ω hω t
  have ht := hω t
  rwa [zero_add, setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
    ENNReal.coe_toReal, mul_comm (t : ℝ) 2] at ht

/-- **Negative witness on `MultiWienerSpace (Fin 2)`**: omitting the two-dimensional Itô drift `2`
breaks `IsFilteredMultiItoProcess`, since `(W^{(0)}_t)^2 + (W^{(1)}_t)^2` does not satisfy
`IsFilteredMultiItoProcess` with drift `0` and diffusions `k ↦ 2 * W^{(k)}_t`. -/
theorem exists_not_isFilteredMultiItoProcess_wrong_drift :
    Nontrivial (MultiWienerSpace (Fin 2)) ∧
    ¬ IsFilteredMultiItoProcess (multiWienerFiltration (Fin 2))
      (multiWienerCoord (κ := Fin 2)) (multiWienerMeasure (Fin 2))
      (fun t (ω : MultiWienerSpace (Fin 2)) ↦
        (multiWienerCoord 0 t ω) ^ 2 + (multiWienerCoord 1 t ω) ^ 2)
      (fun _ ↦ 0) (fun _ _ ↦ 0) (fun k t ω ↦ 2 * multiWienerCoord k t ω) := by
  refine ⟨nontrivial_multiWienerSpace_fin2, fun hbad ↦ ?_⟩
  have hgood := sum_sq_multiWienerCoord_isFilteredMultiItoProcess
  have hae : ∀ᵐ _ ∂(multiWienerMeasure (Fin 2)), (2 : ℝ) = 0 := by
    filter_upwards [hgood.eq_indist, hbad.eq_indist] with ω hg hb
    have h1 := hg 1
    have h2 := hb 1
    simp only [zero_add, setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
      ENNReal.coe_toReal, NNReal.coe_one, one_mul, integral_zero] at h1 h2
    linarith
  obtain ⟨_, h20⟩ := hae.exists
  exact two_ne_zero h20

end Witnesses

end ProbabilityTheory

end
end
