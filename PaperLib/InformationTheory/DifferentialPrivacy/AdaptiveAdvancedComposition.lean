module

public import PaperLib.InformationTheory.DifferentialPrivacy.PureDecomposition
public import PaperLib.InformationTheory.DifferentialPrivacy.GaussianDifferentialPrivacy.Composition

import PaperLib.InformationTheory.DifferentialPrivacy.ApproxComposition
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.RadonNikodym
import Mathlib.Probability.Kernel.RadonNikodym

/-!
# Adaptive Advanced Composition for Differential Privacy

This module formalizes sublinear adaptive advanced composition and privacy budget calibration
for $(\varepsilon, \delta)$-differential privacy on arbitrary countably generated measurable spaces,
reusing the canonical sequence-valued adaptive composition operators
`InformationTheory.adaptiveKernelCompose` and `InformationTheory.adaptiveCompose` on `Fin k → Θ`
and the prefix-append measurable equivalence `InformationTheory.finSnocMeasurableEquiv`:

1. **Pure adaptive advanced composition**: sub-Gaussian moment-generating function bounds for the
   adaptive log-likelihood ratio via `ProbabilityTheory.rnDeriv_measure_compProd`,
   `MeasurableEmbedding.rnDeriv_map` along `InformationTheory.finSnocMeasurableEquiv`, and
   `InformationTheory.IsApproxIndistinguishable.integral_exp_mul_llr_le`, followed by Chernoff
   tail calibration.
2. **Linear and general adaptive advanced composition**: $k$-step adaptive mixture decomposition
   via `InformationTheory.kernel_approxIndistinguishable_pure_decomposition`, linear
   $(k\varepsilon_0, k\delta_0)$ composition, and full sublinear
   $(\varepsilon, k\delta_0 + \delta')$ adaptive composition with Dwork--Roth--Vadhan calibration.
3. **Raw-family and mechanism wrappers with concrete witnesses**: wrapper theorems for
   `InformationTheory.adaptiveCompose` and dataset-parametrized mechanisms, together with positive
   adaptive `Bool` and negative zero-noise witnesses.

## Main declarations

- `InformationTheory.IsApproxIndistinguishable.integral_exp_mul_llr_adaptiveKernelCompose_le`:
  inductive MGF bound for the adaptive log-likelihood ratio.
- `InformationTheory.IsApproxIndistinguishable.adaptiveKernelCompose_pure`,
  `InformationTheory.IsDifferentiallyPrivate.adaptiveKernelCompose_pure`,
  `InformationTheory.IsApproxIndistinguishable.adaptiveCompose_pure`,
  `InformationTheory.IsDifferentiallyPrivate.adaptiveCompose_pure`:
  pure adaptive advanced composition theorems.
- `InformationTheory.IsApproxIndistinguishable.adaptiveKernelCompose_linear`,
  `InformationTheory.IsApproxIndistinguishable.adaptiveCompose_linear`:
  linear adaptive composition bounds.
- `InformationTheory.IsApproxIndistinguishable.adaptiveKernelCompose`,
  `InformationTheory.IsApproxIndistinguishable.adaptiveKernelCompose_cor321`,
  `InformationTheory.IsDifferentiallyPrivate.adaptiveKernelCompose`,
  `InformationTheory.IsDifferentiallyPrivate.adaptiveKernelCompose_cor321`,
  `InformationTheory.IsApproxIndistinguishable.adaptiveCompose`,
  `InformationTheory.IsApproxIndistinguishable.adaptiveCompose_cor321`,
  `InformationTheory.IsDifferentiallyPrivate.adaptiveCompose`,
  `InformationTheory.IsDifferentiallyPrivate.adaptiveCompose_cor321`:
  general $(\varepsilon, \delta)$ adaptive advanced composition and privacy budget calibration.
- `InformationTheory.exists_isApproxIndistinguishable_adaptiveKernelCompose`,
  `InformationTheory.not_isApproxIndistinguishable_adaptiveKernelCompose_zero`:
  adaptive `Bool` non-vacuity witness and zero-noise failure counterexample.

## References

* Rustem Islamov, Samuel Horvath, Aurelien Lucchi, Peter Richtarik, Eduard Gorbunov, *Double
  Momentum and Error Feedback for Clipping with Fast Rates and Differential Privacy*,
  arXiv:2502.11682 (2026) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

open PaperLib.InformationTheory

namespace InformationTheory

/-! ### Local countably generated and log-likelihood transport helpers -/

section Helpers

private lemma countablyGenerated_of_measurableEquiv {α β : Type*}
    [mα : MeasurableSpace α] [mβ : MeasurableSpace β]
    [MeasurableSpace.CountablyGenerated α] (e : α ≃ᵐ β) :
    MeasurableSpace.CountablyGenerated β := by
  have hm : mβ = mα.comap e.symm := le_antisymm
    (fun s hs ↦ ⟨e ⁻¹' s, e.measurable hs, by simp⟩)
    e.symm.measurable.comap_le
  rw [hm]
  exact MeasurableSpace.CountablyGenerated.comap e.symm

private lemma countablyGenerated_finFun {Θ : Type*} [MeasurableSpace Θ]
    [MeasurableSpace.CountablyGenerated Θ] :
    ∀ k : ℕ, MeasurableSpace.CountablyGenerated (Fin k → Θ)
  | 0 => by
    have : Countable (Fin 0 → Θ) := inferInstance
    infer_instance
  | k + 1 => by
    have : MeasurableSpace.CountablyGenerated (Fin k → Θ) := countablyGenerated_finFun k
    exact countablyGenerated_of_measurableEquiv (finSnocMeasurableEquiv Θ k)

private lemma llr_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμν : μ ≪ ν) (e : α ≃ᵐ β) :
    (fun x ↦ llr (μ.map e) (ν.map e) (e x)) =ᵐ[μ] llr μ ν := by
  have hrn := hμν.ae_le (e.measurableEmbedding.rnDeriv_map μ ν)
  filter_upwards [hrn] with x hx
  simp only [llr_def, hx]

end Helpers

/-! ### Pure adaptive advanced composition -/

section PureAdaptiveComposition

private lemma ae_compProd_rnDeriv_pos {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ ν : Measure α} (κ : Kernel α β) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμν : μ ≪ ν) : ∀ᵐ p ∂(μ ⊗ₘ κ), 0 < (μ.rnDeriv ν p.1).toReal := by
  refine Measure.ae_compProd_of_ae_fst (μ := μ)
    (p := fun a ↦ 0 < (μ.rnDeriv ν a).toReal) κ
    (measurableSet_lt measurable_const (Measure.measurable_rnDeriv μ ν).ennreal_toReal) ?_
  filter_upwards [Measure.rnDeriv_pos hμν, hμν.ae_le (Measure.rnDeriv_lt_top μ ν)] with a h1 h2
  exact ENNReal.toReal_pos h1.ne' h2.ne

private lemma ae_compProd_kernel_rnDeriv_mem_Icc {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace.CountablyGenerated β] {ε₀ : ℝ}
    (μ : Measure α) (κ₀ η₀ : Kernel α β) [IsMarkovKernel κ₀] [IsMarkovKernel η₀]
    (hInd : ∀ a, IsApproxIndistinguishable ε₀ 0 (κ₀ a) (η₀ a)) :
    ∀ᵐ p ∂(μ ⊗ₘ κ₀),
      (κ₀.rnDeriv η₀ p.1 p.2).toReal ∈ Set.Icc (Real.exp (-ε₀)) (Real.exp ε₀) := by
  refine Measure.ae_compProd_of_ae_ae
    (((Kernel.measurable_rnDeriv κ₀ η₀).ennreal_toReal) measurableSet_Icc)
    (Filter.Eventually.of_forall fun a ↦ ?_)
  filter_upwards [(hInd a).ae_toReal_rnDeriv_mem_Icc,
    (hInd a).absolutelyContinuous.ae_le
      (Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ₀) (η := η₀) (a := a))] with b hb heq
  rwa [heq]

private lemma abs_log_le_of_mem_Icc {ε₀ x : ℝ}
    (hx : x ∈ Set.Icc (Real.exp (-ε₀)) (Real.exp ε₀)) : |Real.log x| ≤ ε₀ :=
  abs_le.mpr ⟨(Real.log_exp (-ε₀)).symm.trans_le (Real.log_le_log (Real.exp_pos _) hx.1),
    (Real.log_le_log ((Real.exp_pos (-ε₀)).trans_le hx.1) hx.2).trans_eq (Real.log_exp ε₀)⟩

private lemma adaptiveKernelCompose_ac_and_llr_bound {Θ : Type*} [MeasurableSpace Θ]
    [MeasurableSpace.CountablyGenerated Θ] {ε₀ : ℝ} :
    ∀ (k : ℕ) (κ η : (i : Fin k) → Kernel (Fin i → Θ) Θ)
      [∀ i, IsMarkovKernel (κ i)] [∀ i, IsMarkovKernel (η i)],
      (∀ i h, IsApproxIndistinguishable ε₀ 0 (κ i h) (η i h)) →
      adaptiveKernelCompose k κ ≪ adaptiveKernelCompose k η ∧
        adaptiveKernelCompose k η ≪ adaptiveKernelCompose k κ ∧
        ∀ᵐ p ∂adaptiveKernelCompose k κ,
          |llr (adaptiveKernelCompose k κ) (adaptiveKernelCompose k η) p| ≤ k * ε₀
  | 0, κ, η, _, _, _ => by
    rw [adaptiveKernelCompose_zero, adaptiveKernelCompose_zero]
    refine ⟨Measure.AbsolutelyContinuous.rfl, Measure.AbsolutelyContinuous.rfl, ?_⟩
    filter_upwards [llr_self (Measure.dirac (Fin.elim0 : Fin 0 → Θ))] with p hp
    simp [hp]
  | k + 1, κ, η, hκ, hη, hInd => by
    have : MeasurableSpace.CountablyGenerated (Fin k → Θ) := countablyGenerated_finFun k
    let κ_pre : (i : Fin k) → Kernel (Fin i → Θ) Θ := fun i ↦ κ i.castSucc
    let η_pre : (i : Fin k) → Kernel (Fin i → Θ) Θ := fun i ↦ η i.castSucc
    have _ : ∀ i, IsMarkovKernel (κ_pre i) := fun i ↦ hκ i.castSucc
    have _ : ∀ i, IsMarkovKernel (η_pre i) := fun i ↦ hη i.castSucc
    obtain ⟨ih_acL, ih_acR, ih_bd⟩ := adaptiveKernelCompose_ac_and_llr_bound k κ_pre η_pre
      fun i h ↦ hInd i.castSucc h
    let μ := adaptiveKernelCompose k κ_pre
    let ν := adaptiveKernelCompose k η_pre
    let κ₀ : Kernel (Fin k → Θ) Θ := κ (Fin.last k)
    let η₀ : Kernel (Fin k → Θ) Θ := η (Fin.last k)
    have h_acL_pre : μ ⊗ₘ κ₀ ≪ ν ⊗ₘ η₀ := Measure.AbsolutelyContinuous.compProd ih_acL
      (Filter.Eventually.of_forall fun h ↦ (hInd (Fin.last k) h).absolutelyContinuous)
    have h_acR_pre : ν ⊗ₘ η₀ ≪ μ ⊗ₘ κ₀ := Measure.AbsolutelyContinuous.compProd ih_acR
      (Filter.Eventually.of_forall fun h ↦ (hInd (Fin.last k) h).symm.absolutelyContinuous)
    let e := finSnocMeasurableEquiv Θ k
    rw [adaptiveKernelCompose_succ, adaptiveKernelCompose_succ]
    refine ⟨h_acL_pre.map e.measurable, h_acR_pre.map e.measurable, ?_⟩
    have h_rn := h_acL_pre.ae_le (rnDeriv_measure_compProd μ ν κ₀ η₀)
    have h_fst_bd : ∀ᵐ p ∂(μ ⊗ₘ κ₀), |llr μ ν p.1| ≤ k * ε₀ := Measure.ae_compProd_of_ae_fst κ₀
      (measurableSet_le (continuous_abs.measurable.comp (measurable_llr μ ν)) measurable_const)
      ih_bd
    have h_pre_bd : ∀ᵐ p ∂(μ ⊗ₘ κ₀),
        |llr (μ ⊗ₘ κ₀) (ν ⊗ₘ η₀) p| ≤ ((k + 1 : ℕ) : ℝ) * ε₀ := by
      filter_upwards [h_rn, h_fst_bd, ae_compProd_rnDeriv_pos κ₀ ih_acL,
        ae_compProd_kernel_rnDeriv_mem_Icc μ κ₀ η₀ (hInd (Fin.last k))]
        with p hrn hbd1 hpos1 hk_Icc
      have hpos2 : 0 < (κ₀.rnDeriv η₀ p.1 p.2).toReal := (Real.exp_pos (-ε₀)).trans_le hk_Icc.1
      rw [llr, hrn, ENNReal.toReal_mul, Real.log_mul hpos1.ne' hpos2.ne', ← llr,
        show ((k + 1 : ℕ) : ℝ) * ε₀ = k * ε₀ + ε₀ by push_cast; ring]
      exact (abs_add_le _ _).trans (add_le_add hbd1 (abs_log_le_of_mem_Icc hk_Icc))
    rw [e.measurableEmbedding.ae_map_iff]
    filter_upwards [llr_map_measurableEquiv h_acL_pre e, h_pre_bd] with p hp_llr hp_bd
    rwa [hp_llr]

/-- Inductive MGF bound for the log-likelihood ratio of $k$-step adaptive kernel composition under
pure $(\varepsilon_0, 0)$-indistinguishability. -/
theorem IsApproxIndistinguishable.integral_exp_mul_llr_adaptiveKernelCompose_le {Θ : Type*}
    [MeasurableSpace Θ] [MeasurableSpace.CountablyGenerated Θ] {ε₀ lam : ℝ} :
    ∀ (k : ℕ) (κ η : (i : Fin k) → Kernel (Fin i → Θ) Θ)
      [∀ i, IsMarkovKernel (κ i)] [∀ i, IsMarkovKernel (η i)],
      0 ≤ lam →
      (∀ i h, IsApproxIndistinguishable ε₀ 0 (κ i h) (η i h)) →
      ∫ p, Real.exp (lam * llr (adaptiveKernelCompose k κ) (adaptiveKernelCompose k η) p)
          ∂(adaptiveKernelCompose k κ) ≤
        Real.exp (k * (lam * ε₀ * (Real.exp ε₀ - 1) + ε₀ ^ 2 * lam ^ 2 / 2))
  | 0, κ, η, _, _, _, _ => by
    rw [adaptiveKernelCompose_zero, adaptiveKernelCompose_zero]
    simp only [Nat.cast_zero, zero_mul, Real.exp_zero]
    have heq :
        (fun p ↦ Real.exp (lam * llr (Measure.dirac Fin.elim0) (Measure.dirac Fin.elim0) p))
          =ᵐ[Measure.dirac (Fin.elim0 : Fin 0 → Θ)] fun _ ↦ 1 := by
      filter_upwards [llr_self (Measure.dirac (Fin.elim0 : Fin 0 → Θ))] with p hp; simp [hp]
    rw [integral_congr_ae heq]; simp
  | k + 1, κ, η, hκ, hη, hlam, hInd => by
    have : MeasurableSpace.CountablyGenerated (Fin k → Θ) := countablyGenerated_finFun k
    let κ_pre : (i : Fin k) → Kernel (Fin i → Θ) Θ := fun i ↦ κ i.castSucc
    let η_pre : (i : Fin k) → Kernel (Fin i → Θ) Θ := fun i ↦ η i.castSucc
    have _ : ∀ i, IsMarkovKernel (κ_pre i) := fun i ↦ hκ i.castSucc
    have _ : ∀ i, IsMarkovKernel (η_pre i) := fun i ↦ hη i.castSucc
    let μ := adaptiveKernelCompose k κ_pre
    let ν := adaptiveKernelCompose k η_pre
    let κ₀ : Kernel (Fin k → Θ) Θ := κ (Fin.last k)
    let η₀ : Kernel (Fin k → Θ) Θ := η (Fin.last k)
    have hInd_pre : ∀ i h, IsApproxIndistinguishable ε₀ 0 (κ_pre i h) (η_pre i h) :=
      fun i h ↦ hInd i.castSucc h
    have ih := integral_exp_mul_llr_adaptiveKernelCompose_le k κ_pre η_pre hlam hInd_pre
    obtain ⟨ih_acL, _, ih_bd⟩ := adaptiveKernelCompose_ac_and_llr_bound k κ_pre η_pre hInd_pre
    have h_acL : μ ⊗ₘ κ₀ ≪ ν ⊗ₘ η₀ := Measure.AbsolutelyContinuous.compProd ih_acL
      (Filter.Eventually.of_forall fun h ↦ (hInd (Fin.last k) h).absolutelyContinuous)
    have h_rn := h_acL.ae_le (rnDeriv_measure_compProd μ ν κ₀ η₀)
    have h_fst_bd : ∀ᵐ p ∂(μ ⊗ₘ κ₀), |llr μ ν p.1| ≤ k * ε₀ := Measure.ae_compProd_of_ae_fst κ₀
      (measurableSet_le (continuous_abs.measurable.comp (measurable_llr μ ν)) measurable_const)
      ih_bd
    have h_fst_pos := ae_compProd_rnDeriv_pos κ₀ ih_acL
    have h_ker_Icc := ae_compProd_kernel_rnDeriv_mem_Icc μ κ₀ η₀ (hInd (Fin.last k))
    let f : (Fin k → Θ) × Θ → ℝ := fun p ↦
      Real.exp (lam * llr μ ν p.1) * Real.exp (lam * Real.log (κ₀.rnDeriv η₀ p.1 p.2).toReal)
    have hf_meas : Measurable f :=
      (Measurable.exp (measurable_const.mul ((measurable_llr μ ν).comp measurable_fst))).mul
        (Measurable.exp (measurable_const.mul
          ((Kernel.measurable_rnDeriv κ₀ η₀).ennreal_toReal.log)))
    have hf_ae : (fun p ↦ Real.exp (lam * llr (μ ⊗ₘ κ₀) (ν ⊗ₘ η₀) p)) =ᵐ[μ ⊗ₘ κ₀] f := by
      filter_upwards [h_rn, h_fst_pos, h_ker_Icc] with p hrn hpos1 ⟨hlow2, _⟩
      have hpos2 : 0 < (κ₀.rnDeriv η₀ p.1 p.2).toReal := (Real.exp_pos (-ε₀)).trans_le hlow2
      rw [llr, hrn, ENNReal.toReal_mul, Real.log_mul hpos1.ne' hpos2.ne', ← llr]
      dsimp only [f]; rw [← Real.exp_add]; congr 1; ring
    have hf_int : Integrable f (μ ⊗ₘ κ₀) := by
      refine (integrable_const (Real.exp (lam * ((k + 1 : ℕ) * ε₀)))).mono'
        hf_meas.aestronglyMeasurable ?_
      filter_upwards [h_fst_bd, h_ker_Icc] with p hbd1 hk_Icc
      have hsum_le : llr μ ν p.1 + Real.log (κ₀.rnDeriv η₀ p.1 p.2).toReal ≤
          ((k + 1 : ℕ) : ℝ) * ε₀ := by
        rw [show ((k + 1 : ℕ) : ℝ) * ε₀ = k * ε₀ + ε₀ by push_cast; ring]
        exact add_le_add ((le_abs_self _).trans hbd1)
          ((le_abs_self _).trans (abs_log_le_of_mem_Icc hk_Icc))
      dsimp only [f]
      rw [← Real.exp_add, show lam * llr μ ν p.1 + lam * Real.log (κ₀.rnDeriv η₀ p.1 p.2).toReal
        = lam * (llr μ ν p.1 + Real.log (κ₀.rnDeriv η₀ p.1 p.2).toReal) by ring,
        Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left hsum_le hlam
    set C : ℝ := Real.exp (lam * ε₀ * (Real.exp ε₀ - 1) + ε₀ ^ 2 * lam ^ 2 / 2)
    have h_step_bound : ∀ a : Fin k → Θ,
        ∫ b, Real.exp (lam * Real.log (κ₀.rnDeriv η₀ a b).toReal) ∂(κ₀ a) ≤ C := fun a ↦ by
      have hae : (fun b ↦ Real.exp (lam * Real.log (κ₀.rnDeriv η₀ a b).toReal)) =ᵐ[κ₀ a]
          fun b ↦ Real.exp (lam * llr (κ₀ a) (η₀ a) b) := by
        filter_upwards [(hInd (Fin.last k) a).absolutelyContinuous.ae_le
          (Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ₀) (η := η₀) (a := a))] with b hb
        simp [llr, hb]
      rw [integral_congr_ae hae]
      exact (hInd (Fin.last k) a).integral_exp_mul_llr_le hlam
    have h_int_pre : Integrable (fun a ↦ Real.exp (lam * llr μ ν a)) μ := by
      refine (integrable_const (Real.exp (lam * (k * ε₀)))).mono'
        (Measurable.exp (measurable_const.mul (measurable_llr μ ν))).aestronglyMeasurable ?_
      filter_upwards [ih_bd] with a ha
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) ha) hlam
    let e := finSnocMeasurableEquiv Θ k
    have he_map :
        ∫ q, Real.exp (lam * llr ((μ ⊗ₘ κ₀).map e) ((ν ⊗ₘ η₀).map e) q) ∂((μ ⊗ₘ κ₀).map e) =
          ∫ p, Real.exp (lam * llr (μ ⊗ₘ κ₀) (ν ⊗ₘ η₀) p) ∂(μ ⊗ₘ κ₀) := by
      refine (MeasureTheory.integral_map (μ := μ ⊗ₘ κ₀)
        (f := fun q ↦ Real.exp (lam * llr ((μ ⊗ₘ κ₀).map e) ((ν ⊗ₘ η₀).map e) q))
        e.measurable.aemeasurable
        (Measurable.exp (measurable_const.mul (measurable_llr _ _))).aestronglyMeasurable).trans
        (integral_congr_ae ?_)
      filter_upwards [llr_map_measurableEquiv h_acL e] with p hp; simp [hp]
    rw [adaptiveKernelCompose_succ, adaptiveKernelCompose_succ, he_map]
    calc
      ∫ p, Real.exp (lam * llr (μ ⊗ₘ κ₀) (ν ⊗ₘ η₀) p) ∂(μ ⊗ₘ κ₀)
          = ∫ p, f p ∂(μ ⊗ₘ κ₀) := integral_congr_ae hf_ae
      _ = ∫ a, ∫ b, Real.exp (lam * llr μ ν a) *
            Real.exp (lam * Real.log (κ₀.rnDeriv η₀ a b).toReal) ∂(κ₀ a) ∂μ :=
          Measure.integral_compProd hf_int
      _ = ∫ a, Real.exp (lam * llr μ ν a) *
            (∫ b, Real.exp (lam * Real.log (κ₀.rnDeriv η₀ a b).toReal) ∂(κ₀ a)) ∂μ :=
          integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ integral_const_mul _ _)
      _ ≤ ∫ a, Real.exp (lam * llr μ ν a) * C ∂μ := integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun _ ↦
            mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ (Real.exp_pos _).le))
          (h_int_pre.mul_const C)
          (Filter.Eventually.of_forall fun a ↦
            mul_le_mul_of_nonneg_left (h_step_bound a) (Real.exp_pos _).le)
      _ = (∫ a, Real.exp (lam * llr μ ν a) ∂μ) * C := integral_mul_const _ _
      _ ≤ Real.exp (k * (lam * ε₀ * (Real.exp ε₀ - 1) + ε₀ ^ 2 * lam ^ 2 / 2)) * C :=
          mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
      _ = Real.exp (((k + 1 : ℕ) : ℝ) *
            (lam * ε₀ * (Real.exp ε₀ - 1) + ε₀ ^ 2 * lam ^ 2 / 2)) := by
          dsimp only [C]; rw [← Real.exp_add]; congr 1; push_cast; ring

/-- Pure adaptive advanced composition: $k$-step adaptive composition of
$(\varepsilon_0, 0)$-indistinguishable Markov kernels on `Fin i → Θ` satisfies
$(\sqrt{2 k \ln(1/\delta')} \varepsilon_0 + k \varepsilon_0 (e^{\varepsilon_0} - 1), \delta')$-
approximate indistinguishability for any $\delta' \in (0, 1]$. -/
theorem IsApproxIndistinguishable.adaptiveKernelCompose_pure {Θ : Type*} [MeasurableSpace Θ]
    [MeasurableSpace.CountablyGenerated Θ] {k : ℕ} {ε₀ δ' : ℝ}
    {κ η : (i : Fin k) → Kernel (Fin i → Θ) Θ}
    [∀ i, IsMarkovKernel (κ i)] [∀ i, IsMarkovKernel (η i)]
    (hδ'0 : 0 < δ') (hδ'1 : δ' ≤ 1)
    (hInd : ∀ i h, IsApproxIndistinguishable ε₀ 0 (κ i h) (η i h)) :
    IsApproxIndistinguishable
      (Real.sqrt (2 * k * Real.log (1 / δ')) * ε₀ + k * ε₀ * (Real.exp ε₀ - 1)) δ'
      (adaptiveKernelCompose k κ) (adaptiveKernelCompose k η) := by
  have : MeasurableSpace.CountablyGenerated (Fin k → Θ) := countablyGenerated_finFun k
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Nat.cast_zero, mul_zero, zero_mul, Real.sqrt_zero, add_zero,
      adaptiveKernelCompose_zero]
    exact (isApproxIndistinguishable_zero_zero_refl (Measure.dirac Fin.elim0)).mono le_rfl hδ'0.le
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
  let h₀ : Fin (⟨0, hk_pos⟩ : Fin k).val → Θ := Fin.elim0
  have _ : IsProbabilityMeasure (κ ⟨0, hk_pos⟩ h₀) := IsMarkovKernel.isProbabilityMeasure h₀
  have _ : IsProbabilityMeasure (η ⟨0, hk_pos⟩ h₀) := IsMarkovKernel.isProbabilityMeasure h₀
  have hε₀ : 0 ≤ ε₀ := (hInd ⟨0, hk_pos⟩ h₀).nonneg_of_zero
  by_cases hε0 : ε₀ = 0
  · subst hε0
    have hkeq : κ = η := funext fun i ↦ Kernel.ext fun h ↦ (hInd i h).eq_of_zero_zero
    rw [hkeq]; simp only [mul_zero, Real.exp_zero, sub_self, add_zero]
    exact (isApproxIndistinguishable_zero_zero_refl (adaptiveKernelCompose k η)).mono le_rfl
      hδ'0.le
  have hε_pos : 0 < ε₀ := lt_of_le_of_ne hε₀ (Ne.symm hε0)
  set ε : ℝ := Real.sqrt (2 * k * Real.log (1 / δ')) * ε₀ + k * ε₀ * (Real.exp ε₀ - 1)
  rcases eq_or_lt_of_le hδ'1 with rfl | hδ'_lt
  · rw [isApproxIndistinguishable_iff_forall]
    intro E _
    rw [approxIndistinguishableReal_iff]
    have hP1 : (adaptiveKernelCompose k κ).real E ≤ 1 :=
      (measureReal_mono (Set.subset_univ E)).trans_eq probReal_univ
    have hQ1 : (adaptiveKernelCompose k η).real E ≤ 1 :=
      (measureReal_mono (Set.subset_univ E)).trans_eq probReal_univ
    have hη_nn : 0 ≤ Real.exp ε * (adaptiveKernelCompose k η).real E :=
      mul_nonneg (Real.exp_pos ε).le measureReal_nonneg
    have hκ_nn : 0 ≤ Real.exp ε * (adaptiveKernelCompose k κ).real E :=
      mul_nonneg (Real.exp_pos ε).le measureReal_nonneg
    exact ⟨by linarith, by linarith⟩
  have hlog_pos : 0 < Real.log (1 / δ') := Real.log_pos ((one_lt_div hδ'0).mpr hδ'_lt)
  have hkR_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  let lam : ℝ := Real.sqrt (2 * Real.log (1 / δ') / (k * ε₀ ^ 2))
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (div_pos (mul_pos two_pos hlog_pos)
    (mul_pos hkR_pos (sq_pos_of_pos hε_pos)))
  have tail_bound : ∀ (κ₁ η₁ : (i : Fin k) → Kernel (Fin i → Θ) Θ)
      [∀ i, IsMarkovKernel (κ₁ i)] [∀ i, IsMarkovKernel (η₁ i)],
      (∀ i h, IsApproxIndistinguishable ε₀ 0 (κ₁ i h) (η₁ i h)) →
      (adaptiveKernelCompose k κ₁).real
        {p | ε < llr (adaptiveKernelCompose k κ₁) (adaptiveKernelCompose k η₁) p} ≤ δ' := by
    intro κ₁ η₁ _ _ hInd₁
    let P := adaptiveKernelCompose k κ₁
    let Q := adaptiveKernelCompose k η₁
    obtain ⟨_, _, h_bd⟩ := adaptiveKernelCompose_ac_and_llr_bound k κ₁ η₁ hInd₁
    have hmgf := IsApproxIndistinguishable.integral_exp_mul_llr_adaptiveKernelCompose_le
      k κ₁ η₁ hlam_pos.le hInd₁
    have hf_int : Integrable (fun p ↦ Real.exp (lam * llr P Q p)) P := by
      refine (integrable_const (Real.exp (lam * (k * ε₀)))).mono'
        (Measurable.exp (measurable_const.mul (measurable_llr P Q))).aestronglyMeasurable ?_
      filter_upwards [h_bd] with p hp
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hp) hlam_pos.le
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun p ↦ (Real.exp_pos _).le) hf_int (Real.exp (lam * ε))
    have hmeas_le : P.real {p | ε < llr P Q p} ≤
        Real.exp (-lam * ε) * ∫ p, Real.exp (lam * llr P Q p) ∂P := by
      have hsub :
          {p | ε < llr P Q p} ⊆ {p | Real.exp (lam * ε) ≤ Real.exp (lam * llr P Q p)} :=
        fun _ hp ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hp) hlam_pos.le)
      have h1 := (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le).trans
        hmarkov
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-lam * ε)).le
      rwa [← mul_assoc, ← Real.exp_add, show -lam * ε + lam * ε = 0 by ring, Real.exp_zero,
        one_mul] at h2
    have hlam_sq : lam ^ 2 = 2 * Real.log (1 / δ') / (k * ε₀ ^ 2) :=
      Real.sq_sqrt (div_nonneg (mul_nonneg zero_le_two hlog_pos.le)
        (mul_nonneg (Nat.cast_nonneg k) (sq_nonneg ε₀)))
    have hprod_sq : lam * Real.sqrt (2 * k * Real.log (1 / δ')) * ε₀ = 2 * Real.log (1 / δ') := by
      rw [← Real.sqrt_sq (mul_nonneg (mul_nonneg hlam_pos.le (Real.sqrt_nonneg _)) hε₀),
        ← Real.sqrt_sq (mul_nonneg zero_le_two hlog_pos.le)]
      congr 1
      calc
        (lam * Real.sqrt (2 * k * Real.log (1 / δ')) * ε₀) ^ 2
            = lam ^ 2 * (Real.sqrt (2 * k * Real.log (1 / δ'))) ^ 2 * ε₀ ^ 2 := by ring
        _ = (2 * Real.log (1 / δ') / (k * ε₀ ^ 2)) * (2 * k * Real.log (1 / δ')) * ε₀ ^ 2 := by
            rw [hlam_sq, Real.sq_sqrt (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg k))
              hlog_pos.le)]
        _ = (2 * Real.log (1 / δ')) ^ 2 := by field_simp [hkR_pos.ne', hε_pos.ne']
    have hexp_eq : -lam * ε + k * (lam * ε₀ * (Real.exp ε₀ - 1) + ε₀ ^ 2 * lam ^ 2 / 2) =
        Real.log δ' := by
      have hk_term : (k : ℝ) * (ε₀ ^ 2 * lam ^ 2 / 2) = Real.log (1 / δ') := by
        rw [hlam_sq]; field_simp [hkR_pos.ne', hε_pos.ne']
      calc
        -lam * ε + k * (lam * ε₀ * (Real.exp ε₀ - 1) + ε₀ ^ 2 * lam ^ 2 / 2)
            = -(lam * Real.sqrt (2 * k * Real.log (1 / δ')) * ε₀) +
                (k : ℝ) * (ε₀ ^ 2 * lam ^ 2 / 2) := by dsimp only [ε]; ring
        _ = -(2 * Real.log (1 / δ')) + Real.log (1 / δ') := by rw [hprod_sq, hk_term]
        _ = Real.log δ' := by rw [one_div, Real.log_inv]; ring
    calc
      P.real {p | ε < llr P Q p}
          ≤ Real.exp (-lam * ε) * ∫ p, Real.exp (lam * llr P Q p) ∂P := hmeas_le
      _ ≤ Real.exp (-lam * ε) *
            Real.exp (k * (lam * ε₀ * (Real.exp ε₀ - 1) + ε₀ ^ 2 * lam ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
      _ = δ' := by rw [← Real.exp_add, hexp_eq, Real.exp_log hδ'0]
  obtain ⟨h_acL, h_acR, _⟩ := adaptiveKernelCompose_ac_and_llr_bound k κ η hInd
  exact isApproxIndistinguishable_of_ae_llr_tail h_acL h_acR
    (tail_bound κ η hInd) (tail_bound η κ fun i h ↦ (hInd i h).symm)

/-- Pure adaptive advanced composition (raw measurable family form) on `Fin k → Θ`. -/
theorem IsApproxIndistinguishable.adaptiveCompose_pure {Θ : Type*} [MeasurableSpace Θ]
    [MeasurableSpace.CountablyGenerated Θ] {k : ℕ} {ε₀ δ' : ℝ}
    {κ η : (i : Fin k) → (Fin i → Θ) → Measure Θ}
    (hκ : ∀ i, Measurable (κ i)) (hη : ∀ i, Measurable (η i))
    (hProb₁ : ∀ i h, IsProbabilityMeasure (κ i h))
    (hProb₂ : ∀ i h, IsProbabilityMeasure (η i h))
    (hδ'0 : 0 < δ') (hδ'1 : δ' ≤ 1)
    (hInd : ∀ i h, IsApproxIndistinguishable ε₀ 0 (κ i h) (η i h)) :
    IsApproxIndistinguishable
      (Real.sqrt (2 * k * Real.log (1 / δ')) * ε₀ + k * ε₀ * (Real.exp ε₀ - 1)) δ'
      (adaptiveCompose k κ hκ) (adaptiveCompose k η hη) := by
  have hm₁ : ∀ i, IsMarkovKernel ⟨κ i, hκ i⟩ := fun i ↦ ⟨hProb₁ i⟩
  have hm₂ : ∀ i, IsMarkovKernel ⟨η i, hη i⟩ := fun i ↦ ⟨hProb₂ i⟩
  rw [adaptiveCompose_def, adaptiveCompose_def]
  exact IsApproxIndistinguishable.adaptiveKernelCompose_pure hδ'0 hδ'1 hInd

/-- Pure adaptive advanced composition for dataset-parametrized Markov-kernel mechanisms on
`Fin k → Θ`. -/
theorem IsDifferentiallyPrivate.adaptiveKernelCompose_pure {Z Θ : Type*} [MeasurableSpace Θ]
    [MeasurableSpace.CountablyGenerated Θ] {n k : ℕ} {ε₀ δ' : ℝ}
    (A : (i : Fin k) → (Fin n → Z) → Kernel (Fin i → Θ) Θ)
    [∀ i S, IsMarkovKernel (A i S)]
    (hδ'0 : 0 < δ') (hδ'1 : δ' ≤ 1)
    (hDP : ∀ i h, IsDifferentiallyPrivate (fun S ↦ A i S h) ε₀ 0) :
    IsDifferentiallyPrivate (fun S ↦ adaptiveKernelCompose k fun i ↦ A i S)
      (Real.sqrt (2 * k * Real.log (1 / δ')) * ε₀ + k * ε₀ * (Real.exp ε₀ - 1)) δ' := by
  rw [isDifferentiallyPrivate_iff]
  intro S S' hAdj
  exact IsApproxIndistinguishable.adaptiveKernelCompose_pure hδ'0 hδ'1
    fun i h ↦ (isDifferentiallyPrivate_iff _ _ _).mp (hDP i h) S S' hAdj

/-- Pure adaptive advanced composition for dataset-parametrized raw measurable mechanism families on
`Fin k → Θ`. -/
theorem IsDifferentiallyPrivate.adaptiveCompose_pure {Z Θ : Type*} [MeasurableSpace Θ]
    [MeasurableSpace.CountablyGenerated Θ] {n k : ℕ} {ε₀ δ' : ℝ}
    (A : (i : Fin k) → (Fin i → Θ) → (Fin n → Z) → Measure Θ)
    (hA : ∀ i S, Measurable (fun h ↦ A i h S))
    (hProb : ∀ i h S, IsProbabilityMeasure (A i h S))
    (hδ'0 : 0 < δ') (hδ'1 : δ' ≤ 1)
    (hDP : ∀ i h, IsDifferentiallyPrivate (A i h) ε₀ 0) :
    IsDifferentiallyPrivate
      (fun S ↦ PaperLib.InformationTheory.adaptiveCompose k
        (fun i h ↦ A i h S) (fun i ↦ hA i S))
      (Real.sqrt (2 * k * Real.log (1 / δ')) * ε₀ + k * ε₀ * (Real.exp ε₀ - 1)) δ' := by
  rw [isDifferentiallyPrivate_iff]
  intro S S' hAdj
  exact IsApproxIndistinguishable.adaptiveCompose_pure (fun i ↦ hA i S) (fun i ↦ hA i S')
    (fun i h ↦ hProb i h S) (fun i h ↦ hProb i h S') hδ'0 hδ'1
    fun i h ↦ (isDifferentiallyPrivate_iff _ _ _).mp (hDP i h) S S' hAdj

end PureAdaptiveComposition

/-! ### General adaptive advanced composition, calibration, and witnesses -/

section AdvancedComposition

private lemma compProd_of_forall_eq_smul_add_smul {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [SFinite μ] (K K₁ K₂ : Kernel α β)
    [IsSFiniteKernel K] [IsSFiniteKernel K₁] [IsSFiniteKernel K₂]
    {a b : ℝ≥0∞} (hK : ∀ x, K x = a • K₁ x + b • K₂ x) :
    μ ⊗ₘ K = a • (μ ⊗ₘ K₁) + b • (μ ⊗ₘ K₂) := by
  ext s hs
  simp only [Measure.compProd_apply hs, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  have hfn : (fun x ↦ K x (Prod.mk x ⁻¹' s)) =
      fun x ↦ a * K₁ x (Prod.mk x ⁻¹' s) + b * K₂ x (Prod.mk x ⁻¹' s) := by
    ext x; simp [hK x, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  rw [hfn, lintegral_add_left ((Kernel.measurable_kernel_prodMk_left hs).const_mul a),
    lintegral_const_mul _ (Kernel.measurable_kernel_prodMk_left hs),
    lintegral_const_mul _ (Kernel.measurable_kernel_prodMk_left hs)]

private lemma adaptiveKernelCompose_mixture_decomp {Θ : Type*} [MeasurableSpace Θ] {δ₀ : ℝ}
    (hδ₀ : 0 ≤ δ₀) (hδ₁ : δ₀ ≤ 1) :
    ∀ (k : ℕ) (κ κ' κ_rem : (i : Fin k) → Kernel (Fin i → Θ) Θ)
      [∀ i, IsMarkovKernel (κ i)] [∀ i, IsMarkovKernel (κ' i)] [∀ i, IsMarkovKernel (κ_rem i)],
      (∀ i h, κ i h = ENNReal.ofReal (1 - δ₀) • κ' i h + ENNReal.ofReal δ₀ • κ_rem i h) →
      ∃ R : Measure (Fin k → Θ), IsProbabilityMeasure R ∧
        adaptiveKernelCompose k κ =
          ENNReal.ofReal ((1 - δ₀) ^ k) • adaptiveKernelCompose k κ' +
            ENNReal.ofReal (1 - (1 - δ₀) ^ k) • R
  | 0, κ, κ', _, _, _, _, _ => by
    rw [adaptiveKernelCompose_zero, adaptiveKernelCompose_zero]
    exact ⟨Measure.dirac Fin.elim0, inferInstance, by simp⟩
  | k + 1, κ, κ', κ_rem, hκ, hκ', hκ_rem, hdecomp => by
    let κ_pre : (i : Fin k) → Kernel (Fin i → Θ) Θ := fun i ↦ κ i.castSucc
    let κ'_pre : (i : Fin k) → Kernel (Fin i → Θ) Θ := fun i ↦ κ' i.castSucc
    let κr_pre : (i : Fin k) → Kernel (Fin i → Θ) Θ := fun i ↦ κ_rem i.castSucc
    have _ : ∀ i, IsMarkovKernel (κ_pre i) := fun i ↦ hκ i.castSucc
    have _ : ∀ i, IsMarkovKernel (κ'_pre i) := fun i ↦ hκ' i.castSucc
    have _ : ∀ i, IsMarkovKernel (κr_pre i) := fun i ↦ hκ_rem i.castSucc
    obtain ⟨R_pre, hR_prob, h_ih⟩ :=
      adaptiveKernelCompose_mixture_decomp hδ₀ hδ₁ k κ_pre κ'_pre κr_pre
        fun i h ↦ hdecomp i.castSucc h
    let P'_pre := adaptiveKernelCompose k κ'_pre
    let κ₀ := κ (Fin.last k); let κ'₀ := κ' (Fin.last k); let κr₀ := κ_rem (Fin.last k)
    let e := finSnocMeasurableEquiv Θ k
    have h1m_nn : 0 ≤ 1 - δ₀ := sub_nonneg.mpr hδ₁
    have hpow_nn : 0 ≤ (1 - δ₀) ^ k := pow_nonneg h1m_nn k
    have h1mpow_nn : 0 ≤ 1 - (1 - δ₀) ^ k :=
      sub_nonneg.mpr (pow_le_one₀ h1m_nn (sub_le_self 1 hδ₀))
    have hrem_mass_nn : 0 ≤ 1 - (1 - δ₀) ^ (k + 1) :=
      sub_nonneg.mpr (pow_le_one₀ h1m_nn (sub_le_self 1 hδ₀))
    have h_expand_prod :
        (adaptiveKernelCompose k κ_pre) ⊗ₘ κ₀ =
          ENNReal.ofReal ((1 - δ₀) ^ (k + 1)) • (P'_pre ⊗ₘ κ'₀) +
            (ENNReal.ofReal ((1 - δ₀) ^ k * δ₀) • (P'_pre ⊗ₘ κr₀) +
              ENNReal.ofReal (1 - (1 - δ₀) ^ k) • (R_pre ⊗ₘ κ₀)) := by
      rw [h_ih]
      change (ENNReal.ofReal ((1 - δ₀) ^ k) • P'_pre +
          ENNReal.ofReal (1 - (1 - δ₀) ^ k) • R_pre) ⊗ₘ κ₀ = _
      rw [Measure.compProd_add_left, Measure.compProd_smul_left, Measure.compProd_smul_left,
        compProd_of_forall_eq_smul_add_smul P'_pre κ₀ κ'₀ κr₀ (hdecomp (Fin.last k)),
        smul_add, smul_smul, smul_smul, ← ENNReal.ofReal_mul hpow_nn,
        ← ENNReal.ofReal_mul hpow_nn, pow_succ, add_assoc]
    have h_expand : adaptiveKernelCompose (k + 1) κ =
        ENNReal.ofReal ((1 - δ₀) ^ (k + 1)) • adaptiveKernelCompose (k + 1) κ' +
          (ENNReal.ofReal ((1 - δ₀) ^ k * δ₀) • (P'_pre ⊗ₘ κr₀).map e +
            ENNReal.ofReal (1 - (1 - δ₀) ^ k) • (R_pre ⊗ₘ κ₀).map e) := by
      rw [adaptiveKernelCompose_succ, adaptiveKernelCompose_succ, h_expand_prod,
        Measure.map_add _ _ e.measurable, Measure.map_add _ _ e.measurable,
        Measure.map_smul _ e.measurable.aemeasurable,
        Measure.map_smul _ e.measurable.aemeasurable,
        Measure.map_smul _ e.measurable.aemeasurable]
    by_cases hrem0 : 1 - (1 - δ₀) ^ (k + 1) = 0
    · have hδ_zero : δ₀ = 0 := by
        have hp1 : (1 - δ₀) ^ (k + 1) = 1 := by linarith
        by_contra hcon
        have hlt : (1 - δ₀) ^ (k + 1) < 1 :=
          pow_lt_one₀ h1m_nn (by linarith [lt_of_le_of_ne hδ₀ (Ne.symm hcon)]) (by omega)
        linarith
      subst hδ_zero
      refine ⟨(P'_pre ⊗ₘ κr₀).map e,
        (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance, ?_⟩
      rw [h_expand, hrem0]; simp
    have hrem_pos : 0 < 1 - (1 - δ₀) ^ (k + 1) := lt_of_le_of_ne hrem_mass_nn (Ne.symm hrem0)
    let M_rem : Measure (Fin (k + 1) → Θ) :=
      ENNReal.ofReal ((1 - δ₀) ^ k * δ₀) • (P'_pre ⊗ₘ κr₀).map e +
        ENNReal.ofReal (1 - (1 - δ₀) ^ k) • (R_pre ⊗ₘ κ₀).map e
    have hM_mass : M_rem Set.univ = ENNReal.ofReal (1 - (1 - δ₀) ^ (k + 1)) := by
      have hp1 : IsProbabilityMeasure ((P'_pre ⊗ₘ κr₀).map e) :=
        (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance
      have hp2 : IsProbabilityMeasure ((R_pre ⊗ₘ κ₀).map e) :=
        (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance
      simp only [M_rem, _root_.add_apply, _root_.smul_apply, smul_eq_mul, measure_univ, mul_one,
        ← ENNReal.ofReal_add (mul_nonneg hpow_nn hδ₀) h1mpow_nn]
      congr 1; ring
    let R : Measure (Fin (k + 1) → Θ) := ENNReal.ofReal ((1 - (1 - δ₀) ^ (k + 1))⁻¹) • M_rem
    have hR_prob' : IsProbabilityMeasure R := ⟨by
      rw [_root_.smul_apply, hM_mass, smul_eq_mul,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hrem_pos.le),
        inv_mul_cancel₀ hrem_pos.ne', ENNReal.ofReal_one]⟩
    refine ⟨R, hR_prob', ?_⟩
    rw [h_expand]; congr 1
    dsimp only [R]
    rw [smul_smul, ← ENNReal.ofReal_mul hrem_pos.le, mul_inv_cancel₀ hrem_pos.ne',
      ENNReal.ofReal_one, one_smul]

private lemma one_sub_pow_le_mul {δ₀ : ℝ} (hδ₀ : 0 ≤ δ₀) (hδ₁ : δ₀ ≤ 1) :
    ∀ k : ℕ, 1 - (1 - δ₀) ^ k ≤ k * δ₀
  | 0 => by simp
  | k + 1 => by
    have hpow_le : (1 - δ₀) ^ k ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hδ₁) (sub_le_self 1 hδ₀)
    calc
      1 - (1 - δ₀) ^ (k + 1) = (1 - (1 - δ₀) ^ k) + (1 - δ₀) ^ k * δ₀ := by ring
      _ ≤ k * δ₀ + 1 * δ₀ :=
          add_le_add (one_sub_pow_le_mul hδ₀ hδ₁ k) (mul_le_mul_of_nonneg_right hpow_le hδ₀)
      _ = ((k + 1 : ℕ) : ℝ) * δ₀ := by push_cast; ring

/-- Linear adaptive composition: $k$-step adaptive kernel composition of
$(\varepsilon_0, \delta_0)$-indistinguishable Markov kernels satisfies
$(k \varepsilon_0, k \delta_0)$-approximate indistinguishability. -/
theorem IsApproxIndistinguishable.adaptiveKernelCompose_linear {Θ : Type*} [MeasurableSpace Θ] :
    ∀ (k : ℕ) (ε₀ δ₀ : ℝ) (κ η : (i : Fin k) → Kernel (Fin i → Θ) Θ)
      [∀ i, IsMarkovKernel (κ i)] [∀ i, IsMarkovKernel (η i)],
      (∀ i h, IsApproxIndistinguishable ε₀ δ₀ (κ i h) (η i h)) →
      IsApproxIndistinguishable (k * ε₀) (k * δ₀)
        (adaptiveKernelCompose k κ) (adaptiveKernelCompose k η)
  | 0, _, _, _, _, _, _, _ => by
    rw [adaptiveKernelCompose_zero, adaptiveKernelCompose_zero]
    simp only [Nat.cast_zero, zero_mul]
    exact isApproxIndistinguishable_zero_zero_refl (Measure.dirac Fin.elim0)
  | k + 1, ε₀, δ₀, κ, η, hκ, hη, hInd => by
    let κ_pre : (i : Fin k) → Kernel (Fin i → Θ) Θ := fun i ↦ κ i.castSucc
    let η_pre : (i : Fin k) → Kernel (Fin i → Θ) Θ := fun i ↦ η i.castSucc
    have _ : ∀ i, IsMarkovKernel (κ_pre i) := fun i ↦ hκ i.castSucc
    have _ : ∀ i, IsMarkovKernel (η_pre i) := fun i ↦ hη i.castSucc
    have ih := adaptiveKernelCompose_linear k ε₀ δ₀ κ_pre η_pre fun i h ↦ hInd i.castSucc h
    let κ₀ := κ (Fin.last k); let η₀ := η (Fin.last k)
    have hcomp_eq : ∀ (m : Measure (Fin k → Θ)) (K : Kernel (Fin k → Θ) Θ)
        [IsSFiniteKernel K] [IsFiniteMeasure m],
        m ⊗ₘ K = m.bind fun a ↦ (K a).map (Prod.mk a) := by
      intro m K _ _
      have hm_meas : Measurable fun a ↦ (K a).map (Prod.mk a) :=
        Measure.measurable_of_measurable_coe _ fun s hs ↦ by
          simpa only [Measure.map_apply measurable_prodMk_left hs] using
            Kernel.measurable_kernel_prodMk_left hs
      ext s hs
      rw [Measure.compProd_apply hs, Measure.bind_apply hs hm_meas.aemeasurable]
      exact lintegral_congr fun a ↦ (Measure.map_apply measurable_prodMk_left hs).symm
    rw [adaptiveKernelCompose_succ, adaptiveKernelCompose_succ,
      hcomp_eq (adaptiveKernelCompose k κ_pre) κ₀,
      hcomp_eq (adaptiveKernelCompose k η_pre) η₀,
      show ((k + 1 : ℕ) : ℝ) * ε₀ = k * ε₀ + ε₀ by push_cast; ring,
      show ((k + 1 : ℕ) : ℝ) * δ₀ = k * δ₀ + δ₀ by push_cast; ring]
    exact (ih.bindProd_of_isProbabilityMeasure κ₀.measurable.aemeasurable
      η₀.measurable.aemeasurable (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)
      (hInd (Fin.last k))).map (finSnocMeasurableEquiv Θ k).measurable

/-- Linear adaptive composition (raw measurable family form) on `Fin k → Θ`. -/
theorem IsApproxIndistinguishable.adaptiveCompose_linear {Θ : Type*} [MeasurableSpace Θ]
    (k : ℕ) (ε₀ δ₀ : ℝ) {κ η : (i : Fin k) → (Fin i → Θ) → Measure Θ}
    (hκ : ∀ i, Measurable (κ i)) (hη : ∀ i, Measurable (η i))
    (hProb₁ : ∀ i h, IsProbabilityMeasure (κ i h))
    (hProb₂ : ∀ i h, IsProbabilityMeasure (η i h))
    (hInd : ∀ i h, IsApproxIndistinguishable ε₀ δ₀ (κ i h) (η i h)) :
    IsApproxIndistinguishable (k * ε₀) (k * δ₀)
      (adaptiveCompose k κ hκ) (adaptiveCompose k η hη) := by
  have hm₁ : ∀ i, IsMarkovKernel ⟨κ i, hκ i⟩ := fun i ↦ ⟨hProb₁ i⟩
  have hm₂ : ∀ i, IsMarkovKernel ⟨η i, hη i⟩ := fun i ↦ ⟨hProb₂ i⟩
  rw [adaptiveCompose_def, adaptiveCompose_def]
  exact IsApproxIndistinguishable.adaptiveKernelCompose_linear k ε₀ δ₀ _ _ hInd

/-- Adaptive advanced composition: $k$-step adaptive kernel composition of
$(\varepsilon_0, \delta_0)$-indistinguishable Markov kernels on a countably generated measurable
space satisfies
$(\sqrt{2 k \ln(1/\delta')} \varepsilon_0 + k \varepsilon_0 (e^{\varepsilon_0} - 1), k \delta_0 +
\delta')$-approximate indistinguishability for $\varepsilon_0 \ge 0$, $\delta_0 \in [0, 1]$, and
$\delta' \in (0, 1]$. -/
theorem IsApproxIndistinguishable.adaptiveKernelCompose {Θ : Type*} [MeasurableSpace Θ]
    [MeasurableSpace.CountablyGenerated Θ] {k : ℕ} {ε₀ δ₀ δ' : ℝ}
    {κ η : (i : Fin k) → Kernel (Fin i → Θ) Θ}
    [∀ i, IsMarkovKernel (κ i)] [∀ i, IsMarkovKernel (η i)]
    (hε₀ : 0 ≤ ε₀) (hδ₀ : 0 ≤ δ₀) (hδ₁ : δ₀ ≤ 1) (hδ'0 : 0 < δ') (hδ'1 : δ' ≤ 1)
    (hInd : ∀ i h, IsApproxIndistinguishable ε₀ δ₀ (κ i h) (η i h)) :
    IsApproxIndistinguishable
      (Real.sqrt (2 * k * Real.log (1 / δ')) * ε₀ + k * ε₀ * (Real.exp ε₀ - 1))
      (k * δ₀ + δ')
      (adaptiveKernelCompose k κ) (adaptiveKernelCompose k η) := by
  have : MeasurableSpace.CountablyGenerated (Fin k → Θ) := countablyGenerated_finFun k
  choose κ' η' κ_rem η_rem hκ' hη' hκr hηr hInd' hκ_eq hη_eq using
    fun i ↦ kernel_approxIndistinguishable_pure_decomposition (κ i) (η i) hε₀ hδ₀ hδ₁ (hInd i)
  obtain ⟨RP, hRP_prob, hP_eq⟩ := adaptiveKernelCompose_mixture_decomp hδ₀ hδ₁ k κ κ' κ_rem hκ_eq
  obtain ⟨RQ, hRQ_prob, hQ_eq⟩ := adaptiveKernelCompose_mixture_decomp hδ₀ hδ₁ k η η' η_rem hη_eq
  have hpure := IsApproxIndistinguishable.adaptiveKernelCompose_pure hδ'0 hδ'1 hInd'
  set ε : ℝ := Real.sqrt (2 * k * Real.log (1 / δ')) * ε₀ + k * ε₀ * (Real.exp ε₀ - 1)
  set p : ℝ := (1 - δ₀) ^ k
  have h1m_nn : 0 ≤ 1 - δ₀ := sub_nonneg.mpr hδ₁
  have hp_nn : 0 ≤ p := pow_nonneg h1m_nn k
  have hp_le : p ≤ 1 := pow_le_one₀ h1m_nn (sub_le_self 1 hδ₀)
  have h1mp_nn : 0 ≤ 1 - p := sub_nonneg.mpr hp_le
  have h_real_mix : ∀ (M M' R : Measure (Fin k → Θ)) [IsProbabilityMeasure M']
      [IsProbabilityMeasure R],
      M = ENNReal.ofReal p • M' + ENNReal.ofReal (1 - p) • R →
      ∀ E : Set (Fin k → Θ), M.real E = p * M'.real E + (1 - p) * R.real E := by
    intro M M' R _ _ hM E
    rw [hM, measureReal_def, _root_.add_apply, _root_.smul_apply, _root_.smul_apply, smul_eq_mul,
      smul_eq_mul, ENNReal.toReal_add
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top M' E))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top R E)), ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hp_nn, ENNReal.toReal_ofReal h1mp_nn,
      measureReal_def, measureReal_def]
  have h_side : ∀ {M M' N N' RM RN : Measure (Fin k → Θ)}
      [IsProbabilityMeasure M'] [IsProbabilityMeasure N']
      [IsProbabilityMeasure RM] [IsProbabilityMeasure RN],
      M = ENNReal.ofReal p • M' + ENNReal.ofReal (1 - p) • RM →
      N = ENNReal.ofReal p • N' + ENNReal.ofReal (1 - p) • RN →
      IsApproxIndistinguishable ε δ' M' N' →
      ∀ E : Set (Fin k → Θ), MeasurableSet E →
        M.real E ≤ Real.exp ε * N.real E + (k * δ₀ + δ') := by
    intro M M' N N' RM RN _ _ _ _ hM hN hM'N' E hE
    rw [h_real_mix M M' RM hM E, h_real_mix N N' RN hN E]
    have h1 := (hM'N'.approxIndistinguishableReal hE).1
    have hRM1 : RM.real E ≤ 1 := (measureReal_mono (Set.subset_univ E)).trans_eq probReal_univ
    have hpow_le_kδ : 1 - p ≤ k * δ₀ := one_sub_pow_le_mul hδ₀ hδ₁ k
    have hpδ' : p * δ' ≤ δ' := mul_le_of_le_one_left hδ'0.le hp_le
    calc
      p * M'.real E + (1 - p) * RM.real E
          ≤ p * (Real.exp ε * N'.real E + δ') + (1 - p) * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left h1 hp_nn)
              (mul_le_mul_of_nonneg_left hRM1 h1mp_nn)
      _ = Real.exp ε * (p * N'.real E) + (p * δ' + (1 - p)) := by ring
      _ ≤ Real.exp ε * (p * N'.real E + (1 - p) * RN.real E) + (k * δ₀ + δ') :=
            add_le_add (mul_le_mul_of_nonneg_left
              (le_add_of_nonneg_right (mul_nonneg h1mp_nn measureReal_nonneg)) (Real.exp_pos ε).le)
              (by linarith)
  rw [isApproxIndistinguishable_iff_forall]
  intro E hE
  exact ⟨h_side hP_eq hQ_eq hpure E hE, h_side hQ_eq hP_eq hpure.symm E hE⟩

/-- Adaptive advanced composition (raw measurable family form) on `Fin k → Θ`. -/
theorem IsApproxIndistinguishable.adaptiveCompose {Θ : Type*} [MeasurableSpace Θ]
    [MeasurableSpace.CountablyGenerated Θ] {k : ℕ} {ε₀ δ₀ δ' : ℝ}
    {κ η : (i : Fin k) → (Fin i → Θ) → Measure Θ}
    (hκ : ∀ i, Measurable (κ i)) (hη : ∀ i, Measurable (η i))
    (hProb₁ : ∀ i h, IsProbabilityMeasure (κ i h))
    (hProb₂ : ∀ i h, IsProbabilityMeasure (η i h))
    (hε₀ : 0 ≤ ε₀) (hδ₀ : 0 ≤ δ₀) (hδ₁ : δ₀ ≤ 1) (hδ'0 : 0 < δ') (hδ'1 : δ' ≤ 1)
    (hInd : ∀ i h, IsApproxIndistinguishable ε₀ δ₀ (κ i h) (η i h)) :
    IsApproxIndistinguishable
      (Real.sqrt (2 * k * Real.log (1 / δ')) * ε₀ + k * ε₀ * (Real.exp ε₀ - 1))
      (k * δ₀ + δ')
      (adaptiveCompose k κ hκ) (adaptiveCompose k η hη) := by
  have hm₁ : ∀ i, IsMarkovKernel ⟨κ i, hκ i⟩ := fun i ↦ ⟨hProb₁ i⟩
  have hm₂ : ∀ i, IsMarkovKernel ⟨η i, hη i⟩ := fun i ↦ ⟨hProb₂ i⟩
  rw [adaptiveCompose_def, adaptiveCompose_def]
  exact IsApproxIndistinguishable.adaptiveKernelCompose hε₀ hδ₀ hδ₁ hδ'0 hδ'1 hInd

/-- Privacy budget calibration for adaptive advanced composition: for $k \ge 1$,
$0 < \varepsilon' \le 1$, $\delta_0 \in [0, 1]$, and $0 < \delta' \le e^{-\varepsilon'/2}$,
if each step is $(\varepsilon' / (2 \sqrt{2 k \ln(1/\delta')}), \delta_0)$-indistinguishable, then
the $k$-step adaptive kernel composition is
$(\varepsilon', k \delta_0 + \delta')$-indistinguishable. -/
theorem IsApproxIndistinguishable.adaptiveKernelCompose_cor321 {Θ : Type*} [MeasurableSpace Θ]
    [MeasurableSpace.CountablyGenerated Θ] {k : ℕ} {ε' δ₀ δ' : ℝ}
    {κ η : (i : Fin k) → Kernel (Fin i → Θ) Θ}
    [∀ i, IsMarkovKernel (κ i)] [∀ i, IsMarkovKernel (η i)]
    (hk : 1 ≤ k) (hε'0 : 0 < ε') (hε'1 : ε' ≤ 1)
    (hδ₀ : 0 ≤ δ₀) (hδ₁ : δ₀ ≤ 1) (hδ'0 : 0 < δ') (hδ' : δ' ≤ Real.exp (-ε' / 2))
    (hInd : ∀ i h, IsApproxIndistinguishable
      (ε' / (2 * Real.sqrt (2 * k * Real.log (1 / δ')))) δ₀ (κ i h) (η i h)) :
    IsApproxIndistinguishable ε' (k * δ₀ + δ')
      (PaperLib.InformationTheory.adaptiveKernelCompose k κ)
      (PaperLib.InformationTheory.adaptiveKernelCompose k η) := by
  have hlog_ge : ε' / 2 ≤ Real.log (1 / δ') := by
    have hinv : Real.exp (ε' / 2) ≤ 1 / δ' := by
      rw [le_div_iff₀ hδ'0]
      exact (mul_le_mul_of_nonneg_left hδ' (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add, show ε' / 2 + -ε' / 2 = 0 by ring, Real.exp_zero])
    exact (Real.log_exp (ε' / 2)).symm.trans_le (Real.log_le_log (Real.exp_pos _) hinv)
  have hδ'1 : δ' ≤ 1 := hδ'.trans (Real.exp_le_one_iff.mpr (by linarith))
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hlog_pos : 0 < Real.log (1 / δ') := lt_of_lt_of_le (half_pos hε'0) hlog_ge
  let L : ℝ := Real.sqrt (2 * k * Real.log (1 / δ'))
  have h2klog_ge : ε' ≤ 2 * k * Real.log (1 / δ') := by
    calc
      ε' = 2 * 1 * (ε' / 2) := by ring
      _ ≤ 2 * k * Real.log (1 / δ') :=
          mul_le_mul (mul_le_mul_of_nonneg_left hkR zero_le_two) hlog_ge
            (half_pos hε'0).le (mul_nonneg zero_le_two (Nat.cast_nonneg k))
  have hL_ge : Real.sqrt ε' ≤ L := Real.sqrt_le_sqrt h2klog_ge
  have hL_pos : 0 < L := lt_of_lt_of_le (Real.sqrt_pos.mpr hε'0) hL_ge
  let ε₀ : ℝ := ε' / (2 * L)
  have hε₀_nn : 0 ≤ ε₀ := div_nonneg hε'0.le (mul_pos two_pos hL_pos).le
  have hε₀_le_one : ε₀ ≤ 1 := by
    have hsqrt_le : Real.sqrt ε' ≤ 1 := Real.sqrt_le_one.mpr hε'1
    have h1 : ε' / (2 * L) ≤ ε' / (2 * Real.sqrt ε') :=
      div_le_div_of_nonneg_left hε'0.le (mul_pos two_pos (Real.sqrt_pos.mpr hε'0))
        (mul_le_mul_of_nonneg_left hL_ge zero_le_two)
    have h2 : ε' / (2 * Real.sqrt ε') = Real.sqrt ε' / 2 := by
      have hsq : Real.sqrt ε' * Real.sqrt ε' = ε' := Real.mul_self_sqrt hε'0.le
      field_simp [(Real.sqrt_pos.mpr hε'0).ne']; linarith
    linarith
  have hexp_bound : Real.exp ε₀ - 1 ≤ 2 * ε₀ := by
    have h := Real.abs_exp_sub_one_le (by rwa [abs_of_nonneg hε₀_nn] : |ε₀| ≤ 1)
    rw [abs_of_nonneg hε₀_nn] at h
    exact (le_abs_self _).trans h
  have hcomp := IsApproxIndistinguishable.adaptiveKernelCompose hε₀_nn hδ₀ hδ₁ hδ'0 hδ'1 hInd
  have hε_le : L * ε₀ + k * ε₀ * (Real.exp ε₀ - 1) ≤ ε' := by
    have hterm1 : L * ε₀ = ε' / 2 := by dsimp only [ε₀]; field_simp [hL_pos.ne']
    have hL_sq : L ^ 2 = 2 * k * Real.log (1 / δ') :=
      Real.sq_sqrt (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg k)) hlog_pos.le)
    have hterm2 : k * ε₀ * (Real.exp ε₀ - 1) ≤ ε' / 2 := by
      calc
        k * ε₀ * (Real.exp ε₀ - 1) ≤ k * ε₀ * (2 * ε₀) :=
          mul_le_mul_of_nonneg_left hexp_bound (mul_nonneg (Nat.cast_nonneg k) hε₀_nn)
        _ = ε' ^ 2 / (4 * Real.log (1 / δ')) := by
          dsimp only [ε₀]
          have : 2 * L ^ 2 = 4 * k * Real.log (1 / δ') := by rw [hL_sq]; ring
          field_simp [hL_pos.ne', (Nat.cast_pos.mpr hk).ne', hlog_pos.ne']; linarith
        _ ≤ ε' ^ 2 / (4 * (ε' / 2)) := div_le_div_of_nonneg_left (sq_nonneg ε') (by positivity)
            (mul_le_mul_of_nonneg_left hlog_ge (by norm_num))
        _ = ε' / 2 := by field_simp [hε'0.ne']; ring
    linarith
  exact hcomp.mono hε_le le_rfl

/-- Privacy budget calibration (raw measurable family form) on `Fin k → Θ`. -/
theorem IsApproxIndistinguishable.adaptiveCompose_cor321 {Θ : Type*} [MeasurableSpace Θ]
    [MeasurableSpace.CountablyGenerated Θ] {k : ℕ} {ε' δ₀ δ' : ℝ}
    {κ η : (i : Fin k) → (Fin i → Θ) → Measure Θ}
    (hκ : ∀ i, Measurable (κ i)) (hη : ∀ i, Measurable (η i))
    (hProb₁ : ∀ i h, IsProbabilityMeasure (κ i h))
    (hProb₂ : ∀ i h, IsProbabilityMeasure (η i h))
    (hk : 1 ≤ k) (hε'0 : 0 < ε') (hε'1 : ε' ≤ 1)
    (hδ₀ : 0 ≤ δ₀) (hδ₁ : δ₀ ≤ 1) (hδ'0 : 0 < δ') (hδ' : δ' ≤ Real.exp (-ε' / 2))
    (hInd : ∀ i h, IsApproxIndistinguishable
      (ε' / (2 * Real.sqrt (2 * k * Real.log (1 / δ')))) δ₀ (κ i h) (η i h)) :
    IsApproxIndistinguishable ε' (k * δ₀ + δ')
      (PaperLib.InformationTheory.adaptiveCompose k κ hκ)
      (PaperLib.InformationTheory.adaptiveCompose k η hη) := by
  have hm₁ : ∀ i, IsMarkovKernel ⟨κ i, hκ i⟩ := fun i ↦ ⟨hProb₁ i⟩
  have hm₂ : ∀ i, IsMarkovKernel ⟨η i, hη i⟩ := fun i ↦ ⟨hProb₂ i⟩
  rw [adaptiveCompose_def, adaptiveCompose_def]
  exact IsApproxIndistinguishable.adaptiveKernelCompose_cor321 hk hε'0 hε'1 hδ₀ hδ₁ hδ'0 hδ' hInd

/-- Adaptive advanced composition for dataset-parametrized Markov-kernel mechanisms on
`Fin k → Θ`. -/
theorem IsDifferentiallyPrivate.adaptiveKernelCompose {Z Θ : Type*} [MeasurableSpace Θ]
    [MeasurableSpace.CountablyGenerated Θ] {n k : ℕ} {ε₀ δ₀ δ' : ℝ}
    (A : (i : Fin k) → (Fin n → Z) → Kernel (Fin i → Θ) Θ)
    [∀ i S, IsMarkovKernel (A i S)]
    (hε₀ : 0 ≤ ε₀) (hδ₀ : 0 ≤ δ₀) (hδ₁ : δ₀ ≤ 1) (hδ'0 : 0 < δ') (hδ'1 : δ' ≤ 1)
    (hDP : ∀ i h, IsDifferentiallyPrivate (fun S ↦ A i S h) ε₀ δ₀) :
    IsDifferentiallyPrivate (fun S ↦ adaptiveKernelCompose k fun i ↦ A i S)
      (Real.sqrt (2 * k * Real.log (1 / δ')) * ε₀ + k * ε₀ * (Real.exp ε₀ - 1))
      (k * δ₀ + δ') := by
  rw [isDifferentiallyPrivate_iff]
  intro S S' hAdj
  exact IsApproxIndistinguishable.adaptiveKernelCompose hε₀ hδ₀ hδ₁ hδ'0 hδ'1
    fun i h ↦ (isDifferentiallyPrivate_iff _ _ _).mp (hDP i h) S S' hAdj

/-- Adaptive advanced composition for dataset-parametrized raw measurable mechanism families on
`Fin k → Θ`. -/
theorem IsDifferentiallyPrivate.adaptiveCompose {Z Θ : Type*} [MeasurableSpace Θ]
    [MeasurableSpace.CountablyGenerated Θ] {n k : ℕ} {ε₀ δ₀ δ' : ℝ}
    (A : (i : Fin k) → (Fin i → Θ) → (Fin n → Z) → Measure Θ)
    (hA : ∀ i S, Measurable (fun h ↦ A i h S))
    (hProb : ∀ i h S, IsProbabilityMeasure (A i h S))
    (hε₀ : 0 ≤ ε₀) (hδ₀ : 0 ≤ δ₀) (hδ₁ : δ₀ ≤ 1) (hδ'0 : 0 < δ') (hδ'1 : δ' ≤ 1)
    (hDP : ∀ i h, IsDifferentiallyPrivate (A i h) ε₀ δ₀) :
    IsDifferentiallyPrivate
      (fun S ↦ PaperLib.InformationTheory.adaptiveCompose k
        (fun i h ↦ A i h S) (fun i ↦ hA i S))
      (Real.sqrt (2 * k * Real.log (1 / δ')) * ε₀ + k * ε₀ * (Real.exp ε₀ - 1))
      (k * δ₀ + δ') := by
  rw [isDifferentiallyPrivate_iff]
  intro S S' hAdj
  exact IsApproxIndistinguishable.adaptiveCompose (fun i ↦ hA i S) (fun i ↦ hA i S')
    (fun i h ↦ hProb i h S) (fun i h ↦ hProb i h S') hε₀ hδ₀ hδ₁ hδ'0 hδ'1
    fun i h ↦ (isDifferentiallyPrivate_iff _ _ _).mp (hDP i h) S S' hAdj

/-- Privacy budget calibration for dataset-parametrized Markov-kernel adaptive mechanisms on
`Fin k → Θ`. -/
theorem IsDifferentiallyPrivate.adaptiveKernelCompose_cor321 {Z Θ : Type*} [MeasurableSpace Θ]
    [MeasurableSpace.CountablyGenerated Θ] {n k : ℕ} {ε' δ₀ δ' : ℝ}
    (A : (i : Fin k) → (Fin n → Z) → Kernel (Fin i → Θ) Θ)
    [∀ i S, IsMarkovKernel (A i S)]
    (hk : 1 ≤ k) (hε'0 : 0 < ε') (hε'1 : ε' ≤ 1)
    (hδ₀ : 0 ≤ δ₀) (hδ₁ : δ₀ ≤ 1) (hδ'0 : 0 < δ') (hδ' : δ' ≤ Real.exp (-ε' / 2))
    (hDP : ∀ i h, IsDifferentiallyPrivate (fun S ↦ A i S h)
      (ε' / (2 * Real.sqrt (2 * k * Real.log (1 / δ')))) δ₀) :
    IsDifferentiallyPrivate
      (fun S ↦ PaperLib.InformationTheory.adaptiveKernelCompose k fun i ↦ A i S)
      ε' (k * δ₀ + δ') := by
  rw [isDifferentiallyPrivate_iff]
  intro S S' hAdj
  exact IsApproxIndistinguishable.adaptiveKernelCompose_cor321 hk hε'0 hε'1 hδ₀ hδ₁ hδ'0 hδ'
    fun i h ↦ (isDifferentiallyPrivate_iff _ _ _).mp (hDP i h) S S' hAdj

/-- Privacy budget calibration for dataset-parametrized raw measurable adaptive mechanisms on
`Fin k → Θ`. -/
theorem IsDifferentiallyPrivate.adaptiveCompose_cor321 {Z Θ : Type*} [MeasurableSpace Θ]
    [MeasurableSpace.CountablyGenerated Θ] {n k : ℕ} {ε' δ₀ δ' : ℝ}
    (A : (i : Fin k) → (Fin i → Θ) → (Fin n → Z) → Measure Θ)
    (hA : ∀ i S, Measurable (fun h ↦ A i h S))
    (hProb : ∀ i h S, IsProbabilityMeasure (A i h S))
    (hk : 1 ≤ k) (hε'0 : 0 < ε') (hε'1 : ε' ≤ 1)
    (hδ₀ : 0 ≤ δ₀) (hδ₁ : δ₀ ≤ 1) (hδ'0 : 0 < δ') (hδ' : δ' ≤ Real.exp (-ε' / 2))
    (hDP : ∀ i h, IsDifferentiallyPrivate (A i h)
      (ε' / (2 * Real.sqrt (2 * k * Real.log (1 / δ')))) δ₀) :
    IsDifferentiallyPrivate
      (fun S ↦ PaperLib.InformationTheory.adaptiveCompose k
        (fun i h ↦ A i h S) (fun i ↦ hA i S))
      ε' (k * δ₀ + δ') := by
  rw [isDifferentiallyPrivate_iff]
  intro S S' hAdj
  exact IsApproxIndistinguishable.adaptiveCompose_cor321 (fun i ↦ hA i S) (fun i ↦ hA i S')
    (fun i h ↦ hProb i h S) (fun i h ↦ hProb i h S') hk hε'0 hε'1 hδ₀ hδ₁ hδ'0 hδ'
    fun i h ↦ (isDifferentiallyPrivate_iff _ _ _).mp (hDP i h) S S' hAdj

end AdvancedComposition

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity witness: there exists a 2-step adaptive pair of `Bool` Markov kernels on
`Fin i → Bool` where the second step strictly depends on the first step's Boolean outcome,
satisfying approximate adaptive advanced composition with nontrivial total failure parameter
`5 / 8 < 1`. -/
lemma exists_isApproxIndistinguishable_adaptiveKernelCompose :
    ∃ (κ η : (i : Fin 2) → Kernel (Fin i → Bool) Bool),
      (∀ i, IsMarkovKernel (κ i)) ∧ (∀ i, IsMarkovKernel (η i)) ∧
      κ ⟨1, by decide⟩ (fun _ ↦ true) ≠ κ ⟨1, by decide⟩ (fun _ ↦ false) ∧
      adaptiveKernelCompose 2 κ ≠ adaptiveKernelCompose 2 η ∧
      IsApproxIndistinguishable
        (Real.sqrt (2 * (2 : ℕ) * Real.log (1 / (1 / 2 : ℝ))) * Real.log 2 +
          (2 : ℕ) * Real.log 2 * (Real.exp (Real.log 2) - 1))
        ((2 : ℕ) * (1 / 16 : ℝ) + (1 / 2 : ℝ))
        (adaptiveKernelCompose 2 κ) (adaptiveKernelCompose 2 η) := by
  classical
  let mix (a b : ℝ) : Measure Bool :=
    ENNReal.ofReal a • Measure.dirac true + ENNReal.ofReal b • Measure.dirac false
  have hprob {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
      IsProbabilityMeasure (mix a b) := ⟨by
    simp only [mix, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem,
      Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]⟩
  have hreal {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (E : Set Bool) :
      (mix a b).real E = (if true ∈ E then a else 0) + (if false ∈ E then b else 0) := by
    rw [measureReal_def, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
      Measure.dirac_apply' true MeasurableSet.of_discrete,
      Measure.dirac_apply' false MeasurableSet.of_discrete, smul_eq_mul, smul_eq_mul]
    by_cases h0 : true ∈ E <;> by_cases h1 : false ∈ E <;>
      simp [h0, h1, ENNReal.toReal_add, ha, hb]
  let P₀ := mix (2 / 3) (1 / 3); let Q₀ := mix (1 / 3) (2 / 3)
  let P₁ := mix (11 / 16) (5 / 16); let Q₁ := mix (5 / 16) (11 / 16)
  have hP₀ : IsProbabilityMeasure P₀ := hprob (by norm_num) (by norm_num) (by norm_num)
  have hQ₀ : IsProbabilityMeasure Q₀ := hprob (by norm_num) (by norm_num) (by norm_num)
  have hP₁ : IsProbabilityMeasure P₁ := hprob (by norm_num) (by norm_num) (by norm_num)
  have hQ₁ : IsProbabilityMeasure Q₁ := hprob (by norm_num) (by norm_num) (by norm_num)
  let κ₁_fun : (Fin 1 → Bool) → Measure Bool := fun h ↦ if h 0 then P₁ else P₀
  let η₁_fun : (Fin 1 → Bool) → Measure Bool := fun h ↦ if h 0 then Q₁ else Q₀
  have hm_ite : ∀ (m₁ m₀ : Measure Bool),
      Measurable (fun h : Fin 1 → Bool ↦ if h 0 then m₁ else m₀) :=
    fun m₁ m₀ ↦ Measurable.ite ((MeasurableSet.singleton true).preimage (measurable_pi_apply 0))
      measurable_const measurable_const
  let κ : (i : Fin 2) → Kernel (Fin i → Bool) Bool := fun i ↦ match i with
    | ⟨0, _⟩ => Kernel.const (Fin 0 → Bool) P₀
    | ⟨1, _⟩ => ⟨κ₁_fun, hm_ite P₁ P₀⟩
  let η : (i : Fin 2) → Kernel (Fin i → Bool) Bool := fun i ↦ match i with
    | ⟨0, _⟩ => Kernel.const (Fin 0 → Bool) Q₀
    | ⟨1, _⟩ => ⟨η₁_fun, hm_ite Q₁ Q₀⟩
  have hκ_mk : ∀ i, IsMarkovKernel (κ i) := fun i ↦ by
    fin_cases i
    · exact ⟨fun _ ↦ hP₀⟩
    · refine ⟨fun h ↦ ?_⟩
      change IsProbabilityMeasure (κ₁_fun h); by_cases hb : h 0 <;> simp [κ₁_fun, hb, hP₁, hP₀]
  have hη_mk : ∀ i, IsMarkovKernel (η i) := fun i ↦ by
    fin_cases i
    · exact ⟨fun _ ↦ hQ₀⟩
    · refine ⟨fun h ↦ ?_⟩
      change IsProbabilityMeasure (η₁_fun h); by_cases hb : h 0 <;> simp [η₁_fun, hb, hQ₁, hQ₀]
  have h_adapt : κ ⟨1, by decide⟩ (fun _ ↦ true) ≠ κ ⟨1, by decide⟩ (fun _ ↦ false) := by
    intro hEq
    have hval := congrArg (fun μ : Measure Bool ↦ μ.real {true}) hEq
    change P₁.real {true} = P₀.real {true} at hval
    rw [hreal (by norm_num) (by norm_num) {true},
      hreal (by norm_num) (by norm_num) {true}] at hval
    simp at hval; norm_num at hval
  have h_ind_mix : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 →
      a ≤ 2 * b + 1 / 16 → b ≤ 2 * a + 1 / 16 →
      IsApproxIndistinguishable (Real.log 2) (1 / 16) (mix a b) (mix b a) := by
    intro a b ha hb hab h1 h2
    have _ : IsProbabilityMeasure (mix a b) := hprob ha hb hab
    have _ : IsProbabilityMeasure (mix b a) := hprob hb ha (by linarith)
    rw [isApproxIndistinguishable_iff_forall]
    intro E _
    rw [approxIndistinguishableReal_iff, Real.exp_log (by norm_num), hreal ha hb E, hreal hb ha E]
    by_cases h0 : true ∈ E <;> by_cases h1E : false ∈ E <;>
      simp only [h0, h1E, ↓reduceIte] <;> constructor <;> linarith
  have h_ind₀ : IsApproxIndistinguishable (Real.log 2) (1 / 16) P₀ Q₀ :=
    h_ind_mix (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_ind₁ : IsApproxIndistinguishable (Real.log 2) (1 / 16) P₁ Q₁ :=
    h_ind_mix (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_step : ∀ i h, IsApproxIndistinguishable (Real.log 2) (1 / 16) (κ i h) (η i h) := by
    intro i h
    fin_cases i
    · exact h_ind₀
    · change IsApproxIndistinguishable (Real.log 2) (1 / 16) (κ₁_fun h) (η₁_fun h)
      by_cases hb : h 0
      · simp only [κ₁_fun, η₁_fun, hb, ↓reduceIte]; exact h_ind₁
      · simp only [κ₁_fun, η₁_fun, hb, Bool.false_eq_true, ↓reduceIte]; exact h_ind₀
  have h_coord0 : ∀ (k' : (i : Fin 2) → Kernel (Fin i → Bool) Bool) [∀ i, IsMarkovKernel (k' i)],
      adaptiveKernelCompose 2 k' {x | x 0 = true} = k' ⟨0, by decide⟩ Fin.elim0 {true} := by
    intro k' _
    let E : Set (Fin 2 → Bool) := {x | x 0 = true}
    let E₁ : Set (Fin 1 → Bool) := {h | h 0 = true}
    have hE : MeasurableSet E := (MeasurableSet.singleton true).preimage (measurable_pi_apply 0)
    have hE₁ : MeasurableSet E₁ := (MeasurableSet.singleton true).preimage (measurable_pi_apply 0)
    have hpre₁ : (finSnocMeasurableEquiv Bool 1) ⁻¹' E = Prod.fst ⁻¹' E₁ := by
      ext p; simp only [Set.mem_preimage, finSnocMeasurableEquiv_apply, E, E₁, Set.mem_ofPred_eq]
      exact Eq.congr_left (Fin.snoc_castSucc (α := fun _ ↦ Bool) p.2 p.1 0)
    have hpre₀ : (finSnocMeasurableEquiv Bool 0) ⁻¹' E₁ = Prod.snd ⁻¹' {true} := by
      ext p; simp only [Set.mem_preimage, finSnocMeasurableEquiv_apply, E₁, Set.mem_ofPred_eq,
        Set.mem_singleton_iff]
      exact Eq.congr_left (Fin.snoc_last (α := fun _ ↦ Bool) p.2 p.1)
    rw [adaptiveKernelCompose_succ,
      Measure.map_apply (finSnocMeasurableEquiv Bool 1).measurable hE,
      hpre₁, Measure.compProd_apply (hE₁.preimage measurable_fst)]
    have h_ind : (fun a : Fin 1 → Bool ↦
        (k' (Fin.last 1)) a ((Prod.mk a : Bool → (Fin 1 → Bool) × Bool) ⁻¹' (Prod.fst ⁻¹' E₁))) =
        Set.indicator E₁ 1 := by
      ext a; by_cases ha : a ∈ E₁
      · have hp :
            (Prod.mk a : Bool → (Fin 1 → Bool) × Bool) ⁻¹' (Prod.fst ⁻¹' E₁) = Set.univ := by
          ext b; simp [ha]
        rw [hp, measure_univ, Set.indicator_of_mem ha]; rfl
      · have hp : (Prod.mk a : Bool → (Fin 1 → Bool) × Bool) ⁻¹' (Prod.fst ⁻¹' E₁) = ∅ := by
          ext b; simp [ha]
        rw [hp, measure_empty, Set.indicator_of_notMem ha]
    rw [h_ind, lintegral_indicator_one hE₁, adaptiveKernelCompose_succ,
      adaptiveKernelCompose_zero,
      Measure.map_apply (finSnocMeasurableEquiv Bool 0).measurable hE₁, hpre₀,
      Measure.dirac_compProd_apply _]
    rfl
  have h_ne : adaptiveKernelCompose 2 κ ≠ adaptiveKernelCompose 2 η := by
    intro hEq
    have hval := congrArg (fun μ : Measure (Fin 2 → Bool) ↦ μ {x | x 0 = true}) hEq
    rw [h_coord0 κ, h_coord0 η] at hval
    change P₀ {true} = Q₀ {true} at hval
    have hr := congrArg ENNReal.toReal hval
    rw [← measureReal_def, ← measureReal_def, hreal (by norm_num) (by norm_num) {true},
      hreal (by norm_num) (by norm_num) {true}] at hr
    simp at hr; norm_num at hr
  refine ⟨κ, η, hκ_mk, hη_mk, h_adapt, h_ne, ?_⟩
  exact IsApproxIndistinguishable.adaptiveKernelCompose (Real.log_nonneg (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) h_step

/-- Sharpness counterexample: for every horizon $k \ge 1$, deterministic zero-noise kernels
leaking distinct `Bool` outcomes violate $(\varepsilon, \delta)$-indistinguishability under
`adaptiveKernelCompose k` whenever $\delta < 1$. -/
lemma not_isApproxIndistinguishable_adaptiveKernelCompose_zero {k : ℕ} (hk : 1 ≤ k) (ε : ℝ)
    {δ : ℝ} (hδ : δ < 1) :
    ∃ (κ η : (i : Fin k) → Kernel (Fin i → Bool) Bool),
      (∀ i, IsMarkovKernel (κ i)) ∧ (∀ i, IsMarkovKernel (η i)) ∧
      ¬ IsApproxIndistinguishable ε δ (adaptiveKernelCompose k κ) (adaptiveKernelCompose k η) := by
  let κ : (i : Fin k) → Kernel (Fin i → Bool) Bool := fun _ ↦ Kernel.const _ (Measure.dirac true)
  let η : (i : Fin k) → Kernel (Fin i → Bool) Bool := fun _ ↦ Kernel.const _ (Measure.dirac false)
  refine ⟨κ, η, fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun hInd ↦ ?_⟩
  have _ : ∀ i, IsMarkovKernel (κ i) := fun _ ↦ inferInstance
  have _ : ∀ i, IsMarkovKernel (η i) := fun _ ↦ inferInstance
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  let E : Set (Fin (m + 1) → Bool) := {x | x (Fin.last m) = true}
  have hE : MeasurableSet E :=
    (MeasurableSet.singleton true).preimage (measurable_pi_apply (Fin.last m))
  have hpre : (finSnocMeasurableEquiv Bool m) ⁻¹' E = Prod.snd ⁻¹' {true} := by
    ext p; simp [E, finSnocMeasurableEquiv_apply, Fin.snoc_last]
  have h_eval : ∀ (k' : (i : Fin (m + 1)) → Kernel (Fin i → Bool) Bool)
      [∀ i, IsMarkovKernel (k' i)] (μ : Measure Bool),
      (∀ a, k' (Fin.last m) a = μ) →
      (adaptiveKernelCompose (m + 1) k').real E = μ.real {true} := by
    intro k' _ μ hμ
    rw [adaptiveKernelCompose_succ, measureReal_def, measureReal_def,
      Measure.map_apply (finSnocMeasurableEquiv Bool m).measurable hE, hpre,
      Measure.compProd_apply ((MeasurableSet.singleton true).preimage measurable_snd)]
    have h_fn : (fun a : Fin m → Bool ↦
        (k' (Fin.last m)) a (Prod.mk a ⁻¹' (Prod.snd ⁻¹' {true}))) = fun _ ↦ μ {true} := by
      ext a
      have hp : Prod.mk a ⁻¹' (Prod.snd ⁻¹' {true}) = {true} := by ext b; simp
      rw [hμ a, hp]
    rw [h_fn, lintegral_const, measure_univ, mul_one]
  have h_ineq := (hInd.approxIndistinguishableReal hE).1
  have hP1 : (adaptiveKernelCompose (m + 1) κ).real E = 1 := by
    rw [h_eval κ (Measure.dirac true) (fun _ ↦ rfl), measureReal_def]; simp
  have hQ0 : (adaptiveKernelCompose (m + 1) η).real E = 0 := by
    rw [h_eval η (Measure.dirac false) (fun _ ↦ rfl), measureReal_def]; simp
  rw [hP1, hQ0, mul_zero, zero_add] at h_ineq
  linarith

end Witnesses

end InformationTheory
