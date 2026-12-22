module

public import PaperLib.Probability.EmpiricalProcess.Generalization
public import PaperLib.Probability.EmpiricalProcess.HausslerCovering
public import Mathlib.Probability.Kernel.CondDistrib

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Kernel.Composition.ParallelComp
import Mathlib.Probability.Kernel.Disintegration.Integral
import TauCeti.Probability.Moments.Bernstein.Basic
import TauCeti.Probability.Moments.Bernstein.Freedman
import TauCeti.Probability.Moments.Bernstein.Maximal
import TauCeti.Probability.Moments.Bernstein.Moment
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# Squared-Loss Excess Risk, Pollard $L^1$-Covering Tail, and Györfi Relative Concentration

Population/empirical squared-loss risks, regression functions $f_\rho$, the $L^2(\rho_X)$
excess-risk identity, Pollard's (1984) $L^1$-covering tail, Györfi et al. (2002) relative
concentration, and `[Nontrivial]` $\mathbb{R}$ witnesses.

## Main declarations

- `sqRisk`, `regressionFun`, `empiricalSqRisk`, `measurable_regressionFun`,
  `memLp_regressionFun_two`, `ae_abs_regressionFun_le_of_ae_abs_le`, `regressionFun_ae_eq_condExp`,
  `sqRisk_sub_regressionFun`, `sqRisk_sub_regressionFun_eq_lpNorm_sq`, `sqRisk_regressionFun_le`.
- `measureReal_empiricalSupDiscrepancy_gt_le_of_internalLpCoveringNumber`,
  `measureReal_sqRisk_excess_gt_le_gyorfi`, `measureReal_forall_sqRisk_excess_le_ge_gyorfi`.
- `exists_nontrivial_sqRisk_excess_witness`, `exists_nontrivial_pollard_l1_covering_witness`,
  `exists_nontrivial_gyorfi_relative_concentration_witness`.

## References

* Shao-Bo Lin, Kaidong Wang, Yao Wang, Ding-Xuan Zhou, *Universal Consistency of Deep
  Convolutional Neural Networks*, arXiv:2106.12498 (2022) (source licensed under CC BY 4.0). -/
@[expose] public section
noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Squared-Loss Risk Functionals and Regression Function -/

section RiskDefinitions

/-- Population squared-loss risk $\mathcal{E}(f) := \int (f(x) - y)^2\,\mathrm{d}\rho(x, y)$. -/
def sqRisk {α : Type*} [MeasurableSpace α] (ρ : Measure (α × ℝ)) (f : α → ℝ) : ℝ :=
  ∫ p : α × ℝ, (f p.1 - p.2) ^ 2 ∂ρ
lemma sqRisk_def {α : Type*} [MeasurableSpace α] (ρ : Measure (α × ℝ)) (f : α → ℝ) :
    sqRisk ρ f = ∫ p : α × ℝ, (f p.1 - p.2) ^ 2 ∂ρ := rfl
@[simp] theorem sqRisk_zero_measure {α : Type*} [MeasurableSpace α] (f : α → ℝ) :
    sqRisk (0 : Measure (α × ℝ)) f = 0 := by simp [sqRisk_def]
@[simp] theorem sqRisk_dirac {α : Type*} [MeasurableSpace α] (p : α × ℝ) {f : α → ℝ}
    (hf : Measurable f) : sqRisk (Measure.dirac p) f = (f p.1 - p.2) ^ 2 := integral_dirac'
  (fun q : α × ℝ ↦ (f q.1 - q.2) ^ 2) p (((hf.comp measurable_fst).sub
  measurable_snd).pow_const 2).stronglyMeasurable
theorem sqRisk_nonneg {α : Type*} [MeasurableSpace α] (ρ : Measure (α × ℝ)) (f : α → ℝ) :
    0 ≤ sqRisk ρ f := integral_nonneg fun _ ↦ sq_nonneg _
theorem sqRisk_congr_fst_ae {α : Type*} [MeasurableSpace α] {ρ : Measure (α × ℝ)}
    {f g : α → ℝ} (h : f =ᵐ[ρ.fst] g) : sqRisk ρ f = sqRisk ρ g :=
  integral_congr_ae ((ae_of_ae_map measurable_fst.aemeasurable h).mono fun _ hp ↦ by simp only [hp])
/-- Conditional regression function $f_\rho(x) := \int_{\mathbb{R}} y\,\mathrm{d}\rho(y \mid x)$. -/
def regressionFun {α : Type*} [MeasurableSpace α] (ρ : Measure (α × ℝ)) [IsFiniteMeasure ρ]
    (x : α) : ℝ := ∫ y : ℝ, y ∂(ρ.condKernel x)
lemma regressionFun_def {α : Type*} [MeasurableSpace α] (ρ : Measure (α × ℝ))
    [IsFiniteMeasure ρ] (x : α) : regressionFun ρ x = ∫ y : ℝ, y ∂(ρ.condKernel x) := rfl
@[simp] theorem regressionFun_dirac {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (x₀ : α) (y₀ : ℝ) : regressionFun (Measure.dirac (x₀, y₀)) x₀ = y₀ := by
  have hfst : (Measure.dirac (x₀, y₀)).fst = Measure.dirac x₀ := by
    ext s hs; by_cases hx : x₀ ∈ s <;> simp [Measure.fst_apply hs, Measure.dirac_apply' _ hs, hx]
  have hker : (Measure.dirac (x₀, y₀)).condKernel x₀ = Measure.dirac y₀ := by
    ext s hs; rw [Measure.condKernel_apply_of_ne_zero (by simp [hfst]), hfst,
      Measure.dirac_apply' _ hs, Measure.dirac_apply' _ (MeasurableSet.singleton x₀),
      Measure.dirac_apply' _ ((MeasurableSet.singleton x₀).prod hs)]
    by_cases hy : y₀ ∈ s <;> simp [hy]
  rw [regressionFun_def, hker, integral_dirac]
@[fun_prop] theorem measurable_regressionFun {α : Type*} [MeasurableSpace α]
    (ρ : Measure (α × ℝ)) [IsFiniteMeasure ρ] : Measurable (regressionFun ρ) :=
  stronglyMeasurable_id.integral_kernel.measurable
/-- Empirical squared-loss risk $|\kappa|^{-1} \sum_{i \in \kappa} (f(x_i) - y_i)^2$. -/
def empiricalSqRisk {α κ : Type*} [Fintype κ] (z : κ → α × ℝ) (f : α → ℝ) : ℝ :=
  empiricalExpectation z (fun p ↦ (f p.1 - p.2) ^ 2)
lemma empiricalSqRisk_def {α κ : Type*} [Fintype κ] (z : κ → α × ℝ) (f : α → ℝ) :
    empiricalSqRisk z f = empiricalExpectation z (fun p ↦ (f p.1 - p.2) ^ 2) := rfl
@[simp] theorem empiricalSqRisk_of_isEmpty {α κ : Type*} [Fintype κ] [IsEmpty κ] (z : κ → α × ℝ)
    (f : α → ℝ) : empiricalSqRisk z f = 0 := by simp [empiricalSqRisk_def]
@[simp] theorem empiricalSqRisk_const_sample {α κ : Type*} [Fintype κ] [Nonempty κ] (p : α × ℝ)
    (f : α → ℝ) : empiricalSqRisk (fun _ : κ ↦ p) f = (f p.1 - p.2) ^ 2 := by
  simp [empiricalSqRisk_def]
theorem empiricalSqRisk_nonneg {α κ : Type*} [Fintype κ] (z : κ → α × ℝ) (f : α → ℝ) :
    0 ≤ empiricalSqRisk z f :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
theorem empiricalSqRisk_sub_eq {α κ : Type*} [Fintype κ] (z : κ → α × ℝ) (f g : α → ℝ) :
    empiricalSqRisk z f - empiricalSqRisk z g =
      empiricalExpectation (fun i ↦ (z i).1) (fun x ↦ (f x - g x) ^ 2) +
        2 * empiricalExpectation z (fun p ↦ (f p.1 - g p.1) * (g p.1 - p.2)) := by
  simp only [empiricalSqRisk_def, empiricalExpectation_def, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring
private lemma sq_integral_le_integral_sq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h1 : Integrable (id : ℝ → ℝ) μ) (h2 : Integrable (fun y : ℝ ↦ y ^ 2) μ) :
    (∫ y : ℝ, y ∂μ) ^ 2 ≤ ∫ y : ℝ, y ^ 2 ∂μ :=
  (Even.convexOn_pow (by decide : Even 2)).map_integral_le (continuous_pow 2).continuousOn
    isClosed_univ (ae_of_all μ fun _ ↦ mem_univ _) h1 h2

theorem memLp_regressionFun_two {α : Type*} [MeasurableSpace α] {ρ : Measure (α × ℝ)}
    [IsProbabilityMeasure ρ] (hy2 : Integrable (fun p : α × ℝ ↦ p.2 ^ 2) ρ) :
    MemLp (regressionFun ρ) 2 ρ.fst := by
  have hy_lp := (memLp_two_iff_integrable_sq measurable_snd.aestronglyMeasurable).mpr hy2
  have hle : ∀ᵐ x ∂ρ.fst, (regressionFun ρ x) ^ 2 ≤ ∫ y : ℝ, y ^ 2 ∂(ρ.condKernel x) := by
    filter_upwards [(hy_lp.integrable one_le_two).condKernel_ae, hy2.condKernel_ae]
      with x hx1 hx2 using sq_integral_le_integral_sq hx1 hx2
  exact (memLp_two_iff_integrable_sq (measurable_regressionFun ρ).aestronglyMeasurable).mpr
    (hy2.integral_condKernel.mono' ((measurable_regressionFun ρ).pow_const 2).aestronglyMeasurable
      (hle.mono fun x hx ↦ by rwa [Real.norm_of_nonneg (sq_nonneg _)]))
theorem ae_abs_regressionFun_le_of_ae_abs_le {α : Type*} [MeasurableSpace α]
    {ρ : Measure (α × ℝ)} [IsFiniteMeasure ρ] {B : ℝ}
    (hB_ae : ∀ᵐ p ∂ρ, |p.2| ≤ B) (hB : 0 ≤ B) : ∀ᵐ x ∂ρ.fst, |regressionFun ρ x| ≤ B := by
  filter_upwards [Measure.ae_ae_of_ae_compProd
    ((Measure.disintegrate ρ ρ.condKernel).symm ▸ hB_ae)] with x hx
  have hint_y := Integrable.of_bound aestronglyMeasurable_id B
    (by filter_upwards [hx] with y hy; simpa [Real.norm_eq_abs] using hy)
  have h1 : |∫ y : ℝ, y ∂(ρ.condKernel x)| ≤ ∫ y : ℝ, |y| ∂(ρ.condKernel x) := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun y : ℝ ↦ y)
  have h2 : ∫ _ : ℝ, B ∂(ρ.condKernel x) ≤ B := by
    rw [integral_const, smul_eq_mul, mul_comm]; exact (mul_le_mul_of_nonneg_left
      measureReal_le_one hB).trans_eq (mul_one B)
  rw [regressionFun_def]
  exact (h1.trans (integral_mono_ae hint_y.abs (integrable_const B) hx)).trans h2

theorem regressionFun_ae_eq_condExp {α : Type*} [mα : MeasurableSpace α] {ρ : Measure (α × ℝ)}
    [IsFiniteMeasure ρ] (hy : Integrable (fun p : α × ℝ ↦ p.2) ρ) : (fun p : α × ℝ ↦
      regressionFun ρ p.1) =ᵐ[ρ] ρ[(fun p : α × ℝ ↦ p.2) | mα.comap Prod.fst] := by
  have hcd : condDistrib (Prod.snd : α × ℝ → ℝ) (Prod.fst : α × ℝ → α) ρ =ᵐ[ρ.fst]
      ρ.condKernel := by
    have hmap : ρ.map (fun p : α × ℝ ↦ (p.1, p.2)) = ρ.map Prod.fst ⊗ₘ ρ.condKernel := by
      change ρ.map id = ρ.fst ⊗ₘ ρ.condKernel; rw [Measure.map_id, Measure.disintegrate]
    have h1 := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (μ := ρ)
      measurable_fst measurable_snd hmap
    rwa [← Measure.fst] at h1
  have hce := condExp_ae_eq_integral_condDistrib' (μ := ρ) (X := Prod.fst) (Y := Prod.snd)
    measurable_fst hy
  have hcd_p : (fun p : α × ℝ ↦ ∫ y, y ∂(condDistrib Prod.snd Prod.fst ρ p.1)) =ᵐ[ρ]
      fun p : α × ℝ ↦ regressionFun ρ p.1 :=
    (ae_of_ae_map measurable_fst.aemeasurable hcd).mono fun p hp ↦ by
      simp only [regressionFun_def, hp]
  exact hcd_p.symm.trans hce.symm

end RiskDefinitions

/-! ### 2. Squared-Loss Excess-Risk Identity -/

section ExcessRiskIdentity

/-- **Squared-loss excess-risk identity**:
$\mathcal{E}(f) - \mathcal{E}(f_\rho) = \int_\alpha (f(x) - f_\rho(x))^2\,\mathrm{d}\rho_X(x)$. -/
theorem sqRisk_sub_regressionFun {α : Type*} [MeasurableSpace α] {ρ : Measure (α × ℝ)}
    [IsProbabilityMeasure ρ] (hy2 : Integrable (fun p : α × ℝ ↦ p.2 ^ 2) ρ)
    {f : α → ℝ} (hf : MemLp f 2 ρ.fst) :
    sqRisk ρ f - sqRisk ρ (regressionFun ρ) = ∫ x, (f x - regressionFun ρ x) ^ 2 ∂ρ.fst := by
  have hmp : MeasurePreserving Prod.fst ρ ρ.fst := ⟨measurable_fst, rfl⟩
  have hf_prod := hf.comp_measurePreserving hmp; have hreg := memLp_regressionFun_two hy2
  have hreg_prod := hreg.comp_measurePreserving hmp
  have hy_prod := (memLp_two_iff_integrable_sq measurable_snd.aestronglyMeasurable).mpr hy2
  have hint_c : Integrable (fun p : α × ℝ ↦
      2 * (f p.1 - regressionFun ρ p.1) * (regressionFun ρ p.1 - p.2)) ρ := by
    simpa [Pi.mul_def] using ((hf_prod.sub hreg_prod).const_mul 2).integrable_mul
      (hreg_prod.sub hy_prod)
  have hcross_zero :
      ∫ p : α × ℝ, 2 * (f p.1 - regressionFun ρ p.1) * (regressionFun ρ p.1 - p.2) ∂ρ = 0 := by
    rw [← Measure.integral_condKernel hint_c]; refine integral_eq_zero_of_ae ?_
    filter_upwards [(hy_prod.integrable one_le_two).condKernel_ae] with x hx
    simp_rw [mul_assoc]; rw [integral_const_mul, integral_const_mul, integral_sub
      (integrable_const _) hx, integral_const, probReal_univ, one_smul,
      ← regressionFun_def ρ x, sub_self, mul_zero, mul_zero]; rfl
  have hint_f : Integrable (fun p : α × ℝ ↦ (f p.1 - p.2) ^ 2) ρ :=
    (hf_prod.sub hy_prod).integrable_sq
  have hint_r : Integrable (fun p : α × ℝ ↦ (regressionFun ρ p.1 - p.2) ^ 2) ρ :=
    (hreg_prod.sub hy_prod).integrable_sq
  have hint_d : Integrable (fun p : α × ℝ ↦ (f p.1 - regressionFun ρ p.1) ^ 2) ρ :=
    (hf_prod.sub hreg_prod).integrable_sq
  rw [sqRisk_def, sqRisk_def, ← integral_sub hint_f hint_r, show (fun p : α × ℝ ↦
      (f p.1 - p.2) ^ 2 - (regressionFun ρ p.1 - p.2) ^ 2) = fun p ↦ (f p.1 -
      regressionFun ρ p.1) ^ 2 + 2 * (f p.1 - regressionFun ρ p.1) * (regressionFun ρ p.1 - p.2)
      from funext fun p ↦ by ring, integral_add hint_d hint_c, hcross_zero, add_zero]
  have h := integral_map measurable_fst.aemeasurable ((hf.sub hreg).aestronglyMeasurable.pow 2)
  rw [hmp.map_eq] at h; exact h.symm

theorem sqRisk_sub_regressionFun_eq_lpNorm_sq {α : Type*} [MeasurableSpace α]
    {ρ : Measure (α × ℝ)} [IsProbabilityMeasure ρ]
    (hy2 : Integrable (fun p : α × ℝ ↦ p.2 ^ 2) ρ) {f : α → ℝ} (hf : MemLp f 2 ρ.fst) :
    sqRisk ρ f - sqRisk ρ (regressionFun ρ) = lpNorm 2 ρ.fst (f - regressionFun ρ) ^ 2 := by
  rw [sqRisk_sub_regressionFun hy2 hf, lpNorm_def]; simp_rw [Pi.sub_apply, Real.rpow_two, sq_abs]
  have hnn : 0 ≤ ∫ x, (f x - regressionFun ρ x) ^ 2 ∂ρ.fst := integral_nonneg fun _ ↦ sq_nonneg _
  rw [← Real.rpow_natCast ((∫ x, (f x - regressionFun ρ x) ^ 2 ∂ρ.fst) ^ (1 / (2 : ℝ))) 2,
    ← Real.rpow_mul hnn]; simp

theorem sqRisk_regressionFun_le {α : Type*} [MeasurableSpace α] {ρ : Measure (α × ℝ)}
    [IsProbabilityMeasure ρ] (hy2 : Integrable (fun p : α × ℝ ↦ p.2 ^ 2) ρ) {f : α → ℝ}
    (hf : MemLp f 2 ρ.fst) : sqRisk ρ (regressionFun ρ) ≤ sqRisk ρ f := by
  have := sqRisk_sub_regressionFun hy2 hf; linarith [integral_nonneg (μ := ρ.fst) fun x ↦
    sq_nonneg (f x - regressionFun ρ x)]

end ExcessRiskIdentity

/-! ### 3. Shared Symmetrization, Covering, Rademacher, and Disintegration Helpers -/

section SymmetrizationHelpers

private noncomputable def rademacherPi (m : ℕ) : Measure (Fin m → ℝ) :=
  Measure.pi fun _ : Fin m ↦ TauCeti.Probability.rademacherMeasure
private instance instIsProbabilityMeasure_rademacherPi (m : ℕ) :
    IsProbabilityMeasure (rademacherPi m) := by dsimp [rademacherPi]; infer_instance
private lemma ae_rademacherPi_eq_pm_one (m : ℕ) :
    ∀ᵐ σ ∂rademacherPi m, ∀ i : Fin m, σ i = 1 ∨ σ i = -1 := ae_all_iff.mpr fun i ↦
  TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
    ((measurePreserving_eval (fun _ : Fin m ↦ TauCeti.Probability.rademacherMeasure) i).map_eq)

private lemma rademacherPi_abs_sum_gt_le {m : ℕ} (w : Fin m → ℝ) {v t : ℝ} (hv : 0 < v)
    (hw : ∑ i : Fin m, w i ^ 2 ≤ v) (ht : 0 ≤ t) :
    (rademacherPi m).real {σ : Fin m → ℝ | t < |∑ i : Fin m, w i * σ i|} ≤
      2 * Real.exp (-t ^ 2 / (2 * v)) := by
  let μ := rademacherPi m; let X : Fin m → (Fin m → ℝ) → ℝ := fun i σ ↦ w i * σ i
  let wi : Fin m → ℝ≥0 := fun i ↦ ⟨w i ^ 2, sq_nonneg _⟩
  have hindep : iIndepFun X μ := (iIndepFun_pi (μ := fun _ : Fin m ↦
    TauCeti.Probability.rademacherMeasure) fun _ ↦ aemeasurable_id).comp
    (fun i s ↦ w i * s) fun _ ↦ measurable_const.mul measurable_id
  have hsub : ∀ i : Fin m, HasSubgaussianMGF (X i) (wi i) μ := fun i ↦
    (show wi i * 1 = wi i from mul_one _) ▸ ((HasSubgaussianMGF.id_map_iff
      (measurable_pi_apply i).aemeasurable).mp ((measurePreserving_eval (fun _ : Fin m ↦
      TauCeti.Probability.rademacherMeasure) i).map_eq ▸ hasSubgaussianMGF_id_rademacherMeasure)
      ).const_mul (w i)
  let c_top : ℝ≥0 := ⟨v, hv.le⟩
  have hsum := HasSubgaussianMGF.mono (HasSubgaussianMGF.sum_of_iIndepFun hindep (s := Finset.univ)
    fun i _ ↦ hsub i) (NNReal.coe_le_coe.mp (by rw [NNReal.coe_sum]; exact hw) : ∑ i, wi i ≤ c_top)
  have hpos : {σ : Fin m → ℝ | t < |∑ i : Fin m, X i σ|} ⊆ {σ | t ≤ ∑ i : Fin m, X i σ} ∪
      {σ | t ≤ -∑ i : Fin m, X i σ} := fun σ hσ ↦
    (le_abs.mp (Set.mem_ofPred_eq ▸ hσ).le).elim Or.inl Or.inr
  calc μ.real {σ : Fin m → ℝ | t < |∑ i : Fin m, w i * σ i|}
      ≤ μ.real {σ | t ≤ ∑ i : Fin m, X i σ} + μ.real {σ | t ≤ -∑ i : Fin m, X i σ} :=
        (measureReal_mono hpos).trans (measureReal_union_le _ _)
    _ ≤ 2 * Real.exp (-t ^ 2 / (2 * v)) :=
        (add_le_add (hsum.measure_ge_le ht) (hsum.neg.measure_ge_le ht)).trans_eq (by
          rw [show (c_top : ℝ) = v from rfl]; ring)

private lemma measureReal_iUnion_le_two_mul_prod_of_half {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure μ'] {A : ℕ → Set Ω} {B : ℕ → Set Ω'} {S : Set (Ω × Ω')}
    (hA : ∀ k, MeasurableSet (A k)) (hB : ∀ k, MeasurableSet (B k))
    (hhalf : ∀ k, 1 / 2 ≤ μ'.real (B k)) (hsub : ∀ k, disjointed A k ×ˢ B k ⊆ S) :
    μ.real (⋃ k : ℕ, A k) ≤ 2 * (μ.prod μ').real S := by
  let E : ℕ → Set Ω := disjointed A; have hEm := MeasurableSet.disjointed hA
  have hEd : Pairwise (Function.onFun Disjoint E) := disjoint_disjointed A
  have hpd : Pairwise (Function.onFun Disjoint fun k ↦ E k ×ˢ B k) := fun i j hij ↦
    Set.disjoint_left.mpr fun p hp1 hp2 ↦ Set.disjoint_left.mp (hEd hij) hp1.1 hp2.1
  have hhalf_enn : ∀ k, (2 : ℝ≥0∞)⁻¹ ≤ μ' (B k) := fun k ↦ by
    have h := ENNReal.ofReal_le_ofReal (hhalf k); rwa [measureReal_def, ENNReal.ofReal_toReal
      (measure_ne_top μ' _), one_div, ENNReal.ofReal_inv_of_pos zero_lt_two,
      ENNReal.ofReal_ofNat] at h
  have hle : (2 : ℝ≥0∞)⁻¹ * μ (⋃ k, A k) ≤ (μ.prod μ') S := (calc
    (2 : ℝ≥0∞)⁻¹ * μ (⋃ k, A k) = ∑' k, (2 : ℝ≥0∞)⁻¹ * μ (E k) := by
      rw [← iUnion_disjointed, measure_iUnion hEd hEm, ENNReal.tsum_mul_left]
    _ ≤ ∑' k, μ (E k) * μ' (B k) := tsum_le_tsum fun k ↦ by
        rw [mul_comm (2 : ℝ≥0∞)⁻¹]; exact mul_le_mul_of_nonneg_left (hhalf_enn k) zero_le
    _ = (μ.prod μ') (⋃ k, E k ×ˢ B k) := by simp_rw [← Measure.prod_prod]; exact
        (measure_iUnion hpd fun k ↦ (hEm k).prod (hB k)).symm).trans (measure_mono
      (Set.iUnion_subset hsub))
  have hr := ENNReal.toReal_mono (measure_ne_top _ _) hle
  rw [ENNReal.toReal_mul, show ((2 : ℝ≥0∞)⁻¹).toReal = (2 : ℝ)⁻¹ by norm_num, ← measureReal_def,
    ← measureReal_def] at hr; linarith

private lemma chebyshev_half_of_var_bound {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsProbabilityMeasure P] {m : ℕ} (hm : 1 ≤ m) {h : α → ℝ} (hlp : MemLp h 2 P) {thr : ℝ}
    (hthr : 0 < thr) (hvar_bd : Var[h; P] / ((m : ℝ) * thr ^ 2) ≤ 1 / 2) :
    let Pm : Measure (Fin m → α) := Measure.pi fun _ : Fin m ↦ P
    1 / 2 ≤ Pm.real {x' | |empiricalExpectation x' h - ∫ u, h u ∂P| ≤ thr} := by
  intro Pm; have _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hmem := memLp_empiricalExpectation (fun i ↦ measurable_pi_apply i)
    (fun i ↦ (measurePreserving_eval (fun _ : Fin m ↦ P) i).map_eq) hlp
  have htail : Pm {x' | thr ≤ |empiricalExpectation x' h - ∫ u, h u ∂P|} ≤
      ENNReal.ofReal (Var[h; P] / (m : ℝ) / thr ^ 2) := by
    have ht := meas_ge_le_variance_div_sq hmem hthr
    rwa [integral_empiricalExpectation_pi (κ := Fin m) (hlp.integrable one_le_two),
      show Var[fun x' : Fin m → α ↦ empiricalExpectation x' h; Pm] = Var[h; P] / (m : ℝ) by
        simpa only [Fintype.card_fin] using variance_empiricalExpectation_pi (κ := Fin m) hlp] at ht
  have htail_real : Pm.real {x' | thr ≤ |empiricalExpectation x' h - ∫ u, h u ∂P|} ≤ 1 / 2 :=
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top htail).trans_eq (ENNReal.toReal_ofReal
      (div_nonneg (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _)) (sq_nonneg _)))).trans
      (by rwa [div_div])
  have h1 := measureReal_mono (μ := Pm) (fun x' _ ↦ (le_total |empiricalExpectation x' h -
    ∫ u, h u ∂P| thr).elim Or.inl Or.inr : univ ⊆ {x' | |empiricalExpectation x' h -
    ∫ u, h u ∂P| ≤ thr} ∪ {x' | thr ≤ |empiricalExpectation x' h - ∫ u, h u ∂P|})
    (measure_ne_top Pm _)
  have h2 := measureReal_union_le (μ := Pm) {x' | |empiricalExpectation x' h - ∫ u, h u ∂P| ≤ thr}
    {x' | thr ≤ |empiricalExpectation x' h - ∫ u, h u ∂P|}
  rw [probReal_univ] at h1; linarith
private def coordSwapReal {α : Type*} {m : ℕ} (σ : Fin m → ℝ)
    (p : (Fin m → α) × (Fin m → α)) : (Fin m → α) × (Fin m → α) :=
  (fun i ↦ if σ i = 1 then p.1 i else p.2 i, fun i ↦ if σ i = 1 then p.2 i else p.1 i)
private lemma measurable_coordSwapReal_prod {α : Type*} [MeasurableSpace α] (m : ℕ) :
    Measurable (fun q : ((Fin m → α) × (Fin m → α)) × (Fin m → ℝ) ↦ coordSwapReal q.2 q.1) := by
  refine Measurable.prodMk (Measurable.of_eval fun i ↦ ?_) (Measurable.of_eval fun i ↦ ?_) <;>
    exact Measurable.ite (((measurable_pi_apply i).comp measurable_snd)
      (measurableSet_singleton 1)) (by fun_prop) (by fun_prop)
private lemma mp_coordSwapReal {α : Type*} [MeasurableSpace α] {m : ℕ} (P : Measure α)
    [IsProbabilityMeasure P] (σ : Fin m → ℝ) : MeasurePreserving (coordSwapReal (α := α) σ)
      ((Measure.pi fun _ : Fin m ↦ P).prod (Measure.pi fun _ : Fin m ↦ P))
      ((Measure.pi fun _ : Fin m ↦ P).prod (Measure.pi fun _ : Fin m ↦ P)) := by
  let e1 := MeasurableEquiv.arrowProdEquivProdArrow α α (Fin m)
  let f (i : Fin m) : α × α → α × α := if σ i = 1 then id else Prod.swap
  have mp_f : ∀ i : Fin m, MeasurePreserving (f i) (P.prod P) (P.prod P) := fun i ↦ by
    by_cases h : σ i = 1 <;> simp [f, h, MeasurePreserving.id, Measure.measurePreserving_swap]
  have mp2 := measurePreserving_arrowProdEquivProdArrow α α (Fin m) (fun _ ↦ P) (fun _ ↦ P)
  rw [show coordSwapReal σ = e1 ∘ (fun (z : Fin m → α × α) i ↦ f i (z i)) ∘ e1.symm by
    ext p i <;> by_cases h : σ i = 1 <;> simp [e1, f, coordSwapReal, h,
      MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]]
  exact mp2.comp ((measurePreserving_pi _ _ mp_f).comp mp2.symm)
private lemma coordSwapReal_empDiff {α : Type*} {m : ℕ} {σ : Fin m → ℝ}
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (p : (Fin m → α) × (Fin m → α)) (f : α → ℝ) :
    empiricalExpectation (coordSwapReal σ p).1 f - empiricalExpectation (coordSwapReal σ p).2 f =
      (m : ℝ)⁻¹ * ∑ i : Fin m, σ i * (f (p.1 i) - f (p.2 i)) := by
  simp only [empiricalExpectation_def, Fintype.card_fin, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
    rcases hσ i with h | h; · simp [coordSwapReal, h]
    · simp [coordSwapReal, h]; norm_num
private lemma coordSwapReal_empAdd {α : Type*} {m : ℕ} (σ : Fin m → ℝ)
    (p : (Fin m → α) × (Fin m → α)) (f : α → ℝ) : empiricalExpectation (coordSwapReal σ p).1 f +
      empiricalExpectation (coordSwapReal σ p).2 f =
      empiricalExpectation p.1 f + empiricalExpectation p.2 f := by
  simp only [empiricalExpectation_def, Fintype.card_fin, ← mul_add, ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
    by_cases h : σ i = 1 <;> simp [coordSwapReal, h, add_comm]
private lemma measureReal_prod_swap_rademacher {α : Type*} [MeasurableSpace α] {m : ℕ}
    (P : Measure α) [IsProbabilityMeasure P]
    {B_ghost : Set ((Fin m → α) × (Fin m → α))} (hB : MeasurableSet B_ghost)
    {S_rad : Set ((Fin m → α) × (Fin m → ℝ))} (hS : MeasurableSet S_rad)
    (himp : ∀ p : (Fin m → α) × (Fin m → α), ∀ σ : Fin m → ℝ, (∀ i, σ i = 1 ∨ σ i = -1) →
      coordSwapReal σ p ∈ B_ghost → (p.1, σ) ∈ S_rad ∨ (p.2, σ) ∈ S_rad) :
    let Pm : Measure (Fin m → α) := Measure.pi fun _ : Fin m ↦ P
    (Pm.prod Pm).real B_ghost ≤ 2 * (Pm.prod (rademacherPi m)).real S_rad := by
  intro Pm; let μ_all := (Pm.prod Pm).prod (rademacherPi m)
  let B_sym : Set (((Fin m → α) × (Fin m → α)) × (Fin m → ℝ)) :=
    {q | coordSwapReal q.2 q.1 ∈ B_ghost}
  have h_eq : (Pm.prod Pm) B_ghost = μ_all B_sym := by
    have hprod_sym : μ_all B_sym =
        ∫⁻ σ, (Pm.prod Pm) {p | (p, σ) ∈ B_sym} ∂(rademacherPi m) :=
      Measure.prod_apply_symm ((measurable_coordSwapReal_prod m) hB)
    have hmp : ∀ σ : Fin m → ℝ, (Pm.prod Pm) {p | (p, σ) ∈ B_sym} = (Pm.prod Pm) B_ghost :=
      fun σ ↦ (mp_coordSwapReal P σ).measure_preimage hB.nullMeasurableSet
    simp_rw [hmp, lintegral_const, measure_univ, mul_one] at hprod_sym; exact hprod_sym.symm
  have hae_pm : μ_all {q | ¬ ∀ i, q.2 i = 1 ∨ q.2 i = -1} = 0 := ae_iff.mp (ae_of_ae_map
    measurable_snd.aemeasurable ((measurePreserving_snd (μ := Pm.prod Pm)
      (ν := rademacherPi m)).map_eq.symm ▸ ae_rademacherPi_eq_pm_one m))
  have hsub : B_sym ⊆ {q | ¬ ∀ i, q.2 i = 1 ∨ q.2 i = -1} ∪
      ({q | (q.1.1, q.2) ∈ S_rad} ∪ {q | (q.1.2, q.2) ∈ S_rad}) := fun q hq ↦
    if hσ : ∀ i, q.2 i = 1 ∨ q.2 i = -1 then Or.inr (himp q.1 q.2 hσ hq) else Or.inl hσ
  have hproj : ∀ (sel : (Fin m → α) × (Fin m → α) → Fin m → α), Measurable sel →
      (∀ s, MeasurableSet s → (Pm.prod Pm) (sel ⁻¹' s) = Pm s) →
      μ_all {q | (sel q.1, q.2) ∈ S_rad} = (Pm.prod (rademacherPi m)) S_rad := fun sel hms hp ↦ by
    let φ : ((Fin m → α) × (Fin m → α)) × (Fin m → ℝ) → (Fin m → α) × (Fin m → ℝ) :=
      fun q ↦ (sel q.1, q.2)
    have hmφ : Measurable φ := (hms.comp measurable_fst).prodMk measurable_snd
    exact (⟨hmφ, (Measure.prod_eq fun s t hs ht ↦ by
      have hm1 := Measure.map_apply (μ := μ_all) hmφ (hs.prod ht)
      rw [show φ ⁻¹' (s ×ˢ t) = (sel ⁻¹' s) ×ˢ t by ext q; simp [φ],
        Measure.prod_prod, hp s hs] at hm1; exact hm1).symm⟩ :
      MeasurePreserving φ μ_all (Pm.prod (rademacherPi m))).measure_preimage hS.nullMeasurableSet
  have h1 := hproj Prod.fst measurable_fst fun s _ ↦ by
    rw [show Prod.fst ⁻¹' s = s ×ˢ univ by ext; simp, Measure.prod_prod, measure_univ, mul_one]
  have h2 := hproj Prod.snd measurable_snd fun s _ ↦ by
    rw [show Prod.snd ⁻¹' s = univ ×ˢ s by ext; simp, Measure.prod_prod, measure_univ, one_mul]
  have hle_real := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,
    measure_ne_top _ _⟩) (show (Pm.prod Pm) B_ghost ≤ (Pm.prod (rademacherPi m)) S_rad +
    (Pm.prod (rademacherPi m)) S_rad by rw [h_eq]; exact ((measure_mono hsub).trans
    ((measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _)))).trans_eq (by
      rw [hae_pm, zero_add, h1, h2]))
  rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ← two_mul] at hle_real
private lemma exists_finset_empiricalLpCover {α : Type*} [MeasurableSpace α] {m K : ℕ}
    (hm : 1 ≤ m) {δ : ℝ} {ℱ : Set (α → ℝ)} (x : Fin m → α)
    (hcov : empiricalLpCoveringNumber 1 δ ℱ x ≤ (K : ℕ∞)) :
    let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    ∃ C : Finset (α → ℝ), (C : Set (α → ℝ)) ⊆ ℱ ∧ (∀ f ∈ ℱ, ∃ g ∈ C, lpDist 1
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α) f g < δ) ∧ C.card ≤ K := by
  intro _; obtain ⟨C, hC_sub, hC_cov, hC_card⟩ := exists_finset_lpCover_card_eq (by
    rw [← empiricalLpCoveringNumber_eq_internalLpCoveringNumber hm]
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top K) hcov : internalLpCoveringNumber 1
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α) δ ℱ ≠ ⊤)
  exact ⟨C, hC_sub, hC_cov, by exact_mod_cast (hC_card.trans_le
    (empiricalLpCoveringNumber_eq_internalLpCoveringNumber hm 1 δ ℱ x ▸ hcov))⟩
private lemma measureReal_prod_rademacher_le_of_slice {α : Type*} [MeasurableSpace α] {m : ℕ}
    (Pm : Measure (Fin m → α)) [IsProbabilityMeasure Pm] {S_rad : Set ((Fin m → α) × (Fin m → ℝ))}
    (hS : MeasurableSet S_rad) {C_bound : ℝ} (hC : 0 ≤ C_bound)
    (hslice : ∀ x : Fin m → α, (rademacherPi m).real (Prod.mk x ⁻¹' S_rad) ≤ C_bound) :
    (Pm.prod (rademacherPi m)).real S_rad ≤ C_bound := by
  let bound := ENNReal.ofReal C_bound
  have h_enn : (Pm.prod (rademacherPi m)) S_rad ≤ bound := by
    rw [Measure.prod_apply hS]
    calc ∫⁻ x, rademacherPi m (Prod.mk x ⁻¹' S_rad) ∂Pm
        ≤ ∫⁻ _, bound ∂Pm := lintegral_mono fun x ↦ by
            rw [← ENNReal.ofReal_toReal (measure_ne_top (rademacherPi m) _)]
            exact ENNReal.ofReal_le_ofReal (hslice x)
      _ = bound := by rw [lintegral_const, measure_univ, mul_one]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h_enn).trans_eq (ENNReal.toReal_ofReal hC)
private lemma symm_rademacher_iUnion_le {α : Type*} [MeasurableSpace α] {m : ℕ} (P : Measure α)
    [IsProbabilityMeasure P] {A B_c : ℕ → Set (Fin m → α)}
    {B_ghost : Set ((Fin m → α) × (Fin m → α))} {S_rad : Set ((Fin m → α) × (Fin m → ℝ))}
    (hA : ∀ k, MeasurableSet (A k)) (hB : ∀ k, MeasurableSet (B_c k)) (hBg : MeasurableSet B_ghost)
    (hS : MeasurableSet S_rad) (hcheb : ∀ k, 1 / 2 ≤ (Measure.pi fun _ : Fin m ↦ P).real (B_c k))
    (h1 : ∀ k, disjointed A k ×ˢ B_c k ⊆ B_ghost) (h2 : ∀ p σ, (∀ i, σ i = 1 ∨ σ i = -1) →
      coordSwapReal σ p ∈ B_ghost → (p.1, σ) ∈ S_rad ∨ (p.2, σ) ∈ S_rad) {C_bd : ℝ} (hC : 0 ≤ C_bd)
    (hslice : ∀ x : Fin m → α, (rademacherPi m).real (Prod.mk x ⁻¹' S_rad) ≤ C_bd) :
    (Measure.pi fun _ : Fin m ↦ P).real (⋃ k : ℕ, A k) ≤ 4 * C_bd := by
  have s1 := measureReal_iUnion_le_two_mul_prod_of_half (μ := Measure.pi fun _ : Fin m ↦ P)
    (μ' := Measure.pi fun _ : Fin m ↦ P) hA hB hcheb h1
  have s2 := measureReal_prod_swap_rademacher P hBg hS h2
  have s3 := measureReal_prod_rademacher_le_of_slice (Measure.pi fun _ : Fin m ↦ P) hS hC hslice
  linarith
private lemma abs_rademacher_empDiff_lt {α : Type*} {m : ℕ} {σ : Fin m → ℝ}
    (hpm : ∀ i, σ i = 1 ∨ σ i = -1) {u v : α → ℝ} (x : Fin m → α) {δ : ℝ}
    (hdist : (m : ℝ)⁻¹ * ∑ i : Fin m, |u (x i) - v (x i)| < δ) :
    |(m : ℝ)⁻¹ * ∑ i : Fin m, σ i * u (x i) - (m : ℝ)⁻¹ * ∑ i : Fin m, σ i * v (x i)| < δ := by
  have hm_nn : (0 : ℝ) ≤ (m : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg m)
  rw [show (m : ℝ)⁻¹ * ∑ i : Fin m, σ i * u (x i) - (m : ℝ)⁻¹ * ∑ i : Fin m, σ i * v (x i) =
      (m : ℝ)⁻¹ * ∑ i : Fin m, σ i * (u (x i) - v (x i)) by
      simp_rw [← mul_sub, ← Finset.sum_sub_distrib, ← mul_sub], abs_mul, abs_of_nonneg hm_nn]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hm_nn).trans_lt ?_
  have hsum_abs : ∑ i : Fin m, |σ i * (u (x i) - v (x i))| = ∑ i : Fin m, |u (x i) - v (x i)| :=
    Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul]; rcases hpm i with h | h <;> simp [h]
  rwa [hsum_abs]
private lemma rademacher_union_cover_bound {α : Type*} {m : ℕ} {C : Finset (α → ℝ)} {K : ℕ}
    (hC_leK : C.card ≤ K) (E : (α → ℝ) → Set (Fin m → ℝ)) {S_sub : Set (Fin m → ℝ)}
    (hsub : S_sub ⊆ {σ : Fin m → ℝ | ¬ ∀ i, σ i = 1 ∨ σ i = -1} ∪ ⋃ q ∈ C, E q)
    (r : ℝ) (hr : 0 ≤ r) (hE : ∀ q ∈ C, (rademacherPi m).real (E q) ≤ r) :
    (rademacherPi m).real S_sub ≤ (K : ℝ) * r := by
  have hnull : (rademacherPi m).real {σ : Fin m → ℝ | ¬ ∀ i, σ i = 1 ∨ σ i = -1} = 0 := by
    rw [measureReal_eq_zero_iff]; exact ae_iff.mp (ae_rademacherPi_eq_pm_one m)
  exact ((measureReal_mono hsub).trans ((measureReal_union_le _ _).trans_eq (by
    rw [hnull, zero_add]))).trans ((measureReal_biUnion_finset_le C _).trans
    ((Finset.sum_le_sum hE).trans ((by rw [Finset.sum_const, nsmul_eq_mul] :
    ∑ _ ∈ C, r ≤ (C.card : ℝ) * r).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hC_leK)
      hr))))
private noncomputable def condPiKernel {α : Type*} [MeasurableSpace α] (κ : Kernel α ℝ)
    [IsMarkovKernel κ] : (m : ℕ) → Kernel (Fin m → α) (Fin m → ℝ)
  | 0 => Kernel.deterministic (fun _ : Fin 0 → α ↦ Fin.elim0) measurable_const
  | m + 1 => ((κ ∥ₖ condPiKernel κ m).comap (MeasurableEquiv.piFinSuccAbove (fun _ :
      Fin (m + 1) ↦ α) 0) (MeasurableEquiv.piFinSuccAbove _ 0).measurable).map
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
private lemma isMarkovKernel_condPiKernel {α : Type*} [MeasurableSpace α] (κ : Kernel α ℝ)
    [IsMarkovKernel κ] (m : ℕ) : IsMarkovKernel (condPiKernel κ m) := by
  induction m with
  | zero => dsimp [condPiKernel]; infer_instance
  | succ m ih =>
      have : IsMarkovKernel (condPiKernel κ m) := ih; have : IsSFiniteKernel (condPiKernel κ m) :=
        inferInstance; have : IsMarkovKernel (κ ∥ₖ condPiKernel κ m) := inferInstance
      exact Kernel.IsMarkovKernel.map _ (MeasurableEquiv.piFinSuccAbove _ 0).symm.measurable
private lemma condPiKernel_apply {α : Type*} [MeasurableSpace α] (κ : Kernel α ℝ)
    [IsMarkovKernel κ] (m : ℕ) (x : Fin m → α) :
    condPiKernel κ m x = Measure.pi fun i : Fin m ↦ κ (x i) := by
  induction m with
  | zero => dsimp [condPiKernel]; rw [Kernel.deterministic_apply]
            exact (Measure.pi_of_empty (fun i : Fin 0 ↦ κ (x i)) Fin.elim0).symm
  | succ m ih =>
      let eα := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ α) 0
      let eℝ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
      have : IsMarkovKernel (condPiKernel κ m) := isMarkovKernel_condPiKernel κ m
      have : IsSFiniteKernel (condPiKernel κ m) := inferInstance
      dsimp [condPiKernel]; rw [Kernel.map_apply _ eℝ.symm.measurable,
        Kernel.comap_apply _ eα.measurable, Kernel.parallelComp_apply,
        show eα x = (x 0, fun j : Fin m ↦ x j.succ) from rfl, ih (fun j : Fin m ↦ x j.succ)]
      exact (measurePreserving_piFinSuccAbove (fun i : Fin (m + 1) ↦ κ (x i)) 0).symm.map_eq
private lemma lintegral_fin_prod_eq_prod {m : ℕ} {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] (f : Fin m → E → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : Fin m → E, ∏ i, f i (x i) ∂(Measure.pi fun _ ↦ μ) = ∏ i, ∫⁻ x, f i x ∂μ := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [← ((measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ) 0).symm).lintegral_comp_emb
        (MeasurableEquiv.measurableEmbedding _)]
      simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
        Fin.prod_univ_succ, Fin.insertNth_zero, Fin.cons_zero, Fin.cons_succ, cast_eq]
      have hm_prod : Measurable (fun x : Fin m → E ↦ ∏ j, f j.succ (x j)) :=
        Finset.measurable_prod _ fun j _ ↦ (hf j.succ).comp (measurable_pi_apply j)
      rw [lintegral_prod_mul (hf 0).aemeasurable hm_prod.aemeasurable,
        ih (fun j ↦ f j.succ) (fun j ↦ hf j.succ)]
private lemma measure_pi_prod_eq_compProd_condPiKernel {α : Type*} [MeasurableSpace α]
    (ρ : Measure (α × ℝ)) [IsProbabilityMeasure ρ] (m : ℕ) :
    have _ : IsMarkovKernel (condPiKernel ρ.condKernel m) := isMarkovKernel_condPiKernel _ m
    let e := MeasurableEquiv.arrowProdEquivProdArrow α ℝ (Fin m)
    Measure.pi (fun _ : Fin m ↦ ρ) =
      ((Measure.pi fun _ : Fin m ↦ ρ.fst) ⊗ₘ condPiKernel ρ.condKernel m).map e.symm := by
  intro _ e; refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply e.symm.measurable (.univ_pi hs),
    Measure.compProd_apply (e.symm.measurable (.univ_pi hs))]
  simp_rw [show ∀ x : Fin m → α, condPiKernel ρ.condKernel m x (Prod.mk x ⁻¹'
      (e.symm ⁻¹' Set.univ.pi s)) = ∏ i : Fin m, ρ.condKernel (x i) {y : ℝ | (x i, y) ∈ s i} from
    fun x ↦ by rw [show Prod.mk x ⁻¹' (e.symm ⁻¹' Set.univ.pi s) =
      Set.univ.pi fun i : Fin m ↦ {y : ℝ | (x i, y) ∈ s i} by ext y; simp [e]; rfl,
      condPiKernel_apply, Measure.pi_pi]]
  rw [lintegral_fin_prod_eq_prod ρ.fst (fun i u ↦ ρ.condKernel u {y : ℝ | (u, y) ∈ s i})
    fun i ↦ ProbabilityTheory.Kernel.measurable_kernel_prodMk_left (hs i)]
  exact Finset.prod_congr rfl fun i _ ↦ Measure.lintegral_condKernel_mem (hs i)

end SymmetrizationHelpers

/-! ### 4. Pollard Uniform $L^1$-Covering Tail Inequality -/

section PollardTail

/-- **Pollard (1984) / Györfi et al. (2002) Theorem 9.1**: uniform $L^1(\nu_m)$-covering tail
bound for the two-sided empirical supremum discrepancy of a uniformly bounded, measurable,
pointwise-separable function class. -/
theorem measureReal_empiricalSupDiscrepancy_gt_le_of_internalLpCoveringNumber
    {α : Type*} [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P]
    {ℱ : Set (α → ℝ)} (hdense : HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {B ε : ℝ} (hB : 0 < B) (hbdd : ∀ f ∈ ℱ, ∀ x, |f x| ≤ B) (hε : 0 < ε)
    {m K : ℕ} (hm : 1 ≤ m)
    (hcov : ∀ x : Fin m → α, empiricalLpCoveringNumber 1 (ε / 8) ℱ x ≤ (K : ℕ∞)) :
    (Measure.pi fun _ : Fin m ↦ P).real {x : Fin m → α | ε < empiricalSupDiscrepancy P ℱ x} ≤
      8 * (K : ℝ) * Real.exp (-(m : ℝ) * ε ^ 2 / (128 * B ^ 2)) := by
  let Pm : Measure (Fin m → α) := Measure.pi fun _ : Fin m ↦ P
  have _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩; have ⟨a₀⟩ := nonempty_of_isProbabilityMeasure P
  rcases ℱ.eq_empty_or_nonempty with rfl | hne
  · simp only [empiricalSupDiscrepancy_empty, hε.not_gt, Set.ofPred_false, measureReal_empty]
    positivity
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast ((Order.one_le_iff_pos.mpr
    ((empiricalLpCoveringNumber_pos_iff 1 (ε / 8) ℱ (fun _ : Fin m ↦ a₀)).mpr hne)).trans
    (hcov (fun _ ↦ a₀)))
  by_cases htriv : (m : ℝ) * ε ^ 2 < 8 * B ^ 2
  · have h1 : (-1 / 16 : ℝ) ≤ -(m : ℝ) * ε ^ 2 / (128 * B ^ 2) := by
      have := div_lt_div_of_pos_right htriv (by positivity : 0 < 128 * B ^ 2)
      rw [show 8 * B ^ 2 / (128 * B ^ 2) = 1 / 16 by field_simp; norm_num] at this
      rw [show -(m : ℝ) * ε ^ 2 / (128 * B ^ 2) = -((m : ℝ) * ε ^ 2 / (128 * B ^ 2)) by ring]
      linarith
    have := Real.add_one_le_exp (-1 / 16 : ℝ); have := Real.exp_le_exp.mpr h1
    exact measureReal_le_one.trans (calc (1 : ℝ) ≤ 8 * 1 * (15 / 16) := by norm_num
      _ ≤ 8 * (K : ℝ) * Real.exp (-(m : ℝ) * ε ^ 2 / (128 * B ^ 2)) := by gcongr; linarith)
  have hmε : 8 * B ^ 2 ≤ (m : ℝ) * ε ^ 2 := not_lt.mp htriv
  obtain ⟨ℱ₀, hℱ₀_sub, hℱ₀_cnt, hℱ₀_lim⟩ := (hasCountablePointwiseDense_def ℱ).mp hdense
  have hne₀ : ℱ₀.Nonempty := by
    obtain ⟨f₀, hf₀⟩ := hne; obtain ⟨u, hu, _⟩ := hℱ₀_lim f₀ hf₀; exact ⟨u 0, hu 0⟩
  obtain ⟨g, hg_eq⟩ := hℱ₀_cnt.exists_eq_range hne₀
  have hg_mem : ∀ k, g k ∈ ℱ := fun k ↦ hℱ₀_sub (hg_eq ▸ mem_range_self k)
  have hdisc_eq := empiricalSupDiscrepancy_eq_of_pointwiseDense (κ := Fin m) P hℱ₀_sub hmeas
    hbdd hℱ₀_lim
  have hbdd₀ : ∀ x : Fin m → α,
      BddAbove ((fun f ↦ |empiricalExpectation x f - ∫ a, f a ∂P|) '' ℱ₀) := fun x ↦ ⟨2 * B, by
    rintro _ ⟨f, hf, rfl⟩; have hfℱ := hℱ₀_sub hf
    exact abs_empiricalExpectation_sub_integral_le_of_osc P (Integrable.of_bound
      (hmeas f hfℱ).aestronglyMeasurable B (ae_of_all P fun a ↦ (Real.norm_eq_abs _).trans_le
        (hbdd f hfℱ a))) (fun a b ↦ by
          linarith [abs_sub (f a) (f b), hbdd f hfℱ a, hbdd f hfℱ b]) x⟩
  let A : ℕ → Set (Fin m → α) := fun k ↦ {x | ε < |empiricalExpectation x (g k) - ∫ a, g k a ∂P|}
  let B_c : ℕ → Set (Fin m → α) := fun k ↦
    {x' | |empiricalExpectation x' (g k) - ∫ a, g k a ∂P| ≤ ε / 2}
  let B_ghost : Set ((Fin m → α) × (Fin m → α)) :=
    ⋃ k : ℕ, {p | ε / 2 < |empiricalExpectation p.1 (g k) - empiricalExpectation p.2 (g k)|}
  let S_rad : Set ((Fin m → α) × (Fin m → ℝ)) :=
    ⋃ k : ℕ, {q | ε / 4 < |(m : ℝ)⁻¹ * ∑ i : Fin m, q.2 i * g k (q.1 i)|}
  have hevent_eq : {x : Fin m → α | ε < empiricalSupDiscrepancy P ℱ x} = ⋃ k : ℕ, A k := by
    ext x; rw [Set.mem_ofPred_eq, hdisc_eq x, empiricalSupDiscrepancy_def,
      lt_csSup_iff (hbdd₀ x) (hne₀.image _), Set.mem_iUnion]
    exact ⟨fun ⟨_, ⟨f, hf, rfl⟩, hlt⟩ ↦ by rw [hg_eq] at hf; obtain ⟨k, rfl⟩ := hf; exact ⟨k, hlt⟩,
      fun ⟨k, hlt⟩ ↦ ⟨_, ⟨g k, hg_eq ▸ mem_range_self k, rfl⟩, hlt⟩⟩
  have hcheb : ∀ k, 1 / 2 ≤ Pm.real (B_c k) := fun k ↦ by
    have hgk_m := hmeas (g k) (hg_mem k)
    have hgk_lp := memLp_of_bounded (ae_of_all P fun a ↦ abs_le.mp (hbdd (g k) (hg_mem k) a))
      hgk_m.aestronglyMeasurable 2
    have hvarP := (variance_le_sq_of_bounded (ae_of_all P fun a ↦ abs_le.mp (hbdd (g k) (hg_mem k)
      a)) hgk_m.aemeasurable).trans_eq (by ring : ((B - -B) / 2) ^ 2 = B ^ 2)
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    refine chebyshev_half_of_var_bound hm hgk_lp (half_pos hε) ?_
    calc Var[g k; P] / ((m : ℝ) * (ε / 2) ^ 2)
        ≤ B ^ 2 / ((m : ℝ) * (ε / 2) ^ 2) := div_le_div_of_nonneg_right hvarP (by positivity)
      _ = 4 * B ^ 2 / ((m : ℝ) * ε ^ 2) := by field_simp; ring
      _ ≤ 4 * B ^ 2 / (8 * B ^ 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hmε
      _ = 1 / 2 := by field_simp; ring
  have hslice : ∀ x : Fin m → α, (rademacherPi m).real (Prod.mk x ⁻¹' S_rad) ≤
      2 * (K : ℝ) * Real.exp (-(m : ℝ) * ε ^ 2 / (128 * B ^ 2)) := fun x ↦ by
    obtain ⟨C, hC_sub, hC_cov, hC_leK⟩ := exists_finset_empiricalLpCover hm x (hcov x)
    let E : (α → ℝ) → Set (Fin m → ℝ) := fun c ↦
      {σ : Fin m → ℝ | ε / 8 < |(m : ℝ)⁻¹ * ∑ i : Fin m, σ i * c (x i)|}
    have hsub_C : Prod.mk x ⁻¹' S_rad ⊆
        {σ : Fin m → ℝ | ¬ ∀ i, σ i = 1 ∨ σ i = -1} ∪ ⋃ c ∈ C, E c := fun σ hσ ↦ by
      by_cases hpm : ∀ i, σ i = 1 ∨ σ i = -1
      · refine Or.inr ?_; obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hσ
        dsimp only [Set.mem_preimage, Set.mem_ofPred_eq] at hk
        obtain ⟨c, hcC, hdist⟩ := hC_cov (g k) (hg_mem k)
        rw [lpDist_empiricalMeasureOfFintype 1 x (hmeas _ (hg_mem k))
          (hmeas _ (hC_sub hcC))] at hdist
        simp only [Real.rpow_one, one_div, inv_one, Fintype.card_fin] at hdist
        have hd := abs_rademacher_empDiff_lt hpm x hdist
        have ht := abs_add_le ((m : ℝ)⁻¹ * ∑ i : Fin m, σ i * c (x i)) ((m : ℝ)⁻¹ * ∑ i : Fin m,
          σ i * g k (x i) - (m : ℝ)⁻¹ * ∑ i : Fin m, σ i * c (x i))
        simp only [add_sub_cancel] at ht
        exact Set.mem_iUnion₂.mpr ⟨c, hcC, by dsimp only [E, Set.mem_ofPred_eq]; linarith⟩
      · exact Or.inl hpm
    refine (rademacher_union_cover_bound hC_leK E hsub_C
      (2 * Real.exp (-(m : ℝ) * ε ^ 2 / (128 * B ^ 2))) (by positivity) fun c hcC ↦ ?_).trans_eq
      (by ring)
    let w : Fin m → ℝ := fun i ↦ (m : ℝ)⁻¹ * c (x i); have : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hw : ∑ i : Fin m, w i ^ 2 ≤ B ^ 2 / (m : ℝ) := (calc
      ∑ i : Fin m, w i ^ 2 = (m : ℝ)⁻¹ ^ 2 * ∑ i : Fin m, c (x i) ^ 2 := by
        simp only [w, mul_pow, ← Finset.mul_sum]
      _ ≤ (m : ℝ)⁻¹ ^ 2 * ∑ _i : Fin m, B ^ 2 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum
        fun i _ ↦ (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _)
          (hbdd c (hC_sub hcC) (x i)) 2)) (sq_nonneg _)).trans_eq (by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp)
    rw [show E c = {σ : Fin m → ℝ | ε / 8 < |∑ i : Fin m, w i * σ i|} by
      ext σ; simp only [E, Set.mem_ofPred_eq, w, Finset.mul_sum]
      rw [Finset.sum_congr rfl fun i _ ↦ show (m : ℝ)⁻¹ * (σ i * c (x i)) =
        (m : ℝ)⁻¹ * c (x i) * σ i by ring]]
    refine (rademacherPi_abs_sum_gt_le w (by positivity) hw (by positivity)).trans_eq ?_
    congr 2; field_simp; ring
  have hmk : ∀ k, Measurable (fun x : Fin m → α ↦ empiricalExpectation x (g k)) :=
    fun k ↦ measurable_empiricalExpectation (hmeas (g k) (hg_mem k))
  rw [hevent_eq]; refine (symm_rademacher_iUnion_le P (A := A) (B_c := B_c)
    (B_ghost := B_ghost) (S_rad := S_rad)
    (fun k ↦ measurableSet_lt measurable_const (continuous_abs.measurable.comp
      ((hmk k).sub measurable_const)))
    (fun k ↦ measurableSet_le (continuous_abs.measurable.comp
      ((hmk k).sub measurable_const)) measurable_const)
    (MeasurableSet.iUnion fun k ↦ measurableSet_lt measurable_const (continuous_abs.measurable.comp
      (((hmk k).comp measurable_fst).sub ((hmk k).comp measurable_snd))))
    (MeasurableSet.iUnion fun k ↦ measurableSet_lt measurable_const (continuous_abs.measurable.comp
      (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
        ((measurable_pi_apply i).comp measurable_snd).mul
          ((hmeas (g k) (hg_mem k)).comp ((measurable_pi_apply i).comp measurable_fst))))))
    hcheb (fun k p ⟨hp1, hp2⟩ ↦ by
      have h1 := disjointed_subset A k hp1; simp only [A, B_c, Set.mem_ofPred_eq] at h1 hp2
      have := abs_sub_le (empiricalExpectation p.1 (g k)) (empiricalExpectation p.2 (g k))
        (∫ a, g k a ∂P); exact Set.mem_iUnion.mpr ⟨k, by dsimp only [Set.mem_ofPred_eq]; linarith⟩)
    (fun p σ hσ hmem ↦ by
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hmem; simp only [Set.mem_ofPred_eq] at hk
      rw [coordSwapReal_empDiff hσ, show (m : ℝ)⁻¹ * ∑ i : Fin m, σ i * (g k (p.1 i) -
        g k (p.2 i)) = ((m : ℝ)⁻¹ * ∑ i : Fin m, σ i * g k (p.1 i)) -
          ((m : ℝ)⁻¹ * ∑ i : Fin m, σ i * g k (p.2 i)) by
        simp_rw [mul_sub, Finset.sum_sub_distrib, mul_sub]] at hk
      have := abs_sub_le ((m : ℝ)⁻¹ * ∑ i : Fin m, σ i * g k (p.1 i)) 0
        ((m : ℝ)⁻¹ * ∑ i : Fin m, σ i * g k (p.2 i))
      simp only [sub_zero, zero_sub, abs_neg] at this
      rcases lt_or_ge (ε / 4) |(m : ℝ)⁻¹ * ∑ i : Fin m, σ i * g k (p.1 i)| with h1 | h1
      · exact Or.inl (Set.mem_iUnion.mpr ⟨k, h1⟩)
      · exact Or.inr (Set.mem_iUnion.mpr ⟨k, by dsimp only [S_rad, Set.mem_ofPred_eq]; linarith⟩))
    (by positivity) hslice).trans_eq (by ring)

end PollardTail

/-! ### 5. Györfi–Kohler–Krzyżak–Walk Relative Concentration Inequality -/

section GyorfiConcentration

private lemma abs_sqDiff_sub_sqDiff_le {α : Type*} {f g f_reg : α → ℝ} {B : ℝ}
    (hf : ∀ x, |f x| ≤ B) (hg : ∀ x, |g x| ≤ B) (hreg : ∀ x, |f_reg x| ≤ B) (x : α) :
    |(f x - f_reg x) ^ 2 - (g x - f_reg x) ^ 2| ≤ 4 * B * |f x - g x| := by
  rw [show (f x - f_reg x) ^ 2 - (g x - f_reg x) ^ 2 = (f x + g x - 2 * f_reg x) * (f x - g x)
    by ring, abs_mul]; refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have h2 : |2 * f_reg x| = 2 * |f_reg x| := by rw [abs_mul, abs_of_pos zero_lt_two]
  have h1 := abs_sub (f x + g x) (2 * f_reg x); have h0 := abs_add_le (f x) (g x)
  linarith [hf x, hg x, hreg x]
private lemma empExp_sqDiff_sub_lt {α : Type*} {m : ℕ} {f g f_reg : α → ℝ} {B δ : ℝ} (hB : 0 < B)
    (hf : ∀ x, |f x| ≤ B) (hg : ∀ x, |g x| ≤ B) (hreg : ∀ x, |f_reg x| ≤ B)
    (x : Fin m → α) (hdist : (m : ℝ)⁻¹ * ∑ i : Fin m, |f (x i) - g (x i)| < δ) :
    (m : ℝ)⁻¹ * ∑ i : Fin m, |(f (x i) - f_reg (x i)) ^ 2 - (g (x i) - f_reg (x i)) ^ 2| <
      4 * B * δ := by
  have hm_nn : (0 : ℝ) ≤ (m : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg m)
  calc (m : ℝ)⁻¹ * ∑ i : Fin m, |(f (x i) - f_reg (x i)) ^ 2 - (g (x i) - f_reg (x i)) ^ 2|
      ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, 4 * B * |f (x i) - g (x i)| := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ abs_sqDiff_sub_sqDiff_le hf hg hreg (x i)) hm_nn
    _ = 4 * B * ((m : ℝ)⁻¹ * ∑ i : Fin m, |f (x i) - g (x i)|) := by rw [← Finset.mul_sum]; ring
    _ < 4 * B * δ := mul_lt_mul_of_pos_left hdist (by positivity)
private lemma gyorfi_rate_le {B αp ε : ℝ} {m : ℕ} (hB : 1 ≤ B) (hα : 0 < αp) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1 / 2) {coeff : ℝ} (hcoeff : 1 / 214 ≤ coeff) :
    ε ^ 2 * (1 - ε) * αp * (m : ℝ) / (214 * (1 + ε) * B ^ 4) ≤
      coeff * (ε ^ 2 * αp * (m : ℝ) / B ^ 2) := by
  have hB2_le : B ^ 2 ≤ B ^ 4 := by have : 1 ≤ B ^ 2 := one_le_pow₀ hB; nlinarith
  have h1me : (1 - ε) / (1 + ε) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have h1pe : 1 + ε ≠ 0 := by linarith
  have hB4 : B ^ 4 ≠ 0 := by positivity
  rw [show ε ^ 2 * (1 - ε) * αp * (m : ℝ) / (214 * (1 + ε) * B ^ 4) = ((1 - ε) / (1 + ε)) *
      (ε ^ 2 * αp * (m : ℝ) / (214 * B ^ 4)) by field_simp]
  calc ((1 - ε) / (1 + ε)) * (ε ^ 2 * αp * (m : ℝ) / (214 * B ^ 4))
      ≤ 1 * (ε ^ 2 * αp * (m : ℝ) / (214 * B ^ 4)) := by gcongr
    _ ≤ (1 / 214 : ℝ) * (ε ^ 2 * αp * (m : ℝ) / B ^ 2) := by
        rw [one_mul, show (1 / 214 : ℝ) * (ε ^ 2 * αp * (m : ℝ) / B ^ 2) =
          ε ^ 2 * αp * (m : ℝ) / (214 * B ^ 2) by ring]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
    _ ≤ coeff * (ε ^ 2 * αp * (m : ℝ) / B ^ 2) := by gcongr
private lemma abs_empExp_sqDiff_sub_lt {α : Type*} {m : ℕ} {f g f_reg : α → ℝ} {B δ : ℝ}
    (hB : 0 < B) (hf : ∀ x, |f x| ≤ B) (hg : ∀ x, |g x| ≤ B) (hreg : ∀ x, |f_reg x| ≤ B)
    (x : Fin m → α) (hdist : (m : ℝ)⁻¹ * ∑ i : Fin m, |f (x i) - g (x i)| < δ) :
    |empiricalExpectation x (fun u ↦ (f u - f_reg u) ^ 2) -
        empiricalExpectation x (fun u ↦ (g u - f_reg u) ^ 2)| < 4 * B * δ := by
  have hm_nn : (0 : ℝ) ≤ (m : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg m)
  rw [empiricalExpectation_def, empiricalExpectation_def, Fintype.card_fin, ← mul_sub,
    ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hm_nn]
  exact (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hm_nn).trans_lt
    (empExp_sqDiff_sub_lt hB hf hg hreg x hdist)
private lemma gyorfi_bound_E1 {α : Type*} [MeasurableSpace α] (ρ : Measure (α × ℝ))
    [IsProbabilityMeasure ρ] {B αp βp ε : ℝ} (hB : 1 ≤ B) (hα : 0 < αp) (hβ : 0 < βp)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) {m K : ℕ} (hm : 1 ≤ m)
    (h_big : 428 * B ^ 2 < ε ^ 2 * αp * (m : ℝ))
    {ℱ ℱ₀ : Set (α → ℝ)} (hsub : ℱ₀ ⊆ ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    (hfB : ∀ f ∈ ℱ, ∀ x, |f x| ≤ B) {g : ℕ → α → ℝ} (hg_eq : ℱ₀ = Set.range g)
    (hcov : ∀ x : Fin m → α, empiricalLpCoveringNumber 1 (βp * ε / (20 * B)) ℱ x ≤ (K : ℕ∞))
    {f_reg : α → ℝ} (hfreg_meas : Measurable f_reg) (hfreg_bdd : ∀ x, |f_reg x| ≤ B) :
    let Pm : Measure (Fin m → α) := Measure.pi fun _ : Fin m ↦ ρ.fst
    let hf : (α → ℝ) → α → ℝ := fun f x ↦ (f x - f_reg x) ^ 2
    let δ : ℝ := (2 / 5 : ℝ) * ε
    Pm.real {x : Fin m → α | ∃ f ∈ ℱ₀,
      δ * (αp + (8 / 5 : ℝ) * βp + ∫ u, hf f u ∂ρ.fst + empiricalExpectation x (hf f)) <
        |∫ u, hf f u ∂ρ.fst - empiricalExpectation x (hf f)|} ≤
      8 * (K : ℝ) * Real.exp (-ε ^ 2 * (1 - ε) * αp * (m : ℝ) / (214 * (1 + ε) * B ^ 4)) := by
  intro Pm hf δ; let θ : ℝ := (2 / 25 : ℝ) * ε
  let c : ℝ := (δ - (2 / 25 : ℝ) * ε) / (1 + (2 / 25 : ℝ) * ε)
  let D := -ε ^ 2 * (1 - ε) * αp * (m : ℝ) / (214 * (1 + ε) * B ^ 4)
  have hδ_eq : δ = (2 / 5 : ℝ) * ε := rfl
  have hc_pos : 0 < c := div_pos (by linarith) (by linarith)
  have hc_le_δ : c ≤ δ := (div_le_div_of_nonneg_right (by linarith)
    (by linarith)).trans (div_le_self (by linarith [hδ_eq]) (by linarith))
  have hg_mem : ∀ k, g k ∈ ℱ := fun k ↦ hsub (hg_eq ▸ mem_range_self k)
  have hf_meas : ∀ f ∈ ℱ, Measurable (hf f) := fun f hfℱ ↦
    ((hmeas f hfℱ).sub hfreg_meas).pow_const 2
  have hek : ∀ k, Measurable (fun x : Fin m → α ↦ empiricalExpectation x (hf (g k))) :=
    fun k ↦ measurable_empiricalExpectation (hf_meas (g k) (hg_mem k))
  have hf_bdd : ∀ f ∈ ℱ, ∀ x, hf f x ∈ Set.Icc 0 (4 * B ^ 2) := fun f hfℱ x ↦ by
    have hd : |f x - f_reg x| ≤ 2 * B :=
      (abs_sub _ _).trans (by linarith [hfB f hfℱ x, hfreg_bdd x])
    exact ⟨sq_nonneg _, (sq_abs _).symm.trans_le
      ((pow_le_pow_left₀ (abs_nonneg _) hd 2).trans_eq (by ring))⟩
  let A : ℕ → Set (Fin m → α) := fun k ↦ {x | δ * (αp + (8 / 5 : ℝ) * βp +
    ∫ u, hf (g k) u ∂ρ.fst + empiricalExpectation x (hf (g k))) <
      |∫ u, hf (g k) u ∂ρ.fst - empiricalExpectation x (hf (g k))|}
  have hset_eq : {x : Fin m → α | ∃ f ∈ ℱ₀, δ * (αp + (8 / 5 : ℝ) * βp + ∫ u, hf f u ∂ρ.fst +
      empiricalExpectation x (hf f)) < |∫ u, hf f u ∂ρ.fst - empiricalExpectation x (hf f)|} =
      ⋃ k : ℕ, A k := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, A]; exact ⟨fun ⟨f, hfmem, hlt⟩ ↦ by
      rw [hg_eq] at hfmem; obtain ⟨k, rfl⟩ := hfmem; exact ⟨k, hlt⟩,
      fun ⟨k, hlt⟩ ↦ ⟨g k, hg_eq ▸ mem_range_self k, hlt⟩⟩
  let B_c : ℕ → Set (Fin m → α) := fun k ↦ {x' |
    |empiricalExpectation x' (hf (g k)) - ∫ u, hf (g k) u ∂ρ.fst| ≤
      θ * (αp + ∫ u, hf (g k) u ∂ρ.fst)}
  let B_ghost : Set ((Fin m → α) × (Fin m → α)) := ⋃ k : ℕ, {p | (8 / 5 : ℝ) * δ * βp +
    c * (αp + empiricalExpectation p.1 (hf (g k)) + empiricalExpectation p.2 (hf (g k))) <
      |empiricalExpectation p.1 (hf (g k)) - empiricalExpectation p.2 (hf (g k))|}
  let S_rad : Set ((Fin m → α) × (Fin m → ℝ)) := ⋃ k : ℕ, {q | (4 / 5 : ℝ) * δ * βp +
    c * (αp / 2 + empiricalExpectation q.1 (hf (g k))) <
      |(m : ℝ)⁻¹ * ∑ i : Fin m, q.2 i * hf (g k) (q.1 i)|}
  have hcheb : ∀ k, 1 / 2 ≤ Pm.real (B_c k) := fun k ↦ by
    let h := hf (g k); let Eh := ∫ u, h u ∂ρ.fst
    have hEh_nn : 0 ≤ Eh := integral_nonneg fun u ↦ (hf_bdd (g k) (hg_mem k) u).1
    have hh_lp := memLp_of_bounded (ae_of_all ρ.fst fun u ↦ hf_bdd (g k) (hg_mem k) u)
      (hf_meas (g k) (hg_mem k)).aestronglyMeasurable 2
    have hvarP := (variance_le_expectation_sq (hf_meas (g k) (hg_mem k)).aestronglyMeasurable).trans
      ((integral_mono hh_lp.integrable_sq ((hh_lp.integrable one_le_two).const_mul _) fun u ↦ by
        rw [sq]; exact mul_le_mul_of_nonneg_right (hf_bdd (g k) (hg_mem k) u).2
          (hf_bdd (g k) (hg_mem k) u).1).trans_eq (integral_const_mul _ _))
    refine chebyshev_half_of_var_bound hm hh_lp
      (mul_pos (by positivity) (add_pos_of_pos_of_nonneg hα hEh_nn)) ?_
    rcases eq_or_lt_of_le hEh_nn with h0 | hpos
    · rw [le_antisymm (hvarP.trans (by dsimp only [Eh] at h0; rw [← h0]; simp))
        (variance_nonneg _ _)]; norm_num
    · have : 4 * αp * Eh ≤ (αp + Eh) ^ 2 := by nlinarith [sq_nonneg (αp - Eh)]
      have hEh_ne := hpos.ne'; have hB_ne : B ≠ 0 := by positivity
      calc Var[h; ρ.fst] / ((m : ℝ) * (θ * (αp + Eh)) ^ 2)
          ≤ (4 * B ^ 2 * Eh) / ((m : ℝ) * θ ^ 2 * (4 * αp * Eh)) := by
            rw [mul_pow, ← mul_assoc]
            exact (div_le_div_of_nonneg_right hvarP (by positivity)).trans
              (div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr))
        _ = 625 * B ^ 2 / (4 * (ε ^ 2 * αp * (m : ℝ))) := by dsimp only [θ]; field_simp; ring
        _ ≤ 625 * B ^ 2 / (4 * (428 * B ^ 2)) := by gcongr
        _ ≤ 1 / 2 := by rw [show 625 * B ^ 2 / (4 * (428 * B ^ 2)) = (625 / 1712 : ℝ) *
            (B ^ 2 / B ^ 2) by ring, div_self (pow_ne_zero 2 hB_ne), mul_one]; norm_num
  have hslice_E1 : ∀ x : Fin m → α, (rademacherPi m).real (Prod.mk x ⁻¹' S_rad) ≤
      2 * (K : ℝ) * Real.exp D := fun x ↦ by
    have _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    obtain ⟨C, hC_sub, hC_cov, hC_leK⟩ := exists_finset_empiricalLpCover hm x (hcov x)
    let E : (α → ℝ) → Set (Fin m → ℝ) := fun q ↦ {σ |
      c * (αp / 2 + empiricalExpectation x (hf q)) < |(m : ℝ)⁻¹ * ∑ i : Fin m, σ i * hf q (x i)|}
    have hsub_C : Prod.mk x ⁻¹' S_rad ⊆
        {σ : Fin m → ℝ | ¬ ∀ i, σ i = 1 ∨ σ i = -1} ∪ ⋃ q ∈ C, E q := fun σ hσ ↦ by
      by_cases hpm : ∀ i, σ i = 1 ∨ σ i = -1
      · refine Or.inr ?_; obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hσ
        dsimp only [S_rad, Set.mem_preimage, Set.mem_ofPred_eq] at hk
        obtain ⟨q, hqC, hdist⟩ := hC_cov (g k) (hg_mem k)
        rw [lpDist_empiricalMeasureOfFintype 1 x (hmeas _ (hg_mem k))
          (hmeas _ (hC_sub hqC))] at hdist
        simp only [Real.rpow_one, one_div, inv_one, Fintype.card_fin] at hdist
        have hlp := empExp_sqDiff_sub_lt (by linarith) (hfB _ (hg_mem k)) (hfB _ (hC_sub hqC))
          hfreg_bdd x hdist
        have he := abs_empExp_sqDiff_sub_lt (by linarith) (hfB _ (hg_mem k))
          (hfB _ (hC_sub hqC)) hfreg_bdd x hdist
        rw [show 4 * B * (βp * ε / (20 * B)) = (1 / 5 : ℝ) * βp * ε by field_simp; ring] at hlp he
        have hr := abs_rademacher_empDiff_lt (u := hf (g k)) (v := hf q) hpm x hlp
        have ht := abs_add_le ((m : ℝ)⁻¹ * ∑ i : Fin m, σ i * hf q (x i)) ((m : ℝ)⁻¹ *
          ∑ i : Fin m, σ i * hf (g k) (x i) - (m : ℝ)⁻¹ * ∑ i : Fin m, σ i * hf q (x i))
        simp only [add_sub_cancel] at ht
        have hc15 : c ≤ 1 / 5 := hc_le_δ.trans (by linarith [hδ_eq])
        have hP := (abs_sub_lt_iff.mp he).2
        have : (1 + c) * ((1 / 5 : ℝ) * βp * ε) ≤ (6 / 25 : ℝ) * (βp * ε) := by
          nlinarith [mul_nonneg hβ.le hε0.le]
        exact Set.mem_iUnion₂.mpr ⟨q, hqC, by
          dsimp only [E, Set.mem_ofPred_eq]; rw [hδ_eq] at hk
          nlinarith [mul_pos hβ hε0, mul_le_mul_of_nonneg_left (by linarith : empiricalExpectation x
            (hf q) - (1 / 5 : ℝ) * βp * ε ≤ empiricalExpectation x (hf (g k))) hc_pos.le]⟩
      · exact Or.inl hpm
    refine (rademacher_union_cover_bound hC_leK E hsub_C (2 * Real.exp D) (by positivity)
      fun q hqC ↦ ?_).trans_eq (by ring)
    let Pq := empiricalExpectation x (hf q)
    rcases (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦
        (hf_bdd q (hC_sub hqC) _).1) : 0 ≤ Pq).eq_or_lt with h0 | hPq_pos
    · have hzero : ∀ i : Fin m, hf q (x i) = 0 := fun i ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ (hf_bdd q (hC_sub hqC) _).1).mp (by
          have h1 := congrArg (fun r ↦ (m : ℝ) * r) h0.symm
          rwa [Fintype.card_fin, mul_inv_cancel_left₀ (Nat.cast_pos.mpr hm).ne',
            mul_zero] at h1) i (Finset.mem_univ i)
      have hEq_empty : E q = ∅ := by
        ext σ; simp only [E, Set.mem_ofPred_eq, hzero, mul_zero, Finset.sum_const_zero, abs_zero,
          Set.mem_empty_iff_false, iff_false, not_lt]
        have hPq_nn : 0 ≤ empiricalExpectation x (hf q) := mul_nonneg (inv_nonneg.mpr
          (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ (hf_bdd q (hC_sub hqC) _).1)
        exact mul_nonneg hc_pos.le (by linarith)
      rw [hEq_empty, measureReal_empty]; positivity
    · have hPq : 0 < Pq := by
        simpa only [Pq, empiricalExpectation_def, Fintype.card_fin] using hPq_pos
      let w : Fin m → ℝ := fun i ↦ (m : ℝ)⁻¹ * hf q (x i); let v : ℝ := (4 * B ^ 2 / (m : ℝ)) * Pq
      have hsum_le : ∑ i : Fin m, hf q (x i) ^ 2 ≤ ∑ i : Fin m, (4 * B ^ 2) * hf q (x i) :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [sq]; exact mul_le_mul_of_nonneg_right (hf_bdd q (hC_sub hqC) (x i)).2
            (hf_bdd q (hC_sub hqC) (x i)).1
      have hw : ∑ i : Fin m, w i ^ 2 ≤ v := (calc
        ∑ i : Fin m, w i ^ 2 = (m : ℝ)⁻¹ ^ 2 * ∑ i : Fin m, hf q (x i) ^ 2 := by
          simp only [w, mul_pow, ← Finset.mul_sum]
        _ ≤ (m : ℝ)⁻¹ ^ 2 * ∑ i : Fin m, (4 * B ^ 2) * hf q (x i) :=
          mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
        ).trans_eq (by dsimp only [v, Pq]; rw [empiricalExpectation_def, Fintype.card_fin,
          ← Finset.mul_sum]; ring)
      rw [show E q = {σ : Fin m → ℝ | c * (αp / 2 + Pq) < |∑ i : Fin m, w i * σ i|} by
        ext σ; simp only [E, Set.mem_ofPred_eq, w, Finset.mul_sum]
        rw [Finset.sum_congr rfl fun i _ ↦ show (m : ℝ)⁻¹ * (σ i * hf q (x i)) =
          (m : ℝ)⁻¹ * hf q (x i) * σ i by ring]]
      refine (rademacherPi_abs_sum_gt_le w (by positivity) hw (by positivity)).trans ?_; gcongr
      have hc_ge : (4 / 13 : ℝ) * ε ≤ c := (div_le_div_of_nonneg_left (by linarith [hδ_eq])
        (by positivity) (by dsimp only [θ]; linarith : 1 + θ ≤ 26 / 25)).trans_eq' (by ring)
      have hamgm : 2 * αp * Pq ≤ (αp / 2 + Pq) ^ 2 := by nlinarith [sq_nonneg (αp / 2 - Pq)]
      have hrate := gyorfi_rate_le (αp := αp) (m := m) hB hα hε0 hε1
        (by norm_num : (1 / 214 : ℝ) ≤ 4 / 169)
      have hstep1 : (m : ℝ) * ((4 / 13 : ℝ) * ε) ^ 2 * αp / (4 * B ^ 2) ≤
          (m : ℝ) * c ^ 2 * αp / (4 * B ^ 2) := by gcongr
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm; have hPq_ne := hPq.ne'
      calc -(c * (αp / 2 + Pq)) ^ 2 / (2 * v) ≤ -(c ^ 2 * (2 * αp * Pq)) / (2 * v) := by
            rw [mul_pow, neg_div, neg_div, neg_le_neg_iff]; exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hamgm (sq_nonneg c)) (by positivity)
        _ = -((m : ℝ) * c ^ 2 * αp / (4 * B ^ 2)) := by dsimp [v]; field_simp
        _ ≤ D := by rw [show D = -(ε ^ 2 * (1 - ε) * αp * (m : ℝ) / (214 * (1 + ε) * B ^ 4)) by
              dsimp [D]; ring, neg_le_neg_iff]; linarith [show (m : ℝ) * ((4 / 13 : ℝ) * ε) ^ 2 *
              αp / (4 * B ^ 2) = (4 / 169 : ℝ) * (ε ^ 2 * αp * (m : ℝ) / B ^ 2) by ring]
  rw [hset_eq]; refine (symm_rademacher_iUnion_le ρ.fst (A := A) (B_c := B_c)
    (B_ghost := B_ghost) (S_rad := S_rad)
    (fun k ↦ measurableSet_lt (measurable_const.mul (measurable_const.add (hek k)))
      (continuous_abs.measurable.comp (measurable_const.sub (hek k))))
    (fun k ↦ measurableSet_le (continuous_abs.measurable.comp ((hek k).sub measurable_const))
      measurable_const)
    (MeasurableSet.iUnion fun k ↦ measurableSet_lt (measurable_const.add (measurable_const.mul
      ((measurable_const.add ((hek k).comp measurable_fst)).add ((hek k).comp measurable_snd))))
      (continuous_abs.measurable.comp (((hek k).comp measurable_fst).sub
        ((hek k).comp measurable_snd))))
    (MeasurableSet.iUnion fun k ↦ measurableSet_lt (measurable_const.add (measurable_const.mul
      (measurable_const.add ((hek k).comp measurable_fst)))) (continuous_abs.measurable.comp
      (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
        ((measurable_pi_apply i).comp measurable_snd).mul ((hf_meas (g k) (hg_mem k)).comp
          ((measurable_pi_apply i).comp measurable_fst)))))) hcheb (fun k p ⟨hp1, hp2⟩ ↦ by
      have h1 := disjointed_subset A k hp1; simp only [A, B_c, Set.mem_ofPred_eq] at h1 hp2
      have hP1_nn : 0 ≤ empiricalExpectation p.1 (hf (g k)) := mul_nonneg (inv_nonneg.mpr
        (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ (hf_bdd (g k) (hg_mem k) _).1)
      have hle1 : αp + empiricalExpectation p.2 (hf (g k)) ≤
          (1 + θ) * (αp + ∫ u, hf (g k) u ∂ρ.fst) := by linarith [(abs_sub_le_iff.mp hp2).1]
      have h_rel : c * (αp + empiricalExpectation p.2 (hf (g k))) ≤
          (δ - θ) * (αp + ∫ u, hf (g k) u ∂ρ.fst) := by
        calc c * (αp + empiricalExpectation p.2 (hf (g k)))
            ≤ ((δ - θ) / (1 + θ)) * ((1 + θ) * (αp + ∫ u, hf (g k) u ∂ρ.fst)) := by
              dsimp only [c, θ]; gcongr
          _ = (δ - θ) * (αp + ∫ u, hf (g k) u ∂ρ.fst) := by
              have : 0 < 1 + θ := by dsimp [θ]; linarith
              field_simp
      have htri := abs_sub_le (empiricalExpectation p.1 (hf (g k)))
        (empiricalExpectation p.2 (hf (g k))) (∫ u, hf (g k) u ∂ρ.fst)
      rw [abs_sub_comm (empiricalExpectation p.1 (hf (g k)))] at htri
      have := mul_le_mul_of_nonneg_right hc_le_δ hP1_nn
      exact Set.mem_iUnion.mpr ⟨k, by dsimp only [B_ghost, Set.mem_ofPred_eq]; linarith [hc_pos]⟩)
    (fun p σ hσ hmem ↦ by
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hmem; simp only [Set.mem_ofPred_eq] at hk
      rw [coordSwapReal_empDiff hσ, add_assoc, coordSwapReal_empAdd σ p (hf (g k)), show (m : ℝ)⁻¹ *
        ∑ i : Fin m, σ i * (hf (g k) (p.1 i) - hf (g k) (p.2 i)) = ((m : ℝ)⁻¹ * ∑ i : Fin m, σ i *
        hf (g k) (p.1 i)) - ((m : ℝ)⁻¹ * ∑ i : Fin m, σ i * hf (g k) (p.2 i)) by
        simp_rw [mul_sub, Finset.sum_sub_distrib, mul_sub]] at hk
      have := abs_sub_le ((m : ℝ)⁻¹ * ∑ i : Fin m, σ i * hf (g k) (p.1 i)) 0
        ((m : ℝ)⁻¹ * ∑ i : Fin m, σ i * hf (g k) (p.2 i)); simp only [sub_zero, zero_sub, abs_neg]
        at this
      rcases lt_or_ge ((4 / 5 : ℝ) * δ * βp + c * (αp / 2 + empiricalExpectation p.1 (hf (g k))))
          |(m : ℝ)⁻¹ * ∑ i : Fin m, σ i * hf (g k) (p.1 i)| with h1 | h1
      · exact Or.inl (Set.mem_iUnion.mpr ⟨k, h1⟩)
      · exact Or.inr (Set.mem_iUnion.mpr ⟨k, by dsimp only [S_rad, Set.mem_ofPred_eq]; linarith⟩))
    (by positivity) hslice_E1).trans_eq (by ring)

private lemma gyorfi_E2_bernstein_single {α : Type*} [MeasurableSpace α] (ρ : Measure (α × ℝ))
    [IsProbabilityMeasure ρ] {B αp ε : ℝ} (hB : 1 ≤ B) (hα : 0 < αp) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1 / 2) {m : ℕ} (hm : 1 ≤ m) {f_reg q : α → ℝ} (hfreg_bdd : ∀ x, |f_reg x| ≤ B)
    (hqB : ∀ x, |q x| ≤ B) (x : Fin m → α) (hx : ∀ i : Fin m, (∀ᵐ y ∂(ρ.condKernel (x i)),
      |y| ≤ B) ∧ f_reg (x i) = regressionFun ρ (x i) ∧
      Integrable (fun y : ℝ ↦ y) (ρ.condKernel (x i))) :
    let νy : Measure (Fin m → ℝ) := Measure.pi fun i : Fin m ↦ ρ.condKernel (x i)
    let Pq := empiricalExpectation x (fun u ↦ (q u - f_reg u) ^ 2)
    let Bf_q : (Fin m → α × ℝ) → ℝ := fun z ↦ (2 / (m : ℝ)) *
      ∑ i : Fin m, (q (z i).1 - f_reg (z i).1) * ((z i).2 - f_reg (z i).1)
    νy.real {y : Fin m → ℝ | (9 / 50 : ℝ) * ε * (αp + Pq) < Bf_q (fun i ↦ (x i, y i))} ≤
      Real.exp (-ε ^ 2 * (1 - ε) * αp * (m : ℝ) / (214 * (1 + ε) * B ^ 4)) := by
  intro νy Pq Bf_q; let hf_q : α → ℝ := fun u ↦ (q u - f_reg u) ^ 2
  let W : Fin m → (Fin m → ℝ) → ℝ := fun i y ↦ 2 * (q (x i) - f_reg (x i)) * (y i - f_reg (x i))
  have hW_m : ∀ i : Fin m, Measurable (W i) :=
    fun i ↦ measurable_const.mul ((measurable_pi_apply i).sub measurable_const)
  have hW_ae : ∀ i : Fin m, ∀ᵐ y ∂νy, |W i y| ≤ 8 * B ^ 2 := fun i ↦ (ae_of_ae_map
    (measurable_pi_apply i).aemeasurable ((measurePreserving_eval (fun j ↦ ρ.condKernel (x j))
      i).map_eq.symm ▸ (hx i).1)).mono fun y hyi ↦ by
    have hd1 : |q (x i) - f_reg (x i)| ≤ 2 * B :=
      (abs_sub _ _).trans (by linarith [hqB (x i), hfreg_bdd (x i)])
    have hd2 : |y i - f_reg (x i)| ≤ 2 * B :=
      (abs_sub _ _).trans (by linarith [hyi, hfreg_bdd (x i)])
    dsimp [W]; rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]
    nlinarith [abs_nonneg (q (x i) - f_reg (x i)), abs_nonneg (y i - f_reg (x i))]
  let t : ℝ := (9 / 50 : ℝ) * ε * (αp + Pq); have hPq_nn : 0 ≤ Pq :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hbern := ((iIndepFun_pi (μ := fun i : Fin m ↦ ρ.condKernel (x i)) fun _ ↦
    aemeasurable_id).comp (fun i yᵢ ↦ 2 * (q (x i) - f_reg (x i)) * (yᵢ - f_reg (x i))) fun _ ↦
      measurable_const.mul (measurable_id.sub measurable_const)).measureReal_sum_ge_le_of_ae_le
    (s := Finset.univ) (fun i _ ↦ MemLp.of_bound (measurable_const.mul ((measurable_pi_apply
      i).sub measurable_const)).aestronglyMeasurable (8 * B ^ 2) ((hW_ae i).mono fun _ hy ↦ by
      dsimp only [W] at hy; simpa [Real.norm_eq_abs] using hy)) (fun i _ ↦ by
      have heval := integral_comp_eval (μ := fun j : Fin m ↦ ρ.condKernel (x j)) (i := i)
        (f := fun yᵢ : ℝ ↦ 2 * (q (x i) - f_reg (x i)) * (yᵢ - f_reg (x i)))
        (measurable_const.mul (measurable_id.sub measurable_const)).aestronglyMeasurable
      change νy[W i] = _ at heval
      rw [show (∫ ω : Fin m → ℝ, ((fun yᵢ ↦ 2 * (q (x i) - f_reg (x i)) * (yᵢ - f_reg (x i))) ∘
          fun ω ↦ id (ω i)) ω ∂νy) = νy[W i] from rfl, heval, integral_const_mul, integral_sub
        (hx i).2.2 (integrable_const _), integral_const, probReal_univ, one_smul,
        ← regressionFun_def ρ (x i), (hx i).2.1, sub_self, mul_zero])
    (fun i _ ↦ (hW_ae i).mono fun _ hy ↦ (le_abs_self _).trans hy) (by positivity : 0 ≤ (m : ℝ) * t)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsub_sum : {y : Fin m → ℝ | t < Bf_q (fun i ↦ (x i, y i))} ⊆
      {y : Fin m → ℝ | (m : ℝ) * t ≤ ∑ i : Fin m, W i y} := fun y hy ↦ by
    simp only [Set.mem_ofPred_eq, Bf_q, W] at hy ⊢
    rw [show ∑ i : Fin m, 2 * (q (x i) - f_reg (x i)) * (y i - f_reg (x i)) = (m : ℝ) *
        ((2 / (m : ℝ)) * ∑ i : Fin m, (q (x i) - f_reg (x i)) * (y i - f_reg (x i))) by
      rw [← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; field_simp]
    exact (mul_lt_mul_of_pos_left hy hm_pos).le
  have hvar_sum : ∑ i : Fin m, ∫ y, W i y ^ 2 ∂νy ≤ 4 * (m : ℝ) * B ^ 2 * Pq := (calc
    ∑ i : Fin m, ∫ y, W i y ^ 2 ∂νy ≤ ∑ i : Fin m, 4 * B ^ 2 * hf_q (x i) := Finset.sum_le_sum
      fun i _ ↦ by
        have heval : ∫ y, W i y ^ 2 ∂νy =
            ∫ yᵢ : ℝ, 4 * hf_q (x i) * (yᵢ - f_reg (x i)) ^ 2 ∂(ρ.condKernel (x i)) :=
          (integral_comp_eval (μ := fun j : Fin m ↦ ρ.condKernel (x j)) (i := i)
            ((measurable_const.mul (measurable_id.sub measurable_const)).pow_const
              2).aestronglyMeasurable).trans
            (integral_congr_ae (ae_of_all _ fun yᵢ ↦ by dsimp [W, hf_q]; ring))
        have hvy : ∫ yᵢ : ℝ, (yᵢ - f_reg (x i)) ^ 2 ∂(ρ.condKernel (x i)) ≤ B ^ 2 := by
          rw [show ∫ yᵢ : ℝ, (yᵢ - f_reg (x i)) ^ 2 ∂(ρ.condKernel (x i)) =
              Var[id; ρ.condKernel (x i)] by
            rw [variance_eq_integral aemeasurable_id]; simp only [id_eq]
            rw [← regressionFun_def ρ (x i), (hx i).2.1]]
          exact (variance_le_sq_of_bounded ((hx i).1.mono fun _ hy ↦ abs_le.mp hy)
            aemeasurable_id).trans_eq (by ring)
        rw [heval, integral_const_mul]; exact (mul_le_mul_of_nonneg_left hvy
          (by dsimp [hf_q]; positivity)).trans_eq (by ring)).trans_eq (by
      rw [← Finset.mul_sum, show Pq = (m : ℝ)⁻¹ * ∑ i : Fin m, hf_q (x i) by
        rw [show Pq = empiricalExpectation x hf_q from rfl, empiricalExpectation_def,
          Fintype.card_fin]]; field_simp)
  have ham1 : 4 * Pq ≤ (αp + Pq) ^ 2 / αp := by rw [le_div_iff₀ hα]; nlinarith [sq_nonneg (αp - Pq)]
  have ham2 : αp + Pq ≤ (αp + Pq) ^ 2 / αp := by rw [le_div_iff₀ hα]; nlinarith
  have hdenom_le : (∑ i : Fin m, ∫ y, W i y ^ 2 ∂νy) + (8 * B ^ 2) * ((m : ℝ) * t) / 3 ≤
      (31 / 25 : ℝ) * (m : ℝ) * B ^ 2 * (αp + Pq) ^ 2 / αp := by
    have : (8 * B ^ 2) * ((m : ℝ) * t) / 3 = (12 / 25 : ℝ) * ε * (m : ℝ) * B ^ 2 * (αp + Pq) := by
      dsimp [t]; ring
    have := mul_le_mul_of_nonneg_right (by linarith : (12 / 25 : ℝ) * ε ≤ 6 / 25)
      (by positivity : 0 ≤ (m : ℝ) * B ^ 2 * (αp + Pq))
    calc (∑ i : Fin m, ∫ y, W i y ^ 2 ∂νy) + (8 * B ^ 2) * ((m : ℝ) * t) / 3
        ≤ (m : ℝ) * B ^ 2 * (4 * Pq) + (6 / 25 : ℝ) * (m : ℝ) * B ^ 2 * (αp + Pq) := by
          linarith [hvar_sum]
      _ ≤ (m : ℝ) * B ^ 2 * ((αp + Pq) ^ 2 / αp) + (6 / 25 : ℝ) * (m : ℝ) * B ^ 2 *
          ((αp + Pq) ^ 2 / αp) := by gcongr
      _ = (31 / 25 : ℝ) * (m : ℝ) * B ^ 2 * (αp + Pq) ^ 2 / αp := by ring
  have hpos_v : 0 < (∑ i : Fin m, ∫ y, W i y ^ 2 ∂νy) + (8 * B ^ 2) * ((m : ℝ) * t) / 3 :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (by positivity)
  have heq_l : ((m : ℝ) * t) ^ 2 / (2 * ((31 / 25 : ℝ) * (m : ℝ) * B ^ 2 * (αp + Pq) ^ 2 / αp)) =
      (81 / 6200 : ℝ) * (ε ^ 2 * αp * (m : ℝ) / B ^ 2) := by
    dsimp only [t]; have hα_ne := hα.ne'; have h_ne : αp + Pq ≠ 0 := (by linarith : 0 < αp + Pq).ne'
    have hB_ne : B ≠ 0 := by positivity
    field_simp; ring
  have hrate := gyorfi_rate_le (αp := αp) (m := m) hB hα hε0 hε1
    (by norm_num : (1 / 214 : ℝ) ≤ 81 / 6200)
  change νy.real {y : Fin m → ℝ | (m : ℝ) * t ≤ ∑ i : Fin m, W i y} ≤ Real.exp
    (-((m : ℝ) * t) ^ 2 / (2 * ((∑ i : Fin m, ∫ y, W i y ^ 2 ∂νy) +
      8 * B ^ 2 * ((m : ℝ) * t) / 3))) at hbern
  have := neg_le_neg_iff.mpr (div_le_div_of_nonneg_left (sq_nonneg ((m : ℝ) * t))
    (mul_pos zero_lt_two hpos_v)
    (by gcongr : 2 * ((∑ i : Fin m, ∫ y, W i y ^ 2 ∂νy) + (8 * B ^ 2) * ((m : ℝ) * t) / 3) ≤
      2 * ((31 / 25 : ℝ) * (m : ℝ) * B ^ 2 * (αp + Pq) ^ 2 / αp)))
  refine (measureReal_mono hsub_sum (measure_ne_top νy _)).trans (hbern.trans (Real.exp_le_exp.mpr
    (by rw [show -((m : ℝ) * t) ^ 2 / (2 * ((∑ i : Fin m, ∫ y, W i y ^ 2 ∂νy) + 8 * B ^ 2 *
          ((m : ℝ) * t) / 3)) = -(((m : ℝ) * t) ^ 2 / (2 * ((∑ i : Fin m, ∫ y, W i y ^ 2 ∂νy) +
          8 * B ^ 2 * ((m : ℝ) * t) / 3))) by ring, show -ε ^ 2 * (1 - ε) * αp * (m : ℝ) /
          (214 * (1 + ε) * B ^ 4) = -(ε ^ 2 * (1 - ε) * αp * (m : ℝ) / (214 * (1 + ε) * B ^ 4))
          by ring]; linarith)))

private lemma gyorfi_bound_E2 {α : Type*} [MeasurableSpace α] (ρ : Measure (α × ℝ))
    [IsProbabilityMeasure ρ] {B αp βp ε : ℝ} (hB : 1 ≤ B) (hyB : ∀ᵐ p ∂ρ, |p.2| ≤ B)
    (hα : 0 < αp) (hβ : 0 < βp) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) {m K : ℕ} (hm : 1 ≤ m)
    {ℱ ℱ₀ : Set (α → ℝ)} (hsub : ℱ₀ ⊆ ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    (hfB : ∀ f ∈ ℱ, ∀ x, |f x| ≤ B) {g : ℕ → α → ℝ} (hg_eq : ℱ₀ = Set.range g)
    (hcov : ∀ x : Fin m → α, empiricalLpCoveringNumber 1 (βp * ε / (20 * B)) ℱ x ≤ (K : ℕ∞))
    {f_reg : α → ℝ} (hfreg_meas : Measurable f_reg) (hfreg_bdd : ∀ x, |f_reg x| ≤ B)
    (hfreg_ae : f_reg =ᵐ[ρ.fst] regressionFun ρ) :
    let ρm : Measure (Fin m → α × ℝ) := Measure.pi fun _ : Fin m ↦ ρ
    let hf : (α → ℝ) → α → ℝ := fun f x ↦ (f x - f_reg x) ^ 2
    let Bf : (α → ℝ) → (Fin m → α × ℝ) → ℝ := fun f z ↦ (2 / (m : ℝ)) *
      ∑ i : Fin m, (f (z i).1 - f_reg (z i).1) * ((z i).2 - f_reg (z i).1)
    ρm.real {z : Fin m → α × ℝ | (∀ i : Fin m, |(z i).2| ≤ B) ∧ ∃ f ∈ ℱ₀, (9 / 50 : ℝ) * ε *
        (αp + 2 * βp + empiricalExpectation (fun i ↦ (z i).1) (hf f)) < Bf f z} ≤
      (K : ℝ) * Real.exp (-ε ^ 2 * (1 - ε) * αp * (m : ℝ) / (214 * (1 + ε) * B ^ 4)) := by
  intro ρm hf Bf; have _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let _ : IsMarkovKernel (condPiKernel ρ.condKernel m) := isMarkovKernel_condPiKernel _ m
  let Pm : Measure (Fin m → α) := Measure.pi fun _ : Fin m ↦ ρ.fst
  let e := MeasurableEquiv.arrowProdEquivProdArrow α ℝ (Fin m)
  let E₂ : Set (Fin m → α × ℝ) := {z | (∀ i : Fin m, |(z i).2| ≤ B) ∧ ∃ f ∈ ℱ₀,
    (9 / 50 : ℝ) * ε * (αp + 2 * βp + empiricalExpectation (fun i ↦ (z i).1) (hf f)) < Bf f z}
  have hg_mem : ∀ k, g k ∈ ℱ := fun k ↦ hsub (hg_eq ▸ mem_range_self k)
  have hf_meas : ∀ f ∈ ℱ, Measurable (hf f) := fun f hfℱ ↦
    ((hmeas f hfℱ).sub hfreg_meas).pow_const 2
  have hE₂_meas : MeasurableSet E₂ := by
    rw [show E₂ = (⋂ i : Fin m, {z : Fin m → α × ℝ | |(z i).2| ≤ B}) ∩ ⋃ k : ℕ, {z |
        (9 / 50 : ℝ) * ε * (αp + 2 * βp + empiricalExpectation (fun i ↦ (z i).1) (hf (g k))) <
          Bf (g k) z} by ext z; simp only [E₂, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_iUnion]; exact and_congr_right fun _ ↦ ⟨fun ⟨f, hfmem, hlt⟩ ↦ by
        rw [hg_eq] at hfmem; obtain ⟨k, rfl⟩ := hfmem; exact ⟨k, hlt⟩, fun ⟨k, hlt⟩ ↦
        ⟨g k, hg_eq ▸ mem_range_self k, hlt⟩⟩]
    exact (MeasurableSet.iInter fun i ↦ measurableSet_le (continuous_abs.measurable.comp
      (measurable_snd.comp (measurable_pi_apply i))) measurable_const).inter
      (MeasurableSet.iUnion fun k ↦ measurableSet_lt (measurable_const.mul (measurable_const.add
        ((measurable_empiricalExpectation (hf_meas (g k) (hg_mem k))).comp (Measurable.of_eval
          fun i ↦ measurable_fst.comp (measurable_pi_apply i))))) (measurable_const.mul
        (Finset.measurable_sum Finset.univ fun i _ ↦ (((hmeas (g k) (hg_mem k)).comp
          (measurable_fst.comp (measurable_pi_apply i))).sub (hfreg_meas.comp (measurable_fst.comp
          (measurable_pi_apply i)))).mul ((measurable_snd.comp (measurable_pi_apply i)).sub
          (hfreg_meas.comp (measurable_fst.comp (measurable_pi_apply i)))))))
  have hy_int := Integrable.of_bound measurable_snd.aestronglyMeasurable B
    (hyB.mono fun p hp ↦ by simpa using hp)
  have hae_y := Measure.ae_ae_of_ae_compProd ((Measure.disintegrate ρ ρ.condKernel).symm ▸ hyB)
  have hae_Pm : ∀ᵐ x ∂Pm, ∀ i : Fin m, (∀ᵐ y ∂(ρ.condKernel (x i)), |y| ≤ B) ∧
      f_reg (x i) = regressionFun ρ (x i) ∧ Integrable (fun y : ℝ ↦ y) (ρ.condKernel (x i)) :=
    ae_all_iff.mpr fun i ↦ by
      have hi := (measurePreserving_eval (fun _ : Fin m ↦ ρ.fst) i).map_eq
      filter_upwards [ae_of_ae_map (measurable_pi_apply i).aemeasurable (hi.symm ▸ hae_y),
        ae_of_ae_map (measurable_pi_apply i).aemeasurable (hi.symm ▸ hfreg_ae),
        ae_of_ae_map (measurable_pi_apply i).aemeasurable (hi.symm ▸ hy_int.condKernel_ae)]
        with x h1 h2 h3 using ⟨h1, h2, h3⟩
  let D := -ε ^ 2 * (1 - ε) * αp * (m : ℝ) / (214 * (1 + ε) * B ^ 4)
  have hslice_bound : ∀ᵐ x ∂Pm, (condPiKernel ρ.condKernel m x).real
      {y : Fin m → ℝ | (fun i ↦ (x i, y i)) ∈ E₂} ≤ (K : ℝ) * Real.exp D := by
    filter_upwards [hae_Pm] with x hx; rw [condPiKernel_apply]
    let νy : Measure (Fin m → ℝ) := Measure.pi fun i : Fin m ↦ ρ.condKernel (x i)
    obtain ⟨C, hC_sub, hC_cov, hC_leK⟩ := exists_finset_empiricalLpCover hm x (hcov x)
    have hset_sub : {y : Fin m → ℝ | (fun i ↦ (x i, y i)) ∈ E₂} ⊆ ⋃ q ∈ C, {y : Fin m → ℝ |
        (9 / 50 : ℝ) * ε * (αp + empiricalExpectation x (hf q)) < Bf q (fun i ↦ (x i, y i))} := by
      intro y ⟨hy_bd, f, hfmem, hlt⟩; obtain ⟨q, hqC, hdist⟩ := hC_cov f (hsub hfmem)
      rw [lpDist_empiricalMeasureOfFintype 1 x (hmeas f (hsub hfmem))
        (hmeas q (hC_sub hqC))] at hdist
      simp only [Real.rpow_one, one_div, inv_one, Fintype.card_fin] at hdist
      have hm_nn : (0 : ℝ) ≤ (m : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg m)
      have hdiff_B :
          |Bf f (fun i ↦ (x i, y i)) - Bf q (fun i ↦ (x i, y i))| < (1 / 5 : ℝ) * βp * ε := by
        rw [show Bf f (fun i ↦ (x i, y i)) - Bf q (fun i ↦ (x i, y i)) = (m : ℝ)⁻¹ *
            ∑ i : Fin m, (2 * (y i - f_reg (x i))) * (f (x i) - q (x i)) by
          simp only [Bf, div_eq_mul_inv, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring, abs_mul, abs_of_nonneg hm_nn]
        have hsum_le : |∑ i : Fin m, (2 * (y i - f_reg (x i))) * (f (x i) - q (x i))| ≤
            4 * B * ∑ i : Fin m, |f (x i) - q (x i)| := (Finset.abs_sum_le_sum_abs _ _).trans <| by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ (abs_mul _ _).trans_le ?_
          have h2y : |2 * (y i - f_reg (x i))| ≤ 4 * B := by
            rw [abs_mul, abs_of_pos zero_lt_two]
            linarith [abs_sub (y i) (f_reg (x i)), hy_bd i, hfreg_bdd (x i)]
          exact mul_le_mul_of_nonneg_right h2y (abs_nonneg _)
        calc (m : ℝ)⁻¹ * |∑ i : Fin m, (2 * (y i - f_reg (x i))) * (f (x i) - q (x i))|
            ≤ 4 * B * ((m : ℝ)⁻¹ * ∑ i : Fin m, |f (x i) - q (x i)|) := by
              nlinarith [mul_le_mul_of_nonneg_left hsum_le hm_nn]
          _ < (1 / 5 : ℝ) * βp * ε :=
            (mul_lt_mul_of_pos_left hdist (by positivity)).trans_eq (by field_simp; ring)
      have he := abs_empExp_sqDiff_sub_lt (by linarith) (hfB f (hsub hfmem))
        (hfB q (hC_sub hqC)) hfreg_bdd x hdist
      rw [show 4 * B * (βp * ε / (20 * B)) = (1 / 5 : ℝ) * βp * ε by field_simp; ring] at he
      have h1 := (abs_sub_lt_iff.mp hdiff_B).1; have h2 := (abs_sub_lt_iff.mp he).2
      have h3 : (9 / 50 : ℝ) * ε * (αp + 2 * βp + (empiricalExpectation x (hf q) - (1 / 5 : ℝ) *
          βp * ε)) ≤ (9 / 50 : ℝ) * ε * (αp + 2 * βp + empiricalExpectation x (hf f)) := by
        gcongr; linarith
      exact Set.mem_iUnion₂.mpr ⟨q, hqC, by
        dsimp only [Set.mem_ofPred_eq]
        nlinarith [mul_pos (mul_pos (by linarith : 0 < 8 / 50 - (9 / 250 : ℝ) * ε) hβ) hε0]⟩
    exact ((measureReal_mono hset_sub (measure_ne_top νy _)).trans
      (measureReal_biUnion_finset_le C _)).trans ((Finset.sum_le_sum fun q hqC ↦
      gyorfi_E2_bernstein_single ρ hB hα hε0 hε1 hm hfreg_bdd (hfB q (hC_sub hqC)) x hx).trans
      (by rw [Finset.sum_const, nsmul_eq_mul]; gcongr))
  let bound := ENNReal.ofReal ((K : ℝ) * Real.exp D)
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_).trans_eq
    (ENNReal.toReal_ofReal (by positivity))
  have h_enn : (Measure.pi fun _ : Fin m ↦ ρ) E₂ ≤ bound := by
    rw [measure_pi_prod_eq_compProd_condPiKernel ρ m, Measure.map_apply e.symm.measurable hE₂_meas,
      Measure.compProd_apply (e.symm.measurable hE₂_meas)]
    have hmono : (fun x ↦ condPiKernel ρ.condKernel m x {y : Fin m → ℝ | (fun i ↦ (x i, y i)) ∈ E₂})
        ≤ᵐ[Pm] fun _ ↦ bound := hslice_bound.mono fun x hx ↦ by
      dsimp only; rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal hx
    exact (lintegral_mono_ae hmono).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
  exact h_enn

private lemma gyorfi_dense_reduction {α : Type*} [MeasurableSpace α] (ρ : Measure (α × ℝ))
    [IsProbabilityMeasure ρ] {B αp βp ε : ℝ} {ℱ ℱ₀ : Set (α → ℝ)} (hsub : ℱ₀ ⊆ ℱ)
    (hlim : ∀ f ∈ ℱ, ∃ u : ℕ → α → ℝ, (∀ k, u k ∈ ℱ₀) ∧ ∀ x, Tendsto (fun k ↦ u k x) atTop
      (𝓝 (f x))) (hmeas : ∀ f ∈ ℱ, Measurable f) (hfB : ∀ f ∈ ℱ, ∀ x, |f x| ≤ B)
    (hy2 : Integrable (fun p : α × ℝ ↦ p.2 ^ 2) ρ) {m : ℕ} (z : Fin m → α × ℝ) :
    (∃ f ∈ ℱ, ε * (αp + βp + (sqRisk ρ f - sqRisk ρ (regressionFun ρ))) < (sqRisk ρ f -
      sqRisk ρ (regressionFun ρ)) - (empiricalSqRisk z f - empiricalSqRisk z (regressionFun ρ))) →
    ∃ f ∈ ℱ₀, ε * (αp + βp + (sqRisk ρ f - sqRisk ρ (regressionFun ρ))) < (sqRisk ρ f -
      sqRisk ρ (regressionFun ρ)) - (empiricalSqRisk z f -
        empiricalSqRisk z (regressionFun ρ)) := by
  rintro ⟨f, hfℱ, hlt⟩; obtain ⟨u, hu, hlim_u⟩ := hlim f hfℱ
  have hsq : Tendsto (fun k ↦ sqRisk ρ (u k)) atTop (𝓝 (sqRisk ρ f)) := by
    simp_rw [sqRisk_def]; exact tendsto_integral_of_dominated_convergence
      (fun p : α × ℝ ↦ 2 * B ^ 2 + 2 * p.2 ^ 2) (fun k ↦ (((hmeas _ (hsub (hu k))).comp
        measurable_fst).sub measurable_snd).pow_const 2 |>.aestronglyMeasurable)
      ((integrable_const (2 * B ^ 2)).add (hy2.const_mul 2)) (fun k ↦ ae_of_all ρ fun p ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have : (u k p.1) ^ 2 ≤ B ^ 2 := (sq_abs _).symm.trans_le
          (pow_le_pow_left₀ (abs_nonneg _) (hfB _ (hsub (hu k)) p.1) 2)
        change (u k p.1 - p.2) ^ 2 ≤ 2 * B ^ 2 + 2 * p.2 ^ 2; nlinarith [sq_nonneg (u k p.1 + p.2)])
      (ae_of_all ρ fun p ↦ ((hlim_u p.1).sub tendsto_const_nhds).pow 2)
  have hemp : Tendsto (fun k ↦ empiricalSqRisk z (u k)) atTop (𝓝 (empiricalSqRisk z f)) := by
    simp_rw [empiricalSqRisk_def, empiricalExpectation_def]; exact tendsto_const_nhds.mul
      (tendsto_finsetSum Finset.univ fun i _ ↦ ((hlim_u (z i).1).sub tendsto_const_nhds).pow 2)
  obtain ⟨k, hk⟩ := ((tendsto_order.mp (((hsq.sub tendsto_const_nhds).sub
    (hemp.sub tendsto_const_nhds)).sub ((tendsto_const_nhds.add
      (hsq.sub (tendsto_const_nhds (x := sqRisk ρ (regressionFun ρ))))).const_mul ε))).1 0
    (sub_pos.mpr hlt)).exists
  exact ⟨u k, hu k, sub_pos.mp hk⟩

/-- **Györfi–Kohler–Krzyżak–Walk (2002) Theorem 11.4**: relative uniform concentration for
squared-loss excess risk of a uniformly bounded, measurable, pointwise-separable function class
under bounded target variable $|Y| \le B$ almost surely. -/
theorem measureReal_sqRisk_excess_gt_le_gyorfi
    {α : Type*} [MeasurableSpace α] (ρ : Measure (α × ℝ)) [IsProbabilityMeasure ρ]
    {B : ℝ} (hB : 1 ≤ B) (hyB : ∀ᵐ p ∂ρ, |p.2| ≤ B)
    {ℱ : Set (α → ℝ)} (hdense : HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    (hfB : ∀ f ∈ ℱ, ∀ x, |f x| ≤ B)
    {αp βp ε : ℝ} (hα : 0 < αp) (hβ : 0 < βp) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    {m K : ℕ} (hm : 1 ≤ m)
    (hcov : ∀ x : Fin m → α, empiricalLpCoveringNumber 1 (βp * ε / (20 * B)) ℱ x ≤ (K : ℕ∞)) :
    (Measure.pi fun _ : Fin m ↦ ρ).real
        {z : Fin m → α × ℝ | ∃ f ∈ ℱ, ε * (αp + βp + (sqRisk ρ f - sqRisk ρ (regressionFun ρ))) <
          (sqRisk ρ f - sqRisk ρ (regressionFun ρ)) - (empiricalSqRisk z f - empiricalSqRisk z
            (regressionFun ρ))} ≤
      14 * (K : ℝ) * Real.exp (-ε ^ 2 * (1 - ε) * αp * (m : ℝ) / (214 * (1 + ε) * B ^ 4)) := by
  let ρm : Measure (Fin m → α × ℝ) := Measure.pi fun _ : Fin m ↦ ρ
  have _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩; have ⟨a₀⟩ := nonempty_of_isProbabilityMeasure ρ.fst
  rcases ℱ.eq_empty_or_nonempty with rfl | hne
  · simp only [Set.mem_empty_iff_false, false_and, exists_const, Set.ofPred_false,
      measureReal_empty]; positivity
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast ((Order.one_le_iff_pos.mpr
    ((empiricalLpCoveringNumber_pos_iff 1 (βp * ε / (20 * B)) ℱ (fun _ : Fin m ↦ a₀)).mpr
      hne)).trans (hcov (fun _ ↦ a₀)))
  let D := -ε ^ 2 * (1 - ε) * αp * (m : ℝ) / (214 * (1 + ε) * B ^ 4)
  by_cases htriv : ε ^ 2 * (1 - ε) * αp * (m : ℝ) / (214 * (1 + ε) * B ^ 4) ≤ Real.log 14
  · have h1 : -Real.log 14 ≤ D := by rw [show D = -(ε ^ 2 * (1 - ε) * αp * (m : ℝ) /
        (214 * (1 + ε) * B ^ 4)) by dsimp [D]; ring]; linarith
    have hexp : 1 / 14 ≤ Real.exp D := (show (1 / 14 : ℝ) = Real.exp (-Real.log 14) by
      rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]).trans_le (Real.exp_le_exp.mpr h1)
    exact measureReal_le_one.trans (calc (1 : ℝ) = 14 * 1 * (1 / 14) := by norm_num
      _ ≤ 14 * (K : ℝ) * Real.exp D := by gcongr)
  have hlog14 : 2 < Real.log 14 := by
    have h1 := lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 2.8)
    have h2 : Real.exp 2 < 14 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, exp_natCast_mul]
      exact (pow_lt_pow_left₀ h1 (Real.exp_pos _).le two_ne_zero).trans (by norm_num)
    linarith [Real.log_exp 2, Real.log_lt_log (Real.exp_pos 2) h2]
  have h_big : 428 * B ^ 2 < ε ^ 2 * αp * (m : ℝ) := by
    have : B ^ 2 ≤ B ^ 4 := by have : 1 ≤ B ^ 2 := one_le_pow₀ hB; nlinarith
    have := (lt_div_iff₀ (by positivity : 0 < 214 * (1 + ε) * B ^ 4)).mp
      (hlog14.trans (not_le.mp htriv))
    nlinarith [mul_nonneg (sq_nonneg ε) (mul_nonneg hα.le (Nat.cast_nonneg m))]
  obtain ⟨ℱ₀, hℱ₀_sub, hℱ₀_cnt, hℱ₀_lim⟩ := (hasCountablePointwiseDense_def ℱ).mp hdense
  have hne₀ : ℱ₀.Nonempty := by
    obtain ⟨f₀, hf₀⟩ := hne; obtain ⟨u, hu, _⟩ := hℱ₀_lim f₀ hf₀; exact ⟨u 0, hu 0⟩
  obtain ⟨g, hg_eq⟩ := hℱ₀_cnt.exists_eq_range hne₀
  have hy2 : Integrable (fun p : α × ℝ ↦ p.2 ^ 2) ρ := by
    refine Integrable.of_bound (measurable_snd.pow_const 2).aestronglyMeasurable (B ^ 2) ?_
    filter_upwards [hyB] with p hp; rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hp 2
  let f_reg : α → ℝ := fun x ↦ Real.clipReal B (regressionFun ρ x)
  have hfreg_meas : Measurable f_reg :=
    (Real.measurable_clipReal B).comp (measurable_regressionFun ρ)
  have hfreg_bdd : ∀ x, |f_reg x| ≤ B := fun x ↦ Real.abs_clipReal_le (by linarith) _
  have hfreg_ae : f_reg =ᵐ[ρ.fst] regressionFun ρ := (ae_abs_regressionFun_le_of_ae_abs_le hyB
    (by linarith)).mono fun x hx ↦ Real.clipReal_eq_self_of_abs_le hx
  have hsq_diff_eq : ∀ f ∈ ℱ, sqRisk ρ f - sqRisk ρ (regressionFun ρ) =
      ∫ x, (f x - f_reg x) ^ 2 ∂ρ.fst := fun f hfℱ ↦ by
    rw [sqRisk_sub_regressionFun hy2 (memLp_of_bounded (ae_of_all ρ.fst fun x ↦
      abs_le.mp (hfB f hfℱ x)) (hmeas f hfℱ).aestronglyMeasurable 2)]
    exact integral_congr_ae (hfreg_ae.mono fun x hx ↦ by simp only [hx])
  let Ω_good : Set (Fin m → α × ℝ) :=
    {z | (∀ i : Fin m, |(z i).2| ≤ B) ∧ ∀ i : Fin m, f_reg (z i).1 = regressionFun ρ (z i).1}
  have hΩ_good : ∀ᵐ z ∂ρm, z ∈ Ω_good := by
    dsimp only [Ω_good, Set.mem_ofPred_eq]; rw [eventually_and]
    refine ⟨ae_all_iff.mpr fun i ↦ ae_of_ae_map (measurable_pi_apply i).aemeasurable
      ((measurePreserving_eval (fun _ : Fin m ↦ ρ) i).map_eq.symm ▸ hyB), ae_all_iff.mpr fun i ↦ ?_⟩
    have hmap : ρm.map (fun z : Fin m → α × ℝ ↦ (z i).1) = ρ.fst := by
      rw [← Function.comp_def Prod.fst (fun z : Fin m → α × ℝ ↦ z i),
        ← Measure.map_map measurable_fst (measurable_pi_apply i),
        (measurePreserving_eval (fun _ : Fin m ↦ ρ) i).map_eq]; rfl
    exact ae_of_ae_map (measurable_fst.comp (measurable_pi_apply i)).aemeasurable
      (hmap.symm ▸ hfreg_ae)
  let hf : (α → ℝ) → α → ℝ := fun f x ↦ (f x - f_reg x) ^ 2
  let Bf : (α → ℝ) → (Fin m → α × ℝ) → ℝ := fun f z ↦ (2 / (m : ℝ)) *
    ∑ i : Fin m, (f (z i).1 - f_reg (z i).1) * ((z i).2 - f_reg (z i).1)
  let E₁ : Set (Fin m → α) := {x | ∃ f ∈ ℱ₀, (2 / 5 : ℝ) * ε *
    (αp + (8 / 5 : ℝ) * βp + ∫ u, hf f u ∂ρ.fst + empiricalExpectation x (hf f)) <
      |∫ u, hf f u ∂ρ.fst - empiricalExpectation x (hf f)|}
  let E₂ : Set (Fin m → α × ℝ) := {z | (∀ i : Fin m, |(z i).2| ≤ B) ∧ ∃ f ∈ ℱ₀,
    (9 / 50 : ℝ) * ε * (αp + 2 * βp + empiricalExpectation (fun i ↦ (z i).1) (hf f)) < Bf f z}
  have hsplit_det : ∀ z ∈ Ω_good, (∃ f ∈ ℱ, ε * (αp + βp + (sqRisk ρ f - sqRisk ρ
      (regressionFun ρ))) < (sqRisk ρ f - sqRisk ρ (regressionFun ρ)) - (empiricalSqRisk z f -
      empiricalSqRisk z (regressionFun ρ))) → (fun i ↦ (z i).1) ∈ E₁ ∨ z ∈ E₂ := by
    intro z ⟨hz_y, hz_reg⟩ hex
    obtain ⟨f, hfmem, hlt⟩ := gyorfi_dense_reduction ρ hℱ₀_sub hℱ₀_lim hmeas hfB hy2 z hex
    by_contra! hnot; let P_X := ∫ u, hf f u ∂ρ.fst
    let P_m := empiricalExpectation (fun i ↦ (z i).1) (hf f)
    have h1a := hnot.1; simp only [E₁, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at h1a
    have h2a := hnot.2; simp only [E₂, Set.mem_ofPred_eq, not_and, not_exists, not_lt] at h2a
    have h1 := h1a f hfmem; have h2 := h2a hz_y f hfmem
    have hemp_reg : empiricalSqRisk z (regressionFun ρ) = empiricalSqRisk z f_reg := by
      simp only [empiricalSqRisk_def, empiricalExpectation_def]; congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hz_reg i]
    have hBf_eq : 2 * empiricalExpectation z (fun p ↦ (f p.1 - f_reg p.1) * (f_reg p.1 - p.2)) =
        -Bf f z := by
      simp only [Bf, empiricalExpectation_def, Fintype.card_fin, div_eq_mul_inv, Finset.mul_sum]
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have halg : (sqRisk ρ f - sqRisk ρ (regressionFun ρ)) -
        (empiricalSqRisk z f - empiricalSqRisk z (regressionFun ρ)) = (P_X - P_m) + Bf f z := by
      rw [hsq_diff_eq f (hℱ₀_sub hfmem), hemp_reg, empiricalSqRisk_sub_eq, hBf_eq]
      dsimp only [P_X, P_m, hf]; ring
    rw [halg, hsq_diff_eq f (hℱ₀_sub hfmem)] at hlt
    have : 0 ≤ P_X := integral_nonneg fun _ ↦ sq_nonneg _
    have : 0 ≤ P_m := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rcases le_or_gt P_m P_X with hle | hgt
    · have : P_X - P_m ≤ (2 / 5 : ℝ) * ε * (αp + (8 / 5 : ℝ) * βp + 2 * P_X) :=
        (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
      have : Bf f z ≤ (9 / 50 : ℝ) * ε * (αp + 2 * βp + P_X) :=
        h2.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      nlinarith
    · have := mul_le_mul_of_nonneg_left hgt.le (by linarith : 0 ≤ 1 - (9 / 50 : ℝ) * ε); nlinarith
  have hE1_map : ρm.real ((fun z i ↦ (z i).1) ⁻¹' E₁) =
      (Measure.pi fun _ : Fin m ↦ ρ.fst).real E₁ := by
    have hek : ∀ k, Measurable (fun x : Fin m → α ↦ empiricalExpectation x (hf (g k))) :=
      fun k ↦ measurable_empiricalExpectation (((hmeas (g k) (hℱ₀_sub (hg_eq ▸
        mem_range_self k))).sub hfreg_meas).pow_const 2)
    have hE1_meas : MeasurableSet E₁ := by
      rw [show E₁ = ⋃ k : ℕ, {x : Fin m → α | (2 / 5 : ℝ) * ε *
          (αp + (8 / 5 : ℝ) * βp + ∫ u, hf (g k) u ∂ρ.fst + empiricalExpectation x (hf (g k))) <
            |∫ u, hf (g k) u ∂ρ.fst - empiricalExpectation x (hf (g k))|} by
        ext x; simp only [E₁, Set.mem_ofPred_eq, Set.mem_iUnion]
        exact ⟨fun ⟨f, hfmem, hlt⟩ ↦ by
          rw [hg_eq] at hfmem; obtain ⟨k, rfl⟩ := hfmem; exact ⟨k, hlt⟩,
          fun ⟨k, hlt⟩ ↦ ⟨g k, hg_eq ▸ mem_range_self k, hlt⟩⟩]
      exact MeasurableSet.iUnion fun k ↦ measurableSet_lt (measurable_const.mul
        (measurable_const.add (hek k))) (continuous_abs.measurable.comp (measurable_const.sub
        (hek k)))
    exact congrArg ENNReal.toReal ((⟨Measurable.of_eval fun i ↦ measurable_fst.comp
      (measurable_pi_apply i), Measure.pi_map_pi (fun _ ↦ measurable_fst.aemeasurable)⟩ :
      MeasurePreserving (fun z : Fin m → α × ℝ ↦ fun i ↦ (z i).1) ρm _).measure_preimage
      hE1_meas.nullMeasurableSet)
  have hE1_bd := gyorfi_bound_E1 ρ hB hα hβ hε0 hε1 hm h_big hℱ₀_sub hmeas hfB hg_eq hcov
    hfreg_meas hfreg_bdd
  have hE2_bd := gyorfi_bound_E2 ρ hB hyB hα hβ hε0 hε1 hm hℱ₀_sub hmeas hfB hg_eq hcov
    hfreg_meas hfreg_bdd hfreg_ae
  calc ρm.real {z : Fin m → α × ℝ | ∃ f ∈ ℱ, ε * (αp + βp + (sqRisk ρ f - sqRisk ρ
          (regressionFun ρ))) < (sqRisk ρ f - sqRisk ρ (regressionFun ρ)) -
            (empiricalSqRisk z f - empiricalSqRisk z (regressionFun ρ))}
      ≤ ρm.real Ω_goodᶜ + (ρm.real ((fun z i ↦ (z i).1) ⁻¹' E₁) + ρm.real E₂) :=
        (measureReal_mono (fun z hz ↦ if hzg : z ∈ Ω_good then Or.inr (hsplit_det z hzg hz) else
          Or.inl hzg)).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl
          (measureReal_union_le _ _)))
    _ ≤ 14 * (K : ℝ) * Real.exp D := by
        rw [show ρm.real Ω_goodᶜ = 0 by rw [measureReal_eq_zero_iff]; exact ae_iff.mp hΩ_good,
          zero_add, hE1_map]
        linarith [add_le_add hE1_bd hE2_bd, mul_nonneg (Nat.cast_nonneg K) (Real.exp_nonneg D)]

/-- High-probability form of Györfi–Kohler–Krzyżak–Walk (2002) Theorem 11.4. -/
theorem measureReal_forall_sqRisk_excess_le_ge_gyorfi
    {α : Type*} [MeasurableSpace α] (ρ : Measure (α × ℝ)) [IsProbabilityMeasure ρ]
    {B : ℝ} (hB : 1 ≤ B) (hyB : ∀ᵐ p ∂ρ, |p.2| ≤ B) {ℱ : Set (α → ℝ)}
    (hdense : HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    (hfB : ∀ f ∈ ℱ, ∀ x, |f x| ≤ B) {αp βp ε : ℝ} (hα : 0 < αp) (hβ : 0 < βp) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1 / 2) {m K : ℕ} (hm : 1 ≤ m) (hcov : ∀ x : Fin m → α,
      empiricalLpCoveringNumber 1 (βp * ε / (20 * B)) ℱ x ≤ (K : ℕ∞)) :
    1 - 14 * (K : ℝ) * Real.exp (-ε ^ 2 * (1 - ε) * αp * (m : ℝ) / (214 * (1 + ε) * B ^ 4)) ≤
      (Measure.pi fun _ : Fin m ↦ ρ).real {z : Fin m → α × ℝ | ∀ f ∈ ℱ,
        (sqRisk ρ f - sqRisk ρ (regressionFun ρ)) - (empiricalSqRisk z f - empiricalSqRisk z
          (regressionFun ρ)) ≤ ε * (αp + βp + (sqRisk ρ f - sqRisk ρ (regressionFun ρ)))} := by
  let ρm : Measure (Fin m → α × ℝ) := Measure.pi fun _ : Fin m ↦ ρ
  let A : Set (Fin m → α × ℝ) := {z | ∀ f ∈ ℱ, (sqRisk ρ f - sqRisk ρ (regressionFun ρ)) -
    (empiricalSqRisk z f - empiricalSqRisk z (regressionFun ρ)) ≤ ε * (αp + βp + (sqRisk ρ f -
      sqRisk ρ (regressionFun ρ)))}
  let Bset : Set (Fin m → α × ℝ) := {z | ∃ f ∈ ℱ, ε * (αp + βp + (sqRisk ρ f - sqRisk ρ
    (regressionFun ρ))) < (sqRisk ρ f - sqRisk ρ (regressionFun ρ)) -
    (empiricalSqRisk z f - empiricalSqRisk z (regressionFun ρ))}
  have huniv : univ ⊆ A ∪ Bset := fun z _ ↦ by
    by_cases hz : z ∈ A; · exact Or.inl hz
    · simp only [A, Set.mem_ofPred_eq, not_forall, not_le] at hz
      exact Or.inr (by simpa [Bset] using hz)
  have h1 := measureReal_mono (μ := ρm) huniv; have h2 := measureReal_union_le (μ := ρm) A Bset
  rw [probReal_univ] at h1; have :=
    measureReal_sqRisk_excess_gt_le_gyorfi ρ hB hyB hdense hmeas hfB hα hβ hε0 hε1 hm hcov; linarith

end GyorfiConcentration

/-! ### 6. Non-Vacuity and Sharpness Witnesses on `ℝ` -/

section Witnesses

private lemma clipClass_one_constRealClass_eq :
    clipClass 1 constRealClass = (fun θ (_ : ℝ) ↦ θ) '' Set.Icc (-1 : ℝ) 1 := by
  ext f; simp only [mem_clipClass_iff, Set.mem_image, Set.mem_Icc]
  exact ⟨fun ⟨_, ⟨c, rfl⟩, h⟩ ↦ ⟨Real.clipReal 1 c, Real.clipReal_mem_Icc zero_le_one c, h⟩,
    fun ⟨θ, hθ, h⟩ ↦ ⟨fun _ ↦ θ, ⟨θ, rfl⟩, h ▸ funext fun _ ↦ Real.clipReal_eq_self hθ⟩⟩
private lemma hasCountablePointwiseDense_clipClass_one_const :
    HasCountablePointwiseDense (clipClass 1 constRealClass) :=
  clipClass_one_constRealClass_eq ▸ hasCountablePointwiseDense_image_of_continuous
    (Set.Icc (-1 : ℝ) 1) (fun θ (_ : ℝ) ↦ θ) fun _ ↦ continuous_id
private lemma measurable_of_mem_clipClass_one_const {f : ℝ → ℝ}
    (hf : f ∈ clipClass 1 constRealClass) : Measurable f := by
  obtain ⟨g, hg, rfl⟩ := mem_clipClass_iff.mp hf; obtain ⟨c, rfl⟩ := mem_constRealClass_iff.mp hg
  exact (Real.measurable_clipReal 1).comp measurable_const
private lemma empiricalLpCoveringNumber_clipClass_one_const_le {m n : ℕ} (hn : 1 ≤ n)
    {δ : ℝ} (hδ : (n : ℝ)⁻¹ < δ) (x : Fin m → ℝ) :
    empiricalLpCoveringNumber 1 δ (clipClass 1 constRealClass) x ≤ ((2 * n + 1 : ℕ) : ℕ∞) := by
  classical
  let C : Finset (ℝ → ℝ) := (Finset.range (2 * n + 1)).image fun (k : ℕ) ↦ fun (_ : ℝ) ↦
    (-1 : ℝ) + (k : ℝ) / (n : ℝ)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hC_sub : (C : Set (ℝ → ℝ)) ⊆ clipClass 1 constRealClass := fun g hg ↦ by
    rw [clipClass_one_constRealClass_eq]; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp
      (Finset.mem_coe.mp hg); have hk_le : (k : ℝ) ≤ 2 * (n : ℝ) := by
      exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact ⟨-1 + (k : ℝ) / (n : ℝ), ⟨by linarith [show 0 ≤ (k : ℝ) / (n : ℝ) by positivity],
      by linarith [(div_le_iff₀ hn_pos).mpr hk_le]⟩, rfl⟩
  have hC_cov : ∀ f ∈ clipClass 1 constRealClass, ∃ g ∈ C, lpDist 1 (if hm : 0 < m then
      let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) else 0) f g < δ := by
    intro f hf; rw [clipClass_one_constRealClass_eq] at hf; obtain ⟨θ, hθ, rfl⟩ := hf
    let k : ℕ := Nat.floor ((θ + 1) * (n : ℝ))
    have hmul_nn : 0 ≤ (θ + 1) * (n : ℝ) := mul_nonneg (by linarith [hθ.1]) (Nat.cast_nonneg n)
    have hmul_le : (θ + 1) * (n : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by push_cast; nlinarith [hθ.2]
    refine ⟨fun _ ↦ -1 + (k : ℝ) / (n : ℝ), Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.floor_le_of_le hmul_le)), rfl⟩, ?_⟩
    have hdiff : |θ - (-1 + (k : ℝ) / (n : ℝ))| < (n : ℝ)⁻¹ := by
      have hk1 := Nat.floor_le hmul_nn; have hk2 := Nat.lt_floor_add_one ((θ + 1) * (n : ℝ))
      rw [show θ - (-1 + (k : ℝ) / (n : ℝ)) = ((θ + 1) * (n : ℝ) - (k : ℝ)) / (n : ℝ) by
        field_simp; ring, abs_div, abs_of_pos hn_pos, div_lt_iff₀ hn_pos,
        inv_mul_cancel₀ hn_pos.ne', abs_of_nonneg (by linarith)]; linarith
    by_cases hm : 0 < m
    · let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩; simp only [hm, ↓reduceDIte]
      rw [lpDist_empiricalMeasureOfFintype 1 x measurable_const measurable_const]
      simp only [Real.rpow_one, one_div, inv_one, Fintype.card_fin]
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        inv_mul_cancel_left₀ (Nat.cast_pos.mpr hm).ne']; exact hdiff.trans hδ
    · simp only [hm, ↓reduceDIte, lpDist_measure_zero one_ne_zero]
      exact (inv_pos.mpr hn_pos).trans hδ
  rw [empiricalLpCoveringNumber_def]; exact (internalLpCoveringNumber_le_card hC_sub hC_cov).trans
    (Nat.cast_le.mpr (Finset.card_image_le.trans (by rw [Finset.card_range])))

/-- `[Nontrivial]` witness for `sqRisk_sub_regressionFun` on $\mathbb{R} \times \mathbb{R}$. -/
theorem exists_nontrivial_sqRisk_excess_witness : Nontrivial ℝ ∧
    let ρ : Measure (ℝ × ℝ) :=
      TauCeti.Probability.rademacherMeasure.prod TauCeti.Probability.rademacherMeasure
    IsProbabilityMeasure ρ ∧ sqRisk ρ (regressionFun ρ) = 1 ∧ sqRisk ρ (id : ℝ → ℝ) = 2 ∧
      sqRisk ρ (id : ℝ → ℝ) - sqRisk ρ (regressionFun ρ) = 1 ∧
      lpNorm 2 ρ.fst ((id : ℝ → ℝ) - regressionFun ρ) ^ 2 = 1 := by
  let rad := TauCeti.Probability.rademacherMeasure; let ρ : Measure (ℝ × ℝ) := rad.prod rad
  have hfst : ρ.fst = rad := Measure.fst_prod
  have hae_pm : ∀ᵐ x ∂ρ.fst, x = 1 ∨ x = -1 := hfst ▸
    TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure Measure.map_id
  have hreg_ae : regressionFun ρ =ᵐ[ρ.fst] (0 : ℝ → ℝ) := hae_pm.mono fun x hx ↦ by
    have hmass : ρ.fst {x} ≠ 0 := by
      rw [hfst, TauCeti.Probability.rademacherMeasure_singleton]
      rcases hx with rfl | rfl <;> norm_num
    have hker : ρ.condKernel x = rad := by
      ext s hs; rw [Measure.condKernel_apply_of_ne_zero hmass, hfst, show ρ ({x} ×ˢ s) =
        rad {x} * rad s from Measure.prod_prod _ _, ← mul_assoc,
        ENNReal.inv_mul_cancel (by rwa [← hfst]) (measure_ne_top _ _), one_mul]
    rw [regressionFun_def, hker, TauCeti.Probability.integral_id_rademacherMeasure]; rfl
  have hy2 := (TauCeti.Probability.integrable_rademacherMeasure (fun y : ℝ ↦ y ^ 2)).comp_snd rad
  have hsq_reg : sqRisk ρ (regressionFun ρ) = 1 := by
    rw [sqRisk_congr_fst_ae hreg_ae, sqRisk_def]; simp only [Pi.zero_apply, zero_sub, neg_sq]
    exact ((integral_map measurable_snd.aemeasurable (measurable_id.pow_const
      2).aestronglyMeasurable).symm.trans (by rw [measurePreserving_snd.map_eq])).trans (by
      simp only [id_eq]; rw [TauCeti.Probability.integral_pow_rademacherMeasure 2]; norm_num)
  have hid_lp : MemLp (id : ℝ → ℝ) 2 ρ.fst := MemLp.of_bound measurable_id.aestronglyMeasurable 1
    (hae_pm.mono fun x hx ↦ by rw [id_eq, Real.norm_eq_abs]; rcases hx with rfl | rfl <;> norm_num)
  have h_id_sub : ∫ x : ℝ, (id x - regressionFun ρ x) ^ 2 ∂ρ.fst = 1 := by
    rw [integral_congr_ae (hreg_ae.mono fun x hx ↦ show (id x - regressionFun ρ x) ^ 2 = x ^ 2
      from by dsimp at hx ⊢; simp [hx]), hfst, TauCeti.Probability.integral_pow_rademacherMeasure 2]
    norm_num
  have h_diff := sqRisk_sub_regressionFun hy2 hid_lp; rw [hsq_reg, h_id_sub] at h_diff
  have h_lp := sqRisk_sub_regressionFun_eq_lpNorm_sq hy2 hid_lp
  rw [hsq_reg, show sqRisk ρ id = 2 by linarith] at h_lp
  exact ⟨inferInstance, inferInstance, hsq_reg, by linarith, by linarith, by linarith⟩
private lemma mul_exp_neg_lt_one {C x : ℝ} (hC : 0 < C) (hx : C < x + 1) :
    C * Real.exp (-x) < 1 := by
  have := lt_of_lt_of_le hx (Real.add_one_le_exp x); rw [Real.exp_neg]
  exact (mul_lt_mul_of_pos_left (inv_strictAnti₀ hC (by linarith)) hC).trans_eq
    (mul_inv_cancel₀ hC.ne')
/-- `[Nontrivial]` Pollard $L^1$-covering witness on $\mathbb{R}$ (`clipClass 1 constRealClass`). -/
theorem exists_nontrivial_pollard_l1_covering_witness : Nontrivial ℝ ∧ let P : Measure ℝ :=
      TauCeti.Probability.rademacherMeasure; let ℱ : Set (ℝ → ℝ) := clipClass 1 constRealClass
    HasCountablePointwiseDense ℱ ∧
      8 * (35 : ℝ) * Real.exp (-(200000 : ℝ) * (1 / 2 : ℝ) ^ 2 / (128 * 1 ^ 2)) < 1 ∧
      (Measure.pi fun _ : Fin 200000 ↦ P).real {x : Fin 200000 → ℝ | (1 / 2 : ℝ) <
        empiricalSupDiscrepancy P ℱ x} ≤ 8 * (35 : ℝ) * Real.exp (-(200000 : ℝ) * (1 / 2 : ℝ) ^ 2 /
        (128 * 1 ^ 2)) := by
  let P := TauCeti.Probability.rademacherMeasure; let ℱ : Set (ℝ → ℝ) := clipClass 1 constRealClass
  have h35 : ((2 * 17 + 1 : ℕ) : ℕ∞) = 35 := by norm_num
  have hcov : ∀ x : Fin 200000 → ℝ, empiricalLpCoveringNumber 1 ((1 / 2 : ℝ) / 8) ℱ x ≤ 35 :=
    fun x ↦ by simpa only [h35] using
      empiricalLpCoveringNumber_clipClass_one_const_le (by decide : 1 ≤ 17) (by norm_num) x
  have hlt1 : 8 * (35 : ℝ) * Real.exp (-(200000 : ℝ) * (1 / 2 : ℝ) ^ 2 / (128 * 1 ^ 2)) < 1 := by
    rw [show -(200000 : ℝ) * (1 / 2 : ℝ) ^ 2 / (128 * 1 ^ 2) = -((200000 : ℝ) * (1 / 2 : ℝ) ^ 2 /
      (128 * 1 ^ 2)) by ring]; exact mul_exp_neg_lt_one (C := 8 * 35) (by norm_num) (by norm_num)
  exact ⟨inferInstance, hasCountablePointwiseDense_clipClass_one_const, hlt1,
    measureReal_empiricalSupDiscrepancy_gt_le_of_internalLpCoveringNumber P
      hasCountablePointwiseDense_clipClass_one_const (fun _ hf ↦
      measurable_of_mem_clipClass_one_const hf) zero_lt_one (fun _ hf x ↦
      abs_le_of_mem_clipClass zero_le_one hf x) (by norm_num) (by decide : 1 ≤ 200000) hcov⟩

/-- `[Nontrivial]` Györfi concentration witness on $\mathbb{R}^2$ (`clipClass 1 constRealClass`). -/
theorem exists_nontrivial_gyorfi_relative_concentration_witness : Nontrivial ℝ ∧
    let ρ : Measure (ℝ × ℝ) :=
      TauCeti.Probability.rademacherMeasure.prod TauCeti.Probability.rademacherMeasure
    let ℱ : Set (ℝ → ℝ) := clipClass 1 constRealClass
    let tail : ℝ := 14 * (83 : ℝ) * Real.exp
      (-(1 / 2 : ℝ) ^ 2 * (1 - 1 / 2) * 1 * (3000000 : ℝ) / (214 * (1 + 1 / 2) * 1 ^ 4))
    0 < 1 - tail ∧ 1 - tail ≤ (Measure.pi fun _ : Fin 3000000 ↦ ρ).real
        {z : Fin 3000000 → ℝ × ℝ | ∀ f ∈ ℱ, (sqRisk ρ f - sqRisk ρ (regressionFun ρ)) -
          (empiricalSqRisk z f - empiricalSqRisk z (regressionFun ρ)) ≤
          (1 / 2 : ℝ) * (1 + 1 + (sqRisk ρ f - sqRisk ρ (regressionFun ρ)))} := by
  let rad := TauCeti.Probability.rademacherMeasure; let ρ : Measure (ℝ × ℝ) := rad.prod rad
  have hyB : ∀ᵐ p ∂ρ, |p.2| ≤ (1 : ℝ) := by
    have hae2 : ∀ᵐ y ∂rad, |y| ≤ (1 : ℝ) :=
      (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure Measure.map_id).mono
        fun y hy ↦ by rcases hy with rfl | rfl <;> norm_num
    exact ae_of_ae_map measurable_snd.aemeasurable
      (by rw [(measurePreserving_snd (μ := rad) (ν := rad)).map_eq]; exact hae2)
  have h83 : ((2 * 41 + 1 : ℕ) : ℕ∞) = 83 := by norm_num
  have hcov : ∀ x : Fin 3000000 → ℝ, empiricalLpCoveringNumber 1 (1 * (1 / 2 : ℝ) / (20 * 1))
      (clipClass 1 constRealClass) x ≤ 83 := fun x ↦ by
    simpa only [h83] using empiricalLpCoveringNumber_clipClass_one_const_le (by decide : 1 ≤ 41)
      (by norm_num) x
  have hpos : 0 < 1 - 14 * (83 : ℝ) * Real.exp (-(1 / 2 : ℝ) ^ 2 * (1 - 1 / 2) * 1 *
      (3000000 : ℝ) / (214 * (1 + 1 / 2) * 1 ^ 4)) := by
    rw [show -(1 / 2 : ℝ) ^ 2 * (1 - 1 / 2) * 1 * (3000000 : ℝ) / (214 * (1 + 1 / 2) * 1 ^ 4) =
      -((1 / 2 : ℝ) ^ 2 * (1 - 1 / 2) * 1 * (3000000 : ℝ) / (214 * (1 + 1 / 2) * 1 ^ 4)) by ring]
    linarith [mul_exp_neg_lt_one (C := 14 * 83) (x := (1 / 2 : ℝ) ^ 2 * (1 - 1 / 2) * 1 *
      (3000000 : ℝ) / (214 * (1 + 1 / 2) * 1 ^ 4)) (by norm_num) (by norm_num)]
  exact ⟨inferInstance, hpos, measureReal_forall_sqRisk_excess_le_ge_gyorfi ρ le_rfl hyB
    hasCountablePointwiseDense_clipClass_one_const (fun _ hf ↦
    measurable_of_mem_clipClass_one_const hf) (fun _ hf x ↦
    abs_le_of_mem_clipClass zero_le_one hf x) zero_lt_one zero_lt_one (by norm_num) le_rfl
    (by decide : 1 ≤ 3000000) hcov⟩
end Witnesses
end ProbabilityTheory
