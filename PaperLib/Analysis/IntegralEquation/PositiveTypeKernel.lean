module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Positive-Type Volterra Convolution Kernels and Halanay's Criterion

Positive-type causal Volterra convolution kernels on finite horizons $[0, T]$ and on the positive
half-line $(0, \infty)$: integrability and continuity of causal Volterra convolutions, convex cone
closure under sums and nonnegative scaling, tent-kernel positivity, Halanay's $C^2$ sufficiency
criterion ($k \ge 0$, $k' \le 0$, $k'' \ge 0$ on $(0, \infty)$), Hilbert-space inner-product lifting
without finite-dimensionality hypotheses, standard exponential, exponential-sum, and fractional
exponentially-tempered power-law kernels with their exact Laplace transforms, and a negative
constant-kernel sharpness witness.

## Main declarations

- `MeasureTheory.IsPositiveTypeKernelOn`, `MeasureTheory.isPositiveTypeKernelOn_def`,
  `MeasureTheory.isPositiveTypeKernelOn_iff`, `MeasureTheory.IsPositiveTypeKernel`,
  `MeasureTheory.isPositiveTypeKernel_def`, `MeasureTheory.isPositiveTypeKernel_iff`:
  finite-horizon and half-line positive-type kernel predicates.
- `MeasureTheory.intervalIntegrable_kernel_sub_smul`,
  `MeasureTheory.continuousOn_integral_kernel_sub_smul`,
  `MeasureTheory.intervalIntegrable_mul_integral_kernel_sub_mul`:
  interval integrability and continuity of causal Volterra convolution for $L^1(0, T)$ kernels.
- `MeasureTheory.isPositiveTypeKernelOn_zero`, `MeasureTheory.IsPositiveTypeKernelOn.add`,
  `MeasureTheory.IsPositiveTypeKernelOn.smul`, `MeasureTheory.isPositiveTypeKernelOn_sum`,
  `MeasureTheory.isPositiveTypeKernel_zero`, `MeasureTheory.IsPositiveTypeKernel.add`,
  `MeasureTheory.IsPositiveTypeKernel.smul`, `MeasureTheory.isPositiveTypeKernel_sum`:
  convex cone closure.
- `MeasureTheory.isPositiveTypeKernelOn_tent`, `MeasureTheory.isPositiveTypeKernel_tent`,
  `MeasureTheory.isPositiveTypeKernelOn_of_halanay`,
  `MeasureTheory.isPositiveTypeKernelOn_of_contDiffOn_halanay`,
  `MeasureTheory.isPositiveTypeKernel_of_halanay`,
  `MeasureTheory.isPositiveTypeKernel_of_contDiffOn_halanay`:
  tent-kernel positivity and Halanay's $C^2$ sufficiency criterion.
- `MeasureTheory.intervalIntegrable_integral_kernel_sub_inner`,
  `MeasureTheory.IsPositiveTypeKernelOn.integral_inner_nonneg`,
  `MeasureTheory.IsPositiveTypeKernel.integral_inner_nonneg`:
  Hilbert-space inner-product lift for arbitrary real inner product spaces.
- `MeasureTheory.isPositiveTypeKernel_const`, `MeasureTheory.isPositiveTypeKernel_exp`,
  `MeasureTheory.isPositiveTypeKernel_expSum`, `MeasureTheory.isPositiveTypeKernel_rpow_exp`,
  `MeasureTheory.integral_Ioi_rpow_exp_mul_exp`,
  `MeasureTheory.not_isPositiveTypeKernelOn_neg_one`,
  `MeasureTheory.not_isPositiveTypeKernel_neg_one`:
  standard exponential, exponential-sum, and fractional kernels, Laplace evaluation, and negative
  sharpness witness.

## References

* Petr N. Vabishchevich, *Approximate solution of the Cauchy problem for a first-order
  integrodifferential equation with solution derivative memory*, arXiv:2111.05121 (2021) (source
  licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Set
open scoped ContDiff InnerProductSpace Interval Topology

namespace MeasureTheory

/-! ### 1. Positive-Type Predicates and Causal Convolution Regularity -/

section PredicatesAndRegularity

/-- A scalar kernel $k : \mathbb{R} \to \mathbb{R}$ is of *positive type on $[0, T]$* if $k$ is
integrable on $(0, T]$ and $\int_0^T \psi(t) \int_0^t k(t - s) \psi(s)\,ds\,dt \ge 0$ for every
continuous scalar test function $\psi$ on $[0, T]$. -/
@[expose] def IsPositiveTypeKernelOn (k : ℝ → ℝ) (T : ℝ) : Prop :=
  IntegrableOn k (Set.Ioc 0 T) ∧
    ∀ ψ : ℝ → ℝ, ContinuousOn ψ (Set.Icc 0 T) →
      0 ≤ ∫ t in (0 : ℝ)..T, ψ t * ∫ s in (0 : ℝ)..t, k (t - s) * ψ s

/-- Definitional unfolding of `MeasureTheory.IsPositiveTypeKernelOn`. -/
theorem isPositiveTypeKernelOn_def (k : ℝ → ℝ) (T : ℝ) :
    IsPositiveTypeKernelOn k T =
      (IntegrableOn k (Set.Ioc 0 T) ∧
        ∀ ψ : ℝ → ℝ, ContinuousOn ψ (Set.Icc 0 T) →
          0 ≤ ∫ t in (0 : ℝ)..T, ψ t * ∫ s in (0 : ℝ)..t, k (t - s) * ψ s) := rfl

/-- Characterization of `MeasureTheory.IsPositiveTypeKernelOn`. -/
theorem isPositiveTypeKernelOn_iff {k : ℝ → ℝ} {T : ℝ} :
    IsPositiveTypeKernelOn k T ↔
      IntegrableOn k (Set.Ioc 0 T) ∧
        ∀ ψ : ℝ → ℝ, ContinuousOn ψ (Set.Icc 0 T) →
          0 ≤ ∫ t in (0 : ℝ)..T, ψ t * ∫ s in (0 : ℝ)..t, k (t - s) * ψ s := Iff.rfl

/-- Local integrability extracted from `MeasureTheory.IsPositiveTypeKernelOn`. -/
theorem IsPositiveTypeKernelOn.integrableOn {k : ℝ → ℝ} {T : ℝ}
    (hk : IsPositiveTypeKernelOn k T) : IntegrableOn k (Set.Ioc 0 T) := hk.1

/-- Quadratic form nonnegativity extracted from `MeasureTheory.IsPositiveTypeKernelOn`. -/
theorem IsPositiveTypeKernelOn.integral_nonneg {k : ℝ → ℝ} {T : ℝ}
    (hk : IsPositiveTypeKernelOn k T) {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Set.Icc 0 T)) :
    0 ≤ ∫ t in (0 : ℝ)..T, ψ t * ∫ s in (0 : ℝ)..t, k (t - s) * ψ s := hk.2 ψ hψ

/-- A scalar kernel $k : \mathbb{R} \to \mathbb{R}$ is of *positive type* on the half-line if it
is of positive type on $[0, T]$ for every $T > 0$. -/
@[expose] def IsPositiveTypeKernel (k : ℝ → ℝ) : Prop :=
  ∀ T : ℝ, 0 < T → IsPositiveTypeKernelOn k T

/-- Definitional unfolding of `MeasureTheory.IsPositiveTypeKernel`. -/
theorem isPositiveTypeKernel_def (k : ℝ → ℝ) :
    IsPositiveTypeKernel k = (∀ T : ℝ, 0 < T → IsPositiveTypeKernelOn k T) := rfl

/-- Characterization of `MeasureTheory.IsPositiveTypeKernel`. -/
theorem isPositiveTypeKernel_iff {k : ℝ → ℝ} :
    IsPositiveTypeKernel k ↔ ∀ T : ℝ, 0 < T → IsPositiveTypeKernelOn k T := Iff.rfl

/-- Finite-horizon specialization of `MeasureTheory.IsPositiveTypeKernel`. -/
theorem IsPositiveTypeKernel.isPositiveTypeKernelOn {k : ℝ → ℝ}
    (hk : IsPositiveTypeKernel k) {T : ℝ} (hT : 0 < T) : IsPositiveTypeKernelOn k T := hk T hT

private lemma integrableOn_Ioc_to_interval {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntegrableOn f (Set.Ioc a b)) : IntervalIntegrable f volume a b :=
  intervalIntegrable_iff.mpr ((Set.uIoc_of_le hab).symm ▸ hf)

private lemma intervalIntegrable_kernel_sub_of_Ioc {k : ℝ → ℝ} {T t : ℝ}
    (hk : IntegrableOn k (Set.Ioc 0 T)) (ht : t ∈ Set.Icc 0 T) :
    IntervalIntegrable (fun s ↦ k (t - s)) volume 0 t := by
  have hk_int := integrableOn_Ioc_to_interval ht.1 (hk.mono_set (Set.Ioc_subset_Ioc_right ht.2))
  simpa only [sub_zero, sub_self] using (hk_int.comp_sub_left t).symm

private def projExtend {E : Type*} (a b : ℝ) (hab : a ≤ b) (f : ℝ → E) (t : ℝ) : E :=
  f (Set.projIcc a b hab t)

private lemma continuous_projExtend {E : Type*} [TopologicalSpace E] {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → E} (hf : ContinuousOn f (Set.Icc a b)) : Continuous (projExtend a b hab f) :=
  hf.comp_continuous (continuous_subtypeVal.comp continuous_projIcc)
    fun t ↦ (Set.projIcc a b hab t).property

private lemma projExtend_of_mem {E : Type*} {a b : ℝ} (hab : a ≤ b) (f : ℝ → E) {t : ℝ}
    (ht : t ∈ Set.Icc a b) : projExtend a b hab f t = f t := by
  simp [projExtend, Set.projIcc_of_mem hab ht]

private lemma exists_bound_projExtend {E : Type*} [NormedAddCommGroup E] {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → E} (hf : ContinuousOn f (Set.Icc a b)) :
    ∃ M ≥ 0, ∀ t : ℝ, ‖projExtend a b hab f t‖ ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact ⟨M, (norm_nonneg _).trans (hM a ⟨le_rfl, hab⟩),
    fun t ↦ hM (Set.projIcc a b hab t) (Set.projIcc a b hab t).property⟩

private lemma continuousOn_intervalIntegral_Icc_param {a b c d : ℝ} (hcd : c ≤ d)
    {G : ℝ → ℝ → ℝ} (hG : ContinuousOn G.uncurry (Set.Icc a b ×ˢ Set.Icc c d)) :
    ContinuousOn (fun x ↦ ∫ y in c..d, G x y) (Set.Icc a b) := by
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hG
  intro x₀ hx₀
  refine intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ ↦ B) ?_ ?_
    intervalIntegrable_const ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact ((hG.comp (continuousOn_const.prodMk continuousOn_id)
      fun y hy ↦ ⟨hx, hy⟩).intervalIntegrable_of_Icc hcd).def'.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with x hx
    filter_upwards with y hy
    rw [Set.uIoc_of_le hcd] at hy; exact hB (x, y) ⟨hx, Set.Ioc_subset_Icc_self hy⟩
  · filter_upwards with y hy
    rw [Set.uIoc_of_le hcd] at hy
    exact (hG.comp (continuousOn_id.prodMk continuousOn_const)
      fun x hx ↦ ⟨hx, Set.Ioc_subset_Icc_self hy⟩).continuousWithinAt hx₀

private lemma intervalIntegrable_kernel_sub_smul_prod {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k : ℝ → ℝ} {T : ℝ} (hk : IntegrableOn k (Set.Ioc 0 T))
    {F : ℝ → ℝ → E} (hF : ContinuousOn F.uncurry (Set.Icc 0 T ×ˢ Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    IntervalIntegrable (fun s ↦ k (t - s) • F t s) volume 0 t := by
  have hF_t : ContinuousOn (F t) [[(0 : ℝ), t]] := by
    rw [Set.uIcc_of_le ht.1]
    exact hF.comp (continuousOn_const.prodMk continuousOn_id)
      fun s hs ↦ ⟨ht, ⟨hs.1, hs.2.trans ht.2⟩⟩
  exact (intervalIntegrable_kernel_sub_of_Ioc hk ht).smul_continuousOn hF_t

private lemma continuousOn_integral_kernel_sub_smul_prod {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k : ℝ → ℝ} {T : ℝ} (hk : IntegrableOn k (Set.Ioc 0 T))
    {F : ℝ → ℝ → E} (hF : ContinuousOn F.uncurry (Set.Icc 0 T ×ˢ Set.Icc 0 T)) :
    ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, k (t - s) • F t s) (Set.Icc 0 T) := by
  rcases le_or_gt 0 T with hT | hT
  · let proj := Set.projIcc 0 T hT
    let Fext : ℝ × ℝ → E := fun p ↦ F.uncurry (proj p.1, proj p.2)
    have hproj_cont : Continuous (fun p : ℝ × ℝ ↦ ((proj p.1 : ℝ), (proj p.2 : ℝ))) :=
      (continuous_subtypeVal.comp continuous_projIcc).prodMap
        (continuous_subtypeVal.comp continuous_projIcc)
    have hFext_cont : Continuous Fext :=
      hF.comp_continuous hproj_cont fun p ↦ ⟨(proj p.1).property, (proj p.2).property⟩
    obtain ⟨M, hM_bound⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF
    have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM_bound (0, 0) ⟨⟨le_rfl, hT⟩, ⟨le_rfl, hT⟩⟩)
    let μ : Measure ℝ := volume.restrict (Set.Ioc 0 T)
    let G : ℝ → ℝ → E := fun t u ↦ (Set.Ioc 0 t).indicator (fun u ↦ k u • Fext (t, t - u)) u
    have hcont : Continuous (fun t ↦ ∫ u, G t u ∂μ) := by
      rw [continuous_iff_continuousAt]
      intro t₀
      refine continuousAt_of_dominated ?_ ?_ (hk.norm.mul_const M) ?_
      · refine Eventually.of_forall fun t ↦ AEStronglyMeasurable.indicator ?_ measurableSet_Ioc
        exact hk.aestronglyMeasurable.smul
          (hFext_cont.comp (continuous_const.prodMk
            (continuous_const.sub continuous_id))).aestronglyMeasurable
      · refine Eventually.of_forall fun t ↦ ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u _
        by_cases hut : u ∈ Set.Ioc 0 t
        · simp only [G, Set.indicator_of_mem hut, norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left
            (hM_bound (proj t, proj (t - u)) ⟨(proj t).property, (proj (t -
              u)).property⟩) (abs_nonneg _)
        · simp only [G, Set.indicator_of_notMem hut, norm_zero]
          exact mul_nonneg (norm_nonneg _) hM_nn
      · have hne : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ t₀ := by rw [ae_iff]; simp
        filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with u hu hne'
        rcases lt_or_gt_of_ne hne' with hlt_u | hgt_u
        · refine ((by fun_prop : Continuous fun t : ℝ ↦
              k u • Fext (t, t - u)).continuousAt).congr ?_
          filter_upwards [Ioi_mem_nhds hlt_u] with t ht
          dsimp only [G]; rw [Set.indicator_of_mem (s := Set.Ioc 0 t) ⟨hu.1, (mem_Ioi.mp ht).le⟩]
        · refine (continuousAt_const (y := (0 : E))).congr ?_
          filter_upwards [Iio_mem_nhds hgt_u] with t ht
          dsimp only [G]
          rw [Set.indicator_of_notMem (s := Set.Ioc 0 t) fun h ↦ not_lt_of_ge h.2 (mem_Iio.mp ht)]
    refine hcont.continuousOn.congr fun t ht ↦ ?_
    dsimp only [G]
    rw [integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict_of_subset (Set.Ioc_subset_Ioc_right ht.2),
      ← intervalIntegral.integral_of_le ht.1]
    have hcomp := intervalIntegral.integral_comp_sub_left (fun u ↦ k u • Fext (t, t - u)) t
      (a := (0 : ℝ)) (b := t)
    simp only [sub_self, sub_zero] at hcomp; rw [← hcomp]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht.1] at hs
    simp [Fext, proj, Set.projIcc_of_mem hT ht, Set.projIcc_of_mem hT ⟨hs.1, hs.2.trans ht.2⟩]
  · rw [Set.Icc_eq_empty (not_le.mpr hT)]; exact continuousOn_empty _

private lemma continuousOn_snd_prod {E : Type*} [TopologicalSpace E] {T : ℝ} {f : ℝ → E}
    (hf : ContinuousOn f (Set.Icc 0 T)) :
    ContinuousOn (Function.uncurry fun _ s ↦ f s) (Set.Icc 0 T ×ˢ Set.Icc 0 T) :=
  hf.comp continuous_snd.continuousOn fun _ hp ↦ (Set.mem_prod.mp hp).2

/-- For an $L^1(0, T)$ kernel $k$ and a function $\Psi : \mathbb{R} \to E$ continuous on $[0, T]$,
the Volterra convolution integrand $s \mapsto k(t - s) \bullet \Psi(s)$ is interval integrable on
$0..t$ for every $t \in [0, T]$. -/
theorem intervalIntegrable_kernel_sub_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℝ → ℝ} {T : ℝ} (hk : IntegrableOn k (Set.Ioc 0 T)) {Ψ : ℝ → E}
    (hΨ : ContinuousOn Ψ (Set.Icc 0 T)) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    IntervalIntegrable (fun s ↦ k (t - s) • Ψ s) volume 0 t :=
  intervalIntegrable_kernel_sub_smul_prod hk (continuousOn_snd_prod hΨ) ht

/-- For an $L^1(0, T)$ kernel $k$ and a function $\Psi : \mathbb{R} \to E$ continuous on $[0, T]$,
the causal Volterra convolution $t \mapsto \int_0^t k(t - s) \bullet \Psi(s)\,ds$ is continuous on
$[0, T]$. -/
theorem continuousOn_integral_kernel_sub_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℝ → ℝ} {T : ℝ} (hk : IntegrableOn k (Set.Ioc 0 T)) {Ψ : ℝ → E}
    (hΨ : ContinuousOn Ψ (Set.Icc 0 T)) :
    ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, k (t - s) • Ψ s) (Set.Icc 0 T) :=
  continuousOn_integral_kernel_sub_smul_prod hk (continuousOn_snd_prod hΨ)

/-- For $T \ge 0$, an $L^1(0, T)$ kernel $k$, and $\psi : \mathbb{R} \to \mathbb{R}$ continuous on
$[0, T]$, the paired integrand $t \mapsto \psi(t) \int_0^t k(t - s) \psi(s)\,ds$ is interval
integrable on $0..T$. -/
theorem intervalIntegrable_mul_integral_kernel_sub_mul {k : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hk : IntegrableOn k (Set.Ioc 0 T)) {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Set.Icc 0 T)) :
    IntervalIntegrable (fun t ↦ ψ t * ∫ s in (0 : ℝ)..t, k (t - s) * ψ s) volume 0 T := by
  have hconv : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, k (t - s) * ψ s) (Set.Icc 0 T) := by
    simpa only [smul_eq_mul] using continuousOn_integral_kernel_sub_smul hk hψ
  exact (hψ.mul hconv).intervalIntegrable_of_Icc hT

end PredicatesAndRegularity

/-! ### 2. Convex Cone Closure -/

section ConeClosure

/-- The zero kernel is of positive type on every horizon $T \in \mathbb{R}$. -/
theorem isPositiveTypeKernelOn_zero (T : ℝ) : IsPositiveTypeKernelOn (0 : ℝ → ℝ) T :=
  ⟨integrableOn_zero, fun _ _ ↦ by simp⟩

/-- Sums of positive-type kernels on $[0, T]$ ($T \ge 0$) remain of positive type on $[0, T]$. -/
theorem IsPositiveTypeKernelOn.add {k₁ k₂ : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hk₁ : IsPositiveTypeKernelOn k₁ T) (hk₂ : IsPositiveTypeKernelOn k₂ T) :
    IsPositiveTypeKernelOn (k₁ + k₂) T := by
  refine ⟨hk₁.integrableOn.add hk₂.integrableOn, fun ψ hψ ↦ ?_⟩
  have h_in : ∀ t ∈ Set.Icc 0 T,
      ∫ s in (0 : ℝ)..t, (k₁ + k₂) (t - s) * ψ s =
        (∫ s in (0 : ℝ)..t, k₁ (t - s) * ψ s) + ∫ s in (0 : ℝ)..t, k₂ (t - s) * ψ s := by
    intro t ht
    have hi₁ := intervalIntegrable_kernel_sub_smul hk₁.integrableOn hψ ht
    have hi₂ := intervalIntegrable_kernel_sub_smul hk₂.integrableOn hψ ht
    simp only [smul_eq_mul] at hi₁ hi₂; simp only [Pi.add_apply, add_mul]
    exact intervalIntegral.integral_add hi₁ hi₂
  have h_out :
      ∫ t in (0 : ℝ)..T, ψ t * ∫ s in (0 : ℝ)..t, (k₁ + k₂) (t - s) * ψ s =
        (∫ t in (0 : ℝ)..T, ψ t * ∫ s in (0 : ℝ)..t, k₁ (t - s) * ψ s) +
          ∫ t in (0 : ℝ)..T, ψ t * ∫ s in (0 : ℝ)..t, k₂ (t - s) * ψ s := by
    have hcongr :
        ∫ t in (0 : ℝ)..T, ψ t * ∫ s in (0 : ℝ)..t, (k₁ + k₂) (t - s) * ψ s =
          ∫ t in (0 : ℝ)..T,
            (ψ t * ∫ s in (0 : ℝ)..t, k₁ (t - s) * ψ s) +
              ψ t * ∫ s in (0 : ℝ)..t, k₂ (t - s) * ψ s :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le hT] at ht; rw [h_in t ht, mul_add]
    rw [hcongr]
    exact intervalIntegral.integral_add
      (intervalIntegrable_mul_integral_kernel_sub_mul hT hk₁.integrableOn hψ)
      (intervalIntegrable_mul_integral_kernel_sub_mul hT hk₂.integrableOn hψ)
  rw [h_out]
  exact add_nonneg (hk₁.integral_nonneg hψ) (hk₂.integral_nonneg hψ)

/-- Nonnegative scalar multiples of positive-type kernels on $[0, T]$ remain of positive type on
$[0, T]$. -/
theorem IsPositiveTypeKernelOn.smul {c : ℝ} (hc : 0 ≤ c) {k : ℝ → ℝ} {T : ℝ}
    (hk : IsPositiveTypeKernelOn k T) : IsPositiveTypeKernelOn (c • k) T := by
  refine ⟨hk.integrableOn.smul c, fun ψ hψ ↦ ?_⟩
  simp_rw [Pi.smul_apply, smul_eq_mul, mul_assoc, intervalIntegral.integral_const_mul,
    mul_left_comm (ψ _), intervalIntegral.integral_const_mul]
  exact mul_nonneg hc (hk.integral_nonneg hψ)

/-- Finite sums of positive-type kernels on $[0, T]$ ($T \ge 0$) remain of positive type on
$[0, T]$. -/
theorem isPositiveTypeKernelOn_sum {ι : Type*} (s : Finset ι) {k : ι → ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hk : ∀ i ∈ s, IsPositiveTypeKernelOn (k i) T) :
    IsPositiveTypeKernelOn (∑ i ∈ s, k i) T := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPositiveTypeKernelOn_zero T
  | @insert i s his ih =>
    rw [Finset.sum_insert his]
    exact (hk i (Finset.mem_insert_self i s)).add hT
      (ih fun j hj ↦ hk j (Finset.mem_insert_of_mem hj))

/-- The zero kernel is of positive type on $(0, \infty)$. -/
theorem isPositiveTypeKernel_zero : IsPositiveTypeKernel (0 : ℝ → ℝ) :=
  fun T _ ↦ isPositiveTypeKernelOn_zero T

/-- Sums of half-line positive-type kernels remain of positive type. -/
theorem IsPositiveTypeKernel.add {k₁ k₂ : ℝ → ℝ}
    (hk₁ : IsPositiveTypeKernel k₁) (hk₂ : IsPositiveTypeKernel k₂) :
    IsPositiveTypeKernel (k₁ + k₂) :=
  fun T hT ↦ (hk₁ T hT).add hT.le (hk₂ T hT)

/-- Nonnegative scalar multiples of half-line positive-type kernels remain of positive type. -/
theorem IsPositiveTypeKernel.smul {c : ℝ} (hc : 0 ≤ c) {k : ℝ → ℝ}
    (hk : IsPositiveTypeKernel k) : IsPositiveTypeKernel (c • k) :=
  fun T hT ↦ (hk T hT).smul hc

/-- Finite sums of half-line positive-type kernels remain of positive type. -/
theorem isPositiveTypeKernel_sum {ι : Type*} (s : Finset ι) {k : ι → ℝ → ℝ}
    (hk : ∀ i ∈ s, IsPositiveTypeKernel (k i)) : IsPositiveTypeKernel (∑ i ∈ s, k i) :=
  fun T hT ↦ isPositiveTypeKernelOn_sum s hT.le fun i hi ↦ hk i hi T hT

end ConeClosure

/-! ### 3. Tent Kernel Positivity and Halanay's Sufficiency Criterion -/

section TentAndHalanay

private lemma isPositiveTypeKernelOn_const_one {T : ℝ} (hT : 0 ≤ T) :
    IsPositiveTypeKernelOn (fun _ ↦ (1 : ℝ)) T := by
  refine ⟨integrableOn_const (hs := measure_Ioc_lt_top.ne), fun ψ hψ ↦ ?_⟩
  let ψext := projExtend 0 T hT ψ
  have hψext_cont : Continuous ψext := continuous_projExtend hT hψ
  let P : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, ψext s
  have hP_deriv : ∀ t : ℝ, HasDerivAt P (ψext t) t :=
    fun t ↦ intervalIntegral.integral_hasDerivAt_right (hψext_cont.intervalIntegrable 0 t)
      (hψext_cont.stronglyMeasurableAtFilter _ _) hψext_cont.continuousAt
  have hsq_deriv : ∀ t ∈ Set.uIcc 0 T,
      HasDerivAt (fun x ↦ (P x) ^ 2 / 2) (ψext t * P t) t := fun t _ ↦ by
    convert ((hP_deriv t).pow 2).div_const 2 using 1; ring
  have h_eq : ∫ t in (0 : ℝ)..T, ψ t * ∫ s in (0 : ℝ)..t, (1 : ℝ) * ψ s =
      ∫ t in (0 : ℝ)..T, ψext t * P t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hT] at ht; dsimp only [ψext]; rw [projExtend_of_mem hT ψ ht]
    congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht.1] at hs
    rw [one_mul]; dsimp only [ψext]; rw [projExtend_of_mem hT ψ ⟨hs.1, hs.2.trans ht.2⟩]
  have h_int : IntervalIntegrable (fun t ↦ ψext t * P t) volume 0 T :=
    (hψext_cont.mul (continuous_iff_continuousAt.mpr fun t ↦
      (hP_deriv t).continuousAt)).intervalIntegrable 0 T
  rw [h_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt hsq_deriv h_int,
    show P 0 = 0 from intervalIntegral.integral_same]
  norm_num; positivity

private lemma tent_eq_integral_indicator_mul {a : ℝ} (t s : ℝ) :
    max (a - |t - s|) 0 =
      ∫ u : ℝ, (Set.Icc t (t + a)).indicator (fun _ ↦ (1 : ℝ)) u *
        (Set.Icc s (s + a)).indicator (fun _ ↦ (1 : ℝ)) u := by
  have h_ind : (fun u : ℝ ↦ (Set.Icc t (t + a)).indicator (fun _ ↦ (1 : ℝ)) u *
        (Set.Icc s (s + a)).indicator (fun _ ↦ (1 : ℝ)) u) =
      (Set.Icc (max t s) (min (t + a) (s + a))).indicator (fun _ ↦ (1 : ℝ)) := by
    ext u; by_cases ht : u ∈ Set.Icc t (t + a) <;> by_cases hs : u ∈ Set.Icc s (s + a) <;>
      simp [Set.indicator_apply, ht, hs] <;> grind
  rw [h_ind, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
    Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal', min_add_add_right]
  rcases le_total t s with hts | hst
  · rw [min_eq_left hts, max_eq_right hts, abs_of_nonpos (sub_nonpos.mpr hts)]; ring_nf
  · rw [min_eq_right hst, max_eq_left hst, abs_of_nonneg (sub_nonneg.mpr hst)]; ring_nf

private lemma prod_symm_split_Icc {T : ℝ} (hT : 0 ≤ T) {G : ℝ → ℝ → ℝ}
    (hG : ContinuousOn G.uncurry (Set.Icc 0 T ×ˢ Set.Icc 0 T))
    (hG_symm : ∀ t s, G t s = G s t) :
    ∫ p : ℝ × ℝ, G p.1 p.2 ∂((volume.restrict (Set.Icc 0 T)).prod
        (volume.restrict (Set.Icc 0 T))) =
      2 * ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, G t s := by
  let μ : Measure ℝ := volume.restrict (Set.Icc 0 T)
  have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hG_int : Integrable (fun p : ℝ × ℝ ↦ G p.1 p.2) (μ.prod μ) := by
    rw [Measure.prod_restrict]; exact hG.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  let L : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
  let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < p.2}
  have hL : MeasurableSet L := measurableSet_le measurable_snd measurable_fst
  have hU : MeasurableSet U := measurableSet_lt measurable_fst measurable_snd
  have huniv : L ∪ U = Set.univ := by
    ext p; simp only [Set.mem_union, Set.mem_univ, iff_true, L, U, Set.mem_ofPred_eq]
    exact le_or_gt p.2 p.1
  have hsplit : ∫ p : ℝ × ℝ, G p.1 p.2 ∂(μ.prod μ) =
      (∫ p in L, G p.1 p.2 ∂(μ.prod μ)) + ∫ p in U, G p.1 p.2 ∂(μ.prod μ) := by
    rw [← setIntegral_univ (μ := μ.prod μ), ← huniv]
    exact setIntegral_union (Set.disjoint_left.mpr fun p (hpL : p.2 ≤ p.1) (hpU : p.1 < p.2) ↦
      not_lt_of_ge hpL hpU) hU (hG_int.integrableOn.mono_set (Set.subset_univ _))
      (hG_int.integrableOn.mono_set (Set.subset_univ _))
  have hL_eq : ∫ p in L, G p.1 p.2 ∂(μ.prod μ) =
      ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, G t s := by
    rw [← integral_indicator hL, integral_prod _ (hG_int.indicator hL),
      intervalIntegral.integral_of_le hT, Measure.restrict_congr_set Ioc_ae_eq_Icc]
    dsimp only [μ]; refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
    change ∫ s in Set.Icc 0 T, L.indicator (fun p : ℝ × ℝ ↦ G p.1 p.2) (t, s) =
      ∫ s in (0 : ℝ)..t, G t s
    symm
    rw [intervalIntegral.integral_of_le ht.1, Measure.restrict_congr_set Ioc_ae_eq_Icc,
      ← Measure.restrict_restrict_of_subset (Set.Icc_subset_Icc_right ht.2),
      ← integral_indicator measurableSet_Icc]
    exact setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
      by_cases hst : s ≤ t <;> simp [L, Set.mem_ofPred_eq, hst, hs.1]
  have hU_eq : ∫ p in U, G p.1 p.2 ∂(μ.prod μ) = ∫ p in L, G p.1 p.2 ∂(μ.prod μ) := by
    rw [← integral_indicator hU, ← integral_indicator hL, ← integral_prod_swap]
    refine integral_congr_ae ?_
    have hdiag_set : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
      (isClosed_eq continuous_fst continuous_snd).measurableSet
    have hdiag : ∀ᵐ p ∂(μ.prod μ), p.1 ≠ p.2 := by
      rw [ae_iff]; simp only [not_not, Measure.prod_apply hdiag_set]
      rw [lintegral_eq_zero_iff (measurable_measure_prodMk_left hdiag_set)]
      refine Eventually.of_forall fun x ↦ ?_
      have hsub : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by ext y; simp [eq_comm]
      dsimp only; rw [hsub, Measure.restrict_apply (measurableSet_singleton x)]
      exact measure_mono_null Set.inter_subset_left (by simp)
    filter_upwards [hdiag] with p hp
    simp only [U, L, Prod.fst_swap, Prod.snd_swap, Set.indicator_apply, Set.mem_ofPred_eq]
    by_cases hlt : p.2 < p.1
    · simp [hlt, hlt.le, hG_symm p.2 p.1]
    · have hnot : ¬ p.2 ≤ p.1 := fun h ↦ hp (le_antisymm (not_lt.mp hlt) h)
      simp [hlt, hnot]
  rw [hsplit, hU_eq, hL_eq, two_mul]

/-- Every tent (triangle) kernel $k_a(t) = \max(a - |t|, 0)$ is of positive type on $[0, T]$ for
every $T > 0$ (in particular for $a > 0$). -/
theorem isPositiveTypeKernelOn_tent (a : ℝ) {T : ℝ} (hT : 0 < T) :
    IsPositiveTypeKernelOn (fun t ↦ max (a - |t|) 0) T := by
  have hk_cont : Continuous fun t : ℝ ↦ max (a - |t|) 0 := by fun_prop
  refine ⟨hk_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self, fun ψ hψ ↦ ?_⟩
  let ψext := projExtend 0 T hT.le ψ
  have hψext_cont : Continuous ψext := continuous_projExtend hT.le hψ
  obtain ⟨M, _, hψext_bound⟩ := exists_bound_projExtend hT.le hψ
  let μ : Measure ℝ := volume.restrict (Set.Icc 0 T)
  let ν : Measure ℝ := volume.restrict (Set.Icc 0 (T + a))
  have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hν_fin : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  let I : ℝ → ℝ → ℝ := fun t u ↦ (Set.Icc t (t + a)).indicator (fun _ ↦ (1 : ℝ)) u
  have hI_meas : Measurable (Function.uncurry I) := by
    have hI_eq : Function.uncurry I =
        {p : ℝ × ℝ | p.1 ≤ p.2 ∧ p.2 ≤ p.1 + a}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ⟨t, u⟩; simp [I, Set.indicator_apply]
    exact hI_eq ▸ measurable_const.indicator ((measurableSet_le measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_fst.add measurable_const)))
  let F : (ℝ × ℝ) → ℝ → ℝ := fun p u ↦ (I p.1 u * ψext p.1) * (I p.2 u * ψext p.2)
  have hF_int : Integrable F.uncurry ((μ.prod μ).prod ν) := by
    have hI1 : AEStronglyMeasurable (fun q : (ℝ × ℝ) × ℝ ↦ I q.1.1 q.2) ((μ.prod μ).prod ν) :=
      (hI_meas.comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).aestronglyMeasurable
    have hI2 : AEStronglyMeasurable (fun q : (ℝ × ℝ) × ℝ ↦ I q.1.2 q.2) ((μ.prod μ).prod ν) :=
      (hI_meas.comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).aestronglyMeasurable
    have hψ1 : Continuous fun q : (ℝ × ℝ) × ℝ ↦ ψext q.1.1 := by fun_prop
    have hψ2 : Continuous fun q : (ℝ × ℝ) × ℝ ↦ ψext q.1.2 := by fun_prop
    have hF_meas : AEStronglyMeasurable F.uncurry ((μ.prod μ).prod ν) :=
      (hI1.mul hψ1.aestronglyMeasurable).mul (hI2.mul hψ2.aestronglyMeasurable)
    refine Integrable.mono' (integrable_const (M ^ 2)) hF_meas
      (Eventually.of_forall fun ⟨⟨t, s⟩, u⟩ ↦ ?_)
    have hI_le : ∀ x : ℝ, |I x u| ≤ 1 := fun x ↦ by
      by_cases h : u ∈ Set.Icc x (x + a) <;> simp [I, h]
    have hm : |I t u| * |ψext t| * (|I s u| * |ψext s|) ≤ 1 * M * (1 * M) :=
      mul_le_mul (mul_le_mul (hI_le t) (hψext_bound t) (abs_nonneg _) zero_le_one)
        (mul_le_mul (hI_le s) (hψext_bound s) (abs_nonneg _) zero_le_one)
        (by positivity) (by positivity)
    simpa [F, Real.norm_eq_abs, abs_mul, sq] using hm
  have hsq_nonneg : 0 ≤ ∫ u : ℝ, (∫ t : ℝ, I t u * ψext t ∂μ) ^ 2 ∂ν :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hswap : ∫ u : ℝ, (∫ t : ℝ, I t u * ψext t ∂μ) ^ 2 ∂ν =
      ∫ p : ℝ × ℝ, ∫ u : ℝ, F p u ∂ν ∂(μ.prod μ) := by
    simp_rw [sq, ← integral_prod_mul (μ := μ) (ν := μ) (fun t ↦ I t _ * ψext t)]
    exact (integral_integral_swap hF_int).symm
  have hinner : ∫ p : ℝ × ℝ, ∫ u : ℝ, F p u ∂ν ∂(μ.prod μ) =
      ∫ p : ℝ × ℝ, ψext p.1 * max (a - |p.1 - p.2|) 0 * ψext p.2 ∂(μ.prod μ) := by
    refine integral_congr_ae ?_
    have hae : ∀ᵐ p ∂(μ.prod μ), p.1 ∈ Set.Icc 0 T ∧ p.2 ∈ Set.Icc 0 T := by
      rw [Measure.prod_restrict]; exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
    filter_upwards [hae] with p hp
    rcases p with ⟨t, s⟩; rcases hp with ⟨⟨ht0, htT⟩, _⟩
    have hpull : ∫ u : ℝ, F (t, s) u ∂ν = (ψext t * ψext s) * ∫ u : ℝ, I t u * I s u ∂ν := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun u ↦ by dsimp only [F]; ring)
    have hind_eq : ∫ u : ℝ, I t u * I s u ∂ν = ∫ u : ℝ, I t u * I s u := by
      dsimp only [ν]; rw [← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      by_cases hu : u ∈ Set.Icc 0 (T + a)
      · simp [Set.indicator_of_mem hu]
      · have hut : u ∉ Set.Icc t (t + a) := fun h ↦ hu ⟨ht0.trans h.1, by linarith [h.2, htT]⟩
        simp [I, Set.indicator_of_notMem hu, Set.indicator_of_notMem hut]
    rw [hpull, hind_eq, ← tent_eq_integral_indicator_mul t s]; ring
  let G : ℝ → ℝ → ℝ := fun t s ↦ ψext t * max (a - |t - s|) 0 * ψext s
  have hsplit := prod_symm_split_Icc hT.le (by fun_prop : Continuous G.uncurry).continuousOn
    fun t s ↦ by dsimp only [G]; rw [abs_sub_comm]; ring
  have hdouble : 2 * ∫ t in (0 : ℝ)..T, ψ t * ∫ s in (0 : ℝ)..t, max (a - |t - s|) 0 * ψ s =
      2 * ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, G t s := by
    congr 1; refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hT.le] at ht
    rw [← intervalIntegral.integral_const_mul, ← projExtend_of_mem hT.le ψ ht]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht.1] at hs
    rw [← projExtend_of_mem hT.le ψ ⟨hs.1, hs.2.trans ht.2⟩]; dsimp only [G, ψext]; ring
  have hnn : 0 ≤ 2 * ∫ t in (0 : ℝ)..T, ψ t * ∫ s in (0 : ℝ)..t, max (a - |t - s|) 0 * ψ s := by
    rw [hdouble, ← hsplit]; exact hsq_nonneg.trans_eq (hswap.trans hinner)
  linarith

/-- Every tent (triangle) kernel $k_a(t) = \max(a - |t|, 0)$ is of positive type on the half-line
(in particular for $a > 0$). -/
theorem isPositiveTypeKernel_tent (a : ℝ) :
    IsPositiveTypeKernel (fun t ↦ max (a - |t|) 0) :=
  fun _ hT ↦ isPositiveTypeKernelOn_tent a hT

private lemma halanay_shifted_eq {k k' k'' : ℝ → ℝ} {T ε : ℝ} (hε : 0 < ε)
    (hk' : ∀ t > 0, HasDerivAt k (k' t) t) (hk'' : ∀ t > 0, HasDerivAt k' (k'' t) t)
    (hk''_cont : ContinuousOn k'' (Set.Ioi 0)) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    k (t + ε) = k (T + ε) + (-k' (T + ε)) * (T - t) +
      ∫ τ in (0 : ℝ)..T, k'' (τ + ε) * max (τ - t) 0 := by
  have hk''_shift : ContinuousOn (fun τ ↦ k'' (τ + ε) * max (τ - t) 0) (Set.Icc 0 T) :=
    (hk''_cont.comp (by fun_prop : Continuous fun τ : ℝ ↦ τ + ε).continuousOn fun τ hτ ↦
      Set.mem_Ioi.mpr (by linarith [hτ.1])).mul (by fun_prop)
  have hsplit : ∫ τ in (0 : ℝ)..T, k'' (τ + ε) * max (τ - t) 0 =
      (∫ τ in (0 : ℝ)..t, k'' (τ + ε) * max (τ - t) 0) +
        ∫ τ in t..T, k'' (τ + ε) * max (τ - t) 0 :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((hk''_shift.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
      ((hk''_shift.mono (Set.Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc ht.2)).symm
  have hzero : ∫ τ in (0 : ℝ)..t, k'' (τ + ε) * max (τ - t) 0 = 0 := by
    refine (intervalIntegral.integral_congr fun τ hτ ↦ ?_).trans intervalIntegral.integral_zero
    rw [Set.uIcc_of_le ht.1] at hτ; simp [sub_nonpos.mpr hτ.2]
  have hright : ∫ τ in t..T, k'' (τ + ε) * max (τ - t) 0 =
      ∫ τ in t..T, k'' (τ + ε) * (τ - t) :=
    intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [Set.uIcc_of_le ht.2] at hτ; simp [sub_nonneg.mpr hτ.1]
  have hderiv : ∀ τ ∈ Set.uIcc t T,
      HasDerivAt (fun x ↦ k' (x + ε) * (x - t) - k (x + ε)) (k'' (τ + ε) * (τ - t)) τ := by
    intro τ hτ; rw [Set.uIcc_of_le ht.2] at hτ
    have hτ_pos : 0 < τ + ε := by linarith [ht.1, hτ.1]
    have hd_add : HasDerivAt (fun x : ℝ ↦ x + ε) 1 τ := by
      simpa using (hasDerivAt_id τ).add_const ε
    have hd1 : HasDerivAt (fun x ↦ k' (x + ε)) (k'' (τ + ε)) τ := by
      simpa [Function.comp_def] using (hk'' (τ + ε) hτ_pos).comp τ hd_add
    have hd2 : HasDerivAt (fun x : ℝ ↦ x - t) 1 τ := by
      simpa using (hasDerivAt_id τ).sub_const t
    have hd3 : HasDerivAt (fun x ↦ k (x + ε)) (k' (τ + ε)) τ := by
      simpa [Function.comp_def] using (hk' (τ + ε) hτ_pos).comp τ hd_add
    convert (hd1.fun_mul hd2).fun_sub hd3 using 1; ring
  have hint_right : IntervalIntegrable (fun τ ↦ k'' (τ + ε) * (τ - t)) volume t T :=
    ((hk''_cont.comp (by fun_prop : Continuous fun τ : ℝ ↦ τ + ε).continuousOn fun τ hτ ↦
      Set.mem_Ioi.mpr (by linarith [ht.1, hτ.1])).mul
      (continuousOn_id.sub continuousOn_const)).intervalIntegrable_of_Icc ht.2
  rw [hsplit, hzero, zero_add, hright,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_right]
  ring

private lemma continuousOn_tent_conv {T : ℝ} (hT : 0 ≤ T) {ψ : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Set.Icc 0 T)) :
    ContinuousOn (Function.uncurry fun t τ ↦ ∫ s in (0 : ℝ)..t, max (τ - (t - s)) 0 * ψ s)
      (Set.Icc 0 T ×ˢ Set.Icc 0 T) := by
  let ψext := projExtend 0 T hT ψ
  have hψext_cont : Continuous ψext := continuous_projExtend hT hψ
  obtain ⟨M, hM_nn, hψext_bound⟩ := exists_bound_projExtend hT hψ
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 T)
  let G : (ℝ × ℝ) → ℝ → ℝ := fun p u ↦
    (Set.Ioc 0 p.1).indicator (fun u ↦ max (p.2 - u) 0 * ψext (p.1 - u)) u
  have hcont_within : ContinuousOn (fun p : ℝ × ℝ ↦ ∫ u, G p u ∂μ)
      (Set.Icc 0 T ×ˢ Set.Icc 0 T) := by
    intro p₀ _
    refine continuousWithinAt_of_dominated ?_ ?_
      (integrableOn_const (C := (2 * T + 1) * M) (hs := measure_Ioc_lt_top.ne)) ?_
    · refine Eventually.of_forall fun p ↦ AEStronglyMeasurable.indicator ?_ measurableSet_Ioc
      exact (by fun_prop : Continuous fun u : ℝ ↦
        max (p.2 - u) 0 * ψext (p.1 - u)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with p hp
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      by_cases hup : u ∈ Set.Ioc 0 p.1
      · simp only [G, Set.indicator_of_mem hup, Real.norm_eq_abs, abs_mul]
        have hmax : |max (p.2 - u) 0| ≤ 2 * T + 1 := by
          rw [abs_of_nonneg (le_max_right _ _)]
          exact max_le (by linarith [hp.2.2, hu.1]) (by linarith)
        exact mul_le_mul hmax (hψext_bound (p.1 - u)) (abs_nonneg _) (by linarith)
      · simp only [G, Set.indicator_of_notMem hup, norm_zero]
        exact mul_nonneg (by linarith) hM_nn
    · have hne : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ p₀.1 := by rw [ae_iff]; simp
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with u hu hne'
      rcases lt_or_gt_of_ne hne' with hlt_u | hgt_u
      · refine ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
            max (p.2 - u) 0 * ψext (p.1 - u)).continuousAt.continuousWithinAt).congr_of_eventuallyEq
          ?_ ?_
        · filter_upwards [mem_nhdsWithin_of_mem_nhds
            ((isOpen_lt continuous_const continuous_fst).mem_nhds hlt_u)] with p hp
          dsimp only [G]; rw [Set.indicator_of_mem (s := Set.Ioc 0 p.1) ⟨hu.1, le_of_lt hp⟩]
        · dsimp only [G]; rw [Set.indicator_of_mem (s := Set.Ioc 0 p₀.1) ⟨hu.1, hlt_u.le⟩]
      · refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_ ?_
        · filter_upwards [mem_nhdsWithin_of_mem_nhds
            ((isOpen_lt continuous_fst continuous_const).mem_nhds hgt_u)] with p hp
          dsimp only [G]
          rw [Set.indicator_of_notMem (s := Set.Ioc 0 p.1) fun h ↦ not_lt_of_ge h.2 hp]
        · dsimp only [G]
          rw [Set.indicator_of_notMem (s := Set.Ioc 0 p₀.1) fun h ↦ not_lt_of_ge h.2 hgt_u]
  refine hcont_within.congr fun ⟨t, τ⟩ ⟨ht, _⟩ ↦ ?_
  dsimp only [G, Function.uncurry]
  rw [integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict_of_subset (Set.Ioc_subset_Ioc_right ht.2),
    ← intervalIntegral.integral_of_le ht.1]
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun u ↦ max (τ - u) 0 * ψext (t - u)) t (a := (0 : ℝ)) (b := t)
  simp only [sub_self, sub_zero] at hcomp; rw [← hcomp]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le ht.1] at hs; dsimp only [ψext]
  rw [show t - (t - s) = s by ring, projExtend_of_mem hT ψ ⟨hs.1, hs.2.trans ht.2⟩]

private lemma isPositiveTypeKernelOn_of_halanay_shifted {k k' k'' : ℝ → ℝ} {T ε : ℝ}
    (hT : 0 < T) (hε : 0 < ε) (hk_cont : ContinuousOn k (Set.Ioi 0))
    (hk' : ∀ t > 0, HasDerivAt k (k' t) t) (hk'' : ∀ t > 0, HasDerivAt k' (k'' t) t)
    (hk''_cont : ContinuousOn k'' (Set.Ioi 0))
    (hsign : ∀ t > 0, 0 ≤ k t ∧ k' t ≤ 0 ∧ 0 ≤ k'' t) :
    IsPositiveTypeKernelOn (fun x ↦ k (x + ε)) T := by
  have hk_shift_cont : ContinuousOn (fun x ↦ k (x + ε)) (Set.Icc 0 T) :=
    hk_cont.comp (by fun_prop : Continuous fun x : ℝ ↦ x + ε).continuousOn fun x hx ↦
      Set.mem_Ioi.mpr (by linarith [hx.1])
  refine ⟨hk_shift_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self, fun ψ hψ ↦ ?_⟩
  have hk''_shift_cont : ContinuousOn (fun τ ↦ k'' (τ + ε)) (Set.Icc 0 T) :=
    hk''_cont.comp (by fun_prop : Continuous fun τ : ℝ ↦ τ + ε).continuousOn fun τ hτ ↦
      Set.mem_Ioi.mpr (by linarith [hτ.1])
  let C : ℝ → ℝ → ℝ := fun t τ ↦ ∫ s in (0 : ℝ)..t, max (τ - (t - s)) 0 * ψ s
  have hC_cont : ContinuousOn C.uncurry (Set.Icc 0 T ×ˢ Set.Icc 0 T) :=
    continuousOn_tent_conv hT.le hψ
  have h_in_eq : ∀ t ∈ Set.Icc 0 T,
      ∫ s in (0 : ℝ)..t, k (t - s + ε) * ψ s =
        k (T + ε) * (∫ s in (0 : ℝ)..t, (1 : ℝ) * ψ s) +
          (-k' (T + ε)) * (∫ s in (0 : ℝ)..t, max (T - |t - s|) 0 * ψ s) +
          ∫ τ in (0 : ℝ)..T, k'' (τ + ε) * C t τ := by
    intro t ht
    have h_point : ∀ s ∈ Set.uIcc 0 t,
        k (t - s + ε) * ψ s =
          (k (T + ε) * ((1 : ℝ) * ψ s) +
            (-k' (T + ε)) * (max (T - |t - s|) 0 * ψ s)) +
            (∫ τ in (0 : ℝ)..T, k'' (τ + ε) * max (τ - (t - s)) 0) * ψ s := by
      intro s hs; rw [Set.uIcc_of_le ht.1] at hs
      have hts : t - s ∈ Set.Icc 0 T := ⟨sub_nonneg.mpr hs.2, by linarith [hs.1, ht.2]⟩
      have hmaxT : max (T - |t - s|) 0 = T - (t - s) := by
        rw [abs_of_nonneg hts.1, max_eq_left (sub_nonneg.mpr hts.2)]
      rw [halanay_shifted_eq hε hk' hk'' hk''_cont hts, hmaxT]; ring
    have hi_one : IntervalIntegrable (fun s ↦ k (T + ε) * ((1 : ℝ) * ψ s)) volume 0 t :=
      ((hψ.mono (Set.Icc_subset_Icc_right ht.2)).const_mul _).const_mul _
        |>.intervalIntegrable_of_Icc ht.1
    have hi_tent : IntervalIntegrable
        (fun s ↦ (-k' (T + ε)) * (max (T - |t - s|) 0 * ψ s)) volume 0 t :=
      (continuousOn_const.mul ((by fun_prop : Continuous fun s : ℝ ↦
        max (T - |t - s|) 0).continuousOn.mul
        (hψ.mono (Set.Icc_subset_Icc_right ht.2)))).intervalIntegrable_of_Icc ht.1
    have hcont2 : ContinuousOn
        (Function.uncurry fun s τ ↦ k'' (τ + ε) * max (τ - (t - s)) 0)
        (Set.Icc 0 t ×ˢ Set.Icc 0 T) :=
      (hk''_shift_cont.comp continuous_snd.continuousOn fun _ hp ↦ (Set.mem_prod.mp hp).2).mul
        (by fun_prop : Continuous fun p : ℝ × ℝ ↦ max (p.2 - (t - p.1)) 0).continuousOn
    have hprod_int : IntegrableOn
        (Function.uncurry fun s τ ↦ k'' (τ + ε) * max (τ - (t - s)) 0 * ψ s)
        (Set.uIoc 0 t ×ˢ Set.uIoc 0 T) := by
      have hcont3 : ContinuousOn
          (Function.uncurry fun s τ ↦ k'' (τ + ε) * max (τ - (t - s)) 0 * ψ s)
          (Set.Icc 0 t ×ˢ Set.Icc 0 T) :=
        hcont2.mul ((hψ.mono (Set.Icc_subset_Icc_right ht.2)).comp
          continuous_fst.continuousOn fun _ hp ↦ (Set.mem_prod.mp hp).1)
      refine (hcont3.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set ?_
      rw [Set.uIoc_of_le ht.1, Set.uIoc_of_le hT.le]
      exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
    have hswap_in : ∫ s in (0 : ℝ)..t,
          (∫ τ in (0 : ℝ)..T, k'' (τ + ε) * max (τ - (t - s)) 0) * ψ s =
        ∫ τ in (0 : ℝ)..T, k'' (τ + ε) * C t τ := by
      simp_rw [← intervalIntegral.integral_mul_const]
      rw [intervalIntegral_intervalIntegral_swap hprod_int]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ ↦ by ring
    have hi_rem : IntervalIntegrable
        (fun s ↦ (∫ τ in (0 : ℝ)..T, k'' (τ + ε) * max (τ - (t - s)) 0) * ψ s) volume 0 t :=
      ((continuousOn_intervalIntegral_Icc_param hT.le hcont2).mul
        (hψ.mono (Set.Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1
    have h1p : ∫ s in (0 : ℝ)..t, k (T + ε) * ((1 : ℝ) * ψ s) =
        k (T + ε) * ∫ s in (0 : ℝ)..t, (1 : ℝ) * ψ s := intervalIntegral.integral_const_mul _ _
    have h2p : ∫ s in (0 : ℝ)..t, (-k' (T + ε)) * (max (T - |t - s|) 0 * ψ s) =
        (-k' (T + ε)) * ∫ s in (0 : ℝ)..t, max (T - |t - s|) 0 * ψ s :=
      intervalIntegral.integral_const_mul _ _
    rw [intervalIntegral.integral_congr h_point, intervalIntegral.integral_add (hi_one.add hi_tent)
      hi_rem, intervalIntegral.integral_add hi_one hi_tent, h1p, h2p, hswap_in]
  have hprod_outer : ContinuousOn
      (Function.uncurry fun t τ ↦ k'' (τ + ε) * (ψ t * C t τ)) (Set.Icc 0 T ×ˢ Set.Icc 0 T) :=
    (hk''_shift_cont.comp (continuous_snd : Continuous fun p : ℝ × ℝ ↦ p.2).continuousOn
      fun _ hp ↦ (Set.mem_prod.mp hp).2).mul
      ((hψ.comp (continuous_fst : Continuous fun p : ℝ × ℝ ↦ p.1).continuousOn
        fun _ hp ↦ (Set.mem_prod.mp hp).1).mul hC_cont)
  have h1_int : IntervalIntegrable
      (fun t ↦ k (T + ε) * (ψ t * ∫ s in (0 : ℝ)..t, (1 : ℝ) * ψ s)) volume 0 T :=
    (intervalIntegrable_mul_integral_kernel_sub_mul hT.le
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hψ).const_mul _
  have h2_int : IntervalIntegrable
      (fun t ↦ (-k' (T + ε)) * (ψ t * ∫ s in (0 : ℝ)..t, max (T - |t - s|) 0 * ψ s)) volume 0 T :=
    (intervalIntegrable_mul_integral_kernel_sub_mul hT.le
      ((by fun_prop : Continuous fun t : ℝ ↦ max (T - |t|) 0).continuousOn.integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self) hψ).const_mul _
  have h3_int : IntervalIntegrable
      (fun t ↦ ∫ τ in (0 : ℝ)..T, k'' (τ + ε) * (ψ t * C t τ)) volume 0 T :=
    (continuousOn_intervalIntegral_Icc_param hT.le hprod_outer).intervalIntegrable_of_Icc hT.le
  have h_out :
      ∫ t in (0 : ℝ)..T, ψ t * ∫ s in (0 : ℝ)..t, (fun x ↦ k (x + ε)) (t - s) * ψ s =
        k (T + ε) * (∫ t in (0 : ℝ)..T, ψ t * ∫ s in (0 : ℝ)..t, (1 : ℝ) * ψ s) +
          (-k' (T + ε)) *
            (∫ t in (0 : ℝ)..T, ψ t * ∫ s in (0 : ℝ)..t, max (T - |t - s|) 0 * ψ s) +
          ∫ τ in (0 : ℝ)..T, k'' (τ + ε) * ∫ t in (0 : ℝ)..T, ψ t * C t τ := by
    have h_congr :
        ∫ t in (0 : ℝ)..T, ψ t * ∫ s in (0 : ℝ)..t, (fun x ↦ k (x + ε)) (t - s) * ψ s =
          ∫ t in (0 : ℝ)..T,
            (k (T + ε) * (ψ t * ∫ s in (0 : ℝ)..t, (1 : ℝ) * ψ s) +
              (-k' (T + ε)) * (ψ t * ∫ s in (0 : ℝ)..t, max (T - |t - s|) 0 * ψ s)) +
              ∫ τ in (0 : ℝ)..T, k'' (τ + ε) * (ψ t * C t τ) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hT.le] at ht
      change ψ t * ∫ s in (0 : ℝ)..t, k (t - s + ε) * ψ s = _
      rw [h_in_eq t ht, mul_add, mul_add, mul_left_comm (ψ t) (k (T + ε)),
        mul_left_comm (ψ t) (-k' (T + ε))]
      congr 1
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun τ _ ↦ by ring
    rw [h_congr, intervalIntegral.integral_add (h1_int.add h2_int) h3_int,
      intervalIntegral.integral_add h1_int h2_int,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    congr 1
    have hint_outer : IntegrableOn
        (Function.uncurry fun t τ ↦ k'' (τ + ε) * (ψ t * C t τ))
        (Set.uIoc 0 T ×ˢ Set.uIoc 0 T) := by
      refine (hprod_outer.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set ?_
      rw [Set.uIoc_of_le hT.le]; exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
    rw [intervalIntegral_intervalIntegral_swap hint_outer]
    exact intervalIntegral.integral_congr fun τ _ ↦ intervalIntegral.integral_const_mul _ _
  have h1_nn : 0 ≤ k (T + ε) * ∫ t in (0 : ℝ)..T, ψ t * ∫ s in (0 : ℝ)..t, (1 : ℝ) * ψ s :=
    mul_nonneg (hsign (T + ε) (by linarith)).1
      ((isPositiveTypeKernelOn_const_one hT.le).integral_nonneg hψ)
  have h2_nn : 0 ≤ (-k' (T + ε)) *
      ∫ t in (0 : ℝ)..T, ψ t * ∫ s in (0 : ℝ)..t, max (T - |t - s|) 0 * ψ s :=
    mul_nonneg (neg_nonneg.mpr (hsign (T + ε) (by linarith)).2.1)
      ((isPositiveTypeKernelOn_tent T hT).integral_nonneg hψ)
  have h3_nn : 0 ≤ ∫ τ in (0 : ℝ)..T, k'' (τ + ε) * ∫ t in (0 : ℝ)..T, ψ t * C t τ := by
    refine intervalIntegral.integral_nonneg hT.le fun τ hτ ↦ ?_
    rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
    · have hz : ∀ t ∈ Set.uIcc 0 T, C t 0 = 0 := fun t ht ↦ by
        rw [Set.uIcc_of_le hT.le] at ht; dsimp only [C]
        refine (intervalIntegral.integral_congr fun s hs ↦ ?_).trans intervalIntegral.integral_zero
        rw [Set.uIcc_of_le ht.1] at hs; simp [sub_nonpos.mpr hs.2]
      have h0 : ∫ t in (0 : ℝ)..T, ψ t * C t 0 = 0 := by
        refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans intervalIntegral.integral_zero
        rw [hz t ht, mul_zero]
      rw [h0, mul_zero]
    · have hC_tent : ∫ t in (0 : ℝ)..T, ψ t * C t τ =
          ∫ t in (0 : ℝ)..T, ψ t * ∫ s in (0 : ℝ)..t, max (τ - |t - s|) 0 * ψ s := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le hT.le] at ht; dsimp only [C]; congr 1
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le ht.1] at hs; rw [abs_of_nonneg (sub_nonneg.mpr hs.2)]
      rw [hC_tent]
      exact mul_nonneg (hsign (τ + ε) (by linarith [hτ_pos, hε])).2.2
        ((isPositiveTypeKernelOn_tent τ hT).integral_nonneg hψ)
  rw [h_out]
  exact add_nonneg (add_nonneg h1_nn h2_nn) h3_nn

/-- **Halanay's sufficiency criterion (explicit derivatives, finite horizon)**: if $k$ is integrable
on $(0, T]$, continuous on $(0, \infty)$, twice differentiable on $(0, \infty)$ with continuous
second derivative $k''$ on $(0, \infty)$, and satisfies $k \ge 0$, $k' \le 0$, $k'' \ge 0$ on
$(0, \infty)$, then $k$ is of positive type on $[0, T]$. -/
theorem isPositiveTypeKernelOn_of_halanay {k k' k'' : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hk_int : IntegrableOn k (Set.Ioc 0 T)) (hk_cont : ContinuousOn k (Set.Ioi 0))
    (hk' : ∀ t > 0, HasDerivAt k (k' t) t) (hk'' : ∀ t > 0, HasDerivAt k' (k'' t) t)
    (hk''_cont : ContinuousOn k'' (Set.Ioi 0))
    (hsign : ∀ t > 0, 0 ≤ k t ∧ k' t ≤ 0 ∧ 0 ≤ k'' t) :
    IsPositiveTypeKernelOn k T := by
  refine ⟨hk_int, fun ψ hψ ↦ ?_⟩
  have hk_anti : AntitoneOn k (Set.Ioi 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0) hk_cont
      (fun t ht ↦ by rw [isOpen_Ioi.interior_eq] at ht; exact (hk' t ht).hasDerivWithinAt)
      fun t ht ↦ by rw [isOpen_Ioi.interior_eq] at ht; exact (hsign t ht).2.1
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hT.le⟩)
  let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun _ ↦ by positivity
  have hε_tend : Tendsto ε atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun n ↦ by simp [ε, one_div]
  let F : ℕ → ℝ → ℝ := fun n t ↦ ψ t * ∫ s in (0 : ℝ)..t, k (t - s + ε n) * ψ s
  let G : ℝ → ℝ := fun t ↦ ψ t * ∫ s in (0 : ℝ)..t, k (t - s) * ψ s
  have hnonneg_n : ∀ n : ℕ, 0 ≤ ∫ t in (0 : ℝ)..T, F n t := fun n ↦
    (isPositiveTypeKernelOn_of_halanay_shifted hT (hε_pos n) hk_cont hk' hk'' hk''_cont
      hsign).integral_nonneg hψ
  have hbound_s : ∀ {t : ℝ} (ht : t ∈ Set.Ioc 0 T) (n : ℕ),
      ∀ᵐ s ∂volume, s ∈ Set.Ioc 0 t → ‖k (t - s + ε n) * ψ s‖ ≤ k (t - s) * M := by
    intro t ht n
    have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t := by rw [ae_iff]; simp
    filter_upwards [hne] with s hne' hs
    have hst_pos : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hne')
    have h_mem : t - s + ε n ∈ Set.Ioi 0 := Set.mem_Ioi.mpr (by linarith [hst_pos, hε_pos n])
    have hle_k : k (t - s + ε n) ≤ k (t - s) :=
      hk_anti hst_pos h_mem (by linarith [hε_pos n])
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (hsign (t - s + ε n) (by linarith [hst_pos, hε_pos n])).1]
    exact mul_le_mul hle_k (hM s ⟨hs.1.le, hs.2.trans ht.2⟩) (abs_nonneg _) (hsign _ hst_pos).1
  have h_inner_tend : ∀ t ∈ Set.Ioc 0 T, Tendsto (fun n ↦ F n t) atTop (𝓝 (G t)) := by
    intro t ht
    refine tendsto_const_nhds.mul ?_
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun s ↦ k (t - s) * M) ?_ ?_
      ((intervalIntegrable_kernel_sub_of_Ioc hk_int ⟨ht.1.le, ht.2⟩).mul_const M) ?_
    · refine Eventually.of_forall fun n ↦ ?_
      have hc : ContinuousOn (fun s ↦ k (t - s + ε n) * ψ s) (Set.Icc 0 t) :=
        (hk_cont.comp (by fun_prop : Continuous fun s : ℝ ↦ t - s + ε n).continuousOn
          fun s hs ↦ Set.mem_Ioi.mpr (by linarith [hs.2, hε_pos n])).mul
          (hψ.mono (Set.Icc_subset_Icc_right ht.2))
      exact (hc.intervalIntegrable_of_Icc ht.1.le).def'.aestronglyMeasurable
    · refine Eventually.of_forall fun n ↦ ?_
      filter_upwards [hbound_s ht n] with s hs_ae hs
      rw [Set.uIoc_of_le ht.1.le] at hs; exact hs_ae hs
    · have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t := by rw [ae_iff]; simp
      filter_upwards [hne] with s hne' hs
      rw [Set.uIoc_of_le ht.1.le] at hs
      have hst_pos : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hne')
      exact ((hk_cont.continuousAt (Ioi_mem_nhds hst_pos)).tendsto.comp
        (by simpa using tendsto_const_nhds.add hε_tend)).mul tendsto_const_nhds
  let B : ℝ := M ^ 2 * ∫ u in Set.Ioc 0 T, k u
  have h_outer_tend : Tendsto (fun n ↦ ∫ t in (0 : ℝ)..T, F n t) atTop
      (𝓝 (∫ t in (0 : ℝ)..T, G t)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ B) ?_ ?_ intervalIntegrable_const ?_
    · refine Eventually.of_forall fun n ↦ ?_
      have hk_shift_int : IntegrableOn (fun x ↦ k (x + ε n)) (Set.Ioc 0 T) :=
        (hk_cont.comp (by fun_prop : Continuous fun x : ℝ ↦ x + ε n).continuousOn fun x hx ↦
          Set.mem_Ioi.mpr (by linarith [hx.1, hε_pos n])).integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self
      rw [Set.uIoc_of_le hT.le]
      exact (intervalIntegrable_mul_integral_kernel_sub_mul hT.le hk_shift_int hψ).1.1
    · refine Eventually.of_forall fun n ↦ ?_
      filter_upwards with t ht
      rw [Set.uIoc_of_le hT.le] at ht
      have h_norm_le : ‖∫ s in (0 : ℝ)..t, k (t - s + ε n) * ψ s‖ ≤
          ∫ s in (0 : ℝ)..t, k (t - s) * M :=
        intervalIntegral.norm_integral_le_of_norm_le ht.1.le (hbound_s ht n)
          ((intervalIntegrable_kernel_sub_of_Ioc hk_int ⟨ht.1.le, ht.2⟩).mul_const M)
      have hcomp_s : ∫ s in (0 : ℝ)..t, k (t - s) * M = M * ∫ u in Set.Ioc 0 t, k u := by
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_comp_sub_left k t]
        simp only [sub_zero, sub_self, intervalIntegral.integral_of_le ht.1.le]; ring
      have hmono_int : ∫ u in Set.Ioc 0 t, k u ≤ ∫ u in Set.Ioc 0 T, k u :=
        setIntegral_mono_set hk_int (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu; exact (hsign u hu.1).1)
          (Set.Ioc_subset_Ioc_right ht.2).eventuallySubset
      calc ‖F n t‖ = |ψ t| * ‖∫ s in (0 : ℝ)..t, k (t - s + ε n) * ψ s‖ := by
            simp [F, Real.norm_eq_abs]
        _ ≤ M * (M * ∫ u in Set.Ioc 0 T, k u) := mul_le_mul (hM t (Set.Ioc_subset_Icc_self ht))
            (h_norm_le.trans (hcomp_s.le.trans (mul_le_mul_of_nonneg_left hmono_int hM_nn)))
            (norm_nonneg _) hM_nn
        _ = B := by dsimp only [B]; ring
    · filter_upwards with t ht; rw [Set.uIoc_of_le hT.le] at ht; exact h_inner_tend t ht
  exact ge_of_tendsto h_outer_tend (Eventually.of_forall hnonneg_n)

/-- **Halanay's sufficiency criterion (`ContDiffOn` form, finite horizon)**: if $k \in L^1(0, T]$ is
$C^2$ on $(0, \infty)$ with $k \ge 0$, $k' \le 0$, and $k'' \ge 0$ on $(0, \infty)$, then $k$ is of
positive type on $[0, T]$. -/
theorem isPositiveTypeKernelOn_of_contDiffOn_halanay {k : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hk_int : IntegrableOn k (Set.Ioc 0 T)) (hk_diff : ContDiffOn ℝ 2 k (Set.Ioi 0))
    (hsign : ∀ t > 0, 0 ≤ k t ∧ deriv k t ≤ 0 ∧ 0 ≤ iteratedDeriv 2 k t) :
    IsPositiveTypeKernelOn k T := by
  have hk1 : ContDiffOn ℝ 1 (deriv k) (Set.Ioi 0) :=
    hk_diff.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hk' : ∀ t > 0, HasDerivAt k (deriv k t) t := fun t ht ↦
    ((hk_diff.differentiableOn (by norm_num) t ht).differentiableAt (Ioi_mem_nhds ht)).hasDerivAt
  have hk'' : ∀ t > 0, HasDerivAt (deriv k) (iteratedDeriv 2 k t) t := fun t ht ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact ((hk1.differentiableOn (by norm_num) t ht).differentiableAt (Ioi_mem_nhds ht)).hasDerivAt
  have hk''_cont : ContinuousOn (iteratedDeriv 2 k) (Set.Ioi 0) := by
    have heq : iteratedDeriv 2 k = deriv (deriv k) := by
      ext t; rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [heq]; exact hk1.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
  exact isPositiveTypeKernelOn_of_halanay hT hk_int hk_diff.continuousOn hk' hk'' hk''_cont hsign

/-- **Halanay's sufficiency criterion (explicit derivatives, half-line)**: if
$k \in L^1_{\mathrm{loc}}([0, \infty))$ is continuous and twice differentiable on $(0, \infty)$
with continuous $k''$ and $k \ge 0$, $k' \le 0$, $k'' \ge 0$ on $(0, \infty)$, then $k$ is of
positive type. -/
theorem isPositiveTypeKernel_of_halanay {k k' k'' : ℝ → ℝ}
    (hk_int : ∀ T > 0, IntegrableOn k (Set.Ioc 0 T)) (hk_cont : ContinuousOn k (Set.Ioi 0))
    (hk' : ∀ t > 0, HasDerivAt k (k' t) t) (hk'' : ∀ t > 0, HasDerivAt k' (k'' t) t)
    (hk''_cont : ContinuousOn k'' (Set.Ioi 0))
    (hsign : ∀ t > 0, 0 ≤ k t ∧ k' t ≤ 0 ∧ 0 ≤ k'' t) :
    IsPositiveTypeKernel k :=
  fun T hT ↦ isPositiveTypeKernelOn_of_halanay hT (hk_int T hT) hk_cont hk' hk'' hk''_cont hsign

/-- **Halanay's sufficiency criterion (`ContDiffOn` form, half-line)**: if $k \in L^1(0, T]$ for
all $T > 0$ and $k \in C^2(0, \infty)$ satisfies $k \ge 0$, $k' \le 0$, and $k'' \ge 0$ on
$(0, \infty)$, then $k$ is of positive type. -/
theorem isPositiveTypeKernel_of_contDiffOn_halanay {k : ℝ → ℝ}
    (hk_int : ∀ T > 0, IntegrableOn k (Set.Ioc 0 T)) (hk_diff : ContDiffOn ℝ 2 k (Set.Ioi 0))
    (hsign : ∀ t > 0, 0 ≤ k t ∧ deriv k t ≤ 0 ∧ 0 ≤ iteratedDeriv 2 k t) :
    IsPositiveTypeKernel k :=
  fun T hT ↦ isPositiveTypeKernelOn_of_contDiffOn_halanay hT (hk_int T hT) hk_diff hsign

end TentAndHalanay

/-! ### 4. Vector-Valued Inner Product Lift -/

section HilbertLift

private lemma continuousOn_inner_prod {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : ℝ} {Ψ : ℝ → H} (hΨ : ContinuousOn Ψ (Set.Icc 0 T)) :
    ContinuousOn (Function.uncurry fun t s ↦ ⟪Ψ s, Ψ t⟫_ℝ) (Set.Icc 0 T ×ˢ Set.Icc 0 T) :=
  (hΨ.comp continuous_snd.continuousOn fun _ hp ↦ (Set.mem_prod.mp hp).2).inner
    (hΨ.comp continuous_fst.continuousOn fun _ hp ↦ (Set.mem_prod.mp hp).1)

/-- For $T \ge 0$, an $L^1(0, T)$ kernel $k$, and $\Psi : \mathbb{R} \to H$ continuous on $[0, T]$
valued in an arbitrary real inner product space, $t \mapsto \int_0^t k(t - s) \langle \Psi(s),
\Psi(t)\rangle\,ds$ is interval integrable on $0..T$. -/
theorem intervalIntegrable_integral_kernel_sub_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {k : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hk : IntegrableOn k (Set.Ioc 0 T)) {Ψ : ℝ → H} (hΨ : ContinuousOn Ψ (Set.Icc 0 T)) :
    IntervalIntegrable (fun t ↦ ∫ s in (0 : ℝ)..t, k (t - s) * ⟪Ψ s, Ψ t⟫_ℝ) volume 0 T := by
  have hcont : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, k (t - s) * ⟪Ψ s, Ψ t⟫_ℝ)
      (Set.Icc 0 T) := by
    simpa only [smul_eq_mul] using
      continuousOn_integral_kernel_sub_smul_prod hk (continuousOn_inner_prod hΨ)
  exact hcont.intervalIntegrable_of_Icc hT

private lemma hatWeight_sum_eq_one {T : ℝ} (hT : 0 < T) (N : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) :
    ∑ j : Fin (N + 2),
      max (1 - |t - (j : ℝ) * (T / (N + 1 : ℝ))| / (T / (N + 1 : ℝ))) 0 = 1 := by
  let h : ℝ := T / (N + 1 : ℝ)
  have hh_pos : 0 < h := by positivity
  let node : Fin (N + 2) → ℝ := fun j ↦ (j : ℝ) * h
  let hat : Fin (N + 2) → ℝ := fun j ↦ max (1 - |t - node j| / h) 0
  change ∑ j : Fin (N + 2), hat j = 1
  have hvanish : ∀ j : Fin (N + 2), h ≤ |t - node j| → hat j = 0 := fun j hj ↦
    max_eq_right (sub_nonpos.mpr ((one_le_div hh_pos).mpr hj))
  rcases eq_or_lt_of_le ht.2 with h_eq | ht_lt
  · let jtop : Fin (N + 2) := ⟨N + 1, by omega⟩
    have hjtop_node : node jtop = T := by
      dsimp only [node, jtop, h]; push_cast; field_simp [(by positivity : (N + 1 : ℝ) ≠ 0)]
    have hjtop_val : hat jtop = 1 := by simp [hat, h_eq, hjtop_node]
    rw [← Finset.add_sum_erase Finset.univ hat (Finset.mem_univ jtop), hjtop_val]
    have hrest : ∑ j ∈ Finset.univ.erase jtop, hat j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ hvanish j ?_
      have hj_le : (j : ℝ) ≤ (N : ℝ) := by
        have hne : j.val ≠ N + 1 := fun hv ↦ (Finset.mem_erase.mp hj).1 (Fin.ext hv)
        have := j.isLt; exact_mod_cast (by omega : j.val ≤ N)
      have hnode_le : node j + h ≤ T := by
        calc node j + h = ((j : ℝ) + 1) * h := by dsimp only [node]; ring
          _ ≤ (N + 1 : ℝ) * h := mul_le_mul_of_nonneg_right (by linarith) hh_pos.le
          _ = T := by dsimp only [h]; field_simp [(by positivity : (N + 1 : ℝ) ≠ 0)]
      exact (show h ≤ t - node j by linarith [h_eq, hnode_le]).trans (le_abs_self _)
    linarith
  · have hdiv_lt : t / h < (N + 1 : ℝ) := by
      rw [div_lt_iff₀ hh_pos]
      have hT_eq : (N + 1 : ℝ) * h = T := by
        dsimp only [h]; field_simp [(by positivity : (N + 1 : ℝ) ≠ 0)]
      linarith
    let m : ℕ := ⌊t / h⌋₊
    have hm_lt : m < N + 1 := by
      rw [← Nat.cast_lt (α := ℝ)]
      exact (Nat.floor_le (div_nonneg ht.1 hh_pos.le)).trans_lt (by simpa using hdiv_lt)
    have hm_le : (m : ℝ) * h ≤ t :=
      (le_div_iff₀ hh_pos).mp (Nat.floor_le (div_nonneg ht.1 hh_pos.le))
    have ht_lt_succ : t < ((m : ℝ) + 1) * h :=
      (div_lt_iff₀ hh_pos).mp (Nat.lt_floor_add_one (t / h))
    let j0 : Fin (N + 2) := ⟨m, by omega⟩
    let j1 : Fin (N + 2) := ⟨m + 1, by omega⟩
    have hj01 : j0 ≠ j1 := fun heq ↦ by
      have : j0.val = j1.val := congrArg Fin.val heq; dsimp only [j0, j1] at this; omega
    have hj0_val : hat j0 = 1 - (t - node j0) / h := by
      have h1 : t - node j0 < h := by dsimp only [node, j0]; linarith
      rw [show hat j0 = max (1 - |t - node j0| / h) 0 from rfl,
        abs_of_nonneg (sub_nonneg.mpr hm_le),
        max_eq_left (sub_nonneg.mpr ((div_le_one hh_pos).mpr h1.le))]
    have hj1_val : hat j1 = (t - node j0) / h := by
      have hj1_node : node j1 = ((m : ℝ) + 1) * h := by simp [node, j1, Nat.cast_add, Nat.cast_one]
      have h_eq : 1 - |t - node j1| / h = (t - node j0) / h := by
        rw [abs_of_neg (sub_neg.mpr (hj1_node ▸ ht_lt_succ)), neg_sub,
          show node j1 - t = h - (t - node j0) by dsimp only [node, j0] at *; linarith [hj1_node],
          sub_div, div_self hh_pos.ne']
        ring
      dsimp only [hat]
      rw [h_eq, max_eq_left (div_nonneg (sub_nonneg.mpr hm_le) hh_pos.le)]
    have hrest : ∀ j : Fin (N + 2), j ∉ ({j0, j1} : Finset (Fin (N + 2))) → hat j = 0 := by
      intro j hj; refine hvanish j ?_
      rcases Nat.lt_trichotomy j.val m with hlt | heq | hgt
      · have hj_le : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hlt
        have : node j + h ≤ t := calc node j + h = ((j : ℝ) + 1) * h := by dsimp only [node]; ring
          _ ≤ (m : ℝ) * h := mul_le_mul_of_nonneg_right hj_le hh_pos.le
          _ ≤ t := hm_le
        linarith [le_abs_self (t - node j)]
      · exact False.elim (hj (Finset.mem_insert.mpr (Or.inl (Fin.ext heq))))
      · have hj_ge : (m : ℝ) + 2 ≤ (j : ℝ) := by
          have hne1 : j.val ≠ m + 1 :=
            fun heq1 ↦ hj (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext heq1))))
          exact_mod_cast (by omega : m + 2 ≤ j.val)
        have : t + h ≤ node j := calc t + h ≤ ((m : ℝ) + 2) * h := by linarith
          _ ≤ (j : ℝ) * h := mul_le_mul_of_nonneg_right hj_ge hh_pos.le
        linarith [neg_le_abs (t - node j)]
    rw [← Finset.sum_subset (Finset.subset_univ ({j0, j1} : Finset (Fin (N + 2))))
        (fun j _ hj ↦ hrest j hj), Finset.sum_pair hj01, hj0_val, hj1_val]; ring

private lemma finite_sub_inner_integral_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {k : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hk : IsPositiveTypeKernelOn k T)
    (V : Submodule ℝ H) [FiniteDimensional ℝ V] {Φ : ℝ → H}
    (hΦ : Continuous Φ) (hΦ_mem : ∀ t, Φ t ∈ V) :
    0 ≤ ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, k (t - s) * ⟪Φ s, Φ t⟫_ℝ := by
  let e : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V := stdOrthonormalBasis ℝ V
  let ψ : Fin (Module.finrank ℝ V) → ℝ → ℝ := fun i t ↦ ⟪(e i : H), Φ t⟫_ℝ
  have hψ_cont : ∀ i, ContinuousOn (ψ i) (Set.Icc 0 T) := fun i ↦
    (continuous_const.inner hΦ).continuousOn
  have h_inner_eq : ∀ s t : ℝ, ⟪Φ s, Φ t⟫_ℝ = ∑ i, ψ i s * ψ i t := fun s t ↦ by
    have heq := (e.sum_inner_mul_inner ⟨Φ s, hΦ_mem s⟩ ⟨Φ t, hΦ_mem t⟩).symm
    change ⟪Φ s, Φ t⟫_ℝ = ∑ i, ⟪(⟨Φ s, hΦ_mem s⟩ : V), e i⟫_ℝ *
      ⟪e i, (⟨Φ t, hΦ_mem t⟩ : V)⟫_ℝ at heq
    rw [heq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [ψ, Submodule.coe_inner, real_inner_comm]
  have h_in_eq : ∀ t ∈ Set.Icc 0 T,
      ∫ s in (0 : ℝ)..t, k (t - s) * ⟪Φ s, Φ t⟫_ℝ =
        ∑ i, ψ i t * ∫ s in (0 : ℝ)..t, k (t - s) * ψ i s := by
    intro t ht
    have h_ig : ∀ s : ℝ, k (t - s) * ⟪Φ s, Φ t⟫_ℝ = ∑ i, ψ i t * (k (t - s) * ψ i s) :=
      fun s ↦ by rw [h_inner_eq s t, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [intervalIntegral.integral_congr fun s _ ↦ h_ig s,
      intervalIntegral.integral_finsetSum fun i _ ↦ by
        have hi := intervalIntegrable_kernel_sub_smul hk.integrableOn (hψ_cont i) ht
        simp only [smul_eq_mul] at hi; exact hi.const_mul _]
    exact Finset.sum_congr rfl fun i _ ↦ intervalIntegral.integral_const_mul _ _
  have h_out :
      ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, k (t - s) * ⟪Φ s, Φ t⟫_ℝ =
        ∫ t in (0 : ℝ)..T, ∑ i, ψ i t * ∫ s in (0 : ℝ)..t, k (t - s) * ψ i s :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [Set.uIcc_of_le hT.le] at ht; exact h_in_eq t ht
  rw [h_out, intervalIntegral.integral_finsetSum fun i _ ↦
      intervalIntegrable_mul_integral_kernel_sub_mul hT.le hk.integrableOn (hψ_cont i)]
  exact Finset.sum_nonneg fun i _ ↦ hk.integral_nonneg (hψ_cont i)

/-- **Vector-valued Hilbert-space lift** (for an arbitrary real inner product space, with no
finite-dimensionality or completeness hypothesis): if $k$ is of positive type on $[0, T]$ ($T > 0$)
and $\Psi : \mathbb{R} \to H$ is continuous on $[0, T]$, then
$\int_0^T \int_0^t k(t - s) \langle \Psi(s), \Psi(t)\rangle\,ds\,dt \ge 0$. -/
theorem IsPositiveTypeKernelOn.integral_inner_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {k : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hk : IsPositiveTypeKernelOn k T)
    {Ψ : ℝ → H} (hΨ : ContinuousOn Ψ (Set.Icc 0 T)) :
    0 ≤ ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, k (t - s) * ⟪Ψ s, Ψ t⟫_ℝ := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hΨ
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hT.le⟩)
  let hstep : ℕ → ℝ := fun N ↦ T / (N + 1 : ℝ)
  let node : (N : ℕ) → Fin (N + 2) → ℝ := fun N j ↦ (j : ℝ) * hstep N
  let hat : (N : ℕ) → Fin (N + 2) → ℝ → ℝ :=
    fun N j t ↦ max (1 - |t - node N j| / hstep N) 0
  let ΨN : ℕ → ℝ → H := fun N t ↦ ∑ j : Fin (N + 2), hat N j t • Ψ (node N j)
  have hnode_mem : ∀ (N : ℕ) (j : Fin (N + 2)), node N j ∈ Set.Icc 0 T := fun N j ↦ by
    have hj_le : (j : ℝ) ≤ (N + 1 : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    have hh_pos : 0 < hstep N := by dsimp only [hstep]; positivity
    refine ⟨mul_nonneg (Nat.cast_nonneg _) hh_pos.le, ?_⟩
    calc (j : ℝ) * hstep N ≤ (N + 1 : ℝ) * hstep N := mul_le_mul_of_nonneg_right hj_le hh_pos.le
      _ = T := by dsimp only [hstep]; field_simp [(by positivity : (N + 1 : ℝ) ≠ 0)]
  have hhat_nn : ∀ (N : ℕ) (j : Fin (N + 2)) (t : ℝ), 0 ≤ hat N j t := fun _ _ _ ↦ le_max_right _ _
  have hΨN_cont : ∀ N : ℕ, Continuous (ΨN N) := fun N ↦ by dsimp only [ΨN, hat]; fun_prop
  have hΨN_bound : ∀ (N : ℕ) {t : ℝ}, t ∈ Set.Icc 0 T → ‖ΨN N t‖ ≤ M := fun N t ht ↦ by
    calc ‖ΨN N t‖ ≤ ∑ j : Fin (N + 2), hat N j t * ‖Ψ (node N j)‖ := by
          refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hhat_nn N j t)]
      _ ≤ ∑ j : Fin (N + 2), hat N j t * M := by gcongr with j; exact hM (node N j) (hnode_mem N j)
      _ = M := by rw [← Finset.sum_mul, hatWeight_sum_eq_one hT N ht, one_mul]
  have hΨN_nonneg : ∀ N : ℕ,
      0 ≤ ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, k (t - s) * ⟪ΨN N s, ΨN N t⟫_ℝ := by
    intro N
    let V : Submodule ℝ H :=
      Submodule.span ℝ (Set.range fun j : Fin (N + 2) ↦ Ψ (node N j))
    have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
    exact finite_sub_inner_integral_nonneg hT hk V (hΨN_cont N) fun t ↦
      Submodule.sum_mem V fun j _ ↦
        Submodule.smul_mem V _ (Submodule.subset_span (Set.mem_range_self j))
  have hΨN_unif : ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ t ∈ Set.Icc 0 T, ‖ΨN N t - Ψ t‖ ≤ ε := by
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous hΨ) ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (T / δ)
    refine ⟨N₀, fun N hN t ht ↦ ?_⟩
    have hh_pos : 0 < hstep N := by dsimp only [hstep]; positivity
    have hh_lt : hstep N < δ := by
      dsimp only [hstep]
      have hN_real : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hlt1 : T / δ < (N : ℝ) + 1 := hN₀.trans_le (by linarith)
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
      rw [div_lt_iff₀ hδ_pos] at hlt1; linarith
    have hdiff_eq : ΨN N t - Ψ t = ∑ j : Fin (N + 2), hat N j t • (Ψ (node N j) - Ψ t) := by
      calc ΨN N t - Ψ t = ΨN N t - (∑ j : Fin (N + 2), hat N j t) • Ψ t := by
            rw [hatWeight_sum_eq_one hT N ht, one_smul]
        _ = ∑ j : Fin (N + 2), hat N j t • (Ψ (node N j) - Ψ t) := by
            rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ (smul_sub _ _ _).symm
    calc ‖ΨN N t - Ψ t‖
        ≤ ∑ j : Fin (N + 2), ‖hat N j t • (Ψ (node N j) - Ψ t)‖ := by
          rw [hdiff_eq]; exact norm_sum_le _ _
      _ ≤ ∑ j : Fin (N + 2), hat N j t * ε := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hhat_nn N j t)]
          by_cases hj0 : hat N j t = 0
          · simp [hj0]
          · have hlt : |t - node N j| / hstep N < 1 := by
              by_contra hge; exact hj0 (max_eq_right (sub_nonpos.mpr (not_lt.mp hge)))
            have hdist : dist (node N j) t < δ := by
              rw [Real.dist_eq, abs_sub_comm]; exact ((div_lt_one hh_pos).mp hlt).trans hh_lt
            exact mul_le_mul_of_nonneg_left
              (dist_eq_norm (Ψ (node N j)) (Ψ t) ▸ (hδ (node N j) (hnode_mem N j) t ht hdist).le)
              (hhat_nn N j t)
      _ = ε := by rw [← Finset.sum_mul, hatWeight_sum_eq_one hT N ht, one_mul]
  let IN : ℕ → ℝ := fun N ↦ ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, k (t - s) * ⟪ΨN N s, ΨN N t⟫_ℝ
  let I : ℝ := ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, k (t - s) * ⟪Ψ s, Ψ t⟫_ℝ
  have h_tend : Tendsto IN atTop (𝓝 I) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    let Knorm : ℝ := ∫ u in Set.Ioc 0 T, |k u|
    have hKnorm_nn : 0 ≤ Knorm := setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ abs_nonneg _
    let C : ℝ := 2 * (M + 1) * T * (Knorm + 1)
    have hC_pos : 0 < C := by positivity
    obtain ⟨N₀, hN₀⟩ := hΨN_unif (ε / (2 * C)) (by positivity)
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have hi_N := intervalIntegrable_integral_kernel_sub_inner hT.le hk.integrableOn
      (hΨN_cont N).continuousOn
    have hi_I := intervalIntegrable_integral_kernel_sub_inner hT.le hk.integrableOn hΨ
    have hdiff_in : ∀ t ∈ Set.Icc 0 T,
        |(∫ s in (0 : ℝ)..t, k (t - s) * ⟪ΨN N s, ΨN N t⟫_ℝ) -
            ∫ s in (0 : ℝ)..t, k (t - s) * ⟪Ψ s, Ψ t⟫_ℝ| ≤
          (2 * (M + 1) * (ε / (2 * C))) * Knorm := by
      intro t ht
      have h_in_1 := intervalIntegrable_kernel_sub_smul_prod hk.integrableOn
        (continuousOn_inner_prod (hΨN_cont N).continuousOn) ht
      have h_in_2 := intervalIntegrable_kernel_sub_smul_prod hk.integrableOn
        (continuousOn_inner_prod hΨ) ht
      simp only [smul_eq_mul] at h_in_1 h_in_2
      have hk_abs : IntegrableOn (fun u ↦ |k u|) (Set.Ioc 0 T) :=
        IntegrableOn.congr_fun hk.integrableOn.norm (fun _ _ ↦ Real.norm_eq_abs _) measurableSet_Ioc
      have hdom_k : IntervalIntegrable (fun s ↦ |k (t - s)| * (2 * (M + 1) * (ε / (2 * C))))
          volume 0 t := (intervalIntegrable_kernel_sub_of_Ioc hk_abs ht).mul_const _
      rw [← intervalIntegral.integral_sub h_in_1 h_in_2]
      have hnorm_le : ‖∫ s in (0 : ℝ)..t,
            k (t - s) * ⟪ΨN N s, ΨN N t⟫_ℝ - k (t - s) * ⟪Ψ s, Ψ t⟫_ℝ‖ ≤
          ∫ s in (0 : ℝ)..t, |k (t - s)| * (2 * (M + 1) * (ε / (2 * C))) := by
        refine intervalIntegral.norm_integral_le_of_norm_le ht.1 ?_ hdom_k
        filter_upwards with s hs
        have hsT : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
        have hinner_diff : |⟪ΨN N s, ΨN N t⟫_ℝ - ⟪Ψ s, Ψ t⟫_ℝ| ≤ 2 * (M + 1) * (ε / (2 * C)) := by
          have heq : ⟪ΨN N s, ΨN N t⟫_ℝ - ⟪Ψ s, Ψ t⟫_ℝ =
              ⟪ΨN N s - Ψ s, ΨN N t⟫_ℝ + ⟪Ψ s, ΨN N t - Ψ t⟫_ℝ := by
            rw [inner_sub_left, inner_sub_right]; ring
          calc |⟪ΨN N s, ΨN N t⟫_ℝ - ⟪Ψ s, Ψ t⟫_ℝ|
              ≤ |⟪ΨN N s - Ψ s, ΨN N t⟫_ℝ| + |⟪Ψ s, ΨN N t - Ψ t⟫_ℝ| := heq ▸ abs_add_le _ _
            _ ≤ ‖ΨN N s - Ψ s‖ * ‖ΨN N t‖ + ‖Ψ s‖ * ‖ΨN N t - Ψ t‖ :=
                add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
            _ ≤ (ε / (2 * C)) * M + M * (ε / (2 * C)) := by
                gcongr <;> [exact hN₀ N hN s hsT; exact hΨN_bound N ht;
                  exact hM s hsT; exact hN₀ N hN t ht]
            _ ≤ 2 * (M + 1) * (ε / (2 * C)) := by
                nlinarith [show (0 : ℝ) ≤ ε / (2 * C) by positivity]
        rw [← mul_sub, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left hinner_diff (abs_nonneg _)
      have hcomp_s : ∫ s in (0 : ℝ)..t, |k (t - s)| * (2 * (M + 1) * (ε / (2 * C))) =
          (2 * (M + 1) * (ε / (2 * C))) * ∫ u in Set.Ioc 0 t, |k u| := by
        rw [intervalIntegral.integral_mul_const,
          intervalIntegral.integral_comp_sub_left (fun u ↦ |k u|) t]
        simp only [sub_zero, sub_self, intervalIntegral.integral_of_le ht.1]; ring
      have hmono_k : ∫ u in Set.Ioc 0 t, |k u| ≤ Knorm :=
        setIntegral_mono_set hk_abs (Eventually.of_forall fun _ ↦ abs_nonneg _)
          (Set.Ioc_subset_Ioc_right ht.2).eventuallySubset
      calc |∫ s in (0 : ℝ)..t, k (t - s) * ⟪ΨN N s, ΨN N t⟫_ℝ - k (t - s) * ⟪Ψ s, Ψ t⟫_ℝ|
          ≤ ∫ s in (0 : ℝ)..t, |k (t - s)| * (2 * (M + 1) * (ε / (2 * C))) := by
            simpa only [Real.norm_eq_abs] using hnorm_le
        _ ≤ (2 * (M + 1) * (ε / (2 * C))) * Knorm :=
            hcomp_s.le.trans (mul_le_mul_of_nonneg_left hmono_k (by positivity))
    calc dist (IN N) I = |∫ t in (0 : ℝ)..T,
            (∫ s in (0 : ℝ)..t, k (t - s) * ⟪ΨN N s, ΨN N t⟫_ℝ) -
              ∫ s in (0 : ℝ)..t, k (t - s) * ⟪Ψ s, Ψ t⟫_ℝ| := by
          rw [Real.dist_eq, ← intervalIntegral.integral_sub hi_N hi_I]
      _ ≤ ((2 * (M + 1) * (ε / (2 * C))) * Knorm) * |T - 0| := by
          rw [← Real.norm_eq_abs]
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
          rw [Real.norm_eq_abs]
          exact hdiff_in t (Set.Ioc_subset_Icc_self (Set.uIoc_of_le hT.le ▸ ht))
      _ ≤ ((2 * (M + 1) * (ε / (2 * C))) * (Knorm + 1)) * T := by
          rw [sub_zero, abs_of_pos hT]; gcongr; linarith
      _ = ε / 2 := by
          dsimp only [C]
          field_simp [(by positivity : (0 : ℝ) < M + 1), (by positivity : (0 : ℝ) < Knorm + 1),
            hT.ne']
      _ < ε := half_lt_self hε
  exact ge_of_tendsto h_tend (Eventually.of_forall hΨN_nonneg)

/-- Half-line version of `MeasureTheory.IsPositiveTypeKernelOn.integral_inner_nonneg` for
kernels of positive type on $(0, \infty)$. -/
theorem IsPositiveTypeKernel.integral_inner_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {k : ℝ → ℝ} (hk : IsPositiveTypeKernel k) {T : ℝ} (hT : 0 < T)
    {Ψ : ℝ → H} (hΨ : ContinuousOn Ψ (Set.Icc 0 T)) :
    0 ≤ ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, k (t - s) * ⟪Ψ s, Ψ t⟫_ℝ :=
  (hk T hT).integral_inner_nonneg hT hΨ

end HilbertLift

/-! ### 5. Standard Kernels, Fractional Laplace Transform, and Negative Witness -/

section StandardKernelsAndWitnesses

/-- Every nonnegative constant kernel $k(t) = c$ ($c \ge 0$) is of positive type. -/
theorem isPositiveTypeKernel_const {c : ℝ} (hc : 0 ≤ c) :
    IsPositiveTypeKernel (fun _ ↦ c) := by
  have heq : (fun _ : ℝ ↦ c) = c • (fun _ : ℝ ↦ (1 : ℝ)) := by ext; simp
  rw [heq]; exact fun _ hT ↦ (isPositiveTypeKernelOn_const_one hT.le).smul hc

/-- Every nonnegative decaying exponential kernel $k(t) = a e^{-b t}$ ($a \ge 0, b \ge 0$) is of
positive type. -/
theorem isPositiveTypeKernel_exp {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IsPositiveTypeKernel (fun t ↦ a * Real.exp (-b * t)) := by
  have hbase : IsPositiveTypeKernel (fun t ↦ Real.exp (-b * t)) := by
    refine isPositiveTypeKernel_of_halanay
      (k' := fun t ↦ -b * Real.exp (-b * t)) (k'' := fun t ↦ b ^ 2 * Real.exp (-b * t))
      (fun T _ ↦ (by fun_prop : Continuous fun t : ℝ ↦
        Real.exp (-b * t)).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      (by fun_prop)
      (fun t _ ↦ by
        have hlin : HasDerivAt (fun x : ℝ ↦ -b * x) (-b) t := by
          simpa using (hasDerivAt_id t).const_mul (-b)
        convert hlin.exp using 1; ring)
      (fun t _ ↦ by
        have hlin : HasDerivAt (fun x : ℝ ↦ -b * x) (-b) t := by
          simpa using (hasDerivAt_id t).const_mul (-b)
        convert (hlin.exp.const_mul (-b)) using 1; ring)
      (by fun_prop)
      (fun t _ ↦ ⟨(Real.exp_pos _).le,
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) (Real.exp_pos _).le,
        mul_nonneg (sq_nonneg _) (Real.exp_pos _).le⟩)
  exact (show (fun t ↦ a * Real.exp (-b * t)) = a • (fun t ↦ Real.exp (-b * t)) from rfl) ▸
    hbase.smul ha

/-- Every finite nonnegative linear combination of decaying exponential kernels
$\sum_{i = 0}^{m - 1} a_i e^{-b_i t}$ ($a_i \ge 0, b_i \ge 0$) is of positive type. -/
theorem isPositiveTypeKernel_expSum {m : ℕ} {a b : Fin m → ℝ}
    (h : ∀ i, 0 ≤ a i ∧ 0 ≤ b i) :
    IsPositiveTypeKernel (fun t ↦ ∑ i : Fin m, a i * Real.exp (-b i * t)) := by
  have heq : (fun t ↦ ∑ i : Fin m, a i * Real.exp (-b i * t)) =
      ∑ i : Fin m, fun t ↦ a i * Real.exp (-b i * t) := by ext t; simp
  rw [heq]
  exact isPositiveTypeKernel_sum Finset.univ fun i _ ↦ isPositiveTypeKernel_exp (h i).1 (h i).2

/-- Every exponentially-tempered fractional Riemann–Liouville kernel
$k(t) = \Gamma(1 - \alpha)^{-1} t^{-\alpha} e^{-\delta t}$ with $0 < \alpha < 1$ and
$\delta \ge 0$ is of positive type on the half-line. -/
theorem isPositiveTypeKernel_rpow_exp {α δ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hδ : 0 ≤ δ) :
    IsPositiveTypeKernel (fun t ↦ (Real.Gamma (1 - α))⁻¹ * t ^ (-α) * Real.exp (-δ * t)) := by
  let C : ℝ := (Real.Gamma (1 - α))⁻¹
  have hC_pos : 0 < C := inv_pos.mpr (Real.Gamma_pos_of_pos (by linarith))
  refine isPositiveTypeKernel_of_halanay
    (k' := fun t ↦ -C * (α * t ^ (-α - 1) + δ * t ^ (-α)) * Real.exp (-δ * t))
    (k'' := fun t ↦
      C * (α * (α + 1) * t ^ (-α - 2) + 2 * δ * α * t ^ (-α - 1) + δ ^ 2 * t ^ (-α)) *
        Real.exp (-δ * t))
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro T _
    have hrpow : IntervalIntegrable (fun t : ℝ ↦ t ^ (-α)) volume 0 T :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hcont : ContinuousOn (fun t : ℝ ↦ C * Real.exp (-δ * t)) [[(0 : ℝ), T]] := by fun_prop
    exact (hrpow.continuousOn_mul hcont).1.congr_fun
      (fun t _ ↦ by dsimp only [C]; ring) measurableSet_Ioc
  · refine continuousOn_const.mul (continuousOn_id.rpow_const ?_) |>.mul (by fun_prop)
    intro t ht; exact Or.inl ht.ne'
  · intro t ht
    have hd_rpow := Real.hasDerivAt_rpow_const (p := -α) (Or.inl ht.ne')
    have hlin : HasDerivAt (fun x : ℝ ↦ -δ * x) (-δ) t := by
      simpa using (hasDerivAt_id t).const_mul (-δ)
    convert (hd_rpow.const_mul C).mul hlin.exp using 1; ring
  · intro t ht
    have hd1 : HasDerivAt (fun x ↦ x ^ (-α - 1)) ((-α - 1) * t ^ (-α - 2)) t := by
      rw [show (-α - 2 : ℝ) = (-α - 1) - 1 by ring]
      exact Real.hasDerivAt_rpow_const (p := -α - 1) (Or.inl ht.ne')
    have hd2 := Real.hasDerivAt_rpow_const (p := -α) (Or.inl ht.ne')
    have hlin : HasDerivAt (fun x : ℝ ↦ -δ * x) (-δ) t := by
      simpa using (hasDerivAt_id t).const_mul (-δ)
    have hd_pref : HasDerivAt (fun x : ℝ ↦ -C * (α * x ^ (-α - 1) + δ * x ^ (-α)))
        (-C * (α * ((-α - 1) * t ^ (-α - 2)) + δ * ((-α) * t ^ (-α - 1)))) t :=
      ((hd1.const_mul α).fun_add (hd2.const_mul δ)).const_mul (-C)
    convert hd_pref.mul hlin.exp using 1; ring
  · refine (continuousOn_const.mul ?_).mul (by fun_prop)
    refine ((continuousOn_const.mul (continuousOn_id.rpow_const ?_)).add
      (continuousOn_const.mul (continuousOn_id.rpow_const ?_))).add
      (continuousOn_const.mul (continuousOn_id.rpow_const ?_))
    all_goals intro t ht; exact Or.inl ht.ne'
  · intro t ht
    have hr0 : 0 ≤ t ^ (-α) := Real.rpow_nonneg ht.le _
    have hr1 : 0 ≤ t ^ (-α - 1) := Real.rpow_nonneg ht.le _
    have hr2 : 0 ≤ t ^ (-α - 2) := Real.rpow_nonneg ht.le _
    have hexp : 0 ≤ Real.exp (-δ * t) := (Real.exp_pos _).le
    refine ⟨by positivity, ?_, by positivity⟩
    have hsum : 0 ≤ α * t ^ (-α - 1) + δ * t ^ (-α) := by positivity
    nlinarith [mul_nonneg hC_pos.le hsum]

/-- Exact Laplace transform of the fractional Riemann–Liouville kernel: for $\alpha < 1$ and
$s + \delta > 0$ (in particular for $0 < \alpha < 1$ and $\delta \ge 0$),
$\int_0^\infty \Gamma(1 - \alpha)^{-1} t^{-\alpha} e^{-\delta t} e^{-s t}\,dt =
(s + \delta)^{\alpha - 1}$. -/
theorem integral_Ioi_rpow_exp_mul_exp {α δ s : ℝ} (hα : α < 1) (hs : 0 < s + δ) :
    ∫ t in Set.Ioi (0 : ℝ),
        ((Real.Gamma (1 - α))⁻¹ * t ^ (-α) * Real.exp (-δ * t)) * Real.exp (-s * t) =
      (s + δ) ^ (α - 1) := by
  have heq : ∀ t : ℝ,
      ((Real.Gamma (1 - α))⁻¹ * t ^ (-α) * Real.exp (-δ * t)) * Real.exp (-s * t) =
        (Real.Gamma (1 - α))⁻¹ * (t ^ ((1 - α) - 1) * Real.exp (-((s + δ) * t))) := fun t ↦ by
    have hexp : Real.exp (-δ * t) * Real.exp (-s * t) = Real.exp (-((s + δ) * t)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hpow : t ^ (-α) = t ^ ((1 - α) - 1) := by congr 1; ring
    rw [mul_assoc, mul_assoc, hexp, hpow, ← mul_assoc]
  have hG_ne : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  simp_rw [heq]
  rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < 1 - α) hs,
    mul_comm ((1 / (s + δ)) ^ (1 - α)), ← mul_assoc, inv_mul_cancel₀ hG_ne, one_mul, one_div,
    Real.inv_rpow hs.le, ← Real.rpow_neg hs.le]
  congr 1; ring

/-- Sharpness witness: the negative constant kernel $k \equiv -1$ is not of positive type on
$[0, 1]$. -/
theorem not_isPositiveTypeKernelOn_neg_one : ¬ IsPositiveTypeKernelOn (fun _ ↦ -1) 1 := by
  intro hk
  have h := hk.integral_nonneg (ψ := fun _ ↦ (1 : ℝ)) continuousOn_const
  have hval : ∫ t in (0 : ℝ)..1, (1 : ℝ) * ∫ s in (0 : ℝ)..t, (-1 : ℝ) * 1 = -(1 / 2 : ℝ) := by
    have hin : ∀ t : ℝ, (1 : ℝ) * ∫ s in (0 : ℝ)..t, (-1 : ℝ) * 1 = -t := fun t ↦ by simp
    simp_rw [hin]
    rw [intervalIntegral.integral_neg, integral_id]
    norm_num
  rw [hval] at h
  norm_num at h

/-- Sharpness witness: the negative constant kernel $k \equiv -1$ is not of positive type on the
half-line. -/
theorem not_isPositiveTypeKernel_neg_one : ¬ IsPositiveTypeKernel (fun _ ↦ -1) :=
  fun hk ↦ not_isPositiveTypeKernelOn_neg_one (hk 1 zero_lt_one)

end StandardKernelsAndWitnesses

end MeasureTheory
