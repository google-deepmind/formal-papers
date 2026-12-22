/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.HarmonicLayerPotential.Defs
import PaperLib.Analysis.Holder.CkDomainNormal
import PaperLib.Analysis.PDE.SchauderLayerFoundation.ChartGeometry
import PaperLib.Analysis.PDE.SchauderLayerFoundation.ChartSurfaceIntegration
import PaperLib.Analysis.PDE.SchauderLayerFoundation.SingleLayerKernel
import PaperLib.Analysis.PDE.SchauderLayerFoundation.WeaklySingularKernels
import PaperLib.Analysis.PDE.SchauderLayerFoundation.WeaklySingularOps

/-!
# Maue Boundary-Limit Gradient and Hölder Estimates for the Single-Layer Potential

Limiting Maue gradient functional, normal-component evaluations, and uniform `C^{0,α}` Hölder
estimates for the single-layer potential gradient on bounded `C^{1,α}` domains `Ω ⊆ ℝⁿ`
(`n ≥ 3`, `0 < α < 1`), proved under standard Lean axioms.

## Main definitions

* `PaperLib.Analysis.PDE.SchauderLayerFoundation.singleLayerGradLim`:
  limiting Maue gradient functional
  at `z₀ ∈ ∂Ω` with side indicator `cSide`.

## Main results

* `PaperLib.Analysis.PDE.SchauderLayerFoundation.singleLayerGradLim_apply_normal_interior`,
  `PaperLib.Analysis.PDE.SchauderLayerFoundation.singleLayerGradLim_apply_negNormal_exterior`:
  interior and
  exterior normal evaluations of `singleLayerGradLim`.
* `PaperLib.Analysis.PDE.SchauderLayerFoundation`
  `exists_norm_fderiv_singleLayerPotential_sub_gradLim_le`:

  boundary approach estimate between `Dv_Ω[μ](x)` and `singleLayerGradLim`.
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.exists_norm_singleLayerGradLim_sub_le`:
  boundary `C^{0,α}`
  Hölder estimate for `singleLayerGradLim`.
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.exists_norm_fderiv_singleLayerPotential_sub_le`:
  uniform
  interior and exterior `C^{0,α}` gradient Hölder bound for `Dv_Ω[μ]`.

## References

* C. Miranda, *Atti Accad. Naz. Lincei Mem.* (8) 7 (1965), 303–336.
* G. B. Folland, *Introduction to Partial Differential Equations*, 2nd ed., 1995, Ch. 3.
* M. Dalla Riva, M. Lanza de Cristoforis, and P. Musolino,
  *Singularly Perturbed Boundary Value Problems*, 2021.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE.SchauderLayerFoundation

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open HolderPotential TauCeti.PDE
open TauCeti (HolderSpace)
open scoped BigOperators ContDiff ENNReal NNReal RealInnerProductSpace

private abbrev Rn (n : ℕ) := EuclideanSpace ℝ (Fin n)

private abbrev surfM {n : ℕ} (Ω : Set (Rn n)) := euclideanSurfaceMeasure Ω

private abbrev Df (n : ℕ) := fderiv ℝ (laplaceFundamentalSolution n)

private abbrev HS {n : ℕ} (α : ℝ≥0) (Ω : Set (Rn n)) := HolderSpace α (frontier Ω) ℝ

private abbrev Ck1 {n : ℕ} (α : ℝ≥0) (Ω : Set (Rn n)) := IsBoundedCkHolderDomain 1 (α : ℝ) Ω

private def kConst (n : ℕ) : ℝ := ((n : ℝ) * volume.real (ball (0 : Rn n) 1))⁻¹

private lemma kConst_pos {n : ℕ} (hn : 1 ≤ n) : 0 < kConst n :=
  inv_pos.mpr (mul_pos (by exact_mod_cast hn) (TauCeti.volume_real_unitBall_pos n))

private lemma rpow_add_eq {x a b c : ℝ} (hx : 0 < x) (h : a + b = c) : x ^ a * x ^ b = x ^ c := by
  rw [← Real.rpow_add hx, h]

private lemma aemC {A B : Type*} [MeasurableSpace A] [TopologicalSpace B] {σ : Measure A}
    {b : B} : AEStronglyMeasurable (fun _ : A ↦ b) σ := aestronglyMeasurable_const

private lemma tri_nrm {E : Type*} [SeminormedAddCommGroup E] (a b c : E) :
    ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := norm_sub_le_norm_sub_add_norm_sub a b c

section Helpers
variable {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}

private lemma ae_surf {P : Rn n → Prop} (hP : ∀ y ∈ frontier Ω, P y) : ∀ᵐ y ∂(surfM Ω), P y :=
  ae_surface_of_frontier hP

private lemma ae_ne_surf (hn : 2 ≤ n) (hΩ : IsBoundedLipschitzDomain Ω) (p : Rn n) :
    ∀ᵐ y ∂(surfM Ω), y ≠ p := by rw [ae_iff]; simpa using surfaceMeasure_singleton_eq_zero hn hΩ p

private lemma abs_apply_le (μ : HS α Ω) (z : frontier Ω) : |μ z| ≤ ‖μ‖ := by
  simpa [Real.norm_eq_abs] using HolderSpace.norm_apply_le μ z

private lemma abs_sub_le_holder (μ : HS α Ω) (z₁ z₂ : frontier Ω) :
    |μ z₁ - μ z₂| ≤ ‖μ‖ * ‖z₁.val - z₂.val‖ ^ (α : ℝ) := by
  have h := (HolderSpace.holderWith_nnnorm μ).dist_le z₁ z₂
  rwa [Real.dist_eq, Subtype.dist_eq, dist_eq_norm] at h

private lemma ae_extFrontier_bd (μ : HS α Ω) :
    AEStronglyMeasurable (extFrontierFun Ω fun w ↦ μ w) (surfM Ω) ∧
      ∀ᵐ y ∂(surfM Ω), |extFrontierFun Ω (fun w ↦ μ w) y| ≤ ‖μ‖ :=
  ⟨aestronglyMeasurable_extFrontierFun_of_continuous μ.continuous, ae_surf fun y hy ↦ by
    rw [extFrontierFun_of_mem _ hy]; exact abs_apply_le μ ⟨y, hy⟩⟩

private lemma holder_nrm (hn : 3 ≤ n) (hα₁ : (α : ℝ) < 1) (hΩ : Ck1 α Ω) :
    ∃ K_ν : ℝ≥0, HolderOnWith K_ν α (c1OutwardNormal (by omega : 0 < n) Ω) (frontier Ω) :=
  holderOnWith_c1OutwardNormal_of_isBoundedCkHolderDomain hα₁.le hΩ

private lemma glob_rpow (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1) (hΩ : Ck1 α Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Rn n,
      Integrable (fun y ↦ ‖x - y‖ ^ (-((n : ℝ) - 1 - (α : ℝ)))) (surfM Ω) ∧
      ∫ y, ‖x - y‖ ^ (-((n : ℝ) - 1 - (α : ℝ))) ∂(surfM Ω) ≤ C := by
  have h3n : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn; exact integrable_norm_sub_rpow_neg_surfaceMeasure
    (by omega : 2 ≤ n) hΩ.isBoundedLipschitzDomain (by linarith) (by linarith)

private lemma abs_fderiv_laplace_le (hn : 3 ≤ n) (x v : Rn n) :
    |Df n x v| ≤ kConst n * ‖x‖ ^ (1 - (n : ℝ)) * ‖v‖ := by
  rw [← Real.norm_eq_abs]
  refine (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
  by_cases hx : x = 0
  · subst hx; dsimp only [Df]; rw [fderiv_laplaceFundamentalSolution_eq_zero_of_zero (by omega),
      norm_zero]; exact mul_nonneg (kConst_pos (by omega)).le (Real.rpow_nonneg (norm_nonneg _) _)
  · dsimp only [Df]; rw [norm_fderiv_laplaceFundamentalSolution (by omega) hx]; rfl

private lemma aem_fderiv_laplace_arg (hn : 3 ≤ n) (x : Rn n) {v : Rn n → Rn n}
    {σ : Measure (Rn n)} (hv : AEStronglyMeasurable v σ) :
    AEStronglyMeasurable (fun y ↦ Df n (x - y) (v y)) σ := by
  rw [show (fun y ↦ Df n (x - y) (v y)) = fun y ↦ kConst n * ‖x - y‖ ^ (-(n : ℝ)) *
      ⟪x - y, v y⟫_ℝ from funext fun y ↦ fderiv_laplaceFundamentalSolution_apply (by omega) _ _]
  exact (measurable_const.mul ((continuous_const.sub continuous_id).norm.measurable.pow_const
    _)).aestronglyMeasurable.mul (continuous_inner.comp_aestronglyMeasurable
      ((continuous_const.sub continuous_id).aestronglyMeasurable.prodMk hv))

private lemma norm_sub_nrm_le (hn : 3 ≤ n) {K_ν : ℝ≥0}
    (hK_ν : HolderOnWith K_ν α (c1OutwardNormal (by omega : 0 < n) Ω) (frontier Ω)) {y z : Rn n}
    (hy : y ∈ frontier Ω) (hz : z ∈ frontier Ω) :
    ‖c1OutwardNormal (by omega : 0 < n) Ω y - c1OutwardNormal (by omega : 0 < n) Ω z‖ ≤
      (K_ν : ℝ) * ‖z - y‖ ^ (α : ℝ) := by
  have h := hK_ν.dist_le hy hz; rwa [dist_eq_norm, dist_eq_norm, norm_sub_rev y z] at h

private lemma abs_one_sub_inner_nrm_le (hn : 3 ≤ n) (hΩ : Ck1 α Ω) {K_ν : ℝ≥0}
    (hK_ν : HolderOnWith K_ν α (c1OutwardNormal (by omega : 0 < n) Ω) (frontier Ω)) {y z : Rn n}
    (hy : y ∈ frontier Ω) (hz : z ∈ frontier Ω) :
    |1 - ⟪c1OutwardNormal (by omega : 0 < n) Ω y, c1OutwardNormal (by omega : 0 < n) Ω z⟫_ℝ| ≤
      (K_ν : ℝ) * ‖z - y‖ ^ (α : ℝ) := by
  have hC1 := isC1Domain_of_isBoundedCkHolderDomain hΩ
  let ν := c1OutwardNormal (by omega : 0 < n) Ω
  have hνy : ‖ν y‖ = 1 := norm_c1OutwardNormal hC1 hy
  have hνz : ‖ν z‖ = 1 := norm_c1OutwardNormal hC1 hz
  have hsq : ‖ν y - ν z‖ ^ 2 = 2 * (1 - ⟪ν y, ν z⟫_ℝ) := by rw [norm_sub_sq_real, hνy, hνz]; ring
  have h2 : ‖ν y - ν z‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [hνy, hνz]; norm_num)
  rw [abs_of_nonneg (by nlinarith [sq_nonneg ‖ν y - ν z‖])]
  exact (by nlinarith [norm_nonneg (ν y - ν z), h2] : 1 - ⟪ν y, ν z⟫_ℝ ≤ ‖ν y - ν z‖).trans
    (norm_sub_nrm_le hn hK_ν hy hz)

private lemma aem_one_sub_inner_nrm (hn : 3 ≤ n) (hΩ : Ck1 α Ω) (z : Rn n) :
    AEStronglyMeasurable (fun y ↦ 1 - ⟪c1OutwardNormal (by omega : 0 < n) Ω y,
      c1OutwardNormal (by omega : 0 < n) Ω z⟫_ℝ) (surfM Ω) :=
  aemC.sub (continuous_inner.comp_aestronglyMeasurable
    ((aestronglyMeasurable_c1OutwardNormal hΩ).prodMk aemC))

private lemma aem_inner_nrm_diff (hn : 3 ≤ n) (hΩ : Ck1 α Ω) (z v : Rn n) :
    AEStronglyMeasurable (fun y ↦ ⟪c1OutwardNormal (by omega : 0 < n) Ω y -
      c1OutwardNormal (by omega : 0 < n) Ω z, v⟫_ℝ) (surfM Ω) :=
  continuous_inner.comp_aestronglyMeasurable (((aestronglyMeasurable_c1OutwardNormal hΩ).sub
    aemC).prodMk aemC)

private lemma term2_bd (μ : HS α Ω) (z : frontier Ω) (w : Rn n) {y : Rn n} (hy : y ∈ frontier Ω) :
    |extFrontierFun Ω (fun u ↦ μ u) y - μ z| * ‖w‖ ≤ (‖μ‖ * ‖w‖) * ‖z.val - y‖ ^ (α : ℝ) := by
  rw [extFrontierFun_of_mem _ hy, norm_sub_rev z.val y]
  exact (mul_le_mul_of_nonneg_right (abs_sub_le_holder μ ⟨y, hy⟩ z) (norm_nonneg w)).trans_eq
    (by ring)

private lemma term3_bd (hn : 3 ≤ n) {K_ν : ℝ≥0}
    (hK_ν : HolderOnWith K_ν α (c1OutwardNormal (by omega : 0 < n) Ω) (frontier Ω)) (z : frontier Ω)
    {y : Rn n} (hy : y ∈ frontier Ω) :
    |(1 : ℝ)| * ‖c1OutwardNormal (by omega : 0 < n) Ω z.val -
      c1OutwardNormal (by omega : 0 < n) Ω y‖ ≤ (K_ν : ℝ) * ‖z.val - y‖ ^ (α : ℝ) := by
  rw [abs_one, one_mul, norm_sub_rev]; exact norm_sub_nrm_le hn hK_ν hy z.property

private lemma term4_bd (hn : 3 ≤ n) (hΩ : Ck1 α Ω) {K_ν : ℝ≥0}
    (hK_ν : HolderOnWith K_ν α (c1OutwardNormal (by omega : 0 < n) Ω) (frontier Ω)) (z : frontier Ω)
    (v : Rn n) {y : Rn n} (hy : y ∈ frontier Ω) :
    |1 - ⟪c1OutwardNormal (by omega : 0 < n) Ω y, c1OutwardNormal (by omega : 0 < n) Ω z.val⟫_ℝ| *
      ‖v‖ ≤ ((K_ν : ℝ) * ‖v‖) * ‖z.val - y‖ ^ (α : ℝ) :=
  (mul_le_mul_of_nonneg_right (abs_one_sub_inner_nrm_le hn hΩ hK_ν hy z.property)
    (norm_nonneg v)).trans_eq (by ring)

private lemma term5_bd (hn : 3 ≤ n) (hΩ : Ck1 α Ω) {K_ν : ℝ≥0}
    (hK_ν : HolderOnWith K_ν α (c1OutwardNormal (by omega : 0 < n) Ω) (frontier Ω)) (z : frontier Ω)
    (v : Rn n) {y : Rn n} (hy : y ∈ frontier Ω) :
    |⟪c1OutwardNormal (by omega : 0 < n) Ω y - c1OutwardNormal (by omega : 0 < n) Ω z.val, v⟫_ℝ| *
      ‖c1OutwardNormal (by omega : 0 < n) Ω z.val‖ ≤ ((K_ν : ℝ) * ‖v‖) * ‖z.val - y‖ ^ (α : ℝ) := by
  rw [norm_c1OutwardNormal (isC1Domain_of_isBoundedCkHolderDomain hΩ) z.property, mul_one]
  exact ((abs_real_inner_le_norm _ v).trans (mul_le_mul_of_nonneg_right
    (norm_sub_nrm_le hn hK_ν hy z.property) (norm_nonneg v))).trans_eq (by ring)

private lemma inner_nrm_diff_le (hn : 3 ≤ n) {K_ν : ℝ≥0}
    (hK_ν : HolderOnWith K_ν α (c1OutwardNormal (by omega : 0 < n) Ω) (frontier Ω))
    (z₁ z₂ : frontier Ω) (w₀ : Rn n) :
    |⟪w₀, c1OutwardNormal (by omega : 0 < n) Ω z₁.val⟫_ℝ -
        ⟪w₀, c1OutwardNormal (by omega : 0 < n) Ω z₂.val⟫_ℝ| ≤
      (K_ν : ℝ) * ‖w₀‖ * ‖z₁.val - z₂.val‖ ^ (α : ℝ) := by
  rw [← inner_sub_right]; have h := norm_sub_nrm_le hn hK_ν z₁.property z₂.property
  rw [norm_sub_rev z₂.val z₁.val] at h
  exact (abs_real_inner_le_norm w₀ _).trans ((mul_le_mul_of_nonneg_left h (norm_nonneg w₀)).trans_eq
    (by ring))

private lemma mul_inner_nrm_diff_le (hn : 3 ≤ n) (hΩ : Ck1 α Ω) {K_ν : ℝ≥0}
    (hK_ν : HolderOnWith K_ν α (c1OutwardNormal (by omega : 0 < n) Ω) (frontier Ω)) (μ : HS α Ω)
    (z₁ z₂ : frontier Ω) (w₀ : Rn n) :
    let ν := c1OutwardNormal (by omega : 0 < n) Ω
    |μ z₁ * ⟪w₀, ν z₁.val⟫_ℝ - μ z₂ * ⟪w₀, ν z₂.val⟫_ℝ| ≤
      (1 + (K_ν : ℝ)) * ‖μ‖ * ‖w₀‖ * ‖z₁.val - z₂.val‖ ^ (α : ℝ) := by
  intro ν; have hc1 : |⟪w₀, ν z₁.val⟫_ℝ| ≤ ‖w₀‖ := (abs_real_inner_le_norm w₀ (ν z₁.val)).trans_eq
    (by rw [norm_c1OutwardNormal (isC1Domain_of_isBoundedCkHolderDomain hΩ) z₁.property, mul_one])
  rw [show μ z₁ * ⟪w₀, ν z₁.val⟫_ℝ - μ z₂ * ⟪w₀, ν z₂.val⟫_ℝ =
    (μ z₁ - μ z₂) * ⟪w₀, ν z₁.val⟫_ℝ + μ z₂ * (⟪w₀, ν z₁.val⟫_ℝ - ⟪w₀, ν z₂.val⟫_ℝ) by ring]
  exact ((abs_add_le _ _).trans (add_le_add ((abs_mul _ _).trans_le (mul_le_mul
    (abs_sub_le_holder μ z₁ z₂) hc1 (abs_nonneg _) (by positivity))) ((abs_mul _ _).trans_le
      (mul_le_mul (abs_apply_le μ z₂) (inner_nrm_diff_le hn hK_ν z₁ z₂ w₀) (abs_nonneg _)
        (norm_nonneg _))))).trans_eq (by ring)

private lemma exists_closest_frontier (hΩ : Ck1 α Ω) (x : Rn n) :
    ∃ z₀ : frontier Ω, ∀ y ∈ frontier Ω, ‖x - z₀.val‖ ≤ ‖x - y‖ := by
  have hcpt :=
    hΩ.isBounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hne : (frontier Ω).Nonempty := by
    have hp := euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain
      hΩ.isBoundedLipschitzDomain hΩ.nonempty
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h; simp [h] at hp
  obtain ⟨z₀, hz₀, hmin⟩ :=
    hcpt.exists_isMinOn hne (continuous_const.dist continuous_id).continuousOn
  exact ⟨⟨z₀, hz₀⟩, fun y hy ↦ by
    have h := hmin hy; change dist x z₀ ≤ dist x y at h; rwa [dist_eq_norm, dist_eq_norm] at h⟩

private lemma ae_mul_fderiv_rpow_bd (hn : 3 ≤ n) {σ : Measure (Rn n)} (z : Rn n) (M_α : ℝ)
    {a : Rn n → ℝ} {v : Rn n → Rn n} (hne : ∀ᵐ y ∂σ, y ≠ z)
    (hbd : ∀ᵐ y ∂σ, |a y| * ‖v y‖ ≤ M_α * ‖z - y‖ ^ (α : ℝ)) :
    ∀ᵐ y ∂σ, |a y * Df n (z - y) (v y)| ≤
      (kConst n * M_α) * ‖z - y‖ ^ (-((n : ℝ) - 1 - (α : ℝ))) := by
  have hc := kConst_pos (by omega : 1 ≤ n); filter_upwards [hbd, hne] with y hy hy_ne; rw [abs_mul]
  have h1 := (mul_le_mul_of_nonneg_left (abs_fderiv_laplace_le hn (z - y) (v y))
    (abs_nonneg _)).trans_eq (by ring : _ = kConst n * ‖z - y‖ ^ (1 - (n : ℝ)) * (|a y| * ‖v y‖))
  have hp := rpow_add_eq (norm_pos_iff.mpr (sub_ne_zero.mpr hy_ne.symm))
    (by ring : (1 - (n : ℝ)) + (α : ℝ) = -((n : ℝ) - 1 - (α : ℝ)))
  exact (h1.trans (mul_le_mul_of_nonneg_left hy (mul_nonneg hc.le
    (Real.rpow_nonneg (norm_nonneg _) _)))).trans_eq (by linear_combination (kConst n * M_α) * hp)

private lemma int_mul_fderiv_notMem (hn : 3 ≤ n) (hΩ : Ck1 α Ω) {x : Rn n} (hx_fr : x ∉ frontier Ω)
    (M₀ : ℝ) {a : Rn n → ℝ} {v : Rn n → Rn n} (ha_m : AEStronglyMeasurable a (surfM Ω))
    (hv_m : AEStronglyMeasurable v (surfM Ω)) (hbd0 : ∀ᵐ y ∂(surfM Ω), |a y| * ‖v y‖ ≤ M₀) :
    Integrable (fun y ↦ a y * Df n (x - y) (v y)) (surfM Ω) := by
  refine Integrable.mono' ((integrable_fderiv_laplaceFundamentalSolution_of_notMem_frontier hn hΩ
    hx_fr).norm.const_mul M₀) (ha_m.mul (aem_fderiv_laplace_arg hn x hv_m)) ?_
  filter_upwards [hbd0] with y hy; rw [Real.norm_eq_abs, abs_mul]
  exact ((mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).symm.trans_le
    (ContinuousLinearMap.le_opNorm _ _)) (abs_nonneg _)).trans_eq (by ring)).trans
    (mul_le_mul_of_nonneg_right hy (norm_nonneg _))

private lemma intOn_setInt_mul_fderiv_le (hn : 3 ≤ n) (hΩ : Ck1 α Ω) (x : Rn n) (S : Set (Rn n))
    (C_glob M_T : ℝ) (hM_T : 0 ≤ M_T)
    (hglob : Integrable (fun y ↦ ‖x - y‖ ^ (-((n : ℝ) - 1 - (α : ℝ)))) (surfM Ω) ∧
      ∫ y, ‖x - y‖ ^ (-((n : ℝ) - 1 - (α : ℝ))) ∂(surfM Ω) ≤ C_glob)
    {a : Rn n → ℝ} {v : Rn n → Rn n} (ha_m : AEStronglyMeasurable a (surfM Ω))
    (hv_m : AEStronglyMeasurable v (surfM Ω))
    (hbd : ∀ᵐ y ∂((surfM Ω).restrict S), |a y| * ‖v y‖ ≤ M_T * ‖x - y‖ ^ (α : ℝ)) :
    IntegrableOn (fun y ↦ a y * Df n (x - y) (v y)) S (surfM Ω) ∧
      |∫ y in S, a y * Df n (x - y) (v y) ∂(surfM Ω)| ≤ kConst n * M_T * C_glob := by
  have hc := kConst_pos (by omega : 1 ≤ n); have hae := ae_mul_fderiv_rpow_bd (α := α) hn x M_T
    (ae_restrict_of_ae (ae_ne_surf (by omega) hΩ.isBoundedLipschitzDomain x)) hbd
  have hint := Integrable.mono' (hglob.1.integrableOn.const_mul (kConst n * M_T))
    ((ha_m.mul (aem_fderiv_laplace_arg hn x hv_m)).restrict)
    (hae.mono fun y hy ↦ by rwa [Real.norm_eq_abs])
  exact ⟨hint, (abs_setIntegral_mono_rpow (M_T := C_glob) (mul_nonneg hc.le hM_T) (subset_univ S)
    hglob.1.integrableOn (by rw [setIntegral_univ]; exact hglob.2) hint hae).trans_eq (by ring)⟩

private lemma int_abs_int_mul_fderiv_le (hn : 3 ≤ n) (hΩ : Ck1 α Ω) (z₀ : Rn n) (C_glob M_α : ℝ)
    (hM_α : 0 ≤ M_α)
    (hglob : Integrable (fun y ↦ ‖z₀ - y‖ ^ (-((n : ℝ) - 1 - (α : ℝ)))) (surfM Ω) ∧
      ∫ y, ‖z₀ - y‖ ^ (-((n : ℝ) - 1 - (α : ℝ))) ∂(surfM Ω) ≤ C_glob)
    {a : Rn n → ℝ} {v : Rn n → Rn n} (ha_m : AEStronglyMeasurable a (surfM Ω))
    (hv_m : AEStronglyMeasurable v (surfM Ω))
    (hbd : ∀ᵐ y ∂(surfM Ω), |a y| * ‖v y‖ ≤ M_α * ‖z₀ - y‖ ^ (α : ℝ)) :
    Integrable (fun y ↦ a y * Df n (z₀ - y) (v y)) (surfM Ω) ∧
      |∫ y, a y * Df n (z₀ - y) (v y) ∂(surfM Ω)| ≤ kConst n * M_α * C_glob := by
  have h := intOn_setInt_mul_fderiv_le hn hΩ z₀ univ C_glob M_α hM_α hglob ha_m hv_m
    (by rwa [Measure.restrict_univ])
  have h2 := h.2; rw [setIntegral_univ] at h2; exact ⟨integrableOn_univ.mp h.1, h2⟩

private lemma abs_setInt_compl_fderiv_diff_le (hn : 3 ≤ n) (hΩ : Ck1 α Ω) {x₁ p : Rn n}
    (r C_ext C_df M_α : ℝ) (hr : 0 < r) (hM_α : 0 ≤ M_α) (hC_df : 0 < C_df)
    (hext : IntegrableOn (fun y ↦ ‖p - y‖ ^ (-((n : ℝ) - (α : ℝ)))) (ball p (2 * r))ᶜ (surfM Ω) ∧
      ∫ y in (ball p (2 * r))ᶜ, ‖p - y‖ ^ (-((n : ℝ) - (α : ℝ))) ∂(surfM Ω) ≤
        C_ext * (2 * r) ^ ((n : ℝ) - 1 - ((n : ℝ) - (α : ℝ))))
    (hdf : ∀ x₁ x₂ y : Rn n, 2 * ‖x₁ - x₂‖ ≤ ‖x₂ - y‖ →
      ‖Df n (x₁ - y) - Df n (x₂ - y)‖ ≤ C_df * ‖x₁ - x₂‖ * ‖x₂ - y‖ ^ (-(n : ℝ)))
    (hx₁p : ‖x₁ - p‖ ≤ r) {a : Rn n → ℝ} {v : Rn n → Rn n}
    (ha_bd : ∀ᵐ y ∂(surfM Ω), |a y| * ‖v y‖ ≤ M_α * ‖p - y‖ ^ (α : ℝ))
    (hdiff_int : IntegrableOn (fun y ↦ a y * (Df n (x₁ - y) (v y) - Df n (p - y) (v y)))
      (ball p (2 * r))ᶜ (surfM Ω)) :
    |∫ y in (ball p (2 * r))ᶜ, a y * (Df n (x₁ - y) (v y) - Df n (p - y) (v y)) ∂(surfM Ω)| ≤
      C_df * M_α * C_ext * (2 : ℝ) ^ ((α : ℝ) - 1) * r ^ (α : ℝ) := by
  refine abs_setIntegral_compl_ball_rpow_le hr (mul_nonneg hC_df.le hM_α) hext hdiff_int ?_
  rw [ae_restrict_iff' measurableSet_ball.compl]
  filter_upwards [ha_bd, ae_ne_surf (by omega) hΩ.isBoundedLipschitzDomain p] with y hy hy_ne hyS
  rw [mem_compl_iff, mem_ball, not_lt, dist_eq_norm, norm_sub_rev] at hyS
  have hdf1 : |(Df n (x₁ - y) - Df n (p - y)) (v y)| ≤ C_df * r * ‖p - y‖ ^ (-(n : ℝ)) * ‖v y‖ :=
    (Real.norm_eq_abs _).symm.trans_le ((ContinuousLinearMap.le_opNorm _ (v y)).trans
      (mul_le_mul_of_nonneg_right ((hdf x₁ p y (by linarith)).trans (by gcongr)) (norm_nonneg _)))
  have hpow := rpow_add_eq (norm_pos_iff.mpr (sub_ne_zero.mpr hy_ne.symm))
    (by ring : -(n : ℝ) + (α : ℝ) = -((n : ℝ) - (α : ℝ)))
  rw [abs_mul, ← sub_apply]; have h2 := (mul_le_mul_of_nonneg_left hdf1
    (abs_nonneg _)).trans_eq (by ring : |a y| * (C_df * r * ‖p - y‖ ^ (-(n : ℝ)) * ‖v y‖) =
      (|a y| * ‖v y‖) * (C_df * r * ‖p - y‖ ^ (-(n : ℝ))))
  exact (h2.trans (mul_le_mul_of_nonneg_right hy (by positivity))).trans_eq
    (by linear_combination (C_df * M_α * r) * hpow)

private def maueFour (hn : 3 ≤ n) (Ω : Set (Rn n)) (μ_ext : Rn n → ℝ) (μ₀ : ℝ) (z₀ w₀ : Rn n)
    (F : Rn n → (Rn n →L[ℝ] ℝ)) : ℝ :=
  let ν := c1OutwardNormal (by omega : 0 < n) Ω; let σ := surfM Ω
  let c := ⟪w₀, ν z₀⟫_ℝ; let wT := w₀ - c • ν z₀
  ∫ y, F y w₀ * (μ_ext y - μ₀) ∂σ + μ₀ * c * ∫ y, F y (ν z₀ - ν y) ∂σ +
    μ₀ * ∫ y, (1 - ⟪ν y, ν z₀⟫_ℝ) * F y wT ∂σ + μ₀ * ∫ y, ⟪ν y - ν z₀, wT⟫_ℝ * F y (ν z₀) ∂σ

private lemma abs_maueFour_diff_le_of_step (hn : 3 ≤ n) (hΩ : Ck1 α Ω) {K_ν : ℝ≥0}
    (hK_ν : HolderOnWith K_ν α (c1OutwardNormal (by omega : 0 < n) Ω) (frontier Ω)) (μ : HS α Ω)
    (z₀ : frontier Ω) (w₀ : Rn n) (D : ℝ) (hD : 0 ≤ D) (F₁ F₂ : Rn n → (Rn n →L[ℝ] ℝ))
    (hstep : ∀ (M₀ M_α : ℝ) {a : Rn n → ℝ} {v : Rn n → Rn n}, 0 ≤ M₀ → 0 ≤ M_α →
      AEStronglyMeasurable a (surfM Ω) → AEStronglyMeasurable v (surfM Ω) →
      (∀ᵐ y ∂(surfM Ω), |a y| * ‖v y‖ ≤ M₀) →
      (∀ y ∈ frontier Ω, |a y| * ‖v y‖ ≤ M_α * ‖z₀.val - y‖ ^ (α : ℝ)) →
      |∫ y, a y * F₁ y (v y) ∂(surfM Ω) - ∫ y, a y * F₂ y (v y) ∂(surfM Ω)| ≤ M_α * D) :
    |maueFour hn Ω (extFrontierFun Ω fun w ↦ μ w) (μ z₀) z₀.val w₀ F₁ -
        maueFour hn Ω (extFrontierFun Ω fun w ↦ μ w) (μ z₀) z₀.val w₀ F₂| ≤
      (1 + 5 * (K_ν : ℝ)) * D * ‖μ‖ * ‖w₀‖ := by
  have hC1 := isC1Domain_of_isBoundedCkHolderDomain hΩ
  let ν := c1OutwardNormal (by omega : 0 < n) Ω
  let σ := surfM Ω; let c := ⟪w₀, ν z₀.val⟫_ℝ; let wT := w₀ - c • ν z₀.val
  let μ_ext := extFrontierFun Ω fun w ↦ μ w; have hν_m := aestronglyMeasurable_c1OutwardNormal hΩ
  have hνz : ‖ν z₀.val‖ = 1 := norm_c1OutwardNormal hC1 z₀.property; have hμ₀ := abs_apply_le μ z₀
  have hc_bd : |c| ≤ ‖w₀‖ := (abs_real_inner_le_norm w₀ (ν z₀.val)).trans_eq (by rw [hνz, mul_one])
  have hwT_bd : ‖wT‖ ≤ 2 * ‖w₀‖ :=
    (norm_sub_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs, hνz, mul_one]; linarith)
  have ht2 : |∫ y, F₁ y w₀ * (μ_ext y - μ z₀) ∂σ - ∫ y, F₂ y w₀ * (μ_ext y - μ z₀) ∂σ| ≤
      D * ‖μ‖ * ‖w₀‖ := by
    have hi := hstep (2 * ‖μ‖ * ‖w₀‖) (‖μ‖ * ‖w₀‖) (by positivity) (by positivity)
      ((ae_extFrontier_bd μ).1.sub aemC) aemC (by
        filter_upwards [(ae_extFrontier_bd μ).2] with y hy
        exact (mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add hy hμ₀))
          (norm_nonneg w₀)).trans_eq (by ring)) (fun _ hy ↦ term2_bd μ z₀ w₀ hy)
    simp_rw [mul_comm (F₁ _ w₀), mul_comm (F₂ _ w₀)]; exact hi.trans_eq (by ring)
  have ht3 : |μ z₀ * c * ∫ y, F₁ y (ν z₀.val - ν y) ∂σ -
      μ z₀ * c * ∫ y, F₂ y (ν z₀.val - ν y) ∂σ| ≤ (K_ν : ℝ) * D * ‖μ‖ * ‖w₀‖ := by
    have hi := hstep 2 K_ν zero_le_two K_ν.coe_nonneg aemC (v := fun y ↦ ν z₀.val - ν y)
      (aemC.sub hν_m) (ae_surf fun y hy ↦ by
        rw [abs_one, one_mul]
        exact (norm_sub_le _ _).trans
          (by rw [hνz, show ‖ν y‖ = 1 from norm_c1OutwardNormal hC1 hy]; norm_num))
      (fun _ hy ↦ term3_bd hn hK_ν z₀ hy)
    simp only [one_mul] at hi; rw [← mul_sub, abs_mul, abs_mul]
    exact (mul_le_mul (mul_le_mul hμ₀ hc_bd (abs_nonneg _) (norm_nonneg _)) hi (abs_nonneg _)
      (by positivity)).trans_eq (by ring)
  have hmul_wT : ∀ {a : Rn n → ℝ} {v : Rn n → Rn n}, AEStronglyMeasurable a σ →
      AEStronglyMeasurable v σ → (∀ᵐ y ∂σ, |a y| * ‖v y‖ ≤ 2 * ‖wT‖) →
      (∀ y ∈ frontier Ω, |a y| * ‖v y‖ ≤ (K_ν : ℝ) * ‖wT‖ * ‖z₀.val - y‖ ^ (α : ℝ)) →
      |μ z₀ * ∫ y, a y * F₁ y (v y) ∂σ - μ z₀ * ∫ y, a y * F₂ y (v y) ∂σ| ≤
        2 * (K_ν : ℝ) * D * ‖μ‖ * ‖w₀‖ := fun {a v} ha hv hb0 hb ↦ by
    have hi := hstep (2 * ‖wT‖) ((K_ν : ℝ) * ‖wT‖) (by positivity) (by positivity) ha hv hb0 hb
    rw [← mul_sub, abs_mul]; exact ((mul_le_mul hμ₀ hi (abs_nonneg _) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwT_bd
        K_ν.coe_nonneg) hD) (norm_nonneg _))).trans_eq (by ring)
  have ht4 := hmul_wT (aem_one_sub_inner_nrm hn hΩ z₀.val) aemC (ae_surf fun y hy ↦
    mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by
      have := abs_real_inner_le_norm (ν y) (ν z₀.val)
      rw [show ‖ν y‖ = 1 from norm_c1OutwardNormal hC1 hy, hνz, mul_one, abs_one] at *; linarith))
      (norm_nonneg wT)) (fun _ hy ↦ term4_bd hn hΩ hK_ν z₀ wT hy)
  have ht5 := hmul_wT (a :=
      fun y ↦ ⟪ν y - ν z₀.val, wT⟫_ℝ) (aem_inner_nrm_diff hn hΩ z₀.val wT) aemC
    (ae_surf fun y hy ↦ by
      rw [hνz, mul_one]
      exact (abs_real_inner_le_norm _ wT).trans (mul_le_mul_of_nonneg_right
        ((norm_sub_le _ _).trans
          (by rw [show ‖ν y‖ = 1 from norm_c1OutwardNormal hC1 hy, hνz]; norm_num))
        (norm_nonneg wT)))
    (fun _ hy ↦ term5_bd hn hΩ hK_ν z₀ wT hy)
  dsimp only [maueFour]; rw [show ∀ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℝ, (a₁ + a₂ + a₃ + a₄) -
      (b₁ + b₂ + b₃ + b₄) = (a₁ - b₁) + (a₂ - b₂) + (a₃ - b₃) + (a₄ - b₄)
    from fun _ _ _ _ _ _ _ _ ↦ by ring]
  exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ht2 ht3)) ht4)) ht5)).trans_eq (by ring)

end Helpers

section SingleLayerLimit
section
variable {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}

private lemma term_int_of_holder (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : Ck1 α Ω) (z₀ : frontier Ω) (M_α : ℝ) (hM_α : 0 ≤ M_α) {a : Rn n → ℝ} {v : Rn n → Rn n}
    (ha_m : AEStronglyMeasurable a (surfM Ω)) (hv_m : AEStronglyMeasurable v (surfM Ω))
    (hbd : ∀ y ∈ frontier Ω, |a y| * ‖v y‖ ≤ M_α * ‖z₀.val - y‖ ^ (α : ℝ)) :
    Integrable (fun y ↦ a y * Df n (z₀.val - y) (v y)) (surfM Ω) := by
  obtain ⟨C_g, _, hglob⟩ := glob_rpow hn hα₀ hα₁ hΩ
  exact (int_abs_int_mul_fderiv_le hn hΩ z₀.val C_g M_α hM_α (hglob z₀.val) ha_m hv_m
      (ae_surf hbd)).1

private lemma term4_int (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1) (hΩ : Ck1 α Ω)
    (z₀ : frontier Ω) (v : Rn n) :
    Integrable (fun y ↦ (1 - ⟪c1OutwardNormal (by omega : 0 < n) Ω y,
        c1OutwardNormal (by omega : 0 < n) Ω z₀.val⟫_ℝ) * Df n (z₀.val - y) v) (surfM Ω) := by
  obtain ⟨K_ν, hK_ν⟩ := holder_nrm hn hα₁ hΩ; exact term_int_of_holder hn hα₀ hα₁ hΩ z₀
    ((K_ν : ℝ) * ‖v‖) (by positivity) (aem_one_sub_inner_nrm hn hΩ z₀.val) aemC
    fun _ hy ↦ term4_bd hn hΩ hK_ν z₀ v hy

private lemma term5_int (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1) (hΩ : Ck1 α Ω)
    (z₀ : frontier Ω) (v : Rn n) :
    Integrable (fun y ↦ ⟪c1OutwardNormal (by omega : 0 < n) Ω y -
        c1OutwardNormal (by omega : 0 < n) Ω z₀.val, v⟫_ℝ *
      Df n (z₀.val - y) (c1OutwardNormal (by omega : 0 < n) Ω z₀.val)) (surfM Ω) := by
  obtain ⟨K_ν, hK_ν⟩ := holder_nrm hn hα₁ hΩ; exact term_int_of_holder hn hα₀ hα₁ hΩ z₀
    ((K_ν : ℝ) * ‖v‖) (by positivity) (aem_inner_nrm_diff hn hΩ z₀.val v) aemC
    fun _ hy ↦ term5_bd hn hΩ hK_ν z₀ v hy

private def singleLayerGradLimFun (hn : 3 ≤ n) (cSide : ℝ) (μ : HS α Ω) (z₀ : frontier Ω)
    (w₀ : Rn n) : ℝ :=
  -(μ z₀ * ⟪w₀, c1OutwardNormal (by omega : 0 < n) Ω z₀.val⟫_ℝ) * cSide +
    maueFour hn Ω (extFrontierFun Ω fun w ↦ μ w) (μ z₀) z₀.val w₀ (fun y ↦ Df n (z₀.val - y))

private lemma singleLayerGradLimFun_bound (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : Ck1 α Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ (cSide : ℝ) (μ : HS α Ω) (z₀ : frontier Ω) (w₀ : Rn n),
      |singleLayerGradLimFun hn cSide μ z₀ w₀| ≤ (|cSide| + C) * ‖μ‖ * ‖w₀‖ := by
  have hc := kConst_pos (by omega : 1 ≤ n); have hC1 := isC1Domain_of_isBoundedCkHolderDomain hΩ
  obtain ⟨K_ν, hK_ν⟩ := holder_nrm hn hα₁ hΩ
  obtain ⟨C_glob, hC_glob, hglob⟩ := glob_rpow hn hα₀ hα₁ hΩ
  let C := (1 + 5 * (K_ν : ℝ)) * (kConst n * C_glob) + 1
  refine ⟨C, by positivity, fun cSide μ z₀ w₀ ↦ ?_⟩
  have hc_bd : |⟪w₀, c1OutwardNormal (by omega : 0 < n) Ω z₀.val⟫_ℝ| ≤ ‖w₀‖ :=
    (abs_real_inner_le_norm _ _).trans_eq (by rw [norm_c1OutwardNormal hC1 z₀.property, mul_one])
  have h1 : |-(μ z₀ * ⟪w₀, c1OutwardNormal (by omega : 0 < n) Ω z₀.val⟫_ℝ) * cSide| ≤
      |cSide| * ‖μ‖ * ‖w₀‖ := by
    rw [abs_mul, abs_neg, abs_mul]; exact (mul_le_mul (mul_le_mul (abs_apply_le μ z₀) hc_bd
      (abs_nonneg _) (norm_nonneg _)) le_rfl (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hrest := abs_maueFour_diff_le_of_step hn hΩ hK_ν μ z₀ w₀ (kConst n * C_glob) (by positivity)
    (fun y ↦ Df n (z₀.val - y)) (fun _ ↦ 0) fun _ M_α _ _ _ hM_α ha_m hv_m _ hbd ↦ by
      simp only [zero_apply, mul_zero, integral_zero, sub_zero]; exact (int_abs_int_mul_fderiv_le hn
        hΩ z₀.val C_glob M_α hM_α (hglob z₀.val) ha_m hv_m (ae_surf hbd)).2.trans_eq (by ring)
  have hz4 : maueFour hn Ω (extFrontierFun Ω fun w ↦ μ w) (μ z₀) z₀.val w₀ (fun _ ↦ 0) = 0 := by
    simp [maueFour]
  rw [hz4, sub_zero] at hrest; dsimp only [singleLayerGradLimFun]
  have hle : (1 + 5 * (K_ν : ℝ)) * (kConst n * C_glob) ≤ C := by dsimp only [C]; linarith
  have hnn : 0 ≤ ‖μ‖ * ‖w₀‖ := by positivity
  exact ((abs_add_le _ _).trans (add_le_add h1 hrest)).trans (by nlinarith [hle, hnn])

end

/-- **Limiting Maue Gradient Functional** of the single-layer potential `v_Ω[μ]` at `z₀ ∈ ∂Ω`
with side indicator `cSide` (`cSide = 1` from `Ω`, `cSide = 0` from `(closure Ω)ᶜ`). -/
def singleLayerGradLim {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n)
    (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1) (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (cSide : ℝ) (μ : HolderSpace α (frontier Ω) ℝ) (z₀ : frontier Ω) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  let hbd := (singleLayerGradLimFun_bound hn hα₀ hα₁ hΩ).choose_spec
  let C := (|cSide| + (singleLayerGradLimFun_bound hn hα₀ hα₁ hΩ).choose) * ‖μ‖
  LinearMap.mkContinuous
    { toFun := singleLayerGradLimFun hn cSide μ z₀
      map_add' := fun w₁ w₂ ↦ by
        let ν := c1OutwardNormal (by omega : 0 < n) Ω
        let wT₁ := w₁ - ⟪w₁, ν z₀.val⟫_ℝ • ν z₀.val; let wT₂ := w₂ - ⟪w₂, ν z₀.val⟫_ℝ • ν z₀.val
        have hwT : (w₁ + w₂) - ⟪w₁ + w₂, ν z₀.val⟫_ℝ • ν z₀.val = wT₁ + wT₂ := by
          rw [inner_add_left]; dsimp only [wT₁, wT₂]; rw [add_smul]; abel
        have ht2 : ∀ w, Integrable (fun y ↦ Df n (z₀.val - y) w *
            (extFrontierFun Ω (fun u ↦ μ u) y - μ z₀)) (surfM Ω) := fun w ↦ by
          simp_rw [mul_comm (Df n (z₀.val - _) w)]; exact term_int_of_holder hn hα₀ hα₁ hΩ z₀
            (‖μ‖ * ‖w‖) (by positivity) ((ae_extFrontier_bd μ).1.sub aemC) aemC
            fun _ hy ↦ term2_bd μ z₀ w hy
        change singleLayerGradLimFun hn cSide μ z₀ (w₁ + w₂) =
          singleLayerGradLimFun hn cSide μ z₀ w₁ + singleLayerGradLimFun hn cSide μ z₀ w₂
        dsimp only [singleLayerGradLimFun, maueFour]; rw [hwT, inner_add_left]
        simp_rw [map_add, inner_add_right, add_mul, mul_add]; rw [integral_add (ht2 w₁) (ht2 w₂),
          integral_add (term4_int hn hα₀ hα₁ hΩ z₀ wT₁) (term4_int hn hα₀ hα₁ hΩ z₀ wT₂),
          integral_add (term5_int hn hα₀ hα₁ hΩ z₀ wT₁) (term5_int hn hα₀ hα₁ hΩ z₀ wT₂)]
        dsimp only [wT₁, wT₂, ν]; ring
      map_smul' := fun r w₀ ↦ by
        let ν := c1OutwardNormal (by omega : 0 < n) Ω; let wT := w₀ - ⟪w₀, ν z₀.val⟫_ℝ • ν z₀.val
        have hwT : r • w₀ - ⟪r • w₀, ν z₀.val⟫_ℝ • ν z₀.val = r • wT := by
          rw [real_inner_smul_left]; dsimp only [wT]; rw [smul_sub, smul_smul]
        rw [RingHom.id_apply, smul_eq_mul]; change singleLayerGradLimFun hn cSide μ z₀ (r • w₀) =
          r * singleLayerGradLimFun hn cSide μ z₀ w₀
        dsimp only [singleLayerGradLimFun, maueFour]; rw [hwT, real_inner_smul_left]
        simp_rw [map_smul, smul_eq_mul, real_inner_smul_right,
          show ∀ a b : ℝ, (1 - a) * (r * b) = r * ((1 - a) * b) from fun _ _ ↦ by ring,
          mul_assoc, integral_const_mul]; dsimp only [wT, ν]; ring }
    C fun w₀ ↦ by
      change |singleLayerGradLimFun hn cSide μ z₀ w₀| ≤ C * ‖w₀‖; exact hbd.2 cSide μ z₀ w₀

/-- Pointwise evaluation formula for `singleLayerGradLim`. -/
theorem singleLayerGradLim_apply {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (cSide : ℝ)
    (μ : HolderSpace α (frontier Ω) ℝ) (z₀ : frontier Ω) (w₀ : EuclideanSpace ℝ (Fin n)) :
    let ν := c1OutwardNormal (by omega) Ω; let σ := euclideanSurfaceMeasure Ω
    let c := ⟪w₀, ν z₀.val⟫_ℝ; let wT := w₀ - c • ν z₀.val;
    singleLayerGradLim hn hα₀ hα₁ hΩ cSide μ z₀ w₀ =
      -(μ z₀ * c) * cSide +
      ∫ y, fderiv ℝ (laplaceFundamentalSolution n) (z₀.val - y) w₀ *
        (extFrontierFun Ω (fun w ↦ μ w) y - μ z₀) ∂σ +
      μ z₀ * c * ∫ y, fderiv ℝ (laplaceFundamentalSolution n) (z₀.val - y) (ν z₀.val - ν y) ∂σ +
      μ z₀ * ∫ y, (1 - ⟪ν y, ν z₀.val⟫_ℝ) *
        fderiv ℝ (laplaceFundamentalSolution n) (z₀.val - y) wT ∂σ +
      μ z₀ * ∫ y, ⟪ν y - ν z₀.val, wT⟫_ℝ *
        fderiv ℝ (laplaceFundamentalSolution n) (z₀.val - y) (ν z₀.val) ∂σ := by
  dsimp only [singleLayerGradLim]
  rw [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  dsimp only [singleLayerGradLimFun, maueFour]; ring

/-- Uniform operator-norm bound `‖singleLayerGradLim ...‖ ≤ (|cSide| + C) * ‖μ‖`. -/
theorem exists_norm_singleLayerGradLim_le {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ))
    (hα₁ : (α : ℝ) < 1) (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ (cSide : ℝ) (μ : HolderSpace α (frontier Ω) ℝ) (z₀ : frontier Ω),
      ‖singleLayerGradLim hn hα₀ hα₁ hΩ cSide μ z₀‖ ≤ (|cSide| + C) * ‖μ‖ := by
  obtain ⟨C, hC, hbd⟩ := singleLayerGradLimFun_bound hn hα₀ hα₁ hΩ
  exact ⟨C, hC, fun cSide μ z₀ ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w₀ ↦ by
    rw [Real.norm_eq_abs]; dsimp only [singleLayerGradLim]
    rw [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]; exact hbd cSide μ z₀ w₀⟩

private lemma singleLayerGradLim_apply_normal_aux {n : ℕ} {α : ℝ≥0} {Ω : Set (Rn n)} (hn : 3 ≤ n)
    (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1) (hΩ : Ck1 α Ω) (cSide : ℝ) (μ : HS α Ω)
    (z₀ : frontier Ω) :
    singleLayerGradLim hn hα₀ hα₁ hΩ cSide μ z₀ (c1OutwardNormal (by omega) Ω z₀.val) =
      -(μ z₀) * cSide + (2 : ℝ)⁻¹ * μ z₀ +
        doubleLayerAdjointBoundaryOp (by omega) Ω (extFrontierFun Ω fun w ↦ μ w) z₀.val := by
  let ν := c1OutwardNormal (by omega : 0 < n) Ω; let σ := surfM Ω
  let μ_ext := extFrontierFun Ω fun w ↦ μ w
  have hνz := norm_c1OutwardNormal (isC1Domain_of_isBoundedCkHolderDomain hΩ) z₀.property
  rw [singleLayerGradLim_apply,
    show ⟪ν z₀.val, ν z₀.val⟫_ℝ = 1 by rw [real_inner_self_eq_norm_sq, hνz, one_pow],
    show ν z₀.val - (1 : ℝ) • ν z₀.val = 0 by rw [one_smul, sub_self]]
  simp only [map_zero, mul_zero, inner_zero_right, zero_mul, integral_zero, add_zero, mul_one]
  have hint_adj := integrable_adjointDoubleLayerKernel_mul hn hα₀ hΩ (ae_extFrontier_bd μ).1
    (ae_extFrontier_bd μ).2 z₀.property
  have hint_const : Integrable (fun y ↦ Df n (z₀.val - y) (ν z₀.val)) σ := by
    simpa only [mul_one] using integrable_adjointDoubleLayerKernel_mul hn hα₀ hΩ
      (μ := fun _ ↦ (1 : ℝ)) (M := 1) aemC (Eventually.of_forall fun _ ↦ by norm_num) z₀.property
  have hint_dl : Integrable (fun y ↦ Df n (z₀.val - y) (ν y)) σ := by
    simpa only [mul_one] using integrable_doubleLayerKernel_mul hn hα₀ hΩ (μ := fun _ ↦ (1 : ℝ))
      (M := 1) aemC (Eventually.of_forall fun _ ↦ by norm_num) z₀.property
  have h2 : ∫ y, Df n (z₀.val - y) (ν z₀.val) * (μ_ext y - μ z₀) ∂σ =
      doubleLayerAdjointBoundaryOp (by omega) Ω μ_ext z₀.val -
        μ z₀ * ∫ y, Df n (z₀.val - y) (ν z₀.val) ∂σ := by
    rw [doubleLayerAdjointBoundaryOp_def, show (fun y ↦ Df n (z₀.val - y) (ν z₀.val) *
        (μ_ext y - μ z₀)) = fun y ↦ Df n (z₀.val - y) (ν z₀.val) * μ_ext y -
        μ z₀ * Df n (z₀.val - y) (ν z₀.val) from funext fun _ ↦ by ring,
      integral_sub hint_adj (hint_const.const_mul (μ z₀)), integral_const_mul]
  have h3 : ∫ y, Df n (z₀.val - y) (ν z₀.val - ν y) ∂σ =
      (∫ y, Df n (z₀.val - y) (ν z₀.val) ∂σ) + (2 : ℝ)⁻¹ := by
    simp_rw [map_sub]; rw [integral_sub hint_const hint_dl]
    have hhalf := doubleLayerPotential_const_one_eq_half hn hα₀ hα₁ hΩ z₀.property
    rw [doubleLayerPotential_def] at hhalf
    have hcongr : ∫ y, Df n (z₀.val - y) (ν y) * extFrontierFun Ω (fun _ ↦ 1) y ∂σ =
        ∫ y, Df n (z₀.val - y) (ν y) ∂σ := integral_congr_ae (ae_surf fun y hy ↦ by
      dsimp only; rw [extFrontierFun_of_mem _ hy, mul_one])
    rw [hcongr] at hhalf; linarith
  rw [h2, h3]; ring

/-- Interior normal evaluation of `singleLayerGradLim` (`cSide = 1`). -/
theorem singleLayerGradLim_apply_normal_interior {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (μ : HolderSpace α (frontier Ω) ℝ)
    (z₀ : frontier Ω) :
    singleLayerGradLim hn hα₀ hα₁ hΩ 1 μ z₀ (c1OutwardNormal (by omega) Ω z₀.val) =
      -(2 : ℝ)⁻¹ * μ z₀ +
        doubleLayerAdjointBoundaryOp (by omega) Ω (extFrontierFun Ω fun w ↦ μ w) z₀.val := by
  rw [singleLayerGradLim_apply_normal_aux]; ring

/-- Exterior negative-normal evaluation of `singleLayerGradLim` (`cSide = 0` along `-ν_Ω z₀`). -/
theorem singleLayerGradLim_apply_negNormal_exterior {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (μ : HolderSpace α (frontier Ω) ℝ)
    (z₀ : frontier Ω) :
    singleLayerGradLim hn hα₀ hα₁ hΩ 0 μ z₀ (-c1OutwardNormal (by omega) Ω z₀.val) =
      -((2 : ℝ)⁻¹ * μ z₀ +
        doubleLayerAdjointBoundaryOp (by omega) Ω (extFrontierFun Ω fun w ↦ μ w) z₀.val) := by
  rw [map_neg, singleLayerGradLim_apply_normal_aux]; ring

end SingleLayerLimit

section StepI

/-- **Step I**: Quantitative difference bound between `Dv_Ω[μ](x)` and `singleLayerGradLim` at a
closest boundary point `z₀ ∈ ∂Ω`, of order `O(‖μ‖ ‖x - z₀‖^α)`. -/
theorem exists_norm_fderiv_singleLayerPotential_sub_gradLim_le {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ (cSide : ℝ) (μ : HolderSpace α (frontier Ω) ℝ)
      {x : EuclideanSpace ℝ (Fin n)}, ((x ∈ Ω ∧ cSide = 1) ∨ (x ∈ (closure Ω)ᶜ ∧ cSide = 0)) →
      ∀ (z₀ : frontier Ω), (∀ y ∈ frontier Ω, ‖x - z₀.val‖ ≤ ‖x - y‖) →
      ‖fderiv ℝ (singleLayerPotential Ω (extFrontierFun Ω fun w ↦ μ w)) x -
        singleLayerGradLim hn hα₀ hα₁ hΩ cSide μ z₀‖ ≤ C * ‖μ‖ * ‖x - z₀.val‖ ^ (α : ℝ) := by
  have h3n : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn; have hc := kConst_pos (by omega : 1 ≤ n)
  let σ := surfM Ω; obtain ⟨K_ν, hK_ν⟩ := holder_nrm hn hα₁ hΩ
  obtain ⟨C_df, hC_df, hdf⟩ := exists_norm_fderiv_laplaceFundamentalSolution_sub_le_of_two_mul_le hn
  obtain ⟨C_loc, _, hball_int⟩ := exists_integral_norm_sub_rpow_neg_ball_le (by omega : 2 ≤ n)
    hΩ.isBoundedLipschitzDomain (by linarith : 0 ≤ (n : ℝ) - 1 - (α : ℝ)) (by linarith)
  obtain ⟨C_ext, _, hext_int⟩ := exists_integral_norm_sub_rpow_neg_compl_ball_le
    (by omega : 2 ≤ n) hΩ.isBoundedLipschitzDomain (by linarith : (n : ℝ) - 1 < (n : ℝ) - (α : ℝ))
  obtain ⟨C_glob, _, hglob_int⟩ := glob_rpow hn hα₀ hα₁ hΩ
  let C_A := C_loc * ((3 : ℝ) ^ (α : ℝ) * (2 : ℝ) ^ (α : ℝ) + (2 : ℝ) ^ (α : ℝ)) * kConst n +
    C_df * C_ext * (2 : ℝ) ^ ((α : ℝ) - 1)
  let C := (1 + 5 * (K_ν : ℝ)) * C_A + 1; refine ⟨C, by positivity, fun cSide μ x hx z₀ hz₀ ↦ ?_⟩
  have hx_fr : x ∉ frontier Ω := by
    rcases hx with ⟨hxΩ, _⟩ | ⟨hxc, _⟩
    exacts [fun h ↦ (hΩ.isOpen.frontier_eq.symm ▸ h).2 hxΩ, fun h ↦ hxc (frontier_subset_closure h)]
  let r := ‖x - z₀.val‖
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hx_fr (h ▸ z₀.property))
  have hsub : ball z₀.val (2 * r) ⊆ ball x (3 * r) := fun y hy ↦ by
    rw [mem_ball, dist_eq_norm] at hy ⊢; have := tri_nrm y z₀.val x
    rw [norm_sub_rev z₀.val x] at this; dsimp only [r] at hy ⊢; linarith
  have hball_x := hball_int x (by positivity : 0 < 3 * r)
  have hball_z := hball_int z₀.val (by positivity : 0 < 2 * r)
  rw [show (n : ℝ) - 1 - ((n : ℝ) - 1 - (α : ℝ)) = (α : ℝ) by ring] at hball_x hball_z
  have h2pow : ∀ y ∈ frontier Ω, ‖z₀.val - y‖ ^ (α : ℝ) ≤ (2 : ℝ) ^ (α : ℝ) * ‖x - y‖ ^ (α : ℝ) :=
    fun y hy ↦ (Real.rpow_le_rpow (norm_nonneg _) (by
      have := tri_nrm z₀.val x y; rw [norm_sub_rev z₀.val x] at this; linarith [hz₀ y hy])
      α.coe_nonneg).trans_eq (Real.mul_rpow two_pos.le (norm_nonneg _))
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w₀ ↦ ?_
  rw [sub_apply, Real.norm_eq_abs, singleLayerPotential_fderiv_maue_eq hn hΩ μ hx_fr z₀.property w₀,
    singleLayerGradLim_apply, show doubleLayerPotential (by omega : 0 < n) Ω
      (extFrontierFun Ω fun _ ↦ 1) x = cSide by
    rcases hx with ⟨hxΩ, rfl⟩ | ⟨hxc, rfl⟩
    exacts [doubleLayerPotential_const_one_eq_one hn hα₀ hα₁ hΩ hxΩ,
      doubleLayerPotential_const_one_eq_zero hn hα₀ hα₁ hΩ hxc]]
  have h4 := abs_maueFour_diff_le_of_step hn hΩ hK_ν μ z₀ w₀ (C_A * r ^ (α : ℝ)) (by positivity)
    (fun y ↦ Df n (x - y)) (fun y ↦ Df n (z₀.val - y)) fun M₀ M_α a v _ hM_α ha_m hv_m h0 hbd ↦ by
      have hint_x := int_mul_fderiv_notMem hn hΩ hx_fr M₀ ha_m hv_m h0
      have hint_z := (int_abs_int_mul_fderiv_le hn hΩ z₀.val C_glob M_α hM_α (hglob_int z₀.val) ha_m
        hv_m (ae_surf hbd)).1
      have h1 := abs_setIntegral_mono_rpow
        (by positivity : 0 ≤ kConst n * ((2 : ℝ) ^ (α : ℝ) * M_α)) hsub hball_x.1 hball_x.2
        hint_x.integrableOn (ae_restrict_of_ae (ae_mul_fderiv_rpow_bd (α := α) hn x
          ((2 : ℝ) ^ (α : ℝ) * M_α) (ae_ne_surf (by omega) hΩ.isBoundedLipschitzDomain x)
          (ae_surf fun y hy ↦ (hbd y hy).trans
            ((mul_le_mul_of_nonneg_left (h2pow y hy) hM_α).trans_eq (by ring)))))
      have h2 := abs_setIntegral_mono_rpow (by positivity : 0 ≤ kConst n * M_α) Subset.rfl
        hball_z.1 hball_z.2 hint_z.integrableOn (ae_restrict_of_ae (ae_mul_fderiv_rpow_bd (α := α)
          hn z₀.val M_α (ae_ne_surf (by omega) hΩ.isBoundedLipschitzDomain z₀.val) (ae_surf hbd)))
      rw [Real.mul_rpow (by norm_num) hr.le] at h1; rw [Real.mul_rpow (by norm_num) hr.le] at h2
      have hball_bd : |∫ y in ball z₀.val (2 * r), (a y * Df n (x - y) (v y) -
          a y * Df n (z₀.val - y) (v y)) ∂σ| ≤ C_loc * ((3 : ℝ) ^ (α : ℝ) *
          (kConst n * ((2 : ℝ) ^ (α : ℝ) * M_α)) + (2 : ℝ) ^ (α : ℝ) * (kConst n * M_α)) *
          r ^ (α : ℝ) := by
        rw [integral_sub hint_x.integrableOn hint_z.integrableOn]
        exact ((abs_sub _ _).trans (add_le_add h1 h2)).trans_eq (by ring)
      have hdiff_bd := abs_setInt_compl_fderiv_diff_le hn hΩ r C_ext C_df M_α hr hM_α hC_df
        (hext_int z₀.val (by positivity : 0 < 2 * r)) hdf le_rfl (ae_surf hbd)
        ((hint_x.sub hint_z).integrableOn.congr_fun
          (fun _ _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_ball.compl)
      have hcompl_eq : ∫ y in (ball z₀.val (2 * r))ᶜ, (a y * Df n (x - y) (v y) -
          a y * Df n (z₀.val - y) (v y)) ∂σ = ∫ y in (ball z₀.val (2 * r))ᶜ,
          a y * (Df n (x - y) (v y) - Df n (z₀.val - y) (v y)) ∂σ :=
        setIntegral_congr_fun measurableSet_ball.compl fun _ _ ↦ by ring
      rw [← integral_sub hint_x hint_z, show (fun y ↦ a y * Df n (x - y) (v y) -
          a y * Df n (z₀.val - y) (v y)) = (fun y ↦ a y * Df n (x - y) (v y)) -
          (fun y ↦ a y * Df n (z₀.val - y) (v y)) from rfl,
        ← integral_add_compl (s := ball z₀.val (2 * r)) measurableSet_ball (hint_x.sub hint_z)]
      simp only [Pi.sub_apply] at *; rw [hcompl_eq]
      exact (abs_add_le _ _).trans
        ((add_le_add hball_bd hdiff_bd).trans_eq (by dsimp only [C_A]; ring))
  dsimp only [maueFour] at h4; rw [show ∀ s a b c d e f g h : ℝ, (s + a + b + c + d) -
      (s + e + f + g + h) = (a + b + c + d) - (e + f + g + h) from fun _ _ _ _ _ _ _ _ _ ↦ by ring]
  have hle : (1 + 5 * (K_ν : ℝ)) * C_A ≤ C := by dsimp only [C]; linarith
  exact h4.trans (calc (1 + 5 * (K_ν : ℝ)) * (C_A * r ^ (α : ℝ)) * ‖μ‖ * ‖w₀‖
      = ((1 + 5 * (K_ν : ℝ)) * C_A) * ‖μ‖ * r ^ (α : ℝ) * ‖w₀‖ := by ring
    _ ≤ C * ‖μ‖ * r ^ (α : ℝ) * ‖w₀‖ := by gcongr)

end StepI

section StepII
section
variable {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}

private lemma intOn_fderiv_compl_ball (hn : 3 ≤ n) (hΩ : Ck1 α Ω) (x : Rn n) {r : ℝ}
    (hr : 0 < r) : IntegrableOn (fun y ↦ Df n (x - y)) (ball x r)ᶜ (surfM Ω) := by
  have := isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedCkHolderDomain hΩ
  have h3n : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
  refine IntegrableOn.of_bound (measure_lt_top _ _) (by
    rw [show (fun y ↦ Df n (x - y)) = fun y ↦ (kConst n * ‖x - y‖ ^ (-(n : ℝ))) •
        innerSL ℝ (x - y) from funext fun y ↦ fderiv_laplaceFundamentalSolution (by omega) (x - y)]
    exact ((measurable_const.mul ((continuous_const.sub
      continuous_id).norm.measurable.pow_const _)).smul ((innerSL ℝ (E := Rn n)).continuous.comp
        (continuous_const.sub continuous_id)).measurable).aestronglyMeasurable)
    (kConst n * r ^ (1 - (n : ℝ))) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
  rw [mem_compl_iff, mem_ball, not_lt, dist_eq_norm, norm_sub_rev] at hy; dsimp only [Df]
  rw [norm_fderiv_laplaceFundamentalSolution (by omega) (norm_pos_iff.mp (lt_of_lt_of_le hr hy))]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr hy (by linarith))
    (kConst_pos (by omega : 1 ≤ n)).le

private lemma exists_norm_int_fderiv_compl_ball_two_le (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ))
    (hΩ : Ck1 α Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x₁ x₂ : Rn n}, x₁ ∈ frontier Ω → ∀ {d : ℝ}, 0 < d → ‖x₁ - x₂‖ ≤ d →
      ‖∫ y in (ball x₂ (2 * d))ᶜ, Df n (x₁ - y) ∂(surfM Ω)‖ ≤ C := by
  obtain ⟨C_R, _, hriesz⟩ :=
    exists_norm_integral_fderiv_laplaceFundamentalSolution_compl_ball_le hn hα₀ hΩ
  obtain ⟨C_σ, _, hσ_ball⟩ := exists_surfaceMeasure_ball_le_of_isBoundedCkHolderDomain hΩ
  let C := C_R + kConst n * C_σ * (3 : ℝ) ^ (n - 1); have hc := kConst_pos (by omega : 1 ≤ n)
  refine ⟨C, by positivity, fun {x₁ x₂} hx₁ {d} hd hle ↦ ?_⟩
  let σ := surfM Ω; let S := (ball x₂ (2 * d))ᶜ
  have := isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedCkHolderDomain hΩ
  have hS1 : S ⊆ (ball x₁ d)ᶜ := fun y hy ↦ by
    rw [mem_compl_iff, mem_ball, not_lt, dist_eq_norm, norm_sub_rev] at hy ⊢
    have := tri_nrm y x₁ x₂; rw [norm_sub_rev y x₂, norm_sub_rev y x₁] at this; linarith
  have hS3 : (ball x₁ (3 * d))ᶜ ⊆ S := fun y hy ↦ by
    rw [mem_compl_iff, mem_ball, not_lt, dist_eq_norm, norm_sub_rev] at hy ⊢
    have := tri_nrm x₁ x₂ y; linarith
  have hint_f1 := (intOn_fderiv_compl_ball hn hΩ x₁ hd).mono_set hS1
  have hsplit :=
    integral_add_compl (μ := σ.restrict S) (s := ball x₁ (3 * d)) measurableSet_ball hint_f1
  rw [Measure.restrict_restrict measurableSet_ball.compl, inter_eq_self_of_subset_left hS3,
    Measure.restrict_restrict measurableSet_ball] at hsplit
  have h1 :
      ‖∫ y in ball x₁ (3 * d) ∩ S, Df n (x₁ - y) ∂σ‖ ≤ kConst n * C_σ * (3 : ℝ) ^ (n - 1) := by
    have hpow := rpow_add_eq hd (by
      have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simpa using Nat.cast_sub (by omega : 1 ≤ n)
      linarith : (1 - (n : ℝ)) + ((n - 1 : ℕ) : ℝ) = 0)
    rw [Real.rpow_natCast, Real.rpow_zero] at hpow
    have hbd := abs_setIntegral_le_of_ae_le_const (M := kConst n * d ^ (1 - (n : ℝ)))
      (C_B := C_σ * (3 * d) ^ (n - 1)) inter_subset_left
      (hint_f1.mono_set inter_subset_right).norm (by positivity) (by
        rw [ae_restrict_iff' (measurableSet_ball.inter measurableSet_ball.compl)]
        filter_upwards with y ⟨_, hyS⟩
        rw [mem_compl_iff, mem_ball, not_lt, dist_eq_norm, norm_sub_rev] at hyS
        have hdy : d ≤ ‖x₁ - y‖ := by
          have := tri_nrm x₂ x₁ y; rw [norm_sub_rev x₂ x₁] at this; linarith
        dsimp only [Df]; rw [abs_of_nonneg (norm_nonneg _), norm_fderiv_laplaceFundamentalSolution
          (by omega) (norm_pos_iff.mp (lt_of_lt_of_le hd hdy))]
        have h3n : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hd hdy (by linarith)) hc.le)
      (hσ_ball x₁ (by positivity : 0 ≤ 3 * d))
    rw [abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at hbd
    exact (norm_integral_le_integral_norm _).trans (hbd.trans_eq (by
      rw [mul_pow]; linear_combination kConst n * C_σ * (3 : ℝ) ^ (n - 1) * hpow))
  rw [← hsplit]; exact (norm_add_le _ _).trans (add_le_add h1
    (hriesz x₁ hx₁ (3 * d) (by positivity)) |>.trans_eq (by dsimp only [C]; ring))

private lemma abs_mul_setInt_fderiv_le {x : Rn n} {S : Set (Rn n)} {σ : Measure (Rn n)} {C_R' : ℝ}
    (hint : IntegrableOn (fun y ↦ Df n (x - y)) S σ)
    (hbd : ‖∫ y in S, Df n (x - y) ∂σ‖ ≤ C_R') (c : ℝ) (u : Rn n) :
    |∫ y in S, c * Df n (x - y) u ∂σ| ≤ C_R' * |c| * ‖u‖ := by
  rw [integral_const_mul, ← ContinuousLinearMap.integral_apply hint u, abs_mul,
    ← Real.norm_eq_abs, Real.norm_eq_abs c]
  exact (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ u).trans
    (mul_le_mul_of_nonneg_right hbd (norm_nonneg u))) (abs_nonneg c)).trans_eq (by ring)

private lemma compl_two_mul_ball_sub (x₁ x₂ : Rn n) :
    (ball x₂ (2 * ‖x₁ - x₂‖))ᶜ ⊆ (ball x₁ ‖x₁ - x₂‖)ᶜ := fun y hy ↦ by
  rw [mem_compl_iff, mem_ball, not_lt, dist_eq_norm] at hy ⊢; have h := tri_nrm y x₁ x₂; linarith

private lemma exists_step2_surface_diff (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : Ck1 α Ω) :
    ∃ C_B : ℝ, 0 < C_B ∧ ∀ {x₁ x₂ : Rn n}, x₁ ≠ x₂ → ∀ (M_α B_rem : ℝ), 0 ≤ M_α →
      ∀ {a₁ a₂ : Rn n → ℝ} {v₁ v₂ : Rn n → Rn n}, AEStronglyMeasurable a₁ (surfM Ω) →
      AEStronglyMeasurable v₁ (surfM Ω) → AEStronglyMeasurable a₂ (surfM Ω) →
      AEStronglyMeasurable v₂ (surfM Ω) →
      (∀ y ∈ frontier Ω, |a₁ y| * ‖v₁ y‖ ≤ M_α * ‖x₁ - y‖ ^ (α : ℝ)) →
      (∀ y ∈ frontier Ω, |a₂ y| * ‖v₂ y‖ ≤ M_α * ‖x₂ - y‖ ^ (α : ℝ)) →
      IntegrableOn (fun y ↦ a₁ y * Df n (x₁ - y) (v₁ y) - a₂ y * Df n (x₁ - y) (v₂ y))
        (ball x₂ (2 * ‖x₁ - x₂‖))ᶜ (surfM Ω) →
      |∫ y in (ball x₂ (2 * ‖x₁ - x₂‖))ᶜ,
        (a₁ y * Df n (x₁ - y) (v₁ y) - a₂ y * Df n (x₁ - y) (v₂ y)) ∂(surfM Ω)| ≤
        B_rem * ‖x₁ - x₂‖ ^ (α : ℝ) →
      |∫ y, a₁ y * Df n (x₁ - y) (v₁ y) ∂(surfM Ω) -
          ∫ y, a₂ y * Df n (x₂ - y) (v₂ y) ∂(surfM Ω)| ≤
        (C_B * M_α + B_rem) * ‖x₁ - x₂‖ ^ (α : ℝ) := by
  have h3n : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn; have hc := kConst_pos (by omega : 1 ≤ n)
  obtain ⟨C_df, hC_df, hdf⟩ := exists_norm_fderiv_laplaceFundamentalSolution_sub_le_of_two_mul_le hn
  obtain ⟨C_loc, _, hball_int⟩ := exists_integral_norm_sub_rpow_neg_ball_le (by omega : 2 ≤ n)
    hΩ.isBoundedLipschitzDomain (by linarith : 0 ≤ (n : ℝ) - 1 - (α : ℝ)) (by linarith)
  obtain ⟨C_ext, _, hext_int⟩ := exists_integral_norm_sub_rpow_neg_compl_ball_le
    (by omega : 2 ≤ n) hΩ.isBoundedLipschitzDomain (by linarith : (n : ℝ) - 1 < (n : ℝ) - (α : ℝ))
  obtain ⟨C_glob, _, hglob_int⟩ := glob_rpow hn hα₀ hα₁ hΩ
  let C_B := C_loc * ((3 : ℝ) ^ (α : ℝ) + (2 : ℝ) ^ (α : ℝ)) * kConst n +
    C_df * C_ext * (2 : ℝ) ^ ((α : ℝ) - 1)
  refine ⟨C_B, by positivity, fun {x₁ x₂} h12 M_α B_rem hM a₁ a₂ v₁ v₂ ha₁ hv₁ ha₂ hv₂ hb₁ hb₂ hri
      hrb ↦ ?_⟩
  let σ := surfM Ω; let d := ‖x₁ - x₂‖; let S := (ball x₂ (2 * d))ᶜ
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr h12)
  let F₁ := fun y ↦ a₁ y * Df n (x₁ - y) (v₁ y); let F₂ := fun y ↦ a₂ y * Df n (x₂ - y) (v₂ y)
  let Diff := fun y ↦ a₂ y * (Df n (x₁ - y) (v₂ y) - Df n (x₂ - y) (v₂ y))
  have hF₁ :=
    (int_abs_int_mul_fderiv_le hn hΩ x₁ C_glob M_α hM (hglob_int x₁) ha₁ hv₁ (ae_surf hb₁)).1
  have hF₂ :=
    (int_abs_int_mul_fderiv_le hn hΩ x₂ C_glob M_α hM (hglob_int x₂) ha₂ hv₂ (ae_surf hb₂)).1
  have hball_bd := abs_integral_ball_sub_le_of_rpow_le hball_int (mul_nonneg hc.le hM) hd hF₁ hF₂
    (ae_mul_fderiv_rpow_bd (α := α) hn x₁ M_α (ae_ne_surf (by omega) hΩ.isBoundedLipschitzDomain x₁)
      (ae_surf hb₁)) (ae_mul_fderiv_rpow_bd (α := α) hn x₂ M_α
      (ae_ne_surf (by omega) hΩ.isBoundedLipschitzDomain x₂) (ae_surf hb₂))
  have hdiff_int : IntegrableOn Diff S σ := ((hF₁.sub hF₂).integrableOn.sub hri).congr_fun
    (fun _ _ ↦ by dsimp only [F₁, F₂, Diff, Pi.sub_apply]; ring) measurableSet_ball.compl
  have hdiff_bd := abs_setInt_compl_fderiv_diff_le hn hΩ d C_ext C_df M_α hd hM hC_df
    (hext_int x₂ (by positivity)) hdf le_rfl (ae_surf hb₂) hdiff_int
  have hS_eq : ∫ y in S, (F₁ - F₂) y ∂σ = (∫ y in S, (a₁ y * Df n (x₁ - y) (v₁ y) -
      a₂ y * Df n (x₁ - y) (v₂ y)) ∂σ) + ∫ y in S, Diff y ∂σ := by
    rw [← integral_add hri hdiff_int]; exact setIntegral_congr_fun measurableSet_ball.compl
      fun _ _ ↦ by dsimp only [F₁, F₂, Diff, Pi.sub_apply]; ring
  rw [← integral_sub hF₁ hF₂, show (fun y ↦ F₁ y - F₂ y) = F₁ - F₂ from rfl,
    ← integral_add_compl (s := ball x₂ (2 * d)) measurableSet_ball (hF₁.sub hF₂),
    show (ball x₂ (2 * d))ᶜ = S from rfl, hS_eq]
  exact ((abs_add_le _ _).trans (add_le_add hball_bd ((abs_add_le _ _).trans
    (add_le_add hrb hdiff_bd)))).trans_eq (by dsimp only [C_B]; ring)

private lemma exists_t2_holder_diff (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : Ck1 α Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : HS α Ω) (z₁ z₂ : frontier Ω) (w₀ : Rn n),
      |∫ y, Df n (z₁.val - y) w₀ * (extFrontierFun Ω (fun w ↦ μ w) y - μ z₁) ∂(surfM Ω) -
        ∫ y, Df n (z₂.val - y) w₀ * (extFrontierFun Ω (fun w ↦ μ w) y - μ z₂) ∂(surfM Ω)| ≤
        C * ‖μ‖ * ‖w₀‖ * ‖z₁.val - z₂.val‖ ^ (α : ℝ) := by
  obtain ⟨C_B, _, hstep2⟩ := exists_step2_surface_diff hn hα₀ hα₁ hΩ
  obtain ⟨C_R', hC_R', hriesz2⟩ := exists_norm_int_fderiv_compl_ball_two_le hn hα₀ hΩ
  refine ⟨C_B + C_R', by positivity, fun μ z₁ z₂ w₀ ↦ ?_⟩
  rcases eq_or_ne z₁ z₂ with rfl | hne
  · simp [Real.zero_rpow hα₀.ne']
  have h12 : z₁.val ≠ z₂.val := mt Subtype.ext hne
  let x₁ := z₁.val; let x₂ := z₂.val; let d := ‖x₁ - x₂‖; let σ := surfM Ω
  let μ_ext := extFrontierFun Ω fun w ↦ μ w
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr h12)
  have hint_f1 := (intOn_fderiv_compl_ball hn hΩ x₁ hd).mono_set (compl_two_mul_ball_sub x₁ x₂)
  have hrem : |∫ y in (ball x₂ (2 * d))ᶜ, ((μ_ext y - μ z₁) * Df n (x₁ - y) w₀ -
      (μ_ext y - μ z₂) * Df n (x₁ - y) w₀) ∂σ| ≤ (C_R' * ‖μ‖ * ‖w₀‖) * d ^ (α : ℝ) := by
    rw [setIntegral_congr_fun measurableSet_ball.compl (g := fun y ↦
        (μ z₂ - μ z₁) * Df n (x₁ - y) w₀) fun _ _ ↦ by ring]
    exact (abs_mul_setInt_fderiv_le hint_f1 (hriesz2 z₁.property hd le_rfl) (μ z₂ - μ z₁) w₀).trans
      (by rw [abs_sub_comm]; exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (abs_sub_le_holder μ z₁ z₂) hC_R'.le) (norm_nonneg _)).trans_eq (by ring))
  have h1 := hstep2 h12 (‖μ‖ * ‖w₀‖) (C_R' * ‖μ‖ * ‖w₀‖) (by positivity)
    ((ae_extFrontier_bd μ).1.sub aemC) aemC ((ae_extFrontier_bd μ).1.sub aemC) aemC
    (fun _ hy ↦ term2_bd μ z₁ w₀ hy) (fun _ hy ↦ term2_bd μ z₂ w₀ hy)
    (IntegrableOn.congr_fun (((ContinuousLinearMap.apply ℝ ℝ w₀).integrable_comp hint_f1).const_mul
      (μ z₂ - μ z₁)) (fun _ _ ↦ by dsimp only [Pi.sub_apply, ContinuousLinearMap.apply_apply]; ring)
      measurableSet_ball.compl) hrem
  simp_rw [mul_comm (Df n _ w₀)]; exact h1.trans_eq (by ring)

private lemma exists_t3_holder_diff (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : Ck1 α Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : HS α Ω) (z₁ z₂ : frontier Ω) (w₀ : Rn n),
      let ν := c1OutwardNormal (by omega : 0 < n) Ω; let σ := surfM Ω
      |μ z₁ * ⟪w₀, ν z₁.val⟫_ℝ * ∫ y, Df n (z₁.val - y) (ν z₁.val - ν y) ∂σ -
        μ z₂ * ⟪w₀, ν z₂.val⟫_ℝ * ∫ y, Df n (z₂.val - y) (ν z₂.val - ν y) ∂σ| ≤
        C * ‖μ‖ * ‖w₀‖ * ‖z₁.val - z₂.val‖ ^ (α : ℝ) := by
  have hc := kConst_pos (by omega : 1 ≤ n); have hC1 := isC1Domain_of_isBoundedCkHolderDomain hΩ
  obtain ⟨K_ν, hK_ν⟩ := holder_nrm hn hα₁ hΩ
  obtain ⟨C_B, _, hstep2⟩ := exists_step2_surface_diff hn hα₀ hα₁ hΩ
  obtain ⟨C_R', hC_R', hriesz2⟩ := exists_norm_int_fderiv_compl_ball_two_le hn hα₀ hΩ
  obtain ⟨C_glob, _, hglob_int⟩ := glob_rpow hn hα₀ hα₁ hΩ
  let C := C_B * (K_ν : ℝ) + C_R' * (K_ν : ℝ) + (1 + (K_ν : ℝ)) * kConst n * (K_ν : ℝ) * C_glob + 1
  refine ⟨C, by dsimp only [C]; positivity, fun μ z₁ z₂ w₀ ↦ ?_⟩
  rcases eq_or_ne z₁ z₂ with rfl | hne
  · simp [Real.zero_rpow hα₀.ne']
  have h12 : z₁.val ≠ z₂.val := mt Subtype.ext hne; dsimp only
  let x₁ := z₁.val; let x₂ := z₂.val; let d := ‖x₁ - x₂‖
  let ν := c1OutwardNormal (by omega : 0 < n) Ω; let σ := surfM Ω
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr h12)
  have hν_m := aestronglyMeasurable_c1OutwardNormal hΩ; have hν₁ :=
      norm_c1OutwardNormal hC1 z₁.property
  have hν_diff : ‖ν x₁ - ν x₂‖ ≤ (K_ν : ℝ) * d ^ (α : ℝ) := by
    simpa only [norm_sub_rev] using norm_sub_nrm_le hn hK_ν z₁.property z₂.property
  have hc1_bd : |⟪w₀, ν x₁⟫_ℝ| ≤ ‖w₀‖ :=
    (abs_real_inner_le_norm w₀ (ν x₁)).trans_eq (by rw [hν₁, mul_one])
  have hint_f1 := (intOn_fderiv_compl_ball hn hΩ x₁ hd).mono_set (compl_two_mul_ball_sub x₁ x₂)
  let I₁ := ∫ y, Df n (x₁ - y) (ν x₁ - ν y) ∂σ; let I₂ := ∫ y, Df n (x₂ - y) (ν x₂ - ν y) ∂σ
  have hI2_bd : |I₂| ≤ kConst n * (K_ν : ℝ) * C_glob := by
    simpa only [one_mul] using (int_abs_int_mul_fderiv_le hn hΩ x₂ C_glob K_ν K_ν.coe_nonneg
      (hglob_int x₂) (a := fun _ ↦ (1 : ℝ)) (v := fun y ↦ ν x₂ - ν y) aemC (aemC.sub hν_m)
      (ae_surf fun _ hy ↦ term3_bd hn hK_ν z₂ hy)).2
  have hrem : |∫ y in (ball x₂ (2 * d))ᶜ, ((1 : ℝ) * Df n (x₁ - y) (ν x₁ - ν y) -
      (1 : ℝ) * Df n (x₁ - y) (ν x₂ - ν y)) ∂σ| ≤ (C_R' * (K_ν : ℝ)) * d ^ (α : ℝ) := by
    rw [setIntegral_congr_fun measurableSet_ball.compl (g := fun y ↦
        (1 : ℝ) * Df n (x₁ - y) (ν x₁ - ν x₂)) fun y _ ↦ by
      dsimp only; rw [one_mul, one_mul, one_mul, ← map_sub]; congr 1; rw [sub_sub_sub_cancel_right]]
    have h1 := abs_mul_setInt_fderiv_le hint_f1 (hriesz2 z₁.property hd le_rfl) 1 (ν x₁ - ν x₂)
    rw [abs_one, mul_one] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_left hν_diff hC_R'.le).trans_eq (by ring))
  have hI_diff : |I₁ - I₂| ≤ (C_B * (K_ν : ℝ) + C_R' * (K_ν : ℝ)) * d ^ (α : ℝ) := by
    have hs := hstep2 h12 K_ν (C_R' * K_ν) K_ν.coe_nonneg aemC (v₁ := fun y ↦ ν x₁ - ν y)
      (aemC.sub hν_m) aemC (v₂ := fun y ↦ ν x₂ - ν y) (aemC.sub hν_m)
      (fun _ hy ↦ term3_bd hn hK_ν z₁ hy) (fun _ hy ↦ term3_bd hn hK_ν z₂ hy)
      (IntegrableOn.congr_fun ((ContinuousLinearMap.apply ℝ ℝ (ν x₁ - ν x₂)).integrable_comp
        hint_f1) (fun y _ ↦ by
          dsimp only [Pi.sub_apply, ContinuousLinearMap.apply_apply]
          rw [one_mul, one_mul, ← map_sub]; congr 1; rw [sub_sub_sub_cancel_right])
        measurableSet_ball.compl) hrem
    simpa only [one_mul] using hs
  change |μ z₁ * ⟪w₀, ν x₁⟫_ℝ * I₁ - μ z₂ * ⟪w₀, ν x₂⟫_ℝ * I₂| ≤ _
  rw [show μ z₁ * ⟪w₀, ν x₁⟫_ℝ * I₁ - μ z₂ * ⟪w₀, ν x₂⟫_ℝ * I₂ =
    (μ z₁ * ⟪w₀, ν x₁⟫_ℝ - μ z₂ * ⟪w₀, ν x₂⟫_ℝ) * I₂ + μ z₁ * ⟪w₀, ν x₁⟫_ℝ * (I₁ - I₂) by ring]
  have hsum := (abs_add_le _ _).trans (add_le_add ((abs_mul _ _).trans_le (mul_le_mul
    (mul_inner_nrm_diff_le hn hΩ hK_ν μ z₁ z₂ w₀) hI2_bd (abs_nonneg _) (by positivity)))
    ((abs_mul _ _).trans_le (mul_le_mul ((abs_mul _ _).trans_le (mul_le_mul (abs_apply_le μ z₁)
      hc1_bd (abs_nonneg _) (norm_nonneg _))) hI_diff (abs_nonneg _) (by positivity))))
  have hle : C_B * (K_ν : ℝ) + C_R' * (K_ν : ℝ) + (1 + (K_ν : ℝ)) * kConst n * (K_ν : ℝ) * C_glob
      ≤ C := by dsimp only [C]; linarith
  have hnn : 0 ≤ ‖μ‖ * ‖w₀‖ * d ^ (α : ℝ) := by positivity
  exact hsum.trans (by dsimp only [d] at hsum hnn ⊢; nlinarith [hle, hnn])

private lemma exists_t4_val_diff (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : Ck1 α Ω) :
    let ν := c1OutwardNormal (by omega : 0 < n) Ω; let σ := surfM Ω
    let T₄ : frontier Ω → Rn n → ℝ := fun z v ↦ ∫ y, (1 - ⟪ν y, ν z.val⟫_ℝ) * Df n (z.val - y) v ∂σ
    ∃ M C : ℝ, 0 < M ∧ 0 < C ∧ (∀ z v, |T₄ z v| ≤ M * ‖v‖) ∧
      (∀ z₁ z₂ v, |T₄ z₁ v - T₄ z₂ v| ≤ C * ‖v‖ * ‖z₁.val - z₂.val‖ ^ (α : ℝ)) := by
  have hc := kConst_pos (by omega : 1 ≤ n); obtain ⟨K_ν, hK_ν⟩ := holder_nrm hn hα₁ hΩ
  obtain ⟨C_B, _, hstep2⟩ := exists_step2_surface_diff hn hα₀ hα₁ hΩ
  obtain ⟨C_R', hC_R', hriesz2⟩ := exists_norm_int_fderiv_compl_ball_two_le hn hα₀ hΩ
  obtain ⟨C_glob, _, hglob_int⟩ := glob_rpow hn hα₀ hα₁ hΩ
  let M := kConst n * (K_ν : ℝ) * C_glob + 1
  let C := C_B * (K_ν : ℝ) + kConst n * (K_ν : ℝ) ^ 2 * C_glob + C_R' * (K_ν : ℝ) + 1
  refine ⟨M, C, by dsimp only [M]; positivity, by dsimp only [C]; positivity, fun z v ↦ ?_,
    fun z₁ z₂ v ↦ ?_⟩
  · have h := (int_abs_int_mul_fderiv_le hn hΩ z.val C_glob ((K_ν : ℝ) * ‖v‖) (by positivity)
      (hglob_int z.val) (aem_one_sub_inner_nrm hn hΩ z.val) aemC
      (ae_surf fun _ hy ↦ term4_bd hn hΩ hK_ν z v hy)).2
    have hm : kConst n * (K_ν : ℝ) * C_glob ≤ M := by dsimp only [M]; linarith
    exact h.trans (by nlinarith [hm, norm_nonneg v])
  · rcases eq_or_ne z₁ z₂ with rfl | hne
    · simp [Real.zero_rpow hα₀.ne']
    have h12 : z₁.val ≠ z₂.val := mt Subtype.ext hne; dsimp only
    let ν := c1OutwardNormal (by omega : 0 < n) Ω; let σ := surfM Ω
    let x₁ := z₁.val; let x₂ := z₂.val; let d := ‖x₁ - x₂‖; let S := (ball x₂ (2 * d))ᶜ
    have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr h12)
    have hν₁ := norm_c1OutwardNormal (isC1Domain_of_isBoundedCkHolderDomain hΩ) z₁.property
    have hν_diff : ‖ν x₁ - ν x₂‖ ≤ (K_ν : ℝ) * d ^ (α : ℝ) := by
      simpa only [norm_sub_rev] using norm_sub_nrm_le hn hK_ν z₁.property z₂.property
    have hint_f1 := (intOn_fderiv_compl_ball hn hΩ x₁ hd).mono_set (compl_two_mul_ball_sub x₁ x₂)
    have hp1 := intOn_setInt_mul_fderiv_le hn hΩ x₁ S C_glob
      ((K_ν : ℝ) * ((K_ν : ℝ) * d ^ (α : ℝ)) * ‖v‖) (by positivity) (hglob_int x₁)
      (aem_inner_nrm_diff hn hΩ x₁ (ν x₂ - ν x₁)) aemC (ae_restrict_of_ae (ae_surf fun y hy ↦
        (mul_le_mul_of_nonneg_right ((abs_real_inner_le_norm _ _).trans (mul_le_mul
          (norm_sub_nrm_le hn hK_ν hy z₁.property) (by simpa only [norm_sub_rev] using hν_diff)
          (norm_nonneg _) (by positivity))) (norm_nonneg v)).trans_eq (by ring)))
    have hp2_int : IntegrableOn (fun y ↦ ⟪ν x₁, ν x₂ - ν x₁⟫_ℝ * Df n (x₁ - y) v) S σ :=
      ((ContinuousLinearMap.apply ℝ ℝ v).integrable_comp hint_f1).const_mul _
    have hdot4 : |⟪ν x₁, ν x₂ - ν x₁⟫_ℝ| ≤ (K_ν : ℝ) * d ^ (α : ℝ) :=
      (abs_real_inner_le_norm _ _).trans (by rw [hν₁, one_mul, norm_sub_rev]; exact hν_diff)
    have hp2_bd : |∫ y in S, ⟪ν x₁, ν x₂ - ν x₁⟫_ℝ * Df n (x₁ - y) v ∂σ| ≤
        C_R' * (K_ν : ℝ) * ‖v‖ * d ^ (α : ℝ) :=
      (abs_mul_setInt_fderiv_le hint_f1 (hriesz2 z₁.property hd le_rfl) ⟪ν x₁, ν x₂ -
          ν x₁⟫_ℝ v).trans
        ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdot4 hC_R'.le)
          (norm_nonneg _)).trans_eq (by ring))
    have hrem_eq : ∀ y, (1 - ⟪ν y, ν x₁⟫_ℝ) * Df n (x₁ - y) v -
        (1 - ⟪ν y, ν x₂⟫_ℝ) * Df n (x₁ - y) v = ⟪ν y - ν x₁, ν x₂ - ν x₁⟫_ℝ * Df n (x₁ - y) v +
        ⟪ν x₁, ν x₂ - ν x₁⟫_ℝ * Df n (x₁ - y) v := fun y ↦ by
      rw [← add_mul, ← inner_add_left, sub_add_cancel, inner_sub_right]; ring
    have hs := hstep2 h12 ((K_ν : ℝ) * ‖v‖) ((kConst n * (K_ν : ℝ) ^ 2 * C_glob +
        C_R' * (K_ν : ℝ)) * ‖v‖) (by positivity) (aem_one_sub_inner_nrm hn hΩ x₁) aemC
      (aem_one_sub_inner_nrm hn hΩ x₂) aemC (fun _ hy ↦ term4_bd hn hΩ hK_ν z₁ v hy)
      (fun _ hy ↦ term4_bd hn hΩ hK_ν z₂ v hy)
      ((hp1.1.add hp2_int).congr_fun (fun y _ ↦ (hrem_eq y).symm) measurableSet_ball.compl)
      (by rw [setIntegral_congr_fun measurableSet_ball.compl fun y _ ↦ hrem_eq y,
            integral_add hp1.1 hp2_int]
          exact ((abs_add_le _ _).trans (add_le_add hp1.2 hp2_bd)).trans_eq
            (by dsimp only [d, x₁, x₂]; ring))
    have hcle : C_B * (K_ν : ℝ) + kConst n * (K_ν : ℝ) ^ 2 * C_glob + C_R' * (K_ν : ℝ) ≤ C := by
      dsimp only [C]; linarith
    have hpow : 0 ≤ ‖v‖ * ‖z₁.val - z₂.val‖ ^ (α : ℝ) := by positivity
    exact hs.trans (by nlinarith [hcle, hpow])

private lemma exists_t5_val_diff (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : Ck1 α Ω) :
    let ν := c1OutwardNormal (by omega : 0 < n) Ω; let σ := surfM Ω
    let T₅ : frontier Ω → Rn n → ℝ := fun z v ↦
      ∫ y, ⟪ν y - ν z.val, v⟫_ℝ * Df n (z.val - y) (ν z.val) ∂σ
    ∃ M C : ℝ, 0 < M ∧ 0 < C ∧ (∀ z v, |T₅ z v| ≤ M * ‖v‖) ∧
      (∀ z₁ z₂ v, |T₅ z₁ v - T₅ z₂ v| ≤ C * ‖v‖ * ‖z₁.val - z₂.val‖ ^ (α : ℝ)) := by
  have hc := kConst_pos (by omega : 1 ≤ n); obtain ⟨K_ν, hK_ν⟩ := holder_nrm hn hα₁ hΩ
  obtain ⟨C_B, _, hstep2⟩ := exists_step2_surface_diff hn hα₀ hα₁ hΩ
  obtain ⟨C_R', hC_R', hriesz2⟩ := exists_norm_int_fderiv_compl_ball_two_le hn hα₀ hΩ
  obtain ⟨C_glob, _, hglob_int⟩ := glob_rpow hn hα₀ hα₁ hΩ
  let M := kConst n * (K_ν : ℝ) * C_glob + 1
  let C := C_B * (K_ν : ℝ) + C_R' * (K_ν : ℝ) +
    (2 : ℝ) ^ (α : ℝ) * kConst n * (K_ν : ℝ) ^ 2 * C_glob + 1
  refine ⟨M, C, by dsimp only [M]; positivity, by dsimp only [C]; positivity, fun z v ↦ ?_,
    fun z₁ z₂ v ↦ ?_⟩
  · have h := (int_abs_int_mul_fderiv_le hn hΩ z.val C_glob ((K_ν : ℝ) * ‖v‖) (by positivity)
      (hglob_int z.val) (aem_inner_nrm_diff hn hΩ z.val v) aemC
      (ae_surf fun _ hy ↦ term5_bd hn hΩ hK_ν z v hy)).2
    have hm : kConst n * (K_ν : ℝ) * C_glob ≤ M := by dsimp only [M]; linarith
    exact h.trans (by nlinarith [hm, norm_nonneg v])
  · rcases eq_or_ne z₁ z₂ with rfl | hne
    · simp [Real.zero_rpow hα₀.ne']
    have h12 : z₁.val ≠ z₂.val := mt Subtype.ext hne; dsimp only
    let ν := c1OutwardNormal (by omega : 0 < n) Ω; let σ := surfM Ω
    let x₁ := z₁.val; let x₂ := z₂.val; let d := ‖x₁ - x₂‖; let S := (ball x₂ (2 * d))ᶜ
    have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr h12)
    have hν₁ := norm_c1OutwardNormal (isC1Domain_of_isBoundedCkHolderDomain hΩ) z₁.property
    have hν_diff : ‖ν x₁ - ν x₂‖ ≤ (K_ν : ℝ) * d ^ (α : ℝ) := by
      simpa only [norm_sub_rev] using norm_sub_nrm_le hn hK_ν z₁.property z₂.property
    have hS_tri : ∀ y ∈ S, ‖x₂ - y‖ ≤ 2 * ‖x₁ - y‖ := fun y hy ↦ by
      rw [mem_compl_iff, mem_ball, not_lt, dist_eq_norm, norm_sub_rev] at hy
      have := tri_nrm x₂ x₁ y; rw [norm_sub_rev x₂ x₁] at this; linarith
    have hint_f1 := (intOn_fderiv_compl_ball hn hΩ x₁ hd).mono_set (compl_two_mul_ball_sub x₁ x₂)
    have hp1_int : IntegrableOn (fun y ↦ ⟪ν x₂ - ν x₁, v⟫_ℝ * Df n (x₁ - y) (ν x₁)) S σ :=
      ((ContinuousLinearMap.apply ℝ ℝ (ν x₁)).integrable_comp hint_f1).const_mul _
    have hdot5 : |⟪ν x₂ - ν x₁, v⟫_ℝ| ≤ (K_ν : ℝ) * d ^ (α : ℝ) * ‖v‖ :=
      (abs_real_inner_le_norm _ v).trans (mul_le_mul_of_nonneg_right
        (by simpa only [norm_sub_rev] using hν_diff) (norm_nonneg v))
    have hp1_bd : |∫ y in S, ⟪ν x₂ - ν x₁, v⟫_ℝ * Df n (x₁ - y) (ν x₁) ∂σ| ≤
        C_R' * (K_ν : ℝ) * ‖v‖ * d ^ (α : ℝ) := by
      have h :=
        abs_mul_setInt_fderiv_le hint_f1 (hriesz2 z₁.property hd le_rfl) ⟪ν x₂ - ν x₁, v⟫_ℝ (ν x₁)
      rw [hν₁, mul_one] at h; exact h.trans ((mul_le_mul_of_nonneg_left hdot5 hC_R'.le).trans_eq
        (by ring))
    have hp2 := intOn_setInt_mul_fderiv_le hn hΩ x₁ S C_glob
      ((2 : ℝ) ^ (α : ℝ) * (K_ν : ℝ) ^ 2 * ‖v‖ * d ^ (α : ℝ)) (by positivity) (hglob_int x₁)
      (aem_inner_nrm_diff hn hΩ x₂ v) aemC (by
        rw [ae_restrict_iff' measurableSet_ball.compl]
        filter_upwards [ae_surface_of_frontier fun y hy ↦ hy] with y hy hyS
        have h2y := (Real.rpow_le_rpow (norm_nonneg _) (hS_tri y hyS) α.coe_nonneg).trans_eq
          (Real.mul_rpow two_pos.le (norm_nonneg _))
        exact (mul_le_mul ((abs_real_inner_le_norm _ v).trans (mul_le_mul_of_nonneg_right
          ((norm_sub_nrm_le hn hK_ν hy z₂.property).trans
              (mul_le_mul_of_nonneg_left h2y K_ν.coe_nonneg))
          (norm_nonneg v))) hν_diff (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have hrem_eq : ∀ y, ⟪ν y - ν x₁, v⟫_ℝ * Df n (x₁ - y) (ν x₁) -
        ⟪ν y - ν x₂, v⟫_ℝ * Df n (x₁ - y) (ν x₂) =
        ⟪ν x₂ - ν x₁, v⟫_ℝ * Df n (x₁ - y) (ν x₁) +
        ⟪ν y - ν x₂, v⟫_ℝ * Df n (x₁ - y) (ν x₁ - ν x₂) := fun y ↦ by
      rw [map_sub, show ⟪ν y - ν x₁, v⟫_ℝ = ⟪ν x₂ - ν x₁, v⟫_ℝ + ⟪ν y - ν x₂, v⟫_ℝ by
        rw [← inner_add_left]; congr 1; abel]; ring
    have hs := hstep2 h12 ((K_ν : ℝ) * ‖v‖) ((C_R' * (K_ν : ℝ) + (2 : ℝ) ^ (α : ℝ) * kConst n *
        (K_ν : ℝ) ^ 2 * C_glob) * ‖v‖) (by positivity) (aem_inner_nrm_diff hn hΩ x₁ v) aemC
      (aem_inner_nrm_diff hn hΩ x₂ v) aemC (fun _ hy ↦ term5_bd hn hΩ hK_ν z₁ v hy)
      (fun _ hy ↦ term5_bd hn hΩ hK_ν z₂ v hy)
      ((hp1_int.add hp2.1).congr_fun (fun y _ ↦ (hrem_eq y).symm) measurableSet_ball.compl)
      (by rw [setIntegral_congr_fun measurableSet_ball.compl fun y _ ↦ hrem_eq y,
            integral_add hp1_int hp2.1]
          exact ((abs_add_le _ _).trans (add_le_add hp1_bd hp2.2)).trans_eq
            (by dsimp only [d, x₁, x₂]; ring))
    have hcle : C_B * (K_ν : ℝ) + C_R' * (K_ν : ℝ) +
        (2 : ℝ) ^ (α : ℝ) * kConst n * (K_ν : ℝ) ^ 2 * C_glob ≤ C := by dsimp only [C]; linarith
    have hpow : 0 ≤ ‖v‖ * ‖z₁.val - z₂.val‖ ^ (α : ℝ) := by positivity
    exact hs.trans (by nlinarith [hcle, hpow])

private lemma exists_t4_5_mul_diff (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : Ck1 α Ω) {M_T C_T : ℝ} (hM_T : 0 ≤ M_T) (hC_T : 0 ≤ C_T) (T : frontier Ω → Rn n → ℝ)
    (hT_bd : ∀ z v, |T z v| ≤ M_T * ‖v‖)
    (hT_diff : ∀ z₁ z₂ v, |T z₁ v - T z₂ v| ≤ C_T * ‖v‖ * ‖z₁.val - z₂.val‖ ^ (α : ℝ))
    (hT_lin : ∀ z u₁ u₂, T z u₁ - T z u₂ = T z (u₁ - u₂)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : HS α Ω) (z₁ z₂ : frontier Ω) (w₀ : Rn n),
      let ν := c1OutwardNormal (by omega : 0 < n) Ω
      |μ z₁ * T z₁ (w₀ - ⟪w₀, ν z₁.val⟫_ℝ • ν z₁.val) -
        μ z₂ * T z₂ (w₀ - ⟪w₀, ν z₂.val⟫_ℝ • ν z₂.val)| ≤
            C * ‖μ‖ * ‖w₀‖ * ‖z₁.val - z₂.val‖ ^ (α : ℝ) := by
  have hC1 := isC1Domain_of_isBoundedCkHolderDomain hΩ; obtain ⟨K_ν, hK_ν⟩ := holder_nrm hn hα₁ hΩ
  let C := 2 * M_T + 2 * C_T + 2 * M_T * (K_ν : ℝ) + 1
  refine ⟨C, by positivity, fun μ z₁ z₂ w₀ ↦ ?_⟩
  rcases eq_or_ne z₁ z₂ with rfl | _hne
  · simp [Real.zero_rpow hα₀.ne']
  dsimp only; let ν := c1OutwardNormal (by omega : 0 < n) Ω; let d := ‖z₁.val - z₂.val‖
  let wT₁ := w₀ - ⟪w₀, ν z₁.val⟫_ℝ • ν z₁.val; let wT₂ := w₀ - ⟪w₀, ν z₂.val⟫_ℝ • ν z₂.val
  have hν₁ : ‖ν z₁.val‖ = 1 := norm_c1OutwardNormal hC1 z₁.property
  have hν₂ : ‖ν z₂.val‖ = 1 := norm_c1OutwardNormal hC1 z₂.property
  have hν_diff : ‖ν z₁.val - ν z₂.val‖ ≤ (K_ν : ℝ) * d ^ (α : ℝ) := by
    simpa only [norm_sub_rev] using norm_sub_nrm_le hn hK_ν z₁.property z₂.property
  have hc1_bd : |⟪w₀, ν z₁.val⟫_ℝ| ≤ ‖w₀‖ :=
    (abs_real_inner_le_norm w₀ (ν z₁.val)).trans_eq (by rw [hν₁, mul_one])
  have hc2_bd : |⟪w₀, ν z₂.val⟫_ℝ| ≤ ‖w₀‖ :=
    (abs_real_inner_le_norm w₀ (ν z₂.val)).trans_eq (by rw [hν₂, mul_one])
  have hc_diff := inner_nrm_diff_le hn hK_ν z₁ z₂ w₀
  have hwT1_bd : ‖wT₁‖ ≤ 2 * ‖w₀‖ :=
    (norm_sub_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs, hν₁, mul_one]; linarith)
  have hwT2_bd : ‖wT₂‖ ≤ 2 * ‖w₀‖ :=
    (norm_sub_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs, hν₂, mul_one]; linarith)
  have hwT_diff : ‖wT₁ - wT₂‖ ≤ 2 * (K_ν : ℝ) * ‖w₀‖ * d ^ (α : ℝ) := by
    rw [show wT₁ - wT₂ = (⟪w₀, ν z₂.val⟫_ℝ - ⟪w₀, ν z₁.val⟫_ℝ) • ν z₂.val +
      ⟪w₀, ν z₁.val⟫_ℝ • (ν z₂.val -
          ν z₁.val) by dsimp only [wT₁, wT₂]; rw [smul_sub, sub_smul]; abel]
    refine (norm_add_le _ _).trans ?_; rw [norm_smul, Real.norm_eq_abs, hν₂, mul_one,
      abs_sub_comm, norm_smul, Real.norm_eq_abs, norm_sub_rev (ν z₂.val) (ν z₁.val)]
    have h2 : |⟪w₀, ν z₁.val⟫_ℝ| * ‖ν z₁.val - ν z₂.val‖ ≤ (K_ν : ℝ) * ‖w₀‖ * d ^ (α : ℝ) :=
      (mul_le_mul hc1_bd hν_diff (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring)
    linarith [hc_diff, h2]
  change |μ z₁ * T z₁ wT₁ - μ z₂ * T z₂ wT₂| ≤ _
  rw [show μ z₁ * T z₁ wT₁ - μ z₂ * T z₂ wT₂ = (μ z₁ - μ z₂) * T z₂ wT₂ +
    μ z₁ * (T z₁ wT₁ - T z₂ wT₁) + μ z₁ * (T z₂ wT₁ - T z₂ wT₂) by ring, hT_lin z₂ wT₁ wT₂]
  have h1 := mul_le_mul (abs_sub_le_holder μ z₁ z₂) ((hT_bd z₂ wT₂).trans
    (mul_le_mul_of_nonneg_left hwT2_bd hM_T)) (abs_nonneg _) (by positivity)
  have h2 := mul_le_mul (abs_apply_le μ z₁) ((hT_diff z₁ z₂ wT₁).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hwT1_bd hC_T) (by positivity))) (abs_nonneg _) (norm_nonneg μ)
  have h3 := mul_le_mul (abs_apply_le μ z₁) ((hT_bd z₂ (wT₁ - wT₂)).trans
    (mul_le_mul_of_nonneg_left hwT_diff hM_T)) (abs_nonneg _) (norm_nonneg μ)
  rw [← abs_mul] at h1 h2 h3
  have hsum := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)
  have hle : 2 * M_T + 2 * C_T + 2 * M_T * (K_ν : ℝ) ≤ C := by dsimp only [C]; linarith
  have hnn : 0 ≤ ‖μ‖ * ‖w₀‖ * ‖z₁.val - z₂.val‖ ^ (α : ℝ) := by positivity
  exact hsum.trans (by dsimp only [d] at hsum; nlinarith [hle, hnn])

end

/-- **Step II**: Uniform boundary `C^{0,α}` Hölder estimate for `singleLayerGradLim`. -/
theorem exists_norm_singleLayerGradLim_sub_le {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ (cSide : ℝ) (μ : HolderSpace α (frontier Ω) ℝ) (z₁ z₂ : frontier Ω),
      ‖singleLayerGradLim hn hα₀ hα₁ hΩ cSide μ z₁ -
        singleLayerGradLim hn hα₀ hα₁ hΩ cSide μ z₂‖ ≤
        (|cSide| + 1) * C * ‖μ‖ * ‖z₁.val - z₂.val‖ ^ (α : ℝ) := by
  obtain ⟨K_ν, hK_ν⟩ := holder_nrm hn hα₁ hΩ
  obtain ⟨C_2, _, ht2⟩ := exists_t2_holder_diff hn hα₀ hα₁ hΩ
  obtain ⟨C_3, _, ht3⟩ := exists_t3_holder_diff hn hα₀ hα₁ hΩ
  obtain ⟨M_4, C_4, hM_4, hC_4, hT4_bd, hT4_diff⟩ := exists_t4_val_diff hn hα₀ hα₁ hΩ
  obtain ⟨M_5, C_5, hM_5, hC_5, hT5_bd, hT5_diff⟩ := exists_t5_val_diff hn hα₀ hα₁ hΩ
  obtain ⟨C_4', _, ht4⟩ := exists_t4_5_mul_diff hn hα₀ hα₁ hΩ hM_4.le hC_4.le _ hT4_bd hT4_diff
    fun z u₁ u₂ ↦ by simp_rw [map_sub, mul_sub]; exact (integral_sub (term4_int hn hα₀ hα₁ hΩ z u₁)
      (term4_int hn hα₀ hα₁ hΩ z u₂)).symm
  obtain ⟨C_5', _, ht5⟩ := exists_t4_5_mul_diff hn hα₀ hα₁ hΩ hM_5.le hC_5.le _ hT5_bd hT5_diff
    fun z u₁ u₂ ↦ by simp_rw [inner_sub_right, sub_mul]; exact (integral_sub
      (term5_int hn hα₀ hα₁ hΩ z u₁) (term5_int hn hα₀ hα₁ hΩ z u₂)).symm
  let C_rest := C_2 + C_3 + C_4' + C_5'; let C := 1 + (K_ν : ℝ) + C_rest
  refine ⟨C, by positivity, fun cSide μ z₁ z₂ ↦ ?_⟩
  rcases eq_or_ne z₁ z₂ with rfl | _hne
  · simp [Real.zero_rpow hα₀.ne']
  let ν := c1OutwardNormal (by omega : 0 < n) Ω; let d := ‖z₁.val - z₂.val‖
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w₀ ↦ ?_
  rw [sub_apply, Real.norm_eq_abs, singleLayerGradLim_apply, singleLayerGradLim_apply]
  have ht1 : |-(μ z₁ * ⟪w₀, ν z₁.val⟫_ℝ) * cSide - -(μ z₂ * ⟪w₀, ν z₂.val⟫_ℝ) * cSide| ≤
      |cSide| * (1 + (K_ν : ℝ)) * ‖μ‖ * ‖w₀‖ * d ^ (α : ℝ) := by
    rw [show -(μ z₁ * ⟪w₀, ν z₁.val⟫_ℝ) * cSide - -(μ z₂ * ⟪w₀, ν z₂.val⟫_ℝ) * cSide =
      -(μ z₁ * ⟪w₀, ν z₁.val⟫_ℝ - μ z₂ * ⟪w₀, ν z₂.val⟫_ℝ) * cSide by ring, abs_mul, abs_neg]
    exact (mul_le_mul_of_nonneg_right (mul_inner_nrm_diff_le hn hΩ hK_ν μ z₁ z₂ w₀)
      (abs_nonneg _)).trans_eq (by ring)
  rw [show ∀ a₁ a₂ a₃ a₄ a₅ b₁ b₂ b₃ b₄ b₅ : ℝ, (a₁ + a₂ + a₃ + a₄ + a₅) -
      (b₁ + b₂ + b₃ + b₄ + b₅) = (a₁ - b₁) + (a₂ - b₂) + (a₃ - b₃) + (a₄ - b₄) +
        (a₅ - b₅) from fun _ _ _ _ _ _ _ _ _ _ ↦ by ring]
  have hsum := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ht1 (ht2 μ z₁ z₂ w₀)))
      (ht3 μ z₁ z₂ w₀))) (ht4 μ z₁ z₂ w₀))) (ht5 μ z₁ z₂ w₀))
  have hle : |cSide| * (1 + (K_ν : ℝ)) + C_rest ≤ (|cSide| + 1) * C := by
    have h0 : 0 ≤ C_rest := by positivity
    dsimp only [C]; nlinarith [abs_nonneg cSide, show (0 : ℝ) ≤ (K_ν : ℝ) from K_ν.coe_nonneg, h0]
  dsimp only [C_rest] at hle; have hnn : 0 ≤ ‖μ‖ * d ^ (α : ℝ) * ‖w₀‖ := by positivity
  exact hsum.trans (by nlinarith [hle, hnn])

end StepII

section UniformGradientHolder

/-- **Step III**: Uniform `C^{0,α}` gradient Hölder bound for `Dv_Ω[μ]` on any side `U`
(`U ⊆ Ω` with `cSide = 1`, or `U ⊆ (closure Ω)ᶜ` with `cSide = 0`). -/
theorem exists_norm_fderiv_singleLayerPotential_sub_le {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ))
    (hα₁ : (α : ℝ) < 1) (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set (EuclideanSpace ℝ (Fin n))) (cSide : ℝ),
      ((U ⊆ Ω ∧ cSide = 1) ∨ (U ⊆ (closure Ω)ᶜ ∧ cSide = 0)) →
      ∀ (μ : HolderSpace α (frontier Ω) ℝ) (x₁ x₂ : EuclideanSpace ℝ (Fin n)),
        x₁ ∈ U → x₂ ∈ U →
        ‖fderiv ℝ (singleLayerPotential Ω (extFrontierFun Ω fun w ↦ μ w)) x₁ -
          fderiv ℝ (singleLayerPotential Ω (extFrontierFun Ω fun w ↦ μ w)) x₂‖ ≤
          (|cSide| + 1) * C * ‖μ‖ * ‖x₁ - x₂‖ ^ (α : ℝ) := by
  obtain ⟨K_ν, hK_ν⟩ := holder_nrm hn hα₁ hΩ
  obtain ⟨C₁, _, hstep1⟩ := exists_norm_fderiv_singleLayerPotential_sub_gradLim_le hn hα₀ hα₁ hΩ
  obtain ⟨C₂, _, hstep2⟩ := exists_norm_singleLayerGradLim_sub_le hn hα₀ hα₁ hΩ
  obtain ⟨C_df, hC_df, hdf⟩ := exists_norm_fderiv_laplaceFundamentalSolution_sub_le_of_two_mul_le hn
  obtain ⟨C_ext, _, hext_int⟩ := exists_integral_norm_sub_rpow_neg_compl_ball_le
    (by omega : 2 ≤ n) hΩ.isBoundedLipschitzDomain
    (by linarith [show (3 : ℝ) ≤ n from Nat.cast_le.mpr hn] : (n : ℝ) - 1 < (n : ℝ) - (α : ℝ))
  let C_case1 := 2 * C₁ * (5 : ℝ) ^ (α : ℝ) + C₂ * (11 : ℝ) ^ (α : ℝ)
  let C_case2 := (1 + 5 * (K_ν : ℝ)) * (3 : ℝ) ^ (α : ℝ) * C_df * C_ext * (2 : ℝ) ^ ((α : ℝ) - 1)
  let C := max C_case1 C_case2 + 1; refine ⟨C, by positivity, fun U cSide hU μ x₁ x₂ hx₁ hx₂ ↦ ?_⟩
  by_cases h12 : x₁ = x₂
  · subst h12; simp [Real.zero_rpow hα₀.ne']
  let d := ‖x₁ - x₂‖; have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr h12)
  have hside : ∀ x ∈ U, (x ∈ Ω ∧ cSide = 1) ∨ (x ∈ (closure Ω)ᶜ ∧ cSide = 0) := fun x hx ↦ by
    rcases hU with ⟨hUΩ, rfl⟩ | ⟨hUΩ, rfl⟩; exacts [Or.inl ⟨hUΩ hx, rfl⟩, Or.inr ⟨hUΩ hx, rfl⟩]
  obtain ⟨z₁, hz₁⟩ := exists_closest_frontier hΩ x₁
  obtain ⟨z₂, hz₂⟩ := exists_closest_frontier hΩ x₂
  by_cases hnear : min ‖x₁ - z₁.val‖ ‖x₂ - z₂.val‖ ≤ 4 * d
  · have hbds : ‖x₁ - z₁.val‖ ≤ 5 * d ∧ ‖x₂ - z₂.val‖ ≤ 5 * d := by
      rcases le_total ‖x₁ - z₁.val‖ ‖x₂ - z₂.val‖ with hm | hm
      · rw [min_eq_left hm] at hnear; exact ⟨by linarith, (hz₂ z₁.val z₁.property).trans
          ((tri_nrm x₂ x₁
          z₁.val).trans (by rw [norm_sub_rev x₂ x₁]; dsimp only [d] at hnear ⊢; linarith))⟩
      · rw [min_eq_right hm] at hnear; exact ⟨(hz₁ z₂.val z₂.property).trans
          ((tri_nrm x₁ x₂ z₂.val).trans
          (by dsimp only [d] at hnear ⊢; linarith)), by linarith⟩
    have hz12 : ‖z₁.val - z₂.val‖ ≤ 11 * d := by
      have h1 := tri_nrm z₁.val x₁ z₂.val; rw [norm_sub_rev z₁.val x₁] at h1
      linarith [tri_nrm x₁ x₂ z₂.val, hbds.1, hbds.2]
    have hp := fun (k : ℝ) {s : ℝ} (hs₀ : 0 ≤ s) (hs : s ≤ k * d) (hk : 0 ≤ k) ↦
      (Real.rpow_le_rpow hs₀ hs α.coe_nonneg).trans_eq (Real.mul_rpow hk hd.le)
    have h1 := (hstep1 cSide μ (hside x₁ hx₁) z₁ hz₁).trans
      (mul_le_mul_of_nonneg_left (hp 5 (norm_nonneg _) hbds.1 (by norm_num)) (by positivity))
    have h2 := (hstep1 cSide μ (hside x₂ hx₂) z₂ hz₂).trans
      (mul_le_mul_of_nonneg_left (hp 5 (norm_nonneg _) hbds.2 (by norm_num)) (by positivity))
    have h12s := (hstep2 cSide μ z₁ z₂).trans
      (mul_le_mul_of_nonneg_left (hp 11 (norm_nonneg _) hz12 (by norm_num)) (by positivity))
    have t1 := tri_nrm (fderiv ℝ (singleLayerPotential Ω (extFrontierFun Ω fun w ↦ μ w)) x₁)
      (singleLayerGradLim hn hα₀ hα₁ hΩ cSide μ z₁)
      (fderiv ℝ (singleLayerPotential Ω (extFrontierFun Ω fun w ↦ μ w)) x₂)
    have t2 := tri_nrm (singleLayerGradLim hn hα₀ hα₁ hΩ cSide μ z₁)
      (singleLayerGradLim hn hα₀ hα₁ hΩ cSide μ z₂)
      (fderiv ℝ (singleLayerPotential Ω (extFrontierFun Ω fun w ↦ μ w)) x₂)
    rw [norm_sub_rev (singleLayerGradLim hn hα₀ hα₁ hΩ cSide μ z₂)] at t2
    have hC1_le : C₁ * (5 : ℝ) ^ (α : ℝ) ≤ (|cSide| + 1) * (C₁ * (5 : ℝ) ^ (α : ℝ)) :=
      le_mul_of_one_le_left (by positivity) (by linarith [abs_nonneg cSide])
    have hcm : (|cSide| + 1) * C_case1 ≤ (|cSide| + 1) * C := by
      gcongr; exact (le_max_left _ _).trans (by dsimp only [C]; linarith)
    have hle : (2 * C₁ * (5 : ℝ) ^ (α : ℝ) + (|cSide| + 1) * C₂ * (11 : ℝ) ^ (α : ℝ)) *
        ‖μ‖ * d ^ (α : ℝ) ≤ (|cSide| + 1) * C * ‖μ‖ * d ^ (α : ℝ) := by
      gcongr; dsimp only [C_case1] at hcm; nlinarith [hC1_le, hcm]
    linarith [t1, t2, h1, h2, h12s, hle]
  · push Not at hnear; rw [lt_min_iff] at hnear
    have hx_fr : ∀ x ∈ U, x ∉ frontier Ω := fun x hx hfr ↦ by
      rcases hside x hx with ⟨hxΩ, _⟩ | ⟨hxc, _⟩
      exacts [(hΩ.isOpen.frontier_eq.symm ▸ hfr).2 hxΩ, hxc (frontier_subset_closure hfr)]
    have h4d : ∀ y ∈ frontier Ω, 4 * d < ‖x₂ - y‖ := fun y hy ↦ lt_of_lt_of_le hnear.2 (hz₂ y hy)
    have h3pow : ∀ y ∈ frontier Ω, ‖z₁.val - y‖ ^ (α : ℝ) ≤
        (3 : ℝ) ^ (α : ℝ) * ‖x₂ - y‖ ^ (α : ℝ) :=
      fun y hy ↦ (Real.rpow_le_rpow (norm_nonneg _) (by
        have h1 := tri_nrm z₁.val x₁ y; rw [norm_sub_rev z₁.val x₁] at h1
        linarith [tri_nrm x₁ x₂ y, hz₁ y hy, h4d y hy]) α.coe_nonneg).trans_eq
        (Real.mul_rpow (by norm_num) (norm_nonneg _))
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w₀ ↦ ?_
    rw [sub_apply, Real.norm_eq_abs, singleLayerPotential_fderiv_maue_eq hn hΩ μ
        (hx_fr x₁ hx₁) z₁.property
      w₀, singleLayerPotential_fderiv_maue_eq hn hΩ μ (hx_fr x₂ hx₂) z₁.property w₀]
    have hdl : ∀ x ∈ U, doubleLayerPotential (by omega : 0 < n) Ω (extFrontierFun Ω fun _ ↦ 1) x =
        cSide := fun x hx ↦ by
      rcases hside x hx with ⟨hxΩ, rfl⟩ | ⟨hxc, rfl⟩
      exacts [doubleLayerPotential_const_one_eq_one hn hα₀ hα₁ hΩ hxΩ,
        doubleLayerPotential_const_one_eq_zero hn hα₀ hα₁ hΩ hxc]
    rw [hdl x₁ hx₁, hdl x₂ hx₂, show ∀ s a b c d e f g h : ℝ, (s + a + b + c + d) -
        (s + e + f + g + h) = (a + b + c + d) - (e + f + g + h) from
      fun _ _ _ _ _ _ _ _ _ ↦ by ring]
    let C_B2 := (3 : ℝ) ^ (α : ℝ) * C_df * C_ext * (2 : ℝ) ^ ((α : ℝ) - 1)
    have h4 := abs_maueFour_diff_le_of_step hn hΩ hK_ν μ z₁ w₀ (C_B2 * d ^ (α : ℝ)) (by positivity)
      (fun y ↦ Df n (x₁ - y)) (fun y ↦ Df n (x₂ - y)) fun M₀ M_α a v _ hM_α ha_m hv_m h0 hbd ↦ by
        let σ := surfM Ω
        have h1 := int_mul_fderiv_notMem hn hΩ (hx_fr x₁ hx₁) M₀ ha_m hv_m h0
        have h2 := int_mul_fderiv_notMem hn hΩ (hx_fr x₂ hx₂) M₀ ha_m hv_m h0
        have hσ_eq : σ.restrict (ball x₂ (2 * d))ᶜ = σ :=
          Measure.restrict_eq_self_of_ae_mem (ae_surf fun y hy ↦ by
            rw [mem_compl_iff, mem_ball, not_lt, dist_eq_norm, norm_sub_rev]; linarith [h4d y hy])
        have hint_sub : ∫ y, (a y * Df n (x₁ - y) (v y) - a y * Df n (x₂ - y) (v y)) ∂σ =
            ∫ y in (ball x₂ (2 * d))ᶜ, a y * (Df n (x₁ - y) (v y) - Df n (x₂ - y) (v y)) ∂σ := by
          calc ∫ y, (a y * Df n (x₁ - y) (v y) - a y * Df n (x₂ - y) (v y)) ∂σ
              = ∫ y in (ball x₂ (2 * d))ᶜ, (a y * Df n (x₁ - y) (v y) -
                  a y * Df n (x₂ - y) (v y)) ∂σ := by conv_lhs => rw [← hσ_eq]
            _ = _ := setIntegral_congr_fun measurableSet_ball.compl fun _ _ ↦ by ring
        rw [← integral_sub h1 h2, hint_sub]
        refine (abs_setInt_compl_fderiv_diff_le hn hΩ d C_ext C_df ((3 : ℝ) ^ (α : ℝ) * M_α) hd
          (by positivity) hC_df (hext_int x₂ (by positivity : 0 < 2 * d)) hdf le_rfl
          (ae_surf fun y hy ↦ (hbd y hy).trans ((mul_le_mul_of_nonneg_left (h3pow y hy)
            hM_α).trans_eq (by ring))) ((h1.sub h2).integrableOn.congr_fun
              (fun _ _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_ball.compl)).trans_eq
          (by dsimp only [C_B2]; ring)
    dsimp only [maueFour] at h4
    have hle : (1 + 5 * (K_ν : ℝ)) * C_B2 ≤ (|cSide| + 1) * C :=
      ((by dsimp only [C_case2, C_B2]; exact le_of_eq (by ring) :
        (1 + 5 * (K_ν : ℝ)) * C_B2 ≤ C_case2).trans ((le_max_right _ _).trans
          (by dsimp only [C]; linarith))).trans (le_mul_of_one_le_left (by positivity)
            (by linarith [abs_nonneg cSide]))
    exact h4.trans (calc (1 + 5 * (K_ν : ℝ)) * (C_B2 * d ^ (α : ℝ)) * ‖μ‖ * ‖w₀‖
        = ((1 + 5 * (K_ν : ℝ)) * C_B2) * ‖μ‖ * d ^ (α : ℝ) * ‖w₀‖ := by ring
      _ ≤ (|cSide| + 1) * C * ‖μ‖ * d ^ (α : ℝ) * ‖w₀‖ := by gcongr)

end UniformGradientHolder

end PaperLib.Analysis.PDE.SchauderLayerFoundation

end
