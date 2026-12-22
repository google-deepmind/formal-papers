/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Holder.BoundaryC1Holder
public import PaperLib.Analysis.PDE.HarmonicLayerPotential.Defs
public import PaperLib.Analysis.PDE.SchauderLayerFoundation.MaueIntegration
public import PaperLib.Analysis.PDE.SchauderLayerFoundation.SingleLayerLimit

import PaperLib.Analysis.Holder.BoundaryTrace
import PaperLib.Analysis.Holder.CkDomainNormal
import PaperLib.Analysis.Holder.HarmonicC1Holder
import PaperLib.Analysis.PDE.SchauderLayerFoundation.ChartSurfaceIntegration
import PaperLib.Analysis.PDE.SchauderLayerFoundation.ChartGeometry
import PaperLib.Analysis.PDE.SchauderLayerFoundation.SingleLayerKernel
import PaperLib.Analysis.PDE.SchauderLayerFoundation.WeaklySingularKernels
import PaperLib.Analysis.PDE.SchauderLayerFoundation.WeaklySingularOps
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Tangential Kernel Interpolation and Boundary-Limit Decomposition

This module isolates the weakly singular tangential commutator kernel
`tkerIntegrand hn Ω k j x f y = ∂_k S_n(x - y) ⟪ν_Ω(y) - ν_Ω(x), e_j⟫_ℝ extFrontierFun Ω f y`
on bounded `C^{1,α}` domains `Ω ⊆ ℝⁿ` (`n ≥ 3`, `0 < α < 1`), establishes its `C^{0,α}(∂Ω)`
mapping and `C^{0,α}`/`C⁰` interpolation inequality (`exists_tkerCLM_and_interp`), and proves the
Maue boundary-limit tangential-gradient decomposition (`wPlus_tang_grad_sub_half_eq`).

All declarations rely only on standard Lean axioms.

## Main definitions

* `PaperLib.Analysis.PDE.SchauderLayerFoundation.tkerIntegrand`: commutator integrand pairing
  `∂_k S_n(x - y)` with `⟪ν_Ω(y) - ν_Ω(x), e_j⟫_ℝ`.

## Main results

* `PaperLib.Analysis.PDE.SchauderLayerFoundation.sum_single_inner_smul`,
  `PaperLib.Analysis.PDE.SchauderLayerFoundation.sum_ofLp_single_smul`: orthonormal standard-basis
  expansions in `EuclideanSpace ℝ (Fin n)`.
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.isCompact_frontier_of_isBounded`:
  compactness of `frontier Ω`
  for bounded `Ω ⊆ ℝⁿ`.
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.integrable_doubleLayerKernel_mul_continuous`:
  integrability
  of the double-layer kernel against continuous boundary densities.
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.exists_tkerCLM_and_interp`: bounded linear operator
  realization of `tkerIntegrand` on `HolderSpace α (frontier Ω) ℝ` together with the quantitative
  interpolation bound `‖T f‖ ≤ C₀ η^α ‖f‖_{0,α} + C_η ‖f‖_0`.
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.wPlus_tang_grad_sub_half_eq`:
  decomposition of the interior
  limiting tangential gradient minus `(1/2) ∇_T μ` into `W_{∂Ω}` and the tangential commutator
  operators `T_{i,j}`.

## References

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  2nd ed., Springer, 1983 (Chapters 4 and 6).
* G. Folland, *Introduction to Partial Differential Equations*, 2nd ed., Princeton University Press,
  1995 (Chapter 3).
-/

public section

namespace PaperLib.Analysis.PDE.SchauderLayerFoundation

open MeasureTheory Metric Set Filter TauCeti TauCeti.PDE HolderPotential
open scoped Topology InnerProductSpace NNReal

/-- Standard-basis expansion in `EuclideanSpace ℝ (Fin n)` using inner products with
`EuclideanSpace.single i 1`. -/
theorem sum_single_inner_smul {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, inner ℝ (EuclideanSpace.single i (1 : ℝ)) v •
      EuclideanSpace.single i (1 : ℝ) = v := by
  simpa only [EuclideanSpace.basisFun_apply] using (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr' v

/-- Standard-basis expansion in `EuclideanSpace ℝ (Fin n)` using coordinates `v.ofLp i`. -/
theorem sum_ofLp_single_smul {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, v.ofLp i • EuclideanSpace.single i (1 : ℝ) = v := by
  refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) (sum_single_inner_smul v)
  congr 1; rw [PiLp.inner_apply]; simp [PiLp.single_apply]

/-- Compactness of `frontier Ω` for any bounded set `Ω ⊆ EuclideanSpace ℝ (Fin n)`. -/
theorem isCompact_frontier_of_isBounded {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : Bornology.IsBounded Ω) :
    IsCompact (frontier Ω) :=
  Metric.isCompact_of_isClosed_isBounded isClosed_frontier
    (hΩ.closure.subset frontier_subset_closure)

private theorem integrable_doubleLayerKernel_mul_of_notMem_frontier {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n)
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∉ frontier Ω) {μ : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ}
    (hμ_m : AEStronglyMeasurable μ (euclideanSurfaceMeasure Ω))
    (hM : ∀ᵐ y ∂(euclideanSurfaceMeasure Ω), |μ y| ≤ M) :
    Integrable (fun y ↦ fderiv ℝ (laplaceFundamentalSolution n) (x - y)
      (c1OutwardNormal (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) Ω y) * μ y)
      (euclideanSurfaceMeasure Ω) := by
  have hn₀ := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn
  have hint := integrable_fderiv_laplaceFundamentalSolution_of_notMem_frontier hn hΩ hx
  refine (hint.norm.const_mul (max M 0)).mono'
    (((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hint.aestronglyMeasurable.prodMk (aestronglyMeasurable_c1OutwardNormal hΩ))).mul hμ_m) ?_
  filter_upwards [ae_surface_of_frontier (fun y hy ↦
    norm_c1OutwardNormal (isC1Domain_of_isBoundedCkHolderDomain hΩ) hy), hM] with y hny hMy
  rw [Real.norm_eq_abs, abs_mul]
  have h1 := (fderiv ℝ (laplaceFundamentalSolution n) (x - y)).le_opNorm (c1OutwardNormal hn₀ Ω y)
  rw [hny, mul_one, Real.norm_eq_abs] at h1
  exact (mul_le_mul h1 (hMy.trans (le_max_left M 0)) (abs_nonneg _) (norm_nonneg _)).trans_eq
    (mul_comm _ _)

/-- Integrability of the double-layer kernel paired with `extFrontierFun Ω f` on `∂Ω` for every
continuous boundary density `f : frontier Ω → ℝ` and every point `x : EuclideanSpace ℝ (Fin n)`. -/
theorem integrable_doubleLayerKernel_mul_continuous {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ))
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (x : EuclideanSpace ℝ (Fin n))
    {f : frontier Ω → ℝ} (hf : Continuous f) :
    Integrable (fun y ↦ fderiv ℝ (laplaceFundamentalSolution n) (x - y)
      (c1OutwardNormal (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) Ω y) * extFrontierFun Ω f y)
      (euclideanSurfaceMeasure Ω) := by
  have : CompactSpace (frontier Ω) :=
    isCompact_iff_compactSpace.mp (isCompact_frontier_of_isBounded hΩ.isBounded)
  obtain ⟨M, hM0⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hmeas := aestronglyMeasurable_extFrontierFun_of_continuous hf
  have hM : ∀ᵐ y ∂(euclideanSurfaceMeasure Ω), |extFrontierFun Ω f y| ≤ M := by
    filter_upwards [ae_surface_of_frontier (fun y hy ↦ hy)] with y hy
    rw [extFrontierFun_of_mem _ hy]; exact hM0 ⟨y, hy⟩ (mem_univ _)
  by_cases hx : x ∈ frontier Ω
  · exact integrable_doubleLayerKernel_mul hn hα₀ hΩ hmeas hM hx
  · exact integrable_doubleLayerKernel_mul_of_notMem_frontier hn hΩ hx hmeas hM

private noncomputable def kernelConst (n : ℕ) : ℝ :=
  ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹

private theorem kernelConst_nonneg (n : ℕ) : 0 ≤ kernelConst n := by unfold kernelConst; positivity

private theorem norm_fderiv_laplace_le_of_le {n : ℕ} (hn : 3 ≤ n)
    {x y : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r) (hle : r ≤ ‖x - y‖) :
    ‖fderiv ℝ (laplaceFundamentalSolution n) (x - y)‖ ≤ kernelConst n * r ^ (1 - (n : ℝ)) := by
  have hne : x - y ≠ 0 := sub_ne_zero.mpr fun h ↦ by rw [h, sub_self, norm_zero] at hle; linarith
  rw [norm_fderiv_laplaceFundamentalSolution (by omega) hne]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr hle
    (by have : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith)) (kernelConst_nonneg n)

private theorem abs_fderiv_laplace_single_le_of_le {n : ℕ} (hn : 3 ≤ n) (k : Fin n)
    {x y : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r) (hle : r ≤ ‖x - y‖) :
    |fderiv ℝ (laplaceFundamentalSolution n) (x - y) (EuclideanSpace.single k (1 : ℝ))| ≤
      kernelConst n * r ^ (1 - (n : ℝ)) := by
  have h := (fderiv ℝ (laplaceFundamentalSolution n) (x - y)).le_opNorm (EuclideanSpace.single k 1)
  rw [PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs] at h
  exact h.trans (norm_fderiv_laplace_le_of_le hn hr hle)

private theorem norm_sub_ge_half_of_notMem_ball {n : ℕ} {x₁ x₂ y : EuclideanSpace ℝ (Fin n)}
    {r : ℝ} (h2d : 2 * ‖x₁ - x₂‖ ≤ r) (hy : y ∉ ball x₂ r) : r / 2 ≤ ‖x₁ - y‖ := by
  rw [mem_ball_iff_norm, not_lt, norm_sub_rev] at hy
  have htri := norm_sub_le_norm_sub_add_norm_sub x₂ x₁ y; rw [norm_sub_rev x₂ x₁] at htri; linarith

private theorem norm_sub_ge_of_notMem_two_ball {n : ℕ} {x₁ x₂ y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∉ ball x₂ (2 * ‖x₁ - x₂‖)) : ‖x₁ - x₂‖ ≤ ‖x₁ - y‖ := by
  linarith [norm_sub_ge_half_of_notMem_ball (x₁ := x₁) (x₂ := x₂) le_rfl hy]

private theorem norm_sub_ge_half_of_two_mul_le {n : ℕ} {x₁ x₂ y : EuclideanSpace ℝ (Fin n)}
    (h2d : 2 * ‖x₁ - x₂‖ ≤ ‖x₂ - y‖) : ‖x₂ - y‖ / 2 ≤ ‖x₁ - y‖ := by
  have htri := norm_sub_le_norm_sub_add_norm_sub x₂ x₁ y; rw [norm_sub_rev x₂ x₁] at htri; linarith

private theorem exists_norm_integral_fderiv_compl_ball_shift_le {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ))
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ x₁ ∈ frontier Ω, ∀ x₂ ∈ frontier Ω, ∀ r : ℝ,
      2 * ‖x₁ - x₂‖ ≤ r → 0 < r →
      ‖∫ y in (ball x₂ r)ᶜ,
        fderiv ℝ (laplaceFundamentalSolution n) (x₁ - y) ∂(euclideanSurfaceMeasure Ω)‖ ≤ C := by
  have : IsFiniteMeasure (euclideanSurfaceMeasure Ω) :=
    isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedCkHolderDomain hΩ
  let σ := euclideanSurfaceMeasure Ω; have hC_Φ := kernelConst_nonneg n
  obtain ⟨C_compl, _, hcompl⟩ :=
    exists_norm_integral_fderiv_laplaceFundamentalSolution_compl_ball_le hn hα₀ hΩ
  obtain ⟨C_σ, _, hσ⟩ := exists_surfaceMeasure_ball_le_of_isBoundedCkHolderDomain hΩ
  refine ⟨C_compl + kernelConst n * (2 ^ ((n : ℝ) - 1) + 1) * C_σ, by positivity,
    fun x₁ hx₁ x₂ _ r h2d hr ↦ ?_⟩
  let g := fun y ↦ fderiv ℝ (laplaceFundamentalSolution n) (x₁ - y)
  have hint_half : IntegrableOn g (ball x₁ (r / 2))ᶜ σ := IntegrableOn.of_bound (measure_lt_top _ _)
    ((measurable_fderiv ℝ (laplaceFundamentalSolution n)).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable.restrict
    (kernelConst n * (r / 2) ^ (1 - (n : ℝ))) (by
      filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
      rw [mem_compl_iff, mem_ball_iff_norm, not_lt, norm_sub_rev] at hy
      exact norm_fderiv_laplace_le_of_le hn (by positivity) hy)
  have hsub2 : (ball x₂ r)ᶜ ⊆ (ball x₁ (r / 2))ᶜ := fun y hy h1 ↦ by
    rw [mem_ball_iff_norm, norm_sub_rev] at h1; linarith [norm_sub_ge_half_of_notMem_ball h2d hy]
  have hsub1 : (ball x₁ r)ᶜ ⊆ (ball x₁ (r / 2))ᶜ :=
    compl_subset_compl.mpr (ball_subset_ball (by linarith))
  have hunion : (ball x₁ r)ᶜ ∪ (ball x₁ r \ ball x₂ r) =
    (ball x₂ r)ᶜ ∪ (ball x₂ r \ ball x₁ r) := by
    ext y; by_cases h1 : y ∈ ball x₁ r <;> by_cases h2 : y ∈ ball x₂ r <;> simp [h1, h2]
  have heq := setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ (mem_compl_iff _ _).mp h1
    ((Set.mem_sdiff _).mp h2).1) (measurableSet_ball.diff measurableSet_ball)
    (hint_half.mono_set hsub1) (hint_half.mono_set fun _ h ↦ hsub2 ((Set.mem_sdiff _).mp h).2)
  have heq2 := setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ (mem_compl_iff _ _).mp h1
    ((Set.mem_sdiff _).mp h2).1) (measurableSet_ball.diff measurableSet_ball)
    (hint_half.mono_set hsub2) (hint_half.mono_set fun _ h ↦ hsub1 ((Set.mem_sdiff _).mp h).2)
  rw [← hunion] at heq2
  have hinv : r ^ (1 - (n : ℝ)) * (r ^ (n - 1) : ℝ) = 1 := by
    rw [← Real.rpow_natCast r (n - 1), Nat.cast_sub (by omega), Nat.cast_one, ← Real.rpow_add hr]
    ring_nf; exact Real.rpow_zero r
  have hS1_bd : ‖∫ y in ball x₁ r \ ball x₂ r, g y ∂σ‖ ≤ kernelConst n * 2 ^ ((n : ℝ) - 1) * C_σ :=
    ((norm_setIntegral_le_of_norm_le_const (measure_lt_top σ _) fun y hy ↦
      norm_fderiv_laplace_le_of_le hn (by positivity) (norm_sub_ge_half_of_notMem_ball h2d
        ((Set.mem_sdiff _).mp hy).2)).trans (mul_le_mul_of_nonneg_left
      ((measureReal_mono Set.sdiff_subset).trans (hσ x₁ hr.le)) (by positivity))).trans_eq (by
      rw [Real.div_rpow hr.le zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two, neg_sub,
        show kernelConst n * (r ^ (1 - (n : ℝ)) * 2 ^ ((n : ℝ) - 1)) * (C_σ * r ^ (n - 1)) =
          kernelConst n * 2 ^ ((n : ℝ) - 1) * C_σ * (r ^ (1 - (n : ℝ)) * r ^ (n - 1)) by ring,
        hinv, mul_one])
  have hS2_bd : ‖∫ y in ball x₂ r \ ball x₁ r, g y ∂σ‖ ≤ kernelConst n * C_σ :=
    ((norm_setIntegral_le_of_norm_le_const (measure_lt_top σ _) fun y hy ↦
      norm_fderiv_laplace_le_of_le hn hr (by
        have := ((Set.mem_sdiff _).mp hy).2; rwa [mem_ball_iff_norm, not_lt, norm_sub_rev] at this))
      |>.trans (mul_le_mul_of_nonneg_left ((measureReal_mono (Set.sdiff_subset :
        ball x₂ r \ ball x₁ r ⊆ _)).trans (hσ x₂ hr.le)) (by positivity))).trans_eq (by
      rw [show kernelConst n * r ^ (1 - (n : ℝ)) * (C_σ * r ^ (n - 1)) =
        kernelConst n * C_σ * (r ^ (1 - (n : ℝ)) * r ^ (n - 1)) by ring, hinv, mul_one])
  change ‖∫ y in (ball x₂ r)ᶜ, g y ∂σ‖ ≤ _; rw [show ∫ y in (ball x₂ r)ᶜ, g y ∂σ =
    (∫ y in (ball x₁ r)ᶜ, g y ∂σ) + (∫ y in ball x₁ r \ ball x₂ r, g y ∂σ) -
      (∫ y in ball x₂ r \ ball x₁ r, g y ∂σ) from by rw [heq2] at heq; exact eq_sub_of_add_eq heq]
  exact ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    ((add_le_add (add_le_add (hcompl x₁ hx₁ r hr) hS1_bd) hS2_bd).trans_eq (by ring))

/-- Tangential commutator kernel integrand
`∂_k S_n(x - y) ⟪ν_Ω(y) - ν_Ω(x), e_j⟫_ℝ extFrontierFun Ω f y`. -/
@[expose]
noncomputable def tkerIntegrand {n : ℕ} (hn : 3 ≤ n) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (k j : Fin n) (x : EuclideanSpace ℝ (Fin n)) (f : frontier Ω → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let hn₀ := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn
  fderiv ℝ (laplaceFundamentalSolution n) (x - y) (EuclideanSpace.single k (1 : ℝ)) *
    inner ℝ (c1OutwardNormal hn₀ Ω y - c1OutwardNormal hn₀ Ω x)
      (EuclideanSpace.single j (1 : ℝ)) * extFrontierFun Ω f y

private theorem abs_inner_normal_sub_le {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    {Kν : ℝ≥0} (hKν : HolderOnWith Kν α (c1OutwardNormal
      (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω) (frontier Ω))
    (j : Fin n) {y x : EuclideanSpace ℝ (Fin n)} (hy : y ∈ frontier Ω) (hx : x ∈ frontier Ω) :
    |inner ℝ (c1OutwardNormal (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω y -
        c1OutwardNormal (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω x)
      (EuclideanSpace.single j (1 : ℝ))| ≤ (Kν : ℝ) * ‖x - y‖ ^ (α : ℝ) := by
  have hcs := abs_real_inner_le_norm (c1OutwardNormal (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim)
    Ω y - c1OutwardNormal (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω x)
    (EuclideanSpace.single j 1)
  rw [PiLp.norm_single, norm_one, mul_one] at hcs
  have hlip := hKν.dist_le hy hx; rw [dist_eq_norm, dist_eq_norm, norm_sub_rev y x] at hlip
  exact hcs.trans hlip

private theorem integrable_of_bound_rpow {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (z₀ : frontier Ω)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_m : AEStronglyMeasurable f (euclideanSurfaceMeasure Ω))
    {C : ℝ} (hbd : ∀ᵐ y ∂(euclideanSurfaceMeasure Ω),
      |f y| ≤ C * ‖z₀.val - y‖ ^ (-((n : ℝ) - 1 - (α : ℝ)))) :
    Integrable f (euclideanSurfaceMeasure Ω) := by
  obtain ⟨_, _, hsurf⟩ := integrable_norm_sub_rpow_neg_surfaceMeasure (by omega : 2 ≤ n)
    hΩ.isBoundedLipschitzDomain
    (show 0 ≤ (n : ℝ) - 1 - (α : ℝ) by have : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith)
    (by linarith)
  exact ((hsurf z₀.val).1.const_mul C).mono' hf_m (by simpa only [Real.norm_eq_abs] using hbd)

private theorem tker_ae_bd {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n)
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (k j : Fin n) (x : frontier Ω)
    {Kν : ℝ≥0} (hKν : HolderOnWith Kν α (c1OutwardNormal
      (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω) (frontier Ω))
    (f : frontier Ω → ℝ) {M : ℝ} (hM0 : 0 ≤ M) (hf : ∀ w : frontier Ω, |f w| ≤ M) :
    ∀ᵐ y ∂(euclideanSurfaceMeasure Ω), |tkerIntegrand hn Ω k j x.val f y| ≤
      (kernelConst n * (Kν : ℝ) * M) * ‖x.val - y‖ ^ (-((n : ℝ) - 1 - (α : ℝ))) := by
  have hC := kernelConst_nonneg n
  filter_upwards [ae_surface_of_frontier (fun y hy ↦ hy)] with y hy
  dsimp [tkerIntegrand]; rw [extFrontierFun_of_mem _ hy]
  by_cases hyx : y = x.val
  · simp only [hyx, sub_self, inner_zero_left, mul_zero, zero_mul, abs_zero]; positivity
  · have hpos := norm_sub_pos_iff.mpr (Ne.symm hyx)
    have hpow : ‖x.val - y‖ ^ (1 - (n : ℝ)) * ‖x.val - y‖ ^ (α : ℝ) =
        ‖x.val - y‖ ^ (-((n : ℝ) - 1 - (α : ℝ))) := by rw [← Real.rpow_add hpos]; congr 1; ring
    rw [abs_mul, abs_mul]
    exact (mul_le_mul (mul_le_mul (abs_fderiv_laplace_single_le_of_le hn k hpos le_rfl)
      (abs_inner_normal_sub_le hΩ hKν j hy x.property) (abs_nonneg _) (by positivity))
      (hf ⟨y, hy⟩) (abs_nonneg _) (by positivity)).trans_eq (by rw [← hpow]; ring)

private theorem integrable_tkerIntegrand {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (k j : Fin n) (x : frontier Ω)
    {f : frontier Ω → ℝ} (hf : Continuous f) {M : ℝ} (hM0 : 0 ≤ M)
    (hfM : ∀ w : frontier Ω, |f w| ≤ M) :
    Integrable (tkerIntegrand hn Ω k j x.val f) (euclideanSurfaceMeasure Ω) := by
  have hn₀ := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn
  obtain ⟨Kν, hKν⟩ := holderOnWith_c1OutwardNormal_of_isBoundedCkHolderDomain hα₁.le hΩ
  have hmeas : AEStronglyMeasurable (tkerIntegrand hn Ω k j x.val f) (euclideanSurfaceMeasure Ω) :=
    (((((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)).continuous.measurable.comp
      (measurable_fderiv ℝ (laplaceFundamentalSolution n))).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable).mul
      (((innerSL ℝ (EuclideanSpace.single j 1)).continuous.comp_aestronglyMeasurable
        ((aestronglyMeasurable_c1OutwardNormal hΩ).sub (aestronglyMeasurable_const :
          AEStronglyMeasurable (fun _ ↦ c1OutwardNormal hn₀ Ω x.val) _))).congr
        (Eventually.of_forall fun y ↦ by simp [innerSL_apply_apply, real_inner_comm]))).mul
      (aestronglyMeasurable_extFrontierFun_of_continuous hf)
  exact integrable_of_bound_rpow hn hα₀ hα₁ hΩ x hmeas (tker_ae_bd hn hΩ k j x hKν f hM0 hfM)

private theorem tker_tA_compl_bound {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n)
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (k j : Fin n)
    (Kν : ℝ≥0) (hKν : HolderOnWith Kν α (c1OutwardNormal
      (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω) (frontier Ω))
    (C_loc C_shift : ℝ)
    (hball : ∀ x : EuclideanSpace ℝ (Fin n), ∀ {δ : ℝ}, 0 < δ →
      IntegrableOn (fun y ↦ ‖x - y‖ ^ (-((n : ℝ) - 1 - (α : ℝ)))) (ball x δ)
        (euclideanSurfaceMeasure Ω) ∧
      ∫ y in ball x δ, ‖x - y‖ ^ (-((n : ℝ) - 1 - (α : ℝ))) ∂(euclideanSurfaceMeasure Ω) ≤
        C_loc * δ ^ ((n : ℝ) - 1 - ((n : ℝ) - 1 - (α : ℝ))))
    (hshift : ∀ x₁ ∈ frontier Ω, ∀ x₂ ∈ frontier Ω, ∀ r : ℝ, 2 * ‖x₁ - x₂‖ ≤ r → 0 < r →
      ‖∫ y in (ball x₂ r)ᶜ,
        fderiv ℝ (laplaceFundamentalSolution n) (x₁ - y) ∂(euclideanSurfaceMeasure Ω)‖ ≤ C_shift)
    {η : ℝ} (hη : 0 < η) (f : HolderSpace α (frontier Ω) ℝ) {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hfM₀ : ∀ w : frontier Ω, |f w| ≤ M₀) {x₁ x₂ : frontier Ω}
    (hd_pos : 0 < ‖x₁.val - x₂.val‖) (hd_lt : 2 * ‖x₁.val - x₂.val‖ < η) :
    let hn₀ := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn; let d := ‖x₁.val - x₂.val‖
    let tA : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
      fderiv ℝ (laplaceFundamentalSolution n) (x₁.val - y) (EuclideanSpace.single k (1 : ℝ)) *
        inner ℝ (c1OutwardNormal hn₀ Ω x₂.val - c1OutwardNormal hn₀ Ω x₁.val)
          (EuclideanSpace.single j (1 : ℝ)) * extFrontierFun Ω (fun w ↦ f w) y
    IntegrableOn tA (ball x₂.val (2 * d))ᶜ (euclideanSurfaceMeasure Ω) ∧
    |∫ y in (ball x₂.val (2 * d))ᶜ, tA y ∂(euclideanSurfaceMeasure Ω)| ≤
      (kernelConst n * 2 ^ ((n : ℝ) - 1) * (Kν : ℝ) * C_loc * η ^ (α : ℝ) * ‖f‖ +
        (kernelConst n * (η / 2) ^ (1 - (n : ℝ)) * (Kν : ℝ) *
          ((euclideanSurfaceMeasure Ω).real Set.univ) + 2 * (Kν : ℝ) * C_shift) * M₀) *
        d ^ (α : ℝ) := by
  have : IsFiniteMeasure (euclideanSurfaceMeasure Ω) :=
    isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedCkHolderDomain hΩ
  let σ := euclideanSurfaceMeasure Ω; let hn₀ := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn
  have hC_Φ := kernelConst_nonneg n; let d := ‖x₁.val - x₂.val‖
  let A := ball x₂.val η \ ball x₂.val (2 * d); have hA_meas : MeasurableSet A :=
    measurableSet_ball.diff measurableSet_ball
  let ek := EuclideanSpace.single k (1 : ℝ)
  let cA : ℝ := inner ℝ (c1OutwardNormal hn₀ Ω x₂.val - c1OutwardNormal hn₀ Ω x₁.val)
    (EuclideanSpace.single j (1 : ℝ))
  have hcA : |cA| ≤ (Kν : ℝ) * d ^ (α : ℝ) :=
      abs_inner_normal_sub_le hΩ hKν j x₂.property x₁.property
  have hA_sub : A ⊆ (ball x₂.val (2 * d))ᶜ := fun _ hy ↦ ((Set.mem_sdiff _).mp hy).2
  have hsub_compl : (ball x₂.val η)ᶜ ⊆ (ball x₂.val (2 * d))ᶜ :=
    compl_subset_compl.mpr (ball_subset_ball hd_lt.le)
  have hA_eq : (ball x₂.val (2 * d))ᶜ = A ∪ (ball x₂.val η)ᶜ := by
    ext y; simp only [A, mem_union, Set.mem_sdiff, mem_compl_iff]
    by_cases hy : y ∈ ball x₂.val η
    · simp [hy]
    · simp [hy, show y ∉ ball x₂.val (2 * d) from fun h ↦ hy (ball_subset_ball hd_lt.le h)]
  let g₁ := fun y ↦ fderiv ℝ (laplaceFundamentalSolution n) (x₁.val - y)
  have hg₁_meas : AEStronglyMeasurable g₁ σ := ((measurable_fderiv ℝ
    (laplaceFundamentalSolution n)).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  have hg₁_ek : AEStronglyMeasurable (fun y ↦ g₁ y ek) σ :=
    (ContinuousLinearMap.apply ℝ ℝ ek).continuous.comp_aestronglyMeasurable hg₁_meas
  have hg₁_int : IntegrableOn g₁ (ball x₂.val (2 * d))ᶜ σ := IntegrableOn.of_bound
    (measure_lt_top _ _) hg₁_meas.restrict (kernelConst n * d ^ (1 - (n : ℝ))) (by
      filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
      exact norm_fderiv_laplace_le_of_le hn hd_pos (norm_sub_ge_of_notMem_two_ball hy))
  let extf := extFrontierFun Ω fun w ↦ f w; let tA := fun y ↦ g₁ y ek * cA * extf y
  have htA_int : IntegrableOn tA (ball x₂.val (2 * d))ᶜ σ := IntegrableOn.of_bound
    (measure_lt_top _ _) ((hg₁_ek.mul aestronglyMeasurable_const).mul
      (aestronglyMeasurable_extFrontierFun_of_continuous f.continuous)).restrict
    (kernelConst n * d ^ (1 - (n : ℝ)) * |cA| * M₀) (by
      filter_upwards [ae_restrict_mem measurableSet_ball.compl,
        ae_restrict_of_ae (ae_surface_of_frontier (fun y hy ↦ hy))] with y hy_c hy
      simp only [tA, Real.norm_eq_abs, abs_mul, extf, extFrontierFun_of_mem _ hy]
      have h1 := abs_fderiv_laplace_single_le_of_le hn k hd_pos
        (norm_sub_ge_of_notMem_two_ball hy_c)
      have h3 := hfM₀ ⟨y, hy⟩; gcongr)
  change IntegrableOn tA (ball x₂.val (2 * d))ᶜ σ ∧ |∫ y in (ball x₂.val (2 * d))ᶜ, tA y ∂σ| ≤ _
  refine ⟨htA_int, ?_⟩
  let tA_diff := fun y ↦ g₁ y ek * cA * (extf y - f x₂)
  let tA_const := fun y ↦ g₁ y ek * cA * f x₂
  have htA_const_int : IntegrableOn tA_const A σ := IntegrableOn.of_bound (measure_lt_top _ _)
    ((hg₁_ek.mul aestronglyMeasurable_const).mul aestronglyMeasurable_const).restrict
    (kernelConst n * d ^ (1 - (n : ℝ)) * |cA| * |f x₂|) (by
      filter_upwards [ae_restrict_mem hA_meas] with y hyA
      dsimp [tA_const]; rw [abs_mul, abs_mul]
      have h1 := abs_fderiv_laplace_single_le_of_le hn k hd_pos
        (norm_sub_ge_of_notMem_two_ball ((Set.mem_sdiff _).mp hyA).2); gcongr)
  have htA_diff_int : IntegrableOn tA_diff A σ := ((htA_int.mono_set hA_sub).sub
    htA_const_int).congr_fun (fun y _ ↦ by dsimp [tA, tA_diff, tA_const]; ring) hA_meas
  have hdiff_bd : |∫ y in A, tA_diff y ∂σ| ≤
      kernelConst n * 2 ^ ((n : ℝ) - 1) * (Kν : ℝ) * C_loc * η ^ (α : ℝ) * ‖f‖ * d ^ (α : ℝ) := by
    have hbd_ae : ∀ᵐ y ∂σ.restrict A, |tA_diff y| ≤
        (kernelConst n * 2 ^ ((n : ℝ) - 1) * (Kν : ℝ) * ‖f‖ * d ^ (α : ℝ)) *
          ‖x₂.val - y‖ ^ (-((n : ℝ) - 1 - (α : ℝ))) := by
      filter_upwards [ae_restrict_mem hA_meas,
        ae_restrict_of_ae (ae_surface_of_frontier (fun y hy ↦ hy))] with y hyA hy
      dsimp [tA_diff, extf]; rw [extFrontierFun_of_mem _ hy, abs_mul, abs_mul]
      have h2d : 2 * d ≤ ‖x₂.val - y‖ := by
        have := ((Set.mem_sdiff _).mp hyA).2; rwa [mem_ball_iff_norm, not_lt, norm_sub_rev] at this
      have hx2y_pos : 0 < ‖x₂.val - y‖ := lt_of_lt_of_le (by positivity) h2d
      have h1 : |g₁ y ek| ≤ kernelConst n * 2 ^ ((n : ℝ) - 1) * ‖x₂.val - y‖ ^ (1 - (n : ℝ)) := by
        have h10 := abs_fderiv_laplace_single_le_of_le hn k (half_pos hx2y_pos)
          (norm_sub_ge_half_of_two_mul_le h2d)
        rw [Real.div_rpow hx2y_pos.le zero_le_two, div_eq_mul_inv,
          ← Real.rpow_neg zero_le_two, neg_sub] at h10; exact h10.trans_eq (by ring)
      have hf_diff : |f ⟨y, hy⟩ - f x₂| ≤ ‖f‖ * ‖x₂.val - y‖ ^ (α : ℝ) := by
        have hh := (HolderSpace.holderWith_nnnorm f).dist_le ⟨y, hy⟩ x₂
        rwa [Real.dist_eq, Subtype.dist_eq, dist_eq_norm, norm_sub_rev y x₂.val] at hh
      have hpow : ‖x₂.val - y‖ ^ (1 - (n : ℝ)) * ‖x₂.val - y‖ ^ (α : ℝ) =
          ‖x₂.val - y‖ ^ (-((n : ℝ) - 1 - (α : ℝ))) := by
              rw [← Real.rpow_add hx2y_pos]; congr 1; ring
      exact (mul_le_mul (mul_le_mul h1 hcA (abs_nonneg _) (by positivity)) hf_diff (abs_nonneg _)
        (by positivity)).trans_eq (by rw [← hpow]; ring)
    have hball_η := hball x₂.val hη; have hball_le := hball_η.2
    rw [show (n : ℝ) - 1 - ((n : ℝ) - 1 - (α : ℝ)) = (α : ℝ) by ring] at hball_le
    exact (abs_setIntegral_mono_rpow (Ω := Ω) (by positivity) Set.sdiff_subset
      hball_η.1 hball_le htA_diff_int hbd_ae).trans_eq (by ring)
  have hconst_bd : |∫ y in A, tA_const y ∂σ| ≤ 2 * (Kν : ℝ) * C_shift * M₀ * d ^ (α : ℝ) := by
    have hA_norm : ‖∫ y in A, g₁ y ∂σ‖ ≤ 2 * C_shift := by
      have h1 := setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦
        (mem_compl_iff _ _).mp h2 ((Set.mem_sdiff _).mp h1).1) measurableSet_ball.compl
        (hg₁_int.mono_set hA_sub) (hg₁_int.mono_set hsub_compl)
      rw [← hA_eq] at h1; rw [eq_sub_of_add_eq h1.symm]; dsimp only [g₁]
      exact (norm_sub_le _ _).trans ((add_le_add (hshift x₁.val x₁.property x₂.val x₂.property
          (2 * d) le_rfl
        (by positivity)) (hshift x₁.val x₁.property x₂.val x₂.property η hd_lt.le hη)).trans_eq
            (by ring))
    have hne : |((∫ y in A, g₁ y ∂σ) ek)| ≤ 2 * C_shift := by
      have hle := (∫ y in A, g₁ y ∂σ).le_opNorm ek
      rw [PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs] at hle; exact hle.trans hA_norm
    rw [show ∫ y in A, tA_const y ∂σ = (cA * f x₂) * ((∫ y in A, g₁ y ∂σ) ek) by
      rw [ContinuousLinearMap.integral_apply (hg₁_int.mono_set hA_sub), ← integral_const_mul]
      exact setIntegral_congr_fun hA_meas fun y _ ↦ by dsimp [tA_const]; ring, abs_mul, abs_mul]
    exact (mul_le_mul (mul_le_mul hcA (hfM₀ x₂) (abs_nonneg _) (by positivity)) hne
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hfar_bd : |∫ y in (ball x₂.val η)ᶜ, tA y ∂σ| ≤
      kernelConst n * (η / 2) ^ (1 - (n : ℝ)) * (Kν : ℝ) * (σ.real Set.univ) * M₀ *
        d ^ (α : ℝ) := (abs_setIntegral_le_of_ae_le_const (Set.subset_univ _)
    (htA_int.mono_set hsub_compl) (M := kernelConst n * (η / 2) ^ (1 - (n : ℝ)) * (Kν : ℝ) * M₀ *
      d ^ (α : ℝ)) (by positivity) (by
      filter_upwards [ae_restrict_mem measurableSet_ball.compl,
        ae_restrict_of_ae (ae_surface_of_frontier (fun y hy ↦ hy))] with y hy_c hy
      simp only [tA, abs_mul, extf, extFrontierFun_of_mem _ hy]
      have h1 := abs_fderiv_laplace_single_le_of_le hn k (by positivity)
        (norm_sub_ge_half_of_notMem_ball (by linarith) hy_c)
      exact (mul_le_mul (mul_le_mul h1 hcA (abs_nonneg _) (by positivity))
        (hfM₀ ⟨y, hy⟩) (abs_nonneg _) (by positivity)).trans_eq (by ring))
    (measureReal_mono Set.Subset.rfl)).trans_eq (by ring)
  rw [show ∫ y in (ball x₂.val (2 * d))ᶜ, tA y ∂σ = ((∫ y in A, tA_diff y ∂σ) +
      (∫ y in A, tA_const y ∂σ)) + (∫ y in (ball x₂.val η)ᶜ, tA y ∂σ) by
    rw [hA_eq, setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦
      (mem_compl_iff _ _).mp h2 ((Set.mem_sdiff _).mp h1).1) measurableSet_ball.compl
      (htA_int.mono_set hA_sub) (htA_int.mono_set hsub_compl), ← integral_add htA_diff_int
      htA_const_int]
    congr 1; exact setIntegral_congr_fun hA_meas fun y _ ↦ by dsimp [tA, tA_diff, tA_const]; ring]
  exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add hdiff_bd hconst_bd)) hfar_bd)).trans_eq (by ring)

/-- Existence of a bounded linear endomorphism `T` of `HolderSpace α (frontier Ω) ℝ` realizing
the tangential commutator kernel `tkerIntegrand`, together with the `C^{0,α}`/`C⁰` interpolation
estimate `‖T f‖ ≤ C₀ η^α ‖f‖ + C_η ‖inc₀ f‖` for all `η > 0`. -/
theorem exists_tkerCLM_and_interp {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (k j : Fin n) :
    let _ : BoundedSpace (frontier Ω) :=
      boundedSpace_val_set_iff.mpr (hΩ.isBounded.closure.subset frontier_subset_closure)
    ∃ T : HolderSpace α (frontier Ω) ℝ →L[ℝ] HolderSpace α (frontier Ω) ℝ,
      (∀ f (z : frontier Ω), T f z =
        ∫ y, tkerIntegrand hn Ω k j z.val (fun w ↦ f w) y ∂(euclideanSurfaceMeasure Ω)) ∧
      ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ η : ℝ, 0 < η → ∃ Cη : ℝ, 0 ≤ Cη ∧
        ∀ f : HolderSpace α (frontier Ω) ℝ, ‖T f‖ ≤ C₀ * η ^ (α : ℝ) * ‖f‖ +
          Cη * ‖HolderSpace.inclusionL (α := α) (β := 0) bot_le f‖ := by
  have : BoundedSpace (frontier Ω) :=
    boundedSpace_val_set_iff.mpr (hΩ.isBounded.closure.subset frontier_subset_closure)
  have : IsFiniteMeasure (euclideanSurfaceMeasure Ω) :=
    isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedCkHolderDomain hΩ
  let σ := euclideanSurfaceMeasure Ω; have hn₀ := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn
  have hlip := hΩ.isBoundedLipschitzDomain; have hC_Φ := kernelConst_nonneg n
  have hβ0 : 0 ≤ (n : ℝ) - 1 - (α : ℝ) := by have : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
  obtain ⟨Kν, hKν⟩ := holderOnWith_c1OutwardNormal_of_isBoundedCkHolderDomain hα₁.le hΩ
  obtain ⟨C_diffPhi, _, hdiffPhi⟩ :=
    exists_norm_fderiv_laplaceFundamentalSolution_sub_le_of_two_mul_le hn
  obtain ⟨C_loc, _, hball⟩ :=
    exists_integral_norm_sub_rpow_neg_ball_le (by omega) hlip hβ0 (by linarith)
  obtain ⟨C_surf, _, hsurf⟩ :=
    integrable_norm_sub_rpow_neg_surfaceMeasure (by omega) hlip hβ0 (by linarith)
  obtain ⟨C_ext, _, hext⟩ := exists_integral_norm_sub_rpow_neg_compl_ball_le (by omega) hlip
    (show (n : ℝ) - 1 < (n : ℝ) - (α : ℝ) by linarith)
  obtain ⟨C_shift, _, hshift⟩ := exists_norm_integral_fderiv_compl_ball_shift_le hn hα₀ hΩ
  let inc0 := HolderSpace.inclusionL (X := frontier Ω) (Y := ℝ) (α := α) (β := 0) bot_le
  have hinc0_pt : ∀ (f : HolderSpace α (frontier Ω) ℝ) (w : frontier Ω), |f w| ≤ ‖inc0 f‖ :=
    fun f w ↦ by
    have h := HolderSpace.norm_apply_le (inc0 f) w
    dsimp only [inc0] at h; rwa [HolderSpace.inclusionL_apply, Real.norm_eq_abs] at h
  have htker_int : ∀ (f : HolderSpace α (frontier Ω) ℝ) (z : frontier Ω),
      Integrable (tkerIntegrand hn Ω k j z.val (fun w ↦ f w)) σ := fun f z ↦
    integrable_tkerIntegrand hn hα₀ hα₁ hΩ k j z f.continuous (norm_nonneg _) (hinc0_pt f)
  let C_sup : ℝ := kernelConst n * (Kν : ℝ) * C_surf
  have hsup : ∀ (f : HolderSpace α (frontier Ω) ℝ) (z : frontier Ω),
      |∫ y, tkerIntegrand hn Ω k j z.val (fun w ↦ f w) y ∂σ| ≤ C_sup * ‖inc0 f‖ := fun f z ↦ by
    calc _ ≤ ∫ y, |tkerIntegrand hn Ω k j z.val (fun w ↦ f w) y| ∂σ := abs_integral_le_integral_abs
      _ ≤ ∫ y, (kernelConst n * (Kν : ℝ) * ‖inc0 f‖) * ‖z.val - y‖ ^ (-((n : ℝ) - 1 -
          (α : ℝ))) ∂σ :=
            integral_mono_ae (htker_int f z).abs ((hsurf z.val).1.const_mul _)
              (tker_ae_bd hn hΩ k j z hKν (fun w ↦ f w) (norm_nonneg _) (hinc0_pt f))
      _ = (kernelConst n * (Kν : ℝ) * ‖inc0 f‖) *
            ∫ y, ‖z.val - y‖ ^ (-((n : ℝ) - 1 - (α : ℝ))) ∂σ := integral_const_mul _ _
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hsurf z.val).2 (by positivity)).trans_eq
            (by dsimp [C_sup]; ring)
  let C₀ : ℝ := kernelConst n * 2 ^ ((n : ℝ) - 1) * (Kν : ℝ) * C_loc
  have hinterp : ∀ η : ℝ, 0 < η → ∃ Cη : ℝ, 0 ≤ Cη ∧ ∀ (f : HolderSpace α (frontier Ω) ℝ)
      (x₁ x₂ : frontier Ω), |(∫ y, tkerIntegrand hn Ω k j x₁.val (fun w ↦ f w) y ∂σ) -
        (∫ y, tkerIntegrand hn Ω k j x₂.val (fun w ↦ f w) y ∂σ)| ≤
        (C₀ * η ^ (α : ℝ) * ‖f‖ + Cη * ‖inc0 f‖) * dist x₁ x₂ ^ (α : ℝ) := by
    intro η hη
    let C_far := kernelConst n * (η / 2) ^ (1 - (n : ℝ)) * (Kν : ℝ) * (σ.real Set.univ)
    let M_in := C_loc * (3 ^ (α : ℝ) + 2 ^ (α : ℝ)) * kernelConst n * (Kν : ℝ) +
      C_diffPhi * (Kν : ℝ) * C_ext * 2 ^ ((α : ℝ) - 1) + C_far + 2 * (Kν : ℝ) * C_shift
    let Cη := max (2 * C_sup / (η / 2) ^ (α : ℝ)) M_in
    refine ⟨Cη, by positivity, fun f x₁ x₂ ↦ ?_⟩
    by_cases hdist0 : dist x₁ x₂ = 0
    · rw [dist_eq_zero.mp hdist0, sub_self, abs_zero, dist_self]; positivity
    · have hd_pos : 0 < dist x₁ x₂ := lt_of_le_of_ne dist_nonneg (Ne.symm hdist0)
      rw [Subtype.dist_eq, dist_eq_norm] at hd_pos ⊢
      by_cases hd_big : η / 2 ≤ ‖x₁.val - x₂.val‖
      · have hpow := Real.rpow_le_rpow (by positivity) hd_big α.coe_nonneg
        have hp : 0 < (η / 2) ^ (α : ℝ) := Real.rpow_pos_of_pos (by positivity) _
        have hle : 2 * C_sup ≤ Cη * ‖x₁.val - x₂.val‖ ^ (α : ℝ) := by
          have : 2 * C_sup / (η / 2) ^ (α : ℝ) ≤ Cη := le_max_left _ _
          calc 2 * C_sup = (2 * C_sup / (η / 2) ^ (α : ℝ)) * (η / 2) ^ (α : ℝ) := by field_simp
            _ ≤ Cη * ‖x₁.val - x₂.val‖ ^ (α : ℝ) := by gcongr
        have h0 : 0 ≤ C₀ * η ^ (α : ℝ) * ‖f‖ := by positivity
        calc _ ≤ |∫ y, tkerIntegrand hn Ω k j x₁.val (fun w ↦ f w) y ∂σ| +
                |∫ y, tkerIntegrand hn Ω k j x₂.val (fun w ↦ f w) y ∂σ| := abs_sub _ _
          _ ≤ 2 * C_sup * ‖inc0 f‖ := by linarith [hsup f x₁, hsup f x₂]
          _ ≤ Cη * ‖x₁.val - x₂.val‖ ^ (α : ℝ) * ‖inc0 f‖ := by gcongr
          _ ≤ _ := by nlinarith [Real.rpow_nonneg (norm_nonneg (x₁.val - x₂.val)) (α : ℝ)]
      · push Not at hd_big; let d := ‖x₁.val - x₂.val‖
        let F₁ := tkerIntegrand hn Ω k j x₁.val (fun w ↦ f w)
        let F₂ := tkerIntegrand hn Ω k j x₂.val (fun w ↦ f w)
        have hF₁ := htker_int f x₁; have hF₂ := htker_int f x₂
        have hball_bd := abs_integral_ball_sub_le_of_rpow_le (α := α) hball (by positivity) hd_pos
          hF₁ hF₂ (tker_ae_bd hn hΩ k j x₁ hKν (fun w ↦ f w) (norm_nonneg _) (hinc0_pt f))
          (tker_ae_bd hn hΩ k j x₂ hKν (fun w ↦ f w) (norm_nonneg _) (hinc0_pt f))
        let ek := EuclideanSpace.single k (1 : ℝ); let ej := EuclideanSpace.single j (1 : ℝ)
        let tA := fun y ↦ fderiv ℝ (laplaceFundamentalSolution n) (x₁.val - y) ek *
          inner ℝ (c1OutwardNormal hn₀ Ω x₂.val - c1OutwardNormal hn₀ Ω x₁.val) ej *
          extFrontierFun Ω (fun w ↦ f w) y
        let tB := fun y ↦ (fderiv ℝ (laplaceFundamentalSolution n) (x₁.val - y) ek -
            fderiv ℝ (laplaceFundamentalSolution n) (x₂.val - y) ek) *
          inner ℝ (c1OutwardNormal hn₀ Ω y - c1OutwardNormal hn₀ Ω x₂.val) ej *
          extFrontierFun Ω (fun w ↦ f w) y
        have htAB : ∀ y, (F₁ - F₂) y = tA y + tB y := fun y ↦ by
          dsimp [F₁, F₂, tkerIntegrand, tA, tB, ek, ej]
          rw [show c1OutwardNormal hn₀ Ω y - c1OutwardNormal hn₀ Ω x₁.val =
            (c1OutwardNormal hn₀ Ω y - c1OutwardNormal hn₀ Ω x₂.val) +
              (c1OutwardNormal hn₀ Ω x₂.val - c1OutwardNormal hn₀ Ω x₁.val) by abel,
            inner_add_left]; ring
        obtain ⟨htA_int, htA_bd⟩ := tker_tA_compl_bound hn hΩ k j Kν hKν C_loc C_shift
          hball hshift hη f (norm_nonneg _) (hinc0_pt f) hd_pos (by linarith)
        have htB_int : IntegrableOn tB (ball x₂.val (2 * d))ᶜ σ :=
          ((hF₁.sub hF₂).integrableOn.sub htA_int).congr_fun (fun y _ ↦ by
            change F₁ y - F₂ y - tA y = tB y; have := htAB y; dsimp [Pi.sub_apply] at this
            linarith) measurableSet_ball.compl
        have htB_bd : |∫ y in (ball x₂.val (2 * d))ᶜ, tB y ∂σ| ≤
            C_diffPhi * (Kν : ℝ) * C_ext * 2 ^ ((α : ℝ) - 1) * ‖inc0 f‖ * d ^ (α : ℝ) := by
          refine (abs_setIntegral_compl_ball_rpow_le (α := α) (Ω := Ω)
            (C_f := C_diffPhi * (Kν : ℝ) * ‖inc0 f‖) hd_pos (by positivity)
            (hext x₂.val (by positivity)) htB_int ?_).trans_eq (by ring)
          filter_upwards [ae_restrict_mem measurableSet_ball.compl,
            ae_restrict_of_ae (ae_surface_of_frontier (fun y hy ↦ hy))] with y hy_c hy
          dsimp [tB]; rw [extFrontierFun_of_mem _ hy, abs_mul, abs_mul]
          have h2d : 2 * d ≤ ‖x₂.val - y‖ := by
            rwa [mem_compl_iff, mem_ball_iff_norm, not_lt, norm_sub_rev y x₂.val] at hy_c
          have h1 : |fderiv ℝ (laplaceFundamentalSolution n) (x₁.val - y) ek -
              fderiv ℝ (laplaceFundamentalSolution n) (x₂.val - y) ek| ≤
              C_diffPhi * d * ‖x₂.val - y‖ ^ (-(n : ℝ)) := by
            have hle := (fderiv ℝ (laplaceFundamentalSolution n) (x₁.val - y) -
              fderiv ℝ (laplaceFundamentalSolution n) (x₂.val - y)).le_opNorm ek
            rw [sub_apply, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs] at hle
            exact hle.trans (hdiffPhi x₁.val x₂.val y h2d)
          have hpow : ‖x₂.val - y‖ ^ (-(n : ℝ)) * ‖x₂.val - y‖ ^ (α : ℝ) =
              ‖x₂.val - y‖ ^ (-((n : ℝ) - (α : ℝ))) := by
            rw [← Real.rpow_add (lt_of_lt_of_le (by positivity) h2d)]; congr 1; ring
          exact (mul_le_mul (mul_le_mul h1 (abs_inner_normal_sub_le hΩ hKν j hy x₂.property)
            (abs_nonneg _) (by positivity)) (hinc0_pt f ⟨y, hy⟩) (abs_nonneg _)
            (by positivity)).trans_eq (by rw [← hpow]; ring)
        have hsplit : (∫ y, F₁ y ∂σ) - (∫ y, F₂ y ∂σ) = ∫ y, (F₁ - F₂) y ∂σ :=
          (integral_sub hF₁ hF₂).symm
        rw [show (∫ y, F₁ y ∂σ) - (∫ y, F₂ y ∂σ) = (∫ y in ball x₂.val (2 * d), (F₁ - F₂) y ∂σ) +
            ((∫ y in (ball x₂.val (2 * d))ᶜ, tA y ∂σ) + (∫ y in (ball x₂.val (2 * d))ᶜ, tB y ∂σ)) by
          rw [hsplit, ← integral_add_compl measurableSet_ball (hF₁.sub hF₂),
            ← integral_add htA_int htB_int]
          congr 1; exact setIntegral_congr_fun measurableSet_ball.compl fun y _ ↦ htAB y]
        have hCη_ge : M_in ≤ Cη := le_max_right _ _
        have hprod_le : M_in * ‖inc0 f‖ * d ^ (α : ℝ) ≤ Cη * ‖inc0 f‖ * d ^ (α : ℝ) := by gcongr
        calc _ ≤ |∫ y in ball x₂.val (2 * d), (F₁ - F₂) y ∂σ| +
                (|∫ y in (ball x₂.val (2 * d))ᶜ, tA y ∂σ| +
                  |∫ y in (ball x₂.val (2 * d))ᶜ, tB y ∂σ|) :=
              (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
          _ ≤ C_loc * (3 ^ (α : ℝ) + 2 ^ (α : ℝ)) * (kernelConst n * (Kν : ℝ) * ‖inc0 f‖) *
                  d ^ (α : ℝ) +
                ((kernelConst n * 2 ^ ((n : ℝ) - 1) * (Kν : ℝ) * C_loc * η ^ (α : ℝ) * ‖f‖ +
                  (C_far + 2 * (Kν : ℝ) * C_shift) * ‖inc0 f‖) * d ^ (α : ℝ) +
                C_diffPhi * (Kν : ℝ) * C_ext * 2 ^ ((α : ℝ) - 1) * ‖inc0 f‖ * d ^ (α : ℝ)) :=
              add_le_add hball_bd (add_le_add htA_bd htB_bd)
          _ = C₀ * η ^ (α : ℝ) * ‖f‖ * d ^ (α : ℝ) + M_in * ‖inc0 f‖ * d ^ (α : ℝ) := by
              dsimp [C₀, C_far, M_in]; ring
          _ ≤ (C₀ * η ^ (α : ℝ) * ‖f‖ + Cη * ‖inc0 f‖) * d ^ (α : ℝ) := by linarith
  obtain ⟨C₁, _, hhol1⟩ := hinterp 1 zero_lt_one
  let C_tot : ℝ := max (C_sup * ‖inc0‖) (C₀ + C₁ * ‖inc0‖)
  let Tfun : HolderSpace α (frontier Ω) ℝ → frontier Ω → ℝ := fun f z ↦
    ∫ y, tkerIntegrand hn Ω k j z.val (fun w ↦ f w) y ∂σ
  let T := mkFrontierHolderCLM hα₀ Tfun C_tot (by positivity)
    (fun f₁ f₂ z ↦ by
      dsimp [Tfun]
      rw [show (fun y ↦ tkerIntegrand hn Ω k j z.val (fun w ↦ (f₁ + f₂) w) y) = (fun y ↦
          tkerIntegrand hn Ω k j z.val (fun w ↦ f₁ w) y + tkerIntegrand hn Ω k j z.val
            (fun w ↦ f₂ w) y) by
        ext y; dsimp [tkerIntegrand]; by_cases hy : y ∈ frontier Ω <;>
          simp [extFrontierFun_of_mem, extFrontierFun_of_notMem, hy, mul_add],
        integral_add (htker_int f₁ z) (htker_int f₂ z)])
    (fun c f z ↦ by
      dsimp [Tfun]
      rw [show (fun y ↦ tkerIntegrand hn Ω k j z.val (fun w ↦ (c • f) w) y) =
          (fun y ↦ c * tkerIntegrand hn Ω k j z.val (fun w ↦ f w) y) by
        ext y; dsimp [tkerIntegrand]; by_cases hy : y ∈ frontier Ω <;>
          simp [extFrontierFun_of_mem, extFrontierFun_of_notMem, hy, smul_eq_mul, mul_assoc,
            mul_left_comm], integral_const_mul])
    (fun f z ↦ (hsup f z).trans ((mul_le_mul_of_nonneg_left (inc0.le_opNorm f)
      (by positivity)).trans ((by ring : C_sup * (‖inc0‖ * ‖f‖) = C_sup * ‖inc0‖ * ‖f‖).le.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))))
    (fun f x₁ x₂ ↦ by
      have h1 := hhol1 f x₁ x₂; rw [Real.one_rpow, mul_one] at h1
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _))
      calc _ ≤ C₀ * ‖f‖ + C₁ * (‖inc0‖ * ‖f‖) := by gcongr; exact inc0.le_opNorm f
        _ = (C₀ + C₁ * ‖inc0‖) * ‖f‖ := by ring
        _ ≤ C_tot * ‖f‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  refine ⟨T, fun f z ↦ mkFrontierHolderCLM_apply _ _ _ _ _ _ _ _ _ _, C₀ + C_sup, by positivity,
    fun η hη ↦ ?_⟩
  obtain ⟨Cη, hCη, hholη⟩ := hinterp η hη; refine ⟨C_sup + Cη, by positivity, fun f ↦ ?_⟩
  let K_hol : ℝ≥0 := ⟨C₀ * η ^ (α : ℝ) * ‖f‖ + Cη * ‖inc0 f‖, by positivity⟩
  have hhol' : HolderWith K_hol α (T f) := fun x₁ x₂ ↦ by
    simp only [edist_dist, ENNReal.coe_nnreal_eq]
    rw [ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,
      ← ENNReal.ofReal_mul K_hol.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal (by
      rw [Real.dist_eq, mkFrontierHolderCLM_apply, mkFrontierHolderCLM_apply]; exact hholη f x₁ x₂)
  have hsup' : ∀ z : frontier Ω, ‖T f z‖ ≤ C_sup * ‖inc0 f‖ := fun z ↦ by
    rw [mkFrontierHolderCLM_apply, Real.norm_eq_abs]; exact hsup f z
  refine (HolderSpace.norm_le_of_norm_le_of_holderWith (mul_nonneg (by positivity) (norm_nonneg _))
    hsup' hhol').trans ?_
  have h1 : 0 ≤ C_sup * (η ^ (α : ℝ) * ‖f‖) := by positivity
  change C_sup * ‖inc0 f‖ + (C₀ * η ^ (α : ℝ) * ‖f‖ + Cη * ‖inc0 f‖) ≤ _; linarith

/-- Decomposition of the interior limiting tangential gradient minus `(1/2) ∇_T μ` at `z₀ ∈ ∂Ω`
into the double-layer boundary operator `W_{∂Ω}` and the tangential commutator operators `T_{i,j}`
for any tangent vector `v` at `z₀`. -/
theorem wPlus_tang_grad_sub_half_eq {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (T : Fin n → Fin n → HolderSpace α (frontier Ω) ℝ →L[ℝ] HolderSpace α (frontier Ω) ℝ)
    (hT : ∀ k j (f : HolderSpace α (frontier Ω) ℝ) (z : frontier Ω),
      T k j f z = ∫ y, tkerIntegrand hn Ω k j z.val (fun w ↦ f w) y ∂(euclideanSurfaceMeasure Ω))
    (μ : BoundaryC1Holder α Ω) (z₀ : frontier Ω) (v : EuclideanSpace ℝ (Fin n))
    (hv : inner ℝ v (c1OutwardNormal (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) Ω z₀.val) = 0) :
    (∑ i : Fin n, singleLayerGradLim hn hα₀ hα₁ hΩ 1
      (tangentialCurlDerivCLM hΩ v (EuclideanSpace.single i (1 : ℝ)) μ) z₀
      (EuclideanSpace.single i (1 : ℝ))) - (2 : ℝ)⁻¹ * inner ℝ (μ.tangGradHolder z₀) v =
      ∑ j : Fin n, (v.ofLp j) *
        (doubleLayerBoundaryOp (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) Ω
          (extFrontierFun Ω fun w ↦ inner ℝ (μ.tangGradHolder w)
            (EuclideanSpace.single j (1 : ℝ))) z₀.val +
          ∑ i : Fin n, T i j ((HolderSpace.compLeftL
            (innerSL ℝ (EuclideanSpace.single i (1 : ℝ)))) μ.tangGradHolder) z₀) := by
  have : CompactSpace (frontier Ω) :=
    isCompact_iff_compactSpace.mp (isCompact_frontier_of_isBounded hΩ.isBounded)
  have : IsFiniteMeasure (euclideanSurfaceMeasure Ω) :=
    isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedCkHolderDomain hΩ
  let hn₀ := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn; have hCΦ := kernelConst_nonneg n
  let ν := c1OutwardNormal hn₀ Ω; let σ := euclideanSurfaceMeasure Ω
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ EuclideanSpace.single i 1
  let M := fun i ↦ tangentialCurlDerivCLM hΩ v (e i) μ
  let c := fun i ↦ inner ℝ (e i) (ν z₀.val); let wT := fun i ↦ e i - c i • ν z₀.val
  let cv : ℝ := inner ℝ (μ.tangGradHolder z₀) v
  have hν_norm1 : inner ℝ (ν z₀.val) (ν z₀.val) = 1 := by rw [real_inner_self_eq_norm_sq,
    norm_c1OutwardNormal (isC1Domain_of_isBoundedCkHolderDomain hΩ) z₀.property, one_pow]
  have hcc : ∑ i : Fin n, c i * c i = 1 := by
    have h1 : inner ℝ (∑ i : Fin n, c i • e i) (ν z₀.val) = 1 := by
      rw [sum_single_inner_smul (ν z₀.val), hν_norm1]
    rw [← h1, sum_inner]; exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_left]
  have hMz₀ : ∀ i, M i z₀ = -(c i * cv) := fun i ↦ by
    have hv' : inner ℝ (ν z₀.val) v = 0 := by rw [real_inner_comm]; exact hv
    dsimp [M]; rw [tangentialCurlDerivCLM_apply, show c1OutwardNormal _ Ω z₀.val =
        ν z₀.val from rfl,
      hv', zero_mul, zero_sub, show inner ℝ (ν z₀.val) (e i) = c i from real_inner_comm _ _]
  have hwT_sum : ∑ i : Fin n, M i z₀ • wT i = 0 := by
    rw [show ∑ i : Fin n, M i z₀ • wT i =
        (-cv) • (∑ i : Fin n, c i • e i - (∑ i : Fin n, c i * c i) • ν z₀.val) by
      rw [smul_sub, Finset.smul_sum, Finset.sum_smul, Finset.smul_sum]
      simp_rw [hMz₀, wT, smul_sub, Finset.sum_sub_distrib, smul_smul]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;> [ (congr 1; ring); (congr 1; ring) ],
      sum_single_inner_smul (ν z₀.val), hcc, one_smul, sub_self, smul_zero]
  obtain ⟨Kν, hKν⟩ := holderOnWith_c1OutwardNormal_of_isBoundedCkHolderDomain hα₁.le hΩ
  let Df := fun y ↦ fderiv ℝ (laplaceFundamentalSolution n) (z₀.val - y)
  let I₂ := fun i y ↦ Df y (e i) * (extFrontierFun Ω (fun w ↦ M i w) y - M i z₀)
  let I₃ := fun y ↦ Df y (ν z₀.val - ν y)
  let I₄ := fun i y ↦ (1 - inner ℝ (ν y) (ν z₀.val)) * Df y (wT i)
  let I₅ := fun i y ↦ inner ℝ (ν y - ν z₀.val) (wT i) * Df y (ν z₀.val)
  have hDf_m : AEStronglyMeasurable Df σ :=
    ((measurable_fderiv ℝ (laplaceFundamentalSolution n)).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable
  have hν_m := aestronglyMeasurable_c1OutwardNormal hΩ
  have hν_sub : ∀ {y}, y ∈ frontier Ω → ‖ν y - ν z₀.val‖ ≤ (Kν : ℝ) * ‖z₀.val - y‖ ^ (α : ℝ) :=
    fun {y} hy ↦ by have hh := hKν.dist_le hy z₀.property; rwa [dist_eq_norm, dist_eq_norm,
      norm_sub_rev y z₀.val] at hh
  have hInt_rpow : ∀ {g : EuclideanSpace ℝ (Fin n) → ℝ} (C : ℝ), 0 ≤ C →
      AEStronglyMeasurable g σ → (∀ y, y ∈ frontier Ω → y ≠ z₀.val →
        |g y| ≤ C * ‖z₀.val - y‖ ^ (-((n : ℝ) - 1 - (α : ℝ)))) → g z₀.val = 0 →
      Integrable g σ := fun {g} C hC hg_m hbd hz0 ↦
    integrable_of_bound_rpow hn hα₀ hα₁ hΩ z₀ hg_m (C := C) (by
      filter_upwards [ae_surface_of_frontier (fun y hy ↦ hy)] with y hy
      by_cases hyz : y = z₀.val
      · rw [hyz, hz0, abs_zero]; positivity
      · exact hbd y hy hyz)
  have hker : ∀ {w : EuclideanSpace ℝ (Fin n)} {y}, y ≠ z₀.val →
      |Df y w| ≤ kernelConst n * ‖w‖ * ‖z₀.val - y‖ ^ (1 - (n : ℝ)) := fun {w y} hy ↦
    (((Df y).le_opNorm w).trans (mul_le_mul_of_nonneg_right (norm_fderiv_laplace_le_of_le hn
      (norm_sub_pos_iff.mpr (Ne.symm hy)) le_rfl) (norm_nonneg w))).trans_eq (by ring)
  have hpow_r : ∀ {y}, y ≠ z₀.val → ‖z₀.val - y‖ ^ (1 - (n : ℝ)) * ‖z₀.val - y‖ ^ (α : ℝ) =
      ‖z₀.val - y‖ ^ (-((n : ℝ) - 1 - (α : ℝ))) := fun {y} hy ↦ by
    rw [← Real.rpow_add (norm_sub_pos_iff.mpr (Ne.symm hy))]; congr 1; ring
  have hI₂ : ∀ i, Integrable (I₂ i) σ := fun i ↦ hInt_rpow (kernelConst n * ‖e i‖ * ‖M i‖)
    (by positivity) (((ContinuousLinearMap.apply ℝ ℝ (e i)).continuous.comp_aestronglyMeasurable
      hDf_m).mul ((aestronglyMeasurable_extFrontierFun_of_continuous (M i).continuous).sub
      aestronglyMeasurable_const)) (fun y hy hyz ↦ by
        have hh := (HolderSpace.holderWith_nnnorm (M i)).dist_le ⟨y, hy⟩ z₀
        rw [Real.dist_eq, Subtype.dist_eq, dist_eq_norm, norm_sub_rev y z₀.val, coe_nnNorm] at hh
        dsimp [I₂]; rw [extFrontierFun_of_mem _ hy, abs_mul]
        exact (mul_le_mul (hker hyz) hh (abs_nonneg _) (by positivity)).trans_eq
          (by rw [← hpow_r hyz]; ring))
    (by dsimp [I₂]; rw [extFrontierFun_of_mem _ z₀.property, sub_self, mul_zero])
  have hI₃ : Integrable I₃ σ := hInt_rpow (kernelConst n * (Kν : ℝ)) (by positivity)
    ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hDf_m.prodMk (aestronglyMeasurable_const.sub hν_m)))
    (fun y hy hyz ↦ (((Df y).le_opNorm _).trans (mul_le_mul (norm_fderiv_laplace_le_of_le hn
      (norm_sub_pos_iff.mpr (Ne.symm hyz)) le_rfl) ((norm_sub_rev _ _).le.trans (hν_sub hy))
      (norm_nonneg _) (by positivity))).trans_eq (by rw [← hpow_r hyz]; ring))
    (by dsimp [I₃]; rw [sub_self, map_zero])
  have hI₄ : ∀ i, Integrable (I₄ i) σ := fun i ↦
    hInt_rpow ((Kν : ℝ) * (kernelConst n * ‖wT i‖)) (by positivity)
      ((aestronglyMeasurable_const.sub (((innerSL ℝ (ν z₀.val)).continuous.comp_aestronglyMeasurable
        hν_m).congr (Eventually.of_forall fun y ↦ (innerSL_apply_apply _ _ _).trans
          (real_inner_comm _ _)))).mul
        ((ContinuousLinearMap.apply ℝ ℝ (wT i)).continuous.comp_aestronglyMeasurable hDf_m))
      (fun y hy hyz ↦ by
        have h1 : |1 - inner ℝ (ν y) (ν z₀.val)| ≤ (Kν : ℝ) * ‖z₀.val - y‖ ^ (α : ℝ) := by
          rw [← hν_norm1, ← inner_sub_left]
          have h2 := (abs_real_inner_le_norm (ν z₀.val - ν y) (ν z₀.val)).trans
            (mul_le_mul_of_nonneg_left (norm_c1OutwardNormal (isC1Domain_of_isBoundedCkHolderDomain
              hΩ) z₀.property).le (norm_nonneg _))
          rw [mul_one, norm_sub_rev] at h2; exact h2.trans (hν_sub hy)
        dsimp [I₄]; rw [abs_mul]; exact (mul_le_mul h1 (hker hyz) (abs_nonneg _)
          (by positivity)).trans_eq (by rw [← hpow_r hyz]; ring))
      (by dsimp [I₄]; rw [hν_norm1, sub_self, zero_mul])
  have hI₅ : ∀ i, Integrable (I₅ i) σ := fun i ↦
    hInt_rpow ((Kν : ℝ) * ‖wT i‖ * (kernelConst n * ‖ν z₀.val‖)) (by positivity)
      ((((innerSL ℝ (wT i)).continuous.comp_aestronglyMeasurable (hν_m.sub
        aestronglyMeasurable_const)).congr (Eventually.of_forall fun y ↦
          (innerSL_apply_apply _ _ _).trans (real_inner_comm _ _))).mul
        ((ContinuousLinearMap.apply ℝ ℝ (ν z₀.val)).continuous.comp_aestronglyMeasurable hDf_m))
      (fun {y} hy hyz ↦ by
        have h1 := (abs_real_inner_le_norm (ν y - ν z₀.val) (wT i)).trans
          (mul_le_mul_of_nonneg_right (hν_sub hy) (norm_nonneg _))
        dsimp [I₅]; rw [abs_mul]; exact (mul_le_mul h1 (hker hyz) (abs_nonneg _)
          (by positivity)).trans_eq (by rw [← hpow_r hyz]; ring))
      (by dsimp [I₅]; rw [sub_self, inner_zero_left, zero_mul])
  have hsum_zero : ∀ {g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}, (∀ i, Integrable (g i) σ) →
      (∀ y, ∑ i : Fin n, M i z₀ * g i y = 0) → ∑ i : Fin n, M i z₀ * ∫ y, g i y ∂σ = 0 :=
    fun hg h0 ↦ by
      simp_rw [← integral_const_mul]; rw [← integral_finsetSum _ fun i _ ↦ (hg i).const_mul _]
      exact integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ by dsimp only; exact h0 y)
  have hP4 := hsum_zero hI₄ fun y ↦ by
    rw [show ∑ i, M i z₀ * I₄ i y = (1 - inner ℝ (ν y) (ν z₀.val)) * Df y (∑ i, M i z₀ • wT i)
      by simp_rw [I₄, map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
         exact Finset.sum_congr rfl fun i _ ↦ by ring, hwT_sum, map_zero, mul_zero]
  have hP5 := hsum_zero hI₅ fun y ↦ by
    rw [show ∑ i, M i z₀ * I₅ i y = inner ℝ (ν y - ν z₀.val) (∑ i, M i z₀ • wT i) * Df y (ν z₀.val)
      by simp_rw [I₅, inner_sum, real_inner_smul_right, Finset.sum_mul]
         exact Finset.sum_congr rfl fun i _ ↦ by ring, hwT_sum, inner_zero_right, zero_mul]
  let coord := fun i ↦ HolderSpace.compLeftL (innerSL ℝ (e i)) μ.tangGradHolder
  let A := fun i y ↦ ∑ j : Fin n, v.ofLp j * tkerIntegrand hn Ω i j z₀.val (fun w ↦ coord i w) y
  have hA_term : ∀ i j, Integrable (fun y ↦ v.ofLp j *
      tkerIntegrand hn Ω i j z₀.val (fun w ↦ coord i w) y) σ := fun i j ↦ by
    obtain ⟨K₀, hK₀⟩ :=
      isCompact_univ.exists_bound_of_continuousOn (coord i).continuous.continuousOn
    exact (integrable_tkerIntegrand hn hα₀ hα₁ hΩ i j z₀ (coord i).continuous (le_max_right K₀ 0)
      (fun w ↦ (by simpa [Real.norm_eq_abs] using hK₀ w (mem_univ _) :
        |coord i w| ≤ K₀).trans (le_max_left K₀ 0))).const_mul _
  have hA_int : ∀ i, Integrable (A i) σ := fun i ↦ integrable_finsetSum _ fun j _ ↦ hA_term i j
  let B := fun i y ↦ I₂ i y - A i y
  have hB_int : ∀ i, Integrable (B i) σ := fun i ↦ (hI₂ i).sub (hA_int i)
  have hv_basis : ∑ j : Fin n, (v.ofLp j) • e j = v := sum_ofLp_single_smul v
  have hB_ae : ∀ᵐ y ∂σ, ∑ i : Fin n, B i y =
      -(Df y (ν y) * extFrontierFun Ω (fun w ↦ inner ℝ (μ.tangGradHolder w) v) y) +
        cv * Df y (ν z₀.val) := by
    filter_upwards [ae_surface_of_frontier (fun y hy ↦ hy)] with y hy
    have hA_pt : ∀ i, A i y =
        Df y (e i) * inner ℝ (ν y) v * inner ℝ (μ.tangGradHolder ⟨y, hy⟩) (e i) := fun i ↦ by
      have hsum_v : ∑ j : Fin n, v.ofLp j * inner ℝ (ν y - ν z₀.val) (e j) = inner ℝ (ν y) v := by
        rw [show ∑ j : Fin n, v.ofLp j * inner ℝ (ν y - ν z₀.val) (e j) =
            inner ℝ (ν y - ν z₀.val) (∑ j : Fin n, v.ofLp j • e j) by
          rw [inner_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_smul_right],
          hv_basis, inner_sub_left, real_inner_comm v (ν z₀.val), show inner ℝ v (ν z₀.val) =
              0 from hv,
          sub_zero]
      calc A i y = ∑ j : Fin n, (Df y (e i) * coord i ⟨y, hy⟩) *
              (v.ofLp j * inner ℝ (ν y - ν z₀.val) (e j)) := Finset.sum_congr rfl fun j _ ↦ by
            dsimp [tkerIntegrand, Df, e, ν]; rw [extFrontierFun_of_mem _ hy]; ring
        _ = (Df y (e i) * coord i ⟨y, hy⟩) * inner ℝ (ν y) v := by rw [← Finset.mul_sum, hsum_v]
        _ = _ := by simp [coord, HolderSpace.compLeftL_apply, real_inner_comm]; ring
    have hB_pt : ∀ i, B i y = -(Df y (e i) * inner ℝ (ν y) (e i)) *
        inner ℝ (μ.tangGradHolder ⟨y, hy⟩) v + cv * (Df y (e i) * c i) := fun i ↦ by
      dsimp [B, I₂]; rw [hA_pt i, extFrontierFun_of_mem _ hy,
        tangentialCurlDerivCLM_apply hΩ v (e i) μ ⟨y, hy⟩, hMz₀ i]; ring
    simp_rw [hB_pt, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_neg_distrib,
      ← Finset.mul_sum]
    have hs1 : ∑ i : Fin n, Df y (e i) * inner ℝ (ν y) (e i) = Df y (ν y) := by
      conv_rhs => rw [← sum_single_inner_smul (ν y), map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [map_smul, smul_eq_mul, real_inner_comm (e i) (ν y)]; ring
    have hs2 : ∑ i : Fin n, Df y (e i) * c i = Df y (ν z₀.val) := by
      conv_rhs => rw [← sum_single_inner_smul (ν z₀.val), map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]; ring
    rw [hs1, hs2, extFrontierFun_of_mem _ hy]; ring
  have hμv_cont : Continuous fun w : frontier Ω ↦ inner ℝ (μ.tangGradHolder w) v :=
    ((innerSL ℝ v).continuous.comp μ.tangGradHolder.continuous).congr fun w ↦
      (innerSL_apply_apply _ _ _).trans (real_inner_comm _ _)
  have hG₁_int : Integrable (fun y ↦ -(Df y (ν y) * extFrontierFun Ω (fun w ↦
      inner ℝ (μ.tangGradHolder w) v) y)) σ :=
    (integrable_doubleLayerKernel_mul_continuous hn hα₀ hΩ z₀.val hμv_cont).neg
  have hDfν_int : Integrable (fun y ↦ Df y (ν y)) σ :=
    (integrable_doubleLayerKernel_mul_continuous hn hα₀ hΩ z₀.val (f := fun _ ↦ (1 : ℝ))
      continuous_const).congr (ae_surface_of_frontier fun y hy ↦ by
        simp [Df, ν, extFrontierFun_of_mem _ hy])
  have hDfz_int : Integrable (fun y ↦ Df y (ν z₀.val)) σ := (hDfν_int.add hI₃).congr
    (Eventually.of_forall fun y ↦ by dsimp [I₃]; rw [← map_add, add_sub_cancel])
  have hconst_half : -∫ y, Df y (ν y) ∂σ = (2 : ℝ)⁻¹ := by
    rw [integral_congr_ae (ae_surface_of_frontier fun y hy ↦ by
      simp [Df, ν, extFrontierFun_of_mem _ hy] :
        (fun y ↦ Df y (ν y)) =ᶠ[ae σ] fun y ↦ Df y (ν y) * extFrontierFun Ω (fun _ ↦ (1 : ℝ)) y)]
    simpa only [doubleLayerPotential_def] using
      doubleLayerPotential_const_one_eq_half hn hα₀ hα₁ hΩ z₀.property
  have hI₂_sum : ∑ i : Fin n, ∫ y, I₂ i y ∂σ =
      (∑ j : Fin n, v.ofLp j * ∑ i : Fin n, T i j (coord i) z₀) +
        (doubleLayerBoundaryOp hn₀ Ω (extFrontierFun Ω fun w ↦
          inner ℝ (μ.tangGradHolder w) v) z₀.val + cv * ∫ y, Df y (ν z₀.val) ∂σ) := by
    simp_rw [fun i ↦ show ∫ y, I₂ i y ∂σ = ∫ y, A i y ∂σ + ∫ y, B i y ∂σ by
      rw [← integral_add (hA_int i) (hB_int i)]
      exact integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp [B]; ring),
      Finset.sum_add_distrib]
    congr 1
    · simp_rw [fun i ↦ show ∫ y, A i y ∂σ = ∑ j : Fin n, v.ofLp j * T i j (coord i) z₀ by
        dsimp [A]; rw [integral_finsetSum _ fun j _ ↦ hA_term i j]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, hT i j (coord i) z₀]]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.mul_sum]
    · rw [← integral_finsetSum _ fun i _ ↦ hB_int i, integral_congr_ae hB_ae,
        integral_add hG₁_int (hDfz_int.const_mul cv), integral_const_mul]
      congr 1; rw [doubleLayerBoundaryOp_def, doubleLayerPotential_def, ← integral_neg]
  have hLHS : ∑ i : Fin n, singleLayerGradLim hn hα₀ hα₁ hΩ 1 (M i) z₀ (e i) =
      (∑ j : Fin n, v.ofLp j * ∑ i : Fin n, T i j (coord i) z₀) +
        doubleLayerBoundaryOp hn₀ Ω (extFrontierFun Ω fun w ↦
          inner ℝ (μ.tangGradHolder w) v) z₀.val + 2⁻¹ * cv := by
    simp_rw [singleLayerGradLim_apply hn hα₀ hα₁ hΩ 1 _ z₀ _, Finset.sum_add_distrib]
    change (∑ i : Fin n, -(M i z₀ * c i) * 1) + (∑ i : Fin n, ∫ y, I₂ i y ∂σ) +
      (∑ i : Fin n, M i z₀ * c i * ∫ y, I₃ y ∂σ) + (∑ i : Fin n, M i z₀ * ∫ y, I₄ i y ∂σ) +
      (∑ i : Fin n, M i z₀ * ∫ y, I₅ i y ∂σ) = _
    rw [show ∑ i : Fin n, -(M i z₀ * c i) * 1 = cv by
        simp_rw [hMz₀, mul_one, neg_mul, neg_neg, show ∀ i, c i * cv * c i = cv * (c i * c i)
          from fun _ ↦ by ring, ← Finset.mul_sum, hcc, mul_one],
      hI₂_sum, show ∑ i : Fin n, M i z₀ * c i * ∫ y, I₃ y ∂σ = -cv * ∫ y, I₃ y ∂σ by
        rw [← Finset.sum_mul]; congr 1; simp_rw [hMz₀, show ∀ i, -(c i * cv) * c i =
          -cv * (c i * c i) from fun _ ↦ by ring, ← Finset.mul_sum, hcc, mul_one],
      hP4, hP5, add_zero, add_zero]
    have hI₃_split : ∫ y, Df y (ν z₀.val) ∂σ - ∫ y, I₃ y ∂σ = ∫ y, Df y (ν y) ∂σ := by
      rw [← integral_sub hDfz_int hI₃]
      exact integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp [I₃]; rw [← map_sub,
        sub_sub_cancel])
    calc _ = (∑ j : Fin n, v.ofLp j * ∑ i : Fin n, T i j (coord i) z₀) +
          doubleLayerBoundaryOp hn₀ Ω (extFrontierFun Ω fun w ↦
            inner ℝ (μ.tangGradHolder w) v) z₀.val +
          cv * (1 + (∫ y, Df y (ν z₀.val) ∂σ - ∫ y, I₃ y ∂σ)) := by ring
      _ = _ := by rw [hI₃_split, show ∫ y, Df y (ν y) ∂σ = -2⁻¹ by linarith [hconst_half]]; ring
  have hW_exp : doubleLayerBoundaryOp hn₀ Ω (extFrontierFun Ω fun w ↦
        inner ℝ (μ.tangGradHolder w) v) z₀.val =
      ∑ j : Fin n, v.ofLp j * doubleLayerBoundaryOp hn₀ Ω (extFrontierFun Ω fun w ↦
        inner ℝ (μ.tangGradHolder w) (e j)) z₀.val := by
    rw [doubleLayerBoundaryOp_def, doubleLayerPotential_def]
    simp_rw [doubleLayerBoundaryOp_def, doubleLayerPotential_def, mul_neg]
    have hfun : (fun y ↦ -(Df y (ν y) * extFrontierFun Ω (fun w ↦
          inner ℝ (μ.tangGradHolder w) v) y)) =ᶠ[ae σ]
        fun y ↦ ∑ j : Fin n, -(v.ofLp j * (Df y (ν y) *
          extFrontierFun Ω (fun w ↦ inner ℝ (μ.tangGradHolder w) (e j)) y)) := by
      filter_upwards [ae_surface_of_frontier (fun y hy ↦ hy)] with y hy
      simp_rw [extFrontierFun_of_mem _ hy]
      rw [show inner ℝ (μ.tangGradHolder ⟨y, hy⟩) v =
          ∑ j : Fin n, v.ofLp j * inner ℝ (μ.tangGradHolder ⟨y, hy⟩) (e j) by
        conv_lhs => rw [← hv_basis, inner_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_smul_right],
        Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hint_j : ∀ j, Integrable (fun y ↦ -(v.ofLp j * (Df y (ν y) *
        extFrontierFun Ω (fun w ↦ inner ℝ (μ.tangGradHolder w) (e j)) y))) σ := fun j ↦
      ((integrable_doubleLayerKernel_mul_continuous hn hα₀ hΩ z₀.val
        (((innerSL ℝ (e j)).continuous.comp μ.tangGradHolder.continuous).congr
          fun w ↦ (innerSL_apply_apply _ _ _).trans (real_inner_comm _ _))).const_mul _).neg
    rw [← integral_neg, integral_congr_ae hfun, integral_finsetSum _ fun j _ ↦ hint_j j]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_neg, integral_const_mul]
  rw [hLHS, hW_exp]; simp_rw [mul_add, Finset.sum_add_distrib]; ring

example : ∃ (n : ℕ) (α : ℝ≥0) (Ω : Set (EuclideanSpace ℝ (Fin n))) (hn : 3 ≤ n)
    (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1) (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω),
    let _ : BoundedSpace (frontier Ω) :=
      boundedSpace_val_set_iff.mpr (hΩ.isBounded.closure.subset frontier_subset_closure)
    ∃ T : Fin n → Fin n →
      HolderSpace α (frontier Ω) ℝ →L[ℝ] HolderSpace α (frontier Ω) ℝ,
    T ⟨0, by omega⟩ ⟨0, by omega⟩ ≠ 0 ∧
    (∀ k j f (z : frontier Ω), T k j f z =
      ∫ y, tkerIntegrand hn Ω k j z.val (fun w ↦ f w) y ∂(euclideanSurfaceMeasure Ω)) ∧
    (∀ k j, ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ η : ℝ, 0 < η → ∃ Cη : ℝ, 0 ≤ Cη ∧
      ∀ f : HolderSpace α (frontier Ω) ℝ, ‖T k j f‖ ≤ C₀ * η ^ (α : ℝ) * ‖f‖ +
        Cη * ‖HolderSpace.inclusionL (α := α) (β := 0) bot_le f‖) ∧
    ∃ (z₀ : frontier Ω) (v : EuclideanSpace ℝ (Fin n)) (μ : BoundaryC1Holder α Ω),
      v ≠ 0 ∧
      inner ℝ v (c1OutwardNormal (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) Ω z₀.val) = 0 ∧
      μ.tangGradHolder z₀ ≠ 0 ∧
      (∑ i : Fin n, singleLayerGradLim hn hα₀ hα₁ hΩ 1
        (tangentialCurlDerivCLM hΩ v (EuclideanSpace.single i (1 : ℝ)) μ) z₀
        (EuclideanSpace.single i (1 : ℝ))) - (2 : ℝ)⁻¹ * inner ℝ (μ.tangGradHolder z₀) v =
        ∑ j : Fin n, (v.ofLp j) *
          (doubleLayerBoundaryOp (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) Ω
            (extFrontierFun Ω fun w ↦ inner ℝ (μ.tangGradHolder w)
              (EuclideanSpace.single j (1 : ℝ))) z₀.val +
            ∑ i : Fin n, T i j ((HolderSpace.compLeftL
              (innerSL ℝ (EuclideanSpace.single i (1 : ℝ)))) μ.tangGradHolder) z₀) := by
  let B := Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1
  let α : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  have hα₀ : 0 < (α : ℝ) := by change (0 : ℝ) < 1 / 2; norm_num
  have hα₁ : (α : ℝ) < 1 := by change (1 : ℝ) / 2 < 1; norm_num
  have hB : IsBoundedCkHolderDomain 1 (α : ℝ) B :=
    isBoundedCkHolderDomain_ball (by norm_num) (by norm_num) α.coe_nonneg hα₁.le one_pos 0
  have hT_all := fun k j ↦ exists_tkerCLM_and_interp (by norm_num) hα₀ hα₁ hB k j
  let T := fun k j ↦ (hT_all k j).choose
  have hT_eq : ∀ k j f (z : frontier B), T k j f z =
      ∫ y, tkerIntegrand (by norm_num) B k j z.val (fun w ↦ f w) y
        ∂(euclideanSurfaceMeasure B) :=
    fun k j ↦ (hT_all k j).choose_spec.1
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hfr_iff : ∀ w : EuclideanSpace ℝ (Fin 3), w ∈ frontier B ↔ ‖w‖ = 1 := fun w ↦ by
    simp [B, frontier_ball]
  have he₀ : e₀ ∈ frontier B := (hfr_iff e₀).mpr he₀_norm
  let z₀ : frontier B := ⟨e₀, he₀⟩
  have hT_ne : T ⟨0, by omega⟩ ⟨0, by omega⟩ ≠ 0 := by
    let f₁ : HolderSpace α (frontier B) ℝ := (BoundaryC1Holder.constCLM (1 : ℝ)).valHolder
    have hf₁ : ∀ w : frontier B, f₁ w = 1 := fun w ↦ by
      rw [BoundaryC1Holder.valHolder_apply, BoundaryC1Holder.constCLM_apply]
    have hM : ∀ w : frontier B, |f₁ w| ≤ (1 : ℝ) := fun w ↦ by rw [hf₁ w]; norm_num
    let σ := euclideanSurfaceMeasure B
    have hint_neg : Integrable (fun y ↦ -tkerIntegrand (by norm_num) B 0 0 z₀.val
        (fun w ↦ f₁ w) y) σ :=
      (integrable_tkerIntegrand (by norm_num) hα₀ hα₁ hB 0 0 z₀ f₁.continuous
        zero_le_one hM).neg
    have hpos_ae : ∀ᵐ y ∂σ, 0 < -tkerIntegrand (by norm_num) B 0 0 z₀.val (fun w ↦ f₁ w) y := by
      have hne_ae : ∀ᵐ y ∂σ, y ≠ e₀ := by
        rw [ae_iff]
        simpa only [not_not, Set.ofPred_eq_eq_singleton] using
          surfaceMeasure_singleton_eq_zero (by norm_num : 2 ≤ 3)
            hB.isBoundedLipschitzDomain e₀
      filter_upwards [ae_surface_of_frontier (fun y hy ↦ hy), hne_ae] with y hy hy_ne
      have hny : c1OutwardNormal (by omega : 0 < 3) B y = y := by
        simpa using TauCeti.PDE.c1OutwardNormal_ball (by omega : 0 < 3) 0 one_pos hy
      have hne₀ : c1OutwardNormal (by omega : 0 < 3) B e₀ = e₀ := by
        simpa using TauCeti.PDE.c1OutwardNormal_ball (by omega : 0 < 3) 0 one_pos he₀
      have hdot : inner ℝ (e₀ - y) e₀ = (1 / 2 : ℝ) * ‖e₀ - y‖ ^ 2 := by
        have h := norm_sub_sq_real e₀ y
        rw [he₀_norm, (hfr_iff y).mp hy] at h
        rw [inner_sub_left, real_inner_self_eq_norm_sq, he₀_norm, real_inner_comm]
        linarith
      have hdot_pos : 0 < inner ℝ (e₀ - y) e₀ := by
        rw [hdot]; positivity [norm_sub_pos_iff.mpr hy_ne.symm]
      have hval : -tkerIntegrand (by norm_num) B 0 0 z₀.val (fun w ↦ f₁ w) y =
          kernelConst 3 * ‖e₀ - y‖ ^ (-(3 : ℝ)) * (inner ℝ (e₀ - y) e₀) ^ 2 := by
        dsimp [tkerIntegrand, z₀]
        rw [extFrontierFun_of_mem _ hy, hf₁ ⟨y, hy⟩, hny, hne₀,
          fderiv_laplaceFundamentalSolution_apply (by norm_num),
          show inner ℝ (y - e₀) e₀ = -inner ℝ (e₀ - y) e₀ by rw [← inner_neg_left, neg_sub]]
        change -(kernelConst 3 * ‖e₀ - y‖ ^ (-(3 : ℝ)) * inner ℝ (e₀ - y) e₀ *
          (-inner ℝ (e₀ - y) e₀) * 1) = _
        ring
      have hkc : 0 < kernelConst 3 :=
        inv_pos.mpr (mul_pos (by norm_num) (TauCeti.volume_real_unitBall_pos 3))
      have hnp : 0 < ‖e₀ - y‖ ^ (-(3 : ℝ)) :=
        Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr hy_ne.symm) _
      rw [hval]; positivity
    intro h0
    have hval0 : ∫ y, -tkerIntegrand (by norm_num) B 0 0 z₀.val (fun w ↦ f₁ w) y ∂σ = 0 := by
      have ht := congrArg (fun S : HolderSpace α (frontier B) ℝ →L[ℝ]
          HolderSpace α (frontier B) ℝ ↦ S f₁ z₀) h0
      rw [zero_apply, HolderSpace.zero_apply, hT_eq] at ht
      change ∫ y, tkerIntegrand (by norm_num) B 0 0 z₀.val (fun w ↦ f₁ w) y ∂σ = 0 at ht
      rw [integral_neg, ht, neg_zero]
    have hzero_ae := (integral_eq_zero_iff_of_nonneg_ae
      (hpos_ae.mono fun _ h ↦ h.le) hint_neg).mp hval0
    have hfalse : ∀ᵐ _y ∂σ, False := (hpos_ae.and hzero_ae).mono fun _ ⟨h1, h2⟩ ↦ h1.ne' h2
    have hσ0 : σ Set.univ = 0 := by simpa [ae_iff] using hfalse
    have hσ_pos := euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain
      hB.isBoundedLipschitzDomain hB.nonempty
    exact absurd ((measure_mono (Set.subset_univ _)).trans_eq hσ0) (not_le_of_gt hσ_pos)
  have hv_ne : e₁ ≠ 0 := by
    intro h
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) h
    simp [e₁] at this
  have he₁_orth : inner ℝ e₁ (c1OutwardNormal (by omega : 0 < 3) B z₀.val) = 0 := by
    have hne₀ : c1OutwardNormal (by omega : 0 < 3) B e₀ = e₀ := by
      simpa using TauCeti.PDE.c1OutwardNormal_ball (by omega : 0 < 3) 0 one_pos he₀
    dsimp [z₀]; rw [hne₀, PiLp.inner_apply]
    simp [e₀, e₁]
  let L₁ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1
  obtain ⟨u₁, hu₁⟩ :=
    HarmonicClosureC1Holder.exists_nontrivial_harmonicClosureC1Holder_ball hα₁.le L₁
  let μ := HarmonicClosureC1Holder.boundaryTraceCLM hB u₁
  have hgrad_u₁ : ∀ (z : EuclideanSpace ℝ (Fin 3)) (hz : z ∈ B),
      u₁.toClosureC1Holder.gradHolder ⟨z, subset_closure hz⟩ = L₁ := fun z hz ↦
    (u₁.toClosureC1Holder.hasFDerivAt_extZero
      (by rwa [isOpen_ball.interior_eq] : z ∈ interior B)).unique
      (L₁.hasFDerivAt.congr_of_eventuallyEq (eventually_of_mem (isOpen_ball.mem_nhds hz)
        fun w hw ↦ by rw [u₁.toClosureC1Holder.extZero_of_mem (subset_closure hw),
          HarmonicClosureC1Holder.toClosureC1Holder_apply, hu₁ ⟨w, subset_closure hw⟩]))
  have hgrad_z₀ : u₁.toClosureC1Holder.gradHolder ⟨e₀, frontier_subset_closure he₀⟩ = L₁ := by
    let t : ℕ → ℝ := fun k ↦ 1 - ((k : ℝ) + 2)⁻¹
    have ht_mem : ∀ k : ℕ, t k • e₀ ∈ B := fun k ↦ by
      have ht0 : 0 ≤ t k := sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith))
      have ht1 : t k < 1 := sub_lt_self 1 (by positivity)
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht0, he₀_norm, mul_one]
      exact ht1
    exact tendsto_nhds_unique
      ((u₁.toClosureC1Holder.gradHolder.continuous.tendsto ⟨e₀, frontier_subset_closure he₀⟩).comp
        (tendsto_subtype_rng.mpr (by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add
            tendsto_const_nhds))).smul (tendsto_const_nhds (x := e₀)))))
      (tendsto_const_nhds.congr fun k ↦ (hgrad_u₁ _ (ht_mem k)).symm)
  have htang_ne : μ.tangGradHolder z₀ ≠ 0 := by
    have htr := BoundaryC1Holder.tangGradHolder_ofClosureC1HolderCLM_apply hB
      u₁.toClosureC1Holder z₀
    have hμ_eq : μ = BoundaryC1Holder.ofClosureC1HolderCLM hB u₁.toClosureC1Holder :=
      BoundaryC1Holder.ext fun w ↦ by
        rw [HarmonicClosureC1Holder.boundaryTraceCLM_apply,
          BoundaryC1Holder.ofClosureC1HolderCLM_apply,
          HarmonicClosureC1Holder.toClosureC1Holder_apply]
    intro h0
    have h1 : inner ℝ (μ.tangGradHolder z₀) e₁ = 0 := by rw [h0, inner_zero_left]
    rw [hμ_eq, htr, hgrad_z₀] at h1
    let g₀ := InnerProductSpace.toDualSymmL L₁
    have hg₀e₁ : inner ℝ g₀ e₁ = 1 := by
      dsimp [g₀]
      rw [InnerProductSpace.toDualSymmL_apply, InnerProductSpace.toDual_symm_apply]
      simp [L₁, e₁]
    have hνe₁ : inner ℝ (c1OutwardNormal (by omega : 0 < 3) B z₀.val) e₁ = 0 := by
      rw [real_inner_comm]; exact he₁_orth
    rw [inner_sub_left, real_inner_smul_left, hg₀e₁, hνe₁, mul_zero, sub_zero] at h1
    norm_num at h1
  exact ⟨3, α, B, by norm_num, hα₀, hα₁, hB, T, hT_ne, hT_eq,
    fun k j ↦ (hT_all k j).choose_spec.2,
    z₀, e₁, μ, hv_ne, he₁_orth, htang_ne,
    wPlus_tang_grad_sub_half_eq (by norm_num) hα₀ hα₁ hB T hT_eq μ z₀ e₁ he₁_orth⟩

end PaperLib.Analysis.PDE.SchauderLayerFoundation
