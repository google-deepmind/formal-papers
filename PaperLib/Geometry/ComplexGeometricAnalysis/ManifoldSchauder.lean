/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.ManifoldLaplacian

import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Holder.Interpolation
import TauCeti.Analysis.Holder.MeanValue
import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.LowerOrder
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic
import TauCeti.Geometry.Manifold.Riemannian.Harmonic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Riesz

/-!
# Global Schauder Estimates and Laplace–Beltrami Isomorphisms on Compact Manifolds

This module proves global Schauder a priori estimates, Hölder Poisson solvability, and Banach
isomorphisms for the Laplace–Beltrami operator on a compact connected smooth Riemannian manifold
`(M, g)` without boundary in the spaces `ManifoldCkHolder k A α` (`0 < α < 1`), under standard
Lean axioms.

## Main declarations

* `PaperLib.Geometry.ComplexGeometricAnalysis.global_schauder_estimate`: proves
  `‖u‖_{2,α} ≤ C (‖Δ_g u‖_{0,α} + N)` for every `u : ManifoldCkHolder 2 A α` with `|u| ≤ N`,
  by patching whole-space Schauder estimates across the finite atlas `A` and absorbing lower-order
  commutators via interpolation.
* `PaperLib.Geometry.ComplexGeometricAnalysis.zero_mean_schauder_estimate`: proves
  `‖u‖_{2,α} ≤ C ‖Δ_g u‖_{0,α}` for zero-mean `u` via Rellich–Arzelà–Ascoli compactness and
  uniqueness of harmonic functions on compact connected manifolds.
* `PaperLib.Geometry.ComplexGeometricAnalysis.laplaceBeltrami_surjective_of_avg_eq_zero`:
  approximates any zero-mean `f ∈ C^{0,α}` by smooth zero-mean functions, solves via
  `ManifoldPoisson`, and passes to the limit using the zero-mean Schauder bound.
* `PaperLib.Geometry.ComplexGeometricAnalysis.laplaceBeltramiZeroMeanCLE`: the canonical
  continuous linear equivalence `(avgCLM 2 A α).ker ≃L[ℝ] (avgCLM 0 A α).ker` induced by `Δ_g`.
* `PaperLib.Geometry.ComplexGeometricAnalysis.laplaceAddAvgCLE`: for arbitrary nonzero real scalars
  `c₁, c₂`, the continuous linear equivalence `u ↦ c₁ Δ_g u + c₂ avg_g(u)` from
  `ManifoldCkHolder 2 A α` to `ManifoldCkHolder 0 A α`.

## References

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer-Verlag, Berlin, 2001.
* T. Aubin, *Nonlinear Analysis on Manifolds. Monge–Ampère Equations*, Springer, 1982.
* S.-T. Yau, *On the Ricci curvature of a compact Kähler manifold and the complex Monge–Ampère
  equation, I*, Comm. Pure Appl. Math. **31** (1978), 339–411.
-/

noncomputable section

open Bundle FiberBundle Filter MeasureTheory Metric Riemannian.Tensor Set TauCeti TauCeti.Manifold
  TopologicalSpace
open scoped ContDiff Manifold Matrix NNReal RealInnerProductSpace Topology

namespace PaperLib.Geometry.ComplexGeometricAnalysis

/-! ### Part 1: Global Schauder Estimate -/

section GlobalSchauder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma partitionChart_chartCoord (A : ManifoldAtlas I M) (i : Fin A.count)
    {x : M} (hx : x ∈ A.chartOpen3 i) :
    A.partitionChart i (A.chartCoord i x) = A.partition i x := by
  have h := A.pushforward_loc (fun _ ↦ (1 : ℝ)) i x
  rw [A.pushforward_of_mem i _ hx, A.loc_eq_partitionChart_mul, mul_one, mul_one] at h
  exact h

omit [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma partition_eq_zero_of_notMem_chartOpen3 (A : ManifoldAtlas I M) (i : Fin A.count)
    {x : M} (hx : x ∉ A.chartOpen3 i) : A.partition i x = 0 := by
  have h := A.pushforward_loc (fun _ ↦ (1 : ℝ)) i x
  rw [A.pushforward_of_notMem i _ hx, mul_one] at h
  exact h.symm

private theorem schauder_wholeSpace_fin {d : ℕ} (hd : 0 < d) {α : ℝ≥0}
    (hα : 0 < α) (hα1 : α < 1) (lam Lam : ℝ) (L B : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
      {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
      {u : EuclideanSpace ℝ (Fin d) → ℝ} {N K : ℝ≥0},
      TauCeti.PDE.UniformlyEllipticOn univ a lam Lam →
      (∀ k l, HolderWith L α (fun x ↦ a x k l)) →
      HolderWith L α b → (∀ x, ‖b x‖ ≤ B) →
      ContDiff ℝ 2 u → (∀ x, |u x| ≤ N) →
      BddAbove (range fun x ↦ ‖iteratedFDeriv ℝ 2 u x‖) →
      MemHolder α (iteratedFDeriv ℝ 2 u) →
      HolderWith K α (fun x ↦ ∑ k, ∑ l, a x k l *
          fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) +
        fderiv ℝ u x (b x)) →
      HolderWith (C * (K + N)) α (iteratedFDeriv ℝ 2 u) ∧
        (∀ x, ‖fderiv ℝ u x‖ ≤ C * (K + N)) ∧ ∀ x, ‖iteratedFDeriv ℝ 2 u x‖ ≤ C * (K + N) := by
  cases d with
  | zero => exact absurd hd (lt_irrefl 0)
  | succ n =>
    open TauCeti.PDE in
    obtain ⟨C, hC⟩ :=
      exists_holderWith_iteratedFDeriv_two_and_norm_le_of_sum_smul_fderiv_fderiv_add_fderiv_add_mul
        (n := n) hα hα1 lam Lam L B
    refine ⟨C, fun hEll hLa hLb hBb hu hN _hbdd hmem hK ↦
      hC (c := fun _ ↦ (0 : ℝ)) hEll hLa hLb hBb (fun _ _ ↦ by simp)
        (fun _ ↦ by simp) hu hN hmem ?_⟩
    simpa only [smul_eq_mul, zero_mul, add_zero] using hK

/-- Pairwise lower-order commutator `2⟨∇φ_i, ∇w_j⟩ + w_j Δφ_i` pulled back to chart `i` and
extended by `0` outside `A.chartBall3 i`. -/
private def pairCommutator (A : ManifoldAtlas I M) {α : ℝ≥0} (i j : Fin A.count)
    (u : ManifoldCkHolder 2 A α)
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) : ℝ :=
  (A.chartBall3 i).indicator (fun w ↦
    2 * inner ℝ (mgradient I (A.partition i) (chartInvMap (I := I) (A.center i) w))
        (mgradient I (A.pushforward j (u.chart j)) (chartInvMap (I := I) (A.center i) w)) +
      A.pushforward j (u.chart j) (chartInvMap (I := I) (A.center i) w) *
        laplaceBeltrami I (A.partition i) (chartInvMap (I := I) (A.center i) w)) y

/-- Pairwise `(i, j)` commutator bound: the lower-order commutator `2⟨∇φ_i, ∇w_j⟩ + w_j Δφ_i` in
chart `i` has `α`-Hölder constant controlled purely by `C^1` and `C^{1,α}` bounds of `u.chart j`. -/
private lemma exists_pair_commutator_holder_bound (A : ManifoldAtlas I M) {α : ℝ≥0}
    (hα1 : α ≤ 1) (i j : Fin A.count) :
    ∃ C : ℝ≥0, ∀ (u : ManifoldCkHolder 2 A α) (N₀ N₁ H₀ H₁ : ℝ≥0),
      (∀ y, ‖u.chart j y‖ ≤ N₀) → (∀ y, ‖fderiv ℝ (u.chart j : _ → ℝ) y‖ ≤ N₁) →
      HolderWith H₀ α (u.chart j : _ → ℝ) →
      HolderWith H₁ α (fderiv ℝ (u.chart j : _ → ℝ)) →
      HolderWith (C * (N₀ + N₁ + H₀ + H₁)) α (pairCommutator A i j u) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
  let E_d := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let U : Set E_d := A.chartBall i ∩ chartInvMap (I := I) (A.center i) ⁻¹' A.chartOpen3 j
  have hU_open : IsOpen U :=
    (continuousOn_chartInvMap (A.center i) (A.mapsTo_chartBall i)).isOpen_inter_preimage
      (A.isOpen_chartBall i) (A.isOpen_chartOpen3 j)
  let T : Set M := chartInvMap (I := I) (A.center j) '' A.chartSupport j
  have hT_closed : IsClosed T :=
    ((A.isCompact_chartSupport j).image_of_continuousOn
      (continuousOn_chartInvMap (A.center j) ((A.mapsTo_chartBall j).mono_left
        (A.chartSupport_subset_chartBall j)))).isClosed
  let K : Set E_d := A.chartSupport i ∩ chartInvMap (I := I) (A.center i) ⁻¹' T
  have hK_closed : IsClosed K :=
    (continuousOn_chartInvMap (A.center i) ((A.mapsTo_chartBall i).mono_left
      (A.chartSupport_subset_chartBall i))).preimage_isClosed_of_isClosed
        (A.isClosed_chartSupport i) hT_closed
  have hK_comp : IsCompact K := (A.isCompact_chartSupport i).of_isClosed_subset hK_closed
    inter_subset_left
  have hKU : K ⊆ U := fun y hy ↦ ⟨A.chartSupport_subset_chartBall i hy.1, by
    obtain ⟨w, hw, hweq⟩ := hy.2
    have hw3 : w ∈ A.chartBall3 j :=
      (A.chartBall2_subset_chartBall3 j)
        ((A.chartBall_subset_chartBall2 j) (A.chartSupport_subset_chartBall j hw))
    have hwcl3 : w ∈ A.chartClosedBall3 j := A.chartBall3_subset_chartClosedBall3 j hw3
    change chartInvMap (I := I) (A.center i) y ∈ A.chartOpen3 j
    rw [← hweq, A.chartOpen3_eq_inter j]
    exact ⟨by simpa only [extChartAt_source, TangentBundle.trivializationAt_baseSet] using
        mapsTo_chartInvMap_baseSet (A.center j) (A.mapsTo_chartClosedBall3 j) hwcl3,
      by simpa only [mem_preimage, A.chartCoord_chartInv j hwcl3] using hw3⟩⟩
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hK_comp.exists_cthickening_subset_open hU_open hKU
  let W : Set E_d := cthickening δ K
  have hW_comp : IsCompact W := hK_comp.cthickening
  let τ : E_d → E_d := fun y ↦ A.chartCoord j (chartInvMap (I := I) (A.center i) y)
  have hτ_cd : ContDiffOn ℝ ∞ τ U :=
    (A.contDiffOn_chartTransition i j).mono
      (inter_subset_inter_left _ ((A.chartBall_subset_chartBall2 i).trans
        (A.chartBall2_subset_chartBall3 i)))
  let V : E_d → E_d := fun y ↦
    ∑ k, ∑ l, (2 * chartInvGramMatrix (I := I) (A.center i)
        (chartInvMap (I := I) (A.center i) y) k l *
      fderiv ℝ (A.partitionChart i) y (EuclideanSpace.single k (1 : ℝ))) •
        fderiv ℝ τ y (EuclideanSpace.single l (1 : ℝ))
  have hV_cd : ContDiffOn ℝ 1 V U := by
    have hU3 : U ⊆ A.chartBall3 i := inter_subset_left.trans
      ((A.chartBall_subset_chartBall2 i).trans (A.chartBall2_subset_chartBall3 i))
    have hdτ : ContDiffOn ℝ ∞ (fderiv ℝ τ) U :=
      (hτ_cd.fderivWithin hU_open.uniqueDiffOn (m := ∞) (by simp)).congr fun y hy ↦
        (fderivWithin_of_isOpen hU_open hy).symm
    have hχ : ContDiff ℝ ∞ (fderiv ℝ (A.partitionChart i)) :=
      (A.contDiff_partitionChart i).fderiv_right (m := ∞) (by simp)
    refine (ContDiffOn.sum fun k _ ↦ ContDiffOn.sum fun l _ ↦ ?_).of_le
      (WithTop.coe_le_coe.2 le_top)
    have hg : ContDiffOn ℝ ∞
        (fun y ↦ chartInvGramMatrix (I := I) (A.center i)
          (chartInvMap (I := I) (A.center i) y) k l) U :=
      (contDiffOn_chartInvGramMatrix_entry (A.center i) (A.mapsTo_chartBall3 i) k l).mono hU3
    have hdχ : ContDiffOn ℝ ∞
        (fun y ↦ fderiv ℝ (A.partitionChart i) y (EuclideanSpace.single k (1 : ℝ))) U :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).contDiff.comp_contDiffOn
        hχ.contDiffOn
    have hdτl : ContDiffOn ℝ ∞ (fun y ↦ fderiv ℝ τ y (EuclideanSpace.single l (1 : ℝ))) U :=
      (ContinuousLinearMap.apply ℝ E_d (EuclideanSpace.single l (1 : ℝ))).contDiff.comp_contDiffOn
        hdτ
    exact ((contDiffOn_const.mul hg).mul hdχ).smul hdτl
  let dFun : E_d → ℝ :=
    fun y ↦ laplaceBeltrami I (A.partition i) (chartInvMap (I := I) (A.center i) y)
  have hdFun_cd : ContDiffOn ℝ 1 dFun U := by
    have h2 : (∞ : WithTop ℕ∞) + 2 = ∞ := by norm_cast
    let _ : IsManifold I ((∞ : WithTop ℕ∞) + 2) M := by
      simpa only [h2] using (inferInstance : IsManifold I ∞ M)
    have hΔφ : ContMDiff I 𝓘(ℝ) ∞ (laplaceBeltrami I (A.partition i)) :=
      contMDiff_laplaceBeltrami (n := ∞) (m := ∞) (k := ∞) le_rfl le_rfl
        (by simpa only [h2] using (A.partition i).contMDiff)
    have hU3 : U ⊆ A.chartBall3 i := inter_subset_left.trans
      ((A.chartBall_subset_chartBall2 i).trans (A.chartBall2_subset_chartBall3 i))
    exact ((hΔφ.comp_contMDiffOn (contMDiffOn_chartInvMap (A.center i)
      ((A.mapsTo_chartBall3 i).mono_left hU3))).contDiffOn).of_le (WithTop.coe_le_coe.2 le_top)
  obtain ⟨Lτ, hLτ⟩ := exists_lipschitzOnWith_of_contDiffOn_isCompact hU_open hW_comp hδ_sub
    (hτ_cd.of_le (WithTop.coe_le_coe.2 le_top))
  obtain ⟨LV, hLV⟩ := exists_lipschitzOnWith_of_contDiffOn_isCompact hU_open hW_comp hδ_sub hV_cd
  obtain ⟨Ld, hLd⟩ := exists_lipschitzOnWith_of_contDiffOn_isCompact hU_open hW_comp hδ_sub hdFun_cd
  obtain ⟨BV₀, hBV₀⟩ :=
    (hW_comp.image_of_continuousOn (hV_cd.continuousOn.norm.mono hδ_sub)).bddAbove
  obtain ⟨Bd₀, hBd₀⟩ :=
    (hW_comp.image_of_continuousOn (hdFun_cd.continuousOn.norm.mono hδ_sub)).bddAbove
  let BV : ℝ≥0 := (max BV₀ 0).toNNReal
  let Bd : ℝ≥0 := (max Bd₀ 0).toNNReal
  have hBV : ∀ y ∈ W, ‖V y‖ ≤ BV := fun y hy ↦ by
    rw [Real.coe_toNNReal _ (le_max_right _ _)]
    exact (hBV₀ ⟨y, hy, rfl⟩).trans (le_max_left _ _)
  have hBd : ∀ y ∈ W, |dFun y| ≤ Bd := fun y hy ↦ by
    rw [Real.coe_toNNReal _ (le_max_right _ _)]
    exact (hBd₀ ⟨y, hy, rfl⟩).trans (le_max_left _ _)
  let D : ℝ≥0 := (Metric.diam W).toNNReal
  have hdiam_le : ∀ x ∈ W, ∀ y ∈ W, dist x y ≤ (D : ℝ) := fun x hx y hy ↦ by
    rw [Real.coe_toNNReal _ Metric.diam_nonneg]
    exact Metric.dist_le_diam_of_mem hW_comp.isBounded hx hy
  have hW_holder : ∀ {F : Type} [NormedAddCommGroup F] {g : E_d → F} {Lg : ℝ≥0},
      LipschitzOnWith Lg g W →
      ∀ x ∈ W, ∀ y ∈ W, dist (g x) (g y) ≤ (Lg * (1 + D) : ℝ) * dist x y ^ (α : ℝ) := by
    intro F _ g Lg hLg x hx y hy
    have h1 : dist (g x) (g y) ≤ Lg * dist x y := by
      simpa only [edist_dist, ENNReal.coe_le_coe] using
        (ENNReal.ofReal_le_ofReal_iff (by positivity)).1
          (by simpa [edist_dist, ENNReal.ofReal_mul (NNReal.coe_nonneg _)] using hLg hx hy)
    by_cases hlt : dist x y ≤ 1
    · have hpow : dist x y ≤ dist x y ^ (α : ℝ) := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge' dist_nonneg hlt (NNReal.coe_nonneg α)
            (show (α : ℝ) ≤ 1 from hα1)
      calc dist (g x) (g y) ≤ Lg * dist x y := h1
        _ ≤ Lg * dist x y ^ (α : ℝ) := mul_le_mul_of_nonneg_left hpow (NNReal.coe_nonneg _)
        _ ≤ (Lg * (1 + D)) * dist x y ^ (α : ℝ) := mul_le_mul_of_nonneg_right
            (le_mul_of_one_le_right (NNReal.coe_nonneg Lg) (by linarith [NNReal.coe_nonneg D]))
            (by positivity)
    · push Not at hlt
      have hpow1 : (1 : ℝ) ≤ dist x y ^ (α : ℝ) :=
        Real.one_le_rpow hlt.le (NNReal.coe_nonneg α)
      calc dist (g x) (g y) ≤ Lg * dist x y := h1
        _ ≤ Lg * D := mul_le_mul_of_nonneg_left (hdiam_le x hx y hy) (NNReal.coe_nonneg _)
        _ ≤ Lg * (1 + D) := by nlinarith [NNReal.coe_nonneg Lg]
        _ ≤ (Lg * (1 + D)) * dist x y ^ (α : ℝ) :=
            le_mul_of_one_le_right (by positivity) hpow1
  let C_in : ℝ≥0 := BV * Lτ ^ (α : ℝ) + LV * (1 + D) + Bd * Lτ ^ (α : ℝ) + Ld * (1 + D)
  let C_out : ℝ≥0 := (2 * (BV + Bd) / δ ^ (α : ℝ) : ℝ).toNNReal
  refine ⟨max C_in C_out, fun u N₀ N₁ H₀ H₁ hN₀ hN₁ hH₀ hH₁ ↦ ?_⟩
  let R : E_d → ℝ := pairCommutator A i j u
  have hpush_md : ContMDiff I 𝓘(ℝ) 2 (A.pushforward j (u.chart j)) :=
    A.pushforward_contMDiff (WithTop.coe_le_coe.2 le_top) j (A.isCompact_chartSupport j)
      ((A.chartSupport_subset_chartBall j).trans
        ((A.chartBall_subset_chartBall2 j).trans (A.chartBall2_subset_chartBall3 j)))
      (u.chart j).contDiff (fun y hy ↦ u.chart_eq_zero_of_notMem j hy)
  have hR_zero : ∀ y ∉ K, R y = 0 := fun y hy ↦ by
    dsimp only [R, pairCommutator]
    by_cases hy3 : y ∈ A.chartBall3 i
    · rw [indicator_of_mem hy3]
      by_cases hys : y ∈ A.chartSupport i
      · have hnotT : chartInvMap (I := I) (A.center i) y ∉ T := fun hT ↦ hy ⟨hys, hT⟩
        have h0_push :
            A.pushforward j (u.chart j) =ᶠ[𝓝 (chartInvMap (I := I) (A.center i) y)] 0 := by
          filter_upwards [hT_closed.isOpen_compl.mem_nhds hnotT] with z hz
          by_cases hz3 : z ∈ A.chartOpen3 j
          · rw [A.pushforward_of_mem j _ hz3]
            exact u.chart_eq_zero_of_notMem j fun hmem ↦ hz ⟨_, hmem, A.chartInv_chartCoord j hz3⟩
          · exact A.pushforward_of_notMem j _ hz3
        have hg0 : mgradient I (A.pushforward j (u.chart j))
            (chartInvMap (I := I) (A.center i) y) = 0 := by
          rw [mgradient_def]
          have hmv : mvfderiv I (A.pushforward j (u.chart j))
              (chartInvMap (I := I) (A.center i) y) = 0 := by
            ext v
            change mfderiv I 𝓘(ℝ) (A.pushforward j (u.chart j)) _ v = 0
            rw [h0_push.mfderiv_eq]
            change mfderiv I 𝓘(ℝ) (fun _ : M ↦ (0 : ℝ)) _ v = 0
            rw [mfderiv_const]
            rfl
          rw [hmv, map_zero]
        rw [hg0, inner_zero_right, mul_zero, zero_add, h0_push.eq_of_nhds, Pi.zero_apply, zero_mul]
      · have hSi_closed : IsClosed (chartInvMap (I := I) (A.center i) '' A.chartSupport i) :=
          ((A.isCompact_chartSupport i).image_of_continuousOn
            (continuousOn_chartInvMap (A.center i) ((A.mapsTo_chartBall i).mono_left
              (A.chartSupport_subset_chartBall i)))).isClosed
        have hnotSi : chartInvMap (I := I) (A.center i) y ∉
            chartInvMap (I := I) (A.center i) '' A.chartSupport i := by
          rintro ⟨w, hw, hweq⟩
          have hwcl3 : w ∈ A.chartClosedBall3 i :=
            A.chartBall3_subset_chartClosedBall3 i
              ((A.chartBall2_subset_chartBall3 i)
                ((A.chartBall_subset_chartBall2 i) (A.chartSupport_subset_chartBall i hw)))
          have hycl3 : y ∈ A.chartClosedBall3 i := A.chartBall3_subset_chartClosedBall3 i hy3
          have hwy : w = y := by
            have := congrArg (A.chartCoord i) hweq
            rwa [A.chartCoord_chartInv i hwcl3, A.chartCoord_chartInv i hycl3] at this
          exact hys (hwy ▸ hw)
        have h0_part : A.partition i =ᶠ[𝓝 (chartInvMap (I := I) (A.center i) y)] 0 := by
          filter_upwards [hSi_closed.isOpen_compl.mem_nhds hnotSi] with z hz
          by_cases hz3 : z ∈ A.chartOpen3 i
          · rw [← partitionChart_chartCoord A i hz3]
            apply image_eq_zero_of_notMem_tsupport
            intro hmem
            exact hz ⟨A.chartCoord i z, A.tsupport_partitionChart_subset i hmem,
              A.chartInv_chartCoord i hz3⟩
          · exact partition_eq_zero_of_notMem_chartOpen3 A i hz3
        have hg0 : mgradient I (A.partition i) (chartInvMap (I := I) (A.center i) y) = 0 := by
          rw [mgradient_def]
          have hmv : mvfderiv I (A.partition i) (chartInvMap (I := I) (A.center i) y) = 0 := by
            ext v
            change mfderiv I 𝓘(ℝ) (A.partition i) _ v = 0
            rw [h0_part.mfderiv_eq]
            change mfderiv I 𝓘(ℝ) (fun _ : M ↦ (0 : ℝ)) _ v = 0
            rw [mfderiv_const]
            rfl
          rw [hmv, map_zero]
        have hΔ0 : laplaceBeltrami I (A.partition i) (chartInvMap (I := I) (A.center i) y) = 0 :=
          laplaceBeltrami_eq_zero_of_eventuallyEq_zero
            ((A.partition i).contMDiff.of_le (WithTop.coe_le_coe.2 le_top)) h0_part
        rw [hg0, inner_zero_left, mul_zero, zero_add, hΔ0, mul_zero]
    · rw [indicator_of_notMem hy3]
  have hR_eq_U : ∀ y ∈ U,
      R y = fderiv ℝ (u.chart j : _ → ℝ) (τ y) (V y) + u.chart j (τ y) * dFun y := by
    intro y hy
    have hy3 : y ∈ A.chartBall3 i :=
      (A.chartBall2_subset_chartBall3 i) ((A.chartBall_subset_chartBall2 i) hy.1)
    dsimp only [R, pairCommutator]
    rw [indicator_of_mem hy3, A.pushforward_of_mem j _ hy.2]
    congr 1
    have hbase : chartInvMap (I := I) (A.center i) y ∈
        (trivializationAt E (TangentSpace I) (A.center i)).baseSet :=
      mapsTo_chartInvMap_baseSet (A.center i) (A.mapsTo_chartBall3 i) hy3
    have hsrc : chartInvMap (I := I) (A.center i) y ∈ (chartAt H (A.center i)).source := by
      simpa only [TangentBundle.trivializationAt_baseSet] using hbase
    rw [inner_mgradient_right, mgradient_def,
      rieszDual_eq_sum_chartLocalFrame (I := I) (A.center i) hsrc, map_sum, Finset.mul_sum]
    have hrhs : fderiv ℝ (u.chart j : _ → ℝ) (τ y) (V y) =
        ∑ l, ∑ k, (2 * chartInvGramMatrix (I := I) (A.center i)
          (chartInvMap (I := I) (A.center i) y) k l *
          fderiv ℝ (A.partitionChart i) y (EuclideanSpace.single k 1)) *
          fderiv ℝ (u.chart j : _ → ℝ) (τ y) (fderiv ℝ τ y (EuclideanSpace.single l 1)) := by
      dsimp only [V]
      rw [map_sum]
      simp_rw [map_sum, map_smul, smul_eq_mul]
      rw [Finset.sum_comm]
    rw [hrhs]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hφ_ev : A.partition i ∘ chartInvMap (I := I) (A.center i) =ᶠ[𝓝 y] A.partitionChart i := by
      filter_upwards [(A.isOpen_chartBall3 i).mem_nhds hy3] with w hw
      have hwcl3 : w ∈ A.chartClosedBall3 i := A.chartBall3_subset_chartClosedBall3 i hw
      have hwopen3 : chartInvMap (I := I) (A.center i) w ∈ A.chartOpen3 i := by
        rw [A.chartOpen3_eq_inter i]
        exact ⟨by simpa only [extChartAt_source, TangentBundle.trivializationAt_baseSet] using
            mapsTo_chartInvMap_baseSet (A.center i) (A.mapsTo_chartClosedBall3 i) hwcl3,
          by simpa only [mem_preimage, A.chartCoord_chartInv i hwcl3] using hw⟩
      dsimp only [Function.comp_apply]
      rw [← partitionChart_chartCoord A i hwopen3, A.chartCoord_chartInv i hwcl3]
    have hpart_k : mvfderiv I (A.partition i) (chartInvMap (I := I) (A.center i) y)
        (chartLocalFrame (I := I) (A.center i) k (chartInvMap (I := I) (A.center i) y)) =
        fderiv ℝ (A.partitionChart i) y (EuclideanSpace.single k (1 : ℝ)) := by
      rw [mvfderiv_chartLocalFrame_eq_fderiv_comp_chartInv (A.mapsTo_chartBall3 i hy3)
        ((A.partition i).contMDiff.mdifferentiableAt (by simp)) k, hφ_ev.fderiv_eq]
    have hpush_ev : A.pushforward j (u.chart j) ∘ chartInvMap (I := I) (A.center i) =ᶠ[𝓝 y]
        (u.chart j : _ → ℝ) ∘ τ := by
      filter_upwards [hU_open.mem_nhds hy] with w hw
      exact A.pushforward_of_mem j _ hw.2
    have hpush_l : mvfderiv I (A.pushforward j (u.chart j)) (chartInvMap (I := I) (A.center i) y)
        (chartLocalFrame (I := I) (A.center i) l (chartInvMap (I := I) (A.center i) y)) =
        fderiv ℝ (u.chart j : _ → ℝ) (τ y) (fderiv ℝ τ y (EuclideanSpace.single l (1 : ℝ))) := by
      rw [mvfderiv_chartLocalFrame_eq_fderiv_comp_chartInv (A.mapsTo_chartBall3 i hy3)
        (hpush_md.mdifferentiableAt (by simp)) l, hpush_ev.fderiv_eq]
      have h1 : HasFDerivAt (u.chart j : _ → ℝ) (fderiv ℝ (u.chart j : _ → ℝ) (τ y)) (τ y) :=
        ((u.chart j).contDiff.differentiable (by norm_num) (τ y)).hasFDerivAt
      have h2 : HasFDerivAt τ (fderiv ℝ τ y) y :=
        ((hτ_cd.contDiffAt (hU_open.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
      rw [(h1.comp y h2).fderiv, ContinuousLinearMap.comp_apply]
    have hsymm :
        chartInvGramMatrix (I := I) (A.center i) (chartInvMap (I := I) (A.center i) y) l k =
        chartInvGramMatrix (I := I) (A.center i) (chartInvMap (I := I) (A.center i) y) k l := by
      have hpos : (chartInvGramMatrix (I := I) (A.center i)
          (chartInvMap (I := I) (A.center i) y)).PosDef := by
        rw [chartInvGramMatrix_def]
        exact (posDef_chartGramMatrix (A.center i) hbase).inv
      simpa only [star_trivial] using hpos.isHermitian.apply k l
    rw [hpart_k, hpush_l, hsymm]
    ring
  have hR_bd : ∀ y, |R y| ≤ (BV : ℝ) * N₁ + (Bd : ℝ) * N₀ := fun y ↦ by
    by_cases hy : y ∈ K
    · have hyW : y ∈ W := self_subset_cthickening K hy
      rw [hR_eq_U y (hKU hy)]
      calc |fderiv ℝ (u.chart j : _ → ℝ) (τ y) (V y) + u.chart j (τ y) * dFun y|
          ≤ |fderiv ℝ (u.chart j : _ → ℝ) (τ y) (V y)| + |u.chart j (τ y) * dFun y| :=
            abs_add_le _ _
        _ ≤ ‖fderiv ℝ (u.chart j : _ → ℝ) (τ y)‖ * ‖V y‖ +
            ‖u.chart j (τ y)‖ * |dFun y| := by
            rw [abs_mul, Real.norm_eq_abs]
            gcongr
            exact (fderiv ℝ (u.chart j : _ → ℝ) (τ y)).le_opNorm (V y)
        _ ≤ N₁ * BV + N₀ * Bd := by
            gcongr
            · exact hN₁ (τ y)
            · exact hBV y hyW
            · exact hN₀ (τ y)
            · exact hBd y hyW
        _ = (BV : ℝ) * N₁ + (Bd : ℝ) * N₀ := by ring
    · rw [hR_zero y hy, abs_zero]
      positivity
  refine holderOnWith_univ.1 (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_)
  change dist (R x) (R y) ≤ _
  by_cases hnot : x ∉ K ∧ y ∉ K
  · rw [hR_zero x hnot.1, hR_zero y hnot.2, dist_self]
    positivity
  · by_cases hdist : δ ≤ dist x y
    · have hpow : δ ^ (α : ℝ) ≤ dist x y ^ (α : ℝ) :=
        Real.rpow_le_rpow hδ_pos.le hdist (NNReal.coe_nonneg α)
      have h1 : dist (R x) (R y) ≤ 2 * ((BV : ℝ) * N₁ + (Bd : ℝ) * N₀) := by
        rw [Real.dist_eq]
        calc |R x - R y| ≤ |R x| + |R y| := abs_sub _ _
          _ ≤ ((BV : ℝ) * N₁ + (Bd : ℝ) * N₀) + ((BV : ℝ) * N₁ + (Bd : ℝ) * N₀) :=
              add_le_add (hR_bd x) (hR_bd y)
          _ = 2 * ((BV : ℝ) * N₁ + (Bd : ℝ) * N₀) := by ring
      have h2 : 2 * ((BV : ℝ) * N₁ + (Bd : ℝ) * N₀) ≤
          2 * ((BV : ℝ) + Bd) * ((N₀ : ℝ) + N₁ + H₀ + H₁) := by
        nlinarith [NNReal.coe_nonneg BV, NNReal.coe_nonneg Bd, NNReal.coe_nonneg N₀,
          NNReal.coe_nonneg N₁, NNReal.coe_nonneg H₀, NNReal.coe_nonneg H₁]
      have hC_out : (2 * ((BV : ℝ) + Bd) / δ ^ (α : ℝ)) ≤ (max C_in C_out : ℝ≥0) := by
        refine le_trans ?_ (NNReal.coe_le_coe.2 (le_max_right C_in C_out))
        exact le_of_eq (Real.coe_toNNReal (2 * ((BV : ℝ) + Bd) / δ ^ (α : ℝ)) (by positivity)).symm
      have hδp : 0 < δ ^ (α : ℝ) := Real.rpow_pos_of_pos hδ_pos _
      calc dist (R x) (R y)
          ≤ 2 * ((BV : ℝ) + Bd) * ((N₀ : ℝ) + N₁ + H₀ + H₁) := h1.trans h2
        _ = (2 * ((BV : ℝ) + Bd) / δ ^ (α : ℝ)) * ((N₀ : ℝ) + N₁ + H₀ + H₁) * δ ^ (α : ℝ) := by
            field_simp [hδp.ne']
        _ ≤ (max C_in C_out : ℝ≥0) * ((N₀ : ℝ) + N₁ + H₀ + H₁) * dist x y ^ (α : ℝ) := by
            gcongr
        _ = ((max C_in C_out * (N₀ + N₁ + H₀ + H₁) : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
            push_cast; ring
    · push Not at hdist
      have hW_xy : x ∈ W ∧ y ∈ W := by
        rw [not_and_or, not_not, not_not] at hnot
        rcases hnot with hxK | hyK
        · refine ⟨self_subset_cthickening K hxK, ?_⟩
          exact mem_cthickening_of_dist_le y x δ K hxK (by rw [dist_comm]; exact hdist.le)
        · refine ⟨mem_cthickening_of_dist_le x y δ K hyK hdist.le,
            self_subset_cthickening K hyK⟩
      rw [hR_eq_U x (hδ_sub hW_xy.1), hR_eq_U y (hδ_sub hW_xy.2), Real.dist_eq]
      have hτ_dist : dist (τ x) (τ y) ≤ Lτ * dist x y := by
        simpa only [edist_dist, ENNReal.coe_le_coe] using
          (ENNReal.ofReal_le_ofReal_iff (by positivity)).1
            (by simpa [edist_dist, ENNReal.ofReal_mul (NNReal.coe_nonneg _)] using
              hLτ hW_xy.1 hW_xy.2)
      have hτ_pow : dist (τ x) (τ y) ^ (α : ℝ) ≤ (Lτ : ℝ) ^ (α : ℝ) * dist x y ^ (α : ℝ) := by
        calc dist (τ x) (τ y) ^ (α : ℝ)
            ≤ ((Lτ : ℝ) * dist x y) ^ (α : ℝ) :=
              Real.rpow_le_rpow dist_nonneg hτ_dist (NNReal.coe_nonneg α)
          _ = (Lτ : ℝ) ^ (α : ℝ) * dist x y ^ (α : ℝ) :=
              Real.mul_rpow (NNReal.coe_nonneg Lτ) dist_nonneg
      have hV_diff : ‖V x - V y‖ ≤ (LV * (1 + D) : ℝ) * dist x y ^ (α : ℝ) := by
        simpa [dist_eq_norm] using hW_holder hLV x hW_xy.1 y hW_xy.2
      have hd_diff : |dFun x - dFun y| ≤ (Ld * (1 + D) : ℝ) * dist x y ^ (α : ℝ) := by
        simpa [Real.dist_eq] using hW_holder hLd x hW_xy.1 y hW_xy.2
      have hDu_diff : ‖fderiv ℝ (u.chart j : _ → ℝ) (τ x) - fderiv ℝ (u.chart j : _ → ℝ) (τ y)‖ ≤
          H₁ * (Lτ : ℝ) ^ (α : ℝ) * dist x y ^ (α : ℝ) := by
        calc ‖fderiv ℝ (u.chart j : _ → ℝ) (τ x) - fderiv ℝ (u.chart j : _ → ℝ) (τ y)‖
            = dist (fderiv ℝ (u.chart j : _ → ℝ) (τ x)) (fderiv ℝ (u.chart j : _ → ℝ) (τ y)) :=
              (dist_eq_norm _ _).symm
          _ ≤ H₁ * dist (τ x) (τ y) ^ (α : ℝ) := hH₁.dist_le (τ x) (τ y)
          _ ≤ H₁ * ((Lτ : ℝ) ^ (α : ℝ) * dist x y ^ (α : ℝ)) :=
              mul_le_mul_of_nonneg_left hτ_pow (NNReal.coe_nonneg H₁)
          _ = H₁ * (Lτ : ℝ) ^ (α : ℝ) * dist x y ^ (α : ℝ) := by ring
      have hu_diff : |u.chart j (τ x) - u.chart j (τ y)| ≤
          H₀ * (Lτ : ℝ) ^ (α : ℝ) * dist x y ^ (α : ℝ) := by
        calc |u.chart j (τ x) - u.chart j (τ y)|
            = dist (u.chart j (τ x)) (u.chart j (τ y)) := (Real.dist_eq _ _).symm
          _ ≤ H₀ * dist (τ x) (τ y) ^ (α : ℝ) := hH₀.dist_le (τ x) (τ y)
          _ ≤ H₀ * ((Lτ : ℝ) ^ (α : ℝ) * dist x y ^ (α : ℝ)) :=
              mul_le_mul_of_nonneg_left hτ_pow (NNReal.coe_nonneg H₀)
          _ = H₀ * (Lτ : ℝ) ^ (α : ℝ) * dist x y ^ (α : ℝ) := by ring
      have hterm1 : |fderiv ℝ (u.chart j : _ → ℝ) (τ x) (V x) -
          fderiv ℝ (u.chart j : _ → ℝ) (τ y) (V y)| ≤
          ((BV : ℝ) * (Lτ : ℝ) ^ (α : ℝ) * H₁ + (LV * (1 + D) : ℝ) * N₁) *
            dist x y ^ (α : ℝ) := by
        have hsplit : fderiv ℝ (u.chart j : _ → ℝ) (τ x) (V x) -
            fderiv ℝ (u.chart j : _ → ℝ) (τ y) (V y) =
            (fderiv ℝ (u.chart j : _ → ℝ) (τ x) - fderiv ℝ (u.chart j : _ → ℝ) (τ y)) (V x) +
            fderiv ℝ (u.chart j : _ → ℝ) (τ y) (V x - V y) := by
          simp [map_sub]
        rw [hsplit]
        calc |(fderiv ℝ (u.chart j : _ → ℝ) (τ x) - fderiv ℝ (u.chart j : _ → ℝ) (τ y)) (V x) +
              fderiv ℝ (u.chart j : _ → ℝ) (τ y) (V x - V y)|
            ≤ ‖(fderiv ℝ (u.chart j : _ → ℝ) (τ x) - fderiv ℝ (u.chart j : _ → ℝ) (τ y)) (V x)‖ +
              ‖fderiv ℝ (u.chart j : _ → ℝ) (τ y) (V x - V y)‖ := by
              rw [Real.norm_eq_abs, Real.norm_eq_abs]
              exact abs_add_le _ _
          _ ≤ ‖fderiv ℝ (u.chart j : _ → ℝ) (τ x) - fderiv ℝ (u.chart j : _ → ℝ) (τ y)‖ * ‖V x‖ +
              ‖fderiv ℝ (u.chart j : _ → ℝ) (τ y)‖ * ‖V x - V y‖ :=
              add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
          _ ≤ (H₁ * (Lτ : ℝ) ^ (α : ℝ) * dist x y ^ (α : ℝ)) * BV +
              N₁ * ((LV * (1 + D) : ℝ) * dist x y ^ (α : ℝ)) := by
              gcongr
              · exact hBV x hW_xy.1
              · exact hN₁ (τ y)
          _ = ((BV : ℝ) * (Lτ : ℝ) ^ (α : ℝ) * H₁ + (LV * (1 + D) : ℝ) * N₁) *
              dist x y ^ (α : ℝ) := by ring
      have hterm2 : |u.chart j (τ x) * dFun x - u.chart j (τ y) * dFun y| ≤
          ((Bd : ℝ) * (Lτ : ℝ) ^ (α : ℝ) * H₀ + (Ld * (1 + D) : ℝ) * N₀) *
            dist x y ^ (α : ℝ) := by
        have hsplit : u.chart j (τ x) * dFun x - u.chart j (τ y) * dFun y =
            (u.chart j (τ x) - u.chart j (τ y)) * dFun x + u.chart j (τ y) * (dFun x - dFun y) := by
          ring
        rw [hsplit]
        calc |(u.chart j (τ x) - u.chart j (τ y)) * dFun x + u.chart j (τ y) * (dFun x - dFun y)|
            ≤ |(u.chart j (τ x) - u.chart j (τ y)) * dFun x| +
              |u.chart j (τ y) * (dFun x - dFun y)| := abs_add_le _ _
          _ = |u.chart j (τ x) - u.chart j (τ y)| * |dFun x| +
              ‖u.chart j (τ y)‖ * |dFun x - dFun y| := by rw [abs_mul, abs_mul, Real.norm_eq_abs]
          _ ≤ (H₀ * (Lτ : ℝ) ^ (α : ℝ) * dist x y ^ (α : ℝ)) * Bd +
              N₀ * ((Ld * (1 + D) : ℝ) * dist x y ^ (α : ℝ)) := by
              gcongr
              · exact hBd x hW_xy.1
              · exact hN₀ (τ y)
          _ = ((Bd : ℝ) * (Lτ : ℝ) ^ (α : ℝ) * H₀ + (Ld * (1 + D) : ℝ) * N₀) *
              dist x y ^ (α : ℝ) := by ring
      have hsum_le : |(fderiv ℝ (u.chart j : _ → ℝ) (τ x) (V x) + u.chart j (τ x) * dFun x) -
          (fderiv ℝ (u.chart j : _ → ℝ) (τ y) (V y) + u.chart j (τ y) * dFun y)| ≤
          ((BV : ℝ) * (Lτ : ℝ) ^ (α : ℝ) * H₁ + (LV * (1 + D) : ℝ) * N₁ +
            ((Bd : ℝ) * (Lτ : ℝ) ^ (α : ℝ) * H₀ + (Ld * (1 + D) : ℝ) * N₀)) *
            dist x y ^ (α : ℝ) := by
        have hre : (fderiv ℝ (u.chart j : _ → ℝ) (τ x) (V x) + u.chart j (τ x) * dFun x) -
            (fderiv ℝ (u.chart j : _ → ℝ) (τ y) (V y) + u.chart j (τ y) * dFun y) =
            (fderiv ℝ (u.chart j : _ → ℝ) (τ x) (V x) - fderiv ℝ (u.chart j : _ → ℝ) (τ y) (V y)) +
            (u.chart j (τ x) * dFun x - u.chart j (τ y) * dFun y) := by ring
        rw [hre]
        calc _ ≤ |fderiv ℝ (u.chart j : _ → ℝ) (τ x) (V x) -
                fderiv ℝ (u.chart j : _ → ℝ) (τ y) (V y)| +
              |u.chart j (τ x) * dFun x - u.chart j (τ y) * dFun y| := abs_add_le _ _
          _ ≤ _ := by linarith [hterm1, hterm2]
      refine hsum_le.trans ?_
      have hcoeff_le : (BV : ℝ) * (Lτ : ℝ) ^ (α : ℝ) * H₁ + (LV * (1 + D) : ℝ) * N₁ +
          ((Bd : ℝ) * (Lτ : ℝ) ^ (α : ℝ) * H₀ + (Ld * (1 + D) : ℝ) * N₀) ≤
          (max C_in C_out : ℝ≥0) * ((N₀ : ℝ) + N₁ + H₀ + H₁) := by
        have hCin : (C_in : ℝ) ≤ (max C_in C_out : ℝ≥0) :=
          NNReal.coe_le_coe.2 (le_max_left C_in C_out)
        have hC_exp : (C_in : ℝ) = (BV : ℝ) * (Lτ : ℝ) ^ (α : ℝ) + (LV * (1 + D) : ℝ) +
            (Bd : ℝ) * (Lτ : ℝ) ^ (α : ℝ) + (Ld * (1 + D) : ℝ) := by
          dsimp [C_in]
        have ha1 : 0 ≤ (BV : ℝ) * (Lτ : ℝ) ^ (α : ℝ) := by positivity
        have ha2 : 0 ≤ (LV * (1 + D) : ℝ) := by positivity
        have ha3 : 0 ≤ (Bd : ℝ) * (Lτ : ℝ) ^ (α : ℝ) := by positivity
        have ha4 : 0 ≤ (Ld * (1 + D) : ℝ) := by positivity
        nlinarith [NNReal.coe_nonneg N₀, NNReal.coe_nonneg N₁, NNReal.coe_nonneg H₀,
          NNReal.coe_nonneg H₁]
      calc _ ≤ (max C_in C_out : ℝ≥0) * ((N₀ : ℝ) + N₁ + H₀ + H₁) * dist x y ^ (α : ℝ) :=
            mul_le_mul_of_nonneg_right hcoeff_le (by positivity)
        _ = ((max C_in C_out * (N₀ + N₁ + H₀ + H₁) : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
            push_cast; ring

/-- Identity linking `chartLaplaceOpCLM` of `u.chart i` to `(Δ_g u).chart i` plus the sum of
pairwise lower-order commutators. -/
private lemma chartLaplaceOpCLM_eq_chart_laplace_add_comm (A : ManifoldAtlas I M) {α : ℝ≥0}
    (hα1 : α ≤ 1) (u : ManifoldCkHolder 2 A α) (i : Fin A.count)
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    chartLaplaceOpCLM A hα1 i (u.chart i) y =
      (laplaceBeltramiCLM A hα1 u).chart i y +
        ∑ j : Fin A.count, pairCommutator A i j u y := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
  have hpush_eq : A.pushforward i (u.chart i) = A.partition i * (u : M → ℝ) := by
    funext x
    by_cases hx : x ∈ A.chartOpen3 i
    · rw [A.pushforward_of_mem i _ hx, u.chart_apply_eq_loc i, A.loc_eq_partitionChart_mul,
        partitionChart_chartCoord A i hx, A.chartInv_chartCoord i hx, Pi.mul_apply]
    · rw [A.pushforward_of_notMem i _ hx, Pi.mul_apply,
        partition_eq_zero_of_notMem_chartOpen3 A i hx, zero_mul]
  have hpush_md : ∀ j : Fin A.count, ContMDiff I 𝓘(ℝ) 2 (A.pushforward j (u.chart j)) := fun j ↦
    A.pushforward_contMDiff (WithTop.coe_le_coe.2 le_top) j (A.isCompact_chartSupport j)
      ((A.chartSupport_subset_chartBall j).trans
        ((A.chartBall_subset_chartBall2 j).trans (A.chartBall2_subset_chartBall3 j)))
      (u.chart j).contDiff (fun w hw ↦ u.chart_eq_zero_of_notMem j hw)
  by_cases hys : y ∈ A.chartSupport i
  · have hy3 : y ∈ A.chartBall3 i :=
      (A.chartBall2_subset_chartBall3 i)
        ((A.chartBall_subset_chartBall2 i) (A.chartSupport_subset_chartBall i hys))
    have hycl : y ∈ A.chartClosedBall i :=
      A.chartBall_subset_chartClosedBall i (A.chartSupport_subset_chartBall i hys)
    have hL_eq : chartLaplaceOpCLM A hα1 i (u.chart i) y =
        laplaceBeltrami I (A.pushforward i (u.chart i)) (chartInvMap (I := I) (A.center i) y) := by
      rw [chartLaplaceOpCLM_apply, chartCoeffA_eq_of_mem_chartClosedBall A i hycl,
        chartCoeffB_eq_of_mem_chartClosedBall A i hycl,
        laplaceBeltrami_comp_chartInv (A.center i) (A.isOpen_chartBall3 i)
          (A.mapsTo_chartBall3 i) (hpush_md i) hy3]
      have hev : A.pushforward i (u.chart i) ∘ chartInvMap (I := I) (A.center i) =ᶠ[𝓝 y]
          (u.chart i : _ → ℝ) := by
        filter_upwards [(A.isOpen_chartBall3 i).mem_nhds hy3] with w hw
        have hwcl3 : w ∈ A.chartClosedBall3 i := A.chartBall3_subset_chartClosedBall3 i hw
        have hwopen3 : chartInvMap (I := I) (A.center i) w ∈ A.chartOpen3 i := by
          rw [A.chartOpen3_eq_inter i]
          exact ⟨by simpa only [extChartAt_source, TangentBundle.trivializationAt_baseSet] using
              mapsTo_chartInvMap_baseSet (A.center i) (A.mapsTo_chartClosedBall3 i) hwcl3,
            by simpa only [mem_preimage, A.chartCoord_chartInv i hwcl3] using hw⟩
        dsimp only [Function.comp_apply]
        rw [A.pushforward_of_mem i _ hwopen3, A.chartCoord_chartInv i hwcl3]
      have hfd1 : fderiv ℝ (A.pushforward i (u.chart i) ∘ chartInvMap (I := I) (A.center i)) =ᶠ[𝓝 y]
          fderiv ℝ (u.chart i : _ → ℝ) := by
        filter_upwards [hev.eventuallyEq_nhds] with w hw
        exact hw.fderiv_eq
      rw [hfd1.eq_of_nhds, hfd1.fderiv_eq]
    rw [hL_eq, hpush_eq, laplaceBeltrami_mul I
      ((A.partition i).contMDiff.of_le (WithTop.coe_le_coe.2 le_top)) u.contMDiff]
    have hfirst : (laplaceBeltramiCLM A hα1 u).chart i y =
        A.partition i (chartInvMap (I := I) (A.center i) y) *
          laplaceBeltrami I (u : M → ℝ) (chartInvMap (I := I) (A.center i) y) := by
      rw [ManifoldCkHolder.chart_apply_eq_loc, A.loc_eq_partitionChart_mul,
        laplaceBeltramiCLM_apply]
      have hycl3 : y ∈ A.chartClosedBall3 i := A.chartBall3_subset_chartClosedBall3 i hy3
      have hyopen3 : chartInvMap (I := I) (A.center i) y ∈ A.chartOpen3 i := by
        rw [A.chartOpen3_eq_inter i]
        exact ⟨by simpa only [extChartAt_source, TangentBundle.trivializationAt_baseSet] using
            mapsTo_chartInvMap_baseSet (A.center i) (A.mapsTo_chartClosedBall3 i) hycl3,
          by simpa only [mem_preimage, A.chartCoord_chartInv i hycl3] using hy3⟩
      rw [← partitionChart_chartCoord A i hyopen3, A.chartCoord_chartInv i hycl3]
    rw [hfirst]
    simp only [pairCommutator, indicator_of_mem hy3, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, ← inner_sum]
    have hu_sum : (u : M → ℝ) = fun z ↦ ∑ j : Fin A.count, A.pushforward j (u.chart j) z :=
      coe_eq_sum_pushforward u
    have hgrad_sum : mgradient I (u : M → ℝ) (chartInvMap (I := I) (A.center i) y) =
        ∑ j : Fin A.count, mgradient I (A.pushforward j (u.chart j))
          (chartInvMap (I := I) (A.center i) y) := by
      have hrec : ∀ (s : Finset (Fin A.count)),
          mgradient I (fun z ↦ ∑ j ∈ s, A.pushforward j (u.chart j) z)
              (chartInvMap (I := I) (A.center i) y) =
            ∑ j ∈ s, mgradient I (A.pushforward j (u.chart j))
              (chartInvMap (I := I) (A.center i) y) := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp [mgradient_const]
        | insert a s ha ih =>
          have hadd : (fun z ↦ ∑ j ∈ insert a s, A.pushforward j (u.chart j) z) =
              A.pushforward a (u.chart a) + fun z ↦ ∑ j ∈ s, A.pushforward j (u.chart j) z :=
            funext fun z ↦ Finset.sum_insert ha
          rw [hadd, congrFun (mgradient_add ((hpush_md a).mdifferentiable (by simp))
              ((ContMDiff.sum fun j _ ↦ hpush_md j).mdifferentiable (by simp))) _,
            Pi.add_apply, Finset.sum_insert ha, ih]
      rw [hu_sum]
      exact hrec Finset.univ
    rw [hgrad_sum, show u (chartInvMap (I := I) (A.center i) y) =
      ∑ j : Fin A.count, A.pushforward j (u.chart j) (chartInvMap (I := I) (A.center i) y) from
        congrFun hu_sum _]
    ring
  · have hL0 : chartLaplaceOpCLM A hα1 i (u.chart i) y = 0 := by
      simpa only [chartLaplaceSupportedCLM_apply] using
        mem_supportedHolderSubmodule_iff.1 (chartLaplaceSupportedCLM A hα1 i u).property y hys
    have hC0 : (laplaceBeltramiCLM A hα1 u).chart i y = 0 :=
      (laplaceBeltramiCLM A hα1 u).chart_eq_zero_of_notMem i hys
    rw [hL0, hC0, zero_add]
    symm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    dsimp only [pairCommutator]
    by_cases hy3 : y ∈ A.chartBall3 i
    · rw [indicator_of_mem hy3]
      have hSi_closed : IsClosed (chartInvMap (I := I) (A.center i) '' A.chartSupport i) :=
        ((A.isCompact_chartSupport i).image_of_continuousOn
          (continuousOn_chartInvMap (A.center i) ((A.mapsTo_chartBall i).mono_left
            (A.chartSupport_subset_chartBall i)))).isClosed
      have hnotSi : chartInvMap (I := I) (A.center i) y ∉
          chartInvMap (I := I) (A.center i) '' A.chartSupport i := by
        rintro ⟨w, hw, hweq⟩
        have hwcl3 : w ∈ A.chartClosedBall3 i :=
          A.chartBall3_subset_chartClosedBall3 i
            ((A.chartBall2_subset_chartBall3 i)
              ((A.chartBall_subset_chartBall2 i) (A.chartSupport_subset_chartBall i hw)))
        have hycl3 : y ∈ A.chartClosedBall3 i := A.chartBall3_subset_chartClosedBall3 i hy3
        have hwy : w = y := by
          have := congrArg (A.chartCoord i) hweq
          rwa [A.chartCoord_chartInv i hwcl3, A.chartCoord_chartInv i hycl3] at this
        exact hys (hwy ▸ hw)
      have h0_part : A.partition i =ᶠ[𝓝 (chartInvMap (I := I) (A.center i) y)] 0 := by
        filter_upwards [hSi_closed.isOpen_compl.mem_nhds hnotSi] with z hz
        by_cases hz3 : z ∈ A.chartOpen3 i
        · rw [← partitionChart_chartCoord A i hz3]
          apply image_eq_zero_of_notMem_tsupport
          intro hmem
          exact hz ⟨A.chartCoord i z, A.tsupport_partitionChart_subset i hmem,
            A.chartInv_chartCoord i hz3⟩
        · exact partition_eq_zero_of_notMem_chartOpen3 A i hz3
      have hg0 : mgradient I (A.partition i) (chartInvMap (I := I) (A.center i) y) = 0 := by
        rw [mgradient_def]
        have hmv : mvfderiv I (A.partition i) (chartInvMap (I := I) (A.center i) y) = 0 := by
          ext v
          change mfderiv I 𝓘(ℝ) (A.partition i) _ v = 0
          rw [h0_part.mfderiv_eq]
          change mfderiv I 𝓘(ℝ) (fun _ : M ↦ (0 : ℝ)) _ v = 0
          rw [mfderiv_const]
          rfl
        rw [hmv, map_zero]
      have hΔ0 : laplaceBeltrami I (A.partition i) (chartInvMap (I := I) (A.center i) y) = 0 :=
        laplaceBeltrami_eq_zero_of_eventuallyEq_zero
          ((A.partition i).contMDiff.of_le (WithTop.coe_le_coe.2 le_top)) h0_part
      rw [hg0, inner_zero_left, mul_zero, zero_add, hΔ0, mul_zero]
    · rw [indicator_of_notMem hy3]

/-- **Global Schauder estimate on a compact manifold**: for `0 < α < 1`, there exists `C ≥ 0`
such that every `u : ManifoldCkHolder 2 A α` with `|u| ≤ N` satisfies
`‖u‖_{2,α} ≤ C * (‖Δ_g u‖_{0,α} + N)`. -/
public theorem global_schauder_estimate (A : ManifoldAtlas I M) {α : ℝ≥0}
    (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : ManifoldCkHolder 2 A α) {N : ℝ}, 0 ≤ N →
      (∀ x, |u x| ≤ N) → ‖u‖ ≤ C * (‖laplaceBeltramiCLM A hα1.le u‖ + N) := by
  by_cases hd : Module.finrank ℝ E = 0
  · refine ⟨1, zero_le_one, fun u N hN huN ↦ ?_⟩
    rw [one_mul]
    refine ManifoldCkHolder.norm_le (add_nonneg (norm_nonneg _) hN) fun i ↦ ?_
    rw [CkHolderSpace.norm_eq]
    have hsub : Subsingleton (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) := by
      rw [hd]
      infer_instance
    have h0 : ‖(u.chart i).iteratedFDeriv 0‖ ≤ N := by
      refine (BoundedContinuousFunction.norm_le hN).2 fun y ↦ ?_
      rw [← (u.chart i).iteratedFDeriv_eq 0 y, show ((0 : Fin 3) : ℕ) = 0 from rfl,
        norm_iteratedFDeriv_zero, Real.norm_eq_abs, u.chart_apply_eq_loc i y,
        A.loc_eq_partitionChart_mul, abs_mul, abs_of_nonneg (A.partitionChart_nonneg i y)]
      calc A.partitionChart i y * |u (chartInvMap (I := I) (A.center i) y)|
          ≤ 1 * N := mul_le_mul (A.partitionChart_le_one i y) (huN _) (abs_nonneg _) zero_le_one
        _ = N := one_mul N
    have h1 : ‖(u.chart i).iteratedFDeriv 1‖ = 0 := by
      refine le_antisymm ((BoundedContinuousFunction.norm_le le_rfl).2 fun y ↦ ?_) (norm_nonneg _)
      rw [← (u.chart i).iteratedFDeriv_eq 1 y, show ((1 : Fin 3) : ℕ) = 1 from rfl,
        norm_iteratedFDeriv_one]
      refine ContinuousLinearMap.opNorm_le_bound _ le_rfl fun v ↦ ?_
      have hv : v = 0 := Subsingleton.elim v 0
      simp [hv]
    have h2 : ‖(u.chart i).iteratedFDeriv 2‖ = 0 := by
      refine le_antisymm ((BoundedContinuousFunction.norm_le le_rfl).2 fun y ↦ ?_) (norm_nonneg _)
      rw [← (u.chart i).iteratedFDeriv_eq 2 y, show ((2 : Fin 3) : ℕ) = 2 from rfl]
      refine ContinuousMultilinearMap.opNorm_le_bound le_rfl fun m ↦ ?_
      have hm : m 0 = 0 := Subsingleton.elim _ 0
      rw [(iteratedFDeriv ℝ 2 (u.chart i : _ → ℝ) y).map_coord_zero 0 hm, norm_zero, zero_mul]
    have hH : (nnHolderNorm α (iteratedFDeriv ℝ 2 (u.chart i : _ → ℝ)) : ℝ) = 0 := by
      have h0H : HolderWith 0 α (iteratedFDeriv ℝ 2 (u.chart i : _ → ℝ)) := fun x y ↦ by
        rw [Subsingleton.elim x y, edist_self]; exact zero_le
      exact le_antisymm (by exact_mod_cast h0H.nnholderNorm_le) (NNReal.coe_nonneg _)
    rw [Fin.sum_univ_three, h1, h2, hH]
    linarith [norm_nonneg (laplaceBeltramiCLM A hα1.le u)]
  have hd_pos : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero hd
  have hS_ex : ∀ i : Fin A.count, ∃ CS : ℝ≥0, ∀ (u : ManifoldCkHolder 2 A α) (N K : ℝ≥0),
      (∀ y, |u.chart i y| ≤ N) →
      HolderWith K α (fun y ↦ chartLaplaceOpCLM A hα1.le i (u.chart i) y) →
      HolderWith (CS * (K + N)) α (iteratedFDeriv ℝ 2 (u.chart i : _ → ℝ)) ∧
        (∀ y, ‖fderiv ℝ (u.chart i : _ → ℝ) y‖ ≤ CS * (K + N)) ∧
        (∀ y, ‖iteratedFDeriv ℝ 2 (u.chart i : _ → ℝ) y‖ ≤ CS * (K + N)) := by
    intro i
    obtain ⟨lam, Lam, hEll⟩ := exists_uniformlyEllipticOn_chartCoeffA A i
    let LA : ℝ≥0 := Finset.univ.sup fun p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) ↦
      ‖chartCoeffAHolder A hα1.le i p.1 p.2‖₊
    let LB : ℝ≥0 := ‖chartCoeffBHolder A hα1.le i‖₊
    let BB : ℝ≥0 := ‖chartCoeffBHolder A hα1.le i‖₊
    obtain ⟨CS, hCS⟩ := schauder_wholeSpace_fin hd_pos hα hα1 lam Lam (max LA LB) BB
    refine ⟨CS, fun u N K hN hK ↦ hCS (b := chartCoeffB A i) hEll (fun k l ↦ ?_) ?_ ?_
      (u.chart i).contDiff hN ?_ (u.chart i).memHolder_iteratedFDeriv ?_⟩
    · have h1 := (chartCoeffAHolder A hα1.le i k l).holderWith_nnnorm
      have hle : ‖chartCoeffAHolder A hα1.le i k l‖₊ ≤ max LA LB :=
        (Finset.le_sup (f := fun p : Fin _ × Fin _ ↦
          ‖chartCoeffAHolder A hα1.le i p.1 p.2‖₊)
          (Finset.mem_univ (k, l))).trans (le_max_left _ _)
      have hfn : (chartCoeffAHolder A hα1.le i k l : _ → ℝ) = fun y ↦ chartCoeffA A i y k l :=
        funext fun y ↦ chartCoeffAHolder_apply A hα1.le i k l y
      rw [← hfn]
      exact h1.mono hle
    · have h1 := (chartCoeffBHolder A hα1.le i).holderWith_nnnorm
      have hfn : (chartCoeffBHolder A hα1.le i : _ → _) = chartCoeffB A i :=
        funext fun y ↦ chartCoeffBHolder_apply A hα1.le i y
      rw [← hfn]
      exact h1.mono (le_max_right LA LB)
    · intro y
      rw [← chartCoeffBHolder_apply A hα1.le i y]
      exact (chartCoeffBHolder A hα1.le i).norm_apply_le y
    · refine ⟨‖(u.chart i).iteratedFDeriv 2‖, ?_⟩
      rintro _ ⟨y, rfl⟩
      change ‖iteratedFDeriv ℝ ((2 : Fin 3) : ℕ) (u.chart i : _ → ℝ) y‖ ≤ _
      rw [(u.chart i).iteratedFDeriv_eq 2 y]
      exact (u.chart i).iteratedFDeriv 2 |>.norm_coe_le_norm y
    · have hfn : (fun y ↦ ∑ k, ∑ l, chartCoeffA A i y k l *
          fderiv ℝ (fderiv ℝ (u.chart i : _ → ℝ)) y
            (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) +
          fderiv ℝ (u.chart i : _ → ℝ) y (chartCoeffB A i y)) =
          fun y ↦ chartLaplaceOpCLM A hα1.le i (u.chart i) y :=
        funext fun y ↦ (chartLaplaceOpCLM_apply A hα1.le i (u.chart i) y).symm
      rw [hfn]
      exact hK
  choose CS hCS using hS_ex
  have hC_pair_ex : ∀ i j, ∃ Cij : ℝ≥0, ∀ (u : ManifoldCkHolder 2 A α) (N₀ N₁ H₀ H₁ : ℝ≥0),
      (∀ y, ‖u.chart j y‖ ≤ N₀) → (∀ y, ‖fderiv ℝ (u.chart j : _ → ℝ) y‖ ≤ N₁) →
      HolderWith H₀ α (u.chart j : _ → ℝ) →
      HolderWith H₁ α (fderiv ℝ (u.chart j : _ → ℝ)) →
      HolderWith (Cij * (N₀ + N₁ + H₀ + H₁)) α (pairCommutator A i j u) :=
    fun i j ↦ exists_pair_commutator_holder_bound A hα1.le i j
  choose Cpair hCpair using hC_pair_ex
  let CSmax : ℝ≥0 := Finset.univ.sup CS
  let Ccomm : ℝ≥0 := ∑ i : Fin A.count, ∑ j : Fin A.count, Cpair i j
  let β : ℝ := 10 * (A.count : ℝ) * (CSmax : ℝ) * (Ccomm : ℝ)
  obtain ⟨ε, hε, hε1, hε_small⟩ :=
    Real.exists_pos_le_one_mul_rpow_le β (NNReal.coe_pos.2 hα) (by norm_num : (0 : ℝ) < 1 / 2)
  set c' : ℝ := 34 / ε + 32 / ε ^ 2
  have hc' : 0 ≤ c' := by positivity
  set γ : ℝ := 1 + 3 * (Ccomm : ℝ) + 5 * (Ccomm : ℝ) * c'
  have hγ : 0 ≤ γ := by positivity
  set M_H : ℝ := 2 * (A.count : ℝ) * (CSmax : ℝ) * (1 + γ)
  have hMH : 0 ≤ M_H := by positivity
  set C_final : ℝ := 1 + 2 * (c' + 2 * M_H * ε ^ (α : ℝ)) + M_H
  refine ⟨C_final, by positivity, fun u {N} hN huN ↦ ?_⟩
  let Nnn : ℝ≥0 := ⟨N, hN⟩
  let Fnn : ℝ≥0 := ‖laplaceBeltramiCLM A hα1.le u‖₊
  let H_tot : ℝ := ∑ j : Fin A.count, (nnHolderNorm α (iteratedFDeriv ℝ 2 (u.chart j : _ → ℝ)) : ℝ)
  have hH_tot_nonneg : 0 ≤ H_tot := Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _
  have hu_chart_bd : ∀ j y, |u.chart j y| ≤ N := fun j y ↦ by
    rw [u.chart_apply_eq_loc j y, A.loc_eq_partitionChart_mul, abs_mul,
      abs_of_nonneg (A.partitionChart_nonneg j y)]
    calc A.partitionChart j y * |u (chartInvMap (I := I) (A.center j) y)|
        ≤ 1 * N := mul_le_mul (A.partitionChart_le_one j y) (huN _) (abs_nonneg _) zero_le_one
      _ = N := one_mul N
  let P : ℝ := c' * N + 2 * H_tot * ε ^ (α : ℝ)
  have hP : 0 ≤ P := by positivity
  let Pnn : ℝ≥0 := ⟨P, hP⟩
  have hinterp : ∀ j : Fin A.count,
      (∀ y, ‖fderiv ℝ (u.chart j : _ → ℝ) y‖ ≤ P) ∧
      (∀ y, ‖iteratedFDeriv ℝ 2 (u.chart j : _ → ℝ) y‖ ≤ P) := by
    intro j
    have hHj := (u.chart j).memHolder_iteratedFDeriv.holderWith
    obtain ⟨h1, h2⟩ := hHj.norm_fderiv_le_and_norm_iteratedFDeriv_two_le (u.chart j).contDiff
      (fun y ↦ by rw [Real.norm_eq_abs]; exact hu_chart_bd j y) hε hε1
    have hHj_le : (nnHolderNorm α (iteratedFDeriv ℝ 2 (u.chart j : _ → ℝ)) : ℝ) ≤ H_tot :=
      Finset.single_le_sum (f := fun r ↦
        (nnHolderNorm α (iteratedFDeriv ℝ 2 (u.chart r : _ → ℝ)) : ℝ))
        (fun _ _ ↦ NNReal.coe_nonneg _) (Finset.mem_univ j)
    refine ⟨fun y ↦ (h1 y).trans ?_, fun y ↦ (h2 y).trans ?_⟩
    · dsimp [P]; gcongr
    · dsimp [P]; gcongr
  have hH₀ : ∀ j : Fin A.count, HolderWith (Pnn + 2 * Nnn) α (u.chart j : _ → ℝ) := fun j ↦
    holderWith_of_norm_le_of_norm_fderiv_le hα1.le
      ((u.chart j).contDiff.differentiable (by norm_num))
      (fun y ↦ by rw [Real.norm_eq_abs]; exact hu_chart_bd j y) (hinterp j).1
  have hH₁ : ∀ j : Fin A.count, HolderWith (Pnn + 2 * Pnn) α (fderiv ℝ (u.chart j : _ → ℝ)) :=
    fun j ↦
      holderWith_of_norm_le_of_norm_fderiv_le hα1.le
        ((u.chart j).contDiff_fderiv.differentiable (by norm_num))
        (hinterp j).1 fun y ↦ by
          rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
          exact (hinterp j).2 y
  have hH_each : ∀ i : Fin A.count,
      (nnHolderNorm α (iteratedFDeriv ℝ 2 (u.chart i : _ → ℝ)) : ℝ) ≤
        (CSmax : ℝ) * ((Fnn : ℝ) + (Ccomm : ℝ) * (3 * N + 5 * P) + N) := by
    intro i
    have hF_i : HolderWith Fnn α ((laplaceBeltramiCLM A hα1.le u).chart i : _ → ℝ) := by
      have h1 := ((laplaceBeltramiCLM A hα1.le u).chart i).memHolder_iteratedFDeriv.holderWith
      have hle : nnHolderNorm α
          (iteratedFDeriv ℝ 0 ((laplaceBeltramiCLM A hα1.le u).chart i : _ → ℝ)) ≤ Fnn := by
        have hle' := ((laplaceBeltramiCLM A hα1.le u).chart i).nnHolderNorm_iteratedFDeriv_le.trans
          ((laplaceBeltramiCLM A hα1.le u).norm_chart_le i)
        exact_mod_cast hle'
      have h2 := h1.mono hle
      have hiso := (continuousMultilinearCurryFin0 ℝ
        (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ℝ).isometry
      have hcomp := hiso.lipschitzWith.holderWith.comp h2
      rw [one_mul, one_mul, NNReal.coe_one, NNReal.rpow_one] at hcomp
      have hfn : ⇑(continuousMultilinearCurryFin0 ℝ
          (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ℝ) ∘
          iteratedFDeriv ℝ 0 ((laplaceBeltramiCLM A hα1.le u).chart i : _ → ℝ) =
          ((laplaceBeltramiCLM A hα1.le u).chart i : _ → ℝ) := funext fun y ↦ by
        simp
      rwa [hfn] at hcomp
    have hcomm_i : HolderWith
        ((∑ j : Fin A.count, Cpair i j) * (Nnn + Pnn + (Pnn + 2 * Nnn) + (Pnn + 2 * Pnn))) α
        (fun y ↦ ∑ j : Fin A.count, pairCommutator A i j u y) := by
      have hsum := HolderWith.sum (s := Finset.univ) fun j _ ↦
        hCpair i j u Nnn Pnn (Pnn + 2 * Nnn) (Pnn + 2 * Pnn)
          (fun y ↦ by rw [Real.norm_eq_abs]; exact hu_chart_bd j y)
          (hinterp j).1 (hH₀ j) (hH₁ j)
      simpa only [Finset.sum_mul] using hsum
    have hL_holder : HolderWith
        (Fnn + Ccomm * (Nnn + Pnn + (Pnn + 2 * Nnn) + (Pnn + 2 * Pnn))) α
        (fun y ↦ chartLaplaceOpCLM A hα1.le i (u.chart i) y) := by
      have hle_c : ∑ j : Fin A.count, Cpair i j ≤ Ccomm :=
        Finset.single_le_sum (f := fun r ↦ ∑ j : Fin A.count, Cpair r j)
          (fun _ _ ↦ zero_le) (Finset.mem_univ i)
      have hadd := hF_i.add (hcomm_i.mono (mul_le_mul_of_nonneg_right hle_c zero_le))
      have hfn : ((laplaceBeltramiCLM A hα1.le u).chart i +
          fun y ↦ ∑ j : Fin A.count, pairCommutator A i j u y) =
          fun y ↦ chartLaplaceOpCLM A hα1.le i (u.chart i) y :=
        funext fun y ↦ (chartLaplaceOpCLM_eq_chart_laplace_add_comm A hα1.le u i y).symm
      rwa [hfn] at hadd
    have hCS_i := (hCS i u Nnn _ (hu_chart_bd i) hL_holder).1.nnholderNorm_le
    have hCS_le : (CS i : ℝ) ≤ CSmax :=
      NNReal.coe_le_coe.2 (Finset.le_sup (f := CS) (Finset.mem_univ i))
    have h1 : (nnHolderNorm α (iteratedFDeriv ℝ 2 (u.chart i : _ → ℝ)) : ℝ) ≤
        (CS i : ℝ) * ((Fnn : ℝ) + (Ccomm : ℝ) * (3 * N + 5 * P) + N) := by
      have h' : (nnHolderNorm α (iteratedFDeriv ℝ 2 (u.chart i : _ → ℝ)) : ℝ) ≤
          (CS i : ℝ) * ((Fnn + Ccomm * (Nnn + Pnn + (Pnn + 2 * Nnn) + (Pnn + 2 * Pnn)) +
            Nnn : ℝ≥0) : ℝ) := by exact_mod_cast hCS_i
      refine h'.trans (le_of_eq ?_)
      push_cast
      change (CS i : ℝ) * (Fnn + Ccomm * (N + P + (P + 2 * N) + (P + 2 * P)) + N) = _
      ring
    exact h1.trans (mul_le_mul_of_nonneg_right hCS_le (by positivity))
  have hH_sum : H_tot ≤ (A.count : ℝ) * (CSmax : ℝ) * (1 + γ) * (Fnn + N) +
      β * ε ^ (α : ℝ) * H_tot := by
    have h1 : H_tot ≤ ∑ _i : Fin A.count,
        (CSmax : ℝ) * ((Fnn : ℝ) + (Ccomm : ℝ) * (3 * N + 5 * P) + N) :=
      Finset.sum_le_sum fun i _ ↦ hH_each i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have hdiff : (A.count : ℝ) * (CSmax : ℝ) * (1 + γ) * (Fnn + N) + β * ε ^ (α : ℝ) * H_tot -
        (A.count : ℝ) * ((CSmax : ℝ) * ((Fnn : ℝ) + (Ccomm : ℝ) * (3 * N + 5 * P) + N)) =
        (A.count : ℝ) * (CSmax : ℝ) * (γ * Fnn + N) := by
      dsimp only [β, γ, P]
      ring
    have hnonneg : 0 ≤ (A.count : ℝ) * (CSmax : ℝ) * (γ * Fnn + N) := by positivity
    linarith
  have hH_bound : H_tot ≤ M_H * (Fnn + N) := by
    have hhalf : β * ε ^ (α : ℝ) * H_tot ≤ (1 / 2 : ℝ) * H_tot :=
      mul_le_mul_of_nonneg_right hε_small hH_tot_nonneg
    dsimp only [M_H]
    linarith
  have hP_bound : P ≤ (c' + 2 * M_H * ε ^ (α : ℝ)) * (Fnn + N) := by
    dsimp only [P]
    have h1 : 2 * H_tot * ε ^ (α : ℝ) ≤ 2 * (M_H * (Fnn + N)) * ε ^ (α : ℝ) := by
      gcongr
    have h2 : c' * N ≤ c' * (Fnn + N) := by nlinarith [NNReal.coe_nonneg Fnn]
    linarith
  refine ManifoldCkHolder.norm_le (by positivity) fun i ↦ ?_
  rw [CkHolderSpace.norm_eq, Fin.sum_univ_three]
  have h0 : ‖(u.chart i).iteratedFDeriv 0‖ ≤ N := by
    refine (BoundedContinuousFunction.norm_le hN).2 fun y ↦ ?_
    rw [← (u.chart i).iteratedFDeriv_eq 0 y, show ((0 : Fin 3) : ℕ) = 0 from rfl,
      norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    exact hu_chart_bd i y
  have h1 : ‖(u.chart i).iteratedFDeriv 1‖ ≤ P := by
    refine (BoundedContinuousFunction.norm_le hP).2 fun y ↦ ?_
    rw [← (u.chart i).iteratedFDeriv_eq 1 y, show ((1 : Fin 3) : ℕ) = 1 from rfl,
      norm_iteratedFDeriv_one]
    exact (hinterp i).1 y
  have h2 : ‖(u.chart i).iteratedFDeriv 2‖ ≤ P := by
    refine (BoundedContinuousFunction.norm_le hP).2 fun y ↦ ?_
    rw [← (u.chart i).iteratedFDeriv_eq 2 y, show ((2 : Fin 3) : ℕ) = 2 from rfl]
    exact (hinterp i).2 y
  have hH_i : (nnHolderNorm α (iteratedFDeriv ℝ 2 (u.chart i : _ → ℝ)) : ℝ) ≤ H_tot :=
    Finset.single_le_sum (f := fun r ↦
      (nnHolderNorm α (iteratedFDeriv ℝ 2 (u.chart r : _ → ℝ)) : ℝ))
      (fun _ _ ↦ NNReal.coe_nonneg _) (Finset.mem_univ i)
  have hF_eq : (Fnn : ℝ) = ‖laplaceBeltramiCLM A hα1.le u‖ := rfl
  rw [← hF_eq]
  dsimp only [C_final]
  nlinarith [NNReal.coe_nonneg Fnn]

end GlobalSchauder

/-! ### Part 2: Zero-Mean Schauder Estimate, Surjectivity, and Banach Isomorphism -/

section Isomorphism

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private lemma tendsto_laplaceBeltrami_of_tendsto_charts {A : ManifoldAtlas I M} {α : ℝ≥0}
    (hα1 : α ≤ 1) {u : ℕ → ManifoldCkHolder 2 A α} {w : ManifoldCkHolder 2 A α}
    (hconv : ∀ i (m : Fin 3),
      Tendsto (fun n ↦ (u n).chart i |>.iteratedFDeriv m) atTop (𝓝 ((w.chart i).iteratedFDeriv m)))
    (x : M) :
    Tendsto (fun n ↦ laplaceBeltrami I (u n : M → ℝ) x) atTop
      (𝓝 (laplaceBeltrami I (w : M → ℝ) x)) := by
  simp_rw [laplaceBeltrami_eq_sum_pushforward_chartLaplaceOp A hα1]
  refine tendsto_finsetSum _ fun j _ ↦ ?_
  by_cases hx : x ∈ A.chartOpen3 j
  · simp_rw [A.pushforward_of_mem j _ hx, chartLaplaceOpCLM_apply]
    let y := A.chartCoord j x
    refine (tendsto_finsetSum _ fun k _ ↦ tendsto_finsetSum _ fun l _ ↦ ?_).add ?_
    · refine tendsto_const_nhds.mul ?_
      have h2 := ((BoundedContinuousFunction.evalCLM ℝ y).continuous.tendsto _).comp (hconv j 2)
      have hev2 := ((ContinuousMultilinearMap.apply ℝ
        (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ℝ
        ![EuclideanSpace.single k (1 : ℝ), EuclideanSpace.single l (1 : ℝ)]).continuous.tendsto
          _).comp h2
      refine (hev2.congr' (Eventually.of_forall fun n ↦ ?_)).trans ?_
      · change ((u n).chart j).iteratedFDeriv 2 y ![_, _] = _
        rw [← ((u n).chart j).iteratedFDeriv_eq 2 y]
        change (iteratedFDeriv ℝ 2 (⇑((u n).chart j)) y) ![_, _] = _
        rw [iteratedFDeriv_two_apply]
        rfl
      · have hval : (w.chart j).iteratedFDeriv 2 y
            ![EuclideanSpace.single k 1, EuclideanSpace.single l 1] =
            fderiv ℝ (fderiv ℝ (w.chart j : _ → ℝ)) y
              (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) := by
          rw [← (w.chart j).iteratedFDeriv_eq 2 y]
          change (iteratedFDeriv ℝ 2 (⇑(w.chart j)) y) ![_, _] = _
          rw [iteratedFDeriv_two_apply]
          rfl
        have hval' : ContinuousMultilinearMap.apply ℝ
            (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ℝ
            ![EuclideanSpace.single k (1 : ℝ), EuclideanSpace.single l (1 : ℝ)]
            (BoundedContinuousFunction.evalCLM ℝ y ((w.chart j).iteratedFDeriv 2)) =
            fderiv ℝ (fderiv ℝ (w.chart j : _ → ℝ)) y
              (EuclideanSpace.single k (1 : ℝ)) (EuclideanSpace.single l (1 : ℝ)) := hval
        exact le_of_eq (congrArg 𝓝 hval')
    · have h1 := ((BoundedContinuousFunction.evalCLM ℝ y).continuous.tendsto _).comp (hconv j 1)
      have hev1 := ((ContinuousMultilinearMap.apply ℝ
        (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ℝ
        ![chartCoeffB A j y]).continuous.tendsto _).comp h1
      refine (hev1.congr' (Eventually.of_forall fun n ↦ ?_)).trans ?_
      · change ((u n).chart j).iteratedFDeriv 1 y ![_] = _
        rw [← ((u n).chart j).iteratedFDeriv_eq 1 y]
        change (iteratedFDeriv ℝ 1 (⇑((u n).chart j)) y) ![_] = _
        rw [iteratedFDeriv_one_apply]
        rfl
      · have hval : (w.chart j).iteratedFDeriv 1 y ![chartCoeffB A j y] =
            fderiv ℝ (w.chart j : _ → ℝ) y (chartCoeffB A j y) := by
          rw [← (w.chart j).iteratedFDeriv_eq 1 y]
          change (iteratedFDeriv ℝ 1 (⇑(w.chart j)) y) ![_] = _
          rw [iteratedFDeriv_one_apply]
          rfl
        have hval' : ContinuousMultilinearMap.apply ℝ
            (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ℝ
            ![chartCoeffB A j y]
            (BoundedContinuousFunction.evalCLM ℝ y ((w.chart j).iteratedFDeriv 1)) =
            fderiv ℝ (w.chart j : _ → ℝ) y (chartCoeffB A j y) := hval
        exact le_of_eq (congrArg 𝓝 hval')
  · simp_rw [A.pushforward_of_notMem j _ hx]
    exact tendsto_const_nhds

omit [I.Boundaryless] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma tendsto_avg_of_tendstoUniformly {f : ℕ → M → ℝ} {g : M → ℝ}
    (hf : ∀ n, Continuous (f n)) (hg : Continuous g) (hunif : TendstoUniformly f g atTop) :
    Tendsto (fun n ↦ ((riemannianVolume I M).real univ)⁻¹ * ∫ x, f n x ∂riemannianVolume I M)
      atTop (𝓝 (((riemannianVolume I M).real univ)⁻¹ * ∫ x, g x ∂riemannianVolume I M)) := by
  have hVpos : 0 < (riemannianVolume I M).real univ := riemannianVolume_real_univ_pos (I := I)
  refine tendsto_const_nhds.mul ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hδ := (Metric.tendstoUniformly_iff.1 hunif)
    (ε / (2 * (riemannianVolume I M).real univ)) (by positivity)
  filter_upwards [hδ] with n hn
  rw [Real.dist_eq, ← integral_sub
    ((hf n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have hle := norm_integral_le_of_norm_le_const (μ := riemannianVolume I M)
    (f := fun x ↦ f n x - g x) (C := ε / (2 * (riemannianVolume I M).real univ))
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, ← Real.dist_eq, dist_comm]
      exact (hn x).le)
  rw [Real.norm_eq_abs] at hle
  calc |∫ x, (f n x - g x) ∂riemannianVolume I M|
      ≤ ε / (2 * (riemannianVolume I M).real univ) * (riemannianVolume I M).real univ := hle
    _ = ε / 2 := by field_simp [hVpos.ne']
    _ < ε := half_lt_self hε

/-- **Zero-mean Schauder estimate**: on a compact connected Riemannian manifold, there exists
`C ≥ 0` such that every zero-mean `u : ManifoldCkHolder 2 A α` satisfies
`‖u‖_{2,α} ≤ C * ‖Δ_g u‖_{0,α}`. -/
public theorem zero_mean_schauder_estimate (A : ManifoldAtlas I M) {α : ℝ≥0}
    (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ManifoldCkHolder 2 A α, avgCLM 2 A α u = 0 →
      ‖u‖ ≤ C * ‖laplaceBeltramiCLM A hα1.le u‖ := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
  by_contra hno
  push Not at hno
  have hex : ∀ n : ℕ, ∃ u : ManifoldCkHolder 2 A α,
      avgCLM 2 A α u = 0 ∧ (n + 1 : ℝ) * ‖laplaceBeltramiCLM A hα1.le u‖ < ‖u‖ :=
    fun n ↦ hno (n + 1 : ℝ) (by positivity)
  choose u hu_avg hu_lt using hex
  have hu_pos : ∀ n, 0 < ‖u n‖ := fun n ↦
    lt_of_le_of_lt (mul_nonneg (by positivity) (norm_nonneg _)) (hu_lt n)
  let v : ℕ → ManifoldCkHolder 2 A α := fun n ↦ (‖u n‖)⁻¹ • u n
  have hv_norm : ∀ n, ‖v n‖ = 1 := fun n ↦ by
    dsimp only [v]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hu_pos n), inv_mul_cancel₀ (hu_pos n).ne']
  have hv_avg : ∀ n, avgCLM 2 A α (v n) = 0 := fun n ↦ by
    dsimp only [v]
    rw [map_smul, hu_avg n, smul_zero]
  have hv_lap : ∀ n, ‖laplaceBeltramiCLM A hα1.le (v n)‖ < 1 / (n + 1 : ℝ) := fun n ↦ by
    dsimp only [v]
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hu_pos n),
      inv_mul_lt_iff₀ (hu_pos n), one_div, ← div_eq_mul_inv,
      lt_div_iff₀ (by positivity : (0 : ℝ) < n + 1), mul_comm]
    exact hu_lt n
  obtain ⟨w, φ, hφ, _, hconv, hunif⟩ :=
    ManifoldCkHolder.exists_subseq_tendsto_Ck hα hα1.le (fun n ↦ (hv_norm n).le)
  have hw_avg : avgCLM 2 A α w = 0 := by
    have ht := tendsto_avg_of_tendstoUniformly (I := I) (fun n ↦ (v (φ n)).continuous)
      w.continuous hunif
    have h0 : (fun n ↦ ((riemannianVolume I M).real univ)⁻¹ *
        ∫ x, v (φ n) x ∂riemannianVolume I M) = fun _ ↦ 0 :=
      funext fun n ↦ by rw [← avgCLM_apply 2 A α]; exact hv_avg (φ n)
    rw [h0] at ht
    rw [avgCLM_apply]
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have hw_lap : ∀ x : M, laplaceBeltrami I (w : M → ℝ) x = 0 := fun x ↦ by
    have h1 := tendsto_laplaceBeltrami_of_tendsto_charts hα1.le hconv x
    have h2 : Tendsto (fun n ↦ laplaceBeltrami I (v (φ n) : M → ℝ) x) atTop (𝓝 0) := by
      refine squeeze_zero_norm
        (a := fun n ↦ (A.count : ℝ) * (1 / ((φ n : ℝ) + 1))) (fun n ↦ ?_) ?_
      · rw [Real.norm_eq_abs, ← laplaceBeltramiCLM_apply A hα1.le]
        exact ((laplaceBeltramiCLM A hα1.le (v (φ n))).norm_apply_le x).trans
          (mul_le_mul_of_nonneg_left (hv_lap (φ n)).le (Nat.cast_nonneg _))
      · have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
        simpa using hinv.const_mul (A.count : ℝ)
    exact tendsto_nhds_unique h1 h2
  have hw_zero : ∀ x : M, w x = 0 := by
    intro x
    have hconst : ∀ y : M, w y = w x := fun y ↦
      apply_eq_of_laplaceBeltrami_eq_zero w.contMDiff hw_lap y x
    have hVpos : 0 < (riemannianVolume I M).real univ := riemannianVolume_real_univ_pos (I := I)
    rw [avgCLM_apply] at hw_avg
    simp only [hconst, integral_const, smul_eq_mul] at hw_avg
    rwa [inv_mul_cancel_left₀ hVpos.ne'] at hw_avg
  obtain ⟨C₀, hC₀, hSch⟩ := global_schauder_estimate A hα hα1
  let ε : ℝ := 1 / (4 * (C₀ + 1))
  have hε : 0 < ε := by positivity
  have hev_u := (Metric.tendstoUniformly_iff.1 hunif) ε hε
  have hev_l : ∀ᶠ n in atTop, ‖laplaceBeltramiCLM A hα1.le (v (φ n))‖ < ε := by
    have ht : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
    filter_upwards [(Metric.tendsto_nhds.1 ht) ε hε] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hn
    exact (hv_lap (φ n)).trans hn
  obtain ⟨n, hn_u, hn_l⟩ := (hev_u.and hev_l).exists
  have hbd : ∀ x, |v (φ n) x| ≤ ε := fun x ↦ by
    have h1 := hn_u x
    rw [hw_zero x, Real.dist_eq, zero_sub, abs_neg] at h1
    exact h1.le
  have hcontra := hSch (v (φ n)) hε.le hbd
  rw [hv_norm (φ n)] at hcontra
  have hlt : C₀ * (‖laplaceBeltramiCLM A hα1.le (v (φ n))‖ + ε) < 1 := by
    calc C₀ * (‖laplaceBeltramiCLM A hα1.le (v (φ n))‖ + ε)
        ≤ C₀ * (ε + ε) := mul_le_mul_of_nonneg_left (by linarith) hC₀
      _ = C₀ / (2 * (C₀ + 1)) := by dsimp [ε]; field_simp; ring
      _ < 1 := by
          rw [div_lt_one (by positivity : (0 : ℝ) < 2 * (C₀ + 1))]
          linarith
  linarith

/-- **Hölder Poisson solvability**: every zero-mean `f : ManifoldCkHolder 0 A α` (`0 < α < 1`) is
in the range of `laplaceBeltramiCLM A hα1.le`, with a zero-mean solution
`u : ManifoldCkHolder 2 A α`. -/
public theorem laplaceBeltrami_surjective_of_avg_eq_zero (A : ManifoldAtlas I M) {α : ℝ≥0}
    (hα : 0 < α) (hα1 : α < 1) {f : ManifoldCkHolder 0 A α} (hf : avgCLM 0 A α f = 0) :
    ∃ u : ManifoldCkHolder 2 A α, avgCLM 2 A α u = 0 ∧ laplaceBeltramiCLM A hα1.le u = f := by
  have hVpos : 0 < (riemannianVolume I M).real univ := riemannianVolume_real_univ_pos (I := I)
  obtain ⟨φ, B, hB, hunif⟩ := ManifoldCkHolder.exists_smooth_approx hα hα1.le f
  let avgφ : ℕ → ℝ := fun n ↦ ((riemannianVolume I M).real univ)⁻¹ *
    ∫ x, φ n x ∂riemannianVolume I M
  have havgφ_tend : Tendsto avgφ atTop (𝓝 0) := by
    have ht := tendsto_avg_of_tendstoUniformly (I := I) (fun n ↦ (φ n).contMDiff.continuous)
      f.continuous hunif
    rwa [← avgCLM_apply 0 A α f, hf] at ht
  let ψ : ℕ → C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯ := fun n ↦
    ⟨fun x ↦ φ n x - avgφ n, (φ n).contMDiff.sub contMDiff_const⟩
  have hψ_int : ∀ n, ∫ x, ψ n x ∂riemannianVolume I M = 0 := fun n ↦ by
    change ∫ x, (φ n x - avgφ n) ∂riemannianVolume I M = 0
    rw [integral_sub
      ((φ n).contMDiff.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (continuous_const.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      integral_const, smul_eq_mul]
    dsimp only [avgφ]
    rw [mul_inv_cancel_left₀ hVpos.ne', sub_self]
  have hψ_unif : TendstoUniformly (fun n ↦ (ψ n : M → ℝ)) (f : M → ℝ) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have h1 := (Metric.tendstoUniformly_iff.1 hunif) (ε / 2) (half_pos hε)
    have h2 := (Metric.tendsto_nhds.1 havgφ_tend) (ε / 2) (half_pos hε)
    filter_upwards [h1, h2] with n hn1 hn2 x
    rw [Real.dist_eq] at hn2 ⊢
    rw [sub_zero] at hn2
    change |f x - (φ n x - avgφ n)| < ε
    have h1x := hn1 x
    rw [Real.dist_eq] at h1x
    calc |f x - (φ n x - avgφ n)| = |(f x - φ n x) + avgφ n| := by ring_nf
      _ ≤ |f x - φ n x| + |avgφ n| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1x hn2
      _ = ε := add_halves ε
  have havgφ_bd : ∃ K : ℝ, ∀ n, |avgφ n| ≤ K := by
    obtain ⟨K, hK⟩ := (isBounded_range_of_tendsto _ havgφ_tend).subset_closedBall 0
    exact ⟨K, fun n ↦ by simpa [Real.dist_eq] using hK ⟨n, rfl⟩⟩
  obtain ⟨K, hK⟩ := havgφ_bd
  have hψ_norm : ∀ n, ‖ManifoldCkHolder.ofSmooth (k := 0) A hα1.le (ψ n)‖ ≤
      B + ‖ManifoldCkHolder.constCLM 0 A α hα1.le‖ * K := fun n ↦ by
    have heq : ManifoldCkHolder.ofSmooth (k := 0) A hα1.le (ψ n) =
        ManifoldCkHolder.ofSmooth (k := 0) A hα1.le (φ n) -
          ManifoldCkHolder.constCLM 0 A α hα1.le (avgφ n) := by
      ext x
      rw [ManifoldCkHolder.sub_apply, ManifoldCkHolder.ofSmooth_apply,
        ManifoldCkHolder.ofSmooth_apply, ManifoldCkHolder.constCLM_apply]
      rfl
    rw [heq]
    calc ‖ManifoldCkHolder.ofSmooth (k := 0) A hα1.le (φ n) -
            ManifoldCkHolder.constCLM 0 A α hα1.le (avgφ n)‖
        ≤ ‖ManifoldCkHolder.ofSmooth (k := 0) A hα1.le (φ n)‖ +
          ‖ManifoldCkHolder.constCLM 0 A α hα1.le (avgφ n)‖ := norm_sub_le _ _
      _ ≤ B + ‖ManifoldCkHolder.constCLM 0 A α hα1.le‖ * |avgφ n| := by
          gcongr
          · exact hB n
          · simpa [Real.norm_eq_abs] using
              (ManifoldCkHolder.constCLM 0 A α hα1.le).le_opNorm (avgφ n)
      _ ≤ B + ‖ManifoldCkHolder.constCLM 0 A α hα1.le‖ * K := by gcongr; exact hK n
  have hsol : ∀ n, ∃ w : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯,
      (∫ x, w x ∂riemannianVolume I M = 0) ∧ ∀ x, laplaceBeltrami I w x = ψ n x := fun n ↦ by
    obtain ⟨w, hw, _⟩ := existsUnique_smooth_laplaceBeltrami_eq (I := I) (ψ n) (hψ_int n)
    exact ⟨w, hw⟩
  choose w hw_int hw_pde using hsol
  let u : ℕ → ManifoldCkHolder 2 A α := fun n ↦ ManifoldCkHolder.ofSmooth (k := 2) A hα1.le (w n)
  have hu_avg : ∀ n, avgCLM 2 A α (u n) = 0 := fun n ↦ by
    rw [avgCLM_apply]
    simp [u, hw_int n]
  have hu_lap : ∀ n, laplaceBeltramiCLM A hα1.le (u n) =
      ManifoldCkHolder.ofSmooth (k := 0) A hα1.le (ψ n) := fun n ↦ by
    ext x
    rw [laplaceBeltramiCLM_apply, ManifoldCkHolder.ofSmooth_apply]
    have hfun : (u n : M → ℝ) = (w n : M → ℝ) :=
      funext fun z ↦ ManifoldCkHolder.ofSmooth_apply _ _ _ z
    rw [hfun, hw_pde n x]
  obtain ⟨C, hC, hSch⟩ := zero_mean_schauder_estimate A hα hα1
  have hu_bd : ∀ n, ‖u n‖ ≤ C * (B + ‖ManifoldCkHolder.constCLM 0 A α hα1.le‖ * K) := fun n ↦
    (hSch (u n) (hu_avg n)).trans (by rw [hu_lap n]; exact mul_le_mul_of_nonneg_left (hψ_norm n) hC)
  obtain ⟨u₀, σ, hσ, _, hconv, hunif_u⟩ :=
    ManifoldCkHolder.exists_subseq_tendsto_Ck hα hα1.le hu_bd
  have hu₀_avg : avgCLM 2 A α u₀ = 0 := by
    have ht := tendsto_avg_of_tendstoUniformly (I := I) (fun n ↦ (u (σ n)).continuous)
      u₀.continuous hunif_u
    have h0 : (fun n ↦ ((riemannianVolume I M).real univ)⁻¹ *
        ∫ x, u (σ n) x ∂riemannianVolume I M) = fun _ ↦ 0 :=
      funext fun n ↦ by rw [← avgCLM_apply 2 A α]; exact hu_avg (σ n)
    rw [h0] at ht
    rw [avgCLM_apply]
    exact tendsto_nhds_unique ht tendsto_const_nhds
  refine ⟨u₀, hu₀_avg, ?_⟩
  ext x
  rw [laplaceBeltramiCLM_apply]
  have h1 := tendsto_laplaceBeltrami_of_tendsto_charts hα1.le hconv x
  have h2 : Tendsto (fun n ↦ laplaceBeltrami I (u (σ n) : M → ℝ) x) atTop (𝓝 (f x)) := by
    have hfun : (fun n ↦ laplaceBeltrami I (u (σ n) : M → ℝ) x) = fun n ↦ ψ (σ n) x := by
      funext n
      rw [← laplaceBeltramiCLM_apply A hα1.le, hu_lap (σ n), ManifoldCkHolder.ofSmooth_apply]
    rw [hfun]
    exact (hψ_unif.tendsto_at x).comp hσ.tendsto_atTop
  exact tendsto_nhds_unique h1 h2

omit [ConnectedSpace M] in
private lemma avgCLM_laplaceBeltramiCLM (A : ManifoldAtlas I M) {α : ℝ≥0} (hα1 : α ≤ 1)
    (u : ManifoldCkHolder 2 A α) :
    avgCLM 0 A α (laplaceBeltramiCLM A hα1 u) = 0 := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
  rw [avgCLM_apply]
  have hfun : (laplaceBeltramiCLM A hα1 u : M → ℝ) = laplaceBeltrami I (u : M → ℝ) :=
    funext fun x ↦ laplaceBeltramiCLM_apply A hα1 u x
  rw [hfun, integral_laplaceBeltrami_eq_zero u.contMDiff (HasCompactSupport.of_compactSpace _),
    mul_zero]

private lemma eq_zero_of_avg_eq_zero_of_laplace_eq_zero (A : ManifoldAtlas I M) {α : ℝ≥0}
    {u : ManifoldCkHolder 2 A α} (hu_avg : avgCLM 2 A α u = 0)
    (hu_lap : ∀ x, laplaceBeltrami I (u : M → ℝ) x = 0) : u = 0 := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
  have hVpos : 0 < (riemannianVolume I M).real univ := riemannianVolume_real_univ_pos (I := I)
  ext x
  rw [ManifoldCkHolder.zero_apply]
  have hconst : ∀ y, u y = u x := fun y ↦
    apply_eq_of_laplaceBeltrami_eq_zero u.contMDiff hu_lap y x
  rw [avgCLM_apply] at hu_avg
  simp only [hconst, integral_const, smul_eq_mul] at hu_avg
  rwa [inv_mul_cancel_left₀ hVpos.ne'] at hu_avg

private def laplaceBeltramiZeroMeanCLM (A : ManifoldAtlas I M) {α : ℝ≥0} (hα1 : α ≤ 1) :
    (avgCLM 2 A α).ker →L[ℝ] (avgCLM 0 A α).ker :=
  ((laplaceBeltramiCLM A hα1).comp (avgCLM 2 A α).ker.subtypeL).codRestrict
    (avgCLM 0 A α).ker fun u ↦ by
      rw [LinearMap.mem_ker]
      exact avgCLM_laplaceBeltramiCLM A hα1 u.val

/-- **Zero-mean Laplace–Beltrami isomorphism**: on a compact connected Riemannian manifold without
boundary, `Δ_g` restricts to a continuous linear equivalence
`(avgCLM 2 A α).ker ≃L[ℝ] (avgCLM 0 A α).ker` between zero-mean Hölder spaces for
`0 < α < 1`. -/
public def laplaceBeltramiZeroMeanCLE (A : ManifoldAtlas I M) {α : ℝ≥0}
    (hα : 0 < α) (hα1 : α < 1) :
    (avgCLM 2 A α).ker ≃L[ℝ] (avgCLM 0 A α).ker := by
  let _ : CompleteSpace (avgCLM 2 A α).ker := (avgCLM 2 A α).isClosed_ker.completeSpace_coe
  let _ : CompleteSpace (avgCLM 0 A α).ker := (avgCLM 0 A α).isClosed_ker.completeSpace_coe
  refine ContinuousLinearEquiv.ofBijective (laplaceBeltramiZeroMeanCLM A hα1.le) ?_ ?_
  · rw [LinearMap.ker_eq_bot]
    intro u₁ u₂ heq
    have hlap : ∀ x, laplaceBeltrami I ((u₁.val - u₂.val : ManifoldCkHolder 2 A α) : M → ℝ) x = 0 :=
      fun x ↦ by
        have h := congrArg (fun g : (avgCLM 0 A α).ker ↦ g.val x) heq
        change laplaceBeltramiCLM A hα1.le u₁.val x = laplaceBeltramiCLM A hα1.le u₂.val x at h
        rw [← sub_eq_zero] at h
        have hsub : laplaceBeltramiCLM A hα1.le (u₁.val - u₂.val) x = 0 := by
          simpa only [map_sub, ManifoldCkHolder.sub_apply] using h
        rwa [laplaceBeltramiCLM_apply] at hsub
    have havg : avgCLM 2 A α (u₁.val - u₂.val) = 0 := by
      have hu₁ : avgCLM 2 A α u₁.val = 0 := LinearMap.mem_ker.1 u₁.property
      have hu₂ : avgCLM 2 A α u₂.val = 0 := LinearMap.mem_ker.1 u₂.property
      rw [map_sub, hu₁, hu₂, sub_self]
    exact Subtype.ext (sub_eq_zero.1 (eq_zero_of_avg_eq_zero_of_laplace_eq_zero A havg hlap))
  · rw [LinearMap.range_eq_top]
    rintro ⟨f, hf⟩
    have hf₀ : avgCLM 0 A α f = 0 := LinearMap.mem_ker.1 hf
    obtain ⟨u, hu_avg, hu_lap⟩ :=
      laplaceBeltrami_surjective_of_avg_eq_zero A hα hα1 hf₀
    exact ⟨⟨u, LinearMap.mem_ker.2 hu_avg⟩, Subtype.ext hu_lap⟩

@[simp]
public theorem coe_laplaceBeltramiZeroMeanCLE (A : ManifoldAtlas I M) {α : ℝ≥0}
    (hα : 0 < α) (hα1 : α < 1) (u : (avgCLM 2 A α).ker) :
    (laplaceBeltramiZeroMeanCLE A hα hα1 u : ManifoldCkHolder 0 A α) =
      laplaceBeltramiCLM A hα1.le u.val := by
  rw [laplaceBeltramiZeroMeanCLE, ContinuousLinearEquiv.coeFn_ofBijective]
  rfl

/-- **Banach isomorphism for `c₁ Δ_g + c₂ avg_g`**: on a compact connected Riemannian manifold
without boundary, for any nonzero real scalars `c₁, c₂`, the operator `u ↦ c₁ Δ_g u + c₂ avg_g(u)`
is a continuous linear equivalence `ManifoldCkHolder 2 A α ≃L[ℝ] ManifoldCkHolder 0 A α`
for `0 < α < 1`. -/
public def laplaceAddAvgCLE (A : ManifoldAtlas I M) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (c₁ c₂ : ℝ) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    ManifoldCkHolder 2 A α ≃L[ℝ] ManifoldCkHolder 0 A α := by
  let L : ManifoldCkHolder 2 A α →L[ℝ] ManifoldCkHolder 0 A α :=
    c₁ • laplaceBeltramiCLM A hα1.le +
      c₂ • (ManifoldCkHolder.constCLM 0 A α hα1.le).comp (avgCLM 2 A α)
  refine ContinuousLinearEquiv.ofBijective L ?_ ?_
  · rw [LinearMap.ker_eq_bot]
    intro u₁ u₂ heq
    have hsub : L (u₁ - u₂) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.2 heq
    set u := u₁ - u₂
    have hu_pt : ∀ x, c₁ * laplaceBeltrami I (u : M → ℝ) x + c₂ * avgCLM 2 A α u = 0 := fun x ↦ by
      have h := congrArg (fun g : ManifoldCkHolder 0 A α ↦ g x) hsub
      simpa only [L, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
        ContinuousLinearMap.comp_apply, ManifoldCkHolder.add_apply, ManifoldCkHolder.smul_apply,
        laplaceBeltramiCLM_apply, ManifoldCkHolder.constCLM_apply, ManifoldCkHolder.zero_apply,
        smul_eq_mul] using h
    have hVpos : 0 < (riemannianVolume I M).real univ := riemannianVolume_real_univ_pos (I := I)
    have havg0 : avgCLM 2 A α u = 0 := by
      have hint_eq := congrArg (fun g : M → ℝ ↦ ∫ x, g x ∂riemannianVolume I M) (funext hu_pt)
      have hlap_cont : Continuous (laplaceBeltrami I (u : M → ℝ)) := by
        have hfun : laplaceBeltrami I (u : M → ℝ) = (laplaceBeltramiCLM A hα1.le u : M → ℝ) :=
          funext fun x ↦ (laplaceBeltramiCLM_apply A hα1.le u x).symm
        rw [hfun]
        exact (laplaceBeltramiCLM A hα1.le u).continuous
      have hint_lap : Integrable (fun x ↦ c₁ * laplaceBeltrami I (u : M → ℝ) x)
          (riemannianVolume I M) :=
        (continuous_const.mul hlap_cont).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hint_const : Integrable (fun _ : M ↦ c₂ * avgCLM 2 A α u) (riemannianVolume I M) :=
        continuous_const.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint_add : ∫ x, (c₁ * laplaceBeltrami I (u : M → ℝ) x + c₂ * avgCLM 2 A α u)
          ∂riemannianVolume I M =
          c₁ * ∫ x, laplaceBeltrami I (u : M → ℝ) x ∂riemannianVolume I M +
            ∫ _ : M, c₂ * avgCLM 2 A α u ∂riemannianVolume I M := by
        rw [integral_add hint_lap hint_const, integral_const_mul]
      let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
      let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
      rw [hint_add,
        integral_laplaceBeltrami_eq_zero u.contMDiff (HasCompactSupport.of_compactSpace _),
        mul_zero, zero_add, integral_const, smul_eq_mul, integral_zero] at hint_eq
      exact (mul_eq_zero.1 ((mul_eq_zero.1 hint_eq).resolve_left hVpos.ne')).resolve_left hc₂
    have hΔ0 : ∀ x, laplaceBeltrami I (u : M → ℝ) x = 0 := fun x ↦ by
      have h := hu_pt x
      rw [havg0, mul_zero, add_zero] at h
      exact (mul_eq_zero.1 h).resolve_left hc₁
    exact sub_eq_zero.1 (eq_zero_of_avg_eq_zero_of_laplace_eq_zero A havg0 hΔ0)
  · rw [LinearMap.range_eq_top]
    intro f
    let c : ℝ := avgCLM 0 A α f
    let f₀ : ManifoldCkHolder 0 A α := f - ManifoldCkHolder.constCLM 0 A α hα1.le c
    have hf₀_avg : avgCLM 0 A α f₀ = 0 := by
      dsimp only [f₀, c]
      rw [map_sub, avgCLM_constCLM, sub_self]
    obtain ⟨v, hv_avg, hv_lap⟩ :=
      laplaceBeltrami_surjective_of_avg_eq_zero A hα hα1 (f := c₁⁻¹ • f₀)
        (by rw [map_smul, hf₀_avg, smul_zero])
    refine ⟨v + ManifoldCkHolder.constCLM 2 A α hα1.le (c₂⁻¹ * c), ?_⟩
    change L (v + ManifoldCkHolder.constCLM 2 A α hα1.le (c₂⁻¹ * c)) = f
    ext x
    simp only [L, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      ContinuousLinearMap.comp_apply, ManifoldCkHolder.add_apply, ManifoldCkHolder.smul_apply,
      laplaceBeltramiCLM_apply, ManifoldCkHolder.constCLM_apply]
    have hlap : laplaceBeltrami I ((v + ManifoldCkHolder.constCLM 2 A α hα1.le (c₂⁻¹ * c) :
        ManifoldCkHolder 2 A α) : M → ℝ) x = c₁⁻¹ * (f x - c) := by
      have hfun : ((v + ManifoldCkHolder.constCLM 2 A α hα1.le (c₂⁻¹ * c) :
          ManifoldCkHolder 2 A α) : M → ℝ) = (v : M → ℝ) + fun _ ↦ c₂⁻¹ * c :=
        funext fun z ↦ by simp
      let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
      let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
      rw [hfun, laplaceBeltrami_add I v.contMDiff contMDiff_const, laplaceBeltrami_const, add_zero,
        ← laplaceBeltramiCLM_apply A hα1.le v x, hv_lap]
      simp [f₀]
    have havg : avgCLM 2 A α (v + ManifoldCkHolder.constCLM 2 A α hα1.le (c₂⁻¹ * c)) =
        c₂⁻¹ * c := by
      rw [map_add, hv_avg, avgCLM_constCLM, zero_add]
    rw [hlap, havg]
    field_simp [hc₁, hc₂]
    ring

@[simp]
public theorem laplaceAddAvgCLE_apply (A : ManifoldAtlas I M) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (c₁ c₂ : ℝ) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (u : ManifoldCkHolder 2 A α) (x : M) :
    laplaceAddAvgCLE A hα hα1 c₁ c₂ hc₁ hc₂ u x =
      c₁ * laplaceBeltrami I (u : M → ℝ) x + c₂ * avgCLM 2 A α u := by
  simp [laplaceAddAvgCLE, ContinuousLinearEquiv.coeFn_ofBijective]

end Isomorphism

end PaperLib.Geometry.ComplexGeometricAnalysis

end
