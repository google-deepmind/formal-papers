/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.DeBrangesRovnyak.Basic
public import PaperLib.Analysis.DeBrangesRovnyak.SarasonPair
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

import PaperLib.Analysis.InnerProductSpace.OperatorReproducingKernel
import TauCeti.Analysis.Fredholm.Adjoint

/-!
# Sarason Pair Isometry, Non-Extreme Forward Shift, and Fredholm Index

Identifies Sarason's two-component pair space $\mathcal{G}_{a, b}$ isometrically with the
de Branges–Rovnyak space $\mathcal{H}(b)$ for every Pythagorean pair $(a, b)$ via the Kolmogorov
reproducing-kernel feature isomorphism (`InnerProductSpace.IsNormCompatible.featureEquiv`),
constructs the Cauchy–Szegő kernels $k_w$, symbol vector $b$, and bounded forward shift $S_b$ on
$\mathcal{H}(b)$ for non-extreme Schur symbols $b \in H^\infty_1$, proves the rank-one adjoint
perturbation formula $X_b^\dagger = S_b - b \otimes (S^* b)^*$, and establishes Fredholmness of
$S_b - \omega I$ with index $-1$ and range $(\mathbb{C} k_\omega^b)^\perp$ for $\omega \in B(0, 1)$.

## Main declarations

* `DeBrangesRovnyak.sarasonPairEquiv`, `DeBrangesRovnyak.sarasonPairEquiv_reproducingKernel`,
  `DeBrangesRovnyak.toHardy_comp_sarasonPairEquiv`,
  `DeBrangesRovnyak.sarasonPairEquiv_comp_sarasonBackwardShift`:
  linear isometric equivalence $\mathcal{G}_{a, b} \simeq_{\mathbb{C}} \mathcal{H}(b)$ matching
  reproducing kernels and intertwining $\pi_1$ with $\iota_b$ and $X$ with $X_b$.
* `DeBrangesRovnyak.DeBrangesRovnyakSpace.cauchyKernel`,
  `DeBrangesRovnyak.DeBrangesRovnyakSpace.toHardy_cauchyKernel`,
  `DeBrangesRovnyak.DeBrangesRovnyakSpace.norm_cauchyKernel_sq`,
  `DeBrangesRovnyak.DeBrangesRovnyakSpace.backwardShift_cauchyKernel`,
  `DeBrangesRovnyak.DeBrangesRovnyakSpace.ker_backwardShift_sub_conj_smul`,
  `DeBrangesRovnyak.DeBrangesRovnyakSpace.topologicalClosure_span_cauchyKernel`: Cauchy–Szegő
  kernels in non-extreme $\mathcal{H}(b)$, norm formula, $X_b$-eigenspaces, and totality.
* `DeBrangesRovnyak.DeBrangesRovnyakSpace.symbolVec`,
  `DeBrangesRovnyak.DeBrangesRovnyakSpace.toHardy_symbolVec`,
  `DeBrangesRovnyak.DeBrangesRovnyakSpace.sarasonPairEquiv_shiftedSymbolPair`,
  `DeBrangesRovnyak.DeBrangesRovnyakSpace.forwardShift`,
  `DeBrangesRovnyak.DeBrangesRovnyakSpace.toHardy_comp_forwardShift`,
  `DeBrangesRovnyak.DeBrangesRovnyakSpace.backwardShift_comp_forwardShift`,
  `DeBrangesRovnyak.DeBrangesRovnyakSpace.adjoint_backwardShift`,
  `DeBrangesRovnyak.DeBrangesRovnyakSpace.ker_adjoint_backwardShift_sub_smul_eq_bot`: symbol vector
  $b \in \mathcal{H}(b)$, bounded forward shift $S_b$, rank-one adjoint perturbation formula, and
  empty point spectrum of $X_b^\dagger$.
* `DeBrangesRovnyak.DeBrangesRovnyakSpace.ker_forwardShift_sub_smul_eq_bot`,
  `DeBrangesRovnyak.DeBrangesRovnyakSpace.range_forwardShift_sub_smul_eq_orthogonal`,
  `DeBrangesRovnyak.DeBrangesRovnyakSpace.ker_adjoint_forwardShift_sub_conj_smul`,
  `DeBrangesRovnyak.DeBrangesRovnyakSpace.isFredholm_forwardShift_sub_smul`,
  `DeBrangesRovnyak.DeBrangesRovnyakSpace.index_forwardShift_sub_smul`: Fredholmness of
  $S_b - \omega I$ on $B(0, 1)$ with index $-1$ and range $(\mathbb{C} k_\omega^b)^\perp$.

## References

* Emmanuel Fricain, Jaydeb Sarkar, *The Cowen-Douglas class and de Branges-Rovnyak spaces*,
  arXiv:2504.04068 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Complex ContinuousLinearMap Filter InnerProductSpace Metric Set Submodule Topology
open scoped ComplexConjugate ENNReal InnerProduct InnerProductSpace NNReal lp

namespace DeBrangesRovnyak

open TauCeti
open scoped DeBrangesRovnyak

/-! ### 1. Isometric equivalence between `SarasonPairSpace a b` and `DeBrangesRovnyakSpace b` -/

section SarasonEquiv

private def sarasonKernelEvalFamily {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hab : Complex.IsPythagoreanPair a b) :
    ball (0 : ℂ) 1 → SarasonPairSpace a b →L[ℂ] ℂ :=
  fun w ↦ innerSL ℂ (SarasonPairSpace.reproducingKernel hab w)

private def dbrKernelFeatureFamily (b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) :
    ball (0 : ℂ) 1 → ℂ →L[ℂ] DeBrangesRovnyakSpace b :=
  fun w ↦ toSpanSingleton ℂ (DeBrangesRovnyakSpace.reproducingKernel b w)

private lemma isNormCompatible_sarasonKernelEvalFamily
    {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)} (hab : Complex.IsPythagoreanPair a b) :
    IsNormCompatible (sarasonKernelEvalFamily hab) := by
  refine (isNormCompatible_iff _).mpr fun p hp ↦ ?_
  refine SarasonPairSpace.eq_of_fst_eq hab ?_
  change p.val.fst = 0
  rw [← HardySpace.eqOn_diskFunction_zero_iff]
  intro z hz
  have h0 := hp ⟨z, hz⟩
  simpa only [sarasonKernelEvalFamily, innerSL_apply_apply,
    SarasonPairSpace.inner_reproducingKernel, SarasonPairSpace.fstCLM_apply,
    Pi.zero_apply] using h0

private lemma isDenseFeatureMap_dbrKernelFeatureFamily
    (b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) :
    IsDenseFeatureMap (dbrKernelFeatureFamily b) := by
  refine (IsDenseFeatureMap.eq_zero_of_forall_adjoint_eq_zero _).mpr fun f hf ↦ ?_
  refine (DeBrangesRovnyakSpace.eqOn_diskFunction_zero_iff f).mp fun z hz ↦ ?_
  have h0 := hf ⟨z, hz⟩
  simpa only [dbrKernelFeatureFamily, adjoint_toSpanSingleton, innerSL_apply_apply,
    DeBrangesRovnyakSpace.inner_reproducingKernel, Pi.zero_apply] using h0

private lemma operatorReproducingKernel_sarasonKernelEvalFamily
    {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)} (hab : Complex.IsPythagoreanPair a b)
    (w : ball (0 : ℂ) 1) :
    operatorReproducingKernel (sarasonKernelEvalFamily hab) w (1 : ℂ) =
      SarasonPairSpace.reproducingKernel hab w := by
  rw [operatorReproducingKernel_apply]
  change (innerSL ℂ (SarasonPairSpace.reproducingKernel hab w)).adjoint (1 : ℂ) = _
  rw [adjoint_innerSL_apply, toSpanSingleton_apply, one_smul]

private lemma gram_sarasonKernelEvalFamily_eq_dbrKernelFeatureFamily
    {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)} (hab : Complex.IsPythagoreanPair a b)
    (w z : ball (0 : ℂ) 1) :
    (sarasonKernelEvalFamily hab z).comp
        (operatorReproducingKernel (sarasonKernelEvalFamily hab) w) =
      (dbrKernelFeatureFamily b z).adjoint.comp (dbrKernelFeatureFamily b w) := by
  refine ContinuousLinearMap.ext_ring ?_
  rw [comp_apply, comp_apply, operatorReproducingKernel_sarasonKernelEvalFamily]
  simp only [sarasonKernelEvalFamily, dbrKernelFeatureFamily, innerSL_apply_apply,
    adjoint_toSpanSingleton, toSpanSingleton_apply, one_smul,
    SarasonPairSpace.inner_reproducingKernel_reproducingKernel,
    DeBrangesRovnyakSpace.inner_reproducingKernel,
    DeBrangesRovnyakSpace.diskFunction_reproducingKernel
      (mem_closedBall_zero_iff.mpr (Complex.isPythagoreanPair_iff.mp hab).2.1) w
      (mem_ball_zero_iff.mp z.property)]

/-- **Sarason Pair Isometry ($\mathcal{G}_{a, b} \simeq_{\mathbb{C}} \mathcal{H}(b)$).** For every
Pythagorean pair $(a, b)$, Kolmogorov's reproducing-kernel feature isomorphism induces a canonical
linear isometry equivalence `SarasonPairSpace a b ≃ₗᵢ[ℂ] DeBrangesRovnyakSpace b` mapping
`SarasonPairSpace.reproducingKernel hab w` to `DeBrangesRovnyakSpace.reproducingKernel b w`. -/
def sarasonPairEquiv {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hab : Complex.IsPythagoreanPair a b) :
    SarasonPairSpace a b ≃ₗᵢ[ℂ] DeBrangesRovnyakSpace b :=
  (isNormCompatible_sarasonKernelEvalFamily hab).featureEquiv
    (dbrKernelFeatureFamily b) (isDenseFeatureMap_dbrKernelFeatureFamily b)
    (gram_sarasonKernelEvalFamily_eq_dbrKernelFeatureFamily hab)

/-- `sarasonPairEquiv hab` maps `SarasonPairSpace.reproducingKernel hab w` to
`DeBrangesRovnyakSpace.reproducingKernel b w`. -/
@[simp] theorem sarasonPairEquiv_reproducingKernel
    {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)} (hab : Complex.IsPythagoreanPair a b)
    (w : ball (0 : ℂ) 1) :
    sarasonPairEquiv hab (SarasonPairSpace.reproducingKernel hab w) =
      DeBrangesRovnyakSpace.reproducingKernel b w := by
  have hfeat :=
    (isNormCompatible_sarasonKernelEvalFamily hab).featureEquiv_operatorReproducingKernel
      (dbrKernelFeatureFamily b) (isDenseFeatureMap_dbrKernelFeatureFamily b)
      (gram_sarasonKernelEvalFamily_eq_dbrKernelFeatureFamily hab) w (1 : ℂ)
  rw [operatorReproducingKernel_sarasonKernelEvalFamily] at hfeat
  simpa only [sarasonPairEquiv, dbrKernelFeatureFamily, toSpanSingleton_apply, one_smul] using hfeat

/-- `(sarasonPairEquiv hab).symm` maps `DeBrangesRovnyakSpace.reproducingKernel b w` to
`SarasonPairSpace.reproducingKernel hab w`. -/
@[simp] theorem sarasonPairEquiv_symm_reproducingKernel
    {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)} (hab : Complex.IsPythagoreanPair a b)
    (w : ball (0 : ℂ) 1) :
    (sarasonPairEquiv hab).symm (DeBrangesRovnyakSpace.reproducingKernel b w) =
      SarasonPairSpace.reproducingKernel hab w := by
  rw [← sarasonPairEquiv_reproducingKernel hab w, LinearIsometryEquiv.symm_apply_apply]

/-- Pointwise intertwining `toHardy b (sarasonPairEquiv hab p) = SarasonPairSpace.fstCLM a b p`. -/
@[grind =] theorem toHardy_sarasonPairEquiv
    {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)} (hab : Complex.IsPythagoreanPair a b)
    (p : SarasonPairSpace a b) :
    DeBrangesRovnyakSpace.toHardy b (sarasonPairEquiv hab p) = SarasonPairSpace.fstCLM a b p := by
  apply sub_eq_zero.mp
  refine (HardySpace.eqOn_diskFunction_zero_iff _).mp fun z hz ↦ ?_
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let w : ball (0 : ℂ) 1 := ⟨z, hz⟩
  rw [HardySpace.diskFunction_sub _ _ hz', Pi.zero_apply, sub_eq_zero,
    ← DeBrangesRovnyakSpace.diskFunction_def, ← DeBrangesRovnyakSpace.inner_reproducingKernel b w,
    ← sarasonPairEquiv_reproducingKernel hab w, LinearIsometryEquiv.inner_map_map,
    SarasonPairSpace.inner_reproducingKernel]

/-- Operator intertwining `toHardy b ∘L sarasonPairEquiv hab = SarasonPairSpace.fstCLM a b`. -/
theorem toHardy_comp_sarasonPairEquiv {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hab : Complex.IsPythagoreanPair a b) :
    DeBrangesRovnyakSpace.toHardy b ∘L
        (sarasonPairEquiv hab : SarasonPairSpace a b →L[ℂ] DeBrangesRovnyakSpace b) =
      SarasonPairSpace.fstCLM a b :=
  ContinuousLinearMap.ext (toHardy_sarasonPairEquiv hab)

/-- Applying `SarasonPairSpace.fstCLM a b` to `(sarasonPairEquiv hab).symm f` recovers
`DeBrangesRovnyakSpace.toHardy b f`. -/
@[grind =] theorem fstCLM_sarasonPairEquiv_symm
    {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)} (hab : Complex.IsPythagoreanPair a b)
    (f : DeBrangesRovnyakSpace b) :
    SarasonPairSpace.fstCLM a b ((sarasonPairEquiv hab).symm f) =
      DeBrangesRovnyakSpace.toHardy b f := by
  simpa only [LinearIsometryEquiv.apply_symm_apply] using
    (toHardy_sarasonPairEquiv hab ((sarasonPairEquiv hab).symm f)).symm

/-- Pointwise backward-shift intertwining between `sarasonBackwardShift a b` and
`DeBrangesRovnyakSpace.backwardShift b hb`. -/
@[simp, grind =] theorem sarasonPairEquiv_sarasonBackwardShift
    {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)} (hab : Complex.IsPythagoreanPair a b)
    (hb : b ∈ closedBall 0 1) (p : SarasonPairSpace a b) :
    sarasonPairEquiv hab (sarasonBackwardShift a b p) =
      DeBrangesRovnyakSpace.backwardShift b hb (sarasonPairEquiv hab p) := by
  apply DeBrangesRovnyakSpace.injective_toHardy b
  rw [toHardy_sarasonPairEquiv, DeBrangesRovnyakSpace.toHardy_backwardShift,
    toHardy_sarasonPairEquiv, fstCLM_sarasonBackwardShift]

/-- Operator backward-shift intertwining between `sarasonBackwardShift a b` and
`DeBrangesRovnyakSpace.backwardShift b hb`. -/
theorem sarasonPairEquiv_comp_sarasonBackwardShift
    {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)} (hab : Complex.IsPythagoreanPair a b)
    (hb : b ∈ closedBall 0 1) :
    (sarasonPairEquiv hab : SarasonPairSpace a b →L[ℂ] DeBrangesRovnyakSpace b) ∘L
        sarasonBackwardShift a b =
      DeBrangesRovnyakSpace.backwardShift b hb ∘L
        (sarasonPairEquiv hab : SarasonPairSpace a b →L[ℂ] DeBrangesRovnyakSpace b) :=
  ContinuousLinearMap.ext (sarasonPairEquiv_sarasonBackwardShift hab hb)

/-- Backward-shift intertwining in the inverse direction `(sarasonPairEquiv hab).symm`. -/
theorem sarasonBackwardShift_sarasonPairEquiv_symm
    {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)} (hab : Complex.IsPythagoreanPair a b)
    (hb : b ∈ closedBall 0 1) (f : DeBrangesRovnyakSpace b) :
    sarasonBackwardShift a b ((sarasonPairEquiv hab).symm f) =
      (sarasonPairEquiv hab).symm (DeBrangesRovnyakSpace.backwardShift b hb f) := by
  apply (sarasonPairEquiv hab).injective
  rw [sarasonPairEquiv_sarasonBackwardShift hab hb, LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply]

end SarasonEquiv

/-! ### 2. Cauchy–Szegő kernels, symbol vectors, and forward shift -/

namespace DeBrangesRovnyakSpace

section NonExtremeKernelsAndShift

/-- The Cauchy–Szegő kernel $k_w$ viewed as an element of `DeBrangesRovnyakSpace b` when
`b ∈ closedBall 0 1` is non-extreme. -/
def cauchyKernel (b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (hb : b ∈ closedBall 0 1)
    (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) (w : ball (0 : ℂ) 1) :
    DeBrangesRovnyakSpace b :=
  sarasonPairEquiv (Complex.isPythagoreanPair_pythagoreanMate hb hnon)
    (SarasonPairSpace.szegoPair (Complex.isPythagoreanPair_pythagoreanMate hb hnon) w)

/-- Explicit definition of `DeBrangesRovnyakSpace.cauchyKernel`. -/
theorem cauchyKernel_def (b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (hb : b ∈ closedBall 0 1)
    (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) (w : ball (0 : ℂ) 1) :
    cauchyKernel b hb hnon w =
      sarasonPairEquiv (Complex.isPythagoreanPair_pythagoreanMate hb hnon)
        (SarasonPairSpace.szegoPair (Complex.isPythagoreanPair_pythagoreanMate hb hnon) w) := by
  rfl

/-- Applying `toHardy b` to `cauchyKernel b hb hnon w` yields `HardySpace.reproducingKernel w`. -/
@[grind =] theorem toHardy_cauchyKernel (b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1))
    (hb : b ∈ closedBall 0 1) (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) (w : ball (0 : ℂ) 1) :
    toHardy b (cauchyKernel b hb hnon w) = HardySpace.reproducingKernel w := by
  rw [cauchyKernel_def, toHardy_sarasonPairEquiv, SarasonPairSpace.fstCLM_apply,
    SarasonPairSpace.fst_szegoPair]

/-- `sarasonPairEquiv hab` sends `SarasonPairSpace.szegoPair hab w` to `cauchyKernel b hb hnon w`
for any Pythagorean pair `(a, b)`. -/
theorem sarasonPairEquiv_szegoPair {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hab : Complex.IsPythagoreanPair a b) (hb : b ∈ closedBall 0 1)
    (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) (w : ball (0 : ℂ) 1) :
    sarasonPairEquiv hab (SarasonPairSpace.szegoPair hab w) = cauchyKernel b hb hnon w := by
  apply injective_toHardy b
  rw [toHardy_sarasonPairEquiv, SarasonPairSpace.fstCLM_apply, SarasonPairSpace.fst_szegoPair,
    toHardy_cauchyKernel]

/-- Pointwise disk function `(cauchyKernel b hb hnon w).diskFunction z = (1 - conj w * z)⁻¹`. -/
theorem diskFunction_cauchyKernel (b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1))
    (hb : b ∈ closedBall 0 1) (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) (w : ball (0 : ℂ) 1)
    {z : ℂ} (hz : ‖z‖ < 1) :
    (cauchyKernel b hb hnon w).diskFunction z = (1 - starRingEnd ℂ (w : ℂ) * z)⁻¹ := by
  rw [diskFunction_def, toHardy_cauchyKernel, HardySpace.diskFunction_reproducingKernel w hz]

/-- Every Cauchy–Szegő kernel `cauchyKernel b hb hnon w` is nonzero in `DeBrangesRovnyakSpace b`. -/
@[simp] theorem cauchyKernel_ne_zero (b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1))
    (hb : b ∈ closedBall 0 1) (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) (w : ball (0 : ℂ) 1) :
    cauchyKernel b hb hnon w ≠ 0 := fun h0 ↦
  HardySpace.reproducingKernel_ne_zero w
    (by rw [← toHardy_cauchyKernel b hb hnon w, h0, map_zero])

/-- **Squared norm of $k_w$ in non-extreme $\mathcal{H}(b)$.** For non-extreme `b`,
`‖cauchyKernel b hb hnon w‖ ^ 2 =
  (1 + ‖b(w)‖ ^ 2 / ‖pythagoreanMate b (w)‖ ^ 2) * (1 - ‖w‖ ^ 2)⁻¹`. -/
theorem norm_cauchyKernel_sq (b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1))
    (hb : b ∈ closedBall 0 1) (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) (w : ball (0 : ℂ) 1) :
    ‖cauchyKernel b hb hnon w‖ ^ 2 =
      (1 + ‖Complex.evalHInftyDisc b w‖ ^ 2 /
        ‖Complex.evalHInftyDisc (Complex.pythagoreanMate b) w‖ ^ 2) *
          (1 - ‖(w : ℂ)‖ ^ 2)⁻¹ := by
  rw [cauchyKernel_def, LinearIsometryEquiv.norm_map, SarasonPairSpace.norm_szegoPair_sq]

/-- Every Cauchy–Szegő kernel `cauchyKernel b hb hnon w` is an eigenvector of `backwardShift b hb`
with eigenvalue `conj w`. -/
@[simp] theorem backwardShift_cauchyKernel (b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1))
    (hb : b ∈ closedBall 0 1) (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) (w : ball (0 : ℂ) 1) :
    backwardShift b hb (cauchyKernel b hb hnon w) =
      starRingEnd ℂ (w : ℂ) • cauchyKernel b hb hnon w := by
  rw [cauchyKernel_def, ← sarasonPairEquiv_sarasonBackwardShift _ hb,
    sarasonBackwardShift_szegoPair, map_smul]

/-- **Eigenspace of $X_b$ in the non-extreme case.** For non-extreme `b ∈ closedBall 0 1` and
`w : ball 0 1`, `ker (backwardShift b hb - conj w • 1) = ℂ ∙ cauchyKernel b hb hnon w`. -/
theorem ker_backwardShift_sub_conj_smul (b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1))
    (hb : b ∈ closedBall 0 1) (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) (w : ball (0 : ℂ) 1) :
    LinearMap.ker ((backwardShift b hb -
        starRingEnd ℂ (w : ℂ) • (1 : DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b)) :
      DeBrangesRovnyakSpace b →ₗ[ℂ] DeBrangesRovnyakSpace b) =
      ℂ ∙ cauchyKernel b hb hnon w := by
  apply le_antisymm
  · intro f hf
    have heig : backwardShift b hb f = starRingEnd ℂ (w : ℂ) • f :=
      sub_eq_zero.mp (LinearMap.mem_ker.mp hf)
    have hnorm : ‖starRingEnd ℂ (w : ℂ)‖ < 1 := by
      simpa only [norm_conj] using mem_ball_zero_iff.mp w.property
    have hker : toHardy b f ∈
        LinearMap.ker ((hardyBackwardShift -
            starRingEnd ℂ (w : ℂ) • (1 : HardySpace →L[ℂ] HardySpace)) :
          HardySpace →ₗ[ℂ] HardySpace) := by
      change (hardyBackwardShift - starRingEnd ℂ (w : ℂ) • 1) (toHardy b f) = 0
      rw [sub_apply, smul_apply, one_apply_eq_self, ← toHardy_backwardShift b hb f, heig,
        map_smul, sub_self]
    rw [ker_hardyBackwardShift_sub_smul_of_lt_one hnorm, mem_span_singleton] at hker
    obtain ⟨c, hc⟩ := hker
    have hkw_eq : HardySpace.reproducingKernel
        ⟨starRingEnd ℂ (starRingEnd ℂ (w : ℂ)),
          mem_ball_zero_iff.mpr (by simpa using hnorm)⟩ = HardySpace.reproducingKernel w :=
      congrArg HardySpace.reproducingKernel (Subtype.ext (starRingEnd_self_apply (w : ℂ)))
    rw [hkw_eq] at hc
    have hf_eq : f = c • cauchyKernel b hb hnon w := injective_toHardy b <| by
      rw [map_smul, toHardy_cauchyKernel, hc]
    rw [hf_eq]
    exact mem_span_singleton.mpr ⟨c, rfl⟩
  · rw [span_singleton_le_iff_mem, LinearMap.mem_ker]
    change backwardShift b hb (cauchyKernel b hb hnon w) -
      starRingEnd ℂ (w : ℂ) • cauchyKernel b hb hnon w = 0
    rw [backwardShift_cauchyKernel, sub_self]

/-- **Totality of Cauchy–Szegő kernels in non-extreme $\mathcal{H}(b)$.** The closed linear span
of `Set.range (cauchyKernel b hb hnon)` equals `⊤` in `DeBrangesRovnyakSpace b`. -/
theorem topologicalClosure_span_cauchyKernel (b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1))
    (hb : b ∈ closedBall 0 1) (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) :
    (span ℂ (Set.range (cauchyKernel b hb hnon))).topologicalClosure = ⊤ := by
  let hab := Complex.isPythagoreanPair_pythagoreanMate hb hnon
  let U := sarasonPairEquiv hab
  have himg : Set.range (cauchyKernel b hb hnon) =
      U '' Set.range (SarasonPairSpace.szegoPair hab) := by
    ext x
    simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]
    rfl
  have hspan : span ℂ (Set.range (cauchyKernel b hb hnon)) =
      (span ℂ (Set.range (SarasonPairSpace.szegoPair hab))).map U.toLinearEquiv.toLinearMap := by
    rw [himg, Submodule.map_span]
    rfl
  rw [hspan, Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro f hf
  have horth : U.symm f ∈ (span ℂ (Set.range (SarasonPairSpace.szegoPair hab)))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro p hp
    have hmem : U p ∈ (span ℂ (Set.range (SarasonPairSpace.szegoPair hab))).map
        U.toLinearEquiv.toLinearMap := Submodule.mem_map_of_mem hp
    have h0 := (Submodule.mem_orthogonal _ _).mp hf (U p) hmem
    rw [← LinearIsometryEquiv.inner_map_map U p (U.symm f), U.apply_symm_apply]
    exact h0
  have hbot : (span ℂ (Set.range (SarasonPairSpace.szegoPair hab)))ᗮ = ⊥ := by
    rw [← Submodule.orthogonal_closure,
      SarasonPairSpace.topologicalClosure_span_szegoPair hab, Submodule.top_orthogonal_eq_bot]
  rw [hbot, Submodule.mem_bot] at horth
  simpa only [LinearIsometryEquiv.apply_symm_apply, map_zero] using congrArg U horth

/-- The linear span of `Set.range (cauchyKernel b hb hnon)` is dense in
`DeBrangesRovnyakSpace b`. -/
theorem dense_span_cauchyKernel (b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1))
    (hb : b ∈ closedBall 0 1) (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) :
    Dense (span ℂ (Set.range (cauchyKernel b hb hnon)) : Set (DeBrangesRovnyakSpace b)) :=
  dense_iff_topologicalClosure_eq_top.mpr (topologicalClosure_span_cauchyKernel b hb hnon)

/-- The symbol vector $b \in \mathcal{H}(b)$ associated with a non-extreme Schur symbol
`b ∈ closedBall 0 1`. -/
def symbolVec (b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (hb : b ∈ closedBall 0 1)
    (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) : DeBrangesRovnyakSpace b :=
  sarasonPairEquiv (Complex.isPythagoreanPair_pythagoreanMate hb hnon)
    (SarasonPairSpace.symbolPair (Complex.isPythagoreanPair_pythagoreanMate hb hnon))

/-- Explicit definition of `DeBrangesRovnyakSpace.symbolVec`. -/
theorem symbolVec_def (b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (hb : b ∈ closedBall 0 1)
    (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) :
    symbolVec b hb hnon =
      sarasonPairEquiv (Complex.isPythagoreanPair_pythagoreanMate hb hnon)
        (SarasonPairSpace.symbolPair (Complex.isPythagoreanPair_pythagoreanMate hb hnon)) := by
  rfl

/-- Applying `toHardy b` to `symbolVec b hb hnon` recovers `symbolHardy b`. -/
@[grind =] theorem toHardy_symbolVec (b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1))
    (hb : b ∈ closedBall 0 1) (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) :
    toHardy b (symbolVec b hb hnon) = symbolHardy b := by
  rw [symbolVec_def, toHardy_sarasonPairEquiv, SarasonPairSpace.fstCLM_apply,
    SarasonPairSpace.fst_symbolPair, symbolHardy_def]

/-- `sarasonPairEquiv hab` maps `SarasonPairSpace.symbolPair hab` to `symbolVec b hb hnon` for any
Pythagorean pair `(a, b)`. -/
theorem sarasonPairEquiv_symbolPair {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hab : Complex.IsPythagoreanPair a b) (hb : b ∈ closedBall 0 1)
    (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) :
    sarasonPairEquiv hab (SarasonPairSpace.symbolPair hab) = symbolVec b hb hnon := by
  apply injective_toHardy b
  rw [toHardy_sarasonPairEquiv, SarasonPairSpace.fstCLM_apply, SarasonPairSpace.fst_symbolPair,
    ← symbolHardy_def, toHardy_symbolVec]

/-- `sarasonPairEquiv hab` maps `SarasonPairSpace.shiftedSymbolPair hab` to `shiftedSymbolVec b hb`
for every Pythagorean pair `(a, b)`. -/
theorem sarasonPairEquiv_shiftedSymbolPair {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hab : Complex.IsPythagoreanPair a b) :
    sarasonPairEquiv hab (SarasonPairSpace.shiftedSymbolPair hab) =
      shiftedSymbolVec b
        (mem_closedBall_zero_iff.mpr (Complex.isPythagoreanPair_iff.mp hab).2.1) := by
  apply injective_toHardy b
  rw [toHardy_sarasonPairEquiv, SarasonPairSpace.fstCLM_apply,
    SarasonPairSpace.fst_shiftedSymbolPair, ← symbolHardy_def, ← shiftedSymbolHardy_def,
    toHardy_shiftedSymbolVec]

/-- **Bounded forward shift $S_b = S|_{\mathcal{H}(b)}$.** For non-extreme `b ∈ closedBall 0 1`,
`forwardShift b hb hnon` is the bounded forward shift on `DeBrangesRovnyakSpace b` conjugated from
`sarasonForwardShift`. -/
def forwardShift (b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (hb : b ∈ closedBall 0 1)
    (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) :
    DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b :=
  let hab := Complex.isPythagoreanPair_pythagoreanMate hb hnon
  (sarasonPairEquiv hab : SarasonPairSpace _ b →L[ℂ] DeBrangesRovnyakSpace b) ∘L
    sarasonForwardShift hab ∘L
    ((sarasonPairEquiv hab).symm : DeBrangesRovnyakSpace b →L[ℂ] SarasonPairSpace _ b)

/-- Explicit definition of `DeBrangesRovnyakSpace.forwardShift`. -/
theorem forwardShift_def (b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (hb : b ∈ closedBall 0 1)
    (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) :
    forwardShift b hb hnon =
      let hab := Complex.isPythagoreanPair_pythagoreanMate hb hnon
      (sarasonPairEquiv hab : SarasonPairSpace _ b →L[ℂ] DeBrangesRovnyakSpace b) ∘L
        sarasonForwardShift hab ∘L
        ((sarasonPairEquiv hab).symm : DeBrangesRovnyakSpace b →L[ℂ] SarasonPairSpace _ b) := by
  rfl

/-- Pointwise intertwining of `toHardy b` and `forwardShift b hb hnon` with `hardyShift`. -/
@[grind =] theorem toHardy_forwardShift (b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1))
    (hb : b ∈ closedBall 0 1) (hnon : b ∉ extremePoints ℝ (closedBall 0 1))
    (f : DeBrangesRovnyakSpace b) :
    toHardy b (forwardShift b hb hnon f) = hardyShift (toHardy b f) := by
  rw [forwardShift_def]
  dsimp only
  rw [comp_apply, comp_apply]
  change toHardy b
    (sarasonPairEquiv _ (sarasonForwardShift _ ((sarasonPairEquiv _).symm f))) =
    hardyShift (toHardy b f)
  rw [toHardy_sarasonPairEquiv, fstCLM_sarasonForwardShift, fstCLM_sarasonPairEquiv_symm]

/-- Operator intertwining `toHardy b ∘L forwardShift b hb hnon = hardyShift ∘L toHardy b`. -/
theorem toHardy_comp_forwardShift (b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1))
    (hb : b ∈ closedBall 0 1) (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) :
    toHardy b ∘L forwardShift b hb hnon = hardyShift ∘L toHardy b :=
  ContinuousLinearMap.ext (toHardy_forwardShift b hb hnon)

/-- Pointwise intertwining of `sarasonPairEquiv hab` and `sarasonForwardShift hab` with
`forwardShift b hb hnon` for any Pythagorean pair `(a, b)`. -/
theorem sarasonPairEquiv_sarasonForwardShift {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hab : Complex.IsPythagoreanPair a b) (hb : b ∈ closedBall 0 1)
    (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) (p : SarasonPairSpace a b) :
    sarasonPairEquiv hab (sarasonForwardShift hab p) =
      forwardShift b hb hnon (sarasonPairEquiv hab p) := by
  apply injective_toHardy b
  rw [toHardy_sarasonPairEquiv, fstCLM_sarasonForwardShift, toHardy_forwardShift,
    toHardy_sarasonPairEquiv]

/-- Operator intertwining between `sarasonForwardShift hab` and `forwardShift b hb hnon`. -/
theorem sarasonPairEquiv_comp_sarasonForwardShift
    {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)} (hab : Complex.IsPythagoreanPair a b)
    (hb : b ∈ closedBall 0 1) (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) :
    (sarasonPairEquiv hab : SarasonPairSpace a b →L[ℂ] DeBrangesRovnyakSpace b) ∘L
        sarasonForwardShift hab =
      forwardShift b hb hnon ∘L
        (sarasonPairEquiv hab : SarasonPairSpace a b →L[ℂ] DeBrangesRovnyakSpace b) :=
  ContinuousLinearMap.ext (sarasonPairEquiv_sarasonForwardShift hab hb hnon)

/-- Pointwise left-inverse identity `backwardShift b hb (forwardShift b hb hnon f) = f`. -/
@[simp] theorem backwardShift_forwardShift (b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1))
    (hb : b ∈ closedBall 0 1) (hnon : b ∉ extremePoints ℝ (closedBall 0 1))
    (f : DeBrangesRovnyakSpace b) :
    backwardShift b hb (forwardShift b hb hnon f) = f := by
  apply injective_toHardy b
  rw [toHardy_backwardShift, toHardy_forwardShift, hardyBackwardShift_hardyShift]

/-- Left-inverse identity `backwardShift b hb ∘L forwardShift b hb hnon = 1`. -/
@[simp] theorem backwardShift_comp_forwardShift (b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1))
    (hb : b ∈ closedBall 0 1) (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) :
    backwardShift b hb ∘L forwardShift b hb hnon =
      (1 : DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b) :=
  ContinuousLinearMap.ext (backwardShift_forwardShift b hb hnon)

private lemma adjoint_linearIsometryEquiv_toCLM {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) :
    ((U : H₁ →L[ℂ] H₂)†) = (U.symm : H₂ →L[ℂ] H₁) := by
  refine ((eq_adjoint_iff _ _).mpr fun y x ↦ ?_).symm
  change ⟪U.symm y, x⟫_ℂ = ⟪y, U x⟫_ℂ
  rw [← LinearIsometryEquiv.inner_map_map U, U.apply_symm_apply]

private lemma conj_rankOne_linearIsometryEquiv {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (u v : H₁) :
    (U : H₁ →L[ℂ] H₂) ∘L rankOne ℂ u v ∘L (U.symm : H₂ →L[ℂ] H₁) =
      rankOne ℂ (U u) (U v) := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  simp only [comp_apply, rankOne_apply, map_smul]
  change ⟪v, U.symm f⟫_ℂ • U u = ⟪U v, f⟫_ℂ • U u
  rw [← LinearIsometryEquiv.inner_map_map U v (U.symm f), U.apply_symm_apply]

private lemma adjoint_backwardShift_eq_conj
    {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)} (hab : Complex.IsPythagoreanPair a b)
    (hb : b ∈ closedBall 0 1) :
    (backwardShift b hb)† =
      (sarasonPairEquiv hab : SarasonPairSpace a b →L[ℂ] DeBrangesRovnyakSpace b) ∘L
        (sarasonBackwardShift a b)† ∘L
        ((sarasonPairEquiv hab).symm : DeBrangesRovnyakSpace b →L[ℂ] SarasonPairSpace a b) := by
  let U := sarasonPairEquiv hab
  refine ((eq_adjoint_iff _ _).mpr fun f g ↦ ?_).symm
  simp only [comp_apply]
  change ⟪U (((sarasonBackwardShift a b)†) (U.symm f)), g⟫_ℂ = ⟪f, backwardShift b hb g⟫_ℂ
  rw [← U.apply_symm_apply g, LinearIsometryEquiv.inner_map_map U, adjoint_inner_left,
    ← LinearIsometryEquiv.inner_map_map U, sarasonPairEquiv_sarasonBackwardShift hab hb,
    U.apply_symm_apply, U.apply_symm_apply]

private lemma conj_rankOne_symbolPair
    {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)} (hab : Complex.IsPythagoreanPair a b)
    (hb : b ∈ closedBall 0 1) (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) :
    (sarasonPairEquiv hab : SarasonPairSpace a b →L[ℂ] DeBrangesRovnyakSpace b) ∘L
      rankOne ℂ (SarasonPairSpace.symbolPair hab)
        (SarasonPairSpace.shiftedSymbolPair hab) ∘L
      ((sarasonPairEquiv hab).symm : DeBrangesRovnyakSpace b →L[ℂ] SarasonPairSpace a b) =
      rankOne ℂ (symbolVec b hb hnon) (shiftedSymbolVec b hb) := by
  calc (sarasonPairEquiv hab : SarasonPairSpace a b →L[ℂ] DeBrangesRovnyakSpace b) ∘L
        rankOne ℂ (SarasonPairSpace.symbolPair hab)
          (SarasonPairSpace.shiftedSymbolPair hab) ∘L
        ((sarasonPairEquiv hab).symm : DeBrangesRovnyakSpace b →L[ℂ] SarasonPairSpace a b)
      = rankOne ℂ (sarasonPairEquiv hab (SarasonPairSpace.symbolPair hab))
          (sarasonPairEquiv hab (SarasonPairSpace.shiftedSymbolPair hab)) :=
        conj_rankOne_linearIsometryEquiv (sarasonPairEquiv hab)
          (SarasonPairSpace.symbolPair hab) (SarasonPairSpace.shiftedSymbolPair hab)
    _ = rankOne ℂ (symbolVec b hb hnon) (shiftedSymbolVec b hb) := by
        let r1 : DeBrangesRovnyakSpace b → DeBrangesRovnyakSpace b →
            (DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b) := fun u v ↦ rankOne ℂ u v
        exact congrArg₂ r1
          (sarasonPairEquiv_symbolPair hab hb hnon)
          ((sarasonPairEquiv_shiftedSymbolPair hab).trans
            (congrArg (shiftedSymbolVec b) (Subsingleton.elim _ hb)))

/-- **Rank-One Adjoint Perturbation Formula on $\mathcal{H}(b)$.** For non-extreme
`b ∈ closedBall 0 1`, `(backwardShift b hb)† = forwardShift b hb hnon -
rankOne ℂ (symbolVec b hb hnon) (shiftedSymbolVec b hb)`. -/
theorem adjoint_backwardShift (b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1))
    (hb : b ∈ closedBall 0 1) (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) :
    (backwardShift b hb)† = forwardShift b hb hnon -
      rankOne ℂ (symbolVec b hb hnon) (shiftedSymbolVec b hb) := by
  have hab := Complex.isPythagoreanPair_pythagoreanMate hb hnon
  calc (backwardShift b hb)†
      = (sarasonPairEquiv hab : SarasonPairSpace (Complex.pythagoreanMate b) b →L[ℂ]
            DeBrangesRovnyakSpace b) ∘L
          ((sarasonBackwardShift (Complex.pythagoreanMate b) b)†) ∘L
          ((sarasonPairEquiv hab).symm : DeBrangesRovnyakSpace b →L[ℂ]
            SarasonPairSpace (Complex.pythagoreanMate b) b) :=
        adjoint_backwardShift_eq_conj hab hb
    _ = (sarasonPairEquiv hab : SarasonPairSpace (Complex.pythagoreanMate b) b →L[ℂ]
            DeBrangesRovnyakSpace b) ∘L
          (sarasonForwardShift hab -
            rankOne ℂ (SarasonPairSpace.symbolPair hab)
              (SarasonPairSpace.shiftedSymbolPair hab)) ∘L
          ((sarasonPairEquiv hab).symm : DeBrangesRovnyakSpace b →L[ℂ]
            SarasonPairSpace (Complex.pythagoreanMate b) b) :=
        congrArg (fun T ↦
          (sarasonPairEquiv hab : SarasonPairSpace (Complex.pythagoreanMate b) b →L[ℂ]
              DeBrangesRovnyakSpace b) ∘L
            T ∘L
            ((sarasonPairEquiv hab).symm : DeBrangesRovnyakSpace b →L[ℂ]
              SarasonPairSpace (Complex.pythagoreanMate b) b))
          (adjoint_sarasonBackwardShift hab)
    _ = ((sarasonPairEquiv hab : SarasonPairSpace (Complex.pythagoreanMate b) b →L[ℂ]
            DeBrangesRovnyakSpace b) ∘L
          sarasonForwardShift hab ∘L
          ((sarasonPairEquiv hab).symm : DeBrangesRovnyakSpace b →L[ℂ]
            SarasonPairSpace (Complex.pythagoreanMate b) b)) -
        ((sarasonPairEquiv hab : SarasonPairSpace (Complex.pythagoreanMate b) b →L[ℂ]
            DeBrangesRovnyakSpace b) ∘L
          rankOne ℂ (SarasonPairSpace.symbolPair hab)
            (SarasonPairSpace.shiftedSymbolPair hab) ∘L
          ((sarasonPairEquiv hab).symm : DeBrangesRovnyakSpace b →L[ℂ]
            SarasonPairSpace (Complex.pythagoreanMate b) b)) :=
        (congrArg (fun S ↦
          (sarasonPairEquiv hab : SarasonPairSpace (Complex.pythagoreanMate b) b →L[ℂ]
              DeBrangesRovnyakSpace b) ∘L S)
          (sub_comp (sarasonForwardShift hab)
            (rankOne ℂ (SarasonPairSpace.symbolPair hab)
              (SarasonPairSpace.shiftedSymbolPair hab))
            ((sarasonPairEquiv hab).symm : DeBrangesRovnyakSpace b →L[ℂ]
              SarasonPairSpace (Complex.pythagoreanMate b) b))).trans
          (comp_sub
            (sarasonPairEquiv hab : SarasonPairSpace (Complex.pythagoreanMate b) b →L[ℂ]
              DeBrangesRovnyakSpace b)
            (sarasonForwardShift hab ∘L
              ((sarasonPairEquiv hab).symm : DeBrangesRovnyakSpace b →L[ℂ]
                SarasonPairSpace (Complex.pythagoreanMate b) b))
            (rankOne ℂ (SarasonPairSpace.symbolPair hab)
              (SarasonPairSpace.shiftedSymbolPair hab) ∘L
              ((sarasonPairEquiv hab).symm : DeBrangesRovnyakSpace b →L[ℂ]
                SarasonPairSpace (Complex.pythagoreanMate b) b)))
    _ = forwardShift b hb hnon -
          rankOne ℂ (symbolVec b hb hnon) (shiftedSymbolVec b hb) :=
        congrArg (fun T ↦ forwardShift b hb hnon - T)
          (conj_rankOne_symbolPair hab hb hnon)

/-- **Emptiness of the Point Spectrum of $X_b^\dagger$.** For non-extreme `b ∈ closedBall 0 1`
and every scalar `μ : ℂ`, `ker ((backwardShift b hb)† - μ • 1) = ⊥`. -/
theorem ker_adjoint_backwardShift_sub_smul_eq_bot
    (b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (hb : b ∈ closedBall 0 1)
    (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) (μ : ℂ) :
    LinearMap.ker (((backwardShift b hb)† -
        μ • (1 : DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b)) :
      DeBrangesRovnyakSpace b →ₗ[ℂ] DeBrangesRovnyakSpace b) = ⊥ := by
  have hab := Complex.isPythagoreanPair_pythagoreanMate hb hnon
  let U : SarasonPairSpace (Complex.pythagoreanMate b) b ≃ₗᵢ[ℂ] DeBrangesRovnyakSpace b :=
    sarasonPairEquiv hab
  refine (Submodule.eq_bot_iff _).mpr fun f hf ↦ ?_
  have heig : ((backwardShift b hb)†) f = μ • f := sub_eq_zero.mp (LinearMap.mem_ker.mp hf)
  rw [adjoint_backwardShift_eq_conj hab hb] at heig
  simp only [comp_apply] at heig
  change U (((sarasonBackwardShift (Complex.pythagoreanMate b) b)†) (U.symm f)) = μ • f at heig
  have hconj : ((sarasonBackwardShift (Complex.pythagoreanMate b) b)†) (U.symm f) =
      μ • U.symm f := by
    have h1 := congrArg U.symm heig
    simpa only [LinearIsometryEquiv.symm_apply_apply, map_smul] using h1
  have hker_p : U.symm f ∈
      LinearMap.ker (((sarasonBackwardShift (Complex.pythagoreanMate b) b)† -
          μ • (1 : SarasonPairSpace (Complex.pythagoreanMate b) b →L[ℂ]
            SarasonPairSpace (Complex.pythagoreanMate b) b)) :
        SarasonPairSpace (Complex.pythagoreanMate b) b →ₗ[ℂ]
          SarasonPairSpace (Complex.pythagoreanMate b) b) := by
    rw [LinearMap.mem_ker]
    change ((sarasonBackwardShift (Complex.pythagoreanMate b) b)†) (U.symm f) - μ • U.symm f = 0
    rw [hconj, sub_self]
  rw [ker_adjoint_sarasonBackwardShift_sub_smul_eq_bot hab μ, Submodule.mem_bot] at hker_p
  simpa only [LinearIsometryEquiv.apply_symm_apply, map_zero] using congrArg U hker_p

end NonExtremeKernelsAndShift

/-! ### 3. Fredholmness, range, and index of $S_b - \omega I$ on $B(0, 1)$ -/

section ForwardShiftFredholm

private lemma orthogonal_orthogonal_span_singleton
    {b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)} (v : DeBrangesRovnyakSpace b) :
    ((ℂ ∙ v)ᗮ)ᗮ = ℂ ∙ v := by
  have : CompleteSpace ↥(ℂ ∙ v) := FiniteDimensional.completeSpace ℂ (ℂ ∙ v)
  exact orthogonal_orthogonal (ℂ ∙ v)

/-- Left-inverse identity `diffQuotient b hb ω ∘L (forwardShift b hb hnon - ω • 1) = 1` for
`ω : ball 0 1`. -/
theorem diffQuotient_comp_forwardShift_sub_smul
    (b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (hb : b ∈ closedBall 0 1)
    (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) (ω : ball (0 : ℂ) 1) :
    diffQuotient b hb (ω : ℂ) ∘L
        (forwardShift b hb hnon -
          (ω : ℂ) • (1 : DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b)) =
      (1 : DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b) := by
  have hcomp : backwardShift b hb ∘L
      (forwardShift b hb hnon -
        (ω : ℂ) • (1 : DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b)) =
      (1 : DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b) -
        (ω : ℂ) • backwardShift b hb := by
    refine ContinuousLinearMap.ext fun f ↦ ?_
    simp only [comp_apply, sub_apply, smul_apply, one_apply_eq_self, map_sub, map_smul,
      backwardShift_forwardShift]
  rw [diffQuotient_def, comp_assoc, hcomp]
  exact Ring.inverse_mul_cancel _ (isUnit_one_sub_smul_backwardShift b hb ω.property)

/-- For every `ω : ball 0 1`, `forwardShift b hb hnon - ω • 1` has trivial kernel. -/
theorem ker_forwardShift_sub_smul_eq_bot
    (b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (hb : b ∈ closedBall 0 1)
    (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) (ω : ball (0 : ℂ) 1) :
    LinearMap.ker ((forwardShift b hb hnon -
        (ω : ℂ) • (1 : DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b)) :
      DeBrangesRovnyakSpace b →ₗ[ℂ] DeBrangesRovnyakSpace b) = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun f hf ↦ ?_
  have h0 : (forwardShift b hb hnon -
      (ω : ℂ) • (1 : DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b)) f = 0 := hf
  have h1 := DFunLike.congr_fun (diffQuotient_comp_forwardShift_sub_smul b hb hnon ω) f
  simpa only [comp_apply, h0, map_zero, one_apply_eq_self] using h1.symm

/-- **Hyperplane range of $S_b - \omega I$.** For non-extreme `b ∈ closedBall 0 1` and
`ω : ball 0 1`, `range (forwardShift b hb hnon - ω • 1) = (ℂ ∙ reproducingKernel b ω)ᗮ`. -/
theorem range_forwardShift_sub_smul_eq_orthogonal
    (b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (hb : b ∈ closedBall 0 1)
    (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) (ω : ball (0 : ℂ) 1) :
    LinearMap.range ((forwardShift b hb hnon -
        (ω : ℂ) • (1 : DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b)) :
      DeBrangesRovnyakSpace b →ₗ[ℂ] DeBrangesRovnyakSpace b) =
      (ℂ ∙ reproducingKernel b ω)ᗮ := by
  have hω_lt : ‖(ω : ℂ)‖ < 1 := mem_ball_zero_iff.mp ω.property
  have hdisk_Y (f : DeBrangesRovnyakSpace b) {z : ℂ} (hz : ‖z‖ < 1) :
      (forwardShift b hb hnon f).diskFunction z = z * f.diskFunction z := by
    rw [diskFunction_def, toHardy_forwardShift, ← analyticToeplitz_hInftyCoord,
      diskFunction_analyticToeplitz _ _ hz, evalHInftyDisc_hInftyCoord_of_mem
      (mem_ball_zero_iff.mpr hz), diskFunction_def]
  apply le_antisymm
  · rintro _ ⟨f, rfl⟩
    rw [mem_orthogonal_singleton_iff_inner_right]
    change ⟪reproducingKernel b ω, (forwardShift b hb hnon -
      (ω : ℂ) • (1 : DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b)) f⟫_ℂ = 0
    rw [inner_reproducingKernel, sub_apply, smul_apply, one_apply_eq_self,
      diskFunction_sub _ _ hω_lt, diskFunction_smul, hdisk_Y f hω_lt, sub_self]
  · intro g hg
    have hgω : g.diskFunction ω = 0 := by
      rw [← inner_reproducingKernel b ω g]
      exact mem_orthogonal_singleton_iff_inner_right.mp hg
    refine ⟨diffQuotient b hb (ω : ℂ) g, forall_diskFunction_eq_iff.mp fun z hz ↦ ?_⟩
    have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    change ((forwardShift b hb hnon -
      (ω : ℂ) • (1 : DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b))
      (diffQuotient b hb (ω : ℂ) g)).diskFunction z = g.diskFunction z
    rw [sub_apply, smul_apply, one_apply_eq_self, diskFunction_sub _ _ hz', diskFunction_smul,
      hdisk_Y _ hz', ← sub_mul, mul_sub_diskFunction_diffQuotient b hb ω.property g hz, hgω,
          sub_zero]

/-- Adjoint identity
`(forwardShift b hb hnon - ω • 1)† = (forwardShift b hb hnon)† - conj ω • 1`. -/
theorem adjoint_forwardShift_sub_smul
    (b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (hb : b ∈ closedBall 0 1)
    (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) (ω : ball (0 : ℂ) 1) :
    (forwardShift b hb hnon -
        (ω : ℂ) • (1 : DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b))† =
      (forwardShift b hb hnon)† -
        starRingEnd ℂ (ω : ℂ) • (1 : DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b) := by
  refine ((eq_adjoint_iff _ _).mpr fun f g ↦ ?_).symm
  simp only [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, adjoint_inner_left, starRingEnd_self_apply]

/-- **Eigenspace of $S_b^\dagger$ on $B(0, 1)$.** For non-extreme `b ∈ closedBall 0 1` and
`ω : ball 0 1`, `ker ((forwardShift b hb hnon)† - conj ω • 1) = ℂ ∙ reproducingKernel b ω`. -/
theorem ker_adjoint_forwardShift_sub_conj_smul
    (b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (hb : b ∈ closedBall 0 1)
    (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) (ω : ball (0 : ℂ) 1) :
    LinearMap.ker (((forwardShift b hb hnon)† -
        starRingEnd ℂ (ω : ℂ) • (1 : DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b)) :
      DeBrangesRovnyakSpace b →ₗ[ℂ] DeBrangesRovnyakSpace b) =
      ℂ ∙ reproducingKernel b ω := by
  have hadj := adjoint_forwardShift_sub_smul b hb hnon ω
  have hker :
      LinearMap.ker (((forwardShift b hb hnon)† -
          starRingEnd ℂ (ω : ℂ) • (1 : DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b)) :
        DeBrangesRovnyakSpace b →ₗ[ℂ] DeBrangesRovnyakSpace b) =
        ((forwardShift b hb hnon -
          (ω : ℂ) • (1 : DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b))†).ker := by
    ext f
    simp only [LinearMap.mem_ker, ← ContinuousLinearMap.toLinearMap_smul,
      ← ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.coe_coe, hadj]
  rw [hker, ← orthogonal_range]
  change (LinearMap.range ((forwardShift b hb hnon -
    (ω : ℂ) • (1 : DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b)) :
      DeBrangesRovnyakSpace b →ₗ[ℂ] DeBrangesRovnyakSpace b))ᗮ = _
  rw [range_forwardShift_sub_smul_eq_orthogonal b hb hnon ω, orthogonal_orthogonal_span_singleton]

private noncomputable def cokerForwardShiftSubSmulEquiv
    (b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (hb : b ∈ closedBall 0 1)
    (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) (ω : ball (0 : ℂ) 1) :
    (DeBrangesRovnyakSpace b ⧸
        LinearMap.range ((forwardShift b hb hnon -
            (ω : ℂ) • (1 : DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b)) :
          DeBrangesRovnyakSpace b →ₗ[ℂ] DeBrangesRovnyakSpace b)) ≃ₗ[ℂ]
      (ℂ ∙ reproducingKernel b ω) :=
  let K : Submodule ℂ (DeBrangesRovnyakSpace b) := (ℂ ∙ reproducingKernel b ω)ᗮ
  have : CompleteSpace ↥K := (Submodule.isClosed_orthogonal _).completeSpace_coe
  have : K.HasOrthogonalProjection := HasOrthogonalProjection.ofCompleteSpace K
  (Submodule.quotEquivOfEq (R := ℂ) _ _
      (range_forwardShift_sub_smul_eq_orthogonal b hb hnon ω)).trans
    (K.quotientEquivOrthogonal.toLinearEquiv.trans
      (LinearIsometryEquiv.ofEq _ _
        (orthogonal_orthogonal_span_singleton (reproducingKernel b ω))).toLinearEquiv)

/-- **Fredholmness of $S_b - \omega I$.** For non-extreme `b ∈ closedBall 0 1` and `ω : ball 0 1`,
`forwardShift b hb hnon - ω • 1` is Fredholm on `DeBrangesRovnyakSpace b`. -/
theorem isFredholm_forwardShift_sub_smul
    (b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (hb : b ∈ closedBall 0 1)
    (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) (ω : ball (0 : ℂ) 1) :
    (forwardShift b hb hnon -
      (ω : ℂ) • (1 : DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b)).IsFredholm := by
  have hker : FiniteDimensional ℂ
      (LinearMap.ker ((forwardShift b hb hnon -
          (ω : ℂ) • (1 : DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b)) :
        DeBrangesRovnyakSpace b →ₗ[ℂ] DeBrangesRovnyakSpace b)) := by
    rw [ker_forwardShift_sub_smul_eq_bot b hb hnon ω]
    infer_instance
  have hcoker : FiniteDimensional ℂ
      (DeBrangesRovnyakSpace b ⧸
        LinearMap.range ((forwardShift b hb hnon -
            (ω : ℂ) • (1 : DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b)) :
          DeBrangesRovnyakSpace b →ₗ[ℂ] DeBrangesRovnyakSpace b)) :=
    (cokerForwardShiftSubSmulEquiv b hb hnon ω).symm.finiteDimensional
  exact IsFredholm.of_finite_ker_coker _ hker hcoker

/-- **Fredholm Index of $S_b - \omega I$.** For non-extreme `b ∈ closedBall 0 1` and `ω : ball 0 1`,
`(forwardShift b hb hnon - ω • 1).index = -1`. -/
theorem index_forwardShift_sub_smul
    (b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (hb : b ∈ closedBall 0 1)
    (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) (ω : ball (0 : ℂ) 1) :
    (forwardShift b hb hnon -
      (ω : ℂ) • (1 : DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b)).index = -1 := by
  have hker_dim : Module.finrank ℂ
      ↥((forwardShift b hb hnon -
        (ω : ℂ) • (1 : DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b)).toLinearMap).ker =
      0 :=
    (LinearEquiv.finrank_eq
      (LinearEquiv.ofEq
        ((forwardShift b hb hnon -
          (ω : ℂ) • (1 : DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b)).toLinearMap).ker
        ⊥ (ker_forwardShift_sub_smul_eq_bot b hb hnon ω))).trans
      (finrank_bot ℂ (DeBrangesRovnyakSpace b))
  have hcoker_dim : Module.finrank ℂ
      (DeBrangesRovnyakSpace b ⧸
        ((forwardShift b hb hnon -
          (ω : ℂ) •
            (1 : DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b)).toLinearMap).range) =
      1 :=
    (LinearEquiv.finrank_eq (cokerForwardShiftSubSmulEquiv b hb hnon ω)).trans
      (finrank_span_singleton (reproducingKernel_ne_zero hb hnon ω))
  rw [index_eq_finrank_sub, hker_dim]
  exact congrArg (fun n : ℕ ↦ (0 : ℤ) - (n : ℤ)) hcoker_dim

end ForwardShiftFredholm

end DeBrangesRovnyakSpace

end DeBrangesRovnyak
