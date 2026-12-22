/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.WeightedBergmanComposition
public import PaperLib.Analysis.Complex.DiskSpace.WeightedBergmanProjection
public import PaperLib.Analysis.OperatorTheory.ComplexSymmetric.Conjugation

import Mathlib.Analysis.Complex.Liouville
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Weighted Composition-Differentiation Operators and Möbius Conjugations on $A_\beta^2(\mathbb{D})$

Constructs weighted composition-differentiation operators
$W_{u,\vartheta}^n(f) = u \cdot (f^{(n)} \circ \vartheta)$ on the Hilbert weighted Bergman space
`Complex.DiskWeightedBergmanSpace 2 β` ($\beta > -1$), proves their adjoint action on kernels
(`Complex.DiskWeightedBergmanSpace.adjoint_weightedCompDiffOp_reproducingKernel`),
constructs Zorboska's unitary Möbius weighted composition operators
`Complex.DiskWeightedBergmanSpace.moebiusWeightedCompUnitary` and the associated antiunitary maps
`Complex.DiskWeightedBergmanSpace.moebiusConjugation` ($J W_{u_\alpha, \vartheta_\alpha}$),
and characterizes when $J W_{u_\alpha, \vartheta_\alpha}$ is an involutive conjugation
(`Complex.DiskWeightedBergmanSpace.isConjugation_moebiusConjugation_iff`).

## Main declarations

* `Complex.DiskWeightedBergmanSpace.flipConjugation`,
  `Complex.DiskWeightedBergmanSpace.isConjugation_flipConjugation`:
  standard flip conjugation $(J f)(z) = \overline{f(\bar{z})}$ on $A_\beta^2(\mathbb{D})$.
* `Complex.DiskWeightedBergmanSpace.weightedCompDiffFun`,
  `Complex.DiskWeightedBergmanSpace.IsBoundedWeightedCompDiff`,
  `Complex.DiskWeightedBergmanSpace.weightedCompDiffOp`,
  `Complex.DiskWeightedBergmanSpace.weightedCompDiffOp_apply_of_mem`,
  `Complex.DiskWeightedBergmanSpace.isBoundedWeightedCompDiff_of_supNorm_lt_one`,
  `Complex.DiskWeightedBergmanSpace.isBoundedWeightedCompDiff_zero`,
  `Complex.DiskWeightedBergmanSpace.isBoundedWeightedCompDiff_of_const_symbol`,
  `Complex.DiskWeightedBergmanSpace.adjoint_weightedCompDiffOp_reproducingKernel`:
  bounded weighted composition-differentiation operators $W_{u,\vartheta}^n$, sufficient
  boundedness criteria, and the reproducing-kernel adjoint formula
  $(W_{u,\vartheta}^n)^* K_\xi = \overline{u(\xi)} K_{\vartheta(\xi)}^{(n)}$.
* `Complex.DiskWeightedBergmanSpace.moebiusWeight`,
  `Complex.DiskWeightedBergmanSpace.moebiusSymbol`,
  `Complex.DiskWeightedBergmanSpace.moebiusWeightedCompUnitary`,
  `Complex.DiskWeightedBergmanSpace.moebiusConjugation`,
  `Complex.DiskWeightedBergmanSpace.isConjugation_moebiusConjugation_iff`,
  `Complex.DiskWeightedBergmanSpace.moebiusConjugation_derivReproducingKernel`,
  `Complex.DiskWeightedBergmanSpace.weightedCompDiffOp_moebiusConjugation_reproducingKernel`:
  Zorboska's unitary weighted composition operators $W_{u_\alpha,\vartheta_\alpha}$ and the
  conjugations $J W_{u_\alpha,\vartheta_\alpha}$ together with their action on reproducing kernels.

## References

* Aakriti Sharma, *Complex symmetric generalized product type operators on weighted Bergman
  spaces*, arXiv:2606.25633 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter InnerProductSpace MeasureTheory Metric Set Topology
open PaperLib
open scoped ComplexConjugate ComplexInnerProductSpace ENNReal Real

namespace Complex

namespace DiskWeightedBergmanSpace

/-! ### Standard Flip Conjugation $J$ on $A_\beta^2(\mathbb{D})$ -/

section FlipConjugation

/-- Standard flip conjugation $(J f)(z) = \overline{f(\bar{z})}$ on
`DiskWeightedBergmanSpace 2 β`. -/
@[expose] def flipConjugation (β : ℝ) :
    DiskWeightedBergmanSpace 2 β ≃ₗᵢ⋆[ℂ] DiskWeightedBergmanSpace 2 β :=
  @conjInvolution 2 β ⟨by norm_num⟩

/-- Definitional expansion of `DiskWeightedBergmanSpace.flipConjugation`. -/
theorem flipConjugation_def (β : ℝ) (f : DiskWeightedBergmanSpace 2 β) (z : ℂ) :
    flipConjugation β f z = (ball (0 : ℂ) 1).indicator (fun w ↦ star (f (star w))) z :=
  rfl

/-- Evaluation of `flipConjugation β f` at an interior point `z ∈ Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
theorem flipConjugation_apply_of_mem (β : ℝ) (f : DiskWeightedBergmanSpace 2 β)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    flipConjugation β f z = star (f (star z)) := by
  rw [flipConjugation_def, indicator_of_mem hz]

/-- Outside `Metric.ball (0 : ℂ) 1`, `flipConjugation β f` vanishes. -/
@[grind =]
theorem flipConjugation_apply_of_notMem (β : ℝ) (f : DiskWeightedBergmanSpace 2 β)
    {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    flipConjugation β f z = 0 := by
  rw [flipConjugation_def, indicator_of_notMem hz]

/-- `flipConjugation β` equals its own inverse. -/
@[simp]
theorem flipConjugation_symm (β : ℝ) :
    (flipConjugation β).symm = flipConjugation β :=
  rfl

/-- `flipConjugation β` is an antiunitary conjugation on `DiskWeightedBergmanSpace 2 β`. -/
theorem isConjugation_flipConjugation (β : ℝ) :
    InnerProductSpace.IsConjugation (flipConjugation β) :=
  fun f ↦ (flipConjugation β).left_inv f

end FlipConjugation

/-! ### Weighted Composition-Differentiation Operators $W_{u,\vartheta}^n$ -/

section WeightedCompDiff

/-- Raw pointwise expression $u(z) f^{(n)}(\vartheta(z))$ for a weighted composition-differentiation
operator of order `n`. -/
@[expose] def weightedCompDiffFun (n : ℕ) (u ϑ f : ℂ → ℂ) : ℂ → ℂ :=
  fun z ↦ u z * iteratedDeriv n f (ϑ z)

/-- Definitional expansion of `DiskWeightedBergmanSpace.weightedCompDiffFun`. -/
theorem weightedCompDiffFun_def (n : ℕ) (u ϑ f : ℂ → ℂ) :
    weightedCompDiffFun n u ϑ f = fun z ↦ u z * iteratedDeriv n f (ϑ z) :=
  rfl

/-- Pointwise evaluation of `DiskWeightedBergmanSpace.weightedCompDiffFun`. -/
@[simp, grind =]
theorem weightedCompDiffFun_apply (n : ℕ) (u ϑ f : ℂ → ℂ) (z : ℂ) :
    weightedCompDiffFun n u ϑ f z = u z * iteratedDeriv n f (ϑ z) :=
  rfl

/-- Boundedness predicate on `DiskWeightedBergmanSpace 2 β` for the weighted
composition-differentiation operator $W_{u,\vartheta}^n(f) = u \cdot (f^{(n)} \circ \vartheta)$
induced by a holomorphic weight `u` and a holomorphic self-map `ϑ` of `Metric.ball (0 : ℂ) 1`. -/
@[expose] def IsBoundedWeightedCompDiff (β : ℝ) (n : ℕ) (u ϑ : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ u (ball (0 : ℂ) 1) ∧
  DifferentiableOn ℂ ϑ (ball (0 : ℂ) 1) ∧
  MapsTo ϑ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧
  ∃ C : ℝ, 0 ≤ C ∧ ∀ f : DiskWeightedBergmanSpace 2 β,
    MemLp (weightedCompDiffFun n u ϑ f) (ENNReal.ofReal 2) (weightedDiskAreaMeasure β) ∧
    eLpNorm (weightedCompDiffFun n u ϑ f) (ENNReal.ofReal 2) (weightedDiskAreaMeasure β) ≤
      ENNReal.ofReal (C * ‖f‖)

/-- Definitional expansion of `DiskWeightedBergmanSpace.IsBoundedWeightedCompDiff`. -/
theorem isBoundedWeightedCompDiff_def (β : ℝ) (n : ℕ) (u ϑ : ℂ → ℂ) :
    IsBoundedWeightedCompDiff β n u ϑ =
      (DifferentiableOn ℂ u (ball (0 : ℂ) 1) ∧
       DifferentiableOn ℂ ϑ (ball (0 : ℂ) 1) ∧
       MapsTo ϑ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧
       ∃ C : ℝ, 0 ≤ C ∧ ∀ f : DiskWeightedBergmanSpace 2 β,
         MemLp (weightedCompDiffFun n u ϑ f) (ENNReal.ofReal 2) (weightedDiskAreaMeasure β) ∧
         eLpNorm (weightedCompDiffFun n u ϑ f) (ENNReal.ofReal 2) (weightedDiskAreaMeasure β) ≤
           ENNReal.ofReal (C * ‖f‖)) :=
  rfl

/-- Holomorphicity of the weight `u` extracted from `IsBoundedWeightedCompDiff`. -/
theorem IsBoundedWeightedCompDiff.differentiableOn_weight {β : ℝ} {n : ℕ}
    {u ϑ : ℂ → ℂ} (hW : IsBoundedWeightedCompDiff β n u ϑ) :
    DifferentiableOn ℂ u (ball (0 : ℂ) 1) :=
  hW.1

/-- Holomorphicity of the symbol `ϑ` extracted from `IsBoundedWeightedCompDiff`. -/
theorem IsBoundedWeightedCompDiff.differentiableOn_symbol {β : ℝ} {n : ℕ}
    {u ϑ : ℂ → ℂ} (hW : IsBoundedWeightedCompDiff β n u ϑ) :
    DifferentiableOn ℂ ϑ (ball (0 : ℂ) 1) :=
  hW.2.1

/-- Self-map property of `ϑ` on `Metric.ball (0 : ℂ) 1` extracted from
`IsBoundedWeightedCompDiff`. -/
theorem IsBoundedWeightedCompDiff.mapsTo {β : ℝ} {n : ℕ} {u ϑ : ℂ → ℂ}
    (hW : IsBoundedWeightedCompDiff β n u ϑ) :
    MapsTo ϑ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
  hW.2.2.1

/-- `L^2`-membership of `weightedCompDiffFun n u ϑ f` for every `f : DiskWeightedBergmanSpace 2 β`
when `IsBoundedWeightedCompDiff β n u ϑ` holds. -/
theorem IsBoundedWeightedCompDiff.memLp {β : ℝ} {n : ℕ} {u ϑ : ℂ → ℂ}
    (hW : IsBoundedWeightedCompDiff β n u ϑ) (f : DiskWeightedBergmanSpace 2 β) :
    MemLp (weightedCompDiffFun n u ϑ f) (ENNReal.ofReal 2) (weightedDiskAreaMeasure β) :=
  (hW.2.2.2.choose_spec.2 f).1

/-- For any `f : DiskWeightedBergmanSpace p α` and `n : ℕ`, `iteratedDeriv n (f : ℂ → ℂ)` is
holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_iteratedDeriv_of_mem {p α : ℝ}
    (f : DiskWeightedBergmanSpace p α) (n : ℕ) :
    DifferentiableOn ℂ (iteratedDeriv n (f : ℂ → ℂ)) (ball (0 : ℂ) 1) := by
  induction n with
  | zero => simpa using f.differentiableOn
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv isOpen_ball

/-- For any `f : DiskWeightedBergmanSpace 2 β` and `IsBoundedWeightedCompDiff β n u ϑ`,
`weightedCompDiffFun n u ϑ f` is holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_weightedCompDiffFun {β : ℝ} {n : ℕ} {u ϑ : ℂ → ℂ}
    (hW : IsBoundedWeightedCompDiff β n u ϑ) (f : DiskWeightedBergmanSpace 2 β) :
    DifferentiableOn ℂ (weightedCompDiffFun n u ϑ f) (ball (0 : ℂ) 1) :=
  hW.differentiableOn_weight.mul
    ((differentiableOn_iteratedDeriv_of_mem f n).comp hW.differentiableOn_symbol hW.mapsTo)

private lemma iteratedDeriv_add_apply_of_mem {p α : ℝ}
    (f g : DiskWeightedBergmanSpace p α) (n : ℕ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    iteratedDeriv n ((f + g : DiskWeightedBergmanSpace p α) : ℂ → ℂ) w =
      iteratedDeriv n (f : ℂ → ℂ) w + iteratedDeriv n (g : ℂ → ℂ) w := by
  have hev : ((f + g : DiskWeightedBergmanSpace p α) : ℂ → ℂ) =ᶠ[𝓝 w]
      ((f : ℂ → ℂ) + (g : ℂ → ℂ)) :=
    Eventually.of_forall fun z ↦ rfl
  have hf_cd : ContDiffAt ℂ n (f : ℂ → ℂ) w :=
    (f.differentiableOn.analyticAt (isOpen_ball.mem_nhds hw)).contDiffAt.of_le le_top
  have hg_cd : ContDiffAt ℂ n (g : ℂ → ℂ) w :=
    (g.differentiableOn.analyticAt (isOpen_ball.mem_nhds hw)).contDiffAt.of_le le_top
  rw [hev.iteratedDeriv_eq n, iteratedDeriv_add hf_cd hg_cd]

private lemma iteratedDeriv_smul_apply_of_mem {p α : ℝ}
    (c : ℂ) (f : DiskWeightedBergmanSpace p α) (n : ℕ) {w : ℂ} (_hw : w ∈ ball (0 : ℂ) 1) :
    iteratedDeriv n ((c • f : DiskWeightedBergmanSpace p α) : ℂ → ℂ) w =
      c * iteratedDeriv n (f : ℂ → ℂ) w := by
  have hev : ((c • f : DiskWeightedBergmanSpace p α) : ℂ → ℂ) =ᶠ[𝓝 w]
      fun z ↦ c * (f : ℂ → ℂ) z :=
    Eventually.of_forall fun z ↦ rfl
  rw [hev.iteratedDeriv_eq n, iteratedDeriv_const_mul_field]

/-- The bounded weighted composition-differentiation operator
$W_{u,\vartheta}^n : A_\beta^2(\mathbb{D}) \to A_\beta^2(\mathbb{D})$ given by
$(W_{u,\vartheta}^n f)(z) = u(z) f^{(n)}(\vartheta(z))$ for $z \in \mathbb{D}$. -/
@[expose] def weightedCompDiffOp (β : ℝ) (n : ℕ) {u ϑ : ℂ → ℂ}
    (hW : IsBoundedWeightedCompDiff β n u ϑ) :
    DiskWeightedBergmanSpace 2 β →L[ℂ] DiskWeightedBergmanSpace 2 β :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ mkOfDifferentiableOn 2 β (weightedCompDiffFun n u ϑ f)
        (differentiableOn_weightedCompDiffFun hW f) (hW.memLp f)
      map_add' := fun f g ↦ ext fun z hz ↦ by
        rw [add_apply, mkOfDifferentiableOn_apply_of_mem 2 β _ _ _ hz,
          mkOfDifferentiableOn_apply_of_mem 2 β _ _ _ hz,
          mkOfDifferentiableOn_apply_of_mem 2 β _ _ _ hz,
          weightedCompDiffFun_apply, weightedCompDiffFun_apply, weightedCompDiffFun_apply,
          iteratedDeriv_add_apply_of_mem f g n (hW.mapsTo hz), mul_add]
      map_smul' := fun c f ↦ ext fun z hz ↦ by
        rw [RingHom.id_apply, smul_apply, mkOfDifferentiableOn_apply_of_mem 2 β _ _ _ hz,
          mkOfDifferentiableOn_apply_of_mem 2 β _ _ _ hz,
          weightedCompDiffFun_apply, weightedCompDiffFun_apply,
          iteratedDeriv_smul_apply_of_mem c f n (hW.mapsTo hz)]
        ring }
    hW.2.2.2.choose
    (fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hC_nn : 0 ≤ hW.2.2.2.choose := hW.2.2.2.choose_spec.1
      let g_elt : DiskWeightedBergmanSpace 2 β :=
        mkOfDifferentiableOn 2 β (weightedCompDiffFun n u ϑ f)
          (differentiableOn_weightedCompDiffFun hW f) (hW.memLp f)
      have heLp_eq : eLpNorm (g_elt : ℂ → ℂ) (ENNReal.ofReal 2) (weightedDiskAreaMeasure β) =
          eLpNorm (weightedCompDiffFun n u ϑ f) (ENNReal.ofReal 2) (weightedDiskAreaMeasure β) :=
        eLpNorm_congr_ae ((ae_mem_ball_weightedDiskAreaMeasure β).mono fun z hz ↦ by
          simp [g_elt, hz])
      rw [norm_eq_eLpNorm, heLp_eq]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hW.2.2.2.choose_spec.2 f).2).trans_eq
        (ENNReal.toReal_ofReal (mul_nonneg hC_nn (norm_nonneg f))))

/-- Definitional expansion of `DiskWeightedBergmanSpace.weightedCompDiffOp`. -/
theorem weightedCompDiffOp_def (β : ℝ) (n : ℕ) {u ϑ : ℂ → ℂ}
    (hW : IsBoundedWeightedCompDiff β n u ϑ) (f : DiskWeightedBergmanSpace 2 β) :
    weightedCompDiffOp β n hW f =
      mkOfDifferentiableOn 2 β (weightedCompDiffFun n u ϑ f)
        (differentiableOn_weightedCompDiffFun hW f) (hW.memLp f) :=
  rfl

/-- Evaluation of `weightedCompDiffOp β n hW f` at an interior point
`z ∈ Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
theorem weightedCompDiffOp_apply_of_mem (β : ℝ) (n : ℕ) {u ϑ : ℂ → ℂ}
    (hW : IsBoundedWeightedCompDiff β n u ϑ) (f : DiskWeightedBergmanSpace 2 β)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    weightedCompDiffOp β n hW f z = u z * iteratedDeriv n f (ϑ z) := by
  rw [weightedCompDiffOp_def, mkOfDifferentiableOn_apply_of_mem 2 β _ _ _ hz,
    weightedCompDiffFun_apply]

/-- Outside `Metric.ball (0 : ℂ) 1`, `weightedCompDiffOp β n hW f` vanishes. -/
@[grind =]
theorem weightedCompDiffOp_apply_of_notMem (β : ℝ) (n : ℕ) {u ϑ : ℂ → ℂ}
    (hW : IsBoundedWeightedCompDiff β n u ϑ) (f : DiskWeightedBergmanSpace 2 β)
    {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    weightedCompDiffOp β n hW f z = 0 := by
  rw [weightedCompDiffOp_def, mkOfDifferentiableOn_apply_of_notMem 2 β _ _ _ hz]

/-- Extensionality for `weightedCompDiffOp` when the weights and symbols agree on
`Metric.ball (0 : ℂ) 1`. -/
theorem weightedCompDiffOp_ext {β : ℝ} {n : ℕ} {u₁ ϑ₁ u₂ ϑ₂ : ℂ → ℂ}
    (hW₁ : IsBoundedWeightedCompDiff β n u₁ ϑ₁) (hW₂ : IsBoundedWeightedCompDiff β n u₂ ϑ₂)
    (hu : ∀ z ∈ ball (0 : ℂ) 1, u₁ z = u₂ z) (hϑ : ∀ z ∈ ball (0 : ℂ) 1, ϑ₁ z = ϑ₂ z) :
    weightedCompDiffOp β n hW₁ = weightedCompDiffOp β n hW₂ := by
  ext f z hz
  rw [weightedCompDiffOp_apply_of_mem β n hW₁ f hz, weightedCompDiffOp_apply_of_mem β n hW₂ f hz,
    hu z hz, hϑ z hz]

/-- **Adjoint action on reproducing kernels**: if $W_{u,\vartheta}^n$ is bounded on
`DiskWeightedBergmanSpace 2 β`, then for every $\xi \in \mathbb{D}$,
$$(W_{u,\vartheta}^n)^* K_\xi = \overline{u(\xi)}\, K_{\vartheta(\xi)}^{(n)}.$$ -/
theorem adjoint_weightedCompDiffOp_reproducingKernel {β : ℝ} [Fact (-1 < β)] {n : ℕ}
    {u ϑ : ℂ → ℂ} (hW : IsBoundedWeightedCompDiff β n u ϑ)
    {ξ : ℂ} (hξ : ξ ∈ ball (0 : ℂ) 1) :
    (weightedCompDiffOp β n hW).adjoint (reproducingKernel β ξ hξ) =
      star (u ξ) • derivReproducingKernel β n (ϑ ξ) (hW.mapsTo hξ) := by
  refine ext_inner_right ℂ fun f ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_reproducingKernel hξ,
    weightedCompDiffOp_apply_of_mem β n hW f hξ, inner_smul_left,
    inner_derivReproducingKernel n (hW.mapsTo hξ) f, starRingEnd_apply, star_star]

end WeightedCompDiff

/-! ### Boundedness Criteria for $W_{u,\vartheta}^n$ -/

section BoundednessCriteria

/-- **Boundedness criterion for strictly contractive symbols**: if `u` is holomorphic and bounded
on `Metric.ball (0 : ℂ) 1` and `ϑ` maps `Metric.ball (0 : ℂ) 1` into `closedBall (0 : ℂ) r` with
`r < 1`, then $W_{u,\vartheta}^n$ is bounded on `DiskWeightedBergmanSpace 2 β`. -/
theorem isBoundedWeightedCompDiff_of_supNorm_lt_one (β : ℝ) [Fact (-1 < β)] (n : ℕ)
    {u ϑ : ℂ → ℂ} (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1))
    (hϑ : DifferentiableOn ℂ ϑ (ball (0 : ℂ) 1)) {r M : ℝ} (hr1 : r < 1)
    (hϑ_rad : ∀ z ∈ ball (0 : ℂ) 1, ‖ϑ z‖ ≤ r) (hM : ∀ z ∈ ball (0 : ℂ) 1, ‖u z‖ ≤ M) :
    IsBoundedWeightedCompDiff β n u ϑ := by
  have hmaps : MapsTo ϑ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun z hz ↦
    mem_ball_zero_iff.mpr ((hϑ_rad z hz).trans_lt hr1)
  refine ⟨hu, hϑ, hmaps, ?_⟩
  let r₀ : ℝ := max r 0
  have hr₀_nn : 0 ≤ r₀ := le_max_right r 0
  have hr₀_lt : r₀ < 1 := max_lt hr1 zero_lt_one
  let R : ℝ := (1 - r₀) / 2
  have hR_pos : 0 < R := by dsimp only [R]; linarith
  let ρ : ℝ := (1 + r₀) / 2
  have hρ_lt : ρ < 1 := by dsimp only [ρ]; linarith
  have h1ρ : 0 < 1 - ρ ^ 2 := by dsimp only [ρ]; nlinarith
  have hβ1 : 0 < β + 1 := by linarith [(Fact.out : -1 < β)]
  let C_eval : ℝ := (β + 1) ^ (1 / (2 : ℝ)) * (1 - ρ ^ 2) ^ (-((β + 2) / 2))
  have hC_eval_nn : 0 ≤ C_eval :=
    mul_nonneg (Real.rpow_nonneg hβ1.le _) (Real.rpow_nonneg h1ρ.le _)
  let M₀ : ℝ := max M 0
  let K_bnd : ℝ := M₀ * (n.factorial * C_eval / R ^ n)
  have hK_nn : 0 ≤ K_bnd := by dsimp only [K_bnd, M₀]; positivity
  refine ⟨K_bnd * ‖monomial 2 β 0‖, mul_nonneg hK_nn (norm_nonneg _), fun f ↦ ?_⟩
  have hpt : ∀ z ∈ ball (0 : ℂ) 1, ‖weightedCompDiffFun n u ϑ f z‖ ≤ K_bnd * ‖f‖ := fun z hz ↦ by
    have hball_sub : ball (ϑ z) R ⊆ ball (0 : ℂ) 1 := by
      intro ζ hζ
      rw [mem_ball_zero_iff]
      have h1 : ‖ζ - ϑ z‖ < R := mem_ball_iff_norm.mp hζ
      have h2 : ‖ϑ z‖ ≤ r₀ := (hϑ_rad z hz).trans (le_max_left r 0)
      calc ‖ζ‖ = ‖(ζ - ϑ z) + ϑ z‖ := by ring_nf
        _ ≤ ‖ζ - ϑ z‖ + ‖ϑ z‖ := norm_add_le _ _
        _ < R + r₀ := add_lt_add_of_lt_of_le h1 h2
        _ = ρ := by dsimp only [R, ρ]; ring
        _ < 1 := hρ_lt
    have hcl_sub : closedBall (ϑ z) R ⊆ ball (0 : ℂ) 1 := by
      intro ζ hζ
      rw [mem_ball_zero_iff]
      have h1 : ‖ζ - ϑ z‖ ≤ R := mem_closedBall_iff_norm.mp hζ
      have h2 : ‖ϑ z‖ ≤ r₀ := (hϑ_rad z hz).trans (le_max_left r 0)
      calc ‖ζ‖ = ‖(ζ - ϑ z) + ϑ z‖ := by ring_nf
        _ ≤ ‖ζ - ϑ z‖ + ‖ϑ z‖ := norm_add_le _ _
        _ ≤ R + r₀ := add_le_add h1 h2
        _ = ρ := by dsimp only [R, ρ]; ring
        _ < 1 := hρ_lt
    have hfcl : DiffContOnCl ℂ (f : ℂ → ℂ) (ball (ϑ z) R) :=
      ⟨f.differentiableOn.mono hball_sub,
        f.differentiableOn.continuousOn.mono (closure_ball_subset_closedBall.trans hcl_sub)⟩
    have hsphere_bnd : ∀ ζ ∈ sphere (ϑ z) R, ‖f ζ‖ ≤ C_eval * ‖f‖ := fun ζ hζ ↦ by
      have hζ_ball : ζ ∈ ball (0 : ℂ) 1 := hcl_sub (sphere_subset_closedBall hζ)
      have hζ_norm : ‖ζ‖ ≤ ρ := by
        have h1 : ‖ζ - ϑ z‖ = R := mem_sphere_iff_norm.mp hζ
        have h2 : ‖ϑ z‖ ≤ r₀ := (hϑ_rad z hz).trans (le_max_left r 0)
        calc ‖ζ‖ = ‖(ζ - ϑ z) + ϑ z‖ := by ring_nf
          _ ≤ ‖ζ - ϑ z‖ + ‖ϑ z‖ := norm_add_le _ _
          _ ≤ R + r₀ := add_le_add h1.le h2
          _ = ρ := by dsimp only [R, ρ]; ring
      have : Fact (1 ≤ (2 : ℝ)) := ⟨by norm_num⟩
      have hev := (evalCLM 2 β ζ hζ_ball).le_opNorm f
      rw [evalCLM_apply] at hev
      have hop := norm_evalCLM_le (p := 2) (α := β) ζ hζ_ball
      have hrpow : (1 - ‖ζ‖ ^ 2) ^ (-((β + 2) / 2)) ≤ (1 - ρ ^ 2) ^ (-((β + 2) / 2)) :=
        Real.rpow_le_rpow_of_nonpos h1ρ (by nlinarith [norm_nonneg ζ]) (by linarith)
      have hop2 : ‖evalCLM 2 β ζ hζ_ball‖ ≤ C_eval :=
        hop.trans (mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg hβ1.le _))
      exact hev.trans (mul_le_mul_of_nonneg_right hop2 (norm_nonneg f))
    have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR_pos hfcl
      hsphere_bnd
    have hu_le : ‖u z‖ ≤ M₀ := (hM z hz).trans (le_max_left M 0)
    rw [weightedCompDiffFun_apply, norm_mul]
    calc ‖u z‖ * ‖iteratedDeriv n (f : ℂ → ℂ) (ϑ z)‖
        ≤ M₀ * (n.factorial * (C_eval * ‖f‖) / R ^ n) :=
          mul_le_mul hu_le hcauchy (norm_nonneg _) (le_max_right M 0)
      _ = K_bnd * ‖f‖ := by dsimp only [K_bnd]; ring
  have hmeas : AEStronglyMeasurable (weightedCompDiffFun n u ϑ f) (weightedDiskAreaMeasure β) :=
    aestronglyMeasurable_weightedDiskAreaMeasure_of_continuousOn
      ((hu.mul ((differentiableOn_iteratedDeriv_of_mem f n).comp hϑ hmaps)).continuousOn)
  have hmemLp : MemLp (weightedCompDiffFun n u ϑ f) (ENNReal.ofReal 2)
      (weightedDiskAreaMeasure β) :=
    MemLp.of_bound hmeas (K_bnd * ‖f‖)
      ((ae_mem_ball_weightedDiskAreaMeasure β).mono fun z hz ↦ hpt z hz)
  refine ⟨hmemLp, ?_⟩
  let b_fun : ℂ → ℂ := (((K_bnd * ‖f‖ : ℝ) : ℂ)) • (monomial 2 β 0 : ℂ → ℂ)
  have hnn : 0 ≤ K_bnd * ‖f‖ := mul_nonneg hK_nn (norm_nonneg f)
  have hb_memLp : MemLp b_fun (ENNReal.ofReal 2) (weightedDiskAreaMeasure β) :=
    (monomial 2 β 0).memLp.const_smul (((K_bnd * ‖f‖ : ℝ) : ℂ))
  have hmono : eLpNorm (weightedCompDiffFun n u ϑ f) (ENNReal.ofReal 2)
      (weightedDiskAreaMeasure β) ≤
      eLpNorm b_fun (ENNReal.ofReal 2) (weightedDiskAreaMeasure β) := by
    refine eLpNorm_mono_ae hmeas
      ((ae_mem_ball_weightedDiskAreaMeasure β).mono fun z hz ↦ ?_)
    dsimp only [b_fun]
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, monomial_apply_of_mem 2 β 0 hz, pow_zero,
      norm_one, mul_one, Complex.norm_of_nonneg hnn]
    exact hpt z hz
  have hb_eq : eLpNorm b_fun (ENNReal.ofReal 2) (weightedDiskAreaMeasure β) =
      ENNReal.ofReal (K_bnd * ‖monomial 2 β 0‖ * ‖f‖) := by
    have hsmul : eLpNorm ((((K_bnd * ‖f‖ : ℝ) : ℂ)) • (monomial 2 β 0 : ℂ → ℂ))
        (ENNReal.ofReal 2) (weightedDiskAreaMeasure β) =
        ‖(((K_bnd * ‖f‖ : ℝ) : ℂ))‖ₑ *
          eLpNorm (monomial 2 β 0 : ℂ → ℂ) (ENNReal.ofReal 2) (weightedDiskAreaMeasure β) :=
      eLpNorm_const_smul _ _ _ _
    have heLp_mon : eLpNorm (monomial 2 β 0 : ℂ → ℂ) (ENNReal.ofReal 2)
        (weightedDiskAreaMeasure β) = ENNReal.ofReal ‖monomial 2 β 0‖ := by
      rw [← ENNReal.ofReal_toReal (monomial 2 β 0).memLp.eLpNorm_ne_top,
        ← norm_eq_eLpNorm (monomial 2 β 0)]
    rw [show b_fun = (((K_bnd * ‖f‖ : ℝ) : ℂ)) • (monomial 2 β 0 : ℂ → ℂ) from rfl, hsmul,
      heLp_mon, ← ofReal_norm, Complex.norm_of_nonneg hnn, ← ENNReal.ofReal_mul hnn]
    congr 1; ring
  exact hmono.trans_eq hb_eq

/-- The zero weight `u = 0` always induces a bounded weighted composition-differentiation
operator $W_{0,\vartheta}^n = 0$ for any holomorphic self-map `ϑ` of `Metric.ball (0 : ℂ) 1`. -/
theorem isBoundedWeightedCompDiff_zero (β : ℝ) (n : ℕ) {ϑ : ℂ → ℂ}
    (hϑ : DifferentiableOn ℂ ϑ (ball (0 : ℂ) 1))
    (hmaps : MapsTo ϑ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    IsBoundedWeightedCompDiff β n 0 ϑ := by
  refine ⟨differentiableOn_const 0, hϑ, hmaps, 0, le_rfl, fun f ↦ ?_⟩
  have hzero : weightedCompDiffFun n 0 ϑ f = 0 := by ext z; simp
  rw [hzero, eLpNorm_zero]
  exact ⟨MemLp.zero, by simp⟩

/-- When `u = 0`, `weightedCompDiffOp` is the zero operator. -/
@[simp]
theorem weightedCompDiffOp_zero_weight (β : ℝ) (n : ℕ) {ϑ : ℂ → ℂ}
    (hW : IsBoundedWeightedCompDiff β n 0 ϑ) :
    weightedCompDiffOp β n hW = 0 := by
  ext f z hz
  simp [weightedCompDiffOp_apply_of_mem β n hW f hz]

/-- Every $u \in A_\beta^2(\mathbb{D})$ paired with a constant symbol $\vartheta(z) \equiv w_0 \in
\mathbb{D}$ defines a bounded rank-one weighted composition-differentiation operator
$W_{u, w_0}^n(f) = f^{(n)}(w_0)\, u = \langle K_{w_0}^{(n)}, f \rangle u$. -/
theorem isBoundedWeightedCompDiff_of_const_symbol (β : ℝ) [Fact (-1 < β)] (n : ℕ)
    {u : ℂ → ℂ} (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1))
    (hu_mem : MemLp u (ENNReal.ofReal 2) (weightedDiskAreaMeasure β))
    {w₀ : ℂ} (hw₀ : w₀ ∈ ball (0 : ℂ) 1) :
    IsBoundedWeightedCompDiff β n u (fun _ ↦ w₀) := by
  refine ⟨hu, differentiableOn_const w₀, fun _ _ ↦ hw₀,
    ‖derivReproducingKernel β n w₀ hw₀‖ * ‖mkOfDifferentiableOn 2 β u hu hu_mem‖,
    mul_nonneg (norm_nonneg _) (norm_nonneg _), fun f ↦ ?_⟩
  let u_elt : DiskWeightedBergmanSpace 2 β := mkOfDifferentiableOn 2 β u hu hu_mem
  have hfun : weightedCompDiffFun n u (fun _ ↦ w₀) f =
      (iteratedDeriv n (f : ℂ → ℂ) w₀) • u := by
    ext z; simp [mul_comm]
  have hu_ae : u =ᵐ[weightedDiskAreaMeasure β] (u_elt : ℂ → ℂ) :=
    (ae_mem_ball_weightedDiskAreaMeasure β).mono fun z hz ↦
      (mkOfDifferentiableOn_apply_of_mem 2 β u hu hu_mem hz).symm
  have hmem : MemLp (weightedCompDiffFun n u (fun _ ↦ w₀) f) (ENNReal.ofReal 2)
      (weightedDiskAreaMeasure β) := by
    rw [hfun]
    exact hu_mem.const_smul (iteratedDeriv n (f : ℂ → ℂ) w₀)
  have heLp_u : eLpNorm (u_elt : ℂ → ℂ) (ENNReal.ofReal 2) (weightedDiskAreaMeasure β) =
      ENNReal.ofReal ‖u_elt‖ := by
    rw [← ENNReal.ofReal_toReal u_elt.memLp.eLpNorm_ne_top, ← norm_eq_eLpNorm u_elt]
  refine ⟨hmem, ?_⟩
  rw [hfun, eLpNorm_const_smul, eLpNorm_congr_ae hu_ae, heLp_u,
    ← inner_derivReproducingKernel n hw₀ f, ← ofReal_norm,
    ← ENNReal.ofReal_mul (norm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ‖⟪derivReproducingKernel β n w₀ hw₀, f⟫_ℂ‖ * ‖u_elt‖
      ≤ (‖derivReproducingKernel β n w₀ hw₀‖ * ‖f‖) * ‖u_elt‖ :=
        mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)
    _ = ‖derivReproducingKernel β n w₀ hw₀‖ * ‖u_elt‖ * ‖f‖ := by ring

/-- When $\vartheta(z) \equiv w_0 \in \mathbb{D}$ is constant, `weightedCompDiffOp` equals the
rank-one operator `InnerProductSpace.rankOne ℂ u_elt (derivReproducingKernel β n w₀ hw₀)`. -/
theorem weightedCompDiffOp_const_symbol_eq_rankOneOp {β : ℝ} [Fact (-1 < β)] {n : ℕ}
    {u : ℂ → ℂ} {w₀ : ℂ} (hw₀ : w₀ ∈ ball (0 : ℂ) 1)
    (hW : IsBoundedWeightedCompDiff β n u (fun _ ↦ w₀))
    (hu_mem : MemLp u (ENNReal.ofReal 2) (weightedDiskAreaMeasure β)) :
    weightedCompDiffOp β n hW =
      _root_.InnerProductSpace.rankOne ℂ
        (mkOfDifferentiableOn 2 β u hW.differentiableOn_weight hu_mem)
        (derivReproducingKernel β n w₀ hw₀) := by
  ext f z hz
  rw [weightedCompDiffOp_apply_of_mem β n hW f hz, _root_.InnerProductSpace.rankOne_apply,
    smul_apply, mkOfDifferentiableOn_apply_of_mem 2 β _ _ _ hz,
    inner_derivReproducingKernel n hw₀ f, mul_comm]

end BoundednessCriteria

/-! ### Zorboska Unitary Weighted Composition Operators and Möbius Conjugations -/

section MoebiusConjugation

/-- Weight function
$u_{\alpha,\lambda}(z) = \lambda (1 - |\alpha|^2)^{(\beta + 2)/2}
(1 - \bar{\alpha} z)^{-(\beta + 2)}$ for $\alpha \in \mathbb{D}$, $|\lambda| = 1$. -/
@[expose] def moebiusWeight (β : ℝ) (α lam z : ℂ) : ℂ :=
  lam * (((1 - ‖α‖ ^ 2) ^ ((β + 2) / 2) : ℝ) : ℂ) * (1 - star α * z) ^ (-(β + 2 : ℂ))

/-- Definitional expansion of `DiskWeightedBergmanSpace.moebiusWeight`. -/
theorem moebiusWeight_def (β : ℝ) (α lam z : ℂ) :
    moebiusWeight β α lam z =
      lam * (((1 - ‖α‖ ^ 2) ^ ((β + 2) / 2) : ℝ) : ℂ) * (1 - star α * z) ^ (-(β + 2 : ℂ)) :=
  rfl

/-- Möbius self-map symbol
$\vartheta_{\alpha,\kappa}(z) = \kappa \frac{\alpha - z}{1 - \bar{\alpha} z}$ for
$\alpha \in \mathbb{D}$, $|\kappa| = 1$. -/
@[expose] def moebiusSymbol (α kappa z : ℂ) : ℂ :=
  kappa * ((α - z) / (1 - star α * z))

/-- Definitional expansion of `DiskWeightedBergmanSpace.moebiusSymbol`. -/
theorem moebiusSymbol_def (α kappa z : ℂ) :
    moebiusSymbol α kappa z = kappa * ((α - z) / (1 - star α * z)) :=
  rfl

private lemma one_sub_star_mul_mem_slitPlane {a z : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (hz : z ∈ ball (0 : ℂ) 1) : 1 - star a * z ∈ slitPlane :=
  one_sub_mul_mem_slitPlane_of_norm_lt_one (by
    rw [norm_mul, norm_star]
    exact (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hz).le (norm_nonneg a)).trans_lt
      ((mul_one ‖a‖).trans_lt (mem_ball_zero_iff.mp ha)))

private lemma one_sub_star_mul_ne_zero {a z : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (hz : z ∈ ball (0 : ℂ) 1) : 1 - star a * z ≠ 0 :=
  slitPlane_ne_zero (one_sub_star_mul_mem_slitPlane ha hz)

private lemma mul_cpow_of_re_pos {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) (s : ℂ) :
    (a * b) ^ s = a ^ s * b ^ s := by
  have ha_ne : a ≠ 0 := fun h ↦ by simp [h] at ha
  have hb_ne : b ≠ 0 := fun h ↦ by simp [h] at hb
  have ha_arg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl ha))
  have hb_arg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hb))
  have hlog : Complex.log (a * b) = Complex.log a + Complex.log b :=
    Complex.log_mul ha_ne hb_ne ⟨by linarith, by linarith⟩
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero ha_ne hb_ne),
    Complex.cpow_def_of_ne_zero ha_ne, Complex.cpow_def_of_ne_zero hb_ne,
    hlog, add_mul, Complex.exp_add]

private lemma div_cpow_of_re_pos {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) (s : ℂ) :
    (a / b) ^ s = a ^ s / b ^ s := by
  have hbinv_re : 0 < (b⁻¹).re := by
    rw [Complex.inv_re]
    exact div_pos hb (Complex.normSq_pos.mpr fun h ↦ by simp [h] at hb)
  have hb_arg : b.arg ≠ Real.pi := fun h ↦ by linarith [(Complex.arg_eq_pi_iff.mp h).1]
  rw [div_eq_mul_inv, mul_cpow_of_re_pos ha hbinv_re, Complex.inv_cpow b s hb_arg, div_eq_mul_inv]

private lemma one_sub_norm_moebius_sq {a z : ℂ} (hden : 1 - (starRingEnd ℂ) a * z ≠ 0) :
    1 - ‖(z - a) / (1 - (starRingEnd ℂ) a * z)‖ ^ 2 =
      (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - (starRingEnd ℂ) a * z‖ ^ 2 := by
  have hden_pos : 0 < ‖1 - (starRingEnd ℂ) a * z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hden)
  rw [norm_div, div_pow, one_sub_div hden_pos.ne']
  congr 1
  have hA : ((‖1 - (starRingEnd ℂ) a * z‖ : ℂ) ^ 2) =
      (1 - (starRingEnd ℂ) a * z) * (1 - a * (starRingEnd ℂ) z) := by
    rw [← Complex.conj_mul']
    simp only [map_sub, map_one, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  have hB : ((‖z - a‖ : ℂ) ^ 2) = (z - a) * ((starRingEnd ℂ) z - (starRingEnd ℂ) a) := by
    rw [← Complex.conj_mul']
    simp only [map_sub]
    ring
  have haa : ((‖a‖ : ℂ) ^ 2) = (starRingEnd ℂ) a * a := (Complex.conj_mul' a).symm
  have hzz : ((‖z‖ : ℂ) ^ 2) = (starRingEnd ℂ) z * z := (Complex.conj_mul' z).symm
  apply Complex.ofReal_inj.mp
  push_cast
  rw [hA, hB, haa, hzz]
  ring

/-- Nonvanishing of `moebiusWeight β α lam z` on `Metric.ball (0 : ℂ) 1` whenever
`α ∈ Metric.ball (0 : ℂ) 1` and `lam ≠ 0`. -/
theorem moebiusWeight_ne_zero (β : ℝ) {α lam z : ℂ} (hα : α ∈ ball (0 : ℂ) 1)
    (hlam : lam ≠ 0) (hz : z ∈ ball (0 : ℂ) 1) :
    moebiusWeight β α lam z ≠ 0 := by
  have h1α : 0 < 1 - ‖α‖ ^ 2 := by have := mem_ball_zero_iff.mp hα; nlinarith [norm_nonneg α]
  have hrpow_ne : (((1 - ‖α‖ ^ 2) ^ ((β + 2) / 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos h1α _).ne'
  have hcpow_ne : (1 - star α * z) ^ (-(β + 2 : ℂ)) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (one_sub_star_mul_ne_zero hα hz))
  exact mul_ne_zero (mul_ne_zero hlam hrpow_ne) hcpow_ne

/-- Holomorphicity of `moebiusWeight β α lam` on `Metric.ball (0 : ℂ) 1` for
`α ∈ Metric.ball (0 : ℂ) 1`. -/
theorem moebiusWeight_differentiableOn (β : ℝ) {α : ℂ} (hα : α ∈ ball (0 : ℂ) 1) (lam : ℂ) :
    DifferentiableOn ℂ (moebiusWeight β α lam) (ball (0 : ℂ) 1) := fun z hz ↦ by
  have hcpow : DifferentiableAt ℂ (fun u : ℂ ↦ (1 - star α * u) ^ (-(β + 2 : ℂ))) z :=
    (((differentiableAt_const (1 : ℂ)).sub
      ((differentiableAt_const (star α)).mul differentiableAt_id)).cpow_const
      (one_sub_star_mul_mem_slitPlane hα hz))
  exact ((differentiableAt_const _).mul hcpow).differentiableWithinAt

/-- Holomorphicity of `moebiusSymbol α kappa` on `Metric.ball (0 : ℂ) 1` for
`α ∈ Metric.ball (0 : ℂ) 1`. -/
theorem moebiusSymbol_differentiableOn {α : ℂ} (hα : α ∈ ball (0 : ℂ) 1) (kappa : ℂ) :
    DifferentiableOn ℂ (moebiusSymbol α kappa) (ball (0 : ℂ) 1) := fun z hz ↦ by
  have hnum : DifferentiableAt ℂ (fun u : ℂ ↦ α - u) z :=
    (differentiableAt_const α).sub differentiableAt_id
  have hden : DifferentiableAt ℂ (fun u : ℂ ↦ 1 - star α * u) z :=
    (differentiableAt_const (1 : ℂ)).sub ((differentiableAt_const (star α)).mul differentiableAt_id)
  exact ((differentiableAt_const kappa).mul
    (hnum.div hden (one_sub_star_mul_ne_zero hα hz))).differentiableWithinAt

/-- `moebiusSymbol α kappa` maps `Metric.ball (0 : ℂ) 1` into `Metric.ball (0 : ℂ) 1` for
`α ∈ Metric.ball (0 : ℂ) 1` and `‖kappa‖ = 1`. -/
theorem moebiusSymbol_mapsTo_ball {α kappa : ℂ} (hα : α ∈ ball (0 : ℂ) 1) (hkappa : ‖kappa‖ = 1) :
    MapsTo (moebiusSymbol α kappa) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  intro z hz
  have hphi := TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one
    (mem_ball_zero_iff.mp hα) hz
  rw [mem_ball_zero_iff] at hphi ⊢
  rw [moebiusSymbol_def, norm_mul, hkappa, one_mul,
    show (α - z) / (1 - star α * z) = -((z - α) / (1 - (starRingEnd ℂ) α * z)) by
      rw [Complex.star_def]; ring,
    norm_neg]
  exact hphi

private lemma norm_moebiusSymbol_sq {α kappa z : ℂ} (hkappa : ‖kappa‖ = 1) :
    ‖moebiusSymbol α kappa z‖ ^ 2 = ‖(z - α) / (1 - (starRingEnd ℂ) α * z)‖ ^ 2 := by
  rw [moebiusSymbol_def, norm_mul, hkappa, one_mul,
    show (α - z) / (1 - star α * z) = -((z - α) / (1 - (starRingEnd ℂ) α * z)) by
      rw [Complex.star_def]; ring,
    norm_neg]

private lemma moebiusSymbol_bijOn {α kappa : ℂ} (hα : α ∈ ball (0 : ℂ) 1)
    (hkappa : ‖kappa‖ = 1) :
    BijOn (moebiusSymbol α kappa) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  have ha_lt : ‖α‖ < 1 := mem_ball_zero_iff.mp hα
  have hkappa_ne : kappa ≠ 0 := norm_pos_iff.mp (by rw [hkappa]; exact zero_lt_one)
  have hmaps := moebiusSymbol_mapsTo_ball hα hkappa
  refine ⟨hmaps, ?_, ?_⟩
  · intro z₁ hz₁ z₂ hz₂ heq
    have hphi_eq : (z₁ - α) / (1 - (starRingEnd ℂ) α * z₁) =
        (z₂ - α) / (1 - (starRingEnd ℂ) α * z₂) := by
      have h1 : kappa * ((α - z₁) / (1 - star α * z₁)) =
          kappa * ((α - z₂) / (1 - star α * z₂)) := heq
      have h2 := mul_left_cancel₀ hkappa_ne h1
      rw [Complex.star_def] at h2
      calc (z₁ - α) / (1 - (starRingEnd ℂ) α * z₁)
          = -((α - z₁) / (1 - (starRingEnd ℂ) α * z₁)) := by ring
        _ = -((α - z₂) / (1 - (starRingEnd ℂ) α * z₂)) := by rw [h2]
        _ = (z₂ - α) / (1 - (starRingEnd ℂ) α * z₂) := by ring
    exact (TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ha_lt).injOn hz₁ hz₂ hphi_eq
  · intro u hu
    let u' : ℂ := -(kappa⁻¹ * u)
    have hu' : u' ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff] at hu ⊢
      simpa [u', norm_mul, norm_inv, hkappa] using hu
    let z : ℂ := (u' - (-α)) / (1 - (starRingEnd ℂ) (-α) * u')
    have hz : z ∈ ball (0 : ℂ) 1 :=
      TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one (by simpa using ha_lt) hu'
    refine ⟨z, hz, ?_⟩
    have hinv : (z - α) / (1 - (starRingEnd ℂ) α * z) = u' := by
      simpa [z] using TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one
        (a := -α) (by simpa using ha_lt) hu'
    rw [moebiusSymbol_def,
      show (α - z) / (1 - star α * z) = -((z - α) / (1 - (starRingEnd ℂ) α * z)) by
        rw [Complex.star_def]; ring,
      hinv]
    dsimp only [u']
    simp [mul_inv_cancel_left₀ hkappa_ne]

private lemma norm_moebiusWeight_mul_sq {β : ℝ} (_hβ : -1 < β) {α lam kappa z : ℂ}
    (hα : α ∈ ball (0 : ℂ) 1) (hlam : ‖lam‖ = 1) (hkappa : ‖kappa‖ = 1)
    (hz : z ∈ ball (0 : ℂ) 1) (w : ℂ) :
    ((1 - ‖z‖ ^ 2) ^ β) * ‖moebiusWeight β α lam z * w‖ ^ 2 =
      ((1 - ‖moebiusSymbol α kappa z‖ ^ 2) ^ β * ‖deriv (moebiusSymbol α kappa) z‖ ^ 2) *
        ‖w‖ ^ 2 := by
  have ha_lt : ‖α‖ < 1 := mem_ball_zero_iff.mp hα
  have h1a : 0 < 1 - ‖α‖ ^ 2 := by nlinarith [norm_nonneg α]
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by have := mem_ball_zero_iff.mp hz; nlinarith [norm_nonneg z]
  have hden_ne : 1 - (starRingEnd ℂ) α * z ≠ 0 := by
    simpa [Complex.star_def] using one_sub_star_mul_ne_zero hα hz
  have hden_pos : 0 < ‖1 - (starRingEnd ℂ) α * z‖ := norm_pos_iff.mpr hden_ne
  have hden_sq_pos : 0 < ‖1 - (starRingEnd ℂ) α * z‖ ^ 2 := sq_pos_of_pos hden_pos
  let φ : ℂ → ℂ := fun u ↦ (u - α) / (1 - (starRingEnd ℂ) α * u)
  have hφ_1sq : 1 - ‖φ z‖ ^ 2 =
      (1 - ‖α‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - (starRingEnd ℂ) α * z‖ ^ 2 :=
    one_sub_norm_moebius_sq hden_ne
  have hψ_eq : moebiusSymbol α kappa = fun u ↦ (-kappa) * φ u := by
    ext u
    simp only [moebiusSymbol_def, φ, Complex.star_def]
    ring
  have hderiv_φ : HasDerivAt φ
      ((1 - (starRingEnd ℂ) α * α) / (1 - (starRingEnd ℂ) α * z) ^ 2) z :=
    TauCeti.hasDerivAt_unitDiscMoebiusFormula α z hden_ne
  have hderiv_ψ : ‖deriv (moebiusSymbol α kappa) z‖ =
      (1 - ‖α‖ ^ 2) / ‖1 - (starRingEnd ℂ) α * z‖ ^ 2 := by
    rw [hψ_eq, (hderiv_φ.const_mul (-kappa)).deriv, norm_mul, norm_neg, hkappa, one_mul,
      norm_div, norm_pow]
    congr 1
    have haa : (starRingEnd ℂ) α * α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by simp [Complex.conj_mul']
    rw [haa, show (1 : ℂ) - ((‖α‖ ^ 2 : ℝ) : ℂ) = ((1 - ‖α‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_of_nonneg h1a.le]
  have hcpow : ‖(1 - star α * z) ^ (-(β + 2 : ℂ))‖ =
      ‖1 - (starRingEnd ℂ) α * z‖ ^ (-(β + 2)) := by
    rw [Complex.star_def, show (-(β + 2 : ℂ)) = (((-(β + 2 : ℝ)) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_of_ne_zero hden_ne]
    simp
  have hconst_nn : 0 ≤ (1 - ‖α‖ ^ 2) ^ ((β + 2) / 2) := Real.rpow_nonneg h1a.le _
  have hmw_norm : ‖moebiusWeight β α lam z‖ ^ 2 =
      (1 - ‖α‖ ^ 2) ^ (β + 2) * ‖1 - (starRingEnd ℂ) α * z‖ ^ (-(2 * (β + 2))) := by
    rw [moebiusWeight_def, norm_mul, norm_mul, hlam, one_mul, Complex.norm_of_nonneg hconst_nn,
      hcpow, mul_pow, ← Real.rpow_natCast ((1 - ‖α‖ ^ 2) ^ ((β + 2) / 2)) 2,
      ← Real.rpow_mul h1a.le,
      show (β + 2) / 2 * ((2 : ℕ) : ℝ) = β + 2 by norm_num,
      ← Real.rpow_natCast (‖1 - (starRingEnd ℂ) α * z‖ ^ (-(β + 2))) 2,
      ← Real.rpow_mul hden_pos.le]
    congr 2; ring
  have h1ψ : 1 - ‖moebiusSymbol α kappa z‖ ^ 2 =
      (1 - ‖α‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - (starRingEnd ℂ) α * z‖ ^ 2 := by
    rw [norm_moebiusSymbol_sq hkappa, hφ_1sq]
  rw [norm_mul, mul_pow, ← mul_assoc, hmw_norm, h1ψ, hderiv_ψ,
    Real.div_rpow (mul_nonneg h1a.le h1z.le) hden_sq_pos.le,
    Real.mul_rpow h1a.le h1z.le, div_pow,
    show (1 - ‖α‖ ^ 2) ^ (β + 2) = (1 - ‖α‖ ^ 2) ^ β * (1 - ‖α‖ ^ 2) ^ 2 by
      rw [Real.rpow_add h1a, Real.rpow_two],
    show ‖1 - (starRingEnd ℂ) α * z‖ ^ (-(2 * (β + 2))) =
      ((‖1 - (starRingEnd ℂ) α * z‖ ^ 2) ^ β * (‖1 - (starRingEnd ℂ) α * z‖ ^ 2) ^ 2)⁻¹ by
      rw [← Real.rpow_natCast ‖1 - (starRingEnd ℂ) α * z‖ 2,
        ← Real.rpow_mul hden_pos.le, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hden_pos.le,
        ← Real.rpow_add hden_pos, ← Real.rpow_neg hden_pos.le]; congr 1; ring]
  have hd1 : (‖1 - (starRingEnd ℂ) α * z‖ ^ 2) ^ β ≠ 0 :=
    (Real.rpow_pos_of_pos hden_sq_pos _).ne'
  have hmain : (1 - ‖z‖ ^ 2) ^ β *
      ((1 - ‖α‖ ^ 2) ^ β * (1 - ‖α‖ ^ 2) ^ 2 *
        ((‖1 - (starRingEnd ℂ) α * z‖ ^ 2) ^ β * (‖1 - (starRingEnd ℂ) α * z‖ ^ 2) ^ 2)⁻¹) =
      (1 - ‖α‖ ^ 2) ^ β * (1 - ‖z‖ ^ 2) ^ β / (‖1 - (starRingEnd ℂ) α * z‖ ^ 2) ^ β *
        ((1 - ‖α‖ ^ 2) ^ 2 / (‖1 - (starRingEnd ℂ) α * z‖ ^ 2) ^ 2) := by
    field_simp [hd1, hden_sq_pos.ne']
  rw [hmain]

private lemma integral_norm_moebiusWeightedComp_sq {β : ℝ} (hβ : -1 < β) {α lam kappa : ℂ}
    (hα : α ∈ ball (0 : ℂ) 1) (hlam : ‖lam‖ = 1) (hkappa : ‖kappa‖ = 1)
    (f : DiskWeightedBergmanSpace 2 β) :
    ∫ z in ball (0 : ℂ) 1, ((1 - ‖z‖ ^ 2) ^ β) *
        ‖moebiusWeight β α lam z * f (moebiusSymbol α kappa z)‖ ^ 2 =
      ∫ u in ball (0 : ℂ) 1, ((1 - ‖u‖ ^ 2) ^ β) * ‖f u‖ ^ 2 := by
  let ψ : ℂ → ℂ := moebiusSymbol α kappa
  have hψ_diff : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1) := moebiusSymbol_differentiableOn hα kappa
  have hψ_bij : BijOn ψ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := moebiusSymbol_bijOn hα hkappa
  have hψ_at : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ ψ z :=
    fun z hz ↦ hψ_diff.differentiableAt (isOpen_ball.mem_nhds hz)
  have hcongr : ∫ z in ball (0 : ℂ) 1, ((1 - ‖z‖ ^ 2) ^ β) *
        ‖moebiusWeight β α lam z * f (ψ z)‖ ^ 2 =
      ∫ z in ball (0 : ℂ) 1, ‖deriv ψ z‖ ^ 2 • ((1 - ‖ψ z‖ ^ 2) ^ β * ‖f (ψ z)‖ ^ 2) := by
    refine setIntegral_congr_fun isOpen_ball.measurableSet fun z hz ↦ ?_
    rw [norm_moebiusWeight_mul_sq hβ hα hlam hkappa hz (f (ψ z)), smul_eq_mul]
    ring
  have hcov := (TauCeti.integral_image_eq_integral_norm_deriv_sq_smul hψ_at
    isOpen_ball.measurableSet hψ_bij.injOn
    (fun u : ℂ ↦ ((1 - ‖u‖ ^ 2) ^ β) * ‖f u‖ ^ 2)).symm
  rw [hψ_bij.image_eq] at hcov
  exact hcongr.trans hcov

/-- `L^2`-membership of Zorboska's Möbius weighted composition on `DiskWeightedBergmanSpace 2 β`. -/
theorem memLp_moebiusWeightedComp {β : ℝ} [Fact (-1 < β)] {α lam kappa : ℂ}
    (hα : α ∈ ball (0 : ℂ) 1) (hlam : ‖lam‖ = 1) (hkappa : ‖kappa‖ = 1)
    (f : DiskWeightedBergmanSpace 2 β) :
    MemLp (fun z ↦ moebiusWeight β α lam z * f (moebiusSymbol α kappa z))
      (ENNReal.ofReal 2) (weightedDiskAreaMeasure β) := by
  have hβ : -1 < β := Fact.out
  let g : ℂ → ℂ := fun z ↦ moebiusWeight β α lam z * f (moebiusSymbol α kappa z)
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
    (moebiusWeight_differentiableOn β hα lam).mul
      (f.differentiableOn.comp (moebiusSymbol_differentiableOn hα kappa)
        (moebiusSymbol_mapsTo_ball hα hkappa))
  have hg_meas : AEStronglyMeasurable g (weightedDiskAreaMeasure β) :=
    aestronglyMeasurable_weightedDiskAreaMeasure_of_continuousOn hg_diff.continuousOn
  change MemLp g (ENNReal.ofReal 2) (weightedDiskAreaMeasure β)
  rw [show (ENNReal.ofReal 2 : ℝ≥0∞) = 2 by norm_num, ← memLp_norm_iff hg_meas,
    memLp_two_iff_integrable_sq hg_meas.norm, integrable_weightedDiskAreaMeasure_iff]
  have hf_int : Integrable (fun u : ℂ ↦ ((1 - ‖u‖ ^ 2) ^ β) * ‖f u‖ ^ 2) diskAreaMeasure := by
    have hf2 : MemLp (fun u : ℂ ↦ ‖f u‖) 2 (weightedDiskAreaMeasure β) := (memLp_two f).norm
    rw [memLp_two_iff_integrable_sq hf2.aestronglyMeasurable,
      integrable_weightedDiskAreaMeasure_iff] at hf2
    simpa [smul_eq_mul] using hf2
  have hf_ball : IntegrableOn (fun u : ℂ ↦ ((1 - ‖u‖ ^ 2) ^ β) * ‖f u‖ ^ 2)
      (ball (0 : ℂ) 1) := by
    have hf_sub : IntegrableOn (fun u : ℂ ↦ ((1 - ‖u‖ ^ 2) ^ β) * ‖f u‖ ^ 2)
        (ball (0 : ℂ) 1) diskAreaMeasure := hf_int.integrableOn
    rwa [IntegrableOn, diskAreaMeasure_def, Measure.restrict_smul,
      Measure.restrict_restrict isOpen_ball.measurableSet, inter_self,
      integrable_smul_measure (ENNReal.ofReal_pos.mpr (inv_pos.mpr Real.pi_pos)).ne'
        ENNReal.ofReal_ne_top] at hf_sub
  let ψ : ℂ → ℂ := moebiusSymbol α kappa
  have hψ_diff : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1) := moebiusSymbol_differentiableOn hα kappa
  have hψ_bij : BijOn ψ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := moebiusSymbol_bijOn hα hkappa
  have hψ_at : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ ψ z :=
    fun z hz ↦ hψ_diff.differentiableAt (isOpen_ball.mem_nhds hz)
  have himg_int : IntegrableOn
      (fun z : ℂ ↦ ‖deriv ψ z‖ ^ 2 • ((1 - ‖ψ z‖ ^ 2) ^ β * ‖f (ψ z)‖ ^ 2))
      (ball (0 : ℂ) 1) := by
    rw [← TauCeti.integrableOn_image_iff_integrableOn_norm_deriv_sq_smul hψ_at
      isOpen_ball.measurableSet hψ_bij.injOn
      (fun u : ℂ ↦ ((1 - ‖u‖ ^ 2) ^ β) * ‖f u‖ ^ 2), hψ_bij.image_eq]
    exact hf_ball
  have hg_ball : IntegrableOn (fun z : ℂ ↦ ((1 - ‖z‖ ^ 2) ^ β) * ‖g z‖ ^ 2)
      (ball (0 : ℂ) 1) := by
    refine himg_int.congr_fun (fun z hz ↦ ?_) isOpen_ball.measurableSet
    dsimp only [g, ψ]
    rw [norm_moebiusWeight_mul_sq hβ hα hlam hkappa hz (f (moebiusSymbol α kappa z)), smul_eq_mul]
    ring
  have hg_disk : IntegrableOn (fun z : ℂ ↦ ((1 - ‖z‖ ^ 2) ^ β) * ‖g z‖ ^ 2)
      (ball (0 : ℂ) 1) diskAreaMeasure := by
    rw [IntegrableOn, diskAreaMeasure_def, Measure.restrict_smul,
      Measure.restrict_restrict isOpen_ball.measurableSet, inter_self,
      integrable_smul_measure (ENNReal.ofReal_pos.mpr (inv_pos.mpr Real.pi_pos)).ne'
        ENNReal.ofReal_ne_top]
    exact hg_ball
  have hae_ind : (fun z : ℂ ↦ ((1 - ‖z‖ ^ 2) ^ β) • ‖g z‖ ^ 2) =ᵐ[diskAreaMeasure]
      (ball (0 : ℂ) 1).indicator (fun z : ℂ ↦ ((1 - ‖z‖ ^ 2) ^ β) * ‖g z‖ ^ 2) := by
    filter_upwards [ae_mem_ball_diskAreaMeasure] with z hz
    rw [indicator_of_mem hz, smul_eq_mul]
  exact ((integrable_indicator_iff isOpen_ball.measurableSet).mpr hg_disk).congr hae_ind.symm

/-- Isometric Möbius weighted composition map $W_{u_{\alpha,\lambda}, \vartheta_{\alpha,\kappa}}$
on `DiskWeightedBergmanSpace 2 β`. -/
@[expose] def moebiusWeightedCompIsometry (β : ℝ) [Fact (-1 < β)]
    (α lam kappa : ℂ) (hα : α ∈ ball (0 : ℂ) 1) (hlam : ‖lam‖ = 1) (hkappa : ‖kappa‖ = 1) :
    DiskWeightedBergmanSpace 2 β →ₗᵢ[ℂ] DiskWeightedBergmanSpace 2 β where
  toFun f := mkOfDifferentiableOn 2 β
    (fun z ↦ moebiusWeight β α lam z * f (moebiusSymbol α kappa z))
    ((moebiusWeight_differentiableOn β hα lam).mul
      (f.differentiableOn.comp (moebiusSymbol_differentiableOn hα kappa)
        (moebiusSymbol_mapsTo_ball hα hkappa)))
    (memLp_moebiusWeightedComp hα hlam hkappa f)
  map_add' f g := ext fun z hz ↦ by
    rw [add_apply, mkOfDifferentiableOn_apply_of_mem 2 β _ _ _ hz,
      mkOfDifferentiableOn_apply_of_mem 2 β _ _ _ hz,
      mkOfDifferentiableOn_apply_of_mem 2 β _ _ _ hz,
      add_apply, mul_add]
  map_smul' c f := ext fun z hz ↦ by
    rw [RingHom.id_apply, smul_apply, mkOfDifferentiableOn_apply_of_mem 2 β _ _ _ hz,
      mkOfDifferentiableOn_apply_of_mem 2 β _ _ _ hz, smul_apply]
    ring
  norm_map' f := by
    have hβ : -1 < β := Fact.out
    let F : DiskWeightedBergmanSpace 2 β := mkOfDifferentiableOn 2 β
      (fun z ↦ moebiusWeight β α lam z * f (moebiusSymbol α kappa z))
      ((moebiusWeight_differentiableOn β hα lam).mul
        (f.differentiableOn.comp (moebiusSymbol_differentiableOn hα kappa)
          (moebiusSymbol_mapsTo_ball hα hkappa)))
      (memLp_moebiusWeightedComp hα hlam hkappa f)
    have hsq : ‖F‖ ^ 2 = ‖f‖ ^ 2 := by
      have : Fact (1 ≤ (2 : ℝ)) := ⟨by norm_num⟩
      rw [← Real.rpow_two ‖F‖, ← Real.rpow_two ‖f‖,
        norm_rpow_eq_setIntegral_ball (p := 2) (α := β) F,
        norm_rpow_eq_setIntegral_ball (p := 2) (α := β) f]
      congr 1
      have hcongr : ∫ z in ball (0 : ℂ) 1, ‖F z‖ ^ (2 : ℝ) * (1 - ‖z‖ ^ 2) ^ β =
          ∫ z in ball (0 : ℂ) 1, ((1 - ‖z‖ ^ 2) ^ β) *
            ‖moebiusWeight β α lam z * f (moebiusSymbol α kappa z)‖ ^ 2 := by
        refine setIntegral_congr_fun isOpen_ball.measurableSet fun z hz ↦ ?_
        simp only [F, mkOfDifferentiableOn_apply_of_mem 2 β _ _ _ hz, Real.rpow_two]
        ring
      have hfcongr : ∫ u in ball (0 : ℂ) 1, ‖f u‖ ^ (2 : ℝ) * (1 - ‖u‖ ^ 2) ^ β =
          ∫ u in ball (0 : ℂ) 1, ((1 - ‖u‖ ^ 2) ^ β) * ‖f u‖ ^ 2 := by
        refine setIntegral_congr_fun isOpen_ball.measurableSet fun u _ ↦ ?_
        rw [Real.rpow_two, mul_comm]
      rw [hcongr, hfcongr]
      exact integral_norm_moebiusWeightedComp_sq hβ hα hlam hkappa f
    exact (sq_eq_sq₀ (norm_nonneg F) (norm_nonneg f)).mp hsq

/-- **Zorboska's unitary weighted composition operator**
$W_{u_{\alpha,\lambda},\vartheta_{\alpha,\kappa}}$ on `DiskWeightedBergmanSpace 2 β` for
`α ∈ Metric.ball (0 : ℂ) 1` and unimodular constants `‖lam‖ = 1`, `‖kappa‖ = 1`. -/
@[expose] def moebiusWeightedCompUnitary (β : ℝ) [Fact (-1 < β)] (α lam kappa : ℂ)
    (hα : α ∈ ball (0 : ℂ) 1) (hlam : ‖lam‖ = 1) (hkappa : ‖kappa‖ = 1) :
    DiskWeightedBergmanSpace 2 β ≃ₗᵢ[ℂ] DiskWeightedBergmanSpace 2 β :=
  LinearIsometryEquiv.ofSurjective
    (moebiusWeightedCompIsometry β α lam kappa hα hlam hkappa)
    (by
      have ha_lt : ‖α‖ < 1 := mem_ball_zero_iff.mp hα
      have hlam_ne : lam ≠ 0 := norm_pos_iff.mp (by rw [hlam]; exact zero_lt_one)
      let invSym : ℂ → ℂ := fun u ↦ (α - star kappa * u) / (1 - star α * (star kappa * u))
      have hinvSym_maps : MapsTo invSym (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun u hu ↦ by
        have hsku : star kappa * u ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff] at hu ⊢
          simpa [norm_mul, norm_star, hkappa] using hu
        have hphi := TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha_lt hsku
        rw [mem_ball_zero_iff] at hphi ⊢
        simpa [invSym, Complex.star_def, norm_neg,
          show (α - (starRingEnd ℂ) kappa * u) /
              (1 - (starRingEnd ℂ) α * ((starRingEnd ℂ) kappa * u)) =
            -(((starRingEnd ℂ) kappa * u - α) /
              (1 - (starRingEnd ℂ) α * ((starRingEnd ℂ) kappa * u))) by ring] using hphi
      have hinvSym_diff : DifferentiableOn ℂ invSym (ball (0 : ℂ) 1) := fun u hu ↦ by
        have hsku : star kappa * u ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff] at hu ⊢
          simpa [norm_mul, norm_star, hkappa] using hu
        have hnum : DifferentiableAt ℂ (fun w : ℂ ↦ α - star kappa * w) u :=
          (differentiableAt_const α).sub
            ((differentiableAt_const (star kappa)).mul differentiableAt_id)
        have hden : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - star α * (star kappa * w)) u :=
          (differentiableAt_const 1).sub
            ((differentiableAt_const (star α)).mul
              ((differentiableAt_const (star kappa)).mul differentiableAt_id))
        exact (hnum.div hden (one_sub_star_mul_ne_zero hα hsku)).differentiableWithinAt
      have hright_inv : ∀ z ∈ ball (0 : ℂ) 1, invSym (moebiusSymbol α kappa z) = z := by
        intro z hz
        have hden : 1 - (starRingEnd ℂ) α * z ≠ 0 := by
          simpa [Complex.star_def] using one_sub_star_mul_ne_zero hα hz
        have hsk_k : (starRingEnd ℂ) kappa * kappa = 1 := by
          have h := Complex.conj_mul' kappa
          rw [hkappa] at h
          simpa using h
        have h1a : 1 - (starRingEnd ℂ) α * α ≠ 0 := by
          simpa [Complex.star_def] using one_sub_star_mul_ne_zero hα hα
        dsimp only [invSym, moebiusSymbol]
        rw [Complex.star_def, ← mul_assoc ((starRingEnd ℂ) kappa), hsk_k, one_mul,
          ← mul_div_assoc, sub_div' hden, sub_div' hden, div_div_div_cancel_right₀ hden]
        have hnum : α * (1 - (starRingEnd ℂ) α * z) - (α - z) =
            (1 - (starRingEnd ℂ) α * α) * z := by ring
        have hden2 : 1 * (1 - (starRingEnd ℂ) α * z) - (starRingEnd ℂ) α * (α - z) =
            1 - (starRingEnd ℂ) α * α := by ring
        rw [hnum, hden2, mul_div_cancel_left₀ z h1a]
      intro g
      let f_fun : ℂ → ℂ := fun u ↦ (moebiusWeight β α lam (invSym u))⁻¹ * g (invSym u)
      have hf_diff : DifferentiableOn ℂ f_fun (ball (0 : ℂ) 1) :=
        (((moebiusWeight_differentiableOn β hα lam).comp hinvSym_diff hinvSym_maps).inv
          fun u hu ↦ moebiusWeight_ne_zero β hα hlam_ne (hinvSym_maps hu)).mul
          (g.differentiableOn.comp hinvSym_diff hinvSym_maps)
      have h1a : 0 < 1 - ‖α‖ ^ 2 := by nlinarith [norm_nonneg α]
      have hβ2 : 0 < β + 2 := by linarith [(Fact.out : -1 < β)]
      have hinv_mw_bnd : ∀ z ∈ ball (0 : ℂ) 1,
          ‖(moebiusWeight β α lam z)⁻¹‖ ≤ ((1 - ‖α‖ ^ 2) ^ (-((β + 2) / 2)) : ℝ) * 2 ^ (β + 2) := by
        intro z hz
        have hden_ne : 1 - star α * z ≠ 0 := one_sub_star_mul_ne_zero hα hz
        have hden_le : ‖1 - star α * z‖ ≤ 2 := by
          have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
          have ha1 : ‖α‖ < 1 := mem_ball_zero_iff.mp hα
          calc ‖1 - star α * z‖ ≤ ‖(1 : ℂ)‖ + ‖star α * z‖ := norm_sub_le _ _
            _ ≤ 1 + 1 * 1 := by
              rw [norm_one, norm_mul, norm_star]
              exact add_le_add le_rfl (mul_le_mul ha1.le hz1.le (norm_nonneg z) zero_le_one)
            _ = 2 := by norm_num
        have hcpow : ‖(1 - star α * z) ^ (-(β + 2 : ℂ))‖ = ‖1 - star α * z‖ ^ (-(β + 2)) := by
          rw [show (-(β + 2 : ℂ)) = (((-(β + 2 : ℝ)) : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_cpow_of_ne_zero hden_ne]
          simp
        rw [norm_inv, moebiusWeight_def, norm_mul, norm_mul, hlam, one_mul,
          Complex.norm_of_nonneg (Real.rpow_nonneg h1a.le _), hcpow, mul_inv,
          ← Real.rpow_neg h1a.le, ← Real.rpow_neg (norm_nonneg _), neg_neg]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) hden_le hβ2.le)
          (Real.rpow_nonneg h1a.le _)
      have hcomp_memLp : MemLp (fun u ↦ g (invSym u)) (ENNReal.ofReal 2)
          (weightedDiskAreaMeasure β) :=
        memLp_comp 2 β g hinvSym_diff hinvSym_maps
      let C_inv : ℝ := ((1 - ‖α‖ ^ 2) ^ (-((β + 2) / 2)) : ℝ) * 2 ^ (β + 2)
      have hf_memLp : MemLp f_fun (ENNReal.ofReal 2) (weightedDiskAreaMeasure β) := by
        refine MemLp.of_le_mul hcomp_memLp (c := C_inv)
          (aestronglyMeasurable_weightedDiskAreaMeasure_of_continuousOn hf_diff.continuousOn) ?_
        filter_upwards [ae_mem_ball_weightedDiskAreaMeasure β] with u hu
        dsimp only [f_fun]
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hinv_mw_bnd (invSym u) (hinvSym_maps hu))
          (norm_nonneg _)
      let f : DiskWeightedBergmanSpace 2 β := mkOfDifferentiableOn 2 β f_fun hf_diff hf_memLp
      refine ⟨f, ext fun z hz ↦ ?_⟩
      have hψz : moebiusSymbol α kappa z ∈ ball (0 : ℂ) 1 := moebiusSymbol_mapsTo_ball hα hkappa hz
      dsimp only [moebiusWeightedCompIsometry, LinearIsometry.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk]
      rw [mkOfDifferentiableOn_apply_of_mem 2 β _ _ _ hz]
      simp only [f, mkOfDifferentiableOn_apply_of_mem 2 β _ _ _ hψz, f_fun, hright_inv z hz]
      rw [← mul_assoc, mul_inv_cancel₀ (moebiusWeight_ne_zero β hα hlam_ne hz), one_mul])

/-- Pointwise evaluation of `moebiusWeightedCompUnitary` inside `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
theorem moebiusWeightedCompUnitary_apply_of_mem (β : ℝ) [Fact (-1 < β)] (α lam kappa : ℂ)
    (hα : α ∈ ball (0 : ℂ) 1) (hlam : ‖lam‖ = 1) (hkappa : ‖kappa‖ = 1)
    (f : DiskWeightedBergmanSpace 2 β) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    moebiusWeightedCompUnitary β α lam kappa hα hlam hkappa f z =
      moebiusWeight β α lam z * f (moebiusSymbol α kappa z) := by
  dsimp only [moebiusWeightedCompUnitary]
  rw [LinearIsometryEquiv.coe_ofSurjective]
  dsimp only [moebiusWeightedCompIsometry, LinearIsometry.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk]
  exact mkOfDifferentiableOn_apply_of_mem 2 β _ _ _ hz

/-- Outside `Metric.ball (0 : ℂ) 1`, `moebiusWeightedCompUnitary` vanishes. -/
@[grind =]
theorem moebiusWeightedCompUnitary_apply_of_notMem (β : ℝ) [Fact (-1 < β)] (α lam kappa : ℂ)
    (hα : α ∈ ball (0 : ℂ) 1) (hlam : ‖lam‖ = 1) (hkappa : ‖kappa‖ = 1)
    (f : DiskWeightedBergmanSpace 2 β) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    moebiusWeightedCompUnitary β α lam kappa hα hlam hkappa f z = 0 := by
  dsimp only [moebiusWeightedCompUnitary]
  rw [LinearIsometryEquiv.coe_ofSurjective]
  dsimp only [moebiusWeightedCompIsometry, LinearIsometry.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk]
  exact mkOfDifferentiableOn_apply_of_notMem 2 β _ _ _ hz

/-- `moebiusWeight β α lam` and `moebiusSymbol α kappa` induce a bounded zeroth-order weighted
composition operator on `DiskWeightedBergmanSpace 2 β`. -/
theorem isBoundedWeightedCompDiff_moebiusWeightedComp (β : ℝ) [Fact (-1 < β)] (α lam kappa : ℂ)
    (hα : α ∈ ball (0 : ℂ) 1) (hlam : ‖lam‖ = 1) (hkappa : ‖kappa‖ = 1) :
    IsBoundedWeightedCompDiff β 0 (moebiusWeight β α lam) (moebiusSymbol α kappa) := by
  refine ⟨moebiusWeight_differentiableOn β hα lam, moebiusSymbol_differentiableOn hα kappa,
    moebiusSymbol_mapsTo_ball hα hkappa, 1, zero_le_one, fun f ↦ ?_⟩
  have hmem := memLp_moebiusWeightedComp hα hlam hkappa f
  have hfun : weightedCompDiffFun 0 (moebiusWeight β α lam) (moebiusSymbol α kappa) f =
      fun z ↦ moebiusWeight β α lam z * f (moebiusSymbol α kappa z) := by
    ext z; simp
  let U := moebiusWeightedCompUnitary β α lam kappa hα hlam hkappa
  have hae :
      (fun z ↦ moebiusWeight β α lam z * f (moebiusSymbol α kappa z)) =ᵐ[weightedDiskAreaMeasure β]
        (U f : ℂ → ℂ) :=
    (ae_mem_ball_weightedDiskAreaMeasure β).mono fun z hz ↦
      (moebiusWeightedCompUnitary_apply_of_mem β α lam kappa hα hlam hkappa f hz).symm
  rw [hfun]
  refine ⟨hmem, ?_⟩
  rw [eLpNorm_congr_ae hae,
    ← ENNReal.ofReal_toReal (U f).memLp.eLpNorm_ne_top,
    ← norm_eq_eLpNorm (U f),
    U.norm_map f, one_mul]

/-- The antiunitary operator $J W_{u_{\alpha,\lambda}, \vartheta_{\alpha,\kappa}}$ on
`DiskWeightedBergmanSpace 2 β`. -/
@[expose] def moebiusConjugation (β : ℝ) [Fact (-1 < β)] (α lam kappa : ℂ)
    (hα : α ∈ ball (0 : ℂ) 1) (hlam : ‖lam‖ = 1) (hkappa : ‖kappa‖ = 1) :
    DiskWeightedBergmanSpace 2 β ≃ₗᵢ⋆[ℂ] DiskWeightedBergmanSpace 2 β :=
  (moebiusWeightedCompUnitary β α lam kappa hα hlam hkappa).symm.symm.trans (flipConjugation β)

/-- Pointwise evaluation of `moebiusConjugation` at `z ∈ Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
theorem moebiusConjugation_apply_of_mem (β : ℝ) [Fact (-1 < β)] (α lam kappa : ℂ)
    (hα : α ∈ ball (0 : ℂ) 1) (hlam : ‖lam‖ = 1) (hkappa : ‖kappa‖ = 1)
    (f : DiskWeightedBergmanSpace 2 β) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    moebiusConjugation β α lam kappa hα hlam hkappa f z =
      star (moebiusWeight β α lam (star z) * f (moebiusSymbol α kappa (star z))) := by
  have hsz : star z ∈ ball (0 : ℂ) 1 := by simpa using hz
  change flipConjugation β (moebiusWeightedCompUnitary β α lam kappa hα hlam hkappa f) z = _
  rw [flipConjugation_apply_of_mem β _ hz,
    moebiusWeightedCompUnitary_apply_of_mem β α lam kappa hα hlam hkappa f hsz]

/-- Outside `Metric.ball (0 : ℂ) 1`, `moebiusConjugation` vanishes. -/
@[grind =]
theorem moebiusConjugation_apply_of_notMem (β : ℝ) [Fact (-1 < β)] (α lam kappa : ℂ)
    (hα : α ∈ ball (0 : ℂ) 1) (hlam : ‖lam‖ = 1) (hkappa : ‖kappa‖ = 1)
    (f : DiskWeightedBergmanSpace 2 β) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    moebiusConjugation β α lam kappa hα hlam hkappa f z = 0 := by
  change flipConjugation β (moebiusWeightedCompUnitary β α lam kappa hα hlam hkappa f) z = 0
  exact flipConjugation_apply_of_notMem β _ hz

/-- **Involution criterion for $J W_{u_{\alpha,\lambda}, \vartheta_{\alpha,\kappa}}$**:
for `α ∈ Metric.ball (0 : ℂ) 1` and unimodular `lam, kappa` (`‖lam‖ = 1`, `‖kappa‖ = 1`),
`moebiusConjugation β α lam kappa hα hlam hkappa` is an involutive conjugation if and only if
`kappa * α = star α`. -/
theorem isConjugation_moebiusConjugation_iff (β : ℝ) [Fact (-1 < β)] (α lam kappa : ℂ)
    (hα : α ∈ ball (0 : ℂ) 1) (hlam : ‖lam‖ = 1) (hkappa : ‖kappa‖ = 1) :
    InnerProductSpace.IsConjugation (moebiusConjugation β α lam kappa hα hlam hkappa) ↔
      kappa * α = star α := by
  let C := moebiusConjugation β α lam kappa hα hlam hkappa
  let w := moebiusWeight β α lam
  let ψ := moebiusSymbol α kappa
  have hkappa_ne : kappa ≠ 0 := norm_pos_iff.mp (by rw [hkappa]; exact zero_lt_one)
  have hsk_k : star kappa * kappa = 1 := by
    have h := Complex.conj_mul' kappa
    rw [← Complex.star_def, hkappa] at h
    simpa using h
  have hk_sk : kappa * star kappa = 1 := by rw [mul_comm, hsk_k]
  have hsl_l : star lam * lam = 1 := by
    have h := Complex.conj_mul' lam
    rw [← Complex.star_def, hlam] at h
    simpa using h
  have hC_sq : ∀ (f : DiskWeightedBergmanSpace 2 β) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1),
      C (C f) z =
        (star (w (star z)) * w (star (ψ (star z)))) * f (ψ (star (ψ (star z)))) := by
    intro f z hz
    have hsz : star z ∈ ball (0 : ℂ) 1 := by simpa using hz
    have hψsz : moebiusSymbol α kappa (star z) ∈ ball (0 : ℂ) 1 :=
      moebiusSymbol_mapsTo_ball hα hkappa hsz
    dsimp only [C, w, ψ]
    rw [moebiusConjugation_apply_of_mem β α lam kappa hα hlam hkappa (C f) hz,
      moebiusConjugation_apply_of_mem β α lam kappa hα hlam hkappa f hψsz]
    simp only [star_mul', star_star]
    ring
  constructor
  · intro hC
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
    have hζ0 : star (ψ (star 0)) ∈ ball (0 : ℂ) 1 := by
      have hm := moebiusSymbol_mapsTo_ball hα hkappa h0
      simpa [ψ] using hm
    have hψζ0 : ψ (star (ψ (star 0))) ∈ ball (0 : ℂ) 1 :=
      moebiusSymbol_mapsTo_ball hα hkappa hζ0
    have hmon0 : star (w (star 0)) * w (star (ψ (star 0))) = 1 := by
      have h := congrArg (fun f : DiskWeightedBergmanSpace 2 β ↦ f 0) (hC (monomial 2 β 0))
      rw [hC_sq (monomial 2 β 0) h0, monomial_apply_of_mem 2 β 0 h0,
        monomial_apply_of_mem 2 β 0 hψζ0, pow_zero, mul_one] at h
      exact h
    have hmon1 : ψ (star (ψ (star 0))) = 0 := by
      have h := congrArg (fun f : DiskWeightedBergmanSpace 2 β ↦ f 0) (hC (monomial 2 β 1))
      rw [hC_sq (monomial 2 β 1) h0, monomial_apply_of_mem 2 β 1 h0,
        monomial_apply_of_mem 2 β 1 hψζ0, hmon0, one_mul, pow_one, pow_one] at h
      exact h
    have hψ0 : star (ψ (star (0 : ℂ))) = star kappa * star α := by
      simp [ψ, moebiusSymbol_def]
    dsimp only [ψ] at hmon1
    rw [moebiusSymbol_def, hψ0] at hmon1
    have hden : 1 - star α * (star kappa * star α) ≠ 0 := by
      have hm : star kappa * star α ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff] at hα ⊢
        simpa [norm_mul, norm_star, hkappa] using hα
      exact one_sub_star_mul_ne_zero hα hm
    have hnum0 : α - star kappa * star α = 0 :=
      (div_eq_zero_iff.mp ((mul_eq_zero.mp hmon1).resolve_left hkappa_ne)).resolve_right hden
    have hα_eq : α = star kappa * star α := sub_eq_zero.mp hnum0
    calc kappa * α = kappa * (star kappa * star α) := congrArg (kappa * ·) hα_eq
      _ = (kappa * star kappa) * star α := by ring
      _ = star α := by rw [hk_sk, one_mul]
  · intro hka f
    have hsk_sa : star kappa * star α = α := by
      have h := congrArg star hka
      simpa [star_mul', mul_comm] using h
    ext z hz
    have hsz : star z ∈ ball (0 : ℂ) 1 := by simpa using hz
    have h1az_ne : 1 - α * z ≠ 0 := by
      have h := one_sub_star_mul_ne_zero (a := star α) (by simpa using hα) hz
      simpa using h
    have haa : α * star α = ((‖α‖ : ℂ) ^ 2) := by
      rw [mul_comm, Complex.star_def]
      exact Complex.conj_mul' α
    have haa' : star α * α = ((‖α‖ : ℂ) ^ 2) := by
      rw [Complex.star_def]
      exact Complex.conj_mul' α
    have hstar_ψ : star (ψ (star z)) = star kappa * (star α - z) / (1 - α * z) := by
      simp only [ψ, moebiusSymbol_def, star_mul', star_div₀, star_sub, star_one, star_star]
      ring
    have h1_star_ψ : 1 - star α * star (ψ (star z)) = ((1 - ‖α‖ ^ 2 : ℝ) : ℂ) / (1 - α * z) := by
      rw [hstar_ψ, ← mul_div_assoc, one_sub_div h1az_ne]
      congr 1
      calc (1 - α * z) - star α * (star kappa * (star α - z))
          = (1 - α * z) - (star α * star kappa) * (star α - z) := by ring
        _ = (1 - α * z) - α * (star α - z) := by rw [mul_comm (star α), hsk_sa]
        _ = 1 - star α * α := by ring
        _ = ((1 - ‖α‖ ^ 2 : ℝ) : ℂ) := by push_cast; rw [haa']
    have hψ_inv : ψ (star (ψ (star z))) = z := by
      rw [hstar_ψ]
      dsimp only [ψ, moebiusSymbol_def]
      have hkinv : kappa⁻¹ = star kappa := by
        calc kappa⁻¹ = kappa⁻¹ * (kappa * star kappa) := by rw [hk_sk, mul_one]
          _ = (kappa⁻¹ * kappa) * star kappa := by ring
          _ = star kappa := by rw [inv_mul_cancel₀ hkappa_ne, one_mul]
      have hnum : α - star kappa * (star α - z) / (1 - α * z) =
          kappa⁻¹ * ((1 - ‖α‖ ^ 2 : ℝ) : ℂ) * z / (1 - α * z) := by
        rw [sub_div' h1az_ne]
        congr 1
        rw [hkinv]
        calc α * (1 - α * z) - star kappa * (star α - z)
            = (star kappa * star α) * (1 - α * z) - star kappa * (star α - z) := by rw [hsk_sa]
          _ = star kappa * (z * (1 - α * star α)) := by ring
          _ = star kappa * ((1 - ‖α‖ ^ 2 : ℝ) : ℂ) * z := by push_cast; rw [haa]; ring
      have hden : 1 - star α * (star kappa * (star α - z) / (1 - α * z)) =
          ((1 - ‖α‖ ^ 2 : ℝ) : ℂ) / (1 - α * z) := by
        rw [← hstar_ψ]; exact h1_star_ψ
      have h1a_ne : (((1 - ‖α‖ ^ 2 : ℝ) : ℂ)) ≠ 0 := by
        have h1a : 0 < 1 - ‖α‖ ^ 2 := by have := mem_ball_zero_iff.mp hα; nlinarith [norm_nonneg α]
        exact Complex.ofReal_ne_zero.mpr h1a.ne'
      rw [hnum, hden, div_div_div_cancel_right₀ h1az_ne]
      field_simp [hkappa_ne, h1a_ne]
    have h1a : 0 < 1 - ‖α‖ ^ 2 := by have := mem_ball_zero_iff.mp hα; nlinarith [norm_nonneg α]
    have harg_1az : (1 - α * z).arg ≠ Real.pi := fun h ↦ by
      have h1az_slit := one_sub_star_mul_mem_slitPlane (a := star α) (by simpa using hα) hz
      simp only [star_star] at h1az_slit
      rcases h1az_slit with hre | him
      · linarith [(Complex.arg_eq_pi_iff.mp h).1]
      · exact him (Complex.arg_eq_pi_iff.mp h).2
    have hconj_cpow : star ((1 - star α * star z) ^ (-(β + 2 : ℂ))) =
        (1 - α * z) ^ (-(β + 2 : ℂ)) := by
      have hc := (Complex.cpow_conj (1 - α * z) (-(β + 2 : ℂ)) harg_1az).symm
      rw [show (starRingEnd ℂ) (-(β + 2 : ℂ)) = -(β + 2 : ℂ) by
            simp only [map_neg, map_add, Complex.conj_ofReal, map_ofNat],
          show (starRingEnd ℂ) (1 - α * z) = 1 - star α * star z by
            simp only [map_sub, map_one, map_mul, ← Complex.star_def]] at hc
      exact hc
    have h1az_re : 0 < (1 - α * z).re := by
      have hnorm : ‖α * z‖ < 1 := by
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hz).le (norm_nonneg α)).trans_lt
          ((mul_one ‖α‖).trans_lt (mem_ball_zero_iff.mp hα))
      have := Complex.re_le_norm (α * z)
      simp only [sub_re, one_re]; linarith
    have hdiv_cpow : (((1 - ‖α‖ ^ 2 : ℝ) : ℂ) / (1 - α * z)) ^ (-(β + 2 : ℂ)) =
        (((1 - ‖α‖ ^ 2 : ℝ) : ℂ) ^ (-(β + 2 : ℂ))) / (1 - α * z) ^ (-(β + 2 : ℂ)) :=
      div_cpow_of_re_pos (by rw [Complex.ofReal_re]; exact h1a) h1az_re (-(β + 2 : ℂ))
    have hreal_rpow : (((1 - ‖α‖ ^ 2) ^ ((β + 2) / 2) : ℝ) : ℂ) *
        (((1 - ‖α‖ ^ 2) ^ ((β + 2) / 2) : ℝ) : ℂ) *
        (((1 - ‖α‖ ^ 2 : ℝ) : ℂ) ^ (-(β + 2 : ℂ))) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add h1a,
        show (β + 2) / 2 + (β + 2) / 2 = β + 2 by ring,
        show (-(β + 2 : ℂ)) = (((-(β + 2 : ℝ)) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow h1a.le, ← Complex.ofReal_mul, ← Real.rpow_add h1a,
        add_neg_cancel, Real.rpow_zero, Complex.ofReal_one]
    have h1az_cpow_ne : (1 - α * z) ^ (-(β + 2 : ℂ)) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl h1az_ne)
    have hstar_real : star ((((1 - ‖α‖ ^ 2) ^ ((β + 2) / 2) : ℝ) : ℂ)) =
        (((1 - ‖α‖ ^ 2) ^ ((β + 2) / 2) : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    rw [hC_sq f hz, hψ_inv]
    dsimp only [w, moebiusWeight_def]
    simp only [star_mul']
    rw [hstar_real, hconj_cpow, h1_star_ψ, hdiv_cpow]
    calc (star lam * (((1 - ‖α‖ ^ 2) ^ ((β + 2) / 2) : ℝ) : ℂ) *
            (1 - α * z) ^ (-(β + 2 : ℂ))) *
          (lam * (((1 - ‖α‖ ^ 2) ^ ((β + 2) / 2) : ℝ) : ℂ) *
            ((((1 - ‖α‖ ^ 2 : ℝ) : ℂ) ^ (-(β + 2 : ℂ))) / (1 - α * z) ^ (-(β + 2 : ℂ)))) *
          f z
        = (star lam * lam) *
            ((((1 - ‖α‖ ^ 2) ^ ((β + 2) / 2) : ℝ) : ℂ) *
              (((1 - ‖α‖ ^ 2) ^ ((β + 2) / 2) : ℝ) : ℂ) *
              (((1 - ‖α‖ ^ 2 : ℝ) : ℂ) ^ (-(β + 2 : ℂ)))) *
            ((1 - α * z) ^ (-(β + 2 : ℂ)) / (1 - α * z) ^ (-(β + 2 : ℂ))) * f z := by ring
      _ = 1 * 1 * 1 * f z := by
          rw [hsl_l, hreal_rpow, div_self h1az_cpow_ne]
      _ = f z := by ring

private lemma norm_sub_star_mul_lt_norm_one_sub {α w : ℂ} (hα : α ∈ ball (0 : ℂ) 1)
    (hw : w ∈ ball (0 : ℂ) 1) {kappa : ℂ} (hkappa : ‖kappa‖ = 1) :
    ‖α - star kappa * w‖ < ‖1 - w * star kappa * star α‖ := by
  have ha1 : ‖α‖ < 1 := mem_ball_zero_iff.mp hα
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have h1 : 0 < (1 - ‖α‖ ^ 2) * (1 - ‖w‖ ^ 2) :=
    mul_pos (by nlinarith [norm_nonneg α]) (by nlinarith [norm_nonneg w])
  have hsk_k : star kappa * kappa = 1 := by
    have h := Complex.conj_mul' kappa
    rw [← Complex.star_def, hkappa] at h
    simpa using h
  have hdiff : ((‖1 - w * star kappa * star α‖ ^ 2 - ‖α - star kappa * w‖ ^ 2 : ℝ) : ℂ) =
      (((1 - ‖α‖ ^ 2) * (1 - ‖w‖ ^ 2) : ℝ) : ℂ) := by
    have hA : ((‖1 - w * star kappa * star α‖ : ℂ) ^ 2) =
        star (1 - w * star kappa * star α) * (1 - w * star kappa * star α) :=
      (Complex.conj_mul' (1 - w * star kappa * star α)).symm
    have hB : ((‖α - star kappa * w‖ : ℂ) ^ 2) =
        star (α - star kappa * w) * (α - star kappa * w) :=
      (Complex.conj_mul' (α - star kappa * w)).symm
    have haa : ((‖α‖ : ℂ) ^ 2) = star α * α := (Complex.conj_mul' α).symm
    have hww : ((‖w‖ : ℂ) ^ 2) = star w * w := (Complex.conj_mul' w).symm
    rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_pow, Complex.ofReal_pow,
      Complex.ofReal_pow, hA, hB, haa, hww]
    simp only [star_sub, star_one, star_mul', star_star]
    calc (1 - star w * kappa * α) * (1 - w * star kappa * star α) -
          (star α - kappa * star w) * (α - star kappa * w)
        = (1 - w * star kappa * star α - α * kappa * star w +
            (star w * w) * (star α * α) * (star kappa * kappa)) -
          (star α * α - α * kappa * star w - star kappa * w * star α +
            (star w * w) * (star kappa * kappa)) := by ring
      _ = (1 - star α * α) * (1 - star w * w) := by rw [hsk_k]; ring
  have hreal_eq : ‖1 - w * star kappa * star α‖ ^ 2 - ‖α - star kappa * w‖ ^ 2 =
      (1 - ‖α‖ ^ 2) * (1 - ‖w‖ ^ 2) :=
    Complex.ofReal_inj.mp hdiff
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)

/-- Explicit formula for the action of `moebiusConjugation β α 1 kappa` on the `n`-th derivative
reproducing kernel `derivReproducingKernel β n w hw`. -/
theorem moebiusConjugation_derivReproducingKernel {β : ℝ} [Fact (-1 < β)] (n : ℕ)
    {α kappa w z : ℂ} (hα : α ∈ ball (0 : ℂ) 1) (hkappa : ‖kappa‖ = 1)
    (hw : w ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    moebiusConjugation β α 1 kappa hα (by simp) hkappa
        (derivReproducingKernel β n w hw) z =
      ((β + 1 : ℝ) : ℂ) * (∏ i ∈ Finset.range n, ((β + 2 + i : ℝ) : ℂ)) *
        (((1 - ‖α‖ ^ 2) ^ ((β + 2) / 2) : ℝ) : ℂ) *
        star kappa ^ n * (star α - z) ^ n *
        (1 - w * star kappa * star α - z * (α - star kappa * w)) ^ (-(β + n + 2 : ℂ)) := by
  have hsz : star z ∈ ball (0 : ℂ) 1 := by simpa using hz
  have hψsz : moebiusSymbol α kappa (star z) ∈ ball (0 : ℂ) 1 :=
    moebiusSymbol_mapsTo_ball hα hkappa hsz
  have h1az_re : 0 < (1 - α * z).re := by
    have hnorm : ‖α * z‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hz).le (norm_nonneg α)).trans_lt
        ((mul_one ‖α‖).trans_lt (mem_ball_zero_iff.mp hα))
    have := Complex.re_le_norm (α * z)
    simp only [sub_re, one_re]; linarith
  have h1az_ne : 1 - α * z ≠ 0 := fun h ↦ by simp [h] at h1az_re
  have hstar_ψ : star (moebiusSymbol α kappa (star z)) =
      star kappa * (star α - z) / (1 - α * z) := by
    simp only [moebiusSymbol_def, star_mul', star_div₀, star_sub, star_one, star_star]
    ring
  let B : ℂ := 1 - w * star kappa * star α - z * (α - star kappa * w)
  let Q : ℂ := 1 - w * star (moebiusSymbol α kappa (star z))
  have hQ_re : 0 < Q.re := by
    have hnorm : ‖w * star (moebiusSymbol α kappa (star z))‖ < 1 := by
      rw [norm_mul, norm_star]
      exact (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hψsz).le (norm_nonneg w)).trans_lt
        ((mul_one ‖w‖).trans_lt (mem_ball_zero_iff.mp hw))
    have := Complex.re_le_norm (w * star (moebiusSymbol α kappa (star z)))
    dsimp only [Q]; simp only [sub_re, one_re]; linarith
  have hBQ : B = (1 - α * z) * Q := by
    calc B = 1 - w * star kappa * star α - z * (α - star kappa * w) := rfl
      _ = (1 - α * z) - (1 - α * z) * (w * (star kappa * (star α - z) / (1 - α * z))) := by
          rw [mul_left_comm (1 - α * z) w, ← mul_div_assoc, mul_div_cancel_left₀ _ h1az_ne]
          ring
      _ = (1 - α * z) * (1 - w * (star kappa * (star α - z) / (1 - α * z))) := by ring
      _ = (1 - α * z) * Q := by dsimp only [Q]; rw [hstar_ψ]
  have hB_cpow : B ^ (-(β + n + 2 : ℂ)) =
      (1 - α * z) ^ (-(β + n + 2 : ℂ)) * Q ^ (-(β + n + 2 : ℂ)) := by
    rw [hBQ]
    exact mul_cpow_of_re_pos h1az_re hQ_re (-(β + n + 2 : ℂ))
  have h1az_pow : (1 - α * z) ^ (-(β + 2 : ℂ)) / (1 - α * z) ^ n =
      (1 - α * z) ^ (-(β + n + 2 : ℂ)) := by
    rw [← Complex.cpow_natCast (1 - α * z) n,
      ← Complex.cpow_sub _ _ h1az_ne]
    congr 1; ring
  have harg_1az : (1 - α * z).arg ≠ Real.pi := fun h ↦ by
    linarith [(Complex.arg_eq_pi_iff.mp h).1]
  have harg_Q : Q.arg ≠ Real.pi := fun h ↦ by
    linarith [(Complex.arg_eq_pi_iff.mp h).1]
  have hc1 : star ((1 - star α * star z) ^ (-(β + 2 : ℂ))) =
      (1 - α * z) ^ (-(β + 2 : ℂ)) := by
    have hc := (Complex.cpow_conj (1 - α * z) (-(β + 2 : ℂ)) harg_1az).symm
    rw [show (starRingEnd ℂ) (-(β + 2 : ℂ)) = -(β + 2 : ℂ) by
          simp only [map_neg, map_add, Complex.conj_ofReal, map_ofNat],
        show (starRingEnd ℂ) (1 - α * z) = 1 - star α * star z by
          simp only [map_sub, map_one, map_mul, ← Complex.star_def]] at hc
    exact hc
  have hc2 : star ((1 - star w * moebiusSymbol α kappa (star z)) ^ (-(β + n + 2 : ℂ))) =
      Q ^ (-(β + n + 2 : ℂ)) := by
    have hc := (Complex.cpow_conj Q (-(β + n + 2 : ℂ)) harg_Q).symm
    have hexp : (starRingEnd ℂ) (-(β + n + 2 : ℂ)) = -(β + n + 2 : ℂ) := by
      simp only [map_neg, map_add, Complex.conj_ofReal, map_natCast, map_ofNat]
    have hbase : (starRingEnd ℂ) Q = 1 - star w * moebiusSymbol α kappa (star z) := by
      dsimp only [Q]
      simp only [map_sub, map_one, map_mul, ← Complex.star_def, star_star]
    rwa [hexp, hbase, ← Complex.star_def] at hc
  have hstar_c1 : star ((((1 - ‖α‖ ^ 2) ^ ((β + 2) / 2) : ℝ) : ℂ)) =
      (((1 - ‖α‖ ^ 2) ^ ((β + 2) / 2) : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  have hstar_prod : star (((β + 1 : ℝ) : ℂ) * ∏ i ∈ Finset.range n, ((β + 2 + i : ℝ) : ℂ)) =
      ((β + 1 : ℝ) : ℂ) * ∏ i ∈ Finset.range n, ((β + 2 + i : ℝ) : ℂ) := by
    simp only [star_mul', star_prod, Complex.star_def, Complex.conj_ofReal]
  have hpre : star (moebiusWeight β α 1 (star z)) =
      (((1 - ‖α‖ ^ 2) ^ ((β + 2) / 2) : ℝ) : ℂ) * (1 - α * z) ^ (-(β + 2 : ℂ)) := by
    rw [moebiusWeight_def, one_mul, star_mul', hstar_c1, hc1]
  have hker : star (weightedBergmanDerivKernel β n w (moebiusSymbol α kappa (star z))) =
      ((β + 1 : ℝ) : ℂ) * (∏ i ∈ Finset.range n, ((β + 2 + i : ℝ) : ℂ)) *
        (star kappa ^ n * (star α - z) ^ n / (1 - α * z) ^ n) *
        Q ^ (-(β + n + 2 : ℂ)) := by
    rw [weightedBergmanDerivKernel_def, star_mul', star_mul', hstar_prod, star_pow, hc2, hstar_ψ,
      div_pow, mul_pow]
  have hreord :
      ((((1 - ‖α‖ ^ 2) ^ ((β + 2) / 2) : ℝ) : ℂ) * (1 - α * z) ^ (-(β + 2 : ℂ))) *
        (((β + 1 : ℝ) : ℂ) * (∏ i ∈ Finset.range n, ((β + 2 + i : ℝ) : ℂ)) *
          (star kappa ^ n * (star α - z) ^ n / (1 - α * z) ^ n) *
          Q ^ (-(β + n + 2 : ℂ))) =
      ((β + 1 : ℝ) : ℂ) * (∏ i ∈ Finset.range n, ((β + 2 + i : ℝ) : ℂ)) *
        (((1 - ‖α‖ ^ 2) ^ ((β + 2) / 2) : ℝ) : ℂ) *
        star kappa ^ n * (star α - z) ^ n *
        (((1 - α * z) ^ (-(β + 2 : ℂ)) / (1 - α * z) ^ n) * Q ^ (-(β + n + 2 : ℂ))) := by
    ring
  rw [moebiusConjugation_apply_of_mem β α 1 kappa hα (by simp) hkappa _ hz,
    derivReproducingKernel_apply_of_mem β n w hw hψsz, star_mul, hpre, hker, mul_comm, hreord,
    h1az_pow, ← hB_cpow]

/-- Explicit formula for
`(weightedCompDiffOp β n hW) (moebiusConjugation β α 1 kappa K_{β,ξ}) z`. -/
theorem weightedCompDiffOp_moebiusConjugation_reproducingKernel {β : ℝ} [Fact (-1 < β)]
    (n : ℕ) {u ϑ : ℂ → ℂ} (hW : IsBoundedWeightedCompDiff β n u ϑ)
    {α kappa ξ z : ℂ} (hα : α ∈ ball (0 : ℂ) 1) (hkappa : ‖kappa‖ = 1)
    (hξ : ξ ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    weightedCompDiffOp β n hW
        (moebiusConjugation β α 1 kappa hα (by simp) hkappa (reproducingKernel β ξ hξ)) z =
      ((β + 1 : ℝ) : ℂ) * (∏ i ∈ Finset.range n, ((β + 2 + i : ℝ) : ℂ)) *
        (((1 - ‖α‖ ^ 2) ^ ((β + 2) / 2) : ℝ) : ℂ) *
        u z * (α - star kappa * ξ) ^ n *
        (1 - ξ * star kappa * star α - ϑ z * (α - star kappa * ξ)) ^ (-(β + n + 2 : ℂ)) := by
  have hϑz : ϑ z ∈ ball (0 : ℂ) 1 := hW.mapsTo hz
  rw [weightedCompDiffOp_apply_of_mem β n hW _ hz]
  let c₀ : ℂ := 1 - ξ * star kappa * star α
  let c₁ : ℂ := α - star kappa * ξ
  let C_pre : ℂ := ((β + 1 : ℝ) : ℂ) * (((1 - ‖α‖ ^ 2) ^ ((β + 2) / 2) : ℝ) : ℂ)
  have hc₀_re : 0 < c₀.re := by
    have hnorm : ‖ξ * star kappa * star α‖ < 1 := by
      rw [norm_mul, norm_mul, norm_star, norm_star, hkappa, mul_one]
      exact (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hα).le (norm_nonneg ξ)).trans_lt
        ((mul_one ‖ξ‖).trans_lt (mem_ball_zero_iff.mp hξ))
    have := Complex.re_le_norm (ξ * star kappa * star α)
    dsimp only [c₀]; simp only [sub_re, one_re]; linarith
  have hc₀_ne : c₀ ≠ 0 := fun h ↦ by simp [h] at hc₀_re
  have hc_lt : ‖c₁ / c₀‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr hc₀_ne)]
    exact norm_sub_star_mul_lt_norm_one_sub hα hξ hkappa
  have hc_ϑ : ‖(c₁ / c₀) * ϑ z‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hϑz).le (norm_nonneg _)).trans_lt
      ((mul_one ‖c₁ / c₀‖).trans_lt hc_lt)
  have hev : (moebiusConjugation β α 1 kappa hα (by simp) hkappa
        (reproducingKernel β ξ hξ) : ℂ → ℂ) =ᶠ[𝓝 (ϑ z)]
      fun ζ : ℂ ↦ (C_pre * c₀ ^ (-(β + 2 : ℂ))) *
        (1 - (c₁ / c₀) * ζ) ^ (-(β + 2 : ℂ)) := by
    filter_upwards [isOpen_ball.mem_nhds hϑz] with ζ hζ
    rw [← derivReproducingKernel_zero β ξ hξ]
    have hm := moebiusConjugation_derivReproducingKernel (β := β) 0 hα hkappa hξ hζ
    simp only [Finset.range_zero, Finset.prod_empty, mul_one, pow_zero, CharP.cast_eq_zero,
      add_zero] at hm
    have h1q_re : 0 < (1 - (c₁ / c₀) * ζ).re := by
      have hnorm : ‖(c₁ / c₀) * ζ‖ < 1 := by
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hζ).le (norm_nonneg _)).trans_lt
          ((mul_one ‖c₁ / c₀‖).trans_lt hc_lt)
      have := Complex.re_le_norm ((c₁ / c₀) * ζ)
      simp only [sub_re, one_re]; linarith
    have hfac : 1 - ξ * star kappa * star α - ζ * (α - star kappa * ξ) =
        c₀ * (1 - (c₁ / c₀) * ζ) := by
      calc 1 - ξ * star kappa * star α - ζ * (α - star kappa * ξ)
          = c₀ - c₁ * ζ := by dsimp only [c₀, c₁]; ring
        _ = c₀ - (c₀ * (c₁ / c₀)) * ζ := by rw [mul_div_cancel₀ _ hc₀_ne]
        _ = c₀ * (1 - (c₁ / c₀) * ζ) := by ring
    rw [hm, hfac, mul_cpow_of_re_pos hc₀_re h1q_re (-(β + 2 : ℂ))]
    dsimp only [C_pre]
    ring
  rw [hev.iteratedDeriv_eq n, iteratedDeriv_const_mul_field,
    iteratedDeriv_one_sub_mul_cpow n (β + 2 : ℂ) (c₁ / c₀) hc_ϑ]
  have h1q_ϑ_re : 0 < (1 - (c₁ / c₀) * ϑ z).re := by
    have := Complex.re_le_norm ((c₁ / c₀) * ϑ z)
    simp only [sub_re, one_re]; linarith
  have hfac_ϑ : c₀ - c₁ * ϑ z = c₀ * (1 - (c₁ / c₀) * ϑ z) := by
    field_simp [hc₀_ne]
  have hcpow_ϑ : (c₀ - c₁ * ϑ z) ^ (-(β + n + 2 : ℂ)) =
      c₀ ^ (-(β + n + 2 : ℂ)) * (1 - (c₁ / c₀) * ϑ z) ^ (-(β + n + 2 : ℂ)) := by
    rw [hfac_ϑ]
    exact mul_cpow_of_re_pos hc₀_re h1q_ϑ_re (-(β + n + 2 : ℂ))
  have hc₀_pow : c₀ ^ (-(β + 2 : ℂ)) / c₀ ^ n = c₀ ^ (-(β + n + 2 : ℂ)) := by
    rw [← Complex.cpow_natCast c₀ n, ← Complex.cpow_sub _ _ hc₀_ne]
    congr 1; ring
  have hprod_cast : (∏ i ∈ Finset.range n, ((β + 2 : ℂ) + i)) =
      ∏ i ∈ Finset.range n, ((β + 2 + i : ℝ) : ℂ) :=
    Finset.prod_congr rfl fun i _ ↦ by push_cast; ring
  rw [show -((β + 2 : ℂ) + n) = -(β + n + 2 : ℂ) by ring, div_pow, hprod_cast,
    show u z * (C_pre * c₀ ^ (-(β + 2 : ℂ)) *
        ((∏ i ∈ Finset.range n, ((β + 2 + i : ℝ) : ℂ)) * (c₁ ^ n / c₀ ^ n) *
          (1 - (c₁ / c₀) * ϑ z) ^ (-(β + n + 2 : ℂ)))) =
      C_pre * (∏ i ∈ Finset.range n, ((β + 2 + i : ℝ) : ℂ)) * u z * c₁ ^ n *
        ((c₀ ^ (-(β + 2 : ℂ)) / c₀ ^ n) * (1 - (c₁ / c₀) * ϑ z) ^ (-(β + n + 2 : ℂ))) by ring,
    hc₀_pow, ← hcpow_ϑ,
    show c₀ - c₁ * ϑ z = 1 - ξ * star kappa * star α - ϑ z * (α - star kappa * ξ) by
      dsimp only [c₀, c₁]; ring]
  dsimp only [C_pre, c₁]
  ring

end MoebiusConjugation

end DiskWeightedBergmanSpace

end Complex
