/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import TauCeti.Analysis.PositiveDefinite.Kernel.Universal
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

import PaperLib.Analysis.PositiveDefinite.AnalyticClosure
import PaperLib.Analysis.PositiveDefinite.CocompactEmbedding
import PaperLib.Topology.ContinuousMap.Cocompact.Density
import PaperLib.Topology.ContinuousMap.Cocompact.Order
import PaperLib.Topology.ContinuousMap.ExtremePoints
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Normed.Module.Annihilator
import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov
import TauCeti.MeasureTheory.Function.AEEqOfIntegral.Continuous
import TauCeti.Topology.Algebra.OrthogonalGroup

/-!
# $C_0$-Kernels, Signed Jordan–Riesz Representation, $L^1$ Annihilators, and Gaussian $C_0$-Density

Develops $C_0$-kernels (`PositiveDefinite.IsC0Kernel`), $C_0$-dense kernels
(`PositiveDefinite.IsC0DenseKernel`, distinct from the signed-measure ISPD predicate
`MeasureTheory.SignedMeasure.IsC0UniversalKernel`), the scalar `C₀(X, ℝ)` wrapper
`RKHS.toZeroAtInftyContinuousMap` (factored onto `RKHS.toZeroAtInftyCLM`),
locally compact signed Jordan–Riesz representation
(`exists_regular_isFiniteMeasure_sub_integral_eq`),
$L^1$ annihilator theorems for $C_0$-dense RKHSs, Gaussian $C_0$-density on closed subsets
and `Matrix.specialOrthogonalGroup (Fin N) ℝ`, and non-vacuity/sharpness witnesses.

## Main declarations

* `PositiveDefinite.IsC0Kernel`, `PositiveDefinite.isC0Kernel_def`,
  `PositiveDefinite.isC0Kernel_iff`, `PositiveDefinite.isC0Kernel_of_continuous`,
  `PositiveDefinite.isC0Kernel_comp_homeomorph_iff`, `PositiveDefinite.IsC0DenseKernel`,
  `PositiveDefinite.isC0DenseKernel_def`, `PositiveDefinite.isC0DenseKernel_iff`,
  `PositiveDefinite.isC0DenseKernel_comp_homeomorph_iff`,
  `PositiveDefinite.isC0DenseKernel_iff_continuous_and_isUniversalKernel`,
  `PositiveDefinite.isC0DenseKernel_iff_isUniversalKernel`.
* `RKHS.toZeroAtInftyContinuousMap`, `RKHS.toZeroAtInftyContinuousMap_def`,
  `RKHS.toZeroAtInftyContinuousMap_apply`, `RKHS.toZeroAtInftyContinuousMap_injective`,
  `RKHS.norm_toZeroAtInftyContinuousMap_le_of_diag_le`,
  `RKHS.opNorm_toZeroAtInftyContinuousMap_le_of_diag_le`,
  `RKHS.norm_toZeroAtInftyContinuousMap_le_sqrt_sSup`.
* `MeasureTheory.exists_regular_isFiniteMeasure_sub_integral_eq`.
* `PositiveDefinite.IsC0DenseKernel.forall_integral_c0_mul_eq_zero`,
  `PositiveDefinite.IsC0DenseKernel.ae_eq_zero_of_forall_integral_mul_eq_zero`,
  `PositiveDefinite.IsC0DenseKernel.ae_eq_zero_of_forall_integral_mul_eq_zero_of_regular`,
  `RKHS.ae_eq_zero_of_forall_integral_mul_eq_zero`,
  `RKHS.ae_eq_zero_of_forall_integral_mul_eq_zero_of_regular`.
* `PositiveDefinite.gaussianKernel`, `PositiveDefinite.gaussianKernel_def`,
  `PositiveDefinite.gaussianKernel_self`, `PositiveDefinite.contDiff_gaussianKernel`,
  `PositiveDefinite.posSemidef_gaussianKernel`,
  `PositiveDefinite.isC0Kernel_gaussianKernel_subtype`,
  `PositiveDefinite.isC0DenseKernel_gaussianKernel_subtype`,
  `PositiveDefinite.isC0DenseKernel_gaussianKernel`,
  `PositiveDefinite.isUniversalKernel_gaussianKernel_subtype`,
  `PositiveDefinite.specialOrthogonalKernel`, `PositiveDefinite.specialOrthogonalKernel_def`,
  `PositiveDefinite.specialOrthogonalKernel_self`,
  `PositiveDefinite.posSemidef_specialOrthogonalKernel`,
  `PositiveDefinite.contDiff_specialOrthogonalTraceExp`,
  `PositiveDefinite.isC0DenseKernel_specialOrthogonalKernel`,
  `PositiveDefinite.isUniversalKernel_specialOrthogonalKernel`.
* `PositiveDefinite.isC0DenseKernel_gaussianKernel_Icc_zero_one`,
  `PositiveDefinite.isUniversalKernel_gaussianKernel_Icc_zero_one`,
  `PositiveDefinite.isC0DenseKernel_gaussianKernel_real`,
  `PositiveDefinite.not_isC0Kernel_const_one_real`,
  `PositiveDefinite.not_isC0DenseKernel_const_one_finTwo`.

## References

* Xiaoda Qu, Xiran Fan, Baba C. Vemuri, *Kernel Stein Discrepancy on Lie Groups: Theory and
  Applications*, arXiv:2305.12551 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set TauCeti Topology
open scoped BoundedContinuousFunction CompactlySupported MatrixOrder
open scoped InnerProductSpace ZeroAtInfty

/-! ### 1. $C_0$-Kernels, $C_0$-Density, and RKHS Embedding -/

namespace PositiveDefinite

section C0KernelDefs

variable {X : Type*} [TopologicalSpace X]

/-- A real kernel `k : X → X → ℝ` is a *$C_0$-kernel* if it is jointly continuous, every section
`k x` vanishes at infinity along `cocompact X`, and its diagonal `x ↦ k x x` is bounded above. -/
@[expose] def IsC0Kernel (k : X → X → ℝ) : Prop :=
  Continuous (uncurry k) ∧ (∀ x : X, Tendsto (k x) (cocompact X) (𝓝 0)) ∧
    BddAbove (Set.range fun x : X ↦ k x x)

/-- Definitional unfolding of `PositiveDefinite.IsC0Kernel`. -/
theorem isC0Kernel_def (k : X → X → ℝ) : IsC0Kernel k ↔ Continuous (uncurry k) ∧
    (∀ x : X, Tendsto (k x) (cocompact X) (𝓝 0)) ∧ BddAbove (Set.range fun x : X ↦ k x x) :=
  Iff.rfl

/-- Characterization of `PositiveDefinite.IsC0Kernel`. -/
@[grind =]
theorem isC0Kernel_iff (k : X → X → ℝ) : IsC0Kernel k ↔ Continuous (uncurry k) ∧
    (∀ x : X, Tendsto (k x) (cocompact X) (𝓝 0)) ∧ BddAbove (Set.range fun x : X ↦ k x x) :=
  Iff.rfl

/-- Joint continuity of a $C_0$-kernel. -/
theorem IsC0Kernel.continuous {k : X → X → ℝ} (hk : IsC0Kernel k) : Continuous (uncurry k) := hk.1

/-- Sectionwise continuity of a $C_0$-kernel. -/
theorem IsC0Kernel.continuous_section {k : X → X → ℝ} (hk : IsC0Kernel k) (x : X) :
    Continuous (k x) := hk.1.comp (continuous_const.prodMk continuous_id)

/-- Each section `k x` of a $C_0$-kernel tends to `0` along `cocompact X`. -/
theorem IsC0Kernel.tendsto_cocompact {k : X → X → ℝ} (hk : IsC0Kernel k) (x : X) :
    Tendsto (k x) (cocompact X) (𝓝 0) := hk.2.1 x

/-- Diagonal boundedness above of a $C_0$-kernel. -/
theorem IsC0Kernel.bddAbove_diag {k : X → X → ℝ} (hk : IsC0Kernel k) :
    BddAbove (Set.range fun x : X ↦ k x x) := hk.2.2

/-- View the `x`-section `k x` of a $C_0$-kernel as an element of `C₀(X, ℝ)`. -/
@[expose] def IsC0Kernel.sectionC0 {k : X → X → ℝ} (hk : IsC0Kernel k) (x : X) : C₀(X, ℝ) where
  toFun := k x
  continuous_toFun := hk.continuous_section x
  zero_at_infty' := hk.tendsto_cocompact x

/-- Pointwise evaluation of `IsC0Kernel.sectionC0`. -/
@[simp, grind =]
theorem IsC0Kernel.sectionC0_apply {k : X → X → ℝ} (hk : IsC0Kernel k) (x y : X) :
    hk.sectionC0 x y = k x y := rfl

/-- Nonnegative scalar multiplication preserves `IsC0Kernel`. -/
theorem IsC0Kernel.const_mul_of_nonneg {k : X → X → ℝ} (hk : IsC0Kernel k) {c : ℝ} (hc : 0 ≤ c) :
    IsC0Kernel (fun x y ↦ c * k x y) := by
  refine ⟨continuous_const.mul hk.continuous,
    fun x ↦ by simpa only [mul_zero] using (hk.tendsto_cocompact x).const_mul c, ?_⟩
  obtain ⟨M, hM⟩ := hk.bddAbove_diag
  exact ⟨c * M, by rintro _ ⟨x, rfl⟩; exact mul_le_mul_of_nonneg_left (hM ⟨x, rfl⟩) hc⟩

/-- On a compact space, every jointly continuous real kernel is a $C_0$-kernel. -/
theorem isC0Kernel_of_continuous [CompactSpace X] {k : X → X → ℝ}
    (hk : Continuous (uncurry k)) : IsC0Kernel k := by
  obtain ⟨M, hM⟩ := (isCompact_univ.image (hk.comp (continuous_id.prodMk continuous_id))).bddAbove
  exact ⟨hk, fun _ ↦ by simp, ⟨M, by rintro _ ⟨x, rfl⟩; exact hM ⟨x, trivial, rfl⟩⟩⟩

/-- A real kernel `k : X → X → ℝ` is *$C_0$-dense* ($C_0$-universal in the dense-span sense) if it
is a $C_0$-kernel and the linear span of its sections `k x` in `C₀(X, ℝ)` is dense in `C₀(X, ℝ)`
(distinct from the signed-measure ISPD predicate `MeasureTheory.SignedMeasure.IsC0UniversalKernel`).
-/
@[expose] def IsC0DenseKernel (k : X → X → ℝ) : Prop :=
  IsC0Kernel k ∧ Dense (Submodule.span ℝ {f : C₀(X, ℝ) | ∃ x, ⇑f = k x} : Set C₀(X, ℝ))

/-- Definitional unfolding of `PositiveDefinite.IsC0DenseKernel`. -/
theorem isC0DenseKernel_def (k : X → X → ℝ) : IsC0DenseKernel k ↔
    IsC0Kernel k ∧ Dense (Submodule.span ℝ {f : C₀(X, ℝ) | ∃ x, ⇑f = k x} : Set C₀(X, ℝ)) :=
  Iff.rfl

/-- Characterization of `PositiveDefinite.IsC0DenseKernel`. -/
@[grind =]
theorem isC0DenseKernel_iff (k : X → X → ℝ) : IsC0DenseKernel k ↔
    IsC0Kernel k ∧ Dense (Submodule.span ℝ {f : C₀(X, ℝ) | ∃ x, ⇑f = k x} : Set C₀(X, ℝ)) :=
  Iff.rfl

/-- Underlying `IsC0Kernel` property of a $C_0$-dense kernel. -/
theorem IsC0DenseKernel.isC0Kernel {k : X → X → ℝ} (hk : IsC0DenseKernel k) :
    IsC0Kernel k := hk.1

/-- Density of the span of sections of a $C_0$-dense kernel in `C₀(X, ℝ)`. -/
theorem IsC0DenseKernel.dense_span {k : X → X → ℝ} (hk : IsC0DenseKernel k) :
    Dense (Submodule.span ℝ {f : C₀(X, ℝ) | ∃ x, ⇑f = k x} : Set C₀(X, ℝ)) := hk.2

/-- Strictly positive scaling preserves `IsC0DenseKernel`. -/
theorem IsC0DenseKernel.const_mul_of_pos {k : X → X → ℝ} (hk : IsC0DenseKernel k)
    {c : ℝ} (hc : 0 < c) : IsC0DenseKernel (fun x y ↦ c * k x y) := by
  refine ⟨hk.isC0Kernel.const_mul_of_nonneg hc.le, ?_⟩
  have hspan : Submodule.span ℝ {f : C₀(X, ℝ) | ∃ x, ⇑f = fun y ↦ c * k x y} =
      Submodule.span ℝ {f : C₀(X, ℝ) | ∃ x, ⇑f = k x} := by
    apply le_antisymm <;> refine Submodule.span_le.mpr ?_
    · rintro f ⟨x, hx⟩; rw [show f = c • (c⁻¹ • f) by ext y; simp [hc.ne']]
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨x, by ext y; simp [hx, hc.ne']⟩)
    · rintro f ⟨x, hx⟩; rw [show f = c⁻¹ • (c • f) by ext y; simp [hc.ne']]
      exact Submodule.smul_mem _ c⁻¹ (Submodule.subset_span ⟨x, by ext y; simp [hx]⟩)
  exact hspan ▸ hk.dense_span

end C0KernelDefs

section TransferAndCompact

private lemma dense_span_congr {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (T : A ≃ₗᵢ[ℝ] B) (S₁ : Set A) (S₂ : Set B)
    (h12 : ∀ a ∈ S₁, T a ∈ S₂) (h21 : ∀ b ∈ S₂, T.symm b ∈ S₁) :
    Dense (Submodule.span ℝ S₁ : Set A) ↔ Dense (Submodule.span ℝ S₂ : Set B) := by
  have hsub : Submodule.map T.toLinearMap (Submodule.span ℝ S₁) = Submodule.span ℝ S₂ := by
    rw [Submodule.map_span]; congr 1; ext b
    exact ⟨by rintro ⟨a, ha, rfl⟩; exact h12 a ha,
      fun hb ↦ ⟨T.symm b, h21 b hb, T.apply_symm_apply b⟩⟩
  have himg : (T : A → B) '' (Submodule.span ℝ S₁ : Set A) = (Submodule.span ℝ S₂ : Set B) := by
    rw [← hsub]; ext b; simp
  rw [← himg]; exact T.toHomeomorph.isDenseEmbedding.dense_image.symm

/-- Pullback along a homeomorphism `e : X ≃ₜ Y` preserves and reflects `IsC0Kernel`. -/
theorem isC0Kernel_comp_homeomorph_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (k : Y → Y → ℝ) :
    IsC0Kernel (fun x₁ x₂ ↦ k (e x₁) (e x₂)) ↔ IsC0Kernel k := by
  refine ⟨fun hk ↦ ⟨?_, fun y ↦ ?_, ?_⟩, fun hk ↦ ⟨?_, fun x ↦ ?_, ?_⟩⟩
  · rw [show uncurry k = uncurry (fun x₁ x₂ ↦ k (e x₁) (e x₂)) ∘
        fun p : Y × Y ↦ (e.symm p.1, e.symm p.2) from by ext ⟨y₁, y₂⟩; simp]
    exact hk.continuous.comp ((e.symm.continuous.comp continuous_fst).prodMk
      (e.symm.continuous.comp continuous_snd))
  · rw [show k y = (fun x ↦ k (e (e.symm y)) (e x)) ∘ e.symm from by ext y'; simp]
    exact (hk.tendsto_cocompact (e.symm y)).comp (cocompact_tendsto e.symm.toCocompactMap)
  · obtain ⟨M, hM⟩ := hk.bddAbove_diag
    exact ⟨M, by rintro _ ⟨y, rfl⟩; simpa using hM ⟨e.symm y, rfl⟩⟩
  · exact hk.continuous.comp ((e.continuous.comp continuous_fst).prodMk
      (e.continuous.comp continuous_snd))
  · exact (hk.tendsto_cocompact (e x)).comp (cocompact_tendsto e.toCocompactMap)
  · obtain ⟨M, hM⟩ := hk.bddAbove_diag; exact ⟨M, by rintro _ ⟨x, rfl⟩; exact hM ⟨e x, rfl⟩⟩

/-- Pullback along a homeomorphism `e : X ≃ₜ Y` preserves and reflects `IsC0DenseKernel`. -/
theorem isC0DenseKernel_comp_homeomorph_iff {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (k : Y → Y → ℝ) :
    IsC0DenseKernel (fun x₁ x₂ ↦ k (e x₁) (e x₂)) ↔ IsC0DenseKernel k := by
  rw [isC0DenseKernel_iff, isC0DenseKernel_iff, isC0Kernel_comp_homeomorph_iff]
  exact and_congr_right fun _ ↦ dense_span_congr (ZeroAtInftyContinuousMap.congrLeft ℝ ℝ e) _ _
    (by rintro f ⟨x, h⟩; exact ⟨e x, funext fun y ↦ by simpa using congrFun h (e.symm y)⟩)
    (by rintro g ⟨y, h⟩; exact ⟨e.symm y, funext fun x ↦ by simpa using congrFun h (e x)⟩)

/-- On a compact space, `IsC0DenseKernel k` is equivalent to joint continuity of `k` together
with `TauCeti.IsUniversalKernel k`. -/
theorem isC0DenseKernel_iff_continuous_and_isUniversalKernel {X : Type*} [TopologicalSpace X]
    [CompactSpace X] (k : X → X → ℝ) :
    IsC0DenseKernel k ↔ Continuous (uncurry k) ∧ IsUniversalKernel k := by
  rw [isC0DenseKernel_iff, isUniversalKernel_def]
  have hd : Dense (Submodule.span ℝ {f : C(X, ℝ) | ∃ x, ⇑f = k x} : Set C(X, ℝ)) ↔
      Dense (Submodule.span ℝ {g : C₀(X, ℝ) | ∃ x, ⇑g = k x} : Set C₀(X, ℝ)) :=
    dense_span_congr (ContinuousMap.liftZeroAtInftyLinearIsometryEquiv X ℝ ℝ) _ _
      (by rintro f ⟨x, hfx⟩; exact ⟨x, funext fun y ↦ by simpa using congrFun hfx y⟩)
      (by rintro g ⟨x, hgx⟩; exact ⟨x, funext fun y ↦ by simpa using congrFun hgx y⟩)
  exact ⟨fun ⟨hk, h⟩ ↦ ⟨hk.continuous, hd.mpr h⟩,
    fun ⟨hc, h⟩ ↦ ⟨isC0Kernel_of_continuous hc, hd.mp h⟩⟩

/-- On a compact space, any jointly continuous kernel is $C_0$-dense iff it is universal. -/
theorem isC0DenseKernel_iff_isUniversalKernel {X : Type*} [TopologicalSpace X]
    [CompactSpace X] {k : X → X → ℝ} (hkc : Continuous (uncurry k)) :
    IsC0DenseKernel k ↔ IsUniversalKernel k := by
  rw [isC0DenseKernel_iff_continuous_and_isUniversalKernel]; exact and_iff_right hkc

end TransferAndCompact

end PositiveDefinite

namespace RKHS

section C0Embedding

variable {X H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ] [CompleteSpace H]

/-- Symmetry identity `kerFun H x 1 y = kernel H x y 1` for scalar real RKHSs. -/
theorem kerFun_one_eq_kernel (x y : X) : kerFun H x 1 y = kernel H x y 1 := by
  calc kerFun H x 1 y = ⟪(1 : ℝ), kerFun H x 1 y⟫_ℝ := by simp [RCLike.inner_apply]
    _ = ⟪kerFun H y 1, kerFun H x 1⟫_ℝ := (kerFun_inner y 1 (kerFun H x 1)).symm
    _ = ⟪kerFun H x 1, kerFun H y 1⟫_ℝ := real_inner_comm _ _
    _ = ⟪(1 : ℝ), kerFun H y 1 x⟫_ℝ := kerFun_inner x 1 (kerFun H y 1)
    _ = kernel H x y 1 := by simp [RCLike.inner_apply, kerFun_apply]

private lemma norm_kernel_diag_eq (x : X) : ‖kernel H x x‖ = kernel H x x 1 := by
  have hnn : 0 ≤ kernel H x x 1 := by
    rw [show kernel H x x 1 = ‖kerFun H x 1‖ ^ 2 by
      rw [← real_inner_self_eq_norm_sq, kerFun_inner]; simp [kerFun_apply]]
    positivity
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ hnn fun r ↦ ?_)
    (by simpa [Real.norm_eq_abs, abs_of_nonneg hnn] using (kernel H x x).le_opNorm (1 : ℝ))
  rw [show kernel H x x r = r * kernel H x x 1 by
    simpa [smul_eq_mul] using map_smul (kernel H x x) r 1, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn, mul_comm]

variable [TopologicalSpace X]

/-- Continuity of the operator-valued kernel `RKHS.kernel H` for a $C_0$-kernel RKHS. -/
theorem continuous_kernel_of_isC0Kernel
    (hk : PositiveDefinite.IsC0Kernel (fun x y : X ↦ kernel H x y 1)) :
    Continuous (fun p : X × X ↦ kernel H p.1 p.2) := by
  have hcomp : (fun p : X × X ↦ kernel H p.1 p.2) =
      ContinuousLinearMap.mul ℝ ℝ ∘ uncurry (fun x y : X ↦ kernel H x y 1) := by
    refine funext fun p ↦ ContinuousLinearMap.ext fun r ↦ ?_
    change kernel H p.1 p.2 r = kernel H p.1 p.2 1 * r
    simpa [smul_eq_mul, mul_comm] using map_smul (kernel H p.1 p.2) r (1 : ℝ)
  rw [hcomp]; exact (ContinuousLinearMap.mul ℝ ℝ).continuous.comp hk.continuous

private lemma bdd_of_isC0Kernel
    (hk : PositiveDefinite.IsC0Kernel (fun x y : X ↦ kernel H x y 1)) :
    ∃ M : ℝ, ∀ x : X, ‖kernel H x x‖ ≤ M := by
  obtain ⟨C, hC⟩ := hk.bddAbove_diag
  exact ⟨C, fun x ↦ (norm_kernel_diag_eq x).trans_le (hC ⟨x, rfl⟩)⟩

private lemma tendsto_kerFun_of_isC0Kernel
    (hk : PositiveDefinite.IsC0Kernel (fun x y : X ↦ kernel H x y 1))
    (x : X) (v : ℝ) :
    Tendsto (fun y : X ↦ kernel H y x v) (cocompact X) (𝓝 0) := by
  have heq : (fun y : X ↦ kernel H y x v) = fun y : X ↦ v * kernel H x y 1 := by
    ext y
    rw [show kernel H y x v = v * kernel H y x 1 by
      simpa [smul_eq_mul] using map_smul (kernel H y x) v 1,
      show kernel H y x 1 = kernel H x y 1 by rw [← kerFun_one_eq_kernel x y, kerFun_apply]]
  rw [heq]
  simpa only [mul_zero] using (hk.tendsto_cocompact x).const_mul v

/-- Every element of a scalar real $C_0$-kernel RKHS vanishes at infinity along `cocompact X`,
factored onto `RKHS.tendsto_cocompact_of_kerFun`. -/
theorem tendsto_cocompact_of_isC0Kernel
    (hk : PositiveDefinite.IsC0Kernel (fun x y : X ↦ kernel H x y 1)) (f : H) :
    Tendsto (⇑f) (cocompact X) (𝓝 0) :=
  tendsto_cocompact_of_kerFun (bdd_of_isC0Kernel hk) (tendsto_kerFun_of_isC0Kernel hk) f

/-- Canonical bounded linear embedding `H →L[ℝ] C₀(X, ℝ)` for a scalar $C_0$-kernel RKHS,
factored onto `RKHS.toZeroAtInftyCLM`. -/
def toZeroAtInftyContinuousMap (hk : PositiveDefinite.IsC0Kernel (fun x y : X ↦ kernel H x y 1)) :
    H →L[ℝ] C₀(X, ℝ) :=
  toZeroAtInftyCLM (continuous_kernel_of_isC0Kernel hk)
    (bdd_of_isC0Kernel hk) (tendsto_kerFun_of_isC0Kernel hk)

/-- Pointwise evaluation of `RKHS.toZeroAtInftyContinuousMap`. -/
@[simp, grind =]
theorem toZeroAtInftyContinuousMap_apply
    (hk : PositiveDefinite.IsC0Kernel (fun x y : X ↦ kernel H x y 1)) (f : H) (x : X) :
    toZeroAtInftyContinuousMap hk f x = f x :=
  toZeroAtInftyCLM_apply (continuous_kernel_of_isC0Kernel hk)
    (bdd_of_isC0Kernel hk) (tendsto_kerFun_of_isC0Kernel hk) f x

/-- Definitional characterization of `RKHS.toZeroAtInftyContinuousMap`. -/
theorem toZeroAtInftyContinuousMap_def
    (hk : PositiveDefinite.IsC0Kernel (fun x y : X ↦ kernel H x y 1)) (f : H) :
    (toZeroAtInftyContinuousMap hk f : X → ℝ) = f :=
  funext (toZeroAtInftyContinuousMap_apply hk f)

/-- Injectivity of `RKHS.toZeroAtInftyContinuousMap`. -/
theorem toZeroAtInftyContinuousMap_injective
    (hk : PositiveDefinite.IsC0Kernel (fun x y : X ↦ kernel H x y 1)) :
    Function.Injective (toZeroAtInftyContinuousMap hk) :=
  toZeroAtInftyCLM_injective (continuous_kernel_of_isC0Kernel hk)
    (bdd_of_isC0Kernel hk) (tendsto_kerFun_of_isC0Kernel hk)

/-- Uniform sup-norm bound for elements of a $C_0$-kernel RKHS under a diagonal bound `C`. -/
theorem norm_toZeroAtInftyContinuousMap_le_of_diag_le
    (hk : PositiveDefinite.IsC0Kernel (fun x y : X ↦ kernel H x y 1)) {C : ℝ}
    (hC : ∀ x : X, kernel H x x 1 ≤ C) (f : H) :
    ‖toZeroAtInftyContinuousMap hk f‖ ≤ √C * ‖f‖ := by
  rcases isEmpty_or_nonempty X with _ | ⟨⟨x₀⟩⟩
  · have hf : f = 0 := RKHS.ext fun x ↦ isEmptyElim x
    simp [hf]
  · have hnn : 0 ≤ kernel H x₀ x₀ 1 := by
      rw [show kernel H x₀ x₀ 1 = ‖kerFun H x₀ 1‖ ^ 2 by
        rw [← real_inner_self_eq_norm_sq, kerFun_inner]; simp [kerFun_apply]]
      positivity
    exact norm_toZeroAtInftyCLM_apply_le (continuous_kernel_of_isC0Kernel hk)
      (bdd_of_isC0Kernel hk) (tendsto_kerFun_of_isC0Kernel hk)
      (hnn.trans (hC x₀)) (fun x ↦ (norm_kernel_diag_eq x).trans_le (hC x)) f

/-- Operator norm bound for `RKHS.toZeroAtInftyContinuousMap` under a diagonal bound `C`. -/
theorem opNorm_toZeroAtInftyContinuousMap_le_of_diag_le
    (hk : PositiveDefinite.IsC0Kernel (fun x y : X ↦ kernel H x y 1)) {C : ℝ}
    (hC : ∀ x : X, kernel H x x 1 ≤ C) : ‖toZeroAtInftyContinuousMap hk‖ ≤ √C :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg C)
    (norm_toZeroAtInftyContinuousMap_le_of_diag_le hk hC)

/-- Uniform sup-norm bound in terms of the diagonal supremum. -/
theorem norm_toZeroAtInftyContinuousMap_le_sqrt_sSup
    (hk : PositiveDefinite.IsC0Kernel (fun x y : X ↦ kernel H x y 1)) (f : H) :
    ‖toZeroAtInftyContinuousMap hk f‖ ≤ √(sSup (Set.range fun x : X ↦ kernel H x x 1)) * ‖f‖ :=
  norm_toZeroAtInftyContinuousMap_le_of_diag_le hk
    (fun x ↦ le_csSup hk.bddAbove_diag ⟨x, rfl⟩) f

end C0Embedding

end RKHS

/-! ### 2. Locally Compact Signed Jordan–Riesz Representation -/

namespace MeasureTheory

section JordanRieszC0

variable {X : Type*} [TopologicalSpace X]

private lemma c0_norm_le_of_nonneg_le {f g : C₀(X, ℝ)} (hg0 : 0 ≤ g) (hgf : g ≤ f) :
    ‖g‖ ≤ ‖f‖ :=
  (ZeroAtInftyContinuousMap.norm_le (norm_nonneg f)).mpr fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hg0 x)]
    exact (hgf x).trans ((le_abs_self _).trans (ZeroAtInftyContinuousMap.norm_coe_le_norm f x))

private def dualPosEnvelope (Λ : StrongDual ℝ C₀(X, ℝ)) (f : C₀(X, ℝ)) : ℝ :=
  sSup {r : ℝ | ∃ g : C₀(X, ℝ), 0 ≤ g ∧ g ≤ f ∧ Λ g = r}

private theorem dualPosEnvelope_bddAbove (Λ : StrongDual ℝ C₀(X, ℝ)) (f : C₀(X, ℝ)) :
    BddAbove {r : ℝ | ∃ g : C₀(X, ℝ), 0 ≤ g ∧ g ≤ f ∧ Λ g = r} := by
  refine ⟨‖Λ‖ * ‖f‖, ?_⟩
  rintro _ ⟨g, hg0, hgf, rfl⟩
  exact (le_abs_self _).trans ((Λ.le_opNorm g).trans
    (mul_le_mul_of_nonneg_left (c0_norm_le_of_nonneg_le hg0 hgf) (norm_nonneg Λ)))

private theorem dualPosEnvelope_nonempty (Λ : StrongDual ℝ C₀(X, ℝ)) {f : C₀(X, ℝ)}
    (hf : 0 ≤ f) : {r : ℝ | ∃ g : C₀(X, ℝ), 0 ≤ g ∧ g ≤ f ∧ Λ g = r}.Nonempty :=
  ⟨0, 0, le_rfl, hf, map_zero Λ⟩

private theorem dualPosEnvelope_add (Λ : StrongDual ℝ C₀(X, ℝ)) {f₁ f₂ : C₀(X, ℝ)}
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) :
    dualPosEnvelope Λ (f₁ + f₂) = dualPosEnvelope Λ f₁ + dualPosEnvelope Λ f₂ := by
  refine le_antisymm ?_ ?_
  · refine csSup_le (dualPosEnvelope_nonempty Λ (fun x ↦ add_nonneg (hf₁ x) (hf₂ x))) ?_
    rintro _ ⟨g, hg0, hgf, rfl⟩
    let g₁ : C₀(X, ℝ) := g ⊓ f₁; let g₂ : C₀(X, ℝ) := g - g₁
    have hg₂f : g₂ ≤ f₂ := fun x ↦ by
      have hgx : g x ≤ f₁ x + f₂ x := hgf x
      change g x - min (g x) (f₁ x) ≤ f₂ x
      rcases le_total (g x) (f₁ x) with h | h
      · rw [min_eq_left h, sub_self]; exact hf₂ x
      · rw [min_eq_right h]; linarith
    rw [show g = g₁ + g₂ from (add_sub_cancel g₁ g).symm, map_add]
    exact add_le_add (le_csSup (dualPosEnvelope_bddAbove Λ f₁) ⟨g₁, le_inf hg0 hf₁, inf_le_right,
      rfl⟩) (le_csSup (dualPosEnvelope_bddAbove Λ f₂)
        ⟨g₂, fun x ↦ sub_nonneg.mpr (min_le_left _ _), hg₂f, rfl⟩)
  · rw [← le_sub_iff_add_le]; refine csSup_le (dualPosEnvelope_nonempty Λ hf₁) ?_
    rintro _ ⟨g₁, hg₁0, hg₁f, rfl⟩; rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
    refine csSup_le (dualPosEnvelope_nonempty Λ hf₂) ?_
    rintro _ ⟨g₂, hg₂0, hg₂f, rfl⟩; rw [le_sub_iff_add_le, add_comm, ← map_add]
    exact le_csSup (dualPosEnvelope_bddAbove Λ (f₁ + f₂))
      ⟨g₁ + g₂, fun x ↦ add_nonneg (hg₁0 x) (hg₂0 x), fun x ↦ add_le_add (hg₁f x) (hg₂f x), rfl⟩

private theorem dualPosEnvelope_smul (Λ : StrongDual ℝ C₀(X, ℝ)) {c : ℝ} (hc : 0 ≤ c)
    {f : C₀(X, ℝ)} (hf : 0 ≤ f) : dualPosEnvelope Λ (c • f) = c * dualPosEnvelope Λ f := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp only [zero_smul, zero_mul, dualPosEnvelope]
    refine le_antisymm (csSup_le (dualPosEnvelope_nonempty Λ le_rfl) ?_)
      (le_csSup (dualPosEnvelope_bddAbove Λ 0) ⟨0, le_rfl, le_rfl, map_zero Λ⟩)
    rintro _ ⟨g, hg0, hgf, rfl⟩; simp [le_antisymm hgf hg0]
  · refine le_antisymm ?_ ?_
    · refine csSup_le (dualPosEnvelope_nonempty Λ fun x ↦ mul_nonneg hc (hf x)) ?_
      rintro _ ⟨g, hg0, hgf, rfl⟩
      have hle := le_csSup (dualPosEnvelope_bddAbove Λ f)
        ⟨c⁻¹ • g, fun x ↦ mul_nonneg (inv_nonneg.mpr hc) (hg0 x),
          fun x ↦ (inv_mul_le_iff₀ hc_pos).mpr (hgf x), rfl⟩
      rwa [map_smul, smul_eq_mul, inv_mul_le_iff₀ hc_pos] at hle
    · rw [← le_div_iff₀' hc_pos]; refine csSup_le (dualPosEnvelope_nonempty Λ hf) ?_
      rintro _ ⟨g, hg0, hgf, rfl⟩; rw [le_div_iff₀' hc_pos, ← smul_eq_mul, ← map_smul]
      exact le_csSup (dualPosEnvelope_bddAbove Λ (c • f))
        ⟨c • g, fun x ↦ mul_nonneg hc (hg0 x), fun x ↦ mul_le_mul_of_nonneg_left (hgf x) hc, rfl⟩

private def dualPosLinear (Λ : StrongDual ℝ C₀(X, ℝ)) : C₀(X, ℝ) →ₗ[ℝ] ℝ where
  toFun f := dualPosEnvelope Λ (f ⊔ 0) - dualPosEnvelope Λ ((-f) ⊔ 0)
  map_add' f g := by
    have hmax (r : ℝ) : r = max r 0 - max (-r) 0 := by
      rcases le_total 0 r with hr | hr <;> simp [hr]
    have hbal : ((f + g) ⊔ 0) + ((-f) ⊔ 0) + ((-g) ⊔ 0) =
        ((-(f + g)) ⊔ 0) + (f ⊔ 0) + (g ⊔ 0) := by
      ext x; change max (f x + g x) 0 + max (-f x) 0 + max (-g x) 0 =
        max (-(f x + g x)) 0 + max (f x) 0 + max (g x) 0
      linarith [hmax (f x), hmax (g x), hmax (f x + g x)]
    have hnn (u v : C₀(X, ℝ)) : 0 ≤ (u ⊔ 0) + (v ⊔ 0) := fun x ↦ add_nonneg
      ((le_sup_right : (0 : C₀(X, ℝ)) ≤ u ⊔ 0) x) ((le_sup_right : (0 : C₀(X, ℝ)) ≤ v ⊔ 0) x)
    have heq := congrArg (dualPosEnvelope Λ) hbal
    rw [dualPosEnvelope_add Λ (hnn _ _) le_sup_right,
      dualPosEnvelope_add Λ le_sup_right le_sup_right,
      dualPosEnvelope_add Λ (hnn _ _) le_sup_right,
      dualPosEnvelope_add Λ le_sup_right le_sup_right] at heq; linarith
  map_smul' c f := by
    simp only [RingHom.id_apply, smul_eq_mul]
    rcases le_total 0 c with hc | hc
    · rw [show (c • f) ⊔ 0 = c • (f ⊔ 0) by
          ext x; change max (c * f x) 0 = c * max (f x) 0; rw [mul_max_of_nonneg _ 0 hc, mul_zero],
        show (-(c • f)) ⊔ 0 = c • ((-f) ⊔ 0) by
          ext x; change max (-(c * f x)) 0 = c * max (-f x) 0
          rw [mul_max_of_nonneg _ 0 hc, mul_zero, mul_neg],
        dualPosEnvelope_smul Λ hc le_sup_right, dualPosEnvelope_smul Λ hc le_sup_right]; ring
    · have hnc : 0 ≤ -c := neg_nonneg.mpr hc
      rw [show (c • f) ⊔ 0 = (-c) • ((-f) ⊔ 0) by
          ext x; change max (c * f x) 0 = (-c) * max (-f x) 0
          rw [mul_max_of_nonneg _ 0 hnc, mul_zero, neg_mul, mul_neg, neg_neg],
        show (-(c • f)) ⊔ 0 = (-c) • (f ⊔ 0) by
          ext x; change max (-(c * f x)) 0 = (-c) * max (f x) 0
          rw [mul_max_of_nonneg _ 0 hnc, mul_zero, neg_mul],
        dualPosEnvelope_smul Λ hnc le_sup_right, dualPosEnvelope_smul Λ hnc le_sup_right]; ring

private theorem dualPosLinear_apply_of_nonneg (Λ : StrongDual ℝ C₀(X, ℝ)) {f : C₀(X, ℝ)}
    (hf : 0 ≤ f) : dualPosLinear Λ f = dualPosEnvelope Λ f := by
  change dualPosEnvelope Λ (f ⊔ 0) - dualPosEnvelope Λ ((-f) ⊔ 0) = dualPosEnvelope Λ f
  have h0 : dualPosEnvelope Λ 0 = 0 := by
    simpa using dualPosEnvelope_smul Λ le_rfl (le_rfl : (0 : C₀(X, ℝ)) ≤ 0)
  rw [sup_eq_left.mpr hf, sup_eq_right.mpr (fun x ↦ neg_nonpos.mpr (hf x)), h0, sub_zero]

private lemma rieszMeasure_isFiniteMeasure [LocallyCompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (P : C_c(X, ℝ) →ₚ[ℝ] ℝ) {C : ℝ}
    (hP : ∀ f : C_c(X, ℝ), (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) → P f ≤ C) :
    IsFiniteMeasure (RealRMK.rieszMeasure P) := by
  have hle : RealRMK.rieszMeasure P Set.univ ≤ ENNReal.ofReal C := by
    refine le_of_forall_lt fun r hr ↦ ?_
    obtain ⟨K, -, hK, hrK⟩ := (RealRMK.regular_rieszMeasure P).innerRegular isOpen_univ r hr
    obtain ⟨φ, hφK, -, hφ_supp, hφ01⟩ :=
      exists_continuous_one_zero_of_isCompact hK isClosed_empty (disjoint_empty K)
    exact hrK.trans_le ((RealRMK.rieszMeasure_le_of_eq_one P (fun x ↦ (hφ01 x).1) hK
      (fun x hx ↦ hφK hx)).trans (ENNReal.ofReal_le_ofReal (hP ⟨φ, hφ_supp⟩ hφ01)))
  exact ⟨hle.trans_lt ENNReal.ofReal_lt_top⟩

/-- **Locally compact signed Jordan–Riesz representation**: on a locally compact Hausdorff Borel
space `X`, every `Λ : StrongDual ℝ C₀(X, ℝ)` equals the difference of integrals against two
finite regular Borel measures `μ₁, μ₂`. -/
theorem exists_regular_isFiniteMeasure_sub_integral_eq
    [LocallyCompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    (Λ : StrongDual ℝ C₀(X, ℝ)) :
    ∃ μ₁ μ₂ : Measure X,
      IsFiniteMeasure μ₁ ∧ IsFiniteMeasure μ₂ ∧ μ₁.Regular ∧ μ₂.Regular ∧
        ∀ f : C₀(X, ℝ), Λ f = ∫ x, f x ∂μ₁ - ∫ x, f x ∂μ₂ := by
  let incl := CompactlySupportedContinuousMap.toZeroAtInftyLinearMap X ℝ ℝ
  let P₁ : C_c(X, ℝ) →ₚ[ℝ] ℝ :=
    PositiveLinearMap.mk₀ ((dualPosLinear Λ).comp incl) fun f hf ↦ by
      have hf0 : (0 : C₀(X, ℝ)) ≤ f.toZeroAtInfty := fun x ↦ hf x
      change 0 ≤ dualPosLinear Λ f.toZeroAtInfty; rw [dualPosLinear_apply_of_nonneg Λ hf0]
      exact le_csSup (dualPosEnvelope_bddAbove Λ f.toZeroAtInfty) ⟨0, le_rfl, hf0, map_zero Λ⟩
  let P₂ : C_c(X, ℝ) →ₚ[ℝ] ℝ :=
    PositiveLinearMap.mk₀ (((dualPosLinear Λ) - Λ.toLinearMap).comp incl) fun f hf ↦ by
      have hf0 : (0 : C₀(X, ℝ)) ≤ f.toZeroAtInfty := fun x ↦ hf x
      change 0 ≤ dualPosLinear Λ f.toZeroAtInfty - Λ f.toZeroAtInfty
      rw [dualPosLinear_apply_of_nonneg Λ hf0, sub_nonneg]
      exact le_csSup (dualPosEnvelope_bddAbove Λ f.toZeroAtInfty)
        (show Λ f.toZeroAtInfty ∈ _ from ⟨f.toZeroAtInfty, hf0, le_rfl, rfl⟩)
  let μ₁ := RealRMK.rieszMeasure P₁; let μ₂ := RealRMK.rieszMeasure P₂
  have hnorm01 (f : C_c(X, ℝ)) (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) : ‖f.toZeroAtInfty‖ ≤ 1 :=
    (ZeroAtInftyContinuousMap.norm_le zero_le_one).mpr fun x ↦ by
      rw [CompactlySupportedContinuousMap.toZeroAtInfty_apply, Real.norm_eq_abs,
        abs_of_nonneg (hf x).1]; exact (hf x).2
  have hbd1 (f : C_c(X, ℝ)) (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
      dualPosEnvelope Λ f.toZeroAtInfty ≤ ‖Λ‖ := by
    refine (csSup_le (dualPosEnvelope_nonempty Λ (fun x ↦ (hf x).1)) ?_).trans
      (mul_le_of_le_one_right (norm_nonneg Λ) (hnorm01 f hf))
    rintro _ ⟨g, hg0, hgf, rfl⟩
    exact (le_abs_self _).trans ((Λ.le_opNorm g).trans
      (mul_le_mul_of_nonneg_left (c0_norm_le_of_nonneg_le hg0 hgf) (norm_nonneg Λ)))
  have hfin₁ : IsFiniteMeasure μ₁ := rieszMeasure_isFiniteMeasure P₁ fun f hf ↦ by
    change dualPosLinear Λ f.toZeroAtInfty ≤ ‖Λ‖
    rw [dualPosLinear_apply_of_nonneg Λ (fun x ↦ (hf x).1)]; exact hbd1 f hf
  have hfin₂ : IsFiniteMeasure μ₂ := rieszMeasure_isFiniteMeasure P₂ fun f hf ↦ by
    change dualPosLinear Λ f.toZeroAtInfty - Λ f.toZeroAtInfty ≤ 2 * ‖Λ‖
    rw [dualPosLinear_apply_of_nonneg Λ (fun x ↦ (hf x).1)]
    have h2 : -Λ f.toZeroAtInfty ≤ ‖Λ‖ := (neg_le_abs _).trans
      ((Λ.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg Λ) (hnorm01 f hf)))
    linarith [hbd1 f hf]
  refine ⟨μ₁, μ₂, hfin₁, hfin₂, RealRMK.regular_rieszMeasure P₁,
    RealRMK.regular_rieszMeasure P₂, ?_⟩
  let intDiffCLM : StrongDual ℝ C₀(X, ℝ) := LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ x, f x ∂μ₁ - ∫ x, f x ∂μ₂
      map_add' := fun f g ↦ by
        have hint (ρ : Measure X) [IsFiniteMeasure ρ] (u : C₀(X, ℝ)) : Integrable u ρ :=
          Integrable.of_bound (map_continuous u).aestronglyMeasurable ‖u‖
            (ae_of_all _ fun x ↦ ZeroAtInftyContinuousMap.norm_coe_le_norm u x)
        simp only [FunLike.coe_add, Pi.add_apply]
        rw [integral_add (hint μ₁ f) (hint μ₁ g), integral_add (hint μ₂ f) (hint μ₂ g)]; ring
      map_smul' := fun c f ↦ by
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          integral_const_mul]; ring }
    (μ₁.real Set.univ + μ₂.real Set.univ) fun f ↦ by
      have hbd (ρ : Measure X) [IsFiniteMeasure ρ] : |∫ x, f x ∂ρ| ≤ ‖f‖ * ρ.real Set.univ :=
        norm_integral_le_of_norm_le_const (.of_forall fun x ↦
          ZeroAtInftyContinuousMap.norm_coe_le_norm f x)
      calc ‖∫ x, f x ∂μ₁ - ∫ x, f x ∂μ₂‖ ≤ |∫ x, f x ∂μ₁| + |∫ x, f x ∂μ₂| := abs_sub _ _
        _ ≤ ‖f‖ * μ₁.real Set.univ + ‖f‖ * μ₂.real Set.univ := add_le_add (hbd μ₁) (hbd μ₂)
        _ = (μ₁.real Set.univ + μ₂.real Set.univ) * ‖f‖ := by ring
  exact fun f ↦ congrFun (Continuous.ext_on CompactlySupportedContinuousMap.denseRange_toZeroAtInfty
    Λ.continuous intDiffCLM.continuous (by
      rintro _ ⟨h, rfl⟩
      change Λ h.toZeroAtInfty = ∫ x, h.toZeroAtInfty x ∂μ₁ - ∫ x, h.toZeroAtInfty x ∂μ₂
      simp only [CompactlySupportedContinuousMap.coe_toZeroAtInfty]
      rw [RealRMK.integral_rieszMeasure P₁ h, RealRMK.integral_rieszMeasure P₂ h]
      change Λ h.toZeroAtInfty =
        dualPosLinear Λ h.toZeroAtInfty - (dualPosLinear Λ h.toZeroAtInfty - Λ h.toZeroAtInfty)
      ring)) f

end JordanRieszC0

end MeasureTheory

/-! ### 3. $L^1$ Annihilator Theorems -/

namespace PositiveDefinite

section AnnihilatorC0

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} {k : X → X → ℝ} {g : X → ℝ}

/-- If `g ∈ L¹(μ)` is orthogonal to every section `k x` of a $C_0$-universal kernel, then `g` is
orthogonal to all of `C₀(X, ℝ)`. -/
theorem IsC0DenseKernel.forall_integral_c0_mul_eq_zero (hk : IsC0DenseKernel k)
    (hg : Integrable g μ) (h : ∀ x : X, ∫ y, k x y * g y ∂μ = 0) :
    ∀ φ : C₀(X, ℝ), ∫ y, φ y * g y ∂μ = 0 := by
  have hint (φ : C₀(X, ℝ)) : Integrable (fun y ↦ φ y * g y) μ :=
    hg.bdd_smul ‖φ‖ (map_continuous φ).aestronglyMeasurable
      (ae_of_all _ fun y ↦ ZeroAtInftyContinuousMap.norm_coe_le_norm φ y)
  let Φ : C₀(X, ℝ) →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun := fun φ ↦ ∫ y, φ y * g y ∂μ
      map_add' := fun φ₁ φ₂ ↦ by
        simp only [FunLike.coe_add, Pi.add_apply, add_mul]; exact integral_add (hint φ₁) (hint φ₂)
      map_smul' := fun c φ ↦ by
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc,
          integral_const_mul] }
    (∫ y, ‖g y‖ ∂μ) fun φ ↦ by
      calc ‖∫ y, φ y * g y ∂μ‖ ≤ ∫ y, |φ y * g y| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ y, ‖φ‖ * ‖g y‖ ∂μ := integral_mono (hint φ).abs (hg.norm.const_mul ‖φ‖) fun y ↦ by
          rw [abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right
            (ZeroAtInftyContinuousMap.norm_coe_le_norm φ y) (norm_nonneg (g y))
        _ = (∫ y, ‖g y‖ ∂μ) * ‖φ‖ := by rw [integral_const_mul, mul_comm]
  have hspan : Set.EqOn (⇑Φ) (fun _ ↦ (0 : ℝ))
      (Submodule.span ℝ {f : C₀(X, ℝ) | ∃ x, ⇑f = k x}) := by
    intro φ hφ
    induction hφ using Submodule.span_induction with
    | mem f hf => obtain ⟨x, hx⟩ := hf; change ∫ y, f y * g y ∂μ = 0; simpa only [hx] using h x
    | zero => exact map_zero Φ
    | add _ _ _ _ hu hv => change Φ (_ + _) = 0; rw [map_add, hu, hv, add_zero]
    | smul _ _ _ hu => change Φ (_ • _) = 0; rw [map_smul, hu, smul_zero]
  exact fun φ ↦ congrFun (Continuous.ext_on hk.dense_span Φ.continuous continuous_const hspan) φ

/-- **$L^1$ annihilator theorem** on a σ-compact locally compact regular space with
`HasOuterApproxClosed`: `g ∈ L¹(μ)` orthogonal to all sections of a $C_0$-universal kernel
vanishes `μ`-almost everywhere. -/
theorem IsC0DenseKernel.ae_eq_zero_of_forall_integral_mul_eq_zero
    [LocallyCompactSpace X] [RegularSpace X] [SigmaCompactSpace X] [HasOuterApproxClosed X]
    (hk : IsC0DenseKernel k) (hg : Integrable g μ)
    (h : ∀ x : X, ∫ y, k x y * g y ∂μ = 0) : g =ᵐ[μ] 0 := by
  have hc0 := hk.forall_integral_c0_mul_eq_zero hg h
  refine hg.ae_eq_zero_of_forall_integral_smul_eq_zero fun φ ↦ ?_
  let K : CompactExhaustion X := CompactExhaustion.choice X
  have hcut (n : ℕ) :
      ∃ χ : C(X, ℝ), EqOn χ 1 (K n) ∧ HasCompactSupport χ ∧ ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨χ, h1, -, hs, h01⟩ :=
      exists_continuous_one_zero_of_isCompact (K.isCompact n) isClosed_empty (disjoint_empty _)
    exact ⟨χ, h1, hs, h01⟩
  choose χ hχK hχsupp hχ01 using hcut
  let ψ (n : ℕ) : C₀(X, ℝ) :=
    { toFun := fun x ↦ χ n x * φ x
      continuous_toFun := (χ n).continuous.mul φ.continuous
      zero_at_infty' := (HasCompactSupport.mul_right (hχsupp n)).is_zero_at_infty }
  have hlim : Tendsto (fun n ↦ ∫ x, ψ n x * g x ∂μ) atTop (𝓝 (∫ x, φ x • g x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖φ‖ * ‖g x‖)
      (fun n ↦ (map_continuous (ψ n)).aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (hg.norm.const_mul ‖φ‖) (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · rw [Real.norm_eq_abs, abs_mul]; change |χ n x * φ x| * |g x| ≤ ‖φ‖ * ‖g x‖
      rw [abs_mul, abs_of_nonneg (hχ01 n x).1, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul (hχ01 n x).2 (φ.norm_coe_le_norm x)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _)) (norm_nonneg _)
    · obtain ⟨n₀, hn₀⟩ := K.exists_mem x
      exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨n₀, fun n hn ↦ by
        simp [ψ, hχK n (K.subset hn hn₀)]⟩)
  simp only [hc0] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- **$L^1$ annihilator theorem** for a regular measure on a locally compact regular space:
`g ∈ L¹(μ)` orthogonal to all sections of a $C_0$-universal kernel vanishes `μ`-a.e. -/
theorem IsC0DenseKernel.ae_eq_zero_of_forall_integral_mul_eq_zero_of_regular
    [LocallyCompactSpace X] [RegularSpace X] [μ.Regular]
    (hk : IsC0DenseKernel k) (hg : Integrable g μ)
    (h : ∀ x : X, ∫ y, k x y * g y ∂μ = 0) : g =ᵐ[μ] 0 :=
  hg.ae_eq_zero_of_forall_integral_hasCompactSupport_smul_eq_zero fun φ hφc hφs ↦
    hk.forall_integral_c0_mul_eq_zero hg h ⟨⟨φ, hφc⟩, hφs.is_zero_at_infty⟩

end AnnihilatorC0

end PositiveDefinite

namespace RKHS

section AnnihilatorRKHS

variable {X H : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ] [CompleteSpace H]
  {μ : Measure X} {g : X → ℝ}

/-- **$L^1$ annihilator theorem for $C_0$-universal RKHSs** on σ-compact locally compact regular
spaces with `HasOuterApproxClosed`. -/
theorem ae_eq_zero_of_forall_integral_mul_eq_zero
    [LocallyCompactSpace X] [RegularSpace X] [SigmaCompactSpace X] [HasOuterApproxClosed X]
    (hk : PositiveDefinite.IsC0DenseKernel (fun x y : X ↦ kernel H x y 1))
    (hg : Integrable g μ) (h : ∀ f : H, ∫ x, f x * g x ∂μ = 0) : g =ᵐ[μ] 0 := by
  refine hk.ae_eq_zero_of_forall_integral_mul_eq_zero hg fun x ↦ ?_
  rw [show (fun y : X ↦ kernel H x y 1 * g y) = fun y ↦ kerFun H x 1 y * g y from
    funext fun y ↦ by rw [kerFun_one_eq_kernel]]
  exact h (kerFun H x 1)

/-- **$L^1$ annihilator theorem for $C_0$-universal RKHSs** against regular Borel measures. -/
theorem ae_eq_zero_of_forall_integral_mul_eq_zero_of_regular
    [LocallyCompactSpace X] [RegularSpace X] [μ.Regular]
    (hk : PositiveDefinite.IsC0DenseKernel (fun x y : X ↦ kernel H x y 1))
    (hg : Integrable g μ) (h : ∀ f : H, ∫ x, f x * g x ∂μ = 0) : g =ᵐ[μ] 0 := by
  refine hk.ae_eq_zero_of_forall_integral_mul_eq_zero_of_regular hg fun x ↦ ?_
  rw [show (fun y : X ↦ kernel H x y 1 * g y) = fun y ↦ kerFun H x 1 y * g y from
    funext fun y ↦ by rw [kerFun_one_eq_kernel]]
  exact h (kerFun H x 1)

end AnnihilatorRKHS

end RKHS

/-! ### 4. Gaussian Kernel $C_0$-Universality on Closed Subsets and $SO(N)$ -/

namespace PositiveDefinite

section GaussianKernel

/-- The Gaussian (RBF) kernel `gaussianKernel τ x y := Real.exp (-(τ / 2) * ‖x - y‖ ^ 2)`. -/
@[expose] def gaussianKernel {E : Type*} [SeminormedAddCommGroup E] (τ : ℝ) (x y : E) : ℝ :=
  Real.exp (-(τ / 2) * ‖x - y‖ ^ 2)

/-- Definitional unfolding of `PositiveDefinite.gaussianKernel`. -/
theorem gaussianKernel_def {E : Type*} [SeminormedAddCommGroup E] (τ : ℝ) (x y : E) :
    gaussianKernel τ x y = Real.exp (-(τ / 2) * ‖x - y‖ ^ 2) := rfl

/-- Diagonal evaluation of `PositiveDefinite.gaussianKernel`. -/
@[simp, grind =]
theorem gaussianKernel_self {E : Type*} [SeminormedAddCommGroup E] (τ : ℝ) (x : E) :
    gaussianKernel τ x x = 1 := by simp [gaussianKernel]

/-- Symmetry of `PositiveDefinite.gaussianKernel`. -/
theorem gaussianKernel_symm {E : Type*} [SeminormedAddCommGroup E] (τ : ℝ) (x y : E) :
    gaussianKernel τ x y = gaussianKernel τ y x := by simp only [gaussianKernel, norm_sub_rev]

/-- Positivity of `PositiveDefinite.gaussianKernel`. -/
theorem gaussianKernel_pos {E : Type*} [SeminormedAddCommGroup E] (τ : ℝ) (x y : E) :
    0 < gaussianKernel τ x y := Real.exp_pos _

/-- Upper bound `gaussianKernel τ x y ≤ 1` for `0 ≤ τ`. -/
theorem gaussianKernel_le_one {E : Type*} [SeminormedAddCommGroup E] {τ : ℝ} (hτ : 0 ≤ τ)
    (x y : E) : gaussianKernel τ x y ≤ 1 := by
  rw [gaussianKernel, Real.exp_le_one_iff]; nlinarith [sq_nonneg ‖x - y‖]

/-- Smoothness (`C^∞`) of `PositiveDefinite.gaussianKernel` on any real inner product space. -/
theorem contDiff_gaussianKernel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (τ : ℝ) : ContDiff ℝ ⊤ (uncurry (gaussianKernel (E := E) τ)) :=
  (contDiff_const.mul ((contDiff_fst.sub contDiff_snd).norm_sq ℝ)).exp

/-- Positive semidefiniteness of `PositiveDefinite.gaussianKernel` for `0 ≤ τ`. -/
theorem posSemidef_gaussianKernel {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {τ : ℝ} (hτ : 0 ≤ τ) : Matrix.PosSemidef (gaussianKernel (E := E) τ) := by
  have hgram : (fun x y : E ↦ τ * ⟪x, y⟫_ℝ) = Matrix.gram ℝ (fun x : E ↦ √τ • x) := by
    ext x y; simp only [Matrix.gram, Matrix.of_apply, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]; rw [← mul_assoc, Real.mul_self_sqrt hτ]
  have hexp : Matrix.PosSemidef (fun x y : E ↦ Real.exp (τ * ⟪x, y⟫_ℝ)) :=
    (hgram ▸ Matrix.posSemidef_gram ℝ (fun x : E ↦ √τ • x)).real_exp
  refine posSemidef_iff_finite_sum.{0, _, 0}.mpr ⟨fun x y ↦ by simp [gaussianKernel_symm], ?_⟩
  intro ι _ v c; let d : E → ℝ := fun x ↦ Real.exp (-(τ / 2) * ‖x‖ ^ 2)
  have hfac (x y : E) : gaussianKernel τ x y = d x * Real.exp (τ * ⟪x, y⟫_ℝ) * d y := by
    dsimp only [d]; rw [gaussianKernel, ← Real.exp_add, ← Real.exp_add]; congr 1
    rw [norm_sub_sq_real]; ring
  have hsum : (∑ i, ∑ j, c i * gaussianKernel τ (v i) (v j) * c j) =
      ∑ i, ∑ j, (c i * d (v i)) * Real.exp (τ * ⟪v i, v j⟫_ℝ) * (c j * d (v j)) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hfac]; ring
  simpa only [star_trivial, hsum] using
    (posSemidef_iff_finite_sum.mp hexp).2 v (fun i ↦ c i * d (v i))

section GaussianClosedSubsets

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- For `τ > 0`, `gaussianKernel τ` restricted to a closed subset `S : Set E` is a $C_0$-kernel. -/
theorem isC0Kernel_gaussianKernel_subtype {τ : ℝ} (hτ : 0 < τ) {S : Set E} (hS : IsClosed S) :
    IsC0Kernel (fun x y : S ↦ gaussianKernel τ (x : E) (y : E)) := by
  refine ⟨(contDiff_gaussianKernel (E := E) τ).continuous.comp
      ((continuous_subtypeVal.comp continuous_fst).prodMk
        (continuous_subtypeVal.comp continuous_snd)),
    fun x ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_, ⟨1, by rintro _ ⟨x, rfl⟩; simp⟩⟩
  have htend : Tendsto (fun r : ℝ ↦ Real.exp (-(τ / 2) * r ^ 2)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop
      (neg_lt_zero.mpr (by positivity)) (tendsto_pow_atTop (by norm_num)))
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.1 htend).2 ε hε)
  let R : ℝ := max N 0
  refine mem_cocompact.mpr ⟨_, hS.isClosedEmbedding_subtypeVal.isCompact_preimage
      (isCompact_closedBall (x : E) R), fun y hy ↦ ?_⟩
  have hdist : R < ‖(x : E) - (y : E)‖ := by
    simpa only [mem_compl_iff, mem_preimage, Metric.mem_closedBall, dist_comm, not_le,
      dist_eq_norm] using hy
  have hpow : R ^ 2 < ‖(x : E) - (y : E)‖ ^ 2 := by nlinarith [le_max_right N 0]
  simpa [gaussianKernel, dist_zero_right, Real.norm_of_nonneg (Real.exp_pos _).le] using
    (Real.exp_lt_exp.mpr (by nlinarith)).trans (hN R (le_max_left N 0))

private noncomputable def gaussianWeight (τ : ℝ) (v : E) : ℝ :=
  (2 * Real.pi / τ) ^ ((Module.finrank ℝ E : ℝ) / 2) *
    Real.exp (-(2 * Real.pi ^ 2 / τ) * ‖v‖ ^ 2)

private noncomputable def charPhase (x v : E) : ℂ :=
  Complex.exp (⟪x, (2 * Real.pi) • v⟫_ℝ * Complex.I)

omit [FiniteDimensional ℝ E] in
private lemma norm_charPhase (x v : E) : ‖charPhase x v‖ = 1 := by
  simp [charPhase]

omit [FiniteDimensional ℝ E] in
private lemma continuous_charPhase {A : Type*} [TopologicalSpace A] {f : A → E} {g : A → E}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun a ↦ charPhase (f a) (g a)) :=
  Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
    (hf.inner (continuous_const.smul hg))).mul continuous_const)

omit [FiniteDimensional ℝ E] in
private lemma gaussianWeight_pos {τ : ℝ} (hτ : 0 < τ) (v : E) : 0 < gaussianWeight τ v := by
  dsimp [gaussianWeight]; positivity

private lemma integrable_gaussianWeight [MeasurableSpace E] [BorelSpace E]
    {τ : ℝ} (hτ : 0 < τ) : Integrable (gaussianWeight (E := E) τ) volume := by
  let b : ℝ := 2 * Real.pi ^ 2 / τ
  have hc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := E) (b := (b : ℂ)) (by simpa using (by positivity : 0 < b)) 0 0
  refine (hc.norm.congr (ae_of_all _ fun v ↦ ?_)).const_mul _
  dsimp only [b]; rw [zero_mul, add_zero, Complex.norm_exp, neg_mul, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.neg_re, Complex.ofReal_re]; simp

private lemma gaussianKernel_eq_integral_char [MeasurableSpace E] [BorelSpace E]
    {τ : ℝ} (hτ : 0 < τ) (x y : E) :
    (gaussianKernel τ x y : ℂ) =
      ∫ v : E, (gaussianWeight τ v : ℂ) * (starRingEnd ℂ (charPhase x v) * charPhase y v) := by
  let b : ℝ := 2 * Real.pi ^ 2 / τ
  let c : ℝ := (2 * Real.pi / τ) ^ ((Module.finrank ℝ E : ℝ) / 2)
  have hF := fourier_gaussian_innerProductSpace (V := E) (b := (b : ℂ))
    (by simpa using (by positivity : 0 < b)) (x - y)
  have hpow : (c : ℂ) * (↑Real.pi / (b : ℂ)) ^ ((Module.finrank ℝ E : ℂ) / 2) = 1 := by
    have h1 : (↑Real.pi / (b : ℂ)) ^ ((Module.finrank ℝ E : ℂ) / 2) =
        (((Real.pi / b) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_div, Complex.ofReal_cpow (by positivity)]; push_cast; rfl
    rw [h1, ← Complex.ofReal_mul]; congr 1; dsimp [c, b]
    rw [← Real.mul_rpow (by positivity) (by positivity),
      show 2 * Real.pi / τ * (Real.pi / (2 * Real.pi ^ 2 / τ)) = 1 by field_simp, Real.one_rpow]
  have hmul := congrArg (fun z : ℂ ↦ (c : ℂ) * z) hF
  rw [← mul_assoc, hpow, one_mul,
    show -(Real.pi : ℂ) ^ 2 * (‖x - y‖ : ℂ) ^ 2 / (b : ℂ) =
      ((-(τ / 2) * ‖x - y‖ ^ 2 : ℝ) : ℂ) by dsimp [b]; push_cast; field_simp,
    ← Complex.ofReal_exp, ← gaussianKernel_def] at hmul
  rw [← hmul, Real.fourier_eq', ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
  simp only [smul_eq_mul, gaussianWeight]
  have hphase : Complex.exp ((↑(-2 * Real.pi * ⟪v, x - y⟫_ℝ) : ℂ) * Complex.I) =
      starRingEnd ℂ (charPhase x v) * charPhase y v := by
    simp only [charPhase]; rw [← Complex.exp_conj, ← Complex.exp_add]; congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, inner_smul_right,
      real_inner_comm v, inner_sub_right]; push_cast; ring
  have hexp_b : Complex.exp (-↑b * ↑‖v‖ ^ 2) = (Real.exp (-b * ‖v‖ ^ 2) : ℂ) := by
    rw [Complex.ofReal_exp]; push_cast; rfl
  dsimp only [c, b] at hexp_b ⊢; rw [hphase, hexp_b, Complex.ofReal_mul]; ring

private lemma double_integral_gaussianKernel_eq [MeasurableSpace E] [BorelSpace E]
    {τ : ℝ} (hτ : 0 < τ) (ρ₁ ρ₂ : Measure E) [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂] :
    ((∫ x : E, ∫ y : E, gaussianKernel τ x y ∂ρ₂ ∂ρ₁ : ℝ) : ℂ) =
      ∫ v : E, (gaussianWeight τ v : ℂ) *
        (starRingEnd ℂ (charFun ρ₁ ((2 * Real.pi) • v)) *
          charFun ρ₂ ((2 * Real.pi) • v)) := by
  let F : E × E → E → ℂ := fun p v ↦
    (gaussianWeight τ v : ℂ) * (starRingEnd ℂ (charPhase p.1 v) * charPhase p.2 v)
  have hF_int : Integrable (uncurry F) ((ρ₁.prod ρ₂).prod volume) := by
    have hcont : Continuous (uncurry F) :=
      (Complex.continuous_ofReal.comp (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul ((continuous_snd.norm).pow 2))))).mul
        ((Complex.continuous_conj.comp (continuous_charPhase continuous_fst.fst continuous_snd)).mul
          (continuous_charPhase continuous_fst.snd continuous_snd))
    refine ((integrable_const (1 : ℝ)).mul_prod (integrable_gaussianWeight hτ)).mono
      hcont.aestronglyMeasurable (ae_of_all _ fun ⟨⟨x, y⟩, v⟩ ↦ ?_)
    simp only [uncurry_apply_pair, F, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (gaussianWeight_pos hτ v).le, Complex.norm_conj,
      norm_charPhase, mul_one, one_mul, le_refl]
  have hintK : Integrable (fun p : E × E ↦ gaussianKernel τ p.1 p.2) (ρ₁.prod ρ₂) :=
    Integrable.of_bound ((contDiff_gaussianKernel (E := E) τ).continuous).aestronglyMeasurable 1
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (gaussianKernel_pos τ p.1 p.2).le]
        exact gaussianKernel_le_one hτ.le p.1 p.2)
  rw [(integral_prod _ hintK).symm,
    show ((∫ p : E × E, gaussianKernel τ p.1 p.2 ∂(ρ₁.prod ρ₂) : ℝ) : ℂ) =
        ∫ p : E × E, (gaussianKernel τ p.1 p.2 : ℂ) ∂(ρ₁.prod ρ₂) from
      by simpa using (Complex.ofRealCLM.integral_comp_comm hintK).symm,
    show ∫ p : E × E, (gaussianKernel τ p.1 p.2 : ℂ) ∂(ρ₁.prod ρ₂) =
        ∫ p : E × E, ∫ v : E, F p v ∂volume ∂(ρ₁.prod ρ₂) from
      integral_congr_ae (ae_of_all _ fun p ↦ gaussianKernel_eq_integral_char hτ p.1 p.2),
    integral_integral_swap hF_int]
  refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
  have hpm : (∫ p : E × E, starRingEnd ℂ (charPhase p.1 v) * charPhase p.2 v ∂(ρ₁.prod ρ₂)) =
      (∫ x : E, starRingEnd ℂ (charPhase x v) ∂ρ₁) * ∫ y : E, charPhase y v ∂ρ₂ := by
    have hint_p : Integrable (fun p : E × E ↦
        starRingEnd ℂ (charPhase p.1 v) * charPhase p.2 v) (ρ₁.prod ρ₂) :=
      Integrable.of_bound ((Complex.continuous_conj.comp
        (continuous_charPhase continuous_fst continuous_const)).mul
        (continuous_charPhase continuous_snd continuous_const)).aestronglyMeasurable 1
        (ae_of_all _ fun p ↦ by
          rw [norm_mul, Complex.norm_conj, norm_charPhase, norm_charPhase, mul_one])
    rw [integral_prod _ hint_p]
    simp only [integral_const_mul, integral_mul_const]
  dsimp only; rw [integral_const_mul, hpm, integral_conj, charFun_apply, charFun_apply]; rfl

omit [FiniteDimensional ℝ E] in
private lemma continuous_charFun_of_finite [MeasurableSpace E] [BorelSpace E]
    (ρ : Measure E) [IsFiniteMeasure ρ] : Continuous (charFun ρ) := by
  rw [show charFun ρ = fun t : E ↦ VectorFourier.fourierIntegral Real.fourierChar ρ (innerₗ E)
      (fun _ ↦ (1 : ℂ)) (-(2 * Real.pi)⁻¹ • t) from funext fun t ↦ charFun_eq_fourierIntegral' t]
  exact (VectorFourier.fourierIntegral_continuous (L := innerₗ E) Real.continuous_fourierChar
    continuous_inner (integrable_const (1 : ℂ))).comp (continuous_const_smul _)

end GaussianClosedSubsets

private lemma isC0DenseKernel_gaussianKernel_subtype_borel
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {τ : ℝ} (hτ : 0 < τ) {S : Set E} (hS : IsClosed S) :
    IsC0DenseKernel (fun x y : S ↦ gaussianKernel τ (x : E) (y : E)) := by
  have hkS_c0 := isC0Kernel_gaussianKernel_subtype hτ hS
  refine ⟨hkS_c0, ?_⟩
  rw [Submodule.dense_iff_orthogonalBilin_topDualPairing_flip_eq_bot, eq_bot_iff]
  intro Λ hΛ
  simp only [Submodule.mem_orthogonalBilin, LinearMap.flip_apply, topDualPairing_apply,
    Submodule.mem_bot] at hΛ ⊢
  have : LocallyCompactSpace S := hS.locallyCompactSpace
  obtain ⟨μ₁, μ₂, hfin₁, hfin₂, -, -, hrep⟩ :=
    MeasureTheory.exists_regular_isFiniteMeasure_sub_integral_eq Λ
  let ρ₁ := μ₁.map Subtype.val; let ρ₂ := μ₂.map Subtype.val
  have hmem : MeasurableEmbedding (Subtype.val : S → E) :=
    MeasurableEmbedding.subtypeVal hS.measurableSet
  have hrho_eq (x : S) :
      ∫ y : E, gaussianKernel τ (x : E) y ∂ρ₁ = ∫ y : E, gaussianKernel τ (x : E) y ∂ρ₂ := by
    have h0 := hΛ (hkS_c0.sectionC0 x) (Submodule.subset_span ⟨x, rfl⟩); rw [hrep] at h0
    dsimp [ρ₁, ρ₂]; rw [hmem.integral_map, hmem.integral_map]
    exact sub_eq_zero.mp (by simpa [IsC0Kernel.sectionC0_apply] using h0)
  have hint_prod (σ₁ σ₂ : Measure E) [IsFiniteMeasure σ₁] [IsFiniteMeasure σ₂] :
      Integrable (fun x : E ↦ ∫ y : E, gaussianKernel τ x y ∂σ₂) σ₁ :=
    Integrable.of_bound (continuous_of_dominated
      (fun x ↦ ((contDiff_gaussianKernel (E := E) τ).continuous.comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun x ↦ ae_of_all _ fun y ↦ by
        simp only [comp_apply, uncurry_apply_pair, id_eq,
          Real.norm_of_nonneg (gaussianKernel_pos τ x y).le]; exact gaussianKernel_le_one hτ.le x y)
      (integrable_const (1 : ℝ)) (ae_of_all _ fun y ↦
        (contDiff_gaussianKernel (E := E) τ).continuous.comp
          (continuous_id.prodMk continuous_const))).aestronglyMeasurable (σ₂.real Set.univ)
      (ae_of_all _ fun x ↦ (norm_integral_le_of_norm_le_const (μ := σ₂)
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_of_nonneg (gaussianKernel_pos τ x y).le]
          exact gaussianKernel_le_one hτ.le x y)).trans_eq (one_mul _))
  have hdouble (ρ : Measure S) [IsFiniteMeasure ρ] :
      ∫ x : E, ∫ y : E, gaussianKernel τ x y ∂ρ₁ ∂(ρ.map Subtype.val) -
        ∫ x : E, ∫ y : E, gaussianKernel τ x y ∂ρ₂ ∂(ρ.map Subtype.val) = 0 := by
    have : IsFiniteMeasure (ρ.map Subtype.val) := Measure.isFiniteMeasure_map ρ Subtype.val
    rw [← integral_sub (hint_prod (ρ.map Subtype.val) ρ₁) (hint_prod (ρ.map Subtype.val) ρ₂),
      hmem.integral_map]; simp_rw [hrho_eq, sub_self, integral_zero]
  have hdiff_complex :
      (((∫ x : E, ∫ y : E, gaussianKernel τ x y ∂ρ₁ ∂ρ₁ : ℝ) : ℂ) -
        ((∫ x : E, ∫ y : E, gaussianKernel τ x y ∂ρ₂ ∂ρ₁ : ℝ) : ℂ)) -
      (((∫ x : E, ∫ y : E, gaussianKernel τ x y ∂ρ₁ ∂ρ₂ : ℝ) : ℂ) -
        ((∫ x : E, ∫ y : E, gaussianKernel τ x y ∂ρ₂ ∂ρ₂ : ℝ) : ℂ)) = 0 := by
    exact_mod_cast (show _ = (0 : ℝ) by rw [hdouble μ₁, hdouble μ₂, sub_zero])
  let G (σ₁ σ₂ : Measure E) (v : E) : ℂ := (gaussianWeight τ v : ℂ) *
    (starRingEnd ℂ (charFun σ₁ ((2 * Real.pi) • v)) * charFun σ₂ ((2 * Real.pi) • v))
  have hint_w (σ₁ σ₂ : Measure E) [IsFiniteMeasure σ₁] [IsFiniteMeasure σ₂] :
      Integrable (G σ₁ σ₂) volume := by
    refine ((integrable_gaussianWeight hτ).const_mul (σ₁.real Set.univ * σ₂.real Set.univ)).mono
      ((Complex.continuous_ofReal.comp (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul ((continuous_norm).pow 2))))).mul
          ((Complex.continuous_conj.comp ((continuous_charFun_of_finite σ₁).comp
            (continuous_const_smul _))).mul ((continuous_charFun_of_finite σ₂).comp
            (continuous_const_smul _)))).aestronglyMeasurable (ae_of_all _ fun v ↦ ?_)
    simp only [G, norm_mul, Complex.norm_real, Real.norm_of_nonneg (gaussianWeight_pos hτ v).le,
      Complex.norm_conj, Real.norm_of_nonneg measureReal_nonneg]
    calc gaussianWeight τ v * (‖charFun σ₁ _‖ * ‖charFun σ₂ _‖)
        ≤ gaussianWeight τ v * (σ₁.real Set.univ * σ₂.real Set.univ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (norm_charFun_le _) (norm_charFun_le _)
            (norm_nonneg _) measureReal_nonneg) (gaussianWeight_pos hτ v).le
      _ = σ₁.real Set.univ * σ₂.real Set.univ * gaussianWeight τ v := by ring
  rw [double_integral_gaussianKernel_eq hτ ρ₁ ρ₁, double_integral_gaussianKernel_eq hτ ρ₁ ρ₂,
    double_integral_gaussianKernel_eq hτ ρ₂ ρ₁, double_integral_gaussianKernel_eq hτ ρ₂ ρ₂]
    at hdiff_complex
  let Δ (v : E) : ℂ := charFun ρ₁ ((2 * Real.pi) • v) - charFun ρ₂ ((2 * Real.pi) • v)
  have hint_sq_complex : ∫ v : E, (gaussianWeight τ v : ℂ) * ((‖Δ v‖ ^ 2 : ℝ) : ℂ) = 0 :=
    calc _ = ∫ v : E, (G ρ₁ ρ₁ v - G ρ₁ ρ₂ v) - (G ρ₂ ρ₁ v - G ρ₂ ρ₂ v) :=
          integral_congr_ae (ae_of_all _ fun v ↦ by
            have hnsq : ((‖Δ v‖ ^ 2 : ℝ) : ℂ) = starRingEnd ℂ (Δ v) * Δ v := by
              rw [Complex.ofReal_pow]; simpa using (RCLike.conj_mul (Δ v)).symm
            dsimp only [G, Δ]; rw [hnsq, map_sub]; ring)
      _ = (∫ v : E, G ρ₁ ρ₁ v - G ρ₁ ρ₂ v) - ∫ v : E, G ρ₂ ρ₁ v - G ρ₂ ρ₂ v :=
          integral_sub ((hint_w ρ₁ ρ₁).sub (hint_w ρ₁ ρ₂)) ((hint_w ρ₂ ρ₁).sub (hint_w ρ₂ ρ₂))
      _ = _ := by
          rw [integral_sub (hint_w ρ₁ ρ₁) (hint_w ρ₁ ρ₂),
            integral_sub (hint_w ρ₂ ρ₁) (hint_w ρ₂ ρ₂)]; exact hdiff_complex
  have hcont_cf : Continuous (fun v : E ↦ gaussianWeight τ v * ‖Δ v‖ ^ 2) :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul ((continuous_norm).pow 2)))).mul
      (((continuous_charFun_of_finite ρ₁).comp (continuous_const_smul _)).sub
        ((continuous_charFun_of_finite ρ₂).comp (continuous_const_smul _)) |>.norm.pow 2)
  have hint_pos : Integrable (fun v : E ↦ gaussianWeight τ v * ‖Δ v‖ ^ 2) volume :=
    ((integrable_gaussianWeight hτ).mul_const ((ρ₁.real Set.univ + ρ₂.real Set.univ) ^ 2)).mono
      hcont_cf.aestronglyMeasurable (ae_of_all _ fun v ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (gaussianWeight_pos hτ v).le (sq_nonneg _)),
          Real.norm_of_nonneg (mul_nonneg (gaussianWeight_pos hτ v).le (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
          ((norm_sub_le _ _).trans (add_le_add (norm_charFun_le _) (norm_charFun_le _))) 2)
          (gaussianWeight_pos hτ v).le)
  have hint_sq_real : ∫ v : E, gaussianWeight τ v * ‖Δ v‖ ^ 2 = 0 := by
    have hre := congrArg Complex.re hint_sq_complex
    have hcast : ((∫ v : E, gaussianWeight τ v * ‖Δ v‖ ^ 2 : ℝ) : ℂ) =
        ∫ v : E, (gaussianWeight τ v : ℂ) * ((‖Δ v‖ ^ 2 : ℝ) : ℂ) := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_mul] using
        (Complex.ofRealCLM.integral_comp_comm hint_pos).symm
    rw [← hcast, Complex.ofReal_re] at hre; exact hre
  have hall_zero := (hcont_cf.ae_eq_iff_eq volume continuous_zero).mp
    ((integral_eq_zero_iff_of_nonneg (fun v ↦ mul_nonneg (gaussianWeight_pos hτ v).le
      (sq_nonneg _)) hint_pos).mp hint_sq_real)
  have hchar : charFun ρ₁ = charFun ρ₂ := by
    ext t; have hv := congrFun hall_zero ((2 * Real.pi)⁻¹ • t)
    simp only [Pi.zero_apply, mul_eq_zero, (gaussianWeight_pos hτ ((2 * Real.pi)⁻¹ • t)).ne',
      false_or, sq_eq_zero_iff, norm_eq_zero, Δ, sub_eq_zero, smul_smul,
      mul_inv_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0), one_smul] at hv
    exact hv
  have hμeq : μ₁ = μ₂ := hmem.map_injective (Measure.ext_of_charFun hchar)
  ext f; simp only [zero_apply, hrep f, hμeq, sub_self]

section GaussianClosedSubsetsPublic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Gaussian kernel $C_0$-universality on closed subsets**: for `0 < τ` and any closed
`S : Set E` in a finite-dimensional real inner product space, `gaussianKernel τ` on `S` is
$C_0$-universal. -/
theorem isC0DenseKernel_gaussianKernel_subtype {τ : ℝ} (hτ : 0 < τ)
    {S : Set E} (hS : IsClosed S) :
    IsC0DenseKernel (fun x y : S ↦ gaussianKernel τ (x : E) (y : E)) := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  exact isC0DenseKernel_gaussianKernel_subtype_borel hτ hS

/-- **Gaussian kernel $C_0$-universality on the full space**: `gaussianKernel τ` is
$C_0$-universal on any finite-dimensional real inner product space `E` for `0 < τ`. -/
theorem isC0DenseKernel_gaussianKernel {τ : ℝ} (hτ : 0 < τ) :
    IsC0DenseKernel (gaussianKernel (E := E) τ) :=
  (isC0DenseKernel_comp_homeomorph_iff (Homeomorph.Set.univ E)
    (gaussianKernel (E := E) τ)).mp (isC0DenseKernel_gaussianKernel_subtype hτ isClosed_univ)

/-- **Gaussian kernel universality on compact subsets**: for `0 < τ` and any compact `S : Set E`,
`gaussianKernel τ` restricted to `S` is universal (`TauCeti.IsUniversalKernel`). -/
theorem isUniversalKernel_gaussianKernel_subtype {τ : ℝ} (hτ : 0 < τ)
    {S : Set E} (hS : IsCompact S) :
    IsUniversalKernel (fun x y : S ↦ gaussianKernel τ (x : E) (y : E)) := by
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS
  exact ((isC0DenseKernel_iff_continuous_and_isUniversalKernel _).mp
    (isC0DenseKernel_gaussianKernel_subtype hτ hS.isClosed)).2

end GaussianClosedSubsetsPublic

end GaussianKernel

end PositiveDefinite

section SpecialOrthogonal

open scoped _root_.Matrix

namespace PositiveDefinite

/-- The trace-exponential kernel `specialOrthogonalKernel N τ X Y := Real.exp (τ * (Xᵀ * Y).trace)`
on `Matrix.specialOrthogonalGroup (Fin N) ℝ`. -/
@[expose] def specialOrthogonalKernel (N : ℕ) (τ : ℝ)
    (X Y : Matrix.specialOrthogonalGroup (Fin N) ℝ) : ℝ :=
  Real.exp (τ * ((X : Matrix (Fin N) (Fin N) ℝ)ᵀ * (Y : Matrix (Fin N) (Fin N) ℝ)).trace)

/-- Definitional unfolding of `PositiveDefinite.specialOrthogonalKernel`. -/
theorem specialOrthogonalKernel_def (N : ℕ) (τ : ℝ)
    (X Y : Matrix.specialOrthogonalGroup (Fin N) ℝ) :
    specialOrthogonalKernel N τ X Y =
      Real.exp (τ * ((X : Matrix (Fin N) (Fin N) ℝ)ᵀ * (Y : Matrix (Fin N) (Fin N) ℝ)).trace) :=
  rfl

private lemma so_transpose_mul_self (N : ℕ) (X : Matrix.specialOrthogonalGroup (Fin N) ℝ) :
    (X : Matrix (Fin N) (Fin N) ℝ)ᵀ * (X : Matrix (Fin N) (Fin N) ℝ) = 1 := by
  simpa [_root_.Matrix.star_eq_conjTranspose] using
    _root_.Matrix.mem_unitaryGroup_iff'.mp X.property.1

/-- Diagonal evaluation of `PositiveDefinite.specialOrthogonalKernel`. -/
@[simp, grind =]
theorem specialOrthogonalKernel_self (N : ℕ) (τ : ℝ)
    (X : Matrix.specialOrthogonalGroup (Fin N) ℝ) :
    specialOrthogonalKernel N τ X X = Real.exp (τ * N) := by
  simp [specialOrthogonalKernel, so_transpose_mul_self N X]

private def matToEuclid (N : ℕ) :
    Matrix (Fin N) (Fin N) ℝ ≃ₜ EuclideanSpace ℝ (Fin N × Fin N) where
  toFun A := WithLp.toLp 2 (Function.uncurry A)
  invFun v := fun i j ↦ v (i, j)
  left_inv _ := by ext i j; rfl
  right_inv _ := by ext ⟨i, j⟩; rfl
  continuous_toFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p ↦
    (continuous_apply p.2).comp (continuous_apply p.1))
  continuous_invFun := continuous_pi fun i ↦ continuous_pi fun j ↦
    (continuous_apply (i, j)).comp (PiLp.continuous_ofLp 2 _)

private lemma inner_matToEuclid (N : ℕ) (A B : Matrix (Fin N) (Fin N) ℝ) :
    ⟪matToEuclid N A, matToEuclid N B⟫_ℝ = (Aᵀ * B).trace := by
  simp only [matToEuclid, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma norm_sub_sq_matToEuclid_specialOrthogonal (N : ℕ)
    (X Y : Matrix.specialOrthogonalGroup (Fin N) ℝ) :
    ‖matToEuclid N X.val - matToEuclid N Y.val‖ ^ 2 =
      2 * (N : ℝ) - 2 * (X.valᵀ * Y.val).trace := by
  have hdiag (Z : Matrix.specialOrthogonalGroup (Fin N) ℝ) : (Z.valᵀ * Z.val).trace = N := by
    simp [so_transpose_mul_self N Z]
  rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_matToEuclid, inner_matToEuclid, inner_matToEuclid, hdiag X, hdiag Y]
  ring

open scoped _root_.Matrix.Norms.Elementwise in
private def matrixEntryCLM (N : ℕ) (i j : Fin N) : Matrix (Fin N) (Fin N) ℝ →L[ℝ] ℝ where
  toFun A := A i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_apply j).comp (continuous_apply i)

open scoped _root_.Matrix.Norms.Elementwise in
/-- Smoothness (`C^∞`) of the trace-exponential kernel on `Matrix (Fin N) (Fin N) ℝ`. -/
theorem contDiff_specialOrthogonalTraceExp (N : ℕ) (τ : ℝ) :
    ContDiff ℝ ⊤ (fun p : Matrix (Fin N) (Fin N) ℝ × Matrix (Fin N) (Fin N) ℝ ↦
      Real.exp (τ * (p.1ᵀ * p.2).trace)) := by
  have htr : ContDiff ℝ ⊤ (fun p : Matrix (Fin N) (Fin N) ℝ × Matrix (Fin N) (Fin N) ℝ ↦
      (p.1ᵀ * p.2).trace) := by
    rw [show (fun p : Matrix (Fin N) (Fin N) ℝ × Matrix (Fin N) (Fin N) ℝ ↦ (p.1ᵀ * p.2).trace) =
        fun p ↦ ∑ i : Fin N, ∑ j : Fin N, p.1 j i * p.2 j i by
      ext p; simp [Matrix.trace, Matrix.mul_apply, Matrix.transpose_apply]]
    exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
      ((matrixEntryCLM N j i).contDiff.comp contDiff_fst).mul
        ((matrixEntryCLM N j i).contDiff.comp contDiff_snd)
  exact (contDiff_const.mul htr).exp

/-- Positive semidefiniteness of `PositiveDefinite.specialOrthogonalKernel N τ` for `0 ≤ τ`. -/
theorem posSemidef_specialOrthogonalKernel (N : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) :
    Matrix.PosSemidef (specialOrthogonalKernel N τ) := by
  have hgram : (fun X Y : Matrix.specialOrthogonalGroup (Fin N) ℝ ↦ τ * (X.valᵀ * Y.val).trace) =
      Matrix.gram ℝ (fun X : Matrix.specialOrthogonalGroup (Fin N) ℝ ↦
        √τ • matToEuclid N X.val) := by
    ext X Y; simp only [Matrix.gram, Matrix.of_apply, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, inner_matToEuclid]; rw [← mul_assoc, Real.mul_self_sqrt hτ]
  exact (hgram ▸ Matrix.posSemidef_gram ℝ _).real_exp

/-- **Trace-exponential kernel $C_0$-universality on $SO(N)$**: `specialOrthogonalKernel N τ`
is $C_0$-universal on `Matrix.specialOrthogonalGroup (Fin N) ℝ` for `0 < τ`. -/
theorem isC0DenseKernel_specialOrthogonalKernel (N : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    IsC0DenseKernel (specialOrthogonalKernel N τ) := by
  let S : Set (EuclideanSpace ℝ (Fin N × Fin N)) :=
    matToEuclid N '' (Matrix.specialOrthogonalGroup (Fin N) ℝ : Set (Matrix (Fin N) (Fin N) ℝ))
  have hS_closed : IsClosed S :=
    (matToEuclid N).isClosed_image.mpr
      (TauCeti.Matrix.isClosed_specialOrthogonalGroup (n := Fin N) (R := ℝ))
  let e : Matrix.specialOrthogonalGroup (Fin N) ℝ ≃ₜ S :=
    { toFun := fun X ↦ ⟨matToEuclid N X.val, X.val, X.property, rfl⟩
      invFun := fun y ↦ ⟨(matToEuclid N).symm y.val, by
        obtain ⟨A, hA, hy⟩ := y.property; rw [← hy, (matToEuclid N).symm_apply_apply A]; exact hA⟩
      left_inv := fun X ↦ Subtype.ext ((matToEuclid N).symm_apply_apply X.val)
      right_inv := fun y ↦ Subtype.ext ((matToEuclid N).apply_symm_apply y.val)
      continuous_toFun :=
        ((matToEuclid N).continuous.comp continuous_subtypeVal).subtype_mk fun X ↦
          ⟨X.val, X.property, rfl⟩
      continuous_invFun :=
        ((matToEuclid N).symm.continuous.comp continuous_subtypeVal).subtype_mk fun y ↦ by
          obtain ⟨A, hA, hy⟩ := y.property
          change (matToEuclid N).symm y.val ∈ Matrix.specialOrthogonalGroup (Fin N) ℝ
          rw [← hy, (matToEuclid N).symm_apply_apply A]; exact hA }
  have hk_eq : specialOrthogonalKernel N τ =
      fun X Y : Matrix.specialOrthogonalGroup (Fin N) ℝ ↦
        Real.exp (τ * N) * gaussianKernel τ ((e X : S) : EuclideanSpace ℝ (Fin N × Fin N))
          ((e Y : S) : EuclideanSpace ℝ (Fin N × Fin N)) := by
    ext X Y; rw [specialOrthogonalKernel, gaussianKernel]
    change Real.exp (τ * (X.valᵀ * Y.val).trace) =
      Real.exp (τ * N) * Real.exp (-(τ / 2) * ‖matToEuclid N X.val - matToEuclid N Y.val‖ ^ 2)
    rw [norm_sub_sq_matToEuclid_specialOrthogonal, ← Real.exp_add]; congr 1; ring
  rw [hk_eq]
  exact ((isC0DenseKernel_comp_homeomorph_iff e _).mpr
    (isC0DenseKernel_gaussianKernel_subtype hτ hS_closed)).const_mul_of_pos (Real.exp_pos _)

/-- **Trace-exponential kernel universality on $SO(N)$**: `specialOrthogonalKernel N τ` is
universal (`TauCeti.IsUniversalKernel`) on `Matrix.specialOrthogonalGroup (Fin N) ℝ`. -/
theorem isUniversalKernel_specialOrthogonalKernel (N : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    IsUniversalKernel (specialOrthogonalKernel N τ) :=
  ((isC0DenseKernel_iff_continuous_and_isUniversalKernel _).mp
    (isC0DenseKernel_specialOrthogonalKernel N hτ)).2

end PositiveDefinite

end SpecialOrthogonal

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

namespace PositiveDefinite

section Witnesses

/-- Non-vacuity witness: `gaussianKernel τ` is $C_0$-universal on `[0, 1]` for `0 < τ`. -/
theorem isC0DenseKernel_gaussianKernel_Icc_zero_one {τ : ℝ} (hτ : 0 < τ) :
    IsC0DenseKernel (fun x y : Set.Icc (0 : ℝ) 1 ↦ gaussianKernel τ (x : ℝ) (y : ℝ)) :=
  isC0DenseKernel_gaussianKernel_subtype hτ isClosed_Icc

/-- Non-vacuity witness: `gaussianKernel τ` is universal on `[0, 1]` for `0 < τ`. -/
theorem isUniversalKernel_gaussianKernel_Icc_zero_one {τ : ℝ} (hτ : 0 < τ) :
    IsUniversalKernel (fun x y : Set.Icc (0 : ℝ) 1 ↦ gaussianKernel τ (x : ℝ) (y : ℝ)) :=
  isUniversalKernel_gaussianKernel_subtype hτ isCompact_Icc

/-- Non-vacuity witness: `gaussianKernel τ` is $C_0$-universal on `ℝ` for `0 < τ`. -/
theorem isC0DenseKernel_gaussianKernel_real {τ : ℝ} (hτ : 0 < τ) :
    IsC0DenseKernel (gaussianKernel (E := ℝ) τ) :=
  isC0DenseKernel_gaussianKernel hτ

/-- Sharpness witness: the constant kernel `1` on `ℝ` fails `IsC0Kernel`. -/
theorem not_isC0Kernel_const_one_real : ¬ IsC0Kernel (fun _ _ : ℝ ↦ (1 : ℝ)) := by
  intro hk
  obtain ⟨K, hK, hKout⟩ := mem_cocompact.mp
    (Metric.tendsto_nhds.mp (hk.tendsto_cocompact 0) (1 / 2) (by norm_num))
  have huniv : K = Set.univ := by
    ext x; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    by_contra hx; have hlt := hKout hx
    simp only [Set.mem_ofPred_eq, dist_zero_right, norm_one] at hlt; norm_num at hlt
  obtain ⟨B, hB⟩ := (huniv ▸ hK).bddAbove
  linarith [hB (Set.mem_univ (B + 1))]

/-- Sharpness witness: the constant kernel `1` on `Fin 2` fails `IsC0DenseKernel`. -/
theorem not_isC0DenseKernel_const_one_finTwo :
    ¬ IsC0DenseKernel (fun _ _ : Fin 2 ↦ (1 : ℝ)) := by
  intro hk
  let S : Set C₀(Fin 2, ℝ) :=
    Submodule.span ℝ {f : C₀(Fin 2, ℝ) | ∃ _ : Fin 2, ⇑f = fun _ ↦ (1 : ℝ)}
  have hclosed : IsClosed {f : C₀(Fin 2, ℝ) |
      ZeroAtInftyContinuousMap.evalCLM ℝ (0 : Fin 2) f =
        ZeroAtInftyContinuousMap.evalCLM ℝ (1 : Fin 2) f} :=
    isClosed_eq (ZeroAtInftyContinuousMap.evalCLM ℝ (0 : Fin 2)).continuous
      (ZeroAtInftyContinuousMap.evalCLM ℝ (1 : Fin 2)).continuous
  have hsub : S ⊆ {f : C₀(Fin 2, ℝ) |
      ZeroAtInftyContinuousMap.evalCLM ℝ (0 : Fin 2) f =
        ZeroAtInftyContinuousMap.evalCLM ℝ (1 : Fin 2) f} := by
    intro f hf; simp only [Set.mem_ofPred_eq, ZeroAtInftyContinuousMap.evalCLM_apply]
    induction hf using Submodule.span_induction with
    | mem g hg => obtain ⟨_, hgx⟩ := hg; simp [hgx]
    | zero => simp
    | add _ _ _ _ hu hv => simp [hu, hv]
    | smul _ _ _ hu => simp [hu]
  let e₀ : C₀(Fin 2, ℝ) :=
    { toFun := fun i ↦ if i = 0 then 1 else 0
      continuous_toFun := continuous_of_discreteTopology
      zero_at_infty' := by simp }
  have he₀_eq := (closure_minimal hsub hclosed) (hk.dense_span e₀)
  simp only [Set.mem_ofPred_eq, ZeroAtInftyContinuousMap.evalCLM_apply] at he₀_eq
  norm_num [e₀] at he₀_eq

end Witnesses

end PositiveDefinite

namespace RKHS

section Witness

/-- Joint non-vacuity witness on a non-compact infinite-dimensional RKHS: the Kolmogorov space of
`gaussianKernel (E := ℝ) 1` satisfies `PositiveDefinite.IsC0DenseKernel`, embeds continuously
into `C₀(ℝ, ℝ)` with operator norm `≤ 1`, and pairs non-trivially with `exp (-x^2) ∈ L¹(volume)`. -/
example :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H ℝ ℝ),
      PositiveDefinite.IsC0DenseKernel (fun x y : ℝ ↦ kernel H x y 1) ∧
        (∀ hk : PositiveDefinite.IsC0Kernel (fun x y : ℝ ↦ kernel H x y 1),
          ∀ f : H, ‖toZeroAtInftyContinuousMap hk f‖ ≤ ‖f‖) ∧
        Integrable (fun x : ℝ ↦ Real.exp (-x ^ 2)) volume ∧
        ∫ x : ℝ, kerFun H 0 1 x * Real.exp (-x ^ 2) ∂volume ≠ 0 := by
  have hK := PositiveDefinite.posSemidef_gaussianKernel (E := ℝ) (τ := 1) zero_le_one
  let : Fact (TauCeti.positiveDefiniteKernelOperator
      (PositiveDefinite.gaussianKernel (E := ℝ) 1)).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator hK⟩
  let H := RKHS.OfKernel
    (TauCeti.positiveDefiniteKernelOperator (PositiveDefinite.gaussianKernel (E := ℝ) 1))
  have hker (x y : ℝ) : kernel H x y 1 = PositiveDefinite.gaussianKernel 1 x y := by
    rw [RKHS.OfKernel.kernel_ofKernel, TauCeti.positiveDefiniteKernelOperator_apply, mul_one]
  have hk_univ : PositiveDefinite.IsC0DenseKernel (fun x y : ℝ ↦ kernel H x y 1) := by
    rw [funext₂ hker]; exact PositiveDefinite.isC0DenseKernel_gaussianKernel_real zero_lt_one
  refine ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, hk_univ,
    fun hk f ↦ ?_, ?_, ?_⟩
  · simpa only [Real.sqrt_one, one_mul] using
      norm_toZeroAtInftyContinuousMap_le_of_diag_le hk (C := 1) (fun x ↦ by rw [hker x x]; simp) f
  · simpa only [neg_mul, one_mul] using integrable_exp_neg_mul_sq (b := (1 : ℝ)) zero_lt_one
  · have hpos : 0 < ∫ x : ℝ, kerFun H 0 1 x * Real.exp (-x ^ 2) ∂volume := by
      have heq_pos : (fun x : ℝ ↦ kerFun H 0 1 x * Real.exp (-x ^ 2)) =
          fun x : ℝ ↦ Real.exp (-(3 / 2 : ℝ) * x ^ 2) := by
        ext x; rw [kerFun_one_eq_kernel, hker 0 x, PositiveDefinite.gaussianKernel_def,
          ← Real.exp_add]
        congr 1; simp only [zero_sub, norm_neg, Real.norm_eq_abs, sq_abs]; ring
      rw [heq_pos, integral_gaussian (3 / 2 : ℝ)]; positivity
    exact hpos.ne'

end Witness

end RKHS
