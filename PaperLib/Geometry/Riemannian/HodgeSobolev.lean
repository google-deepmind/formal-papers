/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.HodgeLaplacian
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import TauCeti.Analysis.Sobolev.BesselPotential.Duality
public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
public import TauCeti.Analysis.Sobolev.BesselPotential.Multiplication
public import TauCeti.Analysis.Sobolev.BesselPotential.Postcomp

import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Linear
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity

/-!
# Global Form Hilbert Spaces, Bessel-Potential Duality, and Chart Localization

This module builds the global `L²` and `H¹` Hilbert spaces of differential `k`-forms on a compact
oriented boundaryless Riemannian manifold (`HodgeL2`, `HodgeH1`, `hodgeInc`, `hodgeDirichlet`),
Fourier/Bessel-potential duality and derivative estimates on the complexified form fiber
`FormFiber m k`, chart localization and reconstruction maps (`localizeH`, `reconstructH`), and a
finite smooth coordinate partition of unity (`HodgeCover`, `exists_hodgeCover`).
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Module PaperLib Set
open scoped ContDiff Manifold InnerProductSpace Topology ENNReal SchwartzMap
  BesselPotentialSpace FourierTransform LineDeriv Real

namespace TauCeti

/-! ### Section 1: Global `L²` and `H¹` Hilbert spaces of differential `k`-forms -/

section GlobalSpaces

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {m k l : ℕ}

/-- The global `L²` inner product `∫_M ⟨α, β⟩ vol_g` of two smooth `k`-forms. -/
def hodgeInner (o : Manifold.Orientation I M (Fin m)) (α β : SmoothForm I M ℝ k) : ℝ :=
  integralTopForm o (fun x ↦
    alternatingFormInner (TangentSpace I x) k (α.val x) (β.val x) • riemannianVolumeForm o x)

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem hodgeInner_def (o : Manifold.Orientation I M (Fin m)) (α β : SmoothForm I M ℝ k) :
    hodgeInner o α β = integralTopForm o (fun x ↦
      alternatingFormInner (TangentSpace I x) k (α.val x) (β.val x) • riemannianVolumeForm o x) :=
  (rfl)

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem hodgeInner_comm (o : Manifold.Orientation I M (Fin m)) (α β : SmoothForm I M ℝ k) :
    hodgeInner o α β = hodgeInner o β α :=
  RoughForm.integralTopForm_inner_smul_riemannianVolumeForm_comm o α.val β.val

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem hodgeInner_self_nonneg [NeZero m] (o : Manifold.Orientation I M (Fin m))
    (α : SmoothForm I M ℝ k) : 0 ≤ hodgeInner o α α :=
  RoughForm.integralTopForm_inner_self_smul_riemannianVolumeForm_nonneg o α.val

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem hodgeInner_smul_left (o : Manifold.Orientation I M (Fin m)) (r : ℝ)
    (α β : SmoothForm I M ℝ k) :
    hodgeInner o (r • α) β = r * hodgeInner o α β := by
  have heq : (fun x ↦ alternatingFormInner (TangentSpace I x) k ((r • α).val x) (β.val x) •
        riemannianVolumeForm o x : RoughForm I M ℝ m) =
      r • (fun x ↦ alternatingFormInner (TangentSpace I x) k (α.val x) (β.val x) •
        riemannianVolumeForm o x : RoughForm I M ℝ m) := by
    funext x
    change alternatingFormInner (TangentSpace I x) k (r • α.val x) (β.val x) •
      riemannianVolumeForm o x = _
    rw [LinearMap.map_smul₂, smul_eq_mul, mul_smul]
    rfl
  rw [hodgeInner, heq, integralTopForm_smul, hodgeInner]

theorem hodgeInner_add_left [CompactSpace M] (o : Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (α β γ : SmoothForm I M ℝ k) :
    hodgeInner o (α + β) γ = hodgeInner o α γ + hodgeInner o β γ :=
  SmoothForm.integralTopForm_inner_add_left o hkl α β γ
    (.inr ((mem_compactlySupportedForms I).mpr (isClosed_tsupport _).isCompact))

theorem hodgeInner_self_eq_zero_iff [CompactSpace M] [NeZero m]
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (α : SmoothForm I M ℝ k) :
    hodgeInner o α α = 0 ↔ α = 0 :=
  SmoothForm.integralTopForm_inner_self_smul_riemannianVolumeForm_eq_zero_iff o hkl
    ((mem_compactlySupportedForms I).mpr (isClosed_tsupport _).isCompact)

theorem hodgeInner_hodgeLaplacian_comm [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (α β : SmoothForm I M ℝ k) :
    hodgeInner o (SmoothForm.hodgeLaplacian o hkl α) β =
      hodgeInner o α (SmoothForm.hodgeLaplacian o hkl β) :=
  SmoothForm.integralTopForm_inner_hodgeLaplacian_eq_inner_hodgeLaplacian o hkl α β
    (.inl ((mem_compactlySupportedForms I).mpr (isClosed_tsupport _).isCompact))

theorem hodgeInner_hodgeLaplacian_self_nonneg [BoundarylessManifold I M] [T2Space M]
    [CompactSpace M] (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (α : SmoothForm I M ℝ k) :
    0 ≤ hodgeInner o (SmoothForm.hodgeLaplacian o hkl α) α :=
  SmoothForm.integralTopForm_inner_hodgeLaplacian_self_nonneg o hkl
    ((mem_compactlySupportedForms I).mpr (isClosed_tsupport _).isCompact)

/-- Pointwise scalar multiplication of a smooth `k`-form by a smooth real function. -/
def smulSmoothForm (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (φ : SmoothForm I M ℝ k) :
    SmoothForm I M ℝ k :=
  ⟨fun x ↦ f x • φ.val x, (φ.isSmoothForm.fun_smul hf).mem_smoothBundleForms⟩

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem smulSmoothForm_apply (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (φ : SmoothForm I M ℝ k)
    (x : M) : (smulSmoothForm f hf φ).val x = f x • φ.val x := (rfl)

/-- If `|f x| ≤ C` everywhere on `M`, then `∫ |f φ|² vol ≤ C² ∫ |φ|² vol`. -/
theorem hodgeInner_smulSmoothForm_le [CompactSpace M] [NeZero m]
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) {C : ℝ} (hC : ∀ x, |f x| ≤ C)
    (φ : SmoothForm I M ℝ k) :
    hodgeInner o (smulSmoothForm f hf φ) (smulSmoothForm f hf φ) ≤ C ^ 2 * hodgeInner o φ φ := by
  let ψ₁ : RoughForm I M ℝ m := fun x ↦
    (C ^ 2 * alternatingFormInner (TangentSpace I x) k (φ.val x)
        (φ.val x)) • riemannianVolumeForm o x
  let ψ₂ : RoughForm I M ℝ m := fun x ↦
    alternatingFormInner (TangentSpace I x) k ((smulSmoothForm f hf φ).val x)
      ((smulSmoothForm f hf φ).val x) • riemannianVolumeForm o x
  let diff : RoughForm I M ℝ m := fun x ↦
    ((C ^ 2 - f x ^ 2) * alternatingFormInner (TangentSpace I x) k (φ.val x) (φ.val x)) •
      riemannianVolumeForm o x
  have hdiff_eq : ψ₁ = diff + ψ₂ := by
    funext x
    change (C ^ 2 * alternatingFormInner (TangentSpace I x) k (φ.val x) (φ.val x)) •
        riemannianVolumeForm o x =
      ((C ^ 2 - f x ^ 2) * alternatingFormInner (TangentSpace I x) k (φ.val x) (φ.val x)) •
          riemannianVolumeForm o x +
        alternatingFormInner (TangentSpace I x) k (f x • φ.val x) (f x • φ.val x) •
          riemannianVolumeForm o x
    rw [LinearMap.map_smul₂, map_smul, smul_eq_mul, smul_eq_mul, ← add_smul]
    congr 1
    ring
  have hsm_φ : IsSmoothForm I 0 (fun x ↦
      alternatingFormInner (TangentSpace I x) k (φ.val x) (φ.val x) • riemannianVolumeForm o x) :=
    (SmoothForm.isSmoothForm_inner_smul_riemannianVolumeForm o hkl φ φ).of_le bot_le
  have hsm_diff : IsSmoothForm I 0 diff := by
    have hcoeff : ContMDiff I 𝓘(ℝ) 0 (fun x ↦ C ^ 2 - f x ^ 2) :=
      contMDiff_const.sub ((hf.of_le bot_le).pow 2)
    have hEq : diff = fun x ↦ (C ^ 2 - f x ^ 2) •
        (alternatingFormInner (TangentSpace I x) k (φ.val x)
            (φ.val x) • riemannianVolumeForm o x) := by
      funext x; simp only [diff, mul_smul]
    rw [hEq]
    exact hsm_φ.fun_smul hcoeff
  have hsm_ψ₂ : IsSmoothForm I 0 ψ₂ :=
    (SmoothForm.isSmoothForm_inner_smul_riemannianVolumeForm o hkl
      (smulSmoothForm f hf φ) (smulSmoothForm f hf φ)).of_le bot_le
  have hnonneg : 0 ≤ integralTopForm o diff := by
    refine integralTopForm_nonneg o fun x b hb ↦ ?_
    have _ := o.fact_finrank_tangentSpace x
    simp only [diff, smul_apply, smul_eq_mul]
    have h1 : 0 ≤ C ^ 2 - f x ^ 2 := by
      have habs : f x ^ 2 ≤ C ^ 2 := by
        rw [← sq_abs (f x)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hC x) 2
      linarith
    have h2 : 0 ≤ alternatingFormInner (TangentSpace I x) k (φ.val x) (φ.val x) :=
      alternatingFormInner_self_nonneg _
    have h3 : 0 ≤ riemannianVolumeForm o x b := by
      rw [riemannianVolumeForm_apply]
      exact (Orientation.volumeForm_apply_pos_iff.2 hb).le
    exact mul_nonneg (mul_nonneg h1 h2) h3
  have hψ₁ : integralTopForm o ψ₁ = C ^ 2 * hodgeInner o φ φ := by
    have heq : ψ₁ = C ^ 2 • (fun x ↦
        alternatingFormInner (TangentSpace I x) k (φ.val x) (φ.val x) • riemannianVolumeForm o x :
        RoughForm I M ℝ m) := by
      funext x; simp only [ψ₁, Pi.smul_apply, mul_smul]
    rw [heq, integralTopForm_smul, hodgeInner]
  have hadd : integralTopForm o ψ₁ = integralTopForm o diff + integralTopForm o ψ₂ := by
    rw [hdiff_eq]
    exact integralTopForm_add o hsm_diff hsm_ψ₂ (isClosed_tsupport _).isCompact
      (isClosed_tsupport _).isCompact
  change integralTopForm o ψ₂ ≤ C ^ 2 * hodgeInner o φ φ
  linarith

/-- Pre-completion `L²` space of smooth `k`-forms. -/
def PreHodgeL2 (_o : Manifold.Orientation I M (Fin m)) (_hkl : k + l = m) : Type _ :=
  SmoothForm I M ℝ k

instance (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    AddCommGroup (PreHodgeL2 o hkl) :=
  inferInstanceAs (AddCommGroup (SmoothForm I M ℝ k))

instance (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    Module ℝ (PreHodgeL2 o hkl) :=
  inferInstanceAs (Module ℝ (SmoothForm I M ℝ k))

/-- Canonical linear equivalence `SmoothForm I M ℝ k ≃ₗ[ℝ] PreHodgeL2 o hkl`. -/
def toPreHodgeL2 (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    SmoothForm I M ℝ k ≃ₗ[ℝ] PreHodgeL2 o hkl :=
  LinearEquiv.refl ℝ _

/-- Canonical linear equivalence `PreHodgeL2 o hkl ≃ₗ[ℝ] SmoothForm I M ℝ k`. -/
def ofPreHodgeL2 (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    PreHodgeL2 o hkl ≃ₗ[ℝ] SmoothForm I M ℝ k :=
  (toPreHodgeL2 o hkl).symm

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
@[simp]
theorem toPreHodgeL2_ofPreHodgeL2 (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (u : PreHodgeL2 o hkl) : toPreHodgeL2 o hkl (ofPreHodgeL2 o hkl u) = u := (rfl)

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
@[simp]
theorem ofPreHodgeL2_toPreHodgeL2 (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (u : SmoothForm I M ℝ k) : ofPreHodgeL2 o hkl (toPreHodgeL2 o hkl u) = u := (rfl)

/-- The `L²` pre-inner product core on `PreHodgeL2`. -/
abbrev preHodgeL2Core [CompactSpace M] [NeZero m]
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    PreInnerProductSpace.Core ℝ (PreHodgeL2 o hkl) where
  inner u v := hodgeInner o (ofPreHodgeL2 o hkl u) (ofPreHodgeL2 o hkl v)
  conj_inner_symm u v := by simp only [conj_trivial]; exact hodgeInner_comm o _ _
  re_inner_nonneg u := by simp only [RCLike.re_to_real]; exact hodgeInner_self_nonneg o _
  add_left u v w := by
    rw [map_add]
    exact hodgeInner_add_left o hkl _ _ _
  smul_left u v r := by
    simp only [map_smul, conj_trivial]
    exact hodgeInner_smul_left o r _ _

instance [CompactSpace M] [NeZero m] (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    SeminormedAddCommGroup (PreHodgeL2 o hkl) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := preHodgeL2Core o hkl)

instance [CompactSpace M] [NeZero m] (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    InnerProductSpace ℝ (PreHodgeL2 o hkl) :=
  InnerProductSpace.ofCore (preHodgeL2Core o hkl)

theorem inner_toPreHodgeL2 [CompactSpace M] [NeZero m]
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (α β : SmoothForm I M ℝ k) :
    ⟪toPreHodgeL2 o hkl α, toPreHodgeL2 o hkl β⟫_ℝ = hodgeInner o α β := by
  change hodgeInner o (ofPreHodgeL2 o hkl (toPreHodgeL2 o hkl α))
    (ofPreHodgeL2 o hkl (toPreHodgeL2 o hkl β)) = hodgeInner o α β
  simp only [ofPreHodgeL2_toPreHodgeL2]

/-- The Hilbert space `L² Ω^k(M)` of square-integrable `k`-forms. -/
abbrev HodgeL2 [CompactSpace M] [NeZero m]
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :=
  UniformSpace.Completion (PreHodgeL2 o hkl)

/-- Inclusion of smooth `k`-forms into `HodgeL2`. -/
def toH [CompactSpace M] [NeZero m] (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    SmoothForm I M ℝ k →ₗ[ℝ] HodgeL2 o hkl :=
  UniformSpace.Completion.toComplL.toLinearMap ∘ₗ (toPreHodgeL2 o hkl).toLinearMap

theorem toH_apply [CompactSpace M] [NeZero m]
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (α : SmoothForm I M ℝ k) :
    toH o hkl α = ((toPreHodgeL2 o hkl α : PreHodgeL2 o hkl) : HodgeL2 o hkl) := (rfl)

@[simp]
theorem inner_toH [CompactSpace M] [NeZero m]
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (α β : SmoothForm I M ℝ k) :
    ⟪toH o hkl α, toH o hkl β⟫_ℝ = hodgeInner o α β := by
  rw [toH_apply, toH_apply, UniformSpace.Completion.inner_coe, inner_toPreHodgeL2]

theorem norm_toH_sq [CompactSpace M] [NeZero m]
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (α : SmoothForm I M ℝ k) :
    ‖toH o hkl α‖ ^ 2 = hodgeInner o α α := by
  rw [← real_inner_self_eq_norm_sq, inner_toH]

theorem denseRange_toH [CompactSpace M] [NeZero m]
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) : DenseRange (toH o hkl) :=
  UniformSpace.Completion.denseRange_coe.comp (toPreHodgeL2 o hkl).surjective.denseRange
    (UniformSpace.Completion.continuous_coe _)

theorem toH_injective [CompactSpace M] [NeZero m]
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) : Function.Injective (toH o hkl) := by
  rw [injective_iff_map_eq_zero]
  intro α hα
  have h0 : hodgeInner o α α = 0 := by
    rw [← norm_toH_sq o hkl α, hα, norm_zero, zero_pow two_ne_zero]
  exact (hodgeInner_self_eq_zero_iff o hkl α).1 h0

/-- Pre-completion `H¹` space of smooth `k`-forms with inner product `⟨α, β⟩ + ⟨Δα, β⟩`. -/
def PreHodgeH1 (_o : Manifold.Orientation I M (Fin m)) (_hkl : k + l = m) : Type _ :=
  SmoothForm I M ℝ k

instance (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    AddCommGroup (PreHodgeH1 o hkl) :=
  inferInstanceAs (AddCommGroup (SmoothForm I M ℝ k))

instance (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    Module ℝ (PreHodgeH1 o hkl) :=
  inferInstanceAs (Module ℝ (SmoothForm I M ℝ k))

/-- Canonical linear equivalence `SmoothForm I M ℝ k ≃ₗ[ℝ] PreHodgeH1 o hkl`. -/
def toPreHodgeH1 (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    SmoothForm I M ℝ k ≃ₗ[ℝ] PreHodgeH1 o hkl :=
  LinearEquiv.refl ℝ _

/-- Canonical linear equivalence `PreHodgeH1 o hkl ≃ₗ[ℝ] SmoothForm I M ℝ k`. -/
def ofPreHodgeH1 (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    PreHodgeH1 o hkl ≃ₗ[ℝ] SmoothForm I M ℝ k :=
  (toPreHodgeH1 o hkl).symm

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
@[simp]
theorem toPreHodgeH1_ofPreHodgeH1 (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (u : PreHodgeH1 o hkl) : toPreHodgeH1 o hkl (ofPreHodgeH1 o hkl u) = u := (rfl)

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
@[simp]
theorem ofPreHodgeH1_toPreHodgeH1 (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (u : SmoothForm I M ℝ k) : ofPreHodgeH1 o hkl (toPreHodgeH1 o hkl u) = u := (rfl)

section ClosedManifold

variable [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [NeZero m]

/-- The `H¹` pre-inner product core `⟨α, β⟩_{L²} + ⟨Δα, β⟩_{L²}` on `PreHodgeH1`. -/
abbrev preHodgeH1Core (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    PreInnerProductSpace.Core ℝ (PreHodgeH1 o hkl) where
  inner u v := hodgeInner o (ofPreHodgeH1 o hkl u) (ofPreHodgeH1 o hkl v) +
    hodgeInner o (SmoothForm.hodgeLaplacian o hkl (ofPreHodgeH1 o hkl u)) (ofPreHodgeH1 o hkl v)
  conj_inner_symm u v := by
    simp only [conj_trivial]
    rw [hodgeInner_comm o (ofPreHodgeH1 o hkl v),
      hodgeInner_hodgeLaplacian_comm o hkl (ofPreHodgeH1 o hkl v),
      hodgeInner_comm o (ofPreHodgeH1 o hkl v)]
  re_inner_nonneg u := by
    simp only [RCLike.re_to_real]
    exact add_nonneg (hodgeInner_self_nonneg o _) (hodgeInner_hodgeLaplacian_self_nonneg o hkl _)
  add_left u v w := by
    simp only [map_add, hodgeInner_add_left o hkl]
    ring
  smul_left u v r := by
    simp only [map_smul, conj_trivial, hodgeInner_smul_left o r]
    ring

instance (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    SeminormedAddCommGroup (PreHodgeH1 o hkl) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := preHodgeH1Core o hkl)

instance (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    InnerProductSpace ℝ (PreHodgeH1 o hkl) :=
  InnerProductSpace.ofCore (preHodgeH1Core o hkl)

theorem inner_toPreHodgeH1 (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (α β : SmoothForm I M ℝ k) :
    ⟪toPreHodgeH1 o hkl α, toPreHodgeH1 o hkl β⟫_ℝ =
      hodgeInner o α β + hodgeInner o (SmoothForm.hodgeLaplacian o hkl α) β := (rfl)

/-- The Hilbert space `H¹ Ω^k(M)` completing smooth `k`-forms under `⟨α, α⟩ + ⟨Δα, α⟩`. -/
abbrev HodgeH1 (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :=
  UniformSpace.Completion (PreHodgeH1 o hkl)

/-- Inclusion of smooth `k`-forms into `HodgeH1`. -/
def toV (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    SmoothForm I M ℝ k →ₗ[ℝ] HodgeH1 o hkl :=
  UniformSpace.Completion.toComplL.toLinearMap ∘ₗ (toPreHodgeH1 o hkl).toLinearMap

theorem toV_apply (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (α : SmoothForm I M ℝ k) :
    toV o hkl α = ((toPreHodgeH1 o hkl α : PreHodgeH1 o hkl) : HodgeH1 o hkl) := (rfl)

@[simp]
theorem inner_toV (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (α β : SmoothForm I M ℝ k) :
    ⟪toV o hkl α, toV o hkl β⟫_ℝ =
      hodgeInner o α β + hodgeInner o (SmoothForm.hodgeLaplacian o hkl α) β := by
  rw [toV_apply, toV_apply, UniformSpace.Completion.inner_coe, inner_toPreHodgeH1]

theorem norm_toV_sq (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (α : SmoothForm I M ℝ k) :
    ‖toV o hkl α‖ ^ 2 =
      hodgeInner o α α + hodgeInner o (SmoothForm.hodgeLaplacian o hkl α) α := by
  rw [← real_inner_self_eq_norm_sq, inner_toV]

theorem denseRange_toV (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    DenseRange (toV o hkl) :=
  UniformSpace.Completion.denseRange_coe.comp (toPreHodgeH1 o hkl).surjective.denseRange
    (UniformSpace.Completion.continuous_coe _)

/-- Natural contractive inclusion `HodgeH1 o hkl →L[ℝ] HodgeL2 o hkl`. -/
def hodgeInc (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    HodgeH1 o hkl →L[ℝ] HodgeL2 o hkl :=
  (toH o hkl).extendOfNorm (toV o hkl)

theorem norm_toH_le_norm_toV (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (α : SmoothForm I M ℝ k) :
    ‖toH o hkl α‖ ≤ 1 * ‖toV o hkl α‖ := by
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_toH_sq, norm_toV_sq]
  exact le_add_of_nonneg_right (hodgeInner_hodgeLaplacian_self_nonneg o hkl α)

@[simp]
theorem hodgeInc_toV (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (α : SmoothForm I M ℝ k) :
    hodgeInc o hkl (toV o hkl α) = toH o hkl α :=
  LinearMap.extendOfNorm_eq (denseRange_toV o hkl) ⟨1, norm_toH_le_norm_toV o hkl⟩ α

theorem norm_hodgeInc_apply_le (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (w : HodgeH1 o hkl) : ‖hodgeInc o hkl w‖ ≤ ‖w‖ := by
  unfold hodgeInc
  simpa only [one_mul] using
    LinearMap.norm_extendOfNorm_apply_le (denseRange_toV o hkl) 1 (norm_toH_le_norm_toV o hkl) w

/-- The continuous Dirichlet bilinear form `B(w, v) = ⟪w, v⟫_{H¹} - ⟪J w, J v⟫_{L²}` on
`HodgeH1`. -/
def hodgeDirichlet (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    HodgeH1 o hkl →L[ℝ] HodgeH1 o hkl →L[ℝ] ℝ :=
  innerSL ℝ - (innerSL ℝ).bilinearComp (hodgeInc o hkl) (hodgeInc o hkl)

theorem hodgeDirichlet_apply (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (w v : HodgeH1 o hkl) :
    hodgeDirichlet o hkl w v = ⟪w, v⟫_ℝ - ⟪hodgeInc o hkl w, hodgeInc o hkl v⟫_ℝ := (rfl)

@[simp]
theorem hodgeDirichlet_toV (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (α β : SmoothForm I M ℝ k) :
    hodgeDirichlet o hkl (toV o hkl α) (toV o hkl β) =
      hodgeInner o (SmoothForm.hodgeLaplacian o hkl α) β := by
  rw [hodgeDirichlet_apply, inner_toV, hodgeInc_toV, hodgeInc_toV, inner_toH, add_sub_cancel_left]

theorem hodgeDirichlet_comm (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (w v : HodgeH1 o hkl) :
    hodgeDirichlet o hkl w v = hodgeDirichlet o hkl v w := by
  rw [hodgeDirichlet_apply, hodgeDirichlet_apply, real_inner_comm,
    real_inner_comm (hodgeInc o hkl w)]

/-- Exact Gårding identity `1 * ‖w‖² = B(w, w) + 1 * ‖J w‖²`. -/
theorem norm_sq_eq_hodgeDirichlet_add (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (w : HodgeH1 o hkl) :
    1 * ‖w‖ ^ 2 = hodgeDirichlet o hkl w w + 1 * ‖hodgeInc o hkl w‖ ^ 2 := by
  rw [one_mul, one_mul, hodgeDirichlet_apply, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, sub_add_cancel]

/-- Green's identity on `HodgeH1`: `⟪w, toV φ⟫_{H¹} = ⟪J w, toH (φ + Δφ)⟫_{L²}`. -/
theorem inner_toV_right (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (w : HodgeH1 o hkl) (φ : SmoothForm I M ℝ k) :
    ⟪w, toV o hkl φ⟫_ℝ =
      ⟪hodgeInc o hkl w, toH o hkl (φ + SmoothForm.hodgeLaplacian o hkl φ)⟫_ℝ := by
  refine (denseRange_toV o hkl).induction_on w (isClosed_eq (by fun_prop) (by fun_prop)) fun α ↦ ?_
  rw [inner_toV, hodgeInc_toV, inner_toH, hodgeInner_comm o α (φ + _),
    hodgeInner_add_left o hkl, hodgeInner_comm o φ α,
    hodgeInner_hodgeLaplacian_comm o hkl φ α, hodgeInner_comm o φ]

/-- Weak Laplacian identity on `HodgeH1`: `B(w, toV φ) = ⟪J w, toH (Δφ)⟫_{L²}`. -/
theorem hodgeDirichlet_toV_right (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (w : HodgeH1 o hkl) (φ : SmoothForm I M ℝ k) :
    hodgeDirichlet o hkl w (toV o hkl φ) =
      ⟪hodgeInc o hkl w, toH o hkl (SmoothForm.hodgeLaplacian o hkl φ)⟫_ℝ := by
  rw [hodgeDirichlet_apply, inner_toV_right, hodgeInc_toV, map_add, inner_add_right,
    add_sub_cancel_left]

/-- The inclusion `HodgeH1 → HodgeL2` is injective. -/
theorem hodgeInc_injective (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    Function.Injective (hodgeInc o hkl) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  refine (denseRange_toV o hkl).eq_zero_of_inner_left ℝ fun φ ↦ ?_
  rw [inner_toV_right, hw, inner_zero_left]

end ClosedManifold

end GlobalSpaces

/-! ### Section 2: Fourier and Bessel-potential helpers on `FormFiber m k` -/

section FiberSobolev

variable {m k : ℕ}

@[simp]
theorem norm_realToFiber_sq (v : FormIdx m k → ℝ) :
    ‖realToFiber m k v‖ ^ 2 = ∑ s : FormIdx m k, v s ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp [realToFiber_apply]

theorem sum_sq_fiberRe_le_norm_sq (z : FormFiber m k) :
    ∑ s : FormIdx m k, fiberRe m k z s ^ 2 ≤ ‖z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  rw [fiberRe_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq]
  exact le_add_of_nonneg_right (mul_self_nonneg _)

theorem sum_sq_fiberIm_le_norm_sq (z : FormFiber m k) :
    ∑ s : FormIdx m k, fiberIm m k z s ^ 2 ≤ ‖z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  rw [fiberIm_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq]
  exact le_add_of_nonneg_left (mul_self_nonneg _)

/-- Complex-linear isometry `FormFiber m k →ₗᵢ[ℂ] StrongDual ℂ (FormFiber m k)` given by the
non-conjugate coordinate dot product `(v, u) ↦ ∑ s, v s * u s`. -/
def fibToDual (m k : ℕ) : FormFiber m k →ₗᵢ[ℂ] StrongDual ℂ (FormFiber m k) where
  toLinearMap :=
    { toFun := fun v ↦ LinearMap.toContinuousLinearMap
        { toFun := fun u ↦ ∑ s : FormIdx m k, v s * u s
          map_add' := fun u₁ u₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun c u ↦ by
            simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ ↦ by ring }
      map_add' := fun v₁ v₂ ↦ by ext u; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        ext u
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          smul_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ by ring }
  norm_map' v := by
    let w : FormFiber m k := WithLp.toLp 2 fun s ↦ star (v s)
    have hEq : LinearMap.toContinuousLinearMap
        { toFun := fun u : FormFiber m k ↦ ∑ s : FormIdx m k, v s * u s
          map_add' := fun u₁ u₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun c u ↦ by
            simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ ↦ by ring } = innerSL ℂ w := by
      ext u
      simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply, w]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp [mul_comm]
    change ‖LinearMap.toContinuousLinearMap _‖ = ‖v‖
    rw [hEq, innerSL_apply_norm]
    refine sq_eq_sq₀ (norm_nonneg w) (norm_nonneg v) |>.1 ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp [w]

@[simp]
theorem fibToDual_apply (v u : FormFiber m k) :
    fibToDual m k v u = ∑ s : FormIdx m k, v s * u s := (rfl)

/-- **Duality bound in `H^{-s}`**: for a Schwartz function `w`, if the bilinear pairing
`v ↦ ∫ ∑ s, w y s * v y s` is bounded by `C * ‖v‖_{H^s}`, then `‖w‖_{H^{-s}} ≤ C`. -/
theorem norm_toBesselPotentialSpaceCLM_neg_le (s : ℝ) {C : ℝ} (hC : 0 ≤ C)
    (w : 𝓢(CoordinateSpace m, FormFiber m k))
    (hbound : ∀ v : 𝓢(CoordinateSpace m, FormFiber m k),
      ‖∫ y, ∑ idx : FormIdx m k, w y idx * v y idx‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 v‖) :
    ‖SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 w‖ ≤ C := by
  let L : FormFiber m k →L[ℂ] StrongDual ℂ (FormFiber m k) :=
    (fibToDual m k).toContinuousLinearMap
  let w' : 𝓢(CoordinateSpace m, StrongDual ℂ (FormFiber m k)) :=
    SchwartzMap.postcompCLM L w
  have hnorm_eq : ‖SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 w'‖ =
      ‖SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 w‖ := by
    rw [SchwartzMap.toBesselPotentialSpaceCLM_postcompCLM L w,
      ← BesselPotentialSpace.norm_toLp_eq, ← BesselPotentialSpace.norm_toLp_eq,
      BesselPotentialSpace.toLp_postcomp, Lp.norm_def, Lp.norm_def]
    congr 1
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
    filter_upwards [L.coeFn_compLp (SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 w).toLp] with x hx
    rw [hx]
    exact (fibToDual m k).norm_map _
  rw [← hnorm_eq, ← (BesselPotentialSpace.dualEquiv (E := CoordinateSpace m)
    (F := FormFiber m k) s 2 2 ENNReal.ofNat_ne_top).norm_map]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun u ↦ ?_
  refine (SchwartzMap.denseRange_toBesselPotentialSpaceCLM (p := 2) s
    ENNReal.ofNat_ne_top).induction_on u (isClosed_le (by fun_prop) (by fun_prop)) fun v ↦ ?_
  rw [BesselPotentialSpace.dualEquiv_toBesselPotentialSpaceCLM]
  simpa [w', L, SchwartzMap.postcompCLM_apply] using hbound v

/-- The squared `L²` integral of a Schwartz function equals its squared `H^0` norm. -/
theorem integral_norm_sq_eq_norm_toBesselPotentialSpaceCLM_zero_sq
    (v : 𝓢(CoordinateSpace m, FormFiber m k)) :
    ∫ y, ‖v y‖ ^ 2 = ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 v‖ ^ 2 :=
  (SchwartzMap.norm_toBesselPotentialSpaceCLM_zero_sq v).symm

/-- The `L²` integral of `‖v‖²` is controlled by the squared `H¹` norm of `v`. -/
theorem integral_norm_sq_le_h1_sq (v : 𝓢(CoordinateSpace m, FormFiber m k)) :
    ∫ y, ‖v y‖ ^ 2 ≤ ‖SchwartzMap.toBesselPotentialSpaceCLM 1 2 v‖ ^ 2 := by
  rw [integral_norm_sq_eq_norm_toBesselPotentialSpaceCLM_zero_sq,
    ← BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM (by norm_num : (0 : ℝ) ≤ 1) v]
  exact pow_le_pow_left₀ (norm_nonneg _) (BesselPotentialSpace.norm_inclusion_apply_le _ _) 2

/-- The `L²` integral of each coordinate partial derivative `‖∂_{e_j} v‖²` is controlled by
`(2π)² ‖v‖_{H¹}²`. -/
theorem integral_norm_fderiv_single_sq_le_h1_sq (v : 𝓢(CoordinateSpace m, FormFiber m k))
    (j : Fin m) :
    ∫ y, ‖fderiv ℝ (v : CoordinateSpace m → FormFiber m k) y (EuclideanSpace.single j 1)‖ ^ 2 ≤
      (2 * π) ^ 2 * ‖SchwartzMap.toBesselPotentialSpaceCLM 1 2 v‖ ^ 2 := by
  let ej : CoordinateSpace m := EuclideanSpace.single j (1 : ℝ)
  have heq : (fun y ↦ ‖fderiv ℝ (v : CoordinateSpace m → FormFiber m k) y ej‖ ^ 2) =
      fun y ↦ ‖(∂_{ej} v) y‖ ^ 2 := by
    funext y
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hL2 : ∫ y, ‖(∂_{ej} v) y‖ ^ 2 = ∫ ξ, ‖𝓕 (∂_{ej} v) ξ‖ ^ 2 := by
    have h1 : ‖(∂_{ej} v).toLp 2‖ ^ 2 = ∫ y, ‖(∂_{ej} v) y‖ ^ 2 := by
      rw [SchwartzMap.norm_toLp' two_ne_zero ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat,
        ← Real.rpow_two, ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity)]
      norm_num
    have h2 : ‖(𝓕 (∂_{ej} v)).toLp 2‖ ^ 2 = ∫ ξ, ‖𝓕 (∂_{ej} v) ξ‖ ^ 2 := by
      rw [SchwartzMap.norm_toLp' two_ne_zero ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat,
        ← Real.rpow_two, ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity)]
      norm_num
    rw [← h1, ← h2, ← Lp.norm_fourier_eq, SchwartzMap.toLp_fourier_eq]
  let w : CoordinateSpace m → ℂ := fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) : ℝ) : ℂ)
  have hw : w.HasTemperateGrowth := by fun_prop
  have hH1 : ‖SchwartzMap.toBesselPotentialSpaceCLM 1 2 v‖ ^ 2 =
      ∫ ξ, (1 + ‖ξ‖ ^ 2) * ‖𝓕 v ξ‖ ^ 2 := by
    rw [← BesselPotentialSpace.norm_toLp_eq, SchwartzMap.toLp_toBesselPotentialSpaceCLM,
      SchwartzMap.fourierMultiplierCLM_apply, SchwartzMap.norm_fourierInv_toL2_eq,
      SchwartzMap.norm_toLp' two_ne_zero ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat,
      ← Real.rpow_two, ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity)]
    norm_num
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [SchwartzMap.smulLeftCLM_apply_apply hw, norm_smul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [heq, hL2, hH1, ← integral_const_mul]
  have hint1 : Integrable (fun ξ ↦ ‖𝓕 (∂_{ej} v) ξ‖ ^ 2) :=
    ((𝓕 (∂_{ej} v)).memLp 2 two_ne_zero).integrable_norm_pow two_ne_zero
  have hint2 : Integrable (fun ξ ↦ (2 * π) ^ 2 * ((1 + ‖ξ‖ ^ 2) * ‖𝓕 v ξ‖ ^ 2)) := by
    have hsm : Integrable (fun ξ ↦ ‖SchwartzMap.smulLeftCLM (FormFiber m k) w (𝓕 v) ξ‖ ^ 2) :=
      ((SchwartzMap.smulLeftCLM (FormFiber m k) w (𝓕 v)).memLp 2 two_ne_zero).integrable_norm_pow
        two_ne_zero
    have hsm_eq : (fun ξ ↦ ‖SchwartzMap.smulLeftCLM (FormFiber m k) w (𝓕 v) ξ‖ ^ 2) =
        fun ξ ↦ (1 + ‖ξ‖ ^ 2) * ‖𝓕 v ξ‖ ^ 2 := by
      funext ξ
      rw [SchwartzMap.smulLeftCLM_apply_apply hw, norm_smul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hsm_eq] at hsm
    exact hsm.const_mul _
  refine integral_mono hint1 hint2 fun ξ ↦ ?_
  rw [SchwartzMap.fourier_lineDerivOp_apply, norm_smul, mul_pow, norm_mul, norm_mul,
    Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs, mul_one, mul_pow, sq_abs]
  have hej_norm : ‖ej‖ = 1 := by simp [ej]
  have hcs : ⟪ξ, ej⟫_ℝ ^ 2 ≤ 1 + ‖ξ‖ ^ 2 := by
    have h1 : |⟪ξ, ej⟫_ℝ| ≤ ‖ξ‖ := by
      simpa [hej_norm] using abs_real_inner_le_norm ξ ej
    have h2 : ⟪ξ, ej⟫_ℝ ^ 2 ≤ ‖ξ‖ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    linarith
  have hnonneg : 0 ≤ (2 * π) ^ 2 * ‖𝓕 v ξ‖ ^ 2 := by positivity
  calc (2 * π) ^ 2 * ⟪ξ, ej⟫_ℝ ^ 2 * ‖𝓕 v ξ‖ ^ 2
      = ⟪ξ, ej⟫_ℝ ^ 2 * ((2 * π) ^ 2 * ‖𝓕 v ξ‖ ^ 2) := by ring
    _ ≤ (1 + ‖ξ‖ ^ 2) * ((2 * π) ^ 2 * ‖𝓕 v ξ‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hcs hnonneg
    _ = (2 * π) ^ 2 * ((1 + ‖ξ‖ ^ 2) * ‖𝓕 v ξ‖ ^ 2) := by ring

end FiberSobolev

/-! ### Section 3: Chart localization, reconstruction, and finite coordinate cover -/

section ChartLocalization

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {m k l : ℕ} {o : Manifold.Orientation I M (Fin m)}

/-- Uniform positive lower and upper bounds for the coordinate `L²` weight matrix `c.weightMat k`
on any compact sub-ball `closedBall c.center r` with `r < c.R`. -/
theorem exists_weightMat_bounds (c : HodgeChart I o) (hkl : k + l = m) {r : ℝ} (hr : r < c.R) :
    ∃ c_lo c_hi : ℝ, 0 < c_lo ∧ 0 < c_hi ∧
      ∀ y ∈ Metric.closedBall c.center r, ∀ v : FormIdx m k → ℝ,
        c_lo * (∑ s : FormIdx m k, v s ^ 2) ≤ ∑ s : FormIdx m k, v s * c.weightMat k y v s ∧
        ∑ s : FormIdx m k, v s * c.weightMat k y v s ≤ c_hi * (∑ s : FormIdx m k, v s ^ 2) := by
  by_cases hne : (Metric.closedBall c.center r).Nonempty ∧ Nonempty (FormIdx m k)
  · rcases hne with ⟨hK_ne, ⟨s₀⟩⟩
    let S : Set (EuclideanSpace ℝ (FormIdx m k)) := Metric.sphere 0 1
    have hS_ne : S.Nonempty := ⟨EuclideanSpace.single s₀ 1, by simp [S]⟩
    have hKS_comp : IsCompact (Metric.closedBall c.center r ×ˢ S) :=
      (isCompact_closedBall c.center r).prod (isCompact_sphere 0 1)
    have hKS_ne : (Metric.closedBall c.center r ×ˢ S).Nonempty := hK_ne.prod hS_ne
    let Q : CoordinateSpace m × EuclideanSpace ℝ (FormIdx m k) → ℝ :=
      fun p ↦ ∑ s : FormIdx m k, p.2 s * c.weightMat k p.1 (fun t ↦ p.2 t) s
    have hQ_cont : ContinuousOn Q (Metric.closedBall c.center r ×ˢ S) := by
      have hW_cont : ContinuousOn (c.weightMat k) (Metric.closedBall c.center r) :=
        (c.contDiffOn_weightMat hkl).continuousOn.mono (Metric.closedBall_subset_ball hr)
      have hterm : ∀ s : FormIdx m k, ContinuousOn
          (fun p : CoordinateSpace m × EuclideanSpace ℝ (FormIdx m k) ↦
            p.2 s * c.weightMat k p.1 (fun t ↦ p.2 t) s)
          (Metric.closedBall c.center r ×ˢ S) := fun s ↦ by
        have h1 : ContinuousOn (fun p : CoordinateSpace m × EuclideanSpace ℝ (FormIdx m k) ↦ p.2 s)
            (Metric.closedBall c.center r ×ˢ S) :=
          ((EuclideanSpace.proj s).continuous.comp continuous_snd).continuousOn
        have hW_p : ContinuousOn (fun p : CoordinateSpace m × EuclideanSpace ℝ (FormIdx m k) ↦
            c.weightMat k p.1) (Metric.closedBall c.center r ×ˢ S) :=
          hW_cont.comp continuousOn_fst fun p hp ↦ hp.1
        have hvec : ContinuousOn (fun p : CoordinateSpace m × EuclideanSpace ℝ (FormIdx m k) ↦
            (fun t : FormIdx m k ↦ p.2 t)) (Metric.closedBall c.center r ×ˢ S) :=
          ((WithLp.linearEquiv 2 ℝ (FormIdx m k → ℝ)).toContinuousLinearEquiv.continuous.comp
            continuous_snd).continuousOn
        have h2 : ContinuousOn (fun p : CoordinateSpace m × EuclideanSpace ℝ (FormIdx m k) ↦
            c.weightMat k p.1 (fun t ↦ p.2 t) s) (Metric.closedBall c.center r ×ˢ S) :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : FormIdx m k ↦ ℝ) s
            ).continuous.comp_continuousOn (hW_p.clm_apply hvec)
        exact h1.mul h2
      change ContinuousOn (fun p ↦ ∑ s ∈ (Finset.univ : Finset (FormIdx m k)),
        p.2 s * c.weightMat k p.1 (fun t ↦ p.2 t) s) (Metric.closedBall c.center r ×ˢ S)
      refine Finset.induction_on (Finset.univ : Finset (FormIdx m k)) ?_ ?_
      · simpa using (continuousOn_const (c := (0 : ℝ)))
      · intro s t hst ih
        simpa only [Finset.sum_insert hst] using (hterm s).fun_add ih
    obtain ⟨p_min, hp_min_mem, hp_min⟩ := hKS_comp.exists_isMinOn hKS_ne hQ_cont
    obtain ⟨p_max, hp_max_mem, hp_max⟩ := hKS_comp.exists_isMaxOn hKS_ne hQ_cont
    have hpos_on : ∀ p ∈ Metric.closedBall c.center r ×ˢ S, 0 < Q p := fun p hp ↦ by
      have hy2 : p.1 ∈ Metric.closedBall c.center c.R :=
        Metric.closedBall_subset_closedBall hr.le hp.1
      have hv_ne : (fun t : FormIdx m k ↦ p.2 t) ≠ 0 := by
        intro h0
        have hp0 : p.2 = 0 := by
          ext t
          exact congrFun h0 t
        have h1 : ‖p.2‖ = 1 := by simpa [S, Metric.mem_sphere] using hp.2
        rw [hp0, norm_zero] at h1
        norm_num at h1
      exact c.weightMat_pos k hy2 hv_ne
    refine ⟨Q p_min, Q p_max, hpos_on p_min hp_min_mem, hpos_on p_max hp_max_mem,
      fun y hy v ↦ ?_⟩
    let w : EuclideanSpace ℝ (FormIdx m k) := WithLp.toLp 2 v
    have hw_norm : ‖w‖ ^ 2 = ∑ s : FormIdx m k, v s ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp [w]
    by_cases hv : w = 0
    · have hv0 : v = 0 := by
        ext s
        simpa [w] using congrArg (fun z : EuclideanSpace ℝ (FormIdx m k) ↦ z s) hv
      simp [hv0]
    · have hwn_pos : 0 < ‖w‖ := norm_pos_iff.2 hv
      let u : EuclideanSpace ℝ (FormIdx m k) := ‖w‖⁻¹ • w
      have hu_mem : u ∈ S := by
        simp [S, u, norm_smul, inv_mul_cancel₀ hwn_pos.ne']
      have hscale : ∑ s : FormIdx m k, v s * c.weightMat k y v s = ‖w‖ ^ 2 * Q (y, u) := by
        have hv_eq : v = ‖w‖ • fun t ↦ u t := by
          ext t
          simp [u, w, mul_inv_cancel_left₀ hwn_pos.ne']
        conv_lhs => rw [hv_eq]
        simp only [Pi.smul_apply, map_smul, smul_eq_mul, Q, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ by ring
      rw [hscale, ← hw_norm, mul_comm (‖w‖ ^ 2)]
      exact ⟨mul_le_mul_of_nonneg_right (hp_min ⟨hy, hu_mem⟩) (sq_nonneg _),
        mul_le_mul_of_nonneg_right (hp_max ⟨hy, hu_mem⟩) (sq_nonneg _)⟩
  · refine ⟨1, 1, one_pos, one_pos, fun y hy v ↦ ?_⟩
    have hK_ne : (Metric.closedBall c.center r).Nonempty := ⟨y, hy⟩
    have hempty : IsEmpty (FormIdx m k) := by
      rw [not_and_or] at hne
      rcases hne with h | h
      · exact absurd hK_ne h
      · exact not_nonempty_iff.1 h
    simp

/-- Smooth compactly supported coordinate localization `y ↦ χ y • realToFiber (c.formInBall φ y)`
as a Schwartz function. -/
def coordSchwartz (c : HodgeChart I o) (χ : CoordinateSpace m → ℝ) (hχ : ContDiff ℝ ∞ χ)
    {r : ℝ} (hr : r < c.R) (hχs : tsupport χ ⊆ Metric.closedBall c.center r)
    (φ : SmoothForm I M ℝ k) : 𝓢(CoordinateSpace m, FormFiber m k) :=
  HasCompactSupport.toSchwartzMap
    (f := fun y ↦ χ y • realToFiber m k (c.formInBall φ.val y))
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c.center r) fun y hy ↦ by
      refine hχs (subset_tsupport _ fun h0 ↦ hy ?_)
      simp [h0])
    (by
      rw [contDiff_iff_contDiffAt]
      intro y
      by_cases hy : y ∈ Metric.ball c.center c.R
      · exact hχ.contDiffAt.fun_smul
          ((realToFiber m k).contDiff.contDiffAt.comp y
            ((c.contDiffOn_formInBall φ).contDiffAt (Metric.isOpen_ball.mem_nhds hy)))
      · have hnot : y ∉ Metric.closedBall c.center r := by
          simp only [Metric.mem_ball, Metric.mem_closedBall, not_lt, not_le] at hy ⊢
          linarith
        have hnot_supp : y ∉ tsupport χ := fun h ↦ hnot (hχs h)
        have hzero : (fun z ↦ χ z • realToFiber m k (c.formInBall φ.val z)) =ᶠ[𝓝 y]
            fun _ ↦ (0 : FormFiber m k) := by
          filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hnot_supp] with z hz
          simp [hz]
        exact (contDiffAt_const (c := (0 : FormFiber m k))).congr_of_eventuallyEq hzero)

omit [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
@[simp]
theorem coordSchwartz_apply (c : HodgeChart I o) (χ : CoordinateSpace m → ℝ) (hχ : ContDiff ℝ ∞ χ)
    {r : ℝ} (hr : r < c.R) (hχs : tsupport χ ⊆ Metric.closedBall c.center r)
    (φ : SmoothForm I M ℝ k) (y : CoordinateSpace m) :
    coordSchwartz c χ hχ hr hχs φ y = χ y • realToFiber m k (c.formInBall φ.val y) :=
  HasCompactSupport.toSchwartzMap_toFun _ _ y

/-- `coordSchwartz` as an `ℝ`-linear map from smooth forms into `H^{0}`. -/
def coordSchwartzH0 (c : HodgeChart I o) (χ : CoordinateSpace m → ℝ) (hχ : ContDiff ℝ ∞ χ)
    {r : ℝ} (hr : r < c.R) (hχs : tsupport χ ⊆ Metric.closedBall c.center r) :
    SmoothForm I M ℝ k →ₗ[ℝ] H^{0}(CoordinateSpace m, FormFiber m k) where
  toFun φ := SchwartzMap.toBesselPotentialSpaceCLM 0 2 (coordSchwartz c χ hχ hr hχs φ)
  map_add' φ₁ φ₂ := by
    rw [← map_add]
    congr 1
    ext y
    simp [smul_add]
  map_smul' a φ := by
    rw [RingHom.id_apply, ← ContinuousLinearMap.map_smul_of_tower]
    congr 1
    apply SchwartzMap.ext
    intro y
    simp only [coordSchwartz_apply, SetLike.val_smul, HodgeChart.formInBall_smul, map_smul,
      smul_apply, smul_comm a]

theorem exists_norm_coordSchwartzH0_le [CompactSpace M] [NeZero m]
    [MeasurableSpace E] [BorelSpace E]
    (c : HodgeChart I o) (hkl : k + l = m)
    (χ : CoordinateSpace m → ℝ) (hχ : ContDiff ℝ ∞ χ)
    {r : ℝ} (hr : r < c.R) (hχs : tsupport χ ⊆ Metric.closedBall c.center r) :
    ∃ C : ℝ, ∀ φ : SmoothForm I M ℝ k,
      ‖coordSchwartzH0 c χ hχ hr hχs φ‖ ≤ C * ‖toH o hkl φ‖ := by
  obtain ⟨c_lo, _, hc_lo_pos, _, hc_bounds⟩ := exists_weightMat_bounds c hkl hr
  obtain ⟨Mχ, hMχ⟩ := (isCompact_closedBall c.center r).exists_bound_of_continuousOn
    (hχ.continuous.continuousOn)
  let B : ℝ := max Mχ 0
  have hB_nonneg : 0 ≤ B := le_max_right _ _
  have hχ_le : ∀ y : CoordinateSpace m, |χ y| ≤ B := fun y ↦ by
    by_cases hy : y ∈ Metric.closedBall c.center r
    · exact (hMχ y hy).trans (le_max_left _ _)
    · have h0 : χ y = 0 := by
        by_contra hne
        exact hy (hχs (subset_tsupport _ hne))
      simp [h0, hB_nonneg]
  have hpb_smooth : ContMDiff I 𝓘(ℝ) ∞ (c.pullbackScalar χ) :=
    c.contMDiff_pullbackScalar hχ hr hχs
  have hpb_le : ∀ x : M, |c.pullbackScalar χ x| ≤ B := fun x ↦ by
    by_cases hx : x ∈ (extChartAt I c.x₀).source
    · rw [c.pullbackScalar_of_mem χ hx]
      exact hχ_le _
    · rw [c.pullbackScalar_of_notMem χ hx, abs_zero]
      exact hB_nonneg
  refine ⟨B / Real.sqrt c_lo, fun φ ↦ ?_⟩
  have hC_nonneg : 0 ≤ B / Real.sqrt c_lo := div_nonneg hB_nonneg (Real.sqrt_nonneg _)
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC_nonneg (norm_nonneg _)),
    mul_pow, div_pow, Real.sq_sqrt hc_lo_pos.le, norm_toH_sq]
  change ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2
    (coordSchwartz c χ hχ hr hχs φ)‖ ^ 2 ≤ _
  rw [← integral_norm_sq_eq_norm_toBesselPotentialSpaceCLM_zero_sq]
  let η : SmoothForm I M ℝ k := smulSmoothForm (c.pullbackScalar χ) hpb_smooth φ
  have hsupp : _root_.tsupport (α := E [⋀^Fin m]→L[ℝ] ℝ)
      (fun x ↦ alternatingFormInner (TangentSpace I x) k (η.val x) (η.val x) •
        riemannianVolumeForm o x) ⊆ c.toManifold '' Metric.closedBall c.center r := by
    refine (_root_.tsupport_smul_subset_left _ _).trans ?_
    refine (closure_mono fun x hx ↦ ?_).trans
      (c.tsupport_pullbackScalar_subset hr hχs)
    intro h0
    apply hx
    simp [η, smulSmoothForm_apply, h0]
  have hη_eq : hodgeInner o η η = ∫ y, ∑ s : FormIdx m k,
      (χ y • c.formInBall φ.val y) s * c.weightMat k y (χ y • c.formInBall φ.val y) s := by
    rw [hodgeInner, c.integralTopForm_inner_eq_integral hkl η η hr hsupp]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    by_cases hy : y ∈ Metric.closedBall c.center r
    · have hy2 : y ∈ Metric.closedBall c.center c.R :=
        Metric.closedBall_subset_closedBall hr.le hy
      have hform : c.formInBall η.val y = χ y • c.formInBall φ.val y := by
        change c.formInBall (fun x ↦ c.pullbackScalar χ x • φ.val x) y = _
        rw [c.formInBall_fun_smul, c.pullbackScalar_toManifold χ hy2]
      rw [hform]
    · have hχ0 : χ y = 0 := by
        by_contra hne
        exact hy (hχs (subset_tsupport _ hne))
      by_cases hy2 : y ∈ Metric.closedBall c.center c.R
      · have hη0 : c.formInBall η.val y = 0 := by
          change c.formInBall (fun x ↦ c.pullbackScalar χ x • φ.val x) y = 0
          rw [c.formInBall_fun_smul, c.pullbackScalar_toManifold χ hy2, hχ0, zero_smul]
        simp [hχ0, hη0]
      · rw [c.weightMat_of_notMem k hy2]
        simp [hχ0]
  have hlow : c_lo * ∫ y, ‖coordSchwartz c χ hχ hr hχs φ y‖ ^ 2 ≤
      hodgeInner o η η := by
    rw [hη_eq, ← integral_const_mul]
    have hint1 : Integrable (fun y ↦ c_lo *
        ‖coordSchwartz c χ hχ hr hχs φ y‖ ^ 2) :=
      (((coordSchwartz c χ hχ hr hχs φ).memLp 2 two_ne_zero).integrable_norm_pow
        two_ne_zero).const_mul _
    have hint2 : Integrable (fun y ↦ ∑ s : FormIdx m k,
        (χ y • c.formInBall φ.val y) s * c.weightMat k y (χ y • c.formInBall φ.val y) s) := by
      refine Continuous.integrable_of_hasCompactSupport ?_ ?_
      · rw [continuous_iff_continuousAt]
        intro y
        by_cases hy : y ∈ Metric.ball c.center c.R
        · have hsm : ContinuousAt (fun z ↦ χ z • c.formInBall φ.val z) y :=
            hχ.continuous.continuousAt.smul
              ((c.contDiffOn_formInBall φ).continuousOn.continuousAt
                (Metric.isOpen_ball.mem_nhds hy))
          have hterm : ∀ s : FormIdx m k, ContinuousAt (fun z ↦
              (χ z • c.formInBall φ.val z) s *
                c.weightMat k z (χ z • c.formInBall φ.val z) s) y := fun s ↦
            ContinuousAt.fun_mul (((continuous_apply s).continuousAt).comp hsm)
              (((continuous_apply s).continuousAt).comp
                (((c.contDiffOn_weightMat hkl).continuousOn.continuousAt
                  (Metric.isOpen_ball.mem_nhds hy)).clm_apply hsm))
          change ContinuousAt (fun z ↦ ∑ s ∈ (Finset.univ : Finset (FormIdx m k)),
            (χ z • c.formInBall φ.val z) s * c.weightMat k z (χ z • c.formInBall φ.val z) s) y
          refine Finset.induction_on (Finset.univ : Finset (FormIdx m k)) ?_ ?_
          · simpa using (continuousAt_const (y := (0 : ℝ)))
          · intro s t hst ih
            simpa only [Finset.sum_insert hst] using (hterm s).fun_add ih
        · have hnot : y ∉ tsupport χ := fun h ↦ hy (Metric.closedBall_subset_ball hr (hχs h))
          refine (continuousAt_const (y := (0 : ℝ))).congr ?_
          filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hnot] with z hz
          simp [hz]
      · refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c.center r)
          fun y hy ↦ hχs (subset_tsupport _ fun h0 ↦ hy ?_)
        simp [h0]
    refine integral_mono hint1 hint2 fun y ↦ ?_
    by_cases hy : y ∈ Metric.closedBall c.center r
    · rw [coordSchwartz_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_realToFiber_sq]
      have hb := (hc_bounds y hy (χ y • c.formInBall φ.val y)).1
      simpa only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, mul_assoc] using hb
    · have h0 : χ y = 0 := by
        by_contra hne
        exact hy (hχs (subset_tsupport _ hne))
      simp [coordSchwartz_apply, h0]
  have hup : hodgeInner o η η ≤ B ^ 2 * hodgeInner o φ φ :=
    hodgeInner_smulSmoothForm_le o hkl hpb_smooth hpb_le φ
  rw [div_mul_eq_mul_div, le_div_iff₀ hc_lo_pos]
  linarith

/-- Continuous chart localization `localizeH : HodgeL2 o hkl →L[ℝ] H^{0}(CoordinateSpace m,
FormFiber m k)` sending `toH φ` to `χ • realToFiber (c.formInBall φ)`. -/
def localizeH [CompactSpace M] [NeZero m]
    (c : HodgeChart I o) (hkl : k + l = m)
    (χ : CoordinateSpace m → ℝ) (hχ : ContDiff ℝ ∞ χ)
    {r : ℝ} (hr : r < c.R) (hχs : tsupport χ ⊆ Metric.closedBall c.center r) :
    HodgeL2 o hkl →L[ℝ] H^{0}(CoordinateSpace m, FormFiber m k) :=
  (coordSchwartzH0 c χ hχ hr hχs).extendOfNorm (toH o hkl)

@[simp]
theorem localizeH_toH [CompactSpace M] [NeZero m] [MeasurableSpace E] [BorelSpace E]
    (c : HodgeChart I o) (hkl : k + l = m)
    (χ : CoordinateSpace m → ℝ) (hχ : ContDiff ℝ ∞ χ)
    {r : ℝ} (hr : r < c.R) (hχs : tsupport χ ⊆ Metric.closedBall c.center r)
    (φ : SmoothForm I M ℝ k) :
    localizeH c hkl χ hχ hr hχs (toH o hkl φ) =
      SchwartzMap.toBesselPotentialSpaceCLM 0 2
        (coordSchwartz c χ hχ hr hχs φ) :=
  LinearMap.extendOfNorm_eq (denseRange_toH o hkl)
    (exists_norm_coordSchwartzH0_le c hkl χ hχ hr hχs) φ

/-- Smooth radial bump function equal to `1` on `closedBall c.center r` and supported inside
`ball c.center c.R`, for any `r < c.R`. -/
def bumpForRadius (c : HodgeChart I o) {r : ℝ} (hr : r < c.R) :
    ContDiffBump c.center where
  rIn := max r (c.R / 2)
  rOut := (max r (c.R / 2) + c.R) / 2
  rIn_pos := lt_of_lt_of_le (half_pos c.hR_pos) (le_max_right _ _)
  rIn_lt_rOut := by
    have hmax : max r (c.R / 2) < c.R := max_lt hr (half_lt_self c.hR_pos)
    linarith

omit [IsManifold I ∞ M] [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The inner radius of `bumpForRadius c hr` dominates `r`. -/
private theorem le_bumpForRadius_rIn (c : HodgeChart I o) {r : ℝ} (hr : r < c.R) :
    r ≤ (bumpForRadius c hr).rIn :=
  le_max_left _ _

omit [IsManifold I ∞ M] [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The outer radius of `bumpForRadius c hr` lies strictly below `c.R`. -/
theorem bumpForRadius_rOut_lt (c : HodgeChart I o) {r : ℝ} (hr : r < c.R) :
    (bumpForRadius c hr).rOut < c.R := by
  dsimp [bumpForRadius]
  have hmax : max r (c.R / 2) < c.R := max_lt hr (half_lt_self c.hR_pos)
  linarith

/-- Smooth reconstruction `𝓢(CoordinateSpace m, FormFiber m k) →ₗ[ℝ] HodgeL2 o hkl` sending `u` to
`toH (c.coordToForm (bumpForRadius c hr) _ (χ • fiberRe ∘ u))`. -/
def reconstructSchwartz [CompactSpace M] [NeZero m]
    (c : HodgeChart I o) (hkl : k + l = m)
    (χ : CoordinateSpace m → ℝ) (hχ : ContDiff ℝ ∞ χ)
    {r : ℝ} (hr : r < c.R) :
    𝓢(CoordinateSpace m, FormFiber m k) →ₗ[ℝ] HodgeL2 o hkl where
  toFun u := toH o hkl (c.coordToForm (bumpForRadius c hr) (bumpForRadius_rOut_lt c hr)
    (fun y ↦ χ y • fiberRe m k (u y))
    (hχ.fun_smul ((fiberRe m k).contDiff.comp u.smooth')))
  map_add' u₁ u₂ := by
    rw [← map_add]
    congr 1
    refine (c.coordToForm_congr (bumpForRadius c hr) (bumpForRadius_rOut_lt c hr) _
      ((hχ.fun_smul ((fiberRe m k).contDiff.comp u₁.smooth')).add
        (hχ.fun_smul ((fiberRe m k).contDiff.comp u₂.smooth'))) fun y ↦ ?_).trans
      (c.coordToForm_add (bumpForRadius c hr) (bumpForRadius_rOut_lt c hr) _ _ _ _)
    simp only [add_apply, map_add, smul_add]
    rfl
  map_smul' a u := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    refine (c.coordToForm_congr (bumpForRadius c hr) (bumpForRadius_rOut_lt c hr) _
      (contDiff_const.fun_smul (hχ.fun_smul ((fiberRe m k).contDiff.comp u.smooth')))
      fun y ↦ ?_).trans (c.coordToForm_smul (bumpForRadius c hr) (bumpForRadius_rOut_lt c hr) a _ _)
    change χ y • fiberRe m k (a • u y) = a • (χ y • fiberRe m k (u y))
    rw [map_smul, smul_comm a]

theorem exists_norm_reconstructSchwartz_le [CompactSpace M] [NeZero m]
    [MeasurableSpace E] [BorelSpace E]
    (c : HodgeChart I o) (hkl : k + l = m)
    (χ : CoordinateSpace m → ℝ) (hχ : ContDiff ℝ ∞ χ)
    {r : ℝ} (hr : r < c.R) (hχs : tsupport χ ⊆ Metric.closedBall c.center r) :
    ∃ C : ℝ, ∀ u : 𝓢(CoordinateSpace m, FormFiber m k),
      ‖reconstructSchwartz c hkl χ hχ hr u‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 u‖ := by
  obtain ⟨_, c_hi, _, hc_hi_pos, hc_bounds⟩ := exists_weightMat_bounds c hkl hr
  obtain ⟨Mχ, hMχ⟩ := (isCompact_closedBall c.center r).exists_bound_of_continuousOn
    (hχ.continuous.continuousOn)
  let B : ℝ := max Mχ 0
  have hB_nonneg : 0 ≤ B := le_max_right _ _
  have hχ_le : ∀ y : CoordinateSpace m, |χ y| ≤ B := fun y ↦ by
    by_cases hy : y ∈ Metric.closedBall c.center r
    · exact (hMχ y hy).trans (le_max_left _ _)
    · have h0 : χ y = 0 := by
        by_contra hne
        exact hy (hχs (subset_tsupport _ hne))
      simp [h0, hB_nonneg]
  refine ⟨Real.sqrt c_hi * B, fun u ↦ ?_⟩
  have hC_nonneg : 0 ≤ Real.sqrt c_hi * B := mul_nonneg (Real.sqrt_nonneg _) hB_nonneg
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC_nonneg (norm_nonneg _)),
    mul_pow, mul_pow, Real.sq_sqrt hc_hi_pos.le,
    ← integral_norm_sq_eq_norm_toBesselPotentialSpaceCLM_zero_sq]
  let b := bumpForRadius c hr
  have hb : b.rOut < c.R := bumpForRadius_rOut_lt c hr
  let v : CoordinateSpace m → FormIdx m k → ℝ := fun y ↦ χ y • fiberRe m k (u y)
  have hv_sm : ContDiff ℝ ∞ v := hχ.fun_smul ((fiberRe m k).contDiff.comp u.smooth')
  have hv_supp : tsupport v ⊆ Metric.closedBall c.center r :=
    (tsupport_smul_subset_left χ _).trans hχs
  let α : SmoothForm I M ℝ k := c.coordToForm b hb v hv_sm
  change ‖toH o hkl α‖ ^ 2 ≤ _
  rw [norm_toH_sq, hodgeInner]
  have hsupp : _root_.tsupport (α := E [⋀^Fin m]→L[ℝ] ℝ)
      (fun x ↦ alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x) •
        riemannianVolumeForm o x) ⊆ c.toManifold '' Metric.closedBall c.center r := by
    refine (_root_.tsupport_smul_subset_left _ _).trans ?_
    refine (closure_mono fun x hx ↦ ?_).trans
      (c.tsupport_coordToForm_subset b hb v hv_sm hr hv_supp)
    intro h0
    apply hx
    change alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x) = 0
    rw [show α.val x = 0 from h0]
    exact LinearMap.map_zero _
  rw [c.integralTopForm_inner_eq_integral hkl α α hr hsupp,
    ← integral_const_mul]
  have hint1 : Integrable (fun y ↦ ∑ s : FormIdx m k,
      c.formInBall α.val y s * c.weightMat k y (c.formInBall α.val y) s) := by
    have hEq : (fun y ↦ ∑ s : FormIdx m k,
        c.formInBall α.val y s * c.weightMat k y (c.formInBall α.val y) s) =
        fun y ↦ ∑ s : FormIdx m k, v y s * c.weightMat k y (v y) s := by
      funext y
      by_cases hy : y ∈ Metric.closedBall c.center b.rIn
      · rw [c.formInBall_coordToForm b hb v hv_sm hy]
      · have hv0 : v y = 0 := by
          by_contra hne
          have := hv_supp (subset_tsupport _ hne)
          exact hy (Metric.closedBall_subset_closedBall (le_bumpForRadius_rIn c hr) this)
        by_cases hy2 : y ∈ Metric.closedBall c.center c.R
        · rw [c.formInBall_coordToForm_eq_bump_smul b hb v hv_sm hy2, hv0, smul_zero]
        · rw [c.weightMat_of_notMem k hy2]
          simp
    rw [hEq]
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · rw [continuous_iff_continuousAt]
      intro y
      by_cases hy : y ∈ Metric.ball c.center c.R
      · have hterm : ∀ s : FormIdx m k, ContinuousAt (fun z ↦
            v z s * c.weightMat k z (v z) s) y := fun s ↦
          ContinuousAt.fun_mul
            (((continuous_apply s).continuousAt).comp hv_sm.continuous.continuousAt)
            (((continuous_apply s).continuousAt).comp
              (((c.contDiffOn_weightMat hkl).continuousOn.continuousAt
                (Metric.isOpen_ball.mem_nhds hy)).clm_apply hv_sm.continuous.continuousAt))
        change ContinuousAt (fun z ↦ ∑ s ∈ (Finset.univ : Finset (FormIdx m k)),
          v z s * c.weightMat k z (v z) s) y
        refine Finset.induction_on (Finset.univ : Finset (FormIdx m k)) ?_ ?_
        · simpa using (continuousAt_const (y := (0 : ℝ)))
        · intro s t hst ih
          simpa only [Finset.sum_insert hst] using (hterm s).fun_add ih
      · have hnot : y ∉ tsupport v := fun h ↦ hy (Metric.closedBall_subset_ball hr (hv_supp h))
        refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hnot] with z hz
        simp [hz]
    · refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c.center r)
        fun y hy ↦ hv_supp (subset_tsupport _ fun h0 ↦ hy ?_)
      simp [h0]
  have hint2 : Integrable (fun y ↦ c_hi * B ^ 2 * ‖u y‖ ^ 2) :=
    ((u.memLp 2 two_ne_zero).integrable_norm_pow two_ne_zero).const_mul _
  refine integral_mono hint1 hint2 fun y ↦ ?_
  by_cases hy : y ∈ Metric.closedBall c.center r
  · have hy3 : y ∈ Metric.closedBall c.center b.rIn :=
      Metric.closedBall_subset_closedBall (le_bumpForRadius_rIn c hr) hy
    rw [c.formInBall_coordToForm b hb v hv_sm hy3]
    calc ∑ s : FormIdx m k, v y s * c.weightMat k y (v y) s
        ≤ c_hi * ∑ s : FormIdx m k, v y s ^ 2 := (hc_bounds y hy (v y)).2
      _ = c_hi * (χ y ^ 2 * ∑ s : FormIdx m k, fiberRe m k (u y) s ^ 2) := by
          simp only [v, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
      _ ≤ c_hi * (B ^ 2 * ‖u y‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ (sum_sq_fiberRe_le_norm_sq (u y))
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg B)) hc_hi_pos.le
          rw [← sq_abs (χ y)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hχ_le y) 2
      _ = c_hi * B ^ 2 * ‖u y‖ ^ 2 := by ring
  · have hv0 : v y = 0 := by
      by_contra hne
      exact hy (hv_supp (subset_tsupport _ hne))
    have h0 : ∑ s : FormIdx m k,
        c.formInBall α.val y s * c.weightMat k y (c.formInBall α.val y) s = 0 := by
      by_cases hy2 : y ∈ Metric.closedBall c.center c.R
      · rw [c.formInBall_coordToForm_eq_bump_smul b hb v hv_sm hy2, hv0, smul_zero]
        simp
      · rw [c.weightMat_of_notMem k hy2]
        simp
    rw [h0]
    positivity

/-- Continuous chart reconstruction `reconstructH : H^{0}(CoordinateSpace m, FormFiber m k) →L[ℝ]
HodgeL2 o hkl`. -/
def reconstructH [CompactSpace M] [NeZero m]
    (c : HodgeChart I o) (hkl : k + l = m)
    (χ : CoordinateSpace m → ℝ) (hχ : ContDiff ℝ ∞ χ)
    {r : ℝ} (hr : r < c.R) (_hχs : tsupport χ ⊆ Metric.closedBall c.center r) :
    H^{0}(CoordinateSpace m, FormFiber m k) →L[ℝ] HodgeL2 o hkl :=
  (reconstructSchwartz c hkl χ hχ hr).extendOfNorm
    ((SchwartzMap.toBesselPotentialSpaceCLM (E := CoordinateSpace m) (F := FormFiber m k) 0 2
      ).toLinearMap.restrictScalars ℝ)

@[simp]
theorem reconstructH_toBesselPotentialSpaceCLM [CompactSpace M] [NeZero m]
    [MeasurableSpace E] [BorelSpace E]
    (c : HodgeChart I o) (hkl : k + l = m)
    (χ : CoordinateSpace m → ℝ) (hχ : ContDiff ℝ ∞ χ)
    {r : ℝ} (hr : r < c.R) (hχs : tsupport χ ⊆ Metric.closedBall c.center r)
    (u : 𝓢(CoordinateSpace m, FormFiber m k)) :
    reconstructH c hkl χ hχ hr hχs (SchwartzMap.toBesselPotentialSpaceCLM 0 2 u) =
      toH o hkl (c.coordToForm (bumpForRadius c hr) (bumpForRadius_rOut_lt c hr)
        (fun y ↦ χ y • fiberRe m k (u y))
        (hχ.fun_smul ((fiberRe m k).contDiff.comp u.smooth'))) :=
  LinearMap.extendOfNorm_eq (f := reconstructSchwartz c hkl χ hχ hr)
    (e := (SchwartzMap.toBesselPotentialSpaceCLM (E := CoordinateSpace m) (F := FormFiber m k) 0 2
      ).toLinearMap.restrictScalars ℝ)
    (SchwartzMap.denseRange_toBesselPotentialSpaceCLM (p := 2) 0 ENNReal.ofNat_ne_top)
    (exists_norm_reconstructSchwartz_le c hkl χ hχ hr hχs) u

/-- Reconstructing after localizing with `ψ = 1` on `closedBall c.center r` multiplies a smooth
form by `c.pullbackScalar χ`. -/
theorem reconstructH_localizeH_toH [CompactSpace M] [NeZero m] [MeasurableSpace E] [BorelSpace E]
    (c : HodgeChart I o) (hkl : k + l = m)
    (χ ψ : CoordinateSpace m → ℝ) (hχ : ContDiff ℝ ∞ χ) (hψ : ContDiff ℝ ∞ ψ)
    {r r' : ℝ} (hr : r < c.R) (hr' : r' < c.R)
    (hχs : tsupport χ ⊆ Metric.closedBall c.center r)
    (hψs : tsupport ψ ⊆ Metric.closedBall c.center r')
    (hψ1 : ∀ y ∈ Metric.closedBall c.center r, ψ y = 1)
    (φ : SmoothForm I M ℝ k) :
    reconstructH c hkl χ hχ hr hχs (localizeH c hkl ψ hψ hr' hψs (toH o hkl φ)) =
      toH o hkl (smulSmoothForm (c.pullbackScalar χ)
        (c.contMDiff_pullbackScalar hχ hr hχs) φ) := by
  rw [localizeH_toH, reconstructH_toBesselPotentialSpaceCLM]
  congr 1
  apply Subtype.ext
  funext x
  let b := bumpForRadius c hr
  have hb : b.rOut < c.R := bumpForRadius_rOut_lt c hr
  let v : CoordinateSpace m → FormIdx m k → ℝ :=
    fun y ↦ χ y • fiberRe m k (coordSchwartz c ψ hψ hr' hψs φ y)
  have hv_sm : ContDiff ℝ ∞ v :=
    hχ.fun_smul ((fiberRe m k).contDiff.comp
      (coordSchwartz c ψ hψ hr' hψs φ).smooth')
  have hv_eq : ∀ y, v y = χ y • c.formInBall φ.val y := fun y ↦ by
    by_cases hy : y ∈ Metric.closedBall c.center r
    · simp [v, hψ1 y hy]
    · have h0 : χ y = 0 := by
        by_contra hne
        exact hy (hχs (subset_tsupport _ hne))
      simp [v, h0]
  have hv_supp : tsupport v ⊆ Metric.closedBall c.center r :=
    (tsupport_smul_subset_left χ _).trans hχs
  by_cases hx : x ∈ c.toManifold '' Metric.closedBall c.center r
  · obtain ⟨y, hy, rfl⟩ := hx
    have hy3 : y ∈ Metric.closedBall c.center b.rIn :=
      Metric.closedBall_subset_closedBall (le_bumpForRadius_rIn c hr) hy
    have hy2 : y ∈ Metric.closedBall c.center c.R :=
      Metric.closedBall_subset_closedBall hr.le hy
    have hsrc : c.toManifold y ∈ (extChartAt I c.x₀).source := c.toManifold_mem_source hy2
    have hchart : c.formInBall (c.coordToForm b hb v hv_sm).val y =
        c.formInBall (smulSmoothForm (c.pullbackScalar χ)
          (c.contMDiff_pullbackScalar hχ hr hχs) φ).val y := by
      rw [c.formInBall_coordToForm b hb v hv_sm hy3, hv_eq y]
      change _ = c.formInBall (fun z ↦ c.pullbackScalar χ z • φ.val z) y
      rw [c.formInBall_fun_smul, c.pullbackScalar_toManifold χ hy2]
    have hin : RoughForm.inChartAt (I := I) (c.coordToForm b hb v hv_sm).val c.x₀ (c.toModel y) =
        RoughForm.inChartAt (I := I) (smulSmoothForm (c.pullbackScalar χ)
          (c.contMDiff_pullbackScalar hχ hr hχs) φ).val c.x₀ (c.toModel y) :=
      (formCoordEquiv c.bE k).injective (by simpa [HodgeChart.formInBall_apply] using hchart)
    have hrt : extChartAt I c.x₀ (c.toManifold y) = c.toModel y := by
      rw [c.toManifold_apply]
      exact (extChartAt I c.x₀).right_inv (c.toModel_mem_target hy2)
    rw [← hrt] at hin
    exact (RoughForm.inChartAt_chart_eq_iff hsrc).1 hin
  · have h1 : (c.coordToForm b hb v hv_sm).val x = 0 := by
      by_contra hne
      exact hx (c.tsupport_coordToForm_subset b hb v hv_sm hr hv_supp
        (_root_.subset_tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) _ hne))
    have h2 : c.pullbackScalar χ x = 0 := by
      by_contra hne
      exact hx (c.tsupport_pullbackScalar_subset hr hχs
        (subset_tsupport _ hne))
    rw [h1, smulSmoothForm_apply, h2, zero_smul]

omit [IsManifold I ∞ M] [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The coordinate ball image `c.toManifold '' Metric.ball c.center r` is open in `M` for
`r < c.R`. -/
theorem isOpen_toManifold_ball (c : HodgeChart I o) {r : ℝ} (hr : r < c.R) :
    IsOpen (c.toManifold '' Metric.ball c.center r) := by
  have heq : c.toManifold '' Metric.ball c.center r =
      (extChartAt I c.x₀).source ∩
        (extChartAt I c.x₀) ⁻¹' ((eCoord c.bE).symm '' Metric.ball c.center r) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy2 : y ∈ Metric.closedBall c.center c.R :=
        Metric.closedBall_subset_closedBall hr.le (Metric.ball_subset_closedBall hy)
      refine ⟨c.toManifold_mem_source hy2, ?_⟩
      change extChartAt I c.x₀ (c.toManifold y) ∈ (eCoord c.bE).symm '' Metric.ball c.center r
      rw [c.toManifold_apply, (extChartAt I c.x₀).right_inv (c.toModel_mem_target hy2),
        c.toModel_apply]
      exact ⟨y, hy, rfl⟩
    · rintro ⟨hx_src, y, hy, hyx⟩
      refine ⟨y, hy, ?_⟩
      rw [c.toManifold_apply, c.toModel_apply, hyx,
        (extChartAt I c.x₀).left_inv hx_src]
  rw [heq]
  exact (continuousOn_extChartAt c.x₀).isOpen_inter_preimage (isOpen_extChartAt_source c.x₀)
    ((eCoord c.bE).symm.toHomeomorph.isOpenMap _ Metric.isOpen_ball)

end ChartLocalization

/-- A finite oriented coordinate cover of `M` equipped with a subordinate smooth partition of unity
expressed directly in chart coordinates. -/
structure HodgeCover {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {m : ℕ} (o : Manifold.Orientation I M (Fin m)) where
  /-- Number of charts in the finite cover. -/
  N : ℕ
  /-- The oriented coordinate charts covering `M`. -/
  chart : Fin N → HodgeChart I o
  /-- Subordinate smooth partition-of-unity weights expressed in each chart's coordinates. -/
  weight : Fin N → CoordinateSpace m → ℝ
  hweight_smooth : ∀ i, ContDiff ℝ ∞ (weight i)
  hweight_supp : ∀ i, tsupport (weight i) ⊆ Metric.closedBall (chart i).center ((chart i).R / 8)
  hsum_one : ∀ x : M, ∑ i : Fin N, (chart i).pullbackScalar (weight i) x = 1

section HodgeCoverSection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {m k l : ℕ} {o : Manifold.Orientation I M (Fin m)}

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Every compact Hausdorff boundaryless oriented smooth manifold admits a finite `HodgeCover`. -/
theorem exists_hodgeCover [BoundarylessManifold I M] [CompactSpace M]
    (o : Manifold.Orientation I M (Fin m)) : Nonempty (HodgeCover I o) := by
  classical
  have hchart : ∀ x : M, ∃ c : HodgeChart I o, c.x₀ = x := HodgeChart.exists_hodgeChart o
  choose cx hcx using hchart
  let U : M → Set M := fun x ↦ (cx x).toManifold '' Metric.ball (cx x).center ((cx x).R / 8)
  have hU_open : ∀ x, IsOpen (U x) := fun x ↦
    isOpen_toManifold_ball (cx x) (by linarith [(cx x).hR_pos])
  have hU_cover : (Set.univ : Set M) ⊆ ⋃ x : M, U x := fun x _ ↦ by
    refine mem_iUnion.2 ⟨x, (cx x).center, Metric.mem_ball_self (by linarith [(cx x).hR_pos]), ?_⟩
    rw [(cx x).toManifold_center, hcx x]
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU_open hU_cover
  let e : Fin t.card ≃ {x // x ∈ t} := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
  let ch : Fin t.card → HodgeChart I o := fun i ↦ cx (e i).val
  let V : Fin t.card → Set M := fun i ↦
    (ch i).toManifold '' Metric.ball (ch i).center ((ch i).R / 8)
  have hV_open : ∀ i, IsOpen (V i) := fun i ↦ hU_open (e i).val
  have hV_cover : (Set.univ : Set M) ⊆ ⋃ i : Fin t.card, V i := fun x hx ↦ by
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht hx)
    exact mem_iUnion.2 ⟨e.symm ⟨y, hy⟩, by simpa [V, ch, U] using hxy⟩
  obtain ⟨ρ, hρ⟩ :=
    SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ V hV_open hV_cover
  let w : Fin t.card → CoordinateSpace m → ℝ := fun i y ↦
    if y ∈ Metric.ball (ch i).center ((ch i).R / 4) then ρ i ((ch i).toManifold y) else 0
  have hw_supp : ∀ i, tsupport (w i) ⊆ Metric.closedBall (ch i).center ((ch i).R / 8) := fun i ↦ by
    refine closure_minimal (fun y hy ↦ ?_) Metric.isClosed_closedBall
    have hy4 : y ∈ Metric.ball (ch i).center ((ch i).R / 4) := by
      by_contra hnot
      exact hy (by simp only [w, hnot, ↓reduceIte])
    have hρne : ρ i ((ch i).toManifold y) ≠ 0 := by
      simpa only [Function.mem_support, w, hy4, ↓reduceIte] using hy
    have hmemV : (ch i).toManifold y ∈ V i := hρ i (subset_tsupport _ hρne)
    obtain ⟨y', hy', heq⟩ := hmemV
    have hy2 : y ∈ Metric.closedBall (ch i).center (ch i).R :=
      Metric.closedBall_subset_closedBall (by linarith [(ch i).hR_pos])
        (Metric.ball_subset_closedBall hy4)
    have hy'2 : y' ∈ Metric.closedBall (ch i).center (ch i).R :=
      Metric.closedBall_subset_closedBall (by linarith [(ch i).hR_pos])
        (Metric.ball_subset_closedBall hy')
    have : y' = y := (ch i).toManifold_injOn hy'2 hy2 heq
    exact Metric.ball_subset_closedBall (this ▸ hy')
  have hw_sm : ∀ i, ContDiff ℝ ∞ (w i) := fun i ↦ by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ Metric.ball (ch i).center ((ch i).R / 4)
    · have hy2 : y ∈ Metric.closedBall (ch i).center (ch i).R :=
        Metric.closedBall_subset_closedBall (by linarith [(ch i).hR_pos])
          (Metric.ball_subset_closedBall hy)
      have hsymm : ContMDiffAt 𝓘(ℝ, E) I ∞ (extChartAt I (ch i).x₀).symm ((ch i).toModel y) :=
        (contMDiffOn_extChartAt_symm (ch i).x₀).contMDiffAt
          (mem_interior_iff_mem_nhds.1 ((ch i).toModel_mem_interior_target hy2))
      have hcoord : ContMDiffAt 𝓘(ℝ, CoordinateSpace m) 𝓘(ℝ, E) ∞ (ch i).toModel y := by
        have hEq : (ch i).toModel = (eCoord (ch i).bE).symm := funext (ch i).toModel_apply
        rw [hEq]
        exact (eCoord (ch i).bE).symm.contDiff.contMDiff.contMDiffAt
      have hcomp : ContMDiffAt 𝓘(ℝ, CoordinateSpace m) 𝓘(ℝ) ∞
          (fun z ↦ ρ i ((ch i).toManifold z)) y := by
        simp_rw [(ch i).toManifold_apply]
        exact ((ρ i).contMDiff.contMDiffAt).comp y (hsymm.comp y hcoord)
      have hdiff : ContDiffAt ℝ ∞ (fun z ↦ ρ i ((ch i).toManifold z)) y :=
        contMDiffAt_iff_contDiffAt.1 hcomp
      refine hdiff.congr_of_eventuallyEq ?_
      filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
      simp only [w, hz, ↓reduceIte]
    · have hnot : y ∉ tsupport (w i) := fun h ↦
        hy (Metric.closedBall_subset_ball (by linarith [(ch i).hR_pos]) (hw_supp i h))
      exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 hnot)
  have hpb_eq : ∀ i x, (ch i).pullbackScalar (w i) x = ρ i x := fun i x ↦ by
    by_cases hx : x ∈ (extChartAt I (ch i).x₀).source
    · rw [(ch i).pullbackScalar_of_mem _ hx]
      by_cases hy : (ch i).toCoord x ∈ Metric.ball (ch i).center ((ch i).R / 4)
      · simp only [w, hy, ↓reduceIte, (ch i).toManifold_toCoord hx]
      · simp only [w, hy, ↓reduceIte]
        symm
        by_contra hne
        obtain ⟨y, hy8, hyx⟩ := hρ i (subset_tsupport _ hne)
        have hy2 : y ∈ Metric.closedBall (ch i).center (ch i).R :=
          Metric.closedBall_subset_closedBall (by linarith [(ch i).hR_pos])
            (Metric.ball_subset_closedBall hy8)
        have hcy : (ch i).toCoord x = y := by
          rw [← hyx, (ch i).toCoord_toManifold hy2]
        exact hy (hcy ▸ Metric.ball_subset_ball (by linarith [(ch i).hR_pos]) hy8)
    · rw [(ch i).pullbackScalar_of_notMem _ hx]
      symm
      by_contra hne
      obtain ⟨y, hy8, hyx⟩ := hρ i (subset_tsupport _ hne)
      have hy2 : y ∈ Metric.closedBall (ch i).center (ch i).R :=
        Metric.closedBall_subset_closedBall (by linarith [(ch i).hR_pos])
          (Metric.ball_subset_closedBall hy8)
      exact hx (hyx ▸ (ch i).toManifold_mem_source hy2)
  exact ⟨{
    N := t.card
    chart := ch
    weight := w
    hweight_smooth := hw_sm
    hweight_supp := hw_supp
    hsum_one := fun x ↦ by
      simp_rw [hpb_eq]
      rw [← finsum_eq_sum_of_fintype]
      exact ρ.sum_eq_one (mem_univ x) }⟩

/-- Partition-of-unity reconstruction identity in `HodgeL2`:
`∑ i, reconstructH (cov.chart i) (cov.weight i) (localizeH (cov.chart i) (ψ i) u) = u`
whenever each `ψ i = 1` on `closedBall (cov.chart i).center ((cov.chart i).R / 8)`. -/
theorem sum_reconstructH_localizeH [CompactSpace M] [NeZero m] [MeasurableSpace E] [BorelSpace E]
    (cov : HodgeCover I o) (hkl : k + l = m)
    (ψ : Fin cov.N → CoordinateSpace m → ℝ) (hψ : ∀ i, ContDiff ℝ ∞ (ψ i))
    (r' : Fin cov.N → ℝ) (hr' : ∀ i, r' i < (cov.chart i).R)
    (hψs : ∀ i, tsupport (ψ i) ⊆ Metric.closedBall (cov.chart i).center (r' i))
    (hψ1 : ∀ i, ∀ y ∈ Metric.closedBall (cov.chart i).center ((cov.chart i).R / 8), ψ i y = 1)
    (u : HodgeL2 o hkl) :
    ∑ i : Fin cov.N,
      reconstructH (cov.chart i) hkl (cov.weight i) (cov.hweight_smooth i)
        (by linarith [(cov.chart i).hR_pos]) (cov.hweight_supp i)
        (localizeH (cov.chart i) hkl (ψ i) (hψ i) (hr' i) (hψs i) u) = u := by
  refine (denseRange_toH o hkl).induction_on u
    (isClosed_eq (by fun_prop) continuous_id) fun φ ↦ ?_
  rw [Finset.sum_congr rfl fun i _ ↦
    reconstructH_localizeH_toH (cov.chart i) hkl (cov.weight i) (ψ i) (cov.hweight_smooth i)
      (hψ i) (by linarith [(cov.chart i).hR_pos]) (hr' i) (cov.hweight_supp i) (hψs i) (hψ1 i) φ]
  rw [← map_sum]
  congr 1
  apply Subtype.ext
  funext x
  have hcoe_sum : ∀ (s : Finset (Fin cov.N)) (f : Fin cov.N → SmoothForm I M ℝ k),
      (↑(∑ i ∈ s, f i) : RoughForm I M ℝ k) x = ∑ i ∈ s, (f i).val x := fun s f ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      change (f a).val x + (↑(∑ i ∈ s, f i) : RoughForm I M ℝ k) x = _
      rw [ih]
  rw [hcoe_sum]
  simp_rw [smulSmoothForm_apply]
  rw [← Finset.sum_smul, cov.hsum_one x, one_smul]

end HodgeCoverSection

end TauCeti
