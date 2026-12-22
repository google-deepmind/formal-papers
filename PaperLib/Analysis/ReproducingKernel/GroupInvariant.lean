/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Group.HomogeneousMeasure
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Reproducing Kernel Hilbert Spaces of Group Actions on Compact Homogeneous Spaces

This module develops the functional-analytic framework for closed subspaces of continuous
functions on a compact topological space `X` that are invariant under a continuous transitive
action of a compact topological group `G` and closed in `L²(μ)` with respect to the canonical
`G`-invariant Borel probability measure `μ = MeasureTheory.homogeneousMeasure G X`.

Specifically:
- `PaperLib.Analysis.ReproducingKernel.smulComp` and
  `PaperLib.Analysis.ReproducingKernel.IsActionInvariant` formalize right composition with group
  translations `x ↦ g • x` and invariance of subspaces of `C(X, 𝕜)`.
- `PaperLib.Analysis.ReproducingKernel.l2Submodule` embeds a subspace `H ≤ C(X, 𝕜)` into
  `Lp 𝕜 2 μ`. When `H` is closed in `C(X, 𝕜)` and `l2Submodule μ H` is closed in `Lp 𝕜 2 μ`,
  the Bounded Inverse Theorem yields a continuous linear equivalence
  `PaperLib.Analysis.ReproducingKernel.toL2Equiv : H ≃L[𝕜] l2Submodule μ H` whose inverse makes
  point evaluation continuous on `l2Submodule μ H`, equipping `l2Submodule μ H` with a canonical
  reproducing kernel Hilbert space structure `RKHS 𝕜 (l2Submodule μ H) X 𝕜`.
- Every finite-dimensional subspace `H ≤ C(X, 𝕜)` has closed `L²(μ)` image
  (`isClosed_l2Submodule_of_finiteDimensional`), and on any compact discrete space the `L²(μ)`
  image of `⊤ ≤ C(X, 𝕜)` is all of `Lp 𝕜 2 μ` (`l2Submodule_top_eq_top_of_discrete`,
  `isClosed_top_l2Submodule_of_discrete`).
- For `G`-invariant subspaces over the homogeneous measure
  `μ = MeasureTheory.homogeneousMeasure G X`, `PaperLib.Analysis.ReproducingKernel.kerAt`
  satisfies the reproducing kernel identities: conjugate symmetry, equivariance
  `K_{g • x}(y) = K_x(g⁻¹ • y)`, stabilizer invariance, constant real diagonal
  `K_x(x) = K_y(y)` that is strictly positive whenever `Nontrivial H`, continuity of `x ↦ K_x`,
  and Bochner integral reproduction `u = ∫ x, u x • K_x ∂μ`.
- `PaperLib.Analysis.ReproducingKernel.IsMinimalActionInvariant` and
  `PaperLib.Analysis.ReproducingKernel.IsL2Orthogonal` formalize minimality and `L²(μ)`-
  orthogonality of closed `G`-invariant subspaces, together with general minimality and
  disjointness criteria and concrete witnesses on `Circle` and `Unit`.

## Main declarations

- Translation and invariance: `PaperLib.Analysis.ReproducingKernel.smulComp`,
  `PaperLib.Analysis.ReproducingKernel.smulCompLinearMap`,
  `PaperLib.Analysis.ReproducingKernel.IsActionInvariant`,
  `PaperLib.Analysis.ReproducingKernel.isActionInvariant_iff`.
- `L²` realization and RKHS structure: `PaperLib.Analysis.ReproducingKernel.l2Submodule`,
  `PaperLib.Analysis.ReproducingKernel.mem_l2Submodule_iff`,
  `PaperLib.Analysis.ReproducingKernel.toL2Equiv`,
  `PaperLib.Analysis.ReproducingKernel.instRKHSL2Submodule`,
  `PaperLib.Analysis.ReproducingKernel.inner_l2Submodule_eq_integral`,
  `PaperLib.Analysis.ReproducingKernel.isClosed_l2Submodule_of_finiteDimensional`,
  `PaperLib.Analysis.ReproducingKernel.l2Submodule_top_eq_top_of_discrete`,
  `PaperLib.Analysis.ReproducingKernel.isClosed_top_l2Submodule_of_discrete`,
  `PaperLib.Analysis.ReproducingKernel.nontrivial_l2Submodule_of_nontrivial`,
  `PaperLib.Analysis.ReproducingKernel.nontrivial_l2Submodule_top`.
- Group-invariant reproducing kernels: `PaperLib.Analysis.ReproducingKernel.kerAt`,
  `PaperLib.Analysis.ReproducingKernel.reproducing_kerAt`,
  `PaperLib.Analysis.ReproducingKernel.unique_kerAt`,
  `PaperLib.Analysis.ReproducingKernel.kerAt_apply_symm`,
  `PaperLib.Analysis.ReproducingKernel.kerAt_smul_apply`,
  `PaperLib.Analysis.ReproducingKernel.kerAt_apply_smul_of_stabilizer`,
  `PaperLib.Analysis.ReproducingKernel.kerAt_diag_eq`,
  `PaperLib.Analysis.ReproducingKernel.kerAt_diag_eq_ofReal`,
  `PaperLib.Analysis.ReproducingKernel.kerAt_diag_re_pos`,
  `PaperLib.Analysis.ReproducingKernel.continuous_kerAt`,
  `PaperLib.Analysis.ReproducingKernel.eq_integral_smul_kerAt`.
- Minimal subspaces, `L²`-orthogonality, and witnesses:
  `PaperLib.Analysis.ReproducingKernel.IsMinimalActionInvariant`,
  `PaperLib.Analysis.ReproducingKernel.isMinimalActionInvariant_of_finrank_eq_one`,
  `PaperLib.Analysis.ReproducingKernel.IsL2Orthogonal`,
  `PaperLib.Analysis.ReproducingKernel.isL2Orthogonal_symm`,
  `PaperLib.Analysis.ReproducingKernel.disjoint_of_isL2Orthogonal`,
  `PaperLib.Analysis.ReproducingKernel.circlePowMap`,
  `PaperLib.Analysis.ReproducingKernel.isMinimalActionInvariant_span_circlePowMap`,
  `PaperLib.Analysis.ReproducingKernel.kerAt_diag_re_pos_span_circlePowMap`,
  `PaperLib.Analysis.ReproducingKernel.isMinimalActionInvariant_top_unit`.

## References

* Tyler Blom, Samuel A. Hokamp, Alejandro Jimenez, Jacob Laubacher, *Properties of reproducing
  kernel Hilbert spaces of a group action*, arXiv:2504.10701 (2025) (source licensed under CC BY
  4.0).
-/

public section

open scoped InnerProductSpace
open MeasureTheory

namespace PaperLib.Analysis.ReproducingKernel

section Action

variable {G : Type*} {X : Type*} {Y : Type*}
variable [SMul G X] [TopologicalSpace X] [TopologicalSpace Y] [ContinuousConstSMul G X]

/-- Precomposition of a continuous map `f : C(X, Y)` with the group action `x ↦ g • x`. -/
@[expose] def smulComp (g : G) (f : C(X, Y)) : C(X, Y) where
  toFun x := f (g • x)
  continuous_toFun := f.continuous.comp (continuous_const_smul g)

@[simp]
theorem smulComp_apply (g : G) (f : C(X, Y)) (x : X) : smulComp g f x = f (g • x) := rfl

@[simp]
theorem smulComp_one {M : Type*} [Monoid M] [MulAction M X] [ContinuousConstSMul M X]
    (f : C(X, Y)) : smulComp (1 : M) f = f := by
  ext x
  simp

theorem smulComp_mul {M : Type*} [Monoid M] [MulAction M X] [ContinuousConstSMul M X]
    (g h : M) (f : C(X, Y)) : smulComp (g * h) f = smulComp h (smulComp g f) := by
  ext x
  simp [mul_smul]

theorem smulComp_smulComp {M : Type*} [Monoid M] [MulAction M X] [ContinuousConstSMul M X]
    (g h : M) (f : C(X, Y)) : smulComp h (smulComp g f) = smulComp (g * h) f :=
  (smulComp_mul g h f).symm

@[simp]
theorem smulComp_zero [Zero Y] (g : G) : smulComp g (0 : C(X, Y)) = 0 := rfl

@[simp]
theorem smulComp_add [Add Y] [ContinuousAdd Y] (g : G) (f₁ f₂ : C(X, Y)) :
    smulComp g (f₁ + f₂) = smulComp g f₁ + smulComp g f₂ := rfl

@[simp]
theorem smulComp_sub [Sub Y] [ContinuousSub Y] (g : G) (f₁ f₂ : C(X, Y)) :
    smulComp g (f₁ - f₂) = smulComp g f₁ - smulComp g f₂ := rfl

@[simp]
theorem smulComp_neg [Neg Y] [ContinuousNeg Y] (g : G) (f : C(X, Y)) :
    smulComp g (-f) = -(smulComp g f) := rfl

@[simp]
theorem smulComp_smul {R : Type*} [SMul R Y] [ContinuousConstSMul R Y]
    (g : G) (c : R) (f : C(X, Y)) : smulComp g (c • f) = c • smulComp g f := rfl

/-- Precomposition with `x ↦ g • x` as an `R`-linear endomorphism of `C(X, Y)`. -/
@[expose] def smulCompLinearMap (R : Type*) [Semiring R] [AddCommMonoid Y] [Module R Y]
    [ContinuousAdd Y] [ContinuousConstSMul R Y] (g : G) : C(X, Y) →ₗ[R] C(X, Y) where
  toFun f := smulComp g f
  map_add' f₁ f₂ := smulComp_add g f₁ f₂
  map_smul' c f := smulComp_smul g c f

@[simp]
theorem smulCompLinearMap_apply {R : Type*} [Semiring R] [AddCommMonoid Y] [Module R Y]
    [ContinuousAdd Y] [ContinuousConstSMul R Y] (g : G) (f : C(X, Y)) :
    smulCompLinearMap R g f = smulComp g f := rfl

end Action

section Invariance

variable (G : Type*) {X 𝕜 : Type*} [SMul G X] [TopologicalSpace X]
variable [ContinuousConstSMul G X] [Semiring 𝕜] [TopologicalSpace 𝕜]
variable [ContinuousAdd 𝕜] [ContinuousConstSMul 𝕜 𝕜]

/-- A subspace `H ≤ C(X, 𝕜)` is invariant under the action of `G` if `smulComp g f ∈ H` for all
`g ∈ G` and `f ∈ H`. -/
def IsActionInvariant (H : Submodule 𝕜 C(X, 𝕜)) : Prop :=
  ∀ (g : G) {f : C(X, 𝕜)}, f ∈ H → smulComp g f ∈ H

theorem isActionInvariant_iff (H : Submodule 𝕜 C(X, 𝕜)) :
    IsActionInvariant G H ↔ ∀ (g : G) {f : C(X, 𝕜)}, f ∈ H → smulComp g f ∈ H := Iff.rfl

@[simp]
theorem isActionInvariant_bot :
    IsActionInvariant G (⊥ : Submodule 𝕜 C(X, 𝕜)) := by
  intro g f hf
  rw [Submodule.mem_bot] at hf
  simp [hf]

@[simp]
theorem isActionInvariant_top :
    IsActionInvariant G (⊤ : Submodule 𝕜 C(X, 𝕜)) :=
  fun _ _ _ ↦ trivial

end Invariance

section L2RKHS

variable {X : Type*} {𝕜 : Type*}
variable [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable (μ : Measure X) [IsFiniteMeasure μ] [RCLike 𝕜]

/-- The image of a subspace `H ≤ C(X, 𝕜)` inside `Lp 𝕜 2 μ` under `ContinuousMap.toLp 2 μ 𝕜`. -/
noncomputable def l2Submodule (H : Submodule 𝕜 C(X, 𝕜)) : Submodule 𝕜 (Lp 𝕜 2 μ) :=
  H.map (ContinuousMap.toLp 2 μ 𝕜).toLinearMap

theorem mem_l2Submodule_iff {H : Submodule 𝕜 C(X, 𝕜)} {u : Lp 𝕜 2 μ} :
    u ∈ l2Submodule μ H ↔ ∃ f ∈ H, ContinuousMap.toLp 2 μ 𝕜 f = u :=
  Submodule.mem_map

private noncomputable def toLpSubmoduleCLM (H : Submodule 𝕜 C(X, 𝕜)) : H →L[𝕜] Lp 𝕜 2 μ :=
  (ContinuousMap.toLp 2 μ 𝕜).comp H.subtypeL

private theorem toLpSubmoduleCLM_injective [μ.IsOpenPosMeasure] (H : Submodule 𝕜 C(X, 𝕜)) :
    Function.Injective (toLpSubmoduleCLM μ H) :=
  (ContinuousMap.toLp_injective (p := 2) (μ := μ) (𝕜 := 𝕜)).comp Subtype.val_injective

private theorem range_toLpSubmoduleCLM (H : Submodule 𝕜 C(X, 𝕜)) :
    (toLpSubmoduleCLM μ H).range = l2Submodule μ H := by
  ext u
  simp [toLpSubmoduleCLM, l2Submodule]

private theorem isClosed_range_toLpSubmoduleCLM (H : Submodule 𝕜 C(X, 𝕜))
    [IsClosed (l2Submodule μ H : Set (Lp 𝕜 2 μ))] :
    IsClosed (Set.range (toLpSubmoduleCLM μ H)) := by
  have hr : Set.range (toLpSubmoduleCLM μ H) = (l2Submodule μ H : Set (Lp 𝕜 2 μ)) := by
    rw [← range_toLpSubmoduleCLM]
    rfl
  rw [hr]
  exact ‹IsClosed (l2Submodule μ H : Set (Lp 𝕜 2 μ))›

/-- The `L²(μ)` image of any finite-dimensional subspace `H ≤ C(X, 𝕜)` is closed in `Lp 𝕜 2 μ`. -/
theorem isClosed_l2Submodule_of_finiteDimensional
    (H : Submodule 𝕜 C(X, 𝕜)) [Module.Finite 𝕜 H] :
    IsClosed (l2Submodule μ H : Set (Lp 𝕜 2 μ)) := by
  have hfin : Module.Finite 𝕜 (l2Submodule μ H) := by
    rw [← range_toLpSubmoduleCLM]
    exact LinearMap.finiteDimensional_range (toLpSubmoduleCLM μ H).toLinearMap
  exact Submodule.isClosed_of_finiteDimensional (l2Submodule μ H)

/-- On a compact discrete space, the `L²(μ)` image of `⊤ ≤ C(X, 𝕜)` is all of `Lp 𝕜 2 μ`. -/
theorem l2Submodule_top_eq_top_of_discrete [DiscreteTopology X] :
    l2Submodule μ (⊤ : Submodule 𝕜 C(X, 𝕜)) = ⊤ := by
  rw [eq_top_iff]
  intro u _
  rw [mem_l2Submodule_iff]
  let f : C(X, 𝕜) := ⟨fun x ↦ (u : X → 𝕜) x, continuous_of_discreteTopology⟩
  refine ⟨f, trivial, ?_⟩
  rw [Lp.ext_iff]
  have hae := ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := 𝕜) f
  filter_upwards [hae] with x hx
  exact hx

/-- On a compact discrete space, the `L²(μ)` image of `⊤ ≤ C(X, 𝕜)` is closed in `Lp 𝕜 2 μ`. -/
theorem isClosed_top_l2Submodule_of_discrete [DiscreteTopology X] :
    IsClosed (l2Submodule μ (⊤ : Submodule 𝕜 C(X, 𝕜)) : Set (Lp 𝕜 2 μ)) := by
  rw [l2Submodule_top_eq_top_of_discrete]
  exact isClosed_univ

/-- For an open-positive finite Borel measure `μ`, the `L²(μ)` realization of any nontrivial
subspace `H ≤ C(X, 𝕜)` is nontrivial. -/
theorem nontrivial_l2Submodule_of_nontrivial [μ.IsOpenPosMeasure]
    (H : Submodule 𝕜 C(X, 𝕜)) [Nontrivial H] :
    Nontrivial (l2Submodule μ H) := by
  obtain ⟨f, g, hfg⟩ := exists_pair_ne H
  refine ⟨⟨⟨ContinuousMap.toLp 2 μ 𝕜 f, (mem_l2Submodule_iff μ).mpr ⟨f, f.property, rfl⟩⟩,
    ⟨ContinuousMap.toLp 2 μ 𝕜 g, (mem_l2Submodule_iff μ).mpr ⟨g, g.property, rfl⟩⟩, ?_⟩⟩
  intro h
  apply hfg
  exact Subtype.ext (ContinuousMap.toLp_injective (p := 2) (μ := μ) (𝕜 := 𝕜)
    (congr_arg Subtype.val h))

/-- On a nonempty compact space with an open-positive finite Borel measure `μ`, the `L²(μ)`
realization of `⊤ ≤ C(X, 𝕜)` is nontrivial. -/
theorem nontrivial_l2Submodule_top [Nonempty X] [μ.IsOpenPosMeasure] :
    Nontrivial (l2Submodule μ (⊤ : Submodule 𝕜 C(X, 𝕜))) := by
  have : Nontrivial (⊤ : Submodule 𝕜 C(X, 𝕜)) := by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    refine ⟨⟨⟨1, trivial⟩, ⟨0, trivial⟩, ?_⟩⟩
    intro h
    have h0 : (1 : C(X, 𝕜)) x₀ = (0 : C(X, 𝕜)) x₀ :=
      congr_arg (fun f : (⊤ : Submodule 𝕜 C(X, 𝕜)) ↦ (f : C(X, 𝕜)) x₀) h
    simp at h0
  exact nontrivial_l2Submodule_of_nontrivial μ ⊤

/-- The Bounded Inverse continuous linear equivalence `H ≃L[𝕜] l2Submodule μ H` between a closed
subspace `H ≤ C(X, 𝕜)` and its closed `L²(μ)` realization. -/
noncomputable def toL2Equiv [μ.IsOpenPosMeasure]
    (H : Submodule 𝕜 C(X, 𝕜)) [IsClosed (H : Set C(X, 𝕜))]
    [IsClosed (l2Submodule μ H : Set (Lp 𝕜 2 μ))] : H ≃L[𝕜] l2Submodule μ H := by
  have : CompleteSpace H := IsClosed.completeSpace_coe
  exact ((toLpSubmoduleCLM μ H).equivRange (toLpSubmoduleCLM_injective μ H)
    (isClosed_range_toLpSubmoduleCLM μ H)).trans
    (LinearIsometryEquiv.ofEq _ _ (range_toLpSubmoduleCLM μ H)).toContinuousLinearEquiv

@[simp]
theorem coe_toL2Equiv [μ.IsOpenPosMeasure]
    (H : Submodule 𝕜 C(X, 𝕜)) [IsClosed (H : Set C(X, 𝕜))]
    [IsClosed (l2Submodule μ H : Set (Lp 𝕜 2 μ))] (f : H) :
    (toL2Equiv μ H f : Lp 𝕜 2 μ) = ContinuousMap.toLp 2 μ 𝕜 (f : C(X, 𝕜)) := by
  change (((toLpSubmoduleCLM μ H).equivRange (toLpSubmoduleCLM_injective μ H)
    (isClosed_range_toLpSubmoduleCLM μ H)) f : Lp 𝕜 2 μ) = _
  rw [ContinuousLinearMap.coe_equivRange]
  rfl

@[simp]
theorem toL2Equiv_symm_toLp [μ.IsOpenPosMeasure]
    (H : Submodule 𝕜 C(X, 𝕜)) [IsClosed (H : Set C(X, 𝕜))]
    [IsClosed (l2Submodule μ H : Set (Lp 𝕜 2 μ))] (f : C(X, 𝕜)) (hf : f ∈ H) :
    (toL2Equiv μ H).symm
      ⟨ContinuousMap.toLp 2 μ 𝕜 f, (mem_l2Submodule_iff μ).mpr ⟨f, hf, rfl⟩⟩ = ⟨f, hf⟩ := by
  apply (toL2Equiv μ H).injective
  ext1
  simp

/-- Any closed subspace `H ≤ C(X, 𝕜)` whose `L²(μ)` image is closed carries a canonical
reproducing kernel Hilbert space structure over `X` with values in `𝕜`. -/
noncomputable instance instRKHSL2Submodule [μ.IsOpenPosMeasure]
    (H : Submodule 𝕜 C(X, 𝕜)) [IsClosed (H : Set C(X, 𝕜))]
    [IsClosed (l2Submodule μ H : Set (Lp 𝕜 2 μ))] :
    RKHS 𝕜 (l2Submodule μ H) X 𝕜 where
  coeCLM := ContinuousLinearMap.pi fun x ↦
    (ContinuousMap.evalCLM 𝕜 x).comp (H.subtypeL.comp (toL2Equiv μ H).symm.toContinuousLinearMap)
  coeCLM_injective := by
    intro u v huv
    apply (toL2Equiv μ H).symm.injective
    apply Subtype.ext
    ext x
    exact congr_fun huv x

@[simp]
theorem coe_l2Submodule_apply [μ.IsOpenPosMeasure]
    (H : Submodule 𝕜 C(X, 𝕜)) [IsClosed (H : Set C(X, 𝕜))]
    [IsClosed (l2Submodule μ H : Set (Lp 𝕜 2 μ))] (u : l2Submodule μ H) (x : X) :
    (u : X → 𝕜) x = ((toL2Equiv μ H).symm u : C(X, 𝕜)) x := rfl

theorem coe_toL2Equiv_apply [μ.IsOpenPosMeasure]
    (H : Submodule 𝕜 C(X, 𝕜)) [IsClosed (H : Set C(X, 𝕜))]
    [IsClosed (l2Submodule μ H : Set (Lp 𝕜 2 μ))] (f : H) (x : X) :
    (toL2Equiv μ H f : X → 𝕜) x = (f : C(X, 𝕜)) x := by
  simp

theorem continuous_coe_l2Submodule [μ.IsOpenPosMeasure]
    (H : Submodule 𝕜 C(X, 𝕜)) [IsClosed (H : Set C(X, 𝕜))]
    [IsClosed (l2Submodule μ H : Set (Lp 𝕜 2 μ))] (u : l2Submodule μ H) :
    Continuous (u : X → 𝕜) :=
  ((toL2Equiv μ H).symm u : C(X, 𝕜)).continuous

theorem inner_l2Submodule_eq_integral [μ.IsOpenPosMeasure]
    (H : Submodule 𝕜 C(X, 𝕜)) [IsClosed (H : Set C(X, 𝕜))]
    [IsClosed (l2Submodule μ H : Set (Lp 𝕜 2 μ))] (u v : l2Submodule μ H) :
    ⟪u, v⟫_𝕜 = ∫ x, starRingEnd 𝕜 ((u : X → 𝕜) x) * (v : X → 𝕜) x ∂μ := by
  have hu : (u : Lp 𝕜 2 μ) = ContinuousMap.toLp 2 μ 𝕜 ((toL2Equiv μ H).symm u : C(X, 𝕜)) := by
    have h1 := congr_arg Subtype.val ((toL2Equiv μ H).apply_symm_apply u)
    rw [coe_toL2Equiv] at h1
    exact h1.symm
  have hv : (v : Lp 𝕜 2 μ) = ContinuousMap.toLp 2 μ 𝕜 ((toL2Equiv μ H).symm v : C(X, 𝕜)) := by
    have h1 := congr_arg Subtype.val ((toL2Equiv μ H).apply_symm_apply v)
    rw [coe_toL2Equiv] at h1
    exact h1.symm
  change ⟪(u : Lp 𝕜 2 μ), (v : Lp 𝕜 2 μ)⟫_𝕜 = _
  rw [hu, hv, MeasureTheory.ContinuousMap.inner_toLp]
  simp_rw [coe_l2Submodule_apply, mul_comm]

/-- The reproducing kernel function `K_x ∈ l2Submodule μ H` at `x : X` for a closed subspace
`H ≤ C(X, 𝕜)` whose `L²(μ)` image is closed. -/
noncomputable def kerAt [μ.IsOpenPosMeasure]
    (H : Submodule 𝕜 C(X, 𝕜)) [IsClosed (H : Set C(X, 𝕜))]
    [IsClosed (l2Submodule μ H : Set (Lp 𝕜 2 μ))] (x : X) : l2Submodule μ H :=
  have : CompleteSpace (l2Submodule μ H) := IsClosed.completeSpace_coe
  RKHS.kerFun (l2Submodule μ H) x (1 : 𝕜)

/-- Reproducing property `⟪K_x, u⟫_𝕜 = u x` for all `u ∈ l2Submodule μ H`. -/
theorem reproducing_kerAt [μ.IsOpenPosMeasure]
    (H : Submodule 𝕜 C(X, 𝕜)) [IsClosed (H : Set C(X, 𝕜))]
    [IsClosed (l2Submodule μ H : Set (Lp 𝕜 2 μ))] (u : l2Submodule μ H) (x : X) :
    ⟪kerAt μ H x, u⟫_𝕜 = (u : X → 𝕜) x := by
  have : CompleteSpace (l2Submodule μ H) := IsClosed.completeSpace_coe
  simp [kerAt]

/-- Uniqueness of the reproducing kernel element `kerAt μ H x`. -/
theorem unique_kerAt [μ.IsOpenPosMeasure]
    (H : Submodule 𝕜 C(X, 𝕜)) [IsClosed (H : Set C(X, 𝕜))]
    [IsClosed (l2Submodule μ H : Set (Lp 𝕜 2 μ))] (x : X) (w : l2Submodule μ H)
    (hw : ∀ u : l2Submodule μ H, ⟪w, u⟫_𝕜 = (u : X → 𝕜) x) :
    w = kerAt μ H x := by
  apply ext_inner_right 𝕜
  intro u
  rw [hw u, reproducing_kerAt]

/-- Conjugate symmetry `K_x(y) = conj (K_y(x))`. -/
theorem kerAt_apply_symm [μ.IsOpenPosMeasure]
    (H : Submodule 𝕜 C(X, 𝕜)) [IsClosed (H : Set C(X, 𝕜))]
    [IsClosed (l2Submodule μ H : Set (Lp 𝕜 2 μ))] (x y : X) :
    (kerAt μ H x : X → 𝕜) y = starRingEnd 𝕜 ((kerAt μ H y : X → 𝕜) x) := by
  rw [← reproducing_kerAt μ H (kerAt μ H x) y, ← reproducing_kerAt μ H (kerAt μ H y) x,
    inner_conj_symm]

end L2RKHS

section GroupInvariantRKHS

variable {G : Type*} {X : Type*} {𝕜 : Type*}
variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable [TopologicalSpace X] [CompactSpace X] [Nonempty X]
variable [MulAction G X] [ContinuousSMul G X] [MulAction.IsPretransitive G X]
variable [MeasurableSpace X] [BorelSpace X] [RCLike 𝕜]

private noncomputable def translateL2Unit (H : Submodule 𝕜 C(X, 𝕜))
    [IsClosed (H : Set C(X, 𝕜))]
    [IsClosed (l2Submodule (homogeneousMeasure G X) H : Set (Lp 𝕜 2 (homogeneousMeasure G X)))]
    (hH : IsActionInvariant G H) (g : G) (u : l2Submodule (homogeneousMeasure G X) H) :
    l2Submodule (homogeneousMeasure G X) H :=
  let f : H := (toL2Equiv (homogeneousMeasure G X) H).symm u
  toL2Equiv (homogeneousMeasure G X) H ⟨smulComp g (f : C(X, 𝕜)), hH g f.property⟩

private theorem translateL2Unit_apply (H : Submodule 𝕜 C(X, 𝕜))
    [IsClosed (H : Set C(X, 𝕜))]
    [IsClosed (l2Submodule (homogeneousMeasure G X) H : Set (Lp 𝕜 2 (homogeneousMeasure G X)))]
    (hH : IsActionInvariant G H) (g : G) (u : l2Submodule (homogeneousMeasure G X) H) (y : X) :
    (translateL2Unit H hH g u : X → 𝕜) y = (u : X → 𝕜) (g • y) := by
  rw [translateL2Unit, coe_toL2Equiv_apply, smulComp_apply, coe_l2Submodule_apply]

private theorem inner_translateL2Unit (H : Submodule 𝕜 C(X, 𝕜))
    [IsClosed (H : Set C(X, 𝕜))]
    [IsClosed (l2Submodule (homogeneousMeasure G X) H : Set (Lp 𝕜 2 (homogeneousMeasure G X)))]
    (hH : IsActionInvariant G H) (g : G) (u v : l2Submodule (homogeneousMeasure G X) H) :
    ⟪translateL2Unit H hH g u, translateL2Unit H hH g v⟫_𝕜 = ⟪u, v⟫_𝕜 := by
  rw [inner_l2Submodule_eq_integral, inner_l2Submodule_eq_integral]
  simp_rw [translateL2Unit_apply]
  exact integral_homogeneousMeasure_smul
    (fun y ↦ starRingEnd 𝕜 ((u : X → 𝕜) y) * (v : X → 𝕜) y) g

/-- Group equivariance of reproducing kernels on a `G`-invariant subspace over the homogeneous
measure: `K_{g • x}(y) = K_x(g⁻¹ • y)`. -/
theorem kerAt_smul_apply (H : Submodule 𝕜 C(X, 𝕜))
    [IsClosed (H : Set C(X, 𝕜))]
    [IsClosed (l2Submodule (homogeneousMeasure G X) H : Set (Lp 𝕜 2 (homogeneousMeasure G X)))]
    (hH : IsActionInvariant G H) (g : G) (x y : X) :
    (kerAt (homogeneousMeasure G X) H (g • x) : X → 𝕜) y =
      (kerAt (homogeneousMeasure G X) H x : X → 𝕜) (g⁻¹ • y) := by
  let μ := homogeneousMeasure G X
  have hker : kerAt μ H (g • x) = translateL2Unit H hH g⁻¹ (kerAt μ H x) := by
    refine (unique_kerAt μ H (g • x) (translateL2Unit H hH g⁻¹ (kerAt μ H x)) ?_).symm
    intro u
    calc
      ⟪translateL2Unit H hH g⁻¹ (kerAt μ H x), u⟫_𝕜
          = ⟪translateL2Unit H hH g (translateL2Unit H hH g⁻¹ (kerAt μ H x)),
              translateL2Unit H hH g u⟫_𝕜 := (inner_translateL2Unit H hH g _ _).symm
      _ = ⟪kerAt μ H x, translateL2Unit H hH g u⟫_𝕜 := by
            congr 1
            apply RKHS.ext
            intro z
            rw [translateL2Unit_apply, translateL2Unit_apply, inv_smul_smul]
      _ = (translateL2Unit H hH g u : X → 𝕜) x := reproducing_kerAt μ H _ x
      _ = (u : X → 𝕜) (g • x) := translateL2Unit_apply H hH g u x
  rw [hker, translateL2Unit_apply]

/-- Stabilizer invariance of the reproducing kernel: if `g • x = x`, then
`K_x(g • y) = K_x(y)`. -/
theorem kerAt_apply_smul_of_stabilizer (H : Submodule 𝕜 C(X, 𝕜))
    [IsClosed (H : Set C(X, 𝕜))]
    [IsClosed (l2Submodule (homogeneousMeasure G X) H : Set (Lp 𝕜 2 (homogeneousMeasure G X)))]
    (hH : IsActionInvariant G H) {g : G} {x : X} (hg : g • x = x) (y : X) :
    (kerAt (homogeneousMeasure G X) H x : X → 𝕜) (g • y) =
      (kerAt (homogeneousMeasure G X) H x : X → 𝕜) y := by
  have h := kerAt_smul_apply H hH g x (g • y)
  rwa [hg, inv_smul_smul] at h

/-- Constancy of the kernel diagonal `K_x(x) = K_y(y)` under transitive group actions. -/
theorem kerAt_diag_eq (H : Submodule 𝕜 C(X, 𝕜))
    [IsClosed (H : Set C(X, 𝕜))]
    [IsClosed (l2Submodule (homogeneousMeasure G X) H : Set (Lp 𝕜 2 (homogeneousMeasure G X)))]
    (hH : IsActionInvariant G H) (x y : X) :
    (kerAt (homogeneousMeasure G X) H x : X → 𝕜) x =
      (kerAt (homogeneousMeasure G X) H y : X → 𝕜) y := by
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x y
  rw [kerAt_smul_apply H hH g x (g • x), inv_smul_smul]

/-- The diagonal value `K_x(x)` is real (in `RCLike.ofReal '' ℝ`). -/
theorem kerAt_diag_eq_ofReal (H : Submodule 𝕜 C(X, 𝕜))
    [IsClosed (H : Set C(X, 𝕜))]
    [IsClosed (l2Submodule (homogeneousMeasure G X) H : Set (Lp 𝕜 2 (homogeneousMeasure G X)))]
    (x : X) :
    (kerAt (homogeneousMeasure G X) H x : X → 𝕜) x =
      RCLike.ofReal (RCLike.re ((kerAt (homogeneousMeasure G X) H x : X → 𝕜) x)) := by
  let μ := homogeneousMeasure G X
  exact (RCLike.conj_eq_iff_re.mp (kerAt_apply_symm μ H x x).symm).symm

/-- Strict positivity of the real part of the kernel diagonal when `H` is nontrivial. -/
theorem kerAt_diag_re_pos (H : Submodule 𝕜 C(X, 𝕜)) [Nontrivial H]
    [IsClosed (H : Set C(X, 𝕜))]
    [IsClosed (l2Submodule (homogeneousMeasure G X) H : Set (Lp 𝕜 2 (homogeneousMeasure G X)))]
    (hH : IsActionInvariant G H) (x : X) :
    0 < RCLike.re ((kerAt (homogeneousMeasure G X) H x : X → 𝕜) x) := by
  let μ := homogeneousMeasure G X
  have hre : RCLike.re ((kerAt μ H x : X → 𝕜) x) = ‖kerAt μ H x‖ ^ 2 := by
    rw [← reproducing_kerAt μ H (kerAt μ H x) x, inner_self_eq_norm_sq]
  rw [hre]
  refine sq_pos_of_ne_zero ?_
  intro hnorm
  have hker0 : kerAt μ H x = 0 := norm_eq_zero.mp hnorm
  obtain ⟨f, hf0⟩ := exists_ne (0 : H)
  apply hf0
  apply Subtype.ext
  ext y
  have hu : (toL2Equiv μ H f : X → 𝕜) y = (f : C(X, 𝕜)) y := coe_toL2Equiv_apply μ H f y
  rw [← hu, ← reproducing_kerAt μ H (toL2Equiv μ H f) y]
  have hker_y : kerAt μ H y = 0 := by
    apply norm_eq_zero.mp
    have hy_diag : RCLike.re ((kerAt μ H y : X → 𝕜) y) = ‖kerAt μ H y‖ ^ 2 := by
      rw [← reproducing_kerAt μ H (kerAt μ H y) y, inner_self_eq_norm_sq]
    have hxy := congr_arg RCLike.re (kerAt_diag_eq H hH x y)
    rw [hre, hnorm, sq, zero_mul, hy_diag] at hxy
    exact sq_eq_zero_iff.mp hxy.symm
  simp [hker_y]

/-- Continuity of the kernel map `x ↦ K_x : X → l2Submodule μ H`. -/
theorem continuous_kerAt (H : Submodule 𝕜 C(X, 𝕜))
    [IsClosed (H : Set C(X, 𝕜))]
    [IsClosed (l2Submodule (homogeneousMeasure G X) H : Set (Lp 𝕜 2 (homogeneousMeasure G X)))]
    (hH : IsActionInvariant G H) :
    Continuous (kerAt (homogeneousMeasure G X) H) := by
  let μ := homogeneousMeasure G X
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hsq : ∀ y : X, ‖kerAt μ H y - kerAt μ H x₀‖ ^ 2 =
      2 * RCLike.re ((kerAt μ H x₀ : X → 𝕜) x₀) - 2 * RCLike.re ((kerAt μ H x₀ : X → 𝕜) y) := by
    intro y
    rw [norm_sub_sq (𝕜 := 𝕜)]
    have hny : ‖kerAt μ H y‖ ^ 2 = RCLike.re ((kerAt μ H y : X → 𝕜) y) := by
      rw [← reproducing_kerAt μ H (kerAt μ H y) y, inner_self_eq_norm_sq]
    have hnx : ‖kerAt μ H x₀‖ ^ 2 = RCLike.re ((kerAt μ H x₀ : X → 𝕜) x₀) := by
      rw [← reproducing_kerAt μ H (kerAt μ H x₀) x₀, inner_self_eq_norm_sq]
    have hdiag : RCLike.re ((kerAt μ H y : X → 𝕜) y) = RCLike.re ((kerAt μ H x₀ : X → 𝕜) x₀) :=
      congr_arg RCLike.re (kerAt_diag_eq H hH y x₀)
    rw [hny, hnx, hdiag, reproducing_kerAt]
    ring
  have ht : Filter.Tendsto (fun y : X ↦ ‖kerAt μ H y - kerAt μ H x₀‖ ^ 2)
      (nhds x₀) (nhds 0) := by
    simp_rw [hsq]
    have hc : Continuous (fun y : X ↦
        2 * RCLike.re ((kerAt μ H x₀ : X → 𝕜) x₀) - 2 * RCLike.re ((kerAt μ H x₀ : X → 𝕜) y)) := by
      have hcont := continuous_coe_l2Submodule μ H (kerAt μ H x₀)
      fun_prop
    have ht0 := (hc.continuousAt (x := x₀)).tendsto
    rwa [sub_self] at ht0
  have hsqrt : Filter.Tendsto (fun y : X ↦ Real.sqrt (‖kerAt μ H y - kerAt μ H x₀‖ ^ 2))
      (nhds x₀) (nhds (Real.sqrt 0)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp ht
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt

/-- Reproducing Bochner integral representation `u = ∫ x, u(x) • K_x dμ(x)` in
`l2Submodule μ H`. -/
theorem eq_integral_smul_kerAt (H : Submodule 𝕜 C(X, 𝕜))
    [IsClosed (H : Set C(X, 𝕜))]
    [IsClosed (l2Submodule (homogeneousMeasure G X) H : Set (Lp 𝕜 2 (homogeneousMeasure G X)))]
    (hH : IsActionInvariant G H) (u : l2Submodule (homogeneousMeasure G X) H) :
    u = ∫ x, (u : X → 𝕜) x • kerAt (homogeneousMeasure G X) H x ∂homogeneousMeasure G X := by
  let μ := homogeneousMeasure G X
  have : CompleteSpace (l2Submodule μ H) := IsClosed.completeSpace_coe
  have hcont : Continuous (fun x : X ↦ (u : X → 𝕜) x • kerAt μ H x) :=
    (continuous_coe_l2Submodule μ H u).smul (continuous_kerAt H hH)
  have hint : Integrable (fun x : X ↦ (u : X → 𝕜) x • kerAt μ H x) μ :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply ext_inner_left 𝕜
  intro v
  change ⟪v, u⟫_𝕜 = (innerSL 𝕜 v) (∫ x, (u : X → 𝕜) x • kerAt μ H x ∂μ)
  rw [← ContinuousLinearMap.integral_comp_comm (innerSL 𝕜 v) hint]
  simp only [innerSL_apply_apply, inner_smul_right]
  have hterm : ∀ x : X,
      (u : X → 𝕜) x * ⟪v, kerAt μ H x⟫_𝕜 =
        starRingEnd 𝕜 ((v : X → 𝕜) x) * (u : X → 𝕜) x := by
    intro x
    rw [← inner_conj_symm (x := v) (y := kerAt μ H x), reproducing_kerAt, mul_comm]
  simp_rw [hterm]
  exact inner_l2Submodule_eq_integral μ H v u

end GroupInvariantRKHS

section MinimalAndOrthogonal

/-- A closed `G`-invariant subspace `H ≤ C(X, 𝕜)` is minimal if it is nontrivial and admits no
proper nonzero closed `G`-invariant subspace. -/
def IsMinimalActionInvariant (G : Type*) {X 𝕜 : Type*} [SMul G X] [TopologicalSpace X]
    [ContinuousConstSMul G X] [Semiring 𝕜] [TopologicalSpace 𝕜]
    [ContinuousAdd 𝕜] [ContinuousConstSMul 𝕜 𝕜]
    (H : Submodule 𝕜 C(X, 𝕜)) : Prop :=
  Nontrivial H ∧ IsClosed (H : Set C(X, 𝕜)) ∧ IsActionInvariant G H ∧
    ∀ H' : Submodule 𝕜 C(X, 𝕜),
      IsClosed (H' : Set C(X, 𝕜)) → IsActionInvariant G H' → H' ≤ H → H' = ⊥ ∨ H' = H

/-- Any one-dimensional `G`-invariant subspace of `C(X, 𝕜)` (for any topological space `X` and
`[RCLike 𝕜]`) is automatically closed and minimal. -/
theorem isMinimalActionInvariant_of_finrank_eq_one (G : Type*) {X 𝕜 : Type*}
    [SMul G X] [TopologicalSpace X] [ContinuousConstSMul G X] [RCLike 𝕜]
    {H : Submodule 𝕜 C(X, 𝕜)} (hinv : IsActionInvariant G H) (hdim : Module.finrank 𝕜 H = 1) :
    IsMinimalActionInvariant G H := by
  have : Module.Finite 𝕜 H := Module.finite_of_finrank_pos (by rw [hdim]; exact zero_lt_one)
  have hnt : Nontrivial H := by
    rw [Submodule.nontrivial_iff_ne_bot]
    intro hbot
    rw [hbot, finrank_bot] at hdim
    exact zero_ne_one hdim
  refine ⟨hnt, Submodule.isClosed_of_finiteDimensional H, hinv, ?_⟩
  intro H' _ _ hle
  have : Module.Finite 𝕜 H' :=
    FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  have hle_fin : Module.finrank 𝕜 H' ≤ 1 := by
    rw [← hdim]
    exact Submodule.finrank_mono hle
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle_fin with h0 | h1
  · exact Or.inl (Submodule.finrank_eq_zero.mp h0)
  · exact Or.inr (Submodule.eq_of_le_of_finrank_eq hle (h1.trans hdim.symm))

/-- Two subspaces `H₁, H₂ ≤ C(X, 𝕜)` are `L²(μ)`-orthogonal if `⟪toLp f, toLp g⟫_𝕜 = 0` for all
`f ∈ H₁` and `g ∈ H₂`. -/
def IsL2Orthogonal {X 𝕜 : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] [RCLike 𝕜]
    (H₁ H₂ : Submodule 𝕜 C(X, 𝕜)) : Prop :=
  ∀ f ∈ H₁, ∀ g ∈ H₂,
    ⟪ContinuousMap.toLp 2 μ 𝕜 f, ContinuousMap.toLp 2 μ 𝕜 g⟫_𝕜 = 0

/-- `L²(μ)`-orthogonality of subspaces of `C(X, 𝕜)` is symmetric. -/
theorem isL2Orthogonal_symm {X 𝕜 : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] [RCLike 𝕜]
    {H₁ H₂ : Submodule 𝕜 C(X, 𝕜)} (h : IsL2Orthogonal μ H₁ H₂) :
    IsL2Orthogonal μ H₂ H₁ := by
  intro g hg f hf
  rw [← inner_conj_symm, h f hf g hg, map_zero]

@[simp]
theorem isL2Orthogonal_bot_left {X 𝕜 : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] [RCLike 𝕜]
    (H : Submodule 𝕜 C(X, 𝕜)) :
    IsL2Orthogonal μ ⊥ H := by
  intro f hf g _
  rw [Submodule.mem_bot] at hf
  simp [hf]

@[simp]
theorem isL2Orthogonal_bot_right {X 𝕜 : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] [RCLike 𝕜]
    (H : Submodule 𝕜 C(X, 𝕜)) :
    IsL2Orthogonal μ H ⊥ :=
  isL2Orthogonal_symm μ (isL2Orthogonal_bot_left μ H)

/-- For an open-positive finite Borel measure `μ`, any two `L²(μ)`-orthogonal subspaces of
`C(X, 𝕜)` are disjoint. -/
theorem disjoint_of_isL2Orthogonal {X 𝕜 : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    [RCLike 𝕜] {H₁ H₂ : Submodule 𝕜 C(X, 𝕜)} (h : IsL2Orthogonal μ H₁ H₂) :
    Disjoint H₁ H₂ := by
  rw [Submodule.disjoint_def]
  intro f hf₁ hf₂
  have hinner : ⟪ContinuousMap.toLp 2 μ 𝕜 f, ContinuousMap.toLp 2 μ 𝕜 f⟫_𝕜 = 0 :=
    h f hf₁ f hf₂
  have htoLp : ContinuousMap.toLp 2 μ 𝕜 f = ContinuousMap.toLp 2 μ 𝕜 (0 : C(X, 𝕜)) := by
    rw [map_zero]
    exact inner_self_eq_zero.mp hinner
  exact ContinuousMap.toLp_injective (p := 2) (μ := μ) (𝕜 := 𝕜) htoLp

end MinimalAndOrthogonal

section Witnesses

/-- The monomial character `z ↦ (z : ℂ) ^ n` as a continuous map `Circle → ℂ`. -/
@[expose] def circlePowMap (n : ℕ) : C(Circle, ℂ) where
  toFun z := (z : ℂ) ^ n
  continuous_toFun := by fun_prop

@[simp]
theorem circlePowMap_apply (n : ℕ) (z : Circle) : circlePowMap n z = (z : ℂ) ^ n := rfl

theorem circlePowMap_ne_zero (n : ℕ) : circlePowMap n ≠ 0 := by
  intro h
  have h1 : circlePowMap n 1 = (0 : C(Circle, ℂ)) 1 :=
    congr_arg (fun f : C(Circle, ℂ) ↦ f 1) h
  simp [circlePowMap] at h1

theorem isActionInvariant_span_circlePowMap (n : ℕ) :
    IsActionInvariant Circle (ℂ ∙ circlePowMap n) := by
  intro w f hf
  rw [Submodule.mem_span_singleton] at hf ⊢
  rcases hf with ⟨c, rfl⟩
  refine ⟨c * (w : ℂ) ^ n, ?_⟩
  ext z
  simp [circlePowMap, mul_pow]
  ring

theorem isClosed_span_circlePowMap (n : ℕ) :
    IsClosed ((ℂ ∙ circlePowMap n : Submodule ℂ C(Circle, ℂ)) : Set C(Circle, ℂ)) :=
  Submodule.isClosed_of_finiteDimensional _

theorem isClosed_l2Submodule_span_circlePowMap (n : ℕ) :
    IsClosed (l2Submodule (homogeneousMeasure Circle Circle) (ℂ ∙ circlePowMap n) :
      Set (Lp ℂ 2 (homogeneousMeasure Circle Circle))) :=
  isClosed_l2Submodule_of_finiteDimensional (homogeneousMeasure Circle Circle) _

/-- Positive infinite compact witness: on `Circle` acting on itself by multiplication, the
one-dimensional subspace spanned by `z ↦ (z : ℂ) ^ n` is minimal, closed, and
`Circle`-invariant. -/
theorem isMinimalActionInvariant_span_circlePowMap (n : ℕ) :
    IsMinimalActionInvariant Circle (ℂ ∙ circlePowMap n) :=
  isMinimalActionInvariant_of_finrank_eq_one Circle
    (isActionInvariant_span_circlePowMap n)
    (finrank_span_singleton (circlePowMap_ne_zero n))

/-- On `Circle`, the reproducing kernel of the one-dimensional `Circle`-invariant subspace spanned
by `circlePowMap n` has strictly positive diagonal at every point `z : Circle`. -/
theorem kerAt_diag_re_pos_span_circlePowMap (n : ℕ) (z : Circle)
    [IsClosed ((ℂ ∙ circlePowMap n : Submodule ℂ C(Circle, ℂ)) : Set C(Circle, ℂ))]
    [IsClosed (l2Submodule (homogeneousMeasure Circle Circle) (ℂ ∙ circlePowMap n) :
      Set (Lp ℂ 2 (homogeneousMeasure Circle Circle)))] :
    0 < ((kerAt (homogeneousMeasure Circle Circle) (ℂ ∙ circlePowMap n) z :
      Circle → ℂ) z).re := by
  have : Nontrivial (ℂ ∙ circlePowMap n) :=
    ⟨⟨⟨circlePowMap n, Submodule.mem_span_singleton_self _⟩, 0,
      fun h ↦ circlePowMap_ne_zero n (congr_arg Subtype.val h)⟩⟩
  exact kerAt_diag_re_pos (ℂ ∙ circlePowMap n) (isActionInvariant_span_circlePowMap n) z

/-- Positive one-point witness: on `Unit` acting on itself, `⊤ ≤ C(Unit, 𝕜)` is a minimal closed
`Unit`-invariant subspace for every `[RCLike 𝕜]`. -/
theorem isMinimalActionInvariant_top_unit {𝕜 : Type*} [RCLike 𝕜] :
    IsMinimalActionInvariant Unit (⊤ : Submodule 𝕜 C(Unit, 𝕜)) := by
  have he1 : (1 : C(Unit, 𝕜)) ≠ 0 := by
    intro h
    have h0 : (1 : C(Unit, 𝕜)) () = (0 : C(Unit, 𝕜)) () :=
      congr_arg (fun f : C(Unit, 𝕜) ↦ f ()) h
    simp at h0
  have htop_eq : (⊤ : Submodule 𝕜 C(Unit, 𝕜)) = 𝕜 ∙ (1 : C(Unit, 𝕜)) := by
    apply le_antisymm
    · intro f _
      rw [Submodule.mem_span_singleton]
      refine ⟨f (), ?_⟩
      ext ⟨⟩
      simp
    · exact le_top
  rw [htop_eq]
  exact isMinimalActionInvariant_of_finrank_eq_one Unit
    (by rw [← htop_eq]; exact isActionInvariant_top Unit)
    (finrank_span_singleton he1)

/-! ### Unconditional non-vacuity checks -/

-- Non-vacuity witness on the infinite compact group `Circle`:
example :
    IsMinimalActionInvariant Circle (ℂ ∙ circlePowMap 2) ∧
    IsClosed (l2Submodule (homogeneousMeasure Circle Circle) (ℂ ∙ circlePowMap 2) :
      Set (Lp ℂ 2 (homogeneousMeasure Circle Circle))) ∧
    Nontrivial (l2Submodule (homogeneousMeasure Circle Circle) (ℂ ∙ circlePowMap 2)) := by
  have : Nontrivial (ℂ ∙ circlePowMap 2) :=
    ⟨⟨⟨circlePowMap 2, Submodule.mem_span_singleton_self _⟩, 0,
      fun h ↦ circlePowMap_ne_zero 2 (congr_arg Subtype.val h)⟩⟩
  have hclo : IsClosed ((ℂ ∙ circlePowMap 2 : Submodule ℂ C(Circle, ℂ)) : Set C(Circle, ℂ)) :=
    isClosed_span_circlePowMap 2
  have hl2 : IsClosed (l2Submodule (homogeneousMeasure Circle Circle) (ℂ ∙ circlePowMap 2) :
      Set (Lp ℂ 2 (homogeneousMeasure Circle Circle))) :=
    isClosed_l2Submodule_span_circlePowMap 2
  have _hpos : 0 < ((kerAt (homogeneousMeasure Circle Circle) (ℂ ∙ circlePowMap 2) 1 :
      Circle → ℂ) 1).re :=
    kerAt_diag_re_pos_span_circlePowMap 2 1
  exact ⟨isMinimalActionInvariant_span_circlePowMap 2, hl2,
    nontrivial_l2Submodule_of_nontrivial (homogeneousMeasure Circle Circle) _⟩

-- Non-vacuity witness on the finite non-abelian group `DihedralGroup 4`:
example : ¬ IsMulCommutative (DihedralGroup 4) := by
  let _ : TopologicalSpace (DihedralGroup 4) := ⊥
  let _ : DiscreteTopology (DihedralGroup 4) := ⟨rfl⟩
  let _ : IsTopologicalGroup (DihedralGroup 4) :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  let _ : MeasurableSpace (DihedralGroup 4) := borel (DihedralGroup 4)
  have : BorelSpace (DihedralGroup 4) := ⟨rfl⟩
  let μ := homogeneousMeasure (DihedralGroup 4) (DihedralGroup 4)
  have : IsClosed ((⊤ : Submodule ℂ C(DihedralGroup 4, ℂ)) : Set C(DihedralGroup 4, ℂ)) :=
    isClosed_univ
  have : IsClosed (l2Submodule μ (⊤ : Submodule ℂ C(DihedralGroup 4, ℂ)) : Set (Lp ℂ 2 μ)) :=
    isClosed_top_l2Submodule_of_discrete μ
  have _hnt : Nontrivial (l2Submodule μ (⊤ : Submodule ℂ C(DihedralGroup 4, ℂ))) :=
    nontrivial_l2Submodule_top μ
  have : Nontrivial (⊤ : Submodule ℂ C(DihedralGroup 4, ℂ)) :=
    ⟨⟨⟨1, trivial⟩, ⟨0, trivial⟩, fun h ↦ by
      have h0 : (1 : C(DihedralGroup 4, ℂ)) 1 = (0 : C(DihedralGroup 4, ℂ)) 1 :=
        congr_arg (fun f : (⊤ : Submodule ℂ C(DihedralGroup 4, ℂ)) ↦
          (f : C(DihedralGroup 4, ℂ)) 1) h
      simp at h0⟩⟩
  have _hpos : 0 < ((kerAt μ (⊤ : Submodule ℂ C(DihedralGroup 4, ℂ)) 1 :
      DihedralGroup 4 → ℂ) 1).re :=
    kerAt_diag_re_pos (⊤ : Submodule ℂ C(DihedralGroup 4, ℂ))
      (isActionInvariant_top (DihedralGroup 4)) 1
  exact (homogeneousMeasure_dihedral_four_singleton (1 : DihedralGroup 4)).1

end Witnesses

end PaperLib.Analysis.ReproducingKernel
