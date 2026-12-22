/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Calculus.Gateaux
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# TVS and Weak-Completion Differentiability

This module develops directional, Gâteaux, basis-partial, and Fréchet differentiability for maps
valued in general topological vector spaces `F` and in the weak-star algebraic dual
`WeakBilin (LinearMap.id : Module.Dual 𝕜 (StrongDual 𝕜 E) →ₗ[𝕜] StrongDual 𝕜 E →ₗ[𝕜] 𝕜)` of the
continuous dual of a topological vector space `E`, formalizing Kruse's differentiability framework
and equivalence criteria for vector-valued functions.

## Main declarations

- **TVS slope and directional / Gâteaux / partial differentiability**:
  - `hasDerivAtFilter_iff_tendsto_slope_tvs`, `hasDerivWithinAt_iff_tendsto_slope_tvs`,
    `hasDerivAt_iff_tendsto_slope_tvs`, `hasDerivAt_iff_tendsto_inv_smul_sub_tvs`:
    characterization of one-dimensional TVS derivatives as limits of difference quotients.
  - `HasTVSDirDerivWithinAt`, `HasTVSDirDerivAt`, `TVSDirDifferentiableWithinAt`,
    `TVSDirDifferentiableAt`, `tvsDirDerivWithin`, `tvsDirDeriv`: directional derivatives into an
    arbitrary topological vector space `F`.
  - `HasTVSGateauxDerivWithinAt`, `HasTVSGateauxDerivAt`, `TVSGateauxDifferentiableWithinAt`,
    `TVSGateauxDifferentiableAt`, `tvsGateauxDerivWithin`, `tvsGateauxDeriv`: continuous linear
    Gâteaux derivatives into `F` and compatibility with `HasFDerivAt` and `HasGateauxDerivAt`.
  - `HasBasisPartialDerivAt`, `BasisPartialDifferentiableOn`, `basisPartialDeriv`,
    `ContDiffBasisPartialOn`: partial derivatives along a basis `b : Module.Basis ι 𝕜 D`.
- **Calculus in `WeakBilin B` and weak-completion differentiability**:
  - `WeakBilin.evalCLM`, `WeakBilin.isLittleOTVS_iff_forall_eval`,
    `WeakBilin.hasFDerivAtFilter_iff_forall_eval`, `WeakBilin.hasFDerivWithinAt_iff_forall_eval`,
    `WeakBilin.hasFDerivAt_iff_forall_eval`, `WeakBilin.hasDerivAt_iff_forall_eval`,
    `WeakBilin.hasTVSDirDerivAt_iff_forall_eval`, `WeakBilin.hasTVSGateauxDerivAt_iff_forall_eval`,
    `WeakBilin.continuousAt_iff_forall_eval`, `WeakBilin.continuousOn_iff_forall_eval`.
  - `toWeakBidual`: canonical continuous linear map from `E` into the weak-star algebraic dual of
    `StrongDual 𝕜 E`.
  - `HasWeakBidualFDerivAt`, `WeakBidualDifferentiableAt`, `WeakBidualDifferentiableOn`,
    `WeakBidualC1On`, `HasWeakBidualGateauxDerivAt`, `WeakBidualGateauxDifferentiableOn`,
    `ScalarlyDifferentiableAt`, `ScalarlyDifferentiableOn`, `ScalarlyContDiffOn`,
    `ScalarlyPartialContDiffOn`.
- **Equivalence theorems and separating counterexamples**:
  - `differentiableAt_toWeakBidual_iff_scalarlyDifferentiableAt`,
    `differentiableOn_toWeakBidual_iff_scalarlyDifferentiableOn`: equivalence of weak-completion
    Fréchet differentiability and scalar Fréchet differentiability on finite-dimensional domains.
  - `hasStrictFDerivAt_of_basisPartialDeriv_continuousAt`,
    `hasFDerivAt_of_basisPartialDeriv_continuousAt`,
    `contDiffOn_one_iff_contDiffBasisPartialOn`: equivalence of `C¹` regularity and existence of
    continuous basis-partial derivatives over `ℝ` or `ℂ` (`[RCLike 𝕜]`).
  - `scalarlyContDiffOn_one_iff_scalarlyPartialContDiffOn`,
    `weakBidualC1On_iff_scalarlyContDiffOn_one`,
    `weakBidualC1On_iff_scalarlyPartialContDiffOn`: equivalence of weak-completion `C¹`
    differentiability, scalar `C¹` regularity, and continuous scalar partial derivatives without
    assuming prior continuity of `f`.
  - `complex_scalarlyContDiffOn_iff_weakBidualGateauxDifferentiableOn`: automatic `C^∞` / analytic
    upgrade in one complex dimension (`D = ℂ`).
  - `discontinuousParabolicIndicator`,
    `hasTVSDirDerivAt_discontinuousParabolicIndicator_zero`,
    `hasTVSGateauxDerivAt_discontinuousParabolicIndicator_zero`,
    `not_continuousAt_discontinuousParabolicIndicator_zero`,
    `hasGateauxDerivAt_conjCLE_real`, `not_hasTVSGateauxDerivAt_conjCLE_complex`,
    `not_differentiableAt_conjCLE_complex`: separating counterexamples for Gâteaux vs. Fréchet,
    `ℝ`- vs. `ℂ`-differentiability, and non-continuity under Gâteaux differentiability.

## Source correspondence

- Kruse, *Vector-valued functions of bounded type*, Definition 3.1 and Lemma 3.4 (Section C.5.1,
  Definition C.5.1.8, Remarks C.5.1.10–C.5.1.11, and Lemma C.5.1.12).
-/

@[expose] public section

open Filter Asymptotics Set Metric ContinuousLinearMap Topology
open scoped ContDiff NNReal ENNReal

noncomputable section

/-! ### Section 1: Difference-quotient characterizations in general topological vector spaces -/

section TVSSlope

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {F : Type*} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F]

/-- In an arbitrary topological vector space `F`, `HasDerivAtFilter f f' (L ×ˢ pure x)` is
equivalent to convergence of `slope f x` to `f'` along `L ⊓ 𝓟 {x}ᶜ`. -/
theorem hasDerivAtFilter_iff_tendsto_slope_tvs {f : 𝕜 → F} {f' : F} {x : 𝕜} {L : Filter 𝕜} :
    HasDerivAtFilter f f' (L ×ˢ pure x) ↔ Tendsto (slope f x) (L ⊓ 𝓟 {x}ᶜ) (𝓝 f') := by
  have h1 : HasDerivAtFilter f f' (L ×ˢ pure x) ↔
      (fun y ↦ f y - f x - (y - x) • f') =o[𝕜; L] (fun y ↦ y - x) := by
    simp [HasDerivAtFilter, hasFDerivAtFilter_iff_isLittleOTVS, Function.comp_def]
  have h2 : (fun y ↦ f y - f x - (y - x) • f') =o[𝕜; L] (fun y ↦ y - x) ↔
      Tendsto (fun y ↦ (y - x)⁻¹ • (f y - f x - (y - x) • f')) L (𝓝 0) := by
    refine isLittleOTVS_iff_tendsto_inv_smul ?_
    filter_upwards with y hy
    have hyx : y = x := sub_eq_zero.mp hy
    simp [hyx]
  rw [h1, h2]
  have h3 : Tendsto (fun y ↦ (y - x)⁻¹ • (f y - f x - (y - x) • f')) L (𝓝 0) ↔
      Tendsto (fun y ↦ (y - x)⁻¹ • (f y - f x - (y - x) • f')) (L ⊓ 𝓟 {x}ᶜ) (𝓝 0) :=
    (tendsto_inf_principal_nhds_iff_of_forall_eq (by simp)).symm
  rw [h3]
  have h4 : Tendsto (fun y ↦ (y - x)⁻¹ • (f y - f x - (y - x) • f')) (L ⊓ 𝓟 {x}ᶜ) (𝓝 0) ↔
      Tendsto (fun y ↦ slope f x y - f') (L ⊓ 𝓟 {x}ᶜ) (𝓝 0) := by
    refine tendsto_congr' ?_
    refine (EqOn.eventuallyEq fun y hy ↦ ?_).filter_mono inf_le_right
    rw [smul_sub, slope_def_module, inv_smul_smul₀ (sub_ne_zero.mpr hy) f']
  rw [h4, ← nhds_translation_sub f', tendsto_comap_iff]
  rfl

/-- `HasDerivWithinAt` in an arbitrary topological vector space `F` as a limit of `slope f x`. -/
theorem hasDerivWithinAt_iff_tendsto_slope_tvs {f : 𝕜 → F} {f' : F} {s : Set 𝕜} {x : 𝕜} :
    HasDerivWithinAt f f' s x ↔ Tendsto (slope f x) (𝓝[s \ {x}] x) (𝓝 f') := by
  simp only [HasDerivWithinAt, nhdsWithin, sdiff_eq, ← inf_assoc, inf_principal.symm]
  exact hasDerivAtFilter_iff_tendsto_slope_tvs

/-- `HasDerivAt` in an arbitrary topological vector space `F` as a limit of `slope f x`. -/
theorem hasDerivAt_iff_tendsto_slope_tvs {f : 𝕜 → F} {f' : F} {x : 𝕜} :
    HasDerivAt f f' x ↔ Tendsto (slope f x) (𝓝[≠] x) (𝓝 f') :=
  hasDerivAtFilter_iff_tendsto_slope_tvs

/-- Difference-quotient characterization of `HasDerivAt` at `x` in an arbitrary topological vector
space `F`. -/
theorem hasDerivAt_iff_tendsto_inv_smul_sub_tvs {f : 𝕜 → F} {f' : F} {x : 𝕜} :
    HasDerivAt f f' x ↔ Tendsto (fun t : 𝕜 ↦ t⁻¹ • (f (x + t) - f x)) (𝓝[≠] 0) (𝓝 f') := by
  have hnhds : 𝓝[≠] x = Filter.map (fun t ↦ x + t) (𝓝[≠] 0) := by simp
  simp [hasDerivAt_iff_tendsto_slope_tvs, hnhds, -map_add_left_nhdsNE, slope, Function.comp_def]

end TVSSlope

/-! ### Section 2: TVS directional, Gâteaux, and basis-partial derivatives -/

section TVSDirectionalAndGateaux

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {D : Type*} [AddCommGroup D] [Module 𝕜 D]
variable {F : Type*} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

section Defs

variable [ContinuousSMul 𝕜 F]

variable (𝕜) in
/-- `f : D → F` has TVS directional derivative `f' : F` within `s` at `x` along direction `v` if
the slice `t ↦ f (x + t • v)` has `𝕜`-derivative `f'` within `{t | x + t • v ∈ s}` at `0`. -/
def HasTVSDirDerivWithinAt (f : D → F) (f' : F) (s : Set D) (x v : D) : Prop :=
  HasDerivWithinAt (fun t : 𝕜 ↦ f (x + t • v)) f' ((fun t : 𝕜 ↦ x + t • v) ⁻¹' s) 0

variable (𝕜) in
/-- `f : D → F` has TVS directional derivative `f' : F` at `x` along direction `v` if the slice
`t ↦ f (x + t • v)` has `𝕜`-derivative `f'` at `0`. -/
def HasTVSDirDerivAt (f : D → F) (f' : F) (x v : D) : Prop :=
  HasDerivAt (fun t : 𝕜 ↦ f (x + t • v)) f' 0

variable (𝕜) in
/-- `f : D → F` is directionally differentiable within `s` at `x` along `v` over `𝕜`. -/
def TVSDirDifferentiableWithinAt (f : D → F) (s : Set D) (x v : D) : Prop :=
  DifferentiableWithinAt 𝕜 (fun t : 𝕜 ↦ f (x + t • v)) ((fun t : 𝕜 ↦ x + t • v) ⁻¹' s) 0

variable (𝕜) in
/-- `f : D → F` is directionally differentiable at `x` along `v` over `𝕜`. -/
def TVSDirDifferentiableAt (f : D → F) (x v : D) : Prop :=
  DifferentiableAt 𝕜 (fun t : 𝕜 ↦ f (x + t • v)) 0

end Defs

variable (𝕜) in
/-- Totalized TVS directional derivative of `f` within `s` at `x` along `v`, returning `0` when the
slice is not differentiable within `{t | x + t • v ∈ s}` at `0`. -/
def tvsDirDerivWithin (f : D → F) (s : Set D) (x v : D) : F :=
  derivWithin (fun t : 𝕜 ↦ f (x + t • v)) ((fun t : 𝕜 ↦ x + t • v) ⁻¹' s) 0

variable (𝕜) in
/-- Totalized TVS directional derivative of `f` at `x` along `v`, returning `0` when the slice
`t ↦ f (x + t • v)` is not differentiable at `0`. -/
def tvsDirDeriv (f : D → F) (x v : D) : F :=
  deriv (fun t : 𝕜 ↦ f (x + t • v)) 0

section BasicAPINoSMul

variable {f : D → F} {s : Set D} {x v : D}

@[simp]
theorem tvsDirDifferentiableWithinAt_univ :
    TVSDirDifferentiableWithinAt 𝕜 f univ x v ↔ TVSDirDifferentiableAt 𝕜 f x v := by
  simp [TVSDirDifferentiableWithinAt, TVSDirDifferentiableAt, differentiableWithinAt_univ]

@[simp]
theorem tvsDirDerivWithin_univ : tvsDirDerivWithin 𝕜 f univ x v = tvsDirDeriv 𝕜 f x v := by
  simp [tvsDirDerivWithin, tvsDirDeriv, derivWithin_univ]

end BasicAPINoSMul

section BasicAPI

variable [ContinuousSMul 𝕜 F]
variable {f : D → F} {f' f₀' f₁' : F} {s t : Set D} {x v : D}

@[simp]
theorem hasTVSDirDerivWithinAt_univ :
    HasTVSDirDerivWithinAt 𝕜 f f' univ x v ↔ HasTVSDirDerivAt 𝕜 f f' x v := by
  simp [HasTVSDirDerivWithinAt, HasTVSDirDerivAt, HasDerivWithinAt, HasDerivAt]

/-- Monotonicity of `HasTVSDirDerivWithinAt` in the domain set. -/
theorem HasTVSDirDerivWithinAt.mono (h : HasTVSDirDerivWithinAt 𝕜 f f' t x v) (hst : s ⊆ t) :
    HasTVSDirDerivWithinAt 𝕜 f f' s x v :=
  HasFDerivWithinAt.mono h (preimage_mono hst)

/-- Every unrestricted TVS directional derivative restricts to any subset `s`. -/
theorem HasTVSDirDerivAt.hasTVSDirDerivWithinAt (h : HasTVSDirDerivAt 𝕜 f f' x v) (s : Set D) :
    HasTVSDirDerivWithinAt 𝕜 f f' s x v :=
  HasFDerivAt.hasFDerivWithinAt h

/-- `HasTVSDirDerivAt` witnesses `TVSDirDifferentiableAt`. -/
theorem HasTVSDirDerivAt.tvsDirDifferentiableAt (h : HasTVSDirDerivAt 𝕜 f f' x v) :
    TVSDirDifferentiableAt 𝕜 f x v :=
  HasFDerivAt.differentiableAt h

/-- If `f` is TVS-directionally differentiable at `x` along `v`, then `tvsDirDeriv 𝕜 f x v` is a
valid directional derivative. -/
theorem TVSDirDifferentiableAt.hasTVSDirDerivAt (h : TVSDirDifferentiableAt 𝕜 f x v) :
    HasTVSDirDerivAt 𝕜 f (tvsDirDeriv 𝕜 f x v) x v :=
  DifferentiableAt.hasDerivAt h

/-- Difference-quotient characterization of `HasTVSDirDerivAt` in an arbitrary topological vector
space `F`. -/
theorem hasTVSDirDerivAt_iff_tendsto_inv_smul_sub [IsTopologicalAddGroup F] :
    HasTVSDirDerivAt 𝕜 f f' x v ↔
      Tendsto (fun t : 𝕜 ↦ t⁻¹ • (f (x + t • v) - f x)) (𝓝[≠] 0) (𝓝 f') := by
  simpa [HasTVSDirDerivAt] using
    (hasDerivAt_iff_tendsto_inv_smul_sub_tvs (f := fun t : 𝕜 ↦ f (x + t • v)) (f' := f') (x := 0))

/-- Uniqueness of the TVS directional derivative in a Hausdorff topological vector space. -/
theorem HasTVSDirDerivAt.unique [ContinuousAdd F] [T2Space F]
    (h₀ : HasTVSDirDerivAt 𝕜 f f₀' x v) (h₁ : HasTVSDirDerivAt 𝕜 f f₁' x v) : f₀' = f₁' :=
  toSpanSingleton_inj.mp (HasFDerivAt.unique h₀ h₁)

/-- In a Hausdorff topological vector space, `HasTVSDirDerivAt` determines `tvsDirDeriv`. -/
theorem HasTVSDirDerivAt.tvsDirDeriv [ContinuousAdd F] [T2Space F]
    (h : HasTVSDirDerivAt 𝕜 f f' x v) : tvsDirDeriv 𝕜 f x v = f' :=
  h.tvsDirDifferentiableAt.hasTVSDirDerivAt.unique h

/-- Along an open set `Ω` in a topological vector space `D`, `HasTVSDirDerivWithinAt` at `x ∈ Ω`
coincides with `HasTVSDirDerivAt`. -/
theorem hasTVSDirDerivWithinAt_of_isOpen [TopologicalSpace D] [ContinuousAdd D]
    [ContinuousSMul 𝕜 D] (hΩ : IsOpen s) (hx : x ∈ s) :
    HasTVSDirDerivWithinAt 𝕜 f f' s x v ↔ HasTVSDirDerivAt 𝕜 f f' x v := by
  have hmem : (fun t : 𝕜 ↦ x + t • v) ⁻¹' s ∈ 𝓝 (0 : 𝕜) := by
    refine ContinuousAt.preimage_mem_nhds ?_ (by simpa using hΩ.mem_nhds hx)
    fun_prop
  exact hasFDerivWithinAt_of_mem_nhds hmem

/-- Post-composition of a TVS directional derivative with a continuous linear map. -/
theorem ContinuousLinearMap.comp_hasTVSDirDerivAt {G : Type*} [AddCommGroup G] [Module 𝕜 G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [ContinuousSMul 𝕜 G] [IsTopologicalAddGroup F]
    (L : F →L[𝕜] G) (hf : HasTVSDirDerivAt 𝕜 f f' x v) :
    HasTVSDirDerivAt 𝕜 (fun y ↦ L (f y)) (L f') x v := by
  rw [hasTVSDirDerivAt_iff_tendsto_inv_smul_sub] at hf ⊢
  have hL := (L.continuous.tendsto f').comp hf
  refine hL.congr fun t ↦ ?_
  simp [map_smul, map_sub]

end BasicAPI

section NormedCompatibility

/-- For a normed codomain `F₀`, `HasTVSDirDerivWithinAt` coincides with Mathlib's
`HasLineDerivWithinAt`. -/
@[simp]
theorem hasTVSDirDerivWithinAt_iff_hasLineDerivWithinAt {F₀ : Type*} [NormedAddCommGroup F₀]
    [NormedSpace 𝕜 F₀] {f : D → F₀} {f' : F₀} {s : Set D} {x v : D} :
    HasTVSDirDerivWithinAt 𝕜 f f' s x v ↔ HasLineDerivWithinAt 𝕜 f f' s x v :=
  Iff.rfl

/-- For a normed codomain `F₀`, `HasTVSDirDerivAt` coincides with Mathlib's `HasLineDerivAt`. -/
@[simp]
theorem hasTVSDirDerivAt_iff_hasLineDerivAt {F₀ : Type*} [NormedAddCommGroup F₀]
    [NormedSpace 𝕜 F₀] {f : D → F₀} {f' : F₀} {x v : D} :
    HasTVSDirDerivAt 𝕜 f f' x v ↔ HasLineDerivAt 𝕜 f f' x v :=
  Iff.rfl

/-- For a normed codomain `F₀`, `tvsDirDeriv` coincides with Mathlib's `lineDeriv`. -/
@[simp]
theorem tvsDirDeriv_eq_lineDeriv {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace 𝕜 F₀]
    (f : D → F₀) (x v : D) : tvsDirDeriv 𝕜 f x v = lineDeriv 𝕜 f x v :=
  rfl

end NormedCompatibility

section TVSGateaux

variable [TopologicalSpace D] [ContinuousSMul 𝕜 F]

/-- `f : D → F` has TVS Gâteaux derivative `f' : D →L[𝕜] F` within `s` at `x` if `f` has TVS
directional derivative `f' v` within `s` at `x` along every direction `v : D`. -/
def HasTVSGateauxDerivWithinAt (f : D → F) (f' : D →L[𝕜] F) (s : Set D) (x : D) : Prop :=
  ∀ v : D, HasTVSDirDerivWithinAt 𝕜 f (f' v) s x v

/-- `f : D → F` has TVS Gâteaux derivative `f' : D →L[𝕜] F` at `x` if `f` has TVS directional
derivative `f' v` at `x` along every direction `v : D`. -/
def HasTVSGateauxDerivAt (f : D → F) (f' : D →L[𝕜] F) (x : D) : Prop :=
  ∀ v : D, HasTVSDirDerivAt 𝕜 f (f' v) x v

variable (𝕜) in
/-- `f : D → F` is TVS Gâteaux differentiable within `s` at `x` over `𝕜`. -/
def TVSGateauxDifferentiableWithinAt (f : D → F) (s : Set D) (x : D) : Prop :=
  ∃ f' : D →L[𝕜] F, HasTVSGateauxDerivWithinAt f f' s x

variable (𝕜) in
/-- `f : D → F` is TVS Gâteaux differentiable at `x` over `𝕜`. -/
def TVSGateauxDifferentiableAt (f : D → F) (x : D) : Prop :=
  ∃ f' : D →L[𝕜] F, HasTVSGateauxDerivAt f f' x

variable (𝕜) in
/-- `f : D → F` is TVS Gâteaux differentiable on `s` over `𝕜`. -/
def TVSGateauxDifferentiableOn (f : D → F) (s : Set D) : Prop :=
  ∀ x ∈ s, TVSGateauxDifferentiableWithinAt 𝕜 f s x

variable (𝕜) in
/-- Totalized TVS Gâteaux derivative within `s` at `x`, returning `0` if `f` is not TVS Gâteaux
differentiable within `s` at `x`. -/
def tvsGateauxDerivWithin (f : D → F) (s : Set D) (x : D) : D →L[𝕜] F := by
  classical exact if h : TVSGateauxDifferentiableWithinAt 𝕜 f s x then h.choose else 0

variable (𝕜) in
/-- Totalized TVS Gâteaux derivative at `x`, returning `0` if `f` is not TVS Gâteaux differentiable
at `x`. -/
def tvsGateauxDeriv (f : D → F) (x : D) : D →L[𝕜] F := by
  classical exact if h : TVSGateauxDifferentiableAt 𝕜 f x then h.choose else 0

@[simp]
theorem hasTVSGateauxDerivWithinAt_univ {f : D → F} {f' : D →L[𝕜] F} {x : D} :
    HasTVSGateauxDerivWithinAt f f' univ x ↔ HasTVSGateauxDerivAt f f' x := by
  simp [HasTVSGateauxDerivWithinAt, HasTVSGateauxDerivAt]

/-- Uniqueness of the TVS Gâteaux derivative in a Hausdorff topological vector space. -/
theorem HasTVSGateauxDerivAt.unique [ContinuousAdd F] [T2Space F] {f : D → F}
    {f₀' f₁' : D →L[𝕜] F} {x : D} (h₀ : HasTVSGateauxDerivAt f f₀' x)
    (h₁ : HasTVSGateauxDerivAt f f₁' x) : f₀' = f₁' := by
  ext v
  exact (h₀ v).unique (h₁ v)

/-- If `f` is TVS Gâteaux differentiable at `x`, then `tvsGateauxDeriv 𝕜 f x` is its TVS Gâteaux
derivative. -/
theorem TVSGateauxDifferentiableAt.hasTVSGateauxDerivAt {f : D → F} {x : D}
    (h : TVSGateauxDifferentiableAt 𝕜 f x) :
    HasTVSGateauxDerivAt f (tvsGateauxDeriv 𝕜 f x) x := by
  classical
  dsimp [tvsGateauxDeriv]
  rw [dite_eq_left]
  exact h.choose_spec

/-- In a Hausdorff topological vector space, `HasTVSGateauxDerivAt f f' x` implies
`tvsGateauxDeriv 𝕜 f x = f'`. -/
theorem HasTVSGateauxDerivAt.tvsGateauxDeriv [ContinuousAdd F] [T2Space F] {f : D → F}
    {f' : D →L[𝕜] F} {x : D} (h : HasTVSGateauxDerivAt f f' x) :
    tvsGateauxDeriv 𝕜 f x = f' :=
  TVSGateauxDifferentiableAt.hasTVSGateauxDerivAt ⟨f', h⟩ |>.unique h

/-- On an open set `Ω` in a topological vector space `D`, `HasTVSGateauxDerivWithinAt` at `x ∈ Ω`
coincides with `HasTVSGateauxDerivAt`. -/
theorem hasTVSGateauxDerivWithinAt_of_isOpen [ContinuousAdd D] [ContinuousSMul 𝕜 D]
    {f : D → F} {f' : D →L[𝕜] F} {Ω : Set D} {x : D} (hΩ : IsOpen Ω) (hx : x ∈ Ω) :
    HasTVSGateauxDerivWithinAt f f' Ω x ↔ HasTVSGateauxDerivAt f f' x :=
  forall_congr' fun _ ↦ hasTVSDirDerivWithinAt_of_isOpen hΩ hx

/-- Post-composition of a TVS Gâteaux derivative with a continuous linear map. -/
theorem ContinuousLinearMap.comp_hasTVSGateauxDerivAt {G : Type*} [AddCommGroup G] [Module 𝕜 G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [ContinuousSMul 𝕜 G] [IsTopologicalAddGroup F]
    (L : F →L[𝕜] G) {f : D → F} {f' : D →L[𝕜] F} {x : D} (hf : HasTVSGateauxDerivAt f f' x) :
    HasTVSGateauxDerivAt (fun y ↦ L (f y)) (L.comp f') x :=
  fun v ↦ L.comp_hasTVSDirDerivAt (hf v)

end TVSGateaux

section TVSGateauxNormed

/-- On a seminormed domain and normed codomain, `HasTVSGateauxDerivAt` coincides with
`HasGateauxDerivAt`. -/
@[simp]
theorem hasTVSGateauxDerivAt_iff_hasGateauxDerivAt {E₀ F₀ : Type*} [SeminormedAddCommGroup E₀]
    [NormedSpace 𝕜 E₀] [NormedAddCommGroup F₀] [NormedSpace 𝕜 F₀] {f : E₀ → F₀}
    {f' : E₀ →L[𝕜] F₀} {x : E₀} :
    HasTVSGateauxDerivAt f f' x ↔ HasGateauxDerivAt f f' x :=
  Iff.rfl

/-- Every Fréchet derivative from a normed space `E₀` into an arbitrary topological vector space `F`
induces a TVS Gâteaux derivative. -/
theorem HasFDerivWithinAt.hasTVSGateauxDerivWithinAt {E₀ : Type*} [NormedAddCommGroup E₀]
    [NormedSpace 𝕜 E₀] [ContinuousAdd F] [ContinuousSMul 𝕜 F] {f : E₀ → F} {f' : E₀ →L[𝕜] F}
    {s : Set E₀} {x : E₀} (hf : HasFDerivWithinAt f f' s x) :
    HasTVSGateauxDerivWithinAt f f' s x := by
  intro v
  have hline : HasFDerivWithinAt (fun t : 𝕜 ↦ x + t • v) (toSpanSingleton 𝕜 v)
      ((fun t : 𝕜 ↦ x + t • v) ⁻¹' s) 0 := by
    have hid : HasFDerivWithinAt (fun t : 𝕜 ↦ t • v) (toSpanSingleton 𝕜 v)
        ((fun t : 𝕜 ↦ x + t • v) ⁻¹' s) 0 := (toSpanSingleton 𝕜 v).hasFDerivWithinAt
    simpa [add_comm] using hid.add_const x
  have hcomp : HasFDerivWithinAt (f ∘ fun t : 𝕜 ↦ x + t • v)
      (f'.comp (toSpanSingleton 𝕜 v)) ((fun t : 𝕜 ↦ x + t • v) ⁻¹' s) 0 := by
    refine HasFDerivWithinAt.comp 0 ?_ hline (mapsTo_preimage _ s)
    simpa using hf
  simpa [HasTVSDirDerivWithinAt, hasFDerivWithinAt_iff_hasDerivWithinAt, Function.comp_def]
    using hcomp

/-- Every Fréchet derivative from a normed space `E₀` into an arbitrary topological vector space `F`
is a TVS Gâteaux derivative. -/
theorem HasFDerivAt.hasTVSGateauxDerivAt {E₀ : Type*} [NormedAddCommGroup E₀]
    [NormedSpace 𝕜 E₀] [ContinuousAdd F] [ContinuousSMul 𝕜 F] {f : E₀ → F} {f' : E₀ →L[𝕜] F}
    {x : E₀} (hf : HasFDerivAt f f' x) : HasTVSGateauxDerivAt f f' x :=
  hasTVSGateauxDerivWithinAt_univ.mp hf.hasFDerivWithinAt.hasTVSGateauxDerivWithinAt

end TVSGateauxNormed

section BasisPartialDeriv

variable {ι : Type*}

/-- `f : D → F` has basis-partial derivative `w : F` along basis vector `b i` at `x` if it admits
TVS directional derivative `w` at `x` along `b i`. -/
def HasBasisPartialDerivAt [ContinuousSMul 𝕜 F] (b : Module.Basis ι 𝕜 D) (f : D → F) (i : ι)
    (w : F) (x : D) : Prop :=
  HasTVSDirDerivAt 𝕜 f w x (b i)

/-- Totalized partial derivative of `f : D → F` along the `i`-th basis vector `b i` at `x`. -/
def basisPartialDeriv (b : Module.Basis ι 𝕜 D) (f : D → F) (i : ι) (x : D) : F :=
  tvsDirDeriv 𝕜 f x (b i)

/-- `f : D → F` is basis-partially differentiable on `Ω` along `b` if every partial derivative
along `b i` exists at every `x ∈ Ω`. -/
def BasisPartialDifferentiableOn (b : Module.Basis ι 𝕜 D) (f : D → F) (Ω : Set D) : Prop :=
  ∀ i : ι, ∀ x ∈ Ω, TVSDirDifferentiableAt 𝕜 f x (b i)

/-- `f : D → F` has continuous first-order partial derivatives on `Ω` along `b` if all partial
derivatives along `b` exist at every point of `Ω` and vary continuously on `Ω`. -/
def ContDiffBasisPartialOn [TopologicalSpace D] (b : Module.Basis ι 𝕜 D) (f : D → F)
    (Ω : Set D) : Prop :=
  BasisPartialDifferentiableOn b f Ω ∧ ∀ i : ι, ContinuousOn (basisPartialDeriv b f i) Ω

/-- In a Hausdorff topological vector space, `HasBasisPartialDerivAt` determines
`basisPartialDeriv`. -/
theorem HasBasisPartialDerivAt.basisPartialDeriv [ContinuousAdd F] [ContinuousSMul 𝕜 F] [T2Space F]
    {b : Module.Basis ι 𝕜 D} {f : D → F} {i : ι} {w : F} {x : D}
    (h : HasBasisPartialDerivAt b f i w x) : _root_.basisPartialDeriv b f i x = w :=
  HasTVSDirDerivAt.tvsDirDeriv h

/-- A Fréchet derivative `L : E₀ →L[𝕜] F` evaluates on `b i` to the `i`-th basis-partial
derivative. -/
theorem HasFDerivAt.hasBasisPartialDerivAt {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace 𝕜 E₀]
    [ContinuousAdd F] [ContinuousSMul 𝕜 F] (b : Module.Basis ι 𝕜 E₀) {f : E₀ → F}
    {L : E₀ →L[𝕜] F} {x : E₀} (hf : HasFDerivAt f L x) (i : ι) :
    HasBasisPartialDerivAt b f i (L (b i)) x :=
  hf.hasTVSGateauxDerivAt (b i)

end BasisPartialDeriv

end TVSDirectionalAndGateaux

/-! ### Section 3: Scalarization of calculus in `WeakBilin B` and weak-completion biduals -/

section WeakBilinCalculus

namespace WeakBilin

variable {𝕜 G H : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup G] [Module 𝕜 G] [AddCommGroup H] [Module 𝕜 H]
  (B : G →ₗ[𝕜] H →ₗ[𝕜] 𝕜)

/-- The evaluation functional `w ↦ B w y` as a continuous linear map `WeakBilin B →L[𝕜] 𝕜`. -/
def evalCLM (y : H) : WeakBilin B →L[𝕜] 𝕜 :=
  LinearMap.IsWeak.eval (WeakBilin.pairing B) y

@[simp]
theorem evalCLM_apply (y : H) (w : WeakBilin B) : evalCLM B y w = B w y :=
  rfl

/-- Canonical continuous linear map into the ambient product space `H → 𝕜`. -/
def toPiCLM : WeakBilin B →L[𝕜] (H → 𝕜) :=
  ContinuousLinearMap.pi (evalCLM B)

@[simp]
theorem toPiCLM_apply (w : WeakBilin B) (y : H) : toPiCLM B w y = B w y :=
  rfl

/-- Pointwise evaluation characterization of `IsLittleOTVS` for maps into `WeakBilin B`. -/
theorem isLittleOTVS_iff_forall_eval {α D₀ : Type*} [AddCommGroup D₀] [Module 𝕜 D₀]
    [TopologicalSpace D₀] {l : Filter α} {f : α → WeakBilin B} {g : α → D₀} :
    f =o[𝕜; l] g ↔ ∀ y : H, (fun a ↦ B (f a) y) =o[𝕜; l] g := by
  have hfun : (⇑(toPiCLM B) : WeakBilin B → H → 𝕜) = fun x y ↦ B x y := rfl
  have hInd : Topology.IsInducing (toPiCLM B) := ⟨by rw [hfun]; rfl⟩
  have hTheta : (toPiCLM B ∘ f) =Θ[𝕜; l] f := (toPiCLM B).isThetaTVS_comp hInd
  constructor
  · intro hf y
    exact (evalCLM B y).isBigOTVS_fun_comp.trans_isLittleOTVS hf
  · intro hy
    have hpi : (toPiCLM B ∘ f) =o[𝕜; l] g := isLittleOTVS_pi.mpr hy
    exact hTheta.symm.trans_isLittleOTVS hpi

/-- Scalarization of `HasFDerivAtFilter` for maps taking values in `WeakBilin B`. -/
theorem hasFDerivAtFilter_iff_forall_eval {D₀ : Type*} [AddCommGroup D₀] [Module 𝕜 D₀]
    [TopologicalSpace D₀] {g : D₀ → WeakBilin B} {L : D₀ →L[𝕜] WeakBilin B}
    {Flt : Filter (D₀ × D₀)} :
    HasFDerivAtFilter g L Flt ↔
      ∀ y : H, HasFDerivAtFilter (fun z ↦ B (g z) y) ((evalCLM B y).comp L) Flt := by
  simp only [hasFDerivAtFilter_iff_isLittleOTVS, isLittleOTVS_iff_forall_eval B]
  refine forall_congr' fun y ↦ isLittleOTVS_congr (Eventually.of_forall fun p ↦ ?_) EventuallyEq.rfl
  change evalCLM B y (g p.1 - g p.2 - L (p.1 - p.2)) =
    B (g p.1) y - B (g p.2) y - ((evalCLM B y).comp L) (p.1 - p.2)
  simp only [map_sub, evalCLM_apply, comp_apply]

/-- Scalarization of `HasFDerivWithinAt` for maps taking values in `WeakBilin B`. -/
theorem hasFDerivWithinAt_iff_forall_eval {D₀ : Type*} [AddCommGroup D₀] [Module 𝕜 D₀]
    [TopologicalSpace D₀] {g : D₀ → WeakBilin B} {L : D₀ →L[𝕜] WeakBilin B}
    {s : Set D₀} {x : D₀} :
    HasFDerivWithinAt g L s x ↔
      ∀ y : H, HasFDerivWithinAt (fun z ↦ B (g z) y) ((evalCLM B y).comp L) s x :=
  hasFDerivAtFilter_iff_forall_eval B

/-- Scalarization of `HasFDerivAt` for maps taking values in `WeakBilin B`. -/
theorem hasFDerivAt_iff_forall_eval {D₀ : Type*} [AddCommGroup D₀] [Module 𝕜 D₀]
    [TopologicalSpace D₀] {g : D₀ → WeakBilin B} {L : D₀ →L[𝕜] WeakBilin B} {x : D₀} :
    HasFDerivAt g L x ↔ ∀ y : H, HasFDerivAt (fun z ↦ B (g z) y) ((evalCLM B y).comp L) x :=
  hasFDerivAtFilter_iff_forall_eval B

/-- Scalarization of `HasDerivWithinAt` for curves taking values in `WeakBilin B`. -/
theorem hasDerivWithinAt_iff_forall_eval {γ : 𝕜 → WeakBilin B} {w : WeakBilin B}
    {s : Set 𝕜} {t₀ : 𝕜} :
    HasDerivWithinAt γ w s t₀ ↔ ∀ y : H, HasDerivWithinAt (fun t ↦ B (γ t) y) (B w y) s t₀ := by
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt, hasFDerivWithinAt_iff_forall_eval B]
  refine forall_congr' fun y ↦ ?_
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
  have heq : (evalCLM B y).comp (toSpanSingleton 𝕜 w) = toSpanSingleton 𝕜 (B w y) := by
    ext
    simp [toSpanSingleton_apply]
  rw [heq]

/-- Scalarization of `HasDerivAt` for curves taking values in `WeakBilin B`. -/
theorem hasDerivAt_iff_forall_eval {γ : 𝕜 → WeakBilin B} {w : WeakBilin B} {t₀ : 𝕜} :
    HasDerivAt γ w t₀ ↔ ∀ y : H, HasDerivAt (fun t ↦ B (γ t) y) (B w y) t₀ := by
  rw [hasDerivAt_iff_hasFDerivAt, hasFDerivAt_iff_forall_eval B]
  refine forall_congr' fun y ↦ ?_
  rw [hasDerivAt_iff_hasFDerivAt]
  have heq : (evalCLM B y).comp (toSpanSingleton 𝕜 w) = toSpanSingleton 𝕜 (B w y) := by
    ext
    simp [toSpanSingleton_apply]
  rw [heq]

/-- Scalarization of `HasTVSDirDerivAt` for maps taking values in `WeakBilin B`. -/
theorem hasTVSDirDerivAt_iff_forall_eval {D₀ : Type*} [AddCommGroup D₀] [Module 𝕜 D₀]
    {g : D₀ → WeakBilin B} {w : WeakBilin B} {x v : D₀} :
    HasTVSDirDerivAt 𝕜 g w x v ↔ ∀ y : H, HasTVSDirDerivAt 𝕜 (fun z ↦ B (g z) y) (B w y) x v :=
  hasDerivAt_iff_forall_eval B

/-- Scalarization of `HasTVSGateauxDerivAt` for maps taking values in `WeakBilin B`. -/
theorem hasTVSGateauxDerivAt_iff_forall_eval {D₀ : Type*} [AddCommGroup D₀] [Module 𝕜 D₀]
    [TopologicalSpace D₀] {g : D₀ → WeakBilin B} {L : D₀ →L[𝕜] WeakBilin B} {x : D₀} :
    HasTVSGateauxDerivAt g L x ↔
      ∀ y : H, HasTVSGateauxDerivAt (fun z ↦ B (g z) y) ((evalCLM B y).comp L) x := by
  simp only [HasTVSGateauxDerivAt, hasTVSDirDerivAt_iff_forall_eval B, comp_apply, evalCLM_apply]
  exact forall_comm

/-- Scalarization of `ContinuousAt` for maps into `WeakBilin B` when `B` is injective. -/
theorem continuousAt_iff_forall_eval {α : Type*} [TopologicalSpace α] {g : α → WeakBilin B}
    {x : α} (hB : Function.Injective B) :
    ContinuousAt g x ↔ ∀ y : H, ContinuousAt (fun z ↦ B (g z) y) x :=
  LinearMap.IsWeak.tendsto_iff_forall_eval_tendsto (B := WeakBilin.pairing B)
    (WeakBilin.pairing_injective hB)

/-- Scalarization of `ContinuousOn` for maps into `WeakBilin B` when `B` is injective. -/
theorem continuousOn_iff_forall_eval {α : Type*} [TopologicalSpace α] {g : α → WeakBilin B}
    {s : Set α} (hB : Function.Injective B) :
    ContinuousOn g s ↔ ∀ y : H, ContinuousOn (fun z ↦ B (g z) y) s := by
  simp only [ContinuousOn, ContinuousWithinAt,
    LinearMap.IsWeak.tendsto_iff_forall_eval_tendsto (WeakBilin.pairing_injective hB)]
  exact ⟨fun h y x hx ↦ h x hx y, fun h x hx y ↦ h y x hx⟩

/-- Scalarization of `Continuous` for maps into `WeakBilin B`. -/
theorem continuous_iff_forall_eval {α : Type*} [TopologicalSpace α] {g : α → WeakBilin B} :
    Continuous g ↔ ∀ y : H, Continuous (fun z ↦ B (g z) y) :=
  ⟨fun hg y ↦ (LinearMap.IsWeak.continuous_eval (WeakBilin.pairing B) y).comp hg,
    WeakBilin.continuous_of_continuous_eval B⟩

end WeakBilin

section WeakBidual

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {D : Type*} [NormedAddCommGroup D] [NormedSpace 𝕜 D]
variable {E : Type*} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

variable (𝕜 E) in
/-- Canonical pairing on the algebraic dual `Module.Dual 𝕜 (StrongDual 𝕜 E)` inducing the weak-star
topology `σ((E')^*, E')`. -/
def weakBidualPairing :
    Module.Dual 𝕜 (StrongDual 𝕜 E) →ₗ[𝕜] StrongDual 𝕜 E →ₗ[𝕜] 𝕜 :=
  LinearMap.id

/-- Pointwise evaluation of `weakBidualPairing`. -/
theorem injective_weakBidualPairing : Function.Injective (weakBidualPairing 𝕜 E) :=
  Function.injective_id

/-- Extensionality for elements of `WeakBilin (weakBidualPairing 𝕜 E)`. -/
theorem weakBidual_ext {w₁ w₂ : WeakBilin (weakBidualPairing 𝕜 E)}
    (h : ∀ φ : StrongDual 𝕜 E,
      weakBidualPairing 𝕜 E w₁ φ = weakBidualPairing 𝕜 E w₂ φ) : w₁ = w₂ := by
  apply injective_weakBidualPairing (𝕜 := 𝕜) (E := E)
  ext φ
  exact h φ

/-- The weak-star algebraic bidual `WeakBilin (weakBidualPairing 𝕜 E)` is Hausdorff. -/
instance instT2SpaceWeakBidual : T2Space (WeakBilin (weakBidualPairing 𝕜 E)) :=
  (LinearMap.IsWeak.isEmbedding
    (WeakBilin.pairing_injective (injective_weakBidualPairing (𝕜 := 𝕜) (E := E)))).t2Space

variable (𝕜 E) in
/-- Canonical continuous linear map from a topological vector space `E` into the weak-star algebraic
dual `WeakBilin (weakBidualPairing 𝕜 E)` (`(E')^*` equipped with `σ((E')^*, E')`), sending `x : E`
to evaluation `φ ↦ φ x`. -/
def toWeakBidual : E →L[𝕜] WeakBilin (weakBidualPairing 𝕜 E) where
  toFun x :=
    ({ toFun φ := φ x
       map_add' _ _ := rfl
       map_smul' _ _ := rfl } : Module.Dual 𝕜 (StrongDual 𝕜 E))
  map_add' x y := weakBidual_ext fun φ ↦ map_add φ x y
  map_smul' c x := weakBidual_ext fun φ ↦ map_smul φ c x
  cont := WeakBilin.continuous_of_continuous_eval _ fun φ ↦ φ.continuous

@[simp]
theorem toWeakBidual_apply (x : E) (φ : StrongDual 𝕜 E) :
    weakBidualPairing 𝕜 E (toWeakBidual 𝕜 E x) φ = φ x :=
  rfl

/-- `f : D → E` has weak-completion Fréchet derivative `L` in `WeakBilin (weakBidualPairing 𝕜 E)`
at `x` if `toWeakBidual 𝕜 E ∘ f` has Fréchet derivative `L` at `x`. -/
def HasWeakBidualFDerivAt (f : D → E)
    (L : D →L[𝕜] WeakBilin (weakBidualPairing 𝕜 E)) (x : D) : Prop :=
  HasFDerivAt (toWeakBidual 𝕜 E ∘ f) L x

variable (𝕜) in
/-- `f : D → E` is Fréchet differentiable at `x` in the weak-star algebraic dual `(E')^*`. -/
def WeakBidualDifferentiableAt (f : D → E) (x : D) : Prop :=
  DifferentiableAt 𝕜 (toWeakBidual 𝕜 E ∘ f) x

variable (𝕜) in
/-- `f : D → E` is Fréchet differentiable on `Ω` in `(E')^*`. -/
def WeakBidualDifferentiableOn (f : D → E) (Ω : Set D) : Prop :=
  DifferentiableOn 𝕜 (toWeakBidual 𝕜 E ∘ f) Ω

variable (𝕜) in
/-- `f : D → E` is continuously Fréchet differentiable (`C¹`) on `Ω` into `(E')^*` with
`σ((E')^*, E')` if `toWeakBidual 𝕜 E ∘ f` has a Fréchet derivative at every `x ∈ Ω` and the map
`x ↦ fderiv 𝕜 (toWeakBidual 𝕜 E ∘ f) x v` is continuous on `Ω` for every `v : D`. -/
def WeakBidualC1On (f : D → E) (Ω : Set D) : Prop :=
  (∀ x ∈ Ω, DifferentiableAt 𝕜 (toWeakBidual 𝕜 E ∘ f) x) ∧
    ∀ v : D, ContinuousOn (fun x ↦ fderiv 𝕜 (toWeakBidual 𝕜 E ∘ f) x v) Ω

/-- `f : D → E` has weak-completion Gâteaux derivative `L` at `x`. -/
def HasWeakBidualGateauxDerivAt (f : D → E)
    (L : D →L[𝕜] WeakBilin (weakBidualPairing 𝕜 E)) (x : D) : Prop :=
  HasTVSGateauxDerivAt (toWeakBidual 𝕜 E ∘ f) L x

variable (𝕜) in
/-- `f : D → E` is Gâteaux differentiable on `Ω` in `(E')^*`. -/
def WeakBidualGateauxDifferentiableOn (f : D → E) (Ω : Set D) : Prop :=
  ∀ x ∈ Ω, TVSGateauxDifferentiableAt 𝕜 (toWeakBidual 𝕜 E ∘ f) x

variable (𝕜) in
/-- `f : D → E` is scalarly (weakly) Fréchet differentiable at `x` if `φ ∘ f` is Fréchet
differentiable at `x` for every `φ : StrongDual 𝕜 E`. -/
def ScalarlyDifferentiableAt (f : D → E) (x : D) : Prop :=
  ∀ φ : StrongDual 𝕜 E, DifferentiableAt 𝕜 (fun z ↦ φ (f z)) x

variable (𝕜) in
/-- `f : D → E` is scalarly (weakly) Fréchet differentiable on `Ω` if `φ ∘ f` is differentiable on
`Ω` for every `φ : StrongDual 𝕜 E`. -/
def ScalarlyDifferentiableOn (f : D → E) (Ω : Set D) : Prop :=
  ∀ φ : StrongDual 𝕜 E, DifferentiableOn 𝕜 (fun z ↦ φ (f z)) Ω

variable (𝕜) in
/-- `f : D → E` is scalarly `C^n` on `Ω` if `φ ∘ f` is `ContDiffOn 𝕜 n` on `Ω` for every
`φ : StrongDual 𝕜 E`. -/
def ScalarlyContDiffOn (n : WithTop ℕ∞) (f : D → E) (Ω : Set D) : Prop :=
  ∀ φ : StrongDual 𝕜 E, ContDiffOn 𝕜 n (fun z ↦ φ (f z)) Ω

/-- `f : D → E` has continuous scalar basis-partial derivatives on `Ω` along `b` if for every
`φ : StrongDual 𝕜 E`, `φ ∘ f` has continuous partial derivatives along `b` on `Ω`. Note that no
prior continuity assumption on `f` or `φ ∘ f` is imposed. -/
def ScalarlyPartialContDiffOn {ι : Type*} (b : Module.Basis ι 𝕜 D) (f : D → E) (Ω : Set D) : Prop :=
  ∀ φ : StrongDual 𝕜 E, ContDiffBasisPartialOn b (fun z ↦ φ (f z)) Ω

/-- Scalarization of `HasWeakBidualFDerivAt`: `toWeakBidual 𝕜 E ∘ f` has Fréchet derivative `L` at
`x` if and only if every scalarization `φ ∘ f` has Fréchet derivative `v ↦ L v φ` at `x`. -/
theorem hasWeakBidualFDerivAt_iff_forall_eval {f : D → E}
    {L : D →L[𝕜] WeakBilin (weakBidualPairing 𝕜 E)} {x : D} :
    HasWeakBidualFDerivAt f L x ↔
      ∀ φ : StrongDual 𝕜 E,
        HasFDerivAt (fun z ↦ φ (f z)) ((WeakBilin.evalCLM (weakBidualPairing 𝕜 E) φ).comp L) x := by
  simpa [HasWeakBidualFDerivAt, Function.comp_def] using
    WeakBilin.hasFDerivAt_iff_forall_eval (weakBidualPairing 𝕜 E) (g := toWeakBidual 𝕜 E ∘ f)
      (L := L) (x := x)

/-- Scalarization of `HasWeakBidualGateauxDerivAt`: `toWeakBidual 𝕜 E ∘ f` has TVS Gâteaux
derivative `L` at `x` if and only if every scalarization `φ ∘ f` has Gâteaux derivative `v ↦ L v φ`
at `x`. -/
theorem hasWeakBidualGateauxDerivAt_iff_forall_eval {f : D → E}
    {L : D →L[𝕜] WeakBilin (weakBidualPairing 𝕜 E)} {x : D} :
    HasWeakBidualGateauxDerivAt f L x ↔
      ∀ φ : StrongDual 𝕜 E,
        HasGateauxDerivAt (fun z ↦ φ (f z))
          ((WeakBilin.evalCLM (weakBidualPairing 𝕜 E) φ).comp L) x := by
  simpa [HasWeakBidualGateauxDerivAt, Function.comp_def] using
    WeakBilin.hasTVSGateauxDerivAt_iff_forall_eval (weakBidualPairing 𝕜 E)
      (g := toWeakBidual 𝕜 E ∘ f) (L := L) (x := x)

/-- On a finite-dimensional domain `D` over a complete nontrivially normed field `𝕜`, a map
`f : D → E` is Fréchet differentiable at `x` into `(E')^*` (`WeakBidualDifferentiableAt 𝕜 f x`) if
and only if `f` is scalarly Fréchet differentiable at `x` (`ScalarlyDifferentiableAt 𝕜 f x`). -/
theorem differentiableAt_toWeakBidual_iff_scalarlyDifferentiableAt [CompleteSpace 𝕜]
    [FiniteDimensional 𝕜 D] {f : D → E} {x : D} :
    WeakBidualDifferentiableAt 𝕜 f x ↔ ScalarlyDifferentiableAt 𝕜 f x := by
  constructor
  · rintro ⟨L, hL⟩ φ
    exact ((hasWeakBidualFDerivAt_iff_forall_eval.mp hL) φ).differentiableAt
  · intro hφ
    let linVal (v : D) : WeakBilin (weakBidualPairing 𝕜 E) :=
      ({ toFun φ := fderiv 𝕜 (fun z ↦ φ (f z)) x v
         map_add' φ ψ := by
           simp only [add_apply]
           rw [fderiv_fun_add (hφ φ) (hφ ψ), add_apply]
         map_smul' c φ := by
           simp only [smul_apply, smul_eq_mul, RingHom.id_apply]
           have hsmul : (fun z ↦ c * φ (f z)) = c • fun z ↦ φ (f z) := rfl
           rw [hsmul, fderiv_const_smul (hφ φ) c, smul_apply, smul_eq_mul] } :
        Module.Dual 𝕜 (StrongDual 𝕜 E))
    let linMap : D →ₗ[𝕜] WeakBilin (weakBidualPairing 𝕜 E) :=
      { toFun := linVal
        map_add' v₁ v₂ := weakBidual_ext fun φ ↦ map_add (fderiv 𝕜 (fun z ↦ φ (f z)) x) v₁ v₂
        map_smul' c v := weakBidual_ext fun φ ↦ map_smul (fderiv 𝕜 (fun z ↦ φ (f z)) x) c v }
    let L : D →L[𝕜] WeakBilin (weakBidualPairing 𝕜 E) := LinearMap.toContinuousLinearMap linMap
    refine ⟨L, hasWeakBidualFDerivAt_iff_forall_eval.mpr fun φ ↦ ?_⟩
    have heq : (WeakBilin.evalCLM (weakBidualPairing 𝕜 E) φ).comp L =
        fderiv 𝕜 (fun z ↦ φ (f z)) x := by
      ext v
      rfl
    rw [heq]
    exact (hφ φ).hasFDerivAt

/-- On an open subset `Ω` of a finite-dimensional domain `D` over a complete nontrivially normed
field `𝕜`, `toWeakBidual 𝕜 E ∘ f` is Fréchet differentiable on `Ω` if and only if `f` is scalarly
Fréchet differentiable on `Ω`. -/
theorem differentiableOn_toWeakBidual_iff_scalarlyDifferentiableOn [CompleteSpace 𝕜]
    [FiniteDimensional 𝕜 D] {f : D → E} {Ω : Set D} (hΩ : IsOpen Ω) :
    WeakBidualDifferentiableOn 𝕜 f Ω ↔ ScalarlyDifferentiableOn 𝕜 f Ω := by
  constructor
  · intro hf φ x hx
    have hdiffAt : WeakBidualDifferentiableAt 𝕜 f x := (hf x hx).differentiableAt (hΩ.mem_nhds hx)
    exact ((differentiableAt_toWeakBidual_iff_scalarlyDifferentiableAt.mp hdiffAt) φ)
      |>.differentiableWithinAt
  · intro hφ x hx
    have hscalAt : ScalarlyDifferentiableAt 𝕜 f x :=
      fun φ ↦ (hφ φ x hx).differentiableAt (hΩ.mem_nhds hx)
    exact (differentiableAt_toWeakBidual_iff_scalarlyDifferentiableAt.mpr hscalAt)
      |>.differentiableWithinAt

/-- Analogous Gâteaux equivalence on a finite-dimensional domain `D`: `toWeakBidual 𝕜 E ∘ f` is
TVS Gâteaux differentiable at `x` if and only if every `φ ∘ f` is Gâteaux differentiable at `x`. -/
theorem tvsGateauxDifferentiableAt_toWeakBidual_iff [CompleteSpace 𝕜] [FiniteDimensional 𝕜 D]
    {f : D → E} {x : D} :
    TVSGateauxDifferentiableAt 𝕜 (toWeakBidual 𝕜 E ∘ f) x ↔
      ∀ φ : StrongDual 𝕜 E, GateauxDifferentiableAt 𝕜 (fun z ↦ φ (f z)) x := by
  constructor
  · rintro ⟨L, hL⟩ φ
    exact ⟨(WeakBilin.evalCLM (weakBidualPairing 𝕜 E) φ).comp L,
      (hasWeakBidualGateauxDerivAt_iff_forall_eval.mp hL) φ⟩
  · intro hφ
    let linVal (v : D) : WeakBilin (weakBidualPairing 𝕜 E) :=
      ({ toFun φ := gateauxDeriv 𝕜 (fun z ↦ φ (f z)) x v
         map_add' φ ψ := by
           have hadd := ((hφ φ).hasGateauxDerivAt.add (hφ ψ).hasGateauxDerivAt).gateauxDeriv
           simpa [Pi.add_def] using congr($hadd v)
         map_smul' c φ := by
           have hsm := ((hφ φ).hasGateauxDerivAt.const_smul c).gateauxDeriv
           simpa [Pi.smul_def, smul_eq_mul] using congr($hsm v) } :
        Module.Dual 𝕜 (StrongDual 𝕜 E))
    let linMap : D →ₗ[𝕜] WeakBilin (weakBidualPairing 𝕜 E) :=
      { toFun := linVal
        map_add' v₁ v₂ := weakBidual_ext fun φ ↦ map_add (gateauxDeriv 𝕜 (fun z ↦ φ (f z)) x) v₁ v₂
        map_smul' c v := weakBidual_ext fun φ ↦ map_smul (gateauxDeriv 𝕜 (fun z ↦ φ (f z)) x) c v }
    let L : D →L[𝕜] WeakBilin (weakBidualPairing 𝕜 E) := LinearMap.toContinuousLinearMap linMap
    refine ⟨L, hasWeakBidualGateauxDerivAt_iff_forall_eval.mpr fun φ ↦ ?_⟩
    have heq : (WeakBilin.evalCLM (weakBidualPairing 𝕜 E) φ).comp L =
        gateauxDeriv 𝕜 (fun z ↦ φ (f z)) x := by
      ext v
      rfl
    rw [heq]
    exact (hφ φ).hasGateauxDerivAt

end WeakBidual

end WeakBilinCalculus

/-! ### Section 4: Continuous partial derivatives and Kruse's differentiability equivalences -/

section PartialToFrechetAndKruseEquivalence

section NormedPartialUpgrade

variable {𝕜 D G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup D] [NormedSpace 𝕜 D]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

private lemma hasStrictFDerivAt_coord_aux {n : ℕ} (f : (Fin n → 𝕜) → G) (L : (Fin n → 𝕜) →L[𝕜] G)
    (x₀ : Fin n → 𝕜) (ε : ℝ) (hε : 0 < ε) (c : ℝ)
    (hpart : ∀ i : Fin n, ∀ y ∈ Metric.ball x₀ ε,
      ∃ d : G, HasDerivAt (fun t : 𝕜 ↦ f (Function.update y i (y i + t))) d 0 ∧
        ‖d - L (Pi.single i 1)‖ ≤ c) :
    ∀ u ∈ Metric.ball x₀ ε, ∀ w ∈ Metric.ball x₀ ε,
      ‖f u - f w - L (u - w)‖ ≤ ∑ i : Fin n, c * ‖u i - w i‖ := by
  classical
  intro u hu w hw
  let z : ℕ → (Fin n → 𝕜) := fun k j ↦ if j.val < k then u j else w j
  have hz_zero : z 0 = w := by ext j; simp [z]
  have hz_n : z n = u := by ext j; simp [z, j.isLt]
  have hz_mem : ∀ k : ℕ, z k ∈ Metric.ball x₀ ε := by
    intro k
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro j
    by_cases hjk : j.val < k
    · simpa [z, hjk] using (dist_pi_lt_iff hε).mp (Metric.mem_ball.mp hu) j
    · simpa [z, hjk] using (dist_pi_lt_iff hε).mp (Metric.mem_ball.mp hw) j
  have hstep : ∀ k : Fin n,
      ‖f (z (k.val + 1)) - f (z k.val) - (u k - w k) • L (Pi.single k 1)‖ ≤
        c * ‖u k - w k‖ := by
    intro k
    let g : 𝕜 → G := fun t ↦ f (Function.update (z k.val) k (w k + t)) - t • L (Pi.single k 1)
    let B : Set 𝕜 := Metric.ball (x₀ k - w k) ε
    have h0B : (0 : 𝕜) ∈ B := by
      have hwk := (dist_pi_lt_iff hε).mp (Metric.mem_ball.mp hw) k
      rw [Metric.mem_ball, dist_eq_norm, zero_sub, norm_neg, ← dist_eq_norm, dist_comm]
      exact hwk
    have huB : u k - w k ∈ B := by
      have huk := (dist_pi_lt_iff hε).mp (Metric.mem_ball.mp hu) k
      have hnorm : ‖(u k - w k) - (x₀ k - w k)‖ = dist (u k) (x₀ k) := by
        rw [sub_sub_sub_cancel_right, dist_eq_norm]
      simpa [B, Metric.mem_ball, dist_eq_norm, hnorm] using huk
    have hupd_mem : ∀ t ∈ B, Function.update (z k.val) k (w k + t) ∈ Metric.ball x₀ ε := by
      intro t ht
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro j
      rcases eq_or_ne j k with rfl | hjk
      · simp only [Function.update_self]
        have hnorm : dist (w j + t) (x₀ j) = dist t (x₀ j - w j) := by
          simp only [dist_eq_norm]
          congr 1
          abel
        rw [hnorm]
        exact Metric.mem_ball.mp ht
      · simp only [Function.update_of_ne hjk]
        exact (dist_pi_lt_iff hε).mp (Metric.mem_ball.mp (hz_mem k.val)) j
    have hg_deriv : ∀ t ∈ B, ∃ g' : G, HasDerivWithinAt g g' B t ∧ ‖g'‖ ≤ c := by
      intro t ht
      let yt := Function.update (z k.val) k (w k + t)
      obtain ⟨d, hd, hdb⟩ := hpart k yt (hupd_mem t ht)
      refine ⟨d - L (Pi.single k 1), ?_, hdb⟩
      have hsub_id : HasDerivAt (fun s : 𝕜 ↦ s - t) 1 t := by
        simpa using (hasDerivAt_id t).sub_const t
      have hcomp := HasDerivAt.scomp_of_eq (x := t) (h := fun s : 𝕜 ↦ s - t)
        (g₁ := fun s : 𝕜 ↦ f (Function.update yt k (yt k + s))) hd hsub_id (sub_self t).symm
      have hf_at : HasDerivAt (fun s : 𝕜 ↦ f (Function.update (z k.val) k (w k + s))) d t := by
        have heq_fn : (fun s : 𝕜 ↦ f (Function.update yt k (yt k + s))) ∘ (fun s : 𝕜 ↦ s - t) =
            fun s : 𝕜 ↦ f (Function.update (z k.val) k (w k + s)) := by
          ext s
          dsimp [Function.comp_def, yt]
          congr 1
          ext j
          rcases eq_or_ne j k with rfl | hjk
          · simp
          · simp [hjk]
        simpa [heq_fn] using hcomp
      have hlin : HasDerivAt (fun s : 𝕜 ↦ s • L (Pi.single k 1)) (L (Pi.single k 1)) t := by
        simpa using (hasDerivAt_id t).smul_const (L (Pi.single k 1))
      exact (hf_at.sub hlin).hasDerivWithinAt
    have hconv : Convex ℝ B := convex_ball (x₀ k - w k) ε
    choose g' hg'_der hg'_le using fun t (ht : t ∈ B) ↦ hg_deriv t ht
    let g_tot : 𝕜 → G := fun t ↦ if ht : t ∈ B then g' t ht else 0
    have hg_within : ∀ t ∈ B, HasDerivWithinAt g (g_tot t) B t := by
      intro t ht
      simpa [g_tot, ht] using hg'_der t ht
    have hg_bound : ∀ t ∈ B, ‖g_tot t‖ ≤ c := by
      intro t ht
      simpa [g_tot, ht] using hg'_le t ht
    have hmvt := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hg_within hg_bound h0B huB
    have hg0 : g 0 = f (z k.val) := by
      dsimp [g]
      rw [zero_smul, sub_zero]
      congr 1
      ext j
      rcases eq_or_ne j k with rfl | hjk
      · simp [z]
      · simp [hjk]
    have hgu : g (u k - w k) = f (z (k.val + 1)) - (u k - w k) • L (Pi.single k 1) := by
      dsimp [g]
      congr 2
      ext j
      rcases eq_or_ne j k with rfl | hjk
      · simp [z]
      · simp only [Function.update_of_ne hjk, z]
        have hlt_iff : j.val < k.val + 1 ↔ j.val < k.val :=
          ⟨fun hlt ↦ Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) (Fin.val_ne_of_ne hjk),
            fun hlt ↦ Nat.lt_succ_of_lt hlt⟩
        simp [hlt_iff]
    rw [hg0, hgu, sub_right_comm] at hmvt
    simpa using hmvt
  have htel : ∑ k : Fin n, (f (z (k.val + 1)) - f (z k.val)) = f (z n) - f (z 0) := by
    have hconv := Fin.sum_univ_eq_sum_range (fun m ↦ f (z (m + 1)) - f (z m)) n
    exact hconv.trans (Finset.sum_range_sub (fun m ↦ f (z m)) n)
  have hL_sum : ∑ k : Fin n, (u k - w k) • L (Pi.single k 1) = L (u - w) := by
    have hsmul : ∀ k : Fin n, (u k - w k) • L (Pi.single k 1) = L ((u k - w k) • Pi.single k 1) :=
      fun k ↦ (map_smul L _ _).symm
    simp_rw [hsmul, ← map_sum]
    congr 1
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hdiff_eq : f u - f w - L (u - w) =
      ∑ k : Fin n, (f (z (k.val + 1)) - f (z k.val) - (u k - w k) • L (Pi.single k 1)) := by
    rw [Finset.sum_sub_distrib, htel, hz_n, hz_zero, hL_sum]
  rw [hdiff_eq]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ hstep k)

/-- **Strict Fréchet Upgrade from Continuous Basis-Partial Derivatives**: over `𝕜` (`[RCLike 𝕜]`),
if `D` admits a finite basis `b : Module.Basis ι 𝕜 D`, all basis-partial derivatives of `f : D → G`
exist on a neighborhood of `x`, and each `basisPartialDeriv b f i` is continuous at `x`, then `f` is
strictly Fréchet differentiable at `x` with derivative
`b.constrL (fun i ↦ basisPartialDeriv b f i x)`. Continuity of `f` itself is not assumed
beforehand. -/
theorem hasStrictFDerivAt_of_basisPartialDeriv_continuousAt {ι : Type*} [Finite ι]
    (b : Module.Basis ι 𝕜 D) {f : D → G} {x : D}
    (hder : ∀ i : ι, ∀ᶠ y in 𝓝 x, TVSDirDifferentiableAt 𝕜 f y (b i))
    (hcont : ∀ i : ι, ContinuousAt (basisPartialDeriv b f i) x) :
    HasStrictFDerivAt f (b.constrL fun i ↦ basisPartialDeriv b f i x) x := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let n := Fintype.card ι
  let τ : ι ≃ Fin n := Fintype.equivFin ι
  let σ : Fin n ≃ ι := τ.symm
  let b' : Module.Basis (Fin n) 𝕜 D := b.reindex τ
  let e : D ≃L[𝕜] (Fin n → 𝕜) := b'.equivFunL
  let g : (Fin n → 𝕜) → G := f ∘ e.symm
  let L : D →L[𝕜] G := b.constrL fun i ↦ basisPartialDeriv b f i x
  let Lg : (Fin n → 𝕜) →L[𝕜] G := L.comp e.symm.toContinuousLinearMap
  have he_single : ∀ k : Fin n, e.symm (Pi.single k 1) = b (σ k) := by
    intro k
    have hrepr : b'.equivFun (b' k) = Pi.single k 1 := by
      ext j
      rw [Module.Basis.equivFun_apply, Module.Basis.repr_self, Finsupp.single_apply,
        Pi.single_apply]
    have hsymm : e.symm (b'.equivFun (b' k)) = b' k := e.symm_apply_apply (b' k)
    rw [hrepr] at hsymm
    simpa [b', σ] using hsymm
  have hLg_single : ∀ k : Fin n, Lg (Pi.single k 1) = basisPartialDeriv b f (σ k) x := by
    intro k
    simp [Lg, L, he_single k]
  suffices hg : HasStrictFDerivAt g Lg (e x) by
    have hcomp := hg.comp x e.hasStrictFDerivAt
    have hfun : (fun y ↦ g (e y)) = f := by ext y; simp [g]
    have hclm : Lg.comp e.toContinuousLinearMap = L := by ext v; simp [Lg]
    rwa [hfun, hclm] at hcomp
  rw [hasStrictFDerivAt_iff_isLittleO, isLittleO_iff]
  intro c hc
  by_cases hn : n = 0
  · refine Eventually.of_forall fun p ↦ ?_
    have hpeq : p.1 = p.2 := by ext k; exact Fin.elim0 (hn ▸ k)
    simp [hpeq]
  · have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    let η : ℝ := c / (n : ℝ)
    have hη : 0 < η := div_pos hc hn_pos
    have hall_nhds : ∀ᶠ y in 𝓝 x, ∀ k : Fin n,
        TVSDirDifferentiableAt 𝕜 f y (b (σ k)) ∧
          ‖basisPartialDeriv b f (σ k) y - basisPartialDeriv b f (σ k) x‖ < η := by
      rw [eventually_all]
      intro k
      refine (hder (σ k)).and ?_
      have hc_at : ∀ᶠ y in 𝓝 x,
          basisPartialDeriv b f (σ k) y ∈ Metric.ball (basisPartialDeriv b f (σ k) x) η :=
        (hcont (σ k)).tendsto (Metric.ball_mem_nhds _ hη)
      exact hc_at.mono fun y hy ↦ by simpa [Metric.mem_ball, dist_eq_norm] using hy
    have himg_nhds : ∀ᶠ u in 𝓝 (e x), ∀ k : Fin n,
        TVSDirDifferentiableAt 𝕜 f (e.symm u) (b (σ k)) ∧
          ‖basisPartialDeriv b f (σ k) (e.symm u) - basisPartialDeriv b f (σ k) x‖ < η := by
      have hlim : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
        simpa using e.symm.continuous.tendsto (e x)
      exact hlim.eventually hall_nhds
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp himg_nhds
    refine Metric.eventually_nhds_iff_ball.mpr ⟨ε, hε, ?_⟩
    rintro ⟨u, w⟩ huw
    rw [← ball_prod_same, prodMk_mem_set_prod_eq] at huw
    have hpart_g : ∀ k : Fin n, ∀ v ∈ Metric.ball (e x) ε,
        ∃ d : G, HasDerivAt (fun t : 𝕜 ↦ g (Function.update v k (v k + t))) d 0 ∧
          ‖d - Lg (Pi.single k 1)‖ ≤ η := by
      intro k v hv
      obtain ⟨hdiff_k, hnorm_k⟩ := hball v hv k
      refine ⟨basisPartialDeriv b f (σ k) (e.symm v), ?_, by rw [hLg_single k]; exact hnorm_k.le⟩
      have hd := hdiff_k.hasTVSDirDerivAt
      refine hd.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
      dsimp [g]
      congr 1
      have hupd : Function.update v k (v k + t) = v + t • Pi.single k (1 : 𝕜) := by
        ext j
        rcases eq_or_ne j k with rfl | hjk
        · simp
        · simp [hjk]
      rw [hupd, map_add, map_smul, he_single k]
    have hbound := hasStrictFDerivAt_coord_aux g Lg (e x) ε hε η hpart_g u huw.1 w huw.2
    calc ‖g u - g w - Lg (u - w)‖
      _ ≤ ∑ k : Fin n, η * ‖u k - w k‖ := hbound
      _ ≤ ∑ _k : Fin n, η * ‖u - w‖ :=
        Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left (norm_le_pi_norm (u - w) k) hη.le
      _ = (n : ℝ) * (η * ‖u - w‖) := by simp
      _ = c * ‖u - w‖ := by
        dsimp [η]
        rw [← mul_assoc, mul_div_cancel₀ _ hn_pos.ne']

/-- **Continuous Basis-Partial-to-Fréchet Upgrade (`HasFDerivAt` form)**: over `𝕜` (`[RCLike 𝕜]`),
if all basis-partial derivatives of `f : D → G` exist on a neighborhood of `x` and are continuous at
`x`, then `f` has Fréchet derivative `b.constrL (fun i ↦ basisPartialDeriv b f i x)` at `x`,
without assuming continuity of `f` beforehand. -/
theorem hasFDerivAt_of_basisPartialDeriv_continuousAt {ι : Type*} [Finite ι]
    (b : Module.Basis ι 𝕜 D) {f : D → G} {x : D}
    (hder : ∀ i : ι, ∀ᶠ y in 𝓝 x, TVSDirDifferentiableAt 𝕜 f y (b i))
    (hcont : ∀ i : ι, ContinuousAt (basisPartialDeriv b f i) x) :
    HasFDerivAt f (b.constrL fun i ↦ basisPartialDeriv b f i x) x :=
  (hasStrictFDerivAt_of_basisPartialDeriv_continuousAt b hder hcont).hasFDerivAt

/-- Over `𝕜` (`[RCLike 𝕜]`), on an open subset `Ω ⊆ D` of a space admitting a finite basis `b`,
`ContDiffOn 𝕜 1 f Ω` is equivalent to existence and continuity of all basis-partial derivatives on
`Ω` (`ContDiffBasisPartialOn b f Ω`), without assuming continuity of `f` beforehand. -/
theorem contDiffOn_one_iff_contDiffBasisPartialOn {ι : Type*} [Finite ι]
    (b : Module.Basis ι 𝕜 D) {f : D → G} {Ω : Set D} (hΩ : IsOpen Ω) :
    ContDiffOn 𝕜 1 f Ω ↔ ContDiffBasisPartialOn b f Ω := by
  have : FiniteDimensional 𝕜 D := b.finiteDimensional_of_finite
  have : Fintype ι := Fintype.ofFinite ι
  constructor
  · intro hf
    refine ⟨fun i x hx ↦ ?_, fun i ↦ ?_⟩
    · have hf_at : DifferentiableAt 𝕜 f x :=
        (hf.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero
      exact (hf_at.hasFDerivAt.hasBasisPartialDerivAt b i).tvsDirDifferentiableAt
    · have hcont_fd : ContinuousOn (fun x ↦ fderivWithin 𝕜 f Ω x (b i)) Ω :=
        ((contDiffOn_succ_iff_fderiv_apply (n := 0) hΩ.uniqueDiffOn).mp hf).2.2 (b i)
          |>.continuousOn
      refine hcont_fd.congr fun x hx ↦ ?_
      have hf_at : DifferentiableAt 𝕜 f x :=
        (hf.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero
      dsimp only
      rw [fderivWithin_of_isOpen hΩ hx]
      exact (hf_at.hasFDerivAt.hasBasisPartialDerivAt b i).basisPartialDeriv
  · rintro ⟨hpart, hcont⟩
    have hhas : ∀ x ∈ Ω, HasFDerivAt f (b.constrL fun i ↦ basisPartialDeriv b f i x) x := by
      intro x hx
      refine hasFDerivAt_of_basisPartialDeriv_continuousAt b ?_ ?_
      · intro i
        filter_upwards [hΩ.mem_nhds hx] with y hy using hpart i y hy
      · intro i
        exact (hcont i).continuousAt (hΩ.mem_nhds hx)
    have hdiffOn : DifferentiableOn 𝕜 f Ω :=
      fun x hx ↦ (hhas x hx).differentiableAt.differentiableWithinAt
    refine (contDiffOn_succ_iff_fderiv_apply (n := 0) hΩ.uniqueDiffOn).mpr ⟨hdiffOn, by simp, ?_⟩
    intro v
    rw [contDiffOn_zero]
    have hsum : ContinuousOn (fun x ↦ ∑ i : ι, b.equivFun v i • basisPartialDeriv b f i x) Ω := by
      fun_prop (disch := intro i _; exact hcont i)
    refine hsum.congr fun x hx ↦ ?_
    dsimp only
    rw [fderivWithin_of_isOpen hΩ hx, (hhas x hx).fderiv]
    simp

end NormedPartialUpgrade

section KruseWeakEquivalences

variable {𝕜 D E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup D] [NormedSpace 𝕜 D]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- **Scalar Partial-to-`C¹` Equivalence**: on an open subset `Ω` of a finite-dimensional space `D`
with finite basis `b`, a map `f : D → E` is scalarly `C¹` on `Ω` (`ScalarlyContDiffOn 𝕜 1 f Ω`) if
and only if all scalar partial derivatives along `b` exist and are continuous on `Ω`
(`ScalarlyPartialContDiffOn b f Ω`), with no prior continuity assumption on `f`. -/
theorem scalarlyContDiffOn_one_iff_scalarlyPartialContDiffOn {ι : Type*} [Finite ι]
    (b : Module.Basis ι 𝕜 D) {f : D → E} {Ω : Set D} (hΩ : IsOpen Ω) :
    ScalarlyContDiffOn 𝕜 1 f Ω ↔ ScalarlyPartialContDiffOn b f Ω :=
  forall_congr' fun _ ↦ contDiffOn_one_iff_contDiffBasisPartialOn b hΩ

/-- **Weak-Completion `C¹` vs. Scalar `C¹` Equivalence**: on an open subset `Ω` of a
finite-dimensional space `D` over `𝕜` (`[RCLike 𝕜]`), `f : D → E` is `C¹` into `(E')^*` with
`σ((E')^*, E')` (`WeakBidualC1On 𝕜 f Ω`) if and only if `f` is scalarly `C¹` on `Ω`
(`ScalarlyContDiffOn 𝕜 1 f Ω`). -/
theorem weakBidualC1On_iff_scalarlyContDiffOn_one [FiniteDimensional 𝕜 D] {f : D → E} {Ω : Set D}
    (hΩ : IsOpen Ω) :
    WeakBidualC1On 𝕜 f Ω ↔ ScalarlyContDiffOn 𝕜 1 f Ω := by
  constructor
  · rintro ⟨hdiff, hcont⟩ φ
    have hφ_diffOn : DifferentiableOn 𝕜 (fun z ↦ φ (f z)) Ω := fun x hx ↦
      ((differentiableAt_toWeakBidual_iff_scalarlyDifferentiableAt.mp (hdiff x hx)) φ)
        |>.differentiableWithinAt
    refine (contDiffOn_succ_iff_fderiv_apply (n := 0) hΩ.uniqueDiffOn).mpr
      ⟨hφ_diffOn, by simp, fun v ↦ ?_⟩
    rw [contDiffOn_zero]
    have hcont_eval : ContinuousOn
        (fun x ↦ WeakBilin.evalCLM (weakBidualPairing 𝕜 E) φ
          (fderiv 𝕜 (toWeakBidual 𝕜 E ∘ f) x v)) Ω :=
      (WeakBilin.continuousOn_iff_forall_eval (weakBidualPairing 𝕜 E)
        injective_weakBidualPairing).mp (hcont v) φ
    refine hcont_eval.congr fun x hx ↦ ?_
    dsimp only
    rw [fderivWithin_of_isOpen hΩ hx,
      ((hasWeakBidualFDerivAt_iff_forall_eval.mp (hdiff x hx).hasFDerivAt) φ).fderiv]
    rfl
  · intro hscal
    have hdiff : ∀ x ∈ Ω, DifferentiableAt 𝕜 (toWeakBidual 𝕜 E ∘ f) x := fun x hx ↦
      differentiableAt_toWeakBidual_iff_scalarlyDifferentiableAt.mpr fun φ ↦
        ((hscal φ).contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero
    refine ⟨hdiff, fun v ↦ ?_⟩
    rw [WeakBilin.continuousOn_iff_forall_eval (weakBidualPairing 𝕜 E) injective_weakBidualPairing]
    intro φ
    have hcont_fd : ContinuousOn (fun x ↦ fderivWithin 𝕜 (fun z ↦ φ (f z)) Ω x v) Ω :=
      ((contDiffOn_succ_iff_fderiv_apply (n := 0) hΩ.uniqueDiffOn).mp (hscal φ)).2.2 v
        |>.continuousOn
    refine hcont_fd.congr fun x hx ↦ ?_
    change WeakBilin.evalCLM (weakBidualPairing 𝕜 E) φ (fderiv 𝕜 (toWeakBidual 𝕜 E ∘ f) x v) =
      fderivWithin 𝕜 (fun z ↦ φ (f z)) Ω x v
    rw [fderivWithin_of_isOpen hΩ hx,
      ((hasWeakBidualFDerivAt_iff_forall_eval.mp (hdiff x hx).hasFDerivAt) φ).fderiv]
    rfl

/-- **Kruse's Weak-Completion Differentiability Equivalence**: on an open subset `Ω` of a
finite-dimensional space `D` with finite basis `b` over `𝕜` (`[RCLike 𝕜]`), `f : D → E` is `C¹`
into `(E')^*` (`WeakBidualC1On 𝕜 f Ω`) if and only if all scalar basis-partial derivatives along
`b` exist and are continuous on `Ω` (`ScalarlyPartialContDiffOn b f Ω`), without assuming prior
continuity of `f`. -/
theorem weakBidualC1On_iff_scalarlyPartialContDiffOn {ι : Type*} [Finite ι]
    (b : Module.Basis ι 𝕜 D) {f : D → E} {Ω : Set D} (hΩ : IsOpen Ω) :
    WeakBidualC1On 𝕜 f Ω ↔ ScalarlyPartialContDiffOn b f Ω := by
  have : FiniteDimensional 𝕜 D := b.finiteDimensional_of_finite
  exact (weakBidualC1On_iff_scalarlyContDiffOn_one hΩ).trans
    (scalarlyContDiffOn_one_iff_scalarlyPartialContDiffOn b hΩ)

/-- Every map `f : D → E` satisfying `WeakBidualC1On 𝕜 f Ω` on an open set `Ω` is automatically
continuous on `Ω` into `(E')^*` with `σ((E')^*, E')`. -/
theorem WeakBidualC1On.continuousOn {f : D → E} {Ω : Set D} (hf : WeakBidualC1On 𝕜 f Ω) :
    ContinuousOn (toWeakBidual 𝕜 E ∘ f) Ω :=
  fun x hx ↦ (hf.1 x hx).continuousAt.continuousWithinAt

/-- **One-Dimensional Complex Holomorphy Upgrade**: on an open subset `Ω ⊆ ℂ` (`d = 1`, `𝕜 = ℂ`),
for any smoothness order `n : WithTop ℕ∞` with `1 ≤ n` (including `n = 1` and `n = ∞`), scalar
`C^n` regularity (`ScalarlyContDiffOn ℂ n f Ω`) is equivalent to weak-completion Gâteaux
differentiability (`WeakBidualGateauxDifferentiableOn ℂ f Ω`), without any prior continuity
assumption on `f`. -/
theorem complex_scalarlyContDiffOn_iff_weakBidualGateauxDifferentiableOn
    {E₀ : Type*} [AddCommGroup E₀] [Module ℂ E₀] [TopologicalSpace E₀]
    {f : ℂ → E₀} {Ω : Set ℂ} (hΩ : IsOpen Ω) {n : WithTop ℕ∞} (hn : 1 ≤ n) :
    ScalarlyContDiffOn ℂ n f Ω ↔ WeakBidualGateauxDifferentiableOn ℂ f Ω := by
  have hn0 : n ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hn)
  constructor
  · intro hscal z hz
    have hdiffAt : WeakBidualDifferentiableAt ℂ f z :=
      differentiableAt_toWeakBidual_iff_scalarlyDifferentiableAt.mpr fun φ ↦
        ((hscal φ).contDiffAt (hΩ.mem_nhds hz)).differentiableAt hn0
    exact ⟨fderiv ℂ (toWeakBidual ℂ E₀ ∘ f) z, hdiffAt.hasFDerivAt.hasTVSGateauxDerivAt⟩
  · intro hgat φ
    have hdiffOn : DifferentiableOn ℂ (fun z ↦ φ (f z)) Ω := by
      intro z hz
      obtain ⟨L, hL⟩ := tvsGateauxDifferentiableAt_toWeakBidual_iff.mp (hgat z hz) φ
      have hderiv : HasDerivAt (fun w : ℂ ↦ φ (f w)) (L 1) z := by
        rw [hasDerivAt_iff_isLittleO_nhds_zero]
        simpa [hasLineDerivAt_iff_isLittleO_nhds_zero] using (hL 1)
      exact hderiv.differentiableAt.differentiableWithinAt
    exact hdiffOn.contDiffOn hΩ

/-- In one complex dimension (`Ω ⊆ ℂ` open), weak-completion Gâteaux differentiability on `Ω`
implies `WeakBidualC1On ℂ f Ω` (and hence weak-star continuity of `f`). -/
theorem complex_weakBidualC1On_of_weakBidualGateauxDifferentiableOn
    {E₀ : Type*} [AddCommGroup E₀] [Module ℂ E₀] [TopologicalSpace E₀]
    {f : ℂ → E₀} {Ω : Set ℂ} (hΩ : IsOpen Ω) (hgat : WeakBidualGateauxDifferentiableOn ℂ f Ω) :
    WeakBidualC1On ℂ f Ω :=
  (weakBidualC1On_iff_scalarlyContDiffOn_one hΩ).mpr <|
    (complex_scalarlyContDiffOn_iff_weakBidualGateauxDifferentiableOn hΩ le_rfl).mpr hgat

end KruseWeakEquivalences

end PartialToFrechetAndKruseEquivalence

/-! ### Section 5: Separating counterexamples and non-vacuity witnesses -/

section SeparatingCounterexamples

/-- Indicator of the punctured parabola `{(x, y) ∈ ℝ² | y = x² ∧ x ≠ 0}` valued in `ℂ`.
This function is discontinuous at `(0, 0)` yet admits `ℝ`-directional and `ℝ`-Gâteaux derivative
`0` at `(0, 0)`, showing that directional and Gâteaux differentiability without assuming continuity
do not imply continuity. -/
def discontinuousParabolicIndicator (z : EuclideanSpace ℝ (Fin 2)) : ℂ := by
  classical exact if z 1 = (z 0) ^ 2 ∧ z 0 ≠ 0 then 1 else 0

@[simp]
theorem discontinuousParabolicIndicator_zero : discontinuousParabolicIndicator 0 = 0 := by
  classical simp [discontinuousParabolicIndicator]

/-- Along every direction `v : EuclideanSpace ℝ (Fin 2)`, `discontinuousParabolicIndicator` has
TVS directional derivative `0` at the origin `0`. -/
theorem hasTVSDirDerivAt_discontinuousParabolicIndicator_zero (v : EuclideanSpace ℝ (Fin 2)) :
    HasTVSDirDerivAt ℝ discontinuousParabolicIndicator (0 : ℂ) 0 v := by
  rw [hasTVSDirDerivAt_iff_tendsto_inv_smul_sub]
  by_cases hv0 : v 0 = 0
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    classical simp [discontinuousParabolicIndicator, hv0]
  · by_cases hv1 : v 1 = 0
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
      have hneq : ¬ (0 : ℝ) = (t * v 0) ^ 2 := (pow_two_pos_of_ne_zero (mul_ne_zero ht hv0)).ne
      classical simp [discontinuousParabolicIndicator, hv1, hneq]
    · let r : ℝ := |v 1| / (v 0) ^ 2
      have hr_pos : 0 < r := div_pos (abs_pos.mpr hv1) (sq_pos_of_ne_zero hv0)
      have hball : Metric.ball (0 : ℝ) r ∈ 𝓝[≠] (0 : ℝ) :=
        mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 hr_pos)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin, hball] with t (ht : t ≠ 0) htr
      have ht_abs : |t| < r := by simpa [Real.dist_eq] using htr
      have hnot_parab : t * v 1 ≠ (t * v 0) ^ 2 := by
        intro heq
        have heq' : t * (t * (v 0) ^ 2 - v 1) = 0 := by linear_combination -heq
        have hlin : t * (v 0) ^ 2 = v 1 := sub_eq_zero.mp ((mul_eq_zero.mp heq').resolve_left ht)
        have habs : |v 1| = |t| * (v 0) ^ 2 := by
          rw [← hlin, abs_mul, abs_of_pos (sq_pos_of_ne_zero hv0)]
        linarith [(lt_div_iff₀ (sq_pos_of_ne_zero hv0)).mp ht_abs]
      classical simp [discontinuousParabolicIndicator, hnot_parab]

/-- `discontinuousParabolicIndicator` has `ℝ`-Gâteaux derivative `0` at the origin `0`. -/
theorem hasTVSGateauxDerivAt_discontinuousParabolicIndicator_zero :
    HasTVSGateauxDerivAt discontinuousParabolicIndicator
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) 0 :=
  fun v ↦ hasTVSDirDerivAt_discontinuousParabolicIndicator_zero v

/-- Despite being `ℝ`-Gâteaux differentiable at `0`, `discontinuousParabolicIndicator` is not
continuous at `0` (and hence not Fréchet differentiable at `0`). -/
theorem not_continuousAt_discontinuousParabolicIndicator_zero :
    ¬ ContinuousAt discontinuousParabolicIndicator 0 := by
  intro hcont
  have hmem : Metric.ball (0 : ℂ) (1 / 2) ∈ 𝓝 (discontinuousParabolicIndicator 0) := by
    rw [discontinuousParabolicIndicator_zero]
    exact Metric.ball_mem_nhds 0 (by norm_num)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff_ball.mp (hcont.tendsto hmem)
  let t : ℝ := min (δ / 2) (1 / 2)
  have ht_pos : 0 < t := lt_min (half_pos hδ_pos) (by norm_num)
  have ht_le_half : t ≤ 1 / 2 := min_le_right _ _
  have ht_le_δ2 : t ≤ δ / 2 := min_le_left _ _
  let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, t ^ 2]
  have hz_mem : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ := by
    have hz_norm_sq : ‖z‖ ^ 2 = t ^ 2 + t ^ 4 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [z]; ring
    have ht4_le : t ^ 4 ≤ t ^ 2 := by
      have ht2 : t ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg t]
    have hsq : ‖z‖ ^ 2 < δ ^ 2 := by
      have h1 : t ^ 2 ≤ (δ / 2) ^ 2 := sq_le_sq' (by linarith) ht_le_δ2
      linarith [sq_pos_of_pos hδ_pos]
    simpa [dist_zero_right] using (by nlinarith [norm_nonneg z, hδ_pos] : ‖z‖ < δ)
  have hz_val : discontinuousParabolicIndicator z = 1 := by
    classical simp [discontinuousParabolicIndicator, z, ht_pos.ne']
  have hz_dist := Metric.mem_ball.mp (hδ z hz_mem)
  rw [hz_val, dist_zero_right, norm_one] at hz_dist
  linarith

/-- Complex conjugation `Complex.conjCLE : ℂ → ℂ` is `ℝ`-Fréchet and `ℝ`-Gâteaux differentiable at
every `z : ℂ`. -/
theorem hasGateauxDerivAt_conjCLE_real (z : ℂ) :
    HasGateauxDerivAt (fun w : ℂ ↦ Complex.conjCLE w) Complex.conjCLE.toContinuousLinearMap z :=
  Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.hasGateauxDerivAt

/-- Complex conjugation `Complex.conjCLE : ℂ → ℂ` is not `ℂ`-Gâteaux differentiable at any point
`z : ℂ`. -/
theorem not_hasTVSGateauxDerivAt_conjCLE_complex (z : ℂ) (L : ℂ →L[ℂ] ℂ) :
    ¬ HasTVSGateauxDerivAt (fun w : ℂ ↦ Complex.conjCLE w) L z := by
  intro hgat
  have h1 : HasTVSDirDerivAt ℂ (fun w : ℂ ↦ Complex.conjCLE w) (L 1) z 1 := hgat 1
  rw [hasTVSDirDerivAt_iff_tendsto_inv_smul_sub] at h1
  have h_real : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using Complex.continuous_ofReal.tendsto 0 |> Tendsto.mono_left <| nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0) using Complex.ofReal_ne_zero.mpr hx
  have h_imag : Tendsto (fun y : ℝ ↦ (y : ℂ) * Complex.I) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun y : ℝ ↦ (y : ℂ) * Complex.I) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y (hy : y ≠ 0)
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hy) Complex.I_ne_zero
  have hlim_re : Tendsto (fun _ : ℝ ↦ (1 : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝 (L 1)) := by
    refine (h1.comp h_real).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
    simp only [Function.comp_def, smul_eq_mul, mul_one, map_add, Complex.conjCLE_apply,
      Complex.conj_ofReal, add_sub_cancel_left]
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hx)
  have hlim_im : Tendsto (fun _ : ℝ ↦ (-1 : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝 (L 1)) := by
    refine (h1.comp h_imag).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : y ≠ 0)
    simp only [Function.comp_def, smul_eq_mul, mul_one, map_add, Complex.conjCLE_apply, map_mul,
      Complex.conj_ofReal, Complex.conj_I, mul_neg, add_sub_cancel_left]
    rw [inv_mul_cancel₀ (mul_ne_zero (Complex.ofReal_ne_zero.mpr hy) Complex.I_ne_zero)]
  have h1_eq_neg1 : (1 : ℂ) = -1 :=
    (tendsto_nhds_unique hlim_re tendsto_const_nhds).symm.trans
      (tendsto_nhds_unique hlim_im tendsto_const_nhds)
  have hre : (1 : ℝ) = -1 := by simpa using congrArg Complex.re h1_eq_neg1
  linarith

/-- Complex conjugation `Complex.conjCLE : ℂ → ℂ` is not `ℂ`-Fréchet differentiable at any point
`z : ℂ`. -/
theorem not_differentiableAt_conjCLE_complex (z : ℂ) :
    ¬ DifferentiableAt ℂ (fun w : ℂ ↦ Complex.conjCLE w) z :=
  fun hdiff ↦ not_hasTVSGateauxDerivAt_conjCLE_complex z (fderiv ℂ _ z)
    hdiff.hasFDerivAt.hasTVSGateauxDerivAt

/-- Separating witness on `EuclideanSpace ℝ (Fin 2)`: `planarParabolicRidge` composed with
`Complex.ofRealCLM` is globally continuous and `ℝ`-Gâteaux differentiable at `0` into `ℂ`, yet
fails to be `ℝ`-Fréchet differentiable at `0`. -/
theorem gateaux_not_frechet_planarParabolicRidge_complex :
    Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ (planarParabolicRidge x : ℂ)) ∧
      HasGateauxDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ (planarParabolicRidge x : ℂ))
        (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) 0 ∧
      ¬ DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ (planarParabolicRidge x : ℂ)) 0 := by
  refine ⟨Complex.continuous_ofReal.comp continuous_planarParabolicRidge, ?_, ?_⟩
  · simpa using
      ContinuousLinearMap.comp_hasGateauxDerivAt Complex.ofRealCLM
        hasGateauxDerivAt_planarParabolicRidge_zero
  · intro hdiff
    have hre : DifferentiableAt ℝ (fun x ↦ (planarParabolicRidge x : ℂ).re) 0 :=
      Complex.reCLM.differentiableAt.comp 0 hdiff
    have heq : (fun x ↦ (planarParabolicRidge x : ℂ).re) = planarParabolicRidge :=
      funext fun x ↦ Complex.ofReal_re (planarParabolicRidge x)
    exact not_differentiableAt_planarParabolicRidge_zero (heq ▸ hre)

end SeparatingCounterexamples

end
