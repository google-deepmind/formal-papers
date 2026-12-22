/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HigherOrderElliptic.EllipticOperator
public import TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Function.Holder
import TauCeti.Analysis.Sobolev.Wkp.Extension
import TauCeti.Analysis.Sobolev.Wkp.Leibniz
import TauCeti.Analysis.Sobolev.Wkp.MeyersSerrin

/-!
# Complex Sobolev Change of Variables, Chain Rule, and Unit-Ball Boundary Flattening Charts
This module develops four ingredients for higher-order elliptic boundary value problems on balls in
`EuclideanSpace ℝ (Fin N)`: (1) `complexWkpCompL` / `complexWkpCompLEquiv`, diffeomorphism
invariance of `complexWkp0Submodule` / `dirichletDomainSubmodule`, and extension by zero; (2) the
inductive higher-order chain rule (`chainRuleCoeff`, `weakMultiDeriv_complexWkpCompL_ae`), adjoint
symbol law, and operator pushforward `pushedEllipticCoeffs`; (3) affine reduction
`browder_dirichlet_ball_resolvent_of_unitBall`; and (4) `C^∞` volume-preserving unit-ball boundary
flattening charts `BallBoundaryChart` and `exists_ballBoundaryChart`.
All results are proved unconditionally under standard Lean axioms.

## References

* Jakub Siemianowski, *Brezis--Kato Type Regularity Results for Higher Order Elliptic
  Operators*, arXiv:2202.11408 (2022) (CC BY 4.0). -/

public section
noncomputable section
namespace HigherOrderElliptic

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology
private abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-! ### 1. Complex Sobolev Change of Variables, Zero-Trace Invariance, and Extension by Zero -/

section ComplexChangeOfVariables

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {U V : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ} {Φ Ψ : E → E} {L L' c c' : ℝ}
/-- Complex Sobolev change-of-variables operator `W^{k,p}(V; ℂ) →L[ℂ] W^{k,p}(U; ℂ)`. -/
def complexWkpCompL (hp : p ≠ ⊤) (hΦ : Wkp.IsChangeOfVariables k U V Φ L c) :
    ComplexWkp μ V p k →L[ℂ] ComplexWkp μ U p k :=
  let _ := hp
  (Wkp.compL hΦ).complexify
@[simp] theorem re_complexWkpCompL (hp : p ≠ ⊤) (hΦ : Wkp.IsChangeOfVariables k U V Φ L c)
    (u : ComplexWkp μ V p k) : (complexWkpCompL hp hΦ u).re = Wkp.compL hΦ u.re :=
  ContinuousLinearMap.complexify_apply_re _ _
@[simp] theorem im_complexWkpCompL (hp : p ≠ ⊤) (hΦ : Wkp.IsChangeOfVariables k U V Φ L c)
    (u : ComplexWkp μ V p k) : (complexWkpCompL hp hΦ u).im = Wkp.compL hΦ u.im :=
  ContinuousLinearMap.complexify_apply_im _ _
theorem toLp_complexWkpCompL_ae (hp : p ≠ ⊤) (hΦ : Wkp.IsChangeOfVariables k U V Φ L c)
    (u : ComplexWkp μ V p k) :
    (ComplexWkp.toLp (complexWkpCompL hp hΦ u) : E → ℂ) =ᵐ[μ.restrict U]
      fun x ↦ ComplexWkp.toLp u (Φ x) := by
  filter_upwards [ComplexWkp.toLp_ae_eq (complexWkpCompL hp hΦ u),
    hΦ.ae_comp (ComplexWkp.toLp_ae_eq u),
    Wkp.value_compL_ae hΦ u.re, Wkp.value_compL_ae hΦ u.im] with x h1 h2 hre him
  rw [h1, re_complexWkpCompL, im_complexWkpCompL, hre, him, h2]
theorem complexWkpCompL_eq_iff (hp : p ≠ ⊤) (hΦ : Wkp.IsChangeOfVariables k U V Φ L c)
    (u : ComplexWkp μ V p k) (w : ComplexWkp μ U p k) :
    complexWkpCompL hp hΦ u = w ↔
      (ComplexWkp.toLp w : E → ℂ) =ᵐ[μ.restrict U] fun x ↦ ComplexWkp.toLp u (Φ x) :=
  ⟨fun hw ↦ hw ▸ toLp_complexWkpCompL_ae hp hΦ u,
    fun hw ↦ ComplexWkp.toLp_injective (Lp.ext ((toLp_complexWkpCompL_ae hp hΦ u).trans hw.symm))⟩
theorem lowerOrderLe_complexWkpCompL (hp : p ≠ ⊤) (hΦ : Wkp.IsChangeOfVariables k U V Φ L c)
    {m : ℕ} (hmk : m ≤ k) (u : ComplexWkp μ V p k) :
    ComplexWkp.lowerOrderLe hmk (complexWkpCompL hp hΦ u) =
      complexWkpCompL hp (hΦ.mono hmk) (ComplexWkp.lowerOrderLe hmk u) := by
  refine ComplexWkp.toLp_injective (Lp.ext ?_); rw [ComplexWkp.toLp_lowerOrderLe]
  filter_upwards [toLp_complexWkpCompL_ae hp hΦ u,
    toLp_complexWkpCompL_ae hp (hΦ.mono hmk) (ComplexWkp.lowerOrderLe hmk u)] with x h1 h2
  rw [h1, h2, ComplexWkp.toLp_lowerOrderLe]
/-- Topological `ℂ`-linear isomorphism `W^{k,p}(V; ℂ) ≃L[ℂ] W^{k,p}(U; ℂ)` from inverse charts. -/
def complexWkpCompLEquiv (hp : p ≠ ⊤) (hΦ : Wkp.IsChangeOfVariables k U V Φ L c)
    (hΨ : Wkp.IsChangeOfVariables k V U Ψ L' c') (hΦΨ : RightInvOn Ψ Φ V)
    (hΨΦ : LeftInvOn Ψ Φ U) : ComplexWkp μ V p k ≃L[ℂ] ComplexWkp μ U p k :=
  let _ := hp
  (Wkp.compLEquiv hΦ hΨ hΦΨ hΨΦ).complexify
@[simp] theorem complexWkpCompLEquiv_apply (hp : p ≠ ⊤) (hΦ : Wkp.IsChangeOfVariables k U V Φ L c)
    (hΨ : Wkp.IsChangeOfVariables k V U Ψ L' c') (hΦΨ : RightInvOn Ψ Φ V)
    (hΨΦ : LeftInvOn Ψ Φ U) (u : ComplexWkp μ V p k) :
    complexWkpCompLEquiv hp hΦ hΨ hΦΨ hΨΦ u = complexWkpCompL hp hΦ u :=
  Complexification.ext
    (by simp [complexWkpCompLEquiv, Wkp.compLEquiv_apply])
    (by simp [complexWkpCompLEquiv, Wkp.compLEquiv_apply])
@[simp] theorem complexWkpCompLEquiv_symm_apply (hp : p ≠ ⊤)
    (hΦ : Wkp.IsChangeOfVariables k U V Φ L c) (hΨ : Wkp.IsChangeOfVariables k V U Ψ L' c')
    (hΦΨ : RightInvOn Ψ Φ V) (hΨΦ : LeftInvOn Ψ Φ U) (u : ComplexWkp μ U p k) :
    (complexWkpCompLEquiv hp hΦ hΨ hΦΨ hΨΦ).symm u = complexWkpCompL hp hΨ u :=
  Complexification.ext
    (by simp [complexWkpCompLEquiv, ContinuousLinearEquiv.complexify_symm,
      Wkp.compLEquiv_symm_apply])
    (by simp [complexWkpCompLEquiv, ContinuousLinearEquiv.complexify_symm,
      Wkp.compLEquiv_symm_apply])
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma pullbackTestFunction (hΦ_diff : ContDiffOn ℝ ∞ Φ U) (hΨ_cont : ContinuousOn Ψ V)
    (hΨ_maps : MapsTo Ψ V U) (hΨΦ : LeftInvOn Ψ Φ U) (φ : 𝓓(V, ℝ)) :
    ∃ ψ : 𝓓(U, ℝ), ∀ x ∈ (U : Set E), ψ x = φ (Φ x) := by
  let K' : Set E := Ψ '' tsupport (φ : E → ℝ)
  have hK'_cpt : IsCompact K' :=
    φ.hasCompactSupport.isCompact.image_of_continuousOn (hΨ_cont.mono φ.tsupport_subset)
  have hK'_sub : K' ⊆ (U : Set E) := by rintro _ ⟨y, hy, rfl⟩; exact hΨ_maps (φ.tsupport_subset hy)
  let g : E → ℝ := (U : Set E).indicator (fun x ↦ φ (Φ x))
  have hsupp : Function.support g ⊆ K' := fun x hx ↦ by
    have hxU : x ∈ (U : Set E) := by by_contra h; exact hx (Set.indicator_of_notMem h _)
    exact ⟨Φ x, subset_tsupport _ fun h0 ↦ hx (by simp [g, Set.indicator_of_mem hxU, h0]), hΨΦ hxU⟩
  refine ⟨⟨g, contDiff_iff_contDiffAt.2 fun x ↦ ?_,
    HasCompactSupport.of_support_subset_isCompact hK'_cpt hsupp,
    (closure_minimal hsupp hK'_cpt.isClosed).trans hK'_sub⟩,
    fun x hx ↦ by change g x = φ (Φ x); exact Set.indicator_of_mem hx _⟩
  by_cases hx : x ∈ (U : Set E)
  · exact (φ.contDiff.contDiffAt.comp x
      (hΦ_diff.contDiffAt (U.isOpen.mem_nhds hx))).congr_of_eventuallyEq
      (by filter_upwards [U.isOpen.mem_nhds hx] with _ hy; exact Set.indicator_of_mem hy _)
  · exact contDiffAt_const.congr_of_eventuallyEq (by
      filter_upwards [hK'_cpt.isClosed.isOpen_compl.mem_nhds fun hm ↦ hx (hK'_sub hm)] with _ hy
      by_contra hne; exact hy (hsupp hne))
private lemma wkp_compL_mem_wkp0Submodule (hΦ : Wkp.IsChangeOfVariables k U V Φ L c)
    (hΦ_diff : ContDiffOn ℝ ∞ Φ U) (hΨ_cont : ContinuousOn Ψ V) (hΨ_maps : MapsTo Ψ V U)
    (hΨΦ : LeftInvOn Ψ Φ U) {u : Wkp μ V p k} (hu : u ∈ wkp0Submodule μ V p k) :
    Wkp.compL hΦ u ∈ wkp0Submodule μ U p k := by
  refine wkp0Submodule_subset_of_isClosed k
    ((wkp0Submodule μ U p k).isClosed.preimage (Wkp.compL hΦ).continuous) (fun φ ↦ ?_) hu
  obtain ⟨ψ, hψ⟩ := pullbackTestFunction hΦ_diff hΨ_cont hΨ_maps hΨΦ φ
  have heq : Wkp.compL (mu := μ) (p := p) hΦ (Wkp.ofTestFunctionₗ k φ) =
      Wkp.ofTestFunctionₗ k ψ := (Wkp.compL_eq_iff hΦ _ _).2 (by
    rw [Wkp.value_ofTestFunctionₗ, Wkp.value_ofTestFunctionₗ]
    filter_upwards [testFunctionLp_apply_ae p ψ,
      hΦ.ae_comp (testFunctionLp_apply_ae (mu := μ) (Omega := V) p φ),
      ae_restrict_mem U.isOpen.measurableSet] with x h1 h2 hxU; rw [h1, h2, hψ x hxU])
  change Wkp.compL (mu := μ) (p := p) hΦ (Wkp.ofTestFunctionₗ k φ) ∈ wkp0Submodule μ U p k
  rw [heq]; exact Wkp.ofTestFunctionₗ_mem_wkp0Submodule k ψ
/-- Smooth diffeomorphisms preserve the complex zero-trace Sobolev space `W^{k,p}_0`. -/
theorem complexWkpCompL_mem_complexWkp0Submodule (hp : p ≠ ⊤)
    (hΦ : Wkp.IsChangeOfVariables k U V Φ L c) (hΦ_diff : ContDiffOn ℝ ∞ Φ U)
    (hΨ_cont : ContinuousOn Ψ V) (hΨ_maps : MapsTo Ψ V U) (hΨΦ : LeftInvOn Ψ Φ U)
    {u : ComplexWkp μ V p k} (hu : u ∈ complexWkp0Submodule μ V p k) :
    complexWkpCompL hp hΦ u ∈ complexWkp0Submodule μ U p k :=
  ⟨re_complexWkpCompL hp hΦ u ▸ wkp_compL_mem_wkp0Submodule hΦ hΦ_diff hΨ_cont hΨ_maps hΨΦ hu.1,
   im_complexWkpCompL hp hΦ u ▸ wkp_compL_mem_wkp0Submodule hΦ hΦ_diff hΨ_cont hΨ_maps hΨΦ hu.2⟩
/-- Smooth diffeomorphisms preserve the higher-order Dirichlet domain `dirichletDomainSubmodule`. -/
theorem complexWkpCompL_mem_dirichletDomainSubmodule {m : ℕ} (hp : p ≠ ⊤)
    (hΦ : Wkp.IsChangeOfVariables (2 * m) U V Φ L c) (hΦ_diff : ContDiffOn ℝ ∞ Φ U)
    (hΨ_cont : ContinuousOn Ψ V) (hΨ_maps : MapsTo Ψ V U) (hΨΦ : LeftInvOn Ψ Φ U)
    {u : ComplexWkp μ V p (2 * m)} (hu : u ∈ dirichletDomainSubmodule μ V p m) :
    complexWkpCompL hp hΦ u ∈ dirichletDomainSubmodule μ U p m := by
  rw [mem_dirichletDomainSubmodule_iff, hasZeroDirichletTraceM_def] at hu ⊢
  rw [lowerOrderLe_complexWkpCompL hp hΦ (Nat.le_mul_of_pos_left m two_pos) u]
  exact complexWkpCompL_mem_complexWkp0Submodule hp
    (hΦ.mono (Nat.le_mul_of_pos_left m two_pos)) hΦ_diff hΨ_cont hΨ_maps hΨΦ hu
private lemma indicator_toLp_ae_eq (u : ComplexWkp μ U p k) :
    (U : Set E).indicator (ComplexWkp.toLp u) =ᵐ[μ.restrict V]
      fun x ↦ (((U : Set E).indicator (Wkp.value k u.re : E → ℝ) x : ℝ) : ℂ) +
        Complex.I * (((U : Set E).indicator (Wkp.value k u.im : E → ℝ) x : ℝ) : ℂ) := by
  filter_upwards [ae_restrict_of_ae ((ae_restrict_iff' U.isOpen.measurableSet).1
    (ComplexWkp.toLp_ae_eq u))] with x hx
  by_cases hxU : x ∈ (U : Set E) <;> simp [hxU, hx]
/-- Extension by zero across an artificial boundary for `ComplexWkp`. -/
theorem exists_complexWkp_toLp_ae_eq_indicator_of_isClosed {K : Set E} (hK : IsClosed K)
    (hKV : (V : Set E) ∩ K ⊆ U) (k : ℕ) (u : ComplexWkp μ U p k)
    (hu : ∀ᵐ x ∂μ.restrict U, x ∉ K → ComplexWkp.toLp u x = 0) :
    ∃ w : ComplexWkp μ V p k,
      (ComplexWkp.toLp w : E → ℂ) =ᵐ[μ.restrict V] (U : Set E).indicator (ComplexWkp.toLp u) := by
  obtain ⟨wre, hwre⟩ := Wkp.exists_value_ae_eq_indicator_of_isClosed hK hKV k u.re
    (by filter_upwards [hu, ComplexWkp.toLp_ae_eq u] with x hx hlp hxK
        simpa using congrArg Complex.re (hlp.symm.trans (hx hxK)))
  obtain ⟨wim, hwim⟩ := Wkp.exists_value_ae_eq_indicator_of_isClosed hK hKV k u.im
    (by filter_upwards [hu, ComplexWkp.toLp_ae_eq u] with x hx hlp hxK
        simpa using congrArg Complex.im (hlp.symm.trans (hx hxK)))
  exact ⟨⟨wre, wim⟩, by
    filter_upwards [ComplexWkp.toLp_ae_eq (⟨wre, wim⟩ : ComplexWkp μ V p k),
      hwre, hwim, indicator_toLp_ae_eq (V := V) u] with x h1 h2 h3 h4; rw [h1, h2, h3, h4]⟩
/-- Extension by zero for `complexWkp0Submodule` under open inclusion `U ≤ V`. -/
theorem exists_mem_complexWkp0Submodule_toLp_ae_eq_indicator_le (hUV : U ≤ V) (k : ℕ)
    {u : ComplexWkp μ U p k} (hu : u ∈ complexWkp0Submodule μ U p k) :
    ∃ w ∈ complexWkp0Submodule μ V p k,
      (ComplexWkp.toLp w : E → ℂ) =ᵐ[μ.restrict V] (U : Set E).indicator (ComplexWkp.toLp u) := by
  let wre := Wkp0.extendByZeroₗᵢ hUV k ⟨u.re, hu.1⟩
  let wim := Wkp0.extendByZeroₗᵢ hUV k ⟨u.im, hu.2⟩
  have hsub := SetLike.coe_subset_coe.2 hUV
  exact ⟨⟨wre.val, wim.val⟩, ⟨wre.property, wim.property⟩, by
    filter_upwards [ComplexWkp.toLp_ae_eq (⟨wre.val, wim.val⟩ : ComplexWkp μ V p k),
      (Wkp0.value_extendByZeroₗᵢ hUV k ⟨u.re, hu.1⟩ ▸
        coeFn_extendByZeroLpₗᵢ ℝ U.isOpen.measurableSet.nullMeasurableSet hsub (Wkp.value k u.re)),
      (Wkp0.value_extendByZeroₗᵢ hUV k ⟨u.im, hu.2⟩ ▸
        coeFn_extendByZeroLpₗᵢ ℝ U.isOpen.measurableSet.nullMeasurableSet hsub (Wkp.value k u.im)),
      indicator_toLp_ae_eq (V := V) u] with x h1 h2 h3 h4; rw [h1, h2, h3, h4]⟩
/-- Under `U ≤ V`, extending an element of `dirichletDomainSubmodule U` by zero preserves
membership in `dirichletDomainSubmodule V`. -/
theorem mem_dirichletDomainSubmodule_of_toLp_ae_eq_indicator_le (hUV : U ≤ V) {m : ℕ}
    {u : ComplexWkp μ U p (2 * m)} (hu : u ∈ dirichletDomainSubmodule μ U p m)
    {w : ComplexWkp μ V p (2 * m)}
    (hw : (ComplexWkp.toLp w : E → ℂ) =ᵐ[μ.restrict V] (U : Set E).indicator (ComplexWkp.toLp u)) :
    w ∈ dirichletDomainSubmodule μ V p m := by
  rw [mem_dirichletDomainSubmodule_iff, hasZeroDirichletTraceM_def] at hu ⊢
  obtain ⟨z, hz, hz_ae⟩ := exists_mem_complexWkp0Submodule_toLp_ae_eq_indicator_le hUV m hu
  rwa [show ComplexWkp.lowerOrderLe (Nat.le_mul_of_pos_left m two_pos) w = z from
    ComplexWkp.toLp_injective (Lp.ext (by
      rw [ComplexWkp.toLp_lowerOrderLe]
      exact hw.trans (by simpa [ComplexWkp.toLp_lowerOrderLe] using hz_ae.symm)))]
private lemma exists_wkp_indicator_mul {η : E → ℝ} (hη : ContDiff ℝ ∞ η)
    (hη_cpt : HasCompactSupport η) (hVK : (V : Set E) ∩ tsupport η ⊆ U) (k : ℕ)
    (u : Wkp μ U p k) : ∃ w : Wkp μ V p k, (Wkp.value k w : E → ℝ) =ᵐ[μ.restrict V]
      (U : Set E).indicator (fun x ↦ η x * Wkp.value k u x) := by
  obtain ⟨uη, huη⟩ := Wkp.exists_value_ae_eq_mul_of_hasCompactSupport k hη hη_cpt u
  obtain ⟨w, hw⟩ := Wkp.exists_value_ae_eq_indicator_of_isClosed (isClosed_tsupport η) hVK k uη
    (huη.mono fun x hx hxK ↦ by
      rw [hx]; dsimp only; rw [image_eq_zero_of_notMem_tsupport hxK, zero_mul])
  exact ⟨w, hw.trans (by
    filter_upwards [ae_restrict_of_ae ((ae_restrict_iff' U.isOpen.measurableSet).1 huη)] with x hx
    by_cases hxU : x ∈ (U : Set E) <;> simp [hxU, hx])⟩
private lemma wkp_mem_wkp0Submodule_of_value_ae_eq_indicator_mul {η : E → ℝ}
    (hη : ContDiff ℝ ∞ η) (hη_cpt : HasCompactSupport η)
    (hUK : (U : Set E) ∩ tsupport η ⊆ V) (hVK : (V : Set E) ∩ tsupport η ⊆ U) (k : ℕ)
    {u : Wkp μ U p k} (hu : u ∈ wkp0Submodule μ U p k) {w : Wkp μ V p k}
    (hw : (Wkp.value k w : E → ℝ) =ᵐ[μ.restrict V]
      (U : Set E).indicator (fun x ↦ η x * Wkp.value k u x)) : w ∈ wkp0Submodule μ V p k := by
  choose toFun htoFun using exists_wkp_indicator_mul (μ := μ) (U := U) (V := V) (p := p)
    hη hη_cpt hVK k
  have hU_ae : ∀ {P : E → Prop}, (∀ᵐ x ∂μ.restrict U, P x) →
      ∀ᵐ x ∂μ.restrict V, x ∈ (U : Set E) → P x :=
    fun h ↦ ae_restrict_of_ae ((ae_restrict_iff' U.isOpen.measurableSet).1 h)
  let Tₗ : Wkp μ U p k →ₗ[ℝ] Wkp μ V p k :=
    { toFun := toFun
      map_add' := fun u₁ u₂ ↦ Wkp.ext k (Lp.ext (by
        rw [Wkp.value_add]
        filter_upwards [htoFun (u₁ + u₂), htoFun u₁, htoFun u₂,
          Lp.coeFn_add (Wkp.value k (toFun u₁)) (Wkp.value k (toFun u₂)),
          hU_ae (Lp.coeFn_add (Wkp.value k u₁) (Wkp.value k u₂))] with x h1 h2 h3 h4 h5
        rw [h1, h4, Pi.add_apply, h2, h3]; by_cases hx : x ∈ (U : Set E)
        · simp only [Set.indicator_of_mem hx, Wkp.value_add, h5 hx, Pi.add_apply, mul_add]
        · simp [hx]))
      map_smul' := fun r v ↦ Wkp.ext k (Lp.ext (by
        rw [Wkp.value_smul, RingHom.id_apply]
        filter_upwards [htoFun (r • v), htoFun v, Lp.coeFn_smul r (Wkp.value k (toFun v)),
          hU_ae (Lp.coeFn_smul r (Wkp.value k v))] with x h1 h2 h3 h4
        rw [h1, h3, Pi.smul_apply, h2]; by_cases hx : x ∈ (U : Set E)
        · simp only [Set.indicator_of_mem hx, Wkp.value_smul, h4 hx, Pi.smul_apply,
          smul_eq_mul]; ring
        · simp [hx])) }
  obtain ⟨M, hM⟩ := hη.continuous.norm.bddAbove_range_of_hasCompactSupport hη_cpt.norm
  have hC0 : 0 ≤ max 0 M := le_max_left 0 M
  have hη_le : ∀ x, |η x| ≤ max 0 M := fun x ↦
    (by simpa [Real.norm_eq_abs] using hM ⟨x, rfl⟩ : |η x| ≤ M).trans (le_max_right 0 M)
  have hcont : Continuous Tₗ := LinearMap.continuous_of_seq_closed_graph Tₗ fun vn v y hv hy ↦ by
    have hval : ∀ {Ω : Opens E} {un : ℕ → Wkp μ Ω p k} {u₀}, Tendsto un atTop (𝓝 u₀) →
        Tendsto (fun n ↦ Wkp.value k (un n)) atTop (𝓝 (Wkp.value k u₀)) := fun {Ω _ _} h ↦ by
      simpa [Function.comp_def, Wkp.valueL_apply] using
        ((Wkp.valueL (mu := μ) (Omega := Ω) (p := p) k).continuous.tendsto _).comp h
    refine Wkp.ext k (tendsto_nhds_unique (hval hy) (tendsto_iff_norm_sub_tendsto_zero.2 <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (by simpa using (tendsto_iff_norm_sub_tendsto_zero.1 (hval hv)).const_mul (max 0 M))))
    rw [Lp.norm_def, Lp.norm_def]; let dU := Wkp.value k (vn n) - Wkp.value k v
    have hsub : ((Wkp.value k (Tₗ (vn n)) - Wkp.value k (Tₗ v) : Lp ℝ p (μ.restrict V)) : E → ℝ)
        =ᵐ[μ.restrict V] (U : Set E).indicator (fun x ↦ η x * (dU : E → ℝ) x) := by
      filter_upwards [Lp.coeFn_sub (Wkp.value k (Tₗ (vn n))) (Wkp.value k (Tₗ v)), htoFun (vn n),
        htoFun v, hU_ae (Lp.coeFn_sub (Wkp.value k (vn n)) (Wkp.value k v))] with x h1 h2 h3 h4
      rw [h1, Pi.sub_apply]; change (Wkp.value k (toFun (vn n)) : E → ℝ) x -
        (Wkp.value k (toFun v) : E → ℝ) x = _; rw [h2, h3]
      by_cases hx : x ∈ (U : Set E)
      · simp only [Set.indicator_of_mem hx, dU, h4 hx, Pi.sub_apply]; ring
      · simp [hx]
    have hle : eLpNorm (Wkp.value k (Tₗ (vn n)) - Wkp.value k (Tₗ v)) p (μ.restrict V) ≤
        ENNReal.ofReal (max 0 M) * eLpNorm dU p (μ.restrict U) := by
      rw [eLpNorm_congr_ae hsub]
      calc _ ≤ eLpNorm _ p μ := eLpNorm_mono_measure _ Measure.restrict_le_self
        _ = eLpNorm (fun x ↦ η x * (dU : E → ℝ) x) p (μ.restrict U) :=
            eLpNorm_indicator_eq_eLpNorm_restrict U.isOpen.measurableSet.nullMeasurableSet
        _ ≤ eLpNorm (max 0 M • (dU : E → ℝ)) p (μ.restrict U) := eLpNorm_mono_ae
            (hη.continuous.aestronglyMeasurable.restrict.mul (Lp.aestronglyMeasurable dU))
            (Eventually.of_forall fun x ↦ by
              simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hC0]
              exact mul_le_mul_of_nonneg_right (hη_le x) (abs_nonneg _))
        _ = ENNReal.ofReal (max 0 M) * eLpNorm dU p (μ.restrict U) := by
            rw [eLpNorm_const_smul, Real.eNorm_of_nonneg hC0]
    exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _))
      hle).trans_eq (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0])
  rw [show w = Tₗ u from Wkp.ext k (Lp.ext (hw.trans (htoFun u).symm))]
  refine wkp0Submodule_subset_of_isClosed k ((wkp0Submodule μ V p k).isClosed.preimage hcont)
    (fun φ ↦ ?_) hu
  have hsupp : Function.support (fun x ↦ η x * φ x) ⊆ tsupport η ∩ tsupport (φ : E → ℝ) :=
    fun _ hx ↦ ⟨subset_tsupport η (left_ne_zero_of_mul hx),
      subset_tsupport _ (right_ne_zero_of_mul hx)⟩
  let ψ : 𝓓(V, ℝ) := ⟨fun x ↦ η x * φ x, hη.mul φ.contDiff,
    .of_support_subset_isCompact hη_cpt.isCompact (hsupp.trans Set.inter_subset_left),
    (closure_minimal hsupp ((isClosed_tsupport η).inter (isClosed_tsupport _))).trans
      fun _ ⟨hxη, hxφ⟩ ↦ hUK ⟨φ.tsupport_subset hxφ, hxη⟩⟩
  have hTφ : Tₗ (Wkp.ofTestFunctionₗ k φ) = Wkp.ofTestFunctionₗ k ψ := Wkp.ext k (Lp.ext (by
    have hφ_ae : (Wkp.value k (Wkp.ofTestFunctionₗ (mu := μ) (Omega := U) (p := p) k φ) : E → ℝ)
        =ᵐ[μ.restrict U] φ := by
      rw [Wkp.value_ofTestFunctionₗ]; exact testFunctionLp_apply_ae (mu := μ) (Omega := U) p φ
    rw [Wkp.value_ofTestFunctionₗ]
    filter_upwards [htoFun (Wkp.ofTestFunctionₗ k φ), testFunctionLp_apply_ae (mu := μ)
      (Omega := V) p ψ, hU_ae hφ_ae, ae_restrict_mem V.isOpen.measurableSet] with x h1 h2 h3 hxV
    change (Wkp.value k (toFun (Wkp.ofTestFunctionₗ k φ)) : E → ℝ) x = _; rw [h1, h2]
    change (U : Set E).indicator (fun y ↦ η y * Wkp.value k
      (Wkp.ofTestFunctionₗ (mu := μ) (Omega := U) (p := p) k φ) y) x = η x * φ x
    by_cases hxU : x ∈ (U : Set E)
    · rw [Set.indicator_of_mem hxU, h3 hxU]
    · rw [Set.indicator_of_notMem hxU,
        image_eq_zero_of_notMem_tsupport fun hm ↦ hxU (hVK ⟨hxV, hm⟩), zero_mul]))
  change Tₗ (Wkp.ofTestFunctionₗ k φ) ∈ wkp0Submodule μ V p k
  rw [hTφ]; exact Wkp.ofTestFunctionₗ_mem_wkp0Submodule k ψ
/-- Cutoff-localized extension by zero preserves `dirichletDomainSubmodule` across open sets. -/
theorem exists_mem_dirichletDomainSubmodule_toLp_ae_eq_indicator_mul {m : ℕ} {η : E → ℝ}
    (hη : ContDiff ℝ ∞ η) (hη_cpt : HasCompactSupport η)
    (hUK : (U : Set E) ∩ tsupport η ⊆ V) (hVK : (V : Set E) ∩ tsupport η ⊆ U)
    {u : ComplexWkp μ U p (2 * m)} (hu : u ∈ dirichletDomainSubmodule μ U p m) :
    ∃ w ∈ dirichletDomainSubmodule μ V p m,
      (ComplexWkp.toLp w : E → ℂ) =ᵐ[μ.restrict V]
        (U : Set E).indicator (fun x ↦ (η x : ℂ) * ComplexWkp.toLp u x) := by
  rw [mem_dirichletDomainSubmodule_iff, hasZeroDirichletTraceM_def] at hu
  obtain ⟨wre, hwre⟩ := exists_wkp_indicator_mul (μ := μ) (U := U) (V := V) (p :=
    p) hη hη_cpt hVK (2 * m) u.re
  obtain ⟨wim, hwim⟩ := exists_wkp_indicator_mul (μ := μ) (U := U) (V := V) (p :=
    p) hη hη_cpt hVK (2 * m) u.im
  have hm := Nat.le_mul_of_pos_left m two_pos
  have hvl : ∀ {Ω : Opens E} (z : ComplexWkp μ Ω p (2 * m)),
      Wkp.value m (ComplexWkp.lowerOrderLe hm z).re = Wkp.value (2 * m) z.re ∧
      Wkp.value m (ComplexWkp.lowerOrderLe hm z).im = Wkp.value (2 * m) z.im := fun z ↦ by
    have heq := (ComplexWkp.toLp_ae_eq (ComplexWkp.lowerOrderLe hm z)).symm.trans
      ((by rw [ComplexWkp.toLp_lowerOrderLe] :
        (ComplexWkp.toLp (ComplexWkp.lowerOrderLe hm z) : E → ℂ) =ᵐ[_] _).trans
          (ComplexWkp.toLp_ae_eq z))
    exact ⟨Lp.ext (heq.mono fun _ h ↦ by simpa using congrArg Complex.re h),
      Lp.ext (heq.mono fun _ h ↦ by simpa using congrArg Complex.im h)⟩
  refine ⟨⟨wre, wim⟩, mem_dirichletDomainSubmodule_iff.2
    ⟨wkp_mem_wkp0Submodule_of_value_ae_eq_indicator_mul hη hη_cpt hUK hVK m hu.1
        (by simpa only [(hvl ⟨wre, wim⟩).1, (hvl u).1] using hwre),
     wkp_mem_wkp0Submodule_of_value_ae_eq_indicator_mul hη hη_cpt hUK hVK m hu.2
        (by simpa only [(hvl ⟨wre, wim⟩).2, (hvl u).2] using hwim)⟩, ?_⟩
  filter_upwards [ComplexWkp.toLp_ae_eq (⟨wre, wim⟩ : ComplexWkp μ V p (2 * m)), hwre, hwim,
    ae_restrict_of_ae ((ae_restrict_iff' U.isOpen.measurableSet).1 (ComplexWkp.toLp_ae_eq u))]
    with x h1 h2 h3 h4
  rw [h1, h2, h3]; by_cases hx : x ∈ (U : Set E)
  · simp only [Set.indicator_of_mem hx, h4 hx]; push_cast; ring
  · simp [hx]

end ComplexChangeOfVariables

/-- Weak multi-index derivatives of an extension by zero agree a.e. with indicator extension. -/
theorem weakMultiDeriv_ae_eq_indicator_of_isClosed {N : ℕ}
    {U V : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsClosed K) (hKV : (V : Set _) ∩ K ⊆ U)
    {u : ComplexWkp volume U p k} {w : ComplexWkp volume V p k}
    (hu : ∀ᵐ x ∂volume.restrict (U : Set _), x ∉ K → ComplexWkp.toLp u x = 0)
    (hw : (ComplexWkp.toLp w : _ → ℂ) =ᵐ[volume.restrict (V : Set _)]
      (U : Set _).indicator (ComplexWkp.toLp u))
    (α : MultiIndex N) (hα : MultiIndex.degree α ≤ k) :
    (weakMultiDeriv α hα w : _ → ℂ) =ᵐ[volume.restrict (V : Set _)]
      (U : Set _).indicator (weakMultiDeriv α hα u) := by
  let W₁ : Opens (Euc N) := V ⊓ U; let W₂ : Opens (Euc N) := V ⊓ ⟨Kᶜ, hK.isOpen_compl⟩
  have h1V : W₁ ≤ V := inf_le_left; have h1U : W₁ ≤ U := inf_le_right; have h2V : W₂ ≤ V :=
    inf_le_left
  have hres₁ : ComplexWkp.restrictL h1V k w = ComplexWkp.restrictL h1U k u :=
    ComplexWkp.toLp_injective (Lp.ext (by
      filter_upwards [ComplexWkp.toLp_restrictL_ae h1V k w, ComplexWkp.toLp_restrictL_ae h1U k u,
        ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 h1V) hw,
        ae_restrict_mem W₁.isOpen.measurableSet] with x h1 h2 h3 hx
      rw [h1, h2, h3, Set.indicator_of_mem hx.2]))
  have hd₁ : (weakMultiDeriv α hα w : _ →
    ℂ) =ᵐ[volume.restrict (W₁ : Set _)] weakMultiDeriv α hα u := by
    filter_upwards [weakMultiDeriv_restrictL h1V α hα w, weakMultiDeriv_restrictL h1U α hα u]
      with x h1 h2; rw [← h1, congrArg (weakMultiDeriv α hα) hres₁, h2]
  have hres₂ : ComplexWkp.restrictL h2V k w = 0 := ComplexWkp.toLp_injective (Lp.ext (by
    have h0 : ComplexWkp.toLp (0 : ComplexWkp volume W₂ p k) = 0 := map_zero _
    filter_upwards [ComplexWkp.toLp_restrictL_ae h2V k w,
      ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 h2V) hw,
      ae_restrict_of_ae ((ae_restrict_iff' U.isOpen.measurableSet).1 hu),
      ae_restrict_mem W₂.isOpen.measurableSet,
      Lp.coeFn_zero ℂ p (volume.restrict (W₂ : Set (Euc N)))] with x h1 h2 h3 hx hz
    rw [h0, hz, Pi.zero_apply, h1, h2]; by_cases hxU : x ∈ (U : Set _)
    · rw [Set.indicator_of_mem hxU, h3 hxU hx.2]
    · exact Set.indicator_of_notMem hxU _))
  have hd₂ : (weakMultiDeriv α hα w : _ → ℂ) =ᵐ[volume.restrict (W₂ : Set _)] 0 := by
    have h0 : weakMultiDeriv α hα (ComplexWkp.restrictL h2V k w) = 0 := by rw [hres₂, map_zero]
    filter_upwards [weakMultiDeriv_restrictL h2V α hα w,
      Lp.coeFn_zero ℂ p (volume.restrict (W₂ : Set (Euc N)))] with x h1 h2; rw [← h1, h0, h2]
  filter_upwards [ae_restrict_of_ae ((ae_restrict_iff' W₁.isOpen.measurableSet).1 hd₁),
    ae_restrict_of_ae ((ae_restrict_iff' W₂.isOpen.measurableSet).1 hd₂),
    ae_restrict_mem V.isOpen.measurableSet] with x h1 h2 hxV
  by_cases hxU : x ∈ (U : Set _)
  · rw [Set.indicator_of_mem hxU, h1 ⟨hxV, hxU⟩]
  · rw [Set.indicator_of_notMem hxU]; exact h2 ⟨hxV, fun hm ↦ hxU (hKV ⟨hxV, hm⟩)⟩

/-! ### 2. Higher-Order Chain Rule, Symbol Transformation, and Operator Pushforward -/

section HigherOrderChainRule

variable {N : ℕ} {U V : Opens (EuclideanSpace ℝ (Fin N))}
  {Φ Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {L L' c c' : ℝ}
/-- Recursive scalar chain-rule coefficients along a coordinate derivative list `l`:
`D^l (f ∘ Φ)(x) = ∑_{|γ| ≤ l.length} chainRuleListCoeff Φ l γ x • (D^γ f)(Φ x)`. -/
def chainRuleListCoeff (Φ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) :
    List (Fin N) → MultiIndex N → EuclideanSpace ℝ (Fin N) → ℝ
  | [], δ, _ => if δ = 0 then 1 else 0
  | i :: js, δ, x => fderiv ℝ (chainRuleListCoeff Φ js δ) x (EuclideanSpace.single i 1) +
      ∑ j : Fin N, if 0 < δ j then
        chainRuleListCoeff Φ js (δ - Pi.single j 1) x * fderiv ℝ Φ x (EuclideanSpace.single i 1) j
      else 0
/-- Multi-index chain-rule coefficient `c^Φ_{β,γ}(x)` for `D^β (f ∘ Φ)(x)`. -/
def chainRuleCoeff (Φ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (β γ : MultiIndex N) : EuclideanSpace ℝ (Fin N) → ℝ :=
  chainRuleListCoeff Φ (multiIndexCoordList β) γ
theorem chainRuleCoeff_def (Φ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (β γ : MultiIndex N) :
    chainRuleCoeff Φ β γ = chainRuleListCoeff Φ (multiIndexCoordList β) γ := by rfl
@[simp]
theorem chainRuleCoeff_zero (Φ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (γ : MultiIndex N) (x : EuclideanSpace ℝ (Fin N)) :
    chainRuleCoeff Φ 0 γ x = if γ = 0 then 1 else 0 := by
  simp [chainRuleCoeff_def, chainRuleListCoeff]
private lemma single_one_le_of_pos {δ : MultiIndex N} {j : Fin N} (hj : 0 < δ j) :
    Pi.single j 1 ≤ δ := fun k ↦ by
  by_cases hkj : k = j
  · subst hkj; simpa using Nat.succ_le_of_lt hj
  · simp [hkj]
private lemma degree_sub_single_one {δ : MultiIndex N} {j : Fin N} (hj : 0 < δ j) :
    MultiIndex.degree (δ - Pi.single j 1) + 1 = MultiIndex.degree δ := by
  rw [MultiIndex.degree_sub (single_one_le_of_pos hj), MultiIndex.degree_single]
  have := hj.trans_le (MultiIndex.apply_le_degree δ j); omega
private lemma chainRuleListCoeff_eq_zero_of_lt (Φ : Euc N → Euc N) :
    ∀ (l : List (Fin N)) (δ : MultiIndex N), l.length < MultiIndex.degree δ →
      chainRuleListCoeff Φ l δ = 0
  | [], δ, hlt => funext fun _ ↦ by
      have hne : δ ≠ 0 := by rintro rfl; simp at hlt
      simp [chainRuleListCoeff, hne]
  | i :: js, δ, hlt => funext fun x ↦ by
      have h1 := chainRuleListCoeff_eq_zero_of_lt Φ js δ (by simp at hlt; omega)
      have h2 : ∀ j : Fin N, (if 0 < δ j then chainRuleListCoeff Φ js (δ - Pi.single j 1) x *
          fderiv ℝ Φ x (EuclideanSpace.single i 1) j else 0) = 0 := fun j ↦ by
        split_ifs with hj
        · have := degree_sub_single_one hj
          simp [chainRuleListCoeff_eq_zero_of_lt Φ js (δ - Pi.single j 1) (by simp at hlt; omega)]
        · rfl
      simp [chainRuleListCoeff, h1, h2]
theorem chainRuleCoeff_eq_zero_of_lt (Φ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    {β γ : MultiIndex N} (h : MultiIndex.degree β < MultiIndex.degree γ) :
    chainRuleCoeff Φ β γ = 0 :=
  chainRuleListCoeff_eq_zero_of_lt Φ (multiIndexCoordList β) γ
    (by simpa [length_multiIndexCoordList] using h)
private lemma contDiffOn_proj_comp {m : ℕ} {Ω : Set (Euc N)} {g : Euc N → Euc N}
    (hg : ContDiffOn ℝ (m : ℕ) g Ω) (j : Fin N) : ContDiffOn ℝ (m : ℕ) (fun x ↦ g x j) Ω :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn hg
private lemma contDiffOn_chainRuleListCoeff_of_le {Ω : Set (Euc N)} (hΩ : IsOpen Ω) :
    ∀ (l : List (Fin N)) (m : ℕ) (δ : MultiIndex N),
      ContDiffOn ℝ (m + l.length : ℕ) Φ Ω → ContDiffOn ℝ (m : ℕ) (chainRuleListCoeff Φ l δ) Ω
  | [], m, δ, _ => by
      simpa [chainRuleListCoeff] using (contDiffOn_const : ContDiffOn ℝ (m : ℕ)
        (fun _ : Euc N ↦ if δ = 0 then (1 : ℝ) else 0) Ω)
  | i :: js, m, δ, hΦ => by
      have hΦ' : ContDiffOn ℝ ((m + 1) + js.length : ℕ) Φ Ω := by
        simpa [List.length_cons, add_assoc, add_comm, add_left_comm] using hΦ
      have hfdΦ : ContDiffOn ℝ (m : ℕ) (fun x ↦ fderiv ℝ Φ x (EuclideanSpace.single i 1)) Ω :=
        ((hΦ'.of_le (m := (m + 1 : ℕ)) (by exact_mod_cast Nat.le_add_right (m + 1) js.length))
          |>.fderiv_of_isOpen hΩ (m := m) (by norm_cast)).clm_apply contDiffOn_const
      refine (((contDiffOn_chainRuleListCoeff_of_le hΩ js (m + 1) δ hΦ').fderiv_of_isOpen hΩ
        (m := m) (by norm_cast)).clm_apply contDiffOn_const).add (ContDiffOn.sum fun j _ ↦ ?_)
      by_cases hj : 0 < δ j
      · simp only [hj, ↓reduceIte]
        exact ((contDiffOn_chainRuleListCoeff_of_le hΩ js (m + 1) (δ - Pi.single j 1) hΦ').of_le
          (by exact_mod_cast Nat.le_succ m)).mul (contDiffOn_proj_comp hfdΦ j)
      · simp only [hj, ↓reduceIte]; exact contDiffOn_const
theorem contDiffOn_chainRuleCoeff_of_le {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {m : ℕ} (β γ : MultiIndex N) (hΦ : ContDiffOn ℝ (m + MultiIndex.degree β : ℕ) Φ Ω) :
    ContDiffOn ℝ (m : ℕ) (chainRuleCoeff Φ β γ) Ω :=
  contDiffOn_chainRuleListCoeff_of_le hΩ (multiIndexCoordList β) m γ
    (by simpa [length_multiIndexCoordList] using hΦ)
theorem contDiffOn_chainRuleCoeff {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    (hΦ : ContDiffOn ℝ ∞ Φ Ω) (β γ : MultiIndex N) :
    ContDiffOn ℝ ∞ (chainRuleCoeff Φ β γ) Ω :=
  contDiffOn_infty.2 fun _ ↦
    contDiffOn_chainRuleCoeff_of_le hΩ β γ (hΦ.of_le (by exact_mod_cast le_top))
private lemma coordMultiDeriv_const_eq_zero (c : ℝ) {α : MultiIndex N} (hα : α ≠ 0) (x : Euc N) :
    coordMultiDeriv α (fun _ : Euc N ↦ c) x = 0 := by
  have hlen : (multiIndexCoordList α).length ≠ 0 := by
    rw [length_multiIndexCoordList]; exact mt MultiIndex.eq_zero_of_degree_eq_zero hα
  rw [coordMultiDeriv_def, coordinateDeriv_eq_iteratedFDeriv_of_contDiffAt _ contDiffAt_const,
    iteratedFDeriv_const_of_ne hlen]; simp
private lemma coordMultiDeriv_finset_sum {ι : Type*} (s : Finset ι) (F : ι → Euc N → ℝ)
    (α : MultiIndex N) {x : Euc N} (hF : ∀ j ∈ s, ContDiffAt ℝ (MultiIndex.degree α : ℕ) (F j) x) :
    coordMultiDeriv α (fun y ↦ ∑ j ∈ s, F j y) x = ∑ j ∈ s, coordMultiDeriv α (F j) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      by_cases hα : α = 0
      · subst hα; simp [coordMultiDeriv_zero]
      · simpa using coordMultiDeriv_const_eq_zero 0 hα x
  | @insert a s ha ih =>
      rw [show (fun y ↦ ∑ j ∈ insert a s, F j y) = F a + (fun y ↦ ∑ j ∈ s, F j y) from
          funext fun y ↦ by simp [Finset.sum_insert ha],
        coordMultiDeriv_add α (hF a (Finset.mem_insert_self a s))
          (ContDiffAt.sum fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)),
        ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj), Finset.sum_insert ha]
private lemma exists_bound_coordMultiDeriv_chainRuleListCoeff {k : ℕ}
    (hΦ : Wkp.IsChangeOfVariables k U V Φ L c) :
    ∀ (l : List (Fin N)) (α δ : MultiIndex N), MultiIndex.degree α + l.length ≤ k →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ (U : Set (Euc N)),
        |coordMultiDeriv α (chainRuleListCoeff Φ l δ) x| ≤ M
  | [], α, δ, _ => by
      by_cases hα : α = 0
      · subst hα; exact ⟨1, zero_le_one, fun _ _ ↦ by
          rw [coordMultiDeriv_zero]; simp only [chainRuleListCoeff]; split_ifs <;> norm_num⟩
      · exact ⟨0, le_rfl, fun x _ ↦ by
          simp [chainRuleListCoeff, coordMultiDeriv_const_eq_zero _ hα x]⟩
  | i :: js, α, δ, hlen => by
      let dα := MultiIndex.degree α; let eᵢ : Euc N := EuclideanSpace.single i 1
      have hΦ_diff : ContDiffOn ℝ ((dα + 1) + js.length : ℕ) Φ U :=
        hΦ.contDiffOn.of_le (by exact_mod_cast (by simp at hlen; omega : (dα + 1) + js.length ≤ k))
      have hjs_c : ∀ δ', ContDiffOn ℝ (dα + 1 : ℕ) (chainRuleListCoeff Φ js δ') U :=
        fun δ' ↦ contDiffOn_chainRuleListCoeff_of_le U.isOpen js (dα + 1) δ' hΦ_diff
      have hjs_at : ∀ δ' {x}, x ∈ (U : Set _) →
          ContDiffAt ℝ (dα : ℕ) (chainRuleListCoeff Φ js δ') x := fun δ' {_} hx ↦
        ((hjs_c δ').of_le (m := (dα : ℕ)) (by exact_mod_cast Nat.le_succ dα)).contDiffAt
          (U.isOpen.mem_nhds hx)
      obtain ⟨M₁, hM₁0, hM₁⟩ := exists_bound_coordMultiDeriv_chainRuleListCoeff hΦ js
        (α + Pi.single i 1) δ (by rw [MultiIndex.degree_add,
          MultiIndex.degree_single]; simp at hlen; omega)
      have hfdΦ_diff : ContDiffOn ℝ (dα : ℕ) (fun y ↦ fderiv ℝ Φ y eᵢ) U :=
        ((hΦ_diff.of_le (m := (dα + 1 : ℕ)) (by exact_mod_cast Nat.le_add_right (dα + 1) js.length))
          |>.fderiv_of_isOpen U.isOpen (m := dα) (by norm_cast)).clm_apply contDiffOn_const
      have hΦ_cb : ∀ (j : Fin N) (β : MultiIndex N), MultiIndex.degree β ≤ dα →
          ∀ x ∈ (U : Set _), |coordMultiDeriv β (fun y ↦ fderiv ℝ Φ y eᵢ j) x| ≤ max 0 L :=
        fun j β hβ x hx ↦ by
          let pj := EuclideanSpace.proj (𝕜 := ℝ) j
          have hΦ_at : ContDiffAt ℝ (MultiIndex.degree β + 1 : ℕ) Φ x :=
            (hΦ.contDiffOn.contDiffAt (U.isOpen.mem_nhds hx)).of_le
              (by exact_mod_cast (by simp at hlen; omega : MultiIndex.degree β + 1 ≤ k))
          have h1 : (fun y ↦ fderiv ℝ Φ y eᵢ j) =ᶠ[𝓝 x]
              coordMultiDeriv (Pi.single i 1) (fun y ↦ pj (Φ y)) := by
            filter_upwards [U.isOpen.mem_nhds hx] with y hy; rw [coordMultiDeriv_single_one]
            exact congrArg (fun T : Euc N →L[ℝ] ℝ ↦ T eᵢ) (pj.hasFDerivAt.comp y
              (hΦ.differentiableOn.differentiableAt (U.isOpen.mem_nhds hy)).hasFDerivAt).fderiv.symm
          have hdeg_b : MultiIndex.degree (β + Pi.single i 1) = MultiIndex.degree β + 1 := by
            rw [MultiIndex.degree_add, MultiIndex.degree_single]
          rw [coordMultiDeriv_congr_of_eventuallyEq β h1,
            ← coordMultiDeriv_add_index β (Pi.single i 1)
              (by rw [MultiIndex.degree_single]; exact pj.contDiff.contDiffAt.comp x hΦ_at)]
          change |coordMultiDeriv (β + Pi.single i 1) (pj ∘ Φ) x| ≤ _
          rw [coordMultiDeriv_clm_comp pj (β + Pi.single i 1) (by simpa [hdeg_b] using hΦ_at)]
          have hnj : |coordMultiDeriv (β + Pi.single i 1) Φ x j| ≤
              ‖coordMultiDeriv (β + Pi.single i 1) Φ x‖ := by
            simpa [Real.norm_eq_abs] using
              PiLp.norm_apply_le (coordMultiDeriv (β + Pi.single i 1) Φ x) j
          exact (hnj.trans ((norm_coordMultiDeriv_le_iteratedFDeriv (β + Pi.single i 1)
            (by simpa [hdeg_b] using hΦ_at)).trans (hΦ.norm_iteratedFDeriv_le _ (by omega)
              (by simp at hlen; omega) x hx))).trans (le_max_right 0 L)
      have hterm2_b : ∀ j : Fin N, ∃ Mj : ℝ, 0 ≤ Mj ∧ ∀ x ∈ (U : Set _),
          |coordMultiDeriv α (fun y ↦ if 0 < δ j then
            chainRuleListCoeff Φ js (δ - Pi.single j 1) y * fderiv ℝ Φ y eᵢ j else 0) x| ≤ Mj :=
        fun j ↦ by
          by_cases hj : 0 < δ j
          · simp only [hj, ↓reduceIte]
            choose Mβ hMβ0 hMβ using fun β (hβ : β ∈ MultiIndex.iicFinset α) ↦
              exists_bound_coordMultiDeriv_chainRuleListCoeff hΦ js β (δ - Pi.single j 1) (by
                have : MultiIndex.degree β ≤ dα :=
                  Finset.sum_le_sum fun r _ ↦ (MultiIndex.mem_iicFinset_iff.1 hβ) r
                simp at hlen; omega)
            refine ⟨∑ β ∈ (MultiIndex.iicFinset α).attach,
              (α.choose β.val : ℝ) * Mβ β.val β.property * max 0 L,
              Finset.sum_nonneg fun β _ ↦ by positivity [hMβ0 β.val β.property, le_max_left 0 L],
              fun x hx ↦ ?_⟩
            change |coordMultiDeriv α (chainRuleListCoeff Φ js (δ - Pi.single j 1) *
              fun y ↦ fderiv ℝ Φ y eᵢ j) x| ≤ _
            rw [coordMultiDeriv_mul α (hjs_at _ hx) ((contDiffOn_proj_comp hfdΦ_diff j).contDiffAt
              (U.isOpen.mem_nhds hx)), ← Finset.sum_attach (MultiIndex.iicFinset α)]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β _ ↦ ?_)
            rw [smul_eq_mul, abs_mul, abs_mul, Nat.abs_cast, mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul (hMβ β.val β.property x hx) (hΦ_cb j
                (α - β.val) (by
              rw [MultiIndex.degree_sub
                  (MultiIndex.mem_iicFinset_iff.1 β.property)]; exact Nat.sub_le _ _)
              x hx) (abs_nonneg _) (hMβ0 β.val β.property)) (Nat.cast_nonneg _)
          · simp only [hj, ↓reduceIte]; exact ⟨0, le_rfl, fun x _ ↦ by
              by_cases hα : α = 0
              · subst hα; simp [coordMultiDeriv_zero]
              · simp [coordMultiDeriv_const_eq_zero 0 hα x]⟩
      choose Mj hMj0 hMj using hterm2_b
      refine ⟨M₁ + ∑ j : Fin N, Mj j, add_nonneg hM₁0 (Finset.sum_nonneg fun j _ ↦ hMj0 j),
        fun x hx ↦ ?_⟩
      have ht1_at : ContDiffAt ℝ (dα : ℕ) (fun y ↦ fderiv ℝ (chainRuleListCoeff Φ js δ) y eᵢ) x :=
        (((hjs_c δ).fderiv_of_isOpen U.isOpen (m := dα) (by norm_cast)).clm_apply
          contDiffOn_const).contDiffAt (U.isOpen.mem_nhds hx)
      have ht2_each : ∀ j : Fin N, ContDiffAt ℝ (dα : ℕ) (fun y ↦ if 0 < δ j then
          chainRuleListCoeff Φ js (δ - Pi.single j 1) y * fderiv ℝ Φ y eᵢ j else 0) x := fun j ↦ by
        by_cases hj : 0 < δ j
        · simp only [hj, ↓reduceIte]
          exact (hjs_at _ hx).mul ((contDiffOn_proj_comp hfdΦ_diff j).contDiffAt
            (U.isOpen.mem_nhds hx))
        · simp only [hj, ↓reduceIte]; exact contDiffAt_const
      rw [show chainRuleListCoeff Φ (i :: js) δ =
          (fun y ↦ fderiv ℝ (chainRuleListCoeff Φ js δ) y eᵢ) +
          (fun y ↦ ∑ j : Fin N, if 0 < δ j then chainRuleListCoeff Φ js (δ - Pi.single j 1) y *
            fderiv ℝ Φ y eᵢ j else 0) from rfl,
        coordMultiDeriv_add α ht1_at (ContDiffAt.sum fun j _ ↦ ht2_each j),
        coordMultiDeriv_finset_sum Finset.univ _ α (fun j _ ↦ ht2_each j),
        coordMultiDeriv_congr_of_eventuallyEq α
          (Eventually.of_forall fun y ↦ (coordMultiDeriv_single_one i _ y).symm),
        ← coordMultiDeriv_add_index α (Pi.single i 1)
          (by simpa [MultiIndex.degree_single] using (hjs_c δ).contDiffAt (U.isOpen.mem_nhds hx))]
      exact (abs_add_le _ _).trans (add_le_add (hM₁ x hx)
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hMj j x hx)))
theorem exists_bound_chainRuleCoeff {k : ℕ} (hΦ : Wkp.IsChangeOfVariables k U V Φ L c)
    (β γ : MultiIndex N) (hβ : MultiIndex.degree β ≤ k) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ (U : Set (EuclideanSpace ℝ (Fin N))), |chainRuleCoeff Φ β γ x| ≤ M := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_coordMultiDeriv_chainRuleListCoeff hΦ
    (multiIndexCoordList β) 0 γ (by simpa [length_multiIndexCoordList] using hβ)
  exact ⟨M, hM0, fun x hx ↦ by simpa [chainRuleCoeff_def, coordMultiDeriv_zero] using hM x hx⟩
theorem memLp_top_chainRuleCoeff {k : ℕ} (hΦ : Wkp.IsChangeOfVariables k U V Φ L c)
    (β γ : MultiIndex N) (hβ : MultiIndex.degree β ≤ k) :
    MemLp (fun x ↦ (chainRuleCoeff Φ β γ x : ℂ)) ⊤
      (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))) := by
  obtain ⟨M, -, hM⟩ := exists_bound_chainRuleCoeff hΦ β γ hβ
  have hcont : ContinuousOn (fun x ↦ (chainRuleCoeff Φ β γ x : ℂ)) U :=
    Complex.ofRealCLM.continuous.comp_continuousOn
      ((contDiffOn_chainRuleCoeff_of_le (m := 0) U.isOpen β γ
        (by simpa using hΦ.contDiffOn.of_le (by exact_mod_cast hβ))).continuousOn)
  refine memLp_top_of_bound (hcont.aestronglyMeasurable U.isOpen.measurableSet) M ?_
  filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
  simpa [Complex.norm_real, Real.norm_eq_abs] using hM x hx
private lemma list_prod_flatMap {α : Type*} (l : List α) (f : α → List ℝ) :
    (l.flatMap f).prod = (l.map fun a ↦ (f a).prod).prod := by
  induction l with | nil => simp | cons a t ih => simp [List.flatMap_cons, List.prod_append, ih]
private lemma list_prod_multiIndexCoordList (β : MultiIndex N) (η : Euc N) :
    ((multiIndexCoordList β).map fun i ↦ η i).prod = monomialSymbol β η := by
  rw [multiIndexCoordList_def, List.map_flatMap, list_prod_flatMap, monomialSymbol_def,
    Fin.prod_univ_def]; congr 1; simp
private lemma sum_sub_single_one_bij {M : Type*} [AddCommMonoid M]
    (s t : Finset (MultiIndex N)) (j : Fin N) (F : MultiIndex N → M)
    (hdown : ∀ δ ∈ s, 0 < δ j → δ - Pi.single j 1 ∈ t)
    (hup : ∀ γ ∈ t, γ + Pi.single j 1 ∈ s) :
    ∑ δ ∈ s, (if 0 < δ j then F (δ - Pi.single j 1) else 0) = ∑ γ ∈ t, F γ := by
  rw [← Finset.sum_filter]
  exact Finset.sum_bij (fun δ _ ↦ δ - Pi.single j 1)
    (fun δ hδ ↦ hdown δ (Finset.mem_filter.1 hδ).1 (Finset.mem_filter.1 hδ).2)
    (fun δ₁ hδ₁ δ₂ hδ₂ heq ↦ by
      rw [← MultiIndex.sub_add_cancel (single_one_le_of_pos (Finset.mem_filter.1 hδ₁).2),
        ← MultiIndex.sub_add_cancel (single_one_le_of_pos (Finset.mem_filter.1 hδ₂).2), heq])
    (fun γ hγ ↦ ⟨γ + Pi.single j 1, Finset.mem_filter.2 ⟨hup γ hγ, by simp⟩, by
      ext k; by_cases hkj : k = j <;> simp [hkj]⟩)
    (fun _ _ ↦ rfl)
private lemma sum_chainRuleListCoeff_mul_monomialSymbol_eq (Φ : Euc N → Euc N)
    (l : List (Fin N)) (x ξ : Euc N) :
    ∑ γ ∈ multiIndicesEq N l.length, chainRuleListCoeff Φ l γ x * monomialSymbol γ ξ =
      (l.map fun i ↦ ((fderiv ℝ Φ x).adjoint ξ) i).prod := by
  induction l with
  | nil => simp [chainRuleListCoeff]
  | cons i js ih =>
    let eᵢ : Euc N := EuclideanSpace.single i 1
    simp only [List.length_cons, List.map_cons, List.prod_cons]
    have hfirst : ∀ δ ∈ multiIndicesEq N (js.length + 1),
        fderiv ℝ (chainRuleListCoeff Φ js δ) x (EuclideanSpace.single i 1) = 0 := fun δ hδ ↦ by
      rw [chainRuleListCoeff_eq_zero_of_lt Φ js δ (by rw [mem_multiIndicesEq.1 hδ]; omega)]; simp
    calc ∑ δ ∈ multiIndicesEq N (js.length + 1),
            chainRuleListCoeff Φ (i :: js) δ x * monomialSymbol δ ξ
        = ∑ j : Fin N, ∑ δ ∈ multiIndicesEq N (js.length + 1),
            if 0 < δ j then (fderiv ℝ Φ x eᵢ j * ξ j) *
              (chainRuleListCoeff Φ js (δ - Pi.single j 1) x *
                monomialSymbol (δ - Pi.single j 1) ξ) else 0 := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun δ hδ ↦ ?_
          simp only [chainRuleListCoeff, hfirst δ hδ, zero_add, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs with hj
          · have hmon : monomialSymbol δ ξ = monomialSymbol (δ - Pi.single j 1) ξ * ξ j := by
              conv_lhs => rw [← MultiIndex.sub_add_cancel (single_one_le_of_pos hj)]
              rw [monomialSymbol_add]; congr 1; rw [monomialSymbol_def]
              have hp : ∏ k : Fin N, (ξ k) ^ ((Pi.single j 1 : MultiIndex N) k) =
                  (ξ j) ^ ((Pi.single j 1 : MultiIndex N) j) :=
                Finset.prod_eq_single j (fun k _ hkj ↦ by simp [Pi.single_eq_of_ne hkj]) (by simp)
              simpa using hp
            rw [hmon]; dsimp only [eᵢ]; ring
          · simp
      _ = ∑ j : Fin N, (fderiv ℝ Φ x eᵢ j * ξ j) *
            ∑ γ ∈ multiIndicesEq N js.length, chainRuleListCoeff Φ js γ x * monomialSymbol γ ξ :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [sum_sub_single_one_bij (multiIndicesEq N (js.length +
              1)) (multiIndicesEq N js.length)
              j (fun γ ↦ (fderiv ℝ Φ x eᵢ j * ξ j) *
                (chainRuleListCoeff Φ js γ x * monomialSymbol γ ξ))
              (fun δ hδ hj ↦ mem_multiIndicesEq.2 (by
                have := degree_sub_single_one hj; have := mem_multiIndicesEq.1 hδ; omega))
              (fun γ hγ ↦ mem_multiIndicesEq.2 (by
                rw [MultiIndex.degree_add, MultiIndex.degree_single, mem_multiIndicesEq.1 hγ])),
              Finset.mul_sum]
      _ = _ := by
          rw [ih, ← Finset.sum_mul]; congr 1
          have hinner : ∑ j : Fin N, fderiv ℝ Φ x eᵢ j * ξ j = ⟪fderiv ℝ Φ x eᵢ, ξ⟫_ℝ := by
            rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]
          rw [hinner, ← ContinuousLinearMap.adjoint_inner_right, EuclideanSpace.inner_single_left]
          simp
/-- Top-order symbol transformation law: summing `chainRuleCoeff Φ β γ x * ξ^γ` over `|γ| = |β|`
yields `((DΦ(x))* ξ)^β`. -/
theorem sum_chainRuleCoeff_mul_monomialSymbol_eq
    (Φ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (d : ℕ) {β : MultiIndex N} (hβ : β ∈ multiIndicesEq N d)
    (x ξ : EuclideanSpace ℝ (Fin N)) :
    ∑ γ ∈ multiIndicesEq N d, chainRuleCoeff Φ β γ x * monomialSymbol γ ξ =
      monomialSymbol β ((fderiv ℝ Φ x).adjoint ξ) := by
  have hlen : (multiIndexCoordList β).length = d := by
    rw [length_multiIndexCoordList, mem_multiIndicesEq.1 hβ]
  rw [← hlen]; simp only [chainRuleCoeff_def]
  rw [sum_chainRuleListCoeff_mul_monomialSymbol_eq, list_prod_multiIndexCoordList]
private lemma coordinateDeriv_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Euc N → F} (hmaps : MapsTo Φ U V) :
    ∀ (l : List (Fin N)), ContDiffOn ℝ (l.length : ℕ) Φ U → ContDiffOn ℝ (l.length : ℕ) f V →
      ∀ x ∈ (U : Set (Euc N)), coordinateDeriv l (f ∘ Φ) x =
        ∑ γ ∈ multiIndicesLe N l.length, chainRuleListCoeff Φ l γ x • coordMultiDeriv γ f (Φ x)
  | [], _, _, _, _ => by simp [coordinateDeriv_nil, chainRuleListCoeff]
  | i :: js, hΦ, hf, x, hx => by
      let eᵢ : Euc N := EuclideanSpace.single i 1
      let s := multiIndicesLe N js.length; let s' := multiIndicesLe N (js.length + 1)
      have hev : coordinateDeriv js (f ∘ Φ) =ᶠ[𝓝 x] fun y ↦
          ∑ γ ∈ s, chainRuleListCoeff Φ js γ y • coordMultiDeriv γ f (Φ y) := by
        filter_upwards [U.isOpen.mem_nhds hx] with y hy
        exact coordinateDeriv_comp hmaps js (hΦ.of_le (by exact_mod_cast Nat.le_succ js.length))
          (hf.of_le (by exact_mod_cast Nat.le_succ js.length)) y hy
      rw [coordinateDeriv_cons, hev.fderiv_eq]
      have hΦa := (((hΦ.of_le (by exact_mod_cast (by simp : 1 ≤ (i :: js).length))).differentiableOn
        one_ne_zero).differentiableAt (U.isOpen.mem_nhds hx)).hasFDerivAt
      have hdiff : ∀ γ ∈ s, HasFDerivAt
          (fun y ↦ chainRuleListCoeff Φ js γ y • coordMultiDeriv γ f (Φ y))
          (chainRuleListCoeff Φ js γ x • ((fderiv ℝ (coordMultiDeriv γ f) (Φ x)).comp
            (fderiv ℝ Φ x)) + (fderiv ℝ (chainRuleListCoeff Φ js γ) x).smulRight
            (coordMultiDeriv γ f (Φ x))) x := fun γ hγ ↦
        (((contDiffOn_chainRuleListCoeff_of_le U.isOpen js 1 γ
          (by simpa [List.length_cons, add_comm] using hΦ)).differentiableOn one_ne_zero
          |>.differentiableAt (U.isOpen.mem_nhds hx)).hasFDerivAt).smul
          (((contDiffAt_coordMultiDeriv (m := js.length + 1) (k := 1) γ
            (by simpa [List.length_cons] using hf.contDiffAt (V.isOpen.mem_nhds (hmaps hx)))
            (by have := mem_multiIndicesLe.1 hγ; omega)).differentiableAt one_ne_zero
            |>.hasFDerivAt).comp x hΦa)
      rw [(HasFDerivAt.fun_sum hdiff).fderiv]
      simp only [sum_apply, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
        ContinuousLinearMap.comp_apply, Finset.sum_add_distrib]
      have h1 : ∑ γ ∈ s, fderiv ℝ (chainRuleListCoeff Φ js γ) x eᵢ • coordMultiDeriv γ f (Φ x) =
          ∑ δ ∈ s', fderiv ℝ (chainRuleListCoeff Φ js δ) x eᵢ • coordMultiDeriv δ f (Φ x) :=
        Finset.sum_subset (fun γ hγ ↦ mem_multiIndicesLe.2
          ((mem_multiIndicesLe.1 hγ).trans (Nat.le_succ _))) fun δ hδ hnot ↦ by
          rw [chainRuleListCoeff_eq_zero_of_lt Φ js δ (by
            have := mem_multiIndicesLe.1 hδ; have := mt mem_multiIndicesLe.2 hnot; omega)]; simp
      have hv : fderiv ℝ Φ x eᵢ =
        ∑ j : Fin N, fderiv ℝ Φ x eᵢ j • EuclideanSpace.single j (1 : ℝ) := by
        ext k; simp [Pi.single_apply]
      have h2 : ∑ γ ∈ s, chainRuleListCoeff Φ js γ x •
            fderiv ℝ (coordMultiDeriv γ f) (Φ x) (fderiv ℝ Φ x eᵢ) =
          ∑ δ ∈ s', (∑ j : Fin N, if 0 < δ j then chainRuleListCoeff Φ js (δ - Pi.single j 1) x *
            fderiv ℝ Φ x eᵢ j else 0) • coordMultiDeriv δ f (Φ x) := by
        calc _ = ∑ j : Fin N, ∑ γ ∈ s, (chainRuleListCoeff Φ js γ x * fderiv ℝ Φ x eᵢ j) •
                coordMultiDeriv (γ + Pi.single j 1) f (Φ x) := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun γ hγ ↦ ?_
              conv_lhs => rw [hv]
              rw [map_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [map_smul, smul_smul, add_comm γ (Pi.single j 1), ← coordMultiDeriv_single_add j γ
                ((hf.contDiffAt (V.isOpen.mem_nhds (hmaps hx))).of_le (by exact_mod_cast
                  (by have := mem_multiIndicesLe.1 hγ; simp; omega :
                    MultiIndex.degree γ + 1 ≤ (i :: js).length)))]
          _ = ∑ j : Fin N, ∑ δ ∈ s', (if 0 < δ j then (chainRuleListCoeff Φ js (δ -
            Pi.single j 1) x *
                fderiv ℝ Φ x eᵢ j) • coordMultiDeriv δ f (Φ x) else 0) :=
              Finset.sum_congr rfl fun j _ ↦ Eq.symm <| (Finset.sum_congr rfl fun δ _ ↦ by
                split_ifs with hj
                · rw [MultiIndex.sub_add_cancel (single_one_le_of_pos hj)]
                · rfl).trans (sum_sub_single_one_bij s' s j (fun γ ↦ (chainRuleListCoeff Φ js γ x *
                  fderiv ℝ Φ x eᵢ j) • coordMultiDeriv (γ + Pi.single j 1) f (Φ x))
                (fun δ hδ hj ↦ mem_multiIndicesLe.2 (by
                  have := degree_sub_single_one hj; have := mem_multiIndicesLe.1 hδ; omega))
                (fun γ hγ ↦ mem_multiIndicesLe.2 (by
                  rw [MultiIndex.degree_add, MultiIndex.degree_single]
                  have := mem_multiIndicesLe.1 hγ; omega)))
          _ = _ := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun δ _ ↦ ?_
              rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
      rw [add_comm, h1, h2, ← Finset.sum_add_distrib]
      simp only [List.length_cons, chainRuleListCoeff, add_smul]; rfl
/-- Classical higher-order multi-index chain rule for `coordMultiDeriv β (f ∘ Φ)`. -/
theorem coordMultiDeriv_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EuclideanSpace ℝ (Fin N) → F} (β : MultiIndex N)
    (hΦ : ContDiffOn ℝ (MultiIndex.degree β) Φ U) (hmaps : MapsTo Φ U V)
    (hf : ContDiffOn ℝ (MultiIndex.degree β) f V)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ (U : Set (EuclideanSpace ℝ (Fin N)))) :
    coordMultiDeriv β (f ∘ Φ) x =
      ∑ γ ∈ multiIndicesLe N (MultiIndex.degree β),
        chainRuleCoeff Φ β γ x • coordMultiDeriv γ f (Φ x) := by
  simpa [coordMultiDeriv_def, chainRuleCoeff_def, length_multiIndexCoordList] using
    coordinateDeriv_comp hmaps (multiIndexCoordList β)
      (by simpa [length_multiIndexCoordList] using hΦ)
      (by simpa [length_multiIndexCoordList] using hf) x hx
private def compLpComplex {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}
    (hΦ : Wkp.IsChangeOfVariables k U V Φ L c) :
    Lp ℂ p (volume.restrict (V : Set (Euc N))) →L[ℂ] Lp ℂ p (volume.restrict (U : Set (Euc N))) :=
  Lp.compOfMapLeSmul ℂ (hΦ.differentiableOn.continuousOn.aemeasurable U.isOpen.measurableSet)
    (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hΦ.pos).ne') (hΦ.map_restrict_le volume)
private lemma compLpComplex_ae {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}
    (hΦ : Wkp.IsChangeOfVariables k U V Φ L c) (g : Lp ℂ p (volume.restrict (V : Set (Euc N)))) :
    (compLpComplex hΦ g : Euc N → ℂ) =ᵐ[volume.restrict (U : Set (Euc N))] fun x ↦ g (Φ x) :=
  Lp.coeFn_compOfMapLeSmul (𝕜 := ℂ)
    (hΦ.differentiableOn.continuousOn.aemeasurable U.isOpen.measurableSet)
    (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hΦ.pos).ne') (hΦ.map_restrict_le volume) g
private lemma coeFn_sum_lp_local {ι : Type*} {μ : Measure (Euc N)} {p : ℝ≥0∞}
    (s : Finset ι) (F : ι → Lp ℂ p μ) :
    (∑ i ∈ s, F i : Lp ℂ p μ) =ᵐ[μ] fun x ↦ ∑ i ∈ s, (F i : Euc N → ℂ) x := by
  classical
  exact Finset.induction_on s (Lp.coeFn_zero ℂ p μ) fun a s ha ih ↦ by
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (F a) (∑ i ∈ s, F i), ih] with x h1 h2
    rw [h1, Pi.add_apply, h2, Finset.sum_insert ha]
/-- Weak Sobolev higher-order multi-index chain rule for `weakMultiDeriv β (u ∘ Φ)`. -/
theorem weakMultiDeriv_complexWkpCompL_ae {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) {k : ℕ}
    (hΦ : Wkp.IsChangeOfVariables k U V Φ L c) (u : ComplexWkp volume V p k)
    (β : MultiIndex N) (hβ : MultiIndex.degree β ≤ k) :
    (weakMultiDeriv β hβ (complexWkpCompL hp hΦ u) : EuclideanSpace ℝ (Fin N) → ℂ)
      =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))]
      fun x ↦ ∑ γ ∈ (multiIndicesLe N (MultiIndex.degree β)).attach,
        ((chainRuleCoeff Φ β γ.val x : ℝ) : ℂ) *
          weakMultiDeriv γ.val ((mem_multiIndicesLe.1 γ.property).trans hβ) u (Φ x) := by
  let νU := volume.restrict (U : Set (Euc N)); let B := ContinuousLinearMap.mul ℂ ℂ
  let sβ := multiIndicesLe N (MultiIndex.degree β)
  let D : {γ // γ ∈ sβ} →
    ComplexWkp volume V p k →L[ℂ] Lp ℂ p (volume.restrict (V : Set (Euc N))) :=
    fun γ ↦ weakMultiDeriv γ.val ((mem_multiIndicesLe.1 γ.property).trans hβ)
  let LHS := (weakMultiDeriv (μ := volume) β hβ).comp (complexWkpCompL hp hΦ)
  let termL : {γ // γ ∈ sβ} → ComplexWkp volume V p k →L[ℂ] Lp ℂ p νU := fun γ ↦
    (B.holderL νU ⊤ p p ((memLp_top_chainRuleCoeff hΦ β γ.val hβ).toLp _)).comp
      ((compLpComplex hΦ).comp (D γ))
  let RHS : ComplexWkp volume V p k →L[ℂ] Lp ℂ p νU := ∑ γ ∈ sβ.attach, termL γ
  have hRHS_ae : ∀ w, (RHS w : Euc N → ℂ) =ᵐ[νU] fun x ↦
      ∑ γ ∈ sβ.attach, ((chainRuleCoeff Φ β γ.val x : ℝ) : ℂ) * D γ w (Φ x) := fun w ↦ by
    have ht : ∀ᵐ x ∂νU, ∀ γ : {γ // γ ∈ sβ}, (termL γ w : _ → ℂ) x =
        ((chainRuleCoeff Φ β γ.val x : ℝ) : ℂ) * D γ w (Φ x) := ae_all_iff.2 fun γ ↦ by
      filter_upwards [B.coeFn_holder (r := p) ((memLp_top_chainRuleCoeff hΦ β γ.val hβ).toLp _)
          (compLpComplex hΦ (D γ w)), (memLp_top_chainRuleCoeff hΦ β γ.val hβ).coeFn_toLp,
        compLpComplex_ae hΦ (D γ w)] with x h1 h2 h3; simpa [termL, B, h2, h3] using h1
    rw [show RHS w = ∑ γ ∈ sβ.attach, termL γ w by simp [RHS]]
    filter_upwards [coeFn_sum_lp_local _ (fun γ ↦ termL γ w), ht] with x hs hti
    rw [hs]; exact Finset.sum_congr rfl fun γ _ ↦ hti γ
  have hEq : LHS u = RHS u := by
    obtain ⟨vre, fre, hfre_d, hfre_ae, hvre_l⟩ := Wkp.exists_contDiffOn_approximation hp k u.re
    obtain ⟨vim, fim, hfim_d, hfim_ae, hvim_l⟩ := Wkp.exists_contDiffOn_approximation hp k u.im
    let wn : ℕ → ComplexWkp volume V p k := fun n ↦ ⟨vre n, vim n⟩
    let fn : ℕ → Euc N → ℂ := fun n x ↦ (fre n x : ℂ) + Complex.I * (fim n x : ℂ)
    have hwn_l : Tendsto wn atTop (𝓝 u) := tendsto_iff_norm_sub_tendsto_zero.2 <|
      squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ Complexification.norm_le_norm_re_add_norm_im (wn n - u))
        (by simpa using ((tendsto_iff_norm_sub_tendsto_zero.1 hvre_l).add
          (tendsto_iff_norm_sub_tendsto_zero.1 hvim_l)))
    have hstep : ∀ n, LHS (wn n) = RHS (wn n) := fun n ↦ by
      have hfd : ContDiffOn ℝ k (fn n) V :=
        (Complex.ofRealCLM.contDiff.comp_contDiffOn ((hfre_d n).of_le (by simp))).add
          (contDiffOn_const.mul
            (Complex.ofRealCLM.contDiff.comp_contDiffOn ((hfim_d n).of_le (by simp))))
      have hfae : (ComplexWkp.toLp (wn n) : _ → ℂ) =ᵐ[volume.restrict (V : Set _)] fn n := by
        filter_upwards [ComplexWkp.toLp_ae_eq (wn n), hfre_ae n, hfim_ae n] with x h1 h2 h3
        rw [h1]; dsimp only [wn, fn]; rw [h2, h3]
      have hcae : (ComplexWkp.toLp (complexWkpCompL hp hΦ (wn n)) : _ → ℂ) =ᵐ[νU] fn n ∘ Φ := by
        filter_upwards [toLp_complexWkpCompL_ae hp hΦ (wn n), hΦ.ae_comp hfae] with x h1 h2
        rw [h1, Function.comp_apply, h2]
      refine Lp.ext ?_
      filter_upwards [weakMultiDeriv_contDiff_compat β hβ (complexWkpCompL hp hΦ (wn n))
          (hfd.comp hΦ.contDiffOn hΦ.mapsTo) hcae, hRHS_ae (wn n),
        ae_all_iff.2 fun γ : {γ // γ ∈ sβ} ↦ hΦ.ae_comp (weakMultiDeriv_contDiff_compat γ.val
          ((mem_multiIndicesLe.1 γ.property).trans hβ) (wn n) hfd hfae),
        ae_restrict_mem U.isOpen.measurableSet] with x hl hr hd hxU
      change (weakMultiDeriv β hβ (complexWkpCompL hp hΦ (wn n)) : _ → ℂ) x = (RHS (wn n) : _ → ℂ) x
      rw [hl, hr, coordMultiDeriv_comp β (hΦ.contDiffOn.of_le (by exact_mod_cast hβ))
        hΦ.mapsTo (hfd.of_le (by exact_mod_cast hβ)) hxU, ← Finset.sum_attach sβ]
      exact Finset.sum_congr rfl fun γ _ ↦ by rw [hd γ, Complex.real_smul]
    exact tendsto_nhds_unique ((LHS.continuous.tendsto u).comp hwn_l)
      (((RHS.continuous.tendsto u).comp hwn_l).congr fun n ↦ (hstep n).symm)
  change (LHS u : _ → ℂ) =ᵐ[νU] _; rw [hEq]; exact hRHS_ae u
/-- Coefficient pushforward `b_γ(y) = ∑_{|β| ≤ 2m} a_β(Ψ y) c^Φ_{β,γ}(Ψ y)`. -/
def pushedEllipticCoeffs (Φ Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (m : ℕ)
    (a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ) :
    MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ :=
  fun γ y ↦ ∑ β ∈ multiIndicesLe N (2 * m), a β (Ψ y) * ((chainRuleCoeff Φ β γ (Ψ y) : ℝ) : ℂ)
theorem pushedEllipticCoeffs_def (Φ Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (m : ℕ) (a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ) :
    pushedEllipticCoeffs Φ Ψ m a = fun γ y ↦
      ∑ β ∈ multiIndicesLe N (2 * m), a β (Ψ y) * ((chainRuleCoeff Φ β γ (Ψ y) : ℝ) : ℂ) := by rfl
@[simp] theorem pushedEllipticCoeffs_apply
    (Φ Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (m : ℕ)
    (a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ)
    (γ : MultiIndex N) (y : EuclideanSpace ℝ (Fin N)) :
    pushedEllipticCoeffs Φ Ψ m a γ y =
      ∑ β ∈ multiIndicesLe N (2 * m), a β (Ψ y) * ((chainRuleCoeff Φ β γ (Ψ y) : ℝ) : ℂ) := by rfl
theorem pushedEllipticCoeffs_top_eq (Φ Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (m : ℕ) (a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ)
    {γ : MultiIndex N} (hγ : MultiIndex.degree γ = 2 * m) (y : EuclideanSpace ℝ (Fin N)) :
    pushedEllipticCoeffs Φ Ψ m a γ y =
      ∑ β ∈ multiIndicesEq N (2 * m), a β (Ψ y) * ((chainRuleCoeff Φ β γ (Ψ y) : ℝ) : ℂ) := by
  rw [pushedEllipticCoeffs_apply]; symm
  refine Finset.sum_subset (multiIndicesEq_subset_le N (2 * m)) fun β hβ hnot ↦ ?_
  rw [chainRuleCoeff_eq_zero_of_lt Φ (by
    have := mem_multiIndicesLe.1 hβ; have := mt mem_multiIndicesEq.2 hnot; omega)]; simp
/-- Principal symbol transformation under `pushedEllipticCoeffs`. -/
theorem principalSymbol_pushedEllipticCoeffs
    (Φ Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (m : ℕ)
    (a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ) (y ξ : EuclideanSpace ℝ (Fin N)) :
    principalSymbol m (pushedEllipticCoeffs Φ Ψ m a) y ξ =
      principalSymbol m a (Ψ y) ((fderiv ℝ Φ (Ψ y)).adjoint ξ) := by
  rw [principalSymbol_def, principalSymbol_def]
  calc _ = ∑ γ ∈ multiIndicesEq N (2 * m), ∑ β ∈ multiIndicesEq N (2 * m),
          a β (Ψ y) * (((chainRuleCoeff Φ β γ (Ψ y) * monomialSymbol γ ξ : ℝ) : ℂ)) :=
        Finset.sum_congr rfl fun γ hγ ↦ by
          rw [pushedEllipticCoeffs_top_eq Φ Ψ m a (mem_multiIndicesEq.1 hγ) y, Finset.sum_mul]
          exact Finset.sum_congr rfl fun β _ ↦ by push_cast; ring
    _ = ∑ β ∈ multiIndicesEq N (2 * m), a β (Ψ y) * (((∑ γ ∈ multiIndicesEq N (2 * m),
          chainRuleCoeff Φ β γ (Ψ y) * monomialSymbol γ ξ : ℝ) : ℂ)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun β _ ↦ by rw [← Finset.mul_sum, Complex.ofReal_sum]
    _ = _ := Finset.sum_congr rfl fun β hβ ↦ by
        rw [sum_chainRuleCoeff_mul_monomialSymbol_eq Φ (2 * m) hβ (Ψ y) ξ]
private lemma memLp_top_comp_of_cov {k : ℕ} (hΨ : Wkp.IsChangeOfVariables k V U Ψ L c)
    {f : Euc N → ℂ} (hf : MemLp f ⊤ (volume.restrict (U : Set (Euc N)))) :
    MemLp (fun y ↦ f (Ψ y)) ⊤ (volume.restrict (V : Set (Euc N))) := by
  have hqmp : QuasiMeasurePreserving Ψ
      (volume.restrict (V : Set (Euc N))) (volume.restrict (U : Set (Euc N))) :=
    ⟨hΨ.differentiableOn.continuousOn.aemeasurable V.isOpen.measurableSet,
      Measure.absolutelyContinuous_of_le_smul (hΨ.map_restrict_le volume)⟩
  have hfin : eLpNormEssSup f (volume.restrict (U : Set (Euc N))) ≠ ⊤ := by
    rw [← eLpNorm_exponent_top]
    · exact hf.eLpNorm_lt_top.ne
    · exact hf.aestronglyMeasurable
  have hbd : ∀ᵐ x ∂volume.restrict (U : Set (Euc N)),
      ‖f x‖ ≤ (eLpNormEssSup f (volume.restrict (U : Set (Euc N)))).toReal :=
    (ae_le_eLpNormEssSup (f := f)).mono fun _ hx ↦ by simpa using ENNReal.toReal_mono hfin hx
  exact memLp_top_of_bound (hf.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp) _
    (hΨ.ae_comp hbd)
theorem memLp_top_pushedEllipticCoeffs {m : ℕ} (hΦ : Wkp.IsChangeOfVariables (2 * m) U V Φ L c)
    (hΨ : Wkp.IsChangeOfVariables (2 * m) V U Ψ L' c')
    {a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ}
    (ha : ∀ α : MultiIndex N, MultiIndex.degree α ≤ 2 * m →
      MemLp (a α) ⊤ (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N))))) :
    ∀ γ : MultiIndex N, MultiIndex.degree γ ≤ 2 * m →
      MemLp (pushedEllipticCoeffs Φ Ψ m a γ) ⊤
        (volume.restrict (V : Set (EuclideanSpace ℝ (Fin N)))) := fun γ _ ↦ by
  classical
  have hsum : ∀ s : Finset (MultiIndex N),
      (∀ β ∈ s, MemLp (fun y ↦ a β (Ψ y) * ((chainRuleCoeff Φ β γ (Ψ y) : ℝ) : ℂ)) ⊤
        (volume.restrict (V : Set (Euc N)))) →
      MemLp (fun y ↦ ∑ β ∈ s, a β (Ψ y) * ((chainRuleCoeff Φ β γ (Ψ y) : ℝ) : ℂ)) ⊤
        (volume.restrict (V : Set (Euc N))) := fun s ↦ Finset.induction_on s (by intro _; simp)
    fun b s hb ih hs ↦ ((hs b (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi))).ae_eq
      (Eventually.of_forall fun _ ↦ by simp [Finset.sum_insert hb])
  exact (hsum _ fun β hβ ↦
    ((memLp_top_comp_of_cov hΨ (memLp_top_chainRuleCoeff hΦ β γ (mem_multiIndicesLe.1 hβ))).mul
      (memLp_top_comp_of_cov hΨ (ha β (mem_multiIndicesLe.1 hβ)))).ae_eq
      (Eventually.of_forall fun _ ↦ mul_comm _ _)).ae_eq
    (Eventually.of_forall fun y ↦ (pushedEllipticCoeffs_apply Φ Ψ m a γ y).symm)
theorem continuousOn_pushedEllipticCoeffs_top {m : ℕ}
    {S T Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hTΩ : T ⊆ Ω)
    (hΦ : ContDiffOn ℝ (2 * m : ℕ) Φ Ω) (hΨ_cont : ContinuousOn Ψ S) (hΨ_maps : MapsTo Ψ S T)
    {a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ}
    (ha_cont : ∀ β : MultiIndex N, MultiIndex.degree β = 2 * m → ContinuousOn (a β) T) :
    ∀ γ : MultiIndex N, MultiIndex.degree γ = 2 * m →
      ContinuousOn (pushedEllipticCoeffs Φ Ψ m a γ) S := fun γ hγ ↦ by
  classical
  have hsum : ∀ s : Finset (MultiIndex N),
      (∀ β ∈ s, ContinuousOn (fun y ↦ a β (Ψ y) * ((chainRuleCoeff Φ β γ (Ψ y) : ℝ) : ℂ)) S) →
      ContinuousOn (fun y ↦ ∑ β ∈ s, a β (Ψ y) * ((chainRuleCoeff Φ β γ (Ψ y) : ℝ) : ℂ)) S :=
    fun s ↦ Finset.induction_on s (by intro _; simpa using (continuousOn_const : ContinuousOn _ S))
      fun b s hb ih hs ↦ ((hs b (Finset.mem_insert_self _ _)).add
        (ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi))).congr
        fun _ _ ↦ by simp [Finset.sum_insert hb]
  exact (hsum _ fun β hβ ↦ ((ha_cont β (mem_multiIndicesEq.1 hβ)).comp hΨ_cont hΨ_maps).mul
    (((Complex.ofRealCLM.continuous.comp_continuousOn
      ((contDiffOn_chainRuleCoeff_of_le (m := 0) hΩ β γ
        (by simpa [mem_multiIndicesEq.1 hβ] using hΦ)).continuousOn)).mono hTΩ).comp
      hΨ_cont hΨ_maps)).congr fun y _ ↦ pushedEllipticCoeffs_top_eq Φ Ψ m a hγ y
theorem isStronglyEllipticOn_pushedEllipticCoeffs {m : ℕ}
    {S T : Set (EuclideanSpace ℝ (Fin N))} (hΨ_maps : MapsTo Ψ S T)
    {a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ} (hell : IsStronglyEllipticOn T m a)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hinv : ∀ y ∈ S, ∀ ξ : EuclideanSpace ℝ (Fin N),
      c₀ * ‖ξ‖ ≤ ‖(fderiv ℝ Φ (Ψ y)).adjoint ξ‖) :
    IsStronglyEllipticOn S m (pushedEllipticCoeffs Φ Ψ m a) := by
  rw [isStronglyEllipticOn_def] at hell ⊢; obtain ⟨lam, hlam, hbound⟩ := hell
  refine ⟨lam * c₀ ^ (2 * m), by positivity, fun y hy ξ ↦ ?_⟩
  rw [principalSymbol_pushedEllipticCoeffs, mul_assoc, ← mul_pow]
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (hinv y hy ξ) (2 * m)) hlam.le).trans
    (hbound (Ψ y) (hΨ_maps hy) ((fderiv ℝ Φ (Ψ y)).adjoint ξ))
theorem isStronglyEllipticOn_pushedEllipticCoeffs_of_isChangeOfVariables {m : ℕ}
    (hΦ : Wkp.IsChangeOfVariables (2 * m) U V Φ L c)
    (hΨ : Wkp.IsChangeOfVariables (2 * m) V U Ψ L' c') (hΦΨ : RightInvOn Ψ Φ V)
    {a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ}
    (hell : IsStronglyEllipticOn (U : Set (EuclideanSpace ℝ (Fin N))) m a) :
    IsStronglyEllipticOn (V : Set (EuclideanSpace ℝ (Fin N))) m
      (pushedEllipticCoeffs Φ Ψ m a) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [isStronglyEllipticOn_def] at hell ⊢; obtain ⟨lam, hlam, hb⟩ := hell
    exact ⟨lam, hlam, fun y hy ξ ↦ by
      rw [principalSymbol_pushedEllipticCoeffs]
      simpa using hb (Ψ y) (hΨ.mapsTo hy) ((fderiv ℝ Φ (Ψ y)).adjoint ξ)⟩
  · have hMpos : 0 < max 1 L' := zero_lt_one.trans_le (le_max_left 1 L')
    refine isStronglyEllipticOn_pushedEllipticCoeffs hΨ.mapsTo hell (inv_pos.2 hMpos)
      fun y hy ξ ↦ ?_
    have hcomp_id : (fderiv ℝ Φ (Ψ y)).comp (fderiv ℝ Ψ y) = ContinuousLinearMap.id ℝ (Euc N) :=
      ((((hΦ.differentiableOn.differentiableAt (U.isOpen.mem_nhds (hΨ.mapsTo hy))).hasFDerivAt.comp
        y (hΨ.differentiableOn.differentiableAt (V.isOpen.mem_nhds hy)).hasFDerivAt)
        |>.congr_of_eventuallyEq (by filter_upwards [V.isOpen.mem_nhds hy] with z hz
                                     exact (hΦΨ hz).symm)).unique (hasFDerivAt_id y))
    have hadj : (fderiv ℝ Ψ y).adjoint.comp (fderiv ℝ Φ (Ψ y)).adjoint =
        ContinuousLinearMap.id ℝ (Euc N) := by
      rw [← ContinuousLinearMap.adjoint_comp, hcomp_id, ContinuousLinearMap.adjoint_id]
    have hΨn : ‖fderiv ℝ Ψ y‖ ≤ max 1 L' := by
      have hle := hΨ.norm_iteratedFDeriv_le 1 le_rfl (by omega) y hy
      rw [norm_iteratedFDeriv_one] at hle; exact hle.trans (le_max_right 1 L')
    rw [inv_mul_le_iff₀ hMpos]
    calc ‖ξ‖ = ‖((fderiv ℝ Ψ y).adjoint.comp (fderiv ℝ Φ (Ψ y)).adjoint) ξ‖ := by rw [hadj]; rfl
      _ = ‖(fderiv ℝ Ψ y).adjoint ((fderiv ℝ Φ (Ψ y)).adjoint ξ)‖ := rfl
      _ ≤ ‖(fderiv ℝ Ψ y).adjoint‖ * ‖(fderiv ℝ Φ (Ψ y)).adjoint ξ‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ max 1 L' * ‖(fderiv ℝ Φ (Ψ y)).adjoint ξ‖ := by
          rw [ContinuousLinearMap.adjoint.norm_map]
          exact mul_le_mul_of_nonneg_right hΨn (norm_nonneg _)
/-- Operator intertwining identity: `L_U (u ∘ Φ) = (L_V^{push} u) ∘ Φ` a.e. on `U`. -/
theorem ellipticOpLpL_complexWkpCompL_ae {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) {m : ℕ}
    (hΦ : Wkp.IsChangeOfVariables (2 * m) U V Φ L c)
    (hΨ : Wkp.IsChangeOfVariables (2 * m) V U Ψ L' c') (hΨΦ : LeftInvOn Ψ Φ U)
    {a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ}
    (ha : ∀ α : MultiIndex N, MultiIndex.degree α ≤ 2 * m →
      MemLp (a α) ⊤ (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))))
    (u : ComplexWkp volume V p (2 * m)) :
    (ellipticOpLpL U p m a ha (complexWkpCompL hp hΦ u) : EuclideanSpace ℝ (Fin N) → ℂ)
      =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))]
      fun x ↦ ellipticOpLpL V p m (pushedEllipticCoeffs Φ Ψ m a)
        (memLp_top_pushedEllipticCoeffs hΦ hΨ ha) u (Φ x) := by
  let s := multiIndicesLe N (2 * m)
  filter_upwards [coeFn_ellipticOpLpL_ae U p m a ha (complexWkpCompL hp hΦ u),
    hΦ.ae_comp (coeFn_ellipticOpLpL_ae V p m (pushedEllipticCoeffs Φ Ψ m a)
      (memLp_top_pushedEllipticCoeffs hΦ hΨ ha) u),
    ae_all_iff.2 fun β : {β // β ∈ s} ↦
      weakMultiDeriv_complexWkpCompL_ae hp hΦ u β.val (mem_multiIndicesLe.1 β.property),
    ae_restrict_mem U.isOpen.measurableSet] with x hL hR hch hxU; rw [hL, hR]; congr 1
  let D : MultiIndex N → ℂ := fun γ ↦
    if hγ : MultiIndex.degree γ ≤ 2 * m then weakMultiDeriv γ hγ u (Φ x) else 0
  calc ∑ β ∈ s.attach, a β.val x *
          weakMultiDeriv β.val (mem_multiIndicesLe.1 β.property) (complexWkpCompL hp hΦ u) x
      = ∑ β ∈ s, ∑ γ ∈ s, a β x * ((chainRuleCoeff Φ β γ x : ℝ) : ℂ) * D γ := by
        rw [Finset.sum_congr rfl fun β _ ↦ by rw [hch β], ← Finset.sum_attach s]
        refine Finset.sum_congr rfl fun β _ ↦ ?_; rw [Finset.mul_sum]
        calc _ = ∑ γ ∈ multiIndicesLe N (MultiIndex.degree β.val),
              a β.val x * ((chainRuleCoeff Φ β.val γ x : ℝ) : ℂ) * D γ := by
              rw [← Finset.sum_attach (multiIndicesLe N (MultiIndex.degree β.val))]
              exact Finset.sum_congr rfl fun γ _ ↦ by
                simp only [D, (mem_multiIndicesLe.1 γ.property).trans
                    (mem_multiIndicesLe.1 β.property),
                  ↓reduceDIte]; ring
          _ = _ := Finset.sum_subset (fun γ hγ ↦ mem_multiIndicesLe.2
                ((mem_multiIndicesLe.1 hγ).trans
                    (mem_multiIndicesLe.1 β.property))) fun γ _ hnot ↦ by
              rw [chainRuleCoeff_eq_zero_of_lt Φ (by have := mt mem_multiIndicesLe.2 hnot; omega)]
              simp
    _ = ∑ γ ∈ s, ∑ β ∈ s, a β x * ((chainRuleCoeff Φ β γ x : ℝ) : ℂ) * D γ := Finset.sum_comm
    _ = _ := by
        rw [← Finset.sum_attach s]
        exact Finset.sum_congr rfl fun γ _ ↦ by
          simp only [s, pushedEllipticCoeffs_apply, hΨΦ hxU, Finset.sum_mul, D,
            mem_multiIndicesLe.1 γ.property, ↓reduceDIte]

end HigherOrderChainRule

/-! ### 3. Affine Reduction from Arbitrary Balls to the Unit Ball -/

section AffineBallReduction

private lemma isChangeOfVariables_affineScale {N k : ℕ} (U V : Opens (Euc N)) (c₀ : Euc N)
    {s : ℝ} (hs : 0 < s) (hmaps : MapsTo (fun x ↦ c₀ + s • x) U V) :
    Wkp.IsChangeOfVariables k U V (fun x ↦ c₀ + s • x) s (s ^ N) := by
  have hfd : ∀ x, fderiv ℝ (fun y ↦ c₀ + s • y) x = s • ContinuousLinearMap.id ℝ (Euc N) :=
    fun x ↦ by
      have h1 : HasFDerivAt (fun y ↦ c₀ + s • y) (0 + s • ContinuousLinearMap.id ℝ (Euc N)) x :=
        (hasFDerivAt_const c₀ x).add ((hasFDerivAt_id x).const_smul s)
      simpa using h1.fderiv
  refine ⟨(contDiff_const.add (contDiff_id.const_smul s)).contDiffOn,
    ((differentiable_const c₀).add (differentiable_id.const_smul s)).differentiableOn,
    fun _ _ _ _ hxy ↦ smul_right_injective _ hs.ne' (add_left_cancel hxy), hmaps,
    fun i hi _ x _ ↦ ?_, pow_pos hs N, fun x _ ↦ ?_⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hi; rw [← norm_iteratedFDeriv_fderiv]
    rcases n with _ | n
    · rw [norm_iteratedFDeriv_zero, hfd x, norm_smul, Real.norm_of_nonneg hs.le]
      exact mul_le_of_le_one_right hs.le ContinuousLinearMap.norm_id_le
    · rw [show fderiv ℝ (fun y ↦ c₀ + s • y) = fun _ ↦ _ from funext hfd,
        iteratedFDeriv_const_of_ne n.succ_ne_zero]; simp [hs.le]
  · rw [hfd x, show (s • ContinuousLinearMap.id ℝ (Euc N)).det = s ^ N by
      change LinearMap.det (s • LinearMap.id (R := ℝ) (M := Euc N)) = s ^ N
      rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin],
      abs_of_pos (pow_pos hs N)]
private lemma browder_resolvent_transfer {N m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {U V : Opens (Euc N)} {Φ Ψ : Euc N → Euc N} {L L' c c' : ℝ}
    (hΦ : Wkp.IsChangeOfVariables (2 * m) U V Φ L c)
    (hΨ : Wkp.IsChangeOfVariables (2 * m) V U Ψ L' c') (hΦi : ContDiffOn ℝ ∞ Φ U)
    (hΨi : ContDiffOn ℝ ∞ Ψ V) (hΨΦ : LeftInvOn Ψ Φ U) (hΦΨ : RightInvOn Ψ Φ V)
    {a : MultiIndex N → Euc N → ℂ} (ha : ∀ α, MultiIndex.degree α ≤ 2 * m →
      MemLp (a α) ⊤ (volume.restrict (U : Set (Euc N)))) {ζ : ℝ}
    (R₁ : Lp ℂ p (volume.restrict (V : Set (Euc N))) →L[ℂ] dirichletDomainSubmodule volume V p m)
    (hr₁ : ∀ f, ellipticOpLpL V p m (pushedEllipticCoeffs Φ Ψ m a)
      (memLp_top_pushedEllipticCoeffs hΦ hΨ ha) (R₁ f).val +
          (ζ : ℂ) • ComplexWkp.toLp (R₁ f).val = f)
    (hl₁ : ∀ u, R₁ (ellipticOpLpL V p m (pushedEllipticCoeffs Φ Ψ m a)
      (memLp_top_pushedEllipticCoeffs hΦ hΨ ha) u.val + (ζ : ℂ) • ComplexWkp.toLp u.val) = u) :
    ∃ R : Lp ℂ p (volume.restrict (U : Set (Euc N))) →L[ℂ] dirichletDomainSubmodule volume U p m,
      (∀ f, ellipticOpLpL U p m a ha (R f).val + (ζ : ℂ) • ComplexWkp.toLp (R f).val = f) ∧
      (∀ u, R (ellipticOpLpL U p m a ha u.val + (ζ : ℂ) • ComplexWkp.toLp u.val) = u) := by
  let LU := ellipticOpLpL U p m a ha; let LV := ellipticOpLpL V p m (pushedEllipticCoeffs Φ Ψ m a)
    (memLp_top_pushedEllipticCoeffs hΦ hΨ ha)
  let T_D : dirichletDomainSubmodule volume V p m →L[ℂ] dirichletDomainSubmodule volume U p m :=
    ((complexWkpCompL hp hΦ).comp (dirichletDomainSubmodule volume V p m).toSubmodule.subtypeL)
      |>.codRestrict (dirichletDomainSubmodule volume U p m).toSubmodule fun v ↦
        complexWkpCompL_mem_dirichletDomainSubmodule hp hΦ hΦi
          hΨ.differentiableOn.continuousOn hΨ.mapsTo hΨΦ v.property
  let S_Lp := compLpComplex (p := p) hΨ
  have hshift : ∀ w : ComplexWkp volume V p (2 * m),
      ((LU (complexWkpCompL hp hΦ w) + (ζ : ℂ) • ComplexWkp.toLp (complexWkpCompL hp hΦ w) :
          Lp ℂ p _) : Euc N → ℂ) =ᵐ[volume.restrict (U : Set (Euc N))]
        fun x ↦ (LV w + (ζ : ℂ) • ComplexWkp.toLp w : Lp ℂ p _) (Φ x) := fun w ↦ by
    filter_upwards [Lp.coeFn_add (LU (complexWkpCompL hp hΦ w))
        ((ζ : ℂ) • ComplexWkp.toLp (complexWkpCompL hp hΦ w)),
      Lp.coeFn_smul (ζ : ℂ) (ComplexWkp.toLp (complexWkpCompL hp hΦ w)),
      ellipticOpLpL_complexWkpCompL_ae hp hΦ hΨ hΨΦ ha w, toLp_complexWkpCompL_ae hp hΦ w,
      hΦ.ae_comp (Lp.coeFn_add (LV w) ((ζ : ℂ) • ComplexWkp.toLp w)),
      hΦ.ae_comp (Lp.coeFn_smul (ζ : ℂ) (ComplexWkp.toLp w))] with x h1 h2 h3 h4 h5 h6
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, h5, Pi.add_apply, h6, Pi.smul_apply]
  refine ⟨T_D.comp (R₁.comp S_Lp), fun f ↦ Lp.ext ?_, fun u ↦ ?_⟩
  · let v := R₁ (S_Lp f)
    have hv_ae : (LV v.val + (ζ : ℂ) • ComplexWkp.toLp v.val : _ → ℂ)
        =ᵐ[volume.restrict (V : Set _)] (S_Lp f : _ → ℂ) := by rw [hr₁ (S_Lp f)]
    change (LU (complexWkpCompL hp hΦ v.val) +
      (ζ : ℂ) • ComplexWkp.toLp (complexWkpCompL hp hΦ v.val) : _ → ℂ) =ᵐ[_] (f : _ → ℂ)
    filter_upwards [hshift v.val, hΦ.ae_comp hv_ae, hΦ.ae_comp (compLpComplex_ae hΨ f),
      ae_restrict_mem U.isOpen.measurableSet] with x h1 h2 h3 hxU; rw [h1, h2, h3, hΨΦ hxU]
  · let v : dirichletDomainSubmodule volume V p m :=
      ⟨complexWkpCompL hp hΨ u.val, complexWkpCompL_mem_dirichletDomainSubmodule hp hΨ hΨi
        hΦ.differentiableOn.continuousOn hΦ.mapsTo hΦΨ u.property⟩
    have hu_eq : complexWkpCompL hp hΦ v.val = u.val := by
      simpa [v] using (complexWkpCompLEquiv hp hΦ hΨ hΦΨ hΨΦ).apply_symm_apply u.val
    have hS_eq : S_Lp (LU u.val + (ζ : ℂ) • ComplexWkp.toLp u.val) =
        LV v.val + (ζ : ℂ) • ComplexWkp.toLp v.val := Lp.ext (by
      have hsh := hshift v.val; rw [hu_eq] at hsh
      filter_upwards [compLpComplex_ae hΨ (LU u.val + (ζ : ℂ) • ComplexWkp.toLp u.val),
        hΨ.ae_comp hsh, ae_restrict_mem V.isOpen.measurableSet] with y h1 h2 hyV
      rw [h1, h2, hΦΨ hyV])
    apply Subtype.ext; change complexWkpCompL hp hΦ
      (R₁ (S_Lp (LU u.val + (ζ : ℂ) • ComplexWkp.toLp u.val))).val = u.val; rw [hS_eq, hl₁ v, hu_eq]
/-- Affine reduction of the shifted Dirichlet resolvent on an arbitrary ball `Metric.ball x₀ r`
(`r > 0`) to the unit ball `Metric.ball 0 1`. -/
theorem browder_dirichlet_ball_resolvent_of_unitBall {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    (hunit : ∀ (a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ)
      (ha_bdd : ∀ α : MultiIndex N, MultiIndex.degree α ≤ 2 * m →
        MemLp (a α) ⊤ (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))),
      (∀ α : MultiIndex N, MultiIndex.degree α = 2 * m →
        ContinuousOn (a α) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1)) →
      IsStronglyEllipticOn (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) m a →
      ∃ ζ₀ : ℝ, 0 < ζ₀ ∧ ∀ ζ : ℝ, ζ₀ ≤ ζ →
        ∃ R : Lp ℂ p (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)) →L[ℂ]
            dirichletDomainSubmodule volume
              ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, Metric.isOpen_ball⟩ p m,
          (∀ f : Lp ℂ p (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)),
            ellipticOpLpL ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, Metric.isOpen_ball⟩
                p m a ha_bdd (R f).val + (ζ : ℂ) • ComplexWkp.toLp (R f).val = f) ∧
          (∀ u : dirichletDomainSubmodule volume
              ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, Metric.isOpen_ball⟩ p m,
            R (ellipticOpLpL ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, Metric.isOpen_ball⟩
                p m a ha_bdd u.val + (ζ : ℂ) • ComplexWkp.toLp u.val) = u))
    (x₀ : EuclideanSpace ℝ (Fin N)) {r : ℝ} (hr : 0 < r)
    (a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ)
    (ha_bdd : ∀ α : MultiIndex N, MultiIndex.degree α ≤ 2 * m →
      MemLp (a α) ⊤ (volume.restrict (Metric.ball x₀ r)))
    (ha_cont : ∀ α : MultiIndex N, MultiIndex.degree α = 2 * m →
      ContinuousOn (a α) (Metric.closedBall x₀ r))
    (hell : IsStronglyEllipticOn (Metric.ball x₀ r) m a) :
    ∃ ζ₀ : ℝ, 0 < ζ₀ ∧ ∀ ζ : ℝ, ζ₀ ≤ ζ →
      ∃ R : Lp ℂ p (volume.restrict (Metric.ball x₀ r)) →L[ℂ]
          dirichletDomainSubmodule volume ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ p m,
        (∀ f : Lp ℂ p (volume.restrict (Metric.ball x₀ r)),
          ellipticOpLpL ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ p m a ha_bdd (R f).val +
            (ζ : ℂ) • ComplexWkp.toLp (R f).val = f) ∧
        (∀ u : dirichletDomainSubmodule volume ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ p m,
          R (ellipticOpLpL ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ p m a ha_bdd u.val +
            (ζ : ℂ) • ComplexWkp.toLp u.val) = u) := by
  let _ := hN; let _ := hm; let _ := hp1
  let U : Opens (Euc N) := ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩
  let V : Opens (Euc N) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  let Φ : Euc N → Euc N := fun x ↦ (-r⁻¹ • x₀) + r⁻¹ • x
  let Ψ : Euc N → Euc N := fun y ↦ x₀ + r • y
  have hΦ_maps : MapsTo Φ U V := fun x hx ↦ by
    change ‖Φ x - 0‖ < 1
    rw [sub_zero, show Φ x = r⁻¹ • (x - x₀) by simp [Φ, add_comm, sub_eq_add_neg],
      norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
    exact (inv_mul_lt_iff₀ hr).2 (by simpa [U, Metric.mem_ball, dist_eq_norm] using hx)
  have hΨ_maps : MapsTo Ψ V U := fun y hy ↦ by
    change dist (x₀ + r • y) x₀ < r
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    simpa [mul_one] using mul_lt_mul_of_pos_left
      (by simpa [V, Metric.mem_ball, dist_eq_norm] using hy : ‖y‖ < 1) hr
  have hΨ_cl : MapsTo Ψ (Metric.closedBall 0 1) (Metric.closedBall x₀ r) := fun y hy ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hy ⊢
    rw [show Ψ y - x₀ = r • y by simp [Ψ], norm_smul, Real.norm_of_nonneg hr.le]
    simpa [sub_zero] using mul_le_mul_of_nonneg_left hy hr.le
  have hΨΦ : LeftInvOn Ψ Φ U := fun x _ ↦ by simp [Φ, Ψ, smul_add, smul_smul, hr.ne']
  have hΦΨ : RightInvOn Ψ Φ V := fun y _ ↦ by simp [Φ, Ψ, smul_add, smul_smul, hr.ne']
  have hΦ_cov := isChangeOfVariables_affineScale (k := 2 * m) U V (-r⁻¹ • x₀) (inv_pos.2 hr) hΦ_maps
  have hΨ_cov := isChangeOfVariables_affineScale (k := 2 * m) V U x₀ hr hΨ_maps
  have hΦi : ContDiff ℝ ∞ Φ := contDiff_const.add (contDiff_id.const_smul r⁻¹)
  have hΨi : ContDiff ℝ ∞ Ψ := contDiff_const.add (contDiff_id.const_smul r)
  obtain ⟨ζ₀, hζ₀, hres⟩ := hunit (pushedEllipticCoeffs Φ Ψ m a)
    (memLp_top_pushedEllipticCoeffs hΦ_cov hΨ_cov ha_bdd)
    (continuousOn_pushedEllipticCoeffs_top isOpen_univ (subset_univ _)
      (hΦi.of_le (WithTop.coe_le_coe.2 le_top)).contDiffOn hΨi.continuous.continuousOn
      hΨ_cl ha_cont)
    (isStronglyEllipticOn_pushedEllipticCoeffs_of_isChangeOfVariables hΦ_cov hΨ_cov hΦΨ hell)
  refine ⟨ζ₀, hζ₀, fun ζ hζ ↦ ?_⟩
  obtain ⟨R₁, hr₁, hl₁⟩ := hres ζ hζ
  exact browder_resolvent_transfer hp_top hΦ_cov hΨ_cov hΦi.contDiffOn hΨi.contDiffOn
    hΨΦ hΦΨ ha_bdd R₁ hr₁ hl₁

end AffineBallReduction

/-! ### 4. Explicit `C^∞` Volume-Preserving Boundary Flattening Charts for the Unit Ball -/

section UnitBallCharts

/-- Open upper half-space `{y ∈ ℝ^{d+1} | 0 < y (Fin.last d)}`. -/
def upperHalfSpace (d : ℕ) : Opens (EuclideanSpace ℝ (Fin (d + 1))) :=
  ⟨{y | 0 < y (Fin.last d)},
    isOpen_lt continuous_const (EuclideanSpace.proj (Fin.last d)).continuous⟩
theorem mem_upperHalfSpace_iff {d : ℕ} {y : EuclideanSpace ℝ (Fin (d + 1))} :
    y ∈ (upperHalfSpace d : Set (EuclideanSpace ℝ (Fin (d + 1)))) ↔ 0 < y (Fin.last d) := Iff.rfl
/-- A `C^∞` volume-preserving boundary flattening chart around a boundary point `p₀` of the unit
ball `Metric.ball 0 1` in `EuclideanSpace ℝ (Fin (d + 1))`. -/
structure BallBoundaryChart (d : ℕ) (p₀ : EuclideanSpace ℝ (Fin (d + 1))) where
  /-- Open chart domain around the boundary point `p₀`. -/
  U : Opens (EuclideanSpace ℝ (Fin (d + 1)))
  /-- Open flattened target neighborhood around `0`. -/
  V : Opens (EuclideanSpace ℝ (Fin (d + 1)))
  p₀_mem_U : p₀ ∈ (U : Set (EuclideanSpace ℝ (Fin (d + 1))))
  zero_mem_V : (0 : EuclideanSpace ℝ (Fin (d + 1))) ∈ (V : Set (EuclideanSpace ℝ (Fin (d + 1))))
  isBounded_U : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin (d + 1))))
  isBounded_V : Bornology.IsBounded (V : Set (EuclideanSpace ℝ (Fin (d + 1))))
  /-- Smooth volume-preserving flattening diffeomorphism `U → V`. -/
  Φ : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))
  /-- Smooth volume-preserving inverse diffeomorphism `V → U`. -/
  Ψ : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))
  contDiffOn_Φ : ContDiffOn ℝ ∞ Φ U
  contDiffOn_Ψ : ContDiffOn ℝ ∞ Ψ V
  exists_open_closure_contDiffOn_Φ : ∃ W : Opens (EuclideanSpace ℝ (Fin (d + 1))),
    closure (U : Set (EuclideanSpace ℝ (Fin (d + 1)))) ⊆ W ∧ ContDiffOn ℝ ∞ Φ W
  exists_open_closure_contDiffOn_Ψ : ∃ W : Opens (EuclideanSpace ℝ (Fin (d + 1))),
    closure (V : Set (EuclideanSpace ℝ (Fin (d + 1)))) ⊆ W ∧ ContDiffOn ℝ ∞ Ψ W
  mapsTo_Φ : MapsTo Φ U V
  mapsTo_Ψ : MapsTo Ψ V U
  leftInvOn : LeftInvOn Ψ Φ U
  rightInvOn : RightInvOn Ψ Φ V
  Φ_p₀ : Φ p₀ = 0
  maps_ball_iff : ∀ x ∈ (U : Set (EuclideanSpace ℝ (Fin (d + 1)))),
    x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↔
      Φ x ∈ (upperHalfSpace d : Set (EuclideanSpace ℝ (Fin (d + 1))))
  isChangeOfVariables_Φ : ∀ k : ℕ, ∃ L : ℝ, Wkp.IsChangeOfVariables k U V Φ L 1
  isChangeOfVariables_Ψ : ∀ k : ℕ, ∃ L : ℝ, Wkp.IsChangeOfVariables k V U Ψ L 1
  isChangeOfVariables_Φ_inter : ∀ k : ℕ, ∃ L : ℝ, Wkp.IsChangeOfVariables k
    (U ⊓ ⟨Metric.ball 0 1, Metric.isOpen_ball⟩) (V ⊓ upperHalfSpace d) Φ L 1
  isChangeOfVariables_Ψ_inter : ∀ k : ℕ, ∃ L : ℝ, Wkp.IsChangeOfVariables k
    (V ⊓ upperHalfSpace d) (U ⊓ ⟨Metric.ball 0 1, Metric.isOpen_ball⟩) Ψ L 1
private def tangSq (d : ℕ) (z : Euc (d + 1)) : ℝ := ∑ i : Fin d, (z i.castSucc) ^ 2
private lemma norm_sq_eq_tangSq_add_last (d : ℕ) (z : Euc (d + 1)) :
    ‖z‖ ^ 2 = tangSq d z + (z (Fin.last d)) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]; simp only [tangSq, Real.norm_eq_abs,
    sq_abs]
private lemma tangSq_add_smul_last (d : ℕ) (z : Euc (d + 1)) (t : ℝ) :
    tangSq d (z + t • EuclideanSpace.single (Fin.last d) 1) = tangSq d z :=
  Finset.sum_congr rfl fun i _ ↦ by simp [PiLp.add_apply, PiLp.smul_apply, Fin.castSucc_ne_last i]
private lemma contDiff_tangSq (d : ℕ) : ContDiff ℝ ∞ (tangSq d) :=
  ContDiff.sum fun i _ ↦ ((EuclideanSpace.proj (𝕜 := ℝ) i.castSucc).contDiff).pow 2
private lemma det_shear_eq_one (d : ℕ) (s : ℝ) {Vbig : Opens (Euc (d + 1))}
    {hfun : Euc (d + 1) → ℝ} (hh : ContDiffOn ℝ ∞ hfun Vbig)
    (hinv : ∀ z (t : ℝ), hfun (z + t • EuclideanSpace.single (Fin.last d) 1) = hfun z)
    {z : Euc (d + 1)} (hz : z ∈ (Vbig : Set _)) :
    (fderiv ℝ (fun y ↦ y + (s * hfun y) • EuclideanSpace.single (Fin.last d) 1) z).det = 1 := by
  let eL : Euc (d + 1) := EuclideanSpace.single (Fin.last d) 1
  have hhd := ((hh.differentiableOn (by simp)).differentiableAt
    (Vbig.isOpen.mem_nhds hz)).hasFDerivAt
  have hSd : HasFDerivAt (fun y ↦ y + (s * hfun y) • eL)
      (ContinuousLinearMap.id ℝ _ + (s • fderiv ℝ hfun z).smulRight eL) z :=
    (hasFDerivAt_id z).add ((hhd.const_mul s).smul_const eL)
  rw [hSd.fderiv]; let L := s • fderiv ℝ hfun z
  have hL : L eL = 0 := by
    have hl : HasDerivAt (fun t : ℝ ↦ hfun (z + t • eL)) (fderiv ℝ hfun z eL) 0 :=
      (by simpa using hhd : HasFDerivAt hfun _ (z + (0 : ℝ) • eL)).comp_hasDerivAt 0
        (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const eL).const_add z)
    rw [show (fun t : ℝ ↦ hfun (z + t • eL)) = fun _ ↦ hfun z from funext (hinv z)] at hl
    simp [L, smul_apply, hl.unique (hasDerivAt_const 0 (hfun z))]
  let b := EuclideanSpace.basisFun (Fin (d + 1)) ℝ
  let T : Euc (d + 1) →ₗ[ℝ] Euc (d + 1) :=
    (ContinuousLinearMap.id ℝ (Euc (d + 1)) + L.smulRight eL : _ →L[ℝ] _).toLinearMap
  change LinearMap.det T = 1; rw [← LinearMap.det_toMatrix b.toBasis T]
  let M := LinearMap.toMatrix b.toBasis b.toBasis T
  have hM : ∀ i j : Fin (d + 1), M i j = (if i = j then (1 : ℝ) else 0) +
      (if i = Fin.last d then L (EuclideanSpace.single j 1) else 0) := fun i j ↦ by
    dsimp only [M]; rw [LinearMap.toMatrix_apply]; simp [b, T, eL, PiLp.single_apply]
  have htri : M.IsLowerTriangular := fun i j hij ↦ by
    have hlt : i < j := hij
    rw [hM i j, ite_eq_right_iff.mpr fun h ↦ absurd h hlt.ne,
      ite_eq_right_iff.mpr fun h ↦ absurd h (lt_of_lt_of_le hlt (Fin.le_last j)).ne, add_zero]
  rw [Matrix.det_of_isLowerTriangular M htri]; refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [hM i i, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  by_cases hil : i = Fin.last d <;> simp [hil, eL, hL]
private lemma isChangeOfVariables_of_compact_closure {N : ℕ} {U V W : Opens (Euc N)}
    {Φ Ψ : Euc N → Euc N} (hU_bdd : Bornology.IsBounded (U : Set (Euc N)))
    (hUW : closure (U : Set (Euc N)) ⊆ W) (hΦ : ContDiffOn ℝ ∞ Φ W) (hmaps : MapsTo Φ U V)
    (hinv : ∀ x, Ψ (Φ x) = x) (hdet : ∀ x ∈ (U : Set (Euc N)), |(fderiv ℝ Φ x).det| = 1)
    (k : ℕ) : ∃ L : ℝ, Wkp.IsChangeOfVariables k U V Φ L 1 := by
  have hcpt := Metric.isCompact_of_isClosed_isBounded isClosed_closure hU_bdd.closure
  have heach : ∀ i ≤ k, ∃ Mi : ℝ, 0 ≤ Mi ∧ ∀ x ∈ closure (U : Set (Euc N)),
      ‖iteratedFDeriv ℝ i Φ x‖ ≤ Mi := fun i _ ↦ by
    have hcont : ContinuousOn (fun x ↦ ‖iteratedFDeriv ℝ i Φ x‖) (closure (U : Set (Euc N))) :=
      ContinuousOn.norm fun x hx ↦ ((hΦ.contDiffAt (W.isOpen.mem_nhds (hUW hx)))
        |>.continuousAt_iteratedFDeriv (by exact_mod_cast le_top)).continuousWithinAt
    rcases (closure (U : Set (Euc N))).eq_empty_or_nonempty with hemp | hne
    · exact ⟨0, le_rfl, fun _ hx ↦ by simp [hemp] at hx⟩
    · obtain ⟨x₀, -, hx₀⟩ := hcpt.exists_isMaxOn hne hcont
      exact ⟨max 0 ‖iteratedFDeriv ℝ i Φ x₀‖, le_max_left _ _,
        fun x hx ↦ (hx₀ hx).trans (le_max_right _ _)⟩
  choose Mi hMi0 hMi using heach
  let f : {j // j ∈ Finset.range (k + 1)} → ℝ :=
    fun j ↦ Mi j.val (Nat.lt_succ_iff.1 (Finset.mem_range.1 j.property))
  refine ⟨∑ i ∈ (Finset.range (k + 1)).attach, f i,
    ⟨(hΦ.mono (subset_closure.trans hUW)).of_le (by exact_mod_cast le_top),
      (hΦ.mono (subset_closure.trans hUW)).differentiableOn (by simp),
      fun _ _ _ _ hxy ↦ by simpa [hinv] using congrArg Ψ hxy, hmaps, fun i _ hik x hx ↦
        (hMi i hik x (subset_closure hx)).trans (Finset.single_le_sum (f := f)
          (fun j _ ↦ hMi0 j.val _)
          (Finset.mem_attach _ ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_le hik)⟩)),
      one_pos, fun x hx ↦ (hdet x hx).ge⟩⟩
private lemma isChangeOfVariables_restrict_inf {N k : ℕ} {U V U' V' : Opens (Euc N)}
    {Φ : Euc N → Euc N} {L c : ℝ} (h : Wkp.IsChangeOfVariables k U V Φ L c)
    (hm : MapsTo Φ (U ⊓ U' : Opens (Euc N)) (V ⊓ V' : Opens (Euc N))) :
    Wkp.IsChangeOfVariables k (U ⊓ U') (V ⊓ V') Φ L c :=
  ⟨h.contDiffOn.mono inf_le_left, h.differentiableOn.mono inf_le_left, h.injOn.mono inf_le_left,
    hm, fun i hi1 hik x hx ↦ h.norm_iteratedFDeriv_le i hi1 hik x hx.1, h.pos,
    fun x hx ↦ h.le_abs_det x hx.1⟩
/-- Every boundary point `p₀` (`‖p₀‖ = 1`) of the unit ball admits a `BallBoundaryChart d p₀`. -/
theorem exists_ballBoundaryChart {d : ℕ} {p₀ : EuclideanSpace ℝ (Fin (d + 1))} (hp₀ : ‖p₀‖ = 1) :
    Nonempty (BallBoundaryChart d p₀) := by
  let eL : Euc (d + 1) := EuclideanSpace.single (Fin.last d) 1
  let Q : Euc (d + 1) ≃ₗᵢ[ℝ] Euc (d + 1) := Submodule.reflection (ℝ ∙ (p₀ - (-eL)))ᗮ
  have hQp₀ : Q p₀ = -eL := Submodule.reflection_sub (hp₀.trans (by simp [eL, PiLp.norm_single]))
  have hQQ : ∀ z, Q (Q z) = z := Submodule.reflection_reflection _
  let Qc : Euc (d + 1) →L[ℝ] Euc (d + 1) := Q.toContinuousLinearEquiv.toContinuousLinearMap
  have hQ_det : |Qc.det| = 1 := by
    have hsq : Qc.toLinearMap.det * Qc.toLinearMap.det = 1 := by
      rw [← LinearMap.det_comp, show Qc.toLinearMap.comp Qc.toLinearMap = LinearMap.id from
        LinearMap.ext hQQ, LinearMap.det_id]
    change |Qc.toLinearMap.det| = 1
    nlinarith [sq_abs Qc.toLinearMap.det, abs_nonneg Qc.toLinearMap.det]
  let hfun : Euc (d + 1) → ℝ := fun z ↦ Real.sqrt (1 - tangSq d z)
  let Sh (s : ℝ) : Euc (d + 1) → Euc (d + 1) := fun z ↦ z + (s * hfun z) • eL
  have hSh_t : ∀ s z, tangSq d (Sh s z) = tangSq d z := fun _ z ↦ tangSq_add_smul_last d z _
  have hSh_inv : ∀ s z, Sh (-s) (Sh s z) = z := fun s z ↦ by
    dsimp only [Sh]; rw [show hfun (Sh s z) = hfun z by simp [hfun, hSh_t]]; simp [add_assoc]
  let Φ : Euc (d + 1) → Euc (d + 1) := fun x ↦ Sh 1 (Q x)
  let Ψ : Euc (d + 1) → Euc (d + 1) := fun y ↦ Q (Sh (-1) y)
  have hΨΦ : ∀ x, Ψ (Φ x) = x := fun x ↦ by simp [Φ, Ψ, hSh_inv 1 (Q x), hQQ]
  have hΦΨ : ∀ y, Φ (Ψ y) = y := fun y ↦ by simpa [Φ, Ψ, hQQ] using hSh_inv (-1) y
  let Vbig : Opens (Euc (d + 1)) := ⟨{z | tangSq d z < 1 / 2},
    isOpen_lt (contDiff_tangSq d).continuous continuous_const⟩
  let V : Opens (Euc (d + 1)) := ⟨{y | tangSq d y < 1 / 4 ∧ |y (Fin.last d)| < 1 / 2},
    (isOpen_lt (contDiff_tangSq d).continuous continuous_const).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last d)).continuous.abs continuous_const)⟩
  let Ubig : Opens (Euc (d + 1)) := ⟨Q ⁻¹' (Vbig : Set _), Vbig.isOpen.preimage Q.continuous⟩
  have hh_diff : ContDiffOn ℝ ∞ hfun Vbig := fun z hz ↦
    ((Real.contDiffAt_sqrt (by have : tangSq d z < 1 / 2 := hz; linarith)).comp z
      ((contDiff_const.sub (contDiff_tangSq d)).contDiffAt)).contDiffWithinAt
  have hSh_diff : ∀ s, ContDiffOn ℝ ∞ (Sh s) Vbig := fun _ ↦
    contDiffOn_id.add ((contDiffOn_const.mul hh_diff).smul contDiffOn_const)
  have hΦ_big : ContDiffOn ℝ ∞ Φ Ubig :=
    (hSh_diff 1).comp Q.toContinuousLinearEquiv.contDiff.contDiffOn (fun _ hx ↦ hx)
  have hΨ_big : ContDiffOn ℝ ∞ Ψ Vbig :=
    Q.toContinuousLinearEquiv.contDiff.comp_contDiffOn (hSh_diff (-1))
  let U : Opens (Euc (d + 1)) := ⟨Φ ⁻¹' (V : Set (Euc (d + 1))), V.isOpen.preimage
    ((continuous_id.add ((continuous_const.mul (Real.continuous_sqrt.comp
      (continuous_const.sub (contDiff_tangSq d).continuous))).smul
      continuous_const)).comp Q.continuous)⟩
  have hV_cl : closure (V : Set (Euc (d + 1))) ⊆ (Vbig : Set (Euc (d + 1))) := fun y hy ↦ by
    have : tangSq d y ≤ 1 / 4 := closure_minimal
      (fun _ (hz : _ ∈ (V : Set (Euc (d + 1)))) ↦ hz.1.le)
      (isClosed_le (contDiff_tangSq d).continuous continuous_const) hy
    change tangSq d y < 1 / 2; linarith
  have hU_cl : closure (U : Set (Euc (d + 1))) ⊆ (Ubig : Set (Euc (d + 1))) := fun x hx ↦ by
    have : tangSq d (Q x) ≤ 1 / 4 := closure_minimal
      (fun z (hz : _ ∈ (U : Set (Euc (d + 1)))) ↦ by simpa [Φ, hSh_t] using hz.1.le)
      (isClosed_le ((contDiff_tangSq d).continuous.comp Q.continuous) continuous_const) hx
    change tangSq d (Q x) < 1 / 2; linarith
  have hV_norm : ∀ y ∈ (V : Set (Euc (d + 1))), ‖y‖ < 1 := fun y hy ↦ by
    have : ‖y‖ ^ 2 < 1 := by
      rw [norm_sq_eq_tangSq_add_last]
      nlinarith [hy.1, hy.2, sq_abs (y (Fin.last d)), abs_nonneg (y (Fin.last d))]
    nlinarith [norm_nonneg y]
  have hV_bdd : Bornology.IsBounded (V : Set (Euc (d + 1))) :=
    (Metric.isBounded_ball (x := (0 : Euc (d + 1))) (r := 1)).subset fun y hy ↦ by
      rw [Metric.mem_ball, dist_zero_right]; exact hV_norm y hy
  have hU_bdd : Bornology.IsBounded (U : Set (Euc (d + 1))) :=
    (Metric.isBounded_ball (x := (0 : Euc (d + 1))) (r := 2)).subset fun x hx ↦ by
      rw [Metric.mem_ball, dist_zero_right]
      have hQx : Q x = Φ x + ((-1) * hfun (Φ x)) • eL := by
        simpa [Ψ, Sh, hQQ] using congrArg Q (hΨΦ x).symm
      have hrt : ‖((-1) * hfun (Φ x)) • eL‖ ≤ 1 := by
        rw [norm_smul, show ‖eL‖ = 1 by simp [eL, PiLp.norm_single], mul_one, Real.norm_eq_abs,
          neg_one_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
        have ht0 : 0 ≤ tangSq d (Φ x) := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        exact Real.sqrt_le_one.2 (by linarith)
      calc ‖x‖ = ‖Q x‖ := (Q.norm_map x).symm
        _ ≤ ‖Φ x‖ + ‖((-1) * hfun (Φ x)) • eL‖ := by rw [hQx]; exact norm_add_le _ _
        _ < 2 := by linarith [hV_norm (Φ x) hx]
  have hΦ_p₀ : Φ p₀ = 0 := by
    have ht0 : tangSq d (-eL) = 0 := Finset.sum_eq_zero fun i _ ↦ by
      simp [eL, PiLp.neg_apply, Fin.castSucc_ne_last i]
    simp [Φ, hQp₀, Sh, hfun, ht0]
  have h0V : (0 : Euc (d + 1)) ∈ (V : Set _) := ⟨by simp [tangSq], by norm_num⟩
  have hmΨ : MapsTo Ψ V U := fun y hy ↦ by change Φ (Ψ y) ∈ (V : Set _); rw [hΦΨ y]; exact hy
  have hball : ∀ x ∈ (U : Set _), x ∈ Metric.ball (0 : Euc (d + 1)) 1 ↔
      Φ x ∈ (upperHalfSpace d : Set _) := fun x hx ↦ by
    rw [Metric.mem_ball, dist_zero_right, mem_upperHalfSpace_iff]
    let z := Q x; let y := Φ x; have htz : tangSq d z = tangSq d y := (hSh_t 1 z).symm
    have hsq : (hfun z) ^ 2 = 1 - tangSq d z := Real.sq_sqrt (by linarith [hx.1])
    have hgt : 1 / 2 < hfun z := by
      have : (1 / 2 : ℝ) ^ 2 < (hfun z) ^ 2 := by linarith [hx.1]
      nlinarith [Real.sqrt_nonneg (1 - tangSq d z)]
    have hzl : z (Fin.last d) = y (Fin.last d) - hfun z := by
      have : y (Fin.last d) = z (Fin.last d) + hfun z := by simp [y, Φ, z, Sh, eL]
      linarith
    have hfac : 1 - ‖x‖ ^ 2 = y (Fin.last d) * (2 * hfun z - y (Fin.last d)) := by
      rw [← Q.norm_map x, norm_sq_eq_tangSq_add_last, hzl]; nlinarith [hsq]
    have hpos : 0 < 2 * hfun z - y (Fin.last d) := by linarith [(abs_lt.1 hx.2).2]
    refine ⟨fun hlt ↦ (mul_pos_iff_of_pos_right hpos).1
        (by rw [← hfac]; nlinarith [norm_nonneg x]),
      fun hy ↦ by have : 0 < 1 - ‖x‖ ^ 2 := by rw [hfac]; exact mul_pos hy hpos
                  nlinarith [norm_nonneg x]⟩
  have hdet_comp : ∀ {f g : Euc (d + 1) → Euc (d + 1)} {x : Euc (d + 1)}
      {A B : Euc (d + 1) →L[ℝ] Euc (d + 1)}, HasFDerivAt f A (g x) → HasFDerivAt g B x →
      |(fderiv ℝ (f ∘ g) x).det| = |A.det| * |B.det| := fun {_ _ x A B} hf hg ↦ by
    rw [(hf.comp x hg).fderiv]
    exact (congrArg abs (LinearMap.det_comp A.toLinearMap B.toLinearMap)).trans (abs_mul _ _)
  have hdet_sh : ∀ s (z : Euc (d + 1)), z ∈ (Vbig : Set _) → (fderiv ℝ (Sh s) z).det = 1 :=
    fun s _ hz ↦ det_shear_eq_one d s hh_diff (fun z t ↦ by simp [hfun, tangSq_add_smul_last]) hz
  have hcov_Φ : ∀ k, ∃ L, Wkp.IsChangeOfVariables k U V Φ L 1 :=
    isChangeOfVariables_of_compact_closure hU_bdd hU_cl hΦ_big (fun _ hx ↦ hx) hΨΦ fun x hx ↦ by
      have hxb : Q x ∈ (Vbig : Set _) := hU_cl (subset_closure hx)
      change |(fderiv ℝ (Sh 1 ∘ Qc) x).det| = 1
      rw [hdet_comp (f := Sh 1) (g := Qc) ((hSh_diff 1 |>.differentiableOn
        (by simp)).differentiableAt (Vbig.isOpen.mem_nhds hxb)).hasFDerivAt Qc.hasFDerivAt,
        hdet_sh 1 _ hxb, hQ_det]; simp
  have hcov_Ψ : ∀ k, ∃ L, Wkp.IsChangeOfVariables k V U Ψ L 1 :=
    isChangeOfVariables_of_compact_closure hV_bdd hV_cl hΨ_big hmΨ hΦΨ fun y hy ↦ by
      have hyb : y ∈ (Vbig : Set _) := hV_cl (subset_closure hy)
      change |(fderiv ℝ (Qc ∘ Sh (-1)) y).det| = 1
      rw [hdet_comp (f := Qc) (g := Sh (-1)) Qc.hasFDerivAt ((hSh_diff (-1) |>.differentiableOn
        (by simp)).differentiableAt (Vbig.isOpen.mem_nhds hyb)).hasFDerivAt,
        hQ_det, hdet_sh (-1) _ hyb]; simp
  exact ⟨{
    U := U, V := V, p₀_mem_U := (by change Φ p₀ ∈ (V : Set _); rw [hΦ_p₀]; exact h0V),
    zero_mem_V := h0V, isBounded_U := hU_bdd, isBounded_V := hV_bdd, Φ := Φ, Ψ := Ψ,
    contDiffOn_Φ := hΦ_big.mono (subset_closure.trans hU_cl),
    contDiffOn_Ψ := hΨ_big.mono (subset_closure.trans hV_cl),
    exists_open_closure_contDiffOn_Φ := ⟨Ubig, hU_cl, hΦ_big⟩,
    exists_open_closure_contDiffOn_Ψ := ⟨Vbig, hV_cl, hΨ_big⟩,
    mapsTo_Φ := fun _ hx ↦ hx, mapsTo_Ψ := hmΨ, leftInvOn := fun x _ ↦ hΨΦ x,
    rightInvOn := fun y _ ↦ hΦΨ y, Φ_p₀ := hΦ_p₀, maps_ball_iff := hball,
    isChangeOfVariables_Φ := hcov_Φ, isChangeOfVariables_Ψ := hcov_Ψ,
    isChangeOfVariables_Φ_inter := fun k ↦ (hcov_Φ k).imp fun _ h ↦
      isChangeOfVariables_restrict_inf h fun x ⟨hxU, hxB⟩ ↦ ⟨h.mapsTo hxU, (hball x hxU).1 hxB⟩,
    isChangeOfVariables_Ψ_inter := fun k ↦ (hcov_Ψ k).imp fun _ h ↦
      isChangeOfVariables_restrict_inf h fun y ⟨hyV, hyH⟩ ↦
        ⟨h.mapsTo hyV, (hball (Ψ y) (h.mapsTo hyV)).2 (by simpa [hΦΨ y] using hyH)⟩ }⟩

end UnitBallCharts

end HigherOrderElliptic
