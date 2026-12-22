module

public import PaperLib.Analysis.Normed.AsymptoticConvexity.Fragmentability
public import PaperLib.Analysis.Normed.Daugavet.Basic
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Normed.Operator.DunfordPettis.Basic

import PaperLib.Analysis.Normed.AsymptoticConvexity.Sprawling
import PaperLib.Analysis.Normed.Daugavet.Examples
import PaperLib.Analysis.LocallyConvex.ConeSeparation
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import TauCeti.Analysis.Convex.Extreme
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.Analysis.Normed.Lp.Schur
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.Dual.Goldstine
import TauCeti.Analysis.Normed.Module.WeakSpace.FiniteDimensional
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# The Daugavet Property, Shvydkoy's Diameter-$2$ Theorem, and the Schur Property

This module connects the Daugavet property (`PaperLib.NormedSpace.AsymptoticConvexity.IsDaugavet`,
factored onto `PaperLib.Daugavet.HasDaugavetProperty`) and the Schur property
(`PaperLib.NormedSpace.AsymptoticConvexity.HasSchurProperty`), establishes their invariance under
linear isometric and continuous linear equivalences, proves Shvydkoy's theorem that every nonempty
relatively weakly open subset of the closed unit ball of a nontrivial real Banach space with the
Daugavet property has norm diameter $2$, and deduces failure of `PCP` and of any equivalent `AUC`
norm together with concrete witnesses.

## Main definitions

* `PaperLib.NormedSpace.AsymptoticConvexity.IsDaugavet`: typeclass factoring onto
  `PaperLib.Daugavet.HasDaugavetProperty` whenever `‖ContinuousLinearMap.id 𝕜 E‖ = 1`
  (equivalent to `‖id + smulRight f y‖ = ‖id‖ + ‖smulRight f y‖` on all seminormed spaces).
* `PaperLib.NormedSpace.AsymptoticConvexity.HasSchurProperty`: typeclass asserting that every
  weakly convergent sequence in `E` converges in norm.

## Main results

* `PaperLib.NormedSpace.AsymptoticConvexity.IsDaugavet.opNorm_id_add_smulRight`,
  `PaperLib.NormedSpace.AsymptoticConvexity.isDaugavet_def`,
  `PaperLib.NormedSpace.AsymptoticConvexity.isDaugavet_iff`,
  `PaperLib.NormedSpace.AsymptoticConvexity.isDaugavet_iff_hasDaugavetProperty`,
  `PaperLib.NormedSpace.AsymptoticConvexity.LinearIsometryEquiv.isDaugavet_iff`:
  characterizations, bridges to `PaperLib.Daugavet.HasDaugavetProperty`, and isometric invariance
  of the Daugavet property.
* `PaperLib.NormedSpace.AsymptoticConvexity.hasSchurProperty_def`,
  `PaperLib.NormedSpace.AsymptoticConvexity.hasSchurProperty_iff`,
  `PaperLib.NormedSpace.AsymptoticConvexity.hasSchurProperty_iff_tendsto_zero`,
  `AsymptoticConvexity.ContinuousLinearMap.isDunfordPettis_of_hasSchurProperty`,
  `PaperLib.NormedSpace.AsymptoticConvexity.ContinuousLinearEquiv.hasSchurProperty_congr`:
  characterizations, Dunford--Pettis implication, and isomorphic invariance of the Schur property.
* `PaperLib.NormedSpace.AsymptoticConvexity.diam_weaklyOpen_closedBall_eq_two_of_isDaugavet`:
  Shvydkoy's theorem that every nonempty relatively weakly open subset of the closed unit ball of a
  nontrivial real normed space with the Daugavet property has norm diameter `2`.
* `PaperLib.NormedSpace.AsymptoticConvexity.not_hasPointOfContinuityProperty_of_isDaugavet`,
  `PaperLib.NormedSpace.AsymptoticConvexity.not_isAsymptoticallyUniformlyConvex_of_isDaugavet`,
  `AsymptoticConvexity.not_continuousLinearEquiv_of_isDaugavet_of_isAsymptoticallyUniformlyConvex`,
  `PaperLib.NormedSpace.AsymptoticConvexity.not_finiteDimensional_of_isDaugavet`: failure of `PCP`,
  `AUC` (when complete), equivalent `AUC` Banach renorming, and finite-dimensionality for
  nontrivial real normed spaces with the Daugavet property.
* `PaperLib.NormedSpace.AsymptoticConvexity.FiniteDimensional.toHasSchurProperty`,
  `PaperLib.NormedSpace.AsymptoticConvexity.lp.hasSchurProperty_one`,
  `PaperLib.NormedSpace.AsymptoticConvexity.not_hasSchurProperty_c0`,
  `PaperLib.NormedSpace.AsymptoticConvexity.not_isAsymptoticallyMidpointUniformlyConvex_c0`,
  `PaperLib.NormedSpace.AsymptoticConvexity.Lp.isDaugavet_one_unitInterval`:
  concrete finite- and infinite-dimensional Schur, AMUC, and Daugavet witnesses.

## References

* V. M. Kadets, R. V. Shvidkoy, G. G. Sirotkin, and D. Werner, *Banach spaces with the Daugavet
  property*, Trans. Amer. Math. Soc. **352** (2000), no. 2, 855–873,
  `doi:10.1090/s0002-9947-99-02377-6`.
* R. V. Shvydkoy, *Geometric aspects of the Daugavet property*, J. Funct. Anal. **176** (2000),
  no. 2, 198–212, `doi:10.1006/jfan.2000.3626`.
* F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*, 2nd ed., Graduate Texts in
  Mathematics **233**, Springer, 2016, `doi:10.1007/978-3-319-31557-7`.
* T. Hytönen, J. van Neerven, M. Veraar, and L. W. Weis, *Analysis in Banach Spaces*, Springer,
  2016, `doi:10.1007/978-3-319-48520-1`.
* Florent P. Baudier, *The Kadets--Werner modification of Bourgain--Rosenthal space is
  asymptotically midpoint uniformly convex*, arXiv:2609.21283 (2026) (source licensed under CC
  BY 4.0).
-/

public section

open Bornology Filter Metric NormedSpace Set Submodule Topology
open scoped ZeroAtInfty

namespace PaperLib.NormedSpace.AsymptoticConvexity

/-! ### 1. The Daugavet property and the Schur property -/

section Defs

/-- A normed space `E` over `𝕜` has the *Daugavet property* if whenever
`‖ContinuousLinearMap.id 𝕜 E‖ = 1`, `E` satisfies the canonical Daugavet property
`PaperLib.Daugavet.HasDaugavetProperty 𝕜 E` (equivalently,
`‖id + smulRight f y‖ = ‖id‖ + ‖smulRight f y‖` for all `f : StrongDual 𝕜 E` and `y : E`). -/
class IsDaugavet (𝕜 E : Type*) [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] : Prop where
  /-- On spaces with unit-norm identity, `E` satisfies `PaperLib.Daugavet.HasDaugavetProperty`. -/
  hasDaugavetProperty_of_norm_id :
    ‖ContinuousLinearMap.id 𝕜 E‖ = 1 → PaperLib.Daugavet.HasDaugavetProperty 𝕜 E

/-- Every space with `PaperLib.Daugavet.HasDaugavetProperty` satisfies `IsDaugavet`. -/
instance instIsDaugavetOfHasDaugavetProperty {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [h : PaperLib.Daugavet.HasDaugavetProperty 𝕜 E] :
    IsDaugavet 𝕜 E :=
  ⟨fun _ ↦ h⟩

/-- On a space with unit-norm identity, `IsDaugavet` yields
`PaperLib.Daugavet.HasDaugavetProperty`. -/
theorem IsDaugavet.toHasDaugavetProperty {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [IsDaugavet 𝕜 E]
    (hId : ‖ContinuousLinearMap.id 𝕜 E‖ = 1) :
    PaperLib.Daugavet.HasDaugavetProperty 𝕜 E :=
  IsDaugavet.hasDaugavetProperty_of_norm_id hId

/-- On a nontrivial normed space, `IsDaugavet` yields
`PaperLib.Daugavet.HasDaugavetProperty`. -/
theorem IsDaugavet.hasDaugavetProperty {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Nontrivial E] [IsDaugavet 𝕜 E] :
    PaperLib.Daugavet.HasDaugavetProperty 𝕜 E :=
  IsDaugavet.hasDaugavetProperty_of_norm_id ContinuousLinearMap.norm_id

/-- On a space with unit-norm identity, `IsDaugavet` is equivalent to
`PaperLib.Daugavet.HasDaugavetProperty`. -/
theorem isDaugavet_iff_hasDaugavetProperty {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hId : ‖ContinuousLinearMap.id 𝕜 E‖ = 1) :
    IsDaugavet 𝕜 E ↔ PaperLib.Daugavet.HasDaugavetProperty 𝕜 E :=
  ⟨fun h ↦ h.hasDaugavetProperty_of_norm_id hId, fun h ↦ ⟨fun _ ↦ h⟩⟩

private lemma opNorm_eq_zero_of_norm_id_ne_one {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (hId : ‖ContinuousLinearMap.id 𝕜 F‖ ≠ 1) (T : E →L[𝕜] F) : ‖T‖ = 0 :=
  le_antisymm (T.opNorm_le_bound le_rfl fun x ↦ by
    simp [PaperLib.Daugavet.norm_eq_zero_of_norm_id_ne_one hId (T x)]) (norm_nonneg T)

/-- Characterization of `PaperLib.NormedSpace.AsymptoticConvexity.IsDaugavet`. -/
@[grind =]
theorem isDaugavet_iff (𝕜 E : Type*) [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] :
    IsDaugavet 𝕜 E ↔
      ∀ (f : StrongDual 𝕜 E) (y : E),
        ‖ContinuousLinearMap.id 𝕜 E + ContinuousLinearMap.smulRight f y‖ =
          ‖ContinuousLinearMap.id 𝕜 E‖ + ‖ContinuousLinearMap.smulRight f y‖ := by
  by_cases hId : ‖ContinuousLinearMap.id 𝕜 E‖ = 1
  · rw [isDaugavet_iff_hasDaugavetProperty hId, PaperLib.Daugavet.hasDaugavetProperty_def]
    simp only [hId]
  · have hid0 : ‖ContinuousLinearMap.id 𝕜 E‖ = 0 :=
      opNorm_eq_zero_of_norm_id_ne_one hId (ContinuousLinearMap.id 𝕜 E)
    have hsmul0 : ∀ (f : StrongDual 𝕜 E) (y : E),
        ‖ContinuousLinearMap.smulRight f y‖ = 0 := fun f y ↦
      opNorm_eq_zero_of_norm_id_ne_one hId (ContinuousLinearMap.smulRight f y)
    have hadd0 : ∀ (f : StrongDual 𝕜 E) (y : E),
        ‖ContinuousLinearMap.id 𝕜 E + ContinuousLinearMap.smulRight f y‖ = 0 := fun f y ↦
      opNorm_eq_zero_of_norm_id_ne_one hId
        (ContinuousLinearMap.id 𝕜 E + ContinuousLinearMap.smulRight f y)
    simp only [hid0, hsmul0, hadd0, add_zero, implies_true, iff_true]
    exact ⟨fun h ↦ absurd h hId⟩

/-- The Daugavet norm identity for every rank-one continuous linear operator. -/
theorem IsDaugavet.opNorm_id_add_smulRight {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [h : IsDaugavet 𝕜 E]
    (f : StrongDual 𝕜 E) (y : E) :
    ‖ContinuousLinearMap.id 𝕜 E + ContinuousLinearMap.smulRight f y‖ =
      ‖ContinuousLinearMap.id 𝕜 E‖ + ‖ContinuousLinearMap.smulRight f y‖ :=
  (isDaugavet_iff 𝕜 E).mp h f y

/-- Definitional formula for `PaperLib.NormedSpace.AsymptoticConvexity.IsDaugavet`. -/
theorem isDaugavet_def (𝕜 E : Type*) [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] :
    IsDaugavet 𝕜 E =
      (∀ (f : StrongDual 𝕜 E) (y : E),
        ‖ContinuousLinearMap.id 𝕜 E + ContinuousLinearMap.smulRight f y‖ =
          ‖ContinuousLinearMap.id 𝕜 E‖ + ‖ContinuousLinearMap.smulRight f y‖) :=
  propext (isDaugavet_iff 𝕜 E)

/-- A normed space `E` over `𝕜` has the *Schur property* if every weakly convergent sequence in `E`
converges in the norm topology. -/
class HasSchurProperty (𝕜 E : Type*) [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] : Prop where
  /-- Every weakly convergent sequence in `E` converges in norm. -/
  tendsto_of_tendsto_toWeakSpace : ∀ ⦃x : ℕ → E⦄ ⦃a : E⦄,
    Tendsto (fun n ↦ toWeakSpace 𝕜 E (x n)) atTop (𝓝 (toWeakSpace 𝕜 E a)) →
      Tendsto x atTop (𝓝 a)

/-- Definitional formula for `PaperLib.NormedSpace.AsymptoticConvexity.HasSchurProperty`. -/
theorem hasSchurProperty_def (𝕜 E : Type*) [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] :
    HasSchurProperty 𝕜 E =
      (∀ ⦃x : ℕ → E⦄ ⦃a : E⦄,
        Tendsto (fun n ↦ toWeakSpace 𝕜 E (x n)) atTop (𝓝 (toWeakSpace 𝕜 E a)) →
          Tendsto x atTop (𝓝 a)) :=
  propext ⟨fun h ↦ h.tendsto_of_tendsto_toWeakSpace, fun h ↦ ⟨h⟩⟩

/-- Characterization of `PaperLib.NormedSpace.AsymptoticConvexity.HasSchurProperty`. -/
@[grind =]
theorem hasSchurProperty_iff (𝕜 E : Type*) [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] :
    HasSchurProperty 𝕜 E ↔
      ∀ ⦃x : ℕ → E⦄ ⦃a : E⦄,
        Tendsto (fun n ↦ toWeakSpace 𝕜 E (x n)) atTop (𝓝 (toWeakSpace 𝕜 E a)) →
          Tendsto x atTop (𝓝 a) :=
  ⟨fun h ↦ h.tendsto_of_tendsto_toWeakSpace, fun h ↦ ⟨h⟩⟩

/-- A normed space has the Schur property if and only if every weakly null sequence converges to `0`
in norm. -/
theorem hasSchurProperty_iff_tendsto_zero {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] :
    HasSchurProperty 𝕜 E ↔
      ∀ ⦃x : ℕ → E⦄,
        Tendsto (fun n ↦ toWeakSpace 𝕜 E (x n)) atTop (𝓝 0) →
          Tendsto x atTop (𝓝 0) := by
  rw [hasSchurProperty_iff]
  refine ⟨fun h x hx ↦ ?_, fun h x a hx ↦ ?_⟩
  · simpa using h (a := 0) (by simpa using hx)
  · have hsub : Tendsto (fun n ↦ toWeakSpace 𝕜 E (x n - a)) atTop (𝓝 0) := by
      simpa [map_sub] using hx.sub_const (toWeakSpace 𝕜 E a)
    simpa [tendsto_sub_nhds_zero_iff] using h hsub

end Defs

section Invariance

/-- Every bounded linear operator out of a space with the Schur property is Dunford--Pettis. -/
theorem ContinuousLinearMap.isDunfordPettis_of_hasSchurProperty {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [HasSchurProperty 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : E →L[𝕜] F) : T.IsDunfordPettis := by
  rw [ContinuousLinearMap.isDunfordPettis_def]
  intro x a hx
  exact (T.continuous.tendsto _).comp (HasSchurProperty.tendsto_of_tendsto_toWeakSpace hx)

/-- Linear isometric equivalences preserve the Daugavet property. -/
theorem LinearIsometryEquiv.isDaugavet_iff {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] (e : E ≃ₗᵢ[𝕜] F) :
    IsDaugavet 𝕜 E ↔ IsDaugavet 𝕜 F := by
  have hnorm : ‖ContinuousLinearMap.id 𝕜 E‖ = ‖ContinuousLinearMap.id 𝕜 F‖ :=
    PaperLib.Daugavet.LinearIsometryEquiv.norm_id_eq e
  by_cases hE : ‖ContinuousLinearMap.id 𝕜 E‖ = 1
  · have hF : ‖ContinuousLinearMap.id 𝕜 F‖ = 1 := hnorm ▸ hE
    rw [isDaugavet_iff_hasDaugavetProperty hE, isDaugavet_iff_hasDaugavetProperty hF]
    exact PaperLib.Daugavet.LinearIsometryEquiv.hasDaugavetProperty_iff e
  · have hF : ‖ContinuousLinearMap.id 𝕜 F‖ ≠ 1 := by rwa [← hnorm]
    exact ⟨fun _ ↦ ⟨fun h ↦ absurd h hF⟩, fun _ ↦ ⟨fun h ↦ absurd h hE⟩⟩

private lemma HasSchurProperty.of_continuousLinearEquiv {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] [HasSchurProperty 𝕜 E] (e : E ≃L[𝕜] F) :
    HasSchurProperty 𝕜 F := by
  refine ⟨fun x a hx ↦ ?_⟩
  have hx_weak : Tendsto (fun n ↦ toWeakSpace 𝕜 E (e.symm (x n))) atTop
      (𝓝 (toWeakSpace 𝕜 E (e.symm a))) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro f
    have hx' := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hx)
      (f.comp (e.symm : F →L[𝕜] E))
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] using hx'
  have hx_norm := HasSchurProperty.tendsto_of_tendsto_toWeakSpace hx_weak
  simpa only [Function.comp_def, ContinuousLinearEquiv.apply_symm_apply] using
    (e.continuous.tendsto (e.symm a)).comp hx_norm

/-- Continuous linear equivalences preserve the Schur property. -/
theorem ContinuousLinearEquiv.hasSchurProperty_congr {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] (e : E ≃L[𝕜] F) :
    HasSchurProperty 𝕜 E ↔ HasSchurProperty 𝕜 F :=
  ⟨fun _ ↦ HasSchurProperty.of_continuousLinearEquiv e,
   fun _ ↦ HasSchurProperty.of_continuousLinearEquiv e.symm⟩

end Invariance

/-! ### 2. Shvydkoy's diameter-2 theorem for the Daugavet property -/

section Shvydkoy

private lemma kssw_slice_lemma {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] [IsDaugavet ℝ E] {f : StrongDual ℝ E} (hf : ‖f‖ = 1)
    {α : ℝ} (hα : 0 < α) (hα2 : α ≤ 2) {y : E} (hy : ‖y‖ = 1) :
    ∃ (h : StrongDual ℝ E), ‖h‖ = 1 ∧ 0 < α / 8 ∧ α / 8 ≤ 2 ∧
      (∀ w ∈ Metric.closedBall (0 : E) 1, 1 - α / 8 < h w → 1 - α < f w) ∧
      (∃ w ∈ Metric.closedBall (0 : E) 1, 1 - α / 8 < h w) ∧
      (∀ w ∈ Metric.closedBall (0 : E) 1, 1 - α / 8 < h w → 2 - 2 * α < ‖w + y‖) := by
  have : PaperLib.Daugavet.HasDaugavetProperty ℝ E := IsDaugavet.hasDaugavetProperty
  obtain ⟨x, hx_norm, hfx_gt_re, hxy_gt⟩ :=
    PaperLib.Daugavet.HasDaugavetProperty.exists_norm_eq_one_re_gt_and_norm_add_gt
      (𝕜 := ℝ) (X := E) hy hf (by positivity : 0 < α / 16)
  have hx_ball : x ∈ Metric.closedBall (0 : E) 1 := mem_closedBall_zero_iff.2 hx_norm.le
  have hfx_gt : 1 - α / 16 < f x := by simpa using hfx_gt_re
  have hxy_add : 2 - α / 8 < ‖x + y‖ := by linarith
  have hxy_ne : x + y ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hxy_add
    linarith
  have hxy_ne' : ‖x + y‖ ≠ 0 := norm_ne_zero_iff.2 hxy_ne
  obtain ⟨g, hg_norm, hgx⟩ := exists_dual_vector ℝ (x + y) hxy_ne'
  have hg_val : g (x + y) = ‖x + y‖ := by simpa using hgx
  have hgx_gt : 1 - α / 8 < g x := by
    have hgy_le1 : g y ≤ 1 := by
      have h1 := (g.le_opNorm y).trans (mul_le_of_le_one_right (norm_nonneg g) hy.le)
      exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs, hg_norm] using h1)
    have hxy_add' := hxy_add
    rw [← hg_val, map_add] at hxy_add'
    linarith
  have hfg_pos : 2 - (3 / 16 : ℝ) * α < ‖f + g‖ := by
    have hle1 : (f + g) x ≤ ‖f + g‖ := by
      have h1 := ((f + g).le_opNorm x).trans
        (mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.1 hx_ball))
      exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using h1)
    have hgx_add_fx : 2 - (3 / 16 : ℝ) * α < (f + g) x := by
      change 2 - (3 / 16 : ℝ) * α < f x + g x
      linarith
    linarith
  have hfg_nz : ‖f + g‖ ≠ 0 := by linarith
  have hfg_le2 : ‖f + g‖ ≤ 2 := by
    calc ‖f + g‖ ≤ ‖f‖ + ‖g‖ := norm_add_le f g
      _ = 2 := by rw [hf, hg_norm]; norm_num
  let c : ℝ := ‖f + g‖
  have hc_pos : 0 < c := by linarith
  let h : StrongDual ℝ E := c⁻¹ • (f + g)
  have hh_norm : ‖h‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc_pos.le), inv_mul_cancel₀ hfg_nz]
  have hh_apply : ∀ w : E, h w = c⁻¹ * (f w + g w) := fun _ ↦ rfl
  have hmul_prod : 1 - α < (1 - α / 8) * (2 - (3 / 16 : ℝ) * α) - 1 := by
    nlinarith [sq_nonneg α]
  refine ⟨h, hh_norm, by positivity, by linarith, ?_, ?_, ?_⟩
  · intro w hw_ball hw_gt
    have hw_norm : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.1 hw_ball
    have hgw_le1 : g w ≤ 1 :=
      (le_abs_self _).trans (by
        simpa [Real.norm_eq_abs, hg_norm] using
          (g.le_opNorm w).trans (mul_le_of_le_one_right (norm_nonneg g) hw_norm))
    have hfgw_gt : (1 - α / 8) * c < f w + g w := by
      rw [hh_apply w, lt_inv_mul_iff₀' hc_pos] at hw_gt
      exact hw_gt
    have hprod : (1 - α / 8) * (2 - (3 / 16 : ℝ) * α) < (1 - α / 8) * c :=
      mul_lt_mul_of_pos_left hfg_pos (by linarith)
    linarith
  · refine ⟨x, hx_ball, ?_⟩
    rw [hh_apply x, lt_inv_mul_iff₀' hc_pos]
    have hfx_add_gx : 2 - (3 / 16 : ℝ) * α < f x + g x := by linarith
    have hlt_c : (1 - α / 8) * c ≤ (1 - α / 8) * 2 :=
      mul_le_mul_of_nonneg_left hfg_le2 (by linarith)
    linarith [show (1 - α / 8) * 2 = 2 - α / 4 by ring]
  · intro w hw_ball hw_gt
    have hw_norm : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.1 hw_ball
    have hfw_le1 : f w ≤ 1 :=
      (le_abs_self _).trans (by
        simpa [Real.norm_eq_abs, hf] using
          (f.le_opNorm w).trans (mul_le_of_le_one_right (norm_nonneg f) hw_norm))
    have hfgw_gt : (1 - α / 8) * c < f w + g w := by
      rw [hh_apply w, lt_inv_mul_iff₀' hc_pos] at hw_gt
      exact hw_gt
    have hprod : (1 - α / 8) * (2 - (3 / 16 : ℝ) * α) < (1 - α / 8) * c :=
      mul_lt_mul_of_pos_left hfg_pos (by linarith)
    have hgw_gt : 1 - α < g w := by linarith
    have hgy_gt : 1 - α < g y := by
      have hgx_le1 : g x ≤ 1 := by
        have h1 := (g.le_opNorm x).trans
          (mul_le_of_le_one_right (norm_nonneg g) (mem_closedBall_zero_iff.1 hx_ball))
        exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs, hg_norm] using h1)
      have hxy_add' := hxy_add
      rw [← hg_val, map_add] at hxy_add'
      linarith
    have hgwy_gt : 2 - 2 * α < g (w + y) := by
      rw [map_add]
      linarith
    have hnorm_ge : g (w + y) ≤ ‖w + y‖ :=
      (le_abs_self _).trans (by
        simpa [Real.norm_eq_abs, hg_norm] using
          (g.le_opNorm (w + y)).trans (mul_le_of_le_one_left (norm_nonneg _) hg_norm.le))
    linarith

private lemma bourgain_convex_comb_slices {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {U : Set (WeakSpace ℝ E)} (hU : IsOpen U)
    {x₀ : E} (hx₀U : x₀ ∈ toWeakSpace ℝ E ⁻¹' U) (hx₀B : x₀ ∈ Metric.closedBall (0 : E) 1) :
    ∃ (n : ℕ) (lam : Fin n → ℝ) (f : Fin n → StrongDual ℝ E) (alpha : Fin n → ℝ),
      0 < n ∧
      (∀ i, 0 < lam i) ∧ (∑ i, lam i = 1) ∧
      (∀ i, ‖f i‖ = 1) ∧ (∀ i, 0 < alpha i) ∧ (∀ i, alpha i ≤ 2) ∧
      (∀ i, ∃ z ∈ Metric.closedBall (0 : E) 1, 1 - alpha i < f i z) ∧
      (∀ w : Fin n → E,
        (∀ i, w i ∈ Metric.closedBall (0 : E) 1 ∧ 1 - alpha i < f i (w i)) →
        (∑ i, lam i • w i) ∈ toWeakSpace ℝ E ⁻¹' U) := by
  classical
  let p : SeminormFamily ℝ (WeakSpace ℝ E) (StrongDual ℝ E) :=
    (WeakSpace.pairing ℝ E).toSeminormFamily
  have hp : WithSeminorms p := LinearMap.IsWeak.withSeminorms (WeakSpace.pairing ℝ E)
  have hU_zero : (fun w : WeakSpace ℝ E ↦ w + toWeakSpace ℝ E x₀) ⁻¹' U ∈
      𝓝 (0 : WeakSpace ℝ E) :=
    (hU.preimage (continuous_id.add continuous_const)).mem_nhds (by simpa using hx₀U)
  obtain ⟨V₀, hV₀_mem, hV₀_sub⟩ := hp.hasBasis.mem_iff.mp hU_zero
  obtain ⟨F, r, hr_pos, hV₀_eq⟩ := p.basisSets_iff.mp hV₀_mem
  have hF_sub : ∀ z : E, (∀ g ∈ F, |g z - g x₀| < r) → z ∈ toWeakSpace ℝ E ⁻¹' U := by
    intro z hz
    have hmem : (toWeakSpace ℝ E z - toWeakSpace ℝ E x₀ : WeakSpace ℝ E) ∈ V₀ := by
      rw [hV₀_eq, Seminorm.ball_finset_sup_eq_iInter _ _ _ hr_pos]
      simp only [Set.mem_iInter, Seminorm.mem_ball_zero]
      intro g hg
      have hval : p g (toWeakSpace ℝ E z - toWeakSpace ℝ E x₀) = |g z - g x₀| := by
        change ‖g ((toWeakSpace ℝ E).symm (toWeakSpace ℝ E z - toWeakSpace ℝ E x₀))‖ = _
        rw [map_sub, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, map_sub,
          Real.norm_eq_abs]
      rw [hval]
      exact hz g hg
    simpa only [Set.mem_preimage, sub_add_cancel] using hV₀_sub hmem
  let K : Set (WeakDual ℝ (StrongDual ℝ E)) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ E)) 1
  have hK_compact : IsCompact K :=
    WeakDual.isCompact_closedBall (0 : StrongDual ℝ (StrongDual ℝ E)) 1
  have hK_conv : Convex ℝ K :=
    (convex_closedBall (0 : StrongDual ℝ (StrongDual ℝ E)) 1).linear_preimage
      WeakDual.toStrongDual.toLinearMap
  let J : WeakSpace ℝ E →L[ℝ] WeakDual ℝ (StrongDual ℝ E) := inclusionInDoubleDualWeak ℝ E
  let phi0 : WeakDual ℝ (StrongDual ℝ E) := J (toWeakSpace ℝ E x₀)
  have hphi0_mem : phi0 ∈ K := by
    rw [Set.mem_preimage]
    dsimp only [phi0, J]
    rw [inclusionInDoubleDualWeak_apply, LinearEquiv.symm_apply_apply,
      StrongDual.toStrongDual_toWeakDual,
      mem_closedBall_zero_iff (E := StrongDual ℝ (StrongDual ℝ E))]
    exact (double_dual_bound ℝ E x₀).trans (mem_closedBall_zero_iff.1 hx₀B)
  have hphi0_ext : phi0 ∈ closure (convexHull ℝ (K.extremePoints ℝ)) := by
    rw [closure_convexHull_extremePoints hK_compact hK_conv]
    exact hphi0_mem
  let W0 : Set (WeakDual ℝ (StrongDual ℝ E)) :=
    ⋂ g ∈ F, {psi : WeakDual ℝ (StrongDual ℝ E) | |psi g - g x₀| < r / 2}
  have hW0_open : IsOpen W0 := isOpen_biInter_finset fun g _ ↦
    isOpen_lt (continuous_abs.comp
      ((LinearMap.IsWeak.continuous_eval (WeakDual.pairing ℝ (StrongDual ℝ E)) g).sub
        continuous_const)) continuous_const
  have hphi0_W0 : phi0 ∈ W0 := Set.mem_iInter₂.2 fun g _ ↦ by
    have heval : phi0 g = g x₀ := by
      dsimp only [phi0, J]
      exact inclusionInDoubleDualWeak_apply_apply ℝ E (toWeakSpace ℝ E x₀) g
    simp [heval, hr_pos]
  obtain ⟨xi, hxi_W0, hxi_hull⟩ := mem_closure_iff.1 hphi0_ext W0 hW0_open hphi0_W0
  rw [convexHull_eq] at hxi_hull
  obtain ⟨ι, t, w, z, hw_nn, hw_sum, hz_ext, hxi_eq⟩ := hxi_hull
  let t' : Finset ι := {i ∈ t | w i ≠ 0}
  have hw'_pos : ∀ i ∈ t', 0 < w i := fun i hi ↦
    (hw_nn i (Finset.mem_filter.1 hi).1).lt_of_ne' (Finset.mem_filter.1 hi).2
  have hw'_sum : ∑ i ∈ t', w i = 1 := by
    rw [← hw_sum]
    exact Finset.sum_filter_ne_zero t
  have ht'_ne : t'.Nonempty := by
    by_contra hmt
    rw [Finset.not_nonempty_iff_eq_empty.1 hmt, Finset.sum_empty] at hw'_sum
    exact zero_ne_one hw'_sum
  have hxi_eq' : xi = t'.centerMass w z := by
    rw [← hxi_eq]
    exact (Finset.centerMass_filter_ne_zero (t := t) (w := w) (z := z)).symm
  let n : ℕ := t'.card
  have hn_pos : 0 < n := Finset.card_pos.2 ht'_ne
  let eFin : Fin n ≃ t' := (Finset.equivFin t').symm
  let lam : Fin n → ℝ := fun i ↦ w (eFin i).val
  let extPt : Fin n → WeakDual ℝ (StrongDual ℝ E) := fun i ↦ z (eFin i).val
  have hlam_pos : ∀ i, 0 < lam i := fun i ↦ hw'_pos _ (eFin i).property
  have hlam_sum : ∑ i, lam i = 1 := by
    calc ∑ i : Fin n, lam i = ∑ x : t', w x.val :=
          Fintype.sum_equiv eFin _ (fun x ↦ w x.val) (fun _ ↦ rfl)
      _ = ∑ i ∈ t', w i := Finset.sum_coe_sort t' w
      _ = 1 := hw'_sum
  have hxi_fin : xi = ∑ i : Fin n, lam i • extPt i := by
    rw [hxi_eq', Finset.centerMass, hw'_sum, inv_one, one_smul]
    calc ∑ i ∈ t', w i • z i = ∑ x : t', w x.val • z x.val := (Finset.sum_coe_sort t' _).symm
      _ = ∑ i : Fin n, lam i • extPt i :=
          (Fintype.sum_equiv eFin (fun i ↦ lam i • extPt i) (fun x ↦ w x.val • z x.val)
            fun _ ↦ rfl).symm
  have hext_mem : ∀ i, extPt i ∈ K.extremePoints ℝ := fun i ↦
    hz_ext _ (Finset.mem_filter.1 (eFin i).property).1
  let V : Fin n → Set (WeakDual ℝ (StrongDual ℝ E)) := fun i ↦
    ⋂ g ∈ F, {psi : WeakDual ℝ (StrongDual ℝ E) | |psi g - extPt i g| < r / 2}
  have hV_open : ∀ i, IsOpen (V i) := fun i ↦ isOpen_biInter_finset fun g _ ↦
    isOpen_lt (continuous_abs.comp
      ((LinearMap.IsWeak.continuous_eval (WeakDual.pairing ℝ (StrongDual ℝ E)) g).sub
        continuous_const)) continuous_const
  have hext_V : ∀ i, extPt i ∈ V i := fun i ↦
    Set.mem_iInter₂.2 fun g _ ↦ by simp [hr_pos]
  have hslice_all : ∀ i : Fin n, ∃ (f_i : StrongDual ℝ E) (alpha_i : ℝ),
      ‖f_i‖ = 1 ∧ 0 < alpha_i ∧ alpha_i ≤ 2 ∧
      (∃ u ∈ Metric.closedBall (0 : E) 1, 1 - alpha_i < f_i u) ∧
      (∀ psi ∈ K, 1 - alpha_i < psi f_i → psi ∈ V i) := by
    intro i
    by_cases hK_sub : K ⊆ V i
    · obtain ⟨y₀, hy₀⟩ := exists_ne (0 : E)
      have hy₀_pos : 0 < ‖y₀‖ := norm_pos_iff.2 hy₀
      let u₀ : E := ‖y₀‖⁻¹ • y₀
      have hu₀_norm : ‖u₀‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hy₀_pos.le), inv_mul_cancel₀ hy₀_pos.ne']
      obtain ⟨f_i, hf_i_norm, hfu₀⟩ := exists_dual_vector ℝ u₀ (by rw [hu₀_norm]; exact one_ne_zero)
      refine ⟨f_i, 2, hf_i_norm, by norm_num, le_rfl, ?_, fun psi hpsi _ ↦ hK_sub hpsi⟩
      refine ⟨u₀, mem_closedBall_zero_iff.2 hu₀_norm.le, ?_⟩
      have hfu₀' : f_i u₀ = 1 := by simpa [hu₀_norm] using hfu₀
      linarith
    · obtain ⟨l, a, hla_lt, hla_gt⟩ :=
        IsCompact.exists_strongDual_slice_subset hK_compact hK_conv (hext_mem i) (hV_open i)
          (hext_V i)
      obtain ⟨f₀, hf₀_eq⟩ := WeakDual.exists_forall_apply_eq_apply l
      have hf₀_nz : f₀ ≠ 0 := by
        intro hf0
        have hl0 : l = 0 := by
          ext psi
          rw [hf₀_eq psi, hf0, map_zero]
          rfl
        obtain ⟨psiBad, hpsiBad_K, hpsiBad_nV⟩ := Set.not_subset.1 hK_sub
        have hgt := hla_gt psiBad ⟨hpsiBad_K, hpsiBad_nV⟩
        simp [hl0] at hla_lt hgt
        linarith
      have hf₀_pos : 0 < ‖f₀‖ := norm_pos_iff.2 hf₀_nz
      let f_i : StrongDual ℝ E := -(‖f₀‖⁻¹ • f₀)
      have hf_i_norm : ‖f_i‖ = 1 := by
        rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hf₀_pos.le),
          inv_mul_cancel₀ hf₀_pos.ne']
      have hpsi_eq : ∀ psi : WeakDual ℝ (StrongDual ℝ E),
          psi f_i = -(‖f₀‖⁻¹ * l psi) := fun psi ↦ by
        simp [f_i, hf₀_eq psi, map_neg, map_smul, smul_eq_mul]
      let alpha_i : ℝ := 1 + a / ‖f₀‖
      have hext_gt_alpha : 1 - alpha_i < extPt i f_i := by
        dsimp only [alpha_i]
        rw [hpsi_eq (extPt i), sub_add_eq_sub_sub, sub_self, zero_sub, neg_lt_neg_iff,
          ← div_eq_inv_mul]
        exact div_lt_div_of_pos_right hla_lt hf₀_pos
      have hext_val_le : extPt i f_i ≤ 1 := by
        have hmem_K : extPt i ∈ K := extremePoints_subset (hext_mem i)
        rw [Set.mem_preimage, mem_closedBall_zero_iff (E := StrongDual ℝ (StrongDual ℝ E))]
          at hmem_K
        have h1 := ((WeakDual.toStrongDual (extPt i)).le_opNorm f_i).trans
          (mul_le_of_le_one_left (norm_nonneg f_i) hmem_K)
        rw [hf_i_norm, WeakDual.toStrongDual_apply] at h1
        exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using h1)
      have halpha_pos : 0 < alpha_i := by linarith
      have halpha_le2 : alpha_i ≤ 2 := by
        obtain ⟨psiBad, hpsiBad_K, hpsiBad_nV⟩ := Set.not_subset.1 hK_sub
        have hgt := hla_gt psiBad ⟨hpsiBad_K, hpsiBad_nV⟩
        rw [Set.mem_preimage, mem_closedBall_zero_iff (E := StrongDual ℝ (StrongDual ℝ E))]
          at hpsiBad_K
        have hle := ((WeakDual.toStrongDual psiBad).le_opNorm f₀).trans
          (mul_le_of_le_one_left (norm_nonneg f₀) hpsiBad_K)
        have hle' : l psiBad ≤ ‖f₀‖ := (le_abs_self _).trans (by
          simpa [Real.norm_eq_abs, WeakDual.toStrongDual_apply, hf₀_eq psiBad] using hle)
        have ha_le : a ≤ ‖f₀‖ := hgt.le.trans hle'
        dsimp only [alpha_i]
        linarith [(div_le_one hf₀_pos).2 ha_le]
      have hslice_in_V : ∀ psi ∈ K, 1 - alpha_i < psi f_i → psi ∈ V i := by
        intro psi hpsi_K hpsi_gt
        by_contra hpsi_nV
        have hgt := hla_gt psi ⟨hpsi_K, hpsi_nV⟩
        rw [hpsi_eq psi, ← div_eq_inv_mul] at hpsi_gt
        have h1 : -(a / ‖f₀‖) < -(l psi / ‖f₀‖) := by
          dsimp only [alpha_i] at hpsi_gt
          linarith
        have h2 : l psi / ‖f₀‖ < a / ‖f₀‖ := by linarith
        have h3 : l psi < a := (div_lt_div_iff_of_pos_right hf₀_pos).1 h2
        exact absurd h3 hgt.not_gt
      have hJ_ball_dense : extPt i ∈ closure (J '' (toWeakSpace ℝ E '' Metric.closedBall 0 1)) := by
        rw [closure_image_inclusionInDoubleDualWeak_closedBall_zero_one]
        exact extremePoints_subset (hext_mem i)
      let W_ext : Set (WeakDual ℝ (StrongDual ℝ E)) :=
        {psi : WeakDual ℝ (StrongDual ℝ E) | 1 - alpha_i < psi f_i}
      have hW_ext_open : IsOpen W_ext :=
        isOpen_lt continuous_const
          (LinearMap.IsWeak.continuous_eval (WeakDual.pairing ℝ (StrongDual ℝ E)) f_i)
      obtain ⟨_, hmem_W, _, ⟨u, hu_ball, rfl⟩, hu_eq⟩ :=
        mem_closure_iff.1 hJ_ball_dense W_ext hW_ext_open hext_gt_alpha
      refine ⟨f_i, alpha_i, hf_i_norm, halpha_pos, halpha_le2, ⟨u, hu_ball, ?_⟩, hslice_in_V⟩
      have hval : (J (toWeakSpace ℝ E u)) f_i = f_i u :=
        inclusionInDoubleDualWeak_apply_apply ℝ E (toWeakSpace ℝ E u) f_i
      rw [← hval, hu_eq]
      exact hmem_W
  choose f alpha hf_norm halpha_pos halpha_le2 hnonempty hslice_V using hslice_all
  refine ⟨n, lam, f, alpha, hn_pos, hlam_pos, hlam_sum, hf_norm, halpha_pos, halpha_le2,
    hnonempty, fun w hw ↦ ?_⟩
  refine hF_sub (∑ i, lam i • w i) fun g hg ↦ ?_
  have hw_V : ∀ i, J (toWeakSpace ℝ E (w i)) ∈ V i := fun i ↦ by
    refine hslice_V i _ ?_ ?_
    · rw [Set.mem_preimage]
      dsimp only [J]
      rw [inclusionInDoubleDualWeak_apply, LinearEquiv.symm_apply_apply,
        StrongDual.toStrongDual_toWeakDual,
        mem_closedBall_zero_iff (E := StrongDual ℝ (StrongDual ℝ E))]
      exact (double_dual_bound ℝ E (w i)).trans (mem_closedBall_zero_iff.1 (hw i).1)
    · have hval : (J (toWeakSpace ℝ E (w i))) (f i) = f i (w i) :=
        inclusionInDoubleDualWeak_apply_apply ℝ E (toWeakSpace ℝ E (w i)) (f i)
      rw [hval]
      exact (hw i).2
  have hterm1 : |∑ i, lam i * g (w i) - xi g| < r / 2 := by
    have heq_diff : (∑ i, lam i * g (w i)) - xi g =
        ∑ i, lam i * ((J (toWeakSpace ℝ E (w i))) g - extPt i g) := by
      have hxi_eval : xi g = ∑ i, lam i * extPt i g := by
        have hdual : WeakDual.toStrongDual xi =
            ∑ i : Fin n, lam i • WeakDual.toStrongDual (extPt i) := by
          rw [hxi_fin, map_sum]
          exact Finset.sum_congr rfl fun i _ ↦ map_smul WeakDual.toStrongDual (lam i) (extPt i)
        rw [← WeakDual.toStrongDual_apply, hdual, FunLike.coe_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change lam i * WeakDual.toStrongDual (extPt i) g = lam i * extPt i g
        rw [WeakDual.toStrongDual_apply]
      rw [hxi_eval, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hJ_eval : (J (toWeakSpace ℝ E (w i))) g = g (w i) :=
        inclusionInDoubleDualWeak_apply_apply ℝ E (toWeakSpace ℝ E (w i)) g
      rw [hJ_eval, mul_sub]
    rw [heq_diff]
    have hsum_le : |∑ i, lam i * ((J (toWeakSpace ℝ E (w i))) g - extPt i g)| ≤
        ∑ i, |lam i * ((J (toWeakSpace ℝ E (w i))) g - extPt i g)| :=
      Finset.abs_sum_le_sum_abs _ _
    have hlt_each : ∀ i : Fin n,
        |lam i * ((J (toWeakSpace ℝ E (w i))) g - extPt i g)| < lam i * (r / 2) := by
      intro i
      rw [abs_mul, abs_of_pos (hlam_pos i)]
      have hmem_i := Set.mem_iInter₂.1 (hw_V i) g hg
      exact mul_lt_mul_of_pos_left hmem_i (hlam_pos i)
    have hlt_sum : ∑ i : Fin n, |lam i * ((J (toWeakSpace ℝ E (w i))) g - extPt i g)| <
        ∑ i : Fin n, lam i * (r / 2) := by
      have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
        ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
      exact Finset.sum_lt_sum (fun i _ ↦ (hlt_each i).le) ⟨⟨0, hn_pos⟩, Finset.mem_univ _,
        hlt_each ⟨0, hn_pos⟩⟩
    have hrhs : ∑ i : Fin n, lam i * (r / 2) = r / 2 := by
      rw [← Finset.sum_mul, hlam_sum, one_mul]
    linarith
  have hterm2 : |xi g - g x₀| < r / 2 := Set.mem_iInter₂.1 hxi_W0 g hg
  have hmap : g (∑ i, lam i • w i) - g x₀ =
      ((∑ i, lam i * g (w i)) - xi g) + (xi g - g x₀) := by
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
    ring
  rw [hmap]
  exact (abs_add_le _ _).trans_lt (by linarith)

private lemma norm_weighted_add_gt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x w : E} {a b eta : ℝ} (hw : ‖w‖ ≤ 1) (hx : ‖x‖ ≤ 1) (hb : 0 < b)
    (hadd : 2 - eta < ‖x + w‖) :
    a + b - max a b * eta < ‖a • w + b • x‖ := by
  let M : ℝ := max a b
  have haM : 0 ≤ M - a := sub_nonneg.2 (le_max_left a b)
  have hbM : 0 ≤ M - b := sub_nonneg.2 (le_max_right a b)
  have hMpos : 0 < M := lt_of_lt_of_le hb (le_max_right a b)
  have hsplit : M • (x + w) = (a • w + b • x) + (M - a) • w + (M - b) • x := by
    rw [smul_add, sub_smul, sub_smul]
    abel
  have htri : ‖M • (x + w)‖ ≤ ‖a • w + b • x‖ + (M - a) * ‖w‖ + (M - b) * ‖x‖ := by
    rw [hsplit]
    calc ‖(a • w + b • x) + (M - a) • w + (M - b) • x‖
        ≤ ‖(a • w + b • x) + (M - a) • w‖ + ‖(M - b) • x‖ := norm_add_le _ _
      _ ≤ (‖a • w + b • x‖ + ‖(M - a) • w‖) + ‖(M - b) • x‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ = ‖a • w + b • x‖ + (M - a) * ‖w‖ + (M - b) * ‖x‖ := by
          rw [norm_smul, Real.norm_of_nonneg haM, norm_smul, Real.norm_of_nonneg hbM]
  have hnorm_M : ‖M • (x + w)‖ = M * ‖x + w‖ := by
    rw [norm_smul, Real.norm_of_nonneg hMpos.le]
  have hMlt : M * (2 - eta) < M * ‖x + w‖ := mul_lt_mul_of_pos_left hadd hMpos
  have hwM : (M - a) * ‖w‖ ≤ M - a := mul_le_of_le_one_right haM hw
  have hxM : (M - b) * ‖x‖ ≤ M - b := mul_le_of_le_one_right hbM hx
  linarith

/-- **Shvydkoy's diameter-2 theorem**: every nonempty relatively weakly open subset of the closed
unit ball of a nontrivial real normed space with the Daugavet property has norm diameter `2`. -/
theorem diam_weaklyOpen_closedBall_eq_two_of_isDaugavet {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] [IsDaugavet ℝ E] {U : Set (WeakSpace ℝ E)}
    (hU : IsOpen U) (hne : (toWeakSpace ℝ E ⁻¹' U ∩ Metric.closedBall (0 : E) 1).Nonempty) :
    Metric.diam (toWeakSpace ℝ E ⁻¹' U ∩ Metric.closedBall (0 : E) 1) = 2 := by
  classical
  have hbdd : Bornology.IsBounded (toWeakSpace ℝ E ⁻¹' U ∩ Metric.closedBall (0 : E) 1) :=
    Metric.isBounded_closedBall.subset Set.inter_subset_right
  refine le_antisymm ?_ ?_
  · exact (Metric.diam_le_of_subset_closedBall zero_le_one Set.inter_subset_right).trans_eq
      (by ring)
  · refine le_of_forall_pos_lt_add fun eps heps ↦ ?_
    obtain ⟨x₀, hx₀U, hx₀B⟩ := hne
    obtain ⟨n, lam, f, alpha, hn_pos, hlam_pos, hlam_sum, hf_norm, halpha_pos, halpha_le2,
      _, hcomb_U⟩ := bourgain_convex_comb_slices hU hx₀U hx₀B
    obtain ⟨y₀, hy₀_ne⟩ := exists_ne (0 : E)
    have hy₀_pos : 0 < ‖y₀‖ := norm_pos_iff.2 hy₀_ne
    let y : E := ‖y₀‖⁻¹ • y₀
    have hy_norm : ‖y‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hy₀_pos.le), inv_mul_cancel₀ hy₀_pos.ne']
    let eta : ℝ := min (eps / (6 * (n : ℝ) + 1)) (1 / 2)
    have heta_pos : 0 < eta := lt_min (by positivity) (by norm_num)
    have hlam_le1 : ∀ i : Fin n, lam i ≤ 1 := fun i ↦ by
      have h1 : lam i ≤ ∑ j : Fin n, lam j :=
        Finset.single_le_sum (fun j _ ↦ (hlam_pos j).le) (Finset.mem_univ i)
      linarith
    have hstep : ∀ k : ℕ, k ≤ n →
        ∃ (x yw : Fin n → E),
          (∀ i : Fin n, i.val < k →
            x i ∈ Metric.closedBall (0 : E) 1 ∧ 1 - alpha i < f i (x i) ∧
            yw i ∈ Metric.closedBall (0 : E) 1 ∧ 1 - alpha i < f i (yw i)) ∧
          2 * (∑ i : Fin n, if i.val < k then lam i else 0) - 5 * (k : ℝ) * eta ≤
            ‖∑ i : Fin n, if i.val < k then lam i • (x i - yw i) else 0‖ := by
      intro k hk
      induction k with
      | zero =>
        refine ⟨fun _ ↦ 0, fun _ ↦ 0, fun i hi ↦ absurd hi (Nat.not_lt_zero _), by simp⟩
      | succ k ih =>
        obtain ⟨xPrev, yPrev, hPrev_mem, hPrev_norm⟩ := ih (Nat.le_of_succ_le hk)
        let kFin : Fin n := ⟨k, hk⟩
        let z1 : E := ∑ i : Fin n, if i.val < k then lam i • (xPrev i - yPrev i) else 0
        have hz1_le2 : ‖z1‖ ≤ 2 := by
          calc ‖z1‖ ≤ ∑ i : Fin n, ‖if i.val < k then lam i • (xPrev i - yPrev i) else 0‖ :=
                norm_sum_le _ _
            _ ≤ ∑ i : Fin n, 2 * lam i := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                split_ifs with hik
                · have hx_le : ‖xPrev i‖ ≤ 1 := mem_closedBall_zero_iff.1 (hPrev_mem i hik).1
                  have hy_le : ‖yPrev i‖ ≤ 1 := mem_closedBall_zero_iff.1 (hPrev_mem i hik).2.2.1
                  rw [norm_smul, Real.norm_of_nonneg (hlam_pos i).le]
                  have htri : ‖xPrev i - yPrev i‖ ≤ 2 :=
                    (norm_sub_le _ _).trans (by linarith)
                  nlinarith [(hlam_pos i).le]
                · rw [norm_zero]
                  exact mul_nonneg (by norm_num) (hlam_pos i).le
            _ = 2 * ∑ i : Fin n, lam i := (Finset.mul_sum _ _ _).symm
            _ = 2 := by rw [hlam_sum, mul_one]
        let w1 : E := if hz : z1 = 0 then y else ‖z1‖⁻¹ • z1
        have hw1_norm : ‖w1‖ = 1 := by
          dsimp only [w1]
          split_ifs with hz
          · exact hy_norm
          · have hz_pos : 0 < ‖z1‖ := norm_pos_iff.2 hz
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hz_pos.le), inv_mul_cancel₀ hz_pos.ne']
        have hz1_eq : z1 = ‖z1‖ • w1 := by
          dsimp only [w1]
          split_ifs with hz
          · rw [hz, norm_zero, zero_smul]
          · have hz_ne : ‖z1‖ ≠ 0 := norm_ne_zero_iff.2 hz
            rw [smul_smul, mul_inv_cancel₀ hz_ne, one_smul]
        let d : ℝ := min (alpha kFin) (eta / 2)
        have hd_pos : 0 < d := lt_min (halpha_pos kFin) (half_pos heta_pos)
        have hd_le2 : d ≤ 2 := (min_le_left _ _).trans (halpha_le2 kFin)
        obtain ⟨_, _, _, _, hsub1, hne1, hadd1⟩ :=
          kssw_slice_lemma (hf_norm kFin) hd_pos hd_le2 hw1_norm
        obtain ⟨xk, hxk_ball, hxk_h1⟩ := hne1
        have hxk_alpha : 1 - alpha kFin < f kFin xk := by
          have h1' : 1 - d < f kFin xk := hsub1 xk hxk_ball hxk_h1
          linarith [min_le_left (alpha kFin) (eta / 2)]
        have hxk_add : 2 - eta < ‖xk + w1‖ := by
          have h2' : 2 - 2 * d < ‖xk + w1‖ := hadd1 xk hxk_ball hxk_h1
          linarith [min_le_right (alpha kFin) (eta / 2)]
        let z2 : E := z1 + lam kFin • xk
        have hz2_le3 : ‖z2‖ ≤ 3 := by
          have htri : ‖z2‖ ≤ ‖z1‖ + ‖lam kFin • xk‖ := norm_add_le _ _
          have hxk_norm : ‖lam kFin • xk‖ ≤ lam kFin := by
            rw [norm_smul, Real.norm_of_nonneg (hlam_pos kFin).le]
            exact mul_le_of_le_one_right (hlam_pos kFin).le (mem_closedBall_zero_iff.1 hxk_ball)
          linarith [hlam_le1 kFin]
        let w2 : E := if hz : z2 = 0 then y else -(‖z2‖⁻¹ • z2)
        have hw2_norm : ‖w2‖ = 1 := by
          dsimp only [w2]
          split_ifs with hz
          · exact hy_norm
          · have hz_pos : 0 < ‖z2‖ := norm_pos_iff.2 hz
            rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hz_pos.le),
              inv_mul_cancel₀ hz_pos.ne']
        have hz2_neg : -z2 = ‖z2‖ • w2 := by
          dsimp only [w2]
          split_ifs with hz
          · rw [hz, neg_zero, norm_zero, zero_smul]
          · have hz_ne : ‖z2‖ ≠ 0 := norm_ne_zero_iff.2 hz
            rw [smul_neg, smul_smul, mul_inv_cancel₀ hz_ne, one_smul]
        obtain ⟨_, _, _, _, hsub2, hne2, hadd2⟩ :=
          kssw_slice_lemma (hf_norm kFin) hd_pos hd_le2 hw2_norm
        obtain ⟨yk, hyk_ball, hyk_h2⟩ := hne2
        have hyk_alpha : 1 - alpha kFin < f kFin yk := by
          have h1' : 1 - d < f kFin yk := hsub2 yk hyk_ball hyk_h2
          linarith [min_le_left (alpha kFin) (eta / 2)]
        have hyk_add : 2 - eta < ‖yk + w2‖ := by
          have h2' : 2 - 2 * d < ‖yk + w2‖ := hadd2 yk hyk_ball hyk_h2
          linarith [min_le_right (alpha kFin) (eta / 2)]
        let xNext : Fin n → E := fun i ↦ if i = kFin then xk else xPrev i
        let yNext : Fin n → E := fun i ↦ if i = kFin then yk else yPrev i
        refine ⟨xNext, yNext, fun i hi ↦ ?_, ?_⟩
        · by_cases hik : i = kFin
          · subst hik
            refine ⟨?_, ?_, ?_, ?_⟩
            · simpa [xNext] using hxk_ball
            · simpa [xNext] using hxk_alpha
            · simpa [yNext] using hyk_ball
            · simpa [yNext] using hyk_alpha
          · have hik' : i.val < k := lt_of_le_of_ne (Nat.lt_succ_iff.1 hi) (Fin.val_ne_of_ne hik)
            have hxPrev : xNext i = xPrev i := ite_eq_right_iff.2 fun h ↦ absurd h hik
            have hyPrev : yNext i = yPrev i := ite_eq_right_iff.2 fun h ↦ absurd h hik
            rw [hxPrev, hyPrev]
            exact hPrev_mem i hik'
        · have hz2_norm : ‖z1‖ + lam kFin - 2 * eta < ‖z2‖ := by
            have heq : z2 = ‖z1‖ • w1 + lam kFin • xk := by
              dsimp only [z2]
              rw [← hz1_eq]
            have hgt := norm_weighted_add_gt (a := ‖z1‖) hw1_norm.le
              (mem_closedBall_zero_iff.1 hxk_ball) (hlam_pos kFin) hxk_add
            have hM_le2 : max ‖z1‖ (lam kFin) ≤ 2 :=
              max_le hz1_le2 ((hlam_le1 kFin).trans (by norm_num))
            have hM_eta : max ‖z1‖ (lam kFin) * eta ≤ 2 * eta :=
              mul_le_mul_of_nonneg_right hM_le2 heta_pos.le
            rw [← heq] at hgt
            linarith
          have hz3_norm : ‖z2‖ + lam kFin - 3 * eta < ‖z2 - lam kFin • yk‖ := by
            have heq : -(z2 - lam kFin • yk) = ‖z2‖ • w2 + lam kFin • yk := by
              rw [← hz2_neg]
              abel
            have hgt := norm_weighted_add_gt (a := ‖z2‖) hw2_norm.le
              (mem_closedBall_zero_iff.1 hyk_ball) (hlam_pos kFin) hyk_add
            have hM_le3 : max ‖z2‖ (lam kFin) ≤ 3 :=
              max_le hz2_le3 ((hlam_le1 kFin).trans (by norm_num))
            have hM_eta : max ‖z2‖ (lam kFin) * eta ≤ 3 * eta :=
              mul_le_mul_of_nonneg_right hM_le3 heta_pos.le
            rw [← heq, norm_neg] at hgt
            linarith
          have hsum_eq :
              (∑ i : Fin n, if i.val < k + 1 then lam i • (xNext i - yNext i) else 0) =
                z2 - lam kFin • yk := by
            have hsplit : ∀ i : Fin n,
                (if i.val < k + 1 then lam i • (xNext i - yNext i) else 0) =
                  (if i.val < k then lam i • (xPrev i - yPrev i) else 0) +
                    if i = kFin then lam kFin • (xk - yk) else 0 := fun i ↦ by
              by_cases hik : i = kFin
              · subst hik
                have hnotlt : ¬ (kFin : ℕ) < k := Nat.lt_irrefl k
                have hlt1 : (kFin : ℕ) < k + 1 := Nat.lt_succ_self k
                dsimp only [xNext, yNext]
                simp [hnotlt, hlt1]
              · have hik_val : i.val ≠ k := Fin.val_ne_of_ne hik
                by_cases hlt : i.val < k
                · have hlt' : i.val < k + 1 := Nat.lt_succ_of_lt hlt
                  dsimp only [xNext, yNext]
                  simp [hik, hlt, hlt']
                · have hlt' : ¬ i.val < k + 1 := by omega
                  simp [hik, hlt, hlt']
            simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
              ite_true]
            dsimp only [z2, z1]
            rw [smul_sub]
            abel
          have hlam_sum_eq :
              (∑ i : Fin n, if i.val < k + 1 then lam i else 0) =
                (∑ i : Fin n, if i.val < k then lam i else 0) + lam kFin := by
            have hsplit : ∀ i : Fin n,
                (if i.val < k + 1 then lam i else 0) =
                  (if i.val < k then lam i else 0) + if i = kFin then lam kFin else 0 :=
              fun i ↦ by
                by_cases hik : i = kFin
                · subst hik
                  simp [kFin]
                · have hik_val : i.val ≠ k := Fin.val_ne_of_ne hik
                  by_cases hlt : i.val < k
                  · have hlt' : i.val < k + 1 := Nat.lt_succ_of_lt hlt
                    simp [hik, hlt, hlt']
                  · have hlt' : ¬ i.val < k + 1 := by omega
                    simp [hik, hlt, hlt']
            simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
              ite_true]
          rw [hsum_eq, hlam_sum_eq]
          have hk_cast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by norm_cast
          rw [hk_cast]
          have hprev' : 2 * (∑ i : Fin n, if i.val < k then lam i else 0) - 5 * (k : ℝ) * eta ≤
              ‖z1‖ := hPrev_norm
          linarith
    obtain ⟨x, yw, hmem_n, hnorm_n⟩ := hstep n le_rfl
    have hx_mem : ∀ i, x i ∈ Metric.closedBall (0 : E) 1 ∧ 1 - alpha i < f i (x i) := fun i ↦
      ⟨(hmem_n i i.isLt).1, (hmem_n i i.isLt).2.1⟩
    have hy_mem : ∀ i, yw i ∈ Metric.closedBall (0 : E) 1 ∧ 1 - alpha i < f i (yw i) := fun i ↦
      ⟨(hmem_n i i.isLt).2.2.1, (hmem_n i i.isLt).2.2.2⟩
    let u : E := ∑ i, lam i • x i
    let v : E := ∑ i, lam i • yw i
    have huU : u ∈ toWeakSpace ℝ E ⁻¹' U := hcomb_U x hx_mem
    have hvU : v ∈ toWeakSpace ℝ E ⁻¹' U := hcomb_U yw hy_mem
    have huB : u ∈ Metric.closedBall (0 : E) 1 := by
      rw [mem_closedBall_zero_iff]
      calc ‖∑ i, lam i • x i‖ ≤ ∑ i, ‖lam i • x i‖ := norm_sum_le _ _
        _ = ∑ i, lam i * ‖x i‖ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [norm_smul, Real.norm_of_nonneg (hlam_pos i).le]
        _ ≤ ∑ i, lam i * 1 := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 (hx_mem i).1) (hlam_pos i).le
        _ = 1 := by simpa only [mul_one] using hlam_sum
    have hvB : v ∈ Metric.closedBall (0 : E) 1 := by
      rw [mem_closedBall_zero_iff]
      calc ‖∑ i, lam i • yw i‖ ≤ ∑ i, ‖lam i • yw i‖ := norm_sum_le _ _
        _ = ∑ i, lam i * ‖yw i‖ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [norm_smul, Real.norm_of_nonneg (hlam_pos i).le]
        _ ≤ ∑ i, lam i * 1 := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 (hy_mem i).1) (hlam_pos i).le
        _ = 1 := by simpa only [mul_one] using hlam_sum
    have huv_dist : dist u v ≤ Metric.diam (toWeakSpace ℝ E ⁻¹' U ∩ Metric.closedBall (0 : E) 1) :=
      Metric.dist_le_diam_of_mem hbdd ⟨huU, huB⟩ ⟨hvU, hvB⟩
    have huv_eq : u - v = ∑ i : Fin n, if i.val < n then lam i • (x i - yw i) else 0 := by
      dsimp only [u, v]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with h
      · rw [smul_sub]
      · exact absurd i.isLt h
    have hsum_lam_n : (∑ i : Fin n, if i.val < n then lam i else 0) = 1 := by
      have hite : ∀ i : Fin n, (if i.val < n then lam i else 0) = lam i := fun i ↦ by
        split_ifs with h
        · rfl
        · exact absurd i.isLt h
      simp_rw [hite]
      exact hlam_sum
    have hdist_lower : 2 - 5 * (n : ℝ) * eta ≤ dist u v := by
      rw [hsum_lam_n, ← huv_eq, ← dist_eq_norm] at hnorm_n
      linarith
    have heta_eps : 5 * (n : ℝ) * eta < eps := by
      have hle : eta ≤ eps / (6 * (n : ℝ) + 1) := min_le_left _ _
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hden_pos : 0 < 6 * (n : ℝ) + 1 := by linarith
      calc 5 * (n : ℝ) * eta ≤ 5 * (n : ℝ) * (eps / (6 * (n : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = (5 * (n : ℝ) / (6 * (n : ℝ) + 1)) * eps := by ring
        _ < 1 * eps := by
            refine mul_lt_mul_of_pos_right ?_ heps
            rw [div_lt_one hden_pos]
            linarith
        _ = eps := one_mul eps
    linarith

/-- Every nontrivial real normed space with the Daugavet property fails the Point of Continuity
Property (`PCP`). -/
theorem not_hasPointOfContinuityProperty_of_isDaugavet {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] [IsDaugavet ℝ E] :
    ¬ HasPointOfContinuityProperty E := by
  intro hPCP
  obtain ⟨w, hw⟩ := hPCP.exists_continuousAt (Metric.closedBall (0 : E) 1)
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩ Metric.isBounded_closedBall
    Metric.isClosed_closedBall
  obtain ⟨U, hU, hwU, hball⟩ := (continuousAt_weakToNormSubtype_iff w).1 hw (1 / 2) (by norm_num)
  let x : E := (weakToNormSubtype (Metric.closedBall (0 : E) 1) w : E)
  have hx_ball : x ∈ Metric.closedBall (0 : E) 1 :=
    (weakToNormSubtype (Metric.closedBall (0 : E) 1) w).property
  have hxU : x ∈ toWeakSpace ℝ E ⁻¹' U := by
    change toWeakSpace ℝ E ((toWeakSpace ℝ E).symm w.val) ∈ U
    rw [LinearEquiv.apply_symm_apply]
    exact hwU
  have hsub : toWeakSpace ℝ E ⁻¹' U ∩ Metric.closedBall (0 : E) 1 ⊆ Metric.closedBall x (1 / 2) :=
    fun y hy ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact (hball y hy).le
  have hdiam : Metric.diam (toWeakSpace ℝ E ⁻¹' U ∩ Metric.closedBall (0 : E) 1) ≤ 1 :=
    (Metric.diam_le_of_subset_closedBall (by norm_num) hsub).trans_eq (by ring)
  rw [diam_weaklyOpen_closedBall_eq_two_of_isDaugavet hU ⟨x, hxU, hx_ball⟩] at hdiam
  norm_num at hdiam

/-- Every nontrivial real Banach space with the Daugavet property fails asymptotic uniform
convexity (`AUC`). -/
theorem not_isAsymptoticallyUniformlyConvex_of_isDaugavet {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E] [IsDaugavet ℝ E] :
    ¬ IsAsymptoticallyUniformlyConvex ℝ E :=
  not_isAsymptoticallyUniformlyConvex_of_not_hasPointOfContinuityProperty
    not_hasPointOfContinuityProperty_of_isDaugavet

/-- No nontrivial real normed space with the Daugavet property is continuously linearly isomorphic
to an asymptotically uniformly convex real Banach space (in particular, it admits no equivalent
`AUC` norm). -/
theorem not_continuousLinearEquiv_of_isDaugavet_of_isAsymptoticallyUniformlyConvex
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] [IsDaugavet ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [IsAsymptoticallyUniformlyConvex ℝ F] :
    ¬ Nonempty (E ≃L[ℝ] F) :=
  not_continuousLinearEquiv_of_not_hasPointOfContinuityProperty_of_isAsymptoticallyUniformlyConvex
    not_hasPointOfContinuityProperty_of_isDaugavet

/-- Every nontrivial real normed space with the Daugavet property is infinite-dimensional. -/
theorem not_finiteDimensional_of_isDaugavet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] [IsDaugavet ℝ E] :
    ¬ FiniteDimensional ℝ E := by
  intro hfin
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : IsAsymptoticallyUniformlyConvex ℝ E := inferInstance
  exact not_isAsymptoticallyUniformlyConvex_of_isDaugavet ‹_›

end Shvydkoy

/-! ### 3. Concrete Schur, Daugavet, and AMUC witnesses -/

section Witnesses

/-- Every finite-dimensional real normed space has the Schur property. -/
instance (priority := 100) FiniteDimensional.toHasSchurProperty {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    HasSchurProperty ℝ E where
  tendsto_of_tendsto_toWeakSpace {x} {a} hx := by
    have hcont := (TauCeti.toWeakSpaceContinuousLinearEquiv ℝ E).symm.continuous.tendsto
      (toWeakSpace ℝ E a)
    simpa only [Function.comp_def, TauCeti.coe_toWeakSpaceContinuousLinearEquiv_symm,
      LinearEquiv.symm_apply_apply] using hcont.comp hx

/-- **Schur's theorem for $\ell^1$**: for every index type `ι` and real or complex scalar field
`𝕜`, `lp (fun _ : ι ↦ 𝕜) 1` has the Schur property. -/
instance lp.hasSchurProperty_one {𝕜 ι : Type*} [RCLike 𝕜] :
    HasSchurProperty 𝕜 (lp (fun _ : ι ↦ 𝕜) 1) where
  tendsto_of_tendsto_toWeakSpace _ _ hx := lp.tendsto_of_tendsto_toWeakSpace_one hx

private noncomputable def c0Single (n : ℕ) : C₀(ℕ, ℝ) where
  toContinuousMap := ⟨fun k ↦ if k = n then 1 else 0, continuous_of_discreteTopology⟩
  zero_at_infty' := by
    refine tendsto_nhds_of_eventually_eq ?_
    rw [Filter.cocompact_eq_cofinite, Filter.eventually_cofinite]
    refine (Set.finite_singleton n).subset fun k hk ↦ ?_
    rw [Set.mem_ofPred_eq] at hk
    by_contra hkn
    exact hk (ite_eq_right_iff.2 fun h ↦ absurd h hkn)

@[simp]
private lemma c0Single_apply (n k : ℕ) : c0Single n k = if k = n then 1 else 0 :=
  rfl

private lemma c0Single_norm (n : ℕ) : ‖c0Single n‖ = 1 := by
  refine le_antisymm ?_ ?_
  · rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
      BoundedContinuousFunction.norm_le zero_le_one]
    intro k
    have hk : (c0Single n).toBCF k = if k = n then 1 else 0 := rfl
    rw [hk, Real.norm_eq_abs]
    split_ifs <;> norm_num
  · have hle := BoundedContinuousFunction.norm_coe_le_norm (c0Single n).toBCF n
    simpa [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] using hle

private lemma sum_c0Single_apply (s : ℕ → ℝ) (k : ℕ) :
    ∀ M : ℕ, (∑ n ∈ Finset.range M, s n • c0Single n) k = if k < M then s k else 0
  | 0 => by simp
  | M + 1 => by
      rw [Finset.sum_range_succ]
      change (∑ n ∈ Finset.range M, s n • c0Single n) k + s M * c0Single M k = _
      rw [sum_c0Single_apply s k M, c0Single_apply]
      by_cases hkM : k < M
      · have hne : k ≠ M := Nat.ne_of_lt hkM
        have hkM1 : k < M + 1 := Nat.lt_succ_of_lt hkM
        simp [hkM, hne, hkM1]
      · by_cases heq : k = M
        · subst heq
          simp
        · have hkM1 : ¬ k < M + 1 := by omega
          simp [hkM, heq, hkM1]

private lemma norm_sum_c0Single_le (N : ℕ) (s : ℕ → ℝ) (hs : ∀ n, |s n| ≤ 1) :
    ‖∑ n ∈ Finset.range N, s n • c0Single n‖ ≤ 1 := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
    BoundedContinuousFunction.norm_le zero_le_one]
  intro k
  have hval : (∑ n ∈ Finset.range N, s n • c0Single n).toBCF k =
      if k < N then s k else 0 := sum_c0Single_apply s k N
  rw [hval]
  split_ifs
  · rw [Real.norm_eq_abs]
    exact hs k
  · simp

private lemma tendsto_strongDual_c0Single (f : StrongDual ℝ C₀(ℕ, ℝ)) :
    Tendsto (fun n ↦ f (c0Single n)) atTop (𝓝 0) := by
  have hbdd : BddAbove (Set.range fun N : ℕ ↦ ∑ n ∈ Finset.range N, |f (c0Single n)|) := by
    refine ⟨‖f‖, ?_⟩
    rintro _ ⟨N, rfl⟩
    let s : ℕ → ℝ := fun n ↦ if 0 ≤ f (c0Single n) then 1 else -1
    have hs : ∀ n, |s n| ≤ 1 := fun n ↦ by
      dsimp only [s]
      split_ifs <;> norm_num
    have hsum : ∑ n ∈ Finset.range N, |f (c0Single n)| =
        f (∑ n ∈ Finset.range N, s n • c0Single n) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [map_smul, smul_eq_mul]
      dsimp only [s]
      split_ifs with hfn
      · rw [one_mul, abs_of_nonneg hfn]
      · push Not at hfn
        rw [neg_one_mul, abs_of_neg hfn]
    dsimp only
    rw [hsum]
    exact (le_abs_self _).trans ((f.le_opNorm _).trans
      (mul_le_of_le_one_right (norm_nonneg f) (norm_sum_c0Single_le N s hs)))
  exact (tendsto_zero_iff_abs_tendsto_zero (fun n ↦ f (c0Single n))).2
    ((summable_of_sum_range_le (fun _ ↦ abs_nonneg _)
      (fun N ↦ le_csSup hbdd ⟨N, rfl⟩)).tendsto_atTop_zero)

/-- Negative infinite-dimensional witness: `C₀(ℕ, ℝ)` fails the Schur property. -/
theorem not_hasSchurProperty_c0 :
    ¬ HasSchurProperty ℝ C₀(ℕ, ℝ) := by
  intro hSchur
  have hweak : Tendsto (fun n ↦ toWeakSpace ℝ C₀(ℕ, ℝ) (c0Single n)) atTop
      (𝓝 (toWeakSpace ℝ C₀(ℕ, ℝ) 0)) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro f
    simpa only [map_zero] using tendsto_strongDual_c0Single f
  have hnorm : Tendsto c0Single atTop (𝓝 0) :=
    hSchur.tendsto_of_tendsto_toWeakSpace hweak
  obtain ⟨N, hN⟩ :=
    (hnorm.norm.eventually (Metric.ball_mem_nhds (‖(0 : C₀(ℕ, ℝ))‖) one_half_pos)).exists
  rw [norm_zero, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), c0Single_norm] at hN
  linarith

/-- Negative infinite-dimensional witness: `C₀(ℕ, ℝ)` fails asymptotic midpoint uniform
convexity (`AMUC`). -/
theorem not_isAsymptoticallyMidpointUniformlyConvex_c0 :
    ¬ IsAsymptoticallyMidpointUniformlyConvex ℝ C₀(ℕ, ℝ) := by
  intro hAMUC
  have hASUC : IsAsymptoticallySprawlingUniformlyConvex C₀(ℕ, ℝ) :=
    (isAsymptoticallySprawlingUniformlyConvex_iff_isAsymptoticallyMidpointUniformlyConvex
      C₀(ℕ, ℝ)).2 hAMUC
  let x : C₀(ℕ, ℝ) := c0Single 0
  let y : ℕ → C₀(ℕ, ℝ) := fun n ↦ c0Single 0 + c0Single (n + 1)
  let z : ℕ → C₀(ℕ, ℝ) := fun n ↦ c0Single 0 - c0Single (n + 1)
  have hball_pm : ∀ (s : ℝ), |s| ≤ 1 → ∀ n : ℕ,
      c0Single 0 + s • c0Single (n + 1) ∈ Metric.closedBall (0 : C₀(ℕ, ℝ)) 1 := by
    intro s hs n
    rw [mem_closedBall_zero_iff, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
      BoundedContinuousFunction.norm_le zero_le_one]
    intro k
    have hk : (c0Single 0 + s • c0Single (n + 1)).toBCF k =
        c0Single 0 k + s * c0Single (n + 1) k := rfl
    rw [hk, Real.norm_eq_abs, c0Single_apply, c0Single_apply]
    by_cases hk0 : k = 0
    · subst hk0
      simp
    · by_cases hkn : k = n + 1
      · subst hkn
        simpa [hk0] using hs
      · simp [hk0, hkn]
  have hx_ball : x ∈ Metric.closedBall (0 : C₀(ℕ, ℝ)) 1 :=
    mem_closedBall_zero_iff.2 (c0Single_norm 0).le
  have hy_ball : ∀ n, y n ∈ Metric.closedBall (0 : C₀(ℕ, ℝ)) 1 := fun n ↦ by
    simpa [y] using hball_pm 1 (by norm_num) n
  have hz_ball : ∀ n, z n ∈ Metric.closedBall (0 : C₀(ℕ, ℝ)) 1 := fun n ↦ by
    simpa [z, sub_eq_add_neg, neg_one_smul] using hball_pm (-1) (by norm_num) n
  have hmid : ∀ n, x = (1 / 2 : ℝ) • (y n + z n) := fun n ↦ by
    dsimp only [x, y, z]
    have hadd : (c0Single 0 + c0Single (n + 1)) + (c0Single 0 - c0Single (n + 1)) =
        (2 : ℝ) • c0Single 0 := by
      rw [two_smul]
      abel
    rw [hadd, smul_smul]
    norm_num
  have hsep : ∀ ⦃m n : ℕ⦄, m ≠ n → (1 : ℝ) ≤ ‖y m - y n‖ := fun m n hmn ↦ by
    have heq : y m - y n = c0Single (m + 1) - c0Single (n + 1) := by
      dsimp only [y]
      abel
    rw [heq, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    have hle := BoundedContinuousFunction.norm_coe_le_norm
      (c0Single (m + 1) - c0Single (n + 1)).toBCF (m + 1)
    have hval : (c0Single (m + 1) - c0Single (n + 1)).toBCF (m + 1) = 1 := by
      change c0Single (m + 1) (m + 1) - c0Single (n + 1) (m + 1) = 1
      have hne : m + 1 ≠ n + 1 := Nat.succ_ne_succ_iff.2 hmn
      rw [c0Single_apply, c0Single_apply, ite_eq_left_iff.2 (fun h ↦ absurd rfl h),
        ite_eq_right_iff.2 (fun h ↦ absurd h hne), sub_zero]
    rwa [hval, Real.norm_eq_abs, abs_one] at hle
  have hroot : IsSpiderRoot C₀(ℕ, ℝ) 1 x := ⟨hx_ball, y, z, hy_ball, hz_ball, hmid, hsep⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := hASUC.sprawling_pos one_pos
  have hle := hδ hroot
  have hx_norm : ‖x‖ = 1 := c0Single_norm 0
  linarith

section L1DaugavetWitness

open _root_.MeasureTheory

/-- Concrete infinite-dimensional Daugavet witness: $L^1([0, 1]; \mathbb{R})$ has the Daugavet
property. -/
instance Lp.isDaugavet_one_unitInterval :
    IsDaugavet ℝ
      (_root_.MeasureTheory.Lp ℝ 1 (volume.restrict (Set.Icc (0 : ℝ) 1))) := by
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top⟩
  have : NullSingletonClass μ := ⟨fun x ↦
    le_bot_iff.mp ((Measure.restrict_apply_le (Icc (0 : ℝ) 1) {x}).trans (by simp))⟩
  have : NeZero μ := ⟨fun h ↦ by
    have h1 : μ (Icc (0 : ℝ) 1) = 1 := by
      simp [μ, Measure.restrict_apply' measurableSet_Icc]
    rw [h] at h1
    exact zero_ne_one h1⟩
  have : PaperLib.Daugavet.HasDaugavetProperty ℝ (Lp ℝ 1 μ) :=
    PaperLib.MeasureTheory.Lp.instHasDaugavetPropertyOne μ
  exact instIsDaugavetOfHasDaugavetProperty

end L1DaugavetWitness

end Witnesses

end PaperLib.NormedSpace.AsymptoticConvexity
