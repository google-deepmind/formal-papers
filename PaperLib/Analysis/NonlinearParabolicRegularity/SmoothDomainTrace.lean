module

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainGreen
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Frontier

import Mathlib.MeasureTheory.Function.Holder
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# `H¹` Boundary Trace, `H¹` Green's Identity, `ε`-Trace Bound, and `H¹` Integration by Parts

This module builds the `W^{1,2}(Ω) → L²(frontier Ω, surfaceMeasure Ω)` boundary trace operator
on smooth bounded domains `Ω ⊆ ℝⁿ` (`n ≥ 2`) and proves the `H¹` versions of Green's first
identity, the `ε`-trace inequality, and product integration by parts.

## Main declarations

* `TauCeti.PDE.denseRange_restrictL_ofTestFunctionₗ_smoothDomain`: whole-space test functions are
  dense in `W^{1,2}(Ω)`.
* `TauCeti.PDE.smoothDomainTrace`: continuous linear trace operator
  `W^{1,2}(Ω) →L[ℝ] L²(frontier Ω, surfaceMeasure Ω)`.
* `TauCeti.PDE.smoothDomainTrace_ae_eq_of_continuousOn`: trace agrees with restriction for
  functions continuous on `closure Ω`.
* `TauCeti.PDE.mem_w1p0Submodule_iff_smoothDomainTrace_eq_zero`: `W^{1,2}_0(Ω)` is the kernel of
  the boundary trace.
* `TauCeti.PDE.greenFirstIdentity_w1p`, `TauCeti.PDE.greenFirstIdentity_w1p_zeroNeumann`:
  Green's first identity against `W^{1,2}(Ω)` test functions.
* `TauCeti.PDE.trace_sq_le_eps_grad_add`: the `ε`-trace inequality
  `∫_{∂Ω} (Tr u)² dσ ≤ ε ∫_Ω ‖∇u‖² + C ∫_Ω u²`.
* `TauCeti.PDE.ibp_w1p_mul_contDiff`: `H¹` product integration by parts against `C¹` vector fields.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped BigOperators ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

namespace TauCeti.PDE

section SobolevTrace

variable {n : ℕ}

/-- The open subset of `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))` obtained by splitting
coordinates of `Ω : Opens (EuclideanSpace ℝ (Fin n))` via `euclidSplitEquiv hn`. -/
private def splitOpen (hn : 2 ≤ n) (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) :=
  ⟨euclidSplitEquiv hn '' (Ω : Set (EuclideanSpace ℝ (Fin n))),
    (euclidSplitEquiv hn).toHomeomorph.isOpenMap _ Ω.isOpen⟩

private theorem coe_eq_preimage_splitOpen (hn : 2 ≤ n) (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    (Ω : Set (EuclideanSpace ℝ (Fin n))) =
      (euclidSplitEquiv hn).toAffineIsometryEquiv ⁻¹' (splitOpen hn Ω : Set _) := by
  ext x
  change x ∈ (Ω : Set _) ↔ euclidSplitEquiv hn x ∈ euclidSplitEquiv hn '' (Ω : Set _)
  exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, heq⟩ ↦ (euclidSplitEquiv hn).injective heq ▸ hy⟩

private theorem splitOpen_coe_eq_preimage (hn : 2 ≤ n) (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    (splitOpen hn Ω : Set _) =
      (euclidSplitEquiv hn).toAffineIsometryEquiv.symm ⁻¹'
        (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
  ext z
  change z ∈ euclidSplitEquiv hn '' (Ω : Set _) ↔ (euclidSplitEquiv hn).symm z ∈ (Ω : Set _)
  constructor
  · rintro ⟨x, hx, rfl⟩; simpa using hx
  · intro hz; exact ⟨(euclidSplitEquiv hn).symm z, hz, by simp⟩

private theorem measurePreserving_surfaceMeasure_split (hn : 2 ≤ n)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    MeasurePreserving (euclidSplitEquiv hn)
      (surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin n))))
      ((μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin (n - 1)))] :
          Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))).restrict
        (frontier (splitOpen hn Ω : Set _))) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n - 1))) = n - 1 :=
    finrank_euclideanSpace_fin
  rw [hfin, surfaceMeasure_def]
  have hfr : frontier (splitOpen hn Ω : Set _) =
      euclidSplitEquiv hn '' frontier (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    ((euclidSplitEquiv hn).toHomeomorph.image_frontier _).symm
  have hpre : (euclidSplitEquiv hn).toIsometryEquiv ⁻¹' frontier (splitOpen hn Ω : Set _) =
      frontier (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
    change euclidSplitEquiv hn ⁻¹' frontier (splitOpen hn Ω : Set _) = _
    rw [hfr, preimage_image_eq _ (euclidSplitEquiv hn).injective]
  have hmp := (euclidSplitEquiv hn).toIsometryEquiv.measurePreserving_euclideanHausdorffMeasure
    (n - 1)
  have hmp' := hmp.restrict_preimage_emb
    (euclidSplitEquiv hn).toHomeomorph.measurableEmbedding (frontier (splitOpen hn Ω : Set _))
  rw [hpre] at hmp'
  exact hmp'

private theorem gradient_restrictL_ofTestFunctionₗ_ae {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) :
    W1p.gradient (W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)) =ᵐ[
      volume.restrict (Ω : Set _)] gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) := by
  refine (W1p.gradient_restrictL_ae (le_top : Ω ≤ ⊤) _).trans ?_
  rw [W1p.gradient_ofTestFunctionₗ]
  exact (gradientTestFunctionLp_apply_ae (mu := volume) 2 φ).filter_mono
    (ae_mono (Measure.restrict_mono (SetLike.coe_subset_coe.2 (le_top : Ω ≤ ⊤)) le_rfl))

/-- Whole-space test function restrictions are dense in `W^{1,2}(Ω)` on any smooth bounded domain
`Ω ⊆ ℝⁿ` (`n ≥ 2`). -/
theorem denseRange_restrictL_ofTestFunctionₗ_smoothDomain (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    DenseRange (fun φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ) ↦
      W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)) := by
  let e := (euclidSplitEquiv hn).toAffineIsometryEquiv
  let Ω' := splitOpen hn Ω
  have hLip : (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))).IsLipschitzDomainWith 1 :=
    isLipschitzDomainWith_euclidSplit hn hΩ
  have hBdd : Bornology.IsBounded
      (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))) :=
    (euclidSplitEquiv hn).lipschitzWith.isBounded_image hΩ.isBounded
  have hdense' := W1p.denseRange_restrictL_ofTestFunctionₗ_top (Ω := Ω') (p := 2)
    (by simp) hLip hBdd
  let L : W1p volume Ω' 2 →L[ℝ] W1p volume Ω 2 :=
    W1p.compAffineIsometryEquivL e (coe_eq_preimage_splitOpen hn Ω)
  let Linv : W1p volume Ω 2 →L[ℝ] W1p volume Ω' 2 :=
    W1p.compAffineIsometryEquivL e.symm (splitOpen_coe_eq_preimage hn Ω)
  have hmp : MeasurePreserving e (volume.restrict (Ω : Set _)) (volume.restrict (Ω' : Set _)) := by
    rw [coe_eq_preimage_splitOpen hn Ω]
    exact e.measurePreserving.restrict_preimage_emb e.toHomeomorph.measurableEmbedding (Ω' : Set _)
  have hLLinv : ∀ u : W1p volume Ω 2, L (Linv u) = u := fun u ↦ by
    refine W1p.ext_value (Lp.ext ?_)
    filter_upwards [W1p.value_compAffineIsometryEquivL_ae e (coe_eq_preimage_splitOpen hn Ω)
        (Linv u),
      hmp.quasiMeasurePreserving.ae (W1p.value_compAffineIsometryEquivL_ae e.symm
        (splitOpen_coe_eq_preimage hn Ω) u)] with x h1 h2
    rw [h1, h2, e.symm_apply_apply]
  rw [Metric.denseRange_iff]
  intro u ε hε
  rw [Metric.denseRange_iff] at hdense'
  obtain ⟨ψ, hψ⟩ := hdense' (Linv u) ε hε
  let φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ) :=
    TestFunction.mk (fun x ↦ ψ (e x))
      (ψ.contDiff.comp (euclidSplitEquiv hn).toContinuousLinearEquiv.contDiff)
      (ψ.hasCompactSupport.comp_homeomorph e.toHomeomorph) (subset_univ _)
  refine ⟨φ, ?_⟩
  have hLψ : L (W1p.restrictL (le_top : Ω' ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 ψ)) =
      W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ) := by
    let wψ : W1p volume Ω' 2 := W1p.restrictL (le_top : Ω' ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 ψ)
    refine W1p.ext_value (Lp.ext ?_)
    filter_upwards [W1p.value_compAffineIsometryEquivL_ae e (coe_eq_preimage_splitOpen hn Ω) wψ,
      hmp.quasiMeasurePreserving.ae
        (W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2) le_top ψ),
      W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2) le_top φ] with x h1 h2 h3
    rw [h1, h2, h3]
    rfl
  rw [← hLLinv u, ← hLψ, dist_eq_norm, ← map_sub]
  exact (W1p.norm_compAffineIsometryEquivL_le e _ _).trans_lt (by rwa [← dist_eq_norm])

/-- **Boundary Trace Operator on a Smooth Bounded Domain**: bounded linear map
`W^{1,2}(Ω) →L[ℝ] L²(frontier Ω, surfaceMeasure Ω)` sending every function continuous on
`closure Ω` to its boundary restriction. -/
def smoothDomainTrace (hn : 2 ≤ n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    W1p volume Ω 2 →L[ℝ] Lp ℝ 2 (surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  (Lp.compMeasurePreservingₗᵢ ℝ (euclidSplitEquiv hn)
    (measurePreserving_surfaceMeasure_split hn Ω)).toContinuousLinearMap.comp <|
    (W1p.frontierTrace (Ω := splitOpen hn Ω) (p := 2) (by simp)
      (isLipschitzDomainWith_euclidSplit hn hΩ)
      ((euclidSplitEquiv hn).lipschitzWith.isBounded_image hΩ.isBounded)).comp
      (W1p.compAffineIsometryEquivL (euclidSplitEquiv hn).toAffineIsometryEquiv.symm
        (splitOpen_coe_eq_preimage hn Ω))

/-- The trace of a `W^{1,2}(Ω)` function agreeing a.e. on `Ω` with a function `f` continuous on
`closure Ω` equals `f` a.e. for `surfaceMeasure Ω`. -/
theorem smoothDomainTrace_ae_eq_of_continuousOn (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {u : W1p volume Ω 2} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hu : W1p.value u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] f) :
    smoothDomainTrace hn hΩ u =ᵐ[surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin n)))] f := by
  let e := euclidSplitEquiv hn
  let Ω' := splitOpen hn Ω
  have he_symm : ∀ x, e.toAffineIsometryEquiv.symm (e x) = x := fun x ↦
    e.toAffineIsometryEquiv.symm_apply_apply x
  have hmp_s := measurePreserving_surfaceMeasure_split hn Ω
  have hmp_v : MeasurePreserving e.toAffineIsometryEquiv.symm (volume.restrict (Ω' : Set _))
      (volume.restrict (Ω : Set _)) := by
    rw [show (Ω' : Set _) = e.toAffineIsometryEquiv.symm ⁻¹' (Ω : Set _) from
      splitOpen_coe_eq_preimage hn Ω]
    exact e.toAffineIsometryEquiv.symm.measurePreserving.restrict_preimage_emb
      e.toAffineIsometryEquiv.symm.toHomeomorph.measurableEmbedding (Ω : Set _)
  have hf' : ContinuousOn (fun z ↦ f (e.toAffineIsometryEquiv.symm z)) (closure (Ω' : Set _)) := by
    have hcl : closure (Ω' : Set _) = e '' closure (Ω : Set _) :=
      (e.toHomeomorph.image_closure _).symm
    refine hf.comp e.toAffineIsometryEquiv.symm.continuous.continuousOn ?_
    rw [hcl]
    rintro _ ⟨x, hx, rfl⟩
    rw [he_symm]
    exact hx
  have hu' : W1p.value (W1p.compAffineIsometryEquivL e.toAffineIsometryEquiv.symm
      (splitOpen_coe_eq_preimage hn Ω) u) =ᵐ[volume.restrict (Ω' : Set _)]
        fun z ↦ f (e.toAffineIsometryEquiv.symm z) :=
    (W1p.value_compAffineIsometryEquivL_ae _ _ u).trans (hmp_v.quasiMeasurePreserving.ae hu)
  let tr' := W1p.frontierTrace (Ω := Ω') (p := 2) (by simp)
    (isLipschitzDomainWith_euclidSplit hn hΩ)
    (e.lipschitzWith.isBounded_image hΩ.isBounded)
    (W1p.compAffineIsometryEquivL e.toAffineIsometryEquiv.symm (splitOpen_coe_eq_preimage hn Ω) u)
  have htr' : (tr' : _ → ℝ) =ᵐ[_] fun z ↦ f (e.toAffineIsometryEquiv.symm z) :=
    W1p.frontierTrace_ae_eq_of_continuousOn (p := 2) (by simp)
      (isLipschitzDomainWith_euclidSplit hn hΩ)
      (e.lipschitzWith.isBounded_image hΩ.isBounded) hf' hu'
  filter_upwards [Lp.coeFn_compMeasurePreserving tr' hmp_s,
    hmp_s.quasiMeasurePreserving.ae htr'] with x h1 h2
  simp only [smoothDomainTrace, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, Lp.compMeasurePreservingₗᵢ_apply]
  exact (h1.trans h2).trans (by rw [he_symm])

/-- A function `u ∈ W^{1,2}(Ω)` lies in `W^{1,2}_0(Ω)` if and only if its boundary trace vanishes.
-/
theorem mem_w1p0Submodule_iff_smoothDomainTrace_eq_zero (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p volume Ω 2) :
    u ∈ w1p0Submodule volume Ω 2 ↔ smoothDomainTrace hn hΩ u = 0 := by
  have hmp_s := measurePreserving_surfaceMeasure_split hn Ω
  have hinj : Function.Injective
      (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ (euclidSplitEquiv hn) hmp_s) :=
    (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ (euclidSplitEquiv hn) hmp_s).injective
  have hiff := W1p.mem_w1p0Submodule_iff_frontierTrace_compAffineIsometryEquivL_eq_zero
    (Ω := splitOpen hn Ω) (p := 2) (by simp)
    (isLipschitzDomainWith_euclidSplit hn hΩ)
    ((euclidSplitEquiv hn).lipschitzWith.isBounded_image hΩ.isBounded)
    (euclidSplitEquiv hn).toAffineIsometryEquiv (splitOpen_coe_eq_preimage hn Ω) u
  rw [hiff]
  constructor
  · intro h0
    simp only [smoothDomainTrace, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap]
    change Lp.compMeasurePreservingₗᵢ ℝ (euclidSplitEquiv hn) hmp_s _ = 0
    rw [h0, map_zero]
  · intro h0
    apply hinj
    rw [map_zero]
    exact h0

/-- **Green's First Identity for `W^{1,2}(Ω)` Test Functions**: for `u ∈ C²(ℝⁿ)` and any
`v ∈ W^{1,2}(Ω)`,
`∫_Ω (Δu) v = -∫_Ω ⟨∇u, ∇v⟩ - ∫_{∂Ω} (Tr v) ⟨∇u, ∇ρ⟩ dσ`. -/
theorem greenFirstIdentity_w1p (hn : 2 ≤ n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 2 u) (v : W1p volume Ω 2) :
    ∫ x in (Ω : Set _), Laplacian.laplacian u x * W1p.value v x =
      -(∫ x in (Ω : Set _), ⟪gradient u x, W1p.gradient v x⟫_ℝ) -
        ∫ x, smoothDomainTrace hn hΩ v x * ⟪gradient u x, gradient ρ x⟫_ℝ
          ∂(surfaceMeasure (Ω : Set _)) := by
  have hfin_surf : IsFiniteMeasure (surfaceMeasure (Ω : Set _)) :=
    isFiniteMeasure_surfaceMeasure hn hΩ
  have hfr_cpt : IsCompact (frontier (Ω : Set _)) :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  -- Express all three terms as continuous linear functionals of `v ∈ W^{1,2}(Ω)`.
  have hΔ_mem : MemLp (Laplacian.laplacian u) 2 (volume.restrict (Ω : Set _)) :=
    hu.continuous_laplacian.continuousOn.memLp_restrict_of_subset_isCompact
      hΩ.isCompact_closure Ω.isOpen.measurableSet subset_closure 2
  have hgrad_u_cont : Continuous (gradient u) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hu.continuous_fderiv (by simp))
  have hgrad_u_mem : MemLp (gradient u) 2 (volume.restrict (Ω : Set _)) :=
    hgrad_u_cont.continuousOn.memLp_restrict_of_subset_isCompact
      hΩ.isCompact_closure Ω.isOpen.measurableSet subset_closure 2
  have hgrad_ρ_cont : Continuous (gradient ρ) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hρ_cd.continuous_fderiv (by simp))
  have hbd_cont : Continuous (fun x ↦ ⟪gradient u x, gradient ρ x⟫_ℝ) :=
    hgrad_u_cont.inner hgrad_ρ_cont
  obtain ⟨Mb, hMb⟩ := hfr_cpt.exists_bound_of_continuousOn hbd_cont.norm.continuousOn
  have hbd_top : MemLp (fun x ↦ ⟪gradient u x, gradient ρ x⟫_ℝ) ∞
      (surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    memLp_top_of_bound hbd_cont.aestronglyMeasurable (max 0 Mb) <|
      (ae_surfaceMeasure_frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))).mono fun x hx ↦
        (by simpa using hMb x hx : ‖⟪gradient u x, gradient ρ x⟫_ℝ‖ ≤ Mb).trans (le_max_right _ _)
  have hbd_mem : MemLp (fun x ↦ ⟪gradient u x, gradient ρ x⟫_ℝ) 2
      (surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    hbd_top.mono_exponent le_top
  let L₁ : W1p volume Ω 2 →L[ℝ] ℝ :=
    (innerSL ℝ (hΔ_mem.toLp (Laplacian.laplacian u))).comp W1p.value
  let L₂ : W1p volume Ω 2 →L[ℝ] ℝ :=
    -((innerSL ℝ (hgrad_u_mem.toLp (gradient u))).comp W1p.gradient) -
      (innerSL ℝ (hbd_mem.toLp (fun x ↦ ⟪gradient u x, gradient ρ x⟫_ℝ))).comp
        (smoothDomainTrace hn hΩ)
  have hL₁_eq : ∀ w : W1p volume Ω 2,
      L₁ w = ∫ x in (Ω : Set _), Laplacian.laplacian u x * W1p.value w x := fun w ↦ by
    simp only [L₁, ContinuousLinearMap.comp_apply, innerSL_apply_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hΔ_mem.coeFn_toLp] with x hx
    rw [hx, real_inner_comm]
    simp [RCLike.inner_apply]
  have hL₂_eq : ∀ w : W1p volume Ω 2,
      L₂ w = -(∫ x in (Ω : Set _), ⟪gradient u x, W1p.gradient w x⟫_ℝ) -
        ∫ x, smoothDomainTrace hn hΩ w x * ⟪gradient u x, gradient ρ x⟫_ℝ
          ∂(surfaceMeasure (Ω : Set _)) := fun w ↦ by
    simp only [L₂, sub_apply, neg_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, L2.inner_def]
    congr 1
    · congr 1
      refine integral_congr_ae ?_
      filter_upwards [hgrad_u_mem.coeFn_toLp] with x hx
      rw [hx, real_inner_comm]
    · refine integral_congr_ae ?_
      filter_upwards [hbd_mem.coeFn_toLp] with x hx
      rw [hx]
      simp [RCLike.inner_apply, mul_comm]
  rw [← hL₁_eq v, ← hL₂_eq v]
  refine (denseRange_restrictL_ofTestFunctionₗ_smoothDomain hn hΩ).induction_on v
    (isClosed_eq L₁.continuous L₂.continuous) fun φ ↦ ?_
  rw [hL₁_eq, hL₂_eq]
  have hval := W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (le_top : Ω ≤ ⊤) (p := 2) φ
  have hgr := gradient_restrictL_ofTestFunctionₗ_ae (Ω := Ω) φ
  have htr := smoothDomainTrace_ae_eq_of_continuousOn hn hΩ φ.continuous.continuousOn hval
  have h1 : (∫ x in (Ω : Set _), Laplacian.laplacian u x *
      W1p.value (W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)) x) =
      ∫ x in (Ω : Set _), Laplacian.laplacian u x * φ x :=
    integral_congr_ae (hval.mono fun x hx ↦ by dsimp only; rw [hx])
  have h2 : (∫ x in (Ω : Set _), ⟪gradient u x,
      W1p.gradient (W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)) x⟫_ℝ) =
      ∫ x in (Ω : Set _), ⟪gradient u x, gradient (φ : _ → ℝ) x⟫_ℝ :=
    integral_congr_ae (hgr.mono fun x hx ↦ by dsimp only; rw [hx])
  have h3 : (∫ x, smoothDomainTrace hn hΩ
      (W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)) x *
        ⟪gradient u x, gradient ρ x⟫_ℝ ∂(surfaceMeasure (Ω : Set _))) =
      ∫ x, φ x * ⟪gradient u x, gradient ρ x⟫_ℝ ∂(surfaceMeasure (Ω : Set _)) :=
    integral_congr_ae (htr.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [h1, h2, h3]
  exact greenFirstIdentity hn hΩ hρ_cd hρ_pos hρ_zero hρ_norm hu (φ.contDiff.of_le (by simp))

/-- **`H¹` Green's First Identity with Homogeneous Neumann Boundary Condition**. -/
theorem greenFirstIdentity_w1p_zeroNeumann (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 2 u)
    (hN : ∀ x ∈ frontier (Ω : Set _), ⟪gradient u x, gradient ρ x⟫_ℝ = 0)
    (v : W1p volume Ω 2) :
    ∫ x in (Ω : Set _), Laplacian.laplacian u x * W1p.value v x =
      -(∫ x in (Ω : Set _), ⟪gradient u x, W1p.gradient v x⟫_ℝ) := by
  rw [greenFirstIdentity_w1p hn hΩ hρ_cd hρ_pos hρ_zero hρ_norm hu v]
  have h0 : ∫ x, smoothDomainTrace hn hΩ v x * ⟪gradient u x, gradient ρ x⟫_ℝ
      ∂(surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin n)))) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_surfaceMeasure_frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))] with x hx
    simp [hN x hx]
  rw [h0, sub_zero]

/-- Smooth test-function case of the `ε`-trace inequality. -/
private theorem trace_sq_le_eps_grad_add_test (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1)
    {ε M : ℝ} (hε : 0 < ε)
    (hgrad_bd : ∀ x ∈ (Ω : Set _), ‖gradient ρ x‖ ≤ M)
    (hΔ_bd : ∀ x ∈ (Ω : Set _), |Laplacian.laplacian ρ x| ≤ M)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) :
    ∫ x, (φ x) ^ 2 ∂(surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin n)))) ≤
      ε * (∫ x in (Ω : Set _), ‖gradient (φ : _ → ℝ) x‖ ^ 2) +
        (M ^ 2 / ε + M) * (∫ x in (Ω : Set _), (φ x) ^ 2) := by
  have hgrad_ρ_cd : ContDiff ℝ ∞ (gradient ρ) :=
    (InnerProductSpace.toDual ℝ _).symm.contDiff.comp (hρ_cd.fderiv_right (m := ∞) (by simp))
  have hF_cd : ContDiff ℝ 1 (fun x ↦ ((φ x) ^ 2) • gradient ρ x) :=
    ((φ.contDiff.of_le (by simp)).pow 2).smul (hgrad_ρ_cd.of_le (by simp))
  have hgg := gaussGreen_smoothDomain hn hΩ hρ_cd hρ_pos hρ_zero hρ_norm hF_cd
  have hsurf : ∫ x, ⟪((φ x) ^ 2) • gradient ρ x, gradient ρ x⟫_ℝ
      ∂(surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin n)))) =
      ∫ x, (φ x) ^ 2 ∂(surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_surfaceMeasure_frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))] with x hx
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hρ_norm x hx, one_pow, mul_one]
  rw [hsurf] at hgg
  have hdiv : ∀ x, divVec (fun y ↦ ((φ y) ^ 2) • gradient ρ y) x =
      2 * φ x * ⟪gradient (φ : _ → ℝ) x, gradient ρ x⟫_ℝ +
        (φ x) ^ 2 * Laplacian.laplacian ρ x := by
    intro x
    rw [divVec_smul_fun (((φ.contDiff.pow 2).differentiable (by simp) x))
      (hgrad_ρ_cd.differentiable (by simp) x),
      divVec_gradient_eq_laplacian (hρ_cd.contDiffAt.of_le (by simp))]
    have hgrad_sq : gradient (fun y ↦ (φ y) ^ 2) x = (2 * φ x) • gradient (φ : _ → ℝ) x := by
      have h1 := ((hasGradientAt_iff_hasFDerivAt.mp
        (φ.contDiff.differentiable (by simp) x).hasGradientAt)).fun_mul
        ((hasGradientAt_iff_hasFDerivAt.mp
          (φ.contDiff.differentiable (by simp) x).hasGradientAt))
      have heq : (fun y ↦ (φ y) ^ 2) = fun y ↦ φ y * φ y := funext fun y ↦ sq (φ y)
      rw [heq]
      refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr (h1.congr_fderiv ?_))
      ext v
      simp only [add_apply, smul_apply,
        InnerProductSpace.toDual_apply_apply, real_inner_smul_left, smul_eq_mul]
      ring
    rw [hgrad_sq, real_inner_smul_left]
  have hpoint : ∀ x ∈ (Ω : Set _),
      -divVec (fun y ↦ ((φ y) ^ 2) • gradient ρ y) x ≤
        ε * ‖gradient (φ : _ → ℝ) x‖ ^ 2 + (M ^ 2 / ε + M) * (φ x) ^ 2 := by
    intro x hx
    rw [hdiv x]
    have hcs : |⟪gradient (φ : _ → ℝ) x, gradient ρ x⟫_ℝ| ≤
        ‖gradient (φ : _ → ℝ) x‖ * M :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hgrad_bd x hx) (norm_nonneg _))
    have h1 : -(2 * φ x * ⟪gradient (φ : _ → ℝ) x, gradient ρ x⟫_ℝ) ≤
        ε * ‖gradient (φ : _ → ℝ) x‖ ^ 2 + (M ^ 2 / ε) * (φ x) ^ 2 := by
      have habs : -(2 * φ x * ⟪gradient (φ : _ → ℝ) x, gradient ρ x⟫_ℝ) ≤
          2 * |φ x| * (‖gradient (φ : _ → ℝ) x‖ * M) := by
        calc -(2 * φ x * ⟪gradient (φ : _ → ℝ) x, gradient ρ x⟫_ℝ)
            ≤ |2 * φ x * ⟪gradient (φ : _ → ℝ) x, gradient ρ x⟫_ℝ| := neg_le_abs _
          _ = 2 * |φ x| * |⟪gradient (φ : _ → ℝ) x, gradient ρ x⟫_ℝ| := by
                rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ ≤ 2 * |φ x| * (‖gradient (φ : _ → ℝ) x‖ * M) :=
                mul_le_mul_of_nonneg_left hcs (by positivity)
      have hsq : 0 ≤ (Real.sqrt ε * ‖gradient (φ : _ → ℝ) x‖ -
          (M / Real.sqrt ε) * |φ x|) ^ 2 := sq_nonneg _
      have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
      have hexp :
          (Real.sqrt ε * ‖gradient (φ : _ → ℝ) x‖ - (M / Real.sqrt ε) * |φ x|) ^ 2 =
          ε * ‖gradient (φ : _ → ℝ) x‖ ^ 2 - 2 * |φ x| * (‖gradient (φ : _ → ℝ) x‖ * M) +
            (M ^ 2 / ε) * (φ x) ^ 2 := by
        have hsq1 : (Real.sqrt ε) ^ 2 = ε := Real.sq_sqrt hε.le
        have hsq2 : |φ x| ^ 2 = (φ x) ^ 2 := sq_abs (φ x)
        have hmul : Real.sqrt ε * (M / Real.sqrt ε) = M := mul_div_cancel₀ M hsqrt_pos.ne'
        calc (Real.sqrt ε * ‖gradient (φ : _ → ℝ) x‖ - (M / Real.sqrt ε) * |φ x|) ^ 2
            = (Real.sqrt ε) ^ 2 * ‖gradient (φ : _ → ℝ) x‖ ^ 2 -
                2 * (Real.sqrt ε * (M / Real.sqrt ε)) * ‖gradient (φ : _ → ℝ) x‖ * |φ x| +
                (M ^ 2 / (Real.sqrt ε) ^ 2) * |φ x| ^ 2 := by ring
          _ = ε * ‖gradient (φ : _ → ℝ) x‖ ^ 2 - 2 * |φ x| * (‖gradient (φ : _ → ℝ) x‖ * M) +
                (M ^ 2 / ε) * (φ x) ^ 2 := by rw [hsq1, hsq2, hmul]; ring
      linarith
    have h2 : -((φ x) ^ 2 * Laplacian.laplacian ρ x) ≤ M * (φ x) ^ 2 := by
      have hneg := neg_le_abs (Laplacian.laplacian ρ x)
      nlinarith [sq_nonneg (φ x), hΔ_bd x hx]
    linarith
  have hint_l : IntegrableOn (fun x ↦ -divVec (fun y ↦ ((φ y) ^ 2) • gradient ρ y) x) Ω :=
    ((continuous_divVec hF_cd).neg.continuousOn.integrableOn_compact
      hΩ.isCompact_closure).mono_set subset_closure
  have hgrad_φ_cont : Continuous (gradient (φ : _ → ℝ)) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp (φ.contDiff.continuous_fderiv (by simp))
  have hint_r1 : IntegrableOn (fun x ↦ ‖gradient (φ : _ → ℝ) x‖ ^ 2) Ω :=
    ((hgrad_φ_cont.norm.pow 2).continuousOn.integrableOn_compact
      hΩ.isCompact_closure).mono_set subset_closure
  have hint_r2 : IntegrableOn (fun x ↦ (φ x) ^ 2) Ω :=
    ((φ.continuous.pow 2).continuousOn.integrableOn_compact
      hΩ.isCompact_closure).mono_set subset_closure
  have hint_r : IntegrableOn
      (fun x ↦ ε * ‖gradient (φ : _ → ℝ) x‖ ^ 2 + (M ^ 2 / ε + M) * (φ x) ^ 2) Ω :=
    (hint_r1.const_mul ε).add (hint_r2.const_mul (M ^ 2 / ε + M))
  have hmono := setIntegral_mono_on hint_l hint_r Ω.isOpen.measurableSet hpoint
  rw [integral_neg, hgg, neg_neg,
    integral_add (hint_r1.const_mul ε) (hint_r2.const_mul (M ^ 2 / ε + M)),
    integral_const_mul, integral_const_mul] at hmono
  exact hmono

private theorem integral_sq_smoothDomainTrace (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (w : W1p volume Ω 2) :
    ∫ x, (smoothDomainTrace hn hΩ w x) ^ 2
        ∂(surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin n)))) =
      ‖smoothDomainTrace hn hΩ w‖ ^ 2 := by
  have h : ⟪smoothDomainTrace hn hΩ w, smoothDomainTrace hn hΩ w⟫_ℝ =
      ∫ x, ⟪smoothDomainTrace hn hΩ w x, smoothDomainTrace hn hΩ w x⟫_ℝ
        ∂(surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    L2.inner_def _ _
  rw [real_inner_self_eq_norm_sq] at h
  rw [h]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp [sq]

private theorem integral_sq_w1p_gradient {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (w : W1p volume Ω 2) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖W1p.gradient w x‖ ^ 2 =
      ‖W1p.gradient w‖ ^ 2 := by
  have h : ⟪W1p.gradient w, W1p.gradient w⟫_ℝ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ⟪W1p.gradient w x, W1p.gradient w x⟫_ℝ :=
    L2.inner_def _ _
  rw [real_inner_self_eq_norm_sq] at h
  rw [h]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [real_inner_self_eq_norm_sq]

private theorem integral_sq_w1p_value {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (w : W1p volume Ω 2) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (W1p.value w x) ^ 2 =
      ‖W1p.value w‖ ^ 2 := by
  have h : ⟪W1p.value w, W1p.value w⟫_ℝ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ⟪W1p.value w x, W1p.value w x⟫_ℝ :=
    L2.inner_def _ _
  rw [real_inner_self_eq_norm_sq] at h
  rw [h]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp [sq]

/-- **`H¹` `ε`-Trace Inequality**: on any smooth bounded domain `Ω ⊆ ℝⁿ` (`n ≥ 2`), for every
`ε > 0` there exists `C ≥ 0` such that
`∫_{∂Ω} (Tr u)² dσ ≤ ε ∫_Ω ‖∇u‖² + C ∫_Ω u²` for all `u ∈ W^{1,2}(Ω)`. -/
theorem trace_sq_le_eps_grad_add (hn : 2 ≤ n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : W1p volume Ω 2,
      ∫ x, (smoothDomainTrace hn hΩ u x) ^ 2 ∂(surfaceMeasure (Ω : Set _)) ≤
        ε * (∫ x in (Ω : Set _), ‖W1p.gradient u x‖ ^ 2) +
          C * (∫ x in (Ω : Set _), (W1p.value u x) ^ 2) := by
  obtain ⟨ρ, hρ_cd, hρ_pos, hρ_zero, -, hρ_grad⟩ := exists_globalSmoothDefiningFunction hn hΩ
  have hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1 := fun x hx ↦ (hρ_grad x hx).1
  have hgrad_ρ_cd : ContDiff ℝ ∞ (gradient ρ) :=
    (InnerProductSpace.toDual ℝ _).symm.contDiff.comp (hρ_cd.fderiv_right (m := ∞) (by simp))
  have hΔρ_cont : Continuous (Laplacian.laplacian ρ) := (hρ_cd.of_le (by simp)).continuous_laplacian
  obtain ⟨M₁, hM₁⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn
    hgrad_ρ_cd.continuous.norm.continuousOn
  obtain ⟨M₂, hM₂⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn
    hΔρ_cont.norm.continuousOn
  set M : ℝ := max 0 (max M₁ M₂)
  have hM_nn : 0 ≤ M := le_max_left _ _
  have hgrad_bd : ∀ x ∈ (Ω : Set _), ‖gradient ρ x‖ ≤ M := fun x hx ↦ by
    have h1 : ‖gradient ρ x‖ ≤ M₁ := by simpa using hM₁ x (subset_closure hx)
    exact h1.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hΔ_bd : ∀ x ∈ (Ω : Set _), |Laplacian.laplacian ρ x| ≤ M := fun x hx ↦ by
    have h1 : |Laplacian.laplacian ρ x| ≤ M₂ := by simpa using hM₂ x (subset_closure hx)
    exact h1.trans ((le_max_right _ _).trans (le_max_right _ _))
  set C : ℝ := M ^ 2 / ε + M
  refine ⟨C, by positivity, fun u ↦ ?_⟩
  rw [integral_sq_smoothDomainTrace hn hΩ u, integral_sq_w1p_gradient u, integral_sq_w1p_value u]
  refine (denseRange_restrictL_ofTestFunctionₗ_smoothDomain hn hΩ).induction_on u
    (isClosed_le ((smoothDomainTrace hn hΩ).continuous.norm.pow 2)
      ((continuous_const.mul (W1p.gradient.continuous.norm.pow 2)).add
        (continuous_const.mul (W1p.value.continuous.norm.pow 2)))) fun φ ↦ ?_
  let wφ : W1p volume Ω 2 :=
    W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)
  change ‖smoothDomainTrace hn hΩ wφ‖ ^ 2 ≤
    ε * ‖W1p.gradient wφ‖ ^ 2 + C * ‖W1p.value wφ‖ ^ 2
  rw [← integral_sq_smoothDomainTrace hn hΩ wφ, ← integral_sq_w1p_gradient wφ,
    ← integral_sq_w1p_value wφ]
  have hval := W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (le_top : Ω ≤ ⊤) (p := 2) φ
  have hgr := gradient_restrictL_ofTestFunctionₗ_ae (Ω := Ω) φ
  have htr := smoothDomainTrace_ae_eq_of_continuousOn hn hΩ φ.continuous.continuousOn hval
  have h1 : (∫ x, (smoothDomainTrace hn hΩ wφ x) ^ 2
      ∂(surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin n))))) =
      ∫ x, (φ x) ^ 2 ∂(surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    integral_congr_ae (htr.mono fun x hx ↦ by dsimp only; rw [hx])
  have h2 : (∫ x in (Ω : Set _), ‖W1p.gradient wφ x‖ ^ 2) =
      ∫ x in (Ω : Set _), ‖gradient (φ : _ → ℝ) x‖ ^ 2 :=
    integral_congr_ae (hgr.mono fun x hx ↦ by dsimp only; rw [hx])
  have h3 : (∫ x in (Ω : Set _), (W1p.value wφ x) ^ 2) =
      ∫ x in (Ω : Set _), (φ x) ^ 2 :=
    integral_congr_ae (hval.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [h1, h2, h3]
  exact trace_sq_le_eps_grad_add_test hn hΩ hρ_cd hρ_pos hρ_zero hρ_norm hε
    hgrad_bd hΔ_bd φ

/-- Smooth test-function case of `ibp_w1p_mul_contDiff`. -/
private theorem ibp_w1p_mul_contDiff_test (hn : 2 ≤ n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1)
    {w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hw : ContDiff ℝ 1 w)
    (φ ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) :
    ∫ x in (Ω : Set _),
        (φ x * ⟪gradient (ψ : _ → ℝ) x, w x⟫_ℝ +
          ψ x * ⟪gradient (φ : _ → ℝ) x, w x⟫_ℝ +
          φ x * ψ x * divVec w x) =
      -(∫ x, φ x * ψ x * ⟪w x, gradient ρ x⟫_ℝ
        ∂(surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin n))))) := by
  have hl : (∫ x in (Ω : Set _),
      (φ x * ⟪gradient (ψ : _ → ℝ) x, w x⟫_ℝ +
        ψ x * ⟪gradient (φ : _ → ℝ) x, w x⟫_ℝ +
        φ x * ψ x * divVec w x)) =
      ∫ x in (Ω : Set _), divVec (fun y ↦ (φ y * ψ y) • w y) x := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    rw [divVec_smul_fun ((φ.contDiff.mul ψ.contDiff).differentiable (by simp) x)
      (hw.differentiable (by simp) x)]
    have hgrad_mul : gradient (fun y ↦ φ y * ψ y) x =
        φ x • gradient (ψ : _ → ℝ) x + ψ x • gradient (φ : _ → ℝ) x := by
      have hm := (hasGradientAt_iff_hasFDerivAt.mp
        (φ.contDiff.differentiable (by simp) x).hasGradientAt).fun_mul
        (hasGradientAt_iff_hasFDerivAt.mp (ψ.contDiff.differentiable (by simp) x).hasGradientAt)
      refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr (hm.congr_fderiv ?_))
      ext v
      simp only [add_apply, smul_apply,
        InnerProductSpace.toDual_apply_apply, inner_add_left, real_inner_smul_left, smul_eq_mul]
    rw [hgrad_mul, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hr : -(∫ x, φ x * ψ x * ⟪w x, gradient ρ x⟫_ℝ
      ∂(surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin n))))) =
      -(∫ x, ⟪(φ x * ψ x) • w x, gradient ρ x⟫_ℝ
        ∂(surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin n))))) := by
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [real_inner_smul_left]
  rw [hl, hr]
  exact gaussGreen_smoothDomain hn hΩ hρ_cd hρ_pos hρ_zero hρ_norm
    (((φ.contDiff.mul ψ.contDiff).of_le (by simp)).smul hw)

/-- Continuous linear map `Wgrad : W^{1,2}(Ω) →L[ℝ] L²(Ω)` sending `u ↦ ⟨∇u, w⟩`. -/
private theorem exists_ibp_wgrad_form {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hw : ContDiff ℝ 1 w) :
    ∃ Wgrad : W1p volume Ω 2 →L[ℝ]
        Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
      (∀ a b : W1p volume Ω 2,
        ⟪W1p.value a, Wgrad b⟫_ℝ =
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            W1p.value a x * ⟪W1p.gradient b x, w x⟫_ℝ) ∧
      (∀ a b : W1p volume Ω 2,
        IntegrableOn (fun x ↦ W1p.value a x * ⟪W1p.gradient b x, w x⟫_ℝ)
          (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := (Ω : Set (EuclideanSpace ℝ (Fin n)))
  obtain ⟨Mw, hMw⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn
    hw.continuous.norm.continuousOn
  have hw_top : MemLp w ∞ (volume.restrict S) :=
    memLp_top_of_bound hw.continuous.aestronglyMeasurable (max 0 Mw) <|
      (ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦
        (by simpa using hMw x (subset_closure hx) : ‖w x‖ ≤ Mw).trans (le_max_right _ _)
  let Wgrad : W1p volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict S) :=
    ((innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).holderL
      (volume.restrict S) ∞ 2 2 (hw_top.toLp w)).comp W1p.gradient
  have hWgrad_ae : ∀ z : W1p volume Ω 2,
      Wgrad z =ᵐ[volume.restrict S] fun x ↦ ⟪W1p.gradient z x, w x⟫_ℝ := fun z ↦ by
    filter_upwards [(innerSL ℝ).coeFn_holder (r := 2) (hw_top.toLp w) (W1p.gradient z),
      hw_top.coeFn_toLp] with x h1 h2
    simp only [Wgrad, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.holderL_apply_apply] at h1 ⊢
    rw [h1, h2, innerSL_apply_apply, real_inner_comm]
  refine ⟨Wgrad, fun a b ↦ ?_, fun a b ↦ ?_⟩
  · rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hWgrad_ae b] with x hx
    simp only [hx, RCLike.inner_apply, conj_trivial]
    rw [mul_comm]
  · refine (L2.integrable_inner (W1p.value a) (Wgrad b)).congr ?_
    filter_upwards [hWgrad_ae b] with x hx
    simp only [hx, RCLike.inner_apply, conj_trivial]
    rw [mul_comm]

/-- Continuous linear map `Dval : W^{1,2}(Ω) →L[ℝ] L²(Ω)` sending `u ↦ (div w) u`. -/
private theorem exists_ibp_dval_form {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hw : ContDiff ℝ 1 w) :
    ∃ Dval : W1p volume Ω 2 →L[ℝ]
        Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
      (∀ a b : W1p volume Ω 2,
        ⟪W1p.value a, Dval b⟫_ℝ =
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            W1p.value a x * W1p.value b x * divVec w x) ∧
      (∀ a b : W1p volume Ω 2,
        IntegrableOn (fun x ↦ W1p.value a x * W1p.value b x * divVec w x)
          (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := (Ω : Set (EuclideanSpace ℝ (Fin n)))
  obtain ⟨Md, hMd⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn
    (continuous_divVec hw).norm.continuousOn
  have hdiv_top : MemLp (divVec w) ∞ (volume.restrict S) :=
    memLp_top_of_bound (continuous_divVec hw).aestronglyMeasurable (max 0 Md) <|
      (ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦
        (by simpa using hMd x (subset_closure hx) : ‖divVec w x‖ ≤ Md).trans (le_max_right _ _)
  let Dval : W1p volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict S) :=
    ((ContinuousLinearMap.lsmul ℝ ℝ).holderL
      (volume.restrict S) ∞ 2 2 (hdiv_top.toLp (divVec w))).comp W1p.value
  have hDval_ae : ∀ z : W1p volume Ω 2,
      Dval z =ᵐ[volume.restrict S] fun x ↦ divVec w x * W1p.value z x := fun z ↦ by
    filter_upwards [(ContinuousLinearMap.lsmul ℝ ℝ).coeFn_holder (r := 2)
      (hdiv_top.toLp (divVec w)) (W1p.value z), hdiv_top.coeFn_toLp] with x h1 h2
    simp only [Dval, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.holderL_apply_apply, ContinuousLinearMap.lsmul_apply,
      smul_eq_mul] at h1 ⊢
    rw [h1, h2]
  refine ⟨Dval, fun a b ↦ ?_, fun a b ↦ ?_⟩
  · rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hDval_ae b] with x hx
    simp only [hx, RCLike.inner_apply, conj_trivial]
    ring
  · refine (L2.integrable_inner (W1p.value a) (Dval b)).congr ?_
    filter_upwards [hDval_ae b] with x hx
    simp only [hx, RCLike.inner_apply, conj_trivial]
    ring

/-- Continuous bilinear-form representation for the boundary term of `ibp_w1p_mul_contDiff`. -/
private theorem exists_ibp_boundary_form (hn : 2 ≤ n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    {w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hw : ContDiff ℝ 1 w) :
    ∃ Btr : W1p volume Ω 2 →L[ℝ]
        Lp ℝ 2 (surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin n)))),
      ∀ a b : W1p volume Ω 2,
        -⟪smoothDomainTrace hn hΩ a, Btr b⟫_ℝ =
          -(∫ x, smoothDomainTrace hn hΩ a x * smoothDomainTrace hn hΩ b x *
            ⟪w x, gradient ρ x⟫_ℝ
              ∂(surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin n))))) := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := (Ω : Set (EuclideanSpace ℝ (Fin n)))
  have hfr_cpt : IsCompact (frontier S) :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hgrad_ρ_cont : Continuous (gradient ρ) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hρ_cd.continuous_fderiv (by simp))
  have hbd_cont : Continuous (fun x ↦ ⟪w x, gradient ρ x⟫_ℝ) :=
    hw.continuous.inner hgrad_ρ_cont
  obtain ⟨Mb, hMb⟩ := hfr_cpt.exists_bound_of_continuousOn hbd_cont.norm.continuousOn
  have hbd_top : MemLp (fun x ↦ ⟪w x, gradient ρ x⟫_ℝ) ∞ (surfaceMeasure S) :=
    memLp_top_of_bound hbd_cont.aestronglyMeasurable (max 0 Mb) <|
      (ae_surfaceMeasure_frontier S).mono fun x hx ↦
        (by simpa using hMb x hx : ‖⟪w x, gradient ρ x⟫_ℝ‖ ≤ Mb).trans (le_max_right _ _)
  let Btr : W1p volume Ω 2 →L[ℝ] Lp ℝ 2 (surfaceMeasure S) :=
    ((ContinuousLinearMap.lsmul ℝ ℝ).holderL
      (surfaceMeasure S) ∞ 2 2 (hbd_top.toLp (fun x ↦ ⟪w x, gradient ρ x⟫_ℝ))).comp
      (smoothDomainTrace hn hΩ)
  have hBtr_ae : ∀ z : W1p volume Ω 2,
      Btr z =ᵐ[surfaceMeasure S]
        fun x ↦ ⟪w x, gradient ρ x⟫_ℝ * smoothDomainTrace hn hΩ z x := fun z ↦ by
    filter_upwards [(ContinuousLinearMap.lsmul ℝ ℝ).coeFn_holder (r := 2)
      (hbd_top.toLp (fun x ↦ ⟪w x, gradient ρ x⟫_ℝ)) (smoothDomainTrace hn hΩ z),
      hbd_top.coeFn_toLp] with x h1 h2
    simp only [Btr, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.holderL_apply_apply, ContinuousLinearMap.lsmul_apply,
      smul_eq_mul] at h1 ⊢
    rw [h1, h2]
  refine ⟨Btr, fun a b ↦ ?_⟩
  rw [L2.inner_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hBtr_ae b] with x hx
  simp only [hx, RCLike.inner_apply, conj_trivial]
  ring

private theorem eq_of_dense_bilinear {E : Type*} [TopologicalSpace E] {ι : Type*}
    {f : ι → E} (hf : DenseRange f) {L R : E → E → ℝ}
    (hL₁ : ∀ y, Continuous fun x ↦ L x y) (hL₂ : ∀ x, Continuous fun y ↦ L x y)
    (hR₁ : ∀ y, Continuous fun x ↦ R x y) (hR₂ : ∀ x, Continuous fun y ↦ R x y)
    (h : ∀ i j, L (f i) (f j) = R (f i) (f j)) (u v : E) : L u v = R u v :=
  hf.induction_on u (isClosed_eq (hL₁ v) (hR₁ v)) fun i ↦
    hf.induction_on v (isClosed_eq (hL₂ (f i)) (hR₂ (f i))) (h i)

/-- **`H¹` Product Integration by Parts**: for any `u, v ∈ W^{1,2}(Ω)` and any `C¹` vector field
`w : ℝⁿ → ℝⁿ`,
`∫_Ω (u ⟨∇v, w⟩ + v ⟨∇u, w⟩ + u v (div w)) = -∫_{∂Ω} (Tr u) (Tr v) ⟨w, ∇ρ⟩ dσ`. -/
theorem ibp_w1p_mul_contDiff (hn : 2 ≤ n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1)
    {w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hw : ContDiff ℝ 1 w)
    (u v : W1p volume Ω 2) :
    ∫ x in (Ω : Set _),
        (W1p.value u x * ⟪W1p.gradient v x, w x⟫_ℝ +
          W1p.value v x * ⟪W1p.gradient u x, w x⟫_ℝ +
          W1p.value u x * W1p.value v x * divVec w x) =
      -(∫ x, smoothDomainTrace hn hΩ u x * smoothDomainTrace hn hΩ v x *
        ⟪w x, gradient ρ x⟫_ℝ ∂(surfaceMeasure (Ω : Set _))) := by
  obtain ⟨Wgrad, hWgrad, hiWgrad⟩ := exists_ibp_wgrad_form hΩ hw
  obtain ⟨Dval, hDval, hiDval⟩ := exists_ibp_dval_form hΩ hw
  obtain ⟨Btr, hRHS_eq⟩ := exists_ibp_boundary_form hn hΩ hρ_cd hw
  let L : W1p volume Ω 2 → W1p volume Ω 2 → ℝ := fun a b ↦
    ⟪W1p.value a, Wgrad b⟫_ℝ + ⟪W1p.value b, Wgrad a⟫_ℝ + ⟪W1p.value a, Dval b⟫_ℝ
  let R : W1p volume Ω 2 → W1p volume Ω 2 → ℝ := fun a b ↦
    -⟪smoothDomainTrace hn hΩ a, Btr b⟫_ℝ
  have hL_eq : ∀ a b : W1p volume Ω 2,
      L a b = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (W1p.value a x * ⟪W1p.gradient b x, w x⟫_ℝ +
          W1p.value b x * ⟪W1p.gradient a x, w x⟫_ℝ +
          W1p.value a x * W1p.value b x * divVec w x) := fun a b ↦ by
    have hi12 : IntegrableOn (fun x ↦ W1p.value a x * ⟪W1p.gradient b x, w x⟫_ℝ +
        W1p.value b x * ⟪W1p.gradient a x, w x⟫_ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
      (hiWgrad a b).add (hiWgrad b a)
    change ⟪W1p.value a, Wgrad b⟫_ℝ + ⟪W1p.value b, Wgrad a⟫_ℝ + ⟪W1p.value a, Dval b⟫_ℝ = _
    rw [hWgrad a b, hWgrad b a, hDval a b, ← integral_add (hiWgrad a b) (hiWgrad b a),
      ← integral_add hi12 (hiDval a b)]
  rw [← hL_eq u v, ← hRHS_eq u v]
  refine eq_of_dense_bilinear (denseRange_restrictL_ofTestFunctionₗ_smoothDomain hn hΩ)
    (L := L) (R := R) ?_ ?_ ?_ ?_ ?_ u v
  · intro b
    exact (((W1p.value.continuous.inner continuous_const).add
      (continuous_const.inner Wgrad.continuous)).add
        (W1p.value.continuous.inner continuous_const))
  · intro a
    exact (((continuous_const.inner Wgrad.continuous).add
      (W1p.value.continuous.inner continuous_const)).add
        (continuous_const.inner Dval.continuous))
  · intro b
    exact ((smoothDomainTrace hn hΩ).continuous.inner continuous_const).neg
  · intro a
    exact (continuous_const.inner Btr.continuous).neg
  · intro φ ψ
    let a : W1p volume Ω 2 := W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)
    let b : W1p volume Ω 2 := W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 ψ)
    change L a b = R a b
    rw [hL_eq a b, show R a b = _ from hRHS_eq a b]
    have hvφ := W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (le_top : Ω ≤ ⊤) (p := 2) φ
    have hgφ := gradient_restrictL_ofTestFunctionₗ_ae (Ω := Ω) φ
    have htφ := smoothDomainTrace_ae_eq_of_continuousOn hn hΩ φ.continuous.continuousOn hvφ
    have hvψ := W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (le_top : Ω ≤ ⊤) (p := 2) ψ
    have hgψ := gradient_restrictL_ofTestFunctionₗ_ae (Ω := Ω) ψ
    have htψ := smoothDomainTrace_ae_eq_of_continuousOn hn hΩ ψ.continuous.continuousOn hvψ
    have hl : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (W1p.value a x * ⟪W1p.gradient b x, w x⟫_ℝ +
          W1p.value b x * ⟪W1p.gradient a x, w x⟫_ℝ +
          W1p.value a x * W1p.value b x * divVec w x)) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (φ x * ⟪gradient (ψ : _ → ℝ) x, w x⟫_ℝ +
            ψ x * ⟪gradient (φ : _ → ℝ) x, w x⟫_ℝ +
            φ x * ψ x * divVec w x) := by
      refine integral_congr_ae ?_
      filter_upwards [hvφ, hgφ, hvψ, hgψ] with x h1 h2 h3 h4
      rw [h1, h2, h3, h4]
    have hr : -(∫ x, smoothDomainTrace hn hΩ a x * smoothDomainTrace hn hΩ b x *
        ⟪w x, gradient ρ x⟫_ℝ ∂(surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin n))))) =
        -(∫ x, φ x * ψ x * ⟪w x, gradient ρ x⟫_ℝ
          ∂(surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin n))))) := by
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [htφ, htψ] with x h1 h2
      rw [h1, h2]
    rw [hl, hr]
    exact ibp_w1p_mul_contDiff_test hn hΩ hρ_cd hρ_pos hρ_zero hρ_norm hw φ ψ

end SobolevTrace

end TauCeti.PDE
