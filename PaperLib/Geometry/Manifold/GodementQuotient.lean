/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import PaperLib.Geometry.Manifold.SubmersionDescent
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Submersion
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Separation.Hausdorff
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Geometry.Manifold.Immersion.Basic
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Submersion.Basic
import TauCeti.Geometry.Manifold.Submersion.Split

/-!
# Godement's Quotient Manifold Criterion

This module formalizes Godement's necessary and sufficient criterion for the quotient of a
finite-dimensional real manifold by an equivalence relation to carry a Hausdorff quotient manifold
structure:

1. **Equivalence-relation graphs and Godement's criterion (`⇔`)**: for `1 ≤ r` on a nonempty
   finite-dimensional boundaryless `C^r` manifold `(X, I)` and `s : Setoid X`, `Quotient s` is
   Hausdorff and admits a `q`-dimensional `C^r` manifold atlas making `Quotient.mk s` a `C^r`
   submersion (`Manifold.HasQuotientManifoldStructure I r s q`) iff `q ≤ finrank ℝ E`,
   `Manifold.setoidGraph s` is closed and a `(2 * finrank ℝ E - q)`-dimensional `C^r` embedded
   submanifold of `X × X`, and `Prod.snd` restricts to a `C^r` submersion
   (`Manifold.hasQuotientManifoldStructure_iff_godement`,
   `Manifold.hasQuotientManifoldStructure_iff_godement_tangent`,
   `Manifold.hasQuotientManifoldStructure_euclidean_iff_godement`).
2. **Submersion-kernel corollary, diagonal base case, and non-Hausdorff sharpness witness**:
   fiber setoids `Setoid.ker f` of `C^r` submersions into Hausdorff manifolds, `⊥ : Setoid X`, and
   an equivalence relation on `(-2, 0) ∪ (0, 2) ⊆ ℝ` witnessing that `IsClosed (setoidGraph s)` is
   essential for Hausdorffness.

## Main declarations

- `Manifold.setoidGraph`, `Manifold.setoidGraph_def`, `Manifold.mem_setoidGraph_iff`,
  `Manifold.mk_mem_setoidGraph_iff`, `Manifold.setoidGraph_eq_preimage_diagonal`,
  `Manifold.HasQuotientManifoldStructure`, `Manifold.hasQuotientManifoldStructure_def`,
  `Manifold.HasQuotientManifoldStructure.t2Space`,
  `Manifold.HasQuotientManifoldStructure.secondCountableTopology`,
  `Manifold.SatisfiesGodementCriterion`, `Manifold.satisfiesGodementCriterion_def`,
  `Manifold.satisfiesGodementCriterion_iff_tangent`.
- `Manifold.SatisfiesGodementCriterion.isOpenMap_quotientMk`,
  `Manifold.SatisfiesGodementCriterion.isOpenQuotientMap_quotientMk`,
  `Manifold.SatisfiesGodementCriterion.t2Space_quotient`,
  `Manifold.SatisfiesGodementCriterion.hasQuotientManifoldStructure`,
  `Manifold.satisfiesGodementCriterion_of_isSubmersion`,
  `Manifold.HasQuotientManifoldStructure.satisfiesGodementCriterion`,
  `Manifold.hasQuotientManifoldStructure_iff_godement`,
  `Manifold.hasQuotientManifoldStructure_iff_godement_tangent`,
  `Manifold.hasQuotientManifoldStructure_euclidean_iff_godement`.
- `Manifold.satisfiesGodementCriterion_ker_of_isSubmersion`,
  `Manifold.hasQuotientManifoldStructure_ker_of_isSubmersion`,
  `Manifold.setoidGraph_bot`, `Manifold.satisfiesGodementCriterion_bot`,
  `Manifold.hasQuotientManifoldStructure_bot`, `Manifold.nonHausdorffQuotientDomain`,
  `Manifold.nonHausdorffQuotientSetoid`,
  `Manifold.isEmbeddedSubmanifold_setoidGraph_nonHausdorffQuotientSetoid`,
  `Manifold.isSubmersion_snd_setoidGraph_nonHausdorffQuotientSetoid`,
  `Manifold.not_isClosed_setoidGraph_nonHausdorffQuotientSetoid`,
  `Manifold.not_t2Space_quotient_nonHausdorffQuotientSetoid`,
  `Manifold.not_hasQuotientManifoldStructure_nonHausdorffQuotientSetoid`.

## References

* Alessandro Benfenati, Alessio Marta, *A singular Riemannian geometry approach to Deep Neural
  Networks I. Theoretical foundations*, arXiv:2201.09656 (2021) (source licensed under CC BY
  4.0).
-/

public noncomputable section

open Function Module Set Topology
open scoped ContDiff Manifold Topology

namespace Manifold

private theorem transHomeomorph_mem_maximalAtlas
    {E H M B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {r : ℕ∞ω} [IsManifold I r M]
    (e : OpenPartialHomeomorph M B) (A : B ≃L[ℝ] E) (he : ContMDiffOn I 𝓘(ℝ, B) r e e.source)
    (he_symm : ContMDiffOn 𝓘(ℝ, B) I r e.symm e.target) :
    e.transHomeomorph (A.toHomeomorph.trans I.toHomeomorph.symm) ∈
      IsManifold.maximalAtlas I r M := by
  let c := e.transHomeomorph (A.toHomeomorph.trans I.toHomeomorph.symm)
  refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn c ?_ ?_
  · rw [show (⇑c : M → H) = I.symm ∘ A ∘ e from funext fun _ ↦ rfl,
      show c.source = e.source from rfl]
    exact I.contMDiffOn_symm.comp (A.contDiff.contMDiff.comp_contMDiffOn he)
      fun _ _ ↦ ModelWithCorners.Boundaryless.range_eq_univ (I := I) ▸ mem_univ _
  · rw [show (⇑c.symm : H → M) = e.symm ∘ A.symm ∘ I from funext fun _ ↦ rfl]
    exact he_symm.comp (A.symm.contDiff.contMDiff.comp I.contMDiff).contMDiffOn fun _ hw ↦ hw

section GodementDefs

/-- The graph `{(x, y) : X × X | s.r x y}` of an equivalence relation `s : Setoid X`. -/
def setoidGraph {X : Type*} (s : Setoid X) : Set (X × X) := {p : X × X | s.r p.1 p.2}

theorem setoidGraph_def {X : Type*} (s : Setoid X) :
    setoidGraph s = {p : X × X | s.r p.1 p.2} := by
  rfl

@[simp, grind =]
theorem mem_setoidGraph_iff {X : Type*} {s : Setoid X} {p : X × X} :
    p ∈ setoidGraph s ↔ s.r p.1 p.2 :=
  Iff.rfl

theorem mk_mem_setoidGraph_iff {X : Type*} {s : Setoid X} {x y : X} :
    (x, y) ∈ setoidGraph s ↔ Quotient.mk s x = Quotient.mk s y :=
  (@Quotient.eq X s x y).symm

theorem setoidGraph_eq_preimage_diagonal {X : Type*} (s : Setoid X) :
    setoidGraph s = Prod.map (Quotient.mk s) (Quotient.mk s) ⁻¹' diagonal (Quotient s) := by
  ext ⟨x, y⟩; exact mk_mem_setoidGraph_iff

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]

/-- An equivalence relation `s : Setoid X` on `(X, I)` admits a `q`-dimensional `C^r` **quotient
manifold structure** if `Quotient s` is Hausdorff and carries a `C^r` manifold atlas modeled on
`EuclideanSpace ℝ (Fin q)` making `Quotient.mk s : X → Quotient s` a `C^r` submersion. -/
def HasQuotientManifoldStructure (I : ModelWithCorners ℝ E H) (r : ℕ∞ω) (s : Setoid X)
    (q : ℕ) : Prop :=
  T2Space (Quotient s) ∧
    ∃ C : ChartedSpace (EuclideanSpace ℝ (Fin q)) (Quotient s),
      let _ := C
      IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin q)) r (Quotient s) ∧
      IsSubmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin q)) r (Quotient.mk s)

theorem hasQuotientManifoldStructure_def (I : ModelWithCorners ℝ E H) (r : ℕ∞ω) (s : Setoid X)
    (q : ℕ) : HasQuotientManifoldStructure I r s q ↔
      T2Space (Quotient s) ∧ ∃ C : ChartedSpace (EuclideanSpace ℝ (Fin q)) (Quotient s),
        let _ := C
        IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin q)) r (Quotient s) ∧
        IsSubmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin q)) r (Quotient.mk s) := by
  rfl

/-- Every quotient manifold in the sense of `Manifold.HasQuotientManifoldStructure` is Hausdorff. -/
theorem HasQuotientManifoldStructure.t2Space {I : ModelWithCorners ℝ E H} {r : ℕ∞ω} {s : Setoid X}
    {q : ℕ} (h : HasQuotientManifoldStructure I r s q) : T2Space (Quotient s) := h.1

/-- On a second-countable boundaryless manifold `X`, any quotient admitting a `C^r` quotient
manifold structure is automatically second-countable. -/
theorem HasQuotientManifoldStructure.secondCountableTopology {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] [SecondCountableTopology X] {r : ℕ∞ω} {s : Setoid X} {q : ℕ}
    (h : HasQuotientManifoldStructure I r s q) : SecondCountableTopology (Quotient s) := by
  obtain ⟨-, C, -, hsub⟩ := h; let _ := C
  exact hsub.secondCountableTopology Quotient.mk_surjective

/-- **Godement's quotient criterion** for `s : Setoid X` of target quotient dimension `q` on a
finite-dimensional manifold `(X, I)`: `q ≤ finrank ℝ E`, `setoidGraph s` is closed in `X × X` and
a `(2 * finrank ℝ E - q)`-dimensional `C^r` embedded submanifold of `X × X`, and for an induced
`C^r` smooth-embedding manifold structure modeled on `Fin (2 * finrank ℝ E - q) → ℝ` (matching the
canonical induced atlas of `IsEmbeddedSubmanifold`, whereas `HasQuotientManifoldStructure` uses
`EuclideanSpace ℝ (Fin q)`), `fun p : setoidGraph s ↦ p.1.2` is a `C^r` submersion onto `X`. -/
def SatisfiesGodementCriterion (I : ModelWithCorners ℝ E H) (r : ℕ∞ω) (s : Setoid X)
    (q : ℕ) : Prop :=
  q ≤ Module.finrank ℝ E ∧ IsClosed (setoidGraph s) ∧
    IsEmbeddedSubmanifold (I.prod I) r (2 * Module.finrank ℝ E - q) (setoidGraph s) ∧
    ∃ C : ChartedSpace (Fin (2 * Module.finrank ℝ E - q) → ℝ) (setoidGraph s),
      let _ := C
      IsManifold 𝓘(ℝ, Fin (2 * Module.finrank ℝ E - q) → ℝ) r (setoidGraph s) ∧
      IsSmoothEmbedding 𝓘(ℝ, Fin (2 * Module.finrank ℝ E - q) → ℝ) (I.prod I) r
        (Subtype.val : setoidGraph s → X × X) ∧
      IsSubmersion 𝓘(ℝ, Fin (2 * Module.finrank ℝ E - q) → ℝ) I r (fun p : setoidGraph s ↦ p.val.2)

theorem satisfiesGodementCriterion_def (I : ModelWithCorners ℝ E H) (r : ℕ∞ω) (s : Setoid X)
    (q : ℕ) : SatisfiesGodementCriterion I r s q ↔
      q ≤ Module.finrank ℝ E ∧ IsClosed (setoidGraph s) ∧
        IsEmbeddedSubmanifold (I.prod I) r (2 * Module.finrank ℝ E - q) (setoidGraph s) ∧
        ∃ C : ChartedSpace (Fin (2 * Module.finrank ℝ E - q) → ℝ) (setoidGraph s),
          let _ := C
          IsManifold 𝓘(ℝ, Fin (2 * Module.finrank ℝ E - q) → ℝ) r (setoidGraph s) ∧
          IsSmoothEmbedding 𝓘(ℝ, Fin (2 * Module.finrank ℝ E - q) → ℝ) (I.prod I) r
            (Subtype.val : setoidGraph s → X × X) ∧
          IsSubmersion 𝓘(ℝ, Fin (2 * Module.finrank ℝ E - q) → ℝ) I r
            (fun p : setoidGraph s ↦ p.val.2) := by
  rfl

/-- Intrinsic tangent-space reformulation of `Manifold.SatisfiesGodementCriterion` (`1 ≤ r`). -/
theorem satisfiesGodementCriterion_iff_tangent [FiniteDimensional ℝ E]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {r : ℕ∞ω} [IsManifold I r X] (hr : 1 ≤ r)
    {s : Setoid X} {q : ℕ} :
    SatisfiesGodementCriterion I r s q ↔
      q ≤ Module.finrank ℝ E ∧ IsClosed (setoidGraph s) ∧
        IsEmbeddedSubmanifold (I.prod I) r (2 * Module.finrank ℝ E - q) (setoidGraph s) ∧
        ∀ p ∈ setoidGraph s,
          (submanifoldTangentSubspace (I.prod I) (setoidGraph s) p).map
            (mfderiv (I.prod I) I Prod.snd p).toLinearMap = ⊤ := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun hEmb ↦ ?_
  constructor
  · rintro ⟨C, hM, hι, hsub⟩; let _ := C
    exact (hEmb.isSubmersion_comp_subtypeVal_iff hr (Module.finrank_fin_fun _) hι
      contMDiff_snd).1 hsub
  · intro htop
    obtain ⟨C, hM, hι⟩ := hEmb.exists_inducedManifold_isSmoothEmbedding_of_boundaryless
    let _ := C
    exact ⟨C, hM, hι, (hEmb.isSubmersion_comp_subtypeVal_iff hr (Module.finrank_fin_fun _) hι
      contMDiff_snd).2 htop⟩

end GodementDefs

/-! ### Proof of Godement's Quotient Manifold Criterion (`⇔`) -/

private abbrev godementFiber (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (q : ℕ) :
    Type :=
  Fin (Module.finrank ℝ (Fin (2 * Module.finrank ℝ E - q) → ℝ) - Module.finrank ℝ E) → ℝ

section GodementCriterion

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace X] [ChartedSpace H X]

/-- Under Godement's criterion, `Quotient.mk s : X → Quotient s` is an open map. -/
theorem SatisfiesGodementCriterion.isOpenMap_quotientMk
    {r : ℕ∞ω} {s : Setoid X} {q : ℕ} (h : SatisfiesGodementCriterion I r s q) :
    IsOpenMap (Quotient.mk s) := by
  obtain ⟨-, -, -, C_R, -, -, hπ₂⟩ := h
  let _ := C_R
  intro U hU
  rw [isOpen_coinduced]
  change IsOpen (Quotient.mk s ⁻¹' (Quotient.mk s '' U))
  have hpre : Quotient.mk s ⁻¹' (Quotient.mk s '' U) =
      (fun p : setoidGraph s ↦ p.val.2) '' {p : setoidGraph s | p.val.1 ∈ U} := by
    ext y; simp only [mem_preimage, mem_image, Subtype.exists]
    exact ⟨fun ⟨x, hxU, hxy⟩ ↦ ⟨(x, y), (@Quotient.eq X s x y).1 hxy, hxU, rfl⟩,
      fun ⟨⟨x, y'⟩, hxy, hxU, hEq⟩ ↦ hEq ▸ ⟨x, hxU, (@Quotient.eq X s x y').2 hxy⟩⟩
  rw [hpre]
  exact hπ₂.isOpenMap_of_boundaryless _ (hU.preimage (continuous_fst.comp continuous_subtypeVal))

/-- Under Godement's criterion, `Quotient.mk s : X → Quotient s` is an open quotient map. -/
theorem SatisfiesGodementCriterion.isOpenQuotientMap_quotientMk
    {r : ℕ∞ω} {s : Setoid X} {q : ℕ} (h : SatisfiesGodementCriterion I r s q) :
    IsOpenQuotientMap (Quotient.mk s) :=
  ⟨Quotient.mk_surjective, continuous_quotient_mk', h.isOpenMap_quotientMk⟩

/-- Under Godement's criterion, `Quotient s` is Hausdorff (`T2Space`). -/
theorem SatisfiesGodementCriterion.t2Space_quotient
    {r : ℕ∞ω} {s : Setoid X} {q : ℕ} (h : SatisfiesGodementCriterion I r s q) :
    T2Space (Quotient s) := by
  rw [t2_iff_isClosed_diagonal]
  have hprod := h.isOpenQuotientMap_quotientMk.prodMap h.isOpenQuotientMap_quotientMk
  rw [← hprod.isQuotientMap.isClosed_preimage, ← setoidGraph_eq_preimage_diagonal]
  exact h.2.1

private structure LocalQuotientSliceData
    (I : ModelWithCorners ℝ E H) (r : ℕ∞ω) (s : Setoid X) (q : ℕ) (x₀ : X) where
  codChart : OpenPartialHomeomorph (Quotient s) (EuclideanSpace ℝ (Fin q))
  domChart : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin q) × godementFiber E q)
  slice : EuclideanSpace ℝ (Fin q) → X
  mem_domChart_source : x₀ ∈ domChart.source
  contMDiffOn_domChart :
    ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin q) × godementFiber E q) r domChart domChart.source
  contMDiffOn_domChart_symm :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin q) × godementFiber E q) I r domChart.symm
      domChart.target
  contMDiffOn_slice : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin q)) I r slice codChart.target
  codChart_source_eq : codChart.source = Quotient.mk s '' domChart.source
  codChart_symm_eq : ∀ w ∈ codChart.target, codChart.symm w = Quotient.mk s (slice w)
  codChart_mk_eq : ∀ x ∈ domChart.source, codChart (Quotient.mk s x) = (domChart x).1

private theorem contDiffOn_localQuotientSliceData_transition
    {r : ℕ∞ω} {s : Setoid X} {q : ℕ} {x₁ x₂ : X}
    (h : SatisfiesGodementCriterion I r s q)
    (D₁ : LocalQuotientSliceData I r s q x₁) (D₂ : LocalQuotientSliceData I r s q x₂) :
    ContDiffOn ℝ r (D₁.codChart.symm.trans D₂.codChart)
      (D₁.codChart.symm.trans D₂.codChart).source := by
  obtain ⟨-, -, -, C_R, -, hι, hπ₂⟩ := h
  let _ := C_R
  intro w₀ hw₀
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hw₀
  have hmk_s2 : Quotient.mk s (D₁.slice w₀) ∈ D₂.codChart.source :=
    D₁.codChart_symm_eq w₀ hw₀.1 ▸ hw₀.2
  rw [D₂.codChart_source_eq] at hmk_s2
  obtain ⟨x', hx'_s2, hmk_eq⟩ := hmk_s2
  let p' : setoidGraph s := ⟨(x', D₁.slice w₀), (@Quotient.eq X s _ _).1 hmk_eq⟩
  obtain ⟨W_sec, hW_sec_open, hσw₀_W, η, hη_pt, hη_smooth, hη_sec⟩ :=
    (hπ₂.isSubmersionAt p').exists_contMDiffOn_section
  let γ : EuclideanSpace ℝ (Fin q) → X := fun w ↦ (η (D₁.slice w)).val.1
  have hσ_at := D₁.contMDiffOn_slice.contMDiffAt (D₁.codChart.open_target.mem_nhds hw₀.1)
  have hη_at := hη_smooth.contMDiffAt (hW_sec_open.mem_nhds hσw₀_W)
  have hγ_at : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin q)) I r γ w₀ :=
    ((contMDiff_fst.comp hι.contMDiff).contMDiffAt.comp (D₁.slice w₀) hη_at).comp w₀ hσ_at
  have hγ_w₀ : γ w₀ = x' := by
    simp only [γ, show (p' : X × X).2 = D₁.slice w₀ from rfl] at *; rw [hη_pt]
  have hcd_at : ContDiffAt ℝ r (fun w ↦ (D₂.domChart (γ w)).1) w₀ :=
    contMDiffAt_iff_contDiffAt.1 <|
      ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin q)) _).contDiff.contMDiff.contMDiffAt.comp
        (γ w₀) (D₂.contMDiffOn_domChart.contMDiffAt
          (D₂.domChart.open_source.mem_nhds (hγ_w₀.symm ▸ hx'_s2)))).comp w₀ hγ_at
  have hev : (fun w ↦ (D₂.domChart (γ w)).1) =ᶠ[𝓝 w₀] D₁.codChart.symm.trans D₂.codChart := by
    filter_upwards [D₁.codChart.open_target.mem_nhds hw₀.1,
      hσ_at.continuousAt.preimage_mem_nhds (hW_sec_open.mem_nhds hσw₀_W),
      hγ_at.continuousAt.preimage_mem_nhds
        (D₂.domChart.open_source.mem_nhds (hγ_w₀.symm ▸ hx'_s2))] with w hw1 hw2 hw3
    have hmk_w : Quotient.mk s (γ w) = Quotient.mk s (D₁.slice w) :=
      (@Quotient.eq X s _ _).2 (hη_sec (D₁.slice w) hw2 ▸ (η (D₁.slice w)).property)
    simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply, D₁.codChart_symm_eq w hw1,
      ← hmk_w, D₂.codChart_mk_eq (γ w) hw3]
  exact (hcd_at.congr_of_eventuallyEq hev.symm).contDiffWithinAt

variable [FiniteDimensional ℝ E] [I.Boundaryless]

private theorem exists_localQuotientSliceData
    {r : ℕ∞ω} [IsManifold I r X] (hr : 1 ≤ r) {s : Setoid X} {q : ℕ}
    (h : SatisfiesGodementCriterion I r s q) (x₀ : X) :
    Nonempty (LocalQuotientSliceData I r s q x₀) := by
  classical
  have hr0 : r ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hr
  have hπ_open : IsOpenMap (Quotient.mk s) := h.isOpenMap_quotientMk
  obtain ⟨hq, -, -, C_R, hM_R, hι, hπ₂⟩ := h; let _ := C_R
  let d_R := 2 * Module.finrank ℝ E - q
  let K_fib := godementFiber E q
  let R := setoidGraph s
  let p₀ : R := ⟨(x₀, x₀), s.refl x₀⟩
  let δ : X → R := fun x ↦ ⟨(x, x), s.refl x⟩
  have hδ : ContMDiff I 𝓘(ℝ, Fin d_R → ℝ) r δ :=
    hι.contMDiff_iff_comp.2 (contMDiff_id.prodMk contMDiff_id)
  have hsub : IsSubmersionAtOfComplement K_fib 𝓘(ℝ, Fin d_R → ℝ) I r (fun p : R ↦ p.val.2) p₀ :=
    (hπ₂.contMDiff.isSubmersionOfComplement_of_surjective_mfderiv hr
      (hπ₂.surjective_mfderiv hr0)).isSubmersionAt p₀
  let φ₀ : OpenPartialHomeomorph R (E × K_fib) :=
    hsub.domChart.transHomeomorph hsub.equiv.toHomeomorph
  let ψ : OpenPartialHomeomorph X E := hsub.codChart.transHomeomorph I.toHomeomorph
  have hψ_tgt : ψ.target = (hsub.codChart.extend I).target := by
    ext u; simp only [ψ, OpenPartialHomeomorph.transHomeomorph_target,
      OpenPartialHomeomorph.extend_target, ModelWithCorners.Boundaryless.range_eq_univ,
      inter_univ, mem_preimage]; rfl
  have hψ_smooth : ContMDiffOn I 𝓘(ℝ, E) r ψ ψ.source :=
    hsub.codChart.contMDiffOn_extend hsub.codChart_mem_maximalAtlas
  have hψ_symm_smooth : ContMDiffOn 𝓘(ℝ, E) I r ψ.symm ψ.target := by
    rw [show (⇑ψ.symm : E → X) = (hsub.codChart.extend I).symm from rfl, hψ_tgt,
      OpenPartialHomeomorph.extend_target']
    exact contMDiffOn_extend_symm hsub.codChart_mem_maximalAtlas
  have hφ₀_smooth : ContMDiffOn 𝓘(ℝ, Fin d_R → ℝ) 𝓘(ℝ, E × K_fib) r φ₀ φ₀.source := by
    rw [show (⇑φ₀ : R → E × K_fib) = hsub.equiv ∘ hsub.domChart from funext fun _ ↦ rfl,
      show φ₀.source = hsub.domChart.source from rfl]
    exact hsub.equiv.contDiff.contMDiff.comp_contMDiffOn
      (contMDiffOn_of_mem_maximalAtlas hsub.domChart_mem_maximalAtlas)
  have hφ₀_symm_smooth : ContMDiffOn 𝓘(ℝ, E × K_fib) 𝓘(ℝ, Fin d_R → ℝ) r φ₀.symm φ₀.target := by
    rw [show (⇑φ₀.symm : E × K_fib → R) = hsub.domChart.symm ∘ hsub.equiv.symm from
      funext fun _ ↦ rfl]
    refine (contMDiffOn_symm_of_mem_maximalAtlas hsub.domChart_mem_maximalAtlas).comp
      hsub.equiv.symm.contDiff.contMDiff.contMDiffOn fun w hw ↦ ?_
    simpa only [φ₀, OpenPartialHomeomorph.transHomeomorph_target, mem_preimage,
      ContinuousLinearEquiv.coe_symm_toHomeomorph] using hw
  have hx₀_ψ : x₀ ∈ ψ.source := hsub.mem_codChart_source
  let φ₁ : OpenPartialHomeomorph R (E × K_fib) :=
    φ₀.restrOpen ((fun p : R ↦ p.val.1) ⁻¹' ψ.source)
      (ψ.open_source.preimage (continuous_fst.comp continuous_subtypeVal))
  have hp₀_φ₁ : p₀ ∈ φ₁.source := ⟨hsub.mem_domChart_source, hx₀_ψ⟩
  have hφ₁_fst : ∀ p ∈ φ₁.source, ψ p.val.2 = (φ₁ p).1 := fun p hp ↦
    (hsub.codChart_extend_apply hp.1).trans (hsub.projection_apply _)
  have hφ₁_u_tgt : ∀ ut ∈ φ₁.target, ut.1 ∈ ψ.target := fun ut hut ↦ by
    have hp := φ₁.map_target hut
    have heq := hφ₁_fst (φ₁.symm ut) hp; rw [φ₁.right_inv hut] at heq
    exact heq ▸ ψ.map_source (hsub.source_subset_preimage_source hp.1)
  have hφ₁_snd_symm : ∀ ut ∈ φ₁.target, (φ₁.symm ut).val.2 = ψ.symm ut.1 := fun ut hut ↦ by
    have hp := φ₁.map_target hut
    have heq := hφ₁_fst (φ₁.symm ut) hp; rw [φ₁.right_inv hut] at heq
    rw [← heq, ψ.left_inv (hsub.source_subset_preimage_source hp.1)]
  let u₀ : E := ψ x₀
  let t₀ : K_fib := (φ₁ p₀).2
  have hφ₁_p₀ : φ₁ p₀ = (u₀, t₀) := Prod.ext (hφ₁_fst p₀ hp₀_φ₁).symm rfl
  have hut₀_tgt : (u₀, t₀) ∈ φ₁.target := hφ₁_p₀ ▸ φ₁.map_source hp₀_φ₁
  let Φ : E × K_fib → E := fun ut ↦ ψ (φ₁.symm ut).val.1
  have hφ₁_smooth : ContMDiffOn 𝓘(ℝ, Fin d_R → ℝ) 𝓘(ℝ, E × K_fib) r φ₁ φ₁.source :=
    hφ₀_smooth.mono fun _ hp ↦ hp.1
  have hφ₁_symm_smooth : ContMDiffOn 𝓘(ℝ, E × K_fib) 𝓘(ℝ, Fin d_R → ℝ) r φ₁.symm φ₁.target :=
    hφ₀_symm_smooth.mono fun w hw ↦ by
      change w ∈ (φ₀.restrOpen _ _).toPartialEquiv.target at hw
      rw [OpenPartialHomeomorph.restrOpen_toPartialEquiv, PartialEquiv.restr_target] at hw
      exact hw.1
  have hΦ_cd : ContDiffOn ℝ r Φ φ₁.target :=
    contMDiffOn_iff_contDiffOn.1 <| hψ_smooth.comp
      ((contMDiff_fst.comp hι.contMDiff).comp_contMDiffOn hφ₁_symm_smooth)
      fun ut hut ↦ (φ₁.map_target hut).2
  have hΦ_pt : Φ (u₀, t₀) = u₀ := by simp only [Φ, ← hφ₁_p₀, φ₁.left_inv hp₀_φ₁, p₀, u₀]
  have hΦ_rel : ∀ ut ∈ φ₁.target, s.r (ψ.symm (Φ ut)) (ψ.symm ut.1) := fun ut hut ↦ by
    rw [ψ.left_inv (φ₁.map_target hut).2, ← hφ₁_snd_symm ut hut]; exact (φ₁.symm ut).property
  let U_diag : Set E := ψ.target ∩ ψ.symm ⁻¹' (δ ⁻¹' φ₁.source)
  have hU_diag_open : IsOpen U_diag :=
    ψ.continuousOn_symm.isOpen_inter_preimage ψ.open_target (φ₁.open_source.preimage hδ.continuous)
  have hu₀_diag : u₀ ∈ U_diag :=
    ⟨ψ.map_source hx₀_ψ, by simpa only [mem_preimage, u₀, ψ.left_inv hx₀_ψ] using hp₀_φ₁⟩
  let τ : E → K_fib := fun u ↦ (φ₁ (δ (ψ.symm u))).2
  have hτ_cd : ContDiffOn ℝ r τ U_diag := contMDiffOn_iff_contDiffOn.1 <|
    (ContinuousLinearMap.snd ℝ E K_fib).contDiff.contMDiff.comp_contMDiffOn
      (hφ₁_smooth.comp (hδ.comp_contMDiffOn (hψ_symm_smooth.mono inter_subset_left))
        fun _ hu ↦ hu.2)
  have hτ_u₀ : τ u₀ = t₀ := by simp only [τ, u₀, ψ.left_inv hx₀_ψ, δ, p₀, t₀]
  have hτ_mem_and_eq : ∀ u ∈ U_diag, (u, τ u) ∈ φ₁.target ∧ Φ (u, τ u) = u := fun u hu ↦ by
    have hq_eq : φ₁ (δ (ψ.symm u)) = (u, τ u) :=
      Prod.ext ((hφ₁_fst _ hu.2).symm.trans (ψ.right_inv hu.1)) rfl
    exact ⟨hq_eq ▸ φ₁.map_source hu.2,
      by simp only [Φ, ← hq_eq, φ₁.left_inv hu.2, δ, ψ.right_inv hu.1]⟩
  have hΦ_diff : DifferentiableAt ℝ Φ (u₀, t₀) :=
    (hΦ_cd.contDiffAt (φ₁.open_target.mem_nhds hut₀_tgt)).differentiableAt hr0
  let DΦ : E × K_fib →L[ℝ] E := fderiv ℝ Φ (u₀, t₀)
  let A_u : E →L[ℝ] E := DΦ.comp (.inl ℝ E K_fib)
  let A_t : K_fib →L[ℝ] E := DΦ.comp (.inr ℝ E K_fib)
  have hAt_inj : Injective A_t := by
    let ι_t : K_fib → E × K_fib := fun t ↦ (u₀, t)
    have hι_t_fd : HasFDerivAt ι_t (.inr ℝ E K_fib) t₀ :=
      (hasFDerivAt_const u₀ t₀).prodMk (hasFDerivAt_id t₀)
    let α : K_fib → R := φ₁.symm ∘ ι_t
    have hSt : ι_t ⁻¹' φ₁.target ∈ 𝓝 t₀ :=
      (φ₁.open_target.preimage (continuous_const.prodMk continuous_id)).mem_nhds hut₀_tgt
    have hα_pt : α t₀ = p₀ := by
      simp only [α, Function.comp_apply, ι_t, ← hφ₁_p₀, φ₁.left_inv hp₀_φ₁]
    have hα_mdiff : MDifferentiableAt 𝓘(ℝ, K_fib) 𝓘(ℝ, Fin d_R → ℝ) α t₀ :=
      ((hφ₁_symm_smooth.contMDiffAt (φ₁.open_target.mem_nhds hut₀_tgt)).mdifferentiableAt hr0).comp
        t₀ hι_t_fd.hasMFDerivAt.mdifferentiableAt
    have hφα_eq : φ₁ ∘ α =ᶠ[𝓝 t₀] ι_t := by filter_upwards [hSt] with t ht using φ₁.right_inv ht
    have hα_inj : Injective (mfderiv 𝓘(ℝ, K_fib) 𝓘(ℝ, Fin d_R → ℝ) α t₀) := by
      intro v₁ v₂ hv
      have hφ₁_md := (hφ₁_smooth.contMDiffAt (φ₁.open_source.mem_nhds hp₀_φ₁)).mdifferentiableAt hr0
      have hcomp : (mfderiv 𝓘(ℝ, Fin d_R → ℝ) 𝓘(ℝ, E × K_fib) φ₁ p₀).comp
          (mfderiv 𝓘(ℝ, K_fib) 𝓘(ℝ, Fin d_R → ℝ) α t₀) = .inr ℝ E K_fib := by
        rw [← hα_pt, ← mfderiv_comp t₀ (hα_pt ▸ hφ₁_md) hα_mdiff, hφα_eq.mfderiv_eq]
        exact hι_t_fd.hasMFDerivAt.mfderiv
      have h1 := congrArg (mfderiv 𝓘(ℝ, Fin d_R → ℝ) 𝓘(ℝ, E × K_fib) φ₁ p₀) hv
      change ((mfderiv _ _ φ₁ p₀).comp (mfderiv _ _ α t₀)) v₁ =
        ((mfderiv _ _ φ₁ p₀).comp (mfderiv _ _ α t₀)) v₂ at h1
      rw [hcomp] at h1; exact (Prod.mk.inj h1).2
    have hι_inj : Injective (mfderiv 𝓘(ℝ, Fin d_R → ℝ) (I.prod I) (Subtype.val : R → X × X) p₀) :=
      (hι.contMDiff.contMDiffOn.isImmersionAt_iff_injective_mfderiv isOpen_univ (mem_univ p₀) hr).1
        (TauCeti.isImmersion_iff_forall_isImmersionAt.1 hι.isImmersion p₀)
    let Ψ₂ : X × X → E × E := fun q ↦ (ψ q.1, ψ q.2)
    have h1_ψ := (hψ_smooth.contMDiffAt (ψ.open_source.mem_nhds hx₀_ψ)).mdifferentiableAt hr0
    have hΨ₂_md : MDifferentiableAt (I.prod I) 𝓘(ℝ, E × E) Ψ₂ (x₀, x₀) :=
      (h1_ψ.comp (x₀, x₀) mdifferentiableAt_fst).prodMk_space
        (h1_ψ.comp (x₀, x₀) mdifferentiableAt_snd)
    have hΨ₂_inv_inj : Injective (mfderiv (I.prod I) 𝓘(ℝ, E × E) Ψ₂ (x₀, x₀)) := by
      let Ψ₂s : E × E → X × X := fun w ↦ (ψ.symm w.1, ψ.symm w.2)
      have h1s := (hψ_symm_smooth.contMDiffAt
        (ψ.open_target.mem_nhds (ψ.map_source hx₀_ψ))).mdifferentiableAt hr0
      have hΨ₂s_md : MDifferentiableAt 𝓘(ℝ, E × E) (I.prod I) Ψ₂s (u₀, u₀) :=
        (h1s.comp (u₀, u₀) (ContinuousLinearMap.fst ℝ E E).mdifferentiableAt).prodMk
          (h1s.comp (u₀, u₀) (ContinuousLinearMap.snd ℝ E E).mdifferentiableAt)
      have hl : Ψ₂s ∘ Ψ₂ =ᶠ[𝓝 (x₀, x₀)] id := by
        filter_upwards [(ψ.open_source.prod ψ.open_source).mem_nhds ⟨hx₀_ψ, hx₀_ψ⟩] with q hq
        exact Prod.ext (ψ.left_inv hq.1) (ψ.left_inv hq.2)
      have hΨ₂_pt : Ψ₂ (x₀, x₀) = (u₀, u₀) := rfl
      have hcomp : (mfderiv 𝓘(ℝ, E × E) (I.prod I) Ψ₂s (Ψ₂ (x₀, x₀))).comp
          (mfderiv (I.prod I) 𝓘(ℝ, E × E) Ψ₂ (x₀, x₀)) =
          (tangentSpaceCast (I.prod I) (x₀, x₀) ((Ψ₂s ∘ Ψ₂) (x₀, x₀))).toContinuousLinearMap := by
        rw [← mfderiv_comp (x₀, x₀) (hΨ₂_pt.symm ▸ hΨ₂s_md) hΨ₂_md, hl.mfderiv_eq, mfderiv_id,
          ContinuousLinearMap.comp_id]; rfl
      exact Injective.of_comp (f := mfderiv 𝓘(ℝ, E × E) (I.prod I) Ψ₂s (Ψ₂ (x₀, x₀)))
        (by change Injective ((mfderiv _ _ Ψ₂s _).comp (mfderiv _ _ Ψ₂ _))
            rw [hcomp]; exact (tangentSpaceCast _ _ _).injective)
    have htot_inj : Injective (mfderiv 𝓘(ℝ, K_fib) 𝓘(ℝ, E × E)
        (Ψ₂ ∘ (Subtype.val : R → X × X) ∘ α) t₀) := by
      change Injective (mfderiv 𝓘(ℝ, K_fib) 𝓘(ℝ, E × E)
        ((Ψ₂ ∘ (Subtype.val : R → X × X)) ∘ α) t₀)
      have h1 := mfderiv_comp t₀ (hα_pt ▸ hΨ₂_md.comp p₀ ((hι.contMDiff p₀).mdifferentiableAt hr0))
        hα_mdiff
      have h2 := mfderiv_comp p₀ hΨ₂_md ((hι.contMDiff p₀).mdifferentiableAt hr0)
      rw [h1, show α t₀ = p₀ from hα_pt, h2]
      exact (hΨ₂_inv_inj.comp hι_inj).comp hα_inj
    have htot_eq : Ψ₂ ∘ (Subtype.val : R → X × X) ∘ α =ᶠ[𝓝 t₀] fun t ↦ ((Φ ∘ ι_t) t, u₀) := by
      filter_upwards [hSt] with t ht
      refine Prod.ext rfl ?_; change ψ (φ₁.symm (u₀, t)).val.2 = u₀
      rw [hφ₁_snd_symm (u₀, t) ht, ψ.right_inv (ψ.map_source hx₀_ψ)]
    have htot_mfd : HasMFDerivAt 𝓘(ℝ, K_fib) 𝓘(ℝ, E × E) (fun t ↦ ((Φ ∘ ι_t) t, u₀)) t₀
        (A_t.prod 0) :=
      ((hΦ_diff.hasFDerivAt.comp t₀ hι_t_fd).prodMk (hasFDerivAt_const u₀ t₀)).hasMFDerivAt
    rw [htot_eq.mfderiv_eq, htot_mfd.mfderiv] at htot_inj
    exact fun _ _ hv ↦ htot_inj (Prod.ext hv rfl)
  have hτ_diff : DifferentiableAt ℝ τ u₀ :=
    (hτ_cd.contDiffAt (hU_diag_open.mem_nhds hu₀_diag)).differentiableAt hr0
  have hAu_eq : ∀ du : E, A_u du + A_t (fderiv ℝ τ u₀ du) = du := by
    let γ_d : E → E × K_fib := fun u ↦ (u, τ u)
    have hγ_fd : HasFDerivAt γ_d ((ContinuousLinearMap.id ℝ E).prod (fderiv ℝ τ u₀)) u₀ :=
      (hasFDerivAt_id u₀).prodMk hτ_diff.hasFDerivAt
    have hpt_γ : γ_d u₀ = (u₀, t₀) := Prod.ext rfl hτ_u₀
    have hΦ_at_γ : HasFDerivAt Φ DΦ (γ_d u₀) := hpt_γ ▸ hΦ_diff.hasFDerivAt
    have hid_eq : Φ ∘ γ_d =ᶠ[𝓝 u₀] id := by
      filter_upwards [hU_diag_open.mem_nhds hu₀_diag] with u hu using (hτ_mem_and_eq u hu).2
    have huniq := (hΦ_at_γ.comp u₀ hγ_fd).unique (hid_eq.symm.hasFDerivAt_iff.1 (hasFDerivAt_id u₀))
    intro du
    have hdu := DFunLike.congr_fun huniq du
    have hsplit : ((ContinuousLinearMap.id ℝ E).prod (fderiv ℝ τ u₀)) du =
        ContinuousLinearMap.inl ℝ E K_fib du +
          ContinuousLinearMap.inr ℝ E K_fib (fderiv ℝ τ u₀ du) := Prod.ext (by simp) (by simp)
    simpa only [ContinuousLinearMap.comp_apply, hsplit, map_add, ContinuousLinearMap.id_apply,
      A_u, A_t] using hdu
  let V : Submodule ℝ E := LinearMap.range A_t.toLinearMap
  obtain ⟨W, hVW⟩ := V.exists_isCompl
  have hfin_K : Module.finrank ℝ K_fib = Module.finrank ℝ E - q := by
    simp only [K_fib, godementFiber, Module.finrank_fin_fun]; omega
  have hfin_W : Module.finrank ℝ W = q := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hVW
    have hfin_V : Module.finrank ℝ V = Module.finrank ℝ E - q := by
      rw [LinearMap.finrank_range_of_inj hAt_inj, hfin_K]
    omega
  let eW : EuclideanSpace ℝ (Fin q) ≃L[ℝ] W :=
    (LinearEquiv.ofFinrankEq (EuclideanSpace ℝ (Fin q)) W
      (by rw [finrank_euclideanSpace_fin, hfin_W])).toContinuousLinearEquiv
  let eW_clm : EuclideanSpace ℝ (Fin q) →L[ℝ] E := W.subtypeL.comp eW.toContinuousLinearMap
  let ι_W : EuclideanSpace ℝ (Fin q) × K_fib → E × K_fib := fun wt ↦ (u₀ + eW_clm wt.1, wt.2)
  have hι_W_cd : ContDiff ℝ r ι_W :=
    (contDiff_const.add (eW_clm.contDiff.comp contDiff_fst)).prodMk contDiff_snd
  let Ω₀ : Set (EuclideanSpace ℝ (Fin q) × K_fib) := ι_W ⁻¹' φ₁.target
  have hΩ₀_open : IsOpen Ω₀ := φ₁.open_target.preimage hι_W_cd.continuous
  have h0t₀_Ω₀ : (0, t₀) ∈ Ω₀ := by
    simpa only [Ω₀, mem_preimage, ι_W, map_zero, add_zero] using hut₀_tgt
  let Θ : EuclideanSpace ℝ (Fin q) × K_fib → E := Φ ∘ ι_W
  have hΘ_cd : ContDiffOn ℝ r Θ Ω₀ := hΦ_cd.comp hι_W_cd.contDiffOn fun _ h ↦ h
  have hι_W_fd : HasFDerivAt ι_W (eW_clm.prodMap (ContinuousLinearMap.id ℝ K_fib)) (0, t₀) := by
    have h0 := (hasFDerivAt_const (u₀, (0 : K_fib)) (0, t₀)).add
      (eW_clm.prodMap (ContinuousLinearMap.id ℝ K_fib)).hasFDerivAt
    rw [zero_add] at h0
    exact h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun wt ↦
      Prod.ext rfl (zero_add wt.2).symm)
  let L_Θ : EuclideanSpace ℝ (Fin q) × K_fib →L[ℝ] E :=
    DΦ.comp (eW_clm.prodMap (ContinuousLinearMap.id ℝ K_fib))
  have hΦ_at_0 : HasFDerivAt Φ DΦ (ι_W (0, t₀)) := by
    rw [show ι_W (0, t₀) = (u₀, t₀) by simp [ι_W]]; exact hΦ_diff.hasFDerivAt
  have hΘ_fd : HasFDerivAt Θ L_Θ (0, t₀) := hΦ_at_0.comp (0, t₀) hι_W_fd
  have hL_Θ_inj : Injective L_Θ := by
    change Injective L_Θ.toLinearMap
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; rintro ⟨dw, dt⟩ hker
    change DΦ (eW_clm dw, dt) = 0 at hker
    have hsplit : (eW_clm dw, dt) =
        ContinuousLinearMap.inl ℝ E K_fib (eW_clm dw) +
          ContinuousLinearMap.inr ℝ E K_fib dt := Prod.ext (by simp) (by simp)
    rw [hsplit, map_add] at hker; change A_u (eW_clm dw) + A_t dt = 0 at hker
    have hrel := hAu_eq (eW_clm dw)
    have hinV : eW_clm dw ∈ V := ⟨fderiv ℝ τ u₀ (eW_clm dw) - dt, by
      change A_t (fderiv ℝ τ u₀ (eW_clm dw) - dt) = eW_clm dw; rw [map_sub]
      calc A_t (fderiv ℝ τ u₀ (eW_clm dw)) - A_t dt
          = (A_u (eW_clm dw) + A_t (fderiv ℝ τ u₀ (eW_clm dw))) -
              (A_u (eW_clm dw) + A_t dt) := by abel
        _ = eW_clm dw := by rw [hrel, hker, sub_zero]⟩
    have hdw0_E : eW_clm dw = 0 :=
        Submodule.mem_bot ℝ |>.1 (hVW.disjoint.le_bot ⟨hinV, (eW dw).property⟩)
    have hdw0 : dw = 0 := (map_eq_zero_iff eW eW.injective).1 (Subtype.ext hdw0_E)
    subst hdw0; simp only [map_zero, zero_add] at hker
    exact Prod.ext rfl (hAt_inj (hker.trans (map_zero A_t).symm))
  have hdim_dom : Module.finrank ℝ (EuclideanSpace ℝ (Fin q) × K_fib) = Module.finrank ℝ E := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, hfin_K]; omega
  let e_Θ : (EuclideanSpace ℝ (Fin q) × K_fib) ≃L[ℝ] E :=
    (LinearEquiv.ofBijective L_Θ.toLinearMap
      ⟨hL_Θ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_dom).1
        hL_Θ_inj⟩).toContinuousLinearEquiv
  obtain ⟨Θ_oph, hΘ_coe, h0t₀_src, hsrc_sub_Ω₀, hΘ_symm_cd⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hΘ_cd hΩ₀_open h0t₀_Ω₀ hr
      (by rw [hΘ_fd.fderiv]; rfl : (e_Θ : _ →L[ℝ] E) = fderiv ℝ Θ (0, t₀))
  obtain ⟨B₀, T₀, hB₀_open, hT₀_open, h0_B₀, ht₀_T₀, hprod_sub_src⟩ :=
    isOpen_prod_iff.1 Θ_oph.open_source 0 t₀ h0t₀_src
  let O'_R : Set R := φ₁.source ∩ φ₁ ⁻¹' (Set.univ ×ˢ T₀)
  obtain ⟨O'_XX, hO'_XX_open, hO'_XX_pre⟩ := isOpen_induced_iff.1
    (φ₁.continuousOn.isOpen_inter_preimage φ₁.open_source (isOpen_univ.prod hT₀_open) : IsOpen O'_R)
  have hx₀x₀_O' : (x₀, x₀) ∈ O'_XX :=
    show (p₀ : X × X) ∈ O'_XX from mem_preimage.1 (hO'_XX_pre ▸ ⟨hp₀_φ₁, ⟨mem_univ _, ht₀_T₀⟩⟩)
  let σ : EuclideanSpace ℝ (Fin q) → X := fun w ↦ ψ.symm (u₀ + eW_clm w)
  have hσ_u_tgt : ∀ w ∈ B₀, u₀ + eW_clm w ∈ ψ.target := fun w hw ↦
    hφ₁_u_tgt (u₀ + eW_clm w, t₀)
      (mem_preimage.1 (hsrc_sub_Ω₀ (hprod_sub_src (show (w, t₀) ∈ B₀ ×ˢ T₀ from ⟨hw, ht₀_T₀⟩))))
  have hσ_smooth_B₀ : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin q)) I r σ B₀ :=
    hψ_symm_smooth.comp (contDiff_const.add eW_clm.contDiff).contMDiff.contMDiffOn hσ_u_tgt
  have hσ_0 : σ 0 = x₀ := by simp only [σ, map_zero, add_zero, u₀, ψ.left_inv hx₀_ψ]
  have hσ_contAt : ContinuousAt σ 0 :=
    hσ_smooth_B₀.continuousOn.continuousAt (hB₀_open.mem_nhds h0_B₀)
  have hS₁ : {w ∈ B₀ | u₀ + eW_clm w ∈ U_diag ∧ τ (u₀ + eW_clm w) ∈ T₀} ∈
      𝓝 (0 : EuclideanSpace ℝ (Fin q)) := by
    have hu_cont : ContinuousAt (fun w ↦ u₀ + eW_clm w) 0 :=
      (continuous_const.add eW_clm.continuous).continuousAt
    have hu0 : (fun w : EuclideanSpace ℝ (Fin q) ↦ u₀ + eW_clm w) 0 = u₀ := by simp
    have hτ_contAt : ContinuousAt τ u₀ :=
      hτ_cd.continuousOn.continuousAt (hU_diag_open.mem_nhds hu₀_diag)
    filter_upwards [hB₀_open.mem_nhds h0_B₀,
      hu_cont.preimage_mem_nhds (hu0 ▸ hU_diag_open.mem_nhds hu₀_diag),
      hu_cont.preimage_mem_nhds
        (hu0 ▸ hτ_contAt.preimage_mem_nhds (hτ_u₀ ▸ hT₀_open.mem_nhds ht₀_T₀))]
      with w hwB hw1 hw2 using ⟨hwB, hw1, hw2⟩
  let pt00 : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q) := (0, 0)
  let σ₂ : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q) → X × X := fun ww ↦ (σ ww.1, σ ww.2)
  have hσ₂_contAt : ContinuousAt σ₂ pt00 :=
    (hσ_contAt.comp_of_eq continuous_fst.continuousAt rfl).prodMk
      (hσ_contAt.comp_of_eq continuous_snd.continuousAt rfl)
  have hS₂_prod : σ₂ ⁻¹' O'_XX ∈ 𝓝 pt00 := hσ₂_contAt.preimage_mem_nhds (by
    change O'_XX ∈ 𝓝 (σ 0, σ 0); rw [hσ_0]; exact hO'_XX_open.mem_nhds hx₀x₀_O')
  rw [nhds_prod_eq, Filter.mem_prod_self_iff] at hS₂_prod
  obtain ⟨S₂, hS₂_nhds, hS₂_sub⟩ := hS₂_prod
  obtain ⟨B₁, hB₁_sub, hB₁_open, h0_B₁⟩ := mem_nhds_iff.1 (Filter.inter_mem hS₁ hS₂_nhds)
  have hB₁_B₀ : B₁ ⊆ B₀ := fun w hw ↦ (hB₁_sub hw).1.1
  have hB₁_inj : InjOn (Quotient.mk s ∘ σ) B₁ := by
    intro w₁ hw₁ w₂ hw₂ hmk_eq
    let p_rel : R := ⟨(σ w₁, σ w₂), (@Quotient.eq X s _ _).1 hmk_eq⟩
    have hp_O' : p_rel ∈ O'_R := by
      have hp_XX : σ₂ (w₁, w₂) ∈ O'_XX := hS₂_sub ⟨(hB₁_sub hw₁).2, (hB₁_sub hw₂).2⟩
      change p_rel ∈ Subtype.val ⁻¹' O'_XX at hp_XX; rwa [hO'_XX_pre] at hp_XX
    let t_rel : K_fib := (φ₁ p_rel).2
    have hφ₁_prel : φ₁ p_rel = (u₀ + eW_clm w₂, t_rel) :=
      Prod.ext ((hφ₁_fst p_rel hp_O'.1).symm.trans (ψ.right_inv (hσ_u_tgt w₂ (hB₁_B₀ hw₂)))) rfl
    have hΘ_w₂ : Θ_oph (w₂, t_rel) = u₀ + eW_clm w₁ := by
      rw [hΘ_coe]; change ψ (φ₁.symm (u₀ + eW_clm w₂, t_rel)).val.1 = u₀ + eW_clm w₁
      rw [← hφ₁_prel, φ₁.left_inv hp_O'.1]; exact ψ.right_inv (hσ_u_tgt w₁ (hB₁_B₀ hw₁))
    have hΘ_w₁ : Θ_oph (w₁, τ (u₀ + eW_clm w₁)) = u₀ + eW_clm w₁ := by
      rw [hΘ_coe]; exact (hτ_mem_and_eq _ (hB₁_sub hw₁).1.2.1).2
    exact (Prod.mk.inj (Θ_oph.injOn (hprod_sub_src ⟨hB₁_B₀ hw₂, hp_O'.2.2⟩)
      (hprod_sub_src ⟨hB₁_B₀ hw₁, (hB₁_sub hw₁).1.2.2⟩) (hΘ_w₂.trans hΘ_w₁.symm))).1.symm
  let Θ₁ := Θ_oph.restrOpen (B₁ ×ˢ T₀) (hB₁_open.prod hT₀_open)
  have hΘ₁_src : Θ₁.source = B₁ ×ˢ T₀ :=
    inter_eq_right.2 (Subset.trans (prod_mono hB₁_B₀ Subset.rfl) hprod_sub_src)
  have hΘ₁_tgt_sub_ψ : Θ₁.target ⊆ ψ.target := fun v hv ↦ by
    have hwt : Θ₁.symm v ∈ B₁ ×ˢ T₀ := hΘ₁_src ▸ Θ₁.map_target hv
    have hwt_tgt : ι_W (Θ₁.symm v) ∈ φ₁.target :=
      mem_preimage.1 (hsrc_sub_Ω₀ (hprod_sub_src ⟨hB₁_B₀ hwt.1, hwt.2⟩))
    rw [← Θ₁.right_inv hv]; change Θ_oph (Θ₁.symm v) ∈ ψ.target; rw [hΘ_coe]
    exact ψ.map_source (φ₁.map_target hwt_tgt).2
  let χ_X : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin q) × K_fib) := ψ.trans Θ₁.symm
  have hχ_tgt : χ_X.target = B₁ ×ˢ T₀ := by
    rw [OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target,
      OpenPartialHomeomorph.symm_symm, hΘ₁_src, inter_eq_left]
    exact fun wt hwt ↦ hΘ₁_tgt_sub_ψ (Θ₁.map_source (hΘ₁_src ▸ hwt))
  have hx₀_χ : x₀ ∈ χ_X.source := ⟨hx₀_ψ, by
    change ψ x₀ ∈ Θ₁.target
    have hval : Θ₁ (0, t₀) = ψ x₀ := by
      change Θ_oph (0, t₀) = u₀
      rw [hΘ_coe]; simpa only [Θ, Function.comp_apply, ι_W, map_zero, add_zero] using hΦ_pt
    rw [← hval]; exact Θ₁.map_source (hΘ₁_src ▸ ⟨h0_B₁, ht₀_T₀⟩)⟩
  have hχ_smooth : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin q) × K_fib) r χ_X χ_X.source := by
    have hΘ₁_symm_cd : ContDiffOn ℝ r Θ₁.symm Θ₁.target := hΘ_symm_cd.mono fun v hv ↦ by
      change v ∈ (Θ_oph.restrOpen _ _).toPartialEquiv.target at hv
      rw [OpenPartialHomeomorph.restrOpen_toPartialEquiv, PartialEquiv.restr_target] at hv
      exact hv.1
    exact (contMDiffOn_iff_contDiffOn.2 hΘ₁_symm_cd).comp
      (hψ_smooth.mono inter_subset_left) fun _ hx ↦ hx.2
  have hχ_symm_smooth :
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin q) × K_fib) I r χ_X.symm χ_X.target := by
    have hΘ₁_cd : ContDiffOn ℝ r Θ₁ Θ₁.source :=
      (hΘ_coe.symm ▸ hΘ_cd).mono (hΘ₁_src ▸ Subset.trans (prod_mono hB₁_B₀ Subset.rfl)
        (Subset.trans hprod_sub_src hsrc_sub_Ω₀))
    exact hψ_symm_smooth.comp (contMDiffOn_iff_contDiffOn.2 (hχ_tgt ▸ hΘ₁_src ▸ hΘ₁_cd))
      fun wt hwt ↦ hΘ₁_tgt_sub_ψ (Θ₁.map_source (hΘ₁_src ▸ hχ_tgt ▸ hwt))
  have hσ_mem_χ_and_apply : ∀ w ∈ B₁, σ w ∈ χ_X.source ∧
      χ_X (σ w) = (w, τ (u₀ + eW_clm w)) := fun w hw ↦ by
    have hwt_src : (w, τ (u₀ + eW_clm w)) ∈ Θ₁.source := hΘ₁_src ▸ ⟨hw, (hB₁_sub hw).1.2.2⟩
    have hΘ₁_eq : Θ₁ (w, τ (u₀ + eW_clm w)) = u₀ + eW_clm w := by
      change Θ_oph (w, τ (u₀ + eW_clm w)) = u₀ + eW_clm w
      rw [hΘ_coe]; exact (hτ_mem_and_eq _ (hB₁_sub hw).1.2.1).2
    have hψσ : ψ (σ w) = u₀ + eW_clm w := ψ.right_inv (hσ_u_tgt w (hB₁_B₀ hw))
    refine ⟨⟨ψ.map_target (hσ_u_tgt w (hB₁_B₀ hw)), by
      change ψ (σ w) ∈ Θ₁.target; rw [hψσ, ← hΘ₁_eq]; exact Θ₁.map_source hwt_src⟩, ?_⟩
    change Θ₁.symm (ψ (σ w)) = (w, τ (u₀ + eW_clm w))
    exact (congrArg Θ₁.symm (hψσ.trans hΘ₁_eq.symm)).trans (Θ₁.left_inv hwt_src)
  have hχ_rel : ∀ x ∈ χ_X.source, Quotient.mk s x = Quotient.mk s (σ (χ_X x).1) := fun x hx ↦ by
    let wt := χ_X x
    have hwt_B₁T₀ : wt ∈ B₁ ×ˢ T₀ := hχ_tgt ▸ χ_X.map_source hx
    have hwt_tgt : ι_W wt ∈ φ₁.target :=
      mem_preimage.1 (hsrc_sub_Ω₀ (hprod_sub_src ⟨hB₁_B₀ hwt_B₁T₀.1, hwt_B₁T₀.2⟩))
    have hx2 : ψ x ∈ Θ₁.target := hx.2
    have hψx : ψ x = Φ (ι_W wt) :=
      (Θ₁.right_inv hx2).symm.trans (by change Θ_oph wt = Φ (ι_W wt); rw [hΘ_coe]; rfl)
    have hx_eq : x = ψ.symm (Φ (ι_W wt)) := (ψ.left_inv hx.1).symm.trans (congrArg ψ.symm hψx)
    exact (congrArg (Quotient.mk s) hx_eq).trans
      ((@Quotient.eq X s _ _).2 (hΦ_rel (ι_W wt) hwt_tgt))
  let V_Q : Set (Quotient s) := Quotient.mk s '' χ_X.source
  have hV_Q_open : IsOpen V_Q := hπ_open _ χ_X.open_source
  let toFun_Q : Quotient s → EuclideanSpace ℝ (Fin q) :=
    fun b ↦ if hb : b ∈ V_Q then (χ_X hb.choose).1 else 0
  have htoFun_mk : ∀ x ∈ χ_X.source, toFun_Q (Quotient.mk s x) = (χ_X x).1 := fun x hx ↦ by
    have hb : Quotient.mk s x ∈ V_Q := ⟨x, hx, rfl⟩
    simp only [toFun_Q, hb, ↓reduceDIte]
    have hx' : hb.choose ∈ χ_X.source := hb.choose_spec.1
    refine hB₁_inj (hχ_tgt ▸ χ_X.map_source hx').1 (hχ_tgt ▸ χ_X.map_source hx).1 ?_
    simp only [Function.comp_apply, ← hχ_rel hb.choose hx', ← hχ_rel x hx, hb.choose_spec.2]
  refine ⟨{
    codChart :=
      { toFun := toFun_Q, invFun := Quotient.mk s ∘ σ, source := V_Q, target := B₁
        map_source' := by
          rintro _ ⟨x, hx, rfl⟩; rw [htoFun_mk x hx]; exact (hχ_tgt ▸ χ_X.map_source hx).1
        map_target' := fun w hw ↦ ⟨σ w, (hσ_mem_χ_and_apply w hw).1, rfl⟩
        left_inv' := by
          rintro _ ⟨x, hx, rfl⟩; simp only [Function.comp_apply, htoFun_mk x hx, ← hχ_rel x hx]
        right_inv' := fun w hw ↦ by
          obtain ⟨hσ_src, hχσ⟩ := hσ_mem_χ_and_apply w hw
          simp only [Function.comp_apply, htoFun_mk (σ w) hσ_src, hχσ]
        open_source := hV_Q_open, open_target := hB₁_open
        continuousOn_toFun := by
          rw [continuousOn_open_iff hV_Q_open]; intro O hO
          have hset : V_Q ∩ toFun_Q ⁻¹' O =
              Quotient.mk s '' (χ_X.source ∩ χ_X ⁻¹' (O ×ˢ Set.univ)) := by
            ext b
            exact ⟨fun ⟨⟨x, hx, hEq⟩, hbO⟩ ↦ ⟨x, ⟨hx, by
                rw [← hEq, mem_preimage, htoFun_mk x hx] at hbO; exact ⟨hbO, mem_univ _⟩⟩, hEq⟩,
              fun ⟨x, ⟨hx, hxO, _⟩, hEq⟩ ↦ ⟨⟨x, hx, hEq⟩, by
                rw [← hEq, mem_preimage, htoFun_mk x hx]; exact hxO⟩⟩
          rw [hset]
          exact hπ_open _ (χ_X.continuousOn.isOpen_inter_preimage χ_X.open_source
            (hO.prod isOpen_univ))
        continuousOn_invFun :=
          continuous_quotient_mk'.comp_continuousOn (hσ_smooth_B₀.continuousOn.mono hB₁_B₀) }
    domChart := χ_X, slice := σ, mem_domChart_source := hx₀_χ
    contMDiffOn_domChart := hχ_smooth, contMDiffOn_domChart_symm := hχ_symm_smooth
    contMDiffOn_slice := hσ_smooth_B₀.mono hB₁_B₀
    codChart_source_eq := rfl, codChart_symm_eq := fun _ _ ↦ rfl, codChart_mk_eq := htoFun_mk }⟩

/-- **Godement's quotient manifold criterion (sufficiency)**: for `1 ≤ r` on a finite-dimensional
boundaryless `C^r` manifold `(X, I)`, any equivalence relation `s : Setoid X` satisfying
`Manifold.SatisfiesGodementCriterion I r s q` admits a `q`-dimensional Hausdorff `C^r` quotient
manifold structure for which `Quotient.mk s` is a `C^r` submersion. -/
theorem SatisfiesGodementCriterion.hasQuotientManifoldStructure
    {r : ℕ∞ω} [IsManifold I r X] (hr : 1 ≤ r) {s : Setoid X} {q : ℕ}
    (h : SatisfiesGodementCriterion I r s q) : HasQuotientManifoldStructure I r s q := by
  classical
  let D : ∀ x : X, LocalQuotientSliceData I r s q x :=
    fun x ↦ (exists_localQuotientSliceData hr h x).some
  let C_Q : ChartedSpace (EuclideanSpace ℝ (Fin q)) (Quotient s) :=
    { atlas := range fun x : X ↦ (D x).codChart
      chartAt := fun b ↦ (D (Quotient.out b)).codChart
      mem_chart_source := fun b ↦ by
        rw [(D (Quotient.out b)).codChart_source_eq]
        exact ⟨Quotient.out b, (D (Quotient.out b)).mem_domChart_source, Quotient.out_eq b⟩
      chart_mem_atlas := fun b ↦ mem_range_self (Quotient.out b) }
  let _ := C_Q
  have hM_Q : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin q)) r (Quotient s) := by
    refine isManifold_of_contDiffOn _ _ _ ?_
    rintro _ _ ⟨x₁, rfl⟩ ⟨x₂, rfl⟩
    simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, inter_univ,
      preimage_id, Function.comp_id, Function.id_comp] using
      contDiffOn_localQuotientSliceData_transition h (D x₁) (D x₂)
  let K_fib := godementFiber E q
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin q) × K_fib) = Module.finrank ℝ E := by
    have hq := h.1
    simp only [K_fib, godementFiber, Module.finrank_prod, finrank_euclideanSpace_fin,
      Module.finrank_fin_fun]; omega
  let A : (EuclideanSpace ℝ (Fin q) × K_fib) ≃L[ℝ] E :=
    (LinearEquiv.ofFinrankEq _ E hdim).toContinuousLinearEquiv
  refine ⟨h.t2Space_quotient, C_Q, hM_Q,
    ((isSubmersionOfComplement_iff (F := K_fib)).2 fun x₀ ↦ ?_).isSubmersion⟩
  let domC := (D x₀).domChart.transHomeomorph (A.toHomeomorph.trans I.toHomeomorph.symm)
  refine IsSubmersionAtOfComplement.mk_of_charts A.symm domC (D x₀).codChart
    (D x₀).mem_domChart_source
    (by rw [(D x₀).codChart_source_eq]; exact ⟨x₀, (D x₀).mem_domChart_source, rfl⟩)
    (transHomeomorph_mem_maximalAtlas (D x₀).domChart A
      (D x₀).contMDiffOn_domChart (D x₀).contMDiffOn_domChart_symm)
    (IsManifold.subset_maximalAtlas (mem_range_self x₀))
    (fun x hx ↦ by rw [mem_preimage, (D x₀).codChart_source_eq]; exact ⟨x, hx, rfl⟩) ?_
  intro u hu
  have hIu : I (I.symm u) = u :=
    I.right_inv (ModelWithCorners.Boundaryless.range_eq_univ (I := I) ▸ mem_univ u)
  have hu' : A.symm u ∈ (D x₀).domChart.target := by
    rw [OpenPartialHomeomorph.extend_target] at hu
    have h1 : A.symm (I (I.symm u)) ∈ (D x₀).domChart.target := hu.1; rwa [hIu] at h1
  have hsymm_eq : (domC.extend I).symm u = (D x₀).domChart.symm (A.symm u) := by
    change (D x₀).domChart.symm (A.symm (I (I.symm u))) = (D x₀).domChart.symm (A.symm u); rw [hIu]
  simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe,
    id_eq, hsymm_eq, (D x₀).codChart_mk_eq _ ((D x₀).domChart.map_target hu'),
    (D x₀).domChart.right_inv hu']

/-- For `1 ≤ r`, if `f : X → Y` is a `C^r` submersion from `(X, I)` into a Hausdorff
`q`-dimensional boundaryless `C^r` manifold `(Y, J)` with `q ≤ finrank ℝ E`, then any setoid
`s : Setoid X` whose equivalence classes are the fibers of `f` satisfies
`Manifold.SatisfiesGodementCriterion I r s q`. -/
theorem satisfiesGodementCriterion_of_isSubmersion
    {F G Y : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace G Y]
    {r : ℕ∞ω} [IsManifold I r X] [IsManifold J r Y] (hr : 1 ≤ r)
    {f : X → Y} (hf : IsSubmersion I J r f) {s : Setoid X}
    (hs : ∀ x₁ x₂, s.r x₁ x₂ ↔ f x₁ = f x₂) {q : ℕ} (hq : Module.finrank ℝ F = q)
    (hq_le : q ≤ Module.finrank ℝ E) : SatisfiesGodementCriterion I r s q := by
  have hr0 : r ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hr
  have hpre : setoidGraph s = Prod.map f f ⁻¹' diagonal Y := by ext ⟨x₁, x₂⟩; exact hs x₁ x₂
  have hclosed : IsClosed (setoidGraph s) :=
    hpre ▸ isClosed_diagonal.preimage (hf.contMDiff.continuous.prodMap hf.contMDiff.continuous)
  let d := 2 * Module.finrank ℝ E - q
  have hd_le : d ≤ Module.finrank ℝ (E × E) := by rw [Module.finrank_prod]; omega
  have hcod_dim : Module.finrank ℝ F =
      Module.finrank ℝ (Fin (Module.finrank ℝ (E × E) - d) → ℝ) := by
    rw [hq, Module.finrank_fin_fun, Module.finrank_prod]; omega
  let e_q : F ≃L[ℝ] (Fin (Module.finrank ℝ (E × E) - d) → ℝ) :=
    (LinearEquiv.ofFinrankEq _ _ hcod_dim).toContinuousLinearEquiv
  have hloc : ∀ p ∈ setoidGraph s,
      ∃ (U : Set (X × X)) (g : X × X → (Fin (Module.finrank ℝ (E × E) - d) → ℝ)),
        IsOpen U ∧ p ∈ U ∧
        ContMDiffOn (I.prod I) 𝓘(ℝ, Fin (Module.finrank ℝ (E × E) - d) → ℝ) r g U ∧
        setoidGraph s ∩ U = {z ∈ U | g z = 0} ∧
        Surjective (mfderiv (I.prod I) 𝓘(ℝ, Fin (Module.finrank ℝ (E × E) - d) → ℝ) g p) := by
    rintro ⟨x₁, x₂⟩ hrel
    have hf_eq : f x₁ = f x₂ := (hs x₁ x₂).1 hrel
    let c := chartAt G (f x₁)
    let ψ : OpenPartialHomeomorph Y F := c.transHomeomorph J.toHomeomorph
    have hx₁_src : f x₁ ∈ ψ.source := mem_chart_source G (f x₁)
    let U : Set (X × X) := (f ⁻¹' ψ.source) ×ˢ (f ⁻¹' ψ.source)
    have hU_open : IsOpen U :=
      (ψ.open_source.preimage hf.contMDiff.continuous).prod
        (ψ.open_source.preimage hf.contMDiff.continuous)
    have hxU : (x₁, x₂) ∈ U := ⟨hx₁_src, by simpa only [mem_preimage, ← hf_eq] using hx₁_src⟩
    let g : X × X → (Fin (Module.finrank ℝ (E × E) - d) → ℝ) :=
      fun p ↦ e_q (ψ (f p.1) - ψ (f p.2))
    have hψ_smooth : ContMDiffOn J 𝓘(ℝ, F) r ψ ψ.source :=
      c.contMDiffOn_extend (IsManifold.chart_mem_maximalAtlas (I := J) (f x₁))
    have hg_smooth : ContMDiffOn (I.prod I) 𝓘(ℝ, Fin (Module.finrank ℝ (E × E) - d) → ℝ) r g U :=
      (e_q.toContinuousLinearMap.comp
        (ContinuousLinearMap.fst ℝ F F - ContinuousLinearMap.snd ℝ F F)).contDiff.contMDiff
          |>.comp_contMDiffOn
        ((hψ_smooth.comp (hf.contMDiff.comp contMDiff_fst).contMDiffOn (s := U)
            fun p hp ↦ hp.1).prodMk_space
          (hψ_smooth.comp (hf.contMDiff.comp contMDiff_snd).contMDiffOn (s := U)
            fun p hp ↦ hp.2))
    have hZU : setoidGraph s ∩ U = {p ∈ U | g p = 0} := by
      ext ⟨y₁, y₂⟩
      simp only [mem_inter_iff, mem_setoidGraph_iff, mem_ofPred_eq, g,
        map_eq_zero_iff e_q e_q.injective, sub_eq_zero]
      exact ⟨fun ⟨hy, hyU⟩ ↦ ⟨hyU, congrArg ψ ((hs y₁ y₂).1 hy)⟩,
        fun ⟨hyU, hψeq⟩ ↦ ⟨(hs y₁ y₂).2 (ψ.injOn hyU.1 hyU.2 hψeq), hyU⟩⟩
    have hsurj_g : Surjective (mfderiv (I.prod I)
        𝓘(ℝ, Fin (Module.finrank ℝ (E × E) - d) → ℝ) g (x₁, x₂)) := by
      let ι₁ : X → X × X := fun z ↦ (z, x₂)
      have hcomp := mfderiv_comp x₁
        ((hg_smooth.contMDiffAt (hU_open.mem_nhds hxU)).mdifferentiableAt hr0)
        (mdifferentiableAt_id.prodMk (mdifferentiableAt_const (I := I) (I' := I)))
      have hψ_inv := isInvertible_mfderiv_extend
        (IsManifold.maximalAtlas_subset_of_le (I := J) hr
          (IsManifold.chart_mem_maximalAtlas (I := J) (f x₁))) hx₁_src
      have htr : HasMFDerivAt 𝓘(ℝ, F) 𝓘(ℝ, Fin (Module.finrank ℝ (E × E) - d) → ℝ)
          (fun w ↦ e_q (w - ψ (f x₂))) (ψ (f x₁)) e_q.toContinuousLinearMap :=
        (e_q.toContinuousLinearMap.hasFDerivAt.comp (ψ (f x₁))
          ((hasFDerivAt_id (ψ (f x₁))).sub_const (ψ (f x₂)))).hasMFDerivAt
      have hgι_eq := (htr.comp x₁
        (((hψ_smooth.contMDiffAt (ψ.open_source.mem_nhds hx₁_src)).mdifferentiableAt
          hr0).hasMFDerivAt.comp x₁
          ((hf.contMDiff x₁).mdifferentiableAt hr0).hasMFDerivAt)).mfderiv
      have hsurj_comp : Surjective
          (mfderiv I 𝓘(ℝ, Fin (Module.finrank ℝ (E × E) - d) → ℝ) (g ∘ ι₁) x₁) :=
        hgι_eq ▸ e_q.surjective.comp (hψ_inv.surjective.comp (hf.surjective_mfderiv hr0 x₁))
      exact Surjective.of_comp (hcomp ▸ hsurj_comp)
    exact ⟨U, g, hU_open, hxU, hg_smooth, hZU, hsurj_g⟩
  rw [satisfiesGodementCriterion_iff_tangent hr]
  refine ⟨hq_le, hclosed, isEmbeddedSubmanifold_of_local_submersion hr hd_le hloc, ?_⟩
  rintro ⟨x₁, x₂⟩ hrel
  obtain ⟨U, g, hU, hxU, hg, hZU, hsurj_g⟩ := hloc (x₁, x₂) hrel
  rw [submanifoldTangentSubspace_eq_ker_mfderiv_of_local_submersion hr hU hxU hrel hg hZU hsurj_g]
  have hf_eq : f x₁ = f x₂ := (hs x₁ x₂).1 hrel
  obtain ⟨V, hV_open, hx₁_V, σ, hσ_pt, hσ_smooth, hσ_sec⟩ :=
    (hf.isSubmersionAt x₁).exists_contMDiffOn_section
  let ν : X → X × X := fun y ↦ (σ (f y), y)
  have hν_pt : ν x₂ = (x₁, x₂) := Prod.ext ((congrArg σ hf_eq.symm).trans hσ_pt) rfl
  have hfx₂_V : f x₂ ∈ V := hf_eq ▸ hx₁_V
  have hν_mdiff : MDifferentiableAt I (I.prod I) ν x₂ :=
    (((hσ_smooth.contMDiffAt (hV_open.mem_nhds hfx₂_V)).comp x₂
      (hf.contMDiff x₂)).mdifferentiableAt hr0).prodMk mdifferentiableAt_id
  have hgν_zero : g ∘ ν =ᶠ[𝓝 x₂] fun _ ↦ 0 := by
    filter_upwards [(hV_open.preimage hf.contMDiff.continuous).mem_nhds hfx₂_V,
      hν_mdiff.continuousAt.preimage_mem_nhds (hν_pt ▸ hU.mem_nhds hxU)] with y hyV hyU
    have hyZ : ν y ∈ setoidGraph s ∩ U := ⟨(hs _ _).2 (hσ_sec (f y) hyV), hyU⟩
    rw [hZU] at hyZ; exact hyZ.2
  have hg_mdiff := (hg.contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt hr0
  have hgν_mf :
      (mfderiv (I.prod I) 𝓘(ℝ, Fin (Module.finrank ℝ (E × E) - d) → ℝ) g (x₁, x₂)).comp
        (mfderiv I (I.prod I) ν x₂) = 0 := by
    rw [← hν_pt, ← mfderiv_comp x₂ (hν_pt ▸ hg_mdiff) hν_mdiff, hgν_zero.mfderiv_eq]
    simp only [mfderiv_const, ContinuousLinearMap.comp_zero]
  have hsnd_ν : (mfderiv (I.prod I) I Prod.snd (x₁, x₂)).comp (mfderiv I (I.prod I) ν x₂) =
      .id ℝ _ := by
    rw [← hν_pt, ← mfderiv_comp x₂ (hν_pt ▸ mdifferentiableAt_snd) hν_mdiff]; exact mfderiv_id
  rw [eq_top_iff]; intro v _
  exact Submodule.mem_map.2 ⟨mfderiv I (I.prod I) ν x₂ v, DFunLike.congr_fun hgν_mf v,
    DFunLike.congr_fun hsnd_ν v⟩

/-- **Godement's quotient manifold criterion (necessity)**: on a nonempty finite-dimensional
boundaryless `C^r` manifold `(X, I)` (`1 ≤ r`), any equivalence relation admitting a
`q`-dimensional Hausdorff `C^r` quotient manifold structure satisfies
`Manifold.SatisfiesGodementCriterion I r s q`. -/
theorem HasQuotientManifoldStructure.satisfiesGodementCriterion
    [Nonempty X] {r : ℕ∞ω} [IsManifold I r X] (hr : 1 ≤ r) {s : Setoid X} {q : ℕ}
    (h : HasQuotientManifoldStructure I r s q) : SatisfiesGodementCriterion I r s q := by
  have hr0 : r ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hr
  obtain ⟨hT2, C_Q, hM_Q, hπ⟩ := h; let _ := C_Q
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hq_le : q ≤ Module.finrank ℝ E := by
    have hle := LinearMap.finrank_range_le
      (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin q)) (Quotient.mk s) x₀).toLinearMap
    rw [LinearMap.range_eq_top.2 (hπ.surjective_mfderiv hr0 x₀), finrank_top,
      TauCeti.finrank_tangentSpace, TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin] at hle
    exact hle
  exact satisfiesGodementCriterion_of_isSubmersion hr hπ
    (fun _ _ ↦ mk_mem_setoidGraph_iff) finrank_euclideanSpace_fin hq_le

/-- **Godement's Quotient Manifold Theorem**: on a nonempty finite-dimensional boundaryless `C^r`
manifold `(X, I)` (`1 ≤ r`), an equivalence relation `s : Setoid X` admits a `q`-dimensional
Hausdorff `C^r` quotient manifold structure if and only if `s` satisfies Godement's criterion. -/
theorem hasQuotientManifoldStructure_iff_godement
    [Nonempty X] {r : ℕ∞ω} [IsManifold I r X] (hr : 1 ≤ r) {s : Setoid X} {q : ℕ} :
    HasQuotientManifoldStructure I r s q ↔ SatisfiesGodementCriterion I r s q :=
  ⟨fun h ↦ h.satisfiesGodementCriterion hr, fun h ↦ h.hasQuotientManifoldStructure hr⟩

/-- Intrinsic tangent-space form of Godement's Quotient Manifold Theorem (`1 ≤ r`). -/
theorem hasQuotientManifoldStructure_iff_godement_tangent
    [Nonempty X] {r : ℕ∞ω} [IsManifold I r X] (hr : 1 ≤ r) {s : Setoid X} {q : ℕ} :
    HasQuotientManifoldStructure I r s q ↔
      q ≤ Module.finrank ℝ E ∧ IsClosed (setoidGraph s) ∧
        IsEmbeddedSubmanifold (I.prod I) r (2 * Module.finrank ℝ E - q) (setoidGraph s) ∧
        ∀ p ∈ setoidGraph s,
          (submanifoldTangentSubspace (I.prod I) (setoidGraph s) p).map
            (mfderiv (I.prod I) I Prod.snd p).toLinearMap = ⊤ :=
  (hasQuotientManifoldStructure_iff_godement hr).trans (satisfiesGodementCriterion_iff_tangent hr)

/-- `C^∞` specialization of Godement's Quotient Manifold Theorem for manifolds modeled on
`EuclideanSpace ℝ (Fin m)`. -/
theorem hasQuotientManifoldStructure_euclidean_iff_godement
    {m q : ℕ} {Y : Type*} [TopologicalSpace Y] [Nonempty Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ Y] {s : Setoid Y} :
    HasQuotientManifoldStructure 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ s q ↔
      q ≤ m ∧ IsClosed (setoidGraph s) ∧
        IsEmbeddedSubmanifold
          (𝓘(ℝ, EuclideanSpace ℝ (Fin m)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m)))
          ∞ (2 * m - q) (setoidGraph s) ∧
        ∀ p ∈ setoidGraph s,
          (submanifoldTangentSubspace
              (𝓘(ℝ, EuclideanSpace ℝ (Fin m)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m)))
              (setoidGraph s) p).map
            (mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin m)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m)))
              𝓘(ℝ, EuclideanSpace ℝ (Fin m)) Prod.snd p).toLinearMap = ⊤ := by
  simpa only [finrank_euclideanSpace_fin] using hasQuotientManifoldStructure_iff_godement_tangent
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) (X := Y) (r := ∞) (s := s) (q := q) (by simp)

end GodementCriterion

/-! ### 5. Submersion kernel corollary, diagonal base case, and non-Hausdorff sharpness witness -/

section CorollariesAndWitnesses

/-- For `1 ≤ r` and any `C^r` submersion `f : X → Y` from a nonempty finite-dimensional
boundaryless `C^r` manifold `(X, I)` into a Hausdorff `q`-dimensional boundaryless `C^r` manifold
`(Y, J)`, the fiber-equivalence setoid `Setoid.ker f` satisfies Godement's criterion. -/
theorem satisfiesGodementCriterion_ker_of_isSubmersion
    {E H X F G Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace X] [Nonempty X] [ChartedSpace H X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace G Y]
    {r : ℕ∞ω} [IsManifold I r X] [IsManifold J r Y] (hr : 1 ≤ r)
    {f : X → Y} (hf : IsSubmersion I J r f) {q : ℕ} (hq : Module.finrank ℝ F = q) :
    SatisfiesGodementCriterion I r (Setoid.ker f) q := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hq_le : q ≤ Module.finrank ℝ E := by
    have hle := LinearMap.finrank_range_le (mfderiv I J f x₀).toLinearMap
    rw [LinearMap.range_eq_top.2 (hf.surjective_mfderiv (ENat.one_le_iff_ne_zero_withTop.mp hr) x₀),
      finrank_top, TauCeti.finrank_tangentSpace, TauCeti.finrank_tangentSpace, hq] at hle
    exact hle
  exact satisfiesGodementCriterion_of_isSubmersion hr hf (fun _ _ ↦ Iff.rfl) hq hq_le

/-- For `1 ≤ r` and any `C^r` submersion `f : X → Y` from a nonempty finite-dimensional
boundaryless `C^r` manifold `(X, I)` into a Hausdorff `q`-dimensional boundaryless `C^r` manifold
`(Y, J)`, the fiber-equivalence setoid `Setoid.ker f` admits a `q`-dimensional Hausdorff `C^r`
quotient manifold structure. -/
theorem hasQuotientManifoldStructure_ker_of_isSubmersion
    {E H X F G Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace X] [Nonempty X] [ChartedSpace H X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace G Y]
    {r : ℕ∞ω} [IsManifold I r X] [IsManifold J r Y] (hr : 1 ≤ r)
    {f : X → Y} (hf : IsSubmersion I J r f) {q : ℕ} (hq : Module.finrank ℝ F = q) :
    HasQuotientManifoldStructure I r (Setoid.ker f) q :=
  (satisfiesGodementCriterion_ker_of_isSubmersion hr hf hq).hasQuotientManifoldStructure hr

/-- The graph of the equality setoid `⊥ : Setoid X` is `diagonal X`. -/
@[simp]
theorem setoidGraph_bot (X : Type*) : setoidGraph (⊥ : Setoid X) = diagonal X := by
  ext ⟨x, y⟩; rfl

/-- On a Hausdorff finite-dimensional boundaryless `C^r` manifold `(X, I)` (`1 ≤ r`), the equality
setoid `⊥ : Setoid X` satisfies `Manifold.SatisfiesGodementCriterion`. -/
theorem satisfiesGodementCriterion_bot
    {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    [TopologicalSpace X] [T2Space X] [ChartedSpace H X]
    {r : ℕ∞ω} [IsManifold I r X] (hr : 1 ≤ r) :
    SatisfiesGodementCriterion I r (⊥ : Setoid X) (Module.finrank ℝ E) :=
  satisfiesGodementCriterion_of_isSubmersion hr IsSubmersion.id (fun _ _ ↦ Iff.rfl) rfl le_rfl

/-- **Diagonal base case**: on a Hausdorff finite-dimensional boundaryless `C^r` manifold `(X, I)`
(`1 ≤ r`), the equality setoid `⊥ : Setoid X` admits a `(finrank ℝ E)`-dimensional Hausdorff `C^r`
quotient manifold structure. -/
theorem hasQuotientManifoldStructure_bot
    {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    [TopologicalSpace X] [T2Space X] [ChartedSpace H X]
    {r : ℕ∞ω} [IsManifold I r X] (hr : 1 ≤ r) :
    HasQuotientManifoldStructure I r (⊥ : Setoid X) (Module.finrank ℝ E) :=
  (satisfiesGodementCriterion_bot I hr).hasQuotientManifoldStructure hr

/-- The disconnected open 1-manifold `(-2, 0) ∪ (0, 2) ⊆ ℝ` used for the non-Hausdorff quotient
sharpness counterexample. -/
def nonHausdorffQuotientDomain : TopologicalSpace.Opens ℝ :=
  ⟨Set.Ioo (-2 : ℝ) 0 ∪ Set.Ioo 0 2, isOpen_Ioo.union isOpen_Ioo⟩

/-- Equivalence relation on `(-2, 0) ∪ (0, 2)` identifying `t ∈ (-2, -1)` with `t + 2 ∈ (0, 1)`. -/
def nonHausdorffQuotientSetoid : Setoid nonHausdorffQuotientDomain where
  r x y := x = y ∨
    (x.val ∈ Set.Ioo (-2 : ℝ) (-1) ∧ y.val = x.val + 2) ∨
    (y.val ∈ Set.Ioo (-2 : ℝ) (-1) ∧ x.val = y.val + 2)
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by
        rintro x y (rfl | h | h)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)
      trans := by
        rintro x y z (rfl | ⟨hx, hyx⟩ | ⟨hy, hxy⟩) hyz
        · exact hyz
        · rcases hyz with rfl | ⟨hy', _⟩ | ⟨_, _⟩
          · exact Or.inr (Or.inl ⟨hx, hyx⟩)
          · linarith [hx.1, hy'.2]
          · exact Or.inl (Subtype.ext (by linarith))
        · rcases hyz with rfl | ⟨_, _⟩ | ⟨hz, _⟩
          · exact Or.inr (Or.inr ⟨hy, hxy⟩)
          · exact Or.inl (Subtype.ext (by linarith))
          · linarith [hy.2, hz.1] }

private theorem exists_smooth_lift_nonHausdorffDomain (x : nonHausdorffQuotientDomain) :
    ∃ φ : ℝ → nonHausdorffQuotientDomain,
      φ x.val = x ∧ ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ φ x.val ∧ (Subtype.val ∘ φ =ᶠ[𝓝 x.val] id) := by
  let c := @chartAt ℝ _ nonHausdorffQuotientDomain _ _ x
  refine ⟨c.symm, c.left_inv (mem_chart_source ℝ x),
    (contMDiffOn_symm_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ)) (n := ∞) x)).contMDiffAt
      (c.open_target.mem_nhds (by change (c x : ℝ) ∈ c.target; exact mem_chart_target ℝ x)), ?_⟩
  have h := @TopologicalSpace.Opens.chartAt_subtypeVal_symm_eventuallyEq ℝ ℝ _ _ _
    nonHausdorffQuotientDomain x
  have h_eq : (chartAt ℝ x.val).symm =ᶠ[𝓝 (x.val : ℝ)] id :=
    Filter.Eventually.of_forall fun t ↦ rfl
  simpa only [c, chartAt_self_eq, OpenPartialHomeomorph.refl_apply, id_eq] using h.symm.trans h_eq

private theorem nonHausdorffLocalSubmersion
    {p : nonHausdorffQuotientDomain × nonHausdorffQuotientDomain}
    (hp : p ∈ setoidGraph nonHausdorffQuotientSetoid) :
    ∃ (W : Set (nonHausdorffQuotientDomain × nonHausdorffQuotientDomain))
      (g : nonHausdorffQuotientDomain × nonHausdorffQuotientDomain →
        (Fin (Module.finrank ℝ (ℝ × ℝ) - 1) → ℝ)),
      IsOpen W ∧ p ∈ W ∧
      ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, Fin (Module.finrank ℝ (ℝ × ℝ) - 1) → ℝ) ∞ g W ∧
      setoidGraph nonHausdorffQuotientSetoid ∩ W = {q ∈ W | g q = 0} ∧
      Surjective (mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, Fin (Module.finrank ℝ (ℝ × ℝ) - 1) → ℝ) g p) ∧
      (∃ Vy : Set nonHausdorffQuotientDomain, IsOpen Vy ∧ p.2 ∈ Vy ∧
        ∀ z ∈ Vy, ∃ xz : nonHausdorffQuotientDomain,
          xz.val = p.1.val - p.2.val + z.val ∧
              (xz, z) ∈ setoidGraph nonHausdorffQuotientSetoid) := by
  have hbranch : ∃ (c : ℝ) (W : Set (nonHausdorffQuotientDomain × nonHausdorffQuotientDomain))
      (Vy : Set nonHausdorffQuotientDomain), IsOpen W ∧ p ∈ W ∧
      setoidGraph nonHausdorffQuotientSetoid ∩ W = {q ∈ W | q.1.val - (q.2.val + c) = 0} ∧
      IsOpen Vy ∧ p.2 ∈ Vy ∧ ∀ z ∈ Vy, ∃ xz : nonHausdorffQuotientDomain,
        xz.val = z.val + c ∧ (xz, z) ∈ setoidGraph nonHausdorffQuotientSetoid := by
    rcases p with ⟨x, y⟩
    change x = y ∨ (x.val ∈ Set.Ioo (-2 : ℝ) (-1) ∧ y.val = x.val + 2) ∨
      (y.val ∈ Set.Ioo (-2 : ℝ) (-1) ∧ x.val = y.val + 2) at hp
    rcases hp with rfl | ⟨hx, hyx⟩ | ⟨hy, hxy⟩
    · refine ⟨0, {q | |q.1.val - q.2.val| < 1}, Set.univ,
        isOpen_lt (continuous_abs.comp ((continuous_subtypeVal.comp continuous_fst).sub
          (continuous_subtypeVal.comp continuous_snd))) continuous_const,
        by simp, ?_, isOpen_univ, mem_univ x, fun z _ ↦ ⟨z, by ring, Or.inl rfl⟩⟩
      ext ⟨u, v⟩; simp only [mem_inter_iff, mem_setoidGraph_iff, mem_ofPred_eq, add_zero,
        sub_eq_zero]
      refine ⟨fun ⟨hr, ha⟩ ↦ ⟨ha, ?_⟩, fun ⟨ha, heq⟩ ↦ ⟨Or.inl (Subtype.ext heq), ha⟩⟩
      rcases hr with rfl | ⟨_, huv⟩ | ⟨_, hvu⟩
      · rfl
      · exfalso; rw [huv] at ha; norm_num at ha
      · exfalso; rw [hvu] at ha; norm_num at ha
    · refine ⟨-2, {q | q.1.val ∈ Set.Ioo (-2 : ℝ) (-1) ∧ q.2.val ∈ Set.Ioo (0 : ℝ) 2},
        {z | z.val ∈ Set.Ioo (0 : ℝ) 1},
        (isOpen_Ioo.preimage (continuous_subtypeVal.comp continuous_fst)).inter
          (isOpen_Ioo.preimage (continuous_subtypeVal.comp continuous_snd)),
        ⟨hx, by constructor <;> linarith [hx.1, hx.2]⟩, ?_,
        isOpen_Ioo.preimage continuous_subtypeVal, ⟨by linarith [hx.1], by linarith [hx.2]⟩,
        fun z hz ↦ ⟨⟨z.val + (-2), Or.inl ⟨by linarith [hz.1], by linarith [hz.2]⟩⟩, rfl,
          Or.inr (Or.inl ⟨⟨by linarith [hz.1], by linarith [hz.2]⟩, by ring⟩)⟩⟩
      ext ⟨u, v⟩; simp only [mem_inter_iff, mem_setoidGraph_iff, mem_ofPred_eq]
      refine ⟨fun ⟨hr, hW⟩ ↦ ⟨hW, ?_⟩, fun ⟨hW, _⟩ ↦ ⟨Or.inr (Or.inl ⟨hW.1, by linarith⟩), hW⟩⟩
      rcases hr with rfl | ⟨_, _⟩ | ⟨hv, _⟩
      · linarith [hW.1.2, hW.2.1]
      · linarith
      · linarith [hv.2, hW.2.1]
    · refine ⟨2, {q | q.1.val ∈ Set.Ioo (0 : ℝ) 2 ∧ q.2.val ∈ Set.Ioo (-2 : ℝ) (-1)},
        {z | z.val ∈ Set.Ioo (-2 : ℝ) (-1)},
        (isOpen_Ioo.preimage (continuous_subtypeVal.comp continuous_fst)).inter
          (isOpen_Ioo.preimage (continuous_subtypeVal.comp continuous_snd)),
        ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, hy⟩, ?_,
        isOpen_Ioo.preimage continuous_subtypeVal, hy, fun z hz ↦
          ⟨⟨z.val + 2, Or.inr ⟨by linarith [hz.1], by linarith [hz.2]⟩⟩,
            rfl, Or.inr (Or.inr ⟨hz, rfl⟩)⟩⟩
      ext ⟨u, v⟩; simp only [mem_inter_iff, mem_setoidGraph_iff, mem_ofPred_eq]
      refine ⟨fun ⟨hr, hW⟩ ↦ ⟨hW, ?_⟩, fun ⟨hW, _⟩ ↦ ⟨Or.inr (Or.inr ⟨hW.2, by linarith⟩), hW⟩⟩
      rcases hr with rfl | ⟨hu, _⟩ | ⟨_, _⟩
      · linarith [hW.1.1, hW.2.2]
      · linarith [hu.2, hW.1.1]
      · linarith
  obtain ⟨c, W, Vy, hW_open, hpW, hZW, hVy_open, hpVy, hsec⟩ := hbranch
  have hc_eq : c = p.1.val - p.2.val := by
    have hpZW : p ∈ setoidGraph nonHausdorffQuotientSetoid ∩ W := ⟨hp, hpW⟩
    rw [hZW] at hpZW; linarith [hpZW.2]
  let g : nonHausdorffQuotientDomain × nonHausdorffQuotientDomain →
      (Fin (Module.finrank ℝ (ℝ × ℝ) - 1) → ℝ) := fun q _ ↦ q.1.val - (q.2.val + c)
  have hval_smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (Subtype.val : nonHausdorffQuotientDomain → ℝ) :=
    (IsSmoothEmbedding.of_opens nonHausdorffQuotientDomain).contMDiff
  have hg_smooth : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ))
      𝓘(ℝ, Fin (Module.finrank ℝ (ℝ × ℝ) - 1) → ℝ) ∞ g :=
    contMDiff_pi_module_iff.2 fun _ ↦
      ((contDiff_fst.sub (contDiff_snd.add contDiff_const)).contMDiff (n := ∞)).comp
        ((hval_smooth.comp contMDiff_fst).prodMk_space (hval_smooth.comp contMDiff_snd))
  have hdim_eq : Module.finrank ℝ (ℝ × ℝ) - 1 = 1 := by simp [Module.finrank_prod]
  let i₀ : Fin (Module.finrank ℝ (ℝ × ℝ) - 1) := ⟨0, by omega⟩
  have hZW' : setoidGraph nonHausdorffQuotientSetoid ∩ W = {q ∈ W | g q = 0} := by
    rw [hZW]; ext q; simp only [mem_ofPred_eq, g, funext_iff, Pi.zero_apply]
    exact and_congr_right fun _ ↦ ⟨fun h _ ↦ h, fun h ↦ h i₀⟩
  have hsurj :
      Surjective (mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, Fin (Module.finrank ℝ (ℝ × ℝ) - 1) → ℝ) g p) := by
    obtain ⟨φ, hφ_pt, hφ_smooth, hφ_val⟩ := exists_smooth_lift_nonHausdorffDomain p.1
    let γ : ℝ → nonHausdorffQuotientDomain × nonHausdorffQuotientDomain := fun t ↦ (φ t, p.2)
    have hγ_pt : γ p.1.val = p := Prod.ext hφ_pt rfl
    have hγ_md : MDifferentiableAt 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) γ p.1.val :=
      (hφ_smooth.mdifferentiableAt (by simp)).prodMk
        (mdifferentiableAt_const (I := 𝓘(ℝ)) (I' := 𝓘(ℝ)))
    have hgγ_ev : g ∘ γ =ᶠ[𝓝 p.1.val]
        fun t : ℝ ↦ (fun _ : Fin (Module.finrank ℝ (ℝ × ℝ) - 1) ↦ t - (p.2.val + c)) := by
      filter_upwards [hφ_val] with t ht
      funext _; change (Subtype.val ∘ φ) t - (p.2.val + c) = t - (p.2.val + c); rw [ht, id_eq]
    let L1 : ℝ →L[ℝ] (Fin (Module.finrank ℝ (ℝ × ℝ) - 1) → ℝ) :=
      ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    have hL1_fd : HasFDerivAt
        (fun t : ℝ ↦ (fun _ : Fin (Module.finrank ℝ (ℝ × ℝ) - 1) ↦ t - (p.2.val + c))) L1 p.1.val :=
      hasFDerivAt_pi.2 fun _ ↦ (hasFDerivAt_id p.1.val).sub_const (p.2.val + c)
    have hL1_surj : Surjective L1 := fun w ↦
      ⟨w i₀, funext fun i ↦ congrArg w (Fin.ext (by omega)).symm⟩
    have hpt_surj : Surjective
        (mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, Fin (Module.finrank ℝ (ℝ × ℝ) - 1) → ℝ) g
          (γ p.1.val)) := by
      intro w
      let y₀ : Fin (Module.finrank ℝ (ℝ × ℝ) - 1) → ℝ := fun _ ↦ p.1.val - (p.2.val + c)
      obtain ⟨t, ht⟩ := hL1_surj
        ((tangentSpaceCast 𝓘(ℝ, Fin (Module.finrank ℝ (ℝ × ℝ) - 1) → ℝ) y₀ (g (γ p.1.val))).symm w)
      refine ⟨mfderiv 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) γ p.1.val t, ?_⟩
      have hcomp_t := mfderiv_comp_apply p.1.val
        ((hg_smooth (γ p.1.val)).mdifferentiableAt (by simp)) hγ_md t
      rw [hgγ_ev.mfderiv_eq, hL1_fd.hasMFDerivAt.mfderiv] at hcomp_t
      change tangentSpaceCast 𝓘(ℝ, Fin (Module.finrank ℝ (ℝ × ℝ) - 1) → ℝ) y₀ ((g ∘ γ) p.1.val)
          (L1 t) = _ at hcomp_t
      dsimp only [Function.comp_apply] at hcomp_t
      rw [ht, ContinuousLinearEquiv.apply_symm_apply] at hcomp_t
      exact hcomp_t.symm
    rwa [hγ_pt] at hpt_surj
  exact ⟨W, g, hW_open, hpW, hg_smooth.contMDiffOn, hZW', hsurj, Vy, hVy_open, hpVy,
    fun z hz ↦ by obtain ⟨xz, hxz_val, hxz_rel⟩ := hsec z hz; exact ⟨xz, by linarith, hxz_rel⟩⟩

/-- The graph of `Manifold.nonHausdorffQuotientSetoid` is a `1`-dimensional `C^∞` embedded
submanifold of `nonHausdorffQuotientDomain × nonHausdorffQuotientDomain`. -/
theorem isEmbeddedSubmanifold_setoidGraph_nonHausdorffQuotientSetoid :
    IsEmbeddedSubmanifold (𝓘(ℝ).prod 𝓘(ℝ)) ∞ 1 (setoidGraph nonHausdorffQuotientSetoid) := by
  refine isEmbeddedSubmanifold_of_local_submersion (by simp) (by simp [Module.finrank_prod])
    fun p hp ↦ ?_
  obtain ⟨W, g, hW, hpW, hg, hZW, hsurj, -⟩ := nonHausdorffLocalSubmersion hp
  exact ⟨W, g, hW, hpW, hg, hZW, hsurj⟩

/-- The restricted second projection
`setoidGraph nonHausdorffQuotientSetoid → nonHausdorffQuotientDomain` is a `C^∞` submersion for an
induced `C^∞` smooth-embedding manifold structure on the graph. -/
theorem isSubmersion_snd_setoidGraph_nonHausdorffQuotientSetoid :
    ∃ C : ChartedSpace (Fin 1 → ℝ) (setoidGraph nonHausdorffQuotientSetoid),
      let _ := C
      IsManifold 𝓘(ℝ, Fin 1 → ℝ) ∞ (setoidGraph nonHausdorffQuotientSetoid) ∧
      IsSmoothEmbedding 𝓘(ℝ, Fin 1 → ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) ∞
        (Subtype.val : setoidGraph nonHausdorffQuotientSetoid →
          nonHausdorffQuotientDomain × nonHausdorffQuotientDomain) ∧
      IsSubmersion 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ) ∞
        (fun p : setoidGraph nonHausdorffQuotientSetoid ↦ p.val.2) := by
  have hEmb := isEmbeddedSubmanifold_setoidGraph_nonHausdorffQuotientSetoid
  obtain ⟨C, hM, hι⟩ := hEmb.exists_inducedManifold_isSmoothEmbedding_of_boundaryless
  let _ := C
  refine ⟨C, hM, hι, (hEmb.isSubmersion_comp_subtypeVal_iff (by simp)
    (Module.finrank_fin_fun ℝ) hι contMDiff_snd).2 fun p hp ↦ ?_⟩
  obtain ⟨W, g, hW, hpW, hg, hZW, hsurj, Vy, hVy_open, hpVy, hsec⟩ :=
    nonHausdorffLocalSubmersion hp
  rw [submanifoldTangentSubspace_eq_ker_mfderiv_of_local_submersion (by simp) hW hpW hp hg hZW
    hsurj]
  obtain ⟨φ, hφ_pt, hφ_smooth, hφ_val⟩ := exists_smooth_lift_nonHausdorffDomain p.1
  let sh : nonHausdorffQuotientDomain → ℝ := fun z ↦ p.1.val - p.2.val + z.val
  have hsh_pt : sh p.2 = p.1.val := by simp [sh]
  have hsh_smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ sh :=
    contMDiff_const.add (IsSmoothEmbedding.of_opens nonHausdorffQuotientDomain).contMDiff
  let ν : nonHausdorffQuotientDomain →
      nonHausdorffQuotientDomain × nonHausdorffQuotientDomain := fun z ↦ (φ (sh z), z)
  have hν_pt : ν p.2 = p := Prod.ext (by change φ (sh p.2) = p.1; rw [hsh_pt, hφ_pt]) rfl
  have hν_md : MDifferentiableAt 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) ν p.2 :=
    (((hsh_pt.symm ▸ hφ_smooth).comp p.2 hsh_smooth.contMDiffAt).mdifferentiableAt
      (by simp)).prodMk mdifferentiableAt_id
  have hgν_zero : g ∘ ν =ᶠ[𝓝 p.2] fun _ ↦ 0 := by
    filter_upwards [hVy_open.mem_nhds hpVy,
      hsh_smooth.continuous.continuousAt.preimage_mem_nhds (hsh_pt.symm ▸ hφ_val),
      hν_md.continuousAt.preimage_mem_nhds (hν_pt ▸ hW.mem_nhds hpW)] with z hzVy hzsh hzW
    obtain ⟨xz, hxz_val, hxz_rel⟩ := hsec z hzVy
    have hφ_eq : φ (sh z) = xz := Subtype.ext (by
      change (Subtype.val ∘ φ) (sh z) = xz.val; rw [hzsh, id_eq, hxz_val])
    have hzZW : ν z ∈ setoidGraph nonHausdorffQuotientSetoid ∩ W :=
      ⟨by simpa only [ν, hφ_eq] using hxz_rel, hzW⟩
    rw [hZW] at hzZW; exact hzZW.2
  have hg_md := (hg.contMDiffAt (hW.mem_nhds hpW)).mdifferentiableAt (by simp)
  have hgν_mf :
      (mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, Fin (Module.finrank ℝ (ℝ × ℝ) - 1) → ℝ) g p).comp
        (mfderiv 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) ν p.2) = 0 := by
    rw [← hν_pt, ← mfderiv_comp p.2 (hν_pt ▸ hg_md) hν_md, hgν_zero.mfderiv_eq]
    simp only [mfderiv_const, ContinuousLinearMap.comp_zero]
  have hsnd_ν : (mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) Prod.snd p).comp
      (mfderiv 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) ν p.2) = .id ℝ _ := by
    rw [← hν_pt, ← mfderiv_comp p.2 (hν_pt ▸ mdifferentiableAt_snd) hν_md]; exact mfderiv_id
  rw [eq_top_iff]; intro v _
  exact Submodule.mem_map.2 ⟨mfderiv 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) ν p.2 v, DFunLike.congr_fun hgν_mf v,
    DFunLike.congr_fun hsnd_ν v⟩

/-- Sharpness of closedness: `setoidGraph nonHausdorffQuotientSetoid` is **not** closed in
`nonHausdorffQuotientDomain × nonHausdorffQuotientDomain`, as `(-1 - δ, 1 - δ)` lies in the graph
for every `δ ∈ (0, 1)` while its limit `(-1, 1)` does not. -/
theorem not_isClosed_setoidGraph_nonHausdorffQuotientSetoid :
    ¬ IsClosed (setoidGraph nonHausdorffQuotientSetoid) := by
  intro hclosed
  let a : nonHausdorffQuotientDomain := ⟨-1, Or.inl ⟨by norm_num, by norm_num⟩⟩
  let b : nonHausdorffQuotientDomain := ⟨1, Or.inr ⟨by norm_num, by norm_num⟩⟩
  have hab_not_mem : (a, b) ∉ setoidGraph nonHausdorffQuotientSetoid := by
    rintro (hab | ⟨ha, _⟩ | ⟨hb, _⟩)
    · have h := congrArg Subtype.val hab; norm_num [a, b] at h
    · norm_num [a] at ha
    · norm_num [b] at hb
  have hab_cl : (a, b) ∈ closure (setoidGraph nonHausdorffQuotientSetoid) := by
    rw [Metric.mem_closure_iff]; intro ε hε
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
    have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
    have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    let aδ : nonHausdorffQuotientDomain := ⟨-1 - δ, Or.inl ⟨by linarith, by linarith⟩⟩
    let bδ : nonHausdorffQuotientDomain := ⟨1 - δ, Or.inr ⟨by linarith, by linarith⟩⟩
    refine ⟨(aδ, bδ), Or.inr (Or.inl ⟨⟨by linarith, by linarith⟩, by dsimp [aδ, bδ]; ring⟩), ?_⟩
    rw [Prod.dist_eq]
    have hd1 : dist a aδ = δ := by
      change dist (-1 : ℝ) (-1 - δ) = δ
      rw [Real.dist_eq, show (-1 : ℝ) - (-1 - δ) = δ by ring, abs_of_pos hδ_pos]
    have hd2 : dist b bδ = δ := by
      change dist (1 : ℝ) (1 - δ) = δ
      rw [Real.dist_eq, show (1 : ℝ) - (1 - δ) = δ by ring, abs_of_pos hδ_pos]
    rw [hd1, hd2, max_self]; exact hδ_lt_ε
  exact hab_not_mem (hclosed.closure_eq ▸ hab_cl)

/-- Sharpness of Hausdorffness: despite `setoidGraph nonHausdorffQuotientSetoid` being an embedded
`C^∞` submanifold with `C^∞`-submersive second projection, `Quotient nonHausdorffQuotientSetoid` is
not Hausdorff (`¬ T2Space`). -/
theorem not_t2Space_quotient_nonHausdorffQuotientSetoid :
    ¬ T2Space (Quotient nonHausdorffQuotientSetoid) := by
  intro hT2
  apply not_isClosed_setoidGraph_nonHausdorffQuotientSetoid
  rw [setoidGraph_eq_preimage_diagonal]
  exact isClosed_diagonal.preimage (continuous_quotient_mk'.prodMap continuous_quotient_mk')

/-- Consequently, `nonHausdorffQuotientSetoid` admits no Hausdorff `C^∞` quotient manifold
structure of any dimension `q`. -/
theorem not_hasQuotientManifoldStructure_nonHausdorffQuotientSetoid (q : ℕ) :
    ¬ HasQuotientManifoldStructure 𝓘(ℝ) ∞ nonHausdorffQuotientSetoid q :=
  fun h ↦ not_t2Space_quotient_nonHausdorffQuotientSetoid h.1

end CorollariesAndWitnesses

end Manifold
