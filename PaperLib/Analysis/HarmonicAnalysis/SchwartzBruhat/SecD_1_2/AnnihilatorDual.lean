module

public import PaperLib.Analysis.Fourier.IdempotentMeasure.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.PontryaginDual

import Mathlib.Topology.Algebra.Group.CompactOpen
import TauCeti.Topology.Compactness.LocallyCompact

/-!
# Pontryagin Dual of a Quotient Group and Pullback Haar Measure on the Dual Annihilator

Let $G$ be a locally compact Hausdorff abelian topological group and $H \le G$ a closed subgroup.
This module establishes the canonical topological group isomorphism between the Pontryagin dual
$\widehat{G/H}$ of the quotient group and the dual annihilator
$H^\perp = \{\chi \in \widehat{G} : \chi|_H = 1\} \le \widehat{G}$, and constructs the pullback
Haar measure on $H^\perp$ transported along this isomorphism.

## Main declarations

* `PontryaginDual.isClosed_dualAnnihilator`: the dual annihilator `H^⊥` is closed in
  `PontryaginDual G`.
* `PontryaginDual.instLocallyCompactSpaceDualAnnihilator`: `dualAnnihilator H` is locally compact
  whenever `G` is locally compact.
* `PontryaginDual.quotientDualEquivDualAnnihilator`: canonical topological group isomorphism
  `PontryaginDual (G ⧸ H) ≃ₜ* PontryaginDual.dualAnnihilator H` for a closed subgroup `H`.
* `PontryaginDual.dualAnnihilatorEquivQuotientDual`: inverse topological group isomorphism
  `PontryaginDual.dualAnnihilator H ≃ₜ* PontryaginDual (G ⧸ H)`.
* `PontryaginDual.dualAnnihilatorMeasurableEquivQuotientDual`: induced Borel measurable equivalence
  `PontryaginDual.dualAnnihilator H ≃ᵐ PontryaginDual (G ⧸ H)`.
* `PontryaginDual.annihilatorMeasure`: pushforward of a measure on `PontryaginDual (G ⧸ H)` to
  `PontryaginDual.dualAnnihilator H` via `quotientDualEquivDualAnnihilator`, together with
  uniqueness, left invariance, `IsOpenPosMeasure`, `IsFiniteMeasureOnCompacts`, `IsHaarMeasure`,
  `Measure.Regular`, Bochner integration (`integral_annihilatorMeasure`), and integrability
  (`integrable_annihilatorMeasure_iff`).

## Source correspondence

* Lemma D.1.4.6 / Situation D.1.2.6 (Pontryagin dual isomorphism `H^⊥ ≃ₜ* PontryaginDual (G ⧸ H)`
  and pullback Haar measure on `H^⊥`).
-/

public section

open Filter MeasureTheory Set Topology

namespace PontryaginDual

section Topology

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

/-- The dual annihilator `H^⊥` of any subgroup `H ≤ G` is closed in `PontryaginDual G`. -/
theorem isClosed_dualAnnihilator (H : Subgroup G) :
    IsClosed (dualAnnihilator H : Set (PontryaginDual G)) := by
  have heq : (dualAnnihilator H : Set (PontryaginDual G)) =
      ⋂ x ∈ H, (fun χ : PontryaginDual G ↦ χ x) ⁻¹' {1} := by
    ext χ
    simp [mem_dualAnnihilator_iff]
  rw [heq]
  exact isClosed_biInter fun x _ ↦
    isClosed_singleton.preimage (continuous_eval_const (F := G →ₜ* Circle) x)

/-- The dual annihilator `H^⊥` of a subgroup of a locally compact abelian topological group is
locally compact. -/
instance instLocallyCompactSpaceDualAnnihilator [IsTopologicalGroup G] [LocallyCompactSpace G]
    (H : Subgroup G) : LocallyCompactSpace (dualAnnihilator H) :=
  (isClosed_dualAnnihilator H).locallyCompactSpace

end Topology

section QuotientDualEquiv

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G]

private noncomputable def liftQuotientChar {H : Subgroup G} (χ : dualAnnihilator H) :
    PontryaginDual (G ⧸ H) where
  toMonoidHom := QuotientGroup.lift H (χ.val : G →* Circle) fun x hx ↦
    (mem_dualAnnihilator_iff.mp χ.property) x hx
  continuous_toFun := (QuotientGroup.isQuotientMap_mk H).continuous_iff.mpr
    (ContinuousMapClass.map_continuous χ.val)

private lemma compactOpen_eq_generateFrom_mapsTo {A : Type*} [Monoid A] [TopologicalSpace A] :
    (inferInstance : TopologicalSpace (PontryaginDual A)) =
      TopologicalSpace.generateFrom
        {s : Set (PontryaginDual A) |
          ∃ (K : Set A) (O : Set Circle), IsCompact K ∧ IsOpen O ∧
            s = {γ : PontryaginDual A | Set.MapsTo γ K O}} := by
  change TopologicalSpace.induced
      (ContinuousMonoidHom.toContinuousMap : PontryaginDual A → C(A, Circle))
      ContinuousMap.compactOpen = _
  rw [ContinuousMap.compactOpen_eq, induced_generateFrom_eq]
  congr 1
  ext s
  simp only [mem_image, mem_image2, mem_ofPred_eq]
  constructor
  · rintro ⟨t, ⟨K, hK, O, hO, rfl⟩, rfl⟩
    exact ⟨K, O, hK, hO, rfl⟩
  · rintro ⟨K, O, hK, hO, rfl⟩
    exact ⟨{f : C(A, Circle) | Set.MapsTo f K O}, ⟨K, hK, O, hO, rfl⟩, rfl⟩

private lemma continuous_liftQuotientChar {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    Continuous (fun χ : dualAnnihilator H ↦
      ({ toMonoidHom := QuotientGroup.lift H (χ.val : G →* Circle) fun x hx ↦
          (mem_dualAnnihilator_iff.mp χ.property) x hx
         continuous_toFun := (QuotientGroup.isQuotientMap_mk H).continuous_iff.mpr
          (ContinuousMapClass.map_continuous χ.val) } : PontryaginDual (G ⧸ H))) := by
  have : IsClosed (H : Set G) := hH
  have : T2Space (G ⧸ H) := inferInstance
  rw [continuous_iff_coinduced_le]
  change TopologicalSpace.coinduced (liftQuotientChar (H := H)) _ ≤
    (inferInstance : TopologicalSpace (PontryaginDual (G ⧸ H)))
  rw [compactOpen_eq_generateFrom_mapsTo]
  refine le_generateFrom fun s hs ↦ ?_
  rcases hs with ⟨K, O, hK, hO, rfl⟩
  obtain ⟨L, hL, hKL⟩ :=
    (QuotientGroup.isOpenMap_coe (G := G) (N := H)).exists_isCompact_subset_image hK
      ((QuotientGroup.mk_surjective (s := H)).range_eq ▸ subset_univ K)
  let L' : Set G := L ∩ (QuotientGroup.mk : G → G ⧸ H) ⁻¹' K
  have hL'_compact : IsCompact L' :=
    hL.inter_right (hK.isClosed.preimage QuotientGroup.continuous_mk)
  have hL'_img : (QuotientGroup.mk : G → G ⧸ H) '' L' = K := by
    ext q
    constructor
    · rintro ⟨g, ⟨_, hgK⟩, rfl⟩
      exact hgK
    · intro hq
      obtain ⟨g, hgL, rfl⟩ := hKL hq
      exact ⟨g, ⟨hgL, hq⟩, rfl⟩
  have hpre :
      (liftQuotientChar (H := H)) ⁻¹' {ψ : PontryaginDual (G ⧸ H) | Set.MapsTo ψ K O} =
        ((↑) : dualAnnihilator H → PontryaginDual G) ⁻¹'
          {χ : PontryaginDual G | Set.MapsTo χ L' O} := by
    ext χ
    simp only [mem_preimage, mem_ofPred_eq, Set.MapsTo]
    constructor
    · intro h g hg
      have hq : (g : G ⧸ H) ∈ K := hL'_img ▸ mem_image_of_mem _ hg
      exact h hq
    · intro h q hq
      rw [← hL'_img] at hq
      obtain ⟨g, hg, rfl⟩ := hq
      exact h hg
  change IsOpen ((liftQuotientChar (H := H)) ⁻¹'
    {ψ : PontryaginDual (G ⧸ H) | Set.MapsTo ψ K O})
  rw [hpre]
  have hopen : IsOpen {χ : PontryaginDual G | Set.MapsTo χ L' O} :=
    isOpen_induced (ContinuousMap.isOpen_setOfPred_mapsTo hL'_compact hO)
  exact hopen.preimage continuous_subtypeVal

omit [IsTopologicalGroup G] [LocallyCompactSpace G] in
private lemma map_mk_mem_dualAnnihilator {H : Subgroup G} (ψ : PontryaginDual (G ⧸ H)) :
    PontryaginDual.map ⟨QuotientGroup.mk' H, QuotientGroup.continuous_mk⟩ ψ ∈
      dualAnnihilator H := by
  rw [mem_dualAnnihilator_iff]
  intro x hx
  change ψ (QuotientGroup.mk x) = 1
  rw [(QuotientGroup.eq_one_iff x).mpr hx, _root_.map_one]

/-- Canonical topological group isomorphism `PontryaginDual (G ⧸ H) ≃ₜ* dualAnnihilator H` for a
closed subgroup `H` of a locally compact abelian topological group `G`. -/
noncomputable def quotientDualEquivDualAnnihilator {H : Subgroup G}
    (hH : IsClosed (H : Set G)) :
    PontryaginDual (G ⧸ H) ≃ₜ* dualAnnihilator H :=
  { toMulEquiv :=
      { toFun := fun ψ ↦
          ⟨PontryaginDual.map ⟨QuotientGroup.mk' H, QuotientGroup.continuous_mk⟩ ψ,
            map_mk_mem_dualAnnihilator ψ⟩
        invFun := fun χ ↦
          { toMonoidHom := QuotientGroup.lift H (χ.val : G →* Circle) fun x hx ↦
              (mem_dualAnnihilator_iff.mp χ.property) x hx
            continuous_toFun := (QuotientGroup.isQuotientMap_mk H).continuous_iff.mpr
              (ContinuousMapClass.map_continuous χ.val) }
        left_inv := fun _ ↦ PontryaginDual.ext fun q ↦
          QuotientGroup.induction_on q fun _ ↦ rfl
        right_inv := fun _ ↦ Subtype.ext (PontryaginDual.ext fun _ ↦ rfl)
        map_mul' := fun _ _ ↦ Subtype.ext (PontryaginDual.ext fun _ ↦ rfl) }
    continuous_toFun :=
      (ContinuousMapClass.map_continuous
        (PontryaginDual.map ⟨QuotientGroup.mk' H, QuotientGroup.continuous_mk⟩)).subtype_mk _
    continuous_invFun := continuous_liftQuotientChar hH }

/-- Canonical topological group isomorphism `dualAnnihilator H ≃ₜ* PontryaginDual (G ⧸ H)`
obtained as the inverse of `quotientDualEquivDualAnnihilator`. -/
noncomputable def dualAnnihilatorEquivQuotientDual {H : Subgroup G}
    (hH : IsClosed (H : Set G)) :
    dualAnnihilator H ≃ₜ* PontryaginDual (G ⧸ H) :=
  (quotientDualEquivDualAnnihilator hH).symm

@[simp, grind =]
theorem quotientDualEquivDualAnnihilator_apply_apply {H : Subgroup G}
    (hH : IsClosed (H : Set G)) (ψ : PontryaginDual (G ⧸ H)) (g : G) :
    ((quotientDualEquivDualAnnihilator hH ψ : PontryaginDual G) g) = ψ (g : G ⧸ H) := by
  rfl

@[simp, grind =]
theorem dualAnnihilatorEquivQuotientDual_apply_mk {H : Subgroup G}
    (hH : IsClosed (H : Set G)) (χ : dualAnnihilator H) (g : G) :
    (dualAnnihilatorEquivQuotientDual hH χ) (g : G ⧸ H) = χ.val g := by
  rfl

/-- Characters in the image of `quotientDualEquivDualAnnihilator` are invariant under
multiplication by elements of `H`. -/
theorem coe_quotientDualEquivDualAnnihilator_apply_mul {H : Subgroup G}
    (hH : IsClosed (H : Set G)) (ψ : PontryaginDual (G ⧸ H)) (g : G) (h : H) :
    ((quotientDualEquivDualAnnihilator hH ψ : PontryaginDual G) (g * (h : G))) =
      ψ (g : G ⧸ H) := by
  rw [quotientDualEquivDualAnnihilator_apply_apply, QuotientGroup.mk_mul,
    (QuotientGroup.eq_one_iff (h : G)).mpr h.property, mul_one]

@[simp]
theorem dualAnnihilatorEquivQuotientDual_symm {H : Subgroup G}
    (hH : IsClosed (H : Set G)) :
    (dualAnnihilatorEquivQuotientDual hH).symm = quotientDualEquivDualAnnihilator hH := by
  rfl

/-- Borel measurable equivalence `dualAnnihilator H ≃ᵐ PontryaginDual (G ⧸ H)` induced by
`dualAnnihilatorEquivQuotientDual`. -/
noncomputable def dualAnnihilatorMeasurableEquivQuotientDual {H : Subgroup G}
    [MeasurableSpace (PontryaginDual (G ⧸ H))] [BorelSpace (PontryaginDual (G ⧸ H))]
    [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]
    (hH : IsClosed (H : Set G)) :
    dualAnnihilator H ≃ᵐ PontryaginDual (G ⧸ H) :=
  (dualAnnihilatorEquivQuotientDual hH).toHomeomorph.toMeasurableEquiv

@[simp]
theorem dualAnnihilatorMeasurableEquivQuotientDual_apply {H : Subgroup G}
    [MeasurableSpace (PontryaginDual (G ⧸ H))] [BorelSpace (PontryaginDual (G ⧸ H))]
    [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]
    (hH : IsClosed (H : Set G)) (χ : dualAnnihilator H) :
    dualAnnihilatorMeasurableEquivQuotientDual hH χ = dualAnnihilatorEquivQuotientDual hH χ := by
  rfl

@[simp]
theorem dualAnnihilatorMeasurableEquivQuotientDual_symm_apply {H : Subgroup G}
    [MeasurableSpace (PontryaginDual (G ⧸ H))] [BorelSpace (PontryaginDual (G ⧸ H))]
    [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]
    (hH : IsClosed (H : Set G)) (ψ : PontryaginDual (G ⧸ H)) :
    (dualAnnihilatorMeasurableEquivQuotientDual hH).symm ψ =
      quotientDualEquivDualAnnihilator hH ψ := by
  rfl

end QuotientDualEquiv

section AnnihilatorMeasure

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] {H : Subgroup G}
  [MeasurableSpace (PontryaginDual (G ⧸ H))] [MeasurableSpace (PontryaginDual G)]

/-- Pullback of a measure `ν` on `PontryaginDual (G ⧸ H)` to `dualAnnihilator H` along the
canonical topological group isomorphism `quotientDualEquivDualAnnihilator hH`. -/
noncomputable def annihilatorMeasure (hH : IsClosed (H : Set G))
    (ν : Measure (PontryaginDual (G ⧸ H))) : Measure (dualAnnihilator H) :=
  ν.map (quotientDualEquivDualAnnihilator hH)

/-- Definitional unfolding of `annihilatorMeasure`. -/
theorem annihilatorMeasure_def (hH : IsClosed (H : Set G))
    (ν : Measure (PontryaginDual (G ⧸ H))) :
    annihilatorMeasure hH ν = ν.map (quotientDualEquivDualAnnihilator hH) := by
  rfl

section Borel

variable [BorelSpace (PontryaginDual (G ⧸ H))] [BorelSpace (PontryaginDual G)]

/-- Pushing `annihilatorMeasure hH ν` forward along `dualAnnihilatorEquivQuotientDual hH`
recovers `ν`. -/
@[simp]
theorem map_dualAnnihilatorEquivQuotientDual_annihilatorMeasure (hH : IsClosed (H : Set G))
    (ν : Measure (PontryaginDual (G ⧸ H))) :
    (annihilatorMeasure hH ν).map (dualAnnihilatorEquivQuotientDual hH) = ν := by
  rw [annihilatorMeasure_def,
    Measure.map_map (ContinuousMapClass.map_continuous
        (dualAnnihilatorEquivQuotientDual hH)).measurable
      (ContinuousMapClass.map_continuous
        (quotientDualEquivDualAnnihilator hH)).measurable]
  have hcomp :
      (dualAnnihilatorEquivQuotientDual hH : dualAnnihilator H → PontryaginDual (G ⧸ H)) ∘
        (quotientDualEquivDualAnnihilator hH : PontryaginDual (G ⧸ H) → dualAnnihilator H) =
      id :=
    funext fun ψ ↦ (quotientDualEquivDualAnnihilator hH).symm_apply_apply ψ
  rw [hcomp, Measure.map_id]

/-- Uniqueness of the pullback measure on `dualAnnihilator H`: any measure pushing forward to `ν`
under `dualAnnihilatorEquivQuotientDual hH` equals `annihilatorMeasure hH ν`. -/
theorem annihilatorMeasure_unique (hH : IsClosed (H : Set G))
    (ν : Measure (PontryaginDual (G ⧸ H))) (μ : Measure (dualAnnihilator H))
    (hμ : μ.map (dualAnnihilatorEquivQuotientDual hH) = ν) :
    μ = annihilatorMeasure hH ν := by
  rw [annihilatorMeasure_def, ← hμ,
    Measure.map_map (ContinuousMapClass.map_continuous
        (quotientDualEquivDualAnnihilator hH)).measurable
      (ContinuousMapClass.map_continuous
        (dualAnnihilatorEquivQuotientDual hH)).measurable]
  have hcomp :
      (quotientDualEquivDualAnnihilator hH : PontryaginDual (G ⧸ H) → dualAnnihilator H) ∘
        (dualAnnihilatorEquivQuotientDual hH : dualAnnihilator H → PontryaginDual (G ⧸ H)) =
      id :=
    funext fun χ ↦ (quotientDualEquivDualAnnihilator hH).apply_symm_apply χ
  rw [hcomp, Measure.map_id]

/-- Left invariance of `annihilatorMeasure hH ν` when `ν` is left invariant. -/
instance annihilatorMeasure_isMulLeftInvariant (hH : IsClosed (H : Set G))
    (ν : Measure (PontryaginDual (G ⧸ H))) [ν.IsMulLeftInvariant] :
    (annihilatorMeasure hH ν).IsMulLeftInvariant := by
  rw [annihilatorMeasure_def]
  have : MeasurableMul (dualAnnihilator H) :=
    ⟨fun c ↦ (continuous_const_mul c).measurable, fun c ↦ (continuous_mul_const c).measurable⟩
  exact MeasureTheory.isMulLeftInvariant_map
    (quotientDualEquivDualAnnihilator hH).toMulHom
    (ContinuousMapClass.map_continuous (quotientDualEquivDualAnnihilator hH)).measurable
    (quotientDualEquivDualAnnihilator hH).surjective

/-- Positivity on nonempty open sets for `annihilatorMeasure hH ν` when `ν` is open-positive. -/
instance annihilatorMeasure_isOpenPosMeasure (hH : IsClosed (H : Set G))
    (ν : Measure (PontryaginDual (G ⧸ H))) [ν.IsOpenPosMeasure] :
    (annihilatorMeasure hH ν).IsOpenPosMeasure := by
  rw [annihilatorMeasure_def]
  exact (ContinuousMapClass.map_continuous
    (quotientDualEquivDualAnnihilator hH)).isOpenPosMeasure_map
      (quotientDualEquivDualAnnihilator hH).surjective

/-- Finiteness on compact sets for `annihilatorMeasure hH ν` when `ν` is finite on compacts. -/
instance annihilatorMeasure_isFiniteMeasureOnCompacts (hH : IsClosed (H : Set G))
    (ν : Measure (PontryaginDual (G ⧸ H))) [IsFiniteMeasureOnCompacts ν] :
    IsFiniteMeasureOnCompacts (annihilatorMeasure hH ν) := by
  rw [annihilatorMeasure_def]
  exact Measure.IsFiniteMeasureOnCompacts.map ν (quotientDualEquivDualAnnihilator hH).toHomeomorph

/-- `annihilatorMeasure hH ν` is a Haar measure whenever `ν` is a Haar measure. -/
instance annihilatorMeasure_isHaarMeasure (hH : IsClosed (H : Set G))
    (ν : Measure (PontryaginDual (G ⧸ H))) [ν.IsHaarMeasure] :
    (annihilatorMeasure hH ν).IsHaarMeasure := by
  rw [annihilatorMeasure_def]
  exact (quotientDualEquivDualAnnihilator hH).isHaarMeasure_map ν

/-- `annihilatorMeasure hH ν` is regular whenever `ν` is regular. -/
instance annihilatorMeasure_regular (hH : IsClosed (H : Set G))
    (ν : Measure (PontryaginDual (G ⧸ H))) [ν.Regular] :
    (annihilatorMeasure hH ν).Regular := by
  rw [annihilatorMeasure_def]
  exact Measure.Regular.map (μ := ν) (quotientDualEquivDualAnnihilator hH).toHomeomorph

/-- Change-of-variables formula for Bochner integrals with respect to `annihilatorMeasure hH ν`. -/
theorem integral_annihilatorMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hH : IsClosed (H : Set G)) (ν : Measure (PontryaginDual (G ⧸ H)))
    (F : dualAnnihilator H → E) :
    ∫ χ : dualAnnihilator H, F χ ∂(annihilatorMeasure hH ν) =
      ∫ ψ : PontryaginDual (G ⧸ H), F (quotientDualEquivDualAnnihilator hH ψ) ∂ν := by
  have h := MeasureTheory.integral_map_equiv (μ := ν)
    (quotientDualEquivDualAnnihilator hH).toHomeomorph.toMeasurableEquiv F
  have hcoe :
      ((quotientDualEquivDualAnnihilator hH).toHomeomorph.toMeasurableEquiv :
        PontryaginDual (G ⧸ H) → dualAnnihilator H) =
      quotientDualEquivDualAnnihilator hH :=
    rfl
  rw [hcoe] at h
  exact h

/-- Integrability criterion with respect to `annihilatorMeasure hH ν`. -/
theorem integrable_annihilatorMeasure_iff {E : Type*} [NormedAddCommGroup E]
    (hH : IsClosed (H : Set G)) (ν : Measure (PontryaginDual (G ⧸ H)))
    (F : dualAnnihilator H → E) :
    Integrable F (annihilatorMeasure hH ν) ↔
      Integrable (fun ψ : PontryaginDual (G ⧸ H) ↦
        F (quotientDualEquivDualAnnihilator hH ψ)) ν := by
  have h := MeasureTheory.integrable_map_equiv (μ := ν)
    (quotientDualEquivDualAnnihilator hH).toHomeomorph.toMeasurableEquiv F
  have hcoe :
      ((quotientDualEquivDualAnnihilator hH).toHomeomorph.toMeasurableEquiv :
        PontryaginDual (G ⧸ H) → dualAnnihilator H) =
      quotientDualEquivDualAnnihilator hH :=
    rfl
  rw [hcoe] at h
  exact h

end Borel

end AnnihilatorMeasure

end PontryaginDual
