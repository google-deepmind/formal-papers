module

public import PaperLib.Topology.MetricSpace.CompatibleMetric.Defs
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.Metrizable.CompletelyMetrizable

import Mathlib.Topology.MetricSpace.Polish

/-!
# Homeomorphism Invariance, Boundary Cases, and Ishiki's Conjecture on `CompatibleMetric`

This module establishes homeomorphism invariance of the extended metric space
`(PaperLib.TopologicalSpace.CompatibleMetric X, supEDist)`, formulates Yoshito Ishiki's open
conjecture on the non-complete-metrizability of `CompatibleMetric D` for discrete spaces of
cardinality `ℵ₁`, and proves unconditional complete metrizability in the finite/subsingleton
boundary cases.

## Main declarations

- `PaperLib.Homeomorph.compatibleMetricIsometryEquiv`,
  `PaperLib.Homeomorph.compatibleMetricIsometryEquiv_apply`,
  `PaperLib.Homeomorph.compatibleMetricIsometryEquiv_symm_apply`,
  `PaperLib.Homeomorph.isBounded_compatibleMetricIsometryEquiv_iff`,
  `PaperLib.Homeomorph.isBounded_univ_compatibleMetricIsometryEquiv_iff`,
  `PaperLib.Homeomorph.isComplete_compatibleMetricIsometryEquiv_iff`:
  isometric equivalence `CompatibleMetric X ≃ᵢ CompatibleMetric Y` induced by a homeomorphism
  `X ≃ₜ Y`, preserving boundedness and completeness.
- `PaperLib.TopologicalSpace.CompatibleMetric.UncountableDiscreteConjecture`,
  `PaperLib.TopologicalSpace.CompatibleMetric.uncountableDiscreteConjecture_def`,
  `PaperLib.TopologicalSpace.CompatibleMetric.uncountableDiscreteConjecture_iff`,
  `PaperLib.TopologicalSpace.CompatibleMetric.uncountableDiscreteConjecture_iff_out`:
  Ishiki's conjecture (Yoshito Ishiki, *An isometric extensor of metrics*, 2024) asserting that for
  any discrete space `D` of cardinality `ℵ₁`, `(CompatibleMetric D, supEDist)` is not completely
  metrizable, together with its equivalence to the single canonical discrete space
  `(Cardinal.aleph 1).out` equipped with `⊥`.
- `PaperLib.TopologicalSpace.CompatibleMetric.isCompletelyMetrizableSpace_of_subsingleton`,
  `PaperLib.TopologicalSpace.CompatibleMetric.compatibleMetricBoolIsometryEquiv`,
  `PaperLib.TopologicalSpace.CompatibleMetric.isCompletelyMetrizableSpace_bool`:
  unconditional complete metrizability of `CompatibleMetric X` whenever `X` is a subsingleton or
  `X = Bool` (via `CompatibleMetric Bool ≃ᵢ Set.Ioi (0 : ℝ)`).
-/

public section

open Filter Set Topology
open scoped Cardinal ENNReal

universe u v

namespace PaperLib.Homeomorph

open PaperLib.TopologicalSpace (CompatibleMetric)
open PaperLib.TopologicalSpace.CompatibleMetric

/-- A homeomorphism `h : X ≃ₜ Y` induces a surjective isometry
`CompatibleMetric X ≃ᵢ CompatibleMetric Y` by pushforward along `h` (pullback along `h.symm`). -/
@[expose]
noncomputable def compatibleMetricIsometryEquiv {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (h : X ≃ₜ Y) :
    CompatibleMetric X ≃ᵢ CompatibleMetric Y where
  toFun d := PaperLib.Topology.IsEmbedding.comapCompatibleMetric h.symm.isEmbedding d
  invFun e := PaperLib.Topology.IsEmbedding.comapCompatibleMetric h.isEmbedding e
  left_inv d := by
    ext x₁ x₂
    simp
  right_inv e := by
    ext y₁ y₂
    simp
  isometry_toFun d₁ d₂ := by
    simp only [CompatibleMetric.edist_eq_supEDist, CompatibleMetric.supEDist_def]
    refine le_antisymm (iSup_le fun p ↦ ?_) (iSup_le fun q ↦ ?_)
    · exact le_iSup (fun q : X × X ↦ ENNReal.ofReal |d₁ q.1 q.2 - d₂ q.1 q.2|)
        (h.symm p.1, h.symm p.2)
    · refine le_trans ?_ (le_iSup (fun p : Y × Y ↦
        ENNReal.ofReal
          |(PaperLib.Topology.IsEmbedding.comapCompatibleMetric h.symm.isEmbedding d₁) p.1 p.2 -
            (PaperLib.Topology.IsEmbedding.comapCompatibleMetric h.symm.isEmbedding d₂) p.1 p.2|)
        (h q.1, h q.2))
      simp

/-- Pointwise evaluation of `PaperLib.Homeomorph.compatibleMetricIsometryEquiv`. -/
@[simp]
lemma compatibleMetricIsometryEquiv_apply {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) (d : CompatibleMetric X) (y₁ y₂ : Y) :
    compatibleMetricIsometryEquiv h d y₁ y₂ = d (h.symm y₁) (h.symm y₂) :=
  rfl

/-- Pointwise evaluation of `(PaperLib.Homeomorph.compatibleMetricIsometryEquiv h).symm`. -/
@[simp]
lemma compatibleMetricIsometryEquiv_symm_apply {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) (e : CompatibleMetric Y) (x₁ x₂ : X) :
    (compatibleMetricIsometryEquiv h).symm e x₁ x₂ = e (h x₁) (h x₂) :=
  rfl

/-- `PaperLib.Homeomorph.compatibleMetricIsometryEquiv` preserves boundedness of subsets. -/
theorem isBounded_compatibleMetricIsometryEquiv_iff {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (h : X ≃ₜ Y) (d : CompatibleMetric X)
    (s : Set X) :
    (compatibleMetricIsometryEquiv h d).IsBounded (h '' s) ↔ d.IsBounded s := by
  rw [CompatibleMetric.isBounded_iff, CompatibleMetric.isBounded_iff]
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
    have h1 := hC (h x₁) (mem_image_of_mem h hx₁) (h x₂) (mem_image_of_mem h hx₂)
    simpa using h1
  · rintro ⟨C, hC⟩
    refine ⟨C, fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
    rcases hy₁ with ⟨x₁, hx₁, rfl⟩
    rcases hy₂ with ⟨x₂, hx₂, rfl⟩
    simpa using hC x₁ hx₁ x₂ hx₂

/-- `PaperLib.Homeomorph.compatibleMetricIsometryEquiv` preserves global boundedness on
`Set.univ`. -/
theorem isBounded_univ_compatibleMetricIsometryEquiv_iff {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (h : X ≃ₜ Y) (d : CompatibleMetric X) :
    (compatibleMetricIsometryEquiv h d).IsBounded univ ↔ d.IsBounded univ := by
  have himg : h '' (univ : Set X) = (univ : Set Y) := by
    rw [image_univ, h.surjective.range_eq]
  simpa [himg] using isBounded_compatibleMetricIsometryEquiv_iff h d univ

/-- `PaperLib.Homeomorph.compatibleMetricIsometryEquiv` preserves completeness of compatible
metrics. -/
theorem isComplete_compatibleMetricIsometryEquiv_iff {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (h : X ≃ₜ Y) (d : CompatibleMetric X) :
    (compatibleMetricIsometryEquiv h d).IsComplete ↔ d.IsComplete := by
  refine ⟨fun hd ↦ ?_,
    fun hd ↦ PaperLib.Topology.IsClosedEmbedding.comapCompatibleMetric_isComplete
      h.symm.isClosedEmbedding hd⟩
  have heq :
      PaperLib.Topology.IsEmbedding.comapCompatibleMetric h.isEmbedding
        (compatibleMetricIsometryEquiv h d) = d :=
    (compatibleMetricIsometryEquiv h).symm_apply_apply d
  rw [← heq]
  exact PaperLib.Topology.IsClosedEmbedding.comapCompatibleMetric_isComplete
    h.isClosedEmbedding hd

end PaperLib.Homeomorph

namespace PaperLib.TopologicalSpace.CompatibleMetric

open _root_.TopologicalSpace (IsCompletelyMetrizableSpace)

section IshikiConjecture

/-- **Ishiki's conjecture on uncountable discrete metric spaces**: for any discrete topological
space `D` of cardinality `ℵ₁`, the space `(CompatibleMetric D, supEDist)` of compatible metrics is
not completely metrizable.

Reference: Yoshito Ishiki, *An isometric extensor of metrics* (2024). -/
@[expose]
def UncountableDiscreteConjecture : Prop :=
  ∀ (D : Type u) [TopologicalSpace D] [DiscreteTopology D],
    #D = Cardinal.aleph 1 → ¬ IsCompletelyMetrizableSpace (CompatibleMetric D)

/-- Definitional unfolding of
`PaperLib.TopologicalSpace.CompatibleMetric.UncountableDiscreteConjecture`. -/
lemma uncountableDiscreteConjecture_def :
    UncountableDiscreteConjecture.{u} =
      (∀ (D : Type u) [TopologicalSpace D] [DiscreteTopology D],
        #D = Cardinal.aleph 1 → ¬ IsCompletelyMetrizableSpace (CompatibleMetric D)) :=
  rfl

/-- Characterization of
`PaperLib.TopologicalSpace.CompatibleMetric.UncountableDiscreteConjecture`. -/
@[grind =]
lemma uncountableDiscreteConjecture_iff :
    UncountableDiscreteConjecture.{u} ↔
      ∀ (D : Type u) [TopologicalSpace D] [DiscreteTopology D],
        #D = Cardinal.aleph 1 → ¬ IsCompletelyMetrizableSpace (CompatibleMetric D) :=
  Iff.rfl

/-- Equivalence between the universal formulation of
`PaperLib.TopologicalSpace.CompatibleMetric.UncountableDiscreteConjecture` in universe `u` and
non-complete-metrizability for the single canonical discrete space `(Cardinal.aleph.{u} 1).out`
equipped with `⊥ : TopologicalSpace _`. -/
theorem uncountableDiscreteConjecture_iff_out :
    UncountableDiscreteConjecture.{u} ↔
      (let _ : TopologicalSpace (Cardinal.aleph.{u} 1).out := ⊥
       ¬ IsCompletelyMetrizableSpace (CompatibleMetric (Cardinal.aleph.{u} 1).out)) := by
  constructor
  · intro h
    let _ : TopologicalSpace (Cardinal.aleph.{u} 1).out := ⊥
    have _ : DiscreteTopology (Cardinal.aleph.{u} 1).out := ⟨rfl⟩
    exact h (Cardinal.aleph.{u} 1).out (Cardinal.mk_out (Cardinal.aleph.{u} 1))
  · intro h D tD hdisc hcard
    let _ : TopologicalSpace (Cardinal.aleph.{u} 1).out := ⊥
    have _ : DiscreteTopology (Cardinal.aleph.{u} 1).out := ⟨rfl⟩
    have hcard' : #D = #((Cardinal.aleph.{u} 1).out) :=
      hcard.trans (Cardinal.mk_out (Cardinal.aleph.{u} 1)).symm
    obtain ⟨e⟩ := Cardinal.eq.mp hcard'
    let he : D ≃ₜ (Cardinal.aleph.{u} 1).out :=
      { toEquiv := e
        continuous_toFun := continuous_of_discreteTopology
        continuous_invFun := continuous_of_discreteTopology }
    intro hcm
    let e' := (PaperLib.Homeomorph.compatibleMetricIsometryEquiv he).symm.toHomeomorph
    have _ := e'.isClosedEmbedding.IsCompletelyMetrizableSpace
    exact h ‹_›

end IshikiConjecture

section BoundaryCases

/-- If `X` is a subsingleton, then `CompatibleMetric X` has at most one element and is completely
metrizable. -/
theorem isCompletelyMetrizableSpace_of_subsingleton (X : Type*) [TopologicalSpace X]
    [Subsingleton X] :
    IsCompletelyMetrizableSpace (CompatibleMetric X) := by
  have hsub : Subsingleton (CompatibleMetric X) := by
    refine ⟨fun d e ↦ ?_⟩
    ext x y
    rw [Subsingleton.elim x y, d.dist_self, e.dist_self]
  let m : MetricSpace (CompatibleMetric X) :=
    EMetricSpace.toMetricSpace fun d e ↦ by
      rw [Subsingleton.elim d e, edist_self]
      exact ENNReal.zero_ne_top
  have hcomp : @CompleteSpace (CompatibleMetric X) m.toUniformSpace := by
    refine @_root_.Metric.complete_of_cauchySeq_tendsto (CompatibleMetric X) m.toPseudoMetricSpace
      fun u _ ↦ ⟨u 0, ?_⟩
    have hu : u = fun _ ↦ u 0 := funext fun n ↦ Subsingleton.elim (u n) (u 0)
    rw [hu]
    exact tendsto_const_nhds
  exact @MetricSpace.toIsCompletelyMetrizableSpace (CompatibleMetric X) m hcomp

/-- Explicit isometry equivalence between `CompatibleMetric Bool` and the open positive ray
`Set.Ioi (0 : ℝ)`, sending `d ↦ d false true`. -/
@[expose]
noncomputable def compatibleMetricBoolIsometryEquiv :
    CompatibleMetric Bool ≃ᵢ Set.Ioi (0 : ℝ) where
  toFun d := ⟨d false true, d.dist_pos'.mpr Bool.false_ne_true⟩
  invFun r :=
    ofDiscrete (fun a b : Bool ↦ if a = b then 0 else r.val)
      (fun a ↦ by simp)
      (fun a b h ↦ by
        by_cases hab : a = b
        · exact hab
        · simp only [hab, ↓reduceIte] at h
          exact (r.property.ne' h).elim)
      (fun a b ↦ by
        by_cases hab : a = b <;> simp [hab, eq_comm])
      (fun a b c ↦ by
        have hr0 : 0 ≤ r.val := r.property.le
        by_cases a = b <;> by_cases b = c <;> by_cases a = c <;> simp_all)
      (fun a ↦ ⟨r.val, r.property, fun b hb ↦ by simp [hb.symm]⟩)
  left_inv d := by
    ext a b
    cases a <;> cases b
    · simp
    · simp
    · simp [d.dist_comm]
    · simp
  right_inv r := by
    ext
    simp
  isometry_toFun d₁ d₂ := by
    rw [edist_eq_supEDist, supEDist_def, Subtype.edist_eq, edist_dist, Real.dist_eq]
    refine le_antisymm ?_ (iSup_le fun p ↦ ?_)
    · exact le_iSup
        (fun q : Bool × Bool ↦ ENNReal.ofReal |d₁ q.1 q.2 - d₂ q.1 q.2|) (false, true)
    · rcases p with ⟨a, b⟩
      cases a <;> cases b
      · simp
      · rfl
      · simp [d₁.dist_comm true false, d₂.dist_comm true false]
      · simp

/-- Pointwise evaluation of
`PaperLib.TopologicalSpace.CompatibleMetric.compatibleMetricBoolIsometryEquiv`. -/
@[simp]
lemma compatibleMetricBoolIsometryEquiv_apply (d : CompatibleMetric Bool) :
    (compatibleMetricBoolIsometryEquiv d : ℝ) = d false true :=
  rfl

/-- `CompatibleMetric Bool` is completely metrizable, being isometric to the open subset
`Set.Ioi (0 : ℝ)` of `ℝ`. -/
theorem isCompletelyMetrizableSpace_bool :
    IsCompletelyMetrizableSpace (CompatibleMetric Bool) := by
  have hIoi : IsCompletelyMetrizableSpace (Set.Ioi (0 : ℝ)) :=
    (isOpen_Ioi : IsOpen (Set.Ioi (0 : ℝ))).isCompletelyMetrizableSpace
  exact compatibleMetricBoolIsometryEquiv.toHomeomorph.isClosedEmbedding.IsCompletelyMetrizableSpace

end BoundaryCases

end PaperLib.TopologicalSpace.CompatibleMetric
