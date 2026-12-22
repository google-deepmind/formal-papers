module

public import PaperLib.Topology.SurfaceMappingClass.Defs

import TauCeti.Topology.Circle.Degree
import TauCeti.Topology.Homotopy.AddCircle
import TauCeti.Topology.Homotopy.AmbientIsotopyConj

/-!
# Essential Simple Closed Curves, Geometric Intersection Numbers, and the Curve Graph

Point-set and combinatorial foundations of simple closed curves, essential simple closed curves,
ambient-isotopy classes with the canonical `Homeomorph.MappingClassGroup` action, geometric
intersection numbers, and the curve graph $\mathcal{C}(X)$.

## Main declarations

- `TopologicalSpace.IsSimpleClosedCurve`, `TopologicalSpace.IsEssentialSimpleClosedCurve`,
  `Homeomorph.isSimpleClosedCurve_image_iff`, `Homeomorph.isEssentialSimpleClosedCurve_image_iff`,
  `TopologicalSpace.not_isEssentialSimpleClosedCurve_of_simplyConnectedSpace`,
  `TopologicalSpace.torusMeridianCurve`, `TopologicalSpace.torusLongitudeCurve`,
  `TopologicalSpace.isEssentialSimpleClosedCurve_torusMeridianCurve`,
  `TopologicalSpace.isEssentialSimpleClosedCurve_torusLongitudeCurve`
- `TopologicalSpace.IsAmbientlyIsotopicSet`, `TopologicalSpace.essentialCurveSetoid`,
  `TopologicalSpace.EssentialCurveClass`, `TopologicalSpace.EssentialCurveClass.mk`,
  `TopologicalSpace.EssentialCurveClass.congr`, `TopologicalSpace.EssentialCurveClass.congrHom`,
  `TopologicalSpace.EssentialCurveClass.instMulActionMappingClassGroup`
- `TopologicalSpace.geomIntersectionNum`, `TopologicalSpace.geomIntersectionNum_symm`,
  `TopologicalSpace.geomIntersectionNum_eq_zero_iff`, `TopologicalSpace.geomIntersectionNum_smul`,
  `TopologicalSpace.geomIntersectionNum_congr`, `TopologicalSpace.curveGraph`,
  `TopologicalSpace.curveGraphCongrIso`, `TopologicalSpace.curveGraphSmulIso`

## References

* Sobirjon Shoyimardonov, *Stability and Bifurcation in a Discrete Phytoplankton-Zooplankton
  Model with Holling-Type Toxic Effects*, arXiv:2505.20717 (2025) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Set Topology
open scoped unitInterval

namespace TopologicalSpace

/-! ### 1. Simple Closed Curves and Essential Simple Closed Curves -/

section SimpleClosedCurves
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A subset `C ⊆ X` is a *simple closed curve* if it is homeomorphic to `Circle`. -/
def IsSimpleClosedCurve (C : Set X) : Prop := Nonempty (Circle ≃ₜ C)

/-- Characterization of `IsSimpleClosedCurve`. -/
@[grind =] theorem isSimpleClosedCurve_iff {C : Set X} :
    IsSimpleClosedCurve C ↔ Nonempty (Circle ≃ₜ C) := Iff.rfl

/-- Images of simple closed curves under homeomorphisms are simple closed curves. -/
theorem IsSimpleClosedCurve.image (e : X ≃ₜ Y) {C : Set X} (hC : IsSimpleClosedCurve C) :
    IsSimpleClosedCurve (e '' C) := by obtain ⟨φ⟩ := hC; exact ⟨φ.trans (e.image C)⟩

/-- Homeomorphism invariance of `IsSimpleClosedCurve`. -/
@[simp] theorem _root_.Homeomorph.isSimpleClosedCurve_image_iff (e : X ≃ₜ Y) {C : Set X} :
    IsSimpleClosedCurve (e '' C) ↔ IsSimpleClosedCurve C :=
  ⟨fun h ↦ by simpa [Set.image_image] using h.image e.symm, fun h ↦ h.image e⟩

private lemma range_coe_homeomorph {C : Set X} (φ : Circle ≃ₜ C) :
    Set.range (fun z : Circle ↦ (φ z : X)) = C := by
  ext x; exact ⟨fun ⟨z, hz⟩ ↦ hz ▸ (φ z).property,
    fun hx ↦ ⟨φ.symm ⟨x, hx⟩, congrArg Subtype.val (φ.apply_symm_apply ⟨x, hx⟩)⟩⟩

/-- Every simple closed curve is compact. -/
theorem IsSimpleClosedCurve.isCompact {C : Set X} (hC : IsSimpleClosedCurve C) : IsCompact C := by
  obtain ⟨φ⟩ := hC; rw [← range_coe_homeomorph φ]
  exact isCompact_range (continuous_subtypeVal.comp φ.continuous)

/-- Every simple closed curve is connected. -/
theorem IsSimpleClosedCurve.isConnected {C : Set X} (hC : IsSimpleClosedCurve C) :
    IsConnected C := by
  obtain ⟨φ⟩ := hC; rw [← range_coe_homeomorph φ]
  exact isConnected_range (continuous_subtypeVal.comp φ.continuous)

/-- Every simple closed curve is nonempty. -/
theorem IsSimpleClosedCurve.nonempty {C : Set X} (hC : IsSimpleClosedCurve C) : C.Nonempty :=
  hC.isConnected.nonempty

/-- A subset `C ⊆ X` is an *essential simple closed curve* if it is a simple closed curve whose
inclusion `C → X` is not null-homotopic in `X`. -/
def IsEssentialSimpleClosedCurve (C : Set X) : Prop :=
  IsSimpleClosedCurve C ∧
    ¬ ∃ x : X, (⟨Subtype.val, continuous_subtypeVal⟩ : C(C, X)).Homotopic
      (ContinuousMap.const C x)

/-- Characterization of `IsEssentialSimpleClosedCurve`. -/
@[grind =] theorem isEssentialSimpleClosedCurve_iff {C : Set X} :
    IsEssentialSimpleClosedCurve C ↔
      IsSimpleClosedCurve C ∧
        ¬ ∃ x : X, (⟨Subtype.val, continuous_subtypeVal⟩ : C(C, X)).Homotopic
          (ContinuousMap.const C x) := Iff.rfl

private lemma nullhomotopic_val_image (e : X ≃ₜ Y) {C : Set X} {x : X}
    (h : (⟨Subtype.val, continuous_subtypeVal⟩ : C(C, X)).Homotopic (ContinuousMap.const C x)) :
    (⟨Subtype.val, continuous_subtypeVal⟩ : C((e '' C : Set Y), Y)).Homotopic
      (ContinuousMap.const (e '' C : Set Y) (e x)) := by
  obtain ⟨H⟩ := h
  refine ⟨⟨⟨fun p ↦ e (H (p.1, (e.image C).symm p.2)), by fun_prop⟩, fun y ↦ ?_, fun y ↦ ?_⟩⟩
  · change e (H (0, (e.image C).symm y)) = y.val; rw [H.apply_zero]; exact e.apply_symm_apply y.val
  · change e (H (1, (e.image C).symm y)) = e x; rw [H.apply_one]; rfl

/-- Images of essential simple closed curves under homeomorphisms are essential. -/
theorem IsEssentialSimpleClosedCurve.image (e : X ≃ₜ Y) {C : Set X}
    (hC : IsEssentialSimpleClosedCurve C) : IsEssentialSimpleClosedCurve (e '' C) := by
  refine ⟨hC.1.image e, fun ⟨y, hy⟩ ↦ hC.2 ⟨e.symm y, ?_⟩⟩
  have h1 := nullhomotopic_val_image e.symm hy
  rwa [show (e.symm : Y → X) '' (e '' C) = C from e.toEquiv.symm_image_image C] at h1

/-- Homeomorphism invariance of `IsEssentialSimpleClosedCurve`. -/
@[simp] theorem _root_.Homeomorph.isEssentialSimpleClosedCurve_image_iff (e : X ≃ₜ Y) {C : Set X} :
    IsEssentialSimpleClosedCurve (e '' C) ↔ IsEssentialSimpleClosedCurve C :=
  ⟨fun h ↦ by simpa [Set.image_image] using h.image e.symm, fun h ↦ h.image e⟩

/-- No subset of a simply connected space is an essential simple closed curve. -/
theorem not_isEssentialSimpleClosedCurve_of_simplyConnectedSpace [SimplyConnectedSpace X]
    (C : Set X) : ¬ IsEssentialSimpleClosedCurve C := by
  rintro ⟨⟨φ⟩, hnot⟩
  let e : AddCircle (1 : ℝ) ≃ₜ C := (AddCircle.homeomorphCircle one_ne_zero).trans φ
  let f : C(AddCircle (1 : ℝ), X) :=
    (⟨Subtype.val, continuous_subtypeVal⟩ : C(C, X)).comp e.toContinuousMap
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  obtain ⟨x, ⟨H⟩⟩ := ContinuousMap.nullhomotopic_addCircle_of_simplyConnectedSpace f
  refine hnot ⟨x, ⟨⟨⟨fun p ↦ H (p.1, e.symm p.2), by fun_prop⟩, fun p ↦ ?_, fun p ↦ ?_⟩⟩⟩
  · change H (0, e.symm p) = p.val
    rw [H.apply_zero]; exact congrArg Subtype.val (e.apply_symm_apply p)
  · change H (1, e.symm p) = x; rw [H.apply_one]; rfl

/-- The empty set is never a simple closed curve. -/
theorem not_isSimpleClosedCurve_empty : ¬ IsSimpleClosedCurve (∅ : Set X) :=
  fun h ↦ Set.not_nonempty_empty h.nonempty

/-- The empty set is never an essential simple closed curve. -/
theorem not_isEssentialSimpleClosedCurve_empty : ¬ IsEssentialSimpleClosedCurve (∅ : Set X) :=
  fun h ↦ not_isSimpleClosedCurve_empty h.1

/-- No singleton subset is a simple closed curve. -/
theorem not_isSimpleClosedCurve_singleton (x : X) : ¬ IsSimpleClosedCurve ({x} : Set X) := by
  rintro ⟨φ⟩; exact Circle.neg_ne_self 1 (φ.injective (Subsingleton.elim (φ 1) (φ (-1)))).symm

/-- No singleton subset is an essential simple closed curve. -/
theorem not_isEssentialSimpleClosedCurve_singleton (x : X) :
    ¬ IsEssentialSimpleClosedCurve ({x} : Set X) :=
  fun h ↦ not_isSimpleClosedCurve_singleton x h.1

/-- The standard meridian circle $S^1 \times \{1\}$ inside `Circle × Circle`. -/
noncomputable def torusMeridianCurve : Set (Circle × Circle) := Set.univ ×ˢ {(1 : Circle)}

/-- Definitional unfolding of `torusMeridianCurve`. -/
theorem torusMeridianCurve_def :
    torusMeridianCurve = (Set.univ ×ˢ {(1 : Circle)} : Set (Circle × Circle)) := rfl

/-- Membership characterization for `torusMeridianCurve`. -/
@[simp, grind =] theorem mem_torusMeridianCurve_iff {p : Circle × Circle} :
    p ∈ torusMeridianCurve ↔ p.2 = 1 := by simp [torusMeridianCurve]

/-- The standard longitude circle $\{1\} \times S^1$ inside `Circle × Circle`. -/
noncomputable def torusLongitudeCurve : Set (Circle × Circle) := {(1 : Circle)} ×ˢ Set.univ

/-- Definitional unfolding of `torusLongitudeCurve`. -/
theorem torusLongitudeCurve_def :
    torusLongitudeCurve = ({(1 : Circle)} ×ˢ Set.univ : Set (Circle × Circle)) := rfl

/-- Membership characterization for `torusLongitudeCurve`. -/
@[simp, grind =] theorem mem_torusLongitudeCurve_iff {p : Circle × Circle} :
    p ∈ torusLongitudeCurve ↔ p.1 = 1 := by simp [torusLongitudeCurve]

/-- Positive `[Nontrivial]` witness: `torusMeridianCurve` is an essential simple closed curve. -/
theorem isEssentialSimpleClosedCurve_torusMeridianCurve :
    IsEssentialSimpleClosedCurve torusMeridianCurve := by
  refine ⟨⟨⟨⟨fun a ↦ ⟨(a, 1), by simp⟩, fun p ↦ p.val.1, fun _ ↦ rfl, fun ⟨⟨_, _⟩, hb⟩ ↦
      Subtype.ext (Prod.ext rfl (mem_torusMeridianCurve_iff.mp hb).symm)⟩,
      Continuous.subtype_mk (continuous_id.prodMk continuous_const) (fun _ ↦ by simp),
      by fun_prop⟩⟩, ?_⟩
  rintro ⟨x, ⟨H⟩⟩
  let F : C(I × I, Circle) :=
    ⟨fun p ↦ (H (p.1, ⟨(Circle.expLoop p.2, 1), by simp⟩)).1, by fun_prop⟩
  have hdeg : Circle.degree Circle.expLoop = Circle.degree (Path.refl x.1) := by
    refine Circle.degree_eq_of_homotopy _ _ F (fun t ↦ ?_) (fun t ↦ ?_) (fun s ↦ ?_)
    · change (H (0, ⟨(Circle.expLoop t, 1), by simp⟩)).1 = Circle.expLoop t; rw [H.apply_zero]; rfl
    · change (H (1, ⟨(Circle.expLoop t, 1), by simp⟩)).1 = x.1; rw [H.apply_one]; rfl
    · change (H (s, ⟨(Circle.expLoop 0, 1), by simp⟩)).1 =
        (H (s, ⟨(Circle.expLoop 1, 1), by simp⟩)).1
      simp only [Circle.expLoop_apply, Set.Icc.coe_zero, mul_zero, Circle.exp_zero,
        Set.Icc.coe_one, mul_one, Circle.exp_two_pi]
  rw [Circle.degree_expLoop, Circle.degree_refl] at hdeg; exact one_ne_zero hdeg

/-- Positive `[Nontrivial]` witness: `torusLongitudeCurve` is an essential simple closed curve. -/
theorem isEssentialSimpleClosedCurve_torusLongitudeCurve :
    IsEssentialSimpleClosedCurve torusLongitudeCurve := by
  have himg : (Homeomorph.prodComm Circle Circle : Circle × Circle → Circle × Circle) ''
      torusMeridianCurve = torusLongitudeCurve := by
    ext ⟨a, b⟩; simp [Homeomorph.prodComm, eq_comm]
  exact himg ▸ isEssentialSimpleClosedCurve_torusMeridianCurve.image
    (Homeomorph.prodComm Circle Circle)

/-- Negative `[Nontrivial]` witness on `Circle × Circle`: `∅` is not essential. -/
theorem not_isEssentialSimpleClosedCurve_empty_torus :
    ¬ IsEssentialSimpleClosedCurve (∅ : Set (Circle × Circle)) :=
  not_isEssentialSimpleClosedCurve_empty

/-- Negative `[Nontrivial]` witness on `Circle × Circle`: `{(1, 1)}` is not essential. -/
theorem not_isEssentialSimpleClosedCurve_singleton_one_torus :
    ¬ IsEssentialSimpleClosedCurve ({((1 : Circle), (1 : Circle))} : Set (Circle × Circle)) :=
  not_isEssentialSimpleClosedCurve_singleton ((1 : Circle), (1 : Circle))

end SimpleClosedCurves

/-! ### 2. Ambient-Isotopy Classes of Essential Curves and `MappingClassGroup` Action -/

section AmbientIsotopy
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Two subsets `C₁, C₂ ⊆ X` are *ambiently isotopic* if some ambient isotopy `Φ` of `X` satisfies
`Φ.finalHomeomorph '' C₁ = C₂`. -/
def IsAmbientlyIsotopicSet (C₁ C₂ : Set X) : Prop :=
  ∃ Φ : TauCeti.AmbientIsotopy X, Φ.finalHomeomorph '' C₁ = C₂

/-- Characterization of `IsAmbientlyIsotopicSet`. -/
@[grind =] theorem isAmbientlyIsotopicSet_iff {C₁ C₂ : Set X} :
    IsAmbientlyIsotopicSet C₁ C₂ ↔
      ∃ Φ : TauCeti.AmbientIsotopy X, Φ.finalHomeomorph '' C₁ = C₂ := Iff.rfl

/-- Reflexivity of `IsAmbientlyIsotopicSet`. -/
theorem IsAmbientlyIsotopicSet.refl (C : Set X) : IsAmbientlyIsotopicSet C C :=
  ⟨TauCeti.AmbientIsotopy.refl X, by simp⟩

/-- Symmetry of `IsAmbientlyIsotopicSet`. -/
theorem IsAmbientlyIsotopicSet.symm {C₁ C₂ : Set X} (h : IsAmbientlyIsotopicSet C₁ C₂) :
    IsAmbientlyIsotopicSet C₂ C₁ := by
  obtain ⟨Φ, rfl⟩ := h
  exact ⟨Φ.symm, by
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_symm]
    exact Φ.finalHomeomorph.toEquiv.symm_image_image C₁⟩

/-- Transitivity of `IsAmbientlyIsotopicSet`. -/
theorem IsAmbientlyIsotopicSet.trans {C₁ C₂ C₃ : Set X}
    (h₁₂ : IsAmbientlyIsotopicSet C₁ C₂) (h₂₃ : IsAmbientlyIsotopicSet C₂ C₃) :
    IsAmbientlyIsotopicSet C₁ C₃ := by
  obtain ⟨Φ, rfl⟩ := h₁₂; obtain ⟨Ψ, rfl⟩ := h₂₃
  refine ⟨Φ.trans Ψ, ?_⟩
  rw [TauCeti.AmbientIsotopy.finalHomeomorph_trans]
  exact Set.image_comp Ψ.finalHomeomorph Φ.finalHomeomorph C₁

/-- Homeomorphism transport of `IsAmbientlyIsotopicSet`. -/
theorem IsAmbientlyIsotopicSet.image (e : X ≃ₜ Y) {C₁ C₂ : Set X}
    (h : IsAmbientlyIsotopicSet C₁ C₂) : IsAmbientlyIsotopicSet (e '' C₁) (e '' C₂) := by
  obtain ⟨Φ, rfl⟩ := h; refine ⟨Φ.transport e, ?_⟩
  rw [TauCeti.AmbientIsotopy.finalHomeomorph_transport]
  ext y; simp only [mem_image, Homeomorph.trans_apply]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hy⟩ ↦
      ⟨Φ.finalHomeomorph x, ⟨x, hx, rfl⟩, by rwa [e.symm_apply_apply] at hy⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, hy⟩ ↦ ⟨e x, ⟨x, hx, rfl⟩, by rw [e.symm_apply_apply]; exact hy⟩⟩

/-- Homeomorphism invariance of `IsAmbientlyIsotopicSet`. -/
@[simp] theorem _root_.Homeomorph.isAmbientlyIsotopicSet_image_iff (e : X ≃ₜ Y) {C₁ C₂ : Set X} :
    IsAmbientlyIsotopicSet (e '' C₁) (e '' C₂) ↔ IsAmbientlyIsotopicSet C₁ C₂ :=
  ⟨fun h ↦ by simpa [Set.image_image] using h.image e.symm, fun h ↦ h.image e⟩

end AmbientIsotopy

/-- Equivalence relation of ambient isotopy on essential simple closed curves in `X`. -/
def essentialCurveSetoid (X : Type*) [TopologicalSpace X] :
    Setoid {C : Set X // IsEssentialSimpleClosedCurve C} where
  r C₁ C₂ := IsAmbientlyIsotopicSet C₁.val C₂.val
  iseqv := ⟨fun C ↦ .refl C.val, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- The type of ambient-isotopy classes of essential simple closed curves in `X`. -/
def EssentialCurveClass (X : Type*) [TopologicalSpace X] : Type _ :=
  Quotient (essentialCurveSetoid X)

namespace EssentialCurveClass

section Basic
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Quotient constructor assigning to an essential simple closed curve its ambient-isotopy class. -/
def mk (C : Set X) (hC : IsEssentialSimpleClosedCurve C) : EssentialCurveClass X :=
  Quotient.mk (essentialCurveSetoid X) ⟨C, hC⟩

/-- Every element of `EssentialCurveClass X` is represented by an essential simple closed curve. -/
theorem mk_surjective (α : EssentialCurveClass X) :
    ∃ (C : Set X) (hC : IsEssentialSimpleClosedCurve C), mk C hC = α := by
  obtain ⟨⟨C, hC⟩, rfl⟩ := Quotient.exists_rep α; exact ⟨C, hC, rfl⟩

/-- Two curves define the same class iff they are ambiently isotopic. -/
@[simp, grind =] theorem mk_eq_mk_iff {C₁ C₂ : Set X}
    {h₁ : IsEssentialSimpleClosedCurve C₁} {h₂ : IsEssentialSimpleClosedCurve C₂} :
    mk C₁ h₁ = mk C₂ h₂ ↔ IsAmbientlyIsotopicSet C₁ C₂ :=
  Quotient.eq (r := essentialCurveSetoid X)

/-- Homeomorphism transport equivalence `EssentialCurveClass X ≃ EssentialCurveClass Y`. -/
noncomputable def congr (e : X ≃ₜ Y) : EssentialCurveClass X ≃ EssentialCurveClass Y where
  toFun := Quotient.lift (fun C ↦ mk (e '' C.val) (C.property.image e)) fun _ _ h ↦
    mk_eq_mk_iff.mpr (h.image e)
  invFun := Quotient.lift (fun C ↦ mk (e.symm '' C.val) (C.property.image e.symm)) fun _ _ h ↦
    mk_eq_mk_iff.mpr (h.image e.symm)
  left_inv α := by
    obtain ⟨C, hC, rfl⟩ := mk_surjective α; change mk (e.symm '' (e '' C)) _ = mk C hC
    rw [mk_eq_mk_iff, Set.image_image]; simpa using IsAmbientlyIsotopicSet.refl C
  right_inv β := by
    obtain ⟨C, hC, rfl⟩ := mk_surjective β; change mk (e '' (e.symm '' C)) _ = mk C hC
    rw [mk_eq_mk_iff, Set.image_image]; simpa using IsAmbientlyIsotopicSet.refl C

/-- Action of `EssentialCurveClass.congr` on curve representatives. -/
@[simp, grind =] theorem congr_mk (e : X ≃ₜ Y) (C : Set X) (hC : IsEssentialSimpleClosedCurve C) :
    congr e (mk C hC) = mk (e '' C) (hC.image e) := rfl

/-- Action of `(EssentialCurveClass.congr e).symm` on curve representatives. -/
@[simp, grind =] theorem congr_symm_mk (e : X ≃ₜ Y) (C : Set Y)
    (hC : IsEssentialSimpleClosedCurve C) :
    (congr e).symm (mk C hC) = mk (e.symm '' C) (hC.image e.symm) := rfl

/-- Transport preserves composition of homeomorphisms. -/
@[simp] theorem congr_trans (e₁ : X ≃ₜ Y) (e₂ : Y ≃ₜ Z) :
    congr (e₁.trans e₂) = (congr e₁).trans (congr e₂) := by
  ext α; obtain ⟨C, hC, rfl⟩ := mk_surjective α
  rw [congr_mk, Equiv.trans_apply, congr_mk, congr_mk, mk_eq_mk_iff]
  exact (Set.image_comp e₂ e₁ C) ▸ .refl _

/-- Transport along `e.symm` equals `(congr e).symm`. -/
@[simp] theorem congr_symm (e : X ≃ₜ Y) : (congr e).symm = congr e.symm := by
  ext β; obtain ⟨C, hC, rfl⟩ := mk_surjective β; rw [congr_symm_mk, congr_mk]

end Basic

/-- Transport along `Homeomorph.refl X` is the identity equivalence. -/
@[simp] theorem congr_refl (X : Type*) [TopologicalSpace X] :
    congr (Homeomorph.refl X) = Equiv.refl (EssentialCurveClass X) := by
  ext α; obtain ⟨C, hC, rfl⟩ := mk_surjective α
  rw [congr_mk, Equiv.refl_apply, mk_eq_mk_iff]; simpa using IsAmbientlyIsotopicSet.refl C

/-- Homomorphism `(X ≃ₜ X) →* Equiv.Perm (EssentialCurveClass X)` sending `f` to `congr f`. -/
noncomputable def congrHom (X : Type*) [TopologicalSpace X] :
    (X ≃ₜ X) →* Equiv.Perm (EssentialCurveClass X) where
  toFun f := congr f
  map_one' := by rw [Homeomorph.one_def, congr_refl]; rfl
  map_mul' f g := by
    ext α; obtain ⟨C, hC, rfl⟩ := mk_surjective α
    change congr (f * g) (mk C hC) = congr f (congr g (mk C hC))
    rw [congr_mk, congr_mk, congr_mk, mk_eq_mk_iff]
    exact (Set.image_comp f g C) ▸ .refl _

/-- Every ambiently-isotopic-to-identity homeomorphism acts trivially on `EssentialCurveClass X`. -/
theorem isotopyIdentitySubgroup_le_ker_congrHom (X : Type*) [TopologicalSpace X] :
    Homeomorph.isotopyIdentitySubgroup X ≤ (congrHom X).ker := by
  intro f hf; obtain ⟨Φ, rfl⟩ := Homeomorph.mem_isotopyIdentitySubgroup_iff.mp hf
  ext α; obtain ⟨C, hC, rfl⟩ := mk_surjective α
  change congr Φ.finalHomeomorph (mk C hC) = mk C hC
  rw [congr_mk, mk_eq_mk_iff]; exact IsAmbientlyIsotopicSet.symm ⟨Φ, rfl⟩

/-- Canonical action of `Homeomorph.MappingClassGroup X` on `EssentialCurveClass X` by image of
representing curves. -/
noncomputable instance instMulActionMappingClassGroup (X : Type*) [TopologicalSpace X] :
    MulAction (Homeomorph.MappingClassGroup X) (EssentialCurveClass X) :=
  let φ : Homeomorph.MappingClassGroup X →* Equiv.Perm (EssentialCurveClass X) :=
    QuotientGroup.lift (Homeomorph.isotopyIdentitySubgroup X) (congrHom X)
      (isotopyIdentitySubgroup_le_ker_congrHom X)
  { smul := fun g α ↦ φ g α
    one_smul := fun α ↦ by change φ 1 α = α; rw [map_one]; rfl
    mul_smul := fun g₁ g₂ α ↦ by change φ (g₁ * g₂) α = φ g₁ (φ g₂ α); rw [map_mul]; rfl }

section ActionLemmas
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Action of a mapping class `[f]` agrees with `EssentialCurveClass.congr f`. -/
theorem smul_eq_congr (f : X ≃ₜ X) (α : EssentialCurveClass X) :
    Homeomorph.MappingClassGroup.mk f • α = congr f α := by
  change QuotientGroup.lift (Homeomorph.isotopyIdentitySubgroup X) (congrHom X)
    (isotopyIdentitySubgroup_le_ker_congrHom X) (Homeomorph.MappingClassGroup.mk f) α = _
  rw [Homeomorph.MappingClassGroup.mk_def, QuotientGroup.mk'_apply, QuotientGroup.lift_mk]; rfl

/-- Evaluation of the mapping class group action on curve representatives. -/
@[simp, grind =] theorem smul_mk (f : X ≃ₜ X) (C : Set X) (hC : IsEssentialSimpleClosedCurve C) :
    Homeomorph.MappingClassGroup.mk f • mk C hC = mk (f '' C) (hC.image f) := by
  rw [smul_eq_congr, congr_mk]

/-- Equivariance of `EssentialCurveClass.congr` with respect to `MappingClassGroup.congr`. -/
theorem congr_smul (e : X ≃ₜ Y) (g : Homeomorph.MappingClassGroup X) (α : EssentialCurveClass X) :
    congr e (g • α) = Homeomorph.MappingClassGroup.congr e g • congr e α := by
  obtain ⟨f, rfl⟩ := Homeomorph.MappingClassGroup.mk_surjective X g
  obtain ⟨C, hC, rfl⟩ := mk_surjective α
  rw [smul_mk, congr_mk, Homeomorph.MappingClassGroup.congr_mk, congr_mk, smul_mk, mk_eq_mk_iff]
  have himg : (e : X → Y) '' ((f : X → X) '' C) =
      (Homeomorph.homeoCongr e f : Y → Y) '' ((e : X → Y) '' C) := by
    ext y; simp only [mem_image, Homeomorph.homeoCongr_apply_apply]
    exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hy⟩ ↦ ⟨e x, ⟨x, hx, rfl⟩, by rw [e.symm_apply_apply]; exact hy⟩,
      fun ⟨_, ⟨x, hx, rfl⟩, hy⟩ ↦ ⟨f x, ⟨x, hx, rfl⟩, by rwa [e.symm_apply_apply] at hy⟩⟩
  rw [himg]; exact .refl _

end ActionLemmas
end EssentialCurveClass

/-! ### 3. Geometric Intersection Number and Curve Graph -/

section GeometricIntersection
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The *geometric intersection number* $i(\alpha, \beta) \in \mathbb{N}_\infty$ of two curve
classes is the infimum of `(C₁ ∩ C₂).encard` over all representatives `C₁ ∈ α` and `C₂ ∈ β`. -/
noncomputable def geomIntersectionNum (α β : EssentialCurveClass X) : ℕ∞ :=
  ⨅ (C₁ : Set X) (_ : ∃ h₁, EssentialCurveClass.mk C₁ h₁ = α)
    (C₂ : Set X) (_ : ∃ h₂, EssentialCurveClass.mk C₂ h₂ = β), (C₁ ∩ C₂).encard

/-- Definitional unfolding of `geomIntersectionNum`. -/
theorem geomIntersectionNum_def (α β : EssentialCurveClass X) :
    geomIntersectionNum α β =
      ⨅ (C₁ : Set X) (_ : ∃ h₁, EssentialCurveClass.mk C₁ h₁ = α)
        (C₂ : Set X) (_ : ∃ h₂, EssentialCurveClass.mk C₂ h₂ = β), (C₁ ∩ C₂).encard := rfl

/-- Upper bound on `geomIntersectionNum` by the intersection cardinality of any representatives. -/
theorem geomIntersectionNum_le_encard {α β : EssentialCurveClass X} {C₁ C₂ : Set X}
    {h₁ : IsEssentialSimpleClosedCurve C₁} {h₂ : IsEssentialSimpleClosedCurve C₂}
    (hα : EssentialCurveClass.mk C₁ h₁ = α) (hβ : EssentialCurveClass.mk C₂ h₂ = β) :
    geomIntersectionNum α β ≤ (C₁ ∩ C₂).encard :=
  iInf_le_of_le C₁ (iInf_le_of_le ⟨h₁, hα⟩ (iInf_le_of_le C₂ (iInf_le _ ⟨h₂, hβ⟩)))

/-- Symmetry of the geometric intersection number. -/
theorem geomIntersectionNum_symm (α β : EssentialCurveClass X) :
    geomIntersectionNum α β = geomIntersectionNum β α := by
  refine le_antisymm ?_ ?_ <;>
  · refine le_iInf fun C₁ ↦ le_iInf fun ⟨h₁, hα⟩ ↦ le_iInf fun C₂ ↦ le_iInf fun ⟨h₂, hβ⟩ ↦ ?_
    rw [Set.inter_comm]; exact geomIntersectionNum_le_encard hβ hα

/-- Two essential curve classes have geometric intersection number `0` iff they admit disjoint
representatives. -/
theorem geomIntersectionNum_eq_zero_iff (α β : EssentialCurveClass X) :
    geomIntersectionNum α β = 0 ↔
      ∃ (C₁ : Set X) (h₁ : IsEssentialSimpleClosedCurve C₁)
        (C₂ : Set X) (h₂ : IsEssentialSimpleClosedCurve C₂),
        EssentialCurveClass.mk C₁ h₁ = α ∧ EssentialCurveClass.mk C₂ h₂ = β ∧ Disjoint C₁ C₂ := by
  constructor
  · intro h0; by_contra hno; push Not at hno
    have hge : (1 : ℕ∞) ≤ geomIntersectionNum α β :=
      le_iInf fun C₁ ↦ le_iInf fun ⟨h₁, hα⟩ ↦ le_iInf fun C₂ ↦ le_iInf fun ⟨h₂, hβ⟩ ↦
        Set.one_le_encard_iff_nonempty.mpr
          (Set.not_disjoint_iff_nonempty_inter.mp (hno C₁ h₁ C₂ h₂ hα hβ))
    rw [h0] at hge; exact not_lt_of_ge hge zero_lt_one
  · rintro ⟨C₁, h₁, C₂, h₂, hα, hβ, hdisj⟩
    have hle := geomIntersectionNum_le_encard hα hβ
    rw [hdisj.inter_eq, Set.encard_empty] at hle; exact le_antisymm hle bot_le

private lemma geomIntersectionNum_congr_le (e : X ≃ₜ Y) (α β : EssentialCurveClass X) :
    geomIntersectionNum (EssentialCurveClass.congr e α) (EssentialCurveClass.congr e β) ≤
      geomIntersectionNum α β := by
  refine le_iInf fun C₁ ↦ le_iInf fun ⟨h₁, hα⟩ ↦ le_iInf fun C₂ ↦ le_iInf fun ⟨h₂, hβ⟩ ↦ ?_
  calc geomIntersectionNum (EssentialCurveClass.congr e α) (EssentialCurveClass.congr e β)
      ≤ ((e '' C₁) ∩ (e '' C₂)).encard := geomIntersectionNum_le_encard
        (by rw [← hα, EssentialCurveClass.congr_mk]) (by rw [← hβ, EssentialCurveClass.congr_mk])
    _ = (C₁ ∩ C₂).encard := by rw [← Set.image_inter e.injective, e.injective.encard_image]

/-- Homeomorphism invariance of `geomIntersectionNum`. -/
@[simp] theorem geomIntersectionNum_congr (e : X ≃ₜ Y) (α β : EssentialCurveClass X) :
    geomIntersectionNum (EssentialCurveClass.congr e α) (EssentialCurveClass.congr e β) =
      geomIntersectionNum α β := by
  refine le_antisymm (geomIntersectionNum_congr_le e α β) ?_
  have h := geomIntersectionNum_congr_le e.symm
    (EssentialCurveClass.congr e α) (EssentialCurveClass.congr e β)
  rwa [← EssentialCurveClass.congr_symm, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h

/-- `MappingClassGroup X`-invariance of `geomIntersectionNum`. -/
@[simp] theorem geomIntersectionNum_smul (g : Homeomorph.MappingClassGroup X)
    (α β : EssentialCurveClass X) :
    geomIntersectionNum (g • α) (g • β) = geomIntersectionNum α β := by
  obtain ⟨f, rfl⟩ := Homeomorph.MappingClassGroup.mk_surjective X g
  rw [EssentialCurveClass.smul_eq_congr, EssentialCurveClass.smul_eq_congr]
  exact geomIntersectionNum_congr f α β

end GeometricIntersection

/-- The *curve graph* $\mathcal{C}(X)$ on `EssentialCurveClass X`: distinct essential curve
classes are adjacent iff they have geometric intersection number `0`. -/
noncomputable def curveGraph (X : Type*) [TopologicalSpace X] :
    SimpleGraph (EssentialCurveClass X) where
  Adj α β := α ≠ β ∧ geomIntersectionNum α β = 0
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, (geomIntersectionNum_symm _ _).symm.trans h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

section CurveGraph
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Adjacency characterization for `curveGraph`. -/
@[simp, grind =] theorem curveGraph_adj {α β : EssentialCurveClass X} :
    (curveGraph X).Adj α β ↔ α ≠ β ∧ geomIntersectionNum α β = 0 := Iff.rfl

/-- Graph isomorphism `curveGraph X ≃g curveGraph Y` induced by a homeomorphism `e : X ≃ₜ Y`. -/
noncomputable def curveGraphCongrIso (e : X ≃ₜ Y) : curveGraph X ≃g curveGraph Y where
  toEquiv := EssentialCurveClass.congr e
  map_rel_iff' := by intro α β; simp [(EssentialCurveClass.congr e).injective.ne_iff]

/-- Application formula for `curveGraphCongrIso`. -/
@[simp, grind =] theorem curveGraphCongrIso_apply (e : X ≃ₜ Y) (α : EssentialCurveClass X) :
    curveGraphCongrIso e α = EssentialCurveClass.congr e α := rfl

/-- Graph automorphism `curveGraph X ≃g curveGraph X` induced by a mapping class `g`. -/
noncomputable def curveGraphSmulIso (g : Homeomorph.MappingClassGroup X) :
    curveGraph X ≃g curveGraph X where
  toEquiv := MulAction.toPerm g
  map_rel_iff' := by intro α β; simp

/-- Application formula for `curveGraphSmulIso`. -/
@[simp, grind =] theorem curveGraphSmulIso_apply (g : Homeomorph.MappingClassGroup X)
    (α : EssentialCurveClass X) : curveGraphSmulIso g α = g • α := rfl

end CurveGraph

end TopologicalSpace
