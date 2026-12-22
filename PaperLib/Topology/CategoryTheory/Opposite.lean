module

public import PaperLib.Topology.CategoryTheory.Basic

/-!
# Opposite Duality for Topological Categories and Topological Groupoids

Given a quiver (or small category) `C` equipped with topologies on its objects `C` and its total
arrows `Quiver.Total C`, this module endows the opposite category `Cᵒᵖ` with its canonical object
topology (transported along `Opposite.op : C ≃ Cᵒᵖ`) and arrow-reversal total-arrow topology
(induced along the arrow-reversal bijection `τ_C : Quiver.Total Cᵒᵖ ≃ Quiver.Total C`,
`(op x, op y, g.op) ↦ (y, x, g)`), and establishes full opposite duality:

1. **Object, arrow, and composable-pair homeomorphisms**: `Opposite.objectHomeomorph : Cᵒᵖ ≃ₜ C`,
   `Opposite.totalHomeomorph : Quiver.Total Cᵒᵖ ≃ₜ Quiver.Total C` interchanging source and target
   while preserving units, and `Opposite.composablePairsHomeomorph` reversing composable pairs
   `(a, b) ↦ (τ_C b, τ_C a)` compatibly with composition.
2. **Structure-class duality**: exact `iff` equivalences showing `Cᵒᵖ` is a topological category,
   proper category, étale category, or topological groupoid if and only if `C` is, together with
   canonical instances and the fact that Mathlib's `Groupoid.invEquivalence C : C ≌ Cᵒᵖ` is
   topologically continuous in both directions and induces homeomorphisms on objects and total
   arrows.
3. **Functor and coarse-space duality**:
   `F.op.IsTopologicallyContinuous ↔ F.IsTopologicallyContinuous` and a canonical homeomorphism
   `Opposite.isomorphismClassesHomeomorph` identifying
   `Quotient (isIsomorphicSetoid Cᵒᵖ) ≃ₜ Quotient (isIsomorphicSetoid C)`, accompanied by
   `[Nontrivial]` witnesses on `ℝᵒᵖ` and discrete-arrow `Codiscrete ℝ`.

## Main declarations

* `Opposite.instTopologicalSpace`, `Opposite.objectHomeomorph`, `Opposite.totalEquiv`,
  `Opposite.instTopologicalSpaceTotal`, `Opposite.totalHomeomorph`,
  `Opposite.composablePairsHomeomorph`: opposite object, total-arrow, and composable-pair
  topologies and homeomorphisms.
* `CategoryTheory.instIsGroupoidOp`, `CategoryTheory.isTopologicalCategory_op_iff`,
  `CategoryTheory.isProperCategory_op_iff`, `CategoryTheory.isEtaleCategory_op_iff`,
  `CategoryTheory.isTopologicalGroupoid_op_iff`: exact opposite-duality equivalences and instances.
* `CategoryTheory.Groupoid.isTopologicallyContinuous_invEquivalence_functor`,
  `CategoryTheory.Groupoid.isTopologicallyContinuous_invEquivalence_inverse`,
  `CategoryTheory.Groupoid.isHomeomorph_mapTotal_invEquivalence_functor`: topological continuity
  and arrow-homeomorphism properties of the groupoid inversion equivalence `C ≌ Cᵒᵖ`.
* `CategoryTheory.Functor.isTopologicallyContinuous_op_iff`,
  `Opposite.isomorphismClassesHomeomorph`: opposite functor continuity and coarse-space
  homeomorphism.
* `CategoryTheory.isTopologicalCategory_real_op`, `CategoryTheory.not_isGroupoid_real_op`,
  `CategoryTheory.not_isEtaleCategory_real_op`,
  `CategoryTheory.not_isTopologicalCategory_codiscrete_real_bot_op`: `[Nontrivial]` witnesses.
-/

@[expose] public section

open CategoryTheory Opposite Topology

namespace Opposite

section ObjectTopology

variable {C : Type*} [TopologicalSpace C]

/-- The opposite object space `Cᵒᵖ` carries the topology transported from `C` along
`Opposite.unop : Cᵒᵖ → C`. -/
instance instTopologicalSpace : TopologicalSpace Cᵒᵖ :=
  TopologicalSpace.induced Opposite.unop inferInstance

variable (C) in
/-- Canonical object homeomorphism `Cᵒᵖ ≃ₜ C` sending `op x ↦ x`. -/
def objectHomeomorph : Cᵒᵖ ≃ₜ C where
  toFun := Opposite.unop
  invFun := Opposite.op
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

@[simp, grind =]
theorem objectHomeomorph_apply (x : Cᵒᵖ) : objectHomeomorph C x = x.unop := rfl

@[simp, grind =]
theorem objectHomeomorph_symm_apply (x : C) : (objectHomeomorph C).symm x = op x := rfl

/-- `Opposite.unop : Cᵒᵖ → C` is continuous for the opposite object topology. -/
@[fun_prop]
theorem continuous_unop : Continuous (Opposite.unop : Cᵒᵖ → C) :=
  (objectHomeomorph C).continuous

/-- `Opposite.op : C → Cᵒᵖ` is continuous for the opposite object topology. -/
@[fun_prop]
theorem continuous_op : Continuous (Opposite.op : C → Cᵒᵖ) :=
  (objectHomeomorph C).symm.continuous

/-- The opposite object space `Cᵒᵖ` is Hausdorff whenever `C` is Hausdorff. -/
instance instT2Space [T2Space C] : T2Space Cᵒᵖ :=
  (objectHomeomorph C).symm.t2Space

/-- The opposite object space `Cᵒᵖ` is second-countable whenever `C` is second-countable. -/
instance instSecondCountableTopology [SecondCountableTopology C] : SecondCountableTopology Cᵒᵖ :=
  (objectHomeomorph C).isInducing.secondCountableTopology

end ObjectTopology

section TotalArrowTopology

variable (C : Type*) [Quiver C]

/-- Canonical arrow-reversal equivalence `τ_C : Quiver.Total Cᵒᵖ ≃ Quiver.Total C` sending an
opposite arrow `(op x, op y, g.op)` (with `g : y ⟶ x` in `C`) to `(y, x, g)`. -/
def totalEquiv : Quiver.Total Cᵒᵖ ≃ Quiver.Total C where
  toFun a := ⟨a.right.unop, a.left.unop, a.hom.unop⟩
  invFun b := ⟨op b.right, op b.left, b.hom.op⟩
  left_inv := by rintro ⟨⟨x⟩, ⟨y⟩, ⟨f⟩⟩; rfl
  right_inv := by rintro ⟨x, y, f⟩; rfl

@[simp, grind =]
theorem totalEquiv_apply (a : Quiver.Total Cᵒᵖ) :
    totalEquiv C a = ⟨a.right.unop, a.left.unop, a.hom.unop⟩ := rfl

@[simp, grind =]
theorem totalEquiv_symm_apply (b : Quiver.Total C) :
    (totalEquiv C).symm b = ⟨op b.right, op b.left, b.hom.op⟩ := rfl

variable {C} [TopologicalSpace (Quiver.Total C)]

/-- The opposite total-arrow space `Quiver.Total Cᵒᵖ` carries the topology induced from
`Quiver.Total C` along the arrow-reversal equivalence `Opposite.totalEquiv C`. -/
instance instTopologicalSpaceTotal : TopologicalSpace (Quiver.Total Cᵒᵖ) :=
  TopologicalSpace.induced (totalEquiv C) inferInstance

variable (C) in
/-- Canonical arrow-reversal homeomorphism `τ_C : Quiver.Total Cᵒᵖ ≃ₜ Quiver.Total C`. -/
def totalHomeomorph : Quiver.Total Cᵒᵖ ≃ₜ Quiver.Total C :=
  (totalEquiv C).toHomeomorphOfIsInducing ⟨rfl⟩

/-- Explicit definition of `Opposite.totalHomeomorph`. -/
theorem totalHomeomorph_def :
    totalHomeomorph C = (totalEquiv C).toHomeomorphOfIsInducing ⟨rfl⟩ := rfl

@[simp, grind =]
theorem totalHomeomorph_apply (a : Quiver.Total Cᵒᵖ) :
    totalHomeomorph C a = ⟨a.right.unop, a.left.unop, a.hom.unop⟩ := rfl

@[simp, grind =]
theorem totalHomeomorph_symm_apply (b : Quiver.Total C) :
    (totalHomeomorph C).symm b = ⟨op b.right, op b.left, b.hom.op⟩ := rfl

/-- The opposite total-arrow space `Quiver.Total Cᵒᵖ` is Hausdorff whenever `Quiver.Total C` is
Hausdorff. -/
instance instT2SpaceTotal [T2Space (Quiver.Total C)] : T2Space (Quiver.Total Cᵒᵖ) :=
  (totalHomeomorph C).symm.t2Space

/-- The opposite total-arrow space `Quiver.Total Cᵒᵖ` is second-countable whenever
`Quiver.Total C` is second-countable. -/
instance instSecondCountableTopologyTotal [SecondCountableTopology (Quiver.Total C)] :
    SecondCountableTopology (Quiver.Total Cᵒᵖ) :=
  (totalHomeomorph C).isInducing.secondCountableTopology

/-- Source in `Cᵒᵖ` corresponds under `unop` and `totalHomeomorph` to target in `C`. -/
theorem unop_left_eq_right_totalHomeomorph (a : Quiver.Total Cᵒᵖ) :
    a.left.unop = (totalHomeomorph C a).right := rfl

/-- Target in `Cᵒᵖ` corresponds under `unop` and `totalHomeomorph` to source in `C`. -/
theorem unop_right_eq_left_totalHomeomorph (a : Quiver.Total Cᵒᵖ) :
    a.right.unop = (totalHomeomorph C a).left := rfl

variable (C) in
/-- Composable-pair reversal homeomorphism sending `(a, b)` in `Cᵒᵖ` to `(τ_C b, τ_C a)` in `C`. -/
def composablePairsHomeomorph :
    {p : Quiver.Total Cᵒᵖ × Quiver.Total Cᵒᵖ // p.1.right = p.2.left} ≃ₜ
      {p : Quiver.Total C × Quiver.Total C // p.1.right = p.2.left} where
  toFun p := ⟨(totalHomeomorph C p.val.2, totalHomeomorph C p.val.1),
    congrArg Opposite.unop p.property.symm⟩
  invFun q := ⟨((totalHomeomorph C).symm q.val.2, (totalHomeomorph C).symm q.val.1),
    congrArg Opposite.op q.property.symm⟩
  left_inv := by
    rintro ⟨⟨a, b⟩, h⟩
    exact Subtype.ext (Prod.ext ((totalHomeomorph C).symm_apply_apply a)
      ((totalHomeomorph C).symm_apply_apply b))
  right_inv := by
    rintro ⟨⟨a, b⟩, h⟩
    exact Subtype.ext (Prod.ext ((totalHomeomorph C).apply_symm_apply a)
      ((totalHomeomorph C).apply_symm_apply b))
  continuous_toFun :=
    (((totalHomeomorph C).continuous.comp (continuous_snd.comp continuous_subtypeVal)).prodMk
      ((totalHomeomorph C).continuous.comp (continuous_fst.comp continuous_subtypeVal))).subtype_mk
      _
  continuous_invFun :=
    (((totalHomeomorph C).symm.continuous.comp (continuous_snd.comp continuous_subtypeVal)).prodMk
      ((totalHomeomorph C).symm.continuous.comp
        (continuous_fst.comp continuous_subtypeVal))).subtype_mk _

@[simp, grind =]
theorem composablePairsHomeomorph_apply
    (p : {p : Quiver.Total Cᵒᵖ × Quiver.Total Cᵒᵖ // p.1.right = p.2.left}) :
    (composablePairsHomeomorph C p).val =
        (totalHomeomorph C p.val.2, totalHomeomorph C p.val.1) := rfl

@[simp, grind =]
theorem composablePairsHomeomorph_symm_apply
    (q : {p : Quiver.Total C × Quiver.Total C // p.1.right = p.2.left}) :
    ((composablePairsHomeomorph C).symm q).val =
      ((totalHomeomorph C).symm q.val.2, (totalHomeomorph C).symm q.val.1) := rfl

end TotalArrowTopology

section TotalArrowCategory

variable {C : Type*} [Category C] [TopologicalSpace (Quiver.Total C)]

/-- The arrow-reversal homeomorphism maps unit arrows in `Cᵒᵖ` to unit arrows in `C`. -/
@[simp, grind =]
theorem totalHomeomorph_unit (x : C) :
    totalHomeomorph C ⟨op x, op x, 𝟙 (op x)⟩ = ⟨x, x, 𝟙 x⟩ := rfl

/-- The arrow-reversal homeomorphism reverses composition of composable arrows:
`τ_C (a.comp b h) = (τ_C b).comp (τ_C a) (congrArg unop h.symm)`. -/
theorem totalHomeomorph_comp (a b : Quiver.Total Cᵒᵖ) (h : a.right = b.left) :
    totalHomeomorph C (a.comp b h) =
      (totalHomeomorph C b).comp (totalHomeomorph C a) (congrArg Opposite.unop h.symm) := by
  rcases a with ⟨⟨x⟩, ⟨y⟩, f⟩
  rcases b with ⟨⟨y'⟩, ⟨z⟩, g⟩
  dsimp only at h
  obtain rfl : y = y' := Opposite.op_injective h
  simp [Quiver.Total.comp_def, totalHomeomorph_apply]

end TotalArrowCategory

end Opposite

namespace CategoryTheory

section QuiverStructureDuality

variable (C : Type*) [Quiver C] [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)]

private lemma source_op_eq :
    (Quiver.Total.left : Quiver.Total Cᵒᵖ → Cᵒᵖ) =
      ⇑(Opposite.objectHomeomorph C).symm ∘ (Quiver.Total.right : Quiver.Total C → C) ∘
        ⇑(Opposite.totalHomeomorph C) := by
  funext ⟨⟨x⟩, ⟨y⟩, f⟩; rfl

private lemma target_op_eq :
    (Quiver.Total.right : Quiver.Total Cᵒᵖ → Cᵒᵖ) =
      ⇑(Opposite.objectHomeomorph C).symm ∘ (Quiver.Total.left : Quiver.Total C → C) ∘
        ⇑(Opposite.totalHomeomorph C) := by
  funext ⟨⟨x⟩, ⟨y⟩, f⟩; rfl

private lemma anchor_op_eq :
    (fun a : Quiver.Total Cᵒᵖ ↦ (a.left, a.right)) =
      ⇑((Homeomorph.prodComm C C).trans
          ((Opposite.objectHomeomorph C).symm.prodCongr (Opposite.objectHomeomorph C).symm)) ∘
        (fun b : Quiver.Total C ↦ (b.left, b.right)) ∘
        ⇑(Opposite.totalHomeomorph C) := by
  funext ⟨⟨x⟩, ⟨y⟩, f⟩; rfl

private lemma isLocalHomeomorph_comp_homeomorph_iff {X Y Z W : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]
    (e₁ : Z ≃ₜ W) (f : Y → Z) (e₂ : X ≃ₜ Y) :
    IsLocalHomeomorph (⇑e₁ ∘ f ∘ ⇑e₂) ↔ IsLocalHomeomorph f := by
  refine ⟨fun h ↦ ?_, fun h ↦ e₁.isLocalHomeomorph.comp (h.comp e₂.isLocalHomeomorph)⟩
  have h' : IsLocalHomeomorph (⇑e₁.symm ∘ (⇑e₁ ∘ f ∘ ⇑e₂) ∘ ⇑e₂.symm) :=
    e₁.symm.isLocalHomeomorph.comp (h.comp e₂.symm.isLocalHomeomorph)
  convert h' using 1
  funext y
  simp

/-- `Cᵒᵖ` is a proper quiver/category if and only if `C` is proper. -/
theorem isProperCategory_op_iff : IsProperCategory Cᵒᵖ ↔ IsProperCategory C := by
  rw [isProperCategory_iff, isProperCategory_iff, anchor_op_eq]
  let eL : C × C ≃ₜ Cᵒᵖ × Cᵒᵖ :=
    (Homeomorph.prodComm C C).trans
      ((Opposite.objectHomeomorph C).symm.prodCongr (Opposite.objectHomeomorph C).symm)
  let eR : Quiver.Total Cᵒᵖ ≃ₜ Quiver.Total C := Opposite.totalHomeomorph C
  refine ⟨fun h ↦ ?_, fun h ↦ eL.isProperMap.comp (h.comp eR.isProperMap)⟩
  have h' : IsProperMap (⇑eL.symm ∘ (⇑eL ∘ (fun b : Quiver.Total C ↦ (b.left, b.right)) ∘ ⇑eR) ∘
      ⇑eR.symm) := eL.symm.isProperMap.comp (h.comp eR.symm.isProperMap)
  convert h' using 1
  funext b
  simp

/-- The opposite of a proper quiver/category is proper. -/
instance instIsProperCategoryOp [IsProperCategory C] : IsProperCategory Cᵒᵖ :=
  (isProperCategory_op_iff C).mpr inferInstance

/-- `Cᵒᵖ` is an étale quiver/category if and only if `C` is étale. -/
theorem isEtaleCategory_op_iff : IsEtaleCategory Cᵒᵖ ↔ IsEtaleCategory C := by
  rw [isEtaleCategory_iff, isEtaleCategory_iff]
  have hs : IsLocalHomeomorph (Quiver.Total.left : Quiver.Total Cᵒᵖ → Cᵒᵖ) ↔
      IsLocalHomeomorph (Quiver.Total.right : Quiver.Total C → C) := by
    rw [source_op_eq, isLocalHomeomorph_comp_homeomorph_iff]
  have ht : IsLocalHomeomorph (Quiver.Total.right : Quiver.Total Cᵒᵖ → Cᵒᵖ) ↔
      IsLocalHomeomorph (Quiver.Total.left : Quiver.Total C → C) := by
    rw [target_op_eq, isLocalHomeomorph_comp_homeomorph_iff]
  rw [hs, ht]
  exact and_comm

/-- The opposite of an étale quiver/category is étale. -/
instance instIsEtaleCategoryOp [IsEtaleCategory C] : IsEtaleCategory Cᵒᵖ :=
  (isEtaleCategory_op_iff C).mpr inferInstance

end QuiverStructureDuality

section StructureDuality

variable (C : Type*) [Category C]

/-- The opposite category of a groupoid is a groupoid. -/
instance instIsGroupoidOp [IsGroupoid C] : IsGroupoid Cᵒᵖ where
  all_isIso f := by
    have : IsIso f.unop := IsGroupoid.all_isIso f.unop
    exact ⟨⟨(inv f.unop).op,
      by apply Quiver.Hom.unop_inj; simp,
      by apply Quiver.Hom.unop_inj; simp⟩⟩

/-- A category is a groupoid if and only if its opposite category is a groupoid. -/
theorem isGroupoid_op_iff : IsGroupoid Cᵒᵖ ↔ IsGroupoid C :=
  ⟨fun h ↦ ⟨fun f ↦ by
      have : IsIso f.op := h.all_isIso f.op
      exact isIso_of_op f⟩,
    fun h ↦ @instIsGroupoidOp C _ h⟩

section

variable [TopologicalSpace (Quiver.Total C)]

private lemma comp_op_eq :
    (fun p : {p : Quiver.Total Cᵒᵖ × Quiver.Total Cᵒᵖ // p.1.right = p.2.left} ↦
        p.val.1.comp p.val.2 p.property) =
      ⇑(Opposite.totalHomeomorph C).symm ∘
        (fun q : {p : Quiver.Total C × Quiver.Total C // p.1.right = p.2.left} ↦
          q.val.1.comp q.val.2 q.property) ∘
        ⇑(Opposite.composablePairsHomeomorph C) := by
  funext ⟨⟨a, b⟩, h⟩
  apply (Opposite.totalHomeomorph C).injective
  simp only [Function.comp_apply, Homeomorph.apply_symm_apply]
  exact Opposite.totalHomeomorph_comp a b h

end

variable [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)]

private lemma unit_op_eq :
    (fun x : Cᵒᵖ ↦ (⟨x, x, 𝟙 x⟩ : Quiver.Total Cᵒᵖ)) =
      ⇑(Opposite.totalHomeomorph C).symm ∘ (fun x : C ↦ (⟨x, x, 𝟙 x⟩ : Quiver.Total C)) ∘
        ⇑(Opposite.objectHomeomorph C) := by
  funext ⟨x⟩; rfl

/-- `Cᵒᵖ` is a topological category if and only if `C` is a topological category. -/
theorem isTopologicalCategory_op_iff : IsTopologicalCategory Cᵒᵖ ↔ IsTopologicalCategory C := by
  rw [isTopologicalCategory_iff, isTopologicalCategory_iff]
  have hs : Continuous (Quiver.Total.left : Quiver.Total Cᵒᵖ → Cᵒᵖ) ↔
      Continuous (Quiver.Total.right : Quiver.Total C → C) := by
    rw [source_op_eq, Homeomorph.comp_continuous_iff, Homeomorph.comp_continuous_iff']
  have ht : Continuous (Quiver.Total.right : Quiver.Total Cᵒᵖ → Cᵒᵖ) ↔
      Continuous (Quiver.Total.left : Quiver.Total C → C) := by
    rw [target_op_eq, Homeomorph.comp_continuous_iff, Homeomorph.comp_continuous_iff']
  have hu : Continuous (fun x : Cᵒᵖ ↦ (⟨x, x, 𝟙 x⟩ : Quiver.Total Cᵒᵖ)) ↔
      Continuous (fun x : C ↦ (⟨x, x, 𝟙 x⟩ : Quiver.Total C)) := by
    rw [unit_op_eq, Homeomorph.comp_continuous_iff, Homeomorph.comp_continuous_iff']
  have hc : Continuous (fun p : {p : Quiver.Total Cᵒᵖ × Quiver.Total Cᵒᵖ // p.1.right = p.2.left} ↦
        p.val.1.comp p.val.2 p.property) ↔
      Continuous (fun q : {p : Quiver.Total C × Quiver.Total C // p.1.right = p.2.left} ↦
        q.val.1.comp q.val.2 q.property) := by
    rw [comp_op_eq, Homeomorph.comp_continuous_iff, Homeomorph.comp_continuous_iff']
  rw [hs, ht, hu, hc]
  tauto

/-- The opposite of a topological category is a topological category. -/
instance instIsTopologicalCategoryOp [IsTopologicalCategory C] : IsTopologicalCategory Cᵒᵖ :=
  (isTopologicalCategory_op_iff C).mpr inferInstance

/-- For a groupoid `C`, `Cᵒᵖ` is a topological groupoid if and only if `C` is a topological
groupoid. -/
theorem isTopologicalGroupoid_op_iff [IsGroupoid C] :
    TauCeti.IsTopologicalGroupoid Cᵒᵖ ↔ TauCeti.IsTopologicalGroupoid C := by
  rw [isTopologicalGroupoid_iff_isTopologicalCategory_and_continuous_inverse,
    isTopologicalGroupoid_iff_isTopologicalCategory_and_continuous_inverse,
    isTopologicalCategory_op_iff]
  have hinv_eq :
      (fun a : Quiver.Total Cᵒᵖ ↦ (⟨a.right, a.left, inv a.hom⟩ : Quiver.Total Cᵒᵖ)) =
        ⇑(Opposite.totalHomeomorph C).symm ∘
          (fun b : Quiver.Total C ↦ (⟨b.right, b.left, inv b.hom⟩ : Quiver.Total C)) ∘
          ⇑(Opposite.totalHomeomorph C) := by
    funext ⟨⟨x⟩, ⟨y⟩, f⟩
    simp only [Function.comp_apply, Opposite.totalHomeomorph_apply,
      Opposite.totalHomeomorph_symm_apply]
    refine Quiver.Total.ext rfl rfl ?_
    exact heq_of_eq (by
      apply Quiver.Hom.unop_inj
      simp only [Quiver.Hom.unop_op]
      have : IsIso f.unop := IsGroupoid.all_isIso f.unop
      exact (IsIso.inv_eq_of_hom_inv_id (by
        have h := congrArg Quiver.Hom.unop (IsIso.inv_hom_id f)
        simp only [unop_comp, unop_id] at h
        exact h)).symm)
  rw [hinv_eq, Homeomorph.comp_continuous_iff, Homeomorph.comp_continuous_iff']

/-- The opposite of a topological groupoid is a topological groupoid. -/
instance instIsTopologicalGroupoidOp [IsGroupoid C] [TauCeti.IsTopologicalGroupoid C] :
    TauCeti.IsTopologicalGroupoid Cᵒᵖ :=
  (isTopologicalGroupoid_op_iff C).mpr inferInstance

end StructureDuality

namespace Groupoid

section InversionEquivalence

variable (C : Type*) [Groupoid C] [TopologicalSpace C]

/-- The forward functor `C ⥤ Cᵒᵖ` of `Groupoid.invEquivalence C` is a homeomorphism on objects. -/
theorem isHomeomorph_obj_invEquivalence_functor :
    IsHomeomorph (Groupoid.invEquivalence C).functor.obj :=
  (Opposite.objectHomeomorph C).symm.isHomeomorph

/-- The inverse functor `Cᵒᵖ ⥤ C` of `Groupoid.invEquivalence C` is a homeomorphism on objects. -/
theorem isHomeomorph_obj_invEquivalence_inverse :
    IsHomeomorph (Groupoid.invEquivalence C).inverse.obj :=
  (Opposite.objectHomeomorph C).isHomeomorph

variable [TopologicalSpace (Quiver.Total C)] [TauCeti.IsTopologicalGroupoid C]

/-- On total arrows, the functor of `Groupoid.invEquivalence C : C ≌ Cᵒᵖ` is the homeomorphism
`τ_C⁻¹ ∘ inv_C`. -/
theorem mapTotal_invEquivalence_functor_eq :
    (Groupoid.invEquivalence C).functor.toPrefunctor.mapTotal =
      ⇑(Opposite.totalHomeomorph C).symm ∘
        ⇑(TauCeti.IsTopologicalGroupoid.inverseHomeomorph C) := by
  funext ⟨x, y, f⟩
  simp only [Function.comp_apply, TauCeti.IsTopologicalGroupoid.inverseHomeomorph_apply,
    Opposite.totalHomeomorph_symm_apply]
  refine Quiver.Total.ext rfl rfl ?_
  exact heq_of_eq (congrArg Quiver.Hom.op (Groupoid.inv_eq_inv f))

/-- On total arrows, the inverse of `Groupoid.invEquivalence C : C ≌ Cᵒᵖ` is the homeomorphism
`inv_C ∘ τ_C`. -/
theorem mapTotal_invEquivalence_inverse_eq :
    (Groupoid.invEquivalence C).inverse.toPrefunctor.mapTotal =
      ⇑(TauCeti.IsTopologicalGroupoid.inverseHomeomorph C) ∘ ⇑(Opposite.totalHomeomorph C) := by
  funext ⟨⟨x⟩, ⟨y⟩, f⟩
  simp only [Function.comp_apply, Opposite.totalHomeomorph_apply,
    TauCeti.IsTopologicalGroupoid.inverseHomeomorph_apply]
  refine Quiver.Total.ext rfl rfl ?_
  exact heq_of_eq (Groupoid.inv_eq_inv f.unop)

/-- The forward functor `C ⥤ Cᵒᵖ` of `Groupoid.invEquivalence C` is a homeomorphism on total
arrows. -/
theorem isHomeomorph_mapTotal_invEquivalence_functor :
    IsHomeomorph (Groupoid.invEquivalence C).functor.toPrefunctor.mapTotal := by
  rw [mapTotal_invEquivalence_functor_eq]
  exact ((TauCeti.IsTopologicalGroupoid.inverseHomeomorph C).trans
    (Opposite.totalHomeomorph C).symm).isHomeomorph

/-- The forward functor `C ⥤ Cᵒᵖ` of `Groupoid.invEquivalence C` is topologically continuous. -/
theorem isTopologicallyContinuous_invEquivalence_functor :
    (Groupoid.invEquivalence C).functor.IsTopologicallyContinuous :=
  ⟨(isHomeomorph_obj_invEquivalence_functor C).continuous,
    (isHomeomorph_mapTotal_invEquivalence_functor C).continuous⟩

/-- The inverse functor `Cᵒᵖ ⥤ C` of `Groupoid.invEquivalence C` is a homeomorphism on total
arrows. -/
theorem isHomeomorph_mapTotal_invEquivalence_inverse :
    IsHomeomorph (Groupoid.invEquivalence C).inverse.toPrefunctor.mapTotal := by
  rw [mapTotal_invEquivalence_inverse_eq]
  exact ((Opposite.totalHomeomorph C).trans
    (TauCeti.IsTopologicalGroupoid.inverseHomeomorph C)).isHomeomorph

/-- The inverse functor `Cᵒᵖ ⥤ C` of `Groupoid.invEquivalence C` is topologically continuous. -/
theorem isTopologicallyContinuous_invEquivalence_inverse :
    (Groupoid.invEquivalence C).inverse.IsTopologicallyContinuous :=
  ⟨(isHomeomorph_obj_invEquivalence_inverse C).continuous,
    (isHomeomorph_mapTotal_invEquivalence_inverse C).continuous⟩

end InversionEquivalence

end Groupoid

namespace Functor

/-- A functor `F : C ⥤ D` is topologically continuous if and only if its opposite functor
`F.op : Cᵒᵖ ⥤ Dᵒᵖ` is topologically continuous. -/
theorem isTopologicallyContinuous_op_iff {C D : Type*} [Category C] [Category D]
    [TopologicalSpace C] [TopologicalSpace D]
    [TopologicalSpace (Quiver.Total C)] [TopologicalSpace (Quiver.Total D)] (F : C ⥤ D) :
    F.op.IsTopologicallyContinuous ↔ F.IsTopologicallyContinuous := by
  have hobj : F.op.obj =
      ⇑(Opposite.objectHomeomorph D).symm ∘ F.obj ∘ ⇑(Opposite.objectHomeomorph C) := by
    funext ⟨x⟩; rfl
  have htot : F.op.toPrefunctor.mapTotal =
      ⇑(Opposite.totalHomeomorph D).symm ∘ F.toPrefunctor.mapTotal ∘
        ⇑(Opposite.totalHomeomorph C) := by
    funext ⟨⟨x⟩, ⟨y⟩, f⟩; rfl
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine ⟨?_, ?_⟩
    · have hc := h.continuous_obj
      rw [hobj, Homeomorph.comp_continuous_iff, Homeomorph.comp_continuous_iff'] at hc
      exact hc
    · have hc := h.continuous_mapTotal
      rw [htot, Homeomorph.comp_continuous_iff, Homeomorph.comp_continuous_iff'] at hc
      exact hc
  · refine ⟨?_, ?_⟩
    · rw [hobj, Homeomorph.comp_continuous_iff, Homeomorph.comp_continuous_iff']
      exact h.continuous_obj
    · rw [htot, Homeomorph.comp_continuous_iff, Homeomorph.comp_continuous_iff']
      exact h.continuous_mapTotal

end Functor

end CategoryTheory

namespace Opposite

/-- Canonical homeomorphism `Quotient (isIsomorphicSetoid Cᵒᵖ) ≃ₜ Quotient (isIsomorphicSetoid C)`
identifying the coarse isomorphism-class space of `Cᵒᵖ` with that of `C`. -/
def isomorphismClassesHomeomorph (C : Type*) [Category C] [TopologicalSpace C] :
    Quotient (isIsomorphicSetoid Cᵒᵖ) ≃ₜ Quotient (isIsomorphicSetoid C) where
  toFun := Quotient.lift (fun x : Cᵒᵖ ↦ Quotient.mk (isIsomorphicSetoid C) x.unop)
    fun _ _ ⟨e⟩ ↦ Quotient.sound ⟨e.unop.symm⟩
  invFun := Quotient.lift (fun x : C ↦ Quotient.mk (isIsomorphicSetoid Cᵒᵖ) (op x))
    fun _ _ ⟨e⟩ ↦ Quotient.sound ⟨e.op.symm⟩
  left_inv q := by induction q using Quotient.inductionOn with | h x => rfl
  right_inv q := by induction q using Quotient.inductionOn with | h x => rfl
  continuous_toFun :=
    isQuotientMap_quotient_mk'.continuous_iff.mpr
      (continuous_quotient_mk'.comp (objectHomeomorph C).continuous)
  continuous_invFun :=
    isQuotientMap_quotient_mk'.continuous_iff.mpr
      (continuous_quotient_mk'.comp (objectHomeomorph C).symm.continuous)

@[simp, grind =]
theorem isomorphismClassesHomeomorph_apply_mk {C : Type*} [Category C] [TopologicalSpace C]
    (x : Cᵒᵖ) :
    isomorphismClassesHomeomorph C (Quotient.mk _ x) = Quotient.mk _ x.unop := rfl

@[simp, grind =]
theorem isomorphismClassesHomeomorph_symm_apply_mk {C : Type*} [Category C] [TopologicalSpace C]
    (x : C) :
    (isomorphismClassesHomeomorph C).symm (Quotient.mk _ x) = Quotient.mk _ (op x) := rfl

end Opposite

namespace CategoryTheory

section Witnesses

/-- Positive `[Nontrivial]` witness: `ℝᵒᵖ` is a proper topological category. -/
theorem isTopologicalCategory_real_op :
    IsTopologicalCategory ℝᵒᵖ ∧ IsProperCategory ℝᵒᵖ :=
  ⟨inferInstance, inferInstance⟩

/-- Negative witness: `ℝᵒᵖ` is not a groupoid (dual to `0 ≤ 1` having no inverse in `ℝ`). -/
theorem not_isGroupoid_real_op : ¬ IsGroupoid ℝᵒᵖ :=
  fun h ↦ not_isGroupoid_real ((isGroupoid_op_iff ℝ).mp h)

/-- Negative witness: `ℝᵒᵖ` is not an étale category. -/
theorem not_isEtaleCategory_real_op : ¬ IsEtaleCategory ℝᵒᵖ :=
  fun h ↦ not_isEtaleCategory_real ((isEtaleCategory_op_iff ℝ).mp h)

/-- Negative witness: equipping the total arrows of `Codiscrete ℝ` with the discrete topology `⊥`
yields an opposite category that also fails `IsTopologicalCategory`. -/
theorem not_isTopologicalCategory_codiscrete_real_bot_op :
    ¬ @IsTopologicalCategory (Codiscrete ℝ)ᵒᵖ inferInstance inferInstance
        (@Opposite.instTopologicalSpaceTotal (Codiscrete ℝ) inferInstance ⊥) := by
  intro h
  exact not_isTopologicalCategory_codiscrete_real_bot
    ((@isTopologicalCategory_op_iff (Codiscrete ℝ) inferInstance inferInstance ⊥).mp h)

end Witnesses

end CategoryTheory
