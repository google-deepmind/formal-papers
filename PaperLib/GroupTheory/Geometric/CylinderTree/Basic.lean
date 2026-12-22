module

public import Mathlib.GroupTheory.Commensurable
public import TauCeti.GroupTheory.GTree.Basic

/-!
# Admissible Cylinder Families, Geometric-Edge Actions, and Cylinders of `G`-Trees

Given a group `G` and an inversion-free `G`-tree `T`, grouping geometric edges whose stabilizers in
`G` are commensurable partitions `T.GeomEdge` into equivalence classes called *cylinders*. Without
any assumption on the edge stabilizers, `G` acts on `T.GeomEdge` with stabilizer
`MulAction.stabilizer G (T.toGeomEdge e) = MulAction.stabilizer G e`, descends to an action on the
quotient `T.Cylinder`, and satisfies the commensurator stabilizer law
`stabilizer G (T.toCylinder e) = Subgroup.Commensurable.commensurator (stabilizer G e)`.

When every dart stabilizer of `T` belongs to an *admissible cylinder family* `𝒜` of subgroups of
`G`—a conjugation-invariant collection of infinite subgroups in which infinite pairwise
intersections force commensurability—every cylinder spans a nonempty convex set of vertices of `T`
and distinct cylinders share at most one vertex.

## Main declarations

* `Subgroup.IsAdmissibleCylinderFamily`: predicate on `𝒜 : Set (Subgroup G)` requiring conjugation
  invariance, infinite members, and commensurability of members with infinite intersection.
* `TauCeti.GTree.instMulActionGeomEdge`, `TauCeti.GTree.smul_toGeomEdge_def`,
  `TauCeti.GTree.stabilizer_toGeomEdge`: canonical `G`-action on `T.GeomEdge` and equality of
  geometric-edge and dart stabilizers.
* `TauCeti.GTree.cylinderSetoid`, `TauCeti.GTree.Cylinder`, `TauCeti.GTree.mkCylinder`,
  `TauCeti.GTree.toCylinder`, `TauCeti.GTree.instMulActionCylinder`: commensurability setoid on
  `T.GeomEdge`, quotient type of cylinders, projection maps, and induced `G`-action.
* `TauCeti.GTree.stabilizer_mkCylinder`, `TauCeti.GTree.stabilizer_toCylinder`,
  `TauCeti.GTree.stabilizer_mk_toGeomEdge`: commensurator stabilizer law for cylinders.
* `TauCeti.GTree.Cylinder.vertices`, `TauCeti.GTree.Cylinder.isConvex_vertices`,
  `TauCeti.GTree.Cylinder.subsingleton_vertices_inter`: vertex set of a cylinder, its convexity in
  `T`, and at-most-one-vertex intersection of distinct cylinders.
-/

public section

open scoped Pointwise

universe u v w

/-! ### Admissible cylinder families of subgroups -/

namespace Subgroup

section Group

variable {G : Type*} [Group G]

/-- A set `𝒜` of subgroups of `G` is an *admissible cylinder family* if it is invariant under
conjugation in `G`, every member of `𝒜` is infinite, and any two members of `𝒜` with infinite
intersection are commensurable in `G`. -/
def IsAdmissibleCylinderFamily (𝒜 : Set (Subgroup G)) : Prop :=
  (∀ A ∈ 𝒜, ∀ g : G, MulAut.conj g • A ∈ 𝒜) ∧
    (∀ A ∈ 𝒜, Infinite A) ∧
    ∀ A₁ ∈ 𝒜, ∀ A₂ ∈ 𝒜, Infinite ↥(A₁ ⊓ A₂) → A₁.Commensurable A₂

/-- Definitional characterization of `Subgroup.IsAdmissibleCylinderFamily 𝒜`. -/
@[grind =]
theorem isAdmissibleCylinderFamily_iff {𝒜 : Set (Subgroup G)} :
    IsAdmissibleCylinderFamily 𝒜 ↔
      (∀ A ∈ 𝒜, ∀ g : G, MulAut.conj g • A ∈ 𝒜) ∧
        (∀ A ∈ 𝒜, Infinite A) ∧
        ∀ A₁ ∈ 𝒜, ∀ A₂ ∈ 𝒜, Infinite ↥(A₁ ⊓ A₂) → A₁.Commensurable A₂ :=
  Iff.rfl

/-- An admissible cylinder family is closed under conjugation by elements of `G`. -/
theorem IsAdmissibleCylinderFamily.conj_mem {𝒜 : Set (Subgroup G)}
    (h𝒜 : IsAdmissibleCylinderFamily 𝒜) {A : Subgroup G} (hA : A ∈ 𝒜) (g : G) :
    MulAut.conj g • A ∈ 𝒜 :=
  h𝒜.1 A hA g

/-- Every subgroup belonging to an admissible cylinder family is infinite. -/
theorem IsAdmissibleCylinderFamily.infinite {𝒜 : Set (Subgroup G)}
    (h𝒜 : IsAdmissibleCylinderFamily 𝒜) {A : Subgroup G} (hA : A ∈ 𝒜) :
    Infinite A :=
  h𝒜.2.1 A hA

/-- No subgroup in an admissible cylinder family is trivial. -/
theorem IsAdmissibleCylinderFamily.ne_bot {𝒜 : Set (Subgroup G)}
    (h𝒜 : IsAdmissibleCylinderFamily 𝒜) {A : Subgroup G} (hA : A ∈ 𝒜) :
    A ≠ ⊥ := by
  rintro rfl
  have : Infinite (⊥ : Subgroup G) := h𝒜.infinite hA
  exact not_finite (⊥ : Subgroup G)

/-- Two subgroups in an admissible cylinder family with infinite intersection are commensurable. -/
theorem IsAdmissibleCylinderFamily.commensurable_of_infinite_inf {𝒜 : Set (Subgroup G)}
    (h𝒜 : IsAdmissibleCylinderFamily 𝒜) {A₁ A₂ : Subgroup G}
    (h₁ : A₁ ∈ 𝒜) (h₂ : A₂ ∈ 𝒜) (hinf : Infinite ↥(A₁ ⊓ A₂)) :
    A₁.Commensurable A₂ :=
  h𝒜.2.2 A₁ h₁ A₂ h₂ hinf

/-- The empty collection of subgroups is vacuously an admissible cylinder family. -/
@[simp]
theorem isAdmissibleCylinderFamily_empty :
    IsAdmissibleCylinderFamily (∅ : Set (Subgroup G)) :=
  ⟨by simp, by simp, by simp⟩

/-- Admissible cylinder families are closed under intersection. -/
theorem IsAdmissibleCylinderFamily.inter {𝒜 ℬ : Set (Subgroup G)}
    (h𝒜 : IsAdmissibleCylinderFamily 𝒜) (hℬ : IsAdmissibleCylinderFamily ℬ) :
    IsAdmissibleCylinderFamily (𝒜 ∩ ℬ) :=
  ⟨fun _ hA g ↦ ⟨h𝒜.conj_mem hA.1 g, hℬ.conj_mem hA.2 g⟩,
    fun _ hA ↦ h𝒜.infinite hA.1,
    fun _ h₁ _ h₂ hinf ↦ h𝒜.commensurable_of_infinite_inf h₁.1 h₂.1 hinf⟩

/-- Admissible cylinder families transport across group isomorphisms. -/
theorem IsAdmissibleCylinderFamily.map_mulEquiv {G' : Type*} [Group G'] (e : G ≃* G')
    {𝒜 : Set (Subgroup G)} (h𝒜 : IsAdmissibleCylinderFamily 𝒜) :
    IsAdmissibleCylinderFamily ((Subgroup.map e.toMonoidHom) '' 𝒜) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨A, hA, rfl⟩ g'
    refine ⟨MulAut.conj (e.symm g') • A, h𝒜.conj_mem hA (e.symm g'), ?_⟩
    ext x
    change x ∈ (A.map (MulAut.conj (e.symm g')).toMonoidHom).map e.toMonoidHom ↔
      x ∈ (A.map e.toMonoidHom).map (MulAut.conj g').toMonoidHom
    rw [map_map, map_map]
    simp only [mem_map, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
      MulAut.conj_apply]
    refine ⟨?_, ?_⟩ <;> rintro ⟨a, ha, rfl⟩ <;> exact ⟨a, ha, by simp⟩
  · rintro _ ⟨A, hA, rfl⟩
    have : Infinite A := h𝒜.infinite hA
    exact Infinite.of_injective (fun x : A ↦ ⟨e x.val, mem_map_of_mem _ x.property⟩)
      fun x y hxy ↦ Subtype.ext (e.injective (congrArg Subtype.val hxy))
  · rintro _ ⟨A₁, h₁, rfl⟩ _ ⟨A₂, h₂, rfl⟩ hinf
    have hmap_inf :
        A₁.map e.toMonoidHom ⊓ A₂.map e.toMonoidHom = (A₁ ⊓ A₂).map e.toMonoidHom := by
      ext x
      simp only [mem_inf, mem_map, MulEquiv.coe_toMonoidHom]
      constructor
      · rintro ⟨⟨b₁, hb₁, rfl⟩, ⟨b₂, hb₂, heq⟩⟩
        have hb : b₂ = b₁ := e.injective heq
        exact ⟨b₁, ⟨hb₁, hb ▸ hb₂⟩, rfl⟩
      · rintro ⟨a, ⟨ha₁, ha₂⟩, rfl⟩
        exact ⟨⟨a, ha₁, rfl⟩, ⟨a, ha₂, rfl⟩⟩
    rw [hmap_inf] at hinf
    have hinf' : Infinite ↥(A₁ ⊓ A₂) := by
      let f : ↥((A₁ ⊓ A₂).map e.toMonoidHom) → ↥(A₁ ⊓ A₂) := fun x ↦
        ⟨e.symm x.val, by
          obtain ⟨a, ha, hae⟩ := mem_map.mp x.property
          have hsymm : e.symm x.val = a := e.symm_apply_eq.mpr hae.symm
          exact hsymm ▸ ha⟩
      exact Infinite.of_injective f fun x y hxy ↦
        Subtype.ext (e.symm.injective (congrArg Subtype.val hxy))
    exact (h𝒜.commensurable_of_infinite_inf h₁ h₂ hinf').map e.toMonoidHom

private lemma infinite_inf_of_commensurable {H K : Subgroup G} [Infinite H]
    (h : H.Commensurable K) : Infinite ↥(H ⊓ K) := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  have hfi : (K.subgroupOf H).FiniteIndex :=
    (isFiniteRelIndex_iff_finiteIndex (H := K) (K := H)).mp h.2
  let ι : ↥(K.subgroupOf H) → ↥(H ⊓ K) := fun x ↦ ⟨x.val.val, x.val.property, x.property⟩
  have hsub : Finite ↥(K.subgroupOf H) :=
    Finite.of_injective ι fun x y hxy ↦ by
      have hval : x.val.val = y.val.val := congrArg (fun z : ↥(H ⊓ K) ↦ z.val) hxy
      exact Subtype.ext (Subtype.ext hval)
  have : Finite H := (finite_iff_finite_and_finiteIndex (K.subgroupOf H)).mpr ⟨hsub, hfi⟩
  exact not_finite H

end Group

end Subgroup

/-! ### Geometric-edge action and cylinders -/

namespace TauCeti

namespace GTree

open SerreGraph _root_.MulAction

section ActionAndCylinders

variable {G : Type w} [Group G] (T : GTree.{u, v} G)

/-- The action of `G` on the darts of `T` descends to an action on its geometric edges `T.GeomEdge`,
since automorphisms of a Serre graph commute with dart reversal. -/
instance instMulActionGeomEdge : MulAction G T.GeomEdge where
  smul g := GeomEdge.lift T.toSerreGraph (fun d ↦ T.toGeomEdge (g • d))
    (fun d ↦ by rw [← T.rev_smul, toGeomEdge_rev])
  one_smul x := by
    obtain ⟨e, rfl⟩ := T.toGeomEdge_surjective x
    exact (GeomEdge.lift_toGeomEdge T.toSerreGraph (fun d ↦ T.toGeomEdge ((1 : G) • d))
      _ e).trans (congrArg T.toGeomEdge (one_smul G e))
  mul_smul g h x := by
    obtain ⟨e, rfl⟩ := T.toGeomEdge_surjective x
    have hgh := GeomEdge.lift_toGeomEdge T.toSerreGraph
      (fun d ↦ T.toGeomEdge ((g * h) • d))
      (fun d ↦ by rw [← T.rev_smul, toGeomEdge_rev]) e
    have hh := GeomEdge.lift_toGeomEdge T.toSerreGraph
      (fun d ↦ T.toGeomEdge (h • d))
      (fun d ↦ by rw [← T.rev_smul, toGeomEdge_rev]) e
    have hg := GeomEdge.lift_toGeomEdge T.toSerreGraph
      (fun d ↦ T.toGeomEdge (g • d))
      (fun d ↦ by rw [← T.rev_smul, toGeomEdge_rev]) (h • e)
    exact hgh.trans ((congrArg T.toGeomEdge (mul_smul g h e)).trans
      (hg.symm.trans (congrArg (GeomEdge.lift T.toSerreGraph (fun d ↦ T.toGeomEdge (g • d))
        (fun d ↦ by rw [← T.rev_smul, toGeomEdge_rev])) hh.symm)))

variable {T}

/-- Action of `g : G` on the geometric edge of a directed dart `e`. -/
theorem smul_toGeomEdge_def (g : G) (e : T.E) :
    g • T.toGeomEdge e = T.toGeomEdge (g • e) := by
  exact GeomEdge.lift_toGeomEdge T.toSerreGraph (fun d ↦ T.toGeomEdge (g • d)) _ e

/-- Equivariance of `toGeomEdge` under the `G`-action. -/
@[simp, grind =]
theorem toGeomEdge_smul (g : G) (e : T.E) :
    T.toGeomEdge (g • e) = g • T.toGeomEdge e :=
  (smul_toGeomEdge_def g e).symm

/-- Because `G` acts on `T` without edge inversions, the stabilizer of a geometric edge equals the
stabilizer of either of its constituent directed darts. -/
@[simp, grind =]
theorem stabilizer_toGeomEdge (e : T.E) :
    stabilizer G (T.toGeomEdge e) = stabilizer G e := by
  ext g
  rw [mem_stabilizer_iff, mem_stabilizer_iff, smul_toGeomEdge_def, toGeomEdge_eq_toGeomEdge_iff]
  refine ⟨fun h ↦ h.elim (fun hge ↦ hge.symm) fun hrev ↦ ?_, fun h ↦ .inl h.symm⟩
  have hge_rev : g • e = T.rev e := by
    calc
      g • e = T.rev (T.rev (g • e)) := (T.rev_rev (g • e)).symm
      _ = T.rev e := congrArg T.rev hrev.symm
  exact absurd hge_rev (T.smul_ne_rev g e)

/-- If `e` has stabilizer in an admissible cylinder family `𝒜`, so does every `G`-translate of
`e`. -/
theorem stabilizer_smul_dart_mem {𝒜 : Set (Subgroup G)}
    (h𝒜 : Subgroup.IsAdmissibleCylinderFamily 𝒜) {e : T.E}
    (he : stabilizer G e ∈ 𝒜) (g : G) :
    stabilizer G (g • e) ∈ 𝒜 := by
  rw [stabilizer_smul_eq_stabilizer_map_conj]
  exact h𝒜.conj_mem he g

variable (T) in
/-- The commensurability equivalence relation on geometric edges of `T`: two geometric edges are
related when their stabilizers in `G` are commensurable subgroups. -/
def cylinderSetoid : Setoid T.GeomEdge where
  r x₁ x₂ := (stabilizer G x₁).Commensurable (stabilizer G x₂)
  iseqv := ⟨fun _ ↦ .refl _, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Two geometric edges are related by `cylinderSetoid T` iff their stabilizers are commensurable.
-/
theorem cylinderSetoid_iff {x₁ x₂ : T.GeomEdge} :
    cylinderSetoid T x₁ x₂ ↔ (stabilizer G x₁).Commensurable (stabilizer G x₂) :=
  Iff.rfl

/-- Two darts lie in the same `cylinderSetoid T` class iff their dart stabilizers are commensurable.
-/
@[simp, grind =]
theorem cylinderSetoid_toGeomEdge_iff {e₁ e₂ : T.E} :
    cylinderSetoid T (T.toGeomEdge e₁) (T.toGeomEdge e₂) ↔
      (stabilizer G e₁).Commensurable (stabilizer G e₂) := by
  rw [cylinderSetoid_iff, stabilizer_toGeomEdge, stabilizer_toGeomEdge]

/-- Commensurability of geometric edges is invariant under the action of `G`. -/
@[simp, grind =]
theorem cylinderSetoid_smul_iff (g : G) {x₁ x₂ : T.GeomEdge} :
    cylinderSetoid T (g • x₁) (g • x₂) ↔ cylinderSetoid T x₁ x₂ := by
  change (stabilizer G (g • x₁)).Commensurable (stabilizer G (g • x₂)) ↔
    (stabilizer G x₁).Commensurable (stabilizer G x₂)
  rw [stabilizer_smul_eq_stabilizer_map_conj, stabilizer_smul_eq_stabilizer_map_conj]
  exact Subgroup.Commensurable.smul_iff (φ := MulAut.conj g)

variable (T) in
/-- A *cylinder* of an inversion-free `G`-tree `T` is a commensurability equivalence class of
geometric edges of `T`. -/
abbrev Cylinder : Type v :=
  Quotient (cylinderSetoid T)

variable (T) in
/-- The cylinder equivalence class of a geometric edge of `T`. -/
@[expose] def mkCylinder (x : T.GeomEdge) : Cylinder T :=
  Quotient.mk (cylinderSetoid T) x

/-- Every cylinder is the equivalence class of some geometric edge of `T`. -/
theorem mkCylinder_surjective : Function.Surjective (mkCylinder T) :=
  Quotient.mk_surjective

variable (T) in
/-- The cylinder containing the underlying geometric edge of a directed dart `e` of `T`. -/
def toCylinder (e : T.E) : Cylinder T :=
  T.mkCylinder (T.toGeomEdge e)

/-- Definitional factorization of `T.toCylinder e`. -/
theorem toCylinder_def (e : T.E) : T.toCylinder e = T.mkCylinder (T.toGeomEdge e) := by
  rfl

/-- A dart and its reverse belong to the same cylinder. -/
@[simp, grind =]
theorem toCylinder_rev (e : T.E) : T.toCylinder (T.rev e) = T.toCylinder e := by
  rw [toCylinder_def, toGeomEdge_rev, ← toCylinder_def]

/-- Every cylinder contains at least one directed dart of `T`. -/
theorem toCylinder_surjective : Function.Surjective (toCylinder T) := by
  intro Y
  obtain ⟨x, rfl⟩ := T.mkCylinder_surjective Y
  obtain ⟨e, rfl⟩ := T.toGeomEdge_surjective x
  exact ⟨e, rfl⟩

/-- `Cylinder T` is nonempty iff `T` has at least one dart. -/
@[simp]
theorem nonempty_cylinder_iff : Nonempty (Cylinder T) ↔ Nonempty T.E :=
  ⟨fun ⟨Y⟩ ↦ let ⟨e, _⟩ := T.toCylinder_surjective Y; ⟨e⟩,
   fun ⟨e⟩ ↦ ⟨T.toCylinder e⟩⟩

/-- When `T` has at least one dart, its set of cylinders is nonempty. -/
instance instNonemptyCylinder [Nonempty T.E] : Nonempty (Cylinder T) :=
  nonempty_cylinder_iff.mpr inferInstance

/-- Two geometric edges determine the same cylinder iff their stabilizers are commensurable. -/
theorem mkCylinder_eq_iff {x₁ x₂ : T.GeomEdge} :
    T.mkCylinder x₁ = T.mkCylinder x₂ ↔ (stabilizer G x₁).Commensurable (stabilizer G x₂) :=
  Quotient.eq

/-- Two directed darts determine the same cylinder iff their dart stabilizers are commensurable. -/
@[simp, grind =]
theorem toCylinder_eq_iff {e₁ e₂ : T.E} :
    T.toCylinder e₁ = T.toCylinder e₂ ↔
      (stabilizer G e₁).Commensurable (stabilizer G e₂) := by
  rw [toCylinder_def, toCylinder_def, mkCylinder_eq_iff, stabilizer_toGeomEdge,
    stabilizer_toGeomEdge]

/-- Lift a function on geometric edges invariant under `cylinderSetoid T` to `Cylinder T`. -/
def Cylinder.lift {β : Sort*} (f : T.GeomEdge → β)
    (hf : ∀ x₁ x₂, cylinderSetoid T x₁ x₂ → f x₁ = f x₂) : Cylinder T → β :=
  Quotient.lift f hf

/-- Evaluating `Cylinder.lift f hf` on `T.mkCylinder x` recovers `f x`. -/
@[simp]
theorem Cylinder.lift_mkCylinder {β : Sort*} (f : T.GeomEdge → β)
    (hf : ∀ x₁ x₂, cylinderSetoid T x₁ x₂ → f x₁ = f x₂) (x : T.GeomEdge) :
    Cylinder.lift f hf (T.mkCylinder x) = f x := by
  rfl

/-- The `G`-invariant commensurability relation induces a canonical `G`-action on `Cylinder T`. -/
instance instMulActionCylinder : MulAction G (Cylinder T) where
  smul g := Cylinder.lift (fun x ↦ T.mkCylinder (g • x))
    fun _ _ h ↦ mkCylinder_eq_iff.mpr (cylinderSetoid_iff.mp ((cylinderSetoid_smul_iff g).mpr h))
  one_smul Y := by
    obtain ⟨x, rfl⟩ := T.mkCylinder_surjective Y
    exact (Cylinder.lift_mkCylinder (fun y ↦ T.mkCylinder ((1 : G) • y)) _ x).trans
      (congrArg (mkCylinder T) (one_smul G x))
  mul_smul g h Y := by
    obtain ⟨x, rfl⟩ := T.mkCylinder_surjective Y
    have hgh := Cylinder.lift_mkCylinder (fun y ↦ T.mkCylinder ((g * h) • y))
      (fun _ _ hy ↦ mkCylinder_eq_iff.mpr
        (cylinderSetoid_iff.mp ((cylinderSetoid_smul_iff (g * h)).mpr hy))) x
    have hh := Cylinder.lift_mkCylinder (fun y ↦ T.mkCylinder (h • y))
      (fun _ _ hy ↦ mkCylinder_eq_iff.mpr
        (cylinderSetoid_iff.mp ((cylinderSetoid_smul_iff h).mpr hy))) x
    have hg := Cylinder.lift_mkCylinder (fun y ↦ T.mkCylinder (g • y))
      (fun _ _ hy ↦ mkCylinder_eq_iff.mpr
        (cylinderSetoid_iff.mp ((cylinderSetoid_smul_iff g).mpr hy))) (h • x)
    exact hgh.trans ((congrArg (mkCylinder T) (mul_smul g h x)).trans
      (hg.symm.trans (congrArg (Cylinder.lift (fun y ↦ T.mkCylinder (g • y)) _) hh.symm)))

/-- Action of `g : G` on `T.mkCylinder x`. -/
theorem smul_mkCylinder (g : G) (x : T.GeomEdge) :
    g • T.mkCylinder x = T.mkCylinder (g • x) :=
  Cylinder.lift_mkCylinder (fun y ↦ T.mkCylinder (g • y)) _ x

/-- Action of `G` on the cylinder of a dart `e`. -/
theorem smul_toCylinder (g : G) (e : T.E) :
    g • T.toCylinder e = T.toCylinder (g • e) := by
  rw [toCylinder_def, smul_mkCylinder, ← toGeomEdge_smul, ← toCylinder_def]

/-- Equivariance of `toCylinder` under the `G`-action. -/
@[simp, grind =]
theorem toCylinder_smul (g : G) (e : T.E) :
    T.toCylinder (g • e) = g • T.toCylinder e :=
  (smul_toCylinder g e).symm

/-- **Commensurator Stabilizer Law** (for geometric edges): the stabilizer in `G` of the cylinder of
a geometric edge `x` equals the commensurator in `G` of `stabilizer G x`. -/
theorem stabilizer_mkCylinder (x : T.GeomEdge) :
    stabilizer G (T.mkCylinder x) =
      Subgroup.Commensurable.commensurator (stabilizer G x) := by
  ext g
  rw [mem_stabilizer_iff, smul_mkCylinder, mkCylinder_eq_iff,
    stabilizer_smul_eq_stabilizer_map_conj, Subgroup.Commensurable.commensurator_mem_iff]
  rfl

/-- **Commensurator Stabilizer Law**: for every dart `e` of `T`, the stabilizer in `G` of its
cylinder `T.toCylinder e` equals the commensurator of the dart stabilizer `stabilizer G e`. -/
@[simp, grind =]
theorem stabilizer_toCylinder (e : T.E) :
    stabilizer G (T.toCylinder e) =
      Subgroup.Commensurable.commensurator (stabilizer G e) := by
  rw [toCylinder_def, stabilizer_mkCylinder, stabilizer_toGeomEdge]

/-- Action of `g : G` on a cylinder written in quotient bracket notation `⟦x⟧`. -/
@[simp, grind =]
theorem smul_mk_cylinder (g : G) (x : T.GeomEdge) :
    g • (⟦x⟧ : Cylinder T) = (⟦g • x⟧ : Cylinder T) :=
  smul_mkCylinder g x

/-- **Commensurator Stabilizer Law** (in quotient bracket notation `⟦T.toGeomEdge e⟧`): for every
dart `e` of `T`, the stabilizer in `G` of `⟦T.toGeomEdge e⟧ : Cylinder T` equals the commensurator
of `stabilizer G e`. -/
@[simp, grind =]
theorem stabilizer_mk_toGeomEdge (e : T.E) :
    stabilizer G (⟦T.toGeomEdge e⟧ : Cylinder T) =
      Subgroup.Commensurable.commensurator (stabilizer G e) :=
  stabilizer_toCylinder e

namespace Cylinder

/-- The set of vertices of `T` incident to at least one geometric edge in the cylinder `Y`. -/
def vertices (Y : Cylinder T) : Set T.V :=
  {v : T.V | ∃ e : T.E, T.toCylinder e = Y ∧ T.src e = v}

/-- Definitional formula for `Cylinder.vertices Y`. -/
theorem vertices_def (Y : Cylinder T) :
    Y.vertices = {v : T.V | ∃ e : T.E, T.toCylinder e = Y ∧ T.src e = v} := by
  rfl

/-- A vertex `v` lies in `Y.vertices` iff it is the source of some dart in `Y`. -/
@[simp, grind =]
theorem mem_vertices_iff {Y : Cylinder T} {v : T.V} :
    v ∈ Y.vertices ↔ ∃ e : T.E, T.toCylinder e = Y ∧ T.src e = v :=
  Iff.rfl

/-- The initial vertex of any dart belongs to the vertex set of its cylinder. -/
theorem src_mem_vertices (e : T.E) :
    T.src e ∈ (T.toCylinder e).vertices :=
  ⟨e, rfl, rfl⟩

/-- The terminal vertex of any dart belongs to the vertex set of its cylinder. -/
theorem tgt_mem_vertices (e : T.E) :
    T.tgt e ∈ (T.toCylinder e).vertices :=
  ⟨T.rev e, T.toCylinder_rev e, T.src_rev e⟩

/-- Every cylinder of `T` has a nonempty vertex set. -/
theorem vertices_nonempty (Y : Cylinder T) : Y.vertices.Nonempty := by
  obtain ⟨e, rfl⟩ := T.toCylinder_surjective Y
  exact ⟨T.src e, src_mem_vertices e⟩

/-- Equivariance of vertex membership across `G`-translates of cylinders. -/
@[grind =]
theorem smul_mem_smul_vertices_iff (g : G) (v : T.V) (Y : Cylinder T) :
    g • v ∈ (g • Y).vertices ↔ v ∈ Y.vertices := by
  constructor
  · rintro ⟨e, heY, hev⟩
    refine ⟨g⁻¹ • e, ?_, ?_⟩
    · apply MulAction.injective g
      change g • T.toCylinder (g⁻¹ • e) = g • Y
      rw [← toCylinder_smul, smul_inv_smul, heY]
    · apply MulAction.injective g
      change g • T.src (g⁻¹ • e) = g • v
      rw [← T.src_smul, smul_inv_smul, hev]
  · rintro ⟨e, rfl, rfl⟩
    exact ⟨g • e, T.toCylinder_smul g e, T.src_smul g e⟩

/-- Membership of a vertex `v` in a translated cylinder `g • Y` reduces to `g⁻¹ • v ∈ Y.vertices`.
-/
theorem mem_smul_vertices_iff (g : G) (v : T.V) (Y : Cylinder T) :
    v ∈ (g • Y).vertices ↔ g⁻¹ • v ∈ Y.vertices := by
  conv_lhs => rw [← smul_inv_smul g v]
  exact smul_mem_smul_vertices_iff g (g⁻¹ • v) Y

/-- When all dart stabilizers belong to an admissible cylinder family `𝒜`, every dart on a reduced
path between two vertices of a cylinder `Y` belongs to `Y`. -/
theorem mem_cylinder_of_mem_darts {𝒜 : Set (Subgroup G)}
    (h𝒜 : Subgroup.IsAdmissibleCylinderFamily 𝒜)
    (hT : ∀ e : T.E, stabilizer G e ∈ 𝒜) {Y : Cylinder T} {a b : T.V}
    (ha : a ∈ Y.vertices) (hb : b ∈ Y.vertices) {p : T.Path a b}
    (hp : Path.IsReduced T.toSerreGraph p) {f : T.E}
    (hf : f ∈ Path.darts T.toSerreGraph p) :
    T.toCylinder f = Y := by
  obtain ⟨e₁, rfl, rfl⟩ := ha
  obtain ⟨e₂, he₂, rfl⟩ := hb
  have hcomm₁₂ : (stabilizer G e₁).Commensurable (stabilizer G e₂) :=
    toCylinder_eq_iff.mp he₂.symm
  have : Infinite ↥(stabilizer G e₁) := h𝒜.infinite (hT e₁)
  have : Infinite ↥(stabilizer G e₁ ⊓ stabilizer G e₂) :=
    Subgroup.infinite_inf_of_commensurable hcomm₁₂
  have hle : stabilizer G e₁ ⊓ stabilizer G e₂ ≤ stabilizer G e₁ ⊓ stabilizer G f := by
    intro g hg
    refine ⟨hg.1, mem_stabilizer_iff.mpr ?_⟩
    have hga : T.action g • T.src e₁ = T.src e₁ := by
      rw [← smul_vertex_def, ← T.src_smul, mem_stabilizer_iff.mp hg.1]
    have hgb : T.action g • T.src e₂ = T.src e₂ := by
      rw [← smul_vertex_def, ← T.src_smul, mem_stabilizer_iff.mp hg.2]
    exact Aut.smul_eq_of_mem_darts (IsTree.isAcyclic _ T.isTree) (T.action g) hga hgb hp hf
  have hinf₁f : Infinite ↥(stabilizer G e₁ ⊓ stabilizer G f) :=
    Infinite.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)
  exact (toCylinder_eq_iff.mpr
    (h𝒜.commensurable_of_infinite_inf (hT e₁) (hT f) hinf₁f)).symm

/-- Every cylinder of an `𝒜`-tree over an admissible cylinder family `𝒜` spans a convex vertex set
in `T`. -/
theorem isConvex_vertices {𝒜 : Set (Subgroup G)}
    (h𝒜 : Subgroup.IsAdmissibleCylinderFamily 𝒜)
    (hT : ∀ e : T.E, stabilizer G e ∈ 𝒜) (Y : Cylinder T) :
    T.IsConvex Y.vertices :=
  isConvex_iff.mpr fun _ ha _ hb _ hp f hf ↦
    ⟨f, mem_cylinder_of_mem_darts h𝒜 hT ha hb hp hf, rfl⟩

/-- Any two distinct cylinders of an `𝒜`-tree over an admissible cylinder family `𝒜` share at most
one vertex of `T`. -/
theorem subsingleton_vertices_inter {𝒜 : Set (Subgroup G)}
    (h𝒜 : Subgroup.IsAdmissibleCylinderFamily 𝒜)
    (hT : ∀ e : T.E, stabilizer G e ∈ 𝒜) {Y₁ Y₂ : Cylinder T} (hY : Y₁ ≠ Y₂) :
    (Y₁.vertices ∩ Y₂.vertices).Subsingleton := by
  intro u hu w hw
  by_contra huw
  obtain ⟨p, hp, -⟩ := T.isTree.existsUnique_isReduced u w
  have hne : Path.darts T.toSerreGraph p ≠ [] :=
    fun hnil ↦ huw (Path.eq_of_darts_eq_nil T.toSerreGraph p hnil)
  obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil (Path.darts T.toSerreGraph p) hne
  have h₁ := mem_cylinder_of_mem_darts h𝒜 hT hu.1 hw.1 hp hf
  have h₂ := mem_cylinder_of_mem_darts h𝒜 hT hu.2 hw.2 hp hf
  exact hY (h₁.symm.trans h₂)

end Cylinder

end ActionAndCylinders

end GTree

end TauCeti
