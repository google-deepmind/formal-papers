module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.Abelianization.Defs
public import TauCeti.GroupTheory.GraphOfGroups.Path

import TauCeti.GroupTheory.GraphOfGroups.OneEdge

/-!
# Morphisms, Topological Retractions, and Abelianization of Graphs of Groups

This module develops orientations of arbitrary Serre graphs, strict morphisms of graphs of groups
(`TauCeti.GraphOfGroups.StrictHom`) and their induced homomorphisms on paths and fundamental
groups, the canonical topological retraction onto the free group of non-tree oriented edges with
its normal-closure kernel theorem, and the Mayer–Vietoris abelianization splitting of
`TauCeti.GraphOfGroups.π₁Tree`.

## Main declarations

- `TauCeti.SerreGraph.exists_isOrientation`, `TauCeti.SerreGraph.IsOrientation.rev_image`,
  `TauCeti.SerreGraph.IsOrientation.revEquivCompl`, `TauCeti.SerreGraph.IsOrientation.compl_rev`,
  `TauCeti.SerreGraph.IsOrientation.geomEdgeEquiv`, `TauCeti.SerreGraph.segment_isOrientation`:
  orientations and geometric-edge equivalences
- `TauCeti.SerreGraph.Hom.mapGeomEdge`, `TauCeti.GraphOfGroups.StrictHom`,
  `TauCeti.GraphOfGroups.StrictHom.comm_α`, `TauCeti.GraphOfGroups.StrictHom.id`,
  `TauCeti.GraphOfGroups.StrictHom.comp`, `TauCeti.GraphOfGroups.StrictHom.mapLetter`,
  `TauCeti.GraphOfGroups.StrictHom.mapPath`, `TauCeti.GraphOfGroups.StrictHom.homotopic_mapPath`,
  `TauCeti.GraphOfGroups.StrictHom.mapπ₁`, `TauCeti.GraphOfGroups.StrictHom.mapπ₁Tree`:
  morphisms and functoriality on paths, `π₁`, and `π₁Tree`
- `TauCeti.GraphOfGroups.trivial`, `TauCeti.GraphOfGroups.StrictHom.toTrivial`,
  `TauCeti.GraphOfGroups.π₁Tree.mapSubset`, `TauCeti.GraphOfGroups.π₁Tree.toUniv`,
  `TauCeti.GraphOfGroups.π₁Tree.toFreeGroup`, `TauCeti.GraphOfGroups.π₁Tree.freeGroupSection`,
  `TauCeti.GraphOfGroups.π₁Tree.rightInverse_freeGroupSection_toFreeGroup`,
  `TauCeti.GraphOfGroups.π₁Tree.ker_toFreeGroup`: trivial graph of groups, subset quotients, split
  retraction onto `FreeGroup ↥(O \ T)`, and normal-closure kernel theorem
- `TauCeti.GraphOfGroups.π₁Tree.edge_univ`, `TauCeti.GraphOfGroups.π₁Tree.of_univ_ω_eq_α`,
  `TauCeti.GraphOfGroups.π₁Tree.abelianizationMulEquiv`: Mayer–Vietoris abelianization splitting
- `TauCeti.GraphOfGroups.loopZMod2`, `TauCeti.GraphOfGroups.loopZMod2_ker_toFreeGroup_nontrivial`,
  `TauCeti.GraphOfGroups.loopZMod2_abelianization_factors_nontrivial`: nontrivial witnesses
-/

public section

namespace TauCeti

namespace SerreGraph

section Orientation
universe u v
variable {Γ : SerreGraph.{u, v}}

/-- Under dart reversal, the image of any orientation `O` of `Γ` is its complement `Oᶜ`. -/
theorem IsOrientation.rev_image {O : Set Γ.E} (hO : Γ.IsOrientation O) : Γ.rev '' O = Oᶜ := by
  ext e; simp only [Set.mem_image, Set.mem_compl_iff]
  exact ⟨fun ⟨f, hf, hfe⟩ ↦ hfe ▸ hO.rev_notMem_of_mem Γ f hf,
    fun he ↦ ⟨Γ.rev e, (hO.mem_rev_iff Γ e).mpr he, Γ.rev_rev e⟩⟩

/-- Dart reversal restricts to an equivalence between any orientation `O` of `Γ` and `Oᶜ`. -/
def IsOrientation.revEquivCompl {O : Set Γ.E} (hO : Γ.IsOrientation O) : ↥O ≃ ↥Oᶜ where
  toFun e := ⟨Γ.rev e.val, hO.rev_notMem_of_mem Γ e.val e.property⟩
  invFun f := ⟨Γ.rev f.val, (hO.mem_rev_iff Γ f.val).mpr f.property⟩
  left_inv e := Subtype.ext (Γ.rev_rev e.val)
  right_inv f := Subtype.ext (Γ.rev_rev f.val)

/-- Coercion of `hO.revEquivCompl e` to `Γ.E` is `Γ.rev e.1`. -/
@[simp, grind =] theorem IsOrientation.revEquivCompl_apply_coe {O : Set Γ.E}
    (hO : Γ.IsOrientation O) (e : ↥O) : (hO.revEquivCompl e : Γ.E) = Γ.rev e.val := (rfl)

/-- Coercion of `hO.revEquivCompl.symm f` to `Γ.E` is `Γ.rev f.1`. -/
@[simp, grind =] theorem IsOrientation.revEquivCompl_symm_apply_coe {O : Set Γ.E}
    (hO : Γ.IsOrientation O) (f : ↥Oᶜ) : (hO.revEquivCompl.symm f : Γ.E) = Γ.rev f.val := (rfl)

/-- The complement `Oᶜ` of an orientation `O` of a Serre graph `Γ` is again an orientation. -/
theorem IsOrientation.compl_rev {O : Set Γ.E} (hO : Γ.IsOrientation O) : Γ.IsOrientation Oᶜ := by
  rw [Γ.isOrientation_iff]; intro e; simp only [Set.mem_compl_iff, not_not]
  exact ⟨fun he ↦ (hO.mem_rev_iff Γ e).mpr he, fun hr he ↦ hO.rev_notMem_of_mem Γ e he hr⟩

/-- An orientation `O` of `Γ` is in canonical bijection with `Γ.GeomEdge` via `Γ.toGeomEdge`. -/
noncomputable def IsOrientation.geomEdgeEquiv {O : Set Γ.E} (hO : Γ.IsOrientation O) :
    ↥O ≃ Γ.GeomEdge :=
  Equiv.ofBijective (fun x : ↥O ↦ Γ.toGeomEdge x.val)
    ⟨fun x y hxy ↦ by
      rcases Γ.toGeomEdge_eq_toGeomEdge_iff.mp hxy with h | h
      · exact Subtype.ext h.symm
      · exact False.elim (hO.rev_notMem_of_mem Γ x.val x.property (h ▸ y.property)),
     fun y ↦ by
      obtain ⟨e, rfl⟩ := Γ.toGeomEdge_surjective y
      by_cases he : e ∈ O
      · exact ⟨⟨e, he⟩, rfl⟩
      · exact ⟨⟨Γ.rev e, (hO.mem_rev_iff Γ e).mpr he⟩, Γ.toGeomEdge_rev e⟩⟩

/-- Forward evaluation of `hO.geomEdgeEquiv` sends `x : ↥O` to `Γ.toGeomEdge x.1`. -/
@[simp, grind =] theorem IsOrientation.geomEdgeEquiv_apply {O : Set Γ.E} (hO : Γ.IsOrientation O)
    (x : ↥O) : hO.geomEdgeEquiv x = Γ.toGeomEdge x.val := (rfl)

/-- Inverse of `hO.geomEdgeEquiv` on `Γ.toGeomEdge e` returns `⟨e, he⟩` when `e ∈ O`. -/
@[simp, grind =] theorem IsOrientation.geomEdgeEquiv_symm_toGeomEdge_of_mem {O : Set Γ.E}
    (hO : Γ.IsOrientation O) {e : Γ.E} (he : e ∈ O) :
    hO.geomEdgeEquiv.symm (Γ.toGeomEdge e) = ⟨e, he⟩ := hO.geomEdgeEquiv.symm_apply_eq.mpr rfl

/-- Inverse of `hO.geomEdgeEquiv` on `Γ.toGeomEdge e` returns `Γ.rev e` when `e ∉ O`. -/
@[simp, grind =] theorem IsOrientation.geomEdgeEquiv_symm_toGeomEdge_of_notMem {O : Set Γ.E}
    (hO : Γ.IsOrientation O) {e : Γ.E} (he : e ∉ O) :
    hO.geomEdgeEquiv.symm (Γ.toGeomEdge e) = ⟨Γ.rev e, (hO.mem_rev_iff Γ e).mpr he⟩ :=
  hO.geomEdgeEquiv.symm_apply_eq.mpr (Γ.toGeomEdge_rev e).symm

/-- The singleton `{false}` is an orientation of `SerreGraph.segment`. -/
theorem segment_isOrientation : segment.IsOrientation {false} := by
  rw [segment.isOrientation_iff]; intro b
  change (b ∈ ({false} : Set Bool)) ↔ ((!b) ∉ ({false} : Set Bool))
  cases b <;> decide

/-- Non-vacuity and non-tautology witnesses for `SerreGraph.IsOrientation` on `segment.E`. -/
theorem segment_exists_isOrientation_and_not :
    (∃ O : Set segment.E, segment.IsOrientation O) ∧
      (∃ O : Set segment.E, ¬ segment.IsOrientation O) :=
  ⟨⟨{false}, segment_isOrientation⟩, ⟨∅, fun h ↦ Set.notMem_empty false
    (((segment.isOrientation_iff ∅).mp h false).mpr (Set.notMem_empty _))⟩⟩

end Orientation

section MapGeomEdge
universe u₁ v₁ u₂ v₂ u₃ v₃

/-- The map on geometric edges induced by a morphism of Serre graphs. -/
def Hom.mapGeomEdge {Γ : SerreGraph.{u₁, v₁}} {Δ : SerreGraph.{u₂, v₂}}
    (f : Γ.Hom Δ) : Γ.GeomEdge → Δ.GeomEdge :=
  GeomEdge.lift Γ (fun e ↦ Δ.toGeomEdge (f.mapE e)) (fun e ↦ by rw [f.map_rev, Δ.toGeomEdge_rev])

/-- Definitional unfolding of `f.mapGeomEdge` via `GeomEdge.lift`. -/
theorem Hom.mapGeomEdge_def {Γ : SerreGraph.{u₁, v₁}} {Δ : SerreGraph.{u₂, v₂}} (f : Γ.Hom Δ) :
    f.mapGeomEdge = GeomEdge.lift Γ (fun e ↦ Δ.toGeomEdge (f.mapE e))
      (fun e ↦ by rw [f.map_rev, Δ.toGeomEdge_rev]) := (rfl)

/-- Evaluating `f.mapGeomEdge` on `Γ.toGeomEdge e` yields `Δ.toGeomEdge (f.mapE e)`. -/
@[simp, grind =] theorem Hom.mapGeomEdge_toGeomEdge {Γ : SerreGraph.{u₁, v₁}}
    {Δ : SerreGraph.{u₂, v₂}} (f : Γ.Hom Δ) (e : Γ.E) :
    f.mapGeomEdge (Γ.toGeomEdge e) = Δ.toGeomEdge (f.mapE e) := GeomEdge.lift_toGeomEdge Γ _ _ e

/-- The identity Serre-graph morphism induces the identity on geometric edges. -/
@[simp, grind =] theorem Hom.mapGeomEdge_id (Γ : SerreGraph.{u₁, v₁}) (y : Γ.GeomEdge) :
    (Hom.id Γ).mapGeomEdge y = y := by obtain ⟨e, rfl⟩ := Γ.toGeomEdge_surjective y; simp

/-- Induced maps on geometric edges are functorial under composition. -/
@[simp, grind =] theorem Hom.mapGeomEdge_comp {Γ : SerreGraph.{u₁, v₁}} {Δ : SerreGraph.{u₂, v₂}}
    {Θ : SerreGraph.{u₃, v₃}} (g : Δ.Hom Θ) (f : Γ.Hom Δ) (y : Γ.GeomEdge) :
    (Hom.comp g f).mapGeomEdge y = g.mapGeomEdge (f.mapGeomEdge y) := by
  obtain ⟨e, rfl⟩ := Γ.toGeomEdge_surjective y; simp

end MapGeomEdge
end SerreGraph

namespace GraphOfGroups

section StrictHom
universe u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂ u₃ v₃ w₃ x₃ u₄ v₄ w₄ x₄

/-- A strict morphism `F : 𝔸.StrictHom 𝔹` between graphs of groups over Serre graphs `Γ` and `Δ`
consists of an underlying Serre-graph morphism `graphHom : Γ.Hom Δ`, vertex-group homomorphisms
`mapVertex v`, and geometric-edge-group homomorphisms `mapEdge y` intertwining `ω`. -/
@[ext]
structure StrictHom {Γ : SerreGraph.{u₁, v₁}} {Δ : SerreGraph.{u₂, v₂}}
    (𝔸 : GraphOfGroups.{u₁, v₁, w₁, x₁} Γ) (𝔹 : GraphOfGroups.{u₂, v₂, w₂, x₂} Δ) where
  /-- The underlying morphism of Serre graphs. -/
  graphHom : Γ.Hom Δ
  /-- The homomorphism between vertex groups over each vertex `v : Γ.V`. -/
  mapVertex : ∀ v : Γ.V, 𝔸.vertexGroup v →* 𝔹.vertexGroup (graphHom.mapV v)
  /-- The homomorphism between edge groups over each geometric edge `y : Γ.GeomEdge`. -/
  mapEdge : ∀ y : Γ.GeomEdge, 𝔸.edgeGroup y →* 𝔹.edgeGroup (graphHom.mapGeomEdge y)
  /-- Compatibility of vertex and edge homomorphisms with the terminal boundary maps `ω`. -/
  comm_ω : ∀ (e : Γ.E) (c : 𝔸.edgeGroup (Γ.toGeomEdge e)),
    MulEquiv.cast (M := 𝔹.vertexGroup) (graphHom.map_tgt Γ e)
      (𝔹.ω (graphHom.mapE e)
        (MulEquiv.cast (M := 𝔹.edgeGroup) (graphHom.mapGeomEdge_toGeomEdge e)
          (mapEdge (Γ.toGeomEdge e) c))) =
    mapVertex (Γ.tgt e) (𝔸.ω e c)

attribute [grind =] StrictHom.comm_ω

namespace StrictHom
variable {Γ : SerreGraph.{u₁, v₁}} {Δ : SerreGraph.{u₂, v₂}}
  {Θ : SerreGraph.{u₃, v₃}} {Ξ : SerreGraph.{u₄, v₄}}
  {𝔸 : GraphOfGroups.{u₁, v₁, w₁, x₁} Γ} {𝔹 : GraphOfGroups.{u₂, v₂, w₂, x₂} Δ}
  {ℂ : GraphOfGroups.{u₃, v₃, w₃, x₃} Θ} {𝔻 : GraphOfGroups.{u₄, v₄, w₄, x₄} Ξ}
private theorem dcongr_heq {α : Sort*} {P Q : α → Sort*} (f : ∀ a, P a → Q a)
    {a₁ a₂ : α} (ha : a₁ = a₂) {x₁ : P a₁} {x₂ : P a₂} (hx : x₁ ≍ x₂) :
    f a₁ x₁ ≍ f a₂ x₂ := by cases ha; cases hx; rfl

private theorem mulEquiv_cast_heq {α : Type*} {M : α → Type*} [∀ a, Mul (M a)]
    {a₁ a₂ : α} (h : a₁ = a₂) (x : M a₁) : MulEquiv.cast (M := M) h x ≍ x := by cases h; simp

private theorem toMonoidHom_cast_heq {α : Type*} {M : α → Type*} [∀ a, MulOneClass (M a)]
    {a₁ a₂ : α} (h : a₁ = a₂) (x : M a₁) : (MulEquiv.cast (M := M) h).toMonoidHom x ≍ x := by
  cases h; simp

/-- Extensionality for morphisms of graphs of groups via cast-transported pointwise agreement. -/
theorem ext_of_eq {F G : 𝔸.StrictHom 𝔹} (hG : F.graphHom = G.graphHom)
    (hV : ∀ (v : Γ.V) (a : 𝔸.vertexGroup v),
      MulEquiv.cast (M := fun φ : Γ.Hom Δ ↦ 𝔹.vertexGroup (φ.mapV v)) hG
        (F.mapVertex v a) = G.mapVertex v a)
    (hE : ∀ (y : Γ.GeomEdge) (c : 𝔸.edgeGroup y),
      MulEquiv.cast (M := fun φ : Γ.Hom Δ ↦ 𝔹.edgeGroup (φ.mapGeomEdge y)) hG
        (F.mapEdge y c) = G.mapEdge y c) : F = G := by
  cases F; cases G; dsimp only at hG hV hE; subst hG; congr
  · funext v; exact MonoidHom.ext fun a ↦ by simpa using hV v a
  · funext y; exact MonoidHom.ext fun c ↦ by simpa using hE y c

/-- Derived compatibility of a morphism of graphs of groups with the initial boundary maps `α`. -/
@[grind =] theorem comm_α (F : 𝔸.StrictHom 𝔹) (e : Γ.E) (c : 𝔸.edgeGroup (Γ.toGeomEdge e)) :
    MulEquiv.cast (M := 𝔹.vertexGroup) (F.graphHom.map_src e)
      (𝔹.α (F.graphHom.mapE e)
        (MulEquiv.cast (M := 𝔹.edgeGroup) (F.graphHom.mapGeomEdge_toGeomEdge e)
          (F.mapEdge (Γ.toGeomEdge e) c))) =
    F.mapVertex (Γ.src e) (𝔸.α e c) := by
  let c' := MulEquiv.cast (M := 𝔸.edgeGroup) (Γ.toGeomEdge_rev e).symm c
  let d := MulEquiv.cast (M := 𝔹.edgeGroup) (F.graphHom.mapGeomEdge_toGeomEdge e)
    (F.mapEdge (Γ.toGeomEdge e) c)
  let d' := MulEquiv.cast (M := 𝔹.edgeGroup) (F.graphHom.mapGeomEdge_toGeomEdge (Γ.rev e))
    (F.mapEdge (Γ.toGeomEdge (Γ.rev e)) c')
  have hdd' : MulEquiv.cast (M := 𝔹.edgeGroup) (Δ.toGeomEdge_rev (F.graphHom.mapE e)).symm d ≍ d' :=
    (mulEquiv_cast_heq _ _).trans <| (mulEquiv_cast_heq _ _).trans <|
      (dcongr_heq (fun y ↦ F.mapEdge y) (Γ.toGeomEdge_rev e) (mulEquiv_cast_heq _ c)).symm.trans
        (mulEquiv_cast_heq _ _).symm
  apply eq_of_heq
  have h1 : MulEquiv.cast (M := 𝔹.vertexGroup) (F.graphHom.map_src e) (𝔹.α (F.graphHom.mapE e) d) ≍
      𝔹.ω (F.graphHom.mapE (Γ.rev e)) d' := by
    rw [𝔹.α_apply]
    exact (mulEquiv_cast_heq _ _).trans <| (mulEquiv_cast_heq _ _).trans <|
      dcongr_heq (fun f ↦ 𝔹.ω f) (F.graphHom.map_rev e).symm hdd'
  have h2 : 𝔹.ω (F.graphHom.mapE (Γ.rev e)) d' ≍ F.mapVertex (Γ.src e) (𝔸.α e c) := by
    rw [𝔸.α_apply]
    exact ((mulEquiv_cast_heq _ _).symm.trans (heq_of_eq (F.comm_ω (Γ.rev e) c'))).trans <|
      dcongr_heq (fun v ↦ F.mapVertex v) (Γ.tgt_rev e) (mulEquiv_cast_heq _ _).symm
  exact h1.trans h2

/-- The identity morphism of a graph of groups `𝔸`. -/
@[expose] def id (𝔸 : GraphOfGroups.{u₁, v₁, w₁, x₁} Γ) : 𝔸.StrictHom 𝔸 where
  graphHom := ⟨_root_.id, _root_.id, fun _ ↦ rfl, fun _ ↦ rfl⟩
  mapVertex v := MonoidHom.id (𝔸.vertexGroup v)
  mapEdge y := (MulEquiv.cast (M := 𝔸.edgeGroup)
    (by obtain ⟨e, rfl⟩ := Γ.toGeomEdge_surjective y; simp)).toMonoidHom
  comm_ω _ _ := by
    simp only [_root_.id_eq, MonoidHom.id_apply, MulEquiv.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass, MulEquiv.cast_apply, cast_cast, cast_eq]

/-- The underlying Serre-graph morphism of `StrictHom.id 𝔸` is `SerreGraph.Hom.id Γ`. -/
theorem id_graphHom (𝔸 : GraphOfGroups.{u₁, v₁, w₁, x₁} Γ) :
    (id 𝔸).graphHom = SerreGraph.Hom.id Γ :=
  SerreGraph.Hom.ext _ (SerreGraph.Hom.id_mapV Γ).symm (SerreGraph.Hom.id_mapE Γ).symm

/-- The vertex map of `StrictHom.id 𝔸` is the identity. -/
@[simp, grind =] theorem id_graphHom_mapV (𝔸 : GraphOfGroups.{u₁, v₁, w₁, x₁} Γ) (v : Γ.V) :
    (id 𝔸).graphHom.mapV v = v := (rfl)

/-- The dart map of `StrictHom.id 𝔸` is the identity. -/
@[simp, grind =] theorem id_graphHom_mapE (𝔸 : GraphOfGroups.{u₁, v₁, w₁, x₁} Γ) (e : Γ.E) :
    (id 𝔸).graphHom.mapE e = e := (rfl)

/-- The vertex-group homomorphism of `StrictHom.id 𝔸` at `v` is the identity. -/
@[simp, grind =] theorem id_mapVertex (𝔸 : GraphOfGroups.{u₁, v₁, w₁, x₁} Γ) (v : Γ.V)
    (g : 𝔸.vertexGroup v) : (id 𝔸).mapVertex v g = g := (rfl)

private theorem id_mapEdge_heq (𝔸 : GraphOfGroups.{u₁, v₁, w₁, x₁} Γ) (y : Γ.GeomEdge)
    (c : 𝔸.edgeGroup y) : (id 𝔸).mapEdge y c ≍ c := toMonoidHom_cast_heq _ c

/-- The edge-group homomorphism of `StrictHom.id 𝔸` at `y` casts `c` along `mapGeomEdge_id`. -/
@[simp, grind =] theorem id_mapEdge_apply (𝔸 : GraphOfGroups.{u₁, v₁, w₁, x₁} Γ) (y : Γ.GeomEdge)
    (c : 𝔸.edgeGroup y) :
    (id 𝔸).mapEdge y c = _root_.cast
      (congrArg 𝔸.edgeGroup (by obtain ⟨e, rfl⟩ := Γ.toGeomEdge_surjective y; simp)) c :=
  eq_of_heq ((id_mapEdge_heq 𝔸 y c).trans (cast_heq _ c).symm)

/-- Evaluating `(StrictHom.id 𝔸).mapEdge` at `Γ.toGeomEdge e` recovers the original edge element. -/
@[grind =] theorem id_mapEdge_toGeomEdge (𝔸 : GraphOfGroups.{u₁, v₁, w₁, x₁} Γ) (e : Γ.E)
    (c : 𝔸.edgeGroup (Γ.toGeomEdge e)) :
    MulEquiv.cast (M := 𝔸.edgeGroup) ((id 𝔸).graphHom.mapGeomEdge_toGeomEdge e)
      ((id 𝔸).mapEdge (Γ.toGeomEdge e) c) = c :=
  eq_of_heq ((mulEquiv_cast_heq _ _).trans (id_mapEdge_heq 𝔸 _ c))

/-- Composition of morphisms of graphs of groups. -/
@[expose] def comp (G : 𝔹.StrictHom ℂ) (F : 𝔸.StrictHom 𝔹) : 𝔸.StrictHom ℂ where
  graphHom := ⟨G.graphHom.mapV ∘ F.graphHom.mapV, G.graphHom.mapE ∘ F.graphHom.mapE,
    fun e ↦ by simp [G.graphHom.map_src, F.graphHom.map_src],
    fun e ↦ by simp [G.graphHom.map_rev, F.graphHom.map_rev]⟩
  mapVertex v := (G.mapVertex (F.graphHom.mapV v)).comp (F.mapVertex v)
  mapEdge y := ((MulEquiv.cast (M := ℂ.edgeGroup)
    (by obtain ⟨e, rfl⟩ := Γ.toGeomEdge_surjective y; simp)).toMonoidHom.comp
    (G.mapEdge (F.graphHom.mapGeomEdge y))).comp (F.mapEdge y)
  comm_ω e c := by
    let cF := MulEquiv.cast (M := 𝔹.edgeGroup) (F.graphHom.mapGeomEdge_toGeomEdge e)
      (F.mapEdge (Γ.toGeomEdge e) c)
    have hF := F.comm_ω e c
    have hG := G.comm_ω (F.graphHom.mapE e) cF
    apply eq_of_heq
    simp only [Function.comp_apply, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass, MulEquiv.cast_apply, cast_cast] at hF hG ⊢
    have hed : _root_.cast (congrArg ℂ.edgeGroup
          (by rw [← G.graphHom.mapGeomEdge_toGeomEdge, ← F.graphHom.mapGeomEdge_toGeomEdge]))
        (G.mapEdge (F.graphHom.mapGeomEdge (Γ.toGeomEdge e)) (F.mapEdge (Γ.toGeomEdge e) c)) =
        _root_.cast (congrArg ℂ.edgeGroup (G.graphHom.mapGeomEdge_toGeomEdge (F.graphHom.mapE e)))
          (G.mapEdge (Δ.toGeomEdge (F.graphHom.mapE e)) cF) :=
      eq_of_heq <| (cast_heq _ _).trans <|
        (dcongr_heq (fun y ↦ G.mapEdge y) (F.graphHom.mapGeomEdge_toGeomEdge e)
          (mulEquiv_cast_heq _ _).symm).trans (cast_heq _ _).symm
    rw [hed]
    exact ((cast_heq _ _).trans ((cast_heq _ _).symm.trans (heq_of_eq hG))).trans <|
      dcongr_heq (fun v ↦ G.mapVertex v) (F.graphHom.map_tgt Γ e)
        ((cast_heq _ _).symm.trans (heq_of_eq hF))

/-- The underlying Serre-graph morphism of `StrictHom.comp G F` is `SerreGraph.Hom.comp`. -/
theorem comp_graphHom (G : 𝔹.StrictHom ℂ) (F : 𝔸.StrictHom 𝔹) :
    (comp G F).graphHom = SerreGraph.Hom.comp G.graphHom F.graphHom :=
  SerreGraph.Hom.ext _ (SerreGraph.Hom.comp_mapV _ G.graphHom F.graphHom).symm
    (SerreGraph.Hom.comp_mapE _ G.graphHom F.graphHom).symm

/-- The vertex map of `StrictHom.comp G F` composes the vertex maps of `G` and `F`. -/
@[simp, grind =] theorem comp_graphHom_mapV (G : 𝔹.StrictHom ℂ) (F : 𝔸.StrictHom 𝔹) (v : Γ.V) :
    (comp G F).graphHom.mapV v = G.graphHom.mapV (F.graphHom.mapV v) := (rfl)

/-- The dart map of `StrictHom.comp G F` composes the dart maps of `G` and `F`. -/
@[simp, grind =] theorem comp_graphHom_mapE (G : 𝔹.StrictHom ℂ) (F : 𝔸.StrictHom 𝔹) (e : Γ.E) :
    (comp G F).graphHom.mapE e = G.graphHom.mapE (F.graphHom.mapE e) := (rfl)

/-- The vertex-group map of `StrictHom.comp G F` composes `G.mapVertex` and `F.mapVertex`. -/
@[simp, grind =] theorem comp_mapVertex_apply (G : 𝔹.StrictHom ℂ) (F : 𝔸.StrictHom 𝔹) (v : Γ.V)
    (g : 𝔸.vertexGroup v) :
    (comp G F).mapVertex v g = G.mapVertex (F.graphHom.mapV v) (F.mapVertex v g) := (rfl)

private theorem comp_mapEdge_heq (G : 𝔹.StrictHom ℂ) (F : 𝔸.StrictHom 𝔹) (y : Γ.GeomEdge)
    (c : 𝔸.edgeGroup y) :
    (comp G F).mapEdge y c ≍ G.mapEdge (F.graphHom.mapGeomEdge y) (F.mapEdge y c) :=
  toMonoidHom_cast_heq (by obtain ⟨e, rfl⟩ := Γ.toGeomEdge_surjective y; simp) _

/-- The edge-group map of `StrictHom.comp G F` composes `G.mapEdge` and `F.mapEdge` up to cast. -/
@[simp, grind =] theorem comp_mapEdge_apply (G : 𝔹.StrictHom ℂ) (F : 𝔸.StrictHom 𝔹) (y : Γ.GeomEdge)
    (c : 𝔸.edgeGroup y) :
    (comp G F).mapEdge y c = _root_.cast
      (congrArg ℂ.edgeGroup (by obtain ⟨e, rfl⟩ := Γ.toGeomEdge_surjective y; simp))
      (G.mapEdge (F.graphHom.mapGeomEdge y) (F.mapEdge y c)) :=
  eq_of_heq ((comp_mapEdge_heq G F y c).trans (cast_heq _ _).symm)

/-- Evaluating `(StrictHom.comp G F).mapEdge` at `Γ.toGeomEdge e` composes the cast edge maps. -/
@[grind =] theorem comp_mapEdge_toGeomEdge_apply (G : 𝔹.StrictHom ℂ) (F : 𝔸.StrictHom 𝔹) (e : Γ.E)
    (c : 𝔸.edgeGroup (Γ.toGeomEdge e)) :
    MulEquiv.cast (M := ℂ.edgeGroup) ((comp G F).graphHom.mapGeomEdge_toGeomEdge e)
      ((comp G F).mapEdge (Γ.toGeomEdge e) c) =
    MulEquiv.cast (M := ℂ.edgeGroup) (G.graphHom.mapGeomEdge_toGeomEdge (F.graphHom.mapE e))
      (G.mapEdge (Δ.toGeomEdge (F.graphHom.mapE e))
        (MulEquiv.cast (M := 𝔹.edgeGroup) (F.graphHom.mapGeomEdge_toGeomEdge e)
          (F.mapEdge (Γ.toGeomEdge e) c))) :=
  eq_of_heq <| (mulEquiv_cast_heq _ _).trans <| (comp_mapEdge_heq G F _ c).trans <|
    (dcongr_heq (fun y ↦ G.mapEdge y) (F.graphHom.mapGeomEdge_toGeomEdge e)
      (mulEquiv_cast_heq _ _).symm).trans (mulEquiv_cast_heq _ _).symm

/-- Left identity law for composition of graph-of-groups morphisms. -/
@[simp, grind =] theorem id_comp (F : 𝔸.StrictHom 𝔹) : comp (id 𝔹) F = F :=
  ext_of_eq rfl (fun _ _ ↦ eq_of_heq (mulEquiv_cast_heq rfl _)) fun y c ↦
    eq_of_heq <| (mulEquiv_cast_heq rfl _).trans <|
      (comp_mapEdge_heq (id 𝔹) F y c).trans (id_mapEdge_heq 𝔹 _ _)

/-- Right identity law for composition of graph-of-groups morphisms. -/
@[simp, grind =] theorem comp_id (F : 𝔸.StrictHom 𝔹) : comp F (id 𝔸) = F :=
  ext_of_eq rfl (fun _ _ ↦ eq_of_heq (mulEquiv_cast_heq rfl _)) fun y c ↦ eq_of_heq <|
    (mulEquiv_cast_heq rfl _).trans <| (comp_mapEdge_heq F (id 𝔸) y c).trans <|
      dcongr_heq (fun z ↦ F.mapEdge z)
        (by obtain ⟨e, rfl⟩ := Γ.toGeomEdge_surjective y; simp) (id_mapEdge_heq 𝔸 y c)

/-- Associativity law for composition of graph-of-groups morphisms. -/
@[simp, grind =] theorem comp_assoc (H : ℂ.StrictHom 𝔻) (G : 𝔹.StrictHom ℂ) (F : 𝔸.StrictHom 𝔹) :
    comp H (comp G F) = comp (comp H G) F :=
  ext_of_eq rfl (fun _ _ ↦ eq_of_heq (mulEquiv_cast_heq rfl _)) fun y c ↦ eq_of_heq <|
    (mulEquiv_cast_heq rfl _).trans <| (comp_mapEdge_heq H (comp G F) y c).trans <|
      (dcongr_heq (fun z ↦ H.mapEdge z)
        (by obtain ⟨e, rfl⟩ := Γ.toGeomEdge_surjective y; simp) (comp_mapEdge_heq G F y c)).trans
        ((comp_mapEdge_heq (comp H G) F y c).trans (comp_mapEdge_heq H G _ _)).symm

/-! ### Induced maps on letters, paths, and fundamental groups -/

/-- The map on path letters induced by a morphism of graphs of groups. -/
def mapLetter (F : 𝔸.StrictHom 𝔹) :
    ∀ {x y : 𝔸.LetterVertex}, 𝔸.Letter x y →
      𝔹.Letter ⟨F.graphHom.mapV x.as⟩ ⟨F.graphHom.mapV y.as⟩
  | _, _, .vertex g => .vertex (F.mapVertex _ g)
  | _, _, .dart e => .dart (F.graphHom.toPrefunctor.map e)

/-- `F.mapLetter` sends a vertex letter `g` to `F.mapVertex a g`. -/
@[simp, grind =] theorem mapLetter_vertex (F : 𝔸.StrictHom 𝔹) {a : Γ.V} (g : 𝔸.vertexGroup a) :
    F.mapLetter (Letter.vertex g) = Letter.vertex (F.mapVertex a g) := (rfl)

/-- `F.mapLetter` sends a dart letter `e` to the mapped quiver dart `F.graphHom.map e`. -/
@[simp, grind =] theorem mapLetter_dart (F : 𝔸.StrictHom 𝔹) {a b : Γ.V} (e : a ⟶ b) :
    F.mapLetter (Letter.dart (𝔸 := 𝔸) e) = Letter.dart (F.graphHom.toPrefunctor.map e) := (rfl)

/-- `F.mapLetter` commutes with letter reversal. -/
@[simp, grind =] theorem mapLetter_reverse (F : 𝔸.StrictHom 𝔹) {x y : 𝔸.LetterVertex}
    (l : 𝔸.Letter x y) :
    F.mapLetter (Quiver.reverse (V := 𝔸.LetterVertex) l) =
      Quiver.reverse (V := 𝔹.LetterVertex) (F.mapLetter l) := by
  cases l with
  | vertex g => simp
  | dart e =>
    exact (congrArg F.mapLetter (Letter.reverse_dart 𝔸 e)).trans <|
      (mapLetter_dart F (Quiver.reverse e)).trans <|
      (congrArg Letter.dart (Prefunctor.map_reverse F.graphHom.toPrefunctor e)).trans <|
      ((congrArg (Quiver.reverse (V := 𝔹.LetterVertex)) (mapLetter_dart F e)).trans
        (Letter.reverse_dart 𝔹 _)).symm

/-- The map on `𝔸`-paths induced letterwise by a morphism of graphs of groups. -/
def mapPath (F : 𝔸.StrictHom 𝔹) {x y : 𝔸.LetterVertex} :
    𝔸.Path x y → 𝔹.Path ⟨F.graphHom.mapV x.as⟩ ⟨F.graphHom.mapV y.as⟩
  | .nil => .nil
  | .cons p l => (mapPath F p).cons (F.mapLetter l)

/-- `F.mapPath` preserves the empty path. -/
@[simp, grind =] theorem mapPath_nil (F : 𝔸.StrictHom 𝔹) (x : 𝔸.LetterVertex) :
    F.mapPath (Quiver.Path.nil : 𝔸.Path x x) = Quiver.Path.nil := (rfl)

/-- `F.mapPath` maps `p.cons l` by appending `F.mapLetter l`. -/
@[simp, grind =] theorem mapPath_cons (F : 𝔸.StrictHom 𝔹) {x y z : 𝔸.LetterVertex}
    (p : 𝔸.Path x y) (l : 𝔸.Letter y z) :
    F.mapPath (p.cons l) = (F.mapPath p).cons (F.mapLetter l) := (rfl)

/-- `F.mapPath` sends a single-letter path to the single-letter path of `F.mapLetter l`. -/
@[simp, grind =] theorem mapPath_toPath (F : 𝔸.StrictHom 𝔹) {x y : 𝔸.LetterVertex}
    (l : 𝔸.Letter x y) :
    F.mapPath (Quiver.Hom.toPath (V := 𝔸.LetterVertex) l) =
      Quiver.Hom.toPath (V := 𝔹.LetterVertex) (F.mapLetter l) := (rfl)

/-- `F.mapPath` preserves path concatenation. -/
@[simp, grind =] theorem mapPath_comp (F : 𝔸.StrictHom 𝔹) {x y z : 𝔸.LetterVertex}
    (p : 𝔸.Path x y) (q : 𝔸.Path y z) :
    F.mapPath (p.comp q) = (F.mapPath p).comp (F.mapPath q) := by
  induction q with | nil => rfl | cons q l ih => simp [Quiver.Path.comp_cons, ih]

/-- `F.mapPath` maps `Path.ofVertex g` to `Path.ofVertex (F.mapVertex a g)`. -/
@[simp, grind =] theorem mapPath_ofVertex (F : 𝔸.StrictHom 𝔹) {a : Γ.V} (g : 𝔸.vertexGroup a) :
    F.mapPath (Path.ofVertex g) = Path.ofVertex (F.mapVertex a g) := by
  rw [← Quiver.Path.nil_comp (Path.ofVertex g), Path.comp_ofVertex, mapPath_cons, mapPath_nil,
    mapLetter_vertex, ← Path.comp_ofVertex, Quiver.Path.nil_comp]

/-- `F.mapPath` maps `Path.ofDart e` to `Path.ofDart` of the image dart. -/
@[simp, grind =] theorem mapPath_ofDart (F : 𝔸.StrictHom 𝔹) {a b : Γ.V} (e : a ⟶ b) :
    F.mapPath (Path.ofDart (𝔸 := 𝔸) e) = Path.ofDart (F.graphHom.toPrefunctor.map e) :=
  (congrArg F.mapPath ((Quiver.Path.nil_comp _).symm.trans (Path.comp_ofDart .nil e))).trans <|
    (mapPath_cons F .nil (Letter.dart e)).trans
      ((Quiver.Path.nil_comp _).symm.trans (Path.comp_ofDart .nil _)).symm

/-- `F.mapPath` commutes with path reversal. -/
@[simp, grind =] theorem mapPath_reverse (F : 𝔸.StrictHom 𝔹) {x y : 𝔸.LetterVertex}
    (p : 𝔸.Path x y) :
    F.mapPath p.reverse = (F.mapPath p).reverse := by
  induction p with
  | nil => rfl
  | cons p l ih => simp only [mapPath_cons, Quiver.Path.reverse, mapPath_comp, ih, mapPath_toPath,
      mapLetter_reverse]

private theorem homotopic_dart_ω_aux {z : 𝔹.LetterVertex}
    (e' : Δ.E) (u v : Δ.V) (hu : Δ.src e' = u) (hv : Δ.tgt e' = v)
    (c' : 𝔹.edgeGroup (Δ.toGeomEdge e')) (q : 𝔹.Path z ⟨u⟩) :
    Path.Homotopic
      ((q.cons (Letter.dart (⟨e', hu, hv⟩ : u ⟶ v))).cons
        (Letter.vertex (MulEquiv.cast (M := 𝔹.vertexGroup) hv (𝔹.ω e' c'))))
      ((q.cons (Letter.vertex (MulEquiv.cast (M := 𝔹.vertexGroup) hu (𝔹.α e' c')))).cons
        (Letter.dart (⟨e', hu, hv⟩ : u ⟶ v))) := by
  cases hu; cases hv
  have hd : (⟨e', rfl, rfl⟩ : Δ.src e' ⟶ Δ.tgt e') = Δ.dart e' :=
    Subtype.ext (Δ.dart_val e').symm
  simpa [hd] using Path.Homotopic.dart_ω e' c' q

/-- Morphisms of graphs of groups preserve homotopy of paths. -/
theorem homotopic_mapPath (F : 𝔸.StrictHom 𝔹) {x y : 𝔸.LetterVertex} {p q : 𝔸.Path x y}
    (h : p.Homotopic q) : (F.mapPath p).Homotopic (F.mapPath q) := by
  induction h with
  | refl _ => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | cons _ l ih => exact ih.cons (F.mapLetter l)
  | mul p g h => simp only [mapPath_cons, mapLetter_vertex, map_mul]; exact .mul (F.mapPath p) _ _
  | one p => simp only [mapPath_cons, mapLetter_vertex, map_one]; exact .one (F.mapPath p)
  | dart_reverse p e =>
    simp only [mapPath_cons, mapLetter_dart]
    exact (Prefunctor.map_reverse F.graphHom.toPrefunctor e).symm ▸ .dart_reverse (F.mapPath p) _
  | dart_ω e c p =>
    simp only [mapPath_cons, mapLetter_dart, mapLetter_vertex]
    have hdart : F.graphHom.toPrefunctor.map (Γ.dart e) =
        (⟨F.graphHom.mapE e, F.graphHom.map_src e, F.graphHom.map_tgt Γ e⟩ :
          F.graphHom.mapV (Γ.src e) ⟶ F.graphHom.mapV (Γ.tgt e)) := Subtype.ext (by simp)
    rw [hdart, ← F.comm_ω e c, ← F.comm_α e c]
    exact homotopic_dart_ω_aux (F.graphHom.mapE e) _ _ (F.graphHom.map_src e)
      (F.graphHom.map_tgt Γ e)
      (MulEquiv.cast (M := 𝔹.edgeGroup) (F.graphHom.mapGeomEdge_toGeomEdge e)
        (F.mapEdge (Γ.toGeomEdge e) c)) (F.mapPath p)

/-- The group homomorphism on path-based fundamental groups `π₁ 𝔸 a →* π₁ 𝔹 (F.graphHom.mapV a)`
induced by a morphism `F : 𝔸.StrictHom 𝔹`. -/
def mapπ₁ (F : 𝔸.StrictHom 𝔹) (a : Γ.V) : π₁ 𝔸 a →* π₁ 𝔹 (F.graphHom.mapV a) where
  toFun := π₁.lift (fun p ↦ π₁.mk (F.mapPath p))
    (fun _ _ h ↦ π₁.mk_eq_mk_iff.mpr (F.homotopic_mapPath h))
  map_one' := by rw [← π₁.mk_nil, π₁.lift_mk, mapPath_nil, π₁.mk_nil]
  map_mul' x y := by
    induction x using π₁.induction_on; induction y using π₁.induction_on
    simp only [← π₁.mk_comp, π₁.lift_mk, mapPath_comp]

/-- `F.mapπ₁ a` sends a loop class `π₁.mk p` to `π₁.mk (F.mapPath p)`. -/
@[simp, grind =] theorem mapπ₁_mk (F : 𝔸.StrictHom 𝔹) (a : Γ.V) (p : 𝔸.Path ⟨a⟩ ⟨a⟩) :
    F.mapπ₁ a (π₁.mk p) = π₁.mk (F.mapPath p) := π₁.lift_mk _ _ p

/-- `F.mapπ₁ a` intertwines `π₁.vertexHom p` with `F.mapVertex b`. -/
@[simp, grind =] theorem mapπ₁_vertexHom (F : 𝔸.StrictHom 𝔹) {a b : Γ.V} (p : 𝔸.Path ⟨a⟩ ⟨b⟩)
    (g : 𝔸.vertexGroup b) :
    F.mapπ₁ a (π₁.vertexHom p g) = π₁.vertexHom (F.mapPath p) (F.mapVertex b g) := by
  rw [π₁.vertexHom_apply, π₁.vertexHom_apply, mapπ₁_mk, mapPath_comp, mapPath_comp,
    mapPath_ofVertex, mapPath_reverse]

private theorem mapPath_id_eq {u v : 𝔸.LetterVertex} (q : 𝔸.Path u v) :
    (StrictHom.id 𝔸).mapPath q = q := by
  induction q with | nil => rfl | cons q l ih => rw [mapPath_cons, ih]; cases l <;> rfl

/-- The identity morphism induces the identity homomorphism on `π₁(𝔸, a)`. -/
@[simp, grind =] theorem mapπ₁_id (𝔸 : GraphOfGroups.{u₁, v₁, w₁, x₁} Γ) (a : Γ.V) :
    (StrictHom.id 𝔸).mapπ₁ a = MonoidHom.id (π₁ 𝔸 a) :=
  MonoidHom.ext fun x ↦ π₁.induction_on x fun p ↦
    (mapπ₁_mk (StrictHom.id 𝔸) a p).trans (congrArg π₁.mk (mapPath_id_eq p))

private theorem mapPath_comp_eq (G : 𝔹.StrictHom ℂ) (F : 𝔸.StrictHom 𝔹) {u v : 𝔸.LetterVertex}
    (q : 𝔸.Path u v) : (StrictHom.comp G F).mapPath q = G.mapPath (F.mapPath q) := by
  induction q with
  | nil => rfl | cons q l ih => rw [mapPath_cons, mapPath_cons, mapPath_cons, ih]; cases l <;> rfl

/-- Induced homomorphisms `mapπ₁` are functorial under composition. -/
@[simp, grind =] theorem mapπ₁_comp (G : 𝔹.StrictHom ℂ) (F : 𝔸.StrictHom 𝔹) (a : Γ.V) :
    (StrictHom.comp G F).mapπ₁ a = (G.mapπ₁ (F.graphHom.mapV a)).comp (F.mapπ₁ a) :=
  MonoidHom.ext fun x ↦ π₁.induction_on x fun p ↦
    (mapπ₁_mk (StrictHom.comp G F) a p).trans <| (congrArg π₁.mk (mapPath_comp_eq G F p)).trans <|
      ((congrArg (G.mapπ₁ _) (mapπ₁_mk F a p)).trans (mapπ₁_mk G _ _)).symm

/-- The group homomorphism `π₁Tree 𝔸 T →* π₁Tree 𝔹 T'` induced by `F : 𝔸.StrictHom 𝔹` carrying
a dart set `T` into `T'`. -/
def mapπ₁Tree (F : 𝔸.StrictHom 𝔹) {T : Set Γ.E} {T' : Set Δ.E}
    (hT : ∀ e ∈ T, F.graphHom.mapE e ∈ T') : π₁Tree 𝔸 T →* π₁Tree 𝔹 T' :=
  π₁Tree.lift (fun v ↦ (π₁Tree.of T' (F.graphHom.mapV v)).comp (F.mapVertex v))
    (fun e ↦ π₁Tree.edge T' (F.graphHom.mapE e)) (fun e he ↦ π₁Tree.edge_eq_one (hT e he))
    (fun e ↦ by rw [F.graphHom.map_rev, π₁Tree.edge_rev]) (fun e c ↦ by
      have hcast : ∀ {v₁ v₂ : Δ.V} (hv : v₁ = v₂) (b : 𝔹.vertexGroup v₁),
          π₁Tree.of T' v₂ (MulEquiv.cast (M := 𝔹.vertexGroup) hv b) = π₁Tree.of T' v₁ b := by
        rintro v₁ _ rfl _; rfl
      dsimp only [MonoidHom.comp_apply]; rw [← F.comm_ω e c, ← F.comm_α e c, hcast, hcast]
      exact π₁Tree.edge_mul_of_ω_mul_edge_inv _ _)

/-- Definitional unfolding of `F.mapπ₁Tree hT` via `π₁Tree.lift`. -/
theorem mapπ₁Tree_def (F : 𝔸.StrictHom 𝔹) {T : Set Γ.E} {T' : Set Δ.E}
    (hT : ∀ e ∈ T, F.graphHom.mapE e ∈ T') :
    F.mapπ₁Tree hT = π₁Tree.lift (fun v ↦ (π₁Tree.of T' (F.graphHom.mapV v)).comp (F.mapVertex v))
      (fun e ↦ π₁Tree.edge T' (F.graphHom.mapE e)) (fun e he ↦ π₁Tree.edge_eq_one (hT e he))
      (fun e ↦ by rw [F.graphHom.map_rev, π₁Tree.edge_rev]) (fun e c ↦ by
        have hcast : ∀ {v₁ v₂ : Δ.V} (hv : v₁ = v₂) (b : 𝔹.vertexGroup v₁),
            π₁Tree.of T' v₂ (MulEquiv.cast (M := 𝔹.vertexGroup) hv b) = π₁Tree.of T' v₁ b := by
          rintro v₁ _ rfl _; rfl
        dsimp only [MonoidHom.comp_apply]; rw [← F.comm_ω e c, ← F.comm_α e c, hcast, hcast]
        exact π₁Tree.edge_mul_of_ω_mul_edge_inv _ _) := (rfl)

/-- `F.mapπ₁Tree hT` maps vertex generator `of T v g` to `of T' (mapV v) (mapVertex v g)`. -/
@[simp, grind =] theorem mapπ₁Tree_of (F : 𝔸.StrictHom 𝔹) {T : Set Γ.E} {T' : Set Δ.E}
    (hT : ∀ e ∈ T, F.graphHom.mapE e ∈ T') (v : Γ.V) (g : 𝔸.vertexGroup v) :
    F.mapπ₁Tree hT (π₁Tree.of T v g) = π₁Tree.of T' (F.graphHom.mapV v) (F.mapVertex v g) := by
  simp [mapπ₁Tree]

/-- `F.mapπ₁Tree hT` maps dart generator `edge T e` to `edge T' (mapE e)`. -/
@[simp, grind =] theorem mapπ₁Tree_edge (F : 𝔸.StrictHom 𝔹) {T : Set Γ.E} {T' : Set Δ.E}
    (hT : ∀ e ∈ T, F.graphHom.mapE e ∈ T') (e : Γ.E) :
    F.mapπ₁Tree hT (π₁Tree.edge T e) = π₁Tree.edge T' (F.graphHom.mapE e) := by simp [mapπ₁Tree]

/-- The identity morphism induces the identity homomorphism on `π₁Tree 𝔸 T`. -/
@[simp, grind =] theorem mapπ₁Tree_id (𝔸 : GraphOfGroups.{u₁, v₁, w₁, x₁} Γ) (T : Set Γ.E) :
    (StrictHom.id 𝔸).mapπ₁Tree (T := T) (T' := T) (fun _ h ↦ h) = MonoidHom.id (π₁Tree 𝔸 T) :=
  π₁Tree.hom_ext (fun _ ↦ MonoidHom.ext fun _ ↦ mapπ₁Tree_of ..) (fun _ ↦ mapπ₁Tree_edge ..)

/-- Functoriality of `mapπ₁Tree` under composition of morphisms of graphs of groups. -/
theorem mapπ₁Tree_comp (G : 𝔹.StrictHom ℂ) (F : 𝔸.StrictHom 𝔹) {T : Set Γ.E}
    {T' : Set Δ.E} {T'' : Set Θ.E}
    (hT : ∀ e ∈ T, F.graphHom.mapE e ∈ T') (hT' : ∀ e ∈ T', G.graphHom.mapE e ∈ T'') :
    (StrictHom.comp G F).mapπ₁Tree (fun e he ↦ hT' _ (hT e he)) =
      (G.mapπ₁Tree hT').comp (F.mapπ₁Tree hT) :=
  π₁Tree.hom_ext
    (fun v ↦ MonoidHom.ext fun g ↦ (mapπ₁Tree_of (StrictHom.comp G F) _ v g).trans
      ((congrArg (G.mapπ₁Tree hT') (mapπ₁Tree_of F hT v g)).trans (mapπ₁Tree_of G hT' _ _)).symm)
    (fun e ↦ (mapπ₁Tree_edge (StrictHom.comp G F) _ e).trans
      ((congrArg (G.mapπ₁Tree hT') (mapπ₁Tree_edge F hT e)).trans (mapπ₁Tree_edge G hT' _)).symm)

/-- Naturality of `π₁.toπ₁Tree` with respect to morphisms of graphs of groups. -/
theorem mapπ₁Tree_comp_toπ₁Tree (F : 𝔸.StrictHom 𝔹) (a : Γ.V) {T : Set Γ.E} {T' : Set Δ.E}
    (hT : ∀ e ∈ T, F.graphHom.mapE e ∈ T') :
    (F.mapπ₁Tree hT).comp (π₁.toπ₁Tree 𝔸 a T) =
      (π₁.toπ₁Tree 𝔹 (F.graphHom.mapV a) T').comp (F.mapπ₁ a) := by
  ext x; induction x using π₁.induction_on with | h p =>
    have hpath : ∀ {u v : 𝔸.LetterVertex} (q : 𝔸.Path u v),
        F.mapπ₁Tree hT (q.toπ₁Tree T) = (F.mapPath q).toπ₁Tree T' := by
      intro u v q; induction q with
      | nil => simp
      | cons q l ih =>
        rw [Path.toπ₁Tree_cons, map_mul, ih, mapPath_cons, Path.toπ₁Tree_cons]
        cases l with
        | vertex g => simp
        | dart e =>
          exact congrArg ((F.mapPath q).toπ₁Tree T' * ·) <|
            (congrArg (F.mapπ₁Tree hT) (Letter.toπ₁Tree_dart T e)).trans <|
              (mapπ₁Tree_edge F hT e.val).trans
                ((congrArg (Letter.toπ₁Tree T') (mapLetter_dart F e)).trans
                  (Letter.toπ₁Tree_dart T' _)).symm
    simp [hpath]

end StrictHom
end StrictHom

/-! ### Topological collapse and split quotient onto the graph free group -/

section TopologicalRetraction
universe u v w x

/-- Vertex groups of `trivial Γ` have a unique element. -/
instance instUniqueTrivialVertexGroup (Γ : SerreGraph.{u, v}) (a : Γ.V) :
    Unique ((trivial Γ).vertexGroup a) where
  default := 1
  uniq _ := Subsingleton.elim _ _

/-- Edge groups of `trivial Γ` have a unique element. -/
instance instUniqueTrivialEdgeGroup (Γ : SerreGraph.{u, v}) (y : Γ.GeomEdge) :
    Unique ((trivial Γ).edgeGroup y) where
  default := 1
  uniq _ := Subsingleton.elim _ _

/-- The canonical collapse morphism `𝔸 → trivial Γ` killing all vertex and edge groups. -/
@[expose] def StrictHom.toTrivial {Γ : SerreGraph.{u, v}} (𝔸 : GraphOfGroups.{u, v, w, x} Γ) :
    𝔸.StrictHom (trivial Γ) :=
  ⟨⟨_root_.id, _root_.id, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ ↦ 1, fun _ ↦ 1,
    fun _ _ ↦ Subsingleton.elim _ _⟩

/-- The underlying Serre-graph morphism of `StrictHom.toTrivial 𝔸` is `SerreGraph.Hom.id Γ`. -/
theorem StrictHom.toTrivial_graphHom {Γ : SerreGraph.{u, v}} (𝔸 : GraphOfGroups.{u, v, w, x} Γ) :
    (StrictHom.toTrivial 𝔸).graphHom = SerreGraph.Hom.id Γ :=
  SerreGraph.Hom.ext _ (SerreGraph.Hom.id_mapV Γ).symm (SerreGraph.Hom.id_mapE Γ).symm

/-- The vertex map of `StrictHom.toTrivial 𝔸` is the identity. -/
@[simp, grind =] theorem StrictHom.toTrivial_graphHom_mapV {Γ : SerreGraph.{u, v}}
    (𝔸 : GraphOfGroups.{u, v, w, x} Γ) (a : Γ.V) :
    (StrictHom.toTrivial 𝔸).graphHom.mapV a = a := (rfl)

/-- The dart map of `StrictHom.toTrivial 𝔸` is the identity. -/
@[simp, grind =] theorem StrictHom.toTrivial_graphHom_mapE {Γ : SerreGraph.{u, v}}
    (𝔸 : GraphOfGroups.{u, v, w, x} Γ) (e : Γ.E) :
    (StrictHom.toTrivial 𝔸).graphHom.mapE e = e := (rfl)

/-- Every vertex-group map of `StrictHom.toTrivial 𝔸` is trivial. -/
@[simp, grind =] theorem StrictHom.toTrivial_mapVertex {Γ : SerreGraph.{u, v}}
    (𝔸 : GraphOfGroups.{u, v, w, x} Γ) (a : Γ.V) : (StrictHom.toTrivial 𝔸).mapVertex a = 1 := (rfl)

namespace π₁Tree
variable {Γ : SerreGraph.{u, v}}

/-- Monotonicity quotient homomorphism `π₁Tree 𝔸 T₁ →* π₁Tree 𝔸 T₂` for `T₁ ⊆ T₂`. -/
def mapSubset (𝔸 : GraphOfGroups.{u, v, w, x} Γ) {T₁ T₂ : Set Γ.E} (h : T₁ ⊆ T₂) :
    π₁Tree 𝔸 T₁ →* π₁Tree 𝔸 T₂ :=
  lift (fun v ↦ of T₂ v) (fun e ↦ edge T₂ e)
    (fun _ he ↦ edge_eq_one (h he)) edge_rev edge_mul_of_ω_mul_edge_inv

/-- Definitional unfolding of `π₁Tree.mapSubset 𝔸 h` via `π₁Tree.lift`. -/
theorem mapSubset_def (𝔸 : GraphOfGroups.{u, v, w, x} Γ) {T₁ T₂ : Set Γ.E} (h : T₁ ⊆ T₂) :
    mapSubset 𝔸 h = lift (fun v ↦ of T₂ v) (fun e ↦ edge T₂ e)
      (fun _ he ↦ edge_eq_one (h he)) edge_rev edge_mul_of_ω_mul_edge_inv := (rfl)

/-- `mapSubset 𝔸 h` sends vertex generator `of T₁ v g` to `of T₂ v g`. -/
@[simp, grind =] theorem mapSubset_of (𝔸 : GraphOfGroups.{u, v, w, x} Γ) {T₁ T₂ : Set Γ.E}
    (h : T₁ ⊆ T₂) (v : Γ.V) (g : 𝔸.vertexGroup v) :
    mapSubset 𝔸 h (of T₁ v g) = of T₂ v g := lift_of ..

/-- `mapSubset 𝔸 h` sends dart generator `edge T₁ e` to `edge T₂ e`. -/
@[simp, grind =] theorem mapSubset_edge (𝔸 : GraphOfGroups.{u, v, w, x} Γ) {T₁ T₂ : Set Γ.E}
    (h : T₁ ⊆ T₂) (e : Γ.E) : mapSubset 𝔸 h (edge T₁ e) = edge T₂ e := lift_edge ..

/-- `mapSubset` along `T ⊆ T` is the identity homomorphism on `π₁Tree 𝔸 T`. -/
@[simp, grind =] theorem mapSubset_refl (𝔸 : GraphOfGroups.{u, v, w, x} Γ) (T : Set Γ.E) :
    mapSubset 𝔸 (Set.Subset.rfl : T ⊆ T) = MonoidHom.id (π₁Tree 𝔸 T) :=
  hom_ext (fun _ ↦ MonoidHom.ext fun _ ↦ mapSubset_of ..) (fun _ ↦ mapSubset_edge ..)

/-- `mapSubset` is functorial under inclusion of dart subsets. -/
@[simp, grind =] theorem mapSubset_comp (𝔸 : GraphOfGroups.{u, v, w, x} Γ) {T₁ T₂ T₃ : Set Γ.E}
    (h₁₂ : T₁ ⊆ T₂) (h₂₃ : T₂ ⊆ T₃) :
    (mapSubset 𝔸 h₂₃).comp (mapSubset 𝔸 h₁₂) = mapSubset 𝔸 (h₁₂.trans h₂₃) :=
  hom_ext (fun _ ↦ MonoidHom.ext fun _ ↦ by simp) (fun _ ↦ by simp)

/-- Enlarging the set of killed darts induces a surjective quotient homomorphism on `π₁Tree`. -/
theorem mapSubset_surjective (𝔸 : GraphOfGroups.{u, v, w, x} Γ) {T₁ T₂ : Set Γ.E} (h : T₁ ⊆ T₂) :
    Function.Surjective (mapSubset 𝔸 h) := by
  let s : π₁Tree 𝔸 T₂ →* (mapSubset 𝔸 h).range :=
    lift (fun v ↦ (mapSubset 𝔸 h).rangeRestrict.comp (of T₁ v))
      (fun e ↦ (mapSubset 𝔸 h).rangeRestrict (edge T₁ e))
      (fun e he ↦ Subtype.ext <| by simp [edge_eq_one he]) (fun e ↦ by rw [edge_rev, map_inv])
      (fun e c ↦ by simp only [MonoidHom.comp_apply, ← map_inv, ← map_mul,
        edge_mul_of_ω_mul_edge_inv])
  have hs : (mapSubset 𝔸 h).range.subtype.comp s = MonoidHom.id _ :=
    hom_ext (fun _ ↦ MonoidHom.ext fun _ ↦ by simp [s]) (fun _ ↦ by simp [s])
  intro y; obtain ⟨x, hx⟩ := (s y).property; exact ⟨x, hx.trans (DFunLike.congr_fun hs y)⟩

/-- The quotient homomorphism `π₁Tree 𝔸 T →* π₁Tree 𝔸 Set.univ` killing all remaining darts of `Γ`
and collapsing `π₁Tree 𝔸 T` onto the colimit of the diagram of vertex and edge groups. -/
def toUniv (𝔸 : GraphOfGroups.{u, v, w, x} Γ) (T : Set Γ.E) :
    π₁Tree 𝔸 T →* π₁Tree 𝔸 Set.univ := mapSubset 𝔸 (Set.subset_univ T)

/-- Definitional unfolding of `π₁Tree.toUniv 𝔸 T` as `mapSubset 𝔸 (Set.subset_univ T)`. -/
theorem toUniv_def (𝔸 : GraphOfGroups.{u, v, w, x} Γ) (T : Set Γ.E) :
    toUniv 𝔸 T = mapSubset 𝔸 (Set.subset_univ T) := (rfl)

/-- `toUniv 𝔸 T` sends vertex generator `of T v g` to `of Set.univ v g`. -/
@[simp, grind =] theorem toUniv_of (𝔸 : GraphOfGroups.{u, v, w, x} Γ) (T : Set Γ.E) (v : Γ.V)
    (g : 𝔸.vertexGroup v) : toUniv 𝔸 T (of T v g) = of Set.univ v g :=
  mapSubset_of 𝔸 (Set.subset_univ T) v g

/-- `toUniv 𝔸 T` kills every dart generator `edge T e`. -/
@[simp, grind =] theorem toUniv_edge (𝔸 : GraphOfGroups.{u, v, w, x} Γ) (T : Set Γ.E) (e : Γ.E) :
    toUniv 𝔸 T (edge T e) = 1 :=
  (mapSubset_edge 𝔸 (Set.subset_univ T) e).trans (edge_eq_one (Set.mem_univ e))

/-- `π₁Tree.toUniv 𝔸 T` is surjective for every dart set `T`. -/
theorem toUniv_surjective (𝔸 : GraphOfGroups.{u, v, w, x} Γ) (T : Set Γ.E) :
    Function.Surjective (toUniv 𝔸 T) := mapSubset_surjective 𝔸 (Set.subset_univ T)

/-- Every dart is trivial in `π₁Tree 𝔸 Set.univ`. -/
@[grind =] theorem edge_univ {𝔸 : GraphOfGroups.{u, v, w, x} Γ} (e : Γ.E) :
    (edge Set.univ e : π₁Tree 𝔸 Set.univ) = 1 := edge_eq_one (Set.mem_univ e)

/-- In `π₁Tree 𝔸 Set.univ`, terminal and initial boundary images of any edge element coincide. -/
@[simp, grind =] theorem of_univ_ω_eq_α {𝔸 : GraphOfGroups.{u, v, w, x} Γ} (e : Γ.E)
    (c : 𝔸.edgeGroup (Γ.toGeomEdge e)) :
    of Set.univ (Γ.tgt e) (𝔸.ω e c) = of Set.univ (Γ.src e) (𝔸.α e c) := by
  simpa using edge_mul_of_ω_mul_edge_inv (𝔸 := 𝔸) (T := Set.univ) e c

private noncomputable def dartToFreeGroup (O T : Set Γ.E) (e : Γ.E) : FreeGroup ↥(O \ T) := by
  classical
  exact if h₁ : e ∈ O \ T then FreeGroup.of ⟨e, h₁⟩
    else if h₂ : Γ.rev e ∈ O \ T then (FreeGroup.of ⟨Γ.rev e, h₂⟩)⁻¹ else 1

private theorem dartToFreeGroup_of_mem {O T : Set Γ.E} {e : Γ.E} (he : e ∈ O \ T) :
    dartToFreeGroup O T e = FreeGroup.of ⟨e, he⟩ := by classical simp [dartToFreeGroup, he]

private theorem dartToFreeGroup_of_rev_mem {O T : Set Γ.E} {e : Γ.E} (he : e ∉ O \ T)
    (hr : Γ.rev e ∈ O \ T) : dartToFreeGroup O T e = (FreeGroup.of ⟨Γ.rev e, hr⟩)⁻¹ := by
  classical simp [dartToFreeGroup, he, hr]

private theorem dartToFreeGroup_of_notMem {O T : Set Γ.E} {e : Γ.E}
    (he : e ∉ O \ T) (hr : Γ.rev e ∉ O \ T) :
    dartToFreeGroup O T e = 1 := by classical simp [dartToFreeGroup, he, hr]

private theorem dartToFreeGroup_rev {O T : Set Γ.E} (hO : Γ.IsOrientation O) (e : Γ.E) :
    dartToFreeGroup O T (Γ.rev e) = (dartToFreeGroup O T e)⁻¹ := by
  by_cases he : e ∈ O \ T
  · have hr : Γ.rev e ∉ O \ T := fun h ↦ hO.rev_notMem_of_mem Γ e he.1 h.1
    rw [dartToFreeGroup_of_rev_mem hr (by rwa [Γ.rev_rev]), dartToFreeGroup_of_mem he]
    exact congrArg Inv.inv (congrArg FreeGroup.of (Subtype.ext (Γ.rev_rev e)))
  by_cases hr : Γ.rev e ∈ O \ T
  · rw [dartToFreeGroup_of_mem hr, dartToFreeGroup_of_rev_mem he hr, inv_inv]
  · rw [dartToFreeGroup_of_notMem hr (by rwa [Γ.rev_rev]), dartToFreeGroup_of_notMem he hr, inv_one]

private theorem dartToFreeGroup_of_mem_tree {O T : Set Γ.E} (hT : ∀ e ∈ T, Γ.rev e ∈ T) {e : Γ.E}
    (he : e ∈ T) : dartToFreeGroup O T e = 1 :=
  dartToFreeGroup_of_notMem (fun h ↦ h.2 he) (fun h ↦ h.2 (hT e he))

private theorem mem_diff_or_rev_mem_diff_or_mem {O T : Set Γ.E}
    (hO : Γ.IsOrientation O) (hT : ∀ e ∈ T, Γ.rev e ∈ T) (e : Γ.E) :
    e ∈ O \ T ∨ Γ.rev e ∈ O \ T ∨ e ∈ T := by
  by_cases he : e ∈ O \ T; · exact .inl he
  by_cases hr : Γ.rev e ∈ O \ T; · exact .inr (.inl hr)
  refine .inr (.inr ?_)
  by_cases heO : e ∈ O
  · exact Classical.not_not.mp fun h ↦ he ⟨heO, h⟩
  · simpa using hT (Γ.rev e) (Classical.not_not.mp fun h ↦ hr ⟨(hO.mem_rev_iff Γ e).mpr heO, h⟩)

/-- Topological retraction `π₁Tree 𝔸 T →* FreeGroup ↥(O \ T)` associated to an orientation `O` of
`Γ` and a reversal-closed dart set `T`: every vertex group maps trivially, each positive non-`T`
dart `e ∈ O \ T` maps to `FreeGroup.of ⟨e, he⟩`, its reverse maps to the inverse generator, and
darts in `T` map to `1`. -/
noncomputable def toFreeGroup (𝔸 : GraphOfGroups.{u, v, w, x} Γ) {O T : Set Γ.E}
    (hO : Γ.IsOrientation O) (hT : ∀ e ∈ T, Γ.rev e ∈ T) : π₁Tree 𝔸 T →* FreeGroup ↥(O \ T) :=
  lift (fun _ ↦ 1) (dartToFreeGroup O T) (fun _ he ↦ dartToFreeGroup_of_mem_tree hT he)
    (dartToFreeGroup_rev hO) (fun _ _ ↦ by simp)

/-- Canonical homomorphic section `FreeGroup ↥(O \ T) →* π₁Tree 𝔸 T` sending `x` to `edge T x.1`. -/
def freeGroupSection (𝔸 : GraphOfGroups.{u, v, w, x} Γ) (O T : Set Γ.E) :
    FreeGroup ↥(O \ T) →* π₁Tree 𝔸 T := FreeGroup.lift fun x ↦ edge T x.val

/-- Definitional unfolding of `freeGroupSection 𝔸 O T` via `FreeGroup.lift`. -/
theorem freeGroupSection_def (𝔸 : GraphOfGroups.{u, v, w, x} Γ) (O T : Set Γ.E) :
    freeGroupSection 𝔸 O T = FreeGroup.lift fun x ↦ edge T x.val := (rfl)

/-- `toFreeGroup 𝔸 hO hT` kills every vertex-group generator `of T v g`. -/
@[simp, grind =] theorem toFreeGroup_of (𝔸 : GraphOfGroups.{u, v, w, x} Γ) {O T : Set Γ.E}
    (hO : Γ.IsOrientation O) (hT : ∀ e ∈ T, Γ.rev e ∈ T) (v : Γ.V) (g : 𝔸.vertexGroup v) :
    toFreeGroup 𝔸 hO hT (of T v g) = 1 := lift_of ..

/-- `toFreeGroup` sends an oriented non-tree dart `e ∈ O \ T` to `FreeGroup.of ⟨e, he⟩`. -/
@[simp, grind =] theorem toFreeGroup_edge_of_mem (𝔸 : GraphOfGroups.{u, v, w, x} Γ) {O T : Set Γ.E}
    (hO : Γ.IsOrientation O) (hT : ∀ e ∈ T, Γ.rev e ∈ T) {e : Γ.E} (he : e ∈ O \ T) :
    toFreeGroup 𝔸 hO hT (edge T e) = FreeGroup.of ⟨e, he⟩ := by
  simp [toFreeGroup, dartToFreeGroup_of_mem he]

/-- `toFreeGroup` sends a reversed non-tree dart with `rev e ∈ O \ T` to the inverse
generator `(FreeGroup.of ⟨Γ.rev e, hr⟩)⁻¹`. -/
@[simp, grind =] theorem toFreeGroup_edge_of_rev_mem (𝔸 : GraphOfGroups.{u, v, w, x} Γ)
    {O T : Set Γ.E} (hO : Γ.IsOrientation O) (hT : ∀ e ∈ T, Γ.rev e ∈ T) {e : Γ.E}
    (hr : Γ.rev e ∈ O \ T) : toFreeGroup 𝔸 hO hT (edge T e) = (FreeGroup.of ⟨Γ.rev e, hr⟩)⁻¹ := by
  have he : e ∉ O \ T := fun h ↦ hO.rev_notMem_of_mem Γ e h.1 hr.1
  simp [toFreeGroup, dartToFreeGroup_of_rev_mem he hr]

/-- `freeGroupSection 𝔸 O T` sends `FreeGroup.of x` to `edge T x.1`. -/
@[simp, grind =] theorem freeGroupSection_of (𝔸 : GraphOfGroups.{u, v, w, x} Γ) (O T : Set Γ.E)
    (x : ↥(O \ T)) : freeGroupSection 𝔸 O T (FreeGroup.of x) = edge T x.val :=
      FreeGroup.lift_apply_of

/-- `toFreeGroup` factors via `(StrictHom.toTrivial 𝔸).mapπ₁Tree` and
`equivFreeGroup (trivial Γ)`. -/
theorem toFreeGroup_eq_equivFreeGroup_comp_toTrivial (𝔸 : GraphOfGroups.{u, v, w, x} Γ)
    {O T : Set Γ.E} (hO : Γ.IsOrientation O) (hT : ∀ e ∈ T, Γ.rev e ∈ T) :
    toFreeGroup 𝔸 hO hT =
      (equivFreeGroup (trivial Γ) hO hT).toMonoidHom.comp
        ((StrictHom.toTrivial 𝔸).mapπ₁Tree (T := T) (T' := T) (fun _ h ↦ h)) := by
  refine hom_ext (fun v ↦ MonoidHom.ext fun g ↦ ?_) (fun e ↦ ?_)
  · simp only [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, toFreeGroup_of]
    exact ((congrArg (equivFreeGroup (trivial Γ) hO hT)
      (StrictHom.mapπ₁Tree_of (StrictHom.toTrivial 𝔸) _ v g)).trans (by simp)).symm
  · simp only [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe]
    refine Eq.trans ?_ (congrArg (equivFreeGroup (trivial Γ) hO hT)
      (StrictHom.mapπ₁Tree_edge (StrictHom.toTrivial 𝔸) _ e)).symm
    rw [StrictHom.toTrivial_graphHom_mapE]
    rcases mem_diff_or_rev_mem_diff_or_mem hO hT e with he | hr | heT
    · rw [toFreeGroup_edge_of_mem 𝔸 hO hT he, equivFreeGroup_edge hO hT he]
    · rw [toFreeGroup_edge_of_rev_mem 𝔸 hO hT hr, ← inv_inv (edge T e), ← edge_rev, map_inv,
        equivFreeGroup_edge hO hT hr]
    · simp [edge_eq_one heT]

/-- `toFreeGroup` composed with `freeGroupSection` is the identity on `FreeGroup ↥(O \ T)`. -/
@[simp, grind =] theorem toFreeGroup_comp_freeGroupSection (𝔸 : GraphOfGroups.{u, v, w, x} Γ)
    {O T : Set Γ.E} (hO : Γ.IsOrientation O) (hT : ∀ e ∈ T, Γ.rev e ∈ T) :
    (toFreeGroup 𝔸 hO hT).comp (freeGroupSection 𝔸 O T) = MonoidHom.id (FreeGroup ↥(O \ T)) :=
  FreeGroup.ext_hom _ _ fun x ↦ by simp [toFreeGroup_edge_of_mem 𝔸 hO hT x.property]

/-- `freeGroupSection 𝔸 O T` is a right inverse to `toFreeGroup 𝔸 hO hT`. -/
theorem rightInverse_freeGroupSection_toFreeGroup (𝔸 : GraphOfGroups.{u, v, w, x} Γ)
    {O T : Set Γ.E} (hO : Γ.IsOrientation O) (hT : ∀ e ∈ T, Γ.rev e ∈ T) :
    Function.RightInverse (freeGroupSection 𝔸 O T) (toFreeGroup 𝔸 hO hT) :=
  DFunLike.congr_fun (toFreeGroup_comp_freeGroupSection 𝔸 hO hT)

/-- The topological retraction `toFreeGroup 𝔸 hO hT` is surjective. -/
theorem toFreeGroup_surjective (𝔸 : GraphOfGroups.{u, v, w, x} Γ) {O T : Set Γ.E}
    (hO : Γ.IsOrientation O) (hT : ∀ e ∈ T, Γ.rev e ∈ T) :
    Function.Surjective (toFreeGroup 𝔸 hO hT) :=
  (rightInverse_freeGroupSection_toFreeGroup 𝔸 hO hT).surjective

/-- `freeGroupSection 𝔸 O T` is injective when `O` is an orientation and `T` is reversal-closed. -/
theorem freeGroupSection_injective (𝔸 : GraphOfGroups.{u, v, w, x} Γ) {O T : Set Γ.E}
    (hO : Γ.IsOrientation O) (hT : ∀ e ∈ T, Γ.rev e ∈ T) :
    Function.Injective (freeGroupSection 𝔸 O T) :=
  (rightInverse_freeGroupSection_toFreeGroup 𝔸 hO hT).injective

/-- **Normal-Closure Kernel Theorem**: the kernel of `π₁Tree.toFreeGroup 𝔸 hO hT` is the normal
closure of the union of the vertex-group images in `π₁Tree 𝔸 T`. -/
theorem ker_toFreeGroup (𝔸 : GraphOfGroups.{u, v, w, x} Γ) {O T : Set Γ.E}
    (hO : Γ.IsOrientation O) (hT : ∀ e ∈ T, Γ.rev e ∈ T) :
    (toFreeGroup 𝔸 hO hT).ker =
      Subgroup.normalClosure (⋃ v : Γ.V, Set.range (of (𝔸 := 𝔸) T v)) := by
  let N : Subgroup (π₁Tree 𝔸 T) := Subgroup.normalClosure (⋃ v : Γ.V, Set.range (of (𝔸 := 𝔸) T v))
  refine le_antisymm ?_ (Subgroup.normalClosure_le_normal ?_)
  · let q : π₁Tree 𝔸 T →* π₁Tree 𝔸 T ⧸ N := QuotientGroup.mk' N
    let ψ : FreeGroup ↥(O \ T) →* π₁Tree 𝔸 T ⧸ N := q.comp (freeGroupSection 𝔸 O T)
    have hψ_comp : ψ.comp (toFreeGroup 𝔸 hO hT) = q := by
      refine hom_ext (fun v ↦ MonoidHom.ext fun g ↦ ?_) (fun e ↦ ?_)
      · have hq : q (of T v g) = 1 := (QuotientGroup.eq_one_iff _).mpr
          (Subgroup.subset_normalClosure (Set.mem_iUnion.mpr ⟨v, g, rfl⟩))
        simp [ψ, hq]
      · rcases mem_diff_or_rev_mem_diff_or_mem hO hT e with he | hr | heT
        · simp [ψ, toFreeGroup_edge_of_mem 𝔸 hO hT he]
        · simp [ψ, toFreeGroup_edge_of_rev_mem 𝔸 hO hT hr]
        · simp [ψ, edge_eq_one heT]
    intro x hx; refine (QuotientGroup.eq_one_iff x).mp ?_; change q x = 1
    rw [← hψ_comp, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hx, map_one]
  · rintro _ ⟨_, ⟨v, rfl⟩, ⟨g, rfl⟩⟩; exact toFreeGroup_of 𝔸 hO hT v g

/-! ### Mayer–Vietoris abelianization splitting of `π₁Tree 𝔸 T` -/
private def abelianizationUnivSection (𝔸 : GraphOfGroups.{u, v, w, x} Γ) (T : Set Γ.E) :
    Group.Abelianization (π₁Tree 𝔸 Set.univ) →* Group.Abelianization (π₁Tree 𝔸 T) :=
  Group.Abelianization.lift
    (lift (fun v ↦ Group.Abelianization.of.comp (of T v)) (fun _ ↦ 1)
      (fun _ _ ↦ rfl) (fun _ ↦ by simp)
      (fun e c ↦ by
        simp only [one_mul, inv_one, mul_one, MonoidHom.comp_apply]
        have h := congrArg
          (Group.Abelianization.of : π₁Tree 𝔸 T →* Group.Abelianization (π₁Tree 𝔸 T))
          (edge_mul_of_ω_mul_edge_inv (𝔸 := 𝔸) (T := T) e c)
        rwa [map_mul, map_mul, map_inv, mul_comm (Group.Abelianization.of (edge T e)),
          mul_assoc, mul_inv_cancel, mul_one] at h))

private theorem abelianizationUnivSection_of_of (𝔸 : GraphOfGroups.{u, v, w, x} Γ)
    (T : Set Γ.E) (v : Γ.V) (g : 𝔸.vertexGroup v) :
    abelianizationUnivSection 𝔸 T (Group.Abelianization.of (of Set.univ v g)) =
      Group.Abelianization.of (of T v g) := by simp [abelianizationUnivSection]

/-- **Abelianization Splitting of `π₁Tree`**: for any orientation `O` of `Γ` and reversal-closed
dart set `T`, `Abelianization (π₁Tree 𝔸 T)` splits canonically as
`Abelianization (π₁Tree 𝔸 Set.univ) × Abelianization (FreeGroup ↥(O \ T))`. -/
noncomputable def abelianizationMulEquiv (𝔸 : GraphOfGroups.{u, v, w, x} Γ) {O T : Set Γ.E}
    (hO : Γ.IsOrientation O) (hT : ∀ e ∈ T, Γ.rev e ∈ T) :
    Group.Abelianization (π₁Tree 𝔸 T) ≃*
      Group.Abelianization (π₁Tree 𝔸 Set.univ) × Group.Abelianization (FreeGroup ↥(O \ T)) :=
  MonoidHom.toMulEquiv
    ((Group.Abelianization.map (toUniv 𝔸 T)).prod (Group.Abelianization.map (toFreeGroup 𝔸 hO hT)))
    ((abelianizationUnivSection 𝔸 T).coprod (Group.Abelianization.map (freeGroupSection 𝔸 O T)))
    (by
      apply Group.Abelianization.hom_ext
      refine hom_ext (fun _ ↦ MonoidHom.ext fun _ ↦ by simp [abelianizationUnivSection])
        (fun e ↦ ?_)
      rcases mem_diff_or_rev_mem_diff_or_mem hO hT e with he | hr | heT
      · simp [abelianizationUnivSection, toFreeGroup_edge_of_mem 𝔸 hO hT he]
      · simp [abelianizationUnivSection, toFreeGroup_edge_of_rev_mem 𝔸 hO hT hr]
      · simp [abelianizationUnivSection, edge_eq_one heT])
    (by
      let F := ((Group.Abelianization.map (toUniv 𝔸 T)).prod
          (Group.Abelianization.map (toFreeGroup 𝔸 hO hT))).comp
        ((abelianizationUnivSection 𝔸 T).coprod (Group.Abelianization.map (freeGroupSection 𝔸 O T)))
      have hinl : F.comp (MonoidHom.inl _ _) = MonoidHom.inl _ _ := by
        apply Group.Abelianization.hom_ext
        exact hom_ext (fun _ ↦ MonoidHom.ext fun _ ↦
            Prod.ext (by simp [F, abelianizationUnivSection_of_of])
              (by simp [F, abelianizationUnivSection_of_of]))
          (fun _ ↦ by simp [F, abelianizationUnivSection])
      have hinr : F.comp (MonoidHom.inr _ _) = MonoidHom.inr _ _ := by
        apply Group.Abelianization.hom_ext
        exact FreeGroup.ext_hom _ _ fun z ↦ Prod.ext (by simp [F])
          (by simp [F, toFreeGroup_edge_of_mem 𝔸 hO hT z.property])
      exact (MonoidHom.coprod_unique F).symm.trans (by rw [hinl, hinr, MonoidHom.coprod_inl_inr]))

/-- Forward evaluation of `abelianizationMulEquiv` on an abelianized vertex generator. -/
@[simp, grind =] theorem abelianizationMulEquiv_of_of (𝔸 : GraphOfGroups.{u, v, w, x} Γ)
    {O T : Set Γ.E} (hO : Γ.IsOrientation O) (hT : ∀ e ∈ T, Γ.rev e ∈ T) (v : Γ.V)
    (g : 𝔸.vertexGroup v) :
    abelianizationMulEquiv 𝔸 hO hT (Group.Abelianization.of (of T v g)) =
      (Group.Abelianization.of (of Set.univ v g), 1) := by simp [abelianizationMulEquiv]

/-- Forward evaluation of `abelianizationMulEquiv` on an abelianized dart generator. -/
@[simp, grind =] theorem abelianizationMulEquiv_of_edge (𝔸 : GraphOfGroups.{u, v, w, x} Γ)
    {O T : Set Γ.E} (hO : Γ.IsOrientation O) (hT : ∀ e ∈ T, Γ.rev e ∈ T) (e : Γ.E) :
    abelianizationMulEquiv 𝔸 hO hT (Group.Abelianization.of (edge T e)) =
      (1, Group.Abelianization.of (toFreeGroup 𝔸 hO hT (edge T e))) := by
        simp [abelianizationMulEquiv]

/-- Inverse evaluation of `abelianizationMulEquiv` on a generator pair. -/
@[simp, grind =] theorem abelianizationMulEquiv_symm_apply (𝔸 : GraphOfGroups.{u, v, w, x} Γ)
    {O T : Set Γ.E} (hO : Γ.IsOrientation O) (hT : ∀ e ∈ T, Γ.rev e ∈ T)
    (v : Γ.V) (g : 𝔸.vertexGroup v) (w : FreeGroup ↥(O \ T)) :
    (abelianizationMulEquiv 𝔸 hO hT).symm
        (Group.Abelianization.of (of Set.univ v g), Group.Abelianization.of w) =
      Group.Abelianization.of (of T v g * freeGroupSection 𝔸 O T w) := by
  simp [abelianizationMulEquiv, abelianizationUnivSection_of_of]

/-- Inverse evaluation of `abelianizationMulEquiv` on the first direct-product factor. -/
@[simp, grind =] theorem abelianizationMulEquiv_symm_inl_of (𝔸 : GraphOfGroups.{u, v, w, x} Γ)
    {O T : Set Γ.E} (hO : Γ.IsOrientation O) (hT : ∀ e ∈ T, Γ.rev e ∈ T) (v : Γ.V)
    (g : 𝔸.vertexGroup v) :
    (abelianizationMulEquiv 𝔸 hO hT).symm (Group.Abelianization.of (of Set.univ v g), 1) =
      Group.Abelianization.of (of T v g) := by
        simpa using abelianizationMulEquiv_symm_apply 𝔸 hO hT v g 1

/-- Inverse evaluation of `abelianizationMulEquiv` on the second direct-product factor. -/
@[simp, grind =] theorem abelianizationMulEquiv_symm_inr_of (𝔸 : GraphOfGroups.{u, v, w, x} Γ)
    {O T : Set Γ.E} (hO : Γ.IsOrientation O) (hT : ∀ e ∈ T, Γ.rev e ∈ T)
    (w : FreeGroup ↥(O \ T)) :
    (abelianizationMulEquiv 𝔸 hO hT).symm (1, Group.Abelianization.of w) =
      Group.Abelianization.of (freeGroupSection 𝔸 O T w) := by simp [abelianizationMulEquiv]

end π₁Tree
end TopologicalRetraction

/-! ### Domain-authentic nontrivial witnesses -/

section Witnesses

/-- HNN loop graph of groups over `Multiplicative (ZMod 2)` with identity boundary maps. -/
abbrev loopZMod2 : GraphOfGroups.{0, 0, 0, 0} (SerreGraph.rose Unit) :=
  loop (MonoidHom.id (Multiplicative (ZMod 2))) (MonoidHom.id (Multiplicative (ZMod 2)))
    Function.injective_id Function.injective_id

/-- Non-vacuity witness: on `loopZMod2`, the kernel of `π₁Tree.toFreeGroup` is nontrivial. -/
theorem loopZMod2_ker_toFreeGroup_nontrivial : Nontrivial
    (π₁Tree.toFreeGroup loopZMod2 (SerreGraph.rose_isOrientation Unit)
      (T := ∅) (fun _ h ↦ h.elim)).ker := by
  let v₀ : (SerreGraph.rose Unit).V := default
  let g : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have hg : g ≠ 1 := by decide
  let x : π₁Tree loopZMod2 ∅ := π₁Tree.of ∅ v₀ g
  refine ⟨⟨1, ⟨x, π₁Tree.toFreeGroup_of loopZMod2 _ _ v₀ g⟩, fun h1 ↦ hg ?_⟩⟩
  have hinj : Function.Injective (π₁Tree.of (𝔸 := loopZMod2) ∅ v₀) :=
    π₁Tree.of_injective_loop
      (MonoidHom.id (Multiplicative (ZMod 2))) (MonoidHom.id (Multiplicative (ZMod 2)))
      Function.injective_id Function.injective_id
  exact hinj ((congrArg Subtype.val h1.symm).trans
    (map_one (π₁Tree.of (𝔸 := loopZMod2) ∅ v₀)).symm)

/-- Non-vacuity witness: on `loopZMod2` with `T = ∅` and standard rose orientation, both factors in
`π₁Tree.abelianizationMulEquiv` are simultaneously nontrivial. -/
theorem loopZMod2_abelianization_factors_nontrivial :
    Nontrivial (Group.Abelianization (π₁Tree loopZMod2 Set.univ)) ∧
    Nontrivial (Group.Abelianization (FreeGroup ↥({e : (SerreGraph.rose Unit).E | e.2 =
      true} \ ∅))) := by
  constructor
  · let v₀ : (SerreGraph.rose Unit).V := default
    let φ : π₁Tree loopZMod2 Set.univ →* Multiplicative (ZMod 2) :=
      π₁Tree.lift (fun _ ↦ MonoidHom.id (Multiplicative (ZMod 2))) (fun _ ↦ 1)
        (fun _ _ ↦ rfl) (fun _ ↦ by simp)
        (by rintro ⟨⟨⟩, _ | _⟩ c <;>
          simp only [one_mul, inv_one, mul_one, loop_ω_false, loop_α_false, loop_ω_true,
            loop_α_true] <;> rfl)
    let ψ := Group.Abelianization.lift φ
    let g : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
    refine ⟨⟨1, Group.Abelianization.of (π₁Tree.of (𝔸 := loopZMod2) Set.univ v₀ g), fun h ↦ ?_⟩⟩
    have h1 : (1 : Multiplicative (ZMod 2)) = φ (π₁Tree.of Set.univ v₀ g) := by
      simpa [ψ] using congrArg ψ h
    have hval : (1 : Multiplicative (ZMod 2)) = g :=
      h1.trans (π₁Tree.lift_of (𝔸 := loopZMod2) _ _ _ _ _ v₀ g)
    exact absurd hval.symm (by decide)
  · let e₀ : ↥({e : (SerreGraph.rose Unit).E | e.2 = true} \ ∅) := ⟨((), true), rfl, not_false⟩
    let φ : FreeGroup ↥({e : (SerreGraph.rose Unit).E | e.2 = true} \ ∅) →* Multiplicative ℤ :=
      FreeGroup.lift (fun _ ↦ Multiplicative.ofAdd 1)
    let ψ := Group.Abelianization.lift φ
    refine ⟨⟨1, Group.Abelianization.of (FreeGroup.of e₀), fun h ↦ ?_⟩⟩
    have hval : (1 : Multiplicative ℤ) = Multiplicative.ofAdd 1 := by
      simpa [ψ, φ] using congrArg ψ h
    exact Int.one_ne_zero (Multiplicative.toAdd.injective hval.symm)

end Witnesses
end GraphOfGroups
end TauCeti
