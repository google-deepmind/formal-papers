module

public import PaperLib.Combinatorics.StructuralDecomposition.Pathwidth
public import PaperLib.Topology.Surface.PolygonalModel

import Mathlib.Tactic.Linarith

/-!
# Adhesions, Torsos, Combinatorial Surface Embeddings, and $k$-Near-Embeddings

Combinatorial infrastructure for Robertson and Seymour's Graph Minor Structure Theorem on canonical
`SimpleGraph` and `TauCeti.SurfaceModel` carriers:

1. **Adhesion and torsos**: `HasAdhesionLe`, `torso`, monotonicity, induced-subgraph comparison,
   trivial-tree torso isomorphism, and full-bag complete torsos via Helly's subtree theorem.
2. **Triangulated closed sphere models**: explicit `3`- and `4`-vertex closed triangulations of
   $S^2$ (`triangleSphere`, `tetrahedronSphere`) with `χ = 2`, `3`-sided faces, and one-skeletons
   $K_3$ and $K_4$.
3. **Combinatorial surface embeddings**: `IsSurfaceEmbeddable G g`, Euler's bound
   $|E(G)| \le 3|V| + 3g - 6$, planar embeddings for $|V| \le 3$ and $K_4$, and obstructions for
   $K_5$ ($g = 0$) and $K_8$ ($g = 2$).
4. **$k$-near-embeddings and minor structure**: `IsNearlyEmbeddable G k`, `HasMinorStructure G k`,
   planar equivalence at `k = 0`, treewidth inclusion, complete-graph obstructions
   $K_{2k^2 + 9k + 8}$ (and $K_5$ at `k = 0`), and infinite-graph non-existence.

## Main declarations

* `SimpleGraph.HasAdhesionLe`, `SimpleGraph.torso`, `SimpleGraph.torsoTrivialIso`,
  `SimpleGraph.IsTreeDecomposition.exists_bag_torso_eq_top_of_eq_top`.
* `TauCeti.SurfaceModel.triangleSphere`, `TauCeti.SurfaceModel.tetrahedronSphere`.
* `SimpleGraph.IsSurfaceEmbeddable`, `SimpleGraph.IsSurfaceEmbeddable.ncard_edgeSet_le`,
  `SimpleGraph.isSurfaceEmbeddable_of_card_le_three`,
  `SimpleGraph.isSurfaceEmbeddable_completeGraph_fin4_zero`,
  `SimpleGraph.not_isSurfaceEmbeddable_completeGraph_fin5_zero`,
  `SimpleGraph.not_isSurfaceEmbeddable_completeGraph_fin8_two`.
* `SimpleGraph.IsNearlyEmbeddable`, `SimpleGraph.isNearlyEmbeddable_zero_iff_isSurfaceEmbeddable`,
  `SimpleGraph.IsNearlyEmbeddable.natCard_le_of_eq_top`,
  `SimpleGraph.not_isNearlyEmbeddable_completeGraph`.
* `SimpleGraph.HasMinorStructure`, `SimpleGraph.HasTreewidthLe.hasMinorStructure`,
  `SimpleGraph.hasMinorStructure_bot_zero`,
  `SimpleGraph.hasMinorStructure_completeGraph_fin4_zero`,
  `SimpleGraph.not_hasMinorStructure_completeGraph_fin5_zero`,
  `SimpleGraph.not_hasMinorStructure_completeGraph`,
  `SimpleGraph.not_hasMinorStructure_of_infinite`.
-/

@[expose] public section

/-! ### Adhesion and torsos of tree decompositions -/

namespace SimpleGraph

section AdhesionAndTorso

variable {V I : Type*}

/-- A bag family `(T, X)` *has adhesion at most `k`* if every intersection `X s ∩ X t` across an
edge `T.Adj s t` is finite with cardinality at most `k`. -/
def HasAdhesionLe (T : SimpleGraph I) (X : I → Set V) (k : ℕ) : Prop :=
  ∀ ⦃s t : I⦄, T.Adj s t → (X s ∩ X t).Finite ∧ (X s ∩ X t).ncard ≤ k

/-- Definitional expansion of `SimpleGraph.HasAdhesionLe`. -/
lemma hasAdhesionLe_def (T : SimpleGraph I) (X : I → Set V) (k : ℕ) :
    HasAdhesionLe T X k =
      ∀ ⦃s t : I⦄, T.Adj s t → (X s ∩ X t).Finite ∧ (X s ∩ X t).ncard ≤ k := rfl

/-- Characterization of `SimpleGraph.HasAdhesionLe`: every adjacent bag intersection `X s ∩ X t`
is finite with cardinality at most `k`. -/
@[simp, grind =]
lemma hasAdhesionLe_iff {T : SimpleGraph I} {X : I → Set V} {k : ℕ} :
    HasAdhesionLe T X k ↔
      ∀ ⦃s t : I⦄, T.Adj s t → (X s ∩ X t).Finite ∧ (X s ∩ X t).ncard ≤ k := Iff.rfl

/-- Monotonicity of `SimpleGraph.HasAdhesionLe` in the adhesion bound. -/
theorem HasAdhesionLe.mono {T : SimpleGraph I} {X : I → Set V} {k₁ k₂ : ℕ}
    (hle : k₁ ≤ k₂) (h : HasAdhesionLe T X k₁) : HasAdhesionLe T X k₂ :=
  fun _ _ hadj ↦ ⟨(h hadj).1, (h hadj).2.trans hle⟩

/-- `[Nontrivial]` separation witness on `Fin 2` for `SimpleGraph.HasAdhesionLe`: on the tree
`completeGraph (Fin 2)` with constant full bags `Set.univ : Set (Fin 2)`, the adhesion is at most
`2` but not at most `1`. -/
theorem exists_nontrivial_hasAdhesionLe_and_not :
    HasAdhesionLe (completeGraph (Fin 2)) (fun _ : Fin 2 ↦ (Set.univ : Set (Fin 2))) 2 ∧
      ¬ HasAdhesionLe (completeGraph (Fin 2)) (fun _ : Fin 2 ↦ (Set.univ : Set (Fin 2))) 1 := by
  refine ⟨fun _ _ _ ↦ ⟨Set.toFinite _, by simp [Set.ncard_univ]⟩,
    fun h1 ↦ ?_⟩
  have hle := (h1 (show (completeGraph (Fin 2)).Adj 0 1 by decide)).2
  rw [Set.inter_self, Set.ncard_univ, Nat.card_fin] at hle
  omega

/-- The *torso* `G.torso T X t` of bag `X t` in `(T, X)` is the simple graph on `X t` obtained from
`G.induce (X t)` by making every adhesion `X t ∩ X s` (for `T.Adj t s`) into a clique. -/
def torso (G : SimpleGraph V) (T : SimpleGraph I) (X : I → Set V) (t : I) :
    SimpleGraph (X t) where
  Adj u v := u ≠ v ∧ (G.Adj u.val v.val ∨ ∃ s : I, T.Adj t s ∧ u.val ∈ X s ∧ v.val ∈ X s)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm,
    h.imp SimpleGraph.Adj.symm fun ⟨s, hadj, hu, hv⟩ ↦ ⟨s, hadj, hv, hu⟩⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of `SimpleGraph.torso`. -/
lemma torso_def (G : SimpleGraph V) (T : SimpleGraph I) (X : I → Set V) (t : I) :
    G.torso T X t =
      { Adj := fun u v ↦
          u ≠ v ∧ (G.Adj u.val v.val ∨ ∃ s : I, T.Adj t s ∧ u.val ∈ X s ∧ v.val ∈ X s)
        symm := (G.torso T X t).symm
        loopless := (G.torso T X t).loopless } := rfl

/-- Adjacency characterization for `SimpleGraph.torso`: distinct vertices `u, v : X t` are adjacent
in `G.torso T X t` if and only if they are adjacent in `G` or lie in a common neighbor bag `X s`.
-/
@[simp, grind =]
lemma torso_adj_iff {G : SimpleGraph V} {T : SimpleGraph I} {X : I → Set V} {t : I} {u v : X t} :
    (G.torso T X t).Adj u v ↔
      u ≠ v ∧ (G.Adj u.val v.val ∨ ∃ s : I, T.Adj t s ∧ u.val ∈ X s ∧ v.val ∈ X s) :=
  Iff.rfl

/-- The induced subgraph `G.induce (X t)` is a spanning subgraph of the torso `G.torso T X t`. -/
theorem induce_le_torso (G : SimpleGraph V) (T : SimpleGraph I) (X : I → Set V) (t : I) :
    G.induce (X t) ≤ G.torso T X t :=
  fun _ _ hadj ↦ ⟨hadj.ne, .inl hadj⟩

/-- Spanning-subgraph monotonicity of `SimpleGraph.torso`. -/
theorem torso_mono {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) (T : SimpleGraph I)
    (X : I → Set V) (t : I) : G₁.torso T X t ≤ G₂.torso T X t :=
  fun _ _ ⟨hne, h⟩ ↦ ⟨hne, h.imp (fun h1 ↦ hle h1) id⟩

/-- For every neighbor `s` of `t` in `T`, the adhesion `{u : X t | u.1 ∈ X s}` is a clique in
`G.torso T X t`. -/
theorem isClique_torso_of_adj (G : SimpleGraph V) {T : SimpleGraph I} (X : I → Set V) {t s : I}
    (hadj : T.Adj t s) : (G.torso T X t).IsClique {u : X t | u.val ∈ X s} :=
  fun _ hu _ hv hne ↦ ⟨hne, .inr ⟨s, hadj, hu, hv⟩⟩

/-- On the trivial one-bag tree decomposition `(⊥ : SimpleGraph (Fin 1), fun _ ↦ Set.univ)`, the
unique torso is canonically isomorphic to `G`. -/
def torsoTrivialIso (G : SimpleGraph V) :
    G.torso (⊥ : SimpleGraph (Fin 1)) (fun _ ↦ Set.univ) 0 ≃g G where
  toEquiv := Equiv.Set.univ V
  map_rel_iff' := fun {u v} ↦ by
    simp only [Equiv.Set.univ_apply, torso_adj_iff, bot_adj, false_and, exists_false, or_false]
    exact ⟨fun hadj ↦ ⟨fun h ↦ hadj.ne (congrArg Subtype.val h), hadj⟩, fun h ↦ h.2⟩

/-- Forward evaluation of `SimpleGraph.torsoTrivialIso`. -/
@[simp, grind =]
lemma torsoTrivialIso_apply (G : SimpleGraph V) (u : (Set.univ : Set V)) :
    G.torsoTrivialIso u = u.val := rfl

/-- Inverse evaluation of `SimpleGraph.torsoTrivialIso`. -/
@[simp, grind =]
lemma torsoTrivialIso_symm_apply (G : SimpleGraph V) (v : V) :
    G.torsoTrivialIso.symm v = ⟨v, trivial⟩ := rfl

/-- If `G = ⊤` on a finite vertex type `V`, then by Helly's subtree theorem any tree decomposition
`(T, X)` of `G` has a bag `X t = Set.univ` whose torso `G.torso T X t` is complete (`⊤`). -/
theorem IsTreeDecomposition.exists_bag_torso_eq_top_of_eq_top [Finite V] {G : SimpleGraph V}
    {T : SimpleGraph I} {X : I → Set V} (h : G.IsTreeDecomposition T X) (htop : G = ⊤) :
    ∃ t : I, X t = Set.univ ∧ G.torso T X t = ⊤ := by
  have hcl : G.IsClique (Set.univ : Set V) := fun _ _ _ _ hne ↦ htop ▸ hne
  obtain ⟨t, hsub⟩ := h.exists_subset_bag_of_isClique Set.finite_univ hcl
  refine ⟨t, Set.eq_univ_of_univ_subset hsub, ?_⟩
  ext u v
  simp only [torso_adj_iff, htop, top_adj, ne_eq, Subtype.coe_ne_coe]
  exact ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, .inl hne⟩⟩

end AdhesionAndTorso

end SimpleGraph

/-! ### Triangulated closed sphere models -/

namespace TauCeti

namespace SurfaceModel

section TriangulatedSpheres

private lemma isClosed_of_bijective_outgoing {S : SurfaceModel.{0, 0, 0}}
    (hbij : Function.Bijective S.outgoing) : S.IsClosed := by
  refine isClosed_iff_forall_linkDegree_eq_two.mpr fun e ↦ ?_
  have hsc (d : S.graph.E) : S.sideCount d = 1 := by
    rw [PolygonalComplex.sideCount_def]; obtain ⟨c, hc⟩ := hbij.2 d
    have _ : Unique {x : S.Corner // S.outgoing x = d} :=
      ⟨⟨⟨c, hc⟩⟩, fun ⟨x, hx⟩ ↦ Subtype.ext (hbij.1 (hx.trans hc.symm))⟩
    exact Nat.card_unique
  rw [S.linkDegree_eq_sideCount_rev_add_sideCount e, hsc, hsc]

/-- The `3`-vertex closed triangulated sphere model on `Fin 3`, with two `3`-sided faces glued
along the `3`-cycle so that its one-skeleton is $K_3$ and its Euler characteristic is `2`. -/
def triangleSphere : SurfaceModel.{0, 0, 0} :=
  let Γ : SerreGraph.{0, 0} :=
    { V := Fin 3
      E := Fin 3 × Bool
      src := fun p ↦ cond p.2 p.1 (p.1 + 1)
      rev := fun p ↦ (p.1, !p.2)
      rev_rev := fun ⟨_, b⟩ ↦ by cases b <;> rfl
      rev_ne := fun ⟨_, b⟩ ↦ by cases b <;> simp }
  let C : PolygonalComplex.{0, 0, 0} :=
    { graph := Γ
      Face := Bool
      sides := fun _ ↦ 3
      sides_pos := fun _ ↦ by decide
      side := fun f k ↦
        match f, k with
        | true, k => (k, true)
        | false, 0 => (2, false) | false, 1 => (1, false) | false, 2 => (0, false)
      tgt_side := fun f k ↦ by
        match f, k with
        | true, 0 | true, 1 | true, 2 | false, 0 | false, 1 | false, 2 => decide }
  { toPolygonalComplex := C
    connected := by
      let _ : Quiver Γ.V := Γ.toQuiver
      refine (Γ.connected_iff).2 ⟨⟨0⟩, Γ.preconnected_of_forall_nonempty_path 0 ?_⟩
      intro v; match v with
      | 0 => exact ⟨.nil⟩
      | 1 => exact ⟨(Γ.dart (0, true)).toPath⟩
      | 2 => exact ⟨(Γ.dart (2, false)).toPath⟩
    hasSurfaceLink := fun v ↦ by
      rw [C.hasSurfaceLink_iff]
      refine ⟨inferInstance, ?_, .inl fun e _ ↦ ?_⟩
      · have step {x : Fin 3} {a b : (C.vertexLink x).V} (k : Fin 3)
            (hc : C.graph.src (C.side true k) = x) (ha : a.val = C.side true k)
            (hb : b.val = C.graph.rev (C.side true ((finRotate 3).symm k))) :
            Nonempty ((C.vertexLink x).Path a b) :=
          C.nonempty_vertexLink_path
            ⟨⟨true, k⟩, (C.src_outgoing ⟨true, k⟩).symm.trans
              ((congrArg C.graph.src (C.outgoing_def ⟨true, k⟩)).trans hc)⟩
            (ha.trans (C.outgoing_def ⟨true, k⟩).symm)
            (hb.trans (congrArg C.graph.rev (C.incoming_def ⟨true, k⟩).symm))
        refine ((C.vertexLink v).connected_iff).2 ⟨⟨⟨(v, true), rfl⟩⟩,
          (C.vertexLink v).preconnected_of_forall_nonempty_path ⟨(v, true), rfl⟩ ?_⟩
        rintro ⟨⟨i, b⟩, hi⟩
        match v, i, b with
        | 0, 0, true | 1, 1, true | 2, 2, true =>
          exact ⟨@Quiver.Path.nil _ (C.vertexLink _).toQuiver _⟩
        | 0, 2, false => exact step 0 rfl rfl rfl
        | 1, 0, false => exact step 1 rfl rfl rfl
        | 2, 1, false => exact step 2 rfl rfl rfl
        | 0, 0, false | 0, 1, true | 0, 1, false | 0, 2, true
        | 1, 0, true | 1, 1, false | 1, 2, true | 1, 2, false
        | 2, 0, true | 2, 0, false | 2, 1, true | 2, 2, false => cases hi
      · let inv : Γ.E → C.Corner
          | (k, true) => ⟨true, k⟩ | (0, false) => ⟨false, (2 : Fin 3)⟩
          | (1, false) => ⟨false, (1 : Fin 3)⟩ | (2, false) => ⟨false, (0 : Fin 3)⟩
        have hbij : Function.Bijective C.outgoing := by
          refine Function.bijective_iff_has_inverse.mpr ⟨inv, ?_, ?_⟩
          · rintro ⟨(f : Bool), (k : Fin 3)⟩; rw [C.outgoing_def]
            match f, k with
            | true, 0 | true, 1 | true, 2 | false, 0 | false, 1 | false, 2 => rfl
          · rintro ⟨(i : Fin 3), (b : Bool)⟩; rw [C.outgoing_def]
            match i, b with
            | 0, true | 1, true | 2, true | 0, false | 1, false | 2, false => rfl
        have hsc (d : Γ.E) : C.sideCount d = 1 := by
          rw [C.sideCount_def]; obtain ⟨c, hc⟩ := hbij.2 d
          have _ : Unique {x : C.Corner // C.outgoing x = d} :=
            ⟨⟨⟨c, hc⟩⟩, fun ⟨x, hx⟩ ↦ Subtype.ext (hbij.1 (hx.trans hc.symm))⟩
          exact Nat.card_unique
        rw [C.linkDegree_eq_sideCount_rev_add_sideCount e, hsc, hsc] }

/-- The `3`-vertex triangulated sphere model `triangleSphere` is closed. -/
theorem isClosed_triangleSphere : triangleSphere.IsClosed := by
  refine isClosed_of_bijective_outgoing ?_
  let inv : triangleSphere.graph.E → triangleSphere.Corner
    | (k, true) => ⟨true, k⟩ | (0, false) => ⟨false, (2 : Fin 3)⟩
    | (1, false) => ⟨false, (1 : Fin 3)⟩ | (2, false) => ⟨false, (0 : Fin 3)⟩
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, ?_, ?_⟩
  · rintro ⟨(f : Bool), (k : Fin 3)⟩; rw [PolygonalComplex.outgoing_def]
    match f, k with
    | true, 0 | true, 1 | true, 2 | false, 0 | false, 1 | false, 2 => rfl
  · rintro ⟨(i : Fin 3), (b : Bool)⟩; rw [PolygonalComplex.outgoing_def]
    match i, b with
    | 0, true | 1, true | 2, true | 0, false | 1, false | 2, false => rfl

/-- Every face of `triangleSphere` has `3` sides. -/
@[simp, grind =]
theorem sides_triangleSphere (f : triangleSphere.Face) : triangleSphere.sides f = 3 := rfl

/-- The `3`-vertex triangulated sphere model `triangleSphere` has `3` vertices. -/
@[simp, grind =]
theorem natCard_vert_triangleSphere : Nat.card triangleSphere.graph.V = 3 := Nat.card_fin 3

/-- The `3`-vertex triangulated sphere model `triangleSphere` has Euler characteristic `2`. -/
@[simp, grind =]
theorem eulerChar_triangleSphere : triangleSphere.eulerChar = 2 := by
  have hE : Nat.card triangleSphere.graph.E = 6 := by
    change Nat.card (Fin 3 × Bool) = 6
    rw [Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_bool]
  have hG : Nat.card triangleSphere.graph.GeomEdge = 3 := by
    have := triangleSphere.natCard_dart_eq_two_mul_geomEdge; omega
  have hF : Nat.card triangleSphere.Face = 2 := by
    change Nat.card Bool = 2; rw [Nat.card_eq_fintype_card, Fintype.card_bool]
  rw [PolygonalComplex.eulerChar_def, natCard_vert_triangleSphere, hG, hF]; omega

/-- Every pair of distinct vertices in `Fin 3` is joined by a dart of `triangleSphere`. -/
theorem exists_dart_triangleSphere {u v : Fin 3} (hne : u ≠ v) :
    ∃ e : triangleSphere.graph.E,
      triangleSphere.graph.src e = u ∧ triangleSphere.graph.tgt e = v := by
  match u, v with
  | 0, 0 | 1, 1 | 2, 2 => exact (hne rfl).elim
  | 0, 1 => exact ⟨(0, true), rfl, rfl⟩ | 0, 2 => exact ⟨(2, false), rfl, rfl⟩
  | 1, 0 => exact ⟨(0, false), rfl, rfl⟩ | 1, 2 => exact ⟨(1, true), rfl, rfl⟩
  | 2, 0 => exact ⟨(2, true), rfl, rfl⟩ | 2, 1 => exact ⟨(1, false), rfl, rfl⟩

/-- The `4`-vertex closed triangulated sphere model on `Fin 4` (boundary of the tetrahedron),
with `4` consistently oriented triangular faces, one-skeleton $K_4$, and Euler characteristic `2`.
-/
def tetrahedronSphere : SurfaceModel.{0, 0, 0} :=
  let Γ : SerreGraph.{0, 0} :=
    { V := Fin 4
      E := {p : Fin 4 × Fin 4 // p.1 ≠ p.2}
      src := fun e ↦ e.val.1
      rev := fun e ↦ ⟨(e.val.2, e.val.1), e.property.symm⟩
      rev_rev := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      rev_ne := fun ⟨⟨_, _⟩, hne⟩ h ↦ hne (congrArg (fun x ↦ x.val.1) h).symm }
  let C : PolygonalComplex.{0, 0, 0} :=
    { graph := Γ
      Face := Fin 4
      sides := fun _ ↦ 3
      sides_pos := fun _ ↦ by decide
      side := fun f k ↦
        match f, k with
        | 0, 0 => ⟨(1, 2), by decide⟩ | 0, 1 => ⟨(2, 3), by decide⟩
        | 0, 2 => ⟨(3, 1), by decide⟩ | 1, 0 => ⟨(0, 3), by decide⟩
        | 1, 1 => ⟨(3, 2), by decide⟩ | 1, 2 => ⟨(2, 0), by decide⟩
        | 2, 0 => ⟨(0, 1), by decide⟩ | 2, 1 => ⟨(1, 3), by decide⟩
        | 2, 2 => ⟨(3, 0), by decide⟩ | 3, 0 => ⟨(0, 2), by decide⟩
        | 3, 1 => ⟨(2, 1), by decide⟩ | 3, 2 => ⟨(1, 0), by decide⟩
      tgt_side := fun f k ↦ by
        match f, k with
        | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2
        | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 => rfl }
  { toPolygonalComplex := C
    connected := by
      let _ : Quiver Γ.V := Γ.toQuiver
      refine (Γ.connected_iff).2 ⟨⟨0⟩, Γ.preconnected_of_forall_nonempty_path 0 ?_⟩
      intro v; by_cases hv : (0 : Fin 4) = v
      · subst hv; exact ⟨.nil⟩
      · exact ⟨(Γ.dart ⟨(0, v), hv⟩).toPath⟩
    hasSurfaceLink := fun v ↦ by
      rw [C.hasSurfaceLink_iff]
      refine ⟨inferInstance, ?_, .inl fun e _ ↦ ?_⟩
      · have step {x : Fin 4} {a b : (C.vertexLink x).V} (f : Fin 4) (k : Fin 3)
            (hc : C.graph.src (C.side f k) = x) (ha : a.val = C.side f k)
            (hb : b.val = C.graph.rev (C.side f ((finRotate 3).symm k))) :
            Nonempty ((C.vertexLink x).Path a b) :=
          C.nonempty_vertexLink_path
            ⟨⟨f, k⟩, (C.src_outgoing ⟨f, k⟩).symm.trans
              ((congrArg C.graph.src (C.outgoing_def ⟨f, k⟩)).trans hc)⟩
            (ha.trans (C.outgoing_def ⟨f, k⟩).symm)
            (hb.trans (congrArg C.graph.rev (C.incoming_def ⟨f, k⟩).symm))
        have mkConn (x : Fin 4) (a : (C.vertexLink x).V)
            (h : ∀ b : (C.vertexLink x).V, Nonempty ((C.vertexLink x).Path a b)) :
            (C.vertexLink x).Connected :=
          ((C.vertexLink x).connected_iff).2
            ⟨⟨a⟩, (C.vertexLink x).preconnected_of_forall_nonempty_path a h⟩
        match v with
        | 0 =>
          refine mkConn 0 ⟨⟨(0, 1), by decide⟩, rfl⟩ ?_
          rintro ⟨⟨⟨u, w⟩, hne⟩, hu⟩; have hu0 : u = 0 := hu; subst hu0
          match w with
          | 0 => exact (hne rfl).elim
          | 1 => exact ⟨@Quiver.Path.nil _ (C.vertexLink 0).toQuiver _⟩
          | 2 => exact ⟨(step (b := ⟨⟨(0, 3), by decide⟩, rfl⟩) 2 0 rfl rfl rfl).some.comp
              (step 1 0 rfl rfl rfl).some⟩
          | 3 => exact step 2 0 rfl rfl rfl
        | 1 =>
          refine mkConn 1 ⟨⟨(1, 2), by decide⟩, rfl⟩ ?_
          rintro ⟨⟨⟨u, w⟩, hne⟩, hu⟩; have hu1 : u = 1 := hu; subst hu1
          match w with
          | 0 => exact ⟨(step (b := ⟨⟨(1, 3), by decide⟩, rfl⟩) 0 0 rfl rfl rfl).some.comp
              (step 2 1 rfl rfl rfl).some⟩
          | 1 => exact (hne rfl).elim
          | 2 => exact ⟨@Quiver.Path.nil _ (C.vertexLink 1).toQuiver _⟩
          | 3 => exact step 0 0 rfl rfl rfl
        | 2 =>
          refine mkConn 2 ⟨⟨(2, 3), by decide⟩, rfl⟩ ?_
          rintro ⟨⟨⟨u, w⟩, hne⟩, hu⟩; have hu2 : u = 2 := hu; subst hu2
          match w with
          | 0 => exact ⟨(step (b := ⟨⟨(2, 1), by decide⟩, rfl⟩) 0 1 rfl rfl rfl).some.comp
              (step 3 1 rfl rfl rfl).some⟩
          | 1 => exact step 0 1 rfl rfl rfl
          | 2 => exact (hne rfl).elim
          | 3 => exact ⟨@Quiver.Path.nil _ (C.vertexLink 2).toQuiver _⟩
        | 3 =>
          refine mkConn 3 ⟨⟨(3, 1), by decide⟩, rfl⟩ ?_
          rintro ⟨⟨⟨u, w⟩, hne⟩, hu⟩; have hu3 : u = 3 := hu; subst hu3
          match w with
          | 0 => exact ⟨(step (b := ⟨⟨(3, 2), by decide⟩, rfl⟩) 0 2 rfl rfl rfl).some.comp
              (step 1 1 rfl rfl rfl).some⟩
          | 1 => exact ⟨@Quiver.Path.nil _ (C.vertexLink 3).toQuiver _⟩
          | 2 => exact step 0 2 rfl rfl rfl
          | 3 => exact (hne rfl).elim
      · let mk (a : Fin 4) (b : Fin 3) : C.Corner := ⟨a, b⟩
        let inv : Γ.E → C.Corner
          | ⟨(1, 2), _⟩ => mk 0 0 | ⟨(2, 3), _⟩ => mk 0 1 | ⟨(3, 1), _⟩ => mk 0 2
          | ⟨(0, 3), _⟩ => mk 1 0 | ⟨(3, 2), _⟩ => mk 1 1 | ⟨(2, 0), _⟩ => mk 1 2
          | ⟨(0, 1), _⟩ => mk 2 0 | ⟨(1, 3), _⟩ => mk 2 1 | ⟨(3, 0), _⟩ => mk 2 2
          | ⟨(0, 2), _⟩ => mk 3 0 | ⟨(2, 1), _⟩ => mk 3 1 | ⟨(1, 0), _⟩ => mk 3 2
          | ⟨(0, 0), h⟩ => (h rfl).elim | ⟨(1, 1), h⟩ => (h rfl).elim
          | ⟨(2, 2), h⟩ => (h rfl).elim | ⟨(3, 3), h⟩ => (h rfl).elim
        have hbij : Function.Bijective C.outgoing := by
          refine Function.bijective_iff_has_inverse.mpr ⟨inv, ?_, ?_⟩
          · rintro ⟨(f : Fin 4), (k : Fin 3)⟩; rw [C.outgoing_def]
            match f, k with
            | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2
            | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 => rfl
          · rintro ⟨⟨(u : Fin 4), (w : Fin 4)⟩, hne⟩; rw [C.outgoing_def]
            match u, w with
            | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact (hne rfl).elim
            | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 2 | 1, 3
            | 2, 0 | 2, 1 | 2, 3 | 3, 0 | 3, 1 | 3, 2 => rfl
        have hsc (d : Γ.E) : C.sideCount d = 1 := by
          rw [C.sideCount_def]; obtain ⟨c, hc⟩ := hbij.2 d
          have _ : Unique {x : C.Corner // C.outgoing x = d} :=
            ⟨⟨⟨c, hc⟩⟩, fun ⟨x, hx⟩ ↦ Subtype.ext (hbij.1 (hx.trans hc.symm))⟩
          exact Nat.card_unique
        rw [C.linkDegree_eq_sideCount_rev_add_sideCount e, hsc, hsc] }

private lemma bijective_outgoing_tetrahedronSphere :
    Function.Bijective tetrahedronSphere.outgoing := by
  let mk (a : Fin 4) (b : Fin 3) : tetrahedronSphere.Corner := ⟨a, b⟩
  let inv : tetrahedronSphere.graph.E → tetrahedronSphere.Corner
    | ⟨(1, 2), _⟩ => mk 0 0 | ⟨(2, 3), _⟩ => mk 0 1 | ⟨(3, 1), _⟩ => mk 0 2
    | ⟨(0, 3), _⟩ => mk 1 0 | ⟨(3, 2), _⟩ => mk 1 1 | ⟨(2, 0), _⟩ => mk 1 2
    | ⟨(0, 1), _⟩ => mk 2 0 | ⟨(1, 3), _⟩ => mk 2 1 | ⟨(3, 0), _⟩ => mk 2 2
    | ⟨(0, 2), _⟩ => mk 3 0 | ⟨(2, 1), _⟩ => mk 3 1 | ⟨(1, 0), _⟩ => mk 3 2
    | ⟨(0, 0), h⟩ => (h rfl).elim | ⟨(1, 1), h⟩ => (h rfl).elim
    | ⟨(2, 2), h⟩ => (h rfl).elim | ⟨(3, 3), h⟩ => (h rfl).elim
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, ?_, ?_⟩
  · rintro ⟨(f : Fin 4), (k : Fin 3)⟩; rw [PolygonalComplex.outgoing_def]
    match f, k with
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2
    | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 => rfl
  · rintro ⟨⟨(u : Fin 4), (w : Fin 4)⟩, hne⟩; rw [PolygonalComplex.outgoing_def]
    match u, w with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact (hne rfl).elim
    | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 2 | 1, 3
    | 2, 0 | 2, 1 | 2, 3 | 3, 0 | 3, 1 | 3, 2 => rfl

/-- The tetrahedral sphere model `tetrahedronSphere` is closed. -/
theorem isClosed_tetrahedronSphere : tetrahedronSphere.IsClosed :=
  isClosed_of_bijective_outgoing bijective_outgoing_tetrahedronSphere

/-- Every face of `tetrahedronSphere` has `3` sides. -/
@[simp, grind =]
theorem sides_tetrahedronSphere (f : tetrahedronSphere.Face) : tetrahedronSphere.sides f = 3 := rfl

/-- The tetrahedral sphere model `tetrahedronSphere` has `4` vertices. -/
@[simp, grind =]
theorem natCard_vert_tetrahedronSphere : Nat.card tetrahedronSphere.graph.V = 4 := Nat.card_fin 4

/-- The tetrahedral sphere model `tetrahedronSphere` has Euler characteristic `2`. -/
@[simp, grind =]
theorem eulerChar_tetrahedronSphere : tetrahedronSphere.eulerChar = 2 := by
  have hE : Nat.card tetrahedronSphere.graph.E = 12 := by
    rw [Nat.card_congr (Equiv.ofBijective _ bijective_outgoing_tetrahedronSphere).symm]
    change Nat.card (Σ _ : Fin 4, Fin 3) = 12
    rw [Nat.card_sigma]; simp
  have hG : Nat.card tetrahedronSphere.graph.GeomEdge = 6 := by
    have := tetrahedronSphere.natCard_dart_eq_two_mul_geomEdge; omega
  have hF : Nat.card tetrahedronSphere.Face = 4 := Nat.card_fin 4
  rw [PolygonalComplex.eulerChar_def, natCard_vert_tetrahedronSphere, hG, hF]; omega

/-- Every pair of distinct vertices in `Fin 4` is joined by a dart of `tetrahedronSphere`. -/
theorem exists_dart_tetrahedronSphere {u v : Fin 4} (hne : u ≠ v) :
    ∃ e : tetrahedronSphere.graph.E,
      tetrahedronSphere.graph.src e = u ∧ tetrahedronSphere.graph.tgt e = v :=
  ⟨⟨(u, v), hne⟩, rfl, rfl⟩

end TriangulatedSpheres

end SurfaceModel

end TauCeti

/-! ### Combinatorial surface embeddings -/

namespace SimpleGraph

section SurfaceEmbeddings

variable {V W : Type*}

/-- A simple graph `G` is *combinatorially embeddable in a closed surface of Euler genus at most
`g`* if its vertices embed injectively into the `1`-skeleton of a closed polygonal surface model
`S` with `2 - χ(S) ≤ g`, all faces of length at least `3`, `|V(S)| ≤ max 3 |V|`, and every edge
of `G` realized by a dart of `S`. -/
def IsSurfaceEmbeddable (G : SimpleGraph V) (g : ℕ) : Prop :=
  ∃ (S : TauCeti.SurfaceModel.{0, 0, 0}) (ι : V ↪ S.graph.V),
    S.IsClosed ∧ (2 : ℤ) - S.eulerChar ≤ g ∧ (∀ f : S.Face, 3 ≤ S.sides f) ∧
    Nat.card S.graph.V ≤ max 3 (Nat.card V) ∧
    ∀ ⦃u v : V⦄, G.Adj u v →
      ∃ e : S.graph.E, S.graph.src e = ι u ∧ S.graph.tgt e = ι v

/-- Definitional expansion of `SimpleGraph.IsSurfaceEmbeddable`. -/
lemma isSurfaceEmbeddable_def (G : SimpleGraph V) (g : ℕ) :
    G.IsSurfaceEmbeddable g =
      ∃ (S : TauCeti.SurfaceModel.{0, 0, 0}) (ι : V ↪ S.graph.V),
        S.IsClosed ∧ (2 : ℤ) - S.eulerChar ≤ g ∧ (∀ f : S.Face, 3 ≤ S.sides f) ∧
        Nat.card S.graph.V ≤ max 3 (Nat.card V) ∧
        ∀ ⦃u v : V⦄, G.Adj u v →
          ∃ e : S.graph.E, S.graph.src e = ι u ∧ S.graph.tgt e = ι v := rfl

/-- Characterization of `SimpleGraph.IsSurfaceEmbeddable` via existence of a closed polygonal
surface model of Euler genus at most `g` realizing all edges of `G`. -/
lemma isSurfaceEmbeddable_iff {G : SimpleGraph V} {g : ℕ} :
    G.IsSurfaceEmbeddable g ↔
      ∃ (S : TauCeti.SurfaceModel.{0, 0, 0}) (ι : V ↪ S.graph.V),
        S.IsClosed ∧ (2 : ℤ) - S.eulerChar ≤ g ∧ (∀ f : S.Face, 3 ≤ S.sides f) ∧
        Nat.card S.graph.V ≤ max 3 (Nat.card V) ∧
        ∀ ⦃u v : V⦄, G.Adj u v →
          ∃ e : S.graph.E, S.graph.src e = ι u ∧ S.graph.tgt e = ι v := Iff.rfl

/-- Every combinatorially surface-embeddable graph has a finite vertex type. -/
theorem IsSurfaceEmbeddable.finite {G : SimpleGraph V} {g : ℕ} (h : G.IsSurfaceEmbeddable g) :
    Finite V :=
  let ⟨_, ι, _⟩ := h; Finite.of_injective ι ι.injective

/-- Monotonicity of `SimpleGraph.IsSurfaceEmbeddable` in the Euler genus bound `g`. -/
theorem IsSurfaceEmbeddable.mono {G : SimpleGraph V} {g₁ g₂ : ℕ} (h : g₁ ≤ g₂)
    (hG : G.IsSurfaceEmbeddable g₁) : G.IsSurfaceEmbeddable g₂ :=
  let ⟨S, ι, hcl, hχ, hs, hV, hadj⟩ := hG
  ⟨S, ι, hcl, hχ.trans (Int.ofNat_le.mpr h), hs, hV, hadj⟩

/-- Spanning-subgraph antitonicity of `SimpleGraph.IsSurfaceEmbeddable`. -/
theorem IsSurfaceEmbeddable.anti {H G : SimpleGraph V} {g : ℕ} (h : H ≤ G)
    (hG : G.IsSurfaceEmbeddable g) : H.IsSurfaceEmbeddable g :=
  let ⟨S, ι, hcl, hχ, hs, hV, hadj⟩ := hG
  ⟨S, ι, hcl, hχ, hs, hV, fun _ _ huv ↦ hadj (h huv)⟩

private lemma Iso.isSurfaceEmbeddable_imp {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {g : ℕ} : G.IsSurfaceEmbeddable g → H.IsSurfaceEmbeddable g := by
  rintro ⟨S, ι, hcl, hχ, hs, hV, hadj⟩
  refine ⟨S, e.symm.toEquiv.toEmbedding.trans ι, hcl, hχ, hs,
    by rwa [Nat.card_congr e.toEquiv.symm], fun _ _ huv ↦ hadj (e.symm.map_adj_iff.mpr huv)⟩

/-- Graph isomorphism invariance of `SimpleGraph.IsSurfaceEmbeddable`. -/
theorem Iso.isSurfaceEmbeddable_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {g : ℕ} : G.IsSurfaceEmbeddable g ↔ H.IsSurfaceEmbeddable g :=
  ⟨e.isSurfaceEmbeddable_imp, e.symm.isSurfaceEmbeddable_imp⟩

private lemma ncard_edgeSet_le_natCard_geomEdge {G : SimpleGraph V}
    {S : TauCeti.SurfaceModel.{0, 0, 0}} (ι : V ↪ S.graph.V)
    (hadj : ∀ ⦃u v : V⦄, G.Adj u v →
      ∃ e : S.graph.E, S.graph.src e = ι u ∧ S.graph.tgt e = ι v) :
    G.edgeSet.ncard ≤ Nat.card S.graph.GeomEdge := by
  classical
  have hex : ∀ x : G.edgeSet, ∃ u v : V, s(u, v) = x.val ∧
      ∃ e : S.graph.E, S.graph.src e = ι u ∧ S.graph.tgt e = ι v := by
    rintro ⟨x, hx⟩; induction x using Sym2.ind with
    | _ u v =>
      obtain ⟨e, hsrc, htgt⟩ := hadj (G.mem_edgeSet.mp hx)
      exact ⟨u, v, rfl, e, hsrc, htgt⟩
  choose u v huv e hsrc htgt using hex
  let φ : G.edgeSet → S.graph.GeomEdge := fun x ↦ S.graph.toGeomEdge (e x)
  have hφ : Function.Injective φ := fun x₁ x₂ heq ↦ by
    apply Subtype.ext; rw [← huv x₁, ← huv x₂]
    rcases S.graph.toGeomEdge_eq_toGeomEdge_iff.mp heq with he | he
    · have hu : u x₂ = u x₁ := ι.injective (by rw [← hsrc x₂, he, hsrc x₁])
      have hv : v x₂ = v x₁ := ι.injective (by rw [← htgt x₂, he, htgt x₁])
      rw [hu, hv]
    · have hu : u x₂ = v x₁ :=
        ι.injective (by rw [← hsrc x₂, he, TauCeti.SerreGraph.src_rev, htgt])
      have hv : v x₂ = u x₁ :=
        ι.injective (by rw [← htgt x₂, he, TauCeti.SerreGraph.tgt_rev, hsrc])
      rw [hu, hv, Sym2.eq_swap]
  rw [← Nat.card_coe_set_eq]; exact Nat.card_le_card_of_injective φ hφ

/-- Euler's linear edge bound for combinatorially surface-embeddable graphs on at least `3`
vertices: `|E(G)| ≤ 3 |V| + 3 g - 6`. -/
theorem IsSurfaceEmbeddable.ncard_edgeSet_le {G : SimpleGraph V} {g : ℕ}
    (h : G.IsSurfaceEmbeddable g) (h3 : 3 ≤ Nat.card V) :
    (G.edgeSet.ncard : ℤ) ≤ 3 * (Nat.card V : ℤ) + 3 * (g : ℤ) - 6 := by
  obtain ⟨S, ι, hcl, hχ, hs, hV, hadj⟩ := h
  have hE := ncard_edgeSet_le_natCard_geomEdge ι hadj
  have hS := hcl.natCard_geomEdge_le_of_forall_three_le_sides hs
  have hV' : Nat.card S.graph.V ≤ Nat.card V := hV.trans (max_le h3 le_rfl)
  omega

/-- Every finite graph on at most `3` vertices embeds in the closed sphere (`g = 0`). -/
theorem isSurfaceEmbeddable_of_card_le_three [Finite V] (G : SimpleGraph V)
    (h3 : Nat.card V ≤ 3) : G.IsSurfaceEmbeddable 0 := by
  let _ : Fintype V := Fintype.ofFinite V
  have h3' : Fintype.card V ≤ 3 := by rwa [← Nat.card_eq_fintype_card]
  let ι : V ↪ TauCeti.SurfaceModel.triangleSphere.graph.V :=
    (Fintype.equivFin V).toEmbedding.trans (Fin.castLEEmb h3')
  refine ⟨TauCeti.SurfaceModel.triangleSphere, ι, TauCeti.SurfaceModel.isClosed_triangleSphere,
    by simp, fun _ ↦ by simp, by simp, fun _ _ hadj ↦
      TauCeti.SurfaceModel.exists_dart_triangleSphere (ι.injective.ne hadj.ne)⟩

/-- The complete graph $K_4$ embeds in the closed sphere (`g = 0`) via `tetrahedronSphere`. -/
theorem isSurfaceEmbeddable_completeGraph_fin4_zero :
    (completeGraph (Fin 4)).IsSurfaceEmbeddable 0 :=
  ⟨TauCeti.SurfaceModel.tetrahedronSphere, Function.Embedding.refl (Fin 4),
    TauCeti.SurfaceModel.isClosed_tetrahedronSphere, by simp, fun _ ↦ by simp, by simp,
    fun _ _ hadj ↦ TauCeti.SurfaceModel.exists_dart_tetrahedronSphere hadj⟩

private lemma two_mul_ncard_edgeSet_top [Finite V] :
    2 * (⊤ : SimpleGraph V).edgeSet.ncard = Nat.card V * (Nat.card V - 1) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hcard : (⊤ : SimpleGraph V).edgeSet.ncard = (Fintype.card V).choose 2 := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_top_eq_card_choose_two]
  rw [hcard, Nat.choose_two_right, Nat.card_eq_fintype_card]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd

/-- Kuratowski obstruction: $K_5$ is not combinatorially embeddable in the closed sphere
(`g = 0`). -/
theorem not_isSurfaceEmbeddable_completeGraph_fin5_zero :
    ¬ (completeGraph (Fin 5)).IsSurfaceEmbeddable 0 := fun h ↦ by
  have hle := h.ncard_edgeSet_le (by simp)
  have hE : 2 * (completeGraph (Fin 5)).edgeSet.ncard = 20 := by
    simpa [Nat.card_fin] using two_mul_ncard_edgeSet_top (V := Fin 5)
  simp only [Nat.card_fin] at hle; omega

/-- Heawood obstruction: $K_8$ is not combinatorially embeddable in any closed surface of Euler
genus at most `2`. -/
theorem not_isSurfaceEmbeddable_completeGraph_fin8_two :
    ¬ (completeGraph (Fin 8)).IsSurfaceEmbeddable 2 := fun h ↦ by
  have hle := h.ncard_edgeSet_le (by simp)
  have hE : 2 * (completeGraph (Fin 8)).edgeSet.ncard = 56 := by
    simpa [Nat.card_fin] using two_mul_ncard_edgeSet_top (V := Fin 8)
  simp only [Nat.card_fin] at hle; omega

end SurfaceEmbeddings

/-! ### $k$-near-embeddings -/

section NearEmbeddings

variable {V W : Type*}

/-- A simple graph `G` is *$k$-nearly embeddable* if `V` is covered by a finite apex set `A` of
size at most `k`, a surface-embedded core `V₀` disjoint from `A`, and `p ≤ k` pairwise disjoint
vortices `W i` (disjoint from `A`) attached along distinct faces `f i` of a closed surface model
`S` of Euler genus at most `k` with `|V(S)| ≤ max 3 |V₀|`, so every edge outside `A` lies in the
`1`-skeleton of `S` or inside a vortex `W i`, and each `G.induce (W i)` admits a width-`≤ k` path
decomposition indexed by the corners of `f i` covering every `u ∈ W i ∩ V₀` at its corner. -/
def IsNearlyEmbeddable (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (A V₀ : Set V) (p : ℕ) (W : Fin p → Set V)
    (S : TauCeti.SurfaceModel.{0, 0, 0}) (ι : V₀ ↪ S.graph.V) (f : Fin p ↪ S.Face),
    A.Finite ∧ A.ncard ≤ k ∧ p ≤ k ∧ Disjoint A V₀ ∧ (∀ i, Disjoint A (W i)) ∧
    Pairwise (fun i j ↦ Disjoint (W i) (W j)) ∧ A ∪ V₀ ∪ (⋃ i, W i) = Set.univ ∧
    S.IsClosed ∧ (2 : ℤ) - S.eulerChar ≤ k ∧ (∀ c : S.Face, 3 ≤ S.sides c) ∧
    Nat.card S.graph.V ≤ max 3 V₀.ncard ∧
    (∀ ⦃u v : V⦄, G.Adj u v → u ∈ A ∨ v ∈ A ∨
      (∃ (hu : u ∈ V₀) (hv : v ∈ V₀) (e : S.graph.E),
        S.graph.src e = ι ⟨u, hu⟩ ∧ S.graph.tgt e = ι ⟨v, hv⟩) ∨
      ∃ i : Fin p, u ∈ W i ∧ v ∈ W i) ∧
    ∀ i : Fin p, ∃ Y : Fin (S.sides (f i)) → Set (W i),
      (G.induce (W i)).IsPathDecompositionOfWidthLe Y k ∧
      (∀ (u : V), u ∈ W i → ∀ (hu₀ : u ∈ V₀),
        ∃ j : Fin (S.sides (f i)), S.cornerVertex ⟨f i, j⟩ = ι ⟨u, hu₀⟩) ∧
      (∀ (j : Fin (S.sides (f i))) (u : V) (hu : u ∈ W i) (hu₀ : u ∈ V₀),
        S.cornerVertex ⟨f i, j⟩ = ι ⟨u, hu₀⟩ → ⟨u, hu⟩ ∈ Y j)

/-- Definitional expansion of `SimpleGraph.IsNearlyEmbeddable`. -/
lemma isNearlyEmbeddable_def (G : SimpleGraph V) (k : ℕ) :
    G.IsNearlyEmbeddable k =
      ∃ (A V₀ : Set V) (p : ℕ) (W : Fin p → Set V)
        (S : TauCeti.SurfaceModel.{0, 0, 0}) (ι : V₀ ↪ S.graph.V) (f : Fin p ↪ S.Face),
        A.Finite ∧ A.ncard ≤ k ∧ p ≤ k ∧ Disjoint A V₀ ∧ (∀ i, Disjoint A (W i)) ∧
        Pairwise (fun i j ↦ Disjoint (W i) (W j)) ∧ A ∪ V₀ ∪ (⋃ i, W i) = Set.univ ∧
        S.IsClosed ∧ (2 : ℤ) - S.eulerChar ≤ k ∧ (∀ c : S.Face, 3 ≤ S.sides c) ∧
        Nat.card S.graph.V ≤ max 3 V₀.ncard ∧
        (∀ ⦃u v : V⦄, G.Adj u v → u ∈ A ∨ v ∈ A ∨
          (∃ (hu : u ∈ V₀) (hv : v ∈ V₀) (e : S.graph.E),
            S.graph.src e = ι ⟨u, hu⟩ ∧ S.graph.tgt e = ι ⟨v, hv⟩) ∨
          ∃ i : Fin p, u ∈ W i ∧ v ∈ W i) ∧
        ∀ i : Fin p, ∃ Y : Fin (S.sides (f i)) → Set (W i),
          (G.induce (W i)).IsPathDecompositionOfWidthLe Y k ∧
          (∀ (u : V), u ∈ W i → ∀ (hu₀ : u ∈ V₀),
            ∃ j : Fin (S.sides (f i)), S.cornerVertex ⟨f i, j⟩ = ι ⟨u, hu₀⟩) ∧
          (∀ (j : Fin (S.sides (f i))) (u : V) (hu : u ∈ W i) (hu₀ : u ∈ V₀),
            S.cornerVertex ⟨f i, j⟩ = ι ⟨u, hu₀⟩ → ⟨u, hu⟩ ∈ Y j) := rfl

/-- Characterization of `SimpleGraph.IsNearlyEmbeddable` via apex vertices, a closed polygonal
surface embedding of Euler genus at most `k`, and at most `k` width-`≤ k` vortices. -/
lemma isNearlyEmbeddable_iff {G : SimpleGraph V} {k : ℕ} :
    G.IsNearlyEmbeddable k ↔
      ∃ (A V₀ : Set V) (p : ℕ) (W : Fin p → Set V)
        (S : TauCeti.SurfaceModel.{0, 0, 0}) (ι : V₀ ↪ S.graph.V) (f : Fin p ↪ S.Face),
        A.Finite ∧ A.ncard ≤ k ∧ p ≤ k ∧ Disjoint A V₀ ∧ (∀ i, Disjoint A (W i)) ∧
        Pairwise (fun i j ↦ Disjoint (W i) (W j)) ∧ A ∪ V₀ ∪ (⋃ i, W i) = Set.univ ∧
        S.IsClosed ∧ (2 : ℤ) - S.eulerChar ≤ k ∧ (∀ c : S.Face, 3 ≤ S.sides c) ∧
        Nat.card S.graph.V ≤ max 3 V₀.ncard ∧
        (∀ ⦃u v : V⦄, G.Adj u v → u ∈ A ∨ v ∈ A ∨
          (∃ (hu : u ∈ V₀) (hv : v ∈ V₀) (e : S.graph.E),
            S.graph.src e = ι ⟨u, hu⟩ ∧ S.graph.tgt e = ι ⟨v, hv⟩) ∨
          ∃ i : Fin p, u ∈ W i ∧ v ∈ W i) ∧
        ∀ i : Fin p, ∃ Y : Fin (S.sides (f i)) → Set (W i),
          (G.induce (W i)).IsPathDecompositionOfWidthLe Y k ∧
          (∀ (u : V), u ∈ W i → ∀ (hu₀ : u ∈ V₀),
            ∃ j : Fin (S.sides (f i)), S.cornerVertex ⟨f i, j⟩ = ι ⟨u, hu₀⟩) ∧
          (∀ (j : Fin (S.sides (f i))) (u : V) (hu : u ∈ W i) (hu₀ : u ∈ V₀),
            S.cornerVertex ⟨f i, j⟩ = ι ⟨u, hu₀⟩ → ⟨u, hu⟩ ∈ Y j) := Iff.rfl

/-- Every $k$-nearly embeddable graph has a finite vertex type. -/
theorem IsNearlyEmbeddable.finite {G : SimpleGraph V} {k : ℕ} (h : G.IsNearlyEmbeddable k) :
    Finite V := by
  obtain ⟨A, V₀, p, W, S, ι, f, hAfin, -, -, -, -, -, hcov, -, -, -, -, -, hvort⟩ := h
  have hV₀fin : V₀.Finite := Set.finite_coe_iff.mp (Finite.of_injective ι ι.injective)
  have hWfin : ∀ i : Fin p, (W i).Finite := fun i ↦ by
    obtain ⟨Y, ⟨hPD, hbags⟩, -, -⟩ := hvort i
    have huniv : (Set.univ : Set (W i)).Finite := by
      rw [← hPD.iUnion_eq_univ]; exact Set.finite_iUnion fun j ↦ (hbags j).1
    exact Set.finite_coe_iff.mp (Set.finite_univ_iff.mp huniv)
  exact Set.finite_univ_iff.mp (hcov ▸ (hAfin.union hV₀fin).union (Set.finite_iUnion hWfin))

/-- Monotonicity of `SimpleGraph.IsNearlyEmbeddable` in the parameter `k`. -/
theorem IsNearlyEmbeddable.mono {G : SimpleGraph V} {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    (h : G.IsNearlyEmbeddable k₁) : G.IsNearlyEmbeddable k₂ := by
  obtain ⟨A, V₀, p, W, S, ι, f, hAfin, hAc, hp, hAV, hAW, hWW, hcov, hcl, hχ, hs, hV,
    hadj, hvort⟩ := h
  refine ⟨A, V₀, p, W, S, ι, f, hAfin, hAc.trans hle, hp.trans hle, hAV, hAW, hWW, hcov, hcl,
    hχ.trans (Int.ofNat_le.mpr hle), hs, hV, hadj, fun i ↦ ?_⟩
  obtain ⟨Y, ⟨hPD, hbags⟩, hbd₁, hbd₂⟩ := hvort i
  exact ⟨Y, ⟨hPD, fun j ↦ ⟨(hbags j).1, (hbags j).2.trans (by omega)⟩⟩,
    hbd₁, hbd₂⟩

/-- Spanning-subgraph antitonicity of `SimpleGraph.IsNearlyEmbeddable`. -/
theorem IsNearlyEmbeddable.anti {H G : SimpleGraph V} {k : ℕ} (hle : H ≤ G)
    (h : G.IsNearlyEmbeddable k) : H.IsNearlyEmbeddable k := by
  obtain ⟨A, V₀, p, W, S, ι, f, hAfin, hAc, hp, hAV, hAW, hWW, hcov, hcl, hχ, hs, hV,
    hadj, hvort⟩ := h
  refine ⟨A, V₀, p, W, S, ι, f, hAfin, hAc, hp, hAV, hAW, hWW, hcov, hcl, hχ, hs, hV,
    fun _ _ huv ↦ hadj (hle huv), fun i ↦ ?_⟩
  obtain ⟨Y, ⟨hPD, hbags⟩, hbd₁, hbd₂⟩ := hvort i
  exact ⟨Y, ⟨hPD.anti (fun _ _ hxy ↦ hle hxy), hbags⟩, hbd₁, hbd₂⟩

private lemma Iso.isNearlyEmbeddable_imp {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {k : ℕ} : G.IsNearlyEmbeddable k → H.IsNearlyEmbeddable k := by
  rintro ⟨A, V₀, p, Wf, S, ι, f, hAfin, hAc, hp, hAV, hAW, hWW, hcov, hcl, hχ, hs, hV,
    hadj, hvort⟩
  have hmem_img {s : Set V} {w : W} (hw : w ∈ e '' s) : e.symm w ∈ s := by
    obtain ⟨v, hv, rfl⟩ := hw; simpa using hv
  let ι' : (e '' V₀ : Set W) ↪ S.graph.V :=
    { toFun := fun w ↦ ι ⟨e.symm w.val, hmem_img w.property⟩
      inj' := fun w₁ w₂ heq ↦
        Subtype.ext (e.symm.injective (congrArg Subtype.val (ι.injective heq))) }
  refine ⟨e '' A, e '' V₀, p, fun i ↦ e '' Wf i, S, ι', f, hAfin.image e,
    (Set.ncard_image_of_injective A e.injective).symm ▸ hAc, hp,
    Set.disjoint_image_of_injective e.injective hAV,
    fun i ↦ Set.disjoint_image_of_injective e.injective (hAW i),
    fun i j hij ↦ Set.disjoint_image_of_injective e.injective (hWW hij), ?_, hcl, hχ, hs,
    by rwa [Set.ncard_image_of_injective V₀ e.injective], ?_, fun i ↦ ?_⟩
  · ext w; simp only [Set.mem_union, Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
    rcases (hcov.symm ▸ trivial : e.symm w ∈ A ∪ V₀ ∪ (⋃ i, Wf i)) with (hm | hm) | hm
    · exact .inl (.inl ⟨e.symm w, hm, e.apply_symm_apply w⟩)
    · exact .inl (.inr ⟨e.symm w, hm, e.apply_symm_apply w⟩)
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hm
      exact .inr ⟨i, e.symm w, hi, e.apply_symm_apply w⟩
  · intro u v huv
    rcases hadj (e.symm.map_adj_iff.mpr huv) with
      huA | hvA | ⟨hu₀, hv₀, d, hsrc, htgt⟩ | ⟨i, hui, hvi⟩
    · exact .inl ⟨e.symm u, huA, e.apply_symm_apply u⟩
    · exact .inr (.inl ⟨e.symm v, hvA, e.apply_symm_apply v⟩)
    · exact .inr (.inr (.inl ⟨⟨e.symm u, hu₀, e.apply_symm_apply u⟩,
        ⟨e.symm v, hv₀, e.apply_symm_apply v⟩, d, hsrc, htgt⟩))
    · exact .inr (.inr (.inr ⟨i, ⟨e.symm u, hui, e.apply_symm_apply u⟩,
        ⟨e.symm v, hvi, e.apply_symm_apply v⟩⟩))
  · obtain ⟨Y, ⟨hPD, hbags⟩, hbd₁, hbd₂⟩ := hvort i
    let ei : Wf i ≃ (e '' Wf i : Set W) :=
      { toFun := fun x ↦ ⟨e x.val, x.val, x.property, rfl⟩
        invFun := fun y ↦ ⟨e.symm y.val, hmem_img y.property⟩
        left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
        right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.val) }
    refine ⟨fun j ↦ ei '' Y j, ⟨⟨hPD.one_le, ?_, ?_, ?_⟩, fun j ↦
      ⟨(hbags j).1.image ei,
        (Set.ncard_image_of_injective _ ei.injective).symm ▸ (hbags j).2⟩⟩,
      fun u hu hu₀ ↦ hbd₁ (e.symm u) (hmem_img hu) (hmem_img hu₀), fun j u hu hu₀ hcor ↦
        ⟨⟨e.symm u, hmem_img hu⟩, hbd₂ j (e.symm u) (hmem_img hu) (hmem_img hu₀) hcor,
          Subtype.ext (e.apply_symm_apply u)⟩⟩
    · ext y; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Set.mem_image]
      obtain ⟨j, hj⟩ := hPD.exists_mem_of_vertex (ei.symm y)
      exact ⟨j, ei.symm y, hj, ei.apply_symm_apply y⟩
    · intro x y hxy
      have hxy' : (G.induce (Wf i)).Adj (ei.symm x) (ei.symm y) := e.symm.map_adj_iff.mpr hxy
      obtain ⟨j, hx, hy⟩ := hPD.exists_bag_of_adj hxy'
      exact ⟨j, ⟨_, hx, ei.apply_symm_apply x⟩, ⟨_, hy, ei.apply_symm_apply y⟩⟩
    · rintro j₁ j₂ j₃ h12 h23 y ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, heq⟩⟩
      exact ⟨x₁, hPD.inter_subset_of_le h12 h23
        ⟨hx₁, ei.injective heq.symm ▸ hx₂⟩, rfl⟩

/-- Graph isomorphism invariance of `SimpleGraph.IsNearlyEmbeddable`. -/
theorem Iso.isNearlyEmbeddable_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {k : ℕ} : G.IsNearlyEmbeddable k ↔ H.IsNearlyEmbeddable k :=
  ⟨e.isNearlyEmbeddable_imp, e.symm.isNearlyEmbeddable_imp⟩

/-- Every graph combinatorially embeddable in a closed surface of Euler genus at most `k` is
`k`-nearly embeddable (with no apices and no vortices). -/
theorem IsSurfaceEmbeddable.isNearlyEmbeddable {G : SimpleGraph V} {k : ℕ}
    (h : G.IsSurfaceEmbeddable k) : G.IsNearlyEmbeddable k := by
  obtain ⟨S, ι, hcl, hχ, hs, hV, hadj⟩ := h
  refine ⟨∅, Set.univ, 0, Fin.elim0, S, (Equiv.Set.univ V).toEmbedding.trans ι,
    ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩, Set.finite_empty, by simp, Nat.zero_le k,
    Set.empty_disjoint _, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, by simp, hcl, hχ, hs,
    by rwa [Set.ncard_univ], fun u v huv ↦ ?_, fun i ↦ Fin.elim0 i⟩
  obtain ⟨e, hsrc, htgt⟩ := hadj huv
  exact .inr (.inr (.inl ⟨trivial, trivial, e, hsrc, htgt⟩))

/-- Every finite graph on at most `k` vertices is `k`-nearly embeddable (by placing all vertices in
the apex set `A`). -/
theorem isNearlyEmbeddable_of_natCard_le [Finite V] (G : SimpleGraph V) {k : ℕ}
    (hk : Nat.card V ≤ k) : G.IsNearlyEmbeddable k :=
  ⟨Set.univ, ∅, 0, Fin.elim0, TauCeti.SurfaceModel.triangleSphere,
    ⟨fun x ↦ x.property.elim, fun x ↦ x.property.elim⟩, ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩,
    Set.finite_univ, by rwa [Set.ncard_univ], Nat.zero_le k, Set.disjoint_empty _,
    fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, by simp,
    TauCeti.SurfaceModel.isClosed_triangleSphere, by simp, fun _ ↦ by simp, by simp,
    fun _ _ _ ↦ .inl trivial, fun i ↦ Fin.elim0 i⟩

/-- At `k = 0`, `0`-near-embeddability coincides with combinatorial embeddability in the closed
sphere (`g = 0`). -/
theorem isNearlyEmbeddable_zero_iff_isSurfaceEmbeddable {G : SimpleGraph V} :
    G.IsNearlyEmbeddable 0 ↔ G.IsSurfaceEmbeddable 0 := by
  refine ⟨fun h ↦ ?_, IsSurfaceEmbeddable.isNearlyEmbeddable⟩
  obtain ⟨A, V₀, p, Wf, S, ι, _, hAfin, hAc, hp, -, -, -, hcov, hcl, hχ, hs, hV,
    hadj, -⟩ := h
  have hA : A = ∅ := (Set.ncard_eq_zero hAfin).mp (Nat.le_zero.mp hAc)
  have hp0 : p = 0 := Nat.le_zero.mp hp; subst hp0
  have hV₀ : V₀ = Set.univ := by simpa [hA] using hcov
  let ι' : V ↪ S.graph.V :=
    ⟨fun v ↦ ι ⟨v, hV₀.symm ▸ trivial⟩,
      fun _ _ heq ↦ congrArg Subtype.val (ι.injective heq)⟩
  refine ⟨S, ι', hcl, hχ, hs, by simpa [hV₀, Set.ncard_univ] using hV, fun u v huv ↦ ?_⟩
  rcases hadj huv with huA | hvA | ⟨_, _, e, hsrc, htgt⟩ | ⟨i, -⟩
  · exact (hA ▸ huA).elim
  · exact (hA ▸ hvA).elim
  · exact ⟨e, hsrc, htgt⟩
  · exact Fin.elim0 i

/-- Complete-graph cardinality bound for `k`-near-embeddings: if `G = ⊤` is `k`-nearly embeddable,
then `Nat.card V ≤ 2 * k ^ 2 + 9 * k + 7`. -/
theorem IsNearlyEmbeddable.natCard_le_of_eq_top {G : SimpleGraph V} {k : ℕ}
    (h : G.IsNearlyEmbeddable k) (htop : G = ⊤) :
    Nat.card V ≤ 2 * k ^ 2 + 9 * k + 7 := by
  classical
  have _ : Finite V := h.finite; let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨A, V₀, p, Wf, S, ι, f, hAfin, hAc, hp, hAV, -, -, hcov, hcl, hχ, hs, hV,
    hadj, hvort⟩ := h
  let Wunion : Set V := ⋃ i : Fin p, Wf i
  let U : Set V := V₀ \ Wunion
  have hWcard : ∀ i : Fin p, (Wf i).ncard ≤ k + 1 := fun i ↦ by
    obtain ⟨Y, hPDW, -, -⟩ := hvort i
    let _ : Fintype (Wf i) := Fintype.ofFinite (Wf i)
    have htw := (hasPathwidthLe_iff.mpr ⟨S.sides (f i), Y, hPDW⟩).hasTreewidthLe
    have hle := htw.card_le_of_isClique (s := (Finset.univ : Finset (Wf i)))
      (fun _ _ _ _ hne ↦ htop ▸ Subtype.coe_ne_coe.mpr hne)
    rwa [Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at hle
  have hWunion_le : Wunion.ncard ≤ k * (k + 1) := by
    have hsub : Wunion.toFinset ⊆ Finset.univ.biUnion fun i : Fin p ↦ (Wf i).toFinset := by
      intro x hx; obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (Set.mem_toFinset.mp hx)
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Set.mem_toFinset.mpr hi⟩
    calc Wunion.ncard = Wunion.toFinset.card := Set.ncard_eq_toFinset_card' Wunion
      _ ≤ (Finset.univ.biUnion fun i : Fin p ↦ (Wf i).toFinset).card := Finset.card_le_card hsub
      _ ≤ ∑ i : Fin p, (Wf i).toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin p, (k + 1) := Finset.sum_le_sum fun i _ ↦ by
          rw [← Set.ncard_eq_toFinset_card']; exact hWcard i
      _ = p * (k + 1) := by simp
      _ ≤ k * (k + 1) := Nat.mul_le_mul_right (k + 1) hp
  have hU_edge :
      (U.ncard : ℤ) * ((U.ncard : ℤ) - 1) ≤ 2 * (Nat.card S.graph.GeomEdge : ℤ) := by
    let ιU : U ↪ S.graph.V :=
      ⟨fun u ↦ ι ⟨u.val, u.property.1⟩, fun _ _ heq ↦
        Subtype.ext (congrArg (Subtype.val : V₀ → V) (ι.injective heq))⟩
    have hadjU : ∀ ⦃u v : U⦄, (⊤ : SimpleGraph U).Adj u v →
        ∃ e : S.graph.E, S.graph.src e = ιU u ∧ S.graph.tgt e = ιU v := fun u v huv ↦ by
      have hGuv : G.Adj u.val v.val := htop ▸ Subtype.coe_ne_coe.mpr huv
      rcases hadj hGuv with huA | hvA | ⟨_, _, e, hsrc, htgt⟩ | ⟨i, hui, -⟩
      · exact (Set.disjoint_left.mp hAV huA u.property.1).elim
      · exact (Set.disjoint_left.mp hAV hvA v.property.1).elim
      · exact ⟨e, hsrc, htgt⟩
      · exact (u.property.2 (Set.mem_iUnion.mpr ⟨i, hui⟩)).elim
    have hE := ncard_edgeSet_le_natCard_geomEdge ιU hadjU
    have htopE := two_mul_ncard_edgeSet_top (V := U)
    rw [Nat.card_coe_set_eq] at htopE
    rcases Nat.eq_zero_or_pos U.ncard with h0 | hpos
    · rw [h0]; simp
    · have hsub : ((U.ncard - 1 : ℕ) : ℤ) = (U.ncard : ℤ) - 1 := Int.ofNat_sub hpos
      have hmul : (U.ncard : ℤ) * ((U.ncard : ℤ) - 1) =
          (2 * (⊤ : SimpleGraph U).edgeSet.ncard : ℕ) := by rw [htopE, Nat.cast_mul, hsub]
      rw [hmul, Nat.cast_mul]; omega
  have hU_le : U.ncard ≤ k ^ 2 + 7 * k + 7 := by
    by_contra hgt
    have hUge : k ^ 2 + 7 * k + 8 ≤ U.ncard := by omega
    have hV₀_ge : 3 ≤ V₀.ncard :=
      (by omega : 3 ≤ U.ncard).trans (Set.ncard_le_ncard Set.sdiff_subset (Set.toFinite V₀))
    have hV₀_le : V₀.ncard ≤ U.ncard + Wunion.ncard :=
      (Set.ncard_le_ncard (fun x hx ↦ by
        by_cases hxw : x ∈ Wunion
        · exact .inr hxw
        · exact .inl ⟨hx, hxw⟩) (Set.toFinite _)).trans (Set.ncard_union_le U Wunion)
    have hS := hcl.natCard_geomEdge_le_of_forall_three_le_sides hs
    have hV' : Nat.card S.graph.V ≤ V₀.ncard := hV.trans (max_le hV₀_ge le_rfl)
    have hUgeZ : (k : ℤ) ^ 2 + 7 * (k : ℤ) + 8 ≤ (U.ncard : ℤ) := by exact_mod_cast hUge
    have hWleZ : (Wunion.ncard : ℤ) ≤ (k : ℤ) * (k + 1) := by exact_mod_cast hWunion_le
    have hV₀Z : (V₀.ncard : ℤ) ≤ (U.ncard : ℤ) + (Wunion.ncard : ℤ) := by
      exact_mod_cast hV₀_le
    have hVZ : (Nat.card S.graph.V : ℤ) ≤ (V₀.ncard : ℤ) := by exact_mod_cast hV'
    nlinarith
  have hcov_sub : (Set.univ : Set V) ⊆ A ∪ U ∪ Wunion := fun x _ ↦ by
    rcases (hcov.symm ▸ trivial : x ∈ A ∪ V₀ ∪ Wunion) with (hxA | hxV₀) | hxW
    · exact .inl (.inl hxA)
    · by_cases hxw : x ∈ Wunion
      · exact .inr hxw
      · exact .inl (.inr ⟨hxV₀, hxw⟩)
    · exact .inr hxW
  have huniv_le : Nat.card V ≤ A.ncard + U.ncard + Wunion.ncard := by
    rw [← Set.ncard_univ]
    exact (Set.ncard_le_ncard hcov_sub (Set.toFinite _)).trans
      ((Set.ncard_union_le (A ∪ U) Wunion).trans
        (Nat.add_le_add_right (Set.ncard_union_le A U) _))
  nlinarith

/-- Complete-graph obstruction to `k`-near-embeddability: $K_{2k^2 + 9k + 8}$ is not `k`-nearly
embeddable. -/
theorem not_isNearlyEmbeddable_completeGraph (k : ℕ) :
    ¬ (completeGraph (Fin (2 * k ^ 2 + 9 * k + 8))).IsNearlyEmbeddable k := fun h ↦ by
  have hle := h.natCard_le_of_eq_top rfl; simp only [Nat.card_fin] at hle; omega

end NearEmbeddings

/-! ### Tree-decomposition minor structure -/

section MinorStructure

variable {V W : Type*}

/-- A simple graph `G` *has `k`-minor structure* if it admits a finite tree decomposition `(T, X)`
of adhesion at most `k` such that every torso `G.torso T X t` is `k`-nearly embeddable. -/
def HasMinorStructure (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (X : Fin n → Set V),
    G.IsTreeDecomposition T X ∧ HasAdhesionLe T X k ∧
    ∀ t : Fin n, (G.torso T X t).IsNearlyEmbeddable k

/-- Definitional expansion of `SimpleGraph.HasMinorStructure`. -/
lemma hasMinorStructure_def (G : SimpleGraph V) (k : ℕ) :
    G.HasMinorStructure k =
      ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (X : Fin n → Set V),
        G.IsTreeDecomposition T X ∧ HasAdhesionLe T X k ∧
        ∀ t : Fin n, (G.torso T X t).IsNearlyEmbeddable k := rfl

/-- Characterization of `SimpleGraph.HasMinorStructure` via existence of a finite tree
decomposition of adhesion at most `k` with `k`-nearly embeddable torsos. -/
lemma hasMinorStructure_iff {G : SimpleGraph V} {k : ℕ} :
    G.HasMinorStructure k ↔
      ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (X : Fin n → Set V),
        G.IsTreeDecomposition T X ∧ HasAdhesionLe T X k ∧
        ∀ t : Fin n, (G.torso T X t).IsNearlyEmbeddable k := Iff.rfl

/-- Every graph admitting a `k`-minor structure has a finite vertex type. -/
theorem HasMinorStructure.finite {G : SimpleGraph V} {k : ℕ} (h : G.HasMinorStructure k) :
    Finite V := by
  obtain ⟨n, T, X, hTD, -, hne⟩ := h
  exact Set.finite_univ_iff.mp
    (hTD.iUnion_eq_univ ▸ Set.finite_iUnion fun t ↦ Set.finite_coe_iff.mp (hne t).finite)

/-- Monotonicity of `SimpleGraph.HasMinorStructure` in the parameter `k`. -/
theorem HasMinorStructure.mono {G : SimpleGraph V} {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    (h : G.HasMinorStructure k₁) : G.HasMinorStructure k₂ :=
  let ⟨n, T, X, hTD, hAdh, hne⟩ := h
  ⟨n, T, X, hTD, hAdh.mono hle, fun t ↦ (hne t).mono hle⟩

/-- Spanning-subgraph antitonicity of `SimpleGraph.HasMinorStructure`. -/
theorem HasMinorStructure.anti {H G : SimpleGraph V} {k : ℕ} (hle : H ≤ G)
    (h : G.HasMinorStructure k) : H.HasMinorStructure k :=
  let ⟨n, T, X, hTD, hAdh, hne⟩ := h
  ⟨n, T, X, hTD.anti hle, hAdh, fun t ↦ (hne t).anti (torso_mono hle T X t)⟩

private lemma Iso.hasMinorStructure_imp {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {k : ℕ} : G.HasMinorStructure k → H.HasMinorStructure k := by
  rintro ⟨n, T, X, hTD, hAdh, hne⟩
  let X' : Fin n → Set W := fun t ↦ e '' X t
  have hmem_img {s : Set V} {w : W} (hw : w ∈ e '' s) : e.symm w ∈ s := by
    obtain ⟨v, hv, rfl⟩ := hw; simpa using hv
  refine ⟨n, T, X', ⟨hTD.isTree, ?_, ?_, ?_⟩, ?_, fun t ↦ ?_⟩
  · ext w; simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true, X']
    obtain ⟨t, ht⟩ := hTD.exists_mem_of_vertex (e.symm w)
    exact ⟨t, e.symm w, ht, e.apply_symm_apply w⟩
  · intro u v huv
    obtain ⟨t, hu, hv⟩ := hTD.exists_bag_of_adj (e.symm.map_adj_iff.mpr huv)
    exact ⟨t, ⟨_, hu, e.apply_symm_apply u⟩, ⟨_, hv, e.apply_symm_apply v⟩⟩
  · intro w
    have hset : {t : Fin n | w ∈ X' t} = {t : Fin n | e.symm w ∈ X t} := by
      ext t; simp only [Set.mem_ofPred_eq, X', Set.mem_image]
      exact ⟨fun ⟨x, hx, hfx⟩ ↦ by rw [← hfx]; simpa using hx,
        fun h ↦ ⟨e.symm w, h, e.apply_symm_apply w⟩⟩
    change (T.induce {t : Fin n | w ∈ X' t}).Preconnected
    rw [hset]; exact hTD.preconnected_fiber (e.symm w)
  · intro s t hst
    have hinter : X' s ∩ X' t = e '' (X s ∩ X t) := (Set.image_inter e.injective).symm
    rw [hinter, Set.ncard_image_of_injective _ e.injective]
    exact ⟨(hAdh hst).1.image e, (hAdh hst).2⟩
  · let et : G.torso T X t ≃g H.torso T X' t :=
      { toFun := fun u ↦ ⟨e u.val, u.val, u.property, rfl⟩
        invFun := fun w ↦ ⟨e.symm w.val, hmem_img w.property⟩
        left_inv := fun u ↦ Subtype.ext (e.symm_apply_apply u.val)
        right_inv := fun w ↦ Subtype.ext (e.apply_symm_apply w.val)
        map_rel_iff' := fun {u v} ↦ by
          simp only [torso_adj_iff, ne_eq, X', Set.mem_image]
          refine and_congr ?_ (or_congr e.map_adj_iff (exists_congr fun s ↦
            and_congr Iff.rfl (and_congr ?_ ?_)))
          · exact ⟨fun h heq ↦ h (Subtype.ext (congrArg e (congrArg Subtype.val heq))),
              fun h heq ↦ h (Subtype.ext (e.injective (congrArg Subtype.val heq)))⟩
          · exact ⟨fun ⟨_, hx, hxe⟩ ↦ e.injective hxe ▸ hx,
              fun hu ↦ ⟨u.val, hu, rfl⟩⟩
          · exact ⟨fun ⟨_, hx, hxe⟩ ↦ e.injective hxe ▸ hx,
              fun hv ↦ ⟨v.val, hv, rfl⟩⟩ }
    exact et.isNearlyEmbeddable_iff.mp (hne t)

/-- Graph isomorphism invariance of `SimpleGraph.HasMinorStructure`. -/
theorem Iso.hasMinorStructure_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {k : ℕ} :
    G.HasMinorStructure k ↔ H.HasMinorStructure k :=
  ⟨e.hasMinorStructure_imp, e.symm.hasMinorStructure_imp⟩

/-- Every `k`-nearly embeddable graph admits a `k`-minor structure via the trivial one-bag tree
decomposition. -/
theorem IsNearlyEmbeddable.hasMinorStructure {G : SimpleGraph V} {k : ℕ}
    (h : G.IsNearlyEmbeddable k) : G.HasMinorStructure k :=
  ⟨1, ⊥, fun _ ↦ Set.univ, G.isTreeDecomposition_trivial, fun _ _ hadj ↦ hadj.elim,
    fun t ↦ Subsingleton.elim t 0 ▸ G.torsoTrivialIso.isNearlyEmbeddable_iff.mpr h⟩

/-- Every graph of treewidth at most `k` admits a `(k + 1)`-minor structure (with all vertices of
each torso placed in the apex set). -/
theorem HasTreewidthLe.hasMinorStructure {G : SimpleGraph V} {k : ℕ} (h : G.HasTreewidthLe k) :
    G.HasMinorStructure (k + 1) := by
  obtain ⟨n, T, X, hTD, hbags⟩ := h
  refine ⟨n, T, X, hTD, fun s t _ ↦
    ⟨(hbags s).1.subset Set.inter_subset_left,
      (Set.ncard_le_ncard Set.inter_subset_left (hbags s).1).trans (hbags s).2⟩, fun t ↦ ?_⟩
  have _ : Finite (X t) := Set.finite_coe_iff.mpr (hbags t).1
  exact isNearlyEmbeddable_of_natCard_le (G.torso T X t)
    (by rw [Nat.card_coe_set_eq]; exact (hbags t).2)

/-- Every finite edgeless graph `⊥` admits a `0`-minor structure (via singleton bags on a path
tree). -/
theorem hasMinorStructure_bot_zero [Finite V] : (⊥ : SimpleGraph V).HasMinorStructure 0 := by
  let _ : Fintype V := Fintype.ofFinite V
  by_cases hne : Nonempty V
  · let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
    let X : Fin (Fintype.card V) → Set V := fun i ↦ {e i}
    refine ⟨Fintype.card V, pathGraph (Fintype.card V), X,
      ⟨isTree_pathGraph.mpr (Fintype.card_pos_iff.mpr hne).ne', ?_,
        fun _ _ hadj ↦ hadj.elim, ?_⟩, ?_, fun t ↦ ?_⟩
    · ext v; simp only [Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_univ, iff_true, X]
      exact ⟨e.symm v, (e.apply_symm_apply v).symm⟩
    · intro v
      have hset : {i : Fin (Fintype.card V) | v ∈ X i} = {e.symm v} := by
        ext i; simp only [Set.mem_ofPred_eq, X, Set.mem_singleton_iff]
        exact ⟨fun h ↦ by rw [h, e.symm_apply_apply], fun h ↦ by rw [h, e.apply_symm_apply]⟩
      change ((pathGraph (Fintype.card V)).induce {i | v ∈ X i}).Preconnected
      rw [hset]; exact Preconnected.of_subsingleton
    · intro s t hst
      have hdisj : X s ∩ X t = ∅ := by
        ext x; simp only [Set.mem_inter_iff, X, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false, not_and]
        rintro rfl hxe; exact hst.ne (e.injective hxe)
      rw [hdisj]; exact ⟨Set.finite_empty, by simp⟩
    · have _ : Finite (X t) := Set.finite_coe_iff.mpr (Set.finite_singleton _)
      exact (isSurfaceEmbeddable_of_card_le_three _ (by
        rw [Nat.card_coe_set_eq, Set.ncard_singleton]; omega)).isNearlyEmbeddable
  · have _ : IsEmpty V := not_nonempty_iff.mp hne
    exact (isSurfaceEmbeddable_of_card_le_three (⊥ : SimpleGraph V) (by simp))
      |>.isNearlyEmbeddable.hasMinorStructure

/-- The complete graph $K_4$ admits a `0`-minor structure. -/
theorem hasMinorStructure_completeGraph_fin4_zero :
    (completeGraph (Fin 4)).HasMinorStructure 0 :=
  isSurfaceEmbeddable_completeGraph_fin4_zero.isNearlyEmbeddable.hasMinorStructure

/-- The complete graph $K_5$ does not admit a `0`-minor structure. -/
theorem not_hasMinorStructure_completeGraph_fin5_zero :
    ¬ (completeGraph (Fin 5)).HasMinorStructure 0 := by
  rintro ⟨n, T, X, hTD, -, hne⟩
  obtain ⟨t, hXt, htop⟩ := hTD.exists_bag_torso_eq_top_of_eq_top rfl
  let iso : (completeGraph (Fin 5)).torso T X t ≃g completeGraph (Fin 5) :=
    { toFun := Subtype.val, invFun := fun v ↦ ⟨v, hXt.symm ▸ trivial⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {u v} ↦ by rw [htop]; simp [Subtype.ext_iff] }
  exact not_isSurfaceEmbeddable_completeGraph_fin5_zero
    (iso.isSurfaceEmbeddable_iff.mp (isNearlyEmbeddable_zero_iff_isSurfaceEmbeddable.mp (hne t)))

/-- Complete-graph obstruction to `k`-minor structure: $K_{2k^2 + 9k + 8}$ does not admit a
`k`-minor structure. -/
theorem not_hasMinorStructure_completeGraph (k : ℕ) :
    ¬ (completeGraph (Fin (2 * k ^ 2 + 9 * k + 8))).HasMinorStructure k := by
  rintro ⟨n, T, X, hTD, -, hne⟩
  obtain ⟨t, hXt, htop⟩ := hTD.exists_bag_torso_eq_top_of_eq_top rfl
  have hle := (hne t).natCard_le_of_eq_top htop
  rw [Nat.card_coe_set_eq, hXt, Set.ncard_univ, Nat.card_fin] at hle; omega

/-- No graph on an infinite vertex type admits a `k`-minor structure. -/
theorem not_hasMinorStructure_of_infinite [Infinite V] (G : SimpleGraph V) (k : ℕ) :
    ¬ G.HasMinorStructure k := fun h ↦ by
  have _ : Finite V := h.finite; exact not_finite V

end MinorStructure

end SimpleGraph
