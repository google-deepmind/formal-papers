module

public import PaperLib.GroupTheory.BassSerre.Axis
public import PaperLib.GroupTheory.BassSerre.SubgroupTheorem

import TauCeti.GroupTheory.GTree.FixedPoint

/-!
# Convex `G`-Subtrees, the Minimal Subtree, and Cocompactness

Induced Serre subgraphs on vertex subsets, isometric induced convex `G`-subtrees, quotient trees
on normal-subgroup fixed-point subtrees, the hyperbolic core (axis union) and uniqueness of the
minimal `G`-invariant subtree, cocompactness of minimal `G`-trees under finite generation, and
nontrivial positive and negative witnesses (`TauCeti.GTree.line` and `TauCeti.GTree.combLine`).

## Main declarations

* `TauCeti.SerreGraph.inducedSubgraph`, `TauCeti.SerreGraph.inducedInclusion`,
  `TauCeti.SerreGraph.exists_inducedSubgraph_path`,
  `TauCeti.SerreGraph.IsTree.inducedSubgraph`, `TauCeti.SerreGraph.IsTree.dist_inducedSubgraph`,
  `TauCeti.SerreGraph.IsTree.isConvex_inducedSubgraph_iff`.
* `TauCeti.GTree.convexSubtree`, `TauCeti.GTree.convexSubtreeInclusion`,
  `TauCeti.GTree.convexSubtree_dist`, `TauCeti.GTree.convexSubtree_translationLength`,
  `TauCeti.GTree.convexSubtree_isElliptic_iff`, `TauCeti.GTree.convexSubtree_isHyperbolic_iff`,
  `TauCeti.GTree.convexSubtree_minSet`, `TauCeti.GTree.fixedPointsSubtree`,
  `TauCeti.GTree.fixedPointsQuotientTree`.
* `TauCeti.GTree.hyperbolicCore`, `TauCeti.GTree.smul_mem_hyperbolicCore`,
  `TauCeti.GTree.isConvex_hyperbolicCore`, `TauCeti.GTree.exists_isHyperbolic_of_fg`,
  `TauCeti.GTree.hyperbolicCore_subset_of_invariant_convex`,
  `TauCeti.GTree.hyperbolicCore_eq_sInter`, `PaperLib.GroupTheory.BassSerre.minimalSubtree`,
  `TauCeti.GTree.minimalSubtree_isMinimal`, `TauCeti.GTree.isMinimal_iff_hyperbolicCore_eq_univ`.
* `TauCeti.GTree.IsMinimal.finite_quotientGraph_V`,
  `TauCeti.GTree.IsMinimal.finite_quotientGraph_E`,
  `TauCeti.GTree.IsMinimal.finite_quotientGraph_geomEdge`.
* `TauCeti.GTree.exists_nontrivial_minimal_and_finite_quotientGraph`,
  `TauCeti.GTree.combSerreGraph`, `TauCeti.GTree.combLine`,
  `TauCeti.GTree.combLine_hyperbolicCore_ne_univ_and_not_isMinimal`.
-/

public section

universe u v w

namespace TauCeti

namespace SerreGraph
section InducedSubgraph
variable (Γ : SerreGraph.{u, v}) (S : Set Γ.V)

/-- Induced Serre subgraph on `S ⊆ Γ.V`, keeping darts whose source and target both lie in `S`. -/
@[expose] def inducedSubgraph : SerreGraph.{u, v} where
  V := ↥S
  E := {e : Γ.E // Γ.src e ∈ S ∧ Γ.tgt e ∈ S}
  src e := ⟨Γ.src e.val, e.property.1⟩
  rev e := ⟨Γ.rev e.val, by rw [Γ.src_rev, Γ.tgt_rev]; exact ⟨e.property.2, e.property.1⟩⟩
  rev_rev e := Subtype.ext (Γ.rev_rev e.val)
  rev_ne e he := Γ.rev_ne e.val (congrArg Subtype.val he)

/-- Definitional unfolding of `TauCeti.SerreGraph.inducedSubgraph`. -/
theorem inducedSubgraph_def : Γ.inducedSubgraph S =
    ⟨↥S, {e : Γ.E // Γ.src e ∈ S ∧ Γ.tgt e ∈ S}, fun e ↦ ⟨Γ.src e.val, e.property.1⟩,
      fun e ↦ ⟨Γ.rev e.val, by rw [Γ.src_rev, Γ.tgt_rev]; exact ⟨e.property.2, e.property.1⟩⟩,
      fun e ↦ Subtype.ext (Γ.rev_rev e.val),
      fun e he ↦ Γ.rev_ne e.val (congrArg Subtype.val he)⟩ := (rfl)

/-- The underlying vertex of the source of a dart in `Γ.inducedSubgraph S` is `Γ.src e.1`. -/
@[simp, grind =] theorem inducedSubgraph_src_val (e : (Γ.inducedSubgraph S).E) :
    ((Γ.inducedSubgraph S).src e).val = Γ.src e.val := (rfl)

/-- The underlying dart of the reversal of a dart in `Γ.inducedSubgraph S` is `Γ.rev e.1`. -/
@[simp, grind =] theorem inducedSubgraph_rev_val (e : (Γ.inducedSubgraph S).E) :
    ((Γ.inducedSubgraph S).rev e).val = Γ.rev e.val := (rfl)

/-- The underlying vertex of the target of a dart in `Γ.inducedSubgraph S` is `Γ.tgt e.1`. -/
@[simp, grind =] theorem inducedSubgraph_tgt_val (e : (Γ.inducedSubgraph S).E) :
    ((Γ.inducedSubgraph S).tgt e).val = Γ.tgt e.val := by
  rw [(Γ.inducedSubgraph S).tgt_def, Γ.tgt_def]; rfl

/-- Canonical inclusion morphism `(Γ.inducedSubgraph S).Hom Γ`. -/
@[expose] def inducedInclusion : (Γ.inducedSubgraph S).Hom Γ :=
  ⟨Subtype.val, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Definitional unfolding of `TauCeti.SerreGraph.inducedInclusion`. -/
theorem inducedInclusion_def : Γ.inducedInclusion S =
    ⟨Subtype.val, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩ := (rfl)

/-- The vertex map of `Γ.inducedInclusion S` is the subtype coercion `Subtype.val`. -/
@[simp, grind =] theorem inducedInclusion_mapV (v : (Γ.inducedSubgraph S).V) :
    (Γ.inducedInclusion S).mapV v = v.val := (rfl)

/-- The dart map of `Γ.inducedInclusion S` is the subtype coercion `Subtype.val`. -/
@[simp, grind =] theorem inducedInclusion_mapE (e : (Γ.inducedSubgraph S).E) :
    (Γ.inducedInclusion S).mapE e = e.val := (rfl)

variable {Γ S}

/-- Every path in `Γ` between vertices of `S` whose darts have both endpoints in `S` lifts along
`Γ.inducedInclusion S` to a path in `Γ.inducedSubgraph S`. -/
theorem exists_inducedSubgraph_path {a b : Γ.V} (p : Γ.Path a b)
    (hp : ∀ e ∈ Path.darts Γ p, Γ.src e ∈ S ∧ Γ.tgt e ∈ S) (ha : a ∈ S) (hb : b ∈ S) :
    ∃ q : (Γ.inducedSubgraph S).Path ⟨a, ha⟩ ⟨b, hb⟩,
      (Γ.inducedInclusion S).toPrefunctor.mapPath q = p := by
  induction p with
  | nil => exact ⟨.nil, rfl⟩
  | @cons b c p e ih =>
    have he : Γ.src e.val ∈ S ∧ Γ.tgt e.val ∈ S := hp e.val (by simp)
    have hbS : b ∈ S := e.property.1 ▸ he.1
    obtain ⟨q, hq⟩ := ih (fun f hf ↦ hp f (by simp [hf])) hbS
    let f : @Quiver.Hom (Γ.inducedSubgraph S).V (Γ.inducedSubgraph S).toQuiver
        ⟨b, hbS⟩ ⟨c, hb⟩ :=
      ⟨⟨e.val, he⟩, Subtype.ext e.property.1,
        Subtype.ext ((Γ.inducedSubgraph_tgt_val S ⟨e.val, he⟩).trans e.property.2)⟩
    exact ⟨q.cons f, congrArg (fun t ↦ t.cons e) hq⟩

/-- `Γ.inducedInclusion S` preserves and reflects reduced paths. -/
@[simp, grind =] theorem isReduced_inducedInclusion_mapPath_iff {u v : (Γ.inducedSubgraph S).V}
    (q : (Γ.inducedSubgraph S).Path u v) :
    Path.IsReduced Γ ((Γ.inducedInclusion S).toPrefunctor.mapPath q) ↔
      Path.IsReduced (Γ.inducedSubgraph S) q :=
  Hom.isReduced_mapPath_iff _ (Γ.inducedInclusion S) (fun _ _ _ h ↦ Subtype.val_injective h) q

private theorem lift_reducedPath_inducedSubgraph (hT : Γ.IsTree) (hS_conv : Γ.IsConvex S)
    (u v : (Γ.inducedSubgraph S).V) :
    ∃ q : (Γ.inducedSubgraph S).Path u v,
      (Γ.inducedInclusion S).toPrefunctor.mapPath q = hT.reducedPath u.val v.val ∧
        Path.IsReduced (Γ.inducedSubgraph S) q := by
  obtain ⟨q, hq⟩ := exists_inducedSubgraph_path (hT.reducedPath u.val v.val)
    (fun e he ↦ ⟨isConvex_iff.mp hS_conv u.val u.property v.val v.property _
        (hT.reducedPath_isReduced u.val v.val) e he,
      hS_conv.tgt_mem u.property v.property
          (hT.reducedPath_isReduced u.val v.val) he⟩) u.property v.property
  exact ⟨q, hq,
    (isReduced_inducedInclusion_mapPath_iff q).mp (hq ▸ hT.reducedPath_isReduced u.val v.val)⟩

/-- In a Serre tree `Γ`, the induced subgraph on any nonempty convex vertex set `S` is a Serre
tree. -/
theorem IsTree.inducedSubgraph (hT : Γ.IsTree) (hS_ne : S.Nonempty) (hS_conv : Γ.IsConvex S) :
    (Γ.inducedSubgraph S).IsTree := by
  refine (isTree_iff _).mpr ⟨(connected_iff _).mpr ⟨⟨⟨hS_ne.some, hS_ne.some_mem⟩⟩,
    (preconnected_iff _).mpr fun u v ↦ ⟨(lift_reducedPath_inducedSubgraph hT hS_conv u v).choose⟩⟩,
    (isAcyclic_iff _).mpr fun u p hp ↦ ?_⟩
  have hmap := hT.eq_nil_of_isReduced Γ _ ((isReduced_inducedInclusion_mapPath_iff p).mpr hp)
  cases p with
  | nil => rfl
  | cons _ _ => cases hmap

/-- Isometric vertex inclusion of an induced nonempty convex subtree of a Serre tree. -/
@[simp, grind =] theorem IsTree.dist_inducedSubgraph (hT : Γ.IsTree) (hS_ne : S.Nonempty)
    (hS_conv : Γ.IsConvex S) (u v : (Γ.inducedSubgraph S).V) :
    (Γ.inducedSubgraph S).dist u v = Γ.dist u.val v.val := by
  obtain ⟨q, hq, hq_red⟩ := lift_reducedPath_inducedSubgraph hT hS_conv u v
  have hlen : q.length = (hT.reducedPath u.val v.val).length :=
    (Prefunctor.length_mapPath (Γ.inducedInclusion S).toPrefunctor q).symm.trans
      (congrArg Quiver.Path.length hq)
  exact ((hT.inducedSubgraph hS_ne hS_conv).isAcyclic.dist_eq_length hq_red).trans
    (hlen.trans (hT.length_reducedPath_eq_dist u.val v.val))

/-- For a convex vertex set `S` in a Serre tree `Γ`, a subset `U ⊆ S` is convex in
`Γ.inducedSubgraph S` if and only if its ambient image `Subtype.val '' U` is convex in `Γ`. -/
theorem IsTree.isConvex_inducedSubgraph_iff (hT : Γ.IsTree) (hS_conv : Γ.IsConvex S)
    (U : Set (Γ.inducedSubgraph S).V) :
    (Γ.inducedSubgraph S).IsConvex U ↔ Γ.IsConvex (Subtype.val '' U) := by
  simp only [isConvex_iff]
  refine ⟨fun hU a ha b hb p hp e he ↦ ?_, fun hU u hu v hv q hq e he ↦ ?_⟩
  · rcases ha with ⟨u, hu, rfl⟩; rcases hb with ⟨v, hv, rfl⟩
    obtain ⟨q, hq, hq_red⟩ := lift_reducedPath_inducedSubgraph hT hS_conv u v
    obtain rfl := hT.eq_reducedPath_of_isReduced hp
    have hd : Path.darts Γ (hT.reducedPath u.val v.val) =
        (Path.darts (Γ.inducedSubgraph S) q).map (Γ.inducedInclusion S).mapE :=
      (congrArg (Path.darts Γ) hq.symm).trans (Hom.darts_mapPath _ (Γ.inducedInclusion S) q)
    rw [hd, List.mem_map] at he
    obtain ⟨f, hf, rfl⟩ := he
    exact ⟨(Γ.inducedSubgraph S).src f, hU u hu v hv q hq_red f hf, rfl⟩
  · have hm : e.val ∈ Path.darts Γ ((Γ.inducedInclusion S).toPrefunctor.mapPath q) := by
      rw [Hom.darts_mapPath]; exact List.mem_map_of_mem he
    obtain ⟨w, hw, hw_eq⟩ := hU u.val ⟨u, hu, rfl⟩ v.val ⟨v, hv, rfl⟩ _
      ((isReduced_inducedInclusion_mapPath_iff q).mpr hq) e.val hm
    exact (show w = (Γ.inducedSubgraph S).src e from Subtype.ext hw_eq) ▸ hw

end InducedSubgraph
end SerreGraph

namespace GTree
open SerreGraph _root_.MulAction
open scoped Pointwise

/-! ### Induced convex `G`-subtrees and normal-subgroup fixed-point quotient trees -/

section ConvexSubtree
variable {G : Type w} [Group G] (T : GTree.{u, v} G) {S : Set T.V}

/-- Restricted automorphism homomorphism `G →* (T.toSerreGraph.inducedSubgraph S).Aut` on a
`G`-invariant vertex subset `S ⊆ T.V`. -/
@[expose] def inducedSubgraphAction (hS_inv : ∀ g : G, ∀ v ∈ S, g • v ∈ S) :
    G →* (T.toSerreGraph.inducedSubgraph S).Aut where
  toFun g :=
    { equivV := ⟨fun v ↦ ⟨g • v.val, hS_inv g v.val v.property⟩, fun v ↦ ⟨g⁻¹ • v.val, hS_inv g⁻¹
        v.val v.property⟩,
        fun v ↦ Subtype.ext (inv_smul_smul g v.val), fun v ↦ Subtype.ext (smul_inv_smul g v.val)⟩
      equivE := ⟨fun e ↦ ⟨g • e.val,
          by rw [T.src_smul, T.tgt_smul]; exact ⟨hS_inv g _ e.property.1, hS_inv g _ e.property.2⟩⟩,
        fun e ↦ ⟨g⁻¹ • e.val,
          by rw [T.src_smul, T.tgt_smul]; exact ⟨hS_inv g⁻¹ _ e.property.1, hS_inv g⁻¹ _
              e.property.2⟩⟩,
        fun e ↦ Subtype.ext (inv_smul_smul g e.val), fun e ↦ Subtype.ext (smul_inv_smul g e.val)⟩
      map_src := fun e ↦ Subtype.ext (T.src_smul g e.val)
      map_rev := fun e ↦ Subtype.ext (T.rev_smul g e.val).symm }
  map_one' := Iso.ext (fun v ↦ Subtype.ext (one_smul G v.val))
    (fun e ↦ Subtype.ext (one_smul G e.val))
  map_mul' g₁ g₂ := Iso.ext (fun v ↦ Subtype.ext (mul_smul g₁ g₂ v.val))
    (fun e ↦ Subtype.ext (mul_smul g₁ g₂ e.val))

/-- Induced convex `G`-subtree `T|_S` on a nonempty `G`-invariant convex subset `S ⊆ T.V`. -/
@[expose] def convexSubtree (hS_ne : S.Nonempty) (hS_conv : T.IsConvex S)
    (hS_inv : ∀ g : G, ∀ v ∈ S, g • v ∈ S) : GTree.{u, v} G where
  toSerreGraph := T.toSerreGraph.inducedSubgraph S
  isTree := T.isTree.inducedSubgraph hS_ne hS_conv
  action := T.inducedSubgraphAction hS_inv
  action_smul_ne_rev g e he := T.smul_ne_rev g e.val (congrArg Subtype.val he)

/-- Definitional unfolding of `TauCeti.GTree.convexSubtree`. -/
theorem convexSubtree_def (hS_ne : S.Nonempty) (hS_conv : T.IsConvex S)
    (hS_inv : ∀ g : G, ∀ v ∈ S, g • v ∈ S) :
    T.convexSubtree hS_ne hS_conv hS_inv =
      ⟨T.toSerreGraph.inducedSubgraph S, T.isTree.inducedSubgraph hS_ne hS_conv,
        T.inducedSubgraphAction hS_inv,
        fun g e he ↦ T.smul_ne_rev g e.val (congrArg Subtype.val he)⟩ := (rfl)

/-- The underlying Serre graph of `T.convexSubtree` is `T.toSerreGraph.inducedSubgraph S`. -/
@[simp, grind =] theorem convexSubtree_toSerreGraph (hS_ne : S.Nonempty) (hS_conv : T.IsConvex S)
    (hS_inv : ∀ g : G, ∀ v ∈ S, g • v ∈ S) :
    (T.convexSubtree hS_ne hS_conv hS_inv).toSerreGraph =
      T.toSerreGraph.inducedSubgraph S := (rfl)

/-- The `G`-action on vertices of `T.convexSubtree` is the restriction of the action on `T.V`. -/
@[simp, grind =] theorem convexSubtree_smul_vertex (hS_ne : S.Nonempty) (hS_conv : T.IsConvex S)
    (hS_inv : ∀ g : G, ∀ v ∈ S, g • v ∈ S) (g : G)
    (v : (T.convexSubtree hS_ne hS_conv hS_inv).V) :
    g • v = ⟨g • v.val, hS_inv g v.val v.property⟩ := (rfl)

/-- The `G`-action on darts of `T.convexSubtree` is the restriction of the action on `T.E`. -/
@[simp, grind =] theorem convexSubtree_smul_dart (hS_ne : S.Nonempty) (hS_conv : T.IsConvex S)
    (hS_inv : ∀ g : G, ∀ v ∈ S, g • v ∈ S) (g : G)
    (e : (T.convexSubtree hS_ne hS_conv hS_inv).E) :
    g • e = ⟨g • e.val,
      by rw [T.src_smul, T.tgt_smul]; exact ⟨hS_inv g _ e.property.1, hS_inv g _ e.property.2⟩⟩ :=
          (rfl)

/-- Canonical inclusion Serre-graph morphism from `T.convexSubtree` into `T.toSerreGraph`. -/
@[expose] def convexSubtreeInclusion (hS_ne : S.Nonempty) (hS_conv : T.IsConvex S)
    (hS_inv : ∀ g : G, ∀ v ∈ S, g • v ∈ S) :
    (T.convexSubtree hS_ne hS_conv hS_inv).toSerreGraph.Hom T.toSerreGraph :=
  T.toSerreGraph.inducedInclusion S

/-- Definitional unfolding of `TauCeti.GTree.convexSubtreeInclusion`. -/
theorem convexSubtreeInclusion_def (hS_ne : S.Nonempty) (hS_conv : T.IsConvex S)
    (hS_inv : ∀ g : G, ∀ v ∈ S, g • v ∈ S) :
    T.convexSubtreeInclusion hS_ne hS_conv hS_inv = T.toSerreGraph.inducedInclusion S := (rfl)

/-- The vertex map of `T.convexSubtreeInclusion` is the subtype coercion `Subtype.val`. -/
@[simp, grind =] theorem convexSubtreeInclusion_mapV (hS_ne : S.Nonempty) (hS_conv : T.IsConvex S)
    (hS_inv : ∀ g : G, ∀ v ∈ S, g • v ∈ S) (v : (T.convexSubtree hS_ne hS_conv hS_inv).V) :
    (T.convexSubtreeInclusion hS_ne hS_conv hS_inv).mapV v = v.val := (rfl)

/-- The dart map of `T.convexSubtreeInclusion` is the subtype coercion `Subtype.val`. -/
@[simp, grind =] theorem convexSubtreeInclusion_mapE (hS_ne : S.Nonempty) (hS_conv : T.IsConvex S)
    (hS_inv : ∀ g : G, ∀ v ∈ S, g • v ∈ S) (e : (T.convexSubtree hS_ne hS_conv hS_inv).E) :
    (T.convexSubtreeInclusion hS_ne hS_conv hS_inv).mapE e = e.val := (rfl)

/-- Isometric vertex inclusion of an induced convex `G`-subtree. -/
@[simp, grind =] theorem convexSubtree_dist (hS_ne : S.Nonempty) (hS_conv : T.IsConvex S)
    (hS_inv : ∀ g : G, ∀ v ∈ S, g • v ∈ S) (u v : (T.convexSubtree hS_ne hS_conv hS_inv).V) :
    SerreGraph.dist (T.convexSubtree hS_ne hS_conv hS_inv).toSerreGraph u v = T.dist u.val v.val :=
  T.isTree.dist_inducedSubgraph hS_ne hS_conv u v

private theorem projMinSet_mem_of_convex_invariant (hS_conv : T.IsConvex S)
    (hS_inv : ∀ g : G, ∀ v ∈ S, g • v ∈ S) (g : G) {s₀ : T.V} (hs₀ : s₀ ∈ S) :
    T.projMinSet g s₀ ∈ S := by
  rcases (Path.mem_vertexSet_iff _ _).mp (T.projMinSet_mem_vertexSet_reducedPath g s₀) with
    hp | ⟨e, he, hp⟩
  · exact hp.symm ▸ hs₀
  · exact hp ▸ hS_conv.tgt_mem hs₀ (hS_inv g s₀ hs₀) (T.isTree.reducedPath_isReduced _ _) he

/-- Every induced convex `G`-subtree preserves translation lengths of group elements. -/
@[simp, grind =] theorem convexSubtree_translationLength (hS_ne : S.Nonempty)
    (hS_conv : T.IsConvex S) (hS_inv : ∀ g : G, ∀ v ∈ S, g • v ∈ S) (g : G) :
    (T.convexSubtree hS_ne hS_conv hS_inv).translationLength g = T.translationLength g := by
  refine le_antisymm ?_ ?_
  · let p : (T.convexSubtree hS_ne hS_conv hS_inv).V :=
      ⟨T.projMinSet g hS_ne.some,
        T.projMinSet_mem_of_convex_invariant hS_conv hS_inv g hS_ne.some_mem⟩
    refine ((T.convexSubtree hS_ne hS_conv hS_inv).translationLength_le g p).trans (le_of_eq ?_)
    rw [T.convexSubtree_dist hS_ne hS_conv hS_inv, T.convexSubtree_smul_vertex]
    exact T.dist_projMinSet_smul g hS_ne.some
  · obtain ⟨u, hu⟩ := (T.convexSubtree hS_ne hS_conv hS_inv).exists_dist_eq_translationLength g
    rw [← hu, T.convexSubtree_dist hS_ne hS_conv hS_inv, T.convexSubtree_smul_vertex]
    exact T.translationLength_le g u.val

/-- An element is elliptic on `T.convexSubtree` if and only if it is elliptic on `T`. -/
@[simp, grind =] theorem convexSubtree_isElliptic_iff (hS_ne : S.Nonempty)
    (hS_conv : T.IsConvex S) (hS_inv : ∀ g : G, ∀ v ∈ S, g • v ∈ S) (g : G) :
    (T.convexSubtree hS_ne hS_conv hS_inv).IsElliptic g ↔ T.IsElliptic g := by
  rw [← translationLength_eq_zero_iff, ← translationLength_eq_zero_iff,
    convexSubtree_translationLength]

/-- An element is hyperbolic on `T.convexSubtree` if and only if it is hyperbolic on `T`. -/
@[simp, grind =] theorem convexSubtree_isHyperbolic_iff (hS_ne : S.Nonempty)
    (hS_conv : T.IsConvex S) (hS_inv : ∀ g : G, ∀ v ∈ S, g • v ∈ S) (g : G) :
    (T.convexSubtree hS_ne hS_conv hS_inv).IsHyperbolic g ↔ T.IsHyperbolic g := by
  rw [← translationLength_pos_iff, ← translationLength_pos_iff, convexSubtree_translationLength]

/-- The minimal displacement set of `g` on `T.convexSubtree` is `{v ∈ S | v ∈ T.minSet g}`. -/
@[simp, grind =] theorem convexSubtree_minSet (hS_ne : S.Nonempty) (hS_conv : T.IsConvex S)
    (hS_inv : ∀ g : G, ∀ v ∈ S, g • v ∈ S) (g : G) :
    (T.convexSubtree hS_ne hS_conv hS_inv).minSet g = {v : ↥S | v.val ∈ T.minSet g} := by
  ext v
  rw [mem_minSet_iff, T.convexSubtree_dist hS_ne hS_conv hS_inv, T.convexSubtree_smul_vertex,
    T.convexSubtree_translationLength]
  exact mem_minSet_iff.symm

end ConvexSubtree

section FixedPointsQuotientTree
variable {G : Type w} [Group G] (T : GTree.{u, v} G) (N : Subgroup G) [N.Normal]

/-- For a normal subgroup `N ⊴ G`, the fixed-point vertex set `MulAction.fixedPoints N T.V` is
`G`-invariant. -/
theorem smul_mem_fixedPoints_normal (g : G) {v : T.V} (hv : v ∈ fixedPoints N T.V) :
    g • v ∈ fixedPoints N T.V := by
  rw [mem_fixedPoints] at hv ⊢
  intro n
  have hconj : g⁻¹ * (n : G) * g ∈ N := Subgroup.Normal.conj_mem' ‹_› n.val n.property g
  have hfix : (⟨g⁻¹ * (n : G) * g, hconj⟩ : N) • v = v := hv ⟨g⁻¹ * (n : G) * g, hconj⟩
  calc n • (g • v) = (n : G) • (g • v) := rfl
    _ = g • ((g⁻¹ * (n : G) * g) • v) := by simp [mul_smul]
    _ = g • v := congrArg (g • ·) hfix

/-- Induced `G`-subtree on the nonempty fixed-point set of a normal subgroup `N ⊴ G`. -/
@[expose] def fixedPointsSubtree (hN : (fixedPoints N T.V).Nonempty) : GTree.{u, v} G :=
  T.convexSubtree hN (T.isConvex_fixedPoints N) (fun g _ hv ↦ T.smul_mem_fixedPoints_normal N g hv)

/-- Every normal subgroup `N ⊴ G` acts trivially on the vertices and darts of
`T.fixedPointsSubtree N hN`. -/
theorem normal_le_ker_fixedPointsSubtree_action (hN : (fixedPoints N T.V).Nonempty) :
    N ≤ (T.fixedPointsSubtree N hN).action.ker := by
  intro n hn
  rw [MonoidHom.mem_ker]
  refine Iso.ext (fun v ↦ Subtype.ext (v.property ⟨n, hn⟩)) (fun e ↦ Subtype.ext ?_)
  exact Aut.smul_eq_of_mem_darts T.isTree.isAcyclic (T.action n) (e.property.1 ⟨n, hn⟩)
      (e.property.2 ⟨n, hn⟩)
    (Path.isReduced_toPath _ (T.dart e.val)) (by simp)

/-- When `N ⊴ G` has a nonempty fixed-point set on `T`, the action of `G` on the fixed-point
subtree descends via `QuotientGroup.lift` to a `(G ⧸ N)`-tree. -/
@[expose] def fixedPointsQuotientTree (hN : (fixedPoints N T.V).Nonempty) :
    GTree.{u, v} (G ⧸ N) where
  toSerreGraph := (T.fixedPointsSubtree N hN).toSerreGraph
  isTree := (T.fixedPointsSubtree N hN).isTree
  action := QuotientGroup.lift N (T.fixedPointsSubtree N hN).action
    (T.normal_le_ker_fixedPointsSubtree_action N hN)
  action_smul_ne_rev q e := Quotient.inductionOn q fun g ↦
    (T.fixedPointsSubtree N hN).action_smul_ne_rev g e

/-- Definitional unfolding of `TauCeti.GTree.fixedPointsQuotientTree`. -/
theorem fixedPointsQuotientTree_def (hN : (fixedPoints N T.V).Nonempty) :
    T.fixedPointsQuotientTree N hN =
      ⟨(T.fixedPointsSubtree N hN).toSerreGraph, (T.fixedPointsSubtree N hN).isTree,
        QuotientGroup.lift N (T.fixedPointsSubtree N hN).action
          (T.normal_le_ker_fixedPointsSubtree_action N hN),
        fun q e ↦ Quotient.inductionOn q fun g ↦
          (T.fixedPointsSubtree N hN).action_smul_ne_rev g e⟩ := (rfl)

/-- The underlying Serre graph of `T.fixedPointsQuotientTree N hN` is the induced subgraph on
`MulAction.fixedPoints N T.V`. -/
@[simp, grind =] theorem fixedPointsQuotientTree_toSerreGraph (hN : (fixedPoints N T.V).Nonempty) :
    (T.fixedPointsQuotientTree N hN).toSerreGraph =
      T.toSerreGraph.inducedSubgraph (fixedPoints N T.V) := (rfl)

/-- Action of a coset `QuotientGroup.mk g : G ⧸ N` on a vertex of `T.fixedPointsQuotientTree`. -/
@[simp, grind =] theorem fixedPointsQuotientTree_smul_vertex (hN : (fixedPoints N T.V).Nonempty)
    (g : G) (v : (T.fixedPointsQuotientTree N hN).V) :
    (QuotientGroup.mk g : G ⧸ N) • v =
      ⟨g • v.val, T.smul_mem_fixedPoints_normal N g v.property⟩ := (rfl)

/-- Action of a coset `QuotientGroup.mk g : G ⧸ N` on a dart of `T.fixedPointsQuotientTree`. -/
@[simp, grind =] theorem fixedPointsQuotientTree_smul_dart (hN : (fixedPoints N T.V).Nonempty)
    (g : G) (e : (T.fixedPointsQuotientTree N hN).E) :
    (QuotientGroup.mk g : G ⧸ N) • e = ⟨g • e.val, by
      rw [T.src_smul, T.tgt_smul]
      exact ⟨T.smul_mem_fixedPoints_normal N g e.property.1,
        T.smul_mem_fixedPoints_normal N g e.property.2⟩⟩ := (rfl)

end FixedPointsQuotientTree

/-! ### The hyperbolic core (axis union) and the minimal `G`-invariant subtree -/

section HyperbolicCore
variable {G : Type w} [Group G] (T : GTree.{u, v} G)

/-- The *hyperbolic core* (or *axis union*) of a `G`-tree `T`, defined as the union of the minimal
displacement axes `T.minSet g` over all hyperbolic elements `g : G`. -/
def hyperbolicCore : Set T.V := ⋃ (g : G) (_ : T.IsHyperbolic g), T.minSet g

/-- Definitional unfolding of `TauCeti.GTree.hyperbolicCore`. -/
theorem hyperbolicCore_def :
    T.hyperbolicCore = ⋃ (g : G) (_ : T.IsHyperbolic g), T.minSet g := (rfl)

variable {T}

/-- A vertex lies in `T.hyperbolicCore` iff it lies on the axis of some hyperbolic element. -/
@[simp, grind =] theorem mem_hyperbolicCore_iff {v : T.V} :
    v ∈ T.hyperbolicCore ↔ ∃ g : G, T.IsHyperbolic g ∧ v ∈ T.minSet g := by
  simp [hyperbolicCore_def]

/-- Characterization of `T.hyperbolicCore` in terms of positive translation length
`0 < T.translationLength g`. -/
theorem mem_hyperbolicCore_iff_pos_translationLength {v : T.V} :
    v ∈ T.hyperbolicCore ↔ ∃ g : G, 0 < T.translationLength g ∧ v ∈ T.minSet g := by
  simp only [mem_hyperbolicCore_iff, translationLength_pos_iff]

/-- Every hyperbolic axis `T.minSet g` is contained in `T.hyperbolicCore`. -/
theorem IsHyperbolic.minSet_subset_hyperbolicCore {g : G} (hg : T.IsHyperbolic g) :
    T.minSet g ⊆ T.hyperbolicCore :=
  fun _ hv ↦ mem_hyperbolicCore_iff.mpr ⟨g, hg, hv⟩

/-- The hyperbolic core `T.hyperbolicCore` is `G`-invariant. -/
theorem smul_mem_hyperbolicCore (h : G) {v : T.V} (hv : v ∈ T.hyperbolicCore) :
    h • v ∈ T.hyperbolicCore := by
  rcases mem_hyperbolicCore_iff.mp hv with ⟨g, hg, hv_min⟩
  refine mem_hyperbolicCore_iff.mpr ⟨h * g * h⁻¹, isHyperbolic_conj_iff.mpr hg, ?_⟩
  rw [T.minSet_conj]; exact Set.mem_smul_set.mpr ⟨v, hv_min, rfl⟩

variable (T) in
/-- The hyperbolic core `T.hyperbolicCore` is convex in `T`. -/
theorem isConvex_hyperbolicCore : T.IsConvex T.hyperbolicCore := by
  refine isConvex_iff.mpr fun x hx y hy p hp e he ↦ ?_
  obtain rfl := T.isTree.eq_reducedPath_of_isReduced hp
  rcases mem_hyperbolicCore_iff.mp hx with ⟨g, hg, hx_g⟩
  rcases mem_hyperbolicCore_iff.mp hy with ⟨h, hh, hy_h⟩
  by_cases hdisj : Disjoint (T.minSet g) (T.minSet h)
  · obtain ⟨⟨cg, ch⟩, ⟨hcg, hch, hdist⟩, -⟩ := T.isTree.existsUnique_bridge_pair hdisj
      (T.isConvex_minSet g) (T.isConvex_minSet h) (T.minSet_nonempty g) (T.minSet_nonempty h)
    dsimp only at hcg hch hdist
    have hcomp := T.isTree.bridge_reducedPath_comp hdisj (T.isConvex_minSet g)
      (T.isConvex_minSet h) (T.minSet_nonempty g) (T.minSet_nonempty h) hcg hch hdist hx_g hy_h
    rw [← hcomp, Path.darts_comp, Path.darts_comp, List.mem_append, List.mem_append] at he
    rcases he with he_g | (he_br | he_h)
    · exact hg.minSet_subset_hyperbolicCore (isConvex_iff.mp (T.isConvex_minSet g) x hx_g cg hcg _
        (T.isTree.reducedPath_isReduced x cg) e he_g)
    · exact (T.isHyperbolic_mul_of_disjoint_minSet hdisj).minSet_subset_hyperbolicCore
        (T.bridge_subset_minSet_mul_of_disjoint_minSet hdisj hcg hch hdist
          (Path.src_mem_vertexSet _ he_br))
    · exact hh.minSet_subset_hyperbolicCore (isConvex_iff.mp (T.isConvex_minSet h) ch hch y hy_h _
        (T.isTree.reducedPath_isReduced ch y) e he_h)
  · obtain ⟨z, hz_g, hz_h⟩ := Set.not_disjoint_iff.mp hdisj
    have hsub := Path.darts_reduce_sublist T.toSerreGraph
      ((T.isTree.reducedPath x z).comp (T.isTree.reducedPath z y))
    rw [T.isTree.eq_reducedPath_of_isReduced (Path.isReduced_reduce T.toSerreGraph _)] at hsub
    have he' := hsub.subset he
    rw [Path.darts_comp, List.mem_append] at he'
    rcases he' with he_xz | he_zy
    · exact hg.minSet_subset_hyperbolicCore (isConvex_iff.mp (T.isConvex_minSet g) x hx_g z hz_g _
        (T.isTree.reducedPath_isReduced x z) e he_xz)
    · exact hh.minSet_subset_hyperbolicCore (isConvex_iff.mp (T.isConvex_minSet h) z hz_h y hy_h _
        (T.isTree.reducedPath_isReduced z y) e he_zy)

variable (T) in
/-- `T.hyperbolicCore` is nonempty if and only if `G` contains a hyperbolic element on `T`. -/
@[simp, grind =] theorem hyperbolicCore_nonempty_iff :
    T.hyperbolicCore.Nonempty ↔ ∃ g : G, T.IsHyperbolic g :=
  ⟨fun ⟨_, hv⟩ ↦ let ⟨g, hg, _⟩ := mem_hyperbolicCore_iff.mp hv; ⟨g, hg⟩,
    fun ⟨g, hg⟩ ↦ (T.minSet_nonempty g).mono hg.minSet_subset_hyperbolicCore⟩

/-- If `G` is finitely generated and fixes no vertex of `T`, then `G` contains a hyperbolic
element on `T`. -/
theorem exists_isHyperbolic_of_fg [Group.FG G] (hnot : ¬ T.IsEllipticSubgroup ⊤) :
    ∃ g : G, T.IsHyperbolic g := by
  by_contra hall; push Not at hall
  exact hnot (IsEllipticSubgroup.of_fg inferInstance fun g _ ↦ not_isHyperbolic_iff.mp (hall g))

/-- Every nonempty `G`-invariant convex subset of `T.V` contains `T.hyperbolicCore`. -/
theorem hyperbolicCore_subset_of_invariant_convex {S : Set T.V} (hS_ne : S.Nonempty)
    (hS_conv : T.IsConvex S) (hS_inv : ∀ g : G, ∀ v ∈ S, g • v ∈ S) :
    T.hyperbolicCore ⊆ S := fun _ hv ↦
  let ⟨g, hg, hv_min⟩ := mem_hyperbolicCore_iff.mp hv
  hg.minSet_subset_of_invariant_convex hS_ne hS_conv (fun n w hw ↦ hS_inv (g ^ n) w hw) hv_min

/-- When `G` contains a hyperbolic element on `T`, `T.hyperbolicCore` equals the intersection of
all nonempty `G`-invariant convex subsets of `T.V`. -/
theorem hyperbolicCore_eq_sInter (hhyp : ∃ g : G, T.IsHyperbolic g) :
    T.hyperbolicCore =
      ⋂₀ {S : Set T.V | S.Nonempty ∧ T.IsConvex S ∧ ∀ g : G, ∀ v ∈ S, g • v ∈ S} :=
  Set.Subset.antisymm (Set.subset_sInter fun _ ⟨hne, hconv, hinv⟩ ↦
      T.hyperbolicCore_subset_of_invariant_convex hne hconv hinv)
    (Set.sInter_subset_of_mem ⟨T.hyperbolicCore_nonempty_iff.mpr hhyp, T.isConvex_hyperbolicCore,
      fun g _ hv ↦ T.smul_mem_hyperbolicCore g hv⟩)

variable (T) in
/-- Canonical minimal `G`-invariant subtree `T|_{Core_hyp(T)}` when `G` contains a hyperbolic
element on `T`. -/
@[expose] def _root_.PaperLib.GroupTheory.BassSerre.minimalSubtree (hhyp : ∃ g : G,
  T.IsHyperbolic g) : GTree.{u, v} G :=
  T.convexSubtree (T.hyperbolicCore_nonempty_iff.mpr hhyp) T.isConvex_hyperbolicCore
    (fun g _ hv ↦ T.smul_mem_hyperbolicCore g hv)

/-- Definitional unfolding of `PaperLib.GroupTheory.BassSerre.minimalSubtree`. -/
theorem minimalSubtree_def (hhyp : ∃ g : G, T.IsHyperbolic g) :
    (PaperLib.GroupTheory.BassSerre.minimalSubtree T) hhyp =
      T.convexSubtree (T.hyperbolicCore_nonempty_iff.mpr hhyp) T.isConvex_hyperbolicCore
        (fun g _ hv ↦ T.smul_mem_hyperbolicCore g hv) := (rfl)

/-- The underlying Serre graph of `T.minimalSubtree hhyp` is the induced subgraph on
`T.hyperbolicCore`. -/
@[simp, grind =] theorem minimalSubtree_toSerreGraph (hhyp : ∃ g : G, T.IsHyperbolic g) :
    ((PaperLib.GroupTheory.BassSerre.minimalSubtree T) hhyp).toSerreGraph
      = T.toSerreGraph.inducedSubgraph T.hyperbolicCore := (rfl)

/-- `T.minimalSubtree hhyp` is a minimal `G`-tree. -/
theorem minimalSubtree_isMinimal (hhyp : ∃ g : G, T.IsHyperbolic g) :
    ((PaperLib.GroupTheory.BassSerre.minimalSubtree T) hhyp).IsMinimal := by
  refine isMinimal_iff.mpr fun U hU_ne hU_conv hU_inv ↦ Set.eq_univ_of_forall fun u ↦ ?_
  have himg_conv : T.IsConvex (Subtype.val '' U) :=
    (T.isTree.isConvex_inducedSubgraph_iff T.isConvex_hyperbolicCore U).mp hU_conv
  have himg_inv : ∀ g : G, ∀ v ∈ Subtype.val '' U, g • v ∈ Subtype.val '' U := by
    rintro g _ ⟨w, hw, rfl⟩
    let w' : ((PaperLib.GroupTheory.BassSerre.minimalSubtree T) hhyp).V := w
    exact ⟨g • w', hU_inv g w' hw, rfl⟩
  obtain ⟨w, hw, hw_eq⟩ := T.hyperbolicCore_subset_of_invariant_convex (hU_ne.image Subtype.val)
    himg_conv himg_inv u.property
  exact (Subtype.ext hw_eq : w = u) ▸ hw

/-- When `G` contains a hyperbolic element on `T`, `T` is minimal if and only if
`T.hyperbolicCore = Set.univ`. -/
theorem isMinimal_iff_hyperbolicCore_eq_univ (hhyp : ∃ g : G, T.IsHyperbolic g) :
    T.IsMinimal ↔ T.hyperbolicCore = Set.univ :=
  ⟨fun hmin ↦ isMinimal_iff.mp hmin T.hyperbolicCore (T.hyperbolicCore_nonempty_iff.mpr hhyp)
    T.isConvex_hyperbolicCore fun g _ hv ↦ T.smul_mem_hyperbolicCore g hv,
   fun huniv ↦ isMinimal_iff.mpr fun _ hS_ne hS_conv hS_inv ↦ Set.univ_subset_iff.mp
    (huniv ▸ T.hyperbolicCore_subset_of_invariant_convex hS_ne hS_conv hS_inv)⟩

end HyperbolicCore

/-! ### Cocompactness of minimal `G`-trees under finite generation -/

section Cocompact
variable {G : Type w} [Group G] {T : GTree.{u, v} G}

private theorem mem_darts_reducedPath_comp_either {a b c : T.V} {e : T.E}
    (he : e ∈ Path.darts T.toSerreGraph (T.isTree.reducedPath a c)) :
    e ∈ Path.darts T.toSerreGraph (T.isTree.reducedPath a b) ∨
      e ∈ Path.darts T.toSerreGraph (T.isTree.reducedPath b c) := by
  have hsub := Path.darts_reduce_sublist T.toSerreGraph
    ((T.isTree.reducedPath a b).comp (T.isTree.reducedPath b c))
  rw [T.isTree.eq_reducedPath_of_isReduced (Path.isReduced_reduce T.toSerreGraph _)] at hsub
  simpa only [Path.darts_comp, List.mem_append] using hsub.subset he

private theorem exists_finite_fundamental_sets [Group.FG G] (hmin : T.IsMinimal) :
    ∃ (KV : Set T.V) (KE : Set T.E), KV.Finite ∧ KE.Finite ∧
      (∀ v : T.V, ∃ g : G, ∃ x ∈ KV, g • x = v) ∧
      (∀ e : T.E, ∃ g : G, ∃ d ∈ KE, g • d = e) := by
  classical
  obtain ⟨F₀, hF₀_cl, hF₀_fin⟩ := Group.fg_iff.mp ‹Group.FG G›
  let F : Set G := insert 1 (F₀ ∪ F₀⁻¹)
  have hF_fin : F.Finite := (hF₀_fin.union hF₀_fin.inv).insert 1
  have hF_cl : Subgroup.closure F = ⊤ := top_unique (hF₀_cl ▸ Subgroup.closure_mono
    (Set.subset_union_left.trans (Set.subset_insert 1 _)))
  let v₀ : T.V := Classical.arbitrary T.V
  let KV : Set T.V := ⋃ s ∈ F, Path.vertexSet T.toSerreGraph (T.isTree.reducedPath v₀ (s • v₀))
  let KE₀ : Set T.E := ⋃ s ∈ F, {e : T.E | e ∈ Path.darts T.toSerreGraph
    (T.isTree.reducedPath v₀ (s • v₀))}
  let KE : Set T.E := KE₀ ∪ T.rev '' KE₀
  have hKV_fin : KV.Finite := hF_fin.biUnion fun _ _ ↦ Set.finite_coe_iff.mp inferInstance
  have hKE₀_fin : KE₀.Finite := hF_fin.biUnion fun s _ ↦ Set.Finite.ofFinset
    (Path.darts T.toSerreGraph (T.isTree.reducedPath v₀ (s • v₀))).toFinset (by simp)
  let SV : Set T.V := {v : T.V | ∃ g : G, ∃ x ∈ KV, g • x = v}
  let SE : Set T.E := {e : T.E | ∃ g : G, ∃ d ∈ KE, g • d = e}
  have hSE_rev : ∀ e ∈ SE, T.rev e ∈ SE := by
    rintro _ ⟨g, d, hd, rfl⟩
    refine ⟨g, T.rev d, ?_, (T.rev_smul g d).symm⟩
    rcases hd with hd₀ | ⟨d₁, hd₁, rfl⟩
    · exact Or.inr ⟨d, hd₀, rfl⟩
    · rw [T.rev_rev]; exact Or.inl hd₁
  have hSE_src : ∀ e ∈ SE, T.src e ∈ SV := by
    rintro _ ⟨g, d, hd, rfl⟩; rw [T.src_smul]
    rcases hd with hd₀ | ⟨d₀, hd₀, rfl⟩
    · obtain ⟨s, hs, hd_mem⟩ := Set.mem_iUnion₂.mp hd₀
      exact ⟨g, T.src d, Set.mem_biUnion hs (Path.src_mem_vertexSet _ hd_mem), rfl⟩
    · obtain ⟨s, hs, hd_mem⟩ := Set.mem_iUnion₂.mp hd₀; rw [T.src_rev]
      exact ⟨g, T.tgt d₀, Set.mem_biUnion hs (Path.tgt_mem_vertexSet _ hd_mem), rfl⟩
  have h_join_orbit : ∀ g : G,
      ∀ e ∈ Path.darts T.toSerreGraph (T.isTree.reducedPath v₀ (g • v₀)), e ∈ SE := fun g ↦
    Subgroup.closure_induction (p := fun g _ ↦
        ∀ e ∈ Path.darts T.toSerreGraph (T.isTree.reducedPath v₀ (g • v₀)), e ∈ SE)
      (fun s hs e he ↦ ⟨1, e, Or.inl (Set.mem_biUnion hs he), one_smul G e⟩)
      (fun e he ↦ by rw [one_smul, T.isTree.reducedPath_self, Path.darts_nil] at he; cases he)
      (fun x y _ _ ihx ihy e he ↦ (mem_darts_reducedPath_comp_either (b := x • v₀) he).elim
        (ihx e) fun hy ↦ by
          rw [mul_smul, darts_reducedPath_smul, List.mem_map] at hy
          obtain ⟨d, hd, rfl⟩ := hy; obtain ⟨h, d₀, hd₀, rfl⟩ := ihy d hd
          exact ⟨x * h, d₀, hd₀, mul_smul x h d₀⟩)
      (fun x _ ihx e he ↦ by
        have hinv := darts_reducedPath_smul x⁻¹ (x • v₀) v₀
        rw [inv_smul_smul, ← T.isTree.reducedPath_reverse v₀ (x • v₀), Path.darts_reverse] at hinv
        rw [hinv, List.mem_map] at he; obtain ⟨d, hd, rfl⟩ := he
        rw [List.mem_map] at hd; obtain ⟨d₁, hd₁, rfl⟩ := hd
        obtain ⟨h, d₀, hd₀, hd_eq⟩ := hSE_rev _ (ihx d₁ (List.mem_reverse.mp hd₁))
        exact ⟨x⁻¹ * h, d₀, hd₀, by rw [mul_smul, hd_eq]⟩)
      (hF_cl ▸ Subgroup.mem_top g)
  have h_join_KV : ∀ {x : T.V}, x ∈ KV →
      ∀ e ∈ Path.darts T.toSerreGraph (T.isTree.reducedPath v₀ x), e ∈ SE := by
    intro x hx e he; obtain ⟨s, hs, hx_mem⟩ := Set.mem_iUnion₂.mp hx
    have he_s : e ∈ Path.darts T.toSerreGraph (T.isTree.reducedPath v₀ (s • v₀)) := by
      rcases (Path.mem_vertexSet_iff _ _).mp hx_mem with rfl | ⟨f, hf, rfl⟩
      · rw [T.isTree.reducedPath_self, Path.darts_nil] at he; cases he
      · obtain ⟨q, r, hqr⟩ := Path.exists_eq_cons_comp_of_mem_darts T.toSerreGraph _ hf
        have hqx : q.cons (T.dart f) = T.isTree.reducedPath v₀ (T.tgt f) :=
          T.isTree.eq_reducedPath_of_isReduced
            ((hqr ▸ T.isTree.reducedPath_isReduced v₀ (s • v₀)).of_comp_left T.toSerreGraph)
        rw [← hqx] at he; rw [hqr, Path.darts_comp, List.mem_append]; exact Or.inl he
    exact ⟨1, e, Or.inl (Set.mem_biUnion hs he_s), one_smul G e⟩
  have h_join_SV : ∀ {u : T.V}, u ∈ SV →
      ∀ e ∈ Path.darts T.toSerreGraph (T.isTree.reducedPath v₀ u), e ∈ SE := by
    rintro _ ⟨g, x, hx, rfl⟩ e he
    refine (mem_darts_reducedPath_comp_either (b := g • v₀) he).elim (h_join_orbit g e) fun hgx ↦ ?_
    rw [darts_reducedPath_smul, List.mem_map] at hgx
    obtain ⟨d, hd, rfl⟩ := hgx; obtain ⟨h, d₀, hd₀, rfl⟩ := h_join_KV hx d hd
    exact ⟨g * h, d₀, hd₀, mul_smul g h d₀⟩
  have h_darts_SV : ∀ {a b : T.V}, a ∈ SV → b ∈ SV →
      ∀ e ∈ Path.darts T.toSerreGraph (T.isTree.reducedPath a b), e ∈ SE := fun ha hb e he ↦
    (mem_darts_reducedPath_comp_either (b := v₀) he).elim
      (fun ha' ↦ by
        rw [← T.isTree.reducedPath_reverse v₀ _, Path.darts_reverse, List.mem_map] at ha'
        obtain ⟨d, hd, rfl⟩ := ha'
        exact hSE_rev d (h_join_SV ha d (List.mem_reverse.mp hd)))
      (h_join_SV hb e)
  have hSV_conv : T.IsConvex SV := isConvex_iff.mpr fun a ha b hb p hp e he ↦ by
    obtain rfl := T.isTree.eq_reducedPath_of_isReduced hp
    exact hSE_src e (h_darts_SV ha hb e he)
  have hSV_univ : SV = Set.univ := isMinimal_iff.mp hmin SV
    ⟨v₀, 1, v₀, Set.mem_biUnion (Set.mem_insert 1 _) (Path.start_mem_vertexSet _), one_smul G v₀⟩
    hSV_conv (by rintro g _ ⟨h, x, hx, rfl⟩; exact ⟨g * h, x, hx, mul_smul g h x⟩)
  have hSV_all : ∀ v : T.V, v ∈ SV := fun v ↦ hSV_univ ▸ Set.mem_univ v
  refine ⟨KV, KE, hKV_fin, hKE₀_fin.union (hKE₀_fin.image T.rev), hSV_all, fun e ↦ ?_⟩
  have hred : (T.dart e).toPath = T.isTree.reducedPath (T.src e) (T.tgt e) :=
    T.isTree.eq_reducedPath_of_isReduced (Path.isReduced_toPath _ (T.dart e))
  exact h_darts_SV (hSV_all (T.src e)) (hSV_all (T.tgt e)) e
    (by rw [← hred, Path.darts_toPath]; simp)

/-- **Cocompactness of Minimal `G`-Trees (Vertices)**: if `G` is finitely generated and `T` is a
minimal `G`-tree, then the quotient Serre graph `G \ T` has finitely many vertices. -/
theorem IsMinimal.finite_quotientGraph_V [Group.FG G] (hmin : T.IsMinimal) :
    Finite (T.toSerreGraph.quotientGraph G).V := by
  obtain ⟨KV, _, hKV_fin, _, hSV, _⟩ := exists_finite_fundamental_sets hmin
  have : Finite ↥KV := hKV_fin.to_subtype
  refine Finite.of_surjective (fun x : ↥KV ↦ (T.toSerreGraph.quotientHom G).mapV x.val) fun q ↦ ?_
  obtain ⟨v, rfl⟩ := T.toSerreGraph.quotientHom_mapV_surjective G q
  obtain ⟨g, x, hx, rfl⟩ := hSV v
  exact ⟨⟨x, hx⟩, (T.toSerreGraph.quotientHom_mapV_smul G g x).symm⟩

/-- **Cocompactness of Minimal `G`-Trees (Darts)**: if `G` is finitely generated and `T` is a
minimal `G`-tree, then the quotient Serre graph `G \ T` has finitely many darts. -/
theorem IsMinimal.finite_quotientGraph_E [Group.FG G] (hmin : T.IsMinimal) :
    Finite (T.toSerreGraph.quotientGraph G).E := by
  obtain ⟨_, KE, _, hKE_fin, _, hSE⟩ := exists_finite_fundamental_sets hmin
  have : Finite ↥KE := hKE_fin.to_subtype
  refine Finite.of_surjective (fun d : ↥KE ↦ (T.toSerreGraph.quotientHom G).mapE d.val) fun q ↦ ?_
  obtain ⟨e, rfl⟩ := T.toSerreGraph.quotientHom_mapE_surjective G q
  obtain ⟨g, d, hd, rfl⟩ := hSE e
  exact ⟨⟨d, hd⟩, (T.toSerreGraph.quotientHom_mapE_smul G g d).symm⟩

/-- **Cocompactness of Minimal `G`-Trees (Geometric Edges)**: if `G` is finitely generated and `T`
is a minimal `G`-tree, then `G \ T` has finitely many geometric edges. -/
theorem IsMinimal.finite_quotientGraph_geomEdge [Group.FG G] (hmin : T.IsMinimal) :
    Finite (T.toSerreGraph.quotientGraph G).GeomEdge := by
  have : Finite (T.toSerreGraph.quotientGraph G).E := hmin.finite_quotientGraph_E
  exact Finite.of_surjective _ (T.toSerreGraph.quotientGraph G).toGeomEdge_surjective

end Cocompact

/-! ### `[Nontrivial]` positive and negative witnesses (`line` and `combLine`) -/

section Witnesses

/-- Positive witness: `GTree.line` has `hyperbolicCore = Set.univ`. -/
@[simp, grind =] theorem line_hyperbolicCore : line.hyperbolicCore = Set.univ :=
  (line.isMinimal_iff_hyperbolicCore_eq_univ
    ⟨Multiplicative.ofAdd 1, line_isHyperbolic (by decide)⟩).mp line_isMinimal

/-- Positive witness: `GTree.line` is a minimal `G`-tree on a nontrivial vertex set with
`line.hyperbolicCore = Set.univ` and finite quotient graph `Multiplicative ℤ \ line`. -/
theorem exists_nontrivial_minimal_and_finite_quotientGraph :
    Nontrivial (Multiplicative ℤ) ∧ Nontrivial line.V ∧ line.IsMinimal ∧
      line.hyperbolicCore = Set.univ ∧
      Finite (line.toSerreGraph.quotientGraph (Multiplicative ℤ)).V ∧
      Finite (line.toSerreGraph.quotientGraph (Multiplicative ℤ)).E ∧
      Finite (line.toSerreGraph.quotientGraph (Multiplicative ℤ)).GeomEdge :=
  ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩, inferInstance, line_isMinimal,
    line_hyperbolicCore, line_isMinimal.finite_quotientGraph_V,
    line_isMinimal.finite_quotientGraph_E, line_isMinimal.finite_quotientGraph_geomEdge⟩

/-- Underlying Serre graph of the *bi-infinite comb*: spine vertices `(n, false)` joined along
`ℤ`, plus a degree-one hair vertex `(n, true)` attached at `(n, false)` for each `n : ℤ`. -/
@[expose] def combSerreGraph : SerreGraph.{0, 0} where
  V := ℤ × Bool
  E := ℤ × Bool × Bool
  src e :=
    if e.2.1 then (if e.2.2 then (e.1, false) else (e.1, true))
    else (if e.2.2 then (e.1, false) else (e.1 + 1, false))
  rev e := (e.1, e.2.1, !e.2.2)
  rev_rev e := by rcases e with ⟨_, _, false | true⟩ <;> rfl
  rev_ne e := by rcases e with ⟨_, _, false | true⟩ <;> simp

private def combVertEquiv : combSerreGraph.V ≃ ℤ × Bool := Equiv.refl (ℤ × Bool)

private def combDartEquiv : combSerreGraph.E ≃ ℤ × Bool × Bool := Equiv.refl (ℤ × Bool × Bool)

private theorem combSerreGraph_src_equiv (e : combSerreGraph.E) :
    combVertEquiv (combSerreGraph.src e) =
      if (combDartEquiv e).2.1 then
        if (combDartEquiv e).2.2 then ((combDartEquiv e).1, false) else ((combDartEquiv e).1, true)
      else
        if (combDartEquiv e).2.2 then ((combDartEquiv e).1, false)
        else ((combDartEquiv e).1 + 1, false) := (rfl)

private theorem combSerreGraph_rev_equiv (e : combSerreGraph.E) :
    combDartEquiv (combSerreGraph.rev e) =
      ((combDartEquiv e).1, (combDartEquiv e).2.1, !(combDartEquiv e).2.2) := (rfl)

private theorem combSerreGraph_tgt_equiv (e : combSerreGraph.E) :
    combVertEquiv (combSerreGraph.tgt e) =
      if (combDartEquiv e).2.1 then
        if (combDartEquiv e).2.2 then ((combDartEquiv e).1, true) else ((combDartEquiv e).1, false)
      else
        if (combDartEquiv e).2.2 then ((combDartEquiv e).1 + 1, false)
        else ((combDartEquiv e).1, false) := by
  rw [combSerreGraph.tgt_def, combSerreGraph_src_equiv, combSerreGraph_rev_equiv]
  rcases combDartEquiv e with ⟨_, false | true, false | true⟩ <;> rfl

private theorem combSerreGraph_connected : combSerreGraph.Connected := by
  refine (combSerreGraph.connected_iff).mpr ⟨⟨combVertEquiv.symm (0, false)⟩, ?_⟩
  refine combSerreGraph.preconnected_of_forall_nonempty_path (combVertEquiv.symm (0, false)) ?_
  have hspine_up : ∀ k : ℕ, ∀ n : ℤ, Nonempty (combSerreGraph.Path
      (combVertEquiv.symm (n, false)) (combVertEquiv.symm (n + k, false))) := fun k ↦ by
    induction k with
    | zero =>
      intro n
      have h0 : combVertEquiv.symm (n + (0 : ℕ), false) = combVertEquiv.symm (n, false) :=
        congrArg (fun m ↦ combVertEquiv.symm (m, false)) (by omega)
      exact h0 ▸ ⟨Quiver.Path.nil⟩
    | succ k ih =>
      intro n; obtain ⟨p⟩ := ih n
      exact ⟨p.cons ⟨combDartEquiv.symm (n + k, false, true),
        combVertEquiv.injective (by simp [combSerreGraph_src_equiv]),
        combVertEquiv.injective (by simp [combSerreGraph_tgt_equiv]; omega)⟩⟩
  have hspine : ∀ n : ℤ, Nonempty (combSerreGraph.Path (combVertEquiv.symm (0, false))
      (combVertEquiv.symm (n, false))) := fun n ↦ by
    rcases le_total 0 n with hn | hn
    · obtain ⟨p⟩ := hspine_up n.toNat 0
      exact ⟨congrArg (fun m : ℤ ↦ combVertEquiv.symm (m, false)) (by omega : 0 + n.toNat = n) ▸ p⟩
    · obtain ⟨p⟩ := hspine_up (-n).toNat n
      exact ⟨(congrArg (fun m : ℤ ↦ combVertEquiv.symm (m, false))
        (by omega : n + (-n).toNat = 0) ▸ p).reverse⟩
  intro v; obtain ⟨⟨n, false | true⟩, rfl⟩ := combVertEquiv.symm.surjective v
  · exact hspine n
  · obtain ⟨p⟩ := hspine n
    exact ⟨p.cons ⟨combDartEquiv.symm (n, true, true),
      combVertEquiv.injective (by simp [combSerreGraph_src_equiv]),
      combVertEquiv.injective (by simp [combSerreGraph_tgt_equiv])⟩⟩

private theorem combSerreGraph_spine_step {e f : combSerreGraph.E}
    (he : (combDartEquiv e).2.1 = false) (hf : (combDartEquiv f).2.1 = false)
    (hlink : combSerreGraph.src f = combSerreGraph.tgt e) (hne : f ≠ combSerreGraph.rev e) :
    (combDartEquiv f).2.2 = (combDartEquiv e).2.2 := by
  have hlink' := congrArg combVertEquiv hlink
  rw [combSerreGraph_src_equiv, combSerreGraph_tgt_equiv] at hlink'
  have hne' :
      combDartEquiv f ≠ ((combDartEquiv e).1, (combDartEquiv e).2.1, !(combDartEquiv e).2.2) :=
    fun h ↦ hne (combDartEquiv.injective (h.trans (combSerreGraph_rev_equiv e).symm))
  rcases hde : combDartEquiv e with ⟨m₁, b₁, d₁⟩; rcases hdf : combDartEquiv f with ⟨m₂, b₂, d₂⟩
  rw [hde] at he hlink' hne'; rw [hdf] at hf hlink' hne'
  dsimp only at he hf hlink' hne'; subst he; subst hf
  cases d₁ <;> cases d₂ <;> simp at hlink' hne' ⊢ <;> omega

private theorem combSerreGraph_spine_reduced_coord {a b : combSerreGraph.V}
    (p : combSerreGraph.Path a b) (hp : Path.IsReduced combSerreGraph p)
    (hspine : ∀ e ∈ Path.darts combSerreGraph p, (combDartEquiv e).2.1 = false) :
    ∀ x ∈ Path.darts combSerreGraph p,
      (combVertEquiv b).1 =
        (combVertEquiv a).1 + (if (combDartEquiv x).2.2 then 1 else -1) * (p.length : ℤ) := by
  induction p with
  | nil => simp
  | @cons b c p f ih =>
    have hf_sp : (combDartEquiv f.val).2.1 = false := hspine f.val (by simp)
    have hfc : (combVertEquiv c).1 =
        (combVertEquiv b).1 + if (combDartEquiv f.val).2.2 then 1 else -1 := by
      have hs := congrArg combVertEquiv f.property.1; have ht := congrArg combVertEquiv f.property.2
      rw [combSerreGraph_src_equiv, hf_sp] at hs; rw [combSerreGraph_tgt_equiv, hf_sp] at ht
      cases hfd : (combDartEquiv f.val).2.2 <;>
        (rw [hfd] at hs ht; have hs1 := congrArg Prod.fst hs; have ht1 := congrArg Prod.fst ht
         simp only [Bool.false_eq_true, ↓reduceIte] at hs1 ht1 ⊢; omega)
    cases p with
    | nil =>
      intro x hx; rw [Path.darts_cons, Path.darts_nil, List.nil_append, List.mem_singleton] at hx
      subst hx; rw [Quiver.Path.length_cons, Quiver.Path.length_nil]; simpa using hfc
    | cons q e =>
      obtain ⟨hpe, hne⟩ := (Path.isReduced_cons_cons combSerreGraph q e f).mp hp
      have he_sp : (combDartEquiv e.val).2.1 = false := hspine e.val (by rw [Path.darts_cons]; simp)
      have ih' := ih hpe fun d hd ↦
        hspine d (by rw [Path.darts_cons]; exact List.mem_append_left _ hd)
      have hdir := combSerreGraph_spine_step he_sp hf_sp (f.property.1.trans e.property.2.symm) hne
      have he_eq := ih' e.val (by rw [Path.darts_cons]; simp)
      rw [Quiver.Path.length_cons] at he_eq; rw [hdir] at hfc
      have hq_nn : (0 : ℤ) ≤ q.length := Int.natCast_nonneg q.length
      intro x hx; rw [Path.darts_cons, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · have hx_eq := ih' x hx; rw [Quiver.Path.length_cons] at hx_eq
        rw [Quiver.Path.length_cons, Quiver.Path.length_cons]; push_cast at he_eq hx_eq ⊢
        cases hxd : (combDartEquiv x).2.2 <;> cases hed : (combDartEquiv e.val).2.2
        all_goals
          rw [hxd] at hx_eq; rw [hed] at he_eq hfc
          simp only [Bool.false_eq_true, ↓reduceIte] at he_eq hx_eq hfc ⊢; omega
      · rw [Quiver.Path.length_cons, Quiver.Path.length_cons, hdir]; push_cast at he_eq ⊢
        cases hed : (combDartEquiv e.val).2.2
        all_goals
          rw [hed] at he_eq hfc; simp only [Bool.false_eq_true, ↓reduceIte] at he_eq hfc ⊢; omega

private theorem combSerreGraph_no_hair_turn {a b c : combSerreGraph.V}
    (hb : (combVertEquiv b).2 = true)
    (e : @Quiver.Hom combSerreGraph.V combSerreGraph.toQuiver a b)
    (f : @Quiver.Hom combSerreGraph.V combSerreGraph.toQuiver b c) :
    f.val = combSerreGraph.rev e.val := by
  apply combDartEquiv.injective; rw [combSerreGraph_rev_equiv]
  have ht := congrArg combVertEquiv e.property.2; have hs := congrArg combVertEquiv f.property.1
  rw [combSerreGraph_tgt_equiv] at ht; rw [combSerreGraph_src_equiv] at hs
  have he_eq : combDartEquiv e.val = ((combVertEquiv b).1, true, true) := by
    rcases hde : combDartEquiv e.val with ⟨_, false | true, false | true⟩
    all_goals rw [hde] at ht; have htb := (congrArg Prod.snd ht).trans hb; dsimp only at htb
    · cases htb
    · cases htb
    · cases htb
    · exact congrArg (·, true, true) (congrArg Prod.fst ht)
  have hf_eq : combDartEquiv f.val = ((combVertEquiv b).1, true, false) := by
    rcases hdf : combDartEquiv f.val with ⟨_, false | true, false | true⟩
    all_goals rw [hdf] at hs; have hsb := (congrArg Prod.snd hs).trans hb; dsimp only at hsb
    · cases hsb
    · cases hsb
    · exact congrArg (·, true, false) (congrArg Prod.fst hs)
    · cases hsb
  rw [he_eq, hf_eq]; rfl

private theorem combSerreGraph_isAcyclic : combSerreGraph.IsAcyclic := by
  refine (isAcyclic_iff combSerreGraph).mpr fun u p hp ↦ ?_
  suffices ∀ (n : ℕ) (v : combSerreGraph.V) (q : combSerreGraph.Path v v),
      q.length = n → Path.IsReduced combSerreGraph q → q = Quiver.Path.nil from
    this p.length u p rfl hp
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro v q hlen hq
    cases q with
    | nil => rfl
    | @cons w _ q₀ f =>
      cases q₀ with
      | nil =>
        exfalso
        have hst := (congrArg combVertEquiv f.property.1).trans
            (congrArg combVertEquiv f.property.2).symm
        rw [combSerreGraph_src_equiv, combSerreGraph_tgt_equiv] at hst
        rcases hdf : combDartEquiv f.val with ⟨m, false | true, false | true⟩
        all_goals rw [hdf] at hst; dsimp only at hst
        · have h1 : m + 1 = m := congrArg Prod.fst hst; omega
        · have h1 : m = m + 1 := congrArg Prod.fst hst; omega
        · exact Bool.true_eq_false_eq_False (congrArg Prod.snd hst)
        · exact Bool.false_ne_true (congrArg Prod.snd hst)
      | @cons z _ q₁ e =>
        by_cases hv_hair : (combVertEquiv v).2 = true
        · exfalso
          obtain ⟨y', g₁, r₁', hr₁', _⟩ :=
            (Quiver.Path.length_ne_zero_iff_eq_comp (q₁.cons e)).mp (by simp)
          have hfg := combSerreGraph_no_hair_turn hv_hair f g₁
          have hwy : w = y' := by rw [← f.property.1, ← g₁.property.2, hfg, combSerreGraph.tgt_rev]
          subst hwy
          have hr₁'_nil : r₁' = Quiver.Path.nil := ih r₁'.length
            (by have hl := congrArg Quiver.Path.length hr₁'
                rw [Quiver.Path.length_comp, Quiver.Path.length_toPath] at hl
                rw [← hlen, Quiver.Path.length_cons]; omega)
            w r₁' rfl ((hr₁' ▸ hq.of_cons combSerreGraph).of_comp_right combSerreGraph)
          subst hr₁'_nil; rw [Quiver.Path.comp_nil] at hr₁'
          have hed : e.val = g₁.val := by
            have hd := congrArg (Path.darts combSerreGraph) hr₁'
            rw [Path.darts_cons, Path.darts_toPath] at hd
            have hl := congrArg List.length hd
            rw [List.length_append, List.length_singleton, List.length_singleton] at hl
            have hnil : Path.darts combSerreGraph q₁ = [] := List.length_eq_zero_iff.mp (by omega)
            rw [hnil, List.nil_append, List.singleton_inj] at hd; exact hd
          exact ((Path.isReduced_cons_cons combSerreGraph q₁ e f).mp hq).2
            (by rw [hed, hfg, combSerreGraph.rev_rev])
        · by_cases hhair : ∃ d ∈ Path.darts combSerreGraph ((q₁.cons e).cons f),
              (combDartEquiv d).2.1 = true
          · exfalso; obtain ⟨d, hd, hd_true⟩ := hhair
            obtain ⟨r₁, r₂, hdecomp⟩ :=
              Path.exists_eq_cons_comp_of_mem_darts combSerreGraph ((q₁.cons e).cons f) hd
            have hendpoint : (combVertEquiv (combSerreGraph.src d)).2 = true ∨
                (combVertEquiv (combSerreGraph.tgt d)).2 = true := by
              rw [combSerreGraph_src_equiv, combSerreGraph_tgt_equiv, hd_true]
              cases (combDartEquiv d).2.2 <;> simp
            rcases hendpoint with hsrc_t | htgt_t
            · cases r₁ with
              | nil => exact hv_hair hsrc_t
              | cons r₁₀ e₀ =>
                exact ((Path.isReduced_cons_cons combSerreGraph r₁₀ e₀
                  (combSerreGraph.dart d)).mp ((hdecomp ▸ hq).of_comp_left combSerreGraph)).2
                  (combSerreGraph_no_hair_turn hsrc_t e₀ (combSerreGraph.dart d))
            · cases r₂ with
              | nil => exact hv_hair htgt_t
              | cons r₂₀ e₂ =>
                obtain ⟨_, g₂, r₂', hr₂', _⟩ :=
                  (Quiver.Path.length_ne_zero_iff_eq_comp (r₂₀.cons e₂)).mp (by simp)
                have heq_path : (q₁.cons e).cons f =
                    (((r₁.cons (combSerreGraph.dart d)).cons g₂).comp r₂') := by
                  rw [hdecomp, hr₂', ← Quiver.Path.comp_assoc, Quiver.Path.comp_toPath_eq_cons]
                exact ((Path.isReduced_cons_cons combSerreGraph r₁
                  (combSerreGraph.dart d) g₂).mp ((heq_path ▸ hq).of_comp_left combSerreGraph)).2
                  (combSerreGraph_no_hair_turn htgt_t (combSerreGraph.dart d) g₂)
          · exfalso; push Not at hhair
            have hspine : ∀ d ∈ Path.darts combSerreGraph ((q₁.cons e).cons f),
                (combDartEquiv d).2.1 = false := fun d hd ↦ by
              have := hhair d hd; cases hd2 : (combDartEquiv d).2.1 <;> simp_all
            have hcoord := combSerreGraph_spine_reduced_coord ((q₁.cons e).cons f) hq hspine f.val
              (by rw [Path.darts_cons]; simp)
            rw [Quiver.Path.length_cons, Quiver.Path.length_cons] at hcoord
            cases (combDartEquiv f.val).2.2 <;> simp at hcoord <;> omega

/-- `combSerreGraph` is a Serre tree. -/
theorem combSerreGraph_isTree : combSerreGraph.IsTree :=
  (isTree_iff combSerreGraph).mpr ⟨combSerreGraph_connected, combSerreGraph_isAcyclic⟩

/-- Translation homomorphism `Multiplicative ℤ →* combSerreGraph.Aut` shifting the integer
coordinate along both the spine and the hairs. -/
def combShift : Multiplicative ℤ →* combSerreGraph.Aut where
  toFun k :=
    { equivV := combVertEquiv.trans (((Equiv.addLeft k.toAdd).prodCongr (Equiv.refl Bool)).trans
        combVertEquiv.symm)
      equivE := combDartEquiv.trans
        (((Equiv.addLeft k.toAdd).prodCongr (Equiv.refl (Bool × Bool))).trans combDartEquiv.symm)
      map_src := fun e ↦ by
        apply combVertEquiv.injective
        simp only [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.prodCongr_apply,
          Equiv.coe_addLeft, Equiv.coe_refl, combSerreGraph_src_equiv]
        rcases combDartEquiv e with ⟨_, false | true, false | true⟩ <;> simp [add_assoc]
      map_rev := fun e ↦ combDartEquiv.injective (by simp [combSerreGraph_rev_equiv]) }
  map_one' := Iso.ext
    (fun (v : ℤ × Bool) ↦ Prod.ext
      (show (1 : Multiplicative ℤ).toAdd + v.1 = v.1 by rw [toAdd_one, zero_add]) rfl)
    (fun (e : ℤ × Bool × Bool) ↦ Prod.ext
      (show (1 : Multiplicative ℤ).toAdd + e.1 = e.1 by rw [toAdd_one, zero_add]) rfl)
  map_mul' x y := Iso.ext
    (fun (v : ℤ × Bool) ↦ Prod.ext
      (show (x * y).toAdd + v.1 = x.toAdd + (y.toAdd + v.1) by rw [toAdd_mul, add_assoc]) rfl)
    (fun (e : ℤ × Bool × Bool) ↦ Prod.ext
      (show (x * y).toAdd + e.1 = x.toAdd + (y.toAdd + e.1) by rw [toAdd_mul, add_assoc]) rfl)

/-- The *comb line* `(Multiplicative ℤ)`-tree: a bi-infinite spine `(n, false)` with a degree-one
hair `(n, true)` at each `n : ℤ`, shifted without inversions by `Multiplicative ℤ`. -/
@[expose] def combLine : GTree.{0, 0} (Multiplicative ℤ) where
  toSerreGraph := combSerreGraph
  isTree := combSerreGraph_isTree
  action := combShift
  action_smul_ne_rev k e h := by
    have hsnd : (combDartEquiv ((combShift k).equivE e)).2.2 =
        (combDartEquiv (combSerreGraph.rev e)).2.2 := congrArg (fun d ↦ (combDartEquiv d).2.2) h
    exact Bool.not_ne_self (combDartEquiv e).2.2 hsnd.symm

/-- Nontriviality of `combLine.V`. -/
instance instNontrivialCombLineV : Nontrivial combLine.V :=
  ⟨⟨combVertEquiv.symm (0, false), combVertEquiv.symm (0, true),
    fun h ↦ Bool.false_ne_true (congrArg (fun v ↦ (combVertEquiv v).2) h)⟩⟩

/-- Every nontrivial element of `Multiplicative ℤ` acts hyperbolically on `combLine`. -/
theorem combLine_isHyperbolic {k : Multiplicative ℤ} (hk : k ≠ 1) : combLine.IsHyperbolic k := by
  refine isHyperbolic_iff.mpr fun v hv ↦ hk (toAdd_eq_zero.mp ?_)
  have h1 : k.toAdd + (combVertEquiv v).1 = (combVertEquiv v).1 :=
    congrArg (fun w ↦ (combVertEquiv w).1) hv
  omega

private theorem combLine_spine_convex :
    combLine.IsConvex {v : combLine.V | (combVertEquiv v).2 = false} :=
  isConvex_iff.mpr fun _ ha _ _ p hp e he ↦ by
    by_contra hsrc
    have hsrc_true : (combVertEquiv (combSerreGraph.src e)).2 = true := by
      cases h : (combVertEquiv (combSerreGraph.src e)).2
      · exact False.elim (hsrc h)
      · rfl
    obtain ⟨q, _, hqr⟩ := Path.exists_eq_cons_comp_of_mem_darts combSerreGraph p he
    cases q with
    | nil => exact hsrc ha
    | cons q₀ e₀ =>
      exact ((Path.isReduced_cons_cons combSerreGraph q₀ e₀ (combSerreGraph.dart e)).mp
        ((hqr ▸ hp).of_comp_left combSerreGraph)).2
        (combSerreGraph_no_hair_turn hsrc_true e₀ (combSerreGraph.dart e))

/-- Negative witness (with hyperbolic element): `combLine` has nontrivial vertex set, hyperbolic
generator `Multiplicative.ofAdd 1`, nonempty `hyperbolicCore`, `hyperbolicCore ≠ Set.univ`, and
is not minimal (`¬ combLine.IsMinimal`). -/
theorem combLine_hyperbolicCore_ne_univ_and_not_isMinimal :
    Nontrivial combLine.V ∧
      combLine.IsHyperbolic (Multiplicative.ofAdd (1 : ℤ)) ∧
      combLine.hyperbolicCore.Nonempty ∧
      combLine.hyperbolicCore ≠ Set.univ ∧
      ¬ combLine.IsMinimal := by
  have hhyp1 : combLine.IsHyperbolic (Multiplicative.ofAdd (1 : ℤ)) :=
    combLine_isHyperbolic (by decide)
  have hne : combLine.hyperbolicCore.Nonempty :=
    combLine.hyperbolicCore_nonempty_iff.mpr ⟨Multiplicative.ofAdd 1, hhyp1⟩
  have hsub : combLine.hyperbolicCore ⊆ {v : combLine.V | (combVertEquiv v).2 = false} :=
    combLine.hyperbolicCore_subset_of_invariant_convex
      ⟨combVertEquiv.symm (0, false), rfl⟩ combLine_spine_convex fun _ _ hv ↦ hv
  have hne_univ : combLine.hyperbolicCore ≠ Set.univ := fun huniv ↦ by
    have hmem : combVertEquiv.symm (0, true) ∈
        {v : combLine.V | (combVertEquiv v).2 = false} :=
      hsub (huniv ▸ Set.mem_univ (combVertEquiv.symm (0, true)))
    exact Bool.false_ne_true hmem.symm
  exact ⟨inferInstance, hhyp1, hne, hne_univ,
    fun hmin ↦ hne_univ ((combLine.isMinimal_iff_hyperbolicCore_eq_univ ⟨_, hhyp1⟩).mp hmin)⟩

end Witnesses

end GTree
end TauCeti
