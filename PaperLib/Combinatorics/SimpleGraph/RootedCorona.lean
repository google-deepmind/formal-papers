module

public import PaperLib.Combinatorics.SpectralGraph.BridgeSpectrum
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.EdgeSide

/-!
# Rooted Corona Products of Simple Graphs

This module develops the foundational theory of the **rooted corona product** (bridge-sum
corona product) `G.rootedCorona H r` of simple graphs `G : SimpleGraph V` and
`H : SimpleGraph W` at a distinguished root `r : W`, carried canonically on `V ⊕ (V × W)`:
adjacency API, canonical embeddings and functorial/singleton isomorphisms, neighborhoods and
finite degrees/edge counts, root bridge and `edgeSide` characterization, single-fiber bridge-join
decomposition via `rootedCoronaRest`, preservation of connectivity/acyclicity/trees, and
concrete finite witnesses.

## Main declarations

- `SimpleGraph.rootedCorona`, `SimpleGraph.rootedCorona_def`,
  `SimpleGraph.rootedCorona_adj_inl_inl`, `SimpleGraph.rootedCorona_adj_inl_inr`,
  `SimpleGraph.rootedCorona_adj_inr_inl`, `SimpleGraph.rootedCorona_adj_inr_inr`,
  `SimpleGraph.instDecidableRelRootedCoronaAdj`.
- `SimpleGraph.Embedding.rootedCoronaInl`, `SimpleGraph.Embedding.rootedCoronaFiber`,
  `SimpleGraph.Iso.rootedCoronaCongr`, `SimpleGraph.rootedCoronaUniqueLeftIso`.
- `SimpleGraph.neighborSet_rootedCorona_inl`, `SimpleGraph.neighborSet_rootedCorona_inr`,
  `SimpleGraph.degree_rootedCorona_inl`, `SimpleGraph.degree_rootedCorona_inr`,
  `SimpleGraph.card_edgeFinset_rootedCorona`.
- `SimpleGraph.isBridge_rootedCorona_inl_inr`,
  `SimpleGraph.mem_edgeSide_rootedCorona_inr_inl_exists`,
  `SimpleGraph.edgeSide_rootedCorona_inr_inl`,
  `SimpleGraph.card_edgeSide_rootedCorona_inr_inl`,
  `SimpleGraph.isAcyclic_induce_edgeSide_rootedCorona_inr_inl`,
  `SimpleGraph.rootedCoronaRest`, `SimpleGraph.rootedCoronaBridgeJoinIso`,
  `SimpleGraph.rootedCoronaRestInduceNeInlIso`, `SimpleGraph.Connected.rootedCoronaRest`.
- `SimpleGraph.Preconnected.rootedCorona`, `SimpleGraph.Connected.rootedCorona`,
  `SimpleGraph.IsAcyclic.rootedCorona`, `SimpleGraph.IsTree.rootedCorona`.
- Concrete witnesses `SimpleGraph.connected_top_fin_three_rootedCorona_pathGraph_two`,
  `SimpleGraph.isTree_pathGraph_two_rootedCorona_pathGraph_two`, and companion lemmas.

## References

* Kerry Seekamp, *Orbits of toric promotion on bridge sums*, arXiv:2512.00692 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Definition and Adjacency API -/

section Definition

variable {V W : Type*}

/-- The **rooted corona product** (bridge-sum corona product) `G.rootedCorona H r` of simple
graphs `G : SimpleGraph V` and `H : SimpleGraph W` at root `r : W`, carried on `V ⊕ (V × W)`.
It places one copy of `G` on `Sum.inl` and one fiber copy `{u} × W` of `H` for each `u : V`,
connecting `.inl u` only to the root vertex `.inr (u, r)` of its fiber by a root bridge edge. -/
def rootedCorona (G : SimpleGraph V) (H : SimpleGraph W) (r : W) :
    SimpleGraph (V ⊕ (V × W)) where
  Adj
    | .inl u, .inl v => G.Adj u v
    | .inl u, .inr p => u = p.1 ∧ p.2 = r
    | .inr p, .inl v => p.1 = v ∧ p.2 = r
    | .inr p, .inr q => p.1 = q.1 ∧ H.Adj p.2 q.2
  symm.symm
    | .inl _, .inl _ => G.adj_symm
    | .inl _, .inr _ => fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2⟩
    | .inr _, .inl _ => fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2⟩
    | .inr _, .inr _ => fun ⟨h1, h2⟩ ↦ ⟨h1.symm, H.adj_symm h2⟩
  loopless.irrefl
    | .inl u => G.loopless.irrefl u
    | .inr p => fun ⟨_, hw⟩ ↦ H.loopless.irrefl p.2 hw

/-- Definitional unfolding of adjacency in `SimpleGraph.rootedCorona`. -/
theorem rootedCorona_def (G : SimpleGraph V) (H : SimpleGraph W) (r : W) :
    (G.rootedCorona H r).Adj = fun x y ↦ match x, y with
      | .inl u, .inl v => G.Adj u v
      | .inl u, .inr p => u = p.1 ∧ p.2 = r
      | .inr p, .inl v => p.1 = v ∧ p.2 = r
      | .inr p, .inr q => p.1 = q.1 ∧ H.Adj p.2 q.2 := rfl

section AdjLemmas

variable {G : SimpleGraph V} {H : SimpleGraph W} {r : W}

@[simp, grind =]
theorem rootedCorona_adj_inl_inl {u v : V} :
    (G.rootedCorona H r).Adj (.inl u) (.inl v) ↔ G.Adj u v := Iff.rfl

@[simp, grind =]
theorem rootedCorona_adj_inl_inr {u : V} {p : V × W} :
    (G.rootedCorona H r).Adj (.inl u) (.inr p) ↔ u = p.1 ∧ p.2 = r := Iff.rfl

@[simp, grind =]
theorem rootedCorona_adj_inr_inl {p : V × W} {v : V} :
    (G.rootedCorona H r).Adj (.inr p) (.inl v) ↔ p.1 = v ∧ p.2 = r := Iff.rfl

@[simp, grind =]
theorem rootedCorona_adj_inr_inr {p q : V × W} :
    (G.rootedCorona H r).Adj (.inr p) (.inr q) ↔ p.1 = q.1 ∧ H.Adj p.2 q.2 := Iff.rfl

end AdjLemmas

/-- Adjacency in `G.rootedCorona H r` is decidable when vertex equality and factor adjacencies are
decidable. -/
instance instDecidableRelRootedCoronaAdj [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (r : W) :
    DecidableRel (G.rootedCorona H r).Adj
  | .inl u, .inl v => ‹DecidableRel G.Adj› u v
  | .inl u, .inr p => inferInstanceAs <| Decidable (u = p.1 ∧ p.2 = r)
  | .inr p, .inl v => inferInstanceAs <| Decidable (p.1 = v ∧ p.2 = r)
  | .inr p, .inr q => inferInstanceAs <| Decidable (p.1 = q.1 ∧ H.Adj p.2 q.2)

end Definition

/-! ### 2. Canonical Embeddings and Isomorphisms -/

section EmbeddingsAndIsos

variable {V V' V'' W W' W'' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
  {G'' : SimpleGraph V''} {H : SimpleGraph W} {H' : SimpleGraph W'} {H'' : SimpleGraph W''}

/-- Canonical induced graph embedding of the base graph `G` into `G.rootedCorona H r`. -/
def Embedding.rootedCoronaInl (G : SimpleGraph V) (H : SimpleGraph W) (r : W) :
    G ↪g G.rootedCorona H r where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := Iff.rfl

@[simp, grind =]
theorem Embedding.rootedCoronaInl_apply (G : SimpleGraph V) (H : SimpleGraph W) (r : W) (u : V) :
    Embedding.rootedCoronaInl G H r u = .inl u := rfl

/-- Canonical induced graph embedding of the `u`-fiber copy of `H` into `G.rootedCorona H r`. -/
def Embedding.rootedCoronaFiber (G : SimpleGraph V) (H : SimpleGraph W) (r : W) (u : V) :
    H ↪g G.rootedCorona H r where
  toFun w := .inr (u, w)
  inj' := Sum.inr_injective.comp (Prod.mk_right_injective u)
  map_rel_iff' {_ _} := by simp

@[simp, grind =]
theorem Embedding.rootedCoronaFiber_apply (G : SimpleGraph V) (H : SimpleGraph W) (r : W)
    (u : V) (w : W) :
    Embedding.rootedCoronaFiber G H r u w = .inr (u, w) := rfl

/-- Functorial congruence isomorphism `G.rootedCorona H r ≃g G'.rootedCorona H' (e₂ r)` induced
by graph isomorphisms `e₁ : G ≃g G'` and `e₂ : H ≃g H'`. -/
def Iso.rootedCoronaCongr (e₁ : G ≃g G') (e₂ : H ≃g H') (r : W) :
    G.rootedCorona H r ≃g G'.rootedCorona H' (e₂ r) where
  toEquiv := e₁.toEquiv.sumCongr (e₁.toEquiv.prodCongr e₂.toEquiv)
  map_rel_iff' {x y} := by
    rcases x with u | ⟨u, w⟩ <;> rcases y with v | ⟨v, z⟩ <;>
      simp [e₁.map_adj_iff, e₂.map_adj_iff]

@[simp, grind =]
theorem Iso.rootedCoronaCongr_apply_inl (e₁ : G ≃g G') (e₂ : H ≃g H') (r : W) (u : V) :
    Iso.rootedCoronaCongr e₁ e₂ r (.inl u) = .inl (e₁ u) := rfl

@[simp, grind =]
theorem Iso.rootedCoronaCongr_apply_inr (e₁ : G ≃g G') (e₂ : H ≃g H') (r : W) (p : V × W) :
    Iso.rootedCoronaCongr e₁ e₂ r (.inr p) = .inr (e₁ p.1, e₂ p.2) := rfl

@[simp, grind =]
theorem Iso.rootedCoronaCongr_symm (e₁ : G ≃g G') (e₂ : H ≃g H') (r : W)
    (x : V' ⊕ (V' × W')) :
    (Iso.rootedCoronaCongr e₁ e₂ r).symm x =
      Iso.rootedCoronaCongr e₁.symm e₂.symm (e₂ r) x := by
  rcases x with _ | ⟨_, _⟩ <;> rfl

theorem Iso.rootedCoronaCongr_symm_apply_inl (e₁ : G ≃g G') (e₂ : H ≃g H') (r : W) (v : V') :
    (Iso.rootedCoronaCongr e₁ e₂ r).symm (.inl v) = .inl (e₁.symm v) := rfl

theorem Iso.rootedCoronaCongr_symm_apply_inr (e₁ : G ≃g G') (e₂ : H ≃g H') (r : W)
    (q : V' × W') :
    (Iso.rootedCoronaCongr e₁ e₂ r).symm (.inr q) = .inr (e₁.symm q.1, e₂.symm q.2) := rfl

@[simp]
theorem Iso.rootedCoronaCongr_refl (G : SimpleGraph V) (H : SimpleGraph W) (r : W) :
    Iso.rootedCoronaCongr (Iso.refl (G := G)) (Iso.refl (G := H)) r = Iso.refl := by
  ext (u | ⟨u, w⟩) <;> rfl

theorem Iso.rootedCoronaCongr_trans (e₁ : G ≃g G') (e₂ : H ≃g H')
    (f₁ : G' ≃g G'') (f₂ : H' ≃g H'') (r : W) :
    (Iso.rootedCoronaCongr e₁ e₂ r).trans (Iso.rootedCoronaCongr f₁ f₂ (e₂ r)) =
      Iso.rootedCoronaCongr (e₁.trans f₁) (e₂.trans f₂) r := by
  ext (u | ⟨u, w⟩) <;> rfl

/-- When the base vertex type `V` is a singleton (`Unique V`), `G.rootedCorona H r` is
canonically isomorphic to the bridge join `bridgeJoin G H default r`. -/
def rootedCoronaUniqueLeftIso [Unique V] (G : SimpleGraph V) (H : SimpleGraph W) (r : W) :
    G.rootedCorona H r ≃g bridgeJoin G H default r where
  toEquiv :=
    { toFun
        | .inl u => .inl u
        | .inr p => .inr p.2
      invFun
        | .inl u => .inl u
        | .inr w => .inr (default, w)
      left_inv
        | .inl _ => rfl
        | .inr (u, w) => by simp [Subsingleton.elim u default]
      right_inv
        | .inl _ => rfl
        | .inr _ => rfl }
  map_rel_iff' {x y} := by
    rcases x with u | ⟨u, w⟩ <;> rcases y with v | ⟨v, z⟩ <;>
      simp [Subsingleton.elim u default, Subsingleton.elim v default]

@[simp, grind =]
theorem rootedCoronaUniqueLeftIso_apply_inl [Unique V] (G : SimpleGraph V) (H : SimpleGraph W)
    (r : W) (u : V) :
    rootedCoronaUniqueLeftIso G H r (.inl u) = .inl u := rfl

@[simp, grind =]
theorem rootedCoronaUniqueLeftIso_apply_inr [Unique V] (G : SimpleGraph V) (H : SimpleGraph W)
    (r : W) (p : V × W) :
    rootedCoronaUniqueLeftIso G H r (.inr p) = .inr p.2 := rfl

@[simp, grind =]
theorem rootedCoronaUniqueLeftIso_symm_apply_inl [Unique V] (G : SimpleGraph V)
    (H : SimpleGraph W) (r : W) (u : V) :
    (rootedCoronaUniqueLeftIso G H r).symm (.inl u) = .inl u := rfl

@[simp, grind =]
theorem rootedCoronaUniqueLeftIso_symm_apply_inr [Unique V] (G : SimpleGraph V)
    (H : SimpleGraph W) (r : W) (w : W) :
    (rootedCoronaUniqueLeftIso G H r).symm (.inr w) = .inr (default, w) := rfl

end EmbeddingsAndIsos

/-! ### 3. Neighborhoods, Degrees, and Edge Cardinality -/

section NeighborhoodsAndDegrees

variable {V W : Type*}

/-- Open neighborhood of a base vertex `.inl u` in `G.rootedCorona H r`. -/
theorem neighborSet_rootedCorona_inl (G : SimpleGraph V) (H : SimpleGraph W) (r : W) (u : V) :
    (G.rootedCorona H r).neighborSet (.inl u) =
      insert (.inr (u, r)) (Sum.inl '' G.neighborSet u) := by
  ext (v | ⟨v, w⟩) <;> simp [mem_neighborSet, eq_comm]

/-- Open neighborhood of a fiber vertex `.inr p` in `G.rootedCorona H r`. -/
theorem neighborSet_rootedCorona_inr (G : SimpleGraph V) (H : SimpleGraph W) (r : W)
    (p : V × W) :
    (G.rootedCorona H r).neighborSet (.inr p) =
      {x : V ⊕ (V × W) | p.2 = r ∧ x = .inl p.1} ∪
        (fun w ↦ (Sum.inr (p.1, w) : V ⊕ (V × W))) '' H.neighborSet p.2 := by
  ext (v | ⟨v, w⟩) <;> simp [mem_neighborSet, eq_comm] <;> tauto

/-- Open neighborhood of a fiber root vertex `.inr (u, r)` in `G.rootedCorona H r`. -/
theorem neighborSet_rootedCorona_inr_root (G : SimpleGraph V) (H : SimpleGraph W) (r : W)
    (u : V) :
    (G.rootedCorona H r).neighborSet (.inr (u, r)) =
      insert (.inl u) ((fun w ↦ (Sum.inr (u, w) : V ⊕ (V × W))) '' H.neighborSet r) := by
  ext (v | ⟨v, w⟩) <;> simp [mem_neighborSet, eq_comm]; tauto

/-- Open neighborhood of a non-root fiber vertex `.inr (u, w)` (`w ≠ r`)
in `G.rootedCorona H r`. -/
theorem neighborSet_rootedCorona_inr_of_ne (G : SimpleGraph V) (H : SimpleGraph W) {r w : W}
    (hw : w ≠ r) (u : V) :
    (G.rootedCorona H r).neighborSet (.inr (u, w)) =
      (fun z ↦ (Sum.inr (u, z) : V ⊕ (V × W))) '' H.neighborSet w := by
  ext (v | ⟨v, z⟩) <;> simp [mem_neighborSet, hw, eq_comm]; tauto

section Finite

variable [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
  (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- Neighbor finset of a base vertex `.inl u` in `G.rootedCorona H r`. -/
theorem neighborFinset_rootedCorona_inl (r : W) (u : V) :
    (G.rootedCorona H r).neighborFinset (.inl u) =
      insert (.inr (u, r)) ((G.neighborFinset u).map ⟨Sum.inl, Sum.inl_injective⟩) := by
  ext (v | ⟨v, w⟩) <;> simp [eq_comm]

/-- Neighbor finset of a fiber vertex `.inr p` in `G.rootedCorona H r`. -/
theorem neighborFinset_rootedCorona_inr (r : W) (p : V × W) :
    (G.rootedCorona H r).neighborFinset (.inr p) =
      if p.2 = r then
        insert (.inl p.1) ((H.neighborFinset p.2).map
          ⟨fun w ↦ .inr (p.1, w), Sum.inr_injective.comp (Prod.mk_right_injective p.1)⟩)
      else
        (H.neighborFinset p.2).map
          ⟨fun w ↦ .inr (p.1, w), Sum.inr_injective.comp (Prod.mk_right_injective p.1)⟩ := by
  ext (v | ⟨v, w⟩) <;> by_cases hpr : p.2 = r <;> simp [hpr, eq_comm, and_comm]

/-- Degree of a base vertex `.inl u` in `G.rootedCorona H r`: `G.degree u + 1`. -/
theorem degree_rootedCorona_inl (r : W) (u : V) :
    (G.rootedCorona H r).degree (.inl u) = G.degree u + 1 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_rootedCorona_inl,
    Finset.card_insert_of_notMem (by simp), Finset.card_map, card_neighborFinset_eq_degree]

/-- Degree of a fiber vertex `.inr p` in `G.rootedCorona H r`: `H.degree p.2 + 1` at the root
`p.2 = r` and `H.degree p.2` otherwise. -/
theorem degree_rootedCorona_inr (r : W) (p : V × W) :
    (G.rootedCorona H r).degree (.inr p) =
      if p.2 = r then H.degree p.2 + 1 else H.degree p.2 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_rootedCorona_inr]
  split_ifs with hpr
  · rw [Finset.card_insert_of_notMem (by simp), Finset.card_map, card_neighborFinset_eq_degree]
  · rw [Finset.card_map, card_neighborFinset_eq_degree]

/-- Finite edge-count identity for `G.rootedCorona H r`. -/
theorem card_edgeFinset_rootedCorona (r : W) :
    (G.rootedCorona H r).edgeFinset.card =
      G.edgeFinset.card + Fintype.card V * (H.edgeFinset.card + 1) := by
  have hsum := (G.rootedCorona H r).sum_degrees_eq_twice_card_edges
  have hG := G.sum_degrees_eq_twice_card_edges
  have hH := H.sum_degrees_eq_twice_card_edges
  have hdeg : ∑ x : V ⊕ (V × W), (G.rootedCorona H r).degree x =
      (∑ u : V, (G.degree u + 1)) +
        ∑ u : V, ∑ w : W, (if w = r then H.degree w + 1 else H.degree w) := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun u _ ↦ G.degree_rootedCorona_inl H r u)
      (Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦
        G.degree_rootedCorona_inr H r (u, w))
  have hfib : ∑ w : W, (if w = r then H.degree w + 1 else H.degree w) =
      (∑ w : W, H.degree w) + 1 := by
    calc
      ∑ w : W, (if w = r then H.degree w + 1 else H.degree w)
          = ∑ w : W, (H.degree w + if w = r then 1 else 0) :=
        Finset.sum_congr rfl fun w _ ↦ by split_ifs <;> simp
      _ = (∑ w : W, H.degree w) + 1 := by
        simp [Finset.sum_add_distrib]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    hfib] at hdeg
  rw [hsum, hG, hH] at hdeg
  nlinarith

end Finite

end NeighborhoodsAndDegrees

/-! ### 4. Bridges, Edge Sides, and Single-Fiber Bridge-Join Decomposition -/

section BridgeAndDecomposition

variable {V W : Type*}

private def inRootedFiber (u : V) : V ⊕ (V × W) → Prop
  | .inl _ => False
  | .inr p => p.1 = u

private lemma reachable_deleteEdges_inRootedFiber_iff {G : SimpleGraph V} {H : SimpleGraph W}
    {r : W} {u : V} {x y : V ⊕ (V × W)}
    (h : ((G.rootedCorona H r).deleteEdges {s(.inl u, .inr (u, r))}).Reachable x y) :
    inRootedFiber u x ↔ inRootedFiber u y := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Iff.rfl
  | @cons a b c hab _ ih =>
    obtain ⟨hadj, hne⟩ := deleteEdges_adj.mp hab
    have hstep : inRootedFiber u a ↔ inRootedFiber u b := by
      rcases a with a | ⟨a, wa⟩ <;> rcases b with b | ⟨b, wb⟩
      · exact Iff.rfl
      · simp only [rootedCorona_adj_inl_inr] at hadj
        obtain ⟨hab', hwb⟩ := hadj
        have hau : a ≠ u := by
          rintro rfl
          exact hne (by rw [hab', hwb]; exact Set.mem_singleton _)
        have hbu : b ≠ u := hab' ▸ hau
        simp [inRootedFiber, hbu]
      · simp only [rootedCorona_adj_inr_inl] at hadj
        obtain ⟨hab', hwa⟩ := hadj
        have hbu : b ≠ u := by
          rintro rfl
          exact hne (by rw [← hab', hwa, Sym2.eq_swap]; exact Set.mem_singleton _)
        have hau : a ≠ u := hab'.symm ▸ hbu
        simp [inRootedFiber, hau]
      · obtain ⟨rfl, _⟩ := hadj
        exact Iff.rfl
    exact hstep.trans ih

/-- Every root cross-edge `s(.inl u, .inr (u, r))` in `G.rootedCorona H r` is a bridge. -/
theorem isBridge_rootedCorona_inl_inr (G : SimpleGraph V) (H : SimpleGraph W) (r : W) (u : V) :
    (G.rootedCorona H r).IsBridge s(.inl u, .inr (u, r)) := by
  refine isBridge_iff.mpr fun h ↦ ?_
  have hiff := reachable_deleteEdges_inRootedFiber_iff h
  simp [inRootedFiber] at hiff

/-- Every vertex in the fiber side of `s(.inr (u, r), .inl u)` lies in the `u`-fiber. -/
theorem mem_edgeSide_rootedCorona_inr_inl_exists [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (r : W) (u : V) {x : V ⊕ (V × W)}
    (hx : x ∈ (G.rootedCorona H r).edgeSide (.inr (u, r)) (.inl u)) :
    ∃ w : W, x = .inr (u, w) := by
  rw [mem_edgeSide, Sym2.eq_swap] at hx
  have hx' : inRootedFiber u x :=
    (reachable_deleteEdges_inRootedFiber_iff hx).mp (by simp [inRootedFiber])
  rcases x with _ | ⟨v, w⟩
  · simp [inRootedFiber] at hx'
  · simp only [inRootedFiber] at hx'
    exact ⟨w, by subst hx'; rfl⟩

/-- When `H` is preconnected, the fiber side of the root bridge `s(.inr (u, r), .inl u)` in
`G.rootedCorona H r` is precisely the `u`-fiber. -/
theorem edgeSide_rootedCorona_inr_inl [Fintype V] [Fintype W] (G : SimpleGraph V)
    {H : SimpleGraph W} (hH : H.Preconnected) (r : W) (u : V) :
    (G.rootedCorona H r).edgeSide (.inr (u, r)) (.inl u) =
      Finset.univ.map ⟨fun w ↦ .inr (u, w), fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2⟩ := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨w, rfl⟩ := mem_edgeSide_rootedCorona_inr_inl_exists G H r u hx
    exact Finset.mem_map.mpr ⟨w, Finset.mem_univ w, rfl⟩
  · obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hx
    rw [mem_edgeSide]
    obtain ⟨p⟩ := hH r w
    have hwalk : ∀ {a b : W} (q : H.Walk a b),
        ((G.rootedCorona H r).deleteEdges {s(.inr (u, r), .inl u)}).Reachable
          (.inr (u, a)) (.inr (u, b)) := by
      intro a b q
      induction q with
      | nil => exact .rfl
      | @cons a b c hab _ ih =>
        refine Reachable.trans (Adj.reachable (deleteEdges_adj.mpr ⟨by simp [hab], ?_⟩)) ih
        intro heq
        rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq
        rcases heq with ⟨_, hbad⟩ | ⟨hbad, _⟩ <;> cases hbad
    exact hwalk p

/-- When `H` is preconnected, the fiber side of the root bridge `s(.inr (u, r), .inl u)` has
cardinality `Fintype.card W`. -/
theorem card_edgeSide_rootedCorona_inr_inl [Fintype V] [Fintype W] (G : SimpleGraph V)
    {H : SimpleGraph W} (hH : H.Preconnected) (r : W) (u : V) :
    ((G.rootedCorona H r).edgeSide (.inr (u, r)) (.inl u)).card = Fintype.card W := by
  rw [edgeSide_rootedCorona_inr_inl G hH r u, Finset.card_map, Finset.card_univ]

/-- Whenever `H` is acyclic, the subgraph induced on the fiber side of `s(.inr (u, r), .inl u)` in
`G.rootedCorona H r` is acyclic. -/
theorem isAcyclic_induce_edgeSide_rootedCorona_inr_inl [Fintype V] [Fintype W]
    (G : SimpleGraph V) {H : SimpleGraph W} (hH : H.IsAcyclic) (r : W) (u : V) :
    ((G.rootedCorona H r).induce
      (((G.rootedCorona H r).edgeSide (.inr (u, r)) (.inl u) : Finset (V ⊕ (V × W))) :
        Set (V ⊕ (V × W)))).IsAcyclic := by
  let emb :
      (G.rootedCorona H r).induce
        (((G.rootedCorona H r).edgeSide (.inr (u, r)) (.inl u) : Finset (V ⊕ (V × W))) :
          Set (V ⊕ (V × W))) ↪g H :=
    { toFun x := match x.val with
        | .inl _ => r
        | .inr p => p.2
      inj' x y hxy := by
        dsimp only at hxy
        obtain ⟨wx, hwx⟩ := mem_edgeSide_rootedCorona_inr_inl_exists G H r u x.property
        obtain ⟨wy, hwy⟩ := mem_edgeSide_rootedCorona_inr_inl_exists G H r u y.property
        apply Subtype.ext
        rw [hwx, hwy] at hxy ⊢
        simp only at hxy
        rw [hxy]
      map_rel_iff' {x y} := by
        obtain ⟨wx, hwx⟩ := mem_edgeSide_rootedCorona_inr_inl_exists G H r u x.property
        obtain ⟨wy, hwy⟩ := mem_edgeSide_rootedCorona_inr_inl_exists G H r u y.property
        simp [hwx, hwy] }
  exact hH.embedding emb

/-- When `H` is preconnected, the subgraph of `G.rootedCorona H r` induced on the fiber side of
`s(.inr (u, r), .inl u)` is canonically isomorphic to `H`. -/
def induceEdgeSideRootedCoronaIso [Fintype V] [Fintype W] (G : SimpleGraph V)
    {H : SimpleGraph W} (hH : H.Preconnected) (r : W) (u : V) :
    (G.rootedCorona H r).induce
      (((G.rootedCorona H r).edgeSide (.inr (u, r)) (.inl u) : Finset (V ⊕ (V × W))) :
        Set (V ⊕ (V × W))) ≃g H where
  toEquiv :=
    { toFun x := match x.val with
        | .inl _ => r
        | .inr p => p.2
      invFun w := ⟨.inr (u, w), by
        rw [Finset.mem_coe, edgeSide_rootedCorona_inr_inl G hH r u]
        exact Finset.mem_map.mpr ⟨w, Finset.mem_univ w, rfl⟩⟩
      left_inv x := by
        obtain ⟨w, hw⟩ := mem_edgeSide_rootedCorona_inr_inl_exists G H r u x.property
        apply Subtype.ext
        simp [hw]
      right_inv w := rfl }
  map_rel_iff' {x y} := by
    obtain ⟨wx, hwx⟩ := mem_edgeSide_rootedCorona_inr_inl_exists G H r u x.property
    obtain ⟨wy, hwy⟩ := mem_edgeSide_rootedCorona_inr_inl_exists G H r u y.property
    simp [hwx, hwy]

@[grind =]
theorem induceEdgeSideRootedCoronaIso_symm_apply [Fintype V] [Fintype W] (G : SimpleGraph V)
    {H : SimpleGraph W} (hH : H.Preconnected) (r : W) (u : V) (w : W) :
    ((induceEdgeSideRootedCoronaIso G hH r u).symm w : V ⊕ (V × W)) = .inr (u, w) := rfl

/-- When `H` is a tree, the subgraph induced on the fiber side of `s(.inr (u, r), .inl u)` in
`G.rootedCorona H r` is a tree. -/
theorem isTree_induce_edgeSide_rootedCorona_inr_inl [Fintype V] [Fintype W]
    (G : SimpleGraph V) {H : SimpleGraph W} (hH : H.IsTree) (r : W) (u : V) :
    ((G.rootedCorona H r).induce
      (((G.rootedCorona H r).edgeSide (.inr (u, r)) (.inl u) : Finset (V ⊕ (V × W))) :
        Set (V ⊕ (V × W)))).IsTree :=
  (induceEdgeSideRootedCoronaIso G hH.connected.preconnected r u).isTree_iff.mpr hH

/-- The rooted corona of `G` and `H` at root `r` with the `u`-fiber omitted, carried on
`V ⊕ ({v : V // v ≠ u} × W)`. -/
def rootedCoronaRest (G : SimpleGraph V) (H : SimpleGraph W) (r : W) (u : V) :
    SimpleGraph (V ⊕ ({v : V // v ≠ u} × W)) where
  Adj
    | .inl a, .inl b => G.Adj a b
    | .inl a, .inr p => a = p.1.val ∧ p.2 = r
    | .inr p, .inl b => p.1.val = b ∧ p.2 = r
    | .inr p, .inr q => p.1 = q.1 ∧ H.Adj p.2 q.2
  symm.symm
    | .inl _, .inl _ => G.adj_symm
    | .inl _, .inr _ => fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2⟩
    | .inr _, .inl _ => fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2⟩
    | .inr _, .inr _ => fun ⟨h1, h2⟩ ↦ ⟨h1.symm, H.adj_symm h2⟩
  loopless.irrefl
    | .inl v => G.loopless.irrefl v
    | .inr p => fun ⟨_, hw⟩ ↦ H.loopless.irrefl p.2 hw

/-- Definitional unfolding of adjacency in `SimpleGraph.rootedCoronaRest`. -/
theorem rootedCoronaRest_def (G : SimpleGraph V) (H : SimpleGraph W) (r : W) (u : V) :
    (G.rootedCoronaRest H r u).Adj = fun x y ↦ match x, y with
      | .inl a, .inl b => G.Adj a b
      | .inl a, .inr p => a = p.1.val ∧ p.2 = r
      | .inr p, .inl b => p.1.val = b ∧ p.2 = r
      | .inr p, .inr q => p.1 = q.1 ∧ H.Adj p.2 q.2 := rfl

section RestAdjLemmas

variable {G : SimpleGraph V} {H : SimpleGraph W} {r : W} {u : V}

@[simp, grind =]
theorem rootedCoronaRest_adj_inl_inl {a b : V} :
    (G.rootedCoronaRest H r u).Adj (.inl a) (.inl b) ↔ G.Adj a b := Iff.rfl

@[simp, grind =]
theorem rootedCoronaRest_adj_inl_inr {a : V} {p : {v : V // v ≠ u} × W} :
    (G.rootedCoronaRest H r u).Adj (.inl a) (.inr p) ↔ a = p.1.val ∧ p.2 = r := Iff.rfl

@[simp, grind =]
theorem rootedCoronaRest_adj_inr_inl {p : {v : V // v ≠ u} × W} {b : V} :
    (G.rootedCoronaRest H r u).Adj (.inr p) (.inl b) ↔ p.1.val = b ∧ p.2 = r := Iff.rfl

@[simp, grind =]
theorem rootedCoronaRest_adj_inr_inr {p q : {v : V // v ≠ u} × W} :
    (G.rootedCoronaRest H r u).Adj (.inr p) (.inr q) ↔ p.1 = q.1 ∧ H.Adj p.2 q.2 := Iff.rfl

end RestAdjLemmas

/-- Adjacency in `G.rootedCoronaRest H r u` is decidable when vertex equality and factor
adjacencies are decidable. -/
instance instDecidableRelRootedCoronaRestAdj [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (r : W) (u : V) :
    DecidableRel (G.rootedCoronaRest H r u).Adj
  | .inl a, .inl b => ‹DecidableRel G.Adj› a b
  | .inl a, .inr p => inferInstanceAs <| Decidable (a = p.1.val ∧ p.2 = r)
  | .inr p, .inl b => inferInstanceAs <| Decidable (p.1.val = b ∧ p.2 = r)
  | .inr p, .inr q => inferInstanceAs <| Decidable (p.1 = q.1 ∧ H.Adj p.2 q.2)

/-- Canonical induced graph embedding of `G.rootedCoronaRest H r u` into `G.rootedCorona H r`. -/
def Embedding.rootedCoronaRest (G : SimpleGraph V) (H : SimpleGraph W) (r : W) (u : V) :
    G.rootedCoronaRest H r u ↪g G.rootedCorona H r where
  toFun := Sum.map id fun p ↦ (p.1.val, p.2)
  inj' := Sum.map_injective.mpr ⟨Function.injective_id, fun ⟨⟨a, ha⟩, wa⟩ ⟨⟨b, hb⟩, wb⟩ h ↦ by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Subtype.ext h.1) h.2⟩
  map_rel_iff' {x y} := by
    rcases x with a | ⟨⟨a, ha⟩, wa⟩ <;> rcases y with b | ⟨⟨b, hb⟩, wb⟩ <;>
      simp [Subtype.ext_iff]

@[simp, grind =]
theorem Embedding.rootedCoronaRest_apply_inl (G : SimpleGraph V) (H : SimpleGraph W) (r : W)
    (u v : V) :
    Embedding.rootedCoronaRest G H r u (.inl v) = .inl v := rfl

@[simp, grind =]
theorem Embedding.rootedCoronaRest_apply_inr (G : SimpleGraph V) (H : SimpleGraph W) (r : W)
    (u : V) (p : {v : V // v ≠ u} × W) :
    Embedding.rootedCoronaRest G H r u (.inr p) = .inr (p.1.val, p.2) := rfl

/-- Single-fiber bridge-join decomposition of `G.rootedCorona H r` at base vertex `u`: splitting
off the `u`-fiber identifies `G.rootedCorona H r` with the bridge join of
`G.rootedCoronaRest H r u` and `H` across the edge joining `.inl u` to `r`. -/
def rootedCoronaBridgeJoinIso [DecidableEq V] (G : SimpleGraph V) (H : SimpleGraph W)
    (r : W) (u : V) :
    G.rootedCorona H r ≃g bridgeJoin (G.rootedCoronaRest H r u) H (.inl u) r where
  toEquiv :=
    { toFun
        | .inl v => .inl (.inl v)
        | .inr (v, w) => if h : v = u then .inr w else .inl (.inr (⟨v, h⟩, w))
      invFun
        | .inl (.inl v) => .inl v
        | .inl (.inr p) => .inr (p.1.val, p.2)
        | .inr w => .inr (u, w)
      left_inv
        | .inl _ => rfl
        | .inr (v, w) => by
          by_cases h : v = u
          · subst h; simp
          · simp [h]
      right_inv
        | .inl (.inl _) => rfl
        | .inl (.inr (⟨v, hv⟩, w)) => by simp [hv]
        | .inr _ => by simp }
  map_rel_iff' {x y} := by
    rcases x with a | ⟨a, wa⟩ <;> rcases y with b | ⟨b, wb⟩
    · simp
    · by_cases hb : b = u
      · subst hb; simp
      · simp [hb]
    · by_cases ha : a = u
      · subst ha
        simp only [Equiv.coe_fn_mk, ↓reduceDIte, bridgeJoin_adj_inr_inl, Sum.inl.injEq,
          rootedCorona_adj_inr_inl, and_congr_left_iff]
        exact fun _ ↦ eq_comm
      · simp [ha]
    · by_cases ha : a = u <;> by_cases hb : b = u
      · subst ha; subst hb; simp
      · subst ha; simp [hb, Ne.symm hb]
      · subst hb; simp [ha]
      · simp [ha, hb, Subtype.ext_iff]

@[simp, grind =]
theorem rootedCoronaBridgeJoinIso_apply_inl [DecidableEq V] (G : SimpleGraph V)
    (H : SimpleGraph W) (r : W) (u v : V) :
    G.rootedCoronaBridgeJoinIso H r u (.inl v) = .inl (.inl v) := rfl

@[simp, grind =]
theorem rootedCoronaBridgeJoinIso_apply_inr [DecidableEq V] (G : SimpleGraph V)
    (H : SimpleGraph W) (r : W) (u : V) (p : V × W) :
    G.rootedCoronaBridgeJoinIso H r u (.inr p) =
      if h : p.1 = u then .inr p.2 else .inl (.inr (⟨p.1, h⟩, p.2)) := rfl

theorem rootedCoronaBridgeJoinIso_apply_inr_self [DecidableEq V] (G : SimpleGraph V)
    (H : SimpleGraph W) (r : W) (u : V) (w : W) :
    G.rootedCoronaBridgeJoinIso H r u (.inr (u, w)) = .inr w := by
  simp

theorem rootedCoronaBridgeJoinIso_apply_inr_of_ne [DecidableEq V] (G : SimpleGraph V)
    (H : SimpleGraph W) (r : W) {u v : V} (hv : v ≠ u) (w : W) :
    G.rootedCoronaBridgeJoinIso H r u (.inr (v, w)) = .inl (.inr (⟨v, hv⟩, w)) := by
  simp [hv]

@[simp, grind =]
theorem rootedCoronaBridgeJoinIso_symm_apply_inl_inl [DecidableEq V] (G : SimpleGraph V)
    (H : SimpleGraph W) (r : W) (u v : V) :
    (G.rootedCoronaBridgeJoinIso H r u).symm (.inl (.inl v)) = .inl v := rfl

@[simp, grind =]
theorem rootedCoronaBridgeJoinIso_symm_apply_inl_inr [DecidableEq V] (G : SimpleGraph V)
    (H : SimpleGraph W) (r : W) (u : V) (p : {v : V // v ≠ u} × W) :
    (G.rootedCoronaBridgeJoinIso H r u).symm (.inl (.inr p)) = .inr (p.1.val, p.2) := rfl

@[simp, grind =]
theorem rootedCoronaBridgeJoinIso_symm_apply_inr [DecidableEq V] (G : SimpleGraph V)
    (H : SimpleGraph W) (r : W) (u : V) (w : W) :
    (G.rootedCoronaBridgeJoinIso H r u).symm (.inr w) = .inr (u, w) := rfl

/-- Deleting the root attachment vertex `.inl u` from `G.rootedCoronaRest H r u` yields a graph
canonically isomorphic to `(G.induce {v | v ≠ u}).rootedCorona H r`. -/
def rootedCoronaRestInduceNeInlIso (G : SimpleGraph V) (H : SimpleGraph W) (r : W) (u : V) :
    (G.rootedCoronaRest H r u).induce {x | x ≠ .inl u} ≃g
      (G.induce {v | v ≠ u}).rootedCorona H r where
  toEquiv :=
    { toFun x := match x with
        | ⟨.inl v, hv⟩ => .inl ⟨v, fun h ↦ hv (congrArg Sum.inl h)⟩
        | ⟨.inr p, _⟩ => .inr (⟨p.1.val, p.1.property⟩, p.2)
      invFun
        | .inl v => ⟨.inl v.val, fun h ↦ v.property (Sum.inl.inj h)⟩
        | .inr p => ⟨.inr (⟨p.1.val, p.1.property⟩, p.2), by simp⟩
      left_inv := by
        rintro ⟨v | ⟨⟨v, hv⟩, w⟩, h⟩ <;> rfl
      right_inv := by
        rintro (⟨v, hv⟩ | ⟨⟨⟨v, hv⟩, w⟩⟩) <;> rfl }
  map_rel_iff' {x y} := by
    rcases x with ⟨a | ⟨⟨a, ha⟩, wa⟩, hxa⟩ <;> rcases y with ⟨b | ⟨⟨b, hb⟩, wb⟩, hyb⟩ <;>
      simp [Subtype.ext_iff]

@[simp, grind =]
theorem rootedCoronaRestInduceNeInlIso_apply_inl (G : SimpleGraph V) (H : SimpleGraph W)
    (r : W) (u v : V) (hv : (Sum.inl v : V ⊕ ({v : V // v ≠ u} × W)) ≠ .inl u) :
    rootedCoronaRestInduceNeInlIso G H r u ⟨.inl v, hv⟩ =
      .inl ⟨v, fun h ↦ hv (congrArg Sum.inl h)⟩ := rfl

@[simp, grind =]
theorem rootedCoronaRestInduceNeInlIso_apply_inr (G : SimpleGraph V) (H : SimpleGraph W)
    (r : W) (u : V) (p : {v : V // v ≠ u} × W)
    (hp : (Sum.inr p : V ⊕ ({v : V // v ≠ u} × W)) ≠ .inl u) :
    rootedCoronaRestInduceNeInlIso G H r u ⟨.inr p, hp⟩ = .inr (⟨p.1.val, p.1.property⟩, p.2) := rfl

@[simp, grind =]
theorem rootedCoronaRestInduceNeInlIso_symm_apply_inl (G : SimpleGraph V) (H : SimpleGraph W)
    (r : W) (u : V) (v : ↑({v : V | v ≠ u} : Set V)) :
    ((rootedCoronaRestInduceNeInlIso G H r u).symm (.inl v) :
      V ⊕ ({v : V // v ≠ u} × W)) = .inl v.val := rfl

@[simp, grind =]
theorem rootedCoronaRestInduceNeInlIso_symm_apply_inr (G : SimpleGraph V) (H : SimpleGraph W)
    (r : W) (u : V) (p : ↑({v : V | v ≠ u} : Set V) × W) :
    ((rootedCoronaRestInduceNeInlIso G H r u).symm (.inr p) :
      V ⊕ ({v : V // v ≠ u} × W)) = .inr (⟨p.1.val, p.1.property⟩, p.2) := rfl

/-- If `G` and `H` are preconnected, then `G.rootedCoronaRest H r u` is preconnected. -/
protected theorem Preconnected.rootedCoronaRest {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Preconnected) (hH : H.Preconnected) (r : W) (u : V) :
    (G.rootedCoronaRest H r u).Preconnected := by
  let inlHom : G →g G.rootedCoronaRest H r u :=
    { toFun := Sum.inl
      map_rel' h := h }
  have hbase : ∀ a b : V, (G.rootedCoronaRest H r u).Reachable (.inl a) (.inl b) := fun a b ↦
    (hG a b).map inlHom
  have htoInl : ∀ x : V ⊕ ({v : V // v ≠ u} × W),
      ∃ a : V, (G.rootedCoronaRest H r u).Reachable x (.inl a) := by
    rintro (a | ⟨⟨a, ha⟩, w⟩)
    · exact ⟨a, .rfl⟩
    · let fibHom : H →g G.rootedCoronaRest H r u :=
        { toFun z := .inr (⟨a, ha⟩, z)
          map_rel' h := ⟨rfl, h⟩ }
      refine ⟨a, ((hH w r).map fibHom).trans ?_⟩
      exact Adj.reachable (rootedCoronaRest_adj_inr_inl.mpr ⟨rfl, rfl⟩)
  intro x y
  obtain ⟨a, hxa⟩ := htoInl x
  obtain ⟨b, hyb⟩ := htoInl y
  exact (hxa.trans (hbase a b)).trans hyb.symm

/-- If `G` is connected and `H` is preconnected, then `G.rootedCoronaRest H r u` is connected. -/
protected theorem Connected.rootedCoronaRest {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Preconnected) (r : W) (u : V) :
    (G.rootedCoronaRest H r u).Connected := by
  have hne : Nonempty (V ⊕ ({v : V // v ≠ u} × W)) := ⟨.inl u⟩
  exact ⟨hG.preconnected.rootedCoronaRest hH r u⟩

end BridgeAndDecomposition

/-! ### 5. Connectivity, Acyclicity, and Trees -/

section ConnectivityAndTrees

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- If `G` and `H` are preconnected, then `G.rootedCorona H r` is preconnected. -/
protected theorem Preconnected.rootedCorona (hG : G.Preconnected) (hH : H.Preconnected)
    (r : W) :
    (G.rootedCorona H r).Preconnected := by
  have hbase : ∀ a b : V, (G.rootedCorona H r).Reachable (.inl a) (.inl b) := fun a b ↦
    (hG a b).map (Embedding.rootedCoronaInl G H r).toHom
  have htoInl : ∀ x : V ⊕ (V × W), ∃ a : V, (G.rootedCorona H r).Reachable x (.inl a) := by
    rintro (a | ⟨a, w⟩)
    · exact ⟨a, .rfl⟩
    · refine ⟨a, ((hH w r).map (Embedding.rootedCoronaFiber G H r a).toHom).trans ?_⟩
      exact Adj.reachable (rootedCorona_adj_inr_inl.mpr ⟨rfl, rfl⟩)
  intro x y
  obtain ⟨a, hxa⟩ := htoInl x
  obtain ⟨b, hyb⟩ := htoInl y
  exact (hxa.trans (hbase a b)).trans hyb.symm

/-- If `G` is connected and `H` is preconnected, then `G.rootedCorona H r` is connected. -/
protected theorem Connected.rootedCorona (hG : G.Connected) (hH : H.Preconnected) (r : W) :
    (G.rootedCorona H r).Connected := by
  have hne : Nonempty (V ⊕ (V × W)) := ⟨.inl hG.nonempty.some⟩
  exact ⟨hG.preconnected.rootedCorona hH r⟩

private lemma reachable_fst_of_rootedCorona {G : SimpleGraph V} {H : SimpleGraph W} {r : W}
    {x y : V ⊕ (V × W)} (h : (G.rootedCorona H r).Reachable x y) :
    G.Reachable (Sum.elim id Prod.fst x) (Sum.elim id Prod.fst y) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact .rfl
  | @cons a b c hab _ ih =>
    refine Reachable.trans ?_ ih
    rcases a with a | ⟨a, wa⟩ <;> rcases b with b | ⟨b, wb⟩
    · exact Adj.reachable hab
    · obtain ⟨rfl, _⟩ := hab; exact .rfl
    · obtain ⟨rfl, _⟩ := hab; exact .rfl
    · obtain ⟨rfl, _⟩ := hab; exact .rfl

private lemma reachable_fiberProj_of_rootedCorona [DecidableEq V] {G : SimpleGraph V}
    {H : SimpleGraph W} {r : W} (u : V) {x y : V ⊕ (V × W)}
    (h : (G.rootedCorona H r).Reachable x y) :
    H.Reachable (Sum.elim (fun _ ↦ r) (fun p ↦ if p.1 = u then p.2 else r) x)
      (Sum.elim (fun _ ↦ r) (fun p ↦ if p.1 = u then p.2 else r) y) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact .rfl
  | @cons a b c hab _ ih =>
    refine Reachable.trans ?_ ih
    rcases a with a | ⟨a, wa⟩ <;> rcases b with b | ⟨b, wb⟩
    · exact .rfl
    · obtain ⟨rfl, rfl⟩ := hab; simp
    · obtain ⟨rfl, rfl⟩ := hab; simp
    · obtain ⟨rfl, hwb⟩ := hab
      by_cases hau : a = u
      · simp [hau, hwb.reachable]
      · simp [hau]

/-- On a nonempty base type `V`, `G.rootedCorona H r` is preconnected if and only if both `G`
and `H` are preconnected. -/
theorem preconnected_rootedCorona_iff [Nonempty V] (G : SimpleGraph V) (H : SimpleGraph W)
    (r : W) :
    (G.rootedCorona H r).Preconnected ↔ G.Preconnected ∧ H.Preconnected := by
  classical
  refine ⟨fun h ↦ ⟨fun u v ↦ ?_, fun w₁ w₂ ↦ ?_⟩, fun ⟨hG, hH⟩ ↦ hG.rootedCorona hH r⟩
  · simpa using reachable_fst_of_rootedCorona (h (.inl u) (.inl v))
  · obtain ⟨u⟩ := ‹Nonempty V›
    simpa using reachable_fiberProj_of_rootedCorona u (h (.inr (u, w₁)) (.inr (u, w₂)))

/-- `G.rootedCorona H r` is connected if and only if `G` is connected and `H` is preconnected. -/
theorem connected_rootedCorona_iff (G : SimpleGraph V) (H : SimpleGraph W) (r : W) :
    (G.rootedCorona H r).Connected ↔ G.Connected ∧ H.Preconnected := by
  refine ⟨fun h ↦ ?_, fun ⟨hG, hH⟩ ↦ hG.rootedCorona hH r⟩
  have hV : Nonempty V := by
    rcases h.nonempty with u | ⟨u, _⟩
    · exact ⟨u⟩
    · exact ⟨u⟩
  obtain ⟨hG, hH⟩ := (preconnected_rootedCorona_iff G H r).mp h.preconnected
  exact ⟨⟨hG⟩, hH⟩

private lemma reachable_deleteEdges_fst_of_rootedCorona {G : SimpleGraph V} {H : SimpleGraph W}
    {r : W} {u v : V} {x y : V ⊕ (V × W)}
    (h : ((G.rootedCorona H r).deleteEdges {s(.inl u, .inl v)}).Reachable x y) :
    (G.deleteEdges {s(u, v)}).Reachable (Sum.elim id Prod.fst x) (Sum.elim id Prod.fst y) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact .rfl
  | @cons a b c hab _ ih =>
    obtain ⟨hadj, hne⟩ := deleteEdges_adj.mp hab
    refine Reachable.trans ?_ ih
    rcases a with a | ⟨a, wa⟩ <;> rcases b with b | ⟨b, wb⟩
    · exact Adj.reachable (deleteEdges_adj.mpr ⟨hadj, fun heq ↦ hne (by simpa using heq)⟩)
    · obtain ⟨rfl, _⟩ := hadj; exact .rfl
    · obtain ⟨rfl, _⟩ := hadj; exact .rfl
    · obtain ⟨rfl, _⟩ := hadj; exact .rfl

private lemma reachable_deleteEdges_fiberProj_of_rootedCorona [DecidableEq V]
    {G : SimpleGraph V} {H : SimpleGraph W} {r : W} {u : V} {w₁ w₂ : W} {x y : V ⊕ (V × W)}
    (h : ((G.rootedCorona H r).deleteEdges {s(.inr (u, w₁), .inr (u, w₂))}).Reachable x y) :
    (H.deleteEdges {s(w₁, w₂)}).Reachable
      (Sum.elim (fun _ ↦ r) (fun p ↦ if p.1 = u then p.2 else r) x)
      (Sum.elim (fun _ ↦ r) (fun p ↦ if p.1 = u then p.2 else r) y) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact .rfl
  | @cons a b c hab _ ih =>
    obtain ⟨hadj, hne⟩ := deleteEdges_adj.mp hab
    refine Reachable.trans ?_ ih
    rcases a with a | ⟨a, wa⟩ <;> rcases b with b | ⟨b, wb⟩
    · exact .rfl
    · obtain ⟨rfl, rfl⟩ := hadj; simp
    · obtain ⟨rfl, rfl⟩ := hadj; simp
    · obtain ⟨rfl, hwb⟩ := hadj
      by_cases hau : a = u
      · subst hau
        have hne' : s(wa, wb) ≠ s(w₁, w₂) := fun heq ↦ hne <| by
          rw [Sym2.eq_iff] at heq
          rw [Set.mem_singleton_iff, Sym2.eq_iff]
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
        simpa using Adj.reachable (deleteEdges_adj.mpr ⟨hwb, hne'⟩)
      · simp [hau]

/-- The rooted corona `G.rootedCorona H r` of two acyclic graphs is acyclic. -/
protected theorem IsAcyclic.rootedCorona (hG : G.IsAcyclic) (hH : H.IsAcyclic) (r : W) :
    (G.rootedCorona H r).IsAcyclic := by
  classical
  refine isAcyclic_iff_forall_adj_isBridge.mpr ?_
  rintro (a | ⟨a, wa⟩) (b | ⟨b, wb⟩) hadj
  · have hbr := isAcyclic_iff_forall_adj_isBridge.mp hG hadj
    exact isBridge_iff.mpr fun hr ↦
      isBridge_iff.mp hbr (reachable_deleteEdges_fst_of_rootedCorona hr)
  · simp only [rootedCorona_adj_inl_inr] at hadj
    obtain ⟨hab, hwb⟩ := hadj
    rw [← hab, hwb]
    exact isBridge_rootedCorona_inl_inr G H r a
  · simp only [rootedCorona_adj_inr_inl] at hadj
    obtain ⟨hab, hwa⟩ := hadj
    rw [hab, hwa, Sym2.eq_swap]
    exact isBridge_rootedCorona_inl_inr G H r b
  · obtain ⟨rfl, hwb⟩ := hadj
    have hbr := isAcyclic_iff_forall_adj_isBridge.mp hH hwb
    refine isBridge_iff.mpr fun hr ↦ isBridge_iff.mp hbr ?_
    simpa using reachable_deleteEdges_fiberProj_of_rootedCorona hr

/-- The rooted corona `G.rootedCorona H r` of two trees is a tree. -/
protected theorem IsTree.rootedCorona (hG : G.IsTree) (hH : H.IsTree) (r : W) :
    (G.rootedCorona H r).IsTree :=
  ⟨hG.connected.rootedCorona hH.connected.preconnected r,
    hG.isAcyclic.rootedCorona hH.isAcyclic r⟩

/-- Deleting a single fiber from an acyclic rooted corona leaves an acyclic graph. -/
protected theorem IsAcyclic.rootedCoronaRest (hG : G.IsAcyclic) (hH : H.IsAcyclic) (r : W)
    (u : V) :
    (G.rootedCoronaRest H r u).IsAcyclic :=
  (hG.rootedCorona hH r).embedding (Embedding.rootedCoronaRest G H r u)

/-- Deleting a single fiber from a rooted corona of two trees leaves a tree. -/
protected theorem IsTree.rootedCoronaRest (hG : G.IsTree) (hH : H.IsTree) (r : W) (u : V) :
    (G.rootedCoronaRest H r u).IsTree :=
  ⟨hG.connected.rootedCoronaRest hH.connected.preconnected r u,
    hG.isAcyclic.rootedCoronaRest hH.isAcyclic r u⟩

end ConnectivityAndTrees

/-! ### 6. Concrete Non-Degenerate Witnesses -/

section Witnesses

/-- `K₃ ⊙ P₂(0)` (`(⊤ : SimpleGraph (Fin 3)).rootedCorona (pathGraph 2) 0`) is connected. -/
theorem connected_top_fin_three_rootedCorona_pathGraph_two :
    ((⊤ : SimpleGraph (Fin 3)).rootedCorona (pathGraph 2) 0).Connected :=
  connected_top.rootedCorona (preconnected_pathGraph 2) 0

/-- `K₃ ⊙ P₂(0)` is not acyclic because its base `K₃` contains a triangle. -/
theorem not_isAcyclic_top_fin_three_rootedCorona_pathGraph_two :
    ¬ ((⊤ : SimpleGraph (Fin 3)).rootedCorona (pathGraph 2) 0).IsAcyclic := by
  intro h
  have hK3 : (⊤ : SimpleGraph (Fin 3)).IsAcyclic :=
    h.embedding (Embedding.rootedCoronaInl (⊤ : SimpleGraph (Fin 3)) (pathGraph 2) 0)
  have hcf := hK3.cliqueFree_three
  exact hcf (Finset.univ : Finset (Fin 3))
    ⟨fun _ _ _ _ hij ↦ hij, by simp⟩

/-- Every root cross-edge `s(.inl u, .inr (u, 0))` in `K₃ ⊙ P₂(0)` is a bridge. -/
theorem isBridge_top_fin_three_rootedCorona_pathGraph_two (u : Fin 3) :
    ((⊤ : SimpleGraph (Fin 3)).rootedCorona (pathGraph 2) 0).IsBridge
      s(.inl u, .inr (u, 0)) :=
  isBridge_rootedCorona_inl_inr (⊤ : SimpleGraph (Fin 3)) (pathGraph 2) 0 u

/-- Every base vertex `.inl u` in `K₃ ⊙ P₂(0)` has degree `3`. -/
theorem degree_top_fin_three_rootedCorona_pathGraph_two_inl (u : Fin 3) :
    ((⊤ : SimpleGraph (Fin 3)).rootedCorona (pathGraph 2) 0).degree (.inl u) = 3 := by
  rw [degree_rootedCorona_inl, ← card_neighborFinset_eq_degree, neighborFinset_top,
    Finset.card_compl, Finset.card_singleton, Fintype.card_fin]

/-- Every fiber root `.inr (u, 0)` in `K₃ ⊙ P₂(0)` has degree `2`. -/
theorem degree_top_fin_three_rootedCorona_pathGraph_two_inr_root (u : Fin 3) :
    ((⊤ : SimpleGraph (Fin 3)).rootedCorona (pathGraph 2) 0).degree (.inr (u, 0)) = 2 := by
  have hd0 : (pathGraph 2).degree 0 = 1 := by decide
  simp [degree_rootedCorona_inr, hd0]

/-- Every fiber leaf `.inr (u, 1)` in `K₃ ⊙ P₂(0)` has degree `1`. -/
theorem degree_top_fin_three_rootedCorona_pathGraph_two_inr_leaf (u : Fin 3) :
    ((⊤ : SimpleGraph (Fin 3)).rootedCorona (pathGraph 2) 0).degree (.inr (u, 1)) = 1 := by
  have hd1 : (pathGraph 2).degree 1 = 1 := by decide
  simp [degree_rootedCorona_inr, hd1]

/-- In `K₃ ⊙ P₂(0)`, the base vertex `.inl 0` is not adjacent to the fiber leaf `.inr (0, 1)`. -/
theorem not_adj_top_fin_three_rootedCorona_pathGraph_two_inl_inr_leaf :
    ¬ ((⊤ : SimpleGraph (Fin 3)).rootedCorona (pathGraph 2) 0).Adj (.inl 0) (.inr (0, 1)) := by
  simp

/-- Tree witness: `P₂ ⊙ P₂(0)` (`(pathGraph 2).rootedCorona (pathGraph 2) 0`) is a tree. -/
theorem isTree_pathGraph_two_rootedCorona_pathGraph_two :
    ((pathGraph 2).rootedCorona (pathGraph 2) 0).IsTree :=
  (isTree_pathGraph_add_one 1).rootedCorona (isTree_pathGraph_add_one 1) 0

end Witnesses

end SimpleGraph
