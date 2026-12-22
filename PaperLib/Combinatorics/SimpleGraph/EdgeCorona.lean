module

public import PaperLib.Combinatorics.SimpleGraph.LocalAntimagic

/-!
# Edge-Corona Product of Simple Graphs

Theory of the Hou--Shiu edge-corona product `SimpleGraph.edgeCorona` ($G \diamond H$)
of simple graphs `G` and `H`, including structural, cardinality, connectivity, induced-weight,
chromatic, and local antimagic chromatic APIs.

Given simple graphs `G` on `V` and `H` on `W`, the edge-corona `G.edgeCorona H` is the simple
graph on `V ⊕ (G.edgeSet × W)` obtained by taking one base copy of `G` on `Sum.inl '' Set.univ`
and one fiber copy of `H` on `{e} × W` for each edge `e ∈ E(G)`, joining each fiber vertex
`(e, w)` to both endpoints of `e` in `G`.

## Main declarations

- **Definition, embeddings & congruence**: `edgeCorona`, `edgeCorona_def`, `edgeCorona_adj_*`,
  `instDecidableRelEdgeCoronaAdj`, `Embedding.edgeCoronaInl`, `Embedding.edgeCoronaFiber`,
  `Iso.edgeCoronaCongr`.
- **Structure, connectivity, counts & weights**: `finite_mem_edgeSet`, `neighborSet_edgeCorona_*`,
  `ncard_neighborSet_edgeCorona_*`, `edgeCoronaIsEmptyIso`, `edgeCoronaEmptyBaseIso`,
  `isIsolated_edgeCorona_inl_iff`, `not_isIsolated_edgeCorona_inr`, `Preconnected.edgeCorona`,
  `Connected.edgeCorona`, `natCard_vertex_edgeCorona`, `edgeCoronaEdgeEquiv`,
  `instFiniteEdgeCoronaEdgeSet`, `ncard_edgeSet_edgeCorona`, `edgeCorona_inducedWeight_*`.
- **Chromatic, local antimagic & `P_2` witnesses**: `edgeCorona_chromaticNumber_ge_*`,
  `chromaticNumber_edgeCorona*`, `three_le_localAntimagicChromaticNumber_edgeCorona`,
  `four_le_localAntimagicChromaticNumber_edgeCorona`, and `P_2` sharpness witnesses.

## References

* Xue Yang, Hong Bian, Xueliang Li, Zhixia Yang, Haizheng Yu, *The local antimagic (total)
  chromatic numbers of firecracker graphs and edge-corona product graphs*, arXiv:2602.01562
  (2026) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Definition, Adjacency API, Embeddings, and Isomorphisms -/

section DefinitionAndIso

variable {V V' V'' W W' W'' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
  {G'' : SimpleGraph V''} {H : SimpleGraph W} {H' : SimpleGraph W'} {H'' : SimpleGraph W''}

/-- The **edge-corona product** `G.edgeCorona H` (denoted $G \diamond H$) of simple graphs
`G` and `H` on `V ⊕ (G.edgeSet × W)`: one base copy of `G` on `Sum.inl '' Set.univ` and one
fiber copy of `H` on `{e} × W` for each edge `e : G.edgeSet`, joining `Sum.inl u` to
`Sum.inr (e, w)` whenever `u` is an endpoint of `e`. -/
@[expose] def edgeCorona (G : SimpleGraph V) (H : SimpleGraph W) :
    SimpleGraph (V ⊕ (G.edgeSet × W)) where
  Adj
    | .inl u, .inl v => G.Adj u v
    | .inl u, .inr p => u ∈ p.1.val
    | .inr p, .inl v => v ∈ p.1.val
    | .inr p, .inr q => p.1 = q.1 ∧ H.Adj p.2 q.2
  symm.symm
    | .inl _, .inl _ => G.adj_symm
    | .inl _, .inr _ => id
    | .inr _, .inl _ => id
    | .inr _, .inr _ => fun ⟨h1, h2⟩ ↦ ⟨h1.symm, H.adj_symm h2⟩
  loopless.irrefl
    | .inl u => G.loopless.irrefl u
    | .inr p => fun ⟨_, hw⟩ ↦ H.loopless.irrefl p.2 hw

/-- Definitional unfolding of adjacency in `SimpleGraph.edgeCorona`. -/
lemma edgeCorona_def (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.edgeCorona H).Adj = fun x y ↦ match x, y with
      | .inl u, .inl v => G.Adj u v
      | .inl u, .inr p => u ∈ p.1.val
      | .inr p, .inl v => v ∈ p.1.val
      | .inr p, .inr q => p.1 = q.1 ∧ H.Adj p.2 q.2 := rfl

@[simp, grind =] lemma edgeCorona_adj_inl_inl {u v : V} :
    (G.edgeCorona H).Adj (Sum.inl u) (Sum.inl v) ↔ G.Adj u v := Iff.rfl

@[simp, grind =] lemma edgeCorona_adj_inl_inr {u : V} {p : G.edgeSet × W} :
    (G.edgeCorona H).Adj (Sum.inl u) (Sum.inr p) ↔ u ∈ p.1.val := Iff.rfl

@[simp, grind =] lemma edgeCorona_adj_inr_inl {p : G.edgeSet × W} {v : V} :
    (G.edgeCorona H).Adj (Sum.inr p) (Sum.inl v) ↔ v ∈ p.1.val := Iff.rfl

@[simp, grind =] lemma edgeCorona_adj_inr_inr {p q : G.edgeSet × W} :
    (G.edgeCorona H).Adj (Sum.inr p) (Sum.inr q) ↔ p.1 = q.1 ∧ H.Adj p.2 q.2 := Iff.rfl

/-- Adjacency in `G.edgeCorona H` is decidable when equality on `V` and factor adjacencies
are decidable. -/
instance instDecidableRelEdgeCoronaAdj (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableEq V] [DecidableRel G.Adj] [DecidableRel H.Adj] :
    DecidableRel (G.edgeCorona H).Adj
  | .inl u, .inl v => ‹DecidableRel G.Adj› u v
  | .inl u, .inr p => inferInstanceAs <| Decidable (u ∈ p.1.val)
  | .inr p, .inl v => inferInstanceAs <| Decidable (v ∈ p.1.val)
  | .inr p, .inr q => inferInstanceAs <| Decidable (p.1 = q.1 ∧ H.Adj p.2 q.2)

/-- Canonical induced graph embedding of the base graph `G` into `G.edgeCorona H`. -/
@[expose] def Embedding.edgeCoronaInl (G : SimpleGraph V) (H : SimpleGraph W) :
    G ↪g G.edgeCorona H where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := Iff.rfl

@[simp] lemma Embedding.edgeCoronaInl_apply (G : SimpleGraph V) (H : SimpleGraph W) (u : V) :
    Embedding.edgeCoronaInl G H u = Sum.inl u := rfl

/-- Canonical induced graph embedding of the fiber copy of `H` attached to `e : G.edgeSet`
into `G.edgeCorona H`. -/
@[expose] def Embedding.edgeCoronaFiber (G : SimpleGraph V) (H : SimpleGraph W)
    (e : G.edgeSet) : H ↪g G.edgeCorona H where
  toFun w := Sum.inr (e, w)
  inj' := Sum.inr_injective.comp (Prod.mk_right_injective e)
  map_rel_iff' {_ _} := by simp [Function.Embedding.coeFn_mk]

@[simp] lemma Embedding.edgeCoronaFiber_apply (G : SimpleGraph V) (H : SimpleGraph W)
    (e : G.edgeSet) (w : W) : Embedding.edgeCoronaFiber G H e w = Sum.inr (e, w) := rfl

private lemma Iso.mapEdgeSet_symm (e : G ≃g G') : e.mapEdgeSet.symm = e.symm.mapEdgeSet := by
  ext ⟨q, hq⟩; rfl

private lemma Iso.mem_mapEdgeSet_iff (e : G ≃g G') {u : V} {x : G.edgeSet} :
    e u ∈ (e.mapEdgeSet x).val ↔ u ∈ x.val := by
  change e u ∈ Sym2.map e x.val ↔ u ∈ x.val
  exact ⟨fun h ↦ by obtain ⟨v, hv, heq⟩ := Sym2.mem_map.mp h; exact e.injective heq ▸ hv,
    fun h ↦ Sym2.mem_map.mpr ⟨u, h, rfl⟩⟩

/-- Congruence isomorphism `G.edgeCorona H ≃g G'.edgeCorona H'` induced by factor
isomorphisms. -/
@[expose] def Iso.edgeCoronaCongr (e₁ : G ≃g G') (e₂ : H ≃g H') :
    G.edgeCorona H ≃g G'.edgeCorona H' where
  toEquiv := e₁.toEquiv.sumCongr (e₁.mapEdgeSet.prodCongr e₂.toEquiv)
  map_rel_iff' {x y} := by
    rcases x with u | ⟨e, w⟩ <;> rcases y with v | ⟨e', w'⟩
    · simp [e₁.map_adj_iff]
    · simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.prodCongr_apply,
        RelIso.coe_fn_toEquiv, edgeCorona_adj_inl_inr]
      exact Iso.mem_mapEdgeSet_iff e₁
    · simp only [Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl, Equiv.prodCongr_apply,
        RelIso.coe_fn_toEquiv, edgeCorona_adj_inr_inl]
      exact Iso.mem_mapEdgeSet_iff e₁
    · simp only [Equiv.sumCongr_apply, Sum.map_inr, Equiv.prodCongr_apply, Prod.map_apply,
        RelIso.coe_fn_toEquiv, edgeCorona_adj_inr_inr, e₂.map_adj_iff]
      exact and_congr (Hom.mapEdgeSet.injective e₁.toHom e₁.injective).eq_iff Iff.rfl

@[simp] lemma Iso.edgeCoronaCongr_apply_inl (e₁ : G ≃g G') (e₂ : H ≃g H') (u : V) :
    Iso.edgeCoronaCongr e₁ e₂ (Sum.inl u) = Sum.inl (e₁ u) := rfl

@[simp] lemma Iso.edgeCoronaCongr_apply_inr (e₁ : G ≃g G') (e₂ : H ≃g H') (p : G.edgeSet × W) :
    Iso.edgeCoronaCongr e₁ e₂ (Sum.inr p) = Sum.inr (e₁.mapEdgeSet p.1, e₂ p.2) := rfl

@[simp] lemma Iso.edgeCoronaCongr_symm (e₁ : G ≃g G') (e₂ : H ≃g H') :
    (Iso.edgeCoronaCongr e₁ e₂).symm = Iso.edgeCoronaCongr e₁.symm e₂.symm := by
  ext (u | ⟨⟨q, hq⟩, w⟩)
  · rfl
  · change Sum.inr (e₁.mapEdgeSet.symm ⟨q, hq⟩, e₂.symm w) = _; rw [Iso.mapEdgeSet_symm]; rfl

@[simp] lemma Iso.edgeCoronaCongr_refl (G : SimpleGraph V) (H : SimpleGraph W) :
    Iso.edgeCoronaCongr (Iso.refl (G := G)) (Iso.refl (G := H)) = Iso.refl := by
  ext (u | ⟨⟨q, hq⟩, w⟩)
  · rfl
  · change Sum.inr ((Iso.refl (G := G)).mapEdgeSet ⟨q, hq⟩, w) = Sum.inr (⟨q, hq⟩, w)
    congr 2; ext1; simp

lemma Iso.edgeCoronaCongr_trans (e₁ : G ≃g G') (e₂ : H ≃g H')
    (f₁ : G' ≃g G'') (f₂ : H' ≃g H'') :
    (Iso.edgeCoronaCongr e₁ e₂).trans (Iso.edgeCoronaCongr f₁ f₂) =
      Iso.edgeCoronaCongr (e₁.trans f₁) (e₂.trans f₂) := by
  ext (u | ⟨⟨q, hq⟩, w⟩)
  · rfl
  · change Sum.inr (f₁.mapEdgeSet (e₁.mapEdgeSet ⟨q, hq⟩), f₂ (e₂ w)) =
      Sum.inr ((Iso.mapEdgeSet (e₁.trans f₁)) ⟨q, hq⟩, (e₂.trans f₂) w)
    congr 2; ext1; simp [Sym2.map_map]

end DefinitionAndIso

/-! ### 2. Neighborhoods, Degrees, Boundary Isomorphisms, and Connectivity -/

section NeighborhoodAndConnectivity

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private lemma mem_edgeSet_endpoints_finite_ncard (G : SimpleGraph V) (e : G.edgeSet) :
    ({u : V | u ∈ e.val}).Finite ∧ ({u : V | u ∈ e.val}).ncard = 2 := by
  rcases e with ⟨q, hq⟩
  induction q using Sym2.ind with | _ a b =>
    have hab : a ≠ b := G.ne_of_adj (G.mem_edgeSet.mp hq)
    have hset : ({u : V | u ∈ s(a, b)} : Set V) = {a, b} := by ext u; simp [Sym2.mem_iff]
    rw [hset]; exact ⟨Set.toFinite {a, b}, Set.ncard_pair hab⟩

/-- Finiteness of the two-element endpoint set `{v : V | v ∈ e.1}` of an edge `e : G.edgeSet`. -/
lemma finite_mem_edgeSet (G : SimpleGraph V) (e : G.edgeSet) :
    ({v : V | v ∈ e.val} : Set V).Finite := (mem_edgeSet_endpoints_finite_ncard G e).1

/-- Open neighborhood of a base vertex `Sum.inl u` in `G.edgeCorona H`. -/
theorem neighborSet_edgeCorona_inl (G : SimpleGraph V) (H : SimpleGraph W) (u : V) :
    (G.edgeCorona H).neighborSet (Sum.inl u) =
      Sum.inl '' G.neighborSet u ∪
        Sum.inr '' ({e : G.edgeSet | u ∈ e.val} ×ˢ (Set.univ : Set W)) := by
  ext (v | ⟨e, w⟩) <;> simp [mem_neighborSet]

/-- Open neighborhood of a fiber vertex `Sum.inr p` in `G.edgeCorona H`. -/
theorem neighborSet_edgeCorona_inr (G : SimpleGraph V) (H : SimpleGraph W) (p : G.edgeSet × W) :
    (G.edgeCorona H).neighborSet (Sum.inr p) =
      Sum.inl '' {v : V | v ∈ p.1.val} ∪ Sum.inr '' ({p.1} ×ˢ H.neighborSet p.2) := by
  ext (v | ⟨e, w⟩) <;> simp [mem_neighborSet, eq_comm]

/-- Degree (`neighborSet.ncard`) of a base vertex `Sum.inl u` in `G.edgeCorona H`. -/
theorem ncard_neighborSet_edgeCorona_inl (G : SimpleGraph V) (H : SimpleGraph W) (u : V)
    [Finite (G.neighborSet u)] [Finite W] :
    ((G.edgeCorona H).neighborSet (Sum.inl u)).ncard =
      (G.neighborSet u).ncard * (1 + Nat.card W) := by
  classical
  let heqv : G.neighborSet u ≃ {e : G.edgeSet | u ∈ e.val} :=
    { toFun := fun v ↦ ⟨⟨s(u, v.val), G.mem_edgeSet.mpr v.property⟩, Sym2.mem_mk_left u v.val⟩
      invFun := fun e ↦ ⟨Classical.choose (Sym2.mem_iff_exists.mp e.property), by
        have hspec := Classical.choose_spec (Sym2.mem_iff_exists.mp e.property)
        exact G.mem_edgeSet.mp (hspec ▸ e.val.property)⟩
      left_inv := fun ⟨v, hv⟩ ↦ Subtype.ext <| by
        have hspec := Classical.choose_spec (Sym2.mem_iff_exists.mp (Sym2.mem_mk_left u v))
        rcases Sym2.eq_iff.mp hspec with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact h2.symm
        · exact absurd h2.symm (G.ne_of_adj hv)
      right_inv := fun ⟨⟨q, hq⟩, hu⟩ ↦ Subtype.ext <| Subtype.ext
        (Classical.choose_spec (Sym2.mem_iff_exists.mp hu)).symm }
  have _ : Finite {e : G.edgeSet | u ∈ e.val} := Finite.of_equiv _ heqv
  have hfin_e : ({e : G.edgeSet | u ∈ e.val} : Set G.edgeSet).Finite := Set.toFinite _
  have hnc_e : ({e : G.edgeSet | u ∈ e.val} : Set G.edgeSet).ncard = (G.neighborSet u).ncard := by
    rw [← Nat.card_coe_set_eq ({e : G.edgeSet | u ∈ e.val} : Set G.edgeSet),
      ← Nat.card_coe_set_eq (G.neighborSet u)]
    exact (Nat.card_congr heqv).symm
  have hdisj : Disjoint (Sum.inl '' G.neighborSet u : Set (V ⊕ (G.edgeSet × W)))
      (Sum.inr '' ({e : G.edgeSet | u ∈ e.val} ×ˢ (Set.univ : Set W))) := by
    rw [Set.disjoint_left]; rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩; exact Sum.inl_ne_inr h.symm
  rw [neighborSet_edgeCorona_inl, Set.ncard_union_eq hdisj ((Set.toFinite _).image _)
      ((hfin_e.prod Set.finite_univ).image _),
    Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_prod, Set.ncard_univ, hnc_e]
  ring

/-- Degree (`neighborSet.ncard`) of a fiber vertex `Sum.inr p` in `G.edgeCorona H`. -/
theorem ncard_neighborSet_edgeCorona_inr (G : SimpleGraph V) (H : SimpleGraph W)
    (p : G.edgeSet × W) [Finite (H.neighborSet p.2)] :
    ((G.edgeCorona H).neighborSet (Sum.inr p)).ncard = 2 + (H.neighborSet p.2).ncard := by
  have hdisj : Disjoint (Sum.inl '' {v : V | v ∈ p.1.val} : Set (V ⊕ (G.edgeSet × W)))
      (Sum.inr '' ({p.1} ×ˢ H.neighborSet p.2)) := by
    rw [Set.disjoint_left]; rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩; exact Sum.inl_ne_inr h.symm
  rw [neighborSet_edgeCorona_inr, Set.ncard_union_eq hdisj ((finite_mem_edgeSet G p.1).image _)
      (((Set.finite_singleton p.1).prod (Set.toFinite _)).image _),
    Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective,
    Set.ncard_prod, Set.ncard_singleton, one_mul, (mem_edgeSet_endpoints_finite_ncard G p.1).2]

/-- When the fiber vertex type `W` is empty, `G.edgeCorona H` is isomorphic to `G`. -/
@[expose] def edgeCoronaIsEmptyIso (G : SimpleGraph V) (H : SimpleGraph W) [IsEmpty W] :
    G.edgeCorona H ≃g G where
  toEquiv := Equiv.sumEmpty V (G.edgeSet × W)
  map_rel_iff' {x y} := by
    rcases x with u | ⟨_, w⟩
    · rcases y with v | ⟨_, w⟩ <;> [simp; exact isEmptyElim w]
    · exact isEmptyElim w

@[simp] lemma edgeCoronaIsEmptyIso_apply_inl (G : SimpleGraph V) (H : SimpleGraph W) [IsEmpty W]
    (u : V) : edgeCoronaIsEmptyIso G H (Sum.inl u) = u := rfl

@[simp] lemma edgeCoronaIsEmptyIso_symm_apply (G : SimpleGraph V) (H : SimpleGraph W) [IsEmpty W]
    (u : V) : (edgeCoronaIsEmptyIso G H).symm u = Sum.inl u := rfl

/-- When `G` has no edges (`IsEmpty G.edgeSet`), `G.edgeCorona H` is isomorphic to `G`. -/
@[expose] def edgeCoronaEmptyBaseIso (G : SimpleGraph V) (H : SimpleGraph W)
    [IsEmpty G.edgeSet] : G.edgeCorona H ≃g G where
  toEquiv := Equiv.sumEmpty V (G.edgeSet × W)
  map_rel_iff' {x y} := by
    rcases x with u | ⟨e, _⟩
    · rcases y with v | ⟨e, _⟩ <;> [simp; exact isEmptyElim e]
    · exact isEmptyElim e

@[simp] lemma edgeCoronaEmptyBaseIso_apply_inl (G : SimpleGraph V) (H : SimpleGraph W)
    [IsEmpty G.edgeSet] (u : V) : edgeCoronaEmptyBaseIso G H (Sum.inl u) = u := rfl

@[simp] lemma edgeCoronaEmptyBaseIso_symm_apply (G : SimpleGraph V) (H : SimpleGraph W)
    [IsEmpty G.edgeSet] (u : V) : (edgeCoronaEmptyBaseIso G H).symm u = Sum.inl u := rfl

/-- A base vertex `Sum.inl u` is isolated in `G.edgeCorona H` iff `u` is isolated in `G`. -/
theorem isIsolated_edgeCorona_inl_iff (G : SimpleGraph V) (H : SimpleGraph W) (u : V) :
    (G.edgeCorona H).IsIsolated (Sum.inl u) ↔ G.IsIsolated u := by
  refine ⟨fun hu v hadj ↦ hu (Sum.inl v) hadj, fun hu y hy ↦ ?_⟩
  rcases y with v | ⟨⟨q, hq⟩, _⟩
  · exact hu v hy
  · obtain ⟨v, hv⟩ := Sym2.mem_iff_exists.mp hy; exact hu v (G.mem_edgeSet.mp (hv ▸ hq))

/-- No fiber vertex `Sum.inr p` is isolated in `G.edgeCorona H`. -/
theorem not_isIsolated_edgeCorona_inr (G : SimpleGraph V) (H : SimpleGraph W)
    (p : G.edgeSet × W) : ¬ (G.edgeCorona H).IsIsolated (Sum.inr p) := by
  intro hp; rcases p with ⟨⟨q, _⟩, w⟩
  induction q using Sym2.ind with | _ a b => exact hp (Sum.inl a) (Sym2.mem_mk_left a b)

/-- If `G` is preconnected, then `G.edgeCorona H` is preconnected for every `H`. -/
protected theorem Preconnected.edgeCorona (hG : G.Preconnected) (H : SimpleGraph W) :
    (G.edgeCorona H).Preconnected := by
  have hbase : ∀ u v : V, (G.edgeCorona H).Reachable (Sum.inl u) (Sum.inl v) := fun u v ↦ by
    obtain ⟨p⟩ := hG u v; exact ⟨p.map (Embedding.edgeCoronaInl G H).toHom⟩
  have hfiber : ∀ p : G.edgeSet × W, ∃ u : V, (G.edgeCorona H).Adj (Sum.inl u) (Sum.inr p) := by
    rintro ⟨⟨q, _⟩, w⟩; induction q using Sym2.ind with | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩
  rintro (u | p) (v | q)
  · exact hbase u v
  · obtain ⟨v, hv⟩ := hfiber q; exact (hbase u v).trans (Adj.reachable hv)
  · obtain ⟨u, hu⟩ := hfiber p; exact (Adj.reachable hu.symm).trans (hbase u v)
  · obtain ⟨u, hu⟩ := hfiber p; obtain ⟨v, hv⟩ := hfiber q
    exact ((Adj.reachable hu.symm).trans (hbase u v)).trans (Adj.reachable hv)

/-- If `G` is connected, then `G.edgeCorona H` is connected for every `H`. -/
protected theorem Connected.edgeCorona (hG : G.Connected) (H : SimpleGraph W) :
    (G.edgeCorona H).Connected :=
  have : Nonempty (V ⊕ (G.edgeSet × W)) := ⟨Sum.inl hG.nonempty.some⟩
  ⟨hG.preconnected.edgeCorona H⟩

end NeighborhoodAndConnectivity

/-! ### 3. Vertex/Edge Cardinalities and Induced Vertex Weights -/

section CardinalitiesAndWeights

variable {V W M : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Vertex cardinality of `G.edgeCorona H` for finite `V` and `W`. -/
theorem natCard_vertex_edgeCorona (G : SimpleGraph V) (W : Type*) [Finite V] [Finite W] :
    Nat.card (V ⊕ (G.edgeSet × W)) = Nat.card V + G.edgeSet.ncard * Nat.card W := by
  rw [Nat.card_sum, Nat.card_prod, Nat.card_coe_set_eq]

private def edgeCoronaEdgeInv (G : SimpleGraph V) (H : SimpleGraph W) :
    (Σ e : G.edgeSet, Unit ⊕ ({u : V // u ∈ e.val} × W) ⊕ H.edgeSet) →
      (G.edgeCorona H).edgeSet
  | ⟨e, .inl ()⟩ => ⟨Sym2.map Sum.inl e.val, by
      rcases e with ⟨q, hq⟩; induction q using Sym2.ind with | _ a b => exact hq⟩
  | ⟨e, .inr (.inl (⟨u, hu⟩, w))⟩ => ⟨s(Sum.inl u, Sum.inr (e, w)), hu⟩
  | ⟨e, .inr (.inr t)⟩ => ⟨Sym2.map (fun w ↦ Sum.inr (e, w)) t.val, by
      rcases t with ⟨r, hr⟩; induction r using Sym2.ind with | _ w₁ w₂ => exact ⟨rfl, hr⟩⟩

private lemma edgeCoronaEdgeInv_bijective (G : SimpleGraph V) (H : SimpleGraph W) :
    Function.Bijective (edgeCoronaEdgeInv G H) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨e₁, x₁⟩ ⟨e₂, x₂⟩ h
    have hv := congrArg Subtype.val h
    rcases x₁ with ⟨⟩ | ⟨⟨u₁, hu₁⟩, w₁⟩ | ⟨r₁, hr₁⟩ <;>
      rcases x₂ with ⟨⟩ | ⟨⟨u₂, hu₂⟩, w₂⟩ | ⟨r₂, hr₂⟩ <;> dsimp [edgeCoronaEdgeInv] at hv
    · obtain rfl := Subtype.ext (Sym2.map.injective Sum.inl_injective hv); rfl
    · obtain ⟨_, _, hm'⟩ := Sym2.mem_map.mp (hv ▸ Sym2.mem_mk_right _ _ :
        Sum.inr (e₂, w₂) ∈ Sym2.map Sum.inl e₁.val); exact absurd hm' Sum.inl_ne_inr
    · induction r₂ using Sym2.ind with | _ a b =>
      obtain ⟨_, _, hm'⟩ := Sym2.mem_map.mp (hv ▸ Sym2.mem_mk_left _ _ :
        Sum.inr (e₂, a) ∈ Sym2.map Sum.inl e₁.val); exact absurd hm' Sum.inl_ne_inr
    · obtain ⟨_, _, hm'⟩ := Sym2.mem_map.mp (hv.symm ▸ Sym2.mem_mk_right _ _ :
        Sum.inr (e₁, w₁) ∈ Sym2.map Sum.inl e₂.val); exact absurd hm' Sum.inl_ne_inr
    · rcases Sym2.eq_iff.mp hv with ⟨h1, h2⟩ | ⟨h1, _⟩
      · obtain rfl := Sum.inl.inj h1; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj h2); rfl
      · exact absurd h1 Sum.inl_ne_inr
    · induction r₂ using Sym2.ind with | _ a b =>
      obtain ⟨_, _, hm'⟩ := Sym2.mem_map.mp (hv ▸ Sym2.mem_mk_left _ _ :
        Sum.inl u₁ ∈ Sym2.map (fun w ↦ Sum.inr (e₂, w)) s(a, b))
      exact absurd hm'.symm Sum.inl_ne_inr
    · induction r₁ using Sym2.ind with | _ a b =>
      obtain ⟨_, _, hm'⟩ := Sym2.mem_map.mp (hv.symm ▸ Sym2.mem_mk_left _ _ :
        Sum.inr (e₁, a) ∈ Sym2.map Sum.inl e₂.val); exact absurd hm' Sum.inl_ne_inr
    · induction r₁ using Sym2.ind with | _ a b =>
      obtain ⟨_, _, hm'⟩ := Sym2.mem_map.mp (hv.symm ▸ Sym2.mem_mk_left _ _ :
        Sum.inl u₂ ∈ Sym2.map (fun w ↦ Sum.inr (e₁, w)) s(a, b))
      exact absurd hm'.symm Sum.inl_ne_inr
    · induction r₁ using Sym2.ind with | _ a₁ b₁ => induction r₂ using Sym2.ind with | _ a₂ b₂ =>
      change s(Sum.inr (e₁, a₁), Sum.inr (e₁, b₁)) = s(Sum.inr (e₂, a₂), Sum.inr (e₂, b₂)) at hv
      rw [Sym2.eq_iff] at hv
      rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj h1) <;>
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Sum.inr.inj h2)
      · rfl
      · simp [Sym2.eq_swap]
  · rintro ⟨r, hr⟩
    induction r using Sym2.ind with | _ x y =>
      cases x with
      | inl u => cases y with
        | inl v => exact ⟨⟨⟨s(u, v), hr⟩, .inl ()⟩, Subtype.ext rfl⟩
        | inr p => exact ⟨⟨p.1, .inr (.inl (⟨u, hr⟩, p.2))⟩, Subtype.ext rfl⟩
      | inr p => cases y with
        | inl v => exact ⟨⟨p.1, .inr (.inl (⟨v, hr⟩, p.2))⟩, Subtype.ext Sym2.eq_swap⟩
        | inr q =>
          rcases p with ⟨e₁, w₁⟩; rcases q with ⟨e₂, w₂⟩
          obtain ⟨heq, hw⟩ := hr; dsimp at heq hw; subst heq
          exact ⟨⟨e₁, .inr (.inr ⟨s(w₁, w₂), H.mem_edgeSet.mpr hw⟩)⟩, Subtype.ext rfl⟩

/-- Canonical decomposition of `(G.edgeCorona H).edgeSet` over base edges `e : G.edgeSet` into
base edges (`Unit`), cross edges (`{u : V // u ∈ e.1} × W`), and fiber edges (`H.edgeSet`). -/
noncomputable def edgeCoronaEdgeEquiv (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.edgeCorona H).edgeSet ≃
      Σ e : G.edgeSet, Unit ⊕ ({u : V // u ∈ e.val} × W) ⊕ H.edgeSet :=
  (Equiv.ofBijective (edgeCoronaEdgeInv G H) (edgeCoronaEdgeInv_bijective G H)).symm

@[simp] lemma edgeCoronaEdgeEquiv_symm_inl (G : SimpleGraph V) (H : SimpleGraph W)
    (e : G.edgeSet) : ((edgeCoronaEdgeEquiv G H).symm ⟨e, Sum.inl ()⟩ :
      Sym2 (V ⊕ (G.edgeSet × W))) = Sym2.map Sum.inl e.val := by rw [edgeCoronaEdgeEquiv]; rfl

@[simp] lemma edgeCoronaEdgeEquiv_symm_inr_inl (G : SimpleGraph V) (H : SimpleGraph W)
    (e : G.edgeSet) (u : {v : V // v ∈ e.val}) (w : W) :
    ((edgeCoronaEdgeEquiv G H).symm ⟨e, Sum.inr (Sum.inl (u, w))⟩ :
      Sym2 (V ⊕ (G.edgeSet × W))) = s(Sum.inl u.val, Sum.inr (e, w)) := by
  rw [edgeCoronaEdgeEquiv]; rfl

@[simp] lemma edgeCoronaEdgeEquiv_symm_inr_inr (G : SimpleGraph V) (H : SimpleGraph W)
    (e : G.edgeSet) (t : H.edgeSet) :
    ((edgeCoronaEdgeEquiv G H).symm ⟨e, Sum.inr (Sum.inr t)⟩ :
      Sym2 (V ⊕ (G.edgeSet × W))) = Sym2.map (fun w ↦ Sum.inr (e, w)) t.val := by
  rw [edgeCoronaEdgeEquiv]; rfl

/-- Finiteness of `(G.edgeCorona H).edgeSet` when `G.edgeSet` and `W` are finite. -/
instance instFiniteEdgeCoronaEdgeSet (G : SimpleGraph V) (H : SimpleGraph W)
    [Finite G.edgeSet] [Finite W] : Finite (G.edgeCorona H).edgeSet := by
  have _ : ∀ e : G.edgeSet, Finite {u : V // u ∈ e.val} :=
    fun e ↦ (finite_mem_edgeSet G e).to_subtype
  exact Finite.of_equiv _ (edgeCoronaEdgeEquiv G H).symm

/-- Edge cardinality of `G.edgeCorona H`:
`|(G.edgeCorona H).edgeSet| = |G.edgeSet| * (1 + 2 * |W| + |H.edgeSet|)`. -/
theorem ncard_edgeSet_edgeCorona (G : SimpleGraph V) (H : SimpleGraph W)
    [Finite G.edgeSet] [Finite W] :
    (G.edgeCorona H).edgeSet.ncard =
      G.edgeSet.ncard * (1 + 2 * Nat.card W + H.edgeSet.ncard) := by
  classical
  have _ : ∀ e : G.edgeSet, Finite {u : V // u ∈ e.val} :=
    fun e ↦ (finite_mem_edgeSet G e).to_subtype
  let _ : Fintype G.edgeSet := Fintype.ofFinite _; let _ : Fintype W := Fintype.ofFinite _
  let _ : Fintype H.edgeSet := Fintype.ofFinite _
  let _ : ∀ e : G.edgeSet, Fintype {u : V // u ∈ e.val} := fun _ ↦ Fintype.ofFinite _
  rw [← Nat.card_coe_set_eq, Nat.card_congr (edgeCoronaEdgeEquiv G H),
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hfib : ∀ e : G.edgeSet, Fintype.card (Unit ⊕ ({u : V // u ∈ e.val} × W) ⊕ H.edgeSet) =
      1 + 2 * Nat.card W + H.edgeSet.ncard := fun e ↦ by
    have h2 : Fintype.card {u : V // u ∈ e.val} = 2 := by
      rw [← Nat.card_eq_fintype_card,
        show Nat.card {u : V // u ∈ e.val} = Nat.card ↥({u : V | u ∈ e.val} : Set V) from rfl,
        Nat.card_coe_set_eq]
      exact (mem_edgeSet_endpoints_finite_ncard G e).2
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, h2,
      ← Nat.card_eq_fintype_card (α := W), ← Nat.card_eq_fintype_card (α := H.edgeSet),
      Nat.card_coe_set_eq]
    ring
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Nat.card_eq_fintype_card (α := G.edgeSet), Nat.card_coe_set_eq]

/-- Induced vertex weight at a fiber vertex `Sum.inr (e, w)` in `G.edgeCorona H`: the sum of
the two cross-edge labels plus the fiber weight in `H`. -/
theorem edgeCorona_inducedWeight_inr [AddCommMonoid M]
    [Finite (G.edgeCorona H).edgeSet] [Finite H.edgeSet]
    (f : (G.edgeCorona H).EdgeLabeling M) (e : G.edgeSet) (w : W) :
    (G.edgeCorona H).inducedWeight f (Sum.inr (e, w)) =
      (∑ u ∈ (finite_mem_edgeSet G e).toFinset.attach,
        f ⟨s(Sum.inl u.val, Sum.inr (e, w)), (G.edgeCorona H).mem_edgeSet.mpr
          (edgeCorona_adj_inl_inr.mpr ((Set.Finite.mem_toFinset _).mp u.property))⟩) +
        H.inducedWeight (f.pullback (Embedding.edgeCoronaFiber G H e).toHom) w := by
  classical
  let f₀ : (G.edgeCorona H).edgeSet → M := f
  let U : Finset V := (finite_mem_edgeSet G e).toFinset
  let I : Finset (G.edgeCorona H).edgeSet := (Set.toFinite {s : (G.edgeCorona H).edgeSet |
    s.val ∈ (G.edgeCorona H).incidenceSet (Sum.inr (e, w))}).toFinset
  let gU : {v : V // v ∈ U} → (G.edgeCorona H).edgeSet := fun u ↦
    ⟨s(Sum.inl u.val, Sum.inr (e, w)), (G.edgeCorona H).mem_edgeSet.mpr
      (edgeCorona_adj_inl_inr.mpr ((Set.Finite.mem_toFinset _).mp u.property))⟩
  let IH : Finset H.edgeSet := (Set.toFinite {t : H.edgeSet | t.val ∈ H.incidenceSet w}).toFinset
  let fib : H.edgeSet → (G.edgeCorona H).edgeSet :=
    (Embedding.edgeCoronaFiber G H e).toHom.mapEdgeSet
  have hgU_inj : Function.Injective gU := fun u₁ u₂ h ↦ by
    have hs := congrArg Subtype.val h; rw [Sym2.eq_iff] at hs
    exact Subtype.ext (Sum.inl.inj (hs.resolve_right fun h' ↦ Sum.inl_ne_inr h'.1).1)
  have hfib_inj : Function.Injective fib := Hom.mapEdgeSet.injective
    (Embedding.edgeCoronaFiber G H e).toHom (Embedding.edgeCoronaFiber G H e).injective
  have hdisj : Disjoint (U.attach.image gU) (IH.image fib) := by
    rw [Finset.disjoint_left]; rintro s hs1 hs2
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hs1; obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hs2
    obtain ⟨_, _, hm'⟩ := Sym2.mem_map.mp (ht ▸ Sym2.mem_mk_left _ _ : Sum.inl u.val ∈ (fib t).val)
    exact Sum.inl_ne_inr hm'.symm
  have hI_eq : I = U.attach.image gU ∪ IH.image fib := by
    ext s; simp only [I, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_union,
      Finset.mem_image, Finset.mem_attach, true_and]
    refine ⟨fun hs ↦ ?_, ?_⟩
    · obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.mp hs.2
      have hadj : (G.edgeCorona H).Adj (Sum.inr (e, w)) y :=
        (G.edgeCorona H).mem_edgeSet.mp (hy ▸ s.property)
      rcases y with v | ⟨e', w'⟩
      · exact Or.inl ⟨⟨v, (Set.Finite.mem_toFinset _).mpr hadj⟩,
          Subtype.ext (Sym2.eq_swap.trans hy.symm)⟩
      · obtain ⟨rfl, hww'⟩ := hadj
        refine Or.inr ⟨⟨s(w, w'), H.mem_edgeSet.mpr hww'⟩, ?_, Subtype.ext hy.symm⟩
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        exact H.mk'_mem_incidenceSet_left_iff.mpr hww'
    · rintro (⟨u, rfl⟩ | ⟨⟨r, hr⟩, ht, rfl⟩)
      · exact (G.edgeCorona H).mk'_mem_incidenceSet_right_iff.mpr
          (edgeCorona_adj_inl_inr.mpr ((Set.Finite.mem_toFinset _).mp u.property))
      · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at ht
        refine ⟨(fib ⟨r, hr⟩).property, Sym2.mem_map.mpr ⟨w, ht.2, rfl⟩⟩
  rw [inducedWeight_def, inducedWeight_def]
  change ∑ s ∈ I, f₀ s = (∑ u ∈ U.attach, f₀ (gU u)) + ∑ t ∈ IH, f₀ (fib t)
  rw [hI_eq, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ hgU_inj h),
    Finset.sum_image (fun _ _ _ _ h ↦ hfib_inj h)]

/-- Explicit endpoint decomposition of `(G.edgeCorona H).inducedWeight f (Sum.inr (e, w))` when
`e.1 = s(u, v)`. -/
theorem edgeCorona_inducedWeight_inr_mk [AddCommMonoid M]
    [Finite (G.edgeCorona H).edgeSet] [Finite H.edgeSet]
    (f : (G.edgeCorona H).EdgeLabeling M) {e : G.edgeSet} {u v : V} (he : e.val = s(u, v))
    (w : W) :
    (G.edgeCorona H).inducedWeight f (Sum.inr (e, w)) =
      f ⟨s(Sum.inl u, Sum.inr (e, w)), (G.edgeCorona H).mem_edgeSet.mpr
            (edgeCorona_adj_inl_inr.mpr (he ▸ Sym2.mem_mk_left u v))⟩ +
        f ⟨s(Sum.inl v, Sum.inr (e, w)), (G.edgeCorona H).mem_edgeSet.mpr
            (edgeCorona_adj_inl_inr.mpr (he ▸ Sym2.mem_mk_right u v))⟩ +
        H.inducedWeight (f.pullback (Embedding.edgeCoronaFiber G H e).toHom) w := by
  classical
  rw [edgeCorona_inducedWeight_inr]; congr 1
  have huv : u ≠ v := G.ne_of_adj (G.mem_edgeSet.mp (he ▸ e.property))
  let U : Finset V := (finite_mem_edgeSet G e).toFinset
  have hU : U = {u, v} := by ext x; simp [U, he, Sym2.mem_iff]
  have hpair : U.attach = ({⟨u, by rw [hU]; simp⟩, ⟨v, by rw [hU]; simp⟩} :
      Finset {x : V // x ∈ U}) := by
    ext ⟨x, hx⟩; rw [hU] at hx; simpa [Subtype.mk.injEq] using hx
  change ∑ x ∈ U.attach, _ = _
  rw [hpair, Finset.sum_pair (fun h ↦ huv (congrArg Subtype.val h))]

/-- Induced vertex weight at a fiber vertex `Sum.inr (e, w)` in `G.edgeCorona ⊥` (edgeless
fiber): simply the sum of the two incident cross-edge labels. -/
theorem edgeCorona_inducedWeight_bot_inr [AddCommMonoid M]
    [Finite (G.edgeCorona (⊥ : SimpleGraph W)).edgeSet]
    (f : (G.edgeCorona (⊥ : SimpleGraph W)).EdgeLabeling M) {e : G.edgeSet} {u v : V}
    (he : e.val = s(u, v)) (w : W) :
    (G.edgeCorona (⊥ : SimpleGraph W)).inducedWeight f (Sum.inr (e, w)) =
      f ⟨s(Sum.inl u, Sum.inr (e, w)), (G.edgeCorona (⊥ : SimpleGraph W)).mem_edgeSet.mpr
            (edgeCorona_adj_inl_inr.mpr (he ▸ Sym2.mem_mk_left u v))⟩ +
        f ⟨s(Sum.inl v, Sum.inr (e, w)), (G.edgeCorona (⊥ : SimpleGraph W)).mem_edgeSet.mpr
            (edgeCorona_adj_inl_inr.mpr (he ▸ Sym2.mem_mk_right u v))⟩ := by
  have _ : Finite (⊥ : SimpleGraph W).edgeSet := by
    rw [edgeSet_bot]; exact Set.finite_empty.to_subtype
  rw [edgeCorona_inducedWeight_inr_mk f he w,
    inducedWeight_eq_zero_of_forall_not_adj _ (fun _ ↦ id), add_zero]

/-- Induced vertex weight at a base vertex `Sum.inl u` in `G.edgeCorona H`: the base weight in `G`
plus the sum of all cross-edge labels incident to `u`. -/
theorem edgeCorona_inducedWeight_inl [AddCommMonoid M] [Finite G.edgeSet] [Finite W]
    (f : (G.edgeCorona H).EdgeLabeling M) (u : V) :
    (G.edgeCorona H).inducedWeight f (Sum.inl u) =
      G.inducedWeight (f.pullback (Embedding.edgeCoronaInl G H).toHom) u +
        ∑ p ∈ (Set.toFinite {p : G.edgeSet × W | u ∈ p.1.val}).toFinset.attach,
          f ⟨s(Sum.inl u, Sum.inr p.val), (G.edgeCorona H).mem_edgeSet.mpr
            (edgeCorona_adj_inl_inr.mpr
              ((Set.Finite.mem_toFinset
                (Set.toFinite {p : G.edgeSet × W | u ∈ p.1.val})).mp p.property))⟩ := by
  classical
  let f₀ : (G.edgeCorona H).edgeSet → M := f
  let I : Finset (G.edgeCorona H).edgeSet := (Set.toFinite {s : (G.edgeCorona H).edgeSet |
    s.val ∈ (G.edgeCorona H).incidenceSet (Sum.inl u)}).toFinset
  let IG : Finset G.edgeSet := (Set.toFinite {e : G.edgeSet | e.val ∈ G.incidenceSet u}).toFinset
  let hfinP := Set.toFinite {p : G.edgeSet × W | u ∈ p.1.val}
  let P : Finset (G.edgeSet × W) := hfinP.toFinset
  let base : G.edgeSet → (G.edgeCorona H).edgeSet :=
    (Embedding.edgeCoronaInl G H).toHom.mapEdgeSet
  let cross : {p : G.edgeSet × W // p ∈ P} → (G.edgeCorona H).edgeSet := fun p ↦
    ⟨s(Sum.inl u, Sum.inr p.val), (G.edgeCorona H).mem_edgeSet.mpr
      (edgeCorona_adj_inl_inr.mpr ((Set.Finite.mem_toFinset hfinP).mp p.property))⟩
  have hbase_inj : Function.Injective base := Hom.mapEdgeSet.injective
    (Embedding.edgeCoronaInl G H).toHom (Embedding.edgeCoronaInl G H).injective
  have hcross_inj : Function.Injective cross := fun p₁ p₂ h ↦ by
    have hs := congrArg Subtype.val h; rw [Sym2.eq_iff] at hs
    exact Subtype.ext (Sum.inr.inj (hs.resolve_right fun h' ↦ Sum.inl_ne_inr h'.1).2)
  have hdisj : Disjoint (IG.image base) (P.attach.image cross) := by
    rw [Finset.disjoint_left]; rintro s hs1 hs2
    obtain ⟨⟨q, hq⟩, _, rfl⟩ := Finset.mem_image.mp hs1
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hs2
    obtain ⟨_, _, hm'⟩ := Sym2.mem_map.mp
      (hp ▸ Sym2.mem_mk_right _ _ : Sum.inr p.val ∈ (base ⟨q, hq⟩).val)
    exact Sum.inl_ne_inr hm'
  have hI_eq : I = IG.image base ∪ P.attach.image cross := by
    ext s; simp only [I, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_union,
      Finset.mem_image, Finset.mem_attach, true_and]
    refine ⟨fun hs ↦ ?_, ?_⟩
    · obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.mp hs.2
      have hadj : (G.edgeCorona H).Adj (Sum.inl u) y :=
        (G.edgeCorona H).mem_edgeSet.mp (hy ▸ s.property)
      rcases y with v | p
      · refine Or.inl ⟨⟨s(u, v), G.mem_edgeSet.mpr hadj⟩, ?_, Subtype.ext hy.symm⟩
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        exact G.mk'_mem_incidenceSet_left_iff.mpr hadj
      · exact Or.inr ⟨⟨p, (Set.Finite.mem_toFinset hfinP).mpr hadj⟩, Subtype.ext hy.symm⟩
    · rintro (⟨⟨q, hq⟩, he, rfl⟩ | ⟨p, rfl⟩)
      · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at he
        refine ⟨(base ⟨q, hq⟩).property, Sym2.mem_map.mpr ⟨u, he.2, rfl⟩⟩
      · exact (G.edgeCorona H).mk'_mem_incidenceSet_left_iff.mpr
          (edgeCorona_adj_inl_inr.mpr ((Set.Finite.mem_toFinset hfinP).mp p.property))
  rw [inducedWeight_def, inducedWeight_def]
  change ∑ s ∈ I, f₀ s = (∑ e ∈ IG, f₀ (base e)) + ∑ p ∈ P.attach, f₀ (cross p)
  rw [hI_eq, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ hbase_inj h),
    Finset.sum_image (fun _ _ _ _ h ↦ hcross_inj h)]

end CardinalitiesAndWeights

/-! ### 4. Chromatic and Local Antimagic Chromatic Bounds -/

section ChromaticAndLocalAntimagic

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Every edge-corona `G.edgeCorona H` with nonempty base edge set and nonempty fiber vertex type
has chromatic number at least `3`. -/
theorem edgeCorona_chromaticNumber_ge_three [Nonempty W] (H : SimpleGraph W)
    (hG : G.edgeSet.Nonempty) : 3 ≤ (G.edgeCorona H).chromaticNumber := by
  obtain ⟨q, hq⟩ := hG
  induction q using Sym2.ind with | _ u v =>
    obtain ⟨w⟩ := ‹Nonempty W›
    let e : G.edgeSet := ⟨s(u, v), hq⟩
    let f : Fin 3 → V ⊕ (G.edgeSet × W)
      | 0 => Sum.inl u | 1 => Sum.inl v | 2 => Sum.inr (e, w)
    refine le_chromaticNumber_of_pairwise_adj (by simp) f fun i j hij ↦ ?_
    have huv : G.Adj u v := G.mem_edgeSet.mp hq
    fin_cases i <;> fin_cases j <;> simp_all [f, e, G.adj_comm]

/-- Every edge-corona `G.edgeCorona H` where both `G` and `H` have at least one edge has
chromatic number at least `4`. -/
theorem edgeCorona_chromaticNumber_ge_four (hG : G.edgeSet.Nonempty) (hH : H.edgeSet.Nonempty) :
    4 ≤ (G.edgeCorona H).chromaticNumber := by
  obtain ⟨q, hq⟩ := hG; obtain ⟨r, hr⟩ := hH
  induction q using Sym2.ind with | _ u v => induction r using Sym2.ind with | _ w₁ w₂ =>
    let e : G.edgeSet := ⟨s(u, v), hq⟩
    let f : Fin 4 → V ⊕ (G.edgeSet × W)
      | 0 => Sum.inl u | 1 => Sum.inl v | 2 => Sum.inr (e, w₁) | 3 => Sum.inr (e, w₂)
    refine le_chromaticNumber_of_pairwise_adj (by simp) f fun i j hij ↦ ?_
    have huv : G.Adj u v := G.mem_edgeSet.mp hq
    have hw : H.Adj w₁ w₂ := H.mem_edgeSet.mp hr
    fin_cases i <;> fin_cases j <;> simp_all [f, e, G.adj_comm, H.adj_comm]

/-- When `G` has no edges, `G.edgeCorona H` has the same chromatic number as `G`. -/
theorem chromaticNumber_edgeCorona_of_isEmpty_edgeSet (G : SimpleGraph V) (H : SimpleGraph W)
    [IsEmpty G.edgeSet] : (G.edgeCorona H).chromaticNumber = G.chromaticNumber :=
  chromaticNumber_congr (edgeCoronaEmptyBaseIso G H)

/-- Exact chromatic number of `G.edgeCorona H` whenever `G` has at least one edge:
`χ(G ⋄ H) = max (χ(G)) (χ(H) + 2)`. -/
theorem chromaticNumber_edgeCorona (hG : G.edgeSet.Nonempty) :
    (G.edgeCorona H).chromaticNumber = max G.chromaticNumber (H.chromaticNumber + 2) := by
  classical
  apply le_antisymm
  · by_cases hGt : G.chromaticNumber = ⊤
    · simp [hGt]
    by_cases hHt : H.chromaticNumber = ⊤
    · simp [hHt]
    obtain ⟨m, hm_col, hm_eq⟩ : ∃ m : ℕ, G.Colorable m ∧ G.chromaticNumber = m :=
      ⟨ENat.toNat G.chromaticNumber, colorable_of_chromaticNumber_ne_top hGt,
        (ENat.natCast_toNat hGt).symm⟩
    obtain ⟨k, hk_col, hk_eq⟩ : ∃ k : ℕ, H.Colorable k ∧ H.chromaticNumber = k :=
      ⟨ENat.toNat H.chromaticNumber, colorable_of_chromaticNumber_ne_top hHt,
        (ENat.natCast_toNat hHt).symm⟩
    let N : ℕ := max m (k + 2)
    have hN_eq : (N : ℕ∞) = max G.chromaticNumber (H.chromaticNumber + 2) := by
      rw [hm_eq, hk_eq]; norm_cast
    rw [← hN_eq, chromaticNumber_le_iff_colorable]
    obtain ⟨CG⟩ := hm_col.mono (le_max_left m (k + 2)); obtain ⟨CH⟩ := hk_col
    let forbid : G.edgeSet → Finset (Fin N) := fun e ↦
      Finset.univ.filter fun c ↦ ∃ u ∈ e.val, CG u = c
    have hcard_forbid : ∀ e : G.edgeSet, (forbid e).card = 2 := fun ⟨q, hq⟩ ↦ by
      induction q using Sym2.ind with | _ u v =>
        have hset : forbid ⟨s(u, v), hq⟩ = {CG u, CG v} := by
          ext c; simp [forbid, Sym2.mem_iff, eq_comm]
        rw [hset, Finset.card_pair (CG.valid (G.mem_edgeSet.mp hq))]
    have hrem : ∀ e : G.edgeSet, k ≤ Fintype.card {c : Fin N // c ∉ forbid e} := fun e ↦ by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hcard_forbid e]
      have hkN : k + 2 ≤ N := le_max_right m (k + 2); omega
    let emb : ∀ e : G.edgeSet, Fin k ↪ {c : Fin N // c ∉ forbid e} := fun e ↦
      (Function.Embedding.nonempty_of_card_le (by simpa using hrem e)).some
    refine ⟨Coloring.mk (fun | .inl u => CG u | .inr (e, w) => (emb e (CH w)).val) ?_⟩
    rintro (u | ⟨e₁, w₁⟩) (v | ⟨e₂, w₂⟩) hadj
    · exact CG.valid hadj
    · simp only [edgeCorona_adj_inl_inr] at hadj; intro heq
      have hmem : CG u ∈ forbid e₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hadj, rfl⟩
      have heq' : CG u = (emb e₂ (CH w₂)).val := heq
      exact (emb e₂ (CH w₂)).property (heq' ▸ hmem)
    · simp only [edgeCorona_adj_inr_inl] at hadj; intro heq
      have hmem : CG v ∈ forbid e₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hadj, rfl⟩
      have heq' : CG v = (emb e₁ (CH w₁)).val := heq.symm
      exact (emb e₁ (CH w₁)).property (heq' ▸ hmem)
    · simp only [edgeCorona_adj_inr_inr] at hadj; rcases hadj with ⟨rfl, hw⟩; intro heq
      exact CH.valid hw ((emb e₁).injective (Subtype.ext heq))
  · refine max_le (chromaticNumber_mono_of_hom (Embedding.edgeCoronaInl G H).toHom) ?_
    rw [show (G.edgeCorona H).chromaticNumber = ⨅ m : {m | (G.edgeCorona H).Colorable m}, (m : ℕ∞)
      from chromaticNumber_eq_iInf _, le_iInf_iff]
    rintro ⟨n, ⟨C⟩⟩; obtain ⟨q, hq⟩ := hG
    induction q using Sym2.ind with | _ u v =>
      let e : G.edgeSet := ⟨s(u, v), hq⟩
      have hcuv : C (Sum.inl u) ≠ C (Sum.inl v) := C.valid (G.mem_edgeSet.mp hq)
      have h2n : 2 ≤ n := by
        have hlt := Finset.card_le_univ ({C (Sum.inl u), C (Sum.inl v)} : Finset (Fin n))
        rwa [Finset.card_pair hcuv, Fintype.card_fin] at hlt
      let avail := {c : Fin n // c ∉ ({C (Sum.inl u), C (Sum.inl v)} : Finset (Fin n))}
      have hcard_avail : Fintype.card avail = n - 2 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, Finset.card_pair hcuv]
      let eqv : avail ≃ Fin (n - 2) := Fintype.equivFinOfCardEq hcard_avail
      have hHcol : H.Colorable (n - 2) := by
        refine ⟨Coloring.mk (fun w ↦ eqv ⟨C (Sum.inr (e, w)), ?_⟩) fun {w₁ w₂} hw ↦ ?_⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨(C.valid (edgeCorona_adj_inl_inr.mpr (Sym2.mem_mk_left u v))).symm,
            (C.valid (edgeCorona_adj_inl_inr.mpr (Sym2.mem_mk_right u v))).symm⟩
        · intro heq
          have hadj : (G.edgeCorona H).Adj (Sum.inr (e, w₁)) (Sum.inr (e, w₂)) :=
            edgeCorona_adj_inr_inr.mpr ⟨rfl, hw⟩
          exact C.valid hadj (congrArg Subtype.val (eqv.injective heq))
      calc H.chromaticNumber + 2
          ≤ ((n - 2 : ℕ) : ℕ∞) + 2 := by gcongr; exact hHcol.chromaticNumber_le
        _ = (n : ℕ∞) := by norm_cast; omega

/-- Every finite edge-corona `G.edgeCorona H` with nonempty base edge set and nonempty fiber
satisfies `3 ≤ (G.edgeCorona H).localAntimagicChromaticNumber`. -/
theorem three_le_localAntimagicChromaticNumber_edgeCorona [Finite V] [Finite W] [Nonempty W]
    (H : SimpleGraph W) (hG : G.edgeSet.Nonempty) :
    3 ≤ (G.edgeCorona H).localAntimagicChromaticNumber :=
  (edgeCorona_chromaticNumber_ge_three H hG).trans
    chromaticNumber_le_localAntimagicChromaticNumber

/-- Every finite edge-corona `G.edgeCorona H` where both `G` and `H` have at least one edge
satisfies `4 ≤ (G.edgeCorona H).localAntimagicChromaticNumber`. -/
theorem four_le_localAntimagicChromaticNumber_edgeCorona [Finite V] [Finite W]
    (hG : G.edgeSet.Nonempty) (hH : H.edgeSet.Nonempty) :
    4 ≤ (G.edgeCorona H).localAntimagicChromaticNumber :=
  (edgeCorona_chromaticNumber_ge_four hG hH).trans
    chromaticNumber_le_localAntimagicChromaticNumber

end ChromaticAndLocalAntimagic

/-! ### 5. Concrete Isomorphisms and Sharpness Witnesses -/

section Witnesses

private def pathTwoUniqueEdge : (pathGraph 2).edgeSet :=
  ⟨s(0, 1), (pathGraph 2).mem_edgeSet.mpr (by decide)⟩

private lemma eq_pathTwoUniqueEdge (e : (pathGraph 2).edgeSet) : e = pathTwoUniqueEdge := by
  rcases e with ⟨q, hq⟩
  induction q using Sym2.ind with | _ a b =>
    have hab : (pathGraph 2).Adj a b := (pathGraph 2).mem_edgeSet.mp hq
    apply Subtype.ext
    fin_cases a <;> fin_cases b <;>
      first | rfl | exact Sym2.eq_swap | exact absurd hab (by decide)

/-- Explicit graph isomorphism `(pathGraph 2).edgeCorona (⊤ : SimpleGraph Unit) ≃g K_3`. -/
def pathGraphTwoEdgeCoronaUnitIso :
    (pathGraph 2).edgeCorona (⊤ : SimpleGraph Unit) ≃g completeGraph (Fin 3) where
  toFun | .inl i => ⟨i.val, by omega⟩ | .inr _ => 2
  invFun | 0 => Sum.inl 0 | 1 => Sum.inl 1 | 2 => Sum.inr (pathTwoUniqueEdge, ())
  left_inv x := by
    rcases x with i | ⟨e, ⟨⟩⟩ <;> [fin_cases i <;> rfl; rw [eq_pathTwoUniqueEdge e]]
  right_inv i := by fin_cases i <;> rfl
  map_rel_iff' {x y} := by
    rcases x with i | ⟨e₁, ⟨⟩⟩ <;> rcases y with j | ⟨e₂, ⟨⟩⟩
    · fin_cases i <;> fin_cases j <;> decide
    · rw [eq_pathTwoUniqueEdge e₂]; fin_cases i <;> simp [pathTwoUniqueEdge]
    · rw [eq_pathTwoUniqueEdge e₁]; fin_cases j <;> simp [pathTwoUniqueEdge]
    · rw [eq_pathTwoUniqueEdge e₁, eq_pathTwoUniqueEdge e₂]; simp

/-- Explicit graph isomorphism `(pathGraph 2).edgeCorona (⊤ : SimpleGraph (Fin 2)) ≃g K_4`. -/
def pathGraphTwoEdgeCoronaTopFinTwoIso :
    (pathGraph 2).edgeCorona (⊤ : SimpleGraph (Fin 2)) ≃g completeGraph (Fin 4) where
  toFun | .inl i => ⟨i.val, by omega⟩ | .inr (_, w) => ⟨w.val + 2, by omega⟩
  invFun | 0 => Sum.inl 0 | 1 => Sum.inl 1
         | 2 => Sum.inr (pathTwoUniqueEdge, 0) | 3 => Sum.inr (pathTwoUniqueEdge, 1)
  left_inv x := by
    rcases x with i | ⟨e, w⟩ <;>
      [fin_cases i <;> rfl; (rw [eq_pathTwoUniqueEdge e]; fin_cases w <;> rfl)]
  right_inv i := by fin_cases i <;> rfl
  map_rel_iff' {x y} := by
    rcases x with i | ⟨e₁, w₁⟩ <;> rcases y with j | ⟨e₂, w₂⟩
    · fin_cases i <;> fin_cases j <;> decide
    · rw [eq_pathTwoUniqueEdge e₂]; fin_cases i <;> fin_cases w₂ <;> simp [pathTwoUniqueEdge]
    · rw [eq_pathTwoUniqueEdge e₁]; fin_cases w₁ <;> fin_cases j <;> simp [pathTwoUniqueEdge]
    · rw [eq_pathTwoUniqueEdge e₁, eq_pathTwoUniqueEdge e₂]
      fin_cases w₁ <;> fin_cases w₂ <;> decide

/-- `P_2 ⋄ K_1` has chromatic number `3`. -/
theorem chromaticNumber_pathGraph_two_edgeCorona_unit :
    ((pathGraph 2).edgeCorona (⊤ : SimpleGraph Unit)).chromaticNumber = 3 := by
  rw [chromaticNumber_congr pathGraphTwoEdgeCoronaUnitIso]; simp

/-- `P_2 ⋄ K_2` has chromatic number `4`. -/
theorem chromaticNumber_pathGraph_two_edgeCorona_top_fin_two :
    ((pathGraph 2).edgeCorona (⊤ : SimpleGraph (Fin 2))).chromaticNumber = 4 := by
  rw [chromaticNumber_congr pathGraphTwoEdgeCoronaTopFinTwoIso]; simp

private lemma chromaticNumber_pathGraph_two : (pathGraph 2).chromaticNumber = 2 := by
  rw [chromaticNumber_eq_two_iff]
  refine ⟨⟨Coloring.mk id (by decide)⟩, fun hbot ↦ ?_⟩
  exact absurd (by decide : (pathGraph 2).Adj 0 1) (by rw [hbot]; exact id)

/-- Empty-fiber sharpness witness: `P_2 ⋄ ∅` has chromatic number `2` (showing `[Nonempty W]`
is required in `edgeCorona_chromaticNumber_ge_three`). -/
theorem chromaticNumber_pathGraph_two_edgeCorona_empty :
    ((pathGraph 2).edgeCorona (⊥ : SimpleGraph Empty)).chromaticNumber = 2 := by
  rw [chromaticNumber_congr (edgeCoronaIsEmptyIso (pathGraph 2) (⊥ : SimpleGraph Empty)),
    chromaticNumber_pathGraph_two]

/-- Edgeless-fiber sharpness witness: `P_2 ⋄ K̄_2` has chromatic number `3` (showing
`H.edgeSet.Nonempty` is required in `edgeCorona_chromaticNumber_ge_four`). -/
theorem chromaticNumber_pathGraph_two_edgeCorona_bot_fin_two :
    ((pathGraph 2).edgeCorona (⊥ : SimpleGraph (Fin 2))).chromaticNumber = 3 := by
  rw [chromaticNumber_edgeCorona ⟨s(0, 1), by decide⟩, chromaticNumber_pathGraph_two,
    chromaticNumber_bot]; norm_num

/-- Empty-base sharpness witness: `K̄_2 ⋄ K_2` has chromatic number `1` (showing
`G.edgeSet.Nonempty` is required in both chromatic lower bounds). -/
theorem chromaticNumber_bot_fin_two_edgeCorona_top_fin_two :
    ((⊥ : SimpleGraph (Fin 2)).edgeCorona (⊤ : SimpleGraph (Fin 2))).chromaticNumber = 1 := by
  have _ : IsEmpty (⊥ : SimpleGraph (Fin 2)).edgeSet :=
    ⟨fun ⟨_, h⟩ ↦ by rw [edgeSet_bot] at h; exact h⟩
  rw [chromaticNumber_edgeCorona_of_isEmpty_edgeSet, chromaticNumber_bot]

private lemma completeGraph_edgeSet_ncard (n : ℕ) :
    (completeGraph (Fin n)).edgeSet.ncard = n.choose 2 := by
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_edgeSet,
    card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

private lemma k3Label_mem : ∀ a b : Fin 3, a ≠ b → 1 ≤ a.val + b.val ∧ a.val + b.val ≤ 3 := by
  decide

private lemma k3Label_inj : ∀ a₁ b₁ a₂ b₂ : Fin 3,
    a₁ ≠ b₁ → a₂ ≠ b₂ → a₁.val + b₁.val = a₂.val + b₂.val → s(a₁, b₁) = s(a₂, b₂) := by decide

private lemma k3Label_surj :
    ∀ k : Fin 4, 1 ≤ k.val → ∃ a b : Fin 3, a ≠ b ∧ a.val + b.val = k.val := by decide

/-- Sharpness witness for `three_le_localAntimagicChromaticNumber_edgeCorona`:
`χ_{la}(P_2 ⋄ K_1) = 3`. -/
theorem localAntimagicChromaticNumber_pathGraph_two_edgeCorona_unit :
    ((pathGraph 2).edgeCorona (⊤ : SimpleGraph Unit)).localAntimagicChromaticNumber = 3 := by
  rw [pathGraphTwoEdgeCoronaUnitIso.localAntimagicChromaticNumber_eq]
  let f : (completeGraph (Fin 3)).EdgeLabeling ℕ :=
    EdgeLabeling.mk (fun a b _ ↦ a.val + b.val) (fun _ _ _ ↦ add_comm _ _)
  have hbij : (completeGraph (Fin 3)).IsBijectiveEdgeLabeling f := by
    rw [isBijectiveEdgeLabeling_iff, completeGraph_edgeSet_ncard]
    refine ⟨fun ⟨q, hq⟩ _ ↦ ?_, fun ⟨q₁, hq₁⟩ _ ⟨q₂, hq₂⟩ _ heq ↦ ?_, fun k ⟨hk1, hk3⟩ ↦ ?_⟩
    · induction q using Sym2.ind with
      | _ a b => exact k3Label_mem a b ((completeGraph (Fin 3)).ne_of_adj hq)
    · induction q₁ using Sym2.ind with | _ a₁ b₁ => induction q₂ using Sym2.ind with | _ a₂ b₂ =>
      exact Subtype.ext (k3Label_inj a₁ b₁ a₂ b₂ ((completeGraph (Fin 3)).ne_of_adj hq₁)
        ((completeGraph (Fin 3)).ne_of_adj hq₂) heq)
    · have hk3' : k ≤ 3 := hk3
      obtain ⟨a, b, hab, rfl⟩ := k3Label_surj ⟨k, by omega⟩ hk1
      exact ⟨⟨s(a, b), hab⟩, Set.mem_univ _, rfl⟩
  have hw : ∀ v : Fin 3, (completeGraph (Fin 3)).inducedWeight f v = match v with
      | 0 => 3 | 1 => 4 | 2 => 5 := fun v ↦ by
    rw [inducedWeight_eq_sum_neighborFinset]; fin_cases v <;> decide
  have hloc : (completeGraph (Fin 3)).IsLocalAntimagicLabeling f :=
    ⟨hbij, fun u v huv ↦ by rw [hw u, hw v]; fin_cases u <;> fin_cases v <;> simp_all⟩
  exact le_antisymm
    (by simpa using (IsLocalAntimagic.localAntimagicChromaticNumber_le_natCard ⟨f, hloc⟩))
    (by simpa using
      (chromaticNumber_le_localAntimagicChromaticNumber (G := completeGraph (Fin 3))))

private def k4Label (a b : Fin 4) : ℕ := match a, b with
  | 0, 1 => 1 | 1, 0 => 1 | 0, 2 => 2 | 2, 0 => 2 | 0, 3 => 3 | 3, 0 => 3
  | 1, 2 => 4 | 2, 1 => 4 | 1, 3 => 5 | 3, 1 => 5 | 2, 3 => 6 | 3, 2 => 6
  | _, _ => 0

private lemma k4Label_symm : ∀ a b : Fin 4, k4Label b a = k4Label a b := by decide

private lemma k4Label_mem : ∀ a b : Fin 4, a ≠ b → 1 ≤ k4Label a b ∧ k4Label a b ≤ 6 := by decide

private lemma k4Label_inj : ∀ a₁ b₁ a₂ b₂ : Fin 4,
    a₁ ≠ b₁ → a₂ ≠ b₂ → k4Label a₁ b₁ = k4Label a₂ b₂ → s(a₁, b₁) = s(a₂, b₂) := by decide

private lemma k4Label_surj :
    ∀ k : Fin 7, 1 ≤ k.val → ∃ a b : Fin 4, a ≠ b ∧ k4Label a b = k.val := by decide

/-- Sharpness witness for `four_le_localAntimagicChromaticNumber_edgeCorona`:
`χ_{la}(P_2 ⋄ K_2) = 4`. -/
theorem localAntimagicChromaticNumber_pathGraph_two_edgeCorona_top_fin_two :
    ((pathGraph 2).edgeCorona (⊤ : SimpleGraph (Fin 2))).localAntimagicChromaticNumber = 4 := by
  rw [pathGraphTwoEdgeCoronaTopFinTwoIso.localAntimagicChromaticNumber_eq]
  let f : (completeGraph (Fin 4)).EdgeLabeling ℕ :=
    EdgeLabeling.mk (fun a b _ ↦ k4Label a b) (fun a b _ ↦ k4Label_symm a b)
  have hbij : (completeGraph (Fin 4)).IsBijectiveEdgeLabeling f := by
    rw [isBijectiveEdgeLabeling_iff, completeGraph_edgeSet_ncard]
    refine ⟨fun ⟨q, hq⟩ _ ↦ ?_, fun ⟨q₁, hq₁⟩ _ ⟨q₂, hq₂⟩ _ heq ↦ ?_, fun k ⟨hk1, hk6⟩ ↦ ?_⟩
    · induction q using Sym2.ind with
      | _ a b => exact k4Label_mem a b ((completeGraph (Fin 4)).ne_of_adj hq)
    · induction q₁ using Sym2.ind with | _ a₁ b₁ => induction q₂ using Sym2.ind with | _ a₂ b₂ =>
      exact Subtype.ext (k4Label_inj a₁ b₁ a₂ b₂ ((completeGraph (Fin 4)).ne_of_adj hq₁)
        ((completeGraph (Fin 4)).ne_of_adj hq₂) heq)
    · have hk6' : k ≤ 6 := hk6
      obtain ⟨a, b, hab, rfl⟩ := k4Label_surj ⟨k, by omega⟩ hk1
      exact ⟨⟨s(a, b), hab⟩, Set.mem_univ _, rfl⟩
  have hw : ∀ v : Fin 4, (completeGraph (Fin 4)).inducedWeight f v = match v with
      | 0 => 6 | 1 => 10 | 2 => 12 | 3 => 14 := fun v ↦ by
    rw [inducedWeight_eq_sum_neighborFinset]; fin_cases v <;> decide
  have hloc : (completeGraph (Fin 4)).IsLocalAntimagicLabeling f :=
    ⟨hbij, fun u v huv ↦ by rw [hw u, hw v]; fin_cases u <;> fin_cases v <;> simp_all⟩
  exact le_antisymm
    (by simpa using (IsLocalAntimagic.localAntimagicChromaticNumber_le_natCard ⟨f, hloc⟩))
    (by simpa using
      (chromaticNumber_le_localAntimagicChromaticNumber (G := completeGraph (Fin 4))))

end Witnesses
end SimpleGraph
