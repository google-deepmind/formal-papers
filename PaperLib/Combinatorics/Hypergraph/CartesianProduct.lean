module

public import PaperLib.Combinatorics.Hypergraph.Metric
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph

/-!
# Cartesian Products of Hypergraphs and Cube-Hypergraphs

This module develops binary and indexed Cartesian (box) products of set-based undirected hypergraphs
(`Hypergraph V`) together with the $k$-uniform $n$-dimensional cube-hypergraphs $\mathcal{Q}_k^n$:

- **Binary Cartesian product (`Hypergraph.boxProd`)**: vertex set $V(G) \times V(H)$ and
  hyperedges $e \times \{w\}$ and $\{v\} \times e'$; preserves $k$-uniformity, linearity, and
  connectedness; canonical `boxProdComm`, `boxProdAssoc`, `Iso.boxProdCongr`; exact reachability
  and additive `edist`/`dist` laws.
- **Indexed Cartesian product (`Hypergraph.piBoxProd`)**: dependent product on `∀ i, β i` with
  coordinate-fiber hyperedges; preserves $k$-uniformity, linearity, and connectedness (over finite
  index types); exact finite-sum distance formula `piBoxProd_dist`.
- **Cube-hypergraphs $\mathcal{Q}_k$ and $\mathcal{Q}_k^n$**: `singleEdgeCube k`, combinatorial
  lines `cubeLineEdge k n i x`, `cubeHypergraph k n` identified with `piBoxProd`, recursive
  `boxProd` isomorphisms `cubeHypergraphOneIso`/`cubeHypergraphSuccIso`, uniformity, linearity,
  order $k^n$, size $n k^{n-1}$, primal graph identification with `SimpleGraph.uniformHammingGraph`,
  Hamming-distance metrics, isomorphism with `SimpleGraph.hypercubeGraph`, and witnesses.

## Main declarations

- Binary product: `Hypergraph.boxProd`, `Hypergraph.boxProd_adj_iff`,
  `Hypergraph.IsUniform.boxProd`, `Hypergraph.IsLinear.boxProd`, `Hypergraph.boxProdComm`,
  `Hypergraph.boxProdAssoc`, `Hypergraph.Iso.boxProdCongr`, `Hypergraph.boxProd_vertReachable_iff`,
  `Hypergraph.IsConnected.boxProd`, `Hypergraph.boxProd_edist`, `Hypergraph.boxProd_dist`,
  `Hypergraph.IsConnected.boxProd_dist`.
- Indexed product: `Hypergraph.piBoxProd`, `Hypergraph.piBoxProd_adj_iff`,
  `Hypergraph.IsUniform.piBoxProd`, `Hypergraph.IsLinear.piBoxProd`,
  `Hypergraph.IsConnected.piBoxProd`, `Hypergraph.piBoxProd_dist`.
- Cube-hypergraphs: `Hypergraph.singleEdgeCube`, `Hypergraph.cubeLineEdge`,
  `Hypergraph.cubeHypergraph`, `Hypergraph.cubeHypergraph_eq_piBoxProd`,
  `Hypergraph.cubeHypergraphOneIso`, `Hypergraph.cubeHypergraphSuccIso`,
  `Hypergraph.isUniform_cubeHypergraph`, `Hypergraph.isLinear_cubeHypergraph`,
  `Hypergraph.cubeHypergraph_order`, `Hypergraph.cubeHypergraph_size`,
  `Hypergraph.primalGraph_cubeHypergraph`, `Hypergraph.isConnected_cubeHypergraph`,
  `Hypergraph.cubeHypergraph_edist_eq_hammingDist`, `Hypergraph.cubeHypergraph_dist_eq_hammingDist`,
  `Hypergraph.cubeHypergraphTwoPrimalGraphIsoHypercubeGraph`.

## Source correspondence

- Klavžar & Romih (arXiv:2303.11644, Section 2.1): Cartesian product $H \mathbin{\square} H'$,
  preservation of $k$-uniformity, associativity, and $k$-uniform $n$-cubes $\mathcal{Q}_k^n$.
-/

@[expose] public section

namespace Hypergraph

section BoxProd

variable {U V W V₁ V₂ W₁ W₂ : Type*}

/-- The *Cartesian (box) product* `G.boxProd H` of hypergraphs `G : Hypergraph V` and
`H : Hypergraph W`, with vertex set `V(G) ×ˢ V(H)` and hyperedges `e ×ˢ {w}` (`e ∈ E(G)`,
`w ∈ V(H)`) and `{v} ×ˢ e'` (`v ∈ V(G)`, `e' ∈ E(H)`). -/
def boxProd (G : Hypergraph V) (H : Hypergraph W) : Hypergraph (V × W) where
  vertexSet := V(G) ×ˢ V(H)
  edgeSet :=
    {f | (∃ e ∈ E(G), ∃ w ∈ V(H), f = e ×ˢ {w}) ∨
      (∃ v ∈ V(G), ∃ e' ∈ E(H), f = {v} ×ˢ e')}
  subset_vertexSet_of_mem_edgeSet' := by
    rintro f (⟨e, he, w, hw, rfl⟩ | ⟨v, hv, e', he', rfl⟩)
    · exact Set.prod_mono (G.subset_vertexSet_of_mem_edgeSet he) (Set.singleton_subset_iff.mpr hw)
    · exact Set.prod_mono (Set.singleton_subset_iff.mpr hv) (H.subset_vertexSet_of_mem_edgeSet he')

/-- Definitional unfolding of `Hypergraph.boxProd`. -/
lemma boxProd_def (G : Hypergraph V) (H : Hypergraph W) :
    G.boxProd H =
      ⟨V(G) ×ˢ V(H),
        {f | (∃ e ∈ E(G), ∃ w ∈ V(H), f = e ×ˢ {w}) ∨
          (∃ v ∈ V(G), ∃ e' ∈ E(H), f = {v} ×ˢ e')},
        fun _ hf ↦ (G.boxProd H).subset_vertexSet_of_mem_edgeSet hf⟩ := rfl

@[simp] theorem boxProd_vertexSet (G : Hypergraph V) (H : Hypergraph W) :
    V(G.boxProd H) = V(G) ×ˢ V(H) := rfl

@[grind =] theorem mem_boxProd_vertexSet_iff {G : Hypergraph V} {H : Hypergraph W} {p : V × W} :
    p ∈ V(G.boxProd H) ↔ p.1 ∈ V(G) ∧ p.2 ∈ V(H) := Iff.rfl

@[simp, grind =] theorem mem_boxProd_edgeSet_iff {G : Hypergraph V} {H : Hypergraph W}
    {f : Set (V × W)} :
    f ∈ E(G.boxProd H) ↔
      (∃ e ∈ E(G), ∃ w ∈ V(H), f = e ×ˢ {w}) ∨
        (∃ v ∈ V(G), ∃ e' ∈ E(H), f = {v} ×ˢ e') := Iff.rfl

/-- Characterization of vertex adjacency in `G.boxProd H`. -/
@[simp, grind =] theorem boxProd_adj_iff {G : Hypergraph V} {H : Hypergraph W} {p q : V × W} :
    (G.boxProd H).Adj p q ↔
      (G.Adj p.1 q.1 ∧ p.2 = q.2 ∧ p.2 ∈ V(H)) ∨
        (p.1 = q.1 ∧ p.1 ∈ V(G) ∧ H.Adj p.2 q.2) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hpq, f, ⟨e, he, w, hw, rfl⟩ | ⟨v, hv, e', he', rfl⟩, hp, hq⟩ <;>
      simp only [Set.mem_prod, Set.mem_singleton_iff] at hp hq
    · exact Or.inl ⟨⟨fun h ↦ hpq (Prod.ext h (hp.2.trans hq.2.symm)), e, he, hp.1, hq.1⟩,
        hp.2.trans hq.2.symm, hp.2 ▸ hw⟩
    · exact Or.inr ⟨hp.1.trans hq.1.symm, hp.1 ▸ hv,
        ⟨fun h ↦ hpq (Prod.ext (hp.1.trans hq.1.symm) h), e', he', hp.2, hq.2⟩⟩
  · rintro (⟨⟨h1, e, he, hp1, hq1⟩, h2, hw⟩ | ⟨h1, hv, ⟨h2, e', he', hp2, hq2⟩⟩)
    · exact ⟨fun h ↦ h1 (congrArg Prod.fst h), e ×ˢ {p.2}, Or.inl ⟨e, he, p.2, hw, rfl⟩,
        ⟨hp1, rfl⟩, hq1, h2.symm⟩
    · exact ⟨fun h ↦ h2 (congrArg Prod.snd h), {p.1} ×ˢ e', Or.inr ⟨p.1, hv, e', he', rfl⟩,
        ⟨rfl, hp2⟩, h1.symm, hq2⟩

/-- The Cartesian product of two `k`-uniform hypergraphs is `k`-uniform. -/
theorem IsUniform.boxProd {G : Hypergraph V} {H : Hypergraph W} {k : ℕ}
    (hG : G.IsUniform k) (hH : H.IsUniform k) : (G.boxProd H).IsUniform k := by
  rintro f (⟨e, he, w, -, rfl⟩ | ⟨v, -, e', he', rfl⟩)
  · exact ⟨(hG.finite_of_mem he).prod (Set.finite_singleton w), by
      rw [Set.ncard_prod, Set.ncard_singleton, mul_one, hG.ncard_eq he]⟩
  · exact ⟨(Set.finite_singleton v).prod (hH.finite_of_mem he'), by
      rw [Set.ncard_prod, Set.ncard_singleton, one_mul, hH.ncard_eq he']⟩

/-- The Cartesian product of two linear hypergraphs is linear. -/
theorem IsLinear.boxProd {G : Hypergraph V} {H : Hypergraph W}
    (hG : G.IsLinear) (hH : H.IsLinear) : (G.boxProd H).IsLinear := by
  rw [isLinear_def]
  rintro f₁ (⟨e₁, he₁, w₁, -, rfl⟩ | ⟨v₁, -, e₁', he₁', rfl⟩)
    f₂ (⟨e₂, he₂, w₂, -, rfl⟩ | ⟨v₂, -, e₂', he₂', rfl⟩) hne p hp q hq <;>
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_singleton_iff] at hp hq
  · obtain rfl : w₁ = w₂ := hp.1.2.symm.trans hp.2.2
    refine Prod.ext (hG.inter_subsingleton he₁ he₂ ?_ ⟨hp.1.1, hp.2.1⟩ ⟨hq.1.1, hq.2.1⟩)
      (hp.1.2.trans hq.1.2.symm)
    exact fun h ↦ hne (h ▸ rfl)
  · exact Prod.ext (hp.2.1.trans hq.2.1.symm) (hp.1.2.trans hq.1.2.symm)
  · exact Prod.ext (hp.1.1.trans hq.1.1.symm) (hp.2.2.trans hq.2.2.symm)
  · obtain rfl : v₁ = v₂ := hp.1.1.symm.trans hp.2.1
    refine Prod.ext (hp.1.1.trans hq.1.1.symm)
      (hH.inter_subsingleton he₁' he₂' ?_ ⟨hp.1.2, hp.2.2⟩ ⟨hq.1.2, hq.2.2⟩)
    exact fun h ↦ hne (h ▸ rfl)

private theorem iso_map_edge_of_equiv {A : Hypergraph V} {B : Hypergraph W}
    (e : V(A) ≃ V(B)) (s : Set V) (t : Set W)
    (ht : t ⊆ V(B)) (hiff : ∀ b : V(B), b.val ∈ t ↔ (e.symm b).val ∈ s) :
    mapSet e s = t := by
  ext w; simp only [mapSet_def, Set.mem_image, Set.mem_preimage]
  exact ⟨fun ⟨_, ⟨a, ha, h1⟩, h2⟩ ↦ h2 ▸ h1 ▸ (hiff (e a)).mpr (by simpa using ha),
    fun hw ↦ ⟨⟨w, ht hw⟩,
      ⟨e.symm ⟨w, ht hw⟩, (hiff ⟨w, ht hw⟩).mp hw, e.apply_symm_apply _⟩, rfl⟩⟩

private theorem boxProdComm_map_edge {G : Hypergraph V} {H : Hypergraph W}
    (eEquiv : V(G.boxProd H) ≃ V(H.boxProd G))
    (hsymm : ∀ q : V(H.boxProd G), (eEquiv.symm q : V × W) = q.val.swap)
    (f : Set (V × W)) (hf : f ∈ E(G.boxProd H)) :
    mapSet eEquiv f ∈ E(H.boxProd G) := by
  have hprod : ∀ {a : Set V} {b : Set W}, a ⊆ V(G) → b ⊆ V(H) →
      mapSet eEquiv (a ×ˢ b) = b ×ˢ a := fun ha hb ↦
    iso_map_edge_of_equiv eEquiv _ _ (Set.prod_mono hb ha)
      fun ⟨⟨_, _⟩, _⟩ ↦ by simp only [Set.mem_prod, hsymm]; exact and_comm
  rcases hf with ⟨e, he, w, hw, rfl⟩ | ⟨v, hv, e', he', rfl⟩
  · exact Or.inr ⟨w, hw, e, he,
      hprod (G.subset_vertexSet_of_mem_edgeSet he) (Set.singleton_subset_iff.mpr hw)⟩
  · exact Or.inl ⟨e', he', v, hv,
      hprod (Set.singleton_subset_iff.mpr hv) (H.subset_vertexSet_of_mem_edgeSet he')⟩

/-- Canonical commutativity isomorphism `G.boxProd H ≃ H.boxProd G`. -/
def boxProdComm (G : Hypergraph V) (H : Hypergraph W) : (G.boxProd H).Iso (H.boxProd G) :=
  Iso.ofBijectiveEdges
    ⟨fun p ↦ ⟨p.val.swap, p.property.2, p.property.1⟩, fun q ↦ ⟨q.val.swap, q.property.2,
        q.property.1⟩,
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩
    (by exact boxProdComm_map_edge _ (fun _ ↦ rfl))
    (by exact boxProdComm_map_edge _ (fun _ ↦ rfl))

/-- Forward action of `boxProdComm G H` on underlying vertex pairs. -/
@[simp] theorem boxProdComm_apply (G : Hypergraph V) (H : Hypergraph W) (p : V(G.boxProd H)) :
    (boxProdComm G H).apply p = p.val.swap := rfl

/-- Inverse action of `boxProdComm G H` on underlying vertex pairs. -/
@[simp] theorem boxProdComm_symm_apply (G : Hypergraph V) (H : Hypergraph W) (q : V(H.boxProd G)) :
    (boxProdComm G H).symm.apply q = q.val.swap := rfl

private theorem iso_map_prod_assoc_fwd {G : Hypergraph U} {H : Hypergraph V} {K : Hypergraph W}
    (eEquiv : V((G.boxProd H).boxProd K) ≃ V(G.boxProd (H.boxProd K)))
    (hsymm : ∀ q : V(G.boxProd (H.boxProd K)),
      (eEquiv.symm q : (U × V) × W) = ((q.val.1, q.val.2.1), q.val.2.2))
    {a : Set U} {b : Set V} {c : Set W} (ha : a ⊆ V(G)) (hb : b ⊆ V(H)) (hc : c ⊆ V(K)) :
    mapSet eEquiv ((a ×ˢ b) ×ˢ c) = a ×ˢ (b ×ˢ c) :=
  iso_map_edge_of_equiv eEquiv _ _ (Set.prod_mono ha (Set.prod_mono hb hc))
    fun ⟨⟨_, _, _⟩, _⟩ ↦ by simp only [Set.mem_prod, hsymm]; exact and_assoc.symm

private theorem iso_map_prod_assoc_bwd {G : Hypergraph U} {H : Hypergraph V} {K : Hypergraph W}
    (eEquiv : V(G.boxProd (H.boxProd K)) ≃ V((G.boxProd H).boxProd K))
    (hsymm : ∀ p : V((G.boxProd H).boxProd K),
      (eEquiv.symm p : U × V × W) = (p.val.1.1, (p.val.1.2, p.val.2)))
    {a : Set U} {b : Set V} {c : Set W} (ha : a ⊆ V(G)) (hb : b ⊆ V(H)) (hc : c ⊆ V(K)) :
    mapSet eEquiv (a ×ˢ (b ×ˢ c)) = (a ×ˢ b) ×ˢ c :=
  iso_map_edge_of_equiv eEquiv _ _ (Set.prod_mono (Set.prod_mono ha hb) hc)
    fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ by simp only [Set.mem_prod, hsymm]; exact and_assoc

/-- Canonical associativity isomorphism `(G.boxProd H).boxProd K ≃ G.boxProd (H.boxProd K)`. -/
def boxProdAssoc (G : Hypergraph U) (H : Hypergraph V) (K : Hypergraph W) :
    ((G.boxProd H).boxProd K).Iso (G.boxProd (H.boxProd K)) :=
  Iso.ofBijectiveEdges
    ⟨fun p ↦ ⟨(p.val.1.1, (p.val.1.2, p.val.2)), p.property.1.1, p.property.1.2, p.property.2⟩,
      fun q ↦ ⟨((q.val.1, q.val.2.1), q.val.2.2), ⟨q.property.1, q.property.2.1⟩, q.property.2.2⟩,
      fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl, fun ⟨⟨_, ⟨_, _⟩⟩, _⟩ ↦ rfl⟩
    (by
      rintro f (⟨_, (⟨e, he, v, hv, rfl⟩ | ⟨u, hu, e', he', rfl⟩), w, hw, rfl⟩ |
        ⟨⟨u, v⟩, ⟨hu, hv⟩, e'', he'', rfl⟩)
      · exact Or.inl ⟨e, he, (v, w), ⟨hv, hw⟩, by
          simpa only [Set.singleton_prod_singleton] using iso_map_prod_assoc_fwd _ (fun _ ↦ rfl)
            (G.subset_vertexSet_of_mem_edgeSet he) (Set.singleton_subset_iff.mpr hv)
            (Set.singleton_subset_iff.mpr hw)⟩
      · exact Or.inr ⟨u, hu, e' ×ˢ {w}, Or.inl ⟨e', he', w, hw, rfl⟩,
          iso_map_prod_assoc_fwd _ (fun _ ↦ rfl) (Set.singleton_subset_iff.mpr hu)
            (H.subset_vertexSet_of_mem_edgeSet he') (Set.singleton_subset_iff.mpr hw)⟩
      · exact Or.inr ⟨u, hu, {v} ×ˢ e'', Or.inr ⟨v, hv, e'', he'', rfl⟩, by
          simpa only [Set.singleton_prod_singleton] using iso_map_prod_assoc_fwd _ (fun _ ↦ rfl)
            (Set.singleton_subset_iff.mpr hu) (Set.singleton_subset_iff.mpr hv)
            (K.subset_vertexSet_of_mem_edgeSet he'')⟩)
    (by
      rintro f (⟨e, he, ⟨v, w⟩, ⟨hv, hw⟩, rfl⟩ |
        ⟨u, hu, _, (⟨e', he', w, hw, rfl⟩ | ⟨v, hv, e'', he'', rfl⟩), rfl⟩)
      · exact Or.inl ⟨e ×ˢ {v}, Or.inl ⟨e, he, v, hv, rfl⟩, w, hw, by
          simpa only [Set.singleton_prod_singleton] using iso_map_prod_assoc_bwd _ (fun _ ↦ rfl)
            (G.subset_vertexSet_of_mem_edgeSet he) (Set.singleton_subset_iff.mpr hv)
            (Set.singleton_subset_iff.mpr hw)⟩
      · exact Or.inl ⟨{u} ×ˢ e', Or.inr ⟨u, hu, e', he', rfl⟩, w, hw,
          iso_map_prod_assoc_bwd _ (fun _ ↦ rfl) (Set.singleton_subset_iff.mpr hu)
            (H.subset_vertexSet_of_mem_edgeSet he') (Set.singleton_subset_iff.mpr hw)⟩
      · exact Or.inr ⟨(u, v), ⟨hu, hv⟩, e'', he'', by
          simpa only [Set.singleton_prod_singleton] using iso_map_prod_assoc_bwd _ (fun _ ↦ rfl)
            (Set.singleton_subset_iff.mpr hu) (Set.singleton_subset_iff.mpr hv)
            (K.subset_vertexSet_of_mem_edgeSet he'')⟩)

/-- Forward action of `boxProdAssoc G H K` on underlying vertex triples. -/
@[simp] theorem boxProdAssoc_apply (G : Hypergraph U) (H : Hypergraph V) (K : Hypergraph W)
    (p : V((G.boxProd H).boxProd K)) :
    (boxProdAssoc G H K).apply p = (p.val.1.1, (p.val.1.2, p.val.2)) := rfl

/-- Inverse action of `boxProdAssoc G H K` on underlying vertex triples. -/
@[simp] theorem boxProdAssoc_symm_apply (G : Hypergraph U) (H : Hypergraph V) (K : Hypergraph W)
    (q : V(G.boxProd (H.boxProd K))) :
    (boxProdAssoc G H K).symm.apply q = ((q.val.1, q.val.2.1), q.val.2.2) := rfl

private lemma equiv_val_eq_iff {s : Set V₁} {t : Set V₂} (e : s ≃ t) (a : s) (b : t) :
    (b : V₂) = (e a : V₂) ↔ (e.symm b : V₁) = (a : V₁) :=
  ⟨fun h ↦ congrArg Subtype.val (e.symm_apply_eq.mpr (Subtype.ext h)),
    fun h ↦ congrArg Subtype.val (e.symm_apply_eq.mp (Subtype.ext h))⟩

private theorem boxProdCongr_map_edge {G₁ : Hypergraph V₁} {G₂ : Hypergraph V₂}
    {H₁ : Hypergraph W₁} {H₂ : Hypergraph W₂} (φ : G₁.Iso G₂) (ψ : H₁.Iso H₂)
    (eEquiv : V(G₁.boxProd H₁) ≃ V(G₂.boxProd H₂))
    (hsymm : ∀ q : V(G₂.boxProd H₂), (eEquiv.symm q : V₁ × W₁) =
      ((φ.toEquiv.symm ⟨q.val.1, q.property.1⟩ : V₁),
          (ψ.toEquiv.symm ⟨q.val.2, q.property.2⟩ : W₁)))
    (f : Set (V₁ × W₁)) (hf : f ∈ E(G₁.boxProd H₁)) :
    Subtype.val '' (eEquiv '' (Subtype.val ⁻¹' f)) ∈ E(G₂.boxProd H₂) := by
  rcases hf with ⟨e, he, w, hw, rfl⟩ | ⟨v, hv, e', he', rfl⟩
  · refine Or.inl ⟨φ.mapSet e, φ.mapSet_mem_edgeSet he, (ψ.toEquiv ⟨w, hw⟩ : W₂),
      (ψ.toEquiv ⟨w, hw⟩).property, iso_map_edge_of_equiv eEquiv _ _
        (Set.prod_mono (φ.mapSet_subset_vertexSet e)
          (Set.singleton_subset_iff.mpr (ψ.toEquiv ⟨w, hw⟩).property))
        fun ⟨⟨_, y⟩, hx, hy⟩ ↦ ?_⟩
    simp only [Set.mem_prod, Set.mem_singleton_iff, Iso.mem_mapSet_iff, hsymm]
    exact and_congr ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hx, h⟩⟩
      (equiv_val_eq_iff ψ.toEquiv ⟨w, hw⟩ ⟨y, hy⟩)
  · refine Or.inr ⟨(φ.toEquiv ⟨v, hv⟩ : V₂), (φ.toEquiv ⟨v, hv⟩).property,
      ψ.mapSet e', ψ.mapSet_mem_edgeSet he', iso_map_edge_of_equiv eEquiv _ _
        (Set.prod_mono (Set.singleton_subset_iff.mpr (φ.toEquiv ⟨v, hv⟩).property)
          (ψ.mapSet_subset_vertexSet e'))
        fun ⟨⟨x, _⟩, hx, hy⟩ ↦ ?_⟩
    simp only [Set.mem_prod, Set.mem_singleton_iff, Iso.mem_mapSet_iff, hsymm]
    exact and_congr (equiv_val_eq_iff φ.toEquiv ⟨v, hv⟩ ⟨x, hx⟩)
      ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hy, h⟩⟩

/-- Functorial congruence isomorphism `(G₁.boxProd H₁).Iso (G₂.boxProd H₂)` induced by
`φ : G₁.Iso G₂` and `ψ : H₁.Iso H₂`. -/
def Iso.boxProdCongr {G₁ : Hypergraph V₁} {G₂ : Hypergraph V₂}
    {H₁ : Hypergraph W₁} {H₂ : Hypergraph W₂} (φ : G₁.Iso G₂) (ψ : H₁.Iso H₂) :
    (G₁.boxProd H₁).Iso (G₂.boxProd H₂) :=
  Iso.ofBijectiveEdges
    ⟨fun p ↦
        ⟨((φ.toEquiv ⟨p.val.1, p.property.1⟩ : V₂), (ψ.toEquiv ⟨p.val.2, p.property.2⟩ : W₂)),
          (φ.toEquiv ⟨p.val.1, p.property.1⟩).property,
              (ψ.toEquiv ⟨p.val.2, p.property.2⟩).property⟩,
      fun q ↦
        ⟨((φ.toEquiv.symm ⟨q.val.1, q.property.1⟩ : V₁),
          (ψ.toEquiv.symm ⟨q.val.2, q.property.2⟩ : W₁)),
          (φ.toEquiv.symm ⟨q.val.1, q.property.1⟩).property,
              (ψ.toEquiv.symm ⟨q.val.2, q.property.2⟩).property⟩,
      fun ⟨⟨_, _⟩, _, _⟩ ↦ by ext <;> simp,
      fun ⟨⟨_, _⟩, _, _⟩ ↦ by ext <;> simp⟩
    (by exact boxProdCongr_map_edge φ ψ _ (fun _ ↦ rfl))
    (by exact boxProdCongr_map_edge φ.symm ψ.symm _ (fun _ ↦ rfl))

/-- Forward action of `φ.boxProdCongr ψ` on underlying vertex pairs. -/
@[simp] theorem Iso.boxProdCongr_apply {G₁ : Hypergraph V₁} {G₂ : Hypergraph V₂}
    {H₁ : Hypergraph W₁} {H₂ : Hypergraph W₂} (φ : G₁.Iso G₂) (ψ : H₁.Iso H₂)
    (p : V(G₁.boxProd H₁)) :
    (φ.boxProdCongr ψ).apply p =
      (φ.apply ⟨p.val.1, p.property.1⟩, ψ.apply ⟨p.val.2, p.property.2⟩) := rfl

/-- Inverse action of `φ.boxProdCongr ψ` on underlying vertex pairs. -/
@[simp] theorem Iso.boxProdCongr_symm_apply {G₁ : Hypergraph V₁} {G₂ : Hypergraph V₂}
    {H₁ : Hypergraph W₁} {H₂ : Hypergraph W₂} (φ : G₁.Iso G₂) (ψ : H₁.Iso H₂)
    (q : V(G₂.boxProd H₂)) :
    (φ.boxProdCongr ψ).symm.apply q =
      (φ.symm.apply ⟨q.val.1, q.property.1⟩, ψ.symm.apply ⟨q.val.2, q.property.2⟩) := rfl

/-- Lift a Berge walk in `G` to a horizontal Berge walk in `G.boxProd H` at fixed `w ∈ V(H)`. -/
def Walk.boxProdLeft {G : Hypergraph V} (H : Hypergraph W) {w : W} (hw : w ∈ V(H)) :
    ∀ {u v : V}, G.Walk u v → (G.boxProd H).Walk (u, w) (v, w)
  | _, _, .nil hu => .nil ⟨hu, hw⟩
  | _, _, .cons e he hu hv huv p => .cons (e ×ˢ {w}) (Or.inl ⟨e, he, w, hw, rfl⟩)
      ⟨hu, rfl⟩ ⟨hv, rfl⟩ (fun h ↦ huv (congrArg Prod.fst h)) (p.boxProdLeft H hw)

@[simp] theorem Walk.length_boxProdLeft {G : Hypergraph V} (H : Hypergraph W) {w : W}
    (hw : w ∈ V(H)) {u v : V} (p : G.Walk u v) : (p.boxProdLeft H hw).length = p.length := by
  induction p with | nil _ => rfl | cons _ _ _ _ _ _ ih => exact congrArg (· + 1) ih

/-- Lift a Berge walk in `H` to a vertical Berge walk in `G.boxProd H` at fixed `v ∈ V(G)`. -/
def Walk.boxProdRight (G : Hypergraph V) {H : Hypergraph W} {v : V} (hv : v ∈ V(G)) :
    ∀ {w₁ w₂ : W}, H.Walk w₁ w₂ → (G.boxProd H).Walk (v, w₁) (v, w₂)
  | _, _, .nil hw => .nil ⟨hv, hw⟩
  | _, _, .cons e' he' hw₁ hw₂ hne q => .cons ({v} ×ˢ e') (Or.inr ⟨v, hv, e', he', rfl⟩)
      ⟨rfl, hw₁⟩ ⟨rfl, hw₂⟩ (fun h ↦ hne (congrArg Prod.snd h)) (q.boxProdRight G hv)

@[simp] theorem Walk.length_boxProdRight (G : Hypergraph V) {H : Hypergraph W} {v : V}
    (hv : v ∈ V(G)) {w₁ w₂ : W} (q : H.Walk w₁ w₂) :
    (q.boxProdRight G hv).length = q.length := by
  induction q with | nil _ => rfl | cons _ _ _ _ _ _ ih => exact congrArg (· + 1) ih

private lemma boxProd_walk_project {G : Hypergraph V} {H : Hypergraph W} :
    ∀ {p q : V × W} (w : (G.boxProd H).Walk p q),
      ∃ (w₁ : G.Walk p.1 q.1) (w₂ : H.Walk p.2 q.2), w₁.length + w₂.length = w.length
  | _, _, .nil hp => ⟨.nil hp.1, .nil hp.2, rfl⟩
  | (p₁, p₂), _, @Walk.cons _ _ _ (r₁, r₂) _ f hf hp hq hpq r => by
    obtain ⟨w₁, w₂, hlen⟩ := boxProd_walk_project r
    rcases hf with ⟨e, he, b, -, rfl⟩ | ⟨a, -, e', he', rfl⟩ <;>
      simp only [Set.mem_prod, Set.mem_singleton_iff] at hp hq
    · obtain rfl : p₂ = r₂ := hp.2.trans hq.2.symm
      exact ⟨.cons e he hp.1 hq.1 (fun h1 ↦ hpq (Prod.ext h1 rfl)) w₁, w₂, by
        change w₁.length + 1 + w₂.length = r.length + 1; omega⟩
    · obtain rfl : p₁ = r₁ := hp.1.trans hq.1.symm
      exact ⟨w₁, .cons e' he' hp.2 hq.2 (fun h2 ↦ hpq (Prod.ext rfl h2)) w₂, by
        change w₁.length + (w₂.length + 1) = r.length + 1; omega⟩

/-- Reachability in `G.boxProd H` holds iff each coordinate is reachable in its factor. -/
@[simp, grind =] theorem boxProd_vertReachable_iff {G : Hypergraph V} {H : Hypergraph W}
    {p q : V × W} :
    (G.boxProd H).VertReachable p q ↔ G.VertReachable p.1 q.1 ∧ H.VertReachable p.2 q.2 := by
  simp only [vertReachable_iff_exists_walk]
  refine ⟨fun ⟨w⟩ ↦ ?_, fun ⟨⟨w₁⟩, ⟨w₂⟩⟩ ↦
    ⟨(w₁.boxProdLeft H w₂.start_mem).append
      (w₂.boxProdRight G w₁.end_mem)⟩⟩
  obtain ⟨w₁, w₂, -⟩ := boxProd_walk_project w; exact ⟨⟨w₁⟩, ⟨w₂⟩⟩

/-- The Cartesian product of two connected hypergraphs is connected. -/
theorem IsConnected.boxProd {G : Hypergraph V} {H : Hypergraph W}
    (hG : G.IsConnected) (hH : H.IsConnected) : (G.boxProd H).IsConnected := by
  obtain ⟨⟨v₀, hv₀⟩, hGr⟩ := hG; obtain ⟨⟨w₀, hw₀⟩, hHr⟩ := hH
  exact ⟨⟨(v₀, w₀), hv₀, hw₀⟩, fun _ hp _ hq ↦
    boxProd_vertReachable_iff.mpr ⟨hGr hp.1 hq.1, hHr hp.2 hq.2⟩⟩

/-- Additive extended-distance formula for the binary Cartesian product `G.boxProd H`. -/
theorem boxProd_edist {G : Hypergraph V} {H : Hypergraph W} {p q : V × W}
    (hp : p ∈ V(G.boxProd H)) (hq : q ∈ V(G.boxProd H)) :
    (G.boxProd H).edist p q = G.edist p.1 q.1 + H.edist p.2 q.2 := by
  refine le_antisymm ?_ (le_iInf fun w ↦ ?_)
  · by_cases hr1 : G.VertReachable p.1 q.1
    · by_cases hr2 : H.VertReachable p.2 q.2
      · obtain ⟨w₁, hw₁⟩ := G.exists_walk_length_eq_dist hr1
        obtain ⟨w₂, hw₂⟩ := H.exists_walk_length_eq_dist hr2
        let w := (w₁.boxProdLeft H hp.2).append (w₂.boxProdRight G hq.1)
        calc (G.boxProd H).edist p q ≤ (w.length : ℕ∞) := (G.boxProd H).edist_le_walk_length w
          _ = (G.dist p.1 q.1 : ℕ∞) + (H.dist p.2 q.2 : ℕ∞) := by simp [w, hw₁, hw₂]
          _ = G.edist p.1 q.1 + H.edist p.2 q.2 := by
            rw [G.edist_eq_coe_dist hr1, H.edist_eq_coe_dist hr2]
      · rw [edist_eq_top_iff_not_vertReachable.mpr hr2, add_top]; exact le_top
    · rw [edist_eq_top_iff_not_vertReachable.mpr hr1, top_add]; exact le_top
  · obtain ⟨w₁, w₂, hlen⟩ := boxProd_walk_project w
    calc G.edist p.1 q.1 + H.edist p.2 q.2
        ≤ (w₁.length : ℕ∞) + (w₂.length : ℕ∞) :=
          add_le_add (G.edist_le_walk_length w₁) (H.edist_le_walk_length w₂)
      _ = (w.length : ℕ∞) := by rw [← Nat.cast_add, hlen]

/-- Additive natural-distance formula in `G.boxProd H` for reachable coordinates. -/
theorem boxProd_dist {G : Hypergraph V} {H : Hypergraph W} {p q : V × W}
    (h₁ : G.VertReachable p.1 q.1) (h₂ : H.VertReachable p.2 q.2) :
    (G.boxProd H).dist p q = G.dist p.1 q.1 + H.dist p.2 q.2 := by
  apply Nat.cast_injective (R := ℕ∞)
  rw [← (G.boxProd H).edist_eq_coe_dist (boxProd_vertReachable_iff.mpr ⟨h₁, h₂⟩),
    boxProd_edist ⟨h₁.mem_left, h₂.mem_left⟩ ⟨h₁.mem_right, h₂.mem_right⟩,
    G.edist_eq_coe_dist h₁, H.edist_eq_coe_dist h₂, Nat.cast_add]

/-- Additive natural-distance formula in the Cartesian product of connected hypergraphs. -/
theorem IsConnected.boxProd_dist {G : Hypergraph V} {H : Hypergraph W}
    (hG : G.IsConnected) (hH : H.IsConnected) {p q : V × W}
    (hp : p ∈ V(G.boxProd H)) (hq : q ∈ V(G.boxProd H)) :
    (G.boxProd H).dist p q = G.dist p.1 q.1 + H.dist p.2 q.2 :=
  Hypergraph.boxProd_dist (hG.2 hp.1 hq.1) (hH.2 hp.2 hq.2)

end BoxProd

section PiBoxProd

variable {ι : Type*} {β : ι → Type*}

/-- The *indexed Cartesian (box) product* `piBoxProd H` of a family of hypergraphs
`H : ∀ i, Hypergraph (β i)`, with vertex set `Set.pi Set.univ (fun i ↦ V(H i))` and hyperedges
varying over one hyperedge `e ∈ E(H i)` while holding all other coordinates `j ≠ i` fixed in
`V(H j)`. -/
def piBoxProd (H : ∀ i, Hypergraph (β i)) : Hypergraph (∀ i, β i) where
  vertexSet := Set.pi Set.univ (fun i ↦ V(H i))
  edgeSet :=
    {f | ∃ (i : ι) (x : ∀ j, β j) (e : Set (β i)),
      (∀ j, j ≠ i → x j ∈ V(H j)) ∧ e ∈ E(H i) ∧
        f = {y | y i ∈ e ∧ ∀ j, j ≠ i → y j = x j}}
  subset_vertexSet_of_mem_edgeSet' := by
    rintro f ⟨i, x, e, hx, he, rfl⟩ y ⟨hyi, hyj⟩ j _
    by_cases hji : j = i
    · subst hji; exact (H j).mem_vertexSet_of_mem_edgeSet he hyi
    · rw [hyj j hji]; exact hx j hji

/-- Definitional unfolding of `Hypergraph.piBoxProd`. -/
lemma piBoxProd_def (H : ∀ i, Hypergraph (β i)) :
    piBoxProd H =
      ⟨Set.pi Set.univ (fun i ↦ V(H i)),
        {f | ∃ (i : ι) (x : ∀ j, β j) (e : Set (β i)),
          (∀ j, j ≠ i → x j ∈ V(H j)) ∧ e ∈ E(H i) ∧
            f = {y | y i ∈ e ∧ ∀ j, j ≠ i → y j = x j}},
        fun _ hf ↦ (piBoxProd H).subset_vertexSet_of_mem_edgeSet hf⟩ := rfl

@[simp] theorem piBoxProd_vertexSet (H : ∀ i, Hypergraph (β i)) :
    V(piBoxProd H) = Set.pi Set.univ (fun i ↦ V(H i)) := rfl

@[simp, grind =] theorem mem_piBoxProd_edgeSet_iff {H : ∀ i, Hypergraph (β i)}
    {f : Set (∀ i, β i)} :
    f ∈ E(piBoxProd H) ↔
      ∃ (i : ι) (x : ∀ j, β j) (e : Set (β i)),
        (∀ j, j ≠ i → x j ∈ V(H j)) ∧ e ∈ E(H i) ∧
          f = {y | y i ∈ e ∧ ∀ j, j ≠ i → y j = x j} := Iff.rfl

/-- Characterization of vertex adjacency in `piBoxProd H`. -/
@[simp, grind =] theorem piBoxProd_adj_iff {H : ∀ i, Hypergraph (β i)} {x y : ∀ i, β i} :
    (piBoxProd H).Adj x y ↔
      ∃ i, (H i).Adj (x i) (y i) ∧ ∀ j, j ≠ i → x j = y j ∧ x j ∈ V(H j) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hxy, f, ⟨i, z, e, hz, he, rfl⟩, ⟨hxi, hxj⟩, ⟨hyi, hyj⟩⟩
    have hother : ∀ j, j ≠ i → x j = y j := fun j hj ↦ (hxj j hj).trans (hyj j hj).symm
    refine ⟨i, ⟨fun h ↦ hxy (funext fun j ↦ ?_), e, he, hxi, hyi⟩,
      fun j hj ↦ ⟨hother j hj, (hxj j hj) ▸ hz j hj⟩⟩
    by_cases hji : j = i
    · exact hji ▸ h
    · exact hother j hji
  · rintro ⟨i, ⟨hne, e, he, hxi, hyi⟩, hother⟩
    exact ⟨fun h ↦ hne (congrFun h i), {z | z i ∈ e ∧ ∀ j, j ≠ i → z j = x j},
      ⟨i, x, e, fun j hj ↦ (hother j hj).2, he, rfl⟩,
      ⟨hxi, fun _ _ ↦ rfl⟩, hyi, fun j hj ↦ (hother j hj).1.symm⟩

/-- The indexed Cartesian product of `k`-uniform hypergraphs is `k`-uniform. -/
theorem IsUniform.piBoxProd {H : ∀ i, Hypergraph (β i)} {k : ℕ}
    (hH : ∀ i, (H i).IsUniform k) : (piBoxProd H).IsUniform k := by
  classical
  rintro f ⟨i, x, e, -, he, rfl⟩
  have himg : {y : ∀ j, β j | y i ∈ e ∧ ∀ j, j ≠ i → y j = x j} =
      Function.update x i '' e := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_image]
    refine ⟨fun ⟨hyi, hyj⟩ ↦ ⟨y i, hyi, funext fun j ↦ ?_⟩,
      fun ⟨a, ha, h⟩ ↦ h ▸ ⟨by simpa using ha, fun j hj ↦ by simp [hj]⟩⟩
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji, (hyj j hji).symm]
  rw [himg]
  exact ⟨(hH i |>.finite_of_mem he).image _,
    (Set.ncard_image_of_injective e (Function.update_injective x i)).trans ((hH i).ncard_eq he)⟩

/-- The indexed Cartesian product of linear hypergraphs is linear. -/
theorem IsLinear.piBoxProd {H : ∀ i, Hypergraph (β i)}
    (hH : ∀ i, (H i).IsLinear) : (piBoxProd H).IsLinear := by
  rw [isLinear_def]
  rintro f₁ ⟨i₁, x₁, e₁, -, he₁, rfl⟩ f₂ ⟨i₂, x₂, e₂, -, he₂, rfl⟩
    hne u hu v hv
  funext j
  by_cases hi : i₁ = i₂
  · subst hi
    have hother : ∀ k, k ≠ i₁ → x₁ k = x₂ k :=
      fun k hk ↦ (hu.1.2 k hk).symm.trans (hu.2.2 k hk)
    have hene : e₁ ≠ e₂ := fun heq ↦ hne (by
      subst heq; ext y; simp only [Set.mem_ofPred_eq]
      exact and_congr_right fun _ ↦ forall₂_congr fun k hk ↦ by rw [hother k hk])
    by_cases hji : j = i₁
    · subst hji
      exact (hH j).inter_subsingleton he₁ he₂ hene ⟨hu.1.1, hu.2.1⟩ ⟨hv.1.1, hv.2.1⟩
    · exact (hu.1.2 j hji).trans (hv.1.2 j hji).symm
  · by_cases hji : j = i₁
    · subst hji; exact (hu.2.2 j hi).trans (hv.2.2 j hi).symm
    · exact (hu.1.2 j hji).trans (hv.1.2 j hji).symm

/-- Lift a single-coordinate Berge walk in `H i` into `piBoxProd H` by updating coordinate `i`. -/
def Walk.piBoxProdUpdate [DecidableEq ι] (H : ∀ i, Hypergraph (β i)) (i : ι) (x : ∀ j, β j)
    (hx : ∀ j, j ≠ i → x j ∈ V(H j)) :
    ∀ {a b : β i}, (H i).Walk a b →
      (piBoxProd H).Walk (Function.update x i a) (Function.update x i b)
  | _, _, .nil ha => .nil fun j _ ↦ by
      by_cases hji : j = i
      · subst hji; simpa using ha
      · simpa [hji] using hx j hji
  | _, _, .cons e he ha hc hac p =>
    .cons {y | y i ∈ e ∧ ∀ j, j ≠ i → y j = x j} ⟨i, x, e, hx, he, rfl⟩
      ⟨by simpa using ha, fun j hj ↦ by simp [hj]⟩
      ⟨by simpa using hc, fun j hj ↦ by simp [hj]⟩
      (fun h ↦ hac (by simpa using congrFun h i)) (p.piBoxProdUpdate H i x hx)

@[simp] theorem Walk.length_piBoxProdUpdate [DecidableEq ι] (H : ∀ i, Hypergraph (β i)) (i : ι)
    (x : ∀ j, β j) (hx : ∀ j, j ≠ i → x j ∈ V(H j)) {a b : β i} (p : (H i).Walk a b) :
    (p.piBoxProdUpdate H i x hx).length = p.length := by
  induction p with | nil _ => rfl | cons _ _ _ _ _ _ ih => exact congrArg (· + 1) ih

private lemma piBoxProd_sum_dist_le_walk_length [Fintype ι] {H : ∀ i, Hypergraph (β i)}
    (hconn : ∀ i, (H i).IsConnected) :
    ∀ {x y : ∀ i, β i} (w : (piBoxProd H).Walk x y),
      ∑ i : ι, (H i).dist (x i) (y i) ≤ w.length
  | _, _, .nil _ => by simp
  | x, z, @Walk.cons _ _ _ y _ f hf hx hy _ p => by
    classical
    obtain ⟨i, u, e, -, he, rfl⟩ := hf
    have ih := piBoxProd_sum_dist_le_walk_length hconn p
    have hstep : (H i).dist (x i) (z i) ≤ (H i).dist (y i) (z i) + 1 := by
      rw [(H i).dist_comm (x i), (H i).dist_comm (y i)]
      by_cases hyx : y i = x i
      · rw [hyx]; omega
      · exact dist_le_add_one_of_adj ((hconn i).2 (p.end_mem i (Set.mem_univ i))
          ((H i).mem_vertexSet_of_mem_edgeSet he hy.1)) ⟨hyx, e, he, hy.1, hx.1⟩
    have hrest : ∑ j ∈ Finset.univ.erase i, (H j).dist (x j) (z j) =
        ∑ j ∈ Finset.univ.erase i, (H j).dist (y j) (z j) :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [hx.2 j (Finset.ne_of_mem_erase hj), hy.2 j (Finset.ne_of_mem_erase hj)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at ih ⊢
    change _ ≤ p.length + 1; omega

private lemma piBoxProd_exists_walk_sum_dist {H : ∀ i, Hypergraph (β i)}
    (hconn : ∀ i, (H i).IsConnected) :
    ∀ (s : Finset ι) (x y : ∀ i, β i),
      x ∈ V(piBoxProd H) → y ∈ V(piBoxProd H) → (∀ j, j ∉ s → x j = y j) →
      ∃ w : (piBoxProd H).Walk x y, w.length = ∑ i ∈ s, (H i).dist (x i) (y i) := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro x y hx _ hagree
    obtain rfl : x = y := funext fun j ↦ hagree j (Finset.notMem_empty j)
    exact ⟨.nil hx, by simp⟩
  | @insert i s hi ih =>
    intro x y hx hy hagree
    let x' : ∀ j, β j := Function.update x i (y i)
    have hx'V : x' ∈ V(piBoxProd H) := fun j _ ↦ by
      by_cases hji : j = i
      · subst hji; simpa [x'] using hy j (Set.mem_univ j)
      · simpa [x', hji] using hx j (Set.mem_univ j)
    obtain ⟨wi, hwi⟩ := (hconn i).exists_isPath_length_eq_dist
      (hx i (Set.mem_univ i)) (hy i (Set.mem_univ i))
    have hstep : ∃ w : (piBoxProd H).Walk x x', w.length = (H i).dist (x i) (y i) := by
      have haux : ∀ z : ∀ j, β j, Function.update x i (x i) = z →
          ∃ w : (piBoxProd H).Walk z x', w.length = (H i).dist (x i) (y i) := by
        rintro _ rfl
        exact ⟨wi.piBoxProdUpdate H i x (fun j _ ↦ hx j (Set.mem_univ j)),
          (wi.length_piBoxProdUpdate H i x (fun j _ ↦ hx j (Set.mem_univ j))).trans hwi.2⟩
      exact haux x (Function.update_eq_self i x)
    obtain ⟨wstep, hwstep⟩ := hstep
    obtain ⟨wrest, hwrest⟩ := ih x' y hx'V hy fun j hj ↦ by
      by_cases hji : j = i
      · subst hji; simp [x']
      · simp [x', hji, hagree j (by simp [hji, hj])]
    refine ⟨wstep.append wrest, ?_⟩
    rw [Walk.length_append, hwstep, hwrest, Finset.sum_insert hi]
    exact congrArg _ (Finset.sum_congr rfl fun j hj ↦ by
      simp [x', show j ≠ i from fun h ↦ hi (h ▸ hj)])

/-- Over a finite index type, the indexed Cartesian product of connected hypergraphs is
connected. -/
theorem IsConnected.piBoxProd [Finite ι] {H : ∀ i, Hypergraph (β i)}
    (hconn : ∀ i, (H i).IsConnected) : (piBoxProd H).IsConnected := by
  classical
  let _ := Fintype.ofFinite ι
  refine ⟨⟨fun i ↦ Classical.choose (hconn i).1,
    fun i _ ↦ Classical.choose_spec (hconn i).1⟩, fun x hx y hy ↦ ?_⟩
  obtain ⟨w, -⟩ := piBoxProd_exists_walk_sum_dist hconn Finset.univ x y hx hy
    (fun j hj ↦ (hj (Finset.mem_univ j)).elim)
  exact w.vertReachable

/-- Exact finite-sum distance formula for the indexed Cartesian product of connected hypergraphs. -/
theorem piBoxProd_dist [Fintype ι] {H : ∀ i, Hypergraph (β i)}
    (hconn : ∀ i, (H i).IsConnected) {x y : ∀ i, β i}
    (hx : x ∈ V(piBoxProd H)) (hy : y ∈ V(piBoxProd H)) :
    (piBoxProd H).dist x y = ∑ i : ι, (H i).dist (x i) (y i) := by
  obtain ⟨w₁, hw₁⟩ := piBoxProd_exists_walk_sum_dist hconn Finset.univ x y hx hy
    (fun j hj ↦ (hj (Finset.mem_univ j)).elim)
  obtain ⟨w₂, hw₂⟩ := (piBoxProd H).exists_walk_length_eq_dist w₁.vertReachable
  exact le_antisymm (((piBoxProd H).dist_le_walk_length w₁).trans_eq hw₁)
    ((piBoxProd_sum_dist_le_walk_length hconn w₂).trans_eq hw₂)

end PiBoxProd

section CubeHypergraph

/-- The single-hyperedge cube factor $\mathcal{Q}_k$ on `Fin k`: vertex set `Set.univ` and single
hyperedge `{Set.univ}` when `1 ≤ k` (empty edge set when `k = 0`). -/
def singleEdgeCube (k : ℕ) : Hypergraph (Fin k) where
  vertexSet := Set.univ
  edgeSet := if 1 ≤ k then {Set.univ} else ∅
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Definitional unfolding of `Hypergraph.singleEdgeCube`. -/
lemma singleEdgeCube_def (k : ℕ) :
    singleEdgeCube k =
      ⟨Set.univ, if 1 ≤ k then {Set.univ} else ∅, fun _ _ ↦ Set.subset_univ _⟩ := rfl

@[simp] theorem singleEdgeCube_vertexSet (k : ℕ) : V(singleEdgeCube k) = Set.univ := rfl

@[simp, grind =] theorem mem_singleEdgeCube_edgeSet_iff {k : ℕ} {e : Set (Fin k)} :
    e ∈ E(singleEdgeCube k) ↔ 1 ≤ k ∧ e = Set.univ := by
  by_cases hk : 1 ≤ k <;> simp [singleEdgeCube_def, hk]

/-- `singleEdgeCube k` is `k`-uniform for every `k : ℕ`. -/
theorem isUniform_singleEdgeCube (k : ℕ) : (singleEdgeCube k).IsUniform k := fun _ he ↦ by
  obtain ⟨-, rfl⟩ := mem_singleEdgeCube_edgeSet_iff.mp he; exact ⟨Set.toFinite _, by simp⟩

/-- `singleEdgeCube k` is linear for every `k : ℕ`. -/
theorem isLinear_singleEdgeCube (k : ℕ) : (singleEdgeCube k).IsLinear := by
  rw [isLinear_def]; intro e₁ he₁ e₂ he₂ hne
  obtain ⟨-, rfl⟩ := mem_singleEdgeCube_edgeSet_iff.mp he₁
  obtain ⟨-, rfl⟩ := mem_singleEdgeCube_edgeSet_iff.mp he₂; exact (hne rfl).elim

/-- For `1 ≤ k`, `singleEdgeCube k` is connected. -/
theorem isConnected_singleEdgeCube {k : ℕ} (hk : 1 ≤ k) : (singleEdgeCube k).IsConnected :=
  ⟨⟨⟨0, hk⟩, Set.mem_univ _⟩, fun _ _ _ _ ↦ VertReachable.of_mem_edgeSet
    (mem_singleEdgeCube_edgeSet_iff.mpr ⟨hk, rfl⟩) (Set.mem_univ _) (Set.mem_univ _)⟩

/-- `singleEdgeCube k` has order `k`. -/
@[simp] theorem singleEdgeCube_order (k : ℕ) : (singleEdgeCube k).order = k := by simp [order_def]

/-- For `1 ≤ k`, `singleEdgeCube k` has size `1`. -/
theorem singleEdgeCube_size {k : ℕ} (hk : 1 ≤ k) : (singleEdgeCube k).size = 1 := by
  simp [size_def, singleEdgeCube_def, hk]

/-- The combinatorial line in `Fin n → Fin k` passing through `x` in direction `i`: all tuples
agreeing with `x` at every coordinate `j ≠ i`. -/
def cubeLineEdge (k n : ℕ) (i : Fin n) (x : Fin n → Fin k) : Set (Fin n → Fin k) :=
  {y | ∀ j, j ≠ i → y j = x j}

/-- Definitional unfolding of `Hypergraph.cubeLineEdge`. -/
lemma cubeLineEdge_def (k n : ℕ) (i : Fin n) (x : Fin n → Fin k) :
    cubeLineEdge k n i x = {y | ∀ j, j ≠ i → y j = x j} := rfl

@[simp, grind =] theorem mem_cubeLineEdge_iff {k n : ℕ} {i : Fin n} {x y : Fin n → Fin k} :
    y ∈ cubeLineEdge k n i x ↔ ∀ j, j ≠ i → y j = x j := Iff.rfl

theorem mem_cubeLineEdge_self (k n : ℕ) (i : Fin n) (x : Fin n → Fin k) :
    x ∈ cubeLineEdge k n i x := fun _ _ ↦ rfl

/-- The combinatorial line `cubeLineEdge k n i x` equals `Set.range (Function.update x i)`. -/
theorem cubeLineEdge_eq_range_update (k n : ℕ) (i : Fin n) (x : Fin n → Fin k) :
    cubeLineEdge k n i x = Set.range (Function.update x i) := by
  ext y; simp only [mem_cubeLineEdge_iff, Set.mem_range]
  refine ⟨fun hy ↦ ⟨y i, funext fun j ↦ ?_⟩, fun ⟨a, h⟩ j hj ↦ h ▸ by simp [hj]⟩
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji, (hy j hji).symm]

/-- Every combinatorial line `cubeLineEdge k n i x` has cardinality `k`. -/
@[simp] theorem cubeLineEdge_ncard (k n : ℕ) (i : Fin n) (x : Fin n → Fin k) :
    (cubeLineEdge k n i x).ncard = k := by
  rw [cubeLineEdge_eq_range_update, ← Set.image_univ,
    Set.ncard_image_of_injective Set.univ (Function.update_injective x i)]; simp

/-- For `2 ≤ k`, two combinatorial lines coincide iff they share the same active coordinate and
agree at all other coordinates. -/
theorem cubeLineEdge_eq_iff {k n : ℕ} (hk : 2 ≤ k) {i₁ i₂ : Fin n}
    {x₁ x₂ : Fin n → Fin k} :
    cubeLineEdge k n i₁ x₁ = cubeLineEdge k n i₂ x₂ ↔
      i₁ = i₂ ∧ ∀ j, j ≠ i₁ → x₁ j = x₂ j := by
  refine ⟨fun h ↦ ?_, fun ⟨hi, h⟩ ↦ hi ▸ by
    ext y; simp only [mem_cubeLineEdge_iff]; exact forall₂_congr fun j hj ↦ by rw [h j hj]⟩
  have hx₁ : x₁ ∈ cubeLineEdge k n i₂ x₂ := h ▸ mem_cubeLineEdge_self k n i₁ x₁
  have hi : i₁ = i₂ := by
    by_contra hne
    let a : Fin k := if x₁ i₁ = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have ha : a ≠ x₁ i₁ := by
      dsimp only [a]; split_ifs with h0
      · rw [h0]; simp
      · exact fun h' ↦ h0 h'.symm
    have hmem : Function.update x₁ i₁ a ∈ cubeLineEdge k n i₂ x₂ :=
      h ▸ (cubeLineEdge_eq_range_update k n i₁ x₁).symm ▸ ⟨a, rfl⟩
    have hval := hmem i₁ hne; simp only [Function.update_self] at hval
    exact ha (hval.trans (hx₁ i₁ hne).symm)
  subst hi; exact ⟨rfl, fun j hj ↦ hx₁ j hj⟩

/-- The $k$-uniform $n$-dimensional *cube-hypergraph* $\mathcal{Q}_k^n$ on `Fin n → Fin k`: vertex
set `Set.univ` and hyperedges equal to the combinatorial lines `cubeLineEdge k n i x` when
`1 ≤ k` (empty edge set when `k = 0`). -/
def cubeHypergraph (k n : ℕ) : Hypergraph (Fin n → Fin k) where
  vertexSet := Set.univ
  edgeSet :=
    if 1 ≤ k then {e | ∃ (i : Fin n) (x : Fin n → Fin k), e = cubeLineEdge k n i x} else ∅
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Definitional unfolding of `Hypergraph.cubeHypergraph`. -/
lemma cubeHypergraph_def (k n : ℕ) :
    cubeHypergraph k n =
      ⟨Set.univ,
        if 1 ≤ k then
          {e | ∃ (i : Fin n) (x : Fin n → Fin k), e = cubeLineEdge k n i x}
        else ∅,
        fun _ _ ↦ Set.subset_univ _⟩ := rfl

@[simp] theorem cubeHypergraph_vertexSet (k n : ℕ) : V(cubeHypergraph k n) = Set.univ := rfl

@[simp, grind =] theorem mem_cubeHypergraph_edgeSet_iff {k n : ℕ} {e : Set (Fin n → Fin k)} :
    e ∈ E(cubeHypergraph k n) ↔
      1 ≤ k ∧ ∃ (i : Fin n) (x : Fin n → Fin k), e = cubeLineEdge k n i x := by
  by_cases hk : 1 ≤ k <;> simp [cubeHypergraph_def, hk]

/-- For `1 ≤ k`, `cubeHypergraph k n` equals the indexed Cartesian product of `n` copies of
`singleEdgeCube k`. -/
theorem cubeHypergraph_eq_piBoxProd {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    cubeHypergraph k n = piBoxProd (fun _ : Fin n ↦ singleEdgeCube k) := by
  ext
  · simp
  · simp only [mem_cubeHypergraph_edgeSet_iff, mem_piBoxProd_edgeSet_iff, singleEdgeCube_vertexSet,
      mem_singleEdgeCube_edgeSet_iff, hk, true_and, Set.mem_univ, implies_true, cubeLineEdge_def]
    exact ⟨fun ⟨i, x, h⟩ ↦ ⟨i, x, Set.univ, rfl, by rw [h]; ext y; simp⟩,
      fun ⟨i, x, _, h1, h2⟩ ↦ ⟨i, x, by rw [h2, h1]; ext y; simp⟩⟩

/-- Canonical isomorphism `cubeHypergraph k 1 ≃ singleEdgeCube k`. -/
def cubeHypergraphOneIso (k : ℕ) : (cubeHypergraph k 1).Iso (singleEdgeCube k) :=
  Iso.ofBijectiveEdges
    ⟨fun x ↦ ⟨x.val 0, Set.mem_univ _⟩, fun a ↦ ⟨fun _ ↦ a.val, Set.mem_univ _⟩,
      fun ⟨_, _⟩ ↦ Subtype.ext (funext fun j ↦ by rw [Fin.eq_zero j]),
      fun ⟨_, _⟩ ↦ rfl⟩
    (by
      intro e he; obtain ⟨hk, i, x, rfl⟩ := mem_cubeHypergraph_edgeSet_iff.mp he
      exact mem_singleEdgeCube_edgeSet_iff.mpr ⟨hk, iso_map_edge_of_equiv _ _ _ (Set.subset_univ _)
        fun ⟨_, _⟩ ↦ by
          simp only [Set.mem_univ, true_iff, mem_cubeLineEdge_iff]
          exact fun j hj ↦ (hj (Subsingleton.elim j i)).elim⟩)
    (by
      intro f hf; obtain ⟨hk, rfl⟩ := mem_singleEdgeCube_edgeSet_iff.mp hf
      exact mem_cubeHypergraph_edgeSet_iff.mpr ⟨hk, 0, fun _ ↦ ⟨0, hk⟩,
        iso_map_edge_of_equiv _ _ _ (Set.subset_univ _) fun ⟨_, _⟩ ↦ by
          simp only [mem_cubeLineEdge_iff, Set.mem_univ, iff_true]
          exact fun j hj ↦ (hj (Fin.eq_zero j)).elim⟩)

/-- Forward action of `cubeHypergraphOneIso k` on vertices of `cubeHypergraph k 1`. -/
@[simp] theorem cubeHypergraphOneIso_apply (k : ℕ) (x : V(cubeHypergraph k 1)) :
    (cubeHypergraphOneIso k).apply x = x.val 0 := rfl

/-- Inverse action of `cubeHypergraphOneIso k` on vertices of `singleEdgeCube k`. -/
@[simp] theorem cubeHypergraphOneIso_symm_apply (k : ℕ) (a : V(singleEdgeCube k)) :
    (cubeHypergraphOneIso k).symm.apply a = fun _ ↦ a.val := rfl

private lemma fin_snoc_mem_cubeLineEdge_last {k n : ℕ} {x y : Fin n → Fin k} {a b : Fin k} :
    y = x ↔ ∀ j : Fin (n + 1), j ≠ Fin.last n →
      (Fin.snoc y b : Fin (n + 1) → Fin k) j = (Fin.snoc x a : Fin (n + 1) → Fin k) j := by
  refine ⟨fun h j hj ↦ ?_, fun h ↦ funext fun j' ↦ ?_⟩
  · subst h; obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hj; simp
  · simpa using h j'.castSucc (Fin.castSucc_ne_last j')

private lemma fin_snoc_mem_cubeLineEdge_castSucc {k n : ℕ} {i' : Fin n}
    {x y : Fin n → Fin k} {a b : Fin k} :
    ((∀ j' : Fin n, j' ≠ i' → y j' = x j') ∧ b = a) ↔
      ∀ j : Fin (n + 1), j ≠ i'.castSucc →
        (Fin.snoc y b : Fin (n + 1) → Fin k) j = (Fin.snoc x a : Fin (n + 1) → Fin k) j := by
  refine ⟨fun ⟨hy, hba⟩ j ↦ hba ▸ Fin.lastCases (fun _ ↦ by simp) (fun j' hj ↦ by
    simpa using hy j' fun h ↦ hj (congrArg Fin.castSucc h)) j, fun h ↦ ?_⟩
  refine ⟨fun j' hj' ↦ ?_, by simpa using h (Fin.last n) (Fin.castSucc_ne_last i').symm⟩
  simpa using h j'.castSucc (Fin.castSucc_injective n |>.ne hj')

/-- Recursive Cartesian-product decomposition
`cubeHypergraph k (n + 1) ≃ (cubeHypergraph k n).boxProd (singleEdgeCube k)` for `1 ≤ k`. -/
def cubeHypergraphSuccIso (k n : ℕ) (hk : 1 ≤ k) :
    (cubeHypergraph k (n + 1)).Iso ((cubeHypergraph k n).boxProd (singleEdgeCube k)) :=
  Iso.ofBijectiveEdges
    ⟨fun x ↦ ⟨(Fin.init x.val, x.val (Fin.last n)), Set.mem_univ _, Set.mem_univ _⟩,
      fun p ↦ ⟨Fin.snoc p.val.1 p.val.2, Set.mem_univ _⟩,
      fun ⟨x, _⟩ ↦ Subtype.ext (Fin.snoc_init_self x),
      fun ⟨⟨_, _⟩, _⟩ ↦ by ext <;> simp⟩
    (by
      intro e he; obtain ⟨-, i, x, rfl⟩ := mem_cubeHypergraph_edgeSet_iff.mp he
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · refine Or.inr ⟨Fin.init x, Set.mem_univ _, Set.univ,
          mem_singleEdgeCube_edgeSet_iff.mpr ⟨hk, rfl⟩,
          iso_map_edge_of_equiv _ _ _ (fun _ _ ↦ ⟨Set.mem_univ _, Set.mem_univ _⟩)
            fun ⟨⟨_, _⟩, _⟩ ↦ ?_⟩
        simp only [Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true,
          Equiv.coe_fn_symm_mk, mem_cubeLineEdge_iff]
        simpa only [Fin.snoc_init_self] using
          (fin_snoc_mem_cubeLineEdge_last (x := Fin.init x) (a := x (Fin.last n)))
      · refine Or.inl ⟨cubeLineEdge k n i' (Fin.init x),
          mem_cubeHypergraph_edgeSet_iff.mpr ⟨hk, i', Fin.init x, rfl⟩,
          x (Fin.last n), Set.mem_univ _,
          iso_map_edge_of_equiv _ _ _ (fun _ _ ↦ ⟨Set.mem_univ _, Set.mem_univ _⟩)
            fun ⟨⟨_, _⟩, _⟩ ↦ ?_⟩
        simp only [Set.mem_prod, Set.mem_singleton_iff, Equiv.coe_fn_symm_mk, mem_cubeLineEdge_iff]
        simpa only [Fin.snoc_init_self] using
          (fin_snoc_mem_cubeLineEdge_castSucc (i' := i') (x := Fin.init x) (a := x (Fin.last n))))
    (by
      intro f hf
      rcases mem_boxProd_edgeSet_iff.mp hf with ⟨e, he, a, -, rfl⟩ | ⟨y, -, e', he', rfl⟩
      · obtain ⟨-, i', y, rfl⟩ := mem_cubeHypergraph_edgeSet_iff.mp he
        refine mem_cubeHypergraph_edgeSet_iff.mpr ⟨hk, i'.castSucc, Fin.snoc y a,
          iso_map_edge_of_equiv _ _ _ (Set.subset_univ _) fun ⟨z, _⟩ ↦ ?_⟩
        simp only [Equiv.symm_symm, Equiv.coe_fn_mk, Set.mem_prod, mem_cubeLineEdge_iff,
          Set.mem_singleton_iff]
        simpa only [Fin.snoc_init_self] using
          (fin_snoc_mem_cubeLineEdge_castSucc (i' := i') (x := y) (y := Fin.init z)
            (a := a) (b := z (Fin.last n))).symm
      · obtain ⟨-, rfl⟩ := mem_singleEdgeCube_edgeSet_iff.mp he'
        refine mem_cubeHypergraph_edgeSet_iff.mpr ⟨hk, Fin.last n, Fin.snoc y ⟨0, hk⟩,
          iso_map_edge_of_equiv _ _ _ (Set.subset_univ _) fun ⟨z, _⟩ ↦ ?_⟩
        simp only [Equiv.symm_symm, Equiv.coe_fn_mk, Set.mem_prod, Set.mem_singleton_iff,
          Set.mem_univ, and_true, mem_cubeLineEdge_iff]
        simpa only [Fin.snoc_init_self] using
          (fin_snoc_mem_cubeLineEdge_last (x := y) (y := Fin.init z)
            (a := ⟨0, hk⟩) (b := z (Fin.last n))).symm)

/-- Forward action of `cubeHypergraphSuccIso k n hk` on vertices of `cubeHypergraph k (n + 1)`. -/
@[simp] theorem cubeHypergraphSuccIso_apply {k n : ℕ} (hk : 1 ≤ k)
    (x : V(cubeHypergraph k (n + 1))) :
    (cubeHypergraphSuccIso k n hk).apply x = (Fin.init x.val, x.val (Fin.last n)) := rfl

/-- Inverse action of `cubeHypergraphSuccIso k n hk` on product vertices. -/
@[simp] theorem cubeHypergraphSuccIso_symm_apply {k n : ℕ} (hk : 1 ≤ k)
    (p : V((cubeHypergraph k n).boxProd (singleEdgeCube k))) :
    (cubeHypergraphSuccIso k n hk).symm.apply p = Fin.snoc p.val.1 p.val.2 := rfl

/-- For `1 ≤ k`, `cubeHypergraph k n` is `k`-uniform. -/
theorem isUniform_cubeHypergraph {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (cubeHypergraph k n).IsUniform k := by
  rw [cubeHypergraph_eq_piBoxProd hk n]
  exact IsUniform.piBoxProd fun _ ↦ isUniform_singleEdgeCube k

/-- For `2 ≤ k`, `cubeHypergraph k n` is linear. -/
theorem isLinear_cubeHypergraph {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    (cubeHypergraph k n).IsLinear := by
  rw [cubeHypergraph_eq_piBoxProd (by omega) n]
  exact IsLinear.piBoxProd fun _ ↦ isLinear_singleEdgeCube k

/-- The cube-hypergraph `cubeHypergraph k n` has order `k ^ n`. -/
@[simp] theorem cubeHypergraph_order (k n : ℕ) : (cubeHypergraph k n).order = k ^ n := by
  simp [order_def]

/-- For `2 ≤ k`, the cube-hypergraph `cubeHypergraph k n` has size `n * k ^ (n - 1)`. -/
theorem cubeHypergraph_size {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    (cubeHypergraph k n).size = n * k ^ (n - 1) := by
  rcases n with _ | m
  · have hemp : E(cubeHypergraph k 0) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
      obtain ⟨-, i, -⟩ := mem_cubeHypergraph_edgeSet_iff.mp he; exact Fin.elim0 i
    simp [size_def, hemp]
  · simp only [Nat.add_sub_cancel]
    let φ : Fin (m + 1) × (Fin m → Fin k) → Set (Fin (m + 1) → Fin k) :=
      fun p ↦ cubeLineEdge k (m + 1) p.1 (p.1.insertNth ⟨0, by omega⟩ p.2)
    have hinj : Function.Injective φ := by
      rintro ⟨i₁, y₁⟩ ⟨i₂, y₂⟩ heq
      obtain ⟨rfl, hagree⟩ := (cubeLineEdge_eq_iff hk).mp heq
      refine Prod.ext rfl (funext fun j ↦ ?_)
      simpa [Fin.insertNth_apply_succAbove] using
        hagree (i₁.succAbove j) (Fin.succAbove_ne i₁ j)
    have hrange : Set.range φ = E(cubeHypergraph k (m + 1)) := by
      ext e
      simp only [Set.mem_range, Prod.exists, mem_cubeHypergraph_edgeSet_iff, show 1 ≤ k by omega,
        true_and]
      refine ⟨fun ⟨i, y, h⟩ ↦ ⟨i, i.insertNth ⟨0, by omega⟩ y, h.symm⟩,
        fun ⟨i, x, h⟩ ↦ ⟨i, i.removeNth x, ?_⟩⟩
      refine ((cubeLineEdge_eq_iff hk).mpr ⟨rfl, fun j hj ↦ ?_⟩).trans h.symm
      obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
      simp [Fin.insertNth_apply_succAbove, Fin.removeNth]
    rw [size_def, ← hrange, ← Set.image_univ, Set.ncard_image_of_injective Set.univ hinj]; simp

/-- For `1 ≤ k`, the primal graph of `cubeHypergraph k n` equals
`SimpleGraph.uniformHammingGraph n k`. -/
theorem primalGraph_cubeHypergraph {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (cubeHypergraph k n).primalGraph = SimpleGraph.uniformHammingGraph n k := by
  ext x y; simp only [primalGraph_adj, SimpleGraph.uniformHammingGraph_adj]
  refine ⟨?_, fun ⟨i, hne, hother⟩ ↦ ?_⟩
  · rintro ⟨hne, -, e, he, hx, hy⟩
    obtain ⟨-, i, z, rfl⟩ := mem_cubeHypergraph_edgeSet_iff.mp he
    have hother : ∀ j, j ≠ i → x j = y j := fun j hj ↦ (hx j hj).trans (hy j hj).symm
    exact ⟨i, fun h ↦ hne (funext fun j ↦
      if hji : j = i then hji ▸ h else hother j hji), hother⟩
  · have hxy : x ≠ y := fun h ↦ hne (congrFun h i)
    exact ⟨hxy, hxy, cubeLineEdge k n i x,
      mem_cubeHypergraph_edgeSet_iff.mpr ⟨hk, i, x, rfl⟩,
      mem_cubeLineEdge_self k n i x, fun j hj ↦ (hother j hj).symm⟩

/-- For `1 ≤ k`, the cube-hypergraph `cubeHypergraph k n` is connected. -/
theorem isConnected_cubeHypergraph {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (cubeHypergraph k n).IsConnected := by
  rw [cubeHypergraph_eq_piBoxProd hk n]
  exact IsConnected.piBoxProd fun _ ↦ isConnected_singleEdgeCube hk

/-- For `1 ≤ k`, the extended distance in `cubeHypergraph k n` equals `hammingDist`. -/
theorem cubeHypergraph_edist_eq_hammingDist {k : ℕ} (hk : 1 ≤ k) (n : ℕ)
    (x y : Fin n → Fin k) :
    (cubeHypergraph k n).edist x y = (hammingDist x y : ℕ∞) := by
  let e : ((cubeHypergraph k n).primalGraph.induce V(cubeHypergraph k n)) ≃g
      (cubeHypergraph k n).primalGraph :=
    { toEquiv := Equiv.Set.univ _, map_rel_iff' := Iff.rfl }
  have h1 := (cubeHypergraph k n).edist_eq_primalGraph_induce_edist
    ⟨x, Set.mem_univ x⟩ ⟨y, Set.mem_univ y⟩
  have h2 : ((cubeHypergraph k n).primalGraph.induce V(cubeHypergraph k n)).edist
      ⟨x, Set.mem_univ x⟩ ⟨y, Set.mem_univ y⟩ =
      (cubeHypergraph k n).primalGraph.edist x y :=
    (e.edist_eq ⟨x, Set.mem_univ x⟩ ⟨y, Set.mem_univ y⟩).symm
  rw [h1, h2, primalGraph_cubeHypergraph hk n, SimpleGraph.edist_uniformHammingGraph]

/-- For `1 ≤ k`, the natural distance in `cubeHypergraph k n` equals `hammingDist`. -/
theorem cubeHypergraph_dist_eq_hammingDist {k : ℕ} (hk : 1 ≤ k) (n : ℕ)
    (x y : Fin n → Fin k) :
    (cubeHypergraph k n).dist x y = hammingDist x y := by
  rw [dist_def, cubeHypergraph_edist_eq_hammingDist hk n x y, ENat.toNat_natCast]

/-- Canonical graph isomorphism identifying `(cubeHypergraph 2 n).primalGraph` with the
$n$-dimensional binary hypercube graph `SimpleGraph.hypercubeGraph n`. -/
def cubeHypergraphTwoPrimalGraphIsoHypercubeGraph (n : ℕ) :
    (cubeHypergraph 2 n).primalGraph ≃g SimpleGraph.hypercubeGraph n where
  toEquiv := (SimpleGraph.uniformHammingGraphTwoIsoHypercubeGraph n).toEquiv
  map_rel_iff' := by
    intro x y; rw [primalGraph_cubeHypergraph (by decide) n]
    exact (SimpleGraph.uniformHammingGraphTwoIsoHypercubeGraph n).map_rel_iff'

/-- Forward action of `cubeHypergraphTwoPrimalGraphIsoHypercubeGraph n` on binary tuples. -/
@[simp] theorem cubeHypergraphTwoPrimalGraphIsoHypercubeGraph_apply (n : ℕ) (x : Fin n → Fin 2) :
    cubeHypergraphTwoPrimalGraphIsoHypercubeGraph n x =
      SimpleGraph.uniformHammingGraphTwoIsoHypercubeGraph n x := rfl

/-- Inverse action of `cubeHypergraphTwoPrimalGraphIsoHypercubeGraph n` on `Bool` tuples. -/
@[simp] theorem cubeHypergraphTwoPrimalGraphIsoHypercubeGraph_symm_apply (n : ℕ)
    (y : Fin n → Bool) :
    (cubeHypergraphTwoPrimalGraphIsoHypercubeGraph n).symm y =
      (SimpleGraph.uniformHammingGraphTwoIsoHypercubeGraph n).symm y := rfl

end CubeHypergraph

section Witnesses

/-- `[Nontrivial]` concrete witness on the $3$-uniform $2$-dimensional cube-hypergraph
`cubeHypergraph 3 2`: it has order `9`, size `6`, is `3`-uniform, linear, and connected, and the
vertices `(0, 0)` and `(1, 1)` have distance `2` (and are non-adjacent). -/
theorem cubeHypergraph_three_two_witness :
    (cubeHypergraph 3 2).order = 9 ∧ (cubeHypergraph 3 2).size = 6 ∧
      (cubeHypergraph 3 2).IsUniform 3 ∧ (cubeHypergraph 3 2).IsLinear ∧
      (cubeHypergraph 3 2).IsConnected ∧
      (cubeHypergraph 3 2).dist (fun _ : Fin 2 ↦ (0 : Fin 3))
        (fun _ : Fin 2 ↦ (1 : Fin 3)) = 2 ∧
      ¬ (cubeHypergraph 3 2).Adj (fun _ : Fin 2 ↦ (0 : Fin 3))
        (fun _ : Fin 2 ↦ (1 : Fin 3)) := by
  refine ⟨by rw [cubeHypergraph_order]; decide,
    by rw [cubeHypergraph_size (by decide)]; decide,
    isUniform_cubeHypergraph (by decide) 2, isLinear_cubeHypergraph (by decide) 2,
    isConnected_cubeHypergraph (by decide) 2,
    by rw [cubeHypergraph_dist_eq_hammingDist (by decide) 2]; decide, fun hadj ↦ ?_⟩
  have h1 := dist_eq_one_iff.mpr ⟨fun h ↦ by simpa using congrFun h 0, hadj⟩
  rw [cubeHypergraph_dist_eq_hammingDist (by decide) 2] at h1; revert h1; decide

end Witnesses

end Hypergraph
