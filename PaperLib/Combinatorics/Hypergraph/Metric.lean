module

public import PaperLib.Combinatorics.Hypergraph.BergePath
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Hyperedge Deletion, Graph Distance, Isometric Subhypergraphs, and Metric Convexity

Foundational metric and structural infrastructure for set-based undirected hypergraphs
(`Hypergraph V`), extending `PaperLib.Combinatorics.Hypergraph.BergePath`: hyperedge deletion,
additional isomorphism APIs (`Iso.ofBijectiveEdges`, `Iso.apply`, `Iso.mapSet`, `Iso.edgeEquiv`,
`Iso.adj_iff`, `Iso.vertReachable_iff`, `Iso.isLinear_iff`), primal-graph walk lifting and
Berge-path shortening (`Walk.toPrimalInduceWalk`, `Walk.ofPrimalWalk`, `Walk.exists_isPath_le`),
extended (`ℕ∞`) and natural (`ℕ`) distances, isometric subhypergraphs and embeddings, and metrically
convex vertex sets.

## Main declarations

- `Hypergraph.deleteEdges`, `Hypergraph.deleteEdge`: hyperedge deletion preserving `V(H)`,
  uniformity, and linearity.
- `Hypergraph.Iso.ofBijectiveEdges`, `Hypergraph.Iso.apply`, `Hypergraph.Iso.mapSet`,
  `Hypergraph.Iso.edgeEquiv`, `Hypergraph.Iso.adj_iff`, `Hypergraph.Iso.vertReachable_iff`,
  `Hypergraph.Iso.isLinear_iff`: additional hypergraph isomorphism constructors and transport APIs
  building on `PaperLib.Combinatorics.Hypergraph.BergePath`.
- `Hypergraph.Walk.vertReachable`, `Hypergraph.Walk.toPrimalInduceWalk`,
  `Hypergraph.Walk.ofPrimalWalk`, `Hypergraph.Walk.exists_isPath_le`: primal-graph walk bridge and
  length-nonincreasing Berge-path shortening.
- `Hypergraph.edist`, `Hypergraph.dist`: `ℕ∞`- and `ℕ`-valued shortest-walk distances matching
  `(H.primalGraph.induce V(H)).edist`, shortest Berge-path existence, and metric properties.
- `Hypergraph.IsIsometricSubhypergraph`, `Hypergraph.IsIsometricEmb`, `Hypergraph.IsConvexSet`:
  isometric subhypergraphs/embeddings and metrically convex vertex sets.
- `Hypergraph.exists_isIsometricSubhypergraph_and_not`,
  `Hypergraph.exists_isConvexSet_and_not`: `[Nontrivial]` witnesses on `Fin 3`.

## References

* Sandi Klavžar, Gašper Domen Romih, *The Cut Method on Hypergraphs for the Wiener Index*,
  arXiv:2303.11644 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Hypergraph

section EdgeDeletion

variable {V : Type*} (H : Hypergraph V)

/-- Deletion of a family `F` of hyperedges from `H`, keeping `V(H)` and edge set `E(H) \ F`. -/
def deleteEdges (F : Set (Set V)) : Hypergraph V where
  vertexSet := V(H)
  edgeSet := E(H) \ F
  subset_vertexSet_of_mem_edgeSet' _ he := H.subset_vertexSet_of_mem_edgeSet he.1

/-- `H.deleteEdges F` coincides with the spanning subhypergraph on `E(H) \ F`. -/
theorem deleteEdges_eq_spanningSub (F : Set (Set V)) :
    H.deleteEdges F = H.spanningSub (E(H) \ F) := by ext <;> simp [deleteEdges]

@[simp] theorem deleteEdges_vertexSet (F : Set (Set V)) : V(H.deleteEdges F) = V(H) := rfl

@[simp] theorem deleteEdges_edgeSet (F : Set (Set V)) : E(H.deleteEdges F) = E(H) \ F := rfl

@[grind =] theorem mem_deleteEdges_edgeSet_iff {H : Hypergraph V} {F : Set (Set V)}
    {e : Set V} : e ∈ E(H.deleteEdges F) ↔ e ∈ E(H) ∧ e ∉ F := Iff.rfl

@[simp] theorem deleteEdges_empty : H.deleteEdges ∅ = H := by ext <;> simp

/-- `H.deleteEdges F` is a subhypergraph of `H`. -/
theorem isSubhypergraph_deleteEdges (F : Set (Set V)) : (H.deleteEdges F).IsSubhypergraph H :=
  ⟨Set.Subset.rfl, Set.sdiff_subset⟩

/-- Deleting hyperedges preserves `r`-uniformity. -/
theorem IsUniform.deleteEdges {H : Hypergraph V} {r : ℕ} (hu : H.IsUniform r) (F : Set (Set V)) :
    (H.deleteEdges F).IsUniform r := fun _ he ↦ hu _ he.1

/-- Deleting hyperedges preserves linearity. -/
theorem IsLinear.deleteEdges {H : Hypergraph V} (hlin : H.IsLinear) (F : Set (Set V)) :
    (H.deleteEdges F).IsLinear := by
  rw [isLinear_def]; exact fun _ he₁ _ he₂ hne ↦ hlin.inter_subsingleton he₁.1 he₂.1 hne

/-- Deletion of a single hyperedge `e` from `H`. -/
def deleteEdge (e : Set V) : Hypergraph V := H.deleteEdges {e}

/-- Definitional unfolding of `Hypergraph.deleteEdge`. -/
lemma deleteEdge_def (e : Set V) : H.deleteEdge e = H.deleteEdges {e} := rfl

@[simp] theorem deleteEdge_vertexSet (e : Set V) : V(H.deleteEdge e) = V(H) := rfl

@[simp] theorem deleteEdge_edgeSet (e : Set V) : E(H.deleteEdge e) = E(H) \ {e} := rfl

@[grind =] theorem mem_deleteEdge_edgeSet_iff {H : Hypergraph V} {e f : Set V} :
    f ∈ E(H.deleteEdge e) ↔ f ∈ E(H) ∧ f ≠ e := by simp [deleteEdge_def]

/-- `H.deleteEdge e` is a subhypergraph of `H`. -/
theorem isSubhypergraph_deleteEdge (e : Set V) : (H.deleteEdge e).IsSubhypergraph H :=
  H.isSubhypergraph_deleteEdges {e}

end EdgeDeletion

section IsoApi

variable {U V W : Type*}

namespace Iso

variable {G : Hypergraph V} {H : Hypergraph W}

/-- Construct a hypergraph isomorphism `G.Iso H` from a bijection `toEquiv : V(G) ≃ V(H)` whose
induced subset map preserves hyperedges in both directions. -/
def ofBijectiveEdges (toEquiv : V(G) ≃ V(H))
    (hmap : ∀ e ∈ E(G), Hypergraph.mapSet toEquiv e ∈ E(H))
    (hsymm : ∀ f ∈ E(H), Hypergraph.mapSet toEquiv.symm f ∈ E(G)) : G.Iso H where
  toEquiv := toEquiv
  map_edgeSet' := by
    ext f; simp only [Set.mem_image]
    refine ⟨fun ⟨e, he, hf⟩ ↦ hf ▸ hmap e he, fun hf ↦
      ⟨Hypergraph.mapSet toEquiv.symm f, hsymm f hf,
        Hypergraph.mapSet_mapSet_symm toEquiv (H.subset_vertexSet_of_mem_edgeSet hf)⟩⟩

@[simp] theorem ofBijectiveEdges_toEquiv (toEquiv : V(G) ≃ V(H))
    (hmap : ∀ e ∈ E(G), Hypergraph.mapSet toEquiv e ∈ E(H))
    (hsymm : ∀ f ∈ E(H), Hypergraph.mapSet toEquiv.symm f ∈ E(G)) :
    (ofBijectiveEdges toEquiv hmap hsymm).toEquiv = toEquiv := rfl

/-- Underlying vertex image `(φ.toEquiv v : W)` of a vertex `v : V(G)` under `φ : G.Iso H`. -/
def apply (φ : G.Iso H) (v : V(G)) : W := (φ.toEquiv v : W)

/-- Definitional unfolding of `Hypergraph.Iso.apply`. -/
lemma apply_def (φ : G.Iso H) (v : V(G)) : φ.apply v = (φ.toEquiv v : W) := rfl

/-- Every image `φ.apply v` belongs to `V(H)`. -/
theorem apply_mem_vertexSet (φ : G.Iso H) (v : V(G)) : φ.apply v ∈ V(H) := (φ.toEquiv v).property

@[simp] theorem refl_apply (H : Hypergraph V) (v : V(H)) : (Iso.refl H).apply v = v.val := rfl

@[simp] theorem trans_apply {F : Hypergraph U} (φ : F.Iso G) (ψ : G.Iso H) (v : V(F)) :
    (φ.trans ψ).apply v = ψ.apply (φ.toEquiv v) := rfl

/-- The pushforward `Hypergraph.mapSet φ.toEquiv s` of a subset `s : Set V` along `φ : G.Iso H`. -/
def mapSet (φ : G.Iso H) (s : Set V) : Set W := Hypergraph.mapSet φ.toEquiv s

/-- Definitional unfolding of `Hypergraph.Iso.mapSet`. -/
lemma mapSet_def (φ : G.Iso H) (s : Set V) : φ.mapSet s = Hypergraph.mapSet φ.toEquiv s := rfl

@[simp, grind =] theorem mem_mapSet_iff (φ : G.Iso H) {s : Set V} {w : W} :
    w ∈ φ.mapSet s ↔ ∃ hw : w ∈ V(H), (φ.toEquiv.symm ⟨w, hw⟩ : V) ∈ s := by
  rw [mapSet_def, Hypergraph.mem_mapSet_iff]
  exact ⟨fun ⟨x, hx, hxw⟩ ↦ ⟨hxw ▸ (φ.toEquiv x).property, by
      have : φ.toEquiv.symm ⟨w, hxw ▸ (φ.toEquiv x).property⟩ = x :=
        φ.toEquiv.symm_apply_eq.mpr (Subtype.ext hxw.symm)
      simpa [this] using hx⟩,
    fun ⟨hw, hx⟩ ↦ ⟨φ.toEquiv.symm ⟨w, hw⟩, hx, by simp⟩⟩

/-- Every image `φ.mapSet s` is contained in `V(H)`. -/
theorem mapSet_subset_vertexSet (φ : G.Iso H) (s : Set V) : φ.mapSet s ⊆ V(H) :=
  Hypergraph.mapSet_subset_vertexSet φ.toEquiv s

/-- An image vertex `φ.toEquiv u` lies in `φ.mapSet s` iff `(u : V) ∈ s`. -/
theorem apply_mem_mapSet_iff (φ : G.Iso H) {s : Set V} {u : V(G)} :
    (φ.toEquiv u : W) ∈ φ.mapSet s ↔ (u : V) ∈ s :=
  Hypergraph.val_mem_mapSet_iff φ.toEquiv u

/-- Forward preservation of hyperedges under `φ.mapSet`. -/
theorem mapSet_mem_edgeSet (φ : G.Iso H) {e : Set V} (he : e ∈ E(G)) : φ.mapSet e ∈ E(H) :=
  (φ.mapSet_mem_edgeSet_iff (G.subset_vertexSet_of_mem_edgeSet he)).mpr he

/-- Inverse preservation of hyperedges under `φ.symm.mapSet`. -/
theorem symm_mapSet_mem_edgeSet (φ : G.Iso H) {f : Set W} (hf : f ∈ E(H)) :
    φ.symm.mapSet f ∈ E(G) := φ.symm.mapSet_mem_edgeSet hf

/-- Applying `φ.symm.mapSet` after `φ.mapSet` recovers any subset `s ⊆ V(G)`. -/
theorem symm_mapSet_mapSet (φ : G.Iso H) {s : Set V} (hs : s ⊆ V(G)) :
    φ.symm.mapSet (φ.mapSet s) = s := Hypergraph.mapSet_symm_mapSet φ.toEquiv hs

/-- Applying `φ.mapSet` after `φ.symm.mapSet` recovers any subset `t ⊆ V(H)`. -/
theorem mapSet_symm_mapSet (φ : G.Iso H) {t : Set W} (ht : t ⊆ V(H)) :
    φ.mapSet (φ.symm.mapSet t) = t := Hypergraph.mapSet_mapSet_symm φ.toEquiv ht

/-- For `e ⊆ V(G)`, `φ.mapSet e ∈ E(H)` if and only if `e ∈ E(G)`. -/
theorem mapSet_mem_edgeSet_iff' (φ : G.Iso H) {e : Set V} (he : e ⊆ V(G)) :
    φ.mapSet e ∈ E(H) ↔ e ∈ E(G) := φ.mapSet_mem_edgeSet_iff he

/-- The induced bijection between hyperedge sets `E(G) ≃ E(H)`. -/
def edgeEquiv (φ : G.Iso H) : E(G) ≃ E(H) where
  toFun e := ⟨φ.mapSet e.val, φ.mapSet_mem_edgeSet e.property⟩
  invFun f := ⟨φ.symm.mapSet f.val, φ.symm_mapSet_mem_edgeSet f.property⟩
  left_inv e := Subtype.ext (φ.symm_mapSet_mapSet (G.subset_vertexSet_of_mem_edgeSet e.property))
  right_inv f := Subtype.ext (φ.mapSet_symm_mapSet (H.subset_vertexSet_of_mem_edgeSet f.property))

@[simp] theorem edgeEquiv_apply (φ : G.Iso H) (e : E(G)) : (φ.edgeEquiv e : Set W) =
    φ.mapSet e.val :=
  rfl

@[simp] theorem edgeEquiv_symm_apply (φ : G.Iso H) (f : E(H)) :
    (φ.edgeEquiv.symm f : Set V) = φ.symm.mapSet f.val := rfl

/-- Hypergraph isomorphisms preserve and reflect vertex adjacency on `V(G)`. -/
theorem adj_iff (φ : G.Iso H) {u v : V(G)} : H.Adj (φ.toEquiv u) (φ.toEquiv v) ↔ G.Adj u v :=
  ⟨fun ⟨hne, f, hf, hu, hv⟩ ↦
      ⟨fun huv ↦ hne (congrArg (fun x ↦ (φ.toEquiv x : W)) (Subtype.ext huv)),
        φ.symm.mapSet f, φ.symm_mapSet_mem_edgeSet hf,
        φ.symm.mem_mapSet_iff.mpr ⟨u.property, by simpa using hu⟩,
        φ.symm.mem_mapSet_iff.mpr ⟨v.property, by simpa using hv⟩⟩,
    fun ⟨hne, e, he, hu, hv⟩ ↦
      ⟨fun huv ↦ hne (congrArg Subtype.val (φ.toEquiv.injective (Subtype.ext huv))),
        φ.mapSet e, φ.mapSet_mem_edgeSet he,
        φ.apply_mem_mapSet_iff.mpr hu, φ.apply_mem_mapSet_iff.mpr hv⟩⟩

private theorem vertReachable_of_iso (φ : G.Iso H) {x y : V(G)} (h : G.VertReachable x y) :
    H.VertReachable (φ.toEquiv x) (φ.toEquiv y) := by
  have key : ∀ {a b : V}, Relation.ReflTransGen G.Adj a b → ∀ (ha : a ∈ V(G)) (hb : b ∈ V(G)),
      H.VertReachable (φ.toEquiv ⟨a, ha⟩) (φ.toEquiv ⟨b, hb⟩) := by
    intro a b hr ha hb
    induction hr with
    | refl => exact VertReachable.refl (φ.toEquiv ⟨a, ha⟩).property
    | @tail c d _ hadj ih =>
      obtain ⟨hcd, e, he, hc, hd⟩ := hadj; have hcV := G.mem_vertexSet_of_mem_edgeSet he hc
      exact (ih hcV).trans (VertReachable.of_adj
        ((φ.adj_iff (u := ⟨c, hcV⟩) (v := ⟨d, hb⟩)).mpr ⟨hcd, e, he, hc, hd⟩))
  exact key h.2.2 x.property y.property

/-- Hypergraph isomorphisms preserve and reflect vertex reachability on `V(G)`. -/
theorem vertReachable_iff (φ : G.Iso H) {u v : V(G)} :
    H.VertReachable (φ.toEquiv u) (φ.toEquiv v) ↔ G.VertReachable u v :=
  ⟨fun h ↦ by simpa using φ.symm.vertReachable_of_iso h, φ.vertReachable_of_iso⟩

private theorem isLinear_of_iso (φ : G.Iso H) (hlin : G.IsLinear) : H.IsLinear := by
  rw [isLinear_def]; intro f₁ hf₁ f₂ hf₂ hne x hx y hy
  have hne' : φ.symm.mapSet f₁ ≠ φ.symm.mapSet f₂ := fun heq ↦ hne (by
    have h := congrArg φ.mapSet heq
    rwa [φ.mapSet_symm_mapSet (H.subset_vertexSet_of_mem_edgeSet hf₁),
      φ.mapSet_symm_mapSet (H.subset_vertexSet_of_mem_edgeSet hf₂)] at h)
  have hmem : ∀ {z : W} (hz : z ∈ f₁ ∩ f₂),
      (φ.toEquiv.symm ⟨z, H.mem_vertexSet_of_mem_edgeSet hf₁ hz.1⟩ : V) ∈
        φ.symm.mapSet f₁ ∩ φ.symm.mapSet f₂ := fun hz ↦
    ⟨φ.symm.apply_mem_mapSet_iff.mpr hz.1, φ.symm.apply_mem_mapSet_iff.mpr hz.2⟩
  exact congrArg Subtype.val (φ.toEquiv.symm.injective (Subtype.ext (hlin.inter_subsingleton
    (φ.symm_mapSet_mem_edgeSet hf₁) (φ.symm_mapSet_mem_edgeSet hf₂) hne' (hmem hx) (hmem hy))))

/-- Hypergraph isomorphisms preserve linearity. -/
theorem isLinear_iff (φ : G.Iso H) : G.IsLinear ↔ H.IsLinear :=
  ⟨φ.isLinear_of_iso, φ.symm.isLinear_of_iso⟩

end Iso

end IsoApi

section WalkMetricBridge

variable {V W : Type*}

namespace Walk

variable {H : Hypergraph V}

/-- A Berge walk from `u` to `v` witnesses `H.VertReachable u v`. -/
theorem vertReachable {u v : V} (w : H.Walk u v) : H.VertReachable u v := by
  induction w with
  | nil hu => exact VertReachable.refl hu
  | cons _ he hu hv _ _ ih => exact (VertReachable.of_mem_edgeSet he hu hv).trans ih

/-- Convert a Berge walk in `H` into a walk in `H.primalGraph.induce V(H)`. -/
def toPrimalInduceWalk : ∀ {u v : V} (w : H.Walk u v),
    (H.primalGraph.induce V(H)).Walk ⟨u, w.start_mem⟩ ⟨v, w.end_mem⟩
  | _, _, .nil _ => .nil
  | _, _, .cons e he hu hv huv p =>
    .cons (SimpleGraph.induce_adj.mpr (primalGraph_adj.mpr ⟨huv, huv, e, he, hu, hv⟩))
      p.toPrimalInduceWalk

@[simp] theorem length_toPrimalInduceWalk {u v : V} (w : H.Walk u v) :
    w.toPrimalInduceWalk.length = w.length := by
  induction w with | nil _ => rfl | cons _ _ _ _ _ _ ih => simp [toPrimalInduceWalk, ih]

/-- Lift a walk in `H.primalGraph.induce V(H)` to a Berge walk in `H` of the same length. -/
noncomputable def ofPrimalWalk :
    ∀ {u v : V(H)}, (H.primalGraph.induce V(H)).Walk u v → H.Walk u.val v.val
  | u, _, .nil => .nil u.property
  | _, _, .cons hadj p =>
    let h := primalGraph_adj.mp (SimpleGraph.induce_adj.mp hadj)
    let he := Classical.choose_spec h.2.2
    .cons (Classical.choose h.2.2) he.1 he.2.1 he.2.2 h.1 (ofPrimalWalk p)

@[simp] theorem length_ofPrimalWalk {u v : V(H)} (p : (H.primalGraph.induce V(H)).Walk u v) :
    (Walk.ofPrimalWalk p).length = p.length := by
  induction p with | nil => rfl | cons _ _ ih => simp [ofPrimalWalk, ih]

private lemma dropTo_vertex : ∀ {u v : V} (w : H.Walk u v) {x : V}, x ∈ w.vertices →
    ∃ q : H.Walk x v, q.length ≤ w.length ∧
      (∀ e ∈ q.edges, e ∈ w.edges) ∧ (∀ y ∈ q.vertices, y ∈ w.vertices)
  | _, _, .nil hu, x, hx => by
    simp only [vertices_nil, List.mem_singleton] at hx; subst hx
    exact ⟨.nil hu, le_rfl, fun _ h ↦ h, fun _ h ↦ h⟩
  | _, _, .cons e he hu hv huv p, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨.cons e he hu hv huv p, le_rfl, fun _ h ↦ h, fun _ h ↦ h⟩
    · obtain ⟨q, hlen, heq, hsq⟩ := dropTo_vertex p hx
      exact ⟨q, hlen.trans (Nat.le_succ _), fun f hf ↦ List.mem_cons_of_mem _ (heq f hf),
        fun y hy ↦ List.mem_cons_of_mem _ (hsq y hy)⟩

private lemma shortcut_edge : ∀ {u v : V} (w : H.Walk u v) {e : Set V}, e ∈ w.edges →
    ∃ (z : V) (_ : z ∈ e) (q : H.Walk z v), q.length < w.length ∧
      (∀ f ∈ q.edges, f ∈ w.edges) ∧ (∀ y ∈ q.vertices, y ∈ w.vertices)
  | _, _, .nil _, _, he => by simp at he
  | _, _, .cons _ _ _ hv' _ p, _, he => by
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨_, hv', p, Nat.lt_succ_self _,
        fun _ hf ↦ List.mem_cons_of_mem _ hf, fun _ hy ↦ List.mem_cons_of_mem _ hy⟩
    · obtain ⟨z, hz, q, hlen, heq, hsq⟩ := shortcut_edge p he
      exact ⟨z, hz, q, Nat.lt_trans hlen (Nat.lt_succ_self _),
        fun f hf ↦ List.mem_cons_of_mem _ (heq f hf), fun y hy ↦ List.mem_cons_of_mem _ (hsq y hy)⟩

/-- Every Berge walk `w : H.Walk u v` shortens to a Berge path `p : H.Walk u v` of length at most
`w.length` using only vertices from `w.vertices` and hyperedges from `w.edges`. -/
theorem exists_isPath_le {u v : V} (w : H.Walk u v) :
    ∃ p : H.Walk u v, p.IsPath ∧ p.length ≤ w.length ∧
      (∀ e ∈ p.edges, e ∈ w.edges) ∧ (∀ x ∈ p.vertices, x ∈ w.vertices) := by
  classical
  have key : ∀ n : ℕ, ∀ {a b : V} (r : H.Walk a b), r.length = n →
      ∃ p : H.Walk a b, p.IsPath ∧ p.length ≤ r.length ∧
        (∀ e ∈ p.edges, e ∈ r.edges) ∧ (∀ x ∈ p.vertices, x ∈ r.vertices) := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a b r hlen; cases r with
      | nil ha => exact ⟨.nil ha, isPath_nil ha, le_rfl, fun _ h ↦ h, fun _ h ↦ h⟩
      | @cons _ c _ e he ha hc hac q =>
        simp only [length_cons] at hlen
        by_cases haq : a ∈ q.vertices
        · obtain ⟨r₁, hlen₁, he₁, hs₁⟩ := dropTo_vertex q haq
          obtain ⟨p, hp, hplen, hpe, hps⟩ := ih r₁.length (by omega) r₁ rfl
          exact ⟨p, hp, by simp; omega, fun f hf ↦ List.mem_cons_of_mem _ (he₁ f (hpe f hf)),
            fun x hx ↦ List.mem_cons_of_mem _ (hs₁ x (hps x hx))⟩
        · by_cases heq : e ∈ q.edges
          · obtain ⟨z, hz, r₁, hlt₁, he₁, hs₁⟩ := shortcut_edge q heq
            by_cases haz : a = z
            · subst haz; obtain ⟨p, hp, hplen, hpe, hps⟩ := ih r₁.length (by omega) r₁ rfl
              exact ⟨p, hp, by simp; omega, fun f hf ↦ List.mem_cons_of_mem _ (he₁ f (hpe f hf)),
                fun x hx ↦ List.mem_cons_of_mem _ (hs₁ x (hps x hx))⟩
            · let r₂ : H.Walk a b := .cons e he ha hz haz r₁
              obtain ⟨p, hp, hplen, hpe, hps⟩ := ih r₂.length (by simp [r₂]; omega) r₂ rfl
              refine ⟨p, hp, by simp [r₂] at hplen ⊢; omega,
                fun f hf ↦ (List.mem_cons.mp (hpe f hf)).elim (· ▸ List.mem_cons_self)
                  (fun h ↦ List.mem_cons_of_mem _ (he₁ f h)),
                fun x hx ↦ (List.mem_cons.mp (hps x hx)).elim (· ▸ List.mem_cons_self)
                  (fun h ↦ List.mem_cons_of_mem _ (hs₁ x h))⟩
          · obtain ⟨p, hp, hplen, hpe, hps⟩ := ih q.length (by omega) q rfl
            refine ⟨.cons e he ha hc hac p,
              ⟨List.nodup_cons.mpr ⟨fun h ↦ haq (hps a h), hp.1⟩,
                List.nodup_cons.mpr ⟨fun h ↦ heq (hpe e h), hp.2⟩⟩, by simp; omega,
              fun f hf ↦ (List.mem_cons.mp hf).elim (· ▸ List.mem_cons_self)
                (fun h ↦ List.mem_cons_of_mem _ (hpe f h)),
              fun x hx ↦ (List.mem_cons.mp hx).elim (· ▸ List.mem_cons_self)
                (fun h ↦ List.mem_cons_of_mem _ (hps x h))⟩
  exact key w.length w rfl

end Walk

end WalkMetricBridge

section Distance

variable {V W : Type*}

/-- The *extended distance* `H.edist u v : ℕ∞` between `u` and `v` in `H`: the infimum of lengths
of Berge walks from `u` to `v` (`⊤` when `¬ H.VertReachable u v`). -/
noncomputable def edist (H : Hypergraph V) (u v : V) : ℕ∞ := ⨅ (w : H.Walk u v), (w.length : ℕ∞)

/-- Definitional unfolding of `Hypergraph.edist`. -/
lemma edist_def (H : Hypergraph V) (u v : V) :
    H.edist u v = ⨅ (w : H.Walk u v), (w.length : ℕ∞) := rfl

/-- The *natural distance* `H.dist u v : ℕ` between `u` and `v` in `H`, defined as
`(H.edist u v).toNat` (`0` when `¬ H.VertReachable u v`). -/
noncomputable def dist (H : Hypergraph V) (u v : V) : ℕ := (H.edist u v).toNat

/-- Definitional unfolding of `Hypergraph.dist`. -/
lemma dist_def (H : Hypergraph V) (u v : V) : H.dist u v = (H.edist u v).toNat := rfl

/-- `H.edist u v` is at most the length of any Berge walk `w : H.Walk u v`. -/
theorem edist_le_walk_length {H : Hypergraph V} {u v : V} (w : H.Walk u v) :
    H.edist u v ≤ (w.length : ℕ∞) := iInf_le (fun w : H.Walk u v ↦ (w.length : ℕ∞)) w

/-- `H.edist u v = ⊤` if and only if `u` and `v` are not mutually reachable in `H`. -/
theorem edist_eq_top_iff_not_vertReachable {H : Hypergraph V} {u v : V} :
    H.edist u v = ⊤ ↔ ¬ H.VertReachable u v := by
  rw [edist_def, iInf_eq_top, vertReachable_iff_exists_walk, not_nonempty_iff]
  exact ⟨fun h ↦ ⟨fun w ↦ ENat.natCast_ne_top w.length (h w)⟩, fun h w ↦ h.elim w⟩

/-- `H.edist u v ≠ ⊤` if and only if `u` and `v` are mutually reachable in `H`. -/
theorem edist_ne_top_iff_vertReachable {H : Hypergraph V} {u v : V} :
    H.edist u v ≠ ⊤ ↔ H.VertReachable u v := by
  rw [ne_eq, edist_eq_top_iff_not_vertReachable, not_not]

/-- On `V(H)`, `H.edist` coincides with the extended distance in `H.primalGraph.induce V(H)`. -/
theorem edist_eq_primalGraph_induce_edist {H : Hypergraph V} (u v : V(H)) :
    H.edist u v = (H.primalGraph.induce V(H)).edist u v :=
  le_antisymm
    (le_iInf fun p ↦ (H.edist_le_walk_length (Walk.ofPrimalWalk p)).trans_eq
      (congrArg Nat.cast (Walk.length_ofPrimalWalk p)))
    (le_iInf fun w ↦ (SimpleGraph.edist_le w.toPrimalInduceWalk).trans_eq
      (congrArg Nat.cast w.length_toPrimalInduceWalk))

@[simp] theorem edist_self_of_mem {H : Hypergraph V} {u : V} (hu : u ∈ V(H)) : H.edist u u = 0 :=
  le_antisymm (by simpa using H.edist_le_walk_length (Walk.nil hu)) (OrderBot.bot_le _)

@[simp, grind =] theorem edist_eq_zero_iff {H : Hypergraph V} {u v : V} :
    H.edist u v = 0 ↔ u = v ∧ u ∈ V(H) := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ h1 ▸ H.edist_self_of_mem h2⟩
  have hr : H.VertReachable u v := edist_ne_top_iff_vertReachable.mp (by simp [h])
  have hp := H.edist_eq_primalGraph_induce_edist ⟨u, hr.mem_left⟩ ⟨v, hr.mem_right⟩
  rw [h] at hp
  exact ⟨congrArg Subtype.val (SimpleGraph.edist_eq_zero_iff.mp hp.symm), hr.mem_left⟩

/-- Extended distance in `H` is symmetric. -/
theorem edist_comm (H : Hypergraph V) (u v : V) : H.edist u v = H.edist v u :=
  have hle : ∀ a b : V, H.edist a b ≤ H.edist b a := fun _ _ ↦
    le_iInf fun w ↦ (H.edist_le_walk_length w.reverse).trans_eq (congrArg Nat.cast w.length_reverse)
  le_antisymm (hle u v) (hle v u)

/-- Extended distance in `H` satisfies the triangle inequality. -/
theorem edist_triangle (H : Hypergraph V) (u v w : V) :
    H.edist u w ≤ H.edist u v + H.edist v w := by
  by_cases huv : H.VertReachable u v
  · by_cases hvw : H.VertReachable v w
    · rw [H.edist_eq_primalGraph_induce_edist ⟨u, huv.mem_left⟩ ⟨w, hvw.mem_right⟩,
        H.edist_eq_primalGraph_induce_edist ⟨u, huv.mem_left⟩ ⟨v, huv.mem_right⟩,
        H.edist_eq_primalGraph_induce_edist ⟨v, huv.mem_right⟩ ⟨w, hvw.mem_right⟩]
      exact SimpleGraph.edist_triangle
    · rw [edist_eq_top_iff_not_vertReachable.mpr hvw, add_top]; exact le_top
  · rw [edist_eq_top_iff_not_vertReachable.mpr huv, top_add]; exact le_top

@[simp, grind =] theorem edist_eq_one_iff {H : Hypergraph V} {u v : V} :
    H.edist u v = 1 ↔ u ≠ v ∧ H.Adj u v := by
  refine ⟨fun h ↦ ?_, fun ⟨hne, _, e, he, hu, hv⟩ ↦ ?_⟩
  · have hr : H.VertReachable u v := edist_ne_top_iff_vertReachable.mp (by simp [h])
    have hp := H.edist_eq_primalGraph_induce_edist ⟨u, hr.mem_left⟩ ⟨v, hr.mem_right⟩
    exact primalGraph_adj.mp
      (SimpleGraph.induce_adj.mp (SimpleGraph.edist_eq_one_iff_adj.mp (h ▸ hp).symm))
  · rw [H.edist_eq_primalGraph_induce_edist ⟨u, H.mem_vertexSet_of_mem_edgeSet he hu⟩
        ⟨v, H.mem_vertexSet_of_mem_edgeSet he hv⟩, SimpleGraph.edist_eq_one_iff_adj]
    exact SimpleGraph.induce_adj.mpr (primalGraph_adj.mpr ⟨hne, hne, e, he, hu, hv⟩)

/-- Moving along an adjacent pair increases extended distance by at most `1`. -/
theorem edist_le_add_one_of_adj {H : Hypergraph V} {u v w : V} (hadj : H.Adj v w) :
    H.edist u w ≤ H.edist u v + 1 := by
  by_cases hvw : v = w
  · subst hvw; exact le_self_add
  · exact (H.edist_triangle u v w).trans_eq (by rw [edist_eq_one_iff.mpr ⟨hvw, hadj⟩])

/-- Superhypergraphs have smaller or equal extended distances than their subhypergraphs. -/
theorem edist_le_of_isSubhypergraph {H' H : Hypergraph V} (hsub : H'.IsSubhypergraph H)
    (u v : V) : H.edist u v ≤ H'.edist u v :=
  le_iInf fun w ↦ (H.edist_le_walk_length (w.ofSubhypergraph hsub)).trans_eq
    (congrArg Nat.cast (w.length_ofSubhypergraph hsub))

private theorem iso_edist_le {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H) (u v : V(G)) :
    H.edist (φ.toEquiv u) (φ.toEquiv v) ≤ G.edist u v :=
  le_iInf fun w ↦ (H.edist_le_walk_length (φ.walkMap w)).trans_eq
    (congrArg Nat.cast (φ.length_walkMap w))

@[simp] theorem Iso.edist_eq {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H) (u v : V(G)) :
    H.edist (φ.toEquiv u) (φ.toEquiv v) = G.edist u v :=
  le_antisymm (iso_edist_le φ u v) (by simpa using iso_edist_le φ.symm (φ.toEquiv u) (φ.toEquiv v))

/-- Whenever `u` and `v` are reachable in `H`, `H.edist u v = (H.dist u v : ℕ∞)`. -/
theorem edist_eq_coe_dist {H : Hypergraph V} {u v : V} (hr : H.VertReachable u v) :
    H.edist u v = (H.dist u v : ℕ∞) := by
  rw [dist_def, ENat.natCast_toNat (edist_ne_top_iff_vertReachable.mpr hr)]

/-- In a connected hypergraph, `H.edist u v = (H.dist u v : ℕ∞)` for all `u, v ∈ V(H)`. -/
theorem IsConnected.edist_eq_coe_dist {H : Hypergraph V} (hc : H.IsConnected)
    {u v : V} (hu : u ∈ V(H)) (hv : v ∈ V(H)) : H.edist u v = (H.dist u v : ℕ∞) :=
  H.edist_eq_coe_dist (hc.2 hu hv)

/-- Mutually reachable vertices `u, v` are joined by a Berge walk of length `H.dist u v`. -/
theorem exists_walk_length_eq_dist {H : Hypergraph V} {u v : V} (hr : H.VertReachable u v) :
    ∃ w : H.Walk u v, w.length = H.dist u v := by
  obtain ⟨p, hp_len⟩ := (primalGraph_induce_reachable_iff (u := ⟨u, hr.mem_left⟩)
    (v := ⟨v, hr.mem_right⟩)).mpr hr |>.exists_walk_length_eq_edist
  refine ⟨Walk.ofPrimalWalk p, Nat.cast_injective (R := ℕ∞) ?_⟩
  rw [Walk.length_ofPrimalWalk, hp_len,
    ← H.edist_eq_primalGraph_induce_edist ⟨u, hr.mem_left⟩ ⟨v, hr.mem_right⟩,
    H.edist_eq_coe_dist hr]

/-- Mutually reachable vertices `u, v` are joined by a Berge path of length `H.dist u v`. -/
theorem exists_isPath_length_eq_dist {H : Hypergraph V} {u v : V} (hr : H.VertReachable u v) :
    ∃ p : H.Walk u v, p.IsPath ∧ p.length = H.dist u v := by
  obtain ⟨w, hw⟩ := H.exists_walk_length_eq_dist hr
  obtain ⟨p, hp, hlen, -, -⟩ := w.exists_isPath_le
  exact ⟨p, hp, le_antisymm (hlen.trans_eq hw)
    (Nat.cast_le.mp ((H.edist_eq_coe_dist hr).symm ▸ H.edist_le_walk_length p))⟩

/-- In a connected hypergraph, any `u, v ∈ V(H)` are joined by a shortest Berge path. -/
theorem IsConnected.exists_isPath_length_eq_dist {H : Hypergraph V} (hc : H.IsConnected)
    {u v : V} (hu : u ∈ V(H)) (hv : v ∈ V(H)) :
    ∃ p : H.Walk u v, p.IsPath ∧ p.length = H.dist u v :=
  H.exists_isPath_length_eq_dist (hc.2 hu hv)

@[simp, grind =] theorem dist_self (H : Hypergraph V) (u : V) : H.dist u u = 0 := by
  by_cases hu : u ∈ V(H)
  · simp [dist_def, hu]
  · rw [dist_def, edist_eq_top_iff_not_vertReachable.mpr (by simpa using hu)]; rfl

/-- Natural distance in `H` is symmetric. -/
theorem dist_comm (H : Hypergraph V) (u v : V) : H.dist u v = H.dist v u := by
  rw [dist_def, dist_def, H.edist_comm]

/-- If `u` and `v` are not mutually reachable in `H`, then `H.dist u v = 0`. -/
theorem dist_eq_zero_of_not_vertReachable {H : Hypergraph V} {u v : V}
    (h : ¬ H.VertReachable u v) : H.dist u v = 0 := by
  rw [dist_def, edist_eq_top_iff_not_vertReachable.mpr h]; rfl

/-- For mutually reachable vertices `u` and `v`, `H.dist u v = 0` iff `u = v`. -/
theorem dist_eq_zero_iff_of_vertReachable {H : Hypergraph V} {u v : V}
    (hr : H.VertReachable u v) : H.dist u v = 0 ↔ u = v :=
  ⟨fun h ↦ (edist_eq_zero_iff.mp (by rw [H.edist_eq_coe_dist hr, h, Nat.cast_zero])).1,
    fun h ↦ h ▸ H.dist_self u⟩

/-- In a connected hypergraph, `H.dist u v = 0` iff `u = v` for `u, v ∈ V(H)`. -/
theorem IsConnected.dist_eq_zero_iff {H : Hypergraph V} (hc : H.IsConnected)
    {u v : V} (hu : u ∈ V(H)) (hv : v ∈ V(H)) : H.dist u v = 0 ↔ u = v :=
  H.dist_eq_zero_iff_of_vertReachable (hc.2 hu hv)

@[simp, grind =] theorem dist_eq_one_iff {H : Hypergraph V} {u v : V} :
    H.dist u v = 1 ↔ u ≠ v ∧ H.Adj u v := by
  rw [dist_def, ENat.toNat_eq_iff (by decide), Nat.cast_one, edist_eq_one_iff]

/-- Natural distance `H.dist u v` is at most the length of any Berge walk `w : H.Walk u v`. -/
theorem dist_le_walk_length {H : Hypergraph V} {u v : V} (w : H.Walk u v) :
    H.dist u v ≤ w.length :=
  Nat.cast_le.mp ((H.edist_eq_coe_dist w.vertReachable).symm ▸ H.edist_le_walk_length w)

/-- Triangle inequality for `H.dist` when `u` is reachable from `v` and `v` from `w`. -/
theorem dist_triangle_of_vertReachable {H : Hypergraph V} {u v w : V}
    (huv : H.VertReachable u v) (hvw : H.VertReachable v w) :
    H.dist u w ≤ H.dist u v + H.dist v w := Nat.cast_le (α := ℕ∞) |>.mp <| by
  rw [Nat.cast_add, ← H.edist_eq_coe_dist (huv.trans hvw),
    ← H.edist_eq_coe_dist huv, ← H.edist_eq_coe_dist hvw]
  exact H.edist_triangle u v w

/-- Triangle inequality for `H.dist` in a connected hypergraph. -/
theorem IsConnected.dist_triangle {H : Hypergraph V} (hc : H.IsConnected)
    {u v w : V} (hu : u ∈ V(H)) (hv : v ∈ V(H)) (hw : w ∈ V(H)) :
    H.dist u w ≤ H.dist u v + H.dist v w :=
  H.dist_triangle_of_vertReachable (hc.2 hu hv) (hc.2 hv hw)

/-- Moving along an adjacent pair increases natural distance by at most `1` under reachability. -/
theorem dist_le_add_one_of_adj {H : Hypergraph V} {u v w : V}
    (huv : H.VertReachable u v) (hadj : H.Adj v w) :
    H.dist u w ≤ H.dist u v + 1 := Nat.cast_le (α := ℕ∞) |>.mp <| by
  rw [Nat.cast_add, Nat.cast_one,
    ← H.edist_eq_coe_dist (huv.trans (VertReachable.of_adj hadj)), ← H.edist_eq_coe_dist huv]
  exact H.edist_le_add_one_of_adj hadj

/-- Under reachability in a subhypergraph `H'`, natural distance in `H` is at most that in `H'`. -/
theorem dist_le_of_isSubhypergraph {H' H : Hypergraph V} (hsub : H'.IsSubhypergraph H)
    {u v : V} (hr : H'.VertReachable u v) :
    H.dist u v ≤ H'.dist u v := Nat.cast_le (α := ℕ∞) |>.mp <| by
  rw [← H.edist_eq_coe_dist (hr.of_isSubhypergraph hsub), ← H'.edist_eq_coe_dist hr]
  exact edist_le_of_isSubhypergraph hsub u v

@[simp] theorem Iso.dist_eq {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H) (u v : V(G)) :
    H.dist (φ.toEquiv u) (φ.toEquiv v) = G.dist u v := by rw [dist_def, dist_def, φ.edist_eq]

end Distance

section IsometricAndConvex

variable {U V W : Type*}

/-- `H'` is an *isometric subhypergraph* of `H` if `H'.IsSubhypergraph H` and extended distances
between all pairs of vertices in `V(H')` agree in `H'` and `H`. -/
def IsIsometricSubhypergraph (H' H : Hypergraph V) : Prop :=
  H'.IsSubhypergraph H ∧ ∀ u ∈ V(H'), ∀ v ∈ V(H'), H'.edist u v = H.edist u v

/-- Definitional unfolding of `Hypergraph.IsIsometricSubhypergraph`. -/
lemma isIsometricSubhypergraph_def (H' H : Hypergraph V) :
    H'.IsIsometricSubhypergraph H ↔
      H'.IsSubhypergraph H ∧ ∀ u ∈ V(H'), ∀ v ∈ V(H'), H'.edist u v = H.edist u v := Iff.rfl

/-- Every hypergraph is an isometric subhypergraph of itself. -/
theorem IsIsometricSubhypergraph.refl (H : Hypergraph V) : H.IsIsometricSubhypergraph H :=
  ⟨IsSubhypergraph.refl H, fun _ _ _ _ ↦ rfl⟩

/-- The isometric subhypergraph relation is transitive. -/
theorem IsIsometricSubhypergraph.trans {H₁ H₂ H₃ : Hypergraph V}
    (h₁₂ : H₁.IsIsometricSubhypergraph H₂) (h₂₃ : H₂.IsIsometricSubhypergraph H₃) :
    H₁.IsIsometricSubhypergraph H₃ :=
  ⟨h₁₂.1.trans h₂₃.1,
    fun u hu v hv ↦ (h₁₂.2 u hu v hv).trans (h₂₃.2 u (h₁₂.1.1 hu) v (h₁₂.1.1 hv))⟩

/-- Natural distances agree on `V(H')` for an isometric subhypergraph `H'` of `H`. -/
theorem IsIsometricSubhypergraph.dist_eq {H' H : Hypergraph V}
    (hiso : H'.IsIsometricSubhypergraph H) {u v : V} (hu : u ∈ V(H')) (hv : v ∈ V(H')) :
    H'.dist u v = H.dist u v := by rw [dist_def, dist_def, hiso.2 u hu v hv]

/-- A nonempty isometric subhypergraph of a connected hypergraph is connected. -/
theorem IsIsometricSubhypergraph.isConnected_of_isConnected {H' H : Hypergraph V}
    (hiso : H'.IsIsometricSubhypergraph H) (hne : V(H').Nonempty) (hc : H.IsConnected) :
    H'.IsConnected := ⟨hne, fun u hu v hv ↦ by
  rw [← edist_ne_top_iff_vertReachable, hiso.2 u hu v hv, edist_ne_top_iff_vertReachable]
  exact hc.2 (hiso.1.1 hu) (hiso.1.1 hv)⟩

/-- For a connected subhypergraph `H'` of `H`, being an isometric subhypergraph is equivalent to
preserving natural distances `dist` on `V(H')`. -/
theorem isIsometricSubhypergraph_iff_dist {H' H : Hypergraph V} (hc : H'.IsConnected) :
    H'.IsIsometricSubhypergraph H ↔
      H'.IsSubhypergraph H ∧ ∀ u ∈ V(H'), ∀ v ∈ V(H'), H'.dist u v = H.dist u v :=
  ⟨fun h ↦ ⟨h.1, fun _ hu _ hv ↦ h.dist_eq hu hv⟩, fun ⟨hsub, hdist⟩ ↦ ⟨hsub, fun u hu v hv ↦ by
    have hr' := hc.2 hu hv
    rw [H'.edist_eq_coe_dist hr', H.edist_eq_coe_dist (hr'.of_isSubhypergraph hsub),
      hdist u hu v hv]⟩⟩

/-- `G` *isometrically embeds* into `H` if `G` is isomorphic to an isometric subhypergraph of
`H`. -/
def IsIsometricEmb (G : Hypergraph V) (H : Hypergraph W) : Prop :=
  ∃ H' : Hypergraph W, H'.IsIsometricSubhypergraph H ∧ Nonempty (G.Iso H')

/-- Definitional unfolding of `Hypergraph.IsIsometricEmb`. -/
lemma isIsometricEmb_def (G : Hypergraph V) (H : Hypergraph W) :
    G.IsIsometricEmb H ↔
      ∃ H' : Hypergraph W, H'.IsIsometricSubhypergraph H ∧ Nonempty (G.Iso H') := Iff.rfl

/-- Every hypergraph isomorphism witnesses an isometric embedding. -/
theorem Iso.isIsometricEmb {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H) :
    G.IsIsometricEmb H := ⟨H, IsIsometricSubhypergraph.refl H, ⟨φ⟩⟩

/-- Every isometric subhypergraph isometrically embeds into the ambient hypergraph. -/
theorem IsIsometricSubhypergraph.isIsometricEmb {H' H : Hypergraph V}
    (hiso : H'.IsIsometricSubhypergraph H) : H'.IsIsometricEmb H := ⟨H', hiso, ⟨Iso.refl H'⟩⟩

private def isoImageSubhypergraph {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H)
    (G₀ : Hypergraph V) : Hypergraph W where
  vertexSet := φ.mapSet V(G₀)
  edgeSet := φ.mapSet '' E(G₀)
  subset_vertexSet_of_mem_edgeSet' := fun _ ⟨_, he, heq⟩ _ hw ↦ by
    subst heq; obtain ⟨hwH, hm⟩ := φ.mem_mapSet_iff.mp hw
    exact φ.mem_mapSet_iff.mpr ⟨hwH, G₀.mem_vertexSet_of_mem_edgeSet he hm⟩

private def isoImageSubhypergraphIso {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H)
    (G₀ : Hypergraph V) (hsub : G₀.IsSubhypergraph G) : G₀.Iso (isoImageSubhypergraph φ G₀) :=
  Iso.ofBijectiveEdges
    { toFun := fun x ↦ ⟨φ.toEquiv ⟨x.val, hsub.1 x.property⟩, φ.apply_mem_mapSet_iff.mpr x.property⟩
      invFun := fun y ↦ ⟨φ.toEquiv.symm ⟨y.val, φ.mapSet_subset_vertexSet _ y.property⟩,
        (φ.mem_mapSet_iff.mp y.property).2⟩
      left_inv := fun _ ↦ by ext; simp
      right_inv := fun _ ↦ by ext; simp }
    (fun e he ↦ ⟨e, he, by
      ext w; simp only [Hypergraph.mapSet_def, Set.mem_image, Set.mem_preimage, Iso.mem_mapSet_iff]
      exact ⟨fun ⟨hwH, hwe⟩ ↦ have hv0 := G₀.mem_vertexSet_of_mem_edgeSet he hwe
          ⟨⟨w, φ.mem_mapSet_iff.mpr ⟨hwH, hv0⟩⟩,
            ⟨⟨φ.toEquiv.symm ⟨w, hwH⟩, hv0⟩, hwe, by ext; simp⟩, rfl⟩,
        fun ⟨_, ⟨x, hxe, h1⟩, h2⟩ ↦ h2 ▸ h1 ▸
          ⟨(φ.toEquiv ⟨x.val, hsub.1 x.property⟩).property, by simpa using hxe⟩⟩⟩)
    (fun _ ⟨e, he, heq⟩ ↦ by
      subst heq; convert he using 1; ext v
      simp only [Hypergraph.mapSet_def, Equiv.coe_fn_symm_mk, Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨_, ⟨_, hye, h1⟩, h2⟩ ↦ h2 ▸ h1 ▸ (φ.mem_mapSet_iff.mp hye).2,
        fun hve ↦ have hv0 := G₀.mem_vertexSet_of_mem_edgeSet he hve
          ⟨⟨v, hv0⟩, ⟨⟨φ.toEquiv ⟨v, hsub.1 hv0⟩, φ.apply_mem_mapSet_iff.mpr hv0⟩,
            φ.apply_mem_mapSet_iff.mpr hve, by ext; simp⟩, rfl⟩⟩)

/-- Isometric embeddability is transitive. -/
theorem IsIsometricEmb.trans {F : Hypergraph U} {G : Hypergraph V} {H : Hypergraph W}
    (hFG : F.IsIsometricEmb G) (hGH : G.IsIsometricEmb H) : F.IsIsometricEmb H := by
  obtain ⟨G', hG'iso, ⟨φ⟩⟩ := hFG; obtain ⟨H', hH'iso, ⟨ψ⟩⟩ := hGH
  let H₀ := isoImageSubhypergraph ψ G'
  let θ : G'.Iso H₀ := isoImageSubhypergraphIso ψ G' hG'iso.1
  have hH₀sub : H₀.IsSubhypergraph H' := ⟨ψ.mapSet_subset_vertexSet V(G'),
    fun _ ⟨e, he, heq⟩ ↦ heq ▸ ψ.mapSet_mem_edgeSet (hG'iso.1.2 he)⟩
  refine ⟨H₀, IsIsometricSubhypergraph.trans ⟨hH₀sub, fun x hx y hy ↦ ?_⟩ hH'iso, ⟨φ.trans θ⟩⟩
  let x' : V(G') := θ.toEquiv.symm ⟨x, hx⟩; let y' : V(G') := θ.toEquiv.symm ⟨y, hy⟩
  have hx_eq : (θ.toEquiv x' : W) = x := by simp [x']
  have hy_eq : (θ.toEquiv y' : W) = y := by simp [y']
  have hψx : (ψ.toEquiv ⟨x'.val, hG'iso.1.1 x'.property⟩ : W) = x := hx_eq
  have hψy : (ψ.toEquiv ⟨y'.val, hG'iso.1.1 y'.property⟩ : W) = y := hy_eq
  rw [← hx_eq, ← hy_eq, θ.edist_eq, hG'iso.2 x'.val x'.property y'.val y'.property,
    ← ψ.edist_eq ⟨x'.val, hG'iso.1.1 x'.property⟩ ⟨y'.val, hG'iso.1.1 y'.property⟩, hψx, hψy,
        hx_eq, hy_eq]

/-- A subset `X ⊆ V(H)` is *metrically convex* in `H` if every `z ∈ V(H)` lying on a shortest walk
between mutually reachable vertices `u, v ∈ X` belongs to `X`. -/
def IsConvexSet (H : Hypergraph V) (X : Set V) : Prop :=
  X ⊆ V(H) ∧ ∀ u ∈ X, ∀ v ∈ X, H.VertReachable u v →
    ∀ z ∈ V(H), H.edist u z + H.edist z v = H.edist u v → z ∈ X

/-- Definitional unfolding of `Hypergraph.IsConvexSet`. -/
lemma isConvexSet_def (H : Hypergraph V) (X : Set V) :
    H.IsConvexSet X ↔ X ⊆ V(H) ∧ ∀ u ∈ X, ∀ v ∈ X, H.VertReachable u v →
      ∀ z ∈ V(H), H.edist u z + H.edist z v = H.edist u v → z ∈ X := Iff.rfl

@[simp] theorem isConvexSet_empty (H : Hypergraph V) : H.IsConvexSet ∅ :=
  ⟨Set.empty_subset _, fun _ hu ↦ hu.elim⟩

@[simp] theorem isConvexSet_vertexSet (H : Hypergraph V) : H.IsConvexSet V(H) :=
  ⟨Set.Subset.rfl, fun _ _ _ _ _ _ hz _ ↦ hz⟩

/-- Every singleton `{u}` with `u ∈ V(H)` is metrically convex in `H`. -/
theorem isConvexSet_singleton {H : Hypergraph V} {u : V} (hu : u ∈ V(H)) : H.IsConvexSet {u} := by
  refine ⟨Set.singleton_subset_iff.mpr hu, ?_⟩
  rintro x rfl y rfl _ z _ hsum; rw [H.edist_self_of_mem hu, add_eq_zero] at hsum
  exact (edist_eq_zero_iff.mp hsum.1).1.symm

/-- The intersection of two metrically convex sets is metrically convex. -/
theorem IsConvexSet.inter {H : Hypergraph V} {X Y : Set V}
    (hX : H.IsConvexSet X) (hY : H.IsConvexSet Y) : H.IsConvexSet (X ∩ Y) :=
  ⟨Set.inter_subset_left.trans hX.1, fun u hu v hv hr z hz hsum ↦
    ⟨hX.2 u hu.1 v hv.1 hr z hz hsum, hY.2 u hu.2 v hv.2 hr z hz hsum⟩⟩

/-- Any nonempty intersection of metrically convex sets is metrically convex. -/
theorem IsConvexSet.iInter {ι : Sort*} [Nonempty ι] {H : Hypergraph V} {X : ι → Set V}
    (hX : ∀ i, H.IsConvexSet (X i)) : H.IsConvexSet (⋂ i, X i) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨(Set.iInter_subset X i₀).trans (hX i₀).1, fun u hu v hv hr z hz hsum ↦ ?_⟩
  rw [Set.mem_iInter] at hu hv ⊢; exact fun i ↦ (hX i).2 u (hu i) v (hv i) hr z hz hsum

/-- In a connected hypergraph, metric convexity of `X ⊆ V(H)` is characterized by the `ℕ`-valued
geodesic condition `H.dist u z + H.dist z v = H.dist u v`. -/
theorem IsConnected.isConvexSet_iff_dist {H : Hypergraph V} (hc : H.IsConnected) {X : Set V} :
    H.IsConvexSet X ↔
      X ⊆ V(H) ∧ ∀ u ∈ X, ∀ v ∈ X, ∀ z ∈ V(H), H.dist u z + H.dist z v = H.dist u v → z ∈ X := by
  refine ⟨fun h ↦ ⟨h.1, fun u hu v hv z hz hsum ↦ h.2 u hu v hv (hc.2 (h.1 hu) (h.1 hv)) z hz ?_⟩,
    fun ⟨hXV, hconv⟩ ↦ ⟨hXV, fun u hu v hv _ z hz hsum ↦ hconv u hu v hv z hz ?_⟩⟩
  · rw [hc.edist_eq_coe_dist (h.1 hu) hz, hc.edist_eq_coe_dist hz (h.1 hv),
      hc.edist_eq_coe_dist (h.1 hu) (h.1 hv), ← Nat.cast_add, hsum]
  · rw [hc.edist_eq_coe_dist (hXV hu) hz, hc.edist_eq_coe_dist hz (hXV hv),
      hc.edist_eq_coe_dist (hXV hu) (hXV hv), ← Nat.cast_add] at hsum
    exact Nat.cast_injective hsum

private lemma split_walk_at_vertices {H : Hypergraph V} :
    ∀ {u v : V} (w : H.Walk u v) {x : V}, x ∈ w.vertices →
      ∃ (p : H.Walk u x) (q : H.Walk x v), p.length + q.length = w.length
  | _, _, .nil hu, x, hx => by
    simp only [Walk.vertices_nil, List.mem_singleton] at hx; subst hx; exact ⟨.nil hu, .nil hu, rfl⟩
  | _, _, .cons e he hu hv huv r, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨.nil (H.mem_vertexSet_of_mem_edgeSet he hu), .cons e he hu hv huv r, by simp⟩
    · obtain ⟨p, q, hlen⟩ := split_walk_at_vertices r hx
      exact ⟨.cons e he hu hv huv p, q, by simp; omega⟩

/-- Every vertex on a shortest Berge walk between two vertices of a metrically convex set `X`
belongs to `X`. -/
theorem IsConvexSet.mem_of_mem_vertices_shortest_walk {H : Hypergraph V} {X : Set V}
    (hX : H.IsConvexSet X) {u v : V} (hu : u ∈ X) (hv : v ∈ X) (w : H.Walk u v)
    (hmin : (w.length : ℕ∞) = H.edist u v) {x : V} (hx : x ∈ w.vertices) : x ∈ X := by
  obtain ⟨p, q, hlen⟩ := split_walk_at_vertices w hx
  have hle : H.edist u x + H.edist x v ≤ H.edist u v :=
    (add_le_add (H.edist_le_walk_length p) (H.edist_le_walk_length q)).trans_eq
      (by rw [← Nat.cast_add, hlen, hmin])
  exact hX.2 u hu v hv w.vertReachable x (w.mem_vertexSet_of_mem_vertices hx)
    (le_antisymm hle (H.edist_triangle u x v))

private lemma lift_walk_to_induce {H : Hypergraph V} {X : Set V}
    (hedge : ∀ e ∈ E(H), ∀ a ∈ e ∩ X, ∀ b ∈ e ∩ X, a ≠ b → e ⊆ X) :
    ∀ {u v : V} (w : H.Walk u v), (∀ x ∈ w.vertices, x ∈ X) →
      ∃ w' : (H.induce X).Walk u v, w'.length = w.length
  | u, _, .nil hu, hsupp => ⟨.nil ⟨hu, hsupp u (by simp)⟩, rfl⟩
  | u, _, .cons e he hu hv huv p, hsupp => by
    have heX := hedge e he u ⟨hu, hsupp u (by simp)⟩ _
      ⟨hv, hsupp _ (List.mem_cons_of_mem _ p.start_mem_vertices)⟩ huv
    obtain ⟨p', hp'⟩ := lift_walk_to_induce hedge p (fun x hx ↦ hsupp x (List.mem_cons_of_mem _ hx))
    exact ⟨.cons e ⟨he, heX⟩ hu hv huv p', congrArg (· + 1) hp'⟩

/-- If `X` is metrically convex in `H` and every hyperedge meeting `X` in at least two distinct
vertices is contained in `X`, then `H.induce X` is an isometric subhypergraph of `H`. -/
theorem IsConvexSet.isIsometricSubhypergraph_induce {H : Hypergraph V} {X : Set V}
    (hX : H.IsConvexSet X)
    (hedge : ∀ e ∈ E(H), ∀ u ∈ e ∩ X, ∀ v ∈ e ∩ X, u ≠ v → e ⊆ X) :
    (H.induce X).IsIsometricSubhypergraph H := by
  refine ⟨H.isSubhypergraph_induce X, fun u hu v hv ↦ le_antisymm ?_
    (edist_le_of_isSubhypergraph (H.isSubhypergraph_induce X) u v)⟩
  by_cases hr : H.VertReachable u v
  · obtain ⟨w, hw⟩ := H.exists_walk_length_eq_dist hr
    have hmin : (w.length : ℕ∞) = H.edist u v := by rw [hw, ← H.edist_eq_coe_dist hr]
    obtain ⟨w', hw'⟩ := lift_walk_to_induce hedge w
      (fun x hx ↦ hX.mem_of_mem_vertices_shortest_walk hu.2 hv.2 w hmin hx)
    exact ((H.induce X).edist_le_walk_length w').trans_eq (by rw [hw', hmin])
  · rw [edist_eq_top_iff_not_vertReachable.mpr hr]; exact le_top

end IsometricAndConvex

section Witnesses

private def pathFin3 : Hypergraph (Fin 3) where
  vertexSet := Set.univ
  edgeSet := {{0, 1}, {1, 2}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

private lemma pathFin3_edist_0_1 : pathFin3.edist 0 1 = 1 :=
  edist_eq_one_iff.mpr ⟨by decide, by decide, {0, 1}, Or.inl rfl, by simp, by simp⟩

private lemma pathFin3_edist_1_2 : pathFin3.edist 1 2 = 1 :=
  edist_eq_one_iff.mpr ⟨by decide, by decide, {1, 2}, Or.inr rfl, by simp, by simp⟩

private lemma pathFin3_edist_0_2 : pathFin3.edist 0 2 = 2 := by
  refine le_antisymm ((pathFin3.edist_triangle 0 1 2).trans_eq
    (by rw [pathFin3_edist_0_1, pathFin3_edist_1_2]; rfl)) ?_
  by_contra hlt; push Not at hlt
  have hr := edist_ne_top_iff_vertReachable.mp (ne_top_of_lt hlt)
  rw [pathFin3.edist_eq_coe_dist hr] at hlt
  have hlt' : pathFin3.dist 0 2 < 2 := by exact_mod_cast hlt
  have h0 : pathFin3.dist 0 2 ≠ 0 :=
    (pathFin3.dist_eq_zero_iff_of_vertReachable hr).not.mpr (by decide)
  have h1 : pathFin3.dist 0 2 ≠ 1 := dist_eq_one_iff.not.mpr fun ⟨_, _, e, he, h0', h2'⟩ ↦ by
    rcases he with rfl | rfl <;> simp at h0' h2'
  omega

private lemma pathFin3_isConnected : pathFin3.IsConnected := ⟨⟨0, Set.mem_univ 0⟩, fun u _ v _ ↦ by
  have h01 : pathFin3.VertReachable 0 1 :=
    VertReachable.of_mem_edgeSet (H := pathFin3) (Or.inl rfl) (by simp) (by simp)
  have h12 : pathFin3.VertReachable 1 2 :=
    VertReachable.of_mem_edgeSet (H := pathFin3) (Or.inr rfl) (by simp) (by simp)
  have h1x : ∀ x : Fin 3, pathFin3.VertReachable 1 x := fun x ↦ by
    fin_cases x; exacts [h01.symm, VertReachable.refl (Set.mem_univ 1), h12]
  exact (h1x u).symm.trans (h1x v)⟩

/-- `[Nontrivial]` positive and negative witnesses on `Fin 3` for
`Hypergraph.IsIsometricSubhypergraph`: in `{{0, 1}, {1, 2}}`, the induced subhypergraph on
`{0, 1}` is isometric, whereas deleting `{1, 2}` yields a non-isometric subhypergraph. -/
theorem exists_isIsometricSubhypergraph_and_not :
    ∃ (H H₁ H₂ : Hypergraph (Fin 3)),
      H.IsConnected ∧ H₁.IsIsometricSubhypergraph H ∧
      H₂.IsSubhypergraph H ∧ ¬ H₂.IsIsometricSubhypergraph H := by
  let H₁ := pathFin3.induce ({0, 1} : Set (Fin 3))
  let H₂ := pathFin3.deleteEdge ({1, 2} : Set (Fin 3))
  refine ⟨pathFin3, H₁, H₂, pathFin3_isConnected, ?_, pathFin3.isSubhypergraph_deleteEdge _, ?_⟩
  · refine ⟨pathFin3.isSubhypergraph_induce _, fun u hu v hv ↦ ?_⟩
    have h01 : H₁.edist 0 1 = 1 := edist_eq_one_iff.mpr
      ⟨by decide, by decide, {0, 1}, ⟨Or.inl rfl, Set.Subset.rfl⟩, by simp, by simp⟩
    rcases hu.2 with rfl | rfl <;> rcases hv.2 with rfl | rfl
    · rw [H₁.edist_self_of_mem hu, pathFin3.edist_self_of_mem (Set.mem_univ _)]
    · rw [h01, pathFin3_edist_0_1]
    · rw [H₁.edist_comm, pathFin3.edist_comm, h01, pathFin3_edist_0_1]
    · rw [H₁.edist_self_of_mem hu, pathFin3.edist_self_of_mem (Set.mem_univ _)]
  · intro hiso
    have h12 := hiso.2 1 (Set.mem_univ 1) 2 (Set.mem_univ 2); rw [pathFin3_edist_1_2] at h12
    have hnot : ¬ H₂.VertReachable 1 2 := fun ⟨_, _, hrel⟩ ↦ by
      have hmem : ∀ {x y : Fin 3}, Relation.ReflTransGen H₂.Adj x y →
          x ∈ ({0, 1} : Set (Fin 3)) → y ∈ ({0, 1} : Set (Fin 3)) := fun hr hx ↦ by
        induction hr with
        | refl => exact hx
        | tail _ hadj _ =>
          obtain ⟨-, _, ⟨he | he, hne⟩, -, hy⟩ := hadj; exacts [he ▸ hy, (hne he).elim]
      exact absurd (hmem hrel (by simp)) (by simp)
    rw [edist_eq_top_iff_not_vertReachable.mpr hnot] at h12; exact absurd h12 (by decide)

/-- `[Nontrivial]` positive and negative witnesses on `Fin 3` for `Hypergraph.IsConvexSet`:
in `{{0, 1}, {1, 2}}`, `{0, 1}` is metrically convex whereas `{0, 2}` is not. -/
theorem exists_isConvexSet_and_not :
    ∃ (H : Hypergraph (Fin 3)) (X Y : Set (Fin 3)),
      H.IsConnected ∧ H.IsConvexSet X ∧ Y ⊆ V(H) ∧ ¬ H.IsConvexSet Y := by
  refine ⟨pathFin3, {0, 1}, {0, 2}, pathFin3_isConnected, ?_, Set.subset_univ _, ?_⟩
  · refine ⟨Set.subset_univ _, fun u hu v hv _ z _ hsum ↦ ?_⟩
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · rw [pathFin3.edist_self_of_mem (Set.mem_univ 0), add_eq_zero] at hsum
      simp [(edist_eq_zero_iff.mp hsum.1).1.symm]
    · by_contra hz; have hz2 : z = 2 := by fin_cases z <;> simp_all
      subst hz2; rw [pathFin3_edist_0_1, pathFin3_edist_0_2, pathFin3.edist_comm 2 1,
        pathFin3_edist_1_2] at hsum; exact absurd hsum (by decide)
    · by_contra hz; have hz2 : z = 2 := by fin_cases z <;> simp_all
      subst hz2; rw [pathFin3.edist_comm 1 0, pathFin3_edist_0_1, pathFin3_edist_1_2,
        pathFin3.edist_comm 2 0, pathFin3_edist_0_2] at hsum; exact absurd hsum (by decide)
    · rw [pathFin3.edist_self_of_mem (Set.mem_univ 1), add_eq_zero] at hsum
      simp [(edist_eq_zero_iff.mp hsum.1).1.symm]
  · intro hconv
    have h1 : (1 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) :=
      hconv.2 0 (by simp) 2 (by simp) (pathFin3_isConnected.2 (Set.mem_univ 0) (Set.mem_univ 2))
        1 (Set.mem_univ 1) (by rw [pathFin3_edist_0_1, pathFin3_edist_1_2, pathFin3_edist_0_2]; rfl)
    simp at h1

end Witnesses

end Hypergraph
