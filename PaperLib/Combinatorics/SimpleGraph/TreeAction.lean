module

public import PaperLib.Combinatorics.SimpleGraph.SubtreeHull
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Tree Automorphisms, Partial Orientations, Fixed-Edge-Free and Coherent Subtrees

General graph-theoretic theory for automorphisms of trees, partial orientations and directed
walks in acyclic graphs, maximal fixed-edge-free components around a fixed vertex, coherent and
incoherent fixed-vertex decompositions relative to the canonical rootward orientation, and
non-nesting of finite-order permutations, with concrete `[Nontrivial]` witnesses on `pathGraph 3`,
`starGraph (0 : Fin 3)`, and `Equiv.Perm ℤ`.

## Main declarations

- **Tree automorphisms**: `IsTree.isTree_induce_of_mem_uniquePath`,
  `IsTree.fix_endpoints_of_fix_edge`, `IsTree.uniquePath_map_iso`,
  `IsTree.walk_fixed_of_endpoints_fixed`, `IsTree.fixedSet_connected`,
  `IsTree.isTree_induce_fixedSet`, `IsTree.unique_fixed_vertex_of_no_fixed_edge`
- **Partial orientations**: `IsPartialOrientation`, `Walk.IsDirected`,
  `IsAcyclic.isPath_of_isDirected`, `IsAcyclic.exists_sink_of_totalOrientation`,
  `IsTree.exists_sink_of_totalOrientation`, `IsPartialOrientation.mem_support_of_isDirected`,
  `IsPartialOrientation.not_exists_isDirected_walk_of_mem_of_notMem`
- **Fixed-edge-free & coherent subtrees**: `fixedEdgeFreeComponent`,
  `IsTree.mem_fixedEdgeFreeComponent_iff_uniquePath`, `IsTree.isTree_induce_fixedEdgeFreeComponent`,
  `image_fixedEdgeFreeComponent`, `IsTree.unique_fixed_in_fixedEdgeFreeComponent`,
  `IsTree.no_fixed_edge_in_fixedEdgeFreeComponent`, `IsTree.boundary_of_fixedEdgeFreeComponent`,
  `IsTree.subset_fixedEdgeFreeComponent_of_no_fixed_edge`, `rootDir`, `IsCoherentFixedVertex`,
  `IsIncoherentFixedVertex`, `IsTotallyCoherent`, `maximalCoherentSet`, `IsProperlyIncoherent`,
  `isTotallyCoherent_of_no_fixed_edge`, `IsTree.isTotallyCoherent_iff_maximalCoherentSet_eq_univ`,
  `image_maximalCoherentSet`, `Connected.maximalCoherentSet_eq_empty_of_not_isCoherent`,
  `isProperlyIncoherent_iff_of_maximalCoherentSet_eq_empty`,
  `IsTree.isTree_induce_maximalCoherentSet`, `IsTree.subset_maximalCoherentSet_of_isSubtree`,
  `IsTree.boundary_of_maximalCoherentSet`
- **Permutations & witnesses**: `Equiv.Perm.image_eq_of_image_subset_of_pow_eq_one`,
  `Equiv.Perm.not_image_ssubset_of_pow_eq_one`, `pathGraphThreeReflect`,
  `pathGraphThreeReflect_unique_fixed`, `starGraphThreeSwap`, `starGraphThreeSwap_unique_fixed`,
  `pathGraphThree_maximalCoherentSet_univ`, `pathGraphThree_properlyIncoherent_partial`,
  `starGraphThree_not_properlyIncoherent`, `perm_int_non_nesting_and_zero_sharpness`

## References

* Alessio Di Prisa, Jaewon Lee, Oğuz Şavk, *Every negative amphichiral knot is rationally
  slice*, arXiv:2509.21140 (2025) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Tree Automorphisms and Fixed Sets -/

section TreeAutomorphisms

variable {V : Type*} {G : SimpleGraph V}

/-- Any nonempty path-closed vertex subset `S` of a tree `G` induces a connected subtree. -/
theorem IsTree.isTree_induce_of_mem_uniquePath (hT : G.IsTree) {S : Set V} (hS : S.Nonempty)
    (hclosed : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ (hT.uniquePath u v).support, w ∈ S) :
    (G.induce S).IsTree := by
  refine ⟨?_, hT.isAcyclic.induce S⟩
  rw [connected_iff_exists_forall_reachable]
  obtain ⟨u₀, hu₀⟩ := hS
  exact ⟨⟨u₀, hu₀⟩, fun ⟨v, hv⟩ ↦ ⟨(hT.uniquePath u₀ v).induce S (hclosed u₀ hu₀ v hv)⟩⟩

/-- An automorphism of a tree fixing at least one vertex `v₀` cannot invert any edge. -/
theorem IsTree.fix_endpoints_of_fix_edge (hT : G.IsTree) {f : G ≃g G} {v₀ u v : V}
    (hv₀ : f v₀ = v₀) (huv : G.Adj u v)
    (hpres : (f u = u ∧ f v = v) ∨ (f u = v ∧ f v = u)) : f u = u ∧ f v = v := by
  rcases hpres with hfix | hswap
  · exact hfix
  · exfalso
    have hdist : G.dist v₀ u = G.dist v₀ v := by
      rw [dist_comm, ← f.dist_eq u v₀, hswap.1, hv₀, dist_comm]
    rcases (hT.adj_iff_isChild_or_isChild (o := v₀)).mp huv with h | h <;>
      have hlen := (hT.isChild_iff_adj_and_dist_eq.mp h).2 <;> omega

/-- Mapping the unique path between `u` and `v` in a tree `G` through `f` yields the unique path
between `f u` and `f v`. -/
theorem IsTree.uniquePath_map_iso (hT : G.IsTree) (f : G ≃g G) (u v : V) :
    (hT.uniquePath u v).map f.toHom = hT.uniquePath (f u) (f v) :=
  hT.uniquePath_eq_of_isPath ((hT.uniquePath_isPath u v).map f.injective)

/-- Every vertex and edge on the unique path between two `f`-fixed vertices of a tree is fixed
by `f`. -/
theorem IsTree.walk_fixed_of_endpoints_fixed (hT : G.IsTree) {f : G ≃g G} {u v : V}
    (hu : f u = u) (hv : f v = v) :
    (∀ x ∈ (hT.uniquePath u v).support, f x = x) ∧
      (∀ e ∈ (hT.uniquePath u v).edges, Sym2.map f e = e) := by
  have heq : ((hT.uniquePath u v).map f.toHom).copy hu hv = hT.uniquePath u v :=
    hT.uniquePath_eq_of_isPath (by simpa using (hT.uniquePath_isPath u v).map f.injective)
  have hvert : ∀ x ∈ (hT.uniquePath u v).support, f x = x := fun x hx ↦ by
    obtain ⟨i, hix, -⟩ := Walk.mem_support_iff_exists_getVert.mp hx
    rw [← hix]; simpa [Walk.getVert_copy, Walk.getVert_map] using congrArg (·.getVert i) heq
  refine ⟨hvert, fun e he ↦ ?_⟩
  induction e with | mk a b =>
  simp [hvert a (Walk.fst_mem_support_of_mem_edges _ he),
    hvert b (Walk.snd_mem_support_of_mem_edges _ he)]

/-- If `f` fixes at least one vertex of a tree `G`, `{v | f v = v}` induces a connected
subgraph. -/
theorem IsTree.fixedSet_connected (hT : G.IsTree) (f : G ≃g G) (hfix : ∃ v₀ : V, f v₀ = v₀) :
    (G.induce {v : V | f v = v}).Connected :=
  let ⟨v₀, hv₀⟩ := hfix
  (hT.isTree_induce_of_mem_uniquePath ⟨v₀, hv₀⟩ fun _ hu _ hv w hw ↦
    (hT.walk_fixed_of_endpoints_fixed hu hv).1 w hw).connected

/-- If `f` fixes at least one vertex of a tree `G`, `{v | f v = v}` induces a subtree. -/
theorem IsTree.isTree_induce_fixedSet (hT : G.IsTree) (f : G ≃g G) (hfix : ∃ v₀ : V, f v₀ = v₀) :
    (G.induce {v : V | f v = v}).IsTree :=
  ⟨hT.fixedSet_connected f hfix, hT.isAcyclic.induce _⟩

/-- If an automorphism `f` of a tree `G` fixes at least one vertex and fixes no edge, then `f` has
a unique fixed vertex. -/
theorem IsTree.unique_fixed_vertex_of_no_fixed_edge (hT : G.IsTree) (f : G ≃g G)
    (hfix : ∃ v₀ : V, f v₀ = v₀) (hno : ∀ u v : V, G.Adj u v → ¬ (f u = u ∧ f v = v)) :
    ∃! v : V, f v = v := by
  obtain ⟨v₀, hv₀⟩ := hfix
  refine ⟨v₀, hv₀, fun v hv ↦ by_contra fun hne ↦ ?_⟩
  let p := hT.uniquePath v₀ v
  exact hno v₀ p.snd (p.adj_snd (Walk.not_nil_of_ne (Ne.symm hne)))
    ⟨hv₀, (hT.walk_fixed_of_endpoints_fixed hv₀ hv).1 p.snd (p.getVert_mem_support 1)⟩

end TreeAutomorphisms

/-! ### 2. Partially Directed Trees and Downward-Consequence Acyclicity -/

section PartialOrientations

variable {V : Type*} {G : SimpleGraph V}

/-- A relation `dir : V → V → Prop` is a *partial orientation* of `G` if every directed pair
`dir u v` is an edge of `G` and `dir` is asymmetric (`dir u v → ¬ dir v u`). -/
def IsPartialOrientation (G : SimpleGraph V) (dir : V → V → Prop) : Prop :=
  (∀ u v : V, dir u v → G.Adj u v) ∧ ∀ u v : V, dir u v → ¬ dir v u

theorem isPartialOrientation_def (G : SimpleGraph V) (dir : V → V → Prop) :
    G.IsPartialOrientation dir ↔
      (∀ u v : V, dir u v → G.Adj u v) ∧ ∀ u v : V, dir u v → ¬ dir v u := Iff.rfl

/-- Every directed pair in a partial orientation is an edge of `G`. -/
theorem IsPartialOrientation.adj {dir : V → V → Prop} (h : G.IsPartialOrientation dir)
    {u v : V} (huv : dir u v) : G.Adj u v := h.1 u v huv

/-- A partial orientation has no oppositely directed edges. -/
theorem IsPartialOrientation.asymm {dir : V → V → Prop} (h : G.IsPartialOrientation dir)
    {u v : V} (huv : dir u v) : ¬ dir v u := h.2 u v huv

/-- Distinctness of endpoints of any directed edge in a partial orientation. -/
theorem IsPartialOrientation.ne {dir : V → V → Prop} (h : G.IsPartialOrientation dir)
    {u v : V} (huv : dir u v) : u ≠ v := (h.adj huv).ne

/-- Irreflexivity of a partial orientation. -/
theorem IsPartialOrientation.irrefl {dir : V → V → Prop} (h : G.IsPartialOrientation dir)
    (u : V) : ¬ dir u u := fun huu ↦ h.asymm huu huu

/-- A walk `p` in `G` is *directed* with respect to `dir` if each consecutive step satisfies
`dir`. -/
inductive Walk.IsDirected (dir : V → V → Prop) : ∀ {u v : V}, G.Walk u v → Prop
  | nil {u : V} : Walk.IsDirected dir (.nil (u := u))
  | cons {u v w : V} {hadj : G.Adj u v} {p : G.Walk v w} :
      dir u v → p.IsDirected dir → (Walk.cons hadj p).IsDirected dir

@[simp]
theorem Walk.isDirected_nil (dir : V → V → Prop) (u : V) :
    (.nil : G.Walk u u).IsDirected dir := Walk.IsDirected.nil

@[simp]
theorem Walk.isDirected_cons {dir : V → V → Prop} {u v w : V} {hadj : G.Adj u v}
    {p : G.Walk v w} :
    (Walk.cons hadj p).IsDirected dir ↔ dir u v ∧ p.IsDirected dir :=
  ⟨fun h ↦ by cases h with | cons h1 h2 => exact ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ .cons h1 h2⟩

@[simp]
theorem Walk.isDirected_append {dir : V → V → Prop} {u v w : V} {p : G.Walk u v}
    {q : G.Walk v w} :
    (p.append q).IsDirected dir ↔ p.IsDirected dir ∧ q.IsDirected dir := by
  induction p with
  | nil => simp
  | cons _ _ ih => simp [ih, and_assoc]

/-- Concatenating a directed walk with a directed step yields a directed walk. -/
theorem Walk.IsDirected.concat {dir : V → V → Prop} {u v w : V} {p : G.Walk u v}
    (hp : p.IsDirected dir) (hadj : G.Adj v w) (hvw : dir v w) :
    (p.concat hadj).IsDirected dir := by
  rw [Walk.concat_eq_append]
  exact Walk.isDirected_append.mpr ⟨hp, Walk.isDirected_cons.mpr ⟨hvw, Walk.isDirected_nil _ _⟩⟩

/-- Any prefix `takeUntil` of a directed walk is directed. -/
theorem Walk.IsDirected.takeUntil [DecidableEq V] {dir : V → V → Prop} {u v w : V} {p : G.Walk u v}
    (hp : p.IsDirected dir) (hw : w ∈ p.support) : (p.takeUntil w hw).IsDirected dir := by
  have happ : ((p.takeUntil w hw).append (p.dropUntil w hw)).IsDirected dir := by
    rwa [Walk.take_spec]
  exact (Walk.isDirected_append.mp happ).1

private lemma exists_closed_isDirected_of_not_isPath {dir : V → V → Prop} :
    ∀ {u v : V} (p : G.Walk u v), p.IsDirected dir → ¬ p.IsPath →
      ∃ (z : V) (c : G.Walk z z), ¬ c.Nil ∧ c.IsDirected dir ∧ c.length ≤ p.length := by
  classical
  intro u v p hpdir hpnot
  induction p with
  | nil => exact (hpnot Walk.IsPath.nil).elim
  | @cons a b c hadj q ih =>
    rw [Walk.isDirected_cons] at hpdir; rw [Walk.cons_isPath_iff] at hpnot
    by_cases hq : q.IsPath
    · have haq : a ∈ q.support := by_contra fun h ↦ hpnot ⟨hq, h⟩
      refine ⟨a, Walk.cons hadj (q.takeUntil a haq), by simp,
        Walk.isDirected_cons.mpr ⟨hpdir.1, hpdir.2.takeUntil haq⟩, ?_⟩
      simpa [Walk.length_cons] using Walk.length_takeUntil_le_length q haq
    · obtain ⟨z, d, hdnil, hddir, hdlen⟩ := ih hpdir.2 hq
      exact ⟨z, d, hdnil, hddir, hdlen.trans (Nat.le_succ _)⟩

private lemma IsAcyclic.nil_of_isDirected_closed (hG : G.IsAcyclic) {dir : V → V → Prop}
    (hdir : G.IsPartialOrientation dir) :
    ∀ (n : ℕ) {x : V} (c : G.Walk x x), c.length = n → c.IsDirected dir → c.Nil := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x c hlen hcdir; cases c with
    | nil => simp
    | @cons _ y _ hadj q =>
      rw [Walk.isDirected_cons] at hcdir
      by_cases hq : q.IsPath
      · cases q with
        | nil => exact absurd hadj (G.loopless.irrefl x)
        | @cons _ z _ hadj2 q' =>
          cases q' with
          | nil => exact absurd (Walk.isDirected_cons.mp hcdir.2).1 (hdir.asymm hcdir.1)
          | @cons _ w _ hadj3 q'' =>
            have hc : (Walk.cons hadj (Walk.cons hadj2 (Walk.cons hadj3 q''))).IsCycle := by
              rw [Walk.isCycle_def]
              refine ⟨?_, by simp, by simpa using hq.support_nodup⟩
              rw [Walk.isTrail_def, Walk.edges_cons, List.nodup_cons]
              refine ⟨fun hmem ↦ ?_, hq.isTrail.edges_nodup⟩
              have hsnd := hq.eq_snd_of_mem_edges (Sym2.eq_swap ▸ hmem)
              have hnodup := hq.support_nodup
              simp only [Walk.snd_cons] at hsnd; rw [Walk.support_cons, Walk.support_cons] at hnodup
              exact (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1
                (hsnd ▸ q''.end_mem_support)
            exact absurd hc (hG _)
      · obtain ⟨z, d, hdnil, hddir, hdlen⟩ := exists_closed_isDirected_of_not_isPath q hcdir.2 hq
        exact absurd (ih d.length (by rw [← hlen, Walk.length_cons]; omega) d rfl hddir) hdnil

/-- Every directed walk in a partially oriented acyclic graph is a simple path. -/
theorem IsAcyclic.isPath_of_isDirected (hG : G.IsAcyclic) {dir : V → V → Prop}
    (hdir : G.IsPartialOrientation dir) {u v : V} {p : G.Walk u v} (hp : p.IsDirected dir) :
    p.IsPath := by
  by_contra hnot
  obtain ⟨z, c, hcnil, hcdir, -⟩ := exists_closed_isDirected_of_not_isPath p hp hnot
  exact hcnil (hG.nil_of_isDirected_closed hdir c.length c rfl hcdir)

/-- Every nonempty finite forest with a total orientation admits a sink vertex. -/
theorem IsAcyclic.exists_sink_of_totalOrientation [Finite V] [Nonempty V] (hG : G.IsAcyclic)
    {dir : V → V → Prop} (hdir : G.IsPartialOrientation dir)
    (htot : ∀ u v : V, G.Adj u v → dir u v ∨ dir v u) :
    ∃ v : V, ∀ w : V, G.Adj v w → dir w v := by
  classical
  have := Fintype.ofFinite V
  let S : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter
    fun k ↦ ∃ u v : V, ∃ p : G.Walk u v, p.IsDirected dir ∧ p.length = k
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), v₀, v₀, .nil, Walk.isDirected_nil _ _, rfl⟩⟩
  obtain ⟨m, hmS, hm_max⟩ := Finset.exists_max_image S (fun k ↦ k) hS
  obtain ⟨u, v, p, hpdir, hplen⟩ := (Finset.mem_filter.mp hmS).2
  refine ⟨v, fun w hvw ↦ (htot v w hvw).elim (fun hdir_vw ↦ False.elim ?_) id⟩
  let q : G.Walk u w := p.concat hvw
  have hqdir : q.IsDirected dir := hpdir.concat hvw hdir_vw
  have hqlen : q.length ≤ Fintype.card V := by
    have hcard := (hG.isPath_of_isDirected hdir hqdir).support_nodup.length_le_card
    rw [Walk.length_support] at hcard; omega
  have hq_eq : q.length = m + 1 := by simp [q, hplen]
  exact absurd (hm_max (m + 1) (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), u, w, q, hqdir, hq_eq⟩)) (by omega)

/-- Every finite tree with a total orientation admits a sink vertex whose incident edges are all
directed inward. -/
theorem IsTree.exists_sink_of_totalOrientation [Finite V] (hT : G.IsTree)
    {dir : V → V → Prop} (hdir : G.IsPartialOrientation dir)
    (htot : ∀ u v : V, G.Adj u v → dir u v ∨ dir v u) :
    ∃ v : V, ∀ w : V, G.Adj v w → dir w v :=
  have := hT.connected.nonempty; hT.isAcyclic.exists_sink_of_totalOrientation hdir htot

/-- If every boundary edge between `S` and `Sᶜ` is oriented into `S`, then every vertex along any
directed walk starting in `S` remains in `S`. -/
theorem IsPartialOrientation.mem_support_of_isDirected {dir : V → V → Prop}
    (hdir : G.IsPartialOrientation dir) {S : Set V}
    (hbdy : ∀ w ∉ S, ∀ v ∈ S, G.Adj w v → dir w v)
    {u v : V} {p : G.Walk u v} (hp : p.IsDirected dir) (hu : u ∈ S) :
    ∀ x ∈ p.support, x ∈ S := by
  induction p with
  | nil => intro x hx; rw [Walk.support_nil, List.mem_singleton] at hx; rwa [hx]
  | @cons a b c hadj q ih =>
    rw [Walk.isDirected_cons] at hp
    have hb : b ∈ S := by_contra fun hbnot ↦ hdir.asymm hp.1 (hbdy b hbnot a hu hadj.symm)
    intro x hx; rw [Walk.support_cons, List.mem_cons] at hx
    exact hx.elim (fun h ↦ h ▸ hu) (ih hp.2 hb x)

/-- **Downward-consequence acyclicity**: if every boundary edge `(w, v)` (`w ∉ S`, `v ∈ S`) is
oriented into `S`, then no directed walk in `G` starts in `S` and ends outside `S`. -/
theorem IsPartialOrientation.not_exists_isDirected_walk_of_mem_of_notMem {dir : V → V → Prop}
    (hdir : G.IsPartialOrientation dir) {S : Set V}
    (hbdy : ∀ w ∉ S, ∀ v ∈ S, G.Adj w v → dir w v)
    {v₁ w₂ : V} (hv₁ : v₁ ∈ S) (hw₂ : w₂ ∉ S) :
    ¬ ∃ p : G.Walk v₁ w₂, p.IsDirected dir := by
  rintro ⟨p, hp⟩; exact hw₂ (hdir.mem_support_of_isDirected hbdy hp hv₁ w₂ p.end_mem_support)

end PartialOrientations

/-! ### 3. Maximal Fixed-Edge-Free Subtrees -/

private lemma image_eq_self_of_mem_iff {V : Type*} {G : SimpleGraph V} {f : G ≃g G} {S : Set V}
    (h : ∀ x : V, f x ∈ S ↔ x ∈ S) : f '' S = S := by
  ext y
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (h x).mpr hx,
    fun hy ↦ ⟨f.symm y, (h (f.symm y)).mp (by simpa using hy), f.apply_symm_apply y⟩⟩

section FixedEdgeFree

variable {V : Type*} {G : SimpleGraph V}

private lemma reachable_deleteEdges_iff {E : Set (Sym2 V)} {u v : V} :
    (G.deleteEdges E).Reachable u v ↔ ∃ p : G.Walk u v, ∀ e ∈ p.edges, e ∉ E := by
  constructor
  · rintro ⟨p⟩
    refine ⟨p.mapLe (G.deleteEdges_le E), fun e he heE ↦ ?_⟩
    rw [Walk.edges_map, List.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he
    induction e' with | mk a b =>
    exact (deleteEdges_adj.mp (p.adj_of_mem_edges he')).2 (by simpa using heE)
  · rintro ⟨p, hp⟩
    refine ⟨p.transfer (G.deleteEdges E) fun e he ↦ ?_⟩
    induction e with | mk a b => exact ⟨p.adj_of_mem_edges he, fun h ↦ hp s(a, b) he h.1⟩

/-- The set of vertices reachable from `v` in `G` without traversing any `f`-fixed edge
(an edge `e` satisfying `Sym2.map f e = e`). -/
def fixedEdgeFreeComponent (G : SimpleGraph V) (f : G ≃g G) (v : V) : Set V :=
  {x : V | (G.deleteEdges {e : Sym2 V | Sym2.map f e = e}).Reachable v x}

theorem fixedEdgeFreeComponent_def (G : SimpleGraph V) (f : G ≃g G) (v : V) :
    G.fixedEdgeFreeComponent f v =
      {x : V | (G.deleteEdges {e : Sym2 V | Sym2.map f e = e}).Reachable v x} := rfl

theorem mem_fixedEdgeFreeComponent_iff {f : G ≃g G} {v x : V} :
    x ∈ G.fixedEdgeFreeComponent f v ↔ ∃ p : G.Walk v x, ∀ e ∈ p.edges, Sym2.map f e ≠ e := by
  rw [fixedEdgeFreeComponent_def, Set.mem_ofPred_eq, reachable_deleteEdges_iff]; rfl

@[simp]
theorem self_mem_fixedEdgeFreeComponent (G : SimpleGraph V) (f : G ≃g G) (v : V) :
    v ∈ G.fixedEdgeFreeComponent f v := Reachable.refl v

/-- In a tree `G` with `f v = v`, `x ∈ G.fixedEdgeFreeComponent f v` iff the unique path from
`v` to `x` traverses no edge with both endpoints fixed by `f`. -/
theorem IsTree.mem_fixedEdgeFreeComponent_iff_uniquePath (hT : G.IsTree) {f : G ≃g G} {v x : V}
    (hv : f v = v) :
    x ∈ G.fixedEdgeFreeComponent f v ↔
      ∀ a b : V, s(a, b) ∈ (hT.uniquePath v x).edges → ¬ (f a = a ∧ f b = b) := by
  classical
  rw [mem_fixedEdgeFreeComponent_iff]
  constructor
  · rintro ⟨p, hp⟩ a b hab ⟨ha, hb⟩
    have hsub : (hT.uniquePath v x).edges ⊆ p.edges := by
      rw [← hT.uniquePath_eq_of_isPath p.toPath.property]; exact Walk.edges_toPath_subset_edges p
    exact hp s(a, b) (hsub hab) (by simp [ha, hb])
  · intro hno
    refine ⟨hT.uniquePath v x, fun e he hmap ↦ ?_⟩
    induction e with | mk a b =>
    have hadj : G.Adj a b := (hT.uniquePath v x).adj_of_mem_edges he
    rw [Sym2.map_mk, Sym2.eq_iff] at hmap
    exact hno a b he (hT.fix_endpoints_of_fix_edge hv hadj hmap)

/-- In a tree `G`, `G.fixedEdgeFreeComponent f v` induces a connected subtree. -/
theorem IsTree.isTree_induce_fixedEdgeFreeComponent (hT : G.IsTree) (f : G ≃g G) (v : V) :
    (G.induce (G.fixedEdgeFreeComponent f v)).IsTree := by
  classical
  refine hT.isTree_induce_of_mem_uniquePath ⟨v, self_mem_fixedEdgeFreeComponent G f v⟩
    fun x hx y hy w hw ↦ ?_
  rw [mem_fixedEdgeFreeComponent_iff] at hx hy ⊢
  obtain ⟨p, hp⟩ := hx; obtain ⟨q, hq⟩ := hy
  let r : G.Walk x y := p.reverse.append q
  have hr : ∀ e ∈ r.edges, Sym2.map f e ≠ e := fun e he ↦ by
    rw [Walk.edges_append, List.mem_append, Walk.edges_reverse, List.mem_reverse] at he
    exact he.elim (hp e) (hq e)
  have hsub : (hT.uniquePath x y).edges ⊆ r.edges := by
    rw [← hT.uniquePath_eq_of_isPath r.toPath.property]; exact Walk.edges_toPath_subset_edges r
  have htake : ∀ e ∈ ((hT.uniquePath x y).takeUntil w hw).edges, e ∈ (hT.uniquePath x y).edges :=
    fun e he ↦ by
      rw [← Walk.take_spec (hT.uniquePath x y) hw, Walk.edges_append, List.mem_append]
      exact Or.inl he
  refine ⟨p.append ((hT.uniquePath x y).takeUntil w hw), fun e he ↦ ?_⟩
  rw [Walk.edges_append, List.mem_append] at he
  exact he.elim (hp e) fun h ↦ hr e (hsub (htake e h))

/-- If `f v = v`, then `G.fixedEdgeFreeComponent f v` is `f`-invariant. -/
theorem image_fixedEdgeFreeComponent {f : G ≃g G} {v : V} (hv : f v = v) :
    f '' G.fixedEdgeFreeComponent f v = G.fixedEdgeFreeComponent f v := by
  refine image_eq_self_of_mem_iff fun x ↦ ?_
  simp only [mem_fixedEdgeFreeComponent_iff]
  refine ⟨fun ⟨p, hp⟩ ↦ ⟨(p.map f.symm.toHom).copy (f.symm_apply_eq.mpr hv.symm) (by simp),
      fun e he hmap ↦ ?_⟩, fun ⟨p, hp⟩ ↦ ⟨(p.map f.toHom).copy hv rfl, fun e he hmap ↦ ?_⟩⟩
  · rw [Walk.edges_copy, Walk.edges_map, List.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he
    exact hp e' he' (by simpa [Sym2.map_map] using congrArg (Sym2.map f) hmap)
  · rw [Walk.edges_copy, Walk.edges_map, List.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he
    exact hp e' he' (by simpa [Sym2.map_map] using congrArg (Sym2.map f.symm) hmap)

/-- In a tree `G`, if `f v = v`, then `v` is the unique `f`-fixed vertex in
`G.fixedEdgeFreeComponent f v`. -/
theorem IsTree.unique_fixed_in_fixedEdgeFreeComponent (hT : G.IsTree) {f : G ≃g G} {v : V}
    (hv : f v = v) : ∀ u ∈ G.fixedEdgeFreeComponent f v, f u = u → u = v := by
  intro u hu hfu; by_contra hne
  let p := hT.uniquePath v u
  have hmem_edges : s(v, p.snd) ∈ p.edges := by
    cases p with | nil => exact (hne rfl).elim | cons _ _ => simp
  have hsnd_fix : f p.snd = p.snd :=
    (hT.walk_fixed_of_endpoints_fixed hv hfu).1 p.snd (p.getVert_mem_support 1)
  exact (hT.mem_fixedEdgeFreeComponent_iff_uniquePath hv).mp hu v p.snd hmem_edges ⟨hv, hsnd_fix⟩

/-- In a tree `G`, if `f v = v`, then `G.fixedEdgeFreeComponent f v` contains no `f`-fixed edge. -/
theorem IsTree.no_fixed_edge_in_fixedEdgeFreeComponent (hT : G.IsTree) {f : G ≃g G} {v : V}
    (hv : f v = v) :
    ∀ u ∈ G.fixedEdgeFreeComponent f v, ∀ w ∈ G.fixedEdgeFreeComponent f v,
      G.Adj u w → ¬ (f u = u ∧ f w = w) ∧ Sym2.map f s(u, w) ≠ s(u, w) := by
  intro u hu w hw hadj
  have h1 : ¬ (f u = u ∧ f w = w) := fun ⟨hfu, hfw⟩ ↦
    hadj.ne ((hT.unique_fixed_in_fixedEdgeFreeComponent hv u hu hfu).trans
      (hT.unique_fixed_in_fixedEdgeFreeComponent hv w hw hfw).symm)
  refine ⟨h1, fun hmap ↦ ?_⟩
  rw [Sym2.map_mk, Sym2.eq_iff] at hmap; exact h1 (hT.fix_endpoints_of_fix_edge hv hadj hmap)

/-- Every boundary edge `(w, u)` leaving `G.fixedEdgeFreeComponent f v` (`w ∉ S`, `u ∈ S`)
satisfies `u = v` and `f w = w`. -/
theorem IsTree.boundary_of_fixedEdgeFreeComponent (hT : G.IsTree) {f : G ≃g G} {v : V}
    (hv : f v = v) {w u : V}
    (hw : w ∉ G.fixedEdgeFreeComponent f v) (hu : u ∈ G.fixedEdgeFreeComponent f v)
    (hwu : G.Adj w u) : u = v ∧ f w = w := by
  obtain ⟨p, hp⟩ := mem_fixedEdgeFreeComponent_iff.mp hu
  have hmap : Sym2.map f s(u, w) = s(u, w) := by
    by_contra hne
    refine hw (mem_fixedEdgeFreeComponent_iff.mpr ⟨p.concat hwu.symm, fun e he ↦ ?_⟩)
    rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at he
    exact he.elim (hp e) (fun h ↦ h ▸ hne)
  rw [Sym2.map_mk, Sym2.eq_iff] at hmap
  obtain ⟨hfu, hfw⟩ := hT.fix_endpoints_of_fix_edge hv hwu.symm hmap
  exact ⟨hT.unique_fixed_in_fixedEdgeFreeComponent hv u hu hfu, hfw⟩

/-- Maximality of `G.fixedEdgeFreeComponent f v`: any connected induced subgraph `S` containing
`v` with no `f`-fixed edge is contained in `G.fixedEdgeFreeComponent f v`. -/
theorem IsTree.subset_fixedEdgeFreeComponent_of_no_fixed_edge (hT : G.IsTree) {f : G ≃g G}
    {v : V} (hv : f v = v) {S : Set V} (hconn : (G.induce S).Connected) (hvS : v ∈ S)
    (hno : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ¬ (f a = a ∧ f b = b)) :
    S ⊆ G.fixedEdgeFreeComponent f v := by
  intro x hx; obtain ⟨q⟩ := hconn ⟨v, hvS⟩ ⟨x, hx⟩
  refine mem_fixedEdgeFreeComponent_iff.mpr
    ⟨q.map (Embedding.induce (G := G) S).toHom, fun e he hmap ↦ ?_⟩
  change e ∈ (Walk.map (Embedding.induce (G := G) S).toHom q).edges at he
  rw [Walk.edges_map, List.mem_map] at he; obtain ⟨e', he', rfl⟩ := he
  induction e' with | mk a b =>
  rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
  change Sym2.map (⇑f) s(a, b) = s(a, b) at hmap; rw [Sym2.map_mk, Sym2.eq_iff] at hmap
  have hadj := q.adj_of_mem_edges he'
  exact hno a ha b hb hadj (hT.fix_endpoints_of_fix_edge hv hadj hmap)

end FixedEdgeFree

/-! ### 4. Rootward Orientation and Coherent / Incoherent Subtrees -/

section CoherentSubtrees

variable {V : Type*} {G : SimpleGraph V}

/-- The canonical rootward orientation of `G` toward root `r`: edge `{w, v}` is directed `w → v`
when `G.Adj w v` and `G.dist v r < G.dist w r`. -/
noncomputable def rootDir (G : SimpleGraph V) (r w v : V) : Prop :=
  G.Adj w v ∧ G.dist v r < G.dist w r

theorem rootDir_def (G : SimpleGraph V) (r w v : V) :
    G.rootDir r w v ↔ G.Adj w v ∧ G.dist v r < G.dist w r := Iff.rfl

/-- The canonical rootward orientation `G.rootDir r` is a partial orientation of `G`. -/
theorem isPartialOrientation_rootDir (G : SimpleGraph V) (r : V) :
    G.IsPartialOrientation (G.rootDir r) :=
  ⟨fun _ _ h ↦ h.1, fun _ _ h1 h2 ↦ Nat.lt_asymm h1.2 h2.2⟩

/-- In a tree `G` rooted at `r`, `G.rootDir r w v` holds iff `w` is a child of `v`. -/
theorem IsTree.rootDir_iff_isChild (hT : G.IsTree) {r w v : V} :
    G.rootDir r w v ↔ hT.IsChild r v w := by
  rw [rootDir_def]; constructor
  · rintro ⟨hwv, hlt⟩
    rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hwv.symm with h | h
    · exact h
    · have hlen := (hT.isChild_iff_adj_and_dist_eq.mp h).2
      rw [dist_comm (u := v) (v := r), dist_comm (u := w) (v := r)] at hlt; omega
  · intro h; obtain ⟨hvw, hdist⟩ := hT.isChild_iff_adj_and_dist_eq.mp h
    refine ⟨hvw.symm, ?_⟩
    rw [dist_comm (u := v) (v := r), dist_comm (u := w) (v := r), hdist]; exact Nat.lt_succ_self _

/-- In a tree `G`, the rootward orientation `G.rootDir r` is a total orientation. -/
theorem IsTree.total_rootDir (hT : G.IsTree) (r : V) {u v : V} (huv : G.Adj u v) :
    G.rootDir r u v ∨ G.rootDir r v u :=
  ((hT.adj_iff_isChild_or_isChild (o := r)).mp huv).elim
    (fun h ↦ Or.inr (hT.rootDir_iff_isChild.mpr h))
    (fun h ↦ Or.inl (hT.rootDir_iff_isChild.mpr h))

/-- Every graph automorphism fixing `r` preserves the rootward orientation `G.rootDir r`. -/
theorem rootDir_map_iso {f : G ≃g G} {r : V} (hr : f r = r) (w v : V) :
    G.rootDir r (f w) (f v) ↔ G.rootDir r w v := by
  simp only [rootDir_def, f.map_adj_iff]
  conv_lhs => rhs; rw [← hr, f.dist_eq, f.dist_eq]

/-- A vertex `v` is a *coherent fixed vertex* (relative to `dir`, `f`, and `coh`) if `f v = v`
and every `f`-fixed neighbor `w` satisfies `dir w v → coh w v` and `dir v w → coh v w`. -/
def IsCoherentFixedVertex (G : SimpleGraph V) (dir : V → V → Prop) (f : G ≃g G)
    (coh : V → V → Prop) (v : V) : Prop :=
  f v = v ∧ ∀ w : V, G.Adj v w → f w = w → (dir w v → coh w v) ∧ (dir v w → coh v w)

theorem isCoherentFixedVertex_def (G : SimpleGraph V) (dir : V → V → Prop) (f : G ≃g G)
    (coh : V → V → Prop) (v : V) :
    G.IsCoherentFixedVertex dir f coh v ↔
      f v = v ∧ ∀ w : V, G.Adj v w → f w = w → (dir w v → coh w v) ∧ (dir v w → coh v w) :=
  Iff.rfl

/-- A vertex `v` is an *incoherent fixed vertex* if `f v = v`, `v` has an `f`-fixed neighbor,
and every `f`-fixed neighbor `w` fails `coh` along the directed edge. -/
def IsIncoherentFixedVertex (G : SimpleGraph V) (dir : V → V → Prop) (f : G ≃g G)
    (coh : V → V → Prop) (v : V) : Prop :=
  f v = v ∧ (∃ w : V, G.Adj v w ∧ f w = w) ∧
    ∀ w : V, G.Adj v w → f w = w → (dir w v → ¬ coh w v) ∧ (dir v w → ¬ coh v w)

theorem isIncoherentFixedVertex_def (G : SimpleGraph V) (dir : V → V → Prop) (f : G ≃g G)
    (coh : V → V → Prop) (v : V) :
    G.IsIncoherentFixedVertex dir f coh v ↔
      f v = v ∧ (∃ w : V, G.Adj v w ∧ f w = w) ∧
        ∀ w : V, G.Adj v w → f w = w → (dir w v → ¬ coh w v) ∧ (dir v w → ¬ coh v w) :=
  Iff.rfl

/-- An incoherent fixed vertex is never coherent when `dir` orientates every incident edge. -/
theorem IsIncoherentFixedVertex.not_isCoherentFixedVertex {dir : V → V → Prop} {f : G ≃g G}
    {coh : V → V → Prop} {v : V} (htot : ∀ w : V, G.Adj v w → dir w v ∨ dir v w)
    (hinc : G.IsIncoherentFixedVertex dir f coh v) :
    ¬ G.IsCoherentFixedVertex dir f coh v := by
  intro hcoh; obtain ⟨w, hvw, hfw⟩ := hinc.2.1
  rcases htot w hvw with h | h
  · exact (hinc.2.2 w hvw hfw).1 h ((hcoh.2 w hvw hfw).1 h)
  · exact (hinc.2.2 w hvw hfw).2 h ((hcoh.2 w hvw hfw).2 h)

/-- `(G, f)` is *totally coherent* (relative to `dir` and `coh`) if every `f`-fixed vertex is
coherent. -/
def IsTotallyCoherent (G : SimpleGraph V) (dir : V → V → Prop) (f : G ≃g G)
    (coh : V → V → Prop) : Prop :=
  ∀ v : V, f v = v → G.IsCoherentFixedVertex dir f coh v

theorem isTotallyCoherent_def (G : SimpleGraph V) (dir : V → V → Prop) (f : G ≃g G)
    (coh : V → V → Prop) :
    G.IsTotallyCoherent dir f coh ↔ ∀ v : V, f v = v → G.IsCoherentFixedVertex dir f coh v :=
  Iff.rfl

/-- The *maximal coherent set* relative to root `r`: vertices `x` such that every `f`-fixed
vertex on any simple path from `r` to `x` is coherent with respect to `G.rootDir r`. -/
noncomputable def maximalCoherentSet (G : SimpleGraph V) (f : G ≃g G) (coh : V → V → Prop)
    (r : V) : Set V :=
  {x : V | ∀ p : G.Walk r x, p.IsPath → ∀ v ∈ p.support, f v = v →
    G.IsCoherentFixedVertex (G.rootDir r) f coh v}

theorem maximalCoherentSet_def (G : SimpleGraph V) (f : G ≃g G) (coh : V → V → Prop) (r : V) :
    G.maximalCoherentSet f coh r = {x : V | ∀ p : G.Walk r x, p.IsPath → ∀ v ∈ p.support,
      f v = v → G.IsCoherentFixedVertex (G.rootDir r) f coh v} := rfl

/-- In a tree `G`, `x ∈ G.maximalCoherentSet f coh r` iff every `f`-fixed vertex on
`hT.uniquePath r x` is coherent with respect to `G.rootDir r`. -/
theorem IsTree.mem_maximalCoherentSet_iff (hT : G.IsTree) {f : G ≃g G}
    {coh : V → V → Prop} {r x : V} :
    x ∈ G.maximalCoherentSet f coh r ↔ ∀ v ∈ (hT.uniquePath r x).support, f v = v →
      G.IsCoherentFixedVertex (G.rootDir r) f coh v := by
  rw [maximalCoherentSet_def, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ h (hT.uniquePath r x) (hT.uniquePath_isPath r x),
    fun h p hp ↦ (hT.uniquePath_eq_of_isPath hp) ▸ h⟩

/-- `(G, f)` is *properly incoherent* at root `r` if every complementary component root `w ∉ S_max`
(`w = r` or `w` adjacent to `S_max`) is an incoherent fixed vertex inside `G.induce S_maxᶜ`. -/
noncomputable def IsProperlyIncoherent (G : SimpleGraph V) (f : G ≃g G)
    (coh : V → V → Prop) (r : V) : Prop :=
  ∀ w : V, w ∉ G.maximalCoherentSet f coh r →
    (w = r ∨ ∃ u ∈ G.maximalCoherentSet f coh r, G.Adj w u) →
    f w = w ∧ (∃ y ∉ G.maximalCoherentSet f coh r, G.Adj w y ∧ f y = y) ∧
      ∀ y ∉ G.maximalCoherentSet f coh r, G.Adj w y → f y = y →
        (G.rootDir r y w → ¬ coh y w) ∧ (G.rootDir r w y → ¬ coh w y)

theorem isProperlyIncoherent_def (G : SimpleGraph V) (f : G ≃g G) (coh : V → V → Prop) (r : V) :
    G.IsProperlyIncoherent f coh r ↔ ∀ w : V, w ∉ G.maximalCoherentSet f coh r →
      (w = r ∨ ∃ u ∈ G.maximalCoherentSet f coh r, G.Adj w u) →
      f w = w ∧ (∃ y ∉ G.maximalCoherentSet f coh r, G.Adj w y ∧ f y = y) ∧
        ∀ y ∉ G.maximalCoherentSet f coh r, G.Adj w y → f y = y →
          (G.rootDir r y w → ¬ coh y w) ∧ (G.rootDir r w y → ¬ coh w y) := Iff.rfl

/-- If `G` has no `f`-fixed edge, then `(G, f)` is totally coherent. -/
theorem isTotallyCoherent_of_no_fixed_edge (dir : V → V → Prop) {f : G ≃g G}
    (coh : V → V → Prop) (hno : ∀ u v : V, G.Adj u v → ¬ (f u = u ∧ f v = v)) :
    G.IsTotallyCoherent dir f coh :=
  fun v hv ↦ ⟨hv, fun w hvw hfw ↦ absurd ⟨hv, hfw⟩ (hno v w hvw)⟩

/-- In a tree `G`, `(G, f)` is totally coherent with respect to `G.rootDir r` iff
`G.maximalCoherentSet f coh r = Set.univ`. -/
theorem IsTree.isTotallyCoherent_iff_maximalCoherentSet_eq_univ (hT : G.IsTree) {f : G ≃g G}
    (coh : V → V → Prop) {r : V} :
    G.IsTotallyCoherent (G.rootDir r) f coh ↔ G.maximalCoherentSet f coh r = Set.univ := by
  constructor
  · intro htot; ext x; simp only [Set.mem_univ, iff_true, hT.mem_maximalCoherentSet_iff]
    exact fun v _ hv ↦ htot v hv
  · intro huniv v hv
    have hv_mem : v ∈ G.maximalCoherentSet f coh r := huniv ▸ Set.mem_univ v
    exact (hT.mem_maximalCoherentSet_iff.mp hv_mem) v (hT.uniquePath r v).end_mem_support hv

/-- If `f r = r`, then `G.maximalCoherentSet f coh r` is `f`-invariant. -/
theorem image_maximalCoherentSet {f : G ≃g G} {coh : V → V → Prop} {r : V} (hr : f r = r) :
    f '' G.maximalCoherentSet f coh r = G.maximalCoherentSet f coh r := by
  refine image_eq_self_of_mem_iff fun x ↦ ?_
  simp only [maximalCoherentSet_def, Set.mem_ofPred_eq]
  refine ⟨fun h p hp v hv hfv ↦ ?_, fun h p hp v hv hfv ↦ ?_⟩
  · have hres := h ((p.map f.toHom).copy hr rfl) (by simpa using hp.map f.injective) (f v)
      (by rw [Walk.support_copy, Walk.support_map]; exact List.mem_map_of_mem hv) (congrArg f hfv)
    rwa [hfv] at hres
  · have hfv' : f.symm v = v := f.symm_apply_eq.mpr hfv.symm
    have hres := h ((p.map f.symm.toHom).copy (f.symm_apply_eq.mpr hr.symm) (by simp))
      (by simpa using hp.map f.symm.injective) (f.symm v)
      (by rw [Walk.support_copy, Walk.support_map]; exact List.mem_map_of_mem hv)
      (by rw [hfv', hfv])
    rwa [hfv'] at hres

/-- If `G` is connected, `f r = r`, and `r` is not coherent, then `G.maximalCoherentSet f coh r`
is empty. -/
theorem Connected.maximalCoherentSet_eq_empty_of_not_isCoherent (hconn : G.Connected)
    {f : G ≃g G} {coh : V → V → Prop} {r : V}
    (hr_fix : f r = r) (hr_not : ¬ G.IsCoherentFixedVertex (G.rootDir r) f coh r) :
    G.maximalCoherentSet f coh r = ∅ := by
  ext x; simp only [maximalCoherentSet_def, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro h; obtain ⟨p, hp⟩ := hconn.exists_isPath r x
  exact hr_not (h p hp r p.start_mem_support hr_fix)

/-- If `G.maximalCoherentSet f coh r = ∅`, then proper incoherence at `r` is equivalent to `r`
being an incoherent fixed vertex. -/
theorem isProperlyIncoherent_iff_of_maximalCoherentSet_eq_empty {f : G ≃g G}
    {coh : V → V → Prop} {r : V} (hemp : G.maximalCoherentSet f coh r = ∅) :
    G.IsProperlyIncoherent f coh r ↔ G.IsIncoherentFixedVertex (G.rootDir r) f coh r := by
  simp [isProperlyIncoherent_def, isIncoherentFixedVertex_def, hemp]

/-- If `r` is a coherent fixed vertex in a tree `G`, then `G.maximalCoherentSet f coh r` induces a
connected subtree containing `r`. -/
theorem IsTree.isTree_induce_maximalCoherentSet (hT : G.IsTree) {f : G ≃g G}
    {coh : V → V → Prop} {r : V} (hr : G.IsCoherentFixedVertex (G.rootDir r) f coh r) :
    (G.induce (G.maximalCoherentSet f coh r)).IsTree := by
  have hr_mem : r ∈ G.maximalCoherentSet f coh r := by
    rw [hT.mem_maximalCoherentSet_iff]; intro v hv _
    rw [hT.uniquePath_self, Walk.support_nil, List.mem_singleton] at hv; rwa [hv]
  refine hT.isTree_induce_of_mem_uniquePath ⟨r, hr_mem⟩ fun u hu v hv w hw ↦ ?_
  rw [hT.mem_maximalCoherentSet_iff] at hu hv ⊢; intro z hz hfz
  have hwu : w ∈ (hT.pathSubgraph u v).verts := hT.mem_verts_pathSubgraph_iff.mpr hw
  have hz_rw : z ∈ (hT.pathSubgraph r w).verts := hT.mem_verts_pathSubgraph_iff.mpr hz
  rcases hT.verts_pathSubgraph_subset_union u r v hwu with hw_ur | hw_rv
  · rw [hT.pathSubgraph_symm] at hw_ur
    exact hu z (hT.mem_verts_pathSubgraph_iff.mp
      ((hT.pathSubgraph_le_left_of_mem_verts hw_ur).1 hz_rw)) hfz
  · exact hv z (hT.mem_verts_pathSubgraph_iff.mp
      ((hT.pathSubgraph_le_left_of_mem_verts hw_rv).1 hz_rw)) hfz

/-- Maximality of `G.maximalCoherentSet f coh r`: any connected induced subgraph `S` containing `r`
whose `f`-fixed vertices are all coherent with respect to `G.rootDir r` is contained in
`G.maximalCoherentSet f coh r`. -/
theorem IsTree.subset_maximalCoherentSet_of_isSubtree (hT : G.IsTree) {f : G ≃g G}
    {coh : V → V → Prop} {r : V} {S : Set V} (hS : (G.induce S).IsTree) (hrS : r ∈ S)
    (hcoh : ∀ v ∈ S, f v = v → G.IsCoherentFixedVertex (G.rootDir r) f coh v) :
    S ⊆ G.maximalCoherentSet f coh r := by
  intro x hx; rw [hT.mem_maximalCoherentSet_iff]; intro v hv hfv
  have hvS : v ∈ S := by
    let q : (G.induce S).Walk ⟨r, hrS⟩ ⟨x, hx⟩ := hS.uniquePath ⟨r, hrS⟩ ⟨x, hx⟩
    have hq : (q.map (Embedding.induce (G := G) S).toHom).IsPath :=
      (hS.uniquePath_isPath ⟨r, hrS⟩ ⟨x, hx⟩).map Subtype.val_injective
    have hsupp := congrArg Walk.support (hT.uniquePath_eq_of_isPath hq)
    change (q.map (Embedding.induce (G := G) S).toHom).support =
      (hT.uniquePath r x).support at hsupp
    rw [← hsupp, Walk.support_map, List.mem_map] at hv
    obtain ⟨⟨a, ha⟩, -, rfl⟩ := hv; exact ha
  exact hcoh v hvS hfv

/-- **Boundary-edge characterization for coherent roots**: in a tree `G` with `f r = r`, every
boundary edge `(w, u)` (`w ∉ S_max`, `u ∈ S_max`, `G.Adj w u`) is fixed by `f`, directed toward
`r` (`G.rootDir r w u`), and coherent (`coh w u`), while `w` is not coherent. -/
theorem IsTree.boundary_of_maximalCoherentSet (hT : G.IsTree) {f : G ≃g G}
    {coh : V → V → Prop} {r : V} (hr_fix : f r = r) {w u : V}
    (hw : w ∉ G.maximalCoherentSet f coh r) (hu : u ∈ G.maximalCoherentSet f coh r)
    (hwu : G.Adj w u) :
    f u = u ∧ f w = w ∧ G.rootDir r w u ∧ coh w u ∧
      ¬ G.IsCoherentFixedVertex (G.rootDir r) f coh w := by
  have hchild : hT.IsChild r u w := by
    rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hwu with hwu_c | huw_c
    · exfalso; refine hw ?_; rw [hT.mem_maximalCoherentSet_iff] at hu ⊢
      exact fun v hv hfv ↦ hu v (hT.isAncestor_trans hv hwu_c.isAncestor) hfv
    · exact huw_c
  have hdir : G.rootDir r w u := hT.rootDir_iff_isChild.mpr hchild
  have hconcat : hT.uniquePath r w = (hT.uniquePath r u).concat hchild.adj :=
    hT.isAcyclic.path_concat (hT.uniquePath_isPath r u) (hT.uniquePath_isPath r w)
      hchild.adj hchild.isAncestor
  have hw_not_coh : f w = w ∧ ¬ G.IsCoherentFixedVertex (G.rootDir r) f coh w := by
    by_contra h; refine hw ?_; rw [hT.mem_maximalCoherentSet_iff] at hu ⊢; intro v hv hfv
    rw [hconcat, Walk.support_concat, List.mem_append, List.mem_singleton] at hv
    rcases hv with hvu | rfl
    · exact hu v hvu hfv
    · by_contra hncoh; exact h ⟨hfv, hncoh⟩
  obtain ⟨hfw, hncoh_w⟩ := hw_not_coh
  have hfu : f u = u := (hT.walk_fixed_of_endpoints_fixed hr_fix hfw).1 u hchild.isAncestor
  have hu_coh := (hT.mem_maximalCoherentSet_iff.mp hu) u (hT.uniquePath r u).end_mem_support hfu
  exact ⟨hfu, hfw, hdir, (hu_coh.2 w hwu.symm hfw).1 hdir, hncoh_w⟩

end CoherentSubtrees

end SimpleGraph

/-! ### 5. Finite-Order Bijection Non-Nesting -/

namespace Equiv.Perm

/-- If `τ : Equiv.Perm X` satisfies `τ ^ n = 1` with `1 ≤ n` and `τ '' Y ⊆ Y`, then `τ '' Y = Y`. -/
theorem image_eq_of_image_subset_of_pow_eq_one {X : Type*} {τ : Equiv.Perm X} {n : ℕ}
    (hn : 1 ≤ n) (hpow : τ ^ n = 1) {Y : Set X} (hsub : τ '' Y ⊆ Y) : τ '' Y = Y := by
  refine Set.Subset.antisymm hsub ?_
  have hiter : ∀ k : ℕ, 1 ≤ k → (τ ^ k) '' Y ⊆ τ '' Y := fun k hk ↦ by
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le hk with hk1 | hkgt
      · have hk0 : k = 0 := by omega
        subst hk0; simp
      · have hstep := Set.image_mono (f := τ) (ih (by omega))
        rw [← Set.image_comp] at hstep
        have heq : (⇑τ ∘ ⇑(τ ^ k)) = ⇑(τ ^ (k + 1)) := by ext x; simp [pow_succ']
        rw [heq] at hstep; exact hstep.trans (Set.image_mono hsub)
  simpa [hpow] using hiter n hn

/-- **Finite-order bijection non-nesting**: if `τ ^ n = 1` (`1 ≤ n`), then for every `Y : Set X`,
neither `τ '' Y ⊂ Y` nor `Y ⊂ τ '' Y`. -/
theorem not_image_ssubset_of_pow_eq_one {X : Type*} {τ : Equiv.Perm X} {n : ℕ}
    (hn : 1 ≤ n) (hpow : τ ^ n = 1) (Y : Set X) : ¬ (τ '' Y ⊂ Y) ∧ ¬ (Y ⊂ τ '' Y) := by
  refine ⟨fun h ↦ h.ne (image_eq_of_image_subset_of_pow_eq_one hn hpow h.subset), fun h ↦ ?_⟩
  have hinv_sub : ⇑(τ⁻¹) '' Y ⊆ Y := by
    rintro _ ⟨y, hy, rfl⟩; obtain ⟨x, hx, hxy⟩ := h.subset hy; simpa [← hxy] using hx
  have heq := image_eq_of_image_subset_of_pow_eq_one hn (by rw [inv_pow, hpow, inv_one]) hinv_sub
  exact h.ne (by calc Y = τ '' (⇑(τ⁻¹) '' Y) := by rw [← Set.image_comp]; simp
    _ = τ '' Y := by rw [heq])

end Equiv.Perm

/-! ### 6. Concrete `[Nontrivial]` Witnesses -/

namespace SimpleGraph

section Witnesses

/-- Reflection automorphism `i ↦ 2 - i` of `pathGraph 3`. -/
def pathGraphThreeReflect : pathGraph 3 ≃g pathGraph 3 where
  toFun i := ⟨2 - i.val, by omega⟩
  invFun i := ⟨2 - i.val, by omega⟩
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl
  map_rel_iff' := by intro a b; fin_cases a <;> fin_cases b <;> decide

@[simp]
theorem pathGraphThreeReflect_apply (i : Fin 3) :
    pathGraphThreeReflect i = ⟨2 - i.val, by omega⟩ := rfl

/-- Positive witness for `IsTree.unique_fixed_vertex_of_no_fixed_edge` and
`fixedEdgeFreeComponent` on `pathGraph 3`. -/
theorem pathGraphThreeReflect_unique_fixed :
    (∃! v : Fin 3, pathGraphThreeReflect v = v) ∧
      (∀ u v : Fin 3, (pathGraph 3).Adj u v →
        ¬ (pathGraphThreeReflect u = u ∧ pathGraphThreeReflect v = v)) ∧
      (pathGraph 3).fixedEdgeFreeComponent pathGraphThreeReflect 1 = Set.univ := by
  have hT : (pathGraph 3).IsTree := isTree_pathGraph.mpr (by decide)
  have hfix : pathGraphThreeReflect 1 = 1 := rfl
  have hno : ∀ u v : Fin 3, (pathGraph 3).Adj u v →
      ¬ (pathGraphThreeReflect u = u ∧ pathGraphThreeReflect v = v) := by
    intro u v huv ⟨hu, hv⟩; fin_cases u <;> fin_cases v <;> simp_all
  refine ⟨hT.unique_fixed_vertex_of_no_fixed_edge pathGraphThreeReflect ⟨1, hfix⟩ hno, hno, ?_⟩
  ext x; simp only [Set.mem_univ, iff_true]
  exact (hT.mem_fixedEdgeFreeComponent_iff_uniquePath hfix).mpr fun a b hab ↦
    hno a b ((hT.uniquePath 1 x).adj_of_mem_edges hab)

/-- Leaf-swapping automorphism `1 ↔ 2` of `starGraph (0 : Fin 3)`. -/
def starGraphThreeSwap : starGraph (0 : Fin 3) ≃g starGraph (0 : Fin 3) where
  toFun := Equiv.swap (1 : Fin 3) 2
  invFun := Equiv.swap (1 : Fin 3) 2
  left_inv := Equiv.swap_apply_self 1 2
  right_inv := Equiv.swap_apply_self 1 2
  map_rel_iff' := by intro a b; fin_cases a <;> fin_cases b <;> decide

/-- Positive witness on `starGraph (0 : Fin 3)`: `starGraphThreeSwap` fixes `0` uniquely. -/
theorem starGraphThreeSwap_unique_fixed :
    (∃! v : Fin 3, starGraphThreeSwap v = v) ∧
      (∀ u v : Fin 3, (starGraph (0 : Fin 3)).Adj u v →
        ¬ (starGraphThreeSwap u = u ∧ starGraphThreeSwap v = v)) := by
  have hT : (starGraph (0 : Fin 3)).IsTree := isTree_starGraph 0
  have hno : ∀ u v : Fin 3, (starGraph (0 : Fin 3)).Adj u v →
      ¬ (starGraphThreeSwap u = u ∧ starGraphThreeSwap v = v) := by
    intro u v huv ⟨hu, hv⟩; fin_cases u <;> fin_cases v <;> revert huv hu hv <;> decide
  exact ⟨hT.unique_fixed_vertex_of_no_fixed_edge starGraphThreeSwap ⟨0, by decide⟩ hno, hno⟩

/-- Positive witness for `IsTotallyCoherent` and `maximalCoherentSet = Set.univ` on
`pathGraph 3` rooted at `0`. -/
theorem pathGraphThree_maximalCoherentSet_univ :
    (pathGraph 3).IsTotallyCoherent ((pathGraph 3).rootDir 0) Iso.refl
      ((pathGraph 3).rootDir 0) ∧
    (pathGraph 3).maximalCoherentSet Iso.refl ((pathGraph 3).rootDir 0) 0 = Set.univ := by
  have hT : (pathGraph 3).IsTree := isTree_pathGraph.mpr (by decide)
  have htot : (pathGraph 3).IsTotallyCoherent ((pathGraph 3).rootDir 0) Iso.refl
      ((pathGraph 3).rootDir 0) := fun v _ ↦ ⟨rfl, fun w _ _ ↦ ⟨fun h ↦ h, fun h ↦ h⟩⟩
  exact ⟨htot, (hT.isTotallyCoherent_iff_maximalCoherentSet_eq_univ _).mp htot⟩

/-- Positive witness on `pathGraph 3` rooted at `0` with only `1 → 0` coherent:
`maximalCoherentSet = {0}` and `IsProperlyIncoherent`. -/
theorem pathGraphThree_properlyIncoherent_partial :
    let coh : Fin 3 → Fin 3 → Prop := fun w v ↦ w = 1 ∧ v = 0
    (pathGraph 3).maximalCoherentSet Iso.refl coh 0 = ({0} : Set (Fin 3)) ∧
    (pathGraph 3).IsProperlyIncoherent Iso.refl coh 0 := by
  classical
  intro coh
  have hT : (pathGraph 3).IsTree := isTree_pathGraph.mpr (by decide)
  have hadj01 : (pathGraph 3).Adj 0 1 := by decide
  have hadj12 : (pathGraph 3).Adj 1 2 := by decide
  have hp : (Walk.cons hadj01 (Walk.cons hadj12 .nil)).IsPath := by simp [Walk.isPath_def]
  have hdist12 : (pathGraph 3).dist 1 0 < (pathGraph 3).dist 2 0 := by
    have h2 : (pathGraph 3).dist 2 0 = 2 := by
      rw [dist_comm (u := 2) (v := 0), ← hT.uniquePath_length_eq_dist,
        ← hT.uniquePath_eq_of_isPath hp]; rfl
    rw [dist_comm (u := 1) (v := 0), dist_eq_one_iff_adj.mpr hadj01, h2]; decide
  have h0_coh : (pathGraph 3).IsCoherentFixedVertex ((pathGraph 3).rootDir 0) Iso.refl coh 0 := by
    refine ⟨rfl, fun w hw _ ↦ ⟨fun _ ↦ ?_, fun hdir ↦ ?_⟩⟩
    · fin_cases w <;> first | exact absurd hw (by decide) | exact ⟨rfl, rfl⟩
    · exfalso; rw [rootDir_def, dist_self] at hdir; omega
  have h1_ncoh :
      ¬ (pathGraph 3).IsCoherentFixedVertex ((pathGraph 3).rootDir 0) Iso.refl coh 1 := fun hc ↦
    absurd ((hc.2 2 hadj12 rfl).1 ⟨hadj12.symm, hdist12⟩).1 (by decide)
  have hset : (pathGraph 3).maximalCoherentSet Iso.refl coh 0 = ({0} : Set (Fin 3)) := by
    ext x; rw [hT.mem_maximalCoherentSet_iff, Set.mem_singleton_iff]
    fin_cases x
    · refine ⟨fun _ ↦ rfl, fun _ v hv _ ↦ ?_⟩
      change v ∈ (hT.uniquePath 0 0).support at hv
      rw [hT.uniquePath_self, Walk.support_nil, List.mem_singleton] at hv; rwa [hv]
    · exact ⟨fun h ↦ (h1_ncoh (h 1 (hT.uniquePath 0 1).end_mem_support rfl)).elim,
        fun h ↦ absurd h (by decide)⟩
    · refine ⟨fun h ↦ ?_, fun h ↦ absurd h (by decide)⟩
      have h1mem : (1 : Fin 3) ∈ (hT.uniquePath 0 2).support := by
        rw [← hT.uniquePath_eq_of_isPath hp]; simp
      exact (h1_ncoh (h 1 h1mem rfl)).elim
  refine ⟨hset, fun w hw hor ↦ ?_⟩
  rw [hset] at hw hor; simp only [Set.mem_singleton_iff] at hw hor
  rcases hor with rfl | ⟨u, rfl, hwu⟩
  · exact absurd rfl hw
  · have hw1 : w = 1 := by fin_cases w <;> revert hw hwu <;> decide
    subst hw1; refine ⟨rfl, ⟨2, by simp [hset], hadj12, rfl⟩, fun y hy hwy _ ↦ ?_⟩
    rw [hset, Set.mem_singleton_iff] at hy
    have hy2 : y = 2 := by fin_cases y <;> revert hy hwy <;> decide
    subst hy2
    exact ⟨fun _ hcoh ↦ absurd hcoh.1 (by decide),
      fun hdir _ ↦ absurd (Nat.lt_trans hdir.2 hdist12) (Nat.lt_irrefl _)⟩

/-- Negative witness on `starGraph (0 : Fin 3)` rooted at `0` with only `1 → 0` coherent:
`maximalCoherentSet = ∅` and the structure is not properly incoherent. -/
theorem starGraphThree_not_properlyIncoherent :
    let coh : Fin 3 → Fin 3 → Prop := fun w v ↦ w = 1 ∧ v = 0
    (starGraph (0 : Fin 3)).maximalCoherentSet Iso.refl coh 0 = ∅ ∧
    ¬ (starGraph (0 : Fin 3)).IsProperlyIncoherent Iso.refl coh 0 := by
  classical
  intro coh
  have hT : (starGraph (0 : Fin 3)).IsTree := isTree_starGraph 0
  have hdist : ∀ i : Fin 3, (starGraph (0 : Fin 3)).Adj 0 i →
      (starGraph (0 : Fin 3)).dist 0 0 < (starGraph (0 : Fin 3)).dist i 0 := fun i hi ↦ by
    rw [dist_self, dist_comm (u := i) (v := 0), dist_eq_one_iff_adj.mpr hi]; decide
  have h0_ncoh : ¬ (starGraph (0 : Fin 3)).IsCoherentFixedVertex
      ((starGraph (0 : Fin 3)).rootDir 0) Iso.refl coh 0 := fun hc ↦
    absurd ((hc.2 2 (by decide) rfl).1 ⟨by decide, hdist 2 (by decide)⟩).1 (by decide)
  have hemp := hT.connected.maximalCoherentSet_eq_empty_of_not_isCoherent rfl h0_ncoh
  refine ⟨hemp, (isProperlyIncoherent_iff_of_maximalCoherentSet_eq_empty hemp).mp.mt fun hinc ↦ ?_⟩
  exact (hinc.2.2 1 (by decide) rfl).1 ⟨by decide, hdist 1 (by decide)⟩ ⟨rfl, rfl⟩

/-- Positive and sharpness witnesses for `Equiv.Perm.not_image_ssubset_of_pow_eq_one` on `ℤ`. -/
theorem perm_int_non_nesting_and_zero_sharpness :
    (¬ (Equiv.neg ℤ '' Set.Ici 0 ⊂ Set.Ici 0)) ∧
      ((Equiv.addRight (1 : ℤ)) ^ 0 = 1 ∧ Equiv.addRight (1 : ℤ) '' Set.Ici 0 ⊂ Set.Ici 0) := by
  have hneg : Equiv.neg ℤ ^ 2 = 1 := by ext x; simp [sq]
  refine ⟨(Equiv.Perm.not_image_ssubset_of_pow_eq_one (by decide) hneg (Set.Ici 0)).1,
    pow_zero _, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; change 0 ≤ x + 1; have : (0 : ℤ) ≤ x := hx; omega
  · intro hsub; obtain ⟨x, hx, hx1⟩ := hsub (Set.mem_Ici.mpr le_rfl : (0 : ℤ) ∈ Set.Ici 0)
    change x + 1 = 0 at hx1; have : (0 : ℤ) ≤ x := hx; omega

end Witnesses

end SimpleGraph
