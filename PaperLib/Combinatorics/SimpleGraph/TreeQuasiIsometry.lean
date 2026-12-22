module

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Combinatorics.WeightedGraph.QuasiIsometry

/-!
# Additive Quasi-Isometry Approximation of Trees via Sphere Clustering

This module constructs the canonical sphere-cluster tree associated with a connected simple graph
`G` and basepoint `r` under the Chepoi–Dragan–Newman–Rabinovich–Vaxès (2012) / Kerr (2023) tree
approximation construction, and proves unconditionally under standard Lean axioms that any graph
`(L, C)`-quasi-isometric to a tree admits a `(1, C')`-quasi-isometry to a tree:

1. **Sphere-cluster tree construction (`SimpleGraph.TailCluster`,
   `SimpleGraph.SphereClusterVert`, `SimpleGraph.sphereClusterTree`)**: grouping vertices at each
   layer `k : ℕ` by connected components of `{z | k ≤ G.dist r z}` meeting `{v | G.dist r v = k}`,
   and joining each layer-`(k + 1)` cluster to its parent layer-`k` cluster under inclusion.
2. **Tree structure and distance bounds**: proving `sphereClusterTree` is a tree on connected `G`
   and bounding vertex distances via the sphere-bottleneck constant `R`.
3. **Tree bottleneck lemma (`SimpleGraph.IsNatGraphQuasiIsometry.sphere_bottleneck_le_of_isTree`)**:
   proving that any graph `(L, C)`-quasi-isometric to a tree satisfies a uniform sphere-bottleneck
   bound `R ≤ 6 * L * (L + C) + 3 * C`.
4. **Purely additive tree approximation (`SimpleGraph.exists_one_quasiIsometry_tree_of_isTree`)**:
   both integer-parameter `IsNatGraphQuasiIsometry` and real-parameter `IsGraphQuasiIsometry`
   theorems, plus concrete tree/non-tree benchmarks (`pathGraph 3`, `completeGraph (Fin 3)`).

## Main declarations

* `SimpleGraph.TailCluster`, `SimpleGraph.SphereClusterVert`, `SimpleGraph.sphereClusterTree`,
  `SimpleGraph.sphereClusterMap`, `SimpleGraph.isTree_sphereClusterTree`,
  `SimpleGraph.sphereClusterMap_surjective`, `SimpleGraph.edist_sphereClusterMap_le`.
* `SimpleGraph.Connected.isNatGraphQuasiIsometry_sphereClusterMap_of_bottleneck`.
* `SimpleGraph.IsNatGraphQuasiIsometry.sphere_bottleneck_le_of_isTree`,
  `SimpleGraph.exists_one_quasiIsometry_tree_of_isTree`,
  `SimpleGraph.exists_one_graphQuasiIsometry_tree_of_isTree`.
* `SimpleGraph.not_isTree_completeGraph_fin_three`,
  `SimpleGraph.isNatGraphQuasiIsometry_sphereClusterMap_pathGraph_three`.

## References

* Tung Nguyen, Alex Scott, Paul Seymour, *Asymptotic structure. II. Path-width and additive
  quasi-isometry*, arXiv:2509.09031 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

universe u v

section SphereClusterTree

/-- Connected components of the tail induced subgraph `{z : V | k ≤ G.dist r z}` of `G` relative
to basepoint `r` at depth `k : ℕ`. -/
abbrev TailCluster {V : Type*} (G : SimpleGraph V) (r : V) (k : ℕ) : Type _ :=
  (G.induce {z : V | k ≤ G.dist r z}).ConnectedComponent

/-- Canonical induced inclusion map sending each layer-`(k + 1)` tail cluster into its enclosing
layer-`k` tail cluster. -/
noncomputable def tailClusterStep {V : Type*} (G : SimpleGraph V) (r : V) (k : ℕ) :
    G.TailCluster r (k + 1) → G.TailCluster r k :=
  ConnectedComponent.map
    (SimpleGraph.induceHomOfLE (G := G) (fun _ hz ↦ Nat.le_trans (Nat.le_succ k) hz)).toHom

/-- Evaluation of `tailClusterStep` on a canonical connected-component representative. -/
@[simp]
lemma tailClusterStep_mk {V : Type*} (G : SimpleGraph V) (r : V) (n : ℕ) (u : V)
    (hu : n + 1 ≤ G.dist r u) :
    G.tailClusterStep r n ((G.induce {z : V | n + 1 ≤ G.dist r z}).connectedComponentMk ⟨u, hu⟩) =
      (G.induce {z : V | n ≤ G.dist r z}).connectedComponentMk
        ⟨u, Nat.le_trans (Nat.le_succ n) hu⟩ := by
  rw [tailClusterStep, ConnectedComponent.map_mk]
  rfl

/-- Vertices of the sphere-cluster tree of `G` rooted at `r`: pairs `(k, c)` where `k : ℕ` and `c`
is a layer-`k` tail cluster whose support meets the `k`-sphere `{v : V | G.dist r v = k}`. -/
structure SphereClusterVert {V : Type*} (G : SimpleGraph V) (r : V) : Type _ where
  /-- Layer depth `G.dist r v` of representative vertices `v`. -/
  level : ℕ
  /-- Connected component of `{z : V | level ≤ G.dist r z}` representing this cluster. -/
  comp : G.TailCluster r level
  /-- Witness that the cluster meets the sphere `{v : V | G.dist r v = level}`. -/
  has_sphere : ∃ v : V, ∃ hv : G.dist r v = level,
    (G.induce {z : V | level ≤ G.dist r z}).connectedComponentMk ⟨v, hv.ge⟩ = comp

private lemma sphereClusterVert_ext {V : Type*} {G : SimpleGraph V} {r : V}
    {x y : G.SphereClusterVert r} (hl : x.level = y.level)
    (hc : HEq x.comp y.comp) : x = y := by
  rcases x with ⟨k₁, c₁, h₁⟩
  rcases y with ⟨k₂, c₂, h₂⟩
  dsimp at hl hc
  subst hl
  cases hc
  rfl

/-- Adjacency predicate from a parent vertex `x : SphereClusterVert` to child `y`: `y.level` is
`x.level + 1` and `tailClusterStep G r x.level` sends `y.comp` to `x.comp`. -/
def IsClusterParent {V : Type*} (G : SimpleGraph V) (r : V)
    (x y : G.SphereClusterVert r) : Prop :=
  ∃ h : x.level + 1 = y.level,
    G.tailClusterStep r x.level (cast (congrArg (G.TailCluster r) h.symm) y.comp) = x.comp

/-- Simplification of `IsClusterParent` between explicit levels `k` and `k + 1`. -/
@[simp]
lemma isClusterParent_iff {V : Type*} {G : SimpleGraph V} {r : V}
    {k : ℕ} (c₁ : G.TailCluster r k) (c₂ : G.TailCluster r (k + 1)) (h₁ h₂) :
    IsClusterParent G r ⟨k, c₁, h₁⟩ ⟨k + 1, c₂, h₂⟩ ↔ G.tailClusterStep r k c₂ = c₁ := by
  refine ⟨fun ⟨_, hc⟩ ↦ hc, fun hc ↦ ⟨rfl, hc⟩⟩

/-- The sphere-cluster graph of `G` rooted at `r`: edges connect each layer-`(k + 1)` sphere
cluster to its unique parent layer-`k` sphere cluster under inclusion. -/
noncomputable def sphereClusterTree {V : Type*} (G : SimpleGraph V) (r : V) :
    SimpleGraph (G.SphereClusterVert r) where
  Adj x y := IsClusterParent G r x y ∨ IsClusterParent G r y x
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> omega⟩

/-- Adjacency in `G.sphereClusterTree r` holds iff one endpoint is the cluster parent of the
other. -/
@[simp]
lemma sphereClusterTree_adj_iff {V : Type*} {G : SimpleGraph V} {r : V}
    (x y : G.SphereClusterVert r) :
    (G.sphereClusterTree r).Adj x y ↔ IsClusterParent G r x y ∨ IsClusterParent G r y x :=
  Iff.rfl

private lemma isClusterParent_adj_step {V : Type*} {G : SimpleGraph V} {r : V}
    {k : ℕ} (c₁ : G.TailCluster r k) (c₂ : G.TailCluster r (k + 1)) (h₁ h₂) :
    (G.sphereClusterTree r).Adj ⟨k, c₁, h₁⟩ ⟨k + 1, c₂, h₂⟩ ↔ G.tailClusterStep r k c₂ = c₁ := by
  rw [sphereClusterTree_adj_iff, isClusterParent_iff]
  refine ⟨fun h ↦ h.elim id (fun ⟨h', _⟩ ↦ ?_), Or.inl⟩
  dsimp at h'; omega

/-- Canonical map sending a vertex `v : V` to its sphere-cluster at depth `G.dist r v`. -/
noncomputable def sphereClusterMap {V : Type*} (G : SimpleGraph V) (r v : V) :
    G.SphereClusterVert r :=
  ⟨G.dist r v, (G.induce {z : V | G.dist r v ≤ G.dist r z}).connectedComponentMk
    ⟨v, by simp⟩, v, rfl, rfl⟩

/-- The level of `G.sphereClusterMap r v` equals `G.dist r v`. -/
@[simp]
lemma sphereClusterMap_level {V : Type*} (G : SimpleGraph V) (r v : V) :
    (G.sphereClusterMap r v).level = G.dist r v := by rfl

/-- The tail cluster component of `G.sphereClusterMap r v` is canonically heterogeneous-equal to the
connected component of `v` in `{z : V | G.dist r v ≤ G.dist r z}`. -/
lemma sphereClusterMap_comp_heq {V : Type*} (G : SimpleGraph V) (r v : V) :
    HEq (G.sphereClusterMap r v).comp
      ((G.induce {z : V | G.dist r v ≤ G.dist r z}).connectedComponentMk ⟨v, by simp⟩) := by
  rfl

private lemma dist_penultimate_eq {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (r v : V) (hv : r ≠ v) :
    ∃ u : V, G.Adj u v ∧ G.dist r u + 1 = G.dist r v := by
  obtain ⟨p, hlen⟩ := hconn.exists_walk_length_eq_dist r v
  have hpos : 0 < G.dist r v := hconn.pos_dist_of_ne hv
  have hlen_pos : 0 < p.length := hlen ▸ hpos
  have hp_nil : ¬p.Nil := (Walk.not_nil_iff_lt_length).mpr hlen_pos
  have hadj : G.Adj p.penultimate v := p.adj_penultimate hp_nil
  have hdrop_len : p.dropLast.length + 1 = p.length := by
    have := Walk.length_dropLast p; omega
  have hle : G.dist r p.penultimate ≤ p.dropLast.length := G.dist_le p.dropLast
  have htri : G.dist r v ≤ G.dist r p.penultimate + 1 := by
    calc G.dist r v ≤ G.dist r p.penultimate + G.dist p.penultimate v :=
          hconn.dist_triangle
      _ = G.dist r p.penultimate + 1 := by rw [dist_eq_one_iff_adj.mpr hadj]
  exact ⟨p.penultimate, hadj, by omega⟩

private lemma tailClusterStep_has_sphere {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (r : V) {k : ℕ} (c : G.TailCluster r (k + 1))
    (hc : ∃ v : V, ∃ hv : G.dist r v = k + 1,
      (G.induce {z : V | k + 1 ≤ G.dist r z}).connectedComponentMk ⟨v, hv.ge⟩ = c) :
    ∃ u : V, ∃ hu : G.dist r u = k,
      (G.induce {z : V | k ≤ G.dist r z}).connectedComponentMk ⟨u, hu.ge⟩ =
        tailClusterStep G r k c := by
  obtain ⟨v, hv, rfl⟩ := hc
  have hne : r ≠ v := by rintro rfl; simp at hv
  obtain ⟨u, huv, hdu⟩ := dist_penultimate_eq hconn r v hne
  have hu : G.dist r u = k := by omega
  refine ⟨u, hu, ?_⟩
  rw [tailClusterStep, ConnectedComponent.map_mk, ConnectedComponent.eq]
  exact SimpleGraph.Adj.reachable (show (G.induce {z : V | k ≤ G.dist r z}).Adj
    ⟨u, hu.ge⟩ ⟨v, Nat.le_trans (Nat.le_succ k) hv.ge⟩ from huv)

private noncomputable def clusterParent {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (r : V) (x : G.SphereClusterVert r) : G.SphereClusterVert r :=
  match x with
  | ⟨0, _, _⟩ => x
  | ⟨k + 1, c, hc⟩ => ⟨k, tailClusterStep G r k c, tailClusterStep_has_sphere hconn r c hc⟩

private lemma clusterParent_adj {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (r : V) {x : G.SphereClusterVert r} (hx0 : 0 < x.level) :
    (G.sphereClusterTree r).Adj (clusterParent hconn r x) x := by
  rcases x with ⟨k, c, h⟩
  dsimp at hx0
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hx0
  change (G.sphereClusterTree r).Adj ⟨m, tailClusterStep G r m c, _⟩ ⟨m + 1, c, h⟩
  rw [isClusterParent_adj_step]

private lemma clusterParent_level {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (r : V) {x : G.SphereClusterVert r} (hx0 : 0 < x.level) :
    (clusterParent hconn r x).level + 1 = x.level := by
  rcases x with ⟨k, c, h⟩
  dsimp at hx0
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hx0
  rfl

private lemma isClusterParent_unique {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (r : V) {x y : G.SphereClusterVert r} (hxy : IsClusterParent G r x y) :
    x = clusterParent hconn r y := by
  rcases x with ⟨k₁, c₁, h₁⟩
  rcases y with ⟨k₂, c₂, h₂⟩
  rcases hxy with ⟨hlevel, hc⟩
  dsimp at hlevel hc
  subst hlevel
  change SphereClusterVert.mk k₁ c₁ h₁ = ⟨k₁, tailClusterStep G r k₁ c₂, _⟩
  exact sphereClusterVert_ext rfl (heq_of_eq hc.symm)

private def walkInduceZero {V : Type*} {G : SimpleGraph V} (r : V) :
    ∀ {a b : V}, G.Walk a b →
      (G.induce {z : V | 0 ≤ G.dist r z}).Walk ⟨a, Nat.zero_le _⟩ ⟨b, Nat.zero_le _⟩
  | _, _, .nil => .nil
  | _, _, .cons hadj q =>
    @Walk.cons _ (G.induce {z : V | 0 ≤ G.dist r z}) ⟨_, Nat.zero_le _⟩ ⟨_, Nat.zero_le _⟩
      ⟨_, Nat.zero_le _⟩ hadj (walkInduceZero r q)

private lemma tailCluster_zero_subsingleton {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (r : V) : Subsingleton (G.TailCluster r 0) := by
  refine ⟨fun c₁ c₂ ↦ ?_⟩
  obtain ⟨⟨u, _⟩, rfl⟩ := Quot.exists_rep c₁
  obtain ⟨⟨v, _⟩, rfl⟩ := Quot.exists_rep c₂
  change (G.induce {z : V | 0 ≤ G.dist r z}).connectedComponentMk _ =
    (G.induce {z : V | 0 ≤ G.dist r z}).connectedComponentMk _
  rw [ConnectedComponent.eq]
  obtain ⟨p⟩ := hconn u v
  exact ⟨walkInduceZero r p⟩

private lemma sphereClusterVert_level_zero_eq {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (r : V) {x y : G.SphereClusterVert r} (hx : x.level = 0) (hy : y.level = 0) : x = y := by
  have hsub := tailCluster_zero_subsingleton hconn r
  refine sphereClusterVert_ext (hx.trans hy.symm) ?_
  rcases x with ⟨k₁, c₁, _⟩
  rcases y with ⟨k₂, c₂, _⟩
  dsimp at hx hy
  subst hx; subst hy
  exact heq_of_eq (hsub.elim c₁ c₂)

private lemma walk_to_root {V : Type*} {G : SimpleGraph V} (hconn : G.Connected) (r : V)
    (x : G.SphereClusterVert r) :
    ∃ p : (G.sphereClusterTree r).Walk x (G.sphereClusterMap r r), p.length = x.level := by
  suffices h : ∀ (n : ℕ) (x : G.SphereClusterVert r), x.level = n →
      ∃ p : (G.sphereClusterTree r).Walk x (G.sphereClusterMap r r), p.length = n from
    h x.level x rfl
  intro n
  induction n with
  | zero =>
    intro x hx
    have hrx : x = G.sphereClusterMap r r :=
      sphereClusterVert_level_zero_eq hconn r hx (by simp [sphereClusterMap])
    subst hrx
    exact ⟨Walk.nil, rfl⟩
  | succ m ih =>
    intro x hx
    have hxpos : 0 < x.level := by omega
    have hpar_lvl : (clusterParent hconn r x).level = m := by
      have := clusterParent_level hconn r hxpos; omega
    obtain ⟨q, hqlen⟩ := ih (clusterParent hconn r x) hpar_lvl
    have hadj : (G.sphereClusterTree r).Adj x (clusterParent hconn r x) :=
      (clusterParent_adj hconn r hxpos).symm
    exact ⟨Walk.cons hadj q, by simp [hqlen]⟩

private lemma exists_max_level_on_list {V : Type*} {G : SimpleGraph V} {r : V} :
    ∀ (L : List (G.SphereClusterVert r)), L ≠ [] →
      ∃ u ∈ L, ∀ z ∈ L, z.level ≤ u.level
  | [], h => absurd rfl h
  | [x], _ => ⟨x, List.mem_cons_self, fun z hz ↦ by
      rw [List.mem_singleton] at hz; subst hz; rfl⟩
  | x :: y :: xs, _ => by
    obtain ⟨u, hu_mem, hu_max⟩ := exists_max_level_on_list (y :: xs) (by simp)
    by_cases hxy : x.level ≤ u.level
    · refine ⟨u, List.mem_cons_of_mem x hu_mem, fun z hz ↦ ?_⟩
      rcases List.mem_cons.mp hz with rfl | hzm
      · exact hxy
      · exact hu_max z hzm
    · refine ⟨x, List.mem_cons_self, fun z hz ↦ ?_⟩
      rcases List.mem_cons.mp hz with rfl | hzm
      · rfl
      · exact (hu_max z hzm).trans (Nat.le_of_not_le hxy)

/-- A graph whose non-root vertices each have a unique lower-level neighbor is acyclic. -/
private lemma isAcyclic_of_unique_parent {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (r : V) : (G.sphereClusterTree r).IsAcyclic := by
  classical
  rw [isAcyclic_iff_forall_not_isCycle]
  intro v c hc
  obtain ⟨u, hu_mem, hu_max⟩ := exists_max_level_on_list c.support (Walk.support_ne_nil c)
  let w' := c.rotate u hu_mem
  have hw' : w'.IsCycle := hc.rotate hu_mem
  have hu_max' : ∀ z ∈ w'.support, z.level ≤ u.level :=
    fun z hz ↦ hu_max z ((c.mem_support_rotate_iff u hu_mem).mp hz)
  have hlen3 : 3 ≤ w'.length := hw'.three_le_length
  have hsnd_adj : (G.sphereClusterTree r).Adj u w'.snd :=
    w'.adj_snd (Walk.not_nil_iff_lt_length.mpr (by omega))
  have hpen_adj : (G.sphereClusterTree r).Adj w'.penultimate u :=
    w'.adj_penultimate (Walk.not_nil_iff_lt_length.mpr (by omega))
  have hsnd_mem : w'.snd ∈ w'.support := w'.getVert_mem_support 1
  have hpen_mem : w'.penultimate ∈ w'.support := w'.getVert_mem_support (w'.length - 1)
  have hsnd_par : IsClusterParent G r w'.snd u := by
    rcases (sphereClusterTree_adj_iff u w'.snd).mp hsnd_adj with h1 | h2
    · have hle := hu_max' w'.snd hsnd_mem; have := h1.1; omega
    · exact h2
  have hpen_par : IsClusterParent G r w'.penultimate u := by
    rcases (sphereClusterTree_adj_iff w'.penultimate u).mp hpen_adj with h1 | h2
    · exact h1
    · have hle := hu_max' w'.penultimate hpen_mem; have := h2.1; omega
  have heq_sp : w'.snd = w'.penultimate :=
    (isClusterParent_unique hconn r hsnd_par).trans
      (isClusterParent_unique hconn r hpen_par).symm
  have hw'_tail : w'.support.tail.Nodup := hw'.support_nodup
  have htail_len : w'.support.tail.length = w'.length := by
    rw [List.length_tail, Walk.length_support]; simp
  have hsupp : ∀ {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ w'.length),
      w'.support.tail[i - 1]'(by omega) = w'.getVert i := by
    intro i hi1 hi2
    have hget := w'.support_getElem_eq_getVert (n := i) (by rw [Walk.length_support]; omega)
    rw [List.getElem_tail]
    have hidx : i - 1 + 1 = i := Nat.sub_add_cancel hi1
    simpa [hidx] using hget
  have h1 := hsupp (i := 1) (by omega) (by omega)
  have h2 := hsupp (i := w'.length - 1) (by omega) (by omega)
  have h0_lt : 0 < w'.support.tail.length := by omega
  have hm_lt : w'.length - 2 < w'.support.tail.length := by omega
  have heq_elem : w'.support.tail[0]'h0_lt = w'.support.tail[w'.length - 2]'hm_lt := by
    calc w'.support.tail[0]'h0_lt = w'.getVert 1 := h1
      _ = w'.getVert (w'.length - 1) := heq_sp
      _ = w'.support.tail[w'.length - 2]'hm_lt := by
        simpa [show (w'.length - 1) - 1 = w'.length - 2 by omega] using h2.symm
  have hinj := List.nodup_iff_injective_getElem.mp hw'_tail
    (a₁ := ⟨0, h0_lt⟩) (a₂ := ⟨w'.length - 2, hm_lt⟩) heq_elem
  have h0 : 0 = w'.length - 2 := Fin.mk.inj hinj
  omega

/-- On any connected simple graph `G`, `G.sphereClusterTree r` is a tree. -/
theorem isTree_sphereClusterTree {V : Type*} {G : SimpleGraph V} (hconn : G.Connected) (r : V) :
    (G.sphereClusterTree r).IsTree := by
  have hpre : (G.sphereClusterTree r).Preconnected := fun x y ↦ by
    obtain ⟨px, _⟩ := walk_to_root hconn r x
    obtain ⟨py, _⟩ := walk_to_root hconn r y
    exact ⟨px.append py.reverse⟩
  have hne : Nonempty (G.SphereClusterVert r) := ⟨G.sphereClusterMap r r⟩
  exact ⟨⟨hpre⟩, isAcyclic_of_unique_parent hconn r⟩

/-- The canonical projection `G.sphereClusterMap r` is surjective onto `G.SphereClusterVert r`. -/
theorem sphereClusterMap_surjective {V : Type*} (G : SimpleGraph V) (r : V) :
    Function.Surjective (G.sphereClusterMap r) := by
  rintro ⟨k, c, v, hv, hc⟩
  exact ⟨v, sphereClusterVert_ext hv (by subst hv; exact heq_of_eq hc)⟩

private lemma tailCluster_congrArg_eq {V : Type*} {G : SimpleGraph V} (r : V) {a b : ℕ}
    (h : a = b) (x : V) (hx : a ≤ G.dist r x) :
    cast (congrArg (G.TailCluster r) h)
        ((G.induce {z : V | a ≤ G.dist r z}).connectedComponentMk ⟨x, hx⟩) =
      (G.induce {z : V | b ≤ G.dist r z}).connectedComponentMk ⟨x, h ▸ hx⟩ := by
  subst h; rfl

private lemma heq_cast_of_eq {α β : Sort u} (h : α = β) (a : α) (b : β)
    (heq_val : a = cast h.symm b) : HEq a b := by
  subst h
  simpa using heq_val

private lemma sphereClusterMap_eq_of_adj_dist_eq {V : Type*} {G : SimpleGraph V} (r : V)
    {u v : V} (hadj : G.Adj u v) (heq : G.dist r v = G.dist r u) :
    G.sphereClusterMap r u = G.sphereClusterMap r v := by
  refine sphereClusterVert_ext heq.symm ?_
  refine heq_cast_of_eq (congrArg (G.TailCluster r) heq.symm) _ _ ?_
  change (G.sphereClusterMap r u).comp =
    cast (congrArg (G.TailCluster r) heq) (G.sphereClusterMap r v).comp
  dsimp [sphereClusterMap]
  rw [tailCluster_congrArg_eq r heq v (by simp), ConnectedComponent.eq]
  exact SimpleGraph.Adj.reachable
    (show (G.induce {z : V | G.dist r u ≤ G.dist r z}).Adj ⟨u, by simp⟩
      ⟨v, show G.dist r u ≤ G.dist r v from heq.ge⟩ from hadj)

private lemma adj_sphereClusterMap_of_adj_dist_succ {V : Type*} {G : SimpleGraph V} (r : V)
    {u v : V} (hadj : G.Adj u v) (hplus : G.dist r v = G.dist r u + 1) :
    (G.sphereClusterTree r).Adj (G.sphereClusterMap r u) (G.sphereClusterMap r v) := by
  rw [sphereClusterTree_adj_iff]
  left
  refine ⟨hplus.symm, ?_⟩
  change G.tailClusterStep r (G.dist r u)
    (cast (congrArg (G.TailCluster r) hplus)
      ((G.induce {z : V | G.dist r v ≤ G.dist r z}).connectedComponentMk ⟨v, by simp⟩)) =
    (G.induce {z : V | G.dist r u ≤ G.dist r z}).connectedComponentMk ⟨u, by simp⟩
  rw [tailCluster_congrArg_eq r hplus v (by simp), tailClusterStep, ConnectedComponent.map_mk,
    ConnectedComponent.eq]
  exact SimpleGraph.Adj.reachable
    (show (G.induce {z : V | G.dist r u ≤ G.dist r z}).Adj
      ⟨v, Nat.le_trans (Nat.le_succ _) hplus.ge⟩ ⟨u, by simp⟩ from hadj.symm)

/-- Along any edge `G.Adj u v`, `G.sphereClusterMap r` maps `u` and `v` to equal or adjacent
vertices of `G.sphereClusterTree r`. -/
private lemma adj_or_eq_sphereClusterMap_of_adj {V : Type*} {G : SimpleGraph V} (r : V)
    {u v : V} (hadj : G.Adj u v) :
    G.sphereClusterMap r u = G.sphereClusterMap r v ∨
      (G.sphereClusterTree r).Adj (G.sphereClusterMap r u) (G.sphereClusterMap r v) := by
  rcases hadj.diff_dist_adj (u := r) with heq | hplus | _
  · exact Or.inl (sphereClusterMap_eq_of_adj_dist_eq r hadj heq)
  · exact Or.inr (adj_sphereClusterMap_of_adj_dist_succ r hadj hplus)
  · rcases hadj.symm.diff_dist_adj (u := r) with heq' | hplus' | _
    · exact Or.inl (sphereClusterMap_eq_of_adj_dist_eq r hadj.symm heq').symm
    · exact Or.inr (adj_sphereClusterMap_of_adj_dist_succ r hadj.symm hplus').symm
    · have h0u : G.dist r u = 0 := by omega
      have h0v : G.dist r v = 0 := by omega
      exact Or.inl (sphereClusterMap_eq_of_adj_dist_eq r hadj (h0v.trans h0u.symm))

/-- The sphere-cluster projection is `1`-Lipschitz in extended graph distance. -/
theorem edist_sphereClusterMap_le {V : Type*} (G : SimpleGraph V) (r u v : V) :
    (G.sphereClusterTree r).edist (G.sphereClusterMap r u) (G.sphereClusterMap r v) ≤
      G.edist u v := by
  by_cases hr : G.Reachable u v
  · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
    have hwalk : ∀ {a b : V} (q : G.Walk a b),
        (G.sphereClusterTree r).edist (G.sphereClusterMap r a) (G.sphereClusterMap r b) ≤
          q.length := by
      intro a b q
      induction q with
      | nil => simp
      | @cons a b c hadj q ih =>
        have hstep : (G.sphereClusterTree r).edist (G.sphereClusterMap r a)
            (G.sphereClusterMap r b) ≤ 1 := by
          rcases adj_or_eq_sphereClusterMap_of_adj r hadj with heq | hadj'
          · rw [heq]; simp
          · exact SimpleGraph.edist_le hadj'.toWalk
        calc (G.sphereClusterTree r).edist (G.sphereClusterMap r a) (G.sphereClusterMap r c)
            ≤ (G.sphereClusterTree r).edist (G.sphereClusterMap r a) (G.sphereClusterMap r b) +
              (G.sphereClusterTree r).edist (G.sphereClusterMap r b) (G.sphereClusterMap r c) :=
                SimpleGraph.edist_triangle
          _ ≤ 1 + (q.length : ℕ∞) := add_le_add hstep ih
          _ = ((q.length + 1 : ℕ) : ℕ∞) := by simp [add_comm]
    calc (G.sphereClusterTree r).edist (G.sphereClusterMap r u) (G.sphereClusterMap r v)
        ≤ p.length := hwalk p
      _ = G.dist u v := by rw [hp]
      _ = G.edist u v := hr.coe_dist_eq_edist
  · rw [edist_eq_top_of_not_reachable hr]
    exact le_top

private noncomputable def tailLiftSteps {V : Type*} (G : SimpleGraph V) (r : V) (m : ℕ) :
    ∀ k : ℕ, G.TailCluster r (m + k) → G.TailCluster r m
  | 0, c => c
  | k + 1, c => tailLiftSteps G r m k (G.tailClusterStep r (m + k) c)

private lemma tailLiftSteps_cast {V : Type*} (G : SimpleGraph V) (r : V) (m : ℕ)
    {a b : ℕ} (hab : a = b) (c : G.TailCluster r (m + a)) :
    tailLiftSteps G r m b (cast (congrArg (fun k ↦ G.TailCluster r (m + k)) hab) c) =
      tailLiftSteps G r m a c := by
  subst hab; rfl

private lemma cast_tailCluster_shift {V : Type*} (G : SimpleGraph V) (r : V) (m : ℕ)
    {a b : ℕ} (hab : a = b) (x : G.TailCluster r (m + a)) :
    cast (congrArg (G.TailCluster r) (congrArg (m + ·) hab)) x =
      cast (congrArg (fun t ↦ G.TailCluster r (m + t)) hab) x := by
  subst hab; rfl

private noncomputable def tailLift {V : Type*} (G : SimpleGraph V) (r : V) (m : ℕ)
    (x : G.SphereClusterVert r) (hm : m ≤ x.level) : G.TailCluster r m :=
  tailLiftSteps G r m (x.level - m)
    (cast (congrArg (G.TailCluster r) (Nat.add_sub_of_le hm).symm) x.comp)

private lemma tailClusterStep_cast_comm {V : Type*} (G : SimpleGraph V) (r : V) {a b : ℕ}
    (h : a = b) (c : G.TailCluster r (a + 1)) :
    G.tailClusterStep r b (cast (congrArg (G.TailCluster r) (congrArg (· + 1) h)) c) =
      cast (congrArg (G.TailCluster r) h) (G.tailClusterStep r a c) := by
  subst h; rfl

private lemma cast_congrArg_trans {α : Sort*} (F : α → Type*) {a b c : α}
    (h1 : a = b) (h2 : b = c) (h3 : a = c) (x : F a) :
    cast (congrArg F h3) x = cast (congrArg F h2) (cast (congrArg F h1) x) := by
  subst h1; subst h2; rfl

private lemma tailLift_eq_of_isClusterParent {V : Type*} (G : SimpleGraph V) (r : V) (m : ℕ)
    {x y : G.SphereClusterVert r} (hxy : IsClusterParent G r x y) (hx : m ≤ x.level) :
    tailLift G r m y (le_trans hx (by have := hxy.1; omega)) = tailLift G r m x hx := by
  rcases x with ⟨k₁, c₁, h₁⟩
  rcases y with ⟨k₂, c₂, h₂⟩
  rcases hxy with ⟨hlevel, hstep⟩
  dsimp at hx hlevel hstep
  subst hlevel
  have h1 : m + (k₁ - m) = k₁ := Nat.add_sub_of_le hx
  have hsub : k₁ + 1 - m = (k₁ - m) + 1 := by omega
  have hstep' : G.tailClusterStep r k₁ c₂ = c₁ := hstep
  unfold tailLift
  dsimp only
  have hcast :
      cast (congrArg (G.TailCluster r) (Nat.add_sub_of_le (by omega : m ≤ k₁ + 1)).symm) c₂ =
        cast (congrArg (fun t ↦ G.TailCluster r (m + t)) hsub.symm)
          (cast (congrArg (G.TailCluster r) (congrArg (· + 1) h1).symm) c₂) :=
    (cast_congrArg_trans (G.TailCluster r) (congrArg (· + 1) h1).symm
      (congrArg (m + ·) hsub.symm) (Nat.add_sub_of_le (by omega : m ≤ k₁ + 1)).symm c₂).trans
      (cast_tailCluster_shift G r m hsub.symm _)
  rw [hcast, tailLiftSteps_cast G r m hsub.symm, tailLiftSteps,
    tailClusterStep_cast_comm G r h1.symm c₂, hstep']

private lemma tailLift_eq_of_walk {V : Type*} (G : SimpleGraph V) (r : V) (m : ℕ) :
    ∀ {x y : G.SphereClusterVert r} (q : (G.sphereClusterTree r).Walk x y),
      (∀ z ∈ q.support, m ≤ z.level) →
      (hx : m ≤ x.level) → (hy : m ≤ y.level) →
      tailLift G r m x hx = tailLift G r m y hy
  | x, _, .nil, _, hx, hy => rfl
  | x, z, .cons (v := y) hadj q, hsupp, hx, hz => by
    have hy : m ≤ y.level := hsupp y (by simp)
    have hq_supp : ∀ w ∈ q.support, m ≤ w.level := fun w hw ↦ hsupp w (by simp [hw])
    have ih := tailLift_eq_of_walk G r m q hq_supp hy hz
    have hstep : tailLift G r m x hx = tailLift G r m y hy := by
      rcases (sphereClusterTree_adj_iff x y).mp hadj with hxy | hyx
      · exact (tailLift_eq_of_isClusterParent G r m hxy hx).symm
      · exact tailLift_eq_of_isClusterParent G r m hyx hy
    exact hstep.trans ih

private lemma tailClusterStep_mk_add {V : Type*} (G : SimpleGraph V) (r : V) (n : ℕ)
    (u : V) (hu : n ≤ G.dist r u) {m k : ℕ} (hn : n = m + (k + 1)) :
    G.tailClusterStep r (m + k) (cast (congrArg (G.TailCluster r) hn)
      ((G.induce {z : V | n ≤ G.dist r z}).connectedComponentMk ⟨u, hu⟩)) =
      (G.induce {z : V | m + k ≤ G.dist r z}).connectedComponentMk
        ⟨u, Nat.le_trans (by omega) hu⟩ := by
  subst hn
  exact tailClusterStep_mk G r (m + k) u hu

private lemma tailLiftSteps_mk {V : Type*} (G : SimpleGraph V) (r : V) (m : ℕ) :
    ∀ (k : ℕ) (u : V) (hu : m + k ≤ G.dist r u),
      tailLiftSteps G r m k
          ((G.induce {z : V | m + k ≤ G.dist r z}).connectedComponentMk ⟨u, hu⟩) =
        (G.induce {z : V | m ≤ G.dist r z}).connectedComponentMk
          ⟨u, Nat.le_trans (Nat.le_add_right m k) hu⟩
  | 0, _, _ => rfl
  | k + 1, u, hu => by
    rw [tailLiftSteps]
    have hstep := tailClusterStep_mk_add G r (m + (k + 1)) u hu rfl
    rw [cast_eq] at hstep
    rw [hstep]
    exact tailLiftSteps_mk G r m k u (Nat.le_trans (by omega) hu)

private lemma tailLift_sphereClusterMap {V : Type*} (G : SimpleGraph V) (r : V) (m : ℕ) (u : V)
    (hmu : m ≤ G.dist r u) :
    tailLift G r m (G.sphereClusterMap r u) hmu =
      (G.induce {z : V | m ≤ G.dist r z}).connectedComponentMk ⟨u, hmu⟩ := by
  unfold tailLift sphereClusterMap
  dsimp only
  have hk : m + (G.dist r u - m) = G.dist r u := Nat.add_sub_of_le hmu
  rw [tailCluster_congrArg_eq r hk.symm u (by simp)]
  exact tailLiftSteps_mk G r m (G.dist r u - m) u (by omega)

private lemma exists_min_level_on_list {V : Type*} {G : SimpleGraph V} {r : V} :
    ∀ (L : List (G.SphereClusterVert r)), L ≠ [] →
      ∃ u ∈ L, ∀ z ∈ L, u.level ≤ z.level
  | [], h => absurd rfl h
  | [x], _ => ⟨x, List.mem_cons_self, fun z hz ↦ by
      rw [List.mem_singleton] at hz; subst hz; rfl⟩
  | x :: y :: xs, _ => by
    obtain ⟨u, hu_mem, hu_min⟩ := exists_min_level_on_list (y :: xs) (by simp)
    by_cases hxu : x.level ≤ u.level
    · refine ⟨x, List.mem_cons_self, fun z hz ↦ ?_⟩
      rcases List.mem_cons.mp hz with rfl | hzm
      · rfl
      · exact hxu.trans (hu_min z hzm)
    · refine ⟨u, List.mem_cons_of_mem x hu_mem, fun z hz ↦ ?_⟩
      rcases List.mem_cons.mp hz with rfl | hzm
      · exact Nat.le_of_not_le hxu
      · exact hu_min z hzm

private lemma level_sub_le_walk_length {V : Type*} {G : SimpleGraph V} {r : V} :
    ∀ {x y : G.SphereClusterVert r} (q : (G.sphereClusterTree r).Walk x y),
      x.level - y.level ≤ q.length
  | _, _, .nil => by simp
  | x, z, .cons (v := y) hadj q => by
    have ih := level_sub_le_walk_length q
    rcases (sphereClusterTree_adj_iff x y).mp hadj with ⟨hxy, _⟩ | ⟨hyx, _⟩
    · simp only [Walk.length_cons]; omega
    · simp only [Walk.length_cons]; omega

private lemma walk_getVert_reachable {V : Type*} {G : SimpleGraph V} :
    ∀ (n : ℕ) {x y : V} (w : G.Walk x y), G.Reachable x (w.getVert n)
  | 0, _, _, _ => by simp
  | n + 1, _, _, .nil => by simp
  | n + 1, _, _, .cons hadj w' => hadj.reachable.trans (walk_getVert_reachable n w')

private lemma dist_getVert_le {V : Type*} {G : SimpleGraph V} :
    ∀ (n : ℕ) {x y : V} (w : G.Walk x y), n ≤ w.length → G.dist x (w.getVert n) ≤ n
  | 0, _, _, _, _ => by simp
  | n + 1, _, _, .nil, hn => by simp at hn
  | n + 1, x, _, .cons (v := u) hadj w', hn => by
    have hn' : n ≤ w'.length := by simp at hn; omega
    have htri : G.dist x (w'.getVert n) ≤ G.dist x u + G.dist u (w'.getVert n) :=
      hadj.reachable.dist_triangle_left (w'.getVert n)
    have h1 : G.dist x u ≤ 1 := G.dist_le hadj.toWalk
    have h2 : G.dist u (w'.getVert n) ≤ n := dist_getVert_le n w' hn'
    have hget : (Walk.cons hadj w').getVert (n + 1) = w'.getVert n := rfl
    rw [hget]
    omega

private lemma dist_getVert_to_end_le {V : Type*} {G : SimpleGraph V} :
    ∀ (n : ℕ) {x y : V} (w : G.Walk x y), n ≤ w.length → G.dist (w.getVert n) y ≤ w.length - n
  | 0, _, _, w, _ => by simp [G.dist_le w]
  | n + 1, _, _, .nil, hn => by simp at hn
  | n + 1, _, y, .cons hadj w', hn => by
    have hn' : n ≤ w'.length := by simp at hn; omega
    have ih := dist_getVert_to_end_le n w' hn'
    have hget : (Walk.cons hadj w').getVert (n + 1) = w'.getVert n := rfl
    have hlen : (Walk.cons hadj w').length = w'.length + 1 := rfl
    rw [hget, hlen]
    omega

private lemma dist_getVert_eq_of_length_eq_dist {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (hp : p.length = G.dist a b) {j : ℕ} (hj : j ≤ p.length) :
    G.dist a (p.getVert j) = j := by
  have h1 : G.dist a (p.getVert j) ≤ j := dist_getVert_le j p hj
  have h2 : G.dist (p.getVert j) b ≤ p.length - j := dist_getVert_to_end_le j p hj
  have hr1 : G.Reachable a (p.getVert j) := walk_getVert_reachable j p
  have htri : G.dist a b ≤ G.dist a (p.getVert j) + G.dist (p.getVert j) b :=
    hr1.dist_triangle_left b
  omega

private lemma reachable_induce_getVert_of_length_eq_dist {V : Type*} {G : SimpleGraph V} {r u : V}
    (p : G.Walk r u) (hp : p.length = G.dist r u) {m : ℕ} (hm : m ≤ p.length) :
    (G.induce {z : V | m ≤ G.dist r z}).Reachable
      ⟨p.getVert m, (dist_getVert_eq_of_length_eq_dist p hp hm).ge⟩
      ⟨u, show m ≤ G.dist r u from hp ▸ hm⟩ := by
  have hstep : ∀ (k : ℕ) (hk : k ≤ p.length - m),
      (G.induce {z : V | m ≤ G.dist r z}).Reachable
        ⟨p.getVert m, (dist_getVert_eq_of_length_eq_dist p hp hm).ge⟩
        ⟨p.getVert (m + k), show m ≤ G.dist r (p.getVert (m + k)) by
          rw [dist_getVert_eq_of_length_eq_dist p hp (by omega)]
          exact Nat.le_add_right m k⟩ := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk' : m + k < p.length := by omega
      refine (ih (by omega)).trans ?_
      exact SimpleGraph.Adj.reachable
        (show (G.induce {z : V | m ≤ G.dist r z}).Adj _ _ from p.adj_getVert_succ hk')
  have h := hstep (p.length - m) le_rfl
  have hu : p.getVert (m + (p.length - m)) = u := by
    rw [Nat.add_sub_of_le hm, Walk.getVert_length]
  have hsub :
      (⟨p.getVert (m + (p.length - m)),
        show m ≤ G.dist r (p.getVert (m + (p.length - m))) by
          rw [dist_getVert_eq_of_length_eq_dist p hp (by rw [Nat.add_sub_of_le hm])]
          exact Nat.le_add_right m (p.length - m)⟩ : {z : V | m ≤ G.dist r z}) =
      ⟨u, show m ≤ G.dist r u from hp ▸ hm⟩ := Subtype.ext hu
  rwa [hsub] at h

private lemma induce_reachable_of_eq {V : Type*} {G : SimpleGraph V} {r : V} {m d : ℕ}
    (hmd : d = m) {u v : V} (hu1 : m ≤ G.dist r u) (hv1 : m ≤ G.dist r v)
    (hu2 : d ≤ G.dist r u) (hv2 : d ≤ G.dist r v)
    (hreach : (G.induce {z : V | m ≤ G.dist r z}).Reachable ⟨u, hu1⟩ ⟨v, hv1⟩) :
    (G.induce {z : V | d ≤ G.dist r z}).Reachable ⟨u, hu2⟩ ⟨v, hv2⟩ := by
  subst hmd; exact hreach

/-- If a connected graph `(G, r)` satisfies a uniform sphere-cluster diameter bound `R`, then
`G.sphereClusterMap r` is a `(1, R)`-quasi-isometry onto the tree `G.sphereClusterTree r`. -/
theorem Connected.isNatGraphQuasiIsometry_sphereClusterMap_of_bottleneck
    {V : Type*} {G : SimpleGraph V} (hconn : G.Connected) (r : V) (R : ℕ)
    (hbottleneck : ∀ u v : V, (hdist : G.dist r u = G.dist r v) →
      (G.induce {z : V | G.dist r u ≤ G.dist r z}).Reachable
        ⟨u, by simp⟩ ⟨v, show G.dist r u ≤ G.dist r v from hdist.le⟩ →
      G.dist u v ≤ R) :
    G.IsNatGraphQuasiIsometry (G.sphereClusterTree r) 1 R (G.sphereClusterMap r) := by
  classical
  rw [isNatGraphQuasiIsometry_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro u v _
    calc (G.sphereClusterTree r).edist (G.sphereClusterMap r u) (G.sphereClusterMap r v)
        ≤ G.edist u v := edist_sphereClusterMap_le G r u v
      _ ≤ 1 * G.edist u v + R := by simp [one_mul]
  · intro u v _
    let T := G.sphereClusterTree r
    let φ := G.sphereClusterMap r
    have hTconn : T.Connected := (isTree_sphereClusterTree hconn r).connected
    obtain ⟨q, hqlen⟩ := hTconn.exists_walk_length_eq_dist (φ u) (φ v)
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := exists_min_level_on_list q.support (Walk.support_ne_nil q)
    let m := x₀.level
    have hmu : m ≤ G.dist r u := hx₀_min (φ u) (Walk.start_mem_support q)
    have hmv : m ≤ G.dist r v := hx₀_min (φ v) (Walk.end_mem_support q)
    have hq_lower : (G.dist r u - m) + (G.dist r v - m) ≤ q.length := by
      have htake := level_sub_le_walk_length (q.takeUntil x₀ hx₀_mem)
      have hdrop := level_sub_le_walk_length (q.dropUntil x₀ hx₀_mem).reverse
      have hlen_split : (q.takeUntil x₀ hx₀_mem).length + (q.dropUntil x₀ hx₀_mem).length =
          q.length := by
        rw [← Walk.length_append, Walk.take_spec]
      have hlu : (φ u).level = G.dist r u := rfl
      have hlv : (φ v).level = G.dist r v := rfl
      have hlx : x₀.level = m := rfl
      have h1 : (φ u).level - x₀.level ≤ (q.takeUntil x₀ hx₀_mem).length := htake
      have h2 : (φ v).level - x₀.level ≤ (q.dropUntil x₀ hx₀_mem).length := by
        simpa [Walk.length_reverse] using hdrop
      omega
    have htail_uv : tailLift G r m (φ u) hmu = tailLift G r m (φ v) hmv :=
      tailLift_eq_of_walk G r m q (fun z hz ↦ hx₀_min z hz) hmu hmv
    rw [tailLift_sphereClusterMap G r m u hmu, tailLift_sphereClusterMap G r m v hmv,
      ConnectedComponent.eq] at htail_uv
    obtain ⟨pu, hpulen⟩ := hconn.exists_walk_length_eq_dist r u
    obtain ⟨pv, hpvlen⟩ := hconn.exists_walk_length_eq_dist r v
    let u' := pu.getVert m
    let v' := pv.getVert m
    have hu'm : G.dist r u' = m := dist_getVert_eq_of_length_eq_dist pu hpulen (hpulen ▸ hmu)
    have hv'm : G.dist r v' = m := dist_getVert_eq_of_length_eq_dist pv hpvlen (hpvlen ▸ hmv)
    have hru' : (G.induce {z : V | m ≤ G.dist r z}).Reachable ⟨u', hu'm.ge⟩ ⟨u, hmu⟩ :=
      reachable_induce_getVert_of_length_eq_dist pu hpulen (hpulen ▸ hmu)
    have hrv' : (G.induce {z : V | m ≤ G.dist r z}).Reachable ⟨v', hv'm.ge⟩ ⟨v, hmv⟩ :=
      reachable_induce_getVert_of_length_eq_dist pv hpvlen (hpvlen ▸ hmv)
    have hu'v'_reach :
        (G.induce {z : V | G.dist r u' ≤ G.dist r z}).Reachable
          ⟨u', by simp⟩ ⟨v', show G.dist r u' ≤ G.dist r v' from (hu'm.trans hv'm.symm).le⟩ :=
      induce_reachable_of_eq hu'm hu'm.ge hv'm.ge le_rfl (hu'm.trans hv'm.symm).le
        ((hru'.trans htail_uv).trans hrv'.symm)
    have hdist_u'v' : G.dist u' v' ≤ R := hbottleneck u' v' (hu'm.trans hv'm.symm) hu'v'_reach
    have hdist_uu' : G.dist u u' ≤ G.dist r u - m := by
      have h2 : G.dist u' u ≤ pu.length - m := dist_getVert_to_end_le m pu (hpulen ▸ hmu)
      rw [dist_comm]
      omega
    have hdist_v'v : G.dist v' v ≤ G.dist r v - m := by
      have h2 : G.dist v' v ≤ pv.length - m := dist_getVert_to_end_le m pv (hpvlen ▸ hmv)
      omega
    have hdist_uv : G.dist u v ≤ T.dist (φ u) (φ v) + R := by
      calc G.dist u v ≤ G.dist u u' + G.dist u' v := hconn.dist_triangle
        _ ≤ G.dist u u' + (G.dist u' v' + G.dist v' v) :=
          Nat.add_le_add_left hconn.dist_triangle _
        _ ≤ (G.dist r u - m) + (R + (G.dist r v - m)) :=
          Nat.add_le_add hdist_uu' (Nat.add_le_add hdist_u'v' hdist_v'v)
        _ ≤ q.length + R := by omega
        _ = T.dist (φ u) (φ v) + R := by rw [hqlen]
    rw [← (hconn u v).coe_dist_eq_edist, ← (hTconn (φ u) (φ v)).coe_dist_eq_edist]
    calc (G.dist u v : ℕ∞) ≤ ((T.dist (φ u) (φ v) + R : ℕ) : ℕ∞) := Nat.cast_le.mpr hdist_uv
      _ = 1 * (T.dist (φ u) (φ v) : ℕ∞) + (R : ℕ∞) := by simp [one_mul]
  · intro y
    obtain ⟨v, hv⟩ := G.sphereClusterMap_surjective r y
    exact ⟨v, by rw [hv]; simp⟩

section TreeBottleneck

private lemma mem_uniquePath_support_union {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    (a b c : W) {x : W} (hx : x ∈ (hT.uniquePath a b).support) :
    x ∈ (hT.uniquePath a c).support ∨ x ∈ (hT.uniquePath c b).support := by
  classical
  have hbyp : ((hT.uniquePath a c).append (hT.uniquePath c b)).bypass.IsPath :=
    Walk.bypass_isPath _
  have heq : ((hT.uniquePath a c).append (hT.uniquePath c b)).bypass = hT.uniquePath a b :=
    hT.uniquePath_eq_of_isPath hbyp
  rw [← heq] at hx
  have hsub := Walk.support_bypass_subset_support ((hT.uniquePath a c).append (hT.uniquePath c b))
  have hmem := hsub hx
  rw [Walk.support_append] at hmem
  rcases List.mem_append.mp hmem with h1 | h2
  · exact Or.inl h1
  · exact Or.inr (List.mem_of_mem_tail h2)

/-- Every triple of vertices `a, b, c` in a tree `T` admits a median vertex `m` lying on all three
unique paths `(a, b)`, `(a, c)`, and `(b, c)`. -/
theorem IsTree.exists_median {W : Type*} {T : SimpleGraph W} (hT : T.IsTree) (a b c : W) :
    ∃ m : W, m ∈ (hT.uniquePath a b).support ∧ m ∈ (hT.uniquePath a c).support ∧
      m ∈ (hT.uniquePath b c).support := by
  classical
  let common : List W := (hT.uniquePath a b).support.filter (· ∈ (hT.uniquePath a c).support)
  have hne : common ≠ [] := by
    intro hemp
    have ha : a ∈ common := List.mem_filter.mpr
      ⟨Walk.start_mem_support _, decide_eq_true (Walk.start_mem_support _)⟩
    rw [hemp] at ha
    exact List.not_mem_nil ha
  have hex_max : ∀ (L : List W), L ≠ [] → ∃ m ∈ L, ∀ z ∈ L, T.dist a z ≤ T.dist a m := by
    intro L hL
    induction L with
    | nil => exact absurd rfl hL
    | cons x xs ih =>
      cases xs with
      | nil => exact ⟨x, List.mem_cons_self, fun z hz ↦ by
          rw [List.mem_singleton] at hz; subst hz; rfl⟩
      | cons y ys =>
        obtain ⟨u, hu_mem, hu_max⟩ := ih (by simp)
        by_cases hxu : T.dist a x ≤ T.dist a u
        · exact ⟨u, List.mem_cons_of_mem x hu_mem, fun z hz ↦ by
            rcases List.mem_cons.mp hz with rfl | hzm
            · exact hxu
            · exact hu_max z hzm⟩
        · exact ⟨x, List.mem_cons_self, fun z hz ↦ by
            rcases List.mem_cons.mp hz with rfl | hzm
            · rfl
            · exact (hu_max z hzm).trans (Nat.le_of_not_le hxu)⟩
  obtain ⟨m, hm_common, hm_max⟩ := hex_max common hne
  have hm_ab : m ∈ (hT.uniquePath a b).support := (List.mem_filter.mp hm_common).1
  have hm_ac : m ∈ (hT.uniquePath a c).support :=
    of_decide_eq_true (List.mem_filter.mp hm_common).2
  refine ⟨m, hm_ab, hm_ac, ?_⟩
  have hdisj : ∀ z : W, z ∈ (hT.uniquePath m b).support → z ∈ (hT.uniquePath m c).support →
      z = m := by
    intro z hzb hzc
    have hab_split : (hT.uniquePath a m).append (hT.uniquePath m b) = hT.uniquePath a b :=
      hT.uniquePath_append_of_mem_support hm_ab
    have hac_split : (hT.uniquePath a m).append (hT.uniquePath m c) = hT.uniquePath a c :=
      hT.uniquePath_append_of_mem_support hm_ac
    by_cases hzm : z = m
    · exact hzm
    · have hzb_tail : z ∈ (hT.uniquePath m b).support.tail := by
        have hhead : (hT.uniquePath m b).support = m :: (hT.uniquePath m b).support.tail := by
          simp
        rw [hhead] at hzb
        exact (List.mem_cons.mp hzb).resolve_left hzm
      have hzc_tail : z ∈ (hT.uniquePath m c).support.tail := by
        have hhead : (hT.uniquePath m c).support = m :: (hT.uniquePath m c).support.tail := by
          simp
        rw [hhead] at hzc
        exact (List.mem_cons.mp hzc).resolve_left hzm
      have hz_ab : z ∈ (hT.uniquePath a b).support := by
        rw [← hab_split, Walk.support_append]
        exact List.mem_append_right _ hzb_tail
      have hz_ac : z ∈ (hT.uniquePath a c).support := by
        rw [← hac_split, Walk.support_append]
        exact List.mem_append_right _ hzc_tail
      have hz_com : z ∈ common := List.mem_filter.mpr ⟨hz_ab, decide_eq_true hz_ac⟩
      have hle : T.dist a z ≤ T.dist a m := hm_max z hz_com
      have hmz_ab : T.dist a m + T.dist m z = T.dist a z := by
        have h1 : m ∈ (hT.uniquePath a z).support := by
          have hab_p := hT.uniquePath_isPath a b
          have hmz_p : ((hT.uniquePath a m).append (hT.uniquePath m z)).IsPath := by
            have hsub_b : (hT.uniquePath m z).support ⊆ (hT.uniquePath m b).support := by
              have hsplit := hT.uniquePath_append_of_mem_support hzb
              intro w hw
              rw [← hsplit, Walk.support_append]
              exact List.mem_append_left _ hw
            have hdisj_am_mb :
                ∀ u ∈ (hT.uniquePath a m).support,
                  ∀ v ∈ (hT.uniquePath m b).support.tail, u ≠ v := by
              have hnd : ((hT.uniquePath a m).append (hT.uniquePath m b)).support.Nodup := by
                rw [hab_split]; exact hab_p.support_nodup
              rw [Walk.support_append, List.nodup_append] at hnd
              exact hnd.2.2
            have hsub_tail :
                (hT.uniquePath m z).support.tail ⊆ (hT.uniquePath m b).support.tail := by
              intro w hw
              have hw' : w ∈ (hT.uniquePath m z).support := List.mem_of_mem_tail hw
              have hne_m : w ≠ m := by
                intro hwm
                have hnd : (hT.uniquePath m z).support.Nodup :=
                  (hT.uniquePath_isPath m z).support_nodup
                have hhead : (hT.uniquePath m z).support =
                    m :: (hT.uniquePath m z).support.tail := by
                  simp
                rw [hhead] at hnd
                exact (List.nodup_cons.mp hnd).1 (hwm ▸ hw)
              have hw_mb := hsub_b hw'
              have hhead : (hT.uniquePath m b).support =
                  m :: (hT.uniquePath m b).support.tail := by
                simp
              rw [hhead] at hw_mb
              exact (List.mem_cons.mp hw_mb).resolve_left hne_m
            have hnd_new : ((hT.uniquePath a m).append (hT.uniquePath m z)).support.Nodup := by
              rw [Walk.support_append, List.nodup_append]
              refine ⟨(hT.uniquePath_isPath a m).support_nodup, ?_, ?_⟩
              · have hnd := (hT.uniquePath_isPath m z).support_nodup
                have hhead : (hT.uniquePath m z).support =
                    m :: (hT.uniquePath m z).support.tail := by
                  simp
                rw [hhead] at hnd
                exact (List.nodup_cons.mp hnd).2
              · intro w hw1 w2 hw2
                exact hdisj_am_mb w hw1 w2 (hsub_tail hw2)
            exact Walk.IsPath.mk' hnd_new
          have heq_az := hT.uniquePath_eq_of_isPath hmz_p
          rw [← heq_az, Walk.support_append]
          exact List.mem_append_left _ (Walk.end_mem_support _)
        exact hT.dist_add_dist_eq_of_mem_uniquePath_support h1
      have hpos : 0 < T.dist m z := hT.connected.pos_dist_of_ne (Ne.symm hzm)
      omega
  have hbc_path : ((hT.uniquePath b m).append (hT.uniquePath m c)).IsPath := by
    rw [← hT.uniquePath_reverse m b]
    have hnd1 : (hT.uniquePath m b).reverse.support.Nodup :=
      (hT.uniquePath_isPath m b).reverse.support_nodup
    have hnd2 : (hT.uniquePath m c).support.tail.Nodup := by
      have hnd := (hT.uniquePath_isPath m c).support_nodup
      have hhead : (hT.uniquePath m c).support = m :: (hT.uniquePath m c).support.tail := by
        simp
      rw [hhead] at hnd
      exact (List.nodup_cons.mp hnd).2
    refine Walk.IsPath.mk' ?_
    rw [Walk.support_append, List.nodup_append]
    refine ⟨hnd1, hnd2, ?_⟩
    intro z hz1 w2 hw2 hzw
    subst hzw
    rw [Walk.support_reverse, List.mem_reverse] at hz1
    have hzm := hdisj z hz1 (List.mem_of_mem_tail hw2)
    subst hzm
    have hnd := (hT.uniquePath_isPath z c).support_nodup
    have hhead : (hT.uniquePath z c).support = z :: (hT.uniquePath z c).support.tail := by
      simp
    rw [hhead] at hnd
    exact (List.nodup_cons.mp hnd).1 hw2
  have heq_bc := hT.uniquePath_eq_of_isPath hbc_path
  rw [← heq_bc, Walk.support_append]
  exact List.mem_append_left _ (Walk.end_mem_support _)

private lemma exists_jump_near_uniquePath {V : Type*} {W : Type*} {G : SimpleGraph V}
    {T : SimpleGraph W} (hT : T.IsTree) {L C : ℕ} {ψ : V → W}
    (hψ : G.IsNatGraphQuasiIsometry T L C ψ) {a b : V} (p : G.Walk a b)
    {w : W} (hw : w ∈ (hT.uniquePath (ψ a) (ψ b)).support) :
    ∃ z ∈ p.support, T.dist (ψ z) w ≤ L + C := by
  classical
  by_cases hwa : w = ψ a
  · refine ⟨a, Walk.start_mem_support p, by rw [hwa]; simp⟩
  · have hjump : ∀ {x y : V} (q : G.Walk x y),
        w ∉ (hT.uniquePath (ψ a) (ψ x)).support →
        w ∈ (hT.uniquePath (ψ a) (ψ y)).support →
        ∃ z ∈ q.support, T.dist (ψ z) w ≤ L + C := by
      intro x y q hx hy
      induction q with
      | nil => exact absurd hy hx
      | @cons x u y hadj q' ih =>
        by_cases hu : w ∈ (hT.uniquePath (ψ a) (ψ u)).support
        · refine ⟨x, Walk.start_mem_support _, ?_⟩
          have hmem : w ∈ (hT.uniquePath (ψ x) (ψ u)).support :=
            (mem_uniquePath_support_union hT (ψ a) (ψ u) (ψ x) hu).resolve_left hx
          have hsum : T.dist (ψ x) w + T.dist w (ψ u) = T.dist (ψ x) (ψ u) :=
            hT.dist_add_dist_eq_of_mem_uniquePath_support hmem
          have hdist_xu : T.dist (ψ x) (ψ u) ≤ L + C := by
            have h1 := ((isNatGraphQuasiIsometry_iff.mp hψ).1 x u
              (edist_ne_top_iff_reachable.mpr hadj.reachable |>.lt_top))
            have hle : G.edist x u ≤ 1 := SimpleGraph.edist_le hadj.toWalk
            have hmul : L * G.edist x u ≤ L * 1 := mul_le_mul_right hle L
            have h2 : T.edist (ψ x) (ψ u) ≤ L * 1 + C :=
              h1.trans (add_le_add_left hmul C)
            rw [← (hT.connected (ψ x) (ψ u)).coe_dist_eq_edist] at h2
            have hcast : (T.dist (ψ x) (ψ u) : ℕ∞) ≤ ((L + C : ℕ) : ℕ∞) := by
              simpa [mul_one] using h2
            exact Nat.cast_le.mp hcast
          omega
        · obtain ⟨z, hz_mem, hz_dist⟩ := ih hu hy
          exact ⟨z, List.mem_cons_of_mem x hz_mem, hz_dist⟩
    have hna : w ∉ (hT.uniquePath (ψ a) (ψ a)).support := by
      rw [hT.uniquePath_self]; simp [hwa]
    exact hjump p hna hw

private lemma dist_add_dist_eq_of_mem_shortest_walk {V : Type*} {G : SimpleGraph V} {a b x : V}
    (p : G.Walk a b) (hp : p.length = G.dist a b) (hx : x ∈ p.support) :
    G.dist a x + G.dist x b = G.dist a b := by
  classical
  have h1 : G.dist a x ≤ (p.takeUntil x hx).length := G.dist_le _
  have h2 : G.dist x b ≤ (p.dropUntil x hx).length := G.dist_le _
  have hlen : (p.takeUntil x hx).length + (p.dropUntil x hx).length = p.length := by
    rw [← Walk.length_append, Walk.take_spec]
  have htri : G.dist a b ≤ G.dist a x + G.dist x b :=
    (p.takeUntil x hx).reachable.dist_triangle_left b
  omega

/-- Any graph `(L, C)`-quasi-isometric to a tree satisfies the uniform sphere-cluster bottleneck
bound `G.dist u v ≤ 6 * L * (L + C) + 3 * C`. -/
theorem IsNatGraphQuasiIsometry.sphere_bottleneck_le_of_isTree
    {V : Type*} {W : Type*} {G : SimpleGraph V} {T : SimpleGraph W} (hT : T.IsTree)
    {L C : ℕ} {ψ : V → W} (hψ : G.IsNatGraphQuasiIsometry T L C ψ)
    (r u v : V) (hdist : G.dist r u = G.dist r v)
    (hreach : (G.induce {z : V | G.dist r u ≤ G.dist r z}).Reachable
      ⟨u, by simp⟩ ⟨v, show G.dist r u ≤ G.dist r v from hdist.le⟩) :
    G.dist u v ≤ 6 * L * (L + C) + 3 * C := by
  have hGconn : G.Connected := hψ.connected_iff.mpr hT.connected
  obtain ⟨pu, hpulen⟩ := hGconn.exists_walk_length_eq_dist r u
  obtain ⟨pv, hpvlen⟩ := hGconn.exists_walk_length_eq_dist r v
  obtain ⟨p_ind⟩ := hreach
  let p : G.Walk u v := p_ind.map (SimpleGraph.Embedding.induce _).toHom
  have hp_ge : ∀ z ∈ p.support, G.dist r u ≤ G.dist r z := by
    intro z hz
    have hmap : p.support = p_ind.support.map Subtype.val := Walk.support_map _ p_ind
    rw [hmap, List.mem_map] at hz
    rcases hz with ⟨⟨z', hz'⟩, _, rfl⟩
    exact hz'
  obtain ⟨m, hm_ru, hm_rv, hm_uv⟩ := hT.exists_median (ψ r) (ψ u) (ψ v)
  obtain ⟨x, hx_mem, hx_dist⟩ := exists_jump_near_uniquePath hT hψ pu hm_ru
  obtain ⟨y, hy_mem, hy_dist⟩ := exists_jump_near_uniquePath hT hψ pv hm_rv
  obtain ⟨z, hz_mem, hz_dist⟩ := exists_jump_near_uniquePath hT hψ p hm_uv
  have hG_dist_le : ∀ a b : V, T.dist (ψ a) (ψ b) ≤ 2 * (L + C) →
      G.dist a b ≤ 2 * L * (L + C) + C := by
    intro a b hab
    have h1 := (isNatGraphQuasiIsometry_iff.mp hψ).2.1 a b
      (edist_ne_top_iff_reachable.mpr (hT.connected (ψ a) (ψ b)) |>.lt_top)
    rw [← (hGconn a b).coe_dist_eq_edist, ← (hT.connected (ψ a) (ψ b)).coe_dist_eq_edist] at h1
    have h2 : (G.dist a b : ℕ∞) ≤ ((L * T.dist (ψ a) (ψ b) + C : ℕ) : ℕ∞) := by
      simpa using h1
    have h3 : G.dist a b ≤ L * T.dist (ψ a) (ψ b) + C := Nat.cast_le.mp h2
    calc G.dist a b ≤ L * (2 * (L + C)) + C :=
          (h3.trans (Nat.add_le_add_right (Nat.mul_le_mul_left L hab) C))
      _ = 2 * L * (L + C) + C := by ring
  have hxz : G.dist x z ≤ 2 * L * (L + C) + C := by
    refine hG_dist_le x z ?_
    calc T.dist (ψ x) (ψ z) ≤ T.dist (ψ x) m + T.dist m (ψ z) := hT.connected.dist_triangle
      _ ≤ (L + C) + (L + C) := Nat.add_le_add hx_dist (by rw [dist_comm]; exact hz_dist)
      _ = 2 * (L + C) := by ring
  have hyz : G.dist y z ≤ 2 * L * (L + C) + C := by
    refine hG_dist_le y z ?_
    calc T.dist (ψ y) (ψ z) ≤ T.dist (ψ y) m + T.dist m (ψ z) := hT.connected.dist_triangle
      _ ≤ (L + C) + (L + C) := Nat.add_le_add hy_dist (by rw [dist_comm]; exact hz_dist)
      _ = 2 * (L + C) := by ring
  have hxy : G.dist x y ≤ 2 * L * (L + C) + C := by
    refine hG_dist_le x y ?_
    calc T.dist (ψ x) (ψ y) ≤ T.dist (ψ x) m + T.dist m (ψ y) := hT.connected.dist_triangle
      _ ≤ (L + C) + (L + C) := Nat.add_le_add hx_dist (by rw [dist_comm]; exact hy_dist)
      _ = 2 * (L + C) := by ring
  have hrx_xu : G.dist r x + G.dist x u = G.dist r u :=
    dist_add_dist_eq_of_mem_shortest_walk pu hpulen hx_mem
  have hry_yv : G.dist r y + G.dist y v = G.dist r v :=
    dist_add_dist_eq_of_mem_shortest_walk pv hpvlen hy_mem
  have hrz_ge : G.dist r u ≤ G.dist r z := hp_ge z hz_mem
  have hxu : G.dist x u ≤ 2 * L * (L + C) + C := by
    have htri : G.dist r z ≤ G.dist r x + G.dist x z := hGconn.dist_triangle
    omega
  have hyv : G.dist y v ≤ 2 * L * (L + C) + C := by
    have htri : G.dist r z ≤ G.dist r y + G.dist y z := hGconn.dist_triangle
    omega
  have huv_bound : G.dist u x + (G.dist x y + G.dist y v) ≤ 6 * L * (L + C) + 3 * C := by
    rw [dist_comm (G := G) (u := u) (v := x)]
    have hsum := Nat.add_le_add hxu (Nat.add_le_add hxy hyv)
    have hring : (2 * L * (L + C) + C) + ((2 * L * (L + C) + C) + (2 * L * (L + C) + C)) =
        6 * L * (L + C) + 3 * C := by ring
    exact hsum.trans_eq hring
  calc G.dist u v ≤ G.dist u x + G.dist x v := hGconn.dist_triangle
    _ ≤ G.dist u x + (G.dist x y + G.dist y v) :=
      Nat.add_le_add_left hGconn.dist_triangle _
    _ ≤ 6 * L * (L + C) + 3 * C := huv_bound

/-- **Chepoi–Dragan–Newman–Rabinovich–Vaxès / Kerr tree approximation (integer parameters)**:
every graph `(L, C)`-quasi-isometric to a tree admits a `(1, 6 L (L + C) + 3 C)`-quasi-isometry
to a tree (specifically, its sphere-cluster tree). -/
theorem exists_one_quasiIsometry_tree_of_isTree {V : Type u} {W : Type v}
    {G : SimpleGraph V} {T : SimpleGraph W} (hT : T.IsTree) {L C : ℕ} {ψ : V → W}
    (hψ : G.IsNatGraphQuasiIsometry T L C ψ) :
    ∃ (V' : Type u) (T' : SimpleGraph V') (φ : V → V'),
      T'.IsTree ∧ G.IsNatGraphQuasiIsometry T' 1 (6 * L * (L + C) + 3 * C) φ := by
  have hGconn : G.Connected := hψ.connected_iff.mpr hT.connected
  obtain ⟨r⟩ := hGconn.nonempty
  refine ⟨G.SphereClusterVert r, G.sphereClusterTree r, G.sphereClusterMap r,
    isTree_sphereClusterTree hGconn r, ?_⟩
  exact Connected.isNatGraphQuasiIsometry_sphereClusterMap_of_bottleneck hGconn r
    (6 * L * (L + C) + 3 * C)
    (fun u v hdist hreach ↦ hψ.sphere_bottleneck_le_of_isTree hT r u v hdist hreach)

/-- **Chepoi–Dragan–Newman–Rabinovich–Vaxès / Kerr tree approximation (real parameters)**:
every graph `(L, C)`-quasi-isometric to a tree admits a `(1, C')`-quasi-isometry to a tree with
`C' = 6 * ⌈L⌉₊ * (⌈L⌉₊ + ⌈C⌉₊) + 3 * ⌈C⌉₊`. -/
theorem exists_one_graphQuasiIsometry_tree_of_isTree {V : Type u} {W : Type v}
    {G : SimpleGraph V} {T : SimpleGraph W} (hT : T.IsTree) {L C : ℝ} {ψ : V → W}
    (hψ : G.IsGraphQuasiIsometry T L C ψ) :
    ∃ (V' : Type u) (T' : SimpleGraph V') (φ : V → V'),
      T'.IsTree ∧
        G.IsGraphQuasiIsometry T' 1
          ((6 * Nat.ceil L * (Nat.ceil L + Nat.ceil C) + 3 * Nat.ceil C : ℕ) : ℝ) φ := by
  have hψ' : G.IsNatGraphQuasiIsometry T (Nat.ceil L) (Nat.ceil C) ψ := by
    rw [isNatGraphQuasiIsometry_iff_isGraphQuasiIsometry]
    rcases (isGraphQuasiIsometry_iff).mp hψ with ⟨_, _, h1, h2, h3⟩
    have hL_le : L ≤ (Nat.ceil L : ℝ) := Nat.le_ceil L
    have hC_le : C ≤ (Nat.ceil C : ℝ) := Nat.le_ceil C
    refine (isGraphQuasiIsometry_iff).mpr ⟨Nat.cast_nonneg _, Nat.cast_nonneg _, ?_, ?_, ?_⟩
    · intro u v huv
      rcases h1 u v huv with ⟨hfin, hle⟩
      refine ⟨hfin, hle.trans (add_le_add (mul_le_mul_of_nonneg_right hL_le (Nat.cast_nonneg _))
        hC_le)⟩
    · intro u v huv
      rcases h2 u v huv with ⟨hfin, hle⟩
      refine ⟨hfin, hle.trans (add_le_add (mul_le_mul_of_nonneg_right hL_le (Nat.cast_nonneg _))
        hC_le)⟩
    · intro y
      rcases h3 y with ⟨v, hfin, hle⟩
      exact ⟨v, hfin, hle.trans hC_le⟩
  obtain ⟨V', T', φ, hT', hφ⟩ := exists_one_quasiIsometry_tree_of_isTree hT hψ'
  refine ⟨V', T', φ, hT', ?_⟩
  rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num, ← isNatGraphQuasiIsometry_iff_isGraphQuasiIsometry]
  exact hφ

end TreeBottleneck

section Benchmarks

/-- `completeGraph (Fin 3)` is not a tree, as it contains a 3-cycle. -/
theorem not_isTree_completeGraph_fin_three : ¬ (completeGraph (Fin 3)).IsTree := by
  intro hT
  let c : (completeGraph (Fin 3)).Walk 0 0 :=
    Walk.cons (show (completeGraph (Fin 3)).Adj 0 1 by decide)
      (Walk.cons (show (completeGraph (Fin 3)).Adj 1 2 by decide)
        (Walk.cons (show (completeGraph (Fin 3)).Adj 2 0 by decide) .nil))
  have hc : c.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨?_, ?_, ?_⟩
    · simp only [c, Walk.isTrail_cons, Walk.edges_cons, Walk.edges_nil]
      refine ⟨⟨⟨Walk.IsTrail.nil, by simp⟩, by simp⟩, by simp⟩
    · intro h
      have := congrArg Walk.length h
      simp [c] at this
    · simp only [c, Walk.support_cons, Walk.support_nil, List.tail_cons]
      decide
  exact hT.isAcyclic c hc

/-- On `pathGraph 3` rooted at `0`, every sphere `{v | dist 0 v = k}` is a singleton, so
`sphereClusterMap` is a `(1, 0)`-quasi-isometry onto the sphere-cluster tree. -/
theorem isNatGraphQuasiIsometry_sphereClusterMap_pathGraph_three :
    (pathGraph 3).IsNatGraphQuasiIsometry ((pathGraph 3).sphereClusterTree 0) 1 0
      ((pathGraph 3).sphereClusterMap 0) := by
  have h01 : (pathGraph 3).Adj 0 1 := by simp [pathGraph_adj]
  have h12 : (pathGraph 3).Adj 1 2 := by simp [pathGraph_adj]
  have hconn : (pathGraph 3).Connected := by
    refine ⟨fun u v ↦ ?_⟩
    fin_cases u <;> fin_cases v
    · exact Reachable.refl 0
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact h01.symm.reachable
    · exact Reachable.refl 1
    · exact h12.reachable
    · exact h12.symm.reachable.trans h01.symm.reachable
    · exact h12.symm.reachable
    · exact Reachable.refl 2
  refine Connected.isNatGraphQuasiIsometry_sphereClusterMap_of_bottleneck hconn 0 0
    (fun u v hdist _ ↦ ?_)
  have hd00 : (pathGraph 3).dist 0 0 = 0 := dist_self
  have hd01 : (pathGraph 3).dist 0 1 = 1 := dist_eq_one_iff_adj.mpr h01
  have hd02 : (pathGraph 3).dist 0 2 = 2 := by
    have hle : (pathGraph 3).dist 0 2 ≤ 2 := by
      let p : (pathGraph 3).Walk 0 2 := Walk.cons h01 (Walk.cons h12 .nil)
      simpa [p] using (pathGraph 3).dist_le p
    have hne0 : (pathGraph 3).dist 0 2 ≠ 0 := by
      intro h0
      have := (hconn 0 2).dist_eq_zero_iff.mp h0
      revert this; decide
    have hne1 : (pathGraph 3).dist 0 2 ≠ 1 := by
      intro h1
      have := dist_eq_one_iff_adj.mp h1
      simp [pathGraph_adj] at this
    omega
  have hu : u = 0 ∨ u = 1 ∨ u = 2 := by fin_cases u <;> simp
  have hv : v = 0 ∨ v = 1 ∨ v = 2 := by fin_cases v <;> simp
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  · rw [dist_self]
  · simp only [hd00, hd01] at hdist; omega
  · simp only [hd00, hd02] at hdist; omega
  · simp only [hd00, hd01] at hdist; omega
  · rw [dist_self]
  · simp only [hd01, hd02] at hdist; omega
  · simp only [hd00, hd02] at hdist; omega
  · simp only [hd01, hd02] at hdist; omega
  · rw [dist_self]

end Benchmarks

end SphereClusterTree

end SimpleGraph

