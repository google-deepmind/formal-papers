module

public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Vertex-Coloring Boundaries and Boundary-Hitting Sets on Simple Graphs

This module develops graph-theoretic foundations for vertex colorings `T : V → Q` on simple
graphs `G : SimpleGraph V`, including exterior vertex neighborhoods, set-to-set shortest-path
distances, coloring boundary edges and boundary vertices, boundary-hitting sets, shortest-path
boundary intersection properties on connected graphs, and concrete witnesses on finite path graphs.

## Main declarations

* `SimpleGraph.vertexNeighborhood`, `SimpleGraph.vertexNeighborhood_def`,
  `SimpleGraph.mem_vertexNeighborhood_iff`: exterior vertex neighborhood of a vertex subset.
* `SimpleGraph.setDist`, `SimpleGraph.setDist_def`, `SimpleGraph.setDist_le`,
  `SimpleGraph.exists_mem_setDist_eq`: shortest-path distance between two vertex subsets.
* `SimpleGraph.boundaryEdges`, `SimpleGraph.boundaryEdges_def`,
  `SimpleGraph.mem_boundaryEdges_iff`, `SimpleGraph.mk_mem_boundaryEdges_iff`: edges whose
  endpoints receive distinct colors under `T`.
* `SimpleGraph.boundaryVertices`, `SimpleGraph.boundaryVertices_def`,
  `SimpleGraph.mem_boundaryVertices_iff`,
  `SimpleGraph.mem_boundaryVertices_iff_exists_boundaryEdges`: endpoints of boundary edges.
* `SimpleGraph.boundaryVerticesOf`, `SimpleGraph.boundaryVerticesOf_def`,
  `SimpleGraph.mem_boundaryVerticesOf_iff`: boundary vertices of a prescribed color `j : Q`.
* `SimpleGraph.IsBoundaryHittingSet`, `SimpleGraph.isBoundaryHittingSet_def`,
  `SimpleGraph.isBoundaryHittingSet_iff`, `SimpleGraph.isBoundaryHittingSet_iff_boundaryEdges`,
  `SimpleGraph.boundaryVertices_isBoundaryHittingSet`,
  `SimpleGraph.boundaryVerticesOf_isBoundaryHittingSet`, `SimpleGraph.IsBoundaryHittingSet.mono`:
  vertex subsets intersecting every boundary edge.
* `SimpleGraph.dist_adj_le_succ`, `SimpleGraph.Connected.exists_boundary_on_shortest_path`,
  `SimpleGraph.Connected.boundaryVerticesOf_nonempty_of_ne`,
  `SimpleGraph.Connected.exists_closest_boundaryVertex`,
  `SimpleGraph.Connected.setDist_boundaryVertices_eq_of_mem_boundaryVerticesOf`:
  adjacent-vertex distance bound and shortest-path boundary lemmas (alongside
  `SimpleGraph.Connected.dist_triangle` from `Mathlib.Combinatorics.SimpleGraph.Metric`).
* Positive and negative witnesses on `pathGraph 3` and `pathGraph 4`.

## References

* Sahel Torkamani, Javad B. Ebrahimi, Parastoo Sadeghi, Rafael G. L. D'Oliveira, Muriel Médard,
  *Optimal Binary Differential Privacy via Graphs*, arXiv:2310.20486 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*}

/-! ### 1. Vertex Neighborhoods and Set-to-Set Graph Distance -/

/-- The exterior vertex neighborhood of `S : Set V` in `G`: all vertices outside `S` that are
adjacent to at least one vertex in `S`. -/
def vertexNeighborhood (G : SimpleGraph V) (S : Set V) : Set V :=
  {v : V | v ∉ S ∧ ∃ u ∈ S, G.Adj u v}

/-- Definitional expansion of `SimpleGraph.vertexNeighborhood`. -/
theorem vertexNeighborhood_def (G : SimpleGraph V) (S : Set V) :
    G.vertexNeighborhood S = {v : V | v ∉ S ∧ ∃ u ∈ S, G.Adj u v} := rfl

/-- Membership characterization for `SimpleGraph.vertexNeighborhood`. -/
@[simp, grind =]
theorem mem_vertexNeighborhood_iff {G : SimpleGraph V} {S : Set V} {v : V} :
    v ∈ G.vertexNeighborhood S ↔ v ∉ S ∧ ∃ u ∈ S, G.Adj u v := Iff.rfl

/-- The shortest-path distance between two vertex subsets `A₁` and `A₂` in `G`, defined as the
infimum of `G.dist a₁ a₂` over `a₁ ∈ A₁` and `a₂ ∈ A₂` (defaulting to `0` when either set is
empty). -/
noncomputable def setDist (G : SimpleGraph V) (A₁ A₂ : Set V) : ℕ :=
  sInf {d : ℕ | ∃ a₁ ∈ A₁, ∃ a₂ ∈ A₂, G.dist a₁ a₂ = d}

/-- Definitional expansion of `SimpleGraph.setDist`. -/
theorem setDist_def (G : SimpleGraph V) (A₁ A₂ : Set V) :
    G.setDist A₁ A₂ = sInf {d : ℕ | ∃ a₁ ∈ A₁, ∃ a₂ ∈ A₂, G.dist a₁ a₂ = d} := rfl

/-- Any pair of vertices `a₁ ∈ A₁` and `a₂ ∈ A₂` bounds `G.setDist A₁ A₂` from above. -/
theorem setDist_le {G : SimpleGraph V} {A₁ A₂ : Set V} {a₁ a₂ : V}
    (h₁ : a₁ ∈ A₁) (h₂ : a₂ ∈ A₂) : G.setDist A₁ A₂ ≤ G.dist a₁ a₂ :=
  Nat.sInf_le ⟨a₁, h₁, a₂, h₂, rfl⟩

/-- If `A₁` and `A₂` are both nonempty, then `G.setDist A₁ A₂` is attained by some pair
`a₁ ∈ A₁`, `a₂ ∈ A₂`. -/
theorem exists_mem_setDist_eq {G : SimpleGraph V} {A₁ A₂ : Set V}
    (h₁ : A₁.Nonempty) (h₂ : A₂.Nonempty) :
    ∃ a₁ ∈ A₁, ∃ a₂ ∈ A₂, G.dist a₁ a₂ = G.setDist A₁ A₂ := by
  obtain ⟨x₁, hx₁⟩ := h₁
  obtain ⟨x₂, hx₂⟩ := h₂
  exact Nat.sInf_mem (s := {d : ℕ | ∃ a₁ ∈ A₁, ∃ a₂ ∈ A₂, G.dist a₁ a₂ = d})
    ⟨G.dist x₁ x₂, x₁, hx₁, x₂, hx₂, rfl⟩

/-! ### 2. Coloring Boundaries and Boundary-Hitting Sets -/

/-- The set of boundary edges of `G` with respect to a vertex coloring `T : V → Q`: edges of `G`
whose two endpoints have different values under `T`. -/
def boundaryEdges (G : SimpleGraph V) {Q : Type*} (T : V → Q) : Set (Sym2 V) :=
  {e ∈ G.edgeSet | Sym2.lift ⟨fun u v ↦ T u ≠ T v, fun _ _ ↦ propext ne_comm⟩ e}

/-- Definitional expansion of `SimpleGraph.boundaryEdges`. -/
theorem boundaryEdges_def (G : SimpleGraph V) {Q : Type*} (T : V → Q) :
    G.boundaryEdges T =
      {e ∈ G.edgeSet | Sym2.lift ⟨fun u v ↦ T u ≠ T v, fun _ _ ↦ propext ne_comm⟩ e} := rfl

/-- Membership characterization for `SimpleGraph.boundaryEdges`. -/
theorem mem_boundaryEdges_iff {G : SimpleGraph V} {Q : Type*} (T : V → Q) (e : Sym2 V) :
    e ∈ G.boundaryEdges T ↔
      e ∈ G.edgeSet ∧ Sym2.lift ⟨fun u v ↦ T u ≠ T v, fun _ _ ↦ propext ne_comm⟩ e :=
  Iff.rfl

/-- An unordered pair `s(u, v)` is a boundary edge of `G` with respect to `T` if and only if
`u` and `v` are adjacent in `G` and `T u ≠ T v`. -/
@[simp, grind =]
theorem mk_mem_boundaryEdges_iff {G : SimpleGraph V} {Q : Type*} (T : V → Q) (u v : V) :
    s(u, v) ∈ G.boundaryEdges T ↔ G.Adj u v ∧ T u ≠ T v :=
  Iff.rfl

/-- The set of boundary vertices of `G` with respect to `T : V → Q`: vertices having at least one
adjacent vertex with a different value under `T`. -/
def boundaryVertices (G : SimpleGraph V) {Q : Type*} (T : V → Q) : Set V :=
  {u : V | ∃ v : V, G.Adj u v ∧ T u ≠ T v}

/-- Definitional expansion of `SimpleGraph.boundaryVertices`. -/
theorem boundaryVertices_def (G : SimpleGraph V) {Q : Type*} (T : V → Q) :
    G.boundaryVertices T = {u : V | ∃ v : V, G.Adj u v ∧ T u ≠ T v} := rfl

/-- Membership characterization for `SimpleGraph.boundaryVertices`. -/
@[simp, grind =]
theorem mem_boundaryVertices_iff {G : SimpleGraph V} {Q : Type*} (T : V → Q) (u : V) :
    u ∈ G.boundaryVertices T ↔ ∃ v : V, G.Adj u v ∧ T u ≠ T v := Iff.rfl

/-- A vertex is a boundary vertex of `G` with respect to `T` if and only if it is an endpoint of
some boundary edge in `G.boundaryEdges T`. -/
theorem mem_boundaryVertices_iff_exists_boundaryEdges
    {G : SimpleGraph V} {Q : Type*} (T : V → Q) (u : V) :
    u ∈ G.boundaryVertices T ↔ ∃ e ∈ G.boundaryEdges T, u ∈ e := by
  constructor
  · rintro ⟨v, hadj, hT⟩
    exact ⟨s(u, v), (mk_mem_boundaryEdges_iff T u v).mpr ⟨hadj, hT⟩, Sym2.mem_mk_left u v⟩
  · rintro ⟨e, he, hue⟩
    induction e using Sym2.ind with
    | _ x y =>
      rw [mk_mem_boundaryEdges_iff] at he
      rcases Sym2.mem_iff.mp hue with rfl | rfl
      · exact ⟨y, he.1, he.2⟩
      · exact ⟨x, he.1.symm, he.2.symm⟩

/-- The set of boundary vertices of `G` with respect to `T : V → Q` whose value under `T` equals
`j : Q`. -/
def boundaryVerticesOf (G : SimpleGraph V) {Q : Type*} (T : V → Q) (j : Q) : Set V :=
  G.boundaryVertices T ∩ T ⁻¹' {j}

/-- Definitional expansion of `SimpleGraph.boundaryVerticesOf`. -/
theorem boundaryVerticesOf_def (G : SimpleGraph V) {Q : Type*} (T : V → Q) (j : Q) :
    G.boundaryVerticesOf T j = G.boundaryVertices T ∩ T ⁻¹' {j} := rfl

/-- Membership characterization for `SimpleGraph.boundaryVerticesOf`. -/
@[simp, grind =]
theorem mem_boundaryVerticesOf_iff {G : SimpleGraph V} {Q : Type*} (T : V → Q) (j : Q) (u : V) :
    u ∈ G.boundaryVerticesOf T j ↔ u ∈ G.boundaryVertices T ∧ T u = j := Iff.rfl

/-- A vertex subset `H : Set V` is a boundary-hitting set of `G` with respect to `T : V → Q` if
every boundary edge of `G` has at least one endpoint in `H`. -/
def IsBoundaryHittingSet (G : SimpleGraph V) {Q : Type*} (T : V → Q) (H : Set V) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → T u ≠ T v → u ∈ H ∨ v ∈ H

/-- Definitional expansion of `SimpleGraph.IsBoundaryHittingSet`. -/
theorem isBoundaryHittingSet_def (G : SimpleGraph V) {Q : Type*} (T : V → Q) (H : Set V) :
    G.IsBoundaryHittingSet T H =
      (∀ ⦃u v : V⦄, G.Adj u v → T u ≠ T v → u ∈ H ∨ v ∈ H) := rfl

/-- Logical characterization of `SimpleGraph.IsBoundaryHittingSet`. -/
@[simp, grind =]
theorem isBoundaryHittingSet_iff (G : SimpleGraph V) {Q : Type*} (T : V → Q) (H : Set V) :
    G.IsBoundaryHittingSet T H ↔ ∀ ⦃u v : V⦄, G.Adj u v → T u ≠ T v → u ∈ H ∨ v ∈ H :=
  Iff.rfl

/-- A vertex subset `H` is a boundary-hitting set if and only if every edge `e ∈ G.boundaryEdges T`
contains at least one vertex in `H`. -/
theorem isBoundaryHittingSet_iff_boundaryEdges
    (G : SimpleGraph V) {Q : Type*} (T : V → Q) (H : Set V) :
    G.IsBoundaryHittingSet T H ↔ ∀ e ∈ G.boundaryEdges T, ∃ u ∈ e, u ∈ H := by
  constructor
  · intro hH e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [mk_mem_boundaryEdges_iff] at he
      rcases hH he.1 he.2 with hu | hv
      · exact ⟨u, Sym2.mem_mk_left u v, hu⟩
      · exact ⟨v, Sym2.mem_mk_right u v, hv⟩
  · intro he u v hadj hT
    obtain ⟨w, hw, hwH⟩ := he s(u, v) ((mk_mem_boundaryEdges_iff T u v).mpr ⟨hadj, hT⟩)
    rcases Sym2.mem_iff.mp hw with rfl | rfl
    · exact Or.inl hwH
    · exact Or.inr hwH

/-- The full set of boundary vertices `G.boundaryVertices T` is a boundary-hitting set. -/
theorem boundaryVertices_isBoundaryHittingSet (G : SimpleGraph V) {Q : Type*} (T : V → Q) :
    G.IsBoundaryHittingSet T (G.boundaryVertices T) :=
  fun _ v hadj hT ↦ Or.inl ⟨v, hadj, hT⟩

/-- When the color space `Q` has cardinality at most `2`, the monochromatic boundary slice
`G.boundaryVerticesOf T j` is a boundary-hitting set for every `j : Q`. -/
theorem boundaryVerticesOf_isBoundaryHittingSet (G : SimpleGraph V) {Q : Type*} [Fintype Q]
    (hQ : Fintype.card Q ≤ 2) (T : V → Q) (j : Q) :
    G.IsBoundaryHittingSet T (G.boundaryVerticesOf T j) := by
  classical
  intro u v hadj hT
  by_cases hu : T u = j
  · exact Or.inl ⟨⟨v, hadj, hT⟩, hu⟩
  · by_cases hv : T v = j
    · exact Or.inr ⟨⟨u, hadj.symm, hT.symm⟩, hv⟩
    · have hcard : ({j, T u, T v} : Finset Q).card ≤ 2 :=
        (Finset.card_le_univ _).trans hQ
      have h3 : ({j, T u, T v} : Finset Q).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [Ne.symm hu, Ne.symm hv]),
          Finset.card_pair hT]
      omega

/-- Any superset of a boundary-hitting set is again a boundary-hitting set. -/
theorem IsBoundaryHittingSet.mono {G : SimpleGraph V} {Q : Type*} {T : V → Q}
    {H₁ H₂ : Set V} (hH : G.IsBoundaryHittingSet T H₁) (hsub : H₁ ⊆ H₂) :
    G.IsBoundaryHittingSet T H₂ :=
  fun _ _ hadj hT ↦ (hH hadj hT).imp (fun hu ↦ hsub hu) (fun hv ↦ hsub hv)

/-! ### 3. Distance and Shortest-Path Boundary Lemmas -/

/-- Adjacent vertices differ in distance to any target vertex by at most `1`. -/
theorem dist_adj_le_succ {G : SimpleGraph V} {u v : V} (h : G.Adj u v) (w : V) :
    G.dist u w ≤ G.dist v w + 1 := by
  have htri := h.reachable.dist_triangle_left w
  rwa [dist_eq_one_iff_adj.mpr h, add_comm] at htri

private lemma exists_boundary_on_walk {G : SimpleGraph V} (hconn : G.Connected)
    {Q : Type*} (T : V → Q) {u v : V} (p : G.Walk u v) (hp : p.length = G.dist u v)
    (hT : T u ≠ T v) :
    ∃ x ∈ G.boundaryVerticesOf T (T u),
      G.dist u x + G.dist x v = G.dist u v ∧ 1 ≤ G.dist x v := by
  induction p with
  | nil => exact False.elim (hT rfl)
  | @cons u y v hadj q ih =>
    have hq : q.length = G.dist y v := by
      have h1 : G.dist y v ≤ q.length := dist_le q
      have h2 : G.dist u v ≤ G.dist y v + 1 := dist_adj_le_succ hadj v
      rw [Walk.length_cons] at hp
      omega
    classical
    by_cases hTy : T u = T y
    · obtain ⟨x, hx, hsum, h1⟩ := ih hq (hTy ▸ hT)
      refine ⟨x, hTy ▸ hx, ?_, h1⟩
      have hux : G.dist u x ≤ G.dist y x + 1 := dist_adj_le_succ hadj x
      have huv : G.dist u v ≤ G.dist u x + G.dist x v := hconn.dist_triangle
      rw [Walk.length_cons] at hp
      omega
    · refine ⟨u, ⟨⟨y, hadj, hTy⟩, rfl⟩, by simp, ?_⟩
      rw [Walk.length_cons] at hp
      omega

/-- In a connected graph `G`, if two vertices `u` and `v` have distinct colors under `T`, then
there is a boundary vertex `x` of color `T u` lying on a shortest path between `u` and `v` at
positive distance from `v`. -/
theorem Connected.exists_boundary_on_shortest_path {G : SimpleGraph V} (hconn : G.Connected)
    {Q : Type*} (T : V → Q) {u v : V} (hT : T u ≠ T v) :
    ∃ x ∈ G.boundaryVerticesOf T (T u),
      G.dist u x + G.dist x v = G.dist u v ∧ 1 ≤ G.dist x v := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
  exact exists_boundary_on_walk hconn T p hp hT

/-- In a connected graph `G`, if `T u ≠ T v`, then the monochromatic boundary slice
`G.boundaryVerticesOf T (T u)` is nonempty. -/
theorem Connected.boundaryVerticesOf_nonempty_of_ne {G : SimpleGraph V} (hconn : G.Connected)
    {Q : Type*} (T : V → Q) {u v : V} (hT : T u ≠ T v) :
    (G.boundaryVerticesOf T (T u)).Nonempty := by
  obtain ⟨x, hx, _⟩ := hconn.exists_boundary_on_shortest_path T hT
  exact ⟨x, hx⟩

/-- In a connected graph `G`, if `T u ≠ T v₀`, then for either color `j ∈ {T u, T v₀}` there
exists a boundary vertex `w ∈ G.boundaryVerticesOf T j` minimizing `G.dist u w`. -/
theorem Connected.exists_closest_boundaryVertex {G : SimpleGraph V} (hconn : G.Connected)
    {Q : Type*} (T : V → Q) {u v₀ : V} (hT : T u ≠ T v₀) (j : Q)
    (hj : j = T u ∨ j = T v₀) :
    ∃ w ∈ G.boundaryVerticesOf T j,
      ∀ w' ∈ G.boundaryVerticesOf T j, G.dist u w ≤ G.dist u w' := by
  have hne : (G.boundaryVerticesOf T j).Nonempty := by
    rcases hj with rfl | rfl
    · exact hconn.boundaryVerticesOf_nonempty_of_ne T hT
    · exact hconn.boundaryVerticesOf_nonempty_of_ne T hT.symm
  obtain ⟨a, ha, w, hw, hdist⟩ := exists_mem_setDist_eq (Set.singleton_nonempty u) hne
  rw [Set.mem_singleton_iff] at ha
  rw [ha] at hdist
  exact ⟨w, hw, fun w' hw' ↦ hdist.trans_le (setDist_le (Set.mem_singleton u) hw')⟩

/-- In a connected graph `G`, if `w ∈ G.boundaryVerticesOf T (T u)` minimizes `G.dist u w'` among
all boundary vertices of color `T u`, then `G.setDist {u} (G.boundaryVertices T) = G.dist u w`. -/
theorem Connected.setDist_boundaryVertices_eq_of_mem_boundaryVerticesOf
    {G : SimpleGraph V} (hconn : G.Connected) {Q : Type*} (T : V → Q) {u w : V}
    (hw : w ∈ G.boundaryVerticesOf T (T u))
    (hmin : ∀ w' ∈ G.boundaryVerticesOf T (T u), G.dist u w ≤ G.dist u w') :
    G.setDist {u} (G.boundaryVertices T) = G.dist u w := by
  refine le_antisymm (setDist_le (Set.mem_singleton u) hw.1) ?_
  obtain ⟨a, ha, w', hw', hdist⟩ :=
    exists_mem_setDist_eq (Set.singleton_nonempty u) ⟨w, hw.1⟩
  rw [Set.mem_singleton_iff] at ha
  rw [ha] at hdist
  rw [← hdist]
  classical
  by_cases hTw : T w' = T u
  · exact hmin w' ⟨hw', hTw⟩
  · obtain ⟨x, hx, hsum, _⟩ := hconn.exists_boundary_on_shortest_path T (Ne.symm hTw)
    exact (hmin x hx).trans (by omega)

/-! ### 4. Concrete Witnesses on Path Graphs -/

/-- Positive witness on `P₄`: for the alternating endpoint coloring `T(0) = T(3) = false`,
`T(1) = T(2) = true`, the endpoint pair `{0, 3}` is a boundary-hitting set. -/
theorem isBoundaryHittingSet_pathGraph_four_endpoints :
    (pathGraph 4).IsBoundaryHittingSet
      (fun i : Fin 4 ↦ decide (i.val = 1 ∨ i.val = 2)) {0, 3} := by
  intro u v hadj hT
  rw [pathGraph_adj] at hadj
  fin_cases u <;> fin_cases v <;> simp at hadj hT ⊢

/-- Negative witness on `P₄`: for the coloring `T(0) = T(3) = false`, `T(1) = T(2) = true`, the
singleton `{2}` is not a boundary-hitting set because it misses the boundary edge `{0, 1}`. -/
theorem not_isBoundaryHittingSet_pathGraph_four_singleton :
    ¬ (pathGraph 4).IsBoundaryHittingSet
      (fun i : Fin 4 ↦ decide (i.val = 1 ∨ i.val = 2)) {2} := by
  intro hH
  have hadj : (pathGraph 4).Adj 0 1 := by simp [pathGraph_adj]
  have hT : decide ((0 : Fin 4).val = 1 ∨ (0 : Fin 4).val = 2) ≠
      decide ((1 : Fin 4).val = 1 ∨ (1 : Fin 4).val = 2) := by decide
  rcases hH hadj hT with h | h <;> simp at h

/-- Exterior vertex neighborhood witness on `P₃`: the exterior neighborhood of `{0}` is `{1}`. -/
theorem vertexNeighborhood_pathGraph_three_zero :
    (pathGraph 3).vertexNeighborhood {0} = {1} := by
  ext v
  fin_cases v <;> simp [pathGraph_adj]

/-- Negative boundary-edge witness on `P₃`: when `T₃(0) = T₃(1) = true` and `T₃(2) = false`, the
edge `{0, 1}` is not a boundary edge. -/
theorem not_mem_boundaryEdges_pathGraph_three_zero_one :
    s((0 : Fin 3), 1) ∉
      (pathGraph 3).boundaryEdges (fun i : Fin 3 ↦ decide (i.val < 2)) := by
  simp

/-- Negative boundary-vertex witness on `P₃`: when `T₃(0) = T₃(1) = true` and `T₃(2) = false`,
vertex `0` is not a boundary vertex. -/
theorem not_mem_boundaryVertices_pathGraph_three_zero :
    (0 : Fin 3) ∉
      (pathGraph 3).boundaryVertices (fun i : Fin 3 ↦ decide (i.val < 2)) := by
  rintro ⟨v, hadj, hT⟩
  rw [pathGraph_adj] at hadj
  fin_cases v <;> simp at hadj hT

/-- Positive boundary-hitting witness on `P₃`: when `T₃(0) = T₃(1) = true` and `T₃(2) = false`,
the singleton `{1}` is a boundary-hitting set. -/
theorem isBoundaryHittingSet_pathGraph_three_singleton :
    (pathGraph 3).IsBoundaryHittingSet (fun i : Fin 3 ↦ decide (i.val < 2)) {1} := by
  intro u v hadj hT
  rw [pathGraph_adj] at hadj
  fin_cases u <;> fin_cases v <;> simp at hadj hT ⊢

/-- Negative boundary-hitting witness on `P₃`: when `T₃(0) = T₃(1) = true` and `T₃(2) = false`,
the singleton `{0}` is not a boundary-hitting set. -/
theorem not_isBoundaryHittingSet_pathGraph_three_zero :
    ¬ (pathGraph 3).IsBoundaryHittingSet (fun i : Fin 3 ↦ decide (i.val < 2)) {0} := by
  intro hH
  have hadj : (pathGraph 3).Adj 1 2 := by simp [pathGraph_adj]
  have hT : decide ((1 : Fin 3).val < 2) ≠ decide ((2 : Fin 3).val < 2) := by decide
  rcases hH hadj hT with h | h <;> simp at h

/-- Set-distance witness on `P₃`: when `T₃(0) = T₃(1) = true` and `T₃(2) = false`, the distance
from `{0}` to the boundary vertex set equals `1`. -/
theorem setDist_pathGraph_three_boundaryVertices :
    (pathGraph 3).setDist {0}
      ((pathGraph 3).boundaryVertices (fun i : Fin 3 ↦ decide (i.val < 2))) = 1 := by
  let T₃ : Fin 3 → Bool := fun i ↦ decide (i.val < 2)
  have hw : (1 : Fin 3) ∈ (pathGraph 3).boundaryVerticesOf T₃ (T₃ 0) :=
    ⟨⟨2, by simp [pathGraph_adj], by decide⟩, rfl⟩
  have hmin : ∀ w' ∈ (pathGraph 3).boundaryVerticesOf T₃ (T₃ 0),
      (pathGraph 3).dist 0 1 ≤ (pathGraph 3).dist 0 w' := by
    intro w' hw'
    have hadj01 : (pathGraph 3).Adj 0 1 := by simp [pathGraph_adj]
    rw [dist_eq_one_iff_adj.mpr hadj01]
    have hne : (0 : Fin 3) ≠ w' := by
      rintro rfl
      exact not_mem_boundaryVertices_pathGraph_three_zero hw'.1
    exact (connected_pathGraph_add_one 2).pos_dist_of_ne hne
  have heq :=
    (connected_pathGraph_add_one 2).setDist_boundaryVertices_eq_of_mem_boundaryVerticesOf T₃ hw hmin
  have hadj01 : (pathGraph 3).Adj 0 1 := by simp [pathGraph_adj]
  rwa [dist_eq_one_iff_adj.mpr hadj01] at heq

end SimpleGraph
