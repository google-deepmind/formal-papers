module

public import PaperLib.Geometry.DiscreteConformal.EuclideanTriangle
public import PaperLib.Geometry.DiscreteConformal.HyperbolicTriangle
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Combinatorial Triangulated Surfaces, Discrete Gauss--Bonnet, and Conformal Weights

This module formalizes finite connected closed combinatorial triangulated surfaces
$(M, \mathcal{T})$ with $\mathcal{T} = (V, E, F)$, canonical face-indexing and restriction maps,
the Euclidean and hyperbolic discrete Gauss--Bonnet formulas, connectedness rigidity,
opposite-vertex extraction, and discrete conformal weight / structure conditions bridging surface
triangulations to single-triangle Euclidean and hyperbolic geometry (`EuclidTriStructCond`,
`HyperTriStructCond`).

## Main declarations

* `DiscreteConformal.vertexLinkGraph`, `DiscreteConformal.TriangulatedSurface`: vertex-link simple
  graph and bundled combinatorial closed connected triangulated surface on a finite vertex type `V`
  with canonical `Sym2 V` edges, 3-element `Finset V` faces, and connected vertex links.
* `DiscreteConformal.TriangulatedSurface.graph`,
  `DiscreteConformal.TriangulatedSurface.graph_adj_iff`,
  `DiscreteConformal.TriangulatedSurface.vertexLink`,
  `DiscreteConformal.TriangulatedSurface.vertexLink_connected`,
  `DiscreteConformal.TriangulatedSurface.vertexLink_degree_eq_two`,
  `DiscreteConformal.TriangulatedSurface.eulerChar`,
  `DiscreteConformal.TriangulatedSurface.two_mul_edges_eq_three_mul_faces`,
  `DiscreteConformal.TriangulatedSurface.facesAt_card_eq_degree`: 1-skeleton graph, 2-regular
  connected vertex-link cycle, Euler characteristic $\chi(M) = |V| - |E| + |F|$, double-counting
  $2|E| = 3|F|$, and vertex-degree identities.
* `DiscreteConformal.faceVerts`, `DiscreteConformal.faceVerts_equiv_perm`,
  `DiscreteConformal.face_symmetric_eq`, `DiscreteConformal.cornerAngle`,
  `DiscreteConformal.triVert`, `DiscreteConformal.triEdge`: canonical `Fin 3 ↪ V` triangle
  indexing and restriction of vertex and edge functions to a face.
* `DiscreteConformal.TriangulatedSurface.coneAngle`,
  `DiscreteConformal.TriangulatedSurface.combinatorialCurvature`,
  `DiscreteConformal.TriangulatedSurface.sum_combinatorialCurvature_eq_two_pi_eulerChar_add_defect`,
  `DiscreteConformal.TriangulatedSurface.sum_combinatorialCurvature_eq_two_pi_eulerChar`:
  general (area-defect) and Euclidean discrete Gauss--Bonnet identities.
* `DiscreteConformal.TriangulatedSurface.exists_const_of_eq_on_edges`,
  `DiscreteConformal.TriangulatedSurface.exists_const_of_eq_on_faces`,
  `DiscreteConformal.TriangulatedSurface.exists_opposite_vertices`,
  `DiscreteConformal.TriangulatedSurface.oppositeVerts`,
  `DiscreteConformal.TriangulatedSurface.four_le_card_verts`: connectedness rigidity and
  opposite-vertex extraction for adjacent triangles sharing an edge.
* `DiscreteConformal.IsBinaryWeight`, `DiscreteConformal.IsStructCond`,
  `DiscreteConformal.IsStructCond.euclidTriStructCond`,
  `DiscreteConformal.IsStructCond.hyperTriStructCond`,
  `DiscreteConformal.IsTangentialCirclePacking`, `DiscreteConformal.IsThurstonCirclePacking`,
  `DiscreteConformal.IsGeneralizedThurstonCirclePacking`,
  `DiscreteConformal.IsInversiveDistanceCirclePacking`, `DiscreteConformal.IsVertexScaling`:
  discrete conformal weights, circle-packing and vertex-scaling families, and single-triangle
  structure-condition bridges.
* `DiscreteConformal.tetrahedronSurface`, `DiscreteConformal.tetrahedronSurface_eulerChar`,
  `DiscreteConformal.not_exists_surface_openTetrahedronFaces`,
  `DiscreteConformal.not_exists_surface_pinchedTwoTetrahedra`: concrete `Fin 4` tetrahedron witness
  and non-manifold / pinched-vertex / structure-condition sharpness counterexamples.

## References

* Zhong-Heng Tan, Tiexiang Li, Wen-Wei Lin, Shing-Tung Yau, *A Robust Hessian-based Trust Region
  Algorithm for Spherical Conformal Parameterizations*, arXiv:2311.18474 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace DiscreteConformal

/-! ### Triangulated Surfaces, 1-Skeleton, and Combinatorial Euler/Degree Identities -/

section SurfaceDefinition

/-- The vertex-link simple graph at a vertex $v \in V$ for an edge finset `edges` and face finset
`faces`: its vertices are the incident neighbors $\{w \in V \mid \{v, w\} \in E\}$, and two
distinct neighbors $a \ne b$ are adjacent iff $\{v, a, b\} \in F$. -/
def vertexLinkGraph {V : Type*} [DecidableEq V] (edges : Finset (Sym2 V))
    (faces : Finset (Finset V)) (v : V) : SimpleGraph {w : V // s(v, w) ∈ edges} where
  Adj a b := a ≠ b ∧ ({v, a.val, b.val} : Finset V) ∈ faces
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by
    convert h.2 using 1
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =]
lemma vertexLinkGraph_adj_iff {V : Type*} [DecidableEq V] (edges : Finset (Sym2 V))
    (faces : Finset (Finset V)) (v : V) (a b : {w : V // s(v, w) ∈ edges}) :
    (vertexLinkGraph edges faces v).Adj a b ↔ a ≠ b ∧ ({v, a.val, b.val} : Finset V) ∈ faces :=
  Iff.rfl

/-- Decidable adjacency instance for `vertexLinkGraph`. -/
instance instDecidableRelVertexLinkGraphAdj {V : Type*} [DecidableEq V] (edges : Finset (Sym2 V))
    (faces : Finset (Finset V)) (v : V) : DecidableRel (vertexLinkGraph edges faces v).Adj :=
  fun a b ↦ inferInstanceAs (Decidable (a ≠ b ∧ ({v, a.val, b.val} : Finset V) ∈ faces))

/-- A finite combinatorial triangulation $\mathcal{T} = (V, E, F)$ of a connected closed surface
on vertex set $V$. Edges are canonical unordered non-diagonal pairs in `Sym2 V`, triangular faces
are canonical unordered 3-element subsets in `Finset V`, every face boundary lies in `edges`,
every edge is incident to exactly two faces, every vertex lies in at least one face, the
1-skeleton graph is connected, and the vertex link at every vertex is connected (excluding pinched
pseudo-manifolds where multiple cones share a vertex). -/
@[ext]
structure TriangulatedSurface (V : Type*) [Fintype V] [DecidableEq V] where
  /-- The finite set of unoriented edges $\{i, j\} \in E$. -/
  edges : Finset (Sym2 V)
  /-- The finite set of unoriented triangular faces $\{i, j, k\} \in F$. -/
  faces : Finset (Finset V)
  /-- Every edge joins two distinct vertices (no self-loops). -/
  edge_not_isDiag : ∀ e ∈ edges, ¬ e.IsDiag
  /-- Every triangular face consists of exactly three distinct vertices. -/
  face_card : ∀ f ∈ faces, f.card = 3
  /-- Every pair of distinct vertices in a face forms an edge of the triangulation. -/
  edge_mem_of_face : ∀ f ∈ faces, ∀ i ∈ f, ∀ j ∈ f, i ≠ j → s(i, j) ∈ edges
  /-- Closed 2-manifold edge condition: every edge is incident to exactly two faces. -/
  edge_incident_two_faces : ∀ e ∈ edges, (faces.filter (fun f ↦ ∀ v ∈ e, v ∈ f)).card = 2
  /-- Every vertex belongs to at least one triangular face (no isolated vertices). -/
  vertex_in_face : ∀ v : V, ∃ f ∈ faces, v ∈ f
  /-- The 1-skeleton of the triangulation is connected (which also implies `Nonempty V`). -/
  connected : (SimpleGraph.fromEdgeSet (edges : Set (Sym2 V))).Connected
  /-- Closed 2-manifold vertex-link condition: the link graph at every vertex is connected. -/
  vertex_link_connected : ∀ v : V, (vertexLinkGraph edges faces v).Connected

namespace TriangulatedSurface

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The 1-skeleton simple graph of a triangulated surface. -/
def graph (T : TriangulatedSurface V) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (T.edges : Set (Sym2 V))

lemma graph_def (T : TriangulatedSurface V) :
    T.graph = SimpleGraph.fromEdgeSet (T.edges : Set (Sym2 V)) := rfl

/-- The 1-skeleton graph of a triangulated surface is connected. -/
lemma graph_connected (T : TriangulatedSurface V) : T.graph.Connected := T.connected

/-- The vertex-link simple graph at a vertex `v` of a triangulated surface `T`. -/
def vertexLink (T : TriangulatedSurface V) (v : V) : SimpleGraph {w : V // s(v, w) ∈ T.edges} :=
  vertexLinkGraph T.edges T.faces v

lemma vertexLink_def (T : TriangulatedSurface V) (v : V) :
    T.vertexLink v = vertexLinkGraph T.edges T.faces v := rfl

@[simp, grind =]
lemma vertexLink_adj_iff (T : TriangulatedSurface V) (v : V)
    (a b : {w : V // s(v, w) ∈ T.edges}) :
    (T.vertexLink v).Adj a b ↔ a ≠ b ∧ ({v, a.val, b.val} : Finset V) ∈ T.faces :=
  Iff.rfl

/-- Decidable adjacency instance for `TriangulatedSurface.vertexLink`. -/
instance instDecidableRelVertexLinkAdj (T : TriangulatedSurface V) (v : V) :
    DecidableRel (T.vertexLink v).Adj :=
  instDecidableRelVertexLinkGraphAdj T.edges T.faces v

/-- The vertex-link graph at every vertex of a triangulated surface is connected. -/
lemma vertexLink_connected (T : TriangulatedSurface V) (v : V) : (T.vertexLink v).Connected :=
  T.vertex_link_connected v

/-- Two vertices belonging to an edge of the triangulation are distinct. -/
lemma ne_of_mem_edges (T : TriangulatedSurface V) {i j : V} (h : s(i, j) ∈ T.edges) : i ≠ j :=
  fun hij ↦ T.edge_not_isDiag s(i, j) h (Sym2.mk_isDiag_iff.mpr hij)

@[simp]
lemma not_diag_mem_edges (T : TriangulatedSurface V) (i : V) : s(i, i) ∉ T.edges :=
  fun h ↦ T.ne_of_mem_edges h rfl

@[simp, grind =]
lemma graph_adj_iff (T : TriangulatedSurface V) (i j : V) :
    T.graph.Adj i j ↔ s(i, j) ∈ T.edges := by
  rw [graph_def, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, T.ne_of_mem_edges h⟩⟩

/-- Decidable adjacency instance for the 1-skeleton of a triangulated surface. -/
instance instDecidableRelGraphAdj (T : TriangulatedSurface V) : DecidableRel T.graph.Adj :=
  fun i j ↦ decidable_of_iff (s(i, j) ∈ T.edges) (T.graph_adj_iff i j).symm

/-- The vertex set of a triangulated surface is nonempty. -/
lemma nonempty (T : TriangulatedSurface V) : Nonempty V := T.connected.nonempty

/-- The finite set of triangular faces incident to an edge `e`. -/
def incidentFaces (T : TriangulatedSurface V) (e : Sym2 V) : Finset (Finset V) :=
  T.faces.filter (fun f ↦ ∀ v ∈ e, v ∈ f)

lemma incidentFaces_def (T : TriangulatedSurface V) (e : Sym2 V) :
    T.incidentFaces e = T.faces.filter (fun f ↦ ∀ v ∈ e, v ∈ f) := rfl

@[simp, grind =]
lemma mem_incidentFaces_iff (T : TriangulatedSurface V) (e : Sym2 V) (f : Finset V) :
    f ∈ T.incidentFaces e ↔ f ∈ T.faces ∧ ∀ v ∈ e, v ∈ f := by
  simp [incidentFaces]

@[simp]
lemma card_incidentFaces (T : TriangulatedSurface V) {e : Sym2 V} (he : e ∈ T.edges) :
    (T.incidentFaces e).card = 2 :=
  T.edge_incident_two_faces e he

/-- The finite set of triangular faces containing a vertex `v`. -/
def facesAt (T : TriangulatedSurface V) (v : V) : Finset (Finset V) :=
  T.faces.filter (fun f ↦ v ∈ f)

lemma facesAt_def (T : TriangulatedSurface V) (v : V) :
    T.facesAt v = T.faces.filter (fun f ↦ v ∈ f) := rfl

@[simp, grind =]
lemma mem_facesAt_iff (T : TriangulatedSurface V) (v : V) (f : Finset V) :
    f ∈ T.facesAt v ↔ f ∈ T.faces ∧ v ∈ f := by
  simp [facesAt]

/-- Every triangulated surface has at least one triangular face. -/
lemma faces_nonempty (T : TriangulatedSurface V) : T.faces.Nonempty := by
  obtain ⟨v⟩ := T.nonempty
  obtain ⟨f, hf, _⟩ := T.vertex_in_face v
  exact ⟨f, hf⟩

/-- Every triangulated surface has at least one edge. -/
lemma edges_nonempty (T : TriangulatedSurface V) : T.edges.Nonempty := by
  obtain ⟨f, hf⟩ := T.faces_nonempty
  obtain ⟨a, b, c, hab, _, _, rfl⟩ := Finset.card_eq_three.mp (T.face_card f hf)
  exact ⟨s(a, b), T.edge_mem_of_face {a, b, c} hf a (by simp) b (by simp) hab⟩

/-- Every edge of a triangulated surface is contained in at least one triangular face. -/
lemma exists_face_of_mem_edges (T : TriangulatedSurface V) {e : Sym2 V} (he : e ∈ T.edges) :
    ∃ f ∈ T.faces, ∀ v ∈ e, v ∈ f := by
  have hne : (T.incidentFaces e).Nonempty := by
    rw [← Finset.card_pos, T.card_incidentFaces he]
    omega
  obtain ⟨f, hf⟩ := hne
  exact ⟨f, (T.mem_incidentFaces_iff e f).mp hf⟩

/-- The edge set of a triangulated surface coincides with the edge finset of its 1-skeleton. -/
@[simp, grind =]
lemma graph_edgeFinset (T : TriangulatedSurface V) : T.graph.edgeFinset = T.edges := by
  ext e
  induction e using Sym2.ind with
  | _ a b => simp [SimpleGraph.mem_edgeFinset]

/-- The Euler characteristic $\chi(M) = |V| - |E| + |F|$ of a triangulated surface. -/
def eulerChar (T : TriangulatedSurface V) : ℤ :=
  (Fintype.card V : ℤ) - (T.edges.card : ℤ) + (T.faces.card : ℤ)

lemma eulerChar_def (T : TriangulatedSurface V) :
    T.eulerChar = (Fintype.card V : ℤ) - (T.edges.card : ℤ) + (T.faces.card : ℤ) := rfl

private lemma filter_edges_in_face_card (T : TriangulatedSurface V) {f : Finset V}
    (hf : f ∈ T.faces) :
    (T.edges.filter (fun e ↦ ∀ v ∈ e, v ∈ f)).card = 3 := by
  obtain ⟨a, b, c, hab, hac, hbc, hfeq⟩ := Finset.card_eq_three.mp (T.face_card f hf)
  have hset : T.edges.filter (fun e ↦ ∀ v ∈ e, v ∈ f) = {s(a, b), s(a, c), s(b, c)} := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨he, hsub⟩
        have hxy : x ≠ y := T.ne_of_mem_edges he
        have hx : x = a ∨ x = b ∨ x = c := by simpa [hfeq] using hsub x (Sym2.mem_mk_left x y)
        have hy : y = a ∨ y = b ∨ y = c := by simpa [hfeq] using hsub y (Sym2.mem_mk_right x y)
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        all_goals first | exact absurd rfl hxy | exact Or.inl rfl | exact Or.inl Sym2.eq_swap |
          exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inl Sym2.eq_swap) |
          exact Or.inr (Or.inr rfl) | exact Or.inr (Or.inr Sym2.eq_swap)
      · rintro (heq | heq | heq) <;> rw [heq] <;>
          first
          | exact ⟨T.edge_mem_of_face f hf a (by simp [hfeq]) b (by simp [hfeq]) hab, fun v hv ↦
              by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> simp [hfeq]⟩
          | exact ⟨T.edge_mem_of_face f hf a (by simp [hfeq]) c (by simp [hfeq]) hac, fun v hv ↦
              by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> simp [hfeq]⟩
          | exact ⟨T.edge_mem_of_face f hf b (by simp [hfeq]) c (by simp [hfeq]) hbc, fun v hv ↦
              by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> simp [hfeq]⟩
  have hne₁ : s(a, b) ≠ s(a, c) := fun h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨_, h1⟩ | ⟨h1, _⟩ <;> [exact hbc h1; exact hac h1]
  have hne₂ : s(a, b) ≠ s(b, c) := fun h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hab h1; exact hac h1]
  have hne₃ : s(a, c) ≠ s(b, c) := fun h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h1⟩ <;> [exact hab h1; exact hbc h1.symm]
  rw [hset, Finset.card_insert_of_notMem (by simp [hne₁, hne₂]),
    Finset.card_insert_of_notMem (by simp [hne₃]), Finset.card_singleton]

private lemma sum_filter_card_comm {α β : Type*} (s : Finset α) (t : Finset β)
    (p : α → β → Prop) [DecidableRel p] :
    ∑ a ∈ s, (t.filter (p a)).card = ∑ b ∈ t, (s.filter (fun a ↦ p a b)).card := by
  simp_rw [Finset.card_filter]
  exact Finset.sum_comm

/-- Closed-surface combinatorial double-counting identity: $2|E| = 3|F|$. -/
theorem two_mul_edges_eq_three_mul_faces (T : TriangulatedSurface V) :
    2 * T.edges.card = 3 * T.faces.card := by
  classical
  have hcomm := sum_filter_card_comm T.edges T.faces (fun e f ↦ ∀ v ∈ e, v ∈ f)
  have hleft : ∑ e ∈ T.edges, (T.faces.filter (fun f ↦ ∀ v ∈ e, v ∈ f)).card =
      2 * T.edges.card := by
    rw [Finset.sum_congr rfl fun e he ↦ T.edge_incident_two_faces e he,
      Finset.sum_const, smul_eq_mul, mul_comm]
  have hright : ∑ f ∈ T.faces, (T.edges.filter (fun e ↦ ∀ v ∈ e, v ∈ f)).card =
      3 * T.faces.card := by
    rw [Finset.sum_congr rfl fun f hf ↦ T.filter_edges_in_face_card hf,
      Finset.sum_const, smul_eq_mul, mul_comm]
  omega

/-- On any closed triangulated surface, $2\chi(M) = 2|V| - |F|$. -/
lemma two_mul_eulerChar_eq (T : TriangulatedSurface V) :
    2 * T.eulerChar = 2 * (Fintype.card V : ℤ) - (T.faces.card : ℤ) := by
  have h : 2 * (T.edges.card : ℤ) = 3 * (T.faces.card : ℤ) := by
    exact_mod_cast T.two_mul_edges_eq_three_mul_faces
  rw [eulerChar_def]; omega

/-- Real-cast form of $2\chi(M) = 2|V| - |F|$ on a closed triangulated surface. -/
lemma two_mul_eulerChar_cast_real (T : TriangulatedSurface V) :
    2 * (T.eulerChar : ℝ) = 2 * (Fintype.card V : ℝ) - (T.faces.card : ℝ) := by
  have h := congr_arg (Int.cast : ℤ → ℝ) T.two_mul_eulerChar_eq
  push_cast at h
  exact h

/-- On any closed triangulated surface, $3\chi(M) = 3|V| - |E|$. -/
lemma three_mul_eulerChar_eq (T : TriangulatedSurface V) :
    3 * T.eulerChar = 3 * (Fintype.card V : ℤ) - (T.edges.card : ℤ) := by
  have h : 2 * (T.edges.card : ℤ) = 3 * (T.faces.card : ℤ) := by
    exact_mod_cast T.two_mul_edges_eq_three_mul_faces
  rw [eulerChar_def]; omega

/-- The degree of every vertex in the 1-skeleton is at most $|V| - 1$. -/
theorem vertex_degree_le_card_sub_one (T : TriangulatedSurface V) (v : V) :
    T.graph.degree v ≤ Fintype.card V - 1 :=
  Nat.le_sub_one_of_lt (T.graph.degree_lt_card_verts v)

private lemma filter_edges_at_vertex_card (T : TriangulatedSurface V) (v : V) :
    (T.edges.filter (fun e ↦ v ∈ e)).card = T.graph.degree v := by
  rw [SimpleGraph.degree, ← Finset.card_bij (fun w _ ↦ s(v, w))]
  · intro w hw
    exact Finset.mem_filter.mpr
      ⟨(T.graph_adj_iff v w).mp ((SimpleGraph.mem_neighborFinset T.graph v w).mp hw),
        Sym2.mem_mk_left v w⟩
  · intro w₁ hw₁ w₂ hw₂ hEq
    have hne₁ : v ≠ w₁ := T.graph.ne_of_adj ((SimpleGraph.mem_neighborFinset T.graph v w₁).mp hw₁)
    rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨_, h⟩
    · exact h
    · exact absurd h.symm hne₁
  · intro e he
    rcases Finset.mem_filter.mp he with ⟨heE, hve⟩
    induction e using Sym2.ind with
    | _ x y =>
      rcases Sym2.mem_iff.mp hve with rfl | rfl
      · exact ⟨y, (SimpleGraph.mem_neighborFinset T.graph v y).mpr
          ((T.graph_adj_iff v y).mpr heE), rfl⟩
      · refine ⟨x, (SimpleGraph.mem_neighborFinset T.graph v x).mpr
          ((T.graph_adj_iff v x).mpr ?_), Sym2.eq_swap⟩
        rwa [Sym2.eq_swap]

private lemma filter_edges_at_vertex_in_face_card (T : TriangulatedSurface V) (v : V)
    {f : Finset V} (hf : f ∈ T.facesAt v) :
    ((T.edges.filter (fun e ↦ v ∈ e)).filter (fun e ↦ ∀ u ∈ e, u ∈ f)).card = 2 := by
  rcases (T.mem_facesAt_iff v f).mp hf with ⟨hfF, hvf⟩
  obtain ⟨a, b, hab, herase⟩ := Finset.card_eq_two.mp
    (by rw [Finset.card_erase_of_mem hvf, T.face_card f hfF])
  have ha_mem : a ∈ f := Finset.mem_of_mem_erase (herase ▸ Finset.mem_insert_self a {b})
  have hb_mem : b ∈ f :=
    Finset.mem_of_mem_erase (herase ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  have hva : v ≠ a := (Finset.ne_of_mem_erase (herase ▸ Finset.mem_insert_self a {b})).symm
  have hvb : v ≠ b :=
    (Finset.ne_of_mem_erase (herase ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).symm
  have hset : (T.edges.filter (fun e ↦ v ∈ e)).filter (fun e ↦ ∀ u ∈ e, u ∈ f) =
      {s(v, a), s(v, b)} := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨heE, hve⟩, hsub⟩
        have hxy : x ≠ y := T.ne_of_mem_edges heE
        rcases Sym2.mem_iff.mp hve with rfl | rfl
        · have hy : y ∈ f.erase v :=
            Finset.mem_erase.mpr ⟨hxy.symm, hsub y (Sym2.mem_mk_right v y)⟩
          rw [herase, Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
        · have hx : x ∈ f.erase v :=
            Finset.mem_erase.mpr ⟨hxy, hsub x (Sym2.mem_mk_left x v)⟩
          rw [herase, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> [exact Or.inl Sym2.eq_swap; exact Or.inr Sym2.eq_swap]
      · rintro (heq | heq) <;> rw [heq]
        · refine ⟨⟨T.edge_mem_of_face f hfF v hvf a ha_mem hva, Sym2.mem_mk_left v a⟩,
            fun u hu ↦ by rcases Sym2.mem_iff.mp hu with rfl | rfl <;> assumption⟩
        · refine ⟨⟨T.edge_mem_of_face f hfF v hvf b hb_mem hvb, Sym2.mem_mk_left v b⟩,
            fun u hu ↦ by rcases Sym2.mem_iff.mp hu with rfl | rfl <;> assumption⟩
  have hne : s(v, a) ≠ s(v, b) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨_, h1⟩ | ⟨h1, _⟩ <;> [exact hab h1; exact hvb h1]
  rw [hset, Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]

/-- On a closed triangulated surface, the number of faces incident to a vertex equals its degree
in the 1-skeleton. -/
theorem facesAt_card_eq_degree (T : TriangulatedSurface V) (v : V) :
    (T.facesAt v).card = T.graph.degree v := by
  classical
  let Ev := T.edges.filter (fun e ↦ v ∈ e)
  have hcomm := sum_filter_card_comm Ev (T.facesAt v) (fun e f ↦ ∀ u ∈ e, u ∈ f)
  have hleft : ∑ e ∈ Ev, ((T.facesAt v).filter (fun f ↦ ∀ u ∈ e, u ∈ f)).card = 2 * Ev.card := by
    trans ∑ e ∈ Ev, (T.faces.filter (fun f ↦ ∀ u ∈ e, u ∈ f)).card
    · refine Finset.sum_congr rfl fun e he ↦ congrArg Finset.card ?_
      have hve : v ∈ e := (Finset.mem_filter.mp he).2
      ext f
      simp only [Finset.mem_filter, mem_facesAt_iff]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2 v hve⟩, h.2⟩⟩
    · rw [Finset.sum_congr rfl fun e he ↦ T.edge_incident_two_faces e (Finset.mem_filter.mp he).1,
        Finset.sum_const, smul_eq_mul, mul_comm]
  have hright : ∑ f ∈ T.facesAt v, (Ev.filter (fun e ↦ ∀ u ∈ e, u ∈ f)).card =
      2 * (T.facesAt v).card := by
    rw [Finset.sum_congr rfl fun f hf ↦ T.filter_edges_at_vertex_in_face_card v hf,
      Finset.sum_const, smul_eq_mul, mul_comm]
  have hEv : Ev.card = T.graph.degree v := T.filter_edges_at_vertex_card v
  omega

/-- The number of triangular faces incident to any vertex is at most $|V| - 1$. -/
theorem faces_at_vertex_card_le (T : TriangulatedSurface V) (v : V) :
    (T.facesAt v).card ≤ Fintype.card V - 1 := by
  rw [T.facesAt_card_eq_degree v]
  exact T.vertex_degree_le_card_sub_one v

end TriangulatedSurface

end SurfaceDefinition

/-! ### Canonical Face-Indexing and Restriction Maps -/

section FaceIndexing

variable {V : Type*}

/-- Canonical vertex-indexing embedding `Fin 3 ↪ V` for any 3-element face `f : Finset V`. -/
noncomputable def faceVerts (f : Finset V) (hf : f.card = 3) : Fin 3 ↪ V :=
  (Fintype.equivFinOfCardEq (α := {v : V // v ∈ f}) (n := 3)
    (by rw [Fintype.card_coe, hf])).symm.toEmbedding.trans (Function.Embedding.subtype _)

/-- Every indexed vertex of `faceVerts f hf` belongs to the face `f`. -/
lemma faceVerts_mem (f : Finset V) (hf : f.card = 3) (k : Fin 3) :
    faceVerts f hf k ∈ f :=
  ((Fintype.equivFinOfCardEq (α := {v : V // v ∈ f}) (n := 3)
    (by rw [Fintype.card_coe, hf])).symm k).property

/-- The image of `faceVerts f hf` over `Fin 3` is precisely the face `f`. -/
@[simp, grind =]
lemma image_faceVerts [DecidableEq V] (f : Finset V) (hf : f.card = 3) :
    Finset.univ.image (faceVerts f hf) = f := by
  ext v
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, rfl⟩; exact faceVerts_mem f hf k
  · intro hv
    let e : {x : V // x ∈ f} ≃ Fin 3 :=
      Fintype.equivFinOfCardEq (α := {x : V // x ∈ f}) (n := 3) (by rw [Fintype.card_coe, hf])
    refine ⟨e ⟨v, hv⟩, ?_⟩
    change (e.symm (e ⟨v, hv⟩)).val = v
    simp

/-- A 3-element face equals the unordered triple of its `faceVerts` vertices. -/
lemma face_eq_triple_faceVerts [DecidableEq V] (f : Finset V) (hf : f.card = 3) :
    f = {faceVerts f hf 0, faceVerts f hf 1, faceVerts f hf 2} := by
  calc
    f = Finset.univ.image (faceVerts f hf) := (image_faceVerts f hf).symm
    _ = {faceVerts f hf 0, faceVerts f hf 1, faceVerts f hf 2} := by
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.exists_fin_succ, Fin.isValue, Fin.exists_fin_zero,
        or_false, eq_comm]
      exact Iff.rfl

/-- Any two triangle-indexing embeddings `Fin 3 ↪ V` with the same image `f` differ by a
permutation in `Equiv.Perm (Fin 3)`. -/
theorem faceVerts_equiv_perm [DecidableEq V] {f : Finset V} (g₁ g₂ : Fin 3 ↪ V)
    (h₁ : Finset.univ.image g₁ = f) (h₂ : Finset.univ.image g₂ = f) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ k : Fin 3, g₁ (σ k) = g₂ k := by
  have hmem₁ : ∀ k : Fin 3, g₁ k ∈ f := fun k ↦ h₁ ▸ Finset.mem_image_of_mem g₁ (Finset.mem_univ k)
  have hmem₂ : ∀ k : Fin 3, g₂ k ∈ f := fun k ↦ h₂ ▸ Finset.mem_image_of_mem g₂ (Finset.mem_univ k)
  let e₁ : Fin 3 ≃ {v : V // v ∈ f} := Equiv.ofBijective (fun k ↦ ⟨g₁ k, hmem₁ k⟩)
    ⟨fun a b hab ↦ g₁.injective (congrArg Subtype.val hab), fun ⟨v, hv⟩ ↦ by
      rw [← h₁, Finset.mem_image] at hv
      obtain ⟨k, _, hk⟩ := hv
      exact ⟨k, Subtype.ext hk⟩⟩
  let e₂ : Fin 3 ≃ {v : V // v ∈ f} := Equiv.ofBijective (fun k ↦ ⟨g₂ k, hmem₂ k⟩)
    ⟨fun a b hab ↦ g₂.injective (congrArg Subtype.val hab), fun ⟨v, hv⟩ ↦ by
      rw [← h₂, Finset.mem_image] at hv
      obtain ⟨k, _, hk⟩ := hv
      exact ⟨k, Subtype.ext hk⟩⟩
  exact ⟨e₂.trans e₁.symm, fun k ↦ congrArg Subtype.val (e₁.apply_symm_apply (e₂ k))⟩

/-- Summing a function over `Fin 3` via `faceVerts` equals summing over the face `f`. -/
lemma sum_faceVerts_eq {M : Type*} [AddCommMonoid M] (f : Finset V) (hf : f.card = 3) (h : V → M) :
    ∑ k : Fin 3, h (faceVerts f hf k) = ∑ v ∈ f, h v := by
  classical
  conv_rhs => rw [← image_faceVerts f hf]
  rw [Finset.sum_image (fun a _ b _ hab ↦ (faceVerts f hf).injective hab)]

/-- Summing a face-dependent function over `Fin 3` via `faceVerts` equals summing over
`f.attach`. -/
lemma sum_faceVerts_attach_eq {M : Type*} [AddCommMonoid M] (f : Finset V) (hf : f.card = 3)
    (h : ∀ v ∈ f, M) :
    ∑ k : Fin 3, h (faceVerts f hf k) (faceVerts_mem f hf k) =
      ∑ v ∈ f.attach, h v.val v.property := by
  classical
  have h1 :
      ∑ k : Fin 3, h (faceVerts f hf k) (faceVerts_mem f hf k) =
        ∑ k : Fin 3, (if hv : faceVerts f hf k ∈ f then h (faceVerts f hf k) hv else 0) :=
    Finset.sum_congr rfl fun k _ ↦ (dite_eq_left (faceVerts_mem f hf k)).symm
  rw [h1, sum_faceVerts_eq f hf (fun v ↦ if hv : v ∈ f then h v hv else 0), ← Finset.sum_attach]
  exact Finset.sum_congr rfl fun v _ ↦ dite_eq_left v.property

/-- A 3-argument function symmetric in all permutations of its arguments evaluates identically on
any two embeddings `Fin 3 ↪ V` with the same image. -/
theorem face_symmetric_eq [DecidableEq V] {α : Type*} (Φ : V → V → V → α)
    (hswap12 : ∀ a b c, Φ a b c = Φ b a c) (hswap23 : ∀ a b c, Φ a b c = Φ a c b)
    {f : Finset V} (g₁ g₂ : Fin 3 ↪ V)
    (h₁ : Finset.univ.image g₁ = f) (h₂ : Finset.univ.image g₂ = f) :
    Φ (g₁ 0) (g₁ 1) (g₁ 2) = Φ (g₂ 0) (g₂ 1) (g₂ 2) := by
  obtain ⟨σ, hσ⟩ := faceVerts_equiv_perm g₁ g₂ h₁ h₂
  rw [← hσ 0, ← hσ 1, ← hσ 2]
  have h01 := σ.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  have h02 := σ.injective.ne (by decide : (0 : Fin 3) ≠ 2)
  have h12 := σ.injective.ne (by decide : (1 : Fin 3) ≠ 2)
  revert h01 h02 h12
  generalize σ 0 = a, σ 1 = b, σ 2 = c
  fin_cases a <;> fin_cases b <;> fin_cases c <;> intros <;>
    (try contradiction) <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · exact hswap23 _ _ _
  · exact hswap12 _ _ _
  · rw [hswap12 (g₁ 0), hswap23 (g₁ 1)]
  · rw [hswap23 (g₁ 0), hswap12 (g₁ 0)]
  · rw [hswap12 (g₁ 0), hswap23 (g₁ 1), hswap12 (g₁ 1)]

/-- Canonical corner angle $\theta_i^{jk}$ at vertex $i \in f$ in an unordered 3-element face $f$,
extracted from a corner-angle function $\alpha : V \to V \to V \to \beta$ symmetric in its
last two arguments. -/
noncomputable def cornerAngle [DecidableEq V] {β : Type*} (α : V → V → V → β) (f : Finset V)
    (hf : f.card = 3) (i : V) (hi : i ∈ f) : β :=
  let e : Fin 2 ≃ {v : V // v ∈ f.erase i} :=
    (Fintype.equivFinOfCardEq (α := {v : V // v ∈ f.erase i}) (n := 2)
      (by rw [Fintype.card_coe, Finset.card_erase_of_mem hi, hf])).symm
  α i (e 0).val (e 1).val

/-- On an unordered triple `{i, j, k}` with pairwise distinct vertices, `cornerAngle` evaluates to
$\alpha(i, j, k)$ whenever $\alpha$ is symmetric in its last two arguments. -/
lemma cornerAngle_triple [DecidableEq V] {β : Type*} {α : V → V → V → β}
    (hsym : ∀ u v w, α u v w = α u w v) {i j k : V} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hf : ({i, j, k} : Finset V).card = 3) (hi : i ∈ ({i, j, k} : Finset V)) :
    cornerAngle α {i, j, k} hf i hi = α i j k := by
  dsimp only [cornerAngle]
  set e : Fin 2 ≃ {v : V // v ∈ ({i, j, k} : Finset V).erase i} :=
    (Fintype.equivFinOfCardEq (α := {v : V // v ∈ ({i, j, k} : Finset V).erase i}) (n := 2)
      (by rw [Fintype.card_coe, Finset.card_erase_of_mem hi, hf])).symm
  have herase : ({i, j, k} : Finset V).erase i = {j, k} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hxi, rfl | rfl | rfl⟩
      · exact absurd rfl hxi
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨hij.symm, Or.inr (Or.inl rfl)⟩
      · exact ⟨hik.symm, Or.inr (Or.inr rfl)⟩
  have hne : (e 0).val ≠ (e 1).val :=
    fun h ↦ absurd (e.injective (Subtype.ext h)) (by decide)
  have h0 : (e 0).val = j ∨ (e 0).val = k := by simpa [herase] using (e 0).property
  have h1 : (e 1).val = j ∨ (e 1).val = k := by simpa [herase] using (e 1).property
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · exact absurd (h0.trans h1.symm) hne
  · rw [h0, h1]
  · rw [h0, h1, hsym]
  · exact absurd (h0.trans h1.symm) hne

/-- Restriction of a vertex function `x : V → α` to a face via a triangle embedding
`g : Fin 3 ↪ V`. -/
def triVert {α : Type*} (g : Fin 3 ↪ V) (x : V → α) : Fin 3 → α :=
  fun k ↦ x (g k)

lemma triVert_def {α : Type*} (g : Fin 3 ↪ V) (x : V → α) :
    triVert g x = fun k ↦ x (g k) := rfl

@[simp, grind =]
lemma triVert_apply {α : Type*} (g : Fin 3 ↪ V) (x : V → α) (k : Fin 3) :
    triVert g x k = x (g k) := rfl

/-- Restriction of an edge function `η : Sym2 V → α` to a face via a triangle embedding
`g : Fin 3 ↪ V`, indexing edge `{g (k + 1), g (k + 2)}` opposite vertex `k : Fin 3`. -/
def triEdge {α : Type*} (g : Fin 3 ↪ V) (η : Sym2 V → α) : Fin 3 → α :=
  fun k ↦ η s(g (k + 1), g (k + 2))

lemma triEdge_def {α : Type*} (g : Fin 3 ↪ V) (η : Sym2 V → α) :
    triEdge g η = fun k ↦ η s(g (k + 1), g (k + 2)) := rfl

@[simp, grind =]
lemma triEdge_apply {α : Type*} (g : Fin 3 ↪ V) (η : Sym2 V → α) (k : Fin 3) :
    triEdge g η k = η s(g (k + 1), g (k + 2)) := rfl

private lemma triNext_eq_add_one (k : Fin 3) : triNext k = k + 1 := by
  fin_cases k <;> rfl

private lemma triPrev_eq_add_two (k : Fin 3) : triPrev k = k + 2 := by
  fin_cases k <;> rfl

@[simp, grind =]
lemma triVert_comp_perm {α : Type*} (g : Fin 3 ↪ V) (σ : Equiv.Perm (Fin 3)) (x : V → α) :
    triVert (σ.toEmbedding.trans g) x = triVert g x ∘ σ := rfl

@[simp, grind =]
lemma triEdge_comp_perm {α : Type*} (g : Fin 3 ↪ V) (σ : Equiv.Perm (Fin 3)) (η : Sym2 V → α) :
    triEdge (σ.toEmbedding.trans g) η = triEdge g η ∘ σ := by
  ext k
  simp only [triEdge_apply, Function.comp_apply, Function.Embedding.trans_apply,
    Equiv.coe_toEmbedding, ← triNext_eq_add_one, ← triPrev_eq_add_two]
  rcases unordered_triNext_triPrev_perm σ k with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, Sym2.eq_swap]

end FaceIndexing

/-! ### Discrete Gauss--Bonnet Formulas -/

section DiscreteGaussBonnet

namespace TriangulatedSurface

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The cone angle $\sum_{f \in F,\, i \in f} \theta(f, i)$ at vertex $i \in V$ for a face-corner
angle assignment $\theta$. -/
def coneAngle (T : TriangulatedSurface V) (θ : ∀ f ∈ T.faces, ∀ v ∈ f, ℝ) (i : V) : ℝ :=
  ∑ f ∈ T.faces.attach, if h : i ∈ f.val then θ f.val f.property i h else 0

lemma coneAngle_def (T : TriangulatedSurface V) (θ : ∀ f ∈ T.faces, ∀ v ∈ f, ℝ) (i : V) :
    T.coneAngle θ i = ∑ f ∈ T.faces.attach, if h : i ∈ f.val then θ f.val f.property i h else 0 :=
      rfl

/-- The combinatorial curvature $K_i = 2\pi - \sum_{f \in F,\, i \in f} \theta(f, i)$ at vertex
$i \in V$. -/
noncomputable def combinatorialCurvature (T : TriangulatedSurface V)
    (θ : ∀ f ∈ T.faces, ∀ v ∈ f, ℝ) (i : V) : ℝ :=
  2 * Real.pi - T.coneAngle θ i

lemma combinatorialCurvature_def (T : TriangulatedSurface V)
    (θ : ∀ f ∈ T.faces, ∀ v ∈ f, ℝ) (i : V) :
    T.combinatorialCurvature θ i = 2 * Real.pi - T.coneAngle θ i := rfl

private lemma sum_dite_mem_eq_sum_attach (s : Finset V) (g : ∀ v ∈ s, ℝ) :
    ∑ i : V, (if h : i ∈ s then g i h else 0) = ∑ v ∈ s.attach, g v.val v.property := by
  rw [← Finset.sum_subset (Finset.subset_univ s) (fun i _ hi ↦ dite_eq_right hi),
    ← Finset.sum_attach]
  exact Finset.sum_congr rfl fun v _ ↦ dite_eq_left v.property

/-- The sum of all vertex cone angles equals the sum of all inner angles across all faces. -/
theorem sum_coneAngle (T : TriangulatedSurface V) (θ : ∀ f ∈ T.faces, ∀ v ∈ f, ℝ) :
    ∑ i : V, T.coneAngle θ i =
      ∑ f ∈ T.faces.attach, ∑ v ∈ f.val.attach, θ f.val f.property v.val v.property := by
  simp only [coneAngle_def]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun f _ ↦ sum_dite_mem_eq_sum_attach f.val (θ f.val f.property)

/-- General (hyperbolic / area-defect) discrete Gauss--Bonnet theorem: for any face-corner angle
assignment $\theta$ on a closed triangulated surface,
$\sum_{i \in V} K_i = 2\pi \chi(M) + \sum_{f \in F} (\pi - \sum_{v \in f} \theta(f, v))$. -/
theorem sum_combinatorialCurvature_eq_two_pi_eulerChar_add_defect (T : TriangulatedSurface V)
    (θ : ∀ f ∈ T.faces, ∀ v ∈ f, ℝ) :
    ∑ i : V, T.combinatorialCurvature θ i =
      2 * Real.pi * (T.eulerChar : ℝ) +
        ∑ f ∈ T.faces.attach, (Real.pi -
          ∑ v ∈ f.val.attach, θ f.val f.property v.val v.property) := by
  have hcurv :
      ∑ i : V, T.combinatorialCurvature θ i =
        (Fintype.card V : ℝ) * (2 * Real.pi) - ∑ i : V, T.coneAngle θ i := by
    simp only [combinatorialCurvature_def, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
  have hdefect :
      ∑ f ∈ T.faces.attach, (Real.pi - ∑ v ∈ f.val.attach, θ f.val f.property v.val v.property) =
        (T.faces.card : ℝ) * Real.pi -
          ∑ f ∈ T.faces.attach, ∑ v ∈ f.val.attach, θ f.val f.property v.val v.property := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
  have heuler := T.two_mul_eulerChar_cast_real
  rw [hcurv, T.sum_coneAngle θ, hdefect]
  linarith [mul_eq_mul_right_iff.mpr (Or.inl heuler : _ ∨ Real.pi = 0)]

/-- Expanded form of the general (hyperbolic) discrete Gauss--Bonnet theorem with explicit area
defect $A(f) = \pi - \sum_{v \in f} \theta(f, v)$. -/
theorem sum_curvature_eq_two_pi_eulerChar_add_area (T : TriangulatedSurface V)
    (θ : ∀ f ∈ T.faces, ∀ v ∈ f, ℝ) (A : ∀ f ∈ T.faces, ℝ)
    (hA : ∀ f hf, A f hf = Real.pi - ∑ v ∈ f.attach, θ f hf v.val v.property) :
    ∑ i : V, (2 * Real.pi -
      ∑ f ∈ T.faces.attach, if h : i ∈ f.val then θ f.val f.property i h else 0) =
      2 * Real.pi * (T.eulerChar : ℝ) + ∑ f ∈ T.faces.attach, A f.val f.property := by
  have h := T.sum_combinatorialCurvature_eq_two_pi_eulerChar_add_defect θ
  have hsum :
      ∑ f ∈ T.faces.attach, (Real.pi - ∑ v ∈ f.val.attach, θ f.val f.property v.val v.property) =
        ∑ f ∈ T.faces.attach, A f.val f.property :=
    Finset.sum_congr rfl fun f _ ↦ (hA f.val f.property).symm
  simpa [combinatorialCurvature_def, coneAngle_def, hsum] using h

/-- Euclidean discrete Gauss--Bonnet theorem: if every triangular face has inner angle sum $\pi$,
then $\sum_{i \in V} K_i = 2\pi \chi(M)$. -/
theorem sum_combinatorialCurvature_eq_two_pi_eulerChar (T : TriangulatedSurface V)
    (θ : ∀ f ∈ T.faces, ∀ v ∈ f, ℝ)
    (hsum : ∀ f hf, ∑ v ∈ f.attach, θ f hf v.val v.property = Real.pi) :
    ∑ i : V, T.combinatorialCurvature θ i = 2 * Real.pi * (T.eulerChar : ℝ) := by
  rw [T.sum_combinatorialCurvature_eq_two_pi_eulerChar_add_defect θ]
  have hzero :
      ∑ f ∈ T.faces.attach, (Real.pi - ∑ v ∈ f.val.attach, θ f.val f.property v.val v.property) =
        0 :=
    Finset.sum_eq_zero fun f _ ↦ by rw [hsum f.val f.property, sub_self]
  rw [hzero, add_zero]

/-- Expanded form of the Euclidean discrete Gauss--Bonnet theorem when every triangular face has
inner angle sum $\pi$. -/
theorem sum_curvature_eq_two_pi_eulerChar (T : TriangulatedSurface V)
    (θ : ∀ f ∈ T.faces, ∀ v ∈ f, ℝ)
    (hsum : ∀ f hf, ∑ v ∈ f.attach, θ f hf v.val v.property = Real.pi) :
    ∑ i : V, (2 * Real.pi -
      ∑ f ∈ T.faces.attach, if h : i ∈ f.val then θ f.val f.property i h else 0) =
      2 * Real.pi * (T.eulerChar : ℝ) := by
  simpa [combinatorialCurvature_def, coneAngle_def] using
    T.sum_combinatorialCurvature_eq_two_pi_eulerChar θ hsum

/-- Strict hyperbolic Gauss--Bonnet inequality: if every triangular face has inner angle sum
strictly less than $\pi$, then $\sum_{i \in V} K_i > 2\pi \chi(M)$. -/
theorem two_pi_eulerChar_lt_sum_combinatorialCurvature (T : TriangulatedSurface V)
    (θ : ∀ f ∈ T.faces, ∀ v ∈ f, ℝ)
    (hlt : ∀ f hf, ∑ v ∈ f.attach, θ f hf v.val v.property < Real.pi) :
    2 * Real.pi * (T.eulerChar : ℝ) < ∑ i : V, T.combinatorialCurvature θ i := by
  rw [T.sum_combinatorialCurvature_eq_two_pi_eulerChar_add_defect θ]
  have hpos :
      0 < ∑ f ∈ T.faces.attach, (Real.pi -
        ∑ v ∈ f.val.attach, θ f.val f.property v.val v.property) := by
    obtain ⟨f, hf⟩ := T.faces_nonempty
    exact Finset.sum_pos (fun f _ ↦ sub_pos.mpr (hlt f.val f.property))
      ⟨⟨f, hf⟩, Finset.mem_attach T.faces ⟨f, hf⟩⟩
  linarith

end TriangulatedSurface

end DiscreteGaussBonnet

/-! ### Connectedness Rigidity and Opposite-Vertex Extraction -/

section ConnectednessAndOppositeVertices

namespace TriangulatedSurface

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma eq_along_walk {α : Type*} (T : TriangulatedSurface V) {x : V → α}
    (hx : ∀ i j : V, s(i, j) ∈ T.edges → x i = x j) {u v : V} (p : T.graph.Walk u v) :
    x u = x v := by
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (hx _ _ ((T.graph_adj_iff _ _).mp hadj)).trans ih

/-- If a vertex function agrees across every edge of a connected triangulated surface, then it is
globally constant. -/
theorem exists_const_of_eq_on_edges {α : Type*} (T : TriangulatedSurface V) (x : V → α)
    (hx : ∀ i j : V, s(i, j) ∈ T.edges → x i = x j) :
    ∃ c : α, ∀ i : V, x i = c := by
  obtain ⟨v₀⟩ := T.nonempty
  refine ⟨x v₀, fun i ↦ ?_⟩
  obtain ⟨p⟩ := T.connected v₀ i
  exact (T.eq_along_walk hx p).symm

/-- Connectedness rigidity: if a function $x : V \to \alpha$ takes equal values on every pair of
vertices belonging to a common face, then $x$ is globally constant. -/
theorem exists_const_of_eq_on_faces {α : Type*} (T : TriangulatedSurface V) (x : V → α)
    (hx : ∀ f ∈ T.faces, ∀ i ∈ f, ∀ j ∈ f, x i = x j) :
    ∃ c : α, ∀ i : V, x i = c := by
  refine T.exists_const_of_eq_on_edges x fun i j hij ↦ ?_
  obtain ⟨f, hf, hsub⟩ := T.exists_face_of_mem_edges hij
  exact hx f hf i (hsub i (Sym2.mem_mk_left i j)) j (hsub j (Sym2.mem_mk_right i j))

/-- Specialization of connectedness rigidity to real-valued vertex vectors
$x : V \to \mathbb{R}$. -/
theorem exists_const_real_of_eq_on_faces (T : TriangulatedSurface V) (x : V → ℝ)
    (hx : ∀ f ∈ T.faces, ∀ i ∈ f, ∀ j ∈ f, x i = x j) :
    ∃ c : ℝ, ∀ i : V, x i = c :=
  T.exists_const_of_eq_on_faces x hx

private lemma face_eq_triple_of_mem_mem (T : TriangulatedSurface V) {f : Finset V}
    (hf : f ∈ T.faces) {i j : V} (hij : i ≠ j) (hi : i ∈ f) (hj : j ∈ f) :
    ∃ k : V, k ≠ i ∧ k ≠ j ∧ f = {i, j, k} := by
  have hcard : ((f.erase i).erase j).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, hj⟩),
      Finset.card_erase_of_mem hi, T.face_card f hf]
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hcard
  have hk_mem : k ∈ (f.erase i).erase j := hk ▸ Finset.mem_singleton_self k
  have hk_er : k ∈ f.erase i := Finset.mem_of_mem_erase hk_mem
  refine ⟨k, Finset.ne_of_mem_erase hk_er, Finset.ne_of_mem_erase hk_mem, ?_⟩
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hx
    by_cases hxi : x = i
    · exact Or.inl hxi
    · by_cases hxj : x = j
      · exact Or.inr (Or.inl hxj)
      · have hx' : x ∈ (f.erase i).erase j :=
          Finset.mem_erase.mpr ⟨hxj, Finset.mem_erase.mpr ⟨hxi, hx⟩⟩
        rw [hk, Finset.mem_singleton] at hx'
        exact Or.inr (Or.inr hx')
  · rintro (rfl | rfl | rfl)
    · exact hi
    · exact hj
    · exact Finset.mem_of_mem_erase hk_er

/-- Edge-adjacent faces and opposite vertices theorem: every edge $\{i, j\} \in E$ is shared by
precisely two triangular faces $\{i, j, k\}$ and $\{i, j, l\}$ with distinct opposite vertices
$k \ne l$ disjoint from $\{i, j\}$. -/
theorem exists_opposite_vertices (T : TriangulatedSurface V) {i j : V}
    (h : s(i, j) ∈ T.edges) :
    ∃ k l : V, k ≠ l ∧ k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j ∧
      ({i, j, k} : Finset V) ∈ T.faces ∧ ({i, j, l} : Finset V) ∈ T.faces ∧
      ∀ f ∈ T.faces, i ∈ f → j ∈ f → f = {i, j, k} ∨ f = {i, j, l} := by
  have hij : i ≠ j := T.ne_of_mem_edges h
  obtain ⟨f₁, f₂, hf₁₂, hS⟩ := Finset.card_eq_two.mp (T.card_incidentFaces h)
  rcases (T.mem_incidentFaces_iff s(i, j) f₁).mp (hS ▸ Finset.mem_insert_self f₁ {f₂}) with
    ⟨hf₁F, hf₁sub⟩
  rcases (T.mem_incidentFaces_iff s(i, j) f₂).mp
      (hS ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self f₂)) with ⟨hf₂F, hf₂sub⟩
  obtain ⟨k, hki, hkj, hf₁eq⟩ := T.face_eq_triple_of_mem_mem hf₁F hij
    (hf₁sub i (Sym2.mem_mk_left i j)) (hf₁sub j (Sym2.mem_mk_right i j))
  obtain ⟨l, hli, hlj, hf₂eq⟩ := T.face_eq_triple_of_mem_mem hf₂F hij
    (hf₂sub i (Sym2.mem_mk_left i j)) (hf₂sub j (Sym2.mem_mk_right i j))
  have hkl : k ≠ l := fun heq ↦ hf₁₂ (hf₁eq.trans (by rw [heq, ← hf₂eq]))
  refine ⟨k, l, hkl, hki, hkj, hli, hlj, hf₁eq ▸ hf₁F, hf₂eq ▸ hf₂F, fun f hf hif hjf ↦ ?_⟩
  have hfS : f ∈ T.incidentFaces s(i, j) := (T.mem_incidentFaces_iff s(i, j) f).mpr
    ⟨hf, fun v hv ↦ by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption⟩
  rw [hS, Finset.mem_insert, Finset.mem_singleton] at hfS
  rcases hfS with rfl | rfl <;> [exact Or.inl hf₁eq; exact Or.inr hf₂eq]

/-- The finite set of vertices opposite to an edge $\{i, j\}$ across its incident triangular
faces. -/
def oppositeVerts (T : TriangulatedSurface V) (i j : V) : Finset V :=
  (T.incidentFaces s(i, j)).biUnion (fun f ↦ (f.erase i).erase j)

lemma oppositeVerts_def (T : TriangulatedSurface V) (i j : V) :
    T.oppositeVerts i j = (T.incidentFaces s(i, j)).biUnion (fun f ↦ (f.erase i).erase j) := rfl

lemma oppositeVerts_symm (T : TriangulatedSurface V) (i j : V) :
    T.oppositeVerts i j = T.oppositeVerts j i := by
  simp only [oppositeVerts_def, Sym2.eq_swap]
  exact Finset.biUnion_congr rfl fun f _ ↦ by ext x; simp [and_left_comm]

/-- For every edge $\{i, j\} \in E$, `oppositeVerts T i j` has cardinality 2. -/
theorem card_oppositeVerts (T : TriangulatedSurface V) {i j : V} (h : s(i, j) ∈ T.edges) :
    (T.oppositeVerts i j).card = 2 := by
  obtain ⟨k, l, hkl, hki, hkj, hli, hlj, hfk, hfl, huniq⟩ := T.exists_opposite_vertices h
  have hset : T.oppositeVerts i j = {k, l} := by
    ext x
    simp only [oppositeVerts_def, Finset.mem_biUnion, mem_incidentFaces_iff, Finset.mem_erase,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨f, ⟨hf, hsub⟩, hxj, hxi, hxf⟩
      rcases huniq f hf (hsub i (Sym2.mem_mk_left i j)) (hsub j (Sym2.mem_mk_right i j)) with
        rfl | rfl <;>
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hxf
          rcases hxf with rfl | rfl | rfl
          · exact absurd rfl hxi
          · exact absurd rfl hxj
          · first | exact Or.inl rfl | exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨{i, j, x}, ⟨hfk, fun v hv ↦ by
          rcases Sym2.mem_iff.mp hv with rfl | rfl <;> simp⟩, hkj, hki, by simp⟩
      · exact ⟨{i, j, x}, ⟨hfl, fun v hv ↦ by
          rcases Sym2.mem_iff.mp hv with rfl | rfl <;> simp⟩, hlj, hli, by simp⟩
  rw [hset, Finset.card_pair hkl]

/-- Every vertex link `T.vertexLink v` of a closed triangulated surface is 2-regular: each neighbor
`w` of `v` has degree `2` in `T.vertexLink v` (so together with `T.vertexLink_connected v`, every
vertex link is a single simple cycle). -/
theorem vertexLink_degree_eq_two (T : TriangulatedSurface V) (v : V)
    (w : {w : V // s(v, w) ∈ T.edges}) : (T.vertexLink v).degree w = 2 := by
  obtain ⟨k, l, hkl, hkv, hkw, hlv, hlw, hfk, hfl, huniq⟩ := T.exists_opposite_vertices w.property
  have hk_edge : s(v, k) ∈ T.edges :=
    T.edge_mem_of_face {v, w.val, k} hfk v (by simp) k (by simp) hkv.symm
  have hl_edge : s(v, l) ∈ T.edges :=
    T.edge_mem_of_face {v, w.val, l} hfl v (by simp) l (by simp) hlv.symm
  let wk : {x : V // s(v, x) ∈ T.edges} := ⟨k, hk_edge⟩
  let wl : {x : V // s(v, x) ∈ T.edges} := ⟨l, hl_edge⟩
  have hkl' : wk ≠ wl := fun h ↦ hkl (congrArg Subtype.val h)
  have hn : (T.vertexLink v).neighborFinset w = {wk, wl} := by
    ext u
    simp only [SimpleGraph.mem_neighborFinset, vertexLink_adj_iff, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hwu, hfu⟩
      have hu2 := u.property
      rcases huniq {v, w.val, u.val} hfu (by simp) (by simp) with hEq | hEq
      · have hu_mem : u.val ∈ ({v, w.val, k} : Finset V) := hEq ▸ (by simp)
        rcases Finset.mem_insert.mp hu_mem with huv | hu'
        · rw [huv] at hu2; exact absurd hu2 (T.not_diag_mem_edges v)
        · rcases Finset.mem_insert.mp hu' with hEqw | hu''
          · exact absurd (Subtype.ext hEqw.symm) hwu
          · exact Or.inl (Subtype.ext (Finset.mem_singleton.mp hu''))
      · have hu_mem : u.val ∈ ({v, w.val, l} : Finset V) := hEq ▸ (by simp)
        rcases Finset.mem_insert.mp hu_mem with huv | hu'
        · rw [huv] at hu2; exact absurd hu2 (T.not_diag_mem_edges v)
        · rcases Finset.mem_insert.mp hu' with hEqw | hu''
          · exact absurd (Subtype.ext hEqw.symm) hwu
          · exact Or.inr (Subtype.ext (Finset.mem_singleton.mp hu''))
    · rintro (rfl | rfl)
      · exact ⟨fun h ↦ hkw (congrArg Subtype.val h.symm), hfk⟩
      · exact ⟨fun h ↦ hlw (congrArg Subtype.val h.symm), hfl⟩
  rw [SimpleGraph.degree, hn, Finset.card_pair hkl']

/-- Every closed connected triangulated surface has at least 4 vertices. -/
theorem four_le_card_verts (T : TriangulatedSurface V) : 4 ≤ Fintype.card V := by
  obtain ⟨e, he⟩ := T.edges_nonempty
  induction e using Sym2.ind with
  | _ i j =>
    have hij : i ≠ j := T.ne_of_mem_edges he
    obtain ⟨k, l, hkl, hki, hkj, hli, hlj, _, _, _⟩ := T.exists_opposite_vertices he
    have hcard : ({i, j, k, l} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hij, hki.symm, hli.symm]),
        Finset.card_insert_of_notMem (by simp [hkj.symm, hlj.symm]), Finset.card_pair hkl]
    calc
      4 = ({i, j, k, l} : Finset V).card := hcard.symm
      _ ≤ (Finset.univ : Finset V).card := Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card V := Finset.card_univ

end TriangulatedSurface

end ConnectednessAndOppositeVertices

/-! ### Discrete Conformal Weight Predicates, Structure Condition, and Triangle Bridges -/

section WeightsAndStructureCondition

section BinaryWeight

variable {V : Type*}

/-- Binary vertex weight condition: $\varepsilon_i \in \{0, 1\}$ for every vertex $i \in V$. -/
def IsBinaryWeight (ε : V → ℝ) : Prop := ∀ i : V, ε i = 0 ∨ ε i = 1

lemma isBinaryWeight_def (ε : V → ℝ) : IsBinaryWeight ε = ∀ i : V, ε i = 0 ∨ ε i = 1 := rfl

@[simp, grind =] lemma isBinaryWeight_iff {ε : V → ℝ} :
    IsBinaryWeight ε ↔ ∀ i : V, ε i = 0 ∨ ε i = 1 := Iff.rfl

end BinaryWeight

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The discrete conformal structure condition on a weighted triangulated surface
$(M, \mathcal{T}, \varepsilon, \eta)$: $\varepsilon_i \in \{0, 1\}$,
$\varepsilon_s \varepsilon_t + \eta_{st} > 0$ on edges, and
$\varepsilon_q \eta_{st} + \eta_{qs} \eta_{qt} \ge 0$ on faces. -/
def IsStructCond (T : TriangulatedSurface V) (ε : V → ℝ) (η : Sym2 V → ℝ) : Prop :=
  IsBinaryWeight ε ∧
    (∀ i j : V, s(i, j) ∈ T.edges → 0 < ε i * ε j + η s(i, j)) ∧
    (∀ f ∈ T.faces, ∀ q ∈ f, ∀ s ∈ f, ∀ t ∈ f,
      q ≠ s → q ≠ t → s ≠ t → 0 ≤ ε q * η s(s, t) + η s(q, s) * η s(q, t))

lemma isStructCond_def (T : TriangulatedSurface V) (ε : V → ℝ) (η : Sym2 V → ℝ) :
    IsStructCond T ε η = (IsBinaryWeight ε ∧
      (∀ i j : V, s(i, j) ∈ T.edges → 0 < ε i * ε j + η s(i, j)) ∧
      (∀ f ∈ T.faces, ∀ q ∈ f, ∀ s ∈ f, ∀ t ∈ f,
        q ≠ s → q ≠ t → s ≠ t → 0 ≤ ε q * η s(s, t) + η s(q, s) * η s(q, t))) := rfl

@[simp, grind =] lemma isStructCond_iff {T : TriangulatedSurface V} {ε : V → ℝ} {η : Sym2 V → ℝ} :
    IsStructCond T ε η ↔
      IsBinaryWeight ε ∧
        (∀ i j : V, s(i, j) ∈ T.edges → 0 < ε i * ε j + η s(i, j)) ∧
        (∀ f ∈ T.faces, ∀ q ∈ f, ∀ s ∈ f, ∀ t ∈ f,
          q ≠ s → q ≠ t → s ≠ t → 0 ≤ ε q * η s(s, t) + η s(q, s) * η s(q, t)) := Iff.rfl

/-- Every structure-condition weight pair has binary vertex weights. -/
lemma IsStructCond.isBinaryWeight {T : TriangulatedSurface V} {ε : V → ℝ} {η : Sym2 V → ℝ}
    (hS : IsStructCond T ε η) : IsBinaryWeight ε := hS.1

/-- `IsStructCond` restricts to `DiscreteConformal.EuclidTriStructCond` on every face embedding. -/
theorem IsStructCond.euclidTriStructCond {T : TriangulatedSurface V} {ε : V → ℝ} {η : Sym2 V → ℝ}
    (hS : IsStructCond T ε η) {f : Finset V} (hf : f ∈ T.faces) (g : Fin 3 ↪ V)
    (hg : Finset.univ.image g = f) :
    EuclidTriStructCond (triVert g ε) (triEdge g η) := by
  have hmem : ∀ k : Fin 3, g k ∈ f := fun k ↦ hg ▸ Finset.mem_image_of_mem g (Finset.mem_univ k)
  have hne1 : ∀ k : Fin 3, k + 1 ≠ k + 2 := by decide
  have hne01 : ∀ k : Fin 3, k ≠ k + 1 := by decide
  have hne02 : ∀ k : Fin 3, k ≠ k + 2 := by decide
  refine ⟨fun k ↦ hS.1 (g k), fun k ↦ ?_, fun k ↦ ?_⟩
  · exact hS.2.1 (g (k + 1)) (g (k + 2))
      (T.edge_mem_of_face f hf (g (k + 1)) (hmem _) (g (k + 2)) (hmem _)
        (fun h ↦ hne1 k (g.injective h)))
  · have hface := hS.2.2 f hf (g k) (hmem k) (g (k + 1)) (hmem (k + 1)) (g (k + 2)) (hmem (k + 2))
      (fun h ↦ hne01 k (g.injective h)) (fun h ↦ hne02 k (g.injective h))
      (fun h ↦ hne1 k (g.injective h))
    have h1 : triEdge g η (k + 1) = η s(g k, g (k + 2)) := by
      simp only [triEdge_apply, show ∀ m : Fin 3, m + 1 + 1 = m + 2 from by decide,
        show ∀ m : Fin 3, m + 1 + 2 = m from by decide, Sym2.eq_swap]
    have h2 : triEdge g η (k + 2) = η s(g k, g (k + 1)) := by
      simp only [triEdge_apply, show ∀ m : Fin 3, m + 2 + 1 = m from by decide,
        show ∀ m : Fin 3, m + 2 + 2 = m + 1 from by decide]
    simp only [triVert_apply, h1, h2]
    change 0 ≤ ε (g k) * η s(g (k + 1), g (k + 2)) + η s(g k, g (k + 2)) * η s(g k, g (k + 1))
    linarith [mul_comm (η s(g k, g (k + 2))) (η s(g k, g (k + 1)))]

/-- `IsStructCond` restricts to `DiscreteConformal.HyperTriStructCond` on every face embedding. -/
theorem IsStructCond.hyperTriStructCond {T : TriangulatedSurface V} {ε : V → ℝ} {η : Sym2 V → ℝ}
    (hS : IsStructCond T ε η) {f : Finset V} (hf : f ∈ T.faces) (g : Fin 3 ↪ V)
    (hg : Finset.univ.image g = f) :
    HyperTriStructCond (triVert g ε) (triEdge g η) := by
  have hE := hS.euclidTriStructCond hf g hg
  refine HyperTriStructCond.of_mul_pos_and_face_nonneg hE.1 ?_ ?_ <;>
    intro k <;> rw [triNext_eq_add_one, triPrev_eq_add_two]
  · exact hE.2.1 k
  · exact hE.2.2 k

/-- Tangential circle packing weights: $\varepsilon \equiv 1$ and $\eta_{ij} = 1$ on every edge. -/
def IsTangentialCirclePacking (T : TriangulatedSurface V) (ε : V → ℝ) (η : Sym2 V → ℝ) : Prop :=
  (∀ i : V, ε i = 1) ∧ ∀ e ∈ T.edges, η e = 1

lemma isTangentialCirclePacking_def (T : TriangulatedSurface V) (ε : V → ℝ) (η : Sym2 V → ℝ) :
    IsTangentialCirclePacking T ε η = ((∀ i : V, ε i = 1) ∧ ∀ e ∈ T.edges, η e = 1) := rfl

@[simp, grind =] lemma isTangentialCirclePacking_iff {T : TriangulatedSurface V} {ε : V → ℝ}
    {η : Sym2 V → ℝ} :
    IsTangentialCirclePacking T ε η ↔ (∀ i : V, ε i = 1) ∧ ∀ e ∈ T.edges, η e = 1 := Iff.rfl

/-- Thurston's circle packing weights: $\varepsilon \equiv 1$ and $\eta_{ij} \in [0, 1]$ on every
edge. -/
def IsThurstonCirclePacking (T : TriangulatedSurface V) (ε : V → ℝ) (η : Sym2 V → ℝ) : Prop :=
  (∀ i : V, ε i = 1) ∧ ∀ e ∈ T.edges, 0 ≤ η e ∧ η e ≤ 1

lemma isThurstonCirclePacking_def (T : TriangulatedSurface V) (ε : V → ℝ) (η : Sym2 V → ℝ) :
    IsThurstonCirclePacking T ε η = ((∀ i : V, ε i = 1) ∧ ∀ e ∈ T.edges, 0 ≤ η e ∧ η e ≤ 1) :=
  rfl

@[simp, grind =] lemma isThurstonCirclePacking_iff {T : TriangulatedSurface V} {ε : V → ℝ}
    {η : Sym2 V → ℝ} :
    IsThurstonCirclePacking T ε η ↔ (∀ i : V, ε i = 1) ∧ ∀ e ∈ T.edges, 0 ≤ η e ∧ η e ≤ 1 :=
  Iff.rfl

/-- Generalized Thurston circle packing weights: $\varepsilon \equiv 1$, $\eta_{ij} \in (-1, 1]$ on
every edge, and `IsStructCond T ε η`. -/
def IsGeneralizedThurstonCirclePacking (T : TriangulatedSurface V) (ε : V → ℝ)
    (η : Sym2 V → ℝ) : Prop :=
  (∀ i : V, ε i = 1) ∧ (∀ e ∈ T.edges, -1 < η e ∧ η e ≤ 1) ∧ IsStructCond T ε η

lemma isGeneralizedThurstonCirclePacking_def (T : TriangulatedSurface V) (ε : V → ℝ)
    (η : Sym2 V → ℝ) :
    IsGeneralizedThurstonCirclePacking T ε η =
      ((∀ i : V, ε i = 1) ∧ (∀ e ∈ T.edges, -1 < η e ∧ η e ≤ 1) ∧ IsStructCond T ε η) := rfl

@[simp, grind =] lemma isGeneralizedThurstonCirclePacking_iff {T : TriangulatedSurface V}
    {ε : V → ℝ} {η : Sym2 V → ℝ} :
    IsGeneralizedThurstonCirclePacking T ε η ↔
      (∀ i : V, ε i = 1) ∧ (∀ e ∈ T.edges, -1 < η e ∧ η e ≤ 1) ∧ IsStructCond T ε η := Iff.rfl

/-- Inversive distance circle packing weights: $\varepsilon \equiv 1$ and $\eta_{ij} > -1$ on every
edge. -/
def IsInversiveDistanceCirclePacking (T : TriangulatedSurface V) (ε : V → ℝ)
    (η : Sym2 V → ℝ) : Prop :=
  (∀ i : V, ε i = 1) ∧ ∀ e ∈ T.edges, -1 < η e

lemma isInversiveDistanceCirclePacking_def (T : TriangulatedSurface V) (ε : V → ℝ)
    (η : Sym2 V → ℝ) :
    IsInversiveDistanceCirclePacking T ε η = ((∀ i : V, ε i = 1) ∧ ∀ e ∈ T.edges, -1 < η e) :=
  rfl

@[simp, grind =] lemma isInversiveDistanceCirclePacking_iff {T : TriangulatedSurface V} {ε : V → ℝ}
    {η : Sym2 V → ℝ} :
    IsInversiveDistanceCirclePacking T ε η ↔ (∀ i : V, ε i = 1) ∧ ∀ e ∈ T.edges, -1 < η e :=
  Iff.rfl

/-- Vertex scaling weights: $\varepsilon \equiv 0$ and $\eta_{ij} > 0$ on every edge. -/
def IsVertexScaling (T : TriangulatedSurface V) (ε : V → ℝ) (η : Sym2 V → ℝ) : Prop :=
  (∀ i : V, ε i = 0) ∧ ∀ e ∈ T.edges, 0 < η e

lemma isVertexScaling_def (T : TriangulatedSurface V) (ε : V → ℝ) (η : Sym2 V → ℝ) :
    IsVertexScaling T ε η = ((∀ i : V, ε i = 0) ∧ ∀ e ∈ T.edges, 0 < η e) := rfl

@[simp, grind =] lemma isVertexScaling_iff {T : TriangulatedSurface V} {ε : V → ℝ}
    {η : Sym2 V → ℝ} :
    IsVertexScaling T ε η ↔ (∀ i : V, ε i = 0) ∧ ∀ e ∈ T.edges, 0 < η e := Iff.rfl

/-- Every tangential circle packing is a Thurston circle packing. -/
lemma IsTangentialCirclePacking.isThurston {T : TriangulatedSurface V} {ε : V → ℝ}
    {η : Sym2 V → ℝ} (h : IsTangentialCirclePacking T ε η) :
    IsThurstonCirclePacking T ε η :=
  ⟨h.1, fun e he ↦ by rw [h.2 e he]; exact ⟨zero_le_one, le_rfl⟩⟩

/-- Every Thurston circle packing satisfies the structure condition `IsStructCond`. -/
theorem IsThurstonCirclePacking.isStructCond {T : TriangulatedSurface V} {ε : V → ℝ}
    {η : Sym2 V → ℝ} (h : IsThurstonCirclePacking T ε η) :
    IsStructCond T ε η := by
  refine ⟨fun i ↦ Or.inr (h.1 i), fun i j hij ↦ ?_, fun f hf q hq s hs t ht hqs hqt hst ↦ ?_⟩
  · have hη := (h.2 s(i, j) hij).1
    rw [h.1 i, h.1 j]; linarith
  · have hst_e := (h.2 s(s, t) (T.edge_mem_of_face f hf s hs t ht hst)).1
    have hqs_e := (h.2 s(q, s) (T.edge_mem_of_face f hf q hq s hs hqs)).1
    have hqt_e := (h.2 s(q, t) (T.edge_mem_of_face f hf q hq t ht hqt)).1
    rw [h.1 q]; positivity

/-- Every tangential circle packing satisfies the structure condition `IsStructCond`. -/
theorem IsTangentialCirclePacking.isStructCond {T : TriangulatedSurface V} {ε : V → ℝ}
    {η : Sym2 V → ℝ} (h : IsTangentialCirclePacking T ε η) :
    IsStructCond T ε η :=
  h.isThurston.isStructCond

/-- Every Thurston circle packing is a generalized Thurston circle packing. -/
lemma IsThurstonCirclePacking.isGeneralizedThurston {T : TriangulatedSurface V} {ε : V → ℝ}
    {η : Sym2 V → ℝ} (h : IsThurstonCirclePacking T ε η) :
    IsGeneralizedThurstonCirclePacking T ε η :=
  ⟨h.1, fun e he ↦ ⟨by linarith [(h.2 e he).1], (h.2 e he).2⟩, h.isStructCond⟩

/-- Every generalized Thurston circle packing satisfies the structure condition `IsStructCond`. -/
lemma IsGeneralizedThurstonCirclePacking.isStructCond {T : TriangulatedSurface V} {ε : V → ℝ}
    {η : Sym2 V → ℝ} (h : IsGeneralizedThurstonCirclePacking T ε η) :
    IsStructCond T ε η :=
  h.2.2

/-- Every generalized Thurston circle packing is an inversive distance circle packing. -/
lemma IsGeneralizedThurstonCirclePacking.isInversiveDistance {T : TriangulatedSurface V}
    {ε : V → ℝ} {η : Sym2 V → ℝ} (h : IsGeneralizedThurstonCirclePacking T ε η) :
    IsInversiveDistanceCirclePacking T ε η :=
  ⟨h.1, fun e he ↦ (h.2.1 e he).1⟩

/-- Every vertex scaling satisfies the structure condition `IsStructCond`. -/
theorem IsVertexScaling.isStructCond {T : TriangulatedSurface V} {ε : V → ℝ}
    {η : Sym2 V → ℝ} (h : IsVertexScaling T ε η) :
    IsStructCond T ε η := by
  refine ⟨fun i ↦ Or.inl (h.1 i), fun i j hij ↦ ?_, fun f hf q hq s hs t ht hqs hqt _ ↦ ?_⟩
  · rw [h.1 i, h.1 j, zero_mul, zero_add]; exact h.2 s(i, j) hij
  · have hqs_e := h.2 s(q, s) (T.edge_mem_of_face f hf q hq s hs hqs)
    have hqt_e := h.2 s(q, t) (T.edge_mem_of_face f hf q hq t ht hqt)
    rw [h.1 q, zero_mul, zero_add]; positivity

end WeightsAndStructureCondition

/-! ### Concrete Witnesses and Sharpness Counterexamples -/

section ConcreteWitnesses

/-- The edge set of the regular tetrahedron triangulation on `Fin 4`. -/
def tetrahedronEdges : Finset (Sym2 (Fin 4)) :=
  {s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 3)}

/-- The face set of the regular tetrahedron triangulation on `Fin 4`. -/
def tetrahedronFaces : Finset (Finset (Fin 4)) :=
  {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}}

/-- The concrete closed connected triangulated surface given by the boundary of a regular
tetrahedron on `Fin 4` ($|V| = 4$, $|E| = 6$, $|F| = 4$, $\chi = 2$). -/
def tetrahedronSurface : TriangulatedSurface (Fin 4) where
  edges := tetrahedronEdges
  faces := tetrahedronFaces
  edge_not_isDiag := by decide
  face_card := by decide
  edge_mem_of_face := by decide
  edge_incident_two_faces := by decide
  vertex_in_face := by decide
  connected := by
    refine SimpleGraph.Connected.mk fun u v ↦ ?_
    by_cases huv : u = v
    · subst huv; exact ⟨SimpleGraph.Walk.nil⟩
    · refine ⟨SimpleGraph.Walk.cons ?_ SimpleGraph.Walk.nil⟩
      rw [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
      refine ⟨?_, huv⟩
      revert u v huv; decide
  vertex_link_connected := by
    intro v
    refine { preconnected := fun a b ↦ ?_, nonempty := ?_ }
    · by_cases hab : a = b
      · subst hab; exact ⟨SimpleGraph.Walk.nil⟩
      · refine ⟨SimpleGraph.Walk.cons ?_ SimpleGraph.Walk.nil⟩
        rw [vertexLinkGraph_adj_iff]
        refine ⟨hab, ?_⟩
        rcases a with ⟨a, ha⟩
        rcases b with ⟨b, hb⟩
        have hab' : a ≠ b := fun h ↦ hab (Subtype.ext h)
        revert v a b ha hb hab'
        decide
    · fin_cases v
      · exact ⟨⟨1, by decide⟩⟩
      · exact ⟨⟨0, by decide⟩⟩
      · exact ⟨⟨0, by decide⟩⟩
      · exact ⟨⟨0, by decide⟩⟩

@[simp]
lemma tetrahedronSurface_card_edges : tetrahedronSurface.edges.card = 6 := by
  decide

@[simp]
lemma tetrahedronSurface_card_faces : tetrahedronSurface.faces.card = 4 := by
  decide

/-- The regular tetrahedron triangulation of $S^2$ has Euler characteristic $\chi = 2$. -/
@[simp]
theorem tetrahedronSurface_eulerChar : tetrahedronSurface.eulerChar = 2 := by
  rw [TriangulatedSurface.eulerChar_def, Fintype.card_fin, tetrahedronSurface_card_edges,
    tetrahedronSurface_card_faces]
  norm_num

/-- Non-vacuity check for discrete Gauss--Bonnet: assigning Euclidean equilateral angle $\pi / 3$
to every corner of `tetrahedronSurface` yields curvature $\pi$ at each vertex and total curvature
$4\pi = 2\pi \cdot 2$. -/
theorem tetrahedronSurface_equilateral_curvature_sum :
    ∑ i : Fin 4, tetrahedronSurface.combinatorialCurvature (fun _ _ _ _ ↦ Real.pi / 3) i =
      4 * Real.pi := by
  have hsum :
      ∀ f (hf : f ∈ tetrahedronSurface.faces),
        ∑ _v ∈ f.attach, (Real.pi / 3 : ℝ) = Real.pi := by
    intro f hf
    rw [Finset.sum_const, Finset.card_attach, tetrahedronSurface.face_card f hf, nsmul_eq_mul]
    push_cast; ring
  rw [tetrahedronSurface.sum_combinatorialCurvature_eq_two_pi_eulerChar _ hsum,
    tetrahedronSurface_eulerChar]
  push_cast; ring

/-- The punctured tetrahedron face set obtained by deleting the face `{1, 2, 3}` from
`tetrahedronFaces`. -/
def openTetrahedronFaces : Finset (Finset (Fin 4)) :=
  {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}}

/-- Non-manifold counterexample: removing a single face from the tetrahedron violates the closed
2-manifold two-face incidence axiom (`edge_incident_two_faces`), so no `TriangulatedSurface` can
have edge set `tetrahedronEdges` and face set `openTetrahedronFaces`. -/
theorem not_exists_surface_openTetrahedronFaces :
    ¬ ∃ T : TriangulatedSurface (Fin 4),
      T.edges = tetrahedronEdges ∧ T.faces = openTetrahedronFaces := by
  rintro ⟨T, hE, hF⟩
  have h12 : s((1 : Fin 4), (2 : Fin 4)) ∈ T.edges := by rw [hE]; decide
  have hcard := T.edge_incident_two_faces s((1 : Fin 4), (2 : Fin 4)) h12
  rw [hF] at hcard
  have h1 : (openTetrahedronFaces.filter (fun f ↦ ∀ v ∈ s((1 : Fin 4), (2 : Fin 4)), v ∈ f)).card =
      1 := by decide
  have h2 : (openTetrahedronFaces.filter (fun f ↦ ∀ v ∈ s((1 : Fin 4), (2 : Fin 4)), v ∈ f)).card =
      2 := by rw [← hcard]; congr 1
  omega

/-- Edge set of the pinched wedge of two tetrahedra `{0, 1, 2, 3}` and `{0, 4, 5, 6}` on `Fin 7`
sharing vertex `0`. -/
def pinchedTwoTetrahedraEdges : Finset (Sym2 (Fin 7)) :=
  {s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 3),
   s(0, 4), s(0, 5), s(0, 6), s(4, 5), s(4, 6), s(5, 6)}

/-- Face set of the pinched wedge of two tetrahedra `{0, 1, 2, 3}` and `{0, 4, 5, 6}` on `Fin 7`
sharing vertex `0`. -/
def pinchedTwoTetrahedraFaces : Finset (Finset (Fin 7)) :=
  {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3},
   {0, 4, 5}, {0, 4, 6}, {0, 5, 6}, {4, 5, 6}}

/-- The pinched two-tetrahedra complex satisfies all edge/face incidence axioms and 1-skeleton
connectedness, yet its vertex link at the pinch vertex `0` is disconnected (a disjoint union of two
3-cycles), demonstrating sharpness of `vertex_link_connected`. -/
theorem pinchedTwoTetrahedra_not_vertexLink_connected :
    (∀ e ∈ pinchedTwoTetrahedraEdges, ¬ e.IsDiag) ∧
      (∀ f ∈ pinchedTwoTetrahedraFaces, f.card = 3) ∧
      (∀ f ∈ pinchedTwoTetrahedraFaces, ∀ i ∈ f, ∀ j ∈ f, i ≠ j →
        s(i, j) ∈ pinchedTwoTetrahedraEdges) ∧
      (∀ e ∈ pinchedTwoTetrahedraEdges,
        (pinchedTwoTetrahedraFaces.filter (fun f ↦ ∀ v ∈ e, v ∈ f)).card = 2) ∧
      (∀ v : Fin 7, ∃ f ∈ pinchedTwoTetrahedraFaces, v ∈ f) ∧
      (SimpleGraph.fromEdgeSet (pinchedTwoTetrahedraEdges : Set (Sym2 (Fin 7)))).Connected ∧
      ¬ (vertexLinkGraph pinchedTwoTetrahedraEdges pinchedTwoTetrahedraFaces 0).Connected := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf
    simp only [pinchedTwoTetrahedraFaces, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro f hf i hi j hj hij
    simp only [pinchedTwoTetrahedraFaces, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (revert i j hi hj hij; decide)
  · intro e he
    simp only [pinchedTwoTetrahedraEdges, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide
  · intro v
    fin_cases v
    · exact ⟨{0, 1, 2}, by decide, by decide⟩
    · exact ⟨{0, 1, 2}, by decide, by decide⟩
    · exact ⟨{0, 1, 2}, by decide, by decide⟩
    · exact ⟨{0, 1, 3}, by decide, by decide⟩
    · exact ⟨{0, 4, 5}, by decide, by decide⟩
    · exact ⟨{0, 4, 5}, by decide, by decide⟩
    · exact ⟨{0, 4, 6}, by decide, by decide⟩
  · have hadj0 : ∀ u : Fin 7, u ≠ 0 →
        (SimpleGraph.fromEdgeSet (pinchedTwoTetrahedraEdges : Set (Sym2 (Fin 7)))).Adj 0 u := by
      intro u hu
      rw [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
      refine ⟨?_, hu.symm⟩
      revert u hu; decide
    refine SimpleGraph.Connected.mk fun u v ↦ ?_
    have hu0 : (SimpleGraph.fromEdgeSet (pinchedTwoTetrahedraEdges : Set (Sym2 (Fin 7)))).Reachable
        u 0 := by
      by_cases hu : u = 0
      · subst hu; exact SimpleGraph.Reachable.refl 0
      · exact (hadj0 u hu).symm.reachable
    have h0v : (SimpleGraph.fromEdgeSet (pinchedTwoTetrahedraEdges : Set (Sym2 (Fin 7)))).Reachable
        0 v := by
      by_cases hv : v = 0
      · subst hv; exact SimpleGraph.Reachable.refl 0
      · exact (hadj0 v hv).reachable
    exact hu0.trans h0v
  · intro hconn
    have hstep : ∀ x y : Fin 7, ({0, x, y} : Finset (Fin 7)) ∈ pinchedTwoTetrahedraFaces →
        x.val ≤ 3 → y.val ≤ 3 := by
      intro x y hf hx
      simp only [pinchedTwoTetrahedraFaces, Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with hEq | hEq | hEq | hEq | hEq | hEq | hEq | hEq <;>
        (revert x y hx hEq; decide)
    let w1 : {w : Fin 7 // s(0, w) ∈ pinchedTwoTetrahedraEdges} := ⟨1, by decide⟩
    let w4 : {w : Fin 7 // s(0, w) ∈ pinchedTwoTetrahedraEdges} := ⟨4, by decide⟩
    obtain ⟨p⟩ := hconn w1 w4
    have hinv : ∀ {a b : {w : Fin 7 // s(0, w) ∈ pinchedTwoTetrahedraEdges}},
        (vertexLinkGraph pinchedTwoTetrahedraEdges pinchedTwoTetrahedraFaces 0).Walk a b →
        a.val.val ≤ 3 → b.val.val ≤ 3 := by
      intro a b q ha
      induction q with
      | nil => exact ha
      | @cons x y z hxy _ ih => exact ih (hstep x.val y.val hxy.2 ha)
    have h4 : w4.val.val ≤ 3 := hinv p (by decide)
    exact absurd h4 (by decide)

/-- Non-manifold counterexample: the pinched wedge of two tetrahedra sharing vertex `0` cannot be
realized as a `TriangulatedSurface` because `vertex_link_connected` fails at `0`. -/
theorem not_exists_surface_pinchedTwoTetrahedra :
    ¬ ∃ T : TriangulatedSurface (Fin 7),
      T.edges = pinchedTwoTetrahedraEdges ∧ T.faces = pinchedTwoTetrahedraFaces := by
  rintro ⟨T, hE, hF⟩
  have hconn := T.vertex_link_connected 0
  rw [hE, hF] at hconn
  exact pinchedTwoTetrahedra_not_vertexLink_connected.2.2.2.2.2.2 hconn

/-- Positive witness: tangential circle packing weights $(\varepsilon \equiv 1, \eta \equiv 1)$
on `tetrahedronSurface`. -/
lemma isTangentialCirclePacking_tetrahedron_one :
    IsTangentialCirclePacking tetrahedronSurface (fun _ ↦ 1) (fun _ ↦ 1) :=
  ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Positive witness: `IsStructCond` holds on `tetrahedronSurface` for tangential circle packing
weights $(\varepsilon \equiv 1, \eta \equiv 1)$. -/
theorem isStructCond_tetrahedron_one :
    IsStructCond tetrahedronSurface (fun _ ↦ 1) (fun _ ↦ 1) :=
  isTangentialCirclePacking_tetrahedron_one.isStructCond

/-- Positive witness: vertex scaling weights $(\varepsilon \equiv 0, \eta \equiv 1)$ on
`tetrahedronSurface`. -/
lemma isVertexScaling_tetrahedron_zero_one :
    IsVertexScaling tetrahedronSurface (fun _ ↦ 0) (fun _ ↦ 1) :=
  ⟨fun _ ↦ rfl, fun _ _ ↦ zero_lt_one⟩

/-- Positive witness: `IsStructCond` holds on `tetrahedronSurface` for vertex scaling weights
$(\varepsilon \equiv 0, \eta \equiv 1)$. -/
theorem isStructCond_tetrahedron_zero_one :
    IsStructCond tetrahedronSurface (fun _ ↦ 0) (fun _ ↦ 1) :=
  isVertexScaling_tetrahedron_zero_one.isStructCond

/-- Negative witness: constant weight `2` is not binary. -/
lemma not_isBinaryWeight_const_two : ¬ IsBinaryWeight (fun _ : Fin 4 ↦ (2 : ℝ)) := by
  intro h
  rcases h 0 with h0 | h0 <;> norm_num at h0

/-- Negative witness: `IsStructCond` fails on `tetrahedronSurface` for non-binary vertex weight
$\varepsilon \equiv 2$. -/
theorem not_isStructCond_tetrahedron_nonbinary :
    ¬ IsStructCond tetrahedronSurface (fun _ ↦ 2) (fun _ ↦ 1) :=
  fun h ↦ not_isBinaryWeight_const_two h.1

/-- Negative witness: `IsStructCond` fails on `tetrahedronSurface` for binary weights
$(\varepsilon \equiv 1, \eta \equiv -1)$ because edge positivity $\varepsilon_i \varepsilon_j +
\eta_{ij} > 0$ fails. -/
theorem not_isStructCond_tetrahedron_edge_fail :
    ¬ IsStructCond tetrahedronSurface (fun _ ↦ 1) (fun _ ↦ -1) := by
  intro h
  have hedge := h.2.1 0 1 (by simp [tetrahedronSurface, tetrahedronEdges])
  norm_num at hedge

/-- Negative witness: `IsStructCond` fails on `tetrahedronSurface` for $(\varepsilon \equiv 1,
\eta \equiv -1/2)$ even though binary weights and edge positivity $\varepsilon_i \varepsilon_j +
\eta_{ij} = 1/2 > 0$ hold, showing sharpness of the face inequality
$\varepsilon_q \eta_{st} + \eta_{qs}\eta_{qt} \ge 0$. -/
theorem not_isStructCond_tetrahedron_face_fail :
    ¬ IsStructCond tetrahedronSurface (fun _ ↦ 1) (fun _ ↦ -1 / 2) := by
  intro h
  have hface := h.2.2 {0, 1, 2} (by simp [tetrahedronSurface, tetrahedronFaces])
    0 (by simp) 1 (by simp) 2 (by simp) (by decide) (by decide) (by decide)
  norm_num at hface

/-- Negative witness: $\varepsilon \equiv 1$ does not satisfy `IsVertexScaling`. -/
lemma not_isVertexScaling_tetrahedron_one :
    ¬ IsVertexScaling tetrahedronSurface (fun _ ↦ 1) (fun _ ↦ 1) := by
  intro h
  have := h.1 0
  norm_num at this

/-- Negative witness: $\eta \equiv -1$ does not satisfy `IsInversiveDistanceCirclePacking`. -/
lemma not_isInversiveDistanceCirclePacking_tetrahedron_neg_one :
    ¬ IsInversiveDistanceCirclePacking tetrahedronSurface (fun _ ↦ 1) (fun _ ↦ -1) := by
  intro h
  have := h.2 s(0, 1) (by simp [tetrahedronSurface, tetrahedronEdges])
  norm_num at this

end ConcreteWitnesses

end DiscreteConformal
