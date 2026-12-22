module

public import PaperLib.Geometry.DiscreteConformal.Surface

/-!
# Canonical Closed Orientable Surface Triangulations Across Euler-Characteristic Regimes

This module constructs concrete closed connected orientable combinatorial triangulated surfaces
complementing `DiscreteConformal.tetrahedronSurface` ($\chi = 2 > 0$):
* `DiscreteConformal.csaszarTorus`: Császár's $6$-regular $7$-vertex torus triangulation on `Fin 7`
  ($|V| = 7$, $|E| = 21$, $|F| = 14$, $\chi = 0$, complete $1$-skeleton $K_7$).
* `DiscreteConformal.genusTwoSurface`: a $7$-regular $12$-vertex closed orientable genus-$2$
  surface triangulation on `Fin 12` ($|V| = 12$, $|E| = 42$, $|F| = 28$, $\chi = -2$).

Together with `tetrahedronSurface`, these models span all three Euler-characteristic regimes
($\chi > 0$, $\chi = 0$, $\chi < 0$) and admit explicit closed-form vertex-scaling discrete
conformal equilibria and diagonal-flip witnesses.

## Main declarations

* `DiscreteConformal.csaszarEdges`, `DiscreteConformal.csaszarFaces`,
  `DiscreteConformal.csaszarTorus`, `DiscreteConformal.csaszarTorus_eulerChar`,
  `DiscreteConformal.mem_csaszarTorus_edges_iff`, `DiscreteConformal.csaszarTorus_facesAt_card`,
  `DiscreteConformal.isVertexScaling_csaszarTorus_zero_one`,
  `DiscreteConformal.isStructCond_csaszarTorus_zero_one`: Császár torus on `Fin 7` ($\chi = 0$).
* `DiscreteConformal.genusTwoEdges`, `DiscreteConformal.genusTwoFaces`,
  `DiscreteConformal.genusTwoSurface`, `DiscreteConformal.genusTwoSurface_eulerChar`,
  `DiscreteConformal.genusTwoSurface_facesAt_card`,
  `DiscreteConformal.isVertexScaling_genusTwo_zero_one`,
  `DiscreteConformal.isStructCond_genusTwo_zero_one`: $7$-regular genus-$2$ surface on `Fin 12`
  ($\chi = -2$).

## References

* Xu Xu, *Deformation of discrete conformal structures on surfaces*, arXiv:2312.02484 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace DiscreteConformal

/-- Vertex-link connectedness transfers from `0` to every vertex `v` of an additive group `G`
whenever `edges` and `faces` are invariant under left translation. -/
lemma vertexLinkGraph_connected_of_add {G : Type*} [AddGroup G] [DecidableEq G]
    {edges : Finset (Sym2 G)} {faces : Finset (Finset G)}
    (he : ∀ v a b : G, s(v + a, v + b) ∈ edges ↔ s(a, b) ∈ edges)
    (hf : ∀ v a b c : G, ({v + a, v + b, v + c} : Finset G) ∈ faces ↔
      ({a, b, c} : Finset G) ∈ faces)
    (h0 : (vertexLinkGraph edges faces 0).Connected) (v : G) :
    (vertexLinkGraph edges faces v).Connected := by
  let φ : vertexLinkGraph edges faces 0 →g vertexLinkGraph edges faces v :=
    { toFun := fun w ↦ ⟨v + w.val, by simpa using (he v 0 w.val).mpr w.property⟩
      map_rel' := fun {a b} hab ↦ ⟨fun hEq ↦ hab.1 (Subtype.ext (add_left_cancel
        (Subtype.ext_iff.mp hEq))), by simpa using (hf v 0 a.val b.val).mpr hab.2⟩ }
  obtain ⟨w₀⟩ := h0.nonempty
  refine { nonempty := ⟨φ w₀⟩, preconnected := fun a b ↦ ?_ }
  have ha0 : s(v + 0, v + (-v + a.val)) ∈ edges := by simpa using a.property
  have hb0 : s(v + 0, v + (-v + b.val)) ∈ edges := by simpa using b.property
  let a₀ : {w : G // s(0, w) ∈ edges} := ⟨-v + a.val, (he v 0 (-v + a.val)).mp ha0⟩
  let b₀ : {w : G // s(0, w) ∈ edges} := ⟨-v + b.val, (he v 0 (-v + b.val)).mp hb0⟩
  obtain ⟨p⟩ := h0 a₀ b₀
  have ha₀ : φ a₀ = a := Subtype.ext (add_neg_cancel_left v a.val)
  have hb₀ : φ b₀ = b := Subtype.ext (add_neg_cancel_left v b.val)
  exact ⟨ha₀ ▸ hb₀ ▸ p.map φ⟩

/-! ### Császár Torus on `Fin 7` ($\chi = 0$) -/

/-- The edge set of the Császár torus triangulation on `Fin 7` (all 21 unordered pairs of distinct
vertices). -/
def csaszarEdges : Finset (Sym2 (Fin 7)) :=
  Finset.univ.biUnion fun k : Fin 7 ↦ {s(k, k + 1), s(k, k + 2), s(k, k + 3)}

/-- The face set of the Császár torus triangulation on `Fin 7` (the 14 cyclic translates of
`{0, 1, 3}` and `{0, 1, 5}`). -/
def csaszarFaces : Finset (Finset (Fin 7)) :=
  Finset.univ.biUnion fun k : Fin 7 ↦ {{k, k + 1, k + 3}, {k, k + 1, k + 5}}

lemma mem_csaszarEdges_iff {i j : Fin 7} : s(i, j) ∈ csaszarEdges ↔ i ≠ j := by
  revert i j; decide

lemma mem_csaszarEdges_add (v a b : Fin 7) :
    s(v + a, v + b) ∈ csaszarEdges ↔ s(a, b) ∈ csaszarEdges := by
  simp [mem_csaszarEdges_iff]

lemma mem_csaszarFaces_add (v a b c : Fin 7) :
    ({v + a, v + b, v + c} : Finset (Fin 7)) ∈ csaszarFaces ↔
      ({a, b, c} : Finset (Fin 7)) ∈ csaszarFaces := by
  have fwd : ∀ u x y z : Fin 7, ({x, y, z} : Finset (Fin 7)) ∈ csaszarFaces →
      ({u + x, u + y, u + z} : Finset (Fin 7)) ∈ csaszarFaces := by
    intro u x y z h
    simp only [csaszarFaces, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at h ⊢
    rcases h with ⟨k, hEq | hEq⟩
    · exact ⟨u + k, Or.inl (by simpa [add_assoc] using congrArg (Finset.image (u + ·)) hEq)⟩
    · exact ⟨u + k, Or.inr (by simpa [add_assoc] using congrArg (Finset.image (u + ·)) hEq)⟩
  exact ⟨fun h ↦ by simpa using fwd (-v) (v + a) (v + b) (v + c) h, fwd v a b c⟩

/-- The concrete closed connected orientable torus triangulation of Császár on `Fin 7`
($|V| = 7$, $|E| = 21$, $|F| = 14$, $\chi = 0$, $6$-regular with complete $1$-skeleton). -/
def csaszarTorus : TriangulatedSurface (Fin 7) where
  edges := csaszarEdges
  faces := csaszarFaces
  edge_not_isDiag := by decide
  face_card := fun f hf ↦ by
    simp only [csaszarFaces, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at hf
    rcases hf with ⟨k, rfl | rfl⟩ <;> (fin_cases k <;> decide)
  edge_mem_of_face := fun _ _ _ _ _ _ hij ↦ mem_csaszarEdges_iff.mpr hij
  edge_incident_two_faces := by decide
  vertex_in_face := fun v ↦ ⟨{v, v + 1, v + 3},
    Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, by simp⟩, by simp⟩
  connected := by
    refine SimpleGraph.Connected.mk fun u v ↦ ?_
    by_cases huv : u = v
    · subst huv; exact SimpleGraph.Reachable.refl u
    · refine SimpleGraph.Adj.reachable ?_
      rw [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
      exact ⟨mem_csaszarEdges_iff.mpr huv, huv⟩
  vertex_link_connected := by
    refine vertexLinkGraph_connected_of_add mem_csaszarEdges_add mem_csaszarFaces_add ?_
    let w1 : {w : Fin 7 // s(0, w) ∈ csaszarEdges} := ⟨1, by decide⟩
    let w3 : {w : Fin 7 // s(0, w) ∈ csaszarEdges} := ⟨3, by decide⟩
    let w2 : {w : Fin 7 // s(0, w) ∈ csaszarEdges} := ⟨2, by decide⟩
    let w6 : {w : Fin 7 // s(0, w) ∈ csaszarEdges} := ⟨6, by decide⟩
    let w4 : {w : Fin 7 // s(0, w) ∈ csaszarEdges} := ⟨4, by decide⟩
    let w5 : {w : Fin 7 // s(0, w) ∈ csaszarEdges} := ⟨5, by decide⟩
    have h13 : (vertexLinkGraph csaszarEdges csaszarFaces 0).Reachable w1 w3 :=
      SimpleGraph.Adj.reachable (by decide)
    have h12 : (vertexLinkGraph csaszarEdges csaszarFaces 0).Reachable w1 w2 :=
      h13.trans (SimpleGraph.Adj.reachable (by decide))
    have h16 : (vertexLinkGraph csaszarEdges csaszarFaces 0).Reachable w1 w6 :=
      h12.trans (SimpleGraph.Adj.reachable (by decide))
    have h14 : (vertexLinkGraph csaszarEdges csaszarFaces 0).Reachable w1 w4 :=
      h16.trans (SimpleGraph.Adj.reachable (by decide))
    have h15 : (vertexLinkGraph csaszarEdges csaszarFaces 0).Reachable w1 w5 :=
      h14.trans (SimpleGraph.Adj.reachable (by decide))
    have hreach : ∀ a : {w : Fin 7 // s(0, w) ∈ csaszarEdges},
        (vertexLinkGraph csaszarEdges csaszarFaces 0).Reachable w1 a := by
      rintro ⟨a, ha⟩
      fin_cases a
      · exact absurd ha (by decide)
      · exact SimpleGraph.Reachable.refl w1
      · exact h12
      · exact h13
      · exact h14
      · exact h15
      · exact h16
    exact { nonempty := ⟨w1⟩, preconnected := fun a b ↦ (hreach a).symm.trans (hreach b) }

@[simp]
lemma csaszarTorus_card_edges : csaszarTorus.edges.card = 21 := by decide

@[simp]
lemma csaszarTorus_card_faces : csaszarTorus.faces.card = 14 := by decide

/-- Every pair of distinct vertices in `Fin 7` forms an edge of `csaszarTorus` (complete
$1$-skeleton $K_7$). -/
@[simp]
lemma mem_csaszarTorus_edges_iff {i j : Fin 7} : s(i, j) ∈ csaszarTorus.edges ↔ i ≠ j :=
  mem_csaszarEdges_iff

/-- Every vertex of `csaszarTorus` is incident to $6$ triangular faces ($6$-regular). -/
@[simp]
theorem csaszarTorus_facesAt_card (v : Fin 7) : (csaszarTorus.facesAt v).card = 6 := by
  fin_cases v <;> decide

/-- The Császár torus triangulation of $T^2$ has Euler characteristic $\chi = 0$. -/
@[simp]
theorem csaszarTorus_eulerChar : csaszarTorus.eulerChar = 0 := by
  rw [TriangulatedSurface.eulerChar_def, Fintype.card_fin, csaszarTorus_card_edges,
    csaszarTorus_card_faces]
  norm_num

/-- Positive witness: vertex scaling weights $(\varepsilon \equiv 0, \eta \equiv 1)$ on
`csaszarTorus`. -/
lemma isVertexScaling_csaszarTorus_zero_one :
    IsVertexScaling csaszarTorus (fun _ ↦ 0) (fun _ ↦ 1) :=
  ⟨fun _ ↦ rfl, fun _ _ ↦ zero_lt_one⟩

/-- Positive witness: `IsStructCond` holds on `csaszarTorus` for vertex scaling weights
$(\varepsilon \equiv 0, \eta \equiv 1)$. -/
theorem isStructCond_csaszarTorus_zero_one :
    IsStructCond csaszarTorus (fun _ ↦ 0) (fun _ ↦ 1) :=
  isVertexScaling_csaszarTorus_zero_one.isStructCond

/-! ### Regular Genus-2 Surface on `Fin 12` ($\chi = -2$) -/

/-- The edge set of the $7$-regular orientable genus-$2$ triangulation on `Fin 12` (cyclic step
differences $1, 2, 4, 6$). -/
def genusTwoEdges : Finset (Sym2 (Fin 12)) :=
  Finset.univ.biUnion fun k : Fin 12 ↦ {s(k, k + 1), s(k, k + 2), s(k, k + 4), s(k, k + 6)}

/-- The face set of the $7$-regular orientable genus-$2$ triangulation on `Fin 12` (the 28 cyclic
translates of `{0, 1, 2}`, `{0, 2, 6}`, and `{0, 4, 8}`). -/
def genusTwoFaces : Finset (Finset (Fin 12)) :=
  Finset.univ.biUnion fun k : Fin 12 ↦ {{k, k + 1, k + 2}, {k, k + 2, k + 6}, {k, k + 4, k + 8}}

lemma mem_genusTwoEdges_add (v a b : Fin 12) :
    s(v + a, v + b) ∈ genusTwoEdges ↔ s(a, b) ∈ genusTwoEdges := by
  have fwd : ∀ u x y : Fin 12, s(x, y) ∈ genusTwoEdges → s(u + x, u + y) ∈ genusTwoEdges := by
    intro u x y h
    simp only [genusTwoEdges, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at h ⊢
    rcases h with ⟨k, hEq | hEq | hEq | hEq⟩
    · exact ⟨u + k, Or.inl (by simpa [add_assoc] using congrArg (Sym2.map (u + ·)) hEq)⟩
    · exact ⟨u + k, Or.inr (Or.inl (by simpa [add_assoc] using congrArg (Sym2.map (u + ·)) hEq))⟩
    · exact ⟨u + k, Or.inr (Or.inr (Or.inl
        (by simpa [add_assoc] using congrArg (Sym2.map (u + ·)) hEq)))⟩
    · exact ⟨u + k, Or.inr (Or.inr (Or.inr
        (by simpa [add_assoc] using congrArg (Sym2.map (u + ·)) hEq)))⟩
  exact ⟨fun h ↦ by simpa using fwd (-v) (v + a) (v + b) h, fwd v a b⟩

lemma mem_genusTwoFaces_add (v a b c : Fin 12) :
    ({v + a, v + b, v + c} : Finset (Fin 12)) ∈ genusTwoFaces ↔
      ({a, b, c} : Finset (Fin 12)) ∈ genusTwoFaces := by
  have fwd : ∀ u x y z : Fin 12, ({x, y, z} : Finset (Fin 12)) ∈ genusTwoFaces →
      ({u + x, u + y, u + z} : Finset (Fin 12)) ∈ genusTwoFaces := by
    intro u x y z h
    simp only [genusTwoFaces, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at h ⊢
    rcases h with ⟨k, hEq | hEq | hEq⟩
    · refine ⟨u + k, Or.inl ?_⟩
      simpa [add_assoc] using congrArg (Finset.image (u + ·)) hEq
    · refine ⟨u + k, Or.inr (Or.inl ?_)⟩
      simpa [add_assoc] using congrArg (Finset.image (u + ·)) hEq
    · refine ⟨u + k, Or.inr (Or.inr ?_)⟩
      simpa [add_assoc] using congrArg (Finset.image (u + ·)) hEq
  exact ⟨fun h ↦ by simpa using fwd (-v) (v + a) (v + b) (v + c) h, fwd v a b c⟩

lemma genusTwo_triple_edges {k i j : Fin 12} {d₁ d₂ : Fin 12}
    (h01 : s((0 : Fin 12), d₁) ∈ genusTwoEdges) (h02 : s((0 : Fin 12), d₂) ∈ genusTwoEdges)
    (h12 : s(d₁, d₂) ∈ genusTwoEdges)
    (hi : i ∈ ({k, k + d₁, k + d₂} : Finset (Fin 12)))
    (hj : j ∈ ({k, k + d₁, k + d₂} : Finset (Fin 12))) (hij : i ≠ j) :
    s(i, j) ∈ genusTwoEdges := by
  have h1 : s(k, k + d₁) ∈ genusTwoEdges := by simpa using (mem_genusTwoEdges_add k 0 d₁).mpr h01
  have h2 : s(k, k + d₂) ∈ genusTwoEdges := by simpa using (mem_genusTwoEdges_add k 0 d₂).mpr h02
  have h3 : s(k + d₁, k + d₂) ∈ genusTwoEdges := (mem_genusTwoEdges_add k d₁ d₂).mpr h12
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
  · exact absurd rfl hij
  · exact h1
  · exact h2
  · rwa [Sym2.eq_swap]
  · exact absurd rfl hij
  · exact h3
  · rwa [Sym2.eq_swap]
  · rwa [Sym2.eq_swap]
  · exact absurd rfl hij

/-- The concrete $7$-regular closed connected orientable genus-$2$ triangulated surface on `Fin 12`
($|V| = 12$, $|E| = 42$, $|F| = 28$, $\chi = -2$). -/
def genusTwoSurface : TriangulatedSurface (Fin 12) where
  edges := genusTwoEdges
  faces := genusTwoFaces
  edge_not_isDiag := by decide
  face_card := fun f hf ↦ by
    simp only [genusTwoFaces, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at hf
    rcases hf with ⟨k, rfl | rfl | rfl⟩ <;> (fin_cases k <;> decide)
  edge_mem_of_face := fun f hf i hi j hj hij ↦ by
    simp only [genusTwoFaces, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at hf
    rcases hf with ⟨k, rfl | rfl | rfl⟩
    · exact genusTwo_triple_edges (by decide) (by decide) (by decide) hi hj hij
    · exact genusTwo_triple_edges (by decide) (by decide) (by decide) hi hj hij
    · exact genusTwo_triple_edges (by decide) (by decide) (by decide) hi hj hij
  edge_incident_two_faces := by decide
  vertex_in_face := fun v ↦ ⟨{v, v + 1, v + 2},
    Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, by simp⟩, by simp⟩
  connected := by
    let G := SimpleGraph.fromEdgeSet (genusTwoEdges : Set (Sym2 (Fin 12)))
    have hstep : ∀ k : Fin 12, G.Adj k (k + 1) := by
      intro k
      rw [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
      refine ⟨Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, by simp⟩, ?_⟩
      fin_cases k <;> decide
    have hreach0 : ∀ n : ℕ, G.Reachable 0 (n • (1 : Fin 12)) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [add_nsmul, one_nsmul]
        exact ih.trans (hstep (n • (1 : Fin 12))).reachable
    have hreach_all : ∀ u : Fin 12, G.Reachable 0 u := by
      intro u
      fin_cases u
      · exact hreach0 0
      · exact hreach0 1
      · exact hreach0 2
      · exact hreach0 3
      · exact hreach0 4
      · exact hreach0 5
      · exact hreach0 6
      · exact hreach0 7
      · exact hreach0 8
      · exact hreach0 9
      · exact hreach0 10
      · exact hreach0 11
    exact SimpleGraph.Connected.mk fun u v ↦ (hreach_all u).symm.trans (hreach_all v)
  vertex_link_connected := by
    refine vertexLinkGraph_connected_of_add mem_genusTwoEdges_add mem_genusTwoFaces_add ?_
    let w1 : {w : Fin 12 // s(0, w) ∈ genusTwoEdges} := ⟨1, by decide⟩
    let w2 : {w : Fin 12 // s(0, w) ∈ genusTwoEdges} := ⟨2, by decide⟩
    let w6 : {w : Fin 12 // s(0, w) ∈ genusTwoEdges} := ⟨6, by decide⟩
    let w8 : {w : Fin 12 // s(0, w) ∈ genusTwoEdges} := ⟨8, by decide⟩
    let w4 : {w : Fin 12 // s(0, w) ∈ genusTwoEdges} := ⟨4, by decide⟩
    let w10 : {w : Fin 12 // s(0, w) ∈ genusTwoEdges} := ⟨10, by decide⟩
    let w11 : {w : Fin 12 // s(0, w) ∈ genusTwoEdges} := ⟨11, by decide⟩
    have h12 : (vertexLinkGraph genusTwoEdges genusTwoFaces 0).Reachable w1 w2 :=
      SimpleGraph.Adj.reachable (by decide)
    have h16 : (vertexLinkGraph genusTwoEdges genusTwoFaces 0).Reachable w1 w6 :=
      h12.trans (SimpleGraph.Adj.reachable (by decide))
    have h18 : (vertexLinkGraph genusTwoEdges genusTwoFaces 0).Reachable w1 w8 :=
      h16.trans (SimpleGraph.Adj.reachable (by decide))
    have h14 : (vertexLinkGraph genusTwoEdges genusTwoFaces 0).Reachable w1 w4 :=
      h18.trans (SimpleGraph.Adj.reachable (by decide))
    have h1_10 : (vertexLinkGraph genusTwoEdges genusTwoFaces 0).Reachable w1 w10 :=
      h14.trans (SimpleGraph.Adj.reachable (by decide))
    have h1_11 : (vertexLinkGraph genusTwoEdges genusTwoFaces 0).Reachable w1 w11 :=
      h1_10.trans (SimpleGraph.Adj.reachable (by decide))
    have hreach : ∀ a : {w : Fin 12 // s(0, w) ∈ genusTwoEdges},
        (vertexLinkGraph genusTwoEdges genusTwoFaces 0).Reachable w1 a := by
      rintro ⟨a, ha⟩
      fin_cases a
      · exact absurd ha (by decide)
      · exact SimpleGraph.Reachable.refl w1
      · exact h12
      · exact absurd ha (by decide)
      · exact h14
      · exact absurd ha (by decide)
      · exact h16
      · exact absurd ha (by decide)
      · exact h18
      · exact absurd ha (by decide)
      · exact h1_10
      · exact h1_11
    exact { nonempty := ⟨w1⟩, preconnected := fun a b ↦ (hreach a).symm.trans (hreach b) }

@[simp]
lemma genusTwoSurface_card_edges : genusTwoSurface.edges.card = 42 := by decide

@[simp]
lemma genusTwoSurface_card_faces : genusTwoSurface.faces.card = 28 := by decide

/-- The $7$-regular genus-$2$ surface triangulation has Euler characteristic $\chi = -2$. -/
@[simp]
theorem genusTwoSurface_eulerChar : genusTwoSurface.eulerChar = -2 := by
  rw [TriangulatedSurface.eulerChar_def, Fintype.card_fin, genusTwoSurface_card_edges,
    genusTwoSurface_card_faces]
  norm_num

/-- Every vertex of `genusTwoSurface` is incident to exactly $7$ triangular faces ($7$-regular). -/
@[simp]
theorem genusTwoSurface_facesAt_card (v : Fin 12) : (genusTwoSurface.facesAt v).card = 7 := by
  fin_cases v <;> decide

/-- Positive witness: vertex scaling weights $(\varepsilon \equiv 0, \eta \equiv 1)$ on
`genusTwoSurface`. -/
lemma isVertexScaling_genusTwo_zero_one :
    IsVertexScaling genusTwoSurface (fun _ ↦ 0) (fun _ ↦ 1) :=
  ⟨fun _ ↦ rfl, fun _ _ ↦ zero_lt_one⟩

/-- Positive witness: `IsStructCond` holds on `genusTwoSurface` for vertex scaling weights
$(\varepsilon \equiv 0, \eta \equiv 1)$. -/
theorem isStructCond_genusTwo_zero_one :
    IsStructCond genusTwoSurface (fun _ ↦ 0) (fun _ ↦ 1) :=
  isVertexScaling_genusTwo_zero_one.isStructCond

end DiscreteConformal
