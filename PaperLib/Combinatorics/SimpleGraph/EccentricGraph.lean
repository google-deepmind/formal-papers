module

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.SimpleGraph.BoxProductMetric
public import PaperLib.Combinatorics.SimpleGraph.GraphBurning
public import PaperLib.Combinatorics.SimpleGraph.KonigRay
public import PaperLib.Combinatorics.SimpleGraph.TensorPower

import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Eccentric Graphs, Eccentricity Matrices, Product Laws, and Classical Families

This module develops the foundational theory of **eccentric graphs** `SimpleGraph.eccentricGraph`
(Akiyama, Ando, and Avis, *Discrete Math.* 56, 1985) and **eccentricity matrices**
`SimpleGraph.eccentMatrix` (Wang, Lu, Belardo, and Randić, *Discrete Appl. Math.* 251, 2018) on
Mathlib's `SimpleGraph V` (see `PaperLib.Combinatorics.SimpleGraph.EccentricGraphTree` for the
tree, girth, bipartiteness, and sharpness results):

1. **Natural eccentricity, eccentric relation, eccentric graph, and eccentricity matrix**:
   `SimpleGraph.natEccent`, `SimpleGraph.IsEccentricTo`, `SimpleGraph.eccentricGraph`, and
   `SimpleGraph.eccentMatrix`, together with finite connected distance bridges, minimum-eccentricity
   characterizations, support recovery of `G.eccentricGraph.adjMatrix`, and isomorphism invariance
   of `G.eccentMatrix` and `(G.eccentMatrix R).det`.
2. **Cartesian products and constant-eccentricity tensor product laws**:
   coordinatewise additive eccentricities on `G □ H` and `SimpleGraph.piBoxProd`, coordinatewise
   characterizations of `IsEccentricTo` over nontrivial factors, and the Akiyama–Ando–Avis theorems
   `(G □ H).eccentricGraph = G.eccentricGraph.tensorProd H.eccentricGraph` and
   `(piBoxProd G).eccentricGraph = piTensorProd (fun i ↦ (G i).eccentricGraph)` for constant
   eccentricity factors, specialized to
   `(boxPower d ⊤).eccentricGraph = (⊤ : SimpleGraph _).tensorPow d`.
3. **Exact eccentric graphs of classical families**:
   complete graphs (`eccentricGraph_top`), edgeless graphs (`eccentricGraph_bot`), star graphs
   (`eccentricGraph_starGraph`, `IsStar.eccentricGraph_eq_top`), complete bipartite graphs
   (`eccentricGraph_completeBipartiteGraph`), paths (`natEccent_pathGraph`,
   `eccentricGraphPathGraphEvenIso`), and cycles (`natEccent_cycleGraph`,
   `eccentricGraph_cycleGraph_even_adj`, `eccentricGraphCycleGraphOddIso`).

## Main declarations

- `SimpleGraph.natEccent`, `SimpleGraph.Connected.coe_natEccent`,
  `SimpleGraph.Connected.dist_le_natEccent`, `SimpleGraph.Connected.exists_dist_eq_natEccent`,
  `SimpleGraph.Connected.natEccent_pos`, `SimpleGraph.Iso.natEccent_eq`
- `SimpleGraph.IsEccentricTo`, `SimpleGraph.eccentricGraph`, `SimpleGraph.Iso.eccentricGraphIso`,
  `SimpleGraph.Connected.eccentricGraph_adj_iff_dist_eq_min`, `SimpleGraph.eccentMatrix`,
  `SimpleGraph.Connected.eccentMatrix_apply_eq_ite_min`,
  `SimpleGraph.adjMatrix_eccentricGraph_eq_indicator_eccentMatrix`,
  `SimpleGraph.Iso.reindex_eccentMatrix`, `SimpleGraph.Iso.det_eccentMatrix_eq`
- `SimpleGraph.eccent_boxProd`, `SimpleGraph.eccent_piBoxProd`,
  `SimpleGraph.Connected.natEccent_boxProd`, `SimpleGraph.Connected.natEccent_piBoxProd`,
  `SimpleGraph.isEccentricTo_boxProd_iff`, `SimpleGraph.isEccentricTo_piBoxProd_iff`,
  `SimpleGraph.eccentricGraph_boxProd_eq_tensorProd`,
  `SimpleGraph.eccentricGraph_piBoxProd_eq_piTensorProd`,
  `SimpleGraph.eccentricGraph_boxPower_top_eq_tensorPow`
- `SimpleGraph.eccentricGraph_top`, `SimpleGraph.eccentricGraph_bot`,
  `SimpleGraph.eccentricGraph_starGraph`, `SimpleGraph.IsStar.eccentricGraph_eq_top`,
  `SimpleGraph.eccentricGraph_completeBipartiteGraph`, `SimpleGraph.natEccent_pathGraph`,
  `SimpleGraph.eccentricGraphPathGraphEvenIso`, `SimpleGraph.natEccent_cycleGraph`,
  `SimpleGraph.eccentricGraph_cycleGraph_even_adj`, `SimpleGraph.eccentricGraphCycleGraphOddIso`

## References

* Anita Arora, Rajiv Mishra, *Eccentric graph of trees and their Cartesian products*,
  arXiv:2309.06338 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Natural Eccentricity, Eccentric Relation, Eccentric Graph, and Eccentricity Matrix -/

section BasicAndMatrix

variable {V W : Type*}

/-- Natural-number vertex eccentricity `(G.eccent v).toNat` (taking value `0` when `G.eccent v = ⊤`
or `V` is subsingleton). -/
noncomputable def natEccent (G : SimpleGraph V) (v : V) : ℕ := (G.eccent v).toNat

/-- Definitional expansion of `SimpleGraph.natEccent`. -/
theorem natEccent_def (G : SimpleGraph V) (v : V) : G.natEccent v = (G.eccent v).toNat := by rfl

/-- When `G.eccent v ≠ ⊤`, casting `G.natEccent v` back to `ℕ∞` recovers `G.eccent v`. -/
theorem coe_natEccent_of_ne_top {G : SimpleGraph V} {v : V} (h : G.eccent v ≠ ⊤) :
    (G.natEccent v : ℕ∞) = G.eccent v := ENat.natCast_toNat h

/-- On a subsingleton vertex type, every vertex has `natEccent` equal to `0`. -/
@[simp, grind =]
theorem natEccent_eq_zero_of_subsingleton [Subsingleton V] (G : SimpleGraph V) (v : V) :
    G.natEccent v = 0 := by
  rw [natEccent_def, G.eccent_eq_zero_of_subsingleton v, ENat.toNat_zero]

private lemma Connected.eccent_ne_top [Finite V] {G : SimpleGraph V} (hG : G.Connected) (v : V) :
    G.eccent v ≠ ⊤ := by
  obtain ⟨w, hw⟩ := G.exists_edist_eq_eccent_of_finite v
  exact hw ▸ edist_ne_top_iff_reachable.mpr (hG v w)

/-- On a finite connected graph, `(G.natEccent v : ℕ∞) = G.eccent v`. -/
theorem Connected.coe_natEccent [Finite V] {G : SimpleGraph V} (hG : G.Connected) (v : V) :
    (G.natEccent v : ℕ∞) = G.eccent v :=
  coe_natEccent_of_ne_top (hG.eccent_ne_top v)

/-- On a finite connected graph, `G.dist u v ≤ G.natEccent u` for all vertices `u, v`. -/
theorem Connected.dist_le_natEccent [Finite V] {G : SimpleGraph V} (hG : G.Connected) (u v : V) :
    G.dist u v ≤ G.natEccent u :=
  ENat.toNat_le_toNat G.edist_le_eccent (hG.eccent_ne_top u)

/-- On a finite connected graph, every vertex `v` has a vertex `u` at distance `G.natEccent v`. -/
theorem Connected.exists_dist_eq_natEccent [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    (v : V) : ∃ u : V, G.dist u v = G.natEccent v := by
  obtain ⟨u, hu⟩ := G.exists_edist_eq_eccent_of_finite v
  refine ⟨u, Nat.cast_injective (R := ℕ∞) ?_⟩
  rw [(hG u v).coe_dist_eq_edist, edist_comm, hu, hG.coe_natEccent]

/-- On a nontrivial finite connected graph, every vertex has positive `natEccent`. -/
theorem Connected.natEccent_pos [Finite V] [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    (v : V) : 0 < G.natEccent v := by
  obtain ⟨u, huv⟩ := exists_ne v
  exact lt_of_lt_of_le (hG.pos_dist_of_ne huv.symm) (hG.dist_le_natEccent v u)

private lemma Iso.eccent_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (v : V) :
    H.eccent (e v) = G.eccent v := by
  rw [eccent, eccent, ← e.surjective.iSup_comp (H.edist (e v))]
  exact iSup_congr fun u ↦ e.edist_eq v u

/-- Graph isomorphisms preserve natural-number vertex eccentricity. -/
@[simp, grind =]
theorem Iso.natEccent_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (v : V) :
    H.natEccent (e v) = G.natEccent v := by
  rw [natEccent_def, natEccent_def, e.eccent_eq]

/-- Vertex `u` is *eccentric to* vertex `v` in `G` if `u ≠ v`, `G.edist u v = G.eccent v`, and
`G.eccent v ≠ ⊤`, i.e., `u` attains the finite nonzero eccentricity of `v`. -/
def IsEccentricTo (G : SimpleGraph V) (u v : V) : Prop :=
  u ≠ v ∧ G.edist u v = G.eccent v ∧ G.eccent v ≠ ⊤

/-- Definitional expansion of `SimpleGraph.IsEccentricTo`. -/
theorem isEccentricTo_def (G : SimpleGraph V) (u v : V) :
    G.IsEccentricTo u v = (u ≠ v ∧ G.edist u v = G.eccent v ∧ G.eccent v ≠ ⊤) := by rfl

/-- Characterization of `SimpleGraph.IsEccentricTo`. -/
@[simp, grind =]
theorem isEccentricTo_iff {G : SimpleGraph V} {u v : V} :
    G.IsEccentricTo u v ↔ u ≠ v ∧ G.edist u v = G.eccent v ∧ G.eccent v ≠ ⊤ := Iff.rfl

theorem IsEccentricTo.ne {G : SimpleGraph V} {u v : V} (h : G.IsEccentricTo u v) : u ≠ v := h.1

theorem IsEccentricTo.edist_eq {G : SimpleGraph V} {u v : V} (h : G.IsEccentricTo u v) :
    G.edist u v = G.eccent v := h.2.1

theorem IsEccentricTo.eccent_ne_top {G : SimpleGraph V} {u v : V} (h : G.IsEccentricTo u v) :
    G.eccent v ≠ ⊤ := h.2.2

/-- If `u` is eccentric to `v`, then `u` and `v` are reachable from each other in `G`. -/
theorem IsEccentricTo.reachable {G : SimpleGraph V} {u v : V} (h : G.IsEccentricTo u v) :
    G.Reachable u v := edist_ne_top_iff_reachable.mp (h.edist_eq ▸ h.eccent_ne_top)

/-- If `u` is eccentric to `v`, then `G.dist u v = G.natEccent v`. -/
theorem IsEccentricTo.dist_eq_natEccent {G : SimpleGraph V} {u v : V} (h : G.IsEccentricTo u v) :
    G.dist u v = G.natEccent v := by rw [dist, h.edist_eq, natEccent_def]

/-- If `u` is eccentric to `v`, then `0 < G.eccent v`. -/
theorem IsEccentricTo.eccent_pos {G : SimpleGraph V} {u v : V} (h : G.IsEccentricTo u v) :
    0 < G.eccent v := h.edist_eq ▸ G.edist_pos_of_ne h.ne

/-- If `u` is eccentric to `v`, then `0 < G.dist u v`. -/
theorem IsEccentricTo.dist_pos {G : SimpleGraph V} {u v : V} (h : G.IsEccentricTo u v) :
    0 < G.dist u v := h.reachable.pos_dist_of_ne h.ne

/-- If `u` is eccentric to `v`, then `G.eccent v ≤ G.eccent u`. -/
theorem IsEccentricTo.eccent_le_eccent {G : SimpleGraph V} {u v : V} (h : G.IsEccentricTo u v) :
    G.eccent v ≤ G.eccent u := h.edist_eq.symm.trans_le G.edist_le_eccent

/-- If `u` is eccentric to `v`, then `G.eccent u` is also finite (`G.eccent u ≤ 2 * G.eccent v`). -/
theorem IsEccentricTo.eccent_ne_top_left {G : SimpleGraph V} {u v : V} (h : G.IsEccentricTo u v) :
    G.eccent u ≠ ⊤ := by
  have hle : G.eccent u ≤ G.eccent v + G.eccent v :=
    (G.eccent_le_iff u _).mpr fun w ↦
      G.edist_triangle.trans (add_le_add h.edist_eq.le G.edist_le_eccent)
  exact ne_top_of_le_ne_top (WithTop.add_ne_top.mpr ⟨h.eccent_ne_top, h.eccent_ne_top⟩) hle

/-- If `u` is eccentric to `v`, then `G.natEccent v ≤ G.natEccent u`. -/
theorem IsEccentricTo.natEccent_le_natEccent {G : SimpleGraph V} {u v : V}
    (h : G.IsEccentricTo u v) : G.natEccent v ≤ G.natEccent u :=
  ENat.toNat_le_toNat h.eccent_le_eccent h.eccent_ne_top_left

/-- On a finite connected graph, `G.IsEccentricTo u v` iff `u ≠ v ∧ G.dist u v = G.natEccent v`. -/
theorem Connected.isEccentricTo_iff_ne_and_dist_eq_natEccent [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) {u v : V} :
    G.IsEccentricTo u v ↔ u ≠ v ∧ G.dist u v = G.natEccent v := by
  refine ⟨fun h ↦ ⟨h.ne, h.dist_eq_natEccent⟩, fun ⟨hne, hd⟩ ↦ ⟨hne, ?_, hG.eccent_ne_top v⟩⟩
  rw [← (hG u v).coe_dist_eq_edist, hd, hG.coe_natEccent]

/-- On a nontrivial finite connected graph, `G.IsEccentricTo u v` iff
`G.dist u v = G.natEccent v`. -/
theorem Connected.isEccentricTo_iff_dist_eq_natEccent [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {u v : V} :
    G.IsEccentricTo u v ↔ G.dist u v = G.natEccent v := by
  rw [hG.isEccentricTo_iff_ne_and_dist_eq_natEccent]
  refine ⟨And.right, fun hd ↦ ⟨fun heq ↦ ?_, hd⟩⟩
  have hpos := hG.natEccent_pos v
  rw [← hd, heq, dist_self] at hpos
  exact Nat.lt_irrefl 0 hpos

/-- On a nontrivial finite connected graph, every vertex `v` has an eccentric partner `u`. -/
theorem Connected.exists_isEccentricTo [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) (v : V) : ∃ u : V, G.IsEccentricTo u v := by
  obtain ⟨u, hu⟩ := hG.exists_dist_eq_natEccent v
  exact ⟨u, hG.isEccentricTo_iff_dist_eq_natEccent.mpr hu⟩

/-- Graph isomorphisms preserve `SimpleGraph.IsEccentricTo`. -/
theorem Iso.isEccentricTo_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {u v : V} :
    H.IsEccentricTo (e u) (e v) ↔ G.IsEccentricTo u v := by
  simp [IsEccentricTo, e.injective.ne_iff, e.edist_eq, e.eccent_eq]

/-- The *eccentric graph* `ecc(G)` of a simple graph `G` (Akiyama–Ando–Avis, 1985): two vertices
`u` and `v` are adjacent iff `u` is eccentric to `v` or `v` is eccentric to `u`. -/
def eccentricGraph (G : SimpleGraph V) : SimpleGraph V where
  Adj u v := G.IsEccentricTo u v ∨ G.IsEccentricTo v u
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.elim (fun h' ↦ h'.ne rfl) (fun h' ↦ h'.ne rfl)⟩

/-- Definitional expansion of `SimpleGraph.eccentricGraph`. -/
theorem eccentricGraph_def (G : SimpleGraph V) :
    G.eccentricGraph =
      { Adj := fun u v ↦ G.IsEccentricTo u v ∨ G.IsEccentricTo v u
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun _ h ↦ h.elim (fun h' ↦ h'.ne rfl) (fun h' ↦ h'.ne rfl)⟩ } := by rfl

/-- Adjacency in `G.eccentricGraph`. -/
@[simp, grind =]
theorem eccentricGraph_adj {G : SimpleGraph V} {u v : V} :
    G.eccentricGraph.Adj u v ↔ G.IsEccentricTo u v ∨ G.IsEccentricTo v u := Iff.rfl

theorem IsEccentricTo.eccentricGraph_adj_left {G : SimpleGraph V} {u v : V}
    (h : G.IsEccentricTo u v) : G.eccentricGraph.Adj u v := Or.inl h

theorem IsEccentricTo.eccentricGraph_adj_right {G : SimpleGraph V} {u v : V}
    (h : G.IsEccentricTo v u) : G.eccentricGraph.Adj u v := Or.inr h

/-- If `G.eccentricGraph.Adj u v` and `G.eccent v ≤ G.eccent u`, then `u` is eccentric to `v`. -/
theorem IsEccentricTo.of_eccentricGraph_adj_of_eccent_le {G : SimpleGraph V} {u v : V}
    (hadj : G.eccentricGraph.Adj u v) (hle : G.eccent v ≤ G.eccent u) :
    G.IsEccentricTo u v := by
  rcases hadj with huv | hvu
  · exact huv
  · have heq : G.eccent u = G.eccent v := le_antisymm hvu.eccent_le_eccent hle
    exact ⟨hvu.ne.symm, by rw [edist_comm, hvu.edist_eq, heq], heq ▸ hvu.eccent_ne_top⟩

/-- If `G.eccentricGraph.Adj u v` and `G.natEccent v ≤ G.natEccent u`, then `u` is eccentric to
`v`. -/
theorem IsEccentricTo.of_eccentricGraph_adj_of_natEccent_le {G : SimpleGraph V} {u v : V}
    (hadj : G.eccentricGraph.Adj u v) (hle : G.natEccent v ≤ G.natEccent u) :
    G.IsEccentricTo u v := by
  have htop : G.eccent u ≠ ⊤ ∧ G.eccent v ≠ ⊤ := by
    rcases hadj with h | h
    · exact ⟨h.eccent_ne_top_left, h.eccent_ne_top⟩
    · exact ⟨h.eccent_ne_top, h.eccent_ne_top_left⟩
  refine IsEccentricTo.of_eccentricGraph_adj_of_eccent_le hadj ?_
  rw [← coe_natEccent_of_ne_top htop.1, ← coe_natEccent_of_ne_top htop.2]
  exact Nat.cast_le.mpr hle

/-- Whenever `G.eccent u = G.eccent v`, adjacency in `G.eccentricGraph` coincides with
`G.IsEccentricTo u v`. -/
theorem eccentricGraph_adj_iff_isEccentricTo_of_eccent_eq {G : SimpleGraph V} {u v : V}
    (heq : G.eccent u = G.eccent v) :
    G.eccentricGraph.Adj u v ↔ G.IsEccentricTo u v :=
  ⟨fun hadj ↦ IsEccentricTo.of_eccentricGraph_adj_of_eccent_le hadj heq.ge, Or.inl⟩

/-- On a nontrivial finite connected graph, `u` and `v` are adjacent in `G.eccentricGraph` iff
`G.dist u v = min (G.natEccent u) (G.natEccent v)`. -/
theorem Connected.eccentricGraph_adj_iff_dist_eq_min [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {u v : V} :
    G.eccentricGraph.Adj u v ↔ G.dist u v = min (G.natEccent u) (G.natEccent v) := by
  constructor
  · rintro (h | h)
    · rw [h.dist_eq_natEccent, min_eq_right h.natEccent_le_natEccent]
    · rw [dist_comm, h.dist_eq_natEccent, min_eq_left h.natEccent_le_natEccent]
  · intro hd
    rcases le_total (G.natEccent u) (G.natEccent v) with hle | hle
    · rw [min_eq_left hle] at hd
      exact Or.inr (hG.isEccentricTo_iff_dist_eq_natEccent.mpr (by rwa [dist_comm]))
    · rw [min_eq_right hle] at hd
      exact Or.inl (hG.isEccentricTo_iff_dist_eq_natEccent.mpr hd)

/-- On a subsingleton vertex type, the eccentric graph of any graph is `⊥`. -/
theorem eccentricGraph_of_subsingleton [Subsingleton V] (G : SimpleGraph V) :
    G.eccentricGraph = ⊥ := by
  ext u v; rw [Subsingleton.elim u v]; simp

/-- The eccentric graph of the edgeless graph `⊥` is `⊥`. -/
@[simp, grind =]
theorem eccentricGraph_bot : (⊥ : SimpleGraph V).eccentricGraph = ⊥ := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · exact eccentricGraph_of_subsingleton _
  · ext u v; simp [eccent_bot]

/-- A graph isomorphism `e : G ≃g H` induces `G.eccentricGraph ≃g H.eccentricGraph`. -/
def Iso.eccentricGraphIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.eccentricGraph ≃g H.eccentricGraph where
  toEquiv := e.toEquiv
  map_rel_iff' {u v} := by
    change H.eccentricGraph.Adj (e u) (e v) ↔ G.eccentricGraph.Adj u v
    rw [eccentricGraph_adj, eccentricGraph_adj, e.isEccentricTo_iff, e.isEccentricTo_iff]

@[simp, grind =]
theorem Iso.eccentricGraphIso_apply {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (v : V) :
    e.eccentricGraphIso v = e v := by rfl

@[simp, grind =]
theorem Iso.eccentricGraphIso_symm {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    e.eccentricGraphIso.symm = e.symm.eccentricGraphIso := by rfl

/-- The *eccentricity matrix* `ℰ(G)` of a simple graph `G` with entries in `R` (Wang–Lu–Belardo–
Randić, 2018): `(u, v)`-entry `(G.dist u v : R)` when `G.eccentricGraph.Adj u v`, and `0`
otherwise. -/
noncomputable def eccentMatrix (G : SimpleGraph V) (R : Type*) [Zero R] [NatCast R] :
    Matrix V V R := by
  classical
  exact Matrix.of fun u v ↦ if G.eccentricGraph.Adj u v then (G.dist u v : R) else 0

/-- Explicit entry formula for `SimpleGraph.eccentMatrix` given a decidability instance on
`G.eccentricGraph.Adj`. -/
theorem eccentMatrix_apply (G : SimpleGraph V) [DecidableRel G.eccentricGraph.Adj] (R : Type*)
    [Zero R] [NatCast R] (u v : V) :
    G.eccentMatrix R u v = if G.eccentricGraph.Adj u v then (G.dist u v : R) else 0 := by
  classical
  unfold eccentMatrix
  simp only [Matrix.of_apply]
  congr

/-- Entry of `G.eccentMatrix R` on an edge of `G.eccentricGraph`. -/
theorem eccentMatrix_apply_of_adj {G : SimpleGraph V} (R : Type*) [Zero R] [NatCast R] {u v : V}
    (h : G.eccentricGraph.Adj u v) : G.eccentMatrix R u v = (G.dist u v : R) := by
  classical
  unfold eccentMatrix
  rw [Matrix.of_apply, ite_eq_left_iff]
  exact fun hn ↦ (hn h).elim

/-- Entry of `G.eccentMatrix R` on a non-edge of `G.eccentricGraph`. -/
theorem eccentMatrix_apply_of_not_adj {G : SimpleGraph V} (R : Type*) [Zero R] [NatCast R]
    {u v : V} (h : ¬ G.eccentricGraph.Adj u v) : G.eccentMatrix R u v = 0 := by
  classical
  unfold eccentMatrix
  rw [Matrix.of_apply, ite_eq_right_iff]
  exact fun ha ↦ (h ha).elim

/-- Every diagonal entry of `G.eccentMatrix R` is `0`. -/
@[simp, grind =]
theorem eccentMatrix_diag (G : SimpleGraph V) (R : Type*) [Zero R] [NatCast R] (v : V) :
    G.eccentMatrix R v v = 0 :=
  G.eccentMatrix_apply_of_not_adj R (G.eccentricGraph.loopless.irrefl v)

/-- The eccentricity matrix `G.eccentMatrix R` is symmetric. -/
theorem isSymm_eccentMatrix (G : SimpleGraph V) (R : Type*) [Zero R] [NatCast R] :
    (G.eccentMatrix R).IsSymm := by
  ext u v
  rw [Matrix.transpose_apply]
  by_cases h : G.eccentricGraph.Adj u v
  · rw [G.eccentMatrix_apply_of_adj R h.symm, G.eccentMatrix_apply_of_adj R h, dist_comm]
  · rw [G.eccentMatrix_apply_of_not_adj R (fun hv ↦ h hv.symm), G.eccentMatrix_apply_of_not_adj R h]

/-- On a nontrivial finite connected graph, `G.eccentMatrix R u v` equals `(G.dist u v : R)` when
`G.dist u v = min (G.natEccent u) (G.natEccent v)` and `0` otherwise. -/
theorem Connected.eccentMatrix_apply_eq_ite_min_of_nontrivial [Finite V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) (R : Type*) [Zero R] [NatCast R] (u v : V) :
    G.eccentMatrix R u v =
      if G.dist u v = min (G.natEccent u) (G.natEccent v) then (G.dist u v : R) else 0 := by
  by_cases h : G.eccentricGraph.Adj u v
  · rw [G.eccentMatrix_apply_of_adj R h, eq_comm, ite_eq_left_iff]
    exact fun hn ↦ (hn (hG.eccentricGraph_adj_iff_dist_eq_min.mp h)).elim
  · rw [G.eccentMatrix_apply_of_not_adj R h, eq_comm, ite_eq_right_iff]
    exact fun hd ↦ (h (hG.eccentricGraph_adj_iff_dist_eq_min.mpr hd)).elim

/-- On any finite connected graph (including subsingleton vertex types) over an `AddMonoidWithOne`,
`G.eccentMatrix R u v` equals `(G.dist u v : R)` when
`G.dist u v = min (G.natEccent u) (G.natEccent v)` and `0` otherwise. -/
theorem Connected.eccentMatrix_apply_eq_ite_min [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    (R : Type*) [AddMonoidWithOne R] (u v : V) :
    G.eccentMatrix R u v =
      if G.dist u v = min (G.natEccent u) (G.natEccent v) then (G.dist u v : R) else 0 := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · obtain rfl := Subsingleton.elim u v; simp
  · exact hG.eccentMatrix_apply_eq_ite_min_of_nontrivial R u v

/-- Over any `AddMonoidWithOne` of characteristic zero, an entry `G.eccentMatrix R u v` is nonzero
if and only if `G.eccentricGraph.Adj u v`. -/
theorem eccentMatrix_ne_zero_iff {G : SimpleGraph V} (R : Type*) [AddMonoidWithOne R] [CharZero R]
    {u v : V} : G.eccentMatrix R u v ≠ 0 ↔ G.eccentricGraph.Adj u v := by
  by_cases h : G.eccentricGraph.Adj u v
  · rw [G.eccentMatrix_apply_of_adj R h]
    refine ⟨fun _ ↦ h, fun _ ↦ Nat.cast_ne_zero.mpr ?_⟩
    rcases h with huv | hvu
    · exact huv.dist_pos.ne'
    · rw [dist_comm]; exact hvu.dist_pos.ne'
  · rw [G.eccentMatrix_apply_of_not_adj R h]
    exact ⟨fun h0 ↦ (h0 rfl).elim, fun ha ↦ (h ha).elim⟩

/-- Replacing nonzero entries of `G.eccentMatrix R` (in characteristic zero) by `1 : S` recovers the
adjacency matrix `G.eccentricGraph.adjMatrix S`. -/
theorem adjMatrix_eccentricGraph_eq_indicator_eccentMatrix (G : SimpleGraph V)
    [DecidableRel G.eccentricGraph.Adj] (R : Type*) [AddMonoidWithOne R] [CharZero R]
    [DecidableEq R] (S : Type*) [Zero S] [One S] :
    (Matrix.of fun u v ↦ if G.eccentMatrix R u v ≠ 0 then (1 : S) else 0) =
      G.eccentricGraph.adjMatrix S := by
  ext u v
  rw [Matrix.of_apply, adjMatrix_apply]
  by_cases h : G.eccentricGraph.Adj u v
  · rw [ite_eq_left_iff.mpr fun hn ↦ (hn ((G.eccentMatrix_ne_zero_iff R).mpr h)).elim,
      ite_eq_left_iff.mpr fun hn ↦ (hn h).elim]
  · rw [ite_eq_right_iff.mpr fun hn ↦ (h ((G.eccentMatrix_ne_zero_iff R).mp hn)).elim,
      ite_eq_right_iff.mpr fun hn ↦ (h hn).elim]

/-- Graph isomorphisms conjugate `eccentMatrix` via `Matrix.reindex`. -/
theorem Iso.reindex_eccentMatrix {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (R : Type*)
    [Zero R] [NatCast R] :
    Matrix.reindex e.toEquiv e.toEquiv (G.eccentMatrix R) = H.eccentMatrix R := by
  ext u v
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  change G.eccentMatrix R (e.symm u) (e.symm v) = H.eccentMatrix R u v
  have hadj : G.eccentricGraph.Adj (e.symm u) (e.symm v) ↔ H.eccentricGraph.Adj u v := by
    rw [eccentricGraph_adj, eccentricGraph_adj, ← e.symm.isEccentricTo_iff,
      ← e.symm.isEccentricTo_iff]
  by_cases h : H.eccentricGraph.Adj u v
  · rw [G.eccentMatrix_apply_of_adj R (hadj.mpr h), H.eccentMatrix_apply_of_adj R h]
    exact congrArg (Nat.cast (R := R)) (e.symm.dist_eq u v)
  · rw [G.eccentMatrix_apply_of_not_adj R (mt hadj.mp h), H.eccentMatrix_apply_of_not_adj R h]

/-- Isomorphic finite graphs have equal eccentricity-matrix determinants over any commutative
ring. -/
theorem Iso.det_eccentMatrix_eq [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (R : Type*) [CommRing R] :
    (G.eccentMatrix R).det = (H.eccentMatrix R).det := by
  rw [← e.reindex_eccentMatrix R, Matrix.det_reindex_self]

end BasicAndMatrix

/-! ### 2. Cartesian Products and Constant-Eccentricity Tensor Product Laws -/

section BoxAndTensorProducts

private lemma enat_add_ne_top {a b : ℕ∞} : a + b ≠ ⊤ ↔ a ≠ ⊤ ∧ b ≠ ⊤ := by simp

/-- Extended eccentricity is additive across binary Cartesian box products `G □ H`. -/
@[simp, grind =]
theorem eccent_boxProd {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (u : V × W) :
    (G □ H).eccent u = G.eccent u.1 + H.eccent u.2 := by
  refine le_antisymm ((eccent_le_iff _ _).mpr fun v ↦ ?_) ?_
  · rw [edist_boxProd]; exact add_le_add G.edist_le_eccent H.edist_le_eccent
  · by_cases htop : G.eccent u.1 = ⊤ ∨ H.eccent u.2 = ⊤
    · have hsum_top : G.eccent u.1 + H.eccent u.2 = ⊤ := by
        rcases htop with h1 | h2
        · simp [h1]
        · simp [h2]
      rw [hsum_top, top_le_iff]
      refine WithTop.eq_top_iff_forall_gt.mpr fun b ↦ ?_
      rcases htop with h1 | h2
      · have hb' : (b : ℕ∞) < ⨆ v₁, G.edist u.1 v₁ :=
          show (b : ℕ∞) < G.eccent u.1 by rw [h1]; exact ENat.natCast_lt_top b
        obtain ⟨v₁, hv₁⟩ := lt_iSup_iff.mp hb'
        calc (b : ℕ∞) < G.edist u.1 v₁ := hv₁
          _ ≤ G.edist u.1 v₁ + H.edist u.2 u.2 := le_self_add
          _ = (G □ H).edist u (v₁, u.2) := (edist_boxProd u (v₁, u.2)).symm
          _ ≤ (G □ H).eccent u := (G □ H).edist_le_eccent
      · have hb' : (b : ℕ∞) < ⨆ v₂, H.edist u.2 v₂ :=
          show (b : ℕ∞) < H.eccent u.2 by rw [h2]; exact ENat.natCast_lt_top b
        obtain ⟨v₂, hv₂⟩ := lt_iSup_iff.mp hb'
        calc (b : ℕ∞) < H.edist u.2 v₂ := hv₂
          _ ≤ G.edist u.1 u.1 + H.edist u.2 v₂ := le_add_self
          _ = (G □ H).edist u (u.1, v₂) := (edist_boxProd u (u.1, v₂)).symm
          _ ≤ (G □ H).eccent u := (G □ H).edist_le_eccent
    · push Not at htop
      have : Nonempty V := ⟨u.1⟩
      have : Nonempty W := ⟨u.2⟩
      obtain ⟨v₁, hv₁⟩ := ENat.exists_eq_iSup_of_lt_top (f := G.edist u.1) htop.1.lt_top
      obtain ⟨v₂, hv₂⟩ := ENat.exists_eq_iSup_of_lt_top (f := H.edist u.2) htop.2.lt_top
      have he1 : G.eccent u.1 = G.edist u.1 v₁ := hv₁.symm
      have he2 : H.eccent u.2 = H.edist u.2 v₂ := hv₂.symm
      calc G.eccent u.1 + H.eccent u.2
          = G.edist u.1 v₁ + H.edist u.2 v₂ := by rw [he1, he2]
        _ = (G □ H).edist u (v₁, v₂) := (edist_boxProd u (v₁, v₂)).symm
        _ ≤ (G □ H).eccent u := (G □ H).edist_le_eccent

/-- Extended eccentricity is coordinatewise additive across finite indexed Cartesian box products
`SimpleGraph.piBoxProd`. -/
@[simp, grind =]
theorem eccent_piBoxProd {ι : Type*} [Fintype ι] {V : ι → Type*} (G : ∀ i, SimpleGraph (V i))
    (u : ∀ i, V i) : (piBoxProd G).eccent u = ∑ i, (G i).eccent (u i) := by
  classical
  refine le_antisymm ((eccent_le_iff _ _).mpr fun v ↦ ?_) ?_
  · rw [edist_piBoxProd]; exact Finset.sum_le_sum fun i _ ↦ (G i).edist_le_eccent
  · by_cases htop : ∃ i : ι, (G i).eccent (u i) = ⊤
    · obtain ⟨i₀, hi₀⟩ := htop
      have hsum_top : (∑ i, (G i).eccent (u i)) = ⊤ := eq_top_iff.mpr <|
        hi₀ ▸ Finset.single_le_sum (f := fun i ↦ (G i).eccent (u i))
          (fun _ _ ↦ _root_.zero_le) (Finset.mem_univ i₀)
      rw [hsum_top, top_le_iff]
      refine WithTop.eq_top_iff_forall_gt.mpr fun b ↦ ?_
      have hb' : (b : ℕ∞) < ⨆ w, (G i₀).edist (u i₀) w :=
        show (b : ℕ∞) < (G i₀).eccent (u i₀) by rw [hi₀]; exact ENat.natCast_lt_top b
      obtain ⟨w₀, hw₀⟩ := lt_iSup_iff.mp hb'
      let v : ∀ i, V i := Function.update u i₀ w₀
      refine hw₀.trans_le ?_
      calc (G i₀).edist (u i₀) w₀ = (G i₀).edist (u i₀) (v i₀) := by simp [v]
        _ ≤ ∑ i, (G i).edist (u i) (v i) :=
            Finset.single_le_sum (f := fun i ↦ (G i).edist (u i) (v i))
              (fun _ _ ↦ _root_.zero_le) (Finset.mem_univ i₀)
        _ = (piBoxProd G).edist u v := (edist_piBoxProd G u v).symm
        _ ≤ (piBoxProd G).eccent u := (piBoxProd G).edist_le_eccent
    · push Not at htop
      have hex : ∀ i : ι, ∃ w : V i, (G i).edist (u i) w = (G i).eccent (u i) := fun i ↦ by
        have : Nonempty (V i) := ⟨u i⟩
        exact ENat.exists_eq_iSup_of_lt_top (f := (G i).edist (u i)) (htop i).lt_top
      choose v hv using hex
      calc ∑ i, (G i).eccent (u i)
          = ∑ i, (G i).edist (u i) (v i) := Finset.sum_congr rfl fun i _ ↦ (hv i).symm
        _ = (piBoxProd G).edist u v := (edist_piBoxProd G u v).symm
        _ ≤ (piBoxProd G).eccent u := (piBoxProd G).edist_le_eccent

/-- Natural eccentricity is additive across binary box products of finite connected graphs. -/
theorem Connected.natEccent_boxProd {V W : Type*} [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected) (u : V × W) :
    (G □ H).natEccent u = G.natEccent u.1 + H.natEccent u.2 := by
  rw [natEccent_def, eccent_boxProd, ENat.toNat_add (hG.eccent_ne_top u.1) (hH.eccent_ne_top u.2),
    ← natEccent_def, ← natEccent_def]

/-- Natural eccentricity is coordinatewise additive across finite indexed box products of finite
connected graphs. -/
theorem Connected.natEccent_piBoxProd {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, Finite (V i)]
    {G : ∀ i, SimpleGraph (V i)} (hG : ∀ i, (G i).Connected) (u : ∀ i, V i) :
    (_root_.SimpleGraph.piBoxProd G).natEccent u = ∑ i, (G i).natEccent (u i) := by
  refine Nat.cast_injective (R := ℕ∞) ?_
  rw [(Connected.piBoxProd hG).coe_natEccent, eccent_piBoxProd, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ ((hG i).coe_natEccent (u i)).symm

/-- Over nontrivial factors, `(G □ H).IsEccentricTo u v` holds iff `G.IsEccentricTo u.1 v.1` and
`H.IsEccentricTo u.2 v.2`. -/
theorem isEccentricTo_boxProd_iff {V W : Type*} [Nontrivial V] [Nontrivial W] {G : SimpleGraph V}
    {H : SimpleGraph W} {u v : V × W} :
    (G □ H).IsEccentricTo u v ↔ G.IsEccentricTo u.1 v.1 ∧ H.IsEccentricTo u.2 v.2 := by
  constructor
  · rintro ⟨_, hed, htop⟩
    rw [eccent_boxProd, enat_add_ne_top] at htop
    rw [edist_boxProd, eccent_boxProd] at hed
    have hle1 : G.edist u.1 v.1 ≤ G.eccent v.1 := by rw [edist_comm]; exact G.edist_le_eccent
    have hle2 : H.edist u.2 v.2 ≤ H.eccent v.2 := by rw [edist_comm]; exact H.edist_le_eccent
    have hd1_top : G.edist u.1 v.1 ≠ ⊤ := ne_top_of_le_ne_top htop.1 hle1
    have hd2_top : H.edist u.2 v.2 ≠ ⊤ := ne_top_of_le_ne_top htop.2 hle2
    have hnat_eq : (G.edist u.1 v.1).toNat + (H.edist u.2 v.2).toNat =
        (G.eccent v.1).toNat + (H.eccent v.2).toNat := by
      rw [← ENat.toNat_add hd1_top hd2_top, hed, ENat.toNat_add htop.1 htop.2]
    have hnat_le1 := ENat.toNat_le_toNat hle1 htop.1
    have hnat_le2 := ENat.toNat_le_toNat hle2 htop.2
    have heq1 : G.edist u.1 v.1 = G.eccent v.1 := by
      rw [← ENat.natCast_toNat hd1_top, ← ENat.natCast_toNat htop.1]; congr 1; omega
    have heq2 : H.edist u.2 v.2 = H.eccent v.2 := by
      rw [← ENat.natCast_toNat hd2_top, ← ENat.natCast_toNat htop.2]; congr 1; omega
    have hne1 : u.1 ≠ v.1 := by
      rintro h; have hp := (G.eccent_pos_iff v.1).mpr ‹Nontrivial V›
      rw [← heq1, h, edist_self] at hp; exact lt_irrefl 0 hp
    have hne2 : u.2 ≠ v.2 := by
      rintro h; have hp := (H.eccent_pos_iff v.2).mpr ‹Nontrivial W›
      rw [← heq2, h, edist_self] at hp; exact lt_irrefl 0 hp
    exact ⟨⟨hne1, heq1, htop.1⟩, ⟨hne2, heq2, htop.2⟩⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun h ↦ h1.ne (congrArg Prod.fst h), ?_, ?_⟩
    · rw [edist_boxProd, eccent_boxProd, h1.edist_eq, h2.edist_eq]
    · rw [eccent_boxProd, enat_add_ne_top]; exact ⟨h1.eccent_ne_top, h2.eccent_ne_top⟩

private lemma enat_sum_ne_top_iff {ι : Type*} (s : Finset ι) (f : ι → ℕ∞) :
    (∑ i ∈ s, f i) ≠ ⊤ ↔ ∀ i ∈ s, f i ≠ ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, enat_add_ne_top, ih, Finset.forall_mem_insert]

private lemma enat_sum_toNat {ι : Type*} (s : Finset ι) (f : ι → ℕ∞) (hf : ∀ i ∈ s, f i ≠ ⊤) :
    (∑ i ∈ s, f i).toNat = ∑ i ∈ s, (f i).toNat := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_top := hf a (Finset.mem_insert_self a s)
    have hs_top : ∀ i ∈ s, f i ≠ ⊤ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, ENat.toNat_add ha_top ((enat_sum_ne_top_iff s f).mpr hs_top),
      Finset.sum_insert ha, ih hs_top]

/-- Over a nonempty finite index type and nontrivial factors, `(piBoxProd G).IsEccentricTo u v`
holds iff `(G i).IsEccentricTo (u i) (v i)` for every `i`. -/
theorem isEccentricTo_piBoxProd_iff {ι : Type*} [Finite ι] [Nonempty ι] {V : ι → Type*}
    [∀ i, Nontrivial (V i)] {G : ∀ i, SimpleGraph (V i)} {u v : ∀ i, V i} :
    (piBoxProd G).IsEccentricTo u v ↔ ∀ i, (G i).IsEccentricTo (u i) (v i) := by
  have := Fintype.ofFinite ι
  constructor
  · rintro ⟨_, hed, htop⟩
    rw [eccent_piBoxProd, enat_sum_ne_top_iff] at htop
    rw [edist_piBoxProd, eccent_piBoxProd] at hed
    have hle : ∀ i, (G i).edist (u i) (v i) ≤ (G i).eccent (v i) := fun i ↦ by
      rw [edist_comm]; exact (G i).edist_le_eccent
    have hd_top : ∀ i ∈ Finset.univ, (G i).edist (u i) (v i) ≠ ⊤ :=
      fun i hi ↦ ne_top_of_le_ne_top (htop i hi) (hle i)
    have hsum_nat : ∑ i : ι, ((G i).edist (u i) (v i)).toNat =
        ∑ i : ι, ((G i).eccent (v i)).toNat := by
      rw [← enat_sum_toNat Finset.univ _ hd_top, hed, enat_sum_toNat Finset.univ _ htop]
    have hpt_nat : ∀ i ∈ (Finset.univ : Finset ι),
        ((G i).edist (u i) (v i)).toNat = ((G i).eccent (v i)).toNat :=
      (Finset.sum_eq_sum_iff_of_le fun i hi ↦ ENat.toNat_le_toNat (hle i) (htop i hi)).mp hsum_nat
    intro i
    have heq : (G i).edist (u i) (v i) = (G i).eccent (v i) := by
      rw [← ENat.natCast_toNat (hd_top i (Finset.mem_univ i)),
        ← ENat.natCast_toNat (htop i (Finset.mem_univ i)), hpt_nat i (Finset.mem_univ i)]
    have hne : u i ≠ v i := by
      intro h; have hp := ((G i).eccent_pos_iff (v i)).mpr inferInstance
      rw [← heq, h, edist_self] at hp; exact lt_irrefl 0 hp
    exact ⟨hne, heq, htop i (Finset.mem_univ i)⟩
  · intro h
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    refine ⟨fun heq ↦ (h i₀).ne (congrFun heq i₀), ?_, ?_⟩
    · rw [edist_piBoxProd, eccent_piBoxProd]
      exact Finset.sum_congr rfl fun i _ ↦ (h i).edist_eq
    · rw [eccent_piBoxProd, enat_sum_ne_top_iff]
      exact fun i _ ↦ (h i).eccent_ne_top

/-- **Akiyama–Ando–Avis Product Theorem (binary form)**: if `G` and `H` are simple graphs on
nontrivial vertex types each having constant extended eccentricity, then
`(G □ H).eccentricGraph = G.eccentricGraph.tensorProd H.eccentricGraph`. -/
theorem eccentricGraph_boxProd_eq_tensorProd {V W : Type*} [Nontrivial V] [Nontrivial W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : ∀ u v : V, G.eccent u = G.eccent v) (hH : ∀ x y : W, H.eccent x = H.eccent y) :
    (G □ H).eccentricGraph = G.eccentricGraph.tensorProd H.eccentricGraph := by
  ext x y
  have hGH : (G □ H).eccent x = (G □ H).eccent y := by
    rw [eccent_boxProd, eccent_boxProd, hG x.1 y.1, hH x.2 y.2]
  rw [eccentricGraph_adj_iff_isEccentricTo_of_eccent_eq hGH, isEccentricTo_boxProd_iff,
    tensorProd_adj, eccentricGraph_adj_iff_isEccentricTo_of_eccent_eq (hG x.1 y.1),
    eccentricGraph_adj_iff_isEccentricTo_of_eccent_eq (hH x.2 y.2)]

/-- **Akiyama–Ando–Avis Product Theorem (indexed form)**: for any finite family `G` of simple
graphs on nontrivial vertex types each having constant extended eccentricity,
`(piBoxProd G).eccentricGraph = piTensorProd (fun i ↦ (G i).eccentricGraph)`. -/
theorem eccentricGraph_piBoxProd_eq_piTensorProd {ι : Type*} [Finite ι] {V : ι → Type*}
    [∀ i, Nontrivial (V i)] {G : ∀ i, SimpleGraph (V i)}
    (hG : ∀ (i : ι) (u v : V i), (G i).eccent u = (G i).eccent v) :
    (piBoxProd G).eccentricGraph = piTensorProd (fun i ↦ (G i).eccentricGraph) := by
  have := Fintype.ofFinite ι
  rcases isEmpty_or_nonempty ι with hE | hNE
  · rw [eccentricGraph_of_subsingleton, piTensorProd_of_isEmpty]
  · ext x y
    have hP : (piBoxProd G).eccent x = (piBoxProd G).eccent y := by
      rw [eccent_piBoxProd, eccent_piBoxProd]
      exact Finset.sum_congr rfl fun i _ ↦ hG i (x i) (y i)
    rw [eccentricGraph_adj_iff_isEccentricTo_of_eccent_eq hP, isEccentricTo_piBoxProd_iff,
      piTensorProd_adj_of_nonempty]
    exact forall_congr' fun i ↦
      (eccentricGraph_adj_iff_isEccentricTo_of_eccent_eq (hG i (x i) (y i))).symm

/-- For every dimension `d : ℕ` and nontrivial vertex type `V`, the eccentric graph of the `d`-fold
box power `boxPower d (⊤ : SimpleGraph V)` equals `(⊤ : SimpleGraph V).tensorPow d`. -/
theorem eccentricGraph_boxPower_top_eq_tensorPow (d : ℕ) (V : Type*) [Nontrivial V] :
    (boxPower d (⊤ : SimpleGraph V)).eccentricGraph = (⊤ : SimpleGraph V).tensorPow d := by
  have hconst : ∀ (_ : Fin d) (u v : V),
      (⊤ : SimpleGraph V).eccent u = (⊤ : SimpleGraph V).eccent v := fun _ _ _ ↦ by simp
  have htop : (⊤ : SimpleGraph V).eccentricGraph = ⊤ := by
    ext u v
    by_cases huv : u = v <;> simp [IsEccentricTo, huv, edist_top_of_ne]
  rw [boxPower_def, eccentricGraph_piBoxProd_eq_piTensorProd hconst, tensorPow_def]
  simp [htop]

end BoxAndTensorProducts

/-! ### 3. Exact Eccentric Graphs of Classical Graph Families -/

section ClassicalFamilies

/-- The eccentric graph of the complete graph `⊤` on any vertex type `V` is `⊤`. -/
@[simp, grind =]
theorem eccentricGraph_top {V : Type*} : (⊤ : SimpleGraph V).eccentricGraph = ⊤ := by
  ext u v
  by_cases huv : u = v
  · simp [huv]
  · have : Nontrivial V := ⟨u, v, huv⟩
    simp [IsEccentricTo, huv, edist_top_of_ne huv]

/-- For every vertex type `V` and every center `c : V`, `(starGraph c).eccentricGraph = ⊤`. -/
@[simp, grind =]
theorem eccentricGraph_starGraph {V : Type*} (c : V) :
    (starGraph c).eccentricGraph = ⊤ := by
  classical
  ext u v
  by_cases huv : u = v
  · simp [huv]
  · have : Nontrivial V := ⟨u, v, huv⟩
    have hc_ecc : (starGraph c).eccent c = 1 :=
      ((starGraph c).eccent_eq_one_iff c).mpr fun w hcw ↦ starGraph_center_adj hcw
    refine ⟨fun _ ↦ huv, fun _ ↦ ?_⟩
    rw [eccentricGraph_adj]
    by_cases hvc : v = c
    · subst hvc
      exact Or.inl ⟨huv, by simp [edist_starGraph, huv, hc_ecc], by simp [hc_ecc]⟩
    · by_cases huc : u = c
      · subst huc
        exact Or.inr ⟨Ne.symm huv, by simp [edist_starGraph, Ne.symm huv, hc_ecc], by simp [hc_ecc]⟩
      · have hv_ecc : (starGraph c).eccent v = 2 := by
          refine le_antisymm ((eccent_le_iff _ _).mpr fun w ↦ ?_) ?_
          · rw [edist_starGraph]; split_ifs <;> decide
          · calc (2 : ℕ∞) = (starGraph c).edist v u := by
                  simp [edist_starGraph, Ne.symm huv, hvc, huc]
              _ ≤ (starGraph c).eccent v := (starGraph c).edist_le_eccent
        exact Or.inl ⟨huv, by simp [edist_starGraph, huv, huc, hvc, hv_ecc], by simp [hv_ecc]⟩

/-- Every star graph `G` (`G.IsStar`) satisfies `G.eccentricGraph = ⊤`. -/
theorem IsStar.eccentricGraph_eq_top {V : Type*} {G : SimpleGraph V} (hG : G.IsStar) :
    G.eccentricGraph = ⊤ := by
  obtain ⟨c, hc⟩ := isStar_iff_exists_center_adj_iff.mp hG
  have heq : G = starGraph c := by ext u v; simp [hc]
  rw [heq, eccentricGraph_starGraph]

/-- On `completeBipartiteGraph α β` with nontrivial parts, every vertex has eccentricity `2`. -/
theorem eccent_completeBipartiteGraph_eq_two {α β : Type*} [Nontrivial α] [Nontrivial β]
    (v : α ⊕ β) : (completeBipartiteGraph α β).eccent v = 2 := by
  have hed_lr : ∀ (a : α) (b : β), (completeBipartiteGraph α β).edist (.inl a) (.inr b) = 1 :=
    fun a b ↦ edist_eq_one_iff_adj.mpr (Or.inl ⟨rfl, rfl⟩)
  have hed_ll : ∀ {a₁ a₂ : α}, a₁ ≠ a₂ →
      (completeBipartiteGraph α β).edist (.inl a₁) (.inl a₂) = 2 := fun hne ↦ by
    obtain ⟨b⟩ := ‹Nontrivial β›.to_nonempty
    exact edist_eq_two_iff.mpr
      ⟨Sum.inl_injective.ne hne, by simp, ⟨.inr b, by simp [mem_commonNeighbors]⟩⟩
  have hed_rr : ∀ {b₁ b₂ : β}, b₁ ≠ b₂ →
      (completeBipartiteGraph α β).edist (.inr b₁) (.inr b₂) = 2 := fun hne ↦ by
    obtain ⟨a⟩ := ‹Nontrivial α›.to_nonempty
    exact edist_eq_two_iff.mpr
      ⟨Sum.inr_injective.ne hne, by simp, ⟨.inl a, by simp [mem_commonNeighbors]⟩⟩
  refine le_antisymm ((eccent_le_iff _ _).mpr fun w ↦ ?_) ?_
  · rcases v with a₁ | b₁ <;> rcases w with a₂ | b₂
    · rcases eq_or_ne a₁ a₂ with rfl | hne <;> [simp; rw [hed_ll hne]]
    · rw [hed_lr]; decide
    · rw [edist_comm, hed_lr]; decide
    · rcases eq_or_ne b₁ b₂ with rfl | hne <;> [simp; rw [hed_rr hne]]
  · rcases v with a | b
    · obtain ⟨a', ha'⟩ := exists_ne a
      exact (hed_ll ha'.symm).symm.trans_le (completeBipartiteGraph α β).edist_le_eccent
    · obtain ⟨b', hb'⟩ := exists_ne b
      exact (hed_rr hb'.symm).symm.trans_le (completeBipartiteGraph α β).edist_le_eccent

/-- When both parts are nontrivial, `(completeBipartiteGraph α β).eccentricGraph` is the disjoint
union of cliques `(⊤ : SimpleGraph α) ⊕g (⊤ : SimpleGraph β)`. -/
theorem eccentricGraph_completeBipartiteGraph {α β : Type*} [Nontrivial α] [Nontrivial β] :
    (completeBipartiteGraph α β).eccentricGraph = (⊤ : SimpleGraph α) ⊕g (⊤ : SimpleGraph β) := by
  ext u v
  have hconst := eccent_completeBipartiteGraph_eq_two (α := α) (β := β)
  rw [eccentricGraph_adj_iff_isEccentricTo_of_eccent_eq (by rw [hconst, hconst]),
    isEccentricTo_iff, hconst]
  rcases u with a₁ | b₁ <;> rcases v with a₂ | b₂
  · simp only [Sum.inl.injEq, ne_eq, sum_adj, top_adj]
    refine ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, ?_, by decide⟩⟩
    obtain ⟨b⟩ := ‹Nontrivial β›.to_nonempty
    exact edist_eq_two_iff.mpr
      ⟨Sum.inl_injective.ne hne, by simp, ⟨.inr b, by simp [mem_commonNeighbors]⟩⟩
  · have hed : (completeBipartiteGraph α β).edist (.inl a₁) (.inr b₂) = 1 :=
      edist_eq_one_iff_adj.mpr (Or.inl ⟨rfl, rfl⟩)
    simp [hed]
  · have hed : (completeBipartiteGraph α β).edist (.inr b₁) (.inl a₂) = 1 :=
      edist_eq_one_iff_adj.mpr (Or.inr ⟨rfl, rfl⟩)
    simp [hed]
  · simp only [Sum.inr.injEq, ne_eq, sum_adj, top_adj]
    refine ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, ?_, by decide⟩⟩
    obtain ⟨a⟩ := ‹Nontrivial α›.to_nonempty
    exact edist_eq_two_iff.mpr
      ⟨Sum.inr_injective.ne hne, by simp, ⟨.inl a, by simp [mem_commonNeighbors]⟩⟩

/-- Equivalently, when both parts are nontrivial, `(completeBipartiteGraph α β).eccentricGraph`
equals the graph complement `(completeBipartiteGraph α β)ᶜ`. -/
theorem eccentricGraph_completeBipartiteGraph_eq_compl {α β : Type*} [Nontrivial α]
    [Nontrivial β] :
    (completeBipartiteGraph α β).eccentricGraph = (completeBipartiteGraph α β)ᶜ := by
  rw [eccentricGraph_completeBipartiteGraph]
  ext u v; rcases u with a₁ | b₁ <;> rcases v with a₂ | b₂ <;> simp

private lemma dist_pathGraph_eq_max_sub_min {n : ℕ} (i j : Fin n) :
    (pathGraph n).dist i j = max i.val j.val - min i.val j.val := by
  rw [dist_pathGraph]; omega

private lemma eccent_pathGraph {n : ℕ} (i : Fin n) :
    (pathGraph n).eccent i = (max i.val (n - 1 - i.val) : ℕ) := by
  refine le_antisymm ((eccent_le_iff _ _).mpr fun j ↦ ?_) ?_
  · rw [edist_pathGraph, Nat.cast_le]; omega
  · rcases le_total i.val (n - 1 - i.val) with h | h
    · rw [max_eq_right h]
      have hed : ((n - 1 - i.val : ℕ) : ℕ∞) = (pathGraph n).edist i ⟨n - 1, by omega⟩ := by
        rw [edist_pathGraph, Nat.cast_inj]; dsimp; omega
      exact hed.trans_le (pathGraph n).edist_le_eccent
    · rw [max_eq_left h]
      have hed : ((i.val : ℕ) : ℕ∞) = (pathGraph n).edist i ⟨0, by omega⟩ := by
        rw [edist_pathGraph, Nat.cast_inj]; dsimp; omega
      exact hed.trans_le (pathGraph n).edist_le_eccent

/-- Natural-number eccentricity of vertex `i : Fin n` in `SimpleGraph.pathGraph n`. -/
@[simp, grind =]
theorem natEccent_pathGraph {n : ℕ} (i : Fin n) :
    (pathGraph n).natEccent i = max i.val (n - 1 - i.val) := by
  rw [natEccent_def, eccent_pathGraph, ENat.toNat_natCast]

/-- On `pathGraph n` with `2 ≤ n`, `u` is eccentric to `v` iff either `u = 0` and
`n - 1 - v.1 ≤ v.1`, or `u = n - 1` and `v.1 ≤ n - 1 - v.1`. -/
theorem isEccentricTo_pathGraph_iff {n : ℕ} (hn : 2 ≤ n) {u v : Fin n} :
    (pathGraph n).IsEccentricTo u v ↔
      (u.val = 0 ∧ n - 1 - v.val ≤ v.val) ∨ (u.val = n - 1 ∧ v.val ≤ n - 1 - v.val) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have : Nontrivial (Fin (m + 1)) := Fin.nontrivial_iff_two_le.mpr hn
  have hconn : (pathGraph (m + 1)).Connected := connected_pathGraph_add_one m
  rw [hconn.isEccentricTo_iff_dist_eq_natEccent, dist_pathGraph_eq_max_sub_min, natEccent_pathGraph]
  have hu := u.isLt; have hv := v.isLt
  omega

/-- Canonical graph isomorphism `(pathGraph (2 * k)).eccentricGraph ≃g doubleStar (k - 1) (k - 1)`
for every `1 ≤ k`, sending `0` to `.inl none`, `2 * k - 1` to `.inr none`, right-half interior
vertices `k + j` to `.inl (some j)`, and left-half interior vertices `1 + i` to `.inr (some i)`. -/
def eccentricGraphPathGraphEvenIso {k : ℕ} (hk : 1 ≤ k) :
    (pathGraph (2 * k)).eccentricGraph ≃g doubleStar (k - 1) (k - 1) where
  toFun x :=
    if hx0 : x.val = 0 then .inl none
    else if hx1 : x.val < k then .inr (some ⟨x.val - 1, by omega⟩)
    else if hx2 : x.val < 2 * k - 1 then .inl (some ⟨x.val - k, by omega⟩)
    else .inr none
  invFun
    | .inl none => ⟨0, by omega⟩
    | .inl (some j) => ⟨k + j.val, by omega⟩
    | .inr none => ⟨2 * k - 1, by omega⟩
    | .inr (some i) => ⟨i.val + 1, by omega⟩
  left_inv x := by
    ext; dsimp
    split_ifs <;> simp <;> omega
  right_inv y := by
    rcases y with (_ | j) | (_ | i)
    · simp
    · have hj1 : k + j.val ≠ 0 := by omega
      have hj2 : ¬ k + j.val < k := by omega
      have hj3 : k + j.val < 2 * k - 1 := by omega
      simp only [hj1, hj2, hj3, ↓reduceDIte]
      congr 2; ext; dsimp; omega
    · have hr1 : 2 * k - 1 ≠ 0 := by omega
      have hr2 : ¬ 2 * k - 1 < k := by omega
      have hr3 : ¬ 2 * k - 1 < 2 * k - 1 := by omega
      simp only [hr1, hr2, hr3, ↓reduceDIte]
    · have hi1 : i.val + 1 ≠ 0 := by omega
      have hi2 : i.val + 1 < k := by omega
      simp only [hi1, hi2, ↓reduceDIte]
      congr 2
  map_rel_iff' {x y} := by
    have hn : 2 ≤ 2 * k := by omega
    have hx := x.isLt; have hy := y.isLt
    dsimp
    rw [eccentricGraph_adj, isEccentricTo_pathGraph_iff hn, isEccentricTo_pathGraph_iff hn]
    split_ifs <;>
      simp [doubleStar_adj_inl_inl, doubleStar_adj_inl_inr, doubleStar_adj_inr_inl,
        doubleStar_adj_inr_inr] <;>
      omega

private lemma cycleDist_step_le {n : ℕ} [NeZero n] (x : Fin n) :
    min (x + 1).val (-(x + 1)).val ≤ min x.val (-x).val + 1 ∧
      min x.val (-x).val ≤ min (x + 1).val (-(x + 1)).val + 1 := by
  have hn : 0 < n := NeZero.pos n
  by_cases hn1 : n = 1
  · subst hn1; simp [Subsingleton.elim x 0]
  · have h2 : 1 < n := by omega
    have hneg : ∀ y : Fin n, (-y).val = if y.val = 0 then 0 else n - y.val := fun y ↦ by
      rw [Fin.val_neg]; split_ifs with h01 h02 h02
      · rfl
      · exact (h02 (by simp [h01])).elim
      · exact (h01 (Fin.ext h02)).elim
      · rfl
    have hadd : (x + 1).val = if x.val + 1 < n then x.val + 1 else 0 := by
      rw [Fin.val_add, Fin.val_one' n, Nat.mod_eq_of_lt h2]
      by_cases h : x.val + 1 < n
      · simp [h, Nat.mod_eq_of_lt h]
      · have hlast : x.val + 1 = n := by omega
        simp [hlast]
    rw [hneg x, hneg (x + 1), hadd]
    by_cases h : x.val + 1 < n
    · have hne : x.val + 1 ≠ 0 := by omega
      simp only [h, hne, ↓reduceIte]
      by_cases hx0 : x.val = 0 <;> simp only [hx0, ↓reduceIte] <;> omega
    · have hx0 : x.val ≠ 0 := by omega
      simp only [h, hx0, ↓reduceIte]; omega

private lemma min_sub_le_walk_length_cycleGraph {n : ℕ} {i j : Fin n}
    (w : (cycleGraph n).Walk i j) : min (j - i).val (i - j).val ≤ w.length := by
  have : NeZero n := i.neZero
  induction w with
  | nil => simp
  | @cons a b c hadj w' ih =>
    rw [Walk.length_cons]
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
    · have h := (cycleDist_step_le (c - (a + 1))).1
      have hsub : c - (a + 1) + 1 = c - a := by abel
      have hneg1 : -(c - a) = a - c := by abel
      have hneg2 : -(c - (a + 1)) = a + 1 - c := by abel
      rw [hsub, hneg1, hneg2] at h
      exact h.trans (Nat.add_le_add_right ih 1)
    · have h := (cycleDist_step_le (c - (b + 1))).2
      have hsub : c - (b + 1) + 1 = c - b := by abel
      have hneg1 : -(c - b) = b - c := by abel
      have hneg2 : -(c - (b + 1)) = b + 1 - c := by abel
      rw [hsub, hneg1, hneg2] at h
      exact h.trans (Nat.add_le_add_right ih 1)

private lemma exists_walk_cycleGraph_shift {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    ∀ (m : ℕ) (i : Fin n), ∃ w : (cycleGraph n).Walk i (i + Fin.ofNat n m), w.length = m
  | 0, i => ⟨Walk.nil.copy rfl (by ext; simp), by simp⟩
  | m + 1, i => by
    obtain ⟨w', hw'⟩ := exists_walk_cycleGraph_shift hn m (i + 1)
    have hadj : (cycleGraph n).Adj i (i + 1) := TauCeti.cycleGraph_adj_add_one hn i
    have hEq : i + 1 + Fin.ofNat n m = i + Fin.ofNat n (m + 1) := by
      rw [add_assoc]; congr 1; ext
      simp only [Fin.val_add, Fin.val_ofNat, Fin.val_one' n, Nat.mod_eq_of_lt (by omega : 1 < n),
        Nat.add_mod_mod, Nat.add_comm 1 m]
    exact ⟨(Walk.cons hadj w').copy rfl hEq, by simp [hw']⟩

private lemma edist_cycleGraph {n : ℕ} (i j : Fin n) :
    (cycleGraph n).edist i j = (min (j - i).val (i - j).val : ℕ) := by
  refine le_antisymm ?_ (le_iInf fun w ↦ Nat.cast_le.mpr (min_sub_le_walk_length_cycleGraph w))
  match n with
  | 0 => exact i.elim0
  | 1 => obtain rfl := Subsingleton.elim i j; simp
  | 2 =>
    rw [cycleGraph_two_eq_top]
    rcases eq_or_ne i j with rfl | hne
    · simp
    · rw [edist_top_of_ne hne]; fin_cases i <;> fin_cases j <;> simp_all
  | m + 3 =>
    have hn : 3 ≤ m + 3 := by omega
    rcases le_total (j - i).val (i - j).val with hle | hle
    · rw [min_eq_left hle]
      obtain ⟨w, hw⟩ := exists_walk_cycleGraph_shift hn (j - i).val i
      have hEq : i + Fin.ofNat (m + 3) (j - i).val = j := by
        have hfin : Fin.ofNat (m + 3) (j - i).val = j - i := by ext; simp
        rw [hfin, add_sub_cancel]
      exact (edist_le (w.copy rfl hEq)).trans_eq (by simp [hw])
    · rw [min_eq_right hle]
      obtain ⟨w, hw⟩ := exists_walk_cycleGraph_shift hn (i - j).val j
      have hEq : j + Fin.ofNat (m + 3) (i - j).val = i := by
        have hfin : Fin.ofNat (m + 3) (i - j).val = i - j := by ext; simp
        rw [hfin, add_sub_cancel]
      exact (edist_le (w.copy rfl hEq).reverse).trans_eq (by simp [hw])

private lemma min_sub_val_le_half {n : ℕ} (i j : Fin n) :
    min (j - i).val (i - j).val ≤ n / 2 := by
  have : NeZero n := i.neZero
  rcases eq_or_ne i j with rfl | hne
  · simp
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := Fin.coe_sub_iff_le.mpr hlt.le
      have h2 := Fin.coe_sub_iff_lt.mpr hlt; omega
    · have h1 := Fin.coe_sub_iff_le.mpr hgt.le
      have h2 := Fin.coe_sub_iff_lt.mpr hgt; omega

private lemma eccent_cycleGraph {n : ℕ} (i : Fin n) :
    (cycleGraph n).eccent i = (n / 2 : ℕ) := by
  have : NeZero n := i.neZero
  have hn : 0 < n := i.pos
  refine le_antisymm ((eccent_le_iff _ _).mpr fun j ↦ ?_) ?_
  · rw [edist_cycleGraph, Nat.cast_le]; exact min_sub_val_le_half i j
  · let half : Fin n := ⟨n / 2, by omega⟩
    let j : Fin n := i + half
    have hj1 : (j - i).val = n / 2 := by dsimp [j, half]; rw [add_sub_cancel_left]
    have hj2 : n / 2 ≤ (i - j).val := by
      have hneg : i - j = -half := by dsimp [j]; abel
      rw [hneg, Fin.val_neg]
      split_ifs with h0
      · have hv : n / 2 = 0 := congrArg Fin.val h0; omega
      · dsimp [half]; omega
    calc ((n / 2 : ℕ) : ℕ∞) = (cycleGraph n).edist i j := by
          rw [edist_cycleGraph, hj1, min_eq_left hj2]
      _ ≤ (cycleGraph n).eccent i := (cycleGraph n).edist_le_eccent

/-- Natural-number eccentricity of vertex `i : Fin n` in `SimpleGraph.cycleGraph n` is `n / 2`. -/
@[simp, grind =]
theorem natEccent_cycleGraph {n : ℕ} (i : Fin n) :
    (cycleGraph n).natEccent i = n / 2 := by
  rw [natEccent_def, eccent_cycleGraph, ENat.toNat_natCast]

private lemma val_add_sub_self_eq_one_sub {m : ℕ} {x y : Fin m} (hxy : x ≠ y) :
    (y - x).val + (x - y).val = m := by
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · have h1 := Fin.coe_sub_iff_le.mpr hlt.le
    have h2 := Fin.coe_sub_iff_lt.mpr hlt; omega
  · have h1 := Fin.coe_sub_iff_le.mpr hgt.le
    have h2 := Fin.coe_sub_iff_lt.mpr hgt; omega

/-- On an even cycle `cycleGraph (2 * k)` (`1 ≤ k`), two vertices `x, y` are adjacent in
`(cycleGraph (2 * k)).eccentricGraph` iff `y = x + ⟨k, _⟩` (the antipodal matching `k K₂`). -/
theorem eccentricGraph_cycleGraph_even_adj {k : ℕ} (hk : 1 ≤ k) (x y : Fin (2 * k)) :
    (cycleGraph (2 * k)).eccentricGraph.Adj x y ↔ y = x + ⟨k, by omega⟩ := by
  have : NeZero (2 * k) := ⟨by omega⟩
  have hconst : (cycleGraph (2 * k)).eccent x = (cycleGraph (2 * k)).eccent y := by
    simp [eccent_cycleGraph]
  rw [eccentricGraph_adj_iff_isEccentricTo_of_eccent_eq hconst, isEccentricTo_iff,
    edist_cycleGraph, eccent_cycleGraph]
  have hdiv : 2 * k / 2 = k := by omega
  rw [hdiv, Nat.cast_inj]
  constructor
  · rintro ⟨hne, hmin, -⟩
    have hsum := val_add_sub_self_eq_one_sub hne
    have hval : (y - x).val = k := by
      rcases min_cases (y - x).val (x - y).val with ⟨hm, _⟩ | ⟨hm, _⟩ <;> omega
    have hfin : y - x = ⟨k, by omega⟩ := Fin.ext hval
    calc y = x + (y - x) := (add_sub_cancel x y).symm
      _ = x + ⟨k, by omega⟩ := by rw [hfin]
  · rintro rfl
    have hsub : x + ⟨k, by omega⟩ - x = (⟨k, by omega⟩ : Fin (2 * k)) := add_sub_cancel_left x _
    have hne : x ≠ x + ⟨k, by omega⟩ := fun h ↦ by
      have hv := congrArg Fin.val (hsub.symm.trans (sub_eq_zero.mpr h.symm))
      dsimp at hv; omega
    have hsum := val_add_sub_self_eq_one_sub hne
    have h1 : (x + ⟨k, by omega⟩ - x).val = k := by rw [hsub]
    have h2 : (x - (x + ⟨k, by omega⟩)).val = k := by omega
    exact ⟨hne, by rw [h1, h2, min_self], ENat.natCast_ne_top k⟩

/-- Every vertex of `(cycleGraph (2 * k)).eccentricGraph` (`1 ≤ k`) has unique neighbor
`x + ⟨k, _⟩`. -/
theorem neighborSet_eccentricGraph_cycleGraph_even {k : ℕ} (hk : 1 ≤ k) (x : Fin (2 * k)) :
    (cycleGraph (2 * k)).eccentricGraph.neighborSet x = {x + ⟨k, by omega⟩} := by
  ext y; rw [mem_neighborSet, eccentricGraph_cycleGraph_even_adj hk, Set.mem_singleton_iff]

/-- On an odd cycle `cycleGraph (2 * k + 1)` (`1 ≤ k`), two vertices `x, y` are adjacent in
`(cycleGraph (2 * k + 1)).eccentricGraph` iff `y = x + ⟨k, _⟩ ∨ x = y + ⟨k, _⟩`. -/
theorem eccentricGraph_cycleGraph_odd_adj {k : ℕ} (hk : 1 ≤ k) (x y : Fin (2 * k + 1)) :
    (cycleGraph (2 * k + 1)).eccentricGraph.Adj x y ↔
      y = x + ⟨k, by omega⟩ ∨ x = y + ⟨k, by omega⟩ := by
  have : NeZero (2 * k + 1) := ⟨by omega⟩
  have hconst : (cycleGraph (2 * k + 1)).eccent x = (cycleGraph (2 * k + 1)).eccent y := by
    simp [eccent_cycleGraph]
  rw [eccentricGraph_adj_iff_isEccentricTo_of_eccent_eq hconst, isEccentricTo_iff,
    edist_cycleGraph, eccent_cycleGraph]
  have hdiv : (2 * k + 1) / 2 = k := by omega
  rw [hdiv, Nat.cast_inj]
  constructor
  · rintro ⟨hne, hmin, -⟩
    have hsum := val_add_sub_self_eq_one_sub hne
    have hor : (y - x).val = k ∨ (x - y).val = k := by omega
    rcases hor with h1 | h2
    · have hf : y - x = ⟨k, by omega⟩ := Fin.ext h1
      exact Or.inl (by rw [← hf, add_sub_cancel])
    · have hf : x - y = ⟨k, by omega⟩ := Fin.ext h2
      exact Or.inr (by rw [← hf, add_sub_cancel])
  · intro hor
    have hne : x ≠ y := by
      rcases hor with rfl | rfl
      · intro h
        have hv := congrArg Fin.val ((add_sub_cancel_left x ⟨k, by omega⟩).symm.trans
          (sub_eq_zero.mpr h.symm))
        dsimp at hv; omega
      · intro h
        have hv := congrArg Fin.val ((add_sub_cancel_left y ⟨k, by omega⟩).symm.trans
          (sub_eq_zero.mpr h))
        dsimp at hv; omega
    have hsum := val_add_sub_self_eq_one_sub hne
    refine ⟨hne, ?_, ENat.natCast_ne_top k⟩
    rcases hor with rfl | rfl
    · have h1 : (x + ⟨k, by omega⟩ - x).val = k := by rw [add_sub_cancel_left]
      have h2 : (x - (x + ⟨k, by omega⟩)).val = k + 1 := by omega
      rw [h1, h2]; omega
    · have h1 : (y + ⟨k, by omega⟩ - y).val = k := by rw [add_sub_cancel_left]
      have h2 : (y - (y + ⟨k, by omega⟩)).val = k + 1 := by omega
      rw [h1, h2]; omega

private lemma mul_two_sub_one_mul_half {k : ℕ} (hk : 1 ≤ k) :
    (⟨2 * k - 1, by omega⟩ : Fin (2 * k + 1)) * ⟨k, by omega⟩ = 1 := by
  have : NeZero (2 * k + 1) := ⟨by omega⟩
  ext
  simp only [Fin.val_mul, Fin.val_one' (2 * k + 1), Nat.mod_eq_of_lt (by omega : 1 < 2 * k + 1)]
  have hmul : (2 * k - 1) * k = (2 * k + 1) * (k - 1) + 1 := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hsub : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    have hkm : m + 1 - 1 = m := by omega
    rw [hsub, hkm]; ring
  rw [hmul, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

/-- Explicit graph isomorphism `(cycleGraph (2 * k + 1)).eccentricGraph ≃g cycleGraph (2 * k + 1)`
for every `1 ≤ k`, given by multiplication by `2 * k - 1 ≡ -2 (mod 2 * k + 1)` with inverse
multiplication by `k`. -/
def eccentricGraphCycleGraphOddIso {k : ℕ} (hk : 1 ≤ k) :
    (cycleGraph (2 * k + 1)).eccentricGraph ≃g cycleGraph (2 * k + 1) where
  toFun (x : Fin (2 * k + 1)) := x * (⟨2 * k - 1, by omega⟩ : Fin (2 * k + 1))
  invFun (i : Fin (2 * k + 1)) := i * (⟨k, by omega⟩ : Fin (2 * k + 1))
  left_inv x := by
    have : NeZero (2 * k + 1) := ⟨by omega⟩
    dsimp; rw [mul_assoc, mul_two_sub_one_mul_half hk, mul_one]
  right_inv i := by
    have : NeZero (2 * k + 1) := ⟨by omega⟩
    dsimp; rw [mul_assoc, _root_.mul_comm (⟨k, by omega⟩ : Fin (2 * k + 1)),
      mul_two_sub_one_mul_half hk, mul_one]
  map_rel_iff' {x y} := by
    have : NeZero (2 * k + 1) := ⟨by omega⟩
    let s : Fin (2 * k + 1) := ⟨k, by omega⟩
    let t : Fin (2 * k + 1) := ⟨2 * k - 1, by omega⟩
    have hst : t * s = 1 := mul_two_sub_one_mul_half hk
    have hts : s * t = 1 := (_root_.mul_comm s t).trans hst
    have hadj_c : ∀ a b : Fin (2 * k + 1), (cycleGraph (2 * k + 1)).Adj a b ↔
        b = a + 1 ∨ a = b + 1 := fun a b ↦
      ⟨TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj, fun h ↦
        h.elim (fun hb ↦ hb ▸ TauCeti.cycleGraph_adj_add_one (by omega) a)
          (fun ha ↦ (ha ▸ TauCeti.cycleGraph_adj_add_one (by omega) b).symm)⟩
    change (cycleGraph (2 * k + 1)).Adj (x * t) (y * t) ↔
      (cycleGraph (2 * k + 1)).eccentricGraph.Adj x y
    rw [hadj_c, eccentricGraph_cycleGraph_odd_adj hk]
    refine or_congr ?_ ?_
    · refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, add_mul, hts]⟩
      calc y = y * t * s := by rw [mul_assoc, hst, mul_one]
        _ = (x * t + 1) * s := by rw [h]
        _ = x + s := by rw [add_mul, mul_assoc, hst, mul_one, one_mul]
    · refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, add_mul, hts]⟩
      calc x = x * t * s := by rw [mul_assoc, hst, mul_one]
        _ = (y * t + 1) * s := by rw [h]
        _ = y + s := by rw [add_mul, mul_assoc, hst, mul_one, one_mul]

@[simp, grind =]
theorem eccentricGraphCycleGraphOddIso_apply {k : ℕ} (hk : 1 ≤ k) (x : Fin (2 * k + 1)) :
    eccentricGraphCycleGraphOddIso hk x = x * ⟨2 * k - 1, by omega⟩ := by rfl

@[simp, grind =]
theorem eccentricGraphCycleGraphOddIso_symm_apply {k : ℕ} (hk : 1 ≤ k) (i : Fin (2 * k + 1)) :
    (eccentricGraphCycleGraphOddIso hk).symm i = i * ⟨k, by omega⟩ := by rfl

end ClassicalFamilies

end SimpleGraph
