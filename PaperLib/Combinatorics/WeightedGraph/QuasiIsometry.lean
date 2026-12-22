module

public import PaperLib.Combinatorics.GraphMinor.Contraction
public import PaperLib.Combinatorics.GraphMinor.Subdivision.Basic
public import PaperLib.Combinatorics.GraphMinor.InfiniteEnds.CanonicalTree
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.EReal.Operations

/-!
# Coarse Quasi-Isometries of Unweighted and Edge-Weighted Graphs

This module develops coarse `(L, C)`-quasi-isometries between unweighted and edge-weighted simple
graphs, simultaneous edge subdivisions and edge-set contractions, the bridge from bounded
nonnegative integer edge weights to `(1, C + M)`-quasi-isometries into subdivision-contraction
graphs, and canonical open conjectures on multiplicative distortion in graph quasi-isometries
under standard Lean axioms.

## Main declarations

* `SimpleGraph.Walk.natWeight`, `SimpleGraph.edistWeight`, `SimpleGraph.vertexSetEdist`,
  `SimpleGraph.Reachable.exists_isPath_natWeight_eq_edistWeight`,
  `SimpleGraph.edistWeight_eq_iInf_isPath`, `SimpleGraph.vertexSetEdist_le_iff_exists`.
* `SimpleGraph.IsNatGraphQuasiIsometry`, `SimpleGraph.IsWeightedGraphQuasiIsometry`,
  `SimpleGraph.Walk.realWeight`, `SimpleGraph.realPathEdist`, `SimpleGraph.IsGraphQuasiIsometry`,
  `SimpleGraph.IsRealWeightedGraphQuasiIsometry`,
  `SimpleGraph.isNatGraphQuasiIsometry_iff_isGraphQuasiIsometry`,
  `SimpleGraph.IsNatGraphQuasiIsometry.connected_iff`, `SimpleGraph.IsNatGraphQuasiIsometry.comp`.
* `SimpleGraph.SubdivideVert`, `SimpleGraph.multiSubdivideEdges`,
  `SimpleGraph.multiSubdivideEdgesZeroIso`,
  `SimpleGraph.Adj.subdivideEdgeIsoMultiSubdivideEdges`,
  `SimpleGraph.multiSubdivideEdges_edist_inl`,
  `SimpleGraph.multiSubdivideEdges_connected_iff`, `SimpleGraph.edgeSubgraphSetoid`,
  `SimpleGraph.isConnectedSetoid_edgeSubgraphSetoid`, `SimpleGraph.contractEdgeSet`,
  `SimpleGraph.contractEdgeSetEmptyIso`, `SimpleGraph.Adj.contractEdgeIsoContractEdgeSet`,
  `SimpleGraph.IsSubdivisionContraction`,
  `SimpleGraph.exists_isSubdivisionContraction_quasiIsometry_of_weighted`.
* `SimpleGraph.SubdivisionContractionQuasiIsometryConjecture`,
  `SimpleGraph.TreewidthTwoQuasiIsometryConjecture`, `SimpleGraph.isNatGraphQuasiIsometry_id`,
  `SimpleGraph.isNatGraphQuasiIsometry_subdivideAll_once`,
  `SimpleGraph.not_isNatGraphQuasiIsometry_subdivideAll_once_zero`.

## References

* M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Grundlehren der
  mathematischen Wissenschaften, Springer, 1999 (`DOI:10.1007/978-3-662-12494-9`).
* R. Diestel, *Graph Theory*, Graduate Texts in Mathematics, Springer, 2017
  (`DOI:10.1007/978-3-662-53622-3`).
* A. Eskin, D. Fisher, and K. Whyte, *Coarse differentiation of quasi-isometries I: Spaces not
  quasi-isometric to Cayley graphs*, Ann. of Math. (2012) (`DOI:10.4007/annals.2012.176.1.3`).
* N. Robertson and P. D. Seymour, *Graph minors. II. Algorithmic aspects of tree-width*,
  J. Algorithms (1986) (`DOI:10.1016/0196-6774(86)90023-4`).
* H. L. Bodlaender, *A partial k-arboretum of graphs with bounded treewidth*, Theor. Comput. Sci.
  (1998) (`DOI:10.1016/s0304-3975(97)00228-4`).
* D. Eppstein, *Diameter and Treewidth in Minor-Closed Graph Families*, Algorithmica (2000)
  (`DOI:10.1007/s004530010020`).
* I. Newman and Y. Rabinovich, *A Lower Bound on the Distortion of Embedding Planar Metrics into
  Euclidean Space*, Discrete Comput. Geom. (2002) (`DOI:10.1007/s00454-002-2813-5`).
* Tung Nguyen, Alex Scott, Paul Seymour, *Asymptotic structure. II. Path-width and additive
  quasi-isometry*, arXiv:2509.09031 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

universe u

section NatWeightedDistance

variable {V : Type*}

/-- Total nonnegative-integer weight of a walk `p : G.Walk u v` with respect to an undirected
edge weight `w : Sym2 V → ℕ`. -/
def Walk.natWeight {G : SimpleGraph V} (w : Sym2 V → ℕ) : ∀ {u v : V}, G.Walk u v → ℕ
  | _, _, .nil => 0
  | u, _, .cons (v := v) _ p => w s(u, v) + p.natWeight w

@[simp, grind =] lemma Walk.natWeight_nil {G : SimpleGraph V} (w : Sym2 V → ℕ) (u : V) :
    (Walk.nil : G.Walk u u).natWeight w = 0 := by rfl

@[simp, grind =] lemma Walk.natWeight_cons {G : SimpleGraph V} (w : Sym2 V → ℕ) {u v z : V}
    (h : G.Adj u v) (p : G.Walk v z) :
    (Walk.cons h p).natWeight w = w s(u, v) + p.natWeight w := by rfl

@[simp, grind =] lemma Walk.natWeight_append {G : SimpleGraph V} (w : Sym2 V → ℕ) {u v z : V}
    (p : G.Walk u v) (q : G.Walk v z) :
    (p.append q).natWeight w = p.natWeight w + q.natWeight w := by
  induction p with
  | nil => simp
  | cons _ _ ih => simp [ih, add_assoc]

@[simp, grind =] lemma Walk.natWeight_concat {G : SimpleGraph V} (w : Sym2 V → ℕ) {u v z : V}
    (p : G.Walk u v) (h : G.Adj v z) :
    (p.concat h).natWeight w = p.natWeight w + w s(v, z) := by
  rw [Walk.concat_eq_append, Walk.natWeight_append, Walk.natWeight_cons, Walk.natWeight_nil,
    add_zero]

@[simp] lemma Walk.natWeight_reverse {G : SimpleGraph V} (w : Sym2 V → ℕ) {u v : V}
    (p : G.Walk u v) : p.reverse.natWeight w = p.natWeight w := by
  induction p with
  | nil => simp
  | cons _ p ih =>
    rw [Walk.reverse_cons, Walk.natWeight_append, ih, Walk.natWeight_cons, Walk.natWeight_nil,
      add_zero, Walk.natWeight_cons, Sym2.eq_swap, add_comm]

@[simp] lemma Walk.natWeight_one {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    p.natWeight (fun _ ↦ 1) = p.length := by
  induction p with
  | nil => simp
  | cons _ _ ih => simp [ih, add_comm]

@[simp] lemma Walk.natWeight_copy {G : SimpleGraph V} (w : Sym2 V → ℕ) {u v u' v' : V}
    (p : G.Walk u v) (hu : u = u') (hv : v = v') :
    (p.copy hu hv).natWeight w = p.natWeight w := by subst hu; subst hv; rfl

private lemma Walk.natWeight_dropUntil_le [DecidableEq V] {G : SimpleGraph V} (w : Sym2 V → ℕ)
    {u v z : V} (p : G.Walk u v) (hz : z ∈ p.support) :
    (p.dropUntil z hz).natWeight w ≤ p.natWeight w := by
  have hsplit := congrArg (Walk.natWeight w) (p.take_spec hz)
  rw [Walk.natWeight_append] at hsplit; omega

/-- Simplifying a walk to a path via `SimpleGraph.Walk.bypass` does not increase its
`ℕ`-weight. -/
theorem Walk.natWeight_bypass_le [DecidableEq V] {G : SimpleGraph V} (w : Sym2 V → ℕ)
    {u v : V} (p : G.Walk u v) : p.bypass.natWeight w ≤ p.natWeight w := by
  induction p with
  | nil => simp [Walk.bypass]
  | cons _ p ih =>
    simp only [Walk.bypass]; split_ifs with hs
    · exact ((Walk.natWeight_dropUntil_le w p.bypass hs).trans ih).trans (Nat.le_add_left _ _)
    · exact Nat.add_le_add_left ih _

/-- If every edge of `G` has weight at most `M`, every walk `p` in `G` has `ℕ`-weight at most
`M * p.length`. -/
theorem Walk.natWeight_le_mul_length {G : SimpleGraph V} {w : Sym2 V → ℕ} {M : ℕ}
    (hw : ∀ e ∈ G.edgeSet, w e ≤ M) {u v : V} (p : G.Walk u v) :
    p.natWeight w ≤ M * p.length := by
  induction p with
  | nil => simp
  | @cons a b _ hab q ih =>
    calc (Walk.cons hab q).natWeight w = w s(a, b) + q.natWeight w := by simp
      _ ≤ M + M * q.length := Nat.add_le_add (hw s(a, b) hab) ih
      _ = M * (q.length + 1) := by ring

/-- Extended `ℕ∞`-valued shortest-walk distance on `G` under nonnegative integer edge weights
`w : Sym2 V → ℕ`, taking the value `⊤` when `u` and `v` lie in distinct connected
components. -/
noncomputable def edistWeight (G : SimpleGraph V) (w : Sym2 V → ℕ) (u v : V) : ℕ∞ :=
  ⨅ p : G.Walk u v, (p.natWeight w : ℕ∞)

lemma edistWeight_def (G : SimpleGraph V) (w : Sym2 V → ℕ) (u v : V) :
    G.edistWeight w u v = ⨅ p : G.Walk u v, (p.natWeight w : ℕ∞) := by rfl

/-- Every walk from `u` to `v` bounds `SimpleGraph.edistWeight` from above. -/
theorem edistWeight_le_natWeight {G : SimpleGraph V} (w : Sym2 V → ℕ) {u v : V}
    (p : G.Walk u v) : G.edistWeight w u v ≤ p.natWeight w :=
  iInf_le (fun q : G.Walk u v ↦ (q.natWeight w : ℕ∞)) p

@[simp] theorem edistWeight_self (G : SimpleGraph V) (w : Sym2 V → ℕ) (u : V) :
    G.edistWeight w u u = 0 :=
  le_antisymm (by simpa using G.edistWeight_le_natWeight w (Walk.nil : G.Walk u u)) bot_le

/-- For adjacent vertices `u` and `v`, `G.edistWeight w u v` is at most `w s(u, v)`. -/
theorem edistWeight_adj_le {G : SimpleGraph V} (w : Sym2 V → ℕ) {u v : V} (h : G.Adj u v) :
    G.edistWeight w u v ≤ w s(u, v) := by simpa using G.edistWeight_le_natWeight w h.toWalk

/-- Symmetry of `SimpleGraph.edistWeight`. -/
theorem edistWeight_comm (G : SimpleGraph V) (w : Sym2 V → ℕ) (u v : V) :
    G.edistWeight w u v = G.edistWeight w v u :=
  le_antisymm (le_iInf fun p ↦ by simpa using G.edistWeight_le_natWeight w p.reverse)
    (le_iInf fun p ↦ by simpa using G.edistWeight_le_natWeight w p.reverse)

/-- `G.edistWeight w u v = ⊤` if and only if `v` is not reachable from `u` in `G`. -/
theorem edistWeight_eq_top_iff {G : SimpleGraph V} {w : Sym2 V → ℕ} {u v : V} :
    G.edistWeight w u v = ⊤ ↔ ¬ G.Reachable u v := by
  rw [edistWeight_def, iInf_eq_top]; simp only [ENat.natCast_ne_top]
  exact ⟨fun h ⟨p⟩ ↦ h p, fun h p ↦ False.elim (h ⟨p⟩)⟩

/-- `G.edistWeight w u v < ⊤` if and only if `v` is reachable from `u` in `G`. -/
theorem edistWeight_lt_top_iff {G : SimpleGraph V} {w : Sym2 V → ℕ} {u v : V} :
    G.edistWeight w u v < ⊤ ↔ G.Reachable u v := by
  rw [lt_top_iff_ne_top, Ne, edistWeight_eq_top_iff, not_not]

/-- Whenever `v` is reachable from `u`, `G.edistWeight w u v` is attained on a simple path. -/
theorem Reachable.exists_isPath_natWeight_eq_edistWeight {G : SimpleGraph V} {w : Sym2 V → ℕ}
    {u v : V} (hr : G.Reachable u v) :
    ∃ p : G.Walk u v, p.IsPath ∧ (p.natWeight w : ℕ∞) = G.edistWeight w u v := by
  classical
  have hmem :
      G.edistWeight w u v ∈ Set.range (fun q : G.Walk u v ↦ (q.natWeight w : ℕ∞)) := by
    rw [edistWeight_def, iInf]
    exact csInf_mem (Set.range_nonempty_iff_nonempty.mpr hr)
  obtain ⟨q, hq⟩ := hmem
  refine ⟨q.bypass, q.bypass_isPath, le_antisymm ?_ (G.edistWeight_le_natWeight w q.bypass)⟩
  exact (Nat.cast_le.mpr (q.natWeight_bypass_le w)).trans_eq hq

/-- Extended `ℕ`-weighted distance equals the infimum of walk weights restricted to simple
paths. -/
theorem edistWeight_eq_iInf_isPath (G : SimpleGraph V) (w : Sym2 V → ℕ) (u v : V) :
    G.edistWeight w u v = ⨅ (p : G.Walk u v) (_ : p.IsPath), (p.natWeight w : ℕ∞) := by
  refine le_antisymm (le_iInf₂ fun p _ ↦ G.edistWeight_le_natWeight w p) ?_
  by_cases hr : G.Reachable u v
  · obtain ⟨p, hp, heq⟩ := hr.exists_isPath_natWeight_eq_edistWeight (w := w)
    exact (iInf₂_le p hp).trans_eq heq
  · rw [edistWeight_eq_top_iff.mpr hr]; exact le_top

/-- Triangle inequality for `SimpleGraph.edistWeight`. -/
theorem edistWeight_triangle (G : SimpleGraph V) (w : Sym2 V → ℕ) (u v z : V) :
    G.edistWeight w u z ≤ G.edistWeight w u v + G.edistWeight w v z := by
  by_cases huv : G.Reachable u v
  · by_cases hvz : G.Reachable v z
    · obtain ⟨p, _, hp⟩ := huv.exists_isPath_natWeight_eq_edistWeight (w := w)
      obtain ⟨q, _, hq⟩ := hvz.exists_isPath_natWeight_eq_edistWeight (w := w)
      rw [← hp, ← hq, ← Nat.cast_add, ← Walk.natWeight_append]
      exact G.edistWeight_le_natWeight w (p.append q)
    · rw [edistWeight_eq_top_iff.mpr hvz, add_top]; exact le_top
  · rw [edistWeight_eq_top_iff.mpr huv, top_add]; exact le_top

@[simp] theorem edistWeight_one (G : SimpleGraph V) (u v : V) :
    G.edistWeight (fun _ ↦ 1) u v = G.edist u v := by simp [edistWeight_def, edist]

/-- On reachable vertex pairs, an edge-weight upper bound `w e ≤ M` yields
`G.edistWeight w u v ≤ M * G.edist u v` (including the `M = 0` case). -/
theorem edistWeight_le_mul_edist {G : SimpleGraph V} {w : Sym2 V → ℕ} {M : ℕ}
    (hw : ∀ e ∈ G.edgeSet, w e ≤ M) {u v : V} (hr : G.Reachable u v) :
    G.edistWeight w u v ≤ M * G.edist u v := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_edist
  calc G.edistWeight w u v ≤ (p.natWeight w : ℕ∞) := G.edistWeight_le_natWeight w p
    _ ≤ ((M * p.length : ℕ) : ℕ∞) := Nat.cast_le.mpr (p.natWeight_le_mul_length hw)
    _ = M * G.edist u v := by rw [Nat.cast_mul, hp]

/-- For positive `M`, `w e ≤ M` implies `G.edistWeight w u v ≤ M * G.edist u v` on all vertex
pairs, reachable or not. -/
theorem edistWeight_le_mul_edist_of_pos {G : SimpleGraph V} {w : Sym2 V → ℕ} {M : ℕ}
    (hM : 0 < M) (hw : ∀ e ∈ G.edgeSet, w e ≤ M) (u v : V) :
    G.edistWeight w u v ≤ M * G.edist u v := by
  by_cases hr : G.Reachable u v
  · exact edistWeight_le_mul_edist hw hr
  · rw [edist_eq_top_of_not_reachable hr, ENat.mul_top (Nat.cast_ne_zero.mpr hM.ne')]; exact le_top

/-- Extended set-to-set graph distance `⨅ x ∈ X, ⨅ y ∈ Y, G.edist x y` in `ℕ∞`. -/
noncomputable def vertexSetEdist (G : SimpleGraph V) (X Y : Set V) : ℕ∞ :=
  ⨅ x ∈ X, ⨅ y ∈ Y, G.edist x y

lemma vertexSetEdist_def (G : SimpleGraph V) (X Y : Set V) :
    G.vertexSetEdist X Y = ⨅ x ∈ X, ⨅ y ∈ Y, G.edist x y := by rfl

/-- Pointwise upper bound `G.vertexSetEdist X Y ≤ G.edist x y` for `x ∈ X` and `y ∈ Y`. -/
theorem vertexSetEdist_le_edist {G : SimpleGraph V} {X Y : Set V} {x y : V}
    (hx : x ∈ X) (hy : y ∈ Y) : G.vertexSetEdist X Y ≤ G.edist x y :=
  (iInf₂_le x hx).trans (iInf₂_le y hy)

/-- Symmetry of set-to-set graph distance. -/
theorem vertexSetEdist_comm (G : SimpleGraph V) (X Y : Set V) : G.vertexSetEdist X Y =
    G.vertexSetEdist Y X :=
  le_antisymm
    (le_iInf₂ fun y hy ↦ le_iInf₂ fun x hx ↦
      (G.vertexSetEdist_le_edist hx hy).trans_eq (@edist_comm _ G x y))
    (le_iInf₂ fun x hx ↦ le_iInf₂ fun y hy ↦
      (G.vertexSetEdist_le_edist hy hx).trans_eq (@edist_comm _ G y x))

@[simp] theorem vertexSetEdist_singleton_left (G : SimpleGraph V) (x : V) (Y : Set V) :
    G.vertexSetEdist {x} Y = ⨅ y ∈ Y, G.edist x y := by simp [vertexSetEdist_def]

@[simp] theorem vertexSetEdist_singleton_right (G : SimpleGraph V) (X : Set V) (y : V) :
    G.vertexSetEdist X {y} = ⨅ x ∈ X, G.edist x y := by simp [vertexSetEdist_def]

/-- Set-to-set distance between singletons `{x}` and `{y}` equals `G.edist x y`. -/
theorem vertexSetEdist_singleton_singleton (G : SimpleGraph V) (x y : V) :
    G.vertexSetEdist {x} {y} = G.edist x y := by simp

@[simp] theorem vertexSetEdist_empty_left (G : SimpleGraph V) (Y : Set V) :
    G.vertexSetEdist ∅ Y = ⊤ := by simp [vertexSetEdist_def]

@[simp] theorem vertexSetEdist_empty_right (G : SimpleGraph V) (X : Set V) :
    G.vertexSetEdist X ∅ = ⊤ := by simp [vertexSetEdist_def]

/-- Discrete attainment of finite set-to-set graph distance bounds: for `d : ℕ`,
`G.vertexSetEdist X Y ≤ d` holds if and only if some `x ∈ X` and `y ∈ Y` satisfy
`G.edist x y ≤ d`. -/
theorem vertexSetEdist_le_iff_exists {G : SimpleGraph V} {X Y : Set V} (d : ℕ) :
    G.vertexSetEdist X Y ≤ d ↔ ∃ x ∈ X, ∃ y ∈ Y, G.edist x y ≤ d := by
  refine ⟨fun h ↦ ?_,
    fun ⟨x, hx, y, hy, hxy⟩ ↦ (G.vertexSetEdist_le_edist hx hy).trans hxy⟩
  by_contra! hgt
  have hle : ((d + 1 : ℕ) : ℕ∞) ≤ G.vertexSetEdist X Y := by
    rw [vertexSetEdist_def]
    exact le_iInf₂ fun x hx ↦ le_iInf₂ fun y hy ↦ Order.add_one_le_of_lt (hgt x hx y hy)
  exact absurd (hle.trans h) (by norm_cast; omega)

end NatWeightedDistance

section QuasiIsometries

variable {U V W : Type*}

/-- Componentwise `(L, C)`-quasi-isometry with `ℕ`-parameters between simple graphs `G` and `H`:
finite pairwise distances are distorted by at most `(L, C)` in both directions and `φ(V)` is
`C`-cobounded in `H`. -/
def IsNatGraphQuasiIsometry (G : SimpleGraph V) (H : SimpleGraph W) (L C : ℕ)
    (φ : V → W) : Prop :=
  (∀ u v : V, G.edist u v < ⊤ → H.edist (φ u) (φ v) ≤ L * G.edist u v + C) ∧
  (∀ u v : V, H.edist (φ u) (φ v) < ⊤ → G.edist u v ≤ L * H.edist (φ u) (φ v) + C) ∧
  (∀ y : W, ∃ v : V, H.edist (φ v) y ≤ C)

lemma isNatGraphQuasiIsometry_def (G : SimpleGraph V) (H : SimpleGraph W) (L C : ℕ)
    (φ : V → W) :
    G.IsNatGraphQuasiIsometry H L C φ =
      ((∀ u v : V, G.edist u v < ⊤ → H.edist (φ u) (φ v) ≤ L * G.edist u v + C) ∧
      (∀ u v : V, H.edist (φ u) (φ v) < ⊤ →
        G.edist u v ≤ L * H.edist (φ u) (φ v) + C) ∧
      (∀ y : W, ∃ v : V, H.edist (φ v) y ≤ C)) := by rfl

@[grind =] lemma isNatGraphQuasiIsometry_iff {G : SimpleGraph V} {H : SimpleGraph W}
    {L C : ℕ} {φ : V → W} :
    G.IsNatGraphQuasiIsometry H L C φ ↔
      (∀ u v : V, G.edist u v < ⊤ → H.edist (φ u) (φ v) ≤ L * G.edist u v + C) ∧
      (∀ u v : V, H.edist (φ u) (φ v) < ⊤ →
        G.edist u v ≤ L * H.edist (φ u) (φ v) + C) ∧
      (∀ y : W, ∃ v : V, H.edist (φ v) y ≤ C) := Iff.rfl

/-- Componentwise `(L, C)`-quasi-isometry from an unweighted graph `G` into an `ℕ`-edge-weighted
graph `(H, w)`. -/
def IsWeightedGraphQuasiIsometry (G : SimpleGraph V) (H : SimpleGraph W) (w : Sym2 W → ℕ)
    (L C : ℕ) (φ : V → W) : Prop :=
  (∀ u v : V, G.edist u v < ⊤ → H.edistWeight w (φ u) (φ v) ≤ L * G.edist u v + C) ∧
  (∀ u v : V, H.edistWeight w (φ u) (φ v) < ⊤ →
    G.edist u v ≤ L * H.edistWeight w (φ u) (φ v) + C) ∧
  (∀ y : W, ∃ v : V, H.edistWeight w (φ v) y ≤ C)

lemma isWeightedGraphQuasiIsometry_def (G : SimpleGraph V) (H : SimpleGraph W) (w : Sym2 W → ℕ)
    (L C : ℕ) (φ : V → W) :
    G.IsWeightedGraphQuasiIsometry H w L C φ =
      ((∀ u v : V, G.edist u v < ⊤ →
        H.edistWeight w (φ u) (φ v) ≤ L * G.edist u v + C) ∧
      (∀ u v : V, H.edistWeight w (φ u) (φ v) < ⊤ →
        G.edist u v ≤ L * H.edistWeight w (φ u) (φ v) + C) ∧
      (∀ y : W, ∃ v : V, H.edistWeight w (φ v) y ≤ C)) := by rfl

@[grind =] lemma isWeightedGraphQuasiIsometry_iff {G : SimpleGraph V} {H : SimpleGraph W}
    {w : Sym2 W → ℕ} {L C : ℕ} {φ : V → W} :
    G.IsWeightedGraphQuasiIsometry H w L C φ ↔
      (∀ u v : V, G.edist u v < ⊤ → H.edistWeight w (φ u) (φ v) ≤ L * G.edist u v + C) ∧
      (∀ u v : V, H.edistWeight w (φ u) (φ v) < ⊤ →
        G.edist u v ≤ L * H.edistWeight w (φ u) (φ v) + C) ∧
      (∀ y : W, ∃ v : V, H.edistWeight w (φ v) y ≤ C) := Iff.rfl

/-- Under unit edge weights `fun _ ↦ 1`, `SimpleGraph.IsWeightedGraphQuasiIsometry` agrees with
`SimpleGraph.IsNatGraphQuasiIsometry`. -/
theorem isWeightedGraphQuasiIsometry_one_iff {G : SimpleGraph V} {H : SimpleGraph W}
    {L C : ℕ} {φ : V → W} :
    G.IsWeightedGraphQuasiIsometry H (fun _ ↦ 1) L C φ ↔
      G.IsNatGraphQuasiIsometry H L C φ := by
  simp [isWeightedGraphQuasiIsometry_iff, isNatGraphQuasiIsometry_iff]

/-- Total real weight of a walk `p : G.Walk u v` under an undirected edge weight
`w : Sym2 V → ℝ`. -/
def Walk.realWeight {G : SimpleGraph V} (w : Sym2 V → ℝ) : ∀ {u v : V}, G.Walk u v → ℝ
  | _, _, .nil => 0
  | u, _, .cons (v := v) _ p => w s(u, v) + p.realWeight w

@[simp, grind =] lemma Walk.realWeight_nil {G : SimpleGraph V} (w : Sym2 V → ℝ) (u : V) :
    (Walk.nil : G.Walk u u).realWeight w = 0 := by rfl

@[simp, grind =] lemma Walk.realWeight_cons {G : SimpleGraph V} (w : Sym2 V → ℝ) {u v z : V}
    (h : G.Adj u v) (p : G.Walk v z) :
    (Walk.cons h p).realWeight w = w s(u, v) + p.realWeight w := by rfl

@[simp, grind =] lemma Walk.realWeight_append {G : SimpleGraph V} (w : Sym2 V → ℝ) {u v z : V}
    (p : G.Walk u v) (q : G.Walk v z) :
    (p.append q).realWeight w = p.realWeight w + q.realWeight w := by
  induction p with
  | nil => simp
  | cons _ _ ih => simp [ih, add_assoc]

@[simp] lemma Walk.realWeight_reverse {G : SimpleGraph V} (w : Sym2 V → ℝ) {u v : V}
    (p : G.Walk u v) : p.reverse.realWeight w = p.realWeight w := by
  induction p with
  | nil => simp
  | cons _ p ih =>
    rw [Walk.reverse_cons, Walk.realWeight_append, ih, Walk.realWeight_cons, Walk.realWeight_nil,
      add_zero, Walk.realWeight_cons, Sym2.eq_swap, add_comm]

@[simp] lemma Walk.realWeight_natCast {G : SimpleGraph V} (w : Sym2 V → ℕ) {u v : V}
    (p : G.Walk u v) : p.realWeight (fun e ↦ (w e : ℝ)) = (p.natWeight w : ℝ) := by
  induction p with
  | nil => simp
  | cons _ _ ih => simp [ih]

/-- Extended real simple-path distance
`⨅ (p : G.Walk u v) (_ : p.IsPath), (p.realWeight w : EReal)` under arbitrary real edge weights
`w : Sym2 V → ℝ`. -/
noncomputable def realPathEdist (G : SimpleGraph V) (w : Sym2 V → ℝ) (u v : V) : EReal :=
  ⨅ (p : G.Walk u v) (_ : p.IsPath), (p.realWeight w : EReal)

lemma realPathEdist_def (G : SimpleGraph V) (w : Sym2 V → ℝ) (u v : V) :
    G.realPathEdist w u v = ⨅ (p : G.Walk u v) (_ : p.IsPath), (p.realWeight w : EReal) := by rfl

/-- On reachable vertices, `SimpleGraph.realPathEdist` for cast `ℕ`-weights agrees with
`SimpleGraph.edistWeight`. -/
theorem realPathEdist_natCast {G : SimpleGraph V} (w : Sym2 V → ℕ) {u v : V} {d : ℕ}
    (hd : G.edistWeight w u v = d) :
    G.realPathEdist (fun e ↦ (w e : ℝ)) u v = ((d : ℝ) : EReal) := by
  have hr : G.Reachable u v := edistWeight_lt_top_iff.mp (hd ▸ ENat.natCast_lt_top d)
  obtain ⟨p₀, hp₀, heq₀⟩ := hr.exists_isPath_natWeight_eq_edistWeight (w := w)
  have hp₀' : p₀.natWeight w = d := Nat.cast_injective (heq₀.trans hd)
  rw [realPathEdist_def]
  refine le_antisymm ((iInf₂_le p₀ hp₀).trans (by simp [hp₀'])) (le_iInf₂ fun p _ ↦ ?_)
  have hle : d ≤ p.natWeight w := by
    exact_mod_cast hd.symm.trans_le (G.edistWeight_le_natWeight w p)
  simpa only [Walk.realWeight_natCast, EReal.coe_le_coe_iff, Nat.cast_le] using hle

/-- Componentwise `(L, C)`-quasi-isometry with real parameters `L, C : ℝ` between unweighted
simple graphs `G` and `H`. -/
def IsGraphQuasiIsometry (G : SimpleGraph V) (H : SimpleGraph W) (L C : ℝ)
    (φ : V → W) : Prop :=
  0 ≤ L ∧ 0 ≤ C ∧
  (∀ u v : V, G.edist u v < ⊤ →
    H.edist (φ u) (φ v) < ⊤ ∧ (H.dist (φ u) (φ v) : ℝ) ≤ L * (G.dist u v : ℝ) + C) ∧
  (∀ u v : V, H.edist (φ u) (φ v) < ⊤ →
    G.edist u v < ⊤ ∧ (G.dist u v : ℝ) ≤ L * (H.dist (φ u) (φ v) : ℝ) + C) ∧
  (∀ y : W, ∃ v : V, H.edist (φ v) y < ⊤ ∧ (H.dist (φ v) y : ℝ) ≤ C)

lemma isGraphQuasiIsometry_def (G : SimpleGraph V) (H : SimpleGraph W) (L C : ℝ) (φ : V → W) :
    G.IsGraphQuasiIsometry H L C φ =
      (0 ≤ L ∧ 0 ≤ C ∧
      (∀ u v : V, G.edist u v < ⊤ →
        H.edist (φ u) (φ v) < ⊤ ∧
          (H.dist (φ u) (φ v) : ℝ) ≤ L * (G.dist u v : ℝ) + C) ∧
      (∀ u v : V, H.edist (φ u) (φ v) < ⊤ →
        G.edist u v < ⊤ ∧ (G.dist u v : ℝ) ≤ L * (H.dist (φ u) (φ v) : ℝ) + C) ∧
      (∀ y : W, ∃ v : V, H.edist (φ v) y < ⊤ ∧ (H.dist (φ v) y : ℝ) ≤ C)) := by rfl

@[grind =] lemma isGraphQuasiIsometry_iff {G : SimpleGraph V} {H : SimpleGraph W} {L C : ℝ}
    {φ : V → W} :
    G.IsGraphQuasiIsometry H L C φ ↔
      0 ≤ L ∧ 0 ≤ C ∧
      (∀ u v : V, G.edist u v < ⊤ →
        H.edist (φ u) (φ v) < ⊤ ∧
          (H.dist (φ u) (φ v) : ℝ) ≤ L * (G.dist u v : ℝ) + C) ∧
      (∀ u v : V, H.edist (φ u) (φ v) < ⊤ →
        G.edist u v < ⊤ ∧ (G.dist u v : ℝ) ≤ L * (H.dist (φ u) (φ v) : ℝ) + C) ∧
      (∀ y : W, ∃ v : V, H.edist (φ v) y < ⊤ ∧ (H.dist (φ v) y : ℝ) ≤ C) := Iff.rfl

/-- Componentwise `(L, C)`-quasi-isometry with real parameters from an unweighted graph `G` into
a real-edge-weighted graph `(H, w)` with respect to simple-path extended distance
`SimpleGraph.realPathEdist`. -/
def IsRealWeightedGraphQuasiIsometry (G : SimpleGraph V) (H : SimpleGraph W) (w : Sym2 W → ℝ)
    (L C : ℝ) (φ : V → W) : Prop :=
  0 ≤ L ∧ 0 ≤ C ∧
  (∀ u v : V, G.edist u v < ⊤ →
    H.realPathEdist w (φ u) (φ v) ≤ ((L * (G.dist u v : ℝ) + C : ℝ) : EReal)) ∧
  (∀ u v : V, H.realPathEdist w (φ u) (φ v) < ⊤ →
    ∃ r : ℝ, H.realPathEdist w (φ u) (φ v) = (r : EReal) ∧ G.edist u v < ⊤ ∧
      (G.dist u v : ℝ) ≤ L * r + C) ∧
  (∀ y : W, ∃ v : V, H.realPathEdist w (φ v) y ≤ (C : EReal))

lemma isRealWeightedGraphQuasiIsometry_def (G : SimpleGraph V) (H : SimpleGraph W)
    (w : Sym2 W → ℝ) (L C : ℝ) (φ : V → W) :
    G.IsRealWeightedGraphQuasiIsometry H w L C φ =
      (0 ≤ L ∧ 0 ≤ C ∧
      (∀ u v : V, G.edist u v < ⊤ →
        H.realPathEdist w (φ u) (φ v) ≤ ((L * (G.dist u v : ℝ) + C : ℝ) : EReal)) ∧
      (∀ u v : V, H.realPathEdist w (φ u) (φ v) < ⊤ →
        ∃ r : ℝ, H.realPathEdist w (φ u) (φ v) = (r : EReal) ∧ G.edist u v < ⊤ ∧
          (G.dist u v : ℝ) ≤ L * r + C) ∧
      (∀ y : W, ∃ v : V, H.realPathEdist w (φ v) y ≤ (C : EReal))) := by rfl

@[grind =] lemma isRealWeightedGraphQuasiIsometry_iff {G : SimpleGraph V} {H : SimpleGraph W}
    {w : Sym2 W → ℝ} {L C : ℝ} {φ : V → W} :
    G.IsRealWeightedGraphQuasiIsometry H w L C φ ↔
      0 ≤ L ∧ 0 ≤ C ∧
      (∀ u v : V, G.edist u v < ⊤ →
        H.realPathEdist w (φ u) (φ v) ≤ ((L * (G.dist u v : ℝ) + C : ℝ) : EReal)) ∧
      (∀ u v : V, H.realPathEdist w (φ u) (φ v) < ⊤ →
        ∃ r : ℝ, H.realPathEdist w (φ u) (φ v) = (r : EReal) ∧ G.edist u v < ⊤ ∧
          (G.dist u v : ℝ) ≤ L * r + C) ∧
      (∀ y : W, ∃ v : V, H.realPathEdist w (φ v) y ≤ (C : EReal)) := Iff.rfl

private lemma edist_le_natCast_iff_dist_le_real {G : SimpleGraph V} {u v : V} {n : ℕ} :
    G.edist u v ≤ (n : ℕ∞) ↔ G.edist u v < ⊤ ∧ (G.dist u v : ℝ) ≤ (n : ℝ) := by
  refine ⟨fun h ↦ ?_, fun ⟨hlt, h⟩ ↦ ?_⟩
  · have hlt : G.edist u v < ⊤ := h.trans_lt (ENat.natCast_lt_top n)
    rw [← (reachable_of_edist_ne_top hlt.ne).coe_dist_eq_edist, Nat.cast_le] at h
    exact ⟨hlt, Nat.cast_le.mpr h⟩
  · rw [← (reachable_of_edist_ne_top hlt.ne).coe_dist_eq_edist, Nat.cast_le]
    exact Nat.cast_le.mp h

private lemma edist_le_mul_add_iff_dist {A B : Type*} (F₁ : SimpleGraph A) (F₂ : SimpleGraph B)
    (L C : ℕ) (x₁ x₂ : A) (y₁ y₂ : B) (hx : F₁.edist x₁ x₂ < ⊤) :
    F₂.edist y₁ y₂ ≤ L * F₁.edist x₁ x₂ + C ↔
      F₂.edist y₁ y₂ < ⊤ ∧
        (F₂.dist y₁ y₂ : ℝ) ≤ L * (F₁.dist x₁ x₂ : ℝ) + C := by
  rw [← (reachable_of_edist_ne_top hx.ne).coe_dist_eq_edist]
  simpa [Nat.cast_add, Nat.cast_mul] using
    (edist_le_natCast_iff_dist_le_real (G := F₂) (u := y₁) (v := y₂)
      (n := L * F₁.dist x₁ x₂ + C))

/-- For nonnegative integer parameters `L, C : ℕ`, `SimpleGraph.IsNatGraphQuasiIsometry` agrees
with `SimpleGraph.IsGraphQuasiIsometry`. -/
theorem isNatGraphQuasiIsometry_iff_isGraphQuasiIsometry {G : SimpleGraph V} {H : SimpleGraph W}
    {L C : ℕ} {φ : V → W} :
    G.IsNatGraphQuasiIsometry H L C φ ↔ G.IsGraphQuasiIsometry H L C φ := by
  rw [isNatGraphQuasiIsometry_iff, isGraphQuasiIsometry_iff]
  exact ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨Nat.cast_nonneg L, Nat.cast_nonneg C,
      fun u v h ↦ (edist_le_mul_add_iff_dist G H L C u v (φ u) (φ v) h).mp (h₁ u v h),
      fun u v h ↦ (edist_le_mul_add_iff_dist H G L C (φ u) (φ v) u v h).mp (h₂ u v h),
      fun y ↦ (h₃ y).imp fun _ ↦ edist_le_natCast_iff_dist_le_real.mp⟩,
    fun ⟨_, _, h₁, h₂, h₃⟩ ↦
      ⟨fun u v h ↦ (edist_le_mul_add_iff_dist G H L C u v (φ u) (φ v) h).mpr (h₁ u v h),
      fun u v h ↦ (edist_le_mul_add_iff_dist H G L C (φ u) (φ v) u v h).mpr (h₂ u v h),
      fun y ↦ (h₃ y).imp fun _ ↦ edist_le_natCast_iff_dist_le_real.mpr⟩⟩

/-- Monotonicity of `SimpleGraph.IsNatGraphQuasiIsometry` in the distortion parameters `L` and
`C`. -/
theorem IsNatGraphQuasiIsometry.mono {G : SimpleGraph V} {H : SimpleGraph W}
    {L₁ C₁ L₂ C₂ : ℕ} {φ : V → W} (h : G.IsNatGraphQuasiIsometry H L₁ C₁ φ)
    (hL : L₁ ≤ L₂) (hC : C₁ ≤ C₂) :
    G.IsNatGraphQuasiIsometry H L₂ C₂ φ := by
  rw [isNatGraphQuasiIsometry_iff] at h ⊢
  exact ⟨fun u v huv ↦ (h.1 u v huv).trans (by gcongr),
    fun u v huv ↦ (h.2.1 u v huv).trans (by gcongr),
    fun y ↦ (h.2.2 y).imp fun _ hv ↦ hv.trans (Nat.cast_le.mpr hC)⟩

/-- Monotonicity of `SimpleGraph.IsWeightedGraphQuasiIsometry` in the distortion parameters `L`
and `C`. -/
theorem IsWeightedGraphQuasiIsometry.mono {G : SimpleGraph V} {H : SimpleGraph W}
    {w : Sym2 W → ℕ} {L₁ C₁ L₂ C₂ : ℕ} {φ : V → W}
    (h : G.IsWeightedGraphQuasiIsometry H w L₁ C₁ φ)
    (hL : L₁ ≤ L₂) (hC : C₁ ≤ C₂) :
    G.IsWeightedGraphQuasiIsometry H w L₂ C₂ φ := by
  rw [isWeightedGraphQuasiIsometry_iff] at h ⊢
  exact ⟨fun u v huv ↦ (h.1 u v huv).trans (by gcongr),
    fun u v huv ↦ (h.2.1 u v huv).trans (by gcongr),
    fun y ↦ (h.2.2 y).imp fun _ hv ↦ hv.trans (Nat.cast_le.mpr hC)⟩

/-- An `(L, C)`-quasi-isometry into an `ℕ`-weighted graph preserves and reflects vertex
reachability. -/
theorem IsWeightedGraphQuasiIsometry.reachable_iff {G : SimpleGraph V} {H : SimpleGraph W}
    {w : Sym2 W → ℕ} {L C : ℕ} {φ : V → W}
    (hφ : G.IsWeightedGraphQuasiIsometry H w L C φ) {u v : V} :
    G.Reachable u v ↔ H.Reachable (φ u) (φ v) := by
  rw [isWeightedGraphQuasiIsometry_iff] at hφ
  rw [← edist_ne_top_iff_reachable, ← lt_top_iff_ne_top, ← edistWeight_lt_top_iff (w := w)]
  refine ⟨fun huv ↦ ?_, fun huv ↦ ?_⟩
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp huv.ne
    exact (hφ.1 u v huv).trans_lt (by rw [← hn]; exact_mod_cast ENat.natCast_lt_top (L * n + C))
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp huv.ne
    exact (hφ.2.1 u v huv).trans_lt
      (by rw [← hn]; exact_mod_cast ENat.natCast_lt_top (L * n + C))

/-- An `(L, C)`-quasi-isometry between unweighted graphs preserves and reflects vertex
reachability. -/
theorem IsNatGraphQuasiIsometry.reachable_iff {G : SimpleGraph V} {H : SimpleGraph W}
    {L C : ℕ} {φ : V → W} (hφ : G.IsNatGraphQuasiIsometry H L C φ) {u v : V} :
    G.Reachable u v ↔ H.Reachable (φ u) (φ v) :=
  (isWeightedGraphQuasiIsometry_one_iff.mpr hφ).reachable_iff

/-- An `(L, C)`-quasi-isometry preserves and reflects graph connectedness (including nonemptiness
via coboundedness). -/
theorem IsNatGraphQuasiIsometry.connected_iff {G : SimpleGraph V} {H : SimpleGraph W}
    {L C : ℕ} {φ : V → W} (hφ : G.IsNatGraphQuasiIsometry H L C φ) :
    G.Connected ↔ H.Connected := by
  have hcob := (isNatGraphQuasiIsometry_iff.mp hφ).2.2
  rw [SimpleGraph.connected_iff, SimpleGraph.connected_iff]
  refine ⟨fun ⟨hpre, ⟨v₀⟩⟩ ↦ ⟨fun y₁ y₂ ↦ ?_, ⟨φ v₀⟩⟩,
    fun ⟨hpre, ⟨y₀⟩⟩ ↦ ?_⟩
  · obtain ⟨v₁, hv₁⟩ := hcob y₁
    obtain ⟨v₂, hv₂⟩ := hcob y₂
    have hr₁ := reachable_of_edist_ne_top (hv₁.trans_lt (ENat.natCast_lt_top C)).ne
    have hr₂ := reachable_of_edist_ne_top (hv₂.trans_lt (ENat.natCast_lt_top C)).ne
    exact hr₁.symm.trans ((hφ.reachable_iff.mp (hpre v₁ v₂)).trans hr₂)
  · obtain ⟨v₀, _⟩ := hcob y₀
    exact ⟨fun u v ↦ hφ.reachable_iff.mpr (hpre (φ u) (φ v)), ⟨v₀⟩⟩

/-- Composition of componentwise `ℕ`-parameter graph quasi-isometries: if `φ` is an
`(L₁, C₁)` quasi-isometry from `G` to `H`, `ψ` is an `(L₂, C₂)` quasi-isometry from
`F` to `G`, and `max (L₁ * C₂ + 2 * C₁) (L₂ * C₁ + C₂) ≤ C`, then `φ ∘ ψ` is an
`(L₁ * L₂, C)` quasi-isometry from `F` to `H`. -/
theorem IsNatGraphQuasiIsometry.comp {F : SimpleGraph U} {G : SimpleGraph V} {H : SimpleGraph W}
    {L₁ C₁ L₂ C₂ C : ℕ} {φ : V → W} {ψ : U → V}
    (hφ : G.IsNatGraphQuasiIsometry H L₁ C₁ φ)
    (hψ : F.IsNatGraphQuasiIsometry G L₂ C₂ ψ)
    (hC : max (L₁ * C₂ + 2 * C₁) (L₂ * C₁ + C₂) ≤ C) :
    F.IsNatGraphQuasiIsometry H (L₁ * L₂) C (φ ∘ ψ) := by
  rw [isNatGraphQuasiIsometry_iff] at hφ hψ ⊢
  have hC₁ : ((L₁ * C₂ + 2 * C₁ : ℕ) : ℕ∞) ≤ C :=
    Nat.cast_le.mpr ((le_max_left _ _).trans hC)
  have hC₂ : ((L₂ * C₁ + C₂ : ℕ) : ℕ∞) ≤ C :=
    Nat.cast_le.mpr ((le_max_right _ _).trans hC)
  refine ⟨fun u₁ u₂ hu ↦ ?_, fun u₁ u₂ hu ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hu.ne
    have hψu : G.edist (ψ u₁) (ψ u₂) ≤ L₂ * F.edist u₁ u₂ + C₂ :=
      hψ.1 u₁ u₂ hu
    have hψlt : G.edist (ψ u₁) (ψ u₂) < ⊤ :=
      hψu.trans_lt (by rw [← hd]; exact_mod_cast ENat.natCast_lt_top (L₂ * d + C₂))
    have hc : ((L₁ * C₂ + C₁ : ℕ) : ℕ∞) ≤ C := hC₁.trans' (by norm_cast; omega)
    calc H.edist (φ (ψ u₁)) (φ (ψ u₂))
        ≤ L₁ * G.edist (ψ u₁) (ψ u₂) + C₁ := hφ.1 (ψ u₁) (ψ u₂) hψlt
      _ ≤ L₁ * (L₂ * F.edist u₁ u₂ + C₂) + C₁ := by gcongr
      _ = ((L₁ * L₂ : ℕ) : ℕ∞) * F.edist u₁ u₂ +
            ((L₁ * C₂ + C₁ : ℕ) : ℕ∞) := by push_cast; ring
      _ ≤ ((L₁ * L₂ : ℕ) : ℕ∞) * F.edist u₁ u₂ + C := by gcongr
  · obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hu.ne
    have hφu : G.edist (ψ u₁) (ψ u₂) ≤
        L₁ * H.edist (φ (ψ u₁)) (φ (ψ u₂)) + C₁ :=
      hφ.2.1 (ψ u₁) (ψ u₂) hu
    have hφlt : G.edist (ψ u₁) (ψ u₂) < ⊤ := hφu.trans_lt (by
      change (L₁ : ℕ∞) * H.edist ((φ ∘ ψ) u₁) ((φ ∘ ψ) u₂) + C₁ < ⊤
      rw [← hd]; exact_mod_cast ENat.natCast_lt_top (L₁ * d + C₁))
    calc F.edist u₁ u₂ ≤ L₂ * G.edist (ψ u₁) (ψ u₂) + C₂ := hψ.2.1 u₁ u₂ hφlt
      _ ≤ L₂ * (L₁ * H.edist (φ (ψ u₁)) (φ (ψ u₂)) + C₁) + C₂ := by gcongr
      _ = ((L₁ * L₂ : ℕ) : ℕ∞) * H.edist (φ (ψ u₁)) (φ (ψ u₂)) +
            ((L₂ * C₁ + C₂ : ℕ) : ℕ∞) := by push_cast; ring
      _ ≤ ((L₁ * L₂ : ℕ) : ℕ∞) * H.edist (φ (ψ u₁)) (φ (ψ u₂)) + C := by gcongr
  · obtain ⟨v, hv⟩ := hφ.2.2 z
    obtain ⟨u, hu⟩ := hψ.2.2 v
    have hult : G.edist (ψ u) v < ⊤ := hu.trans_lt (ENat.natCast_lt_top C₂)
    refine ⟨u, ?_⟩
    calc H.edist (φ (ψ u)) z ≤ H.edist (φ (ψ u)) (φ v) + H.edist (φ v) z := H.edist_triangle
      _ ≤ (L₁ * G.edist (ψ u) v + C₁) + C₁ := add_le_add (hφ.1 (ψ u) v hult) hv
      _ ≤ (L₁ * (C₂ : ℕ∞) + C₁) + C₁ := by gcongr
      _ = ((L₁ * C₂ + 2 * C₁ : ℕ) : ℕ∞) := by push_cast; ring
      _ ≤ C := hC₁

/-- The identity map on any simple graph `G` is a `(1, 0)`-quasi-isometry. -/
theorem isNatGraphQuasiIsometry_id (G : SimpleGraph V) : G.IsNatGraphQuasiIsometry G 1 0 id := by
  rw [isNatGraphQuasiIsometry_iff]
  exact ⟨fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp, fun y ↦ ⟨y, by simp⟩⟩

end QuasiIsometries

section SubdivisionAndContraction

private lemma sym2_mk_out {W : Type*} (z : Sym2 W) : s((Quot.out z).1, (Quot.out z).2) = z :=
  Quot.out_eq z

/-- Vertex type of the simultaneous edge subdivision of `H : SimpleGraph W` inserting `k e`
internal vertices along each edge `e ∈ H.edgeSet` (`0` leaves `e` unsubdivided). -/
abbrev SubdivideVert {W : Type u} (H : SimpleGraph W) (k : Sym2 W → ℕ) : Type u :=
  W ⊕ Σ e : H.edgeSet, Fin (k e.val)

/-- Simultaneous edge subdivision of `H : SimpleGraph W` inserting a path of `k e` internal
vertices (total length `k e + 1`) between `(Quot.out e.1).1` and `(Quot.out e.1).2` for each edge
`e : H.edgeSet` with `0 < k e.1`, and keeping edges with `k e = 0` directly adjacent. -/
def multiSubdivideEdges {W : Type u} (H : SimpleGraph W) (k : Sym2 W → ℕ) :
    SimpleGraph (H.SubdivideVert k) where
  Adj a b :=
    match a, b with
    | .inl u, .inl v => H.Adj u v ∧ k s(u, v) = 0
    | .inl u, .inr ⟨e, i⟩ =>
        (u = (Quot.out e.val).1 ∧ i.val = 0) ∨ (u = (Quot.out e.val).2 ∧ i.val + 1 = k e.val)
    | .inr ⟨e, i⟩, .inl u =>
        (u = (Quot.out e.val).1 ∧ i.val = 0) ∨ (u = (Quot.out e.val).2 ∧ i.val + 1 = k e.val)
    | .inr ⟨e₁, i⟩, .inr ⟨e₂, j⟩ => e₁ = e₂ ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)
  symm.symm a b := by
    cases a <;> cases b
    · exact fun ⟨h₁, h₂⟩ ↦ ⟨h₁.symm, by rwa [Sym2.eq_swap]⟩
    · exact id
    · exact id
    · exact fun ⟨he, hij⟩ ↦ ⟨he.symm, hij.symm⟩
  loopless.irrefl a := by
    cases a with
    | inl _ => exact fun ⟨h, _⟩ ↦ h.ne rfl
    | inr _ => rintro ⟨_, h | h⟩ <;> omega

@[simp, grind =] lemma multiSubdivideEdges_adj_inl_inl {W : Type*} (H : SimpleGraph W)
    (k : Sym2 W → ℕ) (u v : W) :
    (H.multiSubdivideEdges k).Adj (.inl u) (.inl v) ↔ H.Adj u v ∧ k s(u, v) = 0 := Iff.rfl

@[simp, grind =] lemma multiSubdivideEdges_adj_inl_inr {W : Type*} (H : SimpleGraph W)
    (k : Sym2 W → ℕ) (u : W) (e : H.edgeSet) (i : Fin (k e.val)) :
    (H.multiSubdivideEdges k).Adj (.inl u) (.inr ⟨e, i⟩) ↔
      (u = (Quot.out e.val).1 ∧ i.val = 0) ∨ (u = (Quot.out e.val).2 ∧ i.val + 1 = k e.val) :=
          Iff.rfl

@[simp, grind =] lemma multiSubdivideEdges_adj_inr_inl {W : Type*} (H : SimpleGraph W)
    (k : Sym2 W → ℕ) (e : H.edgeSet) (i : Fin (k e.val)) (u : W) :
    (H.multiSubdivideEdges k).Adj (.inr ⟨e, i⟩) (.inl u) ↔
      (u = (Quot.out e.val).1 ∧ i.val = 0) ∨ (u = (Quot.out e.val).2 ∧ i.val + 1 = k e.val) :=
          Iff.rfl

@[simp, grind =] lemma multiSubdivideEdges_adj_inr_inr {W : Type*} (H : SimpleGraph W)
    (k : Sym2 W → ℕ) (e₁ e₂ : H.edgeSet) (i : Fin (k e₁.val)) (j : Fin (k e₂.val)) :
    (H.multiSubdivideEdges k).Adj (.inr ⟨e₁, i⟩) (.inr ⟨e₂, j⟩) ↔
      e₁ = e₂ ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := Iff.rfl

/-- Inserting `0` internal vertices on every edge recovers `H` up to graph isomorphism. -/
@[expose] def multiSubdivideEdgesZeroIso {W : Type*} (H : SimpleGraph W) :
    H.multiSubdivideEdges (fun _ ↦ 0) ≃g H where
  toFun := Sum.elim id (fun p ↦ p.2.elim0)
  invFun := Sum.inl
  left_inv x := by cases x with | inl _ => rfl | inr p => exact p.2.elim0
  right_inv _ := rfl
  map_rel_iff' {a b} := by
    cases a with
    | inl u =>
      cases b with
      | inl v =>
        exact (and_iff_left (rfl : (0 : ℕ) = 0)).symm.trans
          (multiSubdivideEdges_adj_inl_inl H (fun _ ↦ 0) u v).symm
      | inr p => exact p.2.elim0
    | inr p => exact p.2.elim0

/-- Subdividing a single edge `s(u, v)` (`H.Adj u v`) via `SimpleGraph.subdivideEdge` is
isomorphic to `H.multiSubdivideEdges (fun e ↦ if e = s(u, v) then 1 else 0)`. -/
@[expose] def Adj.subdivideEdgeIsoMultiSubdivideEdges {W : Type*} [DecidableEq W]
    {H : SimpleGraph W} {u v : W} (hadj : H.Adj u v) :
    H.subdivideEdge s(u, v) ≃g
      H.multiSubdivideEdges (fun e ↦ if e = s(u, v) then 1 else 0) where
  toFun := Sum.elim Sum.inl (fun _ ↦ .inr ⟨⟨s(u, v), hadj⟩, ⟨0, by simp⟩⟩)
  invFun := Sum.elim Sum.inl (fun _ ↦ .inr ())
  left_inv x := by cases x with | inl _ => rfl | inr p => cases p; rfl
  right_inv y := by
    cases y with
    | inl _ => rfl
    | inr p =>
      rcases p with ⟨e, i⟩
      by_cases he : e.val = s(u, v)
      · have he' : e = ⟨s(u, v), hadj⟩ := Subtype.ext he
        subst he'
        have hi : i = ⟨0, by simp⟩ := Fin.ext (by have hlt := i.isLt; simp at hlt; omega)
        subst hi; rfl
      · exfalso; have hlt := i.isLt; simp [he] at hlt
  map_rel_iff' {a b} := by
    cases a with
    | inl x =>
      cases b with
      | inl y =>
        simp only [Equiv.coe_fn_mk, Sum.elim_inl, multiSubdivideEdges_adj_inl_inl,
          subdivideEdge_adj_inl_inl, ite_eq_right_iff, one_ne_zero, imp_false]
      | inr p =>
        cases p
        simp only [Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, multiSubdivideEdges_adj_inl_inr,
          subdivideEdge_adj_inl_inr, ite_true, zero_add, and_true, ← Sym2.mem_iff, sym2_mk_out]
    | inr p =>
      cases p
      cases b with
      | inl y =>
        simp only [Equiv.coe_fn_mk, Sum.elim_inr, Sum.elim_inl, multiSubdivideEdges_adj_inr_inl,
          subdivideEdge_adj_inr_inl, ite_true, zero_add, and_true, ← Sym2.mem_iff, sym2_mk_out]
      | inr q => cases q; simp

private noncomputable def subdivideTailWalk {W : Type*} (H : SimpleGraph W) (k : Sym2 W → ℕ)
    (e : H.edgeSet) :
    ∀ (d : ℕ) (i : Fin (k e.val)), k e.val - i.val = d →
      (H.multiSubdivideEdges k).Walk (.inr ⟨e, i⟩) (.inl (Quot.out e.val).2)
  | 0, i, hd => absurd i.isLt (by omega)
  | 1, i, hd =>
      Walk.cons ((multiSubdivideEdges_adj_inr_inl H k e i (Quot.out e.val).2).mpr
        (Or.inr ⟨rfl, by have := i.isLt; omega⟩)) Walk.nil
  | d + 2, i, hd =>
      have hlt : i.val + 1 < k e.val := by omega
      Walk.cons
        ((multiSubdivideEdges_adj_inr_inr H k e e i ⟨i.val + 1, hlt⟩).mpr ⟨rfl, Or.inl rfl⟩)
        (subdivideTailWalk H k e (d + 1) ⟨i.val + 1, hlt⟩ (by dsimp; omega))

private lemma length_subdivideTailWalk {W : Type*} (H : SimpleGraph W) (k : Sym2 W → ℕ)
    (e : H.edgeSet) :
    ∀ (d : ℕ) (i : Fin (k e.val)) (hd : k e.val - i.val = d),
      (subdivideTailWalk H k e d i hd).length = d
  | 0, i, hd => absurd i.isLt (by omega)
  | 1, _, _ => by simp [subdivideTailWalk]
  | d + 2, _, _ => by
      simp only [subdivideTailWalk, Walk.length_cons]
      rw [length_subdivideTailWalk H k e (d + 1)]

private noncomputable def subdivideEdgeOutWalk {W : Type*} (H : SimpleGraph W) (k : Sym2 W → ℕ)
    (e : H.edgeSet) :
    (H.multiSubdivideEdges k).Walk (.inl (Quot.out e.val).1) (.inl (Quot.out e.val).2) :=
  if hk : k e.val = 0 then
    have hadjH : H.Adj (Quot.out e.val).1 (Quot.out e.val).2 := by
      have hm : e.val ∈ H.edgeSet := e.property; rwa [← sym2_mk_out e.val] at hm
    Walk.cons ((multiSubdivideEdges_adj_inl_inl H k _ _).mpr
      ⟨hadjH, by rwa [sym2_mk_out]⟩) Walk.nil
  else
    have hpos : 0 < k e.val := Nat.pos_of_ne_zero hk
    Walk.cons ((multiSubdivideEdges_adj_inl_inr H k _ e ⟨0, hpos⟩).mpr (Or.inl ⟨rfl, rfl⟩))
      (subdivideTailWalk H k e (k e.val) ⟨0, hpos⟩ (Nat.sub_zero _))

private lemma length_subdivideEdgeOutWalk {W : Type*} (H : SimpleGraph W) (k : Sym2 W → ℕ)
    (e : H.edgeSet) : (subdivideEdgeOutWalk H k e).length = k e.val + 1 := by
  unfold subdivideEdgeOutWalk; split_ifs with hk
  · simp [hk]
  · rw [Walk.length_cons, length_subdivideTailWalk]

private lemma multiSubdivideEdges_edist_inl_adj_le {W : Type*} (H : SimpleGraph W)
    (k : Sym2 W → ℕ) {u v : W} (huv : H.Adj u v) :
    (H.multiSubdivideEdges k).edist (.inl u) (.inl v) ≤ (k s(u, v) + 1 : ℕ) := by
  let e : H.edgeSet := ⟨s(u, v), huv⟩
  rcases Sym2.eq_iff.mp (sym2_mk_out e.val) with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · refine (edist_le ((subdivideEdgeOutWalk H k e).copy (congrArg Sum.inl ha)
      (congrArg Sum.inl hb))).trans_eq ?_
    simp [Walk.length_copy, length_subdivideEdgeOutWalk, e]
  · refine (edist_le ((subdivideEdgeOutWalk H k e).reverse.copy (congrArg Sum.inl hb)
      (congrArg Sum.inl ha))).trans_eq ?_
    simp [Walk.length_copy, Walk.length_reverse, length_subdivideEdgeOutWalk, e]

private noncomputable def subdividePotential {W : Type*} (H : SimpleGraph W) (w : Sym2 W → ℕ)
    (x : W) : H.SubdivideVert (fun e ↦ w e - 1) → ℕ∞
  | .inl z => H.edistWeight w x z
  | .inr ⟨e, i⟩ =>
      min (H.edistWeight w x (Quot.out e.val).1 + (i.val + 1 : ℕ))
        (H.edistWeight w x (Quot.out e.val).2 + ((w e.val - 1) - i.val : ℕ))

private lemma subdividePotential_step_le {W : Type*} (H : SimpleGraph W) (w : Sym2 W → ℕ)
    (x : W) {p q : H.SubdivideVert (fun e ↦ w e - 1)}
    (hpq : (H.multiSubdivideEdges (fun e ↦ w e - 1)).Adj p q) :
    subdividePotential H w x q ≤ subdividePotential H w x p + 1 := by
  have htri_out : ∀ e : H.edgeSet,
      H.edistWeight w x (Quot.out e.val).1 ≤ H.edistWeight w x (Quot.out e.val).2 + w e.val ∧
      H.edistWeight w x (Quot.out e.val).2 ≤ H.edistWeight w x (Quot.out e.val).1 + w e.val := by
    intro e
    have hadj : H.Adj (Quot.out e.val).1 (Quot.out e.val).2 := by
      have hm : e.val ∈ H.edgeSet := e.property; rwa [← sym2_mk_out e.val] at hm
    have heq : s((Quot.out e.val).1, (Quot.out e.val).2) = e.val := sym2_mk_out e.val
    have h₁ : H.edistWeight w (Quot.out e.val).2 (Quot.out e.val).1 ≤ w e.val := by
      simpa [Sym2.eq_swap, heq] using H.edistWeight_adj_le w hadj.symm
    have h₂ : H.edistWeight w (Quot.out e.val).1 (Quot.out e.val).2 ≤ w e.val := by
      simpa [heq] using H.edistWeight_adj_le w hadj
    exact ⟨(H.edistWeight_triangle w x (Quot.out e.val).2 (Quot.out e.val).1).trans (by gcongr),
      (H.edistWeight_triangle w x (Quot.out e.val).1 (Quot.out e.val).2).trans (by gcongr)⟩
  cases p with
  | inl u =>
    cases q with
    | inl v =>
      rcases hpq with ⟨huv, hsub⟩; dsimp at hsub
      have hwle : (w s(u, v) : ℕ∞) ≤ 1 := by exact_mod_cast (show w s(u, v) ≤ 1 by omega)
      have hstep := H.edistWeight_adj_le w huv
      calc H.edistWeight w x v ≤ H.edistWeight w x u + H.edistWeight w u v :=
            H.edistWeight_triangle w x u v
        _ ≤ H.edistWeight w x u + w s(u, v) := by gcongr
        _ ≤ H.edistWeight w x u + 1 := by gcongr
    | inr q' =>
      rcases q' with ⟨e, i⟩
      rcases hpq with ⟨rfl, hi⟩ | ⟨rfl, hi⟩
      · exact (min_le_left _ _).trans (by simp [subdividePotential, hi])
      · dsimp at hi
        have hdiff : (w e.val - 1) - i.val = 1 := by omega
        exact (min_le_right _ _).trans (by simp [subdividePotential, hdiff])
  | inr p' =>
    rcases p' with ⟨e, i⟩
    have hlt_i : i.val < w e.val - 1 := i.isLt
    cases q with
    | inl u =>
      simp only [multiSubdivideEdges_adj_inr_inl] at hpq
      simp only [subdividePotential]
      rcases min_cases (H.edistWeight w x (Quot.out e.val).1 + (i.val + 1 : ℕ))
          (H.edistWeight w x (Quot.out e.val).2 + ((w e.val - 1) - i.val : ℕ)) with
        ⟨hmin, _⟩ | ⟨hmin, _⟩ <;> rw [hmin]
      · rcases hpq with ⟨rfl, _⟩ | ⟨rfl, hi⟩
        · rw [add_assoc]; exact le_self_add
        · have hsum : ((i.val + 1 : ℕ) : ℕ∞) + 1 = w e.val := by norm_cast; omega
          rw [add_assoc, hsum]; exact (htri_out e).2
      · rcases hpq with ⟨rfl, hi⟩ | ⟨rfl, _⟩
        · have hsum : (((w e.val - 1) - i.val : ℕ) : ℕ∞) + 1 = w e.val := by norm_cast; omega
          rw [add_assoc, hsum]; exact (htri_out e).1
        · rw [add_assoc]; exact le_self_add
    | inr q' =>
      rcases q' with ⟨e₂, j⟩
      rcases (multiSubdivideEdges_adj_inr_inr _ _ _ _ _ _).mp hpq with ⟨rfl, hij | hji⟩
      · simp only [subdividePotential]
        rcases min_cases (H.edistWeight w x (Quot.out e.val).1 + (i.val + 1 : ℕ))
            (H.edistWeight w x (Quot.out e.val).2 + ((w e.val - 1) - i.val : ℕ)) with
          ⟨hmin, _⟩ | ⟨hmin, _⟩ <;> rw [hmin]
        · refine (min_le_left _ _).trans ?_; rw [add_assoc]
          have hle : ((j.val + 1 : ℕ) : ℕ∞) ≤ ((i.val + 1 : ℕ) : ℕ∞) + 1 := by
            norm_cast; omega
          gcongr
        · refine (min_le_right _ _).trans ?_
          have hle : (((w e.val - 1) - j.val : ℕ) : ℕ∞) ≤ ((w e.val - 1) - i.val : ℕ) := by
            norm_cast; omega
          exact (by gcongr : H.edistWeight w x _ + _ ≤ _).trans le_self_add
      · simp only [subdividePotential]
        rcases min_cases (H.edistWeight w x (Quot.out e.val).1 + (i.val + 1 : ℕ))
            (H.edistWeight w x (Quot.out e.val).2 + ((w e.val - 1) - i.val : ℕ)) with
          ⟨hmin, _⟩ | ⟨hmin, _⟩ <;> rw [hmin]
        · refine (min_le_left _ _).trans ?_
          have hle : ((j.val + 1 : ℕ) : ℕ∞) ≤ (i.val + 1 : ℕ) := by norm_cast; omega
          exact (by gcongr : H.edistWeight w x _ + _ ≤ _).trans le_self_add
        · refine (min_le_right _ _).trans ?_; rw [add_assoc]
          have hle : (((w e.val - 1) - j.val : ℕ) : ℕ∞) ≤
              (((w e.val - 1) - i.val : ℕ) : ℕ∞) + 1 := by
            norm_cast; omega
          gcongr

/-- Between original vertices `.inl x` and `.inl y`, graph distance in `H.multiSubdivideEdges k`
equals `H.edistWeight (fun e ↦ k e + 1) x y`. -/
theorem multiSubdivideEdges_edist_inl {W : Type*} (H : SimpleGraph W) (k : Sym2 W → ℕ)
    (x y : W) :
    (H.multiSubdivideEdges k).edist (.inl x) (.inl y) = H.edistWeight (fun e ↦ k e + 1) x y := by
  refine le_antisymm ?_ ?_
  · rw [edistWeight_def]; refine le_iInf fun p ↦ ?_
    induction p with
    | nil => simp only [Walk.natWeight_nil, Nat.cast_zero, nonpos_iff_eq_zero]; exact edist_self
    | @cons a b c hab q ih =>
      have hstep := multiSubdivideEdges_edist_inl_adj_le H k hab
      calc (H.multiSubdivideEdges k).edist (.inl a) (.inl c)
          ≤ (H.multiSubdivideEdges k).edist (.inl a) (.inl b) +
            (H.multiSubdivideEdges k).edist (.inl b) (.inl c) := SimpleGraph.edist_triangle
        _ ≤ (k s(a, b) + 1 : ℕ) + (q.natWeight (fun e ↦ k e + 1) : ℕ∞) := by gcongr
        _ = ((Walk.cons hab q).natWeight (fun e ↦ k e + 1) : ℕ∞) := by
            simp [Walk.natWeight_cons]
  · have hsub : (fun e ↦ (k e + 1) - 1) = k := rfl
    rw [← hsub]; refine le_iInf fun P ↦ ?_
    have hwalk : ∀ {p q : H.SubdivideVert (fun e ↦ (k e + 1) - 1)}
        (Q : (H.multiSubdivideEdges (fun e ↦ (k e + 1) - 1)).Walk p q),
        subdividePotential H (fun e ↦ k e + 1) x q ≤
          subdividePotential H (fun e ↦ k e + 1) x p + Q.length := by
      intro p q Q; induction Q with
      | nil => simp
      | cons hpq R ih =>
        have hstep := subdividePotential_step_le H (fun e ↦ k e + 1) x hpq
        calc subdividePotential H (fun e ↦ k e + 1) x _
            ≤ subdividePotential H (fun e ↦ k e + 1) x _ + R.length := ih
          _ ≤ (subdividePotential H (fun e ↦ k e + 1) x _ + 1) + R.length := by gcongr
          _ = subdividePotential H (fun e ↦ k e + 1) x _ + (Walk.cons hpq R).length := by
              rw [Walk.length_cons, Nat.cast_add, Nat.cast_one, add_assoc, add_comm 1]
    simpa [subdividePotential] using hwalk P

/-- Simultaneous edge subdivision preserves and reflects connectedness. -/
theorem multiSubdivideEdges_connected_iff {W : Type*} (H : SimpleGraph W) (k : Sym2 W → ℕ) :
    (H.multiSubdivideEdges k).Connected ↔ H.Connected := by
  rw [SimpleGraph.connected_iff, SimpleGraph.connected_iff]
  refine ⟨fun ⟨hpre, ⟨z₀⟩⟩ ↦ ?_,
    fun ⟨hpre, ⟨x₀⟩⟩ ↦ ⟨fun a b ↦ ?_, ⟨.inl x₀⟩⟩⟩
  · refine ⟨fun x y ↦ ?_,
      by cases z₀ with | inl x => exact ⟨x⟩ | inr p => exact ⟨(Quot.out p.1.val).1⟩⟩
    have hr : (H.multiSubdivideEdges k).edist (.inl x) (.inl y) < ⊤ :=
      lt_top_iff_ne_top.mpr (edist_ne_top_iff_reachable.mpr (hpre (.inl x) (.inl y)))
    rwa [multiSubdivideEdges_edist_inl, edistWeight_lt_top_iff] at hr
  · have toInl : ∀ z : H.SubdivideVert k,
        ∃ x : W, (H.multiSubdivideEdges k).Reachable z (.inl x) :=
      fun z ↦ match z with
      | .inl x => ⟨x, .rfl⟩
      | .inr p => ⟨(Quot.out p.1.val).2, ⟨subdivideTailWalk H k p.1 _ p.2 rfl⟩⟩
    obtain ⟨x, hx⟩ := toInl a; obtain ⟨y, hy⟩ := toInl b
    have hlt : (H.multiSubdivideEdges k).edist (.inl x) (.inl y) < ⊤ := by
      rw [multiSubdivideEdges_edist_inl, edistWeight_lt_top_iff]; exact hpre x y
    exact hx.trans ((reachable_of_edist_ne_top hlt.ne).trans hy.symm)

/-- Connected-component equivalence relation on `V` generated by an edge subset
`S ∩ G.edgeSet`. -/
def edgeSubgraphSetoid {V : Type*} (G : SimpleGraph V) (S : Set (Sym2 V)) : Setoid V :=
  (SimpleGraph.fromEdgeSet (S ∩ G.edgeSet)).reachableSetoid

lemma edgeSubgraphSetoid_def {V : Type*} (G : SimpleGraph V) (S : Set (Sym2 V)) :
    G.edgeSubgraphSetoid S = (SimpleGraph.fromEdgeSet (S ∩ G.edgeSet)).reachableSetoid := by rfl

@[simp] lemma edgeSubgraphSetoid_rel_iff {V : Type*} {G : SimpleGraph V} {S : Set (Sym2 V)}
    {x y : V} : (G.edgeSubgraphSetoid S).r x y ↔
      (SimpleGraph.fromEdgeSet (S ∩ G.edgeSet)).Reachable x y := Iff.rfl

private lemma fromEdgeSet_inter_edgeSet_le {V : Type*} (G : SimpleGraph V) (S : Set (Sym2 V)) :
    SimpleGraph.fromEdgeSet (S ∩ G.edgeSet) ≤ G := by
  rw [SimpleGraph.fromEdgeSet_le]
  exact Set.sdiff_subset.trans Set.inter_subset_right

/-- Every equivalence class of `SimpleGraph.edgeSubgraphSetoid G S` induces a connected subgraph
of `G`. -/
theorem isConnectedSetoid_edgeSubgraphSetoid {V : Type*} (G : SimpleGraph V) (S : Set (Sym2 V)) :
    G.IsConnectedSetoid (G.edgeSubgraphSetoid S) := by
  rw [isConnectedSetoid_iff]; intro v
  have hle : SimpleGraph.fromEdgeSet (S ∩ G.edgeSet) ≤ G := fromEdgeSet_inter_edgeSet_le G S
  let C : Set V := {x | (G.edgeSubgraphSetoid S).r x v}
  have hv : v ∈ C := Reachable.rfl
  have hwalk : ∀ {a b : V} (p : (SimpleGraph.fromEdgeSet (S ∩ G.edgeSet)).Walk a b)
      (hb : b ∈ C), (G.induce C).Reachable ⟨a, Reachable.trans ⟨p⟩ hb⟩ ⟨b, hb⟩ := by
    intro a b p; induction p with
    | nil => exact fun _ ↦ .rfl
    | @cons x y z hxy q ih =>
      intro hz
      have hadj : (G.induce C).Adj ⟨x, Reachable.trans ⟨Walk.cons hxy q⟩ hz⟩
          ⟨y, Reachable.trans ⟨q⟩ hz⟩ := hle hxy
      exact hadj.reachable.trans (ih hz)
  rw [SimpleGraph.connected_iff]
  exact ⟨fun ⟨x, ⟨px⟩⟩ ⟨y, ⟨py⟩⟩ ↦
    (hwalk px hv).trans (hwalk py hv).symm, ⟨⟨v, hv⟩⟩⟩

/-- Simultaneous contraction of all edges in `S ∩ G.edgeSet`, defined as the quotient graph of `G`
by `SimpleGraph.edgeSubgraphSetoid G S`. -/
def contractEdgeSet {V : Type*} (G : SimpleGraph V) (S : Set (Sym2 V)) :
    SimpleGraph (Quotient (G.edgeSubgraphSetoid S)) :=
  G.quotientGraph (G.edgeSubgraphSetoid S)

lemma contractEdgeSet_def {V : Type*} (G : SimpleGraph V) (S : Set (Sym2 V)) :
    G.contractEdgeSet S = G.quotientGraph (G.edgeSubgraphSetoid S) := by rfl

@[grind =] lemma contractEdgeSet_adj_iff {V : Type*} {G : SimpleGraph V} {S : Set (Sym2 V)}
    {c₁ c₂ : Quotient (G.edgeSubgraphSetoid S)} :
    (G.contractEdgeSet S).Adj c₁ c₂ ↔
      c₁ ≠ c₂ ∧ ∃ x y : V, G.Adj x y ∧
        Quotient.mk (G.edgeSubgraphSetoid S) x = c₁ ∧
        Quotient.mk (G.edgeSubgraphSetoid S) y = c₂ := by
  rw [contractEdgeSet_def, quotientGraph_adj_iff]

/-- Contracting the empty edge set leaves `G` isomorphic to itself. -/
@[expose] def contractEdgeSetEmptyIso {V : Type*} (G : SimpleGraph V) :
    G.contractEdgeSet ∅ ≃g G where
  toFun := Quotient.lift id fun _ _ h ↦ by simpa [edgeSubgraphSetoid_rel_iff] using h
  invFun := Quotient.mk (G.edgeSubgraphSetoid ∅)
  left_inv := Quotient.ind fun _ ↦ rfl
  right_inv := fun _ ↦ rfl
  map_rel_iff' := @fun a b ↦ Quotient.inductionOn₂ a b fun x y ↦ by
    simp only [contractEdgeSet_adj_iff, Ne, Quotient.eq, edgeSubgraphSetoid_rel_iff,
      Set.empty_inter, SimpleGraph.fromEdgeSet_empty, reachable_bot]
    exact ⟨fun h ↦ ⟨h.ne, x, y, h, rfl, rfl⟩,
      fun ⟨_, _, _, huv, hu, hv⟩ ↦ hu ▸ hv ▸ huv⟩

/-- Single-edge contraction `G.contractEdge s(u, v)` along an edge `hadj : G.Adj u v` is isomorphic
to `G.contractEdgeSet {s(u, v)}`. -/
@[expose] def Adj.contractEdgeIsoContractEdgeSet {V : Type*} {G : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v) : G.contractEdge s(u, v) ≃g G.contractEdgeSet {s(u, v)} where
  toFun := Quotient.lift (Quotient.mk (G.edgeSubgraphSetoid {s(u, v)})) fun x y h ↦ by
    refine Quotient.sound ?_
    change (edgeSetoid s(u, v)).r x y at h
    rw [edgeSetoid_rel_iff] at h
    change (G.edgeSubgraphSetoid {s(u, v)}).r x y
    rw [edgeSubgraphSetoid_rel_iff,
      Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hadj)]
    rcases h with rfl | hpair
    · exact .rfl
    · have hne : x ≠ y := fun hxy ↦ hadj.ne (by
        rw [hxy, Sym2.eq_iff] at hpair
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl)
      have hadj' : (SimpleGraph.fromEdgeSet {s(u, v)}).Adj x y := by
        rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨hpair, hne⟩
      exact hadj'.reachable
  invFun := Quotient.lift (Quotient.mk (edgeSetoid s(u, v))) fun x y h ↦ by
    refine Quotient.sound ?_
    change (G.edgeSubgraphSetoid {s(u, v)}).r x y at h
    rw [edgeSubgraphSetoid_rel_iff,
      Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hadj)] at h
    rcases h with ⟨p⟩
    change (edgeSetoid s(u, v)).r x y
    rw [edgeSetoid_rel_iff]
    induction p with
    | nil => exact Or.inl rfl
    | @cons a b c hab _ ih =>
      rw [SimpleGraph.fromEdgeSet_adj] at hab
      exact (edgeSetoid s(u, v)).trans
        (edgeSetoid_rel_iff.mpr (Or.inr (Set.mem_singleton_iff.mp hab.1))) ih
  left_inv := Quotient.ind fun _ ↦ rfl
  right_inv := Quotient.ind fun _ ↦ rfl
  map_rel_iff' := @fun a b ↦ Quotient.inductionOn₂ a b fun x y ↦ by
    have hiff : ∀ p q : V,
        (edgeSetoid s(u, v)).r p q ↔ (G.edgeSubgraphSetoid {s(u, v)}).r p q := by
      intro p q
      rw [edgeSetoid_rel_iff, edgeSubgraphSetoid_rel_iff,
        Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hadj)]
      constructor
      · intro h
        rcases h with rfl | hpair
        · exact .rfl
        · have hne : p ≠ q := fun hpq ↦ hadj.ne (by
            rw [hpq, Sym2.eq_iff] at hpair
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl)
          have hadj' : (SimpleGraph.fromEdgeSet {s(u, v)}).Adj p q := by
            rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨hpair, hne⟩
          exact hadj'.reachable
      · intro ⟨P⟩
        induction P with
        | nil => exact Or.inl rfl
        | @cons a b c hab _ ih =>
          rw [SimpleGraph.fromEdgeSet_adj] at hab
          exact (edgeSetoid s(u, v)).trans
            (edgeSetoid_rel_iff.mpr (Or.inr (Set.mem_singleton_iff.mp hab.1))) ih
    simp only [contractEdge_def, contractEdgeSet_def, Equiv.coe_fn_mk,
      Quotient.lift_mk, quotientGraph_adj_iff, Ne, Quotient.eq]
    exact ⟨fun ⟨hne, a, b, hab, ha, hb⟩ ↦
        ⟨fun h ↦ hne ((hiff _ _).mp h), a, b, hab, (hiff _ _).mpr ha, (hiff _ _).mpr hb⟩,
      fun ⟨hne, a, b, hab, ha, hb⟩ ↦
        ⟨fun h ↦ hne ((hiff _ _).mpr h), a, b, hab, (hiff _ _).mp ha, (hiff _ _).mp hb⟩⟩

private lemma quotientGraph_edist_mk_le {V : Type*} (G : SimpleGraph V) (s : Setoid V) (x y : V) :
    (G.quotientGraph s).edist (Quotient.mk s x) (Quotient.mk s y) ≤ G.edist x y := by
  refine le_iInf fun p ↦ ?_
  induction p with
  | nil => simp
  | @cons a b c hab q ih =>
    by_cases heq : Quotient.mk s a = Quotient.mk s b
    · rw [heq]; exact ih.trans (Nat.cast_le.mpr (Nat.le_succ _))
    · have hadj : (G.quotientGraph s).Adj (Quotient.mk s a) (Quotient.mk s b) :=
        quotientGraph_adj_iff.mpr ⟨heq, a, b, hab, rfl, rfl⟩
      calc (G.quotientGraph s).edist (Quotient.mk s a) (Quotient.mk s c)
          ≤ (G.quotientGraph s).edist (Quotient.mk s a) (Quotient.mk s b) +
            (G.quotientGraph s).edist (Quotient.mk s b) (Quotient.mk s c) :=
            SimpleGraph.edist_triangle
        _ ≤ 1 + q.length := add_le_add (edist_le hadj.toWalk) ih
        _ = (Walk.cons hab q).length := by
            rw [Walk.length_cons, Nat.cast_add, Nat.cast_one, add_comm]

/-- Simultaneous edge-set contraction preserves and reflects graph connectedness. -/
theorem contractEdgeSet_connected_iff {V : Type*} (G : SimpleGraph V) (S : Set (Sym2 V)) :
    (G.contractEdgeSet S).Connected ↔ G.Connected := by
  have hle : SimpleGraph.fromEdgeSet (S ∩ G.edgeSet) ≤ G := fromEdgeSet_inter_edgeSet_le G S
  rw [SimpleGraph.connected_iff, SimpleGraph.connected_iff]
  refine ⟨fun ⟨hpre, ⟨c₀⟩⟩ ↦ ?_,
    fun ⟨hpre, ⟨x₀⟩⟩ ↦ ⟨fun c₁ c₂ ↦ ?_, ⟨Quotient.mk _ x₀⟩⟩⟩
  · obtain ⟨x₀, rfl⟩ := Quotient.exists_rep c₀
    refine ⟨fun x y ↦ ?_, ⟨x₀⟩⟩
    have hrel : ∀ {a b : V},
        Quotient.mk (G.edgeSubgraphSetoid S) a = Quotient.mk (G.edgeSubgraphSetoid S) b →
        G.Reachable a b := fun hab ↦ (Quotient.exact hab).mono hle
    have hwalk : ∀ {c₁ c₂ : Quotient (G.edgeSubgraphSetoid S)}
        (_ : (G.contractEdgeSet S).Walk c₁ c₂) {a b : V},
        Quotient.mk _ a = c₁ → Quotient.mk _ b = c₂ → G.Reachable a b := by
      intro c₁ c₂ P; induction P with
      | nil => exact fun ha hb ↦ hrel (ha.trans hb.symm)
      | cons hd _ ih =>
        intro a b ha hb
        obtain ⟨_, u, v, huv, hu, hv⟩ := contractEdgeSet_adj_iff.mp hd
        exact (hrel (ha.trans hu.symm)).trans (huv.reachable.trans (ih hv hb))
    obtain ⟨P⟩ := hpre (Quotient.mk _ x) (Quotient.mk _ y)
    exact hwalk P rfl rfl
  · obtain ⟨x, rfl⟩ := Quotient.exists_rep c₁
    obtain ⟨y, rfl⟩ := Quotient.exists_rep c₂
    have hlt : G.edist x y < ⊤ :=
      lt_top_iff_ne_top.mpr (edist_ne_top_iff_reachable.mpr (hpre x y))
    rw [contractEdgeSet_def]
    exact reachable_of_edist_ne_top ((quotientGraph_edist_mk_le G _ x y).trans_lt hlt).ne

/-- Closure relation generated by graph isomorphisms, simultaneous edge subdivisions, and
simultaneous edge-set contractions within `Type u`. -/
inductive IsSubdivisionContraction : ∀ {W W' : Type u}, SimpleGraph W → SimpleGraph W' → Prop
  | of_iso {W W' : Type u} {H : SimpleGraph W} {H' : SimpleGraph W'} (e : H ≃g H') :
      IsSubdivisionContraction H H'
  | subdivide {W : Type u} (H : SimpleGraph W) (k : Sym2 W → ℕ) :
      IsSubdivisionContraction H (H.multiSubdivideEdges k)
  | contract {W : Type u} (H : SimpleGraph W) (S : Set (Sym2 W)) :
      IsSubdivisionContraction H (H.contractEdgeSet S)
  | trans {W₁ W₂ W₃ : Type u} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
      {H₃ : SimpleGraph W₃} :
      IsSubdivisionContraction H₁ H₂ → IsSubdivisionContraction H₂ H₃ →
      IsSubdivisionContraction H₁ H₃

@[refl] theorem IsSubdivisionContraction.refl {W : Type u} (H : SimpleGraph W) :
    IsSubdivisionContraction H H := .of_iso .refl

/-- Every step in `SimpleGraph.IsSubdivisionContraction` preserves and reflects connectedness. -/
theorem IsSubdivisionContraction.connected_iff {W W' : Type u} {H : SimpleGraph W}
    {H' : SimpleGraph W'} (h : IsSubdivisionContraction H H') : H.Connected ↔ H'.Connected := by
  induction h with
  | of_iso e => exact e.connected_iff
  | subdivide H k => exact (multiSubdivideEdges_connected_iff H k).symm
  | contract H S => exact (contractEdgeSet_connected_iff H S).symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **Weighted-to-Subdivision-Contraction Bridge**: any `(1, C)`-quasi-isometry from `G` into an
`ℕ`-weighted graph `(H, w)` whose edge weights are bounded by `M` induces a `(1, C + M)`
unweighted quasi-isometry from `G` into a graph `H'` obtained from `H` by subdividing edges of
weight `w e ≥ 2` and contracting edges of weight `w e = 0`. -/
theorem exists_isSubdivisionContraction_quasiIsometry_of_weighted {V : Type*} {W : Type u}
    {G : SimpleGraph V} {H : SimpleGraph W} {w : Sym2 W → ℕ} {M C : ℕ} {φ : V → W}
    (hw : ∀ e ∈ H.edgeSet, w e ≤ M) (hφ : G.IsWeightedGraphQuasiIsometry H w 1 C φ) :
    ∃ (W' : Type u) (H' : SimpleGraph W') (ψ : V → W'),
      IsSubdivisionContraction H H' ∧ G.IsNatGraphQuasiIsometry H' 1 (C + M) ψ := by
  rw [isWeightedGraphQuasiIsometry_iff] at hφ
  let H₁ : SimpleGraph (H.SubdivideVert (fun e ↦ w e - 1)) :=
    H.multiSubdivideEdges (fun e ↦ w e - 1)
  let S₀ : Set (Sym2 (H.SubdivideVert (fun e ↦ w e - 1))) :=
    {e' | ∃ x y : W, H.Adj x y ∧ w s(x, y) = 0 ∧ e' = s(.inl x, .inl y)}
  let s₀ : Setoid (H.SubdivideVert (fun e ↦ w e - 1)) := H₁.edgeSubgraphSetoid S₀
  let W' : Type u := Quotient s₀
  let H' : SimpleGraph W' := H₁.contractEdgeSet S₀
  let π : W → W' := fun x ↦ Quotient.mk s₀ (.inl x)
  have hpot_eq : ∀ (x : W) {p q : H.SubdivideVert (fun e ↦ w e - 1)},
      s₀.r p q → subdividePotential H w x p = subdividePotential H w x q := by
    intro x p q ⟨Q⟩; induction Q with
    | nil => rfl
    | @cons a b _ hab _ ih =>
      refine (?_ : subdividePotential H w x a = subdividePotential H w x b).trans ih
      rw [SimpleGraph.fromEdgeSet_adj] at hab
      rcases hab with ⟨⟨⟨u, v, huv, hw0, hpair⟩, _⟩, _⟩
      have h₁ : H.edistWeight w u v = 0 :=
        le_bot_iff.mp ((H.edistWeight_adj_le w huv).trans_eq (by simp [hw0]))
      have h₂ : H.edistWeight w v u = 0 := by rwa [edistWeight_comm]
      have huv_eq : H.edistWeight w x u = H.edistWeight w x v := le_antisymm
        ((H.edistWeight_triangle w x v u).trans_eq (by simp [h₂]))
        ((H.edistWeight_triangle w x u v).trans_eq (by simp [h₁]))
      rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        [exact huv_eq; exact huv_eq.symm]
  have hedist : ∀ x y : W, H'.edist (π x) (π y) = H.edistWeight w x y := by
    intro x y; refine le_antisymm ?_ ?_
    · rw [edistWeight_def]; refine le_iInf fun p ↦ ?_
      induction p with
      | nil => simp [π]
      | @cons a b c hab q ih =>
        have hstep : H'.edist (π a) (π b) ≤ w s(a, b) := by
          by_cases hw0 : w s(a, b) = 0
          · have hadj₁ : H₁.Adj (.inl a) (.inl b) :=
              (multiSubdivideEdges_adj_inl_inl H _ a b).mpr ⟨hab, by simp [hw0]⟩
            have hmemS : s((.inl a : H.SubdivideVert (fun e ↦ w e - 1)), .inl b) ∈
                S₀ ∩ H₁.edgeSet := ⟨⟨a, b, hab, hw0, rfl⟩, hadj₁⟩
            have hadjS :
                (SimpleGraph.fromEdgeSet (S₀ ∩ H₁.edgeSet)).Adj (.inl a) (.inl b) := by
              rw [SimpleGraph.fromEdgeSet_adj]
              exact ⟨hmemS, fun h ↦ hab.ne (Sum.inl.inj h)⟩
            have hmk : π a = π b := Quotient.sound hadjS.reachable
            simp [hmk, hw0]
          · calc H'.edist (π a) (π b) ≤ H₁.edist (.inl a) (.inl b) := by
                  rw [show H' = H₁.quotientGraph s₀ from contractEdgeSet_def H₁ S₀]
                  exact quotientGraph_edist_mk_le H₁ s₀ (.inl a) (.inl b)
              _ ≤ ((w s(a, b) - 1) + 1 : ℕ) :=
                  multiSubdivideEdges_edist_inl_adj_le H (fun e ↦ w e - 1) hab
              _ = w s(a, b) := by rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hw0)]
        calc H'.edist (π a) (π c) ≤ H'.edist (π a) (π b) + H'.edist (π b) (π c) :=
              SimpleGraph.edist_triangle
          _ ≤ (w s(a, b) : ℕ∞) + q.natWeight w := add_le_add hstep ih
          _ = ((Walk.cons hab q).natWeight w : ℕ∞) := by simp [Walk.natWeight_cons]
    · refine le_iInf fun P ↦ ?_
      let F : W' → ℕ∞ := Quotient.lift (subdividePotential H w x) (fun _ _ h ↦ hpot_eq x h)
      have hF : ∀ {c₁ c₂ : W'} (Q : H'.Walk c₁ c₂), F c₂ ≤ F c₁ + Q.length := by
        intro c₁ c₂ Q; induction Q with
        | nil => simp
        | cons hd R ih =>
          obtain ⟨_, a, b, hab, rfl, rfl⟩ := contractEdgeSet_adj_iff.mp hd
          have hstep : F (Quotient.mk s₀ b) ≤ F (Quotient.mk s₀ a) + 1 :=
            subdividePotential_step_le H w x hab
          calc F _ ≤ F (Quotient.mk s₀ b) + R.length := ih
            _ ≤ (F (Quotient.mk s₀ a) + 1) + R.length := by gcongr
            _ = F (Quotient.mk s₀ a) + (Walk.cons hd R).length := by
                rw [Walk.length_cons, Nat.cast_add, Nat.cast_one, add_assoc, add_comm 1]
      have hFP := hF P; dsimp [F, π, subdividePotential] at hFP; simpa using hFP
  have hCM : (C : ℕ∞) ≤ ((C + M : ℕ) : ℕ∞) := Nat.cast_le.mpr (Nat.le_add_right C M)
  refine ⟨W', H', π ∘ φ,
    IsSubdivisionContraction.trans (.subdivide H _) (.contract H₁ S₀),
    isNatGraphQuasiIsometry_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · intro u v huv
    rw [Function.comp_apply, Function.comp_apply, hedist]
    exact (hφ.1 u v huv).trans (by gcongr)
  · intro u v huv
    rw [Function.comp_apply, Function.comp_apply, hedist] at huv ⊢
    exact (hφ.2.1 u v huv).trans (by gcongr)
  · intro z'
    obtain ⟨z, rfl⟩ := Quotient.exists_rep z'
    cases z with
    | inl y =>
      obtain ⟨v, hv⟩ := hφ.2.2 y
      exact ⟨v, by rw [Function.comp_apply, hedist]; exact hv.trans hCM⟩
    | inr p =>
      rcases p with ⟨e, i⟩
      let b : W := (Quot.out e.val).2
      obtain ⟨v, hv⟩ := hφ.2.2 b
      have htail : H'.edist (π b) (Quotient.mk s₀ (.inr ⟨e, i⟩)) ≤ M := by
        rw [edist_comm]
        calc H'.edist (Quotient.mk s₀ (.inr ⟨e, i⟩)) (π b)
            ≤ H₁.edist (.inr ⟨e, i⟩) (.inl b) := by
              rw [show H' = H₁.quotientGraph s₀ from contractEdgeSet_def H₁ S₀]
              exact quotientGraph_edist_mk_le H₁ s₀ _ _
          _ ≤ (subdivideTailWalk H (fun e ↦ w e - 1) e _ i rfl).length := edist_le _
          _ = (((w e.val - 1) - i.val : ℕ) : ℕ∞) := by rw [length_subdivideTailWalk]
          _ ≤ M := by have := hw e.val e.property; norm_cast; omega
      refine ⟨v, ?_⟩
      calc H'.edist ((π ∘ φ) v) (Quotient.mk s₀ (.inr ⟨e, i⟩))
          ≤ H'.edist (π (φ v)) (π b) + H'.edist (π b) (Quotient.mk s₀ (.inr ⟨e, i⟩)) :=
            SimpleGraph.edist_triangle
        _ ≤ (C : ℕ∞) + M := by rw [hedist]; exact add_le_add hv htail
        _ = ((C + M : ℕ) : ℕ∞) := by norm_cast

end SubdivisionAndContraction

section ConjecturesAndWitnesses

/-- **Subdivision-Contraction Quasi-Isometry Conjecture**: for every isomorphism-, subdivision-,
and edge-set-contraction-closed class `P` of connected simple graphs and every `L, C : ℕ`, there
exists `C' : ℕ` such that every graph `(L, C)`-quasi-isometric to a member of `P` is
`(1, C')`-quasi-isometric to a member of `P`. -/
def SubdivisionContractionQuasiIsometryConjecture : Prop :=
  ∀ (P : ∀ {V : Type}, SimpleGraph V → Prop),
    (∀ {V : Type} {G : SimpleGraph V}, P G → G.Connected) →
    (∀ {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W},
      P G → IsSubdivisionContraction G H → P H) →
    ∀ L C : ℕ, ∃ C' : ℕ,
      ∀ {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {φ : V → W},
        P H → G.IsNatGraphQuasiIsometry H L C φ →
        ∃ (W' : Type) (H' : SimpleGraph W') (ψ : V → W'),
          P H' ∧ G.IsNatGraphQuasiIsometry H' 1 C' ψ

lemma subdivisionContractionQuasiIsometryConjecture_def :
    SubdivisionContractionQuasiIsometryConjecture =
      (∀ (P : ∀ {V : Type}, SimpleGraph V → Prop),
        (∀ {V : Type} {G : SimpleGraph V}, P G → G.Connected) →
        (∀ {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W},
          P G → IsSubdivisionContraction G H → P H) →
        ∀ L C : ℕ, ∃ C' : ℕ,
          ∀ {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {φ : V → W},
            P H → G.IsNatGraphQuasiIsometry H L C φ →
            ∃ (W' : Type) (H' : SimpleGraph W') (ψ : V → W'),
              P H' ∧ G.IsNatGraphQuasiIsometry H' 1 C' ψ) := by rfl

@[grind =] lemma subdivisionContractionQuasiIsometryConjecture_iff :
    SubdivisionContractionQuasiIsometryConjecture ↔
      ∀ (P : ∀ {V : Type}, SimpleGraph V → Prop),
        (∀ {V : Type} {G : SimpleGraph V}, P G → G.Connected) →
        (∀ {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W},
          P G → IsSubdivisionContraction G H → P H) →
        ∀ L C : ℕ, ∃ C' : ℕ,
          ∀ {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {φ : V → W},
            P H → G.IsNatGraphQuasiIsometry H L C φ →
            ∃ (W' : Type) (H' : SimpleGraph W') (ψ : V → W'),
              P H' ∧ G.IsNatGraphQuasiIsometry H' 1 C' ψ := Iff.rfl

/-- **Treewidth-Two Quasi-Isometry Conjecture**: for every `L, C : ℕ`, there exist `C', k : ℕ`
such that every graph `(L, C)`-quasi-isometric to a graph of treewidth at most `2` is
`(1, C')`-quasi-isometric to a graph of treewidth at most `k`. -/
def TreewidthTwoQuasiIsometryConjecture : Prop :=
  ∀ L C : ℕ, ∃ C' k : ℕ,
    ∀ {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {φ : V → W},
      H.HasBoundedTreewidth 2 → G.IsNatGraphQuasiIsometry H L C φ →
      ∃ (W' : Type) (H' : SimpleGraph W') (ψ : V → W'),
        H'.HasBoundedTreewidth k ∧ G.IsNatGraphQuasiIsometry H' 1 C' ψ

lemma treewidthTwoQuasiIsometryConjecture_def :
    TreewidthTwoQuasiIsometryConjecture =
      (∀ L C : ℕ, ∃ C' k : ℕ,
        ∀ {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {φ : V → W},
          H.HasBoundedTreewidth 2 → G.IsNatGraphQuasiIsometry H L C φ →
          ∃ (W' : Type) (H' : SimpleGraph W') (ψ : V → W'),
            H'.HasBoundedTreewidth k ∧ G.IsNatGraphQuasiIsometry H' 1 C' ψ) := by rfl

@[grind =] lemma treewidthTwoQuasiIsometryConjecture_iff :
    TreewidthTwoQuasiIsometryConjecture ↔
      ∀ L C : ℕ, ∃ C' k : ℕ,
        ∀ {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {φ : V → W},
          H.HasBoundedTreewidth 2 → G.IsNatGraphQuasiIsometry H L C φ →
          ∃ (W' : Type) (H' : SimpleGraph W') (ψ : V → W'),
            H'.HasBoundedTreewidth k ∧ G.IsNatGraphQuasiIsometry H' 1 C' ψ := Iff.rfl

/-- Subdividing every edge of `H` once yields a `(2, 1)`-quasi-isometry along the canonical vertex
inclusion `Sum.inl`. -/
theorem isNatGraphQuasiIsometry_subdivideAll_once {W : Type*} (H : SimpleGraph W) :
    H.IsNatGraphQuasiIsometry (H.multiSubdivideEdges (fun _ ↦ 1)) 2 1 Sum.inl := by
  have htwo : ∀ x y : W,
      (H.multiSubdivideEdges (fun _ ↦ 1)).edist (.inl x) (.inl y) = 2 * H.edist x y := by
    intro x y; rw [multiSubdivideEdges_edist_inl]
    have hw : ∀ {a b : W} (p : H.Walk a b),
        p.natWeight (fun _ ↦ (1 : ℕ) + 1) = 2 * p.length := by
      intro a b p; induction p with | nil => simp | cons _ _ ih => simp [ih]; ring
    by_cases hr : H.Reachable x y
    · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_edist
      refine le_antisymm ?_ ?_
      · calc H.edistWeight (fun _ ↦ 1 + 1) x y ≤ p.natWeight (fun _ ↦ 1 + 1) :=
              H.edistWeight_le_natWeight _ p
          _ = 2 * H.edist x y := by rw [hw, Nat.cast_mul, Nat.cast_ofNat, hp]
      · rw [edistWeight_def]; refine le_iInf fun q ↦ ?_
        have hq := edist_le q; rw [hw, Nat.cast_mul, Nat.cast_ofNat]; gcongr
    · rw [edistWeight_eq_top_iff.mpr hr, edist_eq_top_of_not_reachable hr,
        ENat.mul_top (by norm_num)]
  rw [isNatGraphQuasiIsometry_iff]
  refine ⟨fun u v _ ↦ ?_, fun u v _ ↦ ?_, fun z ↦ ?_⟩
  · rw [htwo]; exact le_self_add
  · rw [htwo]
    have h14 : (1 : ℕ∞) ≤ 4 := by norm_num
    calc H.edist u v = 1 * H.edist u v := (one_mul _).symm
      _ ≤ 4 * H.edist u v := by gcongr
      _ = (2 : ℕ) * (2 * H.edist u v) := by norm_num [← mul_assoc]
      _ ≤ (2 : ℕ) * (2 * H.edist u v) + (1 : ℕ) := le_self_add
  · cases z with
    | inl y => exact ⟨y, by simp⟩
    | inr p =>
      rcases p with ⟨e, i⟩
      have hi2 : i.val < 1 := i.isLt
      have hadj :
          (H.multiSubdivideEdges (fun _ ↦ 1)).Adj (.inl (Quot.out e.val).1) (.inr ⟨e, i⟩) :=
        (multiSubdivideEdges_adj_inl_inr H (fun _ ↦ 1) _ e i).mpr (Or.inl ⟨rfl, by omega⟩)
      exact ⟨(Quot.out e.val).1, (edist_le hadj.toWalk).trans (by simp)⟩

/-- Sharpness of the additive coboundedness constant `1` in
`SimpleGraph.isNatGraphQuasiIsometry_subdivideAll_once`: on `completeGraph (Fin 2)`, `Sum.inl` is
not a `(2, 0)`-quasi-isometry into `(completeGraph (Fin 2)).multiSubdivideEdges (fun _ ↦ 1)`. -/
theorem not_isNatGraphQuasiIsometry_subdivideAll_once_zero :
    ¬ (completeGraph (Fin 2)).IsNatGraphQuasiIsometry
      ((completeGraph (Fin 2)).multiSubdivideEdges (fun _ ↦ 1)) 2 0 Sum.inl := by
  rw [isNatGraphQuasiIsometry_iff]
  rintro ⟨_, _, hcob⟩
  have hadj : (completeGraph (Fin 2)).Adj 0 1 := by decide
  let z : (completeGraph (Fin 2)).SubdivideVert (fun _ ↦ 1) :=
    .inr ⟨⟨s(0, 1), hadj⟩, ⟨0, Nat.zero_lt_one⟩⟩
  obtain ⟨v, hv⟩ := hcob z
  rw [Nat.cast_zero, nonpos_iff_eq_zero, edist_eq_zero_iff] at hv
  exact Sum.inl_ne_inr hv

end ConjecturesAndWitnesses

end SimpleGraph
