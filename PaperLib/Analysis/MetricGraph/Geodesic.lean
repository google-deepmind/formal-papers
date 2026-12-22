module

public import PaperLib.Analysis.MetricGraph.Metric

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Geodesic Distance Potential, Shortest Walks, Edge/Chain Extrema, and Shortest-Path Trees

Develops the intrinsic geodesic distance potential, loop erasure, existence of shortest walks and
segment walks, edge/binary-chain geodesic extrema, and shortest-path trees on metric multigraphs:

1. **Geodesic distance potential**: `geodesicDist` (`1`-Lipschitz, continuous), edge tent formula
   `geodesicDist_edgeMap_eq_min`, and linear ray formula `geodesicDist_rayMap_eq_add`.
2. **Loop erasure & shortest walks**: `Walk.stepCount`, `support`, `edges`, `IsSimple`, loop
   erasure `exists_simple_walk_le`, and (for `[Finite BEdge]`) shortest combinatorial/segment walks
   (`exists_walk_length_eq_dist`, `exists_segWalk_length_eq_dist`, `isLeast_walkLengths_dist`).
3. **Edge & chain extrema**: `geodesicEdgeMax`, `geodesicEdgeMin`, `geodesicEdgePeakParam`,
   `geodesicEdgeMin_lt_geodesicEdgeMax`, closed-edge attainment, `1`-Lipschitz basepoint bounds,
   `chainGeodesicMax`, `chainGeodesicMin`, `chainGeodesicHeight`, `chainPointSet`, compactness,
   attainment, and common-peak height stability `chainGeodesicHeight_add_le_of_max_eq`.
4. **Generic/strictly generic graphs & shortest-path tree**: `IsShortestWalk`, `IsGenericFrom`,
   `shortestPathTree`, `nonTreeMaxPoint`, `IsStrictlyGenericFrom`, unique incoming tree edges,
   `card_shortestPathTree`, non-vertex local maxima classification, unique local minimum, and three
   `[Nontrivial]` bridge-graph separation witnesses.

## Main declarations

- `MetricGraph.geodesicDist`, `MetricGraph.lipschitzWith_one_geodesicDist`,
  `MetricGraph.geodesicDist_edgeMap_eq_min`, `MetricGraph.geodesicDist_rayMap_eq_add`
- `MetricGraph.Walk.stepCount`, `MetricGraph.Walk.support`, `MetricGraph.Walk.edges`,
  `MetricGraph.Walk.IsSimple`, `MetricGraph.exists_simple_walk_le`, `MetricGraph.IsShortestWalk`,
  `MetricGraph.exists_walk_length_eq_dist`, `MetricGraph.exists_segWalk_length_eq_dist`,
  `MetricGraph.isLeast_walkLengths_dist`
- `MetricGraph.geodesicEdgeMax`, `MetricGraph.geodesicEdgeMin`, `MetricGraph.geodesicEdgePeakParam`,
  `MetricGraph.chainGeodesicMax`, `MetricGraph.chainGeodesicMin`, `MetricGraph.chainGeodesicHeight`,
  `MetricGraph.chainPointSet`, `MetricGraph.chainGeodesicHeight_add_le_of_max_eq`
- `MetricGraph.IsGenericFrom`, `MetricGraph.shortestPathTree`, `MetricGraph.nonTreeMaxPoint`,
  `MetricGraph.IsStrictlyGenericFrom`, `MetricGraph.card_shortestPathTree`,
  `MetricGraph.isLocalMax_geodesicDist_notMem_vertexSet_iff`,
  `MetricGraph.isLocalMin_geodesicDist_iff_eq`
-/

@[expose] public section

namespace MetricGraph

/-! ### 1. Basepoint Geodesic Distance Potential and Tent Formula -/

section GeodesicDist
variable {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected]

/-- Basepoint geodesic distance potential $f_v(x) = \mathrm{dist}_{\mathcal{G}}(v, x)$. -/
noncomputable def geodesicDist (v x : G.Point) : ℝ := dist v x
lemma geodesicDist_def (v x : G.Point) : G.geodesicDist v x = dist v x := rfl
@[simp, grind =] lemma geodesicDist_self (v : G.Point) : G.geodesicDist v v = 0 := dist_self v
lemma geodesicDist_nonneg (v x : G.Point) : 0 ≤ G.geodesicDist v x := dist_nonneg

/-- `1`-Lipschitz inequality `|f_v(x) - f_v(y)| ≤ dist x y` for `G.geodesicDist v`. -/
theorem abs_geodesicDist_sub_le (v x y : G.Point) :
    |G.geodesicDist v x - G.geodesicDist v y| ≤ dist x y := by
  rw [geodesicDist_def, geodesicDist_def, dist_comm v x, dist_comm v y]; exact abs_dist_sub_le x y v
/-- `1`-Lipschitz inequality in the basepoint: `|f_{v₁}(x) - f_{v₂}(x)| ≤ dist v₁ v₂`. -/
theorem abs_geodesicDist_sub_left_le (v₁ v₂ x : G.Point) :
    |G.geodesicDist v₁ x - G.geodesicDist v₂ x| ≤ dist v₁ v₂ := abs_dist_sub_le v₁ v₂ x
/-- For any basepoint `v`, `G.geodesicDist v` is globally `1`-Lipschitz. -/
theorem lipschitzWith_one_geodesicDist (v : G.Point) : LipschitzWith 1 (G.geodesicDist v) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [Real.dist_eq] using G.abs_geodesicDist_sub_le v x y
/-- For any basepoint `v`, `G.geodesicDist v` is continuous on `G.Point`. -/
theorem continuous_geodesicDist (v : G.Point) : Continuous (G.geodesicDist v) :=
  (G.lipschitzWith_one_geodesicDist v).continuous

lemma dist_src_tgt_le_edgeLen (e : BEdge) :
    dist (Point.vertex (G.src e) : G.Point) (.vertex (G.tgt e)) ≤ G.edgeLen e := by
  simpa [G.edgeMap_zero, G.edgeMap_edgeLen, abs_of_pos (G.edgeLen_pos e)] using
    G.dist_edgeMap_le e 0 (G.edgeLen e)

private lemma abs_tent_sub_le (a b L s t : ℝ) :
    |min (a + t) (b + (L - t)) - min (a + s) (b + (L - s))| ≤ |t - s| :=
  (abs_min_sub_min_le_max _ _ _ _).trans (max_le
    (by rw [show a + t - (a + s) = t - s by ring])
    (by rw [show b + (L - t) - (b + (L - s)) = -(t - s) by ring, abs_neg]))

private lemma abs_dist_edgeMap_sub_le (v : G.Point) (e : BEdge) (s t : ℝ) :
    |dist v (G.edgeMap e t) - dist v (G.edgeMap e s)| ≤ |t - s| :=
  (G.abs_geodesicDist_sub_le v _ _).trans ((G.dist_edgeMap_le e t s).trans_eq (abs_sub_comm _ _))

private lemma abs_dist_rayMap_sub_le (v : G.Point) (r : Ray) (s t : ℝ) :
    |dist v (G.rayMap r t) - dist v (G.rayMap r s)| ≤ |t - s| :=
  (G.abs_geodesicDist_sub_le v _ _).trans ((G.dist_rayMap_le r t s).trans_eq (abs_sub_comm _ _))

private lemma le_dist_of_mkFun (fV : V → ℝ) (fE : BEdge → ℝ → ℝ) (fR : Ray → ℝ → ℝ)
    (hE0 : ∀ e, fE e 0 = fV (G.src e)) (hE1 : ∀ e, fE e (G.edgeLen e) = fV (G.tgt e))
    (hR0 : ∀ r, fR r 0 = fV (G.rayOrigin r))
    (hElip : ∀ e, ∀ s ∈ Set.Icc 0 (G.edgeLen e), ∀ t ∈ Set.Icc 0 (G.edgeLen e),
      |fE e t - fE e s| ≤ |t - s|)
    (hRlip : ∀ r, ∀ s ≥ 0, ∀ t ≥ 0, |fR r t - fR r s| ≤ |t - s|) (x y : G.Point) :
    G.mkFun fV fE fR y - G.mkFun fV fE fR x ≤ dist x y :=
  (le_abs_self _).trans <| G.abs_sub_le_dist_of_edge_ray_lipschitz (f := G.mkFun fV fE fR)
    (fun e s hs t ht ↦ by
      rw [G.mkFun_edgeMap fV fE fR e (hE0 e) (hE1 e) hs,
        G.mkFun_edgeMap fV fE fR e (hE0 e) (hE1 e) ht]; exact hElip e s hs t ht)
    (fun r s hs t ht ↦ by
      rw [G.mkFun_rayMap fV fE fR r (hR0 r) hs, G.mkFun_rayMap fV fE fR r (hR0 r) ht]
      exact hRlip r s hs t ht) x y

/-- Edge tent formula: for any basepoint `v ∉ G.openEdgeSet e` and `t ∈ [0, ℓ_e]`,
`f_v(edgeMap e t) = min (f_v(src e) + t) (f_v(tgt e) + (ℓ_e - t))`. -/
theorem geodesicDist_edgeMap_eq_min (v : G.Point) (e : BEdge) (hv : v ∉ G.openEdgeSet e)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (G.edgeLen e)) :
    G.geodesicDist v (G.edgeMap e t) =
      min (G.geodesicDist v (.vertex (G.src e)) + t)
        (G.geodesicDist v (.vertex (G.tgt e)) + (G.edgeLen e - t)) := by
  classical
  let ds := dist v (.vertex (G.src e)); let dt := dist v (.vertex (G.tgt e)); let L := G.edgeLen e
  refine le_antisymm (le_min ?_ ?_) ?_
  · exact (dist_triangle v (.vertex (G.src e)) _).trans (add_le_add le_rfl (by
      simpa [G.edgeMap_zero, abs_of_nonneg ht.1] using G.dist_edgeMap_le e 0 t))
  · exact (dist_triangle v (.vertex (G.tgt e)) _).trans (add_le_add le_rfl (by
      have h := G.dist_edgeMap_le e L t
      rwa [G.edgeMap_edgeLen, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2)] at h))
  · let fV (w : V) := dist v (.vertex w)
    let fE (e' : BEdge) (u : ℝ) :=
      if e' = e then min (ds + u) (dt + (L - u)) else dist v (G.edgeMap e' u)
    let fR (r : Ray) (u : ℝ) := dist v (G.rayMap r u)
    have hE0 : ∀ e', fE e' 0 = fV (G.src e') := fun e' ↦ by
      by_cases h : e' = e
      · subst h; simp only [fE, fV, ↓reduceIte, add_zero, sub_zero]
        exact min_eq_left ((dist_triangle v (.vertex (G.tgt e')) _).trans
          (add_le_add le_rfl (by rw [dist_comm]; exact G.dist_src_tgt_le_edgeLen e')))
      · simp [fE, fV, h, G.edgeMap_zero]
    have hE1 : ∀ e', fE e' (G.edgeLen e') = fV (G.tgt e') := fun e' ↦ by
      by_cases h : e' = e
      · subst h; dsimp only [fE, fV, L]; simp only [↓reduceIte, sub_self, add_zero]
        exact min_eq_right ((dist_triangle v (.vertex (G.src e')) _).trans
          (add_le_add le_rfl (G.dist_src_tgt_le_edgeLen e')))
      · simp [fE, fV, h, G.edgeMap_edgeLen]
    have hgv : G.mkFun fV fE fR v = 0 := by
      cases v with
      | vertex w => simp [fV]
      | edge e' s =>
        have hne : e' ≠ e := fun h ↦ hv (h ▸ G.edge_mem_openEdgeSet e' s)
        simp [fE, hne, G.edgeMap_coe_Ioo]
      | ray r s => simp [fR, G.rayMap_coe_Ioi]
    have hle := G.le_dist_of_mkFun fV fE fR hE0 hE1 (fun r ↦ by simp [fV, fR, G.rayMap_zero])
      (fun e' u₁ _ u₂ _ ↦ by
        dsimp only [fE]; split_ifs
        · exact abs_tent_sub_le ds dt L u₁ u₂
        · exact G.abs_dist_edgeMap_sub_le v e' u₁ u₂)
      (fun r u₁ _ u₂ _ ↦ G.abs_dist_rayMap_sub_le v r u₁ u₂) v (G.edgeMap e t)
    rw [hgv, sub_zero, G.mkFun_edgeMap fV fE fR e (hE0 e) (hE1 e) ht] at hle
    simp only [fE, ↓reduceIte] at hle; exact hle

/-- Edge tent formula specialized to a vertex basepoint `.vertex v₀`. -/
theorem geodesicDist_vertex_edgeMap_eq_min (v₀ : V) (e : BEdge) {t : ℝ}
    (ht : t ∈ Set.Icc 0 (G.edgeLen e)) :
    G.geodesicDist (.vertex v₀) (G.edgeMap e t) =
      min (G.geodesicDist (.vertex v₀) (.vertex (G.src e)) + t)
        (G.geodesicDist (.vertex v₀) (.vertex (G.tgt e)) + (G.edgeLen e - t)) :=
  G.geodesicDist_edgeMap_eq_min (.vertex v₀) e
    (Set.disjoint_left.mp (G.disjoint_vertexSet_openEdgeSet e) (G.vertex_mem_vertexSet v₀)) ht

/-- Ray distance formula: for any basepoint `v ∉ G.openRaySet r` and `t ≥ 0`,
`f_v(rayMap r t) = f_v(rayOrigin r) + t`. -/
theorem geodesicDist_rayMap_eq_add (v : G.Point) (r : Ray) (hv : v ∉ G.openRaySet r)
    {t : ℝ} (ht : 0 ≤ t) :
    G.geodesicDist v (G.rayMap r t) = G.geodesicDist v (.vertex (G.rayOrigin r)) + t := by
  classical
  refine le_antisymm ?_ ?_
  · exact (dist_triangle v (.vertex (G.rayOrigin r)) _).trans (add_le_add le_rfl (by
      simpa [G.rayMap_zero, abs_of_nonneg ht] using G.dist_rayMap_le r 0 t))
  · let fV (w : V) := dist v (.vertex w)
    let fE (e' : BEdge) (u : ℝ) := dist v (G.edgeMap e' u)
    let fR (r' : Ray) (u : ℝ) :=
      if r' = r then dist v (.vertex (G.rayOrigin r)) + u else dist v (G.rayMap r' u)
    have hR0 : ∀ r', fR r' 0 = fV (G.rayOrigin r') := fun r' ↦ by
      by_cases h : r' = r <;> simp [fV, fR, h, G.rayMap_zero]
    have hgv : G.mkFun fV fE fR v = 0 := by
      cases v with
      | vertex w => simp [fV]
      | edge e' s => simp [fE, G.edgeMap_coe_Ioo]
      | ray r' s =>
        have hne : r' ≠ r := fun h ↦ hv (h ▸ G.ray_mem_openRaySet r' s)
        simp [fR, hne, G.rayMap_coe_Ioi]
    have hle := G.le_dist_of_mkFun fV fE fR
      (fun e' ↦ by simp [fV, fE, G.edgeMap_zero]) (fun e' ↦ by simp [fV, fE, G.edgeMap_edgeLen]) hR0
      (fun e' u₁ _ u₂ _ ↦ G.abs_dist_edgeMap_sub_le v e' u₁ u₂)
      (fun r' u₁ _ u₂ _ ↦ by
        dsimp only [fR]; split_ifs
        · rw [add_sub_add_left_eq_sub]
        · exact G.abs_dist_rayMap_sub_le v r' u₁ u₂) v (G.rayMap r t)
    rw [hgv, sub_zero, G.mkFun_rayMap fV fE fR r (hR0 r) ht] at hle
    simp only [fR, ↓reduceIte] at hle; exact hle

end GeodesicDist

/-! ### 2. Loop Erasure and Shortest Walks -/

section LoopErasureAndShortestWalks
variable {V BEdge Ray : Type*}

section WalkBasics
variable {G : MetricGraph V BEdge Ray}

/-- Number of bounded-edge steps in a combinatorial walk `p : G.Walk u v`. -/
def Walk.stepCount : ∀ {u v : V}, G.Walk u v → ℕ
  | _, _, .nil _ => 0
  | _, _, .consFwd _ _ _ p | _, _, .consBwd _ _ _ p => p.stepCount + 1
lemma Walk.stepCount_def {u v : V} (p : G.Walk u v) : p.stepCount = match p with
    | .nil _ => 0 | .consFwd _ _ _ q | .consBwd _ _ _ q => q.stepCount + 1 := by cases p <;> rfl
@[simp, grind =] lemma Walk.stepCount_nil (u : V) : (Walk.nil (G := G) u).stepCount = 0 := rfl
@[simp, grind =] lemma Walk.stepCount_consFwd {u v w : V} (e : BEdge) (hs : G.src e = u)
    (ht : G.tgt e = v) (p : G.Walk v w) : (Walk.consFwd e hs ht p).stepCount = p.stepCount + 1 :=
  rfl
@[simp, grind =] lemma Walk.stepCount_consBwd {u v w : V} (e : BEdge) (ht : G.tgt e = u)
    (hs : G.src e = v) (p : G.Walk v w) : (Walk.consBwd e ht hs p).stepCount = p.stepCount + 1 :=
  rfl
@[simp, grind =] lemma Walk.stepCount_append {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    (p.append q).stepCount = p.stepCount + q.stepCount := by
  induction p with | nil _ => simp | consFwd _ _ _ _ ih | consBwd _ _ _ _ ih =>
    simp [ih, Nat.add_right_comm]
@[simp, grind =] lemma Walk.append_nil {u v : V} (p : G.Walk u v) : p.append (.nil v) = p := by
  induction p with | nil _ => rfl | consFwd _ _ _ _ ih | consBwd _ _ _ _ ih => simp [ih]
lemma Walk.append_assoc {u v w z : V} (p : G.Walk u v) (q : G.Walk v w) (r : G.Walk w z) :
    (p.append q).append r = p.append (q.append r) := by
  induction p with | nil _ => rfl | consFwd _ _ _ _ ih | consBwd _ _ _ _ ih => simp [ih]
@[simp, grind =] lemma Walk.reverse_append {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    (p.append q).reverse = q.reverse.append p.reverse := by
  induction p with | nil _ => simp | consFwd _ _ _ _ ih | consBwd _ _ _ _ ih =>
    simp [ih, Walk.append_assoc]
@[simp, grind =] lemma Walk.reverse_reverse {u v : V} (p : G.Walk u v) : p.reverse.reverse = p := by
  induction p with | nil _ => rfl | consFwd _ _ _ _ ih | consBwd _ _ _ _ ih => simp [ih]
@[simp, grind =] lemma Walk.stepCount_reverse {u v : V} (p : G.Walk u v) :
    p.reverse.stepCount = p.stepCount := by
  induction p with | nil _ => rfl | consFwd _ _ _ _ ih | consBwd _ _ _ _ ih => simp [ih]

/-- List of vertices visited in order by a combinatorial walk `p : G.Walk u v`. -/
def Walk.support : ∀ {u v : V}, G.Walk u v → List V
  | u, _, .nil _ => [u]
  | u, _, .consFwd _ _ _ p | u, _, .consBwd _ _ _ p => u :: p.support
lemma Walk.support_def {u v : V} (p : G.Walk u v) : p.support = match p with
    | .nil w => [w]
    | .consFwd (u := w) _ _ _ q | .consBwd (u := w) _ _ _ q => w :: q.support := by cases p <;> rfl
@[simp, grind =] lemma Walk.support_nil (u : V) : (Walk.nil (G := G) u).support = [u] := rfl
@[simp, grind =] lemma Walk.support_consFwd {u v w : V} (e : BEdge) (hs : G.src e = u)
    (ht : G.tgt e = v) (p : G.Walk v w) : (Walk.consFwd e hs ht p).support = u :: p.support := rfl
@[simp, grind =] lemma Walk.support_consBwd {u v w : V} (e : BEdge) (ht : G.tgt e = u)
    (hs : G.src e = v) (p : G.Walk v w) : (Walk.consBwd e ht hs p).support = u :: p.support := rfl
@[simp, grind =] lemma Walk.length_support {u v : V} (p : G.Walk u v) :
    p.support.length = p.stepCount + 1 := by
  induction p with | nil _ => rfl | consFwd _ _ _ _ ih | consBwd _ _ _ _ ih => simp [ih]
lemma Walk.start_mem_support {u v : V} (p : G.Walk u v) : u ∈ p.support := by cases p <;> simp
lemma Walk.end_mem_support {u v : V} (p : G.Walk u v) : v ∈ p.support := by
  induction p with | nil _ => simp | consFwd _ _ _ _ ih | consBwd _ _ _ _ ih => simp [ih]

/-- List of bounded edges traversed in order by a combinatorial walk `p : G.Walk u v`. -/
def Walk.edges : ∀ {u v : V}, G.Walk u v → List BEdge
  | _, _, .nil _ => []
  | _, _, .consFwd e _ _ p | _, _, .consBwd e _ _ p => e :: p.edges
lemma Walk.edges_def {u v : V} (p : G.Walk u v) : p.edges = match p with
    | .nil _ => [] | .consFwd e _ _ q | .consBwd e _ _ q => e :: q.edges := by cases p <;> rfl
@[simp, grind =] lemma Walk.edges_nil (u : V) : (Walk.nil (G := G) u).edges = [] := rfl
@[simp, grind =] lemma Walk.edges_consFwd {u v w : V} (e : BEdge) (hs : G.src e = u)
    (ht : G.tgt e = v) (p : G.Walk v w) : (Walk.consFwd e hs ht p).edges = e :: p.edges := rfl
@[simp, grind =] lemma Walk.edges_consBwd {u v w : V} (e : BEdge) (ht : G.tgt e = u)
    (hs : G.src e = v) (p : G.Walk v w) : (Walk.consBwd e ht hs p).edges = e :: p.edges := rfl
@[simp, grind =] lemma Walk.edges_append {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    (p.append q).edges = p.edges ++ q.edges := by
  induction p with | nil _ => rfl | consFwd _ _ _ _ ih | consBwd _ _ _ _ ih => simp [ih]
@[simp, grind =] lemma Walk.edges_reverse {u v : V} (p : G.Walk u v) :
    p.reverse.edges = p.edges.reverse := by
  induction p with | nil _ => rfl | consFwd _ _ _ _ ih | consBwd _ _ _ _ ih => simp [ih]
@[simp, grind =] lemma Walk.length_edges {u v : V} (p : G.Walk u v) :
    p.edges.length = p.stepCount := by
  induction p with | nil _ => rfl | consFwd _ _ _ _ ih | consBwd _ _ _ _ ih => simp [ih]

lemma Walk.endpoints_mem_support_of_mem_edges {u v : V} (p : G.Walk u v) {e : BEdge}
    (he : e ∈ p.edges) : G.src e ∈ p.support ∧ G.tgt e ∈ p.support := by
  induction p with
  | nil _ => simp at he
  | consFwd e' hs ht q ih =>
    rcases List.mem_cons.mp he with rfl | hq
    · exact ⟨hs ▸ List.mem_cons_self, List.mem_cons_of_mem _ (ht ▸ q.start_mem_support)⟩
    · exact ⟨List.mem_cons_of_mem _ (ih hq).1, List.mem_cons_of_mem _ (ih hq).2⟩
  | consBwd e' ht hs q ih =>
    rcases List.mem_cons.mp he with rfl | hq
    · exact ⟨List.mem_cons_of_mem _ (hs ▸ q.start_mem_support), ht ▸ List.mem_cons_self⟩
    · exact ⟨List.mem_cons_of_mem _ (ih hq).1, List.mem_cons_of_mem _ (ih hq).2⟩

lemma Walk.length_eq_sum_edges {u v : V} (p : G.Walk u v) :
    p.length = (p.edges.map G.edgeLen).sum := by
  induction p with | nil _ => rfl | consFwd _ _ _ _ ih | consBwd _ _ _ _ ih => simp [ih]

/-- A combinatorial walk is vertex-simple if no vertex is visited twice (`p.support.Nodup`). -/
def Walk.IsSimple {u v : V} (p : G.Walk u v) : Prop := p.support.Nodup
lemma Walk.isSimple_def {u v : V} (p : G.Walk u v) : p.IsSimple = p.support.Nodup := rfl
@[simp, grind =] lemma Walk.isSimple_iff {u v : V} (p : G.Walk u v) :
    p.IsSimple ↔ p.support.Nodup := Iff.rfl

/-- Every vertex-simple walk is also edge-simple (`p.edges.Nodup`). -/
theorem Walk.IsSimple.edges_nodup {u v : V} {p : G.Walk u v} (hp : p.IsSimple) :
    p.edges.Nodup := by
  induction p with
  | nil _ => simp
  | consFwd e hs _ q ih =>
    rw [isSimple_iff, support_consFwd, List.nodup_cons] at hp
    exact List.nodup_cons.mpr
      ⟨fun he ↦ hp.1 (hs ▸ (q.endpoints_mem_support_of_mem_edges he).1), ih hp.2⟩
  | consBwd e ht _ q ih =>
    rw [isSimple_iff, support_consBwd, List.nodup_cons] at hp
    exact List.nodup_cons.mpr
      ⟨fun he ↦ hp.1 (ht ▸ (q.endpoints_mem_support_of_mem_edges he).2), ih hp.2⟩

/-- On a graph with finitely many vertices, a simple walk satisfies `p.stepCount + 1 ≤ card V`. -/
theorem Walk.IsSimple.stepCount_succ_le_card_vertex [Fintype V] {u v : V} {p : G.Walk u v}
    (hp : p.IsSimple) : p.stepCount + 1 ≤ Fintype.card V := by
  rw [← p.length_support]; exact hp.length_le_card

/-- On a graph with finitely many vertices, a simple walk satisfies `p.stepCount ≤ card V`. -/
theorem Walk.IsSimple.stepCount_le_card_vertex [Fintype V] {u v : V} {p : G.Walk u v}
    (hp : p.IsSimple) : p.stepCount ≤ Fintype.card V :=
  (Nat.le_succ _).trans hp.stepCount_succ_le_card_vertex

/-- On a graph with finitely many edges, a simple walk satisfies `p.stepCount ≤ card BEdge`. -/
theorem Walk.IsSimple.stepCount_le_card_edge [Fintype BEdge] {u v : V} {p : G.Walk u v}
    (hp : p.IsSimple) : p.stepCount ≤ Fintype.card BEdge := by
  rw [← p.length_edges]; exact hp.edges_nodup.length_le_card

private lemma Walk.exists_suffix_of_mem_support {u v w : V} (p : G.Walk w v) (hu : u ∈ p.support) :
    ∃ s : G.Walk u v, s.support <:+ p.support ∧ s.length ≤ p.length ∧
      s.stepCount ≤ p.stepCount := by
  induction p with
  | nil _ =>
    rcases List.mem_singleton.mp hu with rfl; exact ⟨.nil u, List.suffix_rfl, le_rfl, le_rfl⟩
  | consFwd e hs ht q ih =>
    rcases List.mem_cons.mp hu with rfl | hq
    · exact ⟨.consFwd e hs ht q, List.suffix_rfl, le_rfl, le_rfl⟩
    · obtain ⟨s, h1, h2, h3⟩ := ih hq
      exact ⟨s, h1.trans (List.suffix_cons _ _),
        h2.trans (le_add_of_nonneg_left (G.edgeLen_nonneg e)), h3.trans (Nat.le_succ _)⟩
  | consBwd e ht hs q ih =>
    rcases List.mem_cons.mp hu with rfl | hq
    · exact ⟨.consBwd e ht hs q, List.suffix_rfl, le_rfl, le_rfl⟩
    · obtain ⟨s, h1, h2, h3⟩ := ih hq
      exact ⟨s, h1.trans (List.suffix_cons _ _),
        h2.trans (le_add_of_nonneg_left (G.edgeLen_nonneg e)), h3.trans (Nat.le_succ _)⟩

private lemma walk_simplify_step {a b v : V} (e : BEdge) (step : G.Walk b v → G.Walk a v)
    (hlen : ∀ q, (step q).length = G.edgeLen e + q.length)
    (hcnt : ∀ q, (step q).stepCount = q.stepCount + 1)
    (hsup : ∀ q, (step q).support = a :: q.support) (r : G.Walk b v)
    (ih : ∃ r' : G.Walk b v, r'.IsSimple ∧ r'.length ≤ r.length ∧ r'.stepCount ≤ r.stepCount ∧
      (¬ r.IsSimple → r'.length < r.length)) :
    ∃ q : G.Walk a v, q.IsSimple ∧ q.length ≤ (step r).length ∧
      q.stepCount ≤ (step r).stepCount ∧ (¬ (step r).IsSimple → q.length < (step r).length) := by
  have hpick : ∃ r' : G.Walk b v, r'.IsSimple ∧ r'.length ≤ r.length ∧
      r'.stepCount ≤ r.stepCount ∧ (r' = r ∨ r'.length < r.length) := by
    by_cases hr : r.IsSimple
    · exact ⟨r, hr, le_rfl, le_rfl, Or.inl rfl⟩
    · obtain ⟨r', h1, h2, h3, h4⟩ := ih; exact ⟨r', h1, h2, h3, Or.inr (h4 hr)⟩
  obtain ⟨r', hs', hl', hc', hmode⟩ := hpick
  by_cases ha : a ∈ r'.support
  · obtain ⟨s, hsuf, hls, hcs⟩ := r'.exists_suffix_of_mem_support ha
    have hlt : s.length < (step r).length := by rw [hlen]; linarith [G.edgeLen_pos e]
    exact ⟨s, hs'.sublist hsuf.sublist, hlt.le,
      (hcs.trans hc').trans (by rw [hcnt]; exact Nat.le_succ _), fun _ ↦ hlt⟩
  · have hsimp : (step r').IsSimple := by
      rw [Walk.isSimple_iff, hsup]; exact List.nodup_cons.mpr ⟨ha, hs'⟩
    refine ⟨step r', hsimp, by rw [hlen, hlen]; linarith,
      by rw [hcnt, hcnt]; exact Nat.succ_le_succ hc', fun hnot ↦ ?_⟩
    rcases hmode with rfl | hlt
    · exact absurd hsimp hnot
    · rw [hlen, hlen]; linarith

/-- Loop erasure: every combinatorial walk `p : G.Walk u v` shortens to a vertex-simple (hence also
edge-simple) walk `q : G.Walk u v` with `q.length ≤ p.length`, `q.stepCount ≤ p.stepCount`, and
strict inequality `q.length < p.length` whenever `p` repeats a vertex (`¬ p.IsSimple`). -/
theorem exists_simple_walk_le {u v : V} (p : G.Walk u v) :
    ∃ q : G.Walk u v, q.IsSimple ∧ q.length ≤ p.length ∧ q.stepCount ≤ p.stepCount ∧
      (¬ p.IsSimple → q.length < p.length) := by
  induction p with
  | nil z =>
    exact ⟨.nil z, List.nodup_singleton z, le_rfl, le_rfl,
      fun h ↦ absurd (List.nodup_singleton z) h⟩
  | consFwd e hs ht r ih =>
    exact walk_simplify_step e (.consFwd e hs ht) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) r ih
  | consBwd e ht hs r ih =>
    exact walk_simplify_step e (.consBwd e ht hs) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) r ih

end WalkBasics

section ShortestWalks
variable (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected]

/-- A walk `p : G.Walk u w` is shortest if `p.length = dist (.vertex u) (.vertex w)`. -/
def IsShortestWalk {u w : V} (p : G.Walk u w) : Prop :=
  p.length = dist (Point.vertex u : G.Point) (.vertex w)
lemma isShortestWalk_def {u w : V} (p : G.Walk u w) :
    G.IsShortestWalk p = (p.length = dist (Point.vertex u : G.Point) (.vertex w)) := rfl
@[simp, grind =] lemma isShortestWalk_iff {u w : V} (p : G.Walk u w) :
    G.IsShortestWalk p ↔ p.length = dist (Point.vertex u : G.Point) (.vertex w) := Iff.rfl

/-- Every shortest combinatorial walk is vertex-simple (`p.IsSimple`). -/
theorem IsShortestWalk.isSimple {u w : V} {p : G.Walk u w} (hp : G.IsShortestWalk p) :
    p.IsSimple := by
  by_contra hnot; obtain ⟨q, _, _, _, hlt⟩ := exists_simple_walk_le p
  have h2 : p.length = dist (Point.vertex u : G.Point) (.vertex w) := hp
  linarith [hlt hnot, G.dist_vertex_le_walk_length q]

/-- Reversing a shortest combinatorial walk yields a shortest combinatorial walk. -/
theorem IsShortestWalk.reverse {u w : V} {p : G.Walk u w} (hp : G.IsShortestWalk p) :
    G.IsShortestWalk p.reverse := by
  rw [isShortestWalk_iff, Walk.length_reverse, dist_comm]; exact hp

/-- On a walk-preconnected graph with finitely many bounded edges, every pair of vertices is joined
by a shortest combinatorial walk `p : G.Walk u w` with `p.length = dist (.vertex u) (.vertex w)`. -/
theorem exists_walk_length_eq_dist [Finite BEdge] (u w : V) :
    ∃ p : G.Walk u w, G.IsShortestWalk p := by
  classical
  cases nonempty_fintype BEdge
  let S (z : V) : Set ℝ := {L : ℝ | ∃ p : G.Walk u z, p.IsSimple ∧ p.length = L}
  have hS_ne : ∀ z : V, (S z).Nonempty := fun z ↦ by
    obtain ⟨p⟩ := (Fact.out : G.IsPreconnected) u z
    obtain ⟨q, hq, _, _, _⟩ := exists_simple_walk_le p; exact ⟨q.length, q, hq, rfl⟩
  have hS_fin : ∀ z : V, (S z).Finite := fun z ↦
    ((Set.finite_univ : (Set.univ : Set (Finset BEdge)).Finite).image
      (fun A : Finset BEdge ↦ ∑ e ∈ A, G.edgeLen e)).subset fun L ⟨p, hp, hL⟩ ↦
      ⟨p.edges.toFinset, Set.mem_univ _, by
        dsimp only; rw [← hL, p.length_eq_sum_edges, List.sum_toFinset G.edgeLen hp.edges_nodup]⟩
  let d (z : V) : ℝ := ((hS_fin z).toFinset).min' (by simpa using hS_ne z)
  have hd_mem : ∀ z : V, ∃ p : G.Walk u z, p.IsSimple ∧ p.length = d z := fun z ↦
    (hS_fin z).mem_toFinset.mp (Finset.min'_mem _ _)
  have hd_le : ∀ {z : V} (p : G.Walk u z), d z ≤ p.length := fun {z} p ↦ by
    obtain ⟨q, hq, hle, _, _⟩ := exists_simple_walk_le p
    exact (Finset.min'_le _ q.length ((hS_fin z).mem_toFinset.mpr ⟨q, hq, rfl⟩)).trans hle
  have hdu0 : d u = 0 := le_antisymm (by simpa using hd_le (.nil u)) (by
    obtain ⟨p, _, hp⟩ := hd_mem u; rw [← hp]; exact p.length_nonneg)
  have htri_fwd : ∀ e, d (G.tgt e) ≤ d (G.src e) + G.edgeLen e := fun e ↦ by
    obtain ⟨p, _, hp⟩ := hd_mem (G.src e)
    simpa [hp, add_comm] using hd_le (p.append (.consFwd e rfl rfl (.nil _)))
  have htri_bwd : ∀ e, d (G.src e) ≤ d (G.tgt e) + G.edgeLen e := fun e ↦ by
    obtain ⟨p, _, hp⟩ := hd_mem (G.tgt e)
    simpa [hp, add_comm] using hd_le (p.append (.consBwd e rfl rfl (.nil _)))
  let fE (e : BEdge) (t : ℝ) := min (d (G.src e) + t) (d (G.tgt e) + (G.edgeLen e - t))
  let fR (r : Ray) (t : ℝ) := d (G.rayOrigin r) + t
  have hle := G.le_dist_of_mkFun d fE fR
    (fun e ↦ by simp only [fE, add_zero, sub_zero]; exact min_eq_left (htri_bwd e))
    (fun e ↦ by simp only [fE, sub_self, add_zero]; exact min_eq_right (htri_fwd e))
    (fun r ↦ by simp [fR]) (fun e s _ t _ ↦ abs_tent_sub_le _ _ _ s t)
    (fun r s _ t _ ↦ by dsimp only [fR]; rw [add_sub_add_left_eq_sub]) (.vertex u) (.vertex w)
  simp only [mkFun_vertex, hdu0, sub_zero] at hle
  obtain ⟨p, _, hp⟩ := hd_mem w
  exact ⟨p, le_antisymm (hp ▸ hle) (G.dist_vertex_le_walk_length p)⟩

omit [Fact G.IsPreconnected] in
private noncomputable def segEdgeWalk (e : BEdge) {s t : ℝ} (hs : s ∈ Set.Icc 0 (G.edgeLen e))
    (ht : t ∈ Set.Icc 0 (G.edgeLen e)) {x y : G.Point} (hx : G.edgeMap e s = x)
    (hy : G.edgeMap e t = y) : G.SegWalk x y :=
  (SegWalk.edgeSeg e s t hs ht (.nil _)).cast hx hy

omit [Fact G.IsPreconnected] in
private lemma length_segEdgeWalk (e : BEdge) {s t : ℝ} (hs : s ∈ Set.Icc 0 (G.edgeLen e))
    (ht : t ∈ Set.Icc 0 (G.edgeLen e)) {x y : G.Point} (hx : G.edgeMap e s = x)
    (hy : G.edgeMap e t = y) : (G.segEdgeWalk e hs ht hx hy).length = |t - s| := by
  dsimp only [segEdgeWalk]; rw [SegWalk.length_cast, SegWalk.length_edgeSeg, SegWalk.length_nil]
  ring

omit [Fact G.IsPreconnected] in
private noncomputable def segRayWalk (r : Ray) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    {x y : G.Point} (hx : G.rayMap r s = x) (hy : G.rayMap r t = y) : G.SegWalk x y :=
  (SegWalk.raySeg r s t hs ht (.nil _)).cast hx hy

omit [Fact G.IsPreconnected] in
private lemma length_segRayWalk (r : Ray) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    {x y : G.Point} (hx : G.rayMap r s = x) (hy : G.rayMap r t = y) :
    (G.segRayWalk r hs ht hx hy).length = |t - s| := by
  dsimp only [segRayWalk]; rw [SegWalk.length_cast, SegWalk.length_raySeg, SegWalk.length_nil]; ring

private lemma exists_segWalk_symm {x y : G.Point}
    (h : ∃ γ : G.SegWalk y x, γ.length = dist y x) :
    ∃ γ : G.SegWalk x y, γ.length = dist x y :=
  let ⟨γ, hγ⟩ := h; ⟨γ.reverse, by rw [SegWalk.length_reverse, hγ, dist_comm]⟩

private lemma exists_segWalk_to_openEdge {x : G.Point} (e : BEdge) (hx : x ∉ G.openEdgeSet e)
    (t : Set.Ioo (0 : ℝ) (G.edgeLen e))
    (hsrc : ∃ γ : G.SegWalk x (.vertex (G.src e)), γ.length = dist x (.vertex (G.src e)))
    (htgt : ∃ γ : G.SegWalk x (.vertex (G.tgt e)), γ.length = dist x (.vertex (G.tgt e))) :
    ∃ γ : G.SegWalk x (.edge e t), γ.length = dist x (.edge e t) := by
  have ht : t.val ∈ Set.Icc 0 (G.edgeLen e) := Set.Ioo_subset_Icc_self t.property
  have htent := G.geodesicDist_edgeMap_eq_min x e hx ht
  rw [G.edgeMap_coe_Ioo e t, geodesicDist_def, geodesicDist_def, geodesicDist_def] at htent
  rcases min_choice (dist x (.vertex (G.src e)) + t.val)
      (dist x (.vertex (G.tgt e)) + (G.edgeLen e - t.val)) with hm | hm
  · obtain ⟨γ, hγ⟩ := hsrc
    refine ⟨γ.append (G.segEdgeWalk e (Set.left_mem_Icc.mpr (G.edgeLen_nonneg e)) ht
      (G.edgeMap_zero e) (G.edgeMap_coe_Ioo e t)), ?_⟩
    rw [SegWalk.length_append, hγ, G.length_segEdgeWalk, sub_zero, abs_of_pos t.property.1, htent,
        hm]
  · obtain ⟨γ, hγ⟩ := htgt
    refine ⟨γ.append (G.segEdgeWalk e (Set.right_mem_Icc.mpr (G.edgeLen_nonneg e)) ht
      (G.edgeMap_edgeLen e) (G.edgeMap_coe_Ioo e t)), ?_⟩
    rw [SegWalk.length_append, hγ, G.length_segEdgeWalk, abs_sub_comm,
      abs_of_pos (sub_pos.mpr t.property.2), htent, hm]

private lemma exists_segWalk_to_openRay {x : G.Point} (r : Ray) (hx : x ∉ G.openRaySet r)
    (t : Set.Ioi (0 : ℝ))
    (hor : ∃ γ : G.SegWalk x (.vertex (G.rayOrigin r)),
      γ.length = dist x (.vertex (G.rayOrigin r))) :
    ∃ γ : G.SegWalk x (.ray r t), γ.length = dist x (.ray r t) := by
  have hray := G.geodesicDist_rayMap_eq_add x r hx t.property.le
  rw [G.rayMap_coe_Ioi r t, geodesicDist_def, geodesicDist_def] at hray
  obtain ⟨γ, hγ⟩ := hor
  refine ⟨γ.append (G.segRayWalk r le_rfl t.property.le (G.rayMap_zero r)
      (G.rayMap_coe_Ioi r t)), ?_⟩
  rw [SegWalk.length_append, hγ, G.length_segRayWalk, sub_zero, abs_of_pos t.property, hray]

private lemma exists_segWalk_vertex_point [Finite BEdge] (u : V) (y : G.Point) :
    ∃ γ : G.SegWalk (.vertex u) y, γ.length = dist (Point.vertex u : G.Point) y := by
  have hvv : ∀ w : V, ∃ γ : G.SegWalk (.vertex u) (.vertex w),
      γ.length = dist (Point.vertex u : G.Point) (.vertex w) := fun w ↦ by
    obtain ⟨p, hp⟩ := G.exists_walk_length_eq_dist u w
    exact ⟨p.toSegWalk, by simpa [G.isShortestWalk_iff] using hp⟩
  cases y with
  | vertex w => exact hvv w
  | edge e t =>
    exact G.exists_segWalk_to_openEdge e
      (Set.disjoint_left.mp (G.disjoint_vertexSet_openEdgeSet e) (G.vertex_mem_vertexSet u))
      t (hvv (G.src e)) (hvv (G.tgt e))
  | ray r t =>
    exact G.exists_segWalk_to_openRay r
      (Set.disjoint_left.mp (G.disjoint_vertexSet_openRaySet r) (G.vertex_mem_vertexSet u))
      t (hvv (G.rayOrigin r))

private lemma exists_segWalk_same_edge_le [Finite BEdge] (e : BEdge)
    {s t : Set.Ioo (0 : ℝ) (G.edgeLen e)} (hle : s.val ≤ t.val) :
    ∃ γ : G.SegWalk (.edge e s) (.edge e t),
      γ.length = dist (Point.edge e s : G.Point) (.edge e t) := by
  have hs := Set.Ioo_subset_Icc_self s.property; have ht := Set.Ioo_subset_Icc_self t.property
  have hmin := G.dist_edgeMap_eq_min e hs ht
  rw [G.edgeMap_coe_Ioo e s, G.edgeMap_coe_Ioo e t] at hmin
  rcases min_choice |t.val - s.val| (G.edgeLen e - |t.val - s.val| +
      dist (Point.vertex (G.src e) : G.Point) (.vertex (G.tgt e))) with hm | hm
  · exact ⟨G.segEdgeWalk e hs ht (G.edgeMap_coe_Ioo e s) (G.edgeMap_coe_Ioo e t),
      by rw [G.length_segEdgeWalk, hmin, hm]⟩
  · obtain ⟨p, hp⟩ := G.exists_walk_length_eq_dist (G.src e) (G.tgt e)
    refine ⟨(G.segEdgeWalk e hs (Set.left_mem_Icc.mpr (G.edgeLen_nonneg e))
      (G.edgeMap_coe_Ioo e s) (G.edgeMap_zero e)).append (p.toSegWalk.append
      (G.segEdgeWalk e (Set.right_mem_Icc.mpr (G.edgeLen_nonneg e)) ht
      (G.edgeMap_edgeLen e) (G.edgeMap_coe_Ioo e t))), ?_⟩
    rw [SegWalk.length_append, SegWalk.length_append, G.length_segEdgeWalk,
      G.length_segEdgeWalk, Walk.length_toSegWalk, (G.isShortestWalk_iff p).mp hp, hmin, hm,
      zero_sub, abs_neg, abs_of_pos s.property.1, abs_sub_comm t.val (G.edgeLen e),
      abs_of_pos (sub_pos.mpr t.property.2), abs_of_nonneg (sub_nonneg.mpr hle)]; ring

/-- On a walk-preconnected graph with finitely many bounded edges, every pair of points `x, y` is
joined by a shortest piecewise segment walk `γ : G.SegWalk x y` with `γ.length = dist x y`. -/
theorem exists_segWalk_length_eq_dist [Finite BEdge] (x y : G.Point) :
    ∃ γ : G.SegWalk x y, γ.length = dist x y := by
  cases x with
  | vertex u => exact G.exists_segWalk_vertex_point u y
  | ray r s =>
    by_cases hy : y ∈ G.openRaySet r
    · rcases hy with ⟨t, rfl⟩
      refine ⟨G.segRayWalk r s.property.le t.property.le (G.rayMap_coe_Ioi r s)
          (G.rayMap_coe_Ioi r t), ?_⟩
      have h := G.dist_rayMap_eq_abs_sub r s.property.le t.property.le
      rw [G.rayMap_coe_Ioi r s, G.rayMap_coe_Ioi r t] at h; rw [G.length_segRayWalk, h]
    · exact G.exists_segWalk_symm (G.exists_segWalk_to_openRay r hy s
        (G.exists_segWalk_symm (G.exists_segWalk_vertex_point (G.rayOrigin r) y)))
  | edge e s =>
    cases y with
    | vertex w => exact G.exists_segWalk_symm (G.exists_segWalk_vertex_point w (.edge e s))
    | ray r t =>
      exact G.exists_segWalk_to_openRay r
        (Set.disjoint_left.mp (G.disjoint_openEdgeSet_openRaySet e r) (G.edge_mem_openEdgeSet e s))
        t (G.exists_segWalk_symm (G.exists_segWalk_vertex_point (G.rayOrigin r) (.edge e s)))
    | edge e' t =>
      by_cases he : e = e'
      · subst he
        rcases le_total s.val t.val with hle | hle
        · exact G.exists_segWalk_same_edge_le e hle
        · exact G.exists_segWalk_symm (G.exists_segWalk_same_edge_le e hle)
      · exact G.exists_segWalk_to_openEdge e'
          (Set.disjoint_left.mp (G.disjoint_openEdgeSet he) (G.edge_mem_openEdgeSet e s)) t
          (G.exists_segWalk_symm (G.exists_segWalk_vertex_point (G.src e') (.edge e s)))
          (G.exists_segWalk_symm (G.exists_segWalk_vertex_point (G.tgt e') (.edge e s)))

/-- When `BEdge` is finite, `dist x y` is the least element of `G.walkLengths x y`. -/
theorem isLeast_walkLengths_dist [Finite BEdge] (x y : G.Point) :
    IsLeast (G.walkLengths x y) (dist x y) := by
  obtain ⟨γ, hγ⟩ := G.exists_segWalk_length_eq_dist x y
  exact ⟨⟨γ, hγ⟩, by rintro _ ⟨γ', rfl⟩; exact G.dist_le_segWalk_length γ'⟩

end ShortestWalks
end LoopErasureAndShortestWalks

/-! ### 3. Edge and Binary-Chain Geodesic Extrema -/

section EdgeAndChainExtrema
variable {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected]

/-- Geodesic edge maximum `M_{v₀}(e) = (d(v₀, src e) + d(v₀, tgt e) + ℓ_e) / 2`. -/
noncomputable def geodesicEdgeMax (v₀ : V) (e : BEdge) : ℝ :=
  (dist (Point.vertex v₀ : G.Point) (.vertex (G.src e)) +
    dist (Point.vertex v₀ : G.Point) (.vertex (G.tgt e)) + G.edgeLen e) / 2
lemma geodesicEdgeMax_def (v₀ : V) (e : BEdge) : G.geodesicEdgeMax v₀ e =
    (dist (Point.vertex v₀ : G.Point) (.vertex (G.src e)) +
      dist (Point.vertex v₀ : G.Point) (.vertex (G.tgt e)) + G.edgeLen e) / 2 := rfl

/-- Geodesic edge minimum `m_{v₀}(e) = min (d(v₀, src e)) (d(v₀, tgt e))`. -/
noncomputable def geodesicEdgeMin (v₀ : V) (e : BEdge) : ℝ :=
  min (dist (Point.vertex v₀ : G.Point) (.vertex (G.src e)))
    (dist (Point.vertex v₀ : G.Point) (.vertex (G.tgt e)))
lemma geodesicEdgeMin_def (v₀ : V) (e : BEdge) : G.geodesicEdgeMin v₀ e =
    min (dist (Point.vertex v₀ : G.Point) (.vertex (G.src e)))
      (dist (Point.vertex v₀ : G.Point) (.vertex (G.tgt e))) := rfl

/-- Peak parameter `t*(e) = (d(v₀, tgt e) - d(v₀, src e) + ℓ_e) / 2 ∈ [0, ℓ_e]`. -/
noncomputable def geodesicEdgePeakParam (v₀ : V) (e : BEdge) : ℝ :=
  (dist (Point.vertex v₀ : G.Point) (.vertex (G.tgt e)) -
    dist (Point.vertex v₀ : G.Point) (.vertex (G.src e)) + G.edgeLen e) / 2
lemma geodesicEdgePeakParam_def (v₀ : V) (e : BEdge) : G.geodesicEdgePeakParam v₀ e =
    (dist (Point.vertex v₀ : G.Point) (.vertex (G.tgt e)) -
      dist (Point.vertex v₀ : G.Point) (.vertex (G.src e)) + G.edgeLen e) / 2 := rfl

private lemma min_le_avg (x y : ℝ) : min x y ≤ (x + y) / 2 := by
  linarith [min_le_left x y, min_le_right x y]

lemma abs_dist_src_sub_tgt_le (v₀ : V) (e : BEdge) :
    |dist (Point.vertex v₀ : G.Point) (.vertex (G.src e)) -
      dist (Point.vertex v₀ : G.Point) (.vertex (G.tgt e))| ≤ G.edgeLen e :=
  (G.abs_geodesicDist_sub_le (.vertex v₀) (.vertex (G.src e)) (.vertex (G.tgt e))).trans
    (G.dist_src_tgt_le_edgeLen e)
lemma geodesicEdgeMin_nonneg (v₀ : V) (e : BEdge) : 0 ≤ G.geodesicEdgeMin v₀ e :=
  le_min dist_nonneg dist_nonneg

/-- Strict separation `m_{v₀}(e) < M_{v₀}(e)` for every bounded edge `e` (since `0 < ℓ_e`). -/
theorem geodesicEdgeMin_lt_geodesicEdgeMax (v₀ : V) (e : BEdge) :
    G.geodesicEdgeMin v₀ e < G.geodesicEdgeMax v₀ e := by
  rw [geodesicEdgeMin_def, geodesicEdgeMax_def]
  exact (min_le_avg _ _).trans_lt (by linarith [G.edgeLen_pos e])
lemma geodesicEdgeMax_pos (v₀ : V) (e : BEdge) : 0 < G.geodesicEdgeMax v₀ e :=
  (G.geodesicEdgeMin_nonneg v₀ e).trans_lt (G.geodesicEdgeMin_lt_geodesicEdgeMax v₀ e)

/-- The peak parameter `G.geodesicEdgePeakParam v₀ e` always lies in `[0, G.edgeLen e]`. -/
theorem geodesicEdgePeakParam_mem_Icc (v₀ : V) (e : BEdge) :
    G.geodesicEdgePeakParam v₀ e ∈ Set.Icc 0 (G.edgeLen e) := by
  have habs := abs_le.mp (G.abs_dist_src_sub_tgt_le v₀ e)
  rw [geodesicEdgePeakParam_def, Set.mem_Icc]; constructor <;> linarith

/-- Along any bounded edge `e`, `f_{v₀}(edgeMap e t) ≤ geodesicEdgeMax v₀ e` for all `t : ℝ`. -/
theorem geodesicDist_edgeMap_le_geodesicEdgeMax (v₀ : V) (e : BEdge) (t : ℝ) :
    G.geodesicDist (.vertex v₀) (G.edgeMap e t) ≤ G.geodesicEdgeMax v₀ e := by
  rw [← G.edgeMap_clamp e t]
  have ht' : max 0 (min (G.edgeLen e) t) ∈ Set.Icc 0 (G.edgeLen e) :=
    ⟨le_max_left _ _, max_le (G.edgeLen_nonneg e) (min_le_left _ _)⟩
  rw [G.geodesicDist_vertex_edgeMap_eq_min v₀ e ht', geodesicEdgeMax_def, geodesicDist_def,
    geodesicDist_def]
  exact (min_le_avg _ _).trans_eq (by ring)

/-- Along any bounded edge `e`, `geodesicEdgeMin v₀ e ≤ f_{v₀}(edgeMap e t)` for all `t : ℝ`. -/
theorem geodesicEdgeMin_le_geodesicDist_edgeMap (v₀ : V) (e : BEdge) (t : ℝ) :
    G.geodesicEdgeMin v₀ e ≤ G.geodesicDist (.vertex v₀) (G.edgeMap e t) := by
  rw [← G.edgeMap_clamp e t]
  have ht' : max 0 (min (G.edgeLen e) t) ∈ Set.Icc 0 (G.edgeLen e) :=
    ⟨le_max_left _ _, max_le (G.edgeLen_nonneg e) (min_le_left _ _)⟩
  rw [G.geodesicDist_vertex_edgeMap_eq_min v₀ e ht', geodesicEdgeMin_def, geodesicDist_def,
    geodesicDist_def]
  exact le_min (le_trans (min_le_left _ _) (le_add_of_nonneg_right ht'.1))
    (le_trans (min_le_right _ _) (le_add_of_nonneg_right (sub_nonneg.mpr ht'.2)))

/-- `G.geodesicDist (.vertex v₀)` attains `G.geodesicEdgeMax v₀ e` at `G.geodesicEdgePeakParam`. -/
@[simp, grind =] theorem geodesicDist_edgeMap_peakParam (v₀ : V) (e : BEdge) :
    G.geodesicDist (.vertex v₀) (G.edgeMap e (G.geodesicEdgePeakParam v₀ e)) =
      G.geodesicEdgeMax v₀ e := by
  rw [G.geodesicDist_vertex_edgeMap_eq_min v₀ e (G.geodesicEdgePeakParam_mem_Icc v₀ e),
    geodesicEdgePeakParam_def, geodesicEdgeMax_def, geodesicDist_def, geodesicDist_def]
  set a := dist (Point.vertex v₀ : G.Point) (.vertex (G.src e))
  set b := dist (Point.vertex v₀ : G.Point) (.vertex (G.tgt e)); set L := G.edgeLen e
  rw [show a + (b - a + L) / 2 = (a + b + L) / 2 by ring,
    show b + (L - (b - a + L) / 2) = (a + b + L) / 2 by ring, min_self]

/-- On `G.closedEdgeSet e`, `G.geodesicDist (.vertex v₀)` attains its greatest value
`G.geodesicEdgeMax v₀ e`. -/
theorem isGreatest_geodesicDist_closedEdgeSet (v₀ : V) (e : BEdge) :
    IsGreatest (G.geodesicDist (.vertex v₀) '' G.closedEdgeSet e) (G.geodesicEdgeMax v₀ e) :=
  ⟨⟨G.edgeMap e (G.geodesicEdgePeakParam v₀ e),
      ⟨_, G.geodesicEdgePeakParam_mem_Icc v₀ e, rfl⟩, G.geodesicDist_edgeMap_peakParam v₀ e⟩,
    fun _ ⟨_, ⟨t, _, rfl⟩, ht⟩ ↦ ht ▸ G.geodesicDist_edgeMap_le_geodesicEdgeMax v₀ e t⟩

/-- On `G.closedEdgeSet e`, `G.geodesicDist (.vertex v₀)` attains its least value
`G.geodesicEdgeMin v₀ e` at an endpoint of `e`. -/
theorem isLeast_geodesicDist_closedEdgeSet (v₀ : V) (e : BEdge) :
    IsLeast (G.geodesicDist (.vertex v₀) '' G.closedEdgeSet e) (G.geodesicEdgeMin v₀ e) := by
  refine ⟨?_, fun _ ⟨_, ⟨t, _, rfl⟩, ht⟩ ↦ ht ▸ G.geodesicEdgeMin_le_geodesicDist_edgeMap v₀ e t⟩
  rcases min_choice (dist (Point.vertex v₀ : G.Point) (.vertex (G.src e)))
      (dist (Point.vertex v₀ : G.Point) (.vertex (G.tgt e))) with h | h
  · exact ⟨.vertex (G.src e), ⟨0, ⟨le_rfl, G.edgeLen_nonneg e⟩, G.edgeMap_zero e⟩, by
      rw [geodesicEdgeMin_def, h, geodesicDist_def]⟩
  · exact ⟨.vertex (G.tgt e), ⟨G.edgeLen e, ⟨G.edgeLen_nonneg e, le_rfl⟩, G.edgeMap_edgeLen e⟩, by
      rw [geodesicEdgeMin_def, h, geodesicDist_def]⟩

/-- `1`-Lipschitz dependence of `G.geodesicEdgeMax` on the base vertex `v₀`. -/
theorem abs_geodesicEdgeMax_sub_le (v₁ v₂ : V) (e : BEdge) :
    |G.geodesicEdgeMax v₁ e - G.geodesicEdgeMax v₂ e| ≤
      dist (Point.vertex v₁ : G.Point) (.vertex v₂) := by
  rw [geodesicEdgeMax_def, geodesicEdgeMax_def]
  have h1 := abs_dist_sub_le (Point.vertex v₁ : G.Point) (.vertex v₂) (.vertex (G.src e))
  have h2 := abs_dist_sub_le (Point.vertex v₁ : G.Point) (.vertex v₂) (.vertex (G.tgt e))
  rw [abs_le] at h1 h2 ⊢; constructor <;> linarith

/-- `1`-Lipschitz dependence of `G.geodesicEdgeMin` on the base vertex `v₀`. -/
theorem abs_geodesicEdgeMin_sub_le (v₁ v₂ : V) (e : BEdge) :
    |G.geodesicEdgeMin v₁ e - G.geodesicEdgeMin v₂ e| ≤
      dist (Point.vertex v₁ : G.Point) (.vertex v₂) :=
  (abs_min_sub_min_le_max _ _ _ _).trans (max_le
    (abs_dist_sub_le (Point.vertex v₁ : G.Point) (.vertex v₂) (.vertex (G.src e)))
    (abs_dist_sub_le (Point.vertex v₁ : G.Point) (.vertex v₂) (.vertex (G.tgt e))))

section ChainExtrema
variable [Fintype BEdge]

/-- Geodesic maximum `M_{v₀}(c)` of a `1`-chain (`0` if `c = 0`, else `sup'` over support). -/
noncomputable def chainGeodesicMax (v₀ : V) (c : BEdge → ZMod 2) : ℝ :=
  if h : (chainSupport c).Nonempty then (chainSupport c).sup' h (G.geodesicEdgeMax v₀) else 0
lemma chainGeodesicMax_def (v₀ : V) (c : BEdge → ZMod 2) : G.chainGeodesicMax v₀ c =
    if h : (chainSupport c).Nonempty then (chainSupport c).sup' h (G.geodesicEdgeMax v₀) else 0 :=
  rfl
@[simp, grind =] lemma chainGeodesicMax_zero (v₀ : V) : G.chainGeodesicMax v₀ 0 = 0 := by
  simp [chainGeodesicMax]
@[simp, grind =] lemma chainGeodesicMax_singleChain (v₀ : V) (e : BEdge) :
    G.chainGeodesicMax v₀ (singleChain e) = G.geodesicEdgeMax v₀ e := by simp [chainGeodesicMax]

/-- Geodesic minimum `m_{v₀}(c)` of a `1`-chain (`0` if `c = 0`, else `inf'` over support). -/
noncomputable def chainGeodesicMin (v₀ : V) (c : BEdge → ZMod 2) : ℝ :=
  if h : (chainSupport c).Nonempty then (chainSupport c).inf' h (G.geodesicEdgeMin v₀) else 0
lemma chainGeodesicMin_def (v₀ : V) (c : BEdge → ZMod 2) : G.chainGeodesicMin v₀ c =
    if h : (chainSupport c).Nonempty then (chainSupport c).inf' h (G.geodesicEdgeMin v₀) else 0 :=
  rfl
@[simp, grind =] lemma chainGeodesicMin_zero (v₀ : V) : G.chainGeodesicMin v₀ 0 = 0 := by
  simp [chainGeodesicMin]
@[simp, grind =] lemma chainGeodesicMin_singleChain (v₀ : V) (e : BEdge) :
    G.chainGeodesicMin v₀ (singleChain e) = G.geodesicEdgeMin v₀ e := by simp [chainGeodesicMin]

/-- Geodesic height `height_{v₀}(c) = M_{v₀}(c) - m_{v₀}(c)` of a binary `1`-chain. -/
noncomputable def chainGeodesicHeight (v₀ : V) (c : BEdge → ZMod 2) : ℝ :=
  G.chainGeodesicMax v₀ c - G.chainGeodesicMin v₀ c
lemma chainGeodesicHeight_def (v₀ : V) (c : BEdge → ZMod 2) :
    G.chainGeodesicHeight v₀ c = G.chainGeodesicMax v₀ c - G.chainGeodesicMin v₀ c := rfl
@[simp, grind =] lemma chainGeodesicHeight_zero (v₀ : V) : G.chainGeodesicHeight v₀ 0 = 0 := by
  simp [chainGeodesicHeight]

private lemma chainSupport_nonempty_iff (c : BEdge → ZMod 2) :
    (chainSupport c).Nonempty ↔ c ≠ 0 := by
  rw [← Finset.ne_empty_iff_nonempty, not_iff_not, chainSupport_eq_empty_iff]
lemma geodesicEdgeMax_le_chainGeodesicMax (v₀ : V) {c : BEdge → ZMod 2} {e : BEdge}
    (he : e ∈ chainSupport c) : G.geodesicEdgeMax v₀ e ≤ G.chainGeodesicMax v₀ c := by
  have hne : (chainSupport c).Nonempty := ⟨e, he⟩
  simp only [chainGeodesicMax_def, hne, ↓reduceDIte]; exact Finset.le_sup' (G.geodesicEdgeMax v₀) he
lemma chainGeodesicMin_le_geodesicEdgeMin (v₀ : V) {c : BEdge → ZMod 2} {e : BEdge}
    (he : e ∈ chainSupport c) : G.chainGeodesicMin v₀ c ≤ G.geodesicEdgeMin v₀ e := by
  have hne : (chainSupport c).Nonempty := ⟨e, he⟩
  simp only [chainGeodesicMin_def, hne, ↓reduceDIte]; exact Finset.inf'_le (G.geodesicEdgeMin v₀) he
lemma chainGeodesicMax_pos_of_ne_zero (v₀ : V) {c : BEdge → ZMod 2} (hc : c ≠ 0) :
    0 < G.chainGeodesicMax v₀ c :=
  let ⟨e, he⟩ := (chainSupport_nonempty_iff c).mpr hc
  (G.geodesicEdgeMax_pos v₀ e).trans_le (G.geodesicEdgeMax_le_chainGeodesicMax v₀ he)
lemma chainGeodesicMax_nonneg (v₀ : V) (c : BEdge → ZMod 2) : 0 ≤ G.chainGeodesicMax v₀ c := by
  by_cases hc : c = 0; · subst hc; simp
  · exact (G.chainGeodesicMax_pos_of_ne_zero v₀ hc).le
lemma chainGeodesicMin_nonneg (v₀ : V) (c : BEdge → ZMod 2) : 0 ≤ G.chainGeodesicMin v₀ c := by
  rw [chainGeodesicMin_def]; split_ifs with h
  · exact Finset.le_inf' h _ fun e _ ↦ G.geodesicEdgeMin_nonneg v₀ e
  · exact le_rfl
lemma chainGeodesicMax_eq_zero_iff (v₀ : V) {c : BEdge → ZMod 2} :
    G.chainGeodesicMax v₀ c = 0 ↔ c = 0 :=
  ⟨fun h ↦ by_contra fun hc ↦ (G.chainGeodesicMax_pos_of_ne_zero v₀ hc).ne' h,
   fun h ↦ by rw [h, chainGeodesicMax_zero]⟩
lemma chainGeodesicMin_lt_chainGeodesicMax_of_ne_zero (v₀ : V) {c : BEdge → ZMod 2} (hc : c ≠ 0) :
    G.chainGeodesicMin v₀ c < G.chainGeodesicMax v₀ c :=
  let ⟨e, he⟩ := (chainSupport_nonempty_iff c).mpr hc
  (G.chainGeodesicMin_le_geodesicEdgeMin v₀ he).trans_lt
    ((G.geodesicEdgeMin_lt_geodesicEdgeMax v₀ e).trans_le
      (G.geodesicEdgeMax_le_chainGeodesicMax v₀ he))

/-- Every binary `1`-chain has nonnegative geodesic height. -/
theorem chainGeodesicHeight_nonneg (v₀ : V) (c : BEdge → ZMod 2) :
    0 ≤ G.chainGeodesicHeight v₀ c := by
  by_cases hc : c = 0; · subst hc; simp
  · exact sub_nonneg.mpr (G.chainGeodesicMin_lt_chainGeodesicMax_of_ne_zero v₀ hc).le

/-- Sub-maximum inequality for `M_{v₀}` under modulo-`2` chain addition. -/
theorem chainGeodesicMax_add_le_max (v₀ : V) (c₁ c₂ : BEdge → ZMod 2) :
    G.chainGeodesicMax v₀ (c₁ + c₂) ≤
      max (G.chainGeodesicMax v₀ c₁) (G.chainGeodesicMax v₀ c₂) := by
  classical
  rw [G.chainGeodesicMax_def v₀ (c₁ + c₂)]; split_ifs with h
  · refine Finset.sup'_le h _ fun e he ↦ ?_
    rcases Finset.mem_union.mp (chainSupport_add_subset c₁ c₂ he) with h₁ | h₂
    · exact (G.geodesicEdgeMax_le_chainGeodesicMax v₀ h₁).trans (le_max_left _ _)
    · exact (G.geodesicEdgeMax_le_chainGeodesicMax v₀ h₂).trans (le_max_right _ _)
  · exact (G.chainGeodesicMax_nonneg v₀ c₁).trans (le_max_left _ _)

/-- Super-minimum inequality for `m_{v₀}` under modulo-`2` chain addition when `c₁ + c₂ ≠ 0`. -/
theorem min_le_chainGeodesicMin_add (v₀ : V) {c₁ c₂ : BEdge → ZMod 2} (hadd : c₁ + c₂ ≠ 0) :
    min (G.chainGeodesicMin v₀ c₁) (G.chainGeodesicMin v₀ c₂) ≤
      G.chainGeodesicMin v₀ (c₁ + c₂) := by
  classical
  have hne : (chainSupport (c₁ + c₂)).Nonempty := (chainSupport_nonempty_iff _).mpr hadd
  simp only [G.chainGeodesicMin_def v₀ (c₁ + c₂), hne, ↓reduceDIte]
  refine Finset.le_inf' hne _ fun e he ↦ ?_
  rcases Finset.mem_union.mp (chainSupport_add_subset c₁ c₂ he) with h₁ | h₂
  · exact (min_le_left _ _).trans (G.chainGeodesicMin_le_geodesicEdgeMin v₀ h₁)
  · exact (min_le_right _ _).trans (G.chainGeodesicMin_le_geodesicEdgeMin v₀ h₂)

/-- Common-peak height stability: if `M_{v₀}(c₁) = M_{v₀}(c₂)` and both chains have height at most
`h`, then `c₁ + c₂` also has height at most `h`. -/
theorem chainGeodesicHeight_add_le_of_max_eq (v₀ : V) {c₁ c₂ : BEdge → ZMod 2} {h : ℝ}
    (hM : G.chainGeodesicMax v₀ c₁ = G.chainGeodesicMax v₀ c₂)
    (h₁ : G.chainGeodesicHeight v₀ c₁ ≤ h) (h₂ : G.chainGeodesicHeight v₀ c₂ ≤ h) :
    G.chainGeodesicHeight v₀ (c₁ + c₂) ≤ h := by
  by_cases hadd : c₁ + c₂ = 0
  · rw [hadd, chainGeodesicHeight_zero]; exact (G.chainGeodesicHeight_nonneg v₀ c₁).trans h₁
  · have hmax := G.chainGeodesicMax_add_le_max v₀ c₁ c₂; rw [hM, max_self] at hmax
    have hmin := G.min_le_chainGeodesicMin_add v₀ hadd
    rw [chainGeodesicHeight_def] at h₁ h₂ ⊢
    rcases min_choice (G.chainGeodesicMin v₀ c₁) (G.chainGeodesicMin v₀ c₂) with hm | hm <;>
      linarith

end ChainExtrema
end EdgeAndChainExtrema

section ChainPointSetSection
variable {V BEdge Ray : Type*} [Fintype BEdge] (G : MetricGraph V BEdge Ray)

/-- Geometric support `⋃_{e ∈ supp(c)} closedEdgeSet e` of a binary `1`-chain `c`. -/
noncomputable def chainPointSet (c : BEdge → ZMod 2) : Set G.Point :=
  ⋃ e ∈ chainSupport c, G.closedEdgeSet e
lemma chainPointSet_def (c : BEdge → ZMod 2) :
    G.chainPointSet c = ⋃ e ∈ chainSupport c, G.closedEdgeSet e := rfl
@[simp, grind =] lemma mem_chainPointSet_iff {c : BEdge → ZMod 2} {x : G.Point} :
    x ∈ G.chainPointSet c ↔ ∃ e ∈ chainSupport c, x ∈ G.closedEdgeSet e := by simp [chainPointSet]
@[simp, grind =] lemma chainPointSet_zero : G.chainPointSet 0 = ∅ := by simp [chainPointSet]

section Preconnected
variable [Fact G.IsPreconnected]

/-- The geometric support `G.chainPointSet c` of any binary `1`-chain is compact. -/
theorem isCompact_chainPointSet (c : BEdge → ZMod 2) : IsCompact (G.chainPointSet c) :=
  (chainSupport c).finite_toSet.isCompact_biUnion fun e _ ↦ G.isCompact_closedEdgeSet e

/-- On `G.chainPointSet c` (`c ≠ 0`), `G.geodesicDist (.vertex v₀)` attains its greatest value
`G.chainGeodesicMax v₀ c`. -/
theorem isGreatest_geodesicDist_chainPointSet (v₀ : V) {c : BEdge → ZMod 2} (hc : c ≠ 0) :
    IsGreatest (G.geodesicDist (.vertex v₀) '' G.chainPointSet c) (G.chainGeodesicMax v₀ c) := by
  have hne : (chainSupport c).Nonempty := (chainSupport_nonempty_iff c).mpr hc
  obtain ⟨e₀, he₀, he₀_eq⟩ := Finset.exists_mem_eq_sup' hne (G.geodesicEdgeMax v₀)
  refine ⟨?_, fun _ ⟨x, hx, hfx⟩ ↦ ?_⟩
  · obtain ⟨x, hx, hfx⟩ := (G.isGreatest_geodesicDist_closedEdgeSet v₀ e₀).1
    exact ⟨x, G.mem_chainPointSet_iff.mpr ⟨e₀, he₀, hx⟩, by
      simp only [chainGeodesicMax_def, hne, ↓reduceDIte, he₀_eq]; exact hfx⟩
  · obtain ⟨e, he, hxe⟩ := G.mem_chainPointSet_iff.mp hx
    exact hfx ▸ ((G.isGreatest_geodesicDist_closedEdgeSet v₀ e).2 ⟨x, hxe, rfl⟩).trans
      (G.geodesicEdgeMax_le_chainGeodesicMax v₀ he)

/-- On `G.chainPointSet c` (`c ≠ 0`), `G.geodesicDist (.vertex v₀)` attains its least value
`G.chainGeodesicMin v₀ c`. -/
theorem isLeast_geodesicDist_chainPointSet (v₀ : V) {c : BEdge → ZMod 2} (hc : c ≠ 0) :
    IsLeast (G.geodesicDist (.vertex v₀) '' G.chainPointSet c) (G.chainGeodesicMin v₀ c) := by
  have hne : (chainSupport c).Nonempty := (chainSupport_nonempty_iff c).mpr hc
  obtain ⟨e₀, he₀, he₀_eq⟩ := Finset.exists_mem_eq_inf' hne (G.geodesicEdgeMin v₀)
  refine ⟨?_, fun _ ⟨x, hx, hfx⟩ ↦ ?_⟩
  · obtain ⟨x, hx, hfx⟩ := (G.isLeast_geodesicDist_closedEdgeSet v₀ e₀).1
    exact ⟨x, G.mem_chainPointSet_iff.mpr ⟨e₀, he₀, hx⟩, by
      simp only [chainGeodesicMin_def, hne, ↓reduceDIte, he₀_eq]; exact hfx⟩
  · obtain ⟨e, he, hxe⟩ := G.mem_chainPointSet_iff.mp hx
    exact hfx ▸ (G.chainGeodesicMin_le_geodesicEdgeMin v₀ he).trans
      ((G.isLeast_geodesicDist_closedEdgeSet v₀ e).2 ⟨x, hxe, rfl⟩)

end Preconnected
end ChainPointSetSection

/-! ### 4. Generic Graphs, Shortest-Path Tree, Local Extrema, and Witnesses -/

section GenericAndShortestPathTree
variable {V BEdge Ray : Type*}

private lemma abs_split_interval {u₁ u₂ s : ℝ} (hs0 : 0 ≤ s) (hseg : s ≤ |u₂ - u₁|) :
    let w := if u₁ ≤ u₂ then u₁ + s else u₁ - s
    |w - u₁| = s ∧ |u₂ - w| = |u₂ - u₁| - s := by
  dsimp only; split_ifs with h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hseg ⊢
    exact ⟨by rw [add_sub_cancel_left, abs_of_nonneg hs0],
      by rw [show u₂ - (u₁ + s) = u₂ - u₁ - s by ring, abs_of_nonneg (by linarith)]⟩
  · have h' : u₂ ≤ u₁ := le_of_not_ge h
    rw [abs_of_nonpos (sub_nonpos.mpr h')] at hseg ⊢
    exact ⟨by rw [show u₁ - s - u₁ = -s by ring, abs_neg, abs_of_nonneg hs0],
      by rw [show u₂ - (u₁ - s) = -(u₁ - u₂ - s) by ring, abs_neg,
        abs_of_nonneg (by linarith)]; ring⟩

section LocalExtremaAndTrees
variable (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected]

/-- A metric multigraph `G` is *generic from `v₀`* if every vertex `w` has a unique shortest
combinatorial walk from `v₀` to `w`. -/
def IsGenericFrom (v₀ : V) : Prop := ∀ w : V, ∃! p : G.Walk v₀ w, G.IsShortestWalk p
lemma isGenericFrom_def (v₀ : V) :
    G.IsGenericFrom v₀ = ∀ w : V, ∃! p : G.Walk v₀ w, G.IsShortestWalk p := rfl
@[grind =] lemma isGenericFrom_iff (v₀ : V) :
    G.IsGenericFrom v₀ ↔ ∀ w : V, ∃! p : G.Walk v₀ w, G.IsShortestWalk p := Iff.rfl

/-- Characterization of when the tent peak parameter lies strictly inside `(0, ℓ_e)`. -/
theorem geodesicEdgePeakParam_mem_Ioo_iff (v₀ : V) (e : BEdge) :
    G.geodesicEdgePeakParam v₀ e ∈ Set.Ioo 0 (G.edgeLen e) ↔
      |dist (Point.vertex v₀ : G.Point) (.vertex (G.src e)) -
        dist (Point.vertex v₀ : G.Point) (.vertex (G.tgt e))| < G.edgeLen e := by
  rw [geodesicEdgePeakParam_def, Set.mem_Ioo, abs_lt]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- Peak point `G.edgeMap e (G.geodesicEdgePeakParam v₀ e)` attaining `G.geodesicEdgeMax v₀ e`. -/
noncomputable def nonTreeMaxPoint (v₀ : V) (e : BEdge) : G.Point :=
  G.edgeMap e (G.geodesicEdgePeakParam v₀ e)
lemma nonTreeMaxPoint_def (v₀ : V) (e : BEdge) :
    G.nonTreeMaxPoint v₀ e = G.edgeMap e (G.geodesicEdgePeakParam v₀ e) := rfl
@[simp, grind =] lemma geodesicDist_nonTreeMaxPoint (v₀ : V) (e : BEdge) :
    G.geodesicDist (.vertex v₀) (G.nonTreeMaxPoint v₀ e) = G.geodesicEdgeMax v₀ e :=
  G.geodesicDist_edgeMap_peakParam v₀ e

/-- Along an edge `e`, `G.nonTreeMaxPoint v₀ e ∈ G.openEdgeSet e` iff
`|d(src e) - d(tgt e)| < ℓ_e`. -/
theorem nonTreeMaxPoint_mem_openEdgeSet_iff (v₀ : V) (e : BEdge) :
    G.nonTreeMaxPoint v₀ e ∈ G.openEdgeSet e ↔
      |dist (Point.vertex v₀ : G.Point) (.vertex (G.src e)) -
        dist (Point.vertex v₀ : G.Point) (.vertex (G.tgt e))| < G.edgeLen e := by
  rw [← G.geodesicEdgePeakParam_mem_Ioo_iff v₀ e, nonTreeMaxPoint_def]
  have hmem := G.geodesicEdgePeakParam_mem_Icc v₀ e
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [G.edgeMap_of_mem_Ioo e h]; exact G.edge_mem_openEdgeSet e _⟩
  by_contra hnot
  rcases eq_or_lt_of_le hmem.1 with h0 | h0
  · rw [← h0, G.edgeMap_zero] at h
    exact Set.disjoint_left.mp (G.disjoint_vertexSet_openEdgeSet e) (G.vertex_mem_vertexSet _) h
  · rcases eq_or_lt_of_le hmem.2 with hl | hl
    · rw [hl, G.edgeMap_edgeLen] at h
      exact Set.disjoint_left.mp (G.disjoint_vertexSet_openEdgeSet e) (G.vertex_mem_vertexSet _) h
    · exact hnot ⟨h0, hl⟩

private lemma tent_eq_src_add {v₀ : V} {e : BEdge} {u : ℝ} (hu : u ∈ Set.Icc 0 (G.edgeLen e))
    (hle : u ≤ G.geodesicEdgePeakParam v₀ e) :
    G.geodesicDist (.vertex v₀) (G.edgeMap e u) =
      dist (Point.vertex v₀ : G.Point) (.vertex (G.src e)) + u := by
  rw [G.geodesicDist_vertex_edgeMap_eq_min v₀ e hu, geodesicDist_def, geodesicDist_def]
  rw [geodesicEdgePeakParam_def] at hle; exact min_eq_left (by linarith)

private lemma tent_eq_tgt_add {v₀ : V} {e : BEdge} {u : ℝ} (hu : u ∈ Set.Icc 0 (G.edgeLen e))
    (hge : G.geodesicEdgePeakParam v₀ e ≤ u) :
    G.geodesicDist (.vertex v₀) (G.edgeMap e u) =
      dist (Point.vertex v₀ : G.Point) (.vertex (G.tgt e)) + (G.edgeLen e - u) := by
  rw [G.geodesicDist_vertex_edgeMap_eq_min v₀ e hu, geodesicDist_def, geodesicDist_def]
  rw [geodesicEdgePeakParam_def] at hge; exact min_eq_right (by linarith)

/-- An interior point `(e, s)` is a local maximum of `G.geodesicDist (.vertex v₀)` iff `s` equals
the tent peak parameter `G.geodesicEdgePeakParam v₀ e`. -/
theorem isLocalMax_geodesicDist_openEdge_iff (v₀ : V) (e : BEdge)
    (s : Set.Ioo (0 : ℝ) (G.edgeLen e)) :
    IsLocalMax (G.geodesicDist (.vertex v₀)) (.edge e s) ↔
      s.val = G.geodesicEdgePeakParam v₀ e := by
  let t0 := G.geodesicEdgePeakParam v₀ e; have ht0 := G.geodesicEdgePeakParam_mem_Icc v₀ e
  refine ⟨fun hmax ↦ ?_, fun hs ↦ ?_⟩
  · rw [IsLocalMax, IsMaxFilter, Metric.eventually_nhds_iff] at hmax
    obtain ⟨r, hr, hball⟩ := hmax; by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · let δ := min (r / 2) ((t0 - s.val) / 2)
      have hδ : 0 < δ := lt_min (by linarith) (by linarith)
      have hδr : δ ≤ (t0 - s.val) / 2 := min_le_right _ _
      have hu : s.val + δ ∈ Set.Icc 0 (G.edgeLen e) :=
          ⟨by linarith [s.property.1], by linarith [ht0.2]⟩
      have hle := hball (show dist (G.edgeMap e (s.val + δ)) (.edge e s) < r by
        rw [← G.edgeMap_coe_Ioo e s]
        refine (G.dist_edgeMap_le e (s.val + δ) s.val).trans_lt ?_
        rw [show s.val - (s.val + δ) = -δ by ring, abs_neg, abs_of_pos hδ]
        exact (min_le_left _ _).trans_lt (by linarith))
      rw [← G.edgeMap_coe_Ioo e s, G.tent_eq_src_add hu (by linarith),
        G.tent_eq_src_add (Set.Ioo_subset_Icc_self s.property) hlt.le] at hle; linarith
    · let δ := min (r / 2) ((s.val - t0) / 2)
      have hδ : 0 < δ := lt_min (by linarith) (by linarith)
      have hδr : δ ≤ (s.val - t0) / 2 := min_le_right _ _
      have hu : s.val - δ ∈ Set.Icc 0 (G.edgeLen e) :=
          ⟨by linarith [ht0.1], by linarith [s.property.2]⟩
      have hle := hball (show dist (G.edgeMap e (s.val - δ)) (.edge e s) < r by
        rw [← G.edgeMap_coe_Ioo e s]
        refine (G.dist_edgeMap_le e (s.val - δ) s.val).trans_lt ?_
        rw [show s.val - (s.val - δ) = δ by ring, abs_of_pos hδ]
        exact (min_le_left _ _).trans_lt (by linarith))
      rw [← G.edgeMap_coe_Ioo e s, G.tent_eq_tgt_add hu (by linarith),
        G.tent_eq_tgt_add (Set.Ioo_subset_Icc_self s.property) hgt.le] at hle; linarith
  · refine Filter.mem_of_superset
      ((G.isOpen_openEdgeSet e).mem_nhds (G.edge_mem_openEdgeSet e s)) ?_
    rintro _ ⟨t, rfl⟩
    change G.geodesicDist (.vertex v₀) (.edge e t) ≤ G.geodesicDist (.vertex v₀) (.edge e s)
    rw [← G.edgeMap_coe_Ioo e t, ← G.edgeMap_coe_Ioo e s, hs, G.geodesicDist_edgeMap_peakParam]
    exact G.geodesicDist_edgeMap_le_geodesicEdgeMax v₀ e t.val

/-- No interior ray point `(r, s)` is a local maximum of `G.geodesicDist (.vertex v₀)`. -/
theorem not_isLocalMax_geodesicDist_openRay (v₀ : V) (r : Ray) (s : Set.Ioi (0 : ℝ)) :
    ¬ IsLocalMax (G.geodesicDist (.vertex v₀)) (.ray r s) := by
  intro hmax; rw [IsLocalMax, IsMaxFilter, Metric.eventually_nhds_iff] at hmax
  obtain ⟨ε, hε, hball⟩ := hmax
  have hle := hball (show dist (G.rayMap r (s.val + ε / 2)) (.ray r s) < ε by
    rw [← G.rayMap_coe_Ioi r s]
    refine (G.dist_rayMap_le r (s.val + ε / 2) s.val).trans_lt ?_
    rw [show s.val - (s.val + ε / 2) =
        -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]; linarith)
  have hnot : (Point.vertex v₀ : G.Point) ∉ G.openRaySet r :=
    Set.disjoint_left.mp (G.disjoint_vertexSet_openRaySet r) (G.vertex_mem_vertexSet v₀)
  have hs0 : 0 < s.val := s.property
  rw [← G.rayMap_coe_Ioi r s, G.geodesicDist_rayMap_eq_add _ r hnot (by linarith),
    G.geodesicDist_rayMap_eq_add _ r hnot hs0.le] at hle; linarith

/-- On any edge `e`, `G.geodesicEdgePeakParam v₀ e` is the unique maximizer of
`G.geodesicDist (.vertex v₀) ∘ G.edgeMap e` on `[0, ℓ_e]`. -/
theorem geodesicDist_edgeMap_eq_max_iff (v₀ : V) (e : BEdge) {t : ℝ}
    (ht : t ∈ Set.Icc 0 (G.edgeLen e)) :
    G.geodesicDist (.vertex v₀) (G.edgeMap e t) = G.geodesicEdgeMax v₀ e ↔
      t = G.geodesicEdgePeakParam v₀ e := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h, G.geodesicDist_edgeMap_peakParam]⟩
  rcases le_total t (G.geodesicEdgePeakParam v₀ e) with hle | hge
  · rw [G.tent_eq_src_add ht hle, geodesicEdgeMax_def] at heq
    rw [geodesicEdgePeakParam_def]; linarith
  · rw [G.tent_eq_tgt_add ht hge, geodesicEdgeMax_def] at heq
    rw [geodesicEdgePeakParam_def]; linarith

private lemma segWalk_split_step {m : ℝ → G.Point} (hlip : ∀ x y, dist (m x) (m y) ≤ |y - x|)
    {u₁ u₂ : ℝ} {b : G.Point} (p : G.SegWalk (m u₂) b)
    (ih : ∀ {s : ℝ}, 0 ≤ s → s ≤ p.length → ∃ y, dist (m u₂) y ≤ s ∧ dist y b ≤ p.length - s)
    {s : ℝ} (hs0 : 0 ≤ s) (hsl : s ≤ |u₂ - u₁| + p.length) :
    ∃ y, dist (m u₁) y ≤ s ∧ dist y b ≤ |u₂ - u₁| + p.length - s := by
  by_cases hseg : s ≤ |u₂ - u₁|
  · let w := if u₁ ≤ u₂ then u₁ + s else u₁ - s
    have hw := abs_split_interval hs0 hseg
    refine ⟨m w, (hlip u₁ w).trans_eq hw.1, ?_⟩
    have htri := (dist_triangle (m w) (m u₂) b).trans
      (add_le_add (hlip w u₂) (G.dist_le_segWalk_length p))
    rw [hw.2] at htri; linarith
  · have hgt : |u₂ - u₁| < s := lt_of_not_ge hseg
    obtain ⟨y, hy1, hy2⟩ := ih (s := s - |u₂ - u₁|) (by linarith) (by linarith)
    exact ⟨y, (dist_triangle (m u₁) (m u₂) y).trans
      ((add_le_add (hlip u₁ u₂) hy1).trans (by linarith)), by linarith⟩

private lemma segWalk_exists_split {a b : G.Point} (γ : G.SegWalk a b) :
    ∀ {s : ℝ}, 0 ≤ s → s ≤ γ.length →
      ∃ y : G.Point, dist a y ≤ s ∧ dist y b ≤ γ.length - s := by
  induction γ with
  | nil z =>
    intro s hs0 hsl; have hs : s = 0 := le_antisymm hsl hs0; exact ⟨z, by simp [hs], by simp [hs]⟩
  | edgeSeg e _ _ _ _ p ih =>
    intro s hs0 hsl; rw [SegWalk.length_edgeSeg] at hsl ⊢
    exact G.segWalk_split_step (G.dist_edgeMap_le e) p ih hs0 hsl
  | raySeg r _ _ _ _ p ih =>
    intro s hs0 hsl; rw [SegWalk.length_raySeg] at hsl ⊢
    exact G.segWalk_split_step (G.dist_rayMap_le r) p ih hs0 hsl

/-- On any walk-preconnected metric multigraph, `x` is a local minimum of `G.geodesicDist v` iff
`dist v x = 0`. -/
theorem isLocalMin_geodesicDist_iff_dist_eq_zero (v x : G.Point) :
    IsLocalMin (G.geodesicDist v) x ↔ dist v x = 0 := by
  refine ⟨fun hmin ↦ ?_, fun h0 ↦ Filter.Eventually.of_forall fun _ ↦ by
      rw [geodesicDist_def, geodesicDist_def, h0]; exact dist_nonneg⟩
  by_contra hne
  have hd_pos : 0 < dist v x := lt_of_le_of_ne dist_nonneg (Ne.symm hne)
  rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff] at hmin
  obtain ⟨r, hr, hball⟩ := hmin
  let η := min (r / 2) (dist v x / 2)
  have hη : 0 < η := lt_min (by linarith) (by linarith)
  obtain ⟨γ, hγ⟩ := G.exists_segWalk_length_lt v x (by linarith : dist v x < dist v x + η / 2)
  have hγ_ge := G.dist_le_segWalk_length γ
  have hη_le : η ≤ dist v x := (min_le_right _ _).trans (by linarith)
  obtain ⟨y, hy1, hy2⟩ := G.segWalk_exists_split γ (by linarith : 0 ≤ γ.length - η) (by linarith)
  have hxy : dist y x < r :=
    (show dist y x ≤ η by linarith).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hvy := hball hxy; rw [geodesicDist_def, geodesicDist_def] at hvy; linarith

/-- On a walk-preconnected metric multigraph with positive infimal edge length, the unique local
minimum of `G.geodesicDist v` is the basepoint `v` itself. -/
theorem isLocalMin_geodesicDist_iff_eq [Fact G.HasPosInfEdgeLen] (v x : G.Point) :
    IsLocalMin (G.geodesicDist v) x ↔ x = v := by
  rw [G.isLocalMin_geodesicDist_iff_dist_eq_zero v x, dist_eq_zero, eq_comm]

private lemma walk_step_tight {a b z : V} {L : ℝ} (q : G.Walk b z)
    (hdab : dist (Point.vertex a : G.Point) (.vertex b) ≤ L)
    (hlen : L + q.length = dist (Point.vertex a : G.Point) (.vertex z)) :
    q.length = dist (Point.vertex b : G.Point) (.vertex z) ∧
      dist (Point.vertex b : G.Point) (.vertex z) + L =
        dist (Point.vertex a : G.Point) (.vertex z) := by
  have h1 := dist_triangle (Point.vertex a : G.Point) (.vertex b) (.vertex z)
  have h2 := G.dist_vertex_le_walk_length q
  constructor <;> linarith

private def IsIncomingEdge (v₀ w : V) (e : BEdge) : Prop :=
  (G.tgt e = w ∧ dist (Point.vertex v₀ : G.Point) (.vertex (G.src e)) + G.edgeLen e =
    dist (Point.vertex v₀ : G.Point) (.vertex w)) ∨
  (G.src e = w ∧ dist (Point.vertex v₀ : G.Point) (.vertex (G.tgt e)) + G.edgeLen e =
    dist (Point.vertex v₀ : G.Point) (.vertex w))

/-- On a generic graph from `v₀`, every vertex `w ≠ v₀` has a unique incoming tight edge `e`
satisfying `dist v₀ u + ℓ_e = dist v₀ w` where `u` is the opposite endpoint of `e`. -/
theorem existsUnique_incoming_edge_of_isGenericFrom {v₀ : V} (hgen : G.IsGenericFrom v₀)
    {w : V} (hw : w ≠ v₀) :
    ∃! e : BEdge,
      (G.tgt e = w ∧ dist (Point.vertex v₀ : G.Point) (.vertex (G.src e)) + G.edgeLen e =
        dist (Point.vertex v₀ : G.Point) (.vertex w)) ∨
      (G.src e = w ∧ dist (Point.vertex v₀ : G.Point) (.vertex (G.tgt e)) + G.edgeLen e =
        dist (Point.vertex v₀ : G.Point) (.vertex w)) := by
  obtain ⟨p, hp, hp_uniq⟩ := hgen w
  have huniq_eq : ∀ e : BEdge, G.IsIncomingEdge v₀ w e → p.reverse.edges.head? = some e := by
    intro e he; rcases he with ⟨ht, hlen⟩ | ⟨hs, hlen⟩
    · obtain ⟨pu, hpu, _⟩ := hgen (G.src e)
      rw [← hp_uniq (pu.append (.consFwd e rfl ht (.nil w))) (by
        simp [isShortestWalk_iff, (G.isShortestWalk_iff pu).mp hpu, hlen])]
      simp
    · obtain ⟨pu, hpu, _⟩ := hgen (G.tgt e)
      rw [← hp_uniq (pu.append (.consBwd e rfl hs (.nil w))) (by
        simp [isShortestWalk_iff, (G.isShortestWalk_iff pu).mp hpu, hlen])]
      simp
  have hex : ∃ e : BEdge, G.IsIncomingEdge v₀ w e := by
    have hrev_len : p.reverse.length = dist (Point.vertex w : G.Point) (.vertex v₀) := by
      rw [Walk.length_reverse, (G.isShortestWalk_iff p).mp hp, dist_comm]
    cases hrev : p.reverse with
    | nil _ => exact absurd rfl hw
    | consFwd e hs ht q =>
      rw [hrev, Walk.length_consFwd] at hrev_len
      have h := (G.walk_step_tight q (hs ▸ ht ▸ G.dist_src_tgt_le_edgeLen e) hrev_len).2
      rw [← ht, dist_comm (.vertex (G.tgt e) : G.Point), dist_comm (.vertex w : G.Point)] at h
      exact ⟨e, Or.inr ⟨hs, h⟩⟩
    | consBwd e ht hs q =>
      rw [hrev, Walk.length_consBwd] at hrev_len
      have h := (G.walk_step_tight q
        (ht ▸ hs ▸ (by rw [dist_comm]; exact G.dist_src_tgt_le_edgeLen e)) hrev_len).2
      rw [← hs, dist_comm (.vertex (G.src e) : G.Point), dist_comm (.vertex w : G.Point)] at h
      exact ⟨e, Or.inl ⟨ht, h⟩⟩
  obtain ⟨e₀, he₀⟩ := hex
  exact ⟨e₀, he₀, fun e he ↦ Option.some.inj ((huniq_eq e he).symm.trans (huniq_eq e₀ he₀))⟩

section FiniteEdgesTree
variable [Fintype BEdge]

/-- Canonical shortest-path tree edge set
`T_{v₀} = {e : |d(v₀, src e) - d(v₀, tgt e)| = ℓ_e}`. -/
noncomputable def shortestPathTree (v₀ : V) : Finset BEdge := by
  classical
  exact Finset.univ.filter fun e ↦
    |dist (Point.vertex v₀ : G.Point) (.vertex (G.src e)) -
      dist (Point.vertex v₀ : G.Point) (.vertex (G.tgt e))| = G.edgeLen e
lemma shortestPathTree_def (v₀ : V) [DecidablePred fun e : BEdge ↦
    |dist (Point.vertex v₀ : G.Point) (.vertex (G.src e)) -
      dist (Point.vertex v₀ : G.Point) (.vertex (G.tgt e))| = G.edgeLen e] :
    G.shortestPathTree v₀ = Finset.univ.filter (fun e ↦
      |dist (Point.vertex v₀ : G.Point) (.vertex (G.src e)) -
        dist (Point.vertex v₀ : G.Point) (.vertex (G.tgt e))| = G.edgeLen e) := by
  ext e; simp [shortestPathTree]

/-- Membership criterion for `G.shortestPathTree v₀`. -/
@[simp, grind =] theorem mem_shortestPathTree_iff_abs_sub_eq (v₀ : V) (e : BEdge) :
    e ∈ G.shortestPathTree v₀ ↔
      |dist (Point.vertex v₀ : G.Point) (.vertex (G.src e)) -
        dist (Point.vertex v₀ : G.Point) (.vertex (G.tgt e))| = G.edgeLen e := by
  classical simp [shortestPathTree]

/-- Non-membership criterion for `G.shortestPathTree v₀` (strict inequality `< ℓ_e`). -/
theorem notMem_shortestPathTree_iff_abs_sub_lt (v₀ : V) (e : BEdge) :
    e ∉ G.shortestPathTree v₀ ↔
      |dist (Point.vertex v₀ : G.Point) (.vertex (G.src e)) -
        dist (Point.vertex v₀ : G.Point) (.vertex (G.tgt e))| < G.edgeLen e := by
  rw [G.mem_shortestPathTree_iff_abs_sub_eq]
  exact ⟨fun h ↦ lt_of_le_of_ne (G.abs_dist_src_sub_tgt_le v₀ e) h, ne_of_lt⟩

/-- For any non-tree chord `e ∉ G.shortestPathTree v₀`, `G.geodesicEdgePeakParam v₀ e` lies
strictly in `(0, G.edgeLen e)`. -/
theorem geodesicEdgePeakParam_mem_Ioo_of_notMem (v₀ : V) {e : BEdge}
    (he : e ∉ G.shortestPathTree v₀) :
    G.geodesicEdgePeakParam v₀ e ∈ Set.Ioo 0 (G.edgeLen e) :=
  (G.geodesicEdgePeakParam_mem_Ioo_iff v₀ e).mpr
    ((G.notMem_shortestPathTree_iff_abs_sub_lt v₀ e).mp he)

/-- No self-loop belongs to `G.shortestPathTree v₀`. -/
theorem src_ne_tgt_of_mem_shortestPathTree (v₀ : V) {e : BEdge}
    (he : e ∈ G.shortestPathTree v₀) : G.src e ≠ G.tgt e := fun hloop ↦ by
  rw [G.mem_shortestPathTree_iff_abs_sub_eq, hloop, sub_self, abs_zero] at he
  exact G.edgeLen_ne_zero e he.symm

private lemma mem_shortestPathTree_of_rev :
    ∀ {w z : V} (r : G.Walk w z),
      r.length = dist (Point.vertex w : G.Point) (.vertex z) →
      ∀ e ∈ r.edges, e ∈ G.shortestPathTree z
  | _, _, .nil _, _, _, he => by simp at he
  | u, z, .consFwd e hs ht q, hr, e', he' => by
    rw [Walk.length_consFwd] at hr
    have ⟨hq, hsum⟩ := G.walk_step_tight q (hs ▸ ht ▸ G.dist_src_tgt_le_edgeLen e) hr
    rcases List.mem_cons.mp he' with rfl | hmem
    · rw [G.mem_shortestPathTree_iff_abs_sub_eq, hs, ht,
        dist_comm (.vertex z : G.Point), dist_comm (.vertex z : G.Point)]
      rw [show dist (Point.vertex u : G.Point) (.vertex z) - _ = G.edgeLen e' by linarith,
        abs_of_pos (G.edgeLen_pos e')]
    · exact mem_shortestPathTree_of_rev q hq e' hmem
  | u, z, .consBwd e ht hs q, hr, e', he' => by
    rw [Walk.length_consBwd] at hr
    have ⟨hq, hsum⟩ := G.walk_step_tight q
      (ht ▸ hs ▸ (by rw [dist_comm]; exact G.dist_src_tgt_le_edgeLen e)) hr
    rcases List.mem_cons.mp he' with rfl | hmem
    · rw [G.mem_shortestPathTree_iff_abs_sub_eq, ht, hs,
        dist_comm (.vertex z : G.Point), dist_comm (.vertex z : G.Point)]
      rw [show _ - dist (Point.vertex u : G.Point) (.vertex z) = -G.edgeLen e' by linarith,
        abs_neg, abs_of_pos (G.edgeLen_pos e')]
    · exact mem_shortestPathTree_of_rev q hq e' hmem

/-- Every edge traversed by a shortest combinatorial walk from `v₀` lies in
`G.shortestPathTree v₀`. -/
theorem mem_shortestPathTree_of_mem_edges_of_isShortestWalk {v₀ w : V} {p : G.Walk v₀ w}
    (hp : G.IsShortestWalk p) {e : BEdge} (he : e ∈ p.edges) :
    e ∈ G.shortestPathTree v₀ :=
  G.mem_shortestPathTree_of_rev p.reverse (by rw [Walk.length_reverse, dist_comm]; exact hp) e
    (by rw [Walk.edges_reverse]; exact List.mem_reverse.mpr he)

/-- Every vertex `w` is joined to `v₀` by a shortest combinatorial walk using only edges of
`G.shortestPathTree v₀`. -/
theorem exists_walk_shortestPathTree_eq_dist (v₀ w : V) :
    ∃ p : G.Walk v₀ w, G.IsShortestWalk p ∧ ∀ e ∈ p.edges, e ∈ G.shortestPathTree v₀ :=
  let ⟨p, hp⟩ := G.exists_walk_length_eq_dist v₀ w
  ⟨p, hp, fun _ he ↦ G.mem_shortestPathTree_of_mem_edges_of_isShortestWalk hp he⟩

/-- Cardinality of the shortest-path tree on a finite generic vertex-rooted graph:
`(G.shortestPathTree v₀).card + 1 = Fintype.card V`. -/
theorem card_shortestPathTree [Fintype V] {v₀ : V} (hgen : G.IsGenericFrom v₀) :
    (G.shortestPathTree v₀).card + 1 = Fintype.card V := by
  classical
  let d (u : V) := dist (Point.vertex v₀ : G.Point) (.vertex u)
  have hfar : ∀ e : {e : BEdge // e ∈ G.shortestPathTree v₀},
      let w := if d (G.src e.val) < d (G.tgt e.val) then G.tgt e.val else G.src e.val
      w ≠ v₀ ∧ G.IsIncomingEdge v₀ w e.val := fun ⟨e, he⟩ ↦ by
    have habs : |d (G.src e) - d (G.tgt e)| = G.edgeLen e :=
      (G.mem_shortestPathTree_iff_abs_sub_eq v₀ e).mp he
    have hL := G.edgeLen_pos e
    by_cases hlt : d (G.src e) < d (G.tgt e)
    · have heq : d (G.src e) + G.edgeLen e = d (G.tgt e) := by
        rw [abs_of_neg (sub_neg.mpr hlt)] at habs; linarith
      have hne : G.tgt e ≠ v₀ := fun h ↦ by
        have : d (G.tgt e) = 0 := by simp [d, h]
        linarith [show 0 ≤ d (G.src e) from dist_nonneg]
      exact ⟨by simp [hlt, hne], by simp only [hlt, ↓reduceIte]; exact Or.inl ⟨rfl, heq⟩⟩
    · have heq : d (G.tgt e) + G.edgeLen e = d (G.src e) := by
        rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt hlt))] at habs; linarith
      have hne : G.src e ≠ v₀ := fun h ↦ by
        have : d (G.src e) = 0 := by simp [d, h]
        linarith [show 0 ≤ d (G.tgt e) from dist_nonneg]
      exact ⟨by simp [hlt, hne], by simp only [hlt, ↓reduceIte]; exact Or.inr ⟨rfl, heq⟩⟩
  let f : {e : BEdge // e ∈ G.shortestPathTree v₀} → {w : V // w ≠ v₀} :=
    fun e ↦ ⟨if d (G.src e.val) < d (G.tgt e.val) then G.tgt e.val else G.src e.val, (hfar e).1⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun e₁ e₂ h ↦ Subtype.ext ?_, fun ⟨w, hw⟩ ↦ ?_⟩
    · have hval : (f e₁).val = (f e₂).val := congrArg Subtype.val h
      obtain ⟨_, _, huniq⟩ := G.existsUnique_incoming_edge_of_isGenericFrom hgen (f e₁).property
      exact (huniq e₁.val (hfar e₁).2).trans (huniq e₂.val (hval ▸ (hfar e₂).2)).symm
    · obtain ⟨e, he, _⟩ := G.existsUnique_incoming_edge_of_isGenericFrom hgen hw
      have hmem : e ∈ G.shortestPathTree v₀ := by
        rw [G.mem_shortestPathTree_iff_abs_sub_eq]
        rcases he with ⟨ht, hlen⟩ | ⟨hs, hlen⟩
        · rw [ht, show d (G.src e) - d w = -G.edgeLen e by linarith,
            abs_neg, abs_of_pos (G.edgeLen_pos e)]
        · rw [hs, show d w - d (G.tgt e) = G.edgeLen e by linarith, abs_of_pos (G.edgeLen_pos e)]
      refine ⟨⟨e, hmem⟩, Subtype.ext ?_⟩; dsimp only [f]
      rcases he with ⟨ht, hlen⟩ | ⟨hs, hlen⟩
      · have hlt : d (G.src e) < d (G.tgt e) := by dsimp [d]; rw [ht]; linarith [G.edgeLen_pos e]
        simp only [hlt, ↓reduceIte]; exact ht
      · have hnot : ¬ d (G.src e) < d (G.tgt e) := by dsimp [d]; rw [hs]; linarith [G.edgeLen_pos e]
        simp only [hnot, ↓reduceIte]; exact hs
  have hcard := Fintype.card_of_bijective hbij
  rw [Fintype.card_coe, Fintype.card_subtype_compl, Fintype.card_subtype_eq] at hcard
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
  omega

/-- Every non-tree edge `e ∉ G.shortestPathTree v₀` has a local maximum of
`G.geodesicDist (.vertex v₀)` at `G.nonTreeMaxPoint v₀ e`. -/
theorem isLocalMax_nonTreeMaxPoint_of_notMem (v₀ : V) {e : BEdge}
    (he : e ∉ G.shortestPathTree v₀) :
    IsLocalMax (G.geodesicDist (.vertex v₀)) (G.nonTreeMaxPoint v₀ e) := by
  have ht := G.geodesicEdgePeakParam_mem_Ioo_of_notMem v₀ he
  rw [nonTreeMaxPoint_def, G.edgeMap_of_mem_Ioo e ht]
  exact (G.isLocalMax_geodesicDist_openEdge_iff v₀ e ⟨_, ht⟩).mpr rfl

/-- No tree edge `e ∈ G.shortestPathTree v₀` has a local maximum of `G.geodesicDist (.vertex v₀)`
on its open interior `G.openEdgeSet e`. -/
theorem not_isLocalMax_openEdge_of_mem_shortestPathTree (v₀ : V) {e : BEdge}
    (he : e ∈ G.shortestPathTree v₀) {x : G.Point} (hx : x ∈ G.openEdgeSet e) :
    ¬ IsLocalMax (G.geodesicDist (.vertex v₀)) x := by
  obtain ⟨s, rfl⟩ := hx; rw [G.isLocalMax_geodesicDist_openEdge_iff v₀ e s]; intro hEq
  exact ((G.geodesicEdgePeakParam_mem_Ioo_iff v₀ e).mp (hEq ▸ s.property)).ne
    ((G.mem_shortestPathTree_iff_abs_sub_eq v₀ e).mp he)

/-- Complete classification of non-vertex local maxima of `G.geodesicDist (.vertex v₀)`:
`x ∉ G.vertexSet` is a local maximum iff `x = G.nonTreeMaxPoint v₀ e` for some chord
`e ∉ G.shortestPathTree v₀`. -/
theorem isLocalMax_geodesicDist_notMem_vertexSet_iff (v₀ : V) {x : G.Point}
    (hx : x ∉ G.vertexSet) :
    IsLocalMax (G.geodesicDist (.vertex v₀)) x ↔
      ∃ e : BEdge, e ∉ G.shortestPathTree v₀ ∧ x = G.nonTreeMaxPoint v₀ e := by
  refine ⟨fun hmax ↦ ?_, fun ⟨e, he, hxeq⟩ ↦ hxeq ▸ G.isLocalMax_nonTreeMaxPoint_of_notMem v₀ he⟩
  cases x with
  | vertex v => exact absurd (G.vertex_mem_vertexSet v) hx
  | ray r s => exact absurd hmax (G.not_isLocalMax_geodesicDist_openRay v₀ r s)
  | edge e s =>
    have hs := (G.isLocalMax_geodesicDist_openEdge_iff v₀ e s).mp hmax
    have hnot : e ∉ G.shortestPathTree v₀ := fun he ↦
      G.not_isLocalMax_openEdge_of_mem_shortestPathTree v₀ he (G.edge_mem_openEdgeSet e s) hmax
    exact ⟨e, hnot, by rw [nonTreeMaxPoint_def, ← hs, G.edgeMap_coe_Ioo]⟩

/-- A metric multigraph `G` is *strictly generic from `v₀`* if it is generic from `v₀` and distinct
non-tree chords outside `G.shortestPathTree v₀` have distinct geodesic edge maxima. -/
def IsStrictlyGenericFrom (v₀ : V) : Prop :=
  G.IsGenericFrom v₀ ∧ Set.InjOn (G.geodesicEdgeMax v₀) (G.shortestPathTree v₀ : Set BEdge)ᶜ
lemma isStrictlyGenericFrom_def (v₀ : V) : G.IsStrictlyGenericFrom v₀ =
    (G.IsGenericFrom v₀ ∧ Set.InjOn (G.geodesicEdgeMax v₀) (G.shortestPathTree v₀ : Set BEdge)ᶜ) :=
  rfl
@[grind =] lemma isStrictlyGenericFrom_iff (v₀ : V) : G.IsStrictlyGenericFrom v₀ ↔
    G.IsGenericFrom v₀ ∧ Set.InjOn (G.geodesicEdgeMax v₀) (G.shortestPathTree v₀ : Set BEdge)ᶜ :=
  Iff.rfl

end FiniteEdgesTree
end LocalExtremaAndTrees

section SeparationWitnesses

private def bridgeGraph (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    MetricGraph Bool (Fin 3) Empty :=
  ofEdgeLen (fun _ ↦ false) (fun _ ↦ true) ![a, b, c] (fun i ↦ by fin_cases i <;> simpa) Empty.elim

private lemma bridgeGraph_src {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (e : Fin 3) :
    (bridgeGraph a b c ha hb hc).src e = false := rfl
private lemma bridgeGraph_tgt {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (e : Fin 3) :
    (bridgeGraph a b c ha hb hc).tgt e = true := rfl
private lemma bridgeGraph_len0 {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (bridgeGraph a b c ha hb hc).edgeLen 0 = a := rfl
private lemma bridgeGraph_len1 {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (bridgeGraph a b c ha hb hc).edgeLen 1 = b := rfl
private lemma bridgeGraph_len2 {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (bridgeGraph a b c ha hb hc).edgeLen 2 = c := rfl

private instance instFactBridgeGraph {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Fact (bridgeGraph a b c ha hb hc).IsPreconnected := ⟨fun u v ↦ by
  cases u <;> cases v
  · exact ⟨.nil false⟩
  · exact ⟨.consFwd 0 rfl rfl (.nil true)⟩
  · exact ⟨.consBwd 0 rfl rfl (.nil false)⟩
  · exact ⟨.nil true⟩⟩

private lemma bridgeGraph_dist {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a ≤ b) (hac : a ≤ c) :
    dist (Point.vertex false : (bridgeGraph a b c ha hb hc).Point) (.vertex true) = a :=
  le_antisymm
    (((bridgeGraph a b c ha hb hc).dist_vertex_le_walk_length
      (.consFwd 0 (bridgeGraph_src ha hb hc 0) (bridgeGraph_tgt ha hb hc 0) (.nil true))).trans_eq
      (by rw [Walk.length_consFwd, Walk.length_nil, add_zero, bridgeGraph_len0]))
    ((bridgeGraph a b c ha hb hc).le_dist_vertex_of_ne ha
      (fun e ↦ by fin_cases e <;> simp [bridgeGraph, hab, hac]) Bool.false_ne_true)

private lemma bridgeGraph_walk_eq_nil {a b c : ℝ} {ha : 0 < a} {hb : 0 < b} {hc : 0 < c} {u : Bool}
    (p : (bridgeGraph a b c ha hb hc).Walk u u) (hp : p.length = 0) : p = .nil u := by
  cases p with
  | nil _ => rfl
  | consFwd e _ _ q | consBwd e _ _ q =>
    linarith [(bridgeGraph a b c ha hb hc).edgeLen_pos e, q.length_nonneg,
      show (bridgeGraph a b c ha hb hc).edgeLen e + q.length = 0 from hp]

private lemma bridgeGraph_isGenericFrom {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a < b) (hac : a < c) : (bridgeGraph a b c ha hb hc).IsGenericFrom false := by
  set G := bridgeGraph a b c ha hb hc
  have hdist := bridgeGraph_dist ha hb hc hab.le hac.le
  intro w; cases w
  · exact ⟨.nil false, by simp, fun p hp ↦
      bridgeGraph_walk_eq_nil p (by simpa [G.isShortestWalk_iff] using hp)⟩
  · refine ⟨.consFwd 0 (bridgeGraph_src ha hb hc 0) (bridgeGraph_tgt ha hb hc 0) (.nil true),
      by change _ + 0 = _; rw [add_zero, hdist]; exact bridgeGraph_len0 ha hb hc, fun p hp ↦ ?_⟩
    cases p with
    | consBwd e ht _ _ => exact absurd ht (by simp [bridgeGraph_tgt])
    | consFwd e _ ht q =>
      have hlen : G.edgeLen e + q.length = a := by
        have := (G.isShortestWalk_iff _).mp hp; rwa [Walk.length_consFwd, hdist] at this
      have hq0 := q.length_nonneg
      have he0 : e = 0 := by
        fin_cases e
        · rfl
        · dsimp only [Fin.mk_one] at hlen
          have h1 : G.edgeLen 1 = b := bridgeGraph_len1 ha hb hc; linarith
        · dsimp only [Fin.reduceFinMk] at hlen
          have h2 : G.edgeLen 2 = c := bridgeGraph_len2 ha hb hc; linarith
      subst he0
      have h0 : G.edgeLen 0 = a := bridgeGraph_len0 ha hb hc
      have hq : q.length = 0 := by linarith
      cases ht; have hqnil := bridgeGraph_walk_eq_nil q hq; subst hqnil; rfl

/-- Nontrivial witness of a strictly generic vertex-rooted graph: the 2-vertex, 3-edge bridge
graph with edge lengths `(1, 2, 4)`. -/
theorem exists_isStrictlyGenericFrom_nontrivial :
    ∃ (G : MetricGraph Bool (Fin 3) Empty) (_ : Nontrivial G.Point) (_ : Fact G.IsPreconnected),
      G.IsStrictlyGenericFrom false := by
  have ha : (0 : ℝ) < 1 := zero_lt_one
  have hb : (0 : ℝ) < 2 := two_pos
  have hc : (0 : ℝ) < 4 := by norm_num
  set G := bridgeGraph 1 2 4 ha hb hc
  refine ⟨G, inferInstance, inferInstance,
    bridgeGraph_isGenericFrom ha hb hc (by norm_num) (by norm_num), ?_⟩
  have hdist := bridgeGraph_dist ha hb hc (by norm_num) (by norm_num)
  have hmem0 : (0 : Fin 3) ∈ G.shortestPathTree false := by
    rw [G.mem_shortestPathTree_iff_abs_sub_eq, bridgeGraph_src, bridgeGraph_tgt, dist_self, hdist,
      bridgeGraph_len0]; norm_num
  intro e₁ he₁ e₂ he₂ heq
  have h1 : e₁ ≠ 0 := fun h ↦ he₁ (h ▸ hmem0)
  have h2 : e₂ ≠ 0 := fun h ↦ he₂ (h ▸ hmem0)
  rw [G.geodesicEdgeMax_def, G.geodesicEdgeMax_def, bridgeGraph_src, bridgeGraph_tgt,
    bridgeGraph_src, bridgeGraph_tgt, dist_self, hdist] at heq
  have hl1 : G.edgeLen 1 = 2 := bridgeGraph_len1 ha hb hc
  have hl2 : G.edgeLen 2 = 4 := bridgeGraph_len2 ha hb hc
  fin_cases e₁ <;> fin_cases e₂ <;> first
    | rfl
    | exact absurd rfl h1
    | exact absurd rfl h2
    | (dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at heq; linarith)

/-- Nontrivial witness separating `IsGenericFrom` from `IsStrictlyGenericFrom`: the 2-vertex,
3-edge bridge graph with edge lengths `(1, 2, 2)`. -/
theorem exists_isGenericFrom_not_strictlyGeneric_nontrivial :
    ∃ (G : MetricGraph Bool (Fin 3) Empty) (_ : Nontrivial G.Point) (_ : Fact G.IsPreconnected),
      G.IsGenericFrom false ∧ ¬ G.IsStrictlyGenericFrom false := by
  have ha : (0 : ℝ) < 1 := zero_lt_one
  have hb : (0 : ℝ) < 2 := two_pos
  set G := bridgeGraph 1 2 2 ha hb hb
  refine ⟨G, inferInstance, inferInstance,
    bridgeGraph_isGenericFrom ha hb hb (by norm_num) (by norm_num), fun h ↦ ?_⟩
  have hdist := bridgeGraph_dist ha hb hb (by norm_num) (by norm_num)
  have h1 : (1 : Fin 3) ∈ (G.shortestPathTree false : Set (Fin 3))ᶜ := by
    rw [Set.mem_compl_iff, Finset.mem_coe, G.mem_shortestPathTree_iff_abs_sub_eq,
      bridgeGraph_src, bridgeGraph_tgt, dist_self, hdist, bridgeGraph_len1]; norm_num
  have h2 : (2 : Fin 3) ∈ (G.shortestPathTree false : Set (Fin 3))ᶜ := by
    rw [Set.mem_compl_iff, Finset.mem_coe, G.mem_shortestPathTree_iff_abs_sub_eq,
      bridgeGraph_src, bridgeGraph_tgt, dist_self, hdist, bridgeGraph_len2]; norm_num
  have heq : G.geodesicEdgeMax false 1 = G.geodesicEdgeMax false 2 := by
    rw [G.geodesicEdgeMax_def, G.geodesicEdgeMax_def, bridgeGraph_src, bridgeGraph_tgt,
      bridgeGraph_src, bridgeGraph_tgt, bridgeGraph_len1, bridgeGraph_len2]
  exact absurd (h.2 h1 h2 heq) (by decide)

/-- Nontrivial negative witness failing `IsGenericFrom`: the 2-vertex, 3-edge bridge graph with
edge lengths `(1, 1, 2)`. -/
theorem exists_not_isGenericFrom_nontrivial :
    ∃ (G : MetricGraph Bool (Fin 3) Empty) (_ : Nontrivial G.Point) (_ : Fact G.IsPreconnected),
      ¬ G.IsGenericFrom false := by
  have ha : (0 : ℝ) < 1 := zero_lt_one
  have hc : (0 : ℝ) < 2 := two_pos
  set G := bridgeGraph 1 1 2 ha ha hc
  refine ⟨G, inferInstance, inferInstance, fun hgen ↦ ?_⟩
  have hdist := bridgeGraph_dist ha ha hc le_rfl (by norm_num)
  obtain ⟨_, _, huniq⟩ := hgen true
  let p0 : G.Walk false true := .consFwd 0 rfl rfl (.nil true)
  let p1 : G.Walk false true := .consFwd 1 rfl rfl (.nil true)
  have hp0 : G.IsShortestWalk p0 := by
    rw [G.isShortestWalk_iff, hdist]; change G.edgeLen 0 + 0 = 1
    rw [add_zero]; exact bridgeGraph_len0 ha ha hc
  have hp1 : G.IsShortestWalk p1 := by
    rw [G.isShortestWalk_iff, hdist]; change G.edgeLen 1 + 0 = 1
    rw [add_zero]; exact bridgeGraph_len1 ha ha hc
  exact absurd (List.cons.inj (congrArg Walk.edges ((huniq p0 hp0).trans (huniq p1 hp1).symm))).1
    (by decide)

end SeparationWitnesses
end GenericAndShortestPathTree

end MetricGraph
