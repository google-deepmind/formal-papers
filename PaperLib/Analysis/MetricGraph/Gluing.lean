module

public import PaperLib.Analysis.MetricGraph.Metric

import Mathlib.Basic.Finite.Sum

/-!
# Metric Multigraph Gluing, Canonical Rayless Families, and Edge Subdivision

Canonical finite rayless metric multigraph families (`Ray := Empty`), pointed wedge sums, and
interior bounded-edge subdivisions, with exact shortest-path metrics, combinatorial class
preservation, and global surjective isometries:
1. **Canonical rayless families**: `trivialTree` ($\mathcal{T}_0$), `segmentGraph` ($\mathcal{I}_L$)
   with `segmentGraphIccIsometryEquiv`, `bouquetGraph` ($\mathcal{B}_m(\ell)$), and `cycleGraph`
   ($\mathcal{C}_L := \mathcal{B}_1(L)$).
2. **Pointed wedge sum**: `WedgeVertex`, `wedgeVertexInl`/`Inr`, `pointedWedge`
   ($\mathcal{G}_1 \vee_{v_1 \sim v_2} \mathcal{G}_2$), branch inclusions, $1$-Lipschitz
   retractions, global isometries, exact cross-branch distance, rayless `pointedWedgeRayless` with
   `pointedWedgeRaylessCombIso`, and `attachLeafSegment`.
3. **Interior bounded-edge subdivision**: `SubdivideEdgeIdx`, `subdivideEdge`
   ($\mathrm{Subdiv}(\mathcal{G}, e_0, t_0)$), global surjective isometry
   `subdivideEdgeIsometryEquiv`, `exists_vertexRooted_isometryEquiv`, `subdivideCycleSwapIso`, and
   point-transitive self-isometries `cycleGraphSelfIsometry` of $\mathcal{C}_L$.
4. **Nontrivial witnesses**: positive `[Nontrivial]` witnesses plus edgeless sharpness witnesses.

## Main declarations

- `MetricGraph.trivialTree`, `isConnected_trivialTree`, `isCompactGraph_trivialTree`,
  `instFactIsConnectedTrivialTree`, `not_isFiniteGraph_trivialTree`
- `MetricGraph.segmentGraph`, `isConnected_segmentGraph`, `isFiniteGraph_segmentGraph`,
  `isCompactGraph_segmentGraph`, `instFactIsConnectedSegmentGraph`,
  `dist_segmentGraph_edgeMap_eq_abs_sub`, `segmentGraphIccIsometryEquiv`
- `MetricGraph.bouquetGraph`, `isConnected_bouquetGraph`, `isCompactGraph_bouquetGraph`,
  `isFiniteGraph_bouquetGraph`, `instFactIsConnectedBouquetGraph`,
  `dist_bouquetGraph_vertex_edgeMap`, `not_isFiniteGraph_bouquetGraph_zero`
- `MetricGraph.cycleGraph`, `isConnected_cycleGraph`, `isFiniteGraph_cycleGraph`,
  `isCompactGraph_cycleGraph`, `instFactIsConnectedCycleGraph`, `dist_cycleGraph_le_half`
- `MetricGraph.WedgeVertex`, `card_wedgeVertex`, `wedgeVertexInl`, `wedgeVertexInr`,
  `pointedWedge`, `pointedWedgeInl`, `pointedWedgeInr`, `pointedWedgeRetractLeft`,
  `pointedWedgeRetractRight`, `isometry_pointedWedgeInl`, `isometry_pointedWedgeInr`,
  `dist_pointedWedgeInl_pointedWedgeInr`, `pointedWedgeRayless`, `pointedWedgeRaylessCombIso`,
  `attachLeafSegment`
- `MetricGraph.SubdivideEdgeIdx`, `card_subdivideEdgeIdx`, `subdivideEdge`,
  `subdivideEdgeIsometryEquiv`, `exists_vertexRooted_isometryEquiv`, `subdivideCycleSwapIso`,
  `cycleGraphSelfIsometry`
- `MetricGraph.exists_segmentGraph_nontrivial`, `exists_cycleGraph_nontrivial`,
  `exists_pointedWedge_nontrivial`, `exists_subdivideEdge_nontrivial`
-/

@[expose] public section

namespace MetricGraph

private lemma card_subtype_ne {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    Fintype.card {x : α // x ≠ a} + 1 = Fintype.card α := by
  have e : Option {x : α // x ≠ a} ≃ α :=
    ⟨fun | none => a | some x => x.val, fun x ↦ if h : x = a then none else some ⟨x, h⟩,
     fun o ↦ by cases o with | none => simp | some x => simp [x.property],
     fun x ↦ by by_cases h : x = a <;> simp [h]⟩
  rw [← Fintype.card_congr e, Fintype.card_option]

private lemma min_sub_le_half {a b : ℝ} : min a (b - a) ≤ b / 2 := by
  rcases le_total a (b - a) with h | h
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

private lemma map_edgeMap_eq {V₁ E₁ R₁ V₂ E₂ R₂ : Type*}
    {G : MetricGraph V₁ E₁ R₁} {H : MetricGraph V₂ E₂ R₂} (f : G.Point → H.Point)
    (e : E₁) (e' : E₂) (hlen : H.edgeLen e' = G.edgeLen e)
    (h0 : f (.vertex (G.src e)) = .vertex (H.src e'))
    (hl : f (.vertex (G.tgt e)) = .vertex (H.tgt e'))
    (hmid : ∀ t (ht : t ∈ Set.Ioo 0 (G.edgeLen e)),
      f (.edge e ⟨t, ht⟩) = .edge e' ⟨t, ht.1, ht.2.trans_eq hlen.symm⟩) (t : ℝ) :
    f (G.edgeMap e t) = H.edgeMap e' t := by
  by_cases ht0 : t ≤ 0
  · rw [G.edgeMap_of_le_zero e ht0, H.edgeMap_of_le_zero e' ht0, h0]
  · by_cases htl : G.edgeLen e ≤ t
    · rw [G.edgeMap_of_ge_edgeLen e htl, H.edgeMap_of_ge_edgeLen e' (hlen.trans_le htl), hl]
    · have ht : t ∈ Set.Ioo 0 (G.edgeLen e) := ⟨not_le.mp ht0, not_le.mp htl⟩
      rw [G.edgeMap_of_mem_Ioo e ht, H.edgeMap_of_mem_Ioo e' ⟨ht.1, ht.2.trans_eq hlen.symm⟩,
        hmid t ht]

private lemma map_rayMap_eq {V₁ E₁ R₁ V₂ E₂ R₂ : Type*}
    {G : MetricGraph V₁ E₁ R₁} {H : MetricGraph V₂ E₂ R₂} (f : G.Point → H.Point)
    (r : R₁) (r' : R₂) (h0 : f (.vertex (G.rayOrigin r)) = .vertex (H.rayOrigin r'))
    (hpos : ∀ t : Set.Ioi (0 : ℝ), f (.ray r t) = .ray r' t) (t : ℝ) :
    f (G.rayMap r t) = H.rayMap r' t := by
  by_cases ht0 : t ≤ 0
  · rw [G.rayMap_of_le_zero r ht0, H.rayMap_of_le_zero r' ht0, h0]
  · rw [G.rayMap_of_pos r (not_le.mp ht0), H.rayMap_of_pos r' (not_le.mp ht0), hpos]

private lemma abs_dist_sub_dist_le_aux {X : Type*} [PseudoMetricSpace X] (p a b : X) :
    |dist p b - dist p a| ≤ dist a b := by
  rw [dist_comm p b, dist_comm p a]; exact (abs_dist_sub_le b a p).trans_eq (dist_comm b a)

private lemma dist_map_le_of_edge_ray {V₁ E₁ R₁ V₂ E₂ R₂ : Type*}
    {G : MetricGraph V₁ E₁ R₁} {H : MetricGraph V₂ E₂ R₂}
    [Fact G.IsPreconnected] [Fact H.IsPreconnected] (f : G.Point → H.Point)
    (hE : ∀ e, ∀ s ∈ Set.Icc 0 (G.edgeLen e), ∀ t ∈ Set.Icc 0 (G.edgeLen e),
      dist (f (G.edgeMap e s)) (f (G.edgeMap e t)) ≤ |t - s|)
    (hR : ∀ r, ∀ s ≥ 0, ∀ t ≥ 0, dist (f (G.rayMap r s)) (f (G.rayMap r t)) ≤ |t - s|)
    (x y : G.Point) : dist (f x) (f y) ≤ dist x y := by
  have h := G.abs_sub_le_dist_of_edge_ray_lipschitz (f := fun z ↦ dist (f x) (f z))
    (fun e s hs t ht ↦ (abs_dist_sub_dist_le_aux _ _ _).trans (hE e s hs t ht))
    (fun r s hs t ht ↦ (abs_dist_sub_dist_le_aux _ _ _).trans (hR r s hs t ht)) x y
  simpa [dist_self, abs_of_nonneg dist_nonneg] using h

/-! ### 1. Canonical Finite Rayless Metric Graph Families -/

section CanonicalFamilies

/-- The trivial metric tree $\mathcal{T}_0$: a single vertex `()` with no bounded edges or rays. -/
def trivialTree : MetricGraph PUnit.{1} Empty Empty :=
  ofEdgeLen Empty.elim Empty.elim Empty.elim (fun e ↦ e.elim) Empty.elim
lemma trivialTree_def :
    trivialTree = ofEdgeLen Empty.elim Empty.elim Empty.elim (fun e ↦ e.elim) Empty.elim := rfl
/-- `trivialTree` is walk-preconnected. -/
theorem isPreconnected_trivialTree : trivialTree.IsPreconnected := fun u v ↦ by
  cases u; cases v; exact ⟨.nil ()⟩
/-- `trivialTree` is connected. -/
theorem isConnected_trivialTree : trivialTree.IsConnected := ⟨⟨()⟩, isPreconnected_trivialTree⟩
/-- `trivialTree` is combinatorially compact. -/
theorem isCompactGraph_trivialTree : trivialTree.IsCompactGraph := by
  rw [isCompactGraph_iff]; exact ⟨inferInstance, inferInstance⟩
/-- `Fact` instance witnessing connectedness of `trivialTree`. -/
instance instFactIsConnectedTrivialTree : Fact trivialTree.IsConnected := ⟨isConnected_trivialTree⟩
/-- Every point of `trivialTree` equals the unique vertex `.vertex ()`. -/
theorem trivialTree_point_eq_vertex (x : trivialTree.Point) : x = .vertex () := by
  cases x with | vertex u => cases u; rfl | edge e _ => exact e.elim | ray r _ => exact r.elim
/-- `trivialTree` is not in `IsFiniteGraph` because it has neither bounded edges nor rays. -/
theorem not_isFiniteGraph_trivialTree : ¬ trivialTree.IsFiniteGraph := by
  rw [isFiniteGraph_iff_connected_and_finite_edges]; rintro ⟨_, ⟨e | r⟩, _, _⟩
  exacts [e.elim, r.elim]

section SegmentGraph
variable (L : ℝ) (hL : 0 < L)
/-- Single-segment rayless metric graph $\mathcal{I}_L$: one bounded edge `()` from `false` to
`true` of length `L > 0`. -/
def segmentGraph : MetricGraph Bool PUnit.{1} Empty :=
  ofEdgeLen (fun _ ↦ false) (fun _ ↦ true) (fun _ ↦ L) (fun _ ↦ hL) Empty.elim
lemma segmentGraph_def : segmentGraph L hL =
    ofEdgeLen (fun _ ↦ false) (fun _ ↦ true) (fun _ ↦ L) (fun _ ↦ hL) Empty.elim := rfl
@[simp, grind =] lemma segmentGraph_src (e : PUnit.{1}) : (segmentGraph L hL).src e = false := rfl
@[simp, grind =] lemma segmentGraph_tgt (e : PUnit.{1}) : (segmentGraph L hL).tgt e = true := rfl
@[simp, grind =] lemma segmentGraph_edgeLen (e : PUnit.{1}) :
    (segmentGraph L hL).edgeLen e = L := rfl
/-- `segmentGraph L hL` is walk-preconnected. -/
theorem isPreconnected_segmentGraph : (segmentGraph L hL).IsPreconnected := fun u v ↦ by
  cases u <;> cases v
  exacts [⟨.nil false⟩, ⟨.consFwd () rfl rfl (.nil true)⟩, ⟨.consBwd () rfl rfl (.nil false)⟩,
    ⟨.nil true⟩]
/-- `segmentGraph L hL` is connected. -/
theorem isConnected_segmentGraph : (segmentGraph L hL).IsConnected :=
  ⟨⟨false⟩, isPreconnected_segmentGraph L hL⟩
/-- `segmentGraph L hL` is combinatorially compact. -/
theorem isCompactGraph_segmentGraph : (segmentGraph L hL).IsCompactGraph := by
  rw [isCompactGraph_iff]; exact ⟨inferInstance, inferInstance⟩
/-- `segmentGraph L hL` belongs to the finite metric graph class `IsFiniteGraph`. -/
theorem isFiniteGraph_segmentGraph : (segmentGraph L hL).IsFiniteGraph := by
  rw [isFiniteGraph_iff_connected_and_finite_edges]
  exact ⟨isConnected_segmentGraph L hL, ⟨.inl ()⟩, inferInstance, inferInstance⟩
/-- `Fact` instance witnessing connectedness of `segmentGraph L hL`. -/
instance instFactIsConnectedSegmentGraph : Fact (segmentGraph L hL).IsConnected :=
  ⟨isConnected_segmentGraph L hL⟩

/-- Coordinate map `(segmentGraph L hL).Point → ℝ` sending `false ↦ 0`, `true ↦ L`, `(.edge _ t) ↦
t`. -/
def segmentCoord : (segmentGraph L hL).Point → ℝ
  | .vertex false => 0 | .vertex true => L | .edge _ t => t.val | .ray r _ => r.elim
lemma segmentCoord_def (x : (segmentGraph L hL).Point) : segmentCoord L hL x = match x with
    | .vertex false => 0 | .vertex true => L | .edge _ t => t.val | .ray r _ => r.elim := by
  cases x <;> rfl
@[simp, grind =] lemma segmentCoord_vertex_false : segmentCoord L hL (.vertex false) = 0 := rfl
@[simp, grind =] lemma segmentCoord_vertex_true : segmentCoord L hL (.vertex true) = L := rfl
@[simp, grind =] lemma segmentCoord_edge (e : PUnit.{1})
    (t : Set.Ioo (0 : ℝ) ((segmentGraph L hL).edgeLen e)) :
    segmentCoord L hL (.edge e t) = t.val := rfl
lemma segmentCoord_mem_Icc (x : (segmentGraph L hL).Point) :
    segmentCoord L hL x ∈ Set.Icc 0 L := by
  cases x with
  | vertex b => cases b <;> simp [hL.le] | edge _ t => exact ⟨t.property.1.le, t.property.2.le⟩
  | ray r _ => exact r.elim
@[simp, grind =] lemma segmentCoord_edgeMap {t : ℝ} (ht : t ∈ Set.Icc 0 L) :
    segmentCoord L hL ((segmentGraph L hL).edgeMap () t) = t := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [(segmentGraph L hL).edgeMap_zero ()]; rfl
  · rcases eq_or_lt_of_le ht.2 with htL | htl
    · have h1 : (segmentGraph L hL).edgeMap () L = .vertex true :=
        (segmentGraph L hL).edgeMap_edgeLen ()
      rw [htL, h1]; rfl
    · rw [(segmentGraph L hL).edgeMap_of_mem_Ioo () ⟨ht0, htl⟩]; rfl

/-- Exact shortest-path distance along `segmentGraph L hL`: for `s, t ∈ Set.Icc 0 L`,
`dist ((segmentGraph L hL).edgeMap () s) ((segmentGraph L hL).edgeMap () t) = |t - s|`. -/
theorem dist_segmentGraph_edgeMap_eq_abs_sub {s t : ℝ} (hs : s ∈ Set.Icc 0 L)
    (ht : t ∈ Set.Icc 0 L) :
    dist ((segmentGraph L hL).edgeMap () s) ((segmentGraph L hL).edgeMap () t) = |t - s| := by
  refine le_antisymm ((segmentGraph L hL).dist_edgeMap_le () s t) ?_
  have h := (segmentGraph L hL).abs_sub_le_dist_of_edge_ray_lipschitz (f := segmentCoord L hL)
    (fun e u hu v hv ↦ by cases e; rw [segmentCoord_edgeMap L hL hu, segmentCoord_edgeMap L hL hv])
    (fun r ↦ r.elim) ((segmentGraph L hL).edgeMap () s) ((segmentGraph L hL).edgeMap () t)
  rwa [segmentCoord_edgeMap L hL hs, segmentCoord_edgeMap L hL ht] at h
/-- Distance between the two vertices of `segmentGraph L hL` equals `L`. -/
@[simp, grind =] theorem dist_segmentGraph_false_true :
    dist (Point.vertex false : (segmentGraph L hL).Point) (.vertex true) = L := by
  have h := dist_segmentGraph_edgeMap_eq_abs_sub L hL
    (Set.left_mem_Icc.mpr hL.le) (Set.right_mem_Icc.mpr hL.le)
  have h0 : (segmentGraph L hL).edgeMap () 0 = .vertex false := (segmentGraph L hL).edgeMap_zero ()
  have h1 : (segmentGraph L hL).edgeMap () L = .vertex true :=
    (segmentGraph L hL).edgeMap_edgeLen ()
  rwa [h0, h1, sub_zero, abs_of_pos hL] at h
lemma segmentGraph_edgeMap_segmentCoord (x : (segmentGraph L hL).Point) :
    (segmentGraph L hL).edgeMap () (segmentCoord L hL x) = x := by
  cases x with
  | vertex b => cases b with
    | false => exact (segmentGraph L hL).edgeMap_zero ()
    | true => exact (segmentGraph L hL).edgeMap_edgeLen ()
  | edge e t => cases e; exact (segmentGraph L hL).edgeMap_coe_Ioo () t
  | ray r _ => exact r.elim

/-- Explicit global surjective isometry `(segmentGraph L hL).Point ≃ᵢ Set.Icc (0 : ℝ) L`. -/
noncomputable def segmentGraphIccIsometryEquiv :
    (segmentGraph L hL).Point ≃ᵢ Set.Icc (0 : ℝ) L where
  toFun x := ⟨segmentCoord L hL x, segmentCoord_mem_Icc L hL x⟩
  invFun t := (segmentGraph L hL).edgeMap () t.val
  left_inv x := segmentGraph_edgeMap_segmentCoord L hL x
  right_inv t := Subtype.ext (segmentCoord_edgeMap L hL t.property)
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    change dist (⟨segmentCoord L hL x, _⟩ : Set.Icc (0 : ℝ) L) ⟨segmentCoord L hL y, _⟩ = dist x y
    conv_rhs => rw [← segmentGraph_edgeMap_segmentCoord L hL x,
      ← segmentGraph_edgeMap_segmentCoord L hL y]
    rw [dist_segmentGraph_edgeMap_eq_abs_sub L hL (segmentCoord_mem_Icc L hL x)
      (segmentCoord_mem_Icc L hL y), Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
lemma segmentGraphIccIsometryEquiv_def (x : (segmentGraph L hL).Point) :
    (segmentGraphIccIsometryEquiv L hL x).val = segmentCoord L hL x := rfl
@[simp, grind =] lemma segmentGraphIccIsometryEquiv_vertex_false :
    (segmentGraphIccIsometryEquiv L hL (.vertex false)).val = 0 := rfl
@[simp, grind =] lemma segmentGraphIccIsometryEquiv_vertex_true :
    (segmentGraphIccIsometryEquiv L hL (.vertex true)).val = L := rfl
@[simp, grind =] lemma segmentGraphIccIsometryEquiv_edgeMap {t : ℝ} (ht : t ∈ Set.Icc 0 L) :
    (segmentGraphIccIsometryEquiv L hL ((segmentGraph L hL).edgeMap () t)).val = t :=
  segmentCoord_edgeMap L hL ht
@[simp, grind =] lemma segmentGraphIccIsometryEquiv_symm_apply (t : Set.Icc (0 : ℝ) L) :
    (segmentGraphIccIsometryEquiv L hL).symm t = (segmentGraph L hL).edgeMap () t.val := rfl
end SegmentGraph

section BouquetGraph
variable (m : ℕ) (ℓ : Fin m → ℝ) (hℓ : ∀ i, 0 < ℓ i)
/-- The $m$-loop bouquet metric graph $\mathcal{B}_m(\ell)$: single vertex `()`, `m` self-loops. -/
def bouquetGraph : MetricGraph PUnit.{1} (Fin m) Empty :=
  ofEdgeLen (fun _ ↦ ()) (fun _ ↦ ()) ℓ hℓ Empty.elim
lemma bouquetGraph_def :
    bouquetGraph m ℓ hℓ = ofEdgeLen (fun _ ↦ ()) (fun _ ↦ ()) ℓ hℓ Empty.elim := rfl
@[simp, grind =] lemma bouquetGraph_src (i : Fin m) : (bouquetGraph m ℓ hℓ).src i = () := rfl
@[simp, grind =] lemma bouquetGraph_tgt (i : Fin m) : (bouquetGraph m ℓ hℓ).tgt i = () := rfl
@[simp, grind =] lemma bouquetGraph_edgeLen (i : Fin m) :
    (bouquetGraph m ℓ hℓ).edgeLen i = ℓ i := rfl
/-- `bouquetGraph m ℓ hℓ` is walk-preconnected. -/
theorem isPreconnected_bouquetGraph : (bouquetGraph m ℓ hℓ).IsPreconnected := fun u v ↦ by
  cases u; cases v; exact ⟨.nil ()⟩
/-- `bouquetGraph m ℓ hℓ` is connected. -/
theorem isConnected_bouquetGraph : (bouquetGraph m ℓ hℓ).IsConnected :=
  ⟨⟨()⟩, isPreconnected_bouquetGraph m ℓ hℓ⟩
/-- `bouquetGraph m ℓ hℓ` is combinatorially compact. -/
theorem isCompactGraph_bouquetGraph : (bouquetGraph m ℓ hℓ).IsCompactGraph := by
  rw [isCompactGraph_iff]; exact ⟨inferInstance, inferInstance⟩
/-- `Fact` instance witnessing connectedness of `bouquetGraph m ℓ hℓ`. -/
instance instFactIsConnectedBouquetGraph : Fact (bouquetGraph m ℓ hℓ).IsConnected :=
  ⟨isConnected_bouquetGraph m ℓ hℓ⟩
/-- Exact shortest-path distance along loop `i` of `bouquetGraph m ℓ hℓ`. -/
theorem dist_bouquetGraph_edgeMap_same (i : Fin m) {s t : ℝ} (hs : s ∈ Set.Icc 0 (ℓ i))
    (ht : t ∈ Set.Icc 0 (ℓ i)) :
    dist ((bouquetGraph m ℓ hℓ).edgeMap i s) ((bouquetGraph m ℓ hℓ).edgeMap i t) =
      min |t - s| (ℓ i - |t - s|) := by
  simpa [dist_self] using (bouquetGraph m ℓ hℓ).dist_edgeMap_eq_min i hs ht
/-- Exact distance from the base vertex `()` to a point along loop `i` of `bouquetGraph m ℓ hℓ`. -/
theorem dist_bouquetGraph_vertex_edgeMap (i : Fin m) {t : ℝ} (ht : t ∈ Set.Icc 0 (ℓ i)) :
    dist (Point.vertex () : (bouquetGraph m ℓ hℓ).Point) ((bouquetGraph m ℓ hℓ).edgeMap i t) =
      min t (ℓ i - t) := by
  have h := dist_bouquetGraph_edgeMap_same m ℓ hℓ i (Set.left_mem_Icc.mpr (hℓ i).le) ht
  have h0 : (bouquetGraph m ℓ hℓ).edgeMap i 0 = .vertex () := (bouquetGraph m ℓ hℓ).edgeMap_zero i
  simpa [h0, abs_of_nonneg ht.1] using h
/-- Distance from `()` to any point on loop `i` of `bouquetGraph m ℓ hℓ` is at most `ℓ i / 2`. -/
theorem dist_bouquetGraph_vertex_edgeMap_le_half (i : Fin m) {t : ℝ} (ht : t ∈ Set.Icc 0 (ℓ i)) :
    dist (Point.vertex () : (bouquetGraph m ℓ hℓ).Point) ((bouquetGraph m ℓ hℓ).edgeMap i t) ≤
      ℓ i / 2 := by
  rw [dist_bouquetGraph_vertex_edgeMap m ℓ hℓ i ht]; exact min_sub_le_half
/-- Equality `dist (.vertex ()) (edgeMap i t) = ℓ i / 2` holds iff `t = ℓ i / 2`. -/
theorem dist_bouquetGraph_vertex_edgeMap_eq_half_iff (i : Fin m) {t : ℝ}
    (ht : t ∈ Set.Icc 0 (ℓ i)) :
    dist (Point.vertex () : (bouquetGraph m ℓ hℓ).Point) ((bouquetGraph m ℓ hℓ).edgeMap i t) =
      ℓ i / 2 ↔ t = ℓ i / 2 := by
  rw [dist_bouquetGraph_vertex_edgeMap m ℓ hℓ i ht]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, show ℓ i - ℓ i / 2 = ℓ i / 2 by ring, min_self]⟩
  rcases le_total t (ℓ i - t) with hle | hle
  · rw [min_eq_left hle] at h; linarith
  · rw [min_eq_right hle] at h; linarith
end BouquetGraph

/-- For `0 < m`, `bouquetGraph m ℓ hℓ` belongs to `IsFiniteGraph`. -/
theorem isFiniteGraph_bouquetGraph {m : ℕ} (hm : 0 < m) (ℓ : Fin m → ℝ) (hℓ : ∀ i, 0 < ℓ i) :
    (bouquetGraph m ℓ hℓ).IsFiniteGraph := by
  rw [isFiniteGraph_iff_connected_and_finite_edges]
  exact ⟨isConnected_bouquetGraph m ℓ hℓ, ⟨.inl ⟨0, hm⟩⟩, inferInstance, inferInstance⟩
/-- For `m = 0`, `bouquetGraph 0 ℓ hℓ` is not in `IsFiniteGraph`. -/
theorem not_isFiniteGraph_bouquetGraph_zero (ℓ : Fin 0 → ℝ) (hℓ : ∀ i, 0 < ℓ i) :
    ¬ (bouquetGraph 0 ℓ hℓ).IsFiniteGraph := by
  rw [isFiniteGraph_iff_connected_and_finite_edges]; rintro ⟨_, ⟨i | r⟩, _, _⟩
  exacts [Fin.elim0 i, r.elim]

section CycleGraph
variable (L : ℝ) (hL : 0 < L)
/-- The single-cycle metric graph $\mathcal{C}_L := \mathcal{B}_1(L)$ of circumference `L > 0`. -/
def cycleGraph : MetricGraph PUnit.{1} (Fin 1) Empty := bouquetGraph 1 (fun _ ↦ L) (fun _ ↦ hL)
lemma cycleGraph_def : cycleGraph L hL = bouquetGraph 1 (fun _ ↦ L) (fun _ ↦ hL) := rfl
@[simp, grind =] lemma cycleGraph_src (i : Fin 1) : (cycleGraph L hL).src i = () := rfl
@[simp, grind =] lemma cycleGraph_tgt (i : Fin 1) : (cycleGraph L hL).tgt i = () := rfl
@[simp, grind =] lemma cycleGraph_edgeLen (i : Fin 1) : (cycleGraph L hL).edgeLen i = L := rfl
/-- `cycleGraph L hL` is walk-preconnected. -/
theorem isPreconnected_cycleGraph : (cycleGraph L hL).IsPreconnected :=
  isPreconnected_bouquetGraph 1 (fun _ ↦ L) (fun _ ↦ hL)
/-- `cycleGraph L hL` is connected. -/
theorem isConnected_cycleGraph : (cycleGraph L hL).IsConnected :=
  isConnected_bouquetGraph 1 (fun _ ↦ L) (fun _ ↦ hL)
/-- `cycleGraph L hL` is combinatorially compact. -/
theorem isCompactGraph_cycleGraph : (cycleGraph L hL).IsCompactGraph :=
  isCompactGraph_bouquetGraph 1 (fun _ ↦ L) (fun _ ↦ hL)
/-- `cycleGraph L hL` belongs to `IsFiniteGraph`. -/
theorem isFiniteGraph_cycleGraph : (cycleGraph L hL).IsFiniteGraph :=
  isFiniteGraph_bouquetGraph Nat.one_pos (fun _ ↦ L) (fun _ ↦ hL)
/-- `Fact` instance witnessing connectedness of `cycleGraph L hL`. -/
instance instFactIsConnectedCycleGraph : Fact (cycleGraph L hL).IsConnected :=
  ⟨isConnected_cycleGraph L hL⟩
lemma cycleGraph_exists_edgeMap (x : (cycleGraph L hL).Point) :
    ∃ t ∈ Set.Icc (0 : ℝ) L, (cycleGraph L hL).edgeMap 0 t = x := by
  cases x with
  | vertex u => cases u; exact ⟨0, ⟨le_rfl, hL.le⟩, (cycleGraph L hL).edgeMap_zero 0⟩
  | edge i t =>
    obtain rfl : i = 0 := Subsingleton.elim i 0
    exact ⟨t.val, ⟨t.property.1.le, t.property.2.le⟩, (cycleGraph L hL).edgeMap_coe_Ioo 0 t⟩
  | ray r _ => exact r.elim
/-- Exact shortest-path distance along `cycleGraph L hL`. -/
theorem dist_cycleGraph_edgeMap {s t : ℝ} (hs : s ∈ Set.Icc 0 L) (ht : t ∈ Set.Icc 0 L) :
    dist ((cycleGraph L hL).edgeMap 0 s) ((cycleGraph L hL).edgeMap 0 t) =
      min |t - s| (L - |t - s|) :=
  dist_bouquetGraph_edgeMap_same 1 (fun _ ↦ L) (fun _ ↦ hL) 0 hs ht
/-- Any two points of `cycleGraph L hL` lie at distance at most `L / 2`. -/
theorem dist_cycleGraph_le_half (x y : (cycleGraph L hL).Point) : dist x y ≤ L / 2 := by
  obtain ⟨s, hs, rfl⟩ := cycleGraph_exists_edgeMap L hL x
  obtain ⟨t, ht, rfl⟩ := cycleGraph_exists_edgeMap L hL y
  rw [dist_cycleGraph_edgeMap L hL hs ht]; exact min_sub_le_half
/-- `cycleGraph L hL` always has a nontrivial point carrier. -/
instance instNontrivialPointCycleGraph : Nontrivial (cycleGraph L hL).Point :=
  ⟨⟨.vertex (), (cycleGraph L hL).edgeMidpoint 0, fun h ↦ by
    rw [MetricGraph.edgeMidpoint_def] at h; cases h⟩⟩
end CycleGraph
end CanonicalFamilies

/-! ### 2. Pointed Wedge Sum and Leaf Attachment -/

section PointedWedge

universe u₁ u₂ v₁ v₂ w₁ w₂

/-- Vertex index type for the pointed wedge sum $\mathcal{G}_1 \vee_{v_1 \sim v_2} \mathcal{G}_2$:
`V₁ ⊕ {w : V₂ // w ≠ v₂}`, identifying `v₂` with `Sum.inl v₁`. -/
abbrev WedgeVertex (V₁ : Type u₁) (V₂ : Type u₂) (v₂ : V₂) : Type (max u₁ u₂) :=
  V₁ ⊕ {w : V₂ // w ≠ v₂}

/-- Cardinality identity for `WedgeVertex`: `|V₁ ∨ V₂| + 1 = |V₁| + |V₂|`. -/
theorem card_wedgeVertex {V₁ : Type u₁} {V₂ : Type u₂} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₂] (v₂ : V₂) :
    Fintype.card (WedgeVertex V₁ V₂ v₂) + 1 = Fintype.card V₁ + Fintype.card V₂ := by
  rw [Fintype.card_sum, add_assoc, card_subtype_ne v₂]

/-- Left vertex inclusion `V₁ → WedgeVertex V₁ V₂ v₂`. -/
def wedgeVertexInl {V₁ : Type u₁} {V₂ : Type u₂} {v₂ : V₂} (u : V₁) : WedgeVertex V₁ V₂ v₂ := .inl u
lemma wedgeVertexInl_def {V₁ : Type u₁} {V₂ : Type u₂} {v₂ : V₂} (u : V₁) :
    wedgeVertexInl (v₂ := v₂) u = .inl u := rfl
lemma wedgeVertexInl_injective {V₁ : Type u₁} {V₂ : Type u₂} {v₂ : V₂} :
    Function.Injective (wedgeVertexInl (V₁ := V₁) (v₂ := v₂)) := fun _ _ h ↦ Sum.inl.inj h

/-- Right vertex inclusion `V₂ → WedgeVertex V₁ V₂ v₂`, sending `v₂` to `Sum.inl v₁`. -/
noncomputable def wedgeVertexInr {V₁ : Type u₁} {V₂ : Type u₂} (v₁ : V₁) (v₂ : V₂) (w : V₂) :
    WedgeVertex V₁ V₂ v₂ := by
  classical exact if h : w = v₂ then .inl v₁ else .inr ⟨w, h⟩
lemma wedgeVertexInr_def {V₁ : Type u₁} {V₂ : Type u₂} [DecidableEq V₂] (v₁ : V₁) (v₂ w : V₂) :
    wedgeVertexInr v₁ v₂ w = if h : w = v₂ then .inl v₁ else .inr ⟨w, h⟩ := by
  simp only [wedgeVertexInr]; split_ifs <;> rfl
@[simp, grind =] lemma wedgeVertexInr_self {V₁ : Type u₁} {V₂ : Type u₂} (v₁ : V₁) (v₂ : V₂) :
    wedgeVertexInr v₁ v₂ v₂ = .inl v₁ := by classical simp [wedgeVertexInr]
@[simp, grind =] lemma wedgeVertexInr_of_ne {V₁ : Type u₁} {V₂ : Type u₂} (v₁ : V₁) {v₂ w : V₂}
    (h : w ≠ v₂) : wedgeVertexInr v₁ v₂ w = .inr ⟨w, h⟩ := by classical simp [wedgeVertexInr, h]
lemma wedgeVertexInr_injective {V₁ : Type u₁} {V₂ : Type u₂} (v₁ : V₁) (v₂ : V₂) :
    Function.Injective (wedgeVertexInr v₁ v₂) := by
  intro w₁ w₂ hw; by_cases h₁ : w₁ = v₂ <;> by_cases h₂ : w₂ = v₂
  · exact h₁.trans h₂.symm
  · rw [h₁, wedgeVertexInr_self, wedgeVertexInr_of_ne v₁ h₂] at hw; cases hw
  · rw [wedgeVertexInr_of_ne v₁ h₁, h₂, wedgeVertexInr_self] at hw; cases hw
  · rw [wedgeVertexInr_of_ne v₁ h₁, wedgeVertexInr_of_ne v₁ h₂] at hw
    exact congrArg Subtype.val (Sum.inr.inj hw)
@[simp, grind =] lemma wedgeVertexInl_eq_wedgeVertexInr_iff {V₁ : Type u₁} {V₂ : Type u₂}
    {v₁ : V₁} {v₂ : V₂} {u : V₁} {w : V₂} :
    wedgeVertexInl (v₂ := v₂) u = wedgeVertexInr v₁ v₂ w ↔ u = v₁ ∧ w = v₂ := by
  by_cases hw : w = v₂
  · subst hw; rw [wedgeVertexInr_self, wedgeVertexInl_def]; simp
  · rw [wedgeVertexInr_of_ne v₁ hw, wedgeVertexInl_def]; simp [hw]

variable {V₁ : Type u₁} {BEdge₁ : Type v₁} {Ray₁ : Type w₁}
  {V₂ : Type u₂} {BEdge₂ : Type v₂} {Ray₂ : Type w₂}

/-- Pointed wedge sum $\mathcal{G}_1 \vee_{v_1 \sim v_2} \mathcal{G}_2$ gluing two metric
multigraphs at basepoint vertices `v₁ : V₁` and `v₂ : V₂`. -/
noncomputable def pointedWedge (G₁ : MetricGraph V₁ BEdge₁ Ray₁)
    (G₂ : MetricGraph V₂ BEdge₂ Ray₂) (v₁ : V₁) (v₂ : V₂) :
    MetricGraph (WedgeVertex V₁ V₂ v₂) (BEdge₁ ⊕ BEdge₂) (Ray₁ ⊕ Ray₂) where
  src := Sum.elim (fun e ↦ wedgeVertexInl (G₁.src e)) (fun e ↦ wedgeVertexInr v₁ v₂ (G₂.src e))
  tgt := Sum.elim (fun e ↦ wedgeVertexInl (G₁.tgt e)) (fun e ↦ wedgeVertexInr v₁ v₂ (G₂.tgt e))
  edgeLenPos := Sum.elim G₁.edgeLenPos G₂.edgeLenPos
  rayOrigin := Sum.elim (fun r ↦ wedgeVertexInl (G₁.rayOrigin r))
    (fun r ↦ wedgeVertexInr v₁ v₂ (G₂.rayOrigin r))
lemma pointedWedge_def (G₁ : MetricGraph V₁ BEdge₁ Ray₁) (G₂ : MetricGraph V₂ BEdge₂ Ray₂)
    (v₁ : V₁) (v₂ : V₂) : G₁.pointedWedge G₂ v₁ v₂ =
      ⟨Sum.elim (fun e ↦ wedgeVertexInl (G₁.src e)) (fun e ↦ wedgeVertexInr v₁ v₂ (G₂.src e)),
       Sum.elim (fun e ↦ wedgeVertexInl (G₁.tgt e)) (fun e ↦ wedgeVertexInr v₁ v₂ (G₂.tgt e)),
       Sum.elim G₁.edgeLenPos G₂.edgeLenPos,
       Sum.elim (fun r ↦ wedgeVertexInl (G₁.rayOrigin r))
         (fun r ↦ wedgeVertexInr v₁ v₂ (G₂.rayOrigin r))⟩ := rfl

section PointedWedgeAPI
variable (G₁ : MetricGraph V₁ BEdge₁ Ray₁) (G₂ : MetricGraph V₂ BEdge₂ Ray₂) (v₁ : V₁) (v₂ : V₂)

@[simp, grind =] lemma pointedWedge_src_inl (e : BEdge₁) :
    (G₁.pointedWedge G₂ v₁ v₂).src (.inl e) = .inl (G₁.src e) := rfl
@[simp, grind =] lemma pointedWedge_src_inr (e : BEdge₂) :
    (G₁.pointedWedge G₂ v₁ v₂).src (.inr e) = wedgeVertexInr v₁ v₂ (G₂.src e) := rfl
@[simp, grind =] lemma pointedWedge_tgt_inl (e : BEdge₁) :
    (G₁.pointedWedge G₂ v₁ v₂).tgt (.inl e) = .inl (G₁.tgt e) := rfl
@[simp, grind =] lemma pointedWedge_tgt_inr (e : BEdge₂) :
    (G₁.pointedWedge G₂ v₁ v₂).tgt (.inr e) = wedgeVertexInr v₁ v₂ (G₂.tgt e) := rfl
@[simp, grind =] lemma pointedWedge_edgeLen_inl (e : BEdge₁) :
    (G₁.pointedWedge G₂ v₁ v₂).edgeLen (.inl e) = G₁.edgeLen e := rfl
@[simp, grind =] lemma pointedWedge_edgeLen_inr (e : BEdge₂) :
    (G₁.pointedWedge G₂ v₁ v₂).edgeLen (.inr e) = G₂.edgeLen e := rfl
@[simp, grind =] lemma pointedWedge_rayOrigin_inl (r : Ray₁) :
    (G₁.pointedWedge G₂ v₁ v₂).rayOrigin (.inl r) = .inl (G₁.rayOrigin r) := rfl
@[simp, grind =] lemma pointedWedge_rayOrigin_inr (r : Ray₂) :
    (G₁.pointedWedge G₂ v₁ v₂).rayOrigin (.inr r) = wedgeVertexInr v₁ v₂ (G₂.rayOrigin r) := rfl

private noncomputable def walkInl {u w : V₁} :
    G₁.Walk u w → (G₁.pointedWedge G₂ v₁ v₂).Walk (.inl u) (.inl w)
  | .nil x => .nil (Sum.inl x)
  | .consFwd e hs ht p => .consFwd (Sum.inl e) (congrArg Sum.inl hs) (congrArg Sum.inl ht)
      (walkInl p)
  | .consBwd e ht hs p => .consBwd (Sum.inl e) (congrArg Sum.inl ht) (congrArg Sum.inl hs)
      (walkInl p)

private noncomputable def walkInr {u w : V₂} :
    G₂.Walk u w → (G₁.pointedWedge G₂ v₁ v₂).Walk (wedgeVertexInr v₁ v₂ u) (wedgeVertexInr v₁ v₂ w)
  | .nil x => .nil (wedgeVertexInr v₁ v₂ x)
  | .consFwd e hs ht p => .consFwd (Sum.inr e) (congrArg (wedgeVertexInr v₁ v₂) hs)
      (congrArg (wedgeVertexInr v₁ v₂) ht) (walkInr p)
  | .consBwd e ht hs p => .consBwd (Sum.inr e) (congrArg (wedgeVertexInr v₁ v₂) ht)
      (congrArg (wedgeVertexInr v₁ v₂) hs) (walkInr p)

/-- Pointed wedge sum preserves `IsPreconnected`. -/
theorem isPreconnected_pointedWedge (h₁ : G₁.IsPreconnected) (h₂ : G₂.IsPreconnected) :
    (G₁.pointedWedge G₂ v₁ v₂).IsPreconnected := by
  have toBase : ∀ z : WedgeVertex V₁ V₂ v₂,
      Nonempty ((G₁.pointedWedge G₂ v₁ v₂).Walk z (Sum.inl v₁)) := fun z ↦ by
    cases z with
    | inl u => obtain ⟨p⟩ := h₁ u v₁; exact ⟨walkInl G₁ G₂ v₁ v₂ p⟩
    | inr w => obtain ⟨p⟩ := h₂ w.val v₂; exact ⟨(wedgeVertexInr_of_ne v₁ w.property) ▸
        (wedgeVertexInr_self v₁ v₂) ▸ walkInr G₁ G₂ v₁ v₂ p⟩
  intro x y; obtain ⟨px⟩ := toBase x; obtain ⟨py⟩ := toBase y; exact ⟨px.append py.reverse⟩

/-- Pointed wedge sum of walk-preconnected graphs is connected. -/
theorem isConnected_pointedWedge (h₁ : G₁.IsPreconnected) (h₂ : G₂.IsPreconnected) :
    (G₁.pointedWedge G₂ v₁ v₂).IsConnected :=
  ⟨⟨.inl v₁⟩, isPreconnected_pointedWedge G₁ G₂ v₁ v₂ h₁ h₂⟩
/-- `Fact` instance witnessing walk-preconnectedness of `pointedWedge`. -/
instance instFactIsPreconnectedPointedWedge [Fact G₁.IsPreconnected] [Fact G₂.IsPreconnected] :
    Fact (G₁.pointedWedge G₂ v₁ v₂).IsPreconnected :=
  ⟨isPreconnected_pointedWedge G₁ G₂ v₁ v₂ Fact.out Fact.out⟩
/-- `Fact` instance witnessing connectedness of `pointedWedge`. -/
instance instFactIsConnectedPointedWedge [Fact G₁.IsPreconnected] [Fact G₂.IsPreconnected] :
    Fact (G₁.pointedWedge G₂ v₁ v₂).IsConnected :=
  ⟨isConnected_pointedWedge G₁ G₂ v₁ v₂ Fact.out Fact.out⟩
/-- Pointed wedge sum preserves `IsCompactGraph`. -/
theorem isCompactGraph_pointedWedge (h₁ : G₁.IsCompactGraph) (h₂ : G₂.IsCompactGraph) :
    (G₁.pointedWedge G₂ v₁ v₂).IsCompactGraph := by
  rw [isCompactGraph_iff] at h₁ h₂ ⊢
  have := h₁.1; have := h₂.1; have := h₁.2; have := h₂.2; exact ⟨inferInstance, inferInstance⟩
/-- Pointed wedge sum preserves `HasPosInfEdgeLen`. -/
theorem hasPosInfEdgeLen_pointedWedge (h₁ : G₁.HasPosInfEdgeLen) (h₂ : G₂.HasPosInfEdgeLen) :
    (G₁.pointedWedge G₂ v₁ v₂).HasPosInfEdgeLen := by
  rw [hasPosInfEdgeLen_iff] at h₁ h₂ ⊢
  obtain ⟨ℓ₁, hℓ₁, hb₁⟩ := h₁; obtain ⟨ℓ₂, hℓ₂, hb₂⟩ := h₂
  refine ⟨min ℓ₁ ℓ₂, lt_min hℓ₁ hℓ₂, fun e ↦ ?_⟩
  rcases e with e₁ | e₂
  exacts [(min_le_left _ _).trans (hb₁ e₁), (min_le_right _ _).trans (hb₂ e₂)]
/-- `Fact` instance witnessing positive infimal edge length of `pointedWedge`. -/
instance instFactHasPosInfEdgeLenPointedWedge [Fact G₁.HasPosInfEdgeLen]
    [Fact G₂.HasPosInfEdgeLen] : Fact (G₁.pointedWedge G₂ v₁ v₂).HasPosInfEdgeLen :=
  ⟨hasPosInfEdgeLen_pointedWedge G₁ G₂ v₁ v₂ Fact.out Fact.out⟩
/-- Pointed wedge sum of walk-preconnected graphs with finite edge and ray sets is in
`IsFiniteGraph` whenever at least one summand has a bounded edge or ray. -/
theorem isFiniteGraph_pointedWedge (h₁ : G₁.IsPreconnected) (h₂ : G₂.IsPreconnected)
    [Finite BEdge₁] [Finite BEdge₂] [Finite Ray₁] [Finite Ray₂]
    (hne : Nonempty (BEdge₁ ⊕ Ray₁) ∨ Nonempty (BEdge₂ ⊕ Ray₂)) :
    (G₁.pointedWedge G₂ v₁ v₂).IsFiniteGraph := by
  rw [isFiniteGraph_iff_connected_and_finite_edges]
  refine ⟨isConnected_pointedWedge G₁ G₂ v₁ v₂ h₁ h₂, ?_, inferInstance, inferInstance⟩
  rcases hne with ⟨e | r⟩ | ⟨e | r⟩
  exacts [⟨.inl (.inl e)⟩, ⟨.inr (.inl r)⟩, ⟨.inl (.inr e)⟩, ⟨.inr (.inr r)⟩]
/-- Pointed wedge sum of two finite metric graphs is finite. -/
theorem isFiniteGraph_pointedWedge_of_isFiniteGraph (h₁ : G₁.IsFiniteGraph)
    (h₂ : G₂.IsFiniteGraph) : (G₁.pointedWedge G₂ v₁ v₂).IsFiniteGraph := by
  rw [isFiniteGraph_iff_connected_and_finite_edges] at h₁ h₂
  have := h₁.2.2.1; have := h₂.2.2.1; have := h₁.2.2.2; have := h₂.2.2.2
  exact isFiniteGraph_pointedWedge G₁ G₂ v₁ v₂ h₁.1.isPreconnected h₂.1.isPreconnected
    (Or.inl h₁.2.1)

/-- Canonical left branch inclusion `G₁.Point → (pointedWedge G₁ G₂ v₁ v₂).Point`. -/
def pointedWedgeInl : G₁.Point → (G₁.pointedWedge G₂ v₁ v₂).Point
  | .vertex u => .vertex (wedgeVertexInl u) | .edge e t => .edge (.inl e) t
  | .ray r t => .ray (.inl r) t
lemma pointedWedgeInl_def (x : G₁.Point) : G₁.pointedWedgeInl G₂ v₁ v₂ x = match x with
    | .vertex u => .vertex (wedgeVertexInl u) | .edge e t => .edge (.inl e) t
    | .ray r t => .ray (.inl r) t := by cases x <;> rfl
@[simp, grind =] lemma pointedWedgeInl_vertex (u : V₁) :
    G₁.pointedWedgeInl G₂ v₁ v₂ (.vertex u) = .vertex (.inl u) := rfl
@[simp, grind =] lemma pointedWedgeInl_edge (e : BEdge₁) (t : Set.Ioo (0 : ℝ) (G₁.edgeLen e)) :
    G₁.pointedWedgeInl G₂ v₁ v₂ (.edge e t) = .edge (.inl e) t := rfl
@[simp, grind =] lemma pointedWedgeInl_ray (r : Ray₁) (t : Set.Ioi (0 : ℝ)) :
    G₁.pointedWedgeInl G₂ v₁ v₂ (.ray r t) = .ray (.inl r) t := rfl
@[simp, grind =] lemma pointedWedgeInl_edgeMap (e : BEdge₁) (t : ℝ) :
    G₁.pointedWedgeInl G₂ v₁ v₂ (G₁.edgeMap e t) = (G₁.pointedWedge G₂ v₁ v₂).edgeMap (.inl e) t :=
  map_edgeMap_eq (G₁.pointedWedgeInl G₂ v₁ v₂) e (.inl e) rfl rfl rfl (fun _ _ ↦ rfl) t
@[simp, grind =] lemma pointedWedgeInl_rayMap (r : Ray₁) (t : ℝ) :
    G₁.pointedWedgeInl G₂ v₁ v₂ (G₁.rayMap r t) = (G₁.pointedWedge G₂ v₁ v₂).rayMap (.inl r) t :=
  map_rayMap_eq (G₁.pointedWedgeInl G₂ v₁ v₂) r (.inl r) rfl (fun _ ↦ rfl) t

/-- Canonical right branch inclusion `G₂.Point → (pointedWedge G₁ G₂ v₁ v₂).Point`. -/
noncomputable def pointedWedgeInr : G₂.Point → (G₁.pointedWedge G₂ v₁ v₂).Point
  | .vertex w => .vertex (wedgeVertexInr v₁ v₂ w) | .edge e t => .edge (.inr e) t
  | .ray r t => .ray (.inr r) t
lemma pointedWedgeInr_def (y : G₂.Point) : G₁.pointedWedgeInr G₂ v₁ v₂ y = match y with
    | .vertex w => .vertex (wedgeVertexInr v₁ v₂ w) | .edge e t => .edge (.inr e) t
    | .ray r t => .ray (.inr r) t := by cases y <;> rfl
@[simp, grind =] lemma pointedWedgeInr_vertex (w : V₂) :
    G₁.pointedWedgeInr G₂ v₁ v₂ (.vertex w) = .vertex (wedgeVertexInr v₁ v₂ w) := rfl
@[simp, grind =] lemma pointedWedgeInr_edge (e : BEdge₂) (t : Set.Ioo (0 : ℝ) (G₂.edgeLen e)) :
    G₁.pointedWedgeInr G₂ v₁ v₂ (.edge e t) = .edge (.inr e) t := rfl
@[simp, grind =] lemma pointedWedgeInr_ray (r : Ray₂) (t : Set.Ioi (0 : ℝ)) :
    G₁.pointedWedgeInr G₂ v₁ v₂ (.ray r t) = .ray (.inr r) t := rfl
@[simp, grind =] lemma pointedWedgeInr_edgeMap (e : BEdge₂) (t : ℝ) :
    G₁.pointedWedgeInr G₂ v₁ v₂ (G₂.edgeMap e t) = (G₁.pointedWedge G₂ v₁ v₂).edgeMap (.inr e) t :=
  map_edgeMap_eq (G₁.pointedWedgeInr G₂ v₁ v₂) e (.inr e) rfl rfl rfl (fun _ _ ↦ rfl) t
@[simp, grind =] lemma pointedWedgeInr_rayMap (r : Ray₂) (t : ℝ) :
    G₁.pointedWedgeInr G₂ v₁ v₂ (G₂.rayMap r t) = (G₁.pointedWedge G₂ v₁ v₂).rayMap (.inr r) t :=
  map_rayMap_eq (G₁.pointedWedgeInr G₂ v₁ v₂) r (.inr r) rfl (fun _ ↦ rfl) t

/-- Retraction `(pointedWedge G₁ G₂ v₁ v₂).Point → G₁.Point` collapsing the right branch to
`.vertex v₁`. -/
def pointedWedgeRetractLeft : (G₁.pointedWedge G₂ v₁ v₂).Point → G₁.Point
  | .vertex (.inl u) => .vertex u | .vertex (.inr _) => .vertex v₁
  | .edge (.inl e) t => .edge e t | .edge (.inr _) _ => .vertex v₁
  | .ray (.inl r) t => .ray r t | .ray (.inr _) _ => .vertex v₁
lemma pointedWedgeRetractLeft_def (z : (G₁.pointedWedge G₂ v₁ v₂).Point) :
    G₁.pointedWedgeRetractLeft G₂ v₁ v₂ z = match z with
      | .vertex (.inl u) => .vertex u | .vertex (.inr _) => .vertex v₁
      | .edge (.inl e) t => .edge e t | .edge (.inr _) _ => .vertex v₁
      | .ray (.inl r) t => .ray r t | .ray (.inr _) _ => .vertex v₁ := by
  cases z with
  | vertex w => cases w <;> rfl | edge e _ => cases e <;> rfl | ray r _ => cases r <;> rfl
@[simp, grind =] lemma pointedWedgeRetractLeft_inl (x : G₁.Point) :
    G₁.pointedWedgeRetractLeft G₂ v₁ v₂ (G₁.pointedWedgeInl G₂ v₁ v₂ x) = x := by cases x <;> rfl
@[simp, grind =] lemma pointedWedgeRetractLeft_inr (y : G₂.Point) :
    G₁.pointedWedgeRetractLeft G₂ v₁ v₂ (G₁.pointedWedgeInr G₂ v₁ v₂ y) = .vertex v₁ := by
  cases y with
  | vertex w =>
    by_cases hw : w = v₂
    · subst hw; simp [pointedWedgeRetractLeft]
    · simp [pointedWedgeRetractLeft, hw]
  | edge _ _ | ray _ _ => rfl

/-- Retraction `(pointedWedge G₁ G₂ v₁ v₂).Point → G₂.Point` collapsing the left branch to
`.vertex v₂`. -/
def pointedWedgeRetractRight : (G₁.pointedWedge G₂ v₁ v₂).Point → G₂.Point
  | .vertex (.inl _) => .vertex v₂ | .vertex (.inr w) => .vertex w.val
  | .edge (.inl _) _ => .vertex v₂ | .edge (.inr e) t => .edge e t
  | .ray (.inl _) _ => .vertex v₂ | .ray (.inr r) t => .ray r t
lemma pointedWedgeRetractRight_def (z : (G₁.pointedWedge G₂ v₁ v₂).Point) :
    G₁.pointedWedgeRetractRight G₂ v₁ v₂ z = match z with
      | .vertex (.inl _) => .vertex v₂ | .vertex (.inr w) => .vertex w.val
      | .edge (.inl _) _ => .vertex v₂ | .edge (.inr e) t => .edge e t
      | .ray (.inl _) _ => .vertex v₂ | .ray (.inr r) t => .ray r t := by
  cases z with
  | vertex w => cases w <;> rfl | edge e _ => cases e <;> rfl | ray r _ => cases r <;> rfl
@[simp, grind =] lemma pointedWedgeRetractRight_inl (x : G₁.Point) :
    G₁.pointedWedgeRetractRight G₂ v₁ v₂ (G₁.pointedWedgeInl G₂ v₁ v₂ x) = .vertex v₂ := by
  cases x <;> rfl
@[simp, grind =] lemma pointedWedgeRetractRight_inr (y : G₂.Point) :
    G₁.pointedWedgeRetractRight G₂ v₁ v₂ (G₁.pointedWedgeInr G₂ v₁ v₂ y) = y := by
  cases y with
  | vertex w =>
    by_cases hw : w = v₂
    · subst hw; simp [pointedWedgeRetractRight]
    · simp [pointedWedgeRetractRight, hw]
  | edge _ _ | ray _ _ => rfl

/-- `pointedWedgeInl` is injective. -/
theorem pointedWedgeInl_injective : Function.Injective (G₁.pointedWedgeInl G₂ v₁ v₂) :=
  Function.LeftInverse.injective (pointedWedgeRetractLeft_inl G₁ G₂ v₁ v₂)
/-- `pointedWedgeInr` is injective. -/
theorem pointedWedgeInr_injective : Function.Injective (G₁.pointedWedgeInr G₂ v₁ v₂) :=
  Function.LeftInverse.injective (pointedWedgeRetractRight_inr G₁ G₂ v₁ v₂)
/-- The two branches `pointedWedgeInl` and `pointedWedgeInr` meet solely at `v₁ ~ v₂`. -/
@[simp, grind =] theorem pointedWedgeInl_eq_pointedWedgeInr_iff {x : G₁.Point} {y : G₂.Point} :
    G₁.pointedWedgeInl G₂ v₁ v₂ x = G₁.pointedWedgeInr G₂ v₁ v₂ y ↔
      x = .vertex v₁ ∧ y = .vertex v₂ := by
  cases x <;> cases y
  · simp only [pointedWedgeInl_vertex, pointedWedgeInr_vertex, Point.vertex.injEq]
    exact wedgeVertexInl_eq_wedgeVertexInr_iff
  case edge.edge => exact ⟨fun h ↦ (by cases h), fun ⟨hx, _⟩ ↦ by cases hx⟩
  all_goals simp
/-- Every point of `(pointedWedge G₁ G₂ v₁ v₂).Point` lies in the range of `pointedWedgeInl` or
`pointedWedgeInr`. -/
theorem pointedWedge_point_mem_range_inl_or_inr (z : (G₁.pointedWedge G₂ v₁ v₂).Point) :
    z ∈ Set.range (G₁.pointedWedgeInl G₂ v₁ v₂) ∨ z ∈ Set.range (G₁.pointedWedgeInr G₂ v₁ v₂) := by
  cases z with
  | vertex w => cases w with
    | inl u => exact Or.inl ⟨.vertex u, rfl⟩ | inr w' => exact Or.inr ⟨.vertex w'.val, by simp
        [w'.property]⟩
  | edge e t => cases e with
    | inl e₁ => exact Or.inl ⟨.edge e₁ t, rfl⟩ | inr e₂ => exact Or.inr ⟨.edge e₂ t, rfl⟩
  | ray r t => cases r with
    | inl r₁ => exact Or.inl ⟨.ray r₁ t, rfl⟩ | inr r₂ => exact Or.inr ⟨.ray r₂ t, rfl⟩
/-- The two branch ranges cover the entire pointed wedge sum. -/
theorem univ_eq_range_pointedWedgeInl_union_inr :
    (Set.univ : Set (G₁.pointedWedge G₂ v₁ v₂).Point) =
      Set.range (G₁.pointedWedgeInl G₂ v₁ v₂) ∪ Set.range (G₁.pointedWedgeInr G₂ v₁ v₂) :=
  (Set.eq_univ_of_forall (pointedWedge_point_mem_range_inl_or_inr G₁ G₂ v₁ v₂)).symm

section PointedWedgeMetric
variable [Fact G₁.IsPreconnected] [Fact G₂.IsPreconnected]

/-- `pointedWedgeRetractLeft` is distance-nonincreasing (`1`-Lipschitz). -/
theorem dist_pointedWedgeRetractLeft_le (z₁ z₂ : (G₁.pointedWedge G₂ v₁ v₂).Point) :
    dist (G₁.pointedWedgeRetractLeft G₂ v₁ v₂ z₁) (G₁.pointedWedgeRetractLeft G₂ v₁ v₂ z₂) ≤
      dist z₁ z₂ :=
  dist_map_le_of_edge_ray (G₁.pointedWedgeRetractLeft G₂ v₁ v₂)
    (fun e s _ t _ ↦ by
      rcases e with e₁ | e₂
      · simp only [← pointedWedgeInl_edgeMap, pointedWedgeRetractLeft_inl]
        exact G₁.dist_edgeMap_le e₁ s t
      · simp only [← pointedWedgeInr_edgeMap, pointedWedgeRetractLeft_inr, dist_self, abs_nonneg])
    (fun r s _ t _ ↦ by
      rcases r with r₁ | r₂
      · simp only [← pointedWedgeInl_rayMap, pointedWedgeRetractLeft_inl]
        exact G₁.dist_rayMap_le r₁ s t
      · simp only [← pointedWedgeInr_rayMap, pointedWedgeRetractLeft_inr, dist_self, abs_nonneg])
    z₁ z₂
/-- `pointedWedgeRetractLeft` is `1`-Lipschitz. -/
theorem lipschitzWith_one_pointedWedgeRetractLeft :
    LipschitzWith 1 (G₁.pointedWedgeRetractLeft G₂ v₁ v₂) :=
  LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
    simpa using dist_pointedWedgeRetractLeft_le G₁ G₂ v₁ v₂ z₁ z₂

/-- `pointedWedgeRetractRight` is distance-nonincreasing (`1`-Lipschitz). -/
theorem dist_pointedWedgeRetractRight_le (z₁ z₂ : (G₁.pointedWedge G₂ v₁ v₂).Point) :
    dist (G₁.pointedWedgeRetractRight G₂ v₁ v₂ z₁) (G₁.pointedWedgeRetractRight G₂ v₁ v₂ z₂) ≤
      dist z₁ z₂ :=
  dist_map_le_of_edge_ray (G₁.pointedWedgeRetractRight G₂ v₁ v₂)
    (fun e s _ t _ ↦ by
      rcases e with e₁ | e₂
      · simp only [← pointedWedgeInl_edgeMap, pointedWedgeRetractRight_inl, dist_self, abs_nonneg]
      · simp only [← pointedWedgeInr_edgeMap, pointedWedgeRetractRight_inr]
        exact G₂.dist_edgeMap_le e₂ s t)
    (fun r s _ t _ ↦ by
      rcases r with r₁ | r₂
      · simp only [← pointedWedgeInl_rayMap, pointedWedgeRetractRight_inl, dist_self, abs_nonneg]
      · simp only [← pointedWedgeInr_rayMap, pointedWedgeRetractRight_inr]
        exact G₂.dist_rayMap_le r₂ s t) z₁ z₂
/-- `pointedWedgeRetractRight` is `1`-Lipschitz. -/
theorem lipschitzWith_one_pointedWedgeRetractRight :
    LipschitzWith 1 (G₁.pointedWedgeRetractRight G₂ v₁ v₂) :=
  LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
    simpa using dist_pointedWedgeRetractRight_le G₁ G₂ v₁ v₂ z₁ z₂

/-- Left branch inclusion `pointedWedgeInl` preserves distances globally. -/
@[simp, grind =] theorem dist_pointedWedgeInl_pointedWedgeInl (x y : G₁.Point) :
    dist (G₁.pointedWedgeInl G₂ v₁ v₂ x) (G₁.pointedWedgeInl G₂ v₁ v₂ y) = dist x y :=
  le_antisymm (dist_map_le_of_edge_ray (G₁.pointedWedgeInl G₂ v₁ v₂)
    (fun e s _ t _ ↦ by
      simp only [pointedWedgeInl_edgeMap]
      exact (G₁.pointedWedge G₂ v₁ v₂).dist_edgeMap_le (.inl e) s t)
    (fun r s _ t _ ↦ by
      simp only [pointedWedgeInl_rayMap]
      exact (G₁.pointedWedge G₂ v₁ v₂).dist_rayMap_le (.inl r) s t) x y)
    (by
      simpa using dist_pointedWedgeRetractLeft_le G₁ G₂ v₁ v₂
        (G₁.pointedWedgeInl G₂ v₁ v₂ x) (G₁.pointedWedgeInl G₂ v₁ v₂ y))
/-- `pointedWedgeInl` is a global `Isometry`. -/
theorem isometry_pointedWedgeInl : Isometry (G₁.pointedWedgeInl G₂ v₁ v₂) :=
  Isometry.of_dist_eq (dist_pointedWedgeInl_pointedWedgeInl G₁ G₂ v₁ v₂)

/-- Right branch inclusion `pointedWedgeInr` preserves distances globally. -/
@[simp, grind =] theorem dist_pointedWedgeInr_pointedWedgeInr (x y : G₂.Point) :
    dist (G₁.pointedWedgeInr G₂ v₁ v₂ x) (G₁.pointedWedgeInr G₂ v₁ v₂ y) = dist x y :=
  le_antisymm (dist_map_le_of_edge_ray (G₁.pointedWedgeInr G₂ v₁ v₂)
    (fun e s _ t _ ↦ by
      simp only [pointedWedgeInr_edgeMap]
      exact (G₁.pointedWedge G₂ v₁ v₂).dist_edgeMap_le (.inr e) s t)
    (fun r s _ t _ ↦ by
      simp only [pointedWedgeInr_rayMap]
      exact (G₁.pointedWedge G₂ v₁ v₂).dist_rayMap_le (.inr r) s t) x y)
    (by
      simpa using dist_pointedWedgeRetractRight_le G₁ G₂ v₁ v₂
        (G₁.pointedWedgeInr G₂ v₁ v₂ x) (G₁.pointedWedgeInr G₂ v₁ v₂ y))
/-- `pointedWedgeInr` is a global `Isometry`. -/
theorem isometry_pointedWedgeInr : Isometry (G₁.pointedWedgeInr G₂ v₁ v₂) :=
  Isometry.of_dist_eq (dist_pointedWedgeInr_pointedWedgeInr G₁ G₂ v₁ v₂)

/-- Exact cross-branch distance formula on `pointedWedge`:
`dist (pointedWedgeInl x) (pointedWedgeInr y) = dist x (.vertex v₁) + dist (.vertex v₂) y`. -/
@[simp, grind =] theorem dist_pointedWedgeInl_pointedWedgeInr (x : G₁.Point) (y : G₂.Point) :
    dist (G₁.pointedWedgeInl G₂ v₁ v₂ x) (G₁.pointedWedgeInr G₂ v₁ v₂ y) =
      dist x (.vertex v₁) + dist (.vertex v₂) y := by
  refine le_antisymm ?_ ?_
  · calc dist (G₁.pointedWedgeInl G₂ v₁ v₂ x) (G₁.pointedWedgeInr G₂ v₁ v₂ y)
        ≤ dist (G₁.pointedWedgeInl G₂ v₁ v₂ x) (G₁.pointedWedgeInl G₂ v₁ v₂ (.vertex v₁)) +
            dist (G₁.pointedWedgeInl G₂ v₁ v₂ (.vertex v₁)) (G₁.pointedWedgeInr G₂ v₁ v₂ y) :=
          dist_triangle _ _ _
      _ = dist x (.vertex v₁) + dist (.vertex v₂) y := by
          have hb : G₁.pointedWedgeInl G₂ v₁ v₂ (.vertex v₁) =
              G₁.pointedWedgeInr G₂ v₁ v₂ (.vertex v₂) := by simp
          rw [dist_pointedWedgeInl_pointedWedgeInl, hb, dist_pointedWedgeInr_pointedWedgeInr]
  · let f : (G₁.pointedWedge G₂ v₁ v₂).Point → ℝ := fun z ↦
      dist (.vertex v₂) (G₁.pointedWedgeRetractRight G₂ v₁ v₂ z) -
        dist (.vertex v₁) (G₁.pointedWedgeRetractLeft G₂ v₁ v₂ z)
    have hL₁ : ∀ p q : G₁.Point,
        |f (G₁.pointedWedgeInl G₂ v₁ v₂ q) - f (G₁.pointedWedgeInl G₂ v₁ v₂ p)| ≤ dist p q := by
      intro p q
      have hneg : ∀ {a b : ℝ}, |-a + b| = |a - b| := fun {a b} ↦ by
        rw [show -a + b = -(a - b) by ring, abs_neg]
      simp only [f, pointedWedgeRetractRight_inl, pointedWedgeRetractLeft_inl, dist_self,
        zero_sub, sub_neg_eq_add, hneg]
      exact abs_dist_sub_dist_le_aux _ _ _
    have hR₁ : ∀ p q : G₂.Point,
        |f (G₁.pointedWedgeInr G₂ v₁ v₂ q) - f (G₁.pointedWedgeInr G₂ v₁ v₂ p)| ≤ dist p q := by
      intro p q
      simp only [f, pointedWedgeRetractRight_inr, pointedWedgeRetractLeft_inr, dist_self, sub_zero]
      exact abs_dist_sub_dist_le_aux _ _ _
    have h := (G₁.pointedWedge G₂ v₁ v₂).abs_sub_le_dist_of_edge_ray_lipschitz (f := f)
      (fun e s _ t _ ↦ by
        rcases e with e₁ | e₂
        · simp only [← pointedWedgeInl_edgeMap]; exact (hL₁ _ _).trans (G₁.dist_edgeMap_le e₁ s t)
        · simp only [← pointedWedgeInr_edgeMap]; exact (hR₁ _ _).trans (G₂.dist_edgeMap_le e₂ s t))
      (fun r s _ t _ ↦ by
        rcases r with r₁ | r₂
        · simp only [← pointedWedgeInl_rayMap]; exact (hL₁ _ _).trans (G₁.dist_rayMap_le r₁ s t)
        · simp only [← pointedWedgeInr_rayMap]; exact (hR₁ _ _).trans (G₂.dist_rayMap_le r₂ s t))
      (G₁.pointedWedgeInl G₂ v₁ v₂ x) (G₁.pointedWedgeInr G₂ v₁ v₂ y)
    have hval : f (G₁.pointedWedgeInr G₂ v₁ v₂ y) - f (G₁.pointedWedgeInl G₂ v₁ v₂ x) =
        dist x (.vertex v₁) + dist (.vertex v₂) y := by
      simp only [f, pointedWedgeRetractRight_inr, pointedWedgeRetractLeft_inr,
        pointedWedgeRetractRight_inl, pointedWedgeRetractLeft_inl, dist_self, sub_zero, zero_sub,
        sub_neg_eq_add, dist_comm (.vertex v₁) x, add_comm]
    rw [hval] at h; exact (le_abs_self _).trans h
end PointedWedgeMetric
end PointedWedgeAPI

section RaylessWedgeAndLeaf
variable (G₁ : MetricGraph V₁ BEdge₁ Empty) (G₂ : MetricGraph V₂ BEdge₂ Empty) (v₁ : V₁) (v₂ : V₂)

/-- Rayless pointed wedge sum keeping `Ray := Empty`. -/
noncomputable def pointedWedgeRayless :
    MetricGraph (WedgeVertex V₁ V₂ v₂) (BEdge₁ ⊕ BEdge₂) Empty where
  src := Sum.elim (fun e ↦ wedgeVertexInl (G₁.src e)) (fun e ↦ wedgeVertexInr v₁ v₂ (G₂.src e))
  tgt := Sum.elim (fun e ↦ wedgeVertexInl (G₁.tgt e)) (fun e ↦ wedgeVertexInr v₁ v₂ (G₂.tgt e))
  edgeLenPos := Sum.elim G₁.edgeLenPos G₂.edgeLenPos
  rayOrigin := Empty.elim
lemma pointedWedgeRayless_def : G₁.pointedWedgeRayless G₂ v₁ v₂ =
    ⟨Sum.elim (fun e ↦ wedgeVertexInl (G₁.src e)) (fun e ↦ wedgeVertexInr v₁ v₂ (G₂.src e)),
     Sum.elim (fun e ↦ wedgeVertexInl (G₁.tgt e)) (fun e ↦ wedgeVertexInr v₁ v₂ (G₂.tgt e)),
     Sum.elim G₁.edgeLenPos G₂.edgeLenPos, Empty.elim⟩ := rfl
@[simp, grind =] lemma pointedWedgeRayless_src_inl (e : BEdge₁) :
    (G₁.pointedWedgeRayless G₂ v₁ v₂).src (.inl e) = .inl (G₁.src e) := rfl
@[simp, grind =] lemma pointedWedgeRayless_src_inr (e : BEdge₂) :
    (G₁.pointedWedgeRayless G₂ v₁ v₂).src (.inr e) = wedgeVertexInr v₁ v₂ (G₂.src e) := rfl
@[simp, grind =] lemma pointedWedgeRayless_tgt_inl (e : BEdge₁) :
    (G₁.pointedWedgeRayless G₂ v₁ v₂).tgt (.inl e) = .inl (G₁.tgt e) := rfl
@[simp, grind =] lemma pointedWedgeRayless_tgt_inr (e : BEdge₂) :
    (G₁.pointedWedgeRayless G₂ v₁ v₂).tgt (.inr e) = wedgeVertexInr v₁ v₂ (G₂.tgt e) := rfl
@[simp, grind =] lemma pointedWedgeRayless_edgeLen_inl (e : BEdge₁) :
    (G₁.pointedWedgeRayless G₂ v₁ v₂).edgeLen (.inl e) = G₁.edgeLen e := rfl
@[simp, grind =] lemma pointedWedgeRayless_edgeLen_inr (e : BEdge₂) :
    (G₁.pointedWedgeRayless G₂ v₁ v₂).edgeLen (.inr e) = G₂.edgeLen e := rfl

/-- Canonical combinatorial isomorphism identifying `pointedWedgeRayless` (`Ray := Empty`) with
`pointedWedge` (`Ray := Empty ⊕ Empty`). -/
noncomputable def pointedWedgeRaylessCombIso :
    (G₁.pointedWedgeRayless G₂ v₁ v₂).CombIso (G₁.pointedWedge G₂ v₁ v₂) where
  vEquiv := Equiv.refl _
  bEdgeEquiv := Equiv.refl _
  rayEquiv := ⟨Empty.elim, Sum.elim Empty.elim Empty.elim, fun r ↦ r.elim,
    fun r ↦ by rcases r with r | r <;> exact r.elim⟩
  edgeLen_eq e := by cases e <;> rfl
  endpoints_eq e := by cases e <;> rfl
  rayOrigin_eq r := r.elim
lemma pointedWedgeRaylessCombIso_def :
    (G₁.pointedWedgeRaylessCombIso G₂ v₁ v₂).vEquiv = Equiv.refl _ ∧
      (G₁.pointedWedgeRaylessCombIso G₂ v₁ v₂).bEdgeEquiv = Equiv.refl _ := ⟨rfl, rfl⟩
/-- `pointedWedgeRayless` preserves `IsPreconnected`. -/
theorem isPreconnected_pointedWedgeRayless (h₁ : G₁.IsPreconnected) (h₂ : G₂.IsPreconnected) :
    (G₁.pointedWedgeRayless G₂ v₁ v₂).IsPreconnected :=
  (G₁.pointedWedgeRaylessCombIso G₂ v₁ v₂).isPreconnected_iff.mpr
    (isPreconnected_pointedWedge G₁ G₂ v₁ v₂ h₁ h₂)
/-- `pointedWedgeRayless` of walk-preconnected rayless graphs is connected. -/
theorem isConnected_pointedWedgeRayless (h₁ : G₁.IsPreconnected) (h₂ : G₂.IsPreconnected) :
    (G₁.pointedWedgeRayless G₂ v₁ v₂).IsConnected :=
  (G₁.pointedWedgeRaylessCombIso G₂ v₁ v₂).isConnected_iff.mpr
    (isConnected_pointedWedge G₁ G₂ v₁ v₂ h₁ h₂)
/-- `Fact` instance witnessing walk-preconnectedness of `pointedWedgeRayless`. -/
instance instFactIsPreconnectedPointedWedgeRayless [Fact G₁.IsPreconnected]
    [Fact G₂.IsPreconnected] : Fact (G₁.pointedWedgeRayless G₂ v₁ v₂).IsPreconnected :=
  ⟨isPreconnected_pointedWedgeRayless G₁ G₂ v₁ v₂ Fact.out Fact.out⟩
/-- `pointedWedgeRayless` preserves `IsCompactGraph`. -/
theorem isCompactGraph_pointedWedgeRayless (h₁ : G₁.IsCompactGraph) (h₂ : G₂.IsCompactGraph) :
    (G₁.pointedWedgeRayless G₂ v₁ v₂).IsCompactGraph :=
  (G₁.pointedWedgeRaylessCombIso G₂ v₁ v₂).isCompactGraph_iff.mpr
    (isCompactGraph_pointedWedge G₁ G₂ v₁ v₂ h₁ h₂)
/-- `pointedWedgeRayless` preserves `HasPosInfEdgeLen`. -/
theorem hasPosInfEdgeLen_pointedWedgeRayless (h₁ : G₁.HasPosInfEdgeLen)
    (h₂ : G₂.HasPosInfEdgeLen) : (G₁.pointedWedgeRayless G₂ v₁ v₂).HasPosInfEdgeLen :=
  (G₁.pointedWedgeRaylessCombIso G₂ v₁ v₂).hasPosInfEdgeLen_iff.mpr
    (hasPosInfEdgeLen_pointedWedge G₁ G₂ v₁ v₂ h₁ h₂)
/-- `pointedWedgeRayless` belongs to `IsFiniteGraph` when both summands are walk-preconnected with
finite bounded-edge sets and at least one has a bounded edge. -/
theorem isFiniteGraph_pointedWedgeRayless (h₁ : G₁.IsPreconnected) (h₂ : G₂.IsPreconnected)
    [Finite BEdge₁] [Finite BEdge₂] (hne : Nonempty BEdge₁ ∨ Nonempty BEdge₂) :
    (G₁.pointedWedgeRayless G₂ v₁ v₂).IsFiniteGraph :=
  (G₁.pointedWedgeRaylessCombIso G₂ v₁ v₂).isFiniteGraph_iff.mpr
    (isFiniteGraph_pointedWedge G₁ G₂ v₁ v₂ h₁ h₂ (hne.imp (fun ⟨e⟩ ↦ ⟨.inl e⟩) fun ⟨e⟩ ↦ ⟨.inl e⟩))

/-- Left branch inclusion into `pointedWedgeRayless` via `pointedWedgeRaylessCombIso`. -/
noncomputable def pointedWedgeRaylessInl (x : G₁.Point) :
    (G₁.pointedWedgeRayless G₂ v₁ v₂).Point :=
  (G₁.pointedWedgeRaylessCombIso G₂ v₁ v₂).pointEquiv.symm (G₁.pointedWedgeInl G₂ v₁ v₂ x)
lemma pointedWedgeRaylessInl_def (x : G₁.Point) : G₁.pointedWedgeRaylessInl G₂ v₁ v₂ x =
    (G₁.pointedWedgeRaylessCombIso G₂ v₁ v₂).pointEquiv.symm (G₁.pointedWedgeInl G₂ v₁ v₂ x) := rfl
/-- Right branch inclusion into `pointedWedgeRayless` via `pointedWedgeRaylessCombIso`. -/
noncomputable def pointedWedgeRaylessInr (y : G₂.Point) :
    (G₁.pointedWedgeRayless G₂ v₁ v₂).Point :=
  (G₁.pointedWedgeRaylessCombIso G₂ v₁ v₂).pointEquiv.symm (G₁.pointedWedgeInr G₂ v₁ v₂ y)
lemma pointedWedgeRaylessInr_def (y : G₂.Point) : G₁.pointedWedgeRaylessInr G₂ v₁ v₂ y =
    (G₁.pointedWedgeRaylessCombIso G₂ v₁ v₂).pointEquiv.symm (G₁.pointedWedgeInr G₂ v₁ v₂ y) := rfl
/-- `pointedWedgeRaylessInl` is a global `Isometry`. -/
theorem isometry_pointedWedgeRaylessInl [Fact G₁.IsPreconnected] [Fact G₂.IsPreconnected] :
    Isometry (G₁.pointedWedgeRaylessInl G₂ v₁ v₂) :=
  ((G₁.pointedWedgeRaylessCombIso G₂ v₁ v₂).toIsometryEquiv.symm.isometry).comp
    (isometry_pointedWedgeInl G₁ G₂ v₁ v₂)
/-- `pointedWedgeRaylessInr` is a global `Isometry`. -/
theorem isometry_pointedWedgeRaylessInr [Fact G₁.IsPreconnected] [Fact G₂.IsPreconnected] :
    Isometry (G₁.pointedWedgeRaylessInr G₂ v₁ v₂) :=
  ((G₁.pointedWedgeRaylessCombIso G₂ v₁ v₂).toIsometryEquiv.symm.isometry).comp
    (isometry_pointedWedgeInr G₁ G₂ v₁ v₂)
/-- Exact cross-branch distance formula on `pointedWedgeRayless`. -/
@[simp, grind =] theorem dist_pointedWedgeRaylessInl_pointedWedgeRaylessInr
    [Fact G₁.IsPreconnected] [Fact G₂.IsPreconnected] (x : G₁.Point) (y : G₂.Point) :
    dist (G₁.pointedWedgeRaylessInl G₂ v₁ v₂ x) (G₁.pointedWedgeRaylessInr G₂ v₁ v₂ y) =
      dist x (.vertex v₁) + dist (.vertex v₂) y := by
  change dist ((G₁.pointedWedgeRaylessCombIso G₂ v₁ v₂).toIsometryEquiv.symm _)
      ((G₁.pointedWedgeRaylessCombIso G₂ v₁ v₂).toIsometryEquiv.symm _) = _
  rw [IsometryEquiv.dist_eq, dist_pointedWedgeInl_pointedWedgeInr]

/-- Attach a pendant leaf segment $\mathcal{I}_L$ of length `L > 0` at vertex `v₀` of a rayless
metric multigraph `G`, keeping `Ray := Empty`. -/
noncomputable def attachLeafSegment (G : MetricGraph V₁ BEdge₁ Empty) (v₀ : V₁)
    (L : ℝ) (hL : 0 < L) :
    MetricGraph (WedgeVertex V₁ Bool false) (BEdge₁ ⊕ PUnit.{1}) Empty :=
  pointedWedgeRayless G (segmentGraph L hL) v₀ false
lemma attachLeafSegment_def (G : MetricGraph V₁ BEdge₁ Empty) (v₀ : V₁) (L : ℝ) (hL : 0 < L) :
    G.attachLeafSegment v₀ L hL = G.pointedWedgeRayless (segmentGraph L hL) v₀ false := rfl
/-- Attaching a leaf segment to a walk-preconnected rayless graph yields a connected graph. -/
theorem isConnected_attachLeafSegment (G : MetricGraph V₁ BEdge₁ Empty) (v₀ : V₁)
    (L : ℝ) (hL : 0 < L) (hG : G.IsPreconnected) : (G.attachLeafSegment v₀ L hL).IsConnected :=
  isConnected_pointedWedgeRayless G (segmentGraph L hL) v₀ false hG
    (isPreconnected_segmentGraph L hL)
/-- Attaching a leaf segment preserves `IsCompactGraph`. -/
theorem isCompactGraph_attachLeafSegment (G : MetricGraph V₁ BEdge₁ Empty) (v₀ : V₁)
    (L : ℝ) (hL : 0 < L) (hG : G.IsCompactGraph) : (G.attachLeafSegment v₀ L hL).IsCompactGraph :=
  isCompactGraph_pointedWedgeRayless G (segmentGraph L hL) v₀ false hG
    (isCompactGraph_segmentGraph L hL)
/-- Attaching a leaf segment to a walk-preconnected rayless graph with finite bounded edges yields a
graph in `IsFiniteGraph`. -/
theorem isFiniteGraph_attachLeafSegment (G : MetricGraph V₁ BEdge₁ Empty) (v₀ : V₁)
    (L : ℝ) (hL : 0 < L) (hG : G.IsPreconnected) [Finite BEdge₁] :
    (G.attachLeafSegment v₀ L hL).IsFiniteGraph :=
  isFiniteGraph_pointedWedgeRayless G (segmentGraph L hL) v₀ false hG
    (isPreconnected_segmentGraph L hL) (Or.inr ⟨()⟩)
end RaylessWedgeAndLeaf
end PointedWedge

/-! ### 3. Interior Bounded-Edge Subdivision -/

section SubdivideEdge

universe u v w

/-- Bounded-edge index type of an interior edge subdivision at `e₀`: remaining edges `{e // e ≠ e₀}`
together with `Sum.inr false` (left sub-edge) and `Sum.inr true` (right sub-edge). -/
abbrev SubdivideEdgeIdx {BEdge : Type v} (e₀ : BEdge) : Type v := {e : BEdge // e ≠ e₀} ⊕ Bool

/-- Cardinality of `SubdivideEdgeIdx e₀` increases `Fintype.card BEdge` by `1`. -/
theorem card_subdivideEdgeIdx {BEdge : Type v} [Fintype BEdge] [DecidableEq BEdge] (e₀ : BEdge) :
    Fintype.card (SubdivideEdgeIdx e₀) = Fintype.card BEdge + 1 := by
  have h := card_subtype_ne e₀; rw [Fintype.card_sum, Fintype.card_bool]; omega

/-- Subdivision increases both vertex and bounded-edge counts by `1`, preserving `|E| - |V|`. -/
theorem card_subdivideEdge_euler {V : Type u} {BEdge : Type v} [Fintype V] [Fintype BEdge]
    [DecidableEq BEdge] (e₀ : BEdge) :
    Fintype.card (SubdivideEdgeIdx e₀) + Fintype.card V =
      Fintype.card BEdge + Fintype.card (Option V) := by
  rw [card_subdivideEdgeIdx, Fintype.card_option]; omega

variable {V : Type u} {BEdge : Type v} {Ray : Type w}

/-- Interior bounded-edge subdivision $\mathrm{Subdiv}(\mathcal{G}, e_0, t_0)$, inserting a new
vertex `none` at coordinate `t₀ ∈ (0, ℓ_{e₀})` along `e₀`. -/
def subdivideEdge (G : MetricGraph V BEdge Ray) (e₀ : BEdge) (t₀ : ℝ)
    (ht₀ : t₀ ∈ Set.Ioo 0 (G.edgeLen e₀)) :
    MetricGraph (Option V) (SubdivideEdgeIdx e₀) Ray where
  src
    | .inl e => some (G.src e.val) | .inr false => some (G.src e₀) | .inr true => none
  tgt
    | .inl e => some (G.tgt e.val) | .inr false => none | .inr true => some (G.tgt e₀)
  edgeLenPos
    | .inl e => G.edgeLenPos e.val | .inr false => ⟨t₀, ht₀.1⟩
    | .inr true => ⟨G.edgeLen e₀ - t₀, sub_pos.mpr ht₀.2⟩
  rayOrigin r := some (G.rayOrigin r)

lemma subdivideEdge_def (G : MetricGraph V BEdge Ray) (e₀ : BEdge) (t₀ : ℝ)
    (ht₀ : t₀ ∈ Set.Ioo 0 (G.edgeLen e₀)) : G.subdivideEdge e₀ t₀ ht₀ =
      ⟨fun | .inl e => some (G.src e.val) | .inr false => some (G.src e₀) | .inr true => none,
       fun | .inl e => some (G.tgt e.val) | .inr false => none | .inr true => some (G.tgt e₀),
       fun | .inl e => G.edgeLenPos e.val | .inr false => ⟨t₀, ht₀.1⟩
           | .inr true => ⟨G.edgeLen e₀ - t₀, sub_pos.mpr ht₀.2⟩,
       fun r ↦ some (G.rayOrigin r)⟩ := rfl

section SubdivideEdgeAPI
variable (G : MetricGraph V BEdge Ray) (e₀ : BEdge) (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Ioo 0 (G.edgeLen e₀))

@[simp, grind =] lemma subdivideEdge_src_inl (e : {e : BEdge // e ≠ e₀}) :
    (G.subdivideEdge e₀ t₀ ht₀).src (.inl e) = some (G.src e.val) := rfl
@[simp, grind =] lemma subdivideEdge_src_inr_false :
    (G.subdivideEdge e₀ t₀ ht₀).src (.inr false) = some (G.src e₀) := rfl
@[simp, grind =] lemma subdivideEdge_src_inr_true :
    (G.subdivideEdge e₀ t₀ ht₀).src (.inr true) = none := rfl
@[simp, grind =] lemma subdivideEdge_tgt_inl (e : {e : BEdge // e ≠ e₀}) :
    (G.subdivideEdge e₀ t₀ ht₀).tgt (.inl e) = some (G.tgt e.val) := rfl
@[simp, grind =] lemma subdivideEdge_tgt_inr_false :
    (G.subdivideEdge e₀ t₀ ht₀).tgt (.inr false) = none := rfl
@[simp, grind =] lemma subdivideEdge_tgt_inr_true :
    (G.subdivideEdge e₀ t₀ ht₀).tgt (.inr true) = some (G.tgt e₀) := rfl
@[simp, grind =] lemma subdivideEdge_edgeLen_inl (e : {e : BEdge // e ≠ e₀}) :
    (G.subdivideEdge e₀ t₀ ht₀).edgeLen (.inl e) = G.edgeLen e.val := rfl
@[simp, grind =] lemma subdivideEdge_edgeLen_inr_false :
    (G.subdivideEdge e₀ t₀ ht₀).edgeLen (.inr false) = t₀ := rfl
@[simp, grind =] lemma subdivideEdge_edgeLen_inr_true :
    (G.subdivideEdge e₀ t₀ ht₀).edgeLen (.inr true) = G.edgeLen e₀ - t₀ := rfl
@[simp, grind =] lemma subdivideEdge_rayOrigin (r : Ray) :
    (G.subdivideEdge e₀ t₀ ht₀).rayOrigin r = some (G.rayOrigin r) := rfl

private noncomputable def walkSubdivide {u₁ u₂ : V} :
    G.Walk u₁ u₂ → (G.subdivideEdge e₀ t₀ ht₀).Walk (some u₁) (some u₂)
  | .nil u => .nil (some u)
  | .consFwd e hs ht p => by
    classical
    exact if he : e = e₀ then
      .consFwd (Sum.inr false) (congrArg some (he ▸ hs)) rfl
        (.consFwd (Sum.inr true) rfl (congrArg some (he ▸ ht)) (walkSubdivide p))
    else .consFwd (Sum.inl ⟨e, he⟩) (congrArg some hs) (congrArg some ht) (walkSubdivide p)
  | .consBwd e ht hs p => by
    classical
    exact if he : e = e₀ then
      .consBwd (Sum.inr true) (congrArg some (he ▸ ht)) rfl
        (.consBwd (Sum.inr false) rfl (congrArg some (he ▸ hs)) (walkSubdivide p))
    else .consBwd (Sum.inl ⟨e, he⟩) (congrArg some ht) (congrArg some hs) (walkSubdivide p)

/-- Interior edge subdivision preserves `IsPreconnected`. -/
theorem isPreconnected_subdivideEdge (hG : G.IsPreconnected) :
    (G.subdivideEdge e₀ t₀ ht₀).IsPreconnected := by
  have toNone : ∀ x : Option V, Nonempty ((G.subdivideEdge e₀ t₀ ht₀).Walk x none) := fun x ↦ by
    cases x with
    | none => exact ⟨.nil none⟩
    | some u =>
      obtain ⟨p⟩ := hG u (G.src e₀)
      exact ⟨(walkSubdivide G e₀ t₀ ht₀ p).append (.consFwd (Sum.inr false) rfl rfl (.nil none))⟩
  intro x y; obtain ⟨px⟩ := toNone x; obtain ⟨py⟩ := toNone y; exact ⟨px.append py.reverse⟩

/-- Interior edge subdivision of a walk-preconnected graph is connected. -/
theorem isConnected_subdivideEdge (hG : G.IsPreconnected) :
    (G.subdivideEdge e₀ t₀ ht₀).IsConnected :=
  ⟨⟨none⟩, isPreconnected_subdivideEdge G e₀ t₀ ht₀ hG⟩
/-- `Fact` instance witnessing walk-preconnectedness of `subdivideEdge`. -/
instance instFactIsPreconnectedSubdivideEdge [Fact G.IsPreconnected] :
    Fact (G.subdivideEdge e₀ t₀ ht₀).IsPreconnected :=
  ⟨isPreconnected_subdivideEdge G e₀ t₀ ht₀ Fact.out⟩
/-- `Fact` instance witnessing connectedness of `subdivideEdge`. -/
instance instFactIsConnectedSubdivideEdge [Fact G.IsPreconnected] :
    Fact (G.subdivideEdge e₀ t₀ ht₀).IsConnected :=
  ⟨isConnected_subdivideEdge G e₀ t₀ ht₀ Fact.out⟩
/-- Interior edge subdivision preserves `IsCompactGraph`. -/
theorem isCompactGraph_subdivideEdge (hG : G.IsCompactGraph) :
    (G.subdivideEdge e₀ t₀ ht₀).IsCompactGraph := by
  rw [isCompactGraph_iff] at hG ⊢; have := hG.1; have := hG.2; exact ⟨inferInstance, inferInstance⟩
/-- Interior edge subdivision preserves `HasPosInfEdgeLen`. -/
theorem hasPosInfEdgeLen_subdivideEdge (hG : G.HasPosInfEdgeLen) :
    (G.subdivideEdge e₀ t₀ ht₀).HasPosInfEdgeLen := by
  rw [hasPosInfEdgeLen_iff] at hG ⊢
  obtain ⟨ℓ₀, hℓ₀, hb⟩ := hG
  refine ⟨min ℓ₀ (min t₀ (G.edgeLen e₀ - t₀)),
    lt_min hℓ₀ (lt_min ht₀.1 (sub_pos.mpr ht₀.2)), fun e ↦ ?_⟩
  rcases e with e' | (false | true)
  exacts [(min_le_left _ _).trans (hb e'.val), (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _)]
/-- `Fact` instance witnessing positive infimal edge length of `subdivideEdge`. -/
instance instFactHasPosInfEdgeLenSubdivideEdge [Fact G.HasPosInfEdgeLen] :
    Fact (G.subdivideEdge e₀ t₀ ht₀).HasPosInfEdgeLen :=
  ⟨hasPosInfEdgeLen_subdivideEdge G e₀ t₀ ht₀ Fact.out⟩
/-- Interior edge subdivision preserves `IsFiniteGraph`. -/
theorem isFiniteGraph_subdivideEdge (hG : G.IsFiniteGraph) :
    (G.subdivideEdge e₀ t₀ ht₀).IsFiniteGraph := by
  rw [isFiniteGraph_iff_connected_and_finite_edges] at hG ⊢
  have := hG.2.2.1; have := hG.2.2.2
  exact ⟨isConnected_subdivideEdge G e₀ t₀ ht₀ hG.1.isPreconnected, ⟨.inl (.inr false)⟩,
    inferInstance, inferInstance⟩
/-- Subdividing an edge always produces a nontrivial point carrier (`none ≠ some (G.src e₀)`). -/
instance instNontrivialPointSubdivideEdge : Nontrivial (G.subdivideEdge e₀ t₀ ht₀).Point :=
  ⟨⟨.vertex none, .vertex (some (G.src e₀)), fun h ↦ by cases Point.vertex.inj h⟩⟩

/-- Canonical point map `(G.subdivideEdge e₀ t₀ ht₀).Point → G.Point`. -/
def subdivideEdgeFun : (G.subdivideEdge e₀ t₀ ht₀).Point → G.Point
  | .vertex none => .edge e₀ ⟨t₀, ht₀⟩ | .vertex (some x) => .vertex x
  | .edge (.inl e) s => .edge e.val s
  | .edge (.inr false) s => .edge e₀ ⟨s.val, s.property.1, s.property.2.trans ht₀.2⟩
  | .edge (.inr true) s =>
    have hs₂ : s.val < G.edgeLen e₀ - t₀ := s.property.2
    .edge e₀ ⟨t₀ + s.val, add_pos ht₀.1 s.property.1, by linarith⟩
  | .ray r s => .ray r s
lemma subdivideEdgeFun_def (x : (G.subdivideEdge e₀ t₀ ht₀).Point) :
    G.subdivideEdgeFun e₀ t₀ ht₀ x = match x with
      | .vertex none => .edge e₀ ⟨t₀, ht₀⟩ | .vertex (some y) => .vertex y
      | .edge (.inl e) s => .edge e.val s
      | .edge (.inr false) s => .edge e₀ ⟨s.val, s.property.1, s.property.2.trans ht₀.2⟩
      | .edge (.inr true) s =>
        have hs₂ : s.val < G.edgeLen e₀ - t₀ := s.property.2
        .edge e₀ ⟨t₀ + s.val, add_pos ht₀.1 s.property.1, by linarith⟩
      | .ray r s => .ray r s := by
  cases x with
  | vertex o => cases o <;> rfl | edge e _ => rcases e with _ | (false | true) <;> rfl
  | ray _ _ => rfl
@[simp, grind =] lemma subdivideEdgeFun_vertex_none :
    G.subdivideEdgeFun e₀ t₀ ht₀ (.vertex none) = .edge e₀ ⟨t₀, ht₀⟩ := rfl
@[simp, grind =] lemma subdivideEdgeFun_vertex_some (x : V) :
    G.subdivideEdgeFun e₀ t₀ ht₀ (.vertex (some x)) = .vertex x := rfl
@[simp, grind =] lemma subdivideEdgeFun_edgeMap_inl (e : {e : BEdge // e ≠ e₀}) (s : ℝ) :
    G.subdivideEdgeFun e₀ t₀ ht₀ ((G.subdivideEdge e₀ t₀ ht₀).edgeMap (.inl e) s) =
      G.edgeMap e.val s :=
  map_edgeMap_eq (G.subdivideEdgeFun e₀ t₀ ht₀) (.inl e) e.val rfl rfl rfl (fun _ _ ↦ rfl) s
@[simp, grind =] lemma subdivideEdgeFun_rayMap (r : Ray) (s : ℝ) :
    G.subdivideEdgeFun e₀ t₀ ht₀ ((G.subdivideEdge e₀ t₀ ht₀).rayMap r s) = G.rayMap r s :=
  map_rayMap_eq (G.subdivideEdgeFun e₀ t₀ ht₀) r r rfl (fun _ ↦ rfl) s
@[simp, grind =] lemma subdivideEdgeFun_edgeMap_left {s : ℝ} (hs : s ∈ Set.Icc 0 t₀) :
    G.subdivideEdgeFun e₀ t₀ ht₀ ((G.subdivideEdge e₀ t₀ ht₀).edgeMap (.inr false) s) =
      G.edgeMap e₀ s := by
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · rw [(G.subdivideEdge e₀ t₀ ht₀).edgeMap_zero (.inr false), G.edgeMap_zero e₀]; rfl
  · rcases eq_or_lt_of_le hs.2 with hst | hsl
    · have hl : (G.subdivideEdge e₀ t₀ ht₀).edgeMap (.inr false) t₀ = .vertex none :=
        (G.subdivideEdge e₀ t₀ ht₀).edgeMap_edgeLen (.inr false)
      rw [hst, hl, G.edgeMap_of_mem_Ioo e₀ ht₀]; rfl
    · rw [(G.subdivideEdge e₀ t₀ ht₀).edgeMap_of_mem_Ioo (.inr false) ⟨hs0, hsl⟩,
        G.edgeMap_of_mem_Ioo e₀ ⟨hs0, hsl.trans ht₀.2⟩]; rfl
@[simp, grind =] lemma subdivideEdgeFun_edgeMap_right {s : ℝ}
    (hs : s ∈ Set.Icc 0 (G.edgeLen e₀ - t₀)) :
    G.subdivideEdgeFun e₀ t₀ ht₀ ((G.subdivideEdge e₀ t₀ ht₀).edgeMap (.inr true) s) =
      G.edgeMap e₀ (t₀ + s) := by
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · rw [add_zero, (G.subdivideEdge e₀ t₀ ht₀).edgeMap_zero (.inr true),
      G.edgeMap_of_mem_Ioo e₀ ht₀]; rfl
  · rcases eq_or_lt_of_le hs.2 with hst | hsl
    · have hl : (G.subdivideEdge e₀ t₀ ht₀).edgeMap (.inr true) (G.edgeLen e₀ - t₀) =
          .vertex (some (G.tgt e₀)) := (G.subdivideEdge e₀ t₀ ht₀).edgeMap_edgeLen (.inr true)
      rw [hst, hl, show t₀ + (G.edgeLen e₀ - t₀) = G.edgeLen e₀ by ring, G.edgeMap_edgeLen e₀]; rfl
    · rw [(G.subdivideEdge e₀ t₀ ht₀).edgeMap_of_mem_Ioo (.inr true) ⟨hs0, hsl⟩,
        G.edgeMap_of_mem_Ioo e₀ ⟨add_pos ht₀.1 hs0, by linarith⟩]; rfl

/-- Inverse point map `G.Point → (G.subdivideEdge e₀ t₀ ht₀).Point`. -/
noncomputable def subdivideEdgeInv : G.Point → (G.subdivideEdge e₀ t₀ ht₀).Point
  | .vertex x => .vertex (some x)
  | .edge e s => by
    classical
    exact if he : e = e₀ then
      if hlt : s.val < t₀ then .edge (.inr false) ⟨s.val, s.property.1, hlt⟩
      else if hgt : t₀ < s.val then
        .edge (.inr true) ⟨s.val - t₀, sub_pos.mpr hgt, sub_lt_sub_right (he ▸ s.property.2) t₀⟩
      else .vertex none
    else .edge (.inl ⟨e, he⟩) s
  | .ray r s => .ray r s
lemma subdivideEdgeInv_def [DecidableEq BEdge] [DecidablePred (· < t₀)] [DecidablePred (t₀ < ·)]
    (x : G.Point) : G.subdivideEdgeInv e₀ t₀ ht₀ x = match x with
      | .vertex y => .vertex (some y)
      | .edge e s => if he : e = e₀ then
          if hlt : s.val < t₀ then .edge (.inr false) ⟨s.val, s.property.1, hlt⟩
          else if hgt : t₀ < s.val then
            .edge (.inr true) ⟨s.val - t₀, sub_pos.mpr hgt, sub_lt_sub_right (he ▸ s.property.2) t₀⟩
          else .vertex none
        else .edge (.inl ⟨e, he⟩) s
      | .ray r s => .ray r s := by
  cases x with
  | vertex _ | ray _ _ => rfl | edge _ _ => simp only [subdivideEdgeInv]; split_ifs <;> rfl
@[simp, grind =] lemma subdivideEdgeInv_vertex (x : V) :
    G.subdivideEdgeInv e₀ t₀ ht₀ (.vertex x) = .vertex (some x) := rfl
lemma subdivideEdgeInv_left_inv (x : (G.subdivideEdge e₀ t₀ ht₀).Point) :
    G.subdivideEdgeInv e₀ t₀ ht₀ (G.subdivideEdgeFun e₀ t₀ ht₀ x) = x := by
  classical
  cases x with
  | vertex o => cases o with | none => simp [subdivideEdgeFun, subdivideEdgeInv] | some _ => rfl
  | edge e s =>
    rcases e with ⟨e', he'⟩ | (false | true)
    · simp [subdivideEdgeFun, subdivideEdgeInv, he']
    · have hs : s.val < t₀ := s.property.2
      simp only [subdivideEdgeFun, subdivideEdgeInv, ↓reduceDIte, hs]
    · have hs : t₀ < t₀ + s.val := by linarith [s.property.1]
      have hnot : ¬ t₀ + s.val < t₀ := not_lt.mpr hs.le
      simp only [subdivideEdgeFun, subdivideEdgeInv, ↓reduceDIte, hs, hnot]
      exact congrArg _ (Subtype.ext (by simp))
  | ray _ _ => rfl
lemma subdivideEdgeInv_right_inv (x : G.Point) :
    G.subdivideEdgeFun e₀ t₀ ht₀ (G.subdivideEdgeInv e₀ t₀ ht₀ x) = x := by
  classical
  cases x with
  | vertex _ | ray _ _ => rfl
  | edge e s =>
    by_cases he : e = e₀
    · subst e
      by_cases hlt : s.val < t₀
      · simp [subdivideEdgeInv, subdivideEdgeFun, hlt]
      · by_cases hgt : t₀ < s.val
        · simp only [subdivideEdgeInv, ↓reduceDIte, hlt, hgt, subdivideEdgeFun]
          exact congrArg _ (Subtype.ext (by simp))
        · have heq : s.val = t₀ := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
          simp only [subdivideEdgeInv, ↓reduceDIte, hlt, hgt, subdivideEdgeFun]
          exact congrArg _ (Subtype.ext heq.symm)
    · simp [subdivideEdgeInv, subdivideEdgeFun, he]
lemma subdivideEdgeInv_edgeMap_ne {e : BEdge} (he : e ≠ e₀) (s : ℝ) :
    G.subdivideEdgeInv e₀ t₀ ht₀ (G.edgeMap e s) =
      (G.subdivideEdge e₀ t₀ ht₀).edgeMap (.inl ⟨e, he⟩) s := by
  rw [← subdivideEdgeFun_edgeMap_inl G e₀ t₀ ht₀ ⟨e, he⟩ s, subdivideEdgeInv_left_inv]
lemma subdivideEdgeInv_edgeMap_left {s : ℝ} (hs : s ∈ Set.Icc 0 t₀) :
    G.subdivideEdgeInv e₀ t₀ ht₀ (G.edgeMap e₀ s) =
      (G.subdivideEdge e₀ t₀ ht₀).edgeMap (.inr false) s := by
  rw [← subdivideEdgeFun_edgeMap_left G e₀ t₀ ht₀ hs, subdivideEdgeInv_left_inv]
lemma subdivideEdgeInv_edgeMap_right {s : ℝ} (hs : s ∈ Set.Icc t₀ (G.edgeLen e₀)) :
    G.subdivideEdgeInv e₀ t₀ ht₀ (G.edgeMap e₀ s) =
      (G.subdivideEdge e₀ t₀ ht₀).edgeMap (.inr true) (s - t₀) := by
  have h := subdivideEdgeFun_edgeMap_right G e₀ t₀ ht₀
    ⟨sub_nonneg.mpr hs.1, sub_le_sub_right hs.2 t₀⟩
  rw [show t₀ + (s - t₀) = s by ring] at h; rw [← h, subdivideEdgeInv_left_inv]
lemma subdivideEdgeInv_rayMap (r : Ray) (s : ℝ) :
    G.subdivideEdgeInv e₀ t₀ ht₀ (G.rayMap r s) = (G.subdivideEdge e₀ t₀ ht₀).rayMap r s := by
  rw [← subdivideEdgeFun_rayMap G e₀ t₀ ht₀ r s, subdivideEdgeInv_left_inv]

section SubdivideEdgeMetric
variable [Fact G.IsPreconnected]

lemma dist_subdivideEdgeFun_le (x y : (G.subdivideEdge e₀ t₀ ht₀).Point) :
    dist (G.subdivideEdgeFun e₀ t₀ ht₀ x) (G.subdivideEdgeFun e₀ t₀ ht₀ y) ≤ dist x y :=
  dist_map_le_of_edge_ray (G.subdivideEdgeFun e₀ t₀ ht₀)
    (fun e s hs t ht ↦ by
      rcases e with e' | (false | true)
      · simp only [subdivideEdgeFun_edgeMap_inl]; exact G.dist_edgeMap_le e'.val s t
      · rw [subdivideEdgeFun_edgeMap_left G e₀ t₀ ht₀ hs,
          subdivideEdgeFun_edgeMap_left G e₀ t₀ ht₀ ht]; exact G.dist_edgeMap_le e₀ s t
      · rw [subdivideEdgeFun_edgeMap_right G e₀ t₀ ht₀ hs,
          subdivideEdgeFun_edgeMap_right G e₀ t₀ ht₀ ht]
        exact (G.dist_edgeMap_le e₀ (t₀ + s) (t₀ + t)).trans_eq
          (by rw [show t₀ + t - (t₀ + s) = t - s by ring]))
    (fun r s _ t _ ↦ by simp only [subdivideEdgeFun_rayMap]; exact G.dist_rayMap_le r s t) x y

private lemma dist_subdivide_cross {a b : ℝ} (ha : a ∈ Set.Icc 0 t₀)
    (hb : b ∈ Set.Icc t₀ (G.edgeLen e₀)) :
    dist ((G.subdivideEdge e₀ t₀ ht₀).edgeMap (.inr false) a)
      ((G.subdivideEdge e₀ t₀ ht₀).edgeMap (.inr true) (b - t₀)) ≤ b - a := by
  let S := G.subdivideEdge e₀ t₀ ht₀
  have hmid₁ : S.edgeMap (.inr false) t₀ = .vertex none := S.edgeMap_edgeLen (.inr false)
  have hmid₂ : S.edgeMap (.inr true) 0 = .vertex none := S.edgeMap_zero (.inr true)
  calc dist (S.edgeMap (.inr false) a) (S.edgeMap (.inr true) (b - t₀))
      ≤ dist (S.edgeMap (.inr false) a) (.vertex none) +
          dist (.vertex none) (S.edgeMap (.inr true) (b - t₀)) := dist_triangle _ _ _
    _ ≤ |t₀ - a| + |(b - t₀) - 0| := add_le_add
        (hmid₁ ▸ S.dist_edgeMap_le (.inr false) a t₀)
        (hmid₂ ▸ S.dist_edgeMap_le (.inr true) 0 (b - t₀))
    _ = b - a := by
        rw [sub_zero, abs_of_nonneg (sub_nonneg.mpr ha.2), abs_of_nonneg (sub_nonneg.mpr hb.1)]
        ring

private lemma dist_subdivideEdgeInv_edge_self {s t : ℝ} (hs : s ∈ Set.Icc 0 (G.edgeLen e₀))
    (ht : t ∈ Set.Icc 0 (G.edgeLen e₀)) :
    dist (G.subdivideEdgeInv e₀ t₀ ht₀ (G.edgeMap e₀ s))
      (G.subdivideEdgeInv e₀ t₀ ht₀ (G.edgeMap e₀ t)) ≤ |t - s| := by
  rcases le_total s t₀ with hs_le | hs_ge <;> rcases le_total t t₀ with ht_le | ht_ge
  · rw [subdivideEdgeInv_edgeMap_left G e₀ t₀ ht₀ ⟨hs.1, hs_le⟩,
      subdivideEdgeInv_edgeMap_left G e₀ t₀ ht₀ ⟨ht.1, ht_le⟩]
    exact (G.subdivideEdge e₀ t₀ ht₀).dist_edgeMap_le (.inr false) s t
  · rw [subdivideEdgeInv_edgeMap_left G e₀ t₀ ht₀ ⟨hs.1, hs_le⟩,
      subdivideEdgeInv_edgeMap_right G e₀ t₀ ht₀ ⟨ht_ge, ht.2⟩]
    exact (dist_subdivide_cross G e₀ t₀ ht₀ ⟨hs.1, hs_le⟩ ⟨ht_ge, ht.2⟩).trans (le_abs_self _)
  · rw [dist_comm, subdivideEdgeInv_edgeMap_left G e₀ t₀ ht₀ ⟨ht.1, ht_le⟩,
      subdivideEdgeInv_edgeMap_right G e₀ t₀ ht₀ ⟨hs_ge, hs.2⟩]
    exact (dist_subdivide_cross G e₀ t₀ ht₀ ⟨ht.1, ht_le⟩ ⟨hs_ge, hs.2⟩).trans
      ((le_abs_self (s - t)).trans_eq (abs_sub_comm s t))
  · rw [subdivideEdgeInv_edgeMap_right G e₀ t₀ ht₀ ⟨hs_ge, hs.2⟩,
      subdivideEdgeInv_edgeMap_right G e₀ t₀ ht₀ ⟨ht_ge, ht.2⟩]
    exact ((G.subdivideEdge e₀ t₀ ht₀).dist_edgeMap_le (.inr true) (s - t₀) (t - t₀)).trans_eq
      (by rw [show (t - t₀) - (s - t₀) = t - s by ring])

lemma dist_subdivideEdgeInv_le (x y : G.Point) :
    dist (G.subdivideEdgeInv e₀ t₀ ht₀ x) (G.subdivideEdgeInv e₀ t₀ ht₀ y) ≤ dist x y :=
  dist_map_le_of_edge_ray (G.subdivideEdgeInv e₀ t₀ ht₀)
    (fun e s hs t ht ↦ by
      by_cases he : e = e₀
      · subst e; exact dist_subdivideEdgeInv_edge_self G e₀ t₀ ht₀ hs ht
      · rw [subdivideEdgeInv_edgeMap_ne G e₀ t₀ ht₀ he s,
          subdivideEdgeInv_edgeMap_ne G e₀ t₀ ht₀ he t]
        exact (G.subdivideEdge e₀ t₀ ht₀).dist_edgeMap_le (.inl ⟨e, he⟩) s t)
    (fun r s _ t _ ↦ by
      rw [subdivideEdgeInv_rayMap G e₀ t₀ ht₀ r s, subdivideEdgeInv_rayMap G e₀ t₀ ht₀ r t]
      exact (G.subdivideEdge e₀ t₀ ht₀).dist_rayMap_le r s t) x y

/-- Explicit surjective global isometry `(G.subdivideEdge e₀ t₀ ht₀).Point ≃ᵢ G.Point` sending
`.vertex none ↦ .edge e₀ ⟨t₀, ht₀⟩`, `.vertex (some v) ↦ .vertex v`, left sub-edge
`s ↦ G.edgeMap e₀ s`, and right sub-edge `s ↦ G.edgeMap e₀ (t₀ + s)`. -/
noncomputable def subdivideEdgeIsometryEquiv : (G.subdivideEdge e₀ t₀ ht₀).Point ≃ᵢ G.Point where
  toFun := G.subdivideEdgeFun e₀ t₀ ht₀
  invFun := G.subdivideEdgeInv e₀ t₀ ht₀
  left_inv := subdivideEdgeInv_left_inv G e₀ t₀ ht₀
  right_inv := subdivideEdgeInv_right_inv G e₀ t₀ ht₀
  isometry_toFun := Isometry.of_dist_eq fun x y ↦
    le_antisymm (dist_subdivideEdgeFun_le G e₀ t₀ ht₀ x y) <| by
      have h := dist_subdivideEdgeInv_le G e₀ t₀ ht₀
        (G.subdivideEdgeFun e₀ t₀ ht₀ x) (G.subdivideEdgeFun e₀ t₀ ht₀ y)
      rwa [subdivideEdgeInv_left_inv, subdivideEdgeInv_left_inv] at h
lemma subdivideEdgeIsometryEquiv_def (x : (G.subdivideEdge e₀ t₀ ht₀).Point) :
    G.subdivideEdgeIsometryEquiv e₀ t₀ ht₀ x = G.subdivideEdgeFun e₀ t₀ ht₀ x := rfl
@[simp, grind =] lemma subdivideEdgeIsometryEquiv_vertex_none :
    G.subdivideEdgeIsometryEquiv e₀ t₀ ht₀ (.vertex none) = .edge e₀ ⟨t₀, ht₀⟩ := rfl
@[simp, grind =] lemma subdivideEdgeIsometryEquiv_vertex_some (x : V) :
    G.subdivideEdgeIsometryEquiv e₀ t₀ ht₀ (.vertex (some x)) = .vertex x := rfl
@[simp, grind =] lemma subdivideEdgeIsometryEquiv_edgeMap_left {s : ℝ} (hs : s ∈ Set.Icc 0 t₀) :
    G.subdivideEdgeIsometryEquiv e₀ t₀ ht₀ ((G.subdivideEdge e₀ t₀ ht₀).edgeMap (.inr false) s) =
      G.edgeMap e₀ s := subdivideEdgeFun_edgeMap_left G e₀ t₀ ht₀ hs
@[simp, grind =] lemma subdivideEdgeIsometryEquiv_edgeMap_right {s : ℝ}
    (hs : s ∈ Set.Icc 0 (G.edgeLen e₀ - t₀)) :
    G.subdivideEdgeIsometryEquiv e₀ t₀ ht₀ ((G.subdivideEdge e₀ t₀ ht₀).edgeMap (.inr true) s) =
      G.edgeMap e₀ (t₀ + s) := subdivideEdgeFun_edgeMap_right G e₀ t₀ ht₀ hs
@[simp, grind =] lemma subdivideEdgeIsometryEquiv_symm_vertex (x : V) :
    (G.subdivideEdgeIsometryEquiv e₀ t₀ ht₀).symm (.vertex x) = .vertex (some x) := rfl
@[simp, grind =] lemma subdivideEdgeIsometryEquiv_symm_edge_self :
    (G.subdivideEdgeIsometryEquiv e₀ t₀ ht₀).symm (.edge e₀ ⟨t₀, ht₀⟩) = .vertex none :=
  (G.subdivideEdgeIsometryEquiv e₀ t₀ ht₀).symm_apply_apply (.vertex none)
end SubdivideEdgeMetric
end SubdivideEdgeAPI

/-- For any connected rayless metric multigraph `G` and any point `p : G.Point`, there exists a
connected rayless metric multigraph `G'` (preserving finiteness, compactness, and positive infimal
edge length), a vertex `v₀` of `G'`, and a surjective global isometry `Φ : G'.Point ≃ᵢ G.Point`
sending `.vertex v₀ ↦ p`. -/
theorem exists_vertexRooted_isometryEquiv (G : MetricGraph V BEdge Empty)
    [Fact G.IsConnected] (p : G.Point) :
    ∃ (V' : Type u) (BEdge' : Type v) (G' : MetricGraph V' BEdge' Empty)
      (hG' : Fact G'.IsConnected) (v₀ : V'),
      (Finite V → Finite V') ∧ (Finite BEdge → Finite BEdge') ∧
      (G.IsCompactGraph → G'.IsCompactGraph) ∧ (G.HasPosInfEdgeLen → G'.HasPosInfEdgeLen) ∧
      (G.IsFiniteGraph → G'.IsFiniteGraph) ∧
      ∃ Φ : @IsometryEquiv G'.Point G.Point
        (@MetricGraph.instPseudoMetricSpacePoint _ _ _ G'
          (@MetricGraph.instFactIsPreconnectedOfIsConnected _ _ _ G' hG')).toPseudoEMetricSpace
        G.instPseudoMetricSpacePoint.toPseudoEMetricSpace, Φ (.vertex v₀) = p := by
  cases p with
  | vertex v₀ =>
    exact ⟨V, BEdge, G, inferInstance, v₀, id, id, id, id, id, IsometryEquiv.refl G.Point, rfl⟩
  | edge e₀ s =>
    exact ⟨Option V, SubdivideEdgeIdx e₀, G.subdivideEdge e₀ s.val s.property, inferInstance, none,
      fun _ ↦ inferInstance, fun _ ↦ inferInstance,
      isCompactGraph_subdivideEdge G e₀ s.val s.property, hasPosInfEdgeLen_subdivideEdge G e₀
          s.val s.property,
      isFiniteGraph_subdivideEdge G e₀ s.val s.property, subdivideEdgeIsometryEquiv G e₀ s.val
          s.property, rfl⟩
  | ray r _ => exact r.elim

section CycleSubdivisionSymmetry
/-- Combinatorial automorphism of `(cycleGraph L hL).subdivideEdge 0 t₀ ht₀` swapping `none` and
`some ()` while fixing both sub-edges (reversing their orientations). -/
def subdivideCycleSwapIso (L : ℝ) (hL : 0 < L) (t₀ : ℝ)
    (ht₀ : t₀ ∈ Set.Ioo 0 ((cycleGraph L hL).edgeLen 0)) :
    ((cycleGraph L hL).subdivideEdge 0 t₀ ht₀).CombIso
      ((cycleGraph L hL).subdivideEdge 0 t₀ ht₀) where
  vEquiv :=
    ⟨fun | none => some () | some _ => none, fun | none => some () | some _ => none,
     fun o ↦ by cases o with | none => rfl | some u => cases u; rfl,
     fun o ↦ by cases o with | none => rfl | some u => cases u; rfl⟩
  bEdgeEquiv := Equiv.refl _
  rayEquiv := Equiv.refl _
  edgeLen_eq _ := rfl
  endpoints_eq e := by
    rcases e with ⟨e', he'⟩ | (false | true)
    exacts [absurd (Subsingleton.elim e' 0) he', Sym2.eq_swap, Sym2.eq_swap]
  rayOrigin_eq r := r.elim
lemma subdivideCycleSwapIso_def (L : ℝ) (hL : 0 < L) (t₀ : ℝ)
    (ht₀ : t₀ ∈ Set.Ioo 0 ((cycleGraph L hL).edgeLen 0)) :
    (subdivideCycleSwapIso L hL t₀ ht₀).bEdgeEquiv = Equiv.refl _ ∧
      (subdivideCycleSwapIso L hL t₀ ht₀).rayEquiv = Equiv.refl _ := ⟨rfl, rfl⟩
@[simp, grind =] lemma subdivideCycleSwapIso_vEquiv_none (L : ℝ) (hL : 0 < L) (t₀ : ℝ)
    (ht₀ : t₀ ∈ Set.Ioo 0 ((cycleGraph L hL).edgeLen 0)) :
    (subdivideCycleSwapIso L hL t₀ ht₀).vEquiv none = some () := rfl
@[simp, grind =] lemma subdivideCycleSwapIso_vEquiv_some (L : ℝ) (hL : 0 < L) (t₀ : ℝ)
    (ht₀ : t₀ ∈ Set.Ioo 0 ((cycleGraph L hL).edgeLen 0)) :
    (subdivideCycleSwapIso L hL t₀ ht₀).vEquiv (some ()) = none := rfl

/-- Point-transitive self-isometry of `cycleGraph L hL` mapping `.vertex ()` to any point `p`. -/
noncomputable def cycleGraphSelfIsometry (L : ℝ) (hL : 0 < L) (p : (cycleGraph L hL).Point) :
    (cycleGraph L hL).Point ≃ᵢ (cycleGraph L hL).Point :=
  match p with
  | .vertex _ => IsometryEquiv.refl _
  | .edge i s =>
    have hi : i = 0 := Subsingleton.elim i 0
    let s' : Set.Ioo (0 : ℝ) ((cycleGraph L hL).edgeLen 0) := hi ▸ s
    ((subdivideEdgeIsometryEquiv (cycleGraph L hL) 0 s'.val s'.property).symm.trans
      (subdivideCycleSwapIso L hL s'.val s'.property).toIsometryEquiv).trans
      (subdivideEdgeIsometryEquiv (cycleGraph L hL) 0 s'.val s'.property)
  | .ray r _ => r.elim
lemma cycleGraphSelfIsometry_def_vertex (L : ℝ) (hL : 0 < L) (u : PUnit.{1}) :
    cycleGraphSelfIsometry L hL (.vertex u) = IsometryEquiv.refl _ := rfl
/-- `cycleGraphSelfIsometry L hL p` maps the base vertex `.vertex ()` to `p`. -/
@[simp, grind =] theorem cycleGraphSelfIsometry_vertex (L : ℝ) (hL : 0 < L)
    (p : (cycleGraph L hL).Point) : cycleGraphSelfIsometry L hL p (.vertex ()) = p := by
  cases p with
  | vertex u => cases u; rfl
  | edge i s =>
    obtain rfl : i = 0 := Subsingleton.elim i 0
    change (subdivideEdgeIsometryEquiv (cycleGraph L hL) 0 s.val s.property)
      ((subdivideCycleSwapIso L hL s.val s.property).toIsometryEquiv
        ((subdivideEdgeIsometryEquiv (cycleGraph L hL) 0 s.val s.property).symm (.vertex ()))) =
            .edge 0 s
    rw [subdivideEdgeIsometryEquiv_symm_vertex, CombIso.toIsometryEquiv_vertex,
      subdivideCycleSwapIso_vEquiv_some, subdivideEdgeIsometryEquiv_vertex_none]
  | ray r _ => exact r.elim
end CycleSubdivisionSymmetry
end SubdivideEdge

/-! ### 4. Nontrivial Witnesses -/

section Witnesses

/-- Nontrivial positive witness for `segmentGraph`. -/
theorem exists_segmentGraph_nontrivial :
    ∃ (L : ℝ) (hL : 0 < L), Nontrivial (segmentGraph L hL).Point ∧
      (segmentGraph L hL).IsFiniteGraph ∧ (segmentGraph L hL).IsCompactGraph ∧
      Nonempty ((segmentGraph L hL).Point ≃ᵢ Set.Icc (0 : ℝ) L) :=
  ⟨1, zero_lt_one, inferInstance, isFiniteGraph_segmentGraph 1 zero_lt_one,
    isCompactGraph_segmentGraph 1 zero_lt_one, ⟨segmentGraphIccIsometryEquiv 1 zero_lt_one⟩⟩

/-- Nontrivial positive witness for `cycleGraph`. -/
theorem exists_cycleGraph_nontrivial :
    ∃ (L : ℝ) (hL : 0 < L), Nontrivial (cycleGraph L hL).Point ∧
      (cycleGraph L hL).IsFiniteGraph ∧ (cycleGraph L hL).IsCompactGraph ∧
      ∀ x y : (cycleGraph L hL).Point, dist x y ≤ L / 2 :=
  ⟨2, by norm_num, inferInstance, isFiniteGraph_cycleGraph 2 (by norm_num),
    isCompactGraph_cycleGraph 2 (by norm_num), dist_cycleGraph_le_half 2 (by norm_num)⟩

/-- Nontrivial positive witness for `pointedWedge`. -/
theorem exists_pointedWedge_nontrivial :
    ∃ (G : MetricGraph (WedgeVertex Bool Bool false) (PUnit.{1} ⊕ PUnit.{1}) (Empty ⊕ Empty))
      (_ : Nontrivial G.Point), G.IsFiniteGraph ∧ G.IsCompactGraph := by
  let I := segmentGraph 1 zero_lt_one
  have hnt : Nontrivial (I.pointedWedge I false false).Point :=
    ⟨⟨I.pointedWedgeInl I false false (.vertex false),
      I.pointedWedgeInl I false false (.vertex true),
      fun h ↦ by injection (pointedWedgeInl_injective I I false false h) with hb; cases hb⟩⟩
  exact ⟨I.pointedWedge I false false, hnt,
    isFiniteGraph_pointedWedge_of_isFiniteGraph I I false false
      (isFiniteGraph_segmentGraph 1 zero_lt_one) (isFiniteGraph_segmentGraph 1 zero_lt_one),
    isCompactGraph_pointedWedge I I false false
      (isCompactGraph_segmentGraph 1 zero_lt_one) (isCompactGraph_segmentGraph 1 zero_lt_one)⟩

/-- Nontrivial positive witness for `subdivideEdge`. -/
theorem exists_subdivideEdge_nontrivial :
    ∃ (G : MetricGraph (Option Bool) (SubdivideEdgeIdx (() : PUnit.{1})) Empty)
      (_ : Nontrivial G.Point), G.IsFiniteGraph ∧ G.IsCompactGraph ∧
      Fintype.card (Option Bool) = 3 ∧ Fintype.card (SubdivideEdgeIdx (() : PUnit.{1})) = 2 := by
  let I := segmentGraph 2 (by norm_num)
  have h1 : (1 : ℝ) ∈ Set.Ioo 0 (I.edgeLen ()) := by
    simp only [I, segmentGraph_edgeLen, Set.mem_Ioo]; constructor <;> norm_num
  exact ⟨I.subdivideEdge () 1 h1, inferInstance,
    isFiniteGraph_subdivideEdge I () 1 h1 (isFiniteGraph_segmentGraph 2 (by norm_num)),
    isCompactGraph_subdivideEdge I () 1 h1 (isCompactGraph_segmentGraph 2 (by norm_num)),
    by rw [Fintype.card_option]; decide, by rw [card_subdivideEdgeIdx]; decide⟩

end Witnesses

end MetricGraph
