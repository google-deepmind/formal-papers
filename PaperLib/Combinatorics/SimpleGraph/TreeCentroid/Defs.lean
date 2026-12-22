module

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Combinatorics.VertexSpan.BridgeMetric

import PaperLib.Combinatorics.SimpleGraph.TreeSplitting

/-!
# Distance Weights, Weight Centers, and Liu's Two-Centroid Theorem

This module develops the foundational theory of distance-sum vertex weights and weight centers
(centroids) on finite simple graphs `G : SimpleGraph V`, together with Liu's two-centroid theorem
and structural recognition criteria on finite trees `hT : T.IsTree`:

1. **Distance weights and weight centers**: defines `PaperLib.SimpleGraph.distWeight G v` as
   `∑ u : V, G.dist v u`, the minimum graph weight `PaperLib.SimpleGraph.graphWeight G` as
   `sInf (Set.range (distWeight G))`, the weight-center set
   `PaperLib.SimpleGraph.weightCenterSet G` and finset `PaperLib.SimpleGraph.weightCenterFinset G`,
   the distance to the nearest weight center `PaperLib.SimpleGraph.centroidDist G u`, and the total
   centroid distance `PaperLib.SimpleGraph.totalCentroidDist G`, together with complete `_def`,
   `@[simp, grind =]`, and graph-isomorphism (`Iso`) invariance APIs.
2. **Liu's edge-weight identity, strict convexity, and two-centroid theorem**: for a finite tree
   `hT : T.IsTree`, proves the exact edge-crossing balance formula
   `distWeight T v + (T.edgeSide v u).card = distWeight T u + (T.edgeSide u v).card`, strict
   midpoint convexity `2 * distWeight T y < distWeight T x + distWeight T z` along 2-edge paths,
   strict interior path convexity `PaperLib.SimpleGraph.IsTree.distWeight_lt_max_of_mem_uniquePath`,
   adjacency of distinct weight centers, the cardinality bound `(weightCenterSet T).ncard ≤ 2` and
   dichotomy `(weightCenterSet T).ncard = 1 ∨ (weightCenterSet T).ncard = 2`, the exact 2-centroid
   equivalence `PaperLib.SimpleGraph.IsTree.ncard_weightCenterSet_eq_two_iff`, and the one-center /
   two-center recognition criteria
   `PaperLib.SimpleGraph.IsTree.weightCenterSet_eq_singleton_of_forall_adj_lt` and
   `PaperLib.SimpleGraph.IsTree.weightCenterSet_eq_pair_of_adj_card_eq`.

## Main declarations

* `PaperLib.SimpleGraph.distWeight`, `PaperLib.SimpleGraph.distWeight_def`,
  `PaperLib.SimpleGraph.Iso.distWeight_eq`, `PaperLib.SimpleGraph.distWeight_top`,
  `PaperLib.SimpleGraph.distWeight_eq_zero_of_subsingleton`
* `PaperLib.SimpleGraph.graphWeight`, `PaperLib.SimpleGraph.graphWeight_def`,
  `PaperLib.SimpleGraph.graphWeight_le_distWeight`,
  `PaperLib.SimpleGraph.exists_distWeight_eq_graphWeight`,
  `PaperLib.SimpleGraph.Iso.graphWeight_eq`
* `PaperLib.SimpleGraph.weightCenterSet`, `PaperLib.SimpleGraph.weightCenterSet_def`,
  `PaperLib.SimpleGraph.mem_weightCenterSet_iff`, `PaperLib.SimpleGraph.nonempty_weightCenterSet`,
  `PaperLib.SimpleGraph.graphWeight_lt_distWeight_of_notMem`,
  `PaperLib.SimpleGraph.Iso.mem_weightCenterSet_iff`,
  `PaperLib.SimpleGraph.Iso.image_weightCenterSet`, `PaperLib.SimpleGraph.weightCenterFinset`,
  `PaperLib.SimpleGraph.weightCenterFinset_def`, `PaperLib.SimpleGraph.coe_weightCenterFinset`,
  `PaperLib.SimpleGraph.mem_weightCenterFinset_iff`,
  `PaperLib.SimpleGraph.weightCenterFinset_nonempty`,
  `PaperLib.SimpleGraph.card_weightCenterFinset_eq_ncard`,
  `PaperLib.SimpleGraph.weightCenterSet_top`
* `PaperLib.SimpleGraph.centroidDist`, `PaperLib.SimpleGraph.centroidDist_def`,
  `PaperLib.SimpleGraph.centroidDist_le_dist`,
  `PaperLib.SimpleGraph.exists_mem_weightCenterSet_dist_eq_centroidDist`,
  `PaperLib.SimpleGraph.centroidDist_eq_zero_of_mem`,
  `PaperLib.SimpleGraph.Connected.centroidDist_eq_zero_iff`,
  `PaperLib.SimpleGraph.Iso.centroidDist_eq`, `PaperLib.SimpleGraph.totalCentroidDist`,
  `PaperLib.SimpleGraph.totalCentroidDist_def`, `PaperLib.SimpleGraph.Iso.totalCentroidDist_eq`
* `PaperLib.SimpleGraph.IsTree.distWeight_add_card_edgeSide`,
  `PaperLib.SimpleGraph.IsTree.two_mul_distWeight_lt_of_adj_of_adj`,
  `PaperLib.SimpleGraph.IsTree.distWeight_lt_max_of_mem_uniquePath`,
  `PaperLib.SimpleGraph.IsTree.adj_of_mem_weightCenterSet`,
  `PaperLib.SimpleGraph.IsTree.ncard_weightCenterSet_le_two`,
  `PaperLib.SimpleGraph.IsTree.ncard_weightCenterSet_eq_one_or_two`,
  `PaperLib.SimpleGraph.IsTree.weightCenterSet_eq_singleton_of_forall_adj_lt`,
  `PaperLib.SimpleGraph.IsTree.weightCenterSet_eq_singleton_iff_forall_adj_lt`,
  `PaperLib.SimpleGraph.IsTree.weightCenterSet_eq_pair_of_adj_card_eq`,
  `PaperLib.SimpleGraph.IsTree.ncard_weightCenterSet_eq_two_iff`,
  `PaperLib.SimpleGraph.IsTree.exists_eq_singleton_or_pair_weightCenterSet`

## References

* C. Jordan, *Sur les assemblages de lignes*, J. Reine Angew. Math. (Crelle's Journal) (1869),
  doi:10.1515/crll.1869.70.185.
* H. Wiener, *Structural Determination of Paraffin Boiling Points*, J. Amer. Chem. Soc. (1947),
  doi:10.1021/ja01193a005.
* A. N. C. Kang and D. A. Ault, *Some properties of a centroid of a free tree*, Inform. Process.
  Lett. (1975), doi:10.1016/0020-0190(75)90055-1.
* S. L. Mitchell, *Another characterization of the centroid of a tree*, Discrete Math. (1978),
  doi:10.1016/0012-365x(78)90098-5.
* J. A. Bondy and U. S. R. Murty, *Graph Theory*, Graduate Texts in Mathematics, Springer (2008),
  doi:10.1007/978-1-84628-970-5.
* G. Chartrand, L. Lesniak, and P. Zhang, *Graphs & Digraphs*, Chapman and Hall/CRC (2015),
  doi:10.1201/b19731.
* Devsi Bantva, Samir Vaidya, *Hamiltonian chromatic number of trees*, arXiv:2012.07375 (2020)
  (source licensed under CC BY 4.0).
-/

open SimpleGraph

public section

namespace PaperLib.SimpleGraph

/-! ### Distance Weights, Weight Centers, and Centroid Distances -/

section WeightCenters

variable {V W : Type*} [Fintype V]

/-- The distance weight of a vertex `v` in a finite simple graph `G`, defined as the sum of
graph distances `∑ u : V, G.dist v u`. -/
noncomputable def distWeight (G : SimpleGraph V) (v : V) : ℕ :=
  ∑ u : V, G.dist v u

/-- Definitional expansion of `PaperLib.SimpleGraph.distWeight`. -/
theorem distWeight_def (G : SimpleGraph V) (v : V) :
    distWeight G v = ∑ u : V, G.dist v u := by
  rfl

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.distWeight`. -/
@[simp, grind =]
theorem Iso.distWeight_eq [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) : distWeight H (e v) = distWeight G v := by
  rw [distWeight_def, distWeight_def]
  exact (Fintype.sum_equiv e.toEquiv (fun u ↦ G.dist v u) (fun w ↦ H.dist (e v) w)
    fun u ↦ (e.dist_eq v u).symm).symm

/-- In the complete graph `⊤` on a finite vertex type, every vertex has distance weight
`Fintype.card V - 1`. -/
@[simp]
theorem distWeight_top (v : V) : distWeight (⊤ : SimpleGraph V) v = Fintype.card V - 1 := by
  classical
  rw [distWeight_def]
  have hsum : (∑ u : V, (⊤ : SimpleGraph V).dist v u) = ∑ u : V, if v = u then 0 else 1 :=
    Finset.sum_congr rfl fun u _ ↦ dist_top
  rw [hsum, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul,
    mul_one]
  have hfilter : Finset.univ.filter (fun u : V ↦ ¬v = u) = Finset.univ.erase v := by
    ext u
    simp [Finset.mem_erase, eq_comm]
  rw [hfilter, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]

/-- On a subsingleton vertex type, every vertex has distance weight `0`. -/
@[simp]
theorem distWeight_eq_zero_of_subsingleton [Subsingleton V] (G : SimpleGraph V) (v : V) :
    distWeight G v = 0 := by
  rw [distWeight_def]
  exact Finset.sum_eq_zero fun u _ ↦ by rw [Subsingleton.elim u v, dist_self]

/-- The graph weight of a finite simple graph `G`, defined as the minimum vertex distance weight
`sInf (Set.range (distWeight G))`. -/
noncomputable def graphWeight (G : SimpleGraph V) : ℕ :=
  sInf (Set.range (distWeight G))

/-- Definitional expansion of `PaperLib.SimpleGraph.graphWeight`. -/
theorem graphWeight_def (G : SimpleGraph V) :
    graphWeight G = sInf (Set.range (distWeight G)) := by
  rfl

/-- Every vertex's distance weight is at least `graphWeight G`. -/
theorem graphWeight_le_distWeight (G : SimpleGraph V) (v : V) :
    graphWeight G ≤ distWeight G v :=
  Nat.sInf_le ⟨v, rfl⟩

/-- On a nonempty finite vertex type, some vertex attains `graphWeight G`. -/
theorem exists_distWeight_eq_graphWeight [Nonempty V] (G : SimpleGraph V) :
    ∃ v : V, distWeight G v = graphWeight G :=
  Nat.sInf_mem (Set.range_nonempty (distWeight G))

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.graphWeight`. -/
theorem Iso.graphWeight_eq [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : graphWeight H = graphWeight G := by
  rw [graphWeight_def, graphWeight_def]
  congr 1
  ext n
  simp only [Set.mem_range]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨e.symm w, ?_⟩
    rw [← hw, ← e.apply_symm_apply w, Iso.distWeight_eq e]
    simp
  · rintro ⟨v, hv⟩
    exact ⟨e v, by rw [Iso.distWeight_eq e, hv]⟩

/-- The set of weight centers (centroids) of `G`, i.e., vertices minimizing `distWeight G`. -/
def weightCenterSet (G : SimpleGraph V) : Set V :=
  {v | distWeight G v = graphWeight G}

/-- Definitional expansion of `PaperLib.SimpleGraph.weightCenterSet`. -/
theorem weightCenterSet_def (G : SimpleGraph V) :
    weightCenterSet G = {v | distWeight G v = graphWeight G} := by
  rfl

/-- Membership characterization for `PaperLib.SimpleGraph.weightCenterSet`. -/
@[simp, grind =]
theorem mem_weightCenterSet_iff {G : SimpleGraph V} {v : V} :
    v ∈ weightCenterSet G ↔ distWeight G v = graphWeight G :=
  Iff.rfl

/-- On a nonempty finite vertex type, `weightCenterSet G` is nonempty. -/
theorem nonempty_weightCenterSet [Nonempty V] (G : SimpleGraph V) :
    (weightCenterSet G).Nonempty :=
  exists_distWeight_eq_graphWeight G

/-- Any vertex outside `weightCenterSet G` has distance weight strictly greater than
`graphWeight G`. -/
theorem graphWeight_lt_distWeight_of_notMem {G : SimpleGraph V} {v : V}
    (hv : v ∉ weightCenterSet G) : graphWeight G < distWeight G v :=
  lt_of_le_of_ne (graphWeight_le_distWeight G v) (Ne.symm hv)

/-- Graph isomorphisms preserve membership in `PaperLib.SimpleGraph.weightCenterSet`. -/
theorem Iso.mem_weightCenterSet_iff [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) : e v ∈ weightCenterSet H ↔ v ∈ weightCenterSet G := by
  rw [_root_.PaperLib.SimpleGraph.mem_weightCenterSet_iff,
    _root_.PaperLib.SimpleGraph.mem_weightCenterSet_iff,
    Iso.distWeight_eq e, Iso.graphWeight_eq e]

/-- Graph isomorphisms map `weightCenterSet G` onto `weightCenterSet H`. -/
@[simp]
theorem Iso.image_weightCenterSet [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : e '' weightCenterSet G = weightCenterSet H := by
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (Iso.mem_weightCenterSet_iff e v).mpr hv
  · intro hw
    refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
    exact (Iso.mem_weightCenterSet_iff e (e.symm w)).mp (by simpa using hw)

/-- The finite set of weight centers of `G`. -/
noncomputable def weightCenterFinset (G : SimpleGraph V) : Finset V :=
  (Set.toFinite (weightCenterSet G)).toFinset

/-- Definitional expansion of `PaperLib.SimpleGraph.weightCenterFinset`. -/
theorem weightCenterFinset_def (G : SimpleGraph V) :
    weightCenterFinset G = (Set.toFinite (weightCenterSet G)).toFinset := by
  rfl

/-- Coercing `weightCenterFinset G` to `Set V` recovers `weightCenterSet G`. -/
@[simp, norm_cast]
theorem coe_weightCenterFinset (G : SimpleGraph V) :
    (weightCenterFinset G : Set V) = weightCenterSet G :=
  Set.Finite.coe_toFinset _

/-- Membership characterization for `PaperLib.SimpleGraph.weightCenterFinset`. -/
@[simp, grind =]
theorem mem_weightCenterFinset_iff {G : SimpleGraph V} {v : V} :
    v ∈ weightCenterFinset G ↔ v ∈ weightCenterSet G :=
  Set.Finite.mem_toFinset _

/-- On a nonempty finite vertex type, `weightCenterFinset G` is nonempty. -/
theorem weightCenterFinset_nonempty [Nonempty V] (G : SimpleGraph V) :
    (weightCenterFinset G).Nonempty := by
  obtain ⟨w, hw⟩ := nonempty_weightCenterSet G
  exact ⟨w, mem_weightCenterFinset_iff.mpr hw⟩

/-- The cardinality of `weightCenterFinset G` equals `(weightCenterSet G).ncard`. -/
theorem card_weightCenterFinset_eq_ncard (G : SimpleGraph V) :
    (weightCenterFinset G).card = (weightCenterSet G).ncard := by
  rw [← Set.ncard_coe_finset, coe_weightCenterFinset]

/-- Every vertex of the complete graph `⊤` on a finite vertex type is a weight center. -/
@[simp]
theorem weightCenterSet_top : weightCenterSet (⊤ : SimpleGraph V) = Set.univ := by
  ext v
  simp only [mem_weightCenterSet_iff, Set.mem_univ, iff_true, distWeight_top, graphWeight_def]
  have hrange : Set.range (distWeight (⊤ : SimpleGraph V)) = {Fintype.card V - 1} := by
    ext n
    simp only [Set.mem_range, Set.mem_singleton_iff, distWeight_top]
    exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨v, h.symm⟩⟩
  rw [hrange, csInf_singleton]

/-- The centroid distance (level) of a vertex `u` in `G`, defined as the minimum graph distance
from `u` to any weight center in `weightCenterSet G`. -/
noncomputable def centroidDist (G : SimpleGraph V) (u : V) : ℕ :=
  sInf {k : ℕ | ∃ w ∈ weightCenterSet G, G.dist u w = k}

/-- Definitional expansion of `PaperLib.SimpleGraph.centroidDist`. -/
theorem centroidDist_def (G : SimpleGraph V) (u : V) :
    centroidDist G u = sInf {k : ℕ | ∃ w ∈ weightCenterSet G, G.dist u w = k} := by
  rfl

/-- `centroidDist G u` is at most `G.dist u w` for every weight center `w`. -/
theorem centroidDist_le_dist {G : SimpleGraph V} (u : V) {w : V} (hw : w ∈ weightCenterSet G) :
    centroidDist G u ≤ G.dist u w :=
  Nat.sInf_le ⟨w, hw, rfl⟩

/-- Every vertex `u` in a finite graph has a weight center attaining `centroidDist G u`. -/
theorem exists_mem_weightCenterSet_dist_eq_centroidDist (G : SimpleGraph V) (u : V) :
    ∃ w ∈ weightCenterSet G, G.dist u w = centroidDist G u := by
  have : Nonempty V := ⟨u⟩
  obtain ⟨w₀, hw₀⟩ := nonempty_weightCenterSet G
  have hne : ({k : ℕ | ∃ w ∈ weightCenterSet G, G.dist u w = k} : Set ℕ).Nonempty :=
    ⟨G.dist u w₀, Set.mem_ofPred_eq.mpr ⟨w₀, hw₀, rfl⟩⟩
  exact Set.mem_ofPred_eq.mp (Nat.sInf_mem hne)

/-- Every weight center has centroid distance `0`. -/
@[simp]
theorem centroidDist_eq_zero_of_mem {G : SimpleGraph V} {u : V} (hu : u ∈ weightCenterSet G) :
    centroidDist G u = 0 :=
  Nat.eq_zero_of_le_zero ((centroidDist_le_dist u hu).trans_eq (G.dist_self))

/-- In a finite connected graph, a vertex has centroid distance `0` if and only if it belongs
to `weightCenterSet G`. -/
theorem Connected.centroidDist_eq_zero_iff {G : SimpleGraph V} (hG : G.Connected) {u : V} :
    centroidDist G u = 0 ↔ u ∈ weightCenterSet G := by
  refine ⟨fun h ↦ ?_, centroidDist_eq_zero_of_mem⟩
  obtain ⟨w, hw, hdist⟩ := exists_mem_weightCenterSet_dist_eq_centroidDist G u
  rw [h, hG.dist_eq_zero_iff] at hdist
  rwa [hdist]

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.centroidDist`. -/
@[simp, grind =]
theorem Iso.centroidDist_eq [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (u : V) : centroidDist H (e u) = centroidDist G u := by
  rw [centroidDist_def, centroidDist_def]
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, hw, hdist⟩
    refine ⟨e.symm w, (Iso.mem_weightCenterSet_iff e (e.symm w)).mp (by simpa using hw), ?_⟩
    rw [← hdist]
    simpa using e.symm.dist_eq (e u) w
  · rintro ⟨w, hw, hdist⟩
    exact ⟨e w, (Iso.mem_weightCenterSet_iff e w).mpr hw, by simpa [e.dist_eq] using hdist⟩

/-- The total centroid distance (total level) of a finite simple graph `G`, defined as the sum
of `centroidDist G u` over all vertices `u`. -/
noncomputable def totalCentroidDist (G : SimpleGraph V) : ℕ :=
  ∑ u : V, centroidDist G u

/-- Definitional expansion of `PaperLib.SimpleGraph.totalCentroidDist`. -/
theorem totalCentroidDist_def (G : SimpleGraph V) :
    totalCentroidDist G = ∑ u : V, centroidDist G u := by
  rfl

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.totalCentroidDist`. -/
theorem Iso.totalCentroidDist_eq [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : totalCentroidDist H = totalCentroidDist G := by
  rw [totalCentroidDist_def, totalCentroidDist_def]
  exact (Fintype.sum_equiv e.toEquiv (fun u ↦ centroidDist G u) (fun w ↦ centroidDist H w)
    fun u ↦ (Iso.centroidDist_eq e u).symm).symm

end WeightCenters

/-! ### Liu's Two-Centroid Theorem and Weight-Center Recognition on Finite Trees -/

section TreeCentroids

variable {V : Type*} [Fintype V] {T : SimpleGraph V}

/-- **Edge-crossing distance-weight identity**: along any edge `u ~ v` of a finite tree `T`,
moving from `u` to `v` increases the distance sum by `(T.edgeSide u v).card` and decreases it
by `(T.edgeSide v u).card`. -/
theorem IsTree.distWeight_add_card_edgeSide (hT : T.IsTree) {u v : V} (huv : T.Adj u v) :
    distWeight T v + (T.edgeSide v u).card = distWeight T u + (T.edgeSide u v).card := by
  classical
  have hbr : T.IsBridge s(u, v) := hT.isBridge_of_adj huv
  have hbr' : T.IsBridge s(v, u) := by rwa [Sym2.eq_swap]
  have hdisj : Disjoint (T.edgeSide u v) (T.edgeSide v u) := hbr.disjoint_edgeSide
  have hunion : T.edgeSide u v ∪ T.edgeSide v u = Finset.univ := by
    rw [← hbr.compl_edgeSide hT.connected.preconnected, Finset.union_compl]
  have hsplit : ∀ f : V → ℕ,
      (∑ x : V, f x) = (∑ x ∈ T.edgeSide u v, f x) + ∑ x ∈ T.edgeSide v u, f x := fun f ↦ by
    rw [← Finset.sum_union hdisj, hunion]
  have hduv : ∀ x ∈ T.edgeSide u v, T.dist v x = T.dist u x + 1 := fun x hx ↦ by
    have hx' : x ∈ T.bridgeReachSet u v := by simpa [← coe_edgeSide_eq_bridgeReachSet] using hx
    have hdist := hbr.dist_eq_add_one_add_of_adj huv hx' (T.self_mem_bridgeReachSet v u)
    rw [dist_self, add_zero, dist_comm (u := x) (v := v), dist_comm (u := x) (v := u)] at hdist
    exact hdist
  have hdvu : ∀ x ∈ T.edgeSide v u, T.dist u x = T.dist v x + 1 := fun x hx ↦ by
    have hx' : x ∈ T.bridgeReachSet v u := by simpa [← coe_edgeSide_eq_bridgeReachSet] using hx
    have hdist := hbr'.dist_eq_add_one_add_of_adj huv.symm hx' (T.self_mem_bridgeReachSet u v)
    rw [dist_self, add_zero, dist_comm (u := x) (v := u), dist_comm (u := x) (v := v)] at hdist
    exact hdist
  have hsum_uv : (∑ x ∈ T.edgeSide u v, T.dist v x) =
      (∑ x ∈ T.edgeSide u v, T.dist u x) + (T.edgeSide u v).card := by
    calc (∑ x ∈ T.edgeSide u v, T.dist v x)
        = ∑ x ∈ T.edgeSide u v, (T.dist u x + 1) := Finset.sum_congr rfl hduv
      _ = (∑ x ∈ T.edgeSide u v, T.dist u x) + ∑ _x ∈ T.edgeSide u v, 1 := Finset.sum_add_distrib
      _ = (∑ x ∈ T.edgeSide u v, T.dist u x) + (T.edgeSide u v).card := by simp
  have hsum_vu : (∑ x ∈ T.edgeSide v u, T.dist u x) =
      (∑ x ∈ T.edgeSide v u, T.dist v x) + (T.edgeSide v u).card := by
    calc (∑ x ∈ T.edgeSide v u, T.dist u x)
        = ∑ x ∈ T.edgeSide v u, (T.dist v x + 1) := Finset.sum_congr rfl hdvu
      _ = (∑ x ∈ T.edgeSide v u, T.dist v x) + ∑ _x ∈ T.edgeSide v u, 1 := Finset.sum_add_distrib
      _ = (∑ x ∈ T.edgeSide v u, T.dist v x) + (T.edgeSide v u).card := by simp
  rw [distWeight_def, distWeight_def, hsplit (T.dist v), hsplit (T.dist u), hsum_uv, hsum_vu]
  omega

/-- **Strict 2-step convexity of `PaperLib.SimpleGraph.distWeight` in trees**: for any 2-edge
path `x ~ y ~ z` with `x ≠ z`, `2 * distWeight T y < distWeight T x + distWeight T z`. -/
theorem IsTree.two_mul_distWeight_lt_of_adj_of_adj (hT : T.IsTree) {x y z : V}
    (hxy : T.Adj x y) (hyz : T.Adj y z) (hxz : x ≠ z) :
    2 * distWeight T y < distWeight T x + distWeight T z := by
  classical
  have heq1 := IsTree.distWeight_add_card_edgeSide hT hxy
  have heq2 := IsTree.distWeight_add_card_edgeSide hT hyz.symm
  have hsum1 := hT.connected.card_edgeSide_add_swap (hT.isBridge_of_adj hxy)
  have hsum2 := hT.connected.card_edgeSide_add_swap (hT.isBridge_of_adj hyz.symm)
  have hdisj_set : Disjoint (T.bridgeReachSet x y) (T.bridgeReachSet z y) :=
    hT.pairwise_disjoint_bridgeReachSet_neighborSet y
      (i := ⟨x, hxy.symm⟩) (j := ⟨z, hyz⟩) (fun h ↦ hxz (congrArg Subtype.val h))
  have hdisj : Disjoint (T.edgeSide x y) (T.edgeSide z y) := by
    rw [← Finset.disjoint_coe, coe_edgeSide_eq_bridgeReachSet, coe_edgeSide_eq_bridgeReachSet]
    exact hdisj_set
  have hy_not_xy : y ∉ T.edgeSide x y := (hT.isBridge_of_adj hxy).notMem_edgeSide
  have hy_not_zy : y ∉ T.edgeSide z y := (hT.isBridge_of_adj hyz.symm).notMem_edgeSide
  have hsub : T.edgeSide x y ∪ T.edgeSide z y ⊆ Finset.univ.erase y := by
    intro w hw
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ w⟩
    rintro rfl
    rcases Finset.mem_union.mp hw with hw' | hw'
    · exact hy_not_xy hw'
    · exact hy_not_zy hw'
  have hcard_lt : (T.edgeSide x y).card + (T.edgeSide z y).card < Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj]
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ] at hle
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨y⟩
    omega
  omega

/-- **Strict interior path convexity of `PaperLib.SimpleGraph.distWeight` in trees**: every strict
internal vertex `y` on the unique path from `u` to `v` satisfies
`distWeight T y < max (distWeight T u) (distWeight T v)`. -/
theorem IsTree.distWeight_lt_max_of_mem_uniquePath (hT : T.IsTree) {u v y : V}
    (hy : y ∈ (hT.uniquePath u v).support) (hyu : y ≠ u) (hyv : y ≠ v) :
    distWeight T y < max (distWeight T u) (distWeight T v) := by
  set p := hT.uniquePath u v
  have hp : p.IsPath := hT.uniquePath_isPath u v
  obtain ⟨i₀, hi₀_eq, hi₀_le⟩ := Walk.mem_support_iff_exists_getVert.mp hy
  have hi₀_pos : 1 ≤ i₀ := by
    by_contra h0
    have hzero : i₀ = 0 := by omega
    rw [hzero, p.getVert_zero] at hi₀_eq
    exact hyu hi₀_eq.symm
  have hi₀_lt : i₀ < p.length := by
    refine lt_of_le_of_ne hi₀_le fun heq ↦ hyv ?_
    rw [← hi₀_eq, heq, p.getVert_length]
  let S : Finset ℕ := Finset.Ico 1 p.length
  have hi₀_mem : i₀ ∈ S := Finset.mem_Ico.mpr ⟨hi₀_pos, hi₀_lt⟩
  obtain ⟨m, hm_mem, hm_max⟩ :=
    Finset.exists_max_image S (fun i ↦ distWeight T (p.getVert i)) ⟨i₀, hi₀_mem⟩
  obtain ⟨hm1, hm2⟩ := Finset.mem_Ico.mp hm_mem
  have hm_sub : m - 1 < p.length := by omega
  have hadj1 : T.Adj (p.getVert (m - 1)) (p.getVert m) := by
    have h := p.adj_getVert_succ hm_sub
    rwa [show m - 1 + 1 = m by omega] at h
  have hadj2 : T.Adj (p.getVert m) (p.getVert (m + 1)) := p.adj_getVert_succ hm2
  have hne : p.getVert (m - 1) ≠ p.getVert (m + 1) := fun heq ↦ by
    have hinj := hp.getVert_injOn (Set.mem_ofPred_eq.mpr (by omega))
      (Set.mem_ofPred_eq.mpr (by omega)) heq
    omega
  have hconv := IsTree.two_mul_distWeight_lt_of_adj_of_adj hT hadj1 hadj2 hne
  by_contra hnot
  push Not at hnot
  have hmax_le : max (distWeight T u) (distWeight T v) ≤ distWeight T (p.getVert m) := by
    have hi₀_le_m := hm_max i₀ hi₀_mem
    rw [hi₀_eq] at hi₀_le_m
    exact hnot.trans hi₀_le_m
  have hleft_le : distWeight T (p.getVert (m - 1)) ≤ distWeight T (p.getVert m) := by
    by_cases hm_eq1 : m = 1
    · have hm0 : m - 1 = 0 := by omega
      rw [hm0, p.getVert_zero]
      exact (le_max_left (distWeight T u) (distWeight T v)).trans hmax_le
    · exact hm_max (m - 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
  have hright_le : distWeight T (p.getVert (m + 1)) ≤ distWeight T (p.getVert m) := by
    by_cases hm_end : m + 1 = p.length
    · rw [hm_end, p.getVert_length]
      exact (le_max_right (distWeight T u) (distWeight T v)).trans hmax_le
    · exact hm_max (m + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
  omega

/-- Any two distinct weight centers of a finite tree are adjacent. -/
theorem IsTree.adj_of_mem_weightCenterSet (hT : T.IsTree) {u v : V}
    (hu : u ∈ weightCenterSet T) (hv : v ∈ weightCenterSet T) (huv : u ≠ v) :
    T.Adj u v := by
  by_contra hnadj
  have hgt : 1 < T.dist u v := hT.connected.one_lt_dist_of_ne_of_not_adj huv hnadj
  set p := hT.uniquePath u v
  have hlen : 1 < p.length := by rw [hT.uniquePath_length_eq_dist u v]; exact hgt
  set y := p.getVert 1
  have hy_supp : y ∈ p.support := p.getVert_mem_support 1
  have hp : p.IsPath := hT.uniquePath_isPath u v
  have hyu : y ≠ u := fun h ↦ by
    have hinj := hp.getVert_injOn (Set.mem_ofPred_eq.mpr (by omega))
      (Set.mem_ofPred_eq.mpr (by omega)) (h.trans p.getVert_zero.symm)
    omega
  have hyv : y ≠ v := fun h ↦ by
    have hinj := hp.getVert_injOn (Set.mem_ofPred_eq.mpr (by omega))
      (Set.mem_ofPred_eq.mpr le_rfl) (h.trans p.getVert_length.symm)
    omega
  have hlt := IsTree.distWeight_lt_max_of_mem_uniquePath hT hy_supp hyu hyv
  rw [mem_weightCenterSet_iff.mp hu, mem_weightCenterSet_iff.mp hv, max_self] at hlt
  have hle := graphWeight_le_distWeight T y
  omega

/-- **Liu's Two-Centroid Bound**: every finite tree has at most two weight centers. -/
theorem IsTree.ncard_weightCenterSet_le_two (hT : T.IsTree) :
    (weightCenterSet T).ncard ≤ 2 := by
  classical
  rw [← card_weightCenterFinset_eq_ncard]
  by_contra hgt
  push Not at hgt
  obtain ⟨a, ha, hcard1⟩ :
      ∃ a ∈ weightCenterFinset T, 1 < ((weightCenterFinset T).erase a).card := by
    have hne : (weightCenterFinset T).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, ha⟩ := hne
    refine ⟨a, ha, ?_⟩
    rw [Finset.card_erase_of_mem ha]
    omega
  obtain ⟨b, hb, hcard2⟩ :
      ∃ b ∈ (weightCenterFinset T).erase a,
        0 < (((weightCenterFinset T).erase a).erase b).card := by
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < ((weightCenterFinset T).erase a).card by omega)
    refine ⟨b, hb, ?_⟩
    rw [Finset.card_erase_of_mem hb]
    omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp hcard2
  have hb_mem : b ∈ weightCenterSet T :=
    mem_weightCenterFinset_iff.mp (Finset.mem_of_mem_erase hb)
  have hba : b ≠ a := (Finset.mem_erase.mp hb).1
  have hc_erase : c ∈ (weightCenterFinset T).erase a := Finset.mem_of_mem_erase hc
  have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
  have hca : c ≠ a := (Finset.mem_erase.mp hc_erase).1
  have ha_mem : a ∈ weightCenterSet T := mem_weightCenterFinset_iff.mp ha
  have hc_mem : c ∈ weightCenterSet T :=
    mem_weightCenterFinset_iff.mp (Finset.mem_of_mem_erase hc_erase)
  have hab_adj : T.Adj a b := IsTree.adj_of_mem_weightCenterSet hT ha_mem hb_mem hba.symm
  have hbc_adj : T.Adj b c := IsTree.adj_of_mem_weightCenterSet hT hb_mem hc_mem hcb.symm
  have hconv := IsTree.two_mul_distWeight_lt_of_adj_of_adj hT hab_adj hbc_adj hca.symm
  rw [mem_weightCenterSet_iff.mp ha_mem, mem_weightCenterSet_iff.mp hb_mem,
    mem_weightCenterSet_iff.mp hc_mem] at hconv
  omega

/-- Every finite tree has either `1` or `2` weight centers. -/
theorem IsTree.ncard_weightCenterSet_eq_one_or_two (hT : T.IsTree) :
    (weightCenterSet T).ncard = 1 ∨ (weightCenterSet T).ncard = 2 := by
  have : Nonempty V := hT.connected.nonempty
  have hpos : 1 ≤ (weightCenterSet T).ncard := by
    rw [← card_weightCenterFinset_eq_ncard, Finset.one_le_card]
    exact weightCenterFinset_nonempty T
  have hle : (weightCenterSet T).ncard ≤ 2 := IsTree.ncard_weightCenterSet_le_two hT
  omega

/-- **One-centroid recognition criterion**: if every branch attached to `w` has strictly fewer than
half the vertices (`2 * (T.edgeSide v w).card < Fintype.card V` for every neighbor `v` of `w`),
then `{w}` is the unique weight center of `T`. -/
theorem IsTree.weightCenterSet_eq_singleton_of_forall_adj_lt (hT : T.IsTree) {w : V}
    (hw : ∀ v : V, T.Adj w v → 2 * (T.edgeSide v w).card < Fintype.card V) :
    weightCenterSet T = {w} := by
  have hw_lt : ∀ x : V, x ≠ w → distWeight T w < distWeight T x := by
    intro x hxw
    let p := hT.uniquePath w x
    have hp_not_nil : ¬p.Nil := Walk.not_nil_of_ne hxw.symm
    let v := p.snd
    have hwv : T.Adj w v := p.adj_snd hp_not_nil
    have hside := hT.connected.card_edgeSide_add_swap (hT.isBridge_of_adj hwv)
    have hcard_lt : (T.edgeSide v w).card < (T.edgeSide w v).card := by
      have h2 := hw v hwv
      omega
    have hwt := IsTree.distWeight_add_card_edgeSide hT hwv
    have hv_gt : distWeight T w < distWeight T v := by omega
    by_cases hvx : v = x
    · rwa [← hvx]
    · have hv_supp : v ∈ p.support := p.getVert_mem_support 1
      have hconv := IsTree.distWeight_lt_max_of_mem_uniquePath hT hv_supp hwv.ne.symm hvx
      rcases le_or_gt (distWeight T x) (distWeight T w) with hxw_le | hwx_lt
      · rw [max_eq_left hxw_le] at hconv
        omega
      · exact hwx_lt
  have hgw : graphWeight T = distWeight T w := by
    refine le_antisymm (graphWeight_le_distWeight T w) ?_
    have : Nonempty V := ⟨w⟩
    obtain ⟨z, hz⟩ := exists_distWeight_eq_graphWeight T
    rw [← hz]
    by_cases hzw : z = w
    · rw [hzw]
    · exact (hw_lt z hzw).le
  ext x
  rw [mem_weightCenterSet_iff, Set.mem_singleton_iff, hgw]
  constructor
  · intro hx
    by_contra hxw
    exact (hw_lt x hxw).ne hx.symm
  · intro hxw
    rw [hxw]

/-- In a finite tree, `weightCenterSet T = {w}` if and only if every neighbor `v` of `w` has
`2 * (T.edgeSide v w).card < Fintype.card V`. -/
theorem IsTree.weightCenterSet_eq_singleton_iff_forall_adj_lt (hT : T.IsTree) {w : V} :
    weightCenterSet T = {w} ↔
      ∀ v : V, T.Adj w v → 2 * (T.edgeSide v w).card < Fintype.card V := by
  refine ⟨fun h v hv ↦ ?_, IsTree.weightCenterSet_eq_singleton_of_forall_adj_lt hT⟩
  have hw_mem : w ∈ weightCenterSet T := by simp [h]
  have hv_not : v ∉ weightCenterSet T := by simp [h, hv.ne.symm]
  have hlt : distWeight T w < distWeight T v := by
    rw [mem_weightCenterSet_iff.mp hw_mem]
    exact graphWeight_lt_distWeight_of_notMem hv_not
  have hwt := IsTree.distWeight_add_card_edgeSide hT hv
  have hsum := hT.connected.card_edgeSide_add_swap (hT.isBridge_of_adj hv)
  omega

/-- **Two-centroid recognition criterion**: if an edge `w ~ w'` of a finite tree splits the
vertex set into two equal-sized sides, then `weightCenterSet T = {w, w'}`. -/
theorem IsTree.weightCenterSet_eq_pair_of_adj_card_eq (hT : T.IsTree) {w w' : V}
    (hww' : T.Adj w w') (hcard : (T.edgeSide w w').card = (T.edgeSide w' w).card) :
    weightCenterSet T = {w, w'} := by
  have heq_wt : distWeight T w = distWeight T w' := by
    have hwt := IsTree.distWeight_add_card_edgeSide hT hww'
    omega
  have hlt_off : ∀ x : V, x ≠ w → x ≠ w' → distWeight T w < distWeight T x := by
    intro x hxw hxw'
    rcases hT.connected.preconnected.mem_bridgeReachSet_or_swap w w' x with hxw_side | hxw'_side
    · have hsec : x ∈ hT.sector w' w := by rwa [← hT.bridgeReachSet_eq_sector hww'.symm]
      have hw_supp : w ∈ (hT.uniquePath w' x).support := hsec
      have hconv := IsTree.distWeight_lt_max_of_mem_uniquePath hT hw_supp hww'.ne hxw.symm
      rw [← heq_wt] at hconv
      rcases le_or_gt (distWeight T x) (distWeight T w) with hle | hgt
      · rw [max_eq_left hle] at hconv
        exact (lt_irrefl _ hconv).elim
      · exact hgt
    · have hsec : x ∈ hT.sector w w' := by rwa [← hT.bridgeReachSet_eq_sector hww']
      have hw'_supp : w' ∈ (hT.uniquePath w x).support := hsec
      have hconv := IsTree.distWeight_lt_max_of_mem_uniquePath hT hw'_supp hww'.ne.symm hxw'.symm
      rw [heq_wt] at hconv
      rcases le_or_gt (distWeight T x) (distWeight T w') with hle | hgt
      · rw [max_eq_left hle] at hconv
        rw [← heq_wt] at hconv
        exact (lt_irrefl _ hconv).elim
      · rwa [heq_wt]
  have hgw : graphWeight T = distWeight T w := by
    refine le_antisymm (graphWeight_le_distWeight T w) ?_
    have : Nonempty V := ⟨w⟩
    obtain ⟨z, hz⟩ := exists_distWeight_eq_graphWeight T
    rw [← hz]
    by_cases hzw : z = w
    · rw [hzw]
    · by_cases hzw' : z = w'
      · rw [hzw', heq_wt]
      · exact (hlt_off z hzw hzw').le
  ext x
  rw [mem_weightCenterSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff, hgw]
  constructor
  · intro hx
    by_contra hnot
    push Not at hnot
    exact (hlt_off x hnot.1 hnot.2).ne hx.symm
  · rintro (rfl | rfl)
    · rfl
    · exact heq_wt.symm

/-- **Liu's Two-Centroid Characterization**: a finite tree has exactly two weight centers if and
only if it has an edge whose two bridge sides have equal cardinality. -/
theorem IsTree.ncard_weightCenterSet_eq_two_iff (hT : T.IsTree) :
    (weightCenterSet T).ncard = 2 ↔
      ∃ u v : V, u ≠ v ∧ T.Adj u v ∧ (T.edgeSide u v).card = (T.edgeSide v u).card := by
  classical
  constructor
  · intro hcard
    rw [← card_weightCenterFinset_eq_ncard, Finset.card_eq_two] at hcard
    obtain ⟨u, v, huv, hfin⟩ := hcard
    have hu : u ∈ weightCenterSet T :=
      mem_weightCenterFinset_iff.mp (hfin ▸ Finset.mem_insert_self u {v})
    have hv : v ∈ weightCenterSet T :=
      mem_weightCenterFinset_iff.mp (hfin ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
    have hadj : T.Adj u v := IsTree.adj_of_mem_weightCenterSet hT hu hv huv
    have heq_wt : distWeight T u = distWeight T v := by
      rw [mem_weightCenterSet_iff.mp hu, mem_weightCenterSet_iff.mp hv]
    have hbal := IsTree.distWeight_add_card_edgeSide hT hadj
    exact ⟨u, v, huv, hadj, by omega⟩
  · rintro ⟨u, v, huv, hadj, hcard⟩
    rw [IsTree.weightCenterSet_eq_pair_of_adj_card_eq hT hadj hcard, Set.ncard_pair huv]

/-- Every finite tree has either a unique weight center `{w}` or a pair of adjacent weight
centers `{w, w'}` with `w ≠ w'`. -/
theorem IsTree.exists_eq_singleton_or_pair_weightCenterSet (hT : T.IsTree) :
    (∃ w : V, weightCenterSet T = {w}) ∨
      (∃ w w' : V, w ≠ w' ∧ T.Adj w w' ∧ weightCenterSet T = {w, w'}) := by
  classical
  rcases IsTree.ncard_weightCenterSet_eq_one_or_two hT with h1 | h2
  · rw [← card_weightCenterFinset_eq_ncard, Finset.card_eq_one] at h1
    obtain ⟨w, hw⟩ := h1
    refine Or.inl ⟨w, ?_⟩
    rw [← coe_weightCenterFinset, hw, Finset.coe_singleton]
  · have h2' := h2
    rw [← card_weightCenterFinset_eq_ncard, Finset.card_eq_two] at h2'
    obtain ⟨w, w', hww', hfin⟩ := h2'
    have hw : w ∈ weightCenterSet T :=
      mem_weightCenterFinset_iff.mp (hfin ▸ Finset.mem_insert_self w {w'})
    have hw' : w' ∈ weightCenterSet T :=
      mem_weightCenterFinset_iff.mp
        (hfin ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w'))
    refine Or.inr ⟨w, w', hww', IsTree.adj_of_mem_weightCenterSet hT hw hw' hww', ?_⟩
    rw [← coe_weightCenterFinset, hfin, Finset.coe_insert, Finset.coe_singleton]

end TreeCentroids

end PaperLib.SimpleGraph
