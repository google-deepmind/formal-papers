module

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.Combinatorics.SimpleGraph.SquareComplex.Median
public import PaperLib.Combinatorics.CubicalComplex.VertexLink.Median
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import PaperLib.Geometry.Metric.MedianCubeCompletion.FourCycleComplex

/-!
# Mulder Characterization of Median Graphs via Median-Closed Hypercube Embeddings

This module establishes Mulder's theorem characterizing finite median graphs as connected induced
subgraphs of hypercube graphs whose vertex images are closed under the coordinatewise Boolean
median (`Subcube.IsMedianClosed`), together with the underlying isometric metric theorem and
concrete positive and negative witnesses.

1. **Median-closed hypercube embeddings yield median graphs**: any connected graph `G` admitting
   an induced graph embedding `e : G ↪g indexedHypercubeGraph ι` (with `[Finite ι]`) onto a
   median-closed subset `Set.range e` is isometric to the Hamming metric
   (`G.dist u v = hammingDist (e u) (e v)`), satisfies `PaperLib.SimpleGraph.IsMedianGraph G`, and
   has `e` intertwining `hG.median` with `Subcube.median`.
2. **Median graphs embed median-closed into hypercubes**: via
   `PaperLib.SimpleGraph.fourCycleSquareComplex G`, its Chepoi combinatorial $\mathrm{CAT}(0)$
   property, and the hyperplane parity embedding `hyperplaneEmbed`, every finite median graph
   embeds as a median-closed induced subgraph of `indexedHypercubeGraph X.Hyperplane` and hence
   of `hypercubeGraph n`.
3. **Mulder characterization and witnesses**: equivalence theorems for both
   `indexedHypercubeGraph ι` and `hypercubeGraph n`, together with positive witnesses for
   `indexedHypercubeGraph ι`, `hypercubeGraph n`, and `pathGraph n` (`1 ≤ n`), and negative
   witnesses for `pathGraph 0`, `cycleGraph 5`, and disconnected median-closed embeddings.

## Main declarations

* `SimpleGraph.dist_eq_hammingDist_of_embedding_indexedHypercubeGraph_isMedianClosed`,
  `SimpleGraph.dist_eq_hammingDist_of_embedding_hypercubeGraph_isMedianClosed`.
* `PaperLib.SimpleGraph.IsMedianGraph.of_embedding_indexedHypercubeGraph_isMedianClosed`,
  `PaperLib.SimpleGraph.IsMedianGraph.of_embedding_hypercubeGraph_isMedianClosed`,
  `PaperLib.SimpleGraph.IsMedianGraph.embedding_median_eq_of_isMedianClosed`.
* `PaperLib.SimpleGraph.IsMedianGraph.exists_embedding_indexedHypercubeGraph_isMedianClosed`,
  `PaperLib.SimpleGraph.IsMedianGraph.exists_embedding_hypercubeGraph_isMedianClosed`.
* `SimpleGraph.isMedianGraph_iff_exists_embedding_indexedHypercubeGraph_isMedianClosed`,
  `SimpleGraph.isMedianGraph_iff_exists_embedding_hypercubeGraph_isMedianClosed`.
* `SimpleGraph.isMedianGraph_indexedHypercubeGraph_self`,
  `SimpleGraph.isMedianGraph_hypercubeGraph_self`,
  `SimpleGraph.isMedianGraph_pathGraph`, `SimpleGraph.isMedianGraph_pathGraph_iff`,
  `SimpleGraph.not_isMedianGraph_pathGraph_zero`,
  `SimpleGraph.not_isMedianGraph_cycleGraph_five`,
  `SimpleGraph.exists_embedding_hypercubeGraph_isMedianClosed_not_isMedianGraph`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

* Luka Podrug, *Horadam cubes*, arXiv:2410.03193 (2024) (source licensed under CC BY 4.0).
-/

public section

universe u

namespace SimpleGraph

/-! ### 1. Median-Closed Hypercube Embeddings Induce Isometric Median Graphs -/

section EmbeddingToMedian

private lemma hammingDist_le_walk_length_of_embedding {V ι : Type*} {G : SimpleGraph V}
    [Fintype ι] (e : G ↪g indexedHypercubeGraph ι) :
    ∀ {u v : V} (w : G.Walk u v), hammingDist (e u) (e v) ≤ w.length
  | _, _, .nil => by simp
  | u, y, .cons (v := x) hadj w => by
    have hadj_h : (indexedHypercubeGraph ι).Adj (e u) (e x) := e.map_rel_iff.mpr hadj
    have h1 : hammingDist (e u) (e x) = 1 :=
      hammingGraph_adj_iff_hammingDist_eq_one.mp hadj_h
    have ih := hammingDist_le_walk_length_of_embedding e w
    have htri := hammingDist_triangle (e u) (e x) (e y)
    simp only [Walk.length_cons]
    omega

private lemma dist_le_hammingDist_of_embedding_isMedianClosed {V ι : Type*}
    {G : SimpleGraph V} [Fintype ι] (hconn : G.Connected)
    (e : G ↪g indexedHypercubeGraph ι) (hclosed : Subcube.IsMedianClosed (Set.range e)) :
    ∀ (d : ℕ) (u v : V), hammingDist (e u) (e v) ≤ d → G.dist u v ≤ hammingDist (e u) (e v)
  | d, u, v, hle => by
    classical
    by_cases huv : u = v
    · subst huv; simp
    · obtain ⟨w⟩ := hconn u v
      let P : ℕ → Prop := fun j ↦
        j ≤ w.length ∧ Subcube.median (e u) (e v) (e (w.getVert j)) ≠ e u
      have hex : ∃ j, P j := ⟨w.length, le_rfl, by
        rw [Walk.getVert_length, Subcube.median_self_right]
        exact fun heq ↦ huv (e.injective heq.symm)⟩
      let j := Nat.find hex
      have hj_spec : P j := Nat.find_spec hex
      have hj_pos : j ≠ 0 := by
        intro h0
        have hP0 : P 0 := by rw [← h0]; exact hj_spec
        apply hP0.2
        rw [Walk.getVert_zero, Subcube.median_self_mid]
      obtain ⟨i, hi_eq_j⟩ := Nat.exists_eq_succ_of_ne_zero hj_pos
      have hi1_spec : P (i + 1) := by change P i.succ; rw [← hi_eq_j]; exact hj_spec
      have hi_lt : i < w.length := hi1_spec.1
      have hi_not : ¬ P i := Nat.find_min hex
        (by change i < j; rw [hi_eq_j]; exact Nat.lt_succ_self i)
      have hi_eq : Subcube.median (e u) (e v) (e (w.getVert i)) = e u := by
        by_contra hne
        exact hi_not ⟨Nat.le_of_lt hi_lt, hne⟩
      let m : ι → Bool := Subcube.median (e u) (e v) (e (w.getVert (i + 1)))
      have hm_ne : m ≠ e u := hi1_spec.2
      have hm_mem : m ∈ Set.range e :=
        hclosed ⟨u, rfl⟩ ⟨v, rfl⟩ ⟨w.getVert (i + 1), rfl⟩
      obtain ⟨u', hu'⟩ := hm_mem
      have hadj_w : G.Adj (w.getVert i) (w.getVert (i + 1)) := w.adj_getVert_succ hi_lt
      have hadj_cube : (indexedHypercubeGraph ι).Adj
          (e (w.getVert i)) (e (w.getVert (i + 1))) := e.map_rel_iff.mpr hadj_w
      obtain ⟨k₀, hk₀_ne, hk₀_eq⟩ := hadj_cube
      have hm_eq_outside : ∀ k, k ≠ k₀ → m k = e u k := fun k hk ↦ by
        have hstep : e (w.getVert (i + 1)) k = e (w.getVert i) k := (hk₀_eq k hk).symm
        have hm' : m k = Subcube.median (e u) (e v) (e (w.getVert i)) k := by
          simp only [m, Subcube.median_apply, hstep]
        rw [hm', hi_eq]
      have hm_k₀_ne : m k₀ ≠ e u k₀ := fun hk₀ ↦ hm_ne (funext fun k ↦ by
        by_cases hk : k = k₀
        · exact hk ▸ hk₀
        · exact hm_eq_outside k hk)
      have hev_k₀_ne : e u k₀ ≠ e v k₀ := fun huv_k₀ ↦ by
        apply hm_k₀_ne
        simp only [m, Subcube.median_apply, ← huv_k₀, Bool.median3_self_left]
      have hm_k₀_eq_v : m k₀ = e v k₀ := by
        cases h1 : m k₀ <;> cases h2 : e u k₀ <;> cases h3 : e v k₀ <;> simp_all
      have hadj_um : (indexedHypercubeGraph ι).Adj (e u) m :=
        ⟨k₀, hm_k₀_ne.symm, fun k hk ↦ (hm_eq_outside k hk).symm⟩
      have hadj_uu' : G.Adj u u' := e.map_rel_iff.mp (hu'.symm ▸ hadj_um)
      have hfilter_eq : (Finset.univ.filter fun k ↦ e u k ≠ e v k) =
          insert k₀ (Finset.univ.filter fun k ↦ m k ≠ e v k) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hk : k = k₀
        · subst hk; simp [hm_k₀_eq_v, hev_k₀_ne]
        · simp [hk, hm_eq_outside k hk]
      have hk₀_not_mem : k₀ ∉ Finset.univ.filter fun k ↦ m k ≠ e v k := by
        simp [hm_k₀_eq_v]
      have hdist_succ : hammingDist (e u) (e v) = hammingDist (e u') (e v) + 1 := by
        rw [hu', hammingDist, hammingDist, hfilter_eq,
          Finset.card_insert_of_notMem hk₀_not_mem, add_comm]
      have hd_pos : 0 < d := by omega
      obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd_pos.ne'
      have ih := dist_le_hammingDist_of_embedding_isMedianClosed hconn e hclosed d' u' v
        (by omega)
      have htri := hconn.dist_triangle (u := u) (v := u') (w := v)
      rw [G.dist_eq_one_iff_adj.mpr hadj_uu'] at htri
      omega

/-- If `G` is connected and admits an induced graph embedding `e : G ↪g indexedHypercubeGraph ι`
onto a median-closed subset `Set.range e`, then `e` is an exact metric isometry for graph distance
and Hamming distance. -/
theorem dist_eq_hammingDist_of_embedding_indexedHypercubeGraph_isMedianClosed
    {V ι : Type*} {G : SimpleGraph V} [Fintype ι] (hconn : G.Connected)
    (e : G ↪g indexedHypercubeGraph ι) (hclosed : Subcube.IsMedianClosed (Set.range e))
    (u v : V) :
    G.dist u v = hammingDist (e u) (e v) := by
  refine le_antisymm ?_ ?_
  · exact dist_le_hammingDist_of_embedding_isMedianClosed
      hconn e hclosed (hammingDist (e u) (e v)) u v le_rfl
  · by_cases h0 : G.dist u v = 0
    · obtain rfl := hconn.dist_eq_zero_iff.mp h0
      simp
    · obtain ⟨w, hw⟩ := exists_walk_of_dist_ne_zero h0
      exact (hammingDist_le_walk_length_of_embedding e w).trans_eq hw

/-- Specialization of
`SimpleGraph.dist_eq_hammingDist_of_embedding_indexedHypercubeGraph_isMedianClosed` to
`hypercubeGraph n`. -/
theorem dist_eq_hammingDist_of_embedding_hypercubeGraph_isMedianClosed
    {V : Type*} {G : SimpleGraph V} {n : ℕ} (hconn : G.Connected)
    (e : G ↪g hypercubeGraph n) (hclosed : Subcube.IsMedianClosed (Set.range e))
    (u v : V) :
    G.dist u v = hammingDist (e u) (e v) :=
  dist_eq_hammingDist_of_embedding_indexedHypercubeGraph_isMedianClosed hconn e hclosed u v

end EmbeddingToMedian

end SimpleGraph

namespace PaperLib.SimpleGraph

section EmbeddingToMedian

open _root_.SimpleGraph

/-- **Mulder Embedding Theorem (sufficiency)**: every connected simple graph `G` admitting a
median-closed induced embedding `e : G ↪g indexedHypercubeGraph ι` over a finite index type `ι`
is a median graph. -/
theorem IsMedianGraph.of_embedding_indexedHypercubeGraph_isMedianClosed
    {V ι : Type*} {G : _root_.SimpleGraph V} [Finite ι] (hconn : G.Connected)
    (e : G ↪g indexedHypercubeGraph ι) (hclosed : Subcube.IsMedianClosed (Set.range e)) :
    IsMedianGraph G := by
  have := Fintype.ofFinite ι
  have hdist :=
    dist_eq_hammingDist_of_embedding_indexedHypercubeGraph_isMedianClosed hconn e hclosed
  refine ⟨hconn, fun x y z ↦ ?_⟩
  obtain ⟨m, hm⟩ := hclosed ⟨x, rfl⟩ ⟨y, rfl⟩ ⟨z, rfl⟩
  refine ⟨m, ?_, fun m' hm' ↦ ?_⟩
  · dsimp only
    rw [isMedian_iff, hdist x y, hdist x m, hdist m y, hdist y z, hdist y m, hdist m z,
      hdist z x, hdist z m, hdist m x]
    exact (Subcube.mem_hammingInterval_inter_iff_eq_median (e x) (e y) (e z) (e m)).mpr hm
  · dsimp only at hm'
    rw [isMedian_iff, hdist x y, hdist x m', hdist m' y, hdist y z, hdist y m', hdist m' z,
      hdist z x, hdist z m', hdist m' x] at hm'
    have hmed := (Subcube.mem_hammingInterval_inter_iff_eq_median (e x) (e y) (e z) (e m')).mp hm'
    exact e.injective (hmed.trans hm.symm)

/-- Specialization of
`PaperLib.SimpleGraph.IsMedianGraph.of_embedding_indexedHypercubeGraph_isMedianClosed` to
`hypercubeGraph n`. -/
theorem IsMedianGraph.of_embedding_hypercubeGraph_isMedianClosed
    {V : Type*} {G : _root_.SimpleGraph V} {n : ℕ} (hconn : G.Connected)
    (e : G ↪g hypercubeGraph n) (hclosed : Subcube.IsMedianClosed (Set.range e)) :
    IsMedianGraph G :=
  IsMedianGraph.of_embedding_indexedHypercubeGraph_isMedianClosed hconn e hclosed

/-- Any median-closed hypercube embedding `e : G ↪g indexedHypercubeGraph ι` intertwines the
intrinsic graph median `hG.median` with `Subcube.median`. -/
theorem IsMedianGraph.embedding_median_eq_of_isMedianClosed
    {V ι : Type*} {G : _root_.SimpleGraph V} [Finite ι] (hG : IsMedianGraph G)
    (e : G ↪g indexedHypercubeGraph ι) (hclosed : Subcube.IsMedianClosed (Set.range e))
    (x y z : V) :
    e (hG.median x y z) = Subcube.median (e x) (e y) (e z) := by
  have := Fintype.ofFinite ι
  have hdist :=
    dist_eq_hammingDist_of_embedding_indexedHypercubeGraph_isMedianClosed hG.connected e hclosed
  have hm := hG.isMedian_median x y z
  rw [isMedian_iff, hdist x y, hdist x _, hdist _ y, hdist y z, hdist y _, hdist _ z,
    hdist z x, hdist z _, hdist _ x] at hm
  exact (Subcube.mem_hammingInterval_inter_iff_eq_median
    (e x) (e y) (e z) (e (hG.median x y z))).mp hm

end EmbeddingToMedian

/-! ### 2. Finite Median Graphs Embed Median-Closed into Hypercubes (Mulder's Theorem) -/

section MedianToEmbedding

open _root_.SimpleGraph

/-- **Mulder Embedding Theorem (necessity, indexed hypercube)**: every finite median graph `G`
admits a median-closed induced graph embedding into `indexedHypercubeGraph ι` for a finite
hyperplane index type `ι` (namely
`(PaperLib.SimpleGraph.fourCycleSquareComplex G).Hyperplane`). -/
theorem IsMedianGraph.exists_embedding_indexedHypercubeGraph_isMedianClosed
    {V : Type u} [Finite V] {G : _root_.SimpleGraph V} (hG : IsMedianGraph G) :
    ∃ (ι : Type u) (_ : Finite ι) (e : G ↪g indexedHypercubeGraph ι),
      Subcube.IsMedianClosed (Set.range e) := by
  let X := PaperLib.SimpleGraph.fourCycleSquareComplex G
  have hcat : X.IsCATZero :=
    PaperLib.SimpleGraph.IsMedianGraph.isCATZero_fourCycleSquareComplex hG
  obtain ⟨v₀⟩ := hG.connected.nonempty
  let emb : V → (X.Hyperplane → Bool) := X.hyperplaneEmbed v₀
  have hfin_hyp : Finite X.Hyperplane :=
    Finite.of_surjective X.hyperplaneOf Quot.mk_surjective
  have := Fintype.ofFinite X.Hyperplane
  have hdist : ∀ u w : V, G.dist u w = hammingDist (emb u) (emb w) := fun u w ↦ by
    have hskel : X.oneSkeleton.dist u w = G.dist u w :=
      congrArg (fun H : _root_.SimpleGraph V ↦ H.dist u w)
        (PaperLib.SimpleGraph.oneSkeleton_fourCycleSquareComplex G)
    rw [← hskel, X.dist_eq_ncard_hyperplaneDiff hcat.simplyConnected hcat.embeddedSquares
        hcat.noSharedConsecutiveEdges hcat.threeSquareCyclesSpanCube v₀ u w,
      hammingDist, ← Set.ncard_coe_finset]
    congr 1
    ext H
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨fun h ↦ ⟨Finset.mem_univ H, h⟩, fun h ↦ h.2⟩
  have hadj_iff : ∀ u w : V,
      (indexedHypercubeGraph X.Hyperplane).Adj (emb u) (emb w) ↔ G.Adj u w := fun u w ↦ by
    rw [indexedHypercubeGraph_eq_hammingGraph, hammingGraph_adj_iff_hammingDist_eq_one,
      ← hdist u w, G.dist_eq_one_iff_adj]
  have hemb_inj : Function.Injective emb :=
    X.hyperplaneEmbed_injective hcat.simplyConnected hcat.embeddedSquares
        hcat.noSharedConsecutiveEdges hcat.threeSquareCyclesSpanCube v₀
  let e : G ↪g indexedHypercubeGraph X.Hyperplane :=
    ⟨⟨emb, hemb_inj⟩, hadj_iff _ _⟩
  have hclosed : Subcube.IsMedianClosed (Set.range e) :=
    X.isMedianClosed_range_hyperplaneEmbed hcat.simplyConnected hcat.embeddedSquares
        hcat.noSharedConsecutiveEdges hcat.threeSquareCyclesSpanCube v₀
  exact ⟨X.Hyperplane, hfin_hyp, e, hclosed⟩

/-- **Mulder Embedding Theorem (necessity, finite-dimensional hypercube)**: every finite median
graph `G` admits a median-closed induced graph embedding into `hypercubeGraph n` for some
`n : ℕ`. -/
theorem IsMedianGraph.exists_embedding_hypercubeGraph_isMedianClosed
    {V : Type*} [Finite V] {G : _root_.SimpleGraph V} (hG : IsMedianGraph G) :
    ∃ (n : ℕ) (e : G ↪g hypercubeGraph n), Subcube.IsMedianClosed (Set.range e) := by
  obtain ⟨ι, hfin, e, hclosed⟩ :=
    hG.exists_embedding_indexedHypercubeGraph_isMedianClosed
  obtain ⟨n, ⟨eqv⟩⟩ := Finite.exists_equiv_fin ι
  let iso := hammingGraphCongr eqv (Equiv.refl Bool)
  let e' : G ↪g hypercubeGraph n :=
    ⟨⟨fun v ↦ iso (e v), iso.injective.comp e.injective⟩, fun {u v} ↦ by
      change (hypercubeGraph n).Adj (iso (e u)) (iso (e v)) ↔ G.Adj u v
      rw [hypercubeGraph_eq_hammingGraph, iso.map_rel_iff,
        ← indexedHypercubeGraph_eq_hammingGraph, e.map_rel_iff]⟩
  refine ⟨n, e', ?_⟩
  rintro _ _ _ ⟨x, rfl⟩ ⟨y, rfl⟩ ⟨z, rfl⟩
  obtain ⟨m, hm⟩ := hclosed ⟨x, rfl⟩ ⟨y, rfl⟩ ⟨z, rfl⟩
  refine ⟨m, ?_⟩
  have he' : ∀ v i, e' v i = e v (eqv.symm i) := fun _ _ ↦ rfl
  ext i
  simp only [Subcube.median_apply, he']
  rw [← Subcube.median_apply, ← hm]

end MedianToEmbedding

end PaperLib.SimpleGraph

namespace SimpleGraph

section MedianEmbeddingEquiv

/-- **Mulder's Characterization Theorem (indexed hypercubes)**: a finite simple graph `G` is a
median graph if and only if it is connected and admits a median-closed induced graph embedding
into `indexedHypercubeGraph ι` for some finite index type `ι`. -/
theorem isMedianGraph_iff_exists_embedding_indexedHypercubeGraph_isMedianClosed
    {V : Type u} [Finite V] {G : SimpleGraph V} :
    PaperLib.SimpleGraph.IsMedianGraph G ↔
      G.Connected ∧ ∃ (ι : Type u) (_ : Finite ι) (e : G ↪g indexedHypercubeGraph ι),
        Subcube.IsMedianClosed (Set.range e) :=
  ⟨fun hG ↦ ⟨hG.connected, hG.exists_embedding_indexedHypercubeGraph_isMedianClosed⟩,
    fun ⟨hconn, _, _, e, hclosed⟩ ↦
      PaperLib.SimpleGraph.IsMedianGraph.of_embedding_indexedHypercubeGraph_isMedianClosed
        hconn e hclosed⟩

/-- **Mulder's Characterization Theorem (binary hypercubes $Q_n$)**: a finite simple graph `G`
is a median graph if and only if it is connected and admits a median-closed induced graph
embedding into `hypercubeGraph n` for some `n : ℕ`. -/
theorem isMedianGraph_iff_exists_embedding_hypercubeGraph_isMedianClosed
    {V : Type*} [Finite V] {G : SimpleGraph V} :
    PaperLib.SimpleGraph.IsMedianGraph G ↔
      G.Connected ∧ ∃ (n : ℕ) (e : G ↪g hypercubeGraph n),
        Subcube.IsMedianClosed (Set.range e) :=
  ⟨fun hG ↦ ⟨hG.connected, hG.exists_embedding_hypercubeGraph_isMedianClosed⟩,
    fun ⟨hconn, _, e, hclosed⟩ ↦
      PaperLib.SimpleGraph.IsMedianGraph.of_embedding_hypercubeGraph_isMedianClosed
        hconn e hclosed⟩

end MedianEmbeddingEquiv

/-! ### 3. Reusable Corollaries and `[Nontrivial]` Witnesses -/

section Witnesses

/-- Every finite-dimensional indexed hypercube graph `indexedHypercubeGraph ι` is a median
graph. -/
theorem isMedianGraph_indexedHypercubeGraph_self {ι : Type*} [Finite ι] :
    PaperLib.SimpleGraph.IsMedianGraph (indexedHypercubeGraph ι) :=
  PaperLib.SimpleGraph.IsMedianGraph.of_embedding_indexedHypercubeGraph_isMedianClosed
    connected_hammingGraph (RelEmbedding.refl _)
    (fun x y z _ _ _ ↦ ⟨Subcube.median x y z, rfl⟩)

/-- Every $n$-dimensional binary hypercube graph `hypercubeGraph n` is a median graph. -/
theorem isMedianGraph_hypercubeGraph_self (n : ℕ) :
    PaperLib.SimpleGraph.IsMedianGraph (hypercubeGraph n) :=
  isMedianGraph_indexedHypercubeGraph_self

private def pathPrefixEmbed (n : ℕ) (k : Fin n) (i : Fin (n - 1)) : Bool :=
  decide (i.val < k.val)

private lemma pathPrefixEmbed_injective (n : ℕ) : Function.Injective (pathPrefixEmbed n) := by
  intro a b hab
  apply Fin.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hi : a.val < n - 1 := by omega
    have hval := congrFun hab ⟨a.val, hi⟩
    simp [pathPrefixEmbed, h] at hval
  · have hi : b.val < n - 1 := by omega
    have hval := congrFun hab ⟨b.val, hi⟩
    simp [pathPrefixEmbed, h] at hval

private lemma pathPrefixEmbed_adj_iff (n : ℕ) (a b : Fin n) :
    (hypercubeGraph (n - 1)).Adj (pathPrefixEmbed n a) (pathPrefixEmbed n b) ↔
      (pathGraph n).Adj a b := by
  rw [hypercubeGraph_adj, pathGraph_adj]
  constructor
  · rintro ⟨i₀, hi₀, heq⟩
    have hne : a.val ≠ b.val := fun hab ↦ hi₀ (by simp [pathPrefixEmbed, Fin.ext hab])
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · left
      by_contra hstep
      have hlt2 : a.val + 1 < b.val := by omega
      have h1_lt : a.val < n - 1 := by omega
      have h2_lt : a.val + 1 < n - 1 := by omega
      let j₁ : Fin (n - 1) := ⟨a.val, h1_lt⟩
      let j₂ : Fin (n - 1) := ⟨a.val + 1, h2_lt⟩
      have hj12 : j₁ ≠ j₂ := by simp [j₁, j₂, Fin.ext_iff]
      have hd1 : pathPrefixEmbed n a j₁ ≠ pathPrefixEmbed n b j₁ := by
        simp [pathPrefixEmbed, j₁, hlt]
      have hd2 : pathPrefixEmbed n a j₂ ≠ pathPrefixEmbed n b j₂ := by
        simp [pathPrefixEmbed, j₂, hlt2]
      by_cases h10 : j₁ = i₀
      · exact hd2 (heq j₂ (h10 ▸ hj12.symm))
      · exact hd1 (heq j₁ h10)
    · right
      by_contra hstep
      have hlt2 : b.val + 1 < a.val := by omega
      have h1_lt : b.val < n - 1 := by omega
      have h2_lt : b.val + 1 < n - 1 := by omega
      let j₁ : Fin (n - 1) := ⟨b.val, h1_lt⟩
      let j₂ : Fin (n - 1) := ⟨b.val + 1, h2_lt⟩
      have hj12 : j₁ ≠ j₂ := by simp [j₁, j₂, Fin.ext_iff]
      have hd1 : pathPrefixEmbed n a j₁ ≠ pathPrefixEmbed n b j₁ := by
        simp [pathPrefixEmbed, j₁, hlt]
      have hd2 : pathPrefixEmbed n a j₂ ≠ pathPrefixEmbed n b j₂ := by
        simp [pathPrefixEmbed, j₂, hlt2]
      by_cases h10 : j₁ = i₀
      · exact hd2 (heq j₂ (h10 ▸ hj12.symm))
      · exact hd1 (heq j₁ h10)
  · rintro (h | h)
    · refine ⟨⟨a.val, by omega⟩, ?_, fun j hj ↦ ?_⟩
      · simp [pathPrefixEmbed]; omega
      · have hj' : j.val ≠ a.val := fun hv ↦ hj (Fin.ext hv)
        simp only [pathPrefixEmbed, decide_eq_decide]
        omega
    · refine ⟨⟨b.val, by omega⟩, ?_, fun j hj ↦ ?_⟩
      · simp [pathPrefixEmbed]; omega
      · have hj' : j.val ≠ b.val := fun hv ↦ hj (Fin.ext hv)
        simp only [pathPrefixEmbed, decide_eq_decide]
        omega

private lemma isMedianClosed_range_pathPrefixEmbed (n : ℕ) :
    Subcube.IsMedianClosed (Set.range (pathPrefixEmbed n)) := by
  have hord : ∀ {a b c : Fin n}, a ≤ b → b ≤ c →
      Subcube.median (pathPrefixEmbed n a) (pathPrefixEmbed n b) (pathPrefixEmbed n c) =
        pathPrefixEmbed n b := by
    intro a b c hab hbc
    ext i
    simp only [Subcube.median_apply, pathPrefixEmbed]
    by_cases hia : i.val < a.val
    · have hib : i.val < b.val := lt_of_lt_of_le hia hab
      have hic : i.val < c.val := lt_of_lt_of_le hib hbc
      simp [hia, hib, hic]
    · by_cases hib : i.val < b.val
      · have hic : i.val < c.val := lt_of_lt_of_le hib hbc
        simp [hia, hib, hic]
      · by_cases hic : i.val < c.val
        · simp [hia, hib, hic]
        · simp [hia, hib, hic]
  rintro _ _ _ ⟨x, rfl⟩ ⟨y, rfl⟩ ⟨z, rfl⟩
  rcases le_total x y with hxy | hyx
  · rcases le_total y z with hyz | hzy
    · exact ⟨y, (hord hxy hyz).symm⟩
    · rcases le_total x z with hxz | hzx
      · exact ⟨z, (hord hxz hzy).symm.trans (Subcube.median_comm_right _ _ _).symm⟩
      · exact ⟨x, (hord hzx hxy).symm.trans (Subcube.median_rotate _ _ _)⟩
  · rcases le_total x z with hxz | hzx
    · exact ⟨x, (hord hyx hxz).symm.trans (Subcube.median_comm_left _ _ _).symm⟩
    · rcases le_total y z with hyz | hzy
      · exact ⟨z, (hord hyz hzx).symm.trans (Subcube.median_rotate _ _ _).symm⟩
      · exact ⟨y, (hord hzy hyx).symm.trans
          ((Subcube.median_comm_left _ _ _).trans (Subcube.median_rotate _ _ _).symm)⟩

/-- Every nonempty finite path graph `pathGraph n` (`1 ≤ n`) is a median graph, witnessed by its
median-closed prefix embedding into `hypercubeGraph (n - 1)`. -/
theorem isMedianGraph_pathGraph {n : ℕ} (hn : 1 ≤ n) :
    PaperLib.SimpleGraph.IsMedianGraph (pathGraph n) := by
  let e : pathGraph n ↪g hypercubeGraph (n - 1) :=
    ⟨⟨pathPrefixEmbed n, pathPrefixEmbed_injective n⟩, pathPrefixEmbed_adj_iff n _ _⟩
  exact PaperLib.SimpleGraph.IsMedianGraph.of_embedding_hypercubeGraph_isMedianClosed
    (connected_pathGraph.mpr (by omega)) e (isMedianClosed_range_pathPrefixEmbed n)

/-- The empty path graph `pathGraph 0` is not a median graph because it is not connected. -/
theorem not_isMedianGraph_pathGraph_zero :
    ¬ PaperLib.SimpleGraph.IsMedianGraph (pathGraph 0) := fun h ↦
  (connected_pathGraph.mp h.connected) rfl

/-- A finite path graph `pathGraph n` is a median graph if and only if `1 ≤ n`. -/
theorem isMedianGraph_pathGraph_iff {n : ℕ} :
    PaperLib.SimpleGraph.IsMedianGraph (pathGraph n) ↔ 1 ≤ n :=
  ⟨fun h ↦ Nat.one_le_iff_ne_zero.mpr (connected_pathGraph.mp h.connected),
    isMedianGraph_pathGraph⟩

/-- **Negative witness**: the $5$-cycle `cycleGraph 5` is connected and triangle-free yet is not a
median graph (since every median graph is bipartite). -/
theorem not_isMedianGraph_cycleGraph_five :
    ¬ PaperLib.SimpleGraph.IsMedianGraph (cycleGraph 5) := by
  intro hG
  obtain ⟨c, hc⟩ := hG.isBipartite
  have h01 : c 0 ≠ c 1 := hc (by decide)
  have h12 : c 1 ≠ c 2 := hc (by decide)
  have h23 : c 2 ≠ c 3 := hc (by decide)
  have h34 : c 3 ≠ c 4 := hc (by decide)
  have h40 : c 4 ≠ c 0 := hc (by decide)
  cases hc0 : c 0 <;> cases hc1 : c 1 <;> cases hc2 : c 2 <;>
    cases hc3 : c 3 <;> cases hc4 : c 4 <;> simp_all

/-- **Connectedness sharpness witness**: the edgeless $2$-vertex graph `⊥ : SimpleGraph Bool`
admits a median-closed embedding into `hypercubeGraph 2`
(namely `{(false, false), (true, true)}`), yet is not a median graph because it fails
connectedness. -/
theorem exists_embedding_hypercubeGraph_isMedianClosed_not_isMedianGraph :
    (∃ e : (⊥ : SimpleGraph Bool) ↪g hypercubeGraph 2,
      Subcube.IsMedianClosed (Set.range e)) ∧
      ¬ PaperLib.SimpleGraph.IsMedianGraph (⊥ : SimpleGraph Bool) := by
  let f : Bool ↪ (Fin 2 → Bool) := ⟨fun b _ ↦ b, fun a b hab ↦ congrFun hab 0⟩
  let e : (⊥ : SimpleGraph Bool) ↪g hypercubeGraph 2 := ⟨f, by
    intro a b
    simp only [bot_adj, hypercubeGraph_adj]
    constructor
    · rintro ⟨i, hne, heq⟩
      fin_cases i
      · exact hne (heq 1 (by decide))
      · exact hne (heq 0 (by decide))
    · exact False.elim⟩
  refine ⟨⟨e, ?_⟩, ?_⟩
  · rintro _ _ _ ⟨x, rfl⟩ ⟨y, rfl⟩ ⟨z, rfl⟩
    refine ⟨Bool.median3 x y z, ?_⟩
    ext i
    rfl
  · intro hG
    obtain ⟨w⟩ := hG.connected false true
    cases w with
    | cons hadj _ => exact hadj

end Witnesses

end SimpleGraph
