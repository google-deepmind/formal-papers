module

public import PaperLib.Combinatorics.SimpleGraph.MetricBall
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Graph Spanners, Metric Ball Trees, Bottleneck Layers, and Greedy Hitting Sets

Reusable Layer-3 infrastructure for graph spanners, pairwise and subset spanners, distance
preservers, finite metric balls and spheres, vertex volume, induced subgraph distance preservation,
lifting subgraphs of induced subgraphs, BFS spanning trees of metric balls, bottleneck layer
selection, and deterministic greedy hitting sets.

## Main declarations

* `SimpleGraph.metricBallFinset`, `SimpleGraph.metricBallFinset_def`,
  `SimpleGraph.mem_metricBallFinset_iff`, `SimpleGraph.self_mem_metricBallFinset`,
  `SimpleGraph.metricBallFinset_mono`, `SimpleGraph.card_metricBallFinset_pos`.
* `SimpleGraph.metricSphereFinset`, `SimpleGraph.metricSphereFinset_def`,
  `SimpleGraph.mem_metricSphereFinset_iff`,
  `SimpleGraph.metricSphereFinset_subset_metricBallFinset`,
  `SimpleGraph.disjoint_metricSphereFinset`.
* `SimpleGraph.vertexVol`, `SimpleGraph.vertexVol_def`, `SimpleGraph.vertexVol_empty`,
  `SimpleGraph.vertexVol_mono`, `SimpleGraph.vertexVol_union_le`, `SimpleGraph.vertexVol_univ`,
  `SimpleGraph.vertexVol_le_twice_card_edges`.
* `SimpleGraph.walk_support_subset_metricBall_of_length_le`, `SimpleGraph.edist_le_edist_induce`,
  `SimpleGraph.edist_induce_eq_of_ball`, `SimpleGraph.dist_induce_eq_of_ball`.
* `SimpleGraph.liftInduce`, `SimpleGraph.liftInduce_def`, `SimpleGraph.liftInduce_adj`,
  `SimpleGraph.liftInduce_le_of_le_induce`, `SimpleGraph.edist_liftInduce_le`,
  `SimpleGraph.dist_liftInduce_le_of_reachable`, `SimpleGraph.card_edgeFinset_liftInduce_eq`.
* `SimpleGraph.IsSpanner`, `SimpleGraph.IsPairwiseSpanner`, `SimpleGraph.IsSubsetSpanner`,
  `SimpleGraph.IsAdditiveSpanner`, `SimpleGraph.IsMultSpanner`, `SimpleGraph.IsDistPreserver`,
  their `_def`/`_iff` APIs, monotonicity, transitivity, union, and edge-count bounds
  (`SimpleGraph.card_edgeFinset_sup_le`, `SimpleGraph.card_edgeFinset_biSup_le`).
* `SimpleGraph.exists_bfsTree_metricBall`: BFS shortest-path tree spanning a closed metric ball.
* `SimpleGraph.exists_bottleneck_radius_nat`, `SimpleGraph.exists_bottleneck_radius`:
  bottleneck double-layer cardinality bound in an annulus of radii.
* `SimpleGraph.exists_hitting_set_card_le`: deterministic greedy hitting set bound.

## References

* Mingqing Zhai, Huiqiu Lin, Shicai Gong, *Spectral conditions for the existence of specified
  paths and cycles in graphs*, arXiv:1309.6700 (2013) (source licensed under CC BY 3.0).
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*}

/-! ### Finite metric balls, spheres, and vertex volume -/

section FiniteMetric

/-- The closed combinatorial metric ball of radius `r` around `c` in a finite graph `G`,
packaged as a `Finset V`. -/
noncomputable def metricBallFinset (G : SimpleGraph V) [Fintype V] (c : V) (r : ℕ) : Finset V := by
  classical exact (G.metricBall c r).toFinset

/-- Coercion characterization of `SimpleGraph.metricBallFinset`. -/
lemma metricBallFinset_def (G : SimpleGraph V) [Fintype V] (c : V) (r : ℕ) :
    (G.metricBallFinset c r : Set V) = G.metricBall c r := by
  classical
  simp [metricBallFinset]

/-- Membership characterization of `SimpleGraph.metricBallFinset`. -/
@[simp, grind =]
lemma mem_metricBallFinset_iff {G : SimpleGraph V} [Fintype V] {c v : V} {r : ℕ} :
    v ∈ G.metricBallFinset c r ↔ G.edist c v ≤ r := by
  classical
  simp [metricBallFinset]

/-- Every vertex belongs to its own finite closed metric ball of any radius. -/
lemma self_mem_metricBallFinset (G : SimpleGraph V) [Fintype V] (c : V) (r : ℕ) :
    c ∈ G.metricBallFinset c r :=
  mem_metricBallFinset_iff.mpr (G.self_mem_metricBall c r)

/-- Finite closed metric balls are monotone in the radius. -/
lemma metricBallFinset_mono {G : SimpleGraph V} [Fintype V] {c : V} {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    G.metricBallFinset c r₁ ⊆ G.metricBallFinset c r₂ :=
  fun _ hv ↦ mem_metricBallFinset_iff.mpr (G.metricBall_mono h (mem_metricBallFinset_iff.mp hv))

/-- Every finite closed metric ball has positive cardinality (it contains its center). -/
lemma card_metricBallFinset_pos (G : SimpleGraph V) [Fintype V] (c : V) (r : ℕ) :
    0 < (G.metricBallFinset c r).card :=
  Finset.card_pos.mpr ⟨c, G.self_mem_metricBallFinset c r⟩

/-- The combinatorial metric sphere of radius `r` around `c` in a finite graph `G`,
packaged as a `Finset V`. -/
noncomputable def metricSphereFinset (G : SimpleGraph V) [Fintype V] (c : V) (r : ℕ) :
    Finset V := by
  classical exact (G.metricSphere c r).toFinset

/-- Coercion characterization of `SimpleGraph.metricSphereFinset`. -/
lemma metricSphereFinset_def (G : SimpleGraph V) [Fintype V] (c : V) (r : ℕ) :
    (G.metricSphereFinset c r : Set V) = G.metricSphere c r := by
  classical
  simp [metricSphereFinset]

/-- Membership characterization of `SimpleGraph.metricSphereFinset`. -/
@[simp, grind =]
lemma mem_metricSphereFinset_iff {G : SimpleGraph V} [Fintype V] {c v : V} {r : ℕ} :
    v ∈ G.metricSphereFinset c r ↔ G.edist c v = r := by
  classical
  simp [metricSphereFinset]

/-- Every finite metric sphere is contained in the closed metric ball of the same radius. -/
lemma metricSphereFinset_subset_metricBallFinset (G : SimpleGraph V) [Fintype V] (c : V) (r : ℕ) :
    G.metricSphereFinset c r ⊆ G.metricBallFinset c r :=
  fun _ hv ↦ mem_metricBallFinset_iff.mpr
    (G.metricSphere_subset_metricBall c r (mem_metricSphereFinset_iff.mp hv))

/-- Finite metric spheres of distinct radii around the same center are disjoint. -/
lemma disjoint_metricSphereFinset {G : SimpleGraph V} [Fintype V] {c : V} {r₁ r₂ : ℕ}
    (h : r₁ ≠ r₂) : Disjoint (G.metricSphereFinset c r₁) (G.metricSphereFinset c r₂) := by
  refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
  have h₁ : G.edist c v = r₁ := mem_metricSphereFinset_iff.mp hv₁
  have h₂ : G.edist c v = r₂ := mem_metricSphereFinset_iff.mp hv₂
  exact h (Nat.cast_injective (h₁.symm.trans h₂))

/-- The vertex volume of a finite subset `S ⊆ V` in `G`: the sum of degrees of vertices in `S`. -/
def vertexVol (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  ∑ v ∈ S, G.degree v

/-- Definitional expansion of `SimpleGraph.vertexVol`. -/
lemma vertexVol_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (S : Finset V) :
    G.vertexVol S = ∑ v ∈ S, G.degree v := rfl

/-- The vertex volume of the empty set is zero. -/
@[simp]
lemma vertexVol_empty (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    G.vertexVol ∅ = 0 := by
  simp [vertexVol]

/-- Vertex volume is monotone under subset inclusion. -/
lemma vertexVol_mono {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {S T : Finset V}
    (h : S ⊆ T) : G.vertexVol S ≤ G.vertexVol T :=
  Finset.sum_le_sum_of_subset h

/-- Vertex volume is subadditive under union. -/
lemma vertexVol_union_le (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (S T : Finset V) : G.vertexVol (S ∪ T) ≤ G.vertexVol S + G.vertexVol T := by
  have h := Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := fun v ↦ G.degree v)
  simp only [vertexVol_def]
  omega

/-- The vertex volume of the entire vertex set equals twice the number of edges of `G`. -/
lemma vertexVol_univ (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    G.vertexVol Finset.univ = 2 * G.edgeFinset.card :=
  G.sum_degrees_eq_twice_card_edges

/-- The vertex volume of any subset is at most twice the number of edges of `G`. -/
lemma vertexVol_le_twice_card_edges (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (S : Finset V) : G.vertexVol S ≤ 2 * G.edgeFinset.card := by
  calc G.vertexVol S ≤ G.vertexVol Finset.univ := G.vertexVol_mono (Finset.subset_univ S)
    _ = 2 * G.edgeFinset.card := G.vertexVol_univ

end FiniteMetric

/-! ### Induced subgraph distances and lifting induced subgraphs -/

section Induce

/-- Every vertex on a walk `p : G.Walk u v` with `G.edist c u + p.length ≤ R` lies in
`G.metricBall c R`. -/
theorem walk_support_subset_metricBall_of_length_le {G : SimpleGraph V} {c u v : V} {R : ℕ}
    (p : G.Walk u v) (hp : G.edist c u + p.length ≤ R) :
    ∀ w ∈ p.support, w ∈ G.metricBall c R := by
  induction p with
  | nil =>
    intro w hw
    simp only [Walk.support_nil, List.mem_singleton] at hw
    subst hw
    exact mem_metricBall_iff.mpr (le_trans le_self_add hp)
  | @cons a b d hab q ih =>
    intro w hw
    simp only [Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hwq
    · exact mem_metricBall_iff.mpr (le_trans le_self_add hp)
    · refine ih ?_ w hwq
      have hadj : G.edist a b = 1 := edist_eq_one_iff_adj.mpr hab
      have htri : G.edist c b ≤ G.edist c a + 1 := hadj ▸ G.edist_triangle
      calc G.edist c b + q.length
          ≤ (G.edist c a + 1) + q.length := add_le_add htri le_rfl
        _ = G.edist c a + ((q.length + 1 : ℕ) : ℕ∞) := by
          push_cast
          ac_rfl
        _ = G.edist c a + (Walk.cons hab q).length := by simp [Walk.length_cons]
        _ ≤ R := hp

/-- Distances in an induced subgraph `G.induce S` are at least the ambient distances in `G`. -/
theorem edist_le_edist_induce (G : SimpleGraph V) (S : Set V) {u v : V} (hu : u ∈ S) (hv : v ∈ S) :
    G.edist u v ≤ (G.induce S).edist ⟨u, hu⟩ ⟨v, hv⟩ :=
  (Embedding.induce S).toHom.edist_le ⟨u, hu⟩ ⟨v, hv⟩

private def liftWalkInduce {G : SimpleGraph V} {S : Set V} :
    ∀ {u v : V} (p : G.Walk u v) (hu : u ∈ S) (hv : v ∈ S),
      (∀ w ∈ p.support, w ∈ S) →
      { q : (G.induce S).Walk ⟨u, hu⟩ ⟨v, hv⟩ // q.length = p.length }
  | _, _, .nil, _, _, _ =>
    ⟨.nil, rfl⟩
  | a, _, @Walk.cons _ _ _ b _ hab p, hu, hv, hp =>
    have hb : b ∈ S := hp b (by simp [Walk.support_cons])
    have hab' : (G.induce S).Adj ⟨a, hu⟩ ⟨b, hb⟩ := hab
    let ⟨q, hq⟩ := liftWalkInduce p hb hv fun w hw ↦ hp w (by simp [Walk.support_cons, hw])
    ⟨Walk.cons hab' q, by simp [Walk.length_cons, hq]⟩

/-- If every shortest `u`–`v` walk in `G` has support contained in `S`, then `G.induce S`
preserves the extended distance between `u` and `v`. -/
theorem edist_induce_eq_of_ball {G : SimpleGraph V} {S : Set V} {u v : V}
    (hu : u ∈ S) (hv : v ∈ S) (hreach : G.Reachable u v)
    (hS : ∀ p : G.Walk u v, p.length = G.dist u v → ∀ w ∈ p.support, w ∈ S) :
    (G.induce S).edist ⟨u, hu⟩ ⟨v, hv⟩ = G.edist u v := by
  refine le_antisymm ?_ (G.edist_le_edist_induce S hu hv)
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := liftWalkInduce p hu hv (hS p hp)
  calc (G.induce S).edist ⟨u, hu⟩ ⟨v, hv⟩
      ≤ q.length := q.edist_le
    _ = p.length := by rw [hq]
    _ = G.dist u v := by rw [hp]
    _ = G.edist u v := hreach.coe_dist_eq_edist

/-- If every shortest `u`–`v` walk in `G` has support contained in `S`, then `G.induce S`
preserves the natural-number distance between `u` and `v`. -/
theorem dist_induce_eq_of_ball {G : SimpleGraph V} {S : Set V} {u v : V}
    (hu : u ∈ S) (hv : v ∈ S) (hreach : G.Reachable u v)
    (hS : ∀ p : G.Walk u v, p.length = G.dist u v → ∀ w ∈ p.support, w ∈ S) :
    (G.induce S).dist ⟨u, hu⟩ ⟨v, hv⟩ = G.dist u v := by
  simpa only [SimpleGraph.dist] using congrArg ENat.toNat (edist_induce_eq_of_ball hu hv hreach hS)

/-- Lift a graph `K` on a subtype `S : Set V` back to a graph on `V` with all vertices outside
`S` isolated. -/
def liftInduce (S : Set V) (K : SimpleGraph S) : SimpleGraph V where
  Adj u v := ∃ (hu : u ∈ S) (hv : v ∈ S), K.Adj ⟨u, hu⟩ ⟨v, hv⟩
  symm := ⟨fun _ _ ⟨hu, hv, h⟩ ↦ ⟨hv, hu, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hu, _, h⟩ ↦ K.loopless.irrefl ⟨_, hu⟩ h⟩

/-- Definitional adjacency expansion of `SimpleGraph.liftInduce`. -/
lemma liftInduce_def (S : Set V) (K : SimpleGraph S) (u v : V) :
    (liftInduce S K).Adj u v = ∃ (hu : u ∈ S) (hv : v ∈ S), K.Adj ⟨u, hu⟩ ⟨v, hv⟩ := rfl

/-- Adjacency characterization of `SimpleGraph.liftInduce`. -/
@[simp, grind =]
lemma liftInduce_adj {S : Set V} {K : SimpleGraph S} {u v : V} :
    (liftInduce S K).Adj u v ↔ ∃ (hu : u ∈ S) (hv : v ∈ S), K.Adj ⟨u, hu⟩ ⟨v, hv⟩ := Iff.rfl

/-- Lifting a subgraph `K ≤ G.induce S` produces a subgraph of `G`. -/
lemma liftInduce_le_of_le_induce {G : SimpleGraph V} {S : Set V} {K : SimpleGraph S}
    (hK : K ≤ G.induce S) : liftInduce S K ≤ G := by
  intro u v huv
  obtain ⟨hu, hv, h⟩ := liftInduce_adj.mp huv
  exact hK h

/-- The canonical graph homomorphism embedding `K` into `liftInduce S K`. -/
def liftInduceHom (S : Set V) (K : SimpleGraph S) : K →g liftInduce S K where
  toFun := Subtype.val
  map_rel' {x y} hxy := ⟨x.property, y.property, hxy⟩

/-- Definitional expansion of `SimpleGraph.liftInduceHom` on vertices. -/
lemma liftInduceHom_def (S : Set V) (K : SimpleGraph S) :
    (liftInduceHom S K : S → V) = Subtype.val := rfl

/-- Evaluation of `SimpleGraph.liftInduceHom` on a subtype vertex. -/
@[simp, grind =]
lemma liftInduceHom_apply (S : Set V) (K : SimpleGraph S) (x : S) :
    liftInduceHom S K x = x.val := rfl

/-- Extended distances in `liftInduce S K` are at most those in `K`. -/
lemma edist_liftInduce_le (S : Set V) (K : SimpleGraph S) (x y : S) :
    (liftInduce S K).edist x.val y.val ≤ K.edist x y :=
  (liftInduceHom S K).edist_le x y

/-- Natural-number distances in `liftInduce S K` are at most those in `K` for `K`-reachable
pairs. -/
lemma dist_liftInduce_le_of_reachable (S : Set V) (K : SimpleGraph S) {x y : S}
    (h : K.Reachable x y) : (liftInduce S K).dist x.val y.val ≤ K.dist x y :=
  (liftInduceHom S K).dist_le h

/-- Lifting `K : SimpleGraph S` to `V` preserves the number of edges. -/
theorem card_edgeFinset_liftInduce_eq (S : Set V) (K : SimpleGraph S)
    [Fintype (liftInduce S K).edgeSet] [Fintype K.edgeSet] :
    (liftInduce S K).edgeFinset.card = K.edgeFinset.card := by
  refine (Finset.card_bij (fun e _ ↦ Sym2.map Subtype.val e) ?_ ?_ ?_).symm
  · intro e he
    rw [mem_edgeFinset] at he ⊢
    induction e using Sym2.ind with
    | _ x y =>
      exact ⟨x.property, y.property, he⟩
  · intro e₁ _ e₂ _ h
    exact Sym2.map.injective Subtype.val_injective h
  · intro e he
    rw [mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨hu, hv, h⟩ := liftInduce_adj.mp he
      exact ⟨s(⟨u, hu⟩, ⟨v, hv⟩), mem_edgeFinset.mpr h, rfl⟩

end Induce

/-! ### Spanners and distance preservers -/

section Spanners

/-- A subgraph `H` of `G` is an **`f`-spanner** of `G` if `H ≤ G` and every `G`-reachable pair
`(u, v)` remains `H`-reachable with `(H.dist u v : ℝ) ≤ f (G.dist u v)`. -/
def IsSpanner (G : SimpleGraph V) (f : ℝ → ℝ) (H : SimpleGraph V) : Prop :=
  H ≤ G ∧ ∀ u v : V, G.Reachable u v → H.Reachable u v ∧ (H.dist u v : ℝ) ≤ f (G.dist u v)

/-- Definitional expansion of `SimpleGraph.IsSpanner`. -/
lemma isSpanner_def (G : SimpleGraph V) (f : ℝ → ℝ) (H : SimpleGraph V) :
    G.IsSpanner f H =
      (H ≤ G ∧ ∀ u v : V, G.Reachable u v →
        H.Reachable u v ∧ (H.dist u v : ℝ) ≤ f (G.dist u v)) := rfl

/-- Logical characterization of `SimpleGraph.IsSpanner`. -/
@[simp, grind =]
lemma isSpanner_iff {G H : SimpleGraph V} {f : ℝ → ℝ} :
    G.IsSpanner f H ↔
      H ≤ G ∧ ∀ u v : V, G.Reachable u v →
        H.Reachable u v ∧ (H.dist u v : ℝ) ≤ f (G.dist u v) := Iff.rfl

/-- A subgraph `H` of `G` is a **pairwise `f`-spanner** for a set of vertex pairs `P` if `H ≤ G`
and every `G`-reachable pair `(u, v) ∈ P` remains `H`-reachable with
`(H.dist u v : ℝ) ≤ f (G.dist u v)`. -/
def IsPairwiseSpanner (G : SimpleGraph V) (P : Set (V × V)) (f : ℝ → ℝ)
    (H : SimpleGraph V) : Prop :=
  H ≤ G ∧ ∀ p ∈ P, G.Reachable p.1 p.2 →
    H.Reachable p.1 p.2 ∧ (H.dist p.1 p.2 : ℝ) ≤ f (G.dist p.1 p.2)

/-- Definitional expansion of `SimpleGraph.IsPairwiseSpanner`. -/
lemma isPairwiseSpanner_def (G : SimpleGraph V) (P : Set (V × V)) (f : ℝ → ℝ)
    (H : SimpleGraph V) :
    G.IsPairwiseSpanner P f H =
      (H ≤ G ∧ ∀ p ∈ P, G.Reachable p.1 p.2 →
        H.Reachable p.1 p.2 ∧ (H.dist p.1 p.2 : ℝ) ≤ f (G.dist p.1 p.2)) := rfl

/-- Logical characterization of `SimpleGraph.IsPairwiseSpanner`. -/
@[simp, grind =]
lemma isPairwiseSpanner_iff {G H : SimpleGraph V} {P : Set (V × V)} {f : ℝ → ℝ} :
    G.IsPairwiseSpanner P f H ↔
      H ≤ G ∧ ∀ p ∈ P, G.Reachable p.1 p.2 →
        H.Reachable p.1 p.2 ∧ (H.dist p.1 p.2 : ℝ) ≤ f (G.dist p.1 p.2) := Iff.rfl

/-- A subgraph `H` of `G` is a **subset `f`-spanner** for a terminal set `U ⊆ V` if it is a
pairwise `f`-spanner for `U ×ˢ U`. -/
def IsSubsetSpanner (G : SimpleGraph V) (U : Set V) (f : ℝ → ℝ) (H : SimpleGraph V) : Prop :=
  G.IsPairwiseSpanner (U ×ˢ U) f H

/-- Definitional expansion of `SimpleGraph.IsSubsetSpanner`. -/
lemma isSubsetSpanner_def (G : SimpleGraph V) (U : Set V) (f : ℝ → ℝ) (H : SimpleGraph V) :
    G.IsSubsetSpanner U f H = G.IsPairwiseSpanner (U ×ˢ U) f H := rfl

/-- Logical characterization of `SimpleGraph.IsSubsetSpanner`. -/
@[simp, grind =]
lemma isSubsetSpanner_iff {G H : SimpleGraph V} {U : Set V} {f : ℝ → ℝ} :
    G.IsSubsetSpanner U f H ↔
      H ≤ G ∧ ∀ u ∈ U, ∀ v ∈ U, G.Reachable u v →
        H.Reachable u v ∧ (H.dist u v : ℝ) ≤ f (G.dist u v) := by
  constructor
  · rintro ⟨hle, h⟩
    exact ⟨hle, fun u hu v hv hr ↦ h (u, v) ⟨hu, hv⟩ hr⟩
  · rintro ⟨hle, h⟩
    exact ⟨hle, fun p hp hr ↦ h p.1 hp.1 p.2 hp.2 hr⟩

/-- A subgraph `H` of `G` is an **additive `+a`-spanner** of `G` if it is a `(d ↦ d + a)`-spanner
of `G`. -/
def IsAdditiveSpanner (G : SimpleGraph V) (a : ℝ) (H : SimpleGraph V) : Prop :=
  G.IsSpanner (fun d ↦ d + a) H

/-- Definitional expansion of `SimpleGraph.IsAdditiveSpanner`. -/
lemma isAdditiveSpanner_def (G : SimpleGraph V) (a : ℝ) (H : SimpleGraph V) :
    G.IsAdditiveSpanner a H = G.IsSpanner (fun d ↦ d + a) H := rfl

/-- Logical characterization of `SimpleGraph.IsAdditiveSpanner`. -/
@[simp, grind =]
lemma isAdditiveSpanner_iff {G H : SimpleGraph V} {a : ℝ} :
    G.IsAdditiveSpanner a H ↔
      H ≤ G ∧ ∀ u v : V, G.Reachable u v →
        H.Reachable u v ∧ (H.dist u v : ℝ) ≤ G.dist u v + a := Iff.rfl

/-- A subgraph `H` of `G` is a **multiplicative `t`-spanner** of `G` if it is a
`(d ↦ t * d)`-spanner of `G`. -/
def IsMultSpanner (G : SimpleGraph V) (t : ℝ) (H : SimpleGraph V) : Prop :=
  G.IsSpanner (fun d ↦ t * d) H

/-- Definitional expansion of `SimpleGraph.IsMultSpanner`. -/
lemma isMultSpanner_def (G : SimpleGraph V) (t : ℝ) (H : SimpleGraph V) :
    G.IsMultSpanner t H = G.IsSpanner (fun d ↦ t * d) H := rfl

/-- Logical characterization of `SimpleGraph.IsMultSpanner`. -/
@[simp, grind =]
lemma isMultSpanner_iff {G H : SimpleGraph V} {t : ℝ} :
    G.IsMultSpanner t H ↔
      H ≤ G ∧ ∀ u v : V, G.Reachable u v →
        H.Reachable u v ∧ (H.dist u v : ℝ) ≤ t * G.dist u v := Iff.rfl

/-- A subgraph `H` of `G` is a **distance preserver** for a set of vertex pairs `P` if `H ≤ G`
and `H.edist p.1 p.2 = G.edist p.1 p.2` for all `p ∈ P`. -/
def IsDistPreserver (G : SimpleGraph V) (P : Set (V × V)) (H : SimpleGraph V) : Prop :=
  H ≤ G ∧ ∀ p ∈ P, H.edist p.1 p.2 = G.edist p.1 p.2

/-- Definitional expansion of `SimpleGraph.IsDistPreserver`. -/
lemma isDistPreserver_def (G : SimpleGraph V) (P : Set (V × V)) (H : SimpleGraph V) :
    G.IsDistPreserver P H = (H ≤ G ∧ ∀ p ∈ P, H.edist p.1 p.2 = G.edist p.1 p.2) := rfl

/-- Logical characterization of `SimpleGraph.IsDistPreserver`. -/
@[simp, grind =]
lemma isDistPreserver_iff {G H : SimpleGraph V} {P : Set (V × V)} :
    G.IsDistPreserver P H ↔ H ≤ G ∧ ∀ p ∈ P, H.edist p.1 p.2 = G.edist p.1 p.2 := Iff.rfl

/-- Adding edges to an `f`-spanner inside `G` preserves the `f`-spanner property. -/
lemma IsSpanner.mono_graph {G H H' : SimpleGraph V} {f : ℝ → ℝ}
    (h : G.IsSpanner f H) (hHH' : H ≤ H') (hH'G : H' ≤ G) : G.IsSpanner f H' := by
  refine ⟨hH'G, fun u v hreach ↦ ?_⟩
  obtain ⟨hrH, hdist⟩ := h.2 u v hreach
  refine ⟨hrH.mono hHH', le_trans ?_ hdist⟩
  exact_mod_cast hrH.dist_anti hHH'

/-- Adding edges to a pairwise `f`-spanner inside `G` preserves the pairwise spanner property. -/
lemma IsPairwiseSpanner.mono_graph {G H H' : SimpleGraph V} {P : Set (V × V)} {f : ℝ → ℝ}
    (h : G.IsPairwiseSpanner P f H) (hHH' : H ≤ H') (hH'G : H' ≤ G) :
    G.IsPairwiseSpanner P f H' := by
  refine ⟨hH'G, fun p hp hreach ↦ ?_⟩
  obtain ⟨hrH, hdist⟩ := h.2 p hp hreach
  refine ⟨hrH.mono hHH', le_trans ?_ hdist⟩
  exact_mod_cast hrH.dist_anti hHH'

/-- Adding edges to a subset `f`-spanner inside `G` preserves the subset spanner property. -/
lemma IsSubsetSpanner.mono_graph {G H H' : SimpleGraph V} {U : Set V} {f : ℝ → ℝ}
    (h : G.IsSubsetSpanner U f H) (hHH' : H ≤ H') (hH'G : H' ≤ G) :
    G.IsSubsetSpanner U f H' :=
  IsPairwiseSpanner.mono_graph h hHH' hH'G

/-- Adding edges to an additive `+a`-spanner inside `G` preserves the additive spanner property. -/
lemma IsAdditiveSpanner.mono_graph {G H H' : SimpleGraph V} {a : ℝ}
    (h : G.IsAdditiveSpanner a H) (hHH' : H ≤ H') (hH'G : H' ≤ G) :
    G.IsAdditiveSpanner a H' :=
  IsSpanner.mono_graph h hHH' hH'G

/-- Adding edges to a multiplicative `t`-spanner inside `G` preserves the multiplicative spanner
property. -/
lemma IsMultSpanner.mono_graph {G H H' : SimpleGraph V} {t : ℝ}
    (h : G.IsMultSpanner t H) (hHH' : H ≤ H') (hH'G : H' ≤ G) :
    G.IsMultSpanner t H' :=
  IsSpanner.mono_graph h hHH' hH'G

/-- Adding edges to a distance preserver inside `G` preserves the distance preserver property. -/
lemma IsDistPreserver.mono_graph {G H H' : SimpleGraph V} {P : Set (V × V)}
    (h : G.IsDistPreserver P H) (hHH' : H ≤ H') (hH'G : H' ≤ G) :
    G.IsDistPreserver P H' := by
  refine ⟨hH'G, fun p hp ↦ le_antisymm ?_ (edist_anti hH'G)⟩
  calc H'.edist p.1 p.2 ≤ H.edist p.1 p.2 := edist_anti hHH'
    _ = G.edist p.1 p.2 := h.2 p hp

/-- Weakening the stretch function of a spanner preserves the spanner property. -/
lemma IsSpanner.mono_stretch {G H : SimpleGraph V} {f g : ℝ → ℝ}
    (h : G.IsSpanner f H) (hfg : ∀ d : ℕ, f d ≤ g d) : G.IsSpanner g H :=
  ⟨h.1, fun u v hr ↦ ⟨(h.2 u v hr).1, (h.2 u v hr).2.trans (hfg (G.dist u v))⟩⟩

/-- Weakening the stretch function of a pairwise spanner preserves the pairwise spanner
property. -/
lemma IsPairwiseSpanner.mono_stretch {G H : SimpleGraph V} {P : Set (V × V)} {f g : ℝ → ℝ}
    (h : G.IsPairwiseSpanner P f H) (hfg : ∀ d : ℕ, f d ≤ g d) : G.IsPairwiseSpanner P g H :=
  ⟨h.1, fun p hp hr ↦ ⟨(h.2 p hp hr).1, (h.2 p hp hr).2.trans (hfg (G.dist p.1 p.2))⟩⟩

/-- Restricting the demand pairs of a pairwise spanner preserves the pairwise spanner property. -/
lemma IsPairwiseSpanner.mono_pairs {G H : SimpleGraph V} {P Q : Set (V × V)} {f : ℝ → ℝ}
    (h : G.IsPairwiseSpanner P f H) (hQP : Q ⊆ P) : G.IsPairwiseSpanner Q f H :=
  ⟨h.1, fun p hp hr ↦ h.2 p (hQP hp) hr⟩

/-- Composition of additive spanners adds their additive stretches. -/
lemma IsAdditiveSpanner.trans {G H₁ H₂ : SimpleGraph V} {a₁ a₂ : ℝ}
    (h₁ : G.IsAdditiveSpanner a₁ H₁) (h₂ : H₁.IsAdditiveSpanner a₂ H₂) :
    G.IsAdditiveSpanner (a₁ + a₂) H₂ := by
  refine ⟨h₂.1.trans h₁.1, fun u v hreach ↦ ?_⟩
  obtain ⟨hr₁, hd₁⟩ := h₁.2 u v hreach
  obtain ⟨hr₂, hd₂⟩ := h₂.2 u v hr₁
  refine ⟨hr₂, ?_⟩
  linarith

/-- Every graph is an `f`-spanner of itself whenever `d ≤ f d` for all `d : ℕ`. -/
lemma isSpanner_self (G : SimpleGraph V) {f : ℝ → ℝ} (hf : ∀ d : ℕ, (d : ℝ) ≤ f d) :
    G.IsSpanner f G :=
  ⟨le_rfl, fun u v hr ↦ ⟨hr, hf (G.dist u v)⟩⟩

/-- Every graph is an additive `+a`-spanner of itself whenever `0 ≤ a`. -/
lemma isAdditiveSpanner_self (G : SimpleGraph V) {a : ℝ} (ha : 0 ≤ a) :
    G.IsAdditiveSpanner a G :=
  G.isSpanner_self fun d ↦ by linarith

/-- Every subgraph of `G` is a pairwise `f`-spanner for the empty set of pairs. -/
lemma isPairwiseSpanner_empty {G H : SimpleGraph V} {f : ℝ → ℝ} (h : H ≤ G) :
    G.IsPairwiseSpanner ∅ f H :=
  ⟨h, fun _ hp ↦ False.elim hp⟩

/-- The union `H₁ ⊔ H₂` of pairwise `f`-spanners for `P₁` and `P₂` is a pairwise `f`-spanner
for `P₁ ∪ P₂`. -/
lemma isPairwiseSpanner_union {G H₁ H₂ : SimpleGraph V} {P₁ P₂ : Set (V × V)} {f : ℝ → ℝ}
    (h₁ : G.IsPairwiseSpanner P₁ f H₁) (h₂ : G.IsPairwiseSpanner P₂ f H₂) :
    G.IsPairwiseSpanner (P₁ ∪ P₂) f (H₁ ⊔ H₂) := by
  have hle : H₁ ⊔ H₂ ≤ G := sup_le h₁.1 h₂.1
  refine ⟨hle, fun p hp hreach ↦ ?_⟩
  rcases hp with hp₁ | hp₂
  · exact (h₁.mono_graph le_sup_left hle).2 p hp₁ hreach
  · exact (h₂.mono_graph le_sup_right hle).2 p hp₂ hreach

/-- Every distance preserver for `P` is a pairwise identity spanner for `P`. -/
lemma IsDistPreserver.isPairwiseSpanner {G H : SimpleGraph V} {P : Set (V × V)}
    (h : G.IsDistPreserver P H) : G.IsPairwiseSpanner P id H := by
  refine ⟨h.1, fun p hp hr ↦ ?_⟩
  have hed : H.edist p.1 p.2 = G.edist p.1 p.2 := h.2 p hp
  have hrH : H.Reachable p.1 p.2 :=
    edist_ne_top_iff_reachable.mp (hed ▸ edist_ne_top_iff_reachable.mpr hr)
  refine ⟨hrH, ?_⟩
  have hdist : H.dist p.1 p.2 = G.dist p.1 p.2 := by
    simpa only [SimpleGraph.dist] using congrArg ENat.toNat hed
  simp [hdist]

/-- The edge count of a binary supremum `H₁ ⊔ H₂` is at most the sum of the edge counts. -/
theorem card_edgeFinset_sup_le (H₁ H₂ : SimpleGraph V)
    [Fintype H₁.edgeSet] [Fintype H₂.edgeSet] [Fintype (H₁ ⊔ H₂).edgeSet] :
    (H₁ ⊔ H₂).edgeFinset.card ≤ H₁.edgeFinset.card + H₂.edgeFinset.card := by
  classical
  have hsub : (H₁ ⊔ H₂).edgeFinset ⊆ H₁.edgeFinset ∪ H₂.edgeFinset := by
    intro e he
    rw [mem_edgeFinset, edgeSet_sup] at he
    rcases he with h₁ | h₂
    · exact Finset.mem_union_left _ (mem_edgeFinset.mpr h₁)
    · exact Finset.mem_union_right _ (mem_edgeFinset.mpr h₂)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- The edge count of a finite indexed supremum `⨆ i ∈ s, H i` is at most the sum of edge counts
of the summand graphs. -/
theorem card_edgeFinset_biSup_le {ι : Type*} (s : Finset ι) (H : ι → SimpleGraph V)
    [Fintype (⨆ i ∈ s, H i).edgeSet] [∀ i, Fintype (H i).edgeSet] :
    (⨆ i ∈ s, H i).edgeFinset.card ≤ ∑ i ∈ s, (H i).edgeFinset.card := by
  classical
  have hsub : (⨆ i ∈ s, H i).edgeFinset ⊆ s.biUnion fun i ↦ (H i).edgeFinset := by
    intro e he
    rw [mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      simp only [mem_edgeSet, iSup_adj, exists_prop] at he
      obtain ⟨i, hi, huv⟩ := he
      exact Finset.mem_biUnion.mpr ⟨i, hi, mem_edgeFinset.mpr huv⟩
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

end Spanners

/-! ### BFS spanning tree of a metric ball -/

section BfsTree

private lemma exists_bfs_parent {G : SimpleGraph V} {c v : V} {r : ℕ}
    (hv : v ∈ G.metricBall c r) (hne : v ≠ c) :
    ∃ w : V, G.Adj v w ∧ G.edist c w + 1 = G.edist c v ∧ w ∈ G.metricBall c r := by
  have hne_top : G.edist c v ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top r) hv
  obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top hne_top
  cases hrp : p.reverse with
  | nil => exact (hne rfl).elim
  | @cons _ w _ hvw q =>
    have hlen : (q.length : ℕ∞) + 1 = G.edist c v := by
      have h1 : p.reverse.length = q.length + 1 := by simp [hrp]
      have h2 : p.reverse.length = p.length := Walk.length_reverse p
      rw [← hp, ← h2, h1, Nat.cast_add, Nat.cast_one]
    have hcw_le : G.edist c w ≤ q.length := by
      rw [edist_comm]
      exact q.edist_le
    have hcv_le : G.edist c v ≤ G.edist c w + 1 := by
      have h1 : G.edist w v = 1 := edist_eq_one_iff_adj.mpr hvw.symm
      exact h1 ▸ G.edist_triangle
    have heq : G.edist c w + 1 = G.edist c v :=
      le_antisymm (hlen ▸ add_le_add hcw_le le_rfl) hcv_le
    have hw_ball : w ∈ G.metricBall c r :=
      mem_metricBall_iff.mpr (le_trans le_self_add (heq.le.trans hv))
    exact ⟨w, hvw, heq, hw_ball⟩

/-- For every closed metric ball `G.metricBall c r` in a finite graph `G`, there exists a
subgraph `T ≤ G` supported on `G.metricBall c r` that preserves all distances from `c` inside the
ball and has at most `(G.metricBallFinset c r).card - 1` edges. -/
theorem exists_bfsTree_metricBall (G : SimpleGraph V) [Fintype V] (c : V) (r : ℕ) :
    ∃ T : SimpleGraph V,
      T ≤ G ∧
      (∀ u v : V, T.Adj u v → u ∈ G.metricBall c r ∧ v ∈ G.metricBall c r) ∧
      (∀ v ∈ G.metricBall c r, T.edist c v = G.edist c v) ∧
      ∀ [Fintype T.edgeSet], T.edgeFinset.card ≤ (G.metricBallFinset c r).card - 1 := by
  classical
  let parent : V → V := fun v ↦
    if h : v ∈ G.metricBall c r ∧ v ≠ c then
      Classical.choose (exists_bfs_parent h.1 h.2)
    else c
  have hparent_spec : ∀ v : V, (h : v ∈ G.metricBall c r ∧ v ≠ c) →
      G.Adj v (parent v) ∧ G.edist c (parent v) + 1 = G.edist c v ∧
        parent v ∈ G.metricBall c r := by
    intro v h
    dsimp only [parent]
    rw [dite_eq_left_of_eq_true (eq_true h)]
    exact Classical.choose_spec (exists_bfs_parent h.1 h.2)
  let E : Finset (Sym2 V) :=
    ((G.metricBallFinset c r).erase c).image (fun v ↦ s(v, parent v))
  let T : SimpleGraph V := SimpleGraph.fromEdgeSet (E : Set (Sym2 V))
  have hTG : T ≤ G := by
    intro u v huv
    rcases huv with ⟨he, _⟩
    obtain ⟨x, hx, hxeq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
    have hxb : x ∈ G.metricBall c r :=
      mem_metricBall_iff.mpr (mem_metricBallFinset_iff.mp (Finset.mem_of_mem_erase hx))
    have hxne : x ≠ c := Finset.ne_of_mem_erase hx
    have hadj : G.Adj x (parent x) := (hparent_spec x ⟨hxb, hxne⟩).1
    have hmem : s(u, v) ∈ G.edgeSet := hxeq ▸ hadj
    exact hmem
  have hTball : ∀ u v : V, T.Adj u v → u ∈ G.metricBall c r ∧ v ∈ G.metricBall c r := by
    intro u v huv
    rcases huv with ⟨he, _⟩
    obtain ⟨x, hx, hxeq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
    have hxb : x ∈ G.metricBall c r :=
      mem_metricBall_iff.mpr (mem_metricBallFinset_iff.mp (Finset.mem_of_mem_erase hx))
    have hxne : x ≠ c := Finset.ne_of_mem_erase hx
    have hpb : parent x ∈ G.metricBall c r := (hparent_spec x ⟨hxb, hxne⟩).2.2
    rcases Sym2.eq_iff.mp hxeq.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hxb, hpb⟩
    · exact ⟨hpb, hxb⟩
  have hTle : ∀ k : ℕ, k ≤ r → ∀ v : V, G.edist c v = k → T.edist c v ≤ k := by
    intro k
    induction k with
    | zero =>
      intro _ v hv
      have hvc : v = c := (edist_eq_zero_iff.mp hv).symm
      subst hvc
      simp
    | succ k ih =>
      intro hkr v hv
      have hvb : v ∈ G.metricBall c r :=
        mem_metricBall_iff.mpr (hv.le.trans (Nat.cast_le.mpr hkr))
      have hvne : v ≠ c := by
        intro hvc
        subst hvc
        rw [edist_self] at hv
        exact Nat.succ_ne_zero k (Nat.cast_injective hv.symm)
      obtain ⟨hadj, hstep, hpb⟩ := hparent_spec v ⟨hvb, hvne⟩
      have hp_edist : G.edist c (parent v) = k := by
        have hne_top : G.edist c (parent v) ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top r) hpb
        obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne_top
        have h1 : ((m + 1 : ℕ) : ℕ∞) = ((k + 1 : ℕ) : ℕ∞) := by
          rw [Nat.cast_add, Nat.cast_one, hm, hstep, hv]
        have hmk : m = k := Nat.succ.inj (Nat.cast_injective h1)
        rw [← hm, hmk]
      have hTadj : T.Adj (parent v) v := by
        refine ⟨?_, hadj.ne.symm⟩
        change s(parent v, v) ∈ (E : Set (Sym2 V))
        rw [Finset.mem_coe]
        refine Finset.mem_image.mpr ⟨v, Finset.mem_erase.mpr
          ⟨hvne, mem_metricBallFinset_iff.mpr hvb⟩, Sym2.eq_swap⟩
      have hTstep : T.edist (parent v) v = 1 := edist_eq_one_iff_adj.mpr hTadj
      calc T.edist c v ≤ T.edist c (parent v) + T.edist (parent v) v := T.edist_triangle
        _ ≤ (k : ℕ∞) + 1 := add_le_add (ih (Nat.le_of_succ_le hkr) (parent v) hp_edist) hTstep.le
        _ = ((k + 1 : ℕ) : ℕ∞) := by rw [Nat.cast_add, Nat.cast_one]
  refine ⟨T, hTG, hTball, ?_, ?_⟩
  · intro v hv
    refine le_antisymm ?_ (edist_anti hTG)
    have hne_top : G.edist c v ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top r) hv
    have hreach : G.Reachable c v := reachable_of_edist_ne_top hne_top
    have hdist_le : G.dist c v ≤ r := by
      have hcoe : (G.dist c v : ℕ∞) ≤ r := hreach.coe_dist_eq_edist.le.trans hv
      exact Nat.cast_le.mp hcoe
    rw [← hreach.coe_dist_eq_edist]
    exact hTle (G.dist c v) hdist_le v hreach.coe_dist_eq_edist.symm
  · intro _
    have hsub : T.edgeFinset ⊆ E := by
      intro e he
      rw [mem_edgeFinset, edgeSet_fromEdgeSet] at he
      exact Finset.mem_coe.mp he.1
    calc T.edgeFinset.card ≤ E.card := Finset.card_le_card hsub
      _ ≤ ((G.metricBallFinset c r).erase c).card := Finset.card_image_le
      _ = (G.metricBallFinset c r).card - 1 :=
        Finset.card_erase_of_mem (G.self_mem_metricBallFinset c r)

end BfsTree

/-! ### Bottleneck layer lemma -/

section Bottleneck

/-- Natural-number bottleneck layer lemma: in any annulus of radii `r₁ < r₂ < r` around `c`,
some radius `d ∈ (r₁, r₂]` has double-layer boundary
`metricSphereFinset c d ∪ metricSphereFinset c (d + 1)` of size at most
`2 * (G.metricBallFinset c r).card / (r₂ - r₁)` (written in cleared-denominator form). -/
theorem exists_bottleneck_radius_nat (G : SimpleGraph V) [Fintype V] [DecidableEq V] (c : V)
    {r₁ r₂ r : ℕ} (hr₁₂ : r₁ < r₂) (hr₂r : r₂ < r) :
    ∃ d : ℕ, r₁ < d ∧ d ≤ r₂ ∧
      (r₂ - r₁) * (G.metricSphereFinset c d ∪ G.metricSphereFinset c (d + 1)).card ≤
        2 * (G.metricBallFinset c r).card := by
  let I : Finset ℕ := Finset.Ioc r₁ r₂
  have hI_nonempty : I.Nonempty := ⟨r₂, Finset.mem_Ioc.mpr ⟨hr₁₂, le_rfl⟩⟩
  have hI_card : I.card = r₂ - r₁ := Nat.card_Ioc r₁ r₂
  have hsum_single : ∀ shift : ℕ, shift ≤ 1 →
      ∑ d ∈ I, (G.metricSphereFinset c (d + shift)).card ≤ (G.metricBallFinset c r).card := by
    intro shift hshift
    have hdisj : Set.PairwiseDisjoint (I : Set ℕ) (fun d ↦ G.metricSphereFinset c (d + shift)) := by
      intro a _ b _ hab
      exact G.disjoint_metricSphereFinset (by omega)
    rw [← Finset.card_biUnion hdisj]
    refine Finset.card_le_card (Finset.biUnion_subset.mpr fun d hd ↦ ?_)
    have hd_le : d + shift ≤ r := by
      have := (Finset.mem_Ioc.mp hd).2
      omega
    exact (G.metricSphereFinset_subset_metricBallFinset c (d + shift)).trans
      (G.metricBallFinset_mono hd_le)
  have hsum_pair :
      ∑ d ∈ I, (G.metricSphereFinset c d ∪ G.metricSphereFinset c (d + 1)).card ≤
        2 * (G.metricBallFinset c r).card := by
    calc ∑ d ∈ I, (G.metricSphereFinset c d ∪ G.metricSphereFinset c (d + 1)).card
        ≤ ∑ d ∈ I, ((G.metricSphereFinset c d).card +
            (G.metricSphereFinset c (d + 1)).card) :=
          Finset.sum_le_sum fun d _ ↦ Finset.card_union_le _ _
      _ = (∑ d ∈ I, (G.metricSphereFinset c (d + 0)).card) +
            (∑ d ∈ I, (G.metricSphereFinset c (d + 1)).card) := by
          simp [Finset.sum_add_distrib]
      _ ≤ (G.metricBallFinset c r).card + (G.metricBallFinset c r).card :=
          Nat.add_le_add (hsum_single 0 (by omega)) (hsum_single 1 (by omega))
      _ = 2 * (G.metricBallFinset c r).card := (Nat.two_mul _).symm
  obtain ⟨d, hdI, hmin⟩ :=
    I.exists_min_image (fun d ↦ (G.metricSphereFinset c d ∪ G.metricSphereFinset c (d + 1)).card)
      hI_nonempty
  have hd_bounds := Finset.mem_Ioc.mp hdI
  refine ⟨d, hd_bounds.1, hd_bounds.2, ?_⟩
  calc (r₂ - r₁) * (G.metricSphereFinset c d ∪ G.metricSphereFinset c (d + 1)).card
      = ∑ _k ∈ I, (G.metricSphereFinset c d ∪ G.metricSphereFinset c (d + 1)).card := by
        rw [Finset.sum_const, smul_eq_mul, hI_card]
    _ ≤ ∑ k ∈ I, (G.metricSphereFinset c k ∪ G.metricSphereFinset c (k + 1)).card :=
        Finset.sum_le_sum fun k hk ↦ hmin k hk
    _ ≤ 2 * (G.metricBallFinset c r).card := hsum_pair

/-- Real-valued bottleneck layer lemma: in any annulus of radii `r₁ < r₂ < r` around `c`,
some radius `d ∈ (r₁, r₂]` has double-layer boundary
`metricSphereFinset c d ∪ metricSphereFinset c (d + 1)` of size at most
`2 * (G.metricBallFinset c r).card / (r₂ - r₁)`. -/
theorem exists_bottleneck_radius (G : SimpleGraph V) [Fintype V] [DecidableEq V] (c : V)
    {r₁ r₂ r : ℕ} (hr₁₂ : r₁ < r₂) (hr₂r : r₂ < r) :
    ∃ d : ℕ, r₁ < d ∧ d ≤ r₂ ∧
      ((G.metricSphereFinset c d ∪ G.metricSphereFinset c (d + 1)).card : ℝ) ≤
        2 * (G.metricBallFinset c r).card / ((r₂ : ℝ) - r₁) := by
  obtain ⟨d, hd₁, hd₂, hnat⟩ := G.exists_bottleneck_radius_nat c hr₁₂ hr₂r
  refine ⟨d, hd₁, hd₂, ?_⟩
  have hpos : (0 : ℝ) < (r₂ : ℝ) - r₁ := sub_pos.mpr (Nat.cast_lt.mpr hr₁₂)
  rw [le_div_iff₀ hpos]
  have hcast : ((r₂ - r₁ : ℕ) : ℝ) = (r₂ : ℝ) - r₁ := Nat.cast_sub hr₁₂.le
  have hreal : (((r₂ - r₁) *
      (G.metricSphereFinset c d ∪ G.metricSphereFinset c (d + 1)).card : ℕ) : ℝ) ≤
      ((2 * (G.metricBallFinset c r).card : ℕ) : ℝ) := Nat.cast_le.mpr hnat
  push_cast at hreal
  rw [hcast] at hreal
  linarith

end Bottleneck

/-! ### Deterministic greedy hitting set lemma -/

section HittingSet

private lemma exists_greedy_hitting_step [Fintype V] [DecidableEq V]
    {ℱ : Finset (Finset V)} {L : ℝ}
    (hcard : ∀ A ∈ ℱ, L ≤ A.card) (hV : 0 < Fintype.card V) :
    ∀ k : ℕ, ∃ (S : Finset V) (ℱ' : Finset (Finset V)),
      ℱ' ⊆ ℱ ∧
      (∀ A ∈ ℱ, A ∉ ℱ' → (S ∩ A).Nonempty) ∧
      S.card ≤ k ∧
      (ℱ'.card : ℝ) ≤ (ℱ.card : ℝ) * Real.exp (-(k : ℝ) * L / Fintype.card V) := by
  intro k
  induction k with
  | zero =>
    refine ⟨∅, ℱ, Finset.Subset.rfl, fun _ hA hnot ↦ False.elim (hnot hA), by simp, ?_⟩
    simp
  | succ k ih =>
    obtain ⟨S, ℱ', hsub, hhit, hScard, hFcard⟩ := ih
    by_cases hne : ℱ'.Nonempty
    · have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hV
      have huniv_ne : (Finset.univ : Finset V).Nonempty := Fintype.card_pos_iff.mp hV |>
        fun ⟨v⟩ ↦ ⟨v, Finset.mem_univ v⟩
      let deg : V → ℕ := fun v ↦ (ℱ'.filter (fun A ↦ v ∈ A)).card
      have hdouble : ∑ v : V, deg v = ∑ A ∈ ℱ', A.card := by
        calc ∑ v : V, deg v
            = ∑ v : V, ∑ A ∈ ℱ', if v ∈ A then 1 else 0 := by
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              simp only [deg, Finset.card_filter]
          _ = ∑ A ∈ ℱ', ∑ v : V, if v ∈ A then 1 else 0 := Finset.sum_comm
          _ = ∑ A ∈ ℱ', A.card := by
              refine Finset.sum_congr rfl fun A _ ↦ ?_
              simp
      obtain ⟨v₀, _, hv₀_max⟩ := Finset.exists_max_image Finset.univ deg huniv_ne
      have hmax_bound : (ℱ'.card : ℝ) * L ≤ (Fintype.card V : ℝ) * (deg v₀ : ℝ) := by
        have h1 : (ℱ'.card : ℝ) * L ≤ ∑ A ∈ ℱ', (A.card : ℝ) := by
          calc (ℱ'.card : ℝ) * L = ∑ _A ∈ ℱ', L := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ A ∈ ℱ', (A.card : ℝ) := Finset.sum_le_sum fun A hA ↦ hcard A (hsub hA)
        have h2 : ∑ A ∈ ℱ', (A.card : ℝ) = ∑ v : V, (deg v : ℝ) := by
          exact_mod_cast hdouble.symm
        have h3 : ∑ v : V, (deg v : ℝ) ≤ (Fintype.card V : ℝ) * (deg v₀ : ℝ) := by
          calc ∑ v : V, (deg v : ℝ)
              ≤ ∑ _v : V, (deg v₀ : ℝ) :=
                Finset.sum_le_sum fun v _ ↦ Nat.cast_le.mpr (hv₀_max v (Finset.mem_univ v))
            _ = (Fintype.card V : ℝ) * (deg v₀ : ℝ) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        linarith
      let S' : Finset V := insert v₀ S
      let ℱ'' : Finset (Finset V) := ℱ'.filter (fun A ↦ v₀ ∉ A)
      refine ⟨S', ℱ'', (Finset.filter_subset _ _).trans hsub, ?_, ?_, ?_⟩
      · intro A hA hnot
        by_cases hA' : A ∈ ℱ'
        · have hv₀A : v₀ ∈ A := by
            by_contra hv₀not
            exact hnot (Finset.mem_filter.mpr ⟨hA', hv₀not⟩)
          exact ⟨v₀, Finset.mem_inter.mpr ⟨Finset.mem_insert_self v₀ S, hv₀A⟩⟩
        · obtain ⟨x, hx⟩ := hhit A hA hA'
          exact ⟨x, Finset.mem_inter.mpr
            ⟨Finset.mem_insert_of_mem (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩⟩
      · exact (Finset.card_insert_le v₀ S).trans (Nat.add_le_add_right hScard 1)
      · have hsplit : (ℱ''.card : ℝ) + (deg v₀ : ℝ) = (ℱ'.card : ℝ) := by
          have hnat : ℱ''.card + deg v₀ = ℱ'.card := by
            simp only [ℱ'', deg, Finset.card_filter, ← Finset.sum_add_distrib]
            calc ∑ A ∈ ℱ', ((if v₀ ∉ A then 1 else 0) + (if v₀ ∈ A then 1 else 0))
                = ∑ _A ∈ ℱ', 1 := Finset.sum_congr rfl fun A _ ↦ by
                  by_cases h : v₀ ∈ A <;> simp [h]
              _ = ℱ'.card := by simp
          exact_mod_cast hnat
        have hdeg_ge : (ℱ'.card : ℝ) * (L / Fintype.card V) ≤ (deg v₀ : ℝ) := by
          rw [mul_div_assoc', div_le_iff₀ hVpos]
          linarith
        have hrem_le : (ℱ''.card : ℝ) ≤ (ℱ'.card : ℝ) * (1 - L / Fintype.card V) := by
          linarith
        have hexp_step : 1 - L / Fintype.card V ≤ Real.exp (-(L / Fintype.card V)) := by
          have h := Real.add_one_le_exp (-(L / Fintype.card V))
          linarith
        have hstep_mul : (ℱ''.card : ℝ) ≤ (ℱ'.card : ℝ) * Real.exp (-(L / Fintype.card V)) :=
          hrem_le.trans (mul_le_mul_of_nonneg_left hexp_step (Nat.cast_nonneg _))
        have hcomb :
            ((ℱ.card : ℝ) * Real.exp (-(k : ℝ) * L / Fintype.card V)) *
              Real.exp (-(L / Fintype.card V)) =
            (ℱ.card : ℝ) * Real.exp (-((k + 1 : ℕ) : ℝ) * L / Fintype.card V) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          push_cast
          ring
        calc (ℱ''.card : ℝ)
            ≤ (ℱ'.card : ℝ) * Real.exp (-(L / Fintype.card V)) := hstep_mul
          _ ≤ ((ℱ.card : ℝ) * Real.exp (-(k : ℝ) * L / Fintype.card V)) *
                Real.exp (-(L / Fintype.card V)) :=
              mul_le_mul_of_nonneg_right hFcard (Real.exp_nonneg _)
          _ = (ℱ.card : ℝ) * Real.exp (-((k + 1 : ℕ) : ℝ) * L / Fintype.card V) := hcomb
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      refine ⟨S, ∅, Finset.empty_subset _, hhit, hScard.trans (Nat.le_succ k), ?_⟩
      simp only [Finset.card_empty, Nat.cast_zero]
      positivity

/-- Deterministic greedy hitting set lemma: for any finite nonempty family `ℱ` of subsets of a
finite ground set `V` where every `A ∈ ℱ` has size at least `L > 0`, there exists a hitting set
`S : Finset V` intersecting every `A ∈ ℱ` of cardinality at most
`⌊(Fintype.card V : ℝ) / L * Real.log ℱ.card⌋₊ + 1`. -/
theorem exists_hitting_set_card_le [Fintype V] [DecidableEq V]
    (ℱ : Finset (Finset V)) (hℱ : ℱ.Nonempty) {L : ℝ} (hL : 0 < L)
    (hcard : ∀ A ∈ ℱ, L ≤ A.card) :
    ∃ S : Finset V,
      (∀ A ∈ ℱ, (S ∩ A).Nonempty) ∧
      S.card ≤ Nat.floor ((Fintype.card V : ℝ) / L * Real.log (ℱ.card : ℝ)) + 1 := by
  have hFpos : (0 : ℝ) < (ℱ.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hℱ)
  obtain ⟨A₀, hA₀⟩ := hℱ
  have hA₀_pos : 0 < A₀.card := by
    have : (0 : ℝ) < (A₀.card : ℝ) := lt_of_lt_of_le hL (hcard A₀ hA₀)
    exact_mod_cast this
  obtain ⟨v₀, _⟩ := Finset.card_pos.mp hA₀_pos
  have hV : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hV
  let k : ℕ := Nat.floor ((Fintype.card V : ℝ) / L * Real.log (ℱ.card : ℝ)) + 1
  obtain ⟨S, ℱ', _, hhit, hScard, hFcard⟩ :=
    exists_greedy_hitting_step hcard hV k
  have hk_gt : (Fintype.card V : ℝ) / L * Real.log (ℱ.card : ℝ) < (k : ℝ) := by
    have := Nat.lt_floor_add_one ((Fintype.card V : ℝ) / L * Real.log (ℱ.card : ℝ))
    simpa only [k, Nat.cast_add, Nat.cast_one] using this
  have hlog_lt : Real.log (ℱ.card : ℝ) < (k : ℝ) * L / Fintype.card V := by
    have hmul : (L / Fintype.card V) * ((Fintype.card V : ℝ) / L * Real.log (ℱ.card : ℝ)) <
        (L / Fintype.card V) * (k : ℝ) :=
      mul_lt_mul_of_pos_left hk_gt (div_pos hL hVpos)
    have hlhs : (L / Fintype.card V) * ((Fintype.card V : ℝ) / L * Real.log (ℱ.card : ℝ)) =
        Real.log (ℱ.card : ℝ) := by
      field_simp
    have hrhs : (L / Fintype.card V) * (k : ℝ) = (k : ℝ) * L / Fintype.card V := by ring
    linarith
  have hexp_lt : Real.exp (-(k : ℝ) * L / Fintype.card V) < (ℱ.card : ℝ)⁻¹ := by
    have hneg : -(k : ℝ) * L / Fintype.card V < -Real.log (ℱ.card : ℝ) := by
      rw [neg_mul, neg_div]
      linarith
    calc Real.exp (-(k : ℝ) * L / Fintype.card V)
        < Real.exp (-Real.log (ℱ.card : ℝ)) := Real.exp_lt_exp.mpr hneg
      _ = (Real.exp (Real.log (ℱ.card : ℝ)))⁻¹ := Real.exp_neg _
      _ = (ℱ.card : ℝ)⁻¹ := by rw [Real.exp_log hFpos]
  have hF'_lt_one : (ℱ'.card : ℝ) < 1 := by
    calc (ℱ'.card : ℝ)
        ≤ (ℱ.card : ℝ) * Real.exp (-(k : ℝ) * L / Fintype.card V) := hFcard
      _ < (ℱ.card : ℝ) * (ℱ.card : ℝ)⁻¹ := mul_lt_mul_of_pos_left hexp_lt hFpos
      _ = 1 := mul_inv_cancel₀ hFpos.ne'
  have hF'_zero : ℱ'.card = 0 := by
    have : ℱ'.card < 1 := by exact_mod_cast hF'_lt_one
    omega
  have hF'_empty : ℱ' = ∅ := Finset.card_eq_zero.mp hF'_zero
  refine ⟨S, fun A hA ↦ hhit A hA (by simp [hF'_empty]), hScard⟩

end HittingSet

/-! ### Non-vacuity `[Nontrivial]` witnesses -/

section Witnesses

private lemma pathGraph3_le_top : pathGraph 3 ≤ (⊤ : SimpleGraph (Fin 3)) :=
  fun _ _ h ↦ h.ne

private lemma pathGraph3_adj_01 : (pathGraph 3).Adj 0 1 := by
  simp [pathGraph_adj]

private lemma pathGraph3_adj_12 : (pathGraph 3).Adj 1 2 := by
  simp [pathGraph_adj]

private lemma pathGraph3_not_adj_02 : ¬ (pathGraph 3).Adj 0 2 := by
  simp [pathGraph_adj]

private lemma pathGraph3_edist_02 : (pathGraph 3).edist 0 2 = 2 := by
  refine edist_eq_two_iff.mpr ⟨by decide, pathGraph3_not_adj_02, ⟨1, ?_⟩⟩
  exact ⟨pathGraph3_adj_01, pathGraph3_adj_12.symm⟩

private lemma pathGraph3_dist_02 : (pathGraph 3).dist 0 2 = 2 := by
  simp [SimpleGraph.dist, pathGraph3_edist_02]

private lemma pathGraph3_reachable (u v : Fin 3) : (pathGraph 3).Reachable u v := by
  have h01 : (pathGraph 3).Reachable 0 1 := pathGraph3_adj_01.reachable
  have h12 : (pathGraph 3).Reachable 1 2 := pathGraph3_adj_12.reachable
  have h02 : (pathGraph 3).Reachable 0 2 := h01.trans h12
  fin_cases u <;> fin_cases v
  · exact Reachable.refl _
  · exact h01
  · exact h02
  · exact h01.symm
  · exact Reachable.refl _
  · exact h12
  · exact h02.symm
  · exact h12.symm
  · exact Reachable.refl _

private lemma pathGraph3_ne_top : pathGraph 3 ≠ (⊤ : SimpleGraph (Fin 3)) := by
  intro heq
  have h02 : (⊤ : SimpleGraph (Fin 3)).Adj 0 2 := by decide
  rw [← heq] at h02
  exact pathGraph3_not_adj_02 h02

private lemma top3_reachable_02 : (⊤ : SimpleGraph (Fin 3)).Reachable 0 2 :=
  (show (⊤ : SimpleGraph (Fin 3)).Adj 0 2 by decide).reachable

private lemma pathGraph3_dist_le_two (u v : Fin 3) : (pathGraph 3).dist u v ≤ 2 := by
  have h1 : ∀ {a b : Fin 3}, (pathGraph 3).Adj a b → (pathGraph 3).dist a b ≤ 2 := fun h ↦ by
    rw [dist_eq_one_iff_adj.mpr h]; omega
  fin_cases u <;> fin_cases v
  · simp
  · exact h1 pathGraph3_adj_01
  · exact pathGraph3_dist_02.le
  · exact h1 pathGraph3_adj_01.symm
  · simp
  · exact h1 pathGraph3_adj_12
  · rw [dist_comm]; exact pathGraph3_dist_02.le
  · exact h1 pathGraph3_adj_12.symm
  · simp

private lemma pathGraph3_dist_le_top_plus_one (u v : Fin 3) :
    ((pathGraph 3).dist u v : ℝ) ≤ ((⊤ : SimpleGraph (Fin 3)).dist u v : ℝ) + 1 := by
  by_cases huv : u = v
  · subst huv; simp
  · have htop : ((⊤ : SimpleGraph (Fin 3)).dist u v : ℝ) = 1 := by simp [dist_top_of_ne huv]
    have hp : ((pathGraph 3).dist u v : ℝ) ≤ 2 := by exact_mod_cast pathGraph3_dist_le_two u v
    linarith

private lemma pathGraph3_dist_le_two_mul_top (u v : Fin 3) :
    ((pathGraph 3).dist u v : ℝ) ≤ 2 * ((⊤ : SimpleGraph (Fin 3)).dist u v : ℝ) := by
  by_cases huv : u = v
  · subst huv; simp
  · have htop : ((⊤ : SimpleGraph (Fin 3)).dist u v : ℝ) = 1 := by simp [dist_top_of_ne huv]
    have hp : ((pathGraph 3).dist u v : ℝ) ≤ 2 := by exact_mod_cast pathGraph3_dist_le_two u v
    linarith

/-- Positive nontrivial witness for `IsAdditiveSpanner` and `IsSpanner`: `pathGraph 3` is a
`+1`-additive spanner of `K₃`. -/
theorem exists_nontrivial_isAdditiveSpanner_witness :
    ∃ (G H : SimpleGraph (Fin 3)), G.IsAdditiveSpanner 1 H ∧ H ≠ G :=
  ⟨⊤, pathGraph 3,
    ⟨pathGraph3_le_top, fun u v _ ↦
      ⟨pathGraph3_reachable u v, pathGraph3_dist_le_top_plus_one u v⟩⟩,
    pathGraph3_ne_top⟩

/-- Negative nontrivial witness for `IsAdditiveSpanner` and `IsSpanner`: `pathGraph 3` is a
connected subgraph of `K₃` that is not a `+0`-additive spanner. -/
theorem exists_nontrivial_not_isAdditiveSpanner_witness :
    ∃ (G H : SimpleGraph (Fin 3)), H ≤ G ∧ ¬ G.IsAdditiveSpanner 0 H := by
  refine ⟨⊤, pathGraph 3, pathGraph3_le_top, fun h ↦ ?_⟩
  have hle := (h.2 0 2 top3_reachable_02).2
  have htop : (⊤ : SimpleGraph (Fin 3)).dist 0 2 = 1 := dist_top_of_ne (by decide)
  rw [pathGraph3_dist_02, htop] at hle
  norm_num at hle

/-- Positive nontrivial witness for `IsMultSpanner`: `pathGraph 3` is a `2`-multiplicative spanner
of `K₃`. -/
theorem exists_nontrivial_isMultSpanner_witness :
    ∃ (G H : SimpleGraph (Fin 3)), G.IsMultSpanner 2 H ∧ H ≠ G :=
  ⟨⊤, pathGraph 3,
    ⟨pathGraph3_le_top, fun u v _ ↦
      ⟨pathGraph3_reachable u v, pathGraph3_dist_le_two_mul_top u v⟩⟩,
    pathGraph3_ne_top⟩

/-- Negative nontrivial witness for `IsMultSpanner`: `pathGraph 3` is a subgraph of `K₃` that is
not a `1`-multiplicative spanner. -/
theorem exists_nontrivial_not_isMultSpanner_witness :
    ∃ (G H : SimpleGraph (Fin 3)), H ≤ G ∧ ¬ G.IsMultSpanner 1 H := by
  refine ⟨⊤, pathGraph 3, pathGraph3_le_top, fun h ↦ ?_⟩
  have hle := (h.2 0 2 top3_reachable_02).2
  have htop : (⊤ : SimpleGraph (Fin 3)).dist 0 2 = 1 := dist_top_of_ne (by decide)
  rw [pathGraph3_dist_02, htop] at hle
  norm_num at hle

/-- Positive nontrivial witness for `IsDistPreserver` and `IsPairwiseSpanner`: `pathGraph 3`
preserves exact distances of `K₃` on `{(0, 1), (1, 2)}`. -/
theorem exists_nontrivial_isDistPreserver_witness :
    ∃ (G H : SimpleGraph (Fin 3)) (P : Set (Fin 3 × Fin 3)),
      P.Nonempty ∧ G.IsDistPreserver P H ∧ H ≠ G := by
  refine ⟨⊤, pathGraph 3, {(0, 1), (1, 2)}, ⟨(0, 1), Or.inl rfl⟩,
    ⟨pathGraph3_le_top, fun p hp ↦ ?_⟩, pathGraph3_ne_top⟩
  rcases hp with rfl | rfl
  · rw [edist_eq_one_iff_adj.mpr pathGraph3_adj_01, edist_top_of_ne (by decide)]
  · rw [edist_eq_one_iff_adj.mpr pathGraph3_adj_12, edist_top_of_ne (by decide)]

/-- Negative nontrivial witness for `IsDistPreserver` and `IsPairwiseSpanner`: `pathGraph 3` is
not a distance preserver (nor an identity pairwise spanner) of `K₃` on `{(0, 2)}`. -/
theorem exists_nontrivial_not_isDistPreserver_witness :
    ∃ (G H : SimpleGraph (Fin 3)) (P : Set (Fin 3 × Fin 3)),
      H ≤ G ∧ ¬ G.IsDistPreserver P H ∧ ¬ G.IsPairwiseSpanner P id H := by
  refine ⟨⊤, pathGraph 3, {(0, 2)}, pathGraph3_le_top, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hed := h.2 (0, 2) rfl
    rw [pathGraph3_edist_02, edist_top_of_ne (by decide)] at hed
    exact absurd hed (by decide)
  · have hle := (h.2 (0, 2) rfl top3_reachable_02).2
    have htop : (⊤ : SimpleGraph (Fin 3)).dist 0 2 = 1 := dist_top_of_ne (by decide)
    simp only [id_eq, pathGraph3_dist_02, htop] at hle
    norm_num at hle

/-- Positive nontrivial witness for `IsSubsetSpanner`: `pathGraph 3` is an identity subset spanner
of `K₃` on `{0, 1}`. -/
theorem exists_nontrivial_isSubsetSpanner_witness :
    ∃ (G H : SimpleGraph (Fin 3)) (U : Set (Fin 3)),
      U.Nontrivial ∧ G.IsSubsetSpanner U id H ∧ H ≠ G := by
  refine ⟨⊤, pathGraph 3, {0, 1}, ⟨0, Or.inl rfl, 1, Or.inr rfl, by decide⟩,
    isSubsetSpanner_iff.mpr ⟨pathGraph3_le_top, fun u hu v hv _ ↦
      ⟨pathGraph3_reachable u v, ?_⟩⟩, pathGraph3_ne_top⟩
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · simp
  · simp [dist_eq_one_iff_adj.mpr pathGraph3_adj_01, dist_top_of_ne (by decide : (0 : Fin 3) ≠ 1)]
  · simp [dist_eq_one_iff_adj.mpr pathGraph3_adj_01.symm,
      dist_top_of_ne (by decide : (1 : Fin 3) ≠ 0)]
  · simp

/-- Negative nontrivial witness for `IsSubsetSpanner`: `pathGraph 3` is not an identity subset
spanner of `K₃` on `{0, 2}`. -/
theorem exists_nontrivial_not_isSubsetSpanner_witness :
    ∃ (G H : SimpleGraph (Fin 3)) (U : Set (Fin 3)),
      H ≤ G ∧ ¬ G.IsSubsetSpanner U id H := by
  refine ⟨⊤, pathGraph 3, {0, 2}, pathGraph3_le_top, fun h ↦ ?_⟩
  have hle := ((isSubsetSpanner_iff.mp h).2 0 (Or.inl rfl) 2 (Or.inr rfl) top3_reachable_02).2
  have htop : (⊤ : SimpleGraph (Fin 3)).dist 0 2 = 1 := dist_top_of_ne (by decide)
  simp only [id_eq, pathGraph3_dist_02, htop] at hle
  norm_num at hle

end Witnesses

end SimpleGraph
