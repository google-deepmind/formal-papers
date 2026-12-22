/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.SubtreeHull
public import PaperLib.Combinatorics.SpectralGraph.BoxProduct
public import PaperLib.Combinatorics.WeightedGraph.Metric
public import PaperLib.GroupTheory.GeometricGroupTheory.MilnorSchwarz
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Star

import PaperLib.Combinatorics.SimpleGraph.GraphBurning

/-!
# Cartesian Product Graph Metrics, Subtree Retractions, and Two-Sweep Tree Diameter

This module develops three interconnected metric topics on simple graphs and trees:

1. **Exact metric, diameter, and $\ell_1$-isometry of Cartesian (box) products
   (`SimpleGraph.piBoxProd`)**:
   - Coordinate-additive extended distance `SimpleGraph.edist_piBoxProd`, reachability
     characterization `SimpleGraph.reachable_piBoxProd_iff`, and finite graph distance
     `SimpleGraph.dist_piBoxProd_of_reachable` / `SimpleGraph.dist_piBoxProd`.
   - Exact extended and finite diameter formulas `SimpleGraph.ediam_piBoxProd`,
     `SimpleGraph.diam_piBoxProd`, `SimpleGraph.diam_piBoxProd_of_connected`, and their
     specializations to $d$-fold box powers `SimpleGraph.ediam_boxPower` and
     `SimpleGraph.diam_boxPower`.
   - Exact isometry `SimpleGraph.piBoxProdWithGraphDistIsoPiLpOne` identifying
     `(piBoxProd G).WithGraphDist` with the $\ell_1$-product
     `PiLp 1 (fun i ↦ (G i).WithGraphDist)`.
   - Weighted Cartesian product edge weights `SimpleGraph.piBoxProdWeight`, positivity
     `SimpleGraph.isPosEdgeWeight_piBoxProd`, local finiteness
     `SimpleGraph.instLocallyFinitePiBoxProd`, exact weighted distance additivity
     `SimpleGraph.weightedDist_piBoxProd`, and the weighted $\ell_1$-isometry
     `SimpleGraph.weightedMetricPiBoxProdIsoPiLpOne`.
   - Exact diameters and distances of path graphs `SimpleGraph.ediam_pathGraph`,
     `SimpleGraph.diam_pathGraph` and star graphs `SimpleGraph.edist_starGraph`,
     `SimpleGraph.dist_starGraph`, `SimpleGraph.ediam_starGraph_eq_two`,
     `SimpleGraph.diam_starGraph_eq_two`.
2. **Nearest-point subtree retraction on arbitrary trees**:
   - Isometric embedding of subtrees `SimpleGraph.Subgraph.IsSubtree.dist_coe` and
     `SimpleGraph.Subgraph.IsSubtree.edist_coe`.
   - Existence and uniqueness of the geodesic nearest point
     `SimpleGraph.IsTree.existsUnique_nearestSubtreeVertex` and retraction
     `SimpleGraph.IsTree.nearestSubtreeVertex` with full specification, idempotence,
     edge-contraction `SimpleGraph.IsTree.nearestSubtreeVertex_eq_or_adj_of_adj`, and
     $1$-Lipschitz property `SimpleGraph.IsTree.dist_nearestSubtreeVertex_le`.
3. **Tree four-point condition, abstract two-sweep diameter, and concrete witnesses**:
   - Combinatorial $0$-hyperbolic four-point inequality `SimpleGraph.IsTree.dist_add_dist_le_max`
     and abstract two-sweep diameter theorem
     `SimpleGraph.IsTree.twoSweep_dist_eq_diam_of_ediam_ne_top` /
     `SimpleGraph.IsTree.twoSweep_dist_eq_diam`.
   - Concrete diameter witnesses for `pathGraph 4` and the $3 \times 4$ grid `piBoxProd` of
     `pathGraph 3` and `pathGraph 4` (with linear-time computable adjacency-list BFS and
     two-sweep tree diameter in `PaperLib.Combinatorics.SimpleGraph.TwoSweepDiam`).

## Main declarations

- `SimpleGraph.reachable_piBoxProd_iff`, `SimpleGraph.edist_piBoxProd`,
  `SimpleGraph.dist_piBoxProd_of_reachable`, `SimpleGraph.dist_piBoxProd`,
  `SimpleGraph.ediam_piBoxProd`, `SimpleGraph.diam_piBoxProd`,
  `SimpleGraph.diam_piBoxProd_of_connected`, `SimpleGraph.ediam_boxPower`,
  `SimpleGraph.diam_boxPower`, `SimpleGraph.diam_boxPower_of_connected`
- `SimpleGraph.instFactConnectedPiBoxProd`, `SimpleGraph.piBoxProdWithGraphDistIsoPiLpOne`,
  `SimpleGraph.piBoxProdWeight`, `SimpleGraph.isPosEdgeWeight_piBoxProd`,
  `SimpleGraph.instLocallyFinitePiBoxProd`, `SimpleGraph.weightedDist_piBoxProd`,
  `SimpleGraph.weightedMetricPiBoxProdIsoPiLpOne`
- `SimpleGraph.ediam_pathGraph`, `SimpleGraph.diam_pathGraph`, `SimpleGraph.edist_starGraph`,
  `SimpleGraph.dist_starGraph`, `SimpleGraph.ediam_starGraph_eq_two`,
  `SimpleGraph.diam_starGraph_eq_two`, `SimpleGraph.diam_starGraph_fin_two`,
  `SimpleGraph.diam_starGraph_fin`
- `SimpleGraph.Subgraph.IsSubtree.dist_coe`, `SimpleGraph.Subgraph.IsSubtree.edist_coe`,
  `SimpleGraph.IsTree.existsUnique_nearestSubtreeVertex`,
  `SimpleGraph.IsTree.nearestSubtreeVertex`, `SimpleGraph.IsTree.nearestSubtreeVertex_spec`,
  `SimpleGraph.IsTree.nearestSubtreeVertex_eq_iff`,
  `SimpleGraph.IsTree.nearestSubtreeVertex_coe`,
  `SimpleGraph.IsTree.nearestSubtreeVertex_of_mem`,
  `SimpleGraph.IsTree.nearestSubtreeVertex_eq_or_adj_of_adj`,
  `SimpleGraph.IsTree.dist_nearestSubtreeVertex_le`
- `SimpleGraph.IsTree.dist_add_dist_le_max`,
  `SimpleGraph.IsTree.twoSweep_dist_eq_diam_of_ediam_ne_top`,
  `SimpleGraph.IsTree.twoSweep_dist_eq_diam`
- `SimpleGraph.diam_pathGraph_four`, `SimpleGraph.diam_piBoxProd_pathGraph_three_four`

## References

* Sandi Klavžar, Balázs Patkós, Gregor Rus, Ismael G. Yero, *On general position sets in
  Cartesian products*, arXiv:1907.04535 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Cartesian Product Metrics, Diameters, and $\ell_1$-Isometries -/

section BoxProductMetric

variable {ι : Type*} {V : ι → Type*}

/-- Edge weight function on `SimpleGraph.piBoxProd G` induced by coordinate edge weights `w`:
evaluates `w i (x i) (y i)` when `x` and `y` differ in a unique coordinate `i`, and `0`
otherwise. -/
noncomputable def piBoxProdWeight (w : ∀ i, V i → V i → ℝ) (x y : ∀ i, V i) : ℝ :=
  let _ := Classical.dec (∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j)
  if h : ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j then
    w h.choose (x h.choose) (y h.choose)
  else 0

/-- Definitional characterization of `SimpleGraph.piBoxProdWeight`. -/
lemma piBoxProdWeight_def (w : ∀ i, V i → V i → ℝ) (x y : ∀ i, V i) :
    piBoxProdWeight w x y =
      let _ := Classical.dec (∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j)
      if h : ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j then
        w h.choose (x h.choose) (y h.choose)
      else 0 := rfl

@[simp, grind =]
lemma piBoxProdWeight_self (w : ∀ i, V i → V i → ℝ) (x : ∀ i, V i) :
    piBoxProdWeight w x x = 0 := by
  classical
  rw [piBoxProdWeight_def]
  simp

/-- When `x` and `y` differ at a unique coordinate `i`, `piBoxProdWeight w x y` equals
`w i (x i) (y i)`. -/
lemma piBoxProdWeight_of_unique_coord (w : ∀ i, V i → V i → ℝ) {x y : ∀ i, V i} {i : ι}
    (hne : x i ≠ y i) (heq : ∀ j, j ≠ i → x j = y j) :
    piBoxProdWeight w x y = w i (x i) (y i) := by
  classical
  rw [piBoxProdWeight_def]
  have hex : ∃ k, x k ≠ y k ∧ ∀ j, j ≠ k → x j = y j := ⟨i, hne, heq⟩
  simp only [hex, ↓reduceDIte]
  have hchoose : hex.choose = i := by
    by_contra hne_k
    exact hex.choose_spec.1 (heq hex.choose hne_k)
  cases hchoose
  rfl

/-- Along an edge of `piBoxProd G` changing coordinate `i`, `piBoxProdWeight w x y` equals
`w i (x i) (y i)`. -/
lemma piBoxProdWeight_of_adj {G : ∀ i, SimpleGraph (V i)} (w : ∀ i, V i → V i → ℝ)
    {x y : ∀ i, V i} {i : ι} (hadj : (G i).Adj (x i) (y i)) (heq : ∀ j, j ≠ i → x j = y j) :
    piBoxProdWeight w x y = w i (x i) (y i) :=
  piBoxProdWeight_of_unique_coord w hadj.ne heq

/-- Symmetry of `SimpleGraph.piBoxProdWeight` when every coordinate weight is symmetric. -/
lemma piBoxProdWeight_symm {w : ∀ i, V i → V i → ℝ} (hsym : ∀ i a b, w i a b = w i b a)
    (x y : ∀ i, V i) : piBoxProdWeight w x y = piBoxProdWeight w y x := by
  classical
  by_cases h : ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  · rcases h with ⟨i, hne, heq⟩
    rw [piBoxProdWeight_of_unique_coord w hne heq,
      piBoxProdWeight_of_unique_coord w hne.symm (fun j hj ↦ (heq j hj).symm), hsym]
  · have h' : ¬ ∃ i, y i ≠ x i ∧ ∀ j, j ≠ i → y j = x j := by
      rintro ⟨i, hne, heq⟩
      exact h ⟨i, hne.symm, fun j hj ↦ (heq j hj).symm⟩
    rw [piBoxProdWeight_def, piBoxProdWeight_def, dite_eq_right (fun hx ↦ (h hx).elim),
      dite_eq_right (fun hy ↦ (h' hy).elim)]

/-- Positive symmetric coordinate edge weights induce a positive symmetric edge weight on
`SimpleGraph.piBoxProd G`. -/
theorem isPosEdgeWeight_piBoxProd {G : ∀ i, SimpleGraph (V i)} {w : ∀ i, V i → V i → ℝ}
    (hw : ∀ i, (G i).IsPosEdgeWeight (w i)) :
    (piBoxProd G).IsPosEdgeWeight (piBoxProdWeight w) := by
  refine ⟨fun x y hxy ↦ ?_, piBoxProdWeight_symm fun i a b ↦ (hw i).symm a b⟩
  rcases piBoxProd_adj.mp hxy with ⟨i, hadj, heq⟩
  rw [piBoxProdWeight_of_adj w hadj heq]
  exact (hw i).pos hadj

/-- Project a walk in `SimpleGraph.piBoxProd G` onto coordinate `i`. -/
private noncomputable def Walk.projPiBoxProd {G : ∀ i, SimpleGraph (V i)} (i : ι) :
    ∀ {x y : ∀ k, V k}, (piBoxProd G).Walk x y → (G i).Walk (x i) (y i)
  | _, _, .nil => .nil
  | x, _, .cons (v := z) h q => by
    classical
    by_cases hxz : x i = z i
    · exact (q.projPiBoxProd i).copy hxz.symm rfl
    · have hadj : (G i).Adj (x i) (z i) := by
        rcases piBoxProd_adj.mp h with ⟨k, hk, heq⟩
        have hki : k = i := by
          by_contra hne
          exact hxz (heq i (Ne.symm hne))
        subst hki
        exact hk
      exact .cons hadj (q.projPiBoxProd i)

private lemma Walk.weight_copy {W : Type*} {G : SimpleGraph W} (w : W → W → ℝ)
    {u₁ u₂ v₁ v₂ : W} (r : G.Walk u₁ v₁) (hu : u₁ = u₂) (hv : v₁ = v₂) :
    (r.copy hu hv).weight w = r.weight w := by
  subst hu; subst hv; rfl

private lemma Walk.length_projPiBoxProd_cons_eq {G : ∀ i, SimpleGraph (V i)} {x z y : ∀ k, V k}
    (h : (piBoxProd G).Adj x z) (q : (piBoxProd G).Walk z y) {i : ι} (hxz : x i = z i) :
    ((Walk.cons h q).projPiBoxProd i).length = (q.projPiBoxProd i).length := by
  classical
  simp [Walk.projPiBoxProd, hxz]

private lemma Walk.length_projPiBoxProd_cons_ne {G : ∀ i, SimpleGraph (V i)} {x z y : ∀ k, V k}
    (h : (piBoxProd G).Adj x z) (q : (piBoxProd G).Walk z y) {i : ι} (hxz : x i ≠ z i) :
    ((Walk.cons h q).projPiBoxProd i).length = (q.projPiBoxProd i).length + 1 := by
  classical
  simp [Walk.projPiBoxProd, hxz]

private lemma Walk.weight_projPiBoxProd_cons_eq {G : ∀ i, SimpleGraph (V i)}
    (w : ∀ i, V i → V i → ℝ) {x z y : ∀ k, V k} (h : (piBoxProd G).Adj x z)
    (q : (piBoxProd G).Walk z y) {i : ι} (hxz : x i = z i) :
    ((Walk.cons h q).projPiBoxProd i).weight (w i) = (q.projPiBoxProd i).weight (w i) := by
  classical
  simp [Walk.projPiBoxProd, hxz, Walk.weight_copy]

private lemma Walk.weight_projPiBoxProd_cons_ne {G : ∀ i, SimpleGraph (V i)}
    (w : ∀ i, V i → V i → ℝ) {x z y : ∀ k, V k} (h : (piBoxProd G).Adj x z)
    (q : (piBoxProd G).Walk z y) {i : ι} (hxz : x i ≠ z i) :
    ((Walk.cons h q).projPiBoxProd i).weight (w i) =
      w i (x i) (z i) + (q.projPiBoxProd i).weight (w i) := by
  classical
  simp [Walk.projPiBoxProd, hxz]

private lemma Walk.sum_length_projPiBoxProd [Fintype ι] {G : ∀ i, SimpleGraph (V i)}
    {x y : ∀ i, V i} (p : (piBoxProd G).Walk x y) :
    ∑ i : ι, (p.projPiBoxProd i).length = p.length := by
  induction p with
  | nil => simp [Walk.projPiBoxProd]
  | @cons x z y h q ih =>
    classical
    rcases piBoxProd_adj.mp h with ⟨k, hk, heq⟩
    have hstep : ∀ i : ι, ((Walk.cons h q).projPiBoxProd i).length =
        (q.projPiBoxProd i).length + if i = k then 1 else 0 := by
      intro i
      by_cases hik : i = k
      · subst hik; simp [Walk.length_projPiBoxProd_cons_ne h q hk.ne]
      · simp [Walk.length_projPiBoxProd_cons_eq h q (heq i hik), hik]
    simp_rw [hstep, Finset.sum_add_distrib, ih, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Walk.length_cons]

private lemma Walk.sum_weight_projPiBoxProd [Fintype ι] {G : ∀ i, SimpleGraph (V i)}
    (w : ∀ i, V i → V i → ℝ) {x y : ∀ i, V i} (p : (piBoxProd G).Walk x y) :
    ∑ i : ι, (p.projPiBoxProd i).weight (w i) = p.weight (piBoxProdWeight w) := by
  induction p with
  | nil => simp [Walk.projPiBoxProd]
  | @cons x z y h q ih =>
    classical
    rcases piBoxProd_adj.mp h with ⟨k, hk, heq⟩
    have hstep : ∀ i : ι, ((Walk.cons h q).projPiBoxProd i).weight (w i) =
        (if i = k then w k (x k) (z k) else 0) + (q.projPiBoxProd i).weight (w i) := by
      intro i
      by_cases hik : i = k
      · subst hik; simp [Walk.weight_projPiBoxProd_cons_ne w h q hk.ne]
      · simp [Walk.weight_projPiBoxProd_cons_eq w h q (heq i hik), hik]
    simp_rw [hstep, Finset.sum_add_distrib, ih, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Walk.weight_cons, piBoxProdWeight_of_adj w hk heq]

private lemma exists_walk_piBoxProd_of_finset {G : ∀ i, SimpleGraph (V i)}
    (w : ∀ i, V i → V i → ℝ) (s : Finset ι) {x y : ∀ i, V i}
    (hagree : ∀ j, j ∉ s → x j = y j) (q : ∀ i, (G i).Walk (x i) (y i)) :
    ∃ p : (piBoxProd G).Walk x y,
      p.length = ∑ i ∈ s, (q i).length ∧
      p.weight (piBoxProdWeight w) = ∑ i ∈ s, (q i).weight (w i) := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    have hxy : x = y := funext fun j ↦ hagree j (Finset.notMem_empty j)
    subst hxy
    exact ⟨.nil, by simp, by simp⟩
  | @insert i s hi ih =>
    let z : ∀ k, V k := Function.update x i (y i)
    let f : G i →g piBoxProd G :=
      { toFun := Function.update x i
        map_rel' := fun {a b} hab ↦ ⟨i, by simpa using hab, fun j hj ↦ by simp [hj]⟩ }
    have hf_self : ∀ a : V i, f a i = a := fun a ↦ Function.update_self i a x
    have hf_ne : ∀ (a : V i) {j : ι}, j ≠ i → f a j = x j := fun a {_} hj ↦
      Function.update_of_ne hj a x
    have hmap_wt : ∀ {a b : V i} (r : (G i).Walk a b),
        (r.map f).weight (piBoxProdWeight w) = r.weight (w i) := by
      intro a b r
      induction r with
      | nil => simp
      | @cons a c b hac r ihr =>
        rw [Walk.map_cons, Walk.weight_cons, Walk.weight_cons, ihr]
        have hadj : (G i).Adj (f a i) (f c i) := by rw [hf_self, hf_self]; exact hac
        have hrest : ∀ j, j ≠ i → f a j = f c j := fun j hj ↦ by rw [hf_ne a hj, hf_ne c hj]
        rw [piBoxProdWeight_of_adj w hadj hrest, hf_self, hf_self]
    have hfx : f (x i) = x := Function.update_eq_self i x
    have hfy : f (y i) = z := rfl
    let p₁ : (piBoxProd G).Walk x z := ((q i).map f).copy hfx hfy
    have hp₁_len : p₁.length = (q i).length := by simp [p₁]
    have hp₁_wt : p₁.weight (piBoxProdWeight w) = (q i).weight (w i) := by
      rw [Walk.weight_copy, hmap_wt]
    have hz_agree : ∀ j, j ∉ s → z j = y j := by
      intro j hj
      by_cases hji : j = i
      · subst hji; simp [z]
      · simpa [z, hji] using hagree j (by simp [hji, hj])
    let q' : ∀ j, (G j).Walk (z j) (y j) := fun j ↦
      if hji : j = i then
        Walk.nil.copy (by subst hji; simp [z]) rfl
      else
        (q j).copy (by simp [z, hji]) rfl
    have hq'_len : ∀ j ∈ s, (q' j).length = (q j).length := by
      intro j hj
      have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
      simp [q', hji]
    have hq'_wt : ∀ j ∈ s, (q' j).weight (w j) = (q j).weight (w j) := by
      intro j hj
      have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
      simp [q', hji, Walk.weight_copy]
    obtain ⟨p₂, hp₂_len, hp₂_wt⟩ := ih hz_agree q'
    refine ⟨p₁.append p₂, ?_, ?_⟩
    · rw [Walk.length_append, hp₁_len, hp₂_len, Finset.sum_insert hi,
        Finset.sum_congr rfl hq'_len]
    · rw [Walk.weight_append, hp₁_wt, hp₂_wt, Finset.sum_insert hi,
        Finset.sum_congr rfl hq'_wt]

/-- Two vertices in a finite Cartesian box product `piBoxProd G` are reachable from each other if
and only if they are reachable in every coordinate factor `G i`. -/
theorem reachable_piBoxProd_iff [Finite ι] {G : ∀ i, SimpleGraph (V i)} {x y : ∀ i, V i} :
    (piBoxProd G).Reachable x y ↔ ∀ i, (G i).Reachable (x i) (y i) := by
  have _ : Fintype ι := Fintype.ofFinite ι
  constructor
  · rintro ⟨p⟩ i
    exact ⟨p.projPiBoxProd i⟩
  · intro hreach
    let q : ∀ i, (G i).Walk (x i) (y i) := fun i ↦ Classical.choice (hreach i)
    obtain ⟨p, -, -⟩ := exists_walk_piBoxProd_of_finset (fun _ _ _ ↦ (0 : ℝ)) Finset.univ
      (fun _ h ↦ False.elim (h (Finset.mem_univ _))) q
    exact ⟨p⟩

/-- Exact extended distance on a finite Cartesian box product:
`(piBoxProd G).edist x y = ∑ i, (G i).edist (x i) (y i)` without connectivity assumptions. -/
theorem edist_piBoxProd [Fintype ι] (G : ∀ i, SimpleGraph (V i)) (x y : ∀ i, V i) :
    (piBoxProd G).edist x y = ∑ i, (G i).edist (x i) (y i) := by
  by_cases hreach : ∀ i, (G i).Reachable (x i) (y i)
  · refine le_antisymm ?_ ?_
    · choose q hq using fun i ↦ (hreach i).exists_walk_length_eq_edist
      obtain ⟨p, hplen, -⟩ := exists_walk_piBoxProd_of_finset (fun _ _ _ ↦ (0 : ℝ)) Finset.univ
        (fun _ h ↦ False.elim (h (Finset.mem_univ _))) q
      calc (piBoxProd G).edist x y
          ≤ p.length := edist_le p
        _ = ∑ i, ((q i).length : ℕ∞) := by rw [hplen, Nat.cast_sum]
        _ = ∑ i, (G i).edist (x i) (y i) := Finset.sum_congr rfl fun i _ ↦ hq i
    · rw [edist_eq_sInf]
      refine le_sInf ?_
      rintro _ ⟨p, rfl⟩
      calc ∑ i, (G i).edist (x i) (y i)
          ≤ ∑ i, ((p.projPiBoxProd i).length : ℕ∞) :=
            Finset.sum_le_sum fun i _ ↦ edist_le (p.projPiBoxProd i)
        _ = (p.length : ℕ∞) := by rw [← Nat.cast_sum, p.sum_length_projPiBoxProd]
  · have hnot : ¬ (piBoxProd G).Reachable x y := fun h ↦ hreach (reachable_piBoxProd_iff.mp h)
    rw [edist_eq_top_of_not_reachable hnot]
    push Not at hreach
    obtain ⟨i₀, hi₀⟩ := hreach
    symm
    rw [eq_top_iff]
    calc (⊤ : ℕ∞) = (G i₀).edist (x i₀) (y i₀) := (edist_eq_top_of_not_reachable hi₀).symm
      _ ≤ ∑ i, (G i).edist (x i) (y i) :=
        Finset.single_le_sum (f := fun i ↦ (G i).edist (x i) (y i))
          (fun _ _ ↦ by simp) (Finset.mem_univ i₀)

/-- Exact natural-number distance on a finite Cartesian box product for coordinatewise reachable
vertices. -/
theorem dist_piBoxProd_of_reachable [Fintype ι] {G : ∀ i, SimpleGraph (V i)} {x y : ∀ i, V i}
    (hreach : ∀ i, (G i).Reachable (x i) (y i)) :
    (piBoxProd G).dist x y = ∑ i, (G i).dist (x i) (y i) := by
  have hcast : ((piBoxProd G).dist x y : ℕ∞) = ((∑ i, (G i).dist (x i) (y i) : ℕ) : ℕ∞) := by
    rw [(reachable_piBoxProd_iff.mpr hreach).coe_dist_eq_edist, edist_piBoxProd, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ ((hreach i).coe_dist_eq_edist).symm
  exact Nat.cast_injective hcast

/-- Exact natural-number distance on a finite Cartesian box product of connected graphs. -/
theorem dist_piBoxProd [Fintype ι] {G : ∀ i, SimpleGraph (V i)} (hG : ∀ i, (G i).Connected)
    (x y : ∀ i, V i) :
    (piBoxProd G).dist x y = ∑ i, (G i).dist (x i) (y i) :=
  dist_piBoxProd_of_reachable fun i ↦ hG i (x i) (y i)

/-- Exact extended diameter of a finite Cartesian box product of nonempty graphs:
`(piBoxProd G).ediam = ∑ i, (G i).ediam`. -/
theorem ediam_piBoxProd [Fintype ι] (G : ∀ i, SimpleGraph (V i)) [∀ i, Nonempty (V i)] :
    (piBoxProd G).ediam = ∑ i, (G i).ediam := by
  refine le_antisymm ?_ ?_
  · refine ediam_le_of_edist_le fun x y ↦ ?_
    rw [edist_piBoxProd]
    exact Finset.sum_le_sum fun i _ ↦ edist_le_ediam
  · by_cases htop : ∃ i₀, (G i₀).ediam = ⊤
    · obtain ⟨i₀, hi₀⟩ := htop
      have hprod_top : (piBoxProd G).ediam = ⊤ := by
        classical
        rw [ediam_eq_top]
        intro b hb
        obtain ⟨u₀, v₀, hlt⟩ := (ediam_eq_top.mp hi₀) b hb
        let base : ∀ i, V i := fun i ↦ Classical.arbitrary (V i)
        refine ⟨Function.update base i₀ u₀, Function.update base i₀ v₀, ?_⟩
        rw [edist_piBoxProd]
        calc b < (G i₀).edist u₀ v₀ := hlt
          _ = (G i₀).edist (Function.update base i₀ u₀ i₀) (Function.update base i₀ v₀ i₀) := by
            simp
          _ ≤ ∑ i, (G i).edist (Function.update base i₀ u₀ i)
              (Function.update base i₀ v₀ i) :=
            Finset.single_le_sum
              (f := fun i ↦ (G i).edist (Function.update base i₀ u₀ i)
                (Function.update base i₀ v₀ i))
              (fun _ _ ↦ by simp) (Finset.mem_univ i₀)
      rw [hprod_top]
      exact le_top
    · push Not at htop
      have hex : ∀ i, ∃ u v : V i, (G i).edist u v = (G i).ediam :=
        fun i ↦ exists_edist_eq_ediam_of_ne_top (htop i)
      choose x y hxy using hex
      calc ∑ i, (G i).ediam
          = ∑ i, (G i).edist (x i) (y i) := Finset.sum_congr rfl fun i _ ↦ (hxy i).symm
        _ = (piBoxProd G).edist x y := (edist_piBoxProd G x y).symm
        _ ≤ (piBoxProd G).ediam := edist_le_ediam

/-- Exact finite diameter of a Cartesian box product of nonempty graphs with finite extended
diameters. -/
theorem diam_piBoxProd [Fintype ι] {G : ∀ i, SimpleGraph (V i)} [∀ i, Nonempty (V i)]
    (hfin : ∀ i, (G i).ediam ≠ ⊤) :
    (piBoxProd G).diam = ∑ i, (G i).diam := by
  have heq : (piBoxProd G).ediam = ((∑ i, (G i).diam : ℕ) : ℕ∞) := by
    rw [ediam_piBoxProd, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (natCast_diam_eq_ediam_iff.mpr (hfin i)).symm
  rw [diam, heq, ENat.toNat_natCast]

/-- Exact finite diameter of a Cartesian box product of finite connected graphs. -/
theorem diam_piBoxProd_of_connected [Fintype ι] [∀ i, Finite (V i)] {G : ∀ i, SimpleGraph (V i)}
    (hG : ∀ i, (G i).Connected) :
    (piBoxProd G).diam = ∑ i, (G i).diam := by
  have : ∀ i, Nonempty (V i) := fun i ↦ (hG i).nonempty
  exact diam_piBoxProd fun i ↦ connected_iff_ediam_ne_top.mp (hG i)

/-- Exact extended diameter of the $d$-fold box power `SimpleGraph.boxPower d G`. -/
theorem ediam_boxPower (d : ℕ) {W : Type*} [Nonempty W] (G : SimpleGraph W) :
    (boxPower d G).ediam = (d : ℕ∞) * G.ediam := by
  rw [boxPower_def, ediam_piBoxProd, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-- Exact finite diameter of the $d$-fold box power `SimpleGraph.boxPower d G` when
`G.ediam ≠ ⊤`. -/
theorem diam_boxPower (d : ℕ) {W : Type*} [Nonempty W] {G : SimpleGraph W} (hfin : G.ediam ≠ ⊤) :
    (boxPower d G).diam = d * G.diam := by
  rw [boxPower_def, diam_piBoxProd (fun _ ↦ hfin), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

/-- Exact finite diameter of the $d$-fold box power of a finite connected graph. -/
theorem diam_boxPower_of_connected (d : ℕ) {W : Type*} [Finite W] {G : SimpleGraph W}
    (hG : G.Connected) :
    (boxPower d G).diam = d * G.diam := by
  have : Nonempty W := hG.nonempty
  exact diam_boxPower d (connected_iff_ediam_ne_top.mp hG)

/-- `Fact` instance propagating connectivity of factors to `SimpleGraph.piBoxProd G`. -/
instance instFactConnectedPiBoxProd [Finite ι] (G : ∀ i, SimpleGraph (V i))
    [∀ i, Fact (G i).Connected] :
    Fact (piBoxProd G).Connected :=
  ⟨Connected.piBoxProd fun _ ↦ Fact.out⟩

/-- Canonical isometry identifying the edge-path metric space `(piBoxProd G).WithGraphDist` with
the $\ell_1$-product `PiLp 1 (fun i ↦ (G i).WithGraphDist)`. -/
noncomputable def piBoxProdWithGraphDistIsoPiLpOne [Fintype ι] (G : ∀ i, SimpleGraph (V i))
    [∀ i, Fact (G i).Connected] :
    (piBoxProd G).WithGraphDist ≃ᵢ PiLp 1 (fun i ↦ (G i).WithGraphDist) where
  toFun x := WithLp.toLp 1 (fun i ↦ WithGraphDist.ofVert (x.toVert i))
  invFun y := WithGraphDist.ofVert (fun i ↦ (WithLp.ofLp y i).toVert)
  left_inv x := WithGraphDist.ext (funext fun _ ↦ rfl)
  right_inv y := by
    apply PiLp.ext
    intro i
    exact WithGraphDist.ext rfl
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    rw [PiLp.dist_eq_sum (p := 1) (by simp)]
    simp only [ENNReal.toReal_one, Real.rpow_one, div_one, dist_withGraphDist, realDist_def]
    rw [dist_piBoxProd (fun _ ↦ Fact.out), Nat.cast_sum]

@[simp, grind =]
lemma piBoxProdWithGraphDistIsoPiLpOne_apply [Fintype ι] (G : ∀ i, SimpleGraph (V i))
    [∀ i, Fact (G i).Connected] (x : (piBoxProd G).WithGraphDist) (i : ι) :
    WithLp.ofLp (piBoxProdWithGraphDistIsoPiLpOne G x) i = WithGraphDist.ofVert (x.toVert i) := rfl

@[simp, grind =]
lemma piBoxProdWithGraphDistIsoPiLpOne_symm_apply [Fintype ι] (G : ∀ i, SimpleGraph (V i))
    [∀ i, Fact (G i).Connected] (y : PiLp 1 (fun i ↦ (G i).WithGraphDist)) (i : ι) :
    ((piBoxProdWithGraphDistIsoPiLpOne G).symm y).toVert i = (WithLp.ofLp y i).toVert := rfl

/-- A finite Cartesian box product of locally finite graphs is locally finite. -/
noncomputable instance instLocallyFinitePiBoxProd [Fintype ι] (G : ∀ i, SimpleGraph (V i))
    [∀ i, (G i).LocallyFinite] :
    (piBoxProd G).LocallyFinite := fun x ↦ by
  classical
  refine Fintype.ofEquiv (Σ i : ι, (G i).neighborSet (x i)) ?_
  refine
    { toFun := fun ⟨i, ⟨v, hv⟩⟩ ↦
        ⟨Function.update x i v, piBoxProd_adj.mpr ⟨i, by simpa using hv, fun j hj ↦ by simp [hj]⟩⟩
      invFun := fun ⟨y, hy⟩ ↦
        let hex := piBoxProd_adj.mp hy
        ⟨hex.choose, ⟨y hex.choose, hex.choose_spec.1⟩⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨i, ⟨v, hv⟩⟩
    have hex : ∃ k, (G k).Adj (x k) (Function.update x i v k) ∧
        ∀ j, j ≠ k → x j = Function.update x i v j :=
      ⟨i, by simpa using hv, fun j hj ↦ by simp [hj]⟩
    have hch : hex.choose = i := by
      by_contra hne
      have heq := hex.choose_spec.1.ne
      simp [hne] at heq
    have hsigma : ∀ (k : ι) (hk : k = i) (h1 : (G k).Adj (x k) (Function.update x i v k)),
        (⟨k, ⟨Function.update x i v k, h1⟩⟩ : Σ j : ι, (G j).neighborSet (x j)) =
        ⟨i, ⟨v, hv⟩⟩ := by
      rintro _ rfl h1
      simp
    exact hsigma hex.choose hch hex.choose_spec.1
  · rintro ⟨y, hy⟩
    apply Subtype.ext
    funext j
    have hex := piBoxProd_adj.mp hy
    by_cases hj : j = hex.choose
    · subst hj; simp
    · simp [hj, hex.choose_spec.2 j hj]

/-- Exact weighted distance additivity on a finite Cartesian box product of connected graphs with
positive symmetric edge weights. -/
theorem weightedDist_piBoxProd [Fintype ι] {G : ∀ i, SimpleGraph (V i)}
    {w : ∀ i, V i → V i → ℝ} (hG : ∀ i, (G i).Connected) (hw : ∀ i, (G i).IsPosEdgeWeight (w i))
    (x y : ∀ i, V i) :
    (piBoxProd G).weightedDist (piBoxProdWeight w) x y =
      ∑ i, (G i).weightedDist (w i) (x i) (y i) := by
  have hprod_conn : (piBoxProd G).Connected := Connected.piBoxProd hG
  have hprod_hw : (piBoxProd G).IsPosEdgeWeight (piBoxProdWeight w) :=
    isPosEdgeWeight_piBoxProd hw
  refine le_antisymm ?_ ?_
  · by_cases hne : Nonempty ι
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      have hδ_pos : 0 < ε / (Fintype.card ι : ℝ) := div_pos hε hcard_pos
      have hex : ∀ i, ∃ q : (G i).Walk (x i) (y i),
          q.weight (w i) < (G i).weightedDist (w i) (x i) (y i) + ε / (Fintype.card ι : ℝ) := by
        intro i
        have hnonempty : {r : ℝ | ∃ q : (G i).Walk (x i) (y i), q.weight (w i) = r}.Nonempty :=
          let ⟨q⟩ := hG i (x i) (y i); ⟨q.weight (w i), q, rfl⟩
        obtain ⟨r, ⟨q, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hnonempty
          (lt_add_of_pos_right _ hδ_pos)
        exact ⟨q, hr⟩
      choose q hq using hex
      obtain ⟨p, -, hpwt⟩ := exists_walk_piBoxProd_of_finset w Finset.univ
        (fun _ h ↦ False.elim (h (Finset.mem_univ _))) q
      have hsum_lt : ∑ i, (q i).weight (w i) ≤
          (∑ i, (G i).weightedDist (w i) (x i) (y i)) + ε := by
        calc ∑ i, (q i).weight (w i)
            ≤ ∑ i, ((G i).weightedDist (w i) (x i) (y i) + ε / (Fintype.card ι : ℝ)) :=
              Finset.sum_le_sum fun i _ ↦ (hq i).le
          _ = (∑ i, (G i).weightedDist (w i) (x i) (y i)) +
              (Fintype.card ι : ℝ) * (ε / (Fintype.card ι : ℝ)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ = (∑ i, (G i).weightedDist (w i) (x i) (y i)) + ε := by
            rw [mul_div_cancel₀ _ hcard_pos.ne']
      exact (weightedDist_le_weight (fun _ _ h ↦ hprod_hw.nonneg h) p).trans (hpwt ▸ hsum_lt)
    · have : IsEmpty ι := not_nonempty_iff.mp hne
      have hxy : x = y := funext fun i ↦ IsEmpty.elim this i
      subst hxy
      rw [weightedDist_self (fun _ _ h ↦ hprod_hw.nonneg h)]
      simp
  · rw [weightedDist_def]
    have hnonempty : {r : ℝ | ∃ p : (piBoxProd G).Walk x y,
        p.weight (piBoxProdWeight w) = r}.Nonempty :=
      let ⟨p⟩ := hprod_conn x y; ⟨p.weight (piBoxProdWeight w), p, rfl⟩
    refine le_csInf hnonempty ?_
    rintro _ ⟨p, rfl⟩
    rw [← p.sum_weight_projPiBoxProd w]
    exact Finset.sum_le_sum fun i _ ↦
      weightedDist_le_weight (fun _ _ h ↦ (hw i).nonneg h) (p.projPiBoxProd i)

/-- Canonical isometry identifying the weighted graph metric space of a finite Cartesian box
product with the $\ell_1$-product of the factor weighted metric spaces. -/
noncomputable def weightedMetricPiBoxProdIsoPiLpOne [Fintype ι] (G : ∀ i, SimpleGraph (V i))
    [∀ i, (G i).LocallyFinite] (w : ∀ i, V i → V i → ℝ) (hG : ∀ i, (G i).Connected)
    (hw : ∀ i, (G i).IsPosEdgeWeight (w i)) :
    (piBoxProd G).WeightedMetric (piBoxProdWeight w) (Connected.piBoxProd hG)
        (isPosEdgeWeight_piBoxProd hw) ≃ᵢ
      PiLp 1 (fun i ↦ (G i).WeightedMetric (w i) (hG i) (hw i)) where
  toFun x := WithLp.toLp 1 (fun i ↦ ⟨x.val i⟩)
  invFun y := ⟨fun i ↦ (WithLp.ofLp y i).val⟩
  left_inv x := WeightedMetric.ext (funext fun _ ↦ rfl)
  right_inv y := by
    apply PiLp.ext
    intro i
    exact WeightedMetric.ext rfl
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    rw [PiLp.dist_eq_sum (p := 1) (by simp)]
    simp only [ENNReal.toReal_one, Real.rpow_one, div_one, WeightedMetric.dist_eq]
    exact (weightedDist_piBoxProd hG hw x.val y.val).symm

@[simp, grind =]
lemma weightedMetricPiBoxProdIsoPiLpOne_apply [Fintype ι] (G : ∀ i, SimpleGraph (V i))
    [∀ i, (G i).LocallyFinite] (w : ∀ i, V i → V i → ℝ) (hG : ∀ i, (G i).Connected)
    (hw : ∀ i, (G i).IsPosEdgeWeight (w i))
    (x : (piBoxProd G).WeightedMetric (piBoxProdWeight w) (Connected.piBoxProd hG)
      (isPosEdgeWeight_piBoxProd hw)) (i : ι) :
    WithLp.ofLp (weightedMetricPiBoxProdIsoPiLpOne G w hG hw x) i = ⟨x.val i⟩ := rfl

@[simp, grind =]
lemma weightedMetricPiBoxProdIsoPiLpOne_symm_apply [Fintype ι] (G : ∀ i, SimpleGraph (V i))
    [∀ i, (G i).LocallyFinite] (w : ∀ i, V i → V i → ℝ) (hG : ∀ i, (G i).Connected)
    (hw : ∀ i, (G i).IsPosEdgeWeight (w i))
    (y : PiLp 1 (fun i ↦ (G i).WeightedMetric (w i) (hG i) (hw i))) (i : ι) :
    ((weightedMetricPiBoxProdIsoPiLpOne G w hG hw).symm y).val i = (WithLp.ofLp y i).val := rfl

end BoxProductMetric

/-! ### 2. Path and Star Graph Distances and Diameters -/

section PathAndStarDiam

/-- Exact extended diameter of the path graph `SimpleGraph.pathGraph n`: equals `n - 1` for every
`n : ℕ`. -/
@[simp]
theorem ediam_pathGraph (n : ℕ) : (pathGraph n).ediam = ((n - 1 : ℕ) : ℕ∞) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ediam_eq_zero_of_subsingleton
  · refine le_antisymm ?_ ?_
    · refine ediam_le_of_edist_le fun u v ↦ ?_
      rw [edist_pathGraph, Nat.cast_le]
      omega
    · calc ((n - 1 : ℕ) : ℕ∞)
          = (pathGraph n).edist ⟨0, hn⟩ ⟨n - 1, by omega⟩ := by
            rw [edist_pathGraph]
            simp
        _ ≤ (pathGraph n).ediam := edist_le_ediam

/-- Exact finite diameter of the path graph `SimpleGraph.pathGraph n`: equals `n - 1` for every
`n : ℕ`. -/
@[simp]
theorem diam_pathGraph (n : ℕ) : (pathGraph n).diam = n - 1 := by
  rw [diam, ediam_pathGraph, ENat.toNat_natCast]

/-- Exact extended distance on any star graph `SimpleGraph.starGraph r`. -/
theorem edist_starGraph {V : Type*} [DecidableEq V] (r u v : V) :
    (starGraph r).edist u v = if u = v then 0 else if u = r ∨ v = r then 1 else 2 := by
  split_ifs with huv hr
  · subst huv; simp
  · rw [edist_eq_one_iff_adj, starGraph_adj]
    exact ⟨huv, hr⟩
  · push Not at hr
    rw [edist_eq_two_iff]
    refine ⟨huv, ?_, ⟨r, ?_⟩⟩
    · rw [starGraph_adj]; tauto
    · rw [mem_commonNeighbors, starGraph_adj, starGraph_adj]
      exact ⟨⟨hr.1, Or.inr rfl⟩, ⟨hr.2, Or.inr rfl⟩⟩

/-- Exact natural-number distance on any star graph `SimpleGraph.starGraph r`. -/
theorem dist_starGraph {V : Type*} [DecidableEq V] (r u v : V) :
    (starGraph r).dist u v = if u = v then 0 else if u = r ∨ v = r then 1 else 2 := by
  rw [dist, edist_starGraph]
  split_ifs <;> rfl

/-- Any star graph with at least two distinct leaves has extended diameter `2`. -/
theorem ediam_starGraph_eq_two {V : Type*} (r : V) (h : ∃ u v : V, u ≠ r ∧ v ≠ r ∧ u ≠ v) :
    (starGraph r).ediam = 2 := by
  classical
  refine le_antisymm ?_ ?_
  · refine ediam_le_of_edist_le fun u v ↦ ?_
    rw [edist_starGraph]
    split_ifs <;> decide
  · obtain ⟨u, v, hur, hvr, huv⟩ := h
    calc (2 : ℕ∞) = (starGraph r).edist u v := by
          simp [edist_starGraph, huv, hur, hvr]
      _ ≤ (starGraph r).ediam := edist_le_ediam

/-- Any star graph with at least two distinct leaves has finite diameter `2`. -/
theorem diam_starGraph_eq_two {V : Type*} (r : V) (h : ∃ u v : V, u ≠ r ∧ v ≠ r ∧ u ≠ v) :
    (starGraph r).diam = 2 := by
  rw [diam, ediam_starGraph_eq_two r h]; rfl

/-- The two-vertex star graph `K_{1, 1}` has diameter `1`. -/
theorem diam_starGraph_fin_two : (starGraph (0 : Fin 2)).diam = 1 := by
  rw [diam_eq_one]; ext u v
  fin_cases u <;> fin_cases v <;> simp [starGraph_adj]

/-- For every `r ≥ 2`, the star graph `K_{1, r}` on `Fin (r + 1)` has diameter `2`. -/
theorem diam_starGraph_fin {r : ℕ} (hr : 2 ≤ r) :
    (starGraph (0 : Fin (r + 1))).diam = 2 :=
  diam_starGraph_eq_two 0 ⟨⟨1, by omega⟩, ⟨2, by omega⟩,
    by simp [Fin.ext_iff], by simp [Fin.ext_iff], by simp [Fin.ext_iff]⟩

end PathAndStarDiam

/-! ### 3. Nearest-Point Subtree Retraction on Arbitrary Trees -/

section SubtreeRetraction

variable {V : Type*} {T : SimpleGraph V}

/-- Every subtree of a tree is isometrically embedded for `SimpleGraph.dist`. -/
theorem Subgraph.IsSubtree.dist_coe (hT : T.IsTree) {H : T.Subgraph} (hH : H.IsSubtree)
    (u v : H.verts) : H.coe.dist u v = T.dist u.val v.val := by
  let q : H.coe.Walk u v := hH.isTree.uniquePath u v
  have hp : (q.map H.hom).IsPath := (hH.isTree.uniquePath_isPath u v).map H.hom_injective
  calc H.coe.dist u v
      = q.length := (hH.isTree.uniquePath_length_eq_dist u v).symm
    _ = (q.map H.hom).length := (Walk.length_map _ _).symm
    _ = (hT.uniquePath u.val v.val).length := congrArg Walk.length (hT.uniquePath_eq_of_isPath hp)
    _ = T.dist u.val v.val := hT.uniquePath_length_eq_dist u.val v.val

/-- Every subtree of a tree is isometrically embedded for `SimpleGraph.edist`. -/
theorem Subgraph.IsSubtree.edist_coe (hT : T.IsTree) {H : T.Subgraph} (hH : H.IsSubtree)
    (u v : H.verts) : H.coe.edist u v = T.edist u.val v.val := by
  rw [← (hH.isTree.connected u v).coe_dist_eq_edist, ← (hT.connected u.val v.val).coe_dist_eq_edist,
    hH.dist_coe hT u v]

private lemma dist_getVert_eq_index {u v : V} (hconn : T.Connected) {p : T.Walk u v}
    (hp : p.length = T.dist u v) {k : ℕ} (hk : k ≤ p.length) :
    T.dist u (p.getVert k) = k := by
  have hle1 : T.dist u (p.getVert k) ≤ k := by
    have htake := dist_le (p.take k); rwa [Walk.take_length, min_eq_left hk] at htake
  have hle2 : T.dist (p.getVert k) v ≤ p.length - k := by
    have hdrop := dist_le (p.drop k); rwa [Walk.drop_length] at hdrop
  have htri := hconn.dist_triangle (u := u) (v := p.getVert k) (w := v); omega

/-- Existence and uniqueness of the geodesic nearest vertex in a subtree `H` of a tree `T` to any
vertex `v : V`. -/
theorem IsTree.existsUnique_nearestSubtreeVertex (hT : T.IsTree) {H : T.Subgraph}
    (hH : H.IsSubtree) (v : V) :
    ∃! w : H.verts, ∀ z : H.verts, T.dist v z.val = T.dist v w.val + T.dist w.val z.val := by
  classical
  obtain ⟨o, ho⟩ := hH.nonempty_verts
  let p : T.Walk v o := hT.uniquePath v o
  have hp_len : p.length = T.dist v o := hT.uniquePath_length_eq_dist v o
  have hex : ∃ k : ℕ, k ≤ p.length ∧ p.getVert k ∈ H.verts :=
    ⟨p.length, le_rfl, by simpa [p] using ho⟩
  let k₀ : ℕ := Nat.find hex
  have hk₀ : k₀ ≤ p.length ∧ p.getVert k₀ ∈ H.verts := Nat.find_spec hex
  let w : H.verts := ⟨p.getVert k₀, hk₀.2⟩
  have hw_supp : w.val ∈ (hT.uniquePath v o).support := Walk.getVert_mem_support p k₀
  have hdisj : ∀ u ∈ (hT.uniquePath v w.val).support, u ∈ H.verts → u = w.val := by
    intro u hu huH
    have hu_p : u ∈ p.support := by
      change u ∈ (hT.uniquePath v o).support
      rw [← hT.uniquePath_append_of_mem_support hw_supp]
      exact (Walk.mem_support_append_iff _ _).mpr (Or.inl hu)
    obtain ⟨k, hku, hkle⟩ := Walk.mem_support_iff_exists_getVert.mp hu_p
    have hdu : T.dist v u = k := hku ▸ dist_getVert_eq_index hT.connected hp_len hkle
    have hdw : T.dist v w.val = k₀ := dist_getVert_eq_index hT.connected hp_len hk₀.1
    have hadd : T.dist v u + T.dist u w.val = T.dist v w.val :=
      hT.dist_add_dist_eq_of_mem_uniquePath_support hu
    have hk₀_le : k₀ ≤ k := Nat.find_min' hex ⟨hkle, hku.symm ▸ huH⟩
    have hzero : T.dist u w.val = 0 := by omega
    exact hT.connected.dist_eq_zero_iff.mp hzero
  have hspec : ∀ z : H.verts, T.dist v z.val = T.dist v w.val + T.dist w.val z.val := by
    intro z
    let p₁ : T.Walk v w.val := hT.uniquePath v w.val
    let p₂ : T.Walk w.val z.val := hT.uniquePath w.val z.val
    have hq_path : (p₁.append p₂).IsPath := by
      rw [Walk.isPath_def, Walk.support_append]
      refine List.nodup_append.mpr ⟨(hT.uniquePath_isPath v w.val).support_nodup,
        (hT.uniquePath_isPath w.val z.val).support_nodup.tail, fun a ha₁ b hb₂ hab ↦ ?_⟩
      subst hab
      have ha_p₂ : a ∈ p₂.support := List.mem_of_mem_tail hb₂
      have ha_ne : a ≠ w.val := by
        intro hEq
        have hnd := (hT.uniquePath_isPath w.val z.val).support_nodup
        change p₂.support.Nodup at hnd
        have hsupp : ∀ {x y : V} (q : T.Walk x y), q.support = x :: q.support.tail := by
          intro x y q; cases q <;> rfl
        rw [hsupp p₂] at hnd
        exact (List.nodup_cons.mp hnd).1 (hEq ▸ hb₂)
      have ha_H : a ∈ H.verts :=
        (Subgraph.verts_mono (hT.pathSubgraph_le_of_isSubtree hH w.property z.property))
          (hT.mem_verts_pathSubgraph_iff.mpr ha_p₂)
      exact ha_ne (hdisj a ha₁ ha_H)
    have hq_eq : p₁.append p₂ = hT.uniquePath v z.val := hT.uniquePath_eq_of_isPath hq_path
    calc T.dist v z.val
        = (hT.uniquePath v z.val).length := (hT.uniquePath_length_eq_dist v z.val).symm
      _ = (p₁.append p₂).length := congrArg Walk.length hq_eq.symm
      _ = p₁.length + p₂.length := Walk.length_append p₁ p₂
      _ = T.dist v w.val + T.dist w.val z.val := by
          rw [hT.uniquePath_length_eq_dist, hT.uniquePath_length_eq_dist]
  refine ⟨w, hspec, fun w' hw' ↦ ?_⟩
  have h1 := hw' w
  have h2 := hspec w'
  have hcomm : T.dist w'.val w.val = T.dist w.val w'.val := dist_comm
  have hzero : T.dist w'.val w.val = 0 := by omega
  exact Subtype.ext (hT.connected.dist_eq_zero_iff.mp hzero)

/-- The unique geodesic nearest point in a subtree `H` of a tree `T` to a vertex `v : V`. -/
noncomputable def IsTree.nearestSubtreeVertex (hT : T.IsTree) {H : T.Subgraph}
    (hH : H.IsSubtree) (v : V) : H.verts :=
  Classical.choose (hT.existsUnique_nearestSubtreeVertex hH v).exists

/-- Geodesic additivity specification of `SimpleGraph.IsTree.nearestSubtreeVertex`. -/
theorem IsTree.nearestSubtreeVertex_spec (hT : T.IsTree) {H : T.Subgraph} (hH : H.IsSubtree)
    (v : V) (z : H.verts) :
    T.dist v z.val =
      T.dist v (hT.nearestSubtreeVertex hH v).val +
          T.dist (hT.nearestSubtreeVertex hH v).val z.val :=
  Classical.choose_spec (hT.existsUnique_nearestSubtreeVertex hH v).exists z

/-- Uniqueness characterization of `SimpleGraph.IsTree.nearestSubtreeVertex`. -/
theorem IsTree.nearestSubtreeVertex_eq_iff (hT : T.IsTree) {H : T.Subgraph} (hH : H.IsSubtree)
    {v : V} {w : H.verts} :
    hT.nearestSubtreeVertex hH v = w ↔
      ∀ z : H.verts, T.dist v z.val = T.dist v w.val + T.dist w.val z.val := by
  constructor
  · rintro rfl; exact hT.nearestSubtreeVertex_spec hH v
  · intro hw
    exact (hT.existsUnique_nearestSubtreeVertex hH v).unique
      (hT.nearestSubtreeVertex_spec hH v) hw

/-- The nearest subtree vertex minimizes distance from `v` over all vertices of `H`. -/
theorem IsTree.dist_nearestSubtreeVertex_le_of_mem (hT : T.IsTree) {H : T.Subgraph}
    (hH : H.IsSubtree) (v : V) (z : H.verts) :
    T.dist v (hT.nearestSubtreeVertex hH v).val ≤ T.dist v z.val := by
  have h := hT.nearestSubtreeVertex_spec hH v z
  omega

@[simp, grind =]
theorem IsTree.nearestSubtreeVertex_coe (hT : T.IsTree) {H : T.Subgraph} (hH : H.IsSubtree)
    (w : H.verts) : hT.nearestSubtreeVertex hH w.val = w :=
  (hT.nearestSubtreeVertex_eq_iff hH).mpr fun z ↦ by simp

@[simp, grind =]
theorem IsTree.nearestSubtreeVertex_of_mem (hT : T.IsTree) {H : T.Subgraph} (hH : H.IsSubtree)
    {v : V} (hv : v ∈ H.verts) : (hT.nearestSubtreeVertex hH v : V) = v :=
  congrArg Subtype.val (hT.nearestSubtreeVertex_coe hH ⟨v, hv⟩)

/-- Adjacent vertices of a tree project under `nearestSubtreeVertex` to equal or adjacent
vertices of the subtree `H`. -/
theorem IsTree.nearestSubtreeVertex_eq_or_adj_of_adj (hT : T.IsTree) {H : T.Subgraph}
    (hH : H.IsSubtree) {u v : V} (huv : T.Adj u v) :
    hT.nearestSubtreeVertex hH u = hT.nearestSubtreeVertex hH v ∨
      H.coe.Adj (hT.nearestSubtreeVertex hH u) (hT.nearestSubtreeVertex hH v) := by
  set pu := hT.nearestSubtreeVertex hH u
  set pv := hT.nearestSubtreeVertex hH v
  have h1 : T.dist u pv.val = T.dist u pu.val + T.dist pu.val pv.val :=
    hT.nearestSubtreeVertex_spec hH u pv
  have h2 : T.dist v pu.val = T.dist v pv.val + T.dist pv.val pu.val :=
    hT.nearestSubtreeVertex_spec hH v pu
  have htri1 : T.dist u pv.val ≤ T.dist u v + T.dist v pv.val := hT.connected.dist_triangle
  have htri2 : T.dist v pu.val ≤ T.dist v u + T.dist u pu.val := hT.connected.dist_triangle
  have huv1 : T.dist u v = 1 := dist_eq_one_iff_adj.mpr huv
  have hvu1 : T.dist v u = 1 := dist_eq_one_iff_adj.mpr huv.symm
  have hcomm : T.dist pv.val pu.val = T.dist pu.val pv.val := dist_comm
  have hle : T.dist pu.val pv.val ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1'
  · exact Or.inl (Subtype.ext (hT.connected.dist_eq_zero_iff.mp h0))
  · refine Or.inr (dist_eq_one_iff_adj.mp ?_)
    rw [hH.dist_coe hT pu pv, h1']

/-- The nearest-point subtree retraction is $1$-Lipschitz (non-expansive). -/
theorem IsTree.dist_nearestSubtreeVertex_le (hT : T.IsTree) {H : T.Subgraph} (hH : H.IsSubtree)
    (u v : V) :
    H.coe.dist (hT.nearestSubtreeVertex hH u) (hT.nearestSubtreeVertex hH v) ≤ T.dist u v := by
  obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist u v
  rw [← hp]
  clear hp
  induction p with
  | nil => simp
  | @cons a b c hab q ih =>
    have hstep : H.coe.dist (hT.nearestSubtreeVertex hH a) (hT.nearestSubtreeVertex hH b) ≤ 1 := by
      rcases hT.nearestSubtreeVertex_eq_or_adj_of_adj hH hab with heq | hadj
      · simp [heq]
      · exact (dist_eq_one_iff_adj.mpr hadj).le
    have htri := hH.isTree.connected.dist_triangle
      (u := hT.nearestSubtreeVertex hH a) (v := hT.nearestSubtreeVertex hH b)
      (w := hT.nearestSubtreeVertex hH c)
    rw [Walk.length_cons]
    omega

end SubtreeRetraction

/-! ### 4. Four-Point Condition and Abstract Two-Sweep Tree Diameter -/

section TwoSweepAbstract

variable {V : Type*} {T : SimpleGraph V}

private lemma IsTree.dist_ordered_on_uniquePath (hT : T.IsTree) {x y p q : V}
    (hp : p ∈ (hT.uniquePath x y).support) (hq : q ∈ (hT.uniquePath x y).support)
    (hle : T.dist x p ≤ T.dist x q) :
    T.dist x p + T.dist p q = T.dist x q ∧ T.dist p q + T.dist q y = T.dist p y := by
  have hpxy := hT.dist_add_dist_eq_of_mem_uniquePath_support hp
  have hqxy := hT.dist_add_dist_eq_of_mem_uniquePath_support hq
  have hp_mem : p ∈ ((hT.uniquePath x q).append (hT.uniquePath q y)).support := by
    rwa [hT.uniquePath_append_of_mem_support hq]
  have hxpq : T.dist x p + T.dist p q = T.dist x q := by
    rcases (Walk.mem_support_append_iff _ _).mp hp_mem with h1 | h2
    · exact hT.dist_add_dist_eq_of_mem_uniquePath_support h1
    · have hqpy := hT.dist_add_dist_eq_of_mem_uniquePath_support h2
      have hcomm : T.dist q p = T.dist p q := dist_comm
      omega
  exact ⟨hxpq, by omega⟩

/-- Combinatorial $0$-hyperbolic four-point condition on any tree:
`T.dist a b + T.dist x y ≤ max (T.dist a x + T.dist b y) (T.dist a y + T.dist b x)`. -/
theorem IsTree.dist_add_dist_le_max (hT : T.IsTree) (a b x y : V) :
    T.dist a b + T.dist x y ≤ max (T.dist a x + T.dist b y) (T.dist a y + T.dist b x) := by
  let H := hT.pathSubgraph x y
  have hH : H.IsSubtree := hT.isSubtree_pathSubgraph x y
  let hx : H.verts := ⟨x, hT.left_mem_verts_pathSubgraph x y⟩
  let hy : H.verts := ⟨y, hT.right_mem_verts_pathSubgraph x y⟩
  set p := hT.nearestSubtreeVertex hH a
  set q := hT.nearestSubtreeVertex hH b
  have hax : T.dist a x = T.dist a p.val + T.dist p.val x := hT.nearestSubtreeVertex_spec hH a hx
  have hay : T.dist a y = T.dist a p.val + T.dist p.val y := hT.nearestSubtreeVertex_spec hH a hy
  have hbx : T.dist b x = T.dist b q.val + T.dist q.val x := hT.nearestSubtreeVertex_spec hH b hx
  have hby : T.dist b y = T.dist b q.val + T.dist q.val y := hT.nearestSubtreeVertex_spec hH b hy
  have hp_supp : p.val ∈ (hT.uniquePath x y).support := hT.mem_verts_pathSubgraph_iff.mp p.property
  have hq_supp : q.val ∈ (hT.uniquePath x y).support := hT.mem_verts_pathSubgraph_iff.mp q.property
  have htri1 : T.dist a b ≤ T.dist a p.val + T.dist p.val b := hT.connected.dist_triangle
  have htri2 : T.dist p.val b ≤ T.dist p.val q.val + T.dist q.val b := hT.connected.dist_triangle
  have hqb : T.dist q.val b = T.dist b q.val := dist_comm
  have hpx : T.dist p.val x = T.dist x p.val := dist_comm
  have hqx : T.dist q.val x = T.dist x q.val := dist_comm
  have hqp : T.dist q.val p.val = T.dist p.val q.val := dist_comm
  have hpxy := hT.dist_add_dist_eq_of_mem_uniquePath_support hp_supp
  have hqxy := hT.dist_add_dist_eq_of_mem_uniquePath_support hq_supp
  rcases le_total (T.dist x p.val) (T.dist x q.val) with hle | hle
  · obtain ⟨h1, h2⟩ := hT.dist_ordered_on_uniquePath hp_supp hq_supp hle
    exact le_trans (by omega : T.dist a b + T.dist x y ≤ T.dist a y + T.dist b x) (le_max_right _ _)
  · obtain ⟨h1, h2⟩ := hT.dist_ordered_on_uniquePath hq_supp hp_supp hle
    exact le_trans (by omega : T.dist a b + T.dist x y ≤ T.dist a x + T.dist b y) (le_max_left _ _)

/-- Abstract two-sweep tree diameter theorem for bounded-diameter trees: if `a` maximizes distance
from an arbitrary root `r`, and `b` maximizes distance from `a`, then `T.dist a b = T.diam`. -/
theorem IsTree.twoSweep_dist_eq_diam_of_ediam_ne_top (hT : T.IsTree) (hed : T.ediam ≠ ⊤)
    {r a b : V} (ha : ∀ v, T.dist r v ≤ T.dist r a) (hb : ∀ v, T.dist a v ≤ T.dist a b) :
    T.dist a b = T.diam := by
  have : Nonempty V := hT.connected.nonempty
  refine le_antisymm (dist_le_diam hed) ?_
  obtain ⟨x, y, hxy⟩ := T.exists_dist_eq_diam
  have h4 := hT.dist_add_dist_le_max r a x y
  have hrx := ha x
  have hry := ha y
  have hax := hb x
  have hay := hb y
  rw [← hxy]
  omega

/-- Abstract two-sweep tree diameter theorem on finite trees: if `a` maximizes distance from `r`
and `b` maximizes distance from `a`, then `T.dist a b = T.diam`. -/
theorem IsTree.twoSweep_dist_eq_diam [Finite V] (hT : T.IsTree) {r a b : V}
    (ha : ∀ v, T.dist r v ≤ T.dist r a) (hb : ∀ v, T.dist a v ≤ T.dist a b) :
    T.dist a b = T.diam := by
  have : Nonempty V := hT.connected.nonempty
  exact hT.twoSweep_dist_eq_diam_of_ediam_ne_top (connected_iff_ediam_ne_top.mp hT.connected) ha hb

end TwoSweepAbstract

/-! ### 5. Concrete Nontrivial Witnesses -/

section Witnesses

/-- Concrete path diameter witness: `(pathGraph 4).diam = 3`. -/
theorem diam_pathGraph_four : (pathGraph 4).diam = 3 := by
  simp

/-- Concrete Cartesian product diameter witness: the $3 \times 4$ grid `pathGraph 3 □ pathGraph 4`
has diameter `5`. -/
theorem diam_piBoxProd_pathGraph_three_four :
    (piBoxProd (fun b : Bool ↦ pathGraph (if b then 3 else 4))).diam = 5 := by
  have hconn : ∀ b : Bool, (pathGraph (if b then 3 else 4)).Connected := by
    intro b; cases b <;> simp
  rw [diam_piBoxProd_of_connected hconn]
  simp

end Witnesses

end SimpleGraph
