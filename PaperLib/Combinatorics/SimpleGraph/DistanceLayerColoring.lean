/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.MetricBall
public import PaperLib.Combinatorics.SimpleGraph.OddGirth

import PaperLib.Combinatorics.SimpleGraph.OddPathCut
import Mathlib.Combinatorics.SimpleGraph.Finsubgraph

/-!
# Distance-Layer Colorings and Odd-Cycle Chromatic Bounds

This module develops chromatic bounds on combinatorial metric spheres `SimpleGraph.metricSphere`
and closed metric balls `SimpleGraph.metricBall` via parity folding, short odd-cycle exclusion,
and the Erdős–Faudree–Rousseau–Schelp (1978) theorem on `C_{2ℓ+1}`-free graphs on arbitrary
(possibly infinite) vertex types.

## Main declarations

* `SimpleGraph.adj_metricSphere_le`, `SimpleGraph.not_adj_metricSphere_of_mod_two_eq`,
  `SimpleGraph.colorable_induce_metricBall_of_forall_metricSphere`,
  `SimpleGraph.colorable_induce_metricBall_of_forall_pos_metricSphere`,
  `SimpleGraph.colorable_of_forall_connectedComponent_exists_metricBall` (and `chromaticNumber`
  forms): distance-layer adjacency constraints and parity folding for metric balls and components.
* `SimpleGraph.forall_odd_isCycle_gt_iff_le_eoddGirth`,
  `SimpleGraph.isIndepSet_metricSphere_of_le_eoddGirth`,
  `SimpleGraph.isBipartite_induce_metricBall_of_le_eoddGirth`,
  `SimpleGraph.cliqueFree_three_iff_forall_isIndepSet_metricSphere_one`,
  `SimpleGraph.isBipartite_induce_metricBall_one_of_cliqueFree_three`:
  independent spheres, bipartite metric balls under odd-girth bounds, and triangle-free spheres.
* `SimpleGraph.colorable_iff_forall_finite_induce`,
  `SimpleGraph.exists_connected_induce_ncard_neighborSet_ge_of_not_colorable`,
  `SimpleGraph.colorable_induce_metricSphere_of_free_cycleGraph`,
  `SimpleGraph.colorable_induce_metricBall_of_free_cycleGraph` (with `_of_forall_isCycle` and
  `chromaticNumber` variants): compactness, critical subgraphs, and the
  Erdős–Faudree–Rousseau–Schelp `(2 * ℓ - 1)` sphere and `(4 * ℓ - 2)` ball chromatic bounds.
* `SimpleGraph.not_cycleGraph_isContained_top_fin_two_mul`,
  `SimpleGraph.chromaticNumber_induce_metricSphere_top_fin_two_mul_one`,
  `SimpleGraph.cycleGraph_five_free_top_fin_four`,
  `SimpleGraph.chromaticNumber_induce_metricSphere_top_fin_four_one`,
  `SimpleGraph.chromaticNumber_induce_metricBall_top_fin_four_two`,
  `SimpleGraph.isBipartite_induce_metricBall_cycleGraph_four`,
  `SimpleGraph.chromaticNumber_induce_metricBall_cycleGraph_four`:
  concrete sharpness witnesses on `K_{2ℓ}`, `K_4`, and `C_4`.

## References

* Maria Axenovich, Wouter Cames van Batenburg, Oliver Janzer, Lukas Michel, Mathieu Rundström,
  *An improved upper bound for the multicolour Ramsey number of odd cycles*, arXiv:2510.17981
  (2025) (source licensed under CC BY 4.0).
-/

namespace SimpleGraph

/-! ### 1. Distance-Sphere Adjacency and Parity Folding of Metric Balls -/

section ParityFolding

variable {V : Type*} {G : SimpleGraph V}

private lemma coloring_ne_of_eq_rad {v : V} {ℓ c : ℕ} {P : ℕ → Prop}
    (col : ∀ i ≤ ℓ, P i → (G.induce (G.metricSphere v i)).Coloring (Fin c))
    {r₁ r₂ : ℕ} (hr : r₁ = r₂) (h1 : r₁ ≤ ℓ) (h2 : r₂ ≤ ℓ) (p₁ : P r₁) (p₂ : P r₂)
    {x y : V} (hx : x ∈ G.metricSphere v r₁) (hy : y ∈ G.metricSphere v r₂) (hadj : G.Adj x y) :
    col r₁ h1 p₁ ⟨x, hx⟩ ≠ col r₂ h2 p₂ ⟨y, hy⟩ := by
  subst hr; exact (col r₁ h1 p₁).valid (v := ⟨x, hx⟩) (w := ⟨y, hy⟩) (induce_adj.mpr hadj)

public section

/-- Adjacent vertices lying in metric spheres around `v` have radii differing by at most `1`. -/
theorem adj_metricSphere_le {v y z : V} {i j : ℕ} (hadj : G.Adj y z)
    (hy : y ∈ G.metricSphere v i) (hz : z ∈ G.metricSphere v j) :
    i ≤ j + 1 ∧ j ≤ i + 1 := by
  rw [mem_metricSphere_iff] at hy hz
  have hyz : G.edist y z = 1 := edist_eq_one_iff_adj.mpr hadj
  have h1 : (i : ℕ∞) ≤ (j : ℕ∞) + 1 :=
    hy.symm.le.trans (G.edist_triangle.trans_eq (by rw [hz, edist_comm, hyz]))
  have h2 : (j : ℕ∞) ≤ (i : ℕ∞) + 1 :=
    hz.symm.le.trans (G.edist_triangle.trans_eq (by rw [hy, hyz]))
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- Distinct metric spheres of the same radius parity admit no edges between them. -/
theorem not_adj_metricSphere_of_mod_two_eq {v y z : V} {i j : ℕ}
    (hy : y ∈ G.metricSphere v i) (hz : z ∈ G.metricSphere v j)
    (hmod : i % 2 = j % 2) (hne : i ≠ j) : ¬ G.Adj y z := fun hadj ↦ by
  have h := adj_metricSphere_le hadj hy hz; omega

/-- **Parity folding of metric-sphere colorings**: if every even sphere of radius `≤ ℓ` is
`c₀`-colorable and every odd sphere of radius `≤ ℓ` is `c₁`-colorable, then the closed metric ball
`G.metricBall v ℓ` is `(c₀ + c₁)`-colorable. -/
theorem colorable_induce_metricBall_of_forall_metricSphere {v : V} {ℓ c₀ c₁ : ℕ}
    (h₀ : ∀ i ≤ ℓ, i % 2 = 0 → (G.induce (G.metricSphere v i)).Colorable c₀)
    (h₁ : ∀ i ≤ ℓ, i % 2 = 1 → (G.induce (G.metricSphere v i)).Colorable c₁) :
    (G.induce (G.metricBall v ℓ)).Colorable (c₀ + c₁) := by
  classical
  let rad (x : G.metricBall v ℓ) : ℕ := (G.edist v x.val).toNat
  have hrad_le (x : G.metricBall v ℓ) : rad x ≤ ℓ :=
    ENat.toNat_le_of_le_natCast (mem_metricBall_iff.mp x.property)
  have hmem_sphere (x : G.metricBall v ℓ) : x.val ∈ G.metricSphere v (rad x) := by
    have hne : G.edist v x.val ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top ℓ) (mem_metricBall_iff.mp x.property)
    exact mem_metricSphere_iff.mpr (ENat.natCast_toNat hne).symm
  let col₀ : ∀ i ≤ ℓ, i % 2 = 0 → (G.induce (G.metricSphere v i)).Coloring (Fin c₀) :=
    fun i hi hm ↦ (h₀ i hi hm).some
  let col₁ : ∀ i ≤ ℓ, i % 2 = 1 → (G.induce (G.metricSphere v i)).Coloring (Fin c₁) :=
    fun i hi hm ↦ (h₁ i hi hm).some
  refine ⟨Coloring.mk (fun x ↦
    if hm : rad x % 2 = 0 then
      Fin.castAdd c₁ (col₀ (rad x) (hrad_le x) hm ⟨x.val, hmem_sphere x⟩)
    else
      Fin.natAdd c₀ (col₁ (rad x) (hrad_le x) (by omega) ⟨x.val, hmem_sphere x⟩)) ?_⟩
  intro x y hxy
  have hadj : G.Adj x.val y.val := induce_adj.mp hxy
  by_cases hrx : rad x % 2 = 0 <;> by_cases hry : rad y % 2 = 0
  · simp only [hrx, ↓reduceDIte, hry]; intro heq
    have hrad_eq : rad x = rad y := by_contra fun hne ↦
      not_adj_metricSphere_of_mod_two_eq (hmem_sphere x) (hmem_sphere y) (by omega) hne hadj
    exact coloring_ne_of_eq_rad col₀ hrad_eq (hrad_le x) (hrad_le y) hrx hry
      (hmem_sphere x) (hmem_sphere y) hadj (Fin.castAdd_injective c₀ c₁ heq)
  · simp only [hrx, ↓reduceDIte, hry]; intro heq
    have h1 := (col₀ (rad x) (hrad_le x) hrx ⟨x.val, hmem_sphere x⟩).isLt
    have hval := congrArg Fin.val heq; simp only [Fin.val_castAdd, Fin.val_natAdd] at hval; omega
  · simp only [hrx, ↓reduceDIte, hry]; intro heq
    have h1 := (col₀ (rad y) (hrad_le y) hry ⟨y.val, hmem_sphere y⟩).isLt
    have hval := congrArg Fin.val heq; simp only [Fin.val_castAdd, Fin.val_natAdd] at hval; omega
  · simp only [hrx, ↓reduceDIte, hry]; intro heq
    have hrad_eq : rad x = rad y := by_contra fun hne ↦
      not_adj_metricSphere_of_mod_two_eq (hmem_sphere x) (hmem_sphere y) (by omega) hne hadj
    have hcast : col₁ (rad x) (hrad_le x) (by omega) ⟨x.val, hmem_sphere x⟩ =
        col₁ (rad y) (hrad_le y) (by omega) ⟨y.val, hmem_sphere y⟩ := Fin.ext <| by
      have hval := congrArg Fin.val heq; simp only [Fin.val_natAdd] at hval; omega
    exact coloring_ne_of_eq_rad col₁ hrad_eq (hrad_le x) (hrad_le y) (by omega) (by omega)
      (hmem_sphere x) (hmem_sphere y) hadj hcast

/-- Chromatic-number form of parity folding for metric-ball colorings. -/
theorem chromaticNumber_induce_metricBall_le_of_forall_metricSphere {v : V} {ℓ c₀ c₁ : ℕ}
    (h₀ : ∀ i ≤ ℓ, i % 2 = 0 → (G.induce (G.metricSphere v i)).chromaticNumber ≤ c₀)
    (h₁ : ∀ i ≤ ℓ, i % 2 = 1 → (G.induce (G.metricSphere v i)).chromaticNumber ≤ c₁) :
    (G.induce (G.metricBall v ℓ)).chromaticNumber ≤ ((c₀ + c₁ : ℕ) : ℕ∞) := by
  simp_rw [chromaticNumber_le_iff_colorable] at h₀ h₁ ⊢
  exact colorable_induce_metricBall_of_forall_metricSphere h₀ h₁

/-- The radius-`0` metric sphere `{v}` is `1`-colorable. -/
theorem colorable_induce_metricSphere_zero (G : SimpleGraph V) (v : V) :
    (G.induce (G.metricSphere v 0)).Colorable 1 := by
  rw [metricSphere_zero, colorable_one_iff]
  ext ⟨x, hx⟩ ⟨y, hy⟩
  have hx' : x = v := hx; have hy' : y = v := hy
  subst x y; simp

/-- Symmetric parity-folding bound: if `1 ≤ c` and every positive sphere of radius `1 ≤ i ≤ ℓ`
is `c`-colorable, then `G.metricBall v ℓ` is `(2 * c)`-colorable. -/
theorem colorable_induce_metricBall_of_forall_pos_metricSphere {v : V} {ℓ c : ℕ} (hc : 1 ≤ c)
    (hsph : ∀ i, 1 ≤ i → i ≤ ℓ → (G.induce (G.metricSphere v i)).Colorable c) :
    (G.induce (G.metricBall v ℓ)).Colorable (2 * c) := by
  have hfold : (G.induce (G.metricBall v ℓ)).Colorable (c + c) := by
    refine colorable_induce_metricBall_of_forall_metricSphere (fun i hi _ ↦ ?_)
      (fun i hi _ ↦ hsph i (by omega) hi)
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · exact (colorable_induce_metricSphere_zero G v).mono hc
    · exact hsph i hipos hi
  simpa [two_mul] using hfold

/-- Chromatic-number form of the symmetric parity-folding bound on metric balls. -/
theorem chromaticNumber_induce_metricBall_le_of_forall_pos_metricSphere {v : V} {ℓ c : ℕ}
    (hc : 1 ≤ c)
    (hsph : ∀ i, 1 ≤ i → i ≤ ℓ → (G.induce (G.metricSphere v i)).chromaticNumber ≤ c) :
    (G.induce (G.metricBall v ℓ)).chromaticNumber ≤ ((2 * c : ℕ) : ℕ∞) := by
  simp_rw [chromaticNumber_le_iff_colorable] at hsph ⊢
  exact colorable_induce_metricBall_of_forall_pos_metricSphere hc hsph

/-- **Componentwise parity folding under bounded eccentricity**: if `1 ≤ c` and every connected
component `K` of `G` contains a basepoint `v ∈ K.supp` with `K.supp ⊆ G.metricBall v ℓ` whose
metric spheres of radius `1 ≤ i ≤ ℓ` are all `c`-colorable, then `G` is `(2 * c)`-colorable. -/
theorem colorable_of_forall_connectedComponent_exists_metricBall {ℓ c : ℕ} (hc : 1 ≤ c)
    (hcomp : ∀ K : G.ConnectedComponent, ∃ v ∈ K.supp, K.supp ⊆ G.metricBall v ℓ ∧
      ∀ i, 1 ≤ i → i ≤ ℓ → (G.induce (G.metricSphere v i)).Colorable c) :
    G.Colorable (2 * c) :=
  colorable_iff_forall_connectedComponent.mpr fun K ↦ by
    obtain ⟨v, _, hsub, hsph⟩ := hcomp K
    obtain ⟨col⟩ := colorable_induce_metricBall_of_forall_pos_metricSphere hc hsph
    exact ⟨col.comp (induceHomOfLE G hsub).toHom⟩

/-- Chromatic-number form of componentwise parity folding under bounded eccentricity. -/
theorem chromaticNumber_le_of_forall_connectedComponent_exists_metricBall {ℓ c : ℕ} (hc : 1 ≤ c)
    (hcomp : ∀ K : G.ConnectedComponent, ∃ v ∈ K.supp, K.supp ⊆ G.metricBall v ℓ ∧
      ∀ i, 1 ≤ i → i ≤ ℓ → (G.induce (G.metricSphere v i)).chromaticNumber ≤ c) :
    G.chromaticNumber ≤ ((2 * c : ℕ) : ℕ∞) := by
  simp_rw [chromaticNumber_le_iff_colorable] at hcomp ⊢
  exact colorable_of_forall_connectedComponent_exists_metricBall hc hcomp

end

end ParityFolding

/-! ### 2. Short Odd-Cycle Exclusion and Bipartite Metric Balls -/

section OddGirthBalls

variable {V : Type*} {G : SimpleGraph V}

private lemma colorable_one_induce_of_isIndepSet {s : Set V} (hs : G.IsIndepSet s) :
    (G.induce s).Colorable 1 := by
  rw [colorable_one_iff]; ext ⟨x, hx⟩ ⟨y, hy⟩
  simp only [induce_adj, bot_adj, iff_false]
  exact fun hxy ↦ hs hx hy (G.ne_of_adj hxy) hxy

public section

/-- Excluding all simple odd cycles of length at most `2 * ℓ + 1` is equivalent to the extended
odd-girth lower bound `2 * ℓ + 3 ≤ G.eoddGirth`. -/
theorem forall_odd_isCycle_gt_iff_le_eoddGirth {ℓ : ℕ} :
    (∀ (u : V) (w : G.Walk u u), w.IsCycle → Odd w.length → 2 * ℓ + 1 < w.length) ↔
      ((2 * ℓ + 3 : ℕ) : ℕ∞) ≤ G.eoddGirth := by
  rw [le_eoddGirth]
  refine ⟨fun h u w hw hodd ↦ ?_, fun h u w hw hodd ↦ ?_⟩
  · have hlt := h u w hw hodd; obtain ⟨m, hm⟩ := hodd
    exact ENat.natCast_le_natCast.mpr (by omega)
  · have hle : 2 * ℓ + 3 ≤ w.length := by exact_mod_cast h u w hw hodd
    omega

/-- If `G` has no odd simple cycle of length at most `2 * ℓ + 1`, then every metric sphere of
radius `i ≤ ℓ` is an independent set. -/
theorem isIndepSet_metricSphere_of_forall_odd_isCycle {ℓ : ℕ}
    (hcyc : ∀ (u : V) (w : G.Walk u u), w.IsCycle → Odd w.length → 2 * ℓ + 1 < w.length)
    (v : V) {i : ℕ} (hi : i ≤ ℓ) : G.IsIndepSet (G.metricSphere v i) := by
  intro y hy z hz _ hadj
  obtain ⟨p, hp⟩ := exists_walk_of_edist_eq_coe (mem_metricSphere_iff.mp hy)
  obtain ⟨q, hq⟩ := exists_walk_of_edist_eq_coe (mem_metricSphere_iff.mp hz)
  let w : G.Walk v v := p.append (Walk.cons hadj q.reverse)
  have hlen : w.length = 2 * i + 1 := by
    simp only [w, Walk.length_append, Walk.length_cons, Walk.length_reverse, hp, hq]; omega
  obtain ⟨_, c, hc, hcodd, hcle, _⟩ := w.exists_isCycle_odd_length_le ⟨i, by omega⟩
  have hlt := hcyc _ c hc hcodd; omega

/-- If `(2 * ℓ + 3 : ℕ∞) ≤ G.eoddGirth`, then every metric sphere of radius `i ≤ ℓ` is an
independent set. -/
theorem isIndepSet_metricSphere_of_le_eoddGirth {ℓ : ℕ}
    (hg : ((2 * ℓ + 3 : ℕ) : ℕ∞) ≤ G.eoddGirth) (v : V) {i : ℕ} (hi : i ≤ ℓ) :
    G.IsIndepSet (G.metricSphere v i) :=
  isIndepSet_metricSphere_of_forall_odd_isCycle
    (forall_odd_isCycle_gt_iff_le_eoddGirth.mpr hg) v hi

/-- If `(2 * ℓ + 3 : ℕ∞) ≤ G.eoddGirth`, then every metric sphere of radius `i ≤ ℓ` is
`1`-colorable. -/
theorem colorable_one_induce_metricSphere_of_le_eoddGirth {ℓ : ℕ}
    (hg : ((2 * ℓ + 3 : ℕ) : ℕ∞) ≤ G.eoddGirth) (v : V) {i : ℕ} (hi : i ≤ ℓ) :
    (G.induce (G.metricSphere v i)).Colorable 1 :=
  colorable_one_induce_of_isIndepSet (isIndepSet_metricSphere_of_le_eoddGirth hg v hi)

/-- If `G` contains no odd simple cycle of length at most `2 * ℓ + 1`, then every closed metric
ball of radius `ℓ` induces a bipartite subgraph. -/
theorem isBipartite_induce_metricBall_of_forall_odd_isCycle {ℓ : ℕ}
    (hcyc : ∀ (u : V) (w : G.Walk u u), w.IsCycle → Odd w.length → 2 * ℓ + 1 < w.length)
    (v : V) : (G.induce (G.metricBall v ℓ)).IsBipartite :=
  colorable_induce_metricBall_of_forall_metricSphere
    (fun _ hi _ ↦ colorable_one_induce_of_isIndepSet
      (isIndepSet_metricSphere_of_forall_odd_isCycle hcyc v hi))
    (fun _ hi _ ↦ colorable_one_induce_of_isIndepSet
      (isIndepSet_metricSphere_of_forall_odd_isCycle hcyc v hi))

/-- If `(2 * ℓ + 3 : ℕ∞) ≤ G.eoddGirth`, then every closed metric ball of radius `ℓ` induces a
bipartite subgraph. -/
theorem isBipartite_induce_metricBall_of_le_eoddGirth {ℓ : ℕ}
    (hg : ((2 * ℓ + 3 : ℕ) : ℕ∞) ≤ G.eoddGirth) (v : V) :
    (G.induce (G.metricBall v ℓ)).IsBipartite :=
  isBipartite_induce_metricBall_of_forall_odd_isCycle
    (forall_odd_isCycle_gt_iff_le_eoddGirth.mpr hg) v

/-- Chromatic-number form: if `(2 * ℓ + 3 : ℕ∞) ≤ G.eoddGirth`, then every closed metric ball of
radius `ℓ` has chromatic number at most `2`. -/
theorem chromaticNumber_induce_metricBall_le_two_of_le_eoddGirth {ℓ : ℕ}
    (hg : ((2 * ℓ + 3 : ℕ) : ℕ∞) ≤ G.eoddGirth) (v : V) :
    (G.induce (G.metricBall v ℓ)).chromaticNumber ≤ 2 :=
  chromaticNumber_le_two_iff_isBipartite.mpr (isBipartite_induce_metricBall_of_le_eoddGirth hg v)

/-- A simple graph is triangle-free if and only if every unit metric sphere `G.metricSphere v 1`
is an independent set. -/
theorem cliqueFree_three_iff_forall_isIndepSet_metricSphere_one :
    G.CliqueFree 3 ↔ ∀ v : V, G.IsIndepSet (G.metricSphere v 1) := by
  classical
  refine ⟨fun hcf v ↦ isIndepSet_metricSphere_of_le_eoddGirth
      (by simpa using cliqueFree_three_iff_five_le_eoddGirth.mp hcf) v le_rfl, fun hsph s hs ↦ ?_⟩
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := is3Clique_iff.mp hs
  exact hsph a (mem_metricSphere_iff.mpr (edist_eq_one_iff_adj.mpr hab))
    (mem_metricSphere_iff.mpr (edist_eq_one_iff_adj.mpr hac)) (G.ne_of_adj hbc) hbc

/-- Every closed `1`-ball in a triangle-free simple graph induces a bipartite subgraph. -/
theorem isBipartite_induce_metricBall_one_of_cliqueFree_three (h : G.CliqueFree 3) (v : V) :
    (G.induce (G.metricBall v 1)).IsBipartite :=
  isBipartite_induce_metricBall_of_le_eoddGirth
    (by simpa using cliqueFree_three_iff_five_le_eoddGirth.mp h) v

end

end OddGirthBalls

/-! ### 3. Cycle-Graph Containment, Compactness, and Erdős–Faudree–Rousseau–Schelp -/

section EFRS

variable {V : Type*} {G : SimpleGraph V}

public section

/-- **De Bruijn–Erdős compactness for finite colorability**: a simple graph on an arbitrary vertex
type is `c`-colorable if and only if every finite induced subgraph is `c`-colorable. -/
theorem colorable_iff_forall_finite_induce {c : ℕ} :
    G.Colorable c ↔ ∀ S₀ : Set V, S₀.Finite → (G.induce S₀).Colorable c := by
  constructor
  · rintro ⟨col⟩ S₀ _
    exact ⟨col.comp (Embedding.induce S₀).toHom⟩
  · intro hfin
    refine nonempty_hom_of_forall_finite_subgraph_hom fun G' hG' ↦ ?_
    let f : G'.coe →g G.induce G'.verts := ⟨id, fun hadj ↦ G'.adj_sub hadj⟩
    exact (hfin G'.verts hG').some.comp f

/-- **Szekeres–Wilf critical subgraph extraction**: every finite simple graph that is not
`c`-colorable contains a nonempty subset `W` whose induced subgraph is connected, not
`c`-colorable, and has minimum degree at least `c`. -/
theorem exists_connected_induce_ncard_neighborSet_ge_of_not_colorable [Finite V] {c : ℕ}
    (hnc : ¬ G.Colorable c) :
    ∃ W : Set V, W.Nonempty ∧ (G.induce W).Connected ∧ ¬ (G.induce W).Colorable c ∧
      ∀ w : W, c ≤ ((G.induce W).neighborSet w).ncard := by
  classical
  let S : Set ℕ := {n | ∃ W : Set V, W.ncard = n ∧ ¬ (G.induce W).Colorable c}
  have hS_ne : S.Nonempty := ⟨(Set.univ : Set V).ncard, Set.univ, rfl,
    fun ⟨col⟩ ↦ hnc ⟨col.comp (induceUnivIso G).symm.toHom⟩⟩
  obtain ⟨W, hWcard, hWnc⟩ := Nat.sInf_mem hS_ne
  have hmin : ∀ U : Set V, U.ncard < W.ncard → (G.induce U).Colorable c := fun U hlt ↦
    by_contra fun hUnc ↦ by have hle : sInf S ≤ U.ncard := Nat.sInf_le ⟨U, rfl, hUnc⟩; omega
  have hWne : W.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne; subst hne
    exact hWnc ⟨Coloring.mk (fun x ↦ False.elim x.property) fun {x} ↦ False.elim x.property⟩
  have hWconn : (G.induce W).Connected := by
    by_contra hnot_conn
    rw [colorable_iff_forall_connectedComponent] at hWnc; push Not at hWnc
    obtain ⟨K, hKnc⟩ := hWnc
    have hK_strict : (Subtype.val '' K.supp : Set V) ⊂ W := by
      refine ⟨fun _ ⟨u, _, hu⟩ ↦ hu ▸ u.property, fun hsub ↦ hnot_conn ?_⟩
      have : Nonempty W := hWne.to_subtype
      refine ⟨fun u v ↦ ?_⟩
      have hu : u ∈ K.supp := by obtain ⟨x, hx, hxu⟩ := hsub u.property; exact Subtype.ext hxu ▸ hx
      have hv : v ∈ K.supp := by obtain ⟨y, hy, hyv⟩ := hsub v.property; exact Subtype.ext hyv ▸ hy
      exact ConnectedComponent.exact (hu.trans hv.symm)
    obtain ⟨col⟩ := hmin _ (Set.ncard_lt_ncard hK_strict (Set.toFinite W))
    exact hKnc
      ⟨Coloring.mk (fun u ↦ col ⟨u.val.val, ⟨u.val, u.property, rfl⟩⟩) fun huv ↦ col.valid huv⟩
  have hWdeg : ∀ w : W, c ≤ ((G.induce W).neighborSet w).ncard := by
    intro w; by_contra hlt_c; push Not at hlt_c
    have hcard_del : (W \ {w.val}).ncard < W.ncard := by
      have h1 := Set.ncard_sdiff_singleton_add_one w.property; omega
    obtain ⟨col⟩ := hmin (W \ {w.val}) hcard_del
    let img : Set (Fin c) :=
      (fun u : W ↦ if h : u.val ≠ w.val then col ⟨u.val, u.property, h⟩ else ⟨0, by omega⟩) ''
        (G.induce W).neighborSet w
    have himg_lt : img.ncard < (Set.univ : Set (Fin c)).ncard := by
      calc img.ncard ≤ ((G.induce W).neighborSet w).ncard := Set.ncard_image_le (Set.toFinite _)
        _ < c := hlt_c
        _ = (Set.univ : Set (Fin c)).ncard := by simp
    obtain ⟨c₀, -, hc₀⟩ :=
      Set.not_subset.mp fun hsub ↦ himg_lt.not_ge (Set.ncard_le_ncard hsub)
    refine hWnc
      ⟨Coloring.mk (fun u : W ↦ if h : u.val = w.val then c₀ else col ⟨u.val, u.property, h⟩) ?_⟩
    intro x y hxy
    have hne_xy : x.val ≠ y.val := G.ne_of_adj (induce_adj.mp hxy)
    by_cases hx : x.val = w.val
    · have hy : y.val ≠ w.val := fun hyw ↦ hne_xy (hx.trans hyw.symm)
      simp only [hx, ↓reduceDIte, hy]
      exact fun heq ↦ hc₀ ⟨y, (Subtype.ext hx : x = w) ▸ hxy, by simp [hy, heq]⟩
    · by_cases hy : y.val = w.val
      · simp only [hx, ↓reduceDIte, hy]
        exact fun heq ↦ hc₀ ⟨x, (Subtype.ext hy : y = w) ▸ hxy.symm, by simp [hx, heq]⟩
      · simp only [hx, ↓reduceDIte, hy]; exact col.valid hxy
  exact ⟨W, hWne, hWconn, hWnc, hWdeg⟩

end

private lemma exists_finite_connected_subset_of_not_colorable {s : Set V} {c : ℕ}
    (hnc : ¬ (G.induce s).Colorable c) :
    ∃ W : Set V, W ⊆ s ∧ W.Finite ∧ W.Nonempty ∧ (G.induce W).Connected ∧
      ∀ w : W, c ≤ ((G.induce W).neighborSet w).ncard := by
  classical
  rw [colorable_iff_forall_finite_induce] at hnc; push Not at hnc
  obtain ⟨S₀, hS₀_fin, hS₀_nc⟩ := hnc
  let S₁ : Set V := Subtype.val '' S₀
  have hS₁_sub : S₁ ⊆ s := by rintro _ ⟨x, -, rfl⟩; exact x.property
  have : Finite S₁ := (hS₀_fin.image Subtype.val).to_subtype
  have hS₁_nc : ¬ (G.induce S₁).Colorable c := fun ⟨col⟩ ↦
    hS₀_nc ⟨Coloring.mk (fun x ↦ col ⟨x.val.val, ⟨x.val, x.property, rfl⟩⟩) fun hxy ↦ col.valid hxy⟩
  obtain ⟨W₀, hW₀_ne, hW₀_conn, _, hW₀_deg⟩ :=
    exists_connected_induce_ncard_neighborSet_ge_of_not_colorable hS₁_nc
  let W : Set V := Subtype.val '' W₀
  have hWS₁ : W ⊆ S₁ := by rintro _ ⟨x, -, rfl⟩; exact x.property
  have hmem : ∀ y : W, (⟨y.val, hWS₁ y.property⟩ : S₁) ∈ W₀ := fun y ↦ by
    obtain ⟨x, hx, hxy⟩ := y.property; exact (Subtype.ext hxy : x = ⟨y.val, hWS₁ y.property⟩) ▸ hx
  let eW : (G.induce S₁).induce W₀ ≃g G.induce W :=
    { toFun := fun x ↦ ⟨x.val.val, ⟨x.val, x.property, rfl⟩⟩
      invFun := fun y ↦ ⟨⟨y.val, hWS₁ y.property⟩, hmem y⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  refine ⟨W, hWS₁.trans hS₁_sub, (Set.toFinite W₀).image Subtype.val, hW₀_ne.image Subtype.val,
    eW.connected_iff.mp hW₀_conn, fun w ↦ ?_⟩
  have hEq : eW '' ((G.induce S₁).induce W₀).neighborSet (eW.symm w) =
      (G.induce W).neighborSet w := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; have h := eW.map_rel_iff.mpr hx; rwa [eW.apply_symm_apply] at h
    · intro hy
      exact ⟨eW.symm y, eW.map_rel_iff.mp (by rwa [eW.apply_symm_apply, eW.apply_symm_apply]),
        eW.apply_symm_apply y⟩
  rw [← hEq, Set.ncard_image_of_injective _ eW.injective]; exact hW₀_deg (eW.symm w)

private lemma eq_of_mem_metricSphere {v x : V} {a b : ℕ}
    (ha : x ∈ G.metricSphere v a) (hb : x ∈ G.metricSphere v b) : a = b := by
  exact_mod_cast (mem_metricSphere_iff.mp ha).symm.trans (mem_metricSphere_iff.mp hb)

private lemma not_mem_tail_support {a b : V} {p : G.Walk a b} (hp : p.IsPath) :
    a ∉ p.support.tail := by
  cases p with | nil => simp | cons _ _ => exact (List.nodup_cons.mp hp.support_nodup).1

private lemma exists_parent_metricSphere {v u : V} {t : ℕ}
    (hu : u ∈ G.metricSphere v (t + 1)) :
    ∃ u' : V, G.Adj u' u ∧ u' ∈ G.metricSphere v t := by
  obtain ⟨q, hqlen⟩ := exists_walk_of_edist_eq_coe (mem_metricSphere_iff.mp hu)
  have hqnn : ¬ q.Nil := fun hnil ↦ by have h0 := hnil.length_eq_zero; omega
  refine ⟨q.penultimate, q.adj_penultimate hqnn, mem_metricSphere_iff.mpr (le_antisymm ?_ ?_)⟩
  · have hdl : q.dropLast.length = t := by have h := Walk.length_dropLast q; omega
    exact hdl ▸ q.dropLast.edist_le
  · have htri : ((t + 1 : ℕ) : ℕ∞) ≤ G.edist v q.penultimate + 1 :=
      (mem_metricSphere_iff.mp hu).symm.le.trans (G.edist_triangle.trans_eq (by
        rw [edist_eq_one_iff_adj.mpr (q.adj_penultimate hqnn)]))
    cases h : G.edist v q.penultimate with
    | top => exact le_top
    | coe d =>
      rw [h] at htri; have hle_nat : t + 1 ≤ d + 1 := by exact_mod_cast htri
      exact_mod_cast (by omega : t ≤ d)

private lemma exists_parent_map (v : V) (i : ℕ) :
    ∃ parent : V → V,
      (∀ u ∈ G.metricSphere v i, ∀ r ≤ i, parent^[r] u ∈ G.metricSphere v (i - r)) ∧
      (∀ u ∈ G.metricSphere v i, ∀ r < i, G.Adj (parent^[r + 1] u) (parent^[r] u)) := by
  classical
  let parent : V → V := fun u ↦
    if h : ∃ t : ℕ, u ∈ G.metricSphere v (t + 1) then
      (exists_parent_metricSphere h.choose_spec).choose
    else u
  have hstep : ∀ {t : ℕ} {u : V}, u ∈ G.metricSphere v (t + 1) →
      G.Adj (parent u) u ∧ parent u ∈ G.metricSphere v t := fun {t} {u} hu ↦ by
    have hex : ∃ t' : ℕ, u ∈ G.metricSphere v (t' + 1) := ⟨t, hu⟩
    have ht_eq : hex.choose = t := by have h1 := eq_of_mem_metricSphere hex.choose_spec hu; omega
    simpa only [parent, hex, ↓reduceDIte, ht_eq] using
      (exists_parent_metricSphere hex.choose_spec).choose_spec
  have hmem : ∀ u ∈ G.metricSphere v i, ∀ r ≤ i, parent^[r] u ∈ G.metricSphere v (i - r) := by
    intro u hu r; induction r with
    | zero => intro _; simpa using hu
    | succ r ih =>
      intro hr; rw [Function.iterate_succ_apply']
      exact (hstep (show parent^[r] u ∈ G.metricSphere v ((i - (r + 1)) + 1) by
        simpa [show i - (r + 1) + 1 = i - r by omega] using ih (by omega))).2
  refine ⟨parent, hmem, fun u hu r hr ↦ ?_⟩
  rw [Function.iterate_succ_apply']
  exact (hstep (show parent^[r] u ∈ G.metricSphere v ((i - (r + 1)) + 1) by
    simpa [show i - (r + 1) + 1 = i - r by omega] using hmem u hu r (by omega))).1

private def parentDownWalk (parent : V → V) {v : V} {i : ℕ}
    (hadj : ∀ u ∈ G.metricSphere v i, ∀ r < i, G.Adj (parent^[r + 1] u) (parent^[r] u))
    (u : V) (hu : u ∈ G.metricSphere v i) : (r : ℕ) → r ≤ i → G.Walk (parent^[r] u) u
  | 0, _ => Walk.nil
  | r + 1, hr => Walk.cons (hadj u hu r (by omega)) (parentDownWalk parent hadj u hu r (by omega))

private lemma parentDownWalk_length (parent : V → V) {v : V} {i : ℕ}
    (hadj : ∀ u ∈ G.metricSphere v i, ∀ r < i, G.Adj (parent^[r + 1] u) (parent^[r] u))
    (u : V) (hu : u ∈ G.metricSphere v i) (r : ℕ) (hr : r ≤ i) :
    (parentDownWalk parent hadj u hu r hr).length = r := by
  induction r with | zero => rfl | succ r ih => rw [parentDownWalk, Walk.length_cons, ih (by omega)]

private lemma mem_parentDownWalk_support (parent : V → V) {v : V} {i : ℕ}
    (hadj : ∀ u ∈ G.metricSphere v i, ∀ r < i, G.Adj (parent^[r + 1] u) (parent^[r] u))
    (u : V) (hu : u ∈ G.metricSphere v i) (r : ℕ) (hr : r ≤ i) {x : V} :
    x ∈ (parentDownWalk parent hadj u hu r hr).support ↔ ∃ j ≤ r, x = parent^[j] u := by
  induction r with
  | zero => simp [parentDownWalk]
  | succ r ih =>
    simp only [parentDownWalk, Walk.support_cons, List.mem_cons, ih (by omega)]
    refine ⟨?_, fun ⟨j, hj, hx⟩ ↦ (eq_or_lt_of_le hj).elim (fun h ↦ Or.inl (h ▸ hx))
      fun h ↦ Or.inr ⟨j, Nat.lt_succ_iff.mp h, hx⟩⟩
    rintro (rfl | ⟨j, hj, rfl⟩)
    · exact ⟨r + 1, le_rfl, rfl⟩
    · exact ⟨j, Nat.le_succ_of_le hj, rfl⟩

private lemma parentDownWalk_isPath (parent : V → V) {v : V} {i : ℕ}
    (hmem : ∀ u ∈ G.metricSphere v i, ∀ r ≤ i, parent^[r] u ∈ G.metricSphere v (i - r))
    (hadj : ∀ u ∈ G.metricSphere v i, ∀ r < i, G.Adj (parent^[r + 1] u) (parent^[r] u))
    (u : V) (hu : u ∈ G.metricSphere v i) (r : ℕ) (hr : r ≤ i) :
    (parentDownWalk parent hadj u hu r hr).IsPath := by
  induction r with
  | zero => exact Walk.IsPath.nil
  | succ r ih =>
    refine (ih (by omega)).cons fun hsup ↦ ?_
    obtain ⟨j, hj, heq⟩ := (mem_parentDownWalk_support parent hadj u hu r (by omega)).mp hsup
    have hnat := eq_of_mem_metricSphere (heq ▸ hmem u hu (r + 1) hr) (hmem u hu j (by omega)); omega

public section

/-- **Erdős–Faudree–Rousseau–Schelp sphere colorability**: if `1 ≤ ℓ` and `G` (on an arbitrary,
possibly infinite vertex type) contains no simple cycle of length `2 * ℓ + 1`, then every metric
sphere `G.metricSphere v i` with `1 ≤ i ≤ ℓ` is `(2 * ℓ - 1)`-colorable. -/
theorem colorable_induce_metricSphere_of_forall_isCycle {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hcyc : ∀ (u : V) (w : G.Walk u u), w.IsCycle → w.length ≠ 2 * ℓ + 1)
    (v : V) {i : ℕ} (hi1 : 1 ≤ i) (hiℓ : i ≤ ℓ) :
    (G.induce (G.metricSphere v i)).Colorable (2 * ℓ - 1) := by
  classical
  have h2ℓ_pos : 1 ≤ 2 * ℓ - 1 := by clear hi1 hiℓ; omega
  by_contra hnc
  obtain ⟨W, hW_sub, hW_fin, hW_ne, hW_conn, hW_deg⟩ :=
    exists_finite_connected_subset_of_not_colorable hnc
  have : Finite W := hW_fin.to_subtype
  have hW_nontriv : ∃ a ∈ W, ∃ b ∈ W, a ≠ b := by
    obtain ⟨w₀, hw₀⟩ := hW_ne
    obtain ⟨u, hu⟩ := (Set.ncard_pos (Set.toFinite _)).mp
      (lt_of_lt_of_le (by omega) (hW_deg ⟨w₀, hw₀⟩))
    exact ⟨w₀, hw₀, u.val, u.property, G.ne_of_adj (induce_adj.mp hu)⟩
  obtain ⟨parent, hiter_mem, hiter_adj⟩ := exists_parent_map (G := G) v i
  let Const : Set ℕ := {r : ℕ | ∀ a ∈ W, ∀ b ∈ W, parent^[r] a = parent^[r] b}
  have hi_mem : i ∈ Const := fun a ha b hb ↦ by
    have ha0 : parent^[i] a = v := by
      have h := hiter_mem a (hW_sub ha) i le_rfl; rwa [Nat.sub_self, metricSphere_zero] at h
    have hb0 : parent^[i] b = v := by
      have h := hiter_mem b (hW_sub hb) i le_rfl; rwa [Nat.sub_self, metricSphere_zero] at h
    exact ha0.trans hb0.symm
  let s := sInf Const
  have hs_le : s ≤ i := Nat.sInf_le hi_mem
  have hs_const : ∀ a ∈ W, ∀ b ∈ W, parent^[s] a = parent^[s] b := Nat.sInf_mem ⟨i, hi_mem⟩
  have hs_pos : 1 ≤ s := by_contra fun hs0 ↦ by
    obtain ⟨a, ha, b, hb, hab⟩ := hW_nontriv
    have heq := hs_const a ha b hb; rw [show s = 0 by omega] at heq; exact hab heq
  have hnot_const : ∃ a ∈ W, ∃ b ∈ W, parent^[s - 1] a ≠ parent^[s - 1] b := by
    by_contra hall; push Not at hall
    exact Nat.not_lt.mpr (Nat.sInf_le (show s - 1 ∈ Const from hall)) (by omega)
  obtain ⟨w₁, hw₁, w₂, hw₂, hne_w⟩ := hnot_const
  let R : Set W := {w : W | parent^[s - 1] w.val = parent^[s - 1] w₁}
  let S : Set W := {w : W | parent^[s - 1] w.val ≠ parent^[s - 1] w₁}
  let k : ℕ := 2 * ℓ + 1 - 2 * s
  obtain ⟨r, hrR, t, htS, P, hP_path, hP_len⟩ :=
    hW_conn.exists_isPath_length_odd_between (k := k) ⟨ℓ - s, by omega⟩
      (fun w ↦ (by omega : k ≤ 2 * ℓ - 1).trans (hW_deg w)) (R := R) (S := S)
      (by ext w; simp [R, S, em]) (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2 h1)
      ⟨⟨w₁, hw₁⟩, rfl⟩ ⟨⟨w₂, hw₂⟩, hne_w.symm⟩
  let homW : G.induce W →g G := (Embedding.induce W).toHom
  let P' : G.Walk r.val t.val := P.map homW
  have hP'_path : P'.IsPath := hP_path.map Subtype.val_injective
  have hP'_len : P'.length = k := (Walk.length_map _ _).trans hP_len
  have hP'_mem : ∀ x ∈ P'.support, x ∈ G.metricSphere v i := fun x hx ↦ by
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp (P.support_map (f := homW) ▸ hx); exact hW_sub y.property
  let z : V := parent^[s] r.val
  have htz : parent^[s] t.val = z := hs_const t.val t.property r.val r.property
  have hdisj_anc : ∀ a ≤ s - 1, ∀ b ≤ s, 1 ≤ b → parent^[a] r.val ≠ parent^[b] t.val := by
    intro a ha b hb hb1 heq
    have hnat := eq_of_mem_metricSphere (heq ▸ hiter_mem r.val (hW_sub r.property) a (by omega))
      (hiter_mem t.val (hW_sub t.property) b (by omega))
    have hab : a = b := by omega
    subst hab
    have hstep := congrArg (parent^[s - 1 - a]) heq
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
      show s - 1 - a + a = s - 1 by omega] at hstep
    exact htS (hstep.symm.trans hrR)
  let q₁ := parentDownWalk parent hiter_adj r.val (hW_sub r.property) (s - 1) (by omega)
  let q₂ : G.Walk t.val z :=
    (parentDownWalk parent hiter_adj t.val (hW_sub t.property) s hs_le).reverse.copy rfl htz
  have hq₁_path : q₁.IsPath :=
    parentDownWalk_isPath parent hiter_mem hiter_adj r.val (hW_sub r.property) (s - 1) (by omega)
  have hq₂_path : q₂.IsPath := (Walk.isPath_copy _ _ _).mpr
    (parentDownWalk_isPath parent hiter_mem hiter_adj t.val (hW_sub t.property) s hs_le).reverse
  have hq₂_tail_mem : ∀ x ∈ q₂.support.tail, ∃ b ≤ s, 1 ≤ b ∧ x = parent^[b] t.val := by
    intro x hx
    have hmem_q₂ : x ∈ q₂.support := List.mem_of_mem_tail hx
    rw [Walk.support_copy, Walk.support_reverse, List.mem_reverse,
      mem_parentDownWalk_support] at hmem_q₂
    obtain ⟨b, hb, rfl⟩ := hmem_q₂
    exact (Nat.eq_zero_or_pos b).elim (fun hb0 ↦ False.elim (not_mem_tail_support hq₂_path
      (by simpa [hb0] using hx))) fun hbpos ↦ ⟨b, hb, hbpos, rfl⟩
  have hP'q₂_path : (P'.append q₂).IsPath := by
    rw [Walk.isPath_append]
    refine ⟨hP'_path, hq₂_path.tail, fun x hx₁ hx₂ ↦ ?_⟩
    obtain ⟨b, hb, hb1, rfl⟩ := hq₂_tail_mem x hx₂
    have hnat :=
      eq_of_mem_metricSphere (hP'_mem _ hx₁) (hiter_mem t.val (hW_sub t.property) b (by omega))
    omega
  have htail_path : (q₁.append (P'.append q₂)).IsPath := by
    rw [Walk.isPath_append]
    refine ⟨hq₁_path, hP'q₂_path.tail, fun x hx₁ hx₂ ↦ ?_⟩
    obtain ⟨a, ha, rfl⟩ := (mem_parentDownWalk_support parent hiter_adj r.val (hW_sub r.property)
      (s - 1) (by omega)).mp hx₁
    rw [Walk.support_append, List.tail_append_of_ne_nil (Walk.support_ne_nil P'),
      List.mem_append] at hx₂
    rcases hx₂ with hxP | hxq₂
    · rcases Nat.eq_zero_or_pos a with rfl | hapos
      · exact not_mem_tail_support hP'_path hxP
      · have hnat := eq_of_mem_metricSphere (hiter_mem r.val (hW_sub r.property) a (by omega))
          (hP'_mem _ (List.mem_of_mem_tail hxP)); omega
    · obtain ⟨b, hb, hb1, heq⟩ := hq₂_tail_mem _ hxq₂; exact hdisj_anc a ha b hb hb1 heq
  have hadj_z : G.Adj z (parent^[s - 1] r.val) := by
    simpa [z, show s - 1 + 1 = s by omega] using
      hiter_adj r.val (hW_sub r.property) (s - 1) (by omega)
  let cyc : G.Walk z z := Walk.cons hadj_z (q₁.append (P'.append q₂))
  have hcyc_len : cyc.length = 2 * ℓ + 1 := by
    simp only [cyc, q₁, q₂, Walk.length_cons, Walk.length_append, Walk.length_copy,
      Walk.length_reverse, parentDownWalk_length, hP'_len]; omega
  exact hcyc z cyc
    (Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨by simpa [cyc] using htail_path, by omega⟩)
    hcyc_len

/-- Chromatic-number form of Erdős–Faudree–Rousseau–Schelp sphere colorability. -/
theorem chromaticNumber_induce_metricSphere_le_of_forall_isCycle {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hcyc : ∀ (u : V) (w : G.Walk u u), w.IsCycle → w.length ≠ 2 * ℓ + 1)
    (v : V) {i : ℕ} (hi1 : 1 ≤ i) (hiℓ : i ≤ ℓ) :
    (G.induce (G.metricSphere v i)).chromaticNumber ≤ ((2 * ℓ - 1 : ℕ) : ℕ∞) :=
  chromaticNumber_le_iff_colorable.mpr
    (colorable_induce_metricSphere_of_forall_isCycle hℓ hcyc v hi1 hiℓ)

/-- **Erdős–Faudree–Rousseau–Schelp sphere colorability (`C_{2ℓ+1}`-free form)**: if `1 ≤ ℓ` and
`G` contains no subgraph copy of `cycleGraph (2 * ℓ + 1)`, then every metric sphere
`G.metricSphere v i` with `1 ≤ i ≤ ℓ` is `(2 * ℓ - 1)`-colorable. -/
theorem colorable_induce_metricSphere_of_free_cycleGraph {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hfree : ¬ (cycleGraph (2 * ℓ + 1) ⊑ G)) (v : V) {i : ℕ} (hi1 : 1 ≤ i) (hiℓ : i ≤ ℓ) :
    (G.induce (G.metricSphere v i)).Colorable (2 * ℓ - 1) :=
  colorable_induce_metricSphere_of_forall_isCycle hℓ
    (fun u w hw hlen ↦ hfree ((cycleGraph_isContained_iff (by omega)).mpr ⟨u, w, hw, hlen⟩))
    v hi1 hiℓ

/-- Chromatic-number form of `C_{2ℓ+1}`-free sphere colorability. -/
theorem chromaticNumber_induce_metricSphere_le_of_free_cycleGraph {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hfree : ¬ (cycleGraph (2 * ℓ + 1) ⊑ G)) (v : V) {i : ℕ} (hi1 : 1 ≤ i) (hiℓ : i ≤ ℓ) :
    (G.induce (G.metricSphere v i)).chromaticNumber ≤ ((2 * ℓ - 1 : ℕ) : ℕ∞) :=
  chromaticNumber_le_iff_colorable.mpr
    (colorable_induce_metricSphere_of_free_cycleGraph hℓ hfree v hi1 hiℓ)

/-- **Erdős–Faudree–Rousseau–Schelp metric-ball colorability**: if `1 ≤ ℓ` and `G` contains no
simple cycle of length `2 * ℓ + 1`, then every closed metric ball `G.metricBall v ℓ` is
`(4 * ℓ - 2)`-colorable. -/
theorem colorable_induce_metricBall_of_forall_isCycle {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hcyc : ∀ (u : V) (w : G.Walk u u), w.IsCycle → w.length ≠ 2 * ℓ + 1) (v : V) :
    (G.induce (G.metricBall v ℓ)).Colorable (4 * ℓ - 2) := by
  have hcol := colorable_induce_metricBall_of_forall_pos_metricSphere (v := v) (ℓ := ℓ)
    (c := 2 * ℓ - 1) (by omega)
    fun i hi1 hiℓ ↦ colorable_induce_metricSphere_of_forall_isCycle hℓ hcyc v hi1 hiℓ
  rwa [show 2 * (2 * ℓ - 1) = 4 * ℓ - 2 by omega] at hcol

/-- Chromatic-number form of Erdős–Faudree–Rousseau–Schelp metric-ball colorability. -/
theorem chromaticNumber_induce_metricBall_le_of_forall_isCycle {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hcyc : ∀ (u : V) (w : G.Walk u u), w.IsCycle → w.length ≠ 2 * ℓ + 1) (v : V) :
    (G.induce (G.metricBall v ℓ)).chromaticNumber ≤ ((4 * ℓ - 2 : ℕ) : ℕ∞) :=
  chromaticNumber_le_iff_colorable.mpr (colorable_induce_metricBall_of_forall_isCycle hℓ hcyc v)

/-- **Erdős–Faudree–Rousseau–Schelp metric-ball colorability (`C_{2ℓ+1}`-free form)**: if `1 ≤ ℓ`
and `G` contains no subgraph copy of `cycleGraph (2 * ℓ + 1)`, then every closed metric ball
`G.metricBall v ℓ` is `(4 * ℓ - 2)`-colorable. -/
theorem colorable_induce_metricBall_of_free_cycleGraph {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hfree : ¬ (cycleGraph (2 * ℓ + 1) ⊑ G)) (v : V) :
    (G.induce (G.metricBall v ℓ)).Colorable (4 * ℓ - 2) :=
  colorable_induce_metricBall_of_forall_isCycle hℓ
    (fun u w hw hlen ↦ hfree ((cycleGraph_isContained_iff (by omega)).mpr ⟨u, w, hw, hlen⟩)) v

/-- Chromatic-number form of `C_{2ℓ+1}`-free metric-ball colorability. -/
theorem chromaticNumber_induce_metricBall_le_of_free_cycleGraph {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hfree : ¬ (cycleGraph (2 * ℓ + 1) ⊑ G)) (v : V) :
    (G.induce (G.metricBall v ℓ)).chromaticNumber ≤ ((4 * ℓ - 2 : ℕ) : ℕ∞) :=
  chromaticNumber_le_iff_colorable.mpr (colorable_induce_metricBall_of_free_cycleGraph hℓ hfree v)

end

end EFRS

/-! ### 4. Concrete Sharpness Witnesses -/

section SharpnessWitnesses

public section

/-- The complete graph `K_{2ℓ}` on `Fin (2 * ℓ)` is `C_{2ℓ+1}`-free for every `ℓ : ℕ`. -/
theorem not_cycleGraph_isContained_top_fin_two_mul (ℓ : ℕ) :
    ¬ (cycleGraph (2 * ℓ + 1) ⊑ (⊤ : SimpleGraph (Fin (2 * ℓ)))) := by
  rintro ⟨f⟩
  have hle := Fintype.card_le_of_injective f f.injective
  simp only [Fintype.card_fin] at hle; omega

/-- General tightness of the `(2 * ℓ - 1)` sphere chromatic bound: in the `C_{2ℓ+1}`-free complete
graph `⊤ : SimpleGraph (Fin (2 * ℓ))`, every unit sphere `metricSphere v 1` induces a complete
graph on `2 * ℓ - 1` vertices and therefore has chromatic number exactly `2 * ℓ - 1`. -/
theorem chromaticNumber_induce_metricSphere_top_fin_two_mul_one {ℓ : ℕ} (v : Fin (2 * ℓ)) :
    ((⊤ : SimpleGraph (Fin (2 * ℓ))).induce
      ((⊤ : SimpleGraph (Fin (2 * ℓ))).metricSphere v 1)).chromaticNumber =
      ((2 * ℓ - 1 : ℕ) : ℕ∞) := by
  have hsphere :
      (⊤ : SimpleGraph (Fin (2 * ℓ))).metricSphere v 1 = ({v}ᶜ : Set (Fin (2 * ℓ))) := by
    ext u
    rw [mem_metricSphere_iff, Nat.cast_one, Set.mem_compl_iff, Set.mem_singleton_iff,
      edist_eq_one_iff_adj, top_adj, ne_comm]
  have hind : (⊤ : SimpleGraph (Fin (2 * ℓ))).induce
      ((⊤ : SimpleGraph (Fin (2 * ℓ))).metricSphere v 1) = ⊤ := by
    ext x y; simp only [induce_adj, top_adj, ne_eq, Subtype.ext_iff]
  rw [hind, chromaticNumber_top_eq_enat_card, ENat.card_coe_set_eq, hsphere,
    ← (Set.toFinite ({v}ᶜ : Set (Fin (2 * ℓ)))).cast_ncard_eq, ← Finset.coe_singleton,
    ← Finset.coe_compl, Set.ncard_coe_finset, Finset.card_compl, Finset.card_singleton,
    Fintype.card_fin]

/-- The complete graph `K_4` on `Fin 4` is `C_5`-free. -/
theorem cycleGraph_five_free_top_fin_four :
    ¬ (cycleGraph 5 ⊑ (⊤ : SimpleGraph (Fin 4))) :=
  not_cycleGraph_isContained_top_fin_two_mul 2

/-- Every unit sphere in `K_4` induces `K_3` and has chromatic number `3 = 2 * 2 - 1`. -/
theorem chromaticNumber_induce_metricSphere_top_fin_four_one (v : Fin 4) :
    ((⊤ : SimpleGraph (Fin 4)).induce ((⊤ : SimpleGraph (Fin 4)).metricSphere v 1)).chromaticNumber
      = 3 := by
  simpa using chromaticNumber_induce_metricSphere_top_fin_two_mul_one (ℓ := 2) v

/-- Every closed `2`-ball in `K_4` is all of `Fin 4` and has chromatic number `4`. -/
theorem chromaticNumber_induce_metricBall_top_fin_four_two (v : Fin 4) :
    ((⊤ : SimpleGraph (Fin 4)).induce ((⊤ : SimpleGraph (Fin 4)).metricBall v 2)).chromaticNumber
      = 4 := by
  have hball : (⊤ : SimpleGraph (Fin 4)).metricBall v 2 = Set.univ := by
    ext u; simp only [mem_metricBall_iff, Set.mem_univ, iff_true]
    by_cases huv : v = u
    · subst huv; simp
    · rw [edist_eq_one_iff_adj.mpr (by simpa using huv : (⊤ : SimpleGraph (Fin 4)).Adj v u)]
      exact one_le_two
  have hind : (⊤ : SimpleGraph (Fin 4)).induce ((⊤ : SimpleGraph (Fin 4)).metricBall v 2) = ⊤ := by
    ext x y; simp only [induce_adj, top_adj, ne_eq, Subtype.ext_iff]
  rw [hind, chromaticNumber_top_eq_enat_card, ENat.card_coe_set_eq, hball, Set.encard_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin]; rfl

/-- Every closed `1`-ball in `C_4` induces a bipartite subgraph. -/
theorem isBipartite_induce_metricBall_cycleGraph_four (v : Fin 4) :
    ((cycleGraph 4).induce ((cycleGraph 4).metricBall v 1)).IsBipartite :=
  isBipartite_induce_metricBall_of_le_eoddGirth (by simp [eoddGirth_cycleGraph_four]) v

/-- Every closed `1`-ball in `C_4` has chromatic number exactly `2`. -/
theorem chromaticNumber_induce_metricBall_cycleGraph_four (v : Fin 4) :
    ((cycleGraph 4).induce ((cycleGraph 4).metricBall v 1)).chromaticNumber = 2 := by
  refine le_antisymm
    (chromaticNumber_le_two_iff_isBipartite.mpr
      (isBipartite_induce_metricBall_cycleGraph_four v)) ?_
  have hadj : (cycleGraph 4).Adj v (v + 1) := by rw [cycleGraph_adj]; right; simp
  have hv_mem : v ∈ (cycleGraph 4).metricBall v 1 := self_mem_metricBall (cycleGraph 4) v 1
  have hv1_mem : v + 1 ∈ (cycleGraph 4).metricBall v 1 :=
    mem_metricBall_iff.mpr (edist_eq_one_iff_adj.mpr hadj).le
  have hnot1 : ¬ ((cycleGraph 4).induce ((cycleGraph 4).metricBall v 1)).Colorable 1 := by
    rintro ⟨col⟩
    exact col.valid (v := ⟨v, hv_mem⟩) (w := ⟨v + 1, hv1_mem⟩) (induce_adj.mpr hadj)
      (Subsingleton.elim _ _)
  exact Order.add_one_le_of_lt (lt_of_not_ge fun hle ↦
    hnot1 (chromaticNumber_le_iff_colorable.mp hle))

end

end SharpnessWitnesses

end SimpleGraph
