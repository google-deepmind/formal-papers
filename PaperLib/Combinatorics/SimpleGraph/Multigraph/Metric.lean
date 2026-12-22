/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import PaperLib.Combinatorics.Graph.Metric
public import PaperLib.Combinatorics.SimpleGraph.MetricBall
public import TauCeti.Combinatorics.Graph.Connectivity.Component

/-!
# Eccentricity, Diameter, Radius, Center, and Set Distance on Multigraphs

This module extends `PaperLib.Combinatorics.Graph.Metric` with global and vertex-level metric
invariants for arbitrary undirected multigraphs `G : Graph α β`:

1. **Path and reachability characterizations of `Graph.edist`**:
   `Graph.edist_eq_top_iff_not_reachable`, `Graph.edist_le_iff_exists_walk`,
   `Graph.edist_le_iff_exists_isPath`, and `Graph.exists_isPath_length_eq_of_edist_eq_coe`.
2. **Eccentricity, diameter, radius, center, and distance to a set**:
   `Graph.eccent`, `Graph.ecc`, `Graph.ediam`, `Graph.diam`, `Graph.eradius`, `Graph.radius`,
   `Graph.center`, and `Graph.edistToSet`, computed over actual vertices `V(G)`, with finite
   connected attainment and `diam ≤ 2 * radius`.
3. **Simple-graph metric bridges**:
   exact agreement of `eccent`, `ediam`, `diam`, `eradius`, `radius`, `center`, and `edistToSet`
   on `Graph.ofSimpleGraph H` with Mathlib's `SimpleGraph` invariants.
4. **Boundary check**:
   empty multigraph diameter `0` and extended radius `⊤` (`Graph.ediam_bot_fin_three_and_eradius`).

## Main declarations

* `Graph.eccent`, `Graph.ecc`, `Graph.ediam`, `Graph.diam`, `Graph.eradius`, `Graph.radius`,
  `Graph.center`, `Graph.edistToSet`.
* `Graph.Connected.eccent_ne_top`, `Graph.Connected.natCast_ecc_eq_eccent`,
  `Graph.Connected.dist_le_ecc`, `Graph.Connected.ecc_le_iff`, `Graph.Connected.exists_dist_eq_ecc`.
* `Graph.Connected.ediam_ne_top`, `Graph.Connected.natCast_diam_eq_ediam`,
  `Graph.Connected.dist_le_diam`, `Graph.Connected.diam_le_iff`,
  `Graph.Connected.exists_dist_eq_diam`.
* `Graph.Connected.natCast_radius_eq_eradius`, `Graph.Connected.radius_le_ecc`,
  `Graph.Connected.radius_le_diam`, `Graph.Connected.ediam_le_two_mul_eradius`,
  `Graph.Connected.diam_le_two_mul_radius`, `Graph.center_nonempty`.
* `Graph.ofSimpleGraph_eccent`, `Graph.ofSimpleGraph_ediam`, `Graph.ofSimpleGraph_diam`,
  `Graph.ofSimpleGraph_eradius`, `Graph.ofSimpleGraph_radius`, `Graph.ofSimpleGraph_center`,
  `Graph.ofSimpleGraph_edistToSet`.

## References

* Jiangdong Ai, Yaojun Chen, Yaokun Feng, Hui Lei, Jifu Lin, et al., *An asymptotically tight
  bound on oriented diameter*, arXiv:2610.09648 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set
open scoped Graph Sym2

universe u v

namespace Graph

section MultigraphInvariants

variable {α : Type u} {β : Type v}
variable {G : Graph α β} {u v : α}

/-- Extended distance is `⊤` if and only if `u` and `v` are not reachable in `G`. -/
theorem edist_eq_top_iff_not_reachable : G.edist u v = ⊤ ↔ ¬ G.Reachable u v :=
  not_ne_iff.symm.trans Graph.edist_ne_top_iff_reachable.not

/-- For `u ∈ V(G)` and `n : ℕ`, `G.edist u v ≤ n` holds if and only if there is a walk from `u`
to `v` of length at most `n`. -/
theorem edist_le_iff_exists_walk (hu : u ∈ V(G)) {n : ℕ} :
    G.edist u v ≤ n ↔ ∃ p : G.Walk u v, p.length ≤ n := by
  refine ⟨fun h ↦ ?_, fun ⟨p, hp⟩ ↦ (Graph.edist_le hu p).trans (Nat.cast_le.mpr hp)⟩
  obtain ⟨p, hp⟩ := Graph.exists_walk_of_edist_ne_top
    (ne_top_of_le_ne_top (ENat.natCast_ne_top n) h)
  exact ⟨p, Nat.cast_le.mp (hp.trans_le h)⟩

/-- For `u ∈ V(G)` and `n : ℕ`, `G.edist u v ≤ n` holds if and only if there is a simple path from
`u` to `v` of length at most `n`. -/
theorem edist_le_iff_exists_isPath (hu : u ∈ V(G)) {n : ℕ} :
    G.edist u v ≤ n ↔ ∃ p : G.Walk u v, p.IsPath ∧ p.length ≤ n := by
  classical
  rw [edist_le_iff_exists_walk hu]
  exact ⟨fun ⟨p, hp⟩ ↦ ⟨p.bypass, p.bypass_isPath, p.length_bypass_le_length.trans hp⟩,
    fun ⟨p, _, hp⟩ ↦ ⟨p, hp⟩⟩

/-- Whenever `G.edist u v = (n : ℕ∞)`, there is a simple path from `u` to `v` of exact length `n`.
-/
theorem exists_isPath_length_eq_of_edist_eq_coe {n : ℕ} (h : G.edist u v = n) :
    ∃ p : G.Walk u v, p.IsPath ∧ p.length = n := by
  have hr : G.Reachable u v :=
    Graph.reachable_of_edist_ne_top (by rw [h]; exact ENat.natCast_ne_top n)
  obtain ⟨p, hp, hlen⟩ := hr.exists_path_of_dist
  have hd : G.dist u v = n := by rw [Graph.dist_def, h, ENat.toNat_natCast]
  exact ⟨p, hp, hlen.trans hd⟩

/-- The extended eccentricity of `u` in `G`, defined as the supremum of `G.edist u v` over
actual vertices `v ∈ V(G)`. -/
noncomputable def eccent (G : Graph α β) (u : α) : ℕ∞ :=
  ⨆ v : V(G), G.edist u v.val

/-- Definitional unfolding of `Graph.eccent`. -/
lemma eccent_def (G : Graph α β) (u : α) : G.eccent u = ⨆ v : V(G), G.edist u v.val := rfl

/-- The extended distance to any actual vertex `v ∈ V(G)` is at most `G.eccent u`. -/
theorem edist_le_eccent {v : V(G)} : G.edist u v.val ≤ G.eccent u :=
  le_iSup (fun w : V(G) ↦ G.edist u w.val) v

/-- Upper-bound characterization of `Graph.eccent`. -/
theorem eccent_le_iff {k : ℕ∞} : G.eccent u ≤ k ↔ ∀ v : V(G), G.edist u v.val ≤ k :=
  iSup_le_iff

/-- On a multigraph with finitely many actual vertices and an actual vertex `u`, `G.eccent u` is
attained at some `v ∈ V(G)`. -/
theorem exists_edist_eq_eccent_of_finite [Finite V(G)] (hu : u ∈ V(G)) :
    ∃ v : V(G), G.edist u v.val = G.eccent u :=
  have : Nonempty V(G) := ⟨⟨u, hu⟩⟩
  exists_eq_ciSup_of_finite

/-- The `ℕ`-valued eccentricity of `u` in `G`, defined as `(G.eccent u).toNat`. -/
noncomputable def ecc (G : Graph α β) (u : α) : ℕ :=
  (G.eccent u).toNat

/-- Definitional unfolding of `Graph.ecc`. -/
lemma ecc_def (G : Graph α β) (u : α) : G.ecc u = (G.eccent u).toNat := rfl

/-- In a finite connected multigraph, every actual vertex has finite extended eccentricity. -/
theorem Connected.eccent_ne_top [Finite V(G)] (hG : G.Connected) {u : α} (hu : u ∈ V(G)) :
    G.eccent u ≠ ⊤ := by
  obtain ⟨v, hv⟩ := G.exists_edist_eq_eccent_of_finite hu
  rw [← hv]
  exact Graph.edist_ne_top_iff_reachable.mpr (hG.reachable hu v.property)

/-- In a finite connected multigraph, `(G.ecc u : ℕ∞) = G.eccent u` for `u ∈ V(G)`. -/
@[grind =]
theorem Connected.natCast_ecc_eq_eccent [Finite V(G)] (hG : G.Connected) {u : α}
    (hu : u ∈ V(G)) : (G.ecc u : ℕ∞) = G.eccent u :=
  ENat.natCast_toNat (hG.eccent_ne_top hu)

/-- In a finite connected multigraph, `G.dist u v ≤ G.ecc u` for `u, v ∈ V(G)`. -/
theorem Connected.dist_le_ecc [Finite V(G)] (hG : G.Connected) {u v : α} (hu : u ∈ V(G))
    (hv : v ∈ V(G)) : G.dist u v ≤ G.ecc u := by
  rw [← Nat.cast_le (α := ℕ∞), (hG.reachable hu hv).coe_dist_eq_edist,
    hG.natCast_ecc_eq_eccent hu]
  exact edist_le_eccent (v := ⟨v, hv⟩)

/-- Upper-bound characterization of `Graph.ecc` in a finite connected multigraph. -/
theorem Connected.ecc_le_iff [Finite V(G)] (hG : G.Connected) {u : α} (hu : u ∈ V(G)) {k : ℕ} :
    G.ecc u ≤ k ↔ ∀ v ∈ V(G), G.dist u v ≤ k := by
  rw [← Nat.cast_le (α := ℕ∞), hG.natCast_ecc_eq_eccent hu, eccent_le_iff]
  refine ⟨fun h v hv ↦ ?_, fun h v ↦ ?_⟩
  · have := h ⟨v, hv⟩
    rwa [← (hG.reachable hu hv).coe_dist_eq_edist, Nat.cast_le] at this
  · rw [← (hG.reachable hu v.property).coe_dist_eq_edist, Nat.cast_le]
    exact h v.val v.property

/-- In a finite connected multigraph, `G.ecc u` is attained at some `v ∈ V(G)`. -/
theorem Connected.exists_dist_eq_ecc [Finite V(G)] (hG : G.Connected) {u : α} (hu : u ∈ V(G)) :
    ∃ v ∈ V(G), G.dist u v = G.ecc u := by
  obtain ⟨v, hv⟩ := G.exists_edist_eq_eccent_of_finite hu
  exact ⟨v.val, v.property, Nat.cast_injective (R := ℕ∞)
    ((hG.reachable hu v.property).coe_dist_eq_edist.trans
      (hv.trans (hG.natCast_ecc_eq_eccent hu).symm))⟩

/-- The extended diameter of a multigraph `G`, defined as `⨆ u : V(G), G.eccent u.1`. -/
noncomputable def ediam (G : Graph α β) : ℕ∞ :=
  ⨆ u : V(G), G.eccent u.val

/-- Definitional unfolding of `Graph.ediam`. -/
lemma ediam_def (G : Graph α β) : G.ediam = ⨆ u : V(G), G.eccent u.val := rfl

/-- Every actual vertex has extended eccentricity at most `G.ediam`. -/
theorem eccent_le_ediam {u : V(G)} : G.eccent u.val ≤ G.ediam :=
  le_iSup (fun w : V(G) ↦ G.eccent w.val) u

/-- Every pair of actual vertices has extended distance at most `G.ediam`. -/
theorem edist_le_ediam {u v : V(G)} : G.edist u.val v.val ≤ G.ediam :=
  (edist_le_eccent (v := v)).trans eccent_le_ediam

/-- Upper-bound characterization of `Graph.ediam`. -/
theorem ediam_le_iff {k : ℕ∞} : G.ediam ≤ k ↔ ∀ u v : V(G), G.edist u.val v.val ≤ k := by
  simp only [ediam_def, eccent_def, iSup_le_iff]

/-- The `ℕ`-valued diameter of a multigraph `G`, defined as `G.ediam.toNat`. -/
noncomputable def diam (G : Graph α β) : ℕ :=
  G.ediam.toNat

/-- Definitional unfolding of `Graph.diam`. -/
lemma diam_def (G : Graph α β) : G.diam = G.ediam.toNat := rfl

/-- In a finite connected multigraph, `G.ediam ≠ ⊤`. -/
theorem Connected.ediam_ne_top [Finite V(G)] (hG : G.Connected) : G.ediam ≠ ⊤ := by
  have : Nonempty V(G) := ⟨⟨hG.nonempty.some, hG.nonempty.some_mem⟩⟩
  obtain ⟨u, hu⟩ := exists_eq_ciSup_of_finite (f := fun u : V(G) ↦ G.eccent u.val)
  rw [← ediam_def] at hu
  exact hu ▸ hG.eccent_ne_top u.property

/-- In a finite connected multigraph, `(G.diam : ℕ∞) = G.ediam`. -/
@[grind =]
theorem Connected.natCast_diam_eq_ediam [Finite V(G)] (hG : G.Connected) :
    (G.diam : ℕ∞) = G.ediam :=
  ENat.natCast_toNat hG.ediam_ne_top

/-- In a finite connected multigraph, `G.dist u v ≤ G.diam` for all `u, v ∈ V(G)`. -/
theorem Connected.dist_le_diam [Finite V(G)] (hG : G.Connected) {u v : α} (hu : u ∈ V(G))
    (hv : v ∈ V(G)) : G.dist u v ≤ G.diam := by
  rw [← Nat.cast_le (α := ℕ∞), (hG.reachable hu hv).coe_dist_eq_edist,
    hG.natCast_diam_eq_ediam]
  exact edist_le_ediam (u := ⟨u, hu⟩) (v := ⟨v, hv⟩)

/-- Upper-bound characterization of `Graph.diam` in a finite connected multigraph. -/
theorem Connected.diam_le_iff [Finite V(G)] (hG : G.Connected) {k : ℕ} :
    G.diam ≤ k ↔ ∀ u ∈ V(G), ∀ v ∈ V(G), G.dist u v ≤ k := by
  rw [← Nat.cast_le (α := ℕ∞), hG.natCast_diam_eq_ediam, ediam_le_iff]
  refine ⟨fun h u hu v hv ↦ ?_, fun h u v ↦ ?_⟩
  · have := h ⟨u, hu⟩ ⟨v, hv⟩
    rwa [← (hG.reachable hu hv).coe_dist_eq_edist, Nat.cast_le] at this
  · rw [← (hG.reachable u.property v.property).coe_dist_eq_edist, Nat.cast_le]
    exact h u.val u.property v.val v.property

/-- In a finite connected multigraph, `G.diam` is attained by some pair `u, v ∈ V(G)`. -/
theorem Connected.exists_dist_eq_diam [Finite V(G)] (hG : G.Connected) :
    ∃ u ∈ V(G), ∃ v ∈ V(G), G.dist u v = G.diam := by
  have : Nonempty V(G) := ⟨⟨hG.nonempty.some, hG.nonempty.some_mem⟩⟩
  obtain ⟨u, hu⟩ := exists_eq_ciSup_of_finite (f := fun u : V(G) ↦ G.eccent u.val)
  obtain ⟨v, hv⟩ := G.exists_edist_eq_eccent_of_finite u.property
  exact ⟨u.val, u.property, v.val, v.property, Nat.cast_injective (R := ℕ∞)
    ((hG.reachable u.property v.property).coe_dist_eq_edist.trans
      ((hv.trans hu).trans hG.natCast_diam_eq_ediam.symm))⟩

/-- The extended radius of a multigraph `G`, defined as `⨅ u : V(G), G.eccent u.1` (`⊤` when
`V(G)` is empty). -/
noncomputable def eradius (G : Graph α β) : ℕ∞ :=
  ⨅ u : V(G), G.eccent u.val

/-- Definitional unfolding of `Graph.eradius`. -/
lemma eradius_def (G : Graph α β) : G.eradius = ⨅ u : V(G), G.eccent u.val := rfl

/-- The `ℕ`-valued radius of a multigraph `G`, defined as `G.eradius.toNat`. -/
noncomputable def radius (G : Graph α β) : ℕ :=
  G.eradius.toNat

/-- Definitional unfolding of `Graph.radius`. -/
lemma radius_def (G : Graph α β) : G.radius = G.eradius.toNat := rfl

/-- The extended radius is at most the extended eccentricity of every actual vertex. -/
theorem eradius_le_eccent {u : V(G)} : G.eradius ≤ G.eccent u.val :=
  iInf_le (fun w : V(G) ↦ G.eccent w.val) u

/-- If `V(G)` is nonempty, some actual vertex attains `G.eradius`. -/
theorem exists_eccent_eq_eradius (hV : V(G).Nonempty) : ∃ u ∈ V(G), G.eccent u = G.eradius := by
  have : Nonempty V(G) := ⟨⟨hV.some, hV.some_mem⟩⟩
  obtain ⟨u, hu⟩ := ENat.exists_eq_iInf fun w : V(G) ↦ G.eccent w.val
  exact ⟨u.val, u.property, hu⟩

/-- If `V(G)` is nonempty, `G.eradius ≤ G.ediam`. -/
theorem eradius_le_ediam (hV : V(G).Nonempty) : G.eradius ≤ G.ediam :=
  have : Nonempty V(G) := ⟨⟨hV.some, hV.some_mem⟩⟩
  iInf_le_iSup

/-- In a finite connected multigraph, `(G.radius : ℕ∞) = G.eradius`. -/
@[grind =]
theorem Connected.natCast_radius_eq_eradius [Finite V(G)] (hG : G.Connected) :
    (G.radius : ℕ∞) = G.eradius :=
  ENat.natCast_toNat (ne_top_of_le_ne_top hG.ediam_ne_top (G.eradius_le_ediam hG.nonempty))

/-- In a finite connected multigraph, `G.radius ≤ G.ecc u` for `u ∈ V(G)`. -/
theorem Connected.radius_le_ecc [Finite V(G)] (hG : G.Connected) {u : α} (hu : u ∈ V(G)) :
    G.radius ≤ G.ecc u := by
  rw [← Nat.cast_le (α := ℕ∞), hG.natCast_radius_eq_eradius, hG.natCast_ecc_eq_eccent hu]
  exact eradius_le_eccent (u := ⟨u, hu⟩)

/-- In a finite connected multigraph, `G.radius ≤ G.diam`. -/
theorem Connected.radius_le_diam [Finite V(G)] (hG : G.Connected) : G.radius ≤ G.diam := by
  rw [← Nat.cast_le (α := ℕ∞), hG.natCast_radius_eq_eradius, hG.natCast_diam_eq_ediam]
  exact G.eradius_le_ediam hG.nonempty

/-- In a connected multigraph, `G.ediam ≤ 2 * G.eradius`. -/
theorem Connected.ediam_le_two_mul_eradius (hG : G.Connected) : G.ediam ≤ 2 * G.eradius := by
  obtain ⟨c, _, hc⟩ := G.exists_eccent_eq_eradius hG.nonempty
  refine ediam_le_iff.mpr fun u v ↦ ?_
  calc
    G.edist u.val v.val ≤ G.edist u.val c + G.edist c v.val := G.edist_triangle
    _ = G.edist c u.val + G.edist c v.val := by rw [Graph.edist_comm]
    _ ≤ G.eccent c + G.eccent c :=
      add_le_add (edist_le_eccent (v := u)) (edist_le_eccent (v := v))
    _ = 2 * G.eradius := by rw [← two_mul, hc]

/-- In a finite connected multigraph, `G.diam ≤ 2 * G.radius`. -/
theorem Connected.diam_le_two_mul_radius [Finite V(G)] (hG : G.Connected) :
    G.diam ≤ 2 * G.radius := by
  rw [← Nat.cast_le (α := ℕ∞), Nat.cast_mul, Nat.cast_ofNat,
    hG.natCast_diam_eq_ediam, hG.natCast_radius_eq_eradius]
  exact hG.ediam_le_two_mul_eradius

/-- The center of a multigraph `G`: all actual vertices whose extended eccentricity equals
`G.eradius`. -/
def center (G : Graph α β) : Set α :=
  {u ∈ V(G) | G.eccent u = G.eradius}

/-- Definitional unfolding of `Graph.center`. -/
lemma center_def (G : Graph α β) : G.center = {u ∈ V(G) | G.eccent u = G.eradius} := rfl

/-- Membership characterization of `Graph.center`. -/
@[simp, grind =]
theorem mem_center_iff {u : α} : u ∈ G.center ↔ u ∈ V(G) ∧ G.eccent u = G.eradius := Iff.rfl

/-- Every multigraph with at least one actual vertex has a nonempty center. -/
theorem center_nonempty (hV : V(G).Nonempty) : G.center.Nonempty :=
  let ⟨u, hu, hecc⟩ := G.exists_eccent_eq_eradius hV
  ⟨u, hu, hecc⟩

/-- The extended distance from `x` to a vertex set `S` in `G` (`⊤` when `S = ∅` or unreachable).
-/
noncomputable def edistToSet (G : Graph α β) (x : α) (S : Set α) : ℕ∞ :=
  ⨅ y ∈ S, G.edist x y

/-- Definitional unfolding of `Graph.edistToSet`. -/
lemma edistToSet_def (G : Graph α β) (x : α) (S : Set α) :
    G.edistToSet x S = ⨅ y ∈ S, G.edist x y := rfl

/-- An actual witness `y ∈ S` gives `G.edistToSet x S ≤ G.edist x y`. -/
theorem edistToSet_le_of_mem {x y : α} {S : Set α} (hy : y ∈ S) :
    G.edistToSet x S ≤ G.edist x y :=
  iInf₂_le y hy

/-- Lower-bound characterization of `Graph.edistToSet`. -/
@[simp, grind =]
theorem le_edistToSet_iff {x : α} {S : Set α} {d : ℕ∞} :
    d ≤ G.edistToSet x S ↔ ∀ y ∈ S, d ≤ G.edist x y := by
  simp [edistToSet_def]

end MultigraphInvariants

section SimpleGraphBridge

variable {V : Type u} (H : SimpleGraph V)

/-- Vertex eccentricity in `Graph.ofSimpleGraph H` agrees with `H.eccent`. -/
@[simp]
theorem ofSimpleGraph_eccent (u : V) : (ofSimpleGraph H).eccent u = H.eccent u := by
  refine le_antisymm ?_ ?_
  · rw [eccent_def]
    refine iSup_le fun v ↦ ?_
    rw [Graph.edist_ofSimpleGraph]
    exact SimpleGraph.edist_le_eccent
  · rw [SimpleGraph.eccent_def]
    refine iSup_le fun v ↦ ?_
    rw [← Graph.edist_ofSimpleGraph]
    exact edist_le_eccent (v := ⟨v, Set.mem_univ v⟩)

/-- Extended diameter in `Graph.ofSimpleGraph H` agrees with `H.ediam`. -/
@[simp]
theorem ofSimpleGraph_ediam : (ofSimpleGraph H).ediam = H.ediam := by
  refine le_antisymm ?_ ?_
  · rw [ediam_def]
    refine iSup_le fun u ↦ ?_
    rw [ofSimpleGraph_eccent]
    exact SimpleGraph.eccent_le_ediam
  · rw [SimpleGraph.ediam]
    refine iSup_le fun u ↦ ?_
    rw [← ofSimpleGraph_eccent]
    exact eccent_le_ediam (u := ⟨u, Set.mem_univ u⟩)

/-- Finite diameter in `Graph.ofSimpleGraph H` agrees with `H.diam`. -/
@[simp]
theorem ofSimpleGraph_diam : (ofSimpleGraph H).diam = H.diam := by
  simp [diam_def, SimpleGraph.diam]

/-- Extended radius in `Graph.ofSimpleGraph H` agrees with `H.radius`. -/
@[simp]
theorem ofSimpleGraph_eradius : (ofSimpleGraph H).eradius = H.radius := by
  refine le_antisymm ?_ ?_
  · rw [SimpleGraph.radius]
    refine le_iInf fun u ↦ ?_
    rw [← ofSimpleGraph_eccent]
    exact eradius_le_eccent (u := ⟨u, Set.mem_univ u⟩)
  · rw [eradius_def]
    refine le_iInf fun u ↦ ?_
    rw [ofSimpleGraph_eccent]
    exact SimpleGraph.radius_le_eccent

/-- Finite radius in `Graph.ofSimpleGraph H` agrees with `H.radius.toNat`. -/
@[simp]
theorem ofSimpleGraph_radius : (ofSimpleGraph H).radius = H.radius.toNat := by
  simp [radius_def]

/-- Center of `Graph.ofSimpleGraph H` agrees with `H.center`. -/
@[simp]
theorem ofSimpleGraph_center : (ofSimpleGraph H).center = H.center := by
  ext u
  simp [SimpleGraph.mem_center_iff]

/-- Distance to a set in `Graph.ofSimpleGraph H` agrees with `H.edistToSet`. -/
@[simp]
theorem ofSimpleGraph_edistToSet (x : V) (S : Set V) :
    (ofSimpleGraph H).edistToSet x S = H.edistToSet x S := by
  simp [edistToSet_def, SimpleGraph.edistToSet_def]

end SimpleGraphBridge

/-- Boundary check on an empty multigraph `(⊥ : Graph (Fin 3) ℕ)`: `ediam = 0` and `eradius = ⊤`.
-/
theorem ediam_bot_fin_three_and_eradius :
    (⊥ : Graph (Fin 3) ℕ).ediam = 0 ∧ (⊥ : Graph (Fin 3) ℕ).eradius = ⊤ := by
  simp [ediam_def, eradius_def]

end Graph
