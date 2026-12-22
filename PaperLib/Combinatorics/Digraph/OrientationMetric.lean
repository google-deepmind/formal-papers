/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Metric
public import PaperLib.Combinatorics.Digraph.OrientedDiameter
public import PaperLib.Combinatorics.Graph.Metric
public import TauCeti.Combinatorics.Graph.Orientation.StronglyConnected
public import TauCeti.Combinatorics.Graph.Orientation.Subgraph

/-!
# Metric Invariants on Multigraph Orientations

This module defines extended (`ℕ∞`-valued) and finite (`ℕ`-valued) directed metric invariants
for orientations `o : G.Orientation` of arbitrary multigraphs `G : Graph α β`, and relates them
to undirected multigraph distance and to simple-graph oriented diameter:

1. **Extended and finite directed distance (`Graph.Orientation.edist`, `Graph.Orientation.dist`)**:
   infimum length of directed walks (`TauCeti.ArrowWalk o.Hom u v`), simple-path extraction,
   triangle inequality, reversal duality (`o.reverse.edist u v = o.edist v u`), subgraph restriction
   monotonicity, and comparison `G.edist u.1 v.1 ≤ o.edist u v`.
2. **Vertex out-eccentricity, diameter, and out-radius**: `Graph.Orientation.eccent`,
   `Graph.Orientation.ecc`, `Graph.Orientation.ediam`, `Graph.Orientation.diam`,
   `Graph.Orientation.eradius`, `Graph.Orientation.radius`, reversal invariance, and finite
   attainment under strong connectivity (`@Quiver.IsStronglyConnected V(G) ⟨o.Hom⟩`).
3. **Simple-graph and digraph bridges**: exact equality between the invariants of
   `Digraph.ofGraphOrientation o` and `o`, bounding `SimpleGraph.orientedDiam` by `o.diam`,
   together with a sharp parallel-edge witness (`Graph.exists_banana_orientation_diam_one`).

## Main declarations

* `Graph.Orientation.edist`, `Graph.Orientation.dist`, `Graph.Orientation.eccent`,
  `Graph.Orientation.ecc`, `Graph.Orientation.ediam`, `Graph.Orientation.diam`,
  `Graph.Orientation.eradius`, `Graph.Orientation.radius`.
* `Graph.Orientation.edist_le_iff_exists_arrowWalk`, `Graph.Orientation.edist_le_iff_exists_isPath`,
  `Graph.Orientation.exists_isPath_length_eq_of_edist_eq_coe`, `Graph.Orientation.edist_reverse`,
  `Graph.Orientation.isStronglyConnected_reverse_iff`, `Graph.Orientation.edist_le_restrict`,
  `Graph.edist_le_orientation_edist`.
* `Graph.Orientation.natCast_diam_eq_ediam_of_isStronglyConnected`,
  `Graph.Orientation.dist_le_diam_of_isStronglyConnected`,
  `Graph.Orientation.diam_le_iff_of_isStronglyConnected`.
* `Digraph.edist_ofGraphOrientation`, `Digraph.dist_ofGraphOrientation`,
  `Digraph.eccent_ofGraphOrientation`, `Digraph.ediam_ofGraphOrientation`,
  `Digraph.diam_ofGraphOrientation`,
  `SimpleGraph.IsEdgeConnected.orientedDiam_le_graphOrientation_diam`,
  `Graph.exists_banana_orientation_diam_one`.

## References

* Jiangdong Ai, Yaojun Chen, Yaokun Feng, Hui Lei, Jifu Lin, et al., *An asymptotically tight
  bound on oriented diameter*, arXiv:2610.09648 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Graph Sym2

universe u v

namespace Graph

namespace Orientation

variable {α : Type u} {β : Type v} {G H : Graph α β}

private def reverseArrowWalk {o : G.Orientation} {u : V(G)} :
    ∀ {v : V(G)}, TauCeti.ArrowWalk o.Hom u v → TauCeti.ArrowWalk o.reverse.Hom v u
  | _, @Quiver.Path.nil _ .(_) _ => TauCeti.ArrowWalk.nil _
  | _, @Quiver.Path.cons _ .(_) _ _ _ p a =>
    ((TauCeti.ArrowWalk.nil _).cons (o.reverseHomEquiv _ _ a)).comp (reverseArrowWalk p)

private theorem length_reverseArrowWalk {o : G.Orientation} {u v : V(G)}
    (p : TauCeti.ArrowWalk o.Hom u v) : (reverseArrowWalk p).length = p.length := by
  induction p with
  | nil => rfl
  | @cons x y q a ih =>
    let s : TauCeti.ArrowWalk o.reverse.Hom y x :=
      (TauCeti.ArrowWalk.nil y).cons (o.reverseHomEquiv x y a)
    have hcomp : (s.comp (reverseArrowWalk q)).length = s.length + (reverseArrowWalk q).length :=
      @Quiver.Path.length_comp V(G) ⟨o.reverse.Hom⟩ y x s u (reverseArrowWalk q)
    change (s.comp (reverseArrowWalk q)).length = TauCeti.ArrowWalk.length q + 1
    rw [hcomp, ih]
    change 1 + TauCeti.ArrowWalk.length q = TauCeti.ArrowWalk.length q + 1
    omega

private theorem length_le_of_nodup_arrows_subset {o : G.Orientation} {u v u' v' : V(G)}
    {p : TauCeti.ArrowWalk o.Hom u v} {q : TauCeti.ArrowWalk o.Hom u' v'}
    (hp : p.arrows.Nodup) (hsub : p.arrows ⊆ q.arrows) : p.length ≤ q.length := by
  classical
  rw [← TauCeti.ArrowWalk.length_arrows p, ← TauCeti.ArrowWalk.length_arrows q]
  exact (hp.subperm hsub).length_le

/-- The extended directed distance from `u` to `v` in an oriented multigraph `o : G.Orientation`.
-/
@[expose]
noncomputable def edist (o : G.Orientation) (u v : V(G)) : ℕ∞ :=
  ⨅ p : TauCeti.ArrowWalk o.Hom u v, (p.length : ℕ∞)

/-- Definitional unfolding of `Graph.Orientation.edist`. -/
lemma edist_def (o : G.Orientation) (u v : V(G)) :
    o.edist u v = ⨅ p : TauCeti.ArrowWalk o.Hom u v, (p.length : ℕ∞) := rfl

/-- The extended directed distance in `o` is at most the length of any directed walk. -/
theorem edist_le_length {o : G.Orientation} {u v : V(G)} (p : TauCeti.ArrowWalk o.Hom u v) :
    o.edist u v ≤ p.length :=
  iInf_le (fun p : TauCeti.ArrowWalk o.Hom u v ↦ (p.length : ℕ∞)) p

/-- The extended directed distance in `o` is `0` if and only if `u = v`. -/
@[simp]
theorem edist_eq_zero_iff {o : G.Orientation} {u v : V(G)} : o.edist u v = 0 ↔ u = v := by
  rw [edist_def, ENat.iInf_eq_zero]
  refine ⟨fun ⟨p, hp⟩ ↦ @Quiver.Path.eq_of_length_zero V(G) ⟨o.Hom⟩ u v p
    (Nat.cast_eq_zero.mp hp), ?_⟩
  rintro rfl
  exact ⟨TauCeti.ArrowWalk.nil u, rfl⟩

/-- The extended directed distance from a vertex to itself is `0`. -/
@[simp]
theorem edist_self (o : G.Orientation) (v : V(G)) : o.edist v v = 0 :=
  edist_eq_zero_iff.mpr rfl

/-- Distinct vertices have positive extended directed distance. -/
theorem edist_pos_of_ne {o : G.Orientation} {u v : V(G)} (hne : u ≠ v) : 0 < o.edist u v :=
  pos_iff_ne_zero.mpr (edist_eq_zero_iff.not.mpr hne)

/-- An oriented edge `a : o.Hom u v` gives `o.edist u v ≤ 1`. -/
theorem edist_le_of_hom {o : G.Orientation} {u v : V(G)} (a : o.Hom u v) : o.edist u v ≤ 1 := by
  simpa using edist_le_length ((TauCeti.ArrowWalk.nil u).cons a)

/-- Directed triangle inequality for `Graph.Orientation.edist`. -/
theorem edist_triangle (o : G.Orientation) (u v w : V(G)) :
    o.edist u w ≤ o.edist u v + o.edist v w := by
  rw [edist_def, edist_def]
  refine ENat.le_iInf_add_iInf fun p q ↦ ?_
  rw [← Nat.cast_add, ← @Quiver.Path.length_comp V(G) ⟨o.Hom⟩ u v p w q]
  exact edist_le_length (p.comp q)

/-- For `n : ℕ`, `o.edist u v ≤ n` holds if and only if a directed walk of length `≤ n` joins `u`
to `v`. -/
theorem edist_le_iff_exists_arrowWalk {o : G.Orientation} {u v : V(G)} {n : ℕ} :
    o.edist u v ≤ n ↔ ∃ p : TauCeti.ArrowWalk o.Hom u v, p.length ≤ n := by
  refine ⟨fun h ↦ ?_, fun ⟨p, hp⟩ ↦ (edist_le_length p).trans (Nat.cast_le.mpr hp)⟩
  have hne : o.edist u v ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top n) h
  have hne' : (⨅ p : TauCeti.ArrowWalk o.Hom u v, (p.length : ℕ∞)) ≠ ⊤ := by rwa [← edist_def]
  have : Nonempty (TauCeti.ArrowWalk o.Hom u v) := ENat.iInf_natCast_ne_top.mp hne'
  obtain ⟨p, hp⟩ := ENat.exists_eq_iInf fun p : TauCeti.ArrowWalk o.Hom u v ↦ (p.length : ℕ∞)
  exact ⟨p, Nat.cast_le.mp (hp.trans_le h)⟩

/-- For `n : ℕ`, `o.edist u v ≤ n` holds if and only if a simple directed path of length `≤ n`
joins `u` to `v`. -/
theorem edist_le_iff_exists_isPath {o : G.Orientation} {u v : V(G)} {n : ℕ} :
    o.edist u v ≤ n ↔ ∃ p : TauCeti.ArrowWalk o.Hom u v, p.IsPath ∧ p.length ≤ n := by
  rw [edist_le_iff_exists_arrowWalk]
  refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun ⟨p, _, hp⟩ ↦ ⟨p, hp⟩⟩
  obtain ⟨p', hp', hsub⟩ := p.exists_isPath_arrows_subset
  exact ⟨p', hp', (length_le_of_nodup_arrows_subset hp'.nodup_arrows hsub).trans hp⟩

/-- Whenever `o.edist u v = (n : ℕ∞)`, there is a simple directed path from `u` to `v` of exact
length `n`. -/
theorem exists_isPath_length_eq_of_edist_eq_coe {o : G.Orientation} {u v : V(G)} {n : ℕ}
    (h : o.edist u v = n) :
    ∃ p : TauCeti.ArrowWalk o.Hom u v, p.IsPath ∧ p.length = n := by
  obtain ⟨p, hp, hle⟩ := edist_le_iff_exists_isPath.mp h.le
  have hge : n ≤ p.length := Nat.cast_le.mp (h ▸ edist_le_length p)
  exact ⟨p, hp, le_antisymm hle hge⟩

/-- Reversing all edge directions swaps arguments in `Graph.Orientation.edist`. -/
@[simp]
theorem edist_reverse (o : G.Orientation) (u v : V(G)) : o.reverse.edist u v = o.edist v u := by
  have hle : ∀ (o' : G.Orientation) (x y : V(G)), o'.reverse.edist x y ≤ o'.edist y x := by
    intro o' x y
    rw [edist_def]
    refine le_iInf fun p ↦ ?_
    rw [← length_reverseArrowWalk p]
    exact edist_le_length (reverseArrowWalk p)
  exact le_antisymm (hle o u v) (by simpa [reverse_reverse] using hle o.reverse v u)

/-- Reversing an orientation preserves and reflects strong connectivity. -/
theorem isStronglyConnected_reverse_iff (o : G.Orientation) :
    @Quiver.IsStronglyConnected V(G) ⟨o.reverse.Hom⟩ ↔
      @Quiver.IsStronglyConnected V(G) ⟨o.Hom⟩ := by
  have hfwd : ∀ o' : G.Orientation, @Quiver.IsStronglyConnected V(G) ⟨o'.Hom⟩ →
      @Quiver.IsStronglyConnected V(G) ⟨o'.reverse.Hom⟩ := fun o' ho' u v ↦
    Nonempty.map reverseArrowWalk (ho' v u)
  refine ⟨fun h ↦ ?_, hfwd o⟩
  have h' := hfwd o.reverse h
  rwa [reverse_reverse] at h'

private theorem followsOrientation_mapLe_of_restrict {o : G.Orientation} (h : H ≤ G) {x y : α}
    {p : H.Walk x y} (hp : p.FollowsOrientation (o.restrict h)) :
    (p.mapLe h).FollowsOrientation o := by
  induction p with
  | nil => simp
  | cons e he q ih =>
    simp only [Walk.followsOrientation_cons] at hp
    simp only [Walk.mapLe_cons, Walk.followsOrientation_cons]
    refine ⟨?_, ?_, ih hp.2.2⟩
    · rw [← Orientation.coe_restrict_tail o h ⟨e, he.edge_mem⟩]
      exact hp.1
    · rw [← Orientation.coe_restrict_head o h ⟨e, he.edge_mem⟩]
      exact hp.2.1

/-- Extended directed distance in `o` is at most that in its restriction `o.restrict h` to a
subgraph `H ≤ G`. -/
theorem edist_le_restrict (o : G.Orientation) (h : H ≤ G) (u v : V(H)) :
    o.edist (Set.inclusion h.vertexSet_mono u) (Set.inclusion h.vertexSet_mono v) ≤
      (o.restrict h).edist u v := by
  rw [edist_def]
  refine le_iInf fun p ↦ ?_
  let p' : G.Walk u.val v.val := ((o.restrict h).forgetWalk p).mapLe h
  have hp' : p'.FollowsOrientation o :=
    followsOrientation_mapLe_of_restrict h ((o.restrict h).followsOrientation_forgetWalk p)
  have hlen : (p'.toOriented hp' (h.vertexSet_mono u.property)).length = p.length := by
    simp [p']
  exact hlen ▸ edist_le_length (p'.toOriented hp' (h.vertexSet_mono u.property))

/-- The `ℕ`-valued directed distance in `o : G.Orientation`, defined as `(o.edist u v).toNat`. -/
@[expose]
noncomputable def dist (o : G.Orientation) (u v : V(G)) : ℕ :=
  (o.edist u v).toNat

/-- Definitional unfolding of `Graph.Orientation.dist`. -/
lemma dist_def (o : G.Orientation) (u v : V(G)) : o.dist u v = (o.edist u v).toNat := rfl

/-- The finite directed distance from a vertex to itself is `0`. -/
@[simp]
theorem dist_self (o : G.Orientation) (v : V(G)) : o.dist v v = 0 := by
  simp [dist_def]

/-- In a strongly connected orientation, `(o.dist u v : ℕ∞) = o.edist u v`. -/
@[grind =]
theorem natCast_dist_eq_edist_of_isStronglyConnected {o : G.Orientation}
    (ho : @Quiver.IsStronglyConnected V(G) ⟨o.Hom⟩) (u v : V(G)) :
    (o.dist u v : ℕ∞) = o.edist u v := by
  refine ENat.natCast_toNat ?_
  obtain ⟨p⟩ := (ho u v : Nonempty (TauCeti.ArrowWalk o.Hom u v))
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top (TauCeti.ArrowWalk.length p)) (edist_le_length p)

/-- Directed triangle inequality for `Graph.Orientation.dist` in a strongly connected orientation.
-/
theorem dist_triangle_of_isStronglyConnected {o : G.Orientation}
    (ho : @Quiver.IsStronglyConnected V(G) ⟨o.Hom⟩) (u v w : V(G)) :
    o.dist u w ≤ o.dist u v + o.dist v w := by
  rw [← Nat.cast_le (α := ℕ∞), Nat.cast_add, natCast_dist_eq_edist_of_isStronglyConnected ho,
    natCast_dist_eq_edist_of_isStronglyConnected ho,
    natCast_dist_eq_edist_of_isStronglyConnected ho]
  exact o.edist_triangle u v w

/-- In a strongly connected orientation, `o.dist u v ≤ p.length` for any directed walk `p`. -/
theorem dist_le_length_of_isStronglyConnected {o : G.Orientation}
    (ho : @Quiver.IsStronglyConnected V(G) ⟨o.Hom⟩) {u v : V(G)} (p : TauCeti.ArrowWalk o.Hom u v) :
    o.dist u v ≤ p.length := by
  rw [← Nat.cast_le (α := ℕ∞), natCast_dist_eq_edist_of_isStronglyConnected ho]
  exact edist_le_length p

/-- Reversing an orientation swaps arguments in `Graph.Orientation.dist`. -/
@[simp]
theorem dist_reverse (o : G.Orientation) (u v : V(G)) : o.reverse.dist u v = o.dist v u := by
  rw [dist_def, dist_def, edist_reverse]

/-- The extended out-eccentricity of `u` in `o : G.Orientation`. -/
@[expose]
noncomputable def eccent (o : G.Orientation) (u : V(G)) : ℕ∞ :=
  ⨆ v : V(G), o.edist u v

/-- Definitional unfolding of `Graph.Orientation.eccent`. -/
lemma eccent_def (o : G.Orientation) (u : V(G)) : o.eccent u = ⨆ v : V(G), o.edist u v := rfl

/-- The `ℕ`-valued out-eccentricity of `u` in `o : G.Orientation`. -/
@[expose]
noncomputable def ecc (o : G.Orientation) (u : V(G)) : ℕ :=
  (o.eccent u).toNat

/-- Definitional unfolding of `Graph.Orientation.ecc`. -/
lemma ecc_def (o : G.Orientation) (u : V(G)) : o.ecc u = (o.eccent u).toNat := rfl

/-- In a strongly connected finite orientation, `(o.ecc u : ℕ∞) = o.eccent u`. -/
theorem natCast_ecc_eq_eccent_of_isStronglyConnected [Finite V(G)] {o : G.Orientation}
    (ho : @Quiver.IsStronglyConnected V(G) ⟨o.Hom⟩) (u : V(G)) :
    (o.ecc u : ℕ∞) = o.eccent u := by
  refine ENat.natCast_toNat ?_
  have : Nonempty V(G) := ⟨u⟩
  obtain ⟨v, hv⟩ := exists_eq_ciSup_of_finite (f := o.edist u)
  rw [← eccent_def] at hv
  rw [← hv]
  obtain ⟨p⟩ := (ho u v : Nonempty (TauCeti.ArrowWalk o.Hom u v))
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top (TauCeti.ArrowWalk.length p)) (edist_le_length p)

/-- The extended diameter of `o : G.Orientation`. -/
@[expose]
noncomputable def ediam (o : G.Orientation) : ℕ∞ :=
  ⨆ u : V(G), o.eccent u

/-- Definitional unfolding of `Graph.Orientation.ediam`. -/
lemma ediam_def (o : G.Orientation) : o.ediam = ⨆ u : V(G), o.eccent u := rfl

/-- Upper-bound characterization of `Graph.Orientation.ediam`. -/
theorem ediam_le_iff {o : G.Orientation} {k : ℕ∞} :
    o.ediam ≤ k ↔ ∀ u v : V(G), o.edist u v ≤ k := by
  simp only [ediam_def, eccent_def, iSup_le_iff]

/-- Every ordered pair has extended directed distance at most `o.ediam`. -/
theorem edist_le_ediam {o : G.Orientation} {u v : V(G)} : o.edist u v ≤ o.ediam :=
  le_iSup₂ (f := o.edist) u v

/-- Reversing an orientation preserves its extended directed diameter. -/
@[simp]
theorem ediam_reverse (o : G.Orientation) : o.reverse.ediam = o.ediam := by
  simp only [ediam_def, eccent_def, edist_reverse]
  exact iSup_comm

/-- The `ℕ`-valued diameter of `o : G.Orientation`. -/
@[expose]
noncomputable def diam (o : G.Orientation) : ℕ :=
  o.ediam.toNat

/-- Definitional unfolding of `Graph.Orientation.diam`. -/
lemma diam_def (o : G.Orientation) : o.diam = o.ediam.toNat := rfl

/-- Reversing an orientation preserves its finite directed diameter. -/
@[simp]
theorem diam_reverse (o : G.Orientation) : o.reverse.diam = o.diam := by
  rw [diam_def, diam_def, ediam_reverse]

/-- In a strongly connected finite orientation, `(o.diam : ℕ∞) = o.ediam`. -/
@[grind =]
theorem natCast_diam_eq_ediam_of_isStronglyConnected [Finite V(G)] {o : G.Orientation}
    (ho : @Quiver.IsStronglyConnected V(G) ⟨o.Hom⟩) : (o.diam : ℕ∞) = o.ediam := by
  refine ENat.natCast_toNat ?_
  rcases isEmpty_or_nonempty V(G) with hE | hNE
  · simp [ediam_def]
  · obtain ⟨u, hu⟩ := exists_eq_ciSup_of_finite (f := o.eccent)
    obtain ⟨v, hv⟩ := exists_eq_ciSup_of_finite (f := o.edist u)
    rw [← ediam_def] at hu
    rw [← eccent_def] at hv
    rw [← hu, ← hv]
    obtain ⟨p⟩ := (ho u v : Nonempty (TauCeti.ArrowWalk o.Hom u v))
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top (TauCeti.ArrowWalk.length p)) (edist_le_length p)

/-- In a strongly connected finite orientation, `o.dist u v ≤ o.diam` for all `u, v : V(G)`. -/
theorem dist_le_diam_of_isStronglyConnected [Finite V(G)] {o : G.Orientation}
    (ho : @Quiver.IsStronglyConnected V(G) ⟨o.Hom⟩) (u v : V(G)) : o.dist u v ≤ o.diam := by
  rw [← Nat.cast_le (α := ℕ∞), natCast_dist_eq_edist_of_isStronglyConnected ho,
    natCast_diam_eq_ediam_of_isStronglyConnected ho]
  exact edist_le_ediam

/-- Upper-bound characterization of `Graph.Orientation.diam` in a strongly connected finite
orientation. -/
theorem diam_le_iff_of_isStronglyConnected [Finite V(G)] {o : G.Orientation}
    (ho : @Quiver.IsStronglyConnected V(G) ⟨o.Hom⟩) {k : ℕ} :
    o.diam ≤ k ↔ ∀ u v : V(G), o.dist u v ≤ k := by
  rw [← Nat.cast_le (α := ℕ∞), natCast_diam_eq_ediam_of_isStronglyConnected ho, ediam_le_iff]
  exact forall₂_congr fun u v ↦ by
    rw [← Nat.cast_le (α := ℕ∞), natCast_dist_eq_edist_of_isStronglyConnected ho]

/-- The extended out-radius of `o : G.Orientation`. -/
@[expose]
noncomputable def eradius (o : G.Orientation) : ℕ∞ :=
  ⨅ u : V(G), o.eccent u

/-- Definitional unfolding of `Graph.Orientation.eradius`. -/
lemma eradius_def (o : G.Orientation) : o.eradius = ⨅ u : V(G), o.eccent u := rfl

/-- In a nonempty oriented multigraph, the extended out-radius is at most the extended diameter. -/
theorem eradius_le_ediam [Nonempty V(G)] (o : G.Orientation) : o.eradius ≤ o.ediam :=
  Nonempty.elim ‹Nonempty V(G)› fun u ↦ (iInf_le o.eccent u).trans (le_iSup o.eccent u)

/-- The `ℕ`-valued out-radius of `o : G.Orientation`. -/
@[expose]
noncomputable def radius (o : G.Orientation) : ℕ :=
  o.eradius.toNat

/-- Definitional unfolding of `Graph.Orientation.radius`. -/
lemma radius_def (o : G.Orientation) : o.radius = o.eradius.toNat := rfl

/-- In a nonempty strongly connected finite orientation, `(o.radius : ℕ∞) = o.eradius`. -/
theorem natCast_radius_eq_eradius_of_isStronglyConnected [Finite V(G)] [Nonempty V(G)]
    {o : G.Orientation} (ho : @Quiver.IsStronglyConnected V(G) ⟨o.Hom⟩) :
    (o.radius : ℕ∞) = o.eradius := by
  refine ENat.natCast_toNat ?_
  refine ne_top_of_le_ne_top ?_ (eradius_le_ediam o)
  rw [← natCast_diam_eq_ediam_of_isStronglyConnected ho]
  exact ENat.natCast_ne_top o.diam

/-- In a nonempty strongly connected finite orientation, `o.radius ≤ o.diam`. -/
theorem radius_le_diam_of_isStronglyConnected [Finite V(G)] [Nonempty V(G)] {o : G.Orientation}
    (ho : @Quiver.IsStronglyConnected V(G) ⟨o.Hom⟩) : o.radius ≤ o.diam := by
  rw [← Nat.cast_le (α := ℕ∞), natCast_radius_eq_eradius_of_isStronglyConnected ho,
    natCast_diam_eq_ediam_of_isStronglyConnected ho]
  exact eradius_le_ediam o

end Orientation

/-- The undirected extended distance in `G` is at most the directed extended distance in any
orientation `o : G.Orientation`. -/
theorem edist_le_orientation_edist {α : Type u} {β : Type v} {G : Graph α β}
    (o : G.Orientation) (u v : V(G)) : G.edist u.val v.val ≤ o.edist u v := by
  rw [Orientation.edist_def]
  refine le_iInf fun p ↦ ?_
  rw [← o.length_forgetWalk p]
  exact edist_le u.property (o.forgetWalk p)

end Graph

section DigraphBridge

open Graph

variable {V : Type u}

private theorem nonempty_hom_iff_ofGraphOrientation_adj {H : SimpleGraph V}
    (o : (Graph.ofSimpleGraph H).Orientation) (x y : V(Graph.ofSimpleGraph H)) :
    Nonempty (o.Hom x y) ↔ (Digraph.ofGraphOrientation o).Adj x.val y.val := by
  rw [Digraph.ofGraphOrientation_adj]
  refine ⟨fun ⟨a⟩ ↦ ?_, fun ⟨hadj, htail, hhead⟩ ↦ ?_⟩
  · have hadj : H.Adj x.val y.val := a.adj
    have hedge : a.edge = ⟨s(x.val, y.val), H.mem_edgeSet.mpr hadj⟩ := Subtype.ext a.isLink.1
    exact ⟨hadj, by simpa only [hedge] using congrArg Subtype.val a.tail_eq,
      by simpa only [hedge] using congrArg Subtype.val a.head_eq⟩
  · exact ⟨⟨⟨s(x.val, y.val), H.mem_edgeSet.mpr hadj⟩, Subtype.ext htail, Subtype.ext hhead⟩⟩

private def mapArrowWalkToDigraph {H : SimpleGraph V}
    (o : (Graph.ofSimpleGraph H).Orientation) :
    ∀ {u v : V(Graph.ofSimpleGraph H)}, TauCeti.ArrowWalk o.Hom u v →
      TauCeti.ArrowWalk (Digraph.ofGraphOrientation o).AdjHom u.val v.val
  | _, _, @Quiver.Path.nil _ .(_) _ => TauCeti.ArrowWalk.nil _
  | _, _, @Quiver.Path.cons _ .(_) _ x y p a =>
    (mapArrowWalkToDigraph o p).cons
      ⟨(nonempty_hom_iff_ofGraphOrientation_adj o x y).mp ⟨a⟩⟩

private theorem length_mapArrowWalkToDigraph {H : SimpleGraph V}
    (o : (Graph.ofSimpleGraph H).Orientation) {u v : V(Graph.ofSimpleGraph H)}
    (p : TauCeti.ArrowWalk o.Hom u v) : (mapArrowWalkToDigraph o p).length = p.length := by
  induction p with
  | nil =>
    rw [← TauCeti.ArrowWalk.length_arrows, ← TauCeti.ArrowWalk.length_arrows]
    simp [mapArrowWalkToDigraph, TauCeti.ArrowWalk.arrows_nil]
  | @cons x y q a ih =>
    rw [← TauCeti.ArrowWalk.length_arrows, ← TauCeti.ArrowWalk.length_arrows] at ih ⊢
    simp only [mapArrowWalkToDigraph]
    rw [TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_cons]
    simp [ih]

private noncomputable def mapArrowWalkFromDigraph {H : SimpleGraph V}
    (o : (Graph.ofSimpleGraph H).Orientation) :
    ∀ {u v : V} (hu : u ∈ V(Graph.ofSimpleGraph H)) (hv : v ∈ V(Graph.ofSimpleGraph H)),
      TauCeti.ArrowWalk (Digraph.ofGraphOrientation o).AdjHom u v →
      TauCeti.ArrowWalk o.Hom ⟨u, hu⟩ ⟨v, hv⟩
  | _, _, _, _, @Quiver.Path.nil _ .(_) _ => TauCeti.ArrowWalk.nil _
  | _, _, hu, hv, @Quiver.Path.cons _ .(_) _ x _ p a =>
    have hx : x ∈ V(Graph.ofSimpleGraph H) := Set.mem_univ x
    (mapArrowWalkFromDigraph o hu hx p).cons
      ((nonempty_hom_iff_ofGraphOrientation_adj o ⟨x, hx⟩ ⟨_, hv⟩).mpr a.down).some

private theorem length_mapArrowWalkFromDigraph {H : SimpleGraph V}
    (o : (Graph.ofSimpleGraph H).Orientation) {u v : V} (hu : u ∈ V(Graph.ofSimpleGraph H))
    (hv : v ∈ V(Graph.ofSimpleGraph H))
    (p : TauCeti.ArrowWalk (Digraph.ofGraphOrientation o).AdjHom u v) :
    (mapArrowWalkFromDigraph o hu hv p).length = p.length := by
  induction p with
  | nil =>
    rw [← TauCeti.ArrowWalk.length_arrows, ← TauCeti.ArrowWalk.length_arrows]
    simp [mapArrowWalkFromDigraph, TauCeti.ArrowWalk.arrows_nil]
  | @cons x y q a ih =>
    have ih' := ih (Set.mem_univ x)
    rw [← TauCeti.ArrowWalk.length_arrows, ← TauCeti.ArrowWalk.length_arrows] at ih'
    rw [← TauCeti.ArrowWalk.length_arrows, ← TauCeti.ArrowWalk.length_arrows]
    simp only [mapArrowWalkFromDigraph]
    rw [TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_cons]
    simp [ih']

namespace Digraph

/-- Extended directed distance in `Digraph.ofGraphOrientation o` agrees with `o.edist`. -/
@[simp]
theorem edist_ofGraphOrientation {H : SimpleGraph V} (o : (Graph.ofSimpleGraph H).Orientation)
    (u v : V) :
    (ofGraphOrientation o).edist u v = o.edist ⟨u, Set.mem_univ u⟩ ⟨v, Set.mem_univ v⟩ := by
  refine le_antisymm ?_ ?_
  · rw [Graph.Orientation.edist_def]
    refine le_iInf fun p ↦ ?_
    rw [← length_mapArrowWalkToDigraph o p]
    exact Digraph.edist_le_length (mapArrowWalkToDigraph o p)
  · rw [Digraph.edist_def]
    refine le_iInf fun p ↦ ?_
    rw [← length_mapArrowWalkFromDigraph o (Set.mem_univ u) (Set.mem_univ v) p]
    exact Graph.Orientation.edist_le_length
      (mapArrowWalkFromDigraph o (Set.mem_univ u) (Set.mem_univ v) p)

/-- Finite directed distance in `Digraph.ofGraphOrientation o` agrees with `o.dist`. -/
@[simp]
theorem dist_ofGraphOrientation {H : SimpleGraph V} (o : (Graph.ofSimpleGraph H).Orientation)
    (u v : V) :
    (ofGraphOrientation o).dist u v = o.dist ⟨u, Set.mem_univ u⟩ ⟨v, Set.mem_univ v⟩ := by
  simp [Digraph.dist_def, Graph.Orientation.dist_def]

/-- Vertex out-eccentricity in `Digraph.ofGraphOrientation o` agrees with `o.eccent`. -/
@[simp]
theorem eccent_ofGraphOrientation {H : SimpleGraph V} (o : (Graph.ofSimpleGraph H).Orientation)
    (u : V) : (ofGraphOrientation o).eccent u = o.eccent ⟨u, Set.mem_univ u⟩ := by
  refine le_antisymm ?_ ?_
  · rw [Digraph.eccent_def]
    refine iSup_le fun v ↦ ?_
    rw [edist_ofGraphOrientation]
    exact le_iSup (fun w : V(Graph.ofSimpleGraph H) ↦ o.edist ⟨u, Set.mem_univ u⟩ w)
      ⟨v, Set.mem_univ v⟩
  · rw [Graph.Orientation.eccent_def]
    refine iSup_le fun v ↦ ?_
    rw [← edist_ofGraphOrientation]
    exact le_iSup (fun w : V ↦ (ofGraphOrientation o).edist u w) v.val

/-- Extended diameter in `Digraph.ofGraphOrientation o` agrees with `o.ediam`. -/
@[simp]
theorem ediam_ofGraphOrientation {H : SimpleGraph V} (o : (Graph.ofSimpleGraph H).Orientation) :
    (ofGraphOrientation o).ediam = o.ediam := by
  refine le_antisymm ?_ ?_
  · rw [Digraph.ediam_def]
    refine iSup_le fun u ↦ ?_
    rw [eccent_ofGraphOrientation]
    exact le_iSup o.eccent ⟨u, Set.mem_univ u⟩
  · rw [Graph.Orientation.ediam_def]
    refine iSup_le fun u ↦ ?_
    rw [← eccent_ofGraphOrientation]
    exact le_iSup (ofGraphOrientation o).eccent u.val

/-- Finite diameter in `Digraph.ofGraphOrientation o` agrees with `o.diam`. -/
@[simp]
theorem diam_ofGraphOrientation {H : SimpleGraph V} (o : (Graph.ofSimpleGraph H).Orientation) :
    (ofGraphOrientation o).diam = o.diam := by
  simp [Digraph.diam_def, Graph.Orientation.diam_def]

end Digraph

namespace SimpleGraph

/-- A strongly connected multigraph orientation of `Graph.ofSimpleGraph H` bounds `H.orientedDiam`
from above by `o.diam`. -/
theorem IsEdgeConnected.orientedDiam_le_graphOrientation_diam [Finite V] {H : SimpleGraph V}
    (hH : H.IsEdgeConnected 2) (o : (Graph.ofSimpleGraph H).Orientation)
    (hsc : @Quiver.IsStronglyConnected V(Graph.ofSimpleGraph H) ⟨o.Hom⟩) :
    H.orientedDiam ≤ o.diam := by
  have hscD : (Digraph.ofGraphOrientation o).IsStronglyConnected := fun u v ↦ by
    obtain ⟨p⟩ := hsc ⟨u, Set.mem_univ u⟩ ⟨v, Set.mem_univ v⟩
    exact (Digraph.nonempty_arrowWalk_iff_reflTransGen).mp ⟨mapArrowWalkToDigraph o p⟩
  simpa only [Digraph.diam_ofGraphOrientation] using
    hH.orientedDiam_le_diam_of_isOrientationOf (Digraph.isOrientationOf_ofGraphOrientation o) hscD

end SimpleGraph

end DigraphBridge

namespace Graph

/-- Sharpness witness for parallel edges: a two-vertex multigraph with two oppositely oriented
parallel edges has strong orientation diameter `1` (impossible for simple graphs on `≥ 2` vertices).
-/
theorem exists_banana_orientation_diam_one :
    let G : Graph Bool Bool := Graph.banana false true {false, true}
    ∃ o : G.Orientation, @Quiver.IsStronglyConnected V(G) ⟨o.Hom⟩ ∧ o.diam = 1 := by
  let G : Graph Bool Bool := Graph.banana false true {false, true}
  have h01 : G.IsLink false false true := by simp [G]
  have h10 : G.IsLink true true false := by simp [G]
  let o : G.Orientation :=
    { tail := fun e ↦ if e.val = false then ⟨false, h01.left_mem⟩ else ⟨true, h10.left_mem⟩
      head := fun e ↦ if e.val = false then ⟨true, h01.right_mem⟩ else ⟨false, h10.right_mem⟩
      isLink := fun e ↦ by
        rcases e with ⟨b, hb⟩
        cases b
        · simpa using h01
        · simpa using h10 }
  have haft : o.Hom ⟨false, h01.left_mem⟩ ⟨true, h01.right_mem⟩ :=
    ⟨⟨false, h01.edge_mem⟩, Subtype.ext (by simp [o]), Subtype.ext (by simp [o])⟩
  have hbat : o.Hom ⟨true, h10.left_mem⟩ ⟨false, h10.right_mem⟩ :=
    ⟨⟨true, h10.edge_mem⟩, Subtype.ext (by simp [o]), Subtype.ext (by simp [o])⟩
  have hsc : @Quiver.IsStronglyConnected V(G) ⟨o.Hom⟩ := fun u v ↦ by
    rcases u with ⟨u, hu⟩
    rcases v with ⟨v, hv⟩
    cases u <;> cases v
    · exact ⟨TauCeti.ArrowWalk.nil _⟩
    · exact ⟨(TauCeti.ArrowWalk.nil _).cons haft⟩
    · exact ⟨(TauCeti.ArrowWalk.nil _).cons hbat⟩
    · exact ⟨TauCeti.ArrowWalk.nil _⟩
  refine ⟨o, hsc, ?_⟩
  have hle : o.diam ≤ 1 := by
    rw [Orientation.diam_le_iff_of_isStronglyConnected hsc]
    intro u v
    rcases u with ⟨u, hu⟩
    rcases v with ⟨v, hv⟩
    cases u <;> cases v
    · simp
    · exact (Orientation.dist_le_length_of_isStronglyConnected hsc
        ((TauCeti.ArrowWalk.nil _).cons haft))
    · exact (Orientation.dist_le_length_of_isStronglyConnected hsc
        ((TauCeti.ArrowWalk.nil _).cons hbat))
    · simp
  have hge : 1 ≤ o.diam := by
    have hed : ((1 : ℕ) : ℕ∞) ≤ o.ediam := by
      refine le_trans ?_ (Orientation.edist_le_ediam
        (u := ⟨false, h01.left_mem⟩) (v := ⟨true, h01.right_mem⟩))
      exact Order.one_le_iff_pos.mpr
        (Orientation.edist_pos_of_ne (by simp))
    rwa [← Orientation.natCast_diam_eq_ediam_of_isStronglyConnected hsc, Nat.cast_le] at hed
  exact le_antisymm hle hge

end Graph
