/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
public import Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic

import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Singular
import TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv
import TauCeti.AlgebraicTopology.FundamentalGroup.WedgeSum
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Restriction
import TauCeti.GroupTheory.FreeGroup.Abelianization.Basic
import TauCeti.Topology.Homotopy.DeformationRetract
import TauCeti.Topology.Homotopy.Extension.CWComplex
import TauCeti.Topology.Homotopy.Extension.Collapse

/-!
# Fundamental Groups and Singular Homology of Finite Graphs

This module develops the homotopy type, fundamental group, and singular homology of simple graphs
modeled as `1`-dimensional abstract simplicial complexes via Mathlib's
`Geometry.AbstractSimplicialComplex.ofSimpleGraph`, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Graph simplicial complex (`Geometry.AbstractSimplicialComplex.ofSimpleGraph`)**: membership,
   pair-face, cardinality, and monotonicity lemmas for `ofSimpleGraph G`, whose faces are all
   singleton vertices `{v}` and all adjacent pairs `{u, v}` (never filling triangles), with
   canonical vertex embedding `AbstractSimplicialComplex.vertex` into the weak geometric
   realization `AbstractSimplicialComplex.Realization (ofSimpleGraph G)`. Connectedness of `G`
   yields path connectedness of `|G|` (`SimpleGraph.Connected.pathConnectedSpace_realization`).
2. **Contractibility of finite trees (`SimpleGraph.IsTree.contractibleSpace_realization`)**: every
   finite tree `T` has contractible geometric realization `|T|`, proved by induction on vertex
   cardinality via an explicit barycentric straight-line deformation retraction collapsing a leaf
   onto its unique neighbor. In particular, `|T|` is simply connected and has trivial fundamental
   group at every basepoint.
3. **Fundamental group of a finite connected graph
   (`SimpleGraph.Connected.nonempty_fundamentalGroup_realization_mulEquiv_freeGroup`)**: extracting
   a spanning tree `T ≤ G` realizes `|T|` as a contractible CW subcomplex of `|G|` (hence having
   the homotopy extension property by `TauCeti.hasHomotopyExtensionProperty_base`). Collapsing
   `|T|` to the wedge point gives a quotient map from `|G|` onto the wedge of circles indexed by
   the off-tree edges `S = G.edgeSet \ T.edgeSet`, which is a homotopy equivalence by
   `TauCeti.HasHomotopyExtensionProperty.collapseHomotopyEquiv`. Combining with
   `TauCeti.WedgeSum.circleFundamentalGroupMulEquiv` identifies `π₁(|G|, x)` with
   `FreeGroup (Fin (G.edgeSet.ncard + 1 - Nat.card V))` (and `FreeGroup (Fin (G.edgeFinset.card +
   1 - Fintype.card V))` in the `Fintype` variant).
4. **Singular homology of `1`-dimensional complexes and finite connected graphs**:
   vanishing of `Hₙ(|K|; R)` for `n ≥ 2` on any `1`-dimensional simplicial complex `K` with
   coefficients in an `AB4` abelian category, `H₀(|K|; R) ≃ₗ[R] R` for path-connected `|K|`, and
   `H₁(|G|; ℤ) ≃ₗ[ℤ] (Fin (G.edgeSet.ncard + 1 - Nat.card V) → ℤ)` via the degree-one Hurewicz
   isomorphism (`TauCeti.HurewiczOne.hurewiczHomologyAddEquiv`).

## Main definitions

* `SimpleGraph.Connected.singularHomologyZeroRealizationLinearEquiv`,
  `AbstractSimplicialComplex.singularHomologyZeroRealizationLinearEquiv`: `H₀(|K|; R) ≃ₗ[R] R`
  for path-connected realizations.

## Main results

* `Geometry.AbstractSimplicialComplex.mem_ofSimpleGraph_iff`,
  `Geometry.AbstractSimplicialComplex.pair_mem_ofSimpleGraph_iff`,
  `Geometry.AbstractSimplicialComplex.card_le_two_of_mem_ofSimpleGraph`,
  `Geometry.AbstractSimplicialComplex.ofSimpleGraph_mono`: face characterization and monotonicity
  for `Geometry.AbstractSimplicialComplex.ofSimpleGraph`.
* `SimpleGraph.Connected.pathConnectedSpace_realization`: path connectedness of connected graph
  realizations.
* `SimpleGraph.IsTree.contractibleSpace_realization`,
  `SimpleGraph.IsTree.subsingleton_fundamentalGroup_realization`: contractibility and trivial
  fundamental groups of finite trees.
* `SimpleGraph.Connected.nonempty_fundamentalGroup_realization_mulEquiv_freeGroup`,
  `SimpleGraph.Connected.nonempty_fundamentalGroup_realization_mulEquiv_freeGroup_fin`:
  free-group identification of `π₁(|G|, x)` for finite connected graphs.
* `AbstractSimplicialComplex.isZero_singularHomology_of_dim_le_one`: vanishing of `Hₙ(|K|; R)` for
  `n ≥ 2` on `1`-dimensional simplicial complexes.
* `SimpleGraph.Connected.nonempty_singularHomologyOne_realization_linearEquiv`,
  `SimpleGraph.Connected.finrank_singularHomologyOne_realization`: first integral singular homology
  and first Betti number of finite connected graphs.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002.
* E. H. Spanier, *Algebraic Topology*, Springer, 1981, DOI: 10.1007/978-1-4684-9322-1.
* W. S. Massey, *A Basic Course in Algebraic Topology*, Springer-Verlag, 1991,
  ISBN 0-387-97430-X.
* Nicholas Wawrykow, *Homology Generators and Relations for the Ordered Configuration Space of a
  Star Graph*, arXiv:2401.13821 (2024) (source licensed under CC BY 4.0).

## Tags

simple graph, simplicial complex, geometric realization, tree, fundamental group, free group,
singular homology
-/

public section

noncomputable section

open AbstractSimplicialComplex CategoryTheory Geometry.AbstractSimplicialComplex Limits Set Topology
open scoped ContinuousMap unitInterval

/-! ### 1. The `1`-dimensional simplicial complex of a simple graph -/

namespace Geometry.AbstractSimplicialComplex

variable {V : Type*} [DecidableEq V]

/-- Membership characterization for `Geometry.AbstractSimplicialComplex.ofSimpleGraph`. -/
@[grind =]
lemma mem_ofSimpleGraph_iff {G : SimpleGraph V} {s : Finset V} :
    s ∈ ofSimpleGraph G ↔
      s.Nonempty ∧ s.card ≤ 2 ∧ ∀ u ∈ s, ∀ v ∈ s, u ≠ v → G.Adj u v := by
  change s ∈ {s | ∃ v, s = {v}} ∪ Sym2.toFinset '' G.edgeSet ↔ _
  constructor
  · rintro (⟨v, rfl⟩ | ⟨e, he, rfl⟩)
    · refine ⟨Finset.singleton_nonempty v, by simp, fun u hu w hw huw ↦ ?_⟩
      rw [Finset.mem_singleton] at hu hw
      exact (huw (hu.trans hw.symm)).elim
    · induction e using Sym2.ind with | _ a b =>
      rw [Sym2.toFinset_mk_eq]
      refine ⟨by simp, Finset.card_le_two, fun u hu w hw huw ↦ ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hw
      rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
      · exact (huw rfl).elim
      · exact he
      · exact he.symm
      · exact (huw rfl).elim
  · rintro ⟨hsne, hscard, hsadj⟩
    have hpos : 0 < s.card := Finset.card_pos.mpr hsne
    have hcases : s.card = 1 ∨ s.card = 2 := by omega
    rcases hcases with h1 | h2
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
      exact Or.inl ⟨v, rfl⟩
    · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
      have hadj : G.Adj a b := hsadj a (by simp) b (by simp) hab
      exact Or.inr ⟨s(a, b), hadj, Sym2.toFinset_mk_eq⟩

/-- A pair `{u, v}` is a face of `Geometry.AbstractSimplicialComplex.ofSimpleGraph G` if and only if
`u = v` or `G.Adj u v`. -/
@[grind =]
lemma pair_mem_ofSimpleGraph_iff {G : SimpleGraph V} {u v : V} :
    ({u, v} : Finset V) ∈ ofSimpleGraph G ↔ u = v ∨ G.Adj u v := by
  rw [mem_ofSimpleGraph_iff]
  constructor
  · rintro ⟨_, _, hadj⟩
    by_cases h : u = v
    · exact Or.inl h
    · exact Or.inr (hadj u (by simp) v (by simp) h)
  · rintro (rfl | hadj)
    · have hu : ({u} : Finset V) ∈ ofSimpleGraph G := (ofSimpleGraph G).singleton_mem u
      simpa only [Finset.pair_eq_singleton] using mem_ofSimpleGraph_iff.mp hu
    · refine ⟨by simp, Finset.card_le_two, ?_⟩
      intro a ha b hb hab
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · exact hadj
      · exact hadj.symm
      · exact (hab rfl).elim

/-- Every face of `Geometry.AbstractSimplicialComplex.ofSimpleGraph G` has cardinality at most
`2`. -/
lemma card_le_two_of_mem_ofSimpleGraph {G : SimpleGraph V} {s : Finset V}
    (hs : s ∈ ofSimpleGraph G) : s.card ≤ 2 :=
  (mem_ofSimpleGraph_iff.mp hs).2.1

/-- `Geometry.AbstractSimplicialComplex.ofSimpleGraph` is monotone in the graph. -/
theorem ofSimpleGraph_mono {G H : SimpleGraph V} (hGH : G ≤ H) :
    ofSimpleGraph G ≤ ofSimpleGraph H := by
  intro s hs
  change s ∈ ofSimpleGraph G at hs
  change s ∈ ofSimpleGraph H
  rw [mem_ofSimpleGraph_iff] at hs ⊢
  exact ⟨hs.1, hs.2.1, fun u hu v hv huv ↦ hGH (hs.2.2 u hu v hv huv)⟩

end Geometry.AbstractSimplicialComplex

namespace SimpleGraph

section GraphComplex

/-- Helper constructing a vertex point inside `StandardSimplex s` for `v ∈ s`. -/
private def standardSimplexVertex {V : Type*} {s : Finset V} {v : V} (hv : v ∈ s) :
    StandardSimplex s :=
  ⟨Finsupp.single v 1, by
    classical
    rw [Finset.coe_image, mem_standardSimplex_iff]
    refine ⟨fun w ↦ by by_cases h : w = v <;> simp [h], by simp, fun w hw ↦ ?_⟩
    exact (Finset.mem_singleton.mp (Finsupp.support_single_subset hw)) ▸ hv⟩

variable {V : Type*} [DecidableEq V]

/-- Restricting `ofSimpleGraph G` to a vertex subset `s` yields the simplicial complex of
the induced subgraph `G.induce s`. -/
private lemma ofSimpleGraph_induce (G : SimpleGraph V) (s : Set V) :
    ofSimpleGraph (G.induce s) = (ofSimpleGraph G).restrict s := by
  apply SetLike.ext
  intro τ
  rw [mem_ofSimpleGraph_iff, AbstractSimplicialComplex.mem_restrict_iff,
    mem_ofSimpleGraph_iff]
  let : DecidableEq V := Classical.decEq V
  rw [Finset.image_nonempty, Finset.card_image_of_injective _ Subtype.val_injective]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · intro h u hu v hv huv
    rcases Finset.mem_image.mp hu with ⟨u', hu', rfl⟩
    rcases Finset.mem_image.mp hv with ⟨v', hv', rfl⟩
    exact h u' hu' v' hv' (fun heq ↦ huv (congrArg Subtype.val heq))
  · intro h u hu v hv huv
    exact h u.val (Finset.mem_image_of_mem _ hu) v.val (Finset.mem_image_of_mem _ hv)
      (fun heq ↦ huv (Subtype.ext heq))

/-- Homeomorphism between realizations of equal abstract simplicial complexes. -/
private def realizationHomeomorphOfEq {ι : Type*} {K L : AbstractSimplicialComplex ι}
    (h : K = L) : Realization K ≃ₜ Realization L :=
  h ▸ Homeomorph.refl _

/-- Straight-line path between two points in the same standard simplex of a realization. -/
private lemma joined_faceInclusion_of_mem {G : SimpleGraph V}
    (s : TauCeti.SetLike.Face (ofSimpleGraph G)) (a b : StandardSimplex s.val) :
    Joined (faceInclusion (ofSimpleGraph G) s a) (faceInclusion (ofSimpleGraph G) s b) := by
  have hseg : Continuous (fun t : I ↦ StandardSimplex.lineMap a b t) := by
    rw [continuous_induced_rng]
    refine continuous_pi fun w ↦ ?_
    have heq : (fun t : I ↦ (StandardSimplex.lineMap a b t : V →₀ ℝ) w) =
        fun t : I ↦ (1 - (t : ℝ)) * a.val w + (t : ℝ) * b.val w := by
      ext t
      rw [StandardSimplex.coe_lineMap, AffineMap.lineMap_apply_module]
      simp [add_apply, smul_apply]
    change Continuous (fun t : I ↦ (StandardSimplex.lineMap a b t : V →₀ ℝ) w)
    rw [heq]
    fun_prop
  refine ⟨{
    toFun := fun t ↦ faceInclusion (ofSimpleGraph G) s (StandardSimplex.lineMap a b t)
    continuous_toFun := (continuous_faceInclusion (ofSimpleGraph G) s).comp hseg
    source' := by simp
    target' := by simp }⟩

/-- Every point of `Realization (ofSimpleGraph G)` is joined by a straight-line segment in its
carrier simplex to any vertex in its support. -/
private lemma joined_vertex_of_mem_support {G : SimpleGraph V}
    (x : Realization (ofSimpleGraph G)) {v : V} (hv : v ∈ x.val.support) :
    Joined x ((ofSimpleGraph G).vertex v) := by
  let s : TauCeti.SetLike.Face (ofSimpleGraph G) := carrier (ofSimpleGraph G) x
  let xs : StandardSimplex s.val := ⟨x.val, mem_convexHull_carrier (ofSimpleGraph G) x⟩
  have hvs : v ∈ s.val := by rw [carrier_val]; exact hv
  let vs : StandardSimplex s.val := standardSimplexVertex hvs
  have hx : faceInclusion (ofSimpleGraph G) s xs = x := Subtype.ext (faceInclusion_val _ _ _)
  have hv' : faceInclusion (ofSimpleGraph G) s vs = (ofSimpleGraph G).vertex v :=
    Subtype.ext ((faceInclusion_val _ _ _).trans (AbstractSimplicialComplex.vertex_val _ v).symm)
  rw [← hx, ← hv']
  exact joined_faceInclusion_of_mem s xs vs

/-- Adjacent vertices in `G` are joined by a path along their `1`-simplex in `|G|`. -/
private lemma joined_vertex_of_adj {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    Joined ((ofSimpleGraph G).vertex u) ((ofSimpleGraph G).vertex v) := by
  let s : TauCeti.SetLike.Face (ofSimpleGraph G) :=
    ⟨{u, v}, pair_mem_ofSimpleGraph_iff.mpr (Or.inr h)⟩
  let us : StandardSimplex s.val := standardSimplexVertex (Finset.mem_insert_self u {v})
  let vs : StandardSimplex s.val :=
    standardSimplexVertex (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
  have hu' : faceInclusion (ofSimpleGraph G) s us = (ofSimpleGraph G).vertex u :=
    Subtype.ext ((faceInclusion_val _ _ _).trans (AbstractSimplicialComplex.vertex_val _ u).symm)
  have hv' : faceInclusion (ofSimpleGraph G) s vs = (ofSimpleGraph G).vertex v :=
    Subtype.ext ((faceInclusion_val _ _ _).trans (AbstractSimplicialComplex.vertex_val _ v).symm)
  rw [← hu', ← hv']
  exact joined_faceInclusion_of_mem s us vs

/-- Reachable vertices in `G` give joined vertex points in `|G|`. -/
private lemma joined_vertex_of_reachable {G : SimpleGraph V} {u v : V}
    (h : G.Reachable u v) :
    Joined ((ofSimpleGraph G).vertex u) ((ofSimpleGraph G).vertex v) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Joined.refl _
  | cons hadj _ ih => exact (joined_vertex_of_adj hadj).trans ih

/-- The geometric realization of a connected simple graph is path-connected. -/
theorem Connected.pathConnectedSpace_realization {G : SimpleGraph V} (hG : G.Connected) :
    PathConnectedSpace (Realization (ofSimpleGraph G)) where
  nonempty := hG.nonempty.map (ofSimpleGraph G).vertex
  joined x y := by
    obtain ⟨u, hu⟩ := (mem_ofSimpleGraph_iff.mp (support_mem (ofSimpleGraph G) x)).1
    obtain ⟨v, hv⟩ := (mem_ofSimpleGraph_iff.mp (support_mem (ofSimpleGraph G) y)).1
    exact ((joined_vertex_of_mem_support x hu).trans
      (joined_vertex_of_reachable (hG u v))).trans
      (joined_vertex_of_mem_support y hv).symm

end GraphComplex

/-! ### 2. Barycentric leaf collapse and contractibility of finite trees -/

section TreeContractibility

/-- Support of a point in `|G|` has cardinality at most `2`, so if `v` is in the support and
has unique neighbor `u` in `G`, then the entire support is contained in `{v, u}`. -/
private lemma support_subset_pair_of_unique_adj {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {v u : V} (hu : ∀ w, G.Adj v w → w = u) (x : Realization (ofSimpleGraph G))
    (hv : v ∈ x.val.support) : x.val.support ⊆ {v, u} := by
  intro w hw
  by_cases h : w = v
  · simp [h]
  · have hadj : G.Adj v w :=
      (mem_ofSimpleGraph_iff.mp (support_mem (ofSimpleGraph G) x)).2.2 v hv w hw (Ne.symm h)
    simp [hu w hadj]

/-- For a vertex `v` of degree `1` with unique neighbor `u`, collapsing the barycentric weight at
`v` onto `u` linearly in `t ∈ I` preserves membership in `Realization (ofSimpleGraph G)`. -/
private lemma leafCollapseVec_mem {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {v u : V} (hvu : G.Adj v u) (hu : ∀ w, G.Adj v w → w = u)
    (t : I) (x : Realization (ofSimpleGraph G)) :
    x.val + ((t : ℝ) * x.val v) • (Finsupp.single u (1 : ℝ) - Finsupp.single v 1) ∈
      (standardGeometricComplex (ofSimpleGraph G)).space := by
  set y : V →₀ ℝ :=
    x.val + ((t : ℝ) * x.val v) • (Finsupp.single u (1 : ℝ) - Finsupp.single v 1) with hy
  have hne : u ≠ v := hvu.ne.symm
  have hnn : ∀ w, 0 ≤ y w := by
    intro w
    have hxnn := Realization.nonneg (ofSimpleGraph G) x w
    have hxv := Realization.nonneg (ofSimpleGraph G) x v
    simp only [hy, add_apply, smul_apply, sub_apply, smul_eq_mul,
      Finsupp.single_apply]
    by_cases hwu : w = u
    · rw [hwu]
      simp only [↓reduceIte, hne, sub_zero]
      exact add_nonneg (hwu ▸ hxnn) (mul_nonneg (mul_nonneg t.property.1 hxv) zero_le_one)
    · by_cases hwv : w = v
      · rw [hwv]
        have hvu' : ¬v = u := hne.symm
        simp only [hvu', ↓reduceIte, zero_sub, mul_neg, mul_one]
        have hcalc : x.val v + -((t : ℝ) * x.val v) = (1 - (t : ℝ)) * x.val v := by ring
        rw [hcalc]
        exact mul_nonneg (sub_nonneg.mpr t.property.2) hxv
      · simp only [hwu, hwv, ↓reduceIte, sub_self, mul_zero, add_zero]
        exact hxnn
  have hsum : y.sum (fun _ r ↦ r) = 1 := by
    have h1 : x.val.sum (fun _ r ↦ r) = 1 := Realization.sum_eq_one (ofSimpleGraph G) x
    have hlin : (Finsupp.lsum ℝ (fun _ : V ↦ LinearMap.id (R := ℝ) (M := ℝ))) y = 1 := by
      rw [hy, map_add, map_smul, map_sub]
      simp only [Finsupp.lsum_apply, LinearMap.id_apply, Finsupp.sum_single_index, sub_self,
        smul_zero, add_zero]
      exact h1
    exact hlin
  have hsupp : y.support ∈ ofSimpleGraph G := by
    by_cases hv : v ∈ x.val.support
    · have hsub : y.support ⊆ {v, u} := by
        intro w hw
        have hw' : y w ≠ 0 := Finsupp.mem_support_iff.mp hw
        by_cases hwu : w = u
        · simp [hwu]
        · by_cases hwv : w = v
          · simp [hwv]
          · exfalso; apply hw'
            have hxw : x.val w = 0 := by
              have hmem : w ∉ x.val.support := fun h ↦ by
                have := support_subset_pair_of_unique_adj hu x hv h
                simp [hwu, hwv] at this
              exact Finsupp.notMem_support_iff.mp hmem
            have huv' : ¬u = w := fun h ↦ hwu h.symm
            have hvv' : ¬v = w := fun h ↦ hwv h.symm
            simp [hy, huv', hvv', hxw]
      have hne_y : y.support.Nonempty := by
        rw [Finsupp.support_nonempty_iff]
        intro h0; rw [h0] at hsum; simp at hsum
      exact (ofSimpleGraph G).isRelLowerSet_faces.mem_of_le
        (pair_mem_ofSimpleGraph_iff.mpr (Or.inr hvu)) hsub hne_y
    · have hxv : x.val v = 0 := Finsupp.notMem_support_iff.mp hv
      have hyx : y = x.val := by simp [hy, hxv]
      rw [hyx]
      exact support_mem (ofSimpleGraph G) x
  exact TauCeti.mem_standardGeometricComplex_space_iff.mpr ⟨hnn, hsum, hsupp⟩

/-- Removing a degree-one vertex `v` from a finite graph `G` yields a homotopy equivalence between
`|G.induce {v}ᶜ|` and `|G|`. -/
private def homotopyEquiv_induce_compl_of_degree_one {V : Type*} [DecidableEq V] [Finite V]
    {G : SimpleGraph V} {v u : V} (hvu : G.Adj v u) (hu : ∀ w, G.Adj v w → w = u) :
    Realization (ofSimpleGraph (G.induce ({v}ᶜ : Set V))) ≃ₕ
      Realization (ofSimpleGraph G) := by
  -- Step 1: Define the straight-line leaf-collapse homotopy onto `S = {x | x v = 0}`.
  let S : Set (Realization (ofSimpleGraph G)) := {x | x.val v = 0}
  let Hfun : I × Realization (ofSimpleGraph G) → Realization (ofSimpleGraph G) :=
    fun p ↦ ⟨p.2.val + ((p.1 : ℝ) * p.2.val v) • (Finsupp.single u (1 : ℝ) - Finsupp.single v 1),
      leafCollapseVec_mem hvu hu p.1 p.2⟩
  have hHcont : Continuous Hfun := by
    have hfin : (ofSimpleGraph G).faces.Finite := Set.toFinite _
    have hemb := ((ofSimpleGraph G).isClosedEmbedding_realization_coe hfin).isEmbedding
    rw [hemb.continuous_iff]
    refine continuous_pi fun w ↦ ?_
    have hcoord : ∀ z : V, Continuous (fun p : I × Realization (ofSimpleGraph G) ↦ p.2.val z) :=
      fun z ↦ (continuous_apply z).comp ((continuous_realization_coe _).comp continuous_snd)
    have htime : Continuous (fun p : I × Realization (ofSimpleGraph G) ↦ (p.1 : ℝ)) :=
      continuous_subtypeVal.comp continuous_fst
    change Continuous (fun p : I × Realization (ofSimpleGraph G) ↦
      p.2.val w + ((p.1 : ℝ) * p.2.val v) *
        (Finsupp.single u (1 : ℝ) w - Finsupp.single v (1 : ℝ) w))
    exact (hcoord w).add ((htime.mul (hcoord v)).mul continuous_const)
  have hH0 : ∀ x, Hfun (0, x) = x := fun x ↦ Subtype.ext (by simp [Hfun])
  have hH1 : ∀ x, Hfun (1, x) ∈ S := fun x ↦ by
    have hne : u ≠ v := hvu.ne.symm
    simp [Hfun, S, hne]
  have hHfix : ∀ t, ∀ x ∈ S, Hfun (t, x) = x := fun t x hx ↦
    Subtype.ext (by simp [Hfun, show x.val v = 0 from hx])
  -- Step 2: Deduce `S ≃ₕ |G|` via strong deformation retraction and identify `S ≃ₜ |G[V \ {v}]|`.
  let r : C(Realization (ofSimpleGraph G), S) :=
    ⟨fun x ↦ ⟨Hfun (1, x), hH1 x⟩,
      (hHcont.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  let Hhom : ((ContinuousMap.subtypeVal S).comp r).Homotopy
      (ContinuousMap.id (Realization (ofSimpleGraph G))) :=
    (ContinuousMap.Homotopy.symm
      { toFun := Hfun
        continuous_toFun := hHcont
        map_zero_left := hH0
        map_one_left := fun _ ↦ rfl })
  have hS_equiv : S ≃ₕ Realization (ofSimpleGraph G) :=
    ContinuousMap.HomotopyEquiv.ofDeformationRetraction (ContinuousMap.subtypeVal S) r
      (fun a ↦ Subtype.ext (hHfix 1 a.val a.property)) ⟨Hhom⟩
  have hSeq :
      {x : Realization (ofSimpleGraph G) | (x.val.support : Set V) ⊆ ({v}ᶜ : Set V)} = S := by
    ext x
    simp only [S, mem_ofPred_eq, subset_compl_singleton_iff, Finset.mem_coe,
      Finsupp.mem_support_iff, not_not]
  have hS_homeo : Realization (ofSimpleGraph (G.induce ({v}ᶜ : Set V))) ≃ₜ S :=
    (realizationHomeomorphOfEq (ofSimpleGraph_induce G {v}ᶜ)).trans
      (((ofSimpleGraph G).restrictRealizationHomeomorph {v}ᶜ).trans
        (Homeomorph.setCongr hSeq))
  exact hS_homeo.toHomotopyEquiv.trans hS_equiv

/-- **Contractibility of finite trees**: the geometric realization of every finite tree is
contractible. -/
theorem IsTree.contractibleSpace_realization {V : Type*} [DecidableEq V] [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) : ContractibleSpace (Realization (ofSimpleGraph T)) := by
  induction hn : Nat.card V using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    let := Fintype.ofFinite V
    rcases subsingleton_or_nontrivial V with hsub | hnt
    · -- A tree on a single vertex has a single-point realization.
      have hne : Nonempty (Realization (ofSimpleGraph T)) :=
        hT.connected.nonempty.map (ofSimpleGraph T).vertex
      obtain ⟨v₀⟩ := hT.connected.nonempty
      have hsub_real : Subsingleton (Realization (ofSimpleGraph T)) := by
        let : Unique V := ⟨⟨v₀⟩, fun _ ↦ Subsingleton.elim _ _⟩
        refine ⟨fun x y ↦ ?_⟩
        have hpt :
            ∀ z : Realization (ofSimpleGraph T), z = (ofSimpleGraph T).vertex v₀ := fun z ↦ by
          rw [Realization.eq_vertex_iff]
          have hsum := Realization.sum_eq_one (ofSimpleGraph T) z
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fintype.sum_unique] at hsum
          exact hsum
        exact (hpt x).trans (hpt y).symm
      exact inferInstance
    · -- Choose a leaf `v` of `T`, collapse it onto its neighbor `u`, and induct on `V \ {v}`.
      classical
      obtain ⟨v, hvdeg⟩ := hT.exists_vert_degree_one_of_nontrivial
      obtain ⟨u, hvu, hu⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hvdeg
      have hT'_conn : (T.induce ({v}ᶜ : Set V)).Connected :=
        hT.connected.induce_compl_singleton_of_degree_eq_one hvdeg
      have hT'_acyc : (T.induce ({v}ᶜ : Set V)).IsAcyclic := hT.isAcyclic.induce _
      have hT' : (T.induce ({v}ᶜ : Set V)).IsTree := ⟨hT'_conn, hT'_acyc⟩
      have hcard' : Nat.card ({v}ᶜ : Set V) < n := by
        rw [← hn, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        have hle : Fintype.card ({v}ᶜ : Set V) = Fintype.card {w : V // w ≠ v} := rfl
        rw [hle, Fintype.card_subtype_compl]
        have h1 : Fintype.card {w : V // w = v} = 1 := Fintype.card_unique
        rw [h1]
        exact Nat.sub_lt (Fintype.card_pos_iff.mpr ⟨v⟩) Nat.one_pos
      have : ContractibleSpace (Realization (ofSimpleGraph (T.induce ({v}ᶜ : Set V)))) :=
        ih _ hcard' hT' rfl
      exact (homotopyEquiv_induce_compl_of_degree_one hvu hu).symm.contractibleSpace

/-- The geometric realization of a finite tree has trivial fundamental group at every basepoint. -/
theorem IsTree.subsingleton_fundamentalGroup_realization {V : Type*} [DecidableEq V] [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) (x : Realization (ofSimpleGraph T)) :
    Subsingleton (FundamentalGroup (Realization (ofSimpleGraph T)) x) := by
  have : ContractibleSpace (Realization (ofSimpleGraph T)) := hT.contractibleSpace_realization
  have : SimplyConnectedSpace (Realization (ofSimpleGraph T)) :=
    SimplyConnectedSpace.ofContractible _
  exact inferInstance

end TreeContractibility

/-! ### 3. Collapsing a spanning tree to a wedge of circles and `π₁(|G|)` -/

section FiniteGraphFundamentalGroup

/-- `Geometry.AbstractSimplicialComplex.ofSimpleGraph` is independent of the `DecidableEq`
instance. -/
private lemma ofSimpleGraph_congr_decidableEq {V : Type*} (d₁ d₂ : DecidableEq V)
    (G : SimpleGraph V) :
    @ofSimpleGraph V d₁ G = @ofSimpleGraph V d₂ G := by
  apply SetLike.ext
  intro s
  rw [@mem_ofSimpleGraph_iff V d₁, @mem_ofSimpleGraph_iff V d₂]

/-- For any subgraph `T ≤ G`, the image of `|T|` in `|G|` has the homotopy extension property
because it is a CW subcomplex of `realizationCWComplex (ofSimpleGraph G)`. -/
private theorem hasHomotopyExtensionProperty_range_realizationMap {V : Type*} [LinearOrder V]
    {T G : SimpleGraph V} (hTG : T ≤ G) :
    TauCeti.HasHomotopyExtensionProperty
      (Set.range (realizationMap (ofSimpleGraph_mono hTG))) := by
  let := realizationCWComplex (ofSimpleGraph G)
  let A : Set (Realization (ofSimpleGraph G)) :=
    Set.range (realizationMap (ofSimpleGraph_mono hTG))
  -- Build the CW subcomplex of `univ` whose cells are faces in `ofSimpleGraph T`.
  let Icells (n : ℕ) :
      Set (Topology.RelCWComplex.cell (univ : Set (Realization (ofSimpleGraph G))) n) :=
    {c | (realizationCellEquiv (ofSimpleGraph G) n c).val.val ∈ ofSimpleGraph T}
  have hclosedCell : ∀ (n : ℕ) (i : Icells n),
      Topology.RelCWComplex.closedCell
        (C := (univ : Set (Realization (ofSimpleGraph G)))) n i ⊆ A := by
    rintro n ⟨c, hc⟩ x hx
    have hx' : x.val.support ⊆ (realizationCellEquiv (ofSimpleGraph G) n c).val.val := by
      have hcc := closedCell_realizationCellEquiv_symm (ofSimpleGraph G)
        (realizationCellEquiv (ofSimpleGraph G) n c)
      rw [Equiv.symm_apply_apply] at hcc
      rw [hcc] at hx
      exact hx
    rw [show A = Set.range (realizationMap (ofSimpleGraph_mono hTG)) from rfl,
      mem_range_realizationMap]
    exact (ofSimpleGraph T).isRelLowerSet_faces.mem_of_le hc hx'
      (mem_ofSimpleGraph_iff.mp (support_mem (ofSimpleGraph G) x)).1
  have hunion : (⋃ (n : ℕ) (j : Icells n),
      Topology.RelCWComplex.openCell
        (C := (univ : Set (Realization (ofSimpleGraph G)))) n j) = A := by
    ext x
    simp only [mem_iUnion,
      show A = Set.range (realizationMap (ofSimpleGraph_mono hTG)) from rfl,
      mem_range_realizationMap]
    constructor
    · rintro ⟨n, ⟨c, hc⟩, hxc⟩
      have hoc := openCell_realizationCellEquiv_symm (ofSimpleGraph G)
        (realizationCellEquiv (ofSimpleGraph G) n c)
      rw [Equiv.symm_apply_apply] at hoc
      rw [hoc] at hxc
      have hx' : x.val.support = (realizationCellEquiv (ofSimpleGraph G) n c).val.val := hxc
      exact hx' ▸ hc
    · intro hxT
      have hpos : 0 < x.val.support.card :=
        Finset.card_pos.mpr (mem_ofSimpleGraph_iff.mp hxT).1
      let n := x.val.support.card - 1
      let d : RealizationCell (ofSimpleGraph G) n :=
        ⟨⟨x.val.support, ofSimpleGraph_mono hTG hxT⟩, by dsimp [n]; omega⟩
      let c := (realizationCellEquiv (ofSimpleGraph G) n).symm d
      have hcI : c ∈ Icells n := by
        change (realizationCellEquiv (ofSimpleGraph G) n c).val.val ∈ ofSimpleGraph T
        simp only [c, Equiv.apply_symm_apply, d]
        exact hxT
      refine ⟨n, ⟨c, hcI⟩, ?_⟩
      change x ∈ Topology.RelCWComplex.openCell n c
      rw [openCell_realizationCellEquiv_symm]
      rfl
  let E : Topology.CWComplex.Subcomplex (univ : Set (Realization (ofSimpleGraph G))) :=
    Topology.CWComplex.Subcomplex.mk' (univ : Set (Realization (ofSimpleGraph G))) A Icells
      hclosedCell hunion
  let := E.relCWComplex
  have hbase := TauCeti.hasHomotopyExtensionProperty_base
    (C := (univ : Set (Realization (ofSimpleGraph G)))) (D := (E : Set _))
  have himg := hbase.image (Homeomorph.Set.univ (Realization (ofSimpleGraph G)))
  have hEq : (Homeomorph.Set.univ (Realization (ofSimpleGraph G))) ''
      (Subtype.val ⁻¹' (E : Set (Realization (ofSimpleGraph G)))) =
      Set.range (realizationMap (ofSimpleGraph_mono hTG)) := by
    ext x
    constructor
    · rintro ⟨⟨y, _⟩, hy, hxy⟩
      have hEqxy : y = x := hxy
      exact hEqxy ▸ hy
    · intro hx
      exact ⟨⟨x, trivial⟩, hx, rfl⟩
  rw [hEq] at himg
  exact himg

/-- Any face of `ofSimpleGraph G` absent from `ofSimpleGraph T` is a `1`-simplex
(a pair of vertices). -/
private lemma card_eq_two_of_mem_notMem {V : Type*} [DecidableEq V] {T G : SimpleGraph V}
    {s : Finset V} (hsG : s ∈ ofSimpleGraph G) (hsT : s ∉ ofSimpleGraph T) : s.card = 2 := by
  have hsG' := mem_ofSimpleGraph_iff.mp hsG
  have hpos : 0 < s.card := Finset.card_pos.mpr hsG'.1
  have hle : s.card ≤ 2 := hsG'.2.1
  have hne1 : s.card ≠ 1 := fun h1 ↦ by
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
    exact hsT (hw ▸ (ofSimpleGraph T).singleton_mem w)
  omega

/-- A point of `|G|` outside a subgraph `|T|` has support `{a, b}` with `a < b` forming an
off-tree edge, with strictly positive barycentric coordinates summing to `1`. -/
private lemma notMem_tree_pair {V : Type*} [LinearOrder V] {T G : SimpleGraph V}
    (x : Realization (ofSimpleGraph G)) (hx : x.val.support ∉ ofSimpleGraph T) :
    ∃ a b : V, a < b ∧ G.Adj a b ∧ ¬T.Adj a b ∧
      x.val.support = {a, b} ∧ x.val a + x.val b = 1 ∧ 0 < x.val a ∧ 0 < x.val b := by
  have hs := support_mem (ofSimpleGraph G) x
  have hs' := mem_ofSimpleGraph_iff.mp hs
  obtain ⟨u, v, huv, hsupp⟩ := Finset.card_eq_two.mp (card_eq_two_of_mem_notMem hs hx)
  have hmk : ∀ a b : V, a < b → x.val.support = {a, b} →
      ∃ a' b' : V, a' < b' ∧ G.Adj a' b' ∧ ¬T.Adj a' b' ∧
        x.val.support = {a', b'} ∧ x.val a' + x.val b' = 1 ∧ 0 < x.val a' ∧ 0 < x.val b' := by
    intro a b hab hsp
    have hadjG : G.Adj a b :=
      hs'.2.2 a (hsp ▸ Finset.mem_insert_self a {b})
        b (hsp ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)) hab.ne
    have hnotT : ¬T.Adj a b := fun h ↦
      hx (hsp ▸ (pair_mem_ofSimpleGraph_iff (G := T)).mpr (Or.inr h))
    have hsum : x.val a + x.val b = 1 := by
      have hs1 := Realization.sum_eq_one (ofSimpleGraph G) x
      rw [Finsupp.sum, hsp, Finset.sum_pair hab.ne] at hs1
      exact hs1
    have ha_pos : 0 < x.val a := lt_of_le_of_ne (Realization.nonneg _ x a) (Ne.symm
      (Finsupp.mem_support_iff.mp (hsp ▸ Finset.mem_insert_self a {b})))
    have hb_pos : 0 < x.val b := lt_of_le_of_ne (Realization.nonneg _ x b) (Ne.symm
      (Finsupp.mem_support_iff.mp (hsp ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))))
    exact ⟨a, b, hab, hadjG, hnotT, hsp, hsum, ha_pos, hb_pos⟩
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · exact hmk u v hlt hsupp
  · exact hmk v u hgt (by rw [hsupp, Finset.pair_comm])

/-- If `0 < t < 1`, then `Circle.exp (2 * π * t) ≠ 1`. -/
private lemma circle_exp_two_pi_mul_ne_one {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    Circle.exp (2 * Real.pi * t) ≠ 1 := by
  intro h
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.mp h
  have hn' : t = (n : ℝ) := mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)
  have h0 : (0 : ℝ) < (n : ℝ) := by linarith
  have h1 : (n : ℝ) < 1 := by linarith
  exact (Int.cast_pos.mp h0).not_ge (Int.lt_add_one_iff.mp (by exact_mod_cast h1))

/-- The map collapsing `|T| ⊆ |G|` to the wedge point of the wedge of circles indexed by the
off-tree edges `{e : G.edgeSet // e.1 ∉ T.edgeSet}`. -/
private def collapseToWedge {V : Type*} [LinearOrder V] (T G : SimpleGraph V)
    (x : Realization (ofSimpleGraph G)) :
    TauCeti.WedgeSum (fun _ : {e : G.edgeSet // e.val ∉ T.edgeSet} ↦ (1 : Circle)) := by
  classical
  exact if hx : x.val.support ∉ ofSimpleGraph T then
    let h := notMem_tree_pair x hx
    let a := h.choose
    let b := h.choose_spec.choose
    let spec := h.choose_spec.choose_spec
    TauCeti.WedgeSum.incl (fun _ : {e : G.edgeSet // e.val ∉ T.edgeSet} ↦ (1 : Circle))
      ⟨⟨s(a, b), spec.2.1⟩, spec.2.2.1⟩ (Circle.exp (2 * Real.pi * x.val b))
  else
    TauCeti.WedgeSum.base _

/-- Evaluating `collapseToWedge` on an interior point of an ordered off-tree edge `a < b`. -/
private lemma collapseToWedge_edge {V : Type*} [LinearOrder V] {T G : SimpleGraph V}
    (x : Realization (ofSimpleGraph G)) {a b : V} (hab : a < b)
    (hG : G.Adj a b) (hnotT : ¬T.Adj a b) (hsupp : x.val.support = {a, b}) :
    collapseToWedge T G x =
      TauCeti.WedgeSum.incl (fun _ : {e : G.edgeSet // e.val ∉ T.edgeSet} ↦ (1 : Circle))
        ⟨⟨s(a, b), hG⟩, hnotT⟩ (Circle.exp (2 * Real.pi * x.val b)) := by
  have hx : x.val.support ∉ ofSimpleGraph T := by
    rw [hsupp, pair_mem_ofSimpleGraph_iff]
    rintro (h | h)
    · exact hab.ne h
    · exact hnotT h
  dsimp only [collapseToWedge]
  rw [dite_eq_left hx]
  set a' := (notMem_tree_pair x hx).choose
  set b' := (notMem_tree_pair x hx).choose_spec.choose
  have hspec := (notMem_tree_pair x hx).choose_spec.choose_spec
  have hpair_eq : ({a', b'} : Finset V) = {a, b} := hspec.2.2.2.1.symm.trans hsupp
  have ha'_mem : a' ∈ ({a, b} : Finset V) := hpair_eq ▸ Finset.mem_insert_self a' {b'}
  have hb'_mem : b' ∈ ({a, b} : Finset V) :=
    hpair_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b')
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha'_mem hb'_mem
  have hab' : a' < b' := hspec.1
  have ha_eq : a' = a := by
    rcases ha'_mem with h | h
    · exact h
    · rcases hb'_mem with h' | h'
      · exact (lt_asymm (h ▸ h' ▸ hab') hab).elim
      · exact (ne_of_lt hab' (h.trans h'.symm)).elim
  have hb_eq : b' = b := by
    rcases hb'_mem with h' | h'
    · exact (ne_of_lt hab' (ha_eq.trans h'.symm)).elim
    · exact h'
  have hpair_S : (⟨⟨s(a', b'), hspec.2.1⟩, hspec.2.2.1⟩ : {e : G.edgeSet // e.val ∉ T.edgeSet}) =
      ⟨⟨s(a, b), hG⟩, hnotT⟩ :=
    Subtype.ext (Subtype.ext (by change s(a', b') = s(a, b); rw [ha_eq, hb_eq]))
  change TauCeti.WedgeSum.incl (fun _ : {e : G.edgeSet // e.val ∉ T.edgeSet} ↦ (1 : Circle))
      ⟨⟨s(a', b'), hspec.2.1⟩, hspec.2.2.1⟩ (Circle.exp (2 * Real.pi * x.val b')) = _
  rw [hpair_S, hb_eq]

/-- `collapseToWedge` sends every point of `|T|` to the wedge point. -/
private lemma collapseToWedge_mem {V : Type*} [LinearOrder V] {T G : SimpleGraph V}
    (hTG : T ≤ G) {x : Realization (ofSimpleGraph G)}
    (hx : x ∈ Set.range (realizationMap (ofSimpleGraph_mono hTG))) :
    collapseToWedge T G x = TauCeti.WedgeSum.base _ := by
  have hxT : x.val.support ∈ ofSimpleGraph T := (mem_range_realizationMap _ _).mp hx
  dsimp only [collapseToWedge]
  exact dite_eq_right (not_not.mpr hxT)

/-- Points of `|G|` outside `|T|` never map to the wedge point under `collapseToWedge`. -/
private lemma collapseToWedge_ne_base {V : Type*} [LinearOrder V] {T G : SimpleGraph V}
    {x : Realization (ofSimpleGraph G)} (hx : x.val.support ∉ ofSimpleGraph T) :
    collapseToWedge T G x ≠ TauCeti.WedgeSum.base _ := by
  intro hEq
  obtain ⟨a, b, hab, hadjG, hnotT, hsupp, hsum, ha_pos, hb_pos⟩ := notMem_tree_pair x hx
  rw [collapseToWedge_edge x hab hadjG hnotT hsupp, TauCeti.WedgeSum.incl_eq_base_iff] at hEq
  exact circle_exp_two_pi_mul_ne_one hb_pos (by linarith) hEq

/-- `collapseToWedge` is continuous on `|G|`. -/
private lemma continuous_collapseToWedge {V : Type*} [LinearOrder V] {T G : SimpleGraph V}
    (hTG : T ≤ G) : Continuous (collapseToWedge T G) := by
  classical
  rw [continuous_iff_faceInclusion]
  intro face
  by_cases hσT : face.val ∈ ofSimpleGraph T
  · -- Step 1: On every face in `T`, `collapseToWedge` is constant at the wedge point.
    have hconst : collapseToWedge T G ∘ faceInclusion (ofSimpleGraph G) face =
        fun _ ↦ TauCeti.WedgeSum.base _ := by
      funext y
      apply collapseToWedge_mem hTG
      rw [mem_range_realizationMap, faceInclusion_val]
      exact (ofSimpleGraph T).isRelLowerSet_faces.mem_of_le hσT
        (StandardSimplex.support_subset y) (by
          simpa only [faceInclusion_val] using
            (mem_ofSimpleGraph_iff.mp
              (support_mem (ofSimpleGraph G) (faceInclusion (ofSimpleGraph G) face y))).1)
    rw [hconst]; exact continuous_const
  · -- Step 2: On an off-tree `1`-simplex `{a, b}` (`a < b`), the map matches `exp(2π·y b)`.
    obtain ⟨u, v, huv, hσ⟩ := Finset.card_eq_two.mp (card_eq_two_of_mem_notMem face.property hσT)
    have hcont_ord : ∀ a b : V, a < b → face.val = {a, b} →
        Continuous (collapseToWedge T G ∘ faceInclusion (ofSimpleGraph G) face) := by
      intro a b hab hσab
      have hadjG : G.Adj a b :=
        (mem_ofSimpleGraph_iff.mp face.property).2.2 a (hσab ▸ Finset.mem_insert_self a {b})
          b (hσab ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)) hab.ne
      have hnotT : ¬T.Adj a b := fun h ↦
        hσT (hσab ▸ (pair_mem_ofSimpleGraph_iff (G := T)).mpr (Or.inr h))
      have heq : collapseToWedge T G ∘ faceInclusion (ofSimpleGraph G) face =
          fun y : StandardSimplex face.val ↦
            TauCeti.WedgeSum.incl (fun _ : {e : G.edgeSet // e.val ∉ T.edgeSet} ↦ (1 : Circle))
              ⟨⟨s(a, b), hadjG⟩, hnotT⟩ (Circle.exp (2 * Real.pi * y.val b)) := by
        funext y
        simp only [Function.comp_apply]
        have hsub : (faceInclusion (ofSimpleGraph G) face y).val.support ⊆ {a, b} := by
          rw [← hσab, faceInclusion_val]; exact StandardSimplex.support_subset y
        by_cases hfull : (faceInclusion (ofSimpleGraph G) face y).val.support = {a, b}
        · rw [collapseToWedge_edge _ hab hadjG hnotT hfull, faceInclusion_val]
        · have hcard1 : (faceInclusion (ofSimpleGraph G) face y).val.support.card = 1 := by
            have hpos := Finset.card_pos.mpr (mem_ofSimpleGraph_iff.mp
              (support_mem (ofSimpleGraph G) (faceInclusion (ofSimpleGraph G) face y))).1
            have hle := Finset.card_le_card hsub
            rw [Finset.card_pair hab.ne] at hle
            have hne2 :
                (faceInclusion (ofSimpleGraph G) face y).val.support.card ≠ 2 := fun h2 ↦
              hfull (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hab.ne, h2]))
            omega
          obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard1
          have hw_in : w ∈ ({a, b} : Finset V) := hsub (hw ▸ Finset.mem_singleton_self w)
          have hmemA : faceInclusion (ofSimpleGraph G) face y ∈
              Set.range (realizationMap (ofSimpleGraph_mono hTG)) := by
            rw [mem_range_realizationMap, hw]
            exact (ofSimpleGraph T).singleton_mem w
          rw [collapseToWedge_mem hTG hmemA]
          have hs1 := Realization.sum_eq_one (ofSimpleGraph G)
            (faceInclusion (ofSimpleGraph G) face y)
          rw [Finsupp.sum, hw, Finset.sum_singleton, faceInclusion_val] at hs1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
          rcases hw_in with rfl | rfl
          · have hyb : y.val b = 0 := by
              have hnot : b ∉ (faceInclusion (ofSimpleGraph G) face y).val.support := by
                rw [hw]; simp [hab.ne.symm]
              simpa only [faceInclusion_val] using Finsupp.notMem_support_iff.mp hnot
            rw [hyb, mul_zero, Circle.exp_zero, TauCeti.WedgeSum.incl_apply_self]
          · rw [hs1, mul_one, Circle.exp_two_pi, TauCeti.WedgeSum.incl_apply_self]
      rw [heq]
      have hcb : Continuous (fun y : StandardSimplex face.val ↦ y.val b) :=
        (continuous_apply b).comp continuous_induced_dom
      exact (TauCeti.WedgeSum.incl _ _).continuous.comp
        (Circle.exp.continuous.comp (continuous_const.mul hcb))
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · exact hcont_ord u v hlt hσ
    · exact hcont_ord v u hgt (by rw [hσ, Finset.pair_comm])

/-- `collapseToWedge` is surjective onto the wedge of circles whenever `V` is nonempty. -/
private lemma surjective_collapseToWedge {V : Type*} [LinearOrder V] {T G : SimpleGraph V}
    (hTG : T ≤ G) (hne : Nonempty V) : Function.Surjective (collapseToWedge T G) := by
  have hbase_hit : ∃ x : Realization (ofSimpleGraph G),
      collapseToWedge T G x = TauCeti.WedgeSum.base _ := by
    obtain ⟨v₀⟩ := hne
    refine ⟨(ofSimpleGraph G).vertex v₀, collapseToWedge_mem hTG ?_⟩
    rw [mem_range_realizationMap, AbstractSimplicialComplex.vertex_val,
      Finsupp.support_single _ one_ne_zero]
    exact (ofSimpleGraph T).singleton_mem v₀
  intro w
  induction w using TauCeti.WedgeSum.ind with
  | base => exact hbase_hit
  | incl e z =>
    by_cases hz : z = 1
    · subst hz; rw [TauCeti.WedgeSum.incl_apply_self]; exact hbase_hit
    · rcases e with ⟨⟨e, heG⟩, heNotT⟩
      induction e using Sym2.ind with | _ u v =>
      have hpt : ∀ (a b : V) (_ : a < b) (hG : G.Adj a b) (hnotT : ¬T.Adj a b),
          ∃ x : Realization (ofSimpleGraph G),
            collapseToWedge T G x =
              TauCeti.WedgeSum.incl (fun _ : {e : G.edgeSet // e.val ∉ T.edgeSet} ↦ (1 : Circle))
                ⟨⟨s(a, b), hG⟩, hnotT⟩ z := by
        intro a b hab hadjG hnotT
        obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ : z ∈ Circle.exp '' Icc 0 (0 + 2 * Real.pi) := by
          rw [Circle.periodic_exp.image_Icc Real.two_pi_pos, Circle.exp_surjective.range_eq]
          exact mem_univ z
        rw [zero_add] at hθ1
        have hθpos : 0 < θ := lt_of_le_of_ne hθ0 (fun h ↦ hz (by rw [← h, Circle.exp_zero]))
        have hθlt : θ < 2 * Real.pi :=
          lt_of_le_of_ne hθ1 (fun h ↦ hz (by rw [h, Circle.exp_two_pi]))
        let t : ℝ := θ / (2 * Real.pi)
        have ht0 : 0 < t := div_pos hθpos Real.two_pi_pos
        have ht1 : t < 1 := (div_lt_one Real.two_pi_pos).mpr hθlt
        let vvec : V →₀ ℝ := (1 - t) • Finsupp.single a (1 : ℝ) + t • Finsupp.single b (1 : ℝ)
        have hvsupp : vvec.support = {a, b} := by
          ext y
          simp only [vvec, Finsupp.mem_support_iff, add_apply, smul_apply,
            smul_eq_mul, Finsupp.single_apply, Finset.mem_insert, Finset.mem_singleton]
          by_cases hya : y = a
          · subst hya; simp [hab.ne, sub_ne_zero.mpr ht1.ne']
          · by_cases hyb : y = b
            · subst hyb; simp [hab.ne.symm, ht0.ne']
            · simp [hya, hyb]
        let x : Realization (ofSimpleGraph G) := ⟨vvec, by
          rw [TauCeti.mem_standardGeometricComplex_space_iff]
          refine ⟨fun y ↦ ?_, ?_, ?_⟩
          · simp only [vvec, add_apply, smul_apply, smul_eq_mul,
              Finsupp.single_apply]
            split_ifs <;> linarith
          · have hlin :
                (Finsupp.lsum ℝ (fun _ : V ↦ LinearMap.id (R := ℝ) (M := ℝ))) vvec = 1 := by
              rw [show vvec = (1 - t) • Finsupp.single a (1 : ℝ) +
                t • Finsupp.single b (1 : ℝ) from rfl, map_add, map_smul, map_smul]
              simp only [Finsupp.lsum_apply, LinearMap.id_apply, Finsupp.sum_single_index,
                smul_eq_mul]
              ring
            exact hlin
          · rw [hvsupp]
            exact (pair_mem_ofSimpleGraph_iff (G := G)).mpr (Or.inr hadjG)⟩
        have hxb : x.val b = t := by change vvec b = t; simp [vvec, hab.ne]
        refine ⟨x, ?_⟩
        rw [collapseToWedge_edge x hab hadjG hnotT hvsupp, hxb]
        simp only [t, mul_div_cancel₀ _ Real.two_pi_pos.ne']
      rcases lt_or_gt_of_ne heG.ne with hlt | hgt
      · exact hpt u v hlt heG heNotT
      · have heqS : (⟨⟨s(v, u), heG.symm⟩, fun h ↦ heNotT h.symm⟩ :
            {e : G.edgeSet // e.val ∉ T.edgeSet}) = ⟨⟨s(u, v), heG⟩, heNotT⟩ :=
          Subtype.ext (Subtype.ext Sym2.eq_swap)
        simpa only [heqS] using hpt v u hgt heG.symm (fun h ↦ heNotT h.symm)

/-- The fibers of `collapseToWedge` collapse exactly `|T|` to a single point and are injective
outside `|T|`. -/
private lemma fibers_collapseToWedge {V : Type*} [LinearOrder V] {T G : SimpleGraph V}
    (hTG : T ≤ G) (x y : Realization (ofSimpleGraph G)) :
    collapseToWedge T G x = collapseToWedge T G y ↔
      x = y ∨
        x ∈ Set.range (realizationMap (ofSimpleGraph_mono hTG)) ∧
          y ∈ Set.range (realizationMap (ofSimpleGraph_mono hTG)) := by
  classical
  let A := Set.range (realizationMap (ofSimpleGraph_mono hTG))
  have hmemA : ∀ z, z ∈ A ↔ z.val.support ∈ ofSimpleGraph T :=
    fun z ↦ mem_range_realizationMap (ofSimpleGraph_mono hTG) z
  constructor
  · intro hEq
    by_cases hxA : x ∈ A
    · by_cases hyA : y ∈ A
      · exact Or.inr ⟨hxA, hyA⟩
      · exact (collapseToWedge_ne_base ((hmemA y).not.mp hyA)
          (hEq.symm.trans (collapseToWedge_mem hTG hxA))).elim
    · by_cases hyA : y ∈ A
      · exact (collapseToWedge_ne_base ((hmemA x).not.mp hxA)
          (hEq.trans (collapseToWedge_mem hTG hyA))).elim
      · -- Both `x` and `y` lie in the open interior of off-tree edges; identify edge and parameter.
        left
        obtain ⟨a₁, b₁, hab₁, hG₁, hnotT₁, hsupp₁, hsum₁, ha₁, hb₁⟩ :=
          notMem_tree_pair x ((hmemA x).not.mp hxA)
        obtain ⟨a₂, b₂, hab₂, hG₂, hnotT₂, hsupp₂, hsum₂, ha₂, hb₂⟩ :=
          notMem_tree_pair y ((hmemA y).not.mp hyA)
        rw [collapseToWedge_edge x hab₁ hG₁ hnotT₁ hsupp₁,
          collapseToWedge_edge y hab₂ hG₂ hnotT₂ hsupp₂,
          TauCeti.WedgeSum.incl_eq_incl_iff] at hEq
        rcases hEq with ⟨h1, _⟩ | hEqSigma
        · exact (circle_exp_two_pi_mul_ne_one hb₁ (by linarith) h1).elim
        · have he_eq : s(a₁, b₁) = s(a₂, b₂) :=
            congrArg (fun p : Σ _ : {e : G.edgeSet // e.val ∉ T.edgeSet},
              Circle ↦ p.1.val.val) hEqSigma
          have ha_eq : a₁ = a₂ := by
            rw [Sym2.eq_iff] at he_eq
            rcases he_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · exact (lt_asymm hab₁ hab₂).elim
          have hb_eq : b₁ = b₂ := by
            rw [Sym2.eq_iff] at he_eq
            rcases he_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · exact (lt_asymm hab₁ hab₂).elim
          subst ha_eq; subst hb_eq
          have hcircle : Circle.exp (2 * Real.pi * x.val b₁) =
            Circle.exp (2 * Real.pi * y.val b₁) :=
            eq_of_heq (Sigma.mk.inj hEqSigma).2
          have hxb_eq : x.val b₁ = y.val b₁ := by
            have hmem1 : 2 * Real.pi * x.val b₁ ∈ Ico 0 (2 * Real.pi) :=
              ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
            have hmem2 : 2 * Real.pi * y.val b₁ ∈ Ico 0 (2 * Real.pi) :=
              ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
            exact mul_left_cancel₀ Real.two_pi_pos.ne'
              (Circle.exp_injOn_Ico (by rw [sub_zero]) hmem1 hmem2 hcircle)
          apply Subtype.ext
          ext w
          by_cases hwa : w = a₁
          · subst hwa; linarith
          · by_cases hwb : w = b₁
            · subst hwb; exact hxb_eq
            · have hnx : w ∉ x.val.support := by rw [hsupp₁]; simp [hwa, hwb]
              have hny : w ∉ y.val.support := by rw [hsupp₂]; simp [hwa, hwb]
              rw [Finsupp.notMem_support_iff.mp hnx, Finsupp.notMem_support_iff.mp hny]
  · rintro (rfl | ⟨hxA, hyA⟩)
    · rfl
    · rw [collapseToWedge_mem hTG hxA, collapseToWedge_mem hTG hyA]

/-- Linear-order variant of `exists_homotopyEquiv_wedgeCircles`. -/
private theorem exists_homotopyEquiv_wedgeCircles_of_linearOrder {V : Type*} [LinearOrder V]
    [Finite V] {T G : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsTree) :
    Nonempty (Realization (ofSimpleGraph G) ≃ₕ
      TauCeti.WedgeSum (fun _ : {e : G.edgeSet // e.val ∉ T.edgeSet} ↦ (1 : Circle))) := by
  let A : Set (Realization (ofSimpleGraph G)) :=
    Set.range (realizationMap (ofSimpleGraph_mono hTG))
  have : CompactSpace (Realization (ofSimpleGraph G)) :=
    (ofSimpleGraph G).compactSpace_realization_of_finite_faces (Set.toFinite _)
  have hqCont : Continuous (collapseToWedge T G) := continuous_collapseToWedge hTG
  have hqQuot : Topology.IsQuotientMap (collapseToWedge T G) :=
    hqCont.isClosedMap.isQuotientMap hqCont (surjective_collapseToWedge hTG hT.connected.nonempty)
  have : ContractibleSpace (Realization (ofSimpleGraph T)) := hT.contractibleSpace_realization
  have hA_homeo : Realization (ofSimpleGraph T) ≃ₜ A :=
    (isClosedEmbedding_realizationMap (ofSimpleGraph_mono hTG)).isEmbedding.toHomeomorph
  have : ContractibleSpace A := hA_homeo.symm.contractibleSpace
  have hHEP : TauCeti.HasHomotopyExtensionProperty A :=
    hasHomotopyExtensionProperty_range_realizationMap hTG
  exact ⟨hHEP.collapseHomotopyEquiv (q := ⟨collapseToWedge T G, hqCont⟩)
    hqQuot (fibers_collapseToWedge hTG)⟩

/-- **Collapsing a spanning tree yields a homotopy equivalence with a wedge of circles**:
for any finite connected graph `G` with spanning tree `T ≤ G`, `|G|` is homotopy equivalent to
the wedge sum `⋁_{e ∈ G.edgeSet \ T.edgeSet} Circle`. -/
private theorem exists_homotopyEquiv_wedgeCircles {V : Type*} [DecidableEq V] [Finite V]
    {T G : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsTree) :
    Nonempty (Realization (ofSimpleGraph G) ≃ₕ
      TauCeti.WedgeSum (fun _ : {e : G.edgeSet // e.val ∉ T.edgeSet} ↦ (1 : Circle))) := by
  classical
  let lin : LinearOrder V := linearOrderOfSTO WellOrderingRel
  obtain ⟨hEq⟩ := @exists_homotopyEquiv_wedgeCircles_of_linearOrder V lin _ T G hTG hT
  have hhomeo : Realization (ofSimpleGraph G) ≃ₜ
      Realization (@ofSimpleGraph V lin.toDecidableEq G) :=
    realizationHomeomorphOfEq (ofSimpleGraph_congr_decidableEq _ _ G)
  exact ⟨hhomeo.toHomotopyEquiv.trans hEq⟩

/-- **Fundamental group of a finite connected graph**: for any finite connected simple graph `G`
on `V` and any basepoint `x` in its geometric realization `|G|`, `π₁(|G|, x)` is isomorphic to
the free group on `G.edgeSet.ncard + 1 - Nat.card V` generators. -/
theorem Connected.nonempty_fundamentalGroup_realization_mulEquiv_freeGroup {V : Type*}
    [DecidableEq V] [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    (x : Realization (ofSimpleGraph G)) :
    Nonempty (FundamentalGroup (Realization (ofSimpleGraph G)) x ≃*
      FreeGroup (Fin (G.edgeSet.ncard + 1 - Nat.card V))) := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  let S := {e : G.edgeSet // e.val ∉ T.edgeSet}
  let := Fintype.ofFinite S
  have hcard_S : Fintype.card S = G.edgeSet.ncard + 1 - Nat.card V := by
    have hsub : T.edgeFinset ⊆ G.edgeFinset := SimpleGraph.edgeFinset_mono hTG
    have hcard_diff :
        (G.edgeFinset \ T.edgeFinset).card = G.edgeSet.ncard + 1 - Nat.card V := by
      rw [Finset.card_sdiff_of_subset hsub, SimpleGraph.edgeFinset_card,
        SimpleGraph.edgeFinset_card]
      have hG_ncard : G.edgeSet.ncard = Fintype.card G.edgeSet := by
        rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
      have hT_card : Fintype.card T.edgeSet + 1 = Nat.card V := by
        rw [← SimpleGraph.edgeFinset_card, hT.card_edgeFinset, Nat.card_eq_fintype_card]
      omega
    rw [← hcard_diff]
    let eFin : S ≃ (G.edgeFinset \ T.edgeFinset : Finset (Sym2 V)) :=
      { toFun := fun e ↦ ⟨e.val.val, Finset.mem_sdiff.mpr
          ⟨SimpleGraph.mem_edgeFinset.mpr e.val.property,
            fun h ↦ e.property (SimpleGraph.mem_edgeFinset.mp h)⟩⟩
        invFun := fun e ↦ ⟨⟨e.val,
          SimpleGraph.mem_edgeFinset.mp (Finset.mem_sdiff.mp e.property).1⟩,
          fun h ↦ (Finset.mem_sdiff.mp e.property).2 (SimpleGraph.mem_edgeFinset.mpr h)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    simpa only [Fintype.card_coe] using Fintype.card_congr eFin
  have hS_equiv : S ≃ Fin (G.edgeSet.ncard + 1 - Nat.card V) :=
    (Fintype.equivFin S).trans (finCongr hcard_S)
  have : PathConnectedSpace (Realization (ofSimpleGraph G)) :=
    hG.pathConnectedSpace_realization
  obtain ⟨hEq⟩ := exists_homotopyEquiv_wedgeCircles hTG hT
  obtain ⟨e1⟩ := hEq.nonempty_fundamentalGroupMulEquiv x (TauCeti.WedgeSum.base _)
  exact ⟨(e1.trans (TauCeti.WedgeSum.circleFundamentalGroupMulEquiv S)).trans
    (FreeGroup.freeGroupCongr hS_equiv)⟩

/-- Fintype-cardinality variant of
`SimpleGraph.Connected.nonempty_fundamentalGroup_realization_mulEquiv_freeGroup`:
`π₁(|G|, x) ≃* FreeGroup (Fin (G.edgeFinset.card + 1 - Fintype.card V))`. -/
theorem Connected.nonempty_fundamentalGroup_realization_mulEquiv_freeGroup_fin
    {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) (x : Realization (ofSimpleGraph G)) :
    Nonempty (FundamentalGroup (Realization (ofSimpleGraph G)) x ≃*
      FreeGroup (Fin (G.edgeFinset.card + 1 - Fintype.card V))) := by
  obtain ⟨e⟩ := hG.nonempty_fundamentalGroup_realization_mulEquiv_freeGroup x
  have hcard : G.edgeSet.ncard + 1 - Nat.card V = G.edgeFinset.card + 1 - Fintype.card V := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, ← SimpleGraph.edgeFinset_card,
      Nat.card_eq_fintype_card]
  exact ⟨e.trans (FreeGroup.freeGroupCongr (finCongr hcard))⟩

end FiniteGraphFundamentalGroup

/-! ### 4. Singular homology of connected finite graphs -/

section GraphHomology

universe w

/-- **Zeroth singular homology of a connected graph**: for any connected simple graph `G` and any
ring `R`, `H₀(|G|; R) ≃ₗ[R] R`. -/
@[expose]
def Connected.singularHomologyZeroRealizationLinearEquiv {V : Type w} [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) (R : Type w) [Ring R] :
    ((AlgebraicTopology.singularHomologyFunctor.{w} (ModuleCat.{w} R) 0).obj
      (ModuleCat.of R R)).obj (TopCat.of (Realization (ofSimpleGraph G))) ≃ₗ[R] R :=
  let : PathConnectedSpace (Realization (ofSimpleGraph G)) :=
    hG.pathConnectedSpace_realization
  (asIso ((TopCat.of (Realization (ofSimpleGraph G))).singularHomology₀ε
    (ModuleCat.of R R))).toLinearEquiv

/-- **First integral singular homology of a finite connected graph**: for a finite connected
simple graph `G` on `V : Type`, `H₁(|G|; ℤ)` is `ℤ`-linearly isomorphic to
`Fin (G.edgeSet.ncard + 1 - Nat.card V) → ℤ`. -/
theorem Connected.nonempty_singularHomologyOne_realization_linearEquiv {V : Type} [DecidableEq V]
    [Finite V] {G : SimpleGraph V} (hG : G.Connected) :
    Nonempty (((AlgebraicTopology.singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of (Realization (ofSimpleGraph G))) ≃ₗ[ℤ]
      (Fin (G.edgeSet.ncard + 1 - Nat.card V) → ℤ)) := by
  have : PathConnectedSpace (Realization (ofSimpleGraph G)) :=
    hG.pathConnectedSpace_realization
  obtain ⟨v₀⟩ := hG.nonempty
  obtain ⟨eπ⟩ :=
    hG.nonempty_fundamentalGroup_realization_mulEquiv_freeGroup ((ofSimpleGraph G).vertex v₀)
  let hHur : Additive (Group.Abelianization (FundamentalGroup (Realization (ofSimpleGraph G))
      ((ofSimpleGraph G).vertex v₀))) ≃+
      ((AlgebraicTopology.singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of (Realization (ofSimpleGraph G))) :=
    TauCeti.HurewiczOne.hurewiczHomologyAddEquiv
      (X := TopCat.of (Realization (ofSimpleGraph G))) ((ofSimpleGraph G).vertex v₀)
      (RingEquiv.refl ℤ)
  let hAb : Additive (Group.Abelianization (FundamentalGroup (Realization (ofSimpleGraph G))
      ((ofSimpleGraph G).vertex v₀))) ≃+
      Additive (Group.Abelianization (FreeGroup (Fin (G.edgeSet.ncard + 1 - Nat.card V)))) :=
    MulEquiv.toAdditive (MulEquiv.abelianizationCongr eπ)
  let hFree : Additive (Group.Abelianization (FreeGroup (Fin (G.edgeSet.ncard + 1 - Nat.card V))))
      ≃ₗ[ℤ] (Fin (G.edgeSet.ncard + 1 - Nat.card V) →₀ ℤ) :=
    (FreeGroupBasis.abelianizationBasis
      (FreeGroupBasis.ofFreeGroup (Fin (G.edgeSet.ncard + 1 - Nat.card V)))).repr
  exact ⟨((hHur.symm.trans hAb).toIntLinearEquiv.trans hFree).trans
    (Finsupp.linearEquivFunOnFinite ℤ ℤ _)⟩

/-- **First Betti number (rank of `H₁`) of a finite connected graph**: for a finite connected
simple graph `G` on `V : Type`, `Module.finrank ℤ H₁(|G|; ℤ)` equals
`G.edgeSet.ncard + 1 - Nat.card V`. -/
theorem Connected.finrank_singularHomologyOne_realization {V : Type} [DecidableEq V] [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) :
    Module.finrank ℤ
      (((AlgebraicTopology.singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of (Realization (ofSimpleGraph G)))) =
      G.edgeSet.ncard + 1 - Nat.card V := by
  obtain ⟨e⟩ := hG.nonempty_singularHomologyOne_realization_linearEquiv
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_fin]

end GraphHomology

end SimpleGraph

/-! ### 5. Higher and zeroth singular homology of `1`-dimensional simplicial complexes -/

namespace AbstractSimplicialComplex

section OneDimHomology

universe w u v

/-- **Higher singular homology of `1`-dimensional simplicial complexes vanishes**: if every face
of an abstract simplicial complex `K` has cardinality at most `2` (dimension at most `1`), then
`Hₙ(|K|; R) = 0` for every `n ≥ 2` and every coefficient object `R` in an abelian category with
exact coproducts. -/
theorem isZero_singularHomology_of_dim_le_one {ι : Type w} (K : AbstractSimplicialComplex ι)
    (hK : ∀ s ∈ K, s.card ≤ 2) {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A]
    [AB4OfSize.{w} A] (R : A) {n : ℕ} (hn : 2 ≤ n) :
    IsZero (((AlgebraicTopology.singularHomologyFunctor.{w} A n).obj R).obj
      (TopCat.of (Realization K))) := by
  classical
  let : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  let := realizationCWComplex K
  have hcell : ∀ m ≥ 2, IsEmpty (Topology.RelCWComplex.cell (univ : Set (Realization K)) m) := by
    intro m hm
    refine ⟨fun c ↦ ?_⟩
    have hc : (realizationCellEquiv K m c).val.val.card = m + 1 :=
      (realizationCellEquiv K m c).property
    have hcard : (realizationCellEquiv K m c).val.val.card ≤ 2 :=
      hK _ (realizationCellEquiv K m c).val.property
    omega
  have : Topology.RelCWComplex.FiniteDimensional (univ : Set (Realization K)) :=
    ⟨Filter.eventually_atTop.2 ⟨2, fun m hm ↦ hcell m hm⟩⟩
  have : IsEmpty (Topology.RelCWComplex.cell (univ : Set (Realization K)) n) := hcell n hn
  have hC := TauCeti.isZero_singularHomology_of_isEmpty_cell
    (univ : Set (Realization K)) R n
  exact hC.of_iso (((AlgebraicTopology.singularHomologyFunctor.{w} A n).obj R).mapIso
    (TopCat.isoOfHomeo (Homeomorph.Set.univ _))).symm

/-- **Zeroth singular homology of a path-connected simplicial realization**: if `|K|` is
path-connected, then `H₀(|K|; R) ≃ₗ[R] R` for every ring `R`. -/
@[expose]
def singularHomologyZeroRealizationLinearEquiv {ι : Type w} (K : AbstractSimplicialComplex ι)
    [PathConnectedSpace (Realization K)] (R : Type w) [Ring R] :
    ((AlgebraicTopology.singularHomologyFunctor.{w} (ModuleCat.{w} R) 0).obj
      (ModuleCat.of R R)).obj (TopCat.of (Realization K)) ≃ₗ[R] R :=
  (asIso ((TopCat.of (Realization K)).singularHomology₀ε (ModuleCat.of R R))).toLinearEquiv

end OneDimHomology

end AbstractSimplicialComplex
