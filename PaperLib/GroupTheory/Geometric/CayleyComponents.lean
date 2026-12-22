/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.CayleyHamiltonian
public import PaperLib.Combinatorics.SpectralGraph.OddCycleMoments

import PaperLib.Combinatorics.VertexSpan.Metric

/-!
# Cayley Connected Components, Subgroup Index, Metrics, and Vertex-Transitive Cycle Counting

This module develops reusable infrastructure in the `SimpleGraph` namespace for multiplicative and
additive Cayley graphs (`SimpleGraph.mulCayley` and `SimpleGraph.addCayley`), together with general
vertex-incident simple cycle counting on finite simple graphs, all proved under standard Lean
axioms:

1. **Symmetrization, reachability, coset component bijection, and subgroup index**:
   `SimpleGraph.mulCayley_union_inv` / `SimpleGraph.addCayley_union_neg`, identity-based and
   commutative difference reachability criteria (`SimpleGraph.mulCayley_reachable_one_iff`,
   `SimpleGraph.addCayley_reachable_zero_iff`, `SimpleGraph.addCayley_reachable_iff_sub_mem`), the
   canonical connected-component bijection `SimpleGraph.mulCayleyConnectedComponentEquiv` /
   `SimpleGraph.addCayleyConnectedComponentEquiv` onto left cosets `G ⧸ Subgroup.closure s`,
   cardinal / `ENat.card` / `Nat.card` component-index formulas
   (`SimpleGraph.cardinalMk_connectedComponent_mulCayley`,
   `SimpleGraph.enatCard_connectedComponent_mulCayley`,
   `SimpleGraph.natCard_connectedComponent_mulCayley`), and preconnectedness / index-one
   connectedness criteria (`SimpleGraph.preconnected_mulCayley_iff`,
   `SimpleGraph.connected_mulCayley_iff_index_eq_one`), complementing upstream
   `SimpleGraph.reachable_mulCayley_iff` and `SimpleGraph.connected_mulCayley_iff_closure_eq_top`.
2. **Translation transitivity, group isomorphism transport, distances, eccentricity, and diameter**:
   transitivity of `SimpleGraph.mulCayleyMulLeftIso` / `SimpleGraph.addCayleyAddLeftIso` and
   abelian `SimpleGraph.mulCayleyMulRightIso` / `SimpleGraph.addCayleyAddRightIso`, Cayley graph
   isomorphisms along group isomorphisms (`SimpleGraph.mulCayleyIsoOfImageEq` /
   `SimpleGraph.addCayleyIsoOfImageEq`), translation invariance of `edist`, `dist`, `eccent`,
   `ediam`, and `radius`, and the identity-eccentricity formulas
   `SimpleGraph.ediam_mulCayley_eq_eccent_one` and `SimpleGraph.ediam_mulCayley_eq_iSup_edist_one`.
3. **Vertex-incident unoriented `k`-cycles and vertex-transitive double counting**:
   vertex membership `SimpleGraph.SimpleCycle.HasVert` on unoriented simple cycles, isomorphism
   functoriality `SimpleGraph.SimpleCycle.isoMap`, finite vertex-incident `k`-cycle sets
   `SimpleGraph.cyclesOfLengthAt` and counts `SimpleGraph.cycleCountAt`, the general double-counting
   identity `SimpleGraph.mul_cycleCount_eq_sum_cycleCountAt`, isomorphism invariance
   `SimpleGraph.Iso.cycleCountAt_eq`, vertex-transitive identities
   `SimpleGraph.mul_cycleCount_eq_card_mul_cycleCountAt_of_vertexTransitive` and
   `SimpleGraph.cycleCount_eq_div_of_vertexTransitive`, and Cayley specializations
   `SimpleGraph.mul_cycleCount_mulCayley` / `SimpleGraph.cycleCount_addCayley_eq_div`.
4. **Concrete `ZMod 6` benchmark examples**:
   disconnectedness, `2` connected components, and `3`-cycle counts on
   `addCayley {(2 : ZMod 6)}`, contrasted with connectedness, `1` connected component, and
   `6`-cycle counts on `addCayley {(1 : ZMod 6)}`.

## Main definitions

* `SimpleGraph.mulCayleyConnectedComponentEquiv`,
  `SimpleGraph.addCayleyConnectedComponentEquiv`: canonical bijection between Cayley connected
  components and left cosets `G ⧸ Subgroup.closure s` (resp. `A ⧸ AddSubgroup.closure s`).
* `SimpleGraph.mulCayleyIsoOfImageEq`, `SimpleGraph.addCayleyIsoOfImageEq`: Cayley graph
  isomorphism induced by a group isomorphism mapping `s₁` onto `s₂`.
* `SimpleGraph.SimpleCycle.HasVert`: vertex incidence predicate on unoriented simple cycles.
* `SimpleGraph.SimpleCycle.isoMap`: pushforward of an unoriented simple cycle along a graph
  isomorphism.
* `SimpleGraph.cyclesOfLengthAt`, `SimpleGraph.cycleCountAt`: finite set and cardinality of
  unoriented `k`-cycles passing through a vertex `v`.

## Main results

* `SimpleGraph.mulCayley_union_inv`, `SimpleGraph.addCayley_union_neg`,
  `SimpleGraph.mulCayley_reachable_one_iff`, `SimpleGraph.addCayley_reachable_zero_iff`,
  `SimpleGraph.mulCayley_reachable_iff_div_mem`, `SimpleGraph.addCayley_reachable_iff_sub_mem`,
  `SimpleGraph.cardinalMk_connectedComponent_mulCayley`,
  `SimpleGraph.enatCard_connectedComponent_mulCayley`,
  `SimpleGraph.natCard_connectedComponent_mulCayley`, `SimpleGraph.preconnected_mulCayley_iff`,
  `SimpleGraph.connected_mulCayley_iff_index_eq_one`: symmetrization, reachability, component
  cardinalities, subgroup index, and connectedness criteria.
* `SimpleGraph.exists_mulCayleyMulLeftIso_apply_eq`, `SimpleGraph.mulCayley_vertexTransitive`,
  `SimpleGraph.edist_mulCayley_mul_left`, `SimpleGraph.dist_mulCayley_mul_left`,
  `SimpleGraph.edist_mulCayley_eq_one_left`, `SimpleGraph.dist_mulCayley_eq_one_left`,
  `SimpleGraph.eccent_mulCayley_eq`, `SimpleGraph.ediam_mulCayley_eq_eccent_one`,
  `SimpleGraph.ediam_mulCayley_eq_iSup_edist_one`, `SimpleGraph.radius_mulCayley_eq_eccent_one`,
  `SimpleGraph.radius_mulCayley_eq_ediam`: translation symmetries, distance invariance, constant
  eccentricity, and self-centered diameter/radius equalities.
* `SimpleGraph.SimpleCycle.hasVert_ofWalk_iff`, `SimpleGraph.SimpleCycle.ncard_setOf_hasVert`,
  `SimpleGraph.SimpleCycle.card_filter_hasVert`, `SimpleGraph.mul_cycleCount_eq_sum_cycleCountAt`,
  `SimpleGraph.Iso.cycleCountAt_eq`,
  `SimpleGraph.mul_cycleCount_eq_card_mul_cycleCountAt_of_vertexTransitive`,
  `SimpleGraph.cycleCount_eq_div_of_vertexTransitive`, `SimpleGraph.mul_cycleCount_mulCayley`,
  `SimpleGraph.cycleCount_mulCayley_eq_div`, `SimpleGraph.cycleCount_addCayley_eq_div`:
  vertex-incident cycle double counting and vertex-transitive / Cayley cycle-count formulas.
* `SimpleGraph.natCard_connectedComponent_addCayley_zmod_six_two`,
  `SimpleGraph.not_connected_addCayley_zmod_six_two`,
  `SimpleGraph.natCard_connectedComponent_addCayley_zmod_six_one`,
  `SimpleGraph.connected_addCayley_zmod_six_one`,
  `SimpleGraph.cycleCount_six_addCayley_zmod_six_one`,
  `SimpleGraph.cycleCountAt_six_zero_addCayley_zmod_six_one`,
  `SimpleGraph.cycleCount_three_addCayley_zmod_six_two`: concrete `ZMod 6` examples.

## References

* P. de la Harpe, *Topics in Geometric Group Theory*, Chicago Lectures in Mathematics, University
  of Chicago Press (2000), ISBN 0-226-31721-8.
* R. Diestel, *Graph Theory*, 6th ed., Graduate Texts in Mathematics 173, Springer, Berlin (2025),
  doi:10.1007/978-3-662-70107-2, ISBN 9783662701065.
* C. Godsil and G. Royle, *Algebraic Graph Theory*, Graduate Texts in Mathematics 207,
  Springer-Verlag, New York (2001), Chapter 3, doi:10.1007/978-1-4613-0163-9.
* M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Grundlehren der
  mathematischen Wissenschaften 319, Springer-Verlag, Berlin (1999), Chapter I.8,
  doi:10.1007/978-3-662-12494-9.
* Nico Lorenz, Marc Christian Zimmermann, *Diameter and Girth of Representation Graphs of
  Quadratic Forms*, arXiv:2503.01721 (2025) (source licensed under CC BY 4.0).

## Tags

Cayley graph, connected components, subgroup index, eccentricity, diameter, simple cycle,
vertex-transitive graph, double counting
-/

public section

open scoped Pointwise

namespace SimpleGraph

/-! ### 1. Reachability, Coset Component Bijection, and Subgroup Index -/

section ComponentsAndIndex

section Group

variable {G : Type*} [Group G]

/-- Symmetrizing a subset `s` to `s ∪ s⁻¹` leaves `SimpleGraph.mulCayley` unchanged. -/
@[to_additive
  /-- Symmetrizing a subset `s` to `s ∪ (-s)` leaves `SimpleGraph.addCayley` unchanged. -/]
theorem mulCayley_union_inv (s : Set G) : mulCayley (s ∪ s⁻¹) = mulCayley s := by
  rw [mulCayley_union, mulCayley_inv, sup_idem]

/-- A vertex `v` is reachable from `1` in `SimpleGraph.mulCayley s` if and only if
`v ∈ Subgroup.closure s`. -/
@[to_additive (attr := simp, grind =)
  /-- A vertex `v` is reachable from `0` in `SimpleGraph.addCayley s` if and only if
  `v ∈ AddSubgroup.closure s`. -/]
theorem mulCayley_reachable_one_iff {s : Set G} {v : G} :
    (mulCayley s).Reachable 1 v ↔ v ∈ Subgroup.closure s := by
  rw [reachable_mulCayley_iff, inv_one, one_mul]

/-- The identity `1` is reachable from `u` in `SimpleGraph.mulCayley s` if and only if
`u ∈ Subgroup.closure s`. -/
@[to_additive (attr := simp, grind =)
  /-- Zero is reachable from `u` in `SimpleGraph.addCayley s` if and only if
  `u ∈ AddSubgroup.closure s`. -/]
theorem mulCayley_reachable_one_right_iff {s : Set G} {u : G} :
    (mulCayley s).Reachable u 1 ↔ u ∈ Subgroup.closure s := by
  rw [reachable_comm, mulCayley_reachable_one_iff]

/-- Canonical bijection between the connected components of `SimpleGraph.mulCayley s` and the left
coset space `G ⧸ Subgroup.closure s`, sending the component of `g` to `QuotientGroup.mk g`. -/
@[expose, to_additive
  /-- Canonical bijection between the connected components of `SimpleGraph.addCayley s` and the
  coset space `G ⧸ AddSubgroup.closure s`, sending the component of `g` to
  `QuotientAddGroup.mk g`. -/]
def mulCayleyConnectedComponentEquiv (s : Set G) :
    (mulCayley s).ConnectedComponent ≃ G ⧸ Subgroup.closure s where
  toFun := Quot.lift (fun g : G ↦ (QuotientGroup.mk g : G ⧸ Subgroup.closure s))
    fun _ _ h ↦ QuotientGroup.eq.mpr (reachable_mulCayley_iff.mp h)
  invFun q := Quotient.liftOn' q (fun g : G ↦ (mulCayley s).connectedComponentMk g)
    fun _ _ h ↦ ConnectedComponent.eq.mpr
      (reachable_mulCayley_iff.mpr (QuotientGroup.leftRel_apply.mp h))
  left_inv := ConnectedComponent.ind fun _ ↦ rfl
  right_inv q := QuotientGroup.induction_on q fun _ ↦ rfl

/-- Definitional unfolding of `SimpleGraph.mulCayleyConnectedComponentEquiv`. -/
@[to_additive
  /-- Definitional unfolding of `SimpleGraph.addCayleyConnectedComponentEquiv`. -/]
lemma mulCayleyConnectedComponentEquiv_def (s : Set G) :
    mulCayleyConnectedComponentEquiv s =
      { toFun := Quot.lift (fun g : G ↦ (QuotientGroup.mk g : G ⧸ Subgroup.closure s))
          fun _ _ h ↦ QuotientGroup.eq.mpr (reachable_mulCayley_iff.mp h)
        invFun := fun q ↦ Quotient.liftOn' q (fun g : G ↦ (mulCayley s).connectedComponentMk g)
          fun _ _ h ↦ ConnectedComponent.eq.mpr
            (reachable_mulCayley_iff.mpr (QuotientGroup.leftRel_apply.mp h))
        left_inv := ConnectedComponent.ind fun _ ↦ rfl
        right_inv := fun q ↦ QuotientGroup.induction_on q fun _ ↦ rfl } :=
  rfl

/-- Evaluation of `SimpleGraph.mulCayleyConnectedComponentEquiv` on a connected component
representative. -/
@[to_additive (attr := simp, grind =)
  /-- Evaluation of `SimpleGraph.addCayleyConnectedComponentEquiv` on a connected
  component representative. -/]
lemma mulCayleyConnectedComponentEquiv_mk (s : Set G) (g : G) :
    mulCayleyConnectedComponentEquiv s ((mulCayley s).connectedComponentMk g) =
      (QuotientGroup.mk g : G ⧸ Subgroup.closure s) := rfl

/-- Evaluation of `(SimpleGraph.mulCayleyConnectedComponentEquiv s).symm` on a left
coset representative. -/
@[to_additive (attr := simp, grind =)
  /-- Evaluation of `(SimpleGraph.addCayleyConnectedComponentEquiv s).symm` on a coset
  representative. -/]
lemma mulCayleyConnectedComponentEquiv_symm_mk (s : Set G) (g : G) :
    (mulCayleyConnectedComponentEquiv s).symm (QuotientGroup.mk g : G ⧸ Subgroup.closure s) =
      (mulCayley s).connectedComponentMk g := rfl

/-- Cardinality of the connected components of `SimpleGraph.mulCayley s` equals the cardinality of
the coset space `G ⧸ Subgroup.closure s`. -/
@[to_additive
  /-- Cardinality of the connected components of `SimpleGraph.addCayley s` equals the cardinality of
  the coset space `G ⧸ AddSubgroup.closure s`. -/]
theorem cardinalMk_connectedComponent_mulCayley (s : Set G) :
    Cardinal.mk (mulCayley s).ConnectedComponent = Cardinal.mk (G ⧸ Subgroup.closure s) :=
  Cardinal.mk_congr (mulCayleyConnectedComponentEquiv s)

/-- Extended natural cardinality `ENat.card` of the connected components of
`SimpleGraph.mulCayley s` equals `ENat.card (G ⧸ Subgroup.closure s)`. -/
@[to_additive
  /-- Extended natural cardinality `ENat.card` of the connected components of
  `SimpleGraph.addCayley s` equals `ENat.card (G ⧸ AddSubgroup.closure s)`. -/]
theorem enatCard_connectedComponent_mulCayley (s : Set G) :
    ENat.card (mulCayley s).ConnectedComponent = ENat.card (G ⧸ Subgroup.closure s) :=
  ENat.card_congr (mulCayleyConnectedComponentEquiv s)

/-- The `Nat.card` number of connected components of `SimpleGraph.mulCayley s` equals the subgroup
index `(Subgroup.closure s).index`. -/
@[to_additive
  /-- The `Nat.card` number of connected components of `SimpleGraph.addCayley s` equals the
  additive subgroup index `(AddSubgroup.closure s).index`. -/]
theorem natCard_connectedComponent_mulCayley (s : Set G) :
    Nat.card (mulCayley s).ConnectedComponent = (Subgroup.closure s).index :=
  Nat.card_congr (mulCayleyConnectedComponentEquiv s)

/-- `SimpleGraph.mulCayley s` is preconnected if and only if `Subgroup.closure s = ⊤`. -/
@[to_additive
  /-- `SimpleGraph.addCayley s` is preconnected if and only if `AddSubgroup.closure s = ⊤`. -/]
theorem preconnected_mulCayley_iff (s : Set G) :
    (mulCayley s).Preconnected ↔ Subgroup.closure s = ⊤ := by
  rw [← connected_mulCayley_iff_closure_eq_top, connected_iff]
  exact ⟨fun h ↦ ⟨h, inferInstance⟩, fun h ↦ h.1⟩

/-- `SimpleGraph.mulCayley s` is connected if and only if `(Subgroup.closure s).index = 1`. -/
@[to_additive connected_addCayley_iff_index_eq_one
  /-- `SimpleGraph.addCayley s` is connected if and only if `(AddSubgroup.closure s).index = 1`. -/]
theorem connected_mulCayley_iff_index_eq_one (s : Set G) :
    (mulCayley s).Connected ↔ (Subgroup.closure s).index = 1 := by
  rw [← card_connectedComponent_eq_one_iff, natCard_connectedComponent_mulCayley]

end Group

section CommGroup
variable {G : Type*} [CommGroup G]

/-- In a commutative group, `u` and `v` are reachable in `SimpleGraph.mulCayley s` if and only if
`u / v ∈ Subgroup.closure s`. -/
@[to_additive
  /-- In an additive commutative group, `u` and `v` are reachable in `SimpleGraph.addCayley s` if
  and only if `u - v ∈ AddSubgroup.closure s`. -/]
theorem mulCayley_reachable_iff_div_mem {s : Set G} {u v : G} :
    (mulCayley s).Reachable u v ↔ u / v ∈ Subgroup.closure s := by
  rw [reachable_comm, reachable_mulCayley_iff, div_eq_mul_inv, mul_comm]

/-- In a commutative group, `u` and `v` are reachable in `SimpleGraph.mulCayley s` if and only if
`v / u ∈ Subgroup.closure s`. -/
@[to_additive
  /-- In an additive commutative group, `u` and `v` are reachable in `SimpleGraph.addCayley s` if
  and only if `v - u ∈ AddSubgroup.closure s`. -/]
theorem mulCayley_reachable_iff_div_mem_swap {s : Set G} {u v : G} :
    (mulCayley s).Reachable u v ↔ v / u ∈ Subgroup.closure s := by
  rw [reachable_mulCayley_iff, div_eq_mul_inv, mul_comm]

end CommGroup

end ComponentsAndIndex

/-! ### 2. Group Isomorphism Transport, Translation Symmetries, Metrics, and Diameter -/

section SymmetriesAndDiameter

section Mul

variable {M₁ M₂ : Type*} [Mul M₁] [Mul M₂]

/-- Graph isomorphism between multiplicative Cayley graphs induced by a multiplicative equivalence
`e : M₁ ≃* M₂` mapping `s₁` onto `s₂`. -/
@[expose, to_additive
  /-- Graph isomorphism between additive Cayley graphs induced by an additive equivalence
  `e : M₁ ≃+ M₂` mapping `s₁` onto `s₂`. -/]
def mulCayleyIsoOfImageEq (e : M₁ ≃* M₂) {s₁ : Set M₁} {s₂ : Set M₂} (hs : e '' s₁ = s₂) :
    mulCayley s₁ ≃g mulCayley s₂ where
  toEquiv := e.toEquiv
  map_rel_iff' {u v} := by
    change (mulCayley s₂).Adj (e u) (e v) ↔ (mulCayley s₁).Adj u v
    rw [mulCayley_adj', mulCayley_adj', e.injective.ne_iff, ← hs]
    refine and_congr_right' ⟨?_, ?_⟩
    · rintro ⟨_, ⟨g, hg, rfl⟩, h | h⟩
      · exact ⟨g, hg, Or.inl (e.injective ((map_mul e u g).trans h))⟩
      · exact ⟨g, hg, Or.inr (e.injective (h.trans (map_mul e v g).symm))⟩
    · rintro ⟨g, hg, rfl | rfl⟩
      · exact ⟨e g, ⟨g, hg, rfl⟩, Or.inl (map_mul e u g).symm⟩
      · exact ⟨e g, ⟨g, hg, rfl⟩, Or.inr (map_mul e v g)⟩

/-- Definitional unfolding of `SimpleGraph.mulCayleyIsoOfImageEq` on the underlying
equivalence. -/
@[to_additive
  /-- Definitional unfolding of `SimpleGraph.addCayleyIsoOfImageEq` on the underlying
  equivalence. -/]
lemma mulCayleyIsoOfImageEq_toEquiv (e : M₁ ≃* M₂) {s₁ : Set M₁} {s₂ : Set M₂}
    (hs : e '' s₁ = s₂) :
    (mulCayleyIsoOfImageEq e hs).toEquiv = e.toEquiv := rfl

/-- Evaluation of `SimpleGraph.mulCayleyIsoOfImageEq`. -/
@[to_additive (attr := simp, grind =)
  /-- Evaluation of `SimpleGraph.addCayleyIsoOfImageEq`. -/]
lemma mulCayleyIsoOfImageEq_apply (e : M₁ ≃* M₂) {s₁ : Set M₁} {s₂ : Set M₂}
    (hs : e '' s₁ = s₂) (x : M₁) :
    mulCayleyIsoOfImageEq e hs x = e x := rfl

/-- Evaluation of `(SimpleGraph.mulCayleyIsoOfImageEq e hs).symm`. -/
@[to_additive (attr := simp, grind =)
  /-- Evaluation of `(SimpleGraph.addCayleyIsoOfImageEq e hs).symm`. -/]
lemma mulCayleyIsoOfImageEq_symm_apply (e : M₁ ≃* M₂) {s₁ : Set M₁} {s₂ : Set M₂}
    (hs : e '' s₁ = s₂) (y : M₂) :
    (mulCayleyIsoOfImageEq e hs).symm y = e.symm y := rfl

end Mul

section Group

variable {G : Type*} [Group G]

/-- Left-translation automorphisms `SimpleGraph.mulCayleyMulLeftIso` act transitively on `G`. -/
@[to_additive
  /-- Left-addition automorphisms `SimpleGraph.addCayleyAddLeftIso` act transitively on `G`. -/]
theorem exists_mulCayleyMulLeftIso_apply_eq (s : Set G) (u v : G) :
    ∃ g : G, mulCayleyMulLeftIso s g u = v :=
  ⟨v * u⁻¹, inv_mul_cancel_right v u⟩

/-- Every Cayley graph `SimpleGraph.mulCayley s` on a group is vertex-transitive. -/
@[to_additive
  /-- Every additive Cayley graph `SimpleGraph.addCayley s` on an additive group is
  vertex-transitive. -/]
theorem mulCayley_vertexTransitive (s : Set G) :
    ∀ u v : G, ∃ φ : mulCayley s ≃g mulCayley s, φ u = v :=
  fun u v ↦ ⟨mulCayleyMulLeftIso s (v * u⁻¹), inv_mul_cancel_right v u⟩

/-- Left multiplication preserves extended shortest-walk distances in `SimpleGraph.mulCayley s`. -/
@[to_additive (attr := simp, grind =)
  /-- Left addition preserves extended shortest-walk distances in `SimpleGraph.addCayley s`. -/]
theorem edist_mulCayley_mul_left (s : Set G) (g u v : G) :
    (mulCayley s).edist (g * u) (g * v) = (mulCayley s).edist u v :=
  (mulCayleyMulLeftIso s g).edist_eq u v

/-- Left multiplication preserves integer shortest-walk distances in `SimpleGraph.mulCayley s`. -/
@[to_additive (attr := simp, grind =)
  /-- Left addition preserves integer shortest-walk distances in `SimpleGraph.addCayley s`. -/]
theorem dist_mulCayley_mul_left (s : Set G) (g u v : G) :
    (mulCayley s).dist (g * u) (g * v) = (mulCayley s).dist u v :=
  (mulCayleyMulLeftIso s g).dist_eq u v

/-- Extended distance in `SimpleGraph.mulCayley s` reduces to extended distance from `1` to
`u⁻¹ * v`. -/
@[to_additive
  /-- Extended distance in `SimpleGraph.addCayley s` reduces to extended distance from `0` to
  `-u + v`. -/]
theorem edist_mulCayley_eq_one_left (s : Set G) (u v : G) :
    (mulCayley s).edist u v = (mulCayley s).edist 1 (u⁻¹ * v) := by
  simpa using (edist_mulCayley_mul_left s u⁻¹ u v).symm

/-- Integer shortest-walk distance in `SimpleGraph.mulCayley s` reduces to distance from `1` to
`u⁻¹ * v`. -/
@[to_additive
  /-- Integer shortest-walk distance in `SimpleGraph.addCayley s` reduces to distance from `0` to
  `-u + v`. -/]
theorem dist_mulCayley_eq_one_left (s : Set G) (u v : G) :
    (mulCayley s).dist u v = (mulCayley s).dist 1 (u⁻¹ * v) := by
  simpa using (dist_mulCayley_mul_left s u⁻¹ u v).symm

/-- Every vertex in `SimpleGraph.mulCayley s` has the same eccentricity as `1`. -/
@[to_additive
  /-- Every vertex in `SimpleGraph.addCayley s` has the same eccentricity as `0`. -/]
theorem eccent_mulCayley_eq (s : Set G) (u : G) :
    (mulCayley s).eccent u = (mulCayley s).eccent 1 := by
  simpa using (mulCayleyMulLeftIso s u).eccent_eq 1

/-- Left multiplication preserves vertex eccentricity in `SimpleGraph.mulCayley s`. -/
@[to_additive (attr := simp)
  /-- Left addition preserves vertex eccentricity in `SimpleGraph.addCayley s`. -/]
theorem eccent_mulCayley_mul_left (s : Set G) (g u : G) :
    (mulCayley s).eccent (g * u) = (mulCayley s).eccent u :=
  (mulCayleyMulLeftIso s g).eccent_eq u

/-- The extended diameter of `SimpleGraph.mulCayley s` equals the eccentricity of `1`. -/
@[to_additive
  /-- The extended diameter of `SimpleGraph.addCayley s` equals the eccentricity of `0`. -/]
theorem ediam_mulCayley_eq_eccent_one (s : Set G) :
    (mulCayley s).ediam = (mulCayley s).eccent 1 := by
  rw [ediam]; simp_rw [eccent_mulCayley_eq]; exact iSup_const

/-- The extended diameter of `SimpleGraph.mulCayley s` equals `⨆ v : G, (mulCayley s).edist 1 v`. -/
@[to_additive
  /-- The extended diameter of `SimpleGraph.addCayley s` equals
  `⨆ v : G, (addCayley s).edist 0 v`. -/]
theorem ediam_mulCayley_eq_iSup_edist_one (s : Set G) :
    (mulCayley s).ediam = ⨆ v : G, (mulCayley s).edist 1 v := by
  rw [ediam_mulCayley_eq_eccent_one, eccent_def]

/-- Every Cayley graph `SimpleGraph.mulCayley s` is self-centered: its radius equals `eccent 1`. -/
@[to_additive
  /-- Every additive Cayley graph `SimpleGraph.addCayley s` is self-centered: its radius equals
  `eccent 0`. -/]
theorem radius_mulCayley_eq_eccent_one (s : Set G) :
    (mulCayley s).radius = (mulCayley s).eccent 1 := by
  rw [radius]; simp_rw [eccent_mulCayley_eq]; exact iInf_const

/-- The radius of `SimpleGraph.mulCayley s` equals its extended diameter. -/
@[to_additive
  /-- The radius of `SimpleGraph.addCayley s` equals its extended diameter. -/]
theorem radius_mulCayley_eq_ediam (s : Set G) :
    (mulCayley s).radius = (mulCayley s).ediam := by
  rw [radius_mulCayley_eq_eccent_one, ediam_mulCayley_eq_eccent_one]

end Group

section CommGroup
variable {G : Type*} [CommGroup G]

/-- Right-multiplication automorphisms `SimpleGraph.mulCayleyMulRightIso` act transitively on a
commutative group `G`. -/
@[to_additive
  /-- Right-addition automorphisms `SimpleGraph.addCayleyAddRightIso` act transitively on an
  additive commutative group `G`. -/]
theorem exists_mulCayleyMulRightIso_apply_eq (s : Set G) (u v : G) :
    ∃ g : G, mulCayleyMulRightIso s g u = v :=
  ⟨u⁻¹ * v, mul_inv_cancel_left u v⟩

/-- Right multiplication preserves extended distances in `SimpleGraph.mulCayley s` on a
commutative group. -/
@[to_additive (attr := simp, grind =)
  /-- Right addition preserves extended distances in `SimpleGraph.addCayley s` on an additive
  commutative group. -/]
theorem edist_mulCayley_mul_right (s : Set G) (g u v : G) :
    (mulCayley s).edist (u * g) (v * g) = (mulCayley s).edist u v :=
  (mulCayleyMulRightIso s g).edist_eq u v

/-- Right multiplication preserves integer shortest-walk distances in `SimpleGraph.mulCayley s` on
a commutative group. -/
@[to_additive (attr := simp, grind =)
  /-- Right addition preserves integer shortest-walk distances in `SimpleGraph.addCayley s` on an
  additive commutative group. -/]
theorem dist_mulCayley_mul_right (s : Set G) (g u v : G) :
    (mulCayley s).dist (u * g) (v * g) = (mulCayley s).dist u v :=
  (mulCayleyMulRightIso s g).dist_eq u v

/-- On a commutative group, extended distance in `SimpleGraph.mulCayley s` equals extended distance
from `1` to `v / u`. -/
@[to_additive
  /-- On an additive commutative group, extended distance in `SimpleGraph.addCayley s` equals
  extended distance from `0` to `v - u`. -/]
theorem edist_mulCayley_eq_one_div (s : Set G) (u v : G) :
    (mulCayley s).edist u v = (mulCayley s).edist 1 (v / u) := by
  rw [edist_mulCayley_eq_one_left, div_eq_mul_inv, mul_comm]

/-- On a commutative group, extended distance in `SimpleGraph.mulCayley s` equals extended distance
from `1` to `u / v`. -/
@[to_additive
  /-- On an additive commutative group, extended distance in `SimpleGraph.addCayley s` equals
  extended distance from `0` to `u - v`. -/]
theorem edist_mulCayley_eq_one_div_swap (s : Set G) (u v : G) :
    (mulCayley s).edist u v = (mulCayley s).edist 1 (u / v) := by
  rw [edist_comm, edist_mulCayley_eq_one_div]

/-- On a commutative group, integer distance in `SimpleGraph.mulCayley s` equals integer distance
from `1` to `v / u`. -/
@[to_additive
  /-- On an additive commutative group, integer distance in `SimpleGraph.addCayley s` equals
  integer distance from `0` to `v - u`. -/]
theorem dist_mulCayley_eq_one_div (s : Set G) (u v : G) :
    (mulCayley s).dist u v = (mulCayley s).dist 1 (v / u) := by
  rw [dist_mulCayley_eq_one_left, div_eq_mul_inv, mul_comm]

/-- On a commutative group, integer distance in `SimpleGraph.mulCayley s` equals integer distance
from `1` to `u / v`. -/
@[to_additive
  /-- On an additive commutative group, integer distance in `SimpleGraph.addCayley s` equals
  integer distance from `0` to `u - v`. -/]
theorem dist_mulCayley_eq_one_div_swap (s : Set G) (u v : G) :
    (mulCayley s).dist u v = (mulCayley s).dist 1 (u / v) := by
  rw [dist_comm, dist_mulCayley_eq_one_div]

end CommGroup

end SymmetriesAndDiameter

/-! ### 3. Unoriented `k`-Cycles Incident to a Vertex and Vertex-Transitive Double Counting -/

namespace SimpleCycle

section HasVert

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Predicate asserting that a vertex `v` lies on an unoriented simple cycle `γ`, meaning `v` is
incident to at least one edge of `γ`. -/
@[expose]
def HasVert (γ : SimpleCycle G) (v : V) : Prop := ∃ e ∈ γ.edges, v ∈ e

/-- Definitional unfolding of `SimpleGraph.SimpleCycle.HasVert`. -/
lemma hasVert_def (γ : SimpleCycle G) (v : V) : γ.HasVert v = (∃ e ∈ γ.edges, v ∈ e) := rfl

/-- Characterization of vertex incidence on an unoriented simple cycle. -/
@[grind =] lemma hasVert_iff {γ : SimpleCycle G} {v : V} :
    γ.HasVert v ↔ ∃ e ∈ γ.edges, v ∈ e := Iff.rfl

private lemma exists_mem_edges_of_mem_support {a b : V} (p : G.Walk a b) (hp : ¬ p.Nil) {v : V}
    (hv : v ∈ p.support) : ∃ e ∈ p.edges, v ∈ e := by
  induction p with
  | nil => exact (hp Walk.Nil.nil).elim
  | @cons x y z h q ih =>
    rw [Walk.support_cons, List.mem_cons] at hv
    rcases hv with rfl | hvq
    · exact ⟨s(v, y), List.mem_cons_self, Sym2.mem_mk_left v y⟩
    · cases q with
      | nil =>
        rw [Walk.support_nil, List.mem_singleton] at hvq
        subst hvq
        exact ⟨s(x, v), List.mem_cons_self, Sym2.mem_mk_right x v⟩
      | cons h' r =>
        obtain ⟨e, he, hve⟩ := ih (by simp) hvq
        exact ⟨e, List.mem_cons_of_mem _ he, hve⟩

/-- A vertex `v` lies on `SimpleCycle.ofWalk c hc` if and only if `v ∈ c.support`. -/
@[simp, grind =]
theorem hasVert_ofWalk_iff {u : V} (c : G.Walk u u) (hc : c.IsCycle) (v : V) :
    (ofWalk c hc).HasVert v ↔ v ∈ c.support := by
  rw [hasVert_iff]
  refine ⟨?_, exists_mem_edges_of_mem_support c hc.not_nil⟩
  rintro ⟨e, he, hve⟩
  rw [mem_edges_ofWalk_iff] at he
  induction e using Sym2.ind with
  | _ a b =>
    rcases Sym2.mem_iff.mp hve with rfl | rfl
    · exact c.fst_mem_support_of_mem_edges he
    · exact c.snd_mem_support_of_mem_edges he

/-- At every vertex `v` satisfying `γ.HasVert v`, exactly `2` edges of `γ` contain `v`. -/
theorem card_edges_incident_of_hasVert [DecidableEq V] (γ : SimpleCycle G) {v : V}
    (hv : γ.HasVert v) :
    (γ.edges.filter fun e ↦ v ∈ e).card = 2 :=
  γ.card_edges_incident_of_mem hv

/-- The set `{v : V | γ.HasVert v}` of vertices on an unoriented simple cycle `γ` is finite. -/
theorem finite_setOf_hasVert (γ : SimpleCycle G) : {v : V | γ.HasVert v}.Finite := by
  obtain ⟨u, c, hc, rfl⟩ := γ.exists_ofWalk_eq
  refine c.support.finite_toSet.subset fun v hv ↦ ?_
  simpa using hv

private lemma mem_support_iff_mem_tail_of_isCycle {u : V} {c : G.Walk u u} (hc : c.IsCycle)
    (v : V) :
    v ∈ c.support ↔ v ∈ c.support.tail := by
  cases hc_eq : c with
  | nil => exact (hc.ne_nil hc_eq).elim
  | @cons _ w _ h₁ q =>
    simp only [Walk.support_cons, List.mem_cons, List.tail_cons]
    exact ⟨fun h ↦ h.elim (fun heq ↦ heq ▸ q.end_mem_support) id, Or.inr⟩

/-- The vertex set `{v : V | γ.HasVert v}` of an unoriented simple cycle `γ` has exact cardinality
`γ.length`. -/
theorem ncard_setOf_hasVert (γ : SimpleCycle G) :
    {v : V | γ.HasVert v}.ncard = γ.length := by
  classical
  obtain ⟨u, c, hc, rfl⟩ := γ.exists_ofWalk_eq
  have hset : {v : V | (ofWalk c hc).HasVert v} = (c.support.tail.toFinset : Set V) := by
    ext v
    simp [mem_support_iff_mem_tail_of_isCycle hc]
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hc.support_nodup,
    List.length_tail, Walk.length_support, Nat.add_sub_cancel, length_ofWalk]

/-- On a finite vertex type `V`, filtering `Finset.univ` by `γ.HasVert` yields a finset of
cardinality `γ.length`. -/
theorem card_filter_hasVert [Fintype V] (γ : SimpleCycle G) [DecidablePred γ.HasVert] :
    (Finset.univ.filter γ.HasVert).card = γ.length := by
  classical
  obtain ⟨u, c, hc, rfl⟩ := γ.exists_ofWalk_eq
  have hfin : Finset.univ.filter (ofWalk c hc).HasVert = c.support.tail.toFinset := by
    ext v
    simp [mem_support_iff_mem_tail_of_isCycle hc]
  rw [Finset.filter_congr_decidable, hfin, List.toFinset_card_of_nodup hc.support_nodup,
    List.length_tail, Walk.length_support, Nat.add_sub_cancel, length_ofWalk]

/-- Graph isomorphisms preserve `SimpleGraph.IsSimpleCycleEdgeSet` under edge pushforward. -/
theorem isSimpleCycleEdgeSet_map (φ : G ≃g H) {s : Finset (Sym2 V)}
    (hs : G.IsSimpleCycleEdgeSet s) :
    H.IsSimpleCycleEdgeSet (s.map ⟨Sym2.map φ, Sym2.map.injective φ.injective⟩) := by
  obtain ⟨u, c, hc, hmem⟩ := hs
  refine ⟨φ u, c.map φ.toHom, hc.map φ.injective, fun x ↦ ?_⟩
  rw [Finset.mem_map, Function.Embedding.coeFn_mk, Walk.edges_map, List.mem_map]
  exact ⟨fun ⟨y, hy, hx⟩ ↦ ⟨y, (hmem y).mp hy, hx⟩,
    fun ⟨y, hy, hx⟩ ↦ ⟨y, (hmem y).mpr hy, hx⟩⟩

/-- Pushforward of an unoriented simple cycle along a graph isomorphism `φ : G ≃g H`. -/
@[expose]
def isoMap (φ : G ≃g H) (γ : SimpleCycle G) : SimpleCycle H :=
  ⟨γ.edges.map ⟨Sym2.map φ, Sym2.map.injective φ.injective⟩,
    isSimpleCycleEdgeSet_map φ γ.isSimpleCycleEdgeSet⟩

/-- Definitional unfolding of `SimpleGraph.SimpleCycle.isoMap`. -/
lemma isoMap_def (φ : G ≃g H) (γ : SimpleCycle G) :
    γ.isoMap φ = ⟨γ.edges.map ⟨Sym2.map φ, Sym2.map.injective φ.injective⟩,
      isSimpleCycleEdgeSet_map φ γ.isSimpleCycleEdgeSet⟩ := rfl

/-- The edges of `γ.isoMap φ` are the `Sym2.map φ` image of `γ.edges`. -/
@[simp, grind =] lemma edges_isoMap (φ : G ≃g H) (γ : SimpleCycle G) :
    (γ.isoMap φ).edges = γ.edges.map ⟨Sym2.map φ, Sym2.map.injective φ.injective⟩ := rfl

/-- Graph-isomorphism pushforward preserves simple cycle length. -/
@[simp, grind =] lemma length_isoMap (φ : G ≃g H) (γ : SimpleCycle G) :
    (γ.isoMap φ).length = γ.length := by
  rw [length_def, edges_isoMap, Finset.card_map, ← length_def]

/-- Pushing a simple cycle forward along `φ` and back along `φ.symm` returns the original cycle. -/
@[simp] lemma isoMap_symm_isoMap (φ : G ≃g H) (γ : SimpleCycle G) :
    (γ.isoMap φ).isoMap φ.symm = γ := by
  apply ext; ext e
  simp only [edges_isoMap, Finset.mem_map, Function.Embedding.coeFn_mk]
  refine ⟨?_, fun he ↦ ⟨Sym2.map φ e, ⟨e, he, rfl⟩, by simp [Sym2.map_map]⟩⟩
  rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  simpa [Sym2.map_map] using hz

/-- Vertex incidence commutes with graph-isomorphism pushforward `isoMap`. -/
@[simp, grind =] theorem hasVert_isoMap_iff (φ : G ≃g H) (γ : SimpleCycle G) (v : V) :
    (γ.isoMap φ).HasVert (φ v) ↔ γ.HasVert v := by
  simp only [hasVert_iff, edges_isoMap, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, hv⟩
    refine ⟨e, he, ?_⟩
    induction e using Sym2.ind with
    | _ a b =>
      change φ v ∈ s(φ a, φ b) at hv
      rw [Sym2.mem_iff, φ.injective.eq_iff, φ.injective.eq_iff] at hv
      exact Sym2.mem_iff.mpr hv
  · rintro ⟨e, he, hv⟩
    refine ⟨Sym2.map φ e, ⟨e, he, rfl⟩, ?_⟩
    induction e using Sym2.ind with
    | _ a b =>
      change φ v ∈ s(φ a, φ b)
      rw [Sym2.mem_iff, φ.injective.eq_iff, φ.injective.eq_iff]
      exact Sym2.mem_iff.mp hv

end HasVert

end SimpleCycle

section VertexCycleCounting

variable {V W : Type*}

/-- Finite set of unoriented simple cycles of length `k` in `G` that pass through `v`. -/
@[expose]
noncomputable def cyclesOfLengthAt (G : SimpleGraph V) [Fintype V] (k : ℕ) (v : V) :
    Finset (SimpleCycle G) := by
  classical
  exact (G.cyclesOfLength k).filter fun γ ↦ γ.HasVert v

/-- Unfolding of `SimpleGraph.cyclesOfLengthAt` as a filter over `G.cyclesOfLength k`. -/
lemma cyclesOfLengthAt_def (G : SimpleGraph V) [Fintype V] (k : ℕ) (v : V)
    [DecidablePred fun γ : SimpleCycle G ↦ γ.HasVert v] :
    G.cyclesOfLengthAt k v = (G.cyclesOfLength k).filter fun γ ↦ γ.HasVert v := by
  unfold cyclesOfLengthAt
  apply Finset.filter_congr_decidable

/-- Membership characterization for `SimpleGraph.cyclesOfLengthAt`. -/
@[simp, grind =]
theorem mem_cyclesOfLengthAt (G : SimpleGraph V) [Fintype V] (k : ℕ) (v : V)
    (γ : SimpleCycle G) :
    γ ∈ G.cyclesOfLengthAt k v ↔ γ.length = k ∧ γ.HasVert v := by
  classical
  rw [cyclesOfLengthAt_def, Finset.mem_filter, mem_cyclesOfLength]

/-- Number of unoriented simple cycles of length `k` in `G` passing through `v`. -/
@[expose]
noncomputable def cycleCountAt (G : SimpleGraph V) [Fintype V] (k : ℕ) (v : V) : ℕ :=
  (G.cyclesOfLengthAt k v).card

/-- Definitional unfolding of `SimpleGraph.cycleCountAt`. -/
lemma cycleCountAt_def (G : SimpleGraph V) [Fintype V] (k : ℕ) (v : V) :
    G.cycleCountAt k v = (G.cyclesOfLengthAt k v).card := rfl

/-- For `k < 3`, no unoriented simple cycle of length `k` passes through `v`. -/
lemma cyclesOfLengthAt_eq_empty_of_lt_three (G : SimpleGraph V) [Fintype V] {k : ℕ} (hk : k < 3)
    (v : V) :
    G.cyclesOfLengthAt k v = ∅ := by
  classical
  rw [cyclesOfLengthAt_def, cyclesOfLength_eq_empty_of_lt_three G hk, Finset.filter_empty]

/-- For `k < 3`, `G.cycleCountAt k v = 0`. -/
lemma cycleCountAt_eq_zero_of_lt_three (G : SimpleGraph V) [Fintype V] {k : ℕ} (hk : k < 3)
    (v : V) :
    G.cycleCountAt k v = 0 := by
  rw [cycleCountAt_def, cyclesOfLengthAt_eq_empty_of_lt_three G hk v, Finset.card_empty]

/-- **Double-Counting Identity for Unoriented `k`-Cycles**: in any finite simple graph `G`,
summing the number of incident `k`-cycles over all vertices yields `k * G.cycleCount k`. -/
theorem mul_cycleCount_eq_sum_cycleCountAt [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    k * G.cycleCount k = ∑ v : V, G.cycleCountAt k v := by
  classical
  simp_rw [cycleCountAt_def, cyclesOfLengthAt_def, Finset.card_filter]
  rw [Finset.sum_comm]
  have hinner : ∀ γ ∈ G.cyclesOfLength k,
      (∑ v : V, if γ.HasVert v then 1 else 0) = k := by
    intro γ hγ
    rw [← Finset.card_filter, γ.card_filter_hasVert, (mem_cyclesOfLength G k γ).mp hγ]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm, cycleCount_def]

/-- Graph isomorphisms preserve the number of unoriented `k`-cycles passing through a vertex. -/
@[simp]
theorem Iso.cycleCountAt_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (k : ℕ) (v : V) :
    H.cycleCountAt k (φ v) = G.cycleCountAt k v := by
  rw [cycleCountAt_def, cycleCountAt_def]
  symm
  refine Finset.card_bij (fun γ _ ↦ γ.isoMap φ) ?_ ?_ ?_
  · intro γ hγ
    rw [mem_cyclesOfLengthAt] at hγ ⊢
    rwa [SimpleCycle.length_isoMap, SimpleCycle.hasVert_isoMap_iff]
  · intro γ₁ _ γ₂ _ heq
    have h1 := congrArg (SimpleCycle.isoMap φ.symm) heq
    simpa using h1
  · intro γ' hγ'
    rw [mem_cyclesOfLengthAt] at hγ'
    refine ⟨γ'.isoMap φ.symm, ?_, ?_⟩
    · rw [mem_cyclesOfLengthAt, SimpleCycle.length_isoMap]
      have hv : (γ'.isoMap φ.symm).HasVert (φ.symm (φ v)) ↔ γ'.HasVert (φ v) :=
        SimpleCycle.hasVert_isoMap_iff φ.symm γ' (φ v)
      rw [φ.symm_apply_apply v] at hv
      exact ⟨hγ'.1, hv.mpr hγ'.2⟩
    · exact SimpleCycle.isoMap_symm_isoMap φ.symm γ'

/-- On any finite vertex-transitive simple graph `G`, `k * G.cycleCount k` equals
`Fintype.card V * G.cycleCountAt k v₀` for every base vertex `v₀ : V` and every `k : ℕ`. -/
theorem mul_cycleCount_eq_card_mul_cycleCountAt_of_vertexTransitive [Fintype V]
    {G : SimpleGraph V} (hvt : ∀ u v : V, ∃ φ : G ≃g G, φ u = v) (k : ℕ) (v₀ : V) :
    k * G.cycleCount k = Fintype.card V * G.cycleCountAt k v₀ := by
  rw [mul_cycleCount_eq_sum_cycleCountAt]
  have hconst : ∀ v : V, G.cycleCountAt k v = G.cycleCountAt k v₀ := fun v ↦ by
    obtain ⟨φ, rfl⟩ := hvt v₀ v
    exact φ.cycleCountAt_eq k v₀
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- On any finite vertex-transitive simple graph `G`, `k` divides
`G.cycleCountAt k v₀ * Fintype.card V`. -/
theorem dvd_cycleCountAt_mul_card_of_vertexTransitive [Fintype V] {G : SimpleGraph V}
    (hvt : ∀ u v : V, ∃ φ : G ≃g G, φ u = v) (k : ℕ) (v₀ : V) :
    k ∣ G.cycleCountAt k v₀ * Fintype.card V :=
  ⟨G.cycleCount k, by
    rw [mul_comm (G.cycleCountAt k v₀),
      ← mul_cycleCount_eq_card_mul_cycleCountAt_of_vertexTransitive hvt k v₀]⟩

/-- On any finite vertex-transitive simple graph `G` and any `k > 0`,
`G.cycleCount k = G.cycleCountAt k v₀ * Fintype.card V / k`. -/
theorem cycleCount_eq_div_of_vertexTransitive [Fintype V] {G : SimpleGraph V}
    (hvt : ∀ u v : V, ∃ φ : G ≃g G, φ u = v) {k : ℕ} (hk : 0 < k) (v₀ : V) :
    G.cycleCount k = G.cycleCountAt k v₀ * Fintype.card V / k := by
  have hmul : G.cycleCount k * k = G.cycleCountAt k v₀ * Fintype.card V := by
    rw [mul_comm, mul_cycleCount_eq_card_mul_cycleCountAt_of_vertexTransitive hvt k v₀, mul_comm]
  rw [← hmul, Nat.mul_div_cancel _ hk]

end VertexCycleCounting

section CayleyCycleCounting

variable {G : Type*} [Group G] [Fintype G]

/-- Every vertex in a finite Cayley graph `SimpleGraph.mulCayley s` lies on the same number of
unoriented `k`-cycles as `1`. -/
@[to_additive
  /-- Every vertex in a finite additive Cayley graph `SimpleGraph.addCayley s` lies on the same
  number of unoriented `k`-cycles as `0`. -/]
theorem cycleCountAt_mulCayley_eq_one (s : Set G) (k : ℕ) (v : G) :
    (mulCayley s).cycleCountAt k v = (mulCayley s).cycleCountAt k 1 := by
  simpa using (mulCayleyMulLeftIso s v).cycleCountAt_eq k 1

/-- Vertex-transitive `k`-cycle double-counting identity for `SimpleGraph.mulCayley s`:
`k * (mulCayley s).cycleCount k = Fintype.card G * (mulCayley s).cycleCountAt k 1`. -/
@[to_additive mul_cycleCount_addCayley
  /-- Vertex-transitive `k`-cycle double-counting identity for `SimpleGraph.addCayley s`:
  `k * (addCayley s).cycleCount k = Fintype.card G * (addCayley s).cycleCountAt k 0`. -/]
theorem mul_cycleCount_mulCayley (s : Set G) (k : ℕ) :
    k * (mulCayley s).cycleCount k = Fintype.card G * (mulCayley s).cycleCountAt k 1 :=
  mul_cycleCount_eq_card_mul_cycleCountAt_of_vertexTransitive (mulCayley_vertexTransitive s) k 1

/-- In any finite Cayley graph `SimpleGraph.mulCayley s`, `k` divides
`(mulCayley s).cycleCountAt k 1 * Fintype.card G`. -/
@[to_additive dvd_cycleCountAt_zero_mul_card_addCayley
  /-- In any finite additive Cayley graph `SimpleGraph.addCayley s`, `k` divides
  `(addCayley s).cycleCountAt k 0 * Fintype.card G`. -/]
theorem dvd_cycleCountAt_one_mul_card_mulCayley (s : Set G) (k : ℕ) :
    k ∣ (mulCayley s).cycleCountAt k 1 * Fintype.card G :=
  dvd_cycleCountAt_mul_card_of_vertexTransitive (mulCayley_vertexTransitive s) k 1

/-- For `k > 0`, the number of unoriented `k`-cycles in `SimpleGraph.mulCayley s` equals
`(mulCayley s).cycleCountAt k 1 * Fintype.card G / k`. -/
@[to_additive cycleCount_addCayley_eq_div
  /-- For `k > 0`, the number of unoriented `k`-cycles in `SimpleGraph.addCayley s` equals
  `(addCayley s).cycleCountAt k 0 * Fintype.card G / k`. -/]
theorem cycleCount_mulCayley_eq_div (s : Set G) {k : ℕ} (hk : 0 < k) :
    (mulCayley s).cycleCount k = (mulCayley s).cycleCountAt k 1 * Fintype.card G / k :=
  cycleCount_eq_div_of_vertexTransitive (mulCayley_vertexTransitive s) hk 1

end CayleyCycleCounting

/-! ### 4. Concrete Benchmark Examples on `ZMod 6` -/

section ZModSixExamples

private lemma closure_singleton_two_zmod_six_eq_ker :
    AddSubgroup.closure ({(2 : ZMod 6)} : Set (ZMod 6)) =
      (ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2)).toAddMonoidHom.ker := by
  let π := (ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2)).toAddMonoidHom
  apply le_antisymm
  · rw [AddSubgroup.closure_le]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    change π 2 = 0
    decide
  · intro x hx
    change π x = 0 at hx
    have h2 : (2 : ZMod 6) ∈ AddSubgroup.closure ({(2 : ZMod 6)} : Set (ZMod 6)) :=
      AddSubgroup.subset_closure rfl
    have hcast : (x.val : ZMod 6) = x := ZMod.natCast_zmod_val x
    have hlt : x.val < 6 := ZMod.val_lt x
    rw [← hcast] at hx ⊢
    generalize x.val = k at hx hlt ⊢
    rcases k with _ | _ | _ | _ | _ | _ | n
    · simp
    · exact absurd hx (by decide)
    · exact h2
    · exact absurd hx (by decide)
    · have h4 : ((4 : ℕ) : ZMod 6) = 2 + 2 := by decide
      rw [h4]
      exact AddSubgroup.add_mem _ h2 h2
    · exact absurd hx (by decide)
    · omega

private lemma index_closure_singleton_two_zmod_six :
    (AddSubgroup.closure ({(2 : ZMod 6)} : Set (ZMod 6))).index = 2 := by
  let π := (ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2)).toAddMonoidHom
  have hsurj : Function.Surjective π := ZMod.castHom_surjective (by decide : 2 ∣ 6)
  rw [closure_singleton_two_zmod_six_eq_ker, AddSubgroup.index_ker,
    π.range_eq_top_of_surjective hsurj, AddSubgroup.card_top]
  simp [Nat.card_eq_fintype_card]

/-- Concrete example: `SimpleGraph.addCayley {(2 : ZMod 6)}` has `2` connected components. -/
theorem natCard_connectedComponent_addCayley_zmod_six_two :
    Nat.card (addCayley ({(2 : ZMod 6)} : Set (ZMod 6))).ConnectedComponent = 2 := by
  rw [natCard_connectedComponent_addCayley, index_closure_singleton_two_zmod_six]

/-- Concrete example: `SimpleGraph.addCayley {(2 : ZMod 6)}` is disconnected. -/
theorem not_connected_addCayley_zmod_six_two :
    ¬ (addCayley ({(2 : ZMod 6)} : Set (ZMod 6))).Connected := by
  rw [connected_addCayley_iff_index_eq_one, index_closure_singleton_two_zmod_six]
  decide

private lemma closure_singleton_one_zmod_six :
    AddSubgroup.closure ({(1 : ZMod 6)} : Set (ZMod 6)) = ⊤ := by
  rw [AddSubgroup.eq_top_iff']
  intro x
  have h1 : (1 : ZMod 6) ∈ AddSubgroup.closure ({(1 : ZMod 6)} : Set (ZMod 6)) :=
    AddSubgroup.subset_closure rfl
  have hn : (x.val : ℕ) • (1 : ZMod 6) ∈ AddSubgroup.closure ({(1 : ZMod 6)} : Set (ZMod 6)) :=
    nsmul_mem h1 x.val
  simpa using hn

/-- Concrete example: `SimpleGraph.addCayley {(1 : ZMod 6)}` is connected. -/
theorem connected_addCayley_zmod_six_one :
    (addCayley ({(1 : ZMod 6)} : Set (ZMod 6))).Connected :=
  (connected_addCayley_iff_closure_eq_top _).mpr closure_singleton_one_zmod_six

/-- Concrete example: `SimpleGraph.addCayley {(1 : ZMod 6)}` has `1` connected component. -/
theorem natCard_connectedComponent_addCayley_zmod_six_one :
    Nat.card (addCayley ({(1 : ZMod 6)} : Set (ZMod 6))).ConnectedComponent = 1 := by
  rw [natCard_connectedComponent_addCayley, closure_singleton_one_zmod_six, AddSubgroup.index_top]

private lemma adj_addCayley_zmod_six_one (a b : ZMod 6) (hne : a ≠ b)
    (hstep : -a + b = 1) :
    (addCayley ({(1 : ZMod 6)} : Set (ZMod 6))).Adj a b :=
  (addCayley_adj _ a b).mpr ⟨hne, Or.inl (Set.mem_singleton_iff.mpr hstep)⟩

private lemma addCayley_singleton_zmod_six_eq_fromRel (k : ZMod 6) :
    addCayley ({k} : Set (ZMod 6)) =
      SimpleGraph.fromRel fun a b : ZMod 6 ↦ b - a = k ∨ a - b = k := by
  ext a b
  simp only [addCayley_adj, Set.mem_singleton_iff, SimpleGraph.fromRel_adj, ne_eq]
  refine and_congr_right' ?_
  rw [sub_eq_neg_add, sub_eq_neg_add]
  tauto

/-- Concrete example: `SimpleGraph.addCayley {(1 : ZMod 6)}` has exactly `1` unoriented
`6`-cycle. -/
theorem cycleCount_six_addCayley_zmod_six_one :
    (addCayley ({(1 : ZMod 6)} : Set (ZMod 6))).cycleCount 6 = 1 := by
  classical
  -- Step 1: Construct the explicit 6-cycle 0 - 1 - 2 - 3 - 4 - 5 - 0 to witness `cycleCount ≥ 1`.
  let G₁ := addCayley ({(1 : ZMod 6)} : Set (ZMod 6))
  let h01 : G₁.Adj 0 1 := adj_addCayley_zmod_six_one 0 1 (by decide) (by decide)
  let h12 : G₁.Adj 1 2 := adj_addCayley_zmod_six_one 1 2 (by decide) (by decide)
  let h23 : G₁.Adj 2 3 := adj_addCayley_zmod_six_one 2 3 (by decide) (by decide)
  let h34 : G₁.Adj 3 4 := adj_addCayley_zmod_six_one 3 4 (by decide) (by decide)
  let h45 : G₁.Adj 4 5 := adj_addCayley_zmod_six_one 4 5 (by decide) (by decide)
  let h50 : G₁.Adj 5 0 := adj_addCayley_zmod_six_one 5 0 (by decide) (by decide)
  let w : G₁.Walk 0 0 := .cons h01 (.cons h12 (.cons h23 (.cons h34 (.cons h45 (.cons h50 .nil)))))
  have hw : w.IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨Walk.IsPath.mk' (by decide), ?_⟩
    simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]
    decide
  have hpos : 0 < G₁.cycleCount 6 := by
    rw [cycleCount_def, Finset.card_pos]
    exact ⟨SimpleCycle.ofWalk w hw,
      (mem_cyclesOfLength G₁ 6 _).mpr (by rw [SimpleCycle.length_ofWalk]; rfl)⟩
  -- Step 2: `G₁` has only 6 edges, so any 6-cycle must use all edges of `G₁` and hence is unique.
  have hcard_edges : G₁.edgeFinset.card = 6 := by
    let G₁' : SimpleGraph (ZMod 6) :=
      SimpleGraph.fromRel fun a b : ZMod 6 ↦ b - a = 1 ∨ a - b = 1
    have hG_eq : G₁ = G₁' := addCayley_singleton_zmod_six_eq_fromRel 1
    have hfin_eq : G₁.edgeFinset = G₁'.edgeFinset := by
      ext e
      simp [hG_eq]
    have hdec : G₁'.edgeFinset.card = 6 := by decide
    exact hfin_eq ▸ hdec
  have hle : G₁.cycleCount 6 ≤ 1 := by
    rw [cycleCount_def, Finset.card_le_one]
    intro γ₁ hγ₁ γ₂ hγ₂
    rw [mem_cyclesOfLength] at hγ₁ hγ₂
    have heq : ∀ γ : SimpleCycle G₁, γ.length = 6 → γ.edges = G₁.edgeFinset := fun γ hlen ↦
      Finset.eq_of_subset_of_card_le
        (fun _ he ↦ G₁.mem_edgeFinset.mpr (γ.edges_subset_edgeSet he))
        (by rw [hcard_edges, ← SimpleCycle.length_def, hlen])
    exact SimpleCycle.ext ((heq γ₁ hγ₁).trans (heq γ₂ hγ₂).symm)
  exact Nat.le_antisymm hle hpos

/-- Concrete example: in `SimpleGraph.addCayley {(1 : ZMod 6)}`, vertex `0` lies on `1`
unoriented `6`-cycle, matching the vertex-transitive cycle-counting formula `6 * 1 = 6 * 1`. -/
theorem cycleCountAt_six_zero_addCayley_zmod_six_one :
    (addCayley ({(1 : ZMod 6)} : Set (ZMod 6))).cycleCountAt 6 0 = 1 := by
  have h := mul_cycleCount_addCayley ({(1 : ZMod 6)} : Set (ZMod 6)) 6
  rw [cycleCount_six_addCayley_zmod_six_one] at h
  have hcard : Fintype.card (ZMod 6) = 6 := ZMod.card 6
  rw [hcard] at h
  omega

/-- Concrete example: the disconnected Cayley graph `SimpleGraph.addCayley {(2 : ZMod 6)}`
consists of `2` unoriented triangles (`cycleCount 3 = 2`), with `1` triangle incident to `0`. -/
theorem cycleCount_three_addCayley_zmod_six_two :
    (addCayley ({(2 : ZMod 6)} : Set (ZMod 6))).cycleCount 3 = 2 ∧
      (addCayley ({(2 : ZMod 6)} : Set (ZMod 6))).cycleCountAt 3 0 = 1 := by
  let G₂ := addCayley ({(2 : ZMod 6)} : Set (ZMod 6))
  let G₂' : SimpleGraph (ZMod 6) :=
    SimpleGraph.fromRel fun a b : ZMod 6 ↦ b - a = 2 ∨ a - b = 2
  have hG_eq : G₂ = G₂' := addCayley_singleton_zmod_six_eq_fromRel 2
  have hc3 : G₂.cycleCount 3 = 2 := by
    rw [hG_eq, cycleCount_three_eq_card_cliqueFinset_three]
    decide
  have hc3_at : G₂.cycleCountAt 3 0 = 1 := by
    have h := mul_cycleCount_addCayley ({(2 : ZMod 6)} : Set (ZMod 6)) 3
    change 3 * G₂.cycleCount 3 = Fintype.card (ZMod 6) * G₂.cycleCountAt 3 0 at h
    have hcard : Fintype.card (ZMod 6) = 6 := ZMod.card 6
    rw [hc3, hcard] at h
    omega
  exact ⟨hc3, hc3_at⟩

end ZModSixExamples

end SimpleGraph

end
