/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.Biadjacency
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import TauCeti.Combinatorics.Graph.Incidence.Union

import PaperLib.Combinatorics.EdgeColoring.Detachment

/-!
# Multigraph Amalgamations and Bahmanian–Rodger Balanced Detachments

This module formalizes multigraph amalgamations, color-class spanning subgraphs, compatible
edge-disjoint union additivity, loopless balanced detachments, and a complete proof under
standard Lean axioms of the Bahmanian–Rodger balanced detachment theorem (M. A. Bahmanian and
C. A. Rodger, *"Multiply balanced edge colorings of multigraphs"*, *Journal of Graph Theory*
70(3), 297–317, 2012, Theorem 3.1) directly on Mathlib's multigraph carrier `Graph α β`, using
`Graph.degree` (where each loop contributes `2` to vertex valency) and `Graph.edgeMultiplicity`.

It also derives an ergonomic complete-graph `SimpleGraph.TopEdgeLabeling` corollary for
amalgamated templates whose loop and nonloop multiplicities match fiber pair counts, and
establishes three base-case and hypothesis-sharpness witnesses.

## Main declarations

* `Graph.ApproxDiv`, `Graph.approxDiv_def`, `Graph.approxDiv_iff`,
  `Graph.approxDiv_iff_eq_of_mul`, `Graph.approxDiv_iff_eq_of_dvd`, `Graph.approxDiv_zero_left`,
  `Graph.approxDiv_le_one`, `Graph.approxDiv_mem_pair_of_bounds`: near-integer division predicate
  `⌊a / b⌋ ≤ x ≤ ⌈a / b⌉` and its arithmetic calculus.
* `Graph.edgeColorSubgraph`, `Graph.edgeColorSubgraph_isSpanningSubgraph`,
  `Graph.Compatible.degree_union_of_disjoint`, `Graph.Compatible.ncard_loopSet_union_of_disjoint`,
  `Graph.Compatible.edgeMultiplicity_union_of_disjoint`,
  `Graph.Compatible.degree_edgeColorSubgraph_union_of_disjoint`: color-class spanning subgraphs
  and additivity of valency, loop counts, edge multiplicities, and color degrees across
  edge-disjoint compatible multigraph unions.
* `Graph.IsDetachmentOf`, `Graph.IsDetachmentOf.isLink_of_singleton_fibers`,
  `Graph.IsBalancedDetachment`: multigraph detachment relations, singleton-fiber link
  preservation, and simultaneous color-degree and pair-multiplicity balanced loopless detachments.
* `Graph.bahmanianRodger_detachment`: Bahmanian and Rodger's balanced loopless detachment theorem
  on finite edge-colored multigraphs, proved under standard Lean axioms via iterated single-vertex
  detachments.
* `Graph.exists_topEdgeLabeling_of_amalgamation`: complete-graph `SimpleGraph.TopEdgeLabeling`
  detachment corollary preserving color degrees up to near-integer division and exact colors on
  singleton-fiber edges.
* `Graph.isBalancedDetachment_id_of_loopless`,
  `Graph.exists_isBalancedDetachment_bouquet_complete`,
  `Graph.not_exists_isBalancedDetachment_bouquet_eta_one`: base-case and hypothesis-sharpness
  witnesses.

## References

* Stacie Baumann, Mika Olufemi, Stafford Yerger, *Embedding equitable (s,p)-edge-colorings of
  $K_n$*, arXiv:2610.07546 (2026) (source licensed under CC BY 4.0).
-/

public section

open Set
open scoped Graph Sym2

universe u v w t

namespace Graph

/-! ### 1. Near-Integer Division (`Graph.ApproxDiv`) -/

section ApproxDiv

/-- Near-integer division predicate `x ≈ a / b`: for `b > 0`, `x` lies between `⌊a / b⌋` and
`⌈a / b⌉ = (a + b - 1) / b`. -/
def ApproxDiv (x a b : ℕ) : Prop :=
  a / b ≤ x ∧ x ≤ (a + b - 1) / b

/-- Unfolding characterization of `Graph.ApproxDiv`. -/
theorem approxDiv_def (x a b : ℕ) :
    ApproxDiv x a b = (a / b ≤ x ∧ x ≤ (a + b - 1) / b) := by
  rfl

@[simp, grind =]
theorem approxDiv_iff {x a b : ℕ} :
    ApproxDiv x a b ↔ a / b ≤ x ∧ x ≤ (a + b - 1) / b := by
  rfl

private theorem ceil_div_mul {q b : ℕ} (hb : 0 < b) :
    (q * b + b - 1) / b = q := by
  have hsub : q * b + b - 1 = b - 1 + q * b := by omega
  have hlt : b - 1 < b := Nat.sub_lt hb Nat.one_pos
  rw [hsub, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hlt, zero_add]

/-- When `a = q * b` with `0 < b`, near-integer division forces `x = q`. -/
theorem approxDiv_iff_eq_of_mul {x q b : ℕ} (hb : 0 < b) :
    ApproxDiv x (q * b) b ↔ x = q := by
  rw [approxDiv_iff, Nat.mul_div_cancel q hb, ceil_div_mul hb]
  omega

/-- When `b > 0` divides `a`, near-integer division forces `x = a / b`. -/
theorem approxDiv_iff_eq_of_dvd {x a b : ℕ} (hb : 0 < b) (hdvd : b ∣ a) :
    ApproxDiv x a b ↔ x = a / b := by
  rcases hdvd with ⟨q, rfl⟩
  rw [mul_comm b q, Nat.mul_div_cancel q hb]
  exact approxDiv_iff_eq_of_mul hb

/-- Every natural number `x` satisfies `ApproxDiv x x 1`. -/
theorem approxDiv_self_one (x : ℕ) : ApproxDiv x x 1 := by
  have h := (approxDiv_iff_eq_of_mul (x := x) (q := x) Nat.one_pos).mpr rfl
  rwa [mul_one] at h

/-- Near-integer division of `0` by `b > 0` forces `x = 0`. -/
theorem approxDiv_zero_left {x b : ℕ} (hb : 0 < b) :
    ApproxDiv x 0 b ↔ x = 0 := by
  simpa using approxDiv_iff_eq_of_mul (x := x) (q := 0) hb

/-- If `a ≤ b` and `0 < b`, any `x` with `ApproxDiv x a b` satisfies `x ≤ 1`. -/
theorem approxDiv_le_one {x a b : ℕ} (hb : 0 < b) (hle : a ≤ b) (h : ApproxDiv x a b) :
    x ≤ 1 := by
  have htop : (a + b - 1) / b ≤ (1 * b + b - 1) / b :=
    Nat.div_le_div_right (by omega)
  rw [ceil_div_mul hb] at htop
  exact h.2.trans htop

/-- If `q * b ≤ a ≤ (q + 1) * b` with `0 < b`, then `ApproxDiv x a b` forces `x = q` or
`x = q + 1`. -/
theorem approxDiv_mem_pair_of_bounds {x a b q : ℕ} (hb : 0 < b)
    (hlo : q * b ≤ a) (hhi : a ≤ (q + 1) * b) (h : ApproxDiv x a b) :
    x = q ∨ x = q + 1 := by
  have hq_le : q ≤ x := by
    have hdiv : (q * b) / b ≤ a / b := Nat.div_le_div_right hlo
    rw [Nat.mul_div_cancel q hb] at hdiv
    exact hdiv.trans h.1
  have hx_le : x ≤ q + 1 := by
    have hdiv : (a + b - 1) / b ≤ ((q + 1) * b + b - 1) / b :=
      Nat.div_le_div_right (by omega)
    rw [ceil_div_mul hb] at hdiv
    exact h.2.trans hdiv
  omega

end ApproxDiv

/-! ### 2. Color-Class Spanning Subgraphs and Compatible Union Additivity -/

section ColorSubgraphAndUnion

variable {α : Type u} {β : Type w} {γ : Type t}

/-- The spanning subgraph of `G` retaining only edges colored `k` under `c : β → γ`. -/
def edgeColorSubgraph (G : Graph α β) (c : β → γ) (k : γ) : Graph α β :=
  G.deleteEdges {e | c e ≠ k}

/-- Unfolding characterization of `Graph.edgeColorSubgraph`. -/
theorem edgeColorSubgraph_def (G : Graph α β) (c : β → γ) (k : γ) :
    G.edgeColorSubgraph c k = G.deleteEdges {e | c e ≠ k} := by
  rfl

@[simp, grind =]
theorem vertexSet_edgeColorSubgraph (G : Graph α β) (c : β → γ) (k : γ) :
    V(G.edgeColorSubgraph c k) = V(G) := by
  simp [edgeColorSubgraph_def]

@[simp, grind =]
theorem edgeSet_edgeColorSubgraph (G : Graph α β) (c : β → γ) (k : γ) :
    E(G.edgeColorSubgraph c k) = E(G) ∩ c ⁻¹' {k} := by
  ext e
  simp [edgeColorSubgraph_def]

@[simp, grind =]
theorem edgeColorSubgraph_isLink (G : Graph α β) (c : β → γ) (k : γ) {e : β} {x y : α} :
    (G.edgeColorSubgraph c k).IsLink e x y ↔ G.IsLink e x y ∧ c e = k := by
  simp [edgeColorSubgraph_def]

@[simp, grind =]
theorem edgeColorSubgraph_inc (G : Graph α β) (c : β → γ) (k : γ) {e : β} {x : α} :
    (G.edgeColorSubgraph c k).Inc e x ↔ G.Inc e x ∧ c e = k := by
  simp [edgeColorSubgraph_def]

@[simp, grind =]
theorem edgeColorSubgraph_isLoopAt (G : Graph α β) (c : β → γ) (k : γ) {e : β} {x : α} :
    (G.edgeColorSubgraph c k).IsLoopAt e x ↔ G.IsLoopAt e x ∧ c e = k := by
  simp [edgeColorSubgraph_def]

@[simp]
theorem incidenceSet_edgeColorSubgraph (G : Graph α β) (c : β → γ) (k : γ) (x : α) :
    (G.edgeColorSubgraph c k).incidenceSet x = G.incidenceSet x ∩ c ⁻¹' {k} := by
  ext e
  simp

@[simp]
theorem loopSet_edgeColorSubgraph (G : Graph α β) (c : β → γ) (k : γ) (x : α) :
    (G.edgeColorSubgraph c k).loopSet x = G.loopSet x ∩ c ⁻¹' {k} := by
  ext e
  simp

@[simp]
theorem linkEdgeSet_edgeColorSubgraph (G : Graph α β) (c : β → γ) (k : γ) (x y : α) :
    (G.edgeColorSubgraph c k).linkEdgeSet x y = G.linkEdgeSet x y ∩ c ⁻¹' {k} := by
  ext e
  simp

@[simp]
theorem edgeColorSubgraph_le (G : Graph α β) (c : β → γ) (k : γ) :
    G.edgeColorSubgraph c k ≤ G := by
  rw [edgeColorSubgraph_def]
  exact deleteEdges_le

/-- Every color-class subgraph `G.edgeColorSubgraph c k` is a spanning subgraph of `G`. -/
@[simp]
theorem edgeColorSubgraph_isSpanningSubgraph (G : Graph α β) (c : β → γ) (k : γ) :
    G.edgeColorSubgraph c k ≤s G :=
  ⟨G.edgeColorSubgraph_le c k, G.vertexSet_edgeColorSubgraph c k⟩

/-- A color-class subgraph of a loopless multigraph is loopless. -/
instance instLooplessEdgeColorSubgraph (G : Graph α β) [G.Loopless] (c : β → γ) (k : γ) :
    (G.edgeColorSubgraph c k).Loopless :=
  Loopless.anti (G.edgeColorSubgraph_le c k)

/-- A color-class subgraph of a finite-edge multigraph has finite edge set. -/
instance instFiniteEdgeSetEdgeColorSubgraph (G : Graph α β) [Finite E(G)] (c : β → γ) (k : γ) :
    Finite E(G.edgeColorSubgraph c k) :=
  ((Set.toFinite E(G)).subset
    (by rw [edgeSet_edgeColorSubgraph]; exact Set.inter_subset_left)).to_subtype

@[simp]
theorem edgeColorSubgraph_const_self (G : Graph α β) (k : γ) :
    G.edgeColorSubgraph (fun _ ↦ k) k = G := by
  simp [edgeColorSubgraph_def]

theorem edgeColorSubgraph_const_of_ne (G : Graph α β) {k₀ k : γ} (hne : k₀ ≠ k) :
    G.edgeColorSubgraph (fun _ ↦ k₀) k = Graph.noEdge V(G) β := by
  apply Graph.ext
  · simp
  · intro e x y
    simp [hne]

namespace Compatible

variable {G₁ G₂ : Graph α β}

/-- The union of two compatible finite-edge multigraphs has a finite edge set. -/
theorem finite_edgeSet_union (h : G₁.Compatible G₂)
    (hfin₁ : E(G₁).Finite) (hfin₂ : E(G₂).Finite) :
    E(h.union).Finite := by
  rw [h.edgeSet_union]
  exact hfin₁.union hfin₂

/-- Extended vertex valency is additive across edge-disjoint compatible unions. -/
theorem eDegree_union_of_disjoint (h : G₁.Compatible G₂) (hdisj : Disjoint E(G₁) E(G₂))
    (x : α) :
    h.union.eDegree x = G₁.eDegree x + G₂.eDegree x := by
  have hd_inc : Disjoint (G₁.incidenceSet x) (G₂.incidenceSet x) :=
    hdisj.mono (G₁.incidenceSet_subset_edgeSet x) (G₂.incidenceSet_subset_edgeSet x)
  have hd_loop : Disjoint (G₁.loopSet x) (G₂.loopSet x) :=
    hdisj.mono ((G₁.loopSet_subset_incidenceSet x).trans (G₁.incidenceSet_subset_edgeSet x))
      ((G₂.loopSet_subset_incidenceSet x).trans (G₂.incidenceSet_subset_edgeSet x))
  rw [Graph.eDegree_def, Graph.eDegree_def, Graph.eDegree_def, h.incidenceSet_union,
    h.loopSet_union, Set.encard_union_eq hd_inc, Set.encard_union_eq hd_loop]
  ac_rfl

/-- Vertex valency `Graph.degree` is additive across edge-disjoint compatible unions of
finite-edge multigraphs. -/
theorem degree_union_of_disjoint (h : G₁.Compatible G₂) (hdisj : Disjoint E(G₁) E(G₂))
    (hfin₁ : E(G₁).Finite) (hfin₂ : E(G₂).Finite) (x : α) :
    h.union.degree x = G₁.degree x + G₂.degree x := by
  have hi₁ : (G₁.incidenceSet x).Finite := hfin₁.subset (G₁.incidenceSet_subset_edgeSet x)
  have hi₂ : (G₂.incidenceSet x).Finite := hfin₂.subset (G₂.incidenceSet_subset_edgeSet x)
  have hne₁ : G₁.eDegree x ≠ ⊤ := (G₁.finite_incidenceSet_iff_eDegree_ne_top x).mp hi₁
  have hne₂ : G₂.eDegree x ≠ ⊤ := (G₂.finite_incidenceSet_iff_eDegree_ne_top x).mp hi₂
  rw [Graph.degree_def, Graph.degree_def, Graph.degree_def, h.eDegree_union_of_disjoint hdisj x,
    ENat.toNat_add hne₁ hne₂]

/-- Vertex valency `Graph.degree` is additive across edge-disjoint compatible unions under
`[Finite E(G₁)] [Finite E(G₂)]`. -/
theorem degree_union [Finite E(G₁)] [Finite E(G₂)] (h : G₁.Compatible G₂)
    (hdisj : Disjoint E(G₁) E(G₂)) (x : α) :
    h.union.degree x = G₁.degree x + G₂.degree x :=
  h.degree_union_of_disjoint hdisj (Set.toFinite E(G₁)) (Set.toFinite E(G₂)) x

/-- Loop counts are additive across edge-disjoint compatible unions of finite-edge multigraphs. -/
theorem ncard_loopSet_union_of_disjoint (h : G₁.Compatible G₂) (hdisj : Disjoint E(G₁) E(G₂))
    (hfin₁ : E(G₁).Finite) (hfin₂ : E(G₂).Finite) (x : α) :
    (h.union.loopSet x).ncard = (G₁.loopSet x).ncard + (G₂.loopSet x).ncard :=
  h.ncard_loopSet_union hdisj x
    (hfin₁.subset ((G₁.loopSet_subset_incidenceSet x).trans (G₁.incidenceSet_subset_edgeSet x)))
    (hfin₂.subset ((G₂.loopSet_subset_incidenceSet x).trans (G₂.incidenceSet_subset_edgeSet x)))

/-- Loop counts are additive across edge-disjoint compatible unions under
`[Finite E(G₁)] [Finite E(G₂)]`. -/
theorem ncard_loopSet_union_of_finite [Finite E(G₁)] [Finite E(G₂)] (h : G₁.Compatible G₂)
    (hdisj : Disjoint E(G₁) E(G₂)) (x : α) :
    (h.union.loopSet x).ncard = (G₁.loopSet x).ncard + (G₂.loopSet x).ncard :=
  h.ncard_loopSet_union_of_disjoint hdisj (Set.toFinite E(G₁)) (Set.toFinite E(G₂)) x

@[simp]
theorem linkEdgeSet_union (h : G₁.Compatible G₂) (x y : α) :
    h.union.linkEdgeSet x y = G₁.linkEdgeSet x y ∪ G₂.linkEdgeSet x y := by
  ext e
  simp

/-- Edge multiplicities are additive across edge-disjoint compatible unions of finite-edge
multigraphs. -/
theorem edgeMultiplicity_union_of_disjoint (h : G₁.Compatible G₂) (hdisj : Disjoint E(G₁) E(G₂))
    (hfin₁ : E(G₁).Finite) (hfin₂ : E(G₂).Finite) (x y : α) :
    h.union.edgeMultiplicity x y = G₁.edgeMultiplicity x y + G₂.edgeMultiplicity x y := by
  have hd : Disjoint (G₁.linkEdgeSet x y) (G₂.linkEdgeSet x y) :=
    hdisj.mono (G₁.linkEdgeSet_subset_edgeSet x y) (G₂.linkEdgeSet_subset_edgeSet x y)
  rw [Graph.edgeMultiplicity_def, Graph.edgeMultiplicity_def, Graph.edgeMultiplicity_def,
    h.linkEdgeSet_union, Set.ncard_union_eq hd (G₁.finite_linkEdgeSet hfin₁ x y)
      (G₂.finite_linkEdgeSet hfin₂ x y)]

/-- Edge multiplicities are additive across edge-disjoint compatible unions under
`[Finite E(G₁)] [Finite E(G₂)]`. -/
theorem edgeMultiplicity_union [Finite E(G₁)] [Finite E(G₂)] (h : G₁.Compatible G₂)
    (hdisj : Disjoint E(G₁) E(G₂)) (x y : α) :
    h.union.edgeMultiplicity x y = G₁.edgeMultiplicity x y + G₂.edgeMultiplicity x y :=
  h.edgeMultiplicity_union_of_disjoint hdisj (Set.toFinite E(G₁)) (Set.toFinite E(G₂)) x y

/-- Color-class spanning subgraphs preserve multigraph compatibility. -/
theorem edgeColorSubgraph (h : G₁.Compatible G₂) (c : β → γ) (k : γ) :
    (G₁.edgeColorSubgraph c k).Compatible (G₂.edgeColorSubgraph c k) := by
  intro e he₁ he₂ x y
  rw [edgeSet_edgeColorSubgraph] at he₁ he₂
  rw [edgeColorSubgraph_isLink, edgeColorSubgraph_isLink, h.isLink_congr he₁.1 he₂.1]

/-- Color-class spanning subgraphs commute with compatible multigraph unions. -/
@[simp]
theorem edgeColorSubgraph_union (h : G₁.Compatible G₂) (c : β → γ) (k : γ) :
    h.union.edgeColorSubgraph c k = (h.edgeColorSubgraph c k).union := by
  apply Graph.ext
  · simp
  · intro e x y
    simp [or_and_right]

/-- Color degrees are additive across edge-disjoint compatible unions of finite-edge
multigraphs. -/
theorem degree_edgeColorSubgraph_union_of_disjoint (h : G₁.Compatible G₂)
    (hdisj : Disjoint E(G₁) E(G₂)) (hfin₁ : E(G₁).Finite) (hfin₂ : E(G₂).Finite)
    (c : β → γ) (k : γ) (x : α) :
    (h.union.edgeColorSubgraph c k).degree x =
      (G₁.edgeColorSubgraph c k).degree x + (G₂.edgeColorSubgraph c k).degree x := by
  have hd_col : Disjoint E(G₁.edgeColorSubgraph c k) E(G₂.edgeColorSubgraph c k) :=
    hdisj.mono (G₁.edgeColorSubgraph_le c k).edgeSet_mono
      (G₂.edgeColorSubgraph_le c k).edgeSet_mono
  have hf₁ : E(G₁.edgeColorSubgraph c k).Finite :=
    hfin₁.subset (G₁.edgeColorSubgraph_le c k).edgeSet_mono
  have hf₂ : E(G₂.edgeColorSubgraph c k).Finite :=
    hfin₂.subset (G₂.edgeColorSubgraph_le c k).edgeSet_mono
  rw [h.edgeColorSubgraph_union c k]
  exact (h.edgeColorSubgraph c k).degree_union_of_disjoint hd_col hf₁ hf₂ x

/-- Color degrees are additive across edge-disjoint compatible unions under
`[Finite E(G₁)] [Finite E(G₂)]`. -/
theorem degree_edgeColorSubgraph_union [Finite E(G₁)] [Finite E(G₂)] (h : G₁.Compatible G₂)
    (hdisj : Disjoint E(G₁) E(G₂)) (c : β → γ) (k : γ) (x : α) :
    (h.union.edgeColorSubgraph c k).degree x =
      (G₁.edgeColorSubgraph c k).degree x + (G₂.edgeColorSubgraph c k).degree x :=
  h.degree_edgeColorSubgraph_union_of_disjoint hdisj (Set.toFinite E(G₁)) (Set.toFinite E(G₂))
    c k x

end Compatible

end ColorSubgraphAndUnion

/-! ### 3. Multigraph Detachments and Balanced Detachments -/

section Detachment

variable {α : Type u} {α' : Type v} {β : Type w} {γ : Type t}

/-- `G` is a detachment of `G'` along `φ : α → α'` (equivalently, `G'` is an amalgamation of `G`
along `φ`) if `φ` maps `V(G)` into `V(G')`, `G` and `G'` have the same edge set, and every link
`G.IsLink e u v` projects to `G'.IsLink e (φ u) (φ v)`. Note that `φ` is not required to be
surjective onto `V(G')`, so `G'` may contain extra isolated vertices outside `φ '' V(G)`. -/
def IsDetachmentOf (G : Graph α β) (G' : Graph α' β) (φ : α → α') : Prop :=
  (∀ u ∈ V(G), φ u ∈ V(G')) ∧
  E(G) = E(G') ∧
  ∀ ⦃e : β⦄ ⦃u v : α⦄, G.IsLink e u v → G'.IsLink e (φ u) (φ v)

/-- Unfolding characterization of `Graph.IsDetachmentOf`. -/
theorem isDetachmentOf_def (G : Graph α β) (G' : Graph α' β) (φ : α → α') :
    G.IsDetachmentOf G' φ =
      ((∀ u ∈ V(G), φ u ∈ V(G')) ∧
        E(G) = E(G') ∧
        ∀ ⦃e : β⦄ ⦃u v : α⦄, G.IsLink e u v → G'.IsLink e (φ u) (φ v)) := by
  rfl

theorem isDetachmentOf_iff {G : Graph α β} {G' : Graph α' β} {φ : α → α'} :
    G.IsDetachmentOf G' φ ↔
      (∀ u ∈ V(G), φ u ∈ V(G')) ∧
      E(G) = E(G') ∧
      ∀ ⦃e : β⦄ ⦃u v : α⦄, G.IsLink e u v → G'.IsLink e (φ u) (φ v) := by
  rfl

/-- Every multigraph is a detachment of itself along `id`. -/
theorem isDetachmentOf_id (G : Graph α β) : G.IsDetachmentOf G id :=
  ⟨fun _ hu ↦ hu, rfl, fun _ _ _ h ↦ h⟩

namespace IsDetachmentOf

variable {G : Graph α β} {G' : Graph α' β} {φ : α → α'}

theorem maps_vertexSet (h : G.IsDetachmentOf G' φ) {u : α} (hu : u ∈ V(G)) :
    φ u ∈ V(G') :=
  h.1 u hu

theorem edgeSet_eq (h : G.IsDetachmentOf G' φ) : E(G) = E(G') :=
  h.2.1

theorem map_isLink (h : G.IsDetachmentOf G' φ) {e : β} {u v : α} (he : G.IsLink e u v) :
    G'.IsLink e (φ u) (φ v) :=
  h.2.2 he

/-- Every link `G'.IsLink e w z` in the amalgamation lifts to a link `G.IsLink e u v` in the
detachment with `φ u = w` and `φ v = z`. -/
theorem exists_isLink_of_isLink (h : G.IsDetachmentOf G' φ) {e : β} {w z : α'}
    (he : G'.IsLink e w z) :
    ∃ u ∈ V(G), ∃ v ∈ V(G), φ u = w ∧ φ v = z ∧ G.IsLink e u v := by
  have heG : e ∈ E(G) := h.edgeSet_eq.symm ▸ he.edge_mem
  obtain ⟨u₁, v₁, huv⟩ := G.exists_isLink_of_mem_edgeSet heG
  rcases (h.map_isLink huv).eq_and_eq_or_eq_and_eq he with ⟨hw, hz⟩ | ⟨hz, hw⟩
  · exact ⟨u₁, huv.left_mem, v₁, huv.right_mem, hw, hz, huv⟩
  · exact ⟨v₁, huv.right_mem, u₁, huv.left_mem, hw, hz, huv.symm⟩

/-- Singleton-fiber link preservation: if `V(G) ∩ φ ⁻¹' {w} = {u₀}` and
`V(G) ∩ φ ⁻¹' {z} = {v₀}`, then any link `G'.IsLink e w z` lifts uniquely to
`G.IsLink e u₀ v₀`. -/
theorem isLink_of_singleton_fibers (h : G.IsDetachmentOf G' φ)
    {w z : α'} {u₀ v₀ : α} {e : β}
    (hu : V(G) ∩ φ ⁻¹' {w} = {u₀}) (hv : V(G) ∩ φ ⁻¹' {z} = {v₀})
    (he : G'.IsLink e w z) :
    G.IsLink e u₀ v₀ := by
  obtain ⟨u, huG, v, hvG, rfl, rfl, hlink⟩ := h.exists_isLink_of_isLink he
  have hu_eq : u = u₀ := by
    have hmem : u ∈ ({u₀} : Set α) := hu ▸ ⟨huG, rfl⟩
    exact Set.mem_singleton_iff.mp hmem
  have hv_eq : v = v₀ := by
    have hmem : v ∈ ({v₀} : Set α) := hv ▸ ⟨hvG, rfl⟩
    exact Set.mem_singleton_iff.mp hmem
  exact hu_eq ▸ hv_eq ▸ hlink

/-- Passing to a color-class spanning subgraph preserves `IsDetachmentOf`. -/
theorem edgeColorSubgraph (h : G.IsDetachmentOf G' φ) (c : β → γ) (k : γ) :
    (G.edgeColorSubgraph c k).IsDetachmentOf (G'.edgeColorSubgraph c k) φ := by
  refine ⟨fun u hu ↦ h.maps_vertexSet (by simpa using hu), ?_, ?_⟩
  · simp [h.edgeSet_eq]
  · intro e u v he
    rw [edgeColorSubgraph_isLink] at he ⊢
    exact ⟨h.map_isLink he.1, he.2⟩

end IsDetachmentOf

/-- `G` is a balanced loopless `η`-detachment of `(G', c)` along `φ` if:
* `G` is a loopless detachment of `G'` along `φ`;
* every fiber `V(G) ∩ φ ⁻¹' {w}` over `w ∈ V(G')` is finite of cardinality `η w`;
* (i) for every `w ∈ V(G')`, `u ∈ V(G)` with `φ u = w`, and color `k : γ`, the color degree of `u`
  in `G` approximates the color degree of `w` in `G'` divided by `η w`;
* (ii) for every `w ∈ V(G')` with `2 ≤ η w` and distinct `u, u' ∈ V(G)` in the fiber over `w`, the
  edge multiplicity between `u` and `u'` approximates `|L_{G'}(w)| / (η w).choose 2`;
* (iii) for distinct `w, z ∈ V(G')` and `u, v ∈ V(G)` in the fibers over `w` and `z`, the edge
  multiplicity between `u` and `v` approximates `μ_{G'}(w, z) / (η w * η z)`.

Note: this predicate captures color-degree and pair-multiplicity balance; the additional
total-degree balance clause `ApproxDiv (G.degree u) (G'.degree w) (η w)` of Bahmanian–Rodger
(2012, Theorem 3.1) is not included in `IsBalancedDetachment`. -/
def IsBalancedDetachment (G : Graph α β) (G' : Graph α' β)
    (c : β → γ) (φ : α → α') (η : α' → ℕ) : Prop :=
  G.IsDetachmentOf G' φ ∧
  G.Loopless ∧
  (∀ w ∈ V(G'), (V(G) ∩ φ ⁻¹' {w}).Finite ∧ (V(G) ∩ φ ⁻¹' {w}).ncard = η w) ∧
  (∀ w ∈ V(G'), ∀ u ∈ V(G), φ u = w → ∀ k : γ,
    ApproxDiv ((G.edgeColorSubgraph c k).degree u)
      ((G'.edgeColorSubgraph c k).degree w) (η w)) ∧
  (∀ w ∈ V(G'), 2 ≤ η w → ∀ u ∈ V(G), ∀ u' ∈ V(G), φ u = w → φ u' = w → u ≠ u' →
    ApproxDiv (G.edgeMultiplicity u u') (G'.loopSet w).ncard ((η w).choose 2)) ∧
  (∀ w ∈ V(G'), ∀ z ∈ V(G'), w ≠ z → ∀ u ∈ V(G), ∀ v ∈ V(G), φ u = w → φ v = z →
    ApproxDiv (G.edgeMultiplicity u v) (G'.edgeMultiplicity w z) (η w * η z))

/-- Unfolding characterization of `Graph.IsBalancedDetachment`. -/
theorem isBalancedDetachment_def (G : Graph α β) (G' : Graph α' β)
    (c : β → γ) (φ : α → α') (η : α' → ℕ) :
    G.IsBalancedDetachment G' c φ η =
      (G.IsDetachmentOf G' φ ∧
        G.Loopless ∧
        (∀ w ∈ V(G'), (V(G) ∩ φ ⁻¹' {w}).Finite ∧ (V(G) ∩ φ ⁻¹' {w}).ncard = η w) ∧
        (∀ w ∈ V(G'), ∀ u ∈ V(G), φ u = w → ∀ k : γ,
          ApproxDiv ((G.edgeColorSubgraph c k).degree u)
            ((G'.edgeColorSubgraph c k).degree w) (η w)) ∧
        (∀ w ∈ V(G'), 2 ≤ η w → ∀ u ∈ V(G), ∀ u' ∈ V(G), φ u = w → φ u' = w → u ≠ u' →
          ApproxDiv (G.edgeMultiplicity u u') (G'.loopSet w).ncard ((η w).choose 2)) ∧
        (∀ w ∈ V(G'), ∀ z ∈ V(G'), w ≠ z → ∀ u ∈ V(G), ∀ v ∈ V(G), φ u = w → φ v = z →
          ApproxDiv (G.edgeMultiplicity u v) (G'.edgeMultiplicity w z) (η w * η z))) := by
  rfl

theorem isBalancedDetachment_iff {G : Graph α β} {G' : Graph α' β}
    {c : β → γ} {φ : α → α'} {η : α' → ℕ} :
    G.IsBalancedDetachment G' c φ η ↔
      G.IsDetachmentOf G' φ ∧
      G.Loopless ∧
      (∀ w ∈ V(G'), (V(G) ∩ φ ⁻¹' {w}).Finite ∧ (V(G) ∩ φ ⁻¹' {w}).ncard = η w) ∧
      (∀ w ∈ V(G'), ∀ u ∈ V(G), φ u = w → ∀ k : γ,
        ApproxDiv ((G.edgeColorSubgraph c k).degree u)
          ((G'.edgeColorSubgraph c k).degree w) (η w)) ∧
      (∀ w ∈ V(G'), 2 ≤ η w → ∀ u ∈ V(G), ∀ u' ∈ V(G), φ u = w → φ u' = w → u ≠ u' →
        ApproxDiv (G.edgeMultiplicity u u') (G'.loopSet w).ncard ((η w).choose 2)) ∧
      (∀ w ∈ V(G'), ∀ z ∈ V(G'), w ≠ z → ∀ u ∈ V(G), ∀ v ∈ V(G), φ u = w → φ v = z →
        ApproxDiv (G.edgeMultiplicity u v) (G'.edgeMultiplicity w z) (η w * η z)) := by
  rfl

namespace IsBalancedDetachment

variable {G : Graph α β} {G' : Graph α' β} {c : β → γ} {φ : α → α'} {η : α' → ℕ}

theorem isDetachmentOf (h : G.IsBalancedDetachment G' c φ η) : G.IsDetachmentOf G' φ :=
  h.1

theorem loopless (h : G.IsBalancedDetachment G' c φ η) : G.Loopless :=
  h.2.1

theorem fiber_finite (h : G.IsBalancedDetachment G' c φ η) {w : α'} (hw : w ∈ V(G')) :
    (V(G) ∩ φ ⁻¹' {w}).Finite :=
  (h.2.2.1 w hw).1

theorem fiber_ncard (h : G.IsBalancedDetachment G' c φ η) {w : α'} (hw : w ∈ V(G')) :
    (V(G) ∩ φ ⁻¹' {w}).ncard = η w :=
  (h.2.2.1 w hw).2

theorem approxDiv_colorDegree (h : G.IsBalancedDetachment G' c φ η)
    {w : α'} (hw : w ∈ V(G')) {u : α} (hu : u ∈ V(G)) (hφ : φ u = w) (k : γ) :
    ApproxDiv ((G.edgeColorSubgraph c k).degree u)
      ((G'.edgeColorSubgraph c k).degree w) (η w) :=
  h.2.2.2.1 w hw u hu hφ k

theorem approxDiv_colorDegree_of_mem (h : G.IsBalancedDetachment G' c φ η)
    {u : α} (hu : u ∈ V(G)) (k : γ) :
    ApproxDiv ((G.edgeColorSubgraph c k).degree u)
      ((G'.edgeColorSubgraph c k).degree (φ u)) (η (φ u)) :=
  h.approxDiv_colorDegree (h.isDetachmentOf.maps_vertexSet hu) hu rfl k

theorem approxDiv_edgeMultiplicity_same (h : G.IsBalancedDetachment G' c φ η)
    {w : α'} (hw : w ∈ V(G')) (hη : 2 ≤ η w)
    {u u' : α} (hu : u ∈ V(G)) (hu' : u' ∈ V(G))
    (hφu : φ u = w) (hφu' : φ u' = w) (hne : u ≠ u') :
    ApproxDiv (G.edgeMultiplicity u u') (G'.loopSet w).ncard ((η w).choose 2) :=
  h.2.2.2.2.1 w hw hη u hu u' hu' hφu hφu' hne

theorem approxDiv_edgeMultiplicity_diff (h : G.IsBalancedDetachment G' c φ η)
    {w z : α'} (hw : w ∈ V(G')) (hz : z ∈ V(G')) (hwz : w ≠ z)
    {u v : α} (hu : u ∈ V(G)) (hv : v ∈ V(G)) (hφu : φ u = w) (hφv : φ v = z) :
    ApproxDiv (G.edgeMultiplicity u v) (G'.edgeMultiplicity w z) (η w * η z) :=
  h.2.2.2.2.2 w hw z hz hwz u hu v hv hφu hφv

end IsBalancedDetachment

end Detachment

/-! ### 4. Bahmanian–Rodger Balanced Detachment Theorem and Complete-Graph Corollary -/

section BahmanianRodgerProof

private lemma degree_edgeColorSubgraph_eq_zero {χ : Type*} {β : Type w} {γ : Type t}
    (H : Graph χ β) (c : β → γ) (k : γ) (z : χ) (hz : ∀ e, H.Inc e z → c e = k → False) :
    (H.edgeColorSubgraph c k).degree z = 0 := by
  have hinc : (H.edgeColorSubgraph c k).incidenceSet z = ∅ := by
    rw [incidenceSet_edgeColorSubgraph]
    exact Set.eq_empty_of_forall_notMem fun e ⟨he, hce⟩ ↦ hz e he hce
  have hloop : (H.edgeColorSubgraph c k).loopSet z = ∅ := by
    rw [loopSet_edgeColorSubgraph]
    exact Set.eq_empty_of_forall_notMem fun e ⟨he, hce⟩ ↦ hz e he.inc hce
  rw [(H.edgeColorSubgraph c k).degree_eq_ncard_add_ncard (hinc ▸ Set.finite_empty),
    hinc, hloop, Set.ncard_empty]

private lemma approxDiv_iff_intCast_approxEq_div {x a b : ℕ} (hb : 0 < b) :
    ApproxDiv x a b ↔ FloorRing.ApproxEq ((x : ℤ) : ℚ) ((a : ℚ) / (b : ℕ)) := by
  have hbZ : (0 : ℤ) < (b : ℤ) := Int.natCast_pos.mpr hb
  have hdiv : (a : ℚ) / (b : ℕ) = ((a : ℤ) : ℚ) / ((b : ℤ) : ℚ) := by simp
  rw [approxDiv_iff, hdiv, FloorRing.intCast_approxEq_div_iff hbZ]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩, fun ⟨hlo, hhi⟩ ↦ ⟨?_, ?_⟩⟩
  · cases x with
    | zero => omega
    | succ k =>
      have hk := (Nat.le_div_iff_mul_le hb).mp h2
      rw [Nat.succ_mul] at hk
      have hkb : ((k : ℤ) * (b : ℤ)) < (a : ℤ) := by exact_mod_cast (by omega : k * b < a)
      simpa [Nat.cast_succ] using hkb
  · exact_mod_cast (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_of_le h1)
  · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hb).mpr (by exact_mod_cast hhi))
  · cases x with
    | zero => exact Nat.zero_le _
    | succ k =>
      simp only [Nat.cast_succ, add_sub_cancel_right] at hlo
      have hkm : k * b < a := by exact_mod_cast hlo
      exact (Nat.le_div_iff_mul_le hb).mpr (by rw [Nat.succ_mul]; omega)

private lemma approxEq_mul_chain {x m M p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hm : FloorRing.ApproxEq ((m : ℤ) : ℚ) ((M : ℚ) / (p : ℕ)))
    (hx : FloorRing.ApproxEq ((x : ℤ) : ℚ) ((m : ℚ) / (q : ℕ))) :
    FloorRing.ApproxEq ((x : ℤ) : ℚ) ((M : ℚ) / ((p * q : ℕ))) := by
  have hpZ : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp
  have hqZ : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr hq
  have hpqZ : (0 : ℤ) < ((p * q : ℕ) : ℤ) := Int.natCast_pos.mpr (Nat.mul_pos hp hq)
  have hm' : FloorRing.ApproxEq ((m : ℤ) : ℚ) (((M : ℤ) : ℚ) / ((p : ℤ) : ℚ)) := by simpa using hm
  have hx' : FloorRing.ApproxEq ((x : ℤ) : ℚ) (((m : ℤ) : ℚ) / ((q : ℤ) : ℚ)) := by simpa using hx
  rw [FloorRing.intCast_approxEq_div_iff hpZ] at hm'
  rw [FloorRing.intCast_approxEq_div_iff hqZ] at hx'
  have hgoal : FloorRing.ApproxEq ((x : ℤ) : ℚ) (((M : ℤ) : ℚ) / (((p * q : ℕ) : ℤ) : ℚ)) := by
    rw [FloorRing.intCast_approxEq_div_iff hpqZ]
    have hmul1 := Int.mul_le_mul_of_nonneg_right (by omega : ((x : ℤ) - 1) * q ≤ m - 1) hpZ.le
    have hmul2 := Int.mul_le_mul_of_nonneg_right (by omega : (m : ℤ) + 1 ≤ ((x : ℤ) + 1) * q) hpZ.le
    refine ⟨?_, ?_⟩
    · calc ((x : ℤ) - 1) * ((p * q : ℕ) : ℤ) = (((x : ℤ) - 1) * q) * p := by push_cast; ring
        _ < (M : ℤ) := lt_of_le_of_lt hmul1 hm'.1
    · calc (M : ℤ) < ((m : ℤ) + 1) * p := hm'.2
        _ ≤ ((x : ℤ) + 1) * ((p * q : ℕ) : ℤ) := by
          have hid : (((x : ℤ) + 1) * q) * p = ((x : ℤ) + 1) * ((p * q : ℕ) : ℤ) := by
            push_cast; ring
          exact hid ▸ hmul2
  simpa using hgoal

private lemma multiset_pair_eq_pair_iff {α : Type*} (a b x y : α) :
    ({a, b} : Multiset α) = {x, y} ↔ (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    [rfl; exact Multiset.pair_comm _ _]⟩
  have hmem : a ∈ ({x, y} : Multiset α) := h ▸ (by simp : a ∈ ({a, b} : Multiset α))
  rcases (by simpa using hmem : a = x ∨ a = y) with rfl | rfl
  · exact .inl ⟨rfl, by simpa using h⟩
  · rw [Multiset.pair_comm] at h; exact .inr ⟨rfl, by simpa using h⟩

private abbrev PeeledOrRaw (V₀ : Type v) (η₀ : V₀ → ℕ) (S : Finset V₀) : Type v :=
  (Σ w : {w : V₀ // w ∉ S}, Fin (η₀ w.val)) ⊕ {w : V₀ // w ∈ S}

private def amalgProj {V₀ : Type v} (η₀ : V₀ → ℕ) (S : Finset V₀) :
    PeeledOrRaw V₀ η₀ S → V₀ :=
  Sum.elim (fun x ↦ x.1.val) (fun y ↦ y.val)

private structure PeelInv {V₀ : Type v} {E₀ : Type w} {κ : Type t}
    [Fintype V₀] [DecidableEq V₀]
    (L₀ : LoopedMultigraph V₀ E₀) (c₀ : E₀ → κ) (η₀ : V₀ → ℕ)
    (S : Finset V₀) (L : LoopedMultigraph (PeeledOrRaw V₀ η₀ S) E₀) : Prop where
  verts : L.verts = Finset.univ
  amalg : L.mapVerts (amalgProj η₀ S) Finset.univ (fun _ _ ↦ Finset.mem_univ _) = L₀
  loopTwo_peeled : ∀ (w : {w : V₀ // w ∉ S}) (i : Fin (η₀ w.val)),
    L.loopTwoMult (.inl ⟨w, i⟩) = 0
  colorDeg : ∀ (w : {w : V₀ // w ∉ S}) (i : Fin (η₀ w.val)) (ℓ : κ),
    FloorRing.ApproxEq (((L.colorSubgraph c₀ ℓ).degree (.inl ⟨w, i⟩) : ℤ) : ℚ)
      (((L₀.colorSubgraph c₀ ℓ).degree w.val : ℚ) / (η₀ w.val : ℕ))
  internalMult : ∀ (w : {w : V₀ // w ∉ S}), 2 ≤ η₀ w.val →
    ∀ i j : Fin (η₀ w.val), i ≠ j →
      FloorRing.ApproxEq ((L.edgeMult (.inl ⟨w, i⟩) (.inl ⟨w, j⟩) : ℤ) : ℚ)
        ((L₀.loopTwoMult w.val : ℚ) / ((η₀ w.val).choose 2 : ℕ))
  crossPR : ∀ (w : {w : V₀ // w ∉ S}) (i : Fin (η₀ w.val)) (z : {z : V₀ // z ∈ S}),
    FloorRing.ApproxEq ((L.edgeMult (.inl ⟨w, i⟩) (.inr z) : ℤ) : ℚ)
      ((L₀.edgeMult w.val z.val : ℚ) / (η₀ w.val : ℕ))
  crossPP : ∀ (w z : {w : V₀ // w ∉ S}), w ≠ z →
    ∀ (i : Fin (η₀ w.val)) (j : Fin (η₀ z.val)),
      FloorRing.ApproxEq ((L.edgeMult (.inl ⟨w, i⟩) (.inl ⟨z, j⟩) : ℤ) : ℚ)
        ((L₀.edgeMult w.val z.val : ℚ) / ((η₀ w.val * η₀ z.val : ℕ)))

private lemma peelInv_filter_raw {V₀ : Type v} {E₀ : Type w} {κ : Type t}
    [Fintype V₀] [DecidableEq V₀]
    {L₀ : LoopedMultigraph V₀ E₀} {c₀ : E₀ → κ} {η₀ : V₀ → ℕ} {S : Finset V₀}
    {L : LoopedMultigraph (PeeledOrRaw V₀ η₀ S) E₀}
    (inv : PeelInv L₀ c₀ η₀ S L) (u : {x : V₀ // x ∈ S}) :
    L.verts.filter (fun v ↦ amalgProj η₀ S v = u.val) = {.inr u} := by
  classical
  ext v
  simp only [inv.verts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  rcases v with ⟨⟨x, hx⟩, i⟩ | y
  · exact ⟨fun h ↦ (hx ((show x = u.val from h) ▸ u.property)).elim, fun h ↦ by cases h⟩
  · exact ⟨fun h ↦ congrArg Sum.inr (Subtype.ext h), fun h ↦ congrArg Subtype.val (Sum.inr.inj h)⟩

private lemma peelInv_loopTwo_raw {V₀ : Type v} {E₀ : Type w} {κ : Type t}
    [Fintype V₀] [DecidableEq V₀]
    {L₀ : LoopedMultigraph V₀ E₀} {c₀ : E₀ → κ} {η₀ : V₀ → ℕ} {S : Finset V₀}
    {L : LoopedMultigraph (PeeledOrRaw V₀ η₀ S) E₀}
    (inv : PeelInv L₀ c₀ η₀ S L) (u : {x : V₀ // x ∈ S}) :
    L.loopTwoMult (.inr u) = L₀.loopTwoMult u.val := by
  classical
  have hm := congr_arg (fun K ↦ 2 * K.loopTwoMult u.val) inv.amalg
  rw [LoopedMultigraph.two_mul_mapVerts_loopTwoMult, peelInv_filter_raw inv u,
    Finset.sum_singleton, Finset.sum_singleton, Finset.erase_singleton,
    Finset.sum_empty, add_zero] at hm
  omega

private lemma peelInv_colorDeg_raw {V₀ : Type v} {E₀ : Type w} {κ : Type t}
    [Fintype V₀] [DecidableEq V₀]
    {L₀ : LoopedMultigraph V₀ E₀} {c₀ : E₀ → κ} {η₀ : V₀ → ℕ} {S : Finset V₀}
    {L : LoopedMultigraph (PeeledOrRaw V₀ η₀ S) E₀}
    (inv : PeelInv L₀ c₀ η₀ S L) (u : {x : V₀ // x ∈ S}) (ℓ : κ) :
    (L.colorSubgraph c₀ ℓ).degree (.inr u) = (L₀.colorSubgraph c₀ ℓ).degree u.val := by
  classical
  have hm := congr_arg (fun K ↦ (K.colorSubgraph c₀ ℓ).degree u.val) inv.amalg
  rwa [LoopedMultigraph.mapVerts_colorSubgraph, LoopedMultigraph.mapVerts_degree,
    LoopedMultigraph.colorSubgraph_verts, peelInv_filter_raw inv u, Finset.sum_singleton] at hm

private lemma peelInv_edgeMult_raw_raw {V₀ : Type v} {E₀ : Type w} {κ : Type t}
    [Fintype V₀] [DecidableEq V₀]
    {L₀ : LoopedMultigraph V₀ E₀} {c₀ : E₀ → κ} {η₀ : V₀ → ℕ} {S : Finset V₀}
    {L : LoopedMultigraph (PeeledOrRaw V₀ η₀ S) E₀}
    (inv : PeelInv L₀ c₀ η₀ S L) {u v : {x : V₀ // x ∈ S}} (huv : u ≠ v) :
    L.edgeMult (.inr u) (.inr v) = L₀.edgeMult u.val v.val := by
  classical
  have hm := congr_arg (fun K ↦ K.edgeMult u.val v.val) inv.amalg
  change (L.mapVerts (amalgProj η₀ S) Finset.univ _).edgeMult (amalgProj η₀ S (.inr u)) v.val =
    L₀.edgeMult u.val v.val at hm
  rw [L.mapVerts_edgeMult_singleton_left _ _ _
    (inv.verts ▸ Finset.mem_univ (Sum.inr u : PeeledOrRaw V₀ η₀ S)) rfl
    (fun w _ hw ↦ by
      have hmem : w ∈ L.verts.filter (fun z ↦ amalgProj η₀ S z = u.val) :=
        Finset.mem_filter.mpr ⟨inv.verts ▸ Finset.mem_univ w, hw⟩
      rwa [peelInv_filter_raw inv u, Finset.mem_singleton] at hmem)
    (fun h ↦ huv (Subtype.ext h)), peelInv_filter_raw inv v, Finset.sum_singleton] at hm
  exact hm

private lemma peel_step {V₀ : Type v} {E₀ : Type w} {κ : Type t}
    [Fintype V₀] [DecidableEq V₀] [Finite κ]
    (L₀ : LoopedMultigraph V₀ E₀) (c₀ : E₀ → κ) (η₀ : V₀ → ℕ)
    (hη_pos : ∀ w : V₀, 1 ≤ η₀ w)
    (hη_loop : ∀ w : V₀, η₀ w = 1 → L₀.loopTwoMult w = 0)
    (S : Finset V₀) {α : V₀} (hα : α ∈ S)
    (L : LoopedMultigraph (PeeledOrRaw V₀ η₀ S) E₀) (inv : PeelInv L₀ c₀ η₀ S L) :
    ∃ L' : LoopedMultigraph (PeeledOrRaw V₀ η₀ (S.erase α)) E₀,
      PeelInv L₀ c₀ η₀ (S.erase α) L' := by
  classical
  let α₀ : PeeledOrRaw V₀ η₀ S := .inr ⟨α, hα⟩
  have hα₀ : α₀ ∈ L.verts := inv.verts ▸ Finset.mem_univ α₀
  obtain ⟨F, hF_det, hF_l2, hF_deg, _, hF_eu, hF_pair⟩ :=
    L.exists_detachment_approxEq hα₀ c₀ (hη_pos α)
  let Rest := {u : PeeledOrRaw V₀ η₀ S // u ∈ L.verts ∧ u ≠ α₀}
  let S' := S.erase α
  let liftPeeled (w : {x : V₀ // x ∉ S}) (i : Fin (η₀ w.val)) : Rest :=
    ⟨.inl ⟨w, i⟩, inv.verts ▸ Finset.mem_univ _, by simp [α₀]⟩
  let liftRaw (z : {x : V₀ // x ∈ S'}) : Rest :=
    ⟨.inr ⟨z.val, Finset.mem_of_mem_erase z.property⟩, inv.verts ▸ Finset.mem_univ _,
      fun h ↦ Finset.ne_of_mem_erase z.property (congrArg Subtype.val (Sum.inr.inj h))⟩
  let eStep : Rest ⊕ Fin (η₀ α) ≃ PeeledOrRaw V₀ η₀ S' :=
    { toFun := fun
        | .inl ⟨.inl ⟨w, i⟩, _⟩ => .inl ⟨⟨w.val, fun h ↦ w.property (Finset.mem_of_mem_erase h)⟩, i⟩
        | .inl ⟨.inr z, h⟩ =>
          .inr ⟨z.val, Finset.mem_erase.mpr
            ⟨fun hza ↦ h.2 (congrArg Sum.inr (Subtype.ext hza)), z.property⟩⟩
        | .inr i => .inl ⟨⟨α, Finset.notMem_erase α S⟩, i⟩
      invFun := fun
        | .inl ⟨⟨x, hx⟩, i⟩ =>
          if hxa : x = α then .inr (hxa ▸ i)
          else .inl (liftPeeled ⟨x, fun h ↦ hx (Finset.mem_erase.mpr ⟨hxa, h⟩)⟩ i)
        | .inr z => .inl (liftRaw z)
      left_inv := fun v ↦ by
        rcases v with ⟨⟨⟨⟨x, hx⟩, i⟩ | ⟨z, hz⟩, hv⟩⟩ | i
        · have hxa : x ≠ α := fun h ↦ hx (h ▸ hα)
          simp [hxa, liftPeeled]
        · simp [liftRaw]
        · simp
      right_inv := fun v ↦ by
        rcases v with ⟨⟨x, hx⟩, i⟩ | ⟨z, hz⟩
        · by_cases hxa : x = α
          · cases hxa; simp
          · simp [hxa, liftPeeled]
        · simp [liftRaw] }
  have heStep_inj : Set.InjOn eStep F.verts := fun _ _ _ _ h ↦ eStep.injective h
  let L' := F.mapVerts eStep Finset.univ (fun _ _ ↦ Finset.mem_univ _)
  have hamalg_eq : (amalgProj η₀ S') ∘ eStep =
      (amalgProj η₀ S) ∘ (Sum.elim Subtype.val (fun _ : Fin (η₀ α) ↦ α₀)) := by
    funext v; rcases v with ⟨⟨⟨w, i⟩ | z, _⟩⟩ | i <;> rfl
  have hamalg' : L'.mapVerts (amalgProj η₀ S') Finset.univ (fun _ _ ↦ Finset.mem_univ _) = L₀ := by
    have h1 : L'.mapVerts (amalgProj η₀ S') Finset.univ (fun _ _ ↦ Finset.mem_univ _) =
        (F.mapVerts (Sum.elim Subtype.val (fun _ : Fin (η₀ α) ↦ α₀)) L.verts
          (fun w _ ↦ match w with | .inl u => u.property.1 | .inr _ => hα₀)).mapVerts
          (amalgProj η₀ S) Finset.univ (fun _ _ ↦ Finset.mem_univ _) := by
      refine LoopedMultigraph.ext rfl rfl (funext fun e ↦ ?_)
      simp only [L', LoopedMultigraph.mapVerts_endpts, Multiset.map_map]
      exact congrArg (fun φ ↦ Multiset.map φ (F.endpts e)) hamalg_eq
    rw [h1, hF_det.mapVerts_eq hα₀]; exact inv.amalg
  have hPeeled_eq_α {hx : α ∉ S'} (i : Fin (η₀ α)) :
      (Sum.inl ⟨⟨α, hx⟩, i⟩ : PeeledOrRaw V₀ η₀ S') = eStep (.inr i) := rfl
  have hPeeled_eq_old {x : V₀} {hx : x ∉ S'} (hxS : x ∉ S) (i : Fin (η₀ x)) :
      (Sum.inl ⟨⟨x, hx⟩, i⟩ : PeeledOrRaw V₀ η₀ S') = eStep (.inl (liftPeeled ⟨x, hxS⟩ i)) := rfl
  have hne_liftPeeled {w : {x : V₀ // x ∉ S}} {i j : Fin (η₀ w.val)} (hij : i ≠ j) :
      liftPeeled w i ≠ liftPeeled w j := fun h ↦
    hij (eq_of_heq (Sigma.ext_iff.mp (Sum.inl.inj (Subtype.ext_iff.mp h))).2)
  have hne_liftPP {w z : {x : V₀ // x ∉ S}} (hne : w.val ≠ z.val)
      (i : Fin (η₀ w.val)) (j : Fin (η₀ z.val)) :
      liftPeeled w i ≠ liftPeeled z j :=
    fun h ↦ hne (congrArg (fun r : Rest ↦ amalgProj η₀ S r.val) h)
  have hl2' : ∀ (w : {x : V₀ // x ∉ S'}) (i : Fin (η₀ w.val)),
      L'.loopTwoMult (.inl ⟨w, i⟩) = 0 := by
    rintro ⟨x, hx⟩ i
    by_cases hxa : x = α
    · cases hxa
      rw [hPeeled_eq_α i, F.mapVerts_loopTwoMult_of_injOn _ heStep_inj (hF_det.1 (.inr i))]
      by_cases h2 : 2 ≤ η₀ α
      · exact hF_l2 h2 i
      · have hl0 : L.loopTwoMult α₀ = 0 :=
          (peelInv_loopTwo_raw inv ⟨α, hα⟩).trans (hη_loop α (by have := hη_pos α; omega))
        have hm := congr_arg (fun K ↦ 2 * K.loopTwoMult α₀) (hF_det.mapVerts_eq hα₀)
        rw [hl0, mul_zero, LoopedMultigraph.two_mul_mapVerts_loopTwoMult] at hm
        have hi_mem : (Sum.inr i : Rest ⊕ Fin (η₀ α)) ∈ F.verts.filter
            (fun v ↦ Sum.elim Subtype.val (fun _ : Fin (η₀ α) ↦ α₀) v = α₀) :=
          Finset.mem_filter.mpr ⟨hF_det.1 (.inr i), rfl⟩
        have hle := Finset.single_le_sum (f := fun v ↦ F.loopTwoMult v)
          (fun _ _ ↦ Nat.zero_le _) hi_mem
        omega
    · have hxS : x ∉ S := fun h ↦ hx (Finset.mem_erase.mpr ⟨hxa, h⟩)
      rw [hPeeled_eq_old hxS i, F.mapVerts_loopTwoMult_of_injOn _ heStep_inj (hF_det.1 _),
        hF_det.loopTwoMult_inl hα₀ (liftPeeled ⟨x, hxS⟩ i)]
      exact inv.loopTwo_peeled ⟨x, hxS⟩ i
  have hcol' : ∀ (w : {x : V₀ // x ∉ S'}) (i : Fin (η₀ w.val)) (ℓ : κ),
      FloorRing.ApproxEq (((L'.colorSubgraph c₀ ℓ).degree (.inl ⟨w, i⟩) : ℤ) : ℚ)
        (((L₀.colorSubgraph c₀ ℓ).degree w.val : ℚ) / (η₀ w.val : ℕ)) := by
    rintro ⟨x, hx⟩ i ℓ
    by_cases hxa : x = α
    · cases hxa
      have hdeg : (L'.colorSubgraph c₀ ℓ).degree (.inl ⟨⟨α, hx⟩, i⟩) =
          (F.colorSubgraph c₀ ℓ).degree (.inr i) := by
        rw [hPeeled_eq_α i]; dsimp [L']; rw [LoopedMultigraph.mapVerts_colorSubgraph]
        exact (F.colorSubgraph c₀ ℓ).mapVerts_degree_of_injOn _ heStep_inj (hF_det.1 (.inr i))
      rw [hdeg, ← peelInv_colorDeg_raw inv ⟨α, hα⟩ ℓ]
      exact hF_deg i ℓ
    · have hxS : x ∉ S := fun h ↦ hx (Finset.mem_erase.mpr ⟨hxa, h⟩)
      have hdeg : (L'.colorSubgraph c₀ ℓ).degree (.inl ⟨⟨x, hx⟩, i⟩) =
          (L.colorSubgraph c₀ ℓ).degree (.inl ⟨⟨x, hxS⟩, i⟩) := by
        rw [hPeeled_eq_old hxS i]; dsimp [L']
        rw [LoopedMultigraph.mapVerts_colorSubgraph,
          (F.colorSubgraph c₀ ℓ).mapVerts_degree_of_injOn _ heStep_inj (hF_det.1 _)]
        exact (hF_det.colorSubgraph c₀ ℓ).degree_inl hα₀ (liftPeeled ⟨x, hxS⟩ i)
      rw [hdeg]; exact inv.colorDeg ⟨x, hxS⟩ i ℓ
  have hint' : ∀ (w : {x : V₀ // x ∉ S'}), 2 ≤ η₀ w.val →
      ∀ i j : Fin (η₀ w.val), i ≠ j →
        FloorRing.ApproxEq ((L'.edgeMult (.inl ⟨w, i⟩) (.inl ⟨w, j⟩) : ℤ) : ℚ)
          ((L₀.loopTwoMult w.val : ℚ) / ((η₀ w.val).choose 2 : ℕ)) := by
    rintro ⟨x, hx⟩ hη i j hij
    by_cases hxa : x = α
    · cases hxa
      rw [hPeeled_eq_α i, hPeeled_eq_α j,
        F.mapVerts_edgeMult_of_injOn _ heStep_inj (hF_det.1 _) (hF_det.1 _) (by simp [hij]),
        ← peelInv_loopTwo_raw inv ⟨α, hα⟩]
      exact hF_pair i j hij
    · have hxS : x ∉ S := fun h ↦ hx (Finset.mem_erase.mpr ⟨hxa, h⟩)
      rw [hPeeled_eq_old hxS i, hPeeled_eq_old hxS j,
        F.mapVerts_edgeMult_of_injOn _ heStep_inj (hF_det.1 _) (hF_det.1 _)
          (fun h ↦ hne_liftPeeled hij (Sum.inl.inj h)),
        hF_det.edgeMult_inl_inl hα₀]
      exact inv.internalMult ⟨x, hxS⟩ hη i j hij
  have hPR' : ∀ (w : {x : V₀ // x ∉ S'}) (i : Fin (η₀ w.val)) (z : {x : V₀ // x ∈ S'}),
      FloorRing.ApproxEq ((L'.edgeMult (.inl ⟨w, i⟩) (.inr z) : ℤ) : ℚ)
        ((L₀.edgeMult w.val z.val : ℚ) / (η₀ w.val : ℕ)) := by
    rintro ⟨x, hx⟩ i z
    have heqz : (Sum.inr z : PeeledOrRaw V₀ η₀ S') = eStep (.inl (liftRaw z)) := rfl
    by_cases hxa : x = α
    · cases hxa
      rw [hPeeled_eq_α i, heqz, F.mapVerts_edgeMult_of_injOn _ heStep_inj (hF_det.1 _) (hF_det.1 _)
        (by simp), ← peelInv_edgeMult_raw_raw inv (u := ⟨α, hα⟩)
        (v := ⟨z.val, Finset.mem_of_mem_erase z.property⟩)
        (fun h ↦ (Finset.ne_of_mem_erase z.property).symm (congrArg Subtype.val h))]
      exact hF_eu i (liftRaw z)
    · have hxS : x ∉ S := fun h ↦ hx (Finset.mem_erase.mpr ⟨hxa, h⟩)
      rw [hPeeled_eq_old hxS i, heqz,
        F.mapVerts_edgeMult_of_injOn _ heStep_inj (hF_det.1 _) (hF_det.1 _)
          (fun h ↦ by cases Sum.inl.inj h),
        hF_det.edgeMult_inl_inl hα₀]
      exact inv.crossPR ⟨x, hxS⟩ i ⟨z.val, Finset.mem_of_mem_erase z.property⟩
  have hPP_new_old : ∀ {hx : α ∉ S'} {z : V₀} (hzS : z ∉ S), z ≠ α →
      ∀ (i : Fin (η₀ α)) (j : Fin (η₀ z)),
        FloorRing.ApproxEq
          ((L'.edgeMult (.inl ⟨⟨α, hx⟩, i⟩)
            (.inl ⟨⟨z, fun h ↦ hzS (Finset.mem_of_mem_erase h)⟩, j⟩) : ℤ) : ℚ)
          ((L₀.edgeMult α z : ℚ) / ((η₀ α * η₀ z : ℕ))) := by
    intro hx z hzS _ i j
    rw [hPeeled_eq_α i, hPeeled_eq_old hzS j,
      F.mapVerts_edgeMult_of_injOn _ heStep_inj (hF_det.1 _) (hF_det.1 _) (by simp), mul_comm]
    have h1 := inv.crossPR ⟨z, hzS⟩ j ⟨α, hα⟩
    rw [L.edgeMult_comm, L₀.edgeMult_comm] at h1
    exact approxEq_mul_chain (hη_pos z) (hη_pos α) h1 (hF_eu i (liftPeeled ⟨z, hzS⟩ j))
  have hPP' : ∀ (w z : {x : V₀ // x ∉ S'}), w ≠ z →
      ∀ (i : Fin (η₀ w.val)) (j : Fin (η₀ z.val)),
        FloorRing.ApproxEq ((L'.edgeMult (.inl ⟨w, i⟩) (.inl ⟨z, j⟩) : ℤ) : ℚ)
          ((L₀.edgeMult w.val z.val : ℚ) / ((η₀ w.val * η₀ z.val : ℕ))) := by
    rintro ⟨wx, hwx⟩ ⟨zx, hzx⟩ hwz i j
    have hne : wx ≠ zx := fun h ↦ hwz (Subtype.ext h)
    by_cases hwa : wx = α
    · subst hwa
      exact hPP_new_old (fun h ↦ hzx (Finset.mem_erase.mpr ⟨hne.symm, h⟩)) hne.symm i j
    · by_cases hza : zx = α
      · subst hza
        rw [L'.edgeMult_comm, L₀.edgeMult_comm, mul_comm]
        exact hPP_new_old (fun h ↦ hwx (Finset.mem_erase.mpr ⟨hwa, h⟩)) hne j i
      · have hwS : wx ∉ S := fun h ↦ hwx (Finset.mem_erase.mpr ⟨hwa, h⟩)
        have hzS : zx ∉ S := fun h ↦ hzx (Finset.mem_erase.mpr ⟨hza, h⟩)
        rw [hPeeled_eq_old hwS i, hPeeled_eq_old hzS j,
          F.mapVerts_edgeMult_of_injOn _ heStep_inj (hF_det.1 _) (hF_det.1 _)
            (fun h ↦ hne_liftPP (w := ⟨wx, hwS⟩) (z := ⟨zx, hzS⟩) hne i j (Sum.inl.inj h)),
          hF_det.edgeMult_inl_inl hα₀]
        exact inv.crossPP ⟨wx, hwS⟩ ⟨zx, hzS⟩ (fun h ↦ hne (congrArg Subtype.val h)) i j
  exact ⟨L', ⟨rfl, hamalg', hl2', hcol', hint', hPR', hPP'⟩⟩

private lemma peel_all {V₀ : Type v} {E₀ : Type w} {κ : Type t}
    [Fintype V₀] [DecidableEq V₀] [Finite κ]
    (L₀ : LoopedMultigraph V₀ E₀) (hL₀_verts : L₀.verts = Finset.univ)
    (c₀ : E₀ → κ) (η₀ : V₀ → ℕ)
    (hη_pos : ∀ w : V₀, 1 ≤ η₀ w)
    (hη_loop : ∀ w : V₀, η₀ w = 1 → L₀.loopTwoMult w = 0) :
    ∃ Lf : LoopedMultigraph (PeeledOrRaw V₀ η₀ ∅) E₀, PeelInv L₀ c₀ η₀ ∅ Lf := by
  have hind : ∀ (k : ℕ) (S : Finset V₀), S.card = k →
      ∀ L : LoopedMultigraph (PeeledOrRaw V₀ η₀ S) E₀, PeelInv L₀ c₀ η₀ S L →
        ∃ Lf : LoopedMultigraph (PeeledOrRaw V₀ η₀ ∅) E₀, PeelInv L₀ c₀ η₀ ∅ Lf := by
    intro k; induction k with
    | zero => intro S hk L inv; obtain rfl := Finset.card_eq_zero.mp hk; exact ⟨L, inv⟩
    | succ m ih =>
      intro S hk L inv
      obtain ⟨α, hα⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      obtain ⟨L', inv'⟩ := peel_step L₀ c₀ η₀ hη_pos hη_loop S hα L inv
      exact ih (S.erase α) (by rw [Finset.card_erase_of_mem hα, hk]; rfl) L' inv'
  let eInit : V₀ ≃ PeeledOrRaw V₀ η₀ Finset.univ :=
    { toFun := fun w ↦ .inr ⟨w, Finset.mem_univ w⟩
      invFun := fun | .inl x => (x.1.property (Finset.mem_univ x.1.val)).elim | .inr y => y.val
      left_inv := fun _ ↦ rfl
      right_inv := fun | .inl x => (x.1.property (Finset.mem_univ x.1.val)).elim | .inr _ => rfl }
  let Linit := L₀.mapVerts eInit Finset.univ (fun _ _ ↦ Finset.mem_univ _)
  have hamalg_init : Linit.mapVerts (amalgProj η₀ Finset.univ) Finset.univ
      (fun _ _ ↦ Finset.mem_univ _) = L₀ := by
    refine LoopedMultigraph.ext hL₀_verts.symm rfl (funext fun e ↦ ?_)
    have hcomp : (amalgProj η₀ Finset.univ) ∘ eInit = id := funext fun _ ↦ rfl
    simp only [Linit, LoopedMultigraph.mapVerts_endpts, Multiset.map_map]
    rw [hcomp, Multiset.map_id]
  exact hind (Finset.univ : Finset V₀).card Finset.univ rfl Linit
    ⟨rfl, hamalg_init,
      fun w _ ↦ (w.property (Finset.mem_univ w.val)).elim,
      fun w _ _ ↦ (w.property (Finset.mem_univ w.val)).elim,
      fun w _ _ _ _ ↦ (w.property (Finset.mem_univ w.val)).elim,
      fun w _ _ ↦ (w.property (Finset.mem_univ w.val)).elim,
      fun w _ _ _ _ ↦ (w.property (Finset.mem_univ w.val)).elim⟩

end BahmanianRodgerProof

/-- **Bahmanian–Rodger Balanced Detachment Theorem** (Journal of Graph Theory 70(3), 297–317,
2012, Theorem 3.1): for every finite multigraph `G'` edge-colored by `c`, target vertex set `U`
mapped into `V(G')` by `φ`, and amalgamation multiplicity function `η` satisfying `1 ≤ η w`,
`η w = 1 → G'.loopSet w = ∅`, and `|U ∩ φ ⁻¹' {w}| = η w` on `V(G')`, there exists a loopless
balanced `η`-detachment `G` of `G'` along `φ` with vertex set `V(G) = U` (establishing the
color-degree and pair-multiplicity balance conditions of `Graph.IsBalancedDetachment`). -/
theorem bahmanianRodger_detachment {α : Type u} {α' : Type v} {β : Type w} {γ : Type t}
    (G' : Graph α' β) [Finite V(G')] [Finite E(G')]
    (c : β → γ) (U : Set α) (φ : α → α') (η : α' → ℕ)
    (hU_maps : ∀ u ∈ U, φ u ∈ V(G'))
    (hη_pos : ∀ w ∈ V(G'), 1 ≤ η w)
    (hη_loop : ∀ w ∈ V(G'), η w = 1 → G'.loopSet w = ∅)
    (hφ_card : ∀ w ∈ V(G'), (U ∩ φ ⁻¹' {w}).Finite ∧ (U ∩ φ ⁻¹' {w}).ncard = η w) :
    ∃ G : Graph α β, V(G) = U ∧ G.IsBalancedDetachment G' c φ η := by
  classical
  let V₀ := V(G')
  let E₀ := E(G')
  have : Fintype V₀ := Fintype.ofFinite V₀
  have : Fintype E₀ := Fintype.ofFinite E₀
  let κ := {k : γ // ∃ e : E₀, c e.val = k}
  have : Finite κ :=
    Finite.of_surjective (fun e : E₀ ↦ (⟨c e.val, e, rfl⟩ : κ)) fun ⟨_, e, hk⟩ ↦ ⟨e, Subtype.ext hk⟩
  let c₀ : E₀ → κ := fun e ↦ ⟨c e.val, e, rfl⟩
  let η₀ : V₀ → ℕ := fun w ↦ η w.val
  let endptOf (e : E₀) : V₀ × V₀ :=
    let h := G'.exists_isLink_of_mem_edgeSet e.property
    (⟨h.choose, h.choose_spec.choose_spec.left_mem⟩,
      ⟨h.choose_spec.choose, h.choose_spec.choose_spec.right_mem⟩)
  have hendptOf_spec (e : E₀) : G'.IsLink e.val (endptOf e).1.val (endptOf e).2.val :=
    (G'.exists_isLink_of_mem_edgeSet e.property).choose_spec.choose_spec
  let L₀ : LoopedMultigraph V₀ E₀ :=
    { verts := Finset.univ, edges := Finset.univ, endpts := fun e ↦ {(endptOf e).1, (endptOf e).2}
      card_endpts := fun _ _ ↦ Or.inr (Multiset.card_pair _ _)
      endpts_subset_verts := fun _ _ _ _ ↦ Finset.mem_univ _
      endpts_eq_zero_of_notMem := fun e he ↦ (he (Finset.mem_univ e)).elim }
  have hL₀_endpts_iff (e : E₀) (w z : V₀) : L₀.endpts e = {w, z} ↔ G'.IsLink e.val w.val z.val := by
    have hlink := hendptOf_spec e
    change ({(endptOf e).1, (endptOf e).2} : Multiset V₀) = {w, z} ↔ _
    rw [multiset_pair_eq_pair_iff]
    refine ⟨by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> [rwa [← h1, ← h2]; exact (h1 ▸ h2 ▸ hlink).symm],
      fun h ↦ ?_⟩
    rcases hlink.eq_and_eq_or_eq_and_eq h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
    · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
  have hL₀_loopTwo (w : V₀) : L₀.loopTwoMult w = (G'.loopSet w.val).ncard := by
    rw [LoopedMultigraph.loopTwoMult_eq_card_filter, ← Set.ncard_coe_finset]
    refine Set.ncard_congr (fun e _ ↦ e.val) (fun e he ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun e he ↦ ⟨⟨e, he.edge_mem⟩, Finset.mem_coe.mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hL₀_endpts_iff _ w w).mpr he⟩), rfl⟩)
    simp only [Finset.mem_coe, Finset.mem_filter, hL₀_endpts_iff] at he
    exact he.2
  have hL₀_edgeMult (w z : V₀) : L₀.edgeMult w z = G'.edgeMultiplicity w.val z.val := by
    rw [LoopedMultigraph.edgeMult_eq_card_filter, Graph.edgeMultiplicity_def,
      ← Set.ncard_coe_finset]
    refine Set.ncard_congr (fun e _ ↦ e.val) (fun e he ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun e he ↦ ?_)
    · simp only [Finset.mem_coe, Finset.mem_filter, hL₀_endpts_iff] at he
      exact (G'.mem_linkEdgeSet_iff w.val z.val e.val).mpr he.2
    · have hl := (G'.mem_linkEdgeSet_iff w.val z.val e).mp he
      exact ⟨⟨e, hl.edge_mem⟩, Finset.mem_coe.mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hL₀_endpts_iff _ w z).mpr hl⟩), rfl⟩
  have hL₀_colorDeg (w : V₀) (ℓ : κ) :
      (L₀.colorSubgraph c₀ ℓ).degree w = (G'.edgeColorSubgraph c ℓ.val).degree w.val := by
    rw [LoopedMultigraph.colorSubgraph_degree_eq,
      (G'.edgeColorSubgraph c ℓ.val).degree_eq_ncard_add_ncard_of_finite w.val]
    have hcard_eq : ∀ (S : Set β) (P : E₀ → Prop) [DecidablePred P],
        (∀ e : E₀, P e ↔ e.val ∈ S) → (∀ e ∈ S, e ∈ E(G')) →
        (S ∩ c ⁻¹' {ℓ.val}).ncard = ((Finset.univ.filter fun e : E₀ ↦ c₀ e = ℓ).filter P).card := by
      intro S P _ hP hSE
      rw [← Set.ncard_coe_finset]; symm
      refine Set.ncard_congr (fun e _ ↦ e.val) (fun e he ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun e he ↦ ⟨⟨e, hSE e he.1⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext he.2⟩, (hP _).mpr he.1⟩), rfl⟩)
      simp only [Finset.mem_coe, Finset.mem_filter] at he
      exact ⟨(hP e).mp he.2, congrArg Subtype.val he.1.2⟩
    have hinc := hcard_eq (G'.incidenceSet w.val) (fun e : E₀ ↦ G'.Inc e.val w.val)
      (fun _ ↦ Iff.rfl) (fun _ h ↦ h.edge_mem)
    have hloop := hcard_eq (G'.loopSet w.val) (fun e : E₀ ↦ G'.IsLoopAt e.val w.val)
      (fun _ ↦ Iff.rfl) (fun _ h ↦ h.edge_mem)
    rw [incidenceSet_edgeColorSubgraph, loopSet_edgeColorSubgraph, hinc, hloop,
      Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    change ∑ e ∈ Finset.univ.filter (fun e : E₀ ↦ c₀ e = ℓ), (L₀.endpts e).count w = _
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hlink := hendptOf_spec e
    have hinc_iff : G'.Inc e.val w.val ↔ (endptOf e).1 = w ∨ (endptOf e).2 = w :=
      ⟨fun ⟨_, hx⟩ ↦ by
        rcases hlink.eq_and_eq_or_eq_and_eq hx with ⟨h, _⟩ | ⟨_, h⟩ <;>
          [exact .inl (Subtype.ext h); exact .inr (Subtype.ext h)],
        by rintro (rfl | rfl); exacts [⟨_, hlink⟩, ⟨_, hlink.symm⟩]⟩
    have hloop_iff : G'.IsLoopAt e.val w.val ↔ (endptOf e).1 = w ∧ (endptOf e).2 = w :=
      ⟨fun hl ↦ by
        rcases hlink.eq_and_eq_or_eq_and_eq hl with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          exact ⟨Subtype.ext h1, Subtype.ext h2⟩,
        fun ⟨h1, h2⟩ ↦ by simpa [h1, h2] using hlink⟩
    change ({(endptOf e).1, (endptOf e).2} : Multiset V₀).count w = _
    rw [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
    by_cases hu : (endptOf e).1 = w <;> by_cases hv : (endptOf e).2 = w <;>
      simp [hinc_iff, hloop_iff, hu, hv] <;> simp [Ne.symm, hu, hv]
  obtain ⟨Lf, invf⟩ := peel_all L₀ rfl c₀ η₀ (fun w ↦ hη_pos w.val w.property)
    (fun w h1 ↦ by rw [hL₀_loopTwo, hη_loop w.val w.property h1, Set.ncard_empty])
  have hLf_edges : Lf.edges = Finset.univ := by
    simpa [L₀] using congr_arg LoopedMultigraph.edges invf.amalg
  have hLf_card_two (e : E₀) : (Lf.endpts e).card = 2 := by
    simpa [L₀] using congr_arg (fun K ↦ (K.endpts e).card) invf.amalg
  have hLf_loopTwo_zero (x : PeeledOrRaw V₀ η₀ ∅) : Lf.loopTwoMult x = 0 := by
    rcases x with ⟨w, i⟩ | y
    · exact invf.loopTwo_peeled w i
    · exact (Finset.notMem_empty y.val y.property).elim
  let fibEquiv (w : V₀) : Fin (η₀ w) ≃ {u : U // φ u.val = w.val} := by
    have : Fintype ↥(U ∩ φ ⁻¹' {w.val}) := (hφ_card w.val w.property).1.fintype
    have hcard : Fintype.card ↥(U ∩ φ ⁻¹' {w.val}) = η₀ w := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      exact (hφ_card w.val w.property).2
    exact (Fintype.equivFinOfCardEq hcard).symm.trans
      { toFun := fun x ↦ ⟨⟨x.val, x.property.1⟩, x.property.2⟩
        invFun := fun u ↦ ⟨u.val.val, u.val.property, u.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  let ePR : PeeledOrRaw V₀ η₀ ∅ ≃ Σ w : V₀, Fin (η₀ w) :=
    { toFun := fun
        | .inl ⟨w, i⟩ => ⟨w.val, i⟩
        | .inr y => (Finset.notMem_empty y.val y.property).elim
      invFun := fun ⟨w, i⟩ ↦ .inl ⟨⟨w, Finset.notMem_empty w⟩, i⟩
      left_inv := fun | .inl ⟨_, _⟩ => rfl | .inr y => (Finset.notMem_empty y.val y.property).elim
      right_inv := fun _ ↦ rfl }
  let eFibU : (Σ w : V₀, {u : U // φ u.val = w.val}) ≃ U :=
    { toFun := fun ⟨_, u⟩ ↦ u.val
      invFun := fun u ↦ ⟨⟨φ u.val, hU_maps u.val u.property⟩, ⟨u, rfl⟩⟩
      left_inv := fun ⟨w, ⟨u, hu⟩⟩ ↦ by
        have hw : (⟨φ u.val, hU_maps u.val u.property⟩ : V₀) = w := Subtype.ext hu
        cases hw; rfl
      right_inv := fun _ ↦ rfl }
  let eU : PeeledOrRaw V₀ η₀ ∅ ≃ U :=
    ePR.trans ((Equiv.sigmaCongrRight fibEquiv).trans eFibU)
  have heU_symm_eq {u : α} (hu : u ∈ U) : eU.symm ⟨u, hu⟩ =
      .inl ⟨⟨⟨φ u, hU_maps u hu⟩, Finset.notMem_empty _⟩,
        (fibEquiv ⟨φ u, hU_maps u hu⟩).symm ⟨⟨u, hu⟩, rfl⟩⟩ := rfl
  have heU_proj (x : PeeledOrRaw V₀ η₀ ∅) : φ (eU x).val = (amalgProj η₀ ∅ x).val := by
    rcases x with ⟨⟨w, _⟩, i⟩ | y
    · exact (fibEquiv w i).property
    · exact (Finset.notMem_empty y.val y.property).elim
  let G : Graph α β :=
    { vertexSet := U, edgeSet := E(G')
      IsLink e u v := ∃ (he : e ∈ E(G')) (hu : u ∈ U) (hv : v ∈ U),
        Lf.endpts ⟨e, he⟩ = {eU.symm ⟨u, hu⟩, eU.symm ⟨v, hv⟩}
      isLink_symm _ _ := ⟨fun _ _ h ↦ by
        rcases h with ⟨he, hu, hv, hend⟩
        exact ⟨he, hv, hu, hend.trans (Multiset.pair_comm _ _)⟩⟩
      eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
        rcases h₁ with ⟨_, _, _, hend₁⟩; rcases h₂ with ⟨_, _, _, hend₂⟩
        rcases (multiset_pair_eq_pair_iff _ _ _ _).mp (hend₁.symm.trans hend₂) with
          ⟨h1, _⟩ | ⟨h1, _⟩
        · exact .inl (congrArg Subtype.val (eU.symm.injective h1))
        · exact .inr (congrArg Subtype.val (eU.symm.injective h1))
      edge_mem_iff_exists_isLink e :=
        ⟨fun he ↦ by
          obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.mp (hLf_card_two ⟨e, he⟩)
          exact ⟨(eU a).val, (eU b).val, he, (eU a).property, (eU b).property, by simpa using hab⟩,
         fun h ↦ by rcases h with ⟨_, _, he, _, _, _⟩; exact he⟩
      left_mem_of_isLink _ _ _ h := by rcases h with ⟨_, hu, _, _⟩; exact hu }
  have hG_loopless : G.Loopless := ⟨fun e u h ↦ by
    rcases h with ⟨he, hu, _, hend⟩
    have hpos : 0 < Lf.loopTwoMult (eU.symm ⟨u, hu⟩) := by
      rw [LoopedMultigraph.loopTwoMult_eq_card_filter]
      exact Finset.card_pos.mpr
        ⟨⟨e, he⟩, Finset.mem_filter.mpr ⟨hLf_edges ▸ Finset.mem_univ _, hend⟩⟩
    have := hLf_loopTwo_zero (eU.symm ⟨u, hu⟩); omega⟩
  have hG_det : G.IsDetachmentOf G' φ := ⟨hU_maps, rfl, fun e u v h ↦ by
    rcases h with ⟨he, hu, hv, hend⟩
    have hmap := congr_arg (Multiset.map (amalgProj η₀ ∅)) hend
    have hL₀ : (Lf.endpts ⟨e, he⟩).map (amalgProj η₀ ∅) = L₀.endpts ⟨e, he⟩ :=
      congr_fun (congr_arg LoopedMultigraph.endpts invf.amalg) ⟨e, he⟩
    have hproj (z : α) (hz : z ∈ U) : amalgProj η₀ ∅ (eU.symm ⟨z, hz⟩) = ⟨φ z, hU_maps z hz⟩ := by
      apply Subtype.ext; rw [← heU_proj]; simp
    have hmap' : L₀.endpts ⟨e, he⟩ = {⟨φ u, hU_maps u hu⟩, ⟨φ v, hU_maps v hv⟩} := by
      simpa [hL₀, hproj u hu, hproj v hv] using hmap
    exact (hL₀_endpts_iff ⟨e, he⟩ ⟨φ u, hU_maps u hu⟩ ⟨φ v, hU_maps v hv⟩).mp hmap'⟩
  have hG_edgeMult {u v : α} (hu : u ∈ U) (hv : v ∈ U) :
      G.edgeMultiplicity u v = Lf.edgeMult (eU.symm ⟨u, hu⟩) (eU.symm ⟨v, hv⟩) := by
    rw [Graph.edgeMultiplicity_def, LoopedMultigraph.edgeMult_eq_card_filter,
      ← Set.ncard_coe_finset]
    refine Set.ncard_congr (fun e he ↦ ⟨e, ((G.mem_linkEdgeSet_iff u v e).mp he).edge_mem⟩)
      (fun e he ↦ ?_) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun e he ↦ ⟨e.val, (G.mem_linkEdgeSet_iff u v e.val).mpr
        ⟨e.property, hu, hv, (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2⟩,
        Subtype.eta e e.property⟩)
    simp only [Finset.mem_coe, Finset.mem_filter, hLf_edges, Finset.mem_univ, true_and]
    exact ((G.mem_linkEdgeSet_iff u v e).mp he).2.2.2
  refine ⟨G, rfl, hG_det, hG_loopless, hφ_card, ?_, ?_, ?_⟩
  · intro w hw u hu hφu k
    by_cases hk : ∃ e : E₀, c e.val = k
    · let ℓ : κ := ⟨k, hk⟩
      have hdeg_eq : (G.edgeColorSubgraph c k).degree u =
          (Lf.colorSubgraph c₀ ℓ).degree (eU.symm ⟨u, hu⟩) := by
        have hloop0 : (G.edgeColorSubgraph c k).loopSet u = ∅ := by
          ext e; simp only [Set.mem_empty_iff_false, iff_false, mem_loopSet]
          exact (G.edgeColorSubgraph c k).not_isLoopAt e u
        rw [(G.edgeColorSubgraph c k).degree_eq_ncard_add_ncard_of_finite u, hloop0,
          Set.ncard_empty, add_zero, LoopedMultigraph.colorSubgraph_degree_eq, hLf_edges]
        have hinc_eq : ((G.edgeColorSubgraph c k).incidenceSet u).ncard =
            ((Finset.univ.filter fun e : E₀ ↦ c₀ e = ℓ).filter
              fun e : E₀ ↦ eU.symm ⟨u, hu⟩ ∈ Lf.endpts e).card := by
          rw [← Set.ncard_coe_finset]; symm
          refine Set.ncard_congr (fun e _ ↦ e.val) (fun e he ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun e he ↦ ?_)
          · simp only [Finset.mem_coe, Finset.mem_filter] at he
            obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.mp (hLf_card_two e)
            have hce : c e.val = k := congrArg Subtype.val he.1.2
            rw [hab] at he
            rw [incidenceSet_edgeColorSubgraph]
            rcases (by simpa using he.2 : eU.symm ⟨u, hu⟩ = a ∨ eU.symm ⟨u, hu⟩ = b) with h1 | h1
            · exact ⟨⟨(eU b).val, e.property, hu, (eU b).property, by simpa [h1] using hab⟩, hce⟩
            · exact ⟨⟨(eU a).val, e.property, hu, (eU a).property,
                by simpa [h1] using hab.trans (Multiset.pair_comm a b)⟩, hce⟩
          · rw [incidenceSet_edgeColorSubgraph] at he
            rcases he with ⟨⟨_, he_mem, _, _, hend⟩, hce⟩
            exact ⟨⟨e, he_mem⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, Subtype.ext hce⟩, by rw [hend]; simp⟩), rfl⟩
        rw [hinc_eq, Finset.card_filter]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.mp (hLf_card_two e)
        have hne : a ≠ b := by
          rintro rfl
          have hpos : 0 < Lf.loopTwoMult a := by
            rw [LoopedMultigraph.loopTwoMult_eq_card_filter]
            exact Finset.card_pos.mpr
              ⟨e, Finset.mem_filter.mpr ⟨hLf_edges ▸ Finset.mem_univ _, hab⟩⟩
          have := hLf_loopTwo_zero a; omega
        rw [hab]
        by_cases ha : eU.symm ⟨u, hu⟩ = a <;> by_cases hb : eU.symm ⟨u, hu⟩ = b <;>
          simp [ha, hb, hne, hne.symm]
      rw [hdeg_eq, ← hφu, ← hL₀_colorDeg ⟨φ u, hU_maps u hu⟩ ℓ, heU_symm_eq hu,
        approxDiv_iff_intCast_approxEq_div (hη_pos (φ u) (hU_maps u hu))]
      exact invf.colorDeg ⟨⟨φ u, hU_maps u hu⟩, Finset.notMem_empty _⟩ _ ℓ
    · rw [degree_edgeColorSubgraph_eq_zero G c k u (fun _ he hc ↦ hk ⟨⟨_, he.edge_mem⟩, hc⟩),
        degree_edgeColorSubgraph_eq_zero G' c k w (fun _ he hc ↦ hk ⟨⟨_, he.edge_mem⟩, hc⟩)]
      exact (approxDiv_zero_left (hη_pos w hw)).mpr rfl
  · intro w hw hη u hu u' hu' hφu hφu' hne
    have hfib_eq (z : α) (hz : z ∈ U) (hφz : φ z = w) : eU.symm ⟨z, hz⟩ =
        .inl ⟨⟨⟨w, hw⟩, Finset.notMem_empty _⟩, (fibEquiv ⟨w, hw⟩).symm ⟨⟨z, hz⟩, hφz⟩⟩ := by
      cases hφz; rfl
    have hne_i : (fibEquiv ⟨w, hw⟩).symm ⟨⟨u, hu⟩, hφu⟩ ≠
        (fibEquiv ⟨w, hw⟩).symm ⟨⟨u', hu'⟩, hφu'⟩ := fun h ↦
      hne (by simpa using congrArg (fun x ↦ (fibEquiv ⟨w, hw⟩ x).val.val) h)
    rw [hG_edgeMult hu hu', hfib_eq u hu hφu, hfib_eq u' hu' hφu', ← hL₀_loopTwo ⟨w, hw⟩,
      approxDiv_iff_intCast_approxEq_div (Nat.choose_pos hη)]
    exact invf.internalMult ⟨⟨w, hw⟩, Finset.notMem_empty _⟩ hη _ _ hne_i
  · intro w hw z hz hwz u hu v hv hφu hφv
    have hfib_eq (x : α') (hx : x ∈ V(G')) (y : α) (hy : y ∈ U) (hφy : φ y = x) :
        eU.symm ⟨y, hy⟩ =
          .inl ⟨⟨⟨x, hx⟩, Finset.notMem_empty _⟩, (fibEquiv ⟨x, hx⟩).symm ⟨⟨y, hy⟩, hφy⟩⟩ := by
      cases hφy; rfl
    rw [hG_edgeMult hu hv, hfib_eq w hw u hu hφu, hfib_eq z hz v hv hφv,
      ← hL₀_edgeMult ⟨w, hw⟩ ⟨z, hz⟩,
      approxDiv_iff_intCast_approxEq_div (Nat.mul_pos (hη_pos w hw) (hη_pos z hz))]
    exact invf.crossPP ⟨⟨w, hw⟩, Finset.notMem_empty _⟩ ⟨⟨z, hz⟩, Finset.notMem_empty _⟩
      (fun h ↦ hwz (congrArg Subtype.val (congrArg Subtype.val h))) _ _

private theorem exists_unique_isLink_of_edgeMultiplicity_eq_one
    {V : Type u} {β : Type w} {G : Graph V β} {u v : V} (hmul : G.edgeMultiplicity u v = 1) :
    ∃ e : β, G.IsLink e u v ∧ ∀ f : β, G.IsLink f u v → f = e := by
  rw [G.edgeMultiplicity_def, Set.ncard_eq_one] at hmul
  rcases hmul with ⟨e, he⟩
  exact ⟨e, (G.mem_linkEdgeSet_iff u v e).mp (he.symm ▸ Set.mem_singleton e), fun f hf ↦
    Set.mem_singleton_iff.mp (he ▸ (G.mem_linkEdgeSet_iff u v f).mpr hf)⟩

private theorem eq_singleton_of_ncard_eq_one_mem {α : Type u} {s : Set α} {x : α}
    (hcard : s.ncard = 1) (hx : x ∈ s) : s = {x} := by
  rcases Set.ncard_eq_one.mp hcard with ⟨y, rfl⟩; rw [Set.mem_singleton_iff.mp hx]

private theorem exists_topEdgeLabeling_of_isBalancedDetachment
    {V : Type u} [Finite V] {α' : Type v} {β : Type w} {γ : Type t}
    (G' : Graph α' β) [Finite E(G')] (c : β → γ) (φ : V → α') (η : α' → ℕ)
    (hφ_maps : ∀ u : V, φ u ∈ V(G')) (hη_pos : ∀ w ∈ V(G'), 1 ≤ η w)
    (hφ_card : ∀ w ∈ V(G'), (φ ⁻¹' {w}).ncard = η w)
    (hpair_same : ∀ w ∈ V(G'), 2 ≤ η w → (G'.loopSet w).ncard = (η w).choose 2)
    (hpair_diff : ∀ w ∈ V(G'), ∀ z ∈ V(G'), w ≠ z → G'.edgeMultiplicity w z = η w * η z)
    {G : Graph V β} (hVG : V(G) = Set.univ) (hbal : G.IsBalancedDetachment G' c φ η) :
    ∃ W : SimpleGraph.TopEdgeLabeling V γ,
      (∀ (u : V) (k : γ), ApproxDiv (((W.labelGraph k).neighborSet u).ncard)
        ((G'.edgeColorSubgraph c k).degree (φ u)) (η (φ u))) ∧
      (∀ (u v : V) (huv : u ≠ v) (e : β),
        η (φ u) = 1 → η (φ v) = 1 → G'.IsLink e (φ u) (φ v) → W.get u v huv = c e) := by
  classical
  have hloopless : G.Loopless := hbal.loopless
  have hfinEG : Finite E(G) := hbal.isDetachmentOf.edgeSet_eq.symm ▸ inferInstance
  have hmul_one : ∀ {u v : V}, u ≠ v → G.edgeMultiplicity u v = 1 := by
    intro u v huv
    by_cases hφeq : φ u = φ v
    · have hw : φ u ∈ V(G') := hφ_maps u
      have hpair_sub : ({u, v} : Set V) ⊆ φ ⁻¹' {φ u} := fun x hx ↦ by
        rcases Set.mem_insert_iff.mp hx with rfl | hxv
        · rfl
        · rw [Set.mem_singleton_iff.mp hxv]; exact hφeq.symm
      have h2le : 2 ≤ η (φ u) := by
        have hnc := Set.ncard_le_ncard hpair_sub (Set.toFinite _)
        rwa [Set.ncard_pair huv, hφ_card (φ u) hw] at hnc
      have happ := hbal.approxDiv_edgeMultiplicity_same hw h2le
        (hVG ▸ Set.mem_univ u) (hVG ▸ Set.mem_univ v) rfl hφeq.symm huv
      rw [hpair_same (φ u) hw h2le] at happ
      exact (approxDiv_iff_eq_of_mul (q := 1) (Nat.choose_pos h2le)).mp (by simpa using happ)
    · have hw := hφ_maps u; have hz := hφ_maps v
      have happ := hbal.approxDiv_edgeMultiplicity_diff hw hz hφeq
        (hVG ▸ Set.mem_univ u) (hVG ▸ Set.mem_univ v) rfl rfl
      rw [hpair_diff (φ u) hw (φ v) hz hφeq] at happ
      exact (approxDiv_iff_eq_of_mul (q := 1)
        (Nat.mul_pos (hη_pos (φ u) hw) (hη_pos (φ v) hz))).mp (by simpa using happ)
  have hex_uniq : ∀ {u v : V}, u ≠ v →
      ∃ e : β, G.IsLink e u v ∧ ∀ f : β, G.IsLink f u v → f = e :=
    fun huv ↦ exists_unique_isLink_of_edgeMultiplicity_eq_one (hmul_one huv)
  let edgeOf : ∀ u v : V, (⊤ : SimpleGraph V).Adj u v → β := fun u v huv ↦ (hex_uniq huv.ne).choose
  have hedgeOf_spec : ∀ (u v : V) (huv : (⊤ : SimpleGraph V).Adj u v),
      G.IsLink (edgeOf u v huv) u v ∧ ∀ f : β, G.IsLink f u v → f = edgeOf u v huv :=
    fun u v huv ↦ (hex_uniq huv.ne).choose_spec
  let W : SimpleGraph.TopEdgeLabeling V γ :=
    SimpleGraph.EdgeLabeling.mk (fun u v huv ↦ c (edgeOf u v huv)) fun u v huv ↦
      congrArg c ((hedgeOf_spec u v huv).2 _ (hedgeOf_spec v u huv.symm).1.symm)
  have hW_get_of_isLink : ∀ {u v : V} (huv : u ≠ v) {e : β}, G.IsLink e u v → W.get u v huv = c e :=
    fun {u v} huv {e} he ↦ by
      dsimp only [W]
      rw [SimpleGraph.EdgeLabeling.get_mk]
      exact congrArg c ((hedgeOf_spec u v huv).2 e he).symm
  refine ⟨W, fun u k ↦ ?_, fun u v huv e hηu hηv he ↦ ?_⟩
  · have hloop_empty : (G.edgeColorSubgraph c k).loopSet u = ∅ := by
      ext e; simp only [Set.mem_empty_iff_false, iff_false, mem_loopSet]
      exact (G.edgeColorSubgraph c k).not_isLoopAt e u
    have hdeg_eq : ((W.labelGraph k).neighborSet u).ncard = (G.edgeColorSubgraph c k).degree u := by
      rw [(G.edgeColorSubgraph c k).degree_eq_ncard_add_ncard_of_finite u,
        hloop_empty, Set.ncard_empty, add_zero]
      refine Set.ncard_congr (s := (W.labelGraph k).neighborSet u)
        (t := (G.edgeColorSubgraph c k).incidenceSet u)
        (fun v hv ↦ edgeOf u v ((SimpleGraph.TopEdgeLabeling.labelGraph_adj u v).mp hv).1)
        (fun v hv ↦ by
          obtain ⟨huv, hcol⟩ := (SimpleGraph.TopEdgeLabeling.labelGraph_adj u v).mp hv
          have hl := (hedgeOf_spec u v huv).1
          exact (incidenceSet_edgeColorSubgraph G c k u).symm ▸
            ⟨hl.inc_left, (hW_get_of_isLink huv hl).symm.trans hcol⟩)
        (fun v₁ v₂ hv₁ hv₂ heq ↦ by
          have hl₁ := (hedgeOf_spec u v₁
            ((SimpleGraph.TopEdgeLabeling.labelGraph_adj u v₁).mp hv₁).1).1
          have hl₂ := (hedgeOf_spec u v₂
            ((SimpleGraph.TopEdgeLabeling.labelGraph_adj u v₂).mp hv₂).1).1
          exact (heq ▸ hl₁).right_unique hl₂)
        (fun e he ↦ by
          simp only [incidenceSet_edgeColorSubgraph, Set.mem_inter_iff, mem_incidenceSet,
            Set.mem_preimage, Set.mem_singleton_iff] at he
          rcases he with ⟨⟨v, hl⟩, hce⟩
          exact ⟨v, (SimpleGraph.TopEdgeLabeling.labelGraph_adj u v).mpr
            ⟨hl.ne, (hW_get_of_isLink hl.ne hl).trans hce⟩,
            ((hedgeOf_spec u v hl.ne).2 e hl).symm⟩)
    rw [hdeg_eq]; exact hbal.approxDiv_colorDegree_of_mem (hVG ▸ Set.mem_univ u) k
  · have hfib_u : V(G) ∩ φ ⁻¹' {φ u} = {u} := by
      rw [hVG, Set.univ_inter]
      exact eq_singleton_of_ncard_eq_one_mem ((hφ_card (φ u) (hφ_maps u)).trans hηu) rfl
    have hfib_v : V(G) ∩ φ ⁻¹' {φ v} = {v} := by
      rw [hVG, Set.univ_inter]
      exact eq_singleton_of_ncard_eq_one_mem ((hφ_card (φ v) (hφ_maps v)).trans hηv) rfl
    exact hW_get_of_isLink huv (hbal.isDetachmentOf.isLink_of_singleton_fibers hfib_u hfib_v he)

/-- Complete-graph `SimpleGraph.TopEdgeLabeling` detachment corollary of
`Graph.bahmanianRodger_detachment`: when an amalgamated finite multigraph `G'` has loop counts
`(η w).choose 2` at vertices with `2 ≤ η w` and edge multiplicities `η w * η z` between distinct
vertices, `G'` detaches along `φ : V → α'` to an edge labeling `W` of the complete graph on `V`
whose monochromatic degrees approximate those of `G'` divided by `η` and whose colors on edges
between singleton fibers match `c`. -/
theorem exists_topEdgeLabeling_of_amalgamation
    {V : Type u} [Finite V] {α' : Type v} {β : Type w} {γ : Type t}
    (G' : Graph α' β) [Finite V(G')] [Finite E(G')]
    (c : β → γ) (φ : V → α') (η : α' → ℕ)
    (hφ_maps : ∀ u : V, φ u ∈ V(G'))
    (hη_pos : ∀ w ∈ V(G'), 1 ≤ η w)
    (hη_loop : ∀ w ∈ V(G'), η w = 1 → G'.loopSet w = ∅)
    (hφ_card : ∀ w ∈ V(G'), (φ ⁻¹' {w}).ncard = η w)
    (hpair_same : ∀ w ∈ V(G'), 2 ≤ η w → (G'.loopSet w).ncard = (η w).choose 2)
    (hpair_diff : ∀ w ∈ V(G'), ∀ z ∈ V(G'), w ≠ z → G'.edgeMultiplicity w z = η w * η z) :
    ∃ W : SimpleGraph.TopEdgeLabeling V γ,
      (∀ (u : V) (k : γ),
        ApproxDiv (((W.labelGraph k).neighborSet u).ncard)
          ((G'.edgeColorSubgraph c k).degree (φ u)) (η (φ u))) ∧
      (∀ (u v : V) (huv : u ≠ v) (e : β),
        η (φ u) = 1 → η (φ v) = 1 → G'.IsLink e (φ u) (φ v) →
          W.get u v huv = c e) := by
  obtain ⟨G, hVG, hbal⟩ := bahmanianRodger_detachment G' c Set.univ φ η
    (fun u _ ↦ hφ_maps u) hη_pos hη_loop
    (fun w hw ↦ by rw [Set.univ_inter]; exact ⟨Set.toFinite _, hφ_card w hw⟩)
  exact exists_topEdgeLabeling_of_isBalancedDetachment G' c φ η
    hφ_maps hη_pos hφ_card hpair_same hpair_diff hVG hbal

/-! ### 5. Base Cases and Hypothesis Sharpness under Standard Lean Axioms -/

/-- Base case under standard Lean axioms (`η ≡ 1`): every loopless multigraph `G'` is a balanced
`1`-detachment of itself along `id` for any edge coloring `c`. -/
theorem isBalancedDetachment_id_of_loopless {α : Type u} {β : Type v} {γ : Type w}
    (G' : Graph α β) [hL : G'.Loopless] (c : β → γ) :
    G'.IsBalancedDetachment G' c id (fun _ ↦ 1) := by
  refine ⟨isDetachmentOf_id G', hL, fun w hw ↦ ?_,
    fun _ _ _ _ hφ _ ↦ hφ ▸ approxDiv_self_one _, fun _ _ h2 ↦ by dsimp only at h2; omega,
    fun _ _ _ _ _ _ _ _ _ hφu hφv ↦ hφu ▸ hφv ▸ (by rw [mul_one]; exact approxDiv_self_one _)⟩
  have hfib : V(G') ∩ id ⁻¹' {w} = {w} := Set.ext fun u ↦
    ⟨And.right, fun h ↦ ⟨h ▸ hw, h⟩⟩
  rw [hfib]; exact ⟨Set.finite_singleton w, Set.ncard_singleton w⟩

private def completeBouquetDetachment (n : ℕ) :
    Graph (Fin n) {s : Sym2 (Fin n) // ¬ s.IsDiag} where
  vertexSet := Set.univ; edgeSet := Set.univ; IsLink e u v := e.val = s(u, v)
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.trans Sym2.eq_swap⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    rcases Sym2.eq_iff.mp (h₁.symm.trans h₂) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      [exact Or.inl rfl; exact Or.inr rfl]
  edge_mem_iff_exists_isLink e := by
    simp only [Set.mem_univ, true_iff]; exact Sym2.inductionOn e.val fun u v ↦ ⟨u, v, rfl⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

private theorem loopless_completeBouquetDetachment (n : ℕ) :
    (completeBouquetDetachment n).Loopless :=
  ⟨fun e u h ↦ e.property
    (by change e.val = s(u, u) at h; rw [h]; exact Sym2.mk_isDiag_iff.mpr rfl)⟩

private theorem degree_completeBouquetDetachment {n : ℕ} (u : Fin n) :
    (completeBouquetDetachment n).degree u = n - 1 := by
  let G := completeBouquetDetachment n
  have hL : G.Loopless := loopless_completeBouquetDetachment n
  have hloop : G.loopSet u = ∅ := by
    ext e; simp only [Set.mem_empty_iff_false, iff_false, mem_loopSet]; exact G.not_isLoopAt e u
  rw [G.degree_eq_ncard_add_ncard (Set.toFinite _), hloop, Set.ncard_empty, add_zero]
  have hcard_inc : (G.incidenceSet u).ncard = ({v : Fin n | v ≠ u} : Set (Fin n)).ncard := by
    symm
    refine Set.ncard_congr (s := {v : Fin n | v ≠ u}) (t := G.incidenceSet u)
      (fun v (hv : v ≠ u) ↦ ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr hv.symm⟩)
      (fun v _ ↦ ⟨v, rfl⟩)
      (fun _ _ hv₁ _ heq ↦ by
        rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨_, rfl⟩ | ⟨_, hv₁u⟩
        · rfl
        · exact (hv₁ hv₁u).elim)
      (fun e ⟨v, hv⟩ ↦ ⟨v, fun hvu ↦ e.property (by
        change e.val = s(u, v) at hv; rw [hv, hvu]; exact Sym2.mk_isDiag_iff.mpr rfl),
        Subtype.ext (Eq.symm hv)⟩)
  have hcompl : ({v : Fin n | v ≠ u} : Set (Fin n)) = (Set.univ : Set (Fin n)) \ {u} := by
    ext v; simp
  rw [hcard_inc, hcompl, Set.ncard_sdiff (Set.subset_univ {u}) (Set.toFinite _),
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin, Set.ncard_singleton]

private theorem ncard_nonDiag_sym2_fin (n : ℕ) :
    (Set.univ : Set {s : Sym2 (Fin n) // ¬ s.IsDiag}).ncard = n.choose 2 := by
  rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  have heq : Fintype.card {s : Sym2 (Fin n) // ¬ s.IsDiag} =
      Fintype.card (⊤ : SimpleGraph (Fin n)).edgeSet :=
    Fintype.card_congr ⟨fun e ↦ ⟨e.val, by simp [e.property]⟩,
      fun e ↦ ⟨e.val, by simpa using e.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [heq, ← SimpleGraph.edgeFinset_card, SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_fin]

/-- Concrete detachment witness under standard Lean axioms (`η () = n ≥ 2`): the monochrome
bouquet on `()` with `n.choose 2` loops indexed by non-diagonal unordered pairs of `Fin n` admits
an explicit loopless balanced `n`-detachment onto `Fin n` isomorphic to the complete graph
`K_n`. -/
theorem exists_isBalancedDetachment_bouquet_complete {γ : Type u} {n : ℕ} (hn : 2 ≤ n) (c₀ : γ) :
    ∃ G : Graph (Fin n) {s : Sym2 (Fin n) // ¬ s.IsDiag},
      V(G) = Set.univ ∧
      G.IsBalancedDetachment
        (Graph.bouquet () (Set.univ : Set {s : Sym2 (Fin n) // ¬ s.IsDiag}))
        (fun _ ↦ c₀) (fun _ ↦ ()) (fun _ ↦ n) := by
  let β₀ := {s : Sym2 (Fin n) // ¬ s.IsDiag}
  let G := completeBouquetDetachment n
  let G' : Graph Unit β₀ := Graph.bouquet () Set.univ
  have hn_pos : 0 < n := by omega
  have hloop_G' : G'.loopSet () = Set.univ := by ext e; simp [G']
  refine ⟨G, rfl, ⟨⟨fun _ _ ↦ by simp, rfl, fun _ _ _ _ ↦ by simp⟩,
    loopless_completeBouquetDetachment n, ?_, ?_, ?_, fun w _ z _ hwz ↦
      (hwz (Subsingleton.elim w z)).elim⟩⟩
  · intro w _; cases Subsingleton.elim w ()
    have hfib : V(G) ∩ (fun _ : Fin n ↦ ()) ⁻¹' {()} = Set.univ :=
      Set.ext fun _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ ⟨trivial, rfl⟩⟩
    rw [hfib, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    exact ⟨Set.toFinite _, rfl⟩
  · intro w _ u _ _ k; cases Subsingleton.elim w ()
    by_cases hk : c₀ = k
    · subst hk
      rw [G.edgeColorSubgraph_const_self c₀, G'.edgeColorSubgraph_const_self c₀,
        degree_completeBouquetDetachment u, Graph.degree_bouquet () (Set.toFinite _),
        ncard_nonDiag_sym2_fin n,
        show 2 * n.choose 2 = (n - 1) * n by
          rw [Nat.choose_two_right, mul_comm 2,
            Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd, mul_comm]]
      exact (approxDiv_iff_eq_of_mul hn_pos).mpr rfl
    · rw [G.edgeColorSubgraph_const_of_ne hk, G'.edgeColorSubgraph_const_of_ne hk,
        Graph.degree_noEdge, Graph.degree_noEdge]
      exact (approxDiv_zero_left hn_pos).mpr rfl
  · intro w _ _ u _ u' _ _ _ hne; cases Subsingleton.elim w ()
    have hlink_set : G.linkEdgeSet u u' = {(⟨s(u, u'), Sym2.mk_isDiag_iff.not.mpr hne⟩ : β₀)} := by
      ext e; simp only [mem_linkEdgeSet_iff, Set.mem_singleton_iff]
      exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
    have hmul : G.edgeMultiplicity u u' = 1 := by
      rw [G.edgeMultiplicity_def, hlink_set, Set.ncard_singleton]
    rw [hmul, hloop_G', ncard_nonDiag_sym2_fin n]
    exact (approxDiv_iff_eq_of_dvd (Nat.choose_pos hn) (dvd_refl _)).mpr
      (Nat.div_self (Nat.choose_pos hn)).symm

/-- Hypothesis-sharpness witness under standard Lean axioms: the loop-freeness condition
`η w = 1 → G'.loopSet w = ∅` in `Graph.bahmanianRodger_detachment` cannot be omitted, as a
single-loop bouquet `Graph.bouquet () {()}` admits no loopless balanced detachment with
`η () = 1`. -/
theorem not_exists_isBalancedDetachment_bouquet_eta_one {α : Type u} {γ : Type v}
    (c : Unit → γ) (φ : α → Unit) :
    ¬ ∃ G : Graph α Unit,
      G.IsBalancedDetachment (Graph.bouquet () ({()} : Set Unit)) c φ (fun _ ↦ 1) := by
  rintro ⟨G, hbal⟩
  have hL : G.Loopless := hbal.loopless
  have heG : () ∈ E(G) := by rw [hbal.isDetachmentOf.edgeSet_eq]; simp
  obtain ⟨u, v, huv⟩ := G.exists_isLink_of_mem_edgeSet heG
  have hfib_eq : V(G) ∩ φ ⁻¹' {()} = {u} := eq_singleton_of_ncard_eq_one_mem
    (hbal.fiber_ncard (by simp)) ⟨huv.left_mem, Subsingleton.elim (φ u) ()⟩
  have hvu : v = u := Set.mem_singleton_iff.mp
    (hfib_eq ▸ ⟨huv.right_mem, Subsingleton.elim (φ v) ()⟩)
  exact G.not_isLoopAt () u (hvu ▸ huv)

end Graph
