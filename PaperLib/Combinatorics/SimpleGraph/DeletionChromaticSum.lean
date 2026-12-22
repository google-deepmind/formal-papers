/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.CycleMatroid
public import PaperLib.Combinatorics.Matroid.TuttePolynomial
public import PaperLib.Combinatorics.MatroidHodge.LogConcave
import Mathlib.Data.Finset.Powerset
import TauCeti.Combinatorics.Graph.Connectivity.Isomorphism
import TauCeti.Combinatorics.Graph.Isomorphism.Subgraph

/-!
# Multigraph Chromatic Polynomials and Deletion-Chromatic Sums

This module develops the subset-expansion chromatic polynomial `Graph.chromaticPolynomial` on
multigraphs `G : Graph α β` (allowing loops and parallel edges), connects it to the characteristic
and Tutte polynomials of `G.cycleMatroid`, proves isomorphism invariance, universal
deletion--contraction, and the Birkhoff--Whitney coloring-count evaluation, and formulates the
`d`-edge deletion-chromatic sums `Graph.deletionChromaticSum` and their log-concavity conjecture
under standard Lean axioms.

## Main declarations

* `Graph.IsMonochromaticOn`, `Graph.monochromaticOnEquiv`, `Graph.natCard_isMonochromaticOn`,
  `Graph.IsProperColoring`, `Graph.not_isProperColoring_of_isLoopAt`: monochromatic edge-subset
  colorings, component factorization, and proper multigraph vertex colorings.
* `Graph.chromaticPolynomial`, `Graph.chromaticPolynomial_eq_X_pow_mul_charPoly`,
  `Graph.chromaticPolynomial_eq_tuttePoly_eval`, `Graph.Iso.chromaticPolynomial_eq`,
  `Graph.IsLoopAt.chromaticPolynomial_eq_zero`, `Graph.chromaticPolynomial_delete_sub_contract`,
  `Graph.IsBridge.chromaticPolynomial_deleteEdges_eq_X_mul_contractEdges`,
  `Graph.eval_natCard_chromaticPolynomial`: chromatic polynomial, matroid/Tutte specializations,
  deletion--contraction, and proper-coloring evaluation.
* `Graph.deletionChromaticSum`, `Graph.deletionChromaticSum_eq_finsum_choose`,
  `Graph.deletionChromaticAltSeq`, `Graph.DeletionChromaticSumLogConcaveFor`,
  `Graph.DeletionChromaticSumLogConcaveConjecture`: deletion-chromatic sums, binomial subset-weight
  expansion, and coefficient log-concavity conjecture with boundary cases and digon witness.

## References

* Himadri Shekhar Chakraborty, Tsuyoshi Miezaki, Chong Zheng, *Weighted Tutte-Grothendieck
  polynomials of graphs*, arXiv:2203.14366 (2023) (source licensed under CC BY 4.0).
-/

public section
open Set Matroid
open scoped Graph Matroid Set.Notation
universe u v u' v' w

namespace Graph

/-! ### 1. Monochromatic Edge Subsets and Proper Vertex Colorings -/
section Colorings
variable {α : Type u} {β : Type v} {C : Type w} {G : Graph α β}

/-- A coloring `c : V(G) → C` is monochromatic on `A` if every `A`-link gets equal colors. -/
def IsMonochromaticOn (G : Graph α β) (A : Set β) (c : V(G) → C) : Prop :=
  ∀ ⦃e : β⦄ ⦃x y : V(G)⦄, e ∈ A → G.IsLink e x.val y.val → c x = c y

/-- Definitional unfolding of `Graph.IsMonochromaticOn`. -/
theorem isMonochromaticOn_def (G : Graph α β) (A : Set β) (c : V(G) → C) :
    G.IsMonochromaticOn A c = ∀ ⦃e : β⦄ ⦃x y : V(G)⦄, e ∈ A → G.IsLink e x.val y.val →
        c x = c y := by
  rw [IsMonochromaticOn]

/-- Pointwise link characterization of `Graph.IsMonochromaticOn`. -/
@[simp, grind =] theorem isMonochromaticOn_iff {A : Set β} {c : V(G) → C} :
    G.IsMonochromaticOn A c ↔
        ∀ ⦃e : β⦄ ⦃x y : V(G)⦄, e ∈ A → G.IsLink e x.val y.val → c x = c y := by
  rw [IsMonochromaticOn]

/-- Every vertex coloring is monochromatic on the empty edge set. -/
theorem isMonochromaticOn_empty (G : Graph α β) (c : V(G) → C) : G.IsMonochromaticOn ∅ c :=
  fun _ _ _ he _ ↦ False.elim he

/-- Antitonicity of `Graph.IsMonochromaticOn` in the edge subset. -/
theorem IsMonochromaticOn.anti {A B : Set β} {c : V(G) → C} (hAB : A ⊆ B)
    (hc : G.IsMonochromaticOn B c) : G.IsMonochromaticOn A c :=
  fun _ _ _ he hxy ↦ hc (hAB he) hxy

/-- `G.IsMonochromaticOn A c` iff `c` is constant along reachability in `G.restrict A`. -/
theorem isMonochromaticOn_iff_forall_reachable_restrict {A : Set β} {c : V(G) → C} :
    G.IsMonochromaticOn A c ↔ ∀ ⦃x y : V(G)⦄, (G.restrict A).Reachable x.val y.val → c x = c y := by
  refine ⟨fun hc x y hr ↦ ?_, fun h e x y he hxy ↦ h (IsLink.reachable (e := e) ⟨he, hxy⟩)⟩
  obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp hr; clear hr
  have hwalk : ∀ {u v : α} (w : (G.restrict A).Walk u v) (hu : u ∈ V(G)) (hv : v ∈ V(G)),
      c ⟨u, hu⟩ = c ⟨v, hv⟩ := fun w ↦ by
    induction w with
    | nil => intro _ _; rfl
    | cons _ he _ ih => intro _ hv; exact (hc he.1 he.2).trans (ih he.2.right_mem hv)
  exact hwalk p x.property y.property

/-- Colorings monochromatic on `A` correspond to `(G.restrict A).ConnectedComponent → C`. -/
noncomputable def monochromaticOnEquiv (G : Graph α β) (A : Set β) (C : Type w) :
    {c : V(G) → C // G.IsMonochromaticOn A c} ≃ ((G.restrict A).ConnectedComponent → C) where
  toFun c K := SimpleGraph.ConnectedComponent.lift
    (fun z : V(G.restrict A) ↦ c.val ⟨z.val, (G.vertexSet_restrict A).subset z.property⟩)
    (fun z w p _ ↦ isMonochromaticOn_iff_forall_reachable_restrict.mp c.property
      (toSimpleGraph_reachable_iff.mp p.reachable)) K.toSimple
  invFun f := ⟨fun x ↦ f ((G.restrict A).connectedComponentOf x.val
      ((G.vertexSet_restrict A).symm.subset x.property)),
    fun e x y he hxy ↦ congrArg f (((G.restrict A).connectedComponentOf_eq_connectedComponentOf_iff
      _ _).mpr (IsLink.reachable (e := e) ⟨he, hxy⟩))⟩
  left_inv c := Subtype.ext <| funext fun x ↦ by
    simp [ConnectedComponent.toSimple_connectedComponentOf]
  right_inv f := funext fun K ↦ by
    obtain ⟨S, rfl⟩ := (G.restrict A).connectedComponentEquiv.symm.surjective K
    refine S.ind fun z ↦ ?_
    simp only [connectedComponentEquiv_symm_apply, ConnectedComponent.toSimple_ofSimple,
      SimpleGraph.ConnectedComponent.lift_mk]
    exact congrArg f ((G.restrict A).connectedComponentEquiv.injective (by simp))

/-- Applying `(G.monochromaticOnEquiv A C).symm` evaluates `f` on the component of `x`. -/
@[simp] theorem monochromaticOnEquiv_symm_apply_coe (G : Graph α β) (A : Set β)
    (f : (G.restrict A).ConnectedComponent → C) (x : V(G)) :
    ((G.monochromaticOnEquiv A C).symm f : V(G) → C) x =
      f ((G.restrict A).connectedComponentOf x.val
          ((G.vertexSet_restrict A).symm.subset x.property)) := by
  rw [monochromaticOnEquiv]; rfl

/-- For finite `V(G)` and `C`, `A`-monochromatic colorings have cardinality `|C| ^ c(G ↾ A)`. -/
theorem natCard_isMonochromaticOn (G : Graph α β) (A : Set β) (C : Type w) [Finite V(G)]
    [Finite C] : Nat.card {c : V(G) → C // G.IsMonochromaticOn A c} =
      (Nat.card C) ^ (G.restrict A).componentCount := by
  classical
  have : Finite V(G.restrict A) := by rw [vertexSet_restrict]; infer_instance
  let _ : Fintype (G.restrict A).ConnectedComponent := Fintype.ofFinite _
  let _ : Fintype C := Fintype.ofFinite C
  rw [Nat.card_congr (G.monochromaticOnEquiv A C), Nat.card_eq_fintype_card, Fintype.card_fun,
    ← Nat.card_eq_fintype_card (α := C),
    ← Nat.card_eq_fintype_card (α := (G.restrict A).ConnectedComponent), ← componentCount_def]

/-- A proper vertex coloring of `G` assigns distinct colors to the endpoints of every link. -/
def IsProperColoring (G : Graph α β) (c : V(G) → C) : Prop :=
  ∀ ⦃e : β⦄ ⦃x y : V(G)⦄, G.IsLink e x.val y.val → c x ≠ c y

/-- Definitional unfolding of `Graph.IsProperColoring`. -/
theorem isProperColoring_def (G : Graph α β) (c : V(G) → C) : G.IsProperColoring c =
    ∀ ⦃e : β⦄ ⦃x y : V(G)⦄, G.IsLink e x.val y.val → c x ≠ c y := by rw [IsProperColoring]

/-- Pointwise link characterization of `Graph.IsProperColoring`. -/
@[simp, grind =] theorem isProperColoring_iff {c : V(G) → C} : G.IsProperColoring c ↔
    ∀ ⦃e : β⦄ ⦃x y : V(G)⦄, G.IsLink e x.val y.val → c x ≠ c y := by rw [IsProperColoring]

/-- Every vertex coloring of `Graph.noEdge s β` is proper. -/
theorem isProperColoring_noEdge (s : Set α) (c : V(Graph.noEdge s β) → C) :
    (Graph.noEdge s β).IsProperColoring c := fun _ _ _ h ↦ False.elim h

/-- A multigraph containing a loop admits no proper vertex coloring. -/
theorem not_isProperColoring_of_isLoopAt {c : V(G) → C} {e : β} {x : α} (h : G.IsLoopAt e x) :
    ¬ G.IsProperColoring c :=
  fun hc ↦ hc (x := ⟨x, h.vertex_mem⟩) (y := ⟨x, h.vertex_mem⟩) (isLink_self_iff.mpr h) rfl

end Colorings

/-! ### 2. Multigraph Chromatic Polynomial, Cycle-Matroid Bridge, and Deletion--Contraction -/
section ChromaticPolynomial
variable {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'} {G : Graph α β} {H : Graph α' β'}

/-- Subset-expansion chromatic polynomial `χ_G(X) = ∑_{A ⊆ E(G)} (-1)^{|A|} X^{c(G ↾ A)}`. -/
noncomputable def chromaticPolynomial (G : Graph α β) : Polynomial ℤ :=
  ∑ᶠ A : {A : Set β // A ⊆ E(G)},
    (-1 : Polynomial ℤ) ^ (A : Set β).ncard *
      Polynomial.X ^ (G.restrict (A : Set β)).componentCount

/-- Definitional unfolding of `Graph.chromaticPolynomial`. -/
theorem chromaticPolynomial_def (G : Graph α β) : G.chromaticPolynomial =
    ∑ᶠ A : {A : Set β // A ⊆ E(G)},
    (-1 : Polynomial ℤ) ^ (A : Set β).ncard *
      Polynomial.X ^ (G.restrict (A : Set β)).componentCount := by rw [chromaticPolynomial]

private theorem chromaticPolynomial_eq_finsum_powerset (G : Graph α β) : G.chromaticPolynomial =
    ∑ᶠ A ∈ 𝒫 E(G), (-1 : Polynomial ℤ) ^ A.ncard * Polynomial.X ^ (G.restrict A).componentCount :=
  G.chromaticPolynomial_def.trans <| finsum_subtype_eq_finsum_cond
    (f := fun A ↦ (-1 : Polynomial ℤ) ^ A.ncard * Polynomial.X ^ (G.restrict A).componentCount) _

/-- If `A ⊆ E(G)`, `G.cycleMatroid.rk A + (G.restrict A).componentCount = V(G).ncard`. -/
theorem cycleMatroid_rk_add_componentCount_restrict [Finite V(G)] {A : Set β} (hA : A ⊆ E(G)) :
    G.cycleMatroid.rk A + (G.restrict A).componentCount = V(G).ncard := by
  have : Finite V(G.restrict A) := by rw [vertexSet_restrict]; infer_instance
  have h := (G.restrict A).cycleMatroid_rank_add_componentCount
  rwa [vertexSet_restrict, G.cycleMatroid_restrict hA, ← rk_ground, restrict_ground_eq,
    G.cycleMatroid.restrict_rk_eq Subset.rfl] at h

/-- If `A ⊆ E(G)`, `(G.restrict A).componentCount = G.componentCount + G.cycleMatroid.corank A`. -/
theorem componentCount_restrict_eq_add_cycleMatroid_corank [Finite V(G)] {A : Set β}
    (hA : A ⊆ E(G)) :
    (G.restrict A).componentCount = G.componentCount + G.cycleMatroid.corank A := by
  have := G.cycleMatroid_rk_add_componentCount_restrict hA
  have := G.cycleMatroid_rank_add_componentCount; have := G.cycleMatroid.rk_add_corank A; omega

/-- When `V(G)` is finite,
`G.chromaticPolynomial = X ^ G.componentCount * G.cycleMatroid.charPoly`. -/
theorem chromaticPolynomial_eq_X_pow_mul_charPoly [Finite V(G)] :
    G.chromaticPolynomial = Polynomial.X ^ G.componentCount * G.cycleMatroid.charPoly := by
  have hchar : G.cycleMatroid.charPoly =
      ∑ᶠ A ∈ 𝒫 E(G), (-1 : Polynomial ℤ) ^ A.ncard * Polynomial.X ^ G.cycleMatroid.corank A := by
    rw [G.cycleMatroid.charPoly_def, ← G.cycleMatroid_ground]
    exact finsum_subtype_eq_finsum_cond
      (f := fun A ↦ (-1 : Polynomial ℤ) ^ A.ncard * Polynomial.X ^ G.cycleMatroid.corank A) _
  rw [chromaticPolynomial_eq_finsum_powerset, hchar, mul_finsum_mem]
  exact finsum_mem_congr rfl fun A hA ↦ by
    rw [G.componentCount_restrict_eq_add_cycleMatroid_corank hA, pow_add]; ring

/-- Tutte specialization: `χ_G(X) = (-1)^{r(M(G))} X^{c(G)} T_{M(G)}(1 - X, 0)`. -/
theorem chromaticPolynomial_eq_tuttePoly_eval [Finite V(G)] [Finite E(G)] :
    G.chromaticPolynomial =
      (-1 : Polynomial ℤ) ^ G.cycleMatroid.rank * Polynomial.X ^ G.componentCount *
      MvPolynomial.aeval ![1 - Polynomial.X, 0] G.cycleMatroid.tuttePoly := by
  rw [G.chromaticPolynomial_eq_X_pow_mul_charPoly, G.cycleMatroid.charPoly_eq_aeval_tuttePoly]; ring

/-- A multigraph with empty edge set has chromatic polynomial `X ^ V(G).ncard`. -/
theorem chromaticPolynomial_of_edgeSet_eq_empty (hE : E(G) = ∅) :
    G.chromaticPolynomial = Polynomial.X ^ V(G).ncard := by
  have hres : G.restrict (∅ : Set β) = Graph.noEdge V(G) β := by ext <;> simp
  rw [chromaticPolynomial_eq_finsum_powerset, hE, powerset_empty, finsum_mem_singleton, ncard_empty,
    pow_zero, one_mul, hres, componentCount_noEdge]

/-- The chromatic polynomial of `Graph.noEdge s β` is `X ^ s.ncard`. -/
@[simp] theorem chromaticPolynomial_noEdge (s : Set α) :
    (Graph.noEdge s β).chromaticPolynomial = Polynomial.X ^ s.ncard := by
  simpa using (Graph.noEdge s β).chromaticPolynomial_of_edgeSet_eq_empty (edgeSet_noEdge s β)

/-- Isomorphic multigraphs have identical chromatic polynomials. -/
theorem Iso.chromaticPolynomial_eq (φ : G.Iso H) : G.chromaticPolynomial =
    H.chromaticPolynomial := by
  have hbij : BijOn φ.mapEdgeSet (𝒫 E(G)) (𝒫 E(H)) :=
    ⟨fun _ _ ↦ φ.mapEdgeSet_subset_edgeSet _, fun _ hA _ hB h ↦ by
        rw [← φ.symm_mapEdgeSet_mapEdgeSet hA, h, φ.symm_mapEdgeSet_mapEdgeSet hB],
      fun B hB ↦ ⟨φ.symm.mapEdgeSet B, φ.symm.mapEdgeSet_subset_edgeSet B, by
        have h := φ.symm.symm_mapEdgeSet_mapEdgeSet hB; rwa [φ.symm_symm] at h⟩⟩
  rw [chromaticPolynomial_eq_finsum_powerset, chromaticPolynomial_eq_finsum_powerset]
  exact finsum_mem_eq_of_bijOn φ.mapEdgeSet hbij fun A hA ↦ by
    have hcomp := (φ.subgraphIso ⟨G.restrict A, G.restrict_le⟩).componentCount_eq
    rw [φ.mapSubgraph_restrict_self A] at hcomp
    rw [φ.ncard_mapEdgeSet hA, hcomp]

private theorem contractEdges_reachable_iff (G : Graph α β) (C : Set β) {x y : α} (hx : x ∈ V(G)) :
    (G.contractEdges C).Reachable (G.contractProj C x) (G.contractProj C y) ↔ G.Reachable x y := by
  refine ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩
  · obtain ⟨-, ⟨q⟩⟩ := reachable_def.mp hr; clear hr
    have hlift : ∀ {u v} (w : (G.contractEdges C).Walk u v) {a b : α},
        a ∈ V(G) → G.contractProj C a = u → G.contractProj C b = v → G.Reachable a b := by
      intro u v w; induction w with
      | nil => intro a b ha hau hbv; exact ((G.contractProj_eq_iff_reachable_restrict ha).mp
          (hau.trans hbv.symm)).mono restrict_le
      | cons e he _ ih =>
        intro a b ha hau hbv
        obtain ⟨x₁, y₁, hx₁y₁, _, hx₁u, hy₁m⟩ := (G.contractEdges_isLink C e _ _).mp he
        exact (((G.contractProj_eq_iff_reachable_restrict ha).mp (hau.trans hx₁u.symm)).mono
          restrict_le).trans (hx₁y₁.reachable.trans (ih hx₁y₁.right_mem hy₁m hbv))
    exact hlift q hx rfl rfl
  · obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp hr; clear hr
    induction p with
    | nil => exact Reachable.refl (by simp [mem_image_of_mem _ hx])
    | @cons a b _ e he _ ih =>
      by_cases heC : e ∈ C
      · rw [(G.contractProj_eq_iff_reachable_restrict he.left_mem).mpr
          (IsLink.reachable (e := e) ⟨heC, he⟩)]; exact ih he.right_mem
      · exact (IsLink.reachable (e := e)
          ((G.contractEdges_isLink C e _ _).mpr ⟨a, b, he, heC, rfl, rfl⟩)).trans (ih he.right_mem)

/-- Contracting any edge subset `C` preserves the number of connected components of `G`. -/
theorem componentCount_contractEdges (G : Graph α β) (C : Set β) :
    (G.contractEdges C).componentCount = G.componentCount := by
  let f : G.toSimpleGraph.ConnectedComponent →
      (G.contractEdges C).toSimpleGraph.ConnectedComponent := SimpleGraph.ConnectedComponent.lift
    (fun z : V(G) ↦ (G.contractEdges C).toSimpleGraph.connectedComponentMk
      ⟨G.contractProj C z.val, by simp [mem_image_of_mem _ z.property]⟩)
    (fun z w p _ ↦ toSimpleGraph_connectedComponentMk_eq_iff.mpr
      ((G.contractEdges_reachable_iff C z.property).mpr
          (toSimpleGraph_reachable_iff.mp p.reachable)))
  have hbij : Function.Bijective f :=
    ⟨fun c₁ c₂ ↦ SimpleGraph.ConnectedComponent.ind₂ (fun z w h ↦
        toSimpleGraph_connectedComponentMk_eq_iff.mpr
            ((G.contractEdges_reachable_iff C z.property).mp
          (toSimpleGraph_connectedComponentMk_eq_iff.mp h))) c₁ c₂,
      fun d ↦ d.ind fun u ↦ by
        obtain ⟨x, hx, hxu⟩ : ∃ x ∈ V(G), G.contractProj C x = u.val := by simpa using u.property
        have hsub : (⟨G.contractProj C x, by simp [mem_image_of_mem _ hx]⟩ :
            V(G.contractEdges C)) = u := Subtype.ext hxu
        exact ⟨G.toSimpleGraph.connectedComponentMk ⟨x, hx⟩,
          by simpa [f] using congrArg (G.contractEdges C).toSimpleGraph.connectedComponentMk hsub⟩⟩
  rw [componentCount_eq_natCard_toSimpleGraph, componentCount_eq_natCard_toSimpleGraph]
  exact (Nat.card_congr (Equiv.ofBijective f hbij)).symm

private theorem finite_minor_verts [Finite V(G)] (S : Set β) :
    Finite V(G.deleteEdges S) ∧ Finite V(G.contractEdges S) :=
  ⟨by rw [vertexSet_deleteEdges]; infer_instance, ((Set.toFinite V(G)).image (G.contractProj S)
    |>.subset (by rw [vertexSet_contractEdges])).to_subtype⟩

private theorem finite_minor_edges [Finite E(G)] (S : Set β) :
    Finite E(G.deleteEdges S) ∧ Finite E(G.contractEdges S) :=
  ⟨((Set.toFinite E(G)).subset (by rw [edgeSet_deleteEdges]; exact sdiff_subset)).to_subtype,
    ((Set.toFinite E(G)).subset (by rw [edgeSet_contractEdges]; exact sdiff_subset)).to_subtype⟩

/-- If a finite multigraph `G` contains a loop, its chromatic polynomial vanishes. -/
theorem IsLoopAt.chromaticPolynomial_eq_zero [Finite V(G)] [Finite E(G)] {e : β} {x : α}
    (h : G.IsLoopAt e x) : G.chromaticPolynomial = 0 := by
  have hl : G.cycleMatroid.IsLoop e := G.cycleMatroid_isLoop_iff_exists_isLoopAt.mpr ⟨x, h⟩
  rw [G.chromaticPolynomial_eq_X_pow_mul_charPoly, hl.charPoly_eq_zero, mul_zero]

/-- For a bridge `e` of `G` with `V(G)` finite,
`(G.deleteEdges {e}).chromaticPolynomial = X * (G.contractEdges {e}).chromaticPolynomial`. -/
theorem IsBridge.chromaticPolynomial_deleteEdges_eq_X_mul_contractEdges [Finite V(G)] {e : β}
    (he : G.IsBridge e) :
    (G.deleteEdges {e}).chromaticPolynomial =
      Polynomial.X * (G.contractEdges {e}).chromaticPolynomial := by
  obtain ⟨_, _⟩ := G.finite_minor_verts {e}
  have hc : G.cycleMatroid.IsColoop e := G.cycleMatroid_isColoop_iff.mpr he
  rw [(G.deleteEdges {e}).chromaticPolynomial_eq_X_pow_mul_charPoly,
    (G.contractEdges {e}).chromaticPolynomial_eq_X_pow_mul_charPoly, he.componentCount_deleteEdges,
    G.componentCount_contractEdges, cycleMatroid_deleteEdges, cycleMatroid_contractEdges,
    contract_eq_delete_of_subset_coloops (singleton_subset_iff.mpr hc), pow_succ]; ring

/-- Universal deletion--contraction recurrence for `Graph.chromaticPolynomial`: for every edge
`e ∈ E(G)` (including loops and bridges),
`G.chromaticPolynomial =
  (G.deleteEdges {e}).chromaticPolynomial - (G.contractEdges {e}).chromaticPolynomial`. -/
theorem chromaticPolynomial_delete_sub_contract [Finite V(G)] [Finite E(G)] {e : β} (he : e ∈ E(G))
    :
    G.chromaticPolynomial =
      (G.deleteEdges {e}).chromaticPolynomial - (G.contractEdges {e}).chromaticPolynomial := by
  obtain ⟨_, _⟩ := G.finite_minor_verts {e}; obtain ⟨_, _⟩ := G.finite_minor_edges {e}
  by_cases hl : G.cycleMatroid.IsLoop e
  · obtain ⟨x, hx⟩ := G.cycleMatroid_isLoop_iff_exists_isLoopAt.mp hl
    rw [hx.chromaticPolynomial_eq_zero,
      (G.deleteEdges {e}).chromaticPolynomial_eq_X_pow_mul_charPoly,
      (G.contractEdges {e}).chromaticPolynomial_eq_X_pow_mul_charPoly,
      componentCount_deleteEdges_of_not_isBridge hx.not_isBridge, G.componentCount_contractEdges,
      cycleMatroid_deleteEdges, cycleMatroid_contractEdges,
      contract_eq_delete_of_subset_loops (singleton_subset_iff.mpr hl), sub_self]
  · by_cases hc : G.cycleMatroid.IsColoop e
    · have hb : G.IsBridge e := G.cycleMatroid_isColoop_iff.mp hc
      rw [hb.chromaticPolynomial_deleteEdges_eq_X_mul_contractEdges,
        G.chromaticPolynomial_eq_X_pow_mul_charPoly, hc.charPoly_eq,
        (G.contractEdges {e}).chromaticPolynomial_eq_X_pow_mul_charPoly,
        G.componentCount_contractEdges, cycleMatroid_contractEdges]; ring
    · have hnb : ¬ G.IsBridge e := fun hb ↦ hc (G.cycleMatroid_isColoop_iff.mpr hb)
      have heM : e ∈ G.cycleMatroid.E := G.cycleMatroid_ground.symm.subset he
      rw [G.chromaticPolynomial_eq_X_pow_mul_charPoly,
        G.cycleMatroid.charPoly_eq_sub_of_not_isLoop_of_not_isColoop heM hl hc,
        (G.deleteEdges {e}).chromaticPolynomial_eq_X_pow_mul_charPoly,
        (G.contractEdges {e}).chromaticPolynomial_eq_X_pow_mul_charPoly,
        componentCount_deleteEdges_of_not_isBridge hnb, G.componentCount_contractEdges,
        cycleMatroid_deleteEdges, cycleMatroid_contractEdges]; ring

/-! ### 3. Birkhoff--Whitney Coloring-Count Evaluation -/

private theorem finsum_mem_eq_sum_toFinset_ite {γ M : Type*} [AddCommMonoid M] {U S : Set γ}
    (hU : U.Finite) (hSU : S ⊆ U) (P : γ → Prop) [DecidablePred P]
    (hiff : ∀ x ∈ U, x ∈ S ↔ P x) (f : γ → M) :
    (∑ᶠ x ∈ S, f x) = ∑ x ∈ hU.toFinset, if P x then f x else 0 := by
  rw [← finsum_mem_eq_finite_toFinset_sum (fun x ↦ if P x then f x else 0) hU,
    ← finsum_mem_add_sdiff hSU hU]
  have hz : (∑ᶠ x ∈ U \ S, if P x then f x else 0) = 0 := finsum_mem_eq_zero_of_forall_eq_zero
    fun x hx ↦ ite_eq_right fun hp ↦ hx.2 ((hiff x hx.1).mpr hp)
  have h1 : (∑ᶠ x ∈ S, f x) = ∑ᶠ x ∈ S, if P x then f x else 0 :=
    finsum_mem_congr rfl fun x hx ↦ (ite_eq_left ((hiff x (hSU hx)).mp hx)).symm
  rw [h1, hz, add_zero]

private theorem finsum_powerset_neg_one_pow {γ : Type*} {B : Set γ} (hB : B.Finite) :
    (∑ᶠ A ∈ 𝒫 B, (-1 : ℤ) ^ A.ncard) = if B = ∅ then 1 else 0 := by
  classical
  by_cases hBe : B = ∅
  · subst hBe; rw [ite_eq_left rfl, powerset_empty, finsum_mem_singleton, ncard_empty, pow_zero]
  · rw [ite_eq_right hBe]; obtain ⟨b, hb⟩ := ne_empty_iff_nonempty.mp hBe
    have h1 : ∀ A ∈ 𝒫 (B \ {b}),
        (-1 : ℤ) ^ (insert b A).ncard = (-1 : ℤ) * (-1 : ℤ) ^ A.ncard := fun A hA ↦ by
      rw [ncard_insert_of_notMem (fun h ↦ (hA h).2 rfl) (hB.sdiff.subset hA), pow_succ']
    rw [finsum_mem_powerset_sdiff_elem hB hb, finsum_mem_congr rfl h1, ← mul_finsum_mem,
      neg_one_mul, add_neg_cancel]

/-- **Birkhoff--Whitney Coloring-Count Theorem**: evaluating `G.chromaticPolynomial` at
`(Nat.card C : ℤ)` counts proper vertex colorings `V(G) → C`. -/
theorem eval_natCard_chromaticPolynomial [Finite V(G)] [Finite E(G)] (C : Type w) [Finite C] :
    Polynomial.eval (Nat.card C : ℤ) G.chromaticPolynomial =
      (Nat.card {c : V(G) → C // G.IsProperColoring c} : ℤ) := by
  classical
  let _ : Fintype V(G) := Fintype.ofFinite V(G); let _ : Fintype C := Fintype.ofFinite C
  have hEfin : E(G).Finite := Set.toFinite E(G)
  have hsub_card : ∀ P : (V(G) → C) → Prop,
      (Nat.card {c : V(G) → C // P c} : ℤ) = ∑ c : V(G) → C, if P c then 1 else 0 := fun P ↦ by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun c _ ↦ by split_ifs <;> simp
  rw [chromaticPolynomial_eq_finsum_powerset, finsum_mem_eq_finite_toFinset_sum _ hEfin.powerset,
    ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_X, ← Int.natCast_pow,
    ← G.natCard_isMonochromaticOn _ C, hsub_card, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ ↦ ?_
  let B : Set β := {e ∈ E(G) | ∀ ⦃x y : V(G)⦄, G.IsLink e x.val y.val → c x = c y}
  have hBE : B ⊆ E(G) := fun _ h ↦ h.1
  have hsumB : (∑ A ∈ hEfin.powerset.toFinset,
      (-1 : ℤ) ^ A.ncard * if G.IsMonochromaticOn A c then 1 else 0) =
      ∑ᶠ A ∈ 𝒫 B, (-1 : ℤ) ^ A.ncard := by
    rw [finsum_mem_eq_sum_toFinset_ite hEfin.powerset (powerset_mono.mpr hBE)
      (fun A ↦ G.IsMonochromaticOn A c) (fun A hAE ↦
        ⟨fun hAB _ _ _ heA hxy ↦ (hAB heA).2 hxy, fun hc e heA ↦ ⟨hAE heA, fun _ _ h ↦ hc heA h⟩⟩)]
    exact Finset.sum_congr rfl fun A _ ↦ by split_ifs <;> simp
  have hB_empty_iff : B = ∅ ↔ G.IsProperColoring c := by
    rw [eq_empty_iff_forall_notMem]
    refine ⟨fun hB e x y hxy hceq ↦ hB e ⟨hxy.edge_mem, fun u v huv ↦ ?_⟩, fun hc e ⟨heE, hm⟩ ↦ ?_⟩
    · rcases hxy.eq_and_eq_or_eq_and_eq huv with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · rw [← Subtype.ext hx, ← Subtype.ext hy, hceq]
      · rw [← Subtype.ext hy, ← Subtype.ext hx, hceq]
    · obtain ⟨u, v, huv⟩ := G.exists_isLink_of_mem_edgeSet heE
      exact hc (x := ⟨u, huv.left_mem⟩) (y := ⟨v, huv.right_mem⟩) huv (hm huv)
  rw [hsumB, finsum_powerset_neg_one_pow (hEfin.subset hBE)]
  by_cases hpc : G.IsProperColoring c
  · rw [ite_eq_left (hB_empty_iff.mpr hpc), ite_eq_left hpc]
  · rw [ite_eq_right (mt hB_empty_iff.mp hpc), ite_eq_right hpc]

end ChromaticPolynomial

/-! ### 4. Deletion-Chromatic Sums and Coefficient Log-Concavity -/

section DeletionChromaticSums
variable {α : Type u} {β : Type v} {G : Graph α β}

/-- The `d`-edge deletion-chromatic polynomial sum
`S_{G, d}(X) = ∑_{D ⊆ E(G), |D| = d} χ_{G \ D}(X) ∈ ℤ[X]`. -/
noncomputable def deletionChromaticSum (G : Graph α β) (d : ℕ) : Polynomial ℤ :=
  ∑ᶠ D : {D : Set β // D ⊆ E(G) ∧ (D : Set β).ncard = d},
    (G.deleteEdges (D : Set β)).chromaticPolynomial

/-- Definitional unfolding of `Graph.deletionChromaticSum`. -/
theorem deletionChromaticSum_def (G : Graph α β) (d : ℕ) : G.deletionChromaticSum d =
    ∑ᶠ D : {D : Set β // D ⊆ E(G) ∧ (D : Set β).ncard = d},
      (G.deleteEdges (D : Set β)).chromaticPolynomial := by rw [deletionChromaticSum]

private theorem deletionChromaticSum_eq_finsum_mem (G : Graph α β) (d : ℕ) :
    G.deletionChromaticSum d =
      ∑ᶠ D ∈ {D : Set β | D ⊆ E(G) ∧ D.ncard = d}, (G.deleteEdges D).chromaticPolynomial :=
  (G.deletionChromaticSum_def d).trans <| finsum_subtype_eq_finsum_cond
    (f := fun D ↦ (G.deleteEdges D).chromaticPolynomial) _

/-- At `d = 0`, `G.deletionChromaticSum 0` recovers `G.chromaticPolynomial`. -/
@[simp] theorem deletionChromaticSum_zero [Finite E(G)] :
    G.deletionChromaticSum 0 = G.chromaticPolynomial := by
  have hEfin : E(G).Finite := Set.toFinite E(G)
  have hset : {D : Set β | D ⊆ E(G) ∧ D.ncard = 0} = {∅} := by
    ext D; simp only [mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun ⟨hDE, h0⟩ ↦ (ncard_eq_zero (hEfin.subset hDE)).mp h0,
      fun h ↦ h ▸ ⟨empty_subset _, ncard_empty β⟩⟩
  rw [deletionChromaticSum_eq_finsum_mem, hset, finsum_mem_singleton, deleteEdges_empty]

/-- At `d = E(G).ncard`, `G.deletionChromaticSum E(G).ncard = X ^ V(G).ncard`. -/
theorem deletionChromaticSum_ncard_edgeSet [Finite E(G)] :
    G.deletionChromaticSum E(G).ncard = Polynomial.X ^ V(G).ncard := by
  have hEfin : E(G).Finite := Set.toFinite E(G)
  have hset : {D : Set β | D ⊆ E(G) ∧ D.ncard = E(G).ncard} = {E(G)} := by
    ext D; simp only [mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun ⟨hDE, hcard⟩ ↦ eq_of_subset_of_ncard_le hDE (by omega) hEfin,
      fun h ↦ h ▸ ⟨Subset.rfl, rfl⟩⟩
  rw [deletionChromaticSum_eq_finsum_mem, hset, finsum_mem_singleton,
    (G.deleteEdges E(G)).chromaticPolynomial_of_edgeSet_eq_empty (by simp), vertexSet_deleteEdges]

/-- Binomial subset-weight expansion of `Graph.deletionChromaticSum`:
`S_{G, d}(X) = ∑_{A ⊆ E(G)} ((|E(G)| - |A|).choose d) (-1)^{|A|} X^{c(G ↾ A)}`. -/
theorem deletionChromaticSum_eq_finsum_choose [Finite E(G)] (d : ℕ) :
    G.deletionChromaticSum d = ∑ᶠ A : {A : Set β // A ⊆ E(G)},
      (((E(G).ncard - (A : Set β).ncard).choose d : ℕ) : Polynomial ℤ) *
        (-1 : Polynomial ℤ) ^ (A : Set β).ncard *
        Polynomial.X ^ (G.restrict (A : Set β)).componentCount := by
  classical
  have hEfin : E(G).Finite := Set.toFinite E(G)
  let P : Finset (Set β) := hEfin.powerset.toFinset
  let term : Set β → Polynomial ℤ := fun A ↦
    (-1 : Polynomial ℤ) ^ A.ncard * Polynomial.X ^ (G.restrict A).componentCount
  have hdel_res : ∀ {D A : Set β}, A ⊆ E(G) \ D → (G.deleteEdges D).restrict A = G.restrict A :=
    fun hAD ↦ Graph.ext (by simp) fun e x y ↦ by
      simp only [restrict_isLink, deleteEdges_isLink]
      exact ⟨fun ⟨heA, hxy, _⟩ ↦ ⟨heA, hxy⟩, fun ⟨heA, hxy⟩ ↦ ⟨heA, hxy, (hAD heA).2⟩⟩
  have hdel_poly : ∀ D : Set β,
      (G.deleteEdges D).chromaticPolynomial = ∑ A ∈ P, if Disjoint A D then term A else 0 :=
        fun D ↦ by
    rw [chromaticPolynomial_eq_finsum_powerset, edgeSet_deleteEdges,
      finsum_mem_congr rfl (fun A hA ↦ by rw [hdel_res hA]),
      finsum_mem_eq_sum_toFinset_ite hEfin.powerset (powerset_mono.mpr sdiff_subset)
        (fun A ↦ Disjoint A D) (fun A hAE ↦ ⟨fun h ↦ (subset_sdiff.mp h).2,
          fun hd ↦ subset_sdiff.mpr ⟨hAE, hd⟩⟩)]
  have hlhs : G.deletionChromaticSum d = ∑ A ∈ P,
      (∑ D ∈ P, if D.ncard = d ∧ Disjoint A D then (1 : Polynomial ℤ) else 0) * term A := by
    rw [deletionChromaticSum_eq_finsum_mem,
      finsum_mem_eq_sum_toFinset_ite (S := {D : Set β | D ⊆ E(G) ∧ D.ncard = d}) hEfin.powerset
        (fun _ h ↦ h.1) (fun D ↦ D.ncard = d) (fun D hDE ↦ ⟨fun h ↦ h.2, fun hd ↦ ⟨hDE, hd⟩⟩)]
    trans ∑ D ∈ P, ∑ A ∈ P,
        (if D.ncard = d ∧ Disjoint A D then (1 : Polynomial ℤ) else 0) * term A
    · refine Finset.sum_congr rfl fun D _ ↦ ?_
      by_cases hd : D.ncard = d
      · rw [ite_eq_left hd, hdel_poly D]
        exact Finset.sum_congr rfl fun A _ ↦ by by_cases hdisj : Disjoint A D <;> simp [hd, hdisj]
      · rw [ite_eq_right hd]; exact (Finset.sum_eq_zero fun A _ ↦ by simp [hd]).symm
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun A _ ↦ (Finset.sum_mul _ _ _).symm
  have hcount : ∀ A ∈ P,
      (∑ D ∈ P, if D.ncard = d ∧ Disjoint A D then (1 : Polynomial ℤ) else 0) =
        (((E(G).ncard - A.ncard).choose d : ℕ) : Polynomial ℤ) := by
    intro A hAP; have hAE : A ⊆ E(G) := hEfin.powerset.mem_toFinset.mp hAP
    have hEAfin : (E(G) \ A).Finite := hEfin.sdiff
    have hQcard : hEAfin.toFinset.card = E(G).ncard - A.ncard := by
      have hu := ncard_union_eq disjoint_sdiff_left hEAfin (hEfin.subset hAE)
      rw [sdiff_union_of_subset hAE] at hu; rw [← ncard_coe_finset, hEAfin.coe_toFinset]; omega
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, ← hQcard,
      ← Finset.card_powersetCard]
    refine congrArg Nat.cast (Finset.card_bij (fun (T : Finset β) _ ↦ (T : Set β)) ?_ ?_ ?_).symm
    · intro T hT; obtain ⟨hTQ, hTd⟩ := Finset.mem_powersetCard.mp hT
      have hTEA : (T : Set β) ⊆ E(G) \ A := fun e he ↦ hEAfin.mem_toFinset.mp (hTQ he)
      exact Finset.mem_filter.mpr ⟨hEfin.powerset.mem_toFinset.mpr (hTEA.trans sdiff_subset),
        by rwa [ncard_coe_finset], (subset_sdiff.mp hTEA).2.symm⟩
    · intro _ _ _ _ h; exact Finset.coe_inj.mp h
    · intro D hD; obtain ⟨hDP, hd, hdisj⟩ := Finset.mem_filter.mp hD
      have hDE : D ⊆ E(G) := hEfin.powerset.mem_toFinset.mp hDP
      have hDEA : D ⊆ E(G) \ A := subset_sdiff.mpr ⟨hDE, hdisj.symm⟩
      have hDfin : D.Finite := hEfin.subset hDE
      refine ⟨hDfin.toFinset, Finset.mem_powersetCard.mpr ⟨fun e he ↦
        hEAfin.mem_toFinset.mpr (hDEA (hDfin.mem_toFinset.mp he)), ?_⟩, hDfin.coe_toFinset⟩
      rw [← ncard_coe_finset, hDfin.coe_toFinset, hd]
  have hrhs : (∑ᶠ A : {A : Set β // A ⊆ E(G)},
      (((E(G).ncard - (A : Set β).ncard).choose d : ℕ) : Polynomial ℤ) *
        (-1 : Polynomial ℤ) ^ (A : Set β).ncard *
        Polynomial.X ^ (G.restrict (A : Set β)).componentCount) =
      ∑ A ∈ P, (((E(G).ncard - A.ncard).choose d : ℕ) : Polynomial ℤ) * term A :=
    (finsum_subtype_eq_finsum_cond
      (f := fun A ↦ (((E(G).ncard - A.ncard).choose d : ℕ) : Polynomial ℤ) *
        (-1 : Polynomial ℤ) ^ A.ncard * Polynomial.X ^ (G.restrict A).componentCount) _).trans <|
      (finsum_mem_eq_finite_toFinset_sum _ hEfin.powerset).trans
        (Finset.sum_congr rfl fun _ _ ↦ by simp only [term, mul_assoc])
  rw [hlhs, hrhs]; exact Finset.sum_congr rfl fun A hAP ↦ by rw [hcount A hAP]

/-- The constant coefficient of `G.chromaticPolynomial` vanishes when `V(G)` is finite and
nonempty. -/
theorem coeff_zero_chromaticPolynomial_of_nonempty [Finite V(G)] [Finite E(G)] (hne : V(G).Nonempty)
    :
    G.chromaticPolynomial.coeff 0 = 0 := by
  have hEfin : E(G).Finite := Set.toFinite E(G)
  rw [chromaticPolynomial_eq_finsum_powerset, finsum_mem_eq_finite_toFinset_sum _ hEfin.powerset]
  change (Polynomial.lcoeff ℤ 0) _ = 0; rw [map_sum]; refine Finset.sum_eq_zero fun A _ ↦ ?_
  have : Finite V(G.restrict A) := by rw [vertexSet_restrict]; infer_instance
  have hc_ne : (G.restrict A).componentCount ≠ 0 := fun h0 ↦
    hne.ne_empty (G.vertexSet_restrict A ▸ (G.restrict A).componentCount_eq_zero_iff.mp h0)
  change ((-1 : Polynomial ℤ) ^ A.ncard * Polynomial.X ^ (G.restrict A).componentCount).coeff 0 = 0
  rw [Polynomial.coeff_mul_X_pow' (p := (-1 : Polynomial ℤ) ^ A.ncard)]
  exact ite_eq_right (by omega)

/-- The constant coefficient of `G.deletionChromaticSum d` vanishes when `V(G)` is nonempty. -/
theorem coeff_zero_deletionChromaticSum_of_nonempty [Finite V(G)] [Finite E(G)]
    (hne : V(G).Nonempty) (d : ℕ) : (G.deletionChromaticSum d).coeff 0 = 0 := by
  have hSfin : {D : Set β | D ⊆ E(G) ∧ D.ncard = d}.Finite :=
    (Set.toFinite E(G)).powerset.subset fun _ h ↦ h.1
  rw [deletionChromaticSum_eq_finsum_mem, finsum_mem_eq_finite_toFinset_sum _ hSfin]
  change (Polynomial.lcoeff ℤ 0) _ = 0; rw [map_sum]; refine Finset.sum_eq_zero fun D _ ↦ ?_
  obtain ⟨_, _⟩ := G.finite_minor_verts D; obtain ⟨_, _⟩ := G.finite_minor_edges D
  exact (G.deleteEdges D).coeff_zero_chromaticPolynomial_of_nonempty (by simpa using hne)

/-- The sign-normalized coefficient sequence
`a_{G, d}(j) = (-1)^{|V(G)| - j} [X^j] S_{G, d}(X)` on `Fin (V(G).ncard + 1)`. -/
noncomputable def deletionChromaticAltSeq (G : Graph α β) (d : ℕ) : Fin (V(G).ncard + 1) → ℤ :=
  fun j ↦ (-1 : ℤ) ^ (V(G).ncard - j.val) * (G.deletionChromaticSum d).coeff j.val

/-- Definitional unfolding of `Graph.deletionChromaticAltSeq`. -/
theorem deletionChromaticAltSeq_def (G : Graph α β) (d : ℕ) : G.deletionChromaticAltSeq d =
    fun j ↦ (-1 : ℤ) ^ (V(G).ncard - j.val) * (G.deletionChromaticSum d).coeff j.val := by
  ext j; rw [deletionChromaticAltSeq]

/-- Pointwise evaluation of `Graph.deletionChromaticAltSeq`. -/
@[simp, grind =] theorem deletionChromaticAltSeq_apply (G : Graph α β) (d : ℕ)
    (j : Fin (V(G).ncard + 1)) : G.deletionChromaticAltSeq d j =
      (-1 : ℤ) ^ (V(G).ncard - j.val) * (G.deletionChromaticSum d).coeff j.val := by
  rw [deletionChromaticAltSeq]

/-- Log-concavity predicate for `G.deletionChromaticAltSeq d` on `Fin (V(G).ncard + 1)`. -/
def DeletionChromaticSumLogConcaveFor (G : Graph α β) (d : ℕ) : Prop :=
  IsLogConcaveFin (G.deletionChromaticAltSeq d)

/-- Definitional unfolding of `Graph.DeletionChromaticSumLogConcaveFor`. -/
theorem deletionChromaticSumLogConcaveFor_def (G : Graph α β) (d : ℕ) :
    G.DeletionChromaticSumLogConcaveFor d = IsLogConcaveFin (G.deletionChromaticAltSeq d) := by
  rw [DeletionChromaticSumLogConcaveFor]

/-- Equivalence form of `Graph.DeletionChromaticSumLogConcaveFor`. -/
@[simp, grind =] theorem deletionChromaticSumLogConcaveFor_iff {d : ℕ} :
    G.DeletionChromaticSumLogConcaveFor d ↔ IsLogConcaveFin (G.deletionChromaticAltSeq d) := by
  rw [DeletionChromaticSumLogConcaveFor]

/-- **Deletion-Chromatic Sum Log-Concavity Conjecture**: for every finite multigraph `G` and every
integer `0 ≤ d ≤ E(G).ncard`, the sign-normalized coefficient sequence of `G.deletionChromaticSum d`
is log-concave. At `d = 0` this specializes to chromatic coefficient log-concavity (Huh, *J. Amer.
Math. Soc.* 25 (2012), 907--927); the general `d`-deletion sum formulation is investigated in
Chakraborty, Miezaki, and Zheng, *Graphs and Combinatorics* 39 (2023), Art. 104. -/
def DeletionChromaticSumLogConcaveConjecture : Prop :=
  ∀ ⦃α : Type u⦄ ⦃β : Type v⦄ (G : Graph α β) [Finite V(G)] [Finite E(G)] (d : ℕ),
    d ≤ E(G).ncard → G.DeletionChromaticSumLogConcaveFor d

/-- Definitional unfolding of `Graph.DeletionChromaticSumLogConcaveConjecture`. -/
theorem deletionChromaticSumLogConcaveConjecture_def :
    DeletionChromaticSumLogConcaveConjecture.{u, v} =
      ∀ ⦃α : Type u⦄ ⦃β : Type v⦄ (G : Graph α β) [Finite V(G)] [Finite E(G)] (d : ℕ),
        d ≤ E(G).ncard → G.DeletionChromaticSumLogConcaveFor d := by
  rw [DeletionChromaticSumLogConcaveConjecture]

/-- Equivalence form of `Graph.DeletionChromaticSumLogConcaveConjecture`. -/
@[simp, grind =] theorem deletionChromaticSumLogConcaveConjecture_iff :
    DeletionChromaticSumLogConcaveConjecture.{u, v} ↔
      ∀ ⦃α : Type u⦄ ⦃β : Type v⦄ (G : Graph α β) [Finite V(G)] [Finite E(G)] (d : ℕ),
        d ≤ E(G).ncard → G.DeletionChromaticSumLogConcaveFor d := by
  rw [DeletionChromaticSumLogConcaveConjecture]

/-- Unconditional boundary case `d = E(G).ncard`. -/
theorem deletionChromaticSumLogConcaveFor_ncard_edgeSet [Finite E(G)] :
    G.DeletionChromaticSumLogConcaveFor E(G).ncard := by
  rw [deletionChromaticSumLogConcaveFor_iff, isLogConcaveFin_iff]; intro k hk
  simp only [deletionChromaticAltSeq_apply, G.deletionChromaticSum_ncard_edgeSet,
    Polynomial.coeff_X_pow]
  rw [ite_eq_right (by omega : ¬ k = V(G).ncard), mul_zero, zero_mul]; exact sq_nonneg _

/-- Unconditional boundary case `E(G) = ∅`. -/
theorem deletionChromaticSumLogConcaveFor_of_edgeSet_eq_empty (hE : E(G) = ∅) (d : ℕ) :
    G.DeletionChromaticSumLogConcaveFor d := by
  have : Finite E(G) := by rw [hE]; infer_instance
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h0 : E(G).ncard = 0 := by rw [hE, ncard_empty]
    exact h0 ▸ G.deletionChromaticSumLogConcaveFor_ncard_edgeSet
  · have hempty : {D : Set β | D ⊆ E(G) ∧ D.ncard = d} = ∅ := by
      ext D; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro hDE; have hD0 : D = ∅ := subset_empty_iff.mp (hE ▸ hDE); rw [hD0, ncard_empty]; omega
    have hsum : G.deletionChromaticSum d = 0 := by
      rw [deletionChromaticSum_eq_finsum_mem, hempty, finsum_mem_empty]
    rw [deletionChromaticSumLogConcaveFor_iff, show G.deletionChromaticAltSeq d = fun _ ↦ 0 by
      ext; simp [hsum]]
    exact isLogConcaveFin_const _ 0

/-- Unconditional small-order case `V(G).ncard ≤ 2`. -/
theorem deletionChromaticSumLogConcaveFor_of_ncard_vertexSet_le_two [Finite V(G)] [Finite E(G)]
    (hV : V(G).ncard ≤ 2) (d : ℕ) : G.DeletionChromaticSumLogConcaveFor d := by
  by_cases hV1 : V(G).ncard ≤ 1
  · exact deletionChromaticSumLogConcaveFor_iff.mpr <| isLogConcaveFin_of_le_two (by omega) _
  · have hne : V(G).Nonempty := nonempty_of_ncard_ne_zero (by omega)
    rw [deletionChromaticSumLogConcaveFor_iff, isLogConcaveFin_iff]
    intro k hk; obtain rfl : k = 0 := by omega
    simp only [deletionChromaticAltSeq_apply, G.coeff_zero_deletionChromaticSum_of_nonempty hne d,
      mul_zero, zero_mul]; exact sq_nonneg _

private theorem pair_sdiff_singleton_bool (b : Bool) :
    ({false, true} \ {b} : Set Bool) = {!b} := by ext x; cases b <;> cases x <;> simp

private theorem chromaticPolynomial_banana_singleton_bool (b : Bool) :
    (Graph.banana false true ({b} : Set Bool)).chromaticPolynomial =
      Polynomial.X ^ 2 - Polynomial.X := by
  let K : Graph Bool Bool := Graph.banana false true {b}
  have hb : K.IsBridge b := isBridge_banana_singleton Bool.false_ne_true b
  have hdel : K.deleteEdges {b} = Graph.noEdge {false, true} Bool := by
    rw [banana_deleteEdges, Set.sdiff_self, banana_empty]
  have hbr := hb.chromaticPolynomial_deleteEdges_eq_X_mul_contractEdges
  rw [hdel, chromaticPolynomial_noEdge, ncard_pair Bool.false_ne_true, sq] at hbr
  have hcon := (mul_right_inj' Polynomial.X_ne_zero).mp hbr.symm
  rw [K.chromaticPolynomial_delete_sub_contract (e :=
    b) (by simp [K]), hdel, chromaticPolynomial_noEdge,
    ncard_pair Bool.false_ne_true, hcon]

/-- Explicit computation on the 2-vertex, 2-edge loopless digon
`Graph.banana false true {false, true}`: its chromatic polynomial is `X ^ 2 - X`. -/
theorem chromaticPolynomial_banana_pair_bool :
    (Graph.banana false true ({false, true} : Set Bool)).chromaticPolynomial =
      Polynomial.X ^ 2 - Polynomial.X := by
  let G₀ : Graph Bool Bool := Graph.banana false true {false, true}
  have hdel₀ : G₀.deleteEdges {false} = Graph.banana false true {true} := by
    change (Graph.banana false true {false, true}).deleteEdges {false} = _
    rw [banana_deleteEdges, pair_sdiff_singleton_bool]; rfl
  have hproj : G₀.contractProj {false} false = G₀.contractProj {false} true :=
    (G₀.contractProj_eq_iff_reachable_restrict (by simp [G₀])).mpr
      (IsLink.reachable (e := false) ⟨mem_singleton false, by simp [G₀]⟩)
  have hloop₀ : (G₀.contractEdges {false}).IsLoopAt true (G₀.contractProj {false} false) := by
    rw [← isLink_self_iff, contractEdges_isLink]
    exact ⟨false, true, by simp [G₀], Bool.false_ne_true.symm, rfl, hproj.symm⟩
  rw [G₀.chromaticPolynomial_delete_sub_contract (e := false) (by simp [G₀]), hdel₀,
    chromaticPolynomial_banana_singleton_bool true, hloop₀.chromaticPolynomial_eq_zero, sub_zero]

/-- Non-vacuity witness for `Graph.DeletionChromaticSumLogConcaveFor` on the 2-vertex, 2-edge
loopless digon `G = Graph.banana false true {false, true}`. -/
theorem deletionChromaticSumLogConcaveFor_banana_pair_bool :
    (Graph.banana false true ({false, true} : Set Bool)).deletionChromaticSum 1 =
      2 * (Polynomial.X ^ 2 - Polynomial.X) ∧
    ∀ d : ℕ, (Graph.banana false true ({false, true} : Set Bool)).DeletionChromaticSumLogConcaveFor
      d := by
  let G₀ : Graph Bool Bool := Graph.banana false true {false, true}
  refine ⟨?_, fun d ↦ G₀.deletionChromaticSumLogConcaveFor_of_ncard_vertexSet_le_two
    (by simp [G₀, ncard_pair Bool.false_ne_true]) d⟩
  have hset : {D : Set Bool | D ⊆ E(G₀) ∧ D.ncard = 1} = {{false}, {true}} := by
    ext D; simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    exact ⟨fun ⟨_, hd1⟩ ↦ by obtain ⟨b, rfl⟩ := ncard_eq_one.mp hd1; cases b <;> simp,
      fun h ↦ by rcases h with rfl | rfl <;> simp [G₀]⟩
  have hne : ({false} : Set Bool) ≠ {true} := by simp
  change G₀.deletionChromaticSum 1 = _
  rw [deletionChromaticSum_eq_finsum_mem, hset, finsum_mem_insert _ hne (finite_singleton _),
    finsum_mem_singleton]
  change ((Graph.banana false true {false, true}).deleteEdges {false}).chromaticPolynomial +
    ((Graph.banana false true {false, true}).deleteEdges {true}).chromaticPolynomial = _
  rw [banana_deleteEdges, banana_deleteEdges, pair_sdiff_singleton_bool, pair_sdiff_singleton_bool,
    chromaticPolynomial_banana_singleton_bool, chromaticPolynomial_banana_singleton_bool]; ring

end DeletionChromaticSums

end Graph
