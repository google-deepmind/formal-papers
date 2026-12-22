module

public import PaperLib.Geometry.Euclidean.RigidMotion

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Laman `(2, 3)`-Sparsity, Henneberg Extensions, and Planar Framework Rigidity

Laman `(2, 3)`-sparse and `(2, 3)`-tight graphs, Henneberg `0`- and `1`-extensions, Maxwell's
edge bound, and planar Asimow--Roth rigidity under Henneberg moves and perturbations.

## Main declarations

* `SimpleGraph`: `IsLamanSparse`, `IsLamanGraph`, `hennebergZeroExt`, `hennebergOneExt`,
  `two_le_degree_of_isLamanGraph`, `exists_degree_eq_two_or_three_of_isLamanGraph`,
  `isLamanGraph_hennebergZeroExt_iff`, `IsLamanGraph.hennebergOneExt`.
* `EuclideanGeometry`: `undirectedRigidityRow`,
  `finrank_range_asimowRothRigidityMap_le_card_edgeSet`,
  `finrank_range_asimowRothRigidityMap_eq_card_edgeSet_iff`,
  `IsInfinitesimallyRigid.card_edgeSet_ge`, `IsInfinitesimallyRigid.card_edgeSet_eq_iff`,
  `extendConfig`, `kerHennebergZeroExtLinearEquiv`,
  `isInfinitesimallyRigid_hennebergZeroExt_iff`, `IsInfinitesimallyRigid.hennebergOneExt_lineMap`,
  `exists_ball_affineSpan_eq_top_and_isInfinitesimallyRigid`,
  `IsInfinitesimallyRigid.exists_open_generalPosition_hennebergOneExt`.
-/

@[expose] public section

open scoped EuclideanGeometry InnerProductSpace

namespace SimpleGraph
section LamanSparseDefs
variable {ι : Type*}
/-- A simple graph `G` on `ι` is `(2, 3)`-sparse if every finite subset `S ⊆ ι` with `|S| ≥ 2`
spans at most `2 |S| - 3` edges in `G[S]`. -/
def IsLamanSparse (G : SimpleGraph ι) : Prop :=
  ∀ S : Finset ι, 2 ≤ S.card → Nat.card (G.induce (S : Set ι)).edgeSet ≤ 2 * S.card - 3

/-- Definitional unfolding of `SimpleGraph.IsLamanSparse`. -/
theorem isLamanSparse_def (G : SimpleGraph ι) : G.IsLamanSparse =
    ∀ S : Finset ι, 2 ≤ S.card → Nat.card (G.induce (S : Set ι)).edgeSet ≤ 2 * S.card - 3 := rfl

/-- Unfolding characterization of `SimpleGraph.IsLamanSparse`. -/
@[simp, grind =] theorem isLamanSparse_iff {G : SimpleGraph ι} : G.IsLamanSparse ↔
    ∀ S : Finset ι, 2 ≤ S.card → Nat.card (G.induce (S : Set ι)).edgeSet ≤ 2 * S.card - 3 := Iff.rfl

/-- Characterization of `SimpleGraph.IsLamanSparse` via `Fintype.card (G.induce S).edgeSet`. -/
theorem isLamanSparse_iff_fintypeCard (G : SimpleGraph ι) [DecidableRel G.Adj] :
    G.IsLamanSparse ↔ ∀ S : Finset ι, 2 ≤ S.card →
      Fintype.card (G.induce (S : Set ι)).edgeSet ≤ 2 * S.card - 3 :=
  forall_congr' fun _ ↦ imp_congr_right fun _ ↦ by rw [Nat.card_eq_fintype_card]

/-- `(2, 3)`-sparsity is downward-closed under spanning subgraphs. -/
theorem IsLamanSparse.mono {G H : SimpleGraph ι} (hGH : G ≤ H) (hH : H.IsLamanSparse) :
    G.IsLamanSparse := fun S hS ↦
  have hle : G.induce (S : Set ι) ≤ H.induce (S : Set ι) := fun _ _ h ↦ hGH h
  (Nat.card_mono (Set.toFinite _) (edgeSet_mono hle)).trans (hH S hS)

private lemma Iso.isLamanSparse_imp {α β : Type*} {G₁ : SimpleGraph α} {G₂ : SimpleGraph β}
    (e : G₁ ≃g G₂) (hG₁ : G₁.IsLamanSparse) : G₂.IsLamanSparse := by
  intro T hT
  let S : Finset α := T.map e.toEquiv.symm.toEmbedding
  have hcard : S.card = T.card := Finset.card_map _
  let iso : G₁.induce (S : Set α) ≃g G₂.induce (T : Set β) :=
    { toFun := fun x ↦ ⟨e x.val, by
        obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp (Finset.mem_coe.mp x.property)
        exact Finset.mem_coe.mpr ((by rw [← hyx]; exact e.apply_symm_apply y : e x.val = y) ▸ hy)⟩
      invFun := fun y ↦ ⟨e.symm y.val, Finset.mem_coe.mpr
          (Finset.mem_map.mpr ⟨y.val, y.property, rfl⟩)⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.val)
      map_rel_iff' := e.map_rel_iff' }
  rw [← Nat.card_congr iso.mapEdgeSet, ← hcard]; exact hG₁ S (hcard ▸ hT)

/-- Graph isomorphisms preserve `(2, 3)`-sparsity. -/
theorem Iso.isLamanSparse_iff {κ : Type*} {G : SimpleGraph ι} {H : SimpleGraph κ} (f : G ≃g H) :
    G.IsLamanSparse ↔ H.IsLamanSparse := ⟨f.isLamanSparse_imp, f.symm.isLamanSparse_imp⟩
end LamanSparseDefs
section LamanGraphDefs
variable {ι : Type*} [Fintype ι]
/-- A finite simple graph `G` on `ι` is a Laman graph (or `(2, 3)`-tight) if `|ι| ≥ 2`, `G` is
`(2, 3)`-sparse, and `|E_G| = 2 |ι| - 3`. -/
def IsLamanGraph (G : SimpleGraph ι) : Prop :=
  2 ≤ Fintype.card ι ∧ G.IsLamanSparse ∧ Nat.card G.edgeSet = 2 * Fintype.card ι - 3

/-- Definitional unfolding of `SimpleGraph.IsLamanGraph`. -/
theorem isLamanGraph_def (G : SimpleGraph ι) : G.IsLamanGraph =
    (2 ≤ Fintype.card ι ∧ G.IsLamanSparse ∧ Nat.card G.edgeSet = 2 * Fintype.card ι - 3) := rfl

/-- Unfolding characterization of `SimpleGraph.IsLamanGraph`. -/
@[simp, grind =] theorem isLamanGraph_iff {G : SimpleGraph ι} : G.IsLamanGraph ↔
    2 ≤ Fintype.card ι ∧ G.IsLamanSparse ∧ Nat.card G.edgeSet = 2 * Fintype.card ι - 3 := Iff.rfl

/-- Characterization of `SimpleGraph.IsLamanGraph` via `G.edgeFinset.card`. -/
theorem isLamanGraph_iff_card_edgeFinset (G : SimpleGraph ι) [DecidableRel G.Adj] :
    G.IsLamanGraph ↔
      2 ≤ Fintype.card ι ∧ G.IsLamanSparse ∧ G.edgeFinset.card = 2 * Fintype.card ι - 3 := by
  classical rw [isLamanGraph_iff, Nat.card_eq_fintype_card, G.card_edgeSet]

/-- Graph isomorphisms preserve the Laman graph property. -/
theorem Iso.isLamanGraph_iff {κ : Type*} [Fintype κ] {G : SimpleGraph ι} {H : SimpleGraph κ}
    (f : G ≃g H) : G.IsLamanGraph ↔ H.IsLamanGraph := by
  rw [SimpleGraph.isLamanGraph_iff, SimpleGraph.isLamanGraph_iff, f.isLamanSparse_iff,
    Fintype.card_congr f.toEquiv, Nat.card_congr f.mapEdgeSet]
end LamanGraphDefs
section HennebergDefs
variable {ι : Type*}
/-- The Henneberg `0`-extension (vertex addition) of `G` at `a, b : ι`, adjoining `none` on
`Option ι` joined to `some a` and `some b` while retaining all edges of `G` on `some '' .univ`. -/
def hennebergZeroExt (G : SimpleGraph ι) (a b : ι) : SimpleGraph (Option ι) where
  Adj | some u, some v => G.Adj u v | none, some v => v = a ∨ v = b
      | some u, none => u = a ∨ u = b | none, none => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> first | exact h | exact h.symm⟩
  loopless := ⟨fun x ↦ by cases x <;> simp⟩

/-- Definitional unfolding of `SimpleGraph.hennebergZeroExt`. -/
theorem hennebergZeroExt_def (G : SimpleGraph ι) (a b : ι) (x y : Option ι) :
    (G.hennebergZeroExt a b).Adj x y = match x, y with
      | some u, some v => G.Adj u v | none, some v => v = a ∨ v = b
      | some u, none => u = a ∨ u = b | none, none => False := rfl

/-- Adjacency between two old vertices in a Henneberg `0`-extension. -/
@[simp, grind =] theorem hennebergZeroExt_adj_some_some (G : SimpleGraph ι) (a b u v : ι) :
    (G.hennebergZeroExt a b).Adj (some u) (some v) ↔ G.Adj u v := Iff.rfl

/-- Adjacency from the added vertex `none` to an old vertex in a Henneberg `0`-extension. -/
@[simp, grind =] theorem hennebergZeroExt_adj_none_some (G : SimpleGraph ι) (a b v : ι) :
    (G.hennebergZeroExt a b).Adj none (some v) ↔ v = a ∨ v = b := Iff.rfl

/-- Adjacency from an old vertex to the added vertex `none` in a Henneberg `0`-extension. -/
@[simp, grind =] theorem hennebergZeroExt_adj_some_none (G : SimpleGraph ι) (a b u : ι) :
    (G.hennebergZeroExt a b).Adj (some u) none ↔ u = a ∨ u = b := Iff.rfl

/-- The added vertex `none` has no self-loop in a Henneberg `0`-extension. -/
@[grind =] theorem hennebergZeroExt_adj_none_none (G : SimpleGraph ι) (a b : ι) :
    (G.hennebergZeroExt a b).Adj none none ↔ False := Iff.rfl

/-- The Henneberg `1`-extension (edge split) of `G` at `(a, b; c)`, deleting `s(a, b)` on
`some '' .univ` and adjoining `none` on `Option ι` joined to `some a`, `some b`, and `some c`. -/
def hennebergOneExt (G : SimpleGraph ι) (a b c : ι) : SimpleGraph (Option ι) where
  Adj | some u, some v => G.Adj u v ∧ s(u, v) ≠ s(a, b) | none, some v => v = a ∨ v = b ∨ v = c
      | some u, none => u = a ∨ u = b ∨ u = c | none, none => False
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y <;> first | exact h | exact ⟨h.1.symm, fun e ↦ h.2 (Sym2.eq_swap.trans e)⟩⟩
  loopless := ⟨fun x ↦ by cases x <;> simp⟩

/-- Definitional unfolding of `SimpleGraph.hennebergOneExt`. -/
theorem hennebergOneExt_def (G : SimpleGraph ι) (a b c : ι) (x y : Option ι) :
    (G.hennebergOneExt a b c).Adj x y = match x, y with
      | some u, some v => G.Adj u v ∧ s(u, v) ≠ s(a, b) | none, some v => v = a ∨ v = b ∨ v = c
      | some u, none => u = a ∨ u = b ∨ u = c | none, none => False := rfl

/-- Adjacency between two old vertices in a Henneberg `1`-extension. -/
@[simp, grind =] theorem hennebergOneExt_adj_some_some (G : SimpleGraph ι) (a b c u v : ι) :
    (G.hennebergOneExt a b c).Adj (some u) (some v) ↔ G.Adj u v ∧ s(u, v) ≠ s(a, b) := Iff.rfl

/-- Adjacency from the added vertex `none` to an old vertex in a Henneberg `1`-extension. -/
@[simp, grind =] theorem hennebergOneExt_adj_none_some (G : SimpleGraph ι) (a b c v : ι) :
    (G.hennebergOneExt a b c).Adj none (some v) ↔ v = a ∨ v = b ∨ v = c := Iff.rfl

/-- Adjacency from an old vertex to the added vertex `none` in a Henneberg `1`-extension. -/
@[simp, grind =] theorem hennebergOneExt_adj_some_none (G : SimpleGraph ι) (a b c u : ι) :
    (G.hennebergOneExt a b c).Adj (some u) none ↔ u = a ∨ u = b ∨ u = c := Iff.rfl

/-- The added vertex `none` has no self-loop in a Henneberg `1`-extension. -/
@[grind =] theorem hennebergOneExt_adj_none_none (G : SimpleGraph ι) (a b c : ι) :
    (G.hennebergOneExt a b c).Adj none none ↔ False := Iff.rfl
end HennebergDefs
section LamanCombinatorics
private lemma card_edgeSet_induce_le_three_of_card_le_three {ι : Type*}
    (G : SimpleGraph ι) {S : Finset ι} (h2 : 2 ≤ S.card) (h3 : S.card ≤ 3) :
    Nat.card (G.induce (S : Set ι)).edgeSet ≤ 2 * S.card - 3 := by
  classical
  have hle : Nat.card (G.induce (S : Set ι)).edgeSet ≤ (Fintype.card (S : Set ι)).choose 2 := by
    rw [Nat.card_eq_fintype_card, card_edgeSet]
    exact (G.induce (S : Set ι)).card_edgeFinset_le_card_choose_two
  have hc : Fintype.card (S : Set ι) = S.card := Fintype.card_coe S
  rw [hc] at hle; interval_cases hS : S.card <;> norm_num at hle ⊢ <;> omega

private lemma card_edgeSet_induce_eq_zero_of_card_eq_one {ι : Type*}
    (H : SimpleGraph ι) [DecidableRel H.Adj] {S₀ : Finset ι} (h1 : S₀.card = 1) :
    Fintype.card (H.induce (S₀ : Set ι)).edgeSet = 0 := by
  classical rw [card_edgeSet]
  have hle := (H.induce (S₀ : Set ι)).card_edgeFinset_le_card_choose_two
  have hc : Fintype.card (S₀ : Set ι) = 1 := (Fintype.card_coe S₀).trans h1
  rw [hc] at hle; simpa using hle

private lemma card_induce_univ_eq {α : Type*} [Fintype α]
    (H : SimpleGraph α) [DecidableRel H.Adj] :
    Fintype.card (H.induce (↑(Finset.univ : Finset α) : Set α)).edgeSet = H.edgeFinset.card := by
  let iso : H.induce (↑(Finset.univ : Finset α) : Set α) ≃g H :=
    { toFun := Subtype.val, invFun := fun x ↦ ⟨x, by simp⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  rw [← card_edgeSet]; exact Fintype.card_congr iso.mapEdgeSet

/-- The complete graph `K_2` on `Fin 2` is a Laman graph (`|E| = 1 = 2 · 2 - 3`). -/
theorem isLamanGraph_top_fin_two : IsLamanGraph (⊤ : SimpleGraph (Fin 2)) :=
  (isLamanGraph_iff_card_edgeFinset _).mpr ⟨by decide, fun S hS ↦
    card_edgeSet_induce_le_three_of_card_le_three _ hS (S.card_le_univ.trans (by decide)),
    by decide⟩

/-- The triangle graph `K_3` on `Fin 3` is a Laman graph (`|E| = 3 = 2 · 3 - 3`). -/
theorem isLamanGraph_top_fin_three : IsLamanGraph (⊤ : SimpleGraph (Fin 3)) :=
  (isLamanGraph_iff_card_edgeFinset _).mpr ⟨by decide, fun S hS ↦
    card_edgeSet_induce_le_three_of_card_le_three _ hS (S.card_le_univ.trans (by decide)),
    by decide⟩

/-- The `4`-cycle `C_4` on `Fin 4` has `4 < 5` edges and is not a Laman graph. -/
theorem not_isLamanGraph_cycleGraph_four : ¬ IsLamanGraph (cycleGraph 4) := by
  rw [isLamanGraph_iff_card_edgeFinset]; rintro ⟨_, _, hcard⟩; revert hcard; decide

/-- The complete graph `K_4` on `Fin 4` has `6 > 5` edges and is not a Laman graph. -/
theorem not_isLamanGraph_top_fin_four : ¬ IsLamanGraph (⊤ : SimpleGraph (Fin 4)) := by
  rw [isLamanGraph_iff_card_edgeFinset]; rintro ⟨_, _, hcard⟩; revert hcard; decide

/-- The diamond graph `K_4 \ {s(0, 2)}` on `Fin 4` is a Laman graph (`|E| = 5 = 2 · 4 - 3`). -/
theorem isLamanGraph_diamond_fin_four :
    IsLamanGraph ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 2)}) := by
  let G := (⊤ : SimpleGraph (Fin 4)).deleteEdges ({s(0, 2)} : Set (Sym2 (Fin 4)))
  have hcardG : G.edgeFinset.card = 5 := by decide
  rw [isLamanGraph_iff_card_edgeFinset]; refine ⟨by decide, fun S hS ↦ ?_, hcardG⟩
  have hle4 : S.card ≤ 4 := S.card_le_univ.trans (by decide)
  by_cases h3 : S.card ≤ 3
  · exact card_edgeSet_induce_le_three_of_card_le_three G hS h3
  · have h4 : S.card = 4 := by omega
    rw [Finset.eq_univ_of_card S h4, Nat.card_eq_fintype_card,
      card_induce_univ_eq G, hcardG]; decide

/-- The diamond graph `K_4 \ {s(0, 2)}` on `Fin 4` is `(2, 3)`-sparse. -/
theorem isLamanSparse_diamond_fin_four :
    IsLamanSparse ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 2)}) :=
  isLamanGraph_diamond_fin_four.2.1

/-- The complete graph `K_4` on `Fin 4` has `6 > 2 · 4 - 3` edges and is not `(2, 3)`-sparse. -/
theorem not_isLamanSparse_top_fin_four : ¬ IsLamanSparse (⊤ : SimpleGraph (Fin 4)) := by
  intro hsparse
  have h := hsparse Finset.univ (by decide)
  rw [Nat.card_eq_fintype_card, card_induce_univ_eq (⊤ : SimpleGraph (Fin 4))] at h
  have hcard : (⊤ : SimpleGraph (Fin 4)).edgeFinset.card = 6 := by decide
  have huniv : (Finset.univ : Finset (Fin 4)).card = 4 := by decide
  omega

/-- Nontrivial positive and negative witnesses for `SimpleGraph.IsLamanSparse` on `Fin 4`. -/
theorem exists_isLamanSparse_and_not_fin_four :
    (∃ G : SimpleGraph (Fin 4), G.IsLamanSparse) ∧ ∃ H : SimpleGraph (Fin 4), ¬ H.IsLamanSparse :=
  ⟨⟨(⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 2)}, isLamanSparse_diamond_fin_four⟩,
   ⟨⊤, not_isLamanSparse_top_fin_four⟩⟩

/-- Nontrivial positive and negative witnesses for `SimpleGraph.IsLamanGraph` on `Fin 4`. -/
theorem exists_isLamanGraph_and_not_fin_four :
    (∃ G : SimpleGraph (Fin 4), G.IsLamanGraph) ∧ ∃ H : SimpleGraph (Fin 4), ¬ H.IsLamanGraph :=
  ⟨⟨(⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 2)}, isLamanGraph_diamond_fin_four⟩,
   ⟨⊤, not_isLamanGraph_top_fin_four⟩⟩
section Degrees
variable {ι : Type*} [Fintype ι] {G : SimpleGraph ι} [DecidableRel G.Adj]
/-- Every vertex in a Laman graph on at least `3` vertices has degree at least `2`. -/
theorem two_le_degree_of_isLamanGraph (hG : G.IsLamanGraph) (hcard : 3 ≤ Fintype.card ι)
    (v : ι) : 2 ≤ G.degree v := by
  classical
  obtain ⟨_, hsparse, hedge⟩ := (isLamanGraph_iff_card_edgeFinset G).mp hG
  let S : Finset ι := Finset.univ.erase v
  have hScard : S.card = Fintype.card ι - 1 := by simp [S, Finset.card_erase_of_mem]
  have hind := hsparse S (by omega)
  rw [Nat.card_eq_fintype_card, (G.induce (S : Set ι)).card_edgeSet] at hind
  have hcoe : (S : Set ι) = {v}ᶜ := by ext x; simp [S]
  let iso : G.induce (S : Set ι) ≃g G.induce {v}ᶜ :=
    { toFun := fun x ↦ ⟨x.val, hcoe ▸ x.property⟩, invFun :=
        fun x ↦ ⟨x.val, hcoe.symm ▸ x.property⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  have hcompl : (G.induce (S : Set ι)).edgeFinset.card = G.edgeFinset.card - G.degree v := by
    rw [← card_edgeSet, Fintype.card_congr iso.mapEdgeSet, card_edgeSet,
      G.card_edgeFinset_induce_compl_singleton v, G.card_edgeFinset_deleteIncidenceSet v]
  omega

/-- Every Laman graph on at least `3` vertices contains a vertex of degree `2` or `3`. -/
theorem exists_degree_eq_two_or_three_of_isLamanGraph (hG : G.IsLamanGraph)
    (hcard : 3 ≤ Fintype.card ι) : ∃ v : ι, G.degree v = 2 ∨ G.degree v = 3 := by
  obtain ⟨_, _, hedge⟩ := (isLamanGraph_iff_card_edgeFinset G).mp hG
  have hsum := G.sum_degrees_eq_twice_card_edges
  by_contra! hall
  have hle : 4 * Fintype.card ι ≤ ∑ v : ι, G.degree v :=
    calc 4 * Fintype.card ι = ∑ _ : ι, 4 := by simp [mul_comm]
      _ ≤ ∑ v : ι, G.degree v := Finset.sum_le_sum fun v _ ↦ by
          have h2 := two_le_degree_of_isLamanGraph hG hcard v; have hne := hall v; omega
  omega
end Degrees
section HennebergPreservation
variable {ι : Type*}
private lemma card_edgeFinset_induce_option [Fintype ι] [DecidableEq ι]
    (H : SimpleGraph (Option ι)) [DecidableRel H.Adj] (G₀ : SimpleGraph ι) [DecidableRel G₀.Adj]
    (hadj : ∀ u v : ι, H.Adj (some u) (some v) ↔ G₀.Adj u v) (S : Finset (Option ι)) :
    (H.induce (S : Set (Option ι))).edgeFinset.card =
      (G₀.induce ((Finset.univ.filter fun u ↦ some u ∈ S) : Finset ι)).edgeFinset.card +
        if none ∈ S then
          ((Finset.univ.filter fun u ↦ some u ∈ S).filter (fun u ↦ H.Adj none (some u))).card
        else 0 := by
  let S₀ : Finset ι := Finset.univ.filter fun u ↦ some u ∈ S
  let K := H.induce (S : Set (Option ι))
  change K.edgeFinset.card = (G₀.induce (S₀ : Set ι)).edgeFinset.card +
    if none ∈ S then (S₀.filter (fun u ↦ H.Adj none (some u))).card else 0
  by_cases hn : none ∈ S
  · simp only [hn, ↓reduceIte]
    let v0 : (S : Set (Option ι)) := ⟨none, hn⟩
    let iso : G₀.induce (S₀ : Set ι) ≃g K.induce {v0}ᶜ :=
      { toFun := fun u ↦ ⟨⟨some u.val, by simpa [S₀] using u.property⟩, by simp [v0]⟩
        invFun := fun | ⟨⟨some u, hu⟩, _⟩ => ⟨u, by simpa [S₀] using hu⟩
                      | ⟨⟨none, _⟩, h⟩ => (h rfl).elim
        left_inv := fun _ ↦ rfl
        right_inv := fun | ⟨⟨some _, _⟩, _⟩ => rfl | ⟨⟨none, _⟩, h⟩ => (h rfl).elim
        map_rel_iff' := by intro u v; simp [K, hadj] }
    have hiso : (K.induce {v0}ᶜ).edgeFinset.card = (G₀.induce (S₀ : Set ι)).edgeFinset.card := by
      rw [← card_edgeSet, ← card_edgeSet]; exact Fintype.card_congr iso.mapEdgeSet.symm
    have hdeg : K.degree v0 = (S₀.filter fun u ↦ H.Adj none (some u)).card := by
      rw [← K.card_neighborSet_eq_degree v0, ← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun | ⟨⟨some u, hu⟩, hadj_u⟩ =>
                         ⟨u, Finset.mem_filter.mpr ⟨by simpa [S₀] using hu, hadj_u⟩⟩
                       | ⟨⟨none, _⟩, h⟩ => (H.loopless.irrefl none h).elim
          invFun := fun u ↦ ⟨⟨some u.val, by simpa [S₀] using (Finset.mem_filter.mp u.property).1⟩,
            (Finset.mem_filter.mp u.property).2⟩
          left_inv := fun | ⟨⟨some _, _⟩, _⟩ => rfl
                          | ⟨⟨none, _⟩, h⟩ => (H.loopless.irrefl none h).elim
          right_inv := fun _ ↦ rfl }
    rw [← hiso, K.card_edgeFinset_induce_compl_singleton v0, ← hdeg,
      ← K.card_incidenceFinset_eq_degree v0, K.edgeFinset_deleteIncidenceSet_eq_sdiff v0,
      Finset.card_sdiff_add_card_eq_card (K.incidenceFinset_subset v0)]
  · simp only [hn, ↓reduceIte, add_zero]
    let iso : G₀.induce (S₀ : Set ι) ≃g K :=
      { toFun := fun u ↦ ⟨some u.val, by simpa [S₀] using u.property⟩
        invFun := fun | ⟨some u, hu⟩ => ⟨u, by simpa [S₀] using hu⟩ | ⟨none, h⟩ => (hn h).elim
        left_inv := fun _ ↦ rfl
        right_inv := fun | ⟨some _, _⟩ => rfl | ⟨none, h⟩ => (hn h).elim
        map_rel_iff' := by intro u v; simp [K, hadj] }
    rw [← card_edgeSet, ← card_edgeSet]; exact Fintype.card_congr iso.mapEdgeSet.symm

private lemma card_option_finset_split [Fintype ι] [DecidableEq ι] (S : Finset (Option ι)) :
    S.card = (Finset.univ.filter fun u : ι ↦ some u ∈ S).card + if none ∈ S then 1 else 0 := by
  let S₀ := Finset.univ.filter fun u : ι ↦ some u ∈ S
  have himg : S.erase none = S₀.map ⟨Option.some, Option.some_injective ι⟩ := by
    ext (_ | u) <;> simp [S₀]
  by_cases hnone : none ∈ S
  · have h1 := Finset.card_erase_add_one hnone
    rw [himg, Finset.card_map] at h1; simp [hnone, S₀, ← h1]
  · rw [Finset.erase_eq_of_notMem hnone] at himg
    simp [hnone, S₀, show S.card = S₀.card by rw [himg, Finset.card_map]]

private lemma card_edgeSet_option_univ [Fintype ι]
    (H : SimpleGraph (Option ι)) [DecidableRel H.Adj] (G₀ : SimpleGraph ι) [DecidableRel G₀.Adj]
    (hadj : ∀ u v : ι, H.Adj (some u) (some v) ↔ G₀.Adj u v) :
    Nat.card H.edgeSet =
      G₀.edgeFinset.card + (Finset.univ.filter fun u : ι ↦ H.Adj none (some u)).card := by
  classical
  rw [Nat.card_eq_fintype_card, card_edgeSet, ← card_induce_univ_eq H, card_edgeSet,
    card_edgeFinset_induce_option H G₀ hadj Finset.univ,
    show (Finset.univ.filter fun u : ι ↦ some u ∈ (Finset.univ : Finset (Option ι))) = Finset.univ
      by ext; simp, ← card_edgeSet, card_induce_univ_eq G₀]
  simp

private lemma isLamanSparse_option_of_induce_bound [Finite ι]
    (H : SimpleGraph (Option ι)) [DecidableRel H.Adj]
    {G G₀ : SimpleGraph ι} [DecidableRel G.Adj] [DecidableRel G₀.Adj]
    (hG : G.IsLamanSparse) (hsub : G₀ ≤ G)
    (hadj : ∀ u v : ι, H.Adj (some u) (some v) ↔ G₀.Adj u v)
    (hbound : ∀ S₀ : Finset ι, 2 ≤ S₀.card →
      Fintype.card (G₀.induce (S₀ : Set ι)).edgeSet +
        (S₀.filter fun u ↦ H.Adj none (some u)).card ≤
      Fintype.card (G.induce (S₀ : Set ι)).edgeSet + 2) :
    H.IsLamanSparse := by
  let _ : Fintype ι := Fintype.ofFinite ι
  classical
  intro S hS
  rw [Nat.card_eq_fintype_card, card_edgeSet, card_edgeFinset_induce_option H G₀ hadj S]
  set S₀ := Finset.univ.filter fun u : ι ↦ some u ∈ S
  have hScard : S.card = S₀.card + if none ∈ S then 1 else 0 := card_option_finset_split S
  have hsub₀ : G₀.induce (S₀ : Set ι) ≤ G.induce (S₀ : Set ι) := fun _ _ h ↦ hsub h
  have hle_G := Finset.card_le_card (edgeFinset_mono hsub₀)
  by_cases hnone : none ∈ S
  · simp only [hnone, ↓reduceIte] at hScard ⊢
    by_cases hS₀2 : 2 ≤ S₀.card
    · have hind := hG S₀ hS₀2; rw [Nat.card_eq_fintype_card, card_edgeSet] at hind
      have hb := hbound S₀ hS₀2; rw [card_edgeSet, card_edgeSet] at hb; omega
    · have hS₀1 : S₀.card = 1 := by omega
      have he0 := card_edgeSet_induce_eq_zero_of_card_eq_one G₀ hS₀1
      rw [card_edgeSet] at he0
      have hle1 := (Finset.card_filter_le S₀ fun u ↦ H.Adj none (some u)).trans_eq hS₀1; omega
  · simp only [hnone, ↓reduceIte, add_zero] at hScard ⊢
    have hind := hG S₀ (hScard ▸ hS); rw [Nat.card_eq_fintype_card, card_edgeSet] at hind; omega

/-- A Henneberg `0`-extension on `a ≠ b` increases the edge count by `2`. -/
theorem natCard_edgeSet_hennebergZeroExt [Finite ι] (G : SimpleGraph ι) {a b : ι} (hab : a ≠ b) :
    Nat.card (G.hennebergZeroExt a b).edgeSet = Nat.card G.edgeSet + 2 := by
  let _ : Fintype ι := Fintype.ofFinite ι
  classical
  rw [card_edgeSet_option_univ (G.hennebergZeroExt a b) G (fun _ _ ↦ Iff.rfl),
    Nat.card_eq_fintype_card, card_edgeSet,
    show (Finset.univ.filter fun u : ι ↦ (G.hennebergZeroExt a b).Adj none (some u)) = {a, b}
      by ext; simp, Finset.card_pair hab]

/-- A Henneberg `0`-extension on `a ≠ b` is `(2, 3)`-sparse iff `G` is `(2, 3)`-sparse. -/
theorem isLamanSparse_hennebergZeroExt_iff [Finite ι] (G : SimpleGraph ι) {a b : ι} (hab : a ≠ b) :
    (G.hennebergZeroExt a b).IsLamanSparse ↔ G.IsLamanSparse := by
  let _ : Fintype ι := Fintype.ofFinite ι
  classical
  refine ⟨fun hH S₀ hS₀ ↦ ?_, fun hG ↦ isLamanSparse_option_of_induce_bound
    (G.hennebergZeroExt a b) hG le_rfl (fun _ _ ↦ Iff.rfl) fun S₀ _ ↦ ?_⟩
  · let S : Finset (Option ι) := S₀.map ⟨Option.some, Option.some_injective ι⟩
    have h := hH S ((Finset.card_map _).symm ▸ hS₀)
    rw [Nat.card_eq_fintype_card, card_edgeSet,
      card_edgeFinset_induce_option (G.hennebergZeroExt a b) G (fun _ _ ↦ Iff.rfl) S] at h
    simp only [show (none : Option ι) ∉ S by simp [S], ↓reduceIte, add_zero] at h
    rw [show (Finset.univ.filter fun u : ι ↦ some u ∈ S) = S₀ by ext; simp [S],
      Finset.card_map] at h
    rwa [Nat.card_eq_fintype_card, card_edgeSet]
  · have hsub : (S₀.filter fun u ↦ (G.hennebergZeroExt a b).Adj none (some u)) ⊆ {a, b} := by
      intro u hu; have hadj := (Finset.mem_filter.mp hu).2
      rw [hennebergZeroExt_adj_none_some] at hadj; simp [hadj]
    have hle2 : (S₀.filter fun u ↦ (G.hennebergZeroExt a b).Adj none (some u)).card ≤ 2 :=
      (Finset.card_le_card hsub).trans (by simp [Finset.card_pair hab])
    rw [card_edgeSet]; omega

/-- On `|ι| ≥ 2` vertices, a Henneberg `0`-extension on `a ≠ b` is Laman iff `G` is Laman. -/
theorem isLamanGraph_hennebergZeroExt_iff [Fintype ι] (G : SimpleGraph ι)
    (hcard : 2 ≤ Fintype.card ι) {a b : ι} (hab : a ≠ b) :
    (G.hennebergZeroExt a b).IsLamanGraph ↔ G.IsLamanGraph := by
  rw [isLamanGraph_iff, isLamanGraph_iff, isLamanSparse_hennebergZeroExt_iff G hab,
    natCard_edgeSet_hennebergZeroExt G hab, Fintype.card_option]
  exact ⟨fun ⟨_, hs, he⟩ ↦ ⟨hcard, hs, by omega⟩, fun ⟨_, hs, he⟩ ↦ ⟨by omega, hs, by omega⟩⟩

/-- A Henneberg `1`-extension splitting `G.Adj a b` with `a, b, c` distinct adds `2` edges. -/
theorem natCard_edgeSet_hennebergOneExt [Finite ι] (G : SimpleGraph ι) {a b c : ι}
    (hab : G.Adj a b) (hac : a ≠ c) (hbc : b ≠ c) :
    Nat.card (G.hennebergOneExt a b c).edgeSet = Nat.card G.edgeSet + 2 := by
  let _ : Fintype ι := Fintype.ofFinite ι
  classical
  set G' := G.deleteEdges ({s(a, b)} : Set (Sym2 ι))
  have hadj : ∀ u v : ι, (G.hennebergOneExt a b c).Adj (some u) (some v) ↔ G'.Adj u v := fun u v ↦
    by rw [hennebergOneExt_adj_some_some, deleteEdges_adj, Set.mem_singleton_iff]
  rw [card_edgeSet_option_univ (G.hennebergOneExt a b c) G' hadj,
    Nat.card_eq_fintype_card, card_edgeSet,
    show (Finset.univ.filter fun u : ι ↦ (G.hennebergOneExt a b c).Adj none (some u)) = {a, b, c}
      by ext; simp,
    show ({a, b, c} : Finset ι).card = 3 by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]; simp [hab.ne, hac]]
  have heq : G'.edgeFinset = G.edgeFinset.erase s(a, b) := by
    ext e; simp [G', edgeSet_deleteEdges, Finset.mem_erase, and_comm]
  have hG' := Finset.card_erase_add_one (G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hab))
  rw [← heq] at hG'; omega

/-- Henneberg `1`-extensions on pairwise distinct `a, b, c` with `G.Adj a b` preserve
`(2, 3)`-sparsity. -/
theorem IsLamanSparse.hennebergOneExt [Finite ι] {G : SimpleGraph ι} (hG : G.IsLamanSparse)
    {a b c : ι} (hab : G.Adj a b) (hac : a ≠ c) (hbc : b ≠ c) :
    (G.hennebergOneExt a b c).IsLamanSparse := by
  let _ : Fintype ι := Fintype.ofFinite ι
  classical
  set G' := G.deleteEdges ({s(a, b)} : Set (Sym2 ι))
  have hadj : ∀ u v : ι, (G.hennebergOneExt a b c).Adj (some u) (some v) ↔ G'.Adj u v := fun u v ↦
    by rw [hennebergOneExt_adj_some_some, deleteEdges_adj, Set.mem_singleton_iff]
  refine isLamanSparse_option_of_induce_bound (G₀ := G') (G.hennebergOneExt a b c) hG
    (G.deleteEdges_le _) hadj fun S₀ _ ↦ ?_
  have hsub_G' : G'.induce (S₀ : Set ι) ≤ G.induce (S₀ : Set ι) := fun _ _ h ↦ G.deleteEdges_le _ h
  have hle_G' := Finset.card_le_card (edgeFinset_mono hsub_G')
  set N := S₀.filter fun u ↦ (G.hennebergOneExt a b c).Adj none (some u)
  have hN_sub : N ⊆ {a, b, c} := fun u hu ↦ by
    have hadj_u := (Finset.mem_filter.mp hu).2
    rw [hennebergOneExt_adj_none_some] at hadj_u; simp [hadj_u]
  have h3 : ({a, b, c} : Finset ι).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]; simp [hab.ne, hac]
  by_cases hN_eq : N = {a, b, c}
  · have haS₀ : a ∈ S₀ := (Finset.mem_filter.mp (hN_eq ▸ by simp : a ∈ N)).1
    have hbS₀ : b ∈ S₀ := (Finset.mem_filter.mp (hN_eq ▸ by simp : b ∈ N)).1
    let e_ab : Sym2 (S₀ : Set ι) := s(⟨a, haS₀⟩, ⟨b, hbS₀⟩)
    have he_not : e_ab ∉ (G'.induce (S₀ : Set ι)).edgeFinset := by
      rw [mem_edgeFinset]; simp [e_ab, G']
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_of_subset (edgeFinset_mono hsub_G') |>.mpr
      ⟨e_ab, mem_edgeFinset.mpr hab, he_not⟩)
    rw [card_edgeSet, card_edgeSet, hN_eq, h3]; omega
  · have hN_lt := h3 ▸ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hN_sub, hN_eq⟩)
    rw [card_edgeSet, card_edgeSet]; omega

/-- Henneberg `1`-extensions on distinct `a, b, c` with `G.Adj a b` preserve Laman tightness. -/
theorem IsLamanGraph.hennebergOneExt [Fintype ι] {G : SimpleGraph ι} (hG : G.IsLamanGraph)
    {a b c : ι} (hab : G.Adj a b) (hac : a ≠ c) (hbc : b ≠ c) :
    (G.hennebergOneExt a b c).IsLamanGraph := by
  obtain ⟨hcard, hsparse, hedge⟩ := hG
  refine ⟨by rw [Fintype.card_option]; omega, hsparse.hennebergOneExt hab hac hbc, ?_⟩
  rw [natCard_edgeSet_hennebergOneExt G hab hac hbc, Fintype.card_option]; omega
end HennebergPreservation
end LamanCombinatorics
end SimpleGraph
namespace EuclideanGeometry
section MaxwellBound
/-- Simultaneous sign reversal of both arguments in a real inner product of differences. -/
theorem inner_sub_neg_swap {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y z t : V} : ⟪x - y, z - t⟫_ℝ = ⟪y - x, t - z⟫_ℝ := by
  rw [show x - y = -(y - x) by abel, show z - t = -(t - z) by abel,
    inner_neg_left, inner_neg_right, neg_neg]

/-- Canonical undirected edge-row functional `(ι → V) →ₗ[ℝ] ℝ` of `R_{G, p}` at `e ∈ Sym2 ι`,
sending `u` to `⟪p i - p j, u i - u j⟫_ℝ` for `e = s(i, j)`. -/
def undirectedRigidityRow {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (p : ι → V) (e : Sym2 ι) : (ι → V) →ₗ[ℝ] ℝ where
  toFun u := Sym2.lift ⟨fun i j ↦ ⟪p i - p j, u i - u j⟫_ℝ, fun _ _ ↦ inner_sub_neg_swap⟩ e
  map_add' u₁ u₂ := by
    induction e using Sym2.inductionOn with | _ i j =>
      simp only [Sym2.lift_mk, Pi.add_apply]; rw [show (u₁ i + u₂ i) - (u₁ j + u₂ j) =
        (u₁ i - u₁ j) + (u₂ i - u₂ j) by abel, inner_add_right]
  map_smul' c u := by
    induction e using Sym2.inductionOn with | _ i j =>
      simp only [Sym2.lift_mk, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
      rw [← smul_sub, real_inner_smul_right]

/-- Definitional unfolding of `EuclideanGeometry.undirectedRigidityRow`. -/
theorem undirectedRigidityRow_def {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (p : ι → V) (e : Sym2 ι) (u : ι → V) : undirectedRigidityRow p e u =
      Sym2.lift ⟨fun i j ↦ ⟪p i - p j, u i - u j⟫_ℝ, fun _ _ ↦ inner_sub_neg_swap⟩ e := rfl

/-- Evaluation of `EuclideanGeometry.undirectedRigidityRow` on an unordered edge `s(i, j)`. -/
@[simp, grind =] theorem undirectedRigidityRow_mk {ι V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (p : ι → V) (i j : ι) (u : ι → V) :
    undirectedRigidityRow p s(i, j) u = ⟪p i - p j, u i - u j⟫_ℝ := rfl

private noncomputable def rangeRigidityEquivUndirected {ι V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (G : SimpleGraph ι) (p : ι → V) :
    LinearMap.range (asimowRothRigidityMap G p) ≃ₗ[ℝ]
      LinearMap.range (LinearMap.pi fun e : G.edgeSet ↦ undirectedRigidityRow p e.val) := by
  have hker : LinearMap.ker (asimowRothRigidityMap G p) =
      LinearMap.ker (LinearMap.pi fun e : G.edgeSet ↦ undirectedRigidityRow p e.val) := by
    ext u; simp only [LinearMap.mem_ker, funext_iff, asimowRothRigidityMap_apply,
      LinearMap.pi_apply, Pi.zero_apply, Subtype.forall, Prod.forall, Sym2.forall,
      SimpleGraph.mem_edgeSet, undirectedRigidityRow_mk]
  exact (asimowRothRigidityMap G p).quotKerEquivRange.symm.trans
    ((Submodule.quotEquivOfEq _ _ hker).trans
      (LinearMap.pi fun e : G.edgeSet ↦ undirectedRigidityRow p e.val).quotKerEquivRange)

/-- For any finite simple graph `G` on `ι` and configuration `p : ι → V` in a real inner product
space, the rank of the Asimow--Roth rigidity operator `R_{G, p}` is at most `|E_G|`. -/
theorem finrank_range_asimowRothRigidityMap_le_card_edgeSet {ι V : Type*} [Finite ι]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (G : SimpleGraph ι) (p : ι → V) :
    Module.finrank ℝ (LinearMap.range (asimowRothRigidityMap G p)) ≤ Nat.card G.edgeSet := by
  let _ : Fintype ι := Fintype.ofFinite ι
  classical
  rw [(rangeRigidityEquivUndirected G p).finrank_eq, Nat.card_eq_fintype_card,
    ← Module.finrank_fintype_fun_eq_card ℝ]
  exact Submodule.finrank_le _

/-- Decidable-adjacency specialization bounding `rank(R_{G, p})` by `G.edgeFinset.card`. -/
theorem finrank_range_asimowRothRigidityMap_le_card_edgeFinset {ι V : Type*} [Fintype ι]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (G : SimpleGraph ι) [DecidableRel G.Adj]
    (p : ι → V) :
    Module.finrank ℝ (LinearMap.range (asimowRothRigidityMap G p)) ≤ G.edgeFinset.card := by
  classical rw [← G.card_edgeSet, ← Nat.card_eq_fintype_card]
  exact finrank_range_asimowRothRigidityMap_le_card_edgeSet G p

/-- The rank of `R_{G, p}` equals `|E_G|` iff the undirected edge rows of `R_{G, p}` are
`ℝ`-linearly independent. -/
theorem finrank_range_asimowRothRigidityMap_eq_card_edgeSet_iff {ι V : Type*} [Finite ι]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (G : SimpleGraph ι) (p : ι → V) :
    Module.finrank ℝ (LinearMap.range (asimowRothRigidityMap G p)) = Nat.card G.edgeSet ↔
      LinearIndependent ℝ (fun e : G.edgeSet ↦ undirectedRigidityRow p e.val) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  classical
  let R₀ := LinearMap.pi fun e : G.edgeSet ↦ undirectedRigidityRow p e.val
  rw [(rangeRigidityEquivUndirected G p).finrank_eq, Nat.card_eq_fintype_card]
  refine ⟨fun h ↦ Fintype.linearIndependent_iff.mpr fun g hg e ↦ ?_, fun hli ↦ ?_⟩
  · have htop : LinearMap.range R₀ = ⊤ :=
      Submodule.eq_top_of_finrank_eq (h.trans (Module.finrank_fintype_fun_eq_card ℝ).symm)
    obtain ⟨u, hu⟩ := LinearMap.range_eq_top.mp htop (Pi.single e 1)
    have h0 := congrArg (fun φ : (ι → V) →ₗ[ℝ] ℝ ↦ φ u) hg
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.zero_apply] at h0
    have h1 : ∑ i : G.edgeSet, g i * undirectedRigidityRow p i.val u = g e := by
      rw [Finset.sum_eq_single e (fun i _ hie ↦ by
        rw [show undirectedRigidityRow p i.val u = R₀ u i from rfl, hu,
          Pi.single_eq_of_ne hie, mul_zero]) (fun he ↦ (he (Finset.mem_univ e)).elim)]
      rw [show undirectedRigidityRow p e.val u = R₀ u e from rfl, hu, Pi.single_eq_same, mul_one]
    exact h1.symm.trans h0
  · let f₀ : G.edgeSet → (LinearMap.range R₀ →ₗ[ℝ] ℝ) :=
      fun e ↦ (LinearMap.proj e).domRestrict (LinearMap.range R₀)
    let pull : (LinearMap.range R₀ →ₗ[ℝ] ℝ) →ₗ[ℝ] ((ι → V) →ₗ[ℝ] ℝ) :=
      { toFun := fun ψ ↦ ψ.comp R₀.rangeRestrict,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hli₀ : LinearIndependent ℝ f₀ := LinearIndependent.of_comp pull hli
    have hle : Fintype.card G.edgeSet ≤ Module.finrank ℝ (LinearMap.range R₀) :=
      hli₀.fintype_card_le_finrank.trans_eq (Subspace.dual_finrank_eq (K := ℝ))
    exact le_antisymm ((Submodule.finrank_le _).trans_eq (Module.finrank_fintype_fun_eq_card ℝ)) hle

/-- Maxwell's edge lower bound: an affinely spanning infinitesimally rigid finite framework in
`ℝ^d` has at least `|ι| d - d(d + 1)/2` edges. -/
theorem IsInfinitesimallyRigid.card_edgeSet_ge {ι : Type*} [Fintype ι] {d : ℕ}
    {G : SimpleGraph ι} {p : ι → EuclideanSpace ℝ (Fin d)}
    (hp : affineSpan ℝ (Set.range p) = ⊤) (hrig : IsInfinitesimallyRigid G p) :
    Fintype.card ι * d - d * (d + 1) / 2 ≤ Nat.card G.edgeSet :=
  (isInfinitesimallyRigid_iff_finrank_range_eq G hp).mp hrig ▸
    finrank_range_asimowRothRigidityMap_le_card_edgeSet G p

/-- Maxwell equality characterization: for an affinely spanning infinitesimally rigid finite
framework in `ℝ^d`, `|E_G| = |ι| d - d(d + 1)/2` iff the undirected edge rows of `R_{G, p}` are
`ℝ`-linearly independent. -/
theorem IsInfinitesimallyRigid.card_edgeSet_eq_iff {ι : Type*} [Fintype ι] {d : ℕ}
    {G : SimpleGraph ι} {p : ι → EuclideanSpace ℝ (Fin d)}
    (hp : affineSpan ℝ (Set.range p) = ⊤) (hrig : IsInfinitesimallyRigid G p) :
    Nat.card G.edgeSet = Fintype.card ι * d - d * (d + 1) / 2 ↔
      LinearIndependent ℝ (fun e : G.edgeSet ↦ undirectedRigidityRow p e.val) := by
  rw [eq_comm, ← (isInfinitesimallyRigid_iff_finrank_range_eq G hp).mp hrig,
    finrank_range_asimowRothRigidityMap_eq_card_edgeSet_iff]

/-- Planar Maxwell edge lower bound: an affinely spanning infinitesimally rigid finite framework
in `ℝ^2` has at least `2 |ι| - 3` edges. -/
theorem IsInfinitesimallyRigid.card_edgeSet_ge_two_mul_sub_three {ι : Type*} [Fintype ι]
    {G : SimpleGraph ι} {p : ι → EuclideanSpace ℝ (Fin 2)}
    (hp : affineSpan ℝ (Set.range p) = ⊤) (hrig : IsInfinitesimallyRigid G p) :
    2 * Fintype.card ι - 3 ≤ Nat.card G.edgeSet := by
  have h := hrig.card_edgeSet_ge hp; omega
end MaxwellBound
section ExtendConfig
variable {ι V : Type*}

/-- Extension of `p : ι → V` to `Option ι` (`some i ↦ p i`, `none ↦ xStar`). -/
def extendConfig (p : ι → V) (xStar : V) : Option ι → V | some i => p i | none => xStar

/-- Definitional unfolding of `EuclideanGeometry.extendConfig`. -/
theorem extendConfig_def (p : ι → V) (xStar : V) (x : Option ι) :
    extendConfig p xStar x = match x with | some i => p i | none => xStar := rfl

/-- Evaluation of `EuclideanGeometry.extendConfig` on an original vertex `some i`. -/
@[simp, grind =] theorem extendConfig_some (p : ι → V) (xStar : V) (i : ι) :
    extendConfig p xStar (some i) = p i := rfl

/-- Evaluation of `EuclideanGeometry.extendConfig` on the newly adjoined vertex `none`. -/
@[simp, grind =] theorem extendConfig_none (p : ι → V) (xStar : V) :
    extendConfig p xStar none = xStar := rfl
end ExtendConfig
section CollinearityBridges
/-- Three points `a, b, c` in a real vector space are non-collinear iff `c - a` and `c - b` are
`ℝ`-linearly independent. -/
theorem not_collinear_iff_linearIndependent_sub {V : Type*} [AddCommGroup V] [Module ℝ V]
    {a b c : V} : ¬ Collinear ℝ ({a, b, c} : Set V) ↔ LinearIndependent ℝ ![c - a, c - b] := by
  rw [show ({a, b, c} : Set V) = {c, a, b} by grind, ← affineIndependent_iff_not_collinear_set,
    affineIndependent_iff_linearIndependent_vsub ℝ ![c, a, b] 0]
  let e : Fin 2 ≃ {x : Fin 3 // x ≠ 0} :=
    { toFun := ![⟨1, by decide⟩, ⟨2, by decide⟩], invFun := fun | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 1,
      left_inv := fun i ↦ by fin_cases i <;> rfl,
      right_inv := fun ⟨x, _⟩ ↦ by fin_cases x <;> first | contradiction | rfl }
  rw [← linearIndependent_equiv e, show ((fun i : {x : Fin 3 // x ≠ 0} ↦ ![c, a, b] i.val -ᵥ
    ![c, a, b] 0) ∘ e) = ![a - c, b - c] by ext i; fin_cases i <;> rfl,
    LinearIndependent.pair_iff, LinearIndependent.pair_iff]
  exact ⟨fun h s t hst ↦ h (-s) (-t) (by convert hst using 1; module) |>.imp neg_eq_zero.mp
    neg_eq_zero.mp, fun h s t hst ↦ h (-s) (-t) (by convert hst using 1; module) |>.imp
    neg_eq_zero.mp neg_eq_zero.mp⟩

/-- For any scalar `t : ℝ`, `a, b, c` are non-collinear iff `b - a` and
`AffineMap.lineMap a b t - c` are `ℝ`-linearly independent. -/
theorem not_collinear_iff_linearIndependent_lineMap {V : Type*} [AddCommGroup V] [Module ℝ V]
    {a b c : V} (t : ℝ) : ¬ Collinear ℝ ({a, b, c} : Set V) ↔
      LinearIndependent ℝ ![b - a, AffineMap.lineMap a b t - c] := by
  rw [not_collinear_iff_linearIndependent_sub, LinearIndependent.pair_iff,
    LinearIndependent.pair_iff, AffineMap.lineMap_apply_module]
  refine ⟨fun h s r hsr ↦ ?_, fun h s r hsr ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := h (s + r * (t - 1)) (-s - r * t) (by convert hsr using 1; module)
    have hr : r = 0 := by linarith
    exact ⟨by rw [hr] at h2; linarith, hr⟩
  · obtain ⟨h1, h2⟩ := h (-r + t * (s + r)) (-(s + r)) (by convert hsr using 1; module)
    have hsum : s + r = 0 := neg_eq_zero.mp h2
    have hr : r = 0 := by rw [hsum, mul_zero, add_zero] at h1; linarith
    exact ⟨by linarith, hr⟩
end CollinearityBridges
section PlanarHennebergRigidity
/-- Any two linearly independent vectors in `ℝ^2` uniquely determine a vector by its inner
products with them. -/
theorem existsUnique_inner_eq_of_linearIndependent_fin2 {v₁ v₂ : EuclideanSpace ℝ (Fin 2)}
    (hli : LinearIndependent ℝ ![v₁, v₂]) (r₁ r₂ : ℝ) :
    ∃! w : EuclideanSpace ℝ (Fin 2), ⟪v₁, w⟫_ℝ = r₁ ∧ ⟪v₂, w⟫_ℝ = r₂ := by
  have hspan : Submodule.span ℝ (Set.range ![v₁, v₂]) = ⊤ := Submodule.eq_top_of_finrank_eq
    (by rw [finrank_span_eq_card hli, Fintype.card_fin, finrank_euclideanSpace_fin])
  let Φ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun w j ↦ ⟪![v₁, v₂] j, w⟫_ℝ,
      map_add' := fun _ _ ↦ by ext j; simp [inner_add_right],
      map_smul' := fun _ _ ↦ by ext j; simp [real_inner_smul_right] }
  have hinj : Function.Injective Φ := (injective_iff_map_eq_zero Φ).mpr fun w hw ↦
    have hmem : ∀ z ∈ Submodule.span ℝ (Set.range ![v₁, v₂]), ⟪z, w⟫_ℝ = 0 := fun z hz ↦
      Submodule.span_induction (fun _ ⟨j, hj⟩ ↦ hj ▸ congr_fun hw j) (by simp)
        (fun _ _ _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
        (fun _ _ _ hx ↦ by rw [real_inner_smul_left, hx, mul_zero]) hz
    inner_self_eq_zero.mp (hmem w (hspan ▸ Submodule.mem_top))
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = Module.finrank ℝ (Fin 2 → ℝ) := by
    rw [finrank_euclideanSpace_fin, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  obtain ⟨w, hw, hw_uniq⟩ := Function.Bijective.existsUnique
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩ ![r₁, r₂]
  exact ⟨w, ⟨congr_fun hw 0, congr_fun hw 1⟩, fun w' ⟨h1, h2⟩ ↦ hw_uniq w'
    (by ext j; fin_cases j <;> assumption)⟩

/-- Unique planar vector `w ∈ ℝ^2` solving `⟪v₁, w⟫ = r₁` and `⟪v₂, w⟫ = r₂` for linearly
independent `v₁, v₂ ∈ ℝ^2`. -/
noncomputable def solvePlanarPair {v₁ v₂ : EuclideanSpace ℝ (Fin 2)}
    (hli : LinearIndependent ℝ ![v₁, v₂]) (r₁ r₂ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (existsUnique_inner_eq_of_linearIndependent_fin2 hli r₁ r₂).choose

private lemma solvePlanarPair_spec {v₁ v₂ : EuclideanSpace ℝ (Fin 2)}
    (hli : LinearIndependent ℝ ![v₁, v₂]) (r₁ r₂ : ℝ) :
    ⟪v₁, solvePlanarPair hli r₁ r₂⟫_ℝ = r₁ ∧ ⟪v₂, solvePlanarPair hli r₁ r₂⟫_ℝ = r₂ :=
  (existsUnique_inner_eq_of_linearIndependent_fin2 hli r₁ r₂).choose_spec.1

private lemma eq_solvePlanarPair {v₁ v₂ w : EuclideanSpace ℝ (Fin 2)}
    (hli : LinearIndependent ℝ ![v₁, v₂]) {r₁ r₂ : ℝ}
    (h1 : ⟪v₁, w⟫_ℝ = r₁) (h2 : ⟪v₂, w⟫_ℝ = r₂) : w = solvePlanarPair hli r₁ r₂ :=
  (existsUnique_inner_eq_of_linearIndependent_fin2 hli r₁ r₂).choose_spec.2 w ⟨h1, h2⟩
section ZeroExtRigidity
variable {ι : Type*} (G : SimpleGraph ι) (p : ι → EuclideanSpace ℝ (Fin 2))
  {a b : ι} {xStar : EuclideanSpace ℝ (Fin 2)}

/-- Restricting velocities from `Option ι` to `ι` induces an `ℝ`-linear isomorphism between
`ker(R_{G^{+0}_{a, b}, extendConfig p xStar})` and `ker(R_{G, p})` when `xStar - p a` and
`xStar - p b` are linearly independent in `ℝ^2`. -/
noncomputable def kerHennebergZeroExtLinearEquiv
    (hli : LinearIndependent ℝ ![xStar - p a, xStar - p b]) :
    LinearMap.ker (asimowRothRigidityMap (G.hennebergZeroExt a b) (extendConfig p xStar)) ≃ₗ[ℝ]
      LinearMap.ker (asimowRothRigidityMap G p) where
  toFun uStar := ⟨fun i ↦ uStar.val (some i), by
    rw [← infinitesimalFlexSubmodule_def, mem_infinitesimalFlexSubmodule_iff]
    exact fun i j hij ↦ (mem_infinitesimalFlexSubmodule_iff (G := G.hennebergZeroExt a b)
      (p := extendConfig p xStar)).mp uStar.property (some i) (some j) hij⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun u := ⟨extendConfig u.val
    (solvePlanarPair hli ⟪xStar - p a, u.val a⟫_ℝ ⟪xStar - p b, u.val b⟫_ℝ), by
    rw [← infinitesimalFlexSubmodule_def, mem_infinitesimalFlexSubmodule_iff]
    have hu := (mem_infinitesimalFlexSubmodule_iff (G := G) (p := p)).mp u.property
    obtain ⟨hs1, hs2⟩ := solvePlanarPair_spec hli ⟪xStar - p a, u.val a⟫_ℝ ⟪xStar - p b, u.val b⟫_ℝ
    intro x y hxy; rcases x with _ | x₀ <;> rcases y with _ | y₀
    · exact hxy.elim
    · rcases hxy with rfl | rfl <;>
        simp only [extendConfig_none, extendConfig_some, inner_sub_right, hs1, hs2, sub_self]
    · rw [extendConfig_some, extendConfig_none, extendConfig_some, extendConfig_none,
        inner_sub_neg_swap]
      rcases hxy with rfl | rfl <;> simp only [inner_sub_right, hs1, hs2, sub_self]
    · exact hu x₀ y₀ hxy⟩
  left_inv uStar := by
    apply Subtype.ext
    have hu := (mem_infinitesimalFlexSubmodule_iff (G := G.hennebergZeroExt a b)
      (p := extendConfig p xStar)).mp uStar.property
    have ha : ⟪xStar - p a, uStar.val none - uStar.val (some a)⟫_ℝ = 0 :=
        hu none (some a) (Or.inl rfl)
    have hb : ⟪xStar - p b, uStar.val none - uStar.val (some b)⟫_ℝ = 0 :=
        hu none (some b) (Or.inr rfl)
    rw [inner_sub_right, sub_eq_zero] at ha hb
    exact funext fun | none => (eq_solvePlanarPair hli ha hb).symm | some _ => rfl
  right_inv _ := Subtype.ext rfl

/-- Unfolding of the forward map of `EuclideanGeometry.kerHennebergZeroExtLinearEquiv`. -/
theorem kerHennebergZeroExtLinearEquiv_def (hli : LinearIndependent ℝ ![xStar - p a, xStar - p b])
    (uStar : LinearMap.ker (asimowRothRigidityMap (G.hennebergZeroExt a b)
      (extendConfig p xStar))) :
    (kerHennebergZeroExtLinearEquiv G p hli uStar : ι → _) = fun i ↦ uStar.val (some i) := rfl

/-- Vertex evaluation of the forward map of `EuclideanGeometry.kerHennebergZeroExtLinearEquiv`. -/
@[simp, grind =] theorem kerHennebergZeroExtLinearEquiv_apply
    (hli : LinearIndependent ℝ ![xStar - p a, xStar - p b])
    (uStar : LinearMap.ker (asimowRothRigidityMap (G.hennebergZeroExt a b)
      (extendConfig p xStar))) (i : ι) :
    (kerHennebergZeroExtLinearEquiv G p hli uStar : ι → _) i = uStar.val (some i) := rfl

/-- Evaluation of `(kerHennebergZeroExtLinearEquiv G p hli).symm` on an original vertex `some i`. -/
@[simp, grind =] theorem kerHennebergZeroExtLinearEquiv_symm_apply_some
    (hli : LinearIndependent ℝ ![xStar - p a, xStar - p b])
    (u : LinearMap.ker (asimowRothRigidityMap G p)) (i : ι) :
    ((kerHennebergZeroExtLinearEquiv G p hli).symm u : Option ι → _) (some i) = u.val i := rfl

/-- Evaluation of `(kerHennebergZeroExtLinearEquiv G p hli).symm` on the newly added vertex
`none`. -/
@[simp, grind =] theorem kerHennebergZeroExtLinearEquiv_symm_apply_none
    (hli : LinearIndependent ℝ ![xStar - p a, xStar - p b])
    (u : LinearMap.ker (asimowRothRigidityMap G p)) :
    ((kerHennebergZeroExtLinearEquiv G p hli).symm u : Option ι → _) none =
      solvePlanarPair hli ⟪xStar - p a, u.val a⟫_ℝ ⟪xStar - p b, u.val b⟫_ℝ := rfl

end ZeroExtRigidity
/-- Rank formula for a non-collinear planar Henneberg `0`-extension:
`rank(R_{G^{+0}_{a, b}, p_⋆}) = rank(R_{G, p}) + 2`. -/
theorem finrank_range_asimowRothRigidityMap_hennebergZeroExt {ι : Type*} [Finite ι]
    (G : SimpleGraph ι) (p : ι → EuclideanSpace ℝ (Fin 2)) {a b : ι}
    {xStar : EuclideanSpace ℝ (Fin 2)} (hli : LinearIndependent ℝ ![xStar - p a, xStar - p b]) :
    Module.finrank ℝ
      (LinearMap.range (asimowRothRigidityMap (G.hennebergZeroExt a b) (extendConfig p xStar))) =
      Module.finrank ℝ (LinearMap.range (asimowRothRigidityMap G p)) + 2 := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hker := (kerHennebergZeroExtLinearEquiv G p hli).finrank_eq
  have hrn1 := LinearMap.finrank_range_add_finrank_ker (asimowRothRigidityMap G p)
  have hrn2 := LinearMap.finrank_range_add_finrank_ker
    (asimowRothRigidityMap (G.hennebergZeroExt a b) (extendConfig p xStar))
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    finrank_euclideanSpace_fin] at hrn1 hrn2
  rw [Fintype.card_option] at hrn2; omega
section ZeroExtRigidityIff
variable {ι : Type*} (G : SimpleGraph ι) (p : ι → EuclideanSpace ℝ (Fin 2))
  {a b : ι} {xStar : EuclideanSpace ℝ (Fin 2)}

/-- Planar Henneberg `0`-extension rigidity equivalence when `xStar - p a` and `xStar - p b` are
linearly independent in `ℝ^2`. -/
theorem isInfinitesimallyRigid_hennebergZeroExt_iff
    (hli : LinearIndependent ℝ ![xStar - p a, xStar - p b]) :
    IsInfinitesimallyRigid (G.hennebergZeroExt a b) (extendConfig p xStar) ↔
      IsInfinitesimallyRigid G p := by
  rw [isInfinitesimallyRigid_iff, isInfinitesimallyRigid_iff]; constructor <;> intro hrig
  · refine le_antisymm (fun u hu ↦ ?_) (trivialFlexSubmodule_le_ker_asimowRothRigidityMap G p)
    let uStar := (kerHennebergZeroExtLinearEquiv G p hli).symm ⟨u, hu⟩
    have htriv : uStar.val ∈ trivialFlexSubmodule (extendConfig p xStar) := hrig ▸ uStar.property
    obtain ⟨v, hv, hv_eq⟩ := mem_trivialFlexSubmodule_iff.mp htriv
    exact mem_trivialFlexSubmodule_iff.mpr ⟨v, hv, funext fun i ↦ congr_fun hv_eq (some i)⟩
  · refine le_antisymm (fun uStar huStar ↦ ?_)
      (trivialFlexSubmodule_le_ker_asimowRothRigidityMap _ _)
    let u := kerHennebergZeroExtLinearEquiv G p hli ⟨uStar, huStar⟩
    have htriv : u.val ∈ trivialFlexSubmodule p := hrig ▸ u.property
    obtain ⟨v, hv, hv_eq⟩ := mem_trivialFlexSubmodule_iff.mp htriv
    have hvStar_mem : v ∘ extendConfig p xStar ∈
        LinearMap.ker (asimowRothRigidityMap (G.hennebergZeroExt a b) (extendConfig p xStar)) :=
      trivialFlexSubmodule_le_ker_asimowRothRigidityMap _ _ ⟨v, hv, rfl⟩
    exact mem_trivialFlexSubmodule_iff.mpr ⟨v, hv, congrArg Subtype.val <|
      (kerHennebergZeroExtLinearEquiv G p hli).injective
        (Subtype.ext (funext fun i ↦ congr_fun hv_eq i) :
          kerHennebergZeroExtLinearEquiv G p hli ⟨v ∘ extendConfig p xStar, hvStar_mem⟩ = u)⟩

/-- Non-collinearity form of planar Henneberg `0`-extension infinitesimal rigidity. -/
theorem isInfinitesimallyRigid_hennebergZeroExt_iff_of_not_collinear
    (hnc : ¬ Collinear ℝ ({p a, p b, xStar} : Set (EuclideanSpace ℝ (Fin 2)))) :
    IsInfinitesimallyRigid (G.hennebergZeroExt a b) (extendConfig p xStar) ↔
      IsInfinitesimallyRigid G p :=
  isInfinitesimallyRigid_hennebergZeroExt_iff G p (not_collinear_iff_linearIndependent_sub.mp hnc)
end ZeroExtRigidityIff
/-- Planar Henneberg `1`-extension collinear-split rigidity for `t ∉ {0, 1}` when `p b - p a`
and `AffineMap.lineMap (p a) (p b) t - p c` are linearly independent in `ℝ^2`. -/
theorem IsInfinitesimallyRigid.hennebergOneExt_lineMap {ι : Type*} {G : SimpleGraph ι}
    {p : ι → EuclideanSpace ℝ (Fin 2)} (hrig : IsInfinitesimallyRigid G p)
    (a b c : ι) {t : ℝ} (ht0 : t ≠ 0) (ht1 : t ≠ 1)
    (hli : LinearIndependent ℝ ![p b - p a, AffineMap.lineMap (p a) (p b) t - p c]) :
    IsInfinitesimallyRigid (G.hennebergOneExt a b c)
      (extendConfig p (AffineMap.lineMap (p a) (p b) t)) := by
  let xStar := AffineMap.lineMap (p a) (p b) t
  rw [isInfinitesimallyRigid_iff]
  refine le_antisymm (fun uStar huStar ↦ ?_)
    (trivialFlexSubmodule_le_ker_asimowRothRigidityMap _ _)
  have hu := (mem_infinitesimalFlexSubmodule_iff (G := G.hennebergOneExt a b c)
    (p := extendConfig p xStar)).mp huStar
  have hxa : xStar - p a = t • (p b - p a) := by
    simp only [xStar, AffineMap.lineMap_apply_module]; module
  have hxb : xStar - p b = (t - 1) • (p b - p a) := by
    simp only [xStar, AffineMap.lineMap_apply_module]; module
  have eq_a : ⟪p b - p a, uStar none - uStar (some a)⟫_ℝ = 0 := by
    have h := hu none (some a) (Or.inl rfl)
    simp only [extendConfig_none, extendConfig_some, hxa, real_inner_smul_left] at h
    exact (mul_eq_zero.mp h).resolve_left ht0
  have eq_b : ⟪p b - p a, uStar none - uStar (some b)⟫_ℝ = 0 := by
    have h := hu none (some b) (Or.inr (Or.inl rfl))
    simp only [extendConfig_none, extendConfig_some, hxb, real_inner_smul_left] at h
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr ht1)
  have eq_ab : ⟪p a - p b, uStar (some a) - uStar (some b)⟫_ℝ = 0 := by
    rw [show p a - p b = -(p b - p a) by abel, show uStar (some a) - uStar (some b) =
      (uStar none - uStar (some b)) - (uStar none - uStar (some a)) by abel,
      inner_neg_left, inner_sub_right, eq_b, eq_a, sub_self, neg_zero]
  let u : ι → EuclideanSpace ℝ (Fin 2) := fun i ↦ uStar (some i)
  have hu_ker : u ∈ LinearMap.ker (asimowRothRigidityMap G p) := by
    rw [← infinitesimalFlexSubmodule_def, mem_infinitesimalFlexSubmodule_iff]; intro i j hij
    by_cases hsym : s(i, j) = s(a, b)
    · rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact eq_ab
      · exact inner_sub_neg_swap.trans eq_ab
    · exact hu (some i) (some j) ⟨hij, hsym⟩
  obtain ⟨v, hv, hv_eq⟩ := mem_trivialFlexSubmodule_iff.mp
    ((isInfinitesimallyRigid_iff.mp hrig) ▸ hu_ker)
  have hva : v (p a) = u a := congr_fun hv_eq a
  have hvc : v (p c) = u c := congr_fun hv_eq c
  have hv_a : ⟪p b - p a, v xStar - u a⟫_ℝ = 0 := by
    have h : ⟪v xStar - v (p a), xStar - p a⟫_ℝ = 0 := hv xStar (p a)
    rw [real_inner_comm, hxa, hva, real_inner_smul_left] at h
    exact (mul_eq_zero.mp h).resolve_left ht0
  have eq_c : ⟪xStar - p c, uStar none - u c⟫_ℝ = 0 := hu none (some c) (Or.inr (Or.inr rfl))
  have hv_c : ⟪xStar - p c, v xStar - u c⟫_ℝ = 0 := by
    have h : ⟪v xStar - v (p c), xStar - p c⟫_ℝ = 0 := hv xStar (p c)
    rwa [real_inner_comm, hvc] at h
  rw [inner_sub_right, sub_eq_zero] at eq_a hv_a eq_c hv_c
  have hw := (eq_solvePlanarPair hli hv_a hv_c).trans (eq_solvePlanarPair hli eq_a eq_c).symm
  exact mem_trivialFlexSubmodule_iff.mpr
    ⟨v, hv, funext fun | none => hw | some i => congr_fun hv_eq i⟩

/-- Non-collinearity form of planar Henneberg `1`-extension collinear-split rigidity. -/
theorem IsInfinitesimallyRigid.hennebergOneExt_lineMap_of_not_collinear {ι : Type*}
    {G : SimpleGraph ι} {p : ι → EuclideanSpace ℝ (Fin 2)} (hrig : IsInfinitesimallyRigid G p)
    (a b c : ι) {t : ℝ} (ht0 : t ≠ 0) (ht1 : t ≠ 1)
    (hnc : ¬ Collinear ℝ ({p a, p b, p c} : Set (EuclideanSpace ℝ (Fin 2)))) :
    IsInfinitesimallyRigid (G.hennebergOneExt a b c)
      (extendConfig p (AffineMap.lineMap (p a) (p b) t)) :=
  hrig.hennebergOneExt_lineMap a b c ht0 ht1
    ((not_collinear_iff_linearIndependent_lineMap t).mp hnc)
end PlanarHennebergRigidity
section OpennessAndPerturbation
/-- Openness of full affine span in `(ℝ^d)^κ` around an affinely spanning configuration `q₀`. -/
theorem eventually_affineSpan_eq_top {κ : Type*} [Finite κ] {d : ℕ}
    {q₀ : κ → EuclideanSpace ℝ (Fin d)} (hq₀ : affineSpan ℝ (Set.range q₀) = ⊤) :
    ∀ᶠ q in nhds q₀, affineSpan ℝ (Set.range q) = ⊤ := by
  let _ : Fintype κ := Fintype.ofFinite κ
  obtain ⟨s, hs_sub, hs_span, hs_ind⟩ :=
    exists_affineIndependent ℝ (EuclideanSpace ℝ (Fin d)) (Set.range q₀)
  let _ : Fintype s := ((Set.finite_range q₀).subset hs_sub).fintype
  let idx : s → κ := fun x ↦ (hs_sub x.property).choose
  have hfun : (fun x : s ↦ q₀ (idx x)) = Subtype.val :=
      funext fun x ↦ (hs_sub x.property).choose_spec
  have hind₀ : AffineIndependent ℝ (fun x : s ↦ q₀ (idx x)) := hfun.symm ▸ hs_ind
  have hcard : Fintype.card s = Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) + 1 :=
    hind₀.affineSpan_eq_top_iff_card_eq_finrank_add_one.mp
      (by rw [hfun, Subtype.range_coe, hs_span, hq₀])
  have hcont : Continuous (fun (q : κ → EuclideanSpace ℝ (Fin d)) (x : s) ↦ q (idx x)) :=
    continuous_pi fun x ↦ continuous_apply (idx x)
  filter_upwards [(isOpen_setOfPred_affineIndependent.preimage hcont).mem_nhds hind₀] with q hq_ind
  exact eq_top_iff.mpr ((hq_ind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr hcard) ▸
    affineSpan_mono ℝ (Set.range_comp_subset_range idx q))

/-- Openness of full affine span and Asimow--Roth infinitesimal rigidity on `(ℝ^d)^κ`. -/
theorem eventually_affineSpan_eq_top_and_isInfinitesimallyRigid {κ : Type*} [Finite κ] {d : ℕ}
    (H : SimpleGraph κ) {q₀ : κ → EuclideanSpace ℝ (Fin d)}
    (hq₀ : affineSpan ℝ (Set.range q₀) = ⊤) (hrig : IsInfinitesimallyRigid H q₀) :
    ∀ᶠ q in nhds q₀, affineSpan ℝ (Set.range q) = ⊤ ∧ IsInfinitesimallyRigid H q := by
  let _ : Fintype κ := Fintype.ofFinite κ
  classical
  let bDom : Module.Basis (κ × Fin d) ℝ (κ → EuclideanSpace ℝ (Fin d)) :=
    Module.Basis.ofEquivFun <|
      (LinearEquiv.piCongrRight fun _ : κ ↦ (EuclideanSpace.equiv (Fin d) ℝ).toLinearEquiv).trans
        { toFun := Function.uncurry, invFun := Function.curry, left_inv := Function.curry_uncurry,
          right_inv := Function.uncurry_curry, map_add' := fun _ _ ↦ rfl,
          map_smul' := fun _ _ ↦ rfl }
  let bCod := Pi.basisFun ℝ {e : κ × κ // H.Adj e.1 e.2}
  let M (q : κ → EuclideanSpace ℝ (Fin d)) :=
    LinearMap.toMatrix bDom bCod (asimowRothRigidityMap H q)
  have hcont_entry : ∀ e kj, Continuous (fun q ↦ M q e kj) := fun e kj ↦ by
    have hval : ∀ q, M q e kj = ⟪q e.val.1 - q e.val.2, bDom kj e.val.1 - bDom kj e.val.2⟫_ℝ :=
        fun q ↦ by
      dsimp only [M]; rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, asimowRothRigidityMap_apply]
    simp_rw [hval]
    exact Continuous.inner ((continuous_apply e.val.1).sub
        (continuous_apply e.val.2)) continuous_const
  have hrank₀ : Fintype.card κ * d - d * (d + 1) / 2 ≤ (M q₀).rank := by
    rw [LinearMap.rank_toMatrix, (isInfinitesimallyRigid_iff_finrank_range_eq H hq₀).mp hrig]
  obtain ⟨rEmb, cEmb, hdet⟩ := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp hrank₀
  have hcont_det : Continuous (fun q ↦ ((M q).submatrix rEmb cEmb).det) :=
    (continuous_matrix fun m n ↦ hcont_entry (rEmb m) (cEmb n)).matrix_det
  filter_upwards [eventually_affineSpan_eq_top hq₀, hcont_det.continuousAt.eventually_ne hdet]
    with q hqaff hqdet
  refine ⟨hqaff, (isInfinitesimallyRigid_iff_finrank_range_eq H hqaff).mpr ?_⟩
  have hge : Fintype.card κ * d - d * (d + 1) / 2 ≤
      Module.finrank ℝ (LinearMap.range (asimowRothRigidityMap H q)) := by
    rw [← LinearMap.rank_toMatrix (asimowRothRigidityMap H q) bDom bCod]
    exact Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr ⟨rEmb, cEmb, hqdet⟩
  have hrn : Module.finrank ℝ (LinearMap.range (asimowRothRigidityMap H q)) +
      Module.finrank ℝ (LinearMap.ker (asimowRothRigidityMap H q)) = Fintype.card κ * d := by
    rw [LinearMap.finrank_range_add_finrank_ker, Module.finrank_pi_fintype,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, finrank_euclideanSpace_fin]
  have hker : d * (d + 1) / 2 ≤ Module.finrank ℝ (LinearMap.ker (asimowRothRigidityMap H q)) := by
    rw [← finrank_trivialFlexSubmodule_of_affineSpan_eq_top hqaff]
    exact Submodule.finrank_mono (trivialFlexSubmodule_le_ker_asimowRothRigidityMap H q)
  omega

/-- Quantitative `ε`-ball openness of affine spanning and infinitesimal rigidity on `ℝ^d`. -/
theorem exists_ball_affineSpan_eq_top_and_isInfinitesimallyRigid {κ : Type*} [Finite κ] {d : ℕ}
    (H : SimpleGraph κ) {q₀ : κ → EuclideanSpace ℝ (Fin d)}
    (hq₀ : affineSpan ℝ (Set.range q₀) = ⊤) (hrig : IsInfinitesimallyRigid H q₀) :
    ∃ ε > 0, ∀ q : κ → EuclideanSpace ℝ (Fin d), (∀ k : κ, ‖q k - q₀ k‖ < ε) →
      affineSpan ℝ (Set.range q) = ⊤ ∧ IsInfinitesimallyRigid H q := by
  let _ : Fintype κ := Fintype.ofFinite κ
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
    (eventually_affineSpan_eq_top_and_isInfinitesimallyRigid H hq₀ hrig)
  exact ⟨ε, hε, fun q hq ↦ hball ((dist_pi_lt_iff hε).mpr fun k ↦ by
    simpa [dist_eq_norm] using hq k)⟩

private lemma linearIndependent_fin2_iff_det_ne_zero {u v : EuclideanSpace ℝ (Fin 2)} :
    LinearIndependent ℝ ![u, v] ↔ u 0 * v 1 - u 1 * v 0 ≠ 0 := by
  let e := (EuclideanSpace.equiv (Fin 2) ℝ).toLinearEquiv
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ ![u, v] i j
  rw [show u 0 * v 1 - u 1 * v 0 = A.det by simp [A, Matrix.det_fin_two], ← isUnit_iff_ne_zero,
    ← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_row_iff_isUnit,
    show A.row = e ∘ ![u, v] from rfl]
  exact (LinearMap.linearIndependent_iff e.toLinearMap e.ker).symm

private lemma isOpen_not_collinear_fin2 (p₁ p₂ : EuclideanSpace ℝ (Fin 2)) :
    IsOpen {x : EuclideanSpace ℝ (Fin 2) | ¬ Collinear ℝ ({p₁, p₂, x} : Set _)} := by
  rw [show {x : EuclideanSpace ℝ (Fin 2) | ¬ Collinear ℝ ({p₁, p₂, x} : Set _)} =
      (fun x ↦ ![p₁, p₂, x]) ⁻¹' {q : Fin 3 → _ | AffineIndependent ℝ q}
    from Set.ext fun _ ↦ affineIndependent_iff_not_collinear_set.symm]
  exact isOpen_setOfPred_affineIndependent.preimage
    (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)

private lemma dense_not_collinear_fin2 {p₁ p₂ : EuclideanSpace ℝ (Fin 2)} (h12 : p₁ ≠ p₂) :
    Dense {x : EuclideanSpace ℝ (Fin 2) | ¬ Collinear ℝ ({p₁, p₂, x} : Set _)} := by
  rw [Metric.dense_iff]; intro x₀ ε hε
  by_cases h0 : ¬ Collinear ℝ ({p₁, p₂, x₀} : Set (EuclideanSpace ℝ (Fin 2)))
  · exact ⟨x₀, Metric.mem_ball_self hε, h0⟩
  · rw [not_collinear_iff_linearIndependent_sub, linearIndependent_fin2_iff_det_ne_zero,
      not_not] at h0
    let u := p₂ - p₁; let n : EuclideanSpace ℝ (Fin 2) := !₂[-u 1, u 0]
    have hsq_pos : 0 < (u 0) ^ 2 + (u 1) ^ 2 := by
      by_contra! hle
      have h00 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
      have h01 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
      exact sub_ne_zero.mpr h12.symm (by ext i; fin_cases i <;> assumption)
    have hn : 0 < ‖n‖ := norm_pos_iff.mpr fun hn0 ↦ by
      have hn00 : u 1 = 0 := neg_eq_zero.mp (congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hn0)
      have hn01 : u 0 = 0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hn0
      linarith [show (u 0) ^ 2 + (u 1) ^ 2 = 0 by rw [hn00, hn01]; norm_num]
    let δ : ℝ := ε / (2 * ‖n‖); have hδ : 0 < δ := div_pos hε (mul_pos zero_lt_two hn)
    refine ⟨x₀ + δ • n, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le]
      linarith [show δ * ‖n‖ = ε / 2 by dsimp [δ]; field_simp [hn.ne']]
    · rw [Set.mem_ofPred_eq, not_collinear_iff_linearIndependent_sub,
        linearIndependent_fin2_iff_det_ne_zero]
      have hcalc : (x₀ + δ • n - p₁) 0 * (x₀ + δ • n - p₂) 1 -
          (x₀ + δ • n - p₁) 1 * (x₀ + δ • n - p₂) 0 = δ * ((u 0) ^ 2 + (u 1) ^ 2) := by
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, n, u,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 ⊢
        linear_combination h0
      rw [hcalc]; exact mul_ne_zero hδ.ne' hsq_pos.ne'

private lemma affineSpan_extendConfig_eq_top_of_not_collinear {ι : Type*}
    {p : ι → EuclideanSpace ℝ (Fin 2)} {a b c : ι}
    (hnc : ¬ Collinear ℝ ({p a, p b, p c} : Set (EuclideanSpace ℝ (Fin 2))))
    (xStar : EuclideanSpace ℝ (Fin 2)) :
    affineSpan ℝ (Set.range (extendConfig p xStar)) = ⊤ := by
  have htop : affineSpan ℝ (Set.range ![p a, p b, p c]) = ⊤ :=
    (affineIndependent_iff_not_collinear_set.mpr hnc)
      |>.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
      (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])
  refine eq_top_iff.mpr (htop ▸ affineSpan_mono ℝ fun _ ⟨i, hi⟩ ↦ ?_)
  fin_cases i <;> [exact ⟨some a, hi⟩; exact ⟨some b, hi⟩; exact ⟨some c, hi⟩]

/-- General-position perturbation realization of planar Henneberg `1`-extensions on a nonempty
open set `U ⊆ ℝ^2` when `p a, p b, p c` are non-collinear. -/
theorem IsInfinitesimallyRigid.exists_open_generalPosition_hennebergOneExt {ι : Type*} [Finite ι]
    {G : SimpleGraph ι} {p : ι → EuclideanSpace ℝ (Fin 2)} (hrig : IsInfinitesimallyRigid G p)
    (a b c : ι) (hnc : ¬ Collinear ℝ ({p a, p b, p c} : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ U : Set (EuclideanSpace ℝ (Fin 2)), IsOpen U ∧ U.Nonempty ∧ ∀ xStar ∈ U,
      ¬ Collinear ℝ ({p a, p b, xStar} : Set _) ∧ ¬ Collinear ℝ ({p a, p c, xStar} : Set _) ∧
      ¬ Collinear ℝ ({p b, p c, xStar} : Set _) ∧
      IsInfinitesimallyRigid (G.hennebergOneExt a b c) (extendConfig p xStar) := by
  let x₀ := AffineMap.lineMap (p a) (p b) (1 / 2 : ℝ)
  obtain ⟨ε, hε, hball⟩ := exists_ball_affineSpan_eq_top_and_isInfinitesimallyRigid
    (G.hennebergOneExt a b c) (affineSpan_extendConfig_eq_top_of_not_collinear hnc x₀)
    (hrig.hennebergOneExt_lineMap_of_not_collinear a b c (by norm_num) (by norm_num) hnc)
  let ncSet (p₁ p₂ : EuclideanSpace ℝ (Fin 2)) :=
    {x : EuclideanSpace ℝ (Fin 2) | ¬ Collinear ℝ ({p₁, p₂, x} : Set (EuclideanSpace ℝ (Fin 2)))}
  have ho_ab := isOpen_not_collinear_fin2 (p a) (p b)
  have ho_ac := isOpen_not_collinear_fin2 (p a) (p c)
  have ho_bc := isOpen_not_collinear_fin2 (p b) (p c)
  have hd_all : Dense ((ncSet (p a) (p b) ∩ ncSet (p a) (p c)) ∩ ncSet (p b) (p c)) :=
    ((dense_not_collinear_fin2 (ne₁₂_of_not_collinear hnc)).inter_of_isOpen_left
      (dense_not_collinear_fin2 (ne₁₃_of_not_collinear hnc)) ho_ab).inter_of_isOpen_left
      (dense_not_collinear_fin2 (ne₂₃_of_not_collinear hnc)) (ho_ab.inter ho_ac)
  refine ⟨Metric.ball x₀ ε ∩ ((ncSet (p a) (p b) ∩ ncSet (p a) (p c)) ∩ ncSet (p b) (p c)),
    Metric.isOpen_ball.inter ((ho_ab.inter ho_ac).inter ho_bc),
    hd_all.inter_open_nonempty _ Metric.isOpen_ball ⟨x₀, Metric.mem_ball_self hε⟩,
    fun xStar ⟨hx_ball, ⟨⟨hab_nc, hac_nc⟩, hbc_nc⟩⟩ ↦
      ⟨hab_nc, hac_nc, hbc_nc, (hball (extendConfig p xStar) fun k ↦ ?_).2⟩⟩
  cases k with
  | none => simpa [extendConfig, Metric.mem_ball, dist_eq_norm] using hx_ball
  | some _ => simp [extendConfig, hε]
end OpennessAndPerturbation
end EuclideanGeometry
