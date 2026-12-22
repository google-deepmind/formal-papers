module

public import PaperLib.Combinatorics.EdgeColoring.AlternatingFactor

import PaperLib.Combinatorics.EdgeColoring.ClosedAlternatingFactor
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.FinCases

/-!
# Alternating Hamiltonian Cycles in Closed-Alternating Multigraphs

This module formalizes the Contreras-Balbuena–Galeana-Sánchez–Goldfeder theorem (2017) asserting
that every connected closed-alternating 2-edge-colored loopless multigraph with an alternating
cycle factor contains an alternating Hamiltonian cycle, together with base cases,
hypothesis-sharpness counterexamples, and specializations under standard Lean axioms.

## Main declarations

- `Graph.exists_alternatingHamiltonianCycle_of_isClosedAlternating`: theorem of
  Contreras-Balbuena, Galeana-Sánchez, and Goldfeder (2017) for connected closed-alternating
  2-edge-colored loopless multigraphs admitting an alternating cycle factor.
- `Graph.exists_alternatingHamiltonianCycle_of_simple_isClosedAlternating`,
  `Graph.IsClosedAlternating.hasAlternatingHamiltonianCycle_of_isAlternatingCycleFactor`:
  specializations to simple graphs and explicit alternating cycle factors.
- `Graph.exists_alternatingHamiltonianCycle_of_ncard_eq_two`,
  `Graph.exists_fourCycleClosedAlternatingWitness`: base-case and positive witness theorems under
  standard Lean axioms.
- `Graph.not_hasAlternatingHamiltonianCycle_twoDigonUnionGraph`,
  `Graph.not_hasAlternatingHamiltonianCycle_twoDigonBridgeGraph`,
  `Graph.not_hasAlternatingHamiltonianCycle_k3TwoColoredGraph`: sharpness counterexamples under
  standard Lean axioms showing that connectedness, the closed-alternating condition, and the
  existence of an alternating cycle factor are each indispensable.

## References

* Alejandro Contreras-Balbuena, Hortensia Galeana-Sánchez, Ilan A. Goldfeder, *Alternating
  Hamiltonian cycles in $2$-edge-colored multigraphs*, arXiv:1810.04372 (2018) (source licensed
  under CC BY 4.0).
-/

public section

open Set

universe u v

namespace Graph

/-! ### Base cases and positive witnesses under standard Lean axioms -/

section BaseAndWitnesses

/-- Any 2-edge-colored multigraph on 2 vertices admitting an alternating cycle factor contains an
alternating Hamiltonian cycle. -/
theorem exists_alternatingHamiltonianCycle_of_ncard_eq_two {α : Type u} {β : Type v}
    {G : Graph α β} {c : G.TwoEdgeColoring}
    (hcard : V(G).ncard = 2) (hfac : G.HasAlternatingCycleFactor c) :
    G.HasAlternatingHamiltonianCycle c := by
  rw [hasAlternatingCycleFactor_def] at hfac
  obtain ⟨k, x, C, hF⟩ := hfac
  rw [isAlternatingCycleFactor_def] at hF
  obtain ⟨hC, _, hU⟩ := hF
  have hfin : V(G).Finite := by
    rw [← hU]
    exact Set.finite_iUnion fun i ↦ (C i).vertexSet_finite
  have hne : V(G).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hcard
  obtain ⟨v, hv⟩ := hne
  rw [← hU, Set.mem_iUnion] at hv
  obtain ⟨i, _⟩ := hv
  have hsub : (C i).vertexSet ⊆ V(G) := by
    rw [← hU]
    exact Set.subset_iUnion (fun j ↦ (C j).vertexSet) i
  have hle : 2 ≤ (C i).vertexSet.ncard := by
    rw [(hC i).ncard_vertexSet]
    exact (hC i).two_le_length
  have heq : (C i).vertexSet = V(G) :=
    Set.eq_of_subset_of_ncard_le hsub (hcard.symm ▸ hle) hfin
  exact (hasAlternatingHamiltonianCycle_def G c).mpr
    ⟨x i, C i, (Walk.isAlternatingHamiltonianCycle_def (C i) c).mpr ⟨hC i, heq⟩⟩

private def fourCycleSimpleGraph : SimpleGraph (Fin 4) where
  Adj u v := (u.val + 1) % 4 = v.val ∨ (v.val + 1) % 4 = u.val
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

private def fourCycleGraph : Graph (Fin 4) (Sym2 (Fin 4)) :=
  Graph.ofSimpleGraph fourCycleSimpleGraph

private def fourCyclePairColor (u v : Fin 4) : EdgeColor :=
  let a := min u v
  let b := max u v
  if (a = 0 ∧ b = 1) ∨ (a = 2 ∧ b = 3) then .blue else .red

private lemma fourCyclePairColor_symm (u v : Fin 4) :
    fourCyclePairColor u v = fourCyclePairColor v u := by
  simp only [fourCyclePairColor, min_comm u v, max_comm u v]

private def fourCycleColoring : fourCycleGraph.TwoEdgeColoring :=
  fun e ↦ Sym2.lift ⟨fourCyclePairColor, fourCyclePairColor_symm⟩ e.val

private lemma fourCycleGraph_isLink {u v : Fin 4} (hadj : fourCycleSimpleGraph.Adj u v) :
    fourCycleGraph.IsLink s(u, v) u v := by
  rw [fourCycleGraph, Graph.ofSimpleGraph_isLink]
  exact ⟨rfl, (SimpleGraph.mem_edgeSet _).mpr hadj⟩

private lemma fourCycleColoring_isLink {e : Sym2 (Fin 4)} {u v : Fin 4}
    (h : fourCycleGraph.IsLink e u v) :
    fourCycleColoring ⟨e, h.edge_mem⟩ = fourCyclePairColor u v := by
  rw [fourCycleGraph, Graph.ofSimpleGraph_isLink] at h
  rcases h with ⟨rfl, _⟩
  simp [fourCycleColoring]

private lemma fourCycleSimpleGraph_adj_iff {u v : Fin 4} :
    fourCycleSimpleGraph.Adj u v ↔ v = u + 1 ∨ u = v + 1 := by
  have hdef : fourCycleSimpleGraph.Adj u v ↔
      ((u.val + 1) % 4 = v.val ∨ (v.val + 1) % 4 = u.val) := Iff.rfl
  rw [hdef]
  fin_cases u <;> fin_cases v <;> decide

private lemma fourCycle_threePath_closes (x₁ x₂ x₃ x₄ : Fin 4)
    (h₁₂ : fourCycleSimpleGraph.Adj x₁ x₂) (h₂₃ : fourCycleSimpleGraph.Adj x₂ x₃)
    (h₃₄ : fourCycleSimpleGraph.Adj x₃ x₄)
    (hne₁₃ : x₁ ≠ x₃) (hne₁₄ : x₁ ≠ x₄) (hne₂₄ : x₂ ≠ x₄) :
    fourCycleSimpleGraph.Adj x₄ x₁ ∧
      fourCyclePairColor x₃ x₄ ≠ fourCyclePairColor x₄ x₁ ∧
      fourCyclePairColor x₄ x₁ ≠ fourCyclePairColor x₁ x₂ := by
  rw [fourCycleSimpleGraph_adj_iff] at h₁₂ h₂₃ h₃₄ ⊢
  rcases h₁₂ with rfl | rfl
  · rcases h₂₃ with rfl | h23
    · rcases h₃₄ with rfl | h34
      · dsimp only [fourCyclePairColor]
        fin_cases x₁ <;> decide
      · exfalso
        exact hne₂₄ (add_right_cancel h34)
    · exfalso
      exact hne₁₃ (add_right_cancel h23)
  · rcases h₂₃ with h23 | rfl
    · exfalso
      exact hne₁₃ h23.symm
    · rcases h₃₄ with h34 | rfl
      · exfalso
        exact hne₂₄ h34.symm
      · dsimp only [fourCyclePairColor]
        fin_cases x₄ <;> decide

/-- Positive witness on `Fin 4`: the alternating `4`-cycle is loopless, connected,
closed-alternating, admits an alternating cycle factor, and has an alternating Hamiltonian cycle. -/
theorem exists_fourCycleClosedAlternatingWitness :
    ∃ (G : Graph (Fin 4) (Sym2 (Fin 4))) (c : G.TwoEdgeColoring),
      G.Loopless ∧ G.Connected ∧ G.IsClosedAlternating c ∧
      G.HasAlternatingCycleFactor c ∧ G.HasAlternatingHamiltonianCycle c := by
  have hloop : fourCycleGraph.Loopless := ⟨fun e x hx ↦ by
    rw [← Graph.isLink_self_iff, fourCycleGraph, Graph.ofSimpleGraph_isLink] at hx
    exact fourCycleSimpleGraph.loopless.irrefl x (by simpa [hx.1] using hx.2)⟩
  have hham : fourCycleGraph.HasAlternatingHamiltonianCycle fourCycleColoring := by
    let v : Fin 4 → Fin 4 := id
    let e : Fin 4 → Sym2 (Fin 4) := fun i ↦ s(i, ⟨(i.val + 1) % 4, Nat.mod_lt _ (by decide)⟩)
    have hlink : ∀ i : Fin 4,
        fourCycleGraph.IsLink (e i) (v i) (v ⟨(i.val + 1) % 4, Nat.mod_lt _ (by decide)⟩) := by
      intro i
      refine fourCycleGraph_isLink (.inl ?_)
      simp
    have hcol : ∀ i : Fin 4,
        fourCycleColoring ⟨e i, (hlink i).edge_mem⟩ =
          if Even i.val then EdgeColor.blue else EdgeColor.blue.flip := by
      intro i
      rw [fourCycleColoring_isLink (hlink i)]
      fin_cases i <;> decide
    obtain ⟨C, hC, _, hvset, _, _⟩ :=
      exists_isAlternatingCycle_of_fin (by decide : Even 4) (by decide : 2 ≤ 4)
        .blue v Function.injective_id e hlink hcol
    rw [hasAlternatingHamiltonianCycle_def]
    refine ⟨0, C, (Walk.isAlternatingHamiltonianCycle_def C fourCycleColoring).mpr ⟨hC, ?_⟩⟩
    rw [hvset, Set.range_id]
    rfl
  have hfac : fourCycleGraph.HasAlternatingCycleFactor fourCycleColoring :=
    hham.hasAlternatingCycleFactor
  have hconn : fourCycleGraph.Connected := by
    rw [hasAlternatingHamiltonianCycle_def] at hham
    obtain ⟨z, C, hHC⟩ := hham
    have hV := ((Walk.isAlternatingHamiltonianCycle_def C fourCycleColoring).mp hHC).2
    rw [Graph.connected_iff_forall_reachable]
    refine ⟨⟨z, hV ▸ C.start_mem_vertexSet⟩, fun u v _ _ ↦ ?_⟩
    have hstep : ∀ a : Fin 4,
        fourCycleGraph.Reachable a ⟨(a.val + 1) % 4, Nat.mod_lt _ (by decide)⟩ :=
      fun a ↦ (fourCycleGraph_isLink (.inl rfl)).reachable
    have h0 : ∀ w : Fin 4, fourCycleGraph.Reachable 0 w := by
      intro w
      fin_cases w
      · exact Reachable.refl (by simp [fourCycleGraph])
      · exact hstep 0
      · exact (hstep 0).trans (hstep 1)
      · exact ((hstep 0).trans (hstep 1)).trans (hstep 2)
    exact (h0 u).symm.trans (h0 v)
  have hca : fourCycleGraph.IsClosedAlternating fourCycleColoring := by
    rw [isClosedAlternating_def]
    intro x₁ x₄ p hp hlen
    cases p with
    | nil => simp at hlen
    | cons e₁ h₁ p₁ =>
      cases p₁ with
      | nil => simp at hlen
      | cons e₂ h₂ p₂ =>
        cases p₂ with
        | nil => simp at hlen
        | cons e₃ h₃ p₃ =>
          cases p₃ with
          | cons _ _ _ => simp at hlen
          | nil =>
            have hnd := (Walk.isPath_def _).mp hp.isPath
            simp only [Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
              List.not_mem_nil, or_false, not_or] at hnd
            rcases hnd with ⟨⟨hne₁₂, hne₁₃, hne₁₄⟩, ⟨hne₂₃, hne₂₄⟩, hne₃₄, _⟩
            have hadj₁₂ : fourCycleSimpleGraph.Adj x₁ _ :=
              (Graph.ofSimpleGraph_adj_iff _ _).mp h₁.adj
            have hadj₂₃ : fourCycleSimpleGraph.Adj _ _ :=
              (Graph.ofSimpleGraph_adj_iff _ _).mp h₂.adj
            have hadj₃₄ : fourCycleSimpleGraph.Adj _ x₄ :=
              (Graph.ofSimpleGraph_adj_iff _ _).mp h₃.adj
            obtain ⟨hadj₄₁, hcol₃₄, hcol₄₁⟩ :=
              fourCycle_threePath_closes x₁ _ _ x₄ hadj₁₂ hadj₂₃ hadj₃₄ hne₁₃ hne₁₄ hne₂₄
            have halt := hp.isAlternating
            rw [Walk.isAlternating_cons] at halt
            have hcol₁₂ : fourCycleColoring ⟨e₁, h₁.edge_mem⟩ ≠
                fourCycleColoring ⟨e₂, h₂.edge_mem⟩ := by
              simpa using halt.1 Walk.not_nil_cons
            have hcol₂₃ : fourCycleColoring ⟨e₂, h₂.edge_mem⟩ ≠
                fourCycleColoring ⟨e₃, h₃.edge_mem⟩ := by
              have h2 := halt.2
              rw [Walk.isAlternating_cons] at h2
              simpa using h2.1 Walk.not_nil_cons
            rw [fourCycleColoring_isLink h₁, fourCycleColoring_isLink h₂] at hcol₁₂
            rw [fourCycleColoring_isLink h₂, fourCycleColoring_isLink h₃] at hcol₂₃
            have h₄ : fourCycleGraph.IsLink s(x₄, x₁) x₄ x₁ := fourCycleGraph_isLink hadj₄₁
            let C : fourCycleGraph.Walk x₁ x₁ :=
              Walk.cons e₁ h₁ (Walk.cons e₂ h₂ (Walk.cons e₃ h₃ (Walk.cons s(x₄, x₁) h₄ .nil)))
            have hC_alt : C.IsAlternatingCycle fourCycleColoring := by
              rw [Walk.isAlternatingCycle_def]
              refine ⟨?_, ?_, ?_⟩
              · rw [Walk.isCycle_def]
                refine ⟨by simp [C], ?_, ?_⟩
                · simp only [C, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
                    List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil,
                    and_true]
                  have h₁' := h₁
                  have h₂' := h₂
                  have h₃' := h₃
                  rw [fourCycleGraph, Graph.ofSimpleGraph_isLink] at h₁' h₂' h₃'
                  rcases h₁' with ⟨rfl, _⟩; rcases h₂' with ⟨rfl, _⟩
                  rcases h₃' with ⟨rfl, _⟩
                  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> intro heq <;>
                    rcases Sym2.eq_iff.mp heq with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
                    simp_all [eq_comm]
                · simp only [C, Walk.support_cons, Walk.support_nil, List.tail_cons,
                    List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                    not_false_eq_true, List.nodup_nil, and_true]
                  exact ⟨⟨hne₂₃, hne₂₄, Ne.symm hne₁₂⟩, ⟨hne₃₄, Ne.symm hne₁₃⟩, Ne.symm hne₁₄⟩
              · simp only [C, Walk.isAlternating_cons, Walk.firstColor_cons, Walk.isAlternating_nil,
                  Walk.not_nil_cons, not_false_eq_true, Walk.nil_nil, not_true_eq_false,
                  IsEmpty.forall_iff, forall_true_left, and_true]
                rw [fourCycleColoring_isLink h₁, fourCycleColoring_isLink h₂,
                  fourCycleColoring_isLink h₃, fourCycleColoring_isLink h₄]
                exact ⟨hcol₁₂, hcol₂₃, hcol₃₄⟩
              · intro _
                simp only [C, Walk.firstColor_cons, Walk.lastColor_cons_of_not_nil _ _
                  Walk.not_nil_cons, Walk.lastColor_cons_nil]
                rw [fourCycleColoring_isLink h₁, fourCycleColoring_isLink h₄]
                exact hcol₄₁.symm
            rw [Walk.isClosedAlternatingThreePath_def]
            refine ⟨hp, hlen, C.cycVert 1, C.cycVert 2, C, hC_alt, by simp [C], rfl, rfl, ?_⟩
            simpa [C] using C.cycVert_natCast (k := 3) (by simp [C])
  exact ⟨fourCycleGraph, fourCycleColoring, hloop, hconn, hca, hfac, hham⟩

end BaseAndWitnesses

/-! ### Sharpness counterexamples under standard Lean axioms -/

section SharpnessCounterexamples

private def twoDigonEnds : Fin 4 → Fin 4 × Fin 4
  | 0 | 1 => (0, 1)
  | 2 | 3 => (2, 3)

private def twoDigonColors : Fin 4 → EdgeColor
  | 0 | 2 => .blue
  | 1 | 3 => .red

/-- Disjoint union of two alternating `2`-cycles on `Fin 4`: loopless, closed-alternating,
admits an alternating cycle factor, yet disconnected and non-Hamiltonian. -/
def twoDigonUnionGraph : Graph (Fin 4) (Fin 4) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e u v :=
    (u = (twoDigonEnds e).1 ∧ v = (twoDigonEnds e).2) ∨
    (u = (twoDigonEnds e).2 ∧ v = (twoDigonEnds e).1)
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.elim (fun h ↦ Or.inr ⟨h.2, h.1⟩) (fun h ↦ Or.inl ⟨h.2, h.1⟩)⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp [h, h']
  edge_mem_iff_exists_isLink e :=
    ⟨fun _ ↦ ⟨(twoDigonEnds e).1, (twoDigonEnds e).2, Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ Set.mem_univ e⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

/-- Alternating `2`-edge-coloring of `twoDigonUnionGraph`. -/
def twoDigonUnionColoring : twoDigonUnionGraph.TwoEdgeColoring :=
  fun e ↦ twoDigonColors e.val

private lemma twoDigonUnion_adj_side {u v : Fin 4} (h : twoDigonUnionGraph.Adj u v) :
    (u.val < 2 ↔ v.val < 2) := by
  obtain ⟨e, he⟩ := h
  fin_cases e <;> rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

private lemma twoDigonUnion_walk_side {u v : Fin 4} (p : twoDigonUnionGraph.Walk u v) :
    (u.val < 2 ↔ v.val < 2) := by
  induction p with
  | nil => rfl
  | cons _ h _ ih => exact (twoDigonUnion_adj_side h.adj).trans ih

private lemma isAlternatingCycle_two_edge {α : Type u} {β : Type v} {G : Graph α β}
    {c : G.TwoEdgeColoring} {u v : α} {e₁ e₂ : β}
    (h₁ : G.IsLink e₁ u v) (h₂ : G.IsLink e₂ v u)
    (huv : u ≠ v) (he : e₁ ≠ e₂)
    (hc : c ⟨e₁, h₁.edge_mem⟩ ≠ c ⟨e₂, h₂.edge_mem⟩) :
    (Walk.cons e₁ h₁ (Walk.cons e₂ h₂ .nil)).IsAlternatingCycle c := by
  rw [Walk.isAlternatingCycle_def]
  refine ⟨(Walk.cons_isCycle_iff e₁ h₁ _).mpr ?_, ?_, ?_⟩
  · refine ⟨(Walk.isPath_cons e₂ h₂ .nil).mpr ⟨Walk.isPath_iff_nil.mpr Walk.nil_nil, ?_⟩, ?_⟩
    · simpa [Walk.support_nil] using huv.symm
    · simp [Walk.edges_cons, Walk.edges_nil, he]
  · simp only [Walk.isAlternating_cons, Walk.firstColor_cons, Walk.isAlternating_nil,
      Walk.not_nil_cons, not_false_eq_true, Walk.nil_nil, not_true_eq_false,
      IsEmpty.forall_iff, forall_true_left, and_true]
    exact hc
  · intro _
    simp only [Walk.firstColor_cons, Walk.lastColor_cons_of_not_nil _ _ Walk.not_nil_cons,
      Walk.lastColor_cons_nil]
    exact hc

private lemma vertexSet_two_edge {α : Type u} {β : Type v} {G : Graph α β}
    {u v : α} {e₁ e₂ : β} (h₁ : G.IsLink e₁ u v) (h₂ : G.IsLink e₂ v u) :
    (Walk.cons e₁ h₁ (Walk.cons e₂ h₂ .nil)).vertexSet = {u, v} := by
  ext w
  simp [or_comm]

private lemma isAlternatingPath_three {α : Type u} {β : Type v} {G : Graph α β}
    {c : G.TwoEdgeColoring} {x₁ x₂ x₃ x₄ : α} {e₁ e₂ e₃ : β}
    (h₁ : G.IsLink e₁ x₁ x₂) (h₂ : G.IsLink e₂ x₂ x₃) (h₃ : G.IsLink e₃ x₃ x₄)
    (hne₁₂ : x₁ ≠ x₂) (hne₁₃ : x₁ ≠ x₃) (hne₁₄ : x₁ ≠ x₄)
    (hne₂₃ : x₂ ≠ x₃) (hne₂₄ : x₂ ≠ x₄) (hne₃₄ : x₃ ≠ x₄)
    (hc₁₂ : c ⟨e₁, h₁.edge_mem⟩ ≠ c ⟨e₂, h₂.edge_mem⟩)
    (hc₂₃ : c ⟨e₂, h₂.edge_mem⟩ ≠ c ⟨e₃, h₃.edge_mem⟩) :
    let p := Walk.cons e₁ h₁ (Walk.cons e₂ h₂ (Walk.cons e₃ h₃ .nil))
    p.IsAlternatingPath c ∧ p.length = 3 := by
  refine ⟨(Walk.isAlternatingPath_def _ c).mpr ⟨?_, ?_⟩, ?_⟩
  · refine (Walk.isPath_cons _ _ _).mpr ⟨(Walk.isPath_cons _ _ _).mpr
      ⟨(Walk.isPath_cons _ _ _).mpr ⟨Walk.isPath_iff_nil.mpr Walk.nil_nil, ?_⟩, ?_⟩, ?_⟩
    · simp [Walk.support_nil, hne₃₄]
    · simp [Walk.support_cons, Walk.support_nil, hne₂₃, hne₂₄]
    · simp [Walk.support_cons, Walk.support_nil, hne₁₂, hne₁₃, hne₁₄]
  · simp only [Walk.isAlternating_cons, Walk.firstColor_cons, Walk.isAlternating_nil,
      Walk.not_nil_cons, not_false_eq_true, Walk.nil_nil, not_true_eq_false,
      IsEmpty.forall_iff, forall_true_left, and_true]
    exact ⟨hc₁₂, hc₂₃⟩
  · simp only [Walk.length_cons, Walk.length_nil]

private lemma twoDigonUnion_isLink_endpoints {e u v : Fin 4}
    (h : twoDigonUnionGraph.IsLink e u v) :
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) := by
  fin_cases e <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [twoDigonEnds]

/-- Sharpness of `Connected`: `twoDigonUnionGraph` is loopless, closed-alternating, and admits an
alternating cycle factor, yet is disconnected and has no alternating Hamiltonian cycle. -/
theorem not_hasAlternatingHamiltonianCycle_twoDigonUnionGraph :
    twoDigonUnionGraph.Loopless ∧
      twoDigonUnionGraph.IsClosedAlternating twoDigonUnionColoring ∧
      twoDigonUnionGraph.HasAlternatingCycleFactor twoDigonUnionColoring ∧
      ¬ twoDigonUnionGraph.Connected ∧
      ¬ twoDigonUnionGraph.HasAlternatingHamiltonianCycle twoDigonUnionColoring := by
  have hloop : twoDigonUnionGraph.Loopless := ⟨fun e x hx ↦ by
    rw [← Graph.isLink_self_iff] at hx
    rcases twoDigonUnion_isLink_endpoints hx with
      ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp at h⟩
  have hca : twoDigonUnionGraph.IsClosedAlternating twoDigonUnionColoring := by
    rw [isClosedAlternating_def]
    intro x₁ x₄ p hp hlen
    exfalso
    cases p with
    | nil => simp at hlen
    | cons e₁ h₁ p₁ =>
      cases p₁ with
      | nil => simp at hlen
      | cons e₂ h₂ p₂ =>
        cases p₂ with
        | nil => simp at hlen
        | cons e₃ h₃ p₃ =>
          have hnd := (Walk.isPath_def _).mp hp.isPath
          simp only [Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
          have hne₁₃ : x₁ ≠ _ := hnd.1.2.1
          rcases twoDigonUnion_isLink_endpoints h₁ with
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases twoDigonUnion_isLink_endpoints h₂ with
            ⟨hA, rfl⟩ | ⟨hA, rfl⟩ | ⟨hA, rfl⟩ | ⟨hA, rfl⟩ <;>
          simp_all
  have hfac : twoDigonUnionGraph.HasAlternatingCycleFactor twoDigonUnionColoring := by
    let C₀ : twoDigonUnionGraph.Walk 0 0 :=
      Walk.cons 0 (Or.inl ⟨rfl, rfl⟩) (Walk.cons 1 (Or.inr ⟨rfl, rfl⟩) .nil)
    let C₁ : twoDigonUnionGraph.Walk 2 2 :=
      Walk.cons 2 (Or.inl ⟨rfl, rfl⟩) (Walk.cons 3 (Or.inr ⟨rfl, rfl⟩) .nil)
    have hC₀ : C₀.IsAlternatingCycle twoDigonUnionColoring :=
      isAlternatingCycle_two_edge _ _ (by decide) (by decide) (by decide)
    have hC₁ : C₁.IsAlternatingCycle twoDigonUnionColoring :=
      isAlternatingCycle_two_edge _ _ (by decide) (by decide) (by decide)
    let z : Fin 2 → Fin 4
      | 0 => 0
      | 1 => 2
    let C : ∀ i : Fin 2, twoDigonUnionGraph.Walk (z i) (z i)
      | 0 => C₀
      | 1 => C₁
    rw [hasAlternatingCycleFactor_def]
    refine ⟨2, z, C, ?_⟩
    rw [isAlternatingCycleFactor_def]
    have hv0 : (C ⟨0, by decide⟩).vertexSet = {0, 1} :=
      vertexSet_two_edge (u := 0) (v := 1) (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
    have hv1 : (C ⟨1, by decide⟩).vertexSet = {2, 3} :=
      vertexSet_two_edge (u := 2) (v := 3) (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
    · fin_cases i
      · exact hC₀
      · exact hC₁
    · fin_cases i <;> fin_cases j <;> dsimp only
      · exact (hij rfl).elim
      · rw [hv0, hv1, Set.disjoint_iff_inter_eq_empty]; ext w; fin_cases w <;> simp
      · rw [hv1, hv0, Set.disjoint_iff_inter_eq_empty]; ext w; fin_cases w <;> simp
      · exact (hij rfl).elim
    · ext w
      simp only [Set.mem_iUnion, Fin.exists_fin_two]
      change (w ∈ (C ⟨0, by decide⟩).vertexSet ∨ w ∈ (C ⟨1, by decide⟩).vertexSet) ↔ True
      rw [hv0, hv1]
      fin_cases w <;> simp
  have hnconn : ¬ twoDigonUnionGraph.Connected := by
    intro hc
    exact (hc.reachable (Set.mem_univ 0) (Set.mem_univ 2)).elim fun p ↦ by
      have hs := twoDigonUnion_walk_side p
      simp at hs
  have hnham : ¬ twoDigonUnionGraph.HasAlternatingHamiltonianCycle twoDigonUnionColoring := by
    rw [hasAlternatingHamiltonianCycle_def]
    rintro ⟨z, C, hHC⟩
    have hV := ((Walk.isAlternatingHamiltonianCycle_def C twoDigonUnionColoring).mp hHC).2
    have h0 : (0 : Fin 4) ∈ C.support := (C.mem_vertexSet_iff 0).mp (hV ▸ Set.mem_univ _)
    have h2 : (2 : Fin 4) ∈ C.support := (C.mem_vertexSet_iff 2).mp (hV ▸ Set.mem_univ _)
    let p : twoDigonUnionGraph.Walk 0 2 :=
      ((C.takeUntil 0 h0).reverse).append (C.takeUntil 2 h2)
    have hs := twoDigonUnion_walk_side p
    simp at hs
  exact ⟨hloop, hca, hfac, hnconn, hnham⟩

private def twoDigonBridgeEnds : Fin 5 → Fin 4 × Fin 4
  | 0 | 1 => (0, 1)
  | 2 | 3 => (2, 3)
  | 4 => (1, 2)

private def twoDigonBridgeColors : Fin 5 → EdgeColor
  | 0 | 2 | 4 => .blue
  | 1 | 3 => .red

/-- Two alternating `2`-cycles joined by a bridge edge `[1, 2]`: loopless, connected, admits an
alternating cycle factor, yet fails `IsClosedAlternating` and has no alternating Hamiltonian
cycle. -/
def twoDigonBridgeGraph : Graph (Fin 4) (Fin 5) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e u v :=
    (u = (twoDigonBridgeEnds e).1 ∧ v = (twoDigonBridgeEnds e).2) ∨
    (u = (twoDigonBridgeEnds e).2 ∧ v = (twoDigonBridgeEnds e).1)
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.elim (fun h ↦ Or.inr ⟨h.2, h.1⟩) (fun h ↦ Or.inl ⟨h.2, h.1⟩)⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp [h, h']
  edge_mem_iff_exists_isLink e :=
    ⟨fun _ ↦ ⟨(twoDigonBridgeEnds e).1, (twoDigonBridgeEnds e).2, Or.inl ⟨rfl, rfl⟩⟩,
      fun _ ↦ Set.mem_univ e⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

/-- Alternating `2`-edge-coloring of `twoDigonBridgeGraph`. -/
def twoDigonBridgeColoring : twoDigonBridgeGraph.TwoEdgeColoring :=
  fun e ↦ twoDigonBridgeColors e.val

private lemma twoDigonBridge_step_parity {e : Fin 5} {u v : Fin 4}
    (h : twoDigonBridgeGraph.IsLink e u v) :
    (e = 4 ∧ ¬ (u.val < 2 ↔ v.val < 2)) ∨ (e ≠ 4 ∧ (u.val < 2 ↔ v.val < 2)) := by
  fin_cases e <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all [twoDigonBridgeEnds]

private lemma twoDigonBridge_count_four_even_iff {u v : Fin 4} (p : twoDigonBridgeGraph.Walk u v) :
    Even (p.edges.count 4) ↔ (u.val < 2 ↔ v.val < 2) := by
  induction p with
  | nil => simp
  | @cons x y z e h q ih =>
    simp only [Walk.edges_cons, List.count_cons]
    rcases twoDigonBridge_step_parity h with ⟨rfl, hxy⟩ | ⟨hne, hxy⟩
    · simp only [beq_self_eq_true, ↓reduceIte, Nat.even_add_one, ih]
      tauto
    · simp only [beq_iff_eq, hne, ↓reduceIte, add_zero, ih]
      tauto

private lemma twoDigonBridge_four_not_mem_cycle {z : Fin 4} {C : twoDigonBridgeGraph.Walk z z}
    (hC : C.IsCycle) : (4 : Fin 5) ∉ C.edges := by
  have hev : Even (C.edges.count 4) := (twoDigonBridge_count_four_even_iff C).mpr Iff.rfl
  have hnd : C.edges.Nodup := (Walk.isTrail_def C).mp hC.isTrail
  have hle : C.edges.count 4 ≤ 1 := List.nodup_iff_count_le_one.mp hnd 4
  have h0 : C.edges.count 4 = 0 := by obtain ⟨k, hk⟩ := hev; omega
  exact List.count_eq_zero.mp h0

private lemma twoDigonBridge_side_of_mem_support {u v w : Fin 4} (p : twoDigonBridgeGraph.Walk u v)
    (h4 : (4 : Fin 5) ∉ p.edges) (hw : w ∈ p.support) : (u.val < 2 ↔ w.val < 2) := by
  induction p with
  | nil => simp_all
  | @cons x y z e h q ih =>
    simp only [Walk.edges_cons, List.mem_cons, not_or] at h4
    rcases twoDigonBridge_step_parity h with ⟨rfl, _⟩ | ⟨_, hxy⟩
    · exact (h4.1 rfl).elim
    · simp only [Walk.support_cons, List.mem_cons] at hw
      rcases hw with rfl | hw
      · rfl
      · exact hxy.trans (ih h4.2 hw)

/-- Sharpness of `IsClosedAlternating`: `twoDigonBridgeGraph` is loopless, connected, and admits
an alternating cycle factor, yet fails `IsClosedAlternating` and has no alternating Hamiltonian
cycle. -/
theorem not_hasAlternatingHamiltonianCycle_twoDigonBridgeGraph :
    twoDigonBridgeGraph.Loopless ∧
      twoDigonBridgeGraph.Connected ∧
      twoDigonBridgeGraph.HasAlternatingCycleFactor twoDigonBridgeColoring ∧
      ¬ twoDigonBridgeGraph.IsClosedAlternating twoDigonBridgeColoring ∧
      ¬ twoDigonBridgeGraph.HasAlternatingHamiltonianCycle twoDigonBridgeColoring := by
  have hloop : twoDigonBridgeGraph.Loopless := ⟨fun e x hx ↦ by
    rw [← Graph.isLink_self_iff] at hx
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> have heq := h1.symm.trans h2 <;>
      fin_cases e <;> simp [twoDigonBridgeEnds] at heq⟩
  have hconn : twoDigonBridgeGraph.Connected := by
    rw [Graph.connected_iff_forall_reachable]
    refine ⟨⟨0, Set.mem_univ _⟩, fun u v _ _ ↦ ?_⟩
    have h01 : twoDigonBridgeGraph.Reachable 0 1 :=
      Graph.IsLink.reachable (e := 0) (Or.inl ⟨rfl, rfl⟩)
    have h12 : twoDigonBridgeGraph.Reachable 1 2 :=
      Graph.IsLink.reachable (e := 4) (Or.inl ⟨rfl, rfl⟩)
    have h23 : twoDigonBridgeGraph.Reachable 2 3 :=
      Graph.IsLink.reachable (e := 2) (Or.inl ⟨rfl, rfl⟩)
    have h0 : ∀ w : Fin 4, twoDigonBridgeGraph.Reachable 0 w := fun w ↦ by
      fin_cases w
      · exact Reachable.refl (Set.mem_univ _)
      · exact h01
      · exact h01.trans h12
      · exact (h01.trans h12).trans h23
    exact (h0 u).symm.trans (h0 v)
  have hfac : twoDigonBridgeGraph.HasAlternatingCycleFactor twoDigonBridgeColoring := by
    let C₀ : twoDigonBridgeGraph.Walk 0 0 :=
      Walk.cons 0 (Or.inl ⟨rfl, rfl⟩) (Walk.cons 1 (Or.inr ⟨rfl, rfl⟩) .nil)
    let C₁ : twoDigonBridgeGraph.Walk 2 2 :=
      Walk.cons 2 (Or.inl ⟨rfl, rfl⟩) (Walk.cons 3 (Or.inr ⟨rfl, rfl⟩) .nil)
    have hC₀ : C₀.IsAlternatingCycle twoDigonBridgeColoring :=
      isAlternatingCycle_two_edge _ _ (by decide) (by decide) (by decide)
    have hC₁ : C₁.IsAlternatingCycle twoDigonBridgeColoring :=
      isAlternatingCycle_two_edge _ _ (by decide) (by decide) (by decide)
    let z : Fin 2 → Fin 4
      | 0 => 0
      | 1 => 2
    let C : ∀ i : Fin 2, twoDigonBridgeGraph.Walk (z i) (z i)
      | 0 => C₀
      | 1 => C₁
    rw [hasAlternatingCycleFactor_def]
    refine ⟨2, z, C, ?_⟩
    rw [isAlternatingCycleFactor_def]
    have hv0 : (C ⟨0, by decide⟩).vertexSet = {0, 1} :=
      vertexSet_two_edge (u := 0) (v := 1) (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
    have hv1 : (C ⟨1, by decide⟩).vertexSet = {2, 3} :=
      vertexSet_two_edge (u := 2) (v := 3) (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
    · fin_cases i
      · exact hC₀
      · exact hC₁
    · fin_cases i <;> fin_cases j <;> dsimp only
      · exact (hij rfl).elim
      · rw [hv0, hv1, Set.disjoint_iff_inter_eq_empty]; ext w; fin_cases w <;> simp
      · rw [hv1, hv0, Set.disjoint_iff_inter_eq_empty]; ext w; fin_cases w <;> simp
      · exact (hij rfl).elim
    · ext w
      simp only [Set.mem_iUnion, Fin.exists_fin_two]
      change (w ∈ (C ⟨0, by decide⟩).vertexSet ∨ w ∈ (C ⟨1, by decide⟩).vertexSet) ↔ True
      rw [hv0, hv1]
      fin_cases w <;> simp
  have hno_cross_cycle : ∀ {z : Fin 4} {C : twoDigonBridgeGraph.Walk z z},
      C.IsCycle → (0 : Fin 4) ∈ C.support → (3 : Fin 4) ∈ C.support → False := by
    intro z C hC h0 h3
    have h4 := twoDigonBridge_four_not_mem_cycle hC
    have hs0 := twoDigonBridge_side_of_mem_support C h4 h0
    have hs3 := twoDigonBridge_side_of_mem_support C h4 h3
    have : (0 : Fin 4).val < 2 ↔ (3 : Fin 4).val < 2 := hs0.symm.trans hs3
    simp at this
  have hnca : ¬ twoDigonBridgeGraph.IsClosedAlternating twoDigonBridgeColoring := by
    rw [isClosedAlternating_def]
    intro hca
    obtain ⟨hp_alt, hp_len⟩ := isAlternatingPath_three (c := twoDigonBridgeColoring)
      (x₁ := 0) (x₂ := 1) (x₃ := 2) (x₄ := 3) (e₁ := 1) (e₂ := 4) (e₃ := 3)
      (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
    obtain ⟨_, _, _, _, C, hC, _, _, _, hC3⟩ :=
      (Walk.isClosedAlternatingThreePath_def _ twoDigonBridgeColoring).mp
        (hca _ hp_alt hp_len)
    have h0 : (0 : Fin 4) ∈ C.support := C.start_mem_support
    have h3 : (3 : Fin 4) ∈ C.support := by rw [← hC3]; exact C.mem_support_cycVert 3
    exact hno_cross_cycle hC.isCycle h0 h3
  have hnham : ¬ twoDigonBridgeGraph.HasAlternatingHamiltonianCycle twoDigonBridgeColoring := by
    rw [hasAlternatingHamiltonianCycle_def]
    rintro ⟨z, C, hHC⟩
    obtain ⟨hC, hV⟩ :=
      (Walk.isAlternatingHamiltonianCycle_def C twoDigonBridgeColoring).mp hHC
    have h0 : (0 : Fin 4) ∈ C.support := (C.mem_vertexSet_iff 0).mp (hV ▸ Set.mem_univ _)
    have h3 : (3 : Fin 4) ∈ C.support := (C.mem_vertexSet_iff 3).mp (hV ▸ Set.mem_univ _)
    exact hno_cross_cycle hC.isCycle h0 h3
  exact ⟨hloop, hconn, hfac, hnca, hnham⟩

/-- Complete graph `K₃` on `Fin 3` viewed as a `Graph`. -/
def k3TwoColoredGraph : Graph (Fin 3) (Sym2 (Fin 3)) :=
  Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))

@[simp]
theorem vertexSet_twoDigonUnionGraph : V(twoDigonUnionGraph) = Set.univ := by rfl

@[simp]
theorem edgeSet_twoDigonUnionGraph : E(twoDigonUnionGraph) = Set.univ := by rfl

@[simp]
theorem vertexSet_twoDigonBridgeGraph : V(twoDigonBridgeGraph) = Set.univ := by rfl

@[simp]
theorem edgeSet_twoDigonBridgeGraph : E(twoDigonBridgeGraph) = Set.univ := by rfl

@[simp]
theorem vertexSet_k3TwoColoredGraph : V(k3TwoColoredGraph) = Set.univ := by
  simp [k3TwoColoredGraph]

/-- A `2`-edge-coloring of `K₃` on `Fin 3`: `s(0, 1)` and `s(0, 2)` blue, `s(1, 2)` red. -/
def k3TwoColoredColoring : k3TwoColoredGraph.TwoEdgeColoring :=
  fun e ↦ if e.val = s(1, 2) then .red else .blue

@[simp]
theorem k3TwoColoredColoring_apply (e : E(k3TwoColoredGraph)) :
    k3TwoColoredColoring e = if e.val = s(1, 2) then .red else .blue := by rfl

/-- Sharpness of `HasAlternatingCycleFactor`: `k3TwoColoredGraph` is loopless, connected, and
closed-alternating, yet admits no alternating cycle factor and no alternating Hamiltonian cycle. -/
theorem not_hasAlternatingHamiltonianCycle_k3TwoColoredGraph :
    k3TwoColoredGraph.Loopless ∧
      k3TwoColoredGraph.Connected ∧
      k3TwoColoredGraph.IsClosedAlternating k3TwoColoredColoring ∧
      ¬ k3TwoColoredGraph.HasAlternatingCycleFactor k3TwoColoredColoring ∧
      ¬ k3TwoColoredGraph.HasAlternatingHamiltonianCycle k3TwoColoredColoring := by
  have hsimp : k3TwoColoredGraph.Simple :=
    { not_isLoopAt := fun e x he ↦ by
        rw [← Graph.isLink_self_iff, k3TwoColoredGraph, Graph.ofSimpleGraph_isLink] at he
        exact (⊤ : SimpleGraph (Fin 3)).loopless.irrefl x (by simpa [he.1] using he.2)
      eq_of_isLink := fun _ _ _ _ he hf ↦ by
        rw [k3TwoColoredGraph, Graph.ofSimpleGraph_isLink] at he hf
        exact he.1.trans hf.1.symm }
  have hloop : k3TwoColoredGraph.Loopless := hsimp.toLoopless
  have hconn : k3TwoColoredGraph.Connected := by
    rw [Graph.connected_iff_forall_reachable]
    refine ⟨⟨0, by simp [k3TwoColoredGraph]⟩, fun u v _ _ ↦ ?_⟩
    by_cases huv : u = v
    · subst huv; exact Reachable.refl (by simp [k3TwoColoredGraph])
    · have hadj : k3TwoColoredGraph.Adj u v := by
        rw [k3TwoColoredGraph, Graph.ofSimpleGraph_adj_iff]
        exact huv
      obtain ⟨e, he⟩ := hadj
      exact he.reachable
  have hca : k3TwoColoredGraph.IsClosedAlternating k3TwoColoredColoring := by
    rw [isClosedAlternating_def]
    intro x₁ x₄ p hp hlen
    exfalso
    have hnd := hp.isPath.support_nodup
    have hle : p.support.length ≤ Fintype.card (Fin 3) := hnd.length_le_card
    rw [Walk.length_support, hlen, Fintype.card_fin] at hle
    omega
  have hno_cyc : ∀ {z : Fin 3} (C : k3TwoColoredGraph.Walk z z),
      ¬ C.IsAlternatingCycle k3TwoColoredColoring := by
    intro z C hC
    have h4 : 4 ≤ C.length :=
      @Walk.IsAlternatingCycle.four_le_length _ _ k3TwoColoredGraph hsimp
        _ C k3TwoColoredColoring hC
    have hcard : C.vertexSet.ncard = C.length := hC.ncard_vertexSet
    have hle : C.vertexSet.ncard ≤ 3 := calc
      C.vertexSet.ncard ≤ (Set.univ : Set (Fin 3)).ncard :=
        Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
      _ = 3 := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  have hnfac : ¬ k3TwoColoredGraph.HasAlternatingCycleFactor k3TwoColoredColoring := by
    rw [hasAlternatingCycleFactor_def]
    rintro ⟨k, x, C, hF⟩
    rw [isAlternatingCycleFactor_def] at hF
    obtain ⟨hC, _, hU⟩ := hF
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have : (0 : Fin 3) ∈ V(k3TwoColoredGraph) := by simp [k3TwoColoredGraph]
      rw [← hU, Set.mem_iUnion] at this
      exact Fin.elim0 this.choose
    · exact hno_cyc (C ⟨0, hk⟩) (hC ⟨0, hk⟩)
  have hnham : ¬ k3TwoColoredGraph.HasAlternatingHamiltonianCycle k3TwoColoredColoring := by
    rw [hasAlternatingHamiltonianCycle_def]
    rintro ⟨z, C, hHC⟩
    exact hno_cyc C ((Walk.isAlternatingHamiltonianCycle_def C k3TwoColoredColoring).mp hHC).1
  exact ⟨hloop, hconn, hca, hnfac, hnham⟩

end SharpnessCounterexamples

/-! ### Contreras-Balbuena–Galeana-Sánchez–Goldfeder Theorem (2017) -/

section AlternatingHamiltonianTheorem

/-- **Contreras-Balbuena–Galeana-Sánchez–Goldfeder Theorem** (Discrete Appl. Math. 229, 2017,
55–63): every connected closed-alternating 2-edge-colored loopless multigraph admitting an
alternating cycle factor contains an alternating Hamiltonian cycle. -/
theorem exists_alternatingHamiltonianCycle_of_isClosedAlternating
    {α : Type u} {β : Type v} {G : Graph α β} [G.Loopless] {c : G.TwoEdgeColoring}
    (hconn : G.Connected) (hca : G.IsClosedAlternating c)
    (hfac : G.HasAlternatingCycleFactor c) : G.HasAlternatingHamiltonianCycle c := by
  obtain ⟨k₀, x₀, C₀, hF₀⟩ := (G.hasAlternatingCycleFactor_def c).mp hfac
  refine Nat.strong_induction_on
    (motive := fun k ↦ ∀ (x : Fin k → α) (C : ∀ i : Fin k, G.Walk (x i) (x i)),
      G.IsAlternatingCycleFactor c x C → G.HasAlternatingHamiltonianCycle c)
    k₀ (fun k ih x C hF ↦ ?_) x₀ C₀ hF₀
  match k with
  | 0 =>
      have hempty := (G.isAlternatingCycleFactor_fin_zero c x C).mp hF
      exact (hconn.nonempty.ne_empty hempty).elim
  | 1 =>
      obtain ⟨hC, _, hU⟩ := (G.isAlternatingCycleFactor_def c x C).mp hF
      refine (G.hasAlternatingHamiltonianCycle_def c).mpr ⟨x 0, C 0, ?_⟩
      refine (Walk.isAlternatingHamiltonianCycle_def (C 0) c).mpr ⟨hC 0, ?_⟩
      rw [← hU]
      ext v
      exact ⟨fun hv ↦ Set.mem_iUnion.mpr ⟨0, hv⟩, fun hv ↦ by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hv
        rwa [Subsingleton.elim i 0] at hi⟩
  | k + 2 =>
      obtain ⟨k', x', C', hk', hF'⟩ :=
        hca.exists_smaller_cycleFactor_of_two_le hconn (by omega) hF
      exact ih k' hk' x' C' hF'

/-- Specialization of `exists_alternatingHamiltonianCycle_of_isClosedAlternating` to simple
graphs. -/
theorem exists_alternatingHamiltonianCycle_of_simple_isClosedAlternating
    {α : Type u} {β : Type v} {G : Graph α β} [G.Simple] {c : G.TwoEdgeColoring}
    (hconn : G.Connected) (hca : G.IsClosedAlternating c)
    (hfac : G.HasAlternatingCycleFactor c) : G.HasAlternatingHamiltonianCycle c :=
  exists_alternatingHamiltonianCycle_of_isClosedAlternating hconn hca hfac

/-- Form of `exists_alternatingHamiltonianCycle_of_isClosedAlternating` taking an explicit
alternating cycle factor `{Cᵢ}`. -/
theorem IsClosedAlternating.hasAlternatingHamiltonianCycle_of_isAlternatingCycleFactor
    {α : Type u} {β : Type v} {G : Graph α β} [G.Loopless] {c : G.TwoEdgeColoring}
    (hca : G.IsClosedAlternating c) (hconn : G.Connected) {k : ℕ} {x : Fin k → α}
    {C : ∀ i : Fin k, G.Walk (x i) (x i)} (hF : G.IsAlternatingCycleFactor c x C) :
    G.HasAlternatingHamiltonianCycle c :=
  exists_alternatingHamiltonianCycle_of_isClosedAlternating hconn hca
    ((hasAlternatingCycleFactor_def G c).mpr ⟨k, x, C, hF⟩)

end AlternatingHamiltonianTheorem

end Graph
