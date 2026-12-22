module

public import PaperLib.Combinatorics.Digraph.Boundary
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle

/-!
# Spanning Vertex-Disjoint Cycle Covers and Directed Cycles

This module develops spanning vertex-disjoint cycle covers (`Digraph.IsVertexDisjointCycleCover`)
via cycle lists (`Digraph.cycleArc`, `Digraph.ofCycleList`), their regularity and $1$-factor
characterizations, the single-orbit Hamiltonicity criterion, and symmetry and arc-count properties
of the standard directed cycle `Digraph.directedCycle`, building on
`PaperLib.Combinatorics.Digraph.Boundary` and
`PaperLib.Combinatorics.Digraph.DirectedPathCycle`:

1. **Cycle arcs and cycle-list digraphs (`Digraph.cycleArc`, `Digraph.ofCycleList`)**:
   cyclic adjacency extracted from a finite list of vertex lists, with monotonicity and isomorphism
   transport.
2. **Spanning vertex-disjoint cycle covers (`Digraph.IsVertexDisjointCycleCover`)**:
   equivalence with $(1, 1)$-regular spanning subdigraphs on finite vertex types
   (`isVertexDisjointCycleCover_iff_outDegree_inDegree_eq_one`), canonical equivalence
   `vertexDisjointCycleCoverEquivOneFactor` with directed $1$-factors `Equiv.Perm V`,
   single-orbit Hamiltonicity criterion
   `IsVertexDisjointCycleCover.hasDirectedHamiltonCycle_iff_permCycleCount_eq_one`,
   cycle-cover characterization `hasDirectedHamiltonCycle_iff_exists_isVertexDisjointCycleCover`,
   and isomorphism transport (`Iso.isVertexDisjointCycleCover_iff`,
   `Iso.exists_isVertexDisjointCycleCover_iff`).
3. **Directed-cycle symmetry and arc count**:
   decidable adjacency (`instDecidableRelDirectedCycleAdj`), vertex-transitivity
   (`isVertexTransitive_directedCycle`), orientation for `3 ≤ n` (`isOriented_directedCycle`),
   and arc count (`arcCount_directedCycle_eq`).

## Main declarations

- `Digraph.cycleArc`, `Digraph.cycleArc_def`, `Digraph.cycleArc_iff`, `Digraph.not_cycleArc_nil`,
  `Digraph.ofCycleList`, `Digraph.ofCycleList_def`, `Digraph.ofCycleList_adj`,
  `Digraph.ofCycleList_nil`
- `Digraph.IsVertexDisjointCycleCover`, `Digraph.isVertexDisjointCycleCover_def`,
  `Digraph.isVertexDisjointCycleCover_iff`, `Digraph.IsVertexDisjointCycleCover.le`,
  `Digraph.IsVertexDisjointCycleCover.mono`
- `Digraph.IsOneFactor.isVertexDisjointCycleCover`,
  `Digraph.isVertexDisjointCycleCover_iff_outDegree_inDegree_eq_one`,
  `Digraph.IsVertexDisjointCycleCover.outDegree_eq_one`,
  `Digraph.IsVertexDisjointCycleCover.inDegree_eq_one`,
  `Digraph.IsVertexDisjointCycleCover.exists_isOneFactor`,
  `Digraph.vertexDisjointCycleCoverEquivOneFactor`,
  `Digraph.vertexDisjointCycleCoverEquivOneFactor_apply_eq_iff`,
  `Digraph.vertexDisjointCycleCoverEquivOneFactor_symm_adj`,
  `Digraph.Iso.isVertexDisjointCycleCover_iff`,
  `Digraph.Iso.exists_isVertexDisjointCycleCover_iff`
- `Digraph.IsVertexDisjointCycleCover.hasDirectedHamiltonCycle_iff_permCycleCount_eq_one`,
  `Digraph.hasDirectedHamiltonCycle_iff_exists_isVertexDisjointCycleCover`
- `Digraph.instDecidableRelDirectedCycleAdj`, `Digraph.isVertexTransitive_directedCycle`,
  `Digraph.isOriented_directedCycle`, `Digraph.arcCount_directedCycle_eq`

## References

* Dave Witte Morris, *Hamiltonicity after reversing the directed edges at a vertex of a
  Cartesian product*, arXiv:2204.02391 (2022) (source licensed under CC BY 4.0).
-/

public section

open Finset Function

namespace Digraph
section CycleCover
variable {V : Type*}

/-- `(u, v)` is a cyclic consecutive arc of a nonempty vertex list `C` at some index `i`. -/
def cycleArc (C : List V) (u v : V) : Prop :=
  ∃ (h : C ≠ []) (i : Fin C.length),
    C[i.val] = u ∧ C[(i.val + 1) % C.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr h)) = v

/-- Definitional unfolding of `Digraph.cycleArc`. -/
lemma cycleArc_def (C : List V) (u v : V) :
    cycleArc C u v =
      ∃ (h : C ≠ []) (i : Fin C.length),
        C[i.val] = u ∧
          C[(i.val + 1) % C.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr h)) = v := (rfl)

/-- Characterization of cyclic consecutive arcs of `C`. -/
theorem cycleArc_iff {C : List V} {u v : V} :
    cycleArc C u v ↔
      ∃ (h : C ≠ []) (i : Fin C.length),
        C[i.val] = u ∧
          C[(i.val + 1) % C.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr h)) = v := .rfl

/-- The empty list has no cyclic arcs. -/
@[simp] theorem not_cycleArc_nil (u v : V) : ¬ cycleArc [] u v := fun ⟨h, _⟩ ↦ h rfl

private lemma mem_of_cycleArc {C : List V} {u v : V} (h : cycleArc C u v) : u ∈ C ∧ v ∈ C := by
  obtain ⟨hne, i, rfl, rfl⟩ := h
  exact ⟨List.getElem_mem i.isLt, List.getElem_mem (Nat.mod_lt _ (List.length_pos_iff.mpr hne))⟩

private lemma IsDirectedCycle.adj_of_cycleArc {D : Digraph V} {C : List V}
    (hC : D.IsDirectedCycle C) {u v : V} (harc : cycleArc C u v) : D.Adj u v := by
  obtain ⟨hne, i, rfl, rfl⟩ := harc
  by_cases hlt : i.val + 1 < C.length
  · simpa [Nat.mod_eq_of_lt hlt] using List.isChain_iff_getElem.mp hC.isChain i.val hlt
  · have hlast : i.val = C.length - 1 := by omega
    have hmod : (i.val + 1) % C.length = 0 := by
      rw [show i.val + 1 = C.length by omega, Nat.mod_self]
    have hu : C[i.val] = C.getLast hne := by rw [List.getLast_eq_getElem]; congr 1
    have hv : C[(i.val + 1) % C.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hne)) =
        C.head hne := by rw [List.head_eq_getElem_zero]; congr 1
    rw [hu, hv]; exact hC.adj_getLast_head

/-- The digraph `ofCycleList Cs` whose arcs are all cyclic consecutive arcs of the lists in `Cs`. -/
def ofCycleList (Cs : List (List V)) : Digraph V where Adj u v := ∃ C ∈ Cs, cycleArc C u v

/-- Definitional unfolding of `Digraph.ofCycleList`. -/
lemma ofCycleList_def (Cs : List (List V)) :
    ofCycleList Cs = ⟨fun u v ↦ ∃ C ∈ Cs, cycleArc C u v⟩ := (rfl)

/-- Adjacency characterization in `Digraph.ofCycleList`. -/
@[simp, grind =] theorem ofCycleList_adj (Cs : List (List V)) (u v : V) :
    (ofCycleList Cs).Adj u v ↔ ∃ C ∈ Cs, cycleArc C u v := .rfl

/-- The cycle-list digraph of the empty list of cycles is `⊥`. -/
@[simp] theorem ofCycleList_nil : ofCycleList ([] : List (List V)) = ⊥ := by ext u v; simp

private lemma isDirectedCycle_ofCycleList_singleton {C : List V} (hne : C ≠ []) (hnd : C.Nodup) :
    (ofCycleList [C]).IsDirectedCycle C := by
  have hpos : 0 < C.length := List.length_pos_iff.mpr hne
  refine ⟨hne, hnd, List.isChain_iff_getElem.mpr fun i hi ↦ ?_, ?_⟩
  · refine ⟨C, List.mem_singleton_self C, hne, ⟨i, by omega⟩, rfl, ?_⟩; simp [Nat.mod_eq_of_lt hi]
  · refine ⟨C, List.mem_singleton_self C, hne, ⟨C.length - 1, by omega⟩,
      (List.getLast_eq_getElem hne).symm, ?_⟩
    have hmod : (C.length - 1 + 1) % C.length = 0 := by
      rw [show C.length - 1 + 1 = C.length by omega, Nat.mod_self]
    rw [List.head_eq_getElem_zero]; congr 1

/-- `H` is a spanning vertex-disjoint cycle cover of `X` if `H ≤ X` and `H = ofCycleList Cs` for a
pairwise vertex-disjoint family `Cs` of directed cycles of `X` whose flatten covers `V`. -/
def IsVertexDisjointCycleCover (X H : Digraph V) : Prop :=
  H ≤ X ∧ ∃ Cs : List (List V),
    (∀ C ∈ Cs, X.IsDirectedCycle C) ∧ Cs.Pairwise List.Disjoint ∧
      (∀ v : V, v ∈ Cs.flatten) ∧ H = ofCycleList Cs

/-- Definitional unfolding of `Digraph.IsVertexDisjointCycleCover`. -/
lemma isVertexDisjointCycleCover_def (X H : Digraph V) :
    X.IsVertexDisjointCycleCover H =
      (H ≤ X ∧ ∃ Cs : List (List V), (∀ C ∈ Cs, X.IsDirectedCycle C) ∧
        Cs.Pairwise List.Disjoint ∧ (∀ v : V, v ∈ Cs.flatten) ∧ H = ofCycleList Cs) := (rfl)

/-- Characterization of `Digraph.IsVertexDisjointCycleCover`. -/
theorem isVertexDisjointCycleCover_iff {X H : Digraph V} :
    X.IsVertexDisjointCycleCover H ↔
      H ≤ X ∧ ∃ Cs : List (List V), (∀ C ∈ Cs, X.IsDirectedCycle C) ∧
        Cs.Pairwise List.Disjoint ∧ (∀ v : V, v ∈ Cs.flatten) ∧ H = ofCycleList Cs := .rfl

/-- Every spanning vertex-disjoint cycle cover `H` of `X` is a spanning subdigraph of `X`. -/
theorem IsVertexDisjointCycleCover.le {X H : Digraph V} (h : X.IsVertexDisjointCycleCover H) :
    H ≤ X := h.1

/-- Spanning vertex-disjoint cycle covers are upward closed in the ambient digraph `X`. -/
theorem IsVertexDisjointCycleCover.mono {X₁ X₂ H : Digraph V} (hle : X₁ ≤ X₂)
    (h : X₁.IsVertexDisjointCycleCover H) : X₂.IsVertexDisjointCycleCover H :=
  let ⟨hHX₁, Cs, hcyc, hdisj, hspan, hH⟩ := h
  ⟨hHX₁.trans hle, Cs, fun C hC ↦ (hcyc C hC).mono hle, hdisj, hspan, hH⟩

private lemma eq_of_pairwise_disjoint_of_mem {Cs : List (List V)}
    (hdisj : Cs.Pairwise List.Disjoint) {C₁ C₂ : List V} (h₁ : C₁ ∈ Cs) (h₂ : C₂ ∈ Cs)
    {v : V} (hv₁ : v ∈ C₁) (hv₂ : v ∈ C₂) : C₁ = C₂ := by
  induction Cs with
  | nil => nomatch h₁
  | cons C rest ih =>
    obtain ⟨hCrest, hrest⟩ := List.pairwise_cons.mp hdisj
    rcases List.mem_cons.mp h₁ with rfl | h₁' <;> rcases List.mem_cons.mp h₂ with rfl | h₂'
    exacts [rfl, (hCrest C₂ h₂' hv₁ hv₂).elim, (hCrest C₁ h₁' hv₂ hv₁).elim, ih hrest h₁' h₂']

private lemma cycleArc_out_singleton {C : List V} (hnd : C.Nodup) {u : V} (hu : u ∈ C) :
    ∃ w₀ : V, ∀ w : V, cycleArc C u w ↔ w = w₀ := by
  have hne : C ≠ [] := List.ne_nil_of_mem hu
  obtain ⟨k, hk, hCk⟩ := List.getElem_of_mem hu
  let i₀ : Fin C.length := ⟨k, hk⟩
  refine ⟨C[(i₀.val + 1) % C.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hne)), fun w ↦
    ⟨?_, fun h ↦ h ▸ ⟨hne, i₀, hCk, rfl⟩⟩⟩
  rintro ⟨_, i, hu', rfl⟩
  have hi : i = i₀ := (List.nodup_iff_injective_getElem.mp hnd) (hu'.trans hCk.symm)
  subst hi; rfl

private lemma cycleArc_in_singleton {C : List V} (hnd : C.Nodup) {v : V} (hv : v ∈ C) :
    ∃ u₀ : V, ∀ u : V, cycleArc C u v ↔ u = u₀ := by
  have hne : C ≠ [] := List.ne_nil_of_mem hv
  have hpos : 0 < C.length := List.length_pos_iff.mpr hne
  obtain ⟨k, hk, hCk⟩ := List.getElem_of_mem hv
  let i₀ : Fin C.length := ⟨(k + C.length - 1) % C.length, Nat.mod_lt _ hpos⟩
  have hsucc_i₀ : (i₀.val + 1) % C.length = k := by
    by_cases hk0 : k = 0
    · subst hk0
      have hi₀ : i₀.val = C.length - 1 := by
        simp only [i₀, zero_add]; exact Nat.mod_eq_of_lt (by omega)
      rw [hi₀, show C.length - 1 + 1 = C.length by omega, Nat.mod_self]
    · have h1 : k + C.length - 1 = C.length + (k - 1) := by omega
      have hi₀ : i₀.val = k - 1 := by
        simp only [i₀, h1, Nat.add_mod_left]; exact Nat.mod_eq_of_lt (by omega)
      rw [hi₀, show k - 1 + 1 = k by omega, Nat.mod_eq_of_lt hk]
  refine ⟨C[i₀.val], fun u ↦ ⟨?_, fun h ↦ h ▸ ⟨hne, i₀, rfl, by simpa [hsucc_i₀] using hCk⟩⟩⟩
  rintro ⟨_, i, rfl, hi_next⟩
  have hfin : (⟨(i.val + 1) % C.length, Nat.mod_lt _ hpos⟩ : Fin C.length) = ⟨k, hk⟩ :=
    (List.nodup_iff_injective_getElem.mp hnd) (hi_next.trans hCk.symm)
  have hmod_eq : (i.val + 1) % C.length = k := Fin.mk.inj hfin
  have hi_eq : i.val = i₀.val := by
    by_cases hlast : i.val + 1 < C.length
    · have hk_eq : k = i.val + 1 := hmod_eq.symm.trans (Nat.mod_eq_of_lt hlast)
      have h1 : k + C.length - 1 = C.length + i.val := by omega
      simp only [i₀, h1, Nat.add_mod_left, Nat.mod_eq_of_lt i.isLt]
    · have hi_last : i.val = C.length - 1 := by omega
      have hk_zero : k = 0 := by
        rw [show i.val + 1 = C.length by omega, Nat.mod_self] at hmod_eq; exact hmod_eq.symm
      simp only [i₀, hk_zero, zero_add, hi_last]; exact (Nat.mod_eq_of_lt (by omega)).symm
  congr 1

/-- Every directed 1-factor `σ` of a finite digraph `X` generates a spanning vertex-disjoint cycle
cover `⟨fun u v ↦ σ u = v⟩` of `X`. -/
theorem IsOneFactor.isVertexDisjointCycleCover [Finite V] {X : Digraph V}
    {σ : Equiv.Perm V} (hσ : X.IsOneFactor σ) :
    X.IsVertexDisjointCycleCover ⟨fun u v ↦ σ u = v⟩ := by
  cases nonempty_fintype V
  let H : Digraph V := ⟨fun u v ↦ σ u = v⟩
  have hHX : H ≤ X := fun u v huv ↦ huv ▸ hσ u
  have hσH : H.IsOneFactor σ := fun _ ↦ rfl
  obtain ⟨Cs, -, hcycH, hdisj, hcov, -⟩ := hσH.exists_cycle_decomposition
  refine ⟨hHX, Cs, fun C hC ↦ (hcycH C hC).mono hHX, hdisj,
    fun v ↦ List.mem_flatten.mpr (hcov v), ?_⟩
  ext u v; simp only [ofCycleList_adj]
  refine ⟨fun huv ↦ ?_, fun ⟨C, hC, harc⟩ ↦ (hcycH C hC).adj_of_cycleArc harc⟩
  obtain ⟨C, hC, huC⟩ := hcov u
  obtain ⟨k, hk, hCk⟩ := List.getElem_of_mem huC
  have hne : C ≠ [] := (hcycH C hC).ne_nil
  let w : V := C[(k + 1) % C.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hne))
  have harc : cycleArc C u w := ⟨hne, ⟨k, hk⟩, hCk, rfl⟩
  exact ⟨C, hC, (((hcycH C hC).adj_of_cycleArc harc).symm.trans huv) ▸ harc⟩

private lemma exists_perm_of_outDegree_inDegree_eq_one [Fintype V] {H : Digraph V}
    (hdeg : ∀ v : V, H.outDegree v = 1 ∧ H.inDegree v = 1) :
    ∃ σ : Equiv.Perm V, ∀ u v : V, H.Adj u v ↔ σ u = v := by
  have hout : ∀ u : V, ∃ w : V, H.outNeighborSet u = {w} := fun u ↦
    Set.ncard_eq_one.mp ((outDegree_def H u).symm.trans (hdeg u).1)
  have hin : ∀ v : V, ∃ u : V, H.inNeighborSet v = {u} := fun v ↦
    Set.ncard_eq_one.mp ((inDegree_def H v).symm.trans (hdeg v).2)
  let f : V → V := fun u ↦ Classical.choose (hout u)
  let g : V → V := fun v ↦ Classical.choose (hin v)
  have hf : ∀ u w : V, H.Adj u w ↔ w = f u := fun u w ↦ by
    change w ∈ H.outNeighborSet u ↔ w = f u
    rw [Classical.choose_spec (hout u), Set.mem_singleton_iff]
  have hg : ∀ u v : V, H.Adj u v ↔ u = g v := fun u v ↦ by
    change u ∈ H.inNeighborSet v ↔ u = g v
    rw [Classical.choose_spec (hin v), Set.mem_singleton_iff]
  exact ⟨⟨f, g, fun u ↦ ((hg u (f u)).mp ((hf u (f u)).mpr rfl)).symm,
    fun v ↦ ((hf (g v) v).mp ((hg (g v) v).mpr rfl)).symm⟩, fun u v ↦ (hf u v).trans eq_comm⟩

/-- **Degree-1 characterization of spanning vertex-disjoint cycle covers**: on a finite vertex type,
`H` is a spanning vertex-disjoint cycle cover of `X` if and only if `H ≤ X` and every vertex has
outdegree `1` and indegree `1` in `H`. -/
theorem isVertexDisjointCycleCover_iff_outDegree_inDegree_eq_one [Fintype V]
    {X H : Digraph V} :
    X.IsVertexDisjointCycleCover H ↔
      H ≤ X ∧ ∀ v : V, H.outDegree v = 1 ∧ H.inDegree v = 1 := by
  constructor
  · rintro ⟨hHX, Cs, hcyc, hdisj, hspan, rfl⟩
    refine ⟨hHX, fun v ↦ ?_⟩
    obtain ⟨C₀, hC₀, hvC₀⟩ := List.mem_flatten.mp (hspan v)
    have hnd : C₀.Nodup := (hcyc C₀ hC₀).nodup
    obtain ⟨w₀, hw₀⟩ := cycleArc_out_singleton hnd hvC₀
    obtain ⟨u₀, hu₀⟩ := cycleArc_in_singleton hnd hvC₀
    have hout_set : (ofCycleList Cs).outNeighborSet v = {w₀} := by
      ext w; simp only [mem_outNeighborSet_iff, ofCycleList_adj, Set.mem_singleton_iff, ← hw₀ w]
      exact ⟨fun ⟨C, hC, harc⟩ ↦ eq_of_pairwise_disjoint_of_mem hdisj hC hC₀
        (mem_of_cycleArc harc).1 hvC₀ ▸ harc, fun harc ↦ ⟨C₀, hC₀, harc⟩⟩
    have hin_set : (ofCycleList Cs).inNeighborSet v = {u₀} := by
      ext u; simp only [mem_inNeighborSet_iff, ofCycleList_adj, Set.mem_singleton_iff, ← hu₀ u]
      exact ⟨fun ⟨C, hC, harc⟩ ↦ eq_of_pairwise_disjoint_of_mem hdisj hC hC₀
        (mem_of_cycleArc harc).2 hvC₀ ▸ harc, fun harc ↦ ⟨C₀, hC₀, harc⟩⟩
    rw [outDegree_def, inDegree_def, hout_set, hin_set, Set.ncard_singleton, Set.ncard_singleton]
    exact ⟨rfl, rfl⟩
  · rintro ⟨hHX, hdeg⟩
    obtain ⟨σ, hσ_iff⟩ := exists_perm_of_outDegree_inDegree_eq_one hdeg
    have hσX : X.IsOneFactor σ := fun u ↦ hHX ((hσ_iff u (σ u)).mpr rfl)
    have hH_eq : H = ⟨fun u v ↦ σ u = v⟩ := by ext u v; exact hσ_iff u v
    rw [hH_eq]; exact hσX.isVertexDisjointCycleCover

/-- Every vertex in a spanning vertex-disjoint cycle cover on a finite type has outdegree `1`. -/
theorem IsVertexDisjointCycleCover.outDegree_eq_one [Fintype V] {X H : Digraph V}
    (h : X.IsVertexDisjointCycleCover H) (v : V) : H.outDegree v = 1 :=
  ((isVertexDisjointCycleCover_iff_outDegree_inDegree_eq_one.mp h).2 v).1

/-- Every vertex in a spanning vertex-disjoint cycle cover on a finite type has indegree `1`. -/
theorem IsVertexDisjointCycleCover.inDegree_eq_one [Fintype V] {X H : Digraph V}
    (h : X.IsVertexDisjointCycleCover H) (v : V) : H.inDegree v = 1 :=
  ((isVertexDisjointCycleCover_iff_outDegree_inDegree_eq_one.mp h).2 v).2

/-- Every spanning vertex-disjoint cycle cover `H` of a finite digraph `X` is represented by a
directed 1-factor `σ` of `X` satisfying `H.Adj u v ↔ σ u = v`. -/
theorem IsVertexDisjointCycleCover.exists_isOneFactor [Finite V] {X H : Digraph V}
    (hH : X.IsVertexDisjointCycleCover H) :
    ∃ σ : Equiv.Perm V, X.IsOneFactor σ ∧ ∀ u v : V, H.Adj u v ↔ σ u = v := by
  cases nonempty_fintype V
  obtain ⟨σ, hσ⟩ := exists_perm_of_outDegree_inDegree_eq_one
    (isVertexDisjointCycleCover_iff_outDegree_inDegree_eq_one.mp hH).2
  exact ⟨σ, fun u ↦ hH.le ((hσ u (σ u)).mpr rfl), hσ⟩

/-- Canonical equivalence between spanning vertex-disjoint cycle covers of a finite digraph `X` and
directed 1-factors `σ : Equiv.Perm V` of `X`. -/
noncomputable def vertexDisjointCycleCoverEquivOneFactor [Finite V] (X : Digraph V) :
    {H : Digraph V // X.IsVertexDisjointCycleCover H} ≃ {σ : Equiv.Perm V // X.IsOneFactor σ} where
  toFun H := ⟨H.property.exists_isOneFactor.choose, H.property.exists_isOneFactor.choose_spec.1⟩
  invFun σ := ⟨⟨fun u v ↦ σ.val u = v⟩, σ.property.isVertexDisjointCycleCover⟩
  left_inv H := by
    apply Subtype.ext; ext u v; exact (H.property.exists_isOneFactor.choose_spec.2 u v).symm
  right_inv σ := Subtype.ext <| Equiv.ext fun u ↦ by
    have hspec := σ.property.isVertexDisjointCycleCover.exists_isOneFactor.choose_spec.2
    exact ((hspec u _).mpr rfl).symm

/-- Applying the 1-factor associated to a cycle cover `H` sends `u` to `v` iff `H.1.Adj u v`. -/
@[simp] theorem vertexDisjointCycleCoverEquivOneFactor_apply_eq_iff [Finite V] (X : Digraph V)
    (H : {H : Digraph V // X.IsVertexDisjointCycleCover H}) (u v : V) :
    (X.vertexDisjointCycleCoverEquivOneFactor H).val u = v ↔ H.val.Adj u v :=
  (H.property.exists_isOneFactor.choose_spec.2 u v).symm

/-- Adjacency in the cycle cover associated to a 1-factor `σ` holds iff `σ.1 u = v`. -/
@[simp] theorem vertexDisjointCycleCoverEquivOneFactor_symm_adj [Finite V] (X : Digraph V)
    (σ : {σ : Equiv.Perm V // X.IsOneFactor σ}) (u v : V) :
    ((X.vertexDisjointCycleCoverEquivOneFactor).symm σ).val.Adj u v ↔ σ.val u = v := .rfl

/-- **Single-cycle Hamiltonicity criterion**: on a nonempty finite vertex type, a spanning
vertex-disjoint cycle cover `H` of `X` has a directed Hamilton cycle if and only if its associated
1-factor permutation has exactly one cycle orbit. -/
theorem IsVertexDisjointCycleCover.hasDirectedHamiltonCycle_iff_permCycleCount_eq_one
    [Fintype V] [Nonempty V] {X H : Digraph V} (hH : X.IsVertexDisjointCycleCover H) :
    H.HasDirectedHamiltonCycle ↔
      permCycleCount (X.vertexDisjointCycleCoverEquivOneFactor ⟨H, hH⟩).val = 1 := by
  classical
  set σ : Equiv.Perm V := (X.vertexDisjointCycleCoverEquivOneFactor ⟨H, hH⟩).val
  have hσ_adj : ∀ u v : V, σ u = v ↔ H.Adj u v :=
    X.vertexDisjointCycleCoverEquivOneFactor_apply_eq_iff ⟨H, hH⟩
  have hσH : H.IsOneFactor σ := fun u ↦ (hσ_adj u (σ u)).mp rfl
  obtain ⟨Cs, hlen, hcyc, hdisj, hcov, -⟩ := hσH.exists_cycle_decomposition
  have hspan : ∀ v : V, v ∈ Cs.flatten := fun v ↦ List.mem_flatten.mpr (hcov v)
  have hsum : (Cs.map List.length).sum = Fintype.card V := by
    have hflat_nd : Cs.flatten.Nodup :=
      List.nodup_flatten.mpr ⟨fun C hC ↦ (hcyc C hC).nodup, hdisj⟩
    have htoFinset : Cs.flatten.toFinset = Finset.univ := by ext v; simp [hspan v]
    rw [← List.length_flatten, ← List.toFinset_card_of_nodup hflat_nd, htoFinset,
      Finset.card_univ]
  rw [← hlen]
  constructor
  · intro hham
    obtain ⟨ψ, hψ⟩ := hasDirectedHamiltonCycle_iff.mp hham
    have : NeZero (Fintype.card V) := ⟨Fintype.card_ne_zero⟩
    obtain ⟨C₀, hC₀, h0⟩ := hcov (ψ 0)
    have hC_step : ∀ ⦃C : List V⦄, C ∈ Cs → ∀ ⦃x : V⦄, x ∈ C → σ x ∈ C := fun C hC x hx ↦ by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      have hne : C ≠ [] := (hcyc C hC).ne_nil
      let w : V := C[(k + 1) % C.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hne))
      have hw : σ C[k] = w :=
        (hσ_adj _ w).mpr ((hcyc C hC).adj_of_cycleArc ⟨hne, ⟨k, hk⟩, rfl, rfl⟩)
      exact hw ▸ List.getElem_mem _
    have hψ_nat : ∀ n : ℕ, ψ (n : ZMod (Fintype.card V)) ∈ C₀ := fun n ↦ by
      induction n with
      | zero => simpa using h0
      | succ n ih =>
        have hstep : σ (ψ (n : ZMod (Fintype.card V))) = ψ ((n : ZMod (Fintype.card V)) + 1) :=
          (hσ_adj _ _).mpr (hψ (n : ZMod (Fintype.card V)))
        simpa [Nat.cast_succ, hstep] using hC_step hC₀ ih
    have hall : ∀ w : V, w ∈ C₀ := fun w ↦ by
      have hw := hψ_nat (ψ.symm w).val; rwa [ZMod.natCast_zmod_val, ψ.apply_symm_apply] at hw
    cases Cs with
    | nil => nomatch hC₀
    | cons C₁ rest =>
      cases rest with
      | nil => rfl
      | cons C₂ rest' =>
        obtain ⟨x₁, hx₁⟩ := List.exists_mem_of_ne_nil C₁ (hcyc C₁ (List.mem_cons_self ..)).ne_nil
        obtain ⟨x₂, hx₂⟩ := List.exists_mem_of_ne_nil C₂
          (hcyc C₂ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).ne_nil
        have hC₁_disj := (List.pairwise_cons.mp hdisj).1
        rcases List.mem_cons.mp hC₀ with rfl | hC₀_rest
        · exact (hC₁_disj C₂ (List.mem_cons_self ..) (hall x₂) hx₂).elim
        · exact (hC₁_disj C₀ hC₀_rest hx₁ (hall x₁)).elim
  · intro hlen1
    obtain ⟨C, rfl⟩ := List.length_eq_one_iff.mp hlen1
    exact (hcyc C (List.mem_singleton_self C)).hasDirectedHamiltonCycle_of_length_eq_card
      (by simpa using hsum)

/-- A finite digraph `X` has a directed Hamilton cycle if and only if `X` admits a spanning
vertex-disjoint cycle cover `H` that itself has a directed Hamilton cycle. -/
theorem hasDirectedHamiltonCycle_iff_exists_isVertexDisjointCycleCover [Fintype V]
    {X : Digraph V} :
    X.HasDirectedHamiltonCycle ↔
      ∃ H : Digraph V, X.IsVertexDisjointCycleCover H ∧ H.HasDirectedHamiltonCycle := by
  refine ⟨fun hham ↦ ?_, fun ⟨_, hH, hham⟩ ↦ hham.mono hH.le⟩
  classical
  obtain ⟨C, hC, hlen⟩ := exists_isDirectedCycle_length_card_iff_hasDirectedHamiltonCycle.mpr hham
  refine ⟨ofCycleList [C], ⟨?_, [C], ?_, List.pairwise_singleton _ _, ?_, rfl⟩,
    (isDirectedCycle_ofCycleList_singleton hC.ne_nil hC.nodup
      ).hasDirectedHamiltonCycle_of_length_eq_card hlen⟩
  · intro u v huv
    obtain ⟨C', hC', harc⟩ := (ofCycleList_adj [C] u v).mp huv
    exact hC.adj_of_cycleArc ((List.mem_singleton.mp hC') ▸ harc)
  · intro C' hC'; exact (List.mem_singleton.mp hC') ▸ hC
  · intro v
    have htoFinset : C.toFinset = Finset.univ :=
      Finset.eq_univ_of_card C.toFinset (by rw [List.toFinset_card_of_nodup hC.nodup, hlen])
    simpa using List.mem_toFinset.mp (htoFinset ▸ Finset.mem_univ v)

private lemma isDirectedCycle_map_iso {V₁ V₂ : Type*} {X₁ : Digraph V₁} {X₂ : Digraph V₂}
    (φ : X₁.Iso X₂) {C : List V₁} (hC : X₁.IsDirectedCycle C) :
    X₂.IsDirectedCycle (C.map φ) :=
  ⟨fun h ↦ hC.ne_nil (List.map_eq_nil_iff.mp h), hC.nodup.map φ.injective,
    by rw [List.isChain_map]; exact hC.isChain.imp fun _ _ hadj ↦ φ.map_rel_iff.mpr hadj,
    by rw [List.getLast_map, List.head_map]; exact φ.map_rel_iff.mpr hC.adj_getLast_head⟩

private lemma cycleArc_map_iff_of_injective {V₁ V₂ : Type*} {f : V₁ → V₂} (hf : Injective f)
    (C : List V₁) (u v : V₁) : cycleArc (C.map f) (f u) (f v) ↔ cycleArc C u v := by
  constructor
  · rintro ⟨hne_map, i, hi_u, hi_v⟩
    have hne : C ≠ [] := fun h ↦ hne_map (by simp [h])
    let i' : Fin C.length := ⟨i.val, by simpa using i.isLt⟩
    exact ⟨hne, i', hf (by simpa [i'] using hi_u), hf (by simpa [i', List.length_map] using hi_v)⟩
  · rintro ⟨hne, i, rfl, rfl⟩
    exact ⟨fun h ↦ hne (List.map_eq_nil_iff.mp h), ⟨i.val, by simp [i.isLt]⟩,
      by simp, by simp [List.length_map]⟩

private lemma isVertexDisjointCycleCover_of_iso {V₁ V₂ : Type*} {X₁ H₁ : Digraph V₁}
    {X₂ H₂ : Digraph V₂} (φ : X₁.Iso X₂) (hH : ∀ u v : V₁, H₁.Adj u v ↔ H₂.Adj (φ u) (φ v))
    (h₁ : X₁.IsVertexDisjointCycleCover H₁) : X₂.IsVertexDisjointCycleCover H₂ := by
  obtain ⟨hH₁X₁, Cs₁, hcyc₁, hdisj₁, hspan₁, hH₁eq⟩ := h₁
  refine ⟨fun x y hxy ↦ ?_, Cs₁.map (List.map φ), ?_, ?_, ?_, ?_⟩
  · have hxy₁ : H₁.Adj (φ.symm x) (φ.symm y) := (hH (φ.symm x) (φ.symm y)).mpr (by simpa using hxy)
    simpa using φ.map_rel_iff.mpr (hH₁X₁ hxy₁)
  · intro C₂ hC₂; obtain ⟨C₁, hC₁, rfl⟩ := List.mem_map.mp hC₂
    exact isDirectedCycle_map_iso φ (hcyc₁ C₁ hC₁)
  · rw [List.pairwise_map]
    refine hdisj₁.imp fun {A B} hAB w hwA hwB ↦ ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hwA; obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hwB
    exact hAB ha (φ.injective hfb ▸ hb)
  · intro w; obtain ⟨C₁, hC₁, hw₁⟩ := List.mem_flatten.mp (hspan₁ (φ.symm w))
    exact List.mem_flatten.mpr ⟨C₁.map φ, List.mem_map_of_mem hC₁,
      by simpa using List.mem_map_of_mem (f := φ) hw₁⟩
  · ext x y; obtain ⟨u, rfl⟩ := φ.surjective x; obtain ⟨v, rfl⟩ := φ.surjective y
    rw [← hH u v, hH₁eq, ofCycleList_adj, ofCycleList_adj]
    refine ⟨fun ⟨C₁, hC₁, harc⟩ ↦ ⟨C₁.map φ, List.mem_map_of_mem hC₁,
      (cycleArc_map_iff_of_injective φ.injective C₁ u v).mpr harc⟩, ?_⟩
    rintro ⟨C₂, hC₂, harc⟩; obtain ⟨C₁, hC₁, rfl⟩ := List.mem_map.mp hC₂
    exact ⟨C₁, hC₁, (cycleArc_map_iff_of_injective φ.injective C₁ u v).mp harc⟩

/-- Transport `Digraph.IsVertexDisjointCycleCover` along a digraph isomorphism `φ : X₁.Iso X₂`. -/
theorem Iso.isVertexDisjointCycleCover_iff {V₁ V₂ : Type*} {X₁ H₁ : Digraph V₁}
    {X₂ H₂ : Digraph V₂} (φ : X₁.Iso X₂) (hH : ∀ u v : V₁, H₁.Adj u v ↔ H₂.Adj (φ u) (φ v)) :
    X₁.IsVertexDisjointCycleCover H₁ ↔ X₂.IsVertexDisjointCycleCover H₂ :=
  ⟨isVertexDisjointCycleCover_of_iso φ hH,
    isVertexDisjointCycleCover_of_iso φ.symm fun x y ↦ by
      simpa using (hH (φ.symm x) (φ.symm y)).symm⟩

/-- Digraph isomorphisms preserve and reflect existence of a vertex-disjoint cycle cover. -/
theorem Iso.exists_isVertexDisjointCycleCover_iff {V₁ V₂ : Type*} {X₁ : Digraph V₁}
    {X₂ : Digraph V₂} (φ : X₁.Iso X₂) :
    (∃ H₁ : Digraph V₁, X₁.IsVertexDisjointCycleCover H₁) ↔
      ∃ H₂ : Digraph V₂, X₂.IsVertexDisjointCycleCover H₂ :=
  ⟨fun ⟨H₁, h₁⟩ ↦ ⟨⟨fun x y ↦ H₁.Adj (φ.symm x) (φ.symm y)⟩,
      (φ.isVertexDisjointCycleCover_iff fun u v ↦ by simp).mp h₁⟩,
    fun ⟨H₂, h₂⟩ ↦ ⟨⟨fun u v ↦ H₂.Adj (φ u) (φ v)⟩,
      (φ.isVertexDisjointCycleCover_iff fun _ _ ↦ .rfl).mpr h₂⟩⟩

end CycleCover

section DirectedCycleSymmetry

/-- Decidability of adjacency in `Digraph.directedCycle n`. -/
instance instDecidableRelDirectedCycleAdj (n : ℕ) :
    DecidableRel (directedCycle n).Adj :=
  fun i j ↦ decidable_of_iff ((i.val + 1) % n = j.val) (directedCycle_adj i j).symm

private lemma directedCycle_shift_adj {n : ℕ} (d x y : Fin n)
    (hxy : (directedCycle n).Adj x y) : (directedCycle n).Adj (x + d) (y + d) := by
  rw [directedCycle_adj] at hxy ⊢
  calc
    ((x + d).val + 1) % n = ((x.val + d.val) % n + 1) % n := rfl
    _ = (x.val + d.val + 1) % n := Nat.mod_add_mod _ _ _
    _ = ((x.val + 1) + d.val) % n := by congr 1; omega
    _ = ((x.val + 1) % n + d.val) % n := (Nat.mod_add_mod _ _ _).symm
    _ = (y.val + d.val) % n := by rw [hxy]
    _ = (y + d).val := rfl

/-- Every standard directed cycle `directedCycle n` on `Fin n` is vertex-transitive. -/
theorem isVertexTransitive_directedCycle (n : ℕ) : (directedCycle n).IsVertexTransitive := by
  intro u v; have : NeZero n := ⟨u.pos.ne'⟩; let d : Fin n := v - u
  refine ⟨{ toEquiv := Equiv.addRight d
            map_rel_iff' := fun {x y} ↦ ⟨fun h ↦ ?_, directedCycle_shift_adj d x y⟩ },
    add_sub_cancel u v⟩
  simpa [add_neg_cancel_right] using directedCycle_shift_adj (-d) (x + d) (y + d) h

/-- For `3 ≤ n`, the directed cycle `directedCycle n` is oriented (asymmetric). -/
theorem isOriented_directedCycle {n : ℕ} (hn : 3 ≤ n) : (directedCycle n).IsOriented := by
  intro i j hij hji; rw [directedCycle_adj] at hij hji
  have hi2 : (i.val + 2) % n = i.val := calc
    (i.val + 2) % n = ((i.val + 1) + 1) % n := rfl
    _ = ((i.val + 1) % n + 1) % n := (Nat.mod_add_mod _ _ _).symm
    _ = (j.val + 1) % n := by rw [hij]
    _ = i.val := hji
  have hilt : i.val < n := i.isLt
  by_cases h1 : i.val + 2 < n
  · rw [Nat.mod_eq_of_lt h1] at hi2; omega
  · have h2 : i.val + 2 - n < n := by omega
    have hmod : (i.val + 2) % n = i.val + 2 - n := calc
      (i.val + 2) % n = (n + (i.val + 2 - n)) % n := by congr 1; omega
      _ = i.val + 2 - n := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt h2]
    rw [hmod] at hi2; omega

private lemma outDegree_directedCycle_aux (n : ℕ) (i : Fin n) :
    (directedCycle n).outDegree i = 1 := by
  let j₀ : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩
  have hset : (directedCycle n).outNeighborSet i = {j₀} := by
    ext j; simp [mem_outNeighborSet_iff, directedCycle_adj, j₀, Fin.ext_iff, eq_comm]
  rw [outDegree_def, hset, Set.ncard_singleton]

/-- The directed cycle `directedCycle n` has exactly `n` directed arcs. -/
theorem arcCount_directedCycle_eq (n : ℕ) : (directedCycle n).arcCount = n := by
  rw [← sum_outDegree_eq_arcCount]; simp [outDegree_directedCycle_aux]

end DirectedCycleSymmetry
end Digraph
