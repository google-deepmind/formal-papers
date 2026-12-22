module

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.Digraph.Tournament
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Directed Circumference and Bondy's Chromatic–Circumference Theorem

This module develops the theory of directed cycle lengths (`Digraph.HasDirectedCycleOfLength`),
the directed circumference (`Digraph.circumference`), and Bondy's chromatic–circumference theorem
(Bondy, *Diconnected orientations and a conjecture of Las Vergnas*, J. London Math. Soc. (2) **14**
(1976), 277–282) for directed graphs (`Digraph V`, permitting self-loops unless excluded
explicitly) on universe-polymorphic vertex types:

1. **Directed cycle lengths and circumference** (`Digraph.HasDirectedCycleOfLength`,
   `Digraph.circumference`):
   positivity and loopless `≥ 2` lower bounds, finite cardinality upper bounds (`Nat.card V` and
   `Fintype.card V`), upward monotonicity along spanning subdigraphs and induced subdigraphs,
   converse and isomorphism invariance, exact equivalence between existence of a directed cycle and
   failure of `Digraph.IsAcyclic` on arbitrary vertex types, attainment of `D.circumference` by a
   maximum-length directed cycle on finite non-acyclic digraphs, and the Hamilton-cycle criterion
   `D.circumference = Fintype.card V ↔ D.HasDirectedHamiltonCycle` alongside Moon–Camion
   pancyclic circumference for strongly connected tournaments.
2. **Bondy's chromatic–circumference theorem (1976)**:
   for every finite strongly connected loopless digraph `D` on at least two vertices
   (`[Finite V] [Nontrivial V]`), the inclusive underlying simple graph `D.toSimpleGraphInclusive`
   is properly `D.circumference`-colorable
   (`Digraph.IsStronglyConnected.colorable_toSimpleGraphInclusive_circumference`), and hence
   `D.toSimpleGraphInclusive.chromaticNumber ≤ D.circumference`
   (`Digraph.IsStronglyConnected.chromaticNumber_toSimpleGraphInclusive_le_circumference`),
   proved via Bondy's periodic source-peeling-and-reattachment dynamics on maximal acyclic spanning
   subdigraphs and longest-incoming-walk potentials, together with corollaries for strongly
   connected simple-graph orientations (`Digraph.IsOrientationOf`).
3. **Base-case and hypothesis-sharpness witnesses**:
   singleton sharpness on `Fin 1` showing `[Nontrivial V]` cannot be dropped, acyclic non-strong
   sharpness on `Fin 2` showing `IsStronglyConnected` cannot be dropped, and positive sharp equality
   `circumference = chromaticNumber = 3` on `Digraph.cycTournamentFinThree`.

## Main declarations

- `Digraph.HasDirectedCycleOfLength`, `Digraph.hasDirectedCycleOfLength_def`,
  `Digraph.hasDirectedCycleOfLength_iff`, `Digraph.IsDirectedCycle.hasDirectedCycleOfLength`,
  `Digraph.not_isAcyclic_iff_exists_hasDirectedCycleOfLength`
- `Digraph.circumference`, `Digraph.circumference_def`,
  `Digraph.circumference_eq_zero_of_isAcyclic`,
  `Digraph.circumference_eq_zero_iff_isAcyclic`, `Digraph.circumference_le_natCard`,
  `Digraph.circumference_le_card`, `Digraph.circumference_le_iff`,
  `Digraph.circumference_mono`, `Digraph.circumference_induce_le`,
  `Digraph.circumference_reverse`, `Digraph.Iso.circumference_eq`,
  `Digraph.exists_isDirectedCycle_length_eq_circumference`,
  `Digraph.two_le_circumference_of_not_isAcyclic`,
  `Digraph.circumference_eq_card_iff_hasDirectedHamiltonCycle`,
  `Digraph.IsTournament.circumference_eq_card_of_isStronglyConnected`
- `Digraph.IsStronglyConnected.colorable_toSimpleGraphInclusive_circumference`,
  `Digraph.IsStronglyConnected.chromaticNumber_toSimpleGraphInclusive_le_circumference`,
  `Digraph.IsOrientationOf.colorable_circumference_of_isStronglyConnected`,
  `Digraph.IsOrientationOf.chromaticNumber_le_circumference_of_isStronglyConnected`
- `Digraph.not_colorable_toSimpleGraphInclusive_circumference_bot_fin_one`,
  `Digraph.chromaticNumber_toSimpleGraphInclusive_bot_fin_one`,
  `Digraph.circumference_cycTournamentFinThree`,
  `Digraph.chromaticNumber_toSimpleGraphInclusive_cycTournamentFinThree`,
  `Digraph.exists_fin_two_isLoopless_not_isStronglyConnected_not_colorable`

## References

* Jiangdong Ai, Stefanie Gerke, Gregory Gutin, Anders Yeo, Yacong Zhou, *Bounds on Maximum
  Weight Directed Cut*, arXiv:2304.10202 (2023) (source licensed under CC BY 4.0).
-/

public section

open Finset Function Relation

namespace Digraph

/-! ### Section 1: Directed Cycle Lengths and Circumference -/

section CycleLengthAndCircumference
variable {V W : Type*}

/-- A digraph `D` contains a directed cycle of length `m` if some duplicate-free nonempty vertex
list `C` forms a directed cycle (`Digraph.IsDirectedCycle`) in `D` of length `m`. -/
def HasDirectedCycleOfLength (D : Digraph V) (m : ℕ) : Prop :=
  ∃ C : List V, D.IsDirectedCycle C ∧ C.length = m

/-- Definitional unfolding of `Digraph.HasDirectedCycleOfLength`. -/
lemma hasDirectedCycleOfLength_def (D : Digraph V) (m : ℕ) :
    D.HasDirectedCycleOfLength m = ∃ C : List V, D.IsDirectedCycle C ∧ C.length = m := by rfl

/-- Characterization of `Digraph.HasDirectedCycleOfLength` via `Digraph.IsDirectedCycle`. -/
@[grind =]
theorem hasDirectedCycleOfLength_iff {D : Digraph V} {m : ℕ} :
    D.HasDirectedCycleOfLength m ↔ ∃ C : List V, D.IsDirectedCycle C ∧ C.length = m := by rfl

/-- Any directed cycle `C` in `D` witnesses `D.HasDirectedCycleOfLength C.length`. -/
theorem IsDirectedCycle.hasDirectedCycleOfLength {D : Digraph V} {C : List V}
    (hC : D.IsDirectedCycle C) : D.HasDirectedCycleOfLength C.length :=
  ⟨C, hC, rfl⟩

/-- Every directed cycle length in a digraph is strictly positive. -/
theorem HasDirectedCycleOfLength.pos {D : Digraph V} {m : ℕ}
    (h : D.HasDirectedCycleOfLength m) : 0 < m := by
  obtain ⟨C, hC, rfl⟩ := h
  exact hC.isDirectedPath.length_pos

/-- In a loopless digraph, every directed cycle has length at least `2`. -/
theorem HasDirectedCycleOfLength.two_le_of_isLoopless {D : Digraph V} {m : ℕ}
    (h : D.HasDirectedCycleOfLength m) (hloop : D.IsLoopless) : 2 ≤ m := by
  obtain ⟨C, hC, rfl⟩ := h
  exact hC.two_le_length_of_isLoopless hloop

/-- On a `Fintype` vertex type `V`, every directed cycle length in `D` is at most
`Fintype.card V`. -/
theorem HasDirectedCycleOfLength.le_card [Fintype V] {D : Digraph V} {m : ℕ}
    (h : D.HasDirectedCycleOfLength m) : m ≤ Fintype.card V := by
  classical
  obtain ⟨C, hC, rfl⟩ := h
  rw [← List.toFinset_card_of_nodup hC.nodup]
  exact Finset.card_le_univ _

/-- On a finite vertex type `V`, every directed cycle length in `D` is at most `Nat.card V`. -/
theorem HasDirectedCycleOfLength.le_natCard [Finite V] {D : Digraph V} {m : ℕ}
    (h : D.HasDirectedCycleOfLength m) : m ≤ Nat.card V := by
  cases nonempty_fintype V
  rw [Nat.card_eq_fintype_card]
  exact h.le_card

/-- Spanning subdigraph inclusion preserves `HasDirectedCycleOfLength`. -/
theorem HasDirectedCycleOfLength.mono {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) {m : ℕ}
    (h : D₁.HasDirectedCycleOfLength m) : D₂.HasDirectedCycleOfLength m := by
  obtain ⟨C, hC, rfl⟩ := h
  exact ⟨C, hC.mono hle, rfl⟩

/-- Induced subdigraph cycle lengths lift to the ambient digraph. -/
theorem HasDirectedCycleOfLength.induce {D : Digraph V} {S : Set V} {m : ℕ}
    (h : (D.induce S).HasDirectedCycleOfLength m) : D.HasDirectedCycleOfLength m := by
  obtain ⟨C, hC, rfl⟩ := h
  exact ⟨C.map Subtype.val, hC.map_subtypeVal, List.length_map _⟩

private lemma isDirectedCycle_reverse_of_isDirectedCycle {D : Digraph V} {C : List V}
    (hC : D.IsDirectedCycle C) : D.reverse.IsDirectedCycle C.reverse := by
  have hne : C.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hC.ne_nil
  have hnd : C.reverse.Nodup := List.nodup_reverse.mpr hC.nodup
  have hch : C.reverse.IsChain D.reverse.Adj := by
    rw [List.isChain_reverse]
    exact hC.isChain
  refine ⟨hne, hnd, hch, ?_⟩
  rw [List.getLast_reverse, List.head_reverse, reverse_adj]
  exact hC.adj_getLast_head

/-- Arc reversal preserves and reflects directed cycle lengths. -/
@[simp]
theorem hasDirectedCycleOfLength_reverse_iff {D : Digraph V} {m : ℕ} :
    D.reverse.HasDirectedCycleOfLength m ↔ D.HasDirectedCycleOfLength m := by
  refine ⟨fun ⟨C, hC, hlen⟩ ↦ ?_, fun ⟨C, hC, hlen⟩ ↦ ?_⟩
  · exact ⟨C.reverse, by simpa using isDirectedCycle_reverse_of_isDirectedCycle hC,
      (List.length_reverse).trans hlen⟩
  · exact ⟨C.reverse, isDirectedCycle_reverse_of_isDirectedCycle hC,
      (List.length_reverse).trans hlen⟩

private lemma isDirectedCycle_map_iso {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {C : List V}
    (hC : D.IsDirectedCycle C) : E.IsDirectedCycle (C.map φ) := by
  have hne : C.map φ ≠ [] := fun h ↦ hC.ne_nil (List.map_eq_nil_iff.mp h)
  have hnd : (C.map φ).Nodup := hC.nodup.map φ.injective
  have hch : (C.map φ).IsChain E.Adj := by
    rw [List.isChain_map]
    exact hC.isChain.imp fun _ _ hadj ↦ φ.map_rel_iff.mpr hadj
  refine ⟨hne, hnd, hch, ?_⟩
  rw [List.getLast_map, List.head_map]
  exact φ.map_rel_iff.mpr hC.adj_getLast_head

/-- Digraph isomorphisms preserve and reflect `HasDirectedCycleOfLength`. -/
theorem Iso.hasDirectedCycleOfLength_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {m : ℕ} :
    D.HasDirectedCycleOfLength m ↔ E.HasDirectedCycleOfLength m := by
  refine ⟨fun ⟨C, hC, hlen⟩ ↦ ⟨C.map φ, isDirectedCycle_map_iso φ hC, by simpa using hlen⟩,
    fun ⟨C, hC, hlen⟩ ↦ ⟨C.map φ.symm, isDirectedCycle_map_iso φ.symm hC, by simpa using hlen⟩⟩

private lemma reflTransGen_head_getLast_of_isChain {D : Digraph V} :
    ∀ {L : List V} (hne : L ≠ []), L.IsChain D.Adj →
      ReflTransGen D.Adj (L.head hne) (L.getLast hne)
  | [], hne, _ => (hne rfl).elim
  | [_], _, _ => .refl
  | a :: b :: rest, _, hch => by
    have hab : D.Adj a b ∧ (b :: rest).IsChain D.Adj := List.isChain_cons_cons.mp hch
    have ih := reflTransGen_head_getLast_of_isChain (List.cons_ne_nil b rest) hab.2
    simpa only [List.head_cons, List.getLast_cons (List.cons_ne_nil b rest)] using
      ReflTransGen.head hab.1 ih

/-- Any digraph containing a directed cycle of length `m` is not acyclic. -/
theorem HasDirectedCycleOfLength.not_isAcyclic {D : Digraph V} {m : ℕ}
    (h : D.HasDirectedCycleOfLength m) : ¬ D.IsAcyclic := by
  obtain ⟨C, hC, _⟩ := h
  intro hacyc
  have hreach := reflTransGen_head_getLast_of_isChain hC.ne_nil hC.isChain
  exact hacyc (C.head hC.ne_nil) (TransGen.tail' hreach hC.adj_getLast_head)

private lemma hasDirectedCycleOfLength_of_isCycle {D : Digraph V} {v : V}
    {c : TauCeti.ArrowWalk D.AdjHom v v} (hc : c.IsCycle) :
    D.HasDirectedCycleOfLength c.length := by
  obtain ⟨hcpos, hnodup⟩ := (TauCeti.ArrowWalk.isCycle_def c).mp hc
  have hclen : c.vertices.length = c.length + 1 :=
    @Quiver.Path.vertices_length V ⟨D.AdjHom⟩ v v c
  have htlen : c.vertices.tail.length = c.length := by
    rw [List.length_tail, hclen]; omega
  have htne : c.vertices.tail ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hchain := List.isChain_iff_getElem.mp (isChain_vertices c)
  have htch : c.vertices.tail.IsChain D.Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simpa only [List.getElem_tail] using hchain (i + 1) (by omega)
  refine ⟨c.vertices.tail, ⟨htne, hnodup, htch, ?_⟩, htlen⟩
  rw [List.getLast_eq_getElem, List.head_eq_getElem_zero]
  simp only [List.getElem_tail, htlen, Nat.zero_add]
  have hne : c.vertices ≠ [] := @Quiver.Path.vertices_ne_nil V ⟨D.AdjHom⟩ v v c
  have h0 : c.vertices[0]'(by omega) = v :=
    @Quiver.Path.getElem_vertices_zero V ⟨D.AdjHom⟩ v v c
  have hlastv : c.vertices[c.length - 1 + 1]'(by omega) = v := by
    have hgl := @Quiver.Path.vertices_getLast V ⟨D.AdjHom⟩ v v c hne
    rw [List.getLast_eq_getElem] at hgl
    simpa [hclen, Nat.sub_add_cancel hcpos] using hgl
  have h01 : D.Adj v (c.vertices[1]'(by omega)) := by
    have := hchain 0 (by omega)
    rwa [h0] at this
  rwa [hlastv]

/-- A digraph on an arbitrary vertex type is not acyclic if and only if it contains a directed
cycle of some length `m`. -/
theorem not_isAcyclic_iff_exists_hasDirectedCycleOfLength {D : Digraph V} :
    ¬ D.IsAcyclic ↔ ∃ m : ℕ, D.HasDirectedCycleOfLength m := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hm⟩ ↦ hm.not_isAcyclic⟩
  rw [isAcyclic_iff_not_exists_isCycle, not_not] at h
  obtain ⟨v, c, hc⟩ := h
  exact ⟨c.length, hasDirectedCycleOfLength_of_isCycle hc⟩

/-- The *circumference* $\mathrm{circ}(D) \in \mathbb{N}$ of a digraph `D`, defined as the supremum
of the lengths of directed cycles in `D` (equal to `0` when `D` is acyclic or has unbounded
directed cycle lengths). -/
noncomputable def circumference (D : Digraph V) : ℕ :=
  sSup {m : ℕ | D.HasDirectedCycleOfLength m}

/-- Definitional unfolding of `Digraph.circumference`. -/
lemma circumference_def (D : Digraph V) :
    D.circumference = sSup {m : ℕ | D.HasDirectedCycleOfLength m} := by rfl

/-- Every acyclic digraph has circumference `0`. -/
theorem circumference_eq_zero_of_isAcyclic {D : Digraph V} (h : D.IsAcyclic) :
    D.circumference = 0 := by
  have hempty : {m : ℕ | D.HasDirectedCycleOfLength m} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ hm ↦ hm.not_isAcyclic h
  rw [circumference_def, hempty, sSup_empty, Nat.bot_eq_zero]

/-- The empty digraph `⊥` has circumference `0`. -/
@[simp]
theorem circumference_bot : (⊥ : Digraph V).circumference = 0 :=
  circumference_eq_zero_of_isAcyclic isAcyclic_bot

/-- Every digraph on an empty vertex type has circumference `0`. -/
theorem circumference_of_isEmpty [IsEmpty V] (D : Digraph V) : D.circumference = 0 :=
  circumference_eq_zero_of_isAcyclic (isAcyclic_of_isEmpty D)

/-- Every loopless digraph on a subsingleton vertex type has circumference `0`. -/
theorem circumference_of_subsingleton [Subsingleton V] {D : Digraph V} (hloop : D.IsLoopless) :
    D.circumference = 0 := by
  refine circumference_eq_zero_of_isAcyclic fun v hv ↦ ?_
  obtain ⟨w, hadj, -⟩ := TransGen.head'_iff.mp hv
  exact hloop v (Subsingleton.elim w v ▸ hadj)

private lemma bddAbove_hasDirectedCycleOfLength [Finite V] (D : Digraph V) :
    BddAbove {m : ℕ | D.HasDirectedCycleOfLength m} :=
  ⟨Nat.card V, fun _ hm ↦ hm.le_natCard⟩

/-- On a finite vertex type, every directed cycle length in `D` is at most `D.circumference`. -/
theorem HasDirectedCycleOfLength.le_circumference [Finite V] {D : Digraph V} {m : ℕ}
    (h : D.HasDirectedCycleOfLength m) : m ≤ D.circumference :=
  le_csSup (bddAbove_hasDirectedCycleOfLength D) h

/-- On a finite vertex type, the length of any directed cycle in `D` is at most
`D.circumference`. -/
theorem IsDirectedCycle.length_le_circumference [Finite V] {D : Digraph V} {C : List V}
    (hC : D.IsDirectedCycle C) : C.length ≤ D.circumference :=
  hC.hasDirectedCycleOfLength.le_circumference

/-- On a finite vertex type, `D.circumference ≤ Nat.card V`. -/
theorem circumference_le_natCard [Finite V] (D : Digraph V) :
    D.circumference ≤ Nat.card V :=
  csSup_le' fun _ hm ↦ hm.le_natCard

/-- On a `Fintype` vertex type `V`, `D.circumference ≤ Fintype.card V`. -/
theorem circumference_le_card [Fintype V] (D : Digraph V) :
    D.circumference ≤ Fintype.card V := by
  simpa only [Nat.card_eq_fintype_card] using circumference_le_natCard D

/-- On a finite vertex type, `D.circumference ≤ ℓ` holds if and only if every directed cycle in `D`
has length at most `ℓ`. -/
theorem circumference_le_iff [Finite V] {D : Digraph V} {ℓ : ℕ} :
    D.circumference ≤ ℓ ↔ ∀ m : ℕ, D.HasDirectedCycleOfLength m → m ≤ ℓ :=
  ⟨fun h _ hm ↦ hm.le_circumference.trans h, fun h ↦ csSup_le' h⟩

/-- On a finite vertex type, `D.circumference = 0` holds if and only if `D` is acyclic. -/
theorem circumference_eq_zero_iff_isAcyclic [Finite V] {D : Digraph V} :
    D.circumference = 0 ↔ D.IsAcyclic := by
  refine ⟨fun h0 ↦ ?_, circumference_eq_zero_of_isAcyclic⟩
  by_contra hnot
  obtain ⟨m, hm⟩ := not_isAcyclic_iff_exists_hasDirectedCycleOfLength.mp hnot
  exact (hm.pos.trans_le hm.le_circumference).ne' h0

/-- Spanning subdigraph inclusion preserves directed circumference on finite vertex types. -/
@[gcongr]
theorem circumference_mono [Finite V] {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) :
    D₁.circumference ≤ D₂.circumference :=
  circumference_le_iff.mpr fun _ hm ↦ (hm.mono hle).le_circumference

/-- Every induced subdigraph of a finite digraph has circumference at most `D.circumference`. -/
theorem circumference_induce_le [Finite V] (D : Digraph V) (S : Set V) :
    (D.induce S).circumference ≤ D.circumference :=
  circumference_le_iff.mpr fun _ hm ↦ hm.induce.le_circumference

/-- Arc reversal preserves directed circumference on arbitrary vertex types. -/
@[simp]
theorem circumference_reverse (D : Digraph V) :
    D.reverse.circumference = D.circumference := by
  simp only [circumference_def, hasDirectedCycleOfLength_reverse_iff]

/-- Digraph isomorphisms preserve directed circumference on arbitrary vertex types. -/
theorem Iso.circumference_eq {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.circumference = E.circumference := by
  simp only [circumference_def, φ.hasDirectedCycleOfLength_iff]

/-- Every finite non-acyclic digraph contains a directed cycle of length `D.circumference`. -/
theorem hasDirectedCycleOfLength_circumference [Finite V] {D : Digraph V} (h : ¬ D.IsAcyclic) :
    D.HasDirectedCycleOfLength D.circumference := by
  obtain ⟨m, hm⟩ := not_isAcyclic_iff_exists_hasDirectedCycleOfLength.mp h
  exact Nat.sSup_mem ⟨m, hm⟩ (bddAbove_hasDirectedCycleOfLength D)

/-- Every finite non-acyclic digraph possesses a concrete `IsDirectedCycle` vertex list whose
length equals `D.circumference`. -/
theorem exists_isDirectedCycle_length_eq_circumference [Finite V] {D : Digraph V}
    (h : ¬ D.IsAcyclic) : ∃ C : List V, D.IsDirectedCycle C ∧ C.length = D.circumference :=
  hasDirectedCycleOfLength_circumference h

/-- Every finite loopless non-acyclic digraph has circumference at least `2`. -/
theorem two_le_circumference_of_not_isAcyclic [Finite V] {D : Digraph V}
    (hloop : D.IsLoopless) (h : ¬ D.IsAcyclic) : 2 ≤ D.circumference :=
  (hasDirectedCycleOfLength_circumference h).two_le_of_isLoopless hloop

/-- On a finite nonempty vertex type, a digraph has circumference `Fintype.card V` if and only if
it contains a directed Hamilton cycle. -/
theorem circumference_eq_card_iff_hasDirectedHamiltonCycle [Fintype V] [Nonempty V]
    {D : Digraph V} :
    D.circumference = Fintype.card V ↔ D.HasDirectedHamiltonCycle := by
  rw [← exists_isDirectedCycle_length_card_iff_hasDirectedHamiltonCycle]
  refine ⟨fun heq ↦ ?_, fun ⟨C, hC, hlen⟩ ↦
    le_antisymm (circumference_le_card D) (hlen ▸ hC.length_le_circumference)⟩
  have hpos : 0 < D.circumference := heq ▸ Fintype.card_pos
  have hnot : ¬ D.IsAcyclic := fun hacyc ↦
    hpos.ne' (circumference_eq_zero_of_isAcyclic hacyc)
  obtain ⟨C, hC, hlen⟩ := exists_isDirectedCycle_length_eq_circumference hnot
  exact ⟨C, hC, hlen.trans heq⟩

/-- Every strongly connected tournament on at least `3` vertices has circumference equal to
`Fintype.card V` (by the Moon–Camion theorem). -/
theorem IsTournament.circumference_eq_card_of_isStronglyConnected [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) (hcard : 3 ≤ Fintype.card V) (hsc : D.IsStronglyConnected) :
    D.circumference = Fintype.card V := by
  obtain ⟨v, c, hc, hlen⟩ :=
    (hD.isStronglyConnected_iff_exists_hamiltonian_cycle hcard).mp
      (isStronglyConnected_iff_quiver.mp hsc)
  have hmem : D.HasDirectedCycleOfLength (Fintype.card V) :=
    hlen ▸ hasDirectedCycleOfLength_of_isCycle hc
  exact le_antisymm (circumference_le_card D) hmem.le_circumference

end CycleLengthAndCircumference

/-! ### Section 2: Bondy's Chromatic–Circumference Theorem (1976) -/

section BondyTheorem
variable {V : Type*}

private abbrev MaxAcyclicSub (D : Digraph V) : Type _ :=
  {H : Digraph V // Maximal (fun K : Digraph V ↦ K ≤ D ∧ K.IsAcyclic) H}

private lemma finite_maxAcyclicSub [Finite V] (D : Digraph V) : Finite (MaxAcyclicSub D) := by
  let e : Digraph V ≃ (V → V → Prop) :=
    ⟨fun H ↦ H.Adj, fun R ↦ ⟨R⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have : Finite (Digraph V) := Finite.of_equiv (V → V → Prop) e.symm
  exact Subtype.finite

private lemma exists_maximal_isAcyclic_ge_le {D H₀ : Digraph V} (hH₀D : H₀ ≤ D)
    (hH₀acyc : H₀.IsAcyclic) :
    ∃ D' : Digraph V, H₀ ≤ D' ∧ Maximal (fun H : Digraph V ↦ H ≤ D ∧ H.IsAcyclic) D' := by
  let S : Set (Digraph V) := {H : Digraph V | H ≤ D ∧ H.IsAcyclic}
  have hchain : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ S, ∀ z ∈ c, z ≤ ub := by
    intro c hcS hch _ _
    exact ⟨sSup c, ⟨sSup_le fun H hH ↦ (hcS hH).1,
      isAcyclic_sSup_of_isChain hch fun H hH ↦ (hcS hH).2⟩, fun _ hz ↦ le_sSup hz⟩
  obtain ⟨D', hle, hmax⟩ := zorn_le_nonempty₀ S hchain H₀ ⟨hH₀D, hH₀acyc⟩
  exact ⟨D', hle, hmax⟩

/-- Bondy's source-peeling-and-reattachment operator: delete all arcs leaving `H`-sources and
attach all arcs of `D` from non-sources of `H` into sources of `H` (turning `H`-sources into
sinks). -/
private def bondyStep (D H : Digraph V) : Digraph V where
  Adj a b := ¬ H.IsSource a ∧ ((¬ H.IsSource b ∧ H.Adj a b) ∨ (H.IsSource b ∧ D.Adj a b))

private lemma bondyStep_le {D H : Digraph V} (hHD : H ≤ D) : bondyStep D H ≤ D := by
  rintro a b ⟨-, ⟨-, hab⟩ | ⟨-, hab⟩⟩
  exacts [hHD hab, hab]

/-- Every directed walk in `bondyStep D H` ending at a non-source of `H` starts at a non-source of
`H` and lifts to a walk of equal length in `H`. -/
private lemma lift_walk_of_not_isSource_end {D H : Digraph V} :
    ∀ {u w : V} (p : TauCeti.ArrowWalk (bondyStep D H).AdjHom u w),
      ¬ H.IsSource w →
      ¬ H.IsSource u ∧ ∃ p' : TauCeti.ArrowWalk H.AdjHom u w, p'.length = p.length
  | u, _, @Quiver.Path.nil _ .(_) _, hw => ⟨hw, .nil u, rfl⟩
  | _, _, @Quiver.Path.cons _ .(_) _ y _ q e, hw => by
    obtain ⟨hy_ns, ⟨-, hyw⟩ | ⟨hw_s, -⟩⟩ := e.down
    · obtain ⟨hu_ns, q', hq'⟩ := lift_walk_of_not_isSource_end q hy_ns
      exact ⟨hu_ns, q'.cons ⟨hyw⟩, congrArg (· + 1) hq'⟩
    · exact (hw hw_s).elim

private lemma isAcyclic_bondyStep {D H : Digraph V} (hacyc : H.IsAcyclic) :
    (bondyStep D H).IsAcyclic := by
  intro v hvv
  obtain ⟨z, hvz, -⟩ := TransGen.head'_iff.mp hvv
  have hv_ns : ¬ H.IsSource v := hvz.1
  obtain ⟨y, hvy, hyv⟩ := TransGen.tail'_iff.mp hvv
  obtain ⟨q⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr hvy
  obtain ⟨-, p', hp'⟩ := lift_walk_of_not_isSource_end (q.cons ⟨hyv⟩) hv_ns
  have hzero := isAcyclic_iff_forall_arrowWalk_length_eq_zero.mp hacyc v p'
  have hpos : 0 < (q.cons ⟨hyv⟩).length := Nat.succ_pos _
  omega

private noncomputable def bondyExtend {D : Digraph V} (H : MaxAcyclicSub D) : MaxAcyclicSub D :=
  let hex := exists_maximal_isAcyclic_ge_le (bondyStep_le H.property.prop.1)
    (isAcyclic_bondyStep H.property.prop.2)
  ⟨hex.choose, hex.choose_spec.2⟩

private lemma bondyStep_le_bondyExtend {D : Digraph V} (H : MaxAcyclicSub D) :
    bondyStep D H.val ≤ (bondyExtend H).val :=
  (exists_maximal_isAcyclic_ge_le (bondyStep_le H.property.prop.1)
    (isAcyclic_bondyStep H.property.prop.2)).choose_spec.1

/-- In any maximal acyclic spanning subdigraph `H ≤ D` of a loopless digraph `D`, every arc of `D`
leaving an `H`-source already belongs to `H`. -/
private lemma adj_of_isSource_left {D : Digraph V} (hloop : D.IsLoopless) (H : MaxAcyclicSub D)
    {u x : V} (hux : D.Adj u x) (hu : H.val.IsSource u) : H.val.Adj u x := by
  by_contra hnot
  obtain ⟨q, hqpos⟩ :=
    maximal_isAcyclic_le_exists_arrowWalk_length_pos H.property (hloop.ne_of_adj hux) hux hnot
  cases q with
  | nil => exact Nat.lt_irrefl 0 hqpos
  | cons _ e => exact hu _ e.down

/-- Existence of a periodic sequence of maximal acyclic spanning subdigraphs evolved exactly by
`bondyStep D`. -/
private lemma exists_periodic_bondy_orbit [Finite V] {D : Digraph V} (hloop : D.IsLoopless)
    (hsc : D.IsStronglyConnected) :
    ∃ (T : ℕ) (seq : ℕ → MaxAcyclicSub D),
      0 < T ∧
      (∀ t : ℕ, seq (t + T) = seq t) ∧
      (∀ t : ℕ, (seq (t + 1)).val = bondyStep D (seq t).val) := by
  classical
  have : Finite (MaxAcyclicSub D) := finite_maxAcyclicSub D
  obtain ⟨H₀, hH₀⟩ := exists_maximal_isAcyclic_le D
  let h₀ : MaxAcyclicSub D := ⟨H₀, hH₀⟩
  obtain ⟨i, j, hij, heq_ij⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ (bondyExtend^[n]) h₀)
  have horb : ∃ n₀ n₁ : ℕ, n₀ < n₁ ∧ (bondyExtend^[n₀]) h₀ = (bondyExtend^[n₁]) h₀ := by
    rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
    exacts [⟨i, j, hlt, heq_ij⟩, ⟨j, i, hgt, heq_ij.symm⟩]
  obtain ⟨n₀, n₁, hn₀₁, heq₀₁⟩ := horb
  let T : ℕ := n₁ - n₀
  have hT : 0 < T := Nat.sub_pos_of_lt hn₀₁
  let seq : ℕ → MaxAcyclicSub D := fun t ↦ (bondyExtend^[n₀ + t]) h₀
  have hseq_succ : ∀ t : ℕ, seq (t + 1) = bondyExtend (seq t) := fun t ↦ by
    change (bondyExtend^[n₀ + t + 1]) h₀ = bondyExtend ((bondyExtend^[n₀ + t]) h₀)
    exact Function.iterate_succ_apply' bondyExtend (n₀ + t) h₀
  have hseq_per : ∀ t : ℕ, seq (t + T) = seq t := by
    intro t
    have hn₁ : n₀ + T = n₁ := Nat.add_sub_of_le hn₀₁.le
    calc
      seq (t + T) = (bondyExtend^[t + (n₀ + T)]) h₀ := by
        simp only [seq, Nat.add_left_comm]
      _ = (bondyExtend^[t]) ((bondyExtend^[n₁]) h₀) := by
        rw [hn₁, Function.iterate_add_apply]
      _ = (bondyExtend^[t]) ((bondyExtend^[n₀]) h₀) := by rw [heq₀₁]
      _ = seq t := by rw [← Function.iterate_add_apply, Nat.add_comm]
  have hseq_mul : ∀ (t r : ℕ), seq (t + r * T) = seq t := by
    intro t r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, hseq_per, ih]
  let indS : ℕ → V → ℕ := fun t v ↦ if (seq t).val.IsSource v then 1 else 0
  let indA : ℕ → V → V → ℕ := fun t u x ↦ if (seq t).val.Adj u x then 1 else 0
  let indExtra : ℕ → V → V → ℕ := fun t u x ↦
    if ¬ (bondyStep D (seq t).val).Adj u x ∧ (seq (t + 1)).val.Adj u x then 1 else 0
  have hbalance : ∀ (t : ℕ) {u x : V}, D.Adj u x →
      indA (t + 1) u x + indS t u = indA t u x + indS t x + indExtra t u x := by
    intro t u x hux
    have hstep_le : bondyStep D (seq t).val ≤ (seq (t + 1)).val := by
      rw [hseq_succ t]
      exact bondyStep_le_bondyExtend (seq t)
    by_cases hu : (seq t).val.IsSource u
    · have ha : (seq t).val.Adj u x := adj_of_isSource_left hloop (seq t) hux hu
      have hx : ¬ (seq t).val.IsSource x := fun hsx ↦ hsx u ha
      have hb : ¬ (bondyStep D (seq t).val).Adj u x := fun hb ↦ hb.1 hu
      simp only [indS, indA, indExtra, hu, hx, ha, hb, not_false_eq_true, true_and, ite_true,
        ite_false]
      omega
    · by_cases hx : (seq t).val.IsSource x
      · have ha : ¬ (seq t).val.Adj u x := hx u
        have hb : (bondyStep D (seq t).val).Adj u x := ⟨hu, .inr ⟨hx, hux⟩⟩
        have ha' : (seq (t + 1)).val.Adj u x := hstep_le hb
        simp only [indS, indA, indExtra, hu, hx, ha, hb, ha', not_true_eq_false, false_and,
          ite_true, ite_false]
      · by_cases ha : (seq t).val.Adj u x
        · have hb : (bondyStep D (seq t).val).Adj u x := ⟨hu, .inl ⟨hx, ha⟩⟩
          have ha' : (seq (t + 1)).val.Adj u x := hstep_le hb
          simp only [indS, indA, indExtra, hu, hx, ha, hb, ha', not_true_eq_false, false_and,
            ite_true, ite_false]
        · have hb : ¬ (bondyStep D (seq t).val).Adj u x := by
            rintro ⟨-, ⟨-, h₁⟩ | ⟨h₂, -⟩⟩
            exacts [ha h₁, hx h₂]
          simp only [indS, indA, indExtra, hu, hx, ha, hb, not_false_eq_true, true_and, ite_false]
          omega
  let srcCount : V → ℕ := fun v ↦ ∑ t ∈ Finset.range T, indS t v
  have hsum_eq : ∀ {u x : V}, D.Adj u x →
      srcCount u = srcCount x + ∑ t ∈ Finset.range T, indExtra t u x := by
    intro u x hux
    have hsum_bal : ∑ t ∈ Finset.range T, (indA (t + 1) u x + indS t u) =
        ∑ t ∈ Finset.range T, (indA t u x + indS t x + indExtra t u x) :=
      Finset.sum_congr rfl fun t _ ↦ hbalance t hux
    simp only [Finset.sum_add_distrib] at hsum_bal
    have hperA : indA T u x = indA 0 u x := by
      have hT0 : seq T = seq 0 := by simpa using hseq_per 0
      simp only [indA, hT0]
    have htelesc : ∑ t ∈ Finset.range T, indA (t + 1) u x = ∑ t ∈ Finset.range T, indA t u x := by
      have h1 := Finset.sum_range_succ' (fun t ↦ indA t u x) T
      have h2 := Finset.sum_range_succ (fun t ↦ indA t u x) T
      omega
    dsimp only [srcCount]
    omega
  have hreach_le : ∀ {a b : V}, ReflTransGen D.Adj a b → srcCount b ≤ srcCount a := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | tail _ hxy ih =>
      have := hsum_eq hxy
      omega
  have hstep_range : ∀ t < T, (seq (t + 1)).val = bondyStep D (seq t).val := by
    intro t ht
    have hle : bondyStep D (seq t).val ≤ (seq (t + 1)).val := by
      rw [hseq_succ t]
      exact bondyStep_le_bondyExtend (seq t)
    ext u x
    refine ⟨fun hadj ↦ ?_, fun hadj ↦ hle hadj⟩
    have hux : D.Adj u x := (seq (t + 1)).property.prop.1 hadj
    have heq_ux : srcCount u = srcCount x :=
      le_antisymm (hreach_le (hsc x u)) (hreach_le (hsc u x))
    have hzero : ∑ s ∈ Finset.range T, indExtra s u x = 0 := by
      have := hsum_eq hux
      omega
    have ht_zero : indExtra t u x = 0 :=
      Finset.sum_eq_zero_iff.mp hzero t (Finset.mem_range.mpr ht)
    by_contra hnotb
    simp only [indExtra, hnotb, hadj, not_false_eq_true, and_self, ite_true] at ht_zero
    exact Nat.one_ne_zero ht_zero
  refine ⟨T, seq, hT, hseq_per, fun t ↦ ?_⟩
  have hdecomp : (t % T) + (t / T) * T = t := by
    rw [Nat.mul_comm, Nat.add_comm]
    exact Nat.div_add_mod t T
  have hdecomp1 : (t % T + 1) + (t / T) * T = t + 1 := by omega
  have ht_eq : seq t = seq (t % T) := by
    conv_lhs => rw [← hdecomp]
    exact hseq_mul (t % T) (t / T)
  have ht1_eq : seq (t + 1) = seq (t % T + 1) := by
    conv_lhs => rw [← hdecomp1]
    exact hseq_mul (t % T + 1) (t / T)
  rw [ht1_eq, ht_eq]
  exact hstep_range (t % T) (Nat.mod_lt t hT)

private def inWalkLenSet (H : Digraph V) (v : V) : Set ℕ :=
  {ℓ : ℕ | ∃ (u : V) (p : TauCeti.ArrowWalk H.AdjHom u v), p.length = ℓ}

private noncomputable def inPotential (H : Digraph V) (v : V) : ℕ :=
  sSup (inWalkLenSet H v)

private lemma bddAbove_inWalkLenSet [Finite V] {H : Digraph V} (hacyc : H.IsAcyclic) (v : V) :
    BddAbove (inWalkLenSet H v) := by
  cases nonempty_fintype V
  classical
  refine ⟨Fintype.card V, ?_⟩
  rintro ℓ ⟨u, p, rfl⟩
  have hnd : p.vertices.Nodup := (TauCeti.ArrowWalk.isPath_def p).mp (hacyc.isPath_arrowWalk p)
  have hvlen : p.vertices.length = p.length + 1 := @Quiver.Path.vertices_length V ⟨H.AdjHom⟩ u v p
  have hcard : p.vertices.length ≤ Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hnd]
    exact Finset.card_le_univ _
  omega

private lemma inPotential_mem [Finite V] {H : Digraph V} (hacyc : H.IsAcyclic) (v : V) :
    inPotential H v ∈ inWalkLenSet H v :=
  Nat.sSup_mem ⟨0, v, .nil v, rfl⟩ (bddAbove_inWalkLenSet hacyc v)

private lemma inPotential_add_length_le [Finite V] {H : Digraph V} (hacyc : H.IsAcyclic)
    {u v : V} (q : TauCeti.ArrowWalk H.AdjHom u v) :
    inPotential H u + q.length ≤ inPotential H v := by
  obtain ⟨x, p, hp⟩ := inPotential_mem hacyc u
  refine le_csSup (bddAbove_inWalkLenSet hacyc v) ⟨x, p.comp q, ?_⟩
  exact (@Quiver.Path.length_comp V ⟨H.AdjHom⟩ x u p v q).trans (congrArg (· + q.length) hp)

private lemma inPotential_eq_zero_iff_isSource [Finite V] {H : Digraph V} (hacyc : H.IsAcyclic)
    {v : V} : inPotential H v = 0 ↔ H.IsSource v := by
  refine ⟨fun h0 u huv ↦ ?_, fun hv ↦ Nat.eq_zero_of_le_zero (csSup_le' ?_)⟩
  · have hle := inPotential_add_length_le hacyc ((TauCeti.ArrowWalk.nil u).cons ⟨huv⟩)
    change inPotential H u + 1 ≤ inPotential H v at hle
    omega
  · rintro ℓ ⟨u, p, rfl⟩
    cases p with
    | nil => rfl
    | cons _ e => exact (hv _ e.down).elim

/-- Detaching the initial arc of any positive-length walk in `H` yields a walk in `bondyStep D H`
of length reduced by `1`. -/
private lemma exists_tail_walk_bondyStep {D H : Digraph V} {z : V} :
    ∀ {y : V} (q : TauCeti.ArrowWalk H.AdjHom z y), 0 < q.length →
      ∃ (z₁ : V) (r : TauCeti.ArrowWalk (bondyStep D H).AdjHom z₁ y),
        ¬ H.IsSource z₁ ∧ r.length + 1 = q.length := by
  intro y q
  induction q with
  | nil =>
    intro hpos
    exact (Nat.lt_irrefl 0 hpos).elim
  | @cons x y q₀ e ih =>
    intro _
    have hy : ¬ H.IsSource y := fun hs ↦ hs x e.down
    cases q₀ with
    | nil =>
      exact ⟨y, .nil y, hy, rfl⟩
    | @cons w _ q₁ e₀ =>
      have hx : ¬ H.IsSource x := fun hs ↦ hs w e₀.down
      obtain ⟨z₁, r₀, hz₁, hr₀⟩ := ih (Nat.succ_pos _)
      exact ⟨z₁, r₀.cons ⟨⟨hx, .inl ⟨hy, e.down⟩⟩⟩, hz₁, congrArg (· + 1) hr₀⟩

private lemma inPotential_bondyStep_of_not_isSource [Finite V] {D H : Digraph V}
    (hacyc : H.IsAcyclic) {w : V} (hw : ¬ H.IsSource w) :
    inPotential (bondyStep D H) w + 1 = inPotential H w := by
  have hacycB : (bondyStep D H).IsAcyclic := isAcyclic_bondyStep hacyc
  apply le_antisymm
  · obtain ⟨u, p, hp⟩ := inPotential_mem hacycB w
    obtain ⟨hu_ns, p', hp'⟩ := lift_walk_of_not_isSource_end p hw
    have hu_pos : 1 ≤ inPotential H u :=
      Nat.pos_of_ne_zero fun h0 ↦ hu_ns ((inPotential_eq_zero_iff_isSource hacyc).mp h0)
    have hle := inPotential_add_length_le hacyc p'
    omega
  · obtain ⟨z, q, hq⟩ := inPotential_mem hacyc w
    have hpos : 0 < q.length := by
      rw [hq]
      exact Nat.pos_of_ne_zero fun h0 ↦ hw ((inPotential_eq_zero_iff_isSource hacyc).mp h0)
    obtain ⟨z₁, r, -, hr⟩ := exists_tail_walk_bondyStep (D := D) q hpos
    have hr_le : r.length ≤ inPotential (bondyStep D H) w :=
      le_csSup (bddAbove_inWalkLenSet hacycB w) ⟨z₁, r, rfl⟩
    omega

private lemma exists_adj_of_isSource_of_pos_inPotential_bondyStep [Finite V] {D H : Digraph V}
    (hacyc : H.IsAcyclic) {w : V} (hw : H.IsSource w)
    (hpos : 1 ≤ inPotential (bondyStep D H) w) :
    ∃ u : V, D.Adj u w ∧ inPotential (bondyStep D H) w ≤ inPotential H u := by
  have hacycB : (bondyStep D H).IsAcyclic := isAcyclic_bondyStep hacyc
  obtain ⟨a, p, hp⟩ := inPotential_mem hacycB w
  cases p with
  | nil =>
    change 0 = inPotential (bondyStep D H) w at hp
    omega
  | @cons u _ q e =>
    let q' : TauCeti.ArrowWalk (bondyStep D H).AdjHom a u := q
    obtain ⟨hu_ns, ⟨hw_ns, -⟩ | ⟨-, huw⟩⟩ := e.down
    · exact (hw_ns hw).elim
    · have hq_le : q'.length ≤ inPotential (bondyStep D H) u :=
        le_csSup (bddAbove_inWalkLenSet hacycB u) ⟨a, q', rfl⟩
      have hu_eq := inPotential_bondyStep_of_not_isSource (D := D) hacyc hu_ns
      change q'.length + 1 = inPotential (bondyStep D H) w at hp
      exact ⟨u, huw, by omega⟩

/-- **Bondy's theorem (1976), colorability form**: for any finite strongly connected loopless
digraph `D` on at least two vertices, the inclusive underlying simple graph
`D.toSimpleGraphInclusive` is properly colorable with `D.circumference` colors. -/
theorem IsStronglyConnected.colorable_toSimpleGraphInclusive_circumference
    [Finite V] [Nontrivial V] {D : Digraph V} (hloop : D.IsLoopless)
    (hsc : D.IsStronglyConnected) :
    D.toSimpleGraphInclusive.Colorable D.circumference := by
  cases nonempty_fintype V
  classical
  obtain ⟨T, seq, hT, hseq_per, hseq_step⟩ := exists_periodic_bondy_orbit hloop hsc
  let pot : ℕ → V → ℕ := fun t v ↦ inPotential (seq t).val v
  have hpot_per : ∀ (t : ℕ) (v : V), pot (t + T) v = pot t v := fun t v ↦
    congrArg (fun H : MaxAcyclicSub D ↦ inPotential H.val v) (hseq_per t)
  have hpot_mul : ∀ (t r : ℕ) (v : V), pot (t + r * T) v = pot t v := by
    intro t r v
    induction r with
    | zero => simp
    | succ r ih => rw [Nat.succ_mul, ← Nat.add_assoc, hpot_per, ih]
  have hpot_mod : ∀ (t : ℕ) (v : V), pot t v = pot (t % T) v := fun t v ↦ by
    have hdecomp : (t % T) + (t / T) * T = t := by
      rw [Nat.mul_comm, Nat.add_comm]
      exact Nat.div_add_mod t T
    conv_lhs => rw [← hdecomp]
    exact hpot_mul (t % T) (t / T) v
  have hpot_step_ns : ∀ (t : ℕ) {w : V}, ¬ (seq t).val.IsSource w →
      pot (t + 1) w + 1 = pot t w := fun t {w} hw ↦ by
    have h1 : pot (t + 1) w = inPotential (bondyStep D (seq t).val) w :=
      congrArg (fun K ↦ inPotential K w) (hseq_step t)
    rw [h1]
    exact inPotential_bondyStep_of_not_isSource (seq t).property.prop.2 hw
  have hpot_le_succ : ∀ (t : ℕ) (v : V), pot t v ≤ pot (t + 1) v + 1 := by
    intro t v
    by_cases hv : (seq t).val.IsSource v
    · have h0 : pot t v = 0 := (inPotential_eq_zero_iff_isSource (seq t).property.prop.2).mpr hv
      omega
    · have := hpot_step_ns t hv
      omega
  have hpot_le_add : ∀ (t s : ℕ) (v : V), pot t v ≤ pot (t + s) v + s := by
    intro t s v
    induction s with
    | zero => simp
    | succ s ih =>
      have h1 := hpot_le_succ (t + s) v
      rw [show t + (s + 1) = t + s + 1 by omega]
      omega
  have : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
  let M : ℕ := (Finset.univ : Finset (Fin T × V)).sup fun p ↦ pot p.1.val p.2
  have hpot_le_M : ∀ (t : ℕ) (v : V), pot t v ≤ M := fun t v ↦ by
    rw [hpot_mod t v]
    exact Finset.le_sup (f := fun p : Fin T × V ↦ pot p.1.val p.2)
      (Finset.mem_univ (⟨t % T, Nat.mod_lt t hT⟩, v))
  obtain ⟨⟨i₀, v₀⟩, -, hM_eq⟩ :=
    Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin T × V)) Finset.univ_nonempty
      (fun p : Fin T × V ↦ pot p.1.val p.2)
  change M = pot i₀.val v₀ at hM_eq
  have hM_pos : 1 ≤ M := by
    obtain ⟨a, b, hab_ne⟩ := exists_pair_ne V
    rcases reflTransGen_iff_eq_or_transGen.mp (hsc a b) with rfl | htr
    · exact (hab_ne rfl).elim
    · obtain ⟨y, hay, -⟩ := TransGen.head'_iff.mp htr
      by_cases hay0 : (seq 0).val.Adj a y
      · have hle := inPotential_add_length_le (seq 0).property.prop.2
          ((TauCeti.ArrowWalk.nil a).cons ⟨hay0⟩)
        have hM0 := hpot_le_M 0 y
        change pot 0 a + 1 ≤ pot 0 y at hle
        omega
      · obtain ⟨q, hqpos⟩ := maximal_isAcyclic_le_exists_arrowWalk_length_pos (seq 0).property
          (hloop.ne_of_adj hay) hay hay0
        have hle := inPotential_add_length_le (seq 0).property.prop.2 q
        have hM0 := hpot_le_M 0 a
        change pot 0 y + q.length ≤ pot 0 a at hle
        omega
  have hback : ∀ (t : ℕ) {w : V}, pot (t + 1) w = M →
      pot t w = 0 ∧ ∃ u : V, D.Adj u w ∧ pot t u = M := by
    intro t w hwM
    have hw_src : (seq t).val.IsSource w := by
      by_contra hw_ns
      have h1 := hpot_step_ns t hw_ns
      have h2 := hpot_le_M t w
      omega
    have hw0 : pot t w = 0 := (inPotential_eq_zero_iff_isSource (seq t).property.prop.2).mpr hw_src
    have hB_eq : inPotential (bondyStep D (seq t).val) w = M := by
      rw [← hwM]
      exact (congrArg (fun K ↦ inPotential K w) (hseq_step t)).symm
    obtain ⟨u, huw, hle_u⟩ := exists_adj_of_isSource_of_pos_inPotential_bondyStep
      (D := D) (seq t).property.prop.2 hw_src (hB_eq ▸ hM_pos)
    have huM : pot t u ≤ M := hpot_le_M t u
    dsimp only [pot] at huM ⊢
    exact ⟨hw0, u, huw, by omega⟩
  have hchain : ∀ (k t : ℕ) (w : V), pot (t + k) w = M →
      ∃ x : ℕ → V, x k = w ∧ ∀ j < k,
        D.Adj (x j) (x (j + 1)) ∧ pot (t + j) (x j) = M ∧ pot (t + j) (x (j + 1)) = 0 := by
    intro k
    induction k with
    | zero =>
      intro t w _
      exact ⟨fun _ ↦ w, rfl, fun _ hj ↦ (Nat.not_lt_zero _ hj).elim⟩
    | succ k ih =>
      intro t w hw
      obtain ⟨hw0, u, huw, huM⟩ := hback (t + k) (by simpa [Nat.add_assoc] using hw)
      obtain ⟨x₀, hx₀k, hx₀⟩ := ih t u huM
      refine ⟨fun j ↦ if j ≤ k then x₀ j else w, by simp, fun j hj ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | hj_eq
      · have hj1 : j + 1 ≤ k := hjlt
        have hj0 : j ≤ k := hjlt.le
        simpa only [hj0, hj1, ite_true] using hx₀ j hjlt
      · subst hj_eq
        have hnot : ¬ j + 1 ≤ j := Nat.not_succ_le_self j
        simp only [le_rfl, hnot, ite_true, ite_false, hx₀k]
        exact ⟨huw, huM, hw0⟩
  let N : ℕ := Fintype.card V
  let t₀ : ℕ := i₀.val + N * (T - 1)
  have ht₀N : t₀ + N = i₀.val + N * T := by
    have hT1 : T - 1 + 1 = T := Nat.sub_add_cancel hT
    calc
      t₀ + N = i₀.val + (N * (T - 1) + N * 1) := by simp [t₀, Nat.add_assoc]
      _ = i₀.val + N * (T - 1 + 1) := by rw [← Nat.mul_add]
      _ = i₀.val + N * T := by rw [hT1]
  have hpot_top : pot (t₀ + N) v₀ = M := by
    rw [ht₀N, hpot_mul i₀.val N v₀]
    exact hM_eq.symm
  obtain ⟨x, -, hx⟩ := hchain N t₀ v₀ hpot_top
  have hex_rep : ∃ d : ℕ, 1 ≤ d ∧ ∃ p : ℕ, p + d ≤ N ∧ x p = x (p + d) := by
    have hlt_card : Fintype.card V < Fintype.card (Fin (N + 1)) := by simp [N]
    obtain ⟨a, b, hab_ne, hab_eq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun j : Fin (N + 1) ↦ x j.val) hlt_card
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab_ne) with hlt | hgt
    · exact ⟨b.val - a.val, by omega, a.val, by have := b.isLt; omega,
        by simpa [Nat.add_sub_of_le hlt.le] using hab_eq⟩
    · exact ⟨a.val - b.val, by omega, b.val, by have := a.isLt; omega,
        by simpa [Nat.add_sub_of_le hgt.le] using hab_eq.symm⟩
  let d : ℕ := Nat.find hex_rep
  obtain ⟨hd1, p, hpd, hxp⟩ := Nat.find_spec hex_rep
  let C : List V := (List.range d).map fun i ↦ x (p + i)
  have hClen : C.length = d := by simp [C]
  have hCne : C ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hCnd : C.Nodup := by
    refine (List.nodup_map_iff_inj_on List.nodup_range).mpr fun i hi j hj hij_eq ↦ ?_
    rw [List.mem_range] at hi hj
    by_contra hij_ne
    rcases Nat.lt_or_gt_of_ne hij_ne with hlt | hgt
    · exact Nat.find_min hex_rep (m := j - i) (by omega)
        ⟨by omega, p + i, by omega,
          by simpa [Nat.add_assoc, Nat.add_sub_of_le hlt.le] using hij_eq⟩
    · exact Nat.find_min hex_rep (m := i - j) (by omega)
        ⟨by omega, p + j, by omega,
          by simpa [Nat.add_assoc, Nat.add_sub_of_le hgt.le] using hij_eq.symm⟩
  have hCch : C.IsChain D.Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [C, List.getElem_map, List.getElem_range]
    rw [show p + (i + 1) = (p + i) + 1 by omega]
    exact (hx (p + i) (by omega)).1
  have hCclose : D.Adj (C.getLast hCne) (C.head hCne) := by
    rw [List.getLast_eq_getElem, List.head_eq_getElem_zero]
    simp only [C, List.getElem_map, List.getElem_range, hClen, Nat.add_zero]
    have hadj_last := (hx (p + (d - 1)) (by omega)).1
    rwa [show (p + (d - 1)) + 1 = p + d by omega, ← hxp] at hadj_last
  have hCcyc : D.IsDirectedCycle C := ⟨hCne, hCnd, hCch, hCclose⟩
  have hd_le_circ : d ≤ D.circumference := hClen ▸ hCcyc.length_le_circumference
  have hM_lt_d : M + 1 ≤ d := by
    have hp_M : pot (t₀ + p) (x p) = M := (hx p (by omega)).2.1
    have hq_0 : pot (t₀ + (p + (d - 1))) (x (p + d)) = 0 := by
      have h0 := (hx (p + (d - 1)) (by omega)).2.2
      rwa [show (p + (d - 1)) + 1 = p + d by omega] at h0
    rw [← hxp, ← Nat.add_assoc] at hq_0
    have hdec := hpot_le_add (t₀ + p) (d - 1) (x p)
    omega
  have hM_le_circ : M + 1 ≤ D.circumference := hM_lt_d.trans hd_le_circ
  have hcol_ne : ∀ {u v : V}, u ≠ v → D.Adj u v → pot 0 u ≠ pot 0 v := by
    intro u v hne huv
    by_cases huv0 : (seq 0).val.Adj u v
    · have hle := inPotential_add_length_le (seq 0).property.prop.2
        ((TauCeti.ArrowWalk.nil u).cons ⟨huv0⟩)
      change pot 0 u + 1 ≤ pot 0 v at hle
      omega
    · obtain ⟨q, hqpos⟩ :=
        maximal_isAcyclic_le_exists_arrowWalk_length_pos (seq 0).property hne huv huv0
      have hle := inPotential_add_length_le (seq 0).property.prop.2 q
      change pot 0 v + q.length ≤ pot 0 u at hle
      omega
  refine ⟨SimpleGraph.Coloring.mk
    (fun v ↦ ⟨pot 0 v, (hpot_le_M 0 v).trans_lt (Nat.lt_of_succ_le hM_le_circ)⟩)
    fun {u v} huv ↦ ?_⟩
  simp only [ne_eq, Fin.mk.injEq]
  rcases huv with ⟨hne, huvD | hvuD⟩
  · exact hcol_ne hne huvD
  · exact (hcol_ne hne.symm hvuD).symm

/-- **Bondy's theorem (1976), chromatic-number form**: for any finite strongly connected loopless
digraph `D` on at least two vertices, the chromatic number of `D.toSimpleGraphInclusive` is at most
`D.circumference`. -/
theorem IsStronglyConnected.chromaticNumber_toSimpleGraphInclusive_le_circumference
    [Finite V] [Nontrivial V] {D : Digraph V} (hloop : D.IsLoopless)
    (hsc : D.IsStronglyConnected) :
    D.toSimpleGraphInclusive.chromaticNumber ≤ D.circumference :=
  (hsc.colorable_toSimpleGraphInclusive_circumference hloop).chromaticNumber_le

/-- **Bondy's theorem for strongly connected orientations (colorability form)**: if `D` is a
strongly connected orientation of a finite simple graph `G` on at least two vertices, then `G` is
properly `D.circumference`-colorable. -/
theorem IsOrientationOf.colorable_circumference_of_isStronglyConnected
    [Finite V] [Nontrivial V] {D : Digraph V} {G : SimpleGraph V}
    (horient : D.IsOrientationOf G) (hsc : D.IsStronglyConnected) :
    G.Colorable D.circumference :=
  horient.toSimpleGraphInclusive_eq ▸
    hsc.colorable_toSimpleGraphInclusive_circumference horient.isLoopless

/-- **Bondy's theorem for strongly connected orientations (chromatic-number form)**: if `D` is a
strongly connected orientation of a finite simple graph `G` on at least two vertices, then
`G.chromaticNumber ≤ D.circumference`. -/
theorem IsOrientationOf.chromaticNumber_le_circumference_of_isStronglyConnected
    [Finite V] [Nontrivial V] {D : Digraph V} {G : SimpleGraph V}
    (horient : D.IsOrientationOf G) (hsc : D.IsStronglyConnected) :
    G.chromaticNumber ≤ D.circumference :=
  (horient.colorable_circumference_of_isStronglyConnected hsc).chromaticNumber_le

end BondyTheorem

/-! ### Section 3: Base-Case and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- Singleton sharpness witness on `Fin 1`: `(⊥ : Digraph (Fin 1))` is loopless and strongly
connected, yet its inclusive underlying simple graph is not colorable with
`(⊥ : Digraph (Fin 1)).circumference = 0` colors, showing `[Nontrivial V]` cannot be dropped in
Bondy's theorem. -/
theorem not_colorable_toSimpleGraphInclusive_circumference_bot_fin_one :
    (⊥ : Digraph (Fin 1)).IsLoopless ∧
      (⊥ : Digraph (Fin 1)).IsStronglyConnected ∧
      (⊥ : Digraph (Fin 1)).circumference = 0 ∧
      ¬ (⊥ : Digraph (Fin 1)).toSimpleGraphInclusive.Colorable
          (⊥ : Digraph (Fin 1)).circumference := by
  refine ⟨isLoopless_bot, isStronglyConnected_of_subsingleton ⊥, circumference_bot, ?_⟩
  rw [circumference_bot, SimpleGraph.colorable_zero_iff]
  exact not_isEmpty_of_nonempty (Fin 1)

/-- On `Fin 1`, the empty digraph has `toSimpleGraphInclusive.chromaticNumber = 1` while
`circumference = 0`. -/
theorem chromaticNumber_toSimpleGraphInclusive_bot_fin_one :
    (⊥ : Digraph (Fin 1)).toSimpleGraphInclusive.chromaticNumber = 1 := by
  have hbot : (⊥ : Digraph (Fin 1)).toSimpleGraphInclusive = ⊥ := by
    ext u v
    simp [toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
  rw [hbot]
  exact SimpleGraph.chromaticNumber_bot

/-- Positive sharp-equality witness on `Fin 3`: the cyclic tournament `cycTournamentFinThree` is
loopless and strongly connected with circumference `3`. -/
theorem circumference_cycTournamentFinThree : cycTournamentFinThree.circumference = 3 :=
  isTournament_cycTournamentFinThree.circumference_eq_card_of_isStronglyConnected
    (by decide) (isStronglyConnected_iff_quiver.mpr isStronglyConnected_cycTournamentFinThree)

/-- On `cycTournamentFinThree`, Bondy's bound holds with equality:
`cycTournamentFinThree.toSimpleGraphInclusive.chromaticNumber = 3`. -/
theorem chromaticNumber_toSimpleGraphInclusive_cycTournamentFinThree :
    cycTournamentFinThree.toSimpleGraphInclusive.chromaticNumber = 3 := by
  rw [isTournament_cycTournamentFinThree.toSimpleGraphInclusive_eq, SimpleGraph.chromaticNumber_top]
  rfl

/-- Non-strong sharpness witness on `Fin 2`: the single-arc digraph `0 → 1` is loopless and
acyclic (hence not strongly connected), with `circumference = 0` and
`toSimpleGraphInclusive.chromaticNumber = 2`, showing `IsStronglyConnected` cannot be dropped in
Bondy's theorem. -/
theorem exists_fin_two_isLoopless_not_isStronglyConnected_not_colorable :
    ∃ D : Digraph (Fin 2), D.IsLoopless ∧ D.IsAcyclic ∧ ¬ D.IsStronglyConnected ∧
      D.circumference = 0 ∧ D.toSimpleGraphInclusive.chromaticNumber = 2 ∧
      ¬ D.toSimpleGraphInclusive.Colorable D.circumference := by
  let D : Digraph (Fin 2) := ofArcSet {(0, 1)}
  have hacyc : D.IsAcyclic :=
    isAcyclic_iff_exists_linearOrder.mpr ⟨inferInstance, fun u v huv ↦ by
      fin_cases u <;> fin_cases v <;> simp_all [D]⟩
  have hnot_sc : ¬ D.IsStronglyConnected := by
    intro hsc
    cases hsc 1 0 with
    | tail _ hadj => simp [D] at hadj
  have htop : D.toSimpleGraphInclusive = ⊤ := by
    ext u v
    fin_cases u <;> fin_cases v <;> simp [D, toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
  have hcirc : D.circumference = 0 := circumference_eq_zero_of_isAcyclic hacyc
  refine ⟨D, hacyc.isLoopless, hacyc, hnot_sc, hcirc, ?_, ?_⟩
  · rw [htop, SimpleGraph.chromaticNumber_top]
    rfl
  · rw [hcirc, SimpleGraph.colorable_zero_iff]
    exact not_isEmpty_of_nonempty (Fin 2)

end Witnesses

end Digraph
