module

public import PaperLib.Combinatorics.EdgeConnectivity.SpanningTreePacking
public import PaperLib.Combinatorics.InternalPartition.Basic
public import PaperLib.Combinatorics.SimpleGraph.EdgeFriendly

/-!
# Cut Discrepancy, Cordial Labelings, and Hovey's $A$-Cordiality

This module develops classical-friendly edge-boundary cut size and cut-discrepancy invariants on
finite simple graphs together with Hovey's $A$-cordial labelings, $k$-cordiality, Cahit's binary
cordiality, Cahit's bisection characterization, Hovey's open $3$-cordial conjecture, unconditional
$2$- and $3$-cordiality of all finite path graphs, and the complete-graph separation witness $K_4$.

## Main declarations

- `PaperLib.SimpleGraph.CordialLabeling.edgeBoundaryCard`,
  `PaperLib.SimpleGraph.CordialLabeling.signedEdgeBoundaryDiscrepancy`,
  `PaperLib.SimpleGraph.CordialLabeling.edgeBoundaryDiscrepancy`: decidability-free cut size
  $\phi_G(S)$, signed cut discrepancy $\mathrm{sdis}_G(S) = 2\phi_G(S) - |E(G)|$, and unsigned
  cut discrepancy $\mathrm{dis}_G(S) = |\mathrm{sdis}_G(S)|$, with complement symmetry,
  modulo-$2$ parity, isomorphism invariance, edge-disjoint union additivity, and induced-subgraph
  plus cross-edge decomposition.
- `PaperLib.SimpleGraph.CordialLabeling.inducedSumEdgeLabeling`,
  `PaperLib.SimpleGraph.CordialLabeling.IsVertexCordialBalanced`,
  `PaperLib.SimpleGraph.CordialLabeling.IsACordialLabeling`,
  `PaperLib.SimpleGraph.CordialLabeling.IsACordial`,
  `PaperLib.SimpleGraph.CordialLabeling.IsKCordialLabeling`,
  `PaperLib.SimpleGraph.CordialLabeling.IsKCordial`,
  `PaperLib.SimpleGraph.CordialLabeling.IsCordialLabeling`,
  `PaperLib.SimpleGraph.CordialLabeling.IsCordial`: Hovey's $A$-cordiality over arbitrary
  `AddCommMonoid`s, $k$-cordiality over `ZMod k`, and Cahit's cordiality over `ZMod 2`.
- Cahit's equivalence between cordiality and balanced bipartitions of cut discrepancy at most `1`:
PaperLib.SimpleGraph.CordialLabeling.isCordial_iff_exists_isBisection_edgeBoundaryDiscrepancy_le_one
  and `PaperLib.SimpleGraph.CordialLabeling.isCordial_iff_exists_card_and_edgeBoundaryCard_mem`.
- `PaperLib.SimpleGraph.CordialLabeling.HoveyThreeCordialConjecture`,
  `PaperLib.SimpleGraph.CordialLabeling.hoveyThreeCordialConjecture_iff_forall`: Hovey's open
  $3$-cordial conjecture and its universe-polymorphic finite-graph equivalence.
- `PaperLib.SimpleGraph.CordialLabeling.isCordial_pathGraph`,
  `PaperLib.SimpleGraph.CordialLabeling.isKCordial_three_pathGraph`,
  `PaperLib.SimpleGraph.CordialLabeling.not_isCordial_top_fin_four`,
  `PaperLib.SimpleGraph.CordialLabeling.isKCordial_three_top_fin_four`: unconditional $2$- and
  $3$-cordiality of `pathGraph n` for all `n : ℕ`, and separation of $3$-cordiality from
  cordiality on $K_4$.

## References

* Elliot Krop, Aryan Mittal, Michael C. Wigal, *The Cordiality Game and the Game Cordiality
  Number*, arXiv:2403.18060 (2024) (source licensed under CC BY 4.0).
-/

public section

open Finset _root_.SimpleGraph

namespace PaperLib.SimpleGraph.CordialLabeling

private lemma ncard_edgeSet_eq_card_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.edgeSet.ncard = #G.edgeFinset := by
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset]

private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma zmod_two_add_eq_one_iff (x y : ZMod 2) :
    x + y = 1 ↔ (x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) := by
  rcases zmod_two_eq_zero_or_one x with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one y with rfl | rfl <;> decide

private def internalEdges {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ A

private lemma mk_mem_internalEdges {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {A : Finset V} {u v : V} :
    s(u, v) ∈ internalEdges G A ↔ G.Adj u v ∧ u ∈ A ∧ v ∈ A := by
  simp only [internalEdges, Finset.mem_filter, mem_edgeFinset, mem_edgeSet, Sym2.mem_iff,
    forall_eq_or_imp, forall_eq]

private lemma mem_edgeBoundaryFinset {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {S : Finset V} {e : Sym2 V} :
    e ∈ G.edgeBoundaryFinset S ↔
      e ∈ G.edgeFinset ∧ (∃ u ∈ S, u ∈ e) ∧ (∃ v ∉ S, v ∈ e) := by
  simp only [edgeBoundaryFinset_def, Finset.mem_filter]
  refine and_congr_right fun _ ↦ ⟨fun ⟨⟨u, hue, huS⟩, ⟨v, hve, hvS⟩⟩ ↦
    ⟨⟨u, huS, hue⟩, ⟨v, hvS, hve⟩⟩, fun ⟨⟨u, huS, hue⟩, ⟨v, hvS, hve⟩⟩ ↦
    ⟨⟨u, hue, huS⟩, ⟨v, hve, hvS⟩⟩⟩

private lemma mk_mem_edgeBoundaryFinset {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {S : Finset V} {u v : V} :
    s(u, v) ∈ G.edgeBoundaryFinset S ↔
      G.Adj u v ∧ ((u ∈ S ∧ v ∉ S) ∨ (u ∉ S ∧ v ∈ S)) := by
  rw [sym2_mem_edgeBoundaryFinset_iff]
  refine and_congr_right fun _ ↦ ?_
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv]

private lemma mem_edgeBoundaryFinset_iff_exists {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {e : Sym2 V} :
    e ∈ G.edgeBoundaryFinset S ↔ ∃ u ∈ S, ∃ v ∉ S, G.Adj u v ∧ e = s(u, v) := by
  induction e using Sym2.ind with | _ x y =>
  rw [mk_mem_edgeBoundaryFinset]
  refine ⟨fun ⟨hadj, h⟩ ↦ h.elim (fun ⟨hx, hy⟩ ↦ ⟨x, hx, y, hy, hadj, rfl⟩)
      (fun ⟨hx, hy⟩ ↦ ⟨y, hy, x, hx, hadj.symm, Sym2.eq_swap⟩),
    fun ⟨u, hu, v, hv, hadj, heq⟩ ↦ ?_⟩
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hadj, Or.inl ⟨hu, hv⟩⟩
  · exact ⟨hadj.symm, Or.inr ⟨hv, hu⟩⟩

private lemma disjoint_internalEdges_edgeBoundaryFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    Disjoint (internalEdges G A) (G.edgeBoundaryFinset A) := by
  rw [Finset.disjoint_left]; rintro e he_int he_bd
  obtain ⟨v, hvA, hve⟩ := ((mem_edgeBoundaryFinset G).mp he_bd).2.2
  exact hvA ((Finset.mem_filter.mp he_int).2 v hve)

/-! ### 1. Classical-Friendly Cut Size and Cut Discrepancy -/

section CutDiscrepancy

variable {V W : Type*}

/-- Number of edges of `G` crossing between `S` and its complement (`#(G.edgeBoundaryFinset S)`,
defined classically without decidability assumptions on `V` or `G.Adj`). -/
@[expose] noncomputable def edgeBoundaryCard [Fintype V] (G : SimpleGraph V) (S : Finset V) : ℕ :=
  by classical exact #(G.edgeBoundaryFinset S)

/-- Definitional expansion of `PaperLib.SimpleGraph.CordialLabeling.edgeBoundaryCard`. -/
theorem edgeBoundaryCard_def [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    edgeBoundaryCard G S = by classical exact #(G.edgeBoundaryFinset S) := rfl

/-- Signed cut discrepancy `2 * (edgeBoundaryCard G S : ℤ) - (G.edgeSet.ncard : ℤ)` of `S`. -/
@[expose] noncomputable def signedEdgeBoundaryDiscrepancy [Fintype V] (G : SimpleGraph V)
    (S : Finset V) : ℤ :=
  2 * (edgeBoundaryCard G S : ℤ) - (G.edgeSet.ncard : ℤ)

/-- Definitional expansion of
`PaperLib.SimpleGraph.CordialLabeling.signedEdgeBoundaryDiscrepancy`. -/
theorem signedEdgeBoundaryDiscrepancy_def [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    signedEdgeBoundaryDiscrepancy G S =
      2 * (edgeBoundaryCard G S : ℤ) - (G.edgeSet.ncard : ℤ) := rfl

/-- Unsigned cut discrepancy `|2 * (edgeBoundaryCard G S : ℤ) - (G.edgeSet.ncard : ℤ)|` in `ℕ`. -/
@[expose] noncomputable def edgeBoundaryDiscrepancy [Fintype V] (G : SimpleGraph V)
    (S : Finset V) : ℕ :=
  (signedEdgeBoundaryDiscrepancy G S).natAbs

/-- Definitional expansion of `PaperLib.SimpleGraph.CordialLabeling.edgeBoundaryDiscrepancy`. -/
theorem edgeBoundaryDiscrepancy_def [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    edgeBoundaryDiscrepancy G S = (signedEdgeBoundaryDiscrepancy G S).natAbs := rfl

@[simp] theorem edgeBoundaryCard_eq_card_edgeBoundaryFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    edgeBoundaryCard G S = #(G.edgeBoundaryFinset S) := by
  rw [edgeBoundaryCard_def]; congr 1; ext e; simp only [mem_edgeBoundaryFinset, mem_edgeFinset]

/-- Set-cardinality formula for `PaperLib.SimpleGraph.CordialLabeling.edgeBoundaryCard` without
decidability assumptions. -/
theorem edgeBoundaryCard_eq_ncard [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    edgeBoundaryCard G S = {e ∈ G.edgeSet | (∃ u ∈ S, u ∈ e) ∧ (∃ v ∉ S, v ∈ e)}.ncard := by
  classical
  rw [edgeBoundaryCard_eq_card_edgeBoundaryFinset, ← Set.ncard_coe_finset]; congr 1; ext e
  simp only [Finset.mem_coe, mem_edgeBoundaryFinset, mem_edgeFinset, Set.mem_ofPred_eq]

/-- Under `[DecidableRel G.Adj]`, `signedEdgeBoundaryDiscrepancy G S` equals
`2 * (edgeBoundaryCard G S : ℤ) - (#G.edgeFinset : ℤ)`. -/
theorem signedEdgeBoundaryDiscrepancy_eq_sub_card_edgeFinset [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    signedEdgeBoundaryDiscrepancy G S = 2 * (edgeBoundaryCard G S : ℤ) - (#G.edgeFinset : ℤ) := by
  rw [signedEdgeBoundaryDiscrepancy_def, ncard_edgeSet_eq_card_edgeFinset]

private lemma card_internalEdges_add_compl_add_edgeBoundaryCard [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    #(internalEdges G S) + #(internalEdges G Sᶜ) + edgeBoundaryCard G S = #G.edgeFinset := by
  rw [edgeBoundaryCard_eq_card_edgeBoundaryFinset]
  have hd1 : Disjoint (internalEdges G S) (internalEdges G Sᶜ) := by
    rw [Finset.disjoint_left]; intro e he1 he2; induction e using Sym2.ind with | _ u v =>
    exact (Finset.mem_compl.mp ((mk_mem_internalEdges G).mp he2).2.1)
      ((mk_mem_internalEdges G).mp he1).2.1
  have hd2 : Disjoint (internalEdges G S ∪ internalEdges G Sᶜ) (G.edgeBoundaryFinset S) := by
    rw [Finset.disjoint_union_left]
    refine ⟨disjoint_internalEdges_edgeBoundaryFinset G S, ?_⟩
    rw [← G.edgeBoundaryFinset_compl S]; exact disjoint_internalEdges_edgeBoundaryFinset G Sᶜ
  rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2]
  congr 1; ext e; induction e using Sym2.ind with | _ u v =>
  simp only [Finset.mem_union, mk_mem_internalEdges, mk_mem_edgeBoundaryFinset,
    Finset.mem_compl, mem_edgeFinset, mem_edgeSet]
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv]

/-- `edgeBoundaryCard G S` equals `#(G.interedges S Sᶜ)`. -/
theorem edgeBoundaryCard_eq_card_interedges_compl [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    edgeBoundaryCard G S = #(G.interedges S Sᶜ) := by
  rw [edgeBoundaryCard_eq_card_edgeBoundaryFinset]; symm
  refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_
  · rintro ⟨u, v⟩ hp; rw [mk_mem_interedges_iff, Finset.mem_compl] at hp
    exact (mk_mem_edgeBoundaryFinset G).mpr ⟨hp.2.2, Or.inl ⟨hp.1, hp.2.1⟩⟩
  · rintro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ heq; rw [mk_mem_interedges_iff, Finset.mem_compl] at hp₁ hp₂
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact (hp₁.2.1 hp₂.1).elim
  · intro e he; obtain ⟨u, hu, v, hv, hadj, rfl⟩ := (mem_edgeBoundaryFinset_iff_exists G).mp he
    exact ⟨(u, v), (mk_mem_interedges_iff G).mpr ⟨hu, Finset.mem_compl.mpr hv, hadj⟩, rfl⟩

/-- On the complete graph `⊤`, `edgeBoundaryCard (⊤ : SimpleGraph V) S` equals
`#S * (Fintype.card V - #S)`. -/
@[simp] theorem edgeBoundaryCard_top [Fintype V] (S : Finset V) :
    edgeBoundaryCard (⊤ : SimpleGraph V) S = #S * (Fintype.card V - #S) := by
  classical
  rw [edgeBoundaryCard_eq_card_interedges_compl]
  have hinter : (⊤ : SimpleGraph V).interedges S Sᶜ = S ×ˢ Sᶜ := by
    ext ⟨u, v⟩
    simp only [mk_mem_interedges_iff, top_adj, ne_eq, Finset.mem_product, Finset.mem_compl]
    exact ⟨fun ⟨hu, hv, _⟩ ↦ ⟨hu, hv⟩, fun ⟨hu, hv⟩ ↦ ⟨hu, hv, fun h ↦ hv (h ▸ hu)⟩⟩
  rw [hinter, Finset.card_product, Finset.card_compl]

@[simp] theorem edgeBoundaryCard_bot [Fintype V] (S : Finset V) :
    edgeBoundaryCard (⊥ : SimpleGraph V) S = 0 := by
  classical simp [edgeBoundaryCard_eq_card_edgeBoundaryFinset, edgeBoundaryFinset_def]

@[simp, grind =] theorem edgeBoundaryCard_empty [Fintype V] (G : SimpleGraph V) :
    edgeBoundaryCard G ∅ = 0 := by classical simp [edgeBoundaryCard_eq_card_edgeBoundaryFinset]

@[simp, grind =] theorem edgeBoundaryCard_univ [Fintype V] (G : SimpleGraph V) :
    edgeBoundaryCard G Finset.univ = 0 := by
  classical simp [edgeBoundaryCard_eq_card_edgeBoundaryFinset]

@[simp, grind =] theorem signedEdgeBoundaryDiscrepancy_empty [Fintype V] (G : SimpleGraph V) :
    signedEdgeBoundaryDiscrepancy G ∅ = -(G.edgeSet.ncard : ℤ) := by
  simp [signedEdgeBoundaryDiscrepancy_def]

@[simp, grind =] theorem signedEdgeBoundaryDiscrepancy_univ [Fintype V] (G : SimpleGraph V) :
    signedEdgeBoundaryDiscrepancy G Finset.univ = -(G.edgeSet.ncard : ℤ) := by
  simp [signedEdgeBoundaryDiscrepancy_def]

@[simp, grind =] theorem edgeBoundaryDiscrepancy_empty [Fintype V] (G : SimpleGraph V) :
    edgeBoundaryDiscrepancy G ∅ = G.edgeSet.ncard := by simp [edgeBoundaryDiscrepancy_def]

@[simp, grind =] theorem edgeBoundaryDiscrepancy_univ [Fintype V] (G : SimpleGraph V) :
    edgeBoundaryDiscrepancy G Finset.univ = G.edgeSet.ncard := by simp [edgeBoundaryDiscrepancy_def]

/-- Every cut has cardinality at most `G.edgeSet.ncard`. -/
theorem edgeBoundaryCard_le_ncard_edgeSet [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    edgeBoundaryCard G S ≤ G.edgeSet.ncard := by
  classical
  rw [edgeBoundaryCard_eq_card_edgeBoundaryFinset, ncard_edgeSet_eq_card_edgeFinset,
    edgeBoundaryFinset_def]
  exact Finset.card_filter_le _ _

@[simp, grind =] theorem coe_edgeBoundaryDiscrepancy [Fintype V] (G : SimpleGraph V)
    (S : Finset V) : (edgeBoundaryDiscrepancy G S : ℤ) = |signedEdgeBoundaryDiscrepancy G S| :=
  Int.natCast_natAbs _

/-- Signed cut discrepancy is bounded above by unsigned cut discrepancy. -/
theorem signedEdgeBoundaryDiscrepancy_le_edgeBoundaryDiscrepancy [Fintype V] (G : SimpleGraph V)
    (S : Finset V) : signedEdgeBoundaryDiscrepancy G S ≤ edgeBoundaryDiscrepancy G S := by
  rw [coe_edgeBoundaryDiscrepancy]; exact le_abs_self _

/-- Negated signed cut discrepancy is bounded above by unsigned cut discrepancy. -/
theorem neg_signedEdgeBoundaryDiscrepancy_le_edgeBoundaryDiscrepancy [Fintype V]
    (G : SimpleGraph V) (S : Finset V) :
    -signedEdgeBoundaryDiscrepancy G S ≤ edgeBoundaryDiscrepancy G S := by
  rw [coe_edgeBoundaryDiscrepancy]; exact neg_le_abs _

/-- Unsigned cut discrepancy never exceeds `G.edgeSet.ncard`. -/
theorem edgeBoundaryDiscrepancy_le_ncard_edgeSet [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    edgeBoundaryDiscrepancy G S ≤ G.edgeSet.ncard := by
  have hle := edgeBoundaryCard_le_ncard_edgeSet G S
  rw [edgeBoundaryDiscrepancy_def, signedEdgeBoundaryDiscrepancy_def]; omega

@[simp] theorem edgeBoundaryCard_compl [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) : edgeBoundaryCard G Sᶜ = edgeBoundaryCard G S := by
  classical simp only [edgeBoundaryCard_eq_card_edgeBoundaryFinset, edgeBoundaryFinset_compl]

/-- Complement invariance of `PaperLib.SimpleGraph.CordialLabeling.edgeBoundaryCard` for
`Finset.univ \ S`. -/
theorem edgeBoundaryCard_sdiff_univ [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) : edgeBoundaryCard G (Finset.univ \ S) = edgeBoundaryCard G S := by
  rw [← compl_eq_univ_sdiff, edgeBoundaryCard_compl]

@[simp] theorem signedEdgeBoundaryDiscrepancy_compl [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) :
    signedEdgeBoundaryDiscrepancy G Sᶜ = signedEdgeBoundaryDiscrepancy G S := by
  simp only [signedEdgeBoundaryDiscrepancy_def, edgeBoundaryCard_compl]

/-- Complement invariance of `PaperLib.SimpleGraph.CordialLabeling.signedEdgeBoundaryDiscrepancy`
for `Finset.univ \ S`. -/
theorem signedEdgeBoundaryDiscrepancy_sdiff_univ [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) :
    signedEdgeBoundaryDiscrepancy G (Finset.univ \ S) = signedEdgeBoundaryDiscrepancy G S := by
  rw [← compl_eq_univ_sdiff, signedEdgeBoundaryDiscrepancy_compl]

@[simp] theorem edgeBoundaryDiscrepancy_compl [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) : edgeBoundaryDiscrepancy G Sᶜ = edgeBoundaryDiscrepancy G S := by
  simp only [edgeBoundaryDiscrepancy_def, signedEdgeBoundaryDiscrepancy_compl]

/-- Complement invariance of `PaperLib.SimpleGraph.CordialLabeling.edgeBoundaryDiscrepancy` for
`Finset.univ \ S`. -/
theorem edgeBoundaryDiscrepancy_sdiff_univ [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) :
    edgeBoundaryDiscrepancy G (Finset.univ \ S) = edgeBoundaryDiscrepancy G S := by
  rw [← compl_eq_univ_sdiff, edgeBoundaryDiscrepancy_compl]

/-- Parity identity `signedEdgeBoundaryDiscrepancy G S % 2 = (G.edgeSet.ncard : ℤ) % 2`. -/
theorem signedEdgeBoundaryDiscrepancy_emod_two [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    signedEdgeBoundaryDiscrepancy G S % 2 = (G.edgeSet.ncard : ℤ) % 2 := by
  rw [signedEdgeBoundaryDiscrepancy_def]; omega

/-- Parity identity `edgeBoundaryDiscrepancy G S % 2 = G.edgeSet.ncard % 2`. -/
theorem edgeBoundaryDiscrepancy_mod_two [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    edgeBoundaryDiscrepancy G S % 2 = G.edgeSet.ncard % 2 := by
  have h := signedEdgeBoundaryDiscrepancy_emod_two G S; rw [edgeBoundaryDiscrepancy_def]; omega

/-- On a graph with an odd number of edges, every subset `S` has cut discrepancy at least `1`. -/
theorem one_le_edgeBoundaryDiscrepancy_of_odd [Fintype V] {G : SimpleGraph V}
    (hodd : Odd G.edgeSet.ncard) (S : Finset V) : 1 ≤ edgeBoundaryDiscrepancy G S := by
  have hmod := edgeBoundaryDiscrepancy_mod_two G S; rcases hodd with ⟨k, hk⟩; omega

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.CordialLabeling.edgeBoundaryCard` under
`Finset.map`. -/
theorem Iso.edgeBoundaryCard_map [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Finset V) :
    edgeBoundaryCard H (S.map e.toEquiv.toEmbedding) = edgeBoundaryCard G S := by
  classical
  have hmem : ∀ x : V, e x ∈ S.map e.toEquiv.toEmbedding ↔ x ∈ S := fun x ↦
    ⟨fun h ↦ by obtain ⟨z, hz, hzx⟩ := Finset.mem_map.mp h; exact e.injective hzx ▸ hz,
      fun hx ↦ Finset.mem_map.mpr ⟨x, hx, rfl⟩⟩
  have hmem' : ∀ y : W, y ∈ S.map e.toEquiv.toEmbedding ↔ e.symm y ∈ S :=
    fun y ↦ Finset.mem_map_equiv
  simp only [edgeBoundaryCard_eq_card_edgeBoundaryFinset]; symm
  refine Finset.card_bij (fun x _ ↦ x.map e) ?_ ?_ ?_
  · intro x hx; induction x using Sym2.ind with | _ u v =>
    rw [mk_mem_edgeBoundaryFinset] at hx
    rw [Sym2.map_mk, mk_mem_edgeBoundaryFinset, hmem u, hmem v]
    exact ⟨e.map_adj_iff.mpr hx.1, hx.2⟩
  · intro x₁ _ x₂ _ hmap; exact Sym2.map.injective e.injective hmap
  · intro y hy; induction y using Sym2.ind with | _ u' v' =>
    rw [mk_mem_edgeBoundaryFinset, hmem' u', hmem' v'] at hy
    exact ⟨s(e.symm u', e.symm v'),
      (mk_mem_edgeBoundaryFinset G).mpr ⟨e.symm.map_adj_iff.mpr hy.1, hy.2⟩, by simp⟩

/-- Graph isomorphisms preserve
`PaperLib.SimpleGraph.CordialLabeling.signedEdgeBoundaryDiscrepancy` under `Finset.map`. -/
theorem Iso.signedEdgeBoundaryDiscrepancy_map [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (S : Finset V) :
    signedEdgeBoundaryDiscrepancy H (S.map e.toEquiv.toEmbedding) =
      signedEdgeBoundaryDiscrepancy G S := by
  classical
  rw [signedEdgeBoundaryDiscrepancy_eq_sub_card_edgeFinset H,
    signedEdgeBoundaryDiscrepancy_eq_sub_card_edgeFinset G,
    Iso.edgeBoundaryCard_map e S, e.card_edgeFinset_eq]

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.CordialLabeling.edgeBoundaryDiscrepancy`
under `Finset.map`. -/
theorem Iso.edgeBoundaryDiscrepancy_map [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (S : Finset V) :
    edgeBoundaryDiscrepancy H (S.map e.toEquiv.toEmbedding) = edgeBoundaryDiscrepancy G S := by
  rw [edgeBoundaryDiscrepancy_def, edgeBoundaryDiscrepancy_def,
    Iso.signedEdgeBoundaryDiscrepancy_map e S]

/-- Edge-count additivity across an edge-disjoint union `G₁ ⊔ G₂`. -/
theorem ncard_edgeSet_sup_of_disjoint [Finite V] {G₁ G₂ : SimpleGraph V}
    (h : Disjoint G₁.edgeSet G₂.edgeSet) :
    (G₁ ⊔ G₂).edgeSet.ncard = G₁.edgeSet.ncard + G₂.edgeSet.ncard := by
  rw [edgeSet_sup, Set.ncard_union_eq h G₁.edgeSet.toFinite G₂.edgeSet.toFinite]

/-- Cut-size additivity across an edge-disjoint union `G₁ ⊔ G₂`. -/
theorem edgeBoundaryCard_sup_of_disjoint [Fintype V] {G₁ G₂ : SimpleGraph V}
    (h : Disjoint G₁.edgeSet G₂.edgeSet) (S : Finset V) :
    edgeBoundaryCard (G₁ ⊔ G₂) S = edgeBoundaryCard G₁ S + edgeBoundaryCard G₂ S := by
  classical
  simp only [edgeBoundaryCard_eq_card_edgeBoundaryFinset]
  have hdisj : Disjoint (G₁.edgeBoundaryFinset S) (G₂.edgeBoundaryFinset S) := by
    rw [Finset.disjoint_left]; intro e he1 he2
    exact Set.disjoint_left.mp h (mem_edgeFinset.mp ((mem_edgeBoundaryFinset G₁).mp he1).1)
      (mem_edgeFinset.mp ((mem_edgeBoundaryFinset G₂).mp he2).1)
  rw [← Finset.card_union_of_disjoint hdisj]; congr 1; ext e
  simp only [Finset.mem_union, mem_edgeBoundaryFinset, mem_edgeFinset, edgeSet_sup, Set.mem_union]
  exact or_and_right

/-- Signed cut-discrepancy additivity across an edge-disjoint union `G₁ ⊔ G₂`. -/
theorem signedEdgeBoundaryDiscrepancy_sup_of_disjoint [Fintype V] {G₁ G₂ : SimpleGraph V}
    (h : Disjoint G₁.edgeSet G₂.edgeSet) (S : Finset V) :
    signedEdgeBoundaryDiscrepancy (G₁ ⊔ G₂) S =
      signedEdgeBoundaryDiscrepancy G₁ S + signedEdgeBoundaryDiscrepancy G₂ S := by
  simp only [signedEdgeBoundaryDiscrepancy_def, edgeBoundaryCard_sup_of_disjoint h S,
    ncard_edgeSet_sup_of_disjoint h]; push_cast; ring

/-- Unsigned cut-discrepancy triangle inequality across an edge-disjoint union `G₁ ⊔ G₂`. -/
theorem edgeBoundaryDiscrepancy_sup_le_of_disjoint [Fintype V] {G₁ G₂ : SimpleGraph V}
    (h : Disjoint G₁.edgeSet G₂.edgeSet) (S : Finset V) :
    edgeBoundaryDiscrepancy (G₁ ⊔ G₂) S ≤
      edgeBoundaryDiscrepancy G₁ S + edgeBoundaryDiscrepancy G₂ S := by
  rw [edgeBoundaryDiscrepancy_def, edgeBoundaryDiscrepancy_def, edgeBoundaryDiscrepancy_def,
    signedEdgeBoundaryDiscrepancy_sup_of_disjoint h S]
  exact Int.natAbs_add_le _ _

private lemma card_edgeFinset_induce_eq_card_internalEdges [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    #(G.induce (U : Set V)).edgeFinset = #(internalEdges G U) := by
  refine Finset.card_bij (fun e _ ↦ e.map Subtype.val) ?_ ?_ ?_
  · intro e he; induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeFinset] at he; exact (mk_mem_internalEdges G).mpr ⟨he, u.property, v.property⟩
  · intro e₁ _ e₂ _ heq; exact Sym2.map.injective Subtype.val_injective heq
  · intro e he; induction e using Sym2.ind with | _ u v =>
    obtain ⟨hadj, hu, hv⟩ := (mk_mem_internalEdges G).mp he
    exact ⟨s(⟨u, hu⟩, ⟨v, hv⟩), mem_edgeFinset.mpr hadj, rfl⟩

private lemma edgeBoundaryCard_induce_subtype_eq_filter [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U S : Finset V) :
    edgeBoundaryCard (G.induce (U : Set V)) (S.subtype (· ∈ U)) =
      #(internalEdges G U ∩ G.edgeBoundaryFinset S) := by
  rw [edgeBoundaryCard_eq_card_edgeBoundaryFinset]
  refine Finset.card_bij (fun e _ ↦ e.map Subtype.val) ?_ ?_ ?_
  · intro e he; induction e using Sym2.ind with | _ u v =>
    rw [mk_mem_edgeBoundaryFinset] at he; simp only [Finset.mem_subtype] at he
    rw [Sym2.map_mk, Finset.mem_inter, mk_mem_internalEdges, mk_mem_edgeBoundaryFinset]
    exact ⟨⟨he.1, u.property, v.property⟩, he.1, he.2⟩
  · intro e₁ _ e₂ _ heq; exact Sym2.map.injective Subtype.val_injective heq
  · intro e he; induction e using Sym2.ind with | _ u v =>
    rw [Finset.mem_inter, mk_mem_internalEdges, mk_mem_edgeBoundaryFinset] at he
    obtain ⟨⟨hadj, hu, hv⟩, _, hbd⟩ := he
    refine ⟨s(⟨u, hu⟩, ⟨v, hv⟩), ?_, rfl⟩
    rw [mk_mem_edgeBoundaryFinset]; simp only [Finset.mem_subtype]; exact ⟨hadj, hbd⟩

/-- Decomposition of `G.edgeSet.ncard` across `V₁` and `Finset.univ \ V₁`. -/
theorem ncard_edgeSet_eq_induce_add_induce_sdiff_add_edgeBoundaryCard [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (V₁ : Finset V) :
    G.edgeSet.ncard =
      (G.induce (V₁ : Set V)).edgeSet.ncard +
        (G.induce ((Finset.univ \ V₁ : Finset V) : Set V)).edgeSet.ncard +
        edgeBoundaryCard G V₁ := by
  classical
  rw [ncard_edgeSet_eq_card_edgeFinset, ncard_edgeSet_eq_card_edgeFinset,
    ncard_edgeSet_eq_card_edgeFinset, card_edgeFinset_induce_eq_card_internalEdges,
    card_edgeFinset_induce_eq_card_internalEdges, ← compl_eq_univ_sdiff,
    card_internalEdges_add_compl_add_edgeBoundaryCard G V₁]

/-- Decomposition of `edgeBoundaryCard G S` across `V₁` and `Finset.univ \ V₁`. -/
theorem edgeBoundaryCard_eq_induce_add_induce_sdiff_add [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (V₁ S : Finset V) :
    edgeBoundaryCard G S =
      edgeBoundaryCard (G.induce (V₁ : Set V)) (S.subtype (· ∈ V₁)) +
        edgeBoundaryCard (G.induce ((Finset.univ \ V₁ : Finset V) : Set V))
          (S.subtype (· ∈ Finset.univ \ V₁)) +
        #(G.edgeBoundaryFinset V₁ ∩ G.edgeBoundaryFinset S) := by
  rw [edgeBoundaryCard_eq_card_edgeBoundaryFinset, edgeBoundaryCard_induce_subtype_eq_filter,
    edgeBoundaryCard_induce_subtype_eq_filter, ← compl_eq_univ_sdiff]
  let A₁ := internalEdges G V₁ ∩ G.edgeBoundaryFinset S
  let A₂ := internalEdges G V₁ᶜ ∩ G.edgeBoundaryFinset S
  let A₃ := G.edgeBoundaryFinset V₁ ∩ G.edgeBoundaryFinset S
  have hd12 : Disjoint A₁ A₂ := by
    refine Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left ?_
    rw [Finset.disjoint_left]; intro e he1 he2; induction e using Sym2.ind with | _ u v =>
    exact (Finset.mem_compl.mp ((mk_mem_internalEdges G).mp he2).2.1)
      ((mk_mem_internalEdges G).mp he1).2.1
  have hd123 : Disjoint (A₁ ∪ A₂) A₃ := by
    rw [Finset.disjoint_union_left]
    refine ⟨Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left
      (disjoint_internalEdges_edgeBoundaryFinset G V₁), ?_⟩
    refine Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left ?_
    rw [← G.edgeBoundaryFinset_compl V₁]; exact disjoint_internalEdges_edgeBoundaryFinset G V₁ᶜ
  change #(G.edgeBoundaryFinset S) = #A₁ + #A₂ + #A₃
  rw [← Finset.card_union_of_disjoint hd12, ← Finset.card_union_of_disjoint hd123]
  congr 1; ext e; induction e using Sym2.ind with | _ u v =>
  simp only [A₁, A₂, A₃, Finset.mem_union, Finset.mem_inter, mk_mem_internalEdges,
    mk_mem_edgeBoundaryFinset, Finset.mem_compl]
  by_cases hu : u ∈ V₁ <;> by_cases hv : v ∈ V₁ <;> tauto

/-- Induced-subgraph plus cross-edge decomposition of
`PaperLib.SimpleGraph.CordialLabeling.signedEdgeBoundaryDiscrepancy`. -/
theorem signedEdgeBoundaryDiscrepancy_eq_induce_add_induce_sdiff_add [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (V₁ S : Finset V) :
    signedEdgeBoundaryDiscrepancy G S =
      signedEdgeBoundaryDiscrepancy (G.induce (V₁ : Set V)) (S.subtype (· ∈ V₁)) +
        signedEdgeBoundaryDiscrepancy (G.induce ((Finset.univ \ V₁ : Finset V) : Set V))
          (S.subtype (· ∈ Finset.univ \ V₁)) +
        (2 * (#(G.edgeBoundaryFinset V₁ ∩ G.edgeBoundaryFinset S) : ℤ) -
          (edgeBoundaryCard G V₁ : ℤ)) := by
  simp only [signedEdgeBoundaryDiscrepancy_def,
    edgeBoundaryCard_eq_induce_add_induce_sdiff_add G V₁ S,
    ncard_edgeSet_eq_induce_add_induce_sdiff_add_edgeBoundaryCard G V₁]; push_cast; ring

private lemma symmDiff_cut_iff_of_cross [DecidableEq V] {S V₁ : Finset V} {u v : V}
    (hcross : (u ∈ V₁ ∧ v ∉ V₁) ∨ (u ∉ V₁ ∧ v ∈ V₁)) :
    ((u ∈ symmDiff S V₁ ∧ v ∉ symmDiff S V₁) ∨ (u ∉ symmDiff S V₁ ∧ v ∈ symmDiff S V₁)) ↔
      ¬((u ∈ S ∧ v ∉ S) ∨ (u ∉ S ∧ v ∈ S)) := by
  rcases hcross with ⟨huV, hvV⟩ | ⟨huV, hvV⟩
  · have hu : u ∈ symmDiff S V₁ ↔ u ∉ S := by simp [Finset.mem_symmDiff, huV]
    have hv : v ∈ symmDiff S V₁ ↔ v ∈ S := by simp [Finset.mem_symmDiff, hvV]
    rw [hu, hv]; by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S <;> simp [huS, hvS]
  · have hu : u ∈ symmDiff S V₁ ↔ u ∈ S := by simp [Finset.mem_symmDiff, huV]
    have hv : v ∈ symmDiff S V₁ ↔ v ∉ S := by simp [Finset.mem_symmDiff, hvV]
    rw [hu, hv]; by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S <;> simp [huS, hvS]

/-- Partial-complement identity across `V₁` and `Finset.univ \ V₁` (without `[DecidableRel G.Adj]`):
averaging the signed discrepancies of `S` and `symmDiff S V₁` cancels all cross edges. -/
theorem signedEdgeBoundaryDiscrepancy_add_symmDiff [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (V₁ S : Finset V) :
    signedEdgeBoundaryDiscrepancy G S + signedEdgeBoundaryDiscrepancy G (symmDiff S V₁) =
      2 * signedEdgeBoundaryDiscrepancy (G.induce (V₁ : Set V)) (S.subtype (· ∈ V₁)) +
        2 * signedEdgeBoundaryDiscrepancy (G.induce ((Finset.univ \ V₁ : Finset V) : Set V))
          (S.subtype (· ∈ Finset.univ \ V₁)) := by
  classical
  rw [signedEdgeBoundaryDiscrepancy_eq_induce_add_induce_sdiff_add G V₁ S,
    signedEdgeBoundaryDiscrepancy_eq_induce_add_induce_sdiff_add G V₁ (symmDiff S V₁)]
  have hsub1 : (symmDiff S V₁).subtype (· ∈ V₁) = (S.subtype (· ∈ V₁))ᶜ := by
    ext ⟨v, hv⟩; simp [Finset.mem_symmDiff, hv]
  have hsub2 : (symmDiff S V₁).subtype (· ∈ Finset.univ \ V₁) =
      S.subtype (· ∈ Finset.univ \ V₁) := by
    ext ⟨v, hv⟩; simp [Finset.mem_symmDiff, (Finset.mem_sdiff.mp hv).2]
  have hcross : #(G.edgeBoundaryFinset V₁ ∩ G.edgeBoundaryFinset S) +
      #(G.edgeBoundaryFinset V₁ ∩ G.edgeBoundaryFinset (symmDiff S V₁)) =
      edgeBoundaryCard G V₁ := by
    rw [edgeBoundaryCard_eq_card_edgeBoundaryFinset]
    have hd : Disjoint (G.edgeBoundaryFinset V₁ ∩ G.edgeBoundaryFinset S)
        (G.edgeBoundaryFinset V₁ ∩ G.edgeBoundaryFinset (symmDiff S V₁)) := by
      rw [Finset.disjoint_left]; intro e he1 he2; induction e using Sym2.ind with | _ u v =>
      rw [Finset.mem_inter, mk_mem_edgeBoundaryFinset, mk_mem_edgeBoundaryFinset] at he1 he2
      exact ((symmDiff_cut_iff_of_cross he1.1.2).mp he2.2.2) he1.2.2
    rw [← Finset.card_union_of_disjoint hd]; congr 1; ext e
    induction e using Sym2.ind with | _ u v =>
    simp only [Finset.mem_union, Finset.mem_inter, mk_mem_edgeBoundaryFinset]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hV ↦ ?_⟩
    by_cases hS : (u ∈ S ∧ v ∉ S) ∨ (u ∉ S ∧ v ∈ S)
    · exact Or.inl ⟨hV, hV.1, hS⟩
    · exact Or.inr ⟨hV, hV.1, (symmDiff_cut_iff_of_cross hV.2).mpr hS⟩
  rw [hsub1, signedEdgeBoundaryDiscrepancy_compl, hsub2, ← hcross]; push_cast; ring

end CutDiscrepancy

/-! ### 2. Hovey's $A$-Cordiality, $k$-Cordiality, Cahit's Cordiality, and Hovey's Conjecture -/

section CordialDefinitions

variable {V W A B : Type*}

/-- Sum edge labeling `e = s(u, v) ↦ f u + f v` on `G` induced by `f : V → A`. -/
@[expose] def inducedSumEdgeLabeling [AddCommMonoid A] (G : SimpleGraph V) (f : V → A) :
    G.EdgeLabeling A :=
  fun e ↦ Sym2.lift ⟨fun u v ↦ f u + f v, fun u v ↦ add_comm (f u) (f v)⟩ e.val

/-- Definitional expansion of `PaperLib.SimpleGraph.CordialLabeling.inducedSumEdgeLabeling`. -/
theorem inducedSumEdgeLabeling_def [AddCommMonoid A] (G : SimpleGraph V) (f : V → A)
    (e : G.edgeSet) :
    inducedSumEdgeLabeling G f e =
      Sym2.lift ⟨fun u v ↦ f u + f v, fun u v ↦ add_comm (f u) (f v)⟩ e.val := rfl

@[simp, grind =] theorem inducedSumEdgeLabeling_get [AddCommMonoid A] (G : SimpleGraph V)
    (f : V → A) {u v : V} (h : G.Adj u v) :
    (inducedSumEdgeLabeling G f).get u v h = f u + f v := rfl

@[simp, grind =] theorem inducedSumEdgeLabeling_mk [AddCommMonoid A] (G : SimpleGraph V)
    (f : V → A) {u v : V} (h : s(u, v) ∈ G.edgeSet) :
    inducedSumEdgeLabeling G f ⟨s(u, v), h⟩ = f u + f v := rfl

@[simp] private lemma labelGraph_inducedSumEdgeLabeling_adj [AddCommMonoid A] (G : SimpleGraph V)
    (f : V → A) (a : A) (u v : V) :
    ((inducedSumEdgeLabeling G f).labelGraph a).Adj u v ↔ G.Adj u v ∧ f u + f v = a := by
  rw [EdgeLabeling.labelGraph_adj]; exact ⟨fun ⟨h, ha⟩ ↦ ⟨h, ha⟩, fun ⟨h, ha⟩ ↦ ⟨h, ha⟩⟩

@[simp] theorem inducedSumEdgeLabeling_pullback [AddCommMonoid A] {G : SimpleGraph V}
    {H : SimpleGraph W} (f : W → A) (φ : G →g H) :
    (inducedSumEdgeLabeling H f).pullback φ = inducedSumEdgeLabeling G (f ∘ φ) := by ext u v h; rfl

@[simp] theorem inducedSumEdgeLabeling_compRight [AddCommMonoid A] [AddCommMonoid B] {F : Type*}
    [FunLike F A B] [AddMonoidHomClass F A B] (G : SimpleGraph V) (f : V → A) (π : F) :
    (inducedSumEdgeLabeling G f).compRight π = inducedSumEdgeLabeling G (π ∘ f) := by
  ext u v h; simp

/-- A vertex labeling `f : V → A` on a finite vertex type `V` is *cordial vertex-balanced* if the
fiber cardinalities of any two elements of `A` in `Finset.univ` differ by at most `1`. -/
@[expose] def IsVertexCordialBalanced [Fintype V] (f : V → A) : Prop :=
  by
    classical
    exact ∀ a b : A,
      #(Finset.univ.filter fun v ↦ f v = a) ≤ #(Finset.univ.filter fun v ↦ f v = b) + 1

/-- Definitional expansion of `PaperLib.SimpleGraph.CordialLabeling.IsVertexCordialBalanced`. -/
theorem isVertexCordialBalanced_def [Fintype V] (f : V → A) :
    IsVertexCordialBalanced f =
      by
        classical
        exact ∀ a b : A,
          #(Finset.univ.filter fun v ↦ f v = a) ≤ #(Finset.univ.filter fun v ↦ f v = b) + 1 := rfl

private lemma ncard_preimage_singleton_eq_card_filter [Fintype V] [DecidableEq A] (f : V → A)
    (a : A) : (f ⁻¹' {a}).ncard = #(Finset.univ.filter fun v ↦ f v = a) := by
  rw [← Set.ncard_coe_finset]; congr 1; ext v; simp

/-- `Finset.filter` characterization of `IsVertexCordialBalanced` under `[DecidableEq A]`. -/
theorem isVertexCordialBalanced_iff_card_filter [Fintype V] [DecidableEq A] {f : V → A} :
    IsVertexCordialBalanced f ↔
      ∀ a b : A,
        #(Finset.univ.filter fun v ↦ f v = a) ≤ #(Finset.univ.filter fun v ↦ f v = b) + 1 := by
  rw [isVertexCordialBalanced_def]; classical congr!

@[grind =] theorem isVertexCordialBalanced_iff [Fintype V] {f : V → A} :
    IsVertexCordialBalanced f ↔ ∀ a b : A, (f ⁻¹' {a}).ncard ≤ (f ⁻¹' {b}).ncard + 1 := by
  classical
  rw [isVertexCordialBalanced_iff_card_filter]
  simp only [ncard_preimage_singleton_eq_card_filter]

/-- `Int.natAbs` characterization of `IsVertexCordialBalanced` under `[DecidableEq A]`. -/
theorem isVertexCordialBalanced_iff_natAbs_le_one [Fintype V] [DecidableEq A] {f : V → A} :
    IsVertexCordialBalanced f ↔
      ∀ a b : A,
        Int.natAbs ((#(Finset.univ.filter fun v ↦ f v = a) : ℤ) -
          #(Finset.univ.filter fun v ↦ f v = b)) ≤ 1 := by
  rw [isVertexCordialBalanced_iff_card_filter]
  exact ⟨fun h a b ↦ by have := h a b; have := h b a; omega,
    fun h a b ↦ by have := h a b; omega⟩

/-- Pre-composing with a bijection `W ≃ V` preserves and reflects `IsVertexCordialBalanced`. -/
theorem isVertexCordialBalanced_comp_equiv_iff [Fintype V] [Fintype W] (e : W ≃ V) (f : V → A) :
    IsVertexCordialBalanced (f ∘ e) ↔ IsVertexCordialBalanced f := by
  have hcard : ∀ a : A, ((f ∘ e) ⁻¹' {a}).ncard = (f ⁻¹' {a}).ncard := fun a ↦ by
    rw [← Set.ncard_image_of_injective _ e.injective]; congr 1; ext v
    exact ⟨fun ⟨w, hw, hwv⟩ ↦ hwv ▸ hw,
      fun hv ↦ ⟨e.symm v, by simpa using hv, e.apply_symm_apply v⟩⟩
  simp only [isVertexCordialBalanced_iff, hcard]

/-- Post-composing with a bijection `A ≃ B` preserves and reflects `IsVertexCordialBalanced`. -/
theorem isVertexCordialBalanced_equiv_comp_iff [Fintype V] (e : A ≃ B) (f : V → A) :
    IsVertexCordialBalanced (e ∘ f) ↔ IsVertexCordialBalanced f := by
  have hpre : ∀ b : B, (e ∘ f) ⁻¹' {b} = f ⁻¹' {e.symm b} := fun b ↦ by
    ext v; simp [e.eq_symm_apply]
  simp only [isVertexCordialBalanced_iff, hpre]
  exact ⟨fun h a₁ a₂ ↦ by simpa using h (e a₁) (e a₂), fun h b₁ b₂ ↦ h (e.symm b₁) (e.symm b₂)⟩

/-- Hovey's (1991) *$A$-cordial labeling*: both vertex label multiplicities and induced sum edge
label multiplicities differ by at most `1` across all pairs `a, b : A`. -/
@[expose] def IsACordialLabeling [Fintype V] [AddCommMonoid A] (G : SimpleGraph V)
    (f : V → A) : Prop :=
  IsVertexCordialBalanced f ∧
    by
      classical
      exact ∀ a b : A,
        (inducedSumEdgeLabeling G f).edgeCount a ≤ (inducedSumEdgeLabeling G f).edgeCount b + 1

/-- Definitional expansion of `PaperLib.SimpleGraph.CordialLabeling.IsACordialLabeling`. -/
theorem isACordialLabeling_def [Fintype V] [AddCommMonoid A] (G : SimpleGraph V) (f : V → A) :
    IsACordialLabeling G f =
      (IsVertexCordialBalanced f ∧
        by
          classical
          exact ∀ a b : A,
            (inducedSumEdgeLabeling G f).edgeCount a ≤
              (inducedSumEdgeLabeling G f).edgeCount b + 1) := rfl

/-- Every $A$-cordial labeling is cordial vertex-balanced. -/
theorem IsACordialLabeling.isVertexCordialBalanced [Fintype V] [AddCommMonoid A]
    {G : SimpleGraph V} {f : V → A} (hf : IsACordialLabeling G f) :
    IsVertexCordialBalanced f := hf.1

private lemma classical_edgeCount_eq_ncard [Fintype V] (G : SimpleGraph V)
    (C : G.EdgeLabeling A) (a : A) :
    (by classical exact C.edgeCount a) = (C.labelGraph a).edgeSet.ncard := by
  classical rw [EdgeLabeling.edgeCount_def, ← ncard_edgeSet_eq_card_edgeFinset]

/-- Characterization of `IsACordialLabeling` via `EdgeLabeling.edgeCount`. -/
theorem isACordialLabeling_iff_edgeCount [Fintype V] [AddCommMonoid A] [DecidableEq A]
    {G : SimpleGraph V} [DecidableRel G.Adj] {f : V → A} :
    IsACordialLabeling G f ↔
      IsVertexCordialBalanced f ∧
        ∀ a b : A,
          (inducedSumEdgeLabeling G f).edgeCount a ≤
            (inducedSumEdgeLabeling G f).edgeCount b + 1 := by
  rw [isACordialLabeling_def]; refine and_congr_right fun _ ↦ forall₂_congr fun a b ↦ ?_
  rw [classical_edgeCount_eq_ncard, classical_edgeCount_eq_ncard,
    ncard_edgeSet_eq_card_edgeFinset, ncard_edgeSet_eq_card_edgeFinset,
    ← EdgeLabeling.edgeCount_def, ← EdgeLabeling.edgeCount_def]

/-- Decidability-free characterization of `IsACordialLabeling` via `Set.ncard`. -/
theorem isACordialLabeling_iff_ncard [Fintype V] [AddCommMonoid A] {G : SimpleGraph V}
    {f : V → A} :
    IsACordialLabeling G f ↔
      IsVertexCordialBalanced f ∧
        ∀ a b : A,
          ((inducedSumEdgeLabeling G f).labelGraph a).edgeSet.ncard ≤
            ((inducedSumEdgeLabeling G f).labelGraph b).edgeSet.ncard + 1 := by
  classical
  rw [isACordialLabeling_iff_edgeCount]; refine and_congr_right fun _ ↦ forall₂_congr fun a b ↦ ?_
  rw [EdgeLabeling.edgeCount_def, EdgeLabeling.edgeCount_def,
    ← ncard_edgeSet_eq_card_edgeFinset, ← ncard_edgeSet_eq_card_edgeFinset]

/-- A finite simple graph `G` is *$A$-cordial* (Hovey, 1991) if it admits an $A$-cordial labeling.
-/
@[expose] def IsACordial [Fintype V] (G : SimpleGraph V) (A : Type*) [AddCommMonoid A] : Prop :=
  ∃ f : V → A, IsACordialLabeling G f

/-- Definitional expansion of `PaperLib.SimpleGraph.CordialLabeling.IsACordial`. -/
theorem isACordial_def [Fintype V] (G : SimpleGraph V) (A : Type*) [AddCommMonoid A] :
    IsACordial G A = ∃ f : V → A, IsACordialLabeling G f := rfl

@[grind =] theorem isACordial_iff [Fintype V] {G : SimpleGraph V} {A : Type*}
    [AddCommMonoid A] : IsACordial G A ↔ ∃ f : V → A, IsACordialLabeling G f := Iff.rfl

/-- A vertex labeling `f : V → ZMod k` is a *$k$-cordial labeling* of `G`. -/
@[expose] def IsKCordialLabeling [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (f : V → ZMod k) : Prop :=
  IsACordialLabeling G f

/-- Definitional expansion of `PaperLib.SimpleGraph.CordialLabeling.IsKCordialLabeling`. -/
theorem isKCordialLabeling_def [Fintype V] (G : SimpleGraph V) (k : ℕ) (f : V → ZMod k) :
    IsKCordialLabeling G k f = IsACordialLabeling G f := rfl

@[simp, grind =] theorem isKCordialLabeling_iff [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {f : V → ZMod k} : IsKCordialLabeling G k f ↔ IsACordialLabeling G f := Iff.rfl

/-- A finite simple graph `G` is *$k$-cordial* (Hovey, 1991) if it is `(ZMod k)`-cordial. -/
@[expose] def IsKCordial [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop := IsACordial G (ZMod k)

/-- Definitional expansion of `PaperLib.SimpleGraph.CordialLabeling.IsKCordial`. -/
theorem isKCordial_def [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    IsKCordial G k = IsACordial G (ZMod k) := rfl

/-- Existential characterization of `PaperLib.SimpleGraph.CordialLabeling.IsKCordial`. -/
theorem isKCordial_iff_exists [Fintype V] {G : SimpleGraph V} {k : ℕ} :
    IsKCordial G k ↔ ∃ f : V → ZMod k, IsKCordialLabeling G k f := Iff.rfl

/-- Cahit's (1987) *cordial labeling*: a `2`-cordial labeling `f : V → ZMod 2` of `G`. -/
@[expose] def IsCordialLabeling [Fintype V] (G : SimpleGraph V) (f : V → ZMod 2) : Prop :=
  IsKCordialLabeling G 2 f

/-- Definitional expansion of `PaperLib.SimpleGraph.CordialLabeling.IsCordialLabeling`. -/
theorem isCordialLabeling_def [Fintype V] (G : SimpleGraph V) (f : V → ZMod 2) :
    IsCordialLabeling G f = IsKCordialLabeling G 2 f := rfl

/-- Bridge from `PaperLib.SimpleGraph.CordialLabeling.IsCordialLabeling` to
`EdgeLabeling.IsEdgeFriendly`. -/
theorem isCordialLabeling_iff_isEdgeFriendly [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {f : V → ZMod 2} :
    IsCordialLabeling G f ↔
      IsVertexCordialBalanced f ∧ (inducedSumEdgeLabeling G f).IsEdgeFriendly := by
  rw [isCordialLabeling_def, isKCordialLabeling_def, isACordialLabeling_iff_edgeCount,
    EdgeLabeling.isEdgeFriendly_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨h 0 1, h 1 0⟩, fun ⟨h01, h10⟩ a b ↦ ?_⟩
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one b with rfl | rfl <;> omega

/-- Cahit's (1987) *cordial graph*: a finite simple graph `G` that is `2`-cordial. -/
@[expose] def IsCordial [Fintype V] (G : SimpleGraph V) : Prop := IsKCordial G 2

/-- Definitional expansion of `PaperLib.SimpleGraph.CordialLabeling.IsCordial`. -/
theorem isCordial_def [Fintype V] (G : SimpleGraph V) : IsCordial G = IsKCordial G 2 := rfl

/-- Existential characterization of `PaperLib.SimpleGraph.CordialLabeling.IsCordial`. -/
theorem isCordial_iff_exists [Fintype V] {G : SimpleGraph V} :
    IsCordial G ↔ ∃ f : V → ZMod 2, IsCordialLabeling G f := Iff.rfl

/-- Graph isomorphisms preserve and reflect
`PaperLib.SimpleGraph.CordialLabeling.IsACordialLabeling` under pullback. -/
theorem Iso.isACordialLabeling_comp_iff [Fintype V] [Fintype W] [AddCommMonoid A]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (f : W → A) :
    IsACordialLabeling G (f ∘ e) ↔ IsACordialLabeling H f := by
  classical
  have hbal : IsVertexCordialBalanced (f ∘ e) ↔ IsVertexCordialBalanced f :=
    isVertexCordialBalanced_comp_equiv_iff e.toEquiv f
  rw [isACordialLabeling_iff_edgeCount, isACordialLabeling_iff_edgeCount, hbal]
  refine and_congr_right fun _ ↦ forall₂_congr fun a b ↦ ?_
  have hpull : inducedSumEdgeLabeling G (f ∘ e) = (inducedSumEdgeLabeling H f).pullback e.toHom :=
    (inducedSumEdgeLabeling_pullback f e.toHom).symm
  rw [hpull, EdgeLabeling.edgeCount_pullback_iso, EdgeLabeling.edgeCount_pullback_iso]

/-- Graph isomorphisms preserve and reflect `PaperLib.SimpleGraph.CordialLabeling.IsACordial`. -/
theorem Iso.isACordial_iff [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (A : Type*) [AddCommMonoid A] : IsACordial G A ↔ IsACordial H A :=
  ⟨fun ⟨f, hf⟩ ↦ ⟨f ∘ e.symm, (Iso.isACordialLabeling_comp_iff e.symm f).mpr hf⟩,
   fun ⟨f, hf⟩ ↦ ⟨f ∘ e, (Iso.isACordialLabeling_comp_iff e f).mpr hf⟩⟩

/-- Additive equivalences `A ≃+ B` preserve and reflect
`PaperLib.SimpleGraph.CordialLabeling.IsACordialLabeling`. -/
theorem AddEquiv.isACordialLabeling_comp_iff [Fintype V] [AddCommMonoid A] [AddCommMonoid B]
    (e : A ≃+ B) {G : SimpleGraph V} (f : V → A) :
    IsACordialLabeling G (e ∘ f) ↔ IsACordialLabeling G f := by
  classical
  have hbal : IsVertexCordialBalanced (e ∘ f) ↔ IsVertexCordialBalanced f :=
    isVertexCordialBalanced_equiv_comp_iff e.toEquiv f
  rw [isACordialLabeling_iff_edgeCount, isACordialLabeling_iff_edgeCount, hbal]
  have hedge : ∀ b : B, (inducedSumEdgeLabeling G (e ∘ f)).edgeCount b =
      (inducedSumEdgeLabeling G f).edgeCount (e.symm b) := fun b ↦ by
    rw [EdgeLabeling.edgeCount_def, EdgeLabeling.edgeCount_def]; congr 1; ext x
    induction x using Sym2.ind with | _ u v =>
    simp only [mem_edgeFinset, mem_edgeSet, labelGraph_inducedSumEdgeLabeling_adj,
      Function.comp_apply, ← map_add, e.eq_symm_apply]
  refine and_congr_right fun _ ↦ ?_
  simp only [hedge]
  exact ⟨fun h a₁ a₂ ↦ by simpa using h (e a₁) (e a₂), fun h b₁ b₂ ↦ h (e.symm b₁) (e.symm b₂)⟩

/-- Additive equivalences `A ≃+ B` preserve and reflect
`PaperLib.SimpleGraph.CordialLabeling.IsACordial`. -/
theorem AddEquiv.isACordial_iff [Fintype V] [AddCommMonoid A] [AddCommMonoid B] (e : A ≃+ B)
    {G : SimpleGraph V} : IsACordial G A ↔ IsACordial G B :=
  ⟨fun ⟨f, hf⟩ ↦ ⟨e ∘ f, (AddEquiv.isACordialLabeling_comp_iff e f).mpr hf⟩,
   fun ⟨g, hg⟩ ↦ ⟨e.symm ∘ g, (AddEquiv.isACordialLabeling_comp_iff e.symm g).mpr hg⟩⟩

/-- Graph isomorphisms preserve and reflect
`PaperLib.SimpleGraph.CordialLabeling.IsKCordialLabeling` under pullback. -/
theorem Iso.isKCordialLabeling_comp_iff [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) (f : W → ZMod k) :
    IsKCordialLabeling G k (f ∘ e) ↔ IsKCordialLabeling H k f :=
  Iso.isACordialLabeling_comp_iff e f

/-- Graph isomorphisms preserve and reflect `PaperLib.SimpleGraph.CordialLabeling.IsKCordial`. -/
theorem Iso.isKCordial_iff [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) : IsKCordial G k ↔ IsKCordial H k := Iso.isACordial_iff e (ZMod k)

/-- Graph isomorphisms preserve and reflect
`PaperLib.SimpleGraph.CordialLabeling.IsCordialLabeling` under pullback. -/
theorem Iso.isCordialLabeling_comp_iff [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (f : W → ZMod 2) :
    IsCordialLabeling G (f ∘ e) ↔ IsCordialLabeling H f :=
  Iso.isACordialLabeling_comp_iff e f

/-- Graph isomorphisms preserve and reflect `PaperLib.SimpleGraph.CordialLabeling.IsCordial`. -/
theorem Iso.isCordial_iff [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsCordial G ↔ IsCordial H := Iso.isKCordial_iff e 2

/-! ### 3. Cahit's Bipartition and Cut-Discrepancy Characterization -/

/-- For `f : V → ZMod 2`, the number of `1`-labeled edges equals `edgeBoundaryCard G {f = 1}`. -/
theorem edgeCount_one_inducedSumEdgeLabeling_zmod_two [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : V → ZMod 2) :
    (inducedSumEdgeLabeling G f).edgeCount 1 =
      edgeBoundaryCard G (Finset.univ.filter fun v ↦ f v = 1) := by
  classical
  rw [EdgeLabeling.edgeCount_def, edgeBoundaryCard_eq_card_edgeBoundaryFinset]
  congr 1; ext e; induction e using Sym2.ind with | _ u v =>
  rw [mem_edgeFinset, mem_edgeSet, labelGraph_inducedSumEdgeLabeling_adj, mk_mem_edgeBoundaryFinset]
  simp only [zmod_two_add_eq_one_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  have hu : ¬f u = 1 ↔ f u = 0 := by rcases zmod_two_eq_zero_or_one (f u) with h | h <;> simp [h]
  have hv : ¬f v = 1 ↔ f v = 0 := by rcases zmod_two_eq_zero_or_one (f v) with h | h <;> simp [h]
  rw [hu, hv]

/-- For `f : V → ZMod 2`, `signedEdgeBoundaryDiscrepancy G {f = 1}` equals `e_f(1) - e_f(0)`. -/
theorem signedEdgeBoundaryDiscrepancy_filter_eq_one [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : V → ZMod 2) :
    signedEdgeBoundaryDiscrepancy G (Finset.univ.filter fun v ↦ f v = 1) =
      ((inducedSumEdgeLabeling G f).edgeCount 1 : ℤ) -
        (inducedSumEdgeLabeling G f).edgeCount 0 := by
  have hsum := (inducedSumEdgeLabeling G f).edgeCount_zero_add_one
  rw [signedEdgeBoundaryDiscrepancy_eq_sub_card_edgeFinset G,
    ← edgeCount_one_inducedSumEdgeLabeling_zmod_two G f, ← hsum]; push_cast; ring

/-- Cut-discrepancy characterization of a binary cordial labeling `f : V → ZMod 2`. -/
theorem isCordialLabeling_iff_edgeBoundaryDiscrepancy_le_one [Fintype V] {G : SimpleGraph V}
    {f : V → ZMod 2} :
    IsCordialLabeling G f ↔
      IsVertexCordialBalanced f ∧
        edgeBoundaryDiscrepancy G (Finset.univ.filter fun v ↦ f v = 1) ≤ 1 := by
  classical
  rw [isCordialLabeling_iff_isEdgeFriendly, EdgeLabeling.isEdgeFriendly_iff,
    edgeBoundaryDiscrepancy_def, signedEdgeBoundaryDiscrepancy_filter_eq_one G f]
  exact and_congr_right fun _ ↦ by omega

/-- Cahit's bipartition characterization of cordial graphs: `G` is cordial iff `V` admits a
bisection `(A, B)` whose unsigned cut discrepancy is at most `1`. -/
theorem isCordial_iff_exists_isBisection_edgeBoundaryDiscrepancy_le_one [Fintype V]
    {G : SimpleGraph V} :
    IsCordial G ↔ ∃ A B : Finset V, IsBisection A B ∧ edgeBoundaryDiscrepancy G A ≤ 1 := by
  classical
  rw [isCordial_iff_exists]; constructor
  · rintro ⟨f, hf⟩
    rw [isCordialLabeling_iff_edgeBoundaryDiscrepancy_le_one,
      isVertexCordialBalanced_iff_card_filter] at hf
    refine ⟨Finset.univ.filter fun v ↦ f v = 1, Finset.univ.filter fun v ↦ f v = 0, ?_, hf.2⟩
    rw [isBisection_iff]
    refine ⟨Finset.disjoint_left.mpr fun v h1 h0 ↦ ?_, fun v ↦ ?_, hf.1 1 0, hf.1 0 1⟩
    · rw [Finset.mem_filter] at h1 h0; exact absurd (h1.2.symm.trans h0.2) (by decide)
    · rcases zmod_two_eq_zero_or_one (f v) with h | h
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
  · rintro ⟨A, B, hbis, hdis⟩
    let f : V → ZMod 2 := fun v ↦ if v ∈ A then 1 else 0
    have hA : (Finset.univ.filter fun v ↦ f v = 1) = A := by ext v; simp [f]
    have hB : (Finset.univ.filter fun v ↦ f v = 0) = B := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, ite_eq_right_iff,
        one_ne_zero, imp_false]
      exact ⟨fun hvA ↦ (hbis.2.1 v).resolve_left hvA,
        fun hvB hvA ↦ Finset.disjoint_left.mp hbis.1 hvA hvB⟩
    refine ⟨f, ?_⟩
    rw [isCordialLabeling_iff_edgeBoundaryDiscrepancy_le_one,
      isVertexCordialBalanced_iff_card_filter, hA]
    refine ⟨fun a b ↦ ?_, hdis⟩
    rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
      rcases zmod_two_eq_zero_or_one b with rfl | rfl
    · omega
    · rw [hB, hA]; exact hbis.2.2.2
    · rw [hA, hB]; exact hbis.2.2.1
    · omega

/-- Floor/ceiling subset characterization of cordial graphs: `G` is cordial iff there exists
`S : Finset V` with `#S ∈ {⌊|V|/2⌋, ⌈|V|/2⌉}` and
`edgeBoundaryCard G S ∈ {⌊|E(G)|/2⌋, ⌈|E(G)|/2⌉}`. -/
theorem isCordial_iff_exists_card_and_edgeBoundaryCard_mem [Fintype V] {G : SimpleGraph V} :
    IsCordial G ↔
      ∃ S : Finset V,
        (#S = Fintype.card V / 2 ∨ #S = (Fintype.card V + 1) / 2) ∧
          (edgeBoundaryCard G S = G.edgeSet.ncard / 2 ∨
            edgeBoundaryCard G S = (G.edgeSet.ncard + 1) / 2) := by
  classical
  rw [isCordial_iff_exists_isBisection_edgeBoundaryDiscrepancy_le_one]; constructor
  · rintro ⟨A, B, hbis, hdis⟩
    have hsum := hbis.card_add_card; obtain ⟨_, _, hAB, hBA⟩ := isBisection_iff.mp hbis
    rw [edgeBoundaryDiscrepancy_def, signedEdgeBoundaryDiscrepancy_def] at hdis
    exact ⟨A, by omega, by omega⟩
  · rintro ⟨S, hS, hcut⟩; refine ⟨S, Sᶜ, ?_, ?_⟩
    · rw [isBisection_iff]
      have hcompl : #Sᶜ = Fintype.card V - #S := Finset.card_compl S
      have hle : #S ≤ Fintype.card V := Finset.card_le_univ S
      refine ⟨disjoint_compl_right, fun v ↦ ?_, by omega, by omega⟩
      exact if hv : v ∈ S then Or.inl hv else Or.inr (Finset.mem_compl.mpr hv)
    · rw [edgeBoundaryDiscrepancy_def, signedEdgeBoundaryDiscrepancy_def]; omega

/-! ### 4. Hovey's $3$-Cordial Conjecture -/

/-- Hovey's $3$-cordial conjecture (1991): every finite simple graph on `Fin n` is $3$-cordial. -/
@[expose] def HoveyThreeCordialConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsKCordial G 3

/-- Definitional expansion of `PaperLib.SimpleGraph.CordialLabeling.HoveyThreeCordialConjecture`.
-/
theorem hoveyThreeCordialConjecture_def :
    HoveyThreeCordialConjecture = ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsKCordial G 3 := rfl

/-- Universe-polymorphic equivalence between
`PaperLib.SimpleGraph.CordialLabeling.HoveyThreeCordialConjecture` on `Fin n` and $3$-cordiality of
all finite simple graphs over `V : Type u`. -/
theorem hoveyThreeCordialConjecture_iff_forall.{u} :
    HoveyThreeCordialConjecture ↔
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), IsKCordial G 3 := by
  constructor
  · intro h V _ G
    let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
    let iso : G.comap e ≃g G := { toEquiv := e, map_rel_iff' := Iff.rfl }
    exact (Iso.isKCordial_iff iso 3).mp (h (Fintype.card V) (G.comap e))
  · intro h n G
    let iso : G.comap (ULift.down : ULift.{u} (Fin n) → Fin n) ≃g G :=
      { toEquiv := Equiv.ulift, map_rel_iff' := Iff.rfl }
    exact (Iso.isKCordial_iff iso 3).mp (h (G.comap ULift.down))

end CordialDefinitions

/-! ### 5. Unconditional Cordiality of Path Graphs and Separation on $K_4$ -/

section PathAndCompleteWitnesses

private lemma card_filter_natCast_zmod_eq (m k : ℕ) [NeZero k] (c : ZMod k) :
    #(Finset.univ.filter fun i : Fin m ↦ (i.val : ZMod k) = c) =
      if c.val < m % k then m / k + 1 else m / k := by
  have hk_pos : 0 < k := NeZero.pos k
  have hc_lt : c.val < k := ZMod.val_lt c
  have hm_div : k * (m / k) + m % k = m := Nat.div_add_mod m k
  symm; rw [← Fintype.card_fin (if c.val < m % k then m / k + 1 else m / k), ← Finset.card_univ]
  refine Finset.card_bij (fun j _ ↦ ⟨k * j.val + c.val, by
      have hj := j.isLt; split_ifs at hj with hlt
      · have hmul := Nat.mul_le_mul_left k (by omega : j.val ≤ m / k); omega
      · have hmul := Nat.mul_le_mul_left k (by omega : j.val + 1 ≤ m / k)
        rw [Nat.mul_add, Nat.mul_one] at hmul; omega⟩) ?_ ?_ ?_
  · intro j _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.cast_add, Nat.cast_mul,
      ZMod.natCast_self, zero_mul, zero_add, ZMod.natCast_zmod_val]
  · intro j₁ _ j₂ _ heq
    have hval : k * j₁.val + c.val = k * j₂.val + c.val := congrArg Fin.val heq
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hk_pos (Nat.add_right_cancel hval))
  · intro i hi; rw [Finset.mem_filter] at hi
    have hrem : i.val % k = c.val := by rw [← ZMod.val_natCast, hi.2]
    have hi_eq : k * (i.val / k) + c.val = i.val := by rw [← hrem, Nat.div_add_mod]
    have hmod_lt : m % k < k := Nat.mod_lt m hk_pos
    have hi_lt : i.val / k < if c.val < m % k then m / k + 1 else m / k := by
      have hi2 : i.val < m := i.isLt; split_ifs with hlt
      · by_contra hge; have hmul := Nat.mul_le_mul_left k (by omega : m / k + 1 ≤ i.val / k)
        rw [Nat.mul_add, Nat.mul_one] at hmul; omega
      · by_contra hge; have hmul := Nat.mul_le_mul_left k (by omega : m / k ≤ i.val / k); omega
    exact ⟨⟨i.val / k, hi_lt⟩, Finset.mem_univ _, Fin.ext hi_eq⟩

private lemma card_filter_equiv_natCast_zmod_le (m k : ℕ) [NeZero k] (π : ZMod k ≃ ZMod k)
    (a b : ZMod k) :
    #(Finset.univ.filter fun i : Fin m ↦ π (i.val : ZMod k) = a) ≤
      #(Finset.univ.filter fun i : Fin m ↦ π (i.val : ZMod k) = b) + 1 := by
  have hrew : ∀ d : ZMod k,
      (Finset.univ.filter fun i : Fin m ↦ π (i.val : ZMod k) = d) =
        Finset.univ.filter fun i : Fin m ↦ (i.val : ZMod k) = π.symm d := fun d ↦ by
    ext i; simp [π.eq_symm_apply]
  rw [hrew a, hrew b, card_filter_natCast_zmod_eq, card_filter_natCast_zmod_eq]; split_ifs <;> omega

private lemma edgeCount_inducedSumEdgeLabeling_pathGraph {A : Type*} [AddCommMonoid A]
    [DecidableEq A] (n : ℕ) (f : Fin n → A) (a : A) :
    (inducedSumEdgeLabeling (pathGraph n) f).edgeCount a =
      #(Finset.univ.filter fun i : Fin (n - 1) ↦
        f ⟨i.val, by omega⟩ + f ⟨i.val + 1, by omega⟩ = a) := by
  rw [EdgeLabeling.edgeCount_def]; symm
  refine Finset.card_bij (fun i _ ↦ s(⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩)) ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_filter] at hi
    rw [mem_edgeFinset, mem_edgeSet, labelGraph_inducedSumEdgeLabeling_adj]
    exact ⟨pathGraph_adj.mpr (Or.inl rfl), hi.2⟩
  · intro i₁ _ i₂ _ heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.ext (Fin.mk.inj h1)
    · have := Fin.mk.inj h1; have := Fin.mk.inj h2; omega
  · intro e he; induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeFinset, mem_edgeSet, labelGraph_inducedSumEdgeLabeling_adj] at he
    obtain ⟨hadj, hsum⟩ := he
    rcases pathGraph_adj.mp hadj with huv | hvu
    · have hv_eq : (⟨u.val + 1, by omega⟩ : Fin n) = v := Fin.ext huv
      refine ⟨⟨u.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [hv_eq]; exact hsum
      · rw [hv_eq]
    · have hu_eq : (⟨v.val + 1, by omega⟩ : Fin n) = u := Fin.ext hvu
      refine ⟨⟨v.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [hu_eq, add_comm]; exact hsum
      · rw [hu_eq, Sym2.eq_swap]

/-- Explicit period-$4$ cordial vertex labeling `i ↦ (((i + 1) / 2 : ℕ) : ZMod 2)` of `pathGraph n`.
-/
@[expose] def pathGraphCordialLabeling (n : ℕ) (i : Fin n) : ZMod 2 :=
  (((i.val + 1) / 2 : ℕ) : ZMod 2)

private lemma natCast_div_two_succ_zmod_two (m : ℕ) :
    ((((m + 1) / 2 : ℕ) : ZMod 2) = 0 ↔ (m : ZMod 4) = 0 ∨ (m : ZMod 4) = 3) ∧
      ((((m + 1) / 2 : ℕ) : ZMod 2) = 1 ↔ (m : ZMod 4) = 1 ∨ (m : ZMod 4) = 2) := by
  rw [← Nat.div_add_mod m 4]
  have hr : m % 4 < 4 := Nat.mod_lt m (by decide)
  have hdiv : (4 * (m / 4) + m % 4 + 1) / 2 = 2 * (m / 4) + (m % 4 + 1) / 2 := by omega
  rw [hdiv]; push_cast
  rw [show (2 : ZMod 2) = 0 by decide, zero_mul, zero_add,
    show (4 : ZMod 4) = 0 by decide, zero_mul, zero_add]
  have hcases : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases hcases with h | h | h | h <;> rw [h] <;> decide

/-- `PaperLib.SimpleGraph.CordialLabeling.pathGraphCordialLabeling n` is a cordial labeling of
`pathGraph n` for every `n`. -/
theorem isCordialLabeling_pathGraphCordialLabeling (n : ℕ) :
    IsCordialLabeling (pathGraph n) (pathGraphCordialLabeling n) := by
  rw [isCordialLabeling_def, isKCordialLabeling_def, isACordialLabeling_iff_edgeCount]
  constructor
  · rw [isVertexCordialBalanced_iff_card_filter]
    have h0 : (Finset.univ.filter fun i : Fin n ↦ pathGraphCordialLabeling n i = 0) =
        (Finset.univ.filter fun i : Fin n ↦ (i.val : ZMod 4) = 0) ∪
          (Finset.univ.filter fun i : Fin n ↦ (i.val : ZMod 4) = 3) := by
      ext i; rw [Finset.mem_filter, Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      simpa [pathGraphCordialLabeling] using (natCast_div_two_succ_zmod_two i.val).1
    have h1 : (Finset.univ.filter fun i : Fin n ↦ pathGraphCordialLabeling n i = 1) =
        (Finset.univ.filter fun i : Fin n ↦ (i.val : ZMod 4) = 1) ∪
          (Finset.univ.filter fun i : Fin n ↦ (i.val : ZMod 4) = 2) := by
      ext i; rw [Finset.mem_filter, Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      simpa [pathGraphCordialLabeling] using (natCast_div_two_succ_zmod_two i.val).2
    have hd03 : Disjoint (Finset.univ.filter fun i : Fin n ↦ (i.val : ZMod 4) = 0)
        (Finset.univ.filter fun i : Fin n ↦ (i.val : ZMod 4) = 3) :=
      Finset.disjoint_left.mpr fun i hi0 hi3 ↦
        absurd ((Finset.mem_filter.mp hi0).2.symm.trans (Finset.mem_filter.mp hi3).2) (by decide)
    have hd12 : Disjoint (Finset.univ.filter fun i : Fin n ↦ (i.val : ZMod 4) = 1)
        (Finset.univ.filter fun i : Fin n ↦ (i.val : ZMod 4) = 2) :=
      Finset.disjoint_left.mpr fun i hi1 hi2 ↦
        absurd ((Finset.mem_filter.mp hi1).2.symm.trans (Finset.mem_filter.mp hi2).2) (by decide)
    have hc0 : #(Finset.univ.filter fun i : Fin n ↦ pathGraphCordialLabeling n i = 0) =
        (if 0 < n % 4 then n / 4 + 1 else n / 4) + (if 3 < n % 4 then n / 4 + 1 else n / 4) := by
      rw [h0, Finset.card_union_of_disjoint hd03, card_filter_natCast_zmod_eq,
        card_filter_natCast_zmod_eq]; rfl
    have hc1 : #(Finset.univ.filter fun i : Fin n ↦ pathGraphCordialLabeling n i = 1) =
        (if 1 < n % 4 then n / 4 + 1 else n / 4) + (if 2 < n % 4 then n / 4 + 1 else n / 4) := by
      rw [h1, Finset.card_union_of_disjoint hd12, card_filter_natCast_zmod_eq,
        card_filter_natCast_zmod_eq]; rfl
    intro a b
    rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
      rcases zmod_two_eq_zero_or_one b with rfl | rfl
    · omega
    · rw [hc0, hc1]; split_ifs <;> omega
    · rw [hc1, hc0]; split_ifs <;> omega
    · omega
  · intro a b
    rw [edgeCount_inducedSumEdgeLabeling_pathGraph, edgeCount_inducedSumEdgeLabeling_pathGraph]
    have hstep : ∀ d : ZMod 2,
        (Finset.univ.filter fun i : Fin (n - 1) ↦
          pathGraphCordialLabeling n ⟨i.val, by omega⟩ +
            pathGraphCordialLabeling n ⟨i.val + 1, by omega⟩ = d) =
          Finset.univ.filter fun i : Fin (n - 1) ↦
            Equiv.addRight (1 : ZMod 2) (i.val : ZMod 2) = d := fun d ↦ by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, pathGraphCordialLabeling,
        ← Nat.cast_add]
      rw [show (i.val + 1) / 2 + (i.val + 1 + 1) / 2 =
          i.val + 1 by omega, Nat.cast_add, Nat.cast_one]
      rfl
    rw [hstep a, hstep b]
    exact card_filter_equiv_natCast_zmod_le (n - 1) 2 (Equiv.addRight 1) a b

/-- Every finite path graph `pathGraph n` (`n : ℕ`) is cordial (`2`-cordial). -/
theorem isCordial_pathGraph (n : ℕ) : IsCordial (pathGraph n) :=
  ⟨pathGraphCordialLabeling n, isCordialLabeling_pathGraphCordialLabeling n⟩

/-- Explicit period-$3$ vertex labeling `i ↦ (i : ZMod 3)` of `pathGraph n`. -/
@[expose] def pathGraphThreeCordialLabeling (n : ℕ) (i : Fin n) : ZMod 3 := (i.val : ZMod 3)

/-- `PaperLib.SimpleGraph.CordialLabeling.pathGraphThreeCordialLabeling n` is a $3$-cordial labeling
of `pathGraph n` for every `n`. -/
theorem isKCordialLabeling_three_pathGraphThreeCordialLabeling (n : ℕ) :
    IsKCordialLabeling (pathGraph n) 3 (pathGraphThreeCordialLabeling n) := by
  rw [isKCordialLabeling_def, isACordialLabeling_iff_edgeCount]; constructor
  · rw [isVertexCordialBalanced_iff_card_filter]; intro a b
    have hrew : ∀ d : ZMod 3,
        (Finset.univ.filter fun v : Fin n ↦ pathGraphThreeCordialLabeling n v = d) =
          Finset.univ.filter fun v : Fin n ↦ Equiv.refl (ZMod 3) (v.val : ZMod 3) = d :=
      fun d ↦ by ext v; rfl
    rw [hrew a, hrew b]
    exact card_filter_equiv_natCast_zmod_le n 3 (Equiv.refl (ZMod 3)) a b
  · let π : ZMod 3 ≃ ZMod 3 :=
      { toFun := fun x ↦ 2 * x + 1, invFun := fun y ↦ 2 * (y - 1)
        left_inv := fun x ↦ by fin_cases x <;> rfl
        right_inv := fun y ↦ by fin_cases y <;> rfl }
    intro a b
    rw [edgeCount_inducedSumEdgeLabeling_pathGraph, edgeCount_inducedSumEdgeLabeling_pathGraph]
    have hstep : ∀ d : ZMod 3,
        (Finset.univ.filter fun i : Fin (n - 1) ↦
          pathGraphThreeCordialLabeling n ⟨i.val, by omega⟩ +
            pathGraphThreeCordialLabeling n ⟨i.val + 1, by omega⟩ = d) =
          Finset.univ.filter fun i : Fin (n - 1) ↦ π (i.val : ZMod 3) = d := fun d ↦ by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        pathGraphThreeCordialLabeling, π, Equiv.coe_fn_mk, Nat.cast_add, Nat.cast_one]
      constructor <;> (intro h; rw [← h]; ring)
    rw [hstep a, hstep b]
    exact card_filter_equiv_natCast_zmod_le (n - 1) 3 π a b

/-- Every finite path graph `pathGraph n` (`n : ℕ`) is $3$-cordial. -/
theorem isKCordial_three_pathGraph (n : ℕ) : IsKCordial (pathGraph n) 3 :=
  ⟨pathGraphThreeCordialLabeling n, isKCordialLabeling_three_pathGraphThreeCordialLabeling n⟩

/-- The complete graph $K_4$ (`⊤ : SimpleGraph (Fin 4)`) is not cordial (`2`-cordial). -/
theorem not_isCordial_top_fin_four : ¬ IsCordial (⊤ : SimpleGraph (Fin 4)) := by
  intro h
  obtain ⟨A, B, hbis, hdis⟩ :=
    isCordial_iff_exists_isBisection_edgeBoundaryDiscrepancy_le_one.mp h
  have hsum : #A + #B = 4 := by simpa using hbis.card_add_card
  obtain ⟨_, _, hAB, hBA⟩ := isBisection_iff.mp hbis
  have hA2 : #A = 2 := by omega
  have hcut : edgeBoundaryCard (⊤ : SimpleGraph (Fin 4)) A = 4 := by
    rw [edgeBoundaryCard_top, Fintype.card_fin, hA2]
  have hedge : (⊤ : SimpleGraph (Fin 4)).edgeSet.ncard = 6 := by
    rw [ncard_edgeSet_eq_card_edgeFinset]; decide
  rw [edgeBoundaryDiscrepancy_def, signedEdgeBoundaryDiscrepancy_def, hcut, hedge] at hdis; omega

/-- Explicit $3$-cordial vertex labeling `![0, 0, 1, 2]` of $K_4$ (`⊤ : SimpleGraph (Fin 4)`). -/
@[expose] def topFinFourThreeCordialLabeling : Fin 4 → ZMod 3 := ![0, 0, 1, 2]

/-- `PaperLib.SimpleGraph.CordialLabeling.topFinFourThreeCordialLabeling` is a $3$-cordial labeling
of $K_4$. -/
theorem isKCordialLabeling_three_topFinFourThreeCordialLabeling :
    IsKCordialLabeling (⊤ : SimpleGraph (Fin 4)) 3 topFinFourThreeCordialLabeling := by
  rw [isKCordialLabeling_def, isACordialLabeling_iff_edgeCount,
    isVertexCordialBalanced_iff_card_filter]; decide

/-- The complete graph $K_4$ (`⊤ : SimpleGraph (Fin 4)`) is $3$-cordial. -/
theorem isKCordial_three_top_fin_four : IsKCordial (⊤ : SimpleGraph (Fin 4)) 3 :=
  ⟨topFinFourThreeCordialLabeling, isKCordialLabeling_three_topFinFourThreeCordialLabeling⟩

/-- `[Nontrivial]` separation witness: there exists a $3$-cordial graph on `Fin 4` that is not
cordial (`2`-cordial). -/
theorem exists_isKCordial_three_and_not_isCordial :
    ∃ G : SimpleGraph (Fin 4), IsKCordial G 3 ∧ ¬ IsCordial G :=
  ⟨⊤, isKCordial_three_top_fin_four, not_isCordial_top_fin_four⟩

end PathAndCompleteWitnesses

end PaperLib.SimpleGraph.CordialLabeling
