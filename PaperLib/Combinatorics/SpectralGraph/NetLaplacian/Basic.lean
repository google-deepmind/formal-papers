/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Signed Simple Graphs: Structure, Signs, Subgraphs, Degrees, and Isomorphisms

Foundational theory for signed simple graphs on a vertex type `V`:

1. **Core structure, signs, and subgraphs**: `SignedSimpleGraph V` packages edge-disjoint simple
   graphs `pos` and `neg` on `V`, with `SignedSimpleGraph.toSimpleGraph`,
   `SignedSimpleGraph.edgeSign`, `SignedSimpleGraph.adjSign`, `SignedSimpleGraph.ofSign`,
   `SignedSimpleGraph.allPos`, `SignedSimpleGraph.allNeg`, `Neg (SignedSimpleGraph V)`,
   `PartialOrder (SignedSimpleGraph V)`, `SignedSimpleGraph.restrictGraph`,
   `SignedSimpleGraph.deleteEdges`, and `SignedSimpleGraph.induce`.
2. **Degrees and edge-set sign counts**: `SignedSimpleGraph.posDegree`,
   `SignedSimpleGraph.negDegree`, `SignedSimpleGraph.netDegree`, `SignedSimpleGraph.posEdgeCount`,
   `SignedSimpleGraph.negEdgeCount`, and `SignedSimpleGraph.edgeSetSign`.
3. **Signed graph isomorphisms (`SignedSimpleGraph.Iso`)**: Sign-preserving bijections `Γ₁ ≃ₛ Γ₂`
   inducing `SimpleGraph.Iso` and preserving signs and degrees.

## Main declarations

- `SignedSimpleGraph`, `SignedSimpleGraph.toSimpleGraph`, `SignedSimpleGraph.edgeSign`,
  `SignedSimpleGraph.adjSign`, `SignedSimpleGraph.ofSign`, `SignedSimpleGraph.allPos`,
  `SignedSimpleGraph.allNeg`, `SignedSimpleGraph.restrictGraph`, `SignedSimpleGraph.deleteEdges`,
  `SignedSimpleGraph.induce`
- `SignedSimpleGraph.posDegree`, `SignedSimpleGraph.negDegree`, `SignedSimpleGraph.netDegree`,
  `SignedSimpleGraph.posEdgeCount`, `SignedSimpleGraph.negEdgeCount`,
  `SignedSimpleGraph.edgeSetSign`
- `SignedSimpleGraph.Iso`, `SignedSimpleGraph.Iso.toSimpleGraphIso`,
  `SignedSimpleGraph.Iso.neg`, `SignedSimpleGraph.Iso.edgeSign_map`,
  `SignedSimpleGraph.Iso.netDegree_map`

## References

* Zhuang Xiong, *The nullity of the net Laplacian matrix of a signed graph*, arXiv:2310.12784
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-- A signed simple graph on vertex type `V`, represented as two edge-disjoint simple graphs
`pos` (positive edges) and `neg` (negative edges). -/
@[ext]
structure SignedSimpleGraph (V : Type*) where
  /-- The simple graph of positive edges. -/
  pos : SimpleGraph V
  /-- The simple graph of negative edges. -/
  neg : SimpleGraph V
  /-- Positive and negative edge sets are disjoint. -/
  disjoint : Disjoint pos neg

namespace SignedSimpleGraph

/-! ### 1. Underlying Simple Graph, Signs, Sign Constructors, and Subgraphs -/

section Core

variable {V : Type*} (Γ : SignedSimpleGraph V) {u v : V} {e : Sym2 V}

/-- The underlying unsigned simple graph of `Γ`, given by `Γ.pos ⊔ Γ.neg`. -/
def toSimpleGraph : SimpleGraph V := Γ.pos ⊔ Γ.neg

theorem toSimpleGraph_def : Γ.toSimpleGraph = Γ.pos ⊔ Γ.neg := rfl

@[simp, grind =] theorem toSimpleGraph_adj (u v : V) :
    Γ.toSimpleGraph.Adj u v ↔ Γ.pos.Adj u v ∨ Γ.neg.Adj u v := Iff.rfl

theorem pos_le_toSimpleGraph : Γ.pos ≤ Γ.toSimpleGraph := le_sup_left

theorem neg_le_toSimpleGraph : Γ.neg ≤ Γ.toSimpleGraph := le_sup_right

@[simp] theorem edgeSet_toSimpleGraph :
    Γ.toSimpleGraph.edgeSet = Γ.pos.edgeSet ∪ Γ.neg.edgeSet := SimpleGraph.edgeSet_sup Γ.pos Γ.neg

/-- Positive and negative edge sets of `Γ` are disjoint. -/
theorem disjoint_edgeSet : Disjoint Γ.pos.edgeSet Γ.neg.edgeSet :=
  SimpleGraph.disjoint_edgeSet.mpr Γ.disjoint

/-- Decidable adjacency on `Γ.toSimpleGraph` from decidable positive and negative adjacency. -/
instance instDecidableRelToSimpleGraphAdj
    [DecidableRel Γ.pos.Adj] [DecidableRel Γ.neg.Adj] : DecidableRel Γ.toSimpleGraph.Adj :=
  inferInstanceAs <| DecidableRel (Γ.pos ⊔ Γ.neg).Adj

/-- The sign of `e : Sym2 V` in `Γ`: `1` on positive edges, `-1` on negative edges, `0` off-edge.
-/
noncomputable def edgeSign (e : Sym2 V) : ℤ := by
  classical exact if e ∈ Γ.pos.edgeSet then 1 else if e ∈ Γ.neg.edgeSet then -1 else 0

theorem edgeSign_def (e : Sym2 V) :
    Γ.edgeSign e = by classical exact
      if e ∈ Γ.pos.edgeSet then 1 else if e ∈ Γ.neg.edgeSet then -1 else 0 := rfl

/-- The signed adjacency entry `Γ.edgeSign s(u, v)` between vertices `u` and `v`. -/
noncomputable def adjSign (u v : V) : ℤ := Γ.edgeSign s(u, v)

theorem adjSign_def (u v : V) : Γ.adjSign u v = Γ.edgeSign s(u, v) := rfl

theorem adjSign_symm (u v : V) : Γ.adjSign u v = Γ.adjSign v u := by
  simp [adjSign_def, Sym2.eq_swap]

@[simp] theorem adjSign_self (v : V) : Γ.adjSign v v = 0 := by
  classical simp [adjSign_def, edgeSign_def]

variable {Γ}

/-- `Γ.edgeSign e = 1` if and only if `e` is a positive edge of `Γ`. -/
theorem edgeSign_eq_one_iff : Γ.edgeSign e = 1 ↔ e ∈ Γ.pos.edgeSet := by
  classical rw [edgeSign_def]; split_ifs with hp hn <;> simp_all

/-- `Γ.edgeSign e = -1` if and only if `e` is a negative edge of `Γ`. -/
theorem edgeSign_eq_neg_one_iff : Γ.edgeSign e = -1 ↔ e ∈ Γ.neg.edgeSet := by
  classical
  rw [edgeSign_def]
  split_ifs with hp hn
  · exact iff_of_false (by decide) fun hn' ↦ Set.disjoint_left.mp Γ.disjoint_edgeSet hp hn'
  · simp [hn]
  · simp [hn]

/-- `Γ.edgeSign e = 0` if and only if `e` is not an edge of `Γ.toSimpleGraph`. -/
theorem edgeSign_eq_zero_iff : Γ.edgeSign e = 0 ↔ e ∉ Γ.toSimpleGraph.edgeSet := by
  classical
  rw [edgeSign_def, edgeSet_toSimpleGraph, Set.mem_union, not_or]
  split_ifs with hp hn <;> simp_all

/-- Every edge of `Γ.toSimpleGraph` has sign `1` or `-1`. -/
theorem edgeSign_mem_edgeSet (he : e ∈ Γ.toSimpleGraph.edgeSet) :
    Γ.edgeSign e = 1 ∨ Γ.edgeSign e = -1 := by
  rw [edgeSet_toSimpleGraph, Set.mem_union] at he
  exact he.elim (fun hp ↦ Or.inl (edgeSign_eq_one_iff.mpr hp))
    (fun hn ↦ Or.inr (edgeSign_eq_neg_one_iff.mpr hn))

/-- Every edge of `Γ.toSimpleGraph` has squared sign `1`. -/
theorem edgeSign_sq_eq_one (he : e ∈ Γ.toSimpleGraph.edgeSet) : Γ.edgeSign e ^ 2 = 1 := by
  rcases edgeSign_mem_edgeSet he with h | h <;> simp [h]

theorem edgeSign_ne_zero_iff : Γ.edgeSign e ≠ 0 ↔ e ∈ Γ.toSimpleGraph.edgeSet :=
  edgeSign_eq_zero_iff.not.trans not_not

theorem adjSign_ne_zero_iff : Γ.adjSign u v ≠ 0 ↔ Γ.toSimpleGraph.Adj u v := by
  simpa [adjSign_def] using edgeSign_ne_zero_iff (Γ := Γ) (e := s(u, v))

theorem adjSign_eq_one_iff : Γ.adjSign u v = 1 ↔ Γ.pos.Adj u v := edgeSign_eq_one_iff

theorem adjSign_eq_neg_one_iff : Γ.adjSign u v = -1 ↔ Γ.neg.Adj u v := edgeSign_eq_neg_one_iff

theorem adjSign_eq_zero_iff : Γ.adjSign u v = 0 ↔ ¬Γ.toSimpleGraph.Adj u v := edgeSign_eq_zero_iff

end Core

section Constructors

variable {V : Type*}

/-- Construct a signed graph from `G : SimpleGraph V` and `σ : Sym2 V → ℤ`, keeping edges with
`σ e = 1` positive and edges with `σ e = -1` negative. -/
def ofSign (G : SimpleGraph V) (σ : Sym2 V → ℤ) : SignedSimpleGraph V where
  pos :=
    { Adj u v := G.Adj u v ∧ σ s(u, v) = 1
      symm.symm _ _ h := ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩
      loopless.irrefl _ h := G.irrefl h.1 }
  neg :=
    { Adj u v := G.Adj u v ∧ σ s(u, v) = -1
      symm.symm _ _ h := ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩
      loopless.irrefl _ h := G.irrefl h.1 }
  disjoint := SimpleGraph.disjoint_left.mpr fun _ _ hp hn ↦ by
    have hcontra : (1 : ℤ) = -1 := hp.2.symm.trans hn.2; omega

@[simp, grind =] theorem ofSign_pos_adj (G : SimpleGraph V) (σ : Sym2 V → ℤ) (u v : V) :
    (ofSign G σ).pos.Adj u v ↔ G.Adj u v ∧ σ s(u, v) = 1 := Iff.rfl

@[simp, grind =] theorem ofSign_neg_adj (G : SimpleGraph V) (σ : Sym2 V → ℤ) (u v : V) :
    (ofSign G σ).neg.Adj u v ↔ G.Adj u v ∧ σ s(u, v) = -1 := Iff.rfl

/-- If `σ` takes values in `{1, -1}` on every edge of `G`, then `(ofSign G σ).toSimpleGraph = G`. -/
theorem ofSign_toSimpleGraph_of_mem {G : SimpleGraph V} {σ : Sym2 V → ℤ}
    (hσ : ∀ e ∈ G.edgeSet, σ e = 1 ∨ σ e = -1) : (ofSign G σ).toSimpleGraph = G := by
  ext u v; simp only [toSimpleGraph_adj, ofSign_pos_adj, ofSign_neg_adj]
  refine ⟨fun h ↦ h.elim And.left And.left, fun huv ↦ ?_⟩
  rcases hσ s(u, v) huv with h1 | hm1
  · exact Or.inl ⟨huv, h1⟩
  · exact Or.inr ⟨huv, hm1⟩

/-- If `e ∈ G.edgeSet` and `σ e ∈ {1, -1}`, then `(ofSign G σ).edgeSign e = σ e`. -/
theorem edgeSign_ofSign_of_mem {G : SimpleGraph V} {σ : Sym2 V → ℤ} {e : Sym2 V}
    (he : e ∈ G.edgeSet) (hσ : σ e = 1 ∨ σ e = -1) : (ofSign G σ).edgeSign e = σ e := by
  induction e using Sym2.ind with | _ u v =>
    rcases hσ with h1 | hm1
    · rw [h1, edgeSign_eq_one_iff]; exact ⟨he, h1⟩
    · rw [hm1, edgeSign_eq_neg_one_iff]; exact ⟨he, hm1⟩

/-- The signed graph on `G` with all edges positive. -/
def allPos (G : SimpleGraph V) : SignedSimpleGraph V where
  pos := G; neg := ⊥; disjoint := disjoint_bot_right

/-- The signed graph on `G` with all edges negative. -/
def allNeg (G : SimpleGraph V) : SignedSimpleGraph V where
  pos := ⊥; neg := G; disjoint := disjoint_bot_left

@[simp, grind =] theorem pos_allPos (G : SimpleGraph V) : (allPos G).pos = G := rfl

@[simp, grind =] theorem neg_allPos_field (G : SimpleGraph V) : (allPos G).neg = ⊥ := rfl

@[simp, grind =] theorem pos_allNeg (G : SimpleGraph V) : (allNeg G).pos = ⊥ := rfl

@[simp, grind =] theorem neg_allNeg_field (G : SimpleGraph V) : (allNeg G).neg = G := rfl

@[simp] theorem toSimpleGraph_allPos (G : SimpleGraph V) : (allPos G).toSimpleGraph = G :=
  sup_bot_eq G

@[simp] theorem toSimpleGraph_allNeg (G : SimpleGraph V) : (allNeg G).toSimpleGraph = G :=
  bot_sup_eq G

@[simp] theorem edgeSign_allPos (G : SimpleGraph V) (e : Sym2 V) :
    (allPos G).edgeSign e = by classical exact if e ∈ G.edgeSet then 1 else 0 := by
  classical by_cases h : e ∈ G.edgeSet <;> simp [edgeSign_def, h]

@[simp] theorem edgeSign_allNeg (G : SimpleGraph V) (e : Sym2 V) :
    (allNeg G).edgeSign e = by classical exact if e ∈ G.edgeSet then -1 else 0 := by
  classical by_cases h : e ∈ G.edgeSet <;> simp [edgeSign_def, h]

/-- Sign reversal `-Γ` swaps the positive and negative edge sets of `Γ`. -/
instance : Neg (SignedSimpleGraph V) where
  neg Γ := ⟨Γ.neg, Γ.pos, Γ.disjoint.symm⟩

@[simp, grind =] theorem pos_neg (Γ : SignedSimpleGraph V) : (-Γ).pos = Γ.neg := rfl

@[simp, grind =] theorem neg_neg_field (Γ : SignedSimpleGraph V) : (-Γ).neg = Γ.pos := rfl

@[simp] theorem neg_neg (Γ : SignedSimpleGraph V) : -(-Γ) = Γ := rfl

@[simp] theorem toSimpleGraph_neg (Γ : SignedSimpleGraph V) :
    (-Γ).toSimpleGraph = Γ.toSimpleGraph :=
  sup_comm Γ.neg Γ.pos

/-- Sign reversal negates every edge sign. -/
@[simp]
theorem edgeSign_neg (Γ : SignedSimpleGraph V) (e : Sym2 V) :
    (-Γ).edgeSign e = -Γ.edgeSign e := by
  by_cases hp : e ∈ Γ.pos.edgeSet
  · rw [edgeSign_eq_neg_one_iff.mpr hp, edgeSign_eq_one_iff.mpr hp]
  · by_cases hn : e ∈ Γ.neg.edgeSet
    · rw [edgeSign_eq_one_iff.mpr hn, edgeSign_eq_neg_one_iff.mpr hn, Int.neg_neg]
    · have h0 : e ∉ Γ.toSimpleGraph.edgeSet := by simp [edgeSet_toSimpleGraph, hp, hn]
      have h0' : e ∉ (-Γ).toSimpleGraph.edgeSet := by simpa using h0
      rw [edgeSign_eq_zero_iff.mpr h0', edgeSign_eq_zero_iff.mpr h0, neg_zero]

@[simp] theorem adjSign_neg (Γ : SignedSimpleGraph V) (u v : V) :
    (-Γ).adjSign u v = -Γ.adjSign u v :=
  Γ.edgeSign_neg s(u, v)

theorem neg_allPos (G : SimpleGraph V) : -allPos G = allNeg G := rfl

theorem neg_allNeg (G : SimpleGraph V) : -allNeg G = allPos G := rfl

end Constructors

section Subgraphs

variable {V : Type*}

/-- Spanning subgraph order on signed graphs: `H ≤ Γ` iff `H.pos ≤ Γ.pos` and `H.neg ≤ Γ.neg`. -/
instance : LE (SignedSimpleGraph V) where
  le H Γ := H.pos ≤ Γ.pos ∧ H.neg ≤ Γ.neg

theorem le_iff {H Γ : SignedSimpleGraph V} : H ≤ Γ ↔ H.pos ≤ Γ.pos ∧ H.neg ≤ Γ.neg := Iff.rfl

/-- `SignedSimpleGraph V` forms a partial order under the spanning signed-subgraph relation. -/
instance : PartialOrder (SignedSimpleGraph V) where
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩
  le_antisymm _ _ h₁ h₂ := SignedSimpleGraph.ext (le_antisymm h₁.1 h₂.1) (le_antisymm h₁.2 h₂.2)

@[gcongr] theorem toSimpleGraph_mono {H Γ : SignedSimpleGraph V} (h : H ≤ Γ) :
    H.toSimpleGraph ≤ Γ.toSimpleGraph := sup_le_sup h.1 h.2

/-- A spanning signed subgraph preserves the sign of every edge it contains. -/
theorem edgeSign_eq_of_le {H Γ : SignedSimpleGraph V} (h : H ≤ Γ) {e : Sym2 V}
    (he : e ∈ H.toSimpleGraph.edgeSet) : H.edgeSign e = Γ.edgeSign e := by
  rw [edgeSet_toSimpleGraph, Set.mem_union] at he
  rcases he with hp | hn
  · rw [edgeSign_eq_one_iff.mpr hp, edgeSign_eq_one_iff.mpr (SimpleGraph.edgeSet_mono h.1 hp)]
  · rw [edgeSign_eq_neg_one_iff.mpr hn,
      edgeSign_eq_neg_one_iff.mpr (SimpleGraph.edgeSet_mono h.2 hn)]

/-- Restrict `Γ` to the edges present in an unsigned simple graph `H`, preserving their signs. -/
def restrictGraph (Γ : SignedSimpleGraph V) (H : SimpleGraph V) : SignedSimpleGraph V where
  pos := Γ.pos ⊓ H; neg := Γ.neg ⊓ H; disjoint := Γ.disjoint.mono inf_le_left inf_le_left

theorem restrictGraph_def (Γ : SignedSimpleGraph V) (H : SimpleGraph V) :
    Γ.restrictGraph H = ⟨Γ.pos ⊓ H, Γ.neg ⊓ H, Γ.disjoint.mono inf_le_left inf_le_left⟩ := rfl

@[simp, grind =] theorem pos_restrictGraph (Γ : SignedSimpleGraph V) (H : SimpleGraph V) :
    (Γ.restrictGraph H).pos = Γ.pos ⊓ H := rfl

@[simp, grind =] theorem neg_restrictGraph (Γ : SignedSimpleGraph V) (H : SimpleGraph V) :
    (Γ.restrictGraph H).neg = Γ.neg ⊓ H := rfl

theorem restrictGraph_le (Γ : SignedSimpleGraph V) (H : SimpleGraph V) : Γ.restrictGraph H ≤ Γ :=
  ⟨inf_le_left, inf_le_left⟩

/-- Restricting `Γ` to a subgraph `H ≤ Γ.toSimpleGraph` recovers `H` as underlying graph. -/
theorem toSimpleGraph_restrictGraph_of_le {Γ : SignedSimpleGraph V} {H : SimpleGraph V}
    (h : H ≤ Γ.toSimpleGraph) : (Γ.restrictGraph H).toSimpleGraph = H := by
  rw [toSimpleGraph_def, pos_restrictGraph, neg_restrictGraph, ← inf_sup_right]
  exact inf_eq_right.mpr h

/-- Restricting `Γ` to its own underlying simple graph recovers `Γ`. -/
theorem restrictGraph_toSimpleGraph (Γ : SignedSimpleGraph V) :
    Γ.restrictGraph Γ.toSimpleGraph = Γ :=
  SignedSimpleGraph.ext (inf_eq_left.mpr Γ.pos_le_toSimpleGraph)
    (inf_eq_left.mpr Γ.neg_le_toSimpleGraph)

/-- Delete an edge set `E : Set (Sym2 V)` from both the positive and negative parts of `Γ`. -/
def deleteEdges (Γ : SignedSimpleGraph V) (E : Set (Sym2 V)) : SignedSimpleGraph V where
  pos := Γ.pos.deleteEdges E; neg := Γ.neg.deleteEdges E
  disjoint := Γ.disjoint.mono (SimpleGraph.deleteEdges_le E) (SimpleGraph.deleteEdges_le E)

theorem deleteEdges_def (Γ : SignedSimpleGraph V) (E : Set (Sym2 V)) :
    Γ.deleteEdges E = ⟨Γ.pos.deleteEdges E, Γ.neg.deleteEdges E,
      Γ.disjoint.mono (SimpleGraph.deleteEdges_le E) (SimpleGraph.deleteEdges_le E)⟩ := rfl

@[simp, grind =] theorem pos_deleteEdges (Γ : SignedSimpleGraph V) (E : Set (Sym2 V)) :
    (Γ.deleteEdges E).pos = Γ.pos.deleteEdges E := rfl

@[simp, grind =] theorem neg_deleteEdges (Γ : SignedSimpleGraph V) (E : Set (Sym2 V)) :
    (Γ.deleteEdges E).neg = Γ.neg.deleteEdges E := rfl

@[simp] theorem toSimpleGraph_deleteEdges (Γ : SignedSimpleGraph V) (E : Set (Sym2 V)) :
    (Γ.deleteEdges E).toSimpleGraph = Γ.toSimpleGraph.deleteEdges E := by
  rw [toSimpleGraph_def, pos_deleteEdges, neg_deleteEdges, toSimpleGraph_def,
    SimpleGraph.deleteEdges_sup]

theorem deleteEdges_le (Γ : SignedSimpleGraph V) (E : Set (Sym2 V)) : Γ.deleteEdges E ≤ Γ :=
  ⟨SimpleGraph.deleteEdges_le E, SimpleGraph.deleteEdges_le E⟩

theorem edgeSign_deleteEdges_of_notMem {Γ : SignedSimpleGraph V} {E : Set (Sym2 V)} {e : Sym2 V}
    (he : e ∉ E) : (Γ.deleteEdges E).edgeSign e = Γ.edgeSign e := by
  classical simp [edgeSign_def, SimpleGraph.edgeSet_deleteEdges, he]

theorem neg_deleteEdges_eq (Γ : SignedSimpleGraph V) (E : Set (Sym2 V)) :
    -(Γ.deleteEdges E) = (-Γ).deleteEdges E := rfl

/-- The signed subgraph of `Γ` induced on a vertex subset `S : Set V`. -/
def induce (Γ : SignedSimpleGraph V) (S : Set V) : SignedSimpleGraph S where
  pos := Γ.pos.induce S; neg := Γ.neg.induce S
  disjoint := SimpleGraph.disjoint_left.mpr fun _ _ hp hn ↦
    SimpleGraph.disjoint_left.mp Γ.disjoint _ _ hp hn

theorem induce_def (Γ : SignedSimpleGraph V) (S : Set V) :
    Γ.induce S = ⟨Γ.pos.induce S, Γ.neg.induce S, SimpleGraph.disjoint_left.mpr
      fun _ _ hp hn ↦ SimpleGraph.disjoint_left.mp Γ.disjoint _ _ hp hn⟩ := rfl

@[simp, grind =] theorem pos_induce (Γ : SignedSimpleGraph V) (S : Set V) :
    (Γ.induce S).pos = Γ.pos.induce S := rfl

@[simp, grind =] theorem neg_induce (Γ : SignedSimpleGraph V) (S : Set V) :
    (Γ.induce S).neg = Γ.neg.induce S := rfl

@[simp] theorem toSimpleGraph_induce (Γ : SignedSimpleGraph V) (S : Set V) :
    (Γ.induce S).toSimpleGraph = Γ.toSimpleGraph.induce S := by ext x y; simp [toSimpleGraph_adj]

theorem edgeSign_induce (Γ : SignedSimpleGraph V) (S : Set V) (e : Sym2 S) :
    (Γ.induce S).edgeSign e = Γ.edgeSign (e.map Subtype.val) := by
  classical induction e using Sym2.ind with | _ x y => simp [edgeSign_def]

end Subgraphs

/-! ### 2. Degrees and Edge-Set Sign Counts -/

section Degrees

variable {V : Type*} (Γ : SignedSimpleGraph V) [Fintype V]

/-- The positive degree `d_Γ⁺(v)` of vertex `v`. -/
noncomputable def posDegree (v : V) : ℕ := by classical exact Γ.pos.degree v

theorem posDegree_def (v : V) : Γ.posDegree v = by classical exact Γ.pos.degree v := rfl

/-- The negative degree `d_Γ⁻(v)` of vertex `v`. -/
noncomputable def negDegree (v : V) : ℕ := by classical exact Γ.neg.degree v

theorem negDegree_def (v : V) : Γ.negDegree v = by classical exact Γ.neg.degree v := rfl

/-- The net degree `d_Γ^±(v) = d_Γ⁺(v) - d_Γ⁻(v)` of vertex `v` in `Γ`. -/
noncomputable def netDegree (v : V) : ℤ := (Γ.posDegree v : ℤ) - (Γ.negDegree v : ℤ)

theorem netDegree_def (v : V) :
    Γ.netDegree v = (Γ.posDegree v : ℤ) - (Γ.negDegree v : ℤ) := rfl

/-- Under decidable positive adjacency, `posDegree` equals `SimpleGraph.degree`. -/
theorem posDegree_eq_degree [DecidableRel Γ.pos.Adj] (v : V) :
    Γ.posDegree v = Γ.pos.degree v := by
  rw [posDegree_def]
  simp only [SimpleGraph.degree, SimpleGraph.neighborFinset, Set.toFinset_card,
    Fintype.card_eq_nat_card]

/-- Under decidable negative adjacency, `negDegree` equals `SimpleGraph.degree`. -/
theorem negDegree_eq_degree [DecidableRel Γ.neg.Adj] (v : V) :
    Γ.negDegree v = Γ.neg.degree v := by
  rw [negDegree_def]
  simp only [SimpleGraph.degree, SimpleGraph.neighborFinset, Set.toFinset_card,
    Fintype.card_eq_nat_card]

@[simp] theorem posDegree_neg (v : V) : (-Γ).posDegree v = Γ.negDegree v := rfl

@[simp] theorem negDegree_neg (v : V) : (-Γ).negDegree v = Γ.posDegree v := rfl

@[simp] theorem netDegree_neg (v : V) : (-Γ).netDegree v = -Γ.netDegree v := by
  simp only [netDegree_def, posDegree_neg, negDegree_neg]; omega

private noncomputable def neighborSetSumEquiv (v : V) :
    Γ.pos.neighborSet v ⊕ Γ.neg.neighborSet v ≃ Γ.toSimpleGraph.neighborSet v where
  toFun | .inl w => ⟨w.val, Or.inl w.property⟩ | .inr w => ⟨w.val, Or.inr w.property⟩
  invFun w := by
    classical exact if h : Γ.pos.Adj v w.val then .inl ⟨w.val, h⟩ else .inr ⟨w.val,
      w.property.resolve_left h⟩
  left_inv x := by
    classical rcases x with w | w
    · by_cases h : Γ.pos.Adj v w.val
      · simp [h]
      · exact False.elim (h w.property)
    · have hn : ¬Γ.pos.Adj v w.val :=
      fun h ↦ SimpleGraph.disjoint_left.mp Γ.disjoint _ _ h w.property
      simp [hn]
  right_inv w := by classical by_cases h : Γ.pos.Adj v w.val <;> simp [h]

/-- The sum of positive and negative degrees equals the degree in `Γ.toSimpleGraph`. -/
theorem posDegree_add_negDegree [DecidableRel Γ.toSimpleGraph.Adj] (v : V) :
    Γ.posDegree v + Γ.negDegree v = Γ.toSimpleGraph.degree v := by
  rw [posDegree_def, negDegree_def]
  simp only [SimpleGraph.degree, SimpleGraph.neighborFinset, Set.toFinset_card,
    Fintype.card_eq_nat_card]
  rw [← Nat.card_sum]
  exact Nat.card_congr (neighborSetSumEquiv Γ v)

/-- The net degree of `v` equals `∑ u : V, Γ.adjSign u v`. -/
theorem netDegree_eq_sum_adjSign (v : V) : Γ.netDegree v = ∑ u : V, Γ.adjSign u v := by
  classical
  have hterm : ∀ u : V, Γ.adjSign u v =
      (if Γ.pos.Adj v u then (1 : ℤ) else 0) + (if Γ.neg.Adj v u then (-1 : ℤ) else 0) := by
    intro u
    by_cases hp : Γ.pos.Adj v u
    · have hn : ¬Γ.neg.Adj v u := SimpleGraph.disjoint_left.mp Γ.disjoint _ _ hp
      simp [hp, hn, adjSign_eq_one_iff.mpr hp.symm]
    · by_cases hn : Γ.neg.Adj v u
      · simp [hp, hn, adjSign_eq_neg_one_iff.mpr hn.symm]
      · have hnot : ¬Γ.toSimpleGraph.Adj u v := by
          simp [toSimpleGraph_adj, Γ.pos.adj_comm, Γ.neg.adj_comm, hp, hn]
        simp [hp, hn, adjSign_eq_zero_iff.mpr hnot]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul,
    mul_zero, add_zero, mul_one, mul_neg_one]
  have hpos : (Finset.univ.filter fun u ↦ Γ.pos.Adj v u).card = Γ.posDegree v := by
    rw [posDegree_def, ← SimpleGraph.card_neighborFinset_eq_degree]
    exact congrArg Finset.card (Finset.ext fun u ↦ by simp)
  have hneg : (Finset.univ.filter fun u ↦ Γ.neg.Adj v u).card = Γ.negDegree v := by
    rw [negDegree_def, ← SimpleGraph.card_neighborFinset_eq_degree]
    exact congrArg Finset.card (Finset.ext fun u ↦ by simp)
  rw [hpos, hneg, netDegree_def, sub_eq_add_neg]

end Degrees

section EdgeCounts

variable {V : Type*} (Γ : SignedSimpleGraph V) (E : Finset (Sym2 V))

/-- The number `m⁺(E)` of positive edges of `Γ` in a finset `E`. -/
noncomputable def posEdgeCount : ℕ := by
  classical exact (E.filter fun e ↦ e ∈ Γ.pos.edgeSet).card

theorem posEdgeCount_def :
    Γ.posEdgeCount E = by classical exact (E.filter fun e ↦ e ∈ Γ.pos.edgeSet).card := rfl

/-- The number `m⁻(E)` of negative edges of `Γ` in a finset `E`. -/
noncomputable def negEdgeCount : ℕ := by
  classical exact (E.filter fun e ↦ e ∈ Γ.neg.edgeSet).card

theorem negEdgeCount_def :
    Γ.negEdgeCount E = by classical exact (E.filter fun e ↦ e ∈ Γ.neg.edgeSet).card := rfl

/-- The sign `σ(E) = ∏ e ∈ E, Γ.edgeSign e` of a finite edge set `E`. -/
noncomputable def edgeSetSign : ℤ := ∏ e ∈ E, Γ.edgeSign e

theorem edgeSetSign_def : Γ.edgeSetSign E = ∏ e ∈ E, Γ.edgeSign e := rfl

@[simp] theorem posEdgeCount_neg : (-Γ).posEdgeCount E = Γ.negEdgeCount E := by
  classical simp [posEdgeCount_def, negEdgeCount_def]

@[simp] theorem negEdgeCount_neg : (-Γ).negEdgeCount E = Γ.posEdgeCount E := by
  classical simp [posEdgeCount_def, negEdgeCount_def]

@[simp] theorem edgeSetSign_empty : Γ.edgeSetSign ∅ = 1 := by simp [edgeSetSign_def]

variable {Γ E}

private lemma filter_not_pos_eq_neg [DecidablePred (fun e ↦ e ∈ Γ.pos.edgeSet)]
    [DecidablePred (fun e ↦ e ∈ Γ.neg.edgeSet)]
    (hE : (E : Set (Sym2 V)) ⊆ Γ.toSimpleGraph.edgeSet) :
    E.filter (fun e ↦ e ∉ Γ.pos.edgeSet) = E.filter (fun e ↦ e ∈ Γ.neg.edgeSet) := by
  ext e; simp only [Finset.mem_filter, and_congr_right_iff]; intro he
  refine ⟨fun hp ↦ ?_, fun hn hp ↦ Set.disjoint_left.mp Γ.disjoint_edgeSet hp hn⟩
  have hmem := hE he; rw [edgeSet_toSimpleGraph, Set.mem_union] at hmem
  exact hmem.resolve_left hp

/-- If `E ⊆ Γ.toSimpleGraph.edgeSet`, then `m⁺(E) + m⁻(E) = |E|`. -/
theorem posEdgeCount_add_negEdgeCount_eq_card
    (hE : (E : Set (Sym2 V)) ⊆ Γ.toSimpleGraph.edgeSet) :
    Γ.posEdgeCount E + Γ.negEdgeCount E = E.card := by
  classical
  rw [posEdgeCount_def, negEdgeCount_def, ← filter_not_pos_eq_neg hE,
    Finset.card_filter_add_card_filter_not]

/-- If `E ⊆ Γ.toSimpleGraph.edgeSet`, then `Γ.edgeSetSign E = (-1) ^ Γ.negEdgeCount E`. -/
theorem edgeSetSign_eq_neg_one_pow_negEdgeCount
    (hE : (E : Set (Sym2 V)) ⊆ Γ.toSimpleGraph.edgeSet) :
    Γ.edgeSetSign E = (-1 : ℤ) ^ Γ.negEdgeCount E := by
  classical
  rw [edgeSetSign_def, negEdgeCount_def,
    ← Finset.prod_filter_mul_prod_filter_not E (fun e ↦ e ∈ Γ.neg.edgeSet)]
  have hprod1 : ∏ e ∈ E.filter (fun e ↦ e ∈ Γ.neg.edgeSet), Γ.edgeSign e =
      (-1 : ℤ) ^ (E.filter (fun e ↦ e ∈ Γ.neg.edgeSet)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun e he ↦ edgeSign_eq_neg_one_iff.mpr (Finset.mem_filter.mp he).2
  have hprod2 : ∏ e ∈ E.filter (fun e ↦ e ∉ Γ.neg.edgeSet), Γ.edgeSign e = 1 := by
    refine Finset.prod_eq_one fun e he ↦ ?_
    obtain ⟨heE, hnot⟩ := Finset.mem_filter.mp he
    have hmem := hE heE; rw [edgeSet_toSimpleGraph, Set.mem_union] at hmem
    exact edgeSign_eq_one_iff.mpr (hmem.resolve_right hnot)
  rw [hprod1, hprod2, mul_one]

/-- If `E ⊆ Γ.toSimpleGraph.edgeSet`, then `∑ e ∈ E, Γ.edgeSign e = m⁺(E) - m⁻(E)`. -/
theorem sum_edgeSign_eq_posEdgeCount_sub_negEdgeCount
    (hE : (E : Set (Sym2 V)) ⊆ Γ.toSimpleGraph.edgeSet) :
    ∑ e ∈ E, Γ.edgeSign e = (Γ.posEdgeCount E : ℤ) - (Γ.negEdgeCount E : ℤ) := by
  classical
  rw [posEdgeCount_def, negEdgeCount_def,
    ← Finset.sum_filter_add_sum_filter_not E (fun e ↦ e ∈ Γ.pos.edgeSet)]
  have hsum1 : ∑ e ∈ E.filter (fun e ↦ e ∈ Γ.pos.edgeSet), Γ.edgeSign e =
      ((E.filter (fun e ↦ e ∈ Γ.pos.edgeSet)).card : ℤ) := by
    rw [← nsmul_one, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun e he ↦ edgeSign_eq_one_iff.mpr (Finset.mem_filter.mp he).2
  have hcongr : ∑ e ∈ E.filter (fun e ↦ e ∈ Γ.neg.edgeSet), Γ.edgeSign e =
      ∑ _e ∈ E.filter (fun e ↦ e ∈ Γ.neg.edgeSet), (-1 : ℤ) :=
    Finset.sum_congr rfl fun e he ↦ edgeSign_eq_neg_one_iff.mpr (Finset.mem_filter.mp he).2
  rw [hsum1, filter_not_pos_eq_neg hE, hcongr, Finset.sum_const, nsmul_eq_mul, mul_neg_one,
    sub_eq_add_neg]

/-- If `E ⊆ Γ.toSimpleGraph.edgeSet`, then `Γ.edgeSetSign E` is `1` or `-1`. -/
theorem edgeSetSign_eq_one_or_neg_one
    (hE : (E : Set (Sym2 V)) ⊆ Γ.toSimpleGraph.edgeSet) :
    Γ.edgeSetSign E = 1 ∨ Γ.edgeSetSign E = -1 := by
  rw [edgeSetSign_eq_neg_one_pow_negEdgeCount hE]; exact neg_one_pow_eq_or ℤ (Γ.negEdgeCount E)

end EdgeCounts

/-! ### 3. Signed Graph Isomorphisms -/

/-- A signed graph isomorphism `Γ₁ ≃ₛ Γ₂`: a bijection between vertex sets preserving and
reflecting both positive and negative adjacency. -/
structure Iso {V₁ V₂ : Type*} (Γ₁ : SignedSimpleGraph V₁) (Γ₂ : SignedSimpleGraph V₂)
    extends V₁ ≃ V₂ where
  /-- Positive adjacency is preserved and reflected. -/
  map_pos_iff' : ∀ {u v : V₁}, Γ₂.pos.Adj (toFun u) (toFun v) ↔ Γ₁.pos.Adj u v
  /-- Negative adjacency is preserved and reflected. -/
  map_neg_iff' : ∀ {u v : V₁}, Γ₂.neg.Adj (toFun u) (toFun v) ↔ Γ₁.neg.Adj u v

@[inherit_doc] scoped infixl:50 " ≃ₛ " => Iso

namespace Iso

section Basic

variable {V₁ V₂ V₃ : Type*} {Γ₁ : SignedSimpleGraph V₁} {Γ₂ : SignedSimpleGraph V₂}
  {Γ₃ : SignedSimpleGraph V₃}

theorem toEquiv_injective : Function.Injective (toEquiv : (Γ₁ ≃ₛ Γ₂) → (V₁ ≃ V₂))
  | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl

/-- `EquivLike` instance coercing a signed graph isomorphism to a vertex bijection. -/
instance : EquivLike (Γ₁ ≃ₛ Γ₂) V₁ V₂ where
  coe e := e.toEquiv; inv e := e.toEquiv.symm
  left_inv e := e.toEquiv.left_inv; right_inv e := e.toEquiv.right_inv
  coe_injective' _ _ h₁ _ := toEquiv_injective (DFunLike.ext' h₁)

@[ext] theorem ext {e₁ e₂ : Γ₁ ≃ₛ Γ₂} (h : ∀ v : V₁, e₁ v = e₂ v) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp] theorem coe_toEquiv (e : Γ₁ ≃ₛ Γ₂) : ⇑e.toEquiv = ⇑e := rfl

@[simp] theorem coe_mk (e : V₁ ≃ V₂)
    (hp : ∀ {u v : V₁}, Γ₂.pos.Adj (e u) (e v) ↔ Γ₁.pos.Adj u v)
    (hn : ∀ {u v : V₁}, Γ₂.neg.Adj (e u) (e v) ↔ Γ₁.neg.Adj u v) :
    ⇑(Iso.mk e hp hn : Γ₁ ≃ₛ Γ₂) = ⇑e := rfl

@[simp] theorem map_pos_iff (e : Γ₁ ≃ₛ Γ₂) {u v : V₁} :
    Γ₂.pos.Adj (e u) (e v) ↔ Γ₁.pos.Adj u v := e.map_pos_iff'

@[simp] theorem map_neg_iff (e : Γ₁ ≃ₛ Γ₂) {u v : V₁} :
    Γ₂.neg.Adj (e u) (e v) ↔ Γ₁.neg.Adj u v := e.map_neg_iff'

/-- The identity isomorphism `Γ ≃ₛ Γ`. -/
def refl (Γ : SignedSimpleGraph V₁) : Γ ≃ₛ Γ where
  toEquiv := Equiv.refl V₁; map_pos_iff' := Iff.rfl; map_neg_iff' := Iff.rfl

@[simp, grind =] theorem refl_apply (Γ : SignedSimpleGraph V₁) (v : V₁) : refl Γ v = v := rfl

/-- The inverse of a signed graph isomorphism. -/
def symm (e : Γ₁ ≃ₛ Γ₂) : Γ₂ ≃ₛ Γ₁ where
  toEquiv := e.toEquiv.symm
  map_pos_iff' {u v} := by
    simpa [Equiv.apply_symm_apply] using
      (e.map_pos_iff' (u := e.toEquiv.symm u) (v := e.toEquiv.symm v)).symm
  map_neg_iff' {u v} := by
    simpa [Equiv.apply_symm_apply] using
      (e.map_neg_iff' (u := e.toEquiv.symm u) (v := e.toEquiv.symm v)).symm

@[simp, grind =] theorem symm_apply_apply (e : Γ₁ ≃ₛ Γ₂) (v : V₁) : e.symm (e v) = v :=
  e.toEquiv.symm_apply_apply v

@[simp, grind =] theorem apply_symm_apply (e : Γ₁ ≃ₛ Γ₂) (w : V₂) : e (e.symm w) = w :=
  e.toEquiv.apply_symm_apply w

@[simp] theorem symm_symm (e : Γ₁ ≃ₛ Γ₂) : e.symm.symm = e := Iso.ext fun _ ↦ rfl

@[simp] theorem symm_refl (Γ : SignedSimpleGraph V₁) : (refl Γ).symm = refl Γ := Iso.ext fun _ ↦ rfl

/-- Composition `e₁.trans e₂` of signed graph isomorphisms (`v ↦ e₂ (e₁ v)`). -/
def trans (e₁ : Γ₁ ≃ₛ Γ₂) (e₂ : Γ₂ ≃ₛ Γ₃) : Γ₁ ≃ₛ Γ₃ where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_pos_iff' := by simp
  map_neg_iff' := by simp

@[simp, grind =] theorem trans_apply (e₁ : Γ₁ ≃ₛ Γ₂) (e₂ : Γ₂ ≃ₛ Γ₃) (v : V₁) :
    e₁.trans e₂ v = e₂ (e₁ v) := rfl

@[simp] theorem refl_trans (e : Γ₁ ≃ₛ Γ₂) : (refl Γ₁).trans e = e := Iso.ext fun _ ↦ rfl

@[simp] theorem trans_refl (e : Γ₁ ≃ₛ Γ₂) : e.trans (refl Γ₂) = e := Iso.ext fun _ ↦ rfl

/-- Sign reversal induces an isomorphism `(-Γ₁) ≃ₛ (-Γ₂)`. -/
def neg (e : Γ₁ ≃ₛ Γ₂) : (-Γ₁) ≃ₛ (-Γ₂) where
  toEquiv := e.toEquiv; map_pos_iff' := e.map_neg_iff'; map_neg_iff' := e.map_pos_iff'

@[simp] theorem neg_apply (e : Γ₁ ≃ₛ Γ₂) (v : V₁) : e.neg v = e v := rfl

/-- The underlying simple graph isomorphism `Γ₁.toSimpleGraph ≃g Γ₂.toSimpleGraph`. -/
def toSimpleGraphIso (e : Γ₁ ≃ₛ Γ₂) : Γ₁.toSimpleGraph ≃g Γ₂.toSimpleGraph where
  toEquiv := e.toEquiv; map_rel_iff' := by simp [toSimpleGraph_adj]

@[simp] theorem coe_toSimpleGraphIso (e : Γ₁ ≃ₛ Γ₂) : ⇑e.toSimpleGraphIso = ⇑e := rfl

@[simp] theorem toSimpleGraphIso_symm (e : Γ₁ ≃ₛ Γ₂) :
    (Iso.symm e).toSimpleGraphIso = e.toSimpleGraphIso.symm := rfl

/-- Signed graph isomorphisms preserve `edgeSign`. -/
@[simp] theorem edgeSign_map (e : Γ₁ ≃ₛ Γ₂) (a : Sym2 V₁) :
    Γ₂.edgeSign (a.map e) = Γ₁.edgeSign a := by
  classical induction a using Sym2.ind with | _ u v => simp [edgeSign_def]

@[simp] theorem adjSign_map (e : Γ₁ ≃ₛ Γ₂) (u v : V₁) :
    Γ₂.adjSign (e u) (e v) = Γ₁.adjSign u v := by
  simpa [adjSign_def] using e.edgeSign_map s(u, v)

/-- Signed graph isomorphisms preserve `posDegree`. -/
theorem posDegree_map (e : Γ₁ ≃ₛ Γ₂) [Fintype V₁] [Fintype V₂] (v : V₁) :
    Γ₂.posDegree (e v) = Γ₁.posDegree v := by
  classical
  let posIso : Γ₁.pos ≃g Γ₂.pos := ⟨e.toEquiv, e.map_pos_iff⟩
  rw [posDegree_eq_degree, posDegree_eq_degree]; exact posIso.degree_eq v

/-- Signed graph isomorphisms preserve `negDegree`. -/
theorem negDegree_map (e : Γ₁ ≃ₛ Γ₂) [Fintype V₁] [Fintype V₂] (v : V₁) :
    Γ₂.negDegree (e v) = Γ₁.negDegree v := by
  classical
  let negIso : Γ₁.neg ≃g Γ₂.neg := ⟨e.toEquiv, e.map_neg_iff⟩
  rw [negDegree_eq_degree, negDegree_eq_degree]; exact negIso.degree_eq v

/-- Signed graph isomorphisms preserve `netDegree`. -/
@[simp] theorem netDegree_map (e : Γ₁ ≃ₛ Γ₂) [Fintype V₁] [Fintype V₂] (v : V₁) :
    Γ₂.netDegree (e v) = Γ₁.netDegree v := by
  simp [netDegree_def, e.posDegree_map, e.negDegree_map]

end Basic

end Iso

end SignedSimpleGraph
