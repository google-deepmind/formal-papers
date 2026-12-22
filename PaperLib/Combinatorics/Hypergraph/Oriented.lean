module

public import PaperLib.Combinatorics.Hypergraph.Component
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Sign.Defs

/-!
# Oriented Hypergraphs, Bipartiteness, Pair Adjacency, and Standard Families

This module develops oriented hypergraphs `OrientedHypergraph V` with orientation map
`orient : V → Set V → SignType`, bridges to `Hypergraph V` and `SimpleGraph V`, bipartiteness and
sign-vector characterizations, degrees and connectivity, finite pair adjacency coefficients
`pairAdjCoeff`, standard uniform families `hyperflower` and `completePartiteUniform` /
`completeEquipartiteUniform`, and concrete `[Nontrivial]` separation witnesses.

## Main declarations

- `OrientedHypergraph`, `toHypergraph`, `negOrient`, `underlying`, `allInputOfEdgeSet`,
  `allOutputOfEdgeSet`, `ofHypergraph`, `IsUniform`, `HasNonemptyEdges`, `IsOutput`, `IsInput`,
  `IsCooriented`, `IsAntioriented`, `IsAllInput`, `IsAllOutput`, `IsUnoriented`, `IsBipartite`,
  `isBipartite_of_isAllOutput`, `isBipartite_of_isAllInput`, `isBipartite_of_isUnoriented`,
  `isBipartite_negOrient_iff`, `IsBipartite.exists_signVec`.
- `incEdges`, `degree`, `VertReachable`, `componentOf`, `components`, `componentCount`,
  `IsConnected`, `IsConnected.forall_degree_pos`, `edgeFinset`, `incEdgeFinset`,
  `sum_degree_eq_sum_card`, `IsUniform.sum_degree_eq_mul_card`, `avgDegree`,
  `IsUniform.avgDegree_mul_card`, `pairCoorientedCount`, `pairAntiorientedCount`, `pairAdjCoeff`.
- `SimpleGraph.toAllInputOrientedHypergraph`, `SimpleGraph.toAllOutputOrientedHypergraph`,
  `SimpleGraph.toOrientedHypergraph`, `hyperflower`, `completePartiteUniform`,
  `completeEquipartiteUniform`, and separation witnesses.

## References

* Lies Beers, Raffaella Mulas, *Coloring outside the lines: Spectral bounds for generalized
  hypergraph colorings*, arXiv:2506.17659 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset Hypergraph

private lemma ite_eq_left' {α : Type*} {P : Prop} {d : Decidable P} {a b : α} (h : P) :
    @ite α P d a b = a := (@ite_eq_left_iff α P d a b).mpr fun hn ↦ absurd h hn

private lemma ite_eq_right' {α : Type*} {P : Prop} {d : Decidable P} {a b : α} (h : ¬ P) :
    @ite α P d a b = b := (@ite_eq_right_iff α P d a b).mpr fun hp ↦ absurd hp h

/-- An *oriented hypergraph* on a vertex type `V`: a hyperedge family `edges : Set (Set V)`
together with an orientation function `orient : V → Set V → SignType` supported on incidences. -/
@[ext]
structure OrientedHypergraph (V : Type*) where
  /-- The set of hyperedges (subsets of `V`). -/
  edges : Set (Set V)
  /-- The vertex-edge orientation taking values in `{-1, 0, 1}`. -/
  orient : V → Set V → SignType
  /-- For `e ∈ edges`, `orient v e ≠ 0` holds if and only if `v ∈ e`. -/
  orient_ne_zero_iff : ∀ ⦃v : V⦄ ⦃e : Set V⦄, e ∈ edges → (orient v e ≠ 0 ↔ v ∈ e)
  /-- Outside `edges`, every vertex receives orientation `0`. -/
  orient_of_notMem_edges : ∀ ⦃v : V⦄ ⦃e : Set V⦄, e ∉ edges → orient v e = 0

namespace OrientedHypergraph

section Core

variable {V : Type*}

/-- Forget orientations to view `Γ` as a `Hypergraph V` with vertex set `Set.univ`. -/
def toHypergraph (Γ : OrientedHypergraph V) : Hypergraph V :=
  ⟨Set.univ, Γ.edges, fun _ _ ↦ Set.subset_univ _⟩
lemma toHypergraph_def (Γ : OrientedHypergraph V) :
    Γ.toHypergraph = ⟨Set.univ, Γ.edges, fun _ _ ↦ Set.subset_univ _⟩ := rfl
@[simp] theorem toHypergraph_vertexSet (Γ : OrientedHypergraph V) : V(Γ.toHypergraph) = Set.univ :=
  rfl
@[simp, grind =] theorem toHypergraph_edgeSet (Γ : OrientedHypergraph V) :
    E(Γ.toHypergraph) = Γ.edges := rfl

/-- If `v ∉ e`, then `Γ.orient v e = 0`. -/
theorem orient_eq_zero_of_notMem {Γ : OrientedHypergraph V} {v : V} {e : Set V}
    (hv : v ∉ e) : Γ.orient v e = 0 := by
  by_cases he : e ∈ Γ.edges
  · exact not_ne_iff.mp ((Γ.orient_ne_zero_iff he).not.mpr hv)
  · exact Γ.orient_of_notMem_edges he

/-- If `e ∈ Γ.edges` and `v ∈ e`, then `Γ.orient v e ≠ 0`. -/
theorem orient_ne_zero_of_mem {Γ : OrientedHypergraph V} {v : V} {e : Set V}
    (he : e ∈ Γ.edges) (hv : v ∈ e) : Γ.orient v e ≠ 0 := (Γ.orient_ne_zero_iff he).mpr hv

theorem orient_ne_zero_iff_mem {Γ : OrientedHypergraph V} {v : V} {e : Set V} :
    Γ.orient v e ≠ 0 ↔ e ∈ Γ.edges ∧ v ∈ e :=
  ⟨fun h ↦ let he : e ∈ Γ.edges := by by_contra hn; exact h (Γ.orient_of_notMem_edges hn)
    ⟨he, (Γ.orient_ne_zero_iff he).mp h⟩, fun ⟨he, hv⟩ ↦ Γ.orient_ne_zero_of_mem he hv⟩

theorem orient_eq_one_or_neg_one_of_mem {Γ : OrientedHypergraph V} {v : V} {e : Set V}
    (he : e ∈ Γ.edges) (hv : v ∈ e) : Γ.orient v e = 1 ∨ Γ.orient v e = -1 := by
  rcases SignType.trichotomy (Γ.orient v e) with h | h | h <;>
    first | exact Or.inl h | exact Or.inr h | exact absurd h (Γ.orient_ne_zero_of_mem he hv)

/-- If `e ∈ Γ.edges` and `v ∈ e`, then `Γ.orient v e ^ 2 = 1`. -/
theorem orient_sq_eq_one_of_mem {Γ : OrientedHypergraph V} {v : V} {e : Set V}
    (he : e ∈ Γ.edges) (hv : v ∈ e) : Γ.orient v e ^ 2 = 1 := by
  rcases orient_eq_one_or_neg_one_of_mem he hv with h | h <;> simp [h]

/-! ### Empty hypergraph, orientation reversal, underlying hypergraph, and lifts -/

/-- The empty oriented hypergraph `⊥` on `V`. -/
instance instBot : Bot (OrientedHypergraph V) where
  bot := ⟨∅, fun _ _ ↦ 0, fun _ _ he ↦ absurd he (Set.notMem_empty _), fun _ _ _ ↦ rfl⟩
@[simp] theorem bot_edges : (⊥ : OrientedHypergraph V).edges = ∅ := rfl
@[simp] theorem bot_orient (v : V) (e : Set V) : (⊥ : OrientedHypergraph V).orient v e = 0 := rfl
@[simp] theorem bot_toHypergraph :
    (⊥ : OrientedHypergraph V).toHypergraph = Hypergraph.trivialOn Set.univ := rfl

/-- Reverse all vertex-edge orientations (`v ↦ -Γ.orient v e`), preserving `edges`. -/
def negOrient (Γ : OrientedHypergraph V) : OrientedHypergraph V where
  edges := Γ.edges
  orient v e := -Γ.orient v e
  orient_ne_zero_iff _ _ he := by
    rw [ne_eq, SignType.neg_eq_zero_iff, ← ne_eq]; exact Γ.orient_ne_zero_iff he
  orient_of_notMem_edges _ _ he := by rw [Γ.orient_of_notMem_edges he, neg_zero]

lemma negOrient_def (Γ : OrientedHypergraph V) :
    Γ.negOrient.edges = Γ.edges ∧ ∀ v e, Γ.negOrient.orient v e = -Γ.orient v e :=
  ⟨rfl, fun _ _ ↦ rfl⟩
@[simp, grind =] theorem negOrient_edges (Γ : OrientedHypergraph V) :
    Γ.negOrient.edges = Γ.edges := rfl
@[simp, grind =] theorem negOrient_orient (Γ : OrientedHypergraph V) (v : V) (e : Set V) :
    Γ.negOrient.orient v e = -Γ.orient v e := rfl
@[simp] theorem negOrient_negOrient (Γ : OrientedHypergraph V) : Γ.negOrient.negOrient = Γ := by
  ext <;> simp
@[simp] theorem negOrient_toHypergraph (Γ : OrientedHypergraph V) :
    Γ.negOrient.toHypergraph = Γ.toHypergraph := rfl
@[simp] theorem negOrient_bot : (⊥ : OrientedHypergraph V).negOrient = ⊥ := by ext <;> simp

/-- The underlying all-output oriented hypergraph `Γ⁺`, replacing nonzero orientations by `1`. -/
def underlying (Γ : OrientedHypergraph V) : OrientedHypergraph V where
  edges := Γ.edges
  orient v e := if Γ.orient v e = 0 then 0 else 1
  orient_ne_zero_iff v e he := by
    split_ifs with h
    · exact ⟨fun h0 ↦ absurd rfl h0, fun hv ↦ absurd h (Γ.orient_ne_zero_of_mem he hv)⟩
    · exact ⟨fun _ ↦ (Γ.orient_ne_zero_iff he).mp h, fun _ ↦ one_ne_zero⟩
  orient_of_notMem_edges v e he := by simp [Γ.orient_of_notMem_edges he]

lemma underlying_def (Γ : OrientedHypergraph V) : Γ.underlying.edges = Γ.edges ∧
    ∀ v e, Γ.underlying.orient v e = if Γ.orient v e = 0 then 0 else 1 := ⟨rfl, fun _ _ ↦ rfl⟩
@[simp, grind =] theorem underlying_edges (Γ : OrientedHypergraph V) :
    Γ.underlying.edges = Γ.edges := rfl
@[simp, grind =] theorem underlying_orient (Γ : OrientedHypergraph V) (v : V) (e : Set V) :
    Γ.underlying.orient v e = if Γ.orient v e = 0 then 0 else 1 := rfl
theorem underlying_orient_of_mem {Γ : OrientedHypergraph V} {v : V} {e : Set V}
    (he : e ∈ Γ.edges) (hv : v ∈ e) : Γ.underlying.orient v e = 1 := by
  simp [Γ.orient_ne_zero_of_mem he hv]
@[simp] theorem underlying_underlying (Γ : OrientedHypergraph V) :
    Γ.underlying.underlying = Γ.underlying := by
  ext v e; · rfl
  · simp only [underlying_orient]; split_ifs <;> simp_all
@[simp] theorem underlying_negOrient (Γ : OrientedHypergraph V) :
    Γ.negOrient.underlying = Γ.underlying := by ext <;> simp
@[simp] theorem underlying_toHypergraph (Γ : OrientedHypergraph V) :
    Γ.underlying.toHypergraph = Γ.toHypergraph := rfl
@[simp] theorem underlying_bot : (⊥ : OrientedHypergraph V).underlying = ⊥ := by ext <;> simp

/-- Lift an edge family `E : Set (Set V)` to an all-output oriented hypergraph. -/
noncomputable def allOutputOfEdgeSet (E : Set (Set V)) : OrientedHypergraph V where
  edges := E
  orient v e := by classical exact if e ∈ E ∧ v ∈ e then 1 else 0
  orient_ne_zero_iff v e he := by classical by_cases hv : v ∈ e <;> simp [he, hv]
  orient_of_notMem_edges v e he := by classical simp [he]

lemma allOutputOfEdgeSet_def (E : Set (Set V)) : (allOutputOfEdgeSet E).edges = E ∧
    ∀ v e, (allOutputOfEdgeSet E).orient v e =
      by classical exact if e ∈ E ∧ v ∈ e then 1 else 0 := ⟨rfl, fun _ _ ↦ rfl⟩
@[simp, grind =] theorem allOutputOfEdgeSet_edges (E : Set (Set V)) :
    (allOutputOfEdgeSet E).edges = E := rfl
@[simp, grind =] theorem allOutputOfEdgeSet_orient_eq_one_iff {E : Set (Set V)} {v : V}
    {e : Set V} : (allOutputOfEdgeSet E).orient v e = 1 ↔ e ∈ E ∧ v ∈ e := by
  classical change (if e ∈ E ∧ v ∈ e then (1 : SignType) else 0) = 1 ↔ e ∈ E ∧ v ∈ e
  split_ifs with h <;> simp [h]
theorem allOutputOfEdgeSet_orient_of_mem {E : Set (Set V)} {v : V} {e : Set V}
    (he : e ∈ E) (hv : v ∈ e) : (allOutputOfEdgeSet E).orient v e = 1 :=
  allOutputOfEdgeSet_orient_eq_one_iff.mpr ⟨he, hv⟩
@[simp] theorem allOutputOfEdgeSet_empty : allOutputOfEdgeSet (∅ : Set (Set V)) = ⊥ := by
  ext <;> simp [allOutputOfEdgeSet]

/-- Lift an edge family `E : Set (Set V)` to an all-input oriented hypergraph. -/
noncomputable def allInputOfEdgeSet (E : Set (Set V)) : OrientedHypergraph V :=
  (allOutputOfEdgeSet E).negOrient
lemma allInputOfEdgeSet_def (E : Set (Set V)) :
    allInputOfEdgeSet E = (allOutputOfEdgeSet E).negOrient := rfl
@[simp, grind =] theorem allInputOfEdgeSet_edges (E : Set (Set V)) :
    (allInputOfEdgeSet E).edges = E := rfl
@[simp, grind =] theorem allInputOfEdgeSet_orient_eq_neg_one_iff {E : Set (Set V)} {v : V}
    {e : Set V} : (allInputOfEdgeSet E).orient v e = -1 ↔ e ∈ E ∧ v ∈ e := by
  rw [allInputOfEdgeSet_def, negOrient_orient, neg_eq_iff_eq_neg, neg_neg,
    allOutputOfEdgeSet_orient_eq_one_iff]
theorem allInputOfEdgeSet_orient_of_mem {E : Set (Set V)} {v : V} {e : Set V}
    (he : e ∈ E) (hv : v ∈ e) : (allInputOfEdgeSet E).orient v e = -1 :=
  allInputOfEdgeSet_orient_eq_neg_one_iff.mpr ⟨he, hv⟩
@[simp] theorem allInputOfEdgeSet_empty : allInputOfEdgeSet (∅ : Set (Set V)) = ⊥ := by
  rw [allInputOfEdgeSet_def, allOutputOfEdgeSet_empty, negOrient_bot]
@[simp] theorem negOrient_allInputOfEdgeSet (E : Set (Set V)) :
    (allInputOfEdgeSet E).negOrient = allOutputOfEdgeSet E :=
  (allOutputOfEdgeSet E).negOrient_negOrient

/-- For every `Γ`, `Γ.underlying` equals `allOutputOfEdgeSet Γ.edges`. -/
theorem underlying_eq_allOutputOfEdgeSet (Γ : OrientedHypergraph V) :
    Γ.underlying = allOutputOfEdgeSet Γ.edges := by
  ext v e
  · rfl
  · by_cases h : e ∈ Γ.edges ∧ v ∈ e
    · rw [underlying_orient_of_mem h.1 h.2, allOutputOfEdgeSet_orient_of_mem h.1 h.2]
    · have h0 : Γ.orient v e = 0 := not_ne_iff.mp ((orient_ne_zero_iff_mem).not.mpr h)
      have ha : (allOutputOfEdgeSet Γ.edges).orient v e = 0 :=
        not_ne_iff.mp ((orient_ne_zero_iff_mem).not.mpr h)
      rw [underlying_orient, ite_eq_left' h0, ha]
@[simp] theorem underlying_allInputOfEdgeSet (E : Set (Set V)) :
    (allInputOfEdgeSet E).underlying = allOutputOfEdgeSet E :=
  (allInputOfEdgeSet E).underlying_eq_allOutputOfEdgeSet
@[simp] theorem underlying_allOutputOfEdgeSet (E : Set (Set V)) :
    (allOutputOfEdgeSet E).underlying = allOutputOfEdgeSet E :=
  (allOutputOfEdgeSet E).underlying_eq_allOutputOfEdgeSet

/-- All-output lift of a set-based `Hypergraph V`, preserving its edge set `E(H)`. -/
noncomputable def ofHypergraph (H : Hypergraph V) : OrientedHypergraph V := allOutputOfEdgeSet E(H)
lemma ofHypergraph_def (H : Hypergraph V) : ofHypergraph H = allOutputOfEdgeSet E(H) := rfl
@[simp, grind =] theorem ofHypergraph_edges (H : Hypergraph V) :
    (ofHypergraph H).edges = E(H) := rfl
@[simp, grind =] theorem ofHypergraph_orient_eq_one_iff {H : Hypergraph V} {v : V} {e : Set V} :
    (ofHypergraph H).orient v e = 1 ↔ e ∈ E(H) ∧ v ∈ e := allOutputOfEdgeSet_orient_eq_one_iff
/-- When `V(H) = Set.univ`, forgetting the orientation of `ofHypergraph H` recovers `H`. -/
theorem toHypergraph_ofHypergraph_eq_of_vertexSet_eq_univ {H : Hypergraph V}
    (hV : V(H) = Set.univ) : (ofHypergraph H).toHypergraph = H := by ext <;> simp [hV]

/-! ### Uniformity, incidence roles, unorientedness, and bipartiteness -/

/-- `Γ` is *`c`-uniform* if `Γ.toHypergraph` is `c`-uniform. -/
def IsUniform (Γ : OrientedHypergraph V) (c : ℕ) : Prop := Γ.toHypergraph.IsUniform c
@[simp, grind =] theorem isUniform_iff {Γ : OrientedHypergraph V} {c : ℕ} :
    Γ.IsUniform c ↔ ∀ e ∈ Γ.edges, e.Finite ∧ e.ncard = c := by
  rw [IsUniform, Hypergraph.isUniform_def, toHypergraph_edgeSet]
theorem IsUniform.finite_of_mem {Γ : OrientedHypergraph V} {c : ℕ} (hu : Γ.IsUniform c)
    {e : Set V} (he : e ∈ Γ.edges) : e.Finite := Hypergraph.IsUniform.finite_of_mem hu he
theorem IsUniform.ncard_eq {Γ : OrientedHypergraph V} {c : ℕ} (hu : Γ.IsUniform c)
    {e : Set V} (he : e ∈ Γ.edges) : e.ncard = c := (isUniform_iff.mp hu e he).2
theorem bot_isUniform (c : ℕ) : (⊥ : OrientedHypergraph V).IsUniform c := by
  simp [isUniform_iff]

/-- `Γ` *has nonempty edges* if every `e ∈ Γ.edges` is nonempty. -/
def HasNonemptyEdges (Γ : OrientedHypergraph V) : Prop := Γ.toHypergraph.HasNonemptyEdges
@[simp, grind =] theorem hasNonemptyEdges_iff {Γ : OrientedHypergraph V} :
    Γ.HasNonemptyEdges ↔ ∀ e ∈ Γ.edges, e.Nonempty := by
  rw [HasNonemptyEdges, Hypergraph.hasNonemptyEdges_def, toHypergraph_edgeSet]
theorem IsUniform.hasNonemptyEdges {Γ : OrientedHypergraph V} {c : ℕ} (hu : Γ.IsUniform c)
    (hc : 1 ≤ c) : Γ.HasNonemptyEdges := Hypergraph.IsUniform.hasNonemptyEdges hu hc
theorem bot_hasNonemptyEdges : (⊥ : OrientedHypergraph V).HasNonemptyEdges := by
  simp [hasNonemptyEdges_iff]

/-- Vertex `v` is an *output* of edge `e` in `Γ` if `Γ.orient v e = 1`. -/
def IsOutput (Γ : OrientedHypergraph V) (v : V) (e : Set V) : Prop := Γ.orient v e = 1
@[simp, grind =] theorem isOutput_iff {Γ : OrientedHypergraph V} {v : V} {e : Set V} :
    Γ.IsOutput v e ↔ Γ.orient v e = 1 := Iff.rfl

/-- Vertex `v` is an *input* of edge `e` in `Γ` if `Γ.orient v e = -1`. -/
def IsInput (Γ : OrientedHypergraph V) (v : V) (e : Set V) : Prop := Γ.orient v e = -1
@[simp, grind =] theorem isInput_iff {Γ : OrientedHypergraph V} {v : V} {e : Set V} :
    Γ.IsInput v e ↔ Γ.orient v e = -1 := Iff.rfl
theorem negOrient_isOutput_iff (Γ : OrientedHypergraph V) (v : V) (e : Set V) :
    Γ.negOrient.IsOutput v e ↔ Γ.IsInput v e := by simp [neg_eq_iff_eq_neg]
theorem negOrient_isInput_iff (Γ : OrientedHypergraph V) (v : V) (e : Set V) :
    Γ.negOrient.IsInput v e ↔ Γ.IsOutput v e := by simp [neg_eq_iff_eq_neg]
theorem isOutput_or_isInput_of_mem {Γ : OrientedHypergraph V} {v : V} {e : Set V}
    (he : e ∈ Γ.edges) (hv : v ∈ e) : Γ.IsOutput v e ∨ Γ.IsInput v e :=
  orient_eq_one_or_neg_one_of_mem he hv

/-- Vertices `v` and `w` are *co-oriented* in `e` if they share the same nonzero orientation. -/
def IsCooriented (Γ : OrientedHypergraph V) (v w : V) (e : Set V) : Prop :=
  Γ.orient v e = Γ.orient w e ∧ Γ.orient v e ≠ 0
@[simp, grind =] theorem isCooriented_iff {Γ : OrientedHypergraph V} {v w : V} {e : Set V} :
    Γ.IsCooriented v w e ↔ Γ.orient v e = Γ.orient w e ∧ Γ.orient v e ≠ 0 := Iff.rfl
@[symm] theorem IsCooriented.symm {Γ : OrientedHypergraph V} {v w : V} {e : Set V}
    (h : Γ.IsCooriented v w e) : Γ.IsCooriented w v e := ⟨h.1.symm, h.1 ▸ h.2⟩
theorem isCooriented_comm (Γ : OrientedHypergraph V) (v w : V) (e : Set V) :
    Γ.IsCooriented v w e ↔ Γ.IsCooriented w v e := ⟨IsCooriented.symm, IsCooriented.symm⟩
theorem IsCooriented.mem_edges {Γ : OrientedHypergraph V} {v w : V} {e : Set V}
    (h : Γ.IsCooriented v w e) : e ∈ Γ.edges := (orient_ne_zero_iff_mem.mp h.2).1
theorem IsCooriented.mem_left {Γ : OrientedHypergraph V} {v w : V} {e : Set V}
    (h : Γ.IsCooriented v w e) : v ∈ e := (orient_ne_zero_iff_mem.mp h.2).2
theorem IsCooriented.mem_right {Γ : OrientedHypergraph V} {v w : V} {e : Set V}
    (h : Γ.IsCooriented v w e) : w ∈ e := h.symm.mem_left
theorem negOrient_isCooriented_iff (Γ : OrientedHypergraph V) (v w : V) (e : Set V) :
    Γ.negOrient.IsCooriented v w e ↔ Γ.IsCooriented v w e := by simp

/-- Vertices `v` and `w` are *anti-oriented* in `e` if they receive opposite nonzero
orientations. -/
def IsAntioriented (Γ : OrientedHypergraph V) (v w : V) (e : Set V) : Prop :=
  Γ.orient v e = -Γ.orient w e ∧ Γ.orient v e ≠ 0
@[simp, grind =] theorem isAntioriented_iff {Γ : OrientedHypergraph V} {v w : V} {e : Set V} :
    Γ.IsAntioriented v w e ↔ Γ.orient v e = -Γ.orient w e ∧ Γ.orient v e ≠ 0 := Iff.rfl
@[symm] theorem IsAntioriented.symm {Γ : OrientedHypergraph V} {v w : V} {e : Set V}
    (h : Γ.IsAntioriented v w e) : Γ.IsAntioriented w v e :=
  ⟨neg_eq_iff_eq_neg.mp h.1.symm, fun hw ↦ h.2 (by rw [h.1, hw, neg_zero])⟩
theorem isAntioriented_comm (Γ : OrientedHypergraph V) (v w : V) (e : Set V) :
    Γ.IsAntioriented v w e ↔ Γ.IsAntioriented w v e := ⟨IsAntioriented.symm, IsAntioriented.symm⟩
theorem IsAntioriented.mem_edges {Γ : OrientedHypergraph V} {v w : V} {e : Set V}
    (h : Γ.IsAntioriented v w e) : e ∈ Γ.edges := (orient_ne_zero_iff_mem.mp h.2).1
theorem IsAntioriented.mem_left {Γ : OrientedHypergraph V} {v w : V} {e : Set V}
    (h : Γ.IsAntioriented v w e) : v ∈ e := (orient_ne_zero_iff_mem.mp h.2).2
theorem IsAntioriented.mem_right {Γ : OrientedHypergraph V} {v w : V} {e : Set V}
    (h : Γ.IsAntioriented v w e) : w ∈ e := h.symm.mem_left
theorem IsCooriented.not_isAntioriented {Γ : OrientedHypergraph V} {v w : V} {e : Set V}
    (h : Γ.IsCooriented v w e) : ¬ Γ.IsAntioriented v w e := fun ha ↦
  (h.1 ▸ h.2) (SignType.self_eq_neg_iff.mp (h.1.symm.trans ha.1))
theorem negOrient_isAntioriented_iff (Γ : OrientedHypergraph V) (v w : V) (e : Set V) :
    Γ.negOrient.IsAntioriented v w e ↔ Γ.IsAntioriented v w e := by
  simp only [isAntioriented_iff, negOrient_orient, neg_neg, neg_eq_iff_eq_neg, ne_eq, neg_zero]

/-- `Γ` is *all-input* if no vertex-edge incidence has orientation `1`. -/
def IsAllInput (Γ : OrientedHypergraph V) : Prop := ∀ v e, Γ.orient v e ≠ 1
lemma isAllInput_def (Γ : OrientedHypergraph V) : Γ.IsAllInput ↔ ∀ v e, Γ.orient v e ≠ 1 := Iff.rfl
theorem isAllInput_iff_forall_mem {Γ : OrientedHypergraph V} :
    Γ.IsAllInput ↔ ∀ e ∈ Γ.edges, ∀ v ∈ e, Γ.IsInput v e := by
  refine ⟨fun h e he v hv ↦ (orient_eq_one_or_neg_one_of_mem he hv).resolve_left (h v e),
    fun h v e h1 ↦ ?_⟩
  have hmem := orient_ne_zero_iff_mem.mp (by rw [h1]; exact one_ne_zero)
  have hneg : Γ.orient v e = -1 := h e hmem.1 v hmem.2
  rw [hneg] at h1; exact absurd h1 (by decide)

/-- `Γ` is *all-output* if no vertex-edge incidence has orientation `-1`. -/
def IsAllOutput (Γ : OrientedHypergraph V) : Prop := ∀ v e, Γ.orient v e ≠ -1
lemma isAllOutput_def (Γ : OrientedHypergraph V) :
    Γ.IsAllOutput ↔ ∀ v e, Γ.orient v e ≠ -1 := Iff.rfl
theorem isAllOutput_iff_forall_mem {Γ : OrientedHypergraph V} :
    Γ.IsAllOutput ↔ ∀ e ∈ Γ.edges, ∀ v ∈ e, Γ.IsOutput v e := by
  refine ⟨fun h e he v hv ↦ (orient_eq_one_or_neg_one_of_mem he hv).resolve_right (h v e),
    fun h v e hm1 ↦ ?_⟩
  have hmem := orient_ne_zero_iff_mem.mp (by rw [hm1]; decide)
  have hpos : Γ.orient v e = 1 := h e hmem.1 v hmem.2
  rw [hpos] at hm1; exact absurd hm1 (by decide)

/-- `Γ` is *unoriented* if it is either all-input or all-output. -/
def IsUnoriented (Γ : OrientedHypergraph V) : Prop := Γ.IsAllInput ∨ Γ.IsAllOutput
lemma isUnoriented_def (Γ : OrientedHypergraph V) :
    Γ.IsUnoriented ↔ Γ.IsAllInput ∨ Γ.IsAllOutput := Iff.rfl
theorem IsAllInput.isUnoriented {Γ : OrientedHypergraph V} (h : Γ.IsAllInput) : Γ.IsUnoriented :=
  Or.inl h
theorem IsAllOutput.isUnoriented {Γ : OrientedHypergraph V} (h : Γ.IsAllOutput) : Γ.IsUnoriented :=
  Or.inr h

@[simp] theorem underlying_isAllOutput (Γ : OrientedHypergraph V) : Γ.underlying.IsAllOutput := by
  intro v e; simp only [underlying_orient]; split_ifs <;> decide
@[simp] theorem underlying_isUnoriented (Γ : OrientedHypergraph V) : Γ.underlying.IsUnoriented :=
  (underlying_isAllOutput Γ).isUnoriented
theorem isAllInput_iff_negOrient_isAllOutput (Γ : OrientedHypergraph V) :
    Γ.IsAllInput ↔ Γ.negOrient.IsAllOutput := by
  simp [isAllInput_def, isAllOutput_def, neg_eq_iff_eq_neg]
theorem isAllOutput_iff_negOrient_isAllInput (Γ : OrientedHypergraph V) :
    Γ.IsAllOutput ↔ Γ.negOrient.IsAllInput := by
  simp [isAllInput_def, isAllOutput_def, neg_eq_iff_eq_neg]
@[simp] theorem isUnoriented_negOrient_iff (Γ : OrientedHypergraph V) :
    Γ.negOrient.IsUnoriented ↔ Γ.IsUnoriented := by
  rw [isUnoriented_def, isUnoriented_def, ← isAllOutput_iff_negOrient_isAllInput,
    ← isAllInput_iff_negOrient_isAllOutput, or_comm]
@[simp] theorem allOutputOfEdgeSet_isAllOutput (E : Set (Set V)) :
    (allOutputOfEdgeSet E).IsAllOutput := by
  intro v e; classical
  change (if e ∈ E ∧ v ∈ e then (1 : SignType) else 0) ≠ -1; split_ifs <;> decide
@[simp] theorem allInputOfEdgeSet_isAllInput (E : Set (Set V)) :
    (allInputOfEdgeSet E).IsAllInput :=
  (isAllInput_iff_negOrient_isAllOutput _).mpr
    (by rw [allInputOfEdgeSet_def, negOrient_negOrient]; exact allOutputOfEdgeSet_isAllOutput E)
@[simp] theorem ofHypergraph_isAllOutput (H : Hypergraph V) : (ofHypergraph H).IsAllOutput :=
  allOutputOfEdgeSet_isAllOutput E(H)

/-- An oriented hypergraph `Γ` is *bipartite* if `V` can be partitioned into disjoint `V₁, V₂`
such that every edge `e ∈ Γ.edges` has all inputs in `V₁` and all outputs in `V₂`, or
vice versa. -/
def IsBipartite (Γ : OrientedHypergraph V) : Prop :=
  ∃ V₁ V₂ : Set V, V₁ ∪ V₂ = Set.univ ∧ Disjoint V₁ V₂ ∧
    ∀ e ∈ Γ.edges,
      ((∀ v ∈ e, Γ.IsInput v e → v ∈ V₁) ∧ (∀ v ∈ e, Γ.IsOutput v e → v ∈ V₂)) ∨
      ((∀ v ∈ e, Γ.IsInput v e → v ∈ V₂) ∧ (∀ v ∈ e, Γ.IsOutput v e → v ∈ V₁))
lemma isBipartite_def (Γ : OrientedHypergraph V) :
    Γ.IsBipartite ↔ ∃ V₁ V₂ : Set V, V₁ ∪ V₂ = Set.univ ∧ Disjoint V₁ V₂ ∧
      ∀ e ∈ Γ.edges,
        ((∀ v ∈ e, Γ.IsInput v e → v ∈ V₁) ∧ (∀ v ∈ e, Γ.IsOutput v e → v ∈ V₂)) ∨
        ((∀ v ∈ e, Γ.IsInput v e → v ∈ V₂) ∧ (∀ v ∈ e, Γ.IsOutput v e → v ∈ V₁)) := Iff.rfl

/-- Every all-output oriented hypergraph is bipartite. -/
theorem isBipartite_of_isAllOutput {Γ : OrientedHypergraph V} (h : Γ.IsAllOutput) : Γ.IsBipartite :=
  ⟨∅, Set.univ, Set.empty_union _, disjoint_bot_left, fun e _ ↦
    Or.inl ⟨fun v _ hvin ↦ absurd hvin (h v e), fun v _ _ ↦ Set.mem_univ v⟩⟩
/-- Every all-input oriented hypergraph is bipartite. -/
theorem isBipartite_of_isAllInput {Γ : OrientedHypergraph V} (h : Γ.IsAllInput) : Γ.IsBipartite :=
  ⟨Set.univ, ∅, Set.union_empty _, disjoint_bot_right, fun e _ ↦
    Or.inl ⟨fun v _ _ ↦ Set.mem_univ v, fun v _ hvout ↦ absurd hvout (h v e)⟩⟩
/-- Every unoriented hypergraph is bipartite. -/
theorem isBipartite_of_isUnoriented {Γ : OrientedHypergraph V} (h : Γ.IsUnoriented) :
    Γ.IsBipartite := h.elim isBipartite_of_isAllInput isBipartite_of_isAllOutput

@[simp] theorem isBipartite_negOrient_iff (Γ : OrientedHypergraph V) :
    Γ.negOrient.IsBipartite ↔ Γ.IsBipartite := by
  have fwd : ∀ {G : OrientedHypergraph V}, G.IsBipartite → G.negOrient.IsBipartite := by
    rintro G ⟨V₁, V₂, hU, hD, hE⟩; refine ⟨V₁, V₂, hU, hD, fun e he ↦ ?_⟩
    rcases hE e he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      [exact Or.inr ⟨fun v hv hi ↦ h2 v hv ((negOrient_isInput_iff G v e).mp hi),
        fun v hv ho ↦ h1 v hv ((negOrient_isOutput_iff G v e).mp ho)⟩;
       exact Or.inl ⟨fun v hv hi ↦ h2 v hv ((negOrient_isInput_iff G v e).mp hi),
        fun v hv ho ↦ h1 v hv ((negOrient_isOutput_iff G v e).mp ho)⟩]
  exact ⟨fun h ↦ Γ.negOrient_negOrient ▸ fwd h, fwd⟩

/-- Sign-vector characterization: if `Γ` is bipartite, some `σ : V → SignType` in `{±1}` makes
`σ v * Γ.orient v e` constant (`1` or `-1`) on each edge `e ∈ Γ.edges`. -/
theorem IsBipartite.exists_signVec {Γ : OrientedHypergraph V} (h : Γ.IsBipartite) :
    ∃ σ : V → SignType, (∀ v, σ v = 1 ∨ σ v = -1) ∧
      ∀ e ∈ Γ.edges,
        (∀ v ∈ e, σ v * Γ.orient v e = 1) ∨ (∀ v ∈ e, σ v * Γ.orient v e = -1) := by
  classical
  rcases h with ⟨V₁, V₂, _, hD, hE⟩
  let σ : V → SignType := fun v ↦ if v ∈ V₁ then 1 else -1
  refine ⟨σ, fun v ↦ by dsimp [σ]; split_ifs <;> simp, fun e he ↦ ?_⟩
  have hdisj : ∀ v, v ∈ V₂ → v ∉ V₁ := fun v hv hv1 ↦ Set.disjoint_left.mp hD hv1 hv
  rcases hE e he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine Or.inr fun v hv ↦ ?_
    rcases orient_eq_one_or_neg_one_of_mem he hv with hvo | hvi <;>
      [simp [σ, hdisj v (h2 v hv hvo), hvo]; simp [σ, h1 v hv hvi, hvi]]
  · refine Or.inl fun v hv ↦ ?_
    rcases orient_eq_one_or_neg_one_of_mem he hv with hvo | hvi <;>
      [simp [σ, h2 v hv hvo, hvo]; simp [σ, hdisj v (h1 v hv hvi), hvi]]

theorem isBipartite_iff_exists_signVec {Γ : OrientedHypergraph V} :
    Γ.IsBipartite ↔
      ∃ σ : V → SignType, (∀ v, σ v = 1 ∨ σ v = -1) ∧
        ∀ e ∈ Γ.edges,
          (∀ v ∈ e, σ v * Γ.orient v e = 1) ∨ (∀ v ∈ e, σ v * Γ.orient v e = -1) := by
  refine ⟨IsBipartite.exists_signVec, fun ⟨σ, hσ, hE⟩ ↦ ⟨{v | σ v = 1}, {v | σ v = -1},
    by ext v; simpa [Set.mem_union] using hσ v,
    Set.disjoint_left.mpr fun v h1 h2 ↦ absurd (h1.symm.trans h2 : (1 : SignType) = -1) (by decide),
    fun e he ↦ ?_⟩⟩
  rcases hE e he with hpos | hneg
  · refine Or.inr ⟨fun v hv hvi ↦ ?_, fun v hv hvo ↦ ?_⟩
    · have hp := hpos v hv; rw [isInput_iff.mp hvi] at hp
      rcases hσ v with hs | hs <;> [exact absurd (hs ▸ hp) (by decide); exact hs]
    · have hp := hpos v hv; rw [isOutput_iff.mp hvo] at hp; simpa using hp
  · refine Or.inl ⟨fun v hv hvi ↦ ?_, fun v hv hvo ↦ ?_⟩
    · have hn := hneg v hv; rw [isInput_iff.mp hvi] at hn
      rcases hσ v with hs | hs <;> [exact hs; exact absurd (hs ▸ hn) (by decide)]
    · have hn := hneg v hv; rw [isOutput_iff.mp hvo] at hn; simpa using hn

private lemma sign_eq_of_mul_eq {a b s : SignType} (hs : s ≠ 0) (hab : a * s = b * s) :
    a = b := by
  rcases SignType.trichotomy s with h | h | h <;> [simp_all; exact absurd h hs; simp_all]

/-- Co-orientation in one edge and anti-orientation in another obstructs bipartiteness. -/
theorem not_isBipartite_of_isCooriented_of_isAntioriented {Γ : OrientedHypergraph V}
    {u v : V} {e₁ e₂ : Set V} (hc : Γ.IsCooriented u v e₁) (ha : Γ.IsAntioriented u v e₂) :
    ¬ Γ.IsBipartite := by
  intro hb; obtain ⟨σ, hσ, hE⟩ := hb.exists_signVec
  have h1 : σ u = σ v := by
    have hmul : σ u * Γ.orient u e₁ = σ v * Γ.orient v e₁ := by
      rcases hE e₁ hc.mem_edges with h | h <;> rw [h u hc.mem_left, h v hc.mem_right]
    rw [← hc.1] at hmul; exact sign_eq_of_mul_eq hc.2 hmul
  have h2 : σ u = -σ v := by
    have hmul : σ u * Γ.orient u e₂ = σ v * Γ.orient v e₂ := by
      rcases hE e₂ ha.mem_edges with h | h <;> rw [h u ha.mem_left, h v ha.mem_right]
    rw [neg_eq_iff_eq_neg.mp ha.1.symm, mul_neg, ← neg_mul] at hmul
    exact sign_eq_of_mul_eq ha.2 hmul
  rw [h1] at h2; rcases hσ v with hs | hs <;> rw [hs] at h2 <;> exact absurd h2 (by decide)

/-! ### Degrees, connectivity, and finite pair adjacency -/

/-- The set of hyperedges in `Γ.edges` incident to `v`. -/
def incEdges (Γ : OrientedHypergraph V) (v : V) : Set (Set V) := Γ.toHypergraph.incEdges v
lemma incEdges_def (Γ : OrientedHypergraph V) (v : V) :
    Γ.incEdges v = Γ.toHypergraph.incEdges v := rfl
@[simp, grind =] theorem mem_incEdges_iff {Γ : OrientedHypergraph V} {v : V} {e : Set V} :
    e ∈ Γ.incEdges v ↔ e ∈ Γ.edges ∧ v ∈ e := Hypergraph.mem_incEdges_iff
theorem incEdges_subset_edges (Γ : OrientedHypergraph V) (v : V) : Γ.incEdges v ⊆ Γ.edges :=
  fun _ h ↦ h.1

/-- The degree `(Γ.incEdges v).ncard` of a vertex `v` in `Γ`. -/
noncomputable def degree (Γ : OrientedHypergraph V) (v : V) : ℕ := Γ.toHypergraph.degree v
lemma degree_def (Γ : OrientedHypergraph V) (v : V) : Γ.degree v = Γ.toHypergraph.degree v := rfl
theorem degree_eq_ncard (Γ : OrientedHypergraph V) (v : V) :
    Γ.degree v = (Γ.incEdges v).ncard := rfl
@[simp] theorem bot_degree (v : V) : (⊥ : OrientedHypergraph V).degree v = 0 := by
  rw [degree_eq_ncard, incEdges_def, Hypergraph.incEdges_def, toHypergraph_edgeSet, bot_edges]; simp
@[simp] theorem negOrient_degree (Γ : OrientedHypergraph V) (v : V) :
    Γ.negOrient.degree v = Γ.degree v := rfl
@[simp] theorem underlying_degree (Γ : OrientedHypergraph V) (v : V) :
    Γ.underlying.degree v = Γ.degree v := rfl

/-- Two vertices `u` and `v` are reachable in `Γ` if they are reachable in `Γ.toHypergraph`. -/
def VertReachable (Γ : OrientedHypergraph V) (u v : V) : Prop := Γ.toHypergraph.VertReachable u v
lemma vertReachable_def (Γ : OrientedHypergraph V) (u v : V) :
    Γ.VertReachable u v ↔ Γ.toHypergraph.VertReachable u v := Iff.rfl
theorem VertReachable.refl (Γ : OrientedHypergraph V) (u : V) : Γ.VertReachable u u :=
  Hypergraph.VertReachable.refl (Set.mem_univ u)
@[simp] theorem vertReachable_self (Γ : OrientedHypergraph V) (u : V) : Γ.VertReachable u u :=
  VertReachable.refl Γ u
@[symm] theorem VertReachable.symm {Γ : OrientedHypergraph V} {u v : V}
    (h : Γ.VertReachable u v) : Γ.VertReachable v u := Hypergraph.VertReachable.symm h
@[trans] theorem VertReachable.trans {Γ : OrientedHypergraph V} {u v w : V}
    (huv : Γ.VertReachable u v) (hvw : Γ.VertReachable v w) : Γ.VertReachable u w :=
  Hypergraph.VertReachable.trans huv hvw
theorem VertReachable.of_mem_edges {Γ : OrientedHypergraph V} {e : Set V}
    (he : e ∈ Γ.edges) {u v : V} (hu : u ∈ e) (hv : v ∈ e) : Γ.VertReachable u v :=
  Hypergraph.VertReachable.of_mem_edgeSet he hu hv

/-- The connected component of `u` in `Γ`. -/
def componentOf (Γ : OrientedHypergraph V) (u : V) : Set V := Γ.toHypergraph.componentOf u
lemma componentOf_def (Γ : OrientedHypergraph V) (u : V) :
    Γ.componentOf u = Γ.toHypergraph.componentOf u := rfl
@[simp, grind =] theorem mem_componentOf_iff {Γ : OrientedHypergraph V} {u v : V} :
    v ∈ Γ.componentOf u ↔ Γ.VertReachable u v := Hypergraph.mem_componentOf_iff

/-- The set of connected components of `Γ`. -/
def components (Γ : OrientedHypergraph V) : Set (Set V) := Γ.toHypergraph.components
lemma components_def (Γ : OrientedHypergraph V) : Γ.components = Γ.toHypergraph.components := rfl
@[simp, grind =] theorem mem_components_iff {Γ : OrientedHypergraph V} {C : Set V} :
    C ∈ Γ.components ↔ ∃ u : V, Γ.componentOf u = C := by
  simp [components_def, Hypergraph.mem_components_iff, componentOf_def]

/-- The number of connected components of `Γ` (`0` if infinite). -/
noncomputable def componentCount (Γ : OrientedHypergraph V) : ℕ := Γ.toHypergraph.componentCount
lemma componentCount_def (Γ : OrientedHypergraph V) :
    Γ.componentCount = Γ.toHypergraph.componentCount := rfl

/-- An oriented hypergraph `Γ` is *connected* if `V` is nonempty and every pair of vertices is
reachable in `Γ`. -/
def IsConnected (Γ : OrientedHypergraph V) : Prop := Γ.toHypergraph.IsConnected
lemma isConnected_def (Γ : OrientedHypergraph V) : Γ.IsConnected ↔ Γ.toHypergraph.IsConnected :=
  Iff.rfl
theorem isConnected_iff {Γ : OrientedHypergraph V} :
    Γ.IsConnected ↔ Nonempty V ∧ ∀ u v : V, Γ.VertReachable u v := by
  rw [isConnected_def, Hypergraph.isConnected_def, toHypergraph_vertexSet,
    Set.nonempty_iff_univ_nonempty]
  simp only [Set.mem_univ, forall_true_left]; rfl
theorem isConnected_iff_componentCount_eq_one (Γ : OrientedHypergraph V) :
    Γ.IsConnected ↔ Γ.componentCount = 1 :=
  Hypergraph.isConnected_iff_componentCount_eq_one Γ.toHypergraph
@[simp] theorem negOrient_isConnected_iff (Γ : OrientedHypergraph V) :
    Γ.negOrient.IsConnected ↔ Γ.IsConnected := Iff.rfl
@[simp] theorem underlying_isConnected_iff (Γ : OrientedHypergraph V) :
    Γ.underlying.IsConnected ↔ Γ.IsConnected := Iff.rfl

theorem IsConnected.incEdges_nonempty {Γ : OrientedHypergraph V} (hc : Γ.IsConnected)
    (hne : Γ.edges.Nonempty) (hnon : Γ.HasNonemptyEdges) (v : V) : (Γ.incEdges v).Nonempty := by
  obtain ⟨e₀, he₀⟩ := hne; obtain ⟨w, hw⟩ := hnon e₀ he₀
  have hreach := (isConnected_iff.mp hc).2 w v
  rw [vertReachable_def, Hypergraph.vertReachable_def] at hreach
  rcases hreach.2.2.cases_tail with rfl | ⟨u, -, hadj⟩
  · exact ⟨e₀, mem_incEdges_iff.mpr ⟨he₀, hw⟩⟩
  · obtain ⟨-, e, he, -, hv⟩ := hadj; exact ⟨e, mem_incEdges_iff.mpr ⟨he, hv⟩⟩

/-- In a connected oriented hypergraph on a finite type with a nonempty edge, every vertex has
positive degree. -/
theorem IsConnected.forall_degree_pos [Finite V] {Γ : OrientedHypergraph V} (hc : Γ.IsConnected)
    (hne : Γ.edges.Nonempty) (hnon : Γ.HasNonemptyEdges) (v : V) : 0 < Γ.degree v := by
  rw [degree_eq_ncard, Set.ncard_pos ((Set.finite_univ.powerset.subset
    (fun _ h ↦ Set.subset_univ _)).subset (Γ.incEdges_subset_edges v))]
  exact hc.incEdges_nonempty hne hnon v

section Fintype

variable [Fintype V]

/-- For `Γ` on `[Fintype V]`, the finset of hyperedges viewed as `Finset V`. -/
noncomputable def edgeFinset (Γ : OrientedHypergraph V) : Finset (Finset V) := by
  classical exact Finset.univ.filter fun s : Finset V ↦ (s : Set V) ∈ Γ.edges
lemma edgeFinset_def (Γ : OrientedHypergraph V) : Γ.edgeFinset =
    by classical exact Finset.univ.filter fun s : Finset V ↦ (s : Set V) ∈ Γ.edges := rfl
@[simp, grind =] theorem mem_edgeFinset {Γ : OrientedHypergraph V} {s : Finset V} :
    s ∈ Γ.edgeFinset ↔ (s : Set V) ∈ Γ.edges := by classical simp [edgeFinset_def]
@[simp] theorem negOrient_edgeFinset (Γ : OrientedHypergraph V) :
    Γ.negOrient.edgeFinset = Γ.edgeFinset := rfl

/-- The cardinality `#Γ.edgeFinset` equals `Γ.toHypergraph.size`. -/
theorem card_edgeFinset (Γ : OrientedHypergraph V) : #Γ.edgeFinset = Γ.toHypergraph.size := by
  classical
  have hfin : Γ.edges.Finite := Set.finite_univ.powerset.subset fun _ _ ↦ Set.subset_univ _
  rw [Hypergraph.size_def, toHypergraph_edgeSet, Set.ncard_eq_toFinset_card Γ.edges hfin]
  refine Finset.card_bij (fun s _ ↦ (s : Set V))
    (fun s hs ↦ (Set.Finite.mem_toFinset _).mpr (mem_edgeFinset.mp hs))
    (fun _ _ _ _ h ↦ Finset.coe_injective h) (fun e he ↦ ?_)
  exact ⟨(Set.toFinite e).toFinset, mem_edgeFinset.mpr
    (by simpa using (Set.Finite.mem_toFinset _).mp he), by simp⟩

theorem IsUniform.card_eq_of_mem_edgeFinset {Γ : OrientedHypergraph V} {c : ℕ}
    (hu : Γ.IsUniform c) {s : Finset V} (hs : s ∈ Γ.edgeFinset) : #s = c := by
  rw [← Set.ncard_coe_finset s]; exact hu.ncard_eq (mem_edgeFinset.mp hs)

/-- For `Γ` on `[Fintype V]` and `v : V`, the finset of hyperedges containing `v`. -/
noncomputable def incEdgeFinset (Γ : OrientedHypergraph V) (v : V) : Finset (Finset V) := by
  classical exact Γ.edgeFinset.filter fun s ↦ v ∈ s
lemma incEdgeFinset_def (Γ : OrientedHypergraph V) (v : V) :
    Γ.incEdgeFinset v = by classical exact Γ.edgeFinset.filter fun s ↦ v ∈ s := rfl
@[simp, grind =] theorem mem_incEdgeFinset {Γ : OrientedHypergraph V} {v : V} {s : Finset V} :
    s ∈ Γ.incEdgeFinset v ↔ (s : Set V) ∈ Γ.edges ∧ v ∈ s := by classical simp [incEdgeFinset_def]

/-- The cardinality `#(Γ.incEdgeFinset v)` equals `Γ.degree v`. -/
theorem card_incEdgeFinset (Γ : OrientedHypergraph V) (v : V) :
    #(Γ.incEdgeFinset v) = Γ.degree v := by
  classical
  have hfin : (Γ.incEdges v).Finite :=
    (Set.finite_univ.powerset.subset fun _ _ ↦ Set.subset_univ _).subset
      (Γ.incEdges_subset_edges v)
  rw [degree_eq_ncard, Set.ncard_eq_toFinset_card (Γ.incEdges v) hfin]
  refine Finset.card_bij (fun s _ ↦ (s : Set V))
    (fun s hs ↦ (Set.Finite.mem_toFinset _).mpr (by
      rcases mem_incEdgeFinset.mp hs with ⟨he, hv⟩; exact mem_incEdges_iff.mpr ⟨he, hv⟩))
    (fun _ _ _ _ h ↦ Finset.coe_injective h) (fun e he ↦ ?_)
  rcases mem_incEdges_iff.mp ((Set.Finite.mem_toFinset _).mp he) with ⟨heE, hve⟩
  exact ⟨(Set.toFinite e).toFinset, mem_incEdgeFinset.mpr ⟨by simpa using heE, by simpa using hve⟩,
    by simp⟩

/-- **Handshaking identity**: `∑ v : V, Γ.degree v = ∑ e ∈ Γ.edgeFinset, #e`. -/
theorem sum_degree_eq_sum_card (Γ : OrientedHypergraph V) :
    ∑ v : V, Γ.degree v = ∑ e ∈ Γ.edgeFinset, #e := by
  classical
  have hdeg : ∀ v : V, Γ.degree v = ∑ e ∈ Γ.edgeFinset, if v ∈ e then 1 else 0 := fun v ↦ by
    rw [← card_incEdgeFinset, incEdgeFinset_def, Finset.card_filter]
  have hcard : ∀ e ∈ Γ.edgeFinset, #e = ∑ v : V, if v ∈ e then 1 else 0 := fun e _ ↦ by
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [Finset.sum_congr rfl fun v _ ↦ hdeg v, Finset.sum_congr rfl hcard, Finset.sum_comm]

/-- For `c`-uniform `Γ` on `[Fintype V]`, `∑ v : V, Γ.degree v = c * #Γ.edgeFinset`. -/
theorem IsUniform.sum_degree_eq_mul_card {Γ : OrientedHypergraph V} {c : ℕ}
    (hu : Γ.IsUniform c) : ∑ v : V, Γ.degree v = c * #Γ.edgeFinset := by
  rw [sum_degree_eq_sum_card, Finset.sum_congr rfl fun e he ↦ hu.card_eq_of_mem_edgeFinset he,
    Finset.sum_const, smul_eq_mul, mul_comm]

/-- The average vertex degree `(∑ v : V, (Γ.degree v : ℝ)) / Fintype.card V`. -/
noncomputable def avgDegree (Γ : OrientedHypergraph V) : ℝ :=
  (∑ v : V, (Γ.degree v : ℝ)) / (Fintype.card V : ℝ)
lemma avgDegree_def (Γ : OrientedHypergraph V) :
    Γ.avgDegree = (∑ v : V, (Γ.degree v : ℝ)) / (Fintype.card V : ℝ) := rfl
theorem avgDegree_nonneg (Γ : OrientedHypergraph V) : 0 ≤ Γ.avgDegree :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- For `c`-uniform `Γ` on `[Fintype V]`,
`Γ.avgDegree * Fintype.card V = c * #Γ.edgeFinset`. -/
theorem IsUniform.avgDegree_mul_card {Γ : OrientedHypergraph V} {c : ℕ} (hu : Γ.IsUniform c) :
    Γ.avgDegree * (Fintype.card V : ℝ) = (c : ℝ) * (#Γ.edgeFinset : ℝ) := by
  rw [avgDegree_def]
  by_cases hV : (Fintype.card V : ℝ) = 0
  · have hsum : ∑ v : V, Γ.degree v = 0 := by
      have : IsEmpty V := Fintype.card_eq_zero_iff.mp (Nat.cast_eq_zero.mp hV); simp
    rw [hV, mul_zero]; exact_mod_cast (hu.sum_degree_eq_mul_card.symm.trans hsum).symm
  · rw [div_mul_cancel₀ _ hV]; exact_mod_cast hu.sum_degree_eq_mul_card

/-- Number of edges in which `v` and `w` are co-oriented. -/
noncomputable def pairCoorientedCount (Γ : OrientedHypergraph V) (v w : V) : ℕ := by
  classical exact #(Γ.edgeFinset.filter fun e : Finset V ↦ Γ.IsCooriented v w (e : Set V))
lemma pairCoorientedCount_def (Γ : OrientedHypergraph V) (v w : V) : Γ.pairCoorientedCount v w =
    by classical exact #(Γ.edgeFinset.filter fun e : Finset V ↦ Γ.IsCooriented v w (e : Set V)) :=
  rfl
theorem pairCoorientedCount_comm (Γ : OrientedHypergraph V) (v w : V) :
    Γ.pairCoorientedCount v w = Γ.pairCoorientedCount w v := by
  classical simp only [pairCoorientedCount_def, isCooriented_comm]

/-- Number of edges in which `v` and `w` are anti-oriented. -/
noncomputable def pairAntiorientedCount (Γ : OrientedHypergraph V) (v w : V) : ℕ := by
  classical exact #(Γ.edgeFinset.filter fun e : Finset V ↦ Γ.IsAntioriented v w (e : Set V))
lemma pairAntiorientedCount_def (Γ : OrientedHypergraph V) (v w : V) : Γ.pairAntiorientedCount v w =
    by classical exact #(Γ.edgeFinset.filter fun e : Finset V ↦ Γ.IsAntioriented v w (e : Set V)) :=
  rfl
theorem pairAntiorientedCount_comm (Γ : OrientedHypergraph V) (v w : V) :
    Γ.pairAntiorientedCount v w = Γ.pairAntiorientedCount w v := by
  classical simp only [pairAntiorientedCount_def, isAntioriented_comm]

/-- The `(v, w)` entry `A_{v,w}` of the oriented adjacency matrix of `Γ`: `0` when `v = w`, and
`#(anti-oriented edges) - #(co-oriented edges)` when `v ≠ w`. -/
noncomputable def pairAdjCoeff (Γ : OrientedHypergraph V) (v w : V) : ℤ := by
  classical exact if v = w then 0
    else (Γ.pairAntiorientedCount v w : ℤ) - (Γ.pairCoorientedCount v w : ℤ)
lemma pairAdjCoeff_def (Γ : OrientedHypergraph V) (v w : V) : Γ.pairAdjCoeff v w = by
    classical exact if v = w then 0
      else (Γ.pairAntiorientedCount v w : ℤ) - (Γ.pairCoorientedCount v w : ℤ) := rfl
@[simp] theorem pairAdjCoeff_self (Γ : OrientedHypergraph V) (v : V) : Γ.pairAdjCoeff v v = 0 := by
  classical simp [pairAdjCoeff_def]
theorem pairAdjCoeff_of_ne {Γ : OrientedHypergraph V} {v w : V} (h : v ≠ w) :
    Γ.pairAdjCoeff v w = (Γ.pairAntiorientedCount v w : ℤ) - (Γ.pairCoorientedCount v w : ℤ) := by
  classical simp [pairAdjCoeff_def, h]
theorem pairAdjCoeff_comm (Γ : OrientedHypergraph V) (v w : V) :
    Γ.pairAdjCoeff v w = Γ.pairAdjCoeff w v := by
  by_cases h : v = w
  · subst h; simp
  · rw [pairAdjCoeff_of_ne h, pairAdjCoeff_of_ne (Ne.symm h),
      pairAntiorientedCount_comm, pairCoorientedCount_comm]
@[simp] theorem pairAdjCoeff_negOrient (Γ : OrientedHypergraph V) (v w : V) :
    Γ.negOrient.pairAdjCoeff v w = Γ.pairAdjCoeff v w := by
  classical simp only [pairAdjCoeff_def, pairAntiorientedCount_def, pairCoorientedCount_def,
    negOrient_edgeFinset, negOrient_isAntioriented_iff, negOrient_isCooriented_iff]

/-- For distinct `v ≠ w`, `Γ.pairAdjCoeff v w` equals
`- ∑ e ∈ Γ.edgeFinset, orient v e * orient w e`. -/
theorem pairAdjCoeff_eq_neg_sum_orient {Γ : OrientedHypergraph V} {v w : V} (h : v ≠ w) :
    Γ.pairAdjCoeff v w =
      - ∑ e ∈ Γ.edgeFinset, (Γ.orient v (e : Set V) : ℤ) * (Γ.orient w (e : Set V) : ℤ) := by
  classical
  rw [pairAdjCoeff_of_ne h, pairAntiorientedCount_def, pairCoorientedCount_def]
  have hterm : ∀ e ∈ Γ.edgeFinset,
      ((Γ.orient v (e : Set V) : ℤ) * (Γ.orient w (e : Set V) : ℤ)) =
        (if Γ.IsCooriented v w (e : Set V) then (1 : ℤ) else 0) -
        (if Γ.IsAntioriented v w (e : Set V) then (1 : ℤ) else 0) := by
    intro e he; have heE : (e : Set V) ∈ Γ.edges := mem_edgeFinset.mp he
    by_cases hvw : v ∈ (e : Set V) ∧ w ∈ (e : Set V)
    · rcases SignType.trichotomy (Γ.orient v (e : Set V)) with hv1 | hv0 | hv1 <;>
        rcases SignType.trichotomy (Γ.orient w (e : Set V)) with hw1 | hw0 | hw1 <;>
        simp_all [Γ.orient_ne_zero_of_mem heE]
    · by_cases hv : v ∈ (e : Set V)
      · have hw : w ∉ (e : Set V) := fun hw' ↦ hvw ⟨hv, hw'⟩
        simp [Γ.orient_eq_zero_of_notMem hw]
      · simp [Γ.orient_eq_zero_of_notMem hv]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
  exact (neg_sub _ _).symm

/-- In an unoriented hypergraph, for `v ≠ w`, `Γ.pairAdjCoeff v w` is
`- #{e ∈ Γ.edgeFinset | v ∈ e ∧ w ∈ e}`. -/
theorem IsUnoriented.pairAdjCoeff_eq_neg_card_filter [DecidableEq V]
    {Γ : OrientedHypergraph V} (hu : Γ.IsUnoriented) {v w : V} (h : v ≠ w) :
    Γ.pairAdjCoeff v w = - ((#(Γ.edgeFinset.filter fun e ↦ v ∈ e ∧ w ∈ e) : ℕ) : ℤ) := by
  classical
  have hco_mem : ∀ {e : Set V}, e ∈ Γ.edges → v ∈ e → w ∈ e → Γ.IsCooriented v w e := by
    intro e he hv hw; rcases hu with hin | hout
    · have hv1 := (isAllInput_iff_forall_mem.mp hin) _ he v hv
      have hw1 := (isAllInput_iff_forall_mem.mp hin) _ he w hw
      exact ⟨hv1.trans hw1.symm, by rw [hv1]; decide⟩
    · have hv1 := (isAllOutput_iff_forall_mem.mp hout) _ he v hv
      have hw1 := (isAllOutput_iff_forall_mem.mp hout) _ he w hw
      exact ⟨hv1.trans hw1.symm, by rw [hv1]; exact one_ne_zero⟩
  rw [pairAdjCoeff_of_ne h]
  have hanti : Γ.pairAntiorientedCount v w = 0 := by
    rw [pairAntiorientedCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun e _ ha ↦ (hco_mem ha.mem_edges ha.mem_left ha.mem_right).not_isAntioriented ha
  have hco : Γ.pairCoorientedCount v w = #(Γ.edgeFinset.filter fun e ↦ v ∈ e ∧ w ∈ e) := by
    rw [pairCoorientedCount_def]
    refine Finset.card_bij (fun e _ ↦ e) (fun e he ↦ ?_) (fun _ _ _ _ h ↦ h) (fun e he ↦ ?_)
    · rcases Finset.mem_filter.mp he with ⟨heE, hc⟩
      exact Finset.mem_filter.mpr ⟨heE, hc.mem_left, hc.mem_right⟩
    · rcases Finset.mem_filter.mp he with ⟨heE, hv, hw⟩
      exact ⟨e, Finset.mem_filter.mpr ⟨heE, hco_mem (mem_edgeFinset.mp heE) hv hw⟩, rfl⟩
  rw [hanti, hco]; simp

end Fintype

end Core

end OrientedHypergraph

/-! ### Simple graph bridges -/

namespace SimpleGraph

section Bridges

variable {V : Type*}

private lemma pair_mem_graphEdgeSet_iff {G : SimpleGraph V} {u v : V} :
    ({u, v} : Set V) ∈ {e : Set V | ∃ a b, G.Adj a b ∧ e = {a, b}} ↔ G.Adj u v := by
  refine ⟨fun ⟨a, b, hab, hEq⟩ ↦ ?_, fun huv ↦ ⟨u, v, huv, rfl⟩⟩
  have ha : a ∈ ({u, v} : Set V) := hEq ▸ Set.mem_insert a {b}
  have hb : b ∈ ({u, v} : Set V) := hEq ▸ Set.mem_insert_of_mem a (Set.mem_singleton b)
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    first | exact hab | exact hab.symm | exact (hab.ne rfl).elim

private lemma isUniform_graphEdgeSet (G : SimpleGraph V) :
    ∀ e ∈ {e : Set V | ∃ u v, G.Adj u v ∧ e = {u, v}}, e.Finite ∧ e.ncard = 2 := by
  rintro _ ⟨u, v, huv, rfl⟩; exact ⟨(Set.finite_singleton v).insert u, Set.ncard_pair huv.ne⟩

/-- View a simple graph `G : SimpleGraph V` as an all-input `2`-uniform oriented hypergraph. -/
noncomputable def toAllInputOrientedHypergraph (G : SimpleGraph V) : OrientedHypergraph V :=
  OrientedHypergraph.allInputOfEdgeSet {e : Set V | ∃ u v, G.Adj u v ∧ e = {u, v}}
lemma toAllInputOrientedHypergraph_def (G : SimpleGraph V) : G.toAllInputOrientedHypergraph =
    OrientedHypergraph.allInputOfEdgeSet {e : Set V | ∃ u v, G.Adj u v ∧ e = {u, v}} := rfl
@[simp, grind =] theorem pair_mem_toAllInputOrientedHypergraph_edges_iff {G : SimpleGraph V}
    {u v : V} : ({u, v} : Set V) ∈ G.toAllInputOrientedHypergraph.edges ↔ G.Adj u v :=
  pair_mem_graphEdgeSet_iff
theorem toAllInputOrientedHypergraph_isAllInput (G : SimpleGraph V) :
    G.toAllInputOrientedHypergraph.IsAllInput := OrientedHypergraph.allInputOfEdgeSet_isAllInput _
theorem toAllInputOrientedHypergraph_isUniform (G : SimpleGraph V) :
    G.toAllInputOrientedHypergraph.IsUniform 2 :=
  OrientedHypergraph.isUniform_iff.mpr (isUniform_graphEdgeSet G)

/-- View a simple graph `G : SimpleGraph V` as an all-output `2`-uniform oriented hypergraph. -/
noncomputable def toAllOutputOrientedHypergraph (G : SimpleGraph V) : OrientedHypergraph V :=
  OrientedHypergraph.allOutputOfEdgeSet {e : Set V | ∃ u v, G.Adj u v ∧ e = {u, v}}
lemma toAllOutputOrientedHypergraph_def (G : SimpleGraph V) : G.toAllOutputOrientedHypergraph =
    OrientedHypergraph.allOutputOfEdgeSet {e : Set V | ∃ u v, G.Adj u v ∧ e = {u, v}} := rfl
@[simp, grind =] theorem pair_mem_toAllOutputOrientedHypergraph_edges_iff {G : SimpleGraph V}
    {u v : V} : ({u, v} : Set V) ∈ G.toAllOutputOrientedHypergraph.edges ↔ G.Adj u v :=
  pair_mem_graphEdgeSet_iff
theorem toAllOutputOrientedHypergraph_isAllOutput (G : SimpleGraph V) :
    G.toAllOutputOrientedHypergraph.IsAllOutput :=
  OrientedHypergraph.allOutputOfEdgeSet_isAllOutput _
theorem toAllOutputOrientedHypergraph_isUniform (G : SimpleGraph V) :
    G.toAllOutputOrientedHypergraph.IsUniform 2 :=
  OrientedHypergraph.isUniform_iff.mpr (isUniform_graphEdgeSet G)
@[simp] theorem underlying_toAllInputOrientedHypergraph (G : SimpleGraph V) :
    G.toAllInputOrientedHypergraph.underlying = G.toAllOutputOrientedHypergraph :=
  OrientedHypergraph.underlying_allInputOfEdgeSet _

/-- View a simple graph `G : SimpleGraph V` as an oriented hypergraph with one input and one
output per edge, oriented by `WellOrderingRel`. -/
noncomputable def toOrientedHypergraph (G : SimpleGraph V) : OrientedHypergraph V where
  edges := {e : Set V | ∃ u v, G.Adj u v ∧ e = {u, v}}
  orient v e := by
    classical
    exact if e ∈ {e : Set V | ∃ u w, G.Adj u w ∧ e = {u, w}} ∧ v ∈ e then
      if ∃ w ∈ e, WellOrderingRel w v then 1 else -1
    else 0
  orient_ne_zero_iff v e he := by
    classical split_ifs with h h2
    · exact iff_of_true (by decide) h.2
    · exact iff_of_true (by decide) h.2
    · exact iff_of_false (by decide) fun hv ↦ h ⟨he, hv⟩
  orient_of_notMem_edges v e he := by
    classical exact ite_eq_right_iff.mpr fun h ↦ False.elim (he h.1)

lemma toOrientedHypergraph_def (G : SimpleGraph V) :
    G.toOrientedHypergraph.edges = {e : Set V | ∃ u v, G.Adj u v ∧ e = {u, v}} ∧
      ∀ v e, G.toOrientedHypergraph.orient v e = by
        classical
        exact if e ∈ {e : Set V | ∃ u w, G.Adj u w ∧ e = {u, w}} ∧ v ∈ e then
          if ∃ w ∈ e, WellOrderingRel w v then 1 else -1
        else 0 := ⟨rfl, fun _ _ ↦ rfl⟩
@[simp, grind =] theorem pair_mem_toOrientedHypergraph_edges_iff {G : SimpleGraph V} {u v : V} :
    ({u, v} : Set V) ∈ G.toOrientedHypergraph.edges ↔ G.Adj u v := pair_mem_graphEdgeSet_iff
theorem toOrientedHypergraph_isUniform (G : SimpleGraph V) :
    G.toOrientedHypergraph.IsUniform 2 :=
  OrientedHypergraph.isUniform_iff.mpr (isUniform_graphEdgeSet G)
@[simp] theorem underlying_toOrientedHypergraph (G : SimpleGraph V) :
    G.toOrientedHypergraph.underlying = G.toAllOutputOrientedHypergraph := by
  rw [OrientedHypergraph.underlying_eq_allOutputOfEdgeSet]; rfl

/-- If `G.Adj u v` and `WellOrderingRel u v`, then `u` is input and `v` is output in `{u, v}`. -/
theorem toOrientedHypergraph_orient_of_rel {G : SimpleGraph V} {u v : V} (huv : G.Adj u v)
    (hrel : WellOrderingRel u v) :
    G.toOrientedHypergraph.IsInput u {u, v} ∧ G.toOrientedHypergraph.IsOutput v {u, v} := by
  have hedge : ({u, v} : Set V) ∈ {e : Set V | ∃ a b, G.Adj a b ∧ e = {a, b}} :=
    pair_mem_graphEdgeSet_iff.mpr huv
  have hnu : ¬ ∃ w ∈ ({u, v} : Set V), WellOrderingRel w u := by
    rintro ⟨w, (rfl | rfl), hw⟩; exacts [irrefl w hw, asymm hrel hw]
  have hnv : ∃ w ∈ ({u, v} : Set V), WellOrderingRel w v := ⟨u, Set.mem_insert u {v}, hrel⟩
  constructor
  · dsimp only [OrientedHypergraph.IsInput, toOrientedHypergraph]
    rw [ite_eq_left' ⟨hedge, Set.mem_insert u {v}⟩, ite_eq_right' hnu]
  · dsimp only [OrientedHypergraph.IsOutput, toOrientedHypergraph]
    rw [ite_eq_left' ⟨hedge, by simp⟩, ite_eq_left' hnv]

private lemma toOrientedHypergraph_isInput_and_isOutput_unique {G : SimpleGraph V} {u v : V}
    (hu : G.toOrientedHypergraph.IsInput u {u, v})
    (hv : G.toOrientedHypergraph.IsOutput v {u, v}) (x : V) :
    (x ∈ ({u, v} : Set V) → G.toOrientedHypergraph.IsInput x {u, v} → x = u) ∧
      (x ∈ ({u, v} : Set V) → G.toOrientedHypergraph.IsOutput x {u, v} → x = v) := by
  refine ⟨fun hx hxi ↦ ?_, fun hx hxo ↦ ?_⟩
  · rcases hx with rfl | rfl
    · rfl
    · exact absurd ((OrientedHypergraph.isOutput_iff.mp hv).symm.trans
        (OrientedHypergraph.isInput_iff.mp hxi)) (by decide)
  · rcases hx with rfl | rfl
    · exact absurd ((OrientedHypergraph.isInput_iff.mp hu).symm.trans
        (OrientedHypergraph.isOutput_iff.mp hxo)) (by decide)
    · rfl

private lemma toOrientedHypergraph_pair_cases {G : SimpleGraph V} {u v : V} (huv : G.Adj u v) :
    (G.toOrientedHypergraph.IsInput u {u, v} ∧ G.toOrientedHypergraph.IsOutput v {u, v}) ∨
    (G.toOrientedHypergraph.IsInput v {u, v} ∧ G.toOrientedHypergraph.IsOutput u {u, v}) := by
  rcases trichotomous_of WellOrderingRel u v with hlt | heq | hgt
  · exact Or.inl (toOrientedHypergraph_orient_of_rel huv hlt)
  · exact absurd heq huv.ne
  · rw [Set.pair_comm u v]; exact Or.inr (toOrientedHypergraph_orient_of_rel huv.symm hgt)

/-- Every edge of `G.toOrientedHypergraph` has a unique input and a unique output vertex. -/
theorem toOrientedHypergraph_existsUnique_input_output (G : SimpleGraph V) {e : Set V}
    (he : e ∈ G.toOrientedHypergraph.edges) :
    (∃! v ∈ e, G.toOrientedHypergraph.IsInput v e) ∧
      (∃! v ∈ e, G.toOrientedHypergraph.IsOutput v e) := by
  obtain ⟨u, v, huv, rfl⟩ := he
  rcases toOrientedHypergraph_pair_cases huv with ⟨hu, hv⟩ | ⟨hv, hu⟩
  · exact ⟨⟨u, ⟨Set.mem_insert u {v}, hu⟩, fun x hx ↦
        (toOrientedHypergraph_isInput_and_isOutput_unique hu hv x).1 hx.1 hx.2⟩,
      ⟨v, ⟨by simp, hv⟩, fun x hx ↦
        (toOrientedHypergraph_isInput_and_isOutput_unique hu hv x).2 hx.1 hx.2⟩⟩
  · have hq := toOrientedHypergraph_isInput_and_isOutput_unique
      (Set.pair_comm u v ▸ hv) (Set.pair_comm u v ▸ hu)
    exact ⟨⟨v, ⟨by simp, hv⟩, fun x hx ↦
        (hq x).1 (Set.pair_comm u v ▸ hx.1) (Set.pair_comm u v ▸ hx.2)⟩,
      ⟨u, ⟨Set.mem_insert u {v}, hu⟩, fun x hx ↦
        (hq x).2 (Set.pair_comm u v ▸ hx.1) (Set.pair_comm u v ▸ hx.2)⟩⟩

/-- Every adjacent pair `G.Adj u v` is anti-oriented in `{u, v}` inside
`G.toOrientedHypergraph`. -/
theorem toOrientedHypergraph_isAntioriented_of_adj {G : SimpleGraph V} {u v : V}
    (huv : G.Adj u v) : G.toOrientedHypergraph.IsAntioriented u v {u, v} := by
  rcases toOrientedHypergraph_pair_cases huv with ⟨hu, hv⟩ | ⟨hv, hu⟩ <;>
    simp_all [OrientedHypergraph.isInput_iff, OrientedHypergraph.isOutput_iff]

private lemma bipartite_edge_of_pair {G : SimpleGraph V} {s t : Set V} (ht : t ⊆ sᶜ)
    {u v : V} (hu : G.toOrientedHypergraph.IsInput u {u, v})
    (hv : G.toOrientedHypergraph.IsOutput v {u, v}) (hadj : u ∈ s ∧ v ∈ t ∨ u ∈ t ∧ v ∈ s) :
    ((∀ x ∈ ({u, v} : Set V), G.toOrientedHypergraph.IsInput x {u, v} → x ∈ s) ∧
      (∀ x ∈ ({u, v} : Set V), G.toOrientedHypergraph.IsOutput x {u, v} → x ∈ sᶜ)) ∨
    ((∀ x ∈ ({u, v} : Set V), G.toOrientedHypergraph.IsInput x {u, v} → x ∈ sᶜ) ∧
      (∀ x ∈ ({u, v} : Set V), G.toOrientedHypergraph.IsOutput x {u, v} → x ∈ s)) := by
  have hq := toOrientedHypergraph_isInput_and_isOutput_unique hu hv
  rcases hadj with ⟨hus, hvt⟩ | ⟨hut, hvs⟩
  · exact Or.inl ⟨fun x hx hxi ↦ (hq x).1 hx hxi ▸ hus, fun x hx hxo ↦ (hq x).2 hx hxo ▸ ht hvt⟩
  · exact Or.inr ⟨fun x hx hxi ↦ (hq x).1 hx hxi ▸ ht hut, fun x hx hxo ↦ (hq x).2 hx hxo ▸ hvs⟩

/-- `G.toOrientedHypergraph` is bipartite as an oriented hypergraph if and only if `G` is a
bipartite simple graph. -/
theorem toOrientedHypergraph_isBipartite_iff (G : SimpleGraph V) :
    G.toOrientedHypergraph.IsBipartite ↔ G.IsBipartite := by
  rw [OrientedHypergraph.isBipartite_def, SimpleGraph.isBipartite_iff_exists_isBipartiteWith]
  constructor
  · rintro ⟨V₁, V₂, _, hD, hE⟩; refine ⟨V₁, V₂, hD, fun u v huv ↦ ?_⟩
    have hedge : ({u, v} : Set V) ∈ G.toOrientedHypergraph.edges :=
      pair_mem_toOrientedHypergraph_edges_iff.mpr huv
    rcases toOrientedHypergraph_pair_cases huv with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · rcases hE {u, v} hedge with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        [exact Or.inl ⟨h1 u (Set.mem_insert u {v}) hu, h2 v (by simp) hv⟩;
         exact Or.inr ⟨h1 u (Set.mem_insert u {v}) hu, h2 v (by simp) hv⟩]
    · rcases hE {u, v} hedge with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        [exact Or.inr ⟨h2 u (Set.mem_insert u {v}) hu, h1 v (by simp) hv⟩;
         exact Or.inl ⟨h2 u (Set.mem_insert u {v}) hu, h1 v (by simp) hv⟩]
  · rintro ⟨s, t, hst, hadj⟩
    refine ⟨s, sᶜ, Set.union_compl_self s, disjoint_compl_right, fun e he ↦ ?_⟩
    obtain ⟨u, v, huv, rfl⟩ := he
    rcases toOrientedHypergraph_pair_cases huv with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · exact bipartite_edge_of_pair hst.subset_compl_left hu hv (hadj huv)
    · simpa only [Set.pair_comm v u] using bipartite_edge_of_pair hst.subset_compl_left
        (Set.pair_comm u v ▸ hv) (Set.pair_comm u v ▸ hu) (hadj huv.symm)

/-- The vertex degree of `v` in `G.toOrientedHypergraph` equals `G.degree v`. -/
theorem toOrientedHypergraph_degree_eq [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : G.toOrientedHypergraph.degree v = G.degree v := by
  classical
  rw [← G.toOrientedHypergraph.card_incEdgeFinset v, ← G.card_neighborFinset_eq_degree]
  refine Eq.symm (Finset.card_bij (fun w _ ↦ ({v, w} : Finset V)) (fun w hw ↦ ?_)
    (fun w₁ hw₁ w₂ hw₂ hEq ↦ ?_) (fun s hs ↦ ?_))
  · rw [OrientedHypergraph.mem_incEdgeFinset, Finset.coe_pair]
    exact ⟨pair_mem_toOrientedHypergraph_edges_iff.mpr ((G.mem_neighborFinset v w).mp hw), by simp⟩
  · have h1 : w₁ ≠ v := ((G.mem_neighborFinset v w₁).mp hw₁).ne.symm
    rcases Finset.mem_insert.mp (hEq ▸ (by simp : w₁ ∈ ({v, w₁} : Finset V))) with rfl | hw12
    · exact absurd rfl h1
    · exact Finset.mem_singleton.mp hw12
  · rw [OrientedHypergraph.mem_incEdgeFinset] at hs
    obtain ⟨⟨a, b, hab, hEq⟩, hvs⟩ := hs
    rcases (hEq ▸ Finset.mem_coe.mpr hvs : v ∈ ({a, b} : Set V)) with rfl | rfl
    · exact ⟨b, (G.mem_neighborFinset v b).mpr hab, Finset.coe_injective (by simpa using hEq.symm)⟩
    · exact ⟨a, (G.mem_neighborFinset v a).mpr hab.symm,
        Finset.coe_injective (by simpa [Set.pair_comm] using hEq.symm)⟩

private lemma pair_mem_antioriented_cases {G : SimpleGraph V} {v w : V} {s : Finset V}
    (ha : G.toOrientedHypergraph.IsAntioriented v w (s : Set V)) :
    (v ≠ w → (s : Set V) = {v, w}) ∧ G.Adj v w := by
  obtain ⟨a, b, hab, hEq⟩ := ha.mem_edges
  have hvab : v ∈ ({a, b} : Set V) := by rw [← hEq]; exact ha.mem_left
  have hwab : w ∈ ({a, b} : Set V) := by rw [← hEq]; exact ha.mem_right
  have hne : v ≠ w := fun heq ↦ absurd (SignType.self_eq_neg_iff.mp (heq ▸ ha.1)) (heq ▸ ha.2)
  refine ⟨fun _ ↦ ?_, ?_⟩
  · rw [hEq]; rcases hvab with rfl | rfl <;> rcases hwab with rfl | rfl <;>
      first | exact absurd rfl hne | rfl | exact Set.pair_comm w v
  · rcases hvab with rfl | rfl <;> rcases hwab with rfl | rfl <;>
      first | exact absurd rfl hne | exact hab | exact hab.symm

/-- In `G.toOrientedHypergraph`, `pairAdjCoeff v w` equals `1` if `G.Adj v w` and `0` otherwise. -/
theorem toOrientedHypergraph_pairAdjCoeff_eq [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v w : V) :
    G.toOrientedHypergraph.pairAdjCoeff v w = if G.Adj v w then 1 else 0 := by
  classical
  by_cases hvw : v = w
  · subst hvw; simp
  · rw [OrientedHypergraph.pairAdjCoeff_of_ne hvw]
    have hco0 : G.toOrientedHypergraph.pairCoorientedCount v w = 0 := by
      rw [OrientedHypergraph.pairCoorientedCount_def, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      intro s _ hc
      obtain ⟨⟨_, _, hu₁u⟩, ⟨_, _, hu₂u⟩⟩ :=
        G.toOrientedHypergraph_existsUnique_input_output hc.mem_edges
      rcases OrientedHypergraph.isOutput_or_isInput_of_mem hc.mem_edges hc.mem_left with hvo | hvi
      · have hwo : G.toOrientedHypergraph.IsOutput w (s : Set V) :=
          by rw [OrientedHypergraph.isOutput_iff, ← hc.1]; exact hvo
        exact hvw ((hu₂u v ⟨hc.mem_left, hvo⟩).trans (hu₂u w ⟨hc.mem_right, hwo⟩).symm)
      · have hwi : G.toOrientedHypergraph.IsInput w (s : Set V) :=
          by rw [OrientedHypergraph.isInput_iff, ← hc.1]; exact hvi
        exact hvw ((hu₁u v ⟨hc.mem_left, hvi⟩).trans (hu₁u w ⟨hc.mem_right, hwi⟩).symm)
    by_cases hadj : G.Adj v w
    · have hfilt : (G.toOrientedHypergraph.edgeFinset.filter
          fun s : Finset V ↦ G.toOrientedHypergraph.IsAntioriented v w (s : Set V)) =
            {({v, w} : Finset V)} := by
        ext s; simp only [Finset.mem_filter, Finset.mem_singleton]
        refine ⟨fun ⟨_, ha⟩ ↦ Finset.coe_injective (by
            rw [Finset.coe_pair]; exact (pair_mem_antioriented_cases ha).1 hvw), fun hs ↦ ?_⟩
        rw [hs, OrientedHypergraph.mem_edgeFinset, Finset.coe_pair]
        exact ⟨pair_mem_toOrientedHypergraph_edges_iff.mpr hadj,
          G.toOrientedHypergraph_isAntioriented_of_adj hadj⟩
      rw [OrientedHypergraph.pairAntiorientedCount_def, hfilt, Finset.card_singleton, hco0]
      simp [hadj]
    · have hanti0 : G.toOrientedHypergraph.pairAntiorientedCount v w = 0 := by
        rw [OrientedHypergraph.pairAntiorientedCount_def, Finset.card_eq_zero,
          Finset.filter_eq_empty_iff]
        exact fun s _ ha ↦ hadj (pair_mem_antioriented_cases ha).2
      rw [hanti0, hco0]; simp [hadj]

end Bridges

end SimpleGraph

namespace OrientedHypergraph

/-! ### Standard hypergraph families -/

section Hyperflower

/-- The `j`-th petal edge finset of the `c`-uniform hyperflower `H^c_{p,k}`. -/
def hyperflowerEdgeFinset (c p k : ℕ) (j : Fin p) :
    Finset (Fin k ⊕ (Fin p × Fin (c - k))) :=
  (Finset.univ.image Sum.inl) ∪ (Finset.univ.image fun m : Fin (c - k) ↦ Sum.inr (j, m))

@[simp] theorem mem_hyperflowerEdgeFinset_inl (c p k : ℕ) (j : Fin p) (i : Fin k) :
    Sum.inl i ∈ hyperflowerEdgeFinset c p k j := by simp [hyperflowerEdgeFinset]
@[simp, grind =] theorem mem_hyperflowerEdgeFinset_inr (c p k : ℕ) (j j' : Fin p)
    (m : Fin (c - k)) : Sum.inr (j', m) ∈ hyperflowerEdgeFinset c p k j ↔ j' = j := by
  simp [hyperflowerEdgeFinset, eq_comm]

/-- Each petal of `H^c_{p,k}` has cardinality `c` when `k ≤ c`. -/
theorem card_hyperflowerEdgeFinset {c : ℕ} (p : ℕ) {k : ℕ} (hkc : k ≤ c) (j : Fin p) :
    #(hyperflowerEdgeFinset c p k j) = c := by
  have hdisj : Disjoint (Finset.univ.image (Sum.inl : Fin k → Fin k ⊕ (Fin p × Fin (c - k))))
      (Finset.univ.image fun m : Fin (c - k) ↦ Sum.inr (j, m)) := by
    rw [Finset.disjoint_left]; simp
  rw [hyperflowerEdgeFinset, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inr.inj h)).2),
    Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]; omega

/-- Distinct petal indices yield distinct petal sets when `k < c`. -/
theorem hyperflowerEdgeFinset_injective {c : ℕ} (p : ℕ) {k : ℕ} (hkc : k < c) :
    Function.Injective
      (fun j : Fin p ↦ (hyperflowerEdgeFinset c p k j : Set (Fin k ⊕ (Fin p × Fin (c - k))))) := by
  intro j₁ j₂ hEq; dsimp only at hEq
  let m₀ : Fin (c - k) := ⟨0, Nat.sub_pos_of_lt hkc⟩
  have hmem : Sum.inr (j₁, m₀) ∈
      (hyperflowerEdgeFinset c p k j₂ : Set (Fin k ⊕ (Fin p × Fin (c - k)))) := by
    rw [← hEq]; exact Finset.mem_coe.mpr ((mem_hyperflowerEdgeFinset_inr c p k j₁ j₁ m₀).mpr rfl)
  exact (mem_hyperflowerEdgeFinset_inr c p k j₂ j₁ m₀).mp (Finset.mem_coe.mp hmem)

/-- The all-inputs `c`-uniform *hyperflower* `H^c_{p,k}` with `p` petals sharing `k` central
vertices. -/
noncomputable def hyperflower (c p k : ℕ) :
    OrientedHypergraph (Fin k ⊕ (Fin p × Fin (c - k))) :=
  allInputOfEdgeSet (Set.range fun j : Fin p ↦ (hyperflowerEdgeFinset c p k j : Set _))
lemma hyperflower_def (c p k : ℕ) : hyperflower c p k =
    allInputOfEdgeSet (Set.range fun j : Fin p ↦ (hyperflowerEdgeFinset c p k j : Set _)) := rfl
@[simp, grind =] theorem hyperflower_edges (c p k : ℕ) : (hyperflower c p k).edges =
    Set.range fun j : Fin p ↦ (hyperflowerEdgeFinset c p k j : Set _) := rfl
/-- The hyperflower `hyperflower c p k` is all-input. -/
theorem hyperflower_isAllInput (c p k : ℕ) : (hyperflower c p k).IsAllInput :=
  allInputOfEdgeSet_isAllInput _
/-- When `k ≤ c`, `hyperflower c p k` is `c`-uniform. -/
theorem hyperflower_isUniform {c : ℕ} (p : ℕ) {k : ℕ} (hkc : k ≤ c) :
    (hyperflower c p k).IsUniform c := by
  rw [isUniform_iff]; rintro _ ⟨j, rfl⟩
  exact ⟨(hyperflowerEdgeFinset c p k j).finite_toSet,
    by rw [Set.ncard_coe_finset, card_hyperflowerEdgeFinset p hkc j]⟩
/-- When `1 ≤ c`, `hyperflower c p k` has nonempty edges. -/
theorem hyperflower_hasNonemptyEdges {c : ℕ} (hc : 1 ≤ c) (p k : ℕ) :
    (hyperflower c p k).HasNonemptyEdges := by
  rw [hasNonemptyEdges_iff]; rintro _ ⟨j, rfl⟩
  by_cases hk : 0 < k
  · exact ⟨Sum.inl ⟨0, hk⟩, Finset.mem_coe.mpr (mem_hyperflowerEdgeFinset_inl c p k j ⟨0, hk⟩)⟩
  · have hck : 0 < c - k := by omega
    exact ⟨Sum.inr (j, ⟨0, hck⟩),
      Finset.mem_coe.mpr ((mem_hyperflowerEdgeFinset_inr c p k j j ⟨0, hck⟩).mpr rfl)⟩
/-- When `k < c`, `hyperflower c p k` has exactly `p` hyperedges. -/
theorem card_edgeFinset_hyperflower {c : ℕ} (p : ℕ) {k : ℕ} (hkc : k < c) :
    #(hyperflower c p k).edgeFinset = p := by
  rw [card_edgeFinset, Hypergraph.size_def, toHypergraph_edgeSet, hyperflower_edges,
    Set.ncard_range_of_injective (hyperflowerEdgeFinset_injective p hkc),
    Nat.card_eq_fintype_card, Fintype.card_fin]
/-- When `1 ≤ k` and `1 ≤ p`, `hyperflower c p k` is connected. -/
theorem isConnected_hyperflower (c : ℕ) {p k : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ p) :
    (hyperflower c p k).IsConnected := by
  let v₀ : Fin k ⊕ (Fin p × Fin (c - k)) := Sum.inl ⟨0, hk⟩
  let j₀ : Fin p := ⟨0, hp⟩
  have hreach₀ : ∀ u, (hyperflower c p k).VertReachable v₀ u := by
    rintro (i | ⟨j, m⟩)
    · exact VertReachable.of_mem_edges (by simp : (hyperflowerEdgeFinset c p k j₀ : Set _) ∈ _)
        (Finset.mem_coe.mpr (mem_hyperflowerEdgeFinset_inl c p k j₀ ⟨0, hk⟩))
        (Finset.mem_coe.mpr (mem_hyperflowerEdgeFinset_inl c p k j₀ i))
    · exact VertReachable.of_mem_edges (by simp : (hyperflowerEdgeFinset c p k j : Set _) ∈ _)
        (Finset.mem_coe.mpr (mem_hyperflowerEdgeFinset_inl c p k j ⟨0, hk⟩))
        (Finset.mem_coe.mpr ((mem_hyperflowerEdgeFinset_inr c p k j j m).mpr rfl))
  rw [isConnected_iff]; exact ⟨⟨v₀⟩, fun u v ↦ (hreach₀ u).symm.trans (hreach₀ v)⟩
/-- When `k < c`, every central vertex `Sum.inl i` of `hyperflower c p k` has degree `p`. -/
theorem degree_hyperflower_inl {c : ℕ} (p : ℕ) {k : ℕ} (hkc : k < c) (i : Fin k) :
    (hyperflower c p k).degree (Sum.inl i) = p := by
  have hinc : (hyperflower c p k).incEdges (Sum.inl i) =
      Set.range fun j : Fin p ↦ (hyperflowerEdgeFinset c p k j : Set _) := by
    ext e; simp only [mem_incEdges_iff, hyperflower_edges, Set.mem_range, and_iff_left_iff_imp]
    rintro ⟨j, rfl⟩; exact Finset.mem_coe.mpr (mem_hyperflowerEdgeFinset_inl c p k j i)
  rw [degree_eq_ncard, hinc,
    Set.ncard_range_of_injective (hyperflowerEdgeFinset_injective p hkc),
    Nat.card_eq_fintype_card, Fintype.card_fin]
/-- Every petal vertex `Sum.inr (j, m)` of `hyperflower c p k` has degree `1`. -/
theorem degree_hyperflower_inr (c p k : ℕ) (j : Fin p) (m : Fin (c - k)) :
    (hyperflower c p k).degree (Sum.inr (j, m)) = 1 := by
  have hinc : (hyperflower c p k).incEdges (Sum.inr (j, m)) =
      {(hyperflowerEdgeFinset c p k j : Set _)} := by
    ext e; simp only [mem_incEdges_iff, hyperflower_edges, Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨j', rfl⟩, hm⟩
      rw [(mem_hyperflowerEdgeFinset_inr c p k j' j m).mp (Finset.mem_coe.mp hm)]
    · rintro rfl
      exact ⟨⟨j, rfl⟩, Finset.mem_coe.mpr ((mem_hyperflowerEdgeFinset_inr c p k j j m).mpr rfl)⟩
  rw [degree_eq_ncard, hinc, Set.ncard_singleton]

end Hyperflower

section CompletePartite

/-- The all-inputs *complete `k`-partite `c`-uniform hypergraph* `Γ^c_{s_0,...,s_{k-1}}`. -/
noncomputable def completePartiteUniform (c : ℕ) {k : ℕ} (s : Fin k → ℕ) :
    OrientedHypergraph (Σ i : Fin k, Fin (s i)) :=
  allInputOfEdgeSet {e : Set (Σ i : Fin k, Fin (s i)) | e.ncard = c ∧ Set.InjOn Sigma.fst e}

lemma completePartiteUniform_def (c : ℕ) {k : ℕ} (s : Fin k → ℕ) :
    completePartiteUniform c s = allInputOfEdgeSet
      {e : Set (Σ i : Fin k, Fin (s i)) | e.ncard = c ∧ Set.InjOn Sigma.fst e} := rfl
@[simp, grind =] theorem mem_completePartiteUniform_edges_iff {c : ℕ} {k : ℕ} {s : Fin k → ℕ}
    {e : Set (Σ i : Fin k, Fin (s i))} :
    e ∈ (completePartiteUniform c s).edges ↔ e.ncard = c ∧ Set.InjOn Sigma.fst e := Iff.rfl
/-- `completePartiteUniform c s` is all-input. -/
theorem completePartiteUniform_isAllInput (c : ℕ) {k : ℕ} (s : Fin k → ℕ) :
    (completePartiteUniform c s).IsAllInput := allInputOfEdgeSet_isAllInput _
/-- `completePartiteUniform c s` is `c`-uniform. -/
theorem completePartiteUniform_isUniform (c : ℕ) {k : ℕ} (s : Fin k → ℕ) :
    (completePartiteUniform c s).IsUniform c := by
  rw [isUniform_iff]
  exact fun e he ↦ ⟨Set.toFinite e, (mem_completePartiteUniform_edges_iff.mp he).1⟩
/-- When `1 ≤ c`, `completePartiteUniform c s` has nonempty edges. -/
theorem completePartiteUniform_hasNonemptyEdges {c : ℕ} (hc : 1 ≤ c) {k : ℕ} (s : Fin k → ℕ) :
    (completePartiteUniform c s).HasNonemptyEdges :=
  (completePartiteUniform_isUniform c s).hasNonemptyEdges hc
/-- When `c ≤ k` and every part has size `≥ 1`, `completePartiteUniform c s` has an edge. -/
theorem completePartiteUniform_edges_nonempty {c k : ℕ} (hck : c ≤ k) {s : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) : (completePartiteUniform c s).edges.Nonempty := by
  let f : Fin c → Σ i : Fin k, Fin (s i) := fun j ↦ ⟨j.castLE hck, ⟨0, hs _⟩⟩
  have hfinj : Function.Injective f := fun j₁ j₂ h ↦ Fin.ext (by
    simpa [f, Fin.val_castLE] using congrArg Fin.val (congrArg Sigma.fst h))
  refine ⟨(Finset.univ.image f : Set _), ?_⟩
  rw [mem_completePartiteUniform_edges_iff]
  refine ⟨by rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ hfinj,
    Finset.card_univ, Fintype.card_fin], fun x hx y hy hfst ↦ ?_⟩
  obtain ⟨j₁, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
  obtain ⟨j₂, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
  have hj : j₁ = j₂ := Fin.ext (by simpa [f, Fin.val_castLE] using congrArg Fin.val hfst)
  rw [hj]

private lemma vertReachable_completePartiteUniform_of_ne {c k : ℕ} (hc : 2 ≤ c) (hck : c ≤ k)
    {s : Fin k → ℕ} (hs : ∀ i, 1 ≤ s i) {u v : Σ i : Fin k, Fin (s i)} (hne : u.1 ≠ v.1) :
    (completePartiteUniform c s).VertReachable u v := by
  classical
  have hcard : c - 2 ≤ #((Finset.univ : Finset (Fin k)) \ {u.1, v.1}) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hne]; omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcard
  have huT : u.1 ∉ T := fun h ↦ by have hs1 := hTsub h; simp at hs1
  have hvT : v.1 ∉ T := fun h ↦ by have hs1 := hTsub h; simp at hs1
  let I : Finset (Fin k) := insert u.1 (insert v.1 T)
  have hIcard : #I = c := by
    rw [Finset.card_insert_of_notMem (by simp [hne, huT]), Finset.card_insert_of_notMem hvT,
      hTcard]; omega
  let g : Fin k → Σ i : Fin k, Fin (s i) := fun i ↦
    if hi : i = u.1 then ⟨i, hi.symm ▸ u.2⟩
    else if hi' : i = v.1 then ⟨i, hi'.symm ▸ v.2⟩ else ⟨i, ⟨0, hs i⟩⟩
  have hgfst : ∀ i, (g i).1 = i := fun i ↦ by dsimp [g]; split_ifs <;> rfl
  have hginj : Function.Injective g := fun i₁ i₂ h ↦
    (hgfst i₁).symm.trans ((congrArg Sigma.fst h).trans (hgfst i₂))
  have hedge : (I.image g : Set (Σ i : Fin k, Fin (s i))) ∈ (completePartiteUniform c s).edges := by
    rw [mem_completePartiteUniform_edges_iff]
    refine ⟨by rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ hginj, hIcard],
      fun x hx y hy hfst ↦ ?_⟩
    obtain ⟨i₁, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨i₂, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    rw [hgfst i₁, hgfst i₂] at hfst; rw [hfst]
  exact VertReachable.of_mem_edges hedge
    (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨u.1, by simp [I], by simp [g]⟩))
    (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨v.1, by simp [I], by simp [g, hne.symm]⟩))

/-- When `2 ≤ c ≤ k` and every part is nonempty, `completePartiteUniform c s` is connected. -/
theorem completePartiteUniform_isConnected {c k : ℕ} (hc : 2 ≤ c) (hck : c ≤ k) {s : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) : (completePartiteUniform c s).IsConnected := by
  have hk0 : 0 < k := by omega
  rw [isConnected_iff]; refine ⟨⟨⟨⟨0, hk0⟩, ⟨0, hs ⟨0, hk0⟩⟩⟩⟩, fun u v ↦ ?_⟩
  by_cases huv : u.1 = v.1
  · obtain ⟨j, hju⟩ : ∃ j : Fin k, j ≠ u.1 := by
      by_contra h; push Not at h
      have h01 : (0 : ℕ) = 1 := congrArg Fin.val ((h ⟨0, hk0⟩).trans (h ⟨1, by omega⟩).symm)
      omega
    let w : Σ i : Fin k, Fin (s i) := ⟨j, ⟨0, hs j⟩⟩
    exact (vertReachable_completePartiteUniform_of_ne (u := u) (v := w) hc hck hs hju.symm).trans
      (vertReachable_completePartiteUniform_of_ne (u := w) (v := v) hc hck hs (huv ▸ hju))
  · exact vertReachable_completePartiteUniform_of_ne hc hck hs huv

/-- The all-inputs *complete `k`-partite `c`-uniform equipartite hypergraph* `Γ^c(s, k)`. -/
noncomputable def completeEquipartiteUniform (c s k : ℕ) :
    OrientedHypergraph (Σ _ : Fin k, Fin s) :=
  completePartiteUniform c (fun _ : Fin k ↦ s)
lemma completeEquipartiteUniform_def (c s k : ℕ) :
    completeEquipartiteUniform c s k = completePartiteUniform c (fun _ : Fin k ↦ s) := rfl
/-- `completeEquipartiteUniform c s k` is all-input. -/
theorem completeEquipartiteUniform_isAllInput (c s k : ℕ) :
    (completeEquipartiteUniform c s k).IsAllInput := completePartiteUniform_isAllInput c _
/-- `completeEquipartiteUniform c s k` is `c`-uniform. -/
theorem completeEquipartiteUniform_isUniform (c s k : ℕ) :
    (completeEquipartiteUniform c s k).IsUniform c := completePartiteUniform_isUniform c _
/-- When `1 ≤ c`, `completeEquipartiteUniform c s k` has nonempty edges. -/
theorem completeEquipartiteUniform_hasNonemptyEdges {c : ℕ} (hc : 1 ≤ c) (s k : ℕ) :
    (completeEquipartiteUniform c s k).HasNonemptyEdges :=
  completePartiteUniform_hasNonemptyEdges hc _
/-- When `c ≤ k` and `1 ≤ s`, `completeEquipartiteUniform c s k` has at least one edge. -/
theorem completeEquipartiteUniform_edges_nonempty {c s k : ℕ} (hck : c ≤ k) (hs : 1 ≤ s) :
    (completeEquipartiteUniform c s k).edges.Nonempty :=
  completePartiteUniform_edges_nonempty hck fun _ ↦ hs
/-- When `2 ≤ c ≤ k` and `1 ≤ s`, `completeEquipartiteUniform c s k` is connected. -/
theorem completeEquipartiteUniform_isConnected {c s k : ℕ} (hc : 2 ≤ c) (hck : c ≤ k)
    (hs : 1 ≤ s) : (completeEquipartiteUniform c s k).IsConnected :=
  completePartiteUniform_isConnected hc hck fun _ ↦ hs

private lemma card_fiber_equipartite {c k s : ℕ} (hc : 1 ≤ c) (v : Σ _ : Fin k, Fin s)
    {T : Finset (Fin k)} (hTsub : T ⊆ Finset.univ.erase v.1) (hTcard : #T = c - 1) :
    #((completeEquipartiteUniform c s k).incEdgeFinset v |>.filter
      fun e ↦ (e.erase v).image Sigma.fst = T) = s ^ (c - 1) := by
  classical
  have hcard : #(Finset.univ : Finset (↥T → Fin s)) = s ^ (c - 1) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, hTcard]
  have hvnot : ∀ (g : ↥T → Fin s),
      v ∉ T.attach.image fun i ↦ (⟨i.val, g i⟩ : Σ _ : Fin k, Fin s) := fun g h ↦ by
    obtain ⟨⟨i, hi⟩, _, heq⟩ := Finset.mem_image.mp h
    exact (Finset.mem_erase.mp (hTsub ((congrArg Sigma.fst heq : i = v.1) ▸ hi))).1 rfl
  rw [← hcard]
  refine Eq.symm (Finset.card_bij
    (fun (g : ↥T → Fin s) _ ↦ insert v (T.attach.image fun i ↦ ⟨i.val, g i⟩))
    (fun g _ ↦ ?_) (fun g₁ _ g₂ _ hEq ↦ ?_) (fun e he ↦ ?_))
  · have hefinj : Function.Injective (fun i : ↥T ↦ (⟨i.val, g i⟩ : Σ _ : Fin k, Fin s)) :=
      fun _ _ h ↦ Subtype.ext (congrArg Sigma.fst h)
    rw [Finset.mem_filter, mem_incEdgeFinset, completeEquipartiteUniform_def,
      mem_completePartiteUniform_edges_iff, Set.ncard_coe_finset]
    refine ⟨⟨⟨by rw [Finset.card_insert_of_notMem (hvnot g),
        Finset.card_image_of_injective _ hefinj, Finset.card_attach, hTcard]; omega, ?_⟩,
      Finset.mem_insert_self _ _⟩, ?_⟩
    · intro x hx y hy hfst
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hx' <;>
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hy'
      · rfl
      · rcases Finset.mem_image.mp hy' with ⟨⟨i, hi⟩, _, rfl⟩
        exact absurd hfst.symm (Finset.mem_erase.mp (hTsub hi)).1
      · rcases Finset.mem_image.mp hx' with ⟨⟨i, hi⟩, _, rfl⟩
        exact absurd hfst (Finset.mem_erase.mp (hTsub hi)).1
      · rcases Finset.mem_image.mp hx' with ⟨⟨i₁, _⟩, _, rfl⟩
        rcases Finset.mem_image.mp hy' with ⟨⟨i₂, _⟩, _, rfl⟩
        have h12 : i₁ = i₂ := hfst; subst h12; rfl
    · rw [Finset.erase_insert (hvnot g), Finset.image_image]
      ext i; simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      exact ⟨fun ⟨a, ha, hEq⟩ ↦ hEq ▸ ha, fun hi ↦ ⟨i, hi, rfl⟩⟩
  · have hImg := congrArg (·.erase v) hEq
    rw [Finset.erase_insert (hvnot g₁), Finset.erase_insert (hvnot g₂)] at hImg
    funext ⟨i, hi⟩
    have hmem : (⟨i, g₁ ⟨i, hi⟩⟩ : Σ _ : Fin k, Fin s) ∈ T.attach.image fun j ↦ ⟨j.val, g₂ j⟩ :=
      hImg ▸ Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩
    rcases Finset.mem_image.mp hmem with ⟨⟨j, hj⟩, _, hjeq⟩
    have hji : j = i := congrArg Sigma.fst hjeq; subst hji
    exact (eq_of_heq (Sigma.ext_iff.mp hjeq).2).symm
  · rcases Finset.mem_filter.mp he with ⟨heInc, rfl⟩
    rw [mem_incEdgeFinset, completeEquipartiteUniform_def,
      mem_completePartiteUniform_edges_iff] at heInc
    rcases heInc with ⟨⟨_, heinj⟩, hve⟩
    have hex : ∀ i : ↥((e.erase v).image Sigma.fst),
        ∃ a : Fin s, (⟨i.val, a⟩ : Σ _ : Fin k, Fin s) ∈ e.erase v := fun ⟨i, hi⟩ ↦ by
      rcases Finset.mem_image.mp hi with ⟨⟨i', a⟩, hx, hxi⟩; subst hxi; exact ⟨a, hx⟩
    refine ⟨fun i ↦ Classical.choose (hex i), Finset.mem_univ _, ?_⟩
    ext ⟨i, a⟩; rw [Finset.mem_insert, Finset.mem_image]; constructor
    · rintro (rfl | ⟨⟨j, hj⟩, _, hjeq⟩) <;>
        [exact hve; exact Finset.mem_of_mem_erase (hjeq ▸ Classical.choose_spec (hex ⟨j, hj⟩))]
    · intro hia; by_cases hiv : (⟨i, a⟩ : Σ _ : Fin k, Fin s) = v
      · exact Or.inl hiv
      · have hie : (⟨i, a⟩ : Σ _ : Fin k, Fin s) ∈ e.erase v := Finset.mem_erase.mpr ⟨hiv, hia⟩
        have hiT : i ∈ (e.erase v).image Sigma.fst := Finset.mem_image.mpr ⟨⟨i, a⟩, hie, rfl⟩
        refine Or.inr ⟨⟨i, hiT⟩, Finset.mem_attach _ _, Sigma.ext rfl (heq_of_eq ?_)⟩
        exact eq_of_heq (Sigma.ext_iff.mp (heinj (Finset.erase_subset _ _
          (Classical.choose_spec (hex ⟨i, hiT⟩))) hia rfl)).2

/-- For `1 ≤ c`, every vertex in `completeEquipartiteUniform c s k` has degree
`(k - 1).choose (c - 1) * s ^ (c - 1)`. -/
theorem degree_completeEquipartiteUniform {c : ℕ} (hc : 1 ≤ c) (s k : ℕ)
    (v : Σ _ : Fin k, Fin s) :
    (completeEquipartiteUniform c s k).degree v = (k - 1).choose (c - 1) * s ^ (c - 1) := by
  classical
  let P : Finset (Finset (Fin k)) := (Finset.univ.erase v.1).powersetCard (c - 1)
  have hpart : (completeEquipartiteUniform c s k).incEdgeFinset v =
      P.biUnion fun T ↦ (completeEquipartiteUniform c s k).incEdgeFinset v |>.filter
        fun e ↦ (e.erase v).image Sigma.fst = T := by
    ext e; simp only [Finset.mem_biUnion, Finset.mem_filter]
    refine ⟨fun he ↦ ?_, fun ⟨_, _, he, _⟩ ↦ he⟩
    have he' := he; rw [mem_incEdgeFinset, completeEquipartiteUniform_def,
      mem_completePartiteUniform_edges_iff, Set.ncard_coe_finset] at he'
    refine ⟨(e.erase v).image Sigma.fst, Finset.mem_powersetCard.mpr ⟨fun i hi ↦ ?_, ?_⟩, he, rfl⟩
    · rcases Finset.mem_image.mp hi with ⟨x, hx, rfl⟩
      rcases Finset.mem_erase.mp hx with ⟨hxv, hxe⟩
      exact Finset.mem_erase.mpr ⟨fun hEq ↦ hxv (he'.1.2 hxe he'.2 hEq), Finset.mem_univ _⟩
    · have hinj : Set.InjOn Sigma.fst ((e.erase v : Finset (Σ _ : Fin k, Fin s)) : Set _) :=
        he'.1.2.mono (Finset.coe_subset.mpr (Finset.erase_subset _ _))
      rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem he'.2, he'.1.1]
  have hdisj : (P : Set (Finset (Fin k))).PairwiseDisjoint fun T ↦
      (completeEquipartiteUniform c s k).incEdgeFinset v |>.filter
        fun e ↦ (e.erase v).image Sigma.fst = T :=
    fun T₁ _ T₂ _ hne ↦ Finset.disjoint_left.mpr fun e h1 h2 ↦
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [← (completeEquipartiteUniform c s k).card_incEdgeFinset v, hpart, Finset.card_biUnion hdisj]
  have hterm : ∀ T ∈ P, #((completeEquipartiteUniform c s k).incEdgeFinset v |>.filter
      fun e ↦ (e.erase v).image Sigma.fst = T) = s ^ (c - 1) := fun T hT ↦
    card_fiber_equipartite hc v (Finset.mem_powersetCard.mp hT).1 (Finset.mem_powersetCard.mp hT).2
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
    Finset.card_erase_of_mem (Finset.mem_univ v.1), Finset.card_univ, Fintype.card_fin]

end CompletePartite

/-! ### Separation witnesses -/

section Witnesses

/-- `[Nontrivial]` separation witnesses for `IsBipartite` and `IsUnoriented`. -/
theorem exists_isBipartite_and_not_isBipartite :
    (hyperflower 3 3 1).IsBipartite ∧
      (∃ Γ : OrientedHypergraph (Fin 3), Γ.IsBipartite ∧ ¬ Γ.IsUnoriented) ∧
      ((⊤ : SimpleGraph (Fin 3)).toOrientedHypergraph.IsUniform 2 ∧
        (⊤ : SimpleGraph (Fin 3)).toOrientedHypergraph.IsConnected ∧
        ¬ (⊤ : SimpleGraph (Fin 3)).toOrientedHypergraph.IsBipartite) := by
  refine ⟨isBipartite_of_isAllInput (hyperflower_isAllInput 3 3 1), ?_,
    ⟨SimpleGraph.toOrientedHypergraph_isUniform _, ?_, ?_⟩⟩
  · let G : SimpleGraph (Fin 3) :=
      { Adj := fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)
        symm := ⟨fun _ _ h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
        loopless := ⟨fun _ h ↦ by
          rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact absurd h (by decide)⟩ }
    refine ⟨G.toOrientedHypergraph, (G.toOrientedHypergraph_isBipartite_iff).mpr
      (SimpleGraph.isBipartite_iff_exists_isBipartiteWith.mpr ⟨{0}, {1}, by simp,
        fun u v huv ↦ by rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩), ?_⟩
    have hedge : ({0, 1} : Set (Fin 3)) ∈ G.toOrientedHypergraph.edges :=
      SimpleGraph.pair_mem_toOrientedHypergraph_edges_iff.mpr (Or.inl ⟨rfl, rfl⟩)
    obtain ⟨⟨u, hu, -⟩, ⟨v, hv, -⟩⟩ := G.toOrientedHypergraph_existsUnique_input_output hedge
    rintro (hin | hout) <;> [exact hin v {0, 1} hv.2; exact hout u {0, 1} hu.2]
  · rw [isConnected_iff]; refine ⟨⟨0⟩, fun u v ↦ ?_⟩
    by_cases huv : u = v
    · exact huv ▸ VertReachable.refl _ u
    · exact VertReachable.of_mem_edges
        (SimpleGraph.pair_mem_toOrientedHypergraph_edges_iff.mpr
          ((SimpleGraph.top_adj u v).mpr huv))
        (by simp) (by simp)
  · rw [SimpleGraph.toOrientedHypergraph_isBipartite_iff,
      SimpleGraph.isBipartite_iff_exists_isBipartiteWith]
    rintro ⟨s, t, hst, hadj⟩
    have h01 := hadj (show (⊤ : SimpleGraph (Fin 3)).Adj 0 1 by decide)
    have h12 := hadj (show (⊤ : SimpleGraph (Fin 3)).Adj 1 2 by decide)
    have h02 := hadj (show (⊤ : SimpleGraph (Fin 3)).Adj 0 2 by decide)
    rcases h01 with ⟨h0s, h1t⟩ | ⟨h0t, h1s⟩
    · rcases h12 with ⟨h1s, h2t⟩ | ⟨_, h2s⟩
      · exact hst.ne_of_mem h1s h1t rfl
      · rcases h02 with ⟨_, h2t⟩ | ⟨h0t, _⟩
        · exact hst.ne_of_mem h2s h2t rfl
        · exact hst.ne_of_mem h0s h0t rfl
    · rcases h12 with ⟨_, h2t⟩ | ⟨h1t, h2s⟩
      · rcases h02 with ⟨h0s, _⟩ | ⟨_, h2s⟩
        · exact hst.ne_of_mem h0s h0t rfl
        · exact hst.ne_of_mem h2s h2t rfl
      · exact hst.ne_of_mem h1s h1t rfl
/-- `[Nontrivial]` separation witnesses for `IsUniform`. -/
theorem exists_isUniform_and_not_isUniform :
    (hyperflower 3 2 1).IsUniform 3 ∧ ∃ Γ : OrientedHypergraph (Fin 3),
        Γ.edges.Nonempty ∧ Γ.HasNonemptyEdges ∧ ¬ Γ.IsUniform 2 ∧ ¬ Γ.IsUniform 3 := by
  refine ⟨hyperflower_isUniform 2 (by decide), allInputOfEdgeSet {{0, 1}, {0, 1, 2}},
    ⟨{0, 1}, Or.inl rfl⟩, ?_, fun hu2 ↦ ?_, fun hu3 ↦ ?_⟩
  · rw [hasNonemptyEdges_iff]; rintro _ (rfl | rfl) <;> exact ⟨0, by simp⟩
  · have h3 : ({0, 1, 2} : Set (Fin 3)).ncard = 2 := hu2.ncard_eq (Or.inr rfl)
    have h3' : ({0, 1, 2} : Set (Fin 3)).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by decide)]
    omega
  · have h2 : ({0, 1} : Set (Fin 3)).ncard = 3 := hu3.ncard_eq (Or.inl rfl)
    have h2' : ({0, 1} : Set (Fin 3)).ncard = 2 := Set.ncard_pair (by decide)
    omega
/-- `[Nontrivial]` separation witnesses for `IsConnected`. -/
theorem exists_isConnected_and_not_isConnected :
    (hyperflower 3 2 1).IsConnected ∧ ∃ Γ : OrientedHypergraph (Fin 3),
        Γ.edges.Nonempty ∧ Γ.HasNonemptyEdges ∧ ¬ Γ.IsConnected := by
  refine ⟨isConnected_hyperflower 3 (by decide) (by decide), allInputOfEdgeSet {{0, 1}},
    ⟨{0, 1}, rfl⟩, ?_, fun hc ↦ ?_⟩
  · rw [hasNonemptyEdges_iff]; rintro _ rfl; exact ⟨0, by simp⟩
  · have hreach := (isConnected_iff.mp hc).2 0 2
    rw [vertReachable_def, Hypergraph.vertReachable_def] at hreach
    have hmem : ∀ {x y : Fin 3},
        Relation.ReflTransGen (allInputOfEdgeSet {{0, 1}}).toHypergraph.Adj x y →
        x ∈ ({0, 1} : Set (Fin 3)) → y ∈ ({0, 1} : Set (Fin 3)) := by
      intro x y hr hx; induction hr with
      | refl => exact hx
      | tail _ hadj _ => obtain ⟨-, e, he, -, hy⟩ := hadj; exact (he : e = {0, 1}) ▸ hy
    have h2 : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := hmem hreach.2.2 (by simp)
    simp at h2

end Witnesses

end OrientedHypergraph
