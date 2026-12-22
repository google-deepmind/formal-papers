module

public import PaperLib.Combinatorics.Digraph.TournamentColoring
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Order.Sigma

/-!
# Directed Clique Number and Canonical Finite-Digraph Binary Encodings

This module develops the directed clique number `Digraph.directedCliqueNum` of a directed graph
and canonical row-major binary adjacency-matrix encodings `Digraph.encodeFinDigraph` on
`Digraph.FinDigraph`, building on `PaperLib.Combinatorics.Digraph.TournamentColoring`:

1. **Directed clique number (`Digraph.directedCliqueNum`)**:
   the minimum clique number over all linear orderings `l: LinearOrder V` of the backedge graph
   `D.backedgeGraph l`, defined as
   `sInf {k: ℕ | ∃ l: LinearOrder V, (D.backedgeGraph l).CliqueFree (k + 1)}`. We develop its
   finite `iInf` / `cliqueNum` characterizations, attainment of an optimal linear ordering, boundary
   characterizations at `0` and `1` (with explicit loopless guards), induced-subdigraph, spanning,
   embedding, isomorphism, converse, and loopless-truncation invariances, the acyclic-coloring and
   dichromatic upper bounds `D.directedCliqueNum ≤ D.chromaticNumber`, and exact evaluations on
   linear-order tournaments, complete bidirected graphs `⊤`, and `Digraph.cycTournamentFinThree`.
2. **Canonical finite-digraph encodings (`Digraph.FinDigraph`, `Digraph.encodeFinDigraph`)**:
   the sigma carrier `Σ n: ℕ, Digraph (Fin n)` and row-major `n × n` adjacency bit-string
   encoding `encodeFinDigraph`, with exact length `n * n`, `getElem` and `getD` lookup formulas,
   global injectivity, and Boolean characterizations of `⊥`, looplessness, and tournaments.

### Boundary regimes
Because `sInf ∅ = 0` in `ℕ`, threshold and lower-bound characterizations of `directedCliqueNum`
carry `[Finite V]` so that `{k: ℕ | ∃ l: LinearOrder V, (D.backedgeGraph l).CliqueFree (k + 1)}`
is nonempty (containing `Nat.card V`). Moreover, self-loops never contribute edges to
`D.backedgeGraph l`, so `D.loopless.directedCliqueNum = D.directedCliqueNum` unconditionally; in
particular, `(⊤: Digraph Unit)` satisfies `directedCliqueNum = 1` despite failing `IsAcyclic`,
making the `D.IsLoopless` guard sharp in `directedCliqueNum_le_one_iff` and
`directedCliqueNum_eq_one_iff`.

## Main declarations

- `Digraph.directedCliqueNum`, `Digraph.directedCliqueNum_def`, `Digraph.directedCliqueNum_le_iff`,
  `Digraph.directedCliqueNum_eq_iInf_cliqueNum`, `Digraph.le_directedCliqueNum_iff`,
  `Digraph.exists_linearOrder_cliqueNum_eq`, `Digraph.exists_linearOrder_cliqueFree`
- `Digraph.directedCliqueNum_of_isEmpty`, `Digraph.directedCliqueNum_eq_zero_iff`,
  `Digraph.one_le_directedCliqueNum`, `Digraph.IsAcyclic.directedCliqueNum_le_one`,
  `Digraph.IsAcyclic.directedCliqueNum_eq_one`, `Digraph.directedCliqueNum_le_one_iff`,
  `Digraph.directedCliqueNum_eq_one_iff`, `Digraph.IsTournament.directedCliqueNum_eq_one_iff`,
  `Digraph.directedCliqueNum_le_natCard`
- `Digraph.directedCliqueNum_induce_le`, `Digraph.directedCliqueNum_mono`,
  `Digraph.Iso.directedCliqueNum_eq`, `Digraph.Embedding.directedCliqueNum_le`,
  `Digraph.directedCliqueNum_reverse`, `Digraph.directedCliqueNum_loopless`,
  `Digraph.AcyclicColorable.directedCliqueNum_le`, `Digraph.directedCliqueNum_le_echromaticNumber`,
  `Digraph.directedCliqueNum_le_chromaticNumber`
- `Digraph.directedCliqueNum_ofLinearOrder`, `Digraph.directedCliqueNum_top_toDigraph`,
  `Digraph.directedCliqueNum_cycTournamentFinThree`,
  `SimpleGraph.directedCliqueNum_backedgeTournament_le`
- `Digraph.FinDigraph`, `Digraph.encodeFinDigraph`, `Digraph.length_encodeFinDigraph`,
  `Digraph.encodeFinDigraph_index_lt`, `Digraph.encodeFinDigraph_getElem`,
  `Digraph.encodeFinDigraph_getD`, `Digraph.encodeFinDigraph_injective`,
  `Digraph.all_false_encodeFinDigraph_iff`, `Digraph.encodeFinDigraph_isLoopless_iff`,
  `Digraph.encodeFinDigraph_isOriented_iff`, `Digraph.encodeFinDigraph_isSymmetric_iff`,
  `Digraph.encodeFinDigraph_isTournament_iff`

## References

* Grzegorz Gutowski, Mikołaj Rams, *A Note on the Complexity of Directed Clique*,
  arXiv:2602.11773 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Function

namespace Digraph

/-! ### 1. Directed Clique Number -/

section DirectedCliqueNumber
variable {V W : Type*}

@[instance_reducible]
private def linearOrderOfIsEmpty [IsEmpty V] : LinearOrder V where
  le u _ := isEmptyElim u
  lt u _ := isEmptyElim u
  le_refl u := isEmptyElim u
  le_trans u := isEmptyElim u
  lt_iff_le_not_ge u := isEmptyElim u
  le_antisymm u := isEmptyElim u
  le_total u := isEmptyElim u
  toDecidableLE u := isEmptyElim u

@[instance_reducible]
private noncomputable def linearOrderOfFinite (V : Type*) [Finite V] : LinearOrder V :=
  LinearOrder.lift' (@Fintype.equivFin V (Fintype.ofFinite V))
    (@Fintype.equivFin V (Fintype.ofFinite V)).injective

private lemma nonempty_linearOrder_of_finite (V : Type*) [Finite V] : Nonempty (LinearOrder V) :=
  ⟨linearOrderOfFinite V⟩

@[instance_reducible]
private def revLinearOrder (l : LinearOrder V) : LinearOrder V :=
  let _ := l
  LinearOrder.lift' (OrderDual.toDual : V → Vᵒᵈ) OrderDual.toDual.injective

private lemma backedgeGraph_reverse (D : Digraph V) (l : LinearOrder V) :
    D.reverse.backedgeGraph (revLinearOrder l) = D.backedgeGraph l := by
  ext u v
  simp only [backedgeGraph_adj, reverse_adj]
  exact or_comm

private lemma cliqueFree_succ_of_cliqueNum_le [Finite V] {G : SimpleGraph V} {k : ℕ}
    (h : G.cliqueNum ≤ k) : G.CliqueFree (k + 1) := by
  intro s hs
  have hle : s.card ≤ G.cliqueNum := hs.isClique.card_le_cliqueNum
  have hcard := hs.card_eq
  omega

private lemma cliqueNum_le_of_cliqueFree_succ {G : SimpleGraph V} {k : ℕ}
    (h : G.CliqueFree (k + 1)) : G.cliqueNum ≤ k := by
  refine csSup_le' ?_
  rintro n ⟨s, hs⟩
  by_contra! hlt
  obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq (hs.card_eq ▸ Nat.succ_le_of_lt hlt)
  exact h t ⟨hs.isClique.subset hts, ht⟩

private lemma cliqueFree_succ_iff_cliqueNum_le [Finite V] {G : SimpleGraph V} {k : ℕ} :
    G.CliqueFree (k + 1) ↔ G.cliqueNum ≤ k :=
  ⟨cliqueNum_le_of_cliqueFree_succ, cliqueFree_succ_of_cliqueNum_le⟩

/-- The **directed clique number** of a digraph `D : Digraph V`, defined as the minimum `k : ℕ`
for which `V` admits a linear ordering `l` whose backedge graph `D.backedgeGraph l` is
`(k + 1)`-clique-free. On finite vertex types `V`, this equals
`⨅ l : LinearOrder V, (D.backedgeGraph l).cliqueNum`. -/
noncomputable def directedCliqueNum (D : Digraph V) : ℕ :=
  sInf {k : ℕ | ∃ l : LinearOrder V, (D.backedgeGraph l).CliqueFree (k + 1)}

/-- Definitional unfolding of `Digraph.directedCliqueNum`. -/
lemma directedCliqueNum_def (D : Digraph V) :
    D.directedCliqueNum =
      sInf {k : ℕ | ∃ l : LinearOrder V, (D.backedgeGraph l).CliqueFree (k + 1)} := rfl

private lemma directedCliqueNum_set_nonempty [Finite V] (D : Digraph V) :
    {k : ℕ | ∃ l : LinearOrder V, (D.backedgeGraph l).CliqueFree (k + 1)}.Nonempty := by
  have := Fintype.ofFinite V
  refine ⟨Nat.card V, linearOrderOfFinite V, SimpleGraph.cliqueFree_of_card_lt ?_⟩
  rw [← Nat.card_eq_fintype_card]
  exact Nat.lt_succ_self _

/-- Any linear ordering whose backedge graph is `(k + 1)`-clique-free bounds `D.directedCliqueNum`
above by `k`. -/
theorem directedCliqueNum_le_of_cliqueFree {D : Digraph V} (l : LinearOrder V) {k : ℕ}
    (h : (D.backedgeGraph l).CliqueFree (k + 1)) : D.directedCliqueNum ≤ k :=
  Nat.sInf_le ⟨l, h⟩

/-- On a finite vertex type, `D.directedCliqueNum` is attained by some linear ordering `l` whose
backedge graph is `(D.directedCliqueNum + 1)`-clique-free. -/
theorem exists_linearOrder_cliqueFree [Finite V] (D : Digraph V) :
    ∃ l : LinearOrder V, (D.backedgeGraph l).CliqueFree (D.directedCliqueNum + 1) :=
  Nat.sInf_mem (directedCliqueNum_set_nonempty D)

/-- Threshold upper-bound characterization of `Digraph.directedCliqueNum` on finite vertex types. -/
theorem directedCliqueNum_le_iff [Finite V] {D : Digraph V} {k : ℕ} :
    D.directedCliqueNum ≤ k ↔ ∃ l : LinearOrder V, (D.backedgeGraph l).CliqueFree (k + 1) :=
  ⟨fun h ↦ let ⟨l, hl⟩ := exists_linearOrder_cliqueFree D; ⟨l, hl.mono (Nat.succ_le_succ h)⟩,
    fun ⟨l, hl⟩ ↦ directedCliqueNum_le_of_cliqueFree l hl⟩

/-- On a finite vertex type, `D.directedCliqueNum` equals the infimum of
`(D.backedgeGraph l).cliqueNum` over all linear orderings `l` of `V`. -/
theorem directedCliqueNum_eq_iInf_cliqueNum [Finite V] (D : Digraph V) :
    D.directedCliqueNum = ⨅ l : LinearOrder V, (D.backedgeGraph l).cliqueNum := by
  have := nonempty_linearOrder_of_finite V
  have hne : (Set.range fun l : LinearOrder V ↦ (D.backedgeGraph l).cliqueNum).Nonempty :=
    Set.range_nonempty _
  apply le_antisymm
  · obtain ⟨l₀, hl₀⟩ := Nat.sInf_mem hne
    refine directedCliqueNum_le_of_cliqueFree l₀ (cliqueFree_succ_of_cliqueNum_le ?_)
    change (D.backedgeGraph l₀).cliqueNum ≤ sInf _
    exact hl₀.le
  · obtain ⟨l, hl⟩ := exists_linearOrder_cliqueFree D
    have hle : (D.backedgeGraph l).cliqueNum ≤ D.directedCliqueNum :=
      cliqueNum_le_of_cliqueFree_succ hl
    change sInf (Set.range fun l : LinearOrder V ↦ (D.backedgeGraph l).cliqueNum) ≤ _
    exact (Nat.sInf_le (s := Set.range fun l : LinearOrder V ↦ (D.backedgeGraph l).cliqueNum)
      ⟨l, rfl⟩).trans hle

/-- On a finite vertex type, `D.directedCliqueNum ≤ (D.backedgeGraph l).cliqueNum` for every
linear ordering `l`. -/
theorem directedCliqueNum_le_cliqueNum [Finite V] (D : Digraph V) (l : LinearOrder V) :
    D.directedCliqueNum ≤ (D.backedgeGraph l).cliqueNum := by
  rw [directedCliqueNum_eq_iInf_cliqueNum]
  change sInf (Set.range fun l : LinearOrder V ↦ (D.backedgeGraph l).cliqueNum) ≤ _
  exact Nat.sInf_le (s := Set.range fun l : LinearOrder V ↦ (D.backedgeGraph l).cliqueNum) ⟨l, rfl⟩

/-- Threshold lower-bound characterization of `Digraph.directedCliqueNum` on finite vertex types. -/
theorem le_directedCliqueNum_iff [Finite V] {D : Digraph V} {k : ℕ} :
    k ≤ D.directedCliqueNum ↔ ∀ l : LinearOrder V, k ≤ (D.backedgeGraph l).cliqueNum := by
  constructor
  · intro hk l
    exact hk.trans (D.directedCliqueNum_le_cliqueNum l)
  · intro hk
    rw [directedCliqueNum_eq_iInf_cliqueNum]
    have := nonempty_linearOrder_of_finite V
    have hne : (Set.range fun l : LinearOrder V ↦ (D.backedgeGraph l).cliqueNum).Nonempty :=
      Set.range_nonempty _
    obtain ⟨l₀, hl₀⟩ := Nat.sInf_mem hne
    change k ≤ sInf (Set.range fun l : LinearOrder V ↦ (D.backedgeGraph l).cliqueNum)
    exact hl₀ ▸ hk l₀

/-- On a finite vertex type, some linear ordering `l` realizes `(D.backedgeGraph l).cliqueNum =
D.directedCliqueNum`. -/
theorem exists_linearOrder_cliqueNum_eq [Finite V] (D : Digraph V) :
    ∃ l : LinearOrder V, (D.backedgeGraph l).cliqueNum = D.directedCliqueNum := by
  rw [directedCliqueNum_eq_iInf_cliqueNum]
  have := nonempty_linearOrder_of_finite V
  have hne : (Set.range fun l : LinearOrder V ↦ (D.backedgeGraph l).cliqueNum).Nonempty :=
    Set.range_nonempty _
  exact Nat.sInf_mem hne

/-- Loopless truncation does not change `D.backedgeGraph l` for any linear ordering `l`. -/
@[simp] theorem backedgeGraph_loopless (D : Digraph V) (l : LinearOrder V) :
    D.loopless.backedgeGraph l = D.backedgeGraph l := by
  ext u v
  simp only [backedgeGraph_adj, loopless_adj, ne_eq]
  exact ⟨fun h ↦ h.elim (fun ⟨a, b, _⟩ ↦ .inl ⟨a, b⟩) fun ⟨a, b, _⟩ ↦ .inr ⟨a, b⟩,
    fun h ↦ h.elim (fun ⟨a, b⟩ ↦ .inl ⟨a, b, (@ne_of_lt V l.toPreorder u v a).symm⟩)
      fun ⟨a, b⟩ ↦ .inr ⟨a, b, (@ne_of_lt V l.toPreorder v u a).symm⟩⟩

/-- Loopless truncation preserves `directedCliqueNum` on arbitrary vertex types. -/
@[simp] theorem directedCliqueNum_loopless (D : Digraph V) :
    D.loopless.directedCliqueNum = D.directedCliqueNum := by
  simp only [directedCliqueNum_def, backedgeGraph_loopless]

/-- Every digraph on an empty vertex type has directed clique number `0`. -/
@[simp] theorem directedCliqueNum_of_isEmpty [IsEmpty V] (D : Digraph V) :
    D.directedCliqueNum = 0 :=
  Nat.sInf_eq_zero.mpr <|
    .inl ⟨linearOrderOfIsEmpty, SimpleGraph.cliqueFree_one.mpr inferInstance⟩

/-- On a finite vertex type, `D.directedCliqueNum = 0` holds if and only if `V` is empty. -/
theorem directedCliqueNum_eq_zero_iff [Finite V] {D : Digraph V} :
    D.directedCliqueNum = 0 ↔ IsEmpty V := by
  refine ⟨fun h ↦ ?_, fun _ ↦ directedCliqueNum_of_isEmpty D⟩
  obtain ⟨l, hl⟩ := directedCliqueNum_le_iff.mp h.le
  exact SimpleGraph.cliqueFree_one.mp hl

/-- Every digraph on a finite nonempty vertex type has directed clique number at least `1`. -/
theorem one_le_directedCliqueNum [Finite V] [Nonempty V] (D : Digraph V) :
    1 ≤ D.directedCliqueNum :=
  Nat.pos_of_ne_zero fun h ↦ not_isEmpty_of_nonempty V (directedCliqueNum_eq_zero_iff.mp h)

private lemma exists_linearOrder_backedgeGraph_eq_bot_of_isAcyclic {D : Digraph V}
    (h : D.IsAcyclic) : ∃ l : LinearOrder V, D.backedgeGraph l = ⊥ := by
  obtain ⟨l, hl⟩ := isAcyclic_iff_exists_linearOrder.mp h
  refine ⟨l, ?_⟩
  ext u v
  simp only [backedgeGraph_adj, SimpleGraph.bot_adj, iff_false]
  rintro (⟨hlt, hvu⟩ | ⟨hlt, huv⟩)
  · exact @lt_asymm V l.toPreorder u v hlt (hl hvu)
  · exact @lt_asymm V l.toPreorder v u hlt (hl huv)

/-- Every acyclic digraph on an arbitrary vertex type has directed clique number at most `1`. -/
theorem IsAcyclic.directedCliqueNum_le_one {D : Digraph V} (h : D.IsAcyclic) :
    D.directedCliqueNum ≤ 1 := by
  obtain ⟨l, hl⟩ := exists_linearOrder_backedgeGraph_eq_bot_of_isAcyclic h
  exact directedCliqueNum_le_of_cliqueFree l (SimpleGraph.cliqueFree_two.mpr hl)

/-- Every acyclic digraph on an arbitrary nonempty vertex type has directed clique number `1`. -/
theorem IsAcyclic.directedCliqueNum_eq_one [Nonempty V] {D : Digraph V} (h : D.IsAcyclic) :
    D.directedCliqueNum = 1 := by
  apply le_antisymm h.directedCliqueNum_le_one
  refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  obtain ⟨l₀, hl₀⟩ := exists_linearOrder_backedgeGraph_eq_bot_of_isAcyclic h
  have hne : {k : ℕ | ∃ l : LinearOrder V, (D.backedgeGraph l).CliqueFree (k + 1)}.Nonempty :=
    ⟨1, l₀, SimpleGraph.cliqueFree_two.mpr hl₀⟩
  have hmem : D.directedCliqueNum ∈
      {k : ℕ | ∃ l : LinearOrder V, (D.backedgeGraph l).CliqueFree (k + 1)} :=
    Nat.sInf_mem hne
  rw [h0] at hmem
  obtain ⟨l, hl⟩ := hmem
  exact not_isEmpty_of_nonempty V (SimpleGraph.cliqueFree_one.mp hl)

/-- On a finite vertex type, `D.directedCliqueNum ≤ 1` holds if and only if the loopless truncation
`D.loopless` is acyclic. -/
theorem directedCliqueNum_le_one_iff_loopless_isAcyclic [Finite V] {D : Digraph V} :
    D.directedCliqueNum ≤ 1 ↔ D.loopless.IsAcyclic := by
  constructor
  · intro h
    obtain ⟨l, hl⟩ := directedCliqueNum_le_iff.mp h
    rw [SimpleGraph.cliqueFree_two] at hl
    refine isAcyclic_iff_exists_linearOrder.mpr ⟨l, fun u v huv ↦ ?_⟩
    rcases @lt_trichotomy V l u v with hlt | rfl | hgt
    · exact hlt
    · exact (isLoopless_loopless D u huv).elim
    · have hadj : (D.backedgeGraph l).Adj u v := .inr ⟨hgt, huv.1⟩
      rw [hl] at hadj
      exact hadj.elim
  · intro h
    exact (directedCliqueNum_loopless D) ▸ h.directedCliqueNum_le_one

/-- On a finite nonempty vertex type, `D.directedCliqueNum = 1` holds if and only if `D.loopless`
is acyclic. -/
theorem directedCliqueNum_eq_one_iff_loopless_isAcyclic [Finite V] [Nonempty V] {D : Digraph V} :
    D.directedCliqueNum = 1 ↔ D.loopless.IsAcyclic := by
  rw [← directedCliqueNum_le_one_iff_loopless_isAcyclic]
  have h1 := one_le_directedCliqueNum D
  omega

/-- For a loopless digraph on a finite vertex type, `D.directedCliqueNum ≤ 1` holds if and only if
`D` is acyclic. -/
theorem directedCliqueNum_le_one_iff [Finite V] {D : Digraph V} (hD : D.IsLoopless) :
    D.directedCliqueNum ≤ 1 ↔ D.IsAcyclic := by
  rw [directedCliqueNum_le_one_iff_loopless_isAcyclic, isLoopless_iff_loopless_eq.mp hD]

/-- For a loopless digraph on a finite nonempty vertex type, `D.directedCliqueNum = 1` holds if
and only if `D` is acyclic. -/
theorem directedCliqueNum_eq_one_iff [Finite V] [Nonempty V] {D : Digraph V} (hD : D.IsLoopless) :
    D.directedCliqueNum = 1 ↔ D.IsAcyclic := by
  rw [directedCliqueNum_eq_one_iff_loopless_isAcyclic, isLoopless_iff_loopless_eq.mp hD]

/-- For a tournament `D` on a finite vertex type, `D.directedCliqueNum ≤ 1` holds if and only if
`D.Adj` is transitive. -/
theorem IsTournament.directedCliqueNum_le_one_iff [Finite V] {D : Digraph V} (hD : D.IsTournament) :
    D.directedCliqueNum ≤ 1 ↔ IsTrans V D.Adj :=
  (Digraph.directedCliqueNum_le_one_iff hD.isLoopless).trans hD.isTrans_iff_isAcyclic.symm

/-- For a tournament `D` on a finite nonempty vertex type, `D.directedCliqueNum = 1` holds if and
only if `D.Adj` is transitive. -/
theorem IsTournament.directedCliqueNum_eq_one_iff [Finite V] [Nonempty V] {D : Digraph V}
    (hD : D.IsTournament) : D.directedCliqueNum = 1 ↔ IsTrans V D.Adj :=
  (Digraph.directedCliqueNum_eq_one_iff hD.isLoopless).trans hD.isTrans_iff_isAcyclic.symm

/-- On a finite vertex type, the directed clique number never exceeds `Nat.card V`. -/
theorem directedCliqueNum_le_natCard [Finite V] (D : Digraph V) :
    D.directedCliqueNum ≤ Nat.card V := by
  have := Fintype.ofFinite V
  refine directedCliqueNum_le_of_cliqueFree (linearOrderOfFinite V)
    (SimpleGraph.cliqueFree_of_card_lt ?_)
  rw [← Nat.card_eq_fintype_card]
  exact Nat.lt_succ_self _

/-- Spanning subdigraph inclusion preserves backedge graphs for every linear ordering. -/
theorem backedgeGraph_mono {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) (l : LinearOrder V) :
    D₁.backedgeGraph l ≤ D₂.backedgeGraph l :=
  fun _ _ hadj ↦ hadj.elim (fun ⟨hlt, h21⟩ ↦ .inl ⟨hlt, h h21⟩) (fun ⟨hlt, h12⟩ ↦ .inr ⟨hlt, h h12⟩)

/-- Restricting a linear order `l` to `S : Set V` identifies `(D.induce S).backedgeGraph` with
the induced subgraph `(D.backedgeGraph l).induce S`. -/
theorem backedgeGraph_induce (D : Digraph V) (l : LinearOrder V) (S : Set V) :
    (D.induce S).backedgeGraph (@Subtype.instLinearOrder V l (· ∈ S)) =
      (D.backedgeGraph l).induce S := by
  ext x y
  simp only [backedgeGraph_adj, SimpleGraph.induce_adj, induce_adj]
  rfl

/-- On a finite vertex type, inducing on a vertex subset cannot increase `directedCliqueNum`. -/
theorem directedCliqueNum_induce_le [Finite V] (D : Digraph V) (S : Set V) :
    (D.induce S).directedCliqueNum ≤ D.directedCliqueNum := by
  obtain ⟨l, hl⟩ := exists_linearOrder_cliqueFree D
  refine directedCliqueNum_le_of_cliqueFree (@Subtype.instLinearOrder V l (· ∈ S)) ?_
  rw [backedgeGraph_induce, SimpleGraph.cliqueFree_induce_iff]
  exact hl.cliqueFreeOn

/-- Adding arcs cannot decrease `directedCliqueNum` on a finite vertex type. -/
theorem directedCliqueNum_mono [Finite V] {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) :
    D₁.directedCliqueNum ≤ D₂.directedCliqueNum := by
  obtain ⟨l, hl⟩ := exists_linearOrder_cliqueFree D₂
  exact directedCliqueNum_le_of_cliqueFree l (hl.anti (backedgeGraph_mono h l))

private lemma cliqueFree_backedgeGraph_of_embedding {A B : Type*} {G : Digraph A} {H : Digraph B}
    (ψ : G.Embedding H) {k : ℕ} {l : LinearOrder B}
    (hl : (H.backedgeGraph l).CliqueFree (k + 1)) :
    (G.backedgeGraph (@LinearOrder.lift' A B l ψ ψ.injective)).CliqueFree (k + 1) := by
  let l' : LinearOrder A := @LinearOrder.lift' A B l ψ ψ.injective
  let f : G.backedgeGraph l' ↪g H.backedgeGraph l :=
    { toEmbedding := ⟨ψ, ψ.injective⟩
      map_rel_iff' {u v} := by
        simp only [backedgeGraph_adj, Function.Embedding.coeFn_mk, ψ.map_rel_iff]
        rfl }
  exact hl.comap f.isContained

/-- Digraph embeddings are monotone for `directedCliqueNum` when the codomain is finite. -/
theorem Embedding.directedCliqueNum_le [Finite W] {D : Digraph V} {E : Digraph W}
    (φ : D.Embedding E) : D.directedCliqueNum ≤ E.directedCliqueNum := by
  obtain ⟨l, hl⟩ := exists_linearOrder_cliqueFree E
  exact directedCliqueNum_le_of_cliqueFree _ (cliqueFree_backedgeGraph_of_embedding φ hl)

/-- Digraph isomorphisms preserve `directedCliqueNum` on arbitrary vertex types. -/
theorem Iso.directedCliqueNum_eq {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.directedCliqueNum = E.directedCliqueNum := by
  simp only [directedCliqueNum_def]
  congr 1
  ext k
  exact ⟨fun ⟨l, hl⟩ ↦ ⟨_, cliqueFree_backedgeGraph_of_embedding φ.symm.toRelEmbedding hl⟩,
    fun ⟨l, hl⟩ ↦ ⟨_, cliqueFree_backedgeGraph_of_embedding φ.toRelEmbedding hl⟩⟩

/-- Arc reversal preserves `directedCliqueNum` on arbitrary vertex types. -/
@[simp] theorem directedCliqueNum_reverse (D : Digraph V) :
    D.reverse.directedCliqueNum = D.directedCliqueNum := by
  simp only [directedCliqueNum_def]
  congr 1
  ext k
  refine ⟨fun ⟨l, hl⟩ ↦ ⟨revLinearOrder l, ?_⟩, fun ⟨l, hl⟩ ↦ ⟨revLinearOrder l, ?_⟩⟩
  · have heq := backedgeGraph_reverse D.reverse l
    rw [reverse_reverse] at heq
    exact heq ▸ hl
  · exact (backedgeGraph_reverse D l).symm ▸ hl

/-- Any `k`-acyclic coloring of `D` bounds `D.directedCliqueNum` above by `k`, on arbitrary
vertex types `V`. -/
theorem AcyclicColorable.directedCliqueNum_le {D : Digraph V} {k : ℕ}
    (hcol : D.AcyclicColorable k) : D.directedCliqueNum ≤ k := by
  classical
  obtain ⟨c, hc⟩ := hcol
  have hex : ∀ a : Fin k, ∃ l : LinearOrder (c ⁻¹' {a}),
      ∀ ⦃x y : c ⁻¹' {a}⦄, (D.induce (c ⁻¹' {a})).Adj x y → @LT.lt _ l.toLT x y :=
    fun a ↦ isAcyclic_iff_exists_linearOrder.mp (hc a)
  let lfib : ∀ a : Fin k, LinearOrder (c ⁻¹' {a}) := fun a ↦ (hex a).choose
  have hfib : ∀ (a : Fin k) ⦃x y : c ⁻¹' {a}⦄,
      (D.induce (c ⁻¹' {a})).Adj x y → @LT.lt _ (lfib a).toLT x y :=
    fun a ↦ (hex a).choose_spec
  let lsigma : LinearOrder (Σₗ a : Fin k, (c ⁻¹' {a})) :=
    @Sigma.Lex.linearOrder (Fin k) (fun a ↦ (c ⁻¹' {a})) _ lfib
  let f : V → Σₗ a : Fin k, (c ⁻¹' {a}) := fun v ↦ toLex ⟨c v, ⟨v, rfl⟩⟩
  have hfinj : Injective f := fun u v huv ↦ by
    have h2 : (⟨c u, ⟨u, rfl⟩⟩ : Σ a : Fin k, (c ⁻¹' {a})) = ⟨c v, ⟨v, rfl⟩⟩ := huv
    exact congrArg (fun p : Σ a : Fin k, (c ⁻¹' {a}) ↦ p.2.val) h2
  let l : LinearOrder V := @LinearOrder.lift' V (Σₗ a : Fin k, (c ⁻¹' {a})) lsigma f hfinj
  have hstep : ∀ {x y : V} {a b : Fin k} (hab : a = b) (hx : c x = a) (hy : c y = b),
      @LT.lt _ (lfib a).toLT ⟨x, hx⟩ ⟨y, hab ▸ hy⟩ →
        @LT.lt (Σₗ i : Fin k, (c ⁻¹' {i})) lsigma.toLT
          (toLex ⟨a, ⟨x, hx⟩⟩) (toLex ⟨b, ⟨y, hy⟩⟩) := by
    rintro _ _ a _ rfl hx hy hlt
    exact Sigma.Lex.right _ _ hlt
  have hmono : ∀ {x y : V}, D.Adj x y → c x = c y → @LT.lt V l.toLT x y := by
    intro x y hxy hce
    exact hstep hce rfl rfl (hfib (c x) (x := ⟨x, rfl⟩) (y := ⟨y, hce.symm⟩) (induce_adj.mpr hxy))
  have hcol_back : (D.backedgeGraph l).Colorable k := by
    refine ⟨SimpleGraph.Coloring.mk c fun {u v} huv hEq ↦ ?_⟩
    rcases huv with ⟨hlt, hvu⟩ | ⟨hlt, huv⟩
    · exact @lt_asymm V l.toPreorder u v hlt (hmono hvu hEq.symm)
    · exact @lt_asymm V l.toPreorder v u hlt (hmono huv hEq)
  exact directedCliqueNum_le_of_cliqueFree l (hcol_back.cliqueFree (Nat.lt_succ_self k))

/-- On an arbitrary vertex type `V`, `(D.directedCliqueNum : ℕ∞) ≤ D.echromaticNumber`. -/
theorem directedCliqueNum_le_echromaticNumber (D : Digraph V) :
    (D.directedCliqueNum : ℕ∞) ≤ D.echromaticNumber := by
  by_cases htop : D.echromaticNumber = ⊤
  · exact htop ▸ le_top
  · rw [← ENat.natCast_toNat htop, ← chromaticNumber_def, Nat.cast_le]
    exact (acyclicColorable_chromaticNumber_of_ne_top htop).directedCliqueNum_le

/-- For any finite loopless digraph `D`, `D.directedCliqueNum ≤ D.chromaticNumber`. -/
theorem directedCliqueNum_le_chromaticNumber [Finite V] {D : Digraph V} (hD : D.IsLoopless) :
    D.directedCliqueNum ≤ D.chromaticNumber :=
  (acyclicColorable_chromaticNumber_of_ne_top (echromaticNumber_ne_top hD)).directedCliqueNum_le

/-- On a nonempty vertex type, the empty digraph `⊥` has directed clique number `1`. -/
@[simp] theorem directedCliqueNum_bot [Nonempty V] : (⊥ : Digraph V).directedCliqueNum = 1 :=
  isAcyclic_bot.directedCliqueNum_eq_one

/-- On a nonempty vertex type, every transitive tournament `ofLinearOrder l` has directed clique
number `1`. -/
theorem directedCliqueNum_ofLinearOrder [Nonempty V] (l : LinearOrder V) :
    (ofLinearOrder l).directedCliqueNum = 1 :=
  ((isTournament_ofLinearOrder l).isTrans_iff_isAcyclic.mp
    (isTrans_ofLinearOrder l)).directedCliqueNum_eq_one

/-- On a finite vertex type, the bidirected complete digraph `(⊤ : SimpleGraph V).toDigraph` has
directed clique number `Nat.card V`. -/
theorem directedCliqueNum_top_toDigraph [Finite V] :
    (⊤ : SimpleGraph V).toDigraph.directedCliqueNum = Nat.card V := by
  have hbg : ∀ l : LinearOrder V, ((⊤ : SimpleGraph V).toDigraph).backedgeGraph l = ⊤ := by
    intro l
    ext u v
    simp only [backedgeGraph_adj, SimpleGraph.toDigraph_adj, SimpleGraph.top_adj]
    constructor
    · rintro (⟨hlt, -⟩ | ⟨hlt, -⟩)
      · exact @ne_of_lt V l.toPreorder u v hlt
      · exact (@ne_of_lt V l.toPreorder v u hlt).symm
    · intro hne
      rcases @lt_or_gt_of_ne V l u v hne with hlt | hgt
      · exact .inl ⟨hlt, hne.symm⟩
      · exact .inr ⟨hgt, hne⟩
  rw [directedCliqueNum_eq_iInf_cliqueNum]
  simp only [hbg, SimpleGraph.cliqueNum_top]
  have := nonempty_linearOrder_of_finite V
  exact ciInf_const

/-- On `Fin n`, `(⊤ : SimpleGraph (Fin n)).toDigraph` has directed clique number `n`. -/
@[simp] theorem directedCliqueNum_top_toDigraph_fin (n : ℕ) :
    (⊤ : SimpleGraph (Fin n)).toDigraph.directedCliqueNum = n := by
  rw [directedCliqueNum_top_toDigraph, Nat.card_fin]

/-- The cyclic `3`-tournament `cycTournamentFinThree` has directed clique number `2`. -/
theorem directedCliqueNum_cycTournamentFinThree :
    cycTournamentFinThree.directedCliqueNum = 2 := by
  apply le_antisymm
  · refine directedCliqueNum_le_of_cliqueFree (inferInstance : LinearOrder (Fin 3)) ?_
    intro s hs
    have huniv : s = Finset.univ := Finset.eq_univ_of_card s (by simpa using hs.card_eq)
    have h01 : (cycTournamentFinThree.backedgeGraph inferInstance).Adj 0 1 :=
      hs.isClique (huniv ▸ Finset.mem_univ 0) (huniv ▸ Finset.mem_univ 1) (by decide)
    rw [backedgeGraph_adj] at h01
    revert h01
    decide
  · have hnot1 : ¬ cycTournamentFinThree.directedCliqueNum ≤ 1 := by
      rw [isTournament_cycTournamentFinThree.directedCliqueNum_le_one_iff]
      exact not_isTrans_cycTournamentFinThree
    omega

/-- Concrete non-vacuity and sharpness witnesses for `directedCliqueNum`: empty `Fin 0` (`0`),
linear-order `Fin 3` (`1`), `cycTournamentFinThree` (`2`), complete bidirected `Fin 3` (`3`), and
the self-looped `(⊤ : Digraph Unit)` (`directedCliqueNum = 1` yet not acyclic). -/
theorem exists_directedCliqueNum_boundary_witnesses :
    (⊥ : Digraph (Fin 0)).directedCliqueNum = 0 ∧
      (ofLinearOrder (inferInstance : LinearOrder (Fin 3))).directedCliqueNum = 1 ∧
      cycTournamentFinThree.directedCliqueNum = 2 ∧
      (⊤ : SimpleGraph (Fin 3)).toDigraph.directedCliqueNum = 3 ∧
      (⊤ : Digraph Unit).directedCliqueNum = 1 ∧
      ¬ (⊤ : Digraph Unit).IsAcyclic := by
  refine ⟨directedCliqueNum_of_isEmpty _, directedCliqueNum_ofLinearOrder _,
    directedCliqueNum_cycTournamentFinThree, directedCliqueNum_top_toDigraph_fin 3, ?_, ?_⟩
  · have hle : (⊤ : Digraph Unit).directedCliqueNum ≤ 1 :=
      directedCliqueNum_le_one_iff_loopless_isAcyclic.mpr <|
        isAcyclic_bot.anti fun _ _ h ↦ h.2 rfl
    have h1 := one_le_directedCliqueNum (⊤ : Digraph Unit)
    omega
  · exact fun h ↦ h.isLoopless.not_adj_self () trivial

end DirectedCliqueNumber
end Digraph

namespace SimpleGraph

/-- For any simple graph `G` on a finite vertex type `V` and any linear order `l` on `V`,
`(G.backedgeTournament l).directedCliqueNum ≤ G.cliqueNum`. -/
theorem directedCliqueNum_backedgeTournament_le {V : Type*} [Finite V] (G : SimpleGraph V)
    (l : LinearOrder V) : (G.backedgeTournament l).directedCliqueNum ≤ G.cliqueNum := by
  simpa [G.backedgeGraph_backedgeTournament l] using
    (G.backedgeTournament l).directedCliqueNum_le_cliqueNum l

end SimpleGraph

namespace Digraph

/-! ### 2. Canonical Finite-Digraph Binary Encodings -/

section FinDigraphEncoding

/-- Canonical sigma carrier of finite directed graphs on `Fin n`. -/
abbrev FinDigraph : Type := Σ n : ℕ, Digraph (Fin n)

/-- Canonical row-major $n \times n$ adjacency-matrix bit-string encoding of a finite digraph
`I = ⟨n, D⟩ : FinDigraph`. -/
noncomputable def encodeFinDigraph (I : FinDigraph) : List Bool :=
  let _ := Classical.decRel I.2.Adj
  (List.finRange I.1).flatMap fun i ↦ (List.finRange I.1).map fun j ↦ decide (I.2.Adj i j)

/-- Definitional unfolding of `Digraph.encodeFinDigraph`. -/
lemma encodeFinDigraph_def (I : FinDigraph) :
    encodeFinDigraph I =
      (let _ := Classical.decRel I.2.Adj
       (List.finRange I.1).flatMap fun i ↦ (List.finRange I.1).map fun j ↦ decide (I.2.Adj i j)) :=
  rfl

/-- Exact length `I.1 * I.1` of `encodeFinDigraph I`. -/
@[simp, grind =] lemma length_encodeFinDigraph (I : FinDigraph) :
    (encodeFinDigraph I).length = I.1 * I.1 := by
  simp [encodeFinDigraph, List.length_flatMap, List.sum_replicate]

/-- Index bound `i.1 * I.1 + j.1 < (encodeFinDigraph I).length` for row-major lookups. -/
lemma encodeFinDigraph_index_lt (I : FinDigraph) (i j : Fin I.1) :
    i.val * I.1 + j.val < (encodeFinDigraph I).length := by
  rw [length_encodeFinDigraph]
  exact (Nat.add_lt_add_left j.isLt (i.val * I.1)).trans_le
    ((Nat.succ_mul i.val I.1).symm ▸ Nat.mul_le_mul_right I.1 i.isLt)

/-- Exact bit lookup `getElem` at row `i`, column `j` in `encodeFinDigraph I`. -/
theorem encodeFinDigraph_getElem (I : FinDigraph) (i j : Fin I.1) :
    (encodeFinDigraph I)[i.val * I.1 + j.val]'(encodeFinDigraph_index_lt I i j) =
      let _ := Classical.decRel I.2.Adj
      decide (I.2.Adj i j) := by
  let d := Classical.decRel I.2.Adj
  let f : Fin I.1 → List Bool := fun a ↦
    (List.finRange I.1).map fun b ↦ @decide (I.2.Adj a b) (d a b)
  have hlen : ∀ a, (f a).length = I.1 := fun _ ↦ by simp [f]
  have haux : ∀ (L : List (Fin I.1)) (k : ℕ) (hk : k < L.length),
      (L.flatMap f)[k * I.1 + j.val]'(by
          rw [List.length_flatMap, List.map_congr_left (fun a _ ↦ hlen a), List.map_const',
            List.sum_replicate, smul_eq_mul]
          exact (Nat.add_lt_add_left j.isLt (k * I.1)).trans_le
            ((Nat.succ_mul k I.1).symm ▸ Nat.mul_le_mul_right I.1 hk)) =
        (f (L[k]'hk))[j.val]'(by rw [hlen]; exact j.isLt) := by
    intro L
    induction L with
    | nil => intro _ hk; cases hk
    | cons a as ih =>
      intro k hk
      cases k with
      | zero =>
        simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem_cons_zero]
        rw [List.getElem_append_left (by rw [hlen]; exact j.isLt)]
      | succ k =>
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        rw [List.getElem_append_right (by rw [hlen, Nat.add_one_mul]; omega)]
        have hsub : (k + 1) * I.1 + j.val - (f a).length = k * I.1 + j.val := by
          rw [hlen, Nat.add_one_mul]
          omega
        simp only [hsub]
        exact ih k (Nat.lt_of_succ_lt_succ hk)
  have h := haux (List.finRange I.1) i.val (by simp)
  simpa [encodeFinDigraph, f, List.getElem_map, List.getElem_finRange] using h

/-- Exact bit lookup `getD` at row `i`, column `j` in `encodeFinDigraph I`. -/
theorem encodeFinDigraph_getD (I : FinDigraph) (i j : Fin I.1) :
    (encodeFinDigraph I).getD (i.val * I.1 + j.val) false =
      let _ := Classical.decRel I.2.Adj
      decide (I.2.Adj i j) := by
  have hlt : i.val * I.1 + j.val < (encodeFinDigraph I).length := encodeFinDigraph_index_lt I i j
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
    encodeFinDigraph_getElem]

/-- `getElem` at `(i, j)` in `encodeFinDigraph I` is `true` if and only if `I.2.Adj i j`. -/
theorem encodeFinDigraph_getElem_eq_true_iff (I : FinDigraph) (i j : Fin I.1) :
    (encodeFinDigraph I)[i.val * I.1 + j.val]'(encodeFinDigraph_index_lt I i j) = true ↔
      I.2.Adj i j := by
  rw [encodeFinDigraph_getElem]
  let _ := Classical.decRel I.2.Adj
  exact decide_eq_true_iff

/-- `getD` at `(i, j)` in `encodeFinDigraph I` is `true` if and only if `I.2.Adj i j`. -/
theorem encodeFinDigraph_getD_eq_true_iff (I : FinDigraph) (i j : Fin I.1) :
    (encodeFinDigraph I).getD (i.val * I.1 + j.val) false = true ↔ I.2.Adj i j := by
  rw [encodeFinDigraph_getD]
  let _ := Classical.decRel I.2.Adj
  exact decide_eq_true_iff

/-- The row-major adjacency-matrix encoding `encodeFinDigraph` is injective on `FinDigraph`. -/
theorem encodeFinDigraph_injective : Function.Injective encodeFinDigraph := by
  rintro ⟨n, D⟩ ⟨m, E⟩ h
  have hlen : n * n = m * m := by
    simpa [length_encodeFinDigraph] using congrArg List.length h
  have hnm : n = m := by
    rcases lt_trichotomy n m with hlt | rfl | hgt
    · exact absurd hlen (Nat.mul_self_lt_mul_self hlt).ne
    · rfl
    · exact absurd hlen (Nat.mul_self_lt_mul_self hgt).ne'
  subst hnm
  refine Sigma.ext rfl (heq_of_eq ?_)
  ext i j
  rw [← encodeFinDigraph_getD_eq_true_iff ⟨n, D⟩ i j,
    ← encodeFinDigraph_getD_eq_true_iff ⟨n, E⟩ i j, h]

/-- The encoded bit-string of `I : FinDigraph` consists exclusively of `false` bits if and only
if `I.2 = ⊥`. -/
lemma all_false_encodeFinDigraph_iff (I : FinDigraph) :
    (encodeFinDigraph I).all (· == false) = true ↔ I.2 = ⊥ := by
  let _ := Classical.decRel I.2.Adj
  simp only [encodeFinDigraph, List.all_eq_true, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_map, beq_iff_eq, forall_exists_index]
  constructor
  · intro h
    ext i j
    simp [decide_eq_false_iff_not.mp (h _ i j rfl)]
  · intro h _ i j hEq
    simp [← hEq, h]

/-- Bit-level `getD` characterization of looplessness (`I.2.IsLoopless`) on `encodeFinDigraph I`. -/
lemma encodeFinDigraph_isLoopless_iff (I : FinDigraph) :
    I.2.IsLoopless ↔
      ∀ i : Fin I.1, (encodeFinDigraph I).getD (i.val * I.1 + i.val) false = false := by
  rw [isLoopless_iff]
  refine forall_congr' fun i ↦ ?_
  rw [← Bool.not_eq_true, encodeFinDigraph_getD_eq_true_iff]

/-- Bit-level `getElem` characterization of looplessness (`I.2.IsLoopless`) on
`encodeFinDigraph I`. -/
lemma encodeFinDigraph_isLoopless_iff_getElem (I : FinDigraph) :
    I.2.IsLoopless ↔
      ∀ i : Fin I.1,
        (encodeFinDigraph I)[i.val * I.1 + i.val]'(encodeFinDigraph_index_lt I i i) = false := by
  rw [isLoopless_iff]
  refine forall_congr' fun i ↦ ?_
  rw [← Bool.not_eq_true, encodeFinDigraph_getElem_eq_true_iff]

/-- Bit-level `getD` characterization of asymmetry (`I.2.IsOriented`) on `encodeFinDigraph I`.
-/
lemma encodeFinDigraph_isOriented_iff (I : FinDigraph) :
    I.2.IsOriented ↔
      ∀ ⦃i j : Fin I.1⦄,
        !((encodeFinDigraph I).getD (i.val * I.1 + j.val) false &&
            (encodeFinDigraph I).getD (j.val * I.1 + i.val) false) = true := by
  rw [isOriented_iff]
  refine forall₂_congr fun i j ↦ ?_
  rw [← encodeFinDigraph_getD_eq_true_iff I i j, ← encodeFinDigraph_getD_eq_true_iff I j i]
  cases (encodeFinDigraph I).getD (i.val * I.1 + j.val) false <;>
    cases (encodeFinDigraph I).getD (j.val * I.1 + i.val) false <;> simp

/-- Bit-level `getD` characterization of symmetry (`I.2.IsSymmetric`) on `encodeFinDigraph I`.
-/
lemma encodeFinDigraph_isSymmetric_iff (I : FinDigraph) :
    I.2.IsSymmetric ↔
      ∀ ⦃i j : Fin I.1⦄,
        (encodeFinDigraph I).getD (i.val * I.1 + j.val) false =
          (encodeFinDigraph I).getD (j.val * I.1 + i.val) false := by
  constructor
  · intro h i j
    rw [Bool.eq_iff_iff, encodeFinDigraph_getD_eq_true_iff, encodeFinDigraph_getD_eq_true_iff]
    exact ⟨@h _ _, @h _ _⟩
  · intro h i j hij
    rwa [← encodeFinDigraph_getD_eq_true_iff I j i, ← h, encodeFinDigraph_getD_eq_true_iff]

/-- Bit-level `getD` characterization of tournaments (`I.2.IsTournament`) on
`encodeFinDigraph I`. -/
lemma encodeFinDigraph_isTournament_iff (I : FinDigraph) :
    I.2.IsTournament ↔
      (∀ i : Fin I.1, (encodeFinDigraph I).getD (i.val * I.1 + i.val) false = false) ∧
        ∀ ⦃i j : Fin I.1⦄, i ≠ j →
          (encodeFinDigraph I).getD (i.val * I.1 + j.val) false =
            !(encodeFinDigraph I).getD (j.val * I.1 + i.val) false := by
  rw [isTournament_iff_isLoopless_and_forall_ne, encodeFinDigraph_isLoopless_iff]
  refine and_congr_right' (forall₂_congr fun i j ↦ imp_congr_right fun _ ↦ ?_)
  rw [← encodeFinDigraph_getD_eq_true_iff I i j, ← encodeFinDigraph_getD_eq_true_iff I j i]
  cases (encodeFinDigraph I).getD (i.val * I.1 + j.val) false <;>
    cases (encodeFinDigraph I).getD (j.val * I.1 + i.val) false <;> simp

/-- Bit-level `getElem` characterization of tournaments (`I.2.IsTournament`) on
`encodeFinDigraph I`. -/
lemma encodeFinDigraph_isTournament_iff_getElem (I : FinDigraph) :
    I.2.IsTournament ↔
      (∀ i : Fin I.1,
        (encodeFinDigraph I)[i.val * I.1 + i.val]'(encodeFinDigraph_index_lt I i i) = false) ∧
        ∀ ⦃i j : Fin I.1⦄, i ≠ j →
          (encodeFinDigraph I)[i.val * I.1 + j.val]'(encodeFinDigraph_index_lt I i j) =
            !(encodeFinDigraph I)[j.val * I.1 + i.val]'(encodeFinDigraph_index_lt I j i) := by
  rw [isTournament_iff_isLoopless_and_forall_ne, encodeFinDigraph_isLoopless_iff_getElem]
  refine and_congr_right' (forall₂_congr fun i j ↦ imp_congr_right fun _ ↦ ?_)
  rw [← encodeFinDigraph_getElem_eq_true_iff I i j,
    ← encodeFinDigraph_getElem_eq_true_iff I j i]
  cases (encodeFinDigraph I)[i.val * I.1 + j.val]'(encodeFinDigraph_index_lt I i j) <;>
    cases (encodeFinDigraph I)[j.val * I.1 + i.val]'(encodeFinDigraph_index_lt I j i) <;> simp

/-- Concrete encoding witness on `⟨3, cycTournamentFinThree⟩`. -/
theorem cycTournamentFinThree_encode_witness :
    (encodeFinDigraph ⟨3, cycTournamentFinThree⟩).length = 9 ∧
      (encodeFinDigraph ⟨3, cycTournamentFinThree⟩).all (· == false) = false ∧
      (encodeFinDigraph ⟨3, cycTournamentFinThree⟩).getD (0 * 3 + 1) false = true ∧
      (encodeFinDigraph ⟨3, cycTournamentFinThree⟩).getD (1 * 3 + 0) false = false := by
  refine ⟨length_encodeFinDigraph _, ?_, ?_, ?_⟩
  · rw [Bool.eq_false_iff, Ne, all_false_encodeFinDigraph_iff]
    intro h
    dsimp only at h
    have hadj : cycTournamentFinThree.Adj 0 1 := by decide
    rw [h] at hadj
    exact hadj
  · exact (encodeFinDigraph_getD_eq_true_iff ⟨3, cycTournamentFinThree⟩ 0 1).mpr (by decide)
  · rw [Bool.eq_false_iff, Ne]
    intro h
    exact absurd ((encodeFinDigraph_getD_eq_true_iff ⟨3, cycTournamentFinThree⟩ 1 0).mp h)
      (by decide)

end FinDigraphEncoding
end Digraph
