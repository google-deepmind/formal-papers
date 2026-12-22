module

public import PaperLib.Combinatorics.SimpleGraph.Chordal.MoralOrientation
public import PaperLib.Probability.GraphicalModel.PartiallyDirectedGraph

/-!
# Meek's Orientation Rules and Chain-Graph DAG Extensions

This module formalizes Meek's four orientation rules (`MixedGraph.MeekRule1`–`MeekRule4`) on
`MixedGraph V`, proves their soundness against consistent DAG extensions (`MixedGraph.Represents`),
defines single-step and multi-step closure relations (`Meek1Step`, `Meek13Step`, `MeekStep`,
`Meek1Reach`, `Meek13Reach`, `MeekReach`), proves finite termination, and connects Meek-1 closure of
chain graphs with chordal undirected components to consistent DAG extensions via moral orientations:

1. **Meek's rules 1–4 and closure predicates (`def:gm-meek-rules`)**:
   - `MixedGraph.MeekRule1`, `MixedGraph.MeekRule2`, `MixedGraph.MeekRule3`,
     `MixedGraph.MeekRule4`.
   - `MixedGraph.IsMeek1Closed`–`MixedGraph.IsMeek4Closed`, `MixedGraph.IsMeek13Closed`,
     `MixedGraph.IsMeekClosed`, and `MixedGraph.isMeek4Closed_iff_underlyingGraph_of_isMeek2Closed`.
2. **Soundness, reachability, and termination (`lem:gm-meek-reachability`)**:
   - `MixedGraph.Represents.adj_of_meekRule1`–`adj_of_meekRule4` and
     `MixedGraph.Represents.adj_of_meekRule4_underlying`.
   - `MixedGraph.Meek1Step`, `MixedGraph.Meek13Step`, `MixedGraph.MeekStep`,
     `MixedGraph.Meek1Reach`, `MixedGraph.Meek13Reach`, `MixedGraph.MeekReach`.
   - `MixedGraph.exists_meek1Reach_isMeek1Closed`,
     `MixedGraph.exists_meek13Reach_isMeek13Closed`, `MixedGraph.exists_meekReach_isMeekClosed`.
3. **Chain-graph DAG extension (`thm:gm-meek-chain-extension`)**:
   - `MixedGraph.IsChainGraph.represents_of_isMoralOrientation_of_isMeek1Closed`.
   - `MixedGraph.IsChainGraph.exists_dagExtension_of_isChordal_isMeek1Closed`,
     `MixedGraph.IsChainGraph.exists_dagExtension_adj_of_isChordal_isMeek1Closed`,
     `MixedGraph.IsChainGraph.exists_dagExtension_inNeighborSet_eq_of_isChordal_isMeek1Closed`.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `MixedGraph.MeekRule1`, `MixedGraph.MeekRule2`, `MixedGraph.MeekRule3`, `MixedGraph.MeekRule4`
- `MixedGraph.IsMeek1Closed`, `MixedGraph.IsMeek2Closed`, `MixedGraph.IsMeek3Closed`,
  `MixedGraph.IsMeek4Closed`, `MixedGraph.IsMeek13Closed`, `MixedGraph.IsMeekClosed`,
  `MixedGraph.isMeek4Closed_iff_underlyingGraph_of_isMeek2Closed`
- `MixedGraph.Represents.adj_of_meekRule1`, `MixedGraph.Represents.adj_of_meekRule2`,
  `MixedGraph.Represents.adj_of_meekRule3`, `MixedGraph.Represents.adj_of_meekRule4`,
  `MixedGraph.Represents.adj_of_meekRule4_underlying`
- `MixedGraph.Meek1Step`, `MixedGraph.Meek13Step`, `MixedGraph.MeekStep`,
  `MixedGraph.Meek1Reach`, `MixedGraph.Meek13Reach`, `MixedGraph.MeekReach`
- `MixedGraph.exists_meek1Reach_isMeek1Closed`,
  `MixedGraph.exists_meek13Reach_isMeek13Closed`, `MixedGraph.exists_meekReach_isMeekClosed`
- `MixedGraph.IsChainGraph.represents_of_isMoralOrientation_of_isMeek1Closed`,
  `MixedGraph.IsChainGraph.exists_dagExtension_of_isChordal_isMeek1Closed`,
  `MixedGraph.IsChainGraph.exists_dagExtension_adj_of_isChordal_isMeek1Closed`,
  `MixedGraph.IsChainGraph.exists_dagExtension_inNeighborSet_eq_of_isChordal_isMeek1Closed`

## References

* Christine W. Bang, Vanessa Didelez, *Do we become wiser with time? On causal equivalence with
  tiered background knowledge*, arXiv:2306.01638 (2023) (source licensed under CC BY 4.0).
-/

public section

open Function Relation

namespace MixedGraph

section MeekRules
variable {V : Type*}

/-- **Meek's Rule 1**: `G.MeekRule1 b c` holds when `{b, c}` is an undirected edge and some vertex
`a` satisfies `a → b` with `a` non-adjacent to `c` in `G.underlyingGraph`, forcing `b → c`. -/
def MeekRule1 (G : MixedGraph V) (b c : V) : Prop :=
  G.digon.Adj b c ∧ ∃ a : V, G.arc a b ∧ ¬ G.underlyingGraph.Adj a c

/-- Definitional unfolding of `MixedGraph.MeekRule1`. -/
lemma meekRule1_def (G : MixedGraph V) (b c : V) :
    G.MeekRule1 b c = (G.digon.Adj b c ∧ ∃ a : V, G.arc a b ∧ ¬ G.underlyingGraph.Adj a c) := by
  with_unfolding_all rfl

/-- Characterization of `MixedGraph.MeekRule1`. -/
@[simp, grind =] theorem meekRule1_iff {G : MixedGraph V} {b c : V} :
    G.MeekRule1 b c ↔ G.digon.Adj b c ∧ ∃ a : V, G.arc a b ∧ ¬ G.underlyingGraph.Adj a c := by
  rw [meekRule1_def]

/-- **Meek's Rule 2**: `G.MeekRule2 a c` holds when `{a, c}` is an undirected edge and some vertex
`b` satisfies `a → b → c`, forcing `a → c`. -/
def MeekRule2 (G : MixedGraph V) (a c : V) : Prop :=
  G.digon.Adj a c ∧ ∃ b : V, G.arc a b ∧ G.arc b c

/-- Definitional unfolding of `MixedGraph.MeekRule2`. -/
lemma meekRule2_def (G : MixedGraph V) (a c : V) :
    G.MeekRule2 a c = (G.digon.Adj a c ∧ ∃ b : V, G.arc a b ∧ G.arc b c) := by
  with_unfolding_all rfl

/-- Characterization of `MixedGraph.MeekRule2`. -/
@[simp, grind =] theorem meekRule2_iff {G : MixedGraph V} {a c : V} :
    G.MeekRule2 a c ↔ G.digon.Adj a c ∧ ∃ b : V, G.arc a b ∧ G.arc b c := by
  rw [meekRule2_def]

/-- **Meek's Rule 3**: `G.MeekRule3 a d` holds when `{a, d}` is an undirected edge and two
distinct non-adjacent vertices `b ≠ c` satisfy `a - b → d` and `a - c → d`, forcing `a → d`. -/
def MeekRule3 (G : MixedGraph V) (a d : V) : Prop :=
  G.digon.Adj a d ∧ ∃ b c : V,
    b ≠ c ∧ ¬ G.underlyingGraph.Adj b c ∧
      G.digon.Adj a b ∧ G.digon.Adj a c ∧ G.arc b d ∧ G.arc c d

/-- Definitional unfolding of `MixedGraph.MeekRule3`. -/
lemma meekRule3_def (G : MixedGraph V) (a d : V) :
    G.MeekRule3 a d =
      (G.digon.Adj a d ∧ ∃ b c : V,
        b ≠ c ∧ ¬ G.underlyingGraph.Adj b c ∧
          G.digon.Adj a b ∧ G.digon.Adj a c ∧ G.arc b d ∧ G.arc c d) := by
  with_unfolding_all rfl

/-- Characterization of `MixedGraph.MeekRule3`. -/
@[simp, grind =] theorem meekRule3_iff {G : MixedGraph V} {a d : V} :
    G.MeekRule3 a d ↔
      G.digon.Adj a d ∧ ∃ b c : V,
        b ≠ c ∧ ¬ G.underlyingGraph.Adj b c ∧
          G.digon.Adj a b ∧ G.digon.Adj a c ∧ G.arc b d ∧ G.arc c d := by
  rw [meekRule3_def]

/-- **Meek's Rule 4**: `G.MeekRule4 c d` holds when `{c, d}` is an undirected edge and vertices
`a, b` satisfy `a → b → d`, `a - c`, `b - c`, and `a` non-adjacent to `d` in
`G.underlyingGraph`, forcing `c → d`. -/
def MeekRule4 (G : MixedGraph V) (c d : V) : Prop :=
  G.digon.Adj c d ∧ ∃ a b : V,
    ¬ G.underlyingGraph.Adj a d ∧ G.arc a b ∧ G.arc b d ∧ G.digon.Adj a c ∧ G.digon.Adj b c

/-- Definitional unfolding of `MixedGraph.MeekRule4`. -/
lemma meekRule4_def (G : MixedGraph V) (c d : V) :
    G.MeekRule4 c d =
      (G.digon.Adj c d ∧ ∃ a b : V,
        ¬ G.underlyingGraph.Adj a d ∧ G.arc a b ∧ G.arc b d ∧
          G.digon.Adj a c ∧ G.digon.Adj b c) := by
  with_unfolding_all rfl

/-- Characterization of `MixedGraph.MeekRule4`. -/
@[simp, grind =] theorem meekRule4_iff {G : MixedGraph V} {c d : V} :
    G.MeekRule4 c d ↔
      G.digon.Adj c d ∧ ∃ a b : V,
        ¬ G.underlyingGraph.Adj a d ∧ G.arc a b ∧ G.arc b d ∧
          G.digon.Adj a c ∧ G.digon.Adj b c := by
  rw [meekRule4_def]

/-- Closure of `G` under Meek's Rule 1. -/
def IsMeek1Closed (G : MixedGraph V) : Prop := ∀ b c : V, ¬ G.MeekRule1 b c

/-- Definitional unfolding of `MixedGraph.IsMeek1Closed`. -/
lemma isMeek1Closed_def (G : MixedGraph V) :
    G.IsMeek1Closed = ∀ b c : V, ¬ G.MeekRule1 b c := by with_unfolding_all rfl

/-- Characterization of `MixedGraph.IsMeek1Closed`. -/
@[simp, grind =] theorem isMeek1Closed_iff {G : MixedGraph V} :
    G.IsMeek1Closed ↔ ∀ b c : V, ¬ G.MeekRule1 b c := by rw [isMeek1Closed_def]

/-- Closure of `G` under Meek's Rule 2. -/
def IsMeek2Closed (G : MixedGraph V) : Prop := ∀ a c : V, ¬ G.MeekRule2 a c

/-- Definitional unfolding of `MixedGraph.IsMeek2Closed`. -/
lemma isMeek2Closed_def (G : MixedGraph V) :
    G.IsMeek2Closed = ∀ a c : V, ¬ G.MeekRule2 a c := by with_unfolding_all rfl

/-- Characterization of `MixedGraph.IsMeek2Closed`. -/
@[simp, grind =] theorem isMeek2Closed_iff {G : MixedGraph V} :
    G.IsMeek2Closed ↔ ∀ a c : V, ¬ G.MeekRule2 a c := by rw [isMeek2Closed_def]

/-- Closure of `G` under Meek's Rule 3. -/
def IsMeek3Closed (G : MixedGraph V) : Prop := ∀ a d : V, ¬ G.MeekRule3 a d

/-- Definitional unfolding of `MixedGraph.IsMeek3Closed`. -/
lemma isMeek3Closed_def (G : MixedGraph V) :
    G.IsMeek3Closed = ∀ a d : V, ¬ G.MeekRule3 a d := by with_unfolding_all rfl

/-- Characterization of `MixedGraph.IsMeek3Closed`. -/
@[simp, grind =] theorem isMeek3Closed_iff {G : MixedGraph V} :
    G.IsMeek3Closed ↔ ∀ a d : V, ¬ G.MeekRule3 a d := by rw [isMeek3Closed_def]

/-- Closure of `G` under Meek's Rule 4. -/
def IsMeek4Closed (G : MixedGraph V) : Prop := ∀ c d : V, ¬ G.MeekRule4 c d

/-- Definitional unfolding of `MixedGraph.IsMeek4Closed`. -/
lemma isMeek4Closed_def (G : MixedGraph V) :
    G.IsMeek4Closed = ∀ c d : V, ¬ G.MeekRule4 c d := by with_unfolding_all rfl

/-- Characterization of `MixedGraph.IsMeek4Closed`. -/
@[simp, grind =] theorem isMeek4Closed_iff {G : MixedGraph V} :
    G.IsMeek4Closed ↔ ∀ c d : V, ¬ G.MeekRule4 c d := by rw [isMeek4Closed_def]

/-- Simultaneous closure of `G` under Meek's Rules 1, 2, and 3. -/
def IsMeek13Closed (G : MixedGraph V) : Prop :=
  G.IsMeek1Closed ∧ G.IsMeek2Closed ∧ G.IsMeek3Closed

/-- Definitional unfolding of `MixedGraph.IsMeek13Closed`. -/
lemma isMeek13Closed_def (G : MixedGraph V) :
    G.IsMeek13Closed = (G.IsMeek1Closed ∧ G.IsMeek2Closed ∧ G.IsMeek3Closed) := by
  with_unfolding_all rfl

/-- Characterization of `MixedGraph.IsMeek13Closed`. -/
@[simp, grind =] theorem isMeek13Closed_iff {G : MixedGraph V} :
    G.IsMeek13Closed ↔ G.IsMeek1Closed ∧ G.IsMeek2Closed ∧ G.IsMeek3Closed := by
  rw [isMeek13Closed_def]

/-- A `Meek13Closed` graph is closed under Meek's Rule 1. -/
theorem IsMeek13Closed.meek1 {G : MixedGraph V} (h : G.IsMeek13Closed) : G.IsMeek1Closed :=
  (isMeek13Closed_iff.mp h).1

/-- A `Meek13Closed` graph is closed under Meek's Rule 2. -/
theorem IsMeek13Closed.meek2 {G : MixedGraph V} (h : G.IsMeek13Closed) : G.IsMeek2Closed :=
  (isMeek13Closed_iff.mp h).2.1

/-- A `Meek13Closed` graph is closed under Meek's Rule 3. -/
theorem IsMeek13Closed.meek3 {G : MixedGraph V} (h : G.IsMeek13Closed) : G.IsMeek3Closed :=
  (isMeek13Closed_iff.mp h).2.2

/-- Full closure of `G` under Meek's Rules 1–4. -/
def IsMeekClosed (G : MixedGraph V) : Prop :=
  G.IsMeek1Closed ∧ G.IsMeek2Closed ∧ G.IsMeek3Closed ∧ G.IsMeek4Closed

/-- Definitional unfolding of `MixedGraph.IsMeekClosed`. -/
lemma isMeekClosed_def (G : MixedGraph V) :
    G.IsMeekClosed = (G.IsMeek1Closed ∧ G.IsMeek2Closed ∧ G.IsMeek3Closed ∧ G.IsMeek4Closed) := by
  with_unfolding_all rfl

/-- Characterization of `MixedGraph.IsMeekClosed`. -/
@[simp, grind =] theorem isMeekClosed_iff {G : MixedGraph V} :
    G.IsMeekClosed ↔ G.IsMeek1Closed ∧ G.IsMeek2Closed ∧ G.IsMeek3Closed ∧ G.IsMeek4Closed := by
  rw [isMeekClosed_def]

/-- A `MeekClosed` graph is closed under Meek's Rule 1. -/
theorem IsMeekClosed.meek1 {G : MixedGraph V} (h : G.IsMeekClosed) : G.IsMeek1Closed :=
  (isMeekClosed_iff.mp h).1

/-- A `MeekClosed` graph is closed under Meek's Rule 2. -/
theorem IsMeekClosed.meek2 {G : MixedGraph V} (h : G.IsMeekClosed) : G.IsMeek2Closed :=
  (isMeekClosed_iff.mp h).2.1

/-- A `MeekClosed` graph is closed under Meek's Rule 3. -/
theorem IsMeekClosed.meek3 {G : MixedGraph V} (h : G.IsMeekClosed) : G.IsMeek3Closed :=
  (isMeekClosed_iff.mp h).2.2.1

/-- A `MeekClosed` graph is closed under Meek's Rule 4. -/
theorem IsMeekClosed.meek4 {G : MixedGraph V} (h : G.IsMeekClosed) : G.IsMeek4Closed :=
  (isMeekClosed_iff.mp h).2.2.2

/-- A `MeekClosed` graph is `Meek13Closed`. -/
theorem IsMeekClosed.meek13 {G : MixedGraph V} (h : G.IsMeekClosed) : G.IsMeek13Closed :=
  isMeek13Closed_iff.mpr ⟨h.meek1, h.meek2, h.meek3⟩

/-- Under `IsMeek2Closed`, closure under the induced-subgraph Meek Rule 4 (`G.digon.Adj b c`) is
equivalent to closure under arbitrary adjacency `G.underlyingGraph.Adj b c`. -/
theorem isMeek4Closed_iff_underlyingGraph_of_isMeek2Closed {G : MixedGraph V}
    (hm2 : G.IsMeek2Closed) :
    G.IsMeek4Closed ↔ ∀ c d : V, ¬ (G.digon.Adj c d ∧ ∃ a b : V,
      ¬ G.underlyingGraph.Adj a d ∧ G.arc a b ∧ G.arc b d ∧
        G.digon.Adj a c ∧ G.underlyingGraph.Adj b c) := by
  refine ⟨fun hm4 c d ⟨hcd, a, b, hnad, hab, hbd, hac, hbc⟩ ↦ ?_,
    fun h c d ⟨hcd, a, b, hnad, hab, hbd, hac, hbc⟩ ↦
      h c d ⟨hcd, a, b, hnad, hab, hbd, hac, G.adj_underlyingGraph_of_digon hbc⟩⟩
  rcases (G.underlyingGraph_adj b c).mp hbc with hd | ha | ha
  · exact hm4 c d ⟨hcd, a, b, hnad, hab, hbd, hac, hd⟩
  · exact hm2 a c ⟨hac, b, hab, ha⟩
  · exact hm2 c d ⟨hcd, b, ha, hbd⟩

/-- Soundness of Meek's Rule 1: every consistent DAG extension `D` of `G` directs `b → c`. -/
theorem Represents.adj_of_meekRule1 {G : MixedGraph V} {D : Digraph V} (h : G.Represents D)
    {b c : V} (hr : G.MeekRule1 b c) : D.Adj b c := by
  rcases hr with ⟨hbc, a, hab, hnac⟩
  rcases h.adj_or_adj_of_digon hbc with hDbc | hDcb
  · exact hDbc
  · have hne : a ≠ c := fun heq ↦ G.disjoint_digon_arc_symm hbc (heq ▸ hab)
    have hsk : ¬ D.toSimpleGraphInclusive.Adj a c := h.toSimpleGraphInclusive_eq ▸ hnac
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at hsk
    have himm : D.IsImmorality a b c :=
      ⟨hne, h.adj_of_arc hab, hDcb, fun h1 ↦ hsk ⟨hne, .inl h1⟩, fun h2 ↦ hsk ⟨hne, .inr h2⟩⟩
    exact (G.disjoint_digon_arc_symm hbc (h.isVStructure_of_isImmorality himm).arc_right).elim

/-- Soundness of Meek's Rule 2: every consistent DAG extension `D` of `G` directs `a → c`. -/
theorem Represents.adj_of_meekRule2 {G : MixedGraph V} {D : Digraph V} (h : G.Represents D)
    {a c : V} (hr : G.MeekRule2 a c) : D.Adj a c := by
  rcases hr with ⟨hac, b, hab, hbc⟩
  rcases h.adj_or_adj_of_digon hac with hDac | hDca
  · exact hDac
  · exact (h.isAcyclic.not_transGen_self a
      (.head (h.adj_of_arc hab) (.head (h.adj_of_arc hbc) (.single hDca)))).elim

/-- Soundness of Meek's Rule 3: every consistent DAG extension `D` of `G` directs `a → d`. -/
theorem Represents.adj_of_meekRule3 {G : MixedGraph V} {D : Digraph V} (h : G.Represents D)
    {a d : V} (hr : G.MeekRule3 a d) : D.Adj a d := by
  rcases hr with ⟨had, b, c, hbc_ne, hnbc, hab, hac, hbd, hcd⟩
  rcases h.adj_or_adj_of_digon had with hDad | hDda
  · exact hDad
  · have hD_b_or : D.Adj b a → ¬ D.Adj c a := by
      intro hba hca
      have hsk : ¬ D.toSimpleGraphInclusive.Adj b c := h.toSimpleGraphInclusive_eq ▸ hnbc
      simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at hsk
      have himm : D.IsImmorality b a c :=
        ⟨hbc_ne, hba, hca, fun h1 ↦ hsk ⟨hbc_ne, .inl h1⟩, fun h2 ↦ hsk ⟨hbc_ne, .inr h2⟩⟩
      exact G.disjoint_digon_arc hab.symm (h.isVStructure_of_isImmorality himm).arc_left
    rcases h.adj_or_adj_of_digon hab with hDab | hDba
    · exact (h.isAcyclic.not_transGen_self d
        (.head hDda (.head hDab (.single (h.adj_of_arc hbd))))).elim
    · rcases h.adj_or_adj_of_digon hac with hDac | hDca
      · exact (h.isAcyclic.not_transGen_self d
          (.head hDda (.head hDac (.single (h.adj_of_arc hcd))))).elim
      · exact (hD_b_or hDba hDca).elim

/-- Soundness of Meek's Rule 4: every consistent DAG extension `D` of `G` directs `c → d`, even
assuming only `G.underlyingGraph.Adj b c`. -/
theorem Represents.adj_of_meekRule4_underlying {G : MixedGraph V} {D : Digraph V}
    (h : G.Represents D) {c d : V} (hcd : G.digon.Adj c d) {a : V}
    (hnad : ¬ G.underlyingGraph.Adj a d) {b : V} (hab : G.arc a b) (hbd : G.arc b d)
    (hac : G.digon.Adj a c) : D.Adj c d := by
  rcases h.adj_or_adj_of_digon hcd with hDcd | hDdc
  · exact hDcd
  · have hne_ad : a ≠ d := fun heq ↦ G.arc_asymm hab (heq ▸ hbd)
    have hsk : ¬ D.toSimpleGraphInclusive.Adj a d := h.toSimpleGraphInclusive_eq ▸ hnad
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at hsk
    rcases h.adj_or_adj_of_digon hac with hDac | hDca
    · have himm : D.IsImmorality a c d :=
        ⟨hne_ad, hDac, hDdc, fun h1 ↦ hsk ⟨hne_ad, .inl h1⟩, fun h2 ↦ hsk ⟨hne_ad, .inr h2⟩⟩
      exact (G.disjoint_digon_arc_symm hcd (h.isVStructure_of_isImmorality himm).arc_right).elim
    · exact (h.isAcyclic.not_transGen_self d
        (.head hDdc (.head hDca (.head (h.adj_of_arc hab) (.single (h.adj_of_arc hbd)))))).elim

/-- Soundness of Meek's Rule 4: every consistent DAG extension `D` of `G` directs `c → d`. -/
theorem Represents.adj_of_meekRule4 {G : MixedGraph V} {D : Digraph V} (h : G.Represents D)
    {c d : V} (hr : G.MeekRule4 c d) : D.Adj c d :=
  let ⟨hcd, _, _, hnad, hab, hbd, hac, _⟩ := hr
  h.adj_of_meekRule4_underlying hcd hnad hab hbd hac

/-- One orientation step applying Meek's Rule 1. -/
def Meek1Step (G G' : MixedGraph V) : Prop :=
  ∃ b c : V, G.MeekRule1 b c ∧ G' = G.orientArc b c

/-- Definitional unfolding of `MixedGraph.Meek1Step`. -/
lemma meek1Step_def (G G' : MixedGraph V) :
    G.Meek1Step G' = ∃ b c : V, G.MeekRule1 b c ∧ G' = G.orientArc b c := by
  with_unfolding_all rfl

/-- Characterization of `MixedGraph.Meek1Step`. -/
@[simp, grind =] theorem meek1Step_iff {G G' : MixedGraph V} :
    G.Meek1Step G' ↔ ∃ b c : V, G.MeekRule1 b c ∧ G' = G.orientArc b c := by rw [meek1Step_def]

/-- One orientation step applying Meek's Rule 1, 2, or 3. -/
def Meek13Step (G G' : MixedGraph V) : Prop :=
  G.Meek1Step G' ∨
    (∃ a c : V, G.MeekRule2 a c ∧ G' = G.orientArc a c) ∨
    (∃ a d : V, G.MeekRule3 a d ∧ G' = G.orientArc a d)

/-- Definitional unfolding of `MixedGraph.Meek13Step`. -/
lemma meek13Step_def (G G' : MixedGraph V) :
    G.Meek13Step G' = (G.Meek1Step G' ∨
      (∃ a c : V, G.MeekRule2 a c ∧ G' = G.orientArc a c) ∨
      (∃ a d : V, G.MeekRule3 a d ∧ G' = G.orientArc a d)) := by with_unfolding_all rfl

/-- Characterization of `MixedGraph.Meek13Step`. -/
@[simp, grind =] theorem meek13Step_iff {G G' : MixedGraph V} :
    G.Meek13Step G' ↔ G.Meek1Step G' ∨
      (∃ a c : V, G.MeekRule2 a c ∧ G' = G.orientArc a c) ∨
      (∃ a d : V, G.MeekRule3 a d ∧ G' = G.orientArc a d) := by rw [meek13Step_def]

/-- One orientation step applying any of Meek's Rules 1–4. -/
def MeekStep (G G' : MixedGraph V) : Prop :=
  G.Meek13Step G' ∨ ∃ c d : V, G.MeekRule4 c d ∧ G' = G.orientArc c d

/-- Definitional unfolding of `MixedGraph.MeekStep`. -/
lemma meekStep_def (G G' : MixedGraph V) :
    G.MeekStep G' = (G.Meek13Step G' ∨ ∃ c d : V, G.MeekRule4 c d ∧ G' = G.orientArc c d) := by
  with_unfolding_all rfl

/-- Characterization of `MixedGraph.MeekStep`. -/
@[simp, grind =] theorem meekStep_iff {G G' : MixedGraph V} :
    G.MeekStep G' ↔ G.Meek13Step G' ∨ ∃ c d : V, G.MeekRule4 c d ∧ G' = G.orientArc c d := by
  rw [meekStep_def]

/-- Multi-step reachability under Meek's Rule 1. -/
def Meek1Reach (G G' : MixedGraph V) : Prop := ReflTransGen Meek1Step G G'

/-- Multi-step reachability under Meek's Rules 1–3. -/
def Meek13Reach (G G' : MixedGraph V) : Prop := ReflTransGen Meek13Step G G'

/-- Multi-step reachability under Meek's Rules 1–4. -/
def MeekReach (G G' : MixedGraph V) : Prop := ReflTransGen MeekStep G G'

/-- Definitional unfolding of `MixedGraph.Meek1Reach`. -/
lemma meek1Reach_def (G G' : MixedGraph V) :
    G.Meek1Reach G' = ReflTransGen Meek1Step G G' := by with_unfolding_all rfl

/-- Definitional unfolding of `MixedGraph.Meek13Reach`. -/
lemma meek13Reach_def (G G' : MixedGraph V) :
    G.Meek13Reach G' = ReflTransGen Meek13Step G G' := by with_unfolding_all rfl

/-- Definitional unfolding of `MixedGraph.MeekReach`. -/
lemma meekReach_def (G G' : MixedGraph V) :
    G.MeekReach G' = ReflTransGen MeekStep G G' := by with_unfolding_all rfl

/-- Characterization of `MixedGraph.Meek1Reach`. -/
@[simp, grind =] theorem meek1Reach_iff {G G' : MixedGraph V} :
    G.Meek1Reach G' ↔ ReflTransGen Meek1Step G G' := by rw [meek1Reach_def]

/-- Characterization of `MixedGraph.Meek13Reach`. -/
@[simp, grind =] theorem meek13Reach_iff {G G' : MixedGraph V} :
    G.Meek13Reach G' ↔ ReflTransGen Meek13Step G G' := by rw [meek13Reach_def]

/-- Characterization of `MixedGraph.MeekReach`. -/
@[simp, grind =] theorem meekReach_iff {G G' : MixedGraph V} :
    G.MeekReach G' ↔ ReflTransGen MeekStep G G' := by rw [meekReach_def]

/-- Every Meek-1 step is a Meek-1..3 step. -/
theorem Meek1Step.meek13Step {G G' : MixedGraph V} (h : G.Meek1Step G') : G.Meek13Step G' :=
  .inl h

/-- Every Meek-1..3 step is a Meek-1..4 step. -/
theorem Meek13Step.meekStep {G G' : MixedGraph V} (h : G.Meek13Step G') : G.MeekStep G' :=
  .inl h

/-- Every Meek-1 reachability chain is a Meek-1..3 reachability chain. -/
theorem Meek1Reach.meek13Reach {G G' : MixedGraph V} (h : G.Meek1Reach G') : G.Meek13Reach G' :=
  ReflTransGen.mono (fun _ _ ↦ Meek1Step.meek13Step) G G' h

/-- Every Meek-1..3 reachability chain is a Meek-1..4 reachability chain. -/
theorem Meek13Reach.meekReach {G G' : MixedGraph V} (h : G.Meek13Reach G') : G.MeekReach G' :=
  ReflTransGen.mono (fun _ _ ↦ Meek13Step.meekStep) G G' h

/-- Every Meek-1 reachability chain is a Meek-1..4 reachability chain. -/
theorem Meek1Reach.meekReach {G G' : MixedGraph V} (h : G.Meek1Reach G') : G.MeekReach G' :=
  h.meek13Reach.meekReach

/-- A single `MeekStep` preserves `underlyingGraph`. -/
theorem MeekStep.underlyingGraph_eq {G G' : MixedGraph V} (h : G.MeekStep G') :
    G'.underlyingGraph = G.underlyingGraph := by
  rcases h with (⟨b, c, _, rfl⟩ | ⟨a, c, _, rfl⟩ | ⟨a, d, _, rfl⟩) | ⟨c, d, _, rfl⟩ <;>
    exact orientArc_underlyingGraph _ _ _

/-- A single `MeekStep` only removes undirected edges. -/
theorem MeekStep.digon_le {G G' : MixedGraph V} (h : G.MeekStep G') : G'.digon ≤ G.digon := by
  rcases h with (⟨b, c, _, rfl⟩ | ⟨a, c, _, rfl⟩ | ⟨a, d, _, rfl⟩) | ⟨c, d, _, rfl⟩ <;>
    exact fun _ _ h' ↦ ((orientArc_digon_adj _ _ _ _ _).mp h').1

/-- A single `MeekStep` preserves all existing oriented arcs. -/
theorem MeekStep.arc_le {G G' : MixedGraph V} (h : G.MeekStep G') {u v : V} (ha : G.arc u v) :
    G'.arc u v := by
  rcases h with (⟨b, c, _, rfl⟩ | ⟨a, c, _, rfl⟩ | ⟨a, d, _, rfl⟩) | ⟨c, d, _, rfl⟩ <;>
    exact arc_le_orientArc _ _ _ _ _ ha

/-- A single `MeekStep` preserves representation of any consistent DAG extension `D`. -/
theorem MeekStep.represents {G G' : MixedGraph V} {D : Digraph V} (h : G.MeekStep G')
    (hrep : G.Represents D) : G'.Represents D := by
  rcases h with (⟨b, c, hr, rfl⟩ | ⟨a, c, hr, rfl⟩ | ⟨a, d, hr, rfl⟩) | ⟨c, d, hr, rfl⟩
  · exact hrep.orientArc (hrep.adj_of_meekRule1 hr)
  · exact hrep.orientArc (hrep.adj_of_meekRule2 hr)
  · exact hrep.orientArc (hrep.adj_of_meekRule3 hr)
  · exact hrep.orientArc (hrep.adj_of_meekRule4 hr)

/-- Any `MeekReach` chain preserves `underlyingGraph`. -/
theorem MeekReach.underlyingGraph_eq {G G' : MixedGraph V} (h : G.MeekReach G') :
    G'.underlyingGraph = G.underlyingGraph := by
  induction h with
  | refl => rfl
  | tail _ hs ih => exact hs.underlyingGraph_eq.trans ih

/-- Any `MeekReach` chain shrinks `digon`. -/
theorem MeekReach.digon_le {G G' : MixedGraph V} (h : G.MeekReach G') : G'.digon ≤ G.digon := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => exact hs.digon_le.trans ih

/-- Any `MeekReach` chain preserves all oriented arcs. -/
theorem MeekReach.arc_le {G G' : MixedGraph V} (h : G.MeekReach G') {u v : V} (ha : G.arc u v) :
    G'.arc u v := by
  induction h with
  | refl => exact ha
  | tail _ hs ih => exact hs.arc_le ih

/-- Any `MeekReach` chain preserves representation of any consistent DAG extension `D`. -/
theorem MeekReach.represents {G G' : MixedGraph V} {D : Digraph V} (h : G.MeekReach G')
    (hrep : G.Represents D) : G'.Represents D := by
  induction h with
  | refl => exact hrep
  | tail _ hs ih => exact hs.represents ih

private lemma digonCount_orientArc_lt [Fintype V] (G : MixedGraph V) {u v : V}
    [DecidableRel G.digon.Adj] [DecidableRel (G.orientArc u v).digon.Adj]
    (huv : G.digon.Adj u v) : (G.orientArc u v).digonCount < G.digonCount := by
  rw [digonCount_def, digonCount_def, digonFinset_def, digonFinset_def]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun e he ↦ ?_, fun heq ↦ ?_⟩)
  · rw [SimpleGraph.mem_edgeFinset] at he ⊢
    induction e using Sym2.ind with
    | _ a b => exact ((orientArc_digon_adj G u v a b).mp he).1
  · have hmem : s(u, v) ∈ G.digon.edgeFinset := SimpleGraph.mem_edgeFinset.mpr huv
    rw [← heq, SimpleGraph.mem_edgeFinset] at hmem
    have := ((orientArc_digon_adj G u v u v).mp hmem).2
    exact this (.inl ⟨rfl, rfl⟩)

private lemma exists_reach_closed_of_orient [Finite V] {step : MixedGraph V → MixedGraph V → Prop}
    {closed : MixedGraph V → Prop}
    (hstep : ∀ G : MixedGraph V, ¬ closed G →
      ∃ u v : V, G.digon.Adj u v ∧ step G (G.orientArc u v)) :
    ∀ G : MixedGraph V, ∃ G' : MixedGraph V, ReflTransGen step G G' ∧ closed G' := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  suffices h : ∀ (n : ℕ) (G : MixedGraph V),
      G.digonCount ≤ n → ∃ G' : MixedGraph V, ReflTransGen step G G' ∧ closed G' from
    fun G ↦ h G.digonCount G le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G hn
    by_cases hc : closed G
    · exact ⟨G, .refl, hc⟩
    · obtain ⟨u, v, huv, hs⟩ := hstep G hc
      have hlt : (G.orientArc u v).digonCount < n :=
        lt_of_lt_of_le (digonCount_orientArc_lt G huv) hn
      obtain ⟨G', hreach, hc'⟩ := ih (G.orientArc u v).digonCount hlt (G.orientArc u v) le_rfl
      exact ⟨G', .head hs hreach, hc'⟩

/-- Every finite mixed graph reaches a `Meek1Closed` graph by Meek's Rule 1. -/
theorem exists_meek1Reach_isMeek1Closed [Finite V] (G : MixedGraph V) :
    ∃ G' : MixedGraph V, G.Meek1Reach G' ∧ G'.IsMeek1Closed :=
  exists_reach_closed_of_orient (fun G h ↦ by
    simp only [isMeek1Closed_iff] at h; push Not at h
    obtain ⟨b, c, hr⟩ := h
    exact ⟨b, c, hr.1, b, c, hr, rfl⟩) G

/-- Every finite mixed graph reaches a `Meek13Closed` graph by Meek's Rules 1–3. -/
theorem exists_meek13Reach_isMeek13Closed [Finite V] (G : MixedGraph V) :
    ∃ G' : MixedGraph V, G.Meek13Reach G' ∧ G'.IsMeek13Closed :=
  exists_reach_closed_of_orient (fun G h ↦ by
    rw [isMeek13Closed_iff] at h
    by_cases h1 : G.IsMeek1Closed
    · by_cases h2 : G.IsMeek2Closed
      · have h3 : ¬ G.IsMeek3Closed := fun h3 ↦ h ⟨h1, h2, h3⟩
        simp only [isMeek3Closed_iff] at h3; push Not at h3
        obtain ⟨a, d, hr⟩ := h3
        exact ⟨a, d, hr.1, .inr (.inr ⟨a, d, hr, rfl⟩)⟩
      · simp only [isMeek2Closed_iff] at h2; push Not at h2
        obtain ⟨a, c, hr⟩ := h2
        exact ⟨a, c, hr.1, .inr (.inl ⟨a, c, hr, rfl⟩)⟩
    · simp only [isMeek1Closed_iff] at h1; push Not at h1
      obtain ⟨b, c, hr⟩ := h1
      exact ⟨b, c, hr.1, .inl ⟨b, c, hr, rfl⟩⟩) G

/-- Every finite mixed graph reaches a `MeekClosed` graph by Meek's Rules 1–4. -/
theorem exists_meekReach_isMeekClosed [Finite V] (G : MixedGraph V) :
    ∃ G' : MixedGraph V, G.MeekReach G' ∧ G'.IsMeekClosed :=
  exists_reach_closed_of_orient (fun G h ↦ by
    rw [isMeekClosed_iff] at h
    by_cases h1 : G.IsMeek1Closed
    · by_cases h2 : G.IsMeek2Closed
      · by_cases h3 : G.IsMeek3Closed
        · have h4 : ¬ G.IsMeek4Closed := fun h4 ↦ h ⟨h1, h2, h3, h4⟩
          simp only [isMeek4Closed_iff] at h4; push Not at h4
          obtain ⟨c, d, hr⟩ := h4
          exact ⟨c, d, hr.1, .inr ⟨c, d, hr, rfl⟩⟩
        · simp only [isMeek3Closed_iff] at h3; push Not at h3
          obtain ⟨a, d, hr⟩ := h3
          exact ⟨a, d, hr.1, .inl (.inr (.inr ⟨a, d, hr, rfl⟩))⟩
      · simp only [isMeek2Closed_iff] at h2; push Not at h2
        obtain ⟨a, c, hr⟩ := h2
        exact ⟨a, c, hr.1, .inl (.inr (.inl ⟨a, c, hr, rfl⟩))⟩
    · simp only [isMeek1Closed_iff] at h1; push Not at h1
      obtain ⟨b, c, hr⟩ := h1
      exact ⟨b, c, hr.1, .inl (.inl ⟨b, c, hr, rfl⟩)⟩) G

/-- Combining the directed part of a Meek-1-closed chain graph `G` with any moral orientation `D₀`
of `G.digon` produces a consistent DAG extension of `G`. -/
theorem IsChainGraph.represents_of_isMoralOrientation_of_isMeek1Closed {G : MixedGraph V}
    (hchain : G.IsChainGraph) (hm1 : G.IsMeek1Closed) {D₀ : Digraph V}
    (hD₀ : G.digon.IsMoralOrientation D₀) :
    G.Represents ⟨fun u v ↦ G.arc u v ∨ D₀.Adj u v⟩ := by
  let D : Digraph V := ⟨fun u v ↦ G.arc u v ∨ D₀.Adj u v⟩
  have hD_to : ∀ a b : V, D.Adj a b → G.toDigraph.Adj a b := fun a b hab ↦
    hab.elim (fun ha ↦ (G.toDigraph_adj a b).mpr (.inr ha))
      (fun hd ↦ (G.toDigraph_adj a b).mpr (.inl (hD₀.isOrientationOf.adj_of_adj hd)))
  have hacyc : D.IsAcyclic := by
    rw [Digraph.isAcyclic_iff]
    intro v hvv
    have htr : ∀ {a b : V}, TransGen D.Adj a b →
        TransGen D₀.Adj a b ∨ ∃ x y : V, G.arc x y ∧ ReflTransGen D.Adj y b ∧
          ReflTransGen D.Adj a x := by
      intro a b h
      induction h with
      | @single b hab =>
        exact hab.elim (fun ha ↦ .inr ⟨a, b, ha, .refl, .refl⟩) (fun hd ↦ .inl (.single hd))
      | @tail b c _ hbc ih =>
        rcases ih with hD₀ab | ⟨x, y, hxy, hyb, hax⟩
        · exact hbc.elim
            (fun ha ↦ .inr ⟨b, c, ha, .refl,
              ReflTransGen.mono (fun _ _ ↦ Or.inr) a b hD₀ab.to_reflTransGen⟩)
            (fun hd ↦ .inl (hD₀ab.tail hd))
        · exact .inr ⟨x, y, hxy, hyb.tail hbc, hax⟩
    rcases htr hvv with hD₀vv | ⟨x, y, hxy, hyv, hvx⟩
    · exact hD₀.isAcyclic.not_transGen_self v hD₀vv
    · exact hchain.not_hasPartiallyDirectedCycle
        (hasPartiallyDirectedCycle_iff.mpr ⟨x, y, hxy, ReflTransGen.mono hD_to y x (hyv.trans hvx)⟩)
  have hsk : D.toSimpleGraphInclusive = G.underlyingGraph := by
    ext u v
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, G.underlyingGraph_adj, D]
    constructor
    · rintro ⟨_, (hu | hd) | (hv | hd)⟩
      · exact .inr (.inl hu)
      · exact .inl (hD₀.isOrientationOf.adj_of_adj hd)
      · exact .inr (.inr hv)
      · exact .inl (hD₀.isOrientationOf.adj_of_adj hd).symm
    · rintro (hd | hu | hv)
      · rcases hD₀.isOrientationOf.adj_or_adj_of_adj hd with h1 | h2
        exacts [⟨hd.ne, .inl (.inr h1)⟩, ⟨hd.ne, .inr (.inr h2)⟩]
      · exact ⟨G.ne_of_arc hu, .inl (.inl hu)⟩
      · exact ⟨(G.ne_of_arc hv).symm, .inr (.inl hv)⟩
  refine represents_iff.mpr ⟨hacyc, hsk, fun _ _ ↦ Or.inl, fun u w v h ↦ ?_⟩
  rcases h with ⟨hne, huw, hvw, hnuv, hnvu⟩
  have hnund : ¬ G.underlyingGraph.Adj u v := by
    rw [← hsk, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
    push Not; exact fun _ ↦ ⟨hnuv, hnvu⟩
  refine isVStructure_iff.mpr ⟨hne, ?_, ?_, hnund⟩
  · rcases huw with ha | hd
    · exact ha
    · rcases hvw with hva | hvd
      · exact (hm1 w u ⟨(hD₀.isOrientationOf.adj_of_adj hd).symm, v, hva,
          fun hadj ↦ hnund hadj.symm⟩).elim
      · exact (hD₀.not_isImmorality u w v ⟨hne, hd, hvd,
          fun h1 ↦ hnund (G.adj_underlyingGraph_of_digon (hD₀.isOrientationOf.adj_of_adj h1)),
          fun h2 ↦ hnund (G.adj_underlyingGraph_of_digon
            (hD₀.isOrientationOf.adj_of_adj h2)).symm⟩).elim
  · rcases hvw with ha | hd
    · exact ha
    · rcases huw with hua | hud
      · exact (hm1 w v ⟨(hD₀.isOrientationOf.adj_of_adj hd).symm, u, hua, hnund⟩).elim
      · exact (hD₀.not_isImmorality u w v ⟨hne, hud, hd,
          fun h1 ↦ hnund (G.adj_underlyingGraph_of_digon (hD₀.isOrientationOf.adj_of_adj h1)),
          fun h2 ↦ hnund (G.adj_underlyingGraph_of_digon
            (hD₀.isOrientationOf.adj_of_adj h2)).symm⟩).elim

/-- Every finite Meek-1-closed chain graph with chordal `G.digon` admits a consistent DAG
extension. -/
theorem IsChainGraph.exists_dagExtension_of_isChordal_isMeek1Closed [Finite V] {G : MixedGraph V}
    (hchain : G.IsChainGraph) (hchord : G.digon.IsChordal) (hm1 : G.IsMeek1Closed) :
    ∃ D : Digraph V, G.Represents D :=
  let ⟨_, hD₀⟩ := hchord.exists_isMoralOrientation
  ⟨_, hchain.represents_of_isMoralOrientation_of_isMeek1Closed hm1 hD₀⟩

/-- Every undirected edge `{u, v}` of a finite Meek-1-closed chain graph with chordal `G.digon`
can be oriented `u → v` in a consistent DAG extension `D` of `G`. -/
theorem IsChainGraph.exists_dagExtension_adj_of_isChordal_isMeek1Closed [Finite V]
    {G : MixedGraph V} (hchain : G.IsChainGraph) (hchord : G.digon.IsChordal)
    (hm1 : G.IsMeek1Closed) {u v : V} (huv : G.digon.Adj u v) :
    ∃ D : Digraph V, G.Represents D ∧ D.Adj u v :=
  let ⟨_, hD₀, hadj⟩ := hchord.exists_isMoralOrientation_adj huv
  ⟨_, hchain.represents_of_isMoralOrientation_of_isMeek1Closed hm1 hD₀, .inr hadj⟩

/-- For any vertex `x` and clique `S ⊆ G.digon.neighborSet x` in a finite Meek-1-closed chain graph
with chordal `G.digon`, there exists a consistent DAG extension `D` of `G` with parent set
`D.inNeighborSet x = {p | G.arc p x} ∪ S`. -/
theorem IsChainGraph.exists_dagExtension_inNeighborSet_eq_of_isChordal_isMeek1Closed [Finite V]
    {G : MixedGraph V} (hchain : G.IsChainGraph) (hchord : G.digon.IsChordal)
    (hm1 : G.IsMeek1Closed) (x : V) {S : Set V} (hS_sub : S ⊆ G.digon.neighborSet x)
    (hS_cl : G.digon.IsClique S) :
    ∃ D : Digraph V, G.Represents D ∧ D.inNeighborSet x = {p | G.arc p x} ∪ S := by
  obtain ⟨_, hD₀, hin⟩ := hchord.exists_isMoralOrientation_inNeighborSet_eq x hS_sub hS_cl
  refine ⟨_, hchain.represents_of_isMoralOrientation_of_isMeek1Closed hm1 hD₀, ?_⟩
  ext p
  simp only [Digraph.mem_inNeighborSet_iff, Set.mem_union, Set.mem_ofPred_eq]
  rw [← hin, Digraph.mem_inNeighborSet_iff]

end MeekRules

end MixedGraph
