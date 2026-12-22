module

public import PaperLib.Combinatorics.ImpartialGame.Grundy

/-!
# Stopped Game Digraphs and Impartial Misère-Play Kernels

This module develops the combinatorial theory of stopping a game digraph at a designated terminal
vertex set (`Digraph.stopAt`) and the recursive P/N-position theory of impartial misère-play games
(`Digraph.IsMiserePPosition`, `Digraph.IsMisereNPosition`) on directed graphs `G : Digraph V` with
well-founded reverse move relation `WellFounded (flip G.Adj)`. All results are proved under
standard Lean axioms:

1. **Stopping a game digraph at a terminal set (`Digraph.stopAt`)**:
   - `Digraph.stopAt G T` removes all outgoing arcs from vertices in `T`, making every `s ∈ T` a
     sink while preserving the out-neighborhood of every `s ∉ T`;
   - subdigraph bound `Digraph.stopAt_le`, boundary evaluations `Digraph.stopAt_empty` and
     `Digraph.stopAt_univ`, composition law `Digraph.stopAt_stopAt`, sink characterization
     `Digraph.isSink_stopAt_iff`, and preservation of reverse-move well-foundedness
     `Digraph.stopAt_wellFounded_flip` and out-local finiteness
     `Digraph.IsOutLocallyFinite.stopAt`.
2. **Impartial misère-play P-positions and N-positions**:
   - `Digraph.IsMiserePPosition` and `Digraph.IsMisereNPosition`, where sinks are misère
     N-positions (since the previous player made the last move and lost) and non-sinks satisfy the
     standard negation recurrence;
   - dichotomy `Digraph.isMisereNPosition_iff_not_isMiserePPosition` and sink/non-sink reductions
     (`Digraph.not_isMiserePPosition_of_isSink`, `Digraph.isMiserePPosition_iff_of_not_isSink`,
     `Digraph.isMisereNPosition_of_isSink`, `Digraph.isMisereNPosition_iff_of_not_isSink`).
3. **Misère Berge kernels, sink-deletion normal-play reduction, invariance, and single-heap Nim**:
   - relative and global Berge-style kernel characterizations
     `Digraph.isMiserePPosition_iff_of_invariant` and `Digraph.isMiserePPosition_iff_of_kernel`;
   - sink-deletion reduction `Digraph.isMiserePPosition_iff_isPPosition_induce` identifying misère
     P-positions at non-sinks of `G` with normal-play P-positions of the induced subdigraph on
     `{u : V | ¬ G.IsSink u}`;
   - invariance under `Digraph.Iso` (`Digraph.Iso.isMiserePPosition_iff`,
     `Digraph.Iso.isMisereNPosition_iff`) and forward-invariant `Digraph.induce`
     (`Digraph.Induce.isMiserePPosition_iff`, `Digraph.Induce.isMisereNPosition_iff`);
   - single-heap misère Nim evaluation `Digraph.isMiserePPosition_nimHeap_iff` (`n = 1` is the
     unique misère P-position of `Digraph.nimHeap`).

## Main declarations

- `Digraph.stopAt`, `Digraph.stopAt_adj_iff`, `Digraph.stopAt_stopAt`,
  `Digraph.isSink_stopAt_iff`, `Digraph.stopAt_wellFounded_flip`,
  `Digraph.IsOutLocallyFinite.stopAt`
- `Digraph.IsMiserePPosition`, `Digraph.isMiserePPosition_iff`, `Digraph.IsMisereNPosition`,
  `Digraph.isMisereNPosition_iff`, `Digraph.isMisereNPosition_iff_not_isMiserePPosition`
- `Digraph.isMiserePPosition_iff_of_invariant`, `Digraph.isMiserePPosition_iff_of_kernel`,
  `Digraph.isMiserePPosition_iff_isPPosition_induce`
- `Digraph.Iso.isMiserePPosition_iff`, `Digraph.Iso.isMisereNPosition_iff`,
  `Digraph.Induce.isMiserePPosition_iff`, `Digraph.Induce.isMisereNPosition_iff`
- `Digraph.isMiserePPosition_nimHeap_iff`

## References

* Kahori Komaki, Ryohei Miyadera, Aoi Murakami, *A Variant of Wythoff's Game Defined by
  Hofstadter's G-Sequence*, arXiv:2510.11767 (2025) (source licensed under CC BY 4.0).
-/

public section

open Function Relation Set

namespace Digraph

/-! ### 1. Stopping a game digraph at a terminal set -/

section StopAt
variable {V : Type*}

/-- The digraph `G.stopAt T` obtained from `G` by deleting all outgoing arcs from vertices in `T`,
so that every position in `T` becomes terminal while moves from outside `T` agree with `G`. -/
def stopAt (G : Digraph V) (T : Set V) : Digraph V :=
  ⟨fun u v ↦ u ∉ T ∧ G.Adj u v⟩

/-- Definitional unfolding of `Digraph.stopAt`. -/
lemma stopAt_def (G : Digraph V) (T : Set V) :
    G.stopAt T = ⟨fun u v ↦ u ∉ T ∧ G.Adj u v⟩ := by rfl

/-- Adjacency in `G.stopAt T` holds if and only if the source lies outside `T` and `G.Adj u v`. -/
@[simp, grind =]
theorem stopAt_adj_iff {G : Digraph V} {T : Set V} {u v : V} :
    (G.stopAt T).Adj u v ↔ u ∉ T ∧ G.Adj u v := by rfl

/-- Stopping `G` at any vertex set `T` yields a spanning subdigraph of `G`. -/
theorem stopAt_le (G : Digraph V) (T : Set V) : G.stopAt T ≤ G :=
  fun _ _ h ↦ h.2

/-- Stopping `G` at the empty set leaves `G` unchanged. -/
@[simp]
theorem stopAt_empty (G : Digraph V) : G.stopAt ∅ = G := by
  ext u v
  simp

/-- Stopping `G` at `Set.univ` removes all arcs, yielding `⊥`. -/
@[simp]
theorem stopAt_univ (G : Digraph V) : G.stopAt Set.univ = ⊥ := by
  ext u v
  simp

/-- Iterated stopping at `T₁` and then `T₂` agrees with stopping at `T₁ ∪ T₂`. -/
theorem stopAt_stopAt (G : Digraph V) (T₁ T₂ : Set V) :
    (G.stopAt T₁).stopAt T₂ = G.stopAt (T₁ ∪ T₂) := by
  ext u v
  simp only [stopAt_adj_iff, mem_union, not_or]
  exact ⟨fun ⟨h₂, h₁, hadj⟩ ↦ ⟨⟨h₁, h₂⟩, hadj⟩, fun ⟨⟨h₁, h₂⟩, hadj⟩ ↦ ⟨h₂, h₁, hadj⟩⟩

/-- Every vertex `s ∈ T` has empty out-neighborhood in `G.stopAt T`. -/
theorem outNeighborSet_stopAt_of_mem {G : Digraph V} {T : Set V} {s : V} (hs : s ∈ T) :
    (G.stopAt T).outNeighborSet s = ∅ := by
  ext t
  simp [hs]

/-- Every vertex `s ∉ T` retains the same out-neighborhood in `G.stopAt T` as in `G`. -/
theorem outNeighborSet_stopAt_of_notMem {G : Digraph V} {T : Set V} {s : V} (hs : s ∉ T) :
    (G.stopAt T).outNeighborSet s = G.outNeighborSet s := by
  ext t
  simp [hs]

/-- Every vertex `s ∈ T` is a sink of `G.stopAt T`. -/
theorem isSink_stopAt_of_mem {G : Digraph V} {T : Set V} {s : V} (hs : s ∈ T) :
    (G.stopAt T).IsSink s :=
  isSink_iff.mpr fun _ h ↦ (stopAt_adj_iff.mp h).1 hs

/-- A vertex `s` is a sink of `G.stopAt T` if and only if `s ∈ T` or `s` is a sink of `G`. -/
@[simp]
theorem isSink_stopAt_iff {G : Digraph V} {T : Set V} {s : V} :
    (G.stopAt T).IsSink s ↔ s ∈ T ∨ G.IsSink s := by
  by_cases hs : s ∈ T
  · exact iff_of_true (isSink_stopAt_of_mem hs) (.inl hs)
  · simp only [isSink_iff, stopAt_adj_iff, hs, not_false_eq_true, true_and, false_or]

/-- Stopping `G` at `T` preserves well-foundedness of the reverse move relation. -/
theorem stopAt_wellFounded_flip {G : Digraph V} (hwf : WellFounded (flip G.Adj)) (T : Set V) :
    WellFounded (flip (G.stopAt T).Adj) :=
  Subrelation.wf (fun {_ _} h ↦ (stopAt_adj_iff.mp h).2) hwf

/-- Stopping `G` at `T` preserves out-local finiteness. -/
theorem IsOutLocallyFinite.stopAt {G : Digraph V} (hfin : G.IsOutLocallyFinite) (T : Set V) :
    (G.stopAt T).IsOutLocallyFinite := by
  rw [isOutLocallyFinite_iff] at hfin ⊢
  intro s
  exact (hfin s).subset fun _ ht ↦
    mem_outNeighborSet_iff.mpr (stopAt_adj_iff.mp (mem_outNeighborSet_iff.mp ht)).2

end StopAt

/-! ### 2. Impartial misère-play P-positions and N-positions -/

section MiserePN
variable {V : Type*}

/-- A position `s` in an impartial game digraph `G` with well-founded reverse move relation is a
**misère P-position** (winning for the previous player, losing for the next player to move under
misère play) if `s` is not a sink and no option of `s` is a misère P-position. -/
def IsMiserePPosition (G : Digraph V) (hwf : WellFounded (flip G.Adj)) : V → Prop :=
  hwf.fix fun s f ↦ ¬ G.IsSink s ∧ ∀ t : V, (h : G.Adj s t) → ¬ f t h

/-- Definitional unfolding of `Digraph.IsMiserePPosition`. -/
lemma isMiserePPosition_def (G : Digraph V) (hwf : WellFounded (flip G.Adj)) (s : V) :
    G.IsMiserePPosition hwf s =
      (¬ G.IsSink s ∧ ∀ t : V, G.Adj s t → ¬ G.IsMiserePPosition hwf t) := by
  conv_lhs => rw [IsMiserePPosition, WellFounded.fix_eq]
  rfl

/-- Recursive characterization of `Digraph.IsMiserePPosition`: `s` is a misère P-position if and
only if `s` is not a sink and every option of `s` is not a misère P-position. -/
@[grind =]
theorem isMiserePPosition_iff {G : Digraph V} {hwf : WellFounded (flip G.Adj)} {s : V} :
    G.IsMiserePPosition hwf s ↔
      ¬ G.IsSink s ∧ ∀ t : V, G.Adj s t → ¬ G.IsMiserePPosition hwf t := by
  rw [isMiserePPosition_def]

/-- `Digraph.IsMiserePPosition` is independent of the proof witness `hwf`. -/
theorem isMiserePPosition_congr {G : Digraph V} {hwf₁ hwf₂ : WellFounded (flip G.Adj)} (s : V) :
    G.IsMiserePPosition hwf₁ s ↔ G.IsMiserePPosition hwf₂ s := .rfl

/-- Under misère play, no sink (terminal position) is a misère P-position. -/
theorem not_isMiserePPosition_of_isSink {G : Digraph V} {hwf : WellFounded (flip G.Adj)} {s : V}
    (hs : G.IsSink s) : ¬ G.IsMiserePPosition hwf s :=
  fun h ↦ (isMiserePPosition_iff.mp h).1 hs

/-- Every misère P-position is non-terminal. -/
theorem IsMiserePPosition.not_isSink {G : Digraph V} {hwf : WellFounded (flip G.Adj)} {s : V}
    (hs : G.IsMiserePPosition hwf s) : ¬ G.IsSink s :=
  (isMiserePPosition_iff.mp hs).1

/-- At any non-sink `s`, `s` is a misère P-position if and only if no option of `s` is a misère
P-position. -/
theorem isMiserePPosition_iff_of_not_isSink {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {s : V} (hs : ¬ G.IsSink s) :
    G.IsMiserePPosition hwf s ↔ ∀ t : V, G.Adj s t → ¬ G.IsMiserePPosition hwf t := by
  rw [isMiserePPosition_iff, and_iff_right hs]

/-- A position `s` in an impartial game digraph `G` with well-founded reverse move relation is a
**misère N-position** (winning for the player whose turn it is under misère play) if either `s` is
a sink (so the previous player already made the last move) or `s` has a misère P-position
option. -/
def IsMisereNPosition (G : Digraph V) (hwf : WellFounded (flip G.Adj)) (s : V) : Prop :=
  G.IsSink s ∨ ∃ t : V, G.Adj s t ∧ G.IsMiserePPosition hwf t

/-- Definitional unfolding of `Digraph.IsMisereNPosition`. -/
lemma isMisereNPosition_def (G : Digraph V) (hwf : WellFounded (flip G.Adj)) (s : V) :
    G.IsMisereNPosition hwf s =
      (G.IsSink s ∨ ∃ t : V, G.Adj s t ∧ G.IsMiserePPosition hwf t) := by rfl

/-- Characterization of `Digraph.IsMisereNPosition`: `s` is a misère N-position if and only if `s`
is a sink or admits an option that is a misère P-position. -/
@[grind =]
theorem isMisereNPosition_iff {G : Digraph V} {hwf : WellFounded (flip G.Adj)} {s : V} :
    G.IsMisereNPosition hwf s ↔ G.IsSink s ∨ ∃ t : V, G.Adj s t ∧ G.IsMiserePPosition hwf t := by
  rfl

/-- Two-outcome dichotomy for impartial misère play: a position is a misère N-position if and only
if it is not a misère P-position. -/
theorem isMisereNPosition_iff_not_isMiserePPosition {G : Digraph V}
    {hwf : WellFounded (flip G.Adj)} {s : V} :
    G.IsMisereNPosition hwf s ↔ ¬ G.IsMiserePPosition hwf s := by
  rw [isMisereNPosition_iff, isMiserePPosition_iff]
  by_cases hs : G.IsSink s
  · simp [hs]
  · simp only [hs, false_or, not_false_eq_true, true_and]
    push Not
    rfl

/-- A position `s` is a misère P-position if and only if `s` is not a sink and every option of `s`
is a misère N-position. -/
theorem isMiserePPosition_iff_forall_isMisereNPosition {G : Digraph V}
    {hwf : WellFounded (flip G.Adj)} {s : V} :
    G.IsMiserePPosition hwf s ↔
      ¬ G.IsSink s ∧ ∀ t : V, G.Adj s t → G.IsMisereNPosition hwf t := by
  rw [isMiserePPosition_iff]
  simp only [isMisereNPosition_iff_not_isMiserePPosition]

/-- Every sink (terminal position) is a misère N-position. -/
theorem isMisereNPosition_of_isSink {G : Digraph V} {hwf : WellFounded (flip G.Adj)} {s : V}
    (hs : G.IsSink s) : G.IsMisereNPosition hwf s :=
  isMisereNPosition_iff.mpr (.inl hs)

/-- At any non-sink `s`, `s` is a misère N-position if and only if `s` admits an option that is a
misère P-position. -/
theorem isMisereNPosition_iff_of_not_isSink {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {s : V} (hs : ¬ G.IsSink s) :
    G.IsMisereNPosition hwf s ↔ ∃ t : V, G.Adj s t ∧ G.IsMiserePPosition hwf t := by
  rw [isMisereNPosition_iff, or_iff_right hs]

end MiserePN

/-! ### 3. Misère Berge kernels, sink-deletion reduction, invariance, and Nim heaps -/

section MisereKernel
variable {V : Type*}

/-- **Relative Misère Kernel Characterization.** On any forward-invariant vertex set `D` of a
digraph `G` with well-founded reverse move relation, if a predicate `K : V → Prop` avoids sinks on
`D` (`s ∈ D` and `G.IsSink s` imply `¬ K s`), is internally stable on `D` (`s ∈ D`, `K s`, and
`G.Adj s t` imply `¬ K t`), and externally dominates non-sinks on `D` (`s ∈ D`, `¬ G.IsSink s`,
and `¬ K s` imply some option `t` of `s` satisfies `K t`), then `G.IsMiserePPosition hwf`
coincides with `K` on `D`. -/
theorem isMiserePPosition_iff_of_invariant {G : Digraph V} (hwf : WellFounded (flip G.Adj))
    {D : Set V} {K : V → Prop} (hD : ∀ ⦃s t : V⦄, s ∈ D → G.Adj s t → t ∈ D)
    (hsink : ∀ ⦃s : V⦄, s ∈ D → G.IsSink s → ¬ K s)
    (hstab : ∀ ⦃s t : V⦄, s ∈ D → K s → G.Adj s t → ¬ K t)
    (hdom : ∀ ⦃s : V⦄, s ∈ D → ¬ G.IsSink s → ¬ K s → ∃ t : V, G.Adj s t ∧ K t)
    {s : V} (hs : s ∈ D) : G.IsMiserePPosition hwf s ↔ K s := by
  induction s using hwf.induction with
  | h s ih =>
    rw [isMiserePPosition_iff]
    constructor
    · rintro ⟨hnsink, hall⟩
      by_contra hnK
      obtain ⟨t, hst, hKt⟩ := hdom hs hnsink hnK
      exact hall t hst ((ih t hst (hD hs hst)).mpr hKt)
    · intro hKs
      refine ⟨fun hsk ↦ hsink hs hsk hKs, fun t hst hPt ↦ ?_⟩
      exact hstab hs hKs hst ((ih t hst (hD hs hst)).mp hPt)

/-- **Global Misère Kernel Theorem.** In a digraph `G` with well-founded reverse move relation, if
a predicate `K : V → Prop` avoids sinks, is internally stable, and externally dominates every
non-sink outside `K`, then `K` coincides globally with `G.IsMiserePPosition hwf`. -/
theorem isMiserePPosition_iff_of_kernel {G : Digraph V} (hwf : WellFounded (flip G.Adj))
    {K : V → Prop} (hsink : ∀ s : V, G.IsSink s → ¬ K s)
    (hstab : ∀ ⦃s t : V⦄, K s → G.Adj s t → ¬ K t)
    (hdom : ∀ s : V, ¬ G.IsSink s → ¬ K s → ∃ t : V, G.Adj s t ∧ K t) (s : V) :
    G.IsMiserePPosition hwf s ↔ K s :=
  isMiserePPosition_iff_of_invariant hwf (D := Set.univ) (fun _ _ _ _ ↦ Set.mem_univ _)
    (fun u _ ↦ hsink u) (fun _ _ _ ↦ @hstab _ _) (fun u _ ↦ hdom u) (Set.mem_univ s)

/-- **Sink-Deletion Reduction to Normal Play.** Deleting all sinks of `G` identifies misère
P-positions at non-sink vertices `x : {u : V | ¬ G.IsSink u}` of `G` with normal-play P-positions
of the induced subdigraph `G.induce {u : V | ¬ G.IsSink u}`. -/
theorem isMiserePPosition_iff_isPPosition_induce {G : Digraph V}
    (hwf : WellFounded (flip G.Adj))
    (hwfS : WellFounded (flip (G.induce {u : V | ¬ G.IsSink u}).Adj))
    (x : {u : V | ¬ G.IsSink u}) :
    G.IsMiserePPosition hwf x.val ↔ (G.induce {u : V | ¬ G.IsSink u}).IsPPosition hwfS x := by
  induction x using hwfS.induction with
  | h x ih =>
    rw [isMiserePPosition_iff_of_not_isSink x.property, isPPosition_iff]
    constructor
    · intro hx y hxy
      exact (ih y hxy).not.mp (hx y.val (induce_adj.mp hxy))
    · intro hx t hxt
      by_cases ht : G.IsSink t
      · exact not_isMiserePPosition_of_isSink ht
      · exact (ih ⟨t, ht⟩ (induce_adj.mpr hxt)).not.mpr (hx ⟨t, ht⟩ (induce_adj.mpr hxt))

/-- Digraph isomorphisms preserve and reflect misère P-positions. -/
theorem Iso.isMiserePPosition_iff {W : Type*} {G : Digraph V} {H : Digraph W} (φ : G.Iso H)
    (hwfG : WellFounded (flip G.Adj)) (hwfH : WellFounded (flip H.Adj)) (s : V) :
    H.IsMiserePPosition hwfH (φ s) ↔ G.IsMiserePPosition hwfG s := by
  induction s using hwfG.induction with
  | h s ih =>
    rw [Digraph.isMiserePPosition_iff, Digraph.isMiserePPosition_iff, φ.isSink_iff]
    refine and_congr_right fun _ ↦ ⟨fun h t hst ↦ ?_, fun h u hsu ↦ ?_⟩
    · exact (ih t hst).not.mp (h (φ t) (φ.map_rel_iff.mpr hst))
    · obtain ⟨t, rfl⟩ := φ.surjective u
      have hst : G.Adj s t := φ.map_rel_iff.mp hsu
      exact (ih t hst).not.mpr (h t hst)

/-- Digraph isomorphisms preserve and reflect misère N-positions. -/
theorem Iso.isMisereNPosition_iff {W : Type*} {G : Digraph V} {H : Digraph W} (φ : G.Iso H)
    (hwfG : WellFounded (flip G.Adj)) (hwfH : WellFounded (flip H.Adj)) (s : V) :
    H.IsMisereNPosition hwfH (φ s) ↔ G.IsMisereNPosition hwfG s := by
  rw [isMisereNPosition_iff_not_isMiserePPosition, isMisereNPosition_iff_not_isMiserePPosition,
    φ.isMiserePPosition_iff]

private lemma induce_isSink_iff_of_invariant {G : Digraph V} {S : Set V}
    (hS : ∀ ⦃s t : V⦄, s ∈ S → G.Adj s t → t ∈ S) (x : S) :
    (G.induce S).IsSink x ↔ G.IsSink x.val := by
  simp only [isSink_iff, induce_adj]
  exact ⟨fun hx t hxt ↦ hx ⟨t, hS x.property hxt⟩ hxt, fun hx y hxy ↦ hx y.val hxy⟩

/-- On a forward-closed vertex subset `S`, a vertex `x : S` is a misère P-position of `G.induce S`
if and only if `x.1` is a misère P-position of `G`. -/
theorem Induce.isMiserePPosition_iff {G : Digraph V} (hwf : WellFounded (flip G.Adj)) {S : Set V}
    (hS : ∀ ⦃s t : V⦄, s ∈ S → G.Adj s t → t ∈ S)
    (hwfS : WellFounded (flip (G.induce S).Adj)) (x : S) :
    (G.induce S).IsMiserePPosition hwfS x ↔ G.IsMiserePPosition hwf x.val := by
  induction x using hwfS.induction with
  | h x ih =>
    rw [Digraph.isMiserePPosition_iff, Digraph.isMiserePPosition_iff,
      induce_isSink_iff_of_invariant hS x]
    refine and_congr_right fun _ ↦ ⟨fun hx t hxt ↦ ?_, fun hx y hxy ↦ ?_⟩
    · have htS : t ∈ S := hS x.property hxt
      exact (ih ⟨t, htS⟩ (induce_adj.mpr hxt)).not.mp (hx ⟨t, htS⟩ (induce_adj.mpr hxt))
    · exact (ih y hxy).not.mpr (hx y.val (induce_adj.mp hxy))

/-- On a forward-closed vertex subset `S`, a vertex `x : S` is a misère N-position of `G.induce S`
if and only if `x.1` is a misère N-position of `G`. -/
theorem Induce.isMisereNPosition_iff {G : Digraph V} (hwf : WellFounded (flip G.Adj)) {S : Set V}
    (hS : ∀ ⦃s t : V⦄, s ∈ S → G.Adj s t → t ∈ S)
    (hwfS : WellFounded (flip (G.induce S).Adj)) (x : S) :
    (G.induce S).IsMisereNPosition hwfS x ↔ G.IsMisereNPosition hwf x.val := by
  rw [isMisereNPosition_iff_not_isMiserePPosition, isMisereNPosition_iff_not_isMiserePPosition,
    Induce.isMiserePPosition_iff hwf hS hwfS x]

end MisereKernel

section NimHeap

/-- In single-heap misère Nim (`Digraph.nimHeap`), heap size `n = 1` is the unique misère
P-position: `0` is a sink (so the previous player already took the last token), `1` forces the
next player to take the last token (`1 → 0`), and every heap of size `n ≥ 2` admits the winning
move `n → 1`. -/
@[simp]
theorem isMiserePPosition_nimHeap_iff {n : ℕ} :
    nimHeap.IsMiserePPosition nimHeap_wellFounded_flip n ↔ n = 1 := by
  refine isMiserePPosition_iff_of_kernel nimHeap_wellFounded_flip (K := (· = 1))
    (fun s hs h1 ↦ ?_) (fun s t hs hst ↦ ?_) (fun s hns hn1 ↦ ?_) n
  · subst h1
    exact isSink_iff.mp hs 0 (nimHeap_adj_iff.mpr Nat.zero_lt_one)
  · subst hs
    have ht : t < 1 := nimHeap_adj_iff.mp hst
    omega
  · have hpos : 0 < s := by
      by_contra h0
      have hs0 : s = 0 := by omega
      subst hs0
      exact hns (isSink_iff.mpr fun m hm ↦ Nat.not_lt_zero m (nimHeap_adj_iff.mp hm))
    exact ⟨1, nimHeap_adj_iff.mpr (by omega), rfl⟩

end NimHeap

end Digraph
