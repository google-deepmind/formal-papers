module

public import PaperLib.Combinatorics.HereditaryGraph.Age
public import PaperLib.Combinatorics.SimpleGraph.VertexCritical

/-!
# Layered Grid Patterns and Pattern-Free Graph Classes

Reusable foundations for Duron–Mählmann–Toruńczyk layered `(m, r)`-patterns on `Fin m × Fin r`
and `(m, r)`-pattern-free simple graphs and hereditary graph classes:
vertical layers `patternLayer`, horizontal rows `patternRow`, half-graph and consecutive-layer
pattern relations (`IsHalfGraphRel`, `IsPatternLayerRel`), `(m, r)`-patterns (`IsPattern`),
pattern-freeness on graphs and graph classes (`IsPatternFreeAt`, `IsPatternFree`,
`GraphClass.IsPatternFreeAt`, `GraphClass.IsPatternFree`), complement duality, sub-pattern
pullbacks along row order embeddings and contiguous layer slices, graph-age pattern-freeness
reduction, consecutive-layer non-degeneracy, half-graph row-slice nesting and
neighborhood-difference bounds, and canonical matching-pattern and homogeneous-class benchmarks.

## Main declarations

- **Layers, rows & pattern relations**: `SimpleGraph.patternLayer`, `SimpleGraph.patternRow`,
  `SimpleGraph.patternAdjBetween`, `SimpleGraph.IsHalfGraphRel`,
  `SimpleGraph.IsPatternLayerRel`, `SimpleGraph.isPatternLayerRel_iff_six`,
  `SimpleGraph.natAbs_sub_gt_one_iff`.
- **`(m, r)`-patterns & pattern-freeness**: `SimpleGraph.IsPattern`,
  `SimpleGraph.IsPatternFreeAt`, `SimpleGraph.IsPatternFree`,
  `SimpleGraph.GraphClass.IsPatternFreeAt`, `SimpleGraph.GraphClass.IsPatternFree`.
- **Closure, sub-pattern restriction & age reduction**: `SimpleGraph.IsHalfGraphRel.not`,
  `SimpleGraph.IsPatternLayerRel.not`, `SimpleGraph.IsPattern.compl`,
  `SimpleGraph.isPattern_compl_iff`, `SimpleGraph.isPatternFreeAt_compl_iff`,
  `SimpleGraph.isPatternFree_compl_iff`, `SimpleGraph.subpattern`,
  `SimpleGraph.subpatternEmbedding`, `SimpleGraph.IsPattern.subpattern`,
  `SimpleGraph.subpatternRows`, `SimpleGraph.subpatternRowsEmbedding`,
  `SimpleGraph.IsPattern.subpatternRows`, `SimpleGraph.IsPatternFreeAt.mono`,
  `SimpleGraph.IsPatternFreeAt.of_embedding`, `SimpleGraph.IsPatternFreeAt.induce`,
  `SimpleGraph.Iso.isPatternFreeAt_iff`, `SimpleGraph.isHereditaryGraphClass_isPatternFreeAt`,
  `SimpleGraph.age_isPatternFreeAt_iff`, `SimpleGraph.age_isPatternFree_iff`.
- **Consecutive-layer non-degeneracy & half-graph nesting**:
  `SimpleGraph.IsPatternLayerRel.exists_true_and_exists_false`,
  `SimpleGraph.IsPattern.not_isCompleteBetween_of_succ`,
  `SimpleGraph.IsPattern.not_isAntiCompleteBetween_of_succ`,
  `SimpleGraph.IsPatternLayerRel.isHalfGraphRel_of_subset`,
  `SimpleGraph.IsPattern.isHalfGraphRel_of_neighborSet_subset`,
  `SimpleGraph.rowSlice`, `SimpleGraph.IsHalfGraphRel.rowSlice_injective`,
  `SimpleGraph.IsHalfGraphRel.rowSlice_subset_total`,
  `SimpleGraph.IsHalfGraphRel.exists_rowSlice_sdiff_card_ge`,
  `SimpleGraph.IsHalfGraphRel.exists_rowSlice_sdiff_card_ge_of_le`,
  `SimpleGraph.IsHalfGraphRel.exists_neighborSet_inter_patternLayer_sdiff_natCard_ge`.
- **Benchmarks**: `SimpleGraph.matchingPattern`, `SimpleGraph.isPattern_matchingPattern`,
  `SimpleGraph.isPatternFreeAt_top_two_two`, `SimpleGraph.isPatternFreeAt_bot_two_two`,
  `SimpleGraph.isPatternFreeAt_cliqueOrIndepClass`,
  `SimpleGraph.isPatternFree_cliqueOrIndepClass`, `SimpleGraph.not_isPatternFree_univ`,
  `SimpleGraph.not_isPatternFreeAt_top_fin_two_one_two`,
  `SimpleGraph.not_isPatternFreeAt_top_fin_two_two_one`.

## References

* Robert Brignall, *Hereditary pattern-free classes are not always 2-wqo*, arXiv:2607.22921
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Layers, Rows, Pattern Relations, and `(m, r)`-Patterns -/

section Defs

/-- The `j`th vertical layer `{(i, j) | i : Fin m}` of the `Fin m × Fin r` pattern grid. -/
def patternLayer (m : ℕ) {r : ℕ} (j : Fin r) : Set (Fin m × Fin r) :=
  {p | p.2 = j}

lemma patternLayer_def (m : ℕ) {r : ℕ} (j : Fin r) :
    patternLayer m j = {p | p.2 = j} := rfl

@[simp, grind =]
lemma mem_patternLayer_iff {m r : ℕ} {j : Fin r} {p : Fin m × Fin r} :
    p ∈ patternLayer m j ↔ p.2 = j := Iff.rfl

/-- The `j`th layer equals the range of the vertical embedding `i ↦ (i, j)`. -/
lemma patternLayer_eq_range (m : ℕ) {r : ℕ} (j : Fin r) :
    patternLayer m j = Set.range (fun i : Fin m ↦ (i, j)) :=
  Set.ext fun ⟨i, _⟩ ↦ ⟨fun h ↦ ⟨i, Prod.ext rfl h.symm⟩, fun ⟨_, h⟩ ↦ (congrArg Prod.snd h).symm⟩

/-- Distinct layer indices determine disjoint vertical layers in `Fin m × Fin r`. -/
lemma disjoint_patternLayer_of_ne {m r : ℕ} {j j' : Fin r} (h : j ≠ j') :
    Disjoint (patternLayer m j) (patternLayer m j') :=
  Set.disjoint_left.mpr fun _ hp hp' ↦ h (hp.symm.trans hp')

/-- The `i`th horizontal row `{(i, j) | j : Fin r}` of the `Fin m × Fin r` pattern grid. -/
def patternRow {m : ℕ} (r : ℕ) (i : Fin m) : Set (Fin m × Fin r) :=
  {p | p.1 = i}

lemma patternRow_def {m : ℕ} (r : ℕ) (i : Fin m) :
    patternRow r i = {p | p.1 = i} := rfl

@[simp, grind =]
lemma mem_patternRow_iff {m r : ℕ} {i : Fin m} {p : Fin m × Fin r} :
    p ∈ patternRow r i ↔ p.1 = i := Iff.rfl

/-- The `i`th row equals the range of the horizontal embedding `j ↦ (i, j)`. -/
lemma patternRow_eq_range {m : ℕ} (r : ℕ) (i : Fin m) :
    patternRow r i = Set.range (fun j : Fin r ↦ (i, j)) :=
  Set.ext fun ⟨_, j⟩ ↦ ⟨fun h ↦ ⟨j, Prod.ext h.symm rfl⟩, fun ⟨_, h⟩ ↦ (congrArg Prod.fst h).symm⟩

/-- Distinct row indices determine disjoint horizontal rows in `Fin m × Fin r`. -/
lemma disjoint_patternRow_of_ne {m r : ℕ} {i i' : Fin m} (h : i ≠ i') :
    Disjoint (patternRow r i) (patternRow r i') :=
  Set.disjoint_left.mpr fun _ hp hp' ↦ h (hp.symm.trans hp')

/-- The binary relation on row indices `Fin m` induced by adjacency in `P` from layer `j` to
layer `j'`. -/
def patternAdjBetween {m r : ℕ} (P : SimpleGraph (Fin m × Fin r)) (j j' : Fin r)
    (i i' : Fin m) : Prop :=
  P.Adj (i, j) (i', j')

lemma patternAdjBetween_def {m r : ℕ} (P : SimpleGraph (Fin m × Fin r)) (j j' : Fin r)
    (i i' : Fin m) :
    P.patternAdjBetween j j' i i' = P.Adj (i, j) (i', j') := rfl

@[simp, grind =]
lemma patternAdjBetween_apply {m r : ℕ} (P : SimpleGraph (Fin m × Fin r)) (j j' : Fin r)
    (i i' : Fin m) :
    P.patternAdjBetween j j' i i' ↔ P.Adj (i, j) (i', j') := Iff.rfl

/-- Decidability of `patternAdjBetween` when `P.Adj` is decidable. -/
instance instDecidableRelPatternAdjBetween {m r : ℕ} (P : SimpleGraph (Fin m × Fin r))
    [DecidableRel P.Adj] (j j' : Fin r) : DecidableRel (P.patternAdjBetween j j') :=
  fun i i' ↦ inferInstanceAs (Decidable (P.Adj (i, j) (i', j')))

/-- A binary relation `R` on a linearly ordered type `α` is a **half-graph relation** if it
coincides extensionally with one of the four order comparisons `<`, `≤`, `>`, or `≥`. -/
def IsHalfGraphRel {α : Type*} [LinearOrder α] (R : α → α → Prop) : Prop :=
  (∀ i i', R i i' ↔ i < i') ∨ (∀ i i', R i i' ↔ i ≤ i') ∨
    (∀ i i', R i i' ↔ i' < i) ∨ (∀ i i', R i i' ↔ i' ≤ i)

lemma isHalfGraphRel_def {α : Type*} [LinearOrder α] (R : α → α → Prop) :
    IsHalfGraphRel R =
      ((∀ i i', R i i' ↔ i < i') ∨ (∀ i i', R i i' ↔ i ≤ i') ∨
        (∀ i i', R i i' ↔ i' < i) ∨ (∀ i i', R i i' ↔ i' ≤ i)) := rfl

@[grind =]
lemma isHalfGraphRel_iff {α : Type*} [LinearOrder α] {R : α → α → Prop} :
    IsHalfGraphRel R ↔
      (∀ i i', R i i' ↔ i < i') ∨ (∀ i i', R i i' ↔ i ≤ i') ∨
        (∀ i i', R i i' ↔ i' < i) ∨ (∀ i i', R i i' ↔ i' ≤ i) := Iff.rfl

/-- A binary relation `R` on a linearly ordered type `α` is a **consecutive-layer pattern
relation** if it coincides extensionally with `=`, `≠`, or one of the four half-graph order
relations `<`, `≤`, `>`, `≥`. -/
def IsPatternLayerRel {α : Type*} [LinearOrder α] (R : α → α → Prop) : Prop :=
  (∀ i i', R i i' ↔ i = i') ∨ (∀ i i', R i i' ↔ i ≠ i') ∨ IsHalfGraphRel R

lemma isPatternLayerRel_def {α : Type*} [LinearOrder α] (R : α → α → Prop) :
    IsPatternLayerRel R =
      ((∀ i i', R i i' ↔ i = i') ∨ (∀ i i', R i i' ↔ i ≠ i') ∨ IsHalfGraphRel R) := rfl

@[grind =]
lemma isPatternLayerRel_iff {α : Type*} [LinearOrder α] {R : α → α → Prop} :
    IsPatternLayerRel R ↔
      (∀ i i', R i i' ↔ i = i') ∨ (∀ i i', R i i' ↔ i ≠ i') ∨ IsHalfGraphRel R := Iff.rfl

/-- Explicit six-way characterization of `IsPatternLayerRel` across `=`, `≠`, `<`, `≤`, `>`, and
`≥`. -/
lemma isPatternLayerRel_iff_six {α : Type*} [LinearOrder α] {R : α → α → Prop} :
    IsPatternLayerRel R ↔
      (∀ i i', R i i' ↔ i = i') ∨ (∀ i i', R i i' ↔ i ≠ i') ∨
        (∀ i i', R i i' ↔ i < i') ∨ (∀ i i', R i i' ↔ i ≤ i') ∨
        (∀ i i', R i i' ↔ i' < i) ∨ (∀ i i', R i i' ↔ i' ≤ i) := Iff.rfl

/-- Two layer indices `j, j' : Fin r` lie at distance strictly greater than `1` if and only if one
exceeds the other by at least `2`. -/
lemma natAbs_sub_gt_one_iff {r : ℕ} (j j' : Fin r) :
    1 < Int.natAbs ((j : ℤ) - (j' : ℤ)) ↔ j.val + 2 ≤ j'.val ∨ j'.val + 2 ≤ j.val := by
  omega

/-- A simple graph `P` on `Fin m × Fin r` is an **`(m, r)`-pattern** if:
1. every vertical layer `patternLayer m j` is a clique or an independent set in `P`,
2. any two non-consecutive layers (`|j - j'| > 1`) are complete or anti-complete to one another,
3. adjacency between each consecutive pair of layers `j` and `j + 1` is governed by one of the six
   pattern relations `{=, ≠, <, ≤, >, ≥}` on row indices `Fin m`. -/
def IsPattern {m r : ℕ} (P : SimpleGraph (Fin m × Fin r)) : Prop :=
  (∀ j : Fin r, P.IsClique (patternLayer m j) ∨ P.IsIndepSet (patternLayer m j)) ∧
    (∀ j j' : Fin r, 1 < Int.natAbs ((j : ℤ) - (j' : ℤ)) →
      P.IsCompleteBetween (patternLayer m j) (patternLayer m j') ∨
        P.IsAntiCompleteBetween (patternLayer m j) (patternLayer m j')) ∧
    (∀ j j' : Fin r, j'.val = j.val + 1 → IsPatternLayerRel (P.patternAdjBetween j j'))

lemma isPattern_def {m r : ℕ} (P : SimpleGraph (Fin m × Fin r)) :
    P.IsPattern =
      ((∀ j : Fin r, P.IsClique (patternLayer m j) ∨ P.IsIndepSet (patternLayer m j)) ∧
        (∀ j j' : Fin r, 1 < Int.natAbs ((j : ℤ) - (j' : ℤ)) →
          P.IsCompleteBetween (patternLayer m j) (patternLayer m j') ∨
            P.IsAntiCompleteBetween (patternLayer m j) (patternLayer m j')) ∧
        (∀ j j' : Fin r, j'.val = j.val + 1 → IsPatternLayerRel (P.patternAdjBetween j j'))) := rfl

@[grind =]
theorem isPattern_iff {m r : ℕ} {P : SimpleGraph (Fin m × Fin r)} :
    P.IsPattern ↔
      (∀ j : Fin r, P.IsClique (patternLayer m j) ∨ P.IsIndepSet (patternLayer m j)) ∧
        (∀ j j' : Fin r, 1 < Int.natAbs ((j : ℤ) - (j' : ℤ)) →
          P.IsCompleteBetween (patternLayer m j) (patternLayer m j') ∨
            P.IsAntiCompleteBetween (patternLayer m j) (patternLayer m j')) ∧
        (∀ j j' : Fin r, j'.val = j.val + 1 → IsPatternLayerRel (P.patternAdjBetween j j')) :=
            Iff.rfl

/-- Every vertical layer of an `(m, r)`-pattern is either a clique or an independent set. -/
theorem IsPattern.layer_clique_or_indep {m r : ℕ} {P : SimpleGraph (Fin m × Fin r)}
    (hP : P.IsPattern) (j : Fin r) :
    P.IsClique (patternLayer m j) ∨ P.IsIndepSet (patternLayer m j) :=
  hP.1 j

/-- Any two layers at index distance strictly greater than `1` in an `(m, r)`-pattern are either
complete or anti-complete to one another. -/
theorem IsPattern.complete_or_antiComplete_of_natAbs_gt_one {m r : ℕ}
    {P : SimpleGraph (Fin m × Fin r)} (hP : P.IsPattern) {j j' : Fin r}
    (h : 1 < Int.natAbs ((j : ℤ) - (j' : ℤ))) :
    P.IsCompleteBetween (patternLayer m j) (patternLayer m j') ∨
      P.IsAntiCompleteBetween (patternLayer m j) (patternLayer m j') :=
  hP.2.1 j j' h

/-- Adjacency between consecutive layers `j` and `j + 1` of an `(m, r)`-pattern belongs to
`{=, ≠, <, ≤, >, ≥}` on row indices. -/
theorem IsPattern.isPatternLayerRel_of_succ {m r : ℕ} {P : SimpleGraph (Fin m × Fin r)}
    (hP : P.IsPattern) {j j' : Fin r} (h : j'.val = j.val + 1) :
    IsPatternLayerRel (P.patternAdjBetween j j') :=
  hP.2.2 j j' h

/-- A simple graph `G` is **`(m, r)`-pattern-free** if no `(m, r)`-pattern embeds into `G` as an
induced subgraph. -/
def IsPatternFreeAt {V : Type*} (G : SimpleGraph V) (m r : ℕ) : Prop :=
  ∀ P : SimpleGraph (Fin m × Fin r), P.IsPattern → G.IsInducedSubgraphFree P

lemma isPatternFreeAt_def {V : Type*} (G : SimpleGraph V) (m r : ℕ) :
    G.IsPatternFreeAt m r =
      (∀ P : SimpleGraph (Fin m × Fin r), P.IsPattern → G.IsInducedSubgraphFree P) := rfl

@[grind =]
theorem isPatternFreeAt_iff {V : Type*} {G : SimpleGraph V} {m r : ℕ} :
    G.IsPatternFreeAt m r ↔
      ∀ P : SimpleGraph (Fin m × Fin r), P.IsPattern → G.IsInducedSubgraphFree P := Iff.rfl

/-- Characterization of `(m, r)`-pattern-freeness via emptiness of induced embeddings `P ↪g G`. -/
theorem isPatternFreeAt_iff_isEmpty_embedding {V : Type*} (G : SimpleGraph V) (m r : ℕ) :
    G.IsPatternFreeAt m r ↔ ∀ P : SimpleGraph (Fin m × Fin r), P.IsPattern → IsEmpty (P ↪g G) :=
  forall₂_congr fun P _ ↦ G.isInducedSubgraphFree_iff P

/-- A simple graph `G` is **pattern-free** if it is `(m, r)`-pattern-free for some positive
integers `m, r ≥ 1`. -/
def IsPatternFree {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ m r : ℕ, 0 < m ∧ 0 < r ∧ G.IsPatternFreeAt m r

lemma isPatternFree_def {V : Type*} (G : SimpleGraph V) :
    G.IsPatternFree = (∃ m r : ℕ, 0 < m ∧ 0 < r ∧ G.IsPatternFreeAt m r) := rfl

@[grind =]
theorem isPatternFree_iff {V : Type*} {G : SimpleGraph V} :
    G.IsPatternFree ↔ ∃ m r : ℕ, 0 < m ∧ 0 < r ∧ G.IsPatternFreeAt m r := Iff.rfl

namespace GraphClass

/-- A graph class `X` is **`(m, r)`-pattern-free** if every graph `G` in `X` is
`(m, r)`-pattern-free. -/
def IsPatternFreeAt (X : GraphClass) (m r : ℕ) : Prop :=
  ∀ ⦃V : Type⦄ (G : SimpleGraph V), X G → G.IsPatternFreeAt m r

lemma isPatternFreeAt_def (X : GraphClass) (m r : ℕ) :
    X.IsPatternFreeAt m r = (∀ ⦃V : Type⦄ (G : SimpleGraph V), X G → G.IsPatternFreeAt m r) := rfl

@[simp, grind =]
lemma isPatternFreeAt_iff {X : GraphClass} {m r : ℕ} :
    X.IsPatternFreeAt m r ↔ ∀ ⦃V : Type⦄ (G : SimpleGraph V), X G → G.IsPatternFreeAt m r :=
  Iff.rfl

/-- A graph class `X` is **pattern-free** if there exist positive integers `m, r ≥ 1` such that
`X` is `(m, r)`-pattern-free. -/
def IsPatternFree (X : GraphClass) : Prop :=
  ∃ m r : ℕ, 0 < m ∧ 0 < r ∧ X.IsPatternFreeAt m r

lemma isPatternFree_def (X : GraphClass) :
    X.IsPatternFree = (∃ m r : ℕ, 0 < m ∧ 0 < r ∧ X.IsPatternFreeAt m r) := rfl

@[grind =]
theorem isPatternFree_iff {X : GraphClass} :
    X.IsPatternFree ↔ ∃ m r : ℕ, 0 < m ∧ 0 < r ∧ X.IsPatternFreeAt m r := Iff.rfl

/-- Downward monotonicity of `(m, r)`-pattern-freeness under graph-class inclusion. -/
theorem IsPatternFreeAt.mono_class {X Y : GraphClass} {m r : ℕ} (hXY : X.Subset Y)
    (hY : Y.IsPatternFreeAt m r) : X.IsPatternFreeAt m r :=
  fun _ G hG ↦ hY G (hXY G hG)

/-- Downward monotonicity of pattern-freeness under graph-class inclusion. -/
theorem IsPatternFree.mono_class {X Y : GraphClass} (hXY : X.Subset Y)
    (hY : Y.IsPatternFree) : X.IsPatternFree := by
  obtain ⟨m, r, hm, hr, hfree⟩ := hY
  exact ⟨m, r, hm, hr, hfree.mono_class hXY⟩

end GraphClass

end Defs

/-! ### 2. Closure and Sub-Pattern Restriction -/

section Closure

/-- Pointwise negation preserves half-graph relations, swapping `<` with `≥` and `≤` with `>`. -/
theorem IsHalfGraphRel.not {α : Type*} [LinearOrder α] {R : α → α → Prop}
    (h : IsHalfGraphRel R) : IsHalfGraphRel (fun i i' ↦ ¬ R i i') := by
  rcases h with hlt | hle | hgt | hge
  · exact Or.inr (Or.inr (Or.inr fun i i' ↦ (not_congr (hlt i i')).trans not_lt))
  · exact Or.inr (Or.inr (Or.inl fun i i' ↦ (not_congr (hle i i')).trans not_le))
  · exact Or.inr (Or.inl fun i i' ↦ (not_congr (hgt i i')).trans not_lt)
  · exact Or.inl fun i i' ↦ (not_congr (hge i i')).trans not_le

/-- Pointwise negation preserves consecutive-layer pattern relations `{=, ≠, <, ≤, >, ≥}`. -/
theorem IsPatternLayerRel.not {α : Type*} [LinearOrder α] {R : α → α → Prop}
    (h : IsPatternLayerRel R) : IsPatternLayerRel (fun i i' ↦ ¬ R i i') := by
  rcases h with heq | hne | hhalf
  · exact Or.inr (Or.inl fun i i' ↦ not_congr (heq i i'))
  · exact Or.inl fun i i' ↦ (not_congr (hne i i')).trans not_ne_iff
  · exact Or.inr (Or.inr hhalf.not)

/-- Pulling back a half-graph relation along an `OrderEmbedding` yields a half-graph relation. -/
theorem IsHalfGraphRel.comap {α β : Type*} [LinearOrder α] [LinearOrder β] {R : β → β → Prop}
    (h : IsHalfGraphRel R) (σ : α ↪o β) : IsHalfGraphRel (fun i i' ↦ R (σ i) (σ i')) := by
  rcases h with hlt | hle | hgt | hge
  · exact Or.inl fun i i' ↦ (hlt (σ i) (σ i')).trans σ.lt_iff_lt
  · exact Or.inr (Or.inl fun i i' ↦ (hle (σ i) (σ i')).trans σ.map_rel_iff)
  · exact Or.inr (Or.inr (Or.inl fun i i' ↦ (hgt (σ i) (σ i')).trans σ.lt_iff_lt))
  · exact Or.inr (Or.inr (Or.inr fun i i' ↦ (hge (σ i) (σ i')).trans σ.map_rel_iff))

/-- Pulling back a consecutive-layer pattern relation along an `OrderEmbedding` yields a
consecutive-layer pattern relation. -/
theorem IsPatternLayerRel.comap {α β : Type*} [LinearOrder α] [LinearOrder β] {R : β → β → Prop}
    (h : IsPatternLayerRel R) (σ : α ↪o β) : IsPatternLayerRel (fun i i' ↦ R (σ i) (σ i')) := by
  rcases h with heq | hne | hhalf
  · exact Or.inl fun i i' ↦ (heq (σ i) (σ i')).trans σ.injective.eq_iff
  · exact Or.inr (Or.inl fun i i' ↦ (hne (σ i) (σ i')).trans σ.injective.ne_iff)
  · exact Or.inr (Or.inr (hhalf.comap σ))

/-- The graph complement of an `(m, r)`-pattern is an `(m, r)`-pattern. -/
theorem IsPattern.compl {m r : ℕ} {P : SimpleGraph (Fin m × Fin r)} (hP : P.IsPattern) :
    Pᶜ.IsPattern := by
  refine ⟨fun j ↦ ?_, fun j j' hdist ↦ ?_, fun j j' hjj' ↦ ?_⟩
  · rw [isClique_compl, isIndepSet_compl]
    exact (hP.layer_clique_or_indep j).symm
  · have hne : j ≠ j' := by rintro rfl; simp at hdist
    have hdisj : Disjoint (patternLayer m j) (patternLayer m j') := disjoint_patternLayer_of_ne hne
    rcases hP.complete_or_antiComplete_of_natAbs_gt_one hdist with hcomp | hanti
    · refine Or.inr (isAntiCompleteBetween_iff.mpr fun u hu v hv hadj ↦ ?_)
      exact hadj.2 (hcomp hu hv)
    · exact Or.inl (isCompleteBetween_compl_iff.mpr ⟨hdisj, hanti⟩)
  · have hne : j ≠ j' := fun h ↦ by have := congrArg Fin.val h; omega
    have heq : Pᶜ.patternAdjBetween j j' = fun i i' ↦ ¬ P.patternAdjBetween j j' i i' := by
      ext i i'
      simp only [patternAdjBetween_apply, compl_adj, ne_eq]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun hp ↦ hne (congrArg Prod.snd hp), h⟩⟩
    rw [heq]
    exact (hP.isPatternLayerRel_of_succ hjj').not

/-- A graph on `Fin m × Fin r` is an `(m, r)`-pattern if and only if its complement is an
`(m, r)`-pattern. -/
@[simp]
theorem isPattern_compl_iff {m r : ℕ} {P : SimpleGraph (Fin m × Fin r)} :
    Pᶜ.IsPattern ↔ P.IsPattern :=
  ⟨fun h ↦ compl_compl P ▸ h.compl, IsPattern.compl⟩

/-- A simple graph `G` is `(m, r)`-pattern-free if and only if its complement `Gᶜ` is
`(m, r)`-pattern-free. -/
@[simp]
theorem isPatternFreeAt_compl_iff {V : Type*} {G : SimpleGraph V} {m r : ℕ} :
    Gᶜ.IsPatternFreeAt m r ↔ G.IsPatternFreeAt m r := by
  suffices ∀ {H : SimpleGraph V}, H.IsPatternFreeAt m r → Hᶜ.IsPatternFreeAt m r from
    ⟨fun h ↦ compl_compl G ▸ this h, this⟩
  intro H hH P hP
  rw [← compl_compl P, isInducedSubgraphFree_compl_iff]
  exact hH Pᶜ hP.compl

/-- A simple graph `G` is pattern-free if and only if its complement `Gᶜ` is pattern-free. -/
@[simp]
theorem isPatternFree_compl_iff {V : Type*} {G : SimpleGraph V} :
    Gᶜ.IsPatternFree ↔ G.IsPatternFree := by
  simp only [isPatternFree_iff, isPatternFreeAt_compl_iff]

/-- Pullback of a graph `P` on `Fin m × Fin r` along a strictly increasing row map
`σ : Fin m' ↪o Fin m` and a contiguous layer slice starting at `j₀` (`j₀ + r' ≤ r`). -/
def subpattern {m m' r r' : ℕ} (P : SimpleGraph (Fin m × Fin r)) (σ : Fin m' ↪o Fin m)
    (j₀ : ℕ) (hj₀ : j₀ + r' ≤ r) : SimpleGraph (Fin m' × Fin r') :=
  P.comap (fun p ↦ (σ p.1, ⟨j₀ + p.2.val, by omega⟩))

lemma subpattern_def {m m' r r' : ℕ} (P : SimpleGraph (Fin m × Fin r)) (σ : Fin m' ↪o Fin m)
    (j₀ : ℕ) (hj₀ : j₀ + r' ≤ r) :
    P.subpattern σ j₀ hj₀ = P.comap (fun p ↦ (σ p.1, ⟨j₀ + p.2.val, by omega⟩)) := rfl

@[simp, grind =]
lemma subpattern_adj {m m' r r' : ℕ} (P : SimpleGraph (Fin m × Fin r)) (σ : Fin m' ↪o Fin m)
    (j₀ : ℕ) (hj₀ : j₀ + r' ≤ r) (p q : Fin m' × Fin r') :
    (P.subpattern σ j₀ hj₀).Adj p q ↔
      P.Adj (σ p.1, ⟨j₀ + p.2.val, by omega⟩) (σ q.1, ⟨j₀ + q.2.val, by omega⟩) := Iff.rfl

/-- Canonical induced graph embedding `P.subpattern σ j₀ hj₀ ↪g P`. -/
def subpatternEmbedding {m m' r r' : ℕ} (P : SimpleGraph (Fin m × Fin r)) (σ : Fin m' ↪o Fin m)
    (j₀ : ℕ) (hj₀ : j₀ + r' ≤ r) : P.subpattern σ j₀ hj₀ ↪g P where
  toEmbedding :=
    ⟨fun p ↦ (σ p.1, ⟨j₀ + p.2.val, by omega⟩), fun p q h ↦
      Prod.ext (σ.injective (Prod.mk.inj h).1)
        (Fin.ext (Nat.add_left_cancel (Fin.mk.inj (Prod.mk.inj h).2)))⟩
  map_rel_iff' := Iff.rfl

@[simp, grind =]
lemma subpatternEmbedding_apply {m m' r r' : ℕ} (P : SimpleGraph (Fin m × Fin r))
    (σ : Fin m' ↪o Fin m) (j₀ : ℕ) (hj₀ : j₀ + r' ≤ r) (p : Fin m' × Fin r') :
    P.subpatternEmbedding σ j₀ hj₀ p = (σ p.1, ⟨j₀ + p.2.val, by omega⟩) := rfl

/-- Restricting an `(m, r)`-pattern along an `OrderEmbedding` of rows and a contiguous interval of
layers produces an `(m', r')`-pattern. -/
theorem IsPattern.subpattern {m m' r r' : ℕ} {P : SimpleGraph (Fin m × Fin r)} (hP : P.IsPattern)
    (σ : Fin m' ↪o Fin m) (j₀ : ℕ) (hj₀ : j₀ + r' ≤ r) :
    (P.subpattern σ j₀ hj₀).IsPattern := by
  let f := P.subpatternEmbedding σ j₀ hj₀
  refine ⟨fun j ↦ ?_, fun j j' hdist ↦ ?_, fun j j' hjj' ↦ ?_⟩
  · let J : Fin r := ⟨j₀ + j.val, by omega⟩
    have hmem {p : Fin m' × Fin r'} (hp : p ∈ patternLayer m' j) : f p ∈ patternLayer m J := by
      simp [f, J, mem_patternLayer_iff.mp hp]
    rcases hP.layer_clique_or_indep J with hcl | hind
    · exact Or.inl fun p hp q hq hpq ↦
        f.map_rel_iff.mp (hcl (hmem hp) (hmem hq) (f.injective.ne hpq))
    · exact Or.inr fun p hp q hq hpq hadj ↦
        hind (hmem hp) (hmem hq) (f.injective.ne hpq) (f.map_rel_iff.mpr hadj)
  · let J : Fin r := ⟨j₀ + j.val, by omega⟩
    let J' : Fin r := ⟨j₀ + j'.val, by omega⟩
    have hdistJ : 1 < Int.natAbs ((J : ℤ) - (J' : ℤ)) := by
      have hsub : (J : ℤ) - (J' : ℤ) = (j : ℤ) - (j' : ℤ) := by simp [J, J']
      rwa [hsub]
    rcases hP.complete_or_antiComplete_of_natAbs_gt_one hdistJ with hcomp | hanti
    · refine Or.inl fun p hp q hq ↦ f.map_rel_iff.mp (hcomp ?_ ?_)
      · simp [f, J, mem_patternLayer_iff.mp hp]
      · simp [f, J', mem_patternLayer_iff.mp hq]
    · refine Or.inr (isAntiCompleteBetween_iff.mpr fun p hp q hq hadj ↦ ?_)
      refine isAntiCompleteBetween_iff.mp hanti ?_ ?_ (f.map_rel_iff.mpr hadj)
      · simp [f, J, mem_patternLayer_iff.mp hp]
      · simp [f, J', mem_patternLayer_iff.mp hq]
  · let J : Fin r := ⟨j₀ + j.val, by omega⟩
    let J' : Fin r := ⟨j₀ + j'.val, by omega⟩
    have hJJ' : J'.val = J.val + 1 := by simp [J, J', hjj']; omega
    exact (hP.isPatternLayerRel_of_succ hJJ').comap σ

/-- Pullback of a graph `P` on `Fin m × Fin r` along a strictly increasing row map
`σ : Fin m' ↪o Fin m`, keeping all `r` layers intact. -/
def subpatternRows {m m' r : ℕ} (P : SimpleGraph (Fin m × Fin r)) (σ : Fin m' ↪o Fin m) :
    SimpleGraph (Fin m' × Fin r) :=
  P.comap (fun p ↦ (σ p.1, p.2))

lemma subpatternRows_def {m m' r : ℕ} (P : SimpleGraph (Fin m × Fin r)) (σ : Fin m' ↪o Fin m) :
    P.subpatternRows σ = P.comap (fun p ↦ (σ p.1, p.2)) := rfl

@[simp, grind =]
lemma subpatternRows_adj {m m' r : ℕ} (P : SimpleGraph (Fin m × Fin r)) (σ : Fin m' ↪o Fin m)
    (p q : Fin m' × Fin r) :
    (P.subpatternRows σ).Adj p q ↔ P.Adj (σ p.1, p.2) (σ q.1, q.2) := Iff.rfl

/-- Canonical induced graph embedding `P.subpatternRows σ ↪g P`. -/
def subpatternRowsEmbedding {m m' r : ℕ} (P : SimpleGraph (Fin m × Fin r))
    (σ : Fin m' ↪o Fin m) : P.subpatternRows σ ↪g P where
  toEmbedding :=
    ⟨fun p ↦ (σ p.1, p.2), fun _ _ h ↦
      Prod.ext (σ.injective (Prod.mk.inj h).1) (Prod.mk.inj h).2⟩
  map_rel_iff' := Iff.rfl

@[simp]
lemma subpatternRowsEmbedding_apply {m m' r : ℕ} (P : SimpleGraph (Fin m × Fin r))
    (σ : Fin m' ↪o Fin m) (p : Fin m' × Fin r) :
    P.subpatternRowsEmbedding σ p = (σ p.1, p.2) := rfl

private lemma subpatternRows_eq_subpattern {m m' r : ℕ} (P : SimpleGraph (Fin m × Fin r))
    (σ : Fin m' ↪o Fin m) :
    P.subpatternRows σ = P.subpattern σ 0 (Nat.zero_add r).le := by
  ext p q
  simp

/-- Restricting an `(m, r)`-pattern to an `OrderEmbedding` of rows preserves `IsPattern`. -/
theorem IsPattern.subpatternRows {m m' r : ℕ} {P : SimpleGraph (Fin m × Fin r)} (hP : P.IsPattern)
    (σ : Fin m' ↪o Fin m) : (P.subpatternRows σ).IsPattern := by
  rw [subpatternRows_eq_subpattern]
  exact hP.subpattern σ 0 (Nat.zero_add r).le

/-- Parameter monotonicity of `(m, r)`-pattern-freeness: if `G` is `(m, r)`-pattern-free with
`m ≤ m'` and `r ≤ r'`, then `G` is `(m', r')`-pattern-free. -/
theorem IsPatternFreeAt.mono {V : Type*} {G : SimpleGraph V} {m m' r r' : ℕ}
    (hm : m ≤ m') (hr : r ≤ r') (hG : G.IsPatternFreeAt m r) : G.IsPatternFreeAt m' r' := by
  intro P hP
  have hj₀ : 0 + r ≤ r' := by omega
  exact (hG (P.subpattern (Fin.castLEOrderEmb hm) 0 hj₀)
    (hP.subpattern (Fin.castLEOrderEmb hm) 0 hj₀)).mono_right
    (P.subpatternEmbedding (Fin.castLEOrderEmb hm) 0 hj₀).isIndContained

/-- Parameter monotonicity of `(m, r)`-pattern-freeness on graph classes. -/
theorem GraphClass.IsPatternFreeAt.mono {X : GraphClass} {m m' r r' : ℕ}
    (hm : m ≤ m') (hr : r ≤ r') (hX : X.IsPatternFreeAt m r) : X.IsPatternFreeAt m' r' :=
  fun _ G hG ↦ (hX G hG).mono hm hr

/-- `(m, r)`-pattern-freeness pulls back along induced subgraph embeddings. -/
theorem IsPatternFreeAt.of_embedding {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {m r : ℕ} (hH : H.IsPatternFreeAt m r) (f : G ↪g H) : G.IsPatternFreeAt m r :=
  fun P hP ↦ (hH P hP).of_embedding f

/-- Every induced subgraph of an `(m, r)`-pattern-free graph is `(m, r)`-pattern-free. -/
theorem IsPatternFreeAt.induce {V : Type*} {G : SimpleGraph V} {m r : ℕ}
    (hG : G.IsPatternFreeAt m r) (s : Set V) : (G.induce s).IsPatternFreeAt m r :=
  hG.of_embedding (Embedding.induce s)

/-- Graph isomorphisms preserve `(m, r)`-pattern-freeness. -/
theorem Iso.isPatternFreeAt_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {m r : ℕ} (e : G ≃g H) : G.IsPatternFreeAt m r ↔ H.IsPatternFreeAt m r :=
  ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩

/-- Graph isomorphisms preserve pattern-freeness. -/
theorem Iso.isPatternFree_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.IsPatternFree ↔ H.IsPatternFree :=
  exists₂_congr fun _ _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ e.isPatternFreeAt_iff

/-- For every `m, r : ℕ`, the class of `(m, r)`-pattern-free graphs is a hereditary graph class. -/
theorem isHereditaryGraphClass_isPatternFreeAt (m r : ℕ) :
    IsHereditaryGraphClass (fun ⦃_⦄ G ↦ G.IsPatternFreeAt m r) := by
  rw [isHereditaryGraphClass_def, isGraphClass_def]
  exact ⟨fun _ _ _ _ e hG ↦ e.isPatternFreeAt_iff.mp hG, fun _ _ s hG ↦ hG.induce s⟩

/-- For every simple graph `G` and all `m, r : ℕ`, the age `G.age` is `(m, r)`-pattern-free if
and only if `G` itself is `(m, r)`-pattern-free. -/
@[grind =]
theorem age_isPatternFreeAt_iff {W : Type*} (G : SimpleGraph W) (m r : ℕ) :
    G.age.IsPatternFreeAt m r ↔ G.IsPatternFreeAt m r :=
  ⟨fun h P hP ↦ (G.age_isInducedSubgraphFree_iff P).mp fun _ H hH ↦ h H hH P hP,
    fun hG _ _ ⟨_, ⟨f⟩⟩ ↦ hG.of_embedding f⟩

/-- For every simple graph `G`, the age `G.age` is pattern-free if and only if `G` itself is
pattern-free. -/
@[simp]
theorem age_isPatternFree_iff {W : Type*} (G : SimpleGraph W) :
    G.age.IsPatternFree ↔ G.IsPatternFree := by
  simp only [GraphClass.isPatternFree_iff, isPatternFree_iff, age_isPatternFreeAt_iff]

end Closure

/-! ### 3. Consecutive-Layer Non-Degeneracy and Half-Graph Nesting -/

section LayerNesting

/-- For `m ≥ 2`, every consecutive-layer pattern relation `R` on `Fin m` attains both `True` and
`False` on `Fin m × Fin m`. -/
theorem IsPatternLayerRel.exists_true_and_exists_false {m : ℕ} (hm : 2 ≤ m)
    {R : Fin m → Fin m → Prop} (hR : IsPatternLayerRel R) :
    (∃ i i' : Fin m, R i i') ∧ (∃ i i' : Fin m, ¬ R i i') := by
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  have hlt : i₀ < i₁ := Fin.mk_lt_mk.mpr Nat.zero_lt_one
  rcases isPatternLayerRel_iff_six.mp hR with heq | hne | hltR | hleR | hgtR | hgeR
  · exact ⟨⟨i₀, i₀, (heq i₀ i₀).mpr rfl⟩, ⟨i₀, i₁, (heq i₀ i₁).not.mpr hlt.ne⟩⟩
  · exact ⟨⟨i₀, i₁, (hne i₀ i₁).mpr hlt.ne⟩, ⟨i₀, i₀, (hne i₀ i₀).not.mpr (not_not.mpr rfl)⟩⟩
  · exact ⟨⟨i₀, i₁, (hltR i₀ i₁).mpr hlt⟩, ⟨i₀, i₀, (hltR i₀ i₀).not.mpr (lt_irrefl i₀)⟩⟩
  · exact ⟨⟨i₀, i₀, (hleR i₀ i₀).mpr le_rfl⟩, ⟨i₁, i₀, (hleR i₁ i₀).not.mpr (not_le_of_gt hlt)⟩⟩
  · exact ⟨⟨i₁, i₀, (hgtR i₁ i₀).mpr hlt⟩, ⟨i₀, i₀, (hgtR i₀ i₀).not.mpr (lt_irrefl i₀)⟩⟩
  · exact ⟨⟨i₀, i₀, (hgeR i₀ i₀).mpr le_rfl⟩, ⟨i₀, i₁, (hgeR i₀ i₁).not.mpr (not_le_of_gt hlt)⟩⟩

/-- When `m ≥ 2`, consecutive layers `j` and `j + 1` in an `(m, r)`-pattern are never complete to
one another. -/
theorem IsPattern.not_isCompleteBetween_of_succ {m r : ℕ} (hm : 2 ≤ m)
    {P : SimpleGraph (Fin m × Fin r)} (hP : P.IsPattern) {j j' : Fin r} (hjj' : j'.val =
        j.val + 1) :
    ¬ P.IsCompleteBetween (patternLayer m j) (patternLayer m j') := by
  obtain ⟨_, ⟨i, i', hfalse⟩⟩ :=
    (hP.isPatternLayerRel_of_succ hjj').exists_true_and_exists_false hm
  intro hcomp
  exact hfalse (hcomp (mem_patternLayer_iff.mpr rfl) (mem_patternLayer_iff.mpr rfl))

/-- When `m ≥ 2`, consecutive layers `j` and `j + 1` in an `(m, r)`-pattern are never
anti-complete to one another. -/
theorem IsPattern.not_isAntiCompleteBetween_of_succ {m r : ℕ} (hm : 2 ≤ m)
    {P : SimpleGraph (Fin m × Fin r)} (hP : P.IsPattern) {j j' : Fin r} (hjj' : j'.val =
        j.val + 1) :
    ¬ P.IsAntiCompleteBetween (patternLayer m j) (patternLayer m j') := by
  obtain ⟨⟨i, i', htrue⟩, _⟩ :=
    (hP.isPatternLayerRel_of_succ hjj').exists_true_and_exists_false hm
  intro hanti
  exact isAntiCompleteBetween_iff.mp hanti
    (mem_patternLayer_iff.mpr rfl) (mem_patternLayer_iff.mpr rfl) htrue

/-- If two distinct row indices `i₁ ≠ i₂` have inclusion-comparable row slices under a
consecutive-layer pattern relation `R`, then `R` cannot be `=` or `≠` and is therefore a half-graph
relation `{<, ≤, >, ≥}`. -/
theorem IsPatternLayerRel.isHalfGraphRel_of_subset {m : ℕ} {R : Fin m → Fin m → Prop}
    (hR : IsPatternLayerRel R) {i₁ i₂ : Fin m} (hne : i₁ ≠ i₂)
    (hsub : (∀ i' : Fin m, R i₁ i' → R i₂ i') ∨ (∀ i' : Fin m, R i₂ i' → R i₁ i')) :
    IsHalfGraphRel R := by
  rcases hR with heq | hneq | hhalf
  · rcases hsub with h₁₂ | h₂₁
    · exact False.elim (hne.symm ((heq i₂ i₁).mp (h₁₂ i₁ ((heq i₁ i₁).mpr rfl))))
    · exact False.elim (hne ((heq i₁ i₂).mp (h₂₁ i₂ ((heq i₂ i₂).mpr rfl))))
  · rcases hsub with h₁₂ | h₂₁
    · exact False.elim (((hneq i₂ i₂).mp (h₁₂ i₂ ((hneq i₁ i₂).mpr hne))) rfl)
    · exact False.elim (((hneq i₁ i₁).mp (h₂₁ i₁ ((hneq i₂ i₁).mpr hne.symm))) rfl)
  · exact hhalf

/-- In an `(m, r)`-pattern `P`, if two distinct vertices `(i₁, j)` and `(i₂, j)` in layer `j` have
inclusion-comparable neighborhoods inside the next layer `j'` (`j'.1 = j.1 + 1`), then the
inter-layer adjacency `P.patternAdjBetween j j'` is a half-graph relation. -/
theorem IsPattern.isHalfGraphRel_of_neighborSet_subset {m r : ℕ}
    {P : SimpleGraph (Fin m × Fin r)} (hP : P.IsPattern) {j j' : Fin r} (hjj' : j'.val = j.val + 1)
    {i₁ i₂ : Fin m} (hne : i₁ ≠ i₂)
    (hsub : P.neighborSet (i₁, j) ∩ patternLayer m j' ⊆
        P.neighborSet (i₂, j) ∩ patternLayer m j' ∨
      P.neighborSet (i₂, j) ∩ patternLayer m j' ⊆
        P.neighborSet (i₁, j) ∩ patternLayer m j') :
    IsHalfGraphRel (P.patternAdjBetween j j') := by
  refine (hP.isPatternLayerRel_of_succ hjj').isHalfGraphRel_of_subset hne ?_
  rcases hsub with h₁₂ | h₂₁
  · exact Or.inl fun i' hi' ↦ (h₁₂ ⟨hi', rfl⟩).1
  · exact Or.inr fun i' hi' ↦ (h₂₁ ⟨hi', rfl⟩).1

/-- The finite row slice `{i' : Fin m | R i i'}` of a binary relation `R` at row index `i`. -/
noncomputable def rowSlice {m : ℕ} (R : Fin m → Fin m → Prop) (i : Fin m) : Finset (Fin m) :=
  @Finset.filter (Fin m) (R i) (Classical.decPred (R i)) Finset.univ

lemma rowSlice_def {m : ℕ} (R : Fin m → Fin m → Prop) (i : Fin m) :
    rowSlice R i = @Finset.filter (Fin m) (R i) (Classical.decPred (R i)) Finset.univ := rfl

@[simp, grind =]
lemma mem_rowSlice_iff {m : ℕ} {R : Fin m → Fin m → Prop} {i i' : Fin m} :
    i' ∈ rowSlice R i ↔ R i i' := by
  simp [rowSlice]

/-- Under any half-graph relation, `rowSlice R` is either strictly antitone or strictly monotone
with respect to subset inclusion. -/
private lemma IsHalfGraphRel.strictAnti_or_strictMono_rowSlice {m : ℕ} {R : Fin m → Fin m → Prop}
    (hR : IsHalfGraphRel R) : StrictAnti (rowSlice R) ∨ StrictMono (rowSlice R) := by
  rcases hR with hlt | hle | hgt | hge
  · refine Or.inl fun i₁ i₂ hi ↦ Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩
    · exact mem_rowSlice_iff.mpr ((hlt i₁ x).mpr
        (hi.trans ((hlt i₂ x).mp (mem_rowSlice_iff.mp hx))))
    · have hmem : i₂ ∈ rowSlice R i₂ :=
        (Finset.ext_iff.mp heq i₂).mpr (mem_rowSlice_iff.mpr ((hlt i₁ i₂).mpr hi))
      exact lt_irrefl i₂ ((hlt i₂ i₂).mp (mem_rowSlice_iff.mp hmem))
  · refine Or.inl fun i₁ i₂ hi ↦ Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩
    · exact mem_rowSlice_iff.mpr ((hle i₁ x).mpr
        (hi.le.trans ((hle i₂ x).mp (mem_rowSlice_iff.mp hx))))
    · have hmem : i₁ ∈ rowSlice R i₂ :=
        (Finset.ext_iff.mp heq i₁).mpr (mem_rowSlice_iff.mpr ((hle i₁ i₁).mpr le_rfl))
      exact not_le_of_gt hi ((hle i₂ i₁).mp (mem_rowSlice_iff.mp hmem))
  · refine Or.inr fun i₁ i₂ hi ↦ Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩
    · exact mem_rowSlice_iff.mpr ((hgt i₂ x).mpr
        (((hgt i₁ x).mp (mem_rowSlice_iff.mp hx)).trans hi))
    · have hmem : i₁ ∈ rowSlice R i₁ :=
        (Finset.ext_iff.mp heq i₁).mpr (mem_rowSlice_iff.mpr ((hgt i₂ i₁).mpr hi))
      exact lt_irrefl i₁ ((hgt i₁ i₁).mp (mem_rowSlice_iff.mp hmem))
  · refine Or.inr fun i₁ i₂ hi ↦ Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩
    · exact mem_rowSlice_iff.mpr ((hge i₂ x).mpr
        (((hge i₁ x).mp (mem_rowSlice_iff.mp hx)).trans hi.le))
    · have hmem : i₂ ∈ rowSlice R i₁ :=
        (Finset.ext_iff.mp heq i₂).mpr (mem_rowSlice_iff.mpr ((hge i₂ i₂).mpr le_rfl))
      exact not_le_of_gt hi ((hge i₁ i₂).mp (mem_rowSlice_iff.mp hmem))

/-- Under a half-graph relation on `Fin m`, the row slices `(rowSlice R i)_{i : Fin m}` are
pairwise distinct. -/
theorem IsHalfGraphRel.rowSlice_injective {m : ℕ} {R : Fin m → Fin m → Prop}
    (hR : IsHalfGraphRel R) : Function.Injective (rowSlice R) := by
  rcases hR.strictAnti_or_strictMono_rowSlice with hanti | hmono
  · exact hanti.injective
  · exact hmono.injective

/-- Under a half-graph relation on `Fin m`, the row slices `(rowSlice R i)_{i : Fin m}` are totally
ordered by inclusion. -/
theorem IsHalfGraphRel.rowSlice_subset_total {m : ℕ} {R : Fin m → Fin m → Prop}
    (hR : IsHalfGraphRel R) (i₁ i₂ : Fin m) :
    rowSlice R i₁ ⊆ rowSlice R i₂ ∨ rowSlice R i₂ ⊆ rowSlice R i₁ := by
  rcases hR.strictAnti_or_strictMono_rowSlice with hanti | hmono
  · exact (le_total i₂ i₁).imp (fun h ↦ hanti.antitone h) (fun h ↦ hanti.antitone h)
  · exact (le_total i₁ i₂).imp (fun h ↦ hmono.monotone h) (fun h ↦ hmono.monotone h)

private lemma card_sdiff_ge_of_erase_subset {m : ℕ} {R : Fin m → Fin m → Prop}
    {S : Finset (Fin m)} {a b c : Fin m} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hsub : rowSlice R a ⊆ rowSlice R b)
    (hsdiff : S.erase c ⊆ rowSlice R b \ rowSlice R a) :
    ∃ a' ∈ S, ∃ b' ∈ S,
      rowSlice R a' ⊆ rowSlice R b' ∧ S.card - 1 ≤ (rowSlice R b' \ rowSlice R a').card :=
  ⟨a, ha, b, hb, hsub, Finset.card_erase_of_mem hc ▸ Finset.card_le_card hsdiff⟩

/-- For every half-graph relation `R` on `Fin m` and every nonempty subset `S ⊆ Fin m`, there exist
`a, b ∈ S` such that `rowSlice R a ⊆ rowSlice R b` and
`S.card - 1 ≤ (rowSlice R b \ rowSlice R a).card`. -/
theorem IsHalfGraphRel.exists_rowSlice_sdiff_card_ge {m : ℕ} {R : Fin m → Fin m → Prop}
    (hR : IsHalfGraphRel R) {S : Finset (Fin m)} (hS : S.Nonempty) :
    ∃ a ∈ S, ∃ b ∈ S,
      rowSlice R a ⊆ rowSlice R b ∧ S.card - 1 ≤ (rowSlice R b \ rowSlice R a).card := by
  let lo := S.min' hS
  let hi := S.max' hS
  have hlo : lo ∈ S := S.min'_mem hS
  have hhi : hi ∈ S := S.max'_mem hS
  have hlohi : lo ≤ hi := S.min'_le hi hhi
  rcases hR with hlt | hle | hgt | hge
  · refine card_sdiff_ge_of_erase_subset hhi hlo hlo
      (fun x hx ↦ mem_rowSlice_iff.mpr ((hlt lo x).mpr (lt_of_le_of_lt hlohi
        ((hlt hi x).mp (mem_rowSlice_iff.mp hx))))) fun x hx ↦ ?_
    obtain ⟨hne, hxS⟩ := Finset.mem_erase.mp hx
    exact Finset.mem_sdiff.mpr ⟨mem_rowSlice_iff.mpr ((hlt lo x).mpr
      (lt_of_le_of_ne (S.min'_le x hxS) hne.symm)),
      fun h ↦ not_lt_of_ge (S.le_max' x hxS) ((hlt hi x).mp (mem_rowSlice_iff.mp h))⟩
  · refine card_sdiff_ge_of_erase_subset hhi hlo hhi
      (fun x hx ↦ mem_rowSlice_iff.mpr ((hle lo x).mpr (hlohi.trans
        ((hle hi x).mp (mem_rowSlice_iff.mp hx))))) fun x hx ↦ ?_
    obtain ⟨hne, hxS⟩ := Finset.mem_erase.mp hx
    exact Finset.mem_sdiff.mpr ⟨mem_rowSlice_iff.mpr ((hle lo x).mpr (S.min'_le x hxS)),
      fun h ↦ not_le_of_gt (lt_of_le_of_ne (S.le_max' x hxS) hne)
        ((hle hi x).mp (mem_rowSlice_iff.mp h))⟩
  · refine card_sdiff_ge_of_erase_subset hlo hhi hhi
      (fun x hx ↦ mem_rowSlice_iff.mpr ((hgt hi x).mpr (lt_of_lt_of_le
        ((hgt lo x).mp (mem_rowSlice_iff.mp hx)) hlohi))) fun x hx ↦ ?_
    obtain ⟨hne, hxS⟩ := Finset.mem_erase.mp hx
    exact Finset.mem_sdiff.mpr ⟨mem_rowSlice_iff.mpr ((hgt hi x).mpr
      (lt_of_le_of_ne (S.le_max' x hxS) hne)),
      fun h ↦ not_lt_of_ge (S.min'_le x hxS) ((hgt lo x).mp (mem_rowSlice_iff.mp h))⟩
  · refine card_sdiff_ge_of_erase_subset hlo hhi hlo
      (fun x hx ↦ mem_rowSlice_iff.mpr ((hge hi x).mpr
        (((hge lo x).mp (mem_rowSlice_iff.mp hx)).trans hlohi))) fun x hx ↦ ?_
    obtain ⟨hne, hxS⟩ := Finset.mem_erase.mp hx
    exact Finset.mem_sdiff.mpr ⟨mem_rowSlice_iff.mpr ((hge hi x).mpr (S.le_max' x hxS)),
      fun h ↦ not_le_of_gt (lt_of_le_of_ne (S.min'_le x hxS) hne.symm)
        ((hge lo x).mp (mem_rowSlice_iff.mp h))⟩

/-- Quantitative threshold form of `IsHalfGraphRel.exists_rowSlice_sdiff_card_ge`: whenever
`1 ≤ k` and `k ≤ S.card`, there exist `a, b ∈ S` with `rowSlice R a ⊆ rowSlice R b` and
`k - 1 ≤ (rowSlice R b \ rowSlice R a).card`. -/
theorem IsHalfGraphRel.exists_rowSlice_sdiff_card_ge_of_le {m k : ℕ} {R : Fin m → Fin m → Prop}
    (hR : IsHalfGraphRel R) {S : Finset (Fin m)} (hk1 : 1 ≤ k) (hkS : k ≤ S.card) :
    ∃ a ∈ S, ∃ b ∈ S,
      rowSlice R a ⊆ rowSlice R b ∧ k - 1 ≤ (rowSlice R b \ rowSlice R a).card := by
  have hS : S.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one (hk1.trans hkS))
  obtain ⟨a, ha, b, hb, hsub, hcard⟩ := hR.exists_rowSlice_sdiff_card_ge hS
  exact ⟨a, ha, b, hb, hsub, (Nat.sub_le_sub_right hkS 1).trans hcard⟩

/-- The neighborhood of `(i, j)` inside layer `j'` is the image under `i' ↦ (i', j')` of the row
slice `rowSlice (P.patternAdjBetween j j') i`. -/
lemma image_rowSlice_eq_neighborSet_inter_patternLayer {m r : ℕ}
    (P : SimpleGraph (Fin m × Fin r)) (j j' : Fin r) (i : Fin m) :
    (fun i' : Fin m ↦ (i', j')) '' (rowSlice (P.patternAdjBetween j j') i : Set (Fin m)) =
      P.neighborSet (i, j) ∩ patternLayer m j' := by
  ext ⟨i', j''⟩
  constructor
  · rintro ⟨x, hx, hpair⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    exact ⟨mem_rowSlice_iff.mp hx, rfl⟩
  · rintro ⟨hadj, hj''⟩
    obtain rfl : j'' = j' := hj''
    exact ⟨i', mem_rowSlice_iff.mpr hadj, rfl⟩

/-- Inclusion of neighborhoods in layer `j'` corresponds to inclusion of `rowSlice` sets. -/
lemma neighborSet_inter_patternLayer_subset_iff {m r : ℕ}
    (P : SimpleGraph (Fin m × Fin r)) (j j' : Fin r) (i₁ i₂ : Fin m) :
    P.neighborSet (i₁, j) ∩ patternLayer m j' ⊆ P.neighborSet (i₂, j) ∩ patternLayer m j' ↔
      rowSlice (P.patternAdjBetween j j') i₁ ⊆ rowSlice (P.patternAdjBetween j j') i₂ := by
  rw [← image_rowSlice_eq_neighborSet_inter_patternLayer,
    ← image_rowSlice_eq_neighborSet_inter_patternLayer,
    Set.image_subset_image_iff (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.coe_subset]

/-- Under a half-graph inter-layer relation, the neighborhoods `N_P((i, j)) ∩ L_{j'}` are pairwise
distinct across `i : Fin m`. -/
theorem IsHalfGraphRel.neighborSet_inter_patternLayer_injective {m r : ℕ}
    {P : SimpleGraph (Fin m × Fin r)} {j j' : Fin r}
    (hR : IsHalfGraphRel (P.patternAdjBetween j j')) :
    Function.Injective (fun i : Fin m ↦ P.neighborSet (i, j) ∩ patternLayer m j') := by
  intro i₁ i₂ heq
  exact hR.rowSlice_injective (Finset.Subset.antisymm
    ((neighborSet_inter_patternLayer_subset_iff P j j' i₁ i₂).mp heq.subset)
    ((neighborSet_inter_patternLayer_subset_iff P j j' i₂ i₁).mp heq.symm.subset))

/-- Graph-level neighborhood-difference bound under a half-graph inter-layer relation: for `1 ≤ k`
and `k ≤ S.card`, there exist `a, b ∈ S` whose neighborhoods inside layer `j'` are nested and
differ in at least `k - 1` vertices. -/
theorem IsHalfGraphRel.exists_neighborSet_inter_patternLayer_sdiff_natCard_ge {m r k : ℕ}
    {P : SimpleGraph (Fin m × Fin r)} {j j' : Fin r}
    (hR : IsHalfGraphRel (P.patternAdjBetween j j')) {S : Finset (Fin m)}
    (hk1 : 1 ≤ k) (hkS : k ≤ S.card) :
    ∃ a ∈ S, ∃ b ∈ S,
      P.neighborSet (a, j) ∩ patternLayer m j' ⊆ P.neighborSet (b, j) ∩ patternLayer m j' ∧
        k - 1 ≤ Nat.card ↑((P.neighborSet (b, j) ∩ patternLayer m j') \
          (P.neighborSet (a, j) ∩ patternLayer m j')) := by
  obtain ⟨a, ha, b, hb, hsub, hcard⟩ := hR.exists_rowSlice_sdiff_card_ge_of_le hk1 hkS
  refine ⟨a, ha, b, hb, (neighborSet_inter_patternLayer_subset_iff P j j' a b).mpr hsub, ?_⟩
  have hinj : Function.Injective (fun i' : Fin m ↦ (i', j')) := fun _ _ h ↦ (Prod.mk.inj h).1
  rw [← image_rowSlice_eq_neighborSet_inter_patternLayer,
    ← image_rowSlice_eq_neighborSet_inter_patternLayer, ← Set.image_sdiff hinj,
    ← Finset.coe_sdiff, Nat.card_image_of_injective hinj, Nat.card_coe_set_eq,
    Set.ncard_coe_finset]
  exact hcard

end LayerNesting

/-! ### 4. Benchmarks -/

section Benchmarks

/-- The canonical matching `(m, r)`-pattern on `Fin m × Fin r`, with independent vertical layers,
anti-complete non-consecutive layers, and horizontal matching edges `(i, j) ~ (i, j ± 1)`. -/
def matchingPattern (m r : ℕ) : SimpleGraph (Fin m × Fin r) where
  Adj p q := Int.natAbs ((p.2 : ℤ) - (q.2 : ℤ)) = 1 ∧ p.1 = q.1
  symm := ⟨fun _ _ ⟨hd, hr⟩ ↦ ⟨by omega, hr.symm⟩⟩
  loopless := ⟨fun _ ⟨hd, _⟩ ↦ by simp at hd⟩

/-- Decidability of adjacency in `matchingPattern m r`. -/
instance instDecidableRelMatchingPatternAdj (m r : ℕ) :
    DecidableRel (matchingPattern m r).Adj :=
  fun p q ↦ inferInstanceAs (Decidable (Int.natAbs ((p.2 : ℤ) - (q.2 : ℤ)) = 1 ∧ p.1 = q.1))

@[simp, grind =]
lemma matchingPattern_adj (m r : ℕ) (p q : Fin m × Fin r) :
    (matchingPattern m r).Adj p q ↔ Int.natAbs ((p.2 : ℤ) - (q.2 : ℤ)) = 1 ∧ p.1 = q.1 := Iff.rfl

/-- For all `m, r : ℕ`, `matchingPattern m r` is an `(m, r)`-pattern. -/
theorem isPattern_matchingPattern (m r : ℕ) : (matchingPattern m r).IsPattern := by
  refine ⟨fun j ↦ Or.inr fun p hp q hq _ hadj ↦ ?_,
    fun j j' hdist ↦ Or.inr (isAntiCompleteBetween_iff.mpr fun p hp q hq hadj ↦ ?_),
    fun j j' hjj' ↦ Or.inl fun i i' ↦ ?_⟩
  · rw [mem_patternLayer_iff] at hp hq
    have hd := hadj.1
    rw [hp, hq] at hd
    simp at hd
  · rw [mem_patternLayer_iff] at hp hq
    have hd := hadj.1
    rw [hp, hq] at hd
    omega
  · simp only [patternAdjBetween_apply, matchingPattern_adj]
    have hd : Int.natAbs ((j : ℤ) - (j' : ℤ)) = 1 := by omega
    simp [hd]

/-- Every complete graph `⊤ : SimpleGraph V` is `(2, 2)`-pattern-free. -/
theorem isPatternFreeAt_top_two_two (V : Type*) : (⊤ : SimpleGraph V).IsPatternFreeAt 2 2 := by
  rw [isPatternFreeAt_iff_isEmpty_embedding]
  intro P hP
  refine ⟨fun f ↦ hP.not_isCompleteBetween_of_succ le_rfl (j := 0) (j' := 1) rfl ?_⟩
  intro u hu v hv
  have huv : u ≠ v := fun h ↦ by
    have h0 : u.2 = 0 := hu
    have h1 : v.2 = 1 := hv
    exact absurd (h0.symm.trans ((congrArg Prod.snd h).trans h1)) (by decide)
  exact f.map_rel_iff.mp (f.injective.ne huv)

/-- Every edgeless graph `⊥ : SimpleGraph V` is `(2, 2)`-pattern-free. -/
theorem isPatternFreeAt_bot_two_two (V : Type*) : (⊥ : SimpleGraph V).IsPatternFreeAt 2 2 := by
  rw [← isPatternFreeAt_compl_iff, compl_bot]
  exact isPatternFreeAt_top_two_two V

/-- The hereditary class of complete and edgeless graphs is `(2, 2)`-pattern-free. -/
theorem isPatternFreeAt_cliqueOrIndepClass : GraphClass.cliqueOrIndepClass.IsPatternFreeAt 2 2 := by
  intro V G hG
  rw [GraphClass.cliqueOrIndepClass_apply] at hG
  rcases hG with rfl | rfl
  · exact isPatternFreeAt_top_two_two V
  · exact isPatternFreeAt_bot_two_two V

/-- The hereditary class of complete and edgeless graphs is pattern-free. -/
theorem isPatternFree_cliqueOrIndepClass : GraphClass.cliqueOrIndepClass.IsPatternFree :=
  ⟨2, 2, Nat.zero_lt_two, Nat.zero_lt_two, isPatternFreeAt_cliqueOrIndepClass⟩

/-- The class of all simple graphs is not pattern-free. -/
theorem not_isPatternFree_univ : ¬ GraphClass.IsPatternFree (fun ⦃_⦄ _ ↦ True) := by
  intro h
  obtain ⟨m, r, hmr⟩ := GraphClass.isPatternFree_iff.mp h
  exact hmr.2.2 (matchingPattern m r) trivial (matchingPattern m r)
    (isPattern_matchingPattern m r) ⟨Embedding.refl⟩

/-- Sharpness of `(2, 2)` in `isPatternFreeAt_top_two_two` in the first parameter: `K₂` on `Fin 2`
is not `(1, 2)`-pattern-free since `matchingPattern 1 2` embeds into it. -/
theorem not_isPatternFreeAt_top_fin_two_one_two :
    ¬ (⊤ : SimpleGraph (Fin 2)).IsPatternFreeAt 1 2 := by
  intro hfree
  refine hfree (matchingPattern 1 2) (isPattern_matchingPattern 1 2) ⟨⟨⟨Prod.snd, fun p q h ↦
    Prod.ext (Subsingleton.elim p.1 q.1) h⟩, fun {p q} ↦ ?_⟩⟩
  fin_cases p <;> fin_cases q <;> decide

/-- Sharpness of `(2, 2)` in `isPatternFreeAt_top_two_two` in the second parameter: `K₂` on `Fin 2`
is not `(2, 1)`-pattern-free since the single-layer clique pattern on `Fin 2 × Fin 1` embeds into
it. -/
theorem not_isPatternFreeAt_top_fin_two_two_one :
    ¬ (⊤ : SimpleGraph (Fin 2)).IsPatternFreeAt 2 1 := by
  intro hfree
  have hP : (⊤ : SimpleGraph (Fin 2 × Fin 1)).IsPattern :=
    ⟨fun _ ↦ Or.inl fun _ _ _ _ hne ↦ hne,
      fun j j' hd ↦ absurd (Subsingleton.elim j j') (by intro heq; subst heq; simp at hd),
      fun j j' hjj' ↦ by omega⟩
  exact hfree ⊤ hP ⟨⟨⟨Prod.fst, fun p q h ↦ Prod.ext h (Subsingleton.elim p.2 q.2)⟩,
    fun {p q} ↦ by simp [Prod.ext_iff, Subsingleton.elim p.2 q.2]⟩⟩

end Benchmarks

end SimpleGraph
