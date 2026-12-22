module

public import PaperLib.Combinatorics.ImpartialGame.Grundy

/-!
# Finite Subtraction Games, One-Time Pass Extensions, and the Reverse-Mex Property

This module develops two canonical impartial game constructions on `Digraph` together with the
reverse-mex property for heap-subtraction games, building on
`PaperLib.Combinatorics.ImpartialGame.Grundy`:

1. **Finite subtraction game digraphs (`Digraph.subtraction`)**:
   - For any finite subtraction set `S : Finset ℕ`, `Digraph.subtraction S : Digraph ℕ` has directed
     arcs `x → x - s` whenever `s ∈ S`, `0 < s`, and `s ≤ x`.
   - Reverse-move well-foundedness (`Digraph.subtraction_wellFounded_flip`), out-local finiteness
     (`Digraph.subtraction_isOutLocallyFinite`), terminal sink characterization
     (`Digraph.subtraction_isSink_iff`), computable `Finset.mex` recurrence
     (`Digraph.grundy_subtraction_eq_mex`), and base value (`Digraph.grundy_subtraction_zero`).
2. **One-time pass extension (`Digraph.withPass`)**:
   - For any game digraph `G : Digraph V` and pass-eligibility predicate `canPass : V → Prop`,
     `Digraph.withPass G canPass : Digraph (V × Bool)` augments `G` with a one-time pass bit
     `b : Bool` (`true` if pass available, `false` once spent), preserving reverse well-foundedness
     (`Digraph.withPass_wellFounded_flip`) and out-local finiteness
     (`Digraph.IsOutLocallyFinite.withPass`).
   - Exact agreement with `G` after passing (`Digraph.grundy_withPass_false`,
     `Digraph.isPPosition_withPass_false_iff`), `Finset.mex` / `Nat.mex` recurrences for `(v, true)`
     (`Digraph.grundy_withPass_true_eq_mex_of_canPass`,
     `Digraph.grundy_withPass_true_eq_mex_of_not_canPass`, and specialized subtraction versions),
     and concrete non-vacuity and pass-sensitivity witnesses.
3. **Reverse-mex property (`Digraph.IsReverseMexAt`, `Digraph.IsReverseMexFrom`,
   `Digraph.IsReverseMex`)**:
   - Forward-looking minimum-excluded-value equations `f x = mex {f (x + s) | s ∈ S, 0 < s}` at
     a position `x`, on a tail `[x₀, ∞)`, and globally on `ℕ`.

## Main declarations

- `Digraph.subtraction`, `Digraph.subtraction_def`, `Digraph.subtraction_adj_iff`,
  `Digraph.subtraction_wellFounded_flip`, `Digraph.subtraction_isOutLocallyFinite`,
  `Digraph.subtraction_isSink_iff`, `Digraph.grundy_subtraction_eq_mex`,
  `Digraph.grundy_subtraction_zero`
- `Digraph.withPass`, `Digraph.withPass_def`, `Digraph.withPass_adj_iff`,
  `Digraph.withPass_adj_false_iff`, `Digraph.withPass_adj_true_iff`,
  `Digraph.withPass_wellFounded_flip`, `Digraph.IsOutLocallyFinite.withPass`,
  `Digraph.withPass_isSink_iff`, `Digraph.isPPosition_withPass_false_iff`,
  `Digraph.grundy_withPass_false`, `Digraph.grundy_withPass_true_eq_mex_of_canPass`,
  `Digraph.grundy_withPass_true_eq_mex_of_not_canPass`,
  `Digraph.grundy_subtraction_withPass_true_eq_mex_of_canPass`,
  `Digraph.grundy_subtraction_withPass_true_eq_mex_of_not_canPass`
- `Digraph.IsReverseMexAt`, `Digraph.isReverseMexAt_def`, `Digraph.isReverseMexAt_iff`,
  `Digraph.IsReverseMexFrom`, `Digraph.isReverseMexFrom_def`, `Digraph.isReverseMexFrom_iff`,
  `Digraph.IsReverseMex`, `Digraph.isReverseMex_def`, `Digraph.isReverseMex_iff`
- `Digraph.subtraction_withPass_witness`

## References

* Urban Larsson, Hikaru Manabe, Ryohei Miyadera, *A Subtraction Nim with a Pass*,
  arXiv:2605.14321 (2026) (source licensed under CC BY 4.0).
-/

public section

open Function Relation Set

namespace Digraph

/-! ### 1. Finite subtraction game digraphs -/

section Subtraction

/-- The **finite subtraction game digraph** on `ℕ` with subtraction set `S : Finset ℕ`: a legal
move from heap size `x` removes `s ∈ S` stones (`0 < s` and `s ≤ x`), landing at `x - s`. -/
def subtraction (S : Finset ℕ) : Digraph ℕ where
  Adj x y := ∃ s ∈ S, 0 < s ∧ s ≤ x ∧ y = x - s

/-- Definitional unfolding of `Digraph.subtraction`. -/
lemma subtraction_def (S : Finset ℕ) :
    subtraction S = ⟨fun x y ↦ ∃ s ∈ S, 0 < s ∧ s ≤ x ∧ y = x - s⟩ := by rfl

/-- Adjacency characterization in `Digraph.subtraction S`. -/
@[simp, grind =]
theorem subtraction_adj_iff {S : Finset ℕ} {x y : ℕ} :
    (subtraction S).Adj x y ↔ ∃ s ∈ S, 0 < s ∧ s ≤ x ∧ y = x - s := .rfl

/-- Every move in `Digraph.subtraction S` strictly decreases the heap size. -/
theorem subtraction_lt_of_adj {S : Finset ℕ} {x y : ℕ} (h : (subtraction S).Adj x y) :
    y < x := by
  rcases h with ⟨s, _, hspos, hsle, rfl⟩
  omega

/-- Every finite subtraction game digraph has well-founded reverse adjacency. -/
theorem subtraction_wellFounded_flip (S : Finset ℕ) : WellFounded (flip (subtraction S).Adj) :=
  wellFounded_flip_of_measure (f := id) fun h ↦ subtraction_lt_of_adj h

/-- Every finite subtraction game digraph is out-locally finite. -/
theorem subtraction_isOutLocallyFinite (S : Finset ℕ) : (subtraction S).IsOutLocallyFinite :=
  fun x ↦ (Set.finite_lt_nat x).subset fun _ hy ↦ subtraction_lt_of_adj hy

/-- A heap size `x` is a sink (terminal position) of `Digraph.subtraction S` if and only if no
positive element `s ∈ S` satisfies `s ≤ x`. -/
theorem subtraction_isSink_iff {S : Finset ℕ} {x : ℕ} :
    (subtraction S).IsSink x ↔ ∀ s ∈ S, 0 < s → x < s := by
  rw [isSink_iff]
  simp only [subtraction_adj_iff]
  constructor
  · intro hs s hsS hspos
    by_contra! hle
    exact hs (x - s) ⟨s, hsS, hspos, hle, rfl⟩
  · rintro hs y ⟨s, hsS, hspos, hle, _⟩
    exact (hs s hsS hspos).not_ge hle

/-- Computable `Finset.mex` recurrence for the Grundy value of `Digraph.subtraction S`. -/
theorem grundy_subtraction_eq_mex (S : Finset ℕ) (x : ℕ) :
    (subtraction S).grundy (subtraction_wellFounded_flip S) (subtraction_isOutLocallyFinite S) x =
      ((S.filter fun s ↦ 0 < s ∧ s ≤ x).image fun s ↦
        (subtraction S).grundy (subtraction_wellFounded_flip S)
          (subtraction_isOutLocallyFinite S) (x - s)).mex := by
  refine grundy_eq_iff.mpr ⟨fun y hy ↦ ?_, fun b hb ↦ ?_⟩
  · rcases hy with ⟨s, hsS, hspos, hsle, rfl⟩
    have hmem :
        (subtraction S).grundy (subtraction_wellFounded_flip S)
            (subtraction_isOutLocallyFinite S) (x - s) ∈
          (S.filter fun s ↦ 0 < s ∧ s ≤ x).image fun s ↦
            (subtraction S).grundy (subtraction_wellFounded_flip S)
              (subtraction_isOutLocallyFinite S) (x - s) :=
      Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨hsS, hspos, hsle⟩, rfl⟩
    intro heq
    rw [heq] at hmem
    exact Finset.mex_notMem _ hmem
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (Finset.of_lt_mex hb)
    obtain ⟨hsS, hspos, hsle⟩ := Finset.mem_filter.mp hs
    exact ⟨x - s, subtraction_adj_iff.mpr ⟨s, hsS, hspos, hsle, rfl⟩, rfl⟩

/-- The empty heap `0` has Grundy value `0` in every finite subtraction game. -/
@[simp, grind =]
theorem grundy_subtraction_zero (S : Finset ℕ) :
    (subtraction S).grundy (subtraction_wellFounded_flip S)
      (subtraction_isOutLocallyFinite S) 0 = 0 := by
  refine grundy_eq_zero_of_isSink (subtraction_isSink_iff.mpr fun s _ hspos ↦ hspos)

end Subtraction

/-! ### 2. One-time pass extension of impartial game digraphs -/

section WithPass
variable {V : Type*}

/-- The **one-time pass extension** `G.withPass canPass : Digraph (V × Bool)` of a game digraph
`G : Digraph V`, where the second coordinate records whether the shared one-time pass remains
available (`true`) or has already been used (`false`). Passing from `(v, true)` to `(v, false)`
is permitted whenever `canPass v` holds. -/
def withPass (G : Digraph V) (canPass : V → Prop) : Digraph (V × Bool) where
  Adj p q :=
    (p.2 = q.2 ∧ G.Adj p.1 q.1) ∨ (p.2 = true ∧ q.2 = false ∧ q.1 = p.1 ∧ canPass p.1)

/-- Definitional unfolding of `Digraph.withPass`. -/
lemma withPass_def (G : Digraph V) (canPass : V → Prop) :
    G.withPass canPass =
      ⟨fun p q ↦
        (p.2 = q.2 ∧ G.Adj p.1 q.1) ∨ (p.2 = true ∧ q.2 = false ∧ q.1 = p.1 ∧ canPass p.1)⟩ := by
  rfl

/-- General adjacency characterization in `Digraph.withPass`. -/
@[grind =]
theorem withPass_adj_iff {G : Digraph V} {canPass : V → Prop} {p q : V × Bool} :
    (G.withPass canPass).Adj p q ↔
      (p.2 = q.2 ∧ G.Adj p.1 q.1) ∨ (p.2 = true ∧ q.2 = false ∧ q.1 = p.1 ∧ canPass p.1) :=
  .rfl

/-- Adjacency from a post-pass position `(v, false)` strictly preserves `false` and steps in `G`. -/
@[simp]
theorem withPass_adj_false_iff {G : Digraph V} {canPass : V → Prop} {v : V} {q : V × Bool} :
    (G.withPass canPass).Adj (v, false) q ↔ q.2 = false ∧ G.Adj v q.1 := by
  simp only [withPass_adj_iff, Bool.false_eq_true, false_and, or_false]
  exact ⟨fun ⟨hf, h⟩ ↦ ⟨hf.symm, h⟩, fun ⟨hf, h⟩ ↦ ⟨hf.symm, h⟩⟩

/-- Adjacency from a pass-available position `(v, true)` either makes a move in `G` keeping
`true`, or consumes the pass to reach `(v, false)` when `canPass v` holds. -/
@[simp]
theorem withPass_adj_true_iff {G : Digraph V} {canPass : V → Prop} {v : V} {q : V × Bool} :
    (G.withPass canPass).Adj (v, true) q ↔
      (q.2 = true ∧ G.Adj v q.1) ∨ (q = (v, false) ∧ canPass v) := by
  rw [withPass_adj_iff]
  constructor
  · rintro (⟨ht, h⟩ | ⟨_, hq2, hq1, hc⟩)
    · exact .inl ⟨ht.symm, h⟩
    · exact .inr ⟨Prod.ext hq1 hq2, hc⟩
  · rintro (⟨hq2, h⟩ | ⟨rfl, hc⟩)
    · exact .inl ⟨hq2.symm, h⟩
    · exact .inr ⟨rfl, rfl, rfl, hc⟩

/-- If `flip G.Adj` is well-founded, then `flip (G.withPass canPass).Adj` is well-founded. -/
theorem withPass_wellFounded_flip {G : Digraph V} (canPass : V → Prop)
    (hwf : WellFounded (flip G.Adj)) : WellFounded (flip (G.withPass canPass).Adj) := by
  refine ⟨fun ⟨v, b⟩ ↦ ?_⟩
  induction v using hwf.induction generalizing b with
  | h v ih =>
    have hfalse : Acc (flip (G.withPass canPass).Adj) (v, false) := by
      refine Acc.intro (v, false) fun q hq ↦ ?_
      obtain ⟨hq2, hadj⟩ := withPass_adj_false_iff.mp hq
      have hqeq : q = (q.1, false) := Prod.ext rfl hq2
      rw [hqeq]
      exact ih q.1 hadj false
    cases b with
    | false => exact hfalse
    | true =>
      refine Acc.intro (v, true) fun q hq ↦ ?_
      rcases withPass_adj_true_iff.mp hq with ⟨hq2, hadj⟩ | ⟨rfl, _⟩
      · have hqeq : q = (q.1, true) := Prod.ext rfl hq2
        rw [hqeq]
        exact ih q.1 hadj true
      · exact hfalse

/-- If `G` is out-locally finite, then `G.withPass canPass` is out-locally finite. -/
theorem IsOutLocallyFinite.withPass {G : Digraph V} (canPass : V → Prop)
    (hfin : G.IsOutLocallyFinite) : (G.withPass canPass).IsOutLocallyFinite := by
  rintro ⟨v, b⟩
  have hsub : (G.withPass canPass).outNeighborSet (v, b) ⊆
      ((fun w ↦ (w, b)) '' G.outNeighborSet v) ∪ {(v, false)} := by
    intro q hq
    rw [mem_outNeighborSet_iff, withPass_adj_iff] at hq
    rcases hq with ⟨hb, hadj⟩ | ⟨_, hq2, hq1, _⟩
    · refine .inl ⟨q.1, hadj, Prod.ext rfl ?_⟩
      exact hb
    · exact .inr (Prod.ext hq1 hq2)
  exact (((hfin v).image _).union (Set.finite_singleton _)).subset hsub

/-- Characterization of sinks in `G.withPass canPass`. -/
theorem withPass_isSink_iff {G : Digraph V} {canPass : V → Prop} {p : V × Bool} :
    (G.withPass canPass).IsSink p ↔ G.IsSink p.1 ∧ (p.2 = true → ¬ canPass p.1) := by
  rcases p with ⟨v, b⟩
  rw [isSink_iff, isSink_iff]
  cases b with
  | false =>
    simp only [withPass_adj_false_iff, Bool.false_eq_true, IsEmpty.forall_iff, and_true]
    exact ⟨fun h w hw ↦ h (w, false) ⟨rfl, hw⟩, fun h q ⟨_, hq⟩ ↦ h q.1 hq⟩
  | true =>
    simp only [withPass_adj_true_iff, true_implies]
    constructor
    · intro h
      refine ⟨fun w hw ↦ h (w, true) (.inl ⟨rfl, hw⟩), fun hc ↦ h (v, false) (.inr ⟨rfl, hc⟩)⟩
    · rintro ⟨hs, hnc⟩ q (⟨_, hq⟩ | ⟨rfl, hc⟩)
      · exact hs q.1 hq
      · exact hnc hc

/-- At a post-pass position `(v, false)`, P-positions of `G.withPass canPass` agree with P-positions
of `G`. -/
theorem isPPosition_withPass_false_iff {G : Digraph V} {canPass : V → Prop}
    {hwf : WellFounded (flip G.Adj)} {hwfP : WellFounded (flip (G.withPass canPass).Adj)}
    (v : V) :
    (G.withPass canPass).IsPPosition hwfP (v, false) ↔ G.IsPPosition hwf v := by
  induction v using hwf.induction with
  | h v ih =>
    rw [Digraph.isPPosition_iff, Digraph.isPPosition_iff]
    constructor
    · intro h w hvw
      exact (ih w hvw).not.mp (h (w, false) (withPass_adj_false_iff.mpr ⟨rfl, hvw⟩))
    · intro h q hq
      obtain ⟨hq2, hvw⟩ := withPass_adj_false_iff.mp hq
      have hqeq : q = (q.1, false) := Prod.ext rfl hq2
      rw [hqeq]
      exact (ih q.1 hvw).not.mpr (h q.1 hvw)

/-- At a post-pass position `(v, false)`, the Grundy value of `G.withPass canPass` equals the
Grundy value of `v` in `G`. -/
theorem grundy_withPass_false {G : Digraph V} {canPass : V → Prop}
    {hwf : WellFounded (flip G.Adj)} {hfin : G.IsOutLocallyFinite}
    {hwfP : WellFounded (flip (G.withPass canPass).Adj)}
    {hfinP : (G.withPass canPass).IsOutLocallyFinite} (v : V) :
    (G.withPass canPass).grundy hwfP hfinP (v, false) = G.grundy hwf hfin v := by
  induction v using hwf.induction with
  | h v ih =>
    refine grundy_eq_iff.mpr ⟨fun q hq ↦ ?_, fun b hb ↦ ?_⟩
    · obtain ⟨hq2, hvw⟩ := withPass_adj_false_iff.mp hq
      have hqeq : q = (q.1, false) := Prod.ext rfl hq2
      rw [hqeq, ih q.1 hvw]
      exact grundy_ne_of_adj hvw
    · obtain ⟨w, hvw, hw⟩ := exists_adj_grundy_eq hb
      exact ⟨(w, false), withPass_adj_false_iff.mpr ⟨rfl, hvw⟩, (ih w hvw).trans hw⟩

/-- When `canPass v` holds, `(G.withPass canPass).grundy` at `(v, true)` is the `Nat.mex` of the
pass-available Grundy values of `G`-options of `v` together with `G.grundy hwf hfin v`. -/
theorem grundy_withPass_true_eq_mex_of_canPass {G : Digraph V} {canPass : V → Prop}
    {hwf : WellFounded (flip G.Adj)} {hfin : G.IsOutLocallyFinite}
    {hwfP : WellFounded (flip (G.withPass canPass).Adj)}
    {hfinP : (G.withPass canPass).IsOutLocallyFinite} {v : V} (hv : canPass v) :
    (G.withPass canPass).grundy hwfP hfinP (v, true) =
      Nat.mex
        (insert (G.grundy hwf hfin v)
          ((fun w ↦ (G.withPass canPass).grundy hwfP hfinP (w, true)) '' G.outNeighborSet v))
        (((hfin v).image _).insert _) := by
  refine grundy_eq_iff.mpr ⟨fun q hq ↦ ?_, fun b hb ↦ ?_⟩
  · rcases withPass_adj_true_iff.mp hq with ⟨hq2, hvw⟩ | ⟨rfl, _⟩
    · have hqeq : q = (q.1, true) := Prod.ext rfl hq2
      rw [hqeq]
      intro heq
      have hmem :
          Nat.mex
              (insert (G.grundy hwf hfin v)
                ((fun w ↦ (G.withPass canPass).grundy hwfP hfinP (w, true)) ''
                  G.outNeighborSet v))
              (((hfin v).image _).insert _) ∈
            insert (G.grundy hwf hfin v)
              ((fun w ↦ (G.withPass canPass).grundy hwfP hfinP (w, true)) '' G.outNeighborSet v) :=
        heq ▸ Set.mem_insert_of_mem _ ⟨q.1, hvw, rfl⟩
      exact Nat.mex_notMem _ _ hmem
    · have hfp : (G.withPass canPass).grundy hwfP hfinP (v, false) = G.grundy hwf hfin v :=
        grundy_withPass_false v
      rw [hfp]
      intro heq
      have hmem :
          Nat.mex
              (insert (G.grundy hwf hfin v)
                ((fun w ↦ (G.withPass canPass).grundy hwfP hfinP (w, true)) ''
                  G.outNeighborSet v))
              (((hfin v).image _).insert _) ∈
            insert (G.grundy hwf hfin v)
              ((fun w ↦ (G.withPass canPass).grundy hwfP hfinP (w, true)) '' G.outNeighborSet v) :=
        heq ▸ Set.mem_insert _ _
      exact Nat.mex_notMem _ _ hmem
  · rcases Set.mem_insert_iff.mp (Nat.of_lt_mex hb) with rfl | ⟨w, hvw, rfl⟩
    · exact ⟨(v, false), withPass_adj_true_iff.mpr (.inr ⟨rfl, hv⟩), grundy_withPass_false v⟩
    · exact ⟨(w, true), withPass_adj_true_iff.mpr (.inl ⟨rfl, hvw⟩), rfl⟩

/-- When `¬ canPass v` holds, `(G.withPass canPass).grundy` at `(v, true)` is the `Nat.mex` of the
pass-available Grundy values of `G`-options of `v` alone. -/
theorem grundy_withPass_true_eq_mex_of_not_canPass {G : Digraph V} {canPass : V → Prop}
    {hfin : G.IsOutLocallyFinite}
    {hwfP : WellFounded (flip (G.withPass canPass).Adj)}
    {hfinP : (G.withPass canPass).IsOutLocallyFinite} {v : V} (hv : ¬ canPass v) :
    (G.withPass canPass).grundy hwfP hfinP (v, true) =
      Nat.mex
        ((fun w ↦ (G.withPass canPass).grundy hwfP hfinP (w, true)) '' G.outNeighborSet v)
        ((hfin v).image _) := by
  refine grundy_eq_iff.mpr ⟨fun q hq ↦ ?_, fun b hb ↦ ?_⟩
  · rcases withPass_adj_true_iff.mp hq with ⟨hq2, hvw⟩ | ⟨_, hc⟩
    · have hqeq : q = (q.1, true) := Prod.ext rfl hq2
      rw [hqeq]
      intro heq
      have hmem :
          Nat.mex
              ((fun w ↦ (G.withPass canPass).grundy hwfP hfinP (w, true)) '' G.outNeighborSet v)
              ((hfin v).image _) ∈
            (fun w ↦ (G.withPass canPass).grundy hwfP hfinP (w, true)) '' G.outNeighborSet v :=
        heq ▸ ⟨q.1, hvw, rfl⟩
      exact Nat.mex_notMem _ _ hmem
    · exact (hv hc).elim
  · obtain ⟨w, hvw, rfl⟩ := Nat.of_lt_mex hb
    exact ⟨(w, true), withPass_adj_true_iff.mpr (.inl ⟨rfl, hvw⟩), rfl⟩

/-- Computable `Finset.mex` recurrence for `((subtraction S).withPass canPass).grundy` at
`(x, true)` when `canPass x` holds. -/
theorem grundy_subtraction_withPass_true_eq_mex_of_canPass (S : Finset ℕ) (canPass : ℕ → Prop)
    {x : ℕ} (hx : canPass x) :
    ((subtraction S).withPass canPass).grundy
        (withPass_wellFounded_flip canPass (subtraction_wellFounded_flip S))
        ((subtraction_isOutLocallyFinite S).withPass canPass) (x, true) =
      (insert ((subtraction S).grundy (subtraction_wellFounded_flip S)
          (subtraction_isOutLocallyFinite S) x)
        ((S.filter fun s ↦ 0 < s ∧ s ≤ x).image fun s ↦
          ((subtraction S).withPass canPass).grundy
            (withPass_wellFounded_flip canPass (subtraction_wellFounded_flip S))
            ((subtraction_isOutLocallyFinite S).withPass canPass) (x - s, true))).mex := by
  refine grundy_eq_iff.mpr ⟨fun q hq ↦ ?_, fun b hb ↦ ?_⟩
  · rcases withPass_adj_true_iff.mp hq with ⟨hq2, hxq⟩ | ⟨rfl, _⟩
    · rcases subtraction_adj_iff.mp hxq with ⟨s, hsS, hspos, hsle, hqs⟩
      have hqeq : q = (x - s, true) := Prod.ext hqs hq2
      rw [hqeq]
      intro heq
      have hmem :
          ((subtraction S).withPass canPass).grundy
              (withPass_wellFounded_flip canPass (subtraction_wellFounded_flip S))
              ((subtraction_isOutLocallyFinite S).withPass canPass) (x - s, true) ∈
            insert ((subtraction S).grundy (subtraction_wellFounded_flip S)
                (subtraction_isOutLocallyFinite S) x)
              ((S.filter fun s ↦ 0 < s ∧ s ≤ x).image fun s ↦
                ((subtraction S).withPass canPass).grundy
                  (withPass_wellFounded_flip canPass (subtraction_wellFounded_flip S))
                  ((subtraction_isOutLocallyFinite S).withPass canPass) (x - s, true)) :=
        Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨hsS, hspos, hsle⟩, rfl⟩)
      rw [heq] at hmem
      exact Finset.mex_notMem _ hmem
    · have hfp :
          ((subtraction S).withPass canPass).grundy
              (withPass_wellFounded_flip canPass (subtraction_wellFounded_flip S))
              ((subtraction_isOutLocallyFinite S).withPass canPass) (x, false) =
            (subtraction S).grundy (subtraction_wellFounded_flip S)
              (subtraction_isOutLocallyFinite S) x :=
        grundy_withPass_false x
      rw [hfp]
      intro heq
      have hmem :
          (subtraction S).grundy (subtraction_wellFounded_flip S)
              (subtraction_isOutLocallyFinite S) x ∈
            insert ((subtraction S).grundy (subtraction_wellFounded_flip S)
                (subtraction_isOutLocallyFinite S) x)
              ((S.filter fun s ↦ 0 < s ∧ s ≤ x).image fun s ↦
                ((subtraction S).withPass canPass).grundy
                  (withPass_wellFounded_flip canPass (subtraction_wellFounded_flip S))
                  ((subtraction_isOutLocallyFinite S).withPass canPass) (x - s, true)) :=
        Finset.mem_insert_self _ _
      have hnot :
          (insert ((subtraction S).grundy (subtraction_wellFounded_flip S)
              (subtraction_isOutLocallyFinite S) x)
            ((S.filter fun s ↦ 0 < s ∧ s ≤ x).image fun s ↦
              ((subtraction S).withPass canPass).grundy
                (withPass_wellFounded_flip canPass (subtraction_wellFounded_flip S))
                ((subtraction_isOutLocallyFinite S).withPass canPass) (x - s, true))).mex ∉
            insert ((subtraction S).grundy (subtraction_wellFounded_flip S)
                (subtraction_isOutLocallyFinite S) x)
              ((S.filter fun s ↦ 0 < s ∧ s ≤ x).image fun s ↦
                ((subtraction S).withPass canPass).grundy
                  (withPass_wellFounded_flip canPass (subtraction_wellFounded_flip S))
                  ((subtraction_isOutLocallyFinite S).withPass canPass) (x - s, true)) :=
        Finset.mex_notMem _
      rw [← heq] at hnot
      exact hnot hmem
  · rcases Finset.mem_insert.mp (Finset.of_lt_mex hb) with rfl | hmem
    · exact ⟨(x, false), withPass_adj_true_iff.mpr (.inr ⟨rfl, hx⟩), grundy_withPass_false x⟩
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hmem
      obtain ⟨hsS, hspos, hsle⟩ := Finset.mem_filter.mp hs
      exact ⟨(x - s, true),
        withPass_adj_true_iff.mpr (.inl ⟨rfl, subtraction_adj_iff.mpr ⟨s, hsS, hspos, hsle, rfl⟩⟩),
        rfl⟩

/-- Computable `Finset.mex` recurrence for `((subtraction S).withPass canPass).grundy` at
`(x, true)` when `¬ canPass x` holds. -/
theorem grundy_subtraction_withPass_true_eq_mex_of_not_canPass (S : Finset ℕ) (canPass : ℕ → Prop)
    {x : ℕ} (hx : ¬ canPass x) :
    ((subtraction S).withPass canPass).grundy
        (withPass_wellFounded_flip canPass (subtraction_wellFounded_flip S))
        ((subtraction_isOutLocallyFinite S).withPass canPass) (x, true) =
      ((S.filter fun s ↦ 0 < s ∧ s ≤ x).image fun s ↦
        ((subtraction S).withPass canPass).grundy
          (withPass_wellFounded_flip canPass (subtraction_wellFounded_flip S))
          ((subtraction_isOutLocallyFinite S).withPass canPass) (x - s, true)).mex := by
  refine grundy_eq_iff.mpr ⟨fun q hq ↦ ?_, fun b hb ↦ ?_⟩
  · rcases withPass_adj_true_iff.mp hq with ⟨hq2, hxq⟩ | ⟨_, hc⟩
    · rcases subtraction_adj_iff.mp hxq with ⟨s, hsS, hspos, hsle, hqs⟩
      have hqeq : q = (x - s, true) := Prod.ext hqs hq2
      rw [hqeq]
      intro heq
      have hmem :
          ((subtraction S).withPass canPass).grundy
              (withPass_wellFounded_flip canPass (subtraction_wellFounded_flip S))
              ((subtraction_isOutLocallyFinite S).withPass canPass) (x - s, true) ∈
            (S.filter fun s ↦ 0 < s ∧ s ≤ x).image fun s ↦
              ((subtraction S).withPass canPass).grundy
                (withPass_wellFounded_flip canPass (subtraction_wellFounded_flip S))
                ((subtraction_isOutLocallyFinite S).withPass canPass) (x - s, true) :=
        Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨hsS, hspos, hsle⟩, rfl⟩
      rw [heq] at hmem
      exact Finset.mex_notMem _ hmem
    · exact (hx hc).elim
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (Finset.of_lt_mex hb)
    obtain ⟨hsS, hspos, hsle⟩ := Finset.mem_filter.mp hs
    exact ⟨(x - s, true),
      withPass_adj_true_iff.mpr (.inl ⟨rfl, subtraction_adj_iff.mpr ⟨s, hsS, hspos, hsle, rfl⟩⟩),
      rfl⟩

end WithPass

/-! ### 3. Reverse-mex property for subtraction sequences -/

section ReverseMex

/-- Pointwise **reverse-mex property** for a function `f : ℕ → ℕ` and finite subtraction set
`S : Finset ℕ` at position `x`: `f x` equals the `mex` of `{f (x + s) | s ∈ S, 0 < s}`. -/
def IsReverseMexAt (S : Finset ℕ) (f : ℕ → ℕ) (x : ℕ) : Prop :=
  f x = ((S.filter (0 < ·)).image fun s ↦ f (x + s)).mex

/-- Definitional unfolding of `Digraph.IsReverseMexAt`. -/
lemma isReverseMexAt_def (S : Finset ℕ) (f : ℕ → ℕ) (x : ℕ) :
    IsReverseMexAt S f x = (f x = ((S.filter (0 < ·)).image fun s ↦ f (x + s)).mex) := by rfl

/-- Characterization of `Digraph.IsReverseMexAt` via exclusion and minimality. -/
@[simp, grind =]
theorem isReverseMexAt_iff {S : Finset ℕ} {f : ℕ → ℕ} {x : ℕ} :
    IsReverseMexAt S f x ↔
      (∀ s ∈ S, 0 < s → f (x + s) ≠ f x) ∧
        ∀ b < f x, ∃ s ∈ S, 0 < s ∧ f (x + s) = b := by
  rw [isReverseMexAt_def, eq_comm, Finset.mex_eq_iff]
  simp only [Finset.mem_image, Finset.mem_filter, not_exists, not_and]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun s hsS hspos heq ↦ h1 s ⟨hsS, hspos⟩ heq, fun b hb ↦ ?_⟩
    obtain ⟨s, hs, hspos⟩ := h2 b hb
    exact ⟨s, hs.1, hs.2, hspos⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun s ⟨hsS, hspos⟩ ↦ h1 s hsS hspos, fun b hb ↦ ?_⟩
    obtain ⟨s, hsS, hspos, hsval⟩ := h2 b hb
    exact ⟨s, ⟨hsS, hspos⟩, hsval⟩

/-- Tail **reverse-mex property** from threshold `x₀`: `IsReverseMexAt S f x` holds for every
`x ≥ x₀`. -/
def IsReverseMexFrom (S : Finset ℕ) (f : ℕ → ℕ) (x₀ : ℕ) : Prop :=
  ∀ x : ℕ, x₀ ≤ x → IsReverseMexAt S f x

/-- Definitional unfolding of `Digraph.IsReverseMexFrom`. -/
lemma isReverseMexFrom_def (S : Finset ℕ) (f : ℕ → ℕ) (x₀ : ℕ) :
    IsReverseMexFrom S f x₀ = ∀ x : ℕ, x₀ ≤ x → IsReverseMexAt S f x := by rfl

/-- Characterization of `Digraph.IsReverseMexFrom`. -/
@[simp, grind =]
theorem isReverseMexFrom_iff {S : Finset ℕ} {f : ℕ → ℕ} {x₀ : ℕ} :
    IsReverseMexFrom S f x₀ ↔ ∀ x : ℕ, x₀ ≤ x → IsReverseMexAt S f x := .rfl

/-- Global **reverse-mex property** for `f : ℕ → ℕ` and finite subtraction set `S : Finset ℕ`. -/
def IsReverseMex (S : Finset ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ x : ℕ, IsReverseMexAt S f x

/-- Definitional unfolding of `Digraph.IsReverseMex`. -/
lemma isReverseMex_def (S : Finset ℕ) (f : ℕ → ℕ) :
    IsReverseMex S f = ∀ x : ℕ, IsReverseMexAt S f x := by rfl

/-- Characterization of `Digraph.IsReverseMex`. -/
@[simp, grind =]
theorem isReverseMex_iff {S : Finset ℕ} {f : ℕ → ℕ} :
    IsReverseMex S f ↔ ∀ x : ℕ, IsReverseMexAt S f x := .rfl

/-- Concrete non-vacuity and pass-sensitivity witness for finite subtraction games with
`S = {2, 4}`: without a pass, `g(1) = 0` and `g(2) = 1`; allowing a pass on `0 < x` yields
`g(1, true) = 1` and `g(2, true) = 2`, whereas forbidding a pass at all sinks keeps
`g(1, true) = 0`. -/
theorem subtraction_withPass_witness :
    let S : Finset ℕ := {2, 4}
    let G := subtraction S
    let gp0 := (G.withPass (0 < ·)).grundy
      (withPass_wellFounded_flip (0 < ·) (subtraction_wellFounded_flip S))
      ((subtraction_isOutLocallyFinite S).withPass (0 < ·))
    let gpS := (G.withPass (fun x ↦ ¬ G.IsSink x)).grundy
      (withPass_wellFounded_flip _ (subtraction_wellFounded_flip S))
      ((subtraction_isOutLocallyFinite S).withPass _)
    G.grundy (subtraction_wellFounded_flip S) (subtraction_isOutLocallyFinite S) 2 = 1 ∧
      gp0 (1, false) = 0 ∧
      gp0 (1, true) = 1 ∧
      gp0 (2, true) = 2 ∧
      gpS (1, true) = 0 := by
  intro S G gp0 gpS
  dsimp only [G, gp0, gpS]
  have hg0 : (subtraction S).grundy (subtraction_wellFounded_flip S)
      (subtraction_isOutLocallyFinite S) 0 = 0 := grundy_subtraction_zero S
  have h1 : (subtraction S).grundy (subtraction_wellFounded_flip S)
      (subtraction_isOutLocallyFinite S) 1 = 0 := by
    rw [grundy_subtraction_eq_mex]
    have hfilt : S.filter (fun s ↦ 0 < s ∧ s ≤ 1) = ∅ := by decide
    rw [hfilt, Finset.image_empty]
    decide
  have h2 : (subtraction S).grundy (subtraction_wellFounded_flip S)
      (subtraction_isOutLocallyFinite S) 2 = 1 := by
    rw [grundy_subtraction_eq_mex]
    have hfilt : S.filter (fun s ↦ 0 < s ∧ s ≤ 2) = {2} := by decide
    rw [hfilt, Finset.image_singleton, Nat.sub_self, hg0]
    decide
  have hp0_0 : ((subtraction S).withPass (0 < ·)).grundy
      (withPass_wellFounded_flip (0 < ·) (subtraction_wellFounded_flip S))
      ((subtraction_isOutLocallyFinite S).withPass (0 < ·)) (0, true) = 0 := by
    rw [grundy_subtraction_withPass_true_eq_mex_of_not_canPass S (0 < ·) (by decide)]
    have hfilt : S.filter (fun s ↦ 0 < s ∧ s ≤ 0) = ∅ := by decide
    rw [hfilt, Finset.image_empty]
    decide
  have hp0_1f : ((subtraction S).withPass (0 < ·)).grundy
      (withPass_wellFounded_flip (0 < ·) (subtraction_wellFounded_flip S))
      ((subtraction_isOutLocallyFinite S).withPass (0 < ·)) (1, false) = 0 := by
    rw [grundy_withPass_false (hwf := subtraction_wellFounded_flip S)
      (hfin := subtraction_isOutLocallyFinite S)]
    exact h1
  have hp0_1t : ((subtraction S).withPass (0 < ·)).grundy
      (withPass_wellFounded_flip (0 < ·) (subtraction_wellFounded_flip S))
      ((subtraction_isOutLocallyFinite S).withPass (0 < ·)) (1, true) = 1 := by
    rw [grundy_subtraction_withPass_true_eq_mex_of_canPass S (0 < ·) (by decide)]
    have hfilt : S.filter (fun s ↦ 0 < s ∧ s ≤ 1) = ∅ := by decide
    rw [hfilt, Finset.image_empty, h1]
    decide
  have hp0_2t : ((subtraction S).withPass (0 < ·)).grundy
      (withPass_wellFounded_flip (0 < ·) (subtraction_wellFounded_flip S))
      ((subtraction_isOutLocallyFinite S).withPass (0 < ·)) (2, true) = 2 := by
    rw [grundy_subtraction_withPass_true_eq_mex_of_canPass S (0 < ·) (by decide)]
    have hfilt : S.filter (fun s ↦ 0 < s ∧ s ≤ 2) = {2} := by decide
    rw [hfilt, Finset.image_singleton, Nat.sub_self, hp0_0, h2]
    decide
  have hSink1 : (subtraction S).IsSink 1 := by
    rw [subtraction_isSink_iff]
    decide
  have hpS_1t : ((subtraction S).withPass (fun x ↦ ¬ (subtraction S).IsSink x)).grundy
      (withPass_wellFounded_flip _ (subtraction_wellFounded_flip S))
      ((subtraction_isOutLocallyFinite S).withPass _) (1, true) = 0 := by
    rw [grundy_subtraction_withPass_true_eq_mex_of_not_canPass S
      (fun x ↦ ¬ (subtraction S).IsSink x) (not_not.mpr hSink1)]
    have hfilt : S.filter (fun s ↦ 0 < s ∧ s ≤ 1) = ∅ := by decide
    rw [hfilt, Finset.image_empty]
    decide
  exact ⟨h2, hp0_1f, hp0_1t, hp0_2t, hpS_1t⟩

end ReverseMex

end Digraph
