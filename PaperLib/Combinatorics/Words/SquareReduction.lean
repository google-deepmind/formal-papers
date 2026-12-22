module

public import PaperLib.Combinatorics.Words.Morphic
public import PaperLib.Combinatorics.Words.Smirnov
public import PaperLib.Combinatorics.Words.SquareFree
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Data.List.Sublists

/-!
# Square Reductions of Words, Binary Uniqueness, and Reduction Graphs

This module develops single-step and multi-step square reductions on finite words `List α`
(Grytczuk and Stankiewicz, 2020), where a single square step replaces a contiguous nonempty square
factor `x ++ x` by `x`, terminating in square-free reducts.

## Main declarations

- **Reduction relations**: `List.SquareStep`, `List.SquareReduces`, with structural invariants
  (strict length decrease, `List.Sublist`, `head?`, `getLast?`, membership, reversal, maps,
  append congruences, `WordMorphism.expand`, `List.collapse`, and termination).
- **Reduct sets, counts, and computable enumeration**: `List.squareReducts`,
  `List.squareReductCount`, `WordMorphism.IsSquareFree`,
  `List.squareReductCount_le_wordMorphism_expand`, `List.squareStepList`, `List.squareStepFinset`,
  `List.squareReductFinset`, and the extremal count `List.maxSquareReductCount`.
- **Binary uniqueness**: `List.squareReductCount_eq_one_of_card_le_two`, proving that every word
  over an alphabet of size at most `2` has a unique square-free reduct.
- **Run-expansion square form**: `List.isSquare_of_infix_expandRuns`,
  `List.squareReducts_expandRuns_eq_singleton`, and `List.squareReductCount_expandRuns_eq_one`.
- **Reduction graphs, distances, out-degrees, and open problems**: `List.squareReductDigraph`,
  `List.squareReductGraph`, `List.card_connectedComponent_squareReductGraph_two`,
  `List.SquareReducesIn`, `List.squareReductDist`, `List.maxSquareReductDist`,
  `List.squareReductOutDeg`, `List.maxSquareReductOutDeg`, the canonical open problems
  `List.TernaryReductMissingCountProblem80`, `List.TernaryReductMissingValuesConjecture`,
  `List.MaxSquareReductDistLimitConjecture`, `List.MaxSquareReductOutDegConjecture`, and
  `List.SquareReductGraphFiniteComponentsConjecture`, together with concrete ternary benchmarks.

## References

* Jarosław Grytczuk, Szymon Stankiewicz, *Square-free reducts of words*, arXiv:2011.12822 (2020)
  (source licensed under CC0 1.0).
-/

@[expose] public section

namespace WordMorphism

/-- A word morphism `φ : WordMorphism α` is square-free if `φ.expand w` is square-free
whenever `w : List α` is square-free. -/
def IsSquareFree {α : Type*} (φ : WordMorphism α) : Prop :=
  ∀ w : List α, w.IsSquareFree → (φ.expand w).IsSquareFree

/-- Definitional unfolding of `WordMorphism.IsSquareFree`. -/
lemma isSquareFree_def {α : Type*} (φ : WordMorphism α) :
    φ.IsSquareFree = ∀ w : List α, w.IsSquareFree → (φ.expand w).IsSquareFree := rfl

/-- Logical characterization of `WordMorphism.IsSquareFree`. -/
@[simp, grind =] lemma isSquareFree_iff {α : Type*} {φ : WordMorphism α} :
    φ.IsSquareFree ↔ ∀ w : List α, w.IsSquareFree → (φ.expand w).IsSquareFree := Iff.rfl

/-- Composition of two square-free word morphisms is square-free. -/
lemma IsSquareFree.comp {α : Type*} {ψ φ : WordMorphism α}
    (hψ : ψ.IsSquareFree) (hφ : φ.IsSquareFree) : (ψ.comp φ).IsSquareFree := fun w hw ↦ by
  rw [expand_comp]; exact hψ _ (hφ w hw)

end WordMorphism

namespace List

section SquareStepAndReduces

variable {α β : Type*}

/-- A single square reduction step `w → w'` replacing a contiguous nonempty square factor `x ++ x`
inside `w = u ++ x ++ x ++ v` with a single copy `w' = u ++ x ++ v`. -/
def SquareStep (w w' : List α) : Prop :=
  ∃ u x v : List α, x ≠ [] ∧ w = u ++ x ++ x ++ v ∧ w' = u ++ x ++ v

/-- Definitional unfolding of `List.SquareStep`. -/
lemma squareStep_def (w w' : List α) : SquareStep w w' =
    ∃ u x v : List α, x ≠ [] ∧ w = u ++ x ++ x ++ v ∧ w' = u ++ x ++ v := rfl

/-- Logical characterization of `List.SquareStep`. -/
@[simp, grind =] lemma squareStep_iff {w w' : List α} : SquareStep w w' ↔
    ∃ u x v : List α, x ≠ [] ∧ w = u ++ x ++ x ++ v ∧ w' = u ++ x ++ v := Iff.rfl

/-- Every single square reduction step strictly decreases word length. -/
lemma SquareStep.length_lt {w w' : List α} (h : SquareStep w w') : w'.length < w.length := by
  rcases h with ⟨u, x, v, hx, rfl, rfl⟩
  have hpos : 0 < x.length := length_pos_of_ne_nil hx
  simp only [length_append]; omega

/-- Every single square reduction step yields a sublist (`w' <+ w`). -/
lemma SquareStep.sublist {w w' : List α} (h : SquareStep w w') : w' <+ w := by
  rcases h with ⟨u, x, v, _, rfl, rfl⟩
  rw [append_assoc (u ++ x) x v]
  exact (sublist_append_right x v).append_left (u ++ x)

/-- The target of a square reduction step is nonempty. -/
lemma SquareStep.ne_nil_right {w w' : List α} (h : SquareStep w w') : w' ≠ [] := by
  rcases h with ⟨u, x, v, hx, _, rfl⟩
  exact fun heq ↦ hx (append_eq_nil_iff.mp (append_eq_nil_iff.mp heq).1).2

/-- The source of a square reduction step is nonempty. -/
lemma SquareStep.ne_nil_left {w w' : List α} (h : SquareStep w w') : w ≠ [] :=
  ne_nil_of_length_pos (Nat.zero_lt_of_lt h.length_lt)

/-- A single square reduction step preserves the first letter `head?`. -/
lemma SquareStep.head? {w w' : List α} (h : SquareStep w w') : w'.head? = w.head? := by
  rcases h with ⟨u, x, v, hx, rfl, rfl⟩
  cases u with
  | nil => simp only [nil_append, append_assoc]; rw [head?_append_of_ne_nil x hx,
      head?_append_of_ne_nil x hx]
  | cons _ _ => simp only [cons_append, head?_cons]

/-- A single square reduction step preserves the last letter `getLast?`. -/
lemma SquareStep.getLast? {w w' : List α} (h : SquareStep w w') : w'.getLast? = w.getLast? := by
  rcases h with ⟨u, x, v, hx, rfl, rfl⟩
  cases v with
  | nil => simp only [append_nil]; rw [getLast?_append_of_ne_nil _ hx,
      getLast?_append_of_ne_nil _ hx]
  | cons a t => rw [getLast?_append_of_ne_nil _ (cons_ne_nil a t),
      getLast?_append_of_ne_nil _ (cons_ne_nil a t)]

/-- A single square reduction step preserves the set of occurring letters. -/
lemma SquareStep.mem_iff {w w' : List α} (h : SquareStep w w') (a : α) : a ∈ w' ↔ a ∈ w := by
  rcases h with ⟨u, x, v, _, rfl, rfl⟩; simp only [mem_append]; tauto

/-- Letterwise mapping preserves `List.SquareStep`. -/
lemma SquareStep.map (f : α → β) {w w' : List α} (h : SquareStep w w') :
    SquareStep (w.map f) (w'.map f) := by
  rcases h with ⟨u, x, v, hx, rfl, rfl⟩
  exact ⟨u.map f, x.map f, v.map f, by simpa using hx, by simp, by simp⟩

/-- Reversal preserves `List.SquareStep`. -/
lemma SquareStep.reverse {w w' : List α} (h : SquareStep w w') :
    SquareStep w.reverse w'.reverse := by
  rcases h with ⟨u, x, v, hx, rfl, rfl⟩
  exact ⟨v.reverse, x.reverse, u.reverse, by simpa using hx,
    by simp [append_assoc], by simp [append_assoc]⟩

/-- Prepending a prefix preserves `List.SquareStep`. -/
lemma SquareStep.append_left (p : List α) {w w' : List α} (h : SquareStep w w') :
    SquareStep (p ++ w) (p ++ w') := by
  rcases h with ⟨u, x, v, hx, rfl, rfl⟩
  exact ⟨p ++ u, x, v, hx, by simp [append_assoc], by simp [append_assoc]⟩

/-- Appending a suffix preserves `List.SquareStep`. -/
lemma SquareStep.append_right (q : List α) {w w' : List α} (h : SquareStep w w') :
    SquareStep (w ++ q) (w' ++ q) := by
  rcases h with ⟨u, x, v, hx, rfl, rfl⟩
  exact ⟨u, x, v ++ q, hx, by simp [append_assoc], by simp [append_assoc]⟩

/-- A `WordMorphism` maps a square reduction step to a square reduction step whenever all letters
occurring in `w` have nonempty images. -/
lemma SquareStep.wordMorphism_expand {φ : WordMorphism α} {w w' : List α}
    (h : SquareStep w w') (hφ : ∀ a ∈ w, φ.mapLetter a ≠ []) :
    SquareStep (φ.expand w) (φ.expand w') := by
  rcases h with ⟨u, x, v, hx, rfl, rfl⟩
  rcases exists_cons_of_ne_nil hx with ⟨a, t, rfl⟩
  have hfx : φ.expand (a :: t) ≠ [] := by
    rw [WordMorphism.expand_cons]; exact append_ne_nil_of_left_ne_nil (hφ a (by simp)) _
  exact ⟨φ.expand u, φ.expand (a :: t), φ.expand v, hfx, by simp, by simp⟩

/-- A word admitting a square reduction step is not square-free. -/
lemma not_isSquareFree_of_squareStep {w w' : List α} (h : SquareStep w w') : ¬ w.IsSquareFree := by
  rcases h with ⟨u, x, v, hx, rfl, _⟩; exact fun hsf ↦ hsf x hx ⟨u, v, by simp [append_assoc]⟩

/-- Every non-square-free word admits at least one square reduction step. -/
lemma exists_squareStep_of_not_isSquareFree {w : List α} (hw : ¬ w.IsSquareFree) :
    ∃ w' : List α, SquareStep w w' := by
  rw [isSquareFree_iff] at hw; push Not at hw
  rcases hw with ⟨x, hx, u, v, hst⟩
  exact ⟨u ++ x ++ v, u, x, v, hx, by simpa [append_assoc] using hst.symm, rfl⟩

/-- A word fails to be square-free iff it admits a square reduction step. -/
lemma not_isSquareFree_iff_exists_squareStep {w : List α} :
    ¬ w.IsSquareFree ↔ ∃ w' : List α, SquareStep w w' :=
  ⟨exists_squareStep_of_not_isSquareFree, fun ⟨_, h⟩ ↦ not_isSquareFree_of_squareStep h⟩

/-- Pulling back a `SquareStep` along an injective letterwise map. -/
lemma exists_squareStep_of_squareStep_map_of_injective {f : α → β} (hf : Function.Injective f)
    {w : List α} {w'' : List β} (h : SquareStep (w.map f) w'') :
    ∃ w' : List α, SquareStep w w' ∧ w'.map f = w'' := by
  rcases h with ⟨u', x', v', hx', hw_eq, rfl⟩
  obtain ⟨uxx, v, rfl, huxx, hv⟩ := map_eq_append_iff.mp hw_eq
  obtain ⟨ux, x₂, rfl, hux, hx₂⟩ := map_eq_append_iff.mp huxx
  obtain ⟨u, x₁, rfl, hu, hx₁⟩ := map_eq_append_iff.mp hux
  have hx12 : x₁ = x₂ := map_injective_iff.mpr hf (hx₁.trans hx₂.symm); subst hx12
  have hx1 : x₁ ≠ [] := by rintro rfl; exact hx' (by simpa using hx₁.symm)
  exact ⟨u ++ x₁ ++ v, ⟨u, x₁, v, hx1, rfl, rfl⟩, by simp [hu, hx₁, hv]⟩

/-- Multi-step square reduction `w →* w'`, defined as the reflexive-transitive closure of
`List.SquareStep`. -/
def SquareReduces (w w' : List α) : Prop := Relation.ReflTransGen SquareStep w w'

/-- Definitional unfolding of `List.SquareReduces`. -/
lemma squareReduces_def (w w' : List α) :
    SquareReduces w w' = Relation.ReflTransGen SquareStep w w' := rfl

/-- Logical characterization of `List.SquareReduces`. -/
lemma squareReduces_iff {w w' : List α} :
    SquareReduces w w' ↔ Relation.ReflTransGen SquareStep w w' := Iff.rfl

/-- Reflexivity of `List.SquareReduces`. -/
@[refl, simp] lemma SquareReduces.refl (w : List α) : SquareReduces w w :=
  Relation.ReflTransGen.refl

/-- A single `SquareStep` gives a `SquareReduces` relation. -/
lemma SquareReduces.single {w w' : List α} (h : SquareStep w w') : SquareReduces w w' :=
  Relation.ReflTransGen.single h

/-- Transitivity of `List.SquareReduces`. -/
@[trans] lemma SquareReduces.trans {w₁ w₂ w₃ : List α} (h₁ : SquareReduces w₁ w₂)
    (h₂ : SquareReduces w₂ w₃) : SquareReduces w₁ w₃ := Relation.ReflTransGen.trans h₁ h₂

/-- Multi-step square reduction does not increase word length. -/
lemma SquareReduces.length_le {w w' : List α} (h : SquareReduces w w') : w'.length ≤ w.length := by
  induction h with | refl => exact le_rfl | tail _ hs ih => exact hs.length_lt.le.trans ih

/-- Multi-step square reduction yields a sublist (`w' <+ w`). -/
lemma SquareReduces.sublist {w w' : List α} (h : SquareReduces w w') : w' <+ w := by
  induction h with | refl => exact Sublist.refl w | tail _ hs ih => exact hs.sublist.trans ih

/-- Multi-step square reduction preserves the first letter `head?`. -/
lemma SquareReduces.head? {w w' : List α} (h : SquareReduces w w') : w'.head? = w.head? := by
  induction h with | refl => rfl | tail _ hs ih => exact hs.head?.trans ih

/-- Multi-step square reduction preserves the last letter `getLast?`. -/
lemma SquareReduces.getLast? {w w' : List α} (h : SquareReduces w w') :
    w'.getLast? = w.getLast? := by
  induction h with | refl => rfl | tail _ hs ih => exact hs.getLast?.trans ih

/-- Multi-step square reduction preserves the set of occurring letters. -/
lemma SquareReduces.mem_iff {w w' : List α} (h : SquareReduces w w') (a : α) : a ∈ w' ↔ a ∈ w := by
  induction h with | refl => rfl | tail _ hs ih => exact (hs.mem_iff a).trans ih

/-- Letterwise mapping preserves `List.SquareReduces`. -/
lemma SquareReduces.map (f : α → β) {w w' : List α} (h : SquareReduces w w') :
    SquareReduces (w.map f) (w'.map f) := by
  induction h with | refl => exact .refl _ | tail _ hs ih => exact ih.trans (.single (hs.map f))

/-- Reversal preserves `List.SquareReduces`. -/
lemma SquareReduces.reverse {w w' : List α} (h : SquareReduces w w') :
    SquareReduces w.reverse w'.reverse := by
  induction h with | refl => exact .refl _ | tail _ hs ih => exact ih.trans (.single hs.reverse)

/-- Prepending a prefix preserves `List.SquareReduces`. -/
lemma SquareReduces.append_left (p : List α) {w w' : List α} (h : SquareReduces w w') :
    SquareReduces (p ++ w) (p ++ w') := by
  induction h with
  | refl => exact .refl _ | tail _ hs ih => exact ih.trans (.single (hs.append_left p))

/-- Two words related by `SquareReduces` with nondecreasing length are identical. -/
lemma SquareReduces.eq_of_length_le {w w' : List α} (h : SquareReduces w w')
    (hlen : w.length ≤ w'.length) : w = w' := by
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨_, hs, hrest⟩
  · rfl
  · have := hs.length_lt; have := SquareReduces.length_le hrest; omega

/-- Antisymmetry of `List.SquareReduces`. -/
lemma SquareReduces.antisymm {w w' : List α} (h₁ : SquareReduces w w')
    (h₂ : SquareReduces w' w) : w = w' :=
  h₁.eq_of_length_le h₂.length_le

/-- Appending a suffix preserves `List.SquareReduces`. -/
lemma SquareReduces.append_right (q : List α) {w w' : List α} (h : SquareReduces w w') :
    SquareReduces (w ++ q) (w' ++ q) := by
  induction h with
  | refl => exact .refl _ | tail _ hs ih => exact ih.trans (.single (hs.append_right q))

/-- Concatenating two `SquareReduces` relations preserves `List.SquareReduces`. -/
lemma SquareReduces.append {w₁ w₁' w₂ w₂' : List α} (h₁ : SquareReduces w₁ w₁')
    (h₂ : SquareReduces w₂ w₂') : SquareReduces (w₁ ++ w₂) (w₁' ++ w₂') :=
  (h₁.append_right w₂).trans (h₂.append_left w₁')

/-- Arbitrary word morphisms (even erasing ones) preserve `List.SquareReduces`. -/
theorem SquareReduces.wordMorphism_expand (φ : WordMorphism α) {w w' : List α}
    (h : SquareReduces w w') : SquareReduces (φ.expand w) (φ.expand w') := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih =>
    refine ih.trans ?_; rcases hstep with ⟨u, x, v, _, rfl, rfl⟩
    by_cases hfx : φ.expand x = []
    · simp only [WordMorphism.expand_append, hfx, append_nil]; exact .refl _
    · exact .single ⟨φ.expand u, φ.expand x, φ.expand v, hfx, by simp, by simp⟩

/-- Pointwise `SquareReduces` on letter images lifts to `WordMorphism.expand`. -/
theorem SquareReduces.wordMorphism_expand_of_forall (ψ φ : WordMorphism α) (w : List α)
    (h : ∀ a ∈ w, SquareReduces (ψ.mapLetter a) (φ.mapLetter a)) :
    SquareReduces (ψ.expand w) (φ.expand w) := by
  induction w with
  | nil => exact .refl []
  | cons a t ih =>
    simp only [WordMorphism.expand_cons]
    exact (h a (by simp)).append (ih fun b hb ↦ h b (by simp [hb]))

/-- Every nonempty constant word `a :: replicate n a` square-reduces to `[a]`. -/
lemma SquareReduces.replicate_succ_singleton (n : ℕ) (a : α) :
    SquareReduces (a :: replicate n a) [a] := by
  induction n with
  | zero => exact .refl [a]
  | succ n ih => exact (SquareReduces.single ⟨[], [a], replicate n a, cons_ne_nil a [],
      rfl, rfl⟩).trans ih

/-- Every word square-reduces to its consecutive-run collapse `w.collapse`. -/
lemma SquareReduces.collapse [DecidableEq α] (w : List α) : SquareReduces w w.collapse := by
  induction w using List.twoStepInduction with
  | nil => exact .refl []
  | singleton a => exact .refl [a]
  | cons_cons a b t _ ih =>
    have hbt := ih b; rw [collapse_cons_cons]
    split_ifs with hab
    · subst hab; exact (SquareReduces.single ⟨[], [a], t, cons_ne_nil a [], rfl, rfl⟩).trans hbt
    · exact hbt.append_left [a]

/-- Pulling back `SquareReduces` along an injective letterwise map. -/
lemma exists_squareReduces_of_squareReduces_map_of_injective {f : α → β}
    (hf : Function.Injective f) {w : List α} {r' : List β}
    (h : SquareReduces (w.map f) r') :
    ∃ r : List α, SquareReduces w r ∧ r.map f = r' := by
  induction h with
  | refl => exact ⟨w, .refl w, rfl⟩
  | tail _ hstep ih =>
    rcases ih with ⟨r₁, hr₁, rfl⟩
    obtain ⟨r₂, hr₁₂, hr₂_map⟩ := exists_squareStep_of_squareStep_map_of_injective hf hstep
    exact ⟨r₂, hr₁.trans (.single hr₁₂), hr₂_map⟩

/-- Every finite word square-reduces to at least one square-free word. -/
theorem exists_squareReduces_isSquareFree (w : List α) :
    ∃ r : List α, SquareReduces w r ∧ r.IsSquareFree := by
  have haux : ∀ n : ℕ, ∀ u : List α, u.length ≤ n →
      ∃ r : List α, SquareReduces u r ∧ r.IsSquareFree := by
    intro n; induction n with
    | zero => intro u hu; obtain rfl : u = [] := length_eq_zero_iff.mp (Nat.le_zero.mp hu)
              exact ⟨[], .refl [], isSquareFree_nil⟩
    | succ n ih =>
      intro u hu; by_cases hsf : u.IsSquareFree
      · exact ⟨u, .refl u, hsf⟩
      · obtain ⟨u', hu'⟩ := exists_squareStep_of_not_isSquareFree hsf
        obtain ⟨r, hr, hsf_r⟩ := ih u' (by have := hu'.length_lt; omega)
        exact ⟨r, (SquareReduces.single hu').trans hr, hsf_r⟩
  exact haux w.length w le_rfl

end SquareStepAndReduces

section ReductSetAndCount

variable {α β : Type*}

/-- The set of all square-free reducts reachable from `w : List α`. -/
def squareReducts (w : List α) : Set (List α) := {r | w.SquareReduces r ∧ r.IsSquareFree}

/-- Definitional unfolding of `List.squareReducts`. -/
lemma squareReducts_def (w : List α) :
    w.squareReducts = {r | w.SquareReduces r ∧ r.IsSquareFree} := rfl

/-- Membership characterization for `List.squareReducts`. -/
@[simp, grind =] lemma mem_squareReducts_iff {w r : List α} :
    r ∈ w.squareReducts ↔ w.SquareReduces r ∧ r.IsSquareFree := Iff.rfl

/-- Every word has at least one square-free reduct. -/
lemma squareReducts_nonempty (w : List α) : w.squareReducts.Nonempty :=
  exists_squareReduces_isSquareFree w

/-- Every word has finitely many square-free reducts (as all reducts are sublists of `w`). -/
theorem squareReducts_finite (w : List α) : w.squareReducts.Finite := by
  classical
  refine (w.sublists.toFinset.finite_toSet).subset fun r hr ↦ ?_
  rw [Finset.mem_coe, mem_toFinset, mem_sublists]; exact hr.1.sublist

/-- A square-free word has itself as its unique square-free reduct. -/
theorem squareReducts_of_isSquareFree {w : List α} (hw : w.IsSquareFree) :
    w.squareReducts = {w} := by
  ext r; rw [mem_squareReducts_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hred, _⟩ ↦ ?_, by rintro rfl; exact ⟨.refl _, hw⟩⟩
  rcases Relation.ReflTransGen.cases_head hred with rfl | ⟨_, hs, _⟩
  · rfl
  · exact absurd hw (not_isSquareFree_of_squareStep hs)

/-- Square reduction is anti-monotone on sets of square-free reducts. -/
lemma squareReducts_subset_of_squareReduces {w w' : List α} (h : w.SquareReduces w') :
    w'.squareReducts ⊆ w.squareReducts := fun _ hr ↦ ⟨h.trans hr.1, hr.2⟩

/-- The number of distinct square-free reducts of a finite word `w : List α`. -/
noncomputable def squareReductCount (w : List α) : ℕ := w.squareReducts.ncard

/-- Definitional unfolding of `List.squareReductCount`. -/
lemma squareReductCount_def (w : List α) : w.squareReductCount = w.squareReducts.ncard := rfl

/-- Every word has strictly positive square-free reduct count. -/
lemma squareReductCount_pos (w : List α) : 0 < w.squareReductCount :=
  (Set.ncard_pos w.squareReducts_finite).mpr w.squareReducts_nonempty

/-- Every square-free word has square-free reduct count `1`. -/
lemma squareReductCount_eq_one_of_isSquareFree {w : List α} (hw : w.IsSquareFree) :
    w.squareReductCount = 1 := by
  rw [squareReductCount_def, squareReducts_of_isSquareFree hw, Set.ncard_singleton]

/-- Square reduction never increases the square-free reduct count. -/
lemma squareReductCount_le_of_squareReduces {w w' : List α} (h : w.SquareReduces w') :
    w'.squareReductCount ≤ w.squareReductCount :=
  Set.ncard_le_ncard (squareReducts_subset_of_squareReduces h) w.squareReducts_finite

/-- Transporting square-free reducts along an injective map on `w.squareReducts` yields a
cardinality inequality `w.squareReductCount ≤ u.squareReductCount`. -/
lemma squareReductCount_le_of_injOn {w : List α} {u : List β} (f : List α → List β)
    (hf : ∀ r ∈ w.squareReducts, f r ∈ u.squareReducts)
    (hinj : Set.InjOn f w.squareReducts) :
    w.squareReductCount ≤ u.squareReductCount :=
  Set.ncard_le_ncard_of_injOn f hf hinj u.squareReducts_finite

/-- Any set `s` embedded injectively into `w.squareReducts` has `s.ncard ≤ w.squareReductCount`. -/
lemma le_squareReductCount_of_injOn {w : List α} {s : Set β} (f : β → List α)
    (hf : ∀ b ∈ s, f b ∈ w.squareReducts) (hinj : Set.InjOn f s) :
    s.ncard ≤ w.squareReductCount :=
  Set.ncard_le_ncard_of_injOn f hf hinj w.squareReducts_finite

/-- Repeating the head letter of a nonempty word `w` creates a one-step square reduction to `w`. -/
lemma squareStep_head_cons {w : List α} (hw : w ≠ []) : SquareStep (w.head hw :: w) w := by
  rcases exists_cons_of_ne_nil hw with ⟨a, t, rfl⟩
  exact ⟨[], [a], t, cons_ne_nil a [], rfl, rfl⟩

/-- Prepending `w.head` to a nonempty word `w` never decreases `squareReductCount`. -/
lemma squareReductCount_le_cons {w : List α} (hw : w ≠ []) :
    w.squareReductCount ≤ (w.head hw :: w).squareReductCount :=
  squareReductCount_le_of_squareReduces (.single (squareStep_head_cons hw))

/-- Mapping a word along an injective function preserves its square-free reduct count. -/
theorem squareReductCount_map_of_injective {f : α → β} (hf : Function.Injective f)
    (w : List α) : (w.map f).squareReductCount = w.squareReductCount := by
  have himg : (w.map f).squareReducts = List.map f '' w.squareReducts := by
    ext r'; simp only [mem_squareReducts_iff, Set.mem_image]
    constructor
    · rintro ⟨hred, hsf⟩
      obtain ⟨r, hr_red, rfl⟩ := exists_squareReduces_of_squareReduces_map_of_injective hf hred
      exact ⟨r, ⟨hr_red, hsf.of_map⟩, rfl⟩
    · rintro ⟨r, ⟨hred, hsf⟩, rfl⟩; exact ⟨hred.map f, hsf.map_of_injective hf⟩
  rw [squareReductCount_def, squareReductCount_def, himg,
    Set.ncard_image_of_injective _ (map_injective_iff.mpr hf)]

/-- A square-free word morphism maps every square-free reduct of `w` into
`(φ.expand w).squareReducts`. -/
lemma wordMorphism_expand_mem_squareReducts {φ : WordMorphism α} (hφ : φ.IsSquareFree)
    {w r : List α} (hr : r ∈ w.squareReducts) : φ.expand r ∈ (φ.expand w).squareReducts :=
  ⟨hr.1.wordMorphism_expand φ, hφ r hr.2⟩

/-- An injective square-free word morphism never decreases `squareReductCount`. -/
theorem squareReductCount_le_wordMorphism_expand {φ : WordMorphism α} (hφ : φ.IsSquareFree)
    (hinj : Function.Injective φ.expand) (w : List α) :
    w.squareReductCount ≤ (φ.expand w).squareReductCount :=
  squareReductCount_le_of_injOn φ.expand
    (fun _ hr ↦ wordMorphism_expand_mem_squareReducts hφ hr) hinj.injOn

end ReductSetAndCount

private lemma take_add_eq_take_append_drop_take {α : Type*} (w : List α) {i l : ℕ}
    (hi : i ≤ w.length) : w.take (i + l) = w.take i ++ (w.drop i).take l := by
  conv_lhs => rw [← take_append_drop i w]
  rw [take_append, length_take_of_le hi, Nat.add_sub_cancel_left,
    take_take, Nat.min_eq_right (Nat.le_add_right i l)]

section ComputableReducts

variable {α : Type*} [DecidableEq α]

/-- Computable list of all words reachable from `w : List α` by a single square reduction step. -/
def squareStepList (w : List α) : List (List α) :=
  (range w.length).flatMap fun i ↦ (range (w.length / 2)).filterMap fun m ↦
    let l := m + 1
    if i + 2 * l ≤ w.length ∧ (w.drop i).take l = (w.drop (i + l)).take l then
      some (w.take (i + l) ++ w.drop (i + 2 * l))
    else none

/-- Definitional unfolding of `List.squareStepList`. -/
lemma squareStepList_def (w : List α) :
    w.squareStepList = (range w.length).flatMap fun i ↦
      (range (w.length / 2)).filterMap fun m ↦
        let l := m + 1
        if i + 2 * l ≤ w.length ∧ (w.drop i).take l = (w.drop (i + l)).take l then
          some (w.take (i + l) ++ w.drop (i + 2 * l))
        else none := rfl

/-- Membership in `w.squareStepList` coincides with `w.SquareStep`. -/
@[simp, grind =] theorem mem_squareStepList_iff {w w' : List α} :
    w' ∈ w.squareStepList ↔ SquareStep w w' := by
  simp only [squareStepList_def, mem_flatMap, mem_range, mem_filterMap]
  constructor
  · rintro ⟨i, _, m, _, hif⟩
    split_ifs at hif with hcond
    cases hif; rcases hcond with ⟨hlen, heq⟩
    let l := m + 1; let u := w.take i; let x := (w.drop i).take l; let v := w.drop (i + 2 * l)
    have hx_len : x.length = l := length_take_of_le (by rw [length_drop]; omega)
    have htake1 : w.take (i + l) = u ++ x := take_add_eq_take_append_drop_take w (by omega)
    have htake2 : w.take (i + 2 * l) = u ++ x ++ x := by
      rw [show i + 2 * l = (i + l) + l by omega,
        take_add_eq_take_append_drop_take w (by omega), htake1, ← heq]
    refine ⟨u, x, v, ne_nil_of_length_pos (by omega), ?_, ?_⟩
    · conv_lhs => rw [← take_append_drop (i + 2 * l) w, htake2]
    · rw [← htake1]
  · rintro ⟨u, x, v, hx, rfl, rfl⟩
    have hx_pos : 0 < x.length := length_pos_of_ne_nil hx
    have hlen_w : (u ++ x ++ x ++ v).length = u.length + 2 * x.length + v.length := by
      simp only [length_append]; omega
    refine ⟨u.length, by omega, x.length - 1, by omega, ?_⟩
    rw [show x.length - 1 + 1 = x.length by omega]
    have hsplit1 : u ++ x ++ x ++ v = u ++ (x ++ (x ++ v)) := by simp only [append_assoc]
    have hsplit2 : u ++ x ++ x ++ v = (u ++ x) ++ (x ++ v) := by simp only [append_assoc]
    have heq : ((u ++ x ++ x ++ v).drop u.length).take x.length =
        ((u ++ x ++ x ++ v).drop (u.length + x.length)).take x.length := by
      conv_lhs => rw [hsplit1, drop_left, take_left]
      conv_rhs => rw [hsplit2, ← length_append, drop_left, take_left]
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨by omega, heq⟩ hn), Option.some.injEq]
    have ht : (u ++ x ++ x ++ v).take (u.length + x.length) = u ++ x := by
      rw [hsplit2, ← length_append, take_left]
    have hd : (u ++ x ++ x ++ v).drop (u.length + 2 * x.length) = v := by
      have hlen_uxx : (u ++ x ++ x).length = u.length + 2 * x.length := by
        simp only [length_append]; omega
      rw [show u ++ x ++ x ++ v = (u ++ x ++ x) ++ v from rfl, ← hlen_uxx, drop_left]
    rw [ht, hd]

/-- Computable `Finset` of one-step square reducts of `w : List α`. -/
def squareStepFinset (w : List α) : Finset (List α) := w.squareStepList.toFinset

/-- Definitional unfolding of `List.squareStepFinset`. -/
lemma squareStepFinset_def (w : List α) : w.squareStepFinset = w.squareStepList.toFinset := rfl

/-- Membership in `w.squareStepFinset` coincides with `w.SquareStep`. -/
@[simp, grind =] theorem mem_squareStepFinset_iff {w w' : List α} :
    w' ∈ w.squareStepFinset ↔ SquareStep w w' := by
  rw [squareStepFinset_def, mem_toFinset, mem_squareStepList_iff]

/-- A word has no one-step square reducts iff it is square-free. -/
lemma squareStepFinset_eq_empty_iff {w : List α} : w.squareStepFinset = ∅ ↔ w.IsSquareFree := by
  rw [Finset.eq_empty_iff_forall_notMem]
  simp only [mem_squareStepFinset_iff, ← not_exists, ← not_isSquareFree_iff_exists_squareStep,
    not_not]

/-- Computable `Finset` of all square-free reducts of `w : List α`. -/
def squareReductFinset (w : List α) : Finset (List α) :=
  if w.IsSquareFree then {w}
  else w.squareStepFinset.attach.biUnion fun w' ↦ squareReductFinset w'.val
termination_by w.length
decreasing_by exact (mem_squareStepFinset_iff.mp w'.property).length_lt

/-- Unfolding equation for `List.squareReductFinset`. -/
theorem squareReductFinset_def (w : List α) : w.squareReductFinset =
    if w.IsSquareFree then {w} else w.squareStepFinset.biUnion squareReductFinset := by
  conv_lhs => rw [squareReductFinset]
  split_ifs
  · rfl
  · ext r; simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists, exists_prop]

/-- Membership in `w.squareReductFinset` coincides with `w.SquareReduces r ∧ r.IsSquareFree`. -/
@[simp, grind =] theorem mem_squareReductFinset_iff {w r : List α} :
    r ∈ w.squareReductFinset ↔ w.SquareReduces r ∧ r.IsSquareFree := by
  have haux : ∀ n : ℕ, ∀ u : List α, u.length = n →
      (r ∈ u.squareReductFinset ↔ u.SquareReduces r ∧ r.IsSquareFree) := by
    intro n; induction n using Nat.strongRecOn with
    | ind n ih =>
      intro u hu; rw [squareReductFinset_def]
      by_cases hsf : u.IsSquareFree
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsf h), Finset.mem_singleton]
        exact ⟨by rintro rfl; exact ⟨.refl _, hsf⟩, fun ⟨hred, _⟩ ↦ by
          rcases Relation.ReflTransGen.cases_head hred with rfl | ⟨_, hs, _⟩
          · rfl
          · exact absurd hsf (not_isSquareFree_of_squareStep hs)⟩
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hsf), Finset.mem_biUnion]
        constructor
        · rintro ⟨u', hu', hr⟩; rw [mem_squareStepFinset_iff] at hu'
          have hih := (ih u'.length (hu ▸ hu'.length_lt) u' rfl).mp hr
          exact ⟨(SquareReduces.single hu').trans hih.1, hih.2⟩
        · rintro ⟨hred, hsf_r⟩
          rcases Relation.ReflTransGen.cases_head hred with rfl | ⟨u', hu', hred'⟩
          · exact absurd hsf_r hsf
          · exact ⟨u', mem_squareStepFinset_iff.mpr hu',
              (ih u'.length (hu ▸ hu'.length_lt) u' rfl).mpr ⟨hred', hsf_r⟩⟩
  exact haux w.length w rfl

/-- Coercing `w.squareReductFinset` to a `Set` yields `w.squareReducts`. -/
theorem coe_squareReductFinset (w : List α) :
    (w.squareReductFinset : Set (List α)) = w.squareReducts := by
  ext r; rw [Finset.mem_coe, mem_squareReductFinset_iff, mem_squareReducts_iff]

/-- The cardinality of `w.squareReductFinset` equals `w.squareReductCount`. -/
theorem card_squareReductFinset (w : List α) : w.squareReductFinset.card = w.squareReductCount := by
  rw [squareReductCount_def, ← coe_squareReductFinset w, Set.ncard_coe_finset]

end ComputableReducts

section MaxSquareReductCount

/-- Maximum number of distinct square-free reducts among words of length `n` over `Fin k`. -/
noncomputable def maxSquareReductCount (k n : ℕ) : ℕ :=
  (wordsOfLength (Fin k) n).sup squareReductCount

/-- Definitional unfolding of `List.maxSquareReductCount`. -/
lemma maxSquareReductCount_def (k n : ℕ) :
    maxSquareReductCount k n = (wordsOfLength (Fin k) n).sup squareReductCount := rfl

/-- Computable-card representation of `List.maxSquareReductCount`. -/
lemma maxSquareReductCount_eq_sup_card (k n : ℕ) : maxSquareReductCount k n =
    (wordsOfLength (Fin k) n).sup (fun w ↦ w.squareReductFinset.card) := by
  rw [maxSquareReductCount_def]
  exact Finset.sup_congr rfl fun w _ ↦ (card_squareReductFinset w).symm

/-- Every `w : List (Fin k)` of length `n` has `w.squareReductCount ≤ maxSquareReductCount k n`. -/
lemma squareReductCount_le_maxSquareReductCount {k n : ℕ} {w : List (Fin k)}
    (hw : w.length = n) : w.squareReductCount ≤ maxSquareReductCount k n :=
  Finset.le_sup (f := squareReductCount) (mem_wordsOfLength.mpr hw)

/-- Whenever `0 < k` or `n = 0`, `maxSquareReductCount k n ≥ 1`. -/
lemma one_le_maxSquareReductCount {k n : ℕ} (h : 0 < k ∨ n = 0) :
    1 ≤ maxSquareReductCount k n := by
  rcases h with hk | rfl
  · exact (squareReductCount_pos (replicate n ⟨0, hk⟩)).trans_le
      (squareReductCount_le_maxSquareReductCount (length_replicate ..))
  · exact (squareReductCount_pos ([] : List (Fin k))).trans_le
      (squareReductCount_le_maxSquareReductCount rfl)

/-- For every alphabet size `k`, `maxSquareReductCount k 0 = 1`. -/
@[simp, grind =] lemma maxSquareReductCount_zero (k : ℕ) : maxSquareReductCount k 0 = 1 := by
  have hw0 : wordsOfLength (Fin k) 0 = {[]} := by
    ext w; rw [mem_wordsOfLength, Finset.mem_singleton, length_eq_zero_iff]
  rw [maxSquareReductCount_def, hw0, Finset.sup_singleton,
    squareReductCount_eq_one_of_isSquareFree isSquareFree_nil]

/-- For every positive alphabet size `k`, `maxSquareReductCount k 1 = 1`. -/
lemma maxSquareReductCount_one {k : ℕ} (hk : 0 < k) : maxSquareReductCount k 1 = 1 := by
  refine le_antisymm (Finset.sup_le fun w hw ↦ ?_) (one_le_maxSquareReductCount (Or.inl hk))
  rw [mem_wordsOfLength, length_eq_one_iff] at hw; rcases hw with ⟨a, rfl⟩
  exact (squareReductCount_eq_one_of_isSquareFree (isSquareFree_singleton a)).le

/-- For every positive alphabet size `k`, `n ↦ maxSquareReductCount k n` is monotone. -/
theorem maxSquareReductCount_mono {k : ℕ} (hk : 0 < k) : Monotone (maxSquareReductCount k) := by
  refine monotone_nat_of_le_succ fun n ↦ Finset.sup_le fun w hw ↦ ?_
  rw [mem_wordsOfLength] at hw
  cases n with
  | zero =>
    obtain rfl : w = [] := length_eq_zero_iff.mp hw
    rw [squareReductCount_eq_one_of_isSquareFree isSquareFree_nil, maxSquareReductCount_one hk]
  | succ _ =>
    exact (squareReductCount_le_cons (ne_nil_of_length_pos (by rw [hw]; omega))).trans
      (squareReductCount_le_maxSquareReductCount (by simp [hw]))

/-- Increasing alphabet size never decreases `maxSquareReductCount`. -/
theorem maxSquareReductCount_mono_left {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (n : ℕ) :
    maxSquareReductCount k₁ n ≤ maxSquareReductCount k₂ n := by
  refine Finset.sup_le fun w hw ↦ ?_; rw [mem_wordsOfLength] at hw
  rw [← squareReductCount_map_of_injective (Fin.castLE_injective hk) w]
  exact squareReductCount_le_maxSquareReductCount (by simp [hw])

end MaxSquareReductCount

section BinaryUniqueness

/-- Two nonempty binary square-free words with the same first letter, last letter, and set of
occurring letters are identical. -/
lemma eq_of_mem_binarySquareFreeWords_invariants :
    ∀ r₁ ∈ binarySquareFreeWords, ∀ r₂ ∈ binarySquareFreeWords,
      r₁.head? = r₂.head? → r₁.getLast? = r₂.getLast? →
      decide ((0 : Fin 2) ∈ r₁) = decide ((0 : Fin 2) ∈ r₂) →
      decide ((1 : Fin 2) ∈ r₁) = decide ((1 : Fin 2) ∈ r₂) → r₁ = r₂ := by decide

/-- Binary uniqueness: every word over a finite alphabet of cardinality at most `2` has a unique
square-free reduct. -/
theorem squareReductCount_eq_one_of_card_le_two {α : Type*} [Fintype α]
    (hcard : Fintype.card α ≤ 2) (w : List α) : w.squareReductCount = 1 := by
  classical
  let e : α ≃ Fin (Fintype.card α) := (Fintype.truncEquivFin α).out
  let f : α → Fin 2 := fun x ↦ Fin.castLE hcard (e x)
  have hf : Function.Injective f := (Fin.castLE_injective hcard).comp e.injective
  rw [← squareReductCount_map_of_injective hf w]
  set u : List (Fin 2) := w.map f
  rcases eq_or_ne u [] with hu | hu
  · rw [hu]; exact squareReductCount_eq_one_of_isSquareFree isSquareFree_nil
  · obtain ⟨r₀, hr₀⟩ := u.squareReducts_nonempty
    have huniq : u.squareReducts = {r₀} := by
      refine Set.eq_singleton_iff_unique_mem.mpr ⟨hr₀, fun r hr ↦ ?_⟩
      rw [mem_squareReducts_iff] at hr₀ hr
      have hne : ∀ s, u.SquareReduces s → s ≠ [] := fun s hs hnil ↦ by
        have := hs.head?; rw [hnil, head?_nil] at this; exact hu (head?_eq_none_iff.mp this.symm)
      refine eq_of_mem_binarySquareFreeWords_invariants r
        ((isSquareFree_fin_two_iff_mem (hne r hr.1)).mp hr.2)
        r₀ ((isSquareFree_fin_two_iff_mem (hne r₀ hr₀.1)).mp hr₀.2)
        (hr.1.head?.trans hr₀.1.head?.symm) (hr.1.getLast?.trans hr₀.1.getLast?.symm) ?_ ?_
      · simp only [decide_eq_decide]; exact (hr.1.mem_iff 0).trans (hr₀.1.mem_iff 0).symm
      · simp only [decide_eq_decide]; exact (hr.1.mem_iff 1).trans (hr₀.1.mem_iff 1).symm
    rw [squareReductCount_def, huniq, Set.ncard_singleton]

/-- On alphabets of size at most `2`, `maxSquareReductCount k n ≤ 1`. -/
theorem maxSquareReductCount_le_one_of_le_two {k : ℕ} (hk : k ≤ 2) (n : ℕ) :
    maxSquareReductCount k n ≤ 1 :=
  Finset.sup_le fun w _ ↦ (squareReductCount_eq_one_of_card_le_two (by simpa using hk) w).le

end BinaryUniqueness

section RunExpansionSquares

variable {α : Type*}

/-- Every square-free word has no equal adjacent letters (`IsChain (· ≠ ·)`). -/
lemma IsSquareFree.isChain_ne {w : List α} (hw : w.IsSquareFree) : w.IsChain (· ≠ ·) := by
  induction w using List.twoStepInduction with
  | nil => exact .nil | singleton a => exact .singleton a
  | cons_cons a b t _ ih =>
    refine (ih b (hw.of_infix ⟨[a], [], by simp⟩)).cons fun c hc ↦ ?_
    rw [head?_cons, Option.mem_some_iff] at hc; subst hc
    intro hab; subst hab; exact hw [a] (cons_ne_nil a []) ⟨[], t, rfl⟩

section CollapseInfix

variable [DecidableEq α]

private lemma collapse_isSuffix_append_left (A B : List α) : B.collapse <:+ (A ++ B).collapse := by
  induction A with
  | nil => exact suffix_rfl
  | cons a t ih =>
    rw [cons_append]
    cases htb : t ++ B with
    | nil => obtain ⟨_, rfl⟩ := append_eq_nil_iff.mp htb; simp
    | cons _ _ =>
      rw [collapse_cons_cons]; split_ifs
      · exact htb ▸ ih
      · exact ih.trans (by rw [htb]; exact suffix_cons _ _)

private lemma collapse_isPrefix_append_right (B C : List α) :
    B.collapse <+: (B ++ C).collapse := by
  induction B using List.twoStepInduction with
  | nil => exact nil_prefix
  | singleton a =>
    rw [collapse_singleton, singleton_append]
    have hhead : (a :: C).collapse.head? = some a := by rw [collapse_head?, head?_cons]
    rcases exists_cons_of_ne_nil (by simp : (a :: C).collapse ≠ []) with ⟨c₀, cs, hcs⟩
    rw [hcs, head?_cons, Option.some.injEq] at hhead; subst hhead; exact ⟨cs, hcs.symm⟩
  | cons_cons a b t _ ih =>
    rw [collapse_cons_cons, cons_append, cons_append, collapse_cons_cons]
    split_ifs
    · exact ih b
    · rcases ih b with ⟨r, hr⟩
      exact ⟨r, by rw [cons_append, hr, show (b :: t) ++ C = b :: (t ++ C) from rfl]⟩

private lemma collapse_infix_of_infix {B L : List α} (h : B <:+: L) :
    B.collapse <:+: L.collapse := by
  rcases h with ⟨A, C, rfl⟩
  rcases collapse_isPrefix_append_right B C with ⟨r, hr⟩
  rcases collapse_isSuffix_append_left A (B ++ C) with ⟨l, hl⟩
  exact ⟨l, r, by rw [append_assoc A B C, ← hl, ← hr, append_assoc]⟩

private lemma collapse_append_of_getLast?_ne_head? (A B : List α) (h : A.getLast? ≠ B.head?) :
    (A ++ B).collapse = A.collapse ++ B.collapse := by
  induction A using List.twoStepInduction with
  | nil => simp
  | singleton a =>
    cases B with
    | nil => simp
    | cons b t =>
      simp only [getLast?_singleton, head?_cons, ne_eq, Option.some.injEq] at h
      rw [singleton_append, collapse_cons_cons, ite_eq_right h, collapse_singleton,
        singleton_append]
  | cons_cons a₁ a₂ t _ ih =>
    have ih' := ih a₂ (by simpa [getLast?_cons_cons] using h)
    rw [cons_append, cons_append, collapse_cons_cons, collapse_cons_cons]
    split_ifs
    · exact ih'
    · rw [show a₂ :: (t ++ B) = (a₂ :: t) ++ B from rfl, ih', cons_append]

private lemma collapse_append_of_getLast?_eq_head? {A A' B : List α} {a : α}
    (hA : A.collapse = A' ++ [a]) (hB : B.head? = some a) :
    (A ++ B).collapse = A' ++ B.collapse := by
  induction A using List.twoStepInduction generalizing A' with
  | nil => simp at hA
  | singleton x =>
    rw [collapse_singleton] at hA
    have hlen := congrArg length hA; simp only [length_singleton, length_append] at hlen
    obtain rfl : A' = [] := length_eq_zero_iff.mp (by omega)
    simp only [nil_append, cons.injEq, and_true] at hA; subst hA
    cases B with
    | nil => simp at hB
    | cons y ys =>
      simp only [head?_cons, Option.some.injEq] at hB; subst hB
      rw [singleton_append, collapse_cons_cons, ite_eq_left rfl, nil_append]
  | cons_cons x y t _ ih =>
    rw [collapse_cons_cons] at hA; rw [cons_append, cons_append, collapse_cons_cons]
    split_ifs at hA with hxy
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hxy h)]; exact ih y hA
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxy)]
      have hne : (y :: t).collapse ≠ [] := by simp
      have hlast : (y :: t).collapse.getLast? = some a := by
        have h1 := congrArg getLast? hA; rwa [getLast?_cons_of_ne_nil hne, getLast?_concat] at h1
      have hy_eq : (y :: t).collapse = (y :: t).collapse.dropLast ++ [a] := by
        have h1 := (dropLast_append_getLast hne).symm
        have hlast' : (y :: t).collapse.getLast hne = a :=
          Option.some.inj ((getLast?_eq_getLast_of_ne_nil hne).symm.trans hlast)
        rwa [hlast'] at h1
      have hcons_eq : (x :: (y :: t).collapse.dropLast) ++ [a] = A' ++ [a] := by
        rw [cons_append, ← hy_eq, hA]
      have hA' : x :: (y :: t).collapse.dropLast = A' := append_cancel_right hcons_eq
      rw [show y :: (t ++ B) = (y :: t) ++ B from rfl, ih y hy_eq, ← hA', cons_append]

private lemma eq_replicate_of_collapse_eq_singleton {l : List α} {a : α}
    (hc : l.collapse = [a]) : l = replicate l.length a := by
  induction l using List.twoStepInduction with
  | nil => simp at hc
  | singleton b => simp only [collapse_singleton, cons.injEq, and_true] at hc; subst hc; rfl
  | cons_cons x y t _ ih =>
    rw [collapse_cons_cons] at hc; split_ifs at hc with hxy
    · have hyt := ih y hc; subst hxy
      have hx : x = a := by
        have hh := congrArg head? hc
        rw [collapse_head?, head?_cons, head?_singleton, Option.some.injEq] at hh; exact hh
      subst hx; simpa [replicate_succ] using hyt
    · have hne : (y :: t).collapse ≠ [] := by simp
      have hlen := congrArg length hc; have hpos := length_pos_of_ne_nil hne
      simp only [length_cons, length_nil] at hlen; omega

end CollapseInfix

/-- Run-expansion square characterization: if `w` is square-free and `ρ` assigns positive run
lengths, then any nonempty square `u ++ u` appearing as an infix of `expandRuns w ρ` must be a
constant power `replicate m w[i]` of a single letter of `w`. -/
theorem isSquare_of_infix_expandRuns {w : List α} (hw : w.IsSquareFree)
    {ρ : Fin w.length → ℕ} (hρ : ∀ i, 1 ≤ ρ i) {u : List α} (hu : u ≠ [])
    (hsq : u ++ u <:+: expandRuns w ρ) :
    ∃ i : Fin w.length, ∃ m : ℕ, 0 < m ∧ u = replicate m w[i] := by
  classical
  have hcol_exp : (expandRuns w ρ).collapse = w := collapse_expandRuns hw.isChain_ne hρ
  have hcol_inf : (u ++ u).collapse <:+: w := hcol_exp ▸ collapse_infix_of_infix hsq
  have hcol_ne : u.collapse ≠ [] := (collapse_eq_nil_iff u).not.mpr hu
  by_cases hlen : u.collapse.length ≤ 1
  · obtain ⟨a, ha⟩ := length_eq_one_iff.mp (le_antisymm hlen (length_pos_of_ne_nil hcol_ne))
    have hu_rep : u = replicate u.length a := eq_replicate_of_collapse_eq_singleton ha
    have ha_mem_u : a ∈ u := by
      rw [hu_rep, mem_replicate]; exact ⟨Nat.ne_of_gt (length_pos_of_ne_nil hu), rfl⟩
    have ha_mem_w : a ∈ w := by
      rw [← hcol_exp, mem_collapse_iff]; exact hsq.subset (mem_append_left u ha_mem_u)
    obtain ⟨i, hi, hwi⟩ := mem_iff_getElem.mp ha_mem_w
    exact ⟨⟨i, hi⟩, u.length, length_pos_of_ne_nil hu, by simpa [hwi] using hu_rep⟩
  · exfalso; have hge2 : 2 ≤ u.collapse.length := by omega
    by_cases hgl : u.getLast? = u.head?
    · rcases exists_cons_of_ne_nil hu with ⟨a, _, hua⟩
      have ha_head : u.head? = some a := by rw [hua, head?_cons]
      have hcol_last : u.collapse.getLast? = some a := by rw [collapse_getLast?, hgl, ha_head]
      let c₁ := u.collapse.dropLast
      have hc_eq : u.collapse = c₁ ++ [a] := by
        have h1 := (dropLast_append_getLast hcol_ne).symm
        have hlast_eq : u.collapse.getLast hcol_ne = a :=
          Option.some.inj ((getLast?_eq_getLast_of_ne_nil hcol_ne).symm.trans hcol_last)
        rwa [hlast_eq] at h1
      have hc₁_ne : c₁ ≠ [] :=
        ne_nil_of_length_pos (by simp only [c₁, length_dropLast]; omega)
      have hcol_uu : (u ++ u).collapse = (c₁ ++ c₁) ++ [a] := by
        rw [collapse_append_of_getLast?_eq_head? hc_eq ha_head, hc_eq, append_assoc]
      rw [hcol_uu] at hcol_inf
      exact hw c₁ hc₁_ne ((prefix_append (c₁ ++ c₁) [a]).isInfix.trans hcol_inf)
    · rw [collapse_append_of_getLast?_ne_head? u u hgl] at hcol_inf
      exact hw u.collapse hcol_ne hcol_inf

private lemma collapse_append_eq_of_collapse_eq [DecidableEq α] (s : List α) {u₁ u₂ : List α}
    (hhead : u₁.head? = u₂.head?) (hcol : u₁.collapse = u₂.collapse) :
    (s ++ u₁).collapse = (s ++ u₂).collapse := by
  by_cases hs : s = []
  · subst hs; simpa using hcol
  · have hs_col : s.collapse ≠ [] := (collapse_eq_nil_iff s).not.mpr hs
    by_cases hgl : s.getLast? = u₁.head?
    · have hscol_last : s.collapse.getLast? = u₁.head? := by rw [collapse_getLast?, hgl]
      let a := s.collapse.getLast hs_col
      have ha_eq : s.collapse.getLast? = some a := getLast?_eq_getLast_of_ne_nil hs_col
      have hs_eq : s.collapse = s.collapse.dropLast ++ [a] := (dropLast_append_getLast hs_col).symm
      have hu₁_head : u₁.head? = some a := hscol_last.symm.trans ha_eq
      have hu₂_head : u₂.head? = some a := hhead.symm.trans hu₁_head
      rw [collapse_append_of_getLast?_eq_head? hs_eq hu₁_head,
        collapse_append_of_getLast?_eq_head? hs_eq hu₂_head, hcol]
    · rw [collapse_append_of_getLast?_ne_head? s u₁ hgl,
        collapse_append_of_getLast?_ne_head? s u₂ (fun h ↦ hgl (h.trans hhead.symm)), hcol]

private lemma expandRuns_congr_eq {c₁ c₂ : List α} (h : c₁ = c₂)
    {ρ₁ : Fin c₁.length → ℕ} {ρ₂ : Fin c₂.length → ℕ}
    (hρ : ∀ t : Fin c₁.length, ρ₁ t = ρ₂ (t.cast (congrArg length h))) :
    expandRuns c₁ ρ₁ = expandRuns c₂ ρ₂ := by
  subst h; exact congrArg (expandRuns c₁) (funext hρ)

/-- Every positive run expansion `expandRuns w ρ` square-reduces to its skeleton `w`. -/
lemma SquareReduces.expandRuns_of_one_le :
    ∀ (w : List α) (ρ : Fin w.length → ℕ), (∀ i, 1 ≤ ρ i) → SquareReduces (expandRuns w ρ) w
  | [], _, _ => by simp
  | a :: t, ρ, hρ => by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (hρ 0)
    rw [expandRuns_cons, hk]
    exact (SquareReduces.replicate_succ_singleton k a).append
      (SquareReduces.expandRuns_of_one_le t (fun i ↦ ρ i.succ) (fun i ↦ hρ i.succ))

private lemma collapse_eq_of_squareStep_expandRuns [DecidableEq α] {w : List α}
    (hw : w.IsSquareFree) {z z' : List α} (hz : z.collapse = w) (hstep : SquareStep z z') :
    z'.collapse = w := by
  rcases hstep with ⟨s, x, t, hx, hz_eq, rfl⟩
  let ρz : Fin z.collapse.length → ℕ := fun i ↦
    z.runLengths[i.val]'(by rw [runLengths_length]; exact i.isLt)
  have hρz : ∀ i, 1 ≤ ρz i := fun i ↦ one_le_of_mem_runLengths z (getElem_mem _)
  have hzw : z = expandRuns z.collapse ρz := (expandRuns_runLengths z).symm
  have hwz : z.collapse.IsSquareFree := hz ▸ hw
  have hsq : x ++ x <:+: expandRuns z.collapse ρz :=
    ⟨s, t, by rw [← hzw, hz_eq]; simp [append_assoc]⟩
  obtain ⟨i, m, hm, rfl⟩ := isSquare_of_infix_expandRuns hwz hρz hx hsq
  obtain ⟨m₀, rfl⟩ := Nat.exists_eq_add_of_le' hm
  let a := z.collapse[i]
  have hhead : (replicate (m₀ + 1) a ++ t).head? =
      (replicate (m₀ + 1) a ++ replicate (m₀ + 1) a ++ t).head? := by
    simp only [append_assoc, replicate_succ, cons_append, head?_cons]
  have hcol_tail : (replicate (m₀ + 1) a ++ t).collapse =
      (replicate (m₀ + 1) a ++ replicate (m₀ + 1) a ++ t).collapse := by
    rw [← replicate_add, collapse_replicate_succ_append,
      show m₀ + 1 + (m₀ + 1) = (m₀ + m₀ + 1) + 1 by omega, collapse_replicate_succ_append]
  rw [show s ++ replicate (m₀ + 1) a ++ t = s ++ (replicate (m₀ + 1) a ++ t) by simp [append_assoc],
    collapse_append_eq_of_collapse_eq s hhead hcol_tail, ← hz, hz_eq]
  congr 1; simp [a, append_assoc]

/-- Every word reachable from a positive run expansion of a square-free word `w` is itself a
positive run expansion of `w`. -/
theorem exists_expandRuns_of_squareReduces_expandRuns {w : List α} (hw : w.IsSquareFree)
    {ρ : Fin w.length → ℕ} (hρ : ∀ i, 1 ≤ ρ i) {z : List α}
    (hred : SquareReduces (expandRuns w ρ) z) :
    ∃ ρ' : Fin w.length → ℕ, (∀ i, 1 ≤ ρ' i) ∧ z = expandRuns w ρ' := by
  classical
  have hcol : z.collapse = w := by
    have h0 : (expandRuns w ρ).collapse = w := collapse_expandRuns hw.isChain_ne hρ
    induction hred with
    | refl => exact h0
    | tail _ hstep ih => exact collapse_eq_of_squareStep_expandRuns hw ih hstep
  refine ⟨fun i ↦ z.runLengths[i.val]'(by rw [runLengths_length, hcol]; exact i.isLt),
    fun i ↦ one_le_of_mem_runLengths z (getElem_mem _), ?_⟩
  exact (expandRuns_runLengths z).symm.trans (expandRuns_congr_eq hcol fun _ ↦ rfl)

/-- Any positive run expansion of a square-free word `w` has unique square-free reduct `w`. -/
theorem squareReducts_expandRuns_eq_singleton {w : List α} (hw : w.IsSquareFree)
    {ρ : Fin w.length → ℕ} (hρ : ∀ i, 1 ≤ ρ i) : (expandRuns w ρ).squareReducts = {w} := by
  classical
  refine Set.eq_singleton_iff_unique_mem.mpr
    ⟨⟨SquareReduces.expandRuns_of_one_le w ρ hρ, hw⟩, fun z hz ↦ ?_⟩
  obtain ⟨ρ', hρ', rfl⟩ := exists_expandRuns_of_squareReduces_expandRuns hw hρ hz.1
  exact ((collapse_eq_self_iff _).mpr hz.2.isChain_ne).symm.trans
    (collapse_expandRuns hw.isChain_ne hρ')

/-- Any positive run expansion of a square-free word `w` has `squareReductCount = 1`. -/
theorem squareReductCount_expandRuns_eq_one {w : List α} (hw : w.IsSquareFree)
    {ρ : Fin w.length → ℕ} (hρ : ∀ i, 1 ≤ ρ i) : (expandRuns w ρ).squareReductCount = 1 := by
  rw [squareReductCount_def, squareReducts_expandRuns_eq_singleton hw hρ, Set.ncard_singleton]

end RunExpansionSquares

section ReductionGraphsAndMetrics

/-- The directed square-reduction graph on nonempty words over `Fin k`, with an arc `u → v`
whenever `u.1.SquareStep v.1`. -/
def squareReductDigraph (k : ℕ) : Digraph {w : List (Fin k) // w ≠ []} where
  Adj u v := SquareStep u.val v.val

/-- Definitional unfolding of `List.squareReductDigraph`. -/
lemma squareReductDigraph_def (k : ℕ) :
    squareReductDigraph k = ⟨fun u v ↦ SquareStep u.val v.val⟩ := rfl

/-- Adjacency characterization for `List.squareReductDigraph`. -/
@[simp, grind =] lemma squareReductDigraph_adj (k : ℕ)
    {u v : {w : List (Fin k) // w ≠ []}} :
    (squareReductDigraph k).Adj u v ↔ SquareStep u.val v.val := Iff.rfl

/-- The undirected square-reduction graph on nonempty words over `Fin k`, with edges joining `u`
and `v` whenever `SquareStep u.1 v.1 ∨ SquareStep v.1 u.1`. -/
def squareReductGraph (k : ℕ) : SimpleGraph {w : List (Fin k) // w ≠ []} where
  Adj u v := SquareStep u.val v.val ∨ SquareStep v.val u.val
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with h | h <;> exact Nat.lt_irrefl _ h.length_lt⟩

/-- Definitional unfolding of `List.squareReductGraph`. -/
lemma squareReductGraph_def (k : ℕ) :
    (squareReductGraph k).Adj = fun u v ↦ SquareStep u.val v.val ∨ SquareStep v.val u.val := rfl

/-- Adjacency characterization for `List.squareReductGraph`. -/
@[simp, grind =] lemma squareReductGraph_adj (k : ℕ)
    {u v : {w : List (Fin k) // w ≠ []}} :
    (squareReductGraph k).Adj u v ↔ SquareStep u.val v.val ∨ SquareStep v.val u.val := Iff.rfl

/-- Multi-step square reduction implies reachability in `squareReductGraph k`. -/
lemma squareReductGraph_reachable_of_squareReduces {k : ℕ} {a b : List (Fin k)}
    (ha : a ≠ []) (hb : b ≠ []) (h : SquareReduces a b) :
    (squareReductGraph k).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction h with
  | refl => exact SimpleGraph.Reachable.refl _
  | @tail _ _ _ hs ih => exact (ih hs.ne_nil_left).trans (SimpleGraph.Adj.reachable (Or.inl hs))

/-- Reachability in `squareReductGraph k` preserves `head?`, `getLast?`, and occurring letters. -/
lemma squareReductGraph_reachable_invariants {k : ℕ}
    {u v : {w : List (Fin k) // w ≠ []}} (h : (squareReductGraph k).Reachable u v) :
    u.val.head? = v.val.head? ∧ u.val.getLast? = v.val.getLast? ∧ ∀ a : Fin k, a ∈ u.val ↔
        a ∈ v.val := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact ⟨rfl, rfl, fun _ ↦ Iff.rfl⟩
  | @tail _ _ _ hadj ih =>
    rcases hadj with hs | hs
    · exact ⟨ih.1.trans hs.head?.symm, ih.2.1.trans hs.getLast?.symm,
        fun a ↦ (ih.2.2 a).trans (hs.mem_iff a).symm⟩
    · exact ⟨ih.1.trans hs.head?, ih.2.1.trans hs.getLast?, fun a ↦ (ih.2.2 a).trans (hs.mem_iff a)⟩

/-- Every word in `binarySquareFreeWords` is nonempty. -/
lemma ne_nil_of_mem_binarySquareFreeWords {r : List (Fin 2)}
    (hr : r ∈ binarySquareFreeWords) : r ≠ [] := by
  simp only [binarySquareFreeWords_def, mem_cons, not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- Explicit bijection between connected components of `squareReductGraph 2` and the six
nonempty binary square-free words `binarySquareFreeWords.toFinset`. -/
noncomputable def squareReductGraphTwoComponentEquiv :
    (squareReductGraph 2).ConnectedComponent ≃ binarySquareFreeWords.toFinset := by
  let S := binarySquareFreeWords.toFinset
  let f : S → (squareReductGraph 2).ConnectedComponent := fun r ↦
    (squareReductGraph 2).connectedComponentMk
      ⟨r.val, ne_nil_of_mem_binarySquareFreeWords (mem_toFinset.mp r.property)⟩
  have hbij : Function.Bijective f := by
    constructor
    · rintro ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ heq
      dsimp only [f] at heq; rw [SimpleGraph.ConnectedComponent.eq] at heq
      obtain ⟨hhead, hlast, hmem⟩ := squareReductGraph_reachable_invariants heq
      exact Subtype.ext (eq_of_mem_binarySquareFreeWords_invariants r₁ (mem_toFinset.mp hr₁) r₂
        (mem_toFinset.mp hr₂) hhead hlast
        (decide_eq_decide.mpr (hmem 0)) (decide_eq_decide.mpr (hmem 1)))
    · intro c; obtain ⟨⟨w, hw⟩, hc⟩ := c.exists_rep
      obtain ⟨r, hred, hsf⟩ := exists_squareReduces_isSquareFree w
      have hr_ne : r ≠ [] := fun hnil ↦ by
        have := hred.head?; rw [hnil, head?_nil] at this; exact hw (head?_eq_none_iff.mp this.symm)
      refine ⟨⟨r, mem_toFinset.mpr ((isSquareFree_fin_two_iff_mem hr_ne).mp hsf)⟩, ?_⟩
      change (squareReductGraph 2).connectedComponentMk _ = c; rw [← hc]
      change (squareReductGraph 2).connectedComponentMk _ =
        (squareReductGraph 2).connectedComponentMk ⟨w, hw⟩
      rw [SimpleGraph.ConnectedComponent.eq]
      exact (squareReductGraph_reachable_of_squareReduces hw hr_ne hred).symm
  exact (Equiv.ofBijective f hbij).symm

/-- Fintype instance on connected components of `squareReductGraph 2`. -/
noncomputable instance instFintypeConnectedComponentSquareReductGraphTwo :
    Fintype (squareReductGraph 2).ConnectedComponent :=
  Fintype.ofEquiv _ squareReductGraphTwoComponentEquiv.symm

/-- The undirected binary square-reduction graph has exactly `6` connected components,
corresponding to the six nonempty binary square-free words. -/
theorem card_connectedComponent_squareReductGraph_two :
    Fintype.card (squareReductGraph 2).ConnectedComponent = 6 := by
  rw [Fintype.card_congr squareReductGraphTwoComponentEquiv, Fintype.card_coe]; decide

/-- Finiteness of connected components of `squareReductGraph 2`. -/
theorem finite_connectedComponent_squareReductGraph_two :
    Finite (squareReductGraph 2).ConnectedComponent := inferInstance

/-- Bounded-length multi-step square reduction: `SquareReducesIn d w w'` holds when `w` reduces
to `w'` in exactly `d` square reduction steps. -/
inductive SquareReducesIn {α : Type*} : ℕ → List α → List α → Prop
  | zero (w : List α) : SquareReducesIn 0 w w
  | succ {n : ℕ} {w w' w'' : List α} :
      SquareStep w w' → SquareReducesIn n w' w'' → SquareReducesIn (n + 1) w w''

/-- Zero-step characterization of `List.SquareReducesIn`. -/
@[simp, grind =] lemma squareReducesIn_zero_iff {α : Type*} {w w' : List α} :
    SquareReducesIn 0 w w' ↔ w = w' :=
  ⟨fun h ↦ by cases h; rfl, by rintro rfl; exact .zero w⟩

/-- Successor-step characterization of `List.SquareReducesIn`. -/
lemma squareReducesIn_succ_iff {α : Type*} {n : ℕ} {w w'' : List α} :
    SquareReducesIn (n + 1) w w'' ↔ ∃ w' : List α, SquareStep w w' ∧ SquareReducesIn n w' w'' :=
  ⟨fun h ↦ by cases h with | succ h1 h2 => exact ⟨_, h1, h2⟩, fun ⟨_, h1, h2⟩ ↦ .succ h1 h2⟩

/-- A single `SquareStep` gives a `1`-step reduction. -/
lemma SquareReducesIn.one {α : Type*} {w w' : List α} (h : SquareStep w w') :
    SquareReducesIn 1 w w' := .succ h (.zero w')

/-- Concatenating `m`-step and `n`-step reductions yields an `(m + n)`-step reduction. -/
lemma SquareReducesIn.trans {α : Type*} {m n : ℕ} {w₁ w₂ w₃ : List α}
    (h₁ : SquareReducesIn m w₁ w₂) (h₂ : SquareReducesIn n w₂ w₃) :
    SquareReducesIn (m + n) w₁ w₃ := by
  induction h₁ with
  | zero _ => simpa using h₂
  | succ hs _ ih => rw [Nat.succ_add]; exact .succ hs (ih h₂)

/-- Every `d`-step square reduction decreases length by at least `d`. -/
lemma SquareReducesIn.length_add_le {α : Type*} {d : ℕ} {w w' : List α}
    (h : SquareReducesIn d w w') : w'.length + d ≤ w.length := by
  induction h with | zero _ => simp | succ hs _ ih => have := hs.length_lt; omega

/-- Forgetting step count maps `SquareReducesIn d w w'` to `SquareReduces w w'`. -/
lemma SquareReducesIn.to_squareReduces {α : Type*} {d : ℕ} {w w' : List α}
    (h : SquareReducesIn d w w') : SquareReduces w w' := by
  induction h with
  | zero _ => exact .refl _
  | succ hs _ ih => exact (SquareReduces.single hs).trans ih

/-- Mapping along any function preserves `SquareReducesIn`. -/
lemma SquareReducesIn.map {α β : Type*} (f : α → β) {d : ℕ} {w w' : List α}
    (h : SquareReducesIn d w w') : SquareReducesIn d (w.map f) (w'.map f) := by
  induction h with | zero _ => exact .zero _ | succ hs _ ih => exact .succ (hs.map f) ih

/-- Pulling back `SquareReducesIn` along an injective map preserves step count. -/
lemma exists_squareReducesIn_of_map_of_injective {α β : Type*} {f : α → β}
    (hf : Function.Injective f) {d : ℕ} {w : List α} {r' : List β}
    (h : SquareReducesIn d (w.map f) r') :
    ∃ r : List α, SquareReducesIn d w r ∧ r.map f = r' := by
  induction d generalizing w with
  | zero => rw [squareReducesIn_zero_iff] at h; exact ⟨w, .zero w, h⟩
  | succ _ ih =>
    rw [squareReducesIn_succ_iff] at h; rcases h with ⟨u', hstep, hred⟩
    obtain ⟨u, hstep_u, rfl⟩ := exists_squareStep_of_squareStep_map_of_injective hf hstep
    obtain ⟨r, hred_r, hr_map⟩ := ih hred; exact ⟨r, .succ hstep_u hred_r, hr_map⟩

/-- A word `w` square-reduces to `w'` iff `SquareReducesIn d w w'` holds for some `d : ℕ`. -/
theorem exists_squareReducesIn_iff_squareReduces {α : Type*} {w w' : List α} :
    (∃ d : ℕ, SquareReducesIn d w w') ↔ SquareReduces w w' := by
  refine ⟨fun ⟨_, h⟩ ↦ h.to_squareReduces, fun h ↦ ?_⟩
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, .zero _⟩
  | @head _ _ hstep _ ih => rcases ih with ⟨d, hd⟩; exact ⟨d + 1, .succ hstep hd⟩

/-- Minimum number of square reduction steps needed to reduce `w` to a square-free word. -/
noncomputable def squareReductDist {α : Type*} (w : List α) : ℕ :=
  sInf {d : ℕ | ∃ r : List α, r.IsSquareFree ∧ SquareReducesIn d w r}

/-- Definitional unfolding of `List.squareReductDist`. -/
lemma squareReductDist_def {α : Type*} (w : List α) :
    w.squareReductDist = sInf {d : ℕ | ∃ r : List α, r.IsSquareFree ∧ SquareReducesIn d w r} := rfl

/-- The minimum distance `w.squareReductDist` is achieved by some square-free reduct `r`. -/
lemma squareReductDist_spec {α : Type*} (w : List α) :
    ∃ r : List α, r.IsSquareFree ∧ SquareReducesIn w.squareReductDist w r := by
  obtain ⟨r, hred, hsf⟩ := exists_squareReduces_isSquareFree w
  obtain ⟨d, hd⟩ := exists_squareReducesIn_iff_squareReduces.mpr hred
  exact Nat.sInf_mem (s := {d : ℕ | ∃ r : List α, r.IsSquareFree ∧ SquareReducesIn d w r})
    ⟨d, r, hsf, hd⟩

/-- Any `d`-step reduction from `w` to a square-free word bounds `w.squareReductDist ≤ d`. -/
lemma squareReductDist_le {α : Type*} {w r : List α} {d : ℕ}
    (hsf : r.IsSquareFree) (hd : SquareReducesIn d w r) : w.squareReductDist ≤ d :=
  Nat.sInf_le ⟨r, hsf, hd⟩

/-- `w.squareReductDist = 0` if and only if `w` is already square-free. -/
lemma squareReductDist_eq_zero_iff {α : Type*} {w : List α} :
    w.squareReductDist = 0 ↔ w.IsSquareFree := by
  refine ⟨fun h0 ↦ ?_, fun hsf ↦ Nat.le_zero.mp (squareReductDist_le hsf (.zero w))⟩
  obtain ⟨r, hsf, hr⟩ := squareReductDist_spec w; rw [h0, squareReducesIn_zero_iff] at hr; rwa [hr]

/-- `w.squareReductDist` never exceeds `w.length`. -/
lemma squareReductDist_le_length {α : Type*} (w : List α) : w.squareReductDist ≤ w.length := by
  obtain ⟨r, _, hr⟩ := squareReductDist_spec w; have := hr.length_add_le; omega

/-- Every nonempty word satisfies `w.squareReductDist < w.length`. -/
lemma squareReductDist_lt_length_of_ne_nil {α : Type*} {w : List α} (hw : w ≠ []) :
    w.squareReductDist < w.length := by
  obtain ⟨r, _, hr⟩ := squareReductDist_spec w
  have hr_ne : r ≠ [] := fun hnil ↦ by
    have hhd := hr.to_squareReduces.head?; rw [hnil, head?_nil] at hhd
    exact hw (head?_eq_none_iff.mp hhd.symm)
  have hr_pos : 0 < r.length := length_pos_of_ne_nil hr_ne
  have := hr.length_add_le; omega

/-- Mapping along an injective function preserves `squareReductDist`. -/
theorem squareReductDist_map_of_injective {α β : Type*} {f : α → β}
    (hf : Function.Injective f) (w : List α) :
    (w.map f).squareReductDist = w.squareReductDist := by
  have hset : {d : ℕ | ∃ r' : List β, r'.IsSquareFree ∧ SquareReducesIn d (w.map f) r'} =
      {d : ℕ | ∃ r : List α, r.IsSquareFree ∧ SquareReducesIn d w r} := by
    ext d; simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨r', hsf, hd⟩
      obtain ⟨r, hr, rfl⟩ := exists_squareReducesIn_of_map_of_injective hf hd
      exact ⟨r, hsf.of_map, hr⟩
    · rintro ⟨r, hsf, hd⟩; exact ⟨r.map f, hsf.map_of_injective hf, hd.map f⟩
  rw [squareReductDist_def, squareReductDist_def, hset]

/-- Maximum square-reduction distance over all words of length `n` over `Fin k`. -/
noncomputable def maxSquareReductDist (k n : ℕ) : ℕ :=
  (wordsOfLength (Fin k) n).sup squareReductDist

/-- Definitional unfolding of `List.maxSquareReductDist`. -/
lemma maxSquareReductDist_def (k n : ℕ) :
    maxSquareReductDist k n = (wordsOfLength (Fin k) n).sup squareReductDist := rfl

/-- Every word `w : List (Fin k)` of length `n` satisfies
`w.squareReductDist ≤ maxSquareReductDist k n`. -/
lemma squareReductDist_le_maxSquareReductDist {k n : ℕ} {w : List (Fin k)}
    (hw : w.length = n) : w.squareReductDist ≤ maxSquareReductDist k n :=
  Finset.le_sup (f := squareReductDist) (mem_wordsOfLength.mpr hw)

/-- For every alphabet size `k`, `maxSquareReductDist k 0 = 0`. -/
@[simp, grind =] lemma maxSquareReductDist_zero (k : ℕ) : maxSquareReductDist k 0 = 0 :=
  Nat.le_zero.mp (Finset.sup_le fun w hw ↦
    (squareReductDist_le_length w).trans_eq (mem_wordsOfLength.mp hw))

/-- For every alphabet size `k`, `maxSquareReductDist k 1 = 0`. -/
@[simp, grind =] lemma maxSquareReductDist_one (k : ℕ) : maxSquareReductDist k 1 = 0 := by
  refine Nat.le_zero.mp (Finset.sup_le fun w hw ↦ ?_)
  rw [mem_wordsOfLength, length_eq_one_iff] at hw; rcases hw with ⟨a, rfl⟩
  rw [squareReductDist_eq_zero_iff.mpr (isSquareFree_singleton a)]

/-- For all `k, n`, `maxSquareReductDist k n ≤ n`. -/
lemma maxSquareReductDist_le_self (k n : ℕ) : maxSquareReductDist k n ≤ n :=
  Finset.sup_le fun w hw ↦ (squareReductDist_le_length w).trans_eq (mem_wordsOfLength.mp hw)

/-- For all `k` and `0 < n`, `maxSquareReductDist k n < n`. -/
lemma maxSquareReductDist_lt_of_pos (k : ℕ) {n : ℕ} (hn : 0 < n) :
    maxSquareReductDist k n < n := by
  rcases eq_or_ne (wordsOfLength (Fin k) n) ∅ with hempty | _
  · rw [maxSquareReductDist_def, hempty, Finset.sup_empty]; exact hn
  · refine (Finset.sup_lt_iff hn).mpr fun w hw ↦ ?_
    rw [mem_wordsOfLength] at hw; rw [← hw]
    exact squareReductDist_lt_length_of_ne_nil (ne_nil_of_length_pos (by omega))

/-- Out-degree of `w : List α` in the square-reduction digraph: the number of distinct words
reachable from `w` in a single square reduction step. -/
noncomputable def squareReductOutDeg {α : Type*} (w : List α) : ℕ :=
  {w' : List α | SquareStep w w'}.ncard

/-- Definitional unfolding of `List.squareReductOutDeg`. -/
lemma squareReductOutDeg_def {α : Type*} (w : List α) :
    w.squareReductOutDeg = {w' : List α | SquareStep w w'}.ncard := rfl

private lemma squareStepSet_finite {α : Type*} (w : List α) :
    {w' : List α | SquareStep w w'}.Finite := by
  classical
  refine (w.sublists.toFinset.finite_toSet).subset fun w' hw' ↦ ?_
  rw [Finset.mem_coe, mem_toFinset, mem_sublists]; exact hw'.sublist

/-- When `[DecidableEq α]`, `w.squareReductOutDeg` equals `(w.squareStepFinset).card`. -/
theorem squareReductOutDeg_eq_card_squareStepFinset {α : Type*} [DecidableEq α] (w : List α) :
    w.squareReductOutDeg = w.squareStepFinset.card := by
  have hset : (w.squareStepFinset : Set (List α)) = {w' : List α | SquareStep w w'} := by
    ext w'; rw [Finset.mem_coe, mem_squareStepFinset_iff, Set.mem_ofPred_eq]
  rw [squareReductOutDeg_def, ← hset, Set.ncard_coe_finset]

/-- `w.squareReductOutDeg = 0` if and only if `w` is square-free. -/
lemma squareReductOutDeg_eq_zero_iff {α : Type*} {w : List α} :
    w.squareReductOutDeg = 0 ↔ w.IsSquareFree := by
  rw [squareReductOutDeg_def, Set.ncard_eq_zero (squareStepSet_finite w),
    Set.eq_empty_iff_forall_notMem]
  simp only [Set.mem_ofPred_eq, ← not_exists, ← not_isSquareFree_iff_exists_squareStep, not_not]

/-- Mapping along an injective function preserves `squareReductOutDeg`. -/
theorem squareReductOutDeg_map_of_injective {α β : Type*} {f : α → β}
    (hf : Function.Injective f) (w : List α) :
    (w.map f).squareReductOutDeg = w.squareReductOutDeg := by
  have himg : {w'' : List β | SquareStep (w.map f) w''} =
      List.map f '' {w' : List α | SquareStep w w'} := by
    ext w''; simp only [Set.mem_ofPred_eq, Set.mem_image]
    exact ⟨exists_squareStep_of_squareStep_map_of_injective hf,
      fun ⟨w', hw', hw''⟩ ↦ hw'' ▸ hw'.map f⟩
  rw [squareReductOutDeg_def, squareReductOutDeg_def, himg,
    Set.ncard_image_of_injective _ (map_injective_iff.mpr hf)]

/-- Maximum out-degree in the square-reduction digraph over words of length `n` on `Fin k`. -/
noncomputable def maxSquareReductOutDeg (k n : ℕ) : ℕ :=
  (wordsOfLength (Fin k) n).sup squareReductOutDeg

/-- Definitional unfolding of `List.maxSquareReductOutDeg`. -/
lemma maxSquareReductOutDeg_def (k n : ℕ) :
    maxSquareReductOutDeg k n = (wordsOfLength (Fin k) n).sup squareReductOutDeg := rfl

/-- Every word `w : List (Fin k)` of length `n` satisfies
`w.squareReductOutDeg ≤ maxSquareReductOutDeg k n`. -/
lemma squareReductOutDeg_le_maxSquareReductOutDeg {k n : ℕ} {w : List (Fin k)}
    (hw : w.length = n) : w.squareReductOutDeg ≤ maxSquareReductOutDeg k n :=
  Finset.le_sup (f := squareReductOutDeg) (mem_wordsOfLength.mpr hw)

/-- For every alphabet size `k`, `maxSquareReductOutDeg k 0 = 0`. -/
@[simp, grind =] lemma maxSquareReductOutDeg_zero (k : ℕ) : maxSquareReductOutDeg k 0 = 0 := by
  refine Nat.le_zero.mp (Finset.sup_le fun w hw ↦ ?_)
  rw [mem_wordsOfLength, length_eq_zero_iff] at hw; subst hw
  rw [squareReductOutDeg_eq_zero_iff.mpr isSquareFree_nil]

/-- For every alphabet size `k`, `maxSquareReductOutDeg k 1 = 0`. -/
@[simp, grind =] lemma maxSquareReductOutDeg_one (k : ℕ) : maxSquareReductOutDeg k 1 = 0 := by
  refine Nat.le_zero.mp (Finset.sup_le fun w hw ↦ ?_)
  rw [mem_wordsOfLength, length_eq_one_iff] at hw; rcases hw with ⟨a, rfl⟩
  rw [squareReductOutDeg_eq_zero_iff.mpr (isSquareFree_singleton a)]

end ReductionGraphsAndMetrics

section OpenProblemsAndConjectures

/-- Open problem of Grytczuk and Stankiewicz (2020): does there exist a finite ternary word over
`Fin 3` having exactly `80` distinct square-free reducts? -/
def TernaryReductMissingCountProblem80 : Prop :=
  ∃ w : List (Fin 3), w.squareReductCount = 80

/-- Definitional unfolding of `List.TernaryReductMissingCountProblem80`. -/
lemma ternaryReductMissingCountProblem80_def :
    TernaryReductMissingCountProblem80 = ∃ w : List (Fin 3), w.squareReductCount = 80 := rfl

/-- Logical equivalence for `List.TernaryReductMissingCountProblem80`. -/
lemma ternaryReductMissingCountProblem80_iff :
    TernaryReductMissingCountProblem80 ↔ ∃ w : List (Fin 3), w.squareReductCount = 80 := Iff.rfl

/-- Open conjecture of Grytczuk and Stankiewicz (2020): infinitely many positive integers do not
occur as `w.squareReductCount` for any finite ternary word `w : List (Fin 3)`. -/
def TernaryReductMissingValuesConjecture : Prop :=
  Set.Infinite {m : ℕ | 0 < m ∧ ¬ ∃ w : List (Fin 3), w.squareReductCount = m}

/-- Definitional unfolding of `List.TernaryReductMissingValuesConjecture`. -/
lemma ternaryReductMissingValuesConjecture_def : TernaryReductMissingValuesConjecture =
    Set.Infinite {m : ℕ | 0 < m ∧ ¬ ∃ w : List (Fin 3), w.squareReductCount = m} := rfl

/-- Logical equivalence for `List.TernaryReductMissingValuesConjecture`. -/
lemma ternaryReductMissingValuesConjecture_iff : TernaryReductMissingValuesConjecture ↔
    Set.Infinite {m : ℕ | 0 < m ∧ ¬ ∃ w : List (Fin 3), w.squareReductCount = m} := Iff.rfl

/-- Open limit conjecture of Grytczuk and Stankiewicz (2020): for every alphabet size `k ≥ 2`,
the normalized maximum square-reduction distance `maxSquareReductDist k n / n` converges to a
limit as `n → ∞`. -/
def MaxSquareReductDistLimitConjecture : Prop :=
  ∀ k ≥ 2, ∃ L : ℝ,
    Filter.Tendsto (fun n : ℕ ↦ (maxSquareReductDist k n : ℝ) / n) Filter.atTop (nhds L)

/-- Definitional unfolding of `List.MaxSquareReductDistLimitConjecture`. -/
lemma maxSquareReductDistLimitConjecture_def : MaxSquareReductDistLimitConjecture =
    ∀ k ≥ 2, ∃ L : ℝ,
      Filter.Tendsto (fun n : ℕ ↦ (maxSquareReductDist k n : ℝ) / n) Filter.atTop (nhds L) := rfl

/-- Logical equivalence for `List.MaxSquareReductDistLimitConjecture`. -/
lemma maxSquareReductDistLimitConjecture_iff : MaxSquareReductDistLimitConjecture ↔
    ∀ k ≥ 2, ∃ L : ℝ,
      Filter.Tendsto (fun n : ℕ ↦ (maxSquareReductDist k n : ℝ) / n)
        Filter.atTop (nhds L) := Iff.rfl

/-- Open out-degree conjecture of Grytczuk and Stankiewicz (2020): for every alphabet size `k ≥ 2`
and word length `n`, every word of length `n` over `Fin k` has at most `n` single-step square
reducts (`maxSquareReductOutDeg k n ≤ n`). -/
def MaxSquareReductOutDegConjecture : Prop := ∀ k ≥ 2, ∀ n : ℕ, maxSquareReductOutDeg k n ≤ n

/-- Definitional unfolding of `List.MaxSquareReductOutDegConjecture`. -/
lemma maxSquareReductOutDegConjecture_def : MaxSquareReductOutDegConjecture =
    ∀ k ≥ 2, ∀ n : ℕ, maxSquareReductOutDeg k n ≤ n := rfl

/-- Logical equivalence for `List.MaxSquareReductOutDegConjecture`. -/
lemma maxSquareReductOutDegConjecture_iff : MaxSquareReductOutDegConjecture ↔
    ∀ k ≥ 2, ∀ n : ℕ, maxSquareReductOutDeg k n ≤ n := Iff.rfl

/-- Open connectivity conjecture of Grytczuk and Stankiewicz (2020): for every alphabet size
`k ≥ 2`, the undirected square-reduction graph `squareReductGraph k` has only finitely many
connected components. -/
def SquareReductGraphFiniteComponentsConjecture : Prop :=
  ∀ k ≥ 2, Finite (squareReductGraph k).ConnectedComponent

/-- Definitional unfolding of `List.SquareReductGraphFiniteComponentsConjecture`. -/
lemma squareReductGraphFiniteComponentsConjecture_def :
    SquareReductGraphFiniteComponentsConjecture =
      ∀ k ≥ 2, Finite (squareReductGraph k).ConnectedComponent := rfl

/-- Logical equivalence for `List.SquareReductGraphFiniteComponentsConjecture`. -/
lemma squareReductGraphFiniteComponentsConjecture_iff :
    SquareReductGraphFiniteComponentsConjecture ↔
      ∀ k ≥ 2, Finite (squareReductGraph k).ConnectedComponent := Iff.rfl

end OpenProblemsAndConjectures

section Witnesses

private lemma squareStepFinset_abcbabcbc :
    ([0, 1, 2, 1, 0, 1, 2, 1, 2] : List (Fin 3)).squareStepFinset =
      {[0, 1, 2, 1, 0, 1, 2], [0, 1, 2, 1, 2]} := by decide

private lemma isSquareFree_abcbabc :
    ([0, 1, 2, 1, 0, 1, 2] : List (Fin 3)).IsSquareFree := by decide

private lemma not_isSquareFree_abcbabcbc :
    ¬ ([0, 1, 2, 1, 0, 1, 2, 1, 2] : List (Fin 3)).IsSquareFree := by decide

private lemma not_isSquareFree_abcbc :
    ¬ ([0, 1, 2, 1, 2] : List (Fin 3)).IsSquareFree := by decide

private lemma squareStepFinset_abcbc :
    ([0, 1, 2, 1, 2] : List (Fin 3)).squareStepFinset = {[0, 1, 2]} := by decide

private lemma isSquareFree_abc : ([0, 1, 2] : List (Fin 3)).IsSquareFree := by decide

/-- Concrete benchmark on `Fin 3`: the word `[0, 1, 2, 1, 0, 1, 2, 1, 2]` (`abcbabcbc`) has
exact square-free reduct set `{[0, 1, 2, 1, 0, 1, 2], [0, 1, 2]}`. -/
theorem squareReductFinset_abcbabcbc :
    ([0, 1, 2, 1, 0, 1, 2, 1, 2] : List (Fin 3)).squareReductFinset =
      {[0, 1, 2, 1, 0, 1, 2], [0, 1, 2]} := by
  rw [squareReductFinset_def, ite_eq_right_iff.mpr (fun h ↦ absurd h not_isSquareFree_abcbabcbc),
    squareStepFinset_abcbabcbc, Finset.biUnion_insert, Finset.singleton_biUnion]
  rw [squareReductFinset_def, ite_eq_left_iff.mpr (fun h ↦ absurd isSquareFree_abcbabc h)]
  rw [squareReductFinset_def, ite_eq_right_iff.mpr (fun h ↦ absurd h not_isSquareFree_abcbc),
    squareStepFinset_abcbc, Finset.singleton_biUnion]
  rw [squareReductFinset_def, ite_eq_left_iff.mpr (fun h ↦ absurd isSquareFree_abc h)]
  rfl

/-- Concrete non-vacuity benchmark on `Fin 3`: `[0, 1, 2, 1, 0, 1, 2, 1, 2]` has `2` distinct
square-free reducts, strictly separating ternary words from the binary bound `1`. -/
theorem squareReductCount_abcbabcbc :
    ([0, 1, 2, 1, 0, 1, 2, 1, 2] : List (Fin 3)).squareReductCount = 2 := by
  rw [← card_squareReductFinset, squareReductFinset_abcbabcbc]; decide

/-- Concrete out-degree witness on `Fin 3`: `[0, 1, 2, 1, 0, 1, 2, 1, 2]` has out-degree `2` in
the square-reduction digraph. -/
theorem squareReductOutDeg_abcbabcbc :
    ([0, 1, 2, 1, 0, 1, 2, 1, 2] : List (Fin 3)).squareReductOutDeg = 2 := by
  rw [squareReductOutDeg_eq_card_squareStepFinset, squareStepFinset_abcbabcbc]; decide

/-- Concrete reduction-distance witness on `Fin 3`: `[0, 1, 2, 1, 0, 1, 2, 1, 2]` reduces to a
square-free word in minimum distance `1`. -/
theorem squareReductDist_abcbabcbc :
    ([0, 1, 2, 1, 0, 1, 2, 1, 2] : List (Fin 3)).squareReductDist = 1 := by
  have hpos : 0 < ([0, 1, 2, 1, 0, 1, 2, 1, 2] : List (Fin 3)).squareReductDist :=
    Nat.pos_of_ne_zero (squareReductDist_eq_zero_iff.not.mpr not_isSquareFree_abcbabcbc)
  have hstep : SquareStep ([0, 1, 2, 1, 0, 1, 2, 1, 2] : List (Fin 3)) [0, 1, 2, 1, 0, 1, 2] :=
    mem_squareStepFinset_iff.mp (by rw [squareStepFinset_abcbabcbc]; simp)
  have hle : ([0, 1, 2, 1, 0, 1, 2, 1, 2] : List (Fin 3)).squareReductDist ≤ 1 :=
    squareReductDist_le isSquareFree_abcbabc (.one hstep)
  omega

/-- Extremal lower bound witnesses on `Fin 3` of length `9`: `2 ≤ maxSquareReductCount 3 9`,
`2 ≤ maxSquareReductOutDeg 3 9`, and `1 ≤ maxSquareReductDist 3 9`. -/
theorem maxSquareReduct_three_nine_lower_bounds :
    2 ≤ maxSquareReductCount 3 9 ∧ 2 ≤ maxSquareReductOutDeg 3 9 ∧
      1 ≤ maxSquareReductDist 3 9 :=
  ⟨squareReductCount_abcbabcbc ▸ squareReductCount_le_maxSquareReductCount rfl,
    squareReductOutDeg_abcbabcbc ▸ squareReductOutDeg_le_maxSquareReductOutDeg rfl,
    squareReductDist_abcbabcbc ▸ squareReductDist_le_maxSquareReductDist rfl⟩

end Witnesses

end List
