module

public import PaperLib.GroupTheory.GeometricGroupTheory.WordMetric
public import Mathlib.Computability.DFA

import Mathlib.Computability.EpsilonNFA
import Mathlib.Data.List.ReduceOption

/-!
# Word-Labeled Finite State Automata and Biautomatic Groups

This module introduces word-labeled finite state automata (`Language.WordFSA`), establishes their
exact equivalence with Mathlib's `Language.IsRegular` along with closure of regular languages under
alphabetic homomorphisms (`Language.IsRegular.map`), and develops biautomatic structures and
biautomatic groups (`Group.IsBiautomaticStructure`, `Group.IsBiautomatic`).

## Main declarations

- **Word-labeled finite state automata**: `Language.WordFSA`, `Language.WordFSA.AcceptsFrom`,
  `Language.WordFSA.AcceptsFrom.trans`, `Language.WordFSA.AcceptsFrom.snoc`,
  `Language.WordFSA.accepts`, `Language.WordFSA.isRegular_accepts`,
  `Language.IsRegular.exists_wordFSA`, and `Language.IsRegular.map`.
- **Biautomatic structures and groups**: `Group.IsBiautomaticStructure`, `Group.IsBiautomatic`,
  `Group.isBiautomaticStructure_of_alphabet`, `Group.isBiautomatic_of_alphabet`,
  `Group.isBiautomatic_of_finite`, `Group.isBiautomatic_of_mulEquiv_iff`, `Group.IsBiautomatic.fg`,
  `Group.isBiautomatic_multiplicative_int`, and `Group.not_isBiautomatic_multiplicative_rat`.

## References

* Damian Osajda, Piotr Przytycki, *Coxeter groups are biautomatic*, arXiv:2206.07804 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Language

/-- A word-labeled finite state automaton over alphabet `α` with state space `σ`, whose directed
transitions between states `a` and `b` are labeled by a set of finite words `edgeLabel a b`. -/
@[ext]
structure WordFSA (α : Type*) (σ : Type*) where
  /-- Set of words labeling directed transitions from the first state to the second. -/
  edgeLabel : σ → σ → Set (List α)
  /-- Initial state of the automaton. -/
  start : σ
  /-- Set of accepting states of the automaton. -/
  accept : Set σ

namespace WordFSA

variable {α σ : Type*}

/-- `M.AcceptsFrom a b w` holds when there is a directed path in `M` from `a` to `b` whose
concatenated edge labels equal `w`. -/
inductive AcceptsFrom (M : WordFSA α σ) : σ → σ → List α → Prop
  | nil (a : σ) : AcceptsFrom M a a []
  | cons {a b c : σ} {u v : List α} (hu : u ∈ M.edgeLabel a b) (hv : AcceptsFrom M b c v) :
      AcceptsFrom M a c (u ++ v)

/-- Traversing a single edge labeled `u` from `a` to `b` witnesses `M.AcceptsFrom a b u`. -/
lemma AcceptsFrom.single {M : WordFSA α σ} {a b : σ} {u : List α} (hu : u ∈ M.edgeLabel a b) :
    M.AcceptsFrom a b u := by
  simpa using AcceptsFrom.cons hu (AcceptsFrom.nil b)

/-- Concatenation of paths in a word-labeled finite state automaton. -/
lemma AcceptsFrom.trans {M : WordFSA α σ} {a b c : σ} {u v : List α}
    (hu : M.AcceptsFrom a b u) (hv : M.AcceptsFrom b c v) : M.AcceptsFrom a c (u ++ v) := by
  induction hu with
  | nil _ => simpa using hv
  | cons he _ ih =>
    rw [List.append_assoc]
    exact AcceptsFrom.cons he (ih hv)

/-- Appending a single edge at the end of a path in a word-labeled finite state automaton. -/
lemma AcceptsFrom.snoc {M : WordFSA α σ} {a b c : σ} {u v : List α}
    (hu : M.AcceptsFrom a b u) (hv : v ∈ M.edgeLabel b c) : M.AcceptsFrom a c (u ++ v) :=
  hu.trans (AcceptsFrom.single hv)

/-- The language accepted by a word-labeled finite state automaton `M`, consisting of all words
labeling paths from `M.start` to an accepting state in `M.accept`. -/
def accepts (M : WordFSA α σ) : Language α :=
  {v | ∃ q ∈ M.accept, M.AcceptsFrom M.start q v}

/-- Definitional unfolding of `Language.WordFSA.accepts`. -/
lemma accepts_def (M : WordFSA α σ) :
    M.accepts = {v | ∃ q ∈ M.accept, M.AcceptsFrom M.start q v} := rfl

/-- Membership characterization for `Language.WordFSA.accepts`. -/
@[simp, grind =]
lemma mem_accepts_iff {M : WordFSA α σ} {v : List α} :
    v ∈ M.accepts ↔ ∃ q ∈ M.accept, M.AcceptsFrom M.start q v := Iff.rfl

/-- State type of the expanded `εNFA` associated to a `WordFSA`: vertices `σ` plus internal
progress states along each labeled edge. -/
private abbrev ExpandedState (M : WordFSA α σ) :=
  σ ⊕ Σ (a : σ) (b : σ) (u : M.edgeLabel a b), Fin (u.val.length + 1)

/-- Expanded `εNFA` simulating a `WordFSA` one letter per step with ε-entry and ε-exit edges. -/
private def toεNFA (M : WordFSA α σ) : εNFA α (ExpandedState M) where
  step
    | Sum.inl a, none =>
        {q | ∃ (b : σ) (u : M.edgeLabel a b), q = Sum.inr ⟨a, b, u, 0⟩}
    | Sum.inl _, some _ => ∅
    | Sum.inr ⟨_, b, u, i⟩, none =>
        if i.val = u.val.length then {Sum.inl b} else ∅
    | Sum.inr ⟨a, b, u, i⟩, some x =>
        {q | ∃ (hi : i.val < u.val.length), u.val[i.val]'hi = x ∧
          q = Sum.inr ⟨a, b, u, ⟨i.val + 1, Nat.succ_lt_succ hi⟩⟩}
  start := {Sum.inl M.start}
  accept := Sum.inl '' M.accept

private lemma isPath_edge_from (M : WordFSA α σ) {a b : σ} (u : M.edgeLabel a b) :
    ∀ (k : ℕ) (hk : k ≤ u.val.length),
      M.toεNFA.IsPath (Sum.inr ⟨a, b, u, ⟨k, Nat.lt_succ_of_le hk⟩⟩) (Sum.inl b)
        ((u.val.drop k).map some ++ [none]) := by
  intro k hk
  induction hrem : u.val.length - k generalizing k with
  | zero =>
    have hkeq : k = u.val.length := by omega
    subst hkeq
    rw [List.drop_length, List.map_nil, List.nil_append, εNFA.isPath_singleton]
    simp [toεNFA]
  | succ m ih =>
    have hklt : k < u.val.length := by omega
    have hdrop : u.val.drop k = u.val[k]'hklt :: u.val.drop (k + 1) :=
        List.drop_eq_getElem_cons hklt
    rw [hdrop, List.map_cons, List.cons_append]
    refine εNFA.IsPath.cons _ _ _ _ _ ?_ (ih (k + 1) hklt (by omega))
    exact ⟨hklt, rfl, rfl⟩

private lemma isPath_edge (M : WordFSA α σ) {a b : σ} {u : List α} (hu : u ∈ M.edgeLabel a b) :
    M.toεNFA.IsPath (Sum.inl a) (Sum.inl b) (none :: (u.map some ++ [none])) := by
  refine εNFA.IsPath.cons (Sum.inr ⟨a, b, ⟨u, hu⟩, 0⟩) _ _ _ _ ⟨b, ⟨u, hu⟩, rfl⟩ ?_
  simpa using isPath_edge_from M ⟨u, hu⟩ 0 (Nat.zero_le _)

private lemma exists_isPath_of_acceptsFrom (M : WordFSA α σ) {a b : σ} {w : List α}
    (h : M.AcceptsFrom a b w) :
    ∃ x : List (Option α), x.reduceOption = w ∧ M.toεNFA.IsPath (Sum.inl a) (Sum.inl b) x := by
  induction h with
  | nil s => exact ⟨[], rfl, εNFA.IsPath.nil _⟩
  | cons hu _ ih =>
    obtain ⟨x, hx, hpath⟩ := ih
    refine ⟨(none :: (_root_.List.map some _ ++ [none])) ++ x, ?_,
      (εNFA.isPath_append M.toεNFA).mpr ⟨_, isPath_edge M hu, hpath⟩⟩
    have hmap : ∀ u : List α, (u.map some).reduceOption = u := fun u ↦ by
      induction u with
      | nil => rfl
      | cons a u ih => rw [List.map_cons, List.reduceOption_cons_of_some, ih]
    rw [List.reduceOption_append, List.reduceOption_cons_of_none, List.reduceOption_append,
      hmap, List.reduceOption_cons_of_none, List.reduceOption_nil, List.append_nil, hx]

private lemma acceptsFrom_of_isPath_aux (M : WordFSA α σ) :
    ∀ {x : List (Option α)} {s : ExpandedState M} {c : σ},
      M.toεNFA.IsPath s (Sum.inl c) x →
      match s with
      | Sum.inl a => M.AcceptsFrom a c x.reduceOption
      | Sum.inr ⟨_, b, u, i⟩ =>
          ∃ v : List α, x.reduceOption = u.val.drop i.val ++ v ∧ M.AcceptsFrom b c v := by
  intro x
  induction x with
  | nil =>
    intro s c hpath
    have hs := (εNFA.isPath_nil M.toεNFA).mp hpath
    subst hs
    exact AcceptsFrom.nil c
  | cons o xs ih =>
    intro s c hpath
    cases hpath with
    | cons t _ _ _ _ hstep hrest =>
      cases s with
      | inl a =>
        cases o with
        | none =>
          rcases hstep with ⟨b, u, rfl⟩
          obtain ⟨v, hv, hacc⟩ := ih hrest
          rw [Fin.val_zero, List.drop_zero] at hv
          rw [List.reduceOption_cons_of_none, hv]
          exact AcceptsFrom.cons u.property hacc
        | some ch =>
          exact False.elim hstep
      | inr p =>
        rcases p with ⟨a, b, u, i⟩
        cases o with
        | none =>
          simp only [toεNFA] at hstep
          split_ifs at hstep with hi
          · rw [Set.mem_singleton_iff] at hstep
            subst hstep
            refine ⟨xs.reduceOption, ?_, ih hrest⟩
            rw [List.reduceOption_cons_of_none, hi, List.drop_length, List.nil_append]
          · exact False.elim hstep
        | some ch =>
          rcases hstep with ⟨hi, hch, rfl⟩
          obtain ⟨v, hv, hacc⟩ := ih hrest
          refine ⟨v, ?_, hacc⟩
          rw [List.reduceOption_cons_of_some, hv, List.drop_eq_getElem_cons hi, hch,
            List.cons_append]

private lemma toεNFA_accepts (M : WordFSA α σ) : M.toεNFA.accepts = M.accepts := by
  ext w
  rw [εNFA.mem_accepts_iff_exists_path, mem_accepts_iff]
  constructor
  · rintro ⟨s₁, s₂, x, hs₁, ⟨q, hq, rfl⟩, rfl, hpath⟩
    rw [toεNFA] at hs₁
    rw [Set.mem_singleton_iff] at hs₁
    subst hs₁
    exact ⟨q, hq, acceptsFrom_of_isPath_aux M hpath⟩
  · rintro ⟨q, hq, hacc⟩
    obtain ⟨x, hx, hpath⟩ := exists_isPath_of_acceptsFrom M hacc
    exact ⟨Sum.inl M.start, Sum.inl q, x, rfl, ⟨q, hq, rfl⟩, hx, hpath⟩

/-- Every word-labeled finite state automaton with finitely many states and finitely many edge
labels between each pair of states accepts a regular language. -/
theorem isRegular_accepts [Finite σ] (M : WordFSA α σ)
    (hfin : ∀ a b : σ, (M.edgeLabel a b).Finite) : M.accepts.IsRegular := by
  have hfin_edge : ∀ a b : σ, Finite (M.edgeLabel a b) := fun a b ↦ (hfin a b).to_subtype
  have hfin_state : Finite (ExpandedState M) := inferInstance
  let _ : Fintype (ExpandedState M) := Fintype.ofFinite (ExpandedState M)
  rw [Language.isRegular_iff]
  refine ⟨Set (ExpandedState M), inferInstance, M.toεNFA.toNFA.toDFA, ?_⟩
  rw [NFA.toDFA_correct, εNFA.toNFA_correct, toεNFA_accepts]

end WordFSA

/-- Every regular language over a finite alphabet is accepted by a word-labeled finite state
automaton with finite state space and finite edge-label sets. -/
theorem IsRegular.exists_wordFSA {α : Type*} [Finite α] {L : Language α} (hL : L.IsRegular) :
    ∃ (σ : Type) (_ : Fintype σ) (M : WordFSA α σ),
      (∀ a b : σ, (M.edgeLabel a b).Finite) ∧ M.accepts = L := by
  obtain ⟨σ, hfinσ, D, rfl⟩ := hL
  let M : WordFSA α σ :=
    { edgeLabel := fun a b ↦ {u | ∃ c : α, u = [c] ∧ D.step a c = b}
      start := D.start
      accept := D.accept }
  have hfin_edge : ∀ a b : σ, (M.edgeLabel a b).Finite := fun a b ↦
    (Set.finite_range fun c : α ↦ [c]).subset fun u ⟨c, hc, _⟩ ↦ ⟨c, hc.symm⟩
  have hpath : ∀ a b w, M.AcceptsFrom a b w ↔ D.evalFrom a w = b := by
    intro a b w
    constructor
    · intro h
      induction h with
      | nil _ => rfl
      | cons hu _ ih =>
        rcases hu with ⟨c, rfl, rfl⟩
        simpa [DFA.evalFrom_cons] using ih
    · induction w generalizing a with
      | nil =>
        intro h
        rw [DFA.evalFrom_nil] at h
        subst h
        exact WordFSA.AcceptsFrom.nil a
      | cons c w ih =>
        intro h
        rw [DFA.evalFrom_cons] at h
        exact WordFSA.AcceptsFrom.cons (b := D.step a c) (u := [c]) ⟨c, rfl, rfl⟩ (ih _ h)
  refine ⟨σ, hfinσ, M, hfin_edge, ?_⟩
  ext w
  simp [M, WordFSA.mem_accepts_iff, DFA.mem_accepts, DFA.eval, hpath]

/-- Regular languages are closed under alphabet homomorphisms `Language.map f`. -/
theorem IsRegular.map {α β : Type*} (f : α → β) {L : Language α} (hL : L.IsRegular) :
    (L.map f).IsRegular := by
  obtain ⟨σ, hfinσ, D, rfl⟩ := hL
  let N : NFA β σ :=
    { step := fun s b ↦ ⋃ a ∈ {a : α | f a = b}, {D.step s a}
      start := {D.start}
      accept := D.accept }
  have heval : ∀ (s : σ) (w : List β),
      N.evalFrom {s} w = {q | ∃ u : List α, u.map f = w ∧ D.evalFrom s u = q} := by
    intro s w
    induction w generalizing s with
    | nil =>
      ext q
      simp [NFA.evalFrom_nil, eq_comm]
    | cons b w ih =>
      ext q
      rw [NFA.evalFrom_cons, NFA.stepSet_singleton, NFA.mem_evalFrom_iff_exists]
      constructor
      · rintro ⟨t, ht, hq⟩
        simp only [N, Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_ofPred_eq] at ht
        rcases ht with ⟨a, ha, rfl⟩
        rw [ih] at hq
        rcases hq with ⟨u, hu, rfl⟩
        exact ⟨a :: u, by simp [ha, hu], rfl⟩
      · rintro ⟨u, hu, rfl⟩
        cases u with
        | nil => simp at hu
        | cons a u =>
          simp only [List.map_cons, List.cons.injEq] at hu
          refine ⟨D.step s a, ?_, ?_⟩
          · exact Set.mem_iUnion₂.mpr ⟨a, hu.1, rfl⟩
          · rw [ih]
            exact ⟨u, hu.2, rfl⟩
  rw [Language.isRegular_iff]
  refine ⟨Set σ, inferInstance, N.toDFA, ?_⟩
  rw [NFA.toDFA_correct]
  ext w
  rw [NFA.mem_accepts]
  change (∃ q ∈ D.accept, q ∈ N.evalFrom {D.start} w) ↔ w ∈ List.map f '' D.accepts
  rw [heval]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨q, hq, u, rfl, rfl⟩
    exact ⟨u, hq, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨D.evalFrom D.start u, hu, u, rfl, rfl⟩

end Language

namespace Group

section Biautomatic

variable {G : Type*} [Group G]

/-- A biautomatic structure on a group `G` consists of a finite symmetric generating set `S`, a
regular language `L` over `S` mapping surjectively and finite-to-one onto `G` via word product,
and right and left fellow-traveller constants `C, C' : ℕ` measured in `Group.wordLength S`. -/
def IsBiautomaticStructure (S : Set G) (L : Language S) (C C' : ℕ) : Prop :=
  S.Finite ∧
    IsSymmetricGeneratingSet S ∧
    L.IsRegular ∧
    (∀ g : G, ∃ v ∈ L, (v.map Subtype.val).prod = g) ∧
    (∀ g : G, {v ∈ L | (v.map Subtype.val).prod = g}.Finite) ∧
    (∀ (s : S) (g g' : G), g' = g * s.val →
      ∀ v ∈ L, (v.map Subtype.val).prod = g →
      ∀ v' ∈ L, (v'.map Subtype.val).prod = g' →
      ∀ i : ℕ, wordLength S (((v.take i).map Subtype.val).prod⁻¹ *
        ((v'.take i).map Subtype.val).prod) ≤ C) ∧
    (∀ (s : S) (g g' : G), g' = s.val * g →
      ∀ v ∈ L, (v.map Subtype.val).prod = g →
      ∀ v' ∈ L, (v'.map Subtype.val).prod = g' →
      ∀ i : ℕ, wordLength S (((v.take i).map Subtype.val).prod⁻¹ * s.val⁻¹ *
        ((v'.take i).map Subtype.val).prod) ≤ C')

/-- Definitional unfolding of `Group.IsBiautomaticStructure`. -/
lemma isBiautomaticStructure_def (S : Set G) (L : Language S) (C C' : ℕ) :
    IsBiautomaticStructure S L C C' =
      (S.Finite ∧
        IsSymmetricGeneratingSet S ∧
        L.IsRegular ∧
        (∀ g : G, ∃ v ∈ L, (v.map Subtype.val).prod = g) ∧
        (∀ g : G, {v ∈ L | (v.map Subtype.val).prod = g}.Finite) ∧
        (∀ (s : S) (g g' : G), g' = g * s.val →
          ∀ v ∈ L, (v.map Subtype.val).prod = g →
          ∀ v' ∈ L, (v'.map Subtype.val).prod = g' →
          ∀ i : ℕ, wordLength S (((v.take i).map Subtype.val).prod⁻¹ *
            ((v'.take i).map Subtype.val).prod) ≤ C) ∧
        (∀ (s : S) (g g' : G), g' = s.val * g →
          ∀ v ∈ L, (v.map Subtype.val).prod = g →
          ∀ v' ∈ L, (v'.map Subtype.val).prod = g' →
          ∀ i : ℕ, wordLength S (((v.take i).map Subtype.val).prod⁻¹ * s.val⁻¹ *
            ((v'.take i).map Subtype.val).prod) ≤ C')) := rfl

/-- Logical characterization of `Group.IsBiautomaticStructure`. -/
@[simp, grind =]
lemma isBiautomaticStructure_iff {S : Set G} {L : Language S} {C C' : ℕ} :
    IsBiautomaticStructure S L C C' ↔
      S.Finite ∧
        IsSymmetricGeneratingSet S ∧
        L.IsRegular ∧
        (∀ g : G, ∃ v ∈ L, (v.map Subtype.val).prod = g) ∧
        (∀ g : G, {v ∈ L | (v.map Subtype.val).prod = g}.Finite) ∧
        (∀ (s : S) (g g' : G), g' = g * s.val →
          ∀ v ∈ L, (v.map Subtype.val).prod = g →
          ∀ v' ∈ L, (v'.map Subtype.val).prod = g' →
          ∀ i : ℕ, wordLength S (((v.take i).map Subtype.val).prod⁻¹ *
            ((v'.take i).map Subtype.val).prod) ≤ C) ∧
        (∀ (s : S) (g g' : G), g' = s.val * g →
          ∀ v ∈ L, (v.map Subtype.val).prod = g →
          ∀ v' ∈ L, (v'.map Subtype.val).prod = g' →
          ∀ i : ℕ, wordLength S (((v.take i).map Subtype.val).prod⁻¹ * s.val⁻¹ *
            ((v'.take i).map Subtype.val).prod) ≤ C') := Iff.rfl

/-- Finiteness of the generating set in a biautomatic structure. -/
lemma IsBiautomaticStructure.finite_generators {S : Set G} {L : Language S} {C C' : ℕ}
    (h : IsBiautomaticStructure S L C C') : S.Finite := h.1

/-- The generating set of a biautomatic structure is a symmetric generating set. -/
lemma IsBiautomaticStructure.isSymmetricGeneratingSet {S : Set G} {L : Language S} {C C' : ℕ}
    (h : IsBiautomaticStructure S L C C') : IsSymmetricGeneratingSet S := h.2.1

/-- Regularity of the normal-form language in a biautomatic structure. -/
lemma IsBiautomaticStructure.isRegular {S : Set G} {L : Language S} {C C' : ℕ}
    (h : IsBiautomaticStructure S L C C') : L.IsRegular := h.2.2.1

/-- Surjectivity of evaluation onto `G` in a biautomatic structure. -/
lemma IsBiautomaticStructure.surjective {S : Set G} {L : Language S} {C C' : ℕ}
    (h : IsBiautomaticStructure S L C C') (g : G) :
    ∃ v ∈ L, (v.map Subtype.val).prod = g := h.2.2.2.1 g

/-- Finite-to-one fiber property in a biautomatic structure. -/
lemma IsBiautomaticStructure.finite_fiber {S : Set G} {L : Language S} {C C' : ℕ}
    (h : IsBiautomaticStructure S L C C') (g : G) :
    {v ∈ L | (v.map Subtype.val).prod = g}.Finite := h.2.2.2.2.1 g

/-- Right fellow-traveller inequality of a biautomatic structure. -/
lemma IsBiautomaticStructure.right_fellow_traveller {S : Set G} {L : Language S} {C C' : ℕ}
    (h : IsBiautomaticStructure S L C C') {s : S} {g g' : G} (hg' : g' = g * s.val)
    {v v' : List S} (hv : v ∈ L) (hvg : (v.map Subtype.val).prod = g)
    (hv' : v' ∈ L) (hv'g : (v'.map Subtype.val).prod = g') (i : ℕ) :
    wordLength S (((v.take i).map Subtype.val).prod⁻¹ *
      ((v'.take i).map Subtype.val).prod) ≤ C :=
  h.2.2.2.2.2.1 s g g' hg' v hv hvg v' hv' hv'g i

/-- Left fellow-traveller inequality of a biautomatic structure. -/
lemma IsBiautomaticStructure.left_fellow_traveller {S : Set G} {L : Language S} {C C' : ℕ}
    (h : IsBiautomaticStructure S L C C') {s : S} {g g' : G} (hg' : g' = s.val * g)
    {v v' : List S} (hv : v ∈ L) (hvg : (v.map Subtype.val).prod = g)
    (hv' : v' ∈ L) (hv'g : (v'.map Subtype.val).prod = g') (i : ℕ) :
    wordLength S (((v.take i).map Subtype.val).prod⁻¹ * s.val⁻¹ *
      ((v'.take i).map Subtype.val).prod) ≤ C' :=
  h.2.2.2.2.2.2 s g g' hg' v hv hvg v' hv' hv'g i

variable (G) in
/-- A group `G` is biautomatic if it admits a biautomatic structure `(S, L, C, C')`. -/
def IsBiautomatic : Prop :=
  ∃ (S : Set G) (L : Language S) (C C' : ℕ), IsBiautomaticStructure S L C C'

/-- Definitional unfolding of `Group.IsBiautomatic`. -/
lemma isBiautomatic_def :
    IsBiautomatic G = ∃ (S : Set G) (L : Language S) (C C' : ℕ),
      IsBiautomaticStructure S L C C' := rfl

/-- Logical characterization of `Group.IsBiautomatic`. -/
@[simp, grind =]
lemma isBiautomatic_iff :
    IsBiautomatic G ↔ ∃ (S : Set G) (L : Language S) (C C' : ℕ),
      IsBiautomaticStructure S L C C' := Iff.rfl

/-- Pushing a biautomatic regular language on a finite alphabet `α` forward along an evaluation
map `f : α → G` produces a `Group.IsBiautomaticStructure` on `Set.range f`. -/
theorem isBiautomaticStructure_of_alphabet {α : Type*} [Finite α] (f : α → G)
    (hS : IsSymmetricGeneratingSet (Set.range f))
    {L : Language α} (hL : L.IsRegular)
    (hsurj : ∀ g : G, ∃ v ∈ L, (v.map f).prod = g)
    (hfin : ∀ g : G, {v ∈ L | (v.map f).prod = g}.Finite)
    {C C' : ℕ}
    (hright : ∀ (s : Set.range f) (g g' : G), g' = g * s.val →
      ∀ v ∈ L, (v.map f).prod = g →
      ∀ v' ∈ L, (v'.map f).prod = g' →
      ∀ i : ℕ, wordLength (Set.range f) (((v.take i).map f).prod⁻¹ *
        ((v'.take i).map f).prod) ≤ C)
    (hleft : ∀ (s : Set.range f) (g g' : G), g' = s.val * g →
      ∀ v ∈ L, (v.map f).prod = g →
      ∀ v' ∈ L, (v'.map f).prod = g' →
      ∀ i : ℕ, wordLength (Set.range f) (((v.take i).map f).prod⁻¹ * s.val⁻¹ *
        ((v'.take i).map f).prod) ≤ C') :
    IsBiautomaticStructure (Set.range f)
      (L.map fun a ↦ (⟨f a, Set.mem_range_self a⟩ : Set.range f)) C C' := by
  let φ : α → Set.range f := fun a ↦ ⟨f a, Set.mem_range_self a⟩
  have hval : ∀ u : List α, (u.map φ).map Subtype.val = u.map f := fun u ↦ by
    rw [List.map_map]; rfl
  refine ⟨Set.finite_range f, hS, hL.map φ, ?_, ?_, ?_, ?_⟩
  · intro g
    obtain ⟨u, hu, hprod⟩ := hsurj g
    exact ⟨u.map φ, ⟨u, hu, rfl⟩, by rw [hval, hprod]⟩
  · intro g
    refine ((hfin g).image (List.map φ)).subset ?_
    rintro w ⟨⟨u, hu, rfl⟩, hprod⟩
    refine ⟨u, ⟨hu, ?_⟩, rfl⟩
    rwa [hval] at hprod
  · rintro s g g' hg' _ ⟨u, hu, rfl⟩ hgu _ ⟨u', hu', rfl⟩ hgu' i
    rw [hval] at hgu hgu'
    rw [← List.map_take, ← List.map_take, hval, hval]
    exact hright s g g' hg' u hu hgu u' hu' hgu' i
  · rintro s g g' hg' _ ⟨u, hu, rfl⟩ hgu _ ⟨u', hu', rfl⟩ hgu' i
    rw [hval] at hgu hgu'
    rw [← List.map_take, ← List.map_take, hval, hval]
    exact hleft s g g' hg' u hu hgu u' hu' hgu' i

/-- A group admitting a regular biautomatic language over a finite alphabet `α` mapping onto a
symmetric generating set `Set.range f` is biautomatic. -/
theorem isBiautomatic_of_alphabet {α : Type*} [Finite α] (f : α → G)
    (hS : IsSymmetricGeneratingSet (Set.range f))
    {L : Language α} (hL : L.IsRegular)
    (hsurj : ∀ g : G, ∃ v ∈ L, (v.map f).prod = g)
    (hfin : ∀ g : G, {v ∈ L | (v.map f).prod = g}.Finite)
    {C C' : ℕ}
    (hright : ∀ (s : Set.range f) (g g' : G), g' = g * s.val →
      ∀ v ∈ L, (v.map f).prod = g →
      ∀ v' ∈ L, (v'.map f).prod = g' →
      ∀ i : ℕ, wordLength (Set.range f) (((v.take i).map f).prod⁻¹ *
        ((v'.take i).map f).prod) ≤ C)
    (hleft : ∀ (s : Set.range f) (g g' : G), g' = s.val * g →
      ∀ v ∈ L, (v.map f).prod = g →
      ∀ v' ∈ L, (v'.map f).prod = g' →
      ∀ i : ℕ, wordLength (Set.range f) (((v.take i).map f).prod⁻¹ * s.val⁻¹ *
        ((v'.take i).map f).prod) ≤ C') :
    IsBiautomatic G :=
  ⟨Set.range f, L.map fun a ↦ ⟨f a, Set.mem_range_self a⟩, C, C',
    isBiautomaticStructure_of_alphabet f hS hL hsurj hfin hright hleft⟩

/-- Every finite group is biautomatic. -/
theorem isBiautomatic_of_finite [Finite G] : IsBiautomatic G := by
  let S : Set G := Set.univ
  let L : Language S := {v | v.length = 1}
  let D : DFA S (Fin 3) :=
    { step := fun q _ ↦
        match q with
        | ⟨0, _⟩ => ⟨1, by omega⟩
        | ⟨1, _⟩ => ⟨2, by omega⟩
        | ⟨2, _⟩ => ⟨2, by omega⟩
      start := ⟨0, by omega⟩
      accept := {⟨1, by omega⟩} }
  have hLreg : L.IsRegular := by
    refine ⟨Fin 3, inferInstance, D, ?_⟩
    have htrap : ∀ w : List S, D.evalFrom ⟨2, by omega⟩ w = ⟨2, by omega⟩ := by
      intro w; induction w with
      | nil => rfl
      | cons _ _ ih => exact ih
    ext v
    rw [DFA.mem_accepts, DFA.eval]
    change D.evalFrom ⟨0, by omega⟩ v ∈ ({⟨1, by omega⟩} : Set (Fin 3)) ↔ v.length = 1
    cases v with
    | nil => simp
    | cons a v =>
      cases v with
      | nil => simp [D]
      | cons b v =>
        have hstep2 : D.evalFrom ⟨0, by omega⟩ (a :: b :: v) = ⟨2, by omega⟩ := by
          rw [DFA.evalFrom_cons, DFA.evalFrom_cons]
          exact htrap v
        rw [hstep2]
        simp
  refine ⟨S, L, 1, 1, Set.finite_univ, IsSymmetricGeneratingSet.univ, hLreg, ?_, ?_, ?_, ?_⟩
  · intro g
    exact ⟨[⟨g, trivial⟩], rfl, by simp⟩
  · intro g
    refine (Set.finite_range fun s : S ↦ [s]).subset ?_
    rintro v ⟨hv, _⟩
    have hv' : v.length = 1 := hv
    cases v with
    | nil => simp at hv'
    | cons a v =>
      cases v with
      | nil => exact ⟨a, rfl⟩
      | cons _ _ => simp at hv'
  · intro s g g' _ v _ _ v' _ _ i
    exact wordLength_le_one_of_mem trivial
  · intro s g g' _ v _ _ v' _ _ i
    exact wordLength_le_one_of_mem trivial

private lemma wordLength_image_mulEquiv {H : Type*} [Group H] (e : G ≃* H) (S : Set G) (g : G) :
    wordLength (e '' S) (e g) = wordLength S g := by
  have hsymm : symmUnit (e '' S) = e '' symmUnit S := by
    ext y
    constructor
    · intro hy
      rcases mem_symmUnit_iff.mp hy with ⟨x, hx, rfl⟩ | ⟨x, hx, hyx⟩ | rfl
      · exact ⟨x, subset_symmUnit S hx, rfl⟩
      · refine ⟨x⁻¹, inv_mem_symmUnit_of_mem (subset_symmUnit S hx), ?_⟩
        rw [map_inv, hyx, inv_inv]
      · exact ⟨1, one_mem_symmUnit S, map_one e⟩
    · rintro ⟨x, hx, rfl⟩
      rcases mem_symmUnit_iff.mp hx with hS | hinv | rfl
      · exact subset_symmUnit _ ⟨x, hS, rfl⟩
      · have hmem : (e x)⁻¹ ∈ symmUnit (e '' S) :=
          subset_symmUnit _ ⟨x⁻¹, hinv, map_inv e x⟩
        simpa using inv_mem_symmUnit_of_mem hmem
      · rw [map_one]; exact one_mem_symmUnit _
  rw [wordLength_def, wordLength_def, Monoid.setWordLength_def, Monoid.setWordLength_def, hsymm]
  congr 1
  ext n
  constructor
  · rintro ⟨w, ⟨hw, hprod⟩, rfl⟩
    refine ⟨w.map e.symm, ⟨?_, ?_⟩, List.length_map _⟩
    · intro a ha
      rcases List.mem_map.mp ha with ⟨b, hb, rfl⟩
      rcases hw b hb with ⟨x, hx, rfl⟩
      simpa using hx
    · apply e.injective
      change e.toMonoidHom (w.map e.symm).prod = e g
      rw [MonoidHom.map_list_prod, List.map_map]
      have hcomp : (⇑e.toMonoidHom ∘ ⇑e.symm) = id := funext e.apply_symm_apply
      rw [hcomp, List.map_id, hprod]
  · rintro ⟨w, ⟨hw, hprod⟩, rfl⟩
    refine ⟨w.map e, ⟨?_, ?_⟩, List.length_map _⟩
    · intro b hb
      rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩
      exact ⟨a, hw a ha, rfl⟩
    · change (w.map e.toMonoidHom).prod = e g
      rw [← MonoidHom.map_list_prod, hprod]
      rfl

private lemma isBiautomatic_of_mulEquiv {H : Type*} [Group H] (e : G ≃* H)
    (hG : IsBiautomatic G) : IsBiautomatic H := by
  obtain ⟨S, L, C, C', hS⟩ := hG
  let φ : S ≃ (e '' S : Set H) :=
    { toFun := fun s ↦ ⟨e s.val, ⟨s.val, s.property, rfl⟩⟩
      invFun := fun t ↦ ⟨e.symm t.val, by
        rcases t.property with ⟨x, hx, hxt⟩
        have : e.symm t.val = x := by rw [← hxt, e.symm_apply_apply]
        rwa [this]⟩
      left_inv := fun s ↦ Subtype.ext (e.symm_apply_apply s.val)
      right_inv := fun t ↦ Subtype.ext (e.apply_symm_apply t.val) }
  have hprod_map : ∀ u : List S,
      ((u.map φ).map Subtype.val).prod = e (u.map Subtype.val).prod := fun u ↦ by
    change ((u.map φ).map Subtype.val).prod = e.toMonoidHom (u.map Subtype.val).prod
    rw [MonoidHom.map_list_prod, List.map_map, List.map_map]
    rfl
  refine ⟨e '' S, L.map φ, C, C', hS.finite_generators.image e,
    hS.isSymmetricGeneratingSet.image_mulEquiv e, hS.isRegular.map φ, ?_, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨u, hu, hgu⟩ := hS.surjective (e.symm h)
    exact ⟨u.map φ, ⟨u, hu, rfl⟩, by rw [hprod_map, hgu, e.apply_symm_apply]⟩
  · intro h
    refine ((hS.finite_fiber (e.symm h)).image (List.map φ)).subset ?_
    rintro w ⟨⟨u, hu, rfl⟩, hprod⟩
    refine ⟨u, ⟨hu, ?_⟩, rfl⟩
    rw [hprod_map] at hprod
    exact e.injective (hprod.trans (e.apply_symm_apply h).symm)
  · rintro t h h' hh' _ ⟨u, hu, rfl⟩ hhu _ ⟨u', hu', rfl⟩ hhu' i
    rw [hprod_map] at hhu hhu'
    have hgu : (u.map Subtype.val).prod = e.symm h :=
      e.injective (hhu.trans (e.apply_symm_apply h).symm)
    have hgu' : (u'.map Subtype.val).prod = e.symm h' :=
      e.injective (hhu'.trans (e.apply_symm_apply h').symm)
    have hrel : e.symm h' = e.symm h * (φ.symm t).val := by
      rw [hh', map_mul]; rfl
    rw [← List.map_take, ← List.map_take, hprod_map, hprod_map, ← map_inv, ← map_mul,
      wordLength_image_mulEquiv]
    exact hS.right_fellow_traveller hrel hu hgu hu' hgu' i
  · rintro t h h' hh' _ ⟨u, hu, rfl⟩ hhu _ ⟨u', hu', rfl⟩ hhu' i
    rw [hprod_map] at hhu hhu'
    have hgu : (u.map Subtype.val).prod = e.symm h :=
      e.injective (hhu.trans (e.apply_symm_apply h).symm)
    have hgu' : (u'.map Subtype.val).prod = e.symm h' :=
      e.injective (hhu'.trans (e.apply_symm_apply h').symm)
    have hrel : e.symm h' = (φ.symm t).val * e.symm h := by
      rw [hh', map_mul]; rfl
    have htval : t.val = e (φ.symm t).val := (e.apply_symm_apply t.val).symm
    rw [← List.map_take, ← List.map_take, hprod_map, hprod_map, htval,
      ← map_inv, ← map_inv, ← map_mul, ← map_mul, wordLength_image_mulEquiv]
    exact hS.left_fellow_traveller hrel hu hgu hu' hgu' i

/-- Biautomaticity is invariant under multiplicative group isomorphism. -/
theorem isBiautomatic_of_mulEquiv_iff {H : Type*} [Group H] (e : G ≃* H) :
    IsBiautomatic G ↔ IsBiautomatic H :=
  ⟨isBiautomatic_of_mulEquiv e, isBiautomatic_of_mulEquiv e.symm⟩

/-- Every biautomatic group is finitely generated. -/
theorem IsBiautomatic.fg (h : IsBiautomatic G) : Group.FG G := by
  obtain ⟨S, _, _, _, hS⟩ := h
  exact Group.fg_iff.mpr ⟨S, hS.isSymmetricGeneratingSet.closure_eq_top, hS.finite_generators⟩

end Biautomatic

section Witnesses

private lemma int_eval_replicate_pos (n : ℕ) :
    ((List.replicate n (Multiplicative.ofAdd (1 : ℤ))).prod) = Multiplicative.ofAdd (n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.prod_cons, ih, ← ofAdd_add]
    congr 1
    omega

private lemma int_eval_replicate_neg (n : ℕ) :
    ((List.replicate n (Multiplicative.ofAdd (-1 : ℤ))).prod) =
      Multiplicative.ofAdd (-(n : ℤ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.prod_cons, ih, ← ofAdd_add]
    congr 1
    omega

private lemma wordLength_intSymmetricGenSet_le (k : ℤ) :
    wordLength intSymmetricGenSet (Multiplicative.ofAdd k) ≤ k.natAbs := by
  by_cases hk : 0 ≤ k
  · have hprod := int_eval_replicate_pos k.natAbs
    have hcast : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg hk
    rw [hcast] at hprod
    have hw : Monoid.IsWordOver (symmUnit intSymmetricGenSet)
        (List.replicate k.natAbs (Multiplicative.ofAdd (1 : ℤ))) (Multiplicative.ofAdd k) := by
      refine ⟨fun a ha ↦ ?_, hprod⟩
      rw [List.mem_replicate.mp ha |>.2]
      exact subset_symmUnit _ (by simp)
    exact (Monoid.setWordLength_le_length hw).trans_eq (List.length_replicate)
  · have hprod := int_eval_replicate_neg k.natAbs
    have hcast : -(k.natAbs : ℤ) = k := by omega
    rw [hcast] at hprod
    have hw : Monoid.IsWordOver (symmUnit intSymmetricGenSet)
        (List.replicate k.natAbs (Multiplicative.ofAdd (-1 : ℤ))) (Multiplicative.ofAdd k) := by
      refine ⟨fun a ha ↦ ?_, hprod⟩
      rw [List.mem_replicate.mp ha |>.2]
      exact subset_symmUnit _ (by simp)
    exact (Monoid.setWordLength_le_length hw).trans_eq (List.length_replicate)

private def intSignPureLang : Language Bool :=
  {v | (∀ b ∈ v, b = true) ∨ (∀ b ∈ v, b = false)}

private lemma isRegular_intSignPureLang : intSignPureLang.IsRegular := by
  let D : DFA Bool (Fin 4) :=
    { step := fun q b ↦
        match q.val, b with
        | 0, true => ⟨1, by omega⟩
        | 0, false => ⟨2, by omega⟩
        | 1, true => ⟨1, by omega⟩
        | 1, false => ⟨3, by omega⟩
        | 2, true => ⟨3, by omega⟩
        | 2, false => ⟨2, by omega⟩
        | _, _ => ⟨3, by omega⟩
      start := ⟨0, by omega⟩
      accept := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} }
  have htrap : ∀ w : List Bool, D.evalFrom ⟨3, by omega⟩ w = ⟨3, by omega⟩ := by
    intro w; induction w with
    | nil => rfl
    | cons b w ih => cases b <;> exact ih
  have heval1 : ∀ w : List Bool,
      D.evalFrom ⟨1, by omega⟩ w = if ∀ b ∈ w, b = true then ⟨1, by omega⟩ else ⟨3, by omega⟩ := by
    intro w
    induction w with
    | nil => simp
    | cons b w ih =>
      cases b
      · rw [DFA.evalFrom_cons]
        have hstep : D.step ⟨1, by omega⟩ false = ⟨3, by omega⟩ := rfl
        rw [hstep, htrap]; simp
      · rw [DFA.evalFrom_cons]
        have hstep : D.step ⟨1, by omega⟩ true = ⟨1, by omega⟩ := rfl
        rw [hstep, ih]; simp
  have heval2 : ∀ w : List Bool,
      D.evalFrom ⟨2, by omega⟩ w =
        if ∀ b ∈ w, b = false then ⟨2, by omega⟩ else ⟨3, by omega⟩ := by
    intro w
    induction w with
    | nil => simp
    | cons b w ih =>
      cases b
      · rw [DFA.evalFrom_cons]
        have hstep : D.step ⟨2, by omega⟩ false = ⟨2, by omega⟩ := rfl
        rw [hstep, ih]; simp
      · rw [DFA.evalFrom_cons]
        have hstep : D.step ⟨2, by omega⟩ true = ⟨3, by omega⟩ := rfl
        rw [hstep, htrap]; simp
  refine ⟨Fin 4, inferInstance, D, ?_⟩
  ext w
  rw [DFA.mem_accepts, DFA.eval]
  change D.evalFrom ⟨0, by omega⟩ w ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} :
    Set (Fin 4)) ↔ (∀ b ∈ w, b = true) ∨ (∀ b ∈ w, b = false)
  cases w with
  | nil => simp
  | cons b w =>
    cases b
    · rw [DFA.evalFrom_cons]
      have hstep : D.step ⟨0, by omega⟩ false = ⟨2, by omega⟩ := rfl
      rw [hstep, heval2]
      split_ifs with h
      · exact iff_of_true (by simp) (Or.inr fun x hx ↦ by
          rcases List.mem_cons.mp hx with rfl | hx
          · rfl
          · exact h x hx)
      · refine iff_of_false (by simp) ?_
        rintro (ht | hf)
        · exact Bool.false_ne_true (ht false List.mem_cons_self)
        · exact h fun x hx ↦ hf x (List.mem_cons_of_mem false hx)
    · rw [DFA.evalFrom_cons]
      have hstep : D.step ⟨0, by omega⟩ true = ⟨1, by omega⟩ := rfl
      rw [hstep, heval1]
      split_ifs with h
      · exact iff_of_true (by simp) (Or.inl fun x hx ↦ by
          rcases List.mem_cons.mp hx with rfl | hx
          · rfl
          · exact h x hx)
      · refine iff_of_false (by simp) ?_
        rintro (ht | hf)
        · exact h fun x hx ↦ ht x (List.mem_cons_of_mem true hx)
        · exact Bool.false_ne_true (hf true List.mem_cons_self).symm

private def intBoolGen (b : Bool) : Multiplicative ℤ :=
  cond b (Multiplicative.ofAdd (1 : ℤ)) (Multiplicative.ofAdd (-1 : ℤ))

private lemma range_intBoolGen : Set.range intBoolGen = intSymmetricGenSet := by
  ext x
  simp only [Set.mem_range, mem_intSymmetricGenSet, intBoolGen]
  constructor
  · rintro ⟨b, rfl⟩; cases b <;> simp
  · rintro (rfl | rfl)
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩

private lemma intSignPureLang_word_val {v : List Bool} (hv : v ∈ intSignPureLang) :
    (∃ n : ℕ, v = List.replicate n true ∧
      (v.map intBoolGen).prod = Multiplicative.ofAdd (n : ℤ)) ∨
    (∃ n : ℕ, v = List.replicate n false ∧
      (v.map intBoolGen).prod = Multiplicative.ofAdd (-(n : ℤ))) := by
  have hf_true : intBoolGen true = Multiplicative.ofAdd (1 : ℤ) := rfl
  have hf_false : intBoolGen false = Multiplicative.ofAdd (-1 : ℤ) := rfl
  rcases hv with ht | hf
  · left
    have hrep : v = List.replicate v.length true := List.eq_replicate_iff.mpr ⟨rfl, ht⟩
    refine ⟨v.length, hrep, ?_⟩
    conv_lhs => rw [hrep]
    rw [List.map_replicate, hf_true]
    exact int_eval_replicate_pos v.length
  · right
    have hrep : v = List.replicate v.length false := List.eq_replicate_iff.mpr ⟨rfl, hf⟩
    refine ⟨v.length, hrep, ?_⟩
    conv_lhs => rw [hrep]
    rw [List.map_replicate, hf_false]
    exact int_eval_replicate_neg v.length

private lemma intSignPureLang_take_prod {u : List Bool} {m : ℤ} (hu : u ∈ intSignPureLang)
    (hum : (u.map intBoolGen).prod = Multiplicative.ofAdd m) (i : ℕ) :
    ((u.take i).map intBoolGen).prod =
      Multiplicative.ofAdd (if 0 ≤ m then (min i m.natAbs : ℤ) else -(min i m.natAbs : ℤ)) := by
  have hf_true : intBoolGen true = Multiplicative.ofAdd (1 : ℤ) := rfl
  have hf_false : intBoolGen false = Multiplicative.ofAdd (-1 : ℤ) := rfl
  rcases intSignPureLang_word_val hu with ⟨n, rfl, hprod⟩ | ⟨n, rfl, hprod⟩
  · have hm : m = (n : ℤ) := Multiplicative.ofAdd.injective (hum.symm.trans hprod)
    subst hm
    rw [List.take_replicate, List.map_replicate, hf_true, int_eval_replicate_pos]
    simp
  · have hm : m = -(n : ℤ) := Multiplicative.ofAdd.injective (hum.symm.trans hprod)
    subst hm
    rw [List.take_replicate, List.map_replicate, hf_false, int_eval_replicate_neg]
    by_cases hn : n = 0
    · subst hn; simp
    · split_ifs
      · omega
      · simp

/-- Positive infinite witness: `Multiplicative ℤ` is biautomatic, witnessed by the standard
generating set `Group.intSymmetricGenSet` and the regular language of sign-pure words
`1^* ∪ (-1)^*`. -/
theorem isBiautomatic_multiplicative_int : IsBiautomatic (Multiplicative ℤ) := by
  have hf_true : intBoolGen true = Multiplicative.ofAdd (1 : ℤ) := rfl
  have hf_false : intBoolGen false = Multiplicative.ofAdd (-1 : ℤ) := rfl
  have hprefix_diff : ∀ {v v' : List Bool} {k k' : ℤ},
      v ∈ intSignPureLang → (v.map intBoolGen).prod = Multiplicative.ofAdd k →
      v' ∈ intSignPureLang → (v'.map intBoolGen).prod = Multiplicative.ofAdd k' →
      ∀ i : ℕ,
        (((v.take i).map intBoolGen).prod⁻¹ * ((v'.take i).map intBoolGen).prod) =
          Multiplicative.ofAdd
            ((if 0 ≤ k' then (min i k'.natAbs : ℤ) else -(min i k'.natAbs : ℤ)) -
              (if 0 ≤ k then (min i k.natAbs : ℤ) else -(min i k.natAbs : ℤ))) :=
    fun hv hvk hv' hvk' i ↦ by
      rw [intSignPureLang_take_prod hv hvk i, intSignPureLang_take_prod hv' hvk' i,
        ← ofAdd_neg, ← ofAdd_add, sub_eq_neg_add]
  have hbound : ∀ (k k' s : ℤ), (s = 1 ∨ s = -1) → k' = k + s → ∀ i : ℕ,
      (((if 0 ≤ k' then (min i k'.natAbs : ℤ) else -(min i k'.natAbs : ℤ)) -
        (if 0 ≤ k then (min i k.natAbs : ℤ) else -(min i k.natAbs : ℤ)))).natAbs ≤ 2 := by
    intro k k' s hs hkk' i
    rcases hs with rfl | rfl <;> split_ifs <;> omega
  have hgen_sign : ∀ s : Set.range intBoolGen,
      Multiplicative.toAdd s.val = 1 ∨ Multiplicative.toAdd s.val = -1 := fun s ↦ by
    have hs' : s.val ∈ intSymmetricGenSet := range_intBoolGen ▸ s.property
    rcases mem_intSymmetricGenSet.mp hs' with h1 | h1
    · exact Or.inl (by simp [h1])
    · exact Or.inr (by simp [h1])
  have hstruct :=
    isBiautomaticStructure_of_alphabet intBoolGen
      (range_intBoolGen ▸ isSymmetricGeneratingSet_intSymmetricGenSet)
      isRegular_intSignPureLang ?_ ?_ (C := 2) (C' := 3) ?_ ?_
  · exact ⟨Set.range intBoolGen, _, 2, 3, hstruct⟩
  · intro g
    let k : ℤ := Multiplicative.toAdd g
    by_cases hk : 0 ≤ k
    · refine ⟨List.replicate k.natAbs true, Or.inl fun _ hb ↦ (List.mem_replicate.mp hb).2, ?_⟩
      rw [List.map_replicate, hf_true, int_eval_replicate_pos, Int.natAbs_of_nonneg hk]
      exact ofAdd_toAdd g
    · refine ⟨List.replicate k.natAbs false, Or.inr fun _ hb ↦ (List.mem_replicate.mp hb).2, ?_⟩
      rw [List.map_replicate, hf_false, int_eval_replicate_neg]
      have hneg : -(k.natAbs : ℤ) = k := by omega
      rw [hneg]
      exact ofAdd_toAdd g
  · intro g
    let k : ℤ := Multiplicative.toAdd g
    refine ((Set.finite_singleton (List.replicate k.natAbs true)).union
      (Set.finite_singleton (List.replicate k.natAbs false))).subset ?_
    rintro v ⟨hv, hprod⟩
    rcases intSignPureLang_word_val hv with ⟨n, rfl, hpn⟩ | ⟨n, rfl, hpn⟩
    · have hk : (n : ℤ) = k := Multiplicative.ofAdd.injective
        (hpn.symm.trans (hprod.trans (ofAdd_toAdd g).symm))
      have hn : n = k.natAbs := by omega
      exact Or.inl (by simp [hn])
    · have hk : -(n : ℤ) = k := Multiplicative.ofAdd.injective
        (hpn.symm.trans (hprod.trans (ofAdd_toAdd g).symm))
      have hn : n = k.natAbs := by omega
      exact Or.inr (by simp [hn])
  · intro s g g' hg' v hv hvg v' hv' hv'g i
    let k : ℤ := Multiplicative.toAdd g
    let k' : ℤ := Multiplicative.toAdd g'
    let d : ℤ := Multiplicative.toAdd s.val
    have hkk' : k' = k + d := by simpa [k, k', d] using congrArg Multiplicative.toAdd hg'
    rw [hprefix_diff hv (hvg.trans (ofAdd_toAdd g).symm) hv' (hv'g.trans (ofAdd_toAdd g').symm) i,
      range_intBoolGen]
    exact (wordLength_intSymmetricGenSet_le _).trans (hbound k k' d (hgen_sign s) hkk' i)
  · intro s g g' hg' v hv hvg v' hv' hv'g i
    let k : ℤ := Multiplicative.toAdd g
    let k' : ℤ := Multiplicative.toAdd g'
    let d : ℤ := Multiplicative.toAdd s.val
    have hs : d = 1 ∨ d = -1 := hgen_sign s
    have hkk' : k' = k + d := by
      simpa [k, k', d, add_comm] using congrArg Multiplicative.toAdd hg'
    have hcomm : ((v.take i).map intBoolGen).prod⁻¹ * s.val⁻¹ * ((v'.take i).map intBoolGen).prod =
        (((v.take i).map intBoolGen).prod⁻¹ * ((v'.take i).map intBoolGen).prod) * s.val⁻¹ := by
      rw [mul_assoc, mul_comm s.val⁻¹, ← mul_assoc]
    have hsinv : s.val⁻¹ = Multiplicative.ofAdd (-d) := by
      have hs_eq : s.val = Multiplicative.ofAdd d := (ofAdd_toAdd s.val).symm
      rw [hs_eq, ← ofAdd_neg]
    rw [hcomm, hprefix_diff hv (hvg.trans (ofAdd_toAdd g).symm) hv'
      (hv'g.trans (ofAdd_toAdd g').symm) i, hsinv, ← ofAdd_add, range_intBoolGen]
    have hb := hbound k k' d hs hkk' i
    have h3 : (((if 0 ≤ k' then (min i k'.natAbs : ℤ) else -(min i k'.natAbs : ℤ)) -
        (if 0 ≤ k then (min i k.natAbs : ℤ) else -(min i k.natAbs : ℤ))) + -d).natAbs ≤ 3 := by
      rcases hs with hd | hd <;> rw [hd] at * <;> omega
    exact (wordLength_intSymmetricGenSet_le _).trans h3

/-- Negative sharpness witness: `Multiplicative ℚ` is not biautomatic, because it is not finitely
generated. -/
theorem not_isBiautomatic_multiplicative_rat : ¬ IsBiautomatic (Multiplicative ℚ) := by
  intro hbiaut
  have hfg : AddGroup.FG ℚ := AddGroup.fg_iff_mul_fg.mpr hbiaut.fg
  obtain ⟨S, hS⟩ := AddGroup.isAddFG_iff.mp hfg
  let D : ℕ := ∏ q ∈ S, q.den
  have hD_pos : 0 < D := Finset.prod_pos fun q _ ↦ q.den_pos
  have hD_dvd : ∀ q ∈ S, q.den ∣ D := fun q hq ↦ Finset.dvd_prod_of_mem (fun r : ℚ ↦ r.den) hq
  let H : AddSubgroup ℚ :=
    { carrier := {x : ℚ | ∃ z : ℤ, x = (z : ℚ) / (D : ℚ)}
      add_mem' := fun {a b} ⟨za, hza⟩ ⟨zb, hzb⟩ ↦
        ⟨za + zb, by rw [hza, hzb, Int.cast_add, add_div]⟩
      zero_mem' := ⟨0, by simp⟩
      neg_mem' := fun {a} ⟨za, hza⟩ ↦
        ⟨-za, by rw [hza, Int.cast_neg, neg_div]⟩ }
  have hSH : (S : Set ℚ) ⊆ H := by
    intro q hq
    obtain ⟨m, hm⟩ := hD_dvd q hq
    refine ⟨q.num * (m : ℤ), ?_⟩
    have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    have hq_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
    calc q = (q.num : ℚ) / (q.den : ℚ) := q.num_div_den.symm
      _ = ((q.num * (m : ℤ) : ℤ) : ℚ) / (D : ℚ) := by
        rw [div_eq_div_iff hq_ne hD_ne, hm]
        push_cast
        ring
  have htop : (⊤ : AddSubgroup ℚ) ≤ H := hS ▸ (AddSubgroup.closure_le H).mpr hSH
  have hmem : (1 : ℚ) / ((2 * D : ℕ) : ℚ) ∈ H := htop trivial
  obtain ⟨z, hz⟩ := hmem
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  have h2D_ne : ((2 * D : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [div_eq_div_iff h2D_ne hD_ne] at hz
  have hz' : (D : ℚ) = (z : ℚ) * (2 * (D : ℚ)) := by
    push_cast at hz
    simpa [one_mul] using hz
  have h2z : (1 : ℚ) = (z : ℚ) * 2 := by
    have h1 : (1 : ℚ) * (D : ℚ) = ((z : ℚ) * 2) * (D : ℚ) := by
      rw [one_mul, mul_assoc]
      exact hz'
    exact mul_right_cancel₀ hD_ne h1
  have hz_int : (1 : ℤ) = z * 2 := by exact_mod_cast h2z
  omega

end Witnesses

end Group
