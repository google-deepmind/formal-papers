module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Equiv.Defs

import Mathlib.Logic.Equiv.Basic

/-!
# Avoider–Enforcer and Subset Avoider–Enforcer Positional Games

General theory of alternating-move Avoider–Enforcer and Subset Avoider–Enforcer positional games
played on a finite board $B \subseteq X$ with a losing predicate $\mathrm{Loses}$ on Avoider's
stone set and a Boolean turn flag (`true` = Avoider to move, `false` = Enforcer to move). Both
players alternate claiming unclaimed elements of $B \setminus (A \cup E)$ until the board is full,
and Avoider wins iff Avoider's final stone set does not satisfy $\mathrm{Loses}$.

## Main declarations

- `Combinatorics.AvoiderWinsFrom`, `Combinatorics.EnforcerWinsFrom`, `Combinatorics.AvoiderWins`,
  `Combinatorics.EnforcerWins`, `Combinatorics.avoiderWins_def`, `Combinatorics.enforcerWins_def`,
  `Combinatorics.avoiderWinsFrom_terminal_iff`, `Combinatorics.avoiderWinsFrom_true_iff`,
  `Combinatorics.avoiderWinsFrom_false_iff`, `Combinatorics.enforcerWinsFrom_terminal_iff`,
  `Combinatorics.enforcerWinsFrom_true_iff`, `Combinatorics.enforcerWinsFrom_false_iff`,
  `Combinatorics.AvoiderWinsFrom.nonempty_sdiff_of_true`,
  `Combinatorics.EnforcerWinsFrom.nonempty_sdiff_of_false`
- `Combinatorics.enforcerWinsFrom_iff_not_avoiderWinsFrom`,
  `Combinatorics.avoiderWinsFrom_iff_not_enforcerWinsFrom`,
  `Combinatorics.enforcerWins_iff_not_avoiderWins`, `Combinatorics.avoiderWins_iff_not_enforcerWins`
- `Combinatorics.AvoiderWinsFrom.anti_loses`, `Combinatorics.AvoiderWins.anti_loses`,
  `Combinatorics.AvoiderWinsFrom.anti_avoider_stones`, `Combinatorics.avoiderWinsFrom_map_iff`,
  `Combinatorics.avoiderWins_map_iff`, `Combinatorics.avoiderWinsFrom_of_sim`
- `Combinatorics.StrictAvoiderLoses`, `Combinatorics.SubsetAvoiderLoses`,
  `Combinatorics.strictToSubsetFamily`, `Combinatorics.subsetAvoiderLoses_strictToSubsetFamily_iff`,
  `Combinatorics.avoiderWinsFrom_strictToSubsetFamily_iff`,
  `Combinatorics.avoiderWins_strictToSubsetFamily_iff`
- `Combinatorics.avoiderWins_insert_dummy_iff`, `Combinatorics.avoiderWins_subset_insert_dummy_iff`
- `Combinatorics.inducedSubsetFamilyRaw`, `Combinatorics.inducedSubsetFamily`,
  `Combinatorics.subsetAvoiderLoses_inducedSubsetFamilyRaw_iff`,
  `Combinatorics.subsetAvoiderLoses_inducedSubsetFamily_iff`,
  `Combinatorics.avoiderWinsFrom_iff_inducedSubsetFamily`
- `Combinatorics.exists_avoiderWins_fin_two`, `Combinatorics.exists_not_avoiderWins_fin_two`

## References

* Tillmann Miltzow, Miloš Stojaković, *Avoider-Enforcer Game is NP-hard*, arXiv:2208.06687
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Combinatorics

/-! ### Game Positions, Winning Predicates, and Unfolding API -/

section GamePredicates

/-- Avoider has a winning strategy from `(turn, A, E)` on finite board `B` under losing predicate
`Loses`, where `A` is Avoider's set, `E` is Enforcer's set, and `turn` (`true` = Avoider, `false` =
Enforcer) indicates the next player to move. -/
inductive AvoiderWinsFrom {X : Type*} [DecidableEq X] (B : Finset X) (Loses : Finset X → Prop) :
    Bool → Finset X → Finset X → Prop where
  | terminal {turn : Bool} {A E : Finset X} (hEmpty : B \ (A ∪ E) = ∅) (hSafe : ¬ Loses A) :
      AvoiderWinsFrom B Loses turn A E
  | avoiderStep {A E : Finset X} (m : X) (hm : m ∈ B \ (A ∪ E))
      (hNext : AvoiderWinsFrom B Loses false (insert m A) E) :
      AvoiderWinsFrom B Loses true A E
  | enforcerStep {A E : Finset X} (hne : (B \ (A ∪ E)).Nonempty)
      (hNext : ∀ e ∈ B \ (A ∪ E), AvoiderWinsFrom B Loses true A (insert e E)) :
      AvoiderWinsFrom B Loses false A E

/-- Enforcer has a winning strategy from `(turn, A, E)` on finite board `B` under losing predicate
`Loses`, where `A` is Avoider's set, `E` is Enforcer's set, and `turn` (`true` = Avoider, `false` =
Enforcer) indicates the next player to move. -/
inductive EnforcerWinsFrom {X : Type*} [DecidableEq X] (B : Finset X) (Loses : Finset X → Prop) :
    Bool → Finset X → Finset X → Prop where
  | terminal {turn : Bool} {A E : Finset X} (hEmpty : B \ (A ∪ E) = ∅) (hLose : Loses A) :
      EnforcerWinsFrom B Loses turn A E
  | avoiderStep {A E : Finset X} (hne : (B \ (A ∪ E)).Nonempty)
      (hNext : ∀ m ∈ B \ (A ∪ E), EnforcerWinsFrom B Loses false (insert m A) E) :
      EnforcerWinsFrom B Loses true A E
  | enforcerStep {A E : Finset X} (e : X) (he : e ∈ B \ (A ∪ E))
      (hNext : EnforcerWinsFrom B Loses true A (insert e E)) :
      EnforcerWinsFrom B Loses false A E

/-- Avoider has a winning strategy from `(∅, ∅)` on `B` under `Loses` (`avoiderFirst = true` when
Avoider moves first, `false` when Enforcer moves first). -/
def AvoiderWins {X : Type*} [DecidableEq X] (B : Finset X) (Loses : Finset X → Prop)
    (avoiderFirst : Bool) : Prop :=
  AvoiderWinsFrom B Loses avoiderFirst ∅ ∅

/-- Enforcer has a winning strategy from `(∅, ∅)` on `B` under `Loses` (`avoiderFirst = true` when
Avoider moves first, `false` when Enforcer moves first). -/
def EnforcerWins {X : Type*} [DecidableEq X] (B : Finset X) (Loses : Finset X → Prop)
    (avoiderFirst : Bool) : Prop :=
  EnforcerWinsFrom B Loses avoiderFirst ∅ ∅

variable {X : Type*} [DecidableEq X]

private lemma card_sdiff_insert_left_lt {B A E : Finset X} {m : X} (hm : m ∈ B \ (A ∪ E)) :
    (B \ (insert m A ∪ E)).card < (B \ (A ∪ E)).card := by
  refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun hSub ↦ ?_⟩
  · rw [Finset.mem_sdiff, Finset.mem_union] at hx ⊢
    rw [Finset.mem_insert] at hx
    exact ⟨hx.1, fun h ↦ hx.2 (h.elim (fun hA ↦ Or.inl (Or.inr hA)) Or.inr)⟩
  · have hMem := hSub hm
    rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert] at hMem
    exact hMem.2 (Or.inl (Or.inl rfl))

private lemma card_sdiff_insert_right_lt {B A E : Finset X} {e : X} (he : e ∈ B \ (A ∪ E)) :
    (B \ (A ∪ insert e E)).card < (B \ (A ∪ E)).card := by
  rw [Finset.union_comm A (insert e E), Finset.union_comm A E]
  rw [Finset.union_comm] at he
  exact card_sdiff_insert_left_lt he

/-- Definitional unfolding of `Combinatorics.AvoiderWins`. -/
lemma avoiderWins_def (B : Finset X) (Loses : Finset X → Prop) (avoiderFirst : Bool) :
    AvoiderWins B Loses avoiderFirst ↔ AvoiderWinsFrom B Loses avoiderFirst ∅ ∅ :=
  Iff.rfl

/-- Definitional unfolding of `Combinatorics.EnforcerWins`. -/
lemma enforcerWins_def (B : Finset X) (Loses : Finset X → Prop) (avoiderFirst : Bool) :
    EnforcerWins B Loses avoiderFirst ↔ EnforcerWinsFrom B Loses avoiderFirst ∅ ∅ :=
  Iff.rfl

/-- At a terminal position (`B \ (A ∪ E) = ∅`), Avoider wins iff `¬ Loses A`. -/
lemma avoiderWinsFrom_terminal_iff {B : Finset X} {Loses : Finset X → Prop} {turn : Bool}
    {A E : Finset X} (hEmpty : B \ (A ∪ E) = ∅) :
    AvoiderWinsFrom B Loses turn A E ↔ ¬ Loses A := by
  refine ⟨fun h ↦ ?_, AvoiderWinsFrom.terminal hEmpty⟩
  cases h with
  | terminal _ hSafe => exact hSafe
  | avoiderStep m hm _ => exact absurd (hEmpty ▸ hm) (Finset.notMem_empty m)
  | enforcerStep hne _ => exact absurd hEmpty hne.ne_empty

/-- At a non-terminal position on Avoider's turn (`true`), Avoider wins iff some unclaimed move
leads to an Avoider-winning position. -/
lemma avoiderWinsFrom_true_iff {B : Finset X} {Loses : Finset X → Prop} {A E : Finset X}
    (hne : (B \ (A ∪ E)).Nonempty) :
    AvoiderWinsFrom B Loses true A E ↔
      ∃ m ∈ B \ (A ∪ E), AvoiderWinsFrom B Loses false (insert m A) E := by
  refine ⟨fun h ↦ ?_, fun ⟨m, hm, hNext⟩ ↦ AvoiderWinsFrom.avoiderStep m hm hNext⟩
  cases h with
  | terminal hEmpty _ => exact absurd hEmpty hne.ne_empty
  | avoiderStep m hm hNext => exact ⟨m, hm, hNext⟩

/-- At a non-terminal position on Enforcer's turn (`false`), Avoider wins iff every unclaimed
Enforcer move leaves an Avoider-winning position. -/
lemma avoiderWinsFrom_false_iff {B : Finset X} {Loses : Finset X → Prop} {A E : Finset X}
    (hne : (B \ (A ∪ E)).Nonempty) :
    AvoiderWinsFrom B Loses false A E ↔
      ∀ e ∈ B \ (A ∪ E), AvoiderWinsFrom B Loses true A (insert e E) := by
  refine ⟨fun h ↦ ?_, AvoiderWinsFrom.enforcerStep hne⟩
  cases h with
  | terminal hEmpty _ => exact absurd hEmpty hne.ne_empty
  | enforcerStep _ hNext => exact hNext

/-- At a terminal position (`B \ (A ∪ E) = ∅`), Enforcer wins iff `Loses A`. -/
lemma enforcerWinsFrom_terminal_iff {B : Finset X} {Loses : Finset X → Prop} {turn : Bool}
    {A E : Finset X} (hEmpty : B \ (A ∪ E) = ∅) :
    EnforcerWinsFrom B Loses turn A E ↔ Loses A := by
  refine ⟨fun h ↦ ?_, EnforcerWinsFrom.terminal hEmpty⟩
  cases h with
  | terminal _ hLose => exact hLose
  | avoiderStep hne _ => exact absurd hEmpty hne.ne_empty
  | enforcerStep e he _ => exact absurd (hEmpty ▸ he) (Finset.notMem_empty e)

/-- At a non-terminal position on Avoider's turn (`true`), Enforcer wins iff every unclaimed
Avoider move leaves an Enforcer-winning position. -/
lemma enforcerWinsFrom_true_iff {B : Finset X} {Loses : Finset X → Prop} {A E : Finset X}
    (hne : (B \ (A ∪ E)).Nonempty) :
    EnforcerWinsFrom B Loses true A E ↔
      ∀ m ∈ B \ (A ∪ E), EnforcerWinsFrom B Loses false (insert m A) E := by
  refine ⟨fun h ↦ ?_, EnforcerWinsFrom.avoiderStep hne⟩
  cases h with
  | terminal hEmpty _ => exact absurd hEmpty hne.ne_empty
  | avoiderStep _ hNext => exact hNext

/-- At a non-terminal position on Enforcer's turn (`false`), Enforcer wins iff some unclaimed move
leads to an Enforcer-winning position. -/
lemma enforcerWinsFrom_false_iff {B : Finset X} {Loses : Finset X → Prop} {A E : Finset X}
    (hne : (B \ (A ∪ E)).Nonempty) :
    EnforcerWinsFrom B Loses false A E ↔
      ∃ e ∈ B \ (A ∪ E), EnforcerWinsFrom B Loses true A (insert e E) := by
  refine ⟨fun h ↦ ?_, fun ⟨e, he, hNext⟩ ↦ EnforcerWinsFrom.enforcerStep e he hNext⟩
  cases h with
  | terminal hEmpty _ => exact absurd hEmpty hne.ne_empty
  | enforcerStep e he hNext => exact ⟨e, he, hNext⟩

/-- If Avoider wins from `(true, A, E)` while `Loses A` holds, then `B \ (A ∪ E)` is nonempty. -/
lemma AvoiderWinsFrom.nonempty_sdiff_of_true {B : Finset X} {Loses : Finset X → Prop}
    {A E : Finset X} (h : AvoiderWinsFrom B Loses true A E) (hLose : Loses A) :
    (B \ (A ∪ E)).Nonempty := by
  cases h with
  | terminal _ hSafe => exact absurd hLose hSafe
  | avoiderStep m hm _ => exact ⟨m, hm⟩

/-- If Enforcer wins from `(false, A, E)` while `¬ Loses A` holds, then `B \ (A ∪ E)` is
nonempty. -/
lemma EnforcerWinsFrom.nonempty_sdiff_of_false {B : Finset X} {Loses : Finset X → Prop}
    {A E : Finset X} (h : EnforcerWinsFrom B Loses false A E) (hSafe : ¬ Loses A) :
    (B \ (A ∪ E)).Nonempty := by
  cases h with
  | terminal _ hLose => exact absurd hLose hSafe
  | enforcerStep e he _ => exact ⟨e, he⟩

/-! ### Finite Zermelo Determinacy -/

private lemma enforcerWinsFrom_iff_not_avoiderWinsFrom_aux {B : Finset X}
    {Loses : Finset X → Prop} :
    ∀ k : ℕ, ∀ (turn : Bool) (A E : Finset X), (B \ (A ∪ E)).card = k →
      (EnforcerWinsFrom B Loses turn A E ↔ ¬ AvoiderWinsFrom B Loses turn A E) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro turn A E hk
    by_cases hEmpty : B \ (A ∪ E) = ∅
    · rw [enforcerWinsFrom_terminal_iff hEmpty, avoiderWinsFrom_terminal_iff hEmpty, not_not]
    · have hne : (B \ (A ∪ E)).Nonempty := Finset.ne_empty_iff_nonempty.mp hEmpty
      cases turn
      · rw [enforcerWinsFrom_false_iff hne, avoiderWinsFrom_false_iff hne]
        push Not
        refine exists_congr fun e ↦ and_congr_right fun he ↦ ?_
        exact ih _ (hk ▸ card_sdiff_insert_right_lt he) true A (insert e E) rfl
      · rw [enforcerWinsFrom_true_iff hne, avoiderWinsFrom_true_iff hne]
        push Not
        refine forall₂_congr fun m hm ↦ ?_
        exact ih _ (hk ▸ card_sdiff_insert_left_lt hm) false (insert m A) E rfl

/-- **Finite Zermelo Determinacy**: Enforcer wins from `(turn, A, E)` iff Avoider does not win. -/
theorem enforcerWinsFrom_iff_not_avoiderWinsFrom (B : Finset X) (Loses : Finset X → Prop)
    (turn : Bool) (A E : Finset X) :
    EnforcerWinsFrom B Loses turn A E ↔ ¬ AvoiderWinsFrom B Loses turn A E :=
  enforcerWinsFrom_iff_not_avoiderWinsFrom_aux (B \ (A ∪ E)).card turn A E rfl

/-- **Finite Zermelo Determinacy**: Avoider wins from `(turn, A, E)` iff Enforcer does not win. -/
theorem avoiderWinsFrom_iff_not_enforcerWinsFrom (B : Finset X) (Loses : Finset X → Prop)
    (turn : Bool) (A E : Finset X) :
    AvoiderWinsFrom B Loses turn A E ↔ ¬ EnforcerWinsFrom B Loses turn A E := by
  rw [enforcerWinsFrom_iff_not_avoiderWinsFrom, not_not]

/-- **Finite Zermelo Determinacy** from `(∅, ∅)`: Enforcer wins iff Avoider does not win. -/
theorem enforcerWins_iff_not_avoiderWins (B : Finset X) (Loses : Finset X → Prop)
    (avoiderFirst : Bool) :
    EnforcerWins B Loses avoiderFirst ↔ ¬ AvoiderWins B Loses avoiderFirst :=
  enforcerWinsFrom_iff_not_avoiderWinsFrom B Loses avoiderFirst ∅ ∅

/-- **Finite Zermelo Determinacy** from `(∅, ∅)`: Avoider wins iff Enforcer does not win. -/
theorem avoiderWins_iff_not_enforcerWins (B : Finset X) (Loses : Finset X → Prop)
    (avoiderFirst : Bool) :
    AvoiderWins B Loses avoiderFirst ↔ ¬ EnforcerWins B Loses avoiderFirst :=
  avoiderWinsFrom_iff_not_enforcerWinsFrom B Loses avoiderFirst ∅ ∅

/-! ### Monotonicity, Bijection Equivariance, and Simulation -/

private lemma avoiderWinsFrom_anti_loses_of_subset {B : Finset X} {Loses₁ Loses₂ : Finset X → Prop}
    {turn : Bool} {A E : Finset X} (hImp : ∀ A', A ⊆ A' → Loses₁ A' → Loses₂ A')
    (h : AvoiderWinsFrom B Loses₂ turn A E) :
    AvoiderWinsFrom B Loses₁ turn A E := by
  induction h with
  | terminal hEmpty hSafe =>
    exact AvoiderWinsFrom.terminal hEmpty fun h1 ↦ hSafe (hImp _ Finset.Subset.rfl h1)
  | avoiderStep m hm _ ih =>
    exact AvoiderWinsFrom.avoiderStep m hm
      (ih fun A' hSub h1 ↦ hImp A' ((Finset.subset_insert m _).trans hSub) h1)
  | enforcerStep hne _ ih =>
    exact AvoiderWinsFrom.enforcerStep hne (fun e he ↦ ih e he hImp)

/-- Weakening `Loses` (`∀ A', Loses₁ A' → Loses₂ A'`) preserves Avoider's winning strategy. -/
theorem AvoiderWinsFrom.anti_loses {B : Finset X} {Loses₁ Loses₂ : Finset X → Prop}
    {turn : Bool} {A E : Finset X} (hImp : ∀ A', Loses₁ A' → Loses₂ A')
    (h : AvoiderWinsFrom B Loses₂ turn A E) :
    AvoiderWinsFrom B Loses₁ turn A E :=
  avoiderWinsFrom_anti_loses_of_subset (fun A' _ h1 ↦ hImp A' h1) h

/-- Weakening `Loses` (`∀ A', Loses₁ A' → Loses₂ A'`) preserves Avoider's empty-board win. -/
theorem AvoiderWins.anti_loses {B : Finset X} {Loses₁ Loses₂ : Finset X → Prop}
    {avoiderFirst : Bool} (hImp : ∀ A', Loses₁ A' → Loses₂ A')
    (h : AvoiderWins B Loses₂ avoiderFirst) :
    AvoiderWins B Loses₁ avoiderFirst :=
  AvoiderWinsFrom.anti_loses hImp h

/-- Extra-stone anti-monotonicity for Avoider: when `Loses` is monotone, removing stones from
Avoider's hand (`A₁ ⊆ A₂`) while keeping `A₁ ∪ E₁ = A₂ ∪ E₂` fixed preserves Avoider's win. -/
theorem AvoiderWinsFrom.anti_avoider_stones {B : Finset X} {Loses : Finset X → Prop}
    (hMono : Monotone Loses) {turn : Bool} {A₁ E₁ A₂ E₂ : Finset X}
    (hSub : A₁ ⊆ A₂) (hUnion : A₁ ∪ E₁ = A₂ ∪ E₂) (h : AvoiderWinsFrom B Loses turn A₂ E₂) :
    AvoiderWinsFrom B Loses turn A₁ E₁ := by
  induction h generalizing A₁ E₁ with
  | terminal hEmpty hSafe =>
    exact AvoiderWinsFrom.terminal (by rwa [hUnion]) fun h1 ↦ hSafe (hMono hSub h1)
  | avoiderStep m hm _ ih =>
    refine AvoiderWinsFrom.avoiderStep m (by rwa [hUnion])
      (ih (Finset.insert_subset_insert m hSub) ?_)
    rw [Finset.insert_union, hUnion, Finset.insert_union]
  | enforcerStep hne _ ih =>
    refine AvoiderWinsFrom.enforcerStep (by rwa [hUnion])
      (fun e he ↦ ih e (by rwa [← hUnion]) hSub ?_)
    rw [Finset.union_insert, hUnion, Finset.union_insert]

end GamePredicates

section Equivariance

private lemma insert_map_emb {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (f : X ↪ Y) (x : X) (S : Finset X) :
    insert (f x) (S.map f) = (insert x S).map f := by
  ext y; simp

private lemma map_sdiff_union {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (e : X ≃ Y) (B A E : Finset X) :
    B.map e.toEmbedding \ (A.map e.toEmbedding ∪ E.map e.toEmbedding) =
      (B \ (A ∪ E)).map e.toEmbedding := by
  ext y
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_map, Equiv.coe_toEmbedding]
  aesop

private lemma avoiderWinsFrom_map_aux {X Y : Type*} [DecidableEq X] [DecidableEq Y] (e : X ≃ Y)
    {B : Finset X} {Loses : Finset X → Prop} {Loses' : Finset Y → Prop}
    (hLoses : ∀ S : Finset X, Loses' (S.map e.toEmbedding) ↔ Loses S) :
    ∀ {turn : Bool} {A E : Finset X}, AvoiderWinsFrom B Loses turn A E →
      AvoiderWinsFrom (B.map e.toEmbedding) Loses' turn
        (A.map e.toEmbedding) (E.map e.toEmbedding) := by
  intro turn A E h
  induction h with
  | terminal hEmpty hSafe =>
    exact AvoiderWinsFrom.terminal (by rw [map_sdiff_union, hEmpty, Finset.map_empty])
      (by rw [hLoses]; exact hSafe)
  | avoiderStep m hm _ ih =>
    exact AvoiderWinsFrom.avoiderStep (e.toEmbedding m)
      (by rw [map_sdiff_union]; exact Finset.mem_map_of_mem _ hm) (by rw [insert_map_emb]; exact ih)
  | enforcerStep hne _ ih =>
    refine AvoiderWinsFrom.enforcerStep (by rw [map_sdiff_union]; exact hne.map) fun y hy ↦ ?_
    rw [map_sdiff_union] at hy
    obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hy
    rw [insert_map_emb]
    exact ih r hr

/-- Bijection equivariance of `Combinatorics.AvoiderWinsFrom`. -/
theorem avoiderWinsFrom_map_iff {X Y : Type*} [DecidableEq X] [DecidableEq Y] (e : X ≃ Y)
    {B : Finset X} {Loses : Finset X → Prop} {Loses' : Finset Y → Prop}
    (hLoses : ∀ S : Finset X, Loses' (S.map e.toEmbedding) ↔ Loses S)
    (turn : Bool) (A E : Finset X) :
    AvoiderWinsFrom (B.map e.toEmbedding) Loses' turn
      (A.map e.toEmbedding) (E.map e.toEmbedding) ↔
      AvoiderWinsFrom B Loses turn A E := by
  refine ⟨fun h ↦ ?_, avoiderWinsFrom_map_aux e hLoses⟩
  have hLoses' : ∀ T : Finset Y, Loses (T.map e.symm.toEmbedding) ↔ Loses' T := fun T ↦ by
    have hMap : (T.map e.symm.toEmbedding).map e.toEmbedding = T := by ext y; simp
    simpa [hMap] using (hLoses (T.map e.symm.toEmbedding)).symm
  simpa [Finset.map_map] using avoiderWinsFrom_map_aux e.symm hLoses' h

/-- Bijection equivariance of `Combinatorics.AvoiderWins`. -/
theorem avoiderWins_map_iff {X Y : Type*} [DecidableEq X] [DecidableEq Y] (e : X ≃ Y)
    {B : Finset X} {Loses : Finset X → Prop} {Loses' : Finset Y → Prop}
    (hLoses : ∀ S : Finset X, Loses' (S.map e.toEmbedding) ↔ Loses S)
    (avoiderFirst : Bool) :
    AvoiderWins (B.map e.toEmbedding) Loses' avoiderFirst ↔
      AvoiderWins B Loses avoiderFirst := by
  simpa [avoiderWins_def] using avoiderWinsFrom_map_iff e hLoses avoiderFirst ∅ ∅

/-- Strategy simulation under a self-bijection `σ : X ≃ X` preserving the board `B` and
reflecting `Loses` on supersets of `A`. -/
theorem avoiderWinsFrom_of_sim {X : Type*} [DecidableEq X] (σ : X ≃ X) {B : Finset X}
    {Loses : Finset X → Prop} (hB : B.map σ.toEmbedding = B)
    {turn : Bool} {A E : Finset X}
    (hLoses : ∀ S, A ⊆ S → Loses (S.map σ.toEmbedding) → Loses S)
    (h : AvoiderWinsFrom B Loses turn A E) :
    AvoiderWinsFrom B Loses turn (A.map σ.toEmbedding) (E.map σ.toEmbedding) := by
  have hMap : AvoiderWinsFrom (B.map σ.toEmbedding) (fun T ↦ Loses (T.map σ.symm.toEmbedding))
      turn (A.map σ.toEmbedding) (E.map σ.toEmbedding) := by
    refine (avoiderWinsFrom_map_iff σ (fun S ↦ ?_) turn A E).mpr h
    have hEq : (S.map σ.toEmbedding).map σ.symm.toEmbedding = S := by ext x; simp
    rw [hEq]
  rw [hB] at hMap
  refine avoiderWinsFrom_anti_loses_of_subset (fun T hSub hLose ↦ ?_) hMap
  have hSub' : A ⊆ T.map σ.symm.toEmbedding := fun x hx ↦
    Finset.mem_map.mpr ⟨σ x, hSub (Finset.mem_map_of_mem _ hx), σ.symm_apply_apply x⟩
  have hEq : (T.map σ.symm.toEmbedding).map σ.toEmbedding = T := by ext x; simp
  exact hLoses (T.map σ.symm.toEmbedding) hSub' (hEq.symm ▸ hLose)

end Equivariance

/-! ### Strict Avoider–Enforcer and Subset Avoider–Enforcer Games -/

section StrictAndSubset

/-- Avoider's losing condition in the strict Avoider–Enforcer game: `∃ f ∈ ℱ, f ⊆ A`. -/
def StrictAvoiderLoses {X : Type*} (ℱ : Set (Finset X)) (A : Finset X) : Prop :=
  ∃ f ∈ ℱ, f ⊆ A

/-- Definitional unfolding of `Combinatorics.StrictAvoiderLoses`. -/
lemma strictAvoiderLoses_def {X : Type*} (ℱ : Set (Finset X)) (A : Finset X) :
    StrictAvoiderLoses ℱ A ↔ ∃ f ∈ ℱ, f ⊆ A :=
  Iff.rfl

/-- Simplification rule for `Combinatorics.StrictAvoiderLoses`. -/
@[simp, grind =]
lemma strictAvoiderLoses_iff {X : Type*} (ℱ : Set (Finset X)) (A : Finset X) :
    StrictAvoiderLoses ℱ A ↔ ∃ f ∈ ℱ, f ⊆ A :=
  Iff.rfl

/-- `Combinatorics.StrictAvoiderLoses ℱ` is monotone in Avoider's stone set. -/
lemma monotone_strictAvoiderLoses {X : Type*} (ℱ : Set (Finset X)) :
    Monotone (StrictAvoiderLoses ℱ) := by
  rintro A₁ A₂ hSub ⟨f, hf, hfA⟩
  exact ⟨f, hf, hfA.trans hSub⟩

/-- Avoider's losing condition in the Subset Avoider–Enforcer game: `∃ p ∈ ℱ, p.2 ≤ |A ∩ p.1|`. -/
def SubsetAvoiderLoses {X : Type*} [DecidableEq X] (ℱ : Finset (Finset X × ℕ))
    (A : Finset X) : Prop :=
  ∃ p ∈ ℱ, p.2 ≤ (A ∩ p.1).card

/-- Definitional unfolding of `Combinatorics.SubsetAvoiderLoses`. -/
lemma subsetAvoiderLoses_def {X : Type*} [DecidableEq X] (ℱ : Finset (Finset X × ℕ))
    (A : Finset X) :
    SubsetAvoiderLoses ℱ A ↔ ∃ p ∈ ℱ, p.2 ≤ (A ∩ p.1).card :=
  Iff.rfl

/-- Simplification rule for `Combinatorics.SubsetAvoiderLoses`. -/
@[simp, grind =]
lemma subsetAvoiderLoses_iff {X : Type*} [DecidableEq X] (ℱ : Finset (Finset X × ℕ))
    (A : Finset X) :
    SubsetAvoiderLoses ℱ A ↔ ∃ p ∈ ℱ, p.2 ≤ (A ∩ p.1).card :=
  Iff.rfl

/-- `Combinatorics.SubsetAvoiderLoses ℱ` is monotone in Avoider's stone set. -/
lemma monotone_subsetAvoiderLoses {X : Type*} [DecidableEq X] (ℱ : Finset (Finset X × ℕ)) :
    Monotone (SubsetAvoiderLoses ℱ) := by
  rintro A₁ A₂ hSub ⟨p, hp, hCard⟩
  exact ⟨p, hp, hCard.trans (Finset.card_le_card (Finset.inter_subset_inter_right hSub))⟩

/-- Embedding a finite hypergraph `ℱ` into a Subset Avoider–Enforcer family `f ↦ (f, f.card)`. -/
def strictToSubsetFamily {X : Type*} [DecidableEq X] (ℱ : Finset (Finset X)) :
    Finset (Finset X × ℕ) :=
  ℱ.image fun f ↦ (f, f.card)

/-- Definitional unfolding of `Combinatorics.strictToSubsetFamily`. -/
lemma strictToSubsetFamily_def {X : Type*} [DecidableEq X] (ℱ : Finset (Finset X)) :
    strictToSubsetFamily ℱ = ℱ.image fun f ↦ (f, f.card) :=
  rfl

/-- Membership characterization for `Combinatorics.strictToSubsetFamily`. -/
@[simp, grind =]
lemma mem_strictToSubsetFamily_iff {X : Type*} [DecidableEq X] (ℱ : Finset (Finset X))
    (p : Finset X × ℕ) :
    p ∈ strictToSubsetFamily ℱ ↔ p.1 ∈ ℱ ∧ p.2 = p.1.card := by
  rw [strictToSubsetFamily_def, Finset.mem_image]
  exact ⟨fun ⟨f, hf, hEq⟩ ↦ hEq ▸ ⟨hf, rfl⟩, fun ⟨hf, hEq⟩ ↦ ⟨p.1, hf, Prod.ext rfl hEq.symm⟩⟩

/-- Equivalence between `Combinatorics.SubsetAvoiderLoses` on `strictToSubsetFamily ℱ` and
`Combinatorics.StrictAvoiderLoses` on `ℱ`. -/
lemma subsetAvoiderLoses_strictToSubsetFamily_iff {X : Type*} [DecidableEq X]
    (ℱ : Finset (Finset X)) (A : Finset X) :
    SubsetAvoiderLoses (strictToSubsetFamily ℱ) A ↔
      StrictAvoiderLoses (ℱ : Set (Finset X)) A := by
  simp only [subsetAvoiderLoses_iff, strictAvoiderLoses_iff, mem_strictToSubsetFamily_iff,
    Finset.mem_coe]
  constructor
  · rintro ⟨p, ⟨hp, hEq⟩, hCard⟩
    rw [hEq] at hCard
    exact ⟨p.1, hp, (Finset.eq_of_subset_of_card_le Finset.inter_subset_right hCard) ▸
      Finset.inter_subset_left⟩
  · rintro ⟨f, hf, hSub⟩
    exact ⟨(f, f.card), ⟨hf, rfl⟩, by rw [Finset.inter_eq_right.mpr hSub]⟩

/-- Equivalence of position winning predicates between the strict Avoider–Enforcer game on `ℱ`
and the Subset Avoider–Enforcer game on `strictToSubsetFamily ℱ`. -/
theorem avoiderWinsFrom_strictToSubsetFamily_iff {X : Type*} [DecidableEq X]
    (B : Finset X) (ℱ : Finset (Finset X)) (turn : Bool) (A E : Finset X) :
    AvoiderWinsFrom B (SubsetAvoiderLoses (strictToSubsetFamily ℱ)) turn A E ↔
      AvoiderWinsFrom B (StrictAvoiderLoses (ℱ : Set (Finset X))) turn A E :=
  ⟨AvoiderWinsFrom.anti_loses (fun A' ↦ (subsetAvoiderLoses_strictToSubsetFamily_iff ℱ A').mpr),
   AvoiderWinsFrom.anti_loses (fun A' ↦ (subsetAvoiderLoses_strictToSubsetFamily_iff ℱ A').mp)⟩

/-- Equivalence of empty-board winning predicates between the strict Avoider–Enforcer game on `ℱ`
and the Subset Avoider–Enforcer game on `strictToSubsetFamily ℱ`. -/
theorem avoiderWins_strictToSubsetFamily_iff {X : Type*} [DecidableEq X]
    (B : Finset X) (ℱ : Finset (Finset X)) (avoiderFirst : Bool) :
    AvoiderWins B (SubsetAvoiderLoses (strictToSubsetFamily ℱ)) avoiderFirst ↔
      AvoiderWins B (StrictAvoiderLoses (ℱ : Set (Finset X))) avoiderFirst :=
  avoiderWinsFrom_strictToSubsetFamily_iff B ℱ avoiderFirst ∅ ∅

end StrictAndSubset

/-! ### Dummy-Vertex First-Player Reduction -/

section DummyVertex

private lemma insert_sdiff_insert_left {X : Type*} [DecidableEq X] {B A E : Finset X} {d : X}
    (hdB : d ∉ B) :
    insert d B \ (insert d A ∪ E) = B \ (A ∪ E) := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union]
  aesop

private lemma notMem_insert_of_sdiff {X : Type*} [DecidableEq X] {B A E S : Finset X} {d x : X}
    (hdB : d ∉ B) (hdS : d ∉ S) (hx : x ∈ B \ (A ∪ E)) : d ∉ insert x S := by
  have hxd : x ≠ d := fun hEq ↦ hdB (hEq ▸ (Finset.mem_sdiff.mp hx).1)
  exact fun hMem ↦ (Finset.mem_insert.mp hMem).elim (fun hEq ↦ hxd hEq.symm) hdS

private lemma avoiderWinsFrom_insert_dummy_mp {X : Type*} [DecidableEq X] {B : Finset X}
    {Loses : Finset X → Prop} {d : X} (hdB : d ∉ B)
    (hDummy : ∀ S : Finset X, Loses (insert d S) ↔ Loses S)
    {turn : Bool} {A' E : Finset X} (h : AvoiderWinsFrom (insert d B) Loses turn A' E) :
    ∀ A, d ∉ A → d ∉ E → A' = insert d A → AvoiderWinsFrom B Loses turn A E := by
  induction h with
  | terminal hEmpty hSafe =>
    rintro A _ _ rfl
    rw [insert_sdiff_insert_left hdB] at hEmpty
    rw [hDummy] at hSafe
    exact AvoiderWinsFrom.terminal hEmpty hSafe
  | avoiderStep m hm _ ih =>
    rintro A hdA hdE rfl
    rw [insert_sdiff_insert_left hdB] at hm
    exact AvoiderWinsFrom.avoiderStep m hm
      (ih (insert m A) (notMem_insert_of_sdiff hdB hdA hm) hdE (Finset.insert_comm m d A))
  | enforcerStep hne _ ih =>
    rintro A hdA hdE rfl
    refine AvoiderWinsFrom.enforcerStep (by rwa [← insert_sdiff_insert_left hdB]) fun e he ↦ ?_
    exact ih e (by rwa [insert_sdiff_insert_left hdB]) A hdA
      (notMem_insert_of_sdiff hdB hdE he) rfl

private lemma avoiderWinsFrom_insert_dummy_mpr {X : Type*} [DecidableEq X] {B : Finset X}
    {Loses : Finset X → Prop} {d : X} (hdB : d ∉ B)
    (hDummy : ∀ S : Finset X, Loses (insert d S) ↔ Loses S)
    {turn : Bool} {A E : Finset X} (h : AvoiderWinsFrom B Loses turn A E) :
    d ∉ A → d ∉ E → AvoiderWinsFrom (insert d B) Loses turn (insert d A) E := by
  induction h with
  | terminal hEmpty hSafe =>
    intro _ _
    rw [← insert_sdiff_insert_left hdB] at hEmpty
    rw [← hDummy] at hSafe
    exact AvoiderWinsFrom.terminal hEmpty hSafe
  | avoiderStep m hm _ ih =>
    intro hdA hdE
    refine AvoiderWinsFrom.avoiderStep m (by rwa [insert_sdiff_insert_left hdB]) ?_
    rw [Finset.insert_comm]
    exact ih (notMem_insert_of_sdiff hdB hdA hm) hdE
  | enforcerStep hne _ ih =>
    intro hdA hdE
    refine AvoiderWinsFrom.enforcerStep (by rwa [insert_sdiff_insert_left hdB]) fun e he ↦ ?_
    rw [insert_sdiff_insert_left hdB] at he
    exact ih e he hdA (notMem_insert_of_sdiff hdB hdE he)

private lemma map_swap_eq_self {X : Type*} [DecidableEq X] {S : Finset X} {d m : X}
    (hd : d ∈ S) (hm : m ∈ S) : S.map (Equiv.swap d m).toEmbedding = S := by
  ext x; rw [Finset.mem_map]
  refine ⟨fun ⟨y, hy, hEq⟩ ↦ ?_, fun hx ↦ ⟨Equiv.swap d m x, ?_, Equiv.swap_apply_self d m x⟩⟩
  · subst hEq; rcases eq_or_ne y d with rfl | hyd; · simpa using hm
    rcases eq_or_ne y m with rfl | hym; · simpa using hd
    simpa [Equiv.swap_apply_of_ne_of_ne hyd hym] using hy
  · rcases eq_or_ne x d with rfl | hxd; · simpa using hm
    rcases eq_or_ne x m with rfl | hxm; · simpa using hd
    simpa [Equiv.swap_apply_of_ne_of_ne hxd hxm] using hx

private lemma erase_map_swap_subset {X : Type*} [DecidableEq X] {S : Finset X} {d m : X}
    (hm : m ∈ S) : (S.map (Equiv.swap d m).toEmbedding).erase d ⊆ S := by
  intro y hy
  obtain ⟨hyd, hyMap⟩ := Finset.mem_erase.mp hy
  obtain ⟨x, hxS, rfl⟩ := Finset.mem_map.mp hyMap
  by_cases hxm : x = m
  · simp [hxm] at hyd
  · by_cases hxd : x = d
    · simpa [hxd] using hm
    · simpa [Equiv.swap_apply_of_ne_of_ne hxd hxm] using hxS

private lemma avoiderWins_insert_dummy_iff_of_monotone {X : Type*} [DecidableEq X]
    {B : Finset X} {Loses : Finset X → Prop} (hMono : Monotone Loses)
    {d : X} (hdB : d ∉ B) (hDummy : ∀ S : Finset X, Loses (insert d S) ↔ Loses S) :
    AvoiderWins (insert d B) Loses true ↔ AvoiderWins B Loses false := by
  constructor
  · intro h
    rw [avoiderWins_def, avoiderWinsFrom_true_iff ⟨d, by simp⟩] at h
    obtain ⟨m, hm, hmNext⟩ := h
    by_cases hmd : m = d
    · rw [hmd] at hmNext
      exact avoiderWinsFrom_insert_dummy_mp hdB hDummy hmNext ∅
        (Finset.notMem_empty d) (Finset.notMem_empty d) rfl
    · have hmB : m ∈ B := (Finset.mem_insert.mp (Finset.mem_sdiff.mp hm).1).resolve_left hmd
      let σ : Equiv.Perm X := Equiv.swap d m
      have hBMap : (insert d B).map σ.toEmbedding = insert d B :=
        map_swap_eq_self (Finset.mem_insert_self d B) (Finset.mem_insert_of_mem hmB)
      have hSim : AvoiderWinsFrom (insert d B) Loses false
          (({m} : Finset X).map σ.toEmbedding) ((∅ : Finset X).map σ.toEmbedding) := by
        refine avoiderWinsFrom_of_sim σ hBMap (fun S hSub hLoseMap ↦ ?_) hmNext
        have hLoseErase : Loses ((S.map σ.toEmbedding).erase d) := by
          by_cases hdMem : d ∈ S.map σ.toEmbedding
          · rwa [← hDummy ((S.map σ.toEmbedding).erase d), Finset.insert_erase hdMem]
          · rwa [Finset.erase_eq_of_notMem hdMem]
        exact hMono (erase_map_swap_subset (hSub (Finset.mem_singleton_self m))) hLoseErase
      have hState : AvoiderWinsFrom (insert d B) Loses false (insert d ∅) ∅ := by
        simpa [σ, Finset.map_singleton, Equiv.swap_apply_right] using hSim
      exact avoiderWinsFrom_insert_dummy_mp hdB hDummy hState ∅
        (Finset.notMem_empty d) (Finset.notMem_empty d) rfl
  · intro h
    rw [avoiderWins_def]
    exact AvoiderWinsFrom.avoiderStep d (by simp)
      (avoiderWinsFrom_insert_dummy_mpr hdB hDummy h
        (Finset.notMem_empty d) (Finset.notMem_empty d))

/-- **Dummy-Vertex First-Player Reduction** for strict Avoider–Enforcer games: adjoining an
unconstrained dummy vertex `d ∉ B` (avoided by every `f ∈ ℱ`) reduces the Avoider-first game on
`insert d B` to the Enforcer-first game on `B`. -/
theorem avoiderWins_insert_dummy_iff {X : Type*} [DecidableEq X] {B : Finset X}
    {ℱ : Set (Finset X)} {d : X} (hdB : d ∉ B) (hdℱ : ∀ f ∈ ℱ, d ∉ f) :
    AvoiderWins (insert d B) (StrictAvoiderLoses ℱ) true ↔
      AvoiderWins B (StrictAvoiderLoses ℱ) false := by
  refine avoiderWins_insert_dummy_iff_of_monotone (monotone_strictAvoiderLoses ℱ) hdB fun S ↦ ?_
  refine ⟨fun ⟨f, hf, hfSub⟩ ↦ ⟨f, hf, fun x hx ↦ ?_⟩,
    fun ⟨f, hf, hfSub⟩ ↦ ⟨f, hf, hfSub.trans (Finset.subset_insert d S)⟩⟩
  exact (Finset.mem_insert.mp (hfSub hx)).resolve_left (fun hEq ↦ hdℱ f hf (hEq ▸ hx))

/-- **Dummy-Vertex First-Player Reduction** for Subset Avoider–Enforcer games: adjoining an
unconstrained dummy vertex `d ∉ B` (avoided by every `p ∈ ℱ`) reduces the Avoider-first game on
`insert d B` to the Enforcer-first game on `B`. -/
theorem avoiderWins_subset_insert_dummy_iff {X : Type*} [DecidableEq X] {B : Finset X}
    {ℱ : Finset (Finset X × ℕ)} {d : X} (hdB : d ∉ B) (hdℱ : ∀ p ∈ ℱ, d ∉ p.1) :
    AvoiderWins (insert d B) (SubsetAvoiderLoses ℱ) true ↔
      AvoiderWins B (SubsetAvoiderLoses ℱ) false := by
  refine avoiderWins_insert_dummy_iff_of_monotone (monotone_subsetAvoiderLoses ℱ) hdB fun S ↦ ?_
  refine exists_congr fun p ↦ and_congr_right fun hp ↦ ?_
  have hInter : insert d S ∩ p.1 = S ∩ p.1 := by
    ext x; simp only [Finset.mem_inter, Finset.mem_insert]
    exact ⟨fun ⟨hx, hxp⟩ ↦ ⟨hx.resolve_left (fun hEq ↦ hdℱ p hp (hEq ▸ hxp)), hxp⟩,
      fun ⟨hx, hxp⟩ ↦ ⟨Or.inr hx, hxp⟩⟩
  rw [hInter]

end DummyVertex

/-! ### Induced Subset Avoider–Enforcer Game -/

section InducedSubset

/-- Unfiltered induced Subset Avoider–Enforcer family on `B \ (A ∪ E)`, restricting each
`(F, k) ∈ ℱ` to `F ∩ (B \ (A ∪ E))` with reduced quota `k - |F ∩ A|`. -/
def inducedSubsetFamilyRaw {X : Type*} [DecidableEq X] (B A E : Finset X)
    (ℱ : Finset (Finset X × ℕ)) : Finset (Finset X × ℕ) :=
  ℱ.image fun p ↦ (p.1 ∩ (B \ (A ∪ E)), p.2 - (p.1 ∩ A).card)

/-- Induced Subset Avoider–Enforcer family on `B \ (A ∪ E)`, retaining pairs `(F', k')` whose
reduced quota satisfies `k' ≤ F'.card`. -/
def inducedSubsetFamily {X : Type*} [DecidableEq X] (B A E : Finset X)
    (ℱ : Finset (Finset X × ℕ)) : Finset (Finset X × ℕ) :=
  (inducedSubsetFamilyRaw B A E ℱ).filter fun q ↦ q.2 ≤ q.1.card

private lemma card_union_inter_sdiff {X : Type*} [DecidableEq X] {B A E A' F : Finset X}
    (hA' : A' ⊆ B \ (A ∪ E)) :
    ((A ∪ A') ∩ F).card = (F ∩ A).card + (A' ∩ (F ∩ (B \ (A ∪ E)))).card := by
  have hInter : A' ∩ (F ∩ (B \ (A ∪ E))) = A' ∩ F := by
    ext x; simp only [Finset.mem_inter]
    exact ⟨fun ⟨hxA', hxF, _⟩ ↦ ⟨hxA', hxF⟩, fun ⟨hxA', hxF⟩ ↦ ⟨hxA', hxF, hA' hxA'⟩⟩
  have hUnion : (A ∪ A') ∩ F = (F ∩ A) ∪ (A' ∩ F) := by
    ext x; simp only [Finset.mem_inter, Finset.mem_union]; tauto
  have hDisj : Disjoint (F ∩ A) (A' ∩ F) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp (hA' (Finset.mem_inter.mp hx2).1)).2
      (Finset.mem_union_left E (Finset.mem_inter.mp hx1).2)
  rw [hInter, hUnion, Finset.card_union_of_disjoint hDisj]

/-- On any subset `A' ⊆ B \ (A ∪ E)`, `SubsetAvoiderLoses` for `inducedSubsetFamilyRaw B A E ℱ`
agrees with `SubsetAvoiderLoses` for `ℱ` at `A ∪ A'`. -/
lemma subsetAvoiderLoses_inducedSubsetFamilyRaw_iff {X : Type*} [DecidableEq X]
    {B A E A' : Finset X} (hA' : A' ⊆ B \ (A ∪ E)) (ℱ : Finset (Finset X × ℕ)) :
    SubsetAvoiderLoses (inducedSubsetFamilyRaw B A E ℱ) A' ↔
      SubsetAvoiderLoses ℱ (A ∪ A') := by
  simp only [subsetAvoiderLoses_iff, inducedSubsetFamilyRaw, Finset.mem_image]
  constructor
  · rintro ⟨q, ⟨p, hp, rfl⟩, hCard⟩
    refine ⟨p, hp, ?_⟩
    dsimp only at hCard
    rw [card_union_inter_sdiff hA']; omega
  · rintro ⟨p, hp, hCard⟩
    refine ⟨(p.1 ∩ (B \ (A ∪ E)), p.2 - (p.1 ∩ A).card), ⟨p, hp, rfl⟩, ?_⟩
    dsimp only
    rw [card_union_inter_sdiff hA'] at hCard; omega

/-- On any subset `A' ⊆ B \ (A ∪ E)`, `SubsetAvoiderLoses` for `inducedSubsetFamily B A E ℱ`
agrees with `SubsetAvoiderLoses` for `ℱ` at `A ∪ A'`. -/
lemma subsetAvoiderLoses_inducedSubsetFamily_iff {X : Type*} [DecidableEq X]
    {B A E A' : Finset X} (hA' : A' ⊆ B \ (A ∪ E)) (ℱ : Finset (Finset X × ℕ)) :
    SubsetAvoiderLoses (inducedSubsetFamily B A E ℱ) A' ↔
      SubsetAvoiderLoses ℱ (A ∪ A') := by
  rw [← subsetAvoiderLoses_inducedSubsetFamilyRaw_iff hA']
  simp only [subsetAvoiderLoses_iff, inducedSubsetFamily, Finset.mem_filter]
  exact ⟨fun ⟨q, ⟨hq, _⟩, hCard⟩ ↦ ⟨q, hq, hCard⟩,
    fun ⟨q, hq, hCard⟩ ↦ ⟨q, ⟨hq, hCard.trans (Finset.card_le_card Finset.inter_subset_right)⟩,
      hCard⟩⟩

private lemma sdiff_sdiff_union {X : Type*} [DecidableEq X] (B₀ A₀ E₀ A' E' : Finset X) :
    (B₀ \ (A₀ ∪ E₀)) \ (A' ∪ E') = B₀ \ ((A₀ ∪ A') ∪ (E₀ ∪ E')) := by
  ext x; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto

private lemma avoiderWinsFrom_sdiff_mp {X : Type*} [DecidableEq X]
    {B₀ A₀ E₀ : Finset X} {Loses₀ Loses : Finset X → Prop}
    (hLoses : ∀ A' ⊆ B₀ \ (A₀ ∪ E₀), Loses A' ↔ Loses₀ (A₀ ∪ A'))
    {turn : Bool} {A'' E'' : Finset X} (h : AvoiderWinsFrom B₀ Loses₀ turn A'' E'') :
    ∀ A' E', A' ⊆ B₀ \ (A₀ ∪ E₀) → A'' = A₀ ∪ A' → E'' = E₀ ∪ E' →
      AvoiderWinsFrom (B₀ \ (A₀ ∪ E₀)) Loses turn A' E' := by
  induction h with
  | terminal hEmpty hSafe =>
    rintro A' E' hA' rfl rfl
    rw [← sdiff_sdiff_union] at hEmpty
    exact AvoiderWinsFrom.terminal hEmpty (by rwa [hLoses _ hA'])
  | avoiderStep m hm _ ih =>
    rintro A' E' hA' rfl rfl
    rw [← sdiff_sdiff_union] at hm
    have hSub : insert m A' ⊆ B₀ \ (A₀ ∪ E₀) :=
      Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hm).1, hA'⟩
    exact AvoiderWinsFrom.avoiderStep m hm
      (ih (insert m A') E' hSub (Finset.union_insert m A₀ A').symm rfl)
  | enforcerStep hne _ ih =>
    rintro A' E' hA' rfl rfl
    refine AvoiderWinsFrom.enforcerStep (by rwa [sdiff_sdiff_union]) fun e he ↦ ?_
    have he' : e ∈ B₀ \ ((A₀ ∪ A') ∪ (E₀ ∪ E')) := by rwa [← sdiff_sdiff_union]
    exact ih e he' A' (insert e E') hA' rfl (Finset.union_insert e E₀ E').symm

private lemma avoiderWinsFrom_sdiff_mpr {X : Type*} [DecidableEq X]
    {B₀ A₀ E₀ : Finset X} {Loses₀ Loses : Finset X → Prop}
    (hLoses : ∀ A' ⊆ B₀ \ (A₀ ∪ E₀), Loses A' ↔ Loses₀ (A₀ ∪ A'))
    {turn : Bool} {A' E' : Finset X}
    (h : AvoiderWinsFrom (B₀ \ (A₀ ∪ E₀)) Loses turn A' E') :
    A' ⊆ B₀ \ (A₀ ∪ E₀) → AvoiderWinsFrom B₀ Loses₀ turn (A₀ ∪ A') (E₀ ∪ E') := by
  induction h with
  | terminal hEmpty hSafe =>
    intro hA'
    rw [sdiff_sdiff_union] at hEmpty
    exact AvoiderWinsFrom.terminal hEmpty (by rwa [← hLoses _ hA'])
  | avoiderStep m hm _ ih =>
    intro hA'
    have hmB : m ∈ B₀ \ (A₀ ∪ E₀) := (Finset.mem_sdiff.mp hm).1
    rw [sdiff_sdiff_union] at hm
    have ih' := ih (Finset.insert_subset_iff.mpr ⟨hmB, hA'⟩)
    rw [Finset.union_insert] at ih'
    exact AvoiderWinsFrom.avoiderStep m hm ih'
  | enforcerStep hne _ ih =>
    intro hA'
    refine AvoiderWinsFrom.enforcerStep (by rwa [← sdiff_sdiff_union]) fun e he ↦ ?_
    rw [← sdiff_sdiff_union] at he
    have ih' := ih e he hA'
    rwa [Finset.union_insert] at ih'

/-- **Observation 3 (Induced Subset Avoider–Enforcer Subgame)**: Avoider wins the Subset
Avoider–Enforcer game on `(B, ℱ)` from `(turn, A, E)` if and only if Avoider wins the induced
Subset Avoider–Enforcer game on `(B \ (A ∪ E), inducedSubsetFamily B A E ℱ)` from
`(turn, ∅, ∅)`. -/
theorem avoiderWinsFrom_iff_inducedSubsetFamily {X : Type*} [DecidableEq X]
    (B A E : Finset X) (ℱ : Finset (Finset X × ℕ)) (turn : Bool) :
    AvoiderWinsFrom B (SubsetAvoiderLoses ℱ) turn A E ↔
      AvoiderWinsFrom (B \ (A ∪ E)) (SubsetAvoiderLoses (inducedSubsetFamily B A E ℱ))
        turn ∅ ∅ := by
  have hLoses : ∀ A' ⊆ B \ (A ∪ E),
      SubsetAvoiderLoses (inducedSubsetFamily B A E ℱ) A' ↔ SubsetAvoiderLoses ℱ (A ∪ A') :=
    fun _ hA' ↦ subsetAvoiderLoses_inducedSubsetFamily_iff hA' ℱ
  refine ⟨fun h ↦ avoiderWinsFrom_sdiff_mp hLoses h ∅ ∅ (Finset.empty_subset _)
      (Finset.union_empty A).symm (Finset.union_empty E).symm,
    fun h ↦ by simpa using avoiderWinsFrom_sdiff_mpr hLoses h (Finset.empty_subset _)⟩

end InducedSubset

/-! ### Non-Vacuity Witnesses on `Fin 2` -/

section Witnesses

/-- Positive non-vacuity witness for `Combinatorics.AvoiderWins` on `Fin 2`. -/
lemma exists_avoiderWins_fin_two :
    ∃ ℱ : Set (Finset (Fin 2)), AvoiderWins Finset.univ (StrictAvoiderLoses ℱ) true := by
  refine ⟨{(Finset.univ : Finset (Fin 2))}, AvoiderWinsFrom.avoiderStep 0 (by simp)
    (AvoiderWinsFrom.enforcerStep ⟨1, by simp⟩ fun e he ↦ ?_)⟩
  rcases Fin.exists_fin_two.mp ⟨e, rfl⟩ with rfl | rfl
  · exact absurd (Finset.mem_union_left _ (Finset.mem_singleton_self 0)) (Finset.mem_sdiff.mp he).2
  · refine AvoiderWinsFrom.terminal (by decide) ?_
    rintro ⟨f, hf, hSub⟩
    rw [Set.mem_singleton_iff] at hf; subst hf
    exact absurd (hSub (Finset.mem_univ 1)) (by decide)

/-- Negative separation witness for `Combinatorics.AvoiderWins` on `Fin 2`. -/
lemma exists_not_avoiderWins_fin_two :
    ∃ ℱ : Set (Finset (Fin 2)), ¬ AvoiderWins Finset.univ (StrictAvoiderLoses ℱ) true := by
  refine ⟨{({(0 : Fin 2)} : Finset (Fin 2)), ({(1 : Fin 2)} : Finset (Fin 2))}, ?_⟩
  rw [avoiderWins_def, avoiderWinsFrom_true_iff ⟨0, by simp⟩]
  rintro ⟨m, _, hmNext⟩
  rcases Fin.exists_fin_two.mp ⟨m, rfl⟩ with rfl | rfl
  · have hStep := (avoiderWinsFrom_false_iff ⟨1, by simp⟩).mp hmNext 1 (by simp)
    rw [avoiderWinsFrom_terminal_iff (by decide)] at hStep
    exact hStep ⟨{0}, Set.mem_insert _ _, Finset.Subset.rfl⟩
  · have hStep := (avoiderWinsFrom_false_iff ⟨0, by simp⟩).mp hmNext 0 (by simp)
    rw [avoiderWinsFrom_terminal_iff (by decide)] at hStep
    exact hStep ⟨{1}, Set.mem_insert_of_mem _ (Set.mem_singleton _), Finset.Subset.rfl⟩

end Witnesses

end Combinatorics
