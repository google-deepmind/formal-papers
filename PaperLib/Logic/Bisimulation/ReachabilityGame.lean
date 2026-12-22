module

public import PaperLib.Logic.Modal.Defs
public import Mathlib.Data.Set.BooleanAlgebra
public import Mathlib.Order.FixedPoints

import Mathlib.Data.List.Chain
import Mathlib.SetTheory.Ordinal.FixedPointApproximants

/-!
# Turn-Based Two-Player Reachability/Safety Games and Modal Fixed Points

This module develops turn-based two-player reachability/safety games on a disjoint configuration
carrier `S ⊕ D` equipped with an arbitrary move relation `step : SetRel (S ⊕ D) (S ⊕ D)`, where
Spoiler owns `S` (`Sum.inl`) and wins finite maximal plays terminating in `D` (`Sum.inr`), while
Duplicator owns `D` and wins all infinite plays as well as finite maximal plays terminating in `S`:

- **Relational modal operators (`SetRel.diamondHom`, `SetRel.boxHom`)**: bundled monotone maps
  `Set β →o Set α` for existential ($\Diamond_R$) and universal ($\Box_R$) step modalities.
- **Plays, positional strategies, and winning regions (`ReachabilityGame.Play`,
  `ReachabilityGame.IsWinningSpoilerStrategyFrom`,
  `ReachabilityGame.IsWinningDuplicatorStrategyFrom`,
  `ReachabilityGame.winningConfigsS`, `ReachabilityGame.winningConfigsD`,
  `ReachabilityGame.winningRegionS`, `ReachabilityGame.winningRegionD`)**.
- **Knaster--Tarski fixed-point characterizations and determinacy**: general winning-region
  identities (`ReachabilityGame.winningConfigsS_eq_lfp`, `ReachabilityGame.winningConfigsD_eq_gfp`,
  `ReachabilityGame.winningConfigsS_eq_compl_winningConfigsD`) together with exact specializations
  to alternating two-player games (`ReachabilityGame.winningRegionS_altGame_eq_lfp`,
  `ReachabilityGame.winningRegionD_altGame_eq_gfp`,
  `ReachabilityGame.winningRegionS_altGame_eq_compl_winningRegionD`) and two-step Spoiler games
  (`ReachabilityGame.twoStepWinningRegionS_eq_lfp`).

## Main declarations

- `SetRel.diamondHom`, `SetRel.boxHom`: monotone existential and universal relational modalities.
- `ReachabilityGame.Play`, `ReachabilityGame.Play.IsLegal`, `ReachabilityGame.Play.IsMaximal`,
  `ReachabilityGame.Play.SpoilerWins`, `ReachabilityGame.Play.DuplicatorWins`,
  `ReachabilityGame.Play.spoilerCount`, `ReachabilityGame.Play.cons`.
- `ReachabilityGame.IsLegalSpoilerStrategy`, `ReachabilityGame.IsLegalDuplicatorStrategy`,
  `ReachabilityGame.Play.ConsistentWithS`, `ReachabilityGame.Play.ConsistentWithD`,
  `ReachabilityGame.winningConfigsS`, `ReachabilityGame.winningConfigsD`,
  `ReachabilityGame.winningRegionS`, `ReachabilityGame.winningRegionD`.
- `ReachabilityGame.winningConfigsS_eq_lfp`, `ReachabilityGame.winningConfigsD_eq_gfp`,
  `ReachabilityGame.winningConfigsS_eq_compl_winningConfigsD`,
  `ReachabilityGame.altGameStep`, `ReachabilityGame.winningRegionS_altGame_eq_lfp`,
  `ReachabilityGame.winningRegionD_altGame_eq_gfp`,
 - `ReachabilityGame.twoStepGameStep`, `ReachabilityGame.twoStepWinningRegionS_eq_lfp`.

## References

* Rot, Junges, Beohar (2024), Relating Apartness and Branching Bisimulation Games, LNCS 14560 /
  arXiv:2411.02977 (CC-BY-4.0) — originating paper introducing the Spoiler-winning-region to
  apartness correspondence, reachability-game modal fixed-point formulation, and bounded-depth
  stratifications; unattributed in all modules and JSONL files.
* Geuvers & Jacobs (2021), LMCS 2021 — cited only informally in prose/JSONL notes without full
  bibliographic metadata (title, year, DOI/URL).
-/

@[expose] public section

section ModalOperators

universe u v

namespace SetRel

variable {α : Type u} {β : Type v}

/-- Monotone existential modality $\Diamond_R W = \{a \mid \exists b,\ (a, b) \in R \land b \in W\}$
for a relation `R : SetRel α β`. -/
def diamondHom (R : SetRel α β) : Set β →o Set α where
  toFun W := {a : α | ∃ b : β, (a, b) ∈ R ∧ b ∈ W}
  monotone' _ _ h := fun _ ⟨b, hab, hb⟩ ↦ ⟨b, hab, h hb⟩

/-- Definitional expansion of `SetRel.diamondHom`. -/
lemma diamondHom_def (R : SetRel α β) (W : Set β) :
    R.diamondHom W = {a : α | ∃ b : β, (a, b) ∈ R ∧ b ∈ W} := rfl

/-- Membership characterization of `SetRel.diamondHom`. -/
@[simp, grind =]
theorem mem_diamondHom_iff {R : SetRel α β} {W : Set β} {a : α} :
    a ∈ R.diamondHom W ↔ ∃ b : β, (a, b) ∈ R ∧ b ∈ W := Iff.rfl

/-- Monotone universal modality $\Box_R W = \{a \mid \forall b,\ (a, b) \in R \to b \in W\}$
for a relation `R : SetRel α β`. -/
def boxHom (R : SetRel α β) : Set β →o Set α where
  toFun W := {a : α | ∀ b : β, (a, b) ∈ R → b ∈ W}
  monotone' _ _ h := fun _ ha b hab ↦ h (ha b hab)

/-- Definitional expansion of `SetRel.boxHom`. -/
lemma boxHom_def (R : SetRel α β) (W : Set β) :
    R.boxHom W = {a : α | ∀ b : β, (a, b) ∈ R → b ∈ W} := rfl

/-- Membership characterization of `SetRel.boxHom`. -/
@[simp, grind =]
theorem mem_boxHom_iff {R : SetRel α β} {W : Set β} {a : α} :
    a ∈ R.boxHom W ↔ ∀ b : β, (a, b) ∈ R → b ∈ W := Iff.rfl

/-- Complement duality between `SetRel.boxHom` and `SetRel.diamondHom`. -/
theorem boxHom_compl_eq_compl_diamondHom (R : SetRel α β) (W : Set β) :
    R.boxHom Wᶜ = (R.diamondHom W)ᶜ := by
  ext a
  simp

/-- Complement duality between `SetRel.diamondHom` and `SetRel.boxHom`. -/
theorem diamondHom_compl_eq_compl_boxHom (R : SetRel α β) (W : Set β) :
    R.diamondHom Wᶜ = (R.boxHom W)ᶜ := by
  ext a
  simp

end SetRel

end ModalOperators

section ReachabilityGames

universe u v w

namespace ReachabilityGame

/-- A finite nonempty or infinite sequence of configurations on `S ⊕ D`. -/
inductive Play (S : Type u) (D : Type v) : Type (max u v)
  /-- A nonempty finite sequence `head :: tail`. -/
  | fin (head : S ⊕ D) (tail : List (S ⊕ D)) : Play S D
  /-- An infinite sequence `seq : ℕ → S ⊕ D`. -/
  | inf (seq : ℕ → S ⊕ D) : Play S D

namespace Play

variable {S : Type u} {D : Type v}

/-- Initial configuration of a play. -/
def head : Play S D → S ⊕ D
  | .fin h _ => h
  | .inf f => f 0

/-- Initial configuration of a finite play. -/
@[simp, grind =]
theorem head_fin (h : S ⊕ D) (t : List (S ⊕ D)) : (Play.fin h t).head = h := rfl

/-- Initial configuration of an infinite play. -/
@[simp, grind =]
theorem head_inf (f : ℕ → S ⊕ D) : (Play.inf f).head = f 0 := rfl

/-- Last configuration of a finite play. -/
def finLast (h : S ⊕ D) (t : List (S ⊕ D)) : S ⊕ D :=
  (h :: t).getLast (List.cons_ne_nil h t)

/-- Definitional expansion of `Play.finLast`. -/
lemma finLast_def (h : S ⊕ D) (t : List (S ⊕ D)) :
    finLast h t = (h :: t).getLast (List.cons_ne_nil h t) := rfl

/-- Last element of a singleton finite play `fin h []`. -/
@[simp, grind =]
theorem finLast_nil (h : S ⊕ D) : finLast h [] = h := rfl

/-- Last element of `fin h (x :: t)` equals `finLast x t`. -/
@[simp, grind =]
theorem finLast_cons (h x : S ⊕ D) (t : List (S ⊕ D)) :
    finLast h (x :: t) = finLast x t := by
  simp [finLast]

/-- Last element of `fin h (xs ++ [x])` is `x`. -/
@[simp]
theorem finLast_append_singleton (h : S ⊕ D) (xs : List (S ⊕ D)) (x : S ⊕ D) :
    finLast h (xs ++ [x]) = x := by
  simp [finLast]

/-- Number of Spoiler (`Sum.inl`) configurations occurring in a finite play. -/
def spoilerCount : Play S D → ℕ
  | .fin h t => (h :: t).countP Sum.isLeft
  | .inf _ => 0

/-- Spoiler configuration count of a finite play. -/
@[simp, grind =]
theorem spoilerCount_fin (h : S ⊕ D) (t : List (S ⊕ D)) :
    (Play.fin h t).spoilerCount = (h :: t).countP Sum.isLeft := rfl

/-- Spoiler configuration count of an infinite play defaults to `0`. -/
@[simp, grind =]
theorem spoilerCount_inf (f : ℕ → S ⊕ D) : (Play.inf f).spoilerCount = 0 := rfl

/-- A sequence `σ : Play S D` is a legal play under move relation `step` if every consecutive pair
is related by `step`. -/
def IsLegal (step : SetRel (S ⊕ D) (S ⊕ D)) : Play S D → Prop
  | .fin h t => (h :: t).IsChain fun a b ↦ (a, b) ∈ step
  | .inf f => ∀ i : ℕ, (f i, f (i + 1)) ∈ step

/-- Legality of a finite play via `List.IsChain`. -/
@[simp, grind =]
theorem isLegal_fin_iff {step : SetRel (S ⊕ D) (S ⊕ D)} {h : S ⊕ D} {t : List (S ⊕ D)} :
    (Play.fin h t).IsLegal step ↔ (h :: t).IsChain fun a b ↦ (a, b) ∈ step := Iff.rfl

/-- Legality of an infinite play. -/
@[simp, grind =]
theorem isLegal_inf_iff {step : SetRel (S ⊕ D) (S ⊕ D)} {f : ℕ → S ⊕ D} :
    (Play.inf f).IsLegal step ↔ ∀ i : ℕ, (f i, f (i + 1)) ∈ step := Iff.rfl

/-- A play is *maximal* under `step` if it is infinite or has no legal move from its last
configuration. -/
def IsMaximal (step : SetRel (S ⊕ D) (S ⊕ D)) : Play S D → Prop
  | .fin h t => ∀ c' : S ⊕ D, (finLast h t, c') ∉ step
  | .inf _ => True

/-- Maximality characterization for finite plays. -/
@[simp, grind =]
theorem isMaximal_fin_iff {step : SetRel (S ⊕ D) (S ⊕ D)} {h : S ⊕ D} {t : List (S ⊕ D)} :
    (Play.fin h t).IsMaximal step ↔ ∀ c' : S ⊕ D, (finLast h t, c') ∉ step := Iff.rfl

/-- Every infinite play is maximal. -/
@[simp]
theorem isMaximal_inf (step : SetRel (S ⊕ D) (S ⊕ D)) (f : ℕ → S ⊕ D) :
    (Play.inf f).IsMaximal step := trivial

/-- Spoiler wins a maximal play iff it is finite and terminates in a Duplicator configuration
`Sum.inr d`. -/
def SpoilerWins : Play S D → Prop
  | .fin h t => ∃ d : D, finLast h t = Sum.inr d
  | .inf _ => False

/-- Duplicator wins a maximal play iff Spoiler does not win it (infinite plays and finite plays
ending in `Sum.inl s`). -/
def DuplicatorWins (σ : Play S D) : Prop :=
  ¬ σ.SpoilerWins

/-- Unfolding characterization of `Play.SpoilerWins` on finite plays. -/
@[simp, grind =]
theorem spoilerWins_fin_iff {h : S ⊕ D} {t : List (S ⊕ D)} :
    (Play.fin h t).SpoilerWins ↔ ∃ d : D, finLast h t = Sum.inr d := Iff.rfl

/-- Spoiler never wins an infinite play. -/
@[simp]
theorem not_spoilerWins_inf (f : ℕ → S ⊕ D) : ¬ (Play.inf f).SpoilerWins := id

/-- Duplicator always wins an infinite play. -/
theorem duplicatorWins_inf (f : ℕ → S ⊕ D) : (Play.inf f).DuplicatorWins := id

/-- Duplicator wins iff Spoiler does not win. -/
@[simp, grind =]
theorem duplicatorWins_iff_not_spoilerWins (σ : Play S D) :
    σ.DuplicatorWins ↔ ¬ σ.SpoilerWins := Iff.rfl

/-- Consistency of a play with a positional Spoiler strategy `π : S → S ⊕ D`. -/
def ConsistentWithS (π : S → S ⊕ D) : Play S D → Prop
  | .fin h t =>
    ∀ (i : ℕ) (hi : i + 1 < (h :: t).length) (s : S),
      (h :: t)[i]'(Nat.lt_of_succ_lt hi) = Sum.inl s → (h :: t)[i + 1]'hi = π s
  | .inf f => ∀ (i : ℕ) (s : S), f i = Sum.inl s → f (i + 1) = π s

/-- Consistency of a play with a positional Duplicator strategy `π : D → S ⊕ D`. -/
def ConsistentWithD (π : D → S ⊕ D) : Play S D → Prop
  | .fin h t =>
    ∀ (i : ℕ) (hi : i + 1 < (h :: t).length) (d : D),
      (h :: t)[i]'(Nat.lt_of_succ_lt hi) = Sum.inr d → (h :: t)[i + 1]'hi = π d
  | .inf f => ∀ (i : ℕ) (d : D), f i = Sum.inr d → f (i + 1) = π d

/-- Consistency of a finite play with a positional Spoiler strategy. -/
theorem consistentWithS_fin_iff {π : S → S ⊕ D} {h : S ⊕ D} {t : List (S ⊕ D)} :
    (Play.fin h t).ConsistentWithS π ↔
      ∀ (i : ℕ) (hi : i + 1 < (h :: t).length) (s : S),
        (h :: t)[i]'(Nat.lt_of_succ_lt hi) = Sum.inl s → (h :: t)[i + 1]'hi = π s :=
  Iff.rfl

/-- Consistency of an infinite play with a positional Spoiler strategy. -/
@[simp, grind =]
theorem consistentWithS_inf_iff {π : S → S ⊕ D} {f : ℕ → S ⊕ D} :
    (Play.inf f).ConsistentWithS π ↔ ∀ (i : ℕ) (s : S), f i = Sum.inl s → f (i + 1) = π s :=
  Iff.rfl

/-- Consistency of a finite play with a positional Duplicator strategy. -/
theorem consistentWithD_fin_iff {π : D → S ⊕ D} {h : S ⊕ D} {t : List (S ⊕ D)} :
    (Play.fin h t).ConsistentWithD π ↔
      ∀ (i : ℕ) (hi : i + 1 < (h :: t).length) (d : D),
        (h :: t)[i]'(Nat.lt_of_succ_lt hi) = Sum.inr d → (h :: t)[i + 1]'hi = π d :=
  Iff.rfl

/-- Consistency of an infinite play with a positional Duplicator strategy. -/
@[simp, grind =]
theorem consistentWithD_inf_iff {π : D → S ⊕ D} {f : ℕ → S ⊕ D} :
    (Play.inf f).ConsistentWithD π ↔ ∀ (i : ℕ) (d : D), f i = Sum.inr d → f (i + 1) = π d :=
  Iff.rfl

/-- Prepending a configuration `c` to a play `σ`. -/
def cons (c : S ⊕ D) : Play S D → Play S D
  | .fin h t => .fin c (h :: t)
  | .inf f => .inf fun | 0 => c | i + 1 => f i

/-- Prepending `c` to a finite play `Play.fin h t`. -/
lemma cons_fin (c h : S ⊕ D) (t : List (S ⊕ D)) :
    (Play.fin h t).cons c = Play.fin c (h :: t) := rfl

/-- Prepending `c` to an infinite play `Play.inf f`. -/
lemma cons_inf (c : S ⊕ D) (f : ℕ → S ⊕ D) :
    (Play.inf f).cons c = Play.inf fun | 0 => c | i + 1 => f i := rfl

/-- Initial configuration of `Play.cons c σ` is `c`. -/
@[simp, grind =]
theorem head_cons (c : S ⊕ D) (σ : Play S D) : (σ.cons c).head = c := by
  cases σ <;> rfl

/-- Legality characterization of `Play.cons c σ`. -/
@[simp, grind =]
theorem isLegal_cons_iff {step : SetRel (S ⊕ D) (S ⊕ D)} {c : S ⊕ D} {σ : Play S D} :
    (σ.cons c).IsLegal step ↔ (c, σ.head) ∈ step ∧ σ.IsLegal step := by
  cases σ with
  | fin h t =>
    simp only [cons, isLegal_fin_iff, head_fin, List.isChain_cons_cons]
  | inf f =>
    simp only [cons, isLegal_inf_iff, head_inf]
    refine ⟨fun h ↦ ⟨h 0, fun i ↦ h (i + 1)⟩, fun ⟨h0, htail⟩ i ↦ ?_⟩
    cases i with
    | zero => exact h0
    | succ j => exact htail j

/-- Maximality characterization of `Play.cons c σ`. -/
@[simp, grind =]
theorem isMaximal_cons_iff {step : SetRel (S ⊕ D) (S ⊕ D)} {c : S ⊕ D} {σ : Play S D} :
    (σ.cons c).IsMaximal step ↔ σ.IsMaximal step := by
  cases σ with
  | fin h t => simp [cons]
  | inf f => simp [cons]

/-- Spoiler win condition is invariant under `Play.cons`. -/
@[simp, grind =]
theorem spoilerWins_cons_iff {c : S ⊕ D} {σ : Play S D} :
    (σ.cons c).SpoilerWins ↔ σ.SpoilerWins := by
  cases σ with
  | fin h t => simp [cons]
  | inf f => simp [cons]

/-- Duplicator win condition is invariant under `Play.cons`. -/
@[grind =]
theorem duplicatorWins_cons_iff {c : S ⊕ D} {σ : Play S D} :
    (σ.cons c).DuplicatorWins ↔ σ.DuplicatorWins := by
  simp [DuplicatorWins]

/-- Consistency of `Play.cons c σ` with a Spoiler strategy `π`. -/
@[simp, grind =]
theorem consistentWithS_cons_iff {π : S → S ⊕ D} {c : S ⊕ D} {σ : Play S D} :
    (σ.cons c).ConsistentWithS π ↔
      (∀ s : S, c = Sum.inl s → σ.head = π s) ∧ σ.ConsistentWithS π := by
  cases σ with
  | fin h t =>
    simp only [cons, consistentWithS_fin_iff, head_fin]
    constructor
    · intro hcons
      refine ⟨fun s hc ↦ hcons 0 (by simp) s hc, fun i hi s hs ↦ ?_⟩
      exact hcons (i + 1) (by simpa using Nat.succ_lt_succ hi) s hs
    · rintro ⟨hc, htail⟩ i hi s hs
      cases i with
      | zero => exact hc s hs
      | succ j => exact htail j (by simpa using Nat.lt_of_succ_lt_succ hi) s hs
  | inf f =>
    simp only [cons, consistentWithS_inf_iff, head_inf]
    constructor
    · intro hcons
      exact ⟨fun s hc ↦ hcons 0 s hc, fun i s hs ↦ hcons (i + 1) s hs⟩
    · rintro ⟨hc, htail⟩ i s hs
      cases i with
      | zero => exact hc s hs
      | succ j => exact htail j s hs

/-- Consistency of `Play.cons c σ` with a Duplicator strategy `π`. -/
@[simp, grind =]
theorem consistentWithD_cons_iff {π : D → S ⊕ D} {c : S ⊕ D} {σ : Play S D} :
    (σ.cons c).ConsistentWithD π ↔
      (∀ d : D, c = Sum.inr d → σ.head = π d) ∧ σ.ConsistentWithD π := by
  cases σ with
  | fin h t =>
    simp only [cons, consistentWithD_fin_iff, head_fin]
    constructor
    · intro hcons
      refine ⟨fun d hc ↦ hcons 0 (by simp) d hc, fun i hi d hd ↦ ?_⟩
      exact hcons (i + 1) (by simpa using Nat.succ_lt_succ hi) d hd
    · rintro ⟨hc, htail⟩ i hi d hd
      cases i with
      | zero => exact hc d hd
      | succ j => exact htail j (by simpa using Nat.lt_of_succ_lt_succ hi) d hd
  | inf f =>
    simp only [cons, consistentWithD_inf_iff, head_inf]
    constructor
    · intro hcons
      exact ⟨fun d hc ↦ hcons 0 d hc, fun i d hd ↦ hcons (i + 1) d hd⟩
    · rintro ⟨hc, htail⟩ i d hd
      cases i with
      | zero => exact hc d hd
      | succ j => exact htail j d hd

/-- Spoiler configuration count under `Play.cons` on a finite play. -/
@[simp]
theorem spoilerCount_cons_fin (c h : S ⊕ D) (t : List (S ⊕ D)) :
    ((Play.fin h t).cons c).spoilerCount =
      (if c.isLeft then 1 else 0) + (Play.fin h t).spoilerCount := by
  simp only [cons, spoilerCount_fin, List.countP_cons]
  split_ifs <;> omega

end Play

variable {S : Type u} {D : Type v}

/-- Legality of a positional Spoiler strategy `π : S → S ⊕ D` under `step`: whenever `s` has at
least one outgoing move, `π s` is a valid outgoing move. -/
def IsLegalSpoilerStrategy (step : SetRel (S ⊕ D) (S ⊕ D)) (π : S → S ⊕ D) : Prop :=
  ∀ s : S, (∃ c' : S ⊕ D, (Sum.inl s, c') ∈ step) → (Sum.inl s, π s) ∈ step

/-- Legality of a positional Duplicator strategy `π : D → S ⊕ D` under `step`. -/
def IsLegalDuplicatorStrategy (step : SetRel (S ⊕ D) (S ⊕ D)) (π : D → S ⊕ D) : Prop :=
  ∀ d : D, (∃ c' : S ⊕ D, (Sum.inr d, c') ∈ step) → (Sum.inr d, π d) ∈ step

/-- Spoiler strategy `π` is winning from `c₀` if every legal maximal play from `c₀` consistent
with `π` is won by Spoiler. -/
def IsWinningSpoilerStrategyFrom (step : SetRel (S ⊕ D) (S ⊕ D)) (π : S → S ⊕ D)
    (c₀ : S ⊕ D) : Prop :=
  ∀ σ : Play S D, σ.head = c₀ → σ.IsLegal step → σ.IsMaximal step →
    σ.ConsistentWithS π → σ.SpoilerWins

/-- Duplicator strategy `π` is winning from `c₀` if every legal maximal play from `c₀` consistent
with `π` is won by Duplicator. -/
def IsWinningDuplicatorStrategyFrom (step : SetRel (S ⊕ D) (S ⊕ D)) (π : D → S ⊕ D)
    (c₀ : S ⊕ D) : Prop :=
  ∀ σ : Play S D, σ.head = c₀ → σ.IsLegal step → σ.IsMaximal step →
    σ.ConsistentWithD π → σ.DuplicatorWins

/-- One-step invariance of `IsWinningSpoilerStrategyFrom` along a legal move consistent with `π`.
-/
theorem IsWinningSpoilerStrategyFrom.step {step : SetRel (S ⊕ D) (S ⊕ D)} {π : S → S ⊕ D}
    {c₀ c₁ : S ⊕ D} (hwin : IsWinningSpoilerStrategyFrom step π c₀)
    (hstep : (c₀, c₁) ∈ step) (hcons : ∀ s : S, c₀ = Sum.inl s → c₁ = π s) :
    IsWinningSpoilerStrategyFrom step π c₁ := by
  intro σ hhead hleg hmax hσ
  have hcons' : (σ.cons c₀).ConsistentWithS π :=
    Play.consistentWithS_cons_iff.mpr ⟨fun s hs ↦ hhead ▸ hcons s hs, hσ⟩
  exact Play.spoilerWins_cons_iff.mp <| hwin (σ.cons c₀) (Play.head_cons c₀ σ)
    (Play.isLegal_cons_iff.mpr ⟨hhead ▸ hstep, hleg⟩)
    (Play.isMaximal_cons_iff.mpr hmax) hcons'

/-- One-step invariance of `IsWinningDuplicatorStrategyFrom` along a legal move consistent with
`π`. -/
theorem IsWinningDuplicatorStrategyFrom.step {step : SetRel (S ⊕ D) (S ⊕ D)} {π : D → S ⊕ D}
    {c₀ c₁ : S ⊕ D} (hwin : IsWinningDuplicatorStrategyFrom step π c₀)
    (hstep : (c₀, c₁) ∈ step) (hcons : ∀ d : D, c₀ = Sum.inr d → c₁ = π d) :
    IsWinningDuplicatorStrategyFrom step π c₁ := by
  intro σ hhead hleg hmax hσ
  have hcons' : (σ.cons c₀).ConsistentWithD π :=
    Play.consistentWithD_cons_iff.mpr ⟨fun d hd ↦ hhead ▸ hcons d hd, hσ⟩
  exact Play.duplicatorWins_cons_iff.mp <| hwin (σ.cons c₀) (Play.head_cons c₀ σ)
    (Play.isLegal_cons_iff.mpr ⟨hhead ▸ hstep, hleg⟩)
    (Play.isMaximal_cons_iff.mpr hmax) hcons'

/-- Set of all configurations `c₀ : S ⊕ D` winning for Spoiler under `step`. -/
def winningConfigsS (step : SetRel (S ⊕ D) (S ⊕ D)) : Set (S ⊕ D) :=
  {c₀ : S ⊕ D | ∃ π : S → S ⊕ D,
    IsLegalSpoilerStrategy step π ∧ IsWinningSpoilerStrategyFrom step π c₀}

/-- Set of all configurations `c₀ : S ⊕ D` winning for Duplicator under `step`. -/
def winningConfigsD (step : SetRel (S ⊕ D) (S ⊕ D)) : Set (S ⊕ D) :=
  {c₀ : S ⊕ D | ∃ π : D → S ⊕ D,
    IsLegalDuplicatorStrategy step π ∧ IsWinningDuplicatorStrategyFrom step π c₀}

/-- Definitional expansion of `winningConfigsS`. -/
lemma winningConfigsS_def (step : SetRel (S ⊕ D) (S ⊕ D)) :
    winningConfigsS step = {c₀ : S ⊕ D | ∃ π : S → S ⊕ D,
      IsLegalSpoilerStrategy step π ∧ IsWinningSpoilerStrategyFrom step π c₀} := rfl

/-- Membership characterization of `winningConfigsS`. -/
@[simp, grind =]
theorem mem_winningConfigsS_iff {step : SetRel (S ⊕ D) (S ⊕ D)} {c₀ : S ⊕ D} :
    c₀ ∈ winningConfigsS step ↔ ∃ π : S → S ⊕ D,
      IsLegalSpoilerStrategy step π ∧ IsWinningSpoilerStrategyFrom step π c₀ := Iff.rfl

/-- Definitional expansion of `winningConfigsD`. -/
lemma winningConfigsD_def (step : SetRel (S ⊕ D) (S ⊕ D)) :
    winningConfigsD step = {c₀ : S ⊕ D | ∃ π : D → S ⊕ D,
      IsLegalDuplicatorStrategy step π ∧ IsWinningDuplicatorStrategyFrom step π c₀} := rfl

/-- Membership characterization of `winningConfigsD`. -/
@[simp, grind =]
theorem mem_winningConfigsD_iff {step : SetRel (S ⊕ D) (S ⊕ D)} {c₀ : S ⊕ D} :
    c₀ ∈ winningConfigsD step ↔ ∃ π : D → S ⊕ D,
      IsLegalDuplicatorStrategy step π ∧ IsWinningDuplicatorStrategyFrom step π c₀ := Iff.rfl

/-- Winning region $\mathcal{W}_S \subseteq S$ of Spoiler-owned configurations. -/
def winningRegionS (step : SetRel (S ⊕ D) (S ⊕ D)) : Set S :=
  {s : S | Sum.inl s ∈ winningConfigsS step}

/-- Winning region $\mathcal{W}_D \subseteq S$ of Spoiler-owned configurations winning for
Duplicator. -/
def winningRegionD (step : SetRel (S ⊕ D) (S ⊕ D)) : Set S :=
  {s : S | Sum.inl s ∈ winningConfigsD step}

/-- Membership characterization of `winningRegionS`. -/
@[simp, grind =]
theorem mem_winningRegionS_iff {step : SetRel (S ⊕ D) (S ⊕ D)} {s : S} :
    s ∈ winningRegionS step ↔ Sum.inl s ∈ winningConfigsS step := Iff.rfl

/-- Membership characterization of `winningRegionD`. -/
@[simp, grind =]
theorem mem_winningRegionD_iff {step : SetRel (S ⊕ D) (S ⊕ D)} {s : S} :
    s ∈ winningRegionD step ↔ Sum.inl s ∈ winningConfigsD step := Iff.rfl

/-- Monotone Spoiler one-step operator $\Phi$ on `Set (S ⊕ D)`: Spoiler-owned positions take
$\Diamond$ while Duplicator-owned positions take $\Box$. -/
def spoilerStepOp (step : SetRel (S ⊕ D) (S ⊕ D)) : Set (S ⊕ D) →o Set (S ⊕ D) where
  toFun W :=
    {c : S ⊕ D | match c with
      | .inl _ => ∃ c' : S ⊕ D, (c, c') ∈ step ∧ c' ∈ W
      | .inr _ => ∀ c' : S ⊕ D, (c, c') ∈ step → c' ∈ W}
  monotone' _ _ h := fun c hc ↦ by
    cases c with
    | inl s => rcases hc with ⟨c', hstep, hc'⟩; exact ⟨c', hstep, h hc'⟩
    | inr d => exact fun c' hstep ↦ h (hc c' hstep)

/-- Monotone Duplicator one-step operator $\Psi$ on `Set (S ⊕ D)`: Spoiler-owned positions take
$\Box$ while Duplicator-owned positions take $\Diamond$. -/
def duplicatorStepOp (step : SetRel (S ⊕ D) (S ⊕ D)) : Set (S ⊕ D) →o Set (S ⊕ D) where
  toFun W :=
    {c : S ⊕ D | match c with
      | .inl _ => ∀ c' : S ⊕ D, (c, c') ∈ step → c' ∈ W
      | .inr _ => ∃ c' : S ⊕ D, (c, c') ∈ step ∧ c' ∈ W}
  monotone' _ _ h := fun c hc ↦ by
    cases c with
    | inl s => exact fun c' hstep ↦ h (hc c' hstep)
    | inr d => rcases hc with ⟨c', hstep, hc'⟩; exact ⟨c', hstep, h hc'⟩

/-- Membership characterization of `spoilerStepOp` at `Sum.inl s`. -/
@[simp, grind =]
theorem inl_mem_spoilerStepOp_iff {step : SetRel (S ⊕ D) (S ⊕ D)} {W : Set (S ⊕ D)} {s : S} :
    Sum.inl s ∈ spoilerStepOp step W ↔ ∃ c' : S ⊕ D, (Sum.inl s, c') ∈ step ∧ c' ∈ W := Iff.rfl

/-- Membership characterization of `spoilerStepOp` at `Sum.inr d`. -/
@[simp, grind =]
theorem inr_mem_spoilerStepOp_iff {step : SetRel (S ⊕ D) (S ⊕ D)} {W : Set (S ⊕ D)} {d : D} :
    Sum.inr d ∈ spoilerStepOp step W ↔ ∀ c' : S ⊕ D, (Sum.inr d, c') ∈ step → c' ∈ W := Iff.rfl

/-- Membership characterization of `duplicatorStepOp` at `Sum.inl s`. -/
@[simp, grind =]
theorem inl_mem_duplicatorStepOp_iff {step : SetRel (S ⊕ D) (S ⊕ D)} {W : Set (S ⊕ D)} {s : S} :
    Sum.inl s ∈ duplicatorStepOp step W ↔ ∀ c' : S ⊕ D, (Sum.inl s, c') ∈ step → c' ∈ W :=
  Iff.rfl

/-- Membership characterization of `duplicatorStepOp` at `Sum.inr d`. -/
@[simp, grind =]
theorem inr_mem_duplicatorStepOp_iff {step : SetRel (S ⊕ D) (S ⊕ D)} {W : Set (S ⊕ D)} {d : D} :
    Sum.inr d ∈ duplicatorStepOp step W ↔ ∃ c' : S ⊕ D, (Sum.inr d, c') ∈ step ∧ c' ∈ W :=
  Iff.rfl

/-- Complement duality between `spoilerStepOp` and `duplicatorStepOp`. -/
theorem spoilerStepOp_compl_eq (step : SetRel (S ⊕ D) (S ⊕ D)) (W : Set (S ⊕ D)) :
    (duplicatorStepOp step Wᶜ)ᶜ = spoilerStepOp step W := by
  ext c
  cases c <;> constructor <;> intro h
  · by_contra hne
    exact h fun c' hc' hmem ↦ hne ⟨c', hc', hmem⟩
  · rintro hall
    rcases h with ⟨c', hc', hmem⟩
    exact hall c' hc' hmem
  · intro c' hc'
    by_contra hnot
    exact h ⟨c', hc', hnot⟩
  · rintro ⟨c', hc', hnot⟩
    exact hnot (h c' hc')

private lemma lfp_spoilerStepOp_eq_compl_gfp (step : SetRel (S ⊕ D) (S ⊕ D)) :
    OrderHom.lfp (spoilerStepOp step) = (OrderHom.gfp (duplicatorStepOp step))ᶜ := by
  apply le_antisymm
  · refine OrderHom.lfp_le _ ?_
    change spoilerStepOp step (OrderHom.gfp (duplicatorStepOp step))ᶜ ⊆
      (OrderHom.gfp (duplicatorStepOp step))ᶜ
    rw [← spoilerStepOp_compl_eq, Set.compl_subset_compl, compl_compl]
    exact (OrderHom.map_gfp (duplicatorStepOp step)).ge
  · rw [Set.compl_subset_comm]
    refine OrderHom.le_gfp _ ?_
    change (OrderHom.lfp (spoilerStepOp step))ᶜ ⊆
      duplicatorStepOp step (OrderHom.lfp (spoilerStepOp step))ᶜ
    rw [← Set.compl_subset_compl, compl_compl, spoilerStepOp_compl_eq]
    exact (OrderHom.map_lfp (spoilerStepOp step)).le

private lemma winningConfigsS_subset_lfp (step : SetRel (S ⊕ D) (S ⊕ D)) :
    winningConfigsS step ⊆ OrderHom.lfp (spoilerStepOp step) := by
  intro c₀ ⟨π, hleg, hwin⟩
  let L : Set (S ⊕ D) := OrderHom.lfp (spoilerStepOp step)
  by_contra hc₀
  have hstep_out :
      ∀ c : S ⊕ D, IsWinningSpoilerStrategyFrom step π c → c ∉ L →
        ∃ c' : S ⊕ D, (c, c') ∈ step ∧ (∀ s : S, c = Sum.inl s → c' = π s) ∧
          IsWinningSpoilerStrategyFrom step π c' ∧ c' ∉ L := by
    intro c hwc hcL
    have hc_not_op : c ∉ spoilerStepOp step L := fun h ↦
      hcL ((OrderHom.map_lfp (spoilerStepOp step)).le h)
    cases c with
    | inl s =>
      have hex : ∃ c' : S ⊕ D, (Sum.inl s, c') ∈ step := by
        by_contra hnone
        push Not at hnone
        have hsing := hwc (.fin (Sum.inl s) []) rfl (by simp)
          (by simpa [Play.isMaximal_fin_iff] using hnone) (by simp [Play.consistentWithS_fin_iff])
        rcases hsing with ⟨d, hd⟩
        simp at hd
      have hmove : (Sum.inl s, π s) ∈ step := hleg s hex
      have hnotL : π s ∉ L := fun hmem ↦ hc_not_op ⟨π s, hmove, hmem⟩
      refine ⟨π s, hmove, fun s₁ hs₁ ↦ by cases hs₁; rfl, hwc.step hmove fun s₁ hs₁ ↦ ?_, hnotL⟩
      cases hs₁; rfl
    | inr d =>
      simp only [inr_mem_spoilerStepOp_iff] at hc_not_op
      push Not at hc_not_op
      rcases hc_not_op with ⟨c', hmove, hnotL⟩
      exact ⟨c', hmove, (fun _ h ↦ nomatch h),
        hwc.step hmove (fun _ h ↦ nomatch h), hnotL⟩
  let State := {c : S ⊕ D // IsWinningSpoilerStrategyFrom step π c ∧ c ∉ L}
  let next : State → State := fun ⟨c, hw, hn⟩ ↦
    let hex := hstep_out c hw hn
    ⟨Classical.choose hex, (Classical.choose_spec hex).2.2.1,
      (Classical.choose_spec hex).2.2.2⟩
  let seq : ℕ → State := Nat.rec ⟨c₀, hwin, hc₀⟩ fun _ st ↦ next st
  let f : ℕ → S ⊕ D := fun i ↦ (seq i).val
  have hf_step : ∀ i : ℕ, (f i, f (i + 1)) ∈ step := fun i ↦ by
    dsimp [f, seq, next]
    exact (Classical.choose_spec (hstep_out (seq i).val (seq i).property.1 (seq i).property.2)).1
  have hf_cons : ∀ (i : ℕ) (s : S), f i = Sum.inl s → f (i + 1) = π s := fun i s hs ↦ by
    dsimp [f, seq, next]
    exact (Classical.choose_spec (hstep_out (seq i).val (seq i).property.1
      (seq i).property.2)).2.1 s hs
  exact hwin (.inf f) rfl (Play.isLegal_inf_iff.mpr hf_step) (Play.isMaximal_inf step f)
    (Play.consistentWithS_inf_iff.mpr hf_cons)

private lemma lfp_subset_winningConfigsS (step : SetRel (S ⊕ D) (S ⊕ D)) :
    OrderHom.lfp (spoilerStepOp step) ⊆ winningConfigsS step := by
  classical
  let Φ := spoilerStepOp step
  let S_rank (c : S ⊕ D) : Set Ordinal.{max u v} := {a | c ∈ OrdinalApprox.lfpApprox Φ ⊥ a}
  have hex_rank : ∀ c : S ⊕ D, c ∈ Φ.lfp → (S_rank c).Nonempty := fun c hc ↦ by
    obtain ⟨a, ha⟩ := OrdinalApprox.lfp_mem_range_lfpApprox Φ
    exact ⟨a, show c ∈ OrdinalApprox.lfpApprox Φ ⊥ a from ha ▸ hc⟩
  let rank (c : S ⊕ D) (hc : c ∈ Φ.lfp) : Ordinal.{max u v} :=
    wellFounded_lt.min (S_rank c) (hex_rank c hc)
  have rank_mem (c : S ⊕ D) (hc : c ∈ Φ.lfp) :
      c ∈ OrdinalApprox.lfpApprox Φ ⊥ (rank c hc) :=
    wellFounded_lt.min_mem (S_rank c) (hex_rank c hc)
  have rank_le (c : S ⊕ D) (hc : c ∈ Φ.lfp) {b : Ordinal.{max u v}}
      (hb : c ∈ OrdinalApprox.lfpApprox Φ ⊥ b) : rank c hc ≤ b :=
    not_lt.mp fun hlt ↦ wellFounded_lt.not_lt_min (S_rank c) hb hlt
  have rank_succ (c : S ⊕ D) (hc : c ∈ Φ.lfp) :
      ∃ b : Ordinal.{max u v}, b < rank c hc ∧ c ∈ Φ (OrdinalApprox.lfpApprox Φ ⊥ b) := by
    rcases Ordinal.zero_or_succ_or_isSuccLimit (rank c hc) with h0 | ⟨b, hb⟩ | hlim
    · have hc0 := h0 ▸ rank_mem c hc
      rw [OrdinalApprox.lfpApprox_zero] at hc0
      exact False.elim hc0
    · rw [Order.succ_eq_add_one] at hb
      have hcb := hb ▸ rank_mem c hc
      rw [OrdinalApprox.lfpApprox_add_one Φ bot_le b] at hcb
      exact ⟨b, hb ▸ Order.lt_succ b, hcb⟩
    · have hclim := rank_mem c hc
      rw [OrdinalApprox.lfpApprox_of_isSuccLimit Φ hlim] at hclim
      simp only [Set.iSup_eq_iUnion, Set.mem_iUnion] at hclim
      rcases hclim with ⟨⟨b, hb⟩, hcb⟩
      exact False.elim (wellFounded_lt.not_lt_min (S_rank c) hcb hb)
  have hdrop : ∀ (c : S ⊕ D) (hc : c ∈ Φ.lfp),
      match c with
      | .inl s => ∃ c' : S ⊕ D, (Sum.inl s, c') ∈ step ∧
          ∃ hc' : c' ∈ Φ.lfp, rank c' hc' < rank (.inl s) hc
      | .inr d => ∀ c' : S ⊕ D, (Sum.inr d, c') ∈ step →
          ∃ hc' : c' ∈ Φ.lfp, rank c' hc' < rank (.inr d) hc := by
    intro c hc
    obtain ⟨b, hba, hcb⟩ := rank_succ c hc
    have hsub : OrdinalApprox.lfpApprox Φ ⊥ b ⊆ Φ.lfp :=
      OrdinalApprox.lfpApprox_le_of_mem_fixedPoints Φ Φ.isFixedPt_lfp bot_le b
    cases c with
    | inl s =>
      rcases hcb with ⟨c', hstep, hc'⟩
      have hc'L : c' ∈ Φ.lfp := hsub hc'
      exact ⟨c', hstep, hc'L, (rank_le c' hc'L hc').trans_lt hba⟩
    | inr d =>
      intro c' hstep
      have hc' : c' ∈ OrdinalApprox.lfpApprox Φ ⊥ b := hcb c' hstep
      have hc'L : c' ∈ Φ.lfp := hsub hc'
      exact ⟨hc'L, (rank_le c' hc'L hc').trans_lt hba⟩
  let π : S → S ⊕ D := fun s ↦
    if hs : Sum.inl s ∈ Φ.lfp then Classical.choose (hdrop (.inl s) hs)
    else if hex : ∃ c' : S ⊕ D, (Sum.inl s, c') ∈ step then Classical.choose hex
    else Sum.inl s
  have hπ_leg : IsLegalSpoilerStrategy step π := by
    intro s hex
    dsimp [π]
    split_ifs with hs
    · exact (Classical.choose_spec (hdrop (.inl s) hs)).1
    · exact Classical.choose_spec hex
  have hπ_drop : ∀ (s : S) (hs : Sum.inl s ∈ Φ.lfp),
      (Sum.inl s, π s) ∈ step ∧ ∃ hs' : π s ∈ Φ.lfp, rank (π s) hs' < rank (.inl s) hs := by
    intro s hs
    have hπeq : π s = Classical.choose (hdrop (.inl s) hs) := by dsimp [π]; simp [hs]
    rw [hπeq]
    exact Classical.choose_spec (hdrop (.inl s) hs)
  intro c₀ hc₀
  refine ⟨π, hπ_leg, fun σ hhead hleg hmax hcons ↦ ?_⟩
  cases σ with
  | fin h t =>
    rw [Play.head_fin] at hhead
    have hlist : ∀ (i : ℕ) (hi : i < (h :: t).length), (h :: t)[i]'hi ∈ Φ.lfp := by
      intro i
      induction i with
      | zero =>
        intro hi
        simpa [hhead] using hc₀
      | succ j ih =>
        intro hi
        have hj : j < (h :: t).length := Nat.lt_of_succ_lt hi
        have hchain : (h :: t).IsChain fun a b ↦ (a, b) ∈ step := hleg
        have hstep : ((h :: t)[j]'hj, (h :: t)[j + 1]'hi) ∈ step :=
          List.isChain_iff_getElem.mp hchain j hi
        have hmem := ih hj
        cases hprev : (h :: t)[j]'hj with
        | inl s =>
          have hcons_j : (h :: t)[j + 1]'hi = π s :=
            (Play.consistentWithS_fin_iff.mp hcons) j hi s hprev
          rw [hcons_j]
          exact (hπ_drop s (hprev ▸ hmem)).2.1
        | inr d =>
          exact (hdrop (.inr d) (hprev ▸ hmem) _ (hprev ▸ hstep)).1
    have hlast_mem : Play.finLast h t ∈ Φ.lfp := by
      simpa [Play.finLast, List.getLast_eq_getElem] using hlist ((h :: t).length - 1) (by simp)
    cases hlast : Play.finLast h t with
    | inl s =>
      have hmove : (Sum.inl s, π s) ∈ step := (hπ_drop s (hlast ▸ hlast_mem)).1
      exact False.elim (Play.isMaximal_fin_iff.mp hmax (π s) (hlast ▸ hmove))
    | inr d =>
      exact Play.spoilerWins_fin_iff.mpr ⟨d, hlast⟩
  | inf f =>
    have hf0 : f 0 = c₀ := hhead
    have hf_mem : ∀ i : ℕ, f i ∈ Φ.lfp := by
      intro i
      induction i with
      | zero => exact hf0 ▸ hc₀
      | succ j ih =>
        have hstep : (f j, f (j + 1)) ∈ step := hleg j
        cases hj : f j with
        | inl s =>
          have hcons_j : f (j + 1) = π s := hcons j s hj
          rw [hcons_j]
          exact (hπ_drop s (hj ▸ ih)).2.1
        | inr d =>
          exact (hdrop (.inr d) (hj ▸ ih) _ (hj ▸ hstep)).1
    have hf_lt : ∀ i : ℕ, rank (f (i + 1)) (hf_mem (i + 1)) < rank (f i) (hf_mem i) := by
      intro i
      have hstep : (f i, f (i + 1)) ∈ step := hleg i
      have hstep_gen : ∀ (c : S ⊕ D) (hc : c ∈ Φ.lfp), f i = c →
          rank (f (i + 1)) (hf_mem (i + 1)) < rank c hc := by
        intro c hc hfi
        cases c with
        | inl s =>
          have hcons_i : f (i + 1) = π s := hcons i s hfi
          obtain ⟨_, hs', hlt⟩ := hπ_drop s hc
          simpa [hcons_i] using hlt
        | inr d =>
          obtain ⟨hmem', hlt⟩ := hdrop (.inr d) hc _ (hfi ▸ hstep)
          exact hlt
      exact hstep_gen (f i) (hf_mem i) rfl
    obtain ⟨_, ⟨k, rfl⟩, hmin⟩ :=
      wellFounded_lt.has_min (Set.range fun i ↦ rank (f i) (hf_mem i)) ⟨_, ⟨0, rfl⟩⟩
    exact hmin _ ⟨k + 1, rfl⟩ (hf_lt k)

/-- Knaster--Tarski least fixed-point characterization of `winningConfigsS`. -/
theorem winningConfigsS_eq_lfp (step : SetRel (S ⊕ D) (S ⊕ D)) :
    winningConfigsS step = OrderHom.lfp (spoilerStepOp step) :=
  le_antisymm (winningConfigsS_subset_lfp step) (lfp_subset_winningConfigsS step)

/-- `winningConfigsS step` is the least pre-fixed point of `spoilerStepOp step`. -/
theorem isLeast_winningConfigsS (step : SetRel (S ⊕ D) (S ⊕ D)) :
    IsLeast {W : Set (S ⊕ D) | spoilerStepOp step W ⊆ W} (winningConfigsS step) := by
  rw [winningConfigsS_eq_lfp]
  exact OrderHom.isLeast_lfp_le (spoilerStepOp step)

private lemma winningConfigsD_subset_duplicatorStepOp (step : SetRel (S ⊕ D) (S ⊕ D)) :
    winningConfigsD step ⊆ duplicatorStepOp step (winningConfigsD step) := by
  intro c ⟨π, hleg, hwin⟩
  cases c with
  | inl s =>
    intro c' hstep
    exact ⟨π, hleg, hwin.step hstep fun _ h ↦ by cases h⟩
  | inr d =>
    have hex : ∃ c' : S ⊕ D, (Sum.inr d, c') ∈ step := by
      by_contra hnone
      push Not at hnone
      have hsing := hwin (.fin (Sum.inr d) []) rfl (by simp)
        (by simpa [Play.isMaximal_fin_iff] using hnone) (by simp [Play.consistentWithD_fin_iff])
      exact hsing ⟨d, rfl⟩
    have hmove : (Sum.inr d, π d) ∈ step := hleg d hex
    refine ⟨π d, hmove, π, hleg, hwin.step hmove fun d₁ hd₁ ↦ ?_⟩
    cases hd₁; rfl

private lemma subset_winningConfigsD_of_le_duplicatorStepOp
    (step : SetRel (S ⊕ D) (S ⊕ D)) {W : Set (S ⊕ D)} (hW : W ⊆ duplicatorStepOp step W) :
    W ⊆ winningConfigsD step := by
  classical
  let π : D → S ⊕ D := fun d ↦
    if hd : ∃ c' : S ⊕ D, (Sum.inr d, c') ∈ step ∧ c' ∈ W then Classical.choose hd
    else if hex : ∃ c' : S ⊕ D, (Sum.inr d, c') ∈ step then Classical.choose hex
    else Sum.inr d
  have hπ_leg : IsLegalDuplicatorStrategy step π := by
    intro d hex
    dsimp [π]
    split_ifs with hd
    · exact (Classical.choose_spec hd).1
    · exact Classical.choose_spec hex
  have hπ_mem : ∀ d : D, Sum.inr d ∈ W → (Sum.inr d, π d) ∈ step ∧ π d ∈ W := by
    intro d hdW
    have hex : ∃ c' : S ⊕ D, (Sum.inr d, c') ∈ step ∧ c' ∈ W := hW hdW
    have hπeq : π d = Classical.choose hex := by dsimp [π]; simp [hex]
    rw [hπeq]
    exact Classical.choose_spec hex
  intro c₀ hc₀
  refine ⟨π, hπ_leg, fun σ hhead hleg hmax hcons ↦ ?_⟩
  cases σ with
  | inf f => exact Play.duplicatorWins_inf f
  | fin h t =>
    rw [Play.head_fin] at hhead
    have hlist : ∀ (i : ℕ) (hi : i < (h :: t).length), (h :: t)[i]'hi ∈ W := by
      intro i
      induction i with
      | zero =>
        intro hi
        simpa [hhead] using hc₀
      | succ j ih =>
        intro hi
        have hj : j < (h :: t).length := Nat.lt_of_succ_lt hi
        have hchain : (h :: t).IsChain fun a b ↦ (a, b) ∈ step := hleg
        have hstep : ((h :: t)[j]'hj, (h :: t)[j + 1]'hi) ∈ step :=
          List.isChain_iff_getElem.mp hchain j hi
        have hmem := ih hj
        cases hprev : (h :: t)[j]'hj with
        | inl s => exact inl_mem_duplicatorStepOp_iff.mp (hW (hprev ▸ hmem)) _ (hprev ▸ hstep)
        | inr d =>
          have hcons_j : (h :: t)[j + 1]'hi = π d :=
            (Play.consistentWithD_fin_iff.mp hcons) j hi d hprev
          rw [hcons_j]
          exact (hπ_mem d (hprev ▸ hmem)).2
    have hlast_mem : Play.finLast h t ∈ W := by
      simpa [Play.finLast, List.getLast_eq_getElem] using hlist ((h :: t).length - 1) (by simp)
    rw [Play.duplicatorWins_iff_not_spoilerWins, Play.spoilerWins_fin_iff]
    rintro ⟨d, hlast⟩
    have hmove : (Sum.inr d, π d) ∈ step := (hπ_mem d (hlast ▸ hlast_mem)).1
    exact Play.isMaximal_fin_iff.mp hmax (π d) (hlast ▸ hmove)

/-- Knaster--Tarski greatest fixed-point characterization of `winningConfigsD`. -/
theorem winningConfigsD_eq_gfp (step : SetRel (S ⊕ D) (S ⊕ D)) :
    winningConfigsD step = OrderHom.gfp (duplicatorStepOp step) :=
  le_antisymm (OrderHom.le_gfp _ (winningConfigsD_subset_duplicatorStepOp step))
    (subset_winningConfigsD_of_le_duplicatorStepOp step
      (OrderHom.map_gfp (duplicatorStepOp step)).ge)

/-- `winningConfigsD step` is the greatest post-fixed point of `duplicatorStepOp step`. -/
theorem isGreatest_winningConfigsD (step : SetRel (S ⊕ D) (S ⊕ D)) :
    IsGreatest {W : Set (S ⊕ D) | W ⊆ duplicatorStepOp step W} (winningConfigsD step) := by
  rw [winningConfigsD_eq_gfp]
  exact OrderHom.isGreatest_gfp_le (duplicatorStepOp step)

/-- Complement determinacy of general reachability/safety games on `S ⊕ D`. -/
theorem winningConfigsS_eq_compl_winningConfigsD (step : SetRel (S ⊕ D) (S ⊕ D)) :
    winningConfigsS step = (winningConfigsD step)ᶜ := by
  rw [winningConfigsS_eq_lfp, winningConfigsD_eq_gfp, lfp_spoilerStepOp_eq_compl_gfp]

/-- Disjointness of Spoiler and Duplicator winning configuration sets. -/
theorem winningConfigsS_disjoint_winningConfigsD (step : SetRel (S ⊕ D) (S ⊕ D)) :
    Disjoint (winningConfigsS step) (winningConfigsD step) := by
  rw [winningConfigsS_eq_compl_winningConfigsD]
  exact disjoint_compl_left

/-! ### Alternating two-player games -/

/-- Transition relation on `S ⊕ D` induced by alternating Spoiler moves `stepS : SetRel S D` and
Duplicator moves `stepD : SetRel D S`. -/
def altGameStep (stepS : SetRel S D) (stepD : SetRel D S) : SetRel (S ⊕ D) (S ⊕ D) :=
  {p : (S ⊕ D) × (S ⊕ D) | match p.1, p.2 with
    | .inl s, .inr d => (s, d) ∈ stepS
    | .inr d, .inl s => (d, s) ∈ stepD
    | _, _ => False}

/-- Definitional expansion of `altGameStep`. -/
lemma altGameStep_def (stepS : SetRel S D) (stepD : SetRel D S) :
    altGameStep stepS stepD = {p : (S ⊕ D) × (S ⊕ D) | match p.1, p.2 with
      | .inl s, .inr d => (s, d) ∈ stepS
      | .inr d, .inl s => (d, s) ∈ stepD
      | _, _ => False} := rfl

/-- Spoiler move characterization in `altGameStep`. -/
@[simp, grind =]
theorem inl_inr_mem_altGameStep_iff {stepS : SetRel S D} {stepD : SetRel D S} {s : S} {d : D} :
    (Sum.inl s, Sum.inr d) ∈ altGameStep stepS stepD ↔ (s, d) ∈ stepS := Iff.rfl

/-- Duplicator move characterization in `altGameStep`. -/
@[simp, grind =]
theorem inr_inl_mem_altGameStep_iff {stepS : SetRel S D} {stepD : SetRel D S} {d : D} {s : S} :
    (Sum.inr d, Sum.inl s) ∈ altGameStep stepS stepD ↔ (d, s) ∈ stepD := Iff.rfl

/-- No direct `S → S` moves exist in `altGameStep`. -/
@[simp]
theorem not_inl_inl_mem_altGameStep (stepS : SetRel S D) (stepD : SetRel D S) (s₁ s₂ : S) :
    (Sum.inl s₁, Sum.inl s₂) ∉ altGameStep stepS stepD := id

/-- No direct `D → D` moves exist in `altGameStep`. -/
@[simp]
theorem not_inr_inr_mem_altGameStep (stepS : SetRel S D) (stepD : SetRel D S) (d₁ d₂ : D) :
    (Sum.inr d₁, Sum.inr d₂) ∉ altGameStep stepS stepD := id

/-- Monotone Spoiler modal step operator $\lozenge_S \Box_D$ for an alternating game. -/
def altSpoilerOp (stepS : SetRel S D) (stepD : SetRel D S) : Set S →o Set S :=
  stepS.diamondHom.comp stepD.boxHom

/-- Monotone Duplicator modal step operator $\Box_S \lozenge_D$ for an alternating game. -/
def altDuplicatorOp (stepS : SetRel S D) (stepD : SetRel D S) : Set S →o Set S :=
  stepS.boxHom.comp stepD.diamondHom

/-- Membership characterization of `altSpoilerOp`. -/
@[simp, grind =]
theorem mem_altSpoilerOp_iff {stepS : SetRel S D} {stepD : SetRel D S} {W : Set S} {s : S} :
    s ∈ altSpoilerOp stepS stepD W ↔
      ∃ d : D, (s, d) ∈ stepS ∧ ∀ s' : S, (d, s') ∈ stepD → s' ∈ W := Iff.rfl

/-- Membership characterization of `altDuplicatorOp`. -/
@[simp, grind =]
theorem mem_altDuplicatorOp_iff {stepS : SetRel S D} {stepD : SetRel D S} {W : Set S} {s : S} :
    s ∈ altDuplicatorOp stepS stepD W ↔
      ∀ d : D, (s, d) ∈ stepS → ∃ s' : S, (d, s') ∈ stepD ∧ s' ∈ W := Iff.rfl

/-- Complement duality between `altSpoilerOp` and `altDuplicatorOp`. -/
theorem altSpoilerOp_compl_eq (stepS : SetRel S D) (stepD : SetRel D S) (W : Set S) :
    (altDuplicatorOp stepS stepD Wᶜ)ᶜ = altSpoilerOp stepS stepD W := by
  ext s
  simp

/-- Knaster--Tarski least fixed-point characterization of Spoiler's winning region
$\mathcal{W}_S = \mu W.\, \lozenge_S \Box_D W$ in an alternating game. -/
theorem winningRegionS_altGame_eq_lfp (stepS : SetRel S D) (stepD : SetRel D S) :
    winningRegionS (altGameStep stepS stepD) = OrderHom.lfp (altSpoilerOp stepS stepD) := by
  let step := altGameStep stepS stepD
  apply le_antisymm
  · refine OrderHom.le_lfp (altSpoilerOp stepS stepD) (fun W hW ↦ ?_)
    let W' : Set (S ⊕ D) := {c | match c with | .inl x => x ∈ W | .inr d => d ∈ stepD.boxHom W}
    have hpre : spoilerStepOp step W' ⊆ W' := by
      rintro (z | d) hz
      · rcases hz with ⟨(z' | d), hstep, hc'⟩
        · exact False.elim hstep
        · exact hW ⟨d, hstep, hc'⟩
      · intro s' hs'
        exact hz (Sum.inl s') hs'
    have hle : winningConfigsS step ⊆ W' := by
      rw [winningConfigsS_eq_lfp]
      exact OrderHom.lfp_le _ hpre
    exact fun x hx ↦ hle hx
  · refine OrderHom.lfp_le _ ?_
    intro s ⟨d, hsd, hd⟩
    have hfix : spoilerStepOp step (winningConfigsS step) = winningConfigsS step := by
      rw [winningConfigsS_eq_lfp]
      exact OrderHom.map_lfp _
    have hd_mem : Sum.inr d ∈ winningConfigsS step := by
      rw [← hfix]
      rintro (s' | d') hs'
      · exact hd s' hs'
      · exact False.elim hs'
    rw [mem_winningRegionS_iff, ← hfix]
    exact ⟨Sum.inr d, hsd, hd_mem⟩

/-- `winningRegionS (altGameStep stepS stepD)` is the least set $W$ satisfying
$\lozenge_S \Box_D W \subseteq W$. -/
theorem isLeast_winningRegionS_altGame (stepS : SetRel S D) (stepD : SetRel D S) :
    IsLeast {W : Set S | altSpoilerOp stepS stepD W ⊆ W}
      (winningRegionS (altGameStep stepS stepD)) := by
  rw [winningRegionS_altGame_eq_lfp]
  exact OrderHom.isLeast_lfp_le (altSpoilerOp stepS stepD)

/-- Complement determinacy of Spoiler and Duplicator winning regions in an alternating game. -/
theorem winningRegionS_altGame_eq_compl_winningRegionD (stepS : SetRel S D) (stepD : SetRel D S) :
    winningRegionS (altGameStep stepS stepD) = (winningRegionD (altGameStep stepS stepD))ᶜ := by
  ext s
  simp [winningRegionS, winningRegionD, winningConfigsS_eq_compl_winningConfigsD]

/-- Knaster--Tarski greatest fixed-point characterization of Duplicator's winning region
$\mathcal{W}_D = \nu W.\, \Box_S \lozenge_D W$ in an alternating game. -/
theorem winningRegionD_altGame_eq_gfp (stepS : SetRel S D) (stepD : SetRel D S) :
    winningRegionD (altGameStep stepS stepD) = OrderHom.gfp (altDuplicatorOp stepS stepD) := by
  apply le_antisymm
  · refine OrderHom.le_gfp _ ?_
    intro s hs
    by_contra hnot
    have hcomp : s ∈ (altDuplicatorOp stepS stepD (winningRegionD (altGameStep stepS stepD)))ᶜ :=
      hnot
    rw [← compl_compl (winningRegionD (altGameStep stepS stepD)),
      altSpoilerOp_compl_eq, ← winningRegionS_altGame_eq_compl_winningRegionD] at hcomp
    have hs_in_S : s ∈ altSpoilerOp stepS stepD (winningRegionS (altGameStep stepS stepD)) := hcomp
    have hpre : s ∈ winningRegionS (altGameStep stepS stepD) :=
      (isLeast_winningRegionS_altGame stepS stepD).1 hs_in_S
    rw [winningRegionS_altGame_eq_compl_winningRegionD] at hpre
    exact hpre hs
  · refine fun s hs ↦ ?_
    rw [← compl_compl (winningRegionD _), ← winningRegionS_altGame_eq_compl_winningRegionD,
      winningRegionS_altGame_eq_lfp]
    intro hlfp
    have hgfp_pre : altSpoilerOp stepS stepD (OrderHom.gfp (altDuplicatorOp stepS stepD))ᶜ ⊆
        (OrderHom.gfp (altDuplicatorOp stepS stepD))ᶜ := by
      rw [← altSpoilerOp_compl_eq, Set.compl_subset_compl, compl_compl]
      exact (OrderHom.map_gfp (altDuplicatorOp stepS stepD)).ge
    exact OrderHom.lfp_le _ hgfp_pre hlfp hs

/-- `winningRegionD (altGameStep stepS stepD)` is the greatest set $W$ satisfying
$W \subseteq \Box_S \lozenge_D W$. -/
theorem isGreatest_winningRegionD_altGame (stepS : SetRel S D) (stepD : SetRel D S) :
    IsGreatest {W : Set S | W ⊆ altDuplicatorOp stepS stepD W}
      (winningRegionD (altGameStep stepS stepD)) := by
  rw [winningRegionD_altGame_eq_gfp]
  exact OrderHom.isGreatest_gfp_le (altDuplicatorOp stepS stepD)

/-! ### Two-step Spoiler games -/

/-- Transition relation on `(S₁ ⊕ S₂) ⊕ D` for a two-step Spoiler game where Spoiler moves
`S₁ → D` via `stepS₁`, Duplicator responds `D → S₂` via `stepD`, and Spoiler chooses
`S₂ → S₁` via `stepS₂`. -/
def twoStepGameStep {S₁ : Type u} {S₂ : Type w} {D : Type v}
    (stepS₁ : SetRel S₁ D) (stepD : SetRel D S₂) (stepS₂ : SetRel S₂ S₁) :
    SetRel ((S₁ ⊕ S₂) ⊕ D) ((S₁ ⊕ S₂) ⊕ D) :=
  {p | match p.1, p.2 with
    | .inl (.inl s₁), .inr d => (s₁, d) ∈ stepS₁
    | .inr d, .inl (.inr s₂) => (d, s₂) ∈ stepD
    | .inl (.inr s₂), .inl (.inl s₁) => (s₂, s₁) ∈ stepS₂
    | _, _ => False}

/-- Primary Spoiler move characterization in `twoStepGameStep`. -/
@[simp, grind =]
theorem inl_inl_inr_mem_twoStepGameStep_iff {S₁ : Type u} {S₂ : Type w} {D : Type v}
    {stepS₁ : SetRel S₁ D} {stepD : SetRel D S₂} {stepS₂ : SetRel S₂ S₁} {s₁ : S₁} {d : D} :
    (Sum.inl (Sum.inl s₁), Sum.inr d) ∈ twoStepGameStep stepS₁ stepD stepS₂ ↔
      (s₁, d) ∈ stepS₁ := Iff.rfl

/-- Duplicator move characterization in `twoStepGameStep`. -/
@[simp, grind =]
theorem inr_inl_inr_mem_twoStepGameStep_iff {S₁ : Type u} {S₂ : Type w} {D : Type v}
    {stepS₁ : SetRel S₁ D} {stepD : SetRel D S₂} {stepS₂ : SetRel S₂ S₁} {d : D} {s₂ : S₂} :
    (Sum.inr d, Sum.inl (Sum.inr s₂)) ∈ twoStepGameStep stepS₁ stepD stepS₂ ↔
      (d, s₂) ∈ stepD := Iff.rfl

/-- Secondary Spoiler move characterization in `twoStepGameStep`. -/
@[simp, grind =]
theorem inl_inr_inl_inl_mem_twoStepGameStep_iff {S₁ : Type u} {S₂ : Type w} {D : Type v}
    {stepS₁ : SetRel S₁ D} {stepD : SetRel D S₂} {stepS₂ : SetRel S₂ S₁} {s₂ : S₂} {s₁ : S₁} :
    (Sum.inl (Sum.inr s₂), Sum.inl (Sum.inl s₁)) ∈ twoStepGameStep stepS₁ stepD stepS₂ ↔
      (s₂, s₁) ∈ stepS₂ := Iff.rfl

/-- No direct `S₁ → S₁` moves exist in `twoStepGameStep`. -/
@[simp]
theorem not_inl_inl_inl_inl_mem_twoStepGameStep {S₁ : Type u} {S₂ : Type w} {D : Type v}
    (stepS₁ : SetRel S₁ D) (stepD : SetRel D S₂) (stepS₂ : SetRel S₂ S₁) (s₁ s₁' : S₁) :
    (Sum.inl (Sum.inl s₁), Sum.inl (Sum.inl s₁')) ∉ twoStepGameStep stepS₁ stepD stepS₂ := id

/-- No direct `S₁ → S₂` moves exist in `twoStepGameStep`. -/
@[simp]
theorem not_inl_inl_inl_inr_mem_twoStepGameStep {S₁ : Type u} {S₂ : Type w} {D : Type v}
    (stepS₁ : SetRel S₁ D) (stepD : SetRel D S₂) (stepS₂ : SetRel S₂ S₁) (s₁ : S₁) (s₂ : S₂) :
    (Sum.inl (Sum.inl s₁), Sum.inl (Sum.inr s₂)) ∉ twoStepGameStep stepS₁ stepD stepS₂ := id

/-- No direct `S₂ → S₂` moves exist in `twoStepGameStep`. -/
@[simp]
theorem not_inl_inr_inl_inr_mem_twoStepGameStep {S₁ : Type u} {S₂ : Type w} {D : Type v}
    (stepS₁ : SetRel S₁ D) (stepD : SetRel D S₂) (stepS₂ : SetRel S₂ S₁) (s₂ s₂' : S₂) :
    (Sum.inl (Sum.inr s₂), Sum.inl (Sum.inr s₂')) ∉ twoStepGameStep stepS₁ stepD stepS₂ := id

/-- No direct `S₂ → D` moves exist in `twoStepGameStep`. -/
@[simp]
theorem not_inl_inr_inr_mem_twoStepGameStep {S₁ : Type u} {S₂ : Type w} {D : Type v}
    (stepS₁ : SetRel S₁ D) (stepD : SetRel D S₂) (stepS₂ : SetRel S₂ S₁) (s₂ : S₂) (d : D) :
    (Sum.inl (Sum.inr s₂), Sum.inr d) ∉ twoStepGameStep stepS₁ stepD stepS₂ := id

/-- No direct `D → S₁` moves exist in `twoStepGameStep`. -/
@[simp]
theorem not_inr_inl_inl_mem_twoStepGameStep {S₁ : Type u} {S₂ : Type w} {D : Type v}
    (stepS₁ : SetRel S₁ D) (stepD : SetRel D S₂) (stepS₂ : SetRel S₂ S₁) (d : D) (s₁ : S₁) :
    (Sum.inr d, Sum.inl (Sum.inl s₁)) ∉ twoStepGameStep stepS₁ stepD stepS₂ := id

/-- No direct `D → D` moves exist in `twoStepGameStep`. -/
@[simp]
theorem not_inr_inr_mem_twoStepGameStep {S₁ : Type u} {S₂ : Type w} {D : Type v}
    (stepS₁ : SetRel S₁ D) (stepD : SetRel D S₂) (stepS₂ : SetRel S₂ S₁) (d d' : D) :
    (Sum.inr d, Sum.inr d') ∉ twoStepGameStep stepS₁ stepD stepS₂ := id

/-- Winning region $\mathcal{W}_S \subseteq S_1$ of initial Spoiler configurations in a two-step
Spoiler game. -/
def twoStepWinningRegionS {S₁ : Type u} {S₂ : Type w} {D : Type v}
    (stepS₁ : SetRel S₁ D) (stepD : SetRel D S₂) (stepS₂ : SetRel S₂ S₁) : Set S₁ :=
  {s₁ : S₁ | Sum.inl (Sum.inl s₁) ∈ winningConfigsS (twoStepGameStep stepS₁ stepD stepS₂)}

/-- Membership characterization of `twoStepWinningRegionS`. -/
@[simp, grind =]
theorem mem_twoStepWinningRegionS_iff {S₁ : Type u} {S₂ : Type w} {D : Type v}
    {stepS₁ : SetRel S₁ D} {stepD : SetRel D S₂} {stepS₂ : SetRel S₂ S₁} {s₁ : S₁} :
    s₁ ∈ twoStepWinningRegionS stepS₁ stepD stepS₂ ↔
      Sum.inl (Sum.inl s₁) ∈ winningConfigsS (twoStepGameStep stepS₁ stepD stepS₂) := Iff.rfl

/-- Monotone modal step operator $\lozenge_{S,1} \Box_D \lozenge_{S,2}$ for a two-step Spoiler
game. -/
def twoStepSpoilerOp {S₁ : Type u} {S₂ : Type w} {D : Type v}
    (stepS₁ : SetRel S₁ D) (stepD : SetRel D S₂) (stepS₂ : SetRel S₂ S₁) : Set S₁ →o Set S₁ :=
  stepS₁.diamondHom.comp (stepD.boxHom.comp stepS₂.diamondHom)

/-- Membership characterization of `twoStepSpoilerOp`. -/
@[simp, grind =]
theorem mem_twoStepSpoilerOp_iff {S₁ : Type u} {S₂ : Type w} {D : Type v}
    {stepS₁ : SetRel S₁ D} {stepD : SetRel D S₂} {stepS₂ : SetRel S₂ S₁} {W : Set S₁}
    {s₁ : S₁} :
    s₁ ∈ twoStepSpoilerOp stepS₁ stepD stepS₂ W ↔
      ∃ d : D, (s₁, d) ∈ stepS₁ ∧
        ∀ s₂ : S₂, (d, s₂) ∈ stepD → ∃ s₁' : S₁, (s₂, s₁') ∈ stepS₂ ∧ s₁' ∈ W := Iff.rfl

/-- Knaster--Tarski least fixed-point characterization of `twoStepWinningRegionS`. -/
theorem twoStepWinningRegionS_eq_lfp {S₁ : Type u} {S₂ : Type w} {D : Type v}
    (stepS₁ : SetRel S₁ D) (stepD : SetRel D S₂) (stepS₂ : SetRel S₂ S₁) :
    twoStepWinningRegionS stepS₁ stepD stepS₂ =
      OrderHom.lfp (twoStepSpoilerOp stepS₁ stepD stepS₂) := by
  let step := twoStepGameStep stepS₁ stepD stepS₂
  apply le_antisymm
  · refine OrderHom.le_lfp (twoStepSpoilerOp stepS₁ stepD stepS₂) (fun W hW ↦ ?_)
    let W' : Set ((S₁ ⊕ S₂) ⊕ D) :=
      {c | match c with
        | .inl (.inl y) => y ∈ W
        | .inl (.inr s₂) => s₂ ∈ stepS₂.diamondHom W
        | .inr d => d ∈ stepD.boxHom (stepS₂.diamondHom W)}
    have hpre : spoilerStepOp step W' ⊆ W' := by
      rintro ((y | s₂) | d) hy
      · rcases hy with ⟨((y' | s₂') | d), hstep, hc'⟩
        · exact False.elim hstep
        · exact False.elim hstep
        · exact hW ⟨d, hstep, hc'⟩
      · rcases hy with ⟨((y' | s₂') | d), hstep, hc'⟩
        · exact ⟨y', hstep, hc'⟩
        · exact False.elim hstep
        · exact False.elim hstep
      · intro s₂ hs₂
        exact hy (Sum.inl (Sum.inr s₂)) hs₂
    have hle : winningConfigsS step ⊆ W' := by
      rw [winningConfigsS_eq_lfp]
      exact OrderHom.lfp_le _ hpre
    exact fun x hx ↦ hle hx
  · refine OrderHom.lfp_le _ ?_
    intro s₁ ⟨d, hsd, hd⟩
    have hfix : spoilerStepOp step (winningConfigsS step) = winningConfigsS step := by
      rw [winningConfigsS_eq_lfp]
      exact OrderHom.map_lfp _
    have hs₂_mem : ∀ s₂ : S₂, (d, s₂) ∈ stepD →
        Sum.inl (Sum.inr s₂) ∈ winningConfigsS step := by
      intro s₂ hds₂
      obtain ⟨s₁', hs₂s₁', hs₁'⟩ := hd s₂ hds₂
      rw [← hfix]
      exact ⟨Sum.inl (Sum.inl s₁'), hs₂s₁', hs₁'⟩
    have hd_mem : Sum.inr d ∈ winningConfigsS step := by
      rw [← hfix]
      rintro ((s₁' | s₂') | d') hstep
      · exact False.elim hstep
      · exact hs₂_mem s₂' hstep
      · exact False.elim hstep
    rw [mem_twoStepWinningRegionS_iff, ← hfix]
    exact ⟨Sum.inr d, hsd, hd_mem⟩

/-- `twoStepWinningRegionS stepS₁ stepD stepS₂` is the least set $W$ satisfying
$\lozenge_{S,1} \Box_D \lozenge_{S,2} W \subseteq W$. -/
theorem isLeast_twoStepWinningRegionS {S₁ : Type u} {S₂ : Type w} {D : Type v}
    (stepS₁ : SetRel S₁ D) (stepD : SetRel D S₂) (stepS₂ : SetRel S₂ S₁) :
    IsLeast {W : Set S₁ | twoStepSpoilerOp stepS₁ stepD stepS₂ W ⊆ W}
      (twoStepWinningRegionS stepS₁ stepD stepS₂) := by
  rw [twoStepWinningRegionS_eq_lfp]
  exact OrderHom.isLeast_lfp_le (twoStepSpoilerOp stepS₁ stepD stepS₂)

/-! ### Non-vacuity and sharpness witnesses -/

/-- Non-vacuity witness for `winningRegionS` on an infinite nontrivial alternating game over `ℕ`.
-/
theorem exists_nontrivial_winningRegionS_altGame :
    ∃ (S D : Type) (_ : Nontrivial S) (_ : Nontrivial D) (stepS : SetRel S D) (stepD : SetRel D S)
      (s₀ s₁ : S), s₀ ∈ winningRegionS (altGameStep stepS stepD) ∧
        s₁ ∉ winningRegionS (altGameStep stepS stepD) := by
  let stepS : SetRel ℕ ℕ := {p : ℕ × ℕ | p.1 = 0 ∧ p.2 = 0}
  let stepD : SetRel ℕ ℕ := ∅
  refine ⟨ℕ, ℕ, inferInstance, inferInstance, stepS, stepD, 0, 1, ?_, ?_⟩
  · rw [winningRegionS_altGame_eq_lfp]
    refine OrderHom.le_lfp _ (a := ({0} : Set ℕ)) (fun W hW ↦ ?_) (rfl : (0 : ℕ) = 0)
    exact Set.singleton_subset_iff.mpr
      (hW (mem_altSpoilerOp_iff.mpr ⟨0, ⟨rfl, rfl⟩, fun _ h ↦ False.elim h⟩))
  · rw [winningRegionS_altGame_eq_lfp]
    intro h
    have hpre : altSpoilerOp stepS stepD ({(0 : ℕ)} : Set ℕ) ⊆ {0} := by
      rintro n ⟨d, hn, _⟩
      exact hn.1
    have hsub := OrderHom.lfp_le (altSpoilerOp stepS stepD) hpre h
    simp at hsub

/-- Non-vacuity witness for `winningRegionD` on an infinite nontrivial alternating game over `ℕ`.
-/
theorem exists_nontrivial_winningRegionD_altGame :
    ∃ (S D : Type) (_ : Nontrivial S) (_ : Nontrivial D) (stepS : SetRel S D) (stepD : SetRel D S)
      (s₀ s₁ : S), s₀ ∈ winningRegionD (altGameStep stepS stepD) ∧
        s₁ ∉ winningRegionD (altGameStep stepS stepD) := by
  obtain ⟨S, D, hS, hD, stepS, stepD, s₁, s₀, hs₁, hs₀⟩ :=
    exists_nontrivial_winningRegionS_altGame
  refine ⟨S, D, hS, hD, stepS, stepD, s₀, s₁, ?_, ?_⟩
  · have hmem : s₀ ∉ winningRegionS (altGameStep stepS stepD) := hs₀
    rw [winningRegionS_altGame_eq_compl_winningRegionD, Set.mem_compl_iff, not_not] at hmem
    exact hmem
  · intro hs₁_D
    have hmem : s₁ ∈ winningRegionS (altGameStep stepS stepD) := hs₁
    rw [winningRegionS_altGame_eq_compl_winningRegionD, Set.mem_compl_iff] at hmem
    exact hmem hs₁_D

end ReachabilityGame

end ReachabilityGames
