module

public import PaperLib.Logic.Bisimulation.ReachabilityGame
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Basic.Finite.Sigma
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Card
import TauCeti.Topology.Compactness.InverseSystem

/-!
# Finite-Branching and Finite-State Bounds in Reachability Games

This module develops bounded-depth Spoiler winning regions for turn-based reachability games
(`ReachabilityGame`) under finite Duplicator branching (`ReachabilityGame.IsDuplicatorImageFinite`)
and finite state spaces:

- **Finite Duplicator branching (`ReachabilityGame.IsDuplicatorImageFinite`)**: finiteness of
  outgoing Duplicator move sets `step.succ (Sum.inr d)`, automatically satisfied on finite state
  spaces (`ReachabilityGame.IsDuplicatorImageFinite.of_finite`) and characterized for alternating
  (`ReachabilityGame.isDuplicatorImageFinite_altGameStep_iff`) and two-step games
  (`ReachabilityGame.isDuplicatorImageFinite_twoStepGameStep_iff`).
- **König bounded-depth theorem (`ReachabilityGame.winningConfigsS_eq_iUnion_boundedLength`)**:
  using `TauCeti.exists_forall_map_succ_eq_of_finite`, every Spoiler winning position in a
  Duplicator-image-finite game admits a uniform bound on the length of all legal plays consistent
  with a winning strategy, yielding a purely `ℕ`-inductive proof of the least-pre-fixed-point
  property for `spoilerStepOp`.
- **Alternating and two-step Spoiler-count bounds
  (`ReachabilityGame.winningRegionS_altGame_eq_iUnion_bounded`,
  `ReachabilityGame.twoStepWinningRegionS_eq_iUnion_bounded`)**: stratification by Spoiler
  configuration count `Play.spoilerCount ≤ n` with elementary inductive proofs of
  `altSpoilerOp` and `twoStepSpoilerOp` minimality.
- **Constructive finite-state bound (`ReachabilityGame.boundedAltWinningRegionS_of_finite`)**:
  under `[Finite S]`, a positional Spoiler winning strategy cannot repeat a Spoiler state along a
  legal play, bounding `Play.spoilerCount` directly by `Nat.card S` without König's lemma.
- **Sharpness witness (`ReachabilityGame.exists_winningRegionS_not_bounded`)**: an
  infinite-branching reachability game with a Spoiler-winning position admitting plays of
  arbitrarily large finite length.

## Main declarations

- `ReachabilityGame.IsDuplicatorImageFinite`: pointwise finiteness of Duplicator moves.
- `ReachabilityGame.IsBoundedLengthSpoilerFrom`,
  `ReachabilityGame.boundedLengthWinningConfigsS`,
  `ReachabilityGame.winningConfigsS_eq_iUnion_boundedLength`: length-bounded Spoiler winning
  strategies and König characterization.
- `ReachabilityGame.IsBoundedSpoilerFrom`, `ReachabilityGame.boundedAltWinningRegionS`,
  `ReachabilityGame.winningRegionS_altGame_eq_iUnion_bounded`,
  `ReachabilityGame.boundedTwoStepWinningRegionS`,
  `ReachabilityGame.twoStepWinningRegionS_eq_iUnion_bounded`: Spoiler-count bounded regions for
  alternating and two-step games.
- `ReachabilityGame.boundedAltWinningRegionS_of_finite`: constructive finite-state Spoiler bound.
- `ReachabilityGame.exists_winningRegionS_not_bounded`: sharpness counterexample without
  finite Duplicator branching.

## References

* Rot, Junges, Beohar (2024), Relating Apartness and Branching Bisimulation Games, LNCS 14560 /
  arXiv:2411.02977 (CC-BY-4.0) — originating paper introducing the Spoiler-winning-region to
  apartness correspondence, reachability-game modal fixed-point formulation, and bounded-depth
  stratifications; unattributed in all modules and JSONL files.
* Geuvers & Jacobs (2021), LMCS 2021 — cited only informally in prose/JSONL notes without full
  bibliographic metadata (title, year, DOI/URL).
-/

@[expose] public section

section BoundedReachabilityGames

universe u v w

namespace ReachabilityGame

namespace Play

variable {S : Type u} {D : Type v}

/-- Total number of configurations appearing in a finite play (`0` on infinite plays). -/
def finLength : Play S D → ℕ
  | .fin _ t => t.length + 1
  | .inf _ => 0

/-- Total length of a finite play `fin h t`. -/
@[simp, grind =]
theorem finLength_fin (h : S ⊕ D) (t : List (S ⊕ D)) :
    (Play.fin h t).finLength = t.length + 1 := rfl

/-- Total length of an infinite play defaults to `0`. -/
@[simp, grind =]
theorem finLength_inf (f : ℕ → S ⊕ D) : (Play.inf f).finLength = 0 := rfl

/-- Total length of `Play.cons c (.fin h t)`. -/
@[simp]
theorem finLength_cons_fin (c h : S ⊕ D) (t : List (S ⊕ D)) :
    ((Play.fin h t).cons c).finLength = (Play.fin h t).finLength + 1 := by
  rw [Play.cons_fin, finLength_fin, finLength_fin, List.length_cons]

/-- The Spoiler configuration count of any play is bounded by its total length. -/
theorem spoilerCount_le_finLength (σ : Play S D) : σ.spoilerCount ≤ σ.finLength := by
  cases σ with
  | fin h t =>
    simpa [finLength_fin, spoilerCount_fin] using
      List.countP_le_length (p := Sum.isLeft) (l := h :: t)
  | inf f => simp

end Play

variable {S : Type u} {D : Type v}

/-! ### 1. Finite Duplicator branching -/

/-- A reachability game `(S ⊕ D, step)` has *finitely branching Duplicator moves* if every
Duplicator configuration `Sum.inr d` has only finitely many outgoing moves. -/
def IsDuplicatorImageFinite (step : SetRel (S ⊕ D) (S ⊕ D)) : Prop :=
  ∀ d : D, (step.succ (Sum.inr d)).Finite

/-- Definitional expansion of `IsDuplicatorImageFinite`. -/
lemma isDuplicatorImageFinite_def (step : SetRel (S ⊕ D) (S ⊕ D)) :
    IsDuplicatorImageFinite step = ∀ d : D, (step.succ (Sum.inr d)).Finite := rfl

/-- Unfolding characterization of `IsDuplicatorImageFinite`. -/
@[simp, grind =]
theorem isDuplicatorImageFinite_iff {step : SetRel (S ⊕ D) (S ⊕ D)} :
    IsDuplicatorImageFinite step ↔ ∀ d : D, (step.succ (Sum.inr d)).Finite := Iff.rfl

/-- Every reachability game on finite Spoiler and Duplicator configuration types has finitely
branching Duplicator moves. -/
theorem IsDuplicatorImageFinite.of_finite [Finite S] [Finite D]
    (step : SetRel (S ⊕ D) (S ⊕ D)) : IsDuplicatorImageFinite step :=
  fun _ ↦ Set.toFinite _

/-- An alternating game `altGameStep stepS stepD` has finitely branching Duplicator moves iff
every `d : D` has finitely many `stepD`-successors. -/
theorem isDuplicatorImageFinite_altGameStep_iff {stepS : SetRel S D} {stepD : SetRel D S} :
    IsDuplicatorImageFinite (altGameStep stepS stepD) ↔
      ∀ d : D, {s : S | (d, s) ∈ stepD}.Finite := by
  have hsucc : ∀ d : D,
      (altGameStep stepS stepD).succ (Sum.inr d) = Sum.inl '' {s : S | (d, s) ∈ stepD} := by
    intro d
    ext c
    simp only [SetRel.mem_succ_iff, Set.mem_image, Set.mem_ofPred_eq]
    cases c with
    | inl s =>
      simp only [inr_inl_mem_altGameStep_iff, Sum.inl.injEq, exists_eq_right]
    | inr d' =>
      simp [not_inr_inr_mem_altGameStep]
  simp only [isDuplicatorImageFinite_iff, hsucc,
    Set.finite_image_iff Sum.inl_injective.injOn]

/-- A two-step Spoiler game `twoStepGameStep stepS₁ stepD stepS₂` has finitely branching
Duplicator moves iff every `d : D` has finitely many `stepD`-successors. -/
theorem isDuplicatorImageFinite_twoStepGameStep_iff {S₁ : Type u} {S₂ : Type w}
    {stepS₁ : SetRel S₁ D} {stepD : SetRel D S₂} {stepS₂ : SetRel S₂ S₁} :
    IsDuplicatorImageFinite (twoStepGameStep stepS₁ stepD stepS₂) ↔
      ∀ d : D, {s₂ : S₂ | (d, s₂) ∈ stepD}.Finite := by
  have hsucc : ∀ d : D, (twoStepGameStep stepS₁ stepD stepS₂).succ (Sum.inr d) =
      (Sum.inl ∘ Sum.inr) '' {s₂ : S₂ | (d, s₂) ∈ stepD} := by
    intro d
    ext c
    simp only [SetRel.mem_succ_iff, Set.mem_image, Function.comp_apply, Set.mem_ofPred_eq]
    rcases c with (s₁ | s₂) | d'
    · simp [not_inr_inl_inl_mem_twoStepGameStep]
    · simp only [inr_inl_inr_mem_twoStepGameStep_iff, Sum.inl.injEq, Sum.inr.injEq,
        exists_eq_right]
    · simp [not_inr_inr_mem_twoStepGameStep]
  have hinj : Function.Injective (Sum.inl ∘ Sum.inr : S₂ → (S₁ ⊕ S₂) ⊕ D) :=
    Sum.inl_injective.comp Sum.inr_injective
  simp only [isDuplicatorImageFinite_iff, hsucc, Set.finite_image_iff hinj.injOn]

/-! ### 2. Bounded-depth Spoiler winning sets and König's lemma -/

/-- A Spoiler strategy `π` is winning from `c₀` in total play length at most `n` if it is winning
from `c₀` and every legal finite play from `c₀` consistent with `π` has `finLength ≤ n`. -/
def IsBoundedLengthSpoilerFrom (step : SetRel (S ⊕ D) (S ⊕ D)) (π : S → S ⊕ D)
    (c₀ : S ⊕ D) (n : ℕ) : Prop :=
  IsWinningSpoilerStrategyFrom step π c₀ ∧
    ∀ σ : Play S D, σ.head = c₀ → σ.IsLegal step → σ.ConsistentWithS π →
      ∃ h t, σ = .fin h t ∧ σ.finLength ≤ n

/-- Configurations from which Spoiler has a legal winning strategy of bounded total length `≤ n`. -/
def boundedLengthWinningConfigsS (step : SetRel (S ⊕ D) (S ⊕ D)) (n : ℕ) : Set (S ⊕ D) :=
  {c₀ : S ⊕ D | ∃ π : S → S ⊕ D,
    IsLegalSpoilerStrategy step π ∧ IsBoundedLengthSpoilerFrom step π c₀ n}

/-- Membership characterization of `boundedLengthWinningConfigsS`. -/
@[simp, grind =]
theorem mem_boundedLengthWinningConfigsS_iff {step : SetRel (S ⊕ D) (S ⊕ D)} {n : ℕ} {c₀ : S ⊕ D} :
    c₀ ∈ boundedLengthWinningConfigsS step n ↔
      ∃ π : S → S ⊕ D,
        IsLegalSpoilerStrategy step π ∧ IsBoundedLengthSpoilerFrom step π c₀ n := Iff.rfl

/-- A Spoiler strategy `π` is winning from `c₀` with at most `n` Spoiler turns on every maximal
play if it is winning from `c₀` and every legal maximal play from `c₀` consistent with `π` has
`spoilerCount ≤ n`. -/
def IsBoundedSpoilerFrom (step : SetRel (S ⊕ D) (S ⊕ D)) (π : S → S ⊕ D)
    (c₀ : S ⊕ D) (n : ℕ) : Prop :=
  IsWinningSpoilerStrategyFrom step π c₀ ∧
    ∀ σ : Play S D, σ.head = c₀ → σ.IsLegal step → σ.IsMaximal step →
      σ.ConsistentWithS π → σ.spoilerCount ≤ n

/-- Alternating-game Spoiler configurations winning with at most `n` Spoiler configurations per
maximal play. -/
def boundedAltWinningRegionS (stepS : SetRel S D) (stepD : SetRel D S) (n : ℕ) : Set S :=
  {s : S | ∃ π : S → S ⊕ D, IsLegalSpoilerStrategy (altGameStep stepS stepD) π ∧
    IsBoundedSpoilerFrom (altGameStep stepS stepD) π (Sum.inl s) n}

/-- Membership characterization of `boundedAltWinningRegionS`. -/
@[simp, grind =]
theorem mem_boundedAltWinningRegionS_iff {stepS : SetRel S D} {stepD : SetRel D S}
    {n : ℕ} {s : S} :
    s ∈ boundedAltWinningRegionS stepS stepD n ↔
      ∃ π : S → S ⊕ D, IsLegalSpoilerStrategy (altGameStep stepS stepD) π ∧
        IsBoundedSpoilerFrom (altGameStep stepS stepD) π (Sum.inl s) n := Iff.rfl

/-- Two-step-game initial Spoiler configurations winning with at most `n` Spoiler configurations
per maximal play. -/
def boundedTwoStepWinningRegionS {S₁ : Type u} {S₂ : Type w}
    (stepS₁ : SetRel S₁ D) (stepD : SetRel D S₂) (stepS₂ : SetRel S₂ S₁) (n : ℕ) : Set S₁ :=
  {s₁ : S₁ | ∃ π : S₁ ⊕ S₂ → (S₁ ⊕ S₂) ⊕ D,
    IsLegalSpoilerStrategy (twoStepGameStep stepS₁ stepD stepS₂) π ∧
    IsBoundedSpoilerFrom (twoStepGameStep stepS₁ stepD stepS₂) π (Sum.inl (Sum.inl s₁)) n}

/-- Membership characterization of `boundedTwoStepWinningRegionS`. -/
@[simp, grind =]
theorem mem_boundedTwoStepWinningRegionS_iff {S₁ : Type u} {S₂ : Type w}
    {stepS₁ : SetRel S₁ D} {stepD : SetRel D S₂} {stepS₂ : SetRel S₂ S₁}
    {n : ℕ} {s₁ : S₁} :
    s₁ ∈ boundedTwoStepWinningRegionS stepS₁ stepD stepS₂ n ↔
      ∃ π : S₁ ⊕ S₂ → (S₁ ⊕ S₂) ⊕ D,
        IsLegalSpoilerStrategy (twoStepGameStep stepS₁ stepD stepS₂) π ∧
        IsBoundedSpoilerFrom (twoStepGameStep stepS₁ stepD stepS₂) π (Sum.inl (Sum.inl s₁)) n :=
  Iff.rfl

private lemma exists_maximal_play_consistentWithS (step : SetRel (S ⊕ D) (S ⊕ D))
    (π : S → S ⊕ D) (hleg : IsLegalSpoilerStrategy step π) (c₀ : S ⊕ D) :
    ∃ σ : Play S D, σ.head = c₀ ∧ σ.IsLegal step ∧ σ.IsMaximal step ∧
      σ.ConsistentWithS π := by
  classical
  let nextOpt : S ⊕ D → Option (S ⊕ D) := fun c ↦ match c with
    | .inl s => if ∃ c', (Sum.inl s, c') ∈ step then some (π s) else none
    | .inr d => if hex : ∃ c', (Sum.inr d, c') ∈ step then some (Classical.choose hex) else none
  have hnext_none : ∀ c, nextOpt c = none → ∀ c', (c, c') ∉ step := by
    intro c hc c' hstep
    cases c with
    | inl s =>
      dsimp [nextOpt] at hc
      split_ifs at hc with hex
      exact hex ⟨c', hstep⟩
    | inr d =>
      dsimp [nextOpt] at hc
      split_ifs at hc with hex
      exact hex ⟨c', hstep⟩
  have hnext_some : ∀ c c', nextOpt c = some c' →
      (c, c') ∈ step ∧ ∀ s, c = Sum.inl s → c' = π s := by
    intro c c' hc
    cases c with
    | inl s =>
      dsimp [nextOpt] at hc
      split_ifs at hc with hex
      cases hc
      exact ⟨hleg s hex, fun _ hs ↦ by cases hs; rfl⟩
    | inr d =>
      dsimp [nextOpt] at hc
      split_ifs at hc with hex
      cases hc
      exact ⟨Classical.choose_spec hex, fun _ hs ↦ by cases hs⟩
  let iter : ℕ → Option (S ⊕ D) := Nat.rec (some c₀) fun _ o ↦ o.bind nextOpt
  rcases Classical.em (∃ k : ℕ, iter k = none) with hstop | hstop
  · let k₀ : ℕ := wellFounded_lt.min {k : ℕ | iter k = none} hstop
    have hk₀ : iter k₀ = none := wellFounded_lt.min_mem {k : ℕ | iter k = none} hstop
    have hk₀_pos : 0 < k₀ := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0, iter] at hk₀
    have hsome_lt : ∀ i < k₀, ∃ c, iter i = some c := by
      intro i hi
      cases hi_eq : iter i with
      | none =>
        exact False.elim (wellFounded_lt.not_lt_min {k : ℕ | iter k = none} hi_eq hi)
      | some c => exact ⟨c, rfl⟩
    let val : ∀ i < k₀, S ⊕ D := fun i hi ↦ Classical.choose (hsome_lt i hi)
    have hval_eq : ∀ (i : ℕ) (hi : i < k₀), iter i = some (val i hi) :=
      fun i hi ↦ Classical.choose_spec (hsome_lt i hi)
    have hval_step : ∀ (i : ℕ) (hi : i + 1 < k₀),
        (val i (Nat.lt_of_succ_lt hi), val (i + 1) hi) ∈ step ∧
          ∀ s, val i (Nat.lt_of_succ_lt hi) = Sum.inl s → val (i + 1) hi = π s := by
      intro i hi
      have h1 : iter (i + 1) = (iter i).bind nextOpt := rfl
      rw [hval_eq i (Nat.lt_of_succ_lt hi), hval_eq (i + 1) hi] at h1
      exact hnext_some _ _ h1.symm
    let t : List (S ⊕ D) := List.ofFn fun i : Fin (k₀ - 1) ↦
      val (i.val + 1) (by omega)
    have hlen : (c₀ :: t).length = k₀ := by simp [t]; omega
    have hidx : ∀ (i : ℕ) (hi : i < k₀), (c₀ :: t)[i]'(by omega) = val i hi := by
      intro i hi
      cases i with
      | zero =>
        have h0 := hval_eq 0 hi
        simp only [iter] at h0
        exact Option.some.inj h0
      | succ j =>
        simp [t]
    refine ⟨Play.fin c₀ t, rfl, ?_, ?_, ?_⟩
    · rw [Play.isLegal_fin_iff, List.isChain_iff_getElem]
      intro i hi
      have hi' : i + 1 < k₀ := by omega
      rw [hidx i (Nat.lt_of_succ_lt hi'), hidx (i + 1) hi']
      exact (hval_step i hi').1
    · rw [Play.isMaximal_fin_iff]
      have hlast : Play.finLast c₀ t = val (k₀ - 1) (by omega) := by
        rw [Play.finLast_def, List.getLast_eq_getElem]
        have hidx_eq : ∀ {a b : ℕ} (ha : a < (c₀ :: t).length) (hb : b < (c₀ :: t).length),
            a = b → (c₀ :: t)[a]'ha = (c₀ :: t)[b]'hb := fun _ _ hab ↦ by subst hab; rfl
        have h1 : (c₀ :: t)[(c₀ :: t).length - 1]'(by simp) = (c₀ :: t)[k₀ - 1]'(by omega) :=
          hidx_eq _ _ (by rw [hlen])
        exact h1.trans (hidx (k₀ - 1) (by omega))
      rw [hlast]
      apply hnext_none
      have hk1 : k₀ - 1 + 1 = k₀ := by omega
      have hstep_none : iter k₀ = (iter (k₀ - 1)).bind nextOpt := by
        conv_lhs => rw [← hk1]
      rw [hk₀, hval_eq (k₀ - 1) (by omega)] at hstep_none
      exact hstep_none.symm
    · rw [Play.consistentWithS_fin_iff]
      intro i hi s hs
      have hi' : i + 1 < k₀ := by omega
      rw [hidx (i + 1) hi']
      rw [hidx i (Nat.lt_of_succ_lt hi')] at hs
      exact (hval_step i hi').2 s hs
  · push Not at hstop
    have hsome : ∀ i : ℕ, ∃ c, iter i = some c := fun i ↦ by
      cases hi : iter i with
      | none => exact False.elim (hstop i hi)
      | some c => exact ⟨c, rfl⟩
    let f : ℕ → S ⊕ D := fun i ↦ Classical.choose (hsome i)
    have hf_eq : ∀ i, iter i = some (f i) := fun i ↦ Classical.choose_spec (hsome i)
    have hf0 : f 0 = c₀ := by
      have h0 := hf_eq 0
      simp only [iter] at h0
      exact Option.some.inj h0.symm
    have hf_step : ∀ i : ℕ, (f i, f (i + 1)) ∈ step ∧ ∀ s, f i = Sum.inl s → f (i + 1) = π s := by
      intro i
      have h1 : iter (i + 1) = (iter i).bind nextOpt := rfl
      rw [hf_eq i, hf_eq (i + 1)] at h1
      exact hnext_some _ _ h1.symm
    exact ⟨Play.inf f, hf0, Play.isLegal_inf_iff.mpr fun i ↦ (hf_step i).1,
      Play.isMaximal_inf step f, Play.consistentWithS_inf_iff.mpr fun i ↦ (hf_step i).2⟩

private def PrefixPath (step : SetRel (S ⊕ D) (S ⊕ D)) (π : S → S ⊕ D) (c₀ : S ⊕ D) :
    ℕ → Type (max u v)
  | 0 => {c : S ⊕ D // c = c₀}
  | k + 1 => PrefixPath step π c₀ k × (S ⊕ D)

private def prefixLast {step : SetRel (S ⊕ D) (S ⊕ D)} {π : S → S ⊕ D} {c₀ : S ⊕ D} :
    ∀ {k : ℕ}, PrefixPath step π c₀ k → S ⊕ D
  | 0, q => q.val
  | _ + 1, q => q.2

private def IsLegalPrefixPath (step : SetRel (S ⊕ D) (S ⊕ D)) (π : S → S ⊕ D) (c₀ : S ⊕ D) :
    ∀ {k : ℕ}, PrefixPath step π c₀ k → Prop
  | 0, _ => True
  | _ + 1, q => IsLegalPrefixPath step π c₀ q.1 ∧
      (prefixLast q.1, q.2) ∈ step ∧
      (∀ s : S, prefixLast q.1 = Sum.inl s → q.2 = π s)

private abbrev LegalPrefix (step : SetRel (S ⊕ D) (S ⊕ D)) (π : S → S ⊕ D) (c₀ : S ⊕ D)
    (k : ℕ) : Type (max u v) :=
  {q : PrefixPath step π c₀ k // IsLegalPrefixPath step π c₀ q}

private lemma finite_legalPrefix (step : SetRel (S ⊕ D) (S ⊕ D))
    (hfin : IsDuplicatorImageFinite step) (π : S → S ⊕ D) (c₀ : S ⊕ D) (k : ℕ) :
    Finite (LegalPrefix step π c₀ k) := by
  induction k with
  | zero =>
    have hsub : Subsingleton (LegalPrefix step π c₀ 0) :=
      ⟨fun a b ↦ Subtype.ext (Subtype.ext (a.val.property.trans b.val.property.symm))⟩
    exact Finite.of_subsingleton
  | succ k ih =>
    let StepFiber (q : LegalPrefix step π c₀ k) : Type (max u v) :=
      {c' : S ⊕ D // (prefixLast q.val, c') ∈ step ∧ ∀ s : S, prefixLast q.val = Sum.inl s →
          c' = π s}
    have hfib_fin : ∀ q : LegalPrefix step π c₀ k, Finite (StepFiber q) := by
      intro q
      cases hq : prefixLast q.val with
      | inl s =>
        have hsub : Subsingleton (StepFiber q) :=
          ⟨fun a b ↦ Subtype.ext ((a.property.2 s hq).trans (b.property.2 s hq).symm)⟩
        exact Finite.of_subsingleton
      | inr d =>
        have : Finite (step.succ (Sum.inr d)) := (hfin d).to_subtype
        refine Finite.of_injective
          (fun a : StepFiber q ↦ (⟨a.val, hq ▸ a.property.1⟩ : step.succ (Sum.inr d))) ?_
        intro a b hab
        exact Subtype.ext (congrArg (fun x : step.succ (Sum.inr d) ↦ x.val) hab)
    let fwd : LegalPrefix step π c₀ (k + 1) → Σ q : LegalPrefix step π c₀ k, StepFiber q :=
      fun p ↦ ⟨⟨p.val.1, p.property.1⟩, ⟨p.val.2, p.property.2.1, p.property.2.2⟩⟩
    refine Finite.of_injective fwd ?_
    intro a b hab
    rcases a with ⟨⟨a1, a2⟩, ha⟩
    rcases b with ⟨⟨b1, b2⟩, hb⟩
    have h1 : a1 = b1 := congrArg (fun x ↦ x.1.val) hab
    have h2 : a2 = b2 :=
      congrArg (fun x : Σ q : LegalPrefix step π c₀ k, StepFiber q ↦ (x.2.val : S ⊕ D)) hab
    subst h1; subst h2; rfl

private lemma legalPrefix_of_fin_play (step : SetRel (S ⊕ D) (S ⊕ D)) (π : S → S ⊕ D)
    {c₀ : S ⊕ D} (h : S ⊕ D) (t : List (S ⊕ D)) (hh : h = c₀)
    (hleg : (Play.fin h t).IsLegal step) (hcons : (Play.fin h t).ConsistentWithS π) :
    ∃ q : LegalPrefix step π c₀ t.length, prefixLast q.val = Play.finLast h t := by
  induction t using List.reverseRecOn with
  | nil =>
    exact ⟨⟨⟨c₀, rfl⟩, trivial⟩, hh.symm⟩
  | append_singleton xs x ih =>
    have hleg' : ((h :: xs) ++ [x]).IsChain fun a b ↦ (a, b) ∈ step := hleg
    have hchain_xs : (h :: xs).IsChain fun a b ↦ (a, b) ∈ step :=
      (List.isChain_append.mp hleg').1
    have hcons_xs : (Play.fin h xs).ConsistentWithS π := by
      intro i hi s hs
      have hi' : i + 1 < (h :: (xs ++ [x])).length := by
        simpa using Nat.lt_succ_of_lt hi
      have hidx : (h :: (xs ++ [x]))[i]'(Nat.lt_of_succ_lt hi') =
          (h :: xs)[i]'(Nat.lt_of_succ_lt hi) :=
        List.getElem_append_left (Nat.lt_of_succ_lt hi)
      have hidx1 : (h :: (xs ++ [x]))[i + 1]'hi' = (h :: xs)[i + 1]'hi :=
        List.getElem_append_left hi
      exact hidx1.symm.trans (hcons i hi' s (hidx.trans hs))
    obtain ⟨⟨q, hq⟩, hqlast⟩ := ih hchain_xs hcons_xs
    have hlast_idx : (h :: (xs ++ [x]))[xs.length]'(by simp) = Play.finLast h xs := by
      rw [Play.finLast_def, List.getLast_eq_getElem]
      have hlen_xs : xs.length < (h :: xs).length := by simp
      calc (h :: (xs ++ [x]))[xs.length]'(by simp)
          = (h :: xs)[xs.length]'hlen_xs := List.getElem_append_left hlen_xs
        _ = (h :: xs)[(h :: xs).length - 1]'(by simp) := rfl
    have hnext_idx : (h :: (xs ++ [x]))[xs.length + 1]'(by simp) = x := by
      have hge : (h :: xs).length ≤ xs.length + 1 := by simp
      calc (h :: (xs ++ [x]))[xs.length + 1]'(by simp)
          = ((h :: xs) ++ [x])[xs.length + 1]'(by simp) := rfl
        _ = [x][xs.length + 1 - (h :: xs).length]'(by simp) := List.getElem_append_right hge
        _ = x := by simp
    have hstep_last : (Play.finLast h xs, x) ∈ step := by
      have hch := List.isChain_iff_getElem.mp hleg xs.length (by simp)
      simpa [hlast_idx, hnext_idx] using hch
    have hcons_last : ∀ s : S, Play.finLast h xs = Sum.inl s → x = π s := by
      intro s hs
      have hcs := hcons xs.length (by simp) s (hlast_idx.trans hs)
      simpa [hnext_idx] using hcs
    rw [List.length_append, List.length_singleton]
    refine ⟨⟨⟨q, x⟩, hq, hqlast ▸ hstep_last, fun s hs ↦ hcons_last s (hqlast ▸ hs)⟩, ?_⟩
    rw [prefixLast, Play.finLast_append_singleton]

/-- **König Bounded-Depth Lemma**: in a reachability game with finitely branching Duplicator
moves, any positional winning strategy `π` for Spoiler from `c₀` admits a uniform finite upper
bound `n` on the length of all legal plays from `c₀` consistent with `π`. -/
theorem exists_finLength_bound_of_isDuplicatorImageFinite
    {step : SetRel (S ⊕ D) (S ⊕ D)} (hfin : IsDuplicatorImageFinite step)
    {π : S → S ⊕ D} {c₀ : S ⊕ D} (hwin : IsWinningSpoilerStrategyFrom step π c₀) :
    ∃ n : ℕ, ∀ σ : Play S D, σ.head = c₀ → σ.IsLegal step → σ.ConsistentWithS π →
      ∃ h t, σ = .fin h t ∧ σ.finLength ≤ n := by
  by_contra hnone
  push Not at hnone
  have hnonempty : ∀ k : ℕ, Nonempty (LegalPrefix step π c₀ k) := by
    intro k
    obtain ⟨σ, hhead, hleg, hcons, hbad⟩ := hnone (k + 1)
    cases σ with
    | fin h t =>
      have hk : k ≤ t.length := by
        by_contra hlt
        push Not at hlt
        have hlt_len := hbad h t rfl
        simp only [Play.finLength_fin] at hlt_len
        omega
      let L := (h :: t).take (k + 1)
      have hL_len : L.length = k + 1 := by simp [L]; omega
      cases hL_eq : L with
      | nil => simp [hL_eq] at hL_len
      | cons hL tL =>
        have htL_len : tL.length = k := by
          have := congrArg List.length hL_eq
          simp [hL_len] at this
          omega
        have hlen_ht : (h :: t).length = t.length + 1 := rfl
        have hlen_hL : (hL :: tL).length = tL.length + 1 := rfl
        have hgetL : ∀ (j : ℕ) (hj : j < k + 1),
            (hL :: tL)[j]'(by rw [hlen_hL, htL_len]; exact hj) =
              (h :: t)[j]'(by rw [hlen_ht]; omega) := by
          intro j hj
          have hj2 : j < L.length := by rw [hL_len]; exact hj
          calc (hL :: tL)[j]'(by rw [hlen_hL, htL_len]; exact hj)
              = L[j]'hj2 := by simp [hL_eq]
            _ = (h :: t)[j]'(by rw [hlen_ht]; omega) := List.getElem_take
        have hhL : hL = c₀ := by
          have h0 := hgetL 0 (Nat.zero_lt_succ k)
          have hh0 : h = c₀ := hhead
          simpa [hh0] using h0
        have hL_leg : (Play.fin hL tL).IsLegal step := by
          rw [Play.isLegal_fin_iff, ← hL_eq]
          exact List.IsChain.take hleg (k + 1)
        have hL_cons : (Play.fin hL tL).ConsistentWithS π := by
          intro i hi s hs
          have hi_lt : i + 1 < tL.length + 1 := hi
          have hi1 : i < k + 1 := by omega
          have hi2 : i + 1 < k + 1 := by omega
          have hi' : i + 1 < (h :: t).length := by rw [hlen_ht]; omega
          exact (hgetL (i + 1) hi2).trans (hcons i hi' s ((hgetL i hi1).symm.trans hs))
        obtain ⟨q, _⟩ := legalPrefix_of_fin_play step π hL tL hhL hL_leg hL_cons
        exact ⟨htL_len ▸ q⟩
    | inf f =>
      exact False.elim (hwin (.inf f) hhead hleg (Play.isMaximal_inf step f) hcons)
  let _ : ∀ k, Finite (LegalPrefix step π c₀ k) := finite_legalPrefix step hfin π c₀
  let β : ∀ k, LegalPrefix step π c₀ (k + 1) → LegalPrefix step π c₀ k :=
    fun _ q ↦ ⟨q.val.1, q.property.1⟩
  obtain ⟨s, hs⟩ := TauCeti.exists_forall_map_succ_eq_of_finite β
  let f : ℕ → S ⊕ D := fun k ↦ prefixLast (s k).val
  have hf0 : f 0 = c₀ := (s 0).val.property
  have hf_step : ∀ k : ℕ,
      (f k, f (k + 1)) ∈ step ∧ ∀ s₀ : S, f k = Sum.inl s₀ → f (k + 1) = π s₀ := by
    intro k
    have hsucc : (s (k + 1)).val.1 = (s k).val := congrArg Subtype.val (hs k)
    have hp := (s (k + 1)).property
    dsimp [IsLegalPrefixPath] at hp
    rw [hsucc] at hp
    exact ⟨hp.2.1, hp.2.2⟩
  exact hwin (.inf f) hf0 (Play.isLegal_inf_iff.mpr fun k ↦ (hf_step k).1)
    (Play.isMaximal_inf step f) (Play.consistentWithS_inf_iff.mpr fun k ↦ (hf_step k).2)

/-- Under `IsDuplicatorImageFinite step`, Spoiler's winning configuration set equals the union
of bounded-length winning sets: `winningConfigsS step = ⋃ n, boundedLengthWinningConfigsS step n`.
-/
theorem winningConfigsS_eq_iUnion_boundedLength {step : SetRel (S ⊕ D) (S ⊕ D)}
    (hfin : IsDuplicatorImageFinite step) :
    winningConfigsS step = ⋃ n : ℕ, boundedLengthWinningConfigsS step n := by
  ext c₀
  simp only [Set.mem_iUnion, mem_winningConfigsS_iff, mem_boundedLengthWinningConfigsS_iff]
  constructor
  · rintro ⟨π, hleg, hwin⟩
    obtain ⟨n, hn⟩ := exists_finLength_bound_of_isDuplicatorImageFinite hfin hwin
    exact ⟨n, π, hleg, hwin, hn⟩
  · rintro ⟨n, π, hleg, hwin, _⟩
    exact ⟨π, hleg, hwin⟩

/-- Elementary `ℕ`-inductive proof that every bounded-length Spoiler winning set is contained in
any pre-fixed point `spoilerStepOp step W ⊆ W`. -/
theorem boundedLengthWinningConfigsS_subset_of_preFixed {step : SetRel (S ⊕ D) (S ⊕ D)}
    {W : Set (S ⊕ D)} (hW : spoilerStepOp step W ⊆ W) (n : ℕ) :
    boundedLengthWinningConfigsS step n ⊆ W := by
  induction n with
  | zero =>
    intro c₀ ⟨π, hleg, hwin, hbd⟩
    obtain ⟨h, t, _, hle⟩ := hbd (.fin c₀ []) rfl (by simp) (by simp [Play.consistentWithS_fin_iff])
    simp only [Play.finLength_fin] at hle
    omega
  | succ n ih =>
    intro c₀ ⟨π, hleg, hwin, hbd⟩
    apply hW
    cases c₀ with
    | inl s =>
      have hex : ∃ c', (Sum.inl s, c') ∈ step := by
        by_contra hnone
        push Not at hnone
        have hs := hwin (.fin (Sum.inl s) []) rfl (by simp)
          (by simpa [Play.isMaximal_fin_iff] using hnone) (by simp [Play.consistentWithS_fin_iff])
        simp at hs
      have hmove : (Sum.inl s, π s) ∈ step := hleg s hex
      refine ⟨π s, hmove, ih ⟨π, hleg, hwin.step hmove (fun _ h ↦ by cases h; rfl), ?_⟩⟩
      intro σ hhead hσ_leg hσ_cons
      have hcons' : (σ.cons (Sum.inl s)).ConsistentWithS π :=
        Play.consistentWithS_cons_iff.mpr ⟨(fun _ hs ↦ by cases hs; exact hhead), hσ_cons⟩
      obtain ⟨h, t, heq, hle⟩ := hbd (σ.cons (Sum.inl s)) (Play.head_cons _ σ)
        (Play.isLegal_cons_iff.mpr ⟨hhead ▸ hmove, hσ_leg⟩) hcons'
      cases σ with
      | fin h' t' =>
        simp only [Play.finLength_cons_fin, Play.finLength_fin] at hle
        exact ⟨h', t', rfl, by simp only [Play.finLength_fin]; omega⟩
      | inf f =>
        rw [Play.cons_inf] at heq
        cases heq
    | inr d =>
      intro c' hmove
      refine ih ⟨π, hleg, hwin.step hmove (fun _ h ↦ by cases h), ?_⟩
      intro σ hhead hσ_leg hσ_cons
      have hcons' : (σ.cons (Sum.inr d)).ConsistentWithS π :=
        Play.consistentWithS_cons_iff.mpr ⟨(fun _ h ↦ nomatch h), hσ_cons⟩
      obtain ⟨h, t, heq, hle⟩ := hbd (σ.cons (Sum.inr d)) (Play.head_cons _ σ)
        (Play.isLegal_cons_iff.mpr ⟨hhead ▸ hmove, hσ_leg⟩) hcons'
      cases σ with
      | fin h' t' =>
        simp only [Play.finLength_cons_fin, Play.finLength_fin] at hle
        exact ⟨h', t', rfl, by simp only [Play.finLength_fin]; omega⟩
      | inf f =>
        rw [Play.cons_inf] at heq
        cases heq

/-! ### 3. Alternating and two-step Spoiler-count stratifications -/

/-- Under image-finite Duplicator moves, Spoiler's winning region in an alternating game is the
union of the Spoiler-count bounded regions: `winningRegionS (altGameStep stepS stepD) =
⋃ n, boundedAltWinningRegionS stepS stepD n`. -/
theorem winningRegionS_altGame_eq_iUnion_bounded {stepS : SetRel S D} {stepD : SetRel D S}
    (hfin : ∀ d : D, {s : S | (d, s) ∈ stepD}.Finite) :
    winningRegionS (altGameStep stepS stepD) = ⋃ n : ℕ, boundedAltWinningRegionS stepS stepD n := by
  ext s
  simp only [mem_winningRegionS_iff, mem_winningConfigsS_iff, Set.mem_iUnion,
    mem_boundedAltWinningRegionS_iff]
  constructor
  · rintro ⟨π, hleg, hwin⟩
    have hfin' : IsDuplicatorImageFinite (altGameStep stepS stepD) :=
      isDuplicatorImageFinite_altGameStep_iff.mpr hfin
    obtain ⟨n, hn⟩ := exists_finLength_bound_of_isDuplicatorImageFinite hfin' hwin
    refine ⟨n, π, hleg, hwin, fun σ hhead hσ_leg _ hσ_cons ↦ ?_⟩
    obtain ⟨h, t, rfl, hle⟩ := hn σ hhead hσ_leg hσ_cons
    exact (Play.spoilerCount_le_finLength _).trans hle
  · rintro ⟨n, π, hleg, hwin, _⟩
    exact ⟨π, hleg, hwin⟩

/-- Elementary `ℕ`-inductive proof that every `boundedAltWinningRegionS stepS stepD n` is
contained in any pre-fixed point `altSpoilerOp stepS stepD W ⊆ W`. -/
theorem boundedAltWinningRegionS_subset_of_preFixed {stepS : SetRel S D} {stepD : SetRel D S}
    {W : Set S} (hW : altSpoilerOp stepS stepD W ⊆ W) (n : ℕ) :
    boundedAltWinningRegionS stepS stepD n ⊆ W := by
  induction n with
  | zero =>
    intro s ⟨π, hleg, hwin, hbd⟩
    obtain ⟨σ, hhead, hσ_leg, hmax, hcons⟩ :=
      exists_maximal_play_consistentWithS (altGameStep stepS stepD) π hleg (Sum.inl s)
    have hwins := hwin σ hhead hσ_leg hmax hcons
    cases σ with
    | inf f => exact False.elim hwins
    | fin h t =>
      have hh : h = Sum.inl s := hhead
      have hcnt : (Play.fin h t).spoilerCount ≥ 1 := by
        simp [Play.spoilerCount_fin, hh]
      have hle := hbd (Play.fin h t) hhead hσ_leg hmax hcons
      omega
  | succ n ih =>
    intro s ⟨π, hleg, hwin, hbd⟩
    have hex : ∃ c', (Sum.inl s, c') ∈ altGameStep stepS stepD := by
      by_contra hnone
      push Not at hnone
      have hs := hwin (.fin (Sum.inl s) []) rfl (by simp)
        (by simpa [Play.isMaximal_fin_iff] using hnone) (by simp [Play.consistentWithS_fin_iff])
      simp at hs
    have hmove : (Sum.inl s, π s) ∈ altGameStep stepS stepD := hleg s hex
    cases hπ : π s with
    | inl s' =>
      rw [hπ] at hmove
      exact False.elim hmove
    | inr d =>
      rw [hπ] at hmove
      apply hW
      refine ⟨d, hmove, fun s' hs' ↦ ih ⟨π, hleg, ?_, ?_⟩⟩
      · exact (hwin.step hmove (fun _ hs₀ ↦ by cases hs₀; exact hπ.symm)).step hs'
          (fun _ hd₀ ↦ nomatch hd₀)
      · intro σ hhead hσ_leg hσ_max hσ_cons
        let σ₁ := σ.cons (Sum.inr d)
        let σ₂ := σ₁.cons (Sum.inl s)
        have hcons₁ : σ₁.ConsistentWithS π :=
          Play.consistentWithS_cons_iff.mpr ⟨(fun _ h ↦ nomatch h), hσ_cons⟩
        have hcons₂ : σ₂.ConsistentWithS π :=
          Play.consistentWithS_cons_iff.mpr
            ⟨(fun _ h ↦ by cases h; rw [Play.head_cons]; exact hπ.symm), hcons₁⟩
        have hleg₂ : σ₂.IsLegal (altGameStep stepS stepD) :=
          Play.isLegal_cons_iff.mpr ⟨by rw [Play.head_cons]; exact hmove,
            Play.isLegal_cons_iff.mpr ⟨hhead ▸ hs', hσ_leg⟩⟩
        have hmax₂ : σ₂.IsMaximal (altGameStep stepS stepD) := by simpa [σ₂, σ₁] using hσ_max
        have hle := hbd σ₂ (Play.head_cons _ _) hleg₂ hmax₂ hcons₂
        have hwins := hwin σ₂ (Play.head_cons _ _) hleg₂ hmax₂ hcons₂
        cases σ with
        | inf f => exact False.elim hwins
        | fin h t =>
          change (Play.fin (Sum.inl s) (Sum.inr d :: h :: t)).spoilerCount ≤ n + 1 at hle
          simp only [Play.spoilerCount_fin, List.countP_cons, Sum.isLeft_inl, Sum.isLeft_inr,
            Bool.false_eq_true, ↓reduceIte] at hle ⊢
          omega

/-- Under image-finite Duplicator moves, Spoiler's winning region in a two-step Spoiler game is
the union of the Spoiler-count bounded regions. -/
theorem twoStepWinningRegionS_eq_iUnion_bounded {S₁ : Type u} {S₂ : Type w}
    {stepS₁ : SetRel S₁ D} {stepD : SetRel D S₂} {stepS₂ : SetRel S₂ S₁}
    (hfin : ∀ d : D, {s₂ : S₂ | (d, s₂) ∈ stepD}.Finite) :
    twoStepWinningRegionS stepS₁ stepD stepS₂ =
      ⋃ n : ℕ, boundedTwoStepWinningRegionS stepS₁ stepD stepS₂ n := by
  ext s₁
  simp only [mem_twoStepWinningRegionS_iff, mem_winningConfigsS_iff, Set.mem_iUnion,
    mem_boundedTwoStepWinningRegionS_iff]
  constructor
  · rintro ⟨π, hleg, hwin⟩
    have hfin' : IsDuplicatorImageFinite (twoStepGameStep stepS₁ stepD stepS₂) :=
      isDuplicatorImageFinite_twoStepGameStep_iff.mpr hfin
    obtain ⟨n, hn⟩ := exists_finLength_bound_of_isDuplicatorImageFinite hfin' hwin
    refine ⟨n, π, hleg, hwin, fun σ hhead hσ_leg _ hσ_cons ↦ ?_⟩
    obtain ⟨h, t, rfl, hle⟩ := hn σ hhead hσ_leg hσ_cons
    exact (Play.spoilerCount_le_finLength _).trans hle
  · rintro ⟨n, π, hleg, hwin, _⟩
    exact ⟨π, hleg, hwin⟩

/-- Elementary strong-`ℕ`-inductive proof that every `boundedTwoStepWinningRegionS ... n` is
contained in any pre-fixed point `twoStepSpoilerOp stepS₁ stepD stepS₂ W ⊆ W`. -/
theorem boundedTwoStepWinningRegionS_subset_of_preFixed {S₁ : Type u} {S₂ : Type w}
    {stepS₁ : SetRel S₁ D} {stepD : SetRel D S₂} {stepS₂ : SetRel S₂ S₁}
    {W : Set S₁} (hW : twoStepSpoilerOp stepS₁ stepD stepS₂ W ⊆ W) (n : ℕ) :
    boundedTwoStepWinningRegionS stepS₁ stepD stepS₂ n ⊆ W := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s₁ ⟨π, hleg, hwin, hbd⟩
    let step := twoStepGameStep stepS₁ stepD stepS₂
    have hex₁ : ∃ c', (Sum.inl (Sum.inl s₁), c') ∈ step := by
      by_contra hnone
      push Not at hnone
      have hs := hwin (.fin (Sum.inl (Sum.inl s₁)) []) rfl (by simp)
        (by simpa [step, Play.isMaximal_fin_iff] using hnone)
        (by simp [Play.consistentWithS_fin_iff])
      simp at hs
    have hmove₁ : (Sum.inl (Sum.inl s₁), π (Sum.inl s₁)) ∈ step := hleg (Sum.inl s₁) hex₁
    cases hπ₁ : π (Sum.inl s₁) with
    | inl x =>
      rw [hπ₁] at hmove₁
      rcases x with s₁' | s₂' <;> exact False.elim hmove₁
    | inr d =>
      rw [hπ₁] at hmove₁
      apply hW
      refine ⟨d, hmove₁, fun s₂ hs₂ ↦ ?_⟩
      have hwin_d := hwin.step hmove₁ (fun _ h ↦ by cases h; exact hπ₁.symm)
      have hwin_s₂ := hwin_d.step (inr_inl_inr_mem_twoStepGameStep_iff.mpr hs₂)
        (fun _ h ↦ nomatch h)
      have hex₂ : ∃ c', (Sum.inl (Sum.inr s₂), c') ∈ step := by
        by_contra hnone
        push Not at hnone
        have hs := hwin_s₂ (.fin (Sum.inl (Sum.inr s₂)) []) rfl (by simp)
          (by simpa [step, Play.isMaximal_fin_iff] using hnone)
          (by simp [Play.consistentWithS_fin_iff])
        simp at hs
      have hmove₂ : (Sum.inl (Sum.inr s₂), π (Sum.inr s₂)) ∈ step := hleg (Sum.inr s₂) hex₂
      cases hπ₂ : π (Sum.inr s₂) with
      | inr d' =>
        rw [hπ₂] at hmove₂
        exact False.elim hmove₂
      | inl x =>
        rcases x with s₁' | s₂'
        · rw [hπ₂] at hmove₂
          have hdrop_bound : ∀ σ' : Play (S₁ ⊕ S₂) D,
              σ'.head = Sum.inl (Sum.inl s₁') → σ'.IsLegal step → σ'.IsMaximal step →
              σ'.ConsistentWithS π → σ'.spoilerCount + 2 ≤ n := by
            intro σ' hhead' hleg' hmax' hcons'
            let σ₁ := σ'.cons (Sum.inl (Sum.inr s₂))
            let σ₂ := σ₁.cons (Sum.inr d)
            let σ₃ := σ₂.cons (Sum.inl (Sum.inl s₁))
            have hc₁ : σ₁.ConsistentWithS π :=
              Play.consistentWithS_cons_iff.mpr
                ⟨(fun _ h ↦ by cases h; exact hhead'.trans hπ₂.symm), hcons'⟩
            have hc₂ : σ₂.ConsistentWithS π :=
              Play.consistentWithS_cons_iff.mpr ⟨(fun _ h ↦ nomatch h), hc₁⟩
            have hc₃ : σ₃.ConsistentWithS π :=
              Play.consistentWithS_cons_iff.mpr
                ⟨(fun _ h ↦ by cases h; rw [Play.head_cons]; exact hπ₁.symm), hc₂⟩
            have hl₃ : σ₃.IsLegal step :=
              Play.isLegal_cons_iff.mpr ⟨by rw [Play.head_cons]; exact hmove₁,
                Play.isLegal_cons_iff.mpr ⟨by rw [Play.head_cons]; exact hs₂,
                  Play.isLegal_cons_iff.mpr ⟨hhead' ▸ hmove₂, hleg'⟩⟩⟩
            have hm₃ : σ₃.IsMaximal step := by simpa [σ₃, σ₂, σ₁] using hmax'
            have hle := hbd σ₃ (Play.head_cons _ _) hl₃ hm₃ hc₃
            have hwins := hwin σ₃ (Play.head_cons _ _) hl₃ hm₃ hc₃
            cases σ' with
            | inf f => exact False.elim hwins
            | fin h t =>
              change (Play.fin (Sum.inl (Sum.inl s₁))
                (Sum.inr d :: Sum.inl (Sum.inr s₂) :: h :: t)).spoilerCount ≤ n at hle
              simp only [Play.spoilerCount_fin, List.countP_cons, Sum.isLeft_inl, Sum.isLeft_inr,
                Bool.false_eq_true, ↓reduceIte] at hle ⊢
              omega
          have hlt : n - 2 < n := by
            obtain ⟨σ', hhead', hleg', hmax', hcons'⟩ :=
              exists_maximal_play_consistentWithS step π hleg (Sum.inl (Sum.inl s₁'))
            have hle2 := hdrop_bound σ' hhead' hleg' hmax' hcons'
            omega
          refine ⟨s₁', hmove₂, ih (n - 2) hlt ⟨π, hleg, ?_, ?_⟩⟩
          · exact hwin_s₂.step hmove₂ (fun _ h ↦ by cases h; exact hπ₂.symm)
          · intro σ' hhead' hleg' hmax' hcons'
            have hle2 := hdrop_bound σ' hhead' hleg' hmax' hcons'
            omega
        · rw [hπ₂] at hmove₂
          exact False.elim hmove₂

/-! ### 4. Constructive finite-state bound and infinite-branching sharpness -/

private lemma length_filterMap_getLeft (l : List (S ⊕ D)) :
    (l.filterMap Sum.getLeft?).length = l.countP Sum.isLeft := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases x with
    | inl s => simp [List.countP_cons, ih]
    | inr d =>
      have hstep : (Sum.inr d :: xs).filterMap Sum.getLeft? = xs.filterMap Sum.getLeft? := rfl
      rw [hstep, ih]
      simp

private lemma nodup_filterMap_getLeft (l : List (S ⊕ D))
    (hnodup : ∀ (i j : ℕ) (hi : i < l.length) (hj : j < l.length) (s : S),
      i < j → l[i]'hi = Sum.inl s → l[j]'hj ≠ Sum.inl s) :
    (l.filterMap Sum.getLeft?).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases x with
    | inr d =>
      rw [List.filterMap_cons]
      exact ih fun i j hi hj s hij h1 h2 ↦
        hnodup (i + 1) (j + 1) (by simpa using Nat.succ_lt_succ hi)
          (by simpa using Nat.succ_lt_succ hj) s (Nat.succ_lt_succ hij) h1 h2
    | inl s =>
      have htail : (xs.filterMap Sum.getLeft?).Nodup := ih fun i j hi hj u hij h1 h2 ↦
        hnodup (i + 1) (j + 1) (by simpa using Nat.succ_lt_succ hi)
          (by simpa using Nat.succ_lt_succ hj) u (Nat.succ_lt_succ hij) h1 h2
      have hnot : s ∉ xs.filterMap Sum.getLeft? := by
        intro hmem
        rw [List.mem_filterMap] at hmem
        rcases hmem with ⟨y, hy_mem, hy_eq⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy_mem
        have hy_s : xs[j]'hj = Sum.inl s := by cases hy : xs[j]'hj <;> simp_all
        exact hnodup 0 (j + 1) (by simp) (by simpa using Nat.succ_lt_succ hj) s
          (Nat.succ_pos j) rfl hy_s
      have hstep :
          (Sum.inl s :: xs).filterMap Sum.getLeft? = s :: xs.filterMap Sum.getLeft? := rfl
      rw [hstep, List.nodup_cons]
      exact ⟨hnot, htail⟩

private lemma countP_isLeft_le_card [Finite S] (l : List (S ⊕ D))
    (hnodup : ∀ (i j : ℕ) (hi : i < l.length) (hj : j < l.length) (s : S),
      i < j → l[i]'hi = Sum.inl s → l[j]'hj ≠ Sum.inl s) :
    l.countP Sum.isLeft ≤ Nat.card S := by
  classical
  let lefts : List S := l.filterMap Sum.getLeft?
  let _ : Fintype S := Fintype.ofFinite S
  calc l.countP Sum.isLeft
      = lefts.length := (length_filterMap_getLeft l).symm
    _ = lefts.toFinset.card := (List.toFinset_card_of_nodup (nodup_filterMap_getLeft l hnodup)).symm
    _ ≤ Fintype.card S := Finset.card_le_univ _
    _ = Nat.card S := (Nat.card_eq_fintype_card (α := S)).symm

private lemma getElem_eq_of_eq {α : Type*} (l : List α) {a b : ℕ}
    (ha : a < l.length) (hb : b < l.length) (hab : a = b) : l[a]'ha = l[b]'hb := by
  subst hab; rfl

private lemma spoilerCount_le_card_of_winning [Finite S]
    {step : SetRel (S ⊕ D) (S ⊕ D)} {π : S → S ⊕ D} {c₀ : S ⊕ D}
    (hwin : IsWinningSpoilerStrategyFrom step π c₀)
    {h : S ⊕ D} {t : List (S ⊕ D)} (hh : h = c₀)
    (hleg : (Play.fin h t).IsLegal step) (hcons : (Play.fin h t).ConsistentWithS π) :
    (Play.fin h t).spoilerCount ≤ Nat.card S := by
  rw [Play.spoilerCount_fin]
  apply countP_isLeft_le_card
  intro i j hi hj s hij hli hlj
  let p := j - i
  have hp_pos : 0 < p := Nat.sub_pos_of_lt hij
  let f : ℕ → S ⊕ D := fun n ↦
    if hn : n ≤ i then (h :: t)[n]'(by omega)
    else (h :: t)[i + (n - i) % p]'(by
      have hmod : (n - i) % p < p := Nat.mod_lt _ hp_pos
      omega)
  have hf0 : f 0 = c₀ := by
    have hi0 : 0 ≤ i := Nat.zero_le i
    simp [f, hi0, hh]
  have hf_step : ∀ n : ℕ, (f n, f (n + 1)) ∈ step ∧ ∀ u : S, f n = Sum.inl u → f (n + 1) = π u := by
    intro n
    have hchain := List.isChain_iff_getElem.mp hleg
    by_cases hlt : n < i
    · have hn1 : n ≤ i := Nat.le_of_lt hlt
      have hn2 : n + 1 ≤ i := hlt
      have hfn : f n = (h :: t)[n]'(by omega) := by simp [f, hn1]
      have hfn1 : f (n + 1) = (h :: t)[n + 1]'(by omega) := by simp [f, hn2]
      rw [hfn, hfn1]
      exact ⟨hchain n (by omega), fun u hu ↦
        (Play.consistentWithS_fin_iff.mp hcons) n (by omega) u hu⟩
    · have hin : i ≤ n := Nat.le_of_not_lt hlt
      let r := (n - i) % p
      have hr : r < p := Nat.mod_lt _ hp_pos
      have hfn : f n = (h :: t)[i + r]'(by omega) := by
        by_cases hni : n = i
        · subst hni; simp [f, r]
        · have hnot : ¬ n ≤ i := by omega
          simp [f, hnot, r]
      have hir_lt : i + r + 1 < (h :: t).length := by omega
      have hstep_loc := hchain (i + r) hir_lt
      have hcons_loc := (Play.consistentWithS_fin_iff.mp hcons) (i + r) hir_lt
      have hfn1 : f (n + 1) = (h :: t)[i + r + 1]'hir_lt := by
        have hnot1 : ¬ (n + 1 ≤ i) := by omega
        have hadd : n + 1 - i = p * ((n - i) / p) + (r + 1) := by
          have hdiv := Nat.div_add_mod (n - i) p
          omega
        by_cases hr1 : r + 1 < p
        · have hmod1 : (n + 1 - i) % p = r + 1 := by
            rw [hadd, Nat.mul_add_mod, Nat.mod_eq_of_lt hr1]
          simp [f, hnot1, hmod1, Nat.add_assoc]
        · have hrp : r + 1 = p := by omega
          have hmul : n + 1 - i = p * ((n - i) / p + 1) := by
            rw [hadd, hrp, Nat.mul_add, Nat.mul_one]
          have hmod1 : (n + 1 - i) % p = 0 := by rw [hmul, Nat.mul_mod_right]
          have hj_eq : i + r + 1 = j := by omega
          have hli_eq : (h :: t)[i]'hi = (h :: t)[j]'hj := hli.trans hlj.symm
          have hidx_eq : (h :: t)[j]'hj = (h :: t)[i + r + 1]'hir_lt :=
            getElem_eq_of_eq (h :: t) hj hir_lt hj_eq.symm
          calc f (n + 1) = (h :: t)[i]'hi := by simp [f, hnot1, hmod1]
            _ = (h :: t)[j]'hj := hli_eq
            _ = (h :: t)[i + r + 1]'hir_lt := hidx_eq
      rw [hfn, hfn1]
      exact ⟨hstep_loc, hcons_loc⟩
  exact hwin (.inf f) hf0 (Play.isLegal_inf_iff.mpr fun n ↦ (hf_step n).1)
    (Play.isMaximal_inf step f) (Play.consistentWithS_inf_iff.mpr fun n ↦ (hf_step n).2)

/-- **Constructive finite-state bound**: when `Finite S`, any Spoiler winning strategy from `c₀`
visits each Spoiler state at most once along every legal play, so every legal maximal play from
`c₀` consistent with `π` has `spoilerCount ≤ Nat.card S` (without invoking König's lemma). -/
theorem IsWinningSpoilerStrategyFrom.spoilerCount_le_card [Finite S]
    {step : SetRel (S ⊕ D) (S ⊕ D)} {π : S → S ⊕ D} {c₀ : S ⊕ D}
    (hwin : IsWinningSpoilerStrategyFrom step π c₀)
    {σ : Play S D} (hhead : σ.head = c₀) (hleg : σ.IsLegal step)
    (hcons : σ.ConsistentWithS π) : σ.spoilerCount ≤ Nat.card S := by
  cases σ with
  | fin h t => exact spoilerCount_le_card_of_winning hwin hhead hleg hcons
  | inf f => simp

/-- Under `[Finite S]`, every Spoiler-winning alternating-game state belongs to
`boundedAltWinningRegionS stepS stepD (Nat.card S)`. -/
theorem boundedAltWinningRegionS_of_finite [Finite S]
    (stepS : SetRel S D) (stepD : SetRel D S) :
    winningRegionS (altGameStep stepS stepD) ⊆
      boundedAltWinningRegionS stepS stepD (Nat.card S) := by
  intro s ⟨π, hleg, hwin⟩
  refine ⟨π, hleg, hwin, fun σ hhead hσ_leg _ hcons ↦ ?_⟩
  exact hwin.spoilerCount_le_card hhead hσ_leg hcons

/-- On a finite Spoiler state space `S`, Spoiler's alternating-game winning region coincides with
the explicit bounded region at depth `Nat.card S`. -/
theorem winningRegionS_altGame_eq_bounded_of_finite [Finite S]
    (stepS : SetRel S D) (stepD : SetRel D S) :
    winningRegionS (altGameStep stepS stepD) =
      boundedAltWinningRegionS stepS stepD (Nat.card S) := by
  apply le_antisymm (boundedAltWinningRegionS_of_finite stepS stepD)
  intro s ⟨π, hleg, hwin, _⟩
  exact ⟨π, hleg, hwin⟩

/-- On finite types `S₁` and `S₂`, Spoiler's two-step winning region coincides with the explicit
bounded region at depth `Nat.card (S₁ ⊕ S₂)`. -/
theorem twoStepWinningRegionS_eq_bounded_of_finite {S₁ : Type u} {S₂ : Type w}
    [Finite S₁] [Finite S₂]
    (stepS₁ : SetRel S₁ D) (stepD : SetRel D S₂) (stepS₂ : SetRel S₂ S₁) :
    twoStepWinningRegionS stepS₁ stepD stepS₂ =
      boundedTwoStepWinningRegionS stepS₁ stepD stepS₂ (Nat.card (S₁ ⊕ S₂)) := by
  apply le_antisymm
  · intro s₁ ⟨π, hleg, hwin⟩
    exact ⟨π, hleg, hwin, fun σ hhead hσ_leg _ hcons ↦ hwin.spoilerCount_le_card hhead hσ_leg hcons⟩
  · intro s₁ ⟨π, hleg, hwin, _⟩
    exact ⟨π, hleg, hwin⟩

private def unbdTail : ℕ → List (ℕ ⊕ Option ℕ)
  | 0 => [Sum.inr (some 0)]
  | k + 1 => Sum.inr (some (k + 1)) :: Sum.inl (k + 1) :: unbdTail k

/-- **Sharpness of finite Duplicator branching**: without `IsDuplicatorImageFinite`, there exists
an alternating reachability game and a Spoiler-winning state `s₀` that lies outside
`boundedAltWinningRegionS stepS stepD n` for every `n : ℕ`. -/
theorem exists_winningRegionS_not_bounded :
    ∃ (S D : Type) (_ : Nontrivial S) (_ : Nontrivial D) (stepS : SetRel S D) (stepD : SetRel D S)
      (s₀ : S), s₀ ∈ winningRegionS (altGameStep stepS stepD) ∧
        ∀ n : ℕ, s₀ ∉ boundedAltWinningRegionS stepS stepD n := by
  let stepS : SetRel ℕ (Option ℕ) :=
    {p | (p.1 = 0 ∧ p.2 = none) ∨ ∃ k : ℕ, p.1 = k + 1 ∧ p.2 = some k}
  let stepD : SetRel (Option ℕ) ℕ :=
    {p | (p.1 = none ∧ 1 ≤ p.2) ∨ ∃ k : ℕ, p.1 = some (k + 1) ∧ p.2 = k + 1}
  let π₀ : ℕ → ℕ ⊕ Option ℕ := fun
    | 0 => Sum.inr none
    | k + 1 => Sum.inr (some k)
  have hπ_uniq : ∀ s c', (Sum.inl s, c') ∈ altGameStep stepS stepD → c' = π₀ s := by
    intro s c' hc'
    cases c' with
    | inl _ => exact False.elim hc'
    | inr d => rcases hc' with ⟨rfl, rfl⟩ | ⟨k, rfl, rfl⟩ <;> rfl
  have hwin0 : 0 ∈ winningRegionS (altGameStep stepS stepD) := by
    rw [winningRegionS_altGame_eq_lfp]
    refine OrderHom.le_lfp _ (a := ({0} : Set ℕ)) (fun W hW ↦ ?_) (rfl : (0 : ℕ) = 0)
    have hsucc : ∀ k : ℕ, k + 1 ∈ W := by
      intro k
      induction k with
      | zero =>
        apply hW
        refine ⟨some 0, Or.inr ⟨0, rfl, rfl⟩, fun s hs ↦ ?_⟩
        rcases hs with ⟨h1, _⟩ | ⟨m, h1, _⟩ <;> cases h1
      | succ k ih =>
        apply hW
        refine ⟨some (k + 1), Or.inr ⟨k + 1, rfl, rfl⟩, fun s hs ↦ ?_⟩
        rcases hs with ⟨h1, _⟩ | ⟨m, h1, rfl⟩
        · cases h1
        · cases h1; exact ih
    refine Set.singleton_subset_iff.mpr (hW ⟨none, Or.inl ⟨rfl, rfl⟩, fun s hs ↦ ?_⟩)
    rcases hs with ⟨_, hge⟩ | ⟨m, h1, _⟩
    · obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
      exact hsucc k
    · cases h1
  refine ⟨ℕ, Option ℕ, inferInstance, inferInstance, stepS, stepD, 0, hwin0, ?_⟩
  intro n ⟨π', hleg', _, hbd⟩
  have hπ_eq : ∀ s, (∃ c', (Sum.inl s, c') ∈ altGameStep stepS stepD) → π' s = π₀ s :=
    fun s hex ↦ hπ_uniq s (π' s) (hleg' s hex)
  have htail_len : ∀ k, (unbdTail k).countP Sum.isLeft = k := by
    intro k
    induction k with
    | zero => simp [unbdTail]
    | succ k ih =>
      simp only [unbdTail, List.countP_cons, Sum.isLeft_inr, Sum.isLeft_inl, Bool.false_eq_true,
        ↓reduceIte, ih]
  have htail_leg : ∀ k, (Play.fin (Sum.inl (k + 1)) (unbdTail k)).IsLegal
      (altGameStep stepS stepD) := by
    intro k
    induction k with
    | zero =>
      simp only [unbdTail, Play.isLegal_fin_iff, List.isChain_cons_cons, List.isChain_singleton,
        and_true]
      exact Or.inr ⟨0, rfl, rfl⟩
    | succ k ih =>
      simp only [unbdTail, Play.isLegal_fin_iff, List.isChain_cons_cons] at ih ⊢
      exact ⟨Or.inr ⟨k + 1, rfl, rfl⟩, Or.inr ⟨k, rfl, rfl⟩, ih⟩
  have htail_last : ∀ k, Play.finLast (Sum.inl (k + 1)) (unbdTail k) = Sum.inr (some 0) := by
    intro k
    induction k with
    | zero => simp [unbdTail]
    | succ k ih => simpa [unbdTail] using ih
  have htail_max : ∀ k, (Play.fin (Sum.inl (k + 1)) (unbdTail k)).IsMaximal
      (altGameStep stepS stepD) := by
    intro k
    rw [Play.isMaximal_fin_iff, htail_last k]
    rintro (s | d) h
    · rcases h with ⟨h1, _⟩ | ⟨m, h1, _⟩ <;> cases h1
    · exact False.elim h
  have htail_cons : ∀ k, (Play.fin (Sum.inl (k + 1)) (unbdTail k)).ConsistentWithS π' := by
    intro k
    induction k with
    | zero =>
      rw [Play.consistentWithS_fin_iff]
      intro i hi s hs
      have hi0 : i = 0 := by simp [unbdTail] at hi; omega
      subst hi0
      have hs1 : s = 1 := by simpa using hs.symm
      subst hs1
      have h1 := hπ_eq 1 ⟨Sum.inr (some 0), Or.inr ⟨0, rfl, rfl⟩⟩
      simpa [unbdTail, π₀] using h1.symm
    | succ k ih =>
      let σk := Play.fin (Sum.inl (k + 1)) (unbdTail k)
      have h1 : (σk.cons (Sum.inr (some (k + 1)))).ConsistentWithS π' :=
        Play.consistentWithS_cons_iff.mpr ⟨(fun _ h ↦ nomatch h), ih⟩
      have h2 :
          ((σk.cons (Sum.inr (some (k + 1)))).cons (Sum.inl (k + 2))).ConsistentWithS π' :=
        Play.consistentWithS_cons_iff.mpr ⟨(fun s hs ↦ by
          rw [Play.head_cons]
          cases hs
          exact (hπ_eq (k + 2) ⟨Sum.inr (some (k + 1)), Or.inr ⟨k + 1, rfl, rfl⟩⟩).symm), h1⟩
      dsimp only [σk] at h2
      rw [Play.cons_fin, Play.cons_fin] at h2
      exact h2
  let σ₁ := (Play.fin (Sum.inl (n + 1)) (unbdTail n)).cons (Sum.inr none)
  let σ := σ₁.cons (Sum.inl 0)
  have hσ_leg : σ.IsLegal (altGameStep stepS stepD) :=
    Play.isLegal_cons_iff.mpr ⟨Or.inl ⟨rfl, rfl⟩,
      Play.isLegal_cons_iff.mpr ⟨Or.inl ⟨rfl, by omega⟩, htail_leg n⟩⟩
  have hσ_max : σ.IsMaximal (altGameStep stepS stepD) := by
    simpa [σ, σ₁] using htail_max n
  have hσ_cons : σ.ConsistentWithS π' := by
    have h1 : σ₁.ConsistentWithS π' :=
      Play.consistentWithS_cons_iff.mpr ⟨(fun _ h ↦ nomatch h), htail_cons n⟩
    dsimp only [σ]
    exact Play.consistentWithS_cons_iff.mpr ⟨(fun s hs ↦ by
      rw [Play.head_cons]
      cases hs
      exact (hπ_eq 0 ⟨Sum.inr none, Or.inl ⟨rfl, rfl⟩⟩).symm), h1⟩
  have hle := hbd σ (Play.head_cons _ _) hσ_leg hσ_max hσ_cons
  change (Play.fin (Sum.inl 0) (Sum.inr none :: Sum.inl (n + 1) :: unbdTail n)).spoilerCount ≤ n
    at hle
  simp only [Play.spoilerCount_fin, List.countP_cons, Sum.isLeft_inl, Sum.isLeft_inr,
    Bool.false_eq_true, ↓reduceIte, htail_len n] at hle
  omega

end ReachabilityGame

end BoundedReachabilityGames
