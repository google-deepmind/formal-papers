module

public import PaperLib.Computability.Automata.ParityGame.Determinacy
public import PaperLib.Computability.Automata.ParityGame.ParityAutomaton
public import Mathlib.Data.Fintype.Prod

import Mathlib.Basic.Finite.Prod
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Finite-Memory Determinacy, Decidability, and Complexity of Product Parity Games

This module combines Zielonka's positional determinacy and complexity bounds (`Determinacy`) with
the synchronized deterministic parity automaton reduction (`ParityAutomaton`) to establish
finite-arena `ω`-regular determinacy, finite-memory strategy sufficiency via positional product
strategies on `V × Q`, computable `Decidable` procedures for automaton-recognized infinite-play
objectives, and parameterized exponential step bounds for Zielonka's solver on
`TurnArena.edgeProductParityGame` and `TurnArena.productParityGame`.

## Main declarations

* `TurnArena.winsObjectiveFrom_or_opp_of_dpa`, `TurnArena.winsObjectiveFrom_or_opp_of_dpa_product`:
  finite-arena `ω`-regular determinacy on transition-labeled and vertex-labeled sink-free arenas.
* `TurnArena.winsObjectiveFrom_eve_iff_exists_positional_product`,
  `TurnArena.winsObjectiveFrom_adam_iff_exists_positional_product`,
  `TurnArena.winsObjectiveFrom_eve_iff_exists_positional_product_label`,
  `TurnArena.winsObjectiveFrom_adam_iff_exists_positional_product_label`:
  finite-memory strategy sufficiency with memory `Q`, extracting a positional product strategy on
  `V × Q` whose `projProductStrategy` wins on `A`.
* `TurnArena.decidableWinsObjectiveFromOfDPA`, `TurnArena.decidableWinsObjectiveFromOfDPALabel`:
  computable decision procedures for `TurnArena.WinsObjectiveFrom .eve Obj v₀`.
* `TurnArena.zielonkaSteps_edgeProductParityGame_le`,
  `TurnArena.zielonkaSteps_edgeProductParityGame_le_of_priority_lt`,
  `TurnArena.zielonkaSteps_productParityGame_le`,
  `TurnArena.zielonkaSteps_productParityGame_le_of_priority_lt`:
  parameterized `(Fintype.card V * Fintype.card Q + 1) ^ (k + 2)` operation bounds on Zielonka's
  solver for synchronized product parity games.
* `TurnArena.exists_winsObjectiveFrom_not_positional`:
  nontrivial finite sink-free `Bool` arena and `2`-state `DeterministicParityAutomaton Bool Bool`
  objective won via a positional product strategy on `Bool × Bool` for which no memoryless arena
  strategy on `Bool` is winning.

## References

* Michaël Cadilhac, Guillermo A. Pérez, *Acacia-Bonsai: A Modern Implementation of Downset-Based
  LTL Realizability*, arXiv:2204.06079 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace TurnArena

section DeterminacyAndFiniteMemory

variable {V α Q : Type*}

/-- Finite-arena `ω`-regular determinacy on transition-labeled arenas: on any finite sink-free arena
`A` and finite-state deterministic parity automaton `M`, from every initial vertex `v₀ : V` either
Eve wins `Obj` or Adam wins the complementary objective `fun play ↦ ¬ Obj play`. -/
theorem winsObjectiveFrom_or_opp_of_dpa [Finite V] [Finite Q] {A : TurnArena V} (hA : A.IsSinkFree)
    (edgeLabel : V → V → α) (M : DeterministicParityAutomaton α Q) {Obj : (ℕ → V) → Prop}
    (hObj : ∀ play : ℕ → V, A.IsPlay play →
      (Obj play ↔ M.Accepts (fun n ↦ edgeLabel (play n) (play (n + 1)))))
    (v₀ : V) :
    A.WinsObjectiveFrom .eve Obj v₀ ∨ A.WinsObjectiveFrom .adam (fun play ↦ ¬ Obj play) v₀ := by
  rw [A.winsObjectiveFrom_eve_iff_eveWinsFrom_edgeProductParityGame edgeLabel M hObj v₀,
    A.winsObjectiveFrom_adam_iff_adamWinsFrom_edgeProductParityGame edgeLabel M hObj v₀]
  have hSinkP := A.isSinkFree_edgeProductParityGame hA edgeLabel M
  by_cases hE : (A.edgeProductParityGame edgeLabel M).EveWinsFrom (v₀, M.init)
  · exact Or.inl hE
  · exact Or.inr ((ParityGame.eveWinsFrom_iff_not_adamWinsFrom_of_finite hSinkP _).not_left.mp hE)

/-- Finite-arena `ω`-regular determinacy on vertex-labeled arenas (`label : V → α`): on any finite
sink-free arena `A` and finite-state deterministic parity automaton `M`, from every `v₀ : V` either
Eve wins `Obj` or Adam wins `fun play ↦ ¬ Obj play`. -/
theorem winsObjectiveFrom_or_opp_of_dpa_product [Finite V] [Finite Q] {A : TurnArena V}
    (hA : A.IsSinkFree) (label : V → α) (M : DeterministicParityAutomaton α Q)
    {Obj : (ℕ → V) → Prop}
    (hObj : ∀ play : ℕ → V, A.IsPlay play → (Obj play ↔ M.Accepts (fun n ↦ label (play n))))
    (v₀ : V) :
    A.WinsObjectiveFrom .eve Obj v₀ ∨ A.WinsObjectiveFrom .adam (fun play ↦ ¬ Obj play) v₀ :=
  A.winsObjectiveFrom_or_opp_of_dpa hA (fun u _ ↦ label u) M hObj v₀

/-- Finite-memory strategy sufficiency for Eve on transition-labeled arenas: on a finite sink-free
arena `A` with a finite-state deterministic parity automaton `M`, Eve wins `Obj` from `v₀` via a
general strategy iff there exists a positional strategy `f : PositionalStrategy (V × Q)` winning
`A.edgeProductParityGame edgeLabel M` from `(v₀, M.init)` whose projection
`projProductStrategy edgeLabel M f.toStrategy` wins `Obj` from `v₀`. -/
theorem winsObjectiveFrom_eve_iff_exists_positional_product [Finite V] [Finite Q]
    {A : TurnArena V} (hA : A.IsSinkFree) (edgeLabel : V → V → α)
    (M : DeterministicParityAutomaton α Q) {Obj : (ℕ → V) → Prop}
    (hObj : ∀ play : ℕ → V, A.IsPlay play →
      (Obj play ↔ M.Accepts (fun n ↦ edgeLabel (play n) (play (n + 1)))))
    (v₀ : V) :
    A.WinsObjectiveFrom .eve Obj v₀ ↔
      ∃ f : PositionalStrategy (V × Q),
        (A.edgeProductParityGame edgeLabel M).IsWinningPositionalStrategyFrom .eve f (v₀, M.init) ∧
          A.IsWinningObjectiveStrategyFrom .eve Obj
            (projProductStrategy edgeLabel M f.toStrategy) v₀ := by
  have hSinkP := A.isSinkFree_edgeProductParityGame hA edgeLabel M
  refine ⟨fun hWin ↦ ?_, fun ⟨_, _, hObjWin⟩ ↦ ⟨_, hObjWin⟩⟩
  have hEveP :=
    (A.winsObjectiveFrom_eve_iff_eveWinsFrom_edgeProductParityGame edgeLabel M hObj v₀).mp hWin
  obtain ⟨f, hf⟩ :=
    (ParityGame.eveWinsFrom_iff_eveWinsPositionallyFrom_of_finite hSinkP (v₀, M.init)).mp hEveP
  exact ⟨f, hf, A.isWinningObjectiveStrategyFrom_projProductStrategy hObj hf.isWinningStrategyFrom⟩

/-- Dual finite-memory strategy sufficiency for Adam on transition-labeled arenas: on a finite
sink-free arena `A` with a finite-state deterministic parity automaton `M`, Adam wins
`fun play ↦ ¬ Obj play` from `v₀` via a general strategy iff there exists a positional strategy
`g : PositionalStrategy (V × Q)` winning `A.edgeProductParityGame edgeLabel M` for Adam from
`(v₀, M.init)` whose projection `projProductStrategy edgeLabel M g.toStrategy` wins
`fun play ↦ ¬ Obj play` from `v₀`. -/
theorem winsObjectiveFrom_adam_iff_exists_positional_product [Finite V] [Finite Q]
    {A : TurnArena V} (hA : A.IsSinkFree) (edgeLabel : V → V → α)
    (M : DeterministicParityAutomaton α Q) {Obj : (ℕ → V) → Prop}
    (hObj : ∀ play : ℕ → V, A.IsPlay play →
      (Obj play ↔ M.Accepts (fun n ↦ edgeLabel (play n) (play (n + 1)))))
    (v₀ : V) :
    A.WinsObjectiveFrom .adam (fun play ↦ ¬ Obj play) v₀ ↔
      ∃ g : PositionalStrategy (V × Q),
        (A.edgeProductParityGame edgeLabel M).IsWinningPositionalStrategyFrom .adam g (v₀, M.init) ∧
          A.IsWinningObjectiveStrategyFrom .adam (fun play ↦ ¬ Obj play)
            (projProductStrategy edgeLabel M g.toStrategy) v₀ := by
  have hSinkP := A.isSinkFree_edgeProductParityGame hA edgeLabel M
  refine ⟨fun hWin ↦ ?_, fun ⟨_, _, hObjWin⟩ ↦ ⟨_, hObjWin⟩⟩
  have hAdamP :=
    (A.winsObjectiveFrom_adam_iff_adamWinsFrom_edgeProductParityGame edgeLabel M hObj v₀).mp hWin
  obtain ⟨g, hg⟩ :=
    (ParityGame.adamWinsFrom_iff_adamWinsPositionallyFrom_of_finite hSinkP (v₀, M.init)).mp hAdamP
  exact ⟨g, hg,
    A.isWinningObjectiveStrategyFrom_adam_projProductStrategy hObj hg.isWinningStrategyFrom⟩

/-- Finite-memory strategy sufficiency for Eve on vertex-labeled arenas (`label : V → α`): Eve wins
`Obj` from `v₀` iff there exists a positional strategy `f` on `A.productParityGame label M` from
`(v₀, M.init)` whose projection wins `Obj` from `v₀`. -/
theorem winsObjectiveFrom_eve_iff_exists_positional_product_label [Finite V] [Finite Q]
    {A : TurnArena V} (hA : A.IsSinkFree) (label : V → α) (M : DeterministicParityAutomaton α Q)
    {Obj : (ℕ → V) → Prop}
    (hObj : ∀ play : ℕ → V, A.IsPlay play → (Obj play ↔ M.Accepts (fun n ↦ label (play n))))
    (v₀ : V) :
    A.WinsObjectiveFrom .eve Obj v₀ ↔
      ∃ f : PositionalStrategy (V × Q),
        (A.productParityGame label M).IsWinningPositionalStrategyFrom .eve f (v₀, M.init) ∧
          A.IsWinningObjectiveStrategyFrom .eve Obj
            (projProductStrategy (fun u _ ↦ label u) M f.toStrategy) v₀ := by
  rw [A.productParityGame_def]
  exact A.winsObjectiveFrom_eve_iff_exists_positional_product hA (fun u _ ↦ label u) M hObj v₀

/-- Dual finite-memory strategy sufficiency for Adam on vertex-labeled arenas (`label : V → α`). -/
theorem winsObjectiveFrom_adam_iff_exists_positional_product_label [Finite V] [Finite Q]
    {A : TurnArena V} (hA : A.IsSinkFree) (label : V → α) (M : DeterministicParityAutomaton α Q)
    {Obj : (ℕ → V) → Prop}
    (hObj : ∀ play : ℕ → V, A.IsPlay play → (Obj play ↔ M.Accepts (fun n ↦ label (play n))))
    (v₀ : V) :
    A.WinsObjectiveFrom .adam (fun play ↦ ¬ Obj play) v₀ ↔
      ∃ g : PositionalStrategy (V × Q),
        (A.productParityGame label M).IsWinningPositionalStrategyFrom .adam g (v₀, M.init) ∧
          A.IsWinningObjectiveStrategyFrom .adam (fun play ↦ ¬ Obj play)
            (projProductStrategy (fun u _ ↦ label u) M g.toStrategy) v₀ := by
  rw [A.productParityGame_def]
  exact A.winsObjectiveFrom_adam_iff_exists_positional_product hA (fun u _ ↦ label u) M hObj v₀

end DeterminacyAndFiniteMemory

section DecidabilityAndComplexity

variable {V α Q : Type*}

/-- Computable decision procedure for `A.WinsObjectiveFrom .eve Obj v₀` on a finite sink-free
transition-labeled arena when `Obj` is recognized by a finite deterministic parity automaton `M`. -/
@[instance_reducible]
def decidableWinsObjectiveFromOfDPA [Fintype V] [DecidableEq V] [Fintype Q] [DecidableEq Q]
    {A : TurnArena V} [DecidableRel fun u v ↦ v ∈ A.succs u] (hA : A.IsSinkFree)
    (edgeLabel : V → V → α) (M : DeterministicParityAutomaton α Q) {Obj : (ℕ → V) → Prop}
    (hObj : ∀ play : ℕ → V, A.IsPlay play →
      (Obj play ↔ M.Accepts (fun n ↦ edgeLabel (play n) (play (n + 1)))))
    (v₀ : V) : Decidable (A.WinsObjectiveFrom .eve Obj v₀) :=
  @decidable_of_iff _ _
    (A.winsObjectiveFrom_eve_iff_eveWinsFrom_edgeProductParityGame edgeLabel M hObj v₀).symm
    ((A.edgeProductParityGame edgeLabel M).decidableEveWinsFrom
      (A.isSinkFree_edgeProductParityGame hA edgeLabel M) (v₀, M.init))

/-- Computable decision procedure for `A.WinsObjectiveFrom .eve Obj v₀` on a finite sink-free
vertex-labeled arena (`label : V → α`) when `Obj` is recognized by a finite deterministic parity
automaton `M`. -/
@[instance_reducible]
def decidableWinsObjectiveFromOfDPALabel [Fintype V] [DecidableEq V] [Fintype Q] [DecidableEq Q]
    {A : TurnArena V} [DecidableRel fun u v ↦ v ∈ A.succs u] (hA : A.IsSinkFree)
    (label : V → α) (M : DeterministicParityAutomaton α Q) {Obj : (ℕ → V) → Prop}
    (hObj : ∀ play : ℕ → V, A.IsPlay play → (Obj play ↔ M.Accepts (fun n ↦ label (play n))))
    (v₀ : V) : Decidable (A.WinsObjectiveFrom .eve Obj v₀) :=
  A.decidableWinsObjectiveFromOfDPA hA (fun u _ ↦ label u) M hObj v₀

/-- Zielonka solver step bound on `A.edgeProductParityGame edgeLabel M`: at most
`(Fintype.card V * Fintype.card Q + 1) ^ (k + 2)` steps, where
`k = ((Finset.univ : Finset Q).image M.priority).card` is the number of distinct priorities of
`M`. -/
theorem zielonkaSteps_edgeProductParityGame_le [Fintype V] [DecidableEq V] [Fintype Q]
    [DecidableEq Q] (A : TurnArena V) [DecidableRel fun u v ↦ v ∈ A.succs u]
    (edgeLabel : V → V → α) (M : DeterministicParityAutomaton α Q) :
    (A.edgeProductParityGame edgeLabel M).zielonkaSteps Finset.univ ≤
      (Fintype.card V * Fintype.card Q + 1) ^
        (((Finset.univ : Finset Q).image M.priority).card + 2) := by
  have h1 := (A.edgeProductParityGame edgeLabel M).zielonkaSteps_le Finset.univ
  have hcard : (Finset.univ : Finset (V × Q)).card = Fintype.card V * Fintype.card Q := by
    rw [Finset.card_univ, Fintype.card_prod]
  have hsub : (Finset.univ : Finset (V × Q)).image
      (A.edgeProductParityGame edgeLabel M).priority ⊆
      (Finset.univ : Finset Q).image M.priority := fun c hc ↦ by
    obtain ⟨pq, _, rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_image_of_mem M.priority (Finset.mem_univ pq.2)
  rw [hcard] at h1
  exact le_trans h1
    (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.add_le_add_right (Finset.card_le_card hsub) 2))

/-- Priority-range bound on Zielonka's solver for `A.edgeProductParityGame edgeLabel M`: if
`M.priority q < d` for all `q : Q`, then solving the product parity game takes at most
`(Fintype.card V * Fintype.card Q + 1) ^ (d + 2)` steps. -/
theorem zielonkaSteps_edgeProductParityGame_le_of_priority_lt [Fintype V] [DecidableEq V]
    [Fintype Q] [DecidableEq Q] (A : TurnArena V) [DecidableRel fun u v ↦ v ∈ A.succs u]
    (edgeLabel : V → V → α) (M : DeterministicParityAutomaton α Q) {d : ℕ}
    (hd : ∀ q : Q, M.priority q < d) :
    (A.edgeProductParityGame edgeLabel M).zielonkaSteps Finset.univ ≤
      (Fintype.card V * Fintype.card Q + 1) ^ (d + 2) := by
  have h1 := (A.edgeProductParityGame edgeLabel M).zielonkaSteps_le_of_priority_lt
    Finset.univ (d := d) fun pq _ ↦ hd pq.2
  rwa [Finset.card_univ, Fintype.card_prod] at h1

/-- Zielonka solver step bound on `A.productParityGame label M`. -/
theorem zielonkaSteps_productParityGame_le [Fintype V] [DecidableEq V] [Fintype Q]
    [DecidableEq Q] (A : TurnArena V) [DecidableRel fun u v ↦ v ∈ A.succs u]
    (label : V → α) (M : DeterministicParityAutomaton α Q) :
    (A.productParityGame label M).zielonkaSteps Finset.univ ≤
      (Fintype.card V * Fintype.card Q + 1) ^
        (((Finset.univ : Finset Q).image M.priority).card + 2) :=
  A.zielonkaSteps_edgeProductParityGame_le (fun u _ ↦ label u) M

/-- Priority-range bound on Zielonka's solver for `A.productParityGame label M`. -/
theorem zielonkaSteps_productParityGame_le_of_priority_lt [Fintype V] [DecidableEq V]
    [Fintype Q] [DecidableEq Q] (A : TurnArena V) [DecidableRel fun u v ↦ v ∈ A.succs u]
    (label : V → α) (M : DeterministicParityAutomaton α Q) {d : ℕ}
    (hd : ∀ q : Q, M.priority q < d) :
    (A.productParityGame label M).zielonkaSteps Finset.univ ≤
      (Fintype.card V * Fintype.card Q + 1) ^ (d + 2) :=
  A.zielonkaSteps_edgeProductParityGame_le_of_priority_lt (fun u _ ↦ label u) M hd

end DecidabilityAndComplexity

section NonPositionalMemoryWitness

private def fullBoolArena : TurnArena Bool := ⟨fun _ ↦ .eve, fun _ ↦ Set.univ⟩

private lemma isSinkFree_fullBoolArena : fullBoolArena.IsSinkFree := fun b ↦ ⟨b, trivial⟩

private def oddSelfLoopsDPA : DeterministicParityAutomaton Bool Bool :=
  ⟨false, bne, fun q ↦ if q then 2 else 1⟩

private def oddSelfLoopsObj (play : ℕ → Bool) : Prop :=
  oddSelfLoopsDPA.Accepts (fun n ↦ play n == play (n + 1))

private def oddSelfLoopsProdStrategy : PositionalStrategy (Bool × Bool) :=
  fun vq ↦ if vq.2 then (!vq.1, true) else (vq.1, true)

private lemma isWinningPositionalStrategyFrom_oddSelfLoopsProdStrategy :
    (fullBoolArena.edgeProductParityGame (· == ·) oddSelfLoopsDPA).IsWinningPositionalStrategyFrom
      .eve oddSelfLoopsProdStrategy (false, oddSelfLoopsDPA.init) := by
  refine ⟨fun ⟨v, q⟩ _ ↦ ?_, fun P hP0 hPlay hFol ↦ ?_⟩
  · rw [mem_edgeProductParityGame_succs_iff]; cases v <;> cases q <;> exact ⟨trivial, by decide⟩
  · rw [ParityGame.playerWinsPlay_eve_iff, eveWinsPlay_edgeProductParityGame_iff hP0 hPlay]
    let w : ℕ → Bool := fun k ↦ (P k).1 == (P (k + 1)).1
    have hq := snd_eq_run_of_isPlay_edgeProductParityGame hP0 hPlay
    have hrun_succ : ∀ k, oddSelfLoopsDPA.run w (k + 1) = true := fun k ↦ by
      rw [← hq (k + 1), hFol k rfl]; dsimp only [oddSelfLoopsProdStrategy]; cases (P k).2 <;> rfl
    have h2mem : 2 ∈ oddSelfLoopsDPA.infOftenPriorities w := by
      rw [DeterministicParityAutomaton.mem_infOftenPriorities_iff, Filter.frequently_atTop]
      exact fun m ↦ ⟨m + 1, by omega, by rw [hrun_succ m]; rfl⟩
    have hsub : oddSelfLoopsDPA.infOftenPriorities w ⊆ {2} := fun c hc ↦ by
      rw [DeterministicParityAutomaton.mem_infOftenPriorities_iff, Filter.frequently_atTop] at hc
      obtain ⟨k, hk, hkc⟩ := hc 1
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      rw [hrun_succ m] at hkc; exact Set.mem_singleton_iff.mpr hkc.symm
    have hInfEq : oddSelfLoopsDPA.infOftenPriorities w = {2} :=
      Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr h2mem)
    rw [DeterministicParityAutomaton.accepts_iff, DeterministicParityAutomaton.minInfPriority_def,
      hInfEq, csInf_singleton]
    exact ⟨⟨2, Set.mem_singleton 2⟩, ⟨1, rfl⟩⟩

private lemma not_accepts_oddSelfLoopsDPA_of_eventually_true {w : ℕ → Bool}
    (hw : ∀ k ≥ 1, w k = true) : ¬ oddSelfLoopsDPA.Accepts w := by
  rintro ⟨hne, hev⟩
  have h1mem : 1 ∈ oddSelfLoopsDPA.infOftenPriorities w := by
    rw [DeterministicParityAutomaton.mem_infOftenPriorities_iff, Filter.frequently_atTop]
    intro m
    by_cases h1 : oddSelfLoopsDPA.run w (m + 1) = false
    · exact ⟨m + 1, by omega, by rw [h1]; rfl⟩
    · refine ⟨m + 2, by omega, ?_⟩
      rw [DeterministicParityAutomaton.run_succ, Bool.eq_true_of_not_eq_false h1,
        hw (m + 1) (by omega)]
      rfl
  obtain ⟨q, hq⟩ := oddSelfLoopsDPA.infOftenPriorities_subset_range w (Nat.sInf_mem hne)
  have hle1 : oddSelfLoopsDPA.minInfPriority w ≤ 1 := Nat.sInf_le h1mem
  have hpos : 1 ≤ oddSelfLoopsDPA.minInfPriority w := by
    rw [DeterministicParityAutomaton.minInfPriority_def, ← hq]; cases q <;> decide
  rw [le_antisymm hle1 hpos] at hev
  exact Nat.not_even_one hev

private lemma not_isWinningObjectiveStrategyFrom_positional_fullBoolArena
    (g : PositionalStrategy Bool) :
    ¬ fullBoolArena.IsWinningObjectiveStrategyFrom .eve oddSelfLoopsObj g.toStrategy false := by
  rintro ⟨_, hwin⟩
  let play := fullBoolArena.jointPlay g.toStrategy g.toStrategy false
  have hPlay : fullBoolArena.IsPlay play :=
    fullBoolArena.isPlay_jointPlay (fun _ _ _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial) false
  have hFol := fullBoolArena.followsStrategy_eve_jointPlay g.toStrategy g.toStrategy false
  have hAcc : oddSelfLoopsObj play := hwin play rfl hPlay hFol
  have hstep : ∀ n, play (n + 1) = g (play n) := fun n ↦ hFol n rfl
  by_cases hg0 : g false = false
  · have hconst : ∀ n, play n = false := fun n ↦ by
      induction n with | zero => rfl | succ n ih => rw [hstep n, ih, hg0]
    exact not_accepts_oddSelfLoopsDPA_of_eventually_true
      (fun k _ ↦ by rw [hconst k, hconst (k + 1)]; rfl) hAcc
  · have hg0t : g false = true := Bool.eq_true_of_not_eq_false hg0
    by_cases hg1 : g true = true
    · have hconst1 : ∀ k ≥ 1, play k = true := fun k hk ↦ by
        obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        induction m with
        | zero => rw [hstep 0]; exact hg0t
        | succ m ih => rw [hstep (m + 1), ih (by omega), hg1]
      exact not_accepts_oddSelfLoopsDPA_of_eventually_true
        (fun k hk ↦ by rw [hconst1 k hk, hconst1 (k + 1) (by omega)]; rfl) hAcc
    · have hg1f : g true = false := Bool.eq_false_iff.mpr hg1
      have hne : ∀ k, (play k == play (k + 1)) = false := fun k ↦ by
        rw [hstep k]; cases play k <;> [rw [hg0t]; rw [hg1f]] <;> rfl
      have hrun : ∀ n, oddSelfLoopsDPA.run (fun k ↦ play k == play (k + 1)) n = false := fun n ↦ by
        induction n with
        | zero => rfl
        | succ n ih => rw [DeterministicParityAutomaton.run_succ, ih, hne n]; rfl
      rcases hAcc with ⟨hneInf, hev⟩
      have hmem := Nat.sInf_mem hneInf
      rw [DeterministicParityAutomaton.mem_infOftenPriorities_iff, Filter.frequently_atTop] at hmem
      obtain ⟨n, _, hn⟩ := hmem 0
      rw [hrun n] at hn
      have hp : oddSelfLoopsDPA.priority false = 1 := rfl
      rw [hp] at hn
      rw [DeterministicParityAutomaton.minInfPriority_def, ← hn] at hev
      exact Nat.not_even_one hev

/-- Nontrivial witness of genuine finite-memory dependence: there exist nontrivial finite types
`V = α = Q = Bool`, a sink-free arena `A : TurnArena V`, a `2`-state deterministic parity automaton
`M : DeterministicParityAutomaton α Q`, and a history-dependent objective `Obj` recognized by `M`
such that Eve wins `Obj` from `v₀` via the finite-memory projection of a positional product strategy
on `V × Q`, whereas no memoryless strategy `g : PositionalStrategy V` on `A` wins `Obj` from `v₀`.
-/
theorem exists_winsObjectiveFrom_not_positional :
    ∃ (V α Q : Type) (_ : Nontrivial V) (_ : Nontrivial α) (_ : Nontrivial Q)
      (_ : Fintype V) (_ : Fintype Q) (A : TurnArena V) (_ : A.IsSinkFree)
      (edgeLabel : V → V → α) (M : DeterministicParityAutomaton α Q)
      (Obj : (ℕ → V) → Prop) (v₀ : V) (f : PositionalStrategy (V × Q)),
      (∀ play : ℕ → V, A.IsPlay play →
        (Obj play ↔ M.Accepts (fun n ↦ edgeLabel (play n) (play (n + 1))))) ∧
      (A.edgeProductParityGame edgeLabel M).IsWinningPositionalStrategyFrom .eve f (v₀, M.init) ∧
      A.IsWinningObjectiveStrategyFrom .eve Obj
        (projProductStrategy edgeLabel M f.toStrategy) v₀ ∧
      ∀ g : PositionalStrategy V, ¬ A.IsWinningObjectiveStrategyFrom .eve Obj g.toStrategy v₀ :=
  ⟨Bool, Bool, Bool, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    fullBoolArena, isSinkFree_fullBoolArena, (· == ·), oddSelfLoopsDPA, oddSelfLoopsObj, false,
    oddSelfLoopsProdStrategy, fun _ _ ↦ Iff.rfl,
    isWinningPositionalStrategyFrom_oddSelfLoopsProdStrategy,
    fullBoolArena.isWinningObjectiveStrategyFrom_projProductStrategy (fun _ _ ↦ Iff.rfl)
      isWinningPositionalStrategyFrom_oddSelfLoopsProdStrategy.isWinningStrategyFrom,
    not_isWinningObjectiveStrategyFrom_positional_fullBoolArena⟩

end NonPositionalMemoryWitness

end TurnArena
