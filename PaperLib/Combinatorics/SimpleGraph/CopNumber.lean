module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.ENat.Lattice
import Mathlib.Tactic.FinCases

/-!
# Standard Cops and Robbers on Simple Graphs

This module develops the classical turn-based (robber-moves-first) Cops and Robbers pursuit game
on arbitrary (possibly infinite) simple graphs `G : SimpleGraph V`, supporting arbitrary (possibly
infinite) cop index types `ι`:

1. **Moves, cop transitions, and robber walks**:
   `SimpleGraph.IsStepOrStay`, `SimpleGraph.IsLegalCopStep`, `SimpleGraph.IsRobberWalk`, together
   with reflexivity, symmetry, sub-team restriction, and graph isomorphism invariance.
2. **Game predicates, causal strategies, and cop number**:
   Inductive capture `SimpleGraph.RobberFirstCaptures`, finite-horizon capture
   `SimpleGraph.RobberFirstCapturesIn`, causal cop strategies `SimpleGraph.CopStrategy`,
   `SimpleGraph.CopStrategy.Wins`, `SimpleGraph.IsWinningCopConfig`,
   `SimpleGraph.IsWinningCopSet`, `SimpleGraph.IsCopWin`, and `SimpleGraph.copNumber : ℕ∞`.
3. **Strategy equivalence**:
   On all simple graphs, every winning causal strategy yields a winning cop configuration
   (`SimpleGraph.CopStrategy.Wins.isWinningCopConfig`), and bounded-horizon capture for every
   robber start yields an explicit winning causal strategy
   (`SimpleGraph.exists_copStrategy_wins_of_forall_exists_in`). On locally finite graphs,
   inductive capture coincides with bounded-horizon capture
   (`SimpleGraph.robberFirstCaptures_iff_exists_in`) and with winning causal cop strategies
   (`SimpleGraph.isWinningCopConfig_iff_exists_copStrategy`).
4. **Structural bounds, evasion invariants, and witnesses**:
   Sub-team lifting along injective maps (`comp`), monotonicity in cop count, finite-graph bound
   `copNumber ≤ Nat.card V`, universal-vertex strategy (`SimpleGraph.copStrategyUniversal`,
   `SimpleGraph.copNumber_eq_one_of_universal`), time-indexed and stationary robber evasion
   invariants, isomorphism invariance (`SimpleGraph.Iso.copNumber_eq`), the triangle-free lower
   bound (`SimpleGraph.two_le_copNumber_of_triangleFree`), and concrete witnesses
   (`SimpleGraph.copNumber_top`, `SimpleGraph.copNumber_cycleGraph_four`).

## Main declarations

- `SimpleGraph.IsStepOrStay`, `SimpleGraph.IsLegalCopStep`, `SimpleGraph.IsRobberWalk`
- `SimpleGraph.RobberFirstCaptures`, `SimpleGraph.RobberFirstCapturesIn`,
  `SimpleGraph.CopStrategy`, `SimpleGraph.CopStrategy.Wins`
- `SimpleGraph.IsWinningCopConfig`, `SimpleGraph.IsWinningCopSet`, `SimpleGraph.IsCopWin`,
  `SimpleGraph.copNumber`
- `SimpleGraph.robberFirstCaptures_iff_exists_in`,
  `SimpleGraph.CopStrategy.Wins.isWinningCopConfig`,
  `SimpleGraph.exists_copStrategy_wins_of_forall_exists_in`,
  `SimpleGraph.isWinningCopConfig_iff_exists_copStrategy`
- `SimpleGraph.not_robberFirstCaptures_of_invariant`,
  `SimpleGraph.not_isWinningCopConfig_of_invariant`,
  `SimpleGraph.not_robberFirstCaptures_of_state_invariant`
- `SimpleGraph.copStrategyUniversal`, `SimpleGraph.isCopWin_one_of_universal`,
  `SimpleGraph.copNumber_eq_one_of_universal`
- `SimpleGraph.not_isCopWin_one_of_triangleFree`,
  `SimpleGraph.two_le_copNumber_of_triangleFree`
- `SimpleGraph.copNumber_top`, `SimpleGraph.isCopWin_cycleGraph_four_two`,
  `SimpleGraph.copNumber_cycleGraph_four`
-/

@[expose] public section

open Function

namespace SimpleGraph

/-! ### Section 1: Moves, Cop Transitions, and Robber Walks -/

section Moves
variable {V W ι ι' : Type*}

/-- A single-step move or stay from `u` to `v` in `G`: either `u = v` or `G.Adj u v`. -/
def IsStepOrStay (G : SimpleGraph V) (u v : V) : Prop :=
  u = v ∨ G.Adj u v

/-- Definitional characterization of `SimpleGraph.IsStepOrStay`. -/
theorem isStepOrStay_def (G : SimpleGraph V) (u v : V) :
    G.IsStepOrStay u v = (u = v ∨ G.Adj u v) := rfl

@[simp, grind =]
theorem isStepOrStay_iff {G : SimpleGraph V} {u v : V} :
    G.IsStepOrStay u v ↔ u = v ∨ G.Adj u v := .rfl

/-- Step-or-stay moves are reflexive. -/
theorem isStepOrStay_refl (G : SimpleGraph V) (u : V) : G.IsStepOrStay u u :=
  .inl rfl

/-- Step-or-stay moves in a simple graph are symmetric. -/
theorem IsStepOrStay.symm {G : SimpleGraph V} {u v : V} (h : G.IsStepOrStay u v) :
    G.IsStepOrStay v u :=
  h.imp Eq.symm fun hadj ↦ hadj.symm

/-- Every edge of `G` defines a step-or-stay move. -/
theorem IsStepOrStay.of_adj {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    G.IsStepOrStay u v :=
  .inr h

/-- Step-or-stay moves are monotone with respect to spanning subgraph inclusion. -/
theorem IsStepOrStay.mono {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) {u v : V}
    (h : G₁.IsStepOrStay u v) : G₂.IsStepOrStay u v :=
  h.imp id fun hadj ↦ hle hadj

/-- Graph isomorphisms preserve and reflect step-or-stay moves. -/
theorem Iso.isStepOrStay_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) {u v : V} :
    H.IsStepOrStay (φ u) (φ v) ↔ G.IsStepOrStay u v := by
  simp only [SimpleGraph.isStepOrStay_iff, φ.injective.eq_iff, φ.map_rel_iff]

/-- A simultaneous cop transition `c → c'` is legal if every cop `i : ι` executes a step-or-stay
move `G.IsStepOrStay (c i) (c' i)`. -/
def IsLegalCopStep (G : SimpleGraph V) (c c' : ι → V) : Prop :=
  ∀ i : ι, G.IsStepOrStay (c i) (c' i)

/-- Definitional characterization of `SimpleGraph.IsLegalCopStep`. -/
theorem isLegalCopStep_def (G : SimpleGraph V) (c c' : ι → V) :
    G.IsLegalCopStep c c' = ∀ i : ι, G.IsStepOrStay (c i) (c' i) := rfl

@[simp, grind =]
theorem isLegalCopStep_iff {G : SimpleGraph V} {c c' : ι → V} :
    G.IsLegalCopStep c c' ↔ ∀ i : ι, G.IsStepOrStay (c i) (c' i) := .rfl

/-- Legal cop transitions are reflexive. -/
theorem isLegalCopStep_refl (G : SimpleGraph V) (c : ι → V) : G.IsLegalCopStep c c :=
  fun i ↦ G.isStepOrStay_refl (c i)

/-- Legal cop transitions in a simple graph are symmetric. -/
theorem IsLegalCopStep.symm {G : SimpleGraph V} {c c' : ι → V} (h : G.IsLegalCopStep c c') :
    G.IsLegalCopStep c' c :=
  fun i ↦ (h i).symm

/-- Restricting a legal cop step along any reindexing map `f : ι' → ι` yields a legal cop step. -/
theorem IsLegalCopStep.comp {G : SimpleGraph V} {c c' : ι → V} (f : ι' → ι)
    (h : G.IsLegalCopStep c c') : G.IsLegalCopStep (c ∘ f) (c' ∘ f) :=
  fun i ↦ h (f i)

/-- Legal cop steps are monotone with respect to spanning subgraph inclusion. -/
theorem IsLegalCopStep.mono {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) {c c' : ι → V}
    (h : G₁.IsLegalCopStep c c') : G₂.IsLegalCopStep c c' :=
  fun i ↦ (h i).mono hle

/-- Graph isomorphisms preserve and reflect legal cop transitions. -/
theorem Iso.isLegalCopStep_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    {c c' : ι → V} : H.IsLegalCopStep (φ ∘ c) (φ ∘ c') ↔ G.IsLegalCopStep c c' := by
  simp only [SimpleGraph.isLegalCopStep_iff, Function.comp_apply, φ.isStepOrStay_iff]

/-- An infinite vertex sequence `r : ℕ → V` is a valid robber walk in `G` if every consecutive step
is a step-or-stay move in `G`. -/
def IsRobberWalk (G : SimpleGraph V) (r : ℕ → V) : Prop :=
  ∀ t : ℕ, G.IsStepOrStay (r t) (r (t + 1))

/-- Definitional characterization of `SimpleGraph.IsRobberWalk`. -/
theorem isRobberWalk_def (G : SimpleGraph V) (r : ℕ → V) :
    G.IsRobberWalk r = ∀ t : ℕ, G.IsStepOrStay (r t) (r (t + 1)) := rfl

@[simp, grind =]
theorem isRobberWalk_iff {G : SimpleGraph V} {r : ℕ → V} :
    G.IsRobberWalk r ↔ ∀ t : ℕ, G.IsStepOrStay (r t) (r (t + 1)) := .rfl

/-- Graph isomorphisms preserve and reflect valid robber walks. -/
theorem Iso.isRobberWalk_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) {r : ℕ → V} :
    H.IsRobberWalk (φ ∘ r) ↔ G.IsRobberWalk r := by
  simp only [SimpleGraph.isRobberWalk_iff, Function.comp_apply, φ.isStepOrStay_iff]

end Moves

/-! ### Section 2: Inductive Capture, Finite-Horizon Capture, and Causal Cop Strategies -/

section GameDefinitions
variable {V W ι ι' : Type*}

/-- Inductive capture predicate for the robber-moves-first Cops and Robbers game on `G`:
from cop positions `c : ι → V` and robber vertex `r : V`, either a cop already occupies `r`, or
there is a response function `resp : V → (ι → V)` mapping every step-or-stay robber move `r → r'`
to a legal cop transition `c → resp r'` from which capture is forced. -/
inductive RobberFirstCaptures (G : SimpleGraph V) : (ι → V) → V → Prop
  | caught {c : ι → V} {r : V} (hr : r ∈ Set.range c) : RobberFirstCaptures G c r
  | step {c : ι → V} {r : V} (resp : V → (ι → V))
      (hlegal : ∀ r' : V, G.IsStepOrStay r r' → G.IsLegalCopStep c (resp r'))
      (hnext : ∀ r' : V, G.IsStepOrStay r r' → RobberFirstCaptures G (resp r') r') :
      RobberFirstCaptures G c r

/-- Choice-free round constructor for `SimpleGraph.RobberFirstCaptures`: if for every step-or-stay
robber move `r → r'` there exists a legal cop transition `c → c'` from which capture is forced,
then `G.RobberFirstCaptures c r`. -/
theorem RobberFirstCaptures.of_forall_exists {G : SimpleGraph V} {c : ι → V} {r : V}
    (hnext : ∀ r' : V, G.IsStepOrStay r r' →
      ∃ c' : ι → V, G.IsLegalCopStep c c' ∧ G.RobberFirstCaptures c' r') :
    G.RobberFirstCaptures c r := by
  classical
  let resp : V → (ι → V) := fun r' ↦
    if hr' : G.IsStepOrStay r r' then (hnext r' hr').choose else c
  refine .step resp ?_ ?_
  · intro r' hr'
    simp only [resp, hr', ↓reduceDIte]
    exact (hnext r' hr').choose_spec.1
  · intro r' hr'
    simp only [resp, hr', ↓reduceDIte]
    exact (hnext r' hr').choose_spec.2

/-- Finite-horizon capture predicate for the robber-moves-first game on `G`:
`G.RobberFirstCapturesIn k c r` holds when the cops force capture from `(c, r)` within at most
`k` rounds. -/
def RobberFirstCapturesIn (G : SimpleGraph V) : ℕ → (ι → V) → V → Prop
  | 0, c, r => r ∈ Set.range c
  | k + 1, c, r =>
      r ∈ Set.range c ∨
        ∀ r' : V, G.IsStepOrStay r r' →
          ∃ c' : ι → V, G.IsLegalCopStep c c' ∧ RobberFirstCapturesIn G k c' r'

@[simp, grind =]
theorem robberFirstCapturesIn_zero_iff {G : SimpleGraph V} {c : ι → V} {r : V} :
    G.RobberFirstCapturesIn 0 c r ↔ r ∈ Set.range c := .rfl

@[simp, grind =]
theorem robberFirstCapturesIn_succ_iff {G : SimpleGraph V} {k : ℕ} {c : ι → V} {r : V} :
    G.RobberFirstCapturesIn (k + 1) c r ↔
      r ∈ Set.range c ∨
        ∀ r' : V, G.IsStepOrStay r r' →
          ∃ c' : ι → V, G.IsLegalCopStep c c' ∧ G.RobberFirstCapturesIn k c' r' := .rfl

/-- Immediate capture holds at every horizon `k`. -/
theorem RobberFirstCapturesIn.of_mem_range {G : SimpleGraph V} {k : ℕ} {c : ι → V} {r : V}
    (hr : r ∈ Set.range c) : G.RobberFirstCapturesIn k c r := by
  cases k with
  | zero => exact hr
  | succ _ => exact .inl hr

/-- Finite-horizon capture is monotone in the round bound `k`. -/
theorem RobberFirstCapturesIn.mono {G : SimpleGraph V} {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    {c : ι → V} {r : V} (h : G.RobberFirstCapturesIn k₁ c r) :
    G.RobberFirstCapturesIn k₂ c r := by
  induction k₁ generalizing k₂ c r with
  | zero => exact .of_mem_range h
  | succ n ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [Nat.succ_add]
    rcases h with hr | hstep
    · exact .inl hr
    · refine .inr fun r' hr' ↦ ?_
      obtain ⟨c', hc', hcap⟩ := hstep r' hr'
      exact ⟨c', hc', ih (Nat.le_add_right n m) hcap⟩

/-- Finite-horizon capture implies inductive capture on any simple graph. -/
theorem RobberFirstCapturesIn.to_robberFirstCaptures {G : SimpleGraph V} {k : ℕ}
    {c : ι → V} {r : V} (h : G.RobberFirstCapturesIn k c r) :
    G.RobberFirstCaptures c r := by
  induction k generalizing c r with
  | zero => exact .caught h
  | succ n ih =>
    rcases h with hr | hstep
    · exact .caught hr
    · refine .of_forall_exists fun r' hr' ↦ ?_
      obtain ⟨c', hc', hcap⟩ := hstep r' hr'
      exact ⟨c', hc', ih hcap⟩

/-- On a locally finite simple graph, inductive capture is equivalent to finite-horizon capture
within some finite number of rounds `k`. -/
theorem robberFirstCaptures_iff_exists_in {G : SimpleGraph V} [G.LocallyFinite]
    {c : ι → V} {r : V} :
    G.RobberFirstCaptures c r ↔ ∃ k : ℕ, G.RobberFirstCapturesIn k c r := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨_, hk⟩ ↦ hk.to_robberFirstCaptures⟩
  induction h with
  | caught hr => exact ⟨0, hr⟩
  | @step c r resp hlegal _ ih =>
    let N : Finset V := insert r (G.neighborFinset r)
    have hmem : ∀ r' : V, G.IsStepOrStay r r' → r' ∈ N := by
      intro r' hr'
      rcases hr' with rfl | hadj
      · exact Finset.mem_insert_self r _
      · exact Finset.mem_insert_of_mem ((G.mem_neighborFinset r r').mpr hadj)
    have hstep_of_mem : ∀ x : N, G.IsStepOrStay r x.val := by
      intro ⟨x, hx⟩
      rcases Finset.mem_insert.mp hx with rfl | hne
      · exact G.isStepOrStay_refl x
      · exact .inr ((G.mem_neighborFinset r x).mp hne)
    choose kf hcap using fun x : N ↦ ih x.val (hstep_of_mem x)
    let K : ℕ := Finset.univ.sup kf
    refine ⟨K + 1, .inr fun r' hr' ↦ ?_⟩
    let x : N := ⟨r', hmem r' hr'⟩
    have hle : kf x ≤ K := Finset.le_sup (f := kf) (Finset.mem_univ x)
    exact ⟨resp r', hlegal r' hr', (hcap x).mono hle⟩

private noncomputable def liftCopStep {V ι ι' : Type*} (f : ι' → ι) (c : ι → V) (d' : ι' → V) :
    ι → V := by
  classical
  exact fun j ↦ if hj : ∃ i : ι', f i = j then d' hj.choose else c j

private lemma liftCopStep_comp {V ι ι' : Type*} {f : ι' → ι} (hf : Injective f)
    (c : ι → V) (d' : ι' → V) : liftCopStep f c d' ∘ f = d' := by
  classical
  ext i
  have hex : ∃ i' : ι', f i' = f i := ⟨i, rfl⟩
  have hch : hex.choose = i := hf hex.choose_spec
  simp only [Function.comp_apply, liftCopStep, hex, ↓reduceDIte, hch]

private lemma isLegalCopStep_liftCopStep {V ι ι' : Type*} {G : SimpleGraph V}
    {f : ι' → ι} {c : ι → V} {d d' : ι' → V} (hc : c ∘ f = d)
    (hd' : G.IsLegalCopStep d d') : G.IsLegalCopStep c (liftCopStep f c d') := by
  classical
  intro j
  simp only [liftCopStep]
  by_cases hj : ∃ i : ι', f i = j
  · simp only [hj, ↓reduceDIte]
    have hcj : c j = d hj.choose := by
      calc c j = c (f hj.choose) := congrArg c hj.choose_spec.symm
        _ = d hj.choose := congrFun hc hj.choose
    rw [hcj]
    exact hd' hj.choose
  · simp only [hj, ↓reduceDIte]
    exact G.isStepOrStay_refl (c j)

/-- Lifting finite-horizon capture from a sub-team `c ∘ f` (for injective `f : ι' → ι`) to the
full team `c` by holding all cops outside the range of `f` stationary. -/
theorem RobberFirstCapturesIn.comp {G : SimpleGraph V} {f : ι' → ι} (hf : Injective f)
    {k : ℕ} {c : ι → V} {r : V} (h : G.RobberFirstCapturesIn k (c ∘ f) r) :
    G.RobberFirstCapturesIn k c r := by
  induction k generalizing c r with
  | zero =>
    obtain ⟨i, hi⟩ := h
    exact ⟨f i, hi⟩
  | succ n ih =>
    rcases h with ⟨i, hi⟩ | hstep
    · exact .inl ⟨f i, hi⟩
    · refine .inr fun r' hr' ↦ ?_
      obtain ⟨d', hd', hcap⟩ := hstep r' hr'
      let c' := liftCopStep f c d'
      have hcomp : c' ∘ f = d' := liftCopStep_comp hf c d'
      exact ⟨c', isLegalCopStep_liftCopStep rfl hd', ih (hcomp.symm ▸ hcap)⟩

/-- Lifting inductive capture from a sub-team `c ∘ f` (for injective `f : ι' → ι`) to the full
team `c` by holding all cops outside the range of `f` stationary. -/
theorem RobberFirstCaptures.comp {G : SimpleGraph V} {f : ι' → ι} (hf : Injective f)
    {c : ι → V} {r : V} (h : G.RobberFirstCaptures (c ∘ f) r) :
    G.RobberFirstCaptures c r := by
  suffices ∀ (d : ι' → V) (r : V), G.RobberFirstCaptures d r →
      ∀ c : ι → V, c ∘ f = d → G.RobberFirstCaptures c r from this (c ∘ f) r h c rfl
  intro d r hd
  induction hd with
  | caught hr =>
    intro c hc
    obtain ⟨i, hi⟩ := hr
    exact .caught ⟨f i, by simpa [← hc] using hi⟩
  | @step d r resp hlegal _ ih =>
    intro c hc
    refine .step (fun r' ↦ liftCopStep f c (resp r')) ?_ ?_
    · intro r' hr'
      exact isLegalCopStep_liftCopStep hc (hlegal r' hr')
    · intro r' hr'
      exact ih r' hr' (liftCopStep f c (resp r')) (liftCopStep_comp hf c (resp r'))

private lemma robberFirstCapturesIn_map_iso {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    {k : ℕ} {c : ι → V} {r : V} (h : G.RobberFirstCapturesIn k c r) :
    H.RobberFirstCapturesIn k (φ ∘ c) (φ r) := by
  induction k generalizing c r with
  | zero =>
    obtain ⟨i, hi⟩ := h
    exact ⟨i, congrArg φ hi⟩
  | succ n ih =>
    rcases h with ⟨i, hi⟩ | hstep
    · exact .inl ⟨i, congrArg φ hi⟩
    · refine .inr fun w hw ↦ ?_
      obtain ⟨r', rfl⟩ := φ.surjective w
      obtain ⟨c', hc', hcap⟩ := hstep r' (φ.isStepOrStay_iff.mp hw)
      exact ⟨φ ∘ c', φ.isLegalCopStep_iff.mpr hc', ih hcap⟩

/-- Graph isomorphisms preserve and reflect finite-horizon capture. -/
theorem Iso.robberFirstCapturesIn_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    {k : ℕ} {c : ι → V} {r : V} :
    H.RobberFirstCapturesIn k (φ ∘ c) (φ r) ↔ G.RobberFirstCapturesIn k c r := by
  refine ⟨fun h ↦ ?_, robberFirstCapturesIn_map_iso φ⟩
  have h' := robberFirstCapturesIn_map_iso φ.symm h
  have hc : φ.symm ∘ (φ ∘ c) = c := by ext i; exact φ.symm_apply_apply (c i)
  rwa [hc, φ.symm_apply_apply] at h'

private lemma robberFirstCaptures_map_iso {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    {c : ι → V} {r : V} (h : G.RobberFirstCaptures c r) :
    H.RobberFirstCaptures (φ ∘ c) (φ r) := by
  induction h with
  | caught hr =>
    obtain ⟨i, hi⟩ := hr
    exact .caught ⟨i, congrArg φ hi⟩
  | @step c r resp hlegal _ ih =>
    refine .step (fun w ↦ φ ∘ resp (φ.symm w)) ?_ ?_
    · intro w hw
      have hr' : G.IsStepOrStay r (φ.symm w) := by
        rw [← φ.isStepOrStay_iff, φ.apply_symm_apply]
        exact hw
      exact φ.isLegalCopStep_iff.mpr (hlegal (φ.symm w) hr')
    · intro w hw
      have hr' : G.IsStepOrStay r (φ.symm w) := by
        rw [← φ.isStepOrStay_iff, φ.apply_symm_apply]
        exact hw
      simpa only [φ.apply_symm_apply] using ih (φ.symm w) hr'

/-- Graph isomorphisms preserve and reflect inductive capture. -/
theorem Iso.robberFirstCaptures_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    {c : ι → V} {r : V} :
    H.RobberFirstCaptures (φ ∘ c) (φ r) ↔ G.RobberFirstCaptures c r := by
  refine ⟨fun h ↦ ?_, robberFirstCaptures_map_iso φ⟩
  have h' := robberFirstCaptures_map_iso φ.symm h
  have hc : φ.symm ∘ (φ ∘ c) = c := by ext i; exact φ.symm_apply_apply (c i)
  rwa [hc, φ.symm_apply_apply] at h'

/-- A causal cop strategy starting from initial placement `c₀ : ι → V` in `G`: at round `k`,
`play k h` maps the robber's history `h : Fin (k + 1) → V` to the new cop configuration,
starting at `c₀` when `k = 0` and making a legal cop step whenever the robber's last step is a
valid step-or-stay move. -/
structure CopStrategy (G : SimpleGraph V) (c₀ : ι → V) where
  /-- The cop configuration chosen after observing a robber history of length `k + 1`. -/
  play : (k : ℕ) → (Fin (k + 1) → V) → (ι → V)
  /-- At round `0`, regardless of the robber's initial vertex `r₀`, the cops occupy `c₀`. -/
  init : ∀ r₀ : V, play 0 (fun _ ↦ r₀) = c₀
  /-- Whenever the robber extends history `h ∘ Fin.castSucc` by a valid step-or-stay move,
  the strategy responds with a legal cop step. -/
  legal : ∀ (k : ℕ) (h : Fin (k + 2) → V),
    G.IsStepOrStay (h (Fin.castSucc (Fin.last k))) (h (Fin.last (k + 1))) →
      G.IsLegalCopStep (play k (h ∘ Fin.castSucc)) (play (k + 1) h)

/-- A causal cop strategy `σ` wins if for every valid robber walk `r : ℕ → V`, there exists a
round `t : ℕ` at which some cop occupies `r t`. -/
def CopStrategy.Wins {G : SimpleGraph V} {c₀ : ι → V} (σ : G.CopStrategy c₀) : Prop :=
  ∀ r : ℕ → V, G.IsRobberWalk r → ∃ t : ℕ, r t ∈ Set.range (σ.play t (fun j ↦ r j.val))

/-- Definitional characterization of `SimpleGraph.CopStrategy.Wins`. -/
theorem copStrategy_wins_def {G : SimpleGraph V} {c₀ : ι → V} (σ : G.CopStrategy c₀) :
    σ.Wins = ∀ r : ℕ → V, G.IsRobberWalk r →
      ∃ t : ℕ, r t ∈ Set.range (σ.play t (fun j ↦ r j.val)) := rfl

@[simp, grind =]
theorem copStrategy_wins_iff {G : SimpleGraph V} {c₀ : ι → V} {σ : G.CopStrategy c₀} :
    σ.Wins ↔ ∀ r : ℕ → V, G.IsRobberWalk r →
      ∃ t : ℕ, r t ∈ Set.range (σ.play t (fun j ↦ r j.val)) := .rfl

/-- `G.IsWinningCopConfig c₀` holds when the initial cop placement `c₀ : ι → V` forces capture
against every starting vertex `r₀ : V` of the robber. -/
def IsWinningCopConfig (G : SimpleGraph V) (c₀ : ι → V) : Prop :=
  ∀ r₀ : V, G.RobberFirstCaptures c₀ r₀

/-- Definitional characterization of `SimpleGraph.IsWinningCopConfig`. -/
theorem isWinningCopConfig_def (G : SimpleGraph V) (c₀ : ι → V) :
    G.IsWinningCopConfig c₀ = ∀ r₀ : V, G.RobberFirstCaptures c₀ r₀ := rfl

@[simp, grind =]
theorem isWinningCopConfig_iff {G : SimpleGraph V} {c₀ : ι → V} :
    G.IsWinningCopConfig c₀ ↔ ∀ r₀ : V, G.RobberFirstCaptures c₀ r₀ := .rfl

/-- Lifting a winning cop configuration from a sub-team `c₀ ∘ f` (for injective `f : ι' → ι`)
to the full team `c₀`. -/
theorem IsWinningCopConfig.comp {G : SimpleGraph V} {f : ι' → ι} (hf : Injective f)
    {c₀ : ι → V} (h : G.IsWinningCopConfig (c₀ ∘ f)) : G.IsWinningCopConfig c₀ :=
  fun r₀ ↦ (h r₀).comp hf

/-- Graph isomorphisms preserve and reflect winning cop configurations. -/
theorem Iso.isWinningCopConfig_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    {c₀ : ι → V} : H.IsWinningCopConfig (φ ∘ c₀) ↔ G.IsWinningCopConfig c₀ := by
  refine ⟨fun h r₀ ↦ (φ.robberFirstCaptures_iff).mp (h (φ r₀)), fun h w ↦ ?_⟩
  obtain ⟨r₀, rfl⟩ := φ.surjective w
  exact (φ.robberFirstCaptures_iff).mpr (h r₀)

/-- A vertex subset `S : Set V` is a winning cop set if placing one cop on each vertex of `S`
(indexed by the subtype `S`) forms a winning cop configuration. -/
def IsWinningCopSet (G : SimpleGraph V) (S : Set V) : Prop :=
  G.IsWinningCopConfig (Subtype.val : S → V)

/-- Definitional characterization of `SimpleGraph.IsWinningCopSet`. -/
theorem isWinningCopSet_def (G : SimpleGraph V) (S : Set V) :
    G.IsWinningCopSet S = G.IsWinningCopConfig (Subtype.val : S → V) := rfl

@[simp, grind =]
theorem isWinningCopSet_iff {G : SimpleGraph V} {S : Set V} :
    G.IsWinningCopSet S ↔ G.IsWinningCopConfig (Subtype.val : S → V) := .rfl

/-- Adding cops preserves `SimpleGraph.IsWinningCopSet` under subset inclusion. -/
theorem IsWinningCopSet.mono {G : SimpleGraph V} {S T : Set V} (hsub : S ⊆ T)
    (h : G.IsWinningCopSet S) : G.IsWinningCopSet T :=
  (show G.IsWinningCopConfig ((Subtype.val : T → V) ∘ Set.inclusion hsub) from h).comp
    (Set.inclusion_injective hsub)

/-- Graph isomorphisms preserve and reflect winning cop sets via set image. -/
theorem Iso.isWinningCopSet_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    {S : Set V} : H.IsWinningCopSet (φ '' S) ↔ G.IsWinningCopSet S := by
  let e : S ≃ (φ '' S : Set W) :=
    { toFun := fun x ↦ ⟨φ x.val, x.val, x.property, rfl⟩
      invFun := fun y ↦ ⟨φ.symm y.val, by
        obtain ⟨x, hx, hxy⟩ := y.property
        simpa [← hxy] using hx⟩
      left_inv := fun x ↦ Subtype.ext (φ.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (φ.apply_symm_apply y.val) }
  have hcomp_fwd : (Subtype.val : (φ '' S : Set W) → W) ∘ e = φ ∘ (Subtype.val : S → V) := by
    ext x; rfl
  have hcomp_bwd : (φ ∘ (Subtype.val : S → V)) ∘ e.symm = (Subtype.val : (φ '' S : Set W) → W) := by
    ext y; exact φ.apply_symm_apply y.val
  constructor
  · intro h
    have h' : H.IsWinningCopConfig ((φ ∘ (Subtype.val : S → V)) ∘ e.symm) := by
      rwa [hcomp_bwd]
    exact φ.isWinningCopConfig_iff.mp (h'.comp e.symm.injective)
  · intro h
    have h' : H.IsWinningCopConfig ((Subtype.val : (φ '' S : Set W) → W) ∘ e) := by
      rw [hcomp_fwd]
      exact φ.isWinningCopConfig_iff.mpr h
    exact h'.comp e.injective

/-- `G.IsCopWin k` holds when `k` cops have a winning initial placement `c₀ : Fin k → V` in `G`. -/
def IsCopWin (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c₀ : Fin k → V, G.IsWinningCopConfig c₀

/-- Definitional characterization of `SimpleGraph.IsCopWin`. -/
theorem isCopWin_def (G : SimpleGraph V) (k : ℕ) :
    G.IsCopWin k = ∃ c₀ : Fin k → V, G.IsWinningCopConfig c₀ := rfl

@[simp, grind =]
theorem isCopWin_iff {G : SimpleGraph V} {k : ℕ} :
    G.IsCopWin k ↔ ∃ c₀ : Fin k → V, G.IsWinningCopConfig c₀ := .rfl

/-- The cop number `G.copNumber : ℕ∞` is the infimum of all `k : ℕ` for which `G` is `k`-cop-win
(equal to `⊤` if no finite number of cops suffices). -/
noncomputable def copNumber (G : SimpleGraph V) : ℕ∞ :=
  sInf {n : ℕ∞ | ∃ k : ℕ, G.IsCopWin k ∧ (k : ℕ∞) = n}

/-- Definitional characterization of `SimpleGraph.copNumber`. -/
theorem copNumber_def (G : SimpleGraph V) :
    G.copNumber = sInf {n : ℕ∞ | ∃ k : ℕ, G.IsCopWin k ∧ (k : ℕ∞) = n} := rfl

end GameDefinitions

/-! ### Section 3: Strategy Equivalence -/

section StrategyEquivalence
variable {V ι : Type*}

/-- Every winning causal cop strategy on any simple graph witnesses that its initial placement is
a winning cop configuration. -/
theorem CopStrategy.Wins.isWinningCopConfig {G : SimpleGraph V} {c₀ : ι → V}
    {σ : G.CopStrategy c₀} (hwin : σ.Wins) : G.IsWinningCopConfig c₀ := by
  classical
  intro r₀
  by_contra hnot
  have hstep_evade : ∀ (k : ℕ) (h : Fin (k + 1) → V),
      ¬ G.RobberFirstCaptures (σ.play k h) (h (Fin.last k)) →
      ∃ r' : V, G.IsStepOrStay (h (Fin.last k)) r' ∧
        ¬ G.RobberFirstCaptures (σ.play (k + 1) (Fin.snoc h r')) r' := by
    intro k h hnc
    have hnot_all : ¬ ∀ r' : V, G.IsStepOrStay (h (Fin.last k)) r' →
        ∃ c' : ι → V, G.IsLegalCopStep (σ.play k h) c' ∧ G.RobberFirstCaptures c' r' :=
      fun hall ↦ hnc (.of_forall_exists hall)
    push Not at hnot_all
    obtain ⟨r', hr', hfail⟩ := hnot_all
    have hsnoc_cast : Fin.snoc h r' ∘ Fin.castSucc = h := by
      ext j; exact Fin.snoc_castSucc (α := fun _ ↦ V) r' h j
    have hsnoc_prev : Fin.snoc (α := fun _ ↦ V) h r' (Fin.castSucc (Fin.last k)) = h (Fin.last k) :=
      Fin.snoc_castSucc (α := fun _ ↦ V) r' h (Fin.last k)
    have hsnoc_last : Fin.snoc (α := fun _ ↦ V) h r' (Fin.last (k + 1)) = r' :=
      Fin.snoc_last (α := fun _ ↦ V) r' h
    have hleg : G.IsLegalCopStep (σ.play k h) (σ.play (k + 1) (Fin.snoc h r')) := by
      have hleg' := σ.legal k (Fin.snoc h r') (by rw [hsnoc_prev, hsnoc_last]; exact hr')
      rwa [hsnoc_cast] at hleg'
    exact ⟨r', hr', hfail _ hleg⟩
  let next : (k : ℕ) →
      { h : Fin (k + 1) → V // ¬ G.RobberFirstCaptures (σ.play k h) (h (Fin.last k)) } →
      { h : Fin (k + 2) → V //
        ¬ G.RobberFirstCaptures (σ.play (k + 1) h) (h (Fin.last (k + 1))) } :=
    fun k p ↦
      let hex := hstep_evade k p.val p.property
      ⟨Fin.snoc p.val hex.choose, by
        simpa only [Fin.snoc_last] using hex.choose_spec.2⟩
  let hist : (k : ℕ) →
      { h : Fin (k + 1) → V // ¬ G.RobberFirstCaptures (σ.play k h) (h (Fin.last k)) } :=
    Nat.rec
      ⟨fun _ ↦ r₀, by simpa only [σ.init r₀] using hnot⟩
      (fun k ih ↦ next k ih)
  have hhist_cast : ∀ k : ℕ, (hist (k + 1)).val ∘ Fin.castSucc = (hist k).val := by
    intro k
    ext j
    exact Fin.snoc_castSucc (α := fun _ ↦ V) _ (hist k).val j
  have hhist_prefix : ∀ (k : ℕ) (j : Fin (k + 1)),
      (hist k).val j = (hist j.val).val (Fin.last j.val) := by
    intro k
    induction k with
    | zero =>
      intro j
      obtain rfl : j = 0 := Fin.eq_zero j
      rfl
    | succ m ih =>
      intro j
      refine Fin.lastCases ?_ ?_ j
      · rfl
      · intro i
        have h1 : (hist (m + 1)).val (Fin.castSucc i) = (hist m).val i :=
          congrFun (hhist_cast m) i
        rw [h1, ih i]
        rfl
  let r : ℕ → V := fun t ↦ (hist t).val (Fin.last t)
  have hwalk : G.IsRobberWalk r := by
    intro t
    have hstep := (hstep_evade t (hist t).val (hist t).property).choose_spec.1
    have hlast : r (t + 1) = (hstep_evade t (hist t).val (hist t).property).choose :=
      Fin.snoc_last (α := fun _ ↦ V) _ (hist t).val
    rw [hlast]
    exact hstep
  obtain ⟨t, ht⟩ := hwin r hwalk
  have hfun : (fun j : Fin (t + 1) ↦ r j.val) = (hist t).val := by
    ext j
    exact (hhist_prefix t j).symm
  rw [hfun] at ht
  exact (hist t).property (.caught ht)

private lemma exists_horizon_step {V ι : Type*} {G : SimpleGraph V} {c : ι → V} {r r' : V}
    [DecidablePred fun m ↦ G.RobberFirstCapturesIn m c r]
    (hex : ∃ m : ℕ, G.RobberFirstCapturesIn m c r) (hnot : r ∉ Set.range c)
    (hr' : G.IsStepOrStay r r') :
    ∃ c' : ι → V, G.IsLegalCopStep c c' ∧
      G.RobberFirstCapturesIn (Nat.find hex - 1) c' r' := by
  have hm : G.RobberFirstCapturesIn (Nat.find hex) c r := Nat.find_spec hex
  have hm_pos : 0 < Nat.find hex := by
    cases h0 : Nat.find hex with
    | zero =>
      rw [h0] at hm
      exact (hnot hm).elim
    | succ _ => exact Nat.succ_pos _
  have hsucc : G.RobberFirstCapturesIn ((Nat.find hex - 1) + 1) c r := by
    rwa [Nat.sub_add_cancel hm_pos]
  exact (hsucc.resolve_left hnot) r' hr'

/-- If from initial placement `c₀ : ι → V` the cops can force finite-horizon capture from every
robber starting vertex `r₀`, then there exists an explicit winning causal cop strategy starting
from `c₀` (on any simple graph, without local finiteness). -/
theorem exists_copStrategy_wins_of_forall_exists_in {G : SimpleGraph V} {c₀ : ι → V}
    (hcap : ∀ r₀ : V, ∃ k : ℕ, G.RobberFirstCapturesIn k c₀ r₀) :
    ∃ σ : G.CopStrategy c₀, σ.Wins := by
  classical
  let stepFn : (ι → V) → V → V → (ι → V) := fun c r r' ↦
    if h : (∃ m : ℕ, G.RobberFirstCapturesIn m c r) ∧ r ∉ Set.range c ∧ G.IsStepOrStay r r' then
      (exists_horizon_step h.1 h.2.1 h.2.2).choose
    else c
  have hstep_legal : ∀ c r r', G.IsLegalCopStep c (stepFn c r r') := by
    intro c r r'
    by_cases h : (∃ m : ℕ, G.RobberFirstCapturesIn m c r) ∧ r ∉ Set.range c ∧ G.IsStepOrStay r r'
    · simp only [stepFn, h]
      exact (exists_horizon_step h.1 h.2.1 h.2.2).choose_spec.1
    · simp only [stepFn, h, ↓reduceDIte]
      exact G.isLegalCopStep_refl c
  have hstep_dec : ∀ (c : ι → V) (r r' : V) (m : ℕ),
      G.RobberFirstCapturesIn (m + 1) c r → r ∉ Set.range c → G.IsStepOrStay r r' →
      G.RobberFirstCapturesIn m (stepFn c r r') r' := by
    intro c r r' m hm hnot hr'
    have hcond : (∃ k : ℕ, G.RobberFirstCapturesIn k c r) ∧ r ∉ Set.range c ∧
        G.IsStepOrStay r r' := ⟨⟨m + 1, hm⟩, hnot, hr'⟩
    simp only [stepFn, hcond]
    have hle : Nat.find hcond.1 ≤ m + 1 := Nat.find_min' hcond.1 hm
    exact (exists_horizon_step hcond.1 hcond.2.1 hcond.2.2).choose_spec.2.mono
      (Nat.sub_le_of_le_add hle)
  let playFn : (k : ℕ) → (Fin (k + 1) → V) → (ι → V) :=
    Nat.rec
      (fun _ ↦ c₀)
      (fun k ih h ↦
        stepFn (ih (h ∘ Fin.castSucc))
          (h (Fin.castSucc (Fin.last k)))
          (h (Fin.last (k + 1))))
  refine ⟨⟨playFn, fun _ ↦ rfl, fun k h _ ↦ hstep_legal _ _ _⟩, ?_⟩
  intro r hwalk
  obtain ⟨k₀, hk₀⟩ := hcap (r 0)
  suffices ∀ (m t : ℕ), G.RobberFirstCapturesIn m (playFn t (fun j ↦ r j.val)) (r t) →
      ∃ s : ℕ, r s ∈ Set.range (playFn s (fun j ↦ r j.val)) by
    exact this k₀ 0 hk₀
  intro m
  induction m with
  | zero =>
    intro t ht
    exact ⟨t, ht⟩
  | succ m ih =>
    intro t ht
    rcases Classical.em (r t ∈ Set.range (playFn t (fun j : Fin (t + 1) ↦ r j.val))) with
      hmem | hmem
    · exact ⟨t, hmem⟩
    · have hnext_eq :
          playFn (t + 1) (fun j : Fin (t + 2) ↦ r j.val) =
            stepFn (playFn t (fun j : Fin (t + 1) ↦ r j.val)) (r t) (r (t + 1)) := rfl
      have hcap_next :
          G.RobberFirstCapturesIn m (playFn (t + 1) (fun j : Fin (t + 2) ↦ r j.val))
            (r (t + 1)) := by
        rw [hnext_eq]
        exact hstep_dec _ _ _ m ht hmem (hwalk t)
      exact ih (t + 1) hcap_next

/-- On a locally finite simple graph, `c₀ : ι → V` is a winning cop configuration if and only if
there exists a winning causal cop strategy starting from `c₀`. -/
theorem isWinningCopConfig_iff_exists_copStrategy {G : SimpleGraph V} [G.LocallyFinite]
    {c₀ : ι → V} :
    G.IsWinningCopConfig c₀ ↔ ∃ σ : G.CopStrategy c₀, σ.Wins := by
  refine ⟨fun h ↦ exists_copStrategy_wins_of_forall_exists_in fun r₀ ↦
    robberFirstCaptures_iff_exists_in.mp (h r₀), fun ⟨_, hwin⟩ ↦ hwin.isWinningCopConfig⟩

end StrategyEquivalence

/-! ### Section 4: Robber Evasion Invariants, Bounds, and Universal Vertices -/

section BoundsAndInvariants
variable {V W ι : Type*}

/-- **Time-indexed robber evasion invariant**: if `I : ℕ → (ι → V) → V → Prop` holds at
`(0, c₀, r₀)`, forbids capture (`r ∉ Set.range c`), and allows a step-or-stay robber move `r → r'`
preserving `I` at `t + 1` against every legal cop transition `c → c'`, then the cops cannot
capture the robber from `(c₀, r₀)`. -/
theorem not_robberFirstCaptures_of_invariant {G : SimpleGraph V}
    (I : ℕ → (ι → V) → V → Prop) {c₀ : ι → V} {r₀ : V}
    (hinit : I 0 c₀ r₀)
    (havoid : ∀ t c r, I t c r → r ∉ Set.range c)
    (hstep : ∀ t c r, I t c r →
      ∃ r' : V, G.IsStepOrStay r r' ∧ ∀ c' : ι → V, G.IsLegalCopStep c c' → I (t + 1) c' r') :
    ¬ G.RobberFirstCaptures c₀ r₀ := by
  intro hcap
  suffices ∀ c r, G.RobberFirstCaptures c r → ∀ t, I t c r → False from this c₀ r₀ hcap 0 hinit
  intro c r h
  induction h with
  | caught hr => exact fun t hI ↦ havoid t _ _ hI hr
  | @step c r resp hlegal _ ih =>
    intro t hI
    obtain ⟨r', hr', hpres⟩ := hstep t c r hI
    exact ih r' hr' (t + 1) (hpres (resp r') (hlegal r' hr'))

/-- A time-indexed robber evasion invariant refutes `G.IsWinningCopConfig c₀`. -/
theorem not_isWinningCopConfig_of_invariant {G : SimpleGraph V}
    (I : ℕ → (ι → V) → V → Prop) {c₀ : ι → V} {r₀ : V}
    (hinit : I 0 c₀ r₀)
    (havoid : ∀ t c r, I t c r → r ∉ Set.range c)
    (hstep : ∀ t c r, I t c r →
      ∃ r' : V, G.IsStepOrStay r r' ∧ ∀ c' : ι → V, G.IsLegalCopStep c c' → I (t + 1) c' r') :
    ¬ G.IsWinningCopConfig c₀ :=
  fun hwin ↦ not_robberFirstCaptures_of_invariant I hinit havoid hstep (hwin r₀)

/-- **Stationary robber evasion invariant**: time-independent specialization of
`SimpleGraph.not_robberFirstCaptures_of_invariant`. -/
theorem not_robberFirstCaptures_of_state_invariant {G : SimpleGraph V}
    (I : (ι → V) → V → Prop) {c₀ : ι → V} {r₀ : V}
    (hinit : I c₀ r₀)
    (havoid : ∀ c r, I c r → r ∉ Set.range c)
    (hstep : ∀ c r, I c r →
      ∃ r' : V, G.IsStepOrStay r r' ∧ ∀ c' : ι → V, G.IsLegalCopStep c c' → I c' r') :
    ¬ G.RobberFirstCaptures c₀ r₀ :=
  not_robberFirstCaptures_of_invariant (fun _ ↦ I) hinit (fun _ ↦ havoid) (fun _ ↦ hstep)

/-- Adding cops preserves `SimpleGraph.IsCopWin` on any nonempty vertex type. -/
theorem IsCopWin.mono [Nonempty V] {G : SimpleGraph V} {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    (h : G.IsCopWin k₁) : G.IsCopWin k₂ := by
  classical
  obtain ⟨c₀, hc₀⟩ := h
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let c₁ : Fin k₂ → V := fun j ↦ if hj : j.val < k₁ then c₀ ⟨j.val, hj⟩ else v₀
  have hcomp : c₁ ∘ Fin.castLE hle = c₀ := by
    ext i
    simp only [Function.comp_apply, c₁, Fin.val_castLE, i.isLt, ↓reduceDIte, Fin.eta]
  exact ⟨c₁, (hcomp.symm ▸ hc₀).comp (Fin.castLE_injective hle)⟩

/-- Zero cops win on `G` if and only if the vertex type `V` is empty. -/
theorem isCopWin_zero_iff_isEmpty (G : SimpleGraph V) : G.IsCopWin 0 ↔ IsEmpty V := by
  constructor
  · rintro ⟨c₀, hc₀⟩
    refine ⟨fun v ↦ ?_⟩
    exact not_robberFirstCaptures_of_state_invariant (fun _ _ ↦ True) trivial
      (fun _ _ _ ⟨i, _⟩ ↦ Fin.elim0 i)
      (fun _ r _ ↦ ⟨r, G.isStepOrStay_refl r, fun _ _ ↦ trivial⟩)
      (hc₀ v)
  · intro hEmpty
    exact ⟨Fin.elim0, fun r₀ ↦ hEmpty.elim r₀⟩

/-- Zero cops cannot win on any graph with a nonempty vertex type. -/
theorem not_isCopWin_zero_nonempty [Nonempty V] (G : SimpleGraph V) : ¬ G.IsCopWin 0 :=
  fun h ↦ not_isEmpty_of_nonempty V ((G.isCopWin_zero_iff_isEmpty).mp h)

/-- Every finite graph `G` is `Nat.card V`-cop-win (by placing one cop on every vertex). -/
theorem isCopWin_natCard [Finite V] (G : SimpleGraph V) : G.IsCopWin (Nat.card V) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let e : V ≃ Fin (Nat.card V) :=
    (Fintype.equivFin V).trans (finCongr (Nat.card_eq_fintype_card.symm))
  refine ⟨e.symm, fun r₀ ↦ .caught ⟨e r₀, e.symm_apply_apply r₀⟩⟩

/-- Explicit single-cop causal strategy from a universal vertex `u : V`: the cop starts at `u`
and moves directly onto the robber's vertex at every round `k + 1`. -/
def copStrategyUniversal {G : SimpleGraph V} {u : V} (hu : ∀ v : V, v ≠ u → G.Adj u v) :
    G.CopStrategy (fun _ : Fin 1 ↦ u) where
  play := fun k h _ ↦
    match k with
    | 0 => u
    | _ + 1 => h (Fin.last _)
  init := fun _ ↦ rfl
  legal := by
    intro k h hstep i
    cases k with
    | zero =>
      by_cases heq : u = h (Fin.last 1)
      · exact .inl heq
      · exact .inr (hu (h (Fin.last 1)) (Ne.symm heq))
    | succ m =>
      exact hstep

/-- The universal-vertex causal strategy `SimpleGraph.copStrategyUniversal` always wins (capturing
by round `1`). -/
theorem copStrategyUniversal_wins {G : SimpleGraph V} {u : V}
    (hu : ∀ v : V, v ≠ u → G.Adj u v) :
    (copStrategyUniversal hu).Wins := by
  intro r _
  exact ⟨1, 0, rfl⟩

/-- Any graph admitting a universal vertex `u` is `1`-cop-win. -/
theorem isCopWin_one_of_universal {G : SimpleGraph V} {u : V}
    (hu : ∀ v : V, v ≠ u → G.Adj u v) : G.IsCopWin 1 :=
  ⟨fun _ ↦ u, (copStrategyUniversal_wins hu).isWinningCopConfig⟩

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsCopWin`. -/
theorem Iso.isCopWin_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) {k : ℕ} :
    G.IsCopWin k ↔ H.IsCopWin k := by
  constructor
  · rintro ⟨c₀, hc₀⟩
    exact ⟨φ ∘ c₀, φ.isWinningCopConfig_iff.mpr hc₀⟩
  · rintro ⟨d₀, hd₀⟩
    refine ⟨φ.symm ∘ d₀, φ.isWinningCopConfig_iff.mp ?_⟩
    have hcomp : φ ∘ (φ.symm ∘ d₀) = d₀ := by ext i; exact φ.apply_symm_apply (d₀ i)
    rwa [hcomp]

/-- If `G` is `k`-cop-win, then `G.copNumber ≤ k`. -/
theorem copNumber_le_of_isCopWin {G : SimpleGraph V} {k : ℕ} (h : G.IsCopWin k) :
    G.copNumber ≤ k :=
  sInf_le ⟨k, h, rfl⟩

/-- The cop number of `G` is `0` if and only if the vertex type `V` is empty. -/
theorem copNumber_eq_zero_iff_isEmpty (G : SimpleGraph V) : G.copNumber = 0 ↔ IsEmpty V := by
  constructor
  · intro h0
    by_contra hne
    rw [not_isEmpty_iff] at hne
    have h1 : (1 : ℕ∞) ≤ G.copNumber := by
      refine le_sInf ?_
      rintro _ ⟨k, hk, rfl⟩
      cases k with
      | zero => exact (G.not_isCopWin_zero_nonempty hk).elim
      | succ m => exact_mod_cast Nat.succ_pos m
    rw [h0] at h1
    exact absurd h1 (by decide)
  · intro hEmpty
    exact le_antisymm (G.copNumber_le_of_isCopWin (G.isCopWin_zero_iff_isEmpty.mpr hEmpty))
      (OrderBot.bot_le _)

/-- Every graph on a nonempty vertex type has cop number at least `1`. -/
theorem one_le_copNumber [Nonempty V] (G : SimpleGraph V) : (1 : ℕ∞) ≤ G.copNumber := by
  refine le_sInf ?_
  rintro _ ⟨k, hk, rfl⟩
  cases k with
  | zero => exact (G.not_isCopWin_zero_nonempty hk).elim
  | succ m => exact_mod_cast Nat.succ_pos m

/-- On any nonempty vertex type, `G.copNumber ≤ k` if and only if `G` is `k`-cop-win. -/
theorem copNumber_le_iff [Nonempty V] {G : SimpleGraph V} {k : ℕ} :
    G.copNumber ≤ k ↔ G.IsCopWin k := by
  refine ⟨fun hle ↦ ?_, G.copNumber_le_of_isCopWin⟩
  have hne : {n : ℕ∞ | ∃ m : ℕ, G.IsCopWin m ∧ (m : ℕ∞) = n}.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have htop : G.copNumber = ⊤ := by rw [copNumber_def, hempty, sInf_empty]
    rw [htop, top_le_iff] at hle
    exact ENat.top_ne_natCast k hle.symm
  have hmem : G.copNumber ∈ {n : ℕ∞ | ∃ m : ℕ, G.IsCopWin m ∧ (m : ℕ∞) = n} :=
    csInf_mem hne
  obtain ⟨m, hm, hmeq⟩ := hmem
  rw [← hmeq] at hle
  exact hm.mono (Nat.cast_le.mp hle)

/-- Every finite graph has cop number at most `Nat.card V`. -/
theorem copNumber_le_natCard [Finite V] (G : SimpleGraph V) : G.copNumber ≤ Nat.card V :=
  G.copNumber_le_of_isCopWin G.isCopWin_natCard

/-- Any graph admitting a universal vertex `u` has cop number `1`. -/
theorem copNumber_eq_one_of_universal {G : SimpleGraph V} {u : V}
    (hu : ∀ v : V, v ≠ u → G.Adj u v) : G.copNumber = 1 := by
  have : Nonempty V := ⟨u⟩
  exact le_antisymm (G.copNumber_le_of_isCopWin (isCopWin_one_of_universal hu)) G.one_le_copNumber

/-- `G.copNumber = ⊤` if and only if `G` is not `k`-cop-win for any `k : ℕ`. -/
theorem copNumber_eq_top_iff (G : SimpleGraph V) : G.copNumber = ⊤ ↔ ∀ k : ℕ, ¬ G.IsCopWin k := by
  constructor
  · intro htop k hk
    have hle := G.copNumber_le_of_isCopWin hk
    rw [htop, top_le_iff] at hle
    exact ENat.top_ne_natCast k hle.symm
  · intro hall
    have hempty : {n : ℕ∞ | ∃ k : ℕ, G.IsCopWin k ∧ (k : ℕ∞) = n} = ∅ := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      exact fun k hk _ ↦ hall k hk
    rw [copNumber_def, hempty, sInf_empty]

/-- Graph isomorphisms preserve `SimpleGraph.copNumber`. -/
theorem Iso.copNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    G.copNumber = H.copNumber := by
  simp only [copNumber_def, φ.isCopWin_iff]

end BoundsAndInvariants

/-! ### Section 5: Triangle-Free Lower Bound and Concrete Witnesses -/

section TriangleFreeAndWitnesses
variable {V : Type*}

/-- **Triangle-free lower bound (`IsCopWin`)**: a triangle-free graph on at least two vertices in
which every vertex has at least two distinct neighbors is not `1`-cop-win. -/
theorem not_isCopWin_one_of_triangleFree [Nontrivial V] {G : SimpleGraph V}
    (htf : G.CliqueFree 3)
    (hdeg : ∀ v : V, ∃ w₁ w₂ : V, w₁ ≠ w₂ ∧ G.Adj v w₁ ∧ G.Adj v w₂) :
    ¬ G.IsCopWin 1 := by
  classical
  rintro ⟨c₀, hc₀⟩
  obtain ⟨r₀, hr₀⟩ := exists_ne (c₀ 0)
  refine not_robberFirstCaptures_of_state_invariant (G := G)
      (I := fun c r ↦ r ≠ c 0) hr₀
      (fun c r hne ⟨i, hi⟩ ↦ by
        obtain rfl : i = 0 := Fin.eq_zero i
        exact hne hi.symm)
      (fun c r hne ↦ ?_) (hc₀ r₀)
  by_cases hadj : G.Adj (c 0) r
  · obtain ⟨w₁, w₂, hne12, hrw₁, hrw₂⟩ := hdeg r
    have hex : ∃ w : V, w ≠ c 0 ∧ G.Adj r w := by
      by_cases h1 : w₁ = c 0
      · exact ⟨w₂, fun h2 ↦ hne12 (h1.trans h2.symm), hrw₂⟩
      · exact ⟨w₁, h1, hrw₁⟩
    obtain ⟨w, hwc, hrw⟩ := hex
    have hnot_adj : ¬ G.Adj (c 0) w := by
      intro hcw
      exact htf {c 0, r, w} (is3Clique_triple_iff.mpr ⟨hadj, hcw, hrw⟩)
    refine ⟨w, .inr hrw, fun c' hc' heq ↦ ?_⟩
    rcases hc' 0 with hstay | hmove
    · exact hwc (heq.trans hstay.symm)
    · exact hnot_adj (heq ▸ hmove)
  · refine ⟨r, G.isStepOrStay_refl r, fun c' hc' heq ↦ ?_⟩
    rcases hc' 0 with hstay | hmove
    · exact hne (heq.trans hstay.symm)
    · exact hadj (heq ▸ hmove)

/-- **Triangle-free lower bound (`copNumber`)**: every triangle-free graph on at least two vertices
in which every vertex has at least two distinct neighbors has cop number at least `2`. -/
theorem two_le_copNumber_of_triangleFree [Nontrivial V] {G : SimpleGraph V}
    (htf : G.CliqueFree 3)
    (hdeg : ∀ v : V, ∃ w₁ w₂ : V, w₁ ≠ w₂ ∧ G.Adj v w₁ ∧ G.Adj v w₂) :
    (2 : ℕ∞) ≤ G.copNumber := by
  refine le_sInf ?_
  rintro _ ⟨k, hk, rfl⟩
  match k with
  | 0 => exact (G.not_isCopWin_zero_nonempty hk).elim
  | 1 => exact (not_isCopWin_one_of_triangleFree htf hdeg hk).elim
  | m + 2 => exact_mod_cast Nat.le_add_left 2 m

/-- Witness: the complete graph on any nonempty vertex type has cop number `1`. -/
theorem copNumber_top [Nonempty V] : (⊤ : SimpleGraph V).copNumber = 1 := by
  obtain ⟨u⟩ := ‹Nonempty V›
  exact copNumber_eq_one_of_universal (u := u) fun _ hne ↦ hne.symm

/-- Witness: the `4`-cycle `cycleGraph 4` is `2`-cop-win (cops at `0` and `2` capture any robber
within `1` round). -/
theorem isCopWin_cycleGraph_four_two : (cycleGraph 4).IsCopWin 2 := by
  let c₀ : Fin 2 → Fin 4 := fun i ↦ if i = 0 then 0 else 2
  refine ⟨c₀, fun _ ↦ .of_forall_exists fun r' _ ↦ ?_⟩
  fin_cases r'
  · exact ⟨c₀, (cycleGraph 4).isLegalCopStep_refl c₀, .caught ⟨0, rfl⟩⟩
  · refine ⟨fun i ↦ if i = 0 then 1 else 2, ?_, .caught ⟨0, rfl⟩⟩
    intro i; fin_cases i
    · exact .inr (by decide)
    · exact .inl rfl
  · exact ⟨c₀, (cycleGraph 4).isLegalCopStep_refl c₀, .caught ⟨1, rfl⟩⟩
  · refine ⟨fun i ↦ if i = 0 then 3 else 2, ?_, .caught ⟨0, rfl⟩⟩
    intro i; fin_cases i
    · exact .inr (by decide)
    · exact .inl rfl

/-- Witness: the `4`-cycle `cycleGraph 4` has cop number `2`. -/
theorem copNumber_cycleGraph_four : (cycleGraph 4).copNumber = 2 := by
  have hle : (cycleGraph 4).copNumber ≤ 2 :=
    (cycleGraph 4).copNumber_le_of_isCopWin isCopWin_cycleGraph_four_two
  have htf : (cycleGraph 4).CliqueFree 3 := by
    intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, _⟩ := is3Clique_iff.mp hs
    have hnot : ∀ x y z : Fin 4,
        ¬ ((cycleGraph 4).Adj x y ∧ (cycleGraph 4).Adj x z ∧ (cycleGraph 4).Adj y z) := by
      decide
    exact hnot a b c ⟨hab, hac, hbc⟩
  have hdeg : ∀ v : Fin 4, ∃ w₁ w₂ : Fin 4,
      w₁ ≠ w₂ ∧ (cycleGraph 4).Adj v w₁ ∧ (cycleGraph 4).Adj v w₂ := by
    intro v
    fin_cases v
    · exact ⟨3, 1, by decide, by decide, by decide⟩
    · exact ⟨0, 2, by decide, by decide, by decide⟩
    · exact ⟨1, 3, by decide, by decide, by decide⟩
    · exact ⟨2, 0, by decide, by decide, by decide⟩
  have hge : (2 : ℕ∞) ≤ (cycleGraph 4).copNumber :=
    two_le_copNumber_of_triangleFree htf hdeg
  exact le_antisymm hle hge

end TriangleFreeAndWitnesses

end SimpleGraph
