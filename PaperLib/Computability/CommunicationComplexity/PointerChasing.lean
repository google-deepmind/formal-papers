module

public import Mathlib.Algebra.Group.Even
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Set.Prod

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Pointer Chasing and Round-Bounded Communication Protocols

Canonical two-party pointer chasing functions on `Fin n → Fin n` together with internal-node
combinatorial rectangles and round complexity for binary communication protocols `Protocol`:

1. **Pointer chasing**: recursive pointer trajectory `pointerAt`, pointer parity `pointerParity`
   (matching 1-indexed parity `(z + 1) mod 2`), and Boolean `k`-step pointer chasing function
   `pointerChase`, together with sharp parity fiber counts `card_filter_pointerParity_le` and
   `card_filter_pointerParity_eq_half_of_even`.
2. **Protocol-tree vertex rectangles**: subtree lookup `subtreeAt`, path reachability
   `reachesNode`, Alice and Bob vertex projections `nodeAlice` and `nodeBob`, and rectangle
   factorization `reachesNode_iff_mem_rect` and `setOf_reachesNode_eq_prod`.
3. **Round complexity and round-padding normalization**: `StartsWithAlice`, `roundsFrom`,
   `HasExactRoundsEveryPath`, lower bound `roundsFrom_le_depth` when Alice speaks first, and
   `padToExactRounds` normalizing any protocol with `roundsFrom turn p ≤ R` to an equivalent
   protocol with exact `R` rounds on every root-to-leaf path and depth at most `p.depth + R`
   (at most `2 * p.depth` when `R ≤ p.depth`).

All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.CommunicationComplexity.pointerAt`: `r`-step pointer position in `Fin n`.
- `PaperLib.CommunicationComplexity.pointerParity`: Boolean parity corresponding to 1-indexed
  `(z + 1) mod 2`.
- `PaperLib.CommunicationComplexity.pointerChase`: `k`-step Boolean pointer chasing function.
- `PaperLib.CommunicationComplexity.subtreeAt`: subtree at a binary path `v : List Bool` in a
  communication protocol.
- `PaperLib.CommunicationComplexity.reachesNode`, `PaperLib.CommunicationComplexity.nodeAlice`,
  `PaperLib.CommunicationComplexity.nodeBob`: input reachability and rectangle sides of a protocol
  tree vertex.
- `PaperLib.CommunicationComplexity.StartsWithAlice`, `PaperLib.CommunicationComplexity.roundsFrom`,
  `PaperLib.CommunicationComplexity.HasExactRoundsEveryPath`: speaker-turn round measures and
  exact-round path invariant.
- `PaperLib.CommunicationComplexity.padToExactRounds`: canonical padding of a round-bounded
  protocol to exact `R` non-empty rounds along every syntactic branch.

## Main results

- `PaperLib.CommunicationComplexity.card_filter_pointerParity_le`,
  `PaperLib.CommunicationComplexity.card_filter_pointerParity_eq_half_of_even`: parity fiber
  cardinalities in `Fin n`.
- `PaperLib.CommunicationComplexity.reachesNode_iff_mem_rect`,
  `PaperLib.CommunicationComplexity.setOf_reachesNode_eq_prod`: inputs reaching any vertex form a
  combinatorial rectangle.
- `PaperLib.CommunicationComplexity.roundsFrom_le_depth`: round complexity is at most tree depth
  when Alice speaks first.
- `PaperLib.CommunicationComplexity.run_padToExactRounds`,
  `PaperLib.CommunicationComplexity.hasExactRoundsEveryPath_padToExactRounds`,
  `PaperLib.CommunicationComplexity.depth_padToExactRounds_le`: correctness and depth bound for
  round normalization.

## References

* Noam Nisan and Avi Wigderson, *Rounds in communication complexity revisited*,
  SIAM J. Comput. 22 (1993), no. 1, 211–219, doi:10.1137/0222016 (preliminary version in
  STOC 1991, 419–429).
* Eyal Kushilevitz and Noam Nisan, *Communication Complexity*, Cambridge University Press,
  1997, ISBN 0-521-56067-5.
* Anup Rao and Amir Yehudayoff, *Communication Complexity: and Applications*, Cambridge
  University Press, 2020, ISBN 978-1-108-49798-5.
-/

public section

namespace PaperLib.CommunicationComplexity

open Finset

/-- Deterministic two-party binary communication protocol tree on inputs `X × Y` with outputs in
`Z`. -/
inductive Protocol (X Y Z : Type*) where
  /-- Leaf outputting a constant value `z : Z`. -/
  | output (z : Z) : Protocol X Y Z
  /-- Alice sends a bit `send x` and branches to `p₀` (on `false`) or `p₁` (on `true`). -/
  | alice (send : X → Bool) (p₀ p₁ : Protocol X Y Z) : Protocol X Y Z
  /-- Bob sends a bit `send y` and branches to `p₀` (on `false`) or `p₁` (on `true`). -/
  | bob (send : Y → Bool) (p₀ p₁ : Protocol X Y Z) : Protocol X Y Z

namespace Protocol

/-- Output computed by a deterministic protocol on input pair `(x, y)`. -/
@[expose]
def run {X Y Z : Type*} : Protocol X Y Z → X → Y → Z
  | .output z, _, _ => z
  | .alice send p₀ p₁, x, y => if send x then p₁.run x y else p₀.run x y
  | .bob send p₀ p₁, x, y => if send y then p₁.run x y else p₀.run x y

@[simp] theorem run_output {X Y Z : Type*} (z : Z) (x : X) (y : Y) :
    (Protocol.output z : Protocol X Y Z).run x y = z := rfl

@[simp] theorem run_alice {X Y Z : Type*} (send : X → Bool) (p₀ p₁ : Protocol X Y Z)
    (x : X) (y : Y) :
    (Protocol.alice send p₀ p₁).run x y = if send x then p₁.run x y else p₀.run x y := rfl

@[simp] theorem run_bob {X Y Z : Type*} (send : Y → Bool) (p₀ p₁ : Protocol X Y Z)
    (x : X) (y : Y) :
    (Protocol.bob send p₀ p₁).run x y = if send y then p₁.run x y else p₀.run x y := rfl

/-- Worst-case communication depth (height) of a protocol tree. -/
@[expose]
def depth {X Y Z : Type*} : Protocol X Y Z → ℕ
  | .output _ => 0
  | .alice _ p₀ p₁ => max p₀.depth p₁.depth + 1
  | .bob _ p₀ p₁ => max p₀.depth p₁.depth + 1

@[simp] theorem depth_output {X Y Z : Type*} (z : Z) :
    (Protocol.output z : Protocol X Y Z).depth = 0 := rfl

@[simp] theorem depth_alice {X Y Z : Type*} (send : X → Bool) (p₀ p₁ : Protocol X Y Z) :
    (Protocol.alice send p₀ p₁).depth = max p₀.depth p₁.depth + 1 := rfl

@[simp] theorem depth_bob {X Y Z : Type*} (send : Y → Bool) (p₀ p₁ : Protocol X Y Z) :
    (Protocol.bob send p₀ p₁).depth = max p₀.depth p₁.depth + 1 := rfl

end Protocol

/-! ### 1. Pointer Chasing Function and Parity Counts -/

section PointerChasing

/-- Recursive `r`-step pointer position on `Fin n` (`n ≥ 1`): starts at `0` (representing `1` in
`{1, ..., n}`), applies `fA` at odd steps `r > 0`, and applies `fB` at even steps `r > 0`. -/
@[expose]
def pointerAt {n : ℕ} [NeZero n] : ℕ → (Fin n → Fin n) → (Fin n → Fin n) → Fin n
  | 0, _, _ => 0
  | r + 1, fA, fB =>
    if r % 2 = 0 then fA (pointerAt r fA fB) else fB (pointerAt r fA fB)

@[simp]
theorem pointerAt_zero {n : ℕ} [NeZero n] (fA fB : Fin n → Fin n) :
    pointerAt 0 fA fB = 0 := by
  rfl

/-- At an odd step `r + 1` (i.e. `r % 2 = 0`), `pointerAt` evaluates Alice's function `fA`. -/
theorem pointerAt_succ_of_even {n : ℕ} [NeZero n] {r : ℕ} (hr : r % 2 = 0)
    (fA fB : Fin n → Fin n) :
    pointerAt (r + 1) fA fB = fA (pointerAt r fA fB) := by
  simp [pointerAt, hr]

/-- At an even step `r + 1` (i.e. `r % 2 = 1`), `pointerAt` evaluates Bob's function `fB`. -/
theorem pointerAt_succ_of_odd {n : ℕ} [NeZero n] {r : ℕ} (hr : r % 2 = 1)
    (fA fB : Fin n → Fin n) :
    pointerAt (r + 1) fA fB = fB (pointerAt r fA fB) := by
  have hne : r % 2 ≠ 0 := by omega
  simp [pointerAt, hne]

/-- Boolean parity of a pointer `z : Fin n` under the canonical 1-indexed bijection
`z ↦ z.val + 1 ∈ {1, ..., n}` (`true` iff `(z.val + 1) mod 2 = 1`). -/
@[expose]
def pointerParity {n : ℕ} (z : Fin n) : Bool :=
  decide ((z.val + 1) % 2 = 1)

/-- The `k`-step Boolean pointer chasing function
`PC_k : (Fin n → Fin n) → (Fin n → Fin n) → Bool`. -/
@[expose]
def pointerChase {n : ℕ} [NeZero n] (k : ℕ) (fA fB : Fin n → Fin n) : Bool :=
  pointerParity (pointerAt k fA fB)

@[simp]
theorem pointerChase_apply {n : ℕ} [NeZero n] (k : ℕ) (fA fB : Fin n → Fin n) :
    pointerChase k fA fB = pointerParity (pointerAt k fA fB) := by
  rfl

/-- For every `n : ℕ` and `b : Bool`, at most `(n + 1) / 2` elements of `Fin n` have
`pointerParity z = b`. -/
theorem card_filter_pointerParity_le (n : ℕ) (b : Bool) :
    #(Finset.univ.filter fun z : Fin n ↦ pointerParity z = b) ≤ (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ m _ =>
    by_cases hm : m = 0
    · subst hm
      cases b <;> decide
    · cases m with
      | zero => contradiction
      | succ k =>
        have hinj : ∃ f : {z : Fin (k + 2) // pointerParity z = b} → Fin ((k + 3) / 2),
            Function.Injective f := by
          refine ⟨fun z ↦ ⟨z.val.val / 2, by omega⟩, fun z₁ z₂ h ↦ ?_⟩
          apply Subtype.ext
          apply Fin.ext
          have hdiv : z₁.val.val / 2 = z₂.val.val / 2 := Fin.mk.inj h
          have hp₁ := z₁.property
          have hp₂ := z₂.property
          simp only [pointerParity] at hp₁ hp₂
          cases b
          · simp only [decide_eq_false_iff_not] at hp₁ hp₂
            omega
          · simp only [decide_eq_true_eq] at hp₁ hp₂
            omega
        obtain ⟨f, hf⟩ := hinj
        have hc := Fintype.card_le_of_injective f hf
        simpa [Fintype.card_subtype] using hc

/-- When `n` is even, exactly `n / 2` elements of `Fin n` have `pointerParity z = b` for each
`b : Bool`. -/
theorem card_filter_pointerParity_eq_half_of_even {n : ℕ} (hn : Even n) (b : Bool) :
    #(Finset.univ.filter fun z : Fin n ↦ pointerParity z = b) = n / 2 := by
  have hsum : #(Finset.univ.filter fun z : Fin n ↦ pointerParity z = true) +
      #(Finset.univ.filter fun z : Fin n ↦ pointerParity z = false) = n := by
    have hcomp := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (p := fun z ↦ pointerParity z = true)
    simpa [Bool.not_eq_true] using hcomp
  obtain ⟨m, rfl⟩ := hn
  have hhalf : (m + m + 1) / 2 = m := by omega
  have ht := card_filter_pointerParity_le (m + m) true
  have hf := card_filter_pointerParity_le (m + m) false
  rw [hhalf] at ht hf
  have h2m : (m + m) / 2 = m := by omega
  rw [h2m]
  cases b <;> omega

end PointerChasing

/-! ### 2. Protocol-Tree Vertex Rectangles -/

section NodeRectangles

variable {X Y Z : Type*}

/-- Subtree reached at binary transcript prefix `v : List Bool` from the root of `p` (`none` if `v`
extends past a leaf). -/
@[expose]
def subtreeAt : Protocol X Y Z → List Bool → Option (Protocol X Y Z)
  | p, [] => some p
  | .output _, _ :: _ => none
  | .alice _ p₀ p₁, b :: bs => subtreeAt (cond b p₁ p₀) bs
  | .bob _ p₀ p₁, b :: bs => subtreeAt (cond b p₁ p₀) bs

/-- Input pair `(x, y)` reaches vertex `v : List Bool` during execution of `p`. -/
@[expose]
def reachesNode : Protocol X Y Z → List Bool → X → Y → Prop
  | _, [], _, _ => True
  | .output _, _ :: _, _, _ => False
  | .alice send p₀ p₁, b :: bs, x, y => send x = b ∧ reachesNode (cond b p₁ p₀) bs x y
  | .bob send p₀ p₁, b :: bs, x, y => send y = b ∧ reachesNode (cond b p₁ p₀) bs x y

/-- Alice's side `X_v` of the rectangle of inputs reaching vertex `v` in `p`. -/
@[expose]
def nodeAlice : Protocol X Y Z → List Bool → Set X
  | _, [] => Set.univ
  | .output _, _ :: _ => ∅
  | .alice send p₀ p₁, b :: bs => {x | send x = b} ∩ nodeAlice (cond b p₁ p₀) bs
  | .bob _ p₀ p₁, b :: bs => nodeAlice (cond b p₁ p₀) bs

/-- Bob's side `Y_v` of the rectangle of inputs reaching vertex `v` in `p`. -/
@[expose]
def nodeBob : Protocol X Y Z → List Bool → Set Y
  | _, [] => Set.univ
  | .output _, _ :: _ => ∅
  | .alice _ p₀ p₁, b :: bs => nodeBob (cond b p₁ p₀) bs
  | .bob send p₀ p₁, b :: bs => {y | send y = b} ∩ nodeBob (cond b p₁ p₀) bs

/-- **Vertex rectangle factorization**: `(x, y)` reaches vertex `v` in `p` if and only if
`x ∈ nodeAlice p v` and `y ∈ nodeBob p v`. -/
theorem reachesNode_iff_mem_rect (p : Protocol X Y Z) (v : List Bool) (x : X) (y : Y) :
    reachesNode p v x y ↔ x ∈ nodeAlice p v ∧ y ∈ nodeBob p v := by
  induction v generalizing p with
  | nil => simp [reachesNode, nodeAlice, nodeBob]
  | cons b bs ih =>
    cases p with
    | output _ => simp [reachesNode, nodeAlice, nodeBob]
    | alice send p₀ p₁ =>
      simp only [reachesNode, nodeAlice, nodeBob, Set.mem_inter_iff, Set.mem_ofPred_eq, ih]
      tauto
    | bob send p₀ p₁ =>
      simp only [reachesNode, nodeAlice, nodeBob, Set.mem_inter_iff, Set.mem_ofPred_eq, ih]
      tauto

/-- The set of input pairs `(x, y)` reaching any vertex `v` in `p` is the combinatorial rectangle
`nodeAlice p v ×ˢ nodeBob p v`. -/
theorem setOf_reachesNode_eq_prod (p : Protocol X Y Z) (v : List Bool) :
    {q : X × Y | reachesNode p v q.1 q.2} = nodeAlice p v ×ˢ nodeBob p v := by
  ext ⟨x, y⟩
  exact reachesNode_iff_mem_rect p v x y

/-- If `v` leads to subtree `u`, running `p` on any `(x, y)` reaching `v` equals running `u` on
`(x, y)`. -/
theorem run_eq_of_subtreeAt {p u : Protocol X Y Z} {v : List Bool} {x : X} {y : Y}
    (hsub : subtreeAt p v = some u) (hreach : reachesNode p v x y) :
    p.run x y = u.run x y := by
  induction v generalizing p with
  | nil =>
    simp only [subtreeAt, Option.some.injEq] at hsub
    rw [hsub]
  | cons b bs ih =>
    cases p with
    | output _ => cases hreach
    | alice send p₀ p₁ =>
      obtain ⟨hb, hreach'⟩ := hreach
      simp only [Protocol.run_alice, hb]
      cases b <;> exact ih hsub hreach'
    | bob send p₀ p₁ =>
      obtain ⟨hb, hreach'⟩ := hreach
      simp only [Protocol.run_bob, hb]
      cases b <;> exact ih hsub hreach'

end NodeRectangles

/-! ### 3. Round Complexity and Round-Padding Normalization -/

section RoundComplexity

variable {X Y Z : Type*}

/-- Predicate asserting that if `p` sends any messages, Alice speaks at the root (`p` is not a
root `.bob` node). -/
@[expose]
def StartsWithAlice : Protocol X Y Z → Prop
  | .bob _ _ _ => False
  | _ => True

/-- Number of speaker rounds of `p` when starting from speaker turn `turn` (`true` for Alice,
`false` for Bob). Leaf `.output` nodes use `0` rounds. -/
@[expose]
def roundsFrom : Bool → Protocol X Y Z → ℕ
  | _, .output _ => 0
  | true, .alice _ p₀ p₁ => max (max (roundsFrom true p₀) (roundsFrom true p₁)) 1
  | true, .bob _ p₀ p₁ => max (max (roundsFrom false p₀) (roundsFrom false p₁)) 1 + 1
  | false, .bob _ p₀ p₁ => max (max (roundsFrom false p₀) (roundsFrom false p₁)) 1
  | false, .alice _ p₀ p₁ => max (max (roundsFrom true p₀) (roundsFrom true p₁)) 1 + 1

@[simp]
theorem roundsFrom_output (turn : Bool) (z : Z) :
    roundsFrom turn (.output z : Protocol X Y Z) = 0 := by
  rfl

private theorem roundsFrom_active_le_depth : ∀ (p : Protocol X Y Z) (turn : Bool),
    (match turn, p with
      | true, .bob _ _ _ => False
      | false, .alice _ _ _ => False
      | _, _ => True) →
      roundsFrom turn p ≤ p.depth
  | .output _, _, _ => le_rfl
  | .alice _ _ _, false, h => False.elim h
  | .bob _ _ _, true, h => False.elim h
  | .alice _ p₀ p₁, true, _ => by
    simp only [roundsFrom, Protocol.depth_alice]
    have h₀ : roundsFrom true p₀ ≤ p₀.depth + 1 := by
      cases p₀ with
      | output _ => simp
      | alice _ _ _ => exact (roundsFrom_active_le_depth _ true trivial).trans (Nat.le_succ _)
      | bob s' q₀ q₁ =>
        have hq := roundsFrom_active_le_depth (.bob s' q₀ q₁) false trivial
        simp only [roundsFrom] at hq ⊢
        omega
    have h₁ : roundsFrom true p₁ ≤ p₁.depth + 1 := by
      cases p₁ with
      | output _ => simp
      | alice _ _ _ => exact (roundsFrom_active_le_depth _ true trivial).trans (Nat.le_succ _)
      | bob s' q₀ q₁ =>
        have hq := roundsFrom_active_le_depth (.bob s' q₀ q₁) false trivial
        simp only [roundsFrom] at hq ⊢
        omega
    omega
  | .bob _ p₀ p₁, false, _ => by
    simp only [roundsFrom, Protocol.depth_bob]
    have h₀ : roundsFrom false p₀ ≤ p₀.depth + 1 := by
      cases p₀ with
      | output _ => simp
      | bob _ _ _ => exact (roundsFrom_active_le_depth _ false trivial).trans (Nat.le_succ _)
      | alice s' q₀ q₁ =>
        have hq := roundsFrom_active_le_depth (.alice s' q₀ q₁) true trivial
        simp only [roundsFrom] at hq ⊢
        omega
    have h₁ : roundsFrom false p₁ ≤ p₁.depth + 1 := by
      cases p₁ with
      | output _ => simp
      | bob _ _ _ => exact (roundsFrom_active_le_depth _ false trivial).trans (Nat.le_succ _)
      | alice s' q₀ q₁ =>
        have hq := roundsFrom_active_le_depth (.alice s' q₀ q₁) true trivial
        simp only [roundsFrom] at hq ⊢
        omega
    omega

/-- For any protocol where Alice speaks first (`StartsWithAlice p`), the round complexity
`roundsFrom true p` is at most the communication complexity `p.depth`. -/
theorem roundsFrom_le_depth {p : Protocol X Y Z} (hA : StartsWithAlice p) :
    roundsFrom true p ≤ p.depth :=
  roundsFrom_active_le_depth p true (by cases p <;> simp [StartsWithAlice] at hA ⊢)

/-- Two-state structural predicate: when `inRound = true`, the current speaker `turn` has already
sent at least one bit in the active round and `r` further speaker switches must occur on every
branch before reaching a leaf; when `inRound = false`, `r` non-empty alternating rounds starting
with `turn` must occur on every branch. -/
@[expose]
def HasExactRoundsIn : Bool → ℕ → Bool → Protocol X Y Z → Prop
  | false, 0, _, .output _ => True
  | false, 0, _, _ => False
  | false, r + 1, true, .alice _ p₀ p₁ =>
    HasExactRoundsIn true r true p₀ ∧ HasExactRoundsIn true r true p₁
  | false, _ + 1, true, _ => False
  | false, r + 1, false, .bob _ p₀ p₁ =>
    HasExactRoundsIn true r false p₀ ∧ HasExactRoundsIn true r false p₁
  | false, _ + 1, false, _ => False
  | true, 0, _, .output _ => True
  | true, _ + 1, _, .output _ => False
  | true, r, true, .alice _ p₀ p₁ =>
    HasExactRoundsIn true r true p₀ ∧ HasExactRoundsIn true r true p₁
  | true, 0, true, .bob _ _ _ => False
  | true, r + 1, true, .bob _ p₀ p₁ =>
    HasExactRoundsIn true r false p₀ ∧ HasExactRoundsIn true r false p₁
  | true, r, false, .bob _ p₀ p₁ =>
    HasExactRoundsIn true r false p₀ ∧ HasExactRoundsIn true r false p₁
  | true, 0, false, .alice _ _ _ => False
  | true, r + 1, false, .alice _ p₀ p₁ =>
    HasExactRoundsIn true r true p₀ ∧ HasExactRoundsIn true r true p₁

/-- Every syntactic root-to-leaf path in `p` executes `R` non-empty alternating speaker rounds
starting with `turn`. -/
@[expose]
def HasExactRoundsEveryPath (R : ℕ) (turn : Bool) (p : Protocol X Y Z) : Prop :=
  HasExactRoundsIn false R turn p

/-- Dummy `r`-switch alternating tail outputting `z` after `r` 1-bit dummy turns starting with
`!turn`. -/
private def padSwitches (z : Z) : ℕ → Bool → Protocol X Y Z
  | 0, _ => .output z
  | r + 1, turn =>
    if turn then
      .bob (fun _ ↦ false) (padSwitches z r false) (padSwitches z r false)
    else
      .alice (fun _ ↦ false) (padSwitches z r true) (padSwitches z r true)

private theorem run_padSwitches (z : Z) (r : ℕ) (turn : Bool) (x : X) (y : Y) :
    (padSwitches (X := X) (Y := Y) z r turn).run x y = z := by
  induction r generalizing turn with
  | zero => rfl
  | succ r ih =>
    cases turn <;> simp [padSwitches, ih]

private theorem depth_padSwitches (z : Z) (r : ℕ) (turn : Bool) :
    (padSwitches (X := X) (Y := Y) z r turn).depth = r := by
  induction r generalizing turn with
  | zero => rfl
  | succ r ih =>
    cases turn <;> simp [padSwitches, ih]

private theorem hasExactRoundsIn_padSwitches (z : Z) (r : ℕ) (turn : Bool) :
    HasExactRoundsIn true r turn (padSwitches (X := X) (Y := Y) z r turn) := by
  induction r generalizing turn with
  | zero => trivial
  | succ r ih =>
    cases turn <;> exact ⟨ih _, ih _⟩

/-- Pads an active round (`inRound = true`) of `turn` with `r` remaining switches on `p` when
`roundsFrom turn p ≤ r + 1`. -/
private def padActive : (r : ℕ) → (turn : Bool) → (p : Protocol X Y Z) → Protocol X Y Z
  | r, turn, .output z => padSwitches z r turn
  | r, true, .alice send p₀ p₁ => .alice send (padActive r true p₀) (padActive r true p₁)
  | 0, true, .bob _ p₀ _ => padActive 0 true p₀
  | r + 1, true, .bob send p₀ p₁ => .bob send (padActive r false p₀) (padActive r false p₁)
  | r, false, .bob send p₀ p₁ => .bob send (padActive r false p₀) (padActive r false p₁)
  | 0, false, .alice _ p₀ _ => padActive 0 false p₀
  | r + 1, false, .alice send p₀ p₁ => .alice send (padActive r true p₀) (padActive r true p₁)

private theorem padActive_spec : ∀ (p : Protocol X Y Z) (r : ℕ) (turn : Bool),
    roundsFrom turn p ≤ r + 1 →
      (∀ x y, (padActive r turn p).run x y = p.run x y) ∧
      HasExactRoundsIn true r turn (padActive r turn p) ∧
      (padActive r turn p).depth ≤ p.depth + r
  | .output z, r, turn, _ =>
    ⟨fun x y ↦ run_padSwitches z r turn x y,
      hasExactRoundsIn_padSwitches z r turn,
      by simp [padActive, depth_padSwitches]⟩
  | .alice send p₀ p₁, r, true, h => by
    simp only [roundsFrom] at h
    have h₀ : roundsFrom true p₀ ≤ r + 1 := by omega
    have h₁ : roundsFrom true p₁ ≤ r + 1 := by omega
    obtain ⟨hr₀, he₀, hd₀⟩ := padActive_spec p₀ r true h₀
    obtain ⟨hr₁, he₁, hd₁⟩ := padActive_spec p₁ r true h₁
    refine ⟨fun x y ↦ ?_, by simpa [padActive, HasExactRoundsIn] using ⟨he₀, he₁⟩, ?_⟩
    · simp only [padActive, Protocol.run_alice]
      cases send x <;> simp [hr₀, hr₁]
    · simp only [padActive, Protocol.depth_alice]
      omega
  | .bob _ _ _, 0, true, h => by
    simp only [roundsFrom] at h
    omega
  | .bob send p₀ p₁, r + 1, true, h => by
    simp only [roundsFrom] at h
    have h₀ : roundsFrom false p₀ ≤ r + 1 := by omega
    have h₁ : roundsFrom false p₁ ≤ r + 1 := by omega
    obtain ⟨hr₀, he₀, hd₀⟩ := padActive_spec p₀ r false h₀
    obtain ⟨hr₁, he₁, hd₁⟩ := padActive_spec p₁ r false h₁
    refine ⟨fun x y ↦ ?_, by simpa [padActive, HasExactRoundsIn] using ⟨he₀, he₁⟩, ?_⟩
    · simp only [padActive, Protocol.run_bob]
      cases send y <;> simp [hr₀, hr₁]
    · simp only [padActive, Protocol.depth_bob]
      omega
  | .bob send p₀ p₁, r, false, h => by
    simp only [roundsFrom] at h
    have h₀ : roundsFrom false p₀ ≤ r + 1 := by omega
    have h₁ : roundsFrom false p₁ ≤ r + 1 := by omega
    obtain ⟨hr₀, he₀, hd₀⟩ := padActive_spec p₀ r false h₀
    obtain ⟨hr₁, he₁, hd₁⟩ := padActive_spec p₁ r false h₁
    refine ⟨fun x y ↦ ?_, by simpa [padActive, HasExactRoundsIn] using ⟨he₀, he₁⟩, ?_⟩
    · simp only [padActive, Protocol.run_bob]
      cases send y <;> simp [hr₀, hr₁]
    · simp only [padActive, Protocol.depth_bob]
      omega
  | .alice _ _ _, 0, false, h => by
    simp only [roundsFrom] at h
    omega
  | .alice send p₀ p₁, r + 1, false, h => by
    simp only [roundsFrom] at h
    have h₀ : roundsFrom true p₀ ≤ r + 1 := by omega
    have h₁ : roundsFrom true p₁ ≤ r + 1 := by omega
    obtain ⟨hr₀, he₀, hd₀⟩ := padActive_spec p₀ r true h₀
    obtain ⟨hr₁, he₁, hd₁⟩ := padActive_spec p₁ r true h₁
    refine ⟨fun x y ↦ ?_, by simpa [padActive, HasExactRoundsIn] using ⟨he₀, he₁⟩, ?_⟩
    · simp only [padActive, Protocol.run_alice]
      cases send x <;> simp [hr₀, hr₁]
    · simp only [padActive, Protocol.depth_alice]
      omega

/-- Canonical padding normalizing any protocol `p` with `roundsFrom turn p ≤ R` into an equivalent
protocol satisfying `HasExactRoundsEveryPath R turn` with depth at most `p.depth + R`. -/
def padToExactRounds : (R : ℕ) → (turn : Bool) → Protocol X Y Z → Protocol X Y Z
  | 0, _, p => p
  | r + 1, true, .alice send p₀ p₁ => .alice send (padActive r true p₀) (padActive r true p₁)
  | r + 1, true, p => .alice (fun _ ↦ false) (padActive r true p) (padActive r true p)
  | r + 1, false, .bob send p₀ p₁ => .bob send (padActive r false p₀) (padActive r false p₁)
  | r + 1, false, p => .bob (fun _ ↦ false) (padActive r false p) (padActive r false p)

/-- Padding to `R` rounds preserves the computed function `run` on every input pair. -/
theorem run_padToExactRounds {R : ℕ} {turn : Bool} {p : Protocol X Y Z}
    (hR : roundsFrom turn p ≤ R) (x : X) (y : Y) :
    (padToExactRounds R turn p).run x y = p.run x y := by
  cases R with
  | zero => rfl
  | succ r =>
    cases turn with
    | true =>
      cases p with
      | alice send p₀ p₁ =>
        simp only [roundsFrom] at hR
        obtain ⟨hr₀, _, _⟩ := padActive_spec p₀ r true (by omega)
        obtain ⟨hr₁, _, _⟩ := padActive_spec p₁ r true (by omega)
        simp only [padToExactRounds, Protocol.run_alice]
        cases send x <;> simp [hr₀, hr₁]
      | output z =>
        obtain ⟨hr, _, _⟩ := padActive_spec (.output z) r true hR
        simpa [padToExactRounds] using hr x y
      | bob send p₀ p₁ =>
        obtain ⟨hr, _, _⟩ := padActive_spec (.bob send p₀ p₁) r true hR
        simpa [padToExactRounds] using hr x y
    | false =>
      cases p with
      | bob send p₀ p₁ =>
        simp only [roundsFrom] at hR
        obtain ⟨hr₀, _, _⟩ := padActive_spec p₀ r false (by omega)
        obtain ⟨hr₁, _, _⟩ := padActive_spec p₁ r false (by omega)
        simp only [padToExactRounds, Protocol.run_bob]
        cases send y <;> simp [hr₀, hr₁]
      | output z =>
        obtain ⟨hr, _, _⟩ := padActive_spec (.output z) r false hR
        simpa [padToExactRounds] using hr x y
      | alice send p₀ p₁ =>
        obtain ⟨hr, _, _⟩ := padActive_spec (.alice send p₀ p₁) r false hR
        simpa [padToExactRounds] using hr x y

/-- Padding to `R` rounds guarantees `HasExactRoundsEveryPath R turn` on every root-to-leaf
branch. -/
theorem hasExactRoundsEveryPath_padToExactRounds {R : ℕ} {turn : Bool} {p : Protocol X Y Z}
    (hR : roundsFrom turn p ≤ R) :
    HasExactRoundsEveryPath R turn (padToExactRounds R turn p) := by
  cases R with
  | zero =>
    cases p with
    | output _ => trivial
    | alice _ _ _ =>
      cases turn <;> (simp only [roundsFrom] at hR; omega)
    | bob _ _ _ =>
      cases turn <;> (simp only [roundsFrom] at hR; omega)
  | succ r =>
    cases turn with
    | true =>
      cases p with
      | alice send p₀ p₁ =>
        simp only [roundsFrom] at hR
        exact ⟨(padActive_spec p₀ r true (by omega)).2.1,
          (padActive_spec p₁ r true (by omega)).2.1⟩
      | output z =>
        have he := (padActive_spec (.output z : Protocol X Y Z) r true hR).2.1
        exact ⟨he, he⟩
      | bob send p₀ p₁ =>
        have he := (padActive_spec (.bob send p₀ p₁) r true hR).2.1
        exact ⟨he, he⟩
    | false =>
      cases p with
      | bob send p₀ p₁ =>
        simp only [roundsFrom] at hR
        exact ⟨(padActive_spec p₀ r false (by omega)).2.1,
          (padActive_spec p₁ r false (by omega)).2.1⟩
      | output z =>
        have he := (padActive_spec (.output z : Protocol X Y Z) r false hR).2.1
        exact ⟨he, he⟩
      | alice send p₀ p₁ =>
        have he := (padActive_spec (.alice send p₀ p₁) r false hR).2.1
        exact ⟨he, he⟩

/-- Padding `p` to `R` rounds increases `depth` by at most `R`. -/
theorem depth_padToExactRounds_le {R : ℕ} {turn : Bool} {p : Protocol X Y Z}
    (hR : roundsFrom turn p ≤ R) :
    (padToExactRounds R turn p).depth ≤ p.depth + R := by
  cases R with
  | zero => simp [padToExactRounds]
  | succ r =>
    cases turn with
    | true =>
      cases p with
      | alice send p₀ p₁ =>
        simp only [roundsFrom] at hR
        have hd₀ := (padActive_spec p₀ r true (by omega)).2.2
        have hd₁ := (padActive_spec p₁ r true (by omega)).2.2
        simp only [padToExactRounds, Protocol.depth_alice]
        omega
      | output z =>
        have hd := (padActive_spec (.output z : Protocol X Y Z) r true hR).2.2
        simp only [padToExactRounds, Protocol.depth_alice, max_self, Protocol.depth_output] at hd ⊢
        omega
      | bob send p₀ p₁ =>
        have hd := (padActive_spec (.bob send p₀ p₁) r true hR).2.2
        simp only [padToExactRounds, Protocol.depth_alice, max_self]
        omega
    | false =>
      cases p with
      | bob send p₀ p₁ =>
        simp only [roundsFrom] at hR
        have hd₀ := (padActive_spec p₀ r false (by omega)).2.2
        have hd₁ := (padActive_spec p₁ r false (by omega)).2.2
        simp only [padToExactRounds, Protocol.depth_bob]
        omega
      | output z =>
        have hd := (padActive_spec (.output z : Protocol X Y Z) r false hR).2.2
        simp only [padToExactRounds, Protocol.depth_bob, max_self, Protocol.depth_output] at hd ⊢
        omega
      | alice send p₀ p₁ =>
        have hd := (padActive_spec (.alice send p₀ p₁) r false hR).2.2
        simp only [padToExactRounds, Protocol.depth_bob, max_self]
        omega

/-- When Alice speaks first and `p` has exact round complexity `R`, padding to `R` rounds
increases `depth` by at most a factor of `2`. -/
theorem depth_padToExactRounds_le_two_mul {R : ℕ} {p : Protocol X Y Z}
    (hA : StartsWithAlice p) (hR : roundsFrom true p = R) :
    (padToExactRounds R true p).depth ≤ 2 * p.depth := by
  have h1 := depth_padToExactRounds_le hR.le
  have h2 := hR ▸ roundsFrom_le_depth hA
  omega

/-- For `R ≥ 1` (or when `StartsWithAlice p`), `padToExactRounds R true p` satisfies
`StartsWithAlice`. -/
theorem startsWithAlice_padToExactRounds {R : ℕ} {p : Protocol X Y Z}
    (h : 1 ≤ R ∨ StartsWithAlice p) :
    StartsWithAlice (padToExactRounds R true p) := by
  cases R with
  | zero =>
    rcases h with h1 | hA
    · omega
    · exact hA
  | succ r =>
    cases p <;> trivial

example :
    let p : Protocol (Fin 4 → Fin 4) (Fin 4 → Fin 4) Bool :=
      .alice (fun x ↦ pointerParity (x 0)) (.output false) (.output true)
    StartsWithAlice p ∧ roundsFrom true p = 1 ∧ HasExactRoundsEveryPath 1 true p :=
  ⟨trivial, rfl, ⟨trivial, trivial⟩⟩

end RoundComplexity

end PaperLib.CommunicationComplexity
