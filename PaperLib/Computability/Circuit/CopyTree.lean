module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Nat.Log

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-!
# Wire Fan-Out Accounting and Boolean Binary Copy Trees

This module defines straight-line circuits and wire fan-out accounting
(`lineWireCount`, `programWireFanOut`, `circuitWireFanOut`, `HasMaxFanOut`) and constructs
the balanced binary copy tree `appendCopyTree` of unary Boolean `not` buffers over
`PaperLib.Circuits.Boolean.signature`.

## Main definitions

- `PaperLib.Circuits.lineWireCount`: number of argument slots of a `Line` reading a wire `w`.
- `PaperLib.Circuits.programWireFanOut`: total number of gate argument slots in a `Program` reading
  a wire `w`.
- `PaperLib.Circuits.circuitWireFanOut`: total number of gate and output slots in a `Circuit`
  reading a wire `w`.
- `PaperLib.Circuits.HasMaxFanOut`: predicate asserting that every wire in a `Circuit` has total
  fan-out at most `b`.
- `PaperLib.Circuits.notLine`: unary Boolean negation gate reading a wire `w`.
- `PaperLib.Circuits.CopyTreeResult`, `PaperLib.Circuits.appendCopyTree`,
  `PaperLib.Circuits.copyTreeUsage`: recursive binary copy-tree construction of `m` identical
  copies of a wire `w` using unary `not` buffers.

## Main results

- `PaperLib.Circuits.programWireFanOut_gate_last`,
  `PaperLib.Circuits.programWireFanOut_gate_castSucc`: fan-out update rules under gate appending.
- `PaperLib.Circuits.appendCopyTree_extra_le`: `appendCopyTree` adds at most `3 * m` gates.
- `PaperLib.Circuits.appendCopyTree_eval`: every copy wire evaluates to `w` and existing wires are
  preserved.
- `PaperLib.Circuits.appendCopyTree_depth`: every copy wire has depth at most
  `p.wireDepths w + 2 * Nat.clog 2 m`.
- `PaperLib.Circuits.appendCopyTree_usage`: joint fan-out and copy-slot usage stays at most `2` on
  all newly created wires and increases by at most `min m 2` on the root wire `w`.

## References

- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Chapter 6, Cambridge
  University Press, 2009.
- Y. Babichenko and A. Rubinstein, *Settling the Complexity of Nash Equilibrium in Congestion
  Games*, SIAM Journal on Computing, 2026, doi:10.1137/21m1430042.
-/

public section

namespace PaperLib.Circuits

open Finset

/-! ### 0. Self-contained straight-line circuits, depth, and Boolean signature -/

section CircuitDefs

/-- Algebraic gate signature with arities. -/
structure Signature where
  /-- Operation symbol type. -/
  Op : Type
  /-- Arity of each operation symbol. -/
  Arity : Op → ℕ

/-- Semantics of a gate signature `S` over carrier `α`. -/
abbrev Interpretation (S : Signature) (α : Type*) : Type _ :=
  (op : S.Op) → (Fin (S.Arity op) → α) → α

/-- Wire referencing either one of `n` primary inputs or one of `g` prior gates. -/
inductive Wire (n g : ℕ) where
  /-- Primary input wire `i : Fin n`. -/
  | input (i : Fin n) : Wire n g
  /-- Prior internal gate wire `j : Fin g`. -/
  | gate (j : Fin g) : Wire n g
  deriving DecidableEq

/-- Evaluate a wire given input values `x` and prior gate values `v`. -/
@[expose]
def Wire.elim {n g : ℕ} {α : Type*} (x : Fin n → α) (v : Fin g → α) : Wire n g → α
  | .input i => x i
  | .gate j => v j

/-- Embed a wire from stage `gateCount` into stage `gateCount + 1`. -/
@[expose]
def Wire.castSucc {inputCount gateCount : ℕ} :
    Wire inputCount gateCount → Wire inputCount (gateCount + 1)
  | .input i => .input i
  | .gate j => .gate j.castSucc

@[simp]
private theorem Wire.castSucc_input {n g : ℕ} (i : Fin n) :
    (Wire.input i : Wire n g).castSucc = .input i := rfl

@[simp]
private theorem Wire.castSucc_gate {n g : ℕ} (j : Fin g) :
    (Wire.gate j : Wire n g).castSucc = .gate j.castSucc := rfl

/-- Embed a wire from stage `gateCount` into stage `gateCount + e`. -/
@[expose]
def Wire.castAdd {inputCount gateCount : ℕ} (e : ℕ) :
    Wire inputCount gateCount → Wire inputCount (gateCount + e)
  | .input i => .input i
  | .gate j => .gate (j.castAdd e)

@[simp]
private theorem Wire.castAdd_input {n g e : ℕ} (i : Fin n) :
    (Wire.input i : Wire n g).castAdd e = .input i := rfl

@[simp]
private theorem Wire.castAdd_gate {n g e : ℕ} (j : Fin g) :
    (Wire.gate j : Wire n g).castAdd e = .gate (j.castAdd e) := rfl

/-- Renaming map on wires from `(n₁, g₁)` to `(n₂, g₂)`. -/
abbrev Wire.Renaming (n₁ g₁ n₂ g₂ : ℕ) : Type := Wire n₁ g₁ → Wire n₂ g₂

/-- Wire renaming corresponding to `Wire.castSucc`. -/
@[expose]
def Wire.Renaming.castSucc {n g : ℕ} : Wire.Renaming n g n (g + 1) := Wire.castSucc

/-- A single gate line at stage `g` with `n` inputs over signature `S`. -/
structure Line (S : Signature) (n g : ℕ) where
  /-- Gate operation symbol. -/
  op : S.Op
  /-- Input wires feeding this gate. -/
  wires : Fin (S.Arity op) → Wire n g

/-- Remap all argument wires of a gate line along `f`. -/
@[expose]
def Line.mapWires {S : Signature} {n₁ g₁ n₂ g₂ : ℕ} (f : Wire.Renaming n₁ g₁ n₂ g₂)
    (line : Line S n₁ g₁) : Line S n₂ g₂ where
  op := line.op
  wires j := f (line.wires j)

/-- Evaluate a gate line given input values `x` and prior gate values `v`. -/
@[expose]
def Line.eval {S : Signature} {n g : ℕ} {α : Type*} (I : Interpretation S α)
    (x : Fin n → α) (v : Fin g → α) (line : Line S n g) : α :=
  I line.op fun k ↦ Wire.elim x v (line.wires k)

/-- Depth of a gate line given the depths `d` of available wires. -/
@[expose]
def Line.depth {S : Signature} {n g : ℕ} (line : Line S n g) (d : Wire n g → ℕ) : ℕ :=
  (Fin.foldl (S.Arity line.op) (fun depth j ↦ max depth (d (line.wires j))) 0).succ

/-- Straight-line acyclic program of `g` gates over signature `S` on `n` inputs. -/
inductive Program (S : Signature) (n : ℕ) : ℕ → Type where
  /-- Empty program with `0` gates. -/
  | empty : Program S n 0
  /-- Extend a `g`-gate program by one gate line. -/
  | gate {g : ℕ} (p : Program S n g) (line : Line S n g) : Program S n (g + 1)

/-- View all `g` lines of a program with wires lifted to stage `g`. -/
@[expose]
def Program.lines {S : Signature} {n : ℕ} : {g : ℕ} → Program S n g → Fin g → Line S n g
  | _, .empty => Fin.elim0
  | _, .gate p line =>
    Fin.snoc (fun i ↦ (p.lines i).mapWires Wire.Renaming.castSucc)
      (line.mapWires Wire.Renaming.castSucc)

@[simp]
private theorem Program.lines_gate_last {S : Signature} {n g : ℕ} (p : Program S n g)
    (line : Line S n g) :
    (p.gate line).lines (Fin.last g) = line.mapWires Wire.Renaming.castSucc := by
  simp [Program.lines]

@[simp]
private theorem Program.lines_gate_castSucc {S : Signature} {n g : ℕ} (p : Program S n g)
    (line : Line S n g) (i : Fin g) :
    (p.gate line).lines i.castSucc = (p.lines i).mapWires Wire.Renaming.castSucc := by
  simp [Program.lines]

/-- Evaluate all internal gates of a straight-line program in topological order. -/
@[expose]
def Program.eval {S : Signature} {n : ℕ} {α : Type*} (I : Interpretation S α)
    (x : Fin n → α) : {g : ℕ} → Program S n g → Fin g → α
  | _, .empty => Fin.elim0
  | _, .gate p line =>
    let prev := p.eval I x
    Fin.snoc prev (line.eval I x prev)

@[simp]
private theorem Program.eval_gate_last {S : Signature} {n g : ℕ} {α : Type*}
    (I : Interpretation S α) (x : Fin n → α) (p : Program S n g) (line : Line S n g) :
    (p.gate line).eval I x (Fin.last g) = line.eval I x (p.eval I x) := by
  simp [Program.eval]

@[simp]
private theorem Program.eval_gate_castSucc {S : Signature} {n g : ℕ} {α : Type*}
    (I : Interpretation S α) (x : Fin n → α) (p : Program S n g) (line : Line S n g)
    (i : Fin g) :
    (p.gate line).eval I x i.castSucc = p.eval I x i := by
  simp [Program.eval]

/-- Function computed by internal gate `j` of program `p` under `I`. -/
@[expose]
def Program.gateFunction {S : Signature} {n g : ℕ} {α : Type*} (I : Interpretation S α)
    (p : Program S n g) (j : Fin g) : (Fin n → α) → α :=
  fun x ↦ p.eval I x j

private theorem Program.gateFunction_apply {S : Signature} {n g : ℕ} {α : Type*}
    (I : Interpretation S α) (p : Program S n g) (j : Fin g) (x : Fin n → α) :
    p.gateFunction I j x = p.eval I x j := rfl

/-- Evaluate any wire of a straight-line program on input `x`. -/
@[expose]
def Program.trace {S : Signature} {n g : ℕ} {α : Type*} (I : Interpretation S α)
    (p : Program S n g) (x : Fin n → α) (w : Wire n g) : α :=
  Wire.elim x (p.eval I x) w

private theorem Program.trace_gateWire {S : Signature} {n g : ℕ} {α : Type*}
    (I : Interpretation S α) (p : Program S n g) (x : Fin n → α) (j : Fin g) :
    p.trace I x (.gate j) = p.gateFunction I j x := rfl

@[simp]
private theorem Program.trace_gate_castSucc {S : Signature} {n g : ℕ} {α : Type*}
    (I : Interpretation S α) (p : Program S n g) (line : Line S n g) (x : Fin n → α)
    (w : Wire n g) :
    (p.gate line).trace I x w.castSucc = p.trace I x w := by
  cases w <;> simp [Program.trace, Wire.elim]

/-- Depths of all internal gates of a straight-line program. -/
@[expose]
def Program.depths {S : Signature} {n : ℕ} : {g : ℕ} → Program S n g → Fin g → ℕ
  | _, .empty => Fin.elim0
  | _, .gate p line =>
    let prev := p.depths
    Fin.snoc prev (line.depth (Wire.elim (fun _ ↦ 0) prev))

/-- Depth of any wire in a straight-line program (primary inputs have depth `0`). -/
@[expose]
def Program.wireDepths {S : Signature} {n g : ℕ} (p : Program S n g) (w : Wire n g) : ℕ :=
  Wire.elim (fun _ ↦ 0) p.depths w

@[simp]
private theorem Program.depths_gate_last {S : Signature} {n g : ℕ} (p : Program S n g)
    (line : Line S n g) :
    (p.gate line).depths (Fin.last g) = line.depth p.wireDepths := by
  simp [Program.depths]; rfl

@[simp]
private theorem Program.depths_gate_castSucc {S : Signature} {n g : ℕ} (p : Program S n g)
    (line : Line S n g) (i : Fin g) :
    (p.gate line).depths i.castSucc = p.depths i := by
  simp [Program.depths]

private theorem Program.wireDepths_gateWire {S : Signature} {n g : ℕ} (p : Program S n g)
    (j : Fin g) : p.wireDepths (.gate j) = p.depths j := rfl

@[simp]
private theorem Program.wireDepths_gate_castSucc {S : Signature} {n g : ℕ} (p : Program S n g)
    (line : Line S n g) (w : Wire n g) :
    (p.gate line).wireDepths w.castSucc = p.wireDepths w := by
  cases w <;> simp [Program.wireDepths, Wire.elim]

/-- Multi-output straight-line circuit over signature `S` with `n` inputs and `o` outputs. -/
structure Circuit (S : Signature) (n o : ℕ) where
  /-- Number of internal gates. -/
  {size : ℕ}
  /-- Underlying gate program. -/
  program : Program S n size
  /-- Output wire selector. -/
  outputs : Fin o → Wire n size

namespace Boolean

/-- De Morgan Boolean gate operations `{not, and, or}`. -/
inductive Op where
  /-- Unary negation. -/
  | not
  /-- Binary conjunction. -/
  | and
  /-- Binary disjunction. -/
  | or
  deriving DecidableEq

/-- De Morgan Boolean circuit signature. -/
@[expose]
def signature : Signature where
  Op := Op
  Arity
    | .not => 1
    | .and => 2
    | .or => 2

/-- Standard Boolean interpretation of the De Morgan signature. -/
@[expose]
def interpretation : Interpretation signature Bool
  | .not, args => !(args ⟨0, Nat.zero_lt_one⟩)
  | .and, args => args ⟨0, Nat.zero_lt_two⟩ && args ⟨1, Nat.one_lt_two⟩
  | .or, args => args ⟨0, Nat.zero_lt_two⟩ || args ⟨1, Nat.one_lt_two⟩

end Boolean

end CircuitDefs

/-! ### 1. Wire fan-out accounting for `Program` and `Circuit` -/

section FanOutDefs

variable {σ : Signature} {n g o : ℕ}

/-- Number of argument slots of `line` reading wire `w`. -/
@[expose]
def lineWireCount (line : Line σ n g) (w : Wire n g) : ℕ :=
  (Finset.univ.filter fun j : Fin (σ.Arity line.op) ↦ line.wires j = w).card

/-- Filter-cardinality formula for `lineWireCount`. -/
theorem lineWireCount_eq_card (line : Line σ n g) (w : Wire n g) :
    lineWireCount line w =
      (Finset.univ.filter fun j : Fin (σ.Arity line.op) ↦ line.wires j = w).card := rfl

/-- Number of gate argument slots across `p` reading wire `w`. -/
@[expose]
def programWireFanOut (p : Program σ n g) (w : Wire n g) : ℕ :=
  ∑ k : Fin g, lineWireCount (p.lines k) w

/-- Sum formula for `programWireFanOut`. -/
theorem programWireFanOut_eq_sum (p : Program σ n g) (w : Wire n g) :
    programWireFanOut p w = ∑ k : Fin g, lineWireCount (p.lines k) w := rfl

/-- The empty program has zero internal fan-out on every wire. -/
@[simp]
theorem programWireFanOut_empty (w : Wire n 0) :
    programWireFanOut (Program.empty : Program σ n 0) w = 0 := by
  simp [programWireFanOut]

/-- Total fan-out of wire `w` in `c`, counting both internal gate arguments and designated output
slots. -/
@[expose]
def circuitWireFanOut (c : Circuit σ n o) (w : Wire n c.size) : ℕ :=
  programWireFanOut c.program w + (Finset.univ.filter fun j : Fin o ↦ c.outputs j = w).card

/-- Decomposition of `circuitWireFanOut` into internal and output fan-out. -/
theorem circuitWireFanOut_eq (c : Circuit σ n o) (w : Wire n c.size) :
    circuitWireFanOut c w =
      programWireFanOut c.program w + (Finset.univ.filter fun j : Fin o ↦ c.outputs j = w).card :=
  rfl

/-- Predicate stating that every wire in `c` has total fan-out at most `b`. -/
def HasMaxFanOut (c : Circuit σ n o) (b : ℕ) : Prop :=
  ∀ w : Wire n c.size, circuitWireFanOut c w ≤ b

theorem hasMaxFanOut_iff {c : Circuit σ n o} {b : ℕ} :
    HasMaxFanOut c b ↔ ∀ w : Wire n c.size, circuitWireFanOut c w ≤ b := Iff.rfl

/-- `Wire.castSucc` is injective. -/
theorem wire_castSucc_injective {n g : ℕ} :
    Function.Injective (Wire.castSucc (inputCount := n) (gateCount := g)) := by
  intro w₁ w₂ h
  cases w₁ <;> cases w₂ <;> simp only [Wire.castSucc] at h
  · exact congrArg Wire.input (Wire.input.inj h)
  · cases h
  · cases h
  · exact congrArg Wire.gate (Fin.castSucc_injective _ (Wire.gate.inj h))

/-- `Wire.castAdd e` is injective. -/
theorem wire_castAdd_injective {n g e : ℕ} :
    Function.Injective (Wire.castAdd (inputCount := n) (gateCount := g) e) := by
  intro a b h
  cases a <;> cases b <;> simp only [Wire.castAdd] at h
  · exact congrArg Wire.input (Wire.input.inj h)
  · cases h
  · cases h
  · exact congrArg Wire.gate (Fin.castAdd_injective _ _ (Wire.gate.inj h))

/-- Value-level cast transport for `Wire`. -/
theorem wire_cast_inj {n g₁ g₂ : ℕ} (h : g₁ = g₂) {a b : Wire n g₁}
    (hab : (h ▸ a : Wire n g₂) = h ▸ b) : a = b := by
  cases h; exact hab

private theorem lineWireCount_mapWires_castSucc (line : Line σ n g) (w : Wire n g) :
    lineWireCount (line.mapWires Wire.Renaming.castSucc) w.castSucc = lineWireCount line w := by
  rw [lineWireCount, lineWireCount]
  change (Finset.univ.filter fun j : Fin (σ.Arity line.op) ↦
    (line.wires j).castSucc = w.castSucc).card = _
  congr 1; ext j
  simp only [mem_filter, mem_univ, true_and, wire_castSucc_injective.eq_iff]

private theorem lineWireCount_mapWires_castSucc_last (line : Line σ n g) :
    lineWireCount (line.mapWires Wire.Renaming.castSucc) (.gate (Fin.last g)) = 0 := by
  rw [lineWireCount, card_eq_zero, filter_eq_empty_iff]
  intro j _
  change (line.wires j).castSucc ≠ .gate (Fin.last g)
  cases hw : line.wires j with
  | input _ => simp
  | gate k =>
    simp only [Wire.castSucc_gate, ne_eq, Wire.gate.injEq]
    exact Fin.castSucc_ne_last k

/-- Appending a gate leaves the new gate wire with zero internal fan-out. -/
@[simp]
theorem programWireFanOut_gate_last (p : Program σ n g) (line : Line σ n g) :
    programWireFanOut (p.gate line) (Wire.gate (Fin.last g)) = 0 := by
  simp only [programWireFanOut, Fin.sum_univ_castSucc, Program.lines_gate_last,
    Program.lines_gate_castSucc, lineWireCount_mapWires_castSucc_last, add_zero, sum_const_zero]

/-- Appending a gate increases the internal fan-out of any earlier wire `w` by
`lineWireCount line w`. -/
@[simp]
theorem programWireFanOut_gate_castSucc (p : Program σ n g) (line : Line σ n g) (w : Wire n g) :
    programWireFanOut (p.gate line) w.castSucc = programWireFanOut p w + lineWireCount line w := by
  simp only [programWireFanOut, Fin.sum_univ_castSucc, Program.lines_gate_last,
    Program.lines_gate_castSucc, lineWireCount_mapWires_castSucc]

end FanOutDefs

/-! ### 2. Binary copy-tree construction for Boolean circuits -/

section CopyTree

/-- Unary Boolean negation gate reading a single wire `w`. -/
@[expose]
def notLine {n g : ℕ} (w : Wire n g) : Line Boolean.signature n g where
  op := .not
  wires _ := w

@[simp]
theorem eval_notLine {n g : ℕ} (w : Wire n g) (x : Fin n → Bool) (gv : Fin g → Bool) :
    (notLine w).eval Boolean.interpretation x gv = !(Wire.elim x gv w) := rfl

private theorem trace_gate_notLine_last {n g : ℕ} (p : Program Boolean.signature n g)
    (w : Wire n g) (x : Fin n → Bool) :
    (p.gate (notLine w)).trace Boolean.interpretation x (Wire.gate (Fin.last g)) =
      !(p.trace Boolean.interpretation x w) := by
  rw [Program.trace_gateWire, Program.gateFunction_apply, Program.eval_gate_last, eval_notLine]
  rfl

@[simp]
theorem depth_notLine {n g : ℕ} (w : Wire n g) (d : Wire n g → ℕ) :
    (notLine w).depth d = d w + 1 := by
  unfold Line.depth notLine
  change (Fin.foldl 1 (fun depth _ ↦ max depth (d w)) 0).succ = d w + 1
  simp [Fin.foldl_succ]

private theorem wireDepths_gate_notLine_last {n g : ℕ} (p : Program Boolean.signature n g)
    (w : Wire n g) :
    (p.gate (notLine w)).wireDepths (Wire.gate (Fin.last g)) = p.wireDepths w + 1 := by
  rw [Program.wireDepths_gateWire, Program.depths_gate_last, depth_notLine]

@[simp]
theorem lineWireCount_notLine {n g : ℕ} (w u : Wire n g) :
    lineWireCount (notLine w) u = if w = u then 1 else 0 := by
  unfold lineWireCount notLine
  change (Finset.univ.filter fun _ : Fin 1 ↦ w = u).card = _
  split_ifs with h
  · simp [h]
  · simp [h]

/-- Result of appending a copy tree for a wire `w` to a Boolean program `p`: a new gate count
`extra`, an extended program `prog`, and `m` output wires representing identical copies of `w`. -/
structure CopyTreeResult (n g m : ℕ) where
  /-- Number of unary `not` gates appended to the program. -/
  extra : ℕ
  /-- Extended straight-line Boolean program. -/
  prog : Program Boolean.signature n (g + extra)
  /-- The `m` copy wires produced by the tree. -/
  copies : Fin m → Wire n (g + extra)

/-- Appends the 3-gate unary negation splitter `u = ¬w`, `v₁ = ¬u`, `v₂ = ¬u` to `p`. -/
@[expose]
def copySplitProgram {n g : ℕ} (p : Program Boolean.signature n g) (w : Wire n g) :
    Program Boolean.signature n (g + 3) :=
  ((p.gate (notLine w)).gate (notLine (Wire.gate (Fin.last g)))).gate
    (notLine (Wire.gate (Fin.last g)).castSucc)

private theorem trace_cast {n g₁ g₂ : ℕ} (h : g₁ = g₂)
    (q : Program Boolean.signature n g₁) (x : Fin n → Bool) (z : Wire n g₁) :
    (h ▸ q).trace Boolean.interpretation x (h ▸ z) = q.trace Boolean.interpretation x z := by
  cases h; rfl

private theorem wireDepths_cast {n g₁ g₂ : ℕ} (h : g₁ = g₂)
    (q : Program Boolean.signature n g₁) (z : Wire n g₁) :
    (h ▸ q).wireDepths (h ▸ z) = q.wireDepths z := by
  cases h; rfl

private theorem programWireFanOut_cast {n g₁ g₂ : ℕ} (h : g₁ = g₂)
    (q : Program Boolean.signature n g₁) (z : Wire n g₁) :
    programWireFanOut (h ▸ q) (h ▸ z) = programWireFanOut q z := by
  cases h; rfl

private theorem wire_cast_input {n g₁ g₂ : ℕ} (h : g₁ = g₂) (i : Fin n) :
    (h ▸ (Wire.input i : Wire n g₁) : Wire n g₂) = Wire.input i := by
  cases h; rfl

private theorem wire_cast_gate_val {n g₁ g₂ : ℕ} (h : g₁ = g₂) (j : Fin g₁) (k : Fin g₂)
    (hk : j.val = k.val) : (h ▸ (Wire.gate j : Wire n g₁) : Wire n g₂) = Wire.gate k := by
  cases h; simp only [Wire.gate.injEq]; exact Fin.ext hk

private theorem wire_cast_step {n g e₁ e₂ : ℕ} (h : g + 3 + e₁ + e₂ = g + (3 + e₁ + e₂))
    (z : Wire n g) :
    (h ▸ (((z.castSucc.castSucc.castSucc).castAdd e₁).castAdd e₂) :
      Wire n (g + (3 + e₁ + e₂))) = z.castAdd (3 + e₁ + e₂) := by
  cases z with
  | input i => exact wire_cast_input h i
  | gate j => exact wire_cast_gate_val h _ _ rfl

private theorem wire_castAdd_zero {n g : ℕ} (u : Wire n g) : u.castAdd 0 = u := by
  cases u <;> rfl

private theorem fin_cast_inj {m₁ m₂ : ℕ} (h : m₁ = m₂) {a b : Fin m₁}
    (hab : (h ▸ a : Fin m₂) = h ▸ b) : a = b := by
  cases h; exact hab

private theorem fin_cast_symm {m₁ m₂ : ℕ} (h : m₁ = m₂) (j : Fin m₂) :
    h ▸ (h.symm ▸ j) = j := by
  cases h; rfl

private def combineCopyTreesCopies {n g m₁ m₂ m : ℕ} (hm : m₁ + m₂ = m)
    (r1 : CopyTreeResult n (g + 3) m₁) (r2 : CopyTreeResult n (g + 3 + r1.extra) m₂) :
    Fin m → Wire n (g + (3 + r1.extra + r2.extra)) :=
  have hcast : g + 3 + r1.extra + r2.extra = g + (3 + r1.extra + r2.extra) :=
    (congrArg (· + r2.extra) (Nat.add_assoc g 3 r1.extra)).trans
      (Nat.add_assoc g (3 + r1.extra) r2.extra)
  fun i ↦
    (hm.symm ▸ i).addCases
      (fun j ↦ hcast ▸ (r1.copies j).castAdd r2.extra)
      (fun j ↦ hcast ▸ r2.copies j)

private def combineCopyTrees {n g m₁ m₂ m : ℕ} (hm : m₁ + m₂ = m)
    (r1 : CopyTreeResult n (g + 3) m₁) (r2 : CopyTreeResult n (g + 3 + r1.extra) m₂) :
    CopyTreeResult n g m :=
  have hcast : g + 3 + r1.extra + r2.extra = g + (3 + r1.extra + r2.extra) :=
    (congrArg (· + r2.extra) (Nat.add_assoc g 3 r1.extra)).trans
      (Nat.add_assoc g (3 + r1.extra) r2.extra)
  ⟨3 + r1.extra + r2.extra, hcast ▸ r2.prog, combineCopyTreesCopies hm r1 r2⟩

private theorem combineCopyTrees_congr {n g m₁ m₂ m : ℕ} (hm : m₁ + m₂ = m)
    {r1 r1' : CopyTreeResult n (g + 3) m₁} (hr1 : r1 = r1')
    {r2 : CopyTreeResult n (g + 3 + r1.extra) m₂}
    {r2' : CopyTreeResult n (g + 3 + r1'.extra) m₂} (hr2 : HEq r2 r2') :
    combineCopyTrees hm r1 r2 = combineCopyTrees hm r1' r2' := by
  subst hr1; cases hr2; rfl

private def appendCopyTreeAux {n : ℕ} :
    ℕ → ∀ {g : ℕ}, Program Boolean.signature n g → Wire n g → (m : ℕ) →
      CopyTreeResult n g m
  | 0, _, p, _, 0 => ⟨0, p, Fin.elim0⟩
  | 0, _, p, w, _ + 1 => ⟨0, p, fun _ ↦ w⟩
  | _ + 1, _, p, _, 0 => ⟨0, p, Fin.elim0⟩
  | _ + 1, _, p, w, 1 => ⟨0, p, fun _ ↦ w⟩
  | _ + 1, _, p, w, 2 => ⟨0, p, fun _ ↦ w⟩
  | fuel + 1, g, p, w, m + 3 =>
      let m₁ := (m + 3) / 2
      let m₂ := (m + 3) - m₁
      let p3 := copySplitProgram p w
      let v₁ : Wire n (g + 3) := (Wire.gate (Fin.last (g + 1))).castSucc
      let v₂ : Wire n (g + 3) := Wire.gate (Fin.last (g + 2))
      let r1 := appendCopyTreeAux fuel p3 v₁ m₁
      let r2 := appendCopyTreeAux fuel r1.prog (v₂.castAdd r1.extra) m₂
      combineCopyTrees (Nat.add_sub_of_le (Nat.div_le_self (m + 3) 2)) r1 r2

private theorem appendCopyTreeAux_eq {n : ℕ} (f₁ : ℕ) :
    ∀ (f₂ : ℕ) {g : ℕ} (p : Program Boolean.signature n g) (w : Wire n g) (m : ℕ),
      m ≤ f₁ → m ≤ f₂ → appendCopyTreeAux f₁ p w m = appendCopyTreeAux f₂ p w m := by
  induction f₁ with
  | zero =>
    intro f₂ g p w m h1 h2
    obtain rfl : m = 0 := by omega
    cases f₂ <;> rfl
  | succ f₁ ih =>
    intro f₂ g p w m h1 h2
    cases f₂ with
    | zero =>
      obtain rfl : m = 0 := by omega
      rfl
    | succ f₂ =>
      match m with
      | 0 | 1 | 2 => rfl
      | m + 3 =>
        dsimp only [appendCopyTreeAux]
        have hr1 := ih f₂ (copySplitProgram p w) ((Wire.gate (Fin.last (g + 1))).castSucc)
          ((m + 3) / 2) (by omega) (by omega)
        refine combineCopyTrees_congr _ hr1 ?_
        generalize appendCopyTreeAux f₁ (copySplitProgram p w)
          ((Wire.gate (Fin.last (g + 1))).castSucc) ((m + 3) / 2) = r1_lhs at hr1 ⊢
        generalize appendCopyTreeAux f₂ (copySplitProgram p w)
          ((Wire.gate (Fin.last (g + 1))).castSucc) ((m + 3) / 2) = r1_rhs at hr1 ⊢
        subst hr1
        exact heq_of_eq (ih f₂ _ _ ((m + 3) - (m + 3) / 2) (by omega) (by omega))

/-- Appends a balanced binary tree of unary `not` gates producing `m` fresh copies of wire `w`
while increasing the fan-out of `w` by at most `min m 2` and keeping every newly created wire at
fan-out at most `2`. -/
def appendCopyTree {n : ℕ} (m : ℕ) {g : ℕ} (p : Program Boolean.signature n g) (w : Wire n g) :
    CopyTreeResult n g m :=
  appendCopyTreeAux m p w m

private theorem appendCopyTree_zero {n g : ℕ} (p : Program Boolean.signature n g)
    (w : Wire n g) : appendCopyTree 0 p w = ⟨0, p, Fin.elim0⟩ := rfl

private theorem appendCopyTree_one {n g : ℕ} (p : Program Boolean.signature n g)
    (w : Wire n g) : appendCopyTree 1 p w = ⟨0, p, fun _ ↦ w⟩ := rfl

private theorem appendCopyTree_two {n g : ℕ} (p : Program Boolean.signature n g)
    (w : Wire n g) : appendCopyTree 2 p w = ⟨0, p, fun _ ↦ w⟩ := rfl

private theorem appendCopyTree_add_three {n g : ℕ} (p : Program Boolean.signature n g)
    (w : Wire n g) (m : ℕ) :
    appendCopyTree (m + 3) p w =
      combineCopyTrees (Nat.add_sub_of_le (Nat.div_le_self (m + 3) 2))
        (appendCopyTree ((m + 3) / 2) (copySplitProgram p w)
          ((Wire.gate (Fin.last (g + 1))).castSucc))
        (appendCopyTree ((m + 3) - (m + 3) / 2)
          (appendCopyTree ((m + 3) / 2) (copySplitProgram p w)
            ((Wire.gate (Fin.last (g + 1))).castSucc)).prog
          ((Wire.gate (Fin.last (g + 2))).castAdd _)) := by
  dsimp only [appendCopyTree, appendCopyTreeAux]
  have hr1 := appendCopyTreeAux_eq (m + 2) ((m + 3) / 2) (copySplitProgram p w)
    ((Wire.gate (Fin.last (g + 1))).castSucc) ((m + 3) / 2) (by omega) le_rfl
  refine combineCopyTrees_congr _ hr1 ?_
  generalize appendCopyTreeAux (m + 2) (copySplitProgram p w)
    ((Wire.gate (Fin.last (g + 1))).castSucc) ((m + 3) / 2) = r1_lhs at hr1 ⊢
  generalize appendCopyTreeAux ((m + 3) / 2) (copySplitProgram p w)
    ((Wire.gate (Fin.last (g + 1))).castSucc) ((m + 3) / 2) = r1_rhs at hr1 ⊢
  subst hr1
  exact heq_of_eq (appendCopyTreeAux_eq (m + 2) ((m + 3) - (m + 3) / 2) _ _
    ((m + 3) - (m + 3) / 2) (by omega) le_rfl)

/-- Total wire usage combining internal gate fan-out in `p` with the multiplicity in `copies`. -/
@[expose]
def copyTreeUsage {n g m : ℕ} (p : Program Boolean.signature n g)
    (copies : Fin m → Wire n g) (x : Wire n g) : ℕ :=
  programWireFanOut p x + (Finset.univ.filter fun i : Fin m ↦ copies i = x).card

/-- Sum formula for `copyTreeUsage`. -/
theorem copyTreeUsage_eq {n g m : ℕ} (p : Program Boolean.signature n g)
    (copies : Fin m → Wire n g) (x : Wire n g) :
    copyTreeUsage p copies x =
      programWireFanOut p x + (Finset.univ.filter fun i : Fin m ↦ copies i = x).card := rfl

private theorem appendCopyTree_rec {n : ℕ}
    (P : ∀ {g m : ℕ}, Program Boolean.signature n g → Wire n g → CopyTreeResult n g m → Prop)
    (h0 : ∀ {g} (p : Program Boolean.signature n g) (w : Wire n g), P p w (appendCopyTree 0 p w))
    (h1 : ∀ {g} (p : Program Boolean.signature n g) (w : Wire n g), P p w (appendCopyTree 1 p w))
    (h2 : ∀ {g} (p : Program Boolean.signature n g) (w : Wire n g), P p w (appendCopyTree 2 p w))
    (hstep : ∀ {g m} (p : Program Boolean.signature n g) (w : Wire n g)
      (m₁ m₂ : ℕ) (_hm₁ : m₁ = (m + 3) / 2) (_hm₂ : m₂ = (m + 3) - m₁)
      (hm : m₁ + m₂ = m + 3)
      (p3 : Program Boolean.signature n (g + 3)) (_hp3 : p3 = copySplitProgram p w)
      (v₁ : Wire n (g + 3)) (_hv₁ : v₁ = (Wire.gate (Fin.last (g + 1))).castSucc)
      (v₂ : Wire n (g + 3)) (_hv₂ : v₂ = Wire.gate (Fin.last (g + 2)))
      (r1 : CopyTreeResult n (g + 3) m₁) (_hr1 : r1 = appendCopyTree m₁ p3 v₁)
      (r2 : CopyTreeResult n (g + 3 + r1.extra) m₂)
      (_hr2 : r2 = appendCopyTree m₂ r1.prog (v₂.castAdd r1.extra)),
      P p3 v₁ r1 → P r1.prog (v₂.castAdd r1.extra) r2 →
      P p w (combineCopyTrees hm r1 r2)) :
    ∀ {g} (m : ℕ) (p : Program Boolean.signature n g) (w : Wire n g),
      P p w (appendCopyTree m p w) := by
  intro g m
  induction m using Nat.strongRecOn generalizing g with
  | ind m ih =>
    intro p w
    match m with
    | 0 => exact h0 p w
    | 1 => exact h1 p w
    | 2 => exact h2 p w
    | m + 3 =>
      rw [appendCopyTree_add_three]
      exact hstep p w _ _ rfl rfl (Nat.add_sub_of_le (Nat.div_le_self (m + 3) 2))
        _ rfl _ rfl _ rfl _ rfl _ rfl (ih _ (by omega) _ _) (ih _ (by omega) _ _)

private theorem appendCopyTree_extra_le_pred {n g : ℕ} (p : Program Boolean.signature n g)
    (w : Wire n g) (m : ℕ) : (appendCopyTree m p w).extra ≤ 3 * (m - 1) := by
  refine appendCopyTree_rec
    (P := fun {g m} _ _ res ↦ res.extra ≤ 3 * (m - 1))
    (fun _ _ ↦ by simp [appendCopyTree_zero])
    (fun _ _ ↦ by simp [appendCopyTree_one])
    (fun _ _ ↦ by simp [appendCopyTree_two])
    (fun _ _ m₁ m₂ hm₁ hm₂ _ _ _ _ _ _ _ r1 _ r2 _ h1 h2 ↦ ?_) m p w
  dsimp only [combineCopyTrees, combineCopyTreesCopies]
  omega

/-- `appendCopyTree` adds at most `3 * m` gates. -/
theorem appendCopyTree_extra_le {n g : ℕ} (p : Program Boolean.signature n g)
    (w : Wire n g) (m : ℕ) : (appendCopyTree m p w).extra ≤ 3 * m :=
  (appendCopyTree_extra_le_pred p w m).trans (by omega)

/-- Every copy produced by `appendCopyTree` evaluates to the exact Boolean value of `w`, and all
existing wire values of `p` are preserved. -/
theorem appendCopyTree_eval {n g : ℕ} (p : Program Boolean.signature n g)
    (w : Wire n g) (m : ℕ) (x : Fin n → Bool) :
    (∀ u : Wire n g,
      (appendCopyTree m p w).prog.trace Boolean.interpretation x
        (u.castAdd (appendCopyTree m p w).extra) =
      p.trace Boolean.interpretation x u) ∧
    (∀ i : Fin m,
      (appendCopyTree m p w).prog.trace Boolean.interpretation x
        ((appendCopyTree m p w).copies i) =
      p.trace Boolean.interpretation x w) := by
  refine appendCopyTree_rec
    (P := fun {g m} p w res ↦
      (∀ u : Wire n g,
        res.prog.trace Boolean.interpretation x (u.castAdd res.extra) =
          p.trace Boolean.interpretation x u) ∧
      (∀ i : Fin m,
        res.prog.trace Boolean.interpretation x (res.copies i) =
          p.trace Boolean.interpretation x w))
    (fun p w ↦ by
      rw [appendCopyTree_zero]
      exact ⟨fun u ↦ by rw [wire_castAdd_zero], fun i ↦ Fin.elim0 i⟩)
    (fun p w ↦ by
      rw [appendCopyTree_one]
      exact ⟨fun u ↦ by rw [wire_castAdd_zero], fun _ ↦ rfl⟩)
    (fun p w ↦ by
      rw [appendCopyTree_two]
      exact ⟨fun u ↦ by rw [wire_castAdd_zero], fun _ ↦ rfl⟩)
    (fun {g m} p w m₁ m₂ _ _ hm p3 hp3 v₁ hv₁ v₂ hv₂ r1 _ r2 _ ih1 ih2 ↦ ?_) m p w
  dsimp only [combineCopyTrees, combineCopyTreesCopies]
  obtain ⟨h1_pres, h1_copy⟩ := ih1
  obtain ⟨h2_pres, h2_copy⟩ := ih2
  have hcast : g + 3 + r1.extra + r2.extra = g + (3 + r1.extra + r2.extra) :=
    (congrArg (· + r2.extra) (Nat.add_assoc g 3 r1.extra)).trans
      (Nat.add_assoc g (3 + r1.extra) r2.extra)
  have hp3_pres : ∀ z : Wire n g,
      p3.trace Boolean.interpretation x z.castSucc.castSucc.castSucc =
        p.trace Boolean.interpretation x z := fun z ↦ by
    simp [hp3, copySplitProgram]
  have hv1_val : p3.trace Boolean.interpretation x v₁ =
      p.trace Boolean.interpretation x w := by
    rw [hp3, copySplitProgram, hv₁, Program.trace_gate_castSucc, trace_gate_notLine_last,
      trace_gate_notLine_last, Bool.not_not]
  have hv2_val : p3.trace Boolean.interpretation x v₂ =
      p.trace Boolean.interpretation x w := by
    rw [hp3, copySplitProgram, hv₂, trace_gate_notLine_last, Program.trace_gate_castSucc,
      trace_gate_notLine_last, Bool.not_not]
  refine ⟨fun z ↦ ?_, fun i ↦ ?_⟩
  · rw [← wire_cast_step hcast z, trace_cast hcast, h2_pres, h1_pres, hp3_pres]
  · cases hidx : (hm.symm ▸ i) using Fin.addCases with
    | left j =>
      simp only [Fin.addCases_left, trace_cast hcast]
      rw [h2_pres, h1_copy, hv1_val]
    | right j =>
      simp only [Fin.addCases_right, trace_cast hcast]
      rw [h2_copy, h1_pres, hv2_val]

/-- Depth bound for `appendCopyTree`: every copy has depth at most
`p.wireDepths w + 2 * Nat.clog 2 m`, and all existing wire depths are preserved. -/
theorem appendCopyTree_depth {n g : ℕ} (p : Program Boolean.signature n g)
    (w : Wire n g) (m : ℕ) :
    (∀ u : Wire n g,
      (appendCopyTree m p w).prog.wireDepths (u.castAdd (appendCopyTree m p w).extra) =
        p.wireDepths u) ∧
    (∀ i : Fin m,
      (appendCopyTree m p w).prog.wireDepths ((appendCopyTree m p w).copies i) ≤
        p.wireDepths w + 2 * Nat.clog 2 m) := by
  refine appendCopyTree_rec
    (P := fun {g m} p w res ↦
      (∀ u : Wire n g,
        res.prog.wireDepths (u.castAdd res.extra) = p.wireDepths u) ∧
      (∀ i : Fin m,
        res.prog.wireDepths (res.copies i) ≤ p.wireDepths w + 2 * Nat.clog 2 m))
    (fun p w ↦ by
      rw [appendCopyTree_zero]
      exact ⟨fun u ↦ by rw [wire_castAdd_zero], fun i ↦ Fin.elim0 i⟩)
    (fun p w ↦ by
      rw [appendCopyTree_one]
      exact ⟨fun u ↦ by rw [wire_castAdd_zero], fun _ ↦ Nat.le_add_right _ _⟩)
    (fun p w ↦ by
      rw [appendCopyTree_two]
      exact ⟨fun u ↦ by rw [wire_castAdd_zero], fun _ ↦ Nat.le_add_right _ _⟩)
    (fun {g m} p w m₁ m₂ hm₁ hm₂ hm p3 hp3 v₁ hv₁ v₂ hv₂ r1 _ r2 _ ih1 ih2 ↦ ?_) m p w
  dsimp only [combineCopyTrees, combineCopyTreesCopies]
  obtain ⟨h1_pres, h1_dep⟩ := ih1
  obtain ⟨h2_pres, h2_dep⟩ := ih2
  have hcast : g + 3 + r1.extra + r2.extra = g + (3 + r1.extra + r2.extra) :=
    (congrArg (· + r2.extra) (Nat.add_assoc g 3 r1.extra)).trans
      (Nat.add_assoc g (3 + r1.extra) r2.extra)
  have hv1_dep : p3.wireDepths v₁ = p.wireDepths w + 2 := by
    rw [hp3, copySplitProgram, hv₁, Program.wireDepths_gate_castSucc,
      wireDepths_gate_notLine_last, wireDepths_gate_notLine_last]
  have hv2_dep : p3.wireDepths v₂ = p.wireDepths w + 2 := by
    rw [hp3, copySplitProgram, hv₂, wireDepths_gate_notLine_last,
      Program.wireDepths_gate_castSucc, wireDepths_gate_notLine_last]
  have hclog1 : Nat.clog 2 m₁ + 1 ≤ Nat.clog 2 (m + 3) := by
    have hm₁_le : m₁ ≤ (m + 3 + 1) / 2 := by omega
    have hstep : Nat.clog 2 m₁ ≤ Nat.clog 2 ((m + 3 + 1) / 2) := Nat.clog_mono_right 2 hm₁_le
    have hclog_step : Nat.clog 2 (m + 3) = Nat.clog 2 ((m + 3 + 1) / 2) + 1 :=
      Nat.clog_of_one_lt (by decide) (by omega)
    omega
  have hclog2 : Nat.clog 2 m₂ + 1 ≤ Nat.clog 2 (m + 3) := by
    have hm₂_le : m₂ ≤ (m + 3 + 1) / 2 := by omega
    have hstep : Nat.clog 2 m₂ ≤ Nat.clog 2 ((m + 3 + 1) / 2) := Nat.clog_mono_right 2 hm₂_le
    have hclog_step : Nat.clog 2 (m + 3) = Nat.clog 2 ((m + 3 + 1) / 2) + 1 :=
      Nat.clog_of_one_lt (by decide) (by omega)
    omega
  refine ⟨fun z ↦ ?_, fun i ↦ ?_⟩
  · rw [← wire_cast_step hcast z, wireDepths_cast hcast, h2_pres, h1_pres]
    simp [hp3, copySplitProgram]
  · cases hidx : (hm.symm ▸ i) using Fin.addCases with
    | left j =>
      simp only [Fin.addCases_left, wireDepths_cast hcast, h2_pres]
      have h := h1_dep j; rw [hv1_dep] at h; omega
    | right j =>
      simp only [Fin.addCases_right, wireDepths_cast hcast]
      have h := h2_dep j; rw [h1_pres, hv2_dep] at h; omega

/-- Helper bounding copy-list multiplicity for the `m + 3` step of `appendCopyTree`. -/
private theorem copyTree_copies_card_le {n g m₁ m₂ e₁ e₂ : ℕ}
    (hm : m₁ + m₂ = m₁ + m₂)
    (c1 : Fin m₁ → Wire n (g + 3 + e₁))
    (c2 : Fin m₂ → Wire n (g + 3 + e₁ + e₂))
    {m : ℕ} (hm' : m₁ + m₂ = m)
    (hcast : g + 3 + e₁ + e₂ = g + (3 + e₁ + e₂))
    (z : Wire n (g + 3 + e₁ + e₂)) :
    (Finset.univ.filter fun i : Fin m ↦
      ((hm'.symm ▸ i).addCases
        (fun j ↦ hcast ▸ (c1 j).castAdd e₂)
        (fun j ↦ hcast ▸ c2 j)) = hcast ▸ z).card ≤
    (Finset.univ.filter fun j : Fin m₁ ↦ (c1 j).castAdd e₂ = z).card +
    (Finset.univ.filter fun j : Fin m₂ ↦ c2 j = z).card := by
  have _ := hm
  have heq : (Finset.univ.filter fun i : Fin m ↦
      ((hm'.symm ▸ i).addCases
        (fun j ↦ hcast ▸ (c1 j).castAdd e₂)
        (fun j ↦ hcast ▸ c2 j)) = hcast ▸ z).card =
      (Finset.univ.filter fun i : Fin (m₁ + m₂) ↦
        i.addCases (fun j ↦ (c1 j).castAdd e₂) (fun j ↦ c2 j) = z).card := by
    refine Finset.card_bij (fun i _ ↦ hm'.symm ▸ i) ?_ ?_ ?_
    · intro i hi
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have hmem := (mem_filter.mp hi).2
      cases hidx : (hm'.symm ▸ i) using Fin.addCases with
      | left j =>
        simp only [hidx, Fin.addCases_left] at hmem ⊢
        exact wire_cast_inj hcast hmem
      | right j =>
        simp only [hidx, Fin.addCases_right] at hmem ⊢
        exact wire_cast_inj hcast hmem
    · intro i₁ _ i₂ _ h; exact fin_cast_inj hm'.symm h
    · intro j hj
      refine ⟨hm' ▸ j, mem_filter.mpr ⟨mem_univ _, ?_⟩, fin_cast_symm hm'.symm j⟩
      have hmem := (mem_filter.mp hj).2
      rw [fin_cast_symm hm'.symm j]
      cases j using Fin.addCases with
      | left k => simp only [Fin.addCases_left] at hmem ⊢; rw [hmem]
      | right k => simp only [Fin.addCases_right] at hmem ⊢; rw [hmem]
  rw [heq]
  let s₁ := Finset.univ.filter fun j : Fin m₁ ↦ (c1 j).castAdd e₂ = z
  let s₂ := Finset.univ.filter fun j : Fin m₂ ↦ c2 j = z
  have hsub : (Finset.univ.filter fun i : Fin (m₁ + m₂) ↦
      i.addCases (fun j ↦ (c1 j).castAdd e₂) (fun j ↦ c2 j) = z) ⊆
      s₁.map ⟨Fin.castAdd m₂, Fin.castAdd_injective m₁ m₂⟩ ∪
      s₂.map ⟨Fin.natAdd m₁, Fin.natAdd_injective m₂ m₁⟩ := by
    intro i hi
    have hmem := (mem_filter.mp hi).2
    cases i using Fin.addCases with
    | left j =>
      simp only [Fin.addCases_left] at hmem
      exact mem_union_left _ (mem_map.mpr ⟨j, mem_filter.mpr ⟨mem_univ j, hmem⟩, rfl⟩)
    | right j =>
      simp only [Fin.addCases_right] at hmem
      exact mem_union_right _ (mem_map.mpr ⟨j, mem_filter.mpr ⟨mem_univ j, hmem⟩, rfl⟩)
  calc _ ≤ (s₁.map ⟨Fin.castAdd m₂, Fin.castAdd_injective m₁ m₂⟩ ∪
            s₂.map ⟨Fin.natAdd m₁, Fin.natAdd_injective m₂ m₁⟩).card := card_le_card hsub
    _ ≤ (s₁.map _).card + (s₂.map _).card := card_union_le _ _
    _ = s₁.card + s₂.card := by simp

private theorem copySplitProgram_fan_old {n g : ℕ} (p : Program Boolean.signature n g)
    (w z : Wire n g) :
    programWireFanOut (copySplitProgram p w) z.castSucc.castSucc.castSucc =
      programWireFanOut p z + if z = w then 1 else 0 := by
  have hne_u : (Wire.gate (Fin.last g) : Wire n (g + 1)) ≠ z.castSucc := fun h ↦ by
    cases z with
    | input _ => cases h
    | gate j => exact Fin.castSucc_ne_last j (Wire.gate.inj h).symm
  have hne_u2 : (Wire.gate (Fin.last g) : Wire n (g + 1)).castSucc ≠ z.castSucc.castSucc :=
    fun h ↦ hne_u (wire_castSucc_injective h)
  rw [copySplitProgram, programWireFanOut_gate_castSucc, programWireFanOut_gate_castSucc,
    programWireFanOut_gate_castSucc, lineWireCount_notLine, lineWireCount_notLine,
    lineWireCount_notLine]
  simp only [hne_u, hne_u2, ↓reduceIte, add_zero]
  by_cases hzw : z = w
  · subst hzw; simp
  · simp [hzw, Ne.symm hzw]

private theorem copySplitProgram_fan_new {n g : ℕ} (p : Program Boolean.signature n g)
    (w : Wire n g) :
    programWireFanOut (copySplitProgram p w) (Wire.gate (Fin.last g)).castSucc.castSucc = 2 ∧
    programWireFanOut (copySplitProgram p w) (Wire.gate (Fin.last (g + 1))).castSucc = 0 ∧
    programWireFanOut (copySplitProgram p w) (Wire.gate (Fin.last (g + 2))) = 0 := by
  let p1 := p.gate (notLine w)
  let u : Wire n (g + 1) := Wire.gate (Fin.last g)
  let p2 := p1.gate (notLine u)
  let v₁ : Wire n (g + 2) := Wire.gate (Fin.last (g + 1))
  refine ⟨?_, ?_, ?_⟩
  · have h1 : programWireFanOut p1 u = 0 := programWireFanOut_gate_last p (notLine w)
    have h2 : programWireFanOut p2 u.castSucc = 1 := by
      change programWireFanOut (p1.gate (notLine u)) u.castSucc = 1
      rw [programWireFanOut_gate_castSucc, h1, lineWireCount_notLine]
      simp
    change programWireFanOut (p2.gate (notLine u.castSucc)) u.castSucc.castSucc = 2
    rw [programWireFanOut_gate_castSucc, h2, lineWireCount_notLine]
    simp
  · have h1 : programWireFanOut p2 v₁ = 0 := programWireFanOut_gate_last p1 (notLine u)
    have hne : u.castSucc ≠ v₁ := by simp [u, v₁, Fin.castSucc_ne_last]
    change programWireFanOut (p2.gate (notLine u.castSucc)) v₁.castSucc = 0
    rw [programWireFanOut_gate_castSucc, h1, lineWireCount_notLine]
    simp [hne]
  · exact programWireFanOut_gate_last p2 (notLine u.castSucc)

/-- Fan-out accounting for `appendCopyTree`: every wire `x` in the extended program has
`copyTreeUsage` bounded by `programWireFanOut p u + min m 2` (if `x` is the copy root `w`),
`programWireFanOut p u` (if `x` is any other earlier wire `u`), or `≤ 2` (if `x` is a newly created
gate). -/
theorem appendCopyTree_usage {n g : ℕ} (p : Program Boolean.signature n g)
    (w : Wire n g) (m : ℕ) :
    (∀ u : Wire n g,
      copyTreeUsage (appendCopyTree m p w).prog (appendCopyTree m p w).copies
        (u.castAdd (appendCopyTree m p w).extra) ≤
        programWireFanOut p u + if u = w then min m 2 else 0) ∧
    (∀ k : Fin (appendCopyTree m p w).extra,
      copyTreeUsage (appendCopyTree m p w).prog (appendCopyTree m p w).copies
        (.gate (Fin.natAdd g k)) ≤ 2) := by
  induction m using Nat.strongRecOn generalizing g with
  | ind m ih =>
    match m with
    | 0 =>
      rw [appendCopyTree_zero]
      refine ⟨fun u ↦ ?_, fun k ↦ Fin.elim0 k⟩
      simp [copyTreeUsage, wire_castAdd_zero]
    | 1 =>
      rw [appendCopyTree_one]
      refine ⟨fun u ↦ ?_, fun k ↦ Fin.elim0 k⟩
      simp only [copyTreeUsage, wire_castAdd_zero]
      by_cases hu : u = w
      · subst hu; simp
      · simp [hu, Ne.symm hu]
    | 2 =>
      rw [appendCopyTree_two]
      refine ⟨fun u ↦ ?_, fun k ↦ Fin.elim0 k⟩
      simp only [copyTreeUsage, wire_castAdd_zero]
      by_cases hu : u = w
      · subst hu; simp
      · simp [hu, Ne.symm hu]
    | m + 3 =>
      set m₁ := (m + 3) / 2
      set m₂ := (m + 3) - m₁
      set p3 := copySplitProgram p w
      set u : Wire n (g + 1) := Wire.gate (Fin.last g)
      set v₁ : Wire n (g + 3) := (Wire.gate (Fin.last (g + 1))).castSucc
      set v₂ : Wire n (g + 3) := Wire.gate (Fin.last (g + 2))
      set r1 := appendCopyTree m₁ p3 v₁
      set r2 := appendCopyTree m₂ r1.prog (v₂.castAdd r1.extra)
      have hstep := appendCopyTree_add_three p w m
      change appendCopyTree (m + 3) p w =
        combineCopyTrees (Nat.add_sub_of_le (Nat.div_le_self (m + 3) 2)) r1 r2 at hstep
      rw [hstep]
      obtain ⟨h1_old, h1_new⟩ := ih m₁ (by omega) p3 v₁
      obtain ⟨h2_old, h2_new⟩ := ih m₂ (by omega) r1.prog (v₂.castAdd r1.extra)
      have hr1_eq : appendCopyTree m₁ p3 v₁ = r1 := rfl
      rw [hr1_eq] at h1_old h1_new
      have hcast : g + 3 + r1.extra + r2.extra = g + (3 + r1.extra + r2.extra) :=
        (congrArg (· + r2.extra) (Nat.add_assoc g 3 r1.extra)).trans
          (Nat.add_assoc g (3 + r1.extra) r2.extra)
      have hm : m₁ + m₂ = m + 3 := Nat.add_sub_of_le (Nat.div_le_self (m + 3) 2)
      have hmin : min (m + 3) 2 = 2 := Nat.min_eq_right (by omega)
      have hcopies_le : ∀ z : Wire n (g + 3 + r1.extra + r2.extra),
          (Finset.univ.filter fun i : Fin (m + 3) ↦
            combineCopyTreesCopies hm r1 r2 i = hcast ▸ z).card ≤
          (Finset.univ.filter fun j : Fin m₁ ↦ (r1.copies j).castAdd r2.extra = z).card +
          (Finset.univ.filter fun j : Fin m₂ ↦ r2.copies j = z).card :=
        fun z ↦ copyTree_copies_card_le rfl r1.copies r2.copies hm _ z
      have hcombined : ∀ z₀ : Wire n (g + 3 + r1.extra),
          programWireFanOut r2.prog (z₀.castAdd r2.extra) +
            (Finset.univ.filter fun j : Fin m₁ ↦
              (r1.copies j).castAdd r2.extra = z₀.castAdd r2.extra).card +
            (Finset.univ.filter fun j : Fin m₂ ↦ r2.copies j = z₀.castAdd r2.extra).card ≤
          copyTreeUsage r1.prog r1.copies z₀ +
            if z₀ = v₂.castAdd r1.extra then min m₂ 2 else 0 := by
        intro z₀
        have hstep2 :
            programWireFanOut r2.prog (z₀.castAdd r2.extra) +
              (Finset.univ.filter fun j : Fin m₂ ↦ r2.copies j = z₀.castAdd r2.extra).card ≤
            programWireFanOut r1.prog z₀ +
              if z₀ = v₂.castAdd r1.extra then min m₂ 2 else 0 := h2_old z₀
        simp only [copyTreeUsage]
        have hcard1 : (Finset.univ.filter fun j : Fin m₁ ↦
            (r1.copies j).castAdd r2.extra = z₀.castAdd r2.extra).card =
            (Finset.univ.filter fun j : Fin m₁ ↦ r1.copies j = z₀).card := by
          congr 1; ext j
          simp only [mem_filter, mem_univ, true_and, wire_castAdd_injective.eq_iff]
        rw [hcard1]; omega
      obtain ⟨hp3_u, hp3_v1, hp3_v2⟩ := copySplitProgram_fan_new p w
      change (∀ z : Wire n g,
          copyTreeUsage (hcast ▸ r2.prog) (combineCopyTreesCopies hm r1 r2)
            (z.castAdd (3 + r1.extra + r2.extra)) ≤
            programWireFanOut p z + if z = w then min (m + 3) 2 else 0) ∧
        (∀ k : Fin (3 + r1.extra + r2.extra),
          copyTreeUsage (hcast ▸ r2.prog) (combineCopyTreesCopies hm r1 r2)
            (Wire.gate (Fin.natAdd g k)) ≤ 2)
      refine ⟨fun z ↦ ?_, fun k ↦ ?_⟩
      · rw [← wire_cast_step hcast z]
        dsimp only [copyTreeUsage]
        rw [programWireFanOut_cast hcast]
        have hc := hcopies_le (((z.castSucc.castSucc.castSucc).castAdd r1.extra).castAdd r2.extra)
        have hcomb := hcombined ((z.castSucc.castSucc.castSucc).castAdd r1.extra)
        have hstep1 := h1_old z.castSucc.castSucc.castSucc
        have hne_v1 : z.castSucc.castSucc.castSucc ≠ v₁ := by
          intro h
          have h' := wire_castSucc_injective h
          cases z <;> simp [Fin.castSucc_ne_last] at h'
        have hne_v2 : ((z.castSucc.castSucc.castSucc).castAdd r1.extra) ≠ v₂.castAdd r1.extra := by
          intro h
          have h' := wire_castAdd_injective h
          cases z <;> simp [v₂, Fin.castSucc_ne_last] at h'
        simp only [hne_v1, hne_v2, ↓reduceIte, add_zero] at hstep1 hcomb
        rw [copySplitProgram_fan_old] at hstep1
        by_cases hzw : z = w
        · subst hzw; simp only [↓reduceIte, hmin] at hstep1 ⊢; omega
        · simp only [hzw, ↓reduceIte, add_zero] at hstep1 ⊢; omega
      · by_cases hk0 : k.val = 0
        · have hwire : (Wire.gate (Fin.natAdd g k) : Wire n (g + (3 + r1.extra + r2.extra))) =
              hcast ▸ (((u.castSucc.castSucc).castAdd r1.extra).castAdd r2.extra) :=
            (wire_cast_gate_val hcast _ _
              (by simp only [Fin.val_castAdd, Fin.val_castSucc, Fin.val_last, Fin.val_natAdd, hk0,
                add_zero])).symm
          rw [hwire]; dsimp only [copyTreeUsage]; rw [programWireFanOut_cast hcast]
          have hc := hcopies_le (((u.castSucc.castSucc).castAdd r1.extra).castAdd r2.extra)
          have hcomb := hcombined ((u.castSucc.castSucc).castAdd r1.extra)
          have hstep1 := h1_old u.castSucc.castSucc
          have hne_v1 : u.castSucc.castSucc ≠ v₁ := by
            intro h; have h' := wire_castSucc_injective h
            simp [u, Fin.castSucc_ne_last] at h'
          have hne_v2 : ((u.castSucc.castSucc).castAdd r1.extra) ≠ v₂.castAdd r1.extra := by
            intro h; have h' := wire_castAdd_injective h
            have hval := congrArg
              (fun x : Wire n _ ↦ match x with | .input _ => 0 | .gate j => j.val) h'
            simp [u, v₂] at hval
          simp only [hne_v1, hne_v2, ↓reduceIte, add_zero] at hstep1 hcomb
          rw [hp3_u] at hstep1; omega
        · by_cases hk1 : k.val = 1
          · have hwire : (Wire.gate (Fin.natAdd g k) : Wire n (g + (3 + r1.extra + r2.extra))) =
                hcast ▸ ((v₁.castAdd r1.extra).castAdd r2.extra) :=
              (wire_cast_gate_val hcast _ _ (by simp; omega)).symm
            rw [hwire]; dsimp only [copyTreeUsage]; rw [programWireFanOut_cast hcast]
            have hc := hcopies_le ((v₁.castAdd r1.extra).castAdd r2.extra)
            have hcomb := hcombined (v₁.castAdd r1.extra)
            have hstep1 := h1_old v₁
            have hne_v2 : v₁.castAdd r1.extra ≠ v₂.castAdd r1.extra := by
              intro h; have h' := wire_castAdd_injective h
              have hval := congrArg
                (fun x : Wire n _ ↦ match x with | .input _ => 0 | .gate j => j.val) h'
              simp [v₁, v₂] at hval
            simp only [↓reduceIte, hne_v2, add_zero] at hstep1 hcomb
            rw [hp3_v1, zero_add] at hstep1
            have : min m₁ 2 ≤ 2 := Nat.min_le_right _ _
            omega
          · by_cases hk2 : k.val = 2
            · have hwire : (Wire.gate (Fin.natAdd g k) : Wire n (g + (3 + r1.extra + r2.extra))) =
                  hcast ▸ ((v₂.castAdd r1.extra).castAdd r2.extra) :=
                (wire_cast_gate_val hcast _ _ (by simp; omega)).symm
              rw [hwire]; dsimp only [copyTreeUsage]; rw [programWireFanOut_cast hcast]
              have hc := hcopies_le ((v₂.castAdd r1.extra).castAdd r2.extra)
              have hcomb := hcombined (v₂.castAdd r1.extra)
              have hstep1 := h1_old v₂
              have hne_v1 : v₂ ≠ v₁ := by
                intro h
                have hval := congrArg
                  (fun x : Wire n _ ↦ match x with | .input _ => 0 | .gate j => j.val) h
                simp [v₁, v₂] at hval
              simp only [hne_v1, ↓reduceIte, add_zero] at hstep1 hcomb
              rw [hp3_v2] at hstep1
              have : min m₂ 2 ≤ 2 := Nat.min_le_right _ _
              omega
            · by_cases hkr1 : k.val < 3 + r1.extra
              · let j₁ : Fin r1.extra := ⟨k.val - 3, by omega⟩
                have hwire : (Wire.gate (Fin.natAdd g k) : Wire n (g + (3 + r1.extra + r2.extra))) =
                    hcast ▸ ((Wire.gate (Fin.natAdd (g + 3) j₁)).castAdd r2.extra) :=
                  (wire_cast_gate_val hcast _ _ (by simp [j₁]; omega)).symm
                rw [hwire]; dsimp only [copyTreeUsage]; rw [programWireFanOut_cast hcast]
                have hc := hcopies_le ((Wire.gate (Fin.natAdd (g + 3) j₁)).castAdd r2.extra)
                have hcomb := hcombined (Wire.gate (Fin.natAdd (g + 3) j₁))
                have hstep1 := h1_new j₁
                have hne_v2 : (Wire.gate (Fin.natAdd (g + 3) j₁) : Wire n (g + 3 + r1.extra)) ≠
                    v₂.castAdd r1.extra := by
                  intro h
                  have hval := congrArg
                    (fun x : Wire n _ ↦ match x with | .input _ => 0 | .gate j => j.val) h
                  simp [v₂] at hval; omega
                simp only [hne_v2, ↓reduceIte, add_zero] at hcomb
                omega
              · let j₂ : Fin r2.extra := ⟨k.val - (3 + r1.extra), by have := k.isLt; omega⟩
                have hwire : (Wire.gate (Fin.natAdd g k) : Wire n (g + (3 + r1.extra + r2.extra))) =
                    hcast ▸ (Wire.gate (Fin.natAdd (g + 3 + r1.extra) j₂)) :=
                  (wire_cast_gate_val hcast _ _ (by simp [j₂]; omega)).symm
                rw [hwire]; dsimp only [copyTreeUsage]; rw [programWireFanOut_cast hcast]
                have hc := hcopies_le (Wire.gate (Fin.natAdd (g + 3 + r1.extra) j₂))
                have hstep2 : copyTreeUsage r2.prog r2.copies
                    (Wire.gate (Fin.natAdd (g + 3 + r1.extra) j₂)) ≤ 2 := h2_new j₂
                have hcard1_zero : (Finset.univ.filter fun j : Fin m₁ ↦
                    (r1.copies j).castAdd r2.extra =
                      Wire.gate (Fin.natAdd (g + 3 + r1.extra) j₂)).card = 0 := by
                  rw [card_eq_zero, filter_eq_empty_iff]
                  intro j _ h
                  cases hr : r1.copies j with
                  | input _ => simp [hr] at h
                  | gate a =>
                    simp only [hr, Wire.castAdd_gate, Wire.gate.injEq] at h
                    have hval := congrArg Fin.val h
                    simp at hval; omega
                rw [hcard1_zero, zero_add] at hc
                dsimp only [copyTreeUsage] at hstep2; omega

end CopyTree

end PaperLib.Circuits
