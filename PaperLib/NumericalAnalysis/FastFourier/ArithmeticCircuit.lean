module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Straight-Line Arithmetic Circuits and Complex-to-Real Compilation

This module defines straight-line arithmetic circuits over an arbitrary field `K` and establishes
combinator semantics together with unconditional compilation from complex circuits (`K = ℂ`) to
real circuits (`K = ℝ`):

1. **Elementary operations, wires, and gates**:
   `NumericalAnalysis.ArithmeticOp` (`add`, `sub`, `mul`, `div`), level-indexed wires
   `NumericalAnalysis.ArithmeticWire K α k` (`const`, `input`, `gate`), structural wire maps
   (`castLE`, `shiftGates`, `mapInput`, `substWire`), level-indexed gates
   `NumericalAnalysis.ArithmeticGate K α k`, and `evalVal` semantics.
2. **Straight-line arithmetic circuits and combinators**:
   `NumericalAnalysis.ArithmeticCircuit K α β`, recursive gate evaluation `gateVal`, wire
   evaluation `wireVal`, circuit evaluation `eval`, prefix congruence `gateVal_congr_prefix`, and
   exact size and evaluation theorems for `id`, `wireMap`, `mapInput`, `reindexOutput`, `comp`,
   `prod`, and `finPi`.
3. **Unconditional complex-to-real compilation**:
   `NumericalAnalysis.ArithmeticCircuit.toReal`, compiling each complex arithmetic gate into an
   11-gate real arithmetic block (`toReal_size : (C.toReal).size = 11 * C.size`) so that
   `(C.toReal).eval env b = (C.eval (fun a ↦ (env a : ℂ)) b).re` holds unconditionally for all
   real input assignments `env : α → ℝ` (including division by zero under Lean's totalized field
   division), together with `eval_toReal_of_eq_ofReal` and concrete polynomial and complex
   division witnesses.

## Main declarations

- **Operations, wires, and gates**:
  `NumericalAnalysis.ArithmeticOp`, `NumericalAnalysis.ArithmeticOp.eval`,
  `NumericalAnalysis.ArithmeticWire`, `NumericalAnalysis.ArithmeticWire.castLE`,
  `NumericalAnalysis.ArithmeticWire.shiftGates`, `NumericalAnalysis.ArithmeticWire.mapInput`,
  `NumericalAnalysis.ArithmeticWire.substWire`, `NumericalAnalysis.ArithmeticWire.evalVal`,
  `NumericalAnalysis.ArithmeticGate`, `NumericalAnalysis.ArithmeticGate.castLE`,
  `NumericalAnalysis.ArithmeticGate.shiftGates`, `NumericalAnalysis.ArithmeticGate.mapInput`,
  `NumericalAnalysis.ArithmeticGate.substGate`, `NumericalAnalysis.ArithmeticGate.evalVal`.
- **Circuits and evaluation**:
  `NumericalAnalysis.ArithmeticCircuit`, `NumericalAnalysis.ArithmeticCircuit.gateVal`,
  `NumericalAnalysis.ArithmeticCircuit.gateVal_eq`,
  `NumericalAnalysis.ArithmeticCircuit.gateVal_congr`,
  `NumericalAnalysis.ArithmeticCircuit.gateVal_congr_prefix`,
  `NumericalAnalysis.ArithmeticCircuit.wireVal`,
  `NumericalAnalysis.ArithmeticCircuit.wireVal_def`,
  `NumericalAnalysis.ArithmeticCircuit.wireVal_const`,
  `NumericalAnalysis.ArithmeticCircuit.wireVal_input`,
  `NumericalAnalysis.ArithmeticCircuit.wireVal_gate`,
  `NumericalAnalysis.ArithmeticCircuit.wireVal_castLE`,
  `NumericalAnalysis.ArithmeticCircuit.eval`,
  `NumericalAnalysis.ArithmeticCircuit.eval_def`,
  `NumericalAnalysis.ArithmeticCircuit.eval_congr`.
- **Combinators**:
  `NumericalAnalysis.ArithmeticCircuit.id`, `NumericalAnalysis.ArithmeticCircuit.eval_id`,
  `NumericalAnalysis.ArithmeticCircuit.wireMap`,
  `NumericalAnalysis.ArithmeticCircuit.eval_wireMap`,
  `NumericalAnalysis.ArithmeticCircuit.mapInput`,
  `NumericalAnalysis.ArithmeticCircuit.eval_mapInput`,
  `NumericalAnalysis.ArithmeticCircuit.reindexOutput`,
  `NumericalAnalysis.ArithmeticCircuit.eval_reindexOutput`,
  `NumericalAnalysis.ArithmeticCircuit.comp`, `NumericalAnalysis.ArithmeticCircuit.eval_comp`,
  `NumericalAnalysis.ArithmeticCircuit.prod`,
  `NumericalAnalysis.ArithmeticCircuit.eval_prod_inl`,
  `NumericalAnalysis.ArithmeticCircuit.eval_prod_inr`,
  `NumericalAnalysis.ArithmeticCircuit.finPi`, `NumericalAnalysis.ArithmeticCircuit.finPi_size`,
  `NumericalAnalysis.ArithmeticCircuit.finPi_size_const`,
  `NumericalAnalysis.ArithmeticCircuit.eval_finPi`.
- **Complex-to-real compilation and witnesses**:
  `NumericalAnalysis.ArithmeticWire.toRealRe`, `NumericalAnalysis.ArithmeticWire.toRealIm`,
  `NumericalAnalysis.toRealBlockGate`,
  `NumericalAnalysis.ArithmeticCircuit.toReal`,
  `NumericalAnalysis.ArithmeticCircuit.toReal_size`,
  `NumericalAnalysis.ArithmeticCircuit.eval_toReal`,
  `NumericalAnalysis.ArithmeticCircuit.eval_toReal_of_eq_ofReal`,
  `NumericalAnalysis.quadraticPolyCircuit`, `NumericalAnalysis.quadraticPolyCircuit_size`,
  `NumericalAnalysis.quadraticPolyCircuit_eval`,
  `NumericalAnalysis.complexReciprocalCircuit`,
  `NumericalAnalysis.complexNormSqViaDivWitness`.

## References

* Paweł Woźny, Filip Chudy, *Fast subdivision of Bézier curves*, arXiv:2509.15691 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace NumericalAnalysis

private theorem fin_strong_induction {n : ℕ} {P : Fin n → Prop}
    (ih : ∀ k : Fin n, (∀ j : Fin n, j.val < k.val → P j) → P k)
    (k : Fin n) : P k := by
  suffices h : ∀ (m : ℕ) (hm : m < n), P ⟨m, hm⟩ from h k.val k.isLt
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ihNat =>
    intro hm
    exact ih ⟨m, hm⟩ (fun j hj ↦ ihNat j.val hj j.isLt)

/-! ### Elementary Operations -/

/-- Elementary binary field operations supported by straight-line arithmetic circuits. -/
inductive ArithmeticOp : Type where
  /-- Field addition `x + y`. -/
  | add
  /-- Field subtraction `x - y`. -/
  | sub
  /-- Field multiplication `x * y`. -/
  | mul
  /-- Field division `x / y` (totalized with `x / 0 = 0` in Lean's `Field`). -/
  | div
  deriving DecidableEq, Repr

namespace ArithmeticOp

/-- Evaluates a binary arithmetic operation `op` on field elements `x, y : K`. -/
def eval {K : Type*} [Field K] (op : ArithmeticOp) (x y : K) : K :=
  match op with
  | .add => x + y
  | .sub => x - y
  | .mul => x * y
  | .div => x / y

/-- Unfolding equation for `ArithmeticOp.eval`. -/
theorem eval_def {K : Type*} [Field K] (op : ArithmeticOp) (x y : K) :
    op.eval x y = match op with
      | .add => x + y
      | .sub => x - y
      | .mul => x * y
      | .div => x / y :=
  rfl

/-- Evaluation of `ArithmeticOp.add`. -/
@[simp, grind =]
theorem eval_add {K : Type*} [Field K] (x y : K) : eval .add x y = x + y := rfl

/-- Evaluation of `ArithmeticOp.sub`. -/
@[simp, grind =]
theorem eval_sub {K : Type*} [Field K] (x y : K) : eval .sub x y = x - y := rfl

/-- Evaluation of `ArithmeticOp.mul`. -/
@[simp, grind =]
theorem eval_mul {K : Type*} [Field K] (x y : K) : eval .mul x y = x * y := rfl

/-- Evaluation of `ArithmeticOp.div`. -/
@[simp, grind =]
theorem eval_div {K : Type*} [Field K] (x y : K) : eval .div x y = x / y := rfl

end ArithmeticOp

/-! ### Straight-Line Wires -/

/-- An input wire to a gate at level `k`, referencing either a field constant in `K`, a circuit
input variable in `α`, or the output of an earlier gate `j : Fin k`. -/
inductive ArithmeticWire (K : Type*) (α : Type*) (k : ℕ) : Type _ where
  /-- A constant scalar wire carrying `c : K`. -/
  | const (c : K)
  /-- A primary input wire carrying variable `x : α`. -/
  | input (x : α)
  /-- An internal wire referencing the output of gate `j : Fin k`. -/
  | gate (j : Fin k)

namespace ArithmeticWire

/-- Weakens the gate-index bound of a wire along `h : k ≤ m`. -/
def castLE {K α : Type*} {k m : ℕ} (h : k ≤ m) :
    ArithmeticWire K α k → ArithmeticWire K α m
  | .const c => .const c
  | .input x => .input x
  | .gate j => .gate (j.castLE h)

/-- Unfolding equation for `ArithmeticWire.castLE`. -/
theorem castLE_def {K α : Type*} {k m : ℕ} (h : k ≤ m) (w : ArithmeticWire K α k) :
    w.castLE h = match w with
      | .const c => .const c
      | .input x => .input x
      | .gate j => .gate (j.castLE h) := by cases w <;> rfl

/-- `castLE` preserves constant wires. -/
@[simp, grind =] theorem castLE_const {K α : Type*} {k m : ℕ} (h : k ≤ m) (c : K) :
    (ArithmeticWire.const c : ArithmeticWire K α k).castLE h = .const c := rfl

/-- `castLE` preserves input wires. -/
@[simp, grind =] theorem castLE_input {K α : Type*} {k m : ℕ} (h : k ≤ m) (x : α) :
    (ArithmeticWire.input x : ArithmeticWire K α k).castLE h = .input x := rfl

/-- `castLE` casts gate indices via `Fin.castLE`. -/
@[simp, grind =] theorem castLE_gate {K α : Type*} {k m : ℕ} (h : k ≤ m) (j : Fin k) :
    (ArithmeticWire.gate j : ArithmeticWire K α k).castLE h = .gate (j.castLE h) := rfl

/-- Reflexive `castLE` is the identity on wires. -/
@[simp, grind =] theorem castLE_rfl {K α : Type*} {k : ℕ} (w : ArithmeticWire K α k) :
    w.castLE le_rfl = w := by cases w <;> rfl

/-- Composition of `castLE` along `h₁ : k ≤ m` and `h₂ : m ≤ n`. -/
@[simp] theorem castLE_castLE {K α : Type*} {k m n : ℕ} (h₁ : k ≤ m) (h₂ : m ≤ n)
    (w : ArithmeticWire K α k) :
    (w.castLE h₁).castLE h₂ = w.castLE (le_trans h₁ h₂) := by cases w <;> rfl

/-- Shifts all gate references in a wire upward by `shift`, mapping level `k` to `shift + k`. -/
def shiftGates {K α : Type*} (shift : ℕ) {k : ℕ} :
    ArithmeticWire K α k → ArithmeticWire K α (shift + k)
  | .const c => .const c
  | .input x => .input x
  | .gate j => .gate ⟨shift + j.val, Nat.add_lt_add_left j.isLt shift⟩

/-- Unfolding equation for `ArithmeticWire.shiftGates`. -/
theorem shiftGates_def {K α : Type*} (shift : ℕ) {k : ℕ} (w : ArithmeticWire K α k) :
    w.shiftGates shift = match w with
      | .const c => .const c
      | .input x => .input x
      | .gate j => .gate ⟨shift + j.val, Nat.add_lt_add_left j.isLt shift⟩ := by
  cases w <;> rfl

/-- `shiftGates` preserves constant wires. -/
@[simp, grind =] theorem shiftGates_const {K α : Type*} (shift : ℕ) {k : ℕ} (c : K) :
    (ArithmeticWire.const c : ArithmeticWire K α k).shiftGates shift = .const c := rfl

/-- `shiftGates` preserves input wires. -/
@[simp, grind =] theorem shiftGates_input {K α : Type*} (shift : ℕ) {k : ℕ} (x : α) :
    (ArithmeticWire.input x : ArithmeticWire K α k).shiftGates shift = .input x := rfl

/-- `shiftGates` adds `shift` to gate indices. -/
@[simp, grind =] theorem shiftGates_gate {K α : Type*} (shift : ℕ) {k : ℕ} (j : Fin k) :
    (ArithmeticWire.gate j : ArithmeticWire K α k).shiftGates shift =
      .gate ⟨shift + j.val, Nat.add_lt_add_left j.isLt shift⟩ := rfl

/-- Shifting gates by `0` and casting `0 + k ≤ k` recovers the original wire. -/
@[simp, grind =] theorem shiftGates_zero {K α : Type*} {k : ℕ} (w : ArithmeticWire K α k) :
    (w.shiftGates 0).castLE (le_of_eq (Nat.zero_add k)) = w := by
  cases w with
  | const _ | input _ => rfl
  | gate j => simp only [shiftGates_gate, castLE_gate]; congr 1; ext; simp

/-- Renames primary input variables of a wire along `f : α → γ`. -/
def mapInput {K α γ : Type*} {k : ℕ} (f : α → γ) :
    ArithmeticWire K α k → ArithmeticWire K γ k
  | .const c => .const c
  | .input x => .input (f x)
  | .gate j => .gate j

/-- Unfolding equation for `ArithmeticWire.mapInput`. -/
theorem mapInput_def {K α γ : Type*} {k : ℕ} (f : α → γ) (w : ArithmeticWire K α k) :
    w.mapInput f = match w with
      | .const c => .const c
      | .input x => .input (f x)
      | .gate j => .gate j := by cases w <;> rfl

/-- `mapInput` preserves constant wires. -/
@[simp, grind =] theorem mapInput_const {K α γ : Type*} {k : ℕ} (f : α → γ) (c : K) :
    (ArithmeticWire.const c : ArithmeticWire K α k).mapInput f = .const c := rfl

/-- `mapInput` applies `f` to input wires. -/
@[simp, grind =] theorem mapInput_input {K α γ : Type*} {k : ℕ} (f : α → γ) (x : α) :
    (ArithmeticWire.input x : ArithmeticWire K α k).mapInput f = .input (f x) := rfl

/-- `mapInput` preserves gate wires. -/
@[simp, grind =] theorem mapInput_gate {K α γ : Type*} {k : ℕ} (f : α → γ) (j : Fin k) :
    (ArithmeticWire.gate j : ArithmeticWire K α k).mapInput f = .gate j := rfl

/-- Substitutes wires `sub : α → ArithmeticWire K γ (shift + k)` for primary inputs while
shifting existing gate indices by `shift`. -/
def substWire {K α γ : Type*} (shift : ℕ) {k : ℕ}
    (sub : α → ArithmeticWire K γ (shift + k)) :
    ArithmeticWire K α k → ArithmeticWire K γ (shift + k)
  | .const c => .const c
  | .input x => sub x
  | .gate j => .gate ⟨shift + j.val, Nat.add_lt_add_left j.isLt shift⟩

/-- Unfolding equation for `ArithmeticWire.substWire`. -/
theorem substWire_def {K α γ : Type*} (shift : ℕ) {k : ℕ}
    (sub : α → ArithmeticWire K γ (shift + k)) (w : ArithmeticWire K α k) :
    w.substWire shift sub = match w with
      | .const c => .const c
      | .input x => sub x
      | .gate j => .gate ⟨shift + j.val, Nat.add_lt_add_left j.isLt shift⟩ := by
  cases w <;> rfl

/-- `substWire` preserves constant wires. -/
@[simp, grind =] theorem substWire_const {K α γ : Type*} (shift : ℕ) {k : ℕ}
    (sub : α → ArithmeticWire K γ (shift + k)) (c : K) :
    (ArithmeticWire.const c : ArithmeticWire K α k).substWire shift sub = .const c := rfl

/-- `substWire` replaces input `x` with `sub x`. -/
@[simp, grind =] theorem substWire_input {K α γ : Type*} (shift : ℕ) {k : ℕ}
    (sub : α → ArithmeticWire K γ (shift + k)) (x : α) :
    (ArithmeticWire.input x : ArithmeticWire K α k).substWire shift sub = sub x := rfl

/-- `substWire` shifts gate indices upward by `shift`. -/
@[simp, grind =] theorem substWire_gate {K α γ : Type*} (shift : ℕ) {k : ℕ}
    (sub : α → ArithmeticWire K γ (shift + k)) (j : Fin k) :
    (ArithmeticWire.gate j : ArithmeticWire K α k).substWire shift sub =
      .gate ⟨shift + j.val, Nat.add_lt_add_left j.isLt shift⟩ := rfl

/-- Evaluates a wire `w : ArithmeticWire K α k` given primary input values `env : α → K` and
previous gate values `prev : Fin k → K`. -/
def evalVal {K α : Type*} {k : ℕ} (env : α → K) (prev : Fin k → K) :
    ArithmeticWire K α k → K
  | .const c => c
  | .input x => env x
  | .gate j => prev j

/-- Unfolding equation for `ArithmeticWire.evalVal`. -/
theorem evalVal_def {K α : Type*} {k : ℕ} (env : α → K) (prev : Fin k → K)
    (w : ArithmeticWire K α k) :
    w.evalVal env prev = match w with
      | .const c => c | .input x => env x | .gate j => prev j := by cases w <;> rfl

/-- Value of a constant wire under `evalVal`. -/
@[simp, grind =] theorem evalVal_const {K α : Type*} {k : ℕ} (env : α → K)
    (prev : Fin k → K) (c : K) :
    (ArithmeticWire.const c : ArithmeticWire K α k).evalVal env prev = c := rfl

/-- Value of an input wire under `evalVal`. -/
@[simp, grind =] theorem evalVal_input {K α : Type*} {k : ℕ} (env : α → K)
    (prev : Fin k → K) (x : α) :
    (ArithmeticWire.input x : ArithmeticWire K α k).evalVal env prev = env x := rfl

/-- Value of a gate wire under `evalVal`. -/
@[simp, grind =] theorem evalVal_gate {K α : Type*} {k : ℕ} (env : α → K)
    (prev : Fin k → K) (j : Fin k) :
    (ArithmeticWire.gate j : ArithmeticWire K α k).evalVal env prev = prev j := rfl

/-- `evalVal` commutes with `castLE` by restricting `prev`. -/
@[simp, grind =] theorem evalVal_castLE {K α : Type*} {k m : ℕ} (h : k ≤ m)
    (env : α → K) (prev : Fin m → K) (w : ArithmeticWire K α k) :
    (w.castLE h).evalVal env prev =
      w.evalVal env (fun j ↦ prev ⟨j.val, lt_of_lt_of_le j.isLt h⟩) := by cases w <;> rfl

/-- `evalVal` commutes with `shiftGates` by shifting `prev`. -/
@[simp, grind =] theorem evalVal_shiftGates {K α : Type*} (shift : ℕ) {k : ℕ}
    (env : α → K) (prev : Fin (shift + k) → K) (w : ArithmeticWire K α k) :
    (w.shiftGates shift).evalVal env prev =
      w.evalVal env (fun j ↦ prev ⟨shift + j.val, Nat.add_lt_add_left j.isLt shift⟩) := by
  cases w <;> rfl

/-- `evalVal` commutes with `mapInput` by precomposing `env`. -/
@[simp, grind =] theorem evalVal_mapInput {K α γ : Type*} {k : ℕ} (f : α → γ)
    (env : γ → K) (prev : Fin k → K) (w : ArithmeticWire K α k) :
    (w.mapInput f).evalVal env prev = w.evalVal (fun a ↦ env (f a)) prev := by
  cases w <;> rfl

/-- `evalVal` commutes with `substWire` by evaluating substituted wires and shifting `prev`. -/
@[simp, grind =] theorem evalVal_substWire {K α γ : Type*} (shift : ℕ) {k : ℕ}
    (sub : α → ArithmeticWire K γ (shift + k)) (env : γ → K)
    (prev : Fin (shift + k) → K) (w : ArithmeticWire K α k) :
    (w.substWire shift sub).evalVal env prev =
      w.evalVal (fun a ↦ (sub a).evalVal env prev)
        (fun j ↦ prev ⟨shift + j.val, Nat.add_lt_add_left j.isLt shift⟩) := by
  cases w <;> rfl

end ArithmeticWire

/-! ### Arithmetic Gates -/

/-- A single straight-line gate at level `k`, applying `op` to two wires `lhs` and `rhs` whose
gate references lie strictly below `k`. -/
@[ext]
structure ArithmeticGate (K : Type*) (α : Type*) (k : ℕ) : Type _ where
  /-- Binary field operation performed by this gate. -/
  op : ArithmeticOp
  /-- Left input wire of this gate. -/
  lhs : ArithmeticWire K α k
  /-- Right input wire of this gate. -/
  rhs : ArithmeticWire K α k

namespace ArithmeticGate

/-- Weakens the gate-index bound of a gate along `h : k ≤ m`. -/
def castLE {K α : Type*} {k m : ℕ} (h : k ≤ m) (g : ArithmeticGate K α k) :
    ArithmeticGate K α m where
  op := g.op
  lhs := g.lhs.castLE h
  rhs := g.rhs.castLE h

/-- Unfolding equation for `ArithmeticGate.castLE`. -/
theorem castLE_def {K α : Type*} {k m : ℕ} (h : k ≤ m) (g : ArithmeticGate K α k) :
    g.castLE h = ⟨g.op, g.lhs.castLE h, g.rhs.castLE h⟩ := rfl

/-- Operation field of `castLE`. -/
@[simp, grind =] theorem castLE_op {K α : Type*} {k m : ℕ} (h : k ≤ m) (g : ArithmeticGate K α k) :
    (g.castLE h).op = g.op := rfl

/-- Left wire of `castLE`. -/
@[simp, grind =] theorem castLE_lhs {K α : Type*} {k m : ℕ} (h : k ≤ m)
    (g : ArithmeticGate K α k) : (g.castLE h).lhs = g.lhs.castLE h := rfl

/-- Right wire of `castLE`. -/
@[simp, grind =] theorem castLE_rhs {K α : Type*} {k m : ℕ} (h : k ≤ m)
    (g : ArithmeticGate K α k) : (g.castLE h).rhs = g.rhs.castLE h := rfl

/-- Reflexive `castLE` is the identity on gates. -/
@[simp, grind =] theorem castLE_rfl {K α : Type*} {k : ℕ} (g : ArithmeticGate K α k) :
    g.castLE le_rfl = g := by ext <;> simp

/-- Shifts all gate references in a gate upward by `shift`. -/
def shiftGates {K α : Type*} (shift : ℕ) {k : ℕ} (g : ArithmeticGate K α k) :
    ArithmeticGate K α (shift + k) where
  op := g.op
  lhs := g.lhs.shiftGates shift
  rhs := g.rhs.shiftGates shift

/-- Unfolding equation for `ArithmeticGate.shiftGates`. -/
theorem shiftGates_def {K α : Type*} (shift : ℕ) {k : ℕ} (g : ArithmeticGate K α k) :
    g.shiftGates shift = ⟨g.op, g.lhs.shiftGates shift, g.rhs.shiftGates shift⟩ := rfl

/-- Operation field of `shiftGates`. -/
@[simp, grind =] theorem shiftGates_op {K α : Type*} (shift : ℕ) {k : ℕ}
    (g : ArithmeticGate K α k) : (g.shiftGates shift).op = g.op := rfl

/-- Left wire of `shiftGates`. -/
@[simp, grind =] theorem shiftGates_lhs {K α : Type*} (shift : ℕ) {k : ℕ}
    (g : ArithmeticGate K α k) : (g.shiftGates shift).lhs = g.lhs.shiftGates shift := rfl

/-- Right wire of `shiftGates`. -/
@[simp, grind =] theorem shiftGates_rhs {K α : Type*} (shift : ℕ) {k : ℕ}
    (g : ArithmeticGate K α k) : (g.shiftGates shift).rhs = g.rhs.shiftGates shift := rfl

/-- Renames primary input variables of a gate along `f : α → γ`. -/
def mapInput {K α γ : Type*} {k : ℕ} (f : α → γ) (g : ArithmeticGate K α k) :
    ArithmeticGate K γ k where
  op := g.op
  lhs := g.lhs.mapInput f
  rhs := g.rhs.mapInput f

/-- Unfolding equation for `ArithmeticGate.mapInput`. -/
theorem mapInput_def {K α γ : Type*} {k : ℕ} (f : α → γ) (g : ArithmeticGate K α k) :
    g.mapInput f = ⟨g.op, g.lhs.mapInput f, g.rhs.mapInput f⟩ := rfl

/-- Operation field of `mapInput`. -/
@[simp, grind =] theorem mapInput_op {K α γ : Type*} {k : ℕ} (f : α → γ)
    (g : ArithmeticGate K α k) : (g.mapInput f).op = g.op := rfl

/-- Left wire of `mapInput`. -/
@[simp, grind =] theorem mapInput_lhs {K α γ : Type*} {k : ℕ} (f : α → γ)
    (g : ArithmeticGate K α k) : (g.mapInput f).lhs = g.lhs.mapInput f := rfl

/-- Right wire of `mapInput`. -/
@[simp, grind =] theorem mapInput_rhs {K α γ : Type*} {k : ℕ} (f : α → γ)
    (g : ArithmeticGate K α k) : (g.mapInput f).rhs = g.rhs.mapInput f := rfl

/-- Substitutes wires `sub : α → ArithmeticWire K γ (shift + k)` for primary inputs in a gate
while shifting existing gate indices by `shift`. -/
def substGate {K α γ : Type*} (shift : ℕ) {k : ℕ}
    (sub : α → ArithmeticWire K γ (shift + k)) (g : ArithmeticGate K α k) :
    ArithmeticGate K γ (shift + k) where
  op := g.op
  lhs := g.lhs.substWire shift sub
  rhs := g.rhs.substWire shift sub

/-- Unfolding equation for `ArithmeticGate.substGate`. -/
theorem substGate_def {K α γ : Type*} (shift : ℕ) {k : ℕ}
    (sub : α → ArithmeticWire K γ (shift + k)) (g : ArithmeticGate K α k) :
    g.substGate shift sub = ⟨g.op, g.lhs.substWire shift sub, g.rhs.substWire shift sub⟩ := rfl

/-- Operation field of `substGate`. -/
@[simp, grind =] theorem substGate_op {K α γ : Type*} (shift : ℕ) {k : ℕ}
    (sub : α → ArithmeticWire K γ (shift + k)) (g : ArithmeticGate K α k) :
    (g.substGate shift sub).op = g.op := rfl

/-- Left wire of `substGate`. -/
@[simp, grind =] theorem substGate_lhs {K α γ : Type*} (shift : ℕ) {k : ℕ}
    (sub : α → ArithmeticWire K γ (shift + k)) (g : ArithmeticGate K α k) :
    (g.substGate shift sub).lhs = g.lhs.substWire shift sub := rfl

/-- Right wire of `substGate`. -/
@[simp, grind =] theorem substGate_rhs {K α γ : Type*} (shift : ℕ) {k : ℕ}
    (sub : α → ArithmeticWire K γ (shift + k)) (g : ArithmeticGate K α k) :
    (g.substGate shift sub).rhs = g.rhs.substWire shift sub := rfl

/-- Evaluates a gate `g : ArithmeticGate K α k` given primary input values `env : α → K` and
previous gate values `prev : Fin k → K`. -/
def evalVal {K α : Type*} [Field K] {k : ℕ} (env : α → K) (prev : Fin k → K)
    (g : ArithmeticGate K α k) : K :=
  g.op.eval (g.lhs.evalVal env prev) (g.rhs.evalVal env prev)

/-- Unfolding equation for `ArithmeticGate.evalVal`. -/
theorem evalVal_def {K α : Type*} [Field K] {k : ℕ} (env : α → K) (prev : Fin k → K)
    (g : ArithmeticGate K α k) :
    g.evalVal env prev = g.op.eval (g.lhs.evalVal env prev) (g.rhs.evalVal env prev) := rfl

/-- Gate evaluation on an explicit constructor `⟨op, lhs, rhs⟩`. -/
@[simp, grind =] theorem evalVal_mk {K α : Type*} [Field K] {k : ℕ} (env : α → K)
    (prev : Fin k → K) (op : ArithmeticOp) (lhs rhs : ArithmeticWire K α k) :
    (ArithmeticGate.mk op lhs rhs).evalVal env prev =
      op.eval (lhs.evalVal env prev) (rhs.evalVal env prev) := rfl

/-- `evalVal` commutes with `castLE` on gates. -/
@[simp, grind =] theorem evalVal_castLE {K α : Type*} [Field K] {k m : ℕ} (h : k ≤ m)
    (env : α → K) (prev : Fin m → K) (g : ArithmeticGate K α k) :
    (g.castLE h).evalVal env prev =
      g.evalVal env (fun j ↦ prev ⟨j.val, lt_of_lt_of_le j.isLt h⟩) := by simp [evalVal_def]

/-- `evalVal` commutes with `shiftGates` on gates. -/
@[simp, grind =] theorem evalVal_shiftGates {K α : Type*} [Field K] (shift : ℕ) {k : ℕ}
    (env : α → K) (prev : Fin (shift + k) → K) (g : ArithmeticGate K α k) :
    (g.shiftGates shift).evalVal env prev =
      g.evalVal env (fun j ↦ prev ⟨shift + j.val, Nat.add_lt_add_left j.isLt shift⟩) := by
  simp [evalVal_def]

/-- `evalVal` commutes with `mapInput` on gates. -/
@[simp, grind =] theorem evalVal_mapInput {K α γ : Type*} [Field K] {k : ℕ} (f : α → γ)
    (env : γ → K) (prev : Fin k → K) (g : ArithmeticGate K α k) :
    (g.mapInput f).evalVal env prev = g.evalVal (fun a ↦ env (f a)) prev := by
  simp [evalVal_def]

/-- `evalVal` commutes with `substGate` on gates. -/
@[simp, grind =] theorem evalVal_substGate {K α γ : Type*} [Field K] (shift : ℕ) {k : ℕ}
    (sub : α → ArithmeticWire K γ (shift + k)) (env : γ → K)
    (prev : Fin (shift + k) → K) (g : ArithmeticGate K α k) :
    (g.substGate shift sub).evalVal env prev =
      g.evalVal (fun a ↦ (sub a).evalVal env prev)
        (fun j ↦ prev ⟨shift + j.val, Nat.add_lt_add_left j.isLt shift⟩) := by
  simp [evalVal_def]

end ArithmeticGate

/-! ### Straight-Line Arithmetic Circuits and Evaluation -/

/-- A straight-line arithmetic circuit over a field `K` with primary inputs indexed by `α`,
outputs indexed by `β`, and `size` acyclic arithmetic gates ordered topologically. -/
@[ext]
structure ArithmeticCircuit (K : Type*) (α β : Type*) : Type _ where
  /-- Number of arithmetic gates in the circuit. -/
  size : ℕ
  /-- Topological sequence of gates; gate `k` may only reference gates strictly below `k.val`. -/
  gates : (k : Fin size) → ArithmeticGate K α k.val
  /-- Output wires indexed by `β`. -/
  outputs : β → ArithmeticWire K α size

namespace ArithmeticCircuit

/-- Recursively computes the value of gate `k : Fin C.size` on input assignment `env : α → K`. -/
def gateVal {K α β : Type*} [Field K] (C : ArithmeticCircuit K α β) (env : α → K)
    (k : Fin C.size) : K :=
  (C.gates k).evalVal env
    (fun j : Fin k.val ↦ C.gateVal env ⟨j.val, lt_trans j.isLt k.isLt⟩)
termination_by k.val
decreasing_by exact j.isLt

/-- Unfolding equation for `ArithmeticCircuit.gateVal`. -/
theorem gateVal_eq {K α β : Type*} [Field K] (C : ArithmeticCircuit K α β) (env : α → K)
    (k : Fin C.size) :
    C.gateVal env k =
      (C.gates k).evalVal env
        (fun j : Fin k.val ↦ C.gateVal env ⟨j.val, lt_trans j.isLt k.isLt⟩) := by
  rw [gateVal]

/-- Prefix congruence for `gateVal`: if `C₁` and `C₂` have identical gates up to `C₁.size ≤ C₂.size`
and agree on `env`, then their gate values agree on all gates of `C₁`. -/
theorem gateVal_congr_prefix {K α β₁ β₂ : Type*} [Field K]
    {C₁ : ArithmeticCircuit K α β₁} {C₂ : ArithmeticCircuit K α β₂}
    (hsize : C₁.size ≤ C₂.size)
    (hgates : ∀ k : Fin C₁.size, C₁.gates k = C₂.gates ⟨k.val, lt_of_lt_of_le k.isLt hsize⟩)
    {env₁ env₂ : α → K} (henv : ∀ a, env₁ a = env₂ a) (k : Fin C₁.size) :
    C₁.gateVal env₁ k = C₂.gateVal env₂ ⟨k.val, lt_of_lt_of_le k.isLt hsize⟩ := by
  induction k using fin_strong_induction with
  | ih k ih =>
    rw [gateVal_eq, gateVal_eq, hgates k]
    simp only [ArithmeticGate.evalVal_def]
    have hwire : ∀ w : ArithmeticWire K α k.val,
        w.evalVal env₁ (fun j : Fin k.val ↦ C₁.gateVal env₁ ⟨j.val, lt_trans j.isLt k.isLt⟩) =
        w.evalVal env₂ (fun j : Fin k.val ↦
          C₂.gateVal env₂ ⟨j.val, lt_trans j.isLt (lt_of_lt_of_le k.isLt hsize)⟩) := by
      intro w
      cases w with
      | const c => rfl
      | input x => exact henv x
      | gate j => exact ih ⟨j.val, lt_trans j.isLt k.isLt⟩ j.isLt
    rw [hwire, hwire]

/-- Full congruence for `gateVal` between two circuits of equal size and matching gates. -/
theorem gateVal_congr {K α β₁ β₂ : Type*} [Field K]
    {C₁ : ArithmeticCircuit K α β₁} {C₂ : ArithmeticCircuit K α β₂}
    (hsize : C₁.size = C₂.size)
    (hgates : ∀ k : Fin C₁.size, C₁.gates k = C₂.gates ⟨k.val, hsize ▸ k.isLt⟩)
    {env₁ env₂ : α → K} (henv : ∀ a, env₁ a = env₂ a) (k : Fin C₁.size) :
    C₁.gateVal env₁ k = C₂.gateVal env₂ ⟨k.val, hsize ▸ k.isLt⟩ :=
  gateVal_congr_prefix (le_of_eq hsize) (fun j ↦ hgates j) henv k

/-- Evaluates a wire `w : ArithmeticWire K α k` within `C` given `hk : k ≤ C.size`. -/
def wireVal {K α β : Type*} [Field K] (C : ArithmeticCircuit K α β) (env : α → K)
    {k : ℕ} (hk : k ≤ C.size) (w : ArithmeticWire K α k) : K :=
  w.evalVal env (fun j : Fin k ↦ C.gateVal env ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)

/-- Unfolding equation for `ArithmeticCircuit.wireVal`. -/
theorem wireVal_def {K α β : Type*} [Field K] (C : ArithmeticCircuit K α β) (env : α → K)
    {k : ℕ} (hk : k ≤ C.size) (w : ArithmeticWire K α k) :
    C.wireVal env hk w =
      w.evalVal env (fun j : Fin k ↦ C.gateVal env ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) :=
  rfl

/-- `wireVal` on a constant wire. -/
@[simp, grind =]
theorem wireVal_const {K α β : Type*} [Field K] (C : ArithmeticCircuit K α β) (env : α → K)
    {k : ℕ} (hk : k ≤ C.size) (c : K) :
    C.wireVal env hk (.const c) = c := rfl

/-- `wireVal` on an input wire. -/
@[simp, grind =]
theorem wireVal_input {K α β : Type*} [Field K] (C : ArithmeticCircuit K α β) (env : α → K)
    {k : ℕ} (hk : k ≤ C.size) (x : α) :
    C.wireVal env hk (.input x) = env x := rfl

/-- `wireVal` on a gate wire. -/
@[simp, grind =]
theorem wireVal_gate {K α β : Type*} [Field K] (C : ArithmeticCircuit K α β) (env : α → K)
    {k : ℕ} (hk : k ≤ C.size) (j : Fin k) :
    C.wireVal env hk (.gate j) = C.gateVal env ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ := rfl

/-- `wireVal` is invariant under weakening the level bound via `castLE`. -/
@[simp, grind =]
theorem wireVal_castLE {K α β : Type*} [Field K] (C : ArithmeticCircuit K α β) (env : α → K)
    {k m : ℕ} (h : k ≤ m) (hm : m ≤ C.size) (w : ArithmeticWire K α k) :
    C.wireVal env hm (w.castLE h) = C.wireVal env (le_trans h hm) w := by
  cases w <;> rfl

/-- Expresses `gateVal` directly in terms of `wireVal` on its two input wires. -/
theorem gateVal_eq_wireVal {K α β : Type*} [Field K] (C : ArithmeticCircuit K α β) (env : α → K)
    (k : Fin C.size) :
    C.gateVal env k =
      (C.gates k).op.eval
        (C.wireVal env (le_of_lt k.isLt) (C.gates k).lhs)
        (C.wireVal env (le_of_lt k.isLt) (C.gates k).rhs) := by
  rw [gateVal_eq]
  rfl

/-- Prefix congruence for `wireVal`. -/
theorem wireVal_congr_prefix {K α β₁ β₂ : Type*} [Field K]
    {C₁ : ArithmeticCircuit K α β₁} {C₂ : ArithmeticCircuit K α β₂}
    (hsize : C₁.size ≤ C₂.size)
    (hgates : ∀ k : Fin C₁.size, C₁.gates k = C₂.gates ⟨k.val, lt_of_lt_of_le k.isLt hsize⟩)
    {env₁ env₂ : α → K} (henv : ∀ a, env₁ a = env₂ a)
    {k : ℕ} (hk : k ≤ C₁.size) (w : ArithmeticWire K α k) :
    C₁.wireVal env₁ hk w = C₂.wireVal env₂ (le_trans hk hsize) w := by
  cases w with
  | const c => rfl
  | input x => exact henv x
  | gate j => exact gateVal_congr_prefix hsize hgates henv ⟨j.val, lt_of_lt_of_le j.isLt hk⟩

/-- Evaluates output `b : β` of circuit `C` on input assignment `env : α → K`. -/
def eval {K α β : Type*} [Field K] (C : ArithmeticCircuit K α β) (env : α → K) (b : β) : K :=
  C.wireVal env le_rfl (C.outputs b)

/-- Unfolding equation for `ArithmeticCircuit.eval`. -/
theorem eval_def {K α β : Type*} [Field K] (C : ArithmeticCircuit K α β) (env : α → K)
    (b : β) :
    C.eval env b = C.wireVal env le_rfl (C.outputs b) := rfl

/-- Congruence for `ArithmeticCircuit.eval` under equal gate sequences, cast outputs, and
pointwise equal environments. -/
theorem eval_congr {K α β : Type*} [Field K]
    {C₁ C₂ : ArithmeticCircuit K α β} (hsize : C₁.size = C₂.size)
    (hgates : ∀ k : Fin C₁.size, C₁.gates k = C₂.gates ⟨k.val, hsize ▸ k.isLt⟩)
    (houtputs : ∀ b : β, C₁.outputs b = (C₂.outputs b).castLE (le_of_eq hsize.symm))
    {env₁ env₂ : α → K} (henv : ∀ a, env₁ a = env₂ a) (b : β) :
    C₁.eval env₁ b = C₂.eval env₂ b := by
  have hle : C₁.size ≤ C₂.size := le_of_eq hsize
  rw [eval_def, eval_def, houtputs b,
    wireVal_congr_prefix hle (fun j ↦ hgates j) henv le_rfl
      ((C₂.outputs b).castLE (le_of_eq hsize.symm)),
    wireVal_castLE]

/-- Environment congruence for `ArithmeticCircuit.eval`. -/
theorem eval_congr_env {K α β : Type*} [Field K] (C : ArithmeticCircuit K α β)
    {env₁ env₂ : α → K} (henv : ∀ a, env₁ a = env₂ a) (b : β) :
    C.eval env₁ b = C.eval env₂ b :=
  eval_congr rfl (fun _ ↦ rfl) (fun b ↦ (C.outputs b).castLE_rfl.symm) henv b

/-! ### Circuit Combinators -/

/-- The zero-gate identity circuit passing inputs `α` directly to outputs `α`. -/
def id (K α : Type*) : ArithmeticCircuit K α α where
  size := 0
  gates k := Fin.elim0 k
  outputs a := .input a

/-- Size of the identity circuit is `0`. -/
@[simp, grind =]
theorem id_size (K α : Type*) : (ArithmeticCircuit.id K α).size = 0 := rfl

/-- Evaluation of the identity circuit returns the input assignment. -/
@[simp, grind =]
theorem eval_id {K : Type*} [Field K] (α : Type*) (env : α → K) (a : α) :
    (ArithmeticCircuit.id K α).eval env a = env a := rfl

/-- A zero-gate circuit wiring each output `b : β` directly to either a constant in `K` or an
input variable in `α`. -/
def wireMap (K α β : Type*) (f : β → K ⊕ α) : ArithmeticCircuit K α β where
  size := 0
  gates k := Fin.elim0 k
  outputs b := match f b with
    | .inl c => .const c
    | .inr a => .input a

/-- Size of `wireMap` is `0`. -/
@[simp, grind =]
theorem wireMap_size (K α β : Type*) (f : β → K ⊕ α) :
    (ArithmeticCircuit.wireMap K α β f).size = 0 := rfl

/-- Evaluation of `wireMap` returns the constant or input selected by `f`. -/
@[simp, grind =]
theorem eval_wireMap {K : Type*} [Field K] (α β : Type*) (f : β → K ⊕ α)
    (env : α → K) (b : β) :
    (ArithmeticCircuit.wireMap K α β f).eval env b =
      Sum.elim (fun c ↦ c) env (f b) := by
  rw [eval_def, wireVal_def]
  dsimp only [wireMap]
  rcases f b with c | a <;> rfl

/-- Reindexes primary inputs of `C` along `f : α → γ` without changing circuit size. -/
def mapInput {K α β γ : Type*} (C : ArithmeticCircuit K α β) (f : α → γ) :
    ArithmeticCircuit K γ β where
  size := C.size
  gates k := (C.gates k).mapInput f
  outputs b := (C.outputs b).mapInput f

/-- `mapInput` preserves circuit size. -/
@[simp, grind =]
theorem mapInput_size {K α β γ : Type*} (C : ArithmeticCircuit K α β) (f : α → γ) :
    (C.mapInput f).size = C.size := rfl

private theorem gateVal_mapInput {K α β γ : Type*} [Field K]
    (C : ArithmeticCircuit K α β) (f : α → γ) (env : γ → K) (k : Fin C.size) :
    (C.mapInput f).gateVal env ⟨k.val, k.isLt⟩ = C.gateVal (fun a ↦ env (f a)) k := by
  induction k using fin_strong_induction with
  | ih k ih =>
    rw [gateVal_eq, gateVal_eq]
    change ((C.gates k).mapInput f).evalVal env _ = _
    rw [ArithmeticGate.evalVal_mapInput]
    congr 1
    ext j
    exact ih ⟨j.val, lt_trans j.isLt k.isLt⟩ j.isLt

private theorem wireVal_mapInput {K α β γ : Type*} [Field K]
    (C : ArithmeticCircuit K α β) (f : α → γ) (env : γ → K)
    {k : ℕ} (hk : k ≤ C.size) (w : ArithmeticWire K α k) :
    (C.mapInput f).wireVal env hk (w.mapInput f) =
      C.wireVal (fun a ↦ env (f a)) hk w := by
  dsimp only [wireVal]
  rw [ArithmeticWire.evalVal_mapInput]
  congr 1
  ext j
  exact gateVal_mapInput C f env ⟨j.val, lt_of_lt_of_le j.isLt hk⟩

/-- Evaluating `C.mapInput f` under `env` equals evaluating `C` under `fun a ↦ env (f a)`. -/
@[simp, grind =]
theorem eval_mapInput {K α β γ : Type*} [Field K] (C : ArithmeticCircuit K α β) (f : α → γ)
    (env : γ → K) (b : β) :
    (C.mapInput f).eval env b = C.eval (fun a ↦ env (f a)) b :=
  wireVal_mapInput C f env le_rfl (C.outputs b)

/-- Reindexes outputs of `C` along `g : γ → β` without changing circuit size. -/
def reindexOutput {K α β γ : Type*} (C : ArithmeticCircuit K α β) (g : γ → β) :
    ArithmeticCircuit K α γ where
  size := C.size
  gates := C.gates
  outputs c := C.outputs (g c)

/-- `reindexOutput` preserves circuit size. -/
@[simp, grind =]
theorem reindexOutput_size {K α β γ : Type*} (C : ArithmeticCircuit K α β) (g : γ → β) :
    (C.reindexOutput g).size = C.size := rfl

/-- Evaluating `C.reindexOutput g` at `c` equals evaluating `C` at `g c`. -/
@[simp, grind =]
theorem eval_reindexOutput {K α β γ : Type*} [Field K] (C : ArithmeticCircuit K α β) (g : γ → β)
    (env : α → K) (c : γ) :
    (C.reindexOutput g).eval env c = C.eval env (g c) := by
  rw [eval_def, eval_def]
  exact wireVal_congr_prefix (C₁ := C.reindexOutput g) (C₂ := C)
    le_rfl (fun _ ↦ rfl) (fun _ ↦ rfl) le_rfl (C.outputs (g c))

/-- Sequential composition `C₂ ∘ C₁`, feeding the `β`-outputs of `C₁` into the `β`-inputs of
`C₂` with total gate count `C₁.size + C₂.size`. -/
def comp {K α β γ : Type*} (C₂ : ArithmeticCircuit K β γ) (C₁ : ArithmeticCircuit K α β) :
    ArithmeticCircuit K α γ where
  size := C₁.size + C₂.size
  gates k :=
    if hk : k.val < C₁.size then
      C₁.gates ⟨k.val, hk⟩
    else
      let hle : C₁.size ≤ k.val := Nat.le_of_not_lt hk
      let m : Fin C₂.size := ⟨k.val - C₁.size, Nat.sub_lt_left_of_lt_add hle k.isLt⟩
      ArithmeticGate.castLE (k := C₁.size + m.val) (m := k.val)
        (le_of_eq (Nat.add_sub_cancel' hle))
        ((C₂.gates m).substGate C₁.size
          (fun b ↦ (C₁.outputs b).castLE (Nat.le_add_right C₁.size m.val)))
  outputs g :=
    (C₂.outputs g).substWire C₁.size
      (fun b ↦ (C₁.outputs b).castLE (Nat.le_add_right C₁.size C₂.size))

/-- Size of sequential composition `C₂.comp C₁` is `C₁.size + C₂.size`. -/
@[simp, grind =]
theorem comp_size {K α β γ : Type*} (C₂ : ArithmeticCircuit K β γ)
    (C₁ : ArithmeticCircuit K α β) :
    (C₂.comp C₁).size = C₁.size + C₂.size := rfl

private theorem gateVal_comp_left {K α β γ : Type*} [Field K]
    (C₂ : ArithmeticCircuit K β γ) (C₁ : ArithmeticCircuit K α β)
    (env : α → K) (k : Fin C₁.size) :
    (C₂.comp C₁).gateVal env ⟨k.val, lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩ =
      C₁.gateVal env k := by
  symm
  refine gateVal_congr_prefix (Nat.le_add_right C₁.size C₂.size) ?_ (fun _ ↦ rfl) k
  intro j
  change C₁.gates j =
    if hj : j.val < C₁.size then C₁.gates ⟨j.val, hj⟩ else _
  rw [dite_eq_left j.isLt]

private theorem comp_gate_right_eval {K α β γ : Type*} [Field K]
    (C₂ : ArithmeticCircuit K β γ) (C₁ : ArithmeticCircuit K α β)
    (env : α → K) {n : ℕ} (prev : Fin n → K)
    {m₁ m₂ : Fin C₂.size} (hm : m₁.val = m₂.val)
    (h₁ : C₁.size + m₁.val ≤ n) (h₂ : C₁.size + m₂.val ≤ n) :
    (ArithmeticGate.castLE h₁ ((C₂.gates m₁).substGate C₁.size
        (fun b ↦ (C₁.outputs b).castLE (Nat.le_add_right C₁.size m₁.val)))).evalVal env prev =
      (ArithmeticGate.castLE h₂ ((C₂.gates m₂).substGate C₁.size
        (fun b ↦ (C₁.outputs b).castLE (Nat.le_add_right C₁.size m₂.val)))).evalVal env prev := by
  obtain rfl : m₁ = m₂ := Fin.ext hm
  rfl

private theorem gateVal_comp_right {K α β γ : Type*} [Field K]
    (C₂ : ArithmeticCircuit K β γ) (C₁ : ArithmeticCircuit K α β)
    (env : α → K) (m : Fin C₂.size) :
    (C₂.comp C₁).gateVal env ⟨C₁.size + m.val, Nat.add_lt_add_left m.isLt C₁.size⟩ =
      C₂.gateVal (C₁.eval env) m := by
  induction m using fin_strong_induction with
  | ih m ih =>
    rw [gateVal_eq, gateVal_eq]
    have hnot : ¬ (C₁.size + m.val < C₁.size) := by omega
    have hgate :
        ((C₂.comp C₁).gates ⟨C₁.size + m.val, Nat.add_lt_add_left m.isLt C₁.size⟩).evalVal env
          (fun j : Fin (C₁.size + m.val) ↦
            (C₂.comp C₁).gateVal env ⟨j.val, lt_trans j.isLt
              (Nat.add_lt_add_left m.isLt C₁.size)⟩) =
        (ArithmeticGate.castLE (k := C₁.size + m.val) (m := C₁.size + m.val) le_rfl
          ((C₂.gates m).substGate C₁.size
            (fun b ↦ (C₁.outputs b).castLE (Nat.le_add_right C₁.size m.val)))).evalVal env
          (fun j : Fin (C₁.size + m.val) ↦
            (C₂.comp C₁).gateVal env ⟨j.val, lt_trans j.isLt
              (Nat.add_lt_add_left m.isLt C₁.size)⟩) := by
      change ArithmeticGate.evalVal env _
        (if hk : C₁.size + m.val < C₁.size then _ else _) = _
      rw [dite_eq_right hnot]
      refine comp_gate_right_eval C₂ C₁ env _ ?_ _ _
      exact Nat.add_sub_cancel_left C₁.size m.val
    rw [hgate, ArithmeticGate.evalVal_castLE, ArithmeticGate.evalVal_substGate]
    congr 1
    · ext b
      rw [ArithmeticWire.evalVal_castLE]
      dsimp only [eval, wireVal]
      congr 1
      ext j
      exact gateVal_comp_left C₂ C₁ env j
    · ext j
      exact ih ⟨j.val, lt_trans j.isLt m.isLt⟩ j.isLt

/-- Evaluating `C₂.comp C₁` on `env` equals evaluating `C₂` on the outputs of `C₁`. -/
@[simp, grind =]
theorem eval_comp {K α β γ : Type*} [Field K]
    (C₂ : ArithmeticCircuit K β γ) (C₁ : ArithmeticCircuit K α β)
    (env : α → K) (g : γ) :
    (C₂.comp C₁).eval env g = C₂.eval (C₁.eval env) g := by
  dsimp only [eval, wireVal, comp]
  rw [ArithmeticWire.evalVal_substWire]
  congr 1
  · ext b
    rw [ArithmeticWire.evalVal_castLE]
    dsimp only [eval, wireVal]
    congr 1
    ext j
    exact gateVal_comp_left C₂ C₁ env j
  · ext j
    exact gateVal_comp_right C₂ C₁ env j

/-- Parallel product `C₁.prod C₂` sharing inputs `α` and concatenating gates and outputs
`β₁ ⊕ β₂`, with total gate count `C₁.size + C₂.size`. -/
def prod {K α β₁ β₂ : Type*} (C₁ : ArithmeticCircuit K α β₁) (C₂ : ArithmeticCircuit K α β₂) :
    ArithmeticCircuit K α (β₁ ⊕ β₂) where
  size := C₁.size + C₂.size
  gates k :=
    if hk : k.val < C₁.size then
      C₁.gates ⟨k.val, hk⟩
    else
      let hle : C₁.size ≤ k.val := Nat.le_of_not_lt hk
      let m : Fin C₂.size := ⟨k.val - C₁.size, Nat.sub_lt_left_of_lt_add hle k.isLt⟩
      ArithmeticGate.castLE (k := C₁.size + m.val) (m := k.val)
        (le_of_eq (Nat.add_sub_cancel' hle)) ((C₂.gates m).shiftGates C₁.size)
  outputs
    | .inl b₁ => (C₁.outputs b₁).castLE (Nat.le_add_right C₁.size C₂.size)
    | .inr b₂ => (C₂.outputs b₂).shiftGates C₁.size

/-- Size of parallel product `C₁.prod C₂` is `C₁.size + C₂.size`. -/
@[simp, grind =]
theorem prod_size {K α β₁ β₂ : Type*}
    (C₁ : ArithmeticCircuit K α β₁) (C₂ : ArithmeticCircuit K α β₂) :
    (C₁.prod C₂).size = C₁.size + C₂.size := rfl

private theorem prod_gate_right_eval {K α β₁ β₂ : Type*} [Field K]
    (C₁ : ArithmeticCircuit K α β₁) (C₂ : ArithmeticCircuit K α β₂)
    (env : α → K) {n : ℕ} (prev : Fin n → K)
    {m₁ m₂ : Fin C₂.size} (hm : m₁.val = m₂.val)
    (h₁ : C₁.size + m₁.val ≤ n) (h₂ : C₁.size + m₂.val ≤ n) :
    (ArithmeticGate.castLE h₁ ((C₂.gates m₁).shiftGates C₁.size)).evalVal env prev =
      (ArithmeticGate.castLE h₂ ((C₂.gates m₂).shiftGates C₁.size)).evalVal env prev := by
  obtain rfl : m₁ = m₂ := Fin.ext hm
  rfl

private theorem gateVal_prod_right {K α β₁ β₂ : Type*} [Field K]
    (C₁ : ArithmeticCircuit K α β₁) (C₂ : ArithmeticCircuit K α β₂)
    (env : α → K) (m : Fin C₂.size) :
    (C₁.prod C₂).gateVal env ⟨C₁.size + m.val, Nat.add_lt_add_left m.isLt C₁.size⟩ =
      C₂.gateVal env m := by
  induction m using fin_strong_induction with
  | ih m ih =>
    rw [gateVal_eq, gateVal_eq]
    have hnot : ¬ (C₁.size + m.val < C₁.size) := by omega
    have hgate :
        ((C₁.prod C₂).gates ⟨C₁.size + m.val, Nat.add_lt_add_left m.isLt C₁.size⟩).evalVal env
          (fun j : Fin (C₁.size + m.val) ↦
            (C₁.prod C₂).gateVal env ⟨j.val, lt_trans j.isLt
              (Nat.add_lt_add_left m.isLt C₁.size)⟩) =
        (ArithmeticGate.castLE (k := C₁.size + m.val) (m := C₁.size + m.val) le_rfl
          ((C₂.gates m).shiftGates C₁.size)).evalVal env
          (fun j : Fin (C₁.size + m.val) ↦
            (C₁.prod C₂).gateVal env ⟨j.val, lt_trans j.isLt
              (Nat.add_lt_add_left m.isLt C₁.size)⟩) := by
      change ArithmeticGate.evalVal env _
        (if hk : C₁.size + m.val < C₁.size then _ else _) = _
      rw [dite_eq_right hnot]
      refine prod_gate_right_eval C₁ C₂ env _ ?_ _ _
      exact Nat.add_sub_cancel_left C₁.size m.val
    rw [hgate, ArithmeticGate.evalVal_castLE, ArithmeticGate.evalVal_shiftGates]
    congr 1
    ext j
    exact ih ⟨j.val, lt_trans j.isLt m.isLt⟩ j.isLt

/-- Left output evaluation of parallel product `C₁.prod C₂`. -/
@[simp, grind =]
theorem eval_prod_inl {K α β₁ β₂ : Type*} [Field K]
    (C₁ : ArithmeticCircuit K α β₁) (C₂ : ArithmeticCircuit K α β₂)
    (env : α → K) (b₁ : β₁) :
    (C₁.prod C₂).eval env (.inl b₁) = C₁.eval env b₁ := by
  dsimp only [eval, prod]
  rw [wireVal_castLE]
  symm
  refine wireVal_congr_prefix (Nat.le_add_right C₁.size C₂.size) ?_ (fun _ ↦ rfl) le_rfl _
  intro j
  change C₁.gates j =
    if hj : j.val < C₁.size then C₁.gates ⟨j.val, hj⟩ else _
  rw [dite_eq_left j.isLt]

/-- Right output evaluation of parallel product `C₁.prod C₂`. -/
@[simp, grind =]
theorem eval_prod_inr {K α β₁ β₂ : Type*} [Field K]
    (C₁ : ArithmeticCircuit K α β₁) (C₂ : ArithmeticCircuit K α β₂)
    (env : α → K) (b₂ : β₂) :
    (C₁.prod C₂).eval env (.inr b₂) = C₂.eval env b₂ := by
  dsimp only [eval, wireVal, prod]
  rw [ArithmeticWire.evalVal_shiftGates]
  congr 1
  ext j
  exact gateVal_prod_right C₁ C₂ env j

/-- `m`-fold parallel product of a family of circuits `C : Fin m → ArithmeticCircuit K α β`
sharing inputs `α`, with outputs indexed by `Fin m × β`. -/
def finPi {K α β : Type*} :
    (m : ℕ) → (Fin m → ArithmeticCircuit K α β) → ArithmeticCircuit K α (Fin m × β)
  | 0, _ =>
    { size := 0
      gates := fun k ↦ Fin.elim0 k
      outputs := fun p ↦ Fin.elim0 p.1 }
  | m + 1, C =>
    ((finPi m (fun i ↦ C i.castSucc)).prod (C (Fin.last m))).reindexOutput
      (fun ⟨i, b⟩ ↦ Fin.lastCases (.inr b) (fun j ↦ .inl (j, b)) i)

/-- Total gate count of `finPi m C` equals `∑ i : Fin m, (C i).size`. -/
theorem finPi_size {K α β : Type*} (m : ℕ) (C : Fin m → ArithmeticCircuit K α β) :
    (finPi m C).size = ∑ i : Fin m, (C i).size := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (finPi m (fun i ↦ C i.castSucc)).size + (C (Fin.last m)).size = _
    rw [ih, Fin.sum_univ_castSucc]

/-- Total gate count of `m` identical copies of `C₀` is `m * C₀.size`. -/
@[simp]
theorem finPi_size_const {K α β : Type*} (m : ℕ) (C₀ : ArithmeticCircuit K α β) :
    (finPi m (fun _ ↦ C₀)).size = m * C₀.size := by
  rw [finPi_size]
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]

/-- Evaluation of `finPi m C` at output index `(i, b) : Fin m × β` equals `(C i).eval env b`. -/
@[simp, grind =]
theorem eval_finPi {K α β : Type*} [Field K] (m : ℕ)
    (C : Fin m → ArithmeticCircuit K α β) (env : α → K) (i : Fin m) (b : β) :
    (finPi m C).eval env (i, b) = (C i).eval env b := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    dsimp only [finPi]
    rw [eval_reindexOutput]
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j
      simp [ih (fun k ↦ C k.castSucc) j]

end ArithmeticCircuit

/-! ### Unconditional Complex-to-Real Compilation -/

namespace ArithmeticWire

/-- Compiles the real part of a complex wire `w : ArithmeticWire ℂ α k` into a real wire at
level `11 * k`. -/
def toRealRe {α : Type*} {k : ℕ} : ArithmeticWire ℂ α k → ArithmeticWire ℝ α (11 * k)
  | .const c => .const c.re
  | .input x => .input x
  | .gate j => .gate ⟨11 * j.val + 9, by omega⟩

/-- Compiles the imaginary part of a complex wire `w : ArithmeticWire ℂ α k` into a real wire at
level `11 * k`. -/
def toRealIm {α : Type*} {k : ℕ} : ArithmeticWire ℂ α k → ArithmeticWire ℝ α (11 * k)
  | .const c => .const c.im
  | .input _ => .const 0
  | .gate j => .gate ⟨11 * j.val + 10, by omega⟩

/-- `toRealRe` on a constant wire. -/
@[simp, grind =]
theorem toRealRe_const {α : Type*} {k : ℕ} (c : ℂ) :
    (ArithmeticWire.const c : ArithmeticWire ℂ α k).toRealRe = .const c.re := rfl

/-- `toRealRe` on an input wire. -/
@[simp, grind =]
theorem toRealRe_input {α : Type*} {k : ℕ} (x : α) :
    (ArithmeticWire.input x : ArithmeticWire ℂ α k).toRealRe = .input x := rfl

/-- `toRealRe` on a gate wire. -/
@[simp, grind =]
theorem toRealRe_gate {α : Type*} {k : ℕ} (j : Fin k) :
    (ArithmeticWire.gate j : ArithmeticWire ℂ α k).toRealRe =
      .gate ⟨11 * j.val + 9, by omega⟩ := rfl

/-- `toRealIm` on a constant wire. -/
@[simp, grind =]
theorem toRealIm_const {α : Type*} {k : ℕ} (c : ℂ) :
    (ArithmeticWire.const c : ArithmeticWire ℂ α k).toRealIm = .const c.im := rfl

/-- `toRealIm` on an input wire. -/
@[simp, grind =]
theorem toRealIm_input {α : Type*} {k : ℕ} (x : α) :
    (ArithmeticWire.input x : ArithmeticWire ℂ α k).toRealIm = .const 0 := rfl

/-- `toRealIm` on a gate wire. -/
@[simp, grind =]
theorem toRealIm_gate {α : Type*} {k : ℕ} (j : Fin k) :
    (ArithmeticWire.gate j : ArithmeticWire ℂ α k).toRealIm =
      .gate ⟨11 * j.val + 10, by omega⟩ := rfl

end ArithmeticWire

/-- Constructs the `r`-th real gate (`r < 11`) in the 11-gate real block implementing a complex
arithmetic gate `g : ArithmeticGate ℂ α k`. -/
def toRealBlockGate {α : Type*} {k : ℕ} (g : ArithmeticGate ℂ α k) (r : ℕ) :
    ArithmeticGate ℝ α (11 * k + r) :=
  match r with
  | 0 => match g.op with
    | .mul | .div =>
      ⟨.mul, g.lhs.toRealRe.castLE (Nat.le_add_right _ 0),
        g.rhs.toRealRe.castLE (Nat.le_add_right _ 0)⟩
    | _ => ⟨.add, .const 0, .const 0⟩
  | 1 => match g.op with
    | .mul | .div =>
      ⟨.mul, g.lhs.toRealIm.castLE (Nat.le_add_right _ 1),
        g.rhs.toRealIm.castLE (Nat.le_add_right _ 1)⟩
    | _ => ⟨.add, .const 0, .const 0⟩
  | 2 => match g.op with
    | .mul =>
      ⟨.mul, g.lhs.toRealRe.castLE (Nat.le_add_right _ 2),
        g.rhs.toRealIm.castLE (Nat.le_add_right _ 2)⟩
    | .div =>
      ⟨.add, .gate ⟨11 * k + 0, Nat.add_lt_add_left (by decide) _⟩,
        .gate ⟨11 * k + 1, Nat.add_lt_add_left (by decide) _⟩⟩
    | _ => ⟨.add, .const 0, .const 0⟩
  | 3 => match g.op with
    | .mul | .div =>
      ⟨.mul, g.lhs.toRealIm.castLE (Nat.le_add_right _ 3),
        g.rhs.toRealRe.castLE (Nat.le_add_right _ 3)⟩
    | _ => ⟨.add, .const 0, .const 0⟩
  | 4 => match g.op with
    | .div =>
      ⟨.mul, g.lhs.toRealRe.castLE (Nat.le_add_right _ 4),
        g.rhs.toRealIm.castLE (Nat.le_add_right _ 4)⟩
    | _ => ⟨.add, .const 0, .const 0⟩
  | 5 => match g.op with
    | .div =>
      ⟨.sub, .gate ⟨11 * k + 3, Nat.add_lt_add_left (by decide) _⟩,
        .gate ⟨11 * k + 4, Nat.add_lt_add_left (by decide) _⟩⟩
    | _ => ⟨.add, .const 0, .const 0⟩
  | 6 => match g.op with
    | .div =>
      ⟨.mul, g.rhs.toRealRe.castLE (Nat.le_add_right _ 6),
        g.rhs.toRealRe.castLE (Nat.le_add_right _ 6)⟩
    | _ => ⟨.add, .const 0, .const 0⟩
  | 7 => match g.op with
    | .div =>
      ⟨.mul, g.rhs.toRealIm.castLE (Nat.le_add_right _ 7),
        g.rhs.toRealIm.castLE (Nat.le_add_right _ 7)⟩
    | _ => ⟨.add, .const 0, .const 0⟩
  | 8 => match g.op with
    | .div =>
      ⟨.add, .gate ⟨11 * k + 6, Nat.add_lt_add_left (by decide) _⟩,
        .gate ⟨11 * k + 7, Nat.add_lt_add_left (by decide) _⟩⟩
    | _ => ⟨.add, .const 0, .const 0⟩
  | 9 => match g.op with
    | .add =>
      ⟨.add, g.lhs.toRealRe.castLE (Nat.le_add_right _ 9),
        g.rhs.toRealRe.castLE (Nat.le_add_right _ 9)⟩
    | .sub =>
      ⟨.sub, g.lhs.toRealRe.castLE (Nat.le_add_right _ 9),
        g.rhs.toRealRe.castLE (Nat.le_add_right _ 9)⟩
    | .mul =>
      ⟨.sub, .gate ⟨11 * k + 0, Nat.add_lt_add_left (by decide) _⟩,
        .gate ⟨11 * k + 1, Nat.add_lt_add_left (by decide) _⟩⟩
    | .div =>
      ⟨.div, .gate ⟨11 * k + 2, Nat.add_lt_add_left (by decide) _⟩,
        .gate ⟨11 * k + 8, Nat.add_lt_add_left (by decide) _⟩⟩
  | 10 => match g.op with
    | .add =>
      ⟨.add, g.lhs.toRealIm.castLE (Nat.le_add_right _ 10),
        g.rhs.toRealIm.castLE (Nat.le_add_right _ 10)⟩
    | .sub =>
      ⟨.sub, g.lhs.toRealIm.castLE (Nat.le_add_right _ 10),
        g.rhs.toRealIm.castLE (Nat.le_add_right _ 10)⟩
    | .mul =>
      ⟨.add, .gate ⟨11 * k + 2, Nat.add_lt_add_left (by decide) _⟩,
        .gate ⟨11 * k + 3, Nat.add_lt_add_left (by decide) _⟩⟩
    | .div =>
      ⟨.div, .gate ⟨11 * k + 5, Nat.add_lt_add_left (by decide) _⟩,
        .gate ⟨11 * k + 8, Nat.add_lt_add_left (by decide) _⟩⟩
  | _ => ⟨.add, .const 0, .const 0⟩

namespace ArithmeticCircuit

/-- Unconditionally compiles a complex arithmetic circuit `C : ArithmeticCircuit ℂ α β` into a
real arithmetic circuit `ArithmeticCircuit ℝ α β` by expanding each complex gate into an
11-gate real arithmetic block whose final two gates compute the real and imaginary parts. -/
def toReal {α β : Type*} (C : ArithmeticCircuit ℂ α β) : ArithmeticCircuit ℝ α β where
  size := 11 * C.size
  gates n :=
    let k : Fin C.size := ⟨n.val / 11, Nat.div_lt_of_lt_mul n.isLt⟩
    let r : ℕ := n.val % 11
    ArithmeticGate.castLE (k := 11 * k.val + r) (m := n.val)
      (le_of_eq (Nat.div_add_mod n.val 11)) (toRealBlockGate (C.gates k) r)
  outputs b := (C.outputs b).toRealRe

/-- Unfolding equation for `ArithmeticCircuit.toReal`. -/
theorem toReal_def {α β : Type*} (C : ArithmeticCircuit ℂ α β) :
    C.toReal =
      { size := 11 * C.size
        gates := fun n ↦
          let k : Fin C.size := ⟨n.val / 11, Nat.div_lt_of_lt_mul n.isLt⟩
          let r : ℕ := n.val % 11
          ArithmeticGate.castLE (k := 11 * k.val + r) (m := n.val)
            (le_of_eq (Nat.div_add_mod n.val 11)) (toRealBlockGate (C.gates k) r)
        outputs := fun b ↦ (C.outputs b).toRealRe } :=
  rfl

/-- Compiling a complex circuit multiplies its gate count by `11`. -/
@[simp, grind =]
theorem toReal_size {α β : Type*} (C : ArithmeticCircuit ℂ α β) :
    (C.toReal).size = 11 * C.size := rfl

private theorem lt_toReal_size {α β : Type*} (C : ArithmeticCircuit ℂ α β) {m : ℕ}
    (hm : m < 11 * C.size) : m < (C.toReal).size := hm

private theorem toRealBlockGate_eval_congr {α β : Type*} (C : ArithmeticCircuit ℂ α β)
    (env : α → ℝ) {k₁ k₂ : Fin C.size} (hk : k₁ = k₂) {r₁ r₂ : ℕ} (hr : r₁ = r₂)
    (h₁ : 11 * k₁.val + r₁ ≤ (C.toReal).size) (h₂ : 11 * k₂.val + r₂ ≤ (C.toReal).size) :
    (toRealBlockGate (C.gates k₁) r₁).op.eval
        ((C.toReal).wireVal env h₁ (toRealBlockGate (C.gates k₁) r₁).lhs)
        ((C.toReal).wireVal env h₁ (toRealBlockGate (C.gates k₁) r₁).rhs) =
      (toRealBlockGate (C.gates k₂) r₂).op.eval
        ((C.toReal).wireVal env h₂ (toRealBlockGate (C.gates k₂) r₂).lhs)
        ((C.toReal).wireVal env h₂ (toRealBlockGate (C.gates k₂) r₂).rhs) := by
  subst hk hr
  rfl

private theorem toReal_gateVal_block_eq {α β : Type*} (C : ArithmeticCircuit ℂ α β)
    (env : α → ℝ) (k : Fin C.size) (r : ℕ) (hr : r < 11)
    (h : 11 * k.val + r < (C.toReal).size) :
    (C.toReal).gateVal env ⟨11 * k.val + r, h⟩ =
      (toRealBlockGate (C.gates k) r).op.eval
        ((C.toReal).wireVal env (le_of_lt h) (toRealBlockGate (C.gates k) r).lhs)
        ((C.toReal).wireVal env (le_of_lt h) (toRealBlockGate (C.gates k) r).rhs) := by
  rw [gateVal_eq_wireVal]
  have hlt : 11 * k.val + r < 11 * C.size := h
  have hdiv : (11 * k.val + r) / 11 = k.val := by omega
  have hmod : (11 * k.val + r) % 11 = r := by omega
  change (ArithmeticGate.castLE _
    (toRealBlockGate (C.gates ⟨(11 * k.val + r) / 11, _⟩) ((11 * k.val + r) % 11))).op.eval
    ((C.toReal).wireVal env (le_of_lt h)
      (ArithmeticGate.castLE _
        (toRealBlockGate (C.gates ⟨(11 * k.val + r) / 11, _⟩)
          ((11 * k.val + r) % 11))).lhs)
    ((C.toReal).wireVal env (le_of_lt h)
      (ArithmeticGate.castLE _
        (toRealBlockGate (C.gates ⟨(11 * k.val + r) / 11, _⟩)
          ((11 * k.val + r) % 11))).rhs) = _
  simp only [ArithmeticGate.castLE_op, ArithmeticGate.castLE_lhs, ArithmeticGate.castLE_rhs,
    wireVal_castLE]
  exact toRealBlockGate_eval_congr C env (Fin.ext hdiv) hmod _ _

private theorem toReal_wireVal_pair {α β : Type*} (C : ArithmeticCircuit ℂ α β)
    (env : α → ℝ) {k : ℕ} (hk : k ≤ C.size)
    (ih : ∀ j : Fin k,
      (C.toReal).gateVal env ⟨11 * j.val + 9, lt_toReal_size C (by omega)⟩ =
        (C.gateVal (fun a ↦ (env a : ℂ)) ⟨j.val, lt_of_lt_of_le j.isLt hk⟩).re ∧
      (C.toReal).gateVal env ⟨11 * j.val + 10, lt_toReal_size C (by omega)⟩ =
        (C.gateVal (fun a ↦ (env a : ℂ)) ⟨j.val, lt_of_lt_of_le j.isLt hk⟩).im)
    (w : ArithmeticWire ℂ α k) :
    (C.toReal).wireVal env (by dsimp [toReal]; exact Nat.mul_le_mul_left 11 hk) w.toRealRe =
      (C.wireVal (fun a ↦ (env a : ℂ)) hk w).re ∧
    (C.toReal).wireVal env (by dsimp [toReal]; exact Nat.mul_le_mul_left 11 hk) w.toRealIm =
      (C.wireVal (fun a ↦ (env a : ℂ)) hk w).im := by
  cases w with
  | const c => simp
  | input x => simp
  | gate j =>
    simp only [ArithmeticWire.toRealRe_gate, ArithmeticWire.toRealIm_gate, wireVal_gate]
    exact ih j

private theorem toReal_gateVal_pair {α β : Type*} (C : ArithmeticCircuit ℂ α β)
    (env : α → ℝ) (k : Fin C.size) :
    (C.toReal).gateVal env ⟨11 * k.val + 9, lt_toReal_size C (by omega)⟩ =
      (C.gateVal (fun a ↦ (env a : ℂ)) k).re ∧
    (C.toReal).gateVal env ⟨11 * k.val + 10, lt_toReal_size C (by omega)⟩ =
      (C.gateVal (fun a ↦ (env a : ℂ)) k).im := by
  induction k using fin_strong_induction with
  | ih k ih =>
    let cenv : α → ℂ := fun a ↦ (env a : ℂ)
    have ih' : ∀ j : Fin k.val,
        (C.toReal).gateVal env ⟨11 * j.val + 9, lt_toReal_size C (by omega)⟩ =
          (C.gateVal cenv ⟨j.val, lt_trans j.isLt k.isLt⟩).re ∧
        (C.toReal).gateVal env ⟨11 * j.val + 10, lt_toReal_size C (by omega)⟩ =
          (C.gateVal cenv ⟨j.val, lt_trans j.isLt k.isLt⟩).im :=
      fun j ↦ ih ⟨j.val, lt_trans j.isLt k.isLt⟩ j.isLt
    obtain ⟨hlRe, hlIm⟩ := toReal_wireVal_pair C env (le_of_lt k.isLt) ih' (C.gates k).lhs
    obtain ⟨hrRe, hrIm⟩ := toReal_wireVal_pair C env (le_of_lt k.isLt) ih' (C.gates k).rhs
    set u := C.wireVal cenv (le_of_lt k.isLt) (C.gates k).lhs
    set v := C.wireVal cenv (le_of_lt k.isLt) (C.gates k).rhs
    have huRe : ∀ (r : ℕ) (hle : 11 * k.val + r ≤ (C.toReal).size),
        (C.toReal).wireVal env hle
          ((C.gates k).lhs.toRealRe.castLE (Nat.le_add_right _ r)) = u.re :=
      fun r hle ↦ by rw [wireVal_castLE]; exact hlRe
    have huIm : ∀ (r : ℕ) (hle : 11 * k.val + r ≤ (C.toReal).size),
        (C.toReal).wireVal env hle
          ((C.gates k).lhs.toRealIm.castLE (Nat.le_add_right _ r)) = u.im :=
      fun r hle ↦ by rw [wireVal_castLE]; exact hlIm
    have hvRe : ∀ (r : ℕ) (hle : 11 * k.val + r ≤ (C.toReal).size),
        (C.toReal).wireVal env hle
          ((C.gates k).rhs.toRealRe.castLE (Nat.le_add_right _ r)) = v.re :=
      fun r hle ↦ by rw [wireVal_castLE]; exact hrRe
    have hvIm : ∀ (r : ℕ) (hle : 11 * k.val + r ≤ (C.toReal).size),
        (C.toReal).wireVal env hle
          ((C.gates k).rhs.toRealIm.castLE (Nat.le_add_right _ r)) = v.im :=
      fun r hle ↦ by rw [wireVal_castLE]; exact hrIm
    have hrhs : C.gateVal cenv k = (C.gates k).op.eval u v :=
      gateVal_eq_wireVal C cenv k
    change _ = (C.gateVal cenv k).re ∧ _ = (C.gateVal cenv k).im
    rw [hrhs]
    cases hop : (C.gates k).op
    · rw [toReal_gateVal_block_eq C env k 9 (by decide),
        toReal_gateVal_block_eq C env k 10 (by decide)]
      simp only [toRealBlockGate, hop, ArithmeticOp.eval_add,
        huRe, huIm, hvRe, hvIm, Complex.add_re, Complex.add_im]
      exact ⟨trivial, trivial⟩
    · rw [toReal_gateVal_block_eq C env k 9 (by decide),
        toReal_gateVal_block_eq C env k 10 (by decide)]
      simp only [toRealBlockGate, hop, ArithmeticOp.eval_sub,
        huRe, huIm, hvRe, hvIm, Complex.sub_re, Complex.sub_im]
      exact ⟨trivial, trivial⟩
    · rw [toReal_gateVal_block_eq C env k 9 (by decide),
        toReal_gateVal_block_eq C env k 10 (by decide)]
      simp only [toRealBlockGate, hop, ArithmeticOp.eval_sub, ArithmeticOp.eval_add, wireVal_gate]
      rw [toReal_gateVal_block_eq C env k 0 (by decide),
        toReal_gateVal_block_eq C env k 1 (by decide),
        toReal_gateVal_block_eq C env k 2 (by decide),
        toReal_gateVal_block_eq C env k 3 (by decide)]
      simp only [toRealBlockGate, hop, ArithmeticOp.eval_mul,
        huRe, huIm, hvRe, hvIm, Complex.mul_re, Complex.mul_im]
      exact ⟨trivial, trivial⟩
    · rw [toReal_gateVal_block_eq C env k 9 (by decide),
        toReal_gateVal_block_eq C env k 10 (by decide)]
      simp only [toRealBlockGate, hop, ArithmeticOp.eval_div, wireVal_gate]
      rw [toReal_gateVal_block_eq C env k 2 (by decide),
        toReal_gateVal_block_eq C env k 5 (by decide),
        toReal_gateVal_block_eq C env k 8 (by decide)]
      simp only [toRealBlockGate, hop, ArithmeticOp.eval_add, ArithmeticOp.eval_sub, wireVal_gate]
      rw [toReal_gateVal_block_eq C env k 0 (by decide),
        toReal_gateVal_block_eq C env k 1 (by decide),
        toReal_gateVal_block_eq C env k 3 (by decide),
        toReal_gateVal_block_eq C env k 4 (by decide),
        toReal_gateVal_block_eq C env k 6 (by decide),
        toReal_gateVal_block_eq C env k 7 (by decide)]
      simp only [toRealBlockGate, hop, ArithmeticOp.eval_mul, huRe, huIm, hvRe, hvIm,
        Complex.div_re, Complex.div_im, Complex.normSq_apply, add_div, sub_div]
      exact ⟨trivial, trivial⟩

/-- Unconditional complex-to-real compilation correctness: for every complex circuit `C`,
every real input assignment `env : α → ℝ`, and every output `b : β`, evaluating `C.toReal` on
`env` produces the real part of `C.eval (fun a ↦ (env a : ℂ)) b`. -/
@[simp, grind =]
theorem eval_toReal {α β : Type*} (C : ArithmeticCircuit ℂ α β) (env : α → ℝ) (b : β) :
    (C.toReal).eval env b = (C.eval (fun a ↦ (env a : ℂ)) b).re := by
  rw [eval_def, eval_def]
  exact (toReal_wireVal_pair C env le_rfl (fun j ↦ toReal_gateVal_pair C env j)
    (C.outputs b)).1

/-- When a complex circuit `C` evaluates on real inputs `env` to a real value `(y : ℂ)`, its
compiled real circuit `C.toReal` evaluates to `y`. -/
theorem eval_toReal_of_eq_ofReal {α β : Type*} (C : ArithmeticCircuit ℂ α β)
    (env : α → ℝ) (b : β) {y : ℝ}
    (hy : C.eval (fun a ↦ (env a : ℂ)) b = (y : ℂ)) :
    (C.toReal).eval env b = y := by
  rw [eval_toReal, hy, Complex.ofReal_re]

end ArithmeticCircuit

/-! ### Concrete Witnesses -/

/-- Four-gate real arithmetic circuit evaluating the quadratic polynomial
`a * x ^ 2 + b * x + c` via Horner's rule `(a * x + b) * x + c` on inputs `![a, b, c, x]`. -/
def quadraticPolyCircuit : ArithmeticCircuit ℝ (Fin 4) Unit where
  size := 4
  gates k :=
    if h0 : k.val = 0 then ⟨.mul, .input 0, .input 3⟩
    else if h1 : k.val = 1 then ⟨.add, .gate ⟨0, by omega⟩, .input 1⟩
    else if h2 : k.val = 2 then ⟨.mul, .gate ⟨1, by omega⟩, .input 3⟩
    else ⟨.add, .gate ⟨2, by omega⟩, .input 2⟩
  outputs _ := .gate ⟨3, by decide⟩

/-- Size of `quadraticPolyCircuit` is `4`. -/
@[simp, grind =]
theorem quadraticPolyCircuit_size : quadraticPolyCircuit.size = 4 := rfl

/-- Evaluation of `quadraticPolyCircuit` on an arbitrary `env : Fin 4 → ℝ`. -/
theorem quadraticPolyCircuit_eval (env : Fin 4 → ℝ) :
    quadraticPolyCircuit.eval env () = env 0 * env 3 ^ 2 + env 1 * env 3 + env 2 := by
  rw [ArithmeticCircuit.eval_def]
  change quadraticPolyCircuit.wireVal env le_rfl (.gate ⟨3, by decide⟩) = _
  rw [ArithmeticCircuit.wireVal_gate]
  have g0 : quadraticPolyCircuit.gateVal env ⟨0, by decide⟩ = env 0 * env 3 := by
    rw [ArithmeticCircuit.gateVal_eq_wireVal]
    rfl
  have g1 : quadraticPolyCircuit.gateVal env ⟨1, by decide⟩ = env 0 * env 3 + env 1 := by
    rw [ArithmeticCircuit.gateVal_eq_wireVal]
    change quadraticPolyCircuit.gateVal env ⟨0, by decide⟩ + env 1 = _
    rw [g0]
  have g2 : quadraticPolyCircuit.gateVal env ⟨2, by decide⟩ =
      (env 0 * env 3 + env 1) * env 3 := by
    rw [ArithmeticCircuit.gateVal_eq_wireVal]
    change quadraticPolyCircuit.gateVal env ⟨1, by decide⟩ * env 3 = _
    rw [g1]
  have g3 : quadraticPolyCircuit.gateVal env ⟨3, by decide⟩ =
      (env 0 * env 3 + env 1) * env 3 + env 2 := by
    rw [ArithmeticCircuit.gateVal_eq_wireVal]
    change quadraticPolyCircuit.gateVal env ⟨2, by decide⟩ + env 2 = _
    rw [g2]
  rw [g3]
  ring

/-- Evaluation of `quadraticPolyCircuit` on explicit parameters `![a, b, c, x]`. -/
theorem quadraticPolyCircuit_eval_vec (a b c x : ℝ) :
    quadraticPolyCircuit.eval ![a, b, c, x] () = a * x ^ 2 + b * x + c := by
  simpa using quadraticPolyCircuit_eval ![a, b, c, x]

/-- Three-gate complex arithmetic circuit computing `1 / (x + I * y)` on inputs `![x, y]`. -/
def complexReciprocalCircuit : ArithmeticCircuit ℂ (Fin 2) Unit where
  size := 3
  gates k :=
    if h0 : k.val = 0 then ⟨.mul, .const Complex.I, .input 1⟩
    else if h1 : k.val = 1 then ⟨.add, .input 0, .gate ⟨0, by omega⟩⟩
    else ⟨.div, .const 1, .gate ⟨1, by omega⟩⟩
  outputs _ := .gate ⟨2, by decide⟩

/-- Size of `complexReciprocalCircuit` is `3`. -/
@[simp, grind =]
theorem complexReciprocalCircuit_size : complexReciprocalCircuit.size = 3 := rfl

/-- Evaluation of `complexReciprocalCircuit` on real inputs `(x, y)`. -/
theorem complexReciprocalCircuit_eval (x y : ℝ) :
    complexReciprocalCircuit.eval (fun i : Fin 2 ↦ ((![x, y] i : ℝ) : ℂ)) () =
      1 / ((x : ℂ) + Complex.I * (y : ℂ)) := by
  rw [ArithmeticCircuit.eval_def]
  change complexReciprocalCircuit.wireVal (fun i : Fin 2 ↦ ((![x, y] i : ℝ) : ℂ)) le_rfl
    (.gate ⟨2, by decide⟩) = _
  rw [ArithmeticCircuit.wireVal_gate]
  have g0 : complexReciprocalCircuit.gateVal (fun i : Fin 2 ↦ ((![x, y] i : ℝ) : ℂ))
      ⟨0, by decide⟩ = Complex.I * (y : ℂ) := by
    rw [ArithmeticCircuit.gateVal_eq_wireVal]
    rfl
  have g1 : complexReciprocalCircuit.gateVal (fun i : Fin 2 ↦ ((![x, y] i : ℝ) : ℂ))
      ⟨1, by decide⟩ = (x : ℂ) + Complex.I * (y : ℂ) := by
    rw [ArithmeticCircuit.gateVal_eq_wireVal]
    change (x : ℂ) + complexReciprocalCircuit.gateVal _ ⟨0, by decide⟩ = _
    rw [g0]
  rw [ArithmeticCircuit.gateVal_eq_wireVal]
  change (1 : ℂ) / complexReciprocalCircuit.gateVal _ ⟨1, by decide⟩ = _
  rw [g1]

/-- Concrete witness for complex division under `ArithmeticCircuit.toReal`: compiling
`complexReciprocalCircuit` produces a 33-gate real circuit evaluating unconditionally to
`x / Complex.normSq (x + Complex.I * y)`, and to `3 / 25` at `(x, y) = (3, 4)`. -/
theorem complexNormSqViaDivWitness :
    ∃ C : ArithmeticCircuit ℂ (Fin 2) Unit,
      C.size = 3 ∧ (C.toReal).size = 33 ∧
        (∀ x y : ℝ,
          (C.toReal).eval ![x, y] () = x / Complex.normSq ((x : ℂ) + Complex.I * (y : ℂ))) ∧
        (C.toReal).eval ![3, 4] () = (3 / 25 : ℝ) := by
  refine ⟨complexReciprocalCircuit, rfl, rfl, ?_, ?_⟩
  · intro x y
    rw [ArithmeticCircuit.eval_toReal, complexReciprocalCircuit_eval, one_div,
      Complex.inv_re, Complex.normSq_apply]
    simp
  · rw [ArithmeticCircuit.eval_toReal, complexReciprocalCircuit_eval, one_div,
      Complex.inv_re, Complex.normSq_apply]
    norm_num

end NumericalAnalysis
