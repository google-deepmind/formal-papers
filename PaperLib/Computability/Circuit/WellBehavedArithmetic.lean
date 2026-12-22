/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.ExtendedGCD

import Mathlib.Basic.Finite.Sum
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Well-Behaved Linear Arithmetic Circuits and Polynomial-Time Rational Evaluation

This module formalizes linear/comparison arithmetic circuits over `{+, -, ×, max, min, >}` with
scalar constants and proves that circuits of logarithmic multiplication depth can be evaluated in
deterministic polynomial time on finite-alphabet multi-stack Turing machines (`Turing.FinTM2`),
under standard Lean axioms:

1. **Syntax and semantics**: `LinearArithOp` and `linearArithSignature` equip straight-line
   arithmetic circuits with `{add, sub, mul, max, min, gt}` and constants `const c`. Rational and
   real evaluation agree on rational inputs (`eval_realInterpretation_ratCast`).
2. **Multiplication depth and bit-length control**: Charging cost `1` to `mul` and `0` to all other
   gates defines `mulDepth c = c.depthWith mulCost`. Along any `t`-gate computation of
   multiplication depth `≤ cap`, every intermediate wire has denominator `D ^ (2 ^ d)` and numerator
   bounded by `(2 ^ t * M₀ * D) ^ (2 ^ d)`.
3. **Polynomial-time evaluation**: For fixed `c₀ : ℕ`, `evalWellBehavedOutputs` is computable in
   polynomial time (`Computability.ComputableInPolyTime`) and agrees with exact evaluation on every
   `c₀`-well-behaved circuit.

## Main definitions

* `PaperLib.WellBehavedArithmetic.LinearArithBinOp`, `LinearArithOp`, `linearArithSignature`,
  `linearArithInterpretation`, `ratInterpretation`, `realInterpretation`: syntax and semantics.
* `PaperLib.WellBehavedArithmetic.mulDepth`, `IsWellBehaved`, `encLinearArithCircuit`,
  `evalWellBehavedCode`, `evalWellBehavedOutputs`: multiplication depth, encoding, and evaluators.

## Main results

* `PaperLib.WellBehavedArithmetic.eval_realInterpretation_ratCast`: `ℚ`–`ℝ` evaluation agreement.
* `PaperLib.WellBehavedArithmetic.evalWellBehavedOutputs_eq_of_isWellBehaved`: runtime exactness.
* `PaperLib.WellBehavedArithmetic.computableInPolyTime_evalWellBehavedCode`,
  `computableInPolyTime_evalWellBehavedOutputs`, `computableInPolyTime_evalWellBehavedCircuit`:
  polynomial-time evaluation certificates.

## References

* E. Allender, P. Bürgisser, J. Kjeldgaard-Pedersen, and P. B. Miltersen (2009), *On the Complexity
  of Numerical Analysis*, SIAM J. Comput. 38(5), 1987–2006, `doi:10.1137/070697926`.
* K. Etessami and M. Yannakakis (2010), *On the Complexity of Nash Equilibria and Other Fixed
  Points*, SIAM J. Comput. 39(6), 2531–2597, `doi:10.1137/080720826`.
* J. Fearnley, P. W. Goldberg, A. Hollender, and R. Savani (2024), *The Complexity of Gradient
  Descent: CLS = PPAD ∩ PLS*, J. ACM 70(1), Article 7, `doi:10.1145/3568163`.
-/

public section
namespace PaperLib.WellBehavedArithmetic
open _root_.Computability PaperLib.Computability
universe u v

/-! ### 1. Algebraic Circuit Carriers, Syntax, and Ordered-Ring Semantics -/
/-- An algebraic circuit signature specifying gate operations and their arities. -/
structure Signature : Type (u + 1) where
  /-- Type of gate operations. -/
  Op : Type u
  /-- Arity (number of input wires) of each gate operation. -/
  Arity : Op → ℕ
/-- An interpretation of a circuit signature `σ` over a carrier type `α`. -/
abbrev Interpretation (σ : Signature.{u}) (α : Type v) : Type (max u v) :=
  (op : σ.Op) → (Fin (σ.Arity op) → α) → α
/-- A stage-`g` wire in an `n`-input straight-line circuit: either an input `Fin n` or an earlier
gate `Fin g`. -/
inductive Wire (n g : ℕ) : Type
  | input (i : Fin n)
  | gate (k : Fin g)
  deriving DecidableEq
/-- Convert a wire to its flat index in `0 .. n + g - 1`. -/
@[expose] def Wire.toNat {n g : ℕ} : Wire n g → ℕ
  | .input i => i.val
  | .gate k => n + k.val
/-- A single stage-`g` gate line in an `n`-input straight-line circuit over signature `σ`. -/
structure Line (σ : Signature.{u}) (n g : ℕ) : Type u where
  /-- Operation performed at this gate. -/
  op : σ.Op
  /-- Input wires to this gate. -/
  wires : Fin (σ.Arity op) → Wire n g
/-- A typed `n`-input, `m`-output straight-line circuit over signature `σ`. -/
structure Circuit (σ : Signature.{u}) (n m : ℕ) : Type u where
  /-- Number of internal gates. -/
  size : ℕ
  /-- Stage-indexed gate lines (each gate references only inputs and earlier gates). -/
  lines : ∀ k : Fin size, Line σ n k.val
  /-- Designated output wires. -/
  outputs : Fin m → Wire n size
/-- Evaluate a stage-`k` wire given input values `x` and a recursion table `rec` for gates `< k`. -/
@[expose] def Circuit.evalWire {σ : Signature.{u}} {α : Type v} {n m : ℕ}
    (_c : Circuit σ n m) (x : Fin n → α) (k : ℕ) (rec : ∀ j : ℕ, j < k → α) : Wire n k → α
  | .input i => x i
  | .gate j => rec j.val j.isLt
/-- Value of internal gate `k < c.size` under interpretation `interp` and input vector `x`. -/
@[expose] def Circuit.gateValAux {σ : Signature.{u}} {α : Type v} {n m : ℕ}
    (c : Circuit σ n m) (interp : Interpretation σ α) (x : Fin n → α)
    (k : ℕ) (hk : k < c.size) : α :=
  let line := c.lines ⟨k, hk⟩
  interp line.op fun s ↦
    c.evalWire x k (fun j hj ↦ c.gateValAux interp x j (lt_trans hj hk)) (line.wires s)
termination_by k
/-- Value of any stage-`k` wire (`k ≤ c.size`) under interpretation `interp` and inputs `x`. -/
@[expose] def Circuit.trace {σ : Signature.{u}} {α : Type v} {n m : ℕ}
    (c : Circuit σ n m) (interp : Interpretation σ α) (x : Fin n → α) :
    {k : ℕ} → (hk : k ≤ c.size) → Wire n k → α
  | _, _, .input i => x i
  | _, hk, .gate j => c.gateValAux interp x j.val (lt_of_lt_of_le j.isLt hk)
/-- Unfolding lemma for `Circuit.gateValAux` in terms of `Circuit.trace`. -/
theorem Circuit.gateValAux_eq {σ : Signature.{u}} {α : Type v} {n m : ℕ}
    (c : Circuit σ n m) (interp : Interpretation σ α) (x : Fin n → α)
    (k : ℕ) (hk : k < c.size) :
    c.gateValAux interp x k hk =
      interp (c.lines ⟨k, hk⟩).op fun s ↦
        c.trace interp x hk.le ((c.lines ⟨k, hk⟩).wires s) := by
  rw [Circuit.gateValAux]; dsimp only
  congr 1; funext s
  cases (c.lines ⟨k, hk⟩).wires s <;> rfl
/-- Evaluate output `j : Fin m` of circuit `c` under interpretation `interp` and inputs `x`. -/
@[expose] def Circuit.eval {σ : Signature.{u}} {α : Type v} {n m : ℕ}
    (c : Circuit σ n m) (interp : Interpretation σ α) (x : Fin n → α) (j : Fin m) : α :=
  c.trace interp x le_rfl (c.outputs j)
/-- Weighted-depth interpretation assigning cost `cost op` to gate `op`. -/
@[expose] def depthInterpretation {σ : Signature.{u}} (cost : σ.Op → ℕ) : Interpretation σ ℕ :=
  fun op args ↦ Fin.foldl (σ.Arity op) (fun acc s ↦ Max.max acc (args s)) 0 + cost op
/-- Weighted depth of wire `w` under gate cost function `cost`. -/
@[expose] def Circuit.wireDepthWith {σ : Signature.{u}} {n m : ℕ}
    (c : Circuit σ n m) (cost : σ.Op → ℕ) {k : ℕ} (hk : k ≤ c.size) (w : Wire n k) : ℕ :=
  c.trace (depthInterpretation cost) (fun _ ↦ 0) hk w
/-- Weighted depth of circuit `c`: maximum weighted depth across all output wires. -/
@[expose] def Circuit.depthWith {σ : Signature.{u}} {n m : ℕ}
    (c : Circuit σ n m) (cost : σ.Op → ℕ) : ℕ :=
  Fin.foldl m (fun acc j ↦ Max.max acc (c.wireDepthWith cost le_rfl (c.outputs j))) 0
private lemma fin_foldl_max_le_iff {k : ℕ} (f : Fin k → ℕ) (init B : ℕ) :
    Fin.foldl k (fun acc s ↦ Max.max acc (f s)) init ≤ B ↔ init ≤ B ∧ ∀ s, f s ≤ B := by
  induction k generalizing init with
  | zero => simp
  | succ k ih =>
    rw [Fin.foldl_succ, ih, max_le_iff]
    constructor
    · rintro ⟨⟨hi, h0⟩, hrest⟩
      refine ⟨hi, fun s ↦ ?_⟩
      cases s using Fin.cases with
      | zero => exact h0
      | succ i => exact hrest i
    · rintro ⟨hi, hall⟩
      exact ⟨⟨hi, hall 0⟩, fun i ↦ hall i.succ⟩
private lemma wireDepthWith_output_le_depthWith {σ : Signature.{u}} {n m : ℕ}
    (c : Circuit σ n m) (cost : σ.Op → ℕ) (j : Fin m) :
    c.wireDepthWith cost le_rfl (c.outputs j) ≤ c.depthWith cost :=
  ((fin_foldl_max_le_iff _ 0 (c.depthWith cost)).mp le_rfl).2 j
/-- Binary gate tags of a linear/comparison arithmetic circuit: `{+, -, ×, max, min, >}`. -/
inductive LinearArithBinOp : Type | add | sub | mul | max | min | gt
  deriving DecidableEq, Repr
/-- Gate operations of a linear/comparison arithmetic circuit over scalar constants `F`. -/
inductive LinearArithOp (F : Type u) : Type u | bin (op : LinearArithBinOp) | const (c : F)
  deriving DecidableEq, Repr
namespace LinearArithOp
/-- Multiplication cost of an operation: `1` for multiplication and `0` for all linear/comparison
and constant gates. -/
@[expose] def mulCost {F : Type*} : LinearArithOp F → ℕ
  | .bin .mul => 1
  | _ => 0
@[simp] theorem mulCost_mul {F : Type*} : mulCost (.bin .mul : LinearArithOp F) = 1 := rfl
@[simp] theorem mulCost_max {F : Type*} : mulCost (.bin .max : LinearArithOp F) = 0 := rfl
@[simp] theorem mulCost_const {F : Type*} (c : F) : mulCost (.const c) = 0 := rfl
/-- Arity of a linear/comparison arithmetic gate: `2` for binary gates and `0` for constants. -/
abbrev arity {F : Type u} : LinearArithOp F → ℕ
  | .bin _ => 2
  | .const _ => 0
end LinearArithOp
/-- Signature of linear/comparison arithmetic circuits over scalar type `F`. -/
abbrev linearArithSignature (F : Type u) : Signature.{u} where
  Op := LinearArithOp F
  Arity := LinearArithOp.arity
/-- Evaluate a binary operation `op : LinearArithBinOp` in an ordered ring `R`. Here `.gt` returns
`1` when its first input is strictly greater than its second input, and `0` otherwise. -/
noncomputable def evalBinOp {R : Type*} [Ring R] [LinearOrder R] (op : LinearArithBinOp)
    (a b : R) : R :=
  match op with
  | .add => a + b | .sub => a - b | .mul => a * b | .max => Max.max a b | .min => Min.min a b
  | .gt => @ite R (b < a) (Classical.propDecidable (b < a)) 1 0
@[simp] theorem evalBinOp_mul {R : Type*} [Ring R] [LinearOrder R] (a b : R) :
    evalBinOp .mul a b = a * b := by rfl
/-- Semantics of `linearArithSignature F` in any ordered ring `R` via a scalar map `F → R`. -/
noncomputable def linearArithInterpretation {F R : Type*} [Ring R] [LinearOrder R]
    (constant : F → R) : Interpretation (linearArithSignature F) R
  | .bin op, args => evalBinOp op (args 0) (args 1)
  | .const c, _ => constant c
/-- Exact rational interpretation of `linearArithSignature ℚ`. -/
noncomputable def ratInterpretation : Interpretation (linearArithSignature ℚ) ℚ :=
  linearArithInterpretation id
@[simp] theorem ratInterpretation_bin (op : LinearArithBinOp) (args : Fin 2 → ℚ) :
    ratInterpretation (.bin op) args = evalBinOp op (args 0) (args 1) := by rfl
@[simp] theorem ratInterpretation_const (c : ℚ) (args : Fin 0 → ℚ) :
    ratInterpretation (.const c) args = c := by rfl
/-- Exact real interpretation of `linearArithSignature ℚ`. -/
noncomputable def realInterpretation : Interpretation (linearArithSignature ℚ) ℝ :=
  linearArithInterpretation Rat.cast
@[simp] theorem realInterpretation_bin (op : LinearArithBinOp) (args : Fin 2 → ℝ) :
    realInterpretation (.bin op) args = evalBinOp op (args 0) (args 1) := by rfl
@[simp] theorem realInterpretation_const (c : ℚ) (args : Fin 0 → ℝ) :
    realInterpretation (.const c) args = (c : ℝ) := by rfl
/-- Casting `ℚ → ℝ` commutes with every binary gate operation in `LinearArithBinOp`. -/
theorem ratCast_evalBinOp (op : LinearArithBinOp) (a b : ℚ) :
    ((evalBinOp op a b : ℚ) : ℝ) = evalBinOp op (a : ℝ) (b : ℝ) := by
  cases op with
  | add => exact Rat.cast_add a b
  | sub => exact Rat.cast_sub a b
  | mul => exact Rat.cast_mul a b
  | max => exact Rat.cast_max a b
  | min => exact Rat.cast_min a b
  | gt =>
    dsimp [evalBinOp]
    by_cases h : b < a
    · have hr : (b : ℝ) < (a : ℝ) := Rat.cast_lt.mpr h
      simp [h, hr]
    · have hr : ¬((b : ℝ) < (a : ℝ)) := mt Rat.cast_lt.mp h
      simp [h, hr]
private lemma gateValAux_real_eq_ratCast {n m : ℕ}
    (c : Circuit (linearArithSignature ℚ) n m) (x : Fin n → ℚ) (k : ℕ) (hk : k < c.size) :
    c.gateValAux realInterpretation (fun i ↦ (x i : ℝ)) k hk =
      ((c.gateValAux ratInterpretation x k hk : ℚ) : ℝ) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rw [Circuit.gateValAux_eq, Circuit.gateValAux_eq]
    have htr : ∀ (w : Wire n k),
        c.trace realInterpretation (fun i ↦ (x i : ℝ)) hk.le w =
          ((c.trace ratInterpretation x hk.le w : ℚ) : ℝ) := fun w ↦ by
      cases w with
      | input i => rfl
      | gate j => exact ih j.val j.isLt (lt_trans j.isLt hk)
    generalize c.lines ⟨k, hk⟩ = line
    rcases line with ⟨bop | q, wires⟩
    · rw [realInterpretation_bin, ratInterpretation_bin, ratCast_evalBinOp, htr (wires 0),
        htr (wires 1)]
    · rw [realInterpretation_const, ratInterpretation_const]
/-- Evaluating a rational linear arithmetic circuit in `ℝ` on cast rational inputs produces the
exact cast of its `ℚ` evaluation. -/
theorem eval_realInterpretation_ratCast {n m : ℕ}
    (c : Circuit (linearArithSignature ℚ) n m) (x : Fin n → ℚ) (j : Fin m) :
    c.eval realInterpretation (fun i ↦ (x i : ℝ)) j =
      ((c.eval ratInterpretation x j : ℚ) : ℝ) := by
  dsimp only [Circuit.eval]
  cases c.outputs j with
  | input i => rfl
  | gate k => exact gateValAux_real_eq_ratCast c x k.val k.isLt

/-! ### 2. Multiplication Depth, Well-Behaved Circuits, Raw Codes, and Runtime Evaluators -/
/-- Multiplication depth of a linear arithmetic circuit: maximum number of `mul` gates along any
directed path to an output wire. -/
def mulDepth {F : Type*} {n m : ℕ} (c : Circuit (linearArithSignature F) n m) : ℕ :=
  c.depthWith LinearArithOp.mulCost
/-- `mulDepth c` is `c.depthWith LinearArithOp.mulCost`. -/
theorem mulDepth_eq_depthWith {F : Type*} {n m : ℕ}
    (c : Circuit (linearArithSignature F) n m) :
    mulDepth c = c.depthWith LinearArithOp.mulCost := by rfl
/-- A rational linear arithmetic circuit is `c₀`-well-behaved if its multiplication depth is at
most `c₀ * (Nat.log 2 (c.size + 1) + 1)`. -/
def IsWellBehaved (c₀ : ℕ) {n m : ℕ} (c : Circuit (linearArithSignature ℚ) n m) : Prop :=
  mulDepth c ≤ c₀ * (Nat.log 2 (c.size + 1) + 1)
/-- Sufficient condition establishing `IsWellBehaved c₀ c` from a multiplication-depth bound. -/
theorem isWellBehaved_of_mulDepth_le {c₀ n m : ℕ} {c : Circuit (linearArithSignature ℚ) n m}
    (h : mulDepth c ≤ c₀ * (Nat.log 2 (c.size + 1) + 1)) : IsWellBehaved c₀ c := h
/-- Untyped raw gate for straight-line rational linear arithmetic circuits. -/
structure LinearArithRawGate : Type where
  /-- Gate operation (binary operator or rational constant). -/
  op : LinearArithOp ℚ
  /-- Flat wire index of first operand (ignored for constant gates). -/
  arg0 : ℕ
  /-- Flat wire index of second operand (ignored for constant gates). -/
  arg1 : ℕ
  deriving DecidableEq
/-- Untyped raw code of a rational linear arithmetic circuit: `(gates, outputs)`. -/
abbrev LinearArithCode : Type := List LinearArithRawGate × List ℕ
/-- Compile a typed stage-`k` gate line into a `LinearArithRawGate`. -/
@[expose] def Line.toRawGate {n k : ℕ} (line : Line (linearArithSignature ℚ) n k) :
    LinearArithRawGate :=
  match line with
  | ⟨.bin bop, ws⟩ => ⟨.bin bop, (ws 0).toNat, (ws 1).toNat⟩
  | ⟨.const q, _⟩ => ⟨.const q, 0, 0⟩
/-- Compile a typed rational linear arithmetic circuit to its raw code `(gates, outputs)`. -/
@[expose] def Circuit.code {n m : ℕ} (c : Circuit (linearArithSignature ℚ) n m) :
    LinearArithCode :=
  (List.ofFn fun k : Fin c.size ↦ (c.lines k).toRawGate,
   List.ofFn fun j : Fin m ↦ (c.outputs j).toNat)
/-- Numeric tag of a `LinearArithOp ℚ` (`0..5` for binary ops, `6` for constants). -/
@[expose] def opTag : LinearArithOp ℚ → ℕ
  | .bin .add => 0
  | .bin .sub => 1
  | .bin .mul => 2
  | .bin .max => 3
  | .bin .min => 4
  | .bin .gt => 5
  | .const _ => 6
/-- Encoded numerator of a constant gate (`0` for binary gates). -/
@[expose] def opNumCode : LinearArithOp ℚ → ℕ
  | .const q => intToNatCode q.num
  | .bin _ => 0
/-- Denominator of a constant gate (`1` for binary gates). -/
@[expose] def opDen : LinearArithOp ℚ → ℕ
  | .const q => q.den
  | .bin _ => 1
/-- Flatten a rational list into pairs `[intToNatCode q.num, q.den]`. -/
@[expose] def flatRatList (xs : List ℚ) : List ℕ :=
  xs.flatMap fun q ↦ [intToNatCode q.num, q.den]
/-- Flatten a bounded wire trace `(ℚ × ℕ)` into triples `[intToNatCode w.1.num, w.1.den, w.2]`. -/
@[expose] def flatBoundedWires (ws : List (ℚ × ℕ)) : List ℕ :=
  ws.flatMap fun w ↦ [intToNatCode w.1.num, w.1.den, w.2]
/-- Flatten a raw gate list into 5-tuples `[tag, numCode, den, arg0, arg1]`. -/
@[expose] def flatLinearGates (gs : List LinearArithRawGate) : List ℕ :=
  gs.flatMap fun g ↦ [opTag g.op, opNumCode g.op, opDen g.op, g.arg0, g.arg1]
/-- Binary encoding of a list of rationals. -/
@[expose] def encRatList (xs : List ℚ) : List Bool :=
  encodeBinaryNatList (flatRatList xs)
/-- Binary encoding of a bounded wire trace `List (ℚ × ℕ)`. -/
@[expose] def encBoundedWireList (ws : List (ℚ × ℕ)) : List Bool :=
  encodeBinaryNatList (flatBoundedWires ws)
/-- Binary encoding of a raw gate list. -/
@[expose] def encLinearArithGateList (gs : List LinearArithRawGate) : List Bool :=
  encodeBinaryNatList (flatLinearGates gs)
/-- Binary encoding of a raw linear arithmetic circuit code `(gates, outputs)`. -/
@[expose] def encLinearArithCode : LinearArithCode → List (Bool ⊕ Bool) :=
  encodeProdList encLinearArithGateList encodeBinaryNatList
/-- Binary encoding of rational linear arithmetic circuits with `m` outputs. -/
@[expose] def encLinearArithCircuit (m : ℕ) :
    (Σ n, Circuit (linearArithSignature ℚ) n m) → List (Unit ⊕ (Bool ⊕ Bool)) :=
  fun p ↦ encodeProdList unaryUnit encLinearArithCode (p.1, p.2.code)
/-- Multiplication-depth cap computed from a raw gate list and logarithmic constant `c₀`. -/
@[expose] def mulDepthCap (c₀ : ℕ) (gates : List LinearArithRawGate) : ℕ :=
  c₀ * (Nat.log 2 (gates.length + 1) + 1)
/-- Computable rational binary gate evaluation matching `evalBinOp` on `ℚ`. -/
@[expose] def evalBinOpRat (op : LinearArithBinOp) (a b : ℚ) : ℚ :=
  match op with
  | .add => a + b | .sub => a - b | .mul => a * b
  | .max => if decide (a ≤ b) then b else a | .min => if decide (a ≤ b) then a else b
  | .gt => if decide (b < a) then 1 else 0
private lemma evalBinOpRat_eq (op : LinearArithBinOp) (a b : ℚ) :
    evalBinOpRat op a b = evalBinOp op a b := by
  cases op with
  | add | sub | mul => rfl
  | max => dsimp [evalBinOpRat, evalBinOp]; by_cases h : a ≤ b <;> simp [h]; linarith
  | min => dsimp [evalBinOpRat, evalBinOp]; by_cases h : a ≤ b <;> simp [h]; linarith
  | gt => dsimp [evalBinOpRat, evalBinOp]; by_cases h : b < a <;> simp [h]
/-- Clamped `(ℚ × ℕ)` interpretation tracking `(value, mulDepth)` and clamping wires whose
multiplication depth exceeds `cap` to `(0, cap + 1)`. -/
@[expose] def boundedRatInterpretation (cap : ℕ) :
    Interpretation (linearArithSignature ℚ) (ℚ × ℕ)
  | .const q, _ => (q, 0)
  | .bin op, args =>
      let w0 := args 0
      let w1 := args 1
      let d := Max.max w0.2 w1.2 + (if op = .mul then 1 else 0)
      if decide (d ≤ cap) then (evalBinOpRat op w0.1 w1.1, d) else (0, cap + 1)
/-- Single raw gate step under multiplication-depth cap `cap`. -/
@[expose] def evalBoundedStep (cap : ℕ) (tr : List (ℚ × ℕ)) (g : LinearArithRawGate) :
    List (ℚ × ℕ) :=
  let next : ℚ × ℕ :=
    match g.op with
    | .const q => (q, 0)
    | .bin bop =>
      let w0 := tr.getD g.arg0 (0, 0)
      let w1 := tr.getD g.arg1 (0, 0)
      let d := Max.max w0.2 w1.2 + (if bop = .mul then 1 else 0)
      if decide (d ≤ cap) then (evalBinOpRat bop w0.1 w1.1, d) else (0, cap + 1)
  tr ++ [next]
/-- Evaluate a gate list under an explicit multiplication-depth cap `cap`. -/
@[expose] def evalBoundedCodeAux (cap : ℕ) (x : List ℚ) (gates : List LinearArithRawGate) :
    List (ℚ × ℕ) :=
  gates.foldl (evalBoundedStep cap) (x.map fun q ↦ (q, 0))
/-- Runtime gate-list evaluator under multiplication-depth cap `mulDepthCap c₀ gates`. -/
@[expose] def evalWellBehavedCode (c₀ : ℕ) (x : List ℚ)
    (gates : List LinearArithRawGate) : List (ℚ × ℕ) :=
  evalBoundedCodeAux (mulDepthCap c₀ gates) x gates
/-- Runtime multi-output evaluator returning rational output values under multiplication-depth cap
`mulDepthCap c₀ code.1`. -/
@[expose] def evalWellBehavedOutputs (c₀ : ℕ) (code : LinearArithCode) (x : List ℚ) : List ℚ :=
  let tr := evalWellBehavedCode c₀ x code.1
  code.2.map fun o ↦ (tr.getD o (0, 0)).1
private lemma evalBoundedCodeAux_length (cap : ℕ) (x : List ℚ) (gs : List LinearArithRawGate) :
    (evalBoundedCodeAux cap x gs).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [evalBoundedCodeAux]
  | append_singleton gs g ih =>
    simp only [evalBoundedCodeAux, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    simp [evalBoundedStep, ih, Nat.add_assoc]
private lemma evalBoundedCodeAux_take_getD {n m : ℕ}
    (c : Circuit (linearArithSignature ℚ) n m) (x : Fin n → ℚ) (cap : ℕ) :
    ∀ k (hk : k ≤ c.size),
      (∀ i : Fin n, (evalBoundedCodeAux cap (List.ofFn x) (c.code.1.take k)).getD i.val (0, 0) =
        (x i, 0)) ∧
      (∀ j (hj : j < k),
        (evalBoundedCodeAux cap (List.ofFn x) (c.code.1.take k)).getD (n + j) (0, 0) =
          c.gateValAux (boundedRatInterpretation cap) (fun i ↦ (x i, 0)) j
            (lt_of_lt_of_le hj hk)) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun i ↦ ?_, fun _ hj ↦ by omega⟩
    simp only [List.take_zero, evalBoundedCodeAux, List.foldl_nil, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.map_some, Option.getD_some]
  | succ k ih =>
    intro hk; have hklt : k < c.size := hk
    obtain ⟨ihIn, ihG⟩ := ih hklt.le
    have hlen_code : c.code.1.length = c.size := by simp [Circuit.code]
    have htake : c.code.1.take (k + 1) = c.code.1.take k ++ [(c.lines ⟨k, hklt⟩).toRawGate] := by
      rw [List.take_succ_eq_append_getElem (by omega)]; simp [Circuit.code]
    set tr := evalBoundedCodeAux cap (List.ofFn x) (c.code.1.take k)
    have htr_len : tr.length = n + k := by
      dsimp only [tr]
      rw [evalBoundedCodeAux_length, List.length_ofFn, List.length_take, hlen_code,
        Nat.min_eq_left hklt.le]
    have hstep : evalBoundedCodeAux cap (List.ofFn x) (c.code.1.take (k + 1)) =
        evalBoundedStep cap tr (c.lines ⟨k, hklt⟩).toRawGate := by
      dsimp only [evalBoundedCodeAux, tr]
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hget_wire : ∀ (w : Wire n k),
        tr.getD w.toNat (0, 0) =
          c.trace (boundedRatInterpretation cap) (fun i ↦ (x i, 0)) hklt.le w := fun w ↦ by
      cases w with
      | input i => exact ihIn i
      | gate j => exact ihG j.val j.isLt
    have htr_append : ∀ idx < tr.length,
        ∀ v, (tr ++ [v]).getD idx (0, 0) = tr.getD idx (0, 0) := fun idx hidx v ↦ by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hidx]
    refine ⟨fun i ↦ ?_, fun j hj ↦ ?_⟩
    · rw [hstep, evalBoundedStep, htr_append i.val (by omega)]; exact ihIn i
    · by_cases hjk : j < k
      · rw [hstep, evalBoundedStep, htr_append (n + j) (by omega)]; exact ihG j hjk
      · have hjeq : j = k := by omega
        subst hjeq
        rw [hstep, evalBoundedStep, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by omega)]
        rw [show n + j - tr.length = 0 by omega, List.getElem?_cons_zero, Option.getD_some]
        rw [Circuit.gateValAux_eq]
        generalize c.lines ⟨j, hklt⟩ = line
        rcases line with ⟨bop | q, ws⟩
        · dsimp only [Line.toRawGate, boundedRatInterpretation]
          rw [hget_wire (ws 0), hget_wire (ws 1)]
        · rfl
private lemma gateValAux_bounded_eq {n m : ℕ}
    (c : Circuit (linearArithSignature ℚ) n m) (x : Fin n → ℚ) (cap : ℕ) (k : ℕ) (hk : k < c.size)
    (hdepth : c.gateValAux (depthInterpretation LinearArithOp.mulCost) (fun _ ↦ 0) k hk ≤ cap) :
    c.gateValAux (boundedRatInterpretation cap) (fun i ↦ (x i, 0)) k hk =
      (c.gateValAux ratInterpretation x k hk,
       c.gateValAux (depthInterpretation LinearArithOp.mulCost) (fun _ ↦ 0) k hk) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rw [Circuit.gateValAux_eq] at hdepth
    rw [Circuit.gateValAux_eq, Circuit.gateValAux_eq, Circuit.gateValAux_eq]
    have htr : ∀ (w : Wire n k),
        c.wireDepthWith LinearArithOp.mulCost hk.le w ≤ cap →
        c.trace (boundedRatInterpretation cap) (fun i ↦ (x i, 0)) hk.le w =
          (c.trace ratInterpretation x hk.le w, c.wireDepthWith LinearArithOp.mulCost hk.le w) :=
      fun w hw ↦ by
        cases w with
        | input i => rfl
        | gate j => exact ih j.val j.isLt (lt_trans j.isLt hk) hw
    generalize c.lines ⟨k, hk⟩ = line at hdepth ⊢
    rcases line with ⟨bop | q, ws⟩
    · have hd_simp : depthInterpretation (σ := linearArithSignature ℚ) LinearArithOp.mulCost
          (LinearArithOp.bin bop)
          (fun s ↦ c.trace (depthInterpretation LinearArithOp.mulCost) (fun _ ↦ 0) hk.le (ws s)) =
          Max.max (c.wireDepthWith LinearArithOp.mulCost hk.le (ws 0))
            (c.wireDepthWith LinearArithOp.mulCost hk.le (ws 1)) +
            (if bop = .mul then 1 else 0) := by
        have hcost : LinearArithOp.mulCost (.bin bop : LinearArithOp ℚ) =
            if bop = .mul then 1 else 0 := by cases bop <;> rfl
        simp [depthInterpretation, Circuit.wireDepthWith, Fin.foldl_succ, hcost]
      rw [hd_simp] at hdepth ⊢
      have hw0 : c.wireDepthWith LinearArithOp.mulCost hk.le (ws 0) ≤ cap :=
        (le_max_left _ _).trans ((Nat.le_add_right _ _).trans hdepth)
      have hw1 : c.wireDepthWith LinearArithOp.mulCost hk.le (ws 1) ≤ cap :=
        (le_max_right _ _).trans ((Nat.le_add_right _ _).trans hdepth)
      rw [boundedRatInterpretation, ratInterpretation_bin, htr (ws 0) hw0, htr (ws 1) hw1]
      simp only [decide_eq_true hdepth, ↓reduceIte, evalBinOpRat_eq]
    · simp [boundedRatInterpretation, depthInterpretation]
/-- On every `c₀`-well-behaved circuit `c`, `evalWellBehavedOutputs` computes the exact output list
`List.ofFn (c.eval ratInterpretation x)`. -/
theorem evalWellBehavedOutputs_eq_of_isWellBehaved {c₀ n m : ℕ}
    {c : Circuit (linearArithSignature ℚ) n m} (hw : IsWellBehaved c₀ c) (x : Fin n → ℚ) :
    evalWellBehavedOutputs c₀ c.code (List.ofFn x) = List.ofFn (c.eval ratInterpretation x) := by
  have hcode_len : c.code.1.length = c.size := by simp [Circuit.code]
  have hcap : c.depthWith LinearArithOp.mulCost ≤ mulDepthCap c₀ c.code.1 := by
    rw [IsWellBehaved, mulDepth, ← hcode_len] at hw; exact hw
  have htake_all : c.code.1.take c.size = c.code.1 := by
    rw [← hcode_len, List.take_length]
  obtain ⟨hIn, hG⟩ := evalBoundedCodeAux_take_getD c x (mulDepthCap c₀ c.code.1) c.size le_rfl
  rw [htake_all] at hIn hG; dsimp only [evalWellBehavedOutputs, evalWellBehavedCode]
  rw [show c.code.2 = List.ofFn (fun j : Fin m ↦ (c.outputs j).toNat) from rfl, List.map_ofFn]
  congr 1; funext j; dsimp only [Function.comp_apply, Circuit.eval]
  have hdj : c.wireDepthWith LinearArithOp.mulCost le_rfl (c.outputs j) ≤ mulDepthCap c₀ c.code.1 :=
    (wireDepthWith_output_le_depthWith c LinearArithOp.mulCost j).trans hcap
  cases hout : c.outputs j with
  | input i =>
    rw [Wire.toNat, hIn i]; rfl
  | gate k =>
    rw [hout] at hdj
    rw [Wire.toNat, hG k.val k.isLt, gateValAux_bounded_eq c x _ k.val k.isLt hdj]; rfl

/-! ### 3. Common-Denominator Bit-Length Invariant -/
private def constDen (op : LinearArithOp ℚ) : ℕ := opDen op
private def constNumAbs : LinearArithOp ℚ → ℕ
  | .const q => q.num.natAbs
  | .bin _ => 0
private def commonDen (x : List ℚ) (gates : List LinearArithRawGate) : ℕ :=
  (x.map Rat.den).prod * (gates.map fun g ↦ constDen g.op).prod
private def maxNumAbs (x : List ℚ) (gates : List LinearArithRawGate) : ℕ :=
  Max.max 1 (Max.max ((x.map fun q ↦ q.num.natAbs).foldr Max.max 0)
    ((gates.map fun g ↦ constNumAbs g.op).foldr Max.max 0))
private lemma commonDen_pos (x : List ℚ) (gates : List LinearArithRawGate) :
    1 ≤ commonDen x gates :=
  one_le_mul_of_one_le_of_one_le
    (List.one_le_prod_of_one_le fun _ hd ↦ by
      obtain ⟨q, -, rfl⟩ := List.mem_map.mp hd; exact Nat.succ_le_of_lt q.pos)
    (List.one_le_prod_of_one_le fun _ hd ↦ by
      obtain ⟨g, -, rfl⟩ := List.mem_map.mp hd
      cases g.op with | const q => exact Nat.succ_le_of_lt q.pos | bin _ => exact le_rfl)
private lemma maxNumAbs_pos (x : List ℚ) (gates : List LinearArithRawGate) :
    1 ≤ maxNumAbs x gates := le_max_left 1 _
private lemma foldr_max_le_of_forall {l : List ℕ} {B : ℕ} (h : ∀ m ∈ l, m ≤ B) :
    l.foldr Max.max 0 ≤ B := by
  induction l with
  | nil => exact Nat.zero_le B
  | cons a l ih =>
    exact max_le (h a (List.mem_cons_self ..)) (ih fun m hm ↦ h m (List.mem_cons_of_mem _ hm))
private lemma mem_le_foldr_max {l : List ℕ} {a : ℕ} (ha : a ∈ l) : a ≤ l.foldr Max.max 0 := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
    rcases List.mem_cons.mp ha with rfl | hm
    · exact le_max_left _ _
    · exact (ih hm).trans (le_max_right _ _)
private lemma rat_eq_over_commonDen {q : ℚ} {D M₀ : ℕ} (hD1 : 1 ≤ D) (hdiv : q.den ∣ D)
    (hnum : q.num.natAbs ≤ M₀) : ∃ z : ℤ, q = (z : ℚ) / (D : ℚ) ∧ z.natAbs ≤ M₀ * D := by
  obtain ⟨k, hk⟩ := hdiv
  refine ⟨q.num * (k : ℤ), ?_, by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul hnum (by rw [hk]; exact Nat.le_mul_of_pos_left k q.pos)⟩
  have hk_q : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h0 ↦ by rw [h0, mul_zero] at hk; omega)
  rw [hk, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, mul_div_mul_right _ _ hk_q, Rat.num_div_den]
/-- Wire-level denominator and numerator invariant at step `t`. -/
private def WireBounded (D M₀ cap t : ℕ) (w : ℚ × ℕ) : Prop :=
  (w.2 ≤ cap ∧ ∃ z : ℤ, w.1 = (z : ℚ) / ((D ^ (2 ^ w.2) : ℕ) : ℚ) ∧
      z.natAbs ≤ (2 ^ t * M₀ * D) ^ (2 ^ w.2)) ∨
    (w.1 = 0 ∧ w.2 = cap + 1)
private lemma wireBounded_zero (D M₀ cap t : ℕ) : WireBounded D M₀ cap t (0, 0) :=
  Or.inl ⟨Nat.zero_le cap, 0, by simp, by simp⟩
private lemma wireBounded_mono_step {D M₀ cap t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) {w : ℚ × ℕ}
    (hw : WireBounded D M₀ cap t₁ w) : WireBounded D M₀ cap t₂ w := by
  rcases hw with ⟨hd, z, hv, hz⟩ | hclamp
  · refine Or.inl ⟨hd, z, hv, hz.trans ?_⟩
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_right D
      (Nat.mul_le_mul_right M₀ (Nat.pow_le_pow_right (by omega) ht))) _
  · exact Or.inr hclamp
private lemma scale_commonDen {D A d d' : ℕ} (hDA : D ≤ A) (hdd : d ≤ d')
    {v : ℚ} {z : ℤ} (hv : v = (z : ℚ) / ((D ^ (2 ^ d) : ℕ) : ℚ))
    (hz : z.natAbs ≤ A ^ (2 ^ d)) (hD1 : 1 ≤ D) :
    ∃ z' : ℤ, v = (z' : ℚ) / ((D ^ (2 ^ d') : ℕ) : ℚ) ∧ z'.natAbs ≤ A ^ (2 ^ d') := by
  have hpow_le : 2 ^ d ≤ 2 ^ d' := Nat.pow_le_pow_right (by omega) hdd; set diff := 2 ^ d' - 2 ^ d
  have hsum : 2 ^ d + diff = 2 ^ d' := Nat.add_sub_of_le hpow_le
  refine ⟨z * ((D ^ diff : ℕ) : ℤ), ?_, ?_⟩
  · have hD0 : ((D ^ diff : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (pow_ne_zero diff (by omega))).ne'
    rw [hv, ← hsum, pow_add, Nat.cast_mul, Int.cast_mul, Int.cast_natCast,
      mul_div_mul_right _ _ hD0]
  · rw [Int.natAbs_mul, Int.natAbs_natCast]
    calc z.natAbs * D ^ diff
        ≤ A ^ (2 ^ d) * A ^ diff := Nat.mul_le_mul hz (Nat.pow_le_pow_left hDA diff)
      _ = A ^ (2 ^ d') := by rw [← pow_add, hsum]
private lemma wireBounded_step {D M₀ cap t : ℕ} (hD1 : 1 ≤ D) (hM1 : 1 ≤ M₀)
    {g : LinearArithRawGate} (hconst_den : constDen g.op ∣ D) (hconst_num : constNumAbs g.op ≤ M₀)
    {tr : List (ℚ × ℕ)} (htrace : ∀ w ∈ tr, WireBounded D M₀ cap t w) :
    ∀ w ∈ evalBoundedStep cap tr g, WireBounded D M₀ cap (t + 1) w := by
  intro w hw; rw [evalBoundedStep, List.mem_append, List.mem_singleton] at hw
  rcases hw with hmem | rfl
  · exact wireBounded_mono_step (Nat.le_succ t) (htrace w hmem)
  · have hget_bd : ∀ idx : ℕ, WireBounded D M₀ cap t (tr.getD idx (0, 0)) := fun idx ↦ by
      rw [List.getD_eq_getElem?_getD]; rcases h : tr[idx]? with _ | w'
      · exact wireBounded_zero D M₀ cap t
      · exact htrace w' (List.mem_of_getElem? h)
    cases hop : g.op with
    | const q =>
      change WireBounded D M₀ cap (t + 1) (q, 0)
      have hqd : q.den ∣ D := by simpa [constDen, opDen, hop] using hconst_den
      have hqn : q.num.natAbs ≤ M₀ := by simpa [constNumAbs, hop] using hconst_num
      obtain ⟨z, hzv, hzb⟩ := rat_eq_over_commonDen hD1 hqd hqn
      refine Or.inl ⟨Nat.zero_le cap, z, by simpa using hzv, ?_⟩
      simpa [Nat.mul_assoc] using hzb.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos (t + 1)))
    | bin bop =>
      set w0 := tr.getD g.arg0 (0, 0); set w1 := tr.getD g.arg1 (0, 0)
      set d_max := Max.max w0.2 w1.2; set d := d_max + (if bop = .mul then 1 else 0)
      change WireBounded D M₀ cap (t + 1)
        (if decide (d ≤ cap) then (evalBinOpRat bop w0.1 w1.1, d) else (0, cap + 1))
      by_cases hle : d ≤ cap
      · simp only [decide_eq_true hle, ↓reduceIte]
        have hw0_le : w0.2 ≤ cap := (le_max_left _ _).trans ((Nat.le_add_right _ _).trans hle)
        have hw1_le : w1.2 ≤ cap := (le_max_right _ _).trans ((Nat.le_add_right _ _).trans hle)
        obtain ⟨_, z0, hv0, hz0⟩ : w0.2 ≤ cap ∧ ∃ z : ℤ,
            w0.1 = (z : ℚ) / ((D ^ (2 ^ w0.2) : ℕ) : ℚ) ∧
            z.natAbs ≤ (2 ^ t * M₀ * D) ^ (2 ^ w0.2) := by
          rcases (show WireBounded D M₀ cap t w0 from hget_bd g.arg0) with h | ⟨_, hc⟩
          · exact h
          · omega
        obtain ⟨_, z1, hv1, hz1⟩ : w1.2 ≤ cap ∧ ∃ z : ℤ,
            w1.1 = (z : ℚ) / ((D ^ (2 ^ w1.2) : ℕ) : ℚ) ∧
            z.natAbs ≤ (2 ^ t * M₀ * D) ^ (2 ^ w1.2) := by
          rcases (show WireBounded D M₀ cap t w1 from hget_bd g.arg1) with h | ⟨_, hc⟩
          · exact h
          · omega
        set A := 2 ^ t * M₀ * D
        have hDA : D ≤ A := Nat.le_mul_of_pos_left D (Nat.mul_pos (Nat.two_pow_pos t) hM1)
        obtain ⟨u0, hu0_eq, hu0_bd⟩ := scale_commonDen hDA (le_max_left w0.2 w1.2) hv0 hz0 hD1
        obtain ⟨u1, hu1_eq, hu1_bd⟩ := scale_commonDen hDA (le_max_right w0.2 w1.2) hv1 hz1 hD1
        have h2A : 2 * A = 2 ^ (t + 1) * M₀ * D := by dsimp [A]; ring
        have h2_le_pow : 2 * A ^ (2 ^ d_max) ≤ (2 * A) ^ (2 ^ d_max) := by
          rw [Nat.mul_pow 2 A]
          exact Nat.mul_le_mul_right _ (Nat.le_self_pow (Nat.two_pow_pos d_max).ne' 2)
        have hpow_mono : A ^ (2 ^ d_max) ≤ (2 ^ (t + 1) * M₀ * D) ^ (2 ^ d_max) := by
          rw [← h2A]; exact Nat.pow_le_pow_left (by omega) _
        cases bop with
        | add =>
          have hd_eq : d = d_max := by simp [d]
          refine Or.inl ⟨hle, u0 + u1, by
            rw [evalBinOpRat_eq, evalBinOp, hu0_eq, hu1_eq, hd_eq, Int.cast_add, add_div], by
            rw [hd_eq, ← h2A]; exact (Int.natAbs_add_le u0 u1).trans
              ((Nat.add_le_add hu0_bd hu1_bd).trans (by simpa [two_mul] using h2_le_pow))⟩
        | sub =>
          have hd_eq : d = d_max := by simp [d]
          refine Or.inl ⟨hle, u0 - u1, by
            rw [evalBinOpRat_eq, evalBinOp, hu0_eq, hu1_eq, hd_eq, Int.cast_sub, sub_div], by
            rw [hd_eq, ← h2A]; exact (Int.natAbs_sub_le u0 u1).trans
              ((Nat.add_le_add hu0_bd hu1_bd).trans (by simpa [two_mul] using h2_le_pow))⟩
        | max =>
          have hd_eq : d = d_max := by simp [d]
          by_cases hcmp : w0.1 ≤ w1.1
          · exact Or.inl ⟨hle, u1, by
              simp only [evalBinOpRat, decide_eq_true hcmp, ↓reduceIte, hd_eq]; exact hu1_eq,
              by rw [hd_eq]; exact hu1_bd.trans hpow_mono⟩
          · exact Or.inl ⟨hle, u0, by
              simp only [evalBinOpRat, decide_eq_false hcmp, Bool.false_eq_true, ↓reduceIte, hd_eq]
              exact hu0_eq, by rw [hd_eq]; exact hu0_bd.trans hpow_mono⟩
        | min =>
          have hd_eq : d = d_max := by simp [d]
          by_cases hcmp : w0.1 ≤ w1.1
          · exact Or.inl ⟨hle, u0, by
              simp only [evalBinOpRat, decide_eq_true hcmp, ↓reduceIte, hd_eq]; exact hu0_eq,
              by rw [hd_eq]; exact hu0_bd.trans hpow_mono⟩
          · exact Or.inl ⟨hle, u1, by
              simp only [evalBinOpRat, decide_eq_false hcmp, Bool.false_eq_true, ↓reduceIte, hd_eq]
              exact hu1_eq, by rw [hd_eq]; exact hu1_bd.trans hpow_mono⟩
        | gt =>
          have hd_eq : d = d_max := by simp [d]
          by_cases hcmp : w1.1 < w0.1
          · refine Or.inl ⟨hle, (D ^ (2 ^ d_max) : ℕ), ?_, by
              rw [Int.natAbs_natCast, hd_eq]; exact (Nat.pow_le_pow_left hDA _).trans hpow_mono⟩
            have hD0 : ((D ^ (2 ^ d_max) : ℕ) : ℚ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))).ne'
            simp only [evalBinOpRat, decide_eq_true hcmp, ↓reduceIte, hd_eq, Int.cast_natCast]
            exact (div_self hD0).symm
          · exact Or.inl ⟨hle, 0, by simp [evalBinOpRat, hcmp, hd_eq], by simp⟩
        | mul =>
          have hd_eq : d = d_max + 1 := by simp [d]
          have hpow2 : 2 ^ d = 2 ^ d_max + 2 ^ d_max := by rw [hd_eq, pow_succ, mul_two]
          refine Or.inl ⟨hle, u0 * u1, by
            rw [evalBinOpRat_eq, evalBinOp, hu0_eq, hu1_eq, hpow2, pow_add, Nat.cast_mul,
              Int.cast_mul, div_mul_div_comm], ?_⟩
          rw [Int.natAbs_mul, hpow2, ← h2A]
          exact (Nat.mul_le_mul hu0_bd hu1_bd).trans
            ((pow_add A _ _).symm.le.trans (Nat.pow_le_pow_left (by omega) _))
      · simp only [decide_eq_false hle, Bool.false_eq_true, ↓reduceIte]
        exact Or.inr ⟨rfl, rfl⟩
private lemma length_encodeBinaryNatList_cons_eq (d : ℕ) (ds : List ℕ) :
    (encodeBinaryNatList (d :: ds)).length =
      2 * (encodeBinaryNat d).length + 2 + (encodeBinaryNatList ds).length := by
  rw [encodeBinaryNatList_cons]
  have hflat (bs : List Bool) : (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := by
    induction bs with
    | nil => rfl
    | cons b bs ih => simp [ih]; omega
  simp only [List.length_append, List.length_cons, List.length_nil, hflat]
private lemma mem_lt_two_pow_length_encodeBinaryNatList {ds : List ℕ} {d : ℕ} (hd : d ∈ ds) :
    d < 2 ^ (encodeBinaryNatList ds).length := by
  induction ds with
  | nil => cases hd
  | cons a ds ih =>
    rw [length_encodeBinaryNatList_cons_eq]; rcases List.mem_cons.mp hd with rfl | hmem
    · exact (lt_two_pow_length_encodeBinaryNat d).trans_le
        (Nat.pow_le_pow_right (by omega) (by omega))
    · exact (ih hmem).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
private lemma prod_den_le_two_pow_encRatList (x : List ℚ) :
    (x.map Rat.den).prod ≤ 2 ^ (encRatList x).length := by
  induction x with
  | nil => simp [encRatList, flatRatList]
  | cons q xs ih =>
    simp only [List.map_cons, List.prod_cons, encRatList, flatRatList, List.flatMap_cons,
      List.cons_append, List.nil_append, length_encodeBinaryNatList_cons_eq] at ih ⊢
    have hq : q.den ≤ 2 ^ (2 * (encodeBinaryNat (intToNatCode q.num)).length + 2 +
        (2 * (encodeBinaryNat q.den).length + 2)) :=
      (lt_two_pow_length_encodeBinaryNat q.den).le.trans
        (Nat.pow_le_pow_right (by omega) (by omega))
    calc q.den * (xs.map Rat.den).prod
        ≤ _ := Nat.mul_le_mul hq ih
      _ = _ := by rw [← pow_add, Nat.add_assoc]
private lemma prod_constDen_le_two_pow_encGates (gates : List LinearArithRawGate) :
    (gates.map fun g ↦ constDen g.op).prod ≤ 2 ^ (encLinearArithGateList gates).length := by
  induction gates with
  | nil => simp [encLinearArithGateList, flatLinearGates]
  | cons g gs ih =>
    simp only [List.map_cons, List.prod_cons, encLinearArithGateList, flatLinearGates,
      List.flatMap_cons, List.cons_append, List.nil_append,
      length_encodeBinaryNatList_cons_eq] at ih ⊢
    have hg : constDen g.op ≤
        2 ^ (2 * (encodeBinaryNat (opTag g.op)).length + 2 +
          (2 * (encodeBinaryNat (opNumCode g.op)).length + 2 +
            (2 * (encodeBinaryNat (opDen g.op)).length + 2 +
              (2 * (encodeBinaryNat g.arg0).length + 2 +
                (2 * (encodeBinaryNat g.arg1).length + 2))))) :=
      (lt_two_pow_length_encodeBinaryNat (opDen g.op)).le.trans
        (Nat.pow_le_pow_right (by omega) (by omega))
    calc constDen g.op * (gs.map fun r ↦ constDen r.op).prod
        ≤ _ := Nat.mul_le_mul hg ih
      _ = _ := by rw [← pow_add]; congr 1; omega
private lemma natAbs_le_intToNatCode (z : ℤ) : z.natAbs ≤ intToNatCode z := by
  have h := natAbs_natCodeToInt_le (intToNatCode z)
  rwa [natCodeToInt_intToNatCode] at h
private lemma maxNumAbs_le_two_pow (x : List ℚ) (gates : List LinearArithRawGate) :
    maxNumAbs x gates ≤ 2 ^ ((encRatList x).length + (encLinearArithGateList gates).length) := by
  refine max_le Nat.one_le_two_pow (max_le ?_ ?_)
  · refine foldr_max_le_of_forall fun m hm ↦ ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
    have hmem : intToNatCode q.num ∈ flatRatList x :=
      List.mem_flatMap.mpr ⟨q, hq, by simp⟩
    exact ((natAbs_le_intToNatCode q.num).trans_lt
      (mem_lt_two_pow_length_encodeBinaryNatList hmem)).le.trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _))
  · refine foldr_max_le_of_forall fun m hm ↦ ?_
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hm
    cases hop : g.op with
    | bin _ => simp [constNumAbs]
    | const q =>
      simp only [constNumAbs]
      have hmem : intToNatCode q.num ∈ flatLinearGates gates :=
        List.mem_flatMap.mpr ⟨g, hg, by simp [opNumCode, hop]⟩
      exact ((natAbs_le_intToNatCode q.num).trans_lt
        (mem_lt_two_pow_length_encodeBinaryNatList hmem)).le.trans
        (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _))
private def normRatNum (num : ℤ) (den : ℕ) : ℤ := num / (extGcdG num.natAbs den : ℤ)
private def normRatDen (num : ℤ) (den : ℕ) : ℕ := den / extGcdG num.natAbs den
private lemma normRat_eq_divInt (num : ℤ) (den : ℕ) (hden : 0 < den) :
    normRatNum num den = (Rat.divInt num den).num ∧
    normRatDen num den = (Rat.divInt num den).den ∧
    (Rat.divInt num den).num.natAbs ≤ num.natAbs ∧ (Rat.divInt num den).den ≤ den := by
  dsimp only [normRatNum, normRatDen]; rw [extGcdG_eq_gcd]
  set g := Nat.gcd num.natAbs den; have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hden
  have hgd_den : g ∣ den := Nat.gcd_dvd_right _ _
  have hnum_mul : num / (g : ℤ) * (g : ℤ) = num :=
    Int.ediv_mul_cancel (Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _))
  have hden_mul : den / g * g = den := Nat.div_mul_cancel hgd_den
  have hnatAbs : (num / (g : ℤ)).natAbs = num.natAbs / g := by
    have hmul : (num / (g : ℤ)).natAbs * g = num.natAbs := by
      simpa [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hnum_mul
    exact Nat.eq_div_of_mul_eq_left hg_pos.ne' hmul
  let q : ℚ := ⟨num / (g : ℤ), den / g,
    (Nat.div_pos (Nat.le_of_dvd hden hgd_den) hg_pos).ne',
    by rw [hnatAbs]; exact Nat.coprime_div_gcd_div_gcd hg_pos⟩
  have hq_eq : q = Rat.divInt num den := by
    rw [← Rat.num_div_den q, Rat.divInt_eq_div]
    change ((num / (g : ℤ) : ℤ) : ℚ) / ((den / g : ℕ) : ℚ) = (num : ℚ) / (den : ℚ)
    rw [← mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hg_pos.ne' : ((g : ℕ) : ℚ) ≠ 0)]
    rw [show ((num / (g : ℤ) : ℤ) : ℚ) * ((g : ℕ) : ℚ) = (num : ℚ) by exact_mod_cast hnum_mul,
      show ((den / g : ℕ) : ℚ) * ((g : ℕ) : ℚ) = (den : ℚ) by exact_mod_cast hden_mul]
  rw [← hq_eq]
  exact ⟨rfl, rfl, by change (num / (g : ℤ)).natAbs ≤ _; rw [hnatAbs]; exact Nat.div_le_self _ _,
    Nat.div_le_self _ _⟩
private lemma flatBoundedWires_entry_bound {D M₀ cap t E K : ℕ}
    (hD_pos : 1 ≤ D) (hD_le : D ≤ 2 ^ E) (hM_le : M₀ ≤ 2 ^ E) (ht_le : t ≤ E) (hK : 2 ^ cap ≤ K)
    {w : ℚ × ℕ} (hw : WireBounded D M₀ cap t w) :
    ∀ m ∈ ([intToNatCode w.1.num, w.1.den, w.2] : List ℕ),
      m < 2 ^ (3 * (E * K) + cap + 2) := by
  intro m hm
  have hbound_pow : ∀ a : ℕ, a ≤ 2 ^ (3 * (E * K)) → a < 2 ^ (3 * (E * K) + cap + 2) := fun a ha ↦
    ha.trans_lt (Nat.pow_lt_pow_right (by omega) (by omega))
  rcases hw with ⟨hd, z, hv, hz⟩ | ⟨hv0, hd⟩
  · have hA_le : 2 ^ t * M₀ * D ≤ 2 ^ (3 * E) := by
      calc 2 ^ t * M₀ * D
          ≤ 2 ^ E * 2 ^ E * 2 ^ E :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) ht_le) hM_le) hD_le
        _ = 2 ^ (3 * E) := by rw [← pow_add, ← pow_add]; congr 1; omega
    have h2d_le : 2 ^ w.2 ≤ K := (Nat.pow_le_pow_right (by omega) hd).trans hK
    have hz_pow : z.natAbs ≤ 2 ^ (3 * (E * K)) := by
      calc z.natAbs
          ≤ (2 ^ t * M₀ * D) ^ (2 ^ w.2) := hz
        _ ≤ (2 ^ (3 * E)) ^ K :=
            (Nat.pow_le_pow_left hA_le _).trans (Nat.pow_le_pow_right (Nat.two_pow_pos _) h2d_le)
        _ = 2 ^ (3 * (E * K)) := by rw [← pow_mul, Nat.mul_assoc]
    have hden_pow : D ^ (2 ^ w.2) ≤ 2 ^ (3 * (E * K)) := by
      calc D ^ (2 ^ w.2)
          ≤ (2 ^ E) ^ K :=
            (Nat.pow_le_pow_left hD_le _).trans (Nat.pow_le_pow_right (Nat.two_pow_pos _) h2d_le)
        _ = 2 ^ (E * K) := (pow_mul 2 E K).symm
        _ ≤ 2 ^ (3 * (E * K)) := Nat.pow_le_pow_right (by omega) (by omega)
    have hdivInt : w.1 = Rat.divInt z ((D ^ (2 ^ w.2) : ℕ) : ℤ) := by
      rw [hv, Rat.divInt_eq_div, Int.cast_natCast]
    obtain ⟨_, _, hnum0, hden0⟩ := normRat_eq_divInt z (D ^ (2 ^ w.2)) (pow_pos (by omega) _)
    have hnum_le : w.1.num.natAbs ≤ 2 ^ (3 * (E * K)) := by rw [hdivInt]; exact hnum0.trans hz_pow
    have hden_le : w.1.den ≤ 2 ^ (3 * (E * K)) := by rw [hdivInt]; exact hden0.trans hden_pow
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl | rfl
    · have h1 := intToNatCode_le w.1.num
      have h2 : 2 * 2 ^ (3 * (E * K)) + 1 < 2 ^ (3 * (E * K) + 2) := by
        rw [pow_add, pow_two]; have := Nat.one_le_pow (3 * (E * K)) 2 (by decide); omega
      exact (by omega : intToNatCode w.1.num < 2 ^ (3 * (E * K) + 2)).trans_le
        (Nat.pow_le_pow_right (by omega) (by omega))
    · exact hbound_pow _ hden_le
    · exact (hd.trans_lt (Nat.lt_succ_self cap)).trans_le
        ((Nat.lt_two_pow_self (n := cap + 1)).le.trans
          (Nat.pow_le_pow_right (by omega) (by omega)))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · rw [hv0]; simp
    · rw [hv0]; change 1 < _; exact Nat.one_lt_two_pow (by omega)
    · rw [hd]
      exact (Nat.lt_two_pow_self (n := cap + 1)).trans_le
        (Nat.pow_le_pow_right (by omega) (by omega))

/-! ### 4. Polynomial-Time Turing Machine Evaluation -/
section PolyTimeEval
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b
private lemma pid [Finite αΓ] : ComputableInPolyTime ea ea id := computableInPolyTime_id ea
private lemma pcast {δ : Type} [Finite βΓ] {ec : δ → List βΓ} {f : α → β} {g : α → δ}
    (hf : ComputableInPolyTime ea eb f) (h : ∀ a, eb (f a) = ec (g a)) :
    ComputableInPolyTime ea ec g :=
  computableInPolyTime_of_raw (hf.comp (computableInPolyTime_encode_raw eb)) h
private lemma pmulI {f g : α → ℤ} (hf : ComputableInPolyTime ea encodeSignedBinaryInt f)
    (hg : ComputableInPolyTime ea encodeSignedBinaryInt g) :
    ComputableInPolyTime ea encodeSignedBinaryInt (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_int
private lemma pgetNat {fl : α → List ℕ} {fi : α → ℕ}
    (hfl : ComputableInPolyTime ea encodeBinaryNatList fl)
    (hfi : ComputableInPolyTime ea unaryUnit fi) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ (fl x).getD (fi x) 0) :=
  (hfl.prodMk hfi).comp computableInPolyTime_getD_binNatList
private lemma pmodU {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma count_range_lt_eq (n k : ℕ) (hkn : k ≤ n) :
    ((List.range n).filter fun i ↦ decide (i < k)).length = k := by
  induction n with
  | zero => simp [Nat.eq_zero_of_le_zero hkn]
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append]
    by_cases h : k ≤ n
    · have hnot : ¬(n < k) := by omega
      simp [hnot, ih h]
    · have heq : k = n + 1 := by omega
      subst heq
      have hall : ((List.range n).filter fun i ↦ decide (i < n + 1)).length = n := by
        rw [List.filter_eq_self.mpr (fun i hi ↦ by
          simp only [List.mem_range] at hi; exact decide_eq_true (by omega)), List.length_range]
      simp [hall]
private lemma log2_eq_count_range (n : ℕ) :
    Nat.log 2 n = ((List.range n).filter fun k ↦ decide (2 ^ (k + 1) ≤ n)).length := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp
  · have hfilt : (List.range n).filter (fun k ↦ decide (2 ^ (k + 1) ≤ n)) =
        (List.range n).filter (fun k ↦ decide (k < Nat.log 2 n)) := by
      refine List.filter_congr fun k _ ↦ ?_
      rw [decide_eq_decide]
      constructor
      · intro h; exact Nat.lt_of_succ_le ((Nat.le_log_iff_pow_le (by decide) hpos.ne').mpr h)
      · intro h; exact (Nat.le_log_iff_pow_le (by decide) hpos.ne').mp (Nat.succ_le_of_lt h)
    rw [hfilt, count_range_lt_eq n (Nat.log 2 n) (Nat.log_le_self 2 n)]
private lemma poly_log2_unary : ComputableInPolyTime unaryUnit unaryUnit (Nat.log 2) := by
  have hpred : ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) encodeBool
      (fun p : ℕ × ℕ ↦ decide (2 ^ (p.2 + 1) ≤ p.1)) :=
    (((polyTime_add psnd (pconst 1)).comp computableInPolyTime_two_pow_unary_to_binary).prodMk
      (pfst.comp computableInPolyTime_unary_to_binary)).comp computableInPolyTime_le_nat_binary
  exact (ComputableInPolyTime.count_lt pid hpred).of_eq fun n ↦ (log2_eq_count_range n).symm
private lemma rat_add_eq_divInt (a b : ℚ) :
    a + b = Rat.divInt (a.num * (b.den : ℤ) + b.num * (a.den : ℤ)) ((a.den * b.den : ℕ) : ℤ) := by
  rw [Rat.divInt_eq_div]; conv_lhs => rw [← Rat.num_div_den a, ← Rat.num_div_den b,
    div_add_div _ _ (Nat.cast_ne_zero.mpr a.pos.ne') (Nat.cast_ne_zero.mpr b.pos.ne')]
  push_cast; ring
private lemma rat_sub_eq_divInt (a b : ℚ) :
    a - b = Rat.divInt (a.num * (b.den : ℤ) - b.num * (a.den : ℤ)) ((a.den * b.den : ℕ) : ℤ) := by
  rw [Rat.divInt_eq_div]; conv_lhs => rw [← Rat.num_div_den a, ← Rat.num_div_den b,
    div_sub_div _ _ (Nat.cast_ne_zero.mpr a.pos.ne') (Nat.cast_ne_zero.mpr b.pos.ne')]
  push_cast; ring
private lemma rat_mul_eq_divInt (a b : ℚ) :
    a * b = Rat.divInt (a.num * b.num) ((a.den * b.den : ℕ) : ℤ) := by
  rw [Rat.divInt_eq_div]
  conv_lhs => rw [← Rat.num_div_den a, ← Rat.num_div_den b, div_mul_div_comm]
  push_cast; ring
private lemma rat_le_iff_cross (a b : ℚ) :
    a ≤ b ↔ a.num * (b.den : ℤ) ≤ b.num * (a.den : ℤ) := by
  conv_lhs => rw [← Rat.num_div_den a, ← Rat.num_div_den b,
    div_le_div_iff₀ (Nat.cast_pos.mpr a.pos) (Nat.cast_pos.mpr b.pos)]
  exact_mod_cast Iff.rfl
private lemma rat_lt_iff_cross (a b : ℚ) :
    a < b ↔ a.num * (b.den : ℤ) < b.num * (a.den : ℤ) := by
  conv_lhs => rw [← Rat.num_div_den a, ← Rat.num_div_den b,
    div_lt_div_iff₀ (Nat.cast_pos.mpr a.pos) (Nat.cast_pos.mpr b.pos)]
  exact_mod_cast Iff.rfl
private def evalWellBehavedFlatStep (cap : ℕ) (flatG : List ℕ) (k : ℕ) (st : List ℕ) : List ℕ :=
  let tag := flatG.getD (5 * k) 0
  if decide (tag = 6) then st ++ [flatG.getD (5 * k + 1) 0, flatG.getD (5 * k + 2) 0, 0]
  else
    let nWires := st.length / 3
    let aIdx := clampBinToUnary nWires (flatG.getD (5 * k + 3) 0)
    let bIdx := clampBinToUnary nWires (flatG.getD (5 * k + 4) 0)
    let n0 := natCodeToInt (st.getD (3 * aIdx) 0)
    let d0 := if decide (st.getD (3 * aIdx + 1) 0 = 0) then 1 else st.getD (3 * aIdx + 1) 0
    let dep0 := st.getD (3 * aIdx + 2) 0
    let n1 := natCodeToInt (st.getD (3 * bIdx) 0)
    let d1 := if decide (st.getD (3 * bIdx + 1) 0 = 0) then 1 else st.getD (3 * bIdx + 1) 0
    let dep1 := st.getD (3 * bIdx + 2) 0
    let dMax := if decide (dep0 ≤ dep1) then dep1 else dep0
    let dNew := if decide (tag = 2) then dMax + 1 else dMax
    if decide (dNew ≤ cap) then
      let numAdd := n0 * (d1 : ℤ) + n1 * (d0 : ℤ); let numSub := n0 * (d1 : ℤ) - n1 * (d0 : ℤ)
      let denProd := d0 * d1
      let cmpLe := decide (n0 * (d1 : ℤ) ≤ n1 * (d0 : ℤ))
      let resNum : ℤ :=
        if decide (tag = 0) then normRatNum numAdd denProd
        else if decide (tag = 1) then normRatNum numSub denProd
        else if decide (tag = 2) then normRatNum (n0 * n1) denProd
        else if decide (tag = 3) then (if cmpLe then n1 else n0)
        else if decide (tag = 4) then (if cmpLe then n0 else n1)
        else (if decide (n1 * (d0 : ℤ) < n0 * (d1 : ℤ)) then 1 else 0)
      let resDen : ℕ :=
        if decide (tag = 0) then normRatDen numAdd denProd
        else if decide (tag = 1) then normRatDen numSub denProd
        else if decide (tag = 2) then normRatDen (n0 * n1) denProd
        else if decide (tag = 3) then (if cmpLe then d1 else d0)
        else if decide (tag = 4) then (if cmpLe then d0 else d1) else 1
      st ++ [intToNatCode resNum, resDen, dNew]
    else st ++ [0, 1, cap + 1]
private lemma flatRatList_length (xs : List ℚ) : (flatRatList xs).length = 2 * xs.length := by
  induction xs with
  | nil => simp [flatRatList]
  | cons q xs ih => simp [flatRatList]; omega
private lemma flatRatList_getD (xs : List ℚ) (j : ℕ) (hj : j < xs.length) :
    (flatRatList xs).getD (2 * j) 0 = intToNatCode xs[j].num ∧
    (flatRatList xs).getD (2 * j + 1) 0 = xs[j].den := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons q xs ih =>
    cases j with
    | zero => simp [flatRatList]
    | succ j =>
      have hj' : j < xs.length := by simpa using hj
      have hsub := ih j hj'
      simp only [flatRatList, List.flatMap_cons, List.cons_append, List.nil_append,
        List.getElem_cons_succ] at hsub ⊢
      rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 by omega,
        show 2 * (j + 1) = 2 * j + 1 + 1 by omega]
      simpa only [List.getD_cons_succ] using hsub
private lemma flatBoundedWires_length (ws : List (ℚ × ℕ)) :
    (flatBoundedWires ws).length = 3 * ws.length := by
  induction ws with
  | nil => simp [flatBoundedWires]
  | cons w ws ih => simp [flatBoundedWires]; omega
private lemma flatBoundedWires_append (ws1 ws2 : List (ℚ × ℕ)) :
    flatBoundedWires (ws1 ++ ws2) = flatBoundedWires ws1 ++ flatBoundedWires ws2 := by
  simp [flatBoundedWires]
private lemma flatBoundedWires_getD (ws : List (ℚ × ℕ)) (idx : ℕ) :
    let w := ws.getD idx (0, 0)
    let st := flatBoundedWires ws
    let j := clampBinToUnary (st.length / 3) idx
    st.getD (3 * j) 0 = intToNatCode w.1.num ∧
    (if decide (st.getD (3 * j + 1) 0 = 0) then 1 else st.getD (3 * j + 1) 0) = w.1.den ∧
    st.getD (3 * j + 2) 0 = w.2 := by
  have hget_lt : ∀ (l : List (ℚ × ℕ)) (k : ℕ) (hk : k < l.length),
      (flatBoundedWires l).getD (3 * k) 0 = intToNatCode l[k].1.num ∧
      (flatBoundedWires l).getD (3 * k + 1) 0 = l[k].1.den ∧
      (flatBoundedWires l).getD (3 * k + 2) 0 = l[k].2 := by
    intro l; induction l with
    | nil => intro k hk; simp at hk
    | cons w l ih =>
      intro k hk; cases k with
      | zero => simp [flatBoundedWires]
      | succ k =>
        have hk' : k < l.length := by simpa using hk
        have hsub := ih k hk'
        simp only [flatBoundedWires, List.flatMap_cons, List.cons_append, List.nil_append,
          List.getElem_cons_succ] at hsub ⊢
        rw [show 3 * (k + 1) + 2 = 3 * k + 2 + 1 + 1 + 1 by omega,
          show 3 * (k + 1) + 1 = 3 * k + 1 + 1 + 1 + 1 by omega,
          show 3 * (k + 1) = 3 * k + 1 + 1 + 1 by omega]
        simpa only [List.getD_cons_succ] using hsub
  dsimp only
  rw [flatBoundedWires_length, show 3 * ws.length / 3 = ws.length by omega, clampBinToUnary_eq_min]
  by_cases hlt : idx < ws.length
  · rw [Nat.min_eq_left hlt.le]
    obtain ⟨h0, h1, h2⟩ := hget_lt ws idx hlt
    rw [h0, h1, h2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    have hpos : ws[idx].1.den ≠ 0 := ws[idx].1.pos.ne'; simp [hpos]
  · have hge : ws.length ≤ idx := Nat.le_of_not_lt hlt
    have hws : ws.getD idx (0, 0) = (0, 0) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]; rfl
    rw [Nat.min_eq_right hge, hws]
    have hlen : (flatBoundedWires ws).length = 3 * ws.length := flatBoundedWires_length ws
    have hg (r : ℕ) : (flatBoundedWires ws).getD (3 * ws.length + r) 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
    have hg0 := hg 0; simp only [add_zero] at hg0; rw [hg0, hg 1, hg 2]; simp
private lemma flatLinearGates_length (gs : List LinearArithRawGate) :
    (flatLinearGates gs).length = 5 * gs.length := by
  induction gs with
  | nil => simp [flatLinearGates]
  | cons g gs ih => simp [flatLinearGates]; omega
private lemma flatLinearGates_getD (gs : List LinearArithRawGate) (k : ℕ) (hk : k < gs.length) :
    (flatLinearGates gs).getD (5 * k) 0 = opTag gs[k].op ∧
    (flatLinearGates gs).getD (5 * k + 1) 0 = opNumCode gs[k].op ∧
    (flatLinearGates gs).getD (5 * k + 2) 0 = opDen gs[k].op ∧
    (flatLinearGates gs).getD (5 * k + 3) 0 = gs[k].arg0 ∧
    (flatLinearGates gs).getD (5 * k + 4) 0 = gs[k].arg1 := by
  induction gs generalizing k with
  | nil => simp at hk
  | cons g gs ih =>
    cases k with
    | zero => simp [flatLinearGates]
    | succ k =>
      have hk' : k < gs.length := by simpa using hk
      have hsub := ih k hk'
      simp only [flatLinearGates, List.flatMap_cons, List.cons_append, List.nil_append,
        List.getElem_cons_succ] at hsub ⊢
      have heq (r : ℕ) : 5 * (k + 1) + r = 5 * k + r + 1 + 1 + 1 + 1 + 1 := by omega
      rw [heq 4, heq 3, heq 2, heq 1, show 5 * (k + 1) = 5 * k + 1 + 1 + 1 + 1 + 1 by omega]
      simpa only [List.getD_cons_succ] using hsub
private lemma evalWellBehavedFlatStep_eq (cap : ℕ) (gs : List LinearArithRawGate) (k : ℕ)
    (hk : k < gs.length) (tr : List (ℚ × ℕ)) :
    evalWellBehavedFlatStep cap (flatLinearGates gs) k (flatBoundedWires tr) =
      flatBoundedWires (evalBoundedStep cap tr gs[k]) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := flatLinearGates_getD gs k hk
  dsimp only [evalWellBehavedFlatStep, evalBoundedStep]
  rw [h0, h1, h2, h3, h4, flatBoundedWires_append]
  cases hop : gs[k].op with
  | const q =>
    simp [opTag, opNumCode, opDen, flatBoundedWires]
  | bin bop =>
    have htag6 : opTag (.bin bop) ≠ 6 := by cases bop <;> decide
    simp only [htag6, decide_false, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨ha0, ha1, ha2⟩ := flatBoundedWires_getD tr gs[k].arg0
    obtain ⟨hb0, hb1, hb2⟩ := flatBoundedWires_getD tr gs[k].arg1
    rw [ha0, ha1, ha2, hb0, hb1, hb2, natCodeToInt_intToNatCode, natCodeToInt_intToNatCode]
    set w0 := tr.getD gs[k].arg0 (0, 0); set w1 := tr.getD gs[k].arg1 (0, 0)
    have hdmax : (if decide (w0.2 ≤ w1.2) then w1.2 else w0.2) = Max.max w0.2 w1.2 := by
      by_cases h : w0.2 ≤ w1.2
      · simp [h]
      · simp [h, max_eq_left (Nat.le_of_not_le h)]
    have htag2 : decide (opTag (.bin bop) = 2) = decide (bop = .mul) := by cases bop <;> decide
    have hdnew : (if decide (opTag (.bin bop) = 2) then
        (if decide (w0.2 ≤ w1.2) then w1.2 else w0.2) + 1
      else if decide (w0.2 ≤ w1.2) then w1.2 else w0.2) =
      Max.max w0.2 w1.2 + if bop = .mul then 1 else 0 := by
      rw [hdmax, htag2]; cases bop <;> simp
    rw [hdnew]; set d := Max.max w0.2 w1.2 + if bop = .mul then 1 else 0
    by_cases hcap : d ≤ cap
    · simp only [decide_eq_true hcap, ↓reduceIte, flatBoundedWires, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
      have hden_pos : 0 < w0.1.den * w1.1.den := Nat.mul_pos w0.1.pos w1.1.pos
      cases bop with
      | add =>
        obtain ⟨hn, hd, _, _⟩ := normRat_eq_divInt (w0.1.num * w1.1.den + w1.1.num * w0.1.den)
          (w0.1.den * w1.1.den) hden_pos
        rw [← rat_add_eq_divInt w0.1 w1.1] at hn hd; simp [opTag, evalBinOpRat, hn, hd]
      | sub =>
        obtain ⟨hn, hd, _, _⟩ := normRat_eq_divInt (w0.1.num * w1.1.den - w1.1.num * w0.1.den)
          (w0.1.den * w1.1.den) hden_pos
        rw [← rat_sub_eq_divInt w0.1 w1.1] at hn hd; simp [opTag, evalBinOpRat, hn, hd]
      | mul =>
        obtain ⟨hn, hd, _, _⟩ := normRat_eq_divInt (w0.1.num * w1.1.num)
          (w0.1.den * w1.1.den) hden_pos
        rw [← rat_mul_eq_divInt w0.1 w1.1] at hn hd; simp [opTag, evalBinOpRat, hn, hd]
      | max =>
        have hle : decide (w0.1.num * (w1.1.den : ℤ) ≤ w1.1.num * (w0.1.den : ℤ)) =
            decide (w0.1 ≤ w1.1) := decide_eq_decide.mpr (rat_le_iff_cross w0.1 w1.1).symm
        by_cases hcmp : w0.1 ≤ w1.1 <;> simp [opTag, evalBinOpRat, hle, hcmp]
      | min =>
        have hle : decide (w0.1.num * (w1.1.den : ℤ) ≤ w1.1.num * (w0.1.den : ℤ)) =
            decide (w0.1 ≤ w1.1) := decide_eq_decide.mpr (rat_le_iff_cross w0.1 w1.1).symm
        by_cases hcmp : w0.1 ≤ w1.1 <;> simp [opTag, evalBinOpRat, hle, hcmp]
      | gt =>
        have hlt : decide (w1.1.num * (w0.1.den : ℤ) < w0.1.num * (w1.1.den : ℤ)) =
            decide (w1.1 < w0.1) := decide_eq_decide.mpr (rat_lt_iff_cross w1.1 w0.1).symm
        by_cases hcmp : w1.1 < w0.1 <;> simp [opTag, evalBinOpRat, hlt, hcmp]
    · simp [hcap, flatBoundedWires]
private lemma iterNatList_evalWellBehaved_eq (cap : ℕ) (x : List ℚ) (gs : List LinearArithRawGate) :
    ∀ k ≤ gs.length,
      iterNatList (fun q ↦ evalWellBehavedFlatStep cap (flatLinearGates gs) q.1.2 q.2)
        (fun _ ↦ flatBoundedWires (x.map fun q ↦ (q, 0))) () k =
      flatBoundedWires (evalBoundedCodeAux cap x (gs.take k)) := by
  intro k hk; induction k with
  | zero => rw [iterNatList_zero]; simp [evalBoundedCodeAux]
  | succ k ih =>
    have hklt : k < gs.length := hk; rw [iterNatList_succ, ih hklt.le]
    have htake : gs.take (k + 1) = gs.take k ++ [gs[k]] := List.take_succ_eq_append_getElem hklt
    have haux : evalBoundedCodeAux cap x (gs.take (k + 1)) =
        evalBoundedStep cap (evalBoundedCodeAux cap x (gs.take k)) gs[k] := by
      dsimp only [evalBoundedCodeAux]
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [haux]; exact evalWellBehavedFlatStep_eq cap gs k hklt _
private lemma evalBoundedCodeAux_wireBounded (c₀ : ℕ) (x : List ℚ) (gs : List LinearArithRawGate) :
    ∀ k ≤ gs.length,
      ∀ w ∈ evalBoundedCodeAux (mulDepthCap c₀ gs) x (gs.take k),
        WireBounded (commonDen x gs) (maxNumAbs x gs) (mulDepthCap c₀ gs) k w := by
  intro k hk; induction k with
  | zero =>
    intro w hw; simp only [List.take_zero, evalBoundedCodeAux, List.foldl_nil, List.mem_map] at hw
    obtain ⟨q, hq, rfl⟩ := hw
    have hqd : q.den ∣ commonDen x gs :=
      dvd_mul_of_dvd_left (List.dvd_prod (List.mem_map_of_mem hq)) _
    have hqn : q.num.natAbs ≤ maxNumAbs x gs :=
      (mem_le_foldr_max (List.mem_map_of_mem (f := fun r : ℚ ↦ r.num.natAbs) hq)).trans
        ((le_max_left _ _).trans (le_max_right 1 _))
    obtain ⟨z, hzv, hzb⟩ := rat_eq_over_commonDen (commonDen_pos x gs) hqd hqn
    exact Or.inl ⟨Nat.zero_le _, z, by simpa using hzv, by simpa using hzb⟩
  | succ k ih =>
    have hklt : k < gs.length := hk; have hg_mem : gs[k] ∈ gs := List.getElem_mem hklt
    have hcd : constDen gs[k].op ∣ commonDen x gs :=
      dvd_mul_of_dvd_right (List.dvd_prod (List.mem_map_of_mem hg_mem)) _
    have hcn : constNumAbs gs[k].op ≤ maxNumAbs x gs :=
      (mem_le_foldr_max (List.mem_map_of_mem (f := fun r : LinearArithRawGate ↦ constNumAbs r.op)
        hg_mem)).trans ((le_max_right _ _).trans (le_max_right 1 _))
    have htake : gs.take (k + 1) = gs.take k ++ [gs[k]] := List.take_succ_eq_append_getElem hklt
    intro w hw; have hstep : evalBoundedCodeAux (mulDepthCap c₀ gs) x (gs.take (k + 1)) =
        evalBoundedStep (mulDepthCap c₀ gs)
          (evalBoundedCodeAux (mulDepthCap c₀ gs) x (gs.take k)) gs[k] := by
      dsimp only [evalBoundedCodeAux]
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hstep] at hw
    exact wireBounded_step (commonDen_pos x gs) (maxNumAbs_pos x gs) hcd hcn (ih hklt.le) w hw
private lemma poly_normRatNum {fn : α → ℤ} {fd : α → ℕ}
    (hfn : ComputableInPolyTime ea encodeSignedBinaryInt fn)
    (hfd : ComputableInPolyTime ea encodeBinaryNat fd) :
    ComputableInPolyTime ea encodeSignedBinaryInt (fun x ↦ normRatNum (fn x) (fd x)) :=
  (hfn.prodMk ((((hfn.comp computableInPolyTime_natAbs_int).prodMk hfd).comp
    computableInPolyTime_extGcdG).comp computableInPolyTime_natCast_int)).comp
      computableInPolyTime_ediv_int
private lemma poly_normRatDen {fn : α → ℤ} {fd : α → ℕ}
    (hfn : ComputableInPolyTime ea encodeSignedBinaryInt fn)
    (hfd : ComputableInPolyTime ea encodeBinaryNat fd) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ normRatDen (fn x) (fd x)) :=
  (hfd.prodMk (((hfn.comp computableInPolyTime_natAbs_int).prodMk hfd).comp
    computableInPolyTime_extGcdG)).comp computableInPolyTime_div_nat_binary
private lemma poly_append3 {fstL : α → List ℕ} {fa fb fc : α → ℕ}
    (hfst : ComputableInPolyTime ea encodeBinaryNatList fstL)
    (hfa : ComputableInPolyTime ea encodeBinaryNat fa)
    (hfb : ComputableInPolyTime ea encodeBinaryNat fb)
    (hfc : ComputableInPolyTime ea encodeBinaryNat fc) :
    ComputableInPolyTime ea encodeBinaryNatList (fun x ↦ fstL x ++ [fa x, fb x, fc x]) :=
  (hfst.prodMk ((hfa.prodMk ((hfb.prodMk
    (hfc.comp computableInPolyTime_singleton_binNatList)).comp
      computableInPolyTime_cons_binNatList)).comp
      computableInPolyTime_cons_binNatList)).comp computableInPolyTime_append_binNatList
private lemma poly_evalWellBehavedFlatStep {γ γΓ : Type} [Finite γΓ] {ea : γ → List γΓ}
    {cap : γ → ℕ} {flatG : γ → List ℕ}
    (hcap : ComputableInPolyTime ea encodeBinaryNat cap)
    (hfg : ComputableInPolyTime ea encodeBinaryNatList flatG) :
    ComputableInPolyTime (encodeProdList (encodeProdList ea unaryUnit) encodeBinaryNatList)
      encodeBinaryNatList
      (fun q ↦ evalWellBehavedFlatStep (cap q.1.1) (flatG q.1.1) q.1.2 q.2) := by
  let encS := encodeProdList (encodeProdList ea unaryUnit) encodeBinaryNatList
  have haS : ComputableInPolyTime encS ea (fun q ↦ q.1.1) := pfst.comp pfst
  have hkS : ComputableInPolyTime encS unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hstS : ComputableInPolyTime encS encodeBinaryNatList Prod.snd := psnd
  have hcapS : ComputableInPolyTime encS encodeBinaryNat (fun q ↦ cap q.1.1) := haS.comp hcap
  have hfgS : ComputableInPolyTime encS encodeBinaryNatList (fun q ↦ flatG q.1.1) := haS.comp hfg
  have h5k := polyTime_mul (pconst 5) hkS; have htag := pgetNat hfgS h5k
  have hcNum := pgetNat hfgS (polyTime_add h5k (pconst 1))
  have hcDen := pgetNat hfgS (polyTime_add h5k (pconst 2))
  have hnWires := polyTime_div (hstS.comp computableInPolyTime_length_binNatList) (pconst 3)
  have h3a := polyTime_mul (pconst 3)
    (computableInPolyTime_clampBinToUnary hnWires (pgetNat hfgS (polyTime_add h5k (pconst 3))))
  have h3b := polyTime_mul (pconst 3)
    (computableInPolyTime_clampBinToUnary hnWires (pgetNat hfgS (polyTime_add h5k (pconst 4))))
  have hn0 := (pgetNat hstS h3a).comp computableInPolyTime_natCodeToInt
  have hd0r := pgetNat hstS (polyTime_add h3a (pconst 1))
  have hd0 := ((hd0r.prodMk (pconst 0)).comp computableInPolyTime_eq_nat_binary).ite (pconst 1) hd0r
  have hdep0 := pgetNat hstS (polyTime_add h3a (pconst 2))
  have hn1 := (pgetNat hstS h3b).comp computableInPolyTime_natCodeToInt
  have hd1r := pgetNat hstS (polyTime_add h3b (pconst 1))
  have hd1 := ((hd1r.prodMk (pconst 0)).comp computableInPolyTime_eq_nat_binary).ite (pconst 1) hd1r
  have hdep1 := pgetNat hstS (polyTime_add h3b (pconst 2))
  have hdMax := ((hdep0.prodMk hdep1).comp computableInPolyTime_le_nat_binary).ite hdep1 hdep0
  have htag2 := (htag.prodMk (pconst 2)).comp computableInPolyTime_eq_nat_binary
  have hdNew := htag2.ite ((hdMax.prodMk (pconst 1)).comp computableInPolyTime_add_nat_binary) hdMax
  have hokCap := (hdNew.prodMk hcapS).comp computableInPolyTime_le_nat_binary
  have hd0Z := hd0.comp computableInPolyTime_natCast_int
  have hd1Z := hd1.comp computableInPolyTime_natCast_int
  have hnumAdd := ((pmulI hn0 hd1Z).prodMk (pmulI hn1 hd0Z)).comp computableInPolyTime_add_int
  have hnumSub := ((pmulI hn0 hd1Z).prodMk (pmulI hn1 hd0Z)).comp computableInPolyTime_sub_int
  have hnumMul := pmulI hn0 hn1
  have hdenProd := (hd0.prodMk hd1).comp computableInPolyTime_mul_nat_binary
  have hcmpLe := ((pmulI hn0 hd1Z).prodMk (pmulI hn1 hd0Z)).comp computableInPolyTime_le_int
  have hcmpGt := ((pmulI hn1 hd0Z).prodMk (pmulI hn0 hd1Z)).comp computableInPolyTime_lt_int
  have htagEq (k : ℕ) := (htag.prodMk (pconst k)).comp computableInPolyTime_eq_nat_binary
  have hresNum :=
    (htagEq 0).ite (poly_normRatNum hnumAdd hdenProd)
      ((htagEq 1).ite (poly_normRatNum hnumSub hdenProd)
        (htag2.ite (poly_normRatNum hnumMul hdenProd)
          ((htagEq 3).ite (hcmpLe.ite hn1 hn0)
            ((htagEq 4).ite (hcmpLe.ite hn0 hn1) (hcmpGt.ite (pconst 1) (pconst 0))))))
  have hresDen :=
    (htagEq 0).ite (poly_normRatDen hnumAdd hdenProd)
      ((htagEq 1).ite (poly_normRatDen hnumSub hdenProd)
        (htag2.ite (poly_normRatDen hnumMul hdenProd)
          ((htagEq 3).ite (hcmpLe.ite hd1 hd0)
            ((htagEq 4).ite (hcmpLe.ite hd0 hd1) (pconst 1)))))
  have hconstBranch := poly_append3 hstS hcNum hcDen (pconst 0)
  have hbinOkBranch := poly_append3 hstS (hresNum.comp computableInPolyTime_intToNatCode)
    hresDen hdNew
  have hbinClampBranch := poly_append3 hstS (pconst 0) (pconst 1)
    ((hcapS.prodMk (pconst 1)).comp computableInPolyTime_add_nat_binary)
  exact ((htagEq 6).ite hconstBranch (hokCap.ite hbinOkBranch hbinClampBranch)).of_eq fun _ ↦ rfl
/-- **Polynomial-Time Gate-Trace Evaluation of Well-Behaved Rational Arithmetic Circuits**:
For any fixed `c₀ : ℕ`, `evalWellBehavedCode c₀` runs in deterministic polynomial time. -/
theorem computableInPolyTime_evalWellBehavedCode (c₀ : ℕ) {γ γΓ : Type} [Finite γΓ]
    {ea : γ → List γΓ} {x : γ → List ℚ} {gates : γ → List LinearArithRawGate}
    (hx : ComputableInPolyTime ea encRatList x)
    (hgates : ComputableInPolyTime ea encLinearArithGateList gates) :
    ComputableInPolyTime ea encBoundedWireList
      (fun a ↦ evalWellBehavedCode c₀ (x a) (gates a)) := by
  have hxL : ComputableInPolyTime ea encodeBinaryNatList (fun a ↦ flatRatList (x a)) :=
    pcast hx fun _ ↦ rfl
  have hgL : ComputableInPolyTime ea encodeBinaryNatList (fun a ↦ flatLinearGates (gates a)) :=
    pcast hgates fun _ ↦ rfl
  have hxCount : ComputableInPolyTime ea unaryUnit (fun a ↦ (x a).length) :=
    (polyTime_div (hxL.comp computableInPolyTime_length_binNatList) (pconst 2)).of_eq fun a ↦ by
      dsimp only [Function.comp_apply]; rw [flatRatList_length]; omega
  have hnumG : ComputableInPolyTime ea unaryUnit (fun a ↦ (gates a).length) :=
    (polyTime_div (hgL.comp computableInPolyTime_length_binNatList) (pconst 5)).of_eq fun a ↦ by
      dsimp only [Function.comp_apply]; rw [flatLinearGates_length]; omega
  have hcapU : ComputableInPolyTime ea unaryUnit (fun a ↦ mulDepthCap c₀ (gates a)) :=
    polyTime_mul (pconst c₀) (polyTime_add ((polyTime_add hnumG (pconst 1)).comp poly_log2_unary)
      (pconst 1))
  have hcapB : ComputableInPolyTime ea encodeBinaryNat (fun a ↦ mulDepthCap c₀ (gates a)) :=
    hcapU.comp computableInPolyTime_unary_to_binary
  have hinitEntry : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBinaryNat
      (fun q : γ × ℕ ↦
        if decide (q.2 % 3 = 0) then (flatRatList (x q.1)).getD (2 * (q.2 / 3)) 0
        else if decide (q.2 % 3 = 1) then (flatRatList (x q.1)).getD (2 * (q.2 / 3) + 1) 0
        else 0) :=
    (polyTime_eq (pmodU psnd (pconst 3)) (pconst 0)).ite
      (pgetNat (pfst.comp hxL) (polyTime_mul (pconst 2) (polyTime_div psnd (pconst 3))))
      ((polyTime_eq (pmodU psnd (pconst 3)) (pconst 1)).ite
        (pgetNat (pfst.comp hxL)
          (polyTime_add (polyTime_mul (pconst 2) (polyTime_div psnd (pconst 3))) (pconst 1)))
        (pconst 0))
  have hinit : ComputableInPolyTime ea encodeBinaryNatList
      (fun a ↦ flatBoundedWires ((x a).map fun q ↦ (q, 0))) :=
    (computableInPolyTime_build_binNatList (polyTime_mul (pconst 3) hxCount) hinitEntry).of_eq
      fun a ↦ by
        refine List.ext_getElem (by simp [flatBoundedWires_length]) fun i hi1 hi2 ↦ ?_
        have hi : i < 3 * (x a).length := by simpa using hi1
        simp only [List.getElem_map, List.getElem_range]
        have hj : i / 3 < (x a).length := by omega
        obtain ⟨h0, h1⟩ := flatRatList_getD (x a) (i / 3) hj
        have hfb : ∀ (l : List ℚ) (idx : ℕ) (hidx : idx < 3 * l.length),
            (flatBoundedWires (l.map fun q ↦ (q, 0)))[idx]'(by
                simp [flatBoundedWires_length]; omega) =
              if idx % 3 = 0 then intToNatCode (l[idx / 3]'(by omega)).num
              else if idx % 3 = 1 then (l[idx / 3]'(by omega)).den else 0 := by
          intro l; induction l with
          | nil => intro idx hidx; simp at hidx
          | cons q l ihl =>
            intro idx hidx; rcases idx with _ | _ | _ | idx'
            · simp [flatBoundedWires]
            · simp [flatBoundedWires]
            · simp [flatBoundedWires]
            · have hsub := ihl idx' (by simp at hidx; omega)
              simp only [List.map_cons, flatBoundedWires, List.flatMap_cons, List.cons_append,
                List.nil_append, List.getElem_cons_succ] at hsub ⊢
              rw [hsub]
              have hm : (idx' + 3) % 3 = idx' % 3 := by omega
              have hd : (idx' + 3) / 3 = idx' / 3 + 1 := by omega
              simp only [hm, hd, List.getElem_cons_succ]
        rw [hfb (x a) i hi, h0, h1]
        by_cases hmod0 : i % 3 = 0
        · simp [hmod0]
        · by_cases hmod1 : i % 3 = 1 <;> simp [hmod0, hmod1]
  have hstep := poly_evalWellBehavedFlatStep hcapB hgL
  obtain ⟨px, hpx⟩ := hxL.exists_output_length_poly
  obtain ⟨pg, hpg⟩ := hgL.exists_output_length_poly
  obtain ⟨pX, hpX⟩ := hxCount.exists_output_length_poly
  obtain ⟨pG, hpG⟩ := hnumG.exists_output_length_poly
  obtain ⟨pC, hpC⟩ := hcapU.exists_output_length_poly
  let pE : Polynomial ℕ := px + pg + pG + Polynomial.C 1
  let pK : Polynomial ℕ := (Polynomial.C 2 * (pG + Polynomial.C 1)) ^ c₀
  let S : Polynomial ℕ :=
    Polynomial.C 3 * (pX + pG) *
      (Polynomial.C 2 * (Polynomial.C 3 * (pE * pK) + pC + Polynomial.C 2) + Polynomial.C 2)
  let step := fun q : (γ × ℕ) × List ℕ ↦
    evalWellBehavedFlatStep (mulDepthCap c₀ (gates q.1.1))
      (flatLinearGates (gates q.1.1)) q.1.2 q.2
  let init := fun a : γ ↦ flatBoundedWires ((x a).map fun q ↦ (q, 0))
  have hiter_eq : ∀ a n, iterNatList step init a n =
      iterNatList (fun q ↦ evalWellBehavedFlatStep (mulDepthCap c₀ (gates a))
        (flatLinearGates (gates a)) q.1.2 q.2) (fun _ ↦ init a) () n := fun a n ↦ by
    induction n with
    | zero => rw [iterNatList_zero, iterNatList_zero]
    | succ n ihn => rw [iterNatList_succ, iterNatList_succ, ihn]
  have hiter : ComputableInPolyTime ea encodeBinaryNatList
      (fun a ↦ iterNatList step init a (gates a).length) := by
    refine computableInPolyTime_iterate_natList hnumG hinit hstep S fun a j hj ↦ ?_
    rw [hiter_eq a j, iterNatList_evalWellBehaved_eq _ (x a) (gates a) j hj]
    set tr := evalBoundedCodeAux (mulDepthCap c₀ (gates a)) (x a) ((gates a).take j)
    set E := (encRatList (x a)).length + (encLinearArithGateList (gates a)).length +
      (gates a).length + 1
    set K := (2 * ((gates a).length + 1)) ^ c₀; set cap := mulDepthCap c₀ (gates a)
    have hD_le : commonDen (x a) (gates a) ≤ 2 ^ E := by
      calc commonDen (x a) (gates a)
          ≤ 2 ^ (encRatList (x a)).length * 2 ^ (encLinearArithGateList (gates a)).length :=
            Nat.mul_le_mul (prod_den_le_two_pow_encRatList (x a))
              (prod_constDen_le_two_pow_encGates (gates a))
        _ = 2 ^ ((encRatList (x a)).length + (encLinearArithGateList (gates a)).length) :=
            (pow_add 2 _ _).symm
        _ ≤ 2 ^ E := Nat.pow_le_pow_right (by omega) (by dsimp [E]; omega)
    have hM_le : maxNumAbs (x a) (gates a) ≤ 2 ^ E :=
      (maxNumAbs_le_two_pow (x a) (gates a)).trans
        (Nat.pow_le_pow_right (by omega) (by dsimp [E]; omega))
    have ht_le : j ≤ E := hj.trans (by dsimp [E]; omega)
    have hK_le : 2 ^ cap ≤ K := by
      dsimp [cap, mulDepthCap, K]; rw [Nat.mul_comm c₀, pow_mul]
      refine Nat.pow_le_pow_left ?_ c₀; rw [pow_succ, mul_comm]
      exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
    have hmem_bd : ∀ m ∈ flatBoundedWires tr, m ≤ 2 ^ (3 * (E * K) + cap + 2) - 1 := by
      intro m hm; obtain ⟨w, hw, hwm⟩ := List.mem_flatMap.mp hm
      have hwb := evalBoundedCodeAux_wireBounded c₀ (x a) (gates a) j hj w hw
      have hlt := flatBoundedWires_entry_bound (commonDen_pos (x a) (gates a))
        hD_le hM_le ht_le hK_le hwb m hwm
      omega
    have hlen_tr : tr.length ≤ (x a).length + (gates a).length := by
      dsimp only [tr]; rw [evalBoundedCodeAux_length, List.length_take]; omega
    have hlen_bit : (encodeBinaryNat (2 ^ (3 * (E * K) + cap + 2) - 1)).length ≤
        3 * (E * K) + cap + 2 :=
      length_encodeBinaryNat_le_of_lt_two_pow _ _ (Nat.sub_lt (Nat.two_pow_pos _) (by decide))
    refine (length_encodeBinaryNatList_le_of_forall_le _ _ hmem_bd).trans ?_
    rw [flatBoundedWires_length]
    have hpx_le : (encRatList (x a)).length ≤ px.eval (ea a).length := hpx a
    have hpg_le : (encLinearArithGateList (gates a)).length ≤ pg.eval (ea a).length := hpg a
    have hpX_le : (x a).length ≤ pX.eval (ea a).length := by simpa using hpX a
    have hpG_le : (gates a).length ≤ pG.eval (ea a).length := by simpa using hpG a
    have hpC_le : cap ≤ pC.eval (ea a).length := by simpa using hpC a
    have hE_le : E ≤ pE.eval (ea a).length := by
      simp only [pE, Polynomial.eval_add, Polynomial.eval_C]; dsimp [E]; omega
    have hK_le' : K ≤ pK.eval (ea a).length := by
      simp only [pK, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_C]
      exact Nat.pow_le_pow_left (by omega) c₀
    simp only [S, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C]
    exact Nat.mul_le_mul (by omega) (by have := Nat.mul_le_mul hE_le hK_le'; omega)
  exact pcast hiter fun a ↦ by
    dsimp only [encBoundedWireList, evalWellBehavedCode]; congr 1
    rw [hiter_eq a, iterNatList_evalWellBehaved_eq _ _ _ _ le_rfl, List.take_length]
/-- **Polynomial-Time Multi-Output Evaluation of Well-Behaved Rational Arithmetic Circuits**:
Evaluating all designated output wires via `evalWellBehavedOutputs c₀` is computable in polynomial
time. -/
theorem computableInPolyTime_evalWellBehavedOutputs (c₀ : ℕ) {γ γΓ : Type} [Finite γΓ]
    {ea : γ → List γΓ} {code : γ → LinearArithCode} {x : γ → List ℚ}
    (hcode : ComputableInPolyTime ea encLinearArithCode code)
    (hx : ComputableInPolyTime ea encRatList x) :
    ComputableInPolyTime ea encRatList (fun a ↦ evalWellBehavedOutputs c₀ (code a) (x a)) := by
  have htr : ComputableInPolyTime ea encodeBinaryNatList
      (fun a ↦ flatBoundedWires (evalWellBehavedCode c₀ (x a) (code a).1)) :=
    pcast (computableInPolyTime_evalWellBehavedCode c₀ hx (hcode.comp pfst)) fun _ ↦ rfl
  have houts : ComputableInPolyTime ea encodeBinaryNatList (fun a ↦ (code a).2) := hcode.comp psnd
  have houtLen := houts.comp computableInPolyTime_length_binNatList
  have htrCount := polyTime_div (htr.comp computableInPolyTime_length_binNatList) (pconst 3)
  have hidx := computableInPolyTime_clampBinToUnary (pfst.comp htrCount)
    (pgetNat (pfst.comp houts) (polyTime_div psnd (pconst 2)))
  have h3idx := polyTime_mul (pconst 3) hidx
  have hrawDen := pgetNat (pfst.comp htr) (polyTime_add h3idx (pconst 1))
  have hden := ((hrawDen.prodMk (pconst 0)).comp computableInPolyTime_eq_nat_binary).ite
    (pconst 1) hrawDen
  have hentry := (polyTime_eq (pmodU psnd (pconst 2)) (pconst 0)).ite
    (pgetNat (pfst.comp htr) h3idx) hden
  have hbuild := computableInPolyTime_build_binNatList (polyTime_mul (pconst 2) houtLen) hentry
  exact pcast hbuild fun a ↦ by
    dsimp only [encRatList, evalWellBehavedOutputs]; congr 1
    set tr := evalWellBehavedCode c₀ (x a) (code a).1
    refine List.ext_getElem (by simp [flatRatList_length]) fun i hi1 hi2 ↦ ?_
    have hi : i < 2 * (code a).2.length := by simpa using hi1
    simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
    have hj : i / 2 < (code a).2.length := by omega
    have hgeto : (code a).2.getD (i / 2) 0 = (code a).2[i / 2] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    rw [hgeto]; obtain ⟨h0, h1, _⟩ := flatBoundedWires_getD tr (code a).2[i / 2]
    have hfr : ∀ (l : List ℚ) (idx : ℕ) (hidx : idx < 2 * l.length),
        (flatRatList l)[idx]'(by simp [flatRatList_length]; omega) =
          if idx % 2 = 0 then intToNatCode (l[idx / 2]'(by omega)).num
          else (l[idx / 2]'(by omega)).den := by
      intro l; induction l with
      | nil => intro idx hidx; simp at hidx
      | cons q l ihl =>
        intro idx hidx; rcases idx with _ | _ | idx'
        · simp [flatRatList]
        · simp [flatRatList]
        · have hsub := ihl idx' (by simp at hidx; omega)
          simp only [flatRatList, List.flatMap_cons, List.cons_append, List.nil_append,
            List.getElem_cons_succ] at hsub ⊢
          rw [hsub]
          have hm : (idx' + 2) % 2 = idx' % 2 := by omega
          have hd : (idx' + 2) / 2 = idx' / 2 + 1 := by omega
          simp only [hm, hd, List.getElem_cons_succ]
    rw [hfr _ i (by simpa using hi)]; simp only [List.getElem_map]
    by_cases hmod : i % 2 = 0
    · simp only [hmod, decide_true, ↓reduceIte]; exact h0
    · simp only [hmod, decide_false, Bool.false_eq_true, ↓reduceIte]; exact h1
/-- **Uniform Polynomial-Time Evaluation of Typed Well-Behaved Rational Arithmetic Circuits**:
Given `(c, x)` encoded via `encodeProdList (encLinearArithCircuit m) encRatList`, evaluating
`evalWellBehavedOutputs c₀ c.2.code x` runs in deterministic polynomial time and returns
`List.ofFn (c.2.eval ratInterpretation xVec)` on every `c₀`-well-behaved circuit `c.2`. -/
theorem computableInPolyTime_evalWellBehavedCircuit (c₀ m : ℕ) :
    ComputableInPolyTime (encodeProdList (encLinearArithCircuit m) encRatList) encRatList
      (fun p : (Σ n, Circuit (linearArithSignature ℚ) n m) × List ℚ ↦
        evalWellBehavedOutputs c₀ p.1.2.code p.2) := by
  have hcode : ComputableInPolyTime (encodeProdList (encLinearArithCircuit m) encRatList)
      encLinearArithCode (fun p : (Σ n, Circuit (linearArithSignature ℚ) n m) × List ℚ ↦
        p.1.2.code) :=
    (pcast pfst (f := Prod.fst) (ec := encodeProdList unaryUnit encLinearArithCode)
      (g := fun p : (Σ n, Circuit (linearArithSignature ℚ) n m) × List ℚ ↦ (p.1.1, p.1.2.code))
      fun _ ↦ rfl).comp psnd
  exact computableInPolyTime_evalWellBehavedOutputs c₀ hcode psnd
end PolyTimeEval
-- Non-vacuity witness: `max(x^2, 1/2)` has `mulDepth = 1`, is `1`-well-behaved, and outputs `9/16`.
example :
    ∃ c : Circuit (linearArithSignature ℚ) 1 1,
      IsWellBehaved 1 c ∧
      evalWellBehavedOutputs 1 c.code [3 / 4] = [9 / 16] ∧
      c.eval realInterpretation (fun _ ↦ (3 / 4 : ℝ)) 0 = (9 / 16 : ℝ) := by
  let lines : ∀ k : Fin 3, Line (linearArithSignature ℚ) 1 k.val
    | ⟨0, _⟩ => ⟨.bin .mul, fun _ ↦ Wire.input 0⟩
    | ⟨1, _⟩ => ⟨.const (1 / 2), Fin.elim0⟩
    | ⟨2, _⟩ =>
      ⟨.bin .max,
        fun s ↦ if s = 0 then Wire.gate ⟨0, Nat.zero_lt_two⟩ else Wire.gate ⟨1, Nat.one_lt_two⟩⟩
  let c : Circuit (linearArithSignature ℚ) 1 1 := ⟨3, lines, fun _ ↦ Wire.gate ⟨2, by decide⟩⟩
  have hwb : IsWellBehaved 1 c := by
    let di := depthInterpretation (σ := linearArithSignature ℚ) LinearArithOp.mulCost
    have hd0 : c.gateValAux di (fun _ ↦ 0) 0 (by decide) = 1 := by
      rw [Circuit.gateValAux_eq]
      simp [c, lines, di, depthInterpretation, Fin.foldl_succ, Circuit.trace]
    have hd1 : c.gateValAux di (fun _ ↦ 0) 1 (by decide) = 0 := by
      rw [Circuit.gateValAux_eq]; simp [c, lines, di, depthInterpretation]
    have hd2 : c.gateValAux di (fun _ ↦ 0) 2 (by decide) = 1 := by
      rw [Circuit.gateValAux_eq]
      simp only [c, lines, di, depthInterpretation, LinearArithOp.arity, Fin.foldl_succ,
        Fin.foldl_zero, LinearArithOp.mulCost_max, add_zero, ↓reduceIte, Fin.succ_zero_eq_one,
        show (1 : Fin 2) ≠ 0 by decide]
      change Max.max (Max.max 0 (c.gateValAux di (fun _ ↦ 0) 0 (by decide)))
        (c.gateValAux di (fun _ ↦ 0) 1 (by decide)) = 1
      rw [hd0, hd1]; decide
    have hmul : mulDepth c = 1 := by
      dsimp only [mulDepth, Circuit.depthWith, Circuit.wireDepthWith, Fin.foldl_succ,
        Fin.foldl_zero]
      change Max.max 0 (c.gateValAux di (fun _ ↦ 0) 2 (by decide)) = 1; rw [hd2]; decide
    rw [IsWellBehaved, hmul]; change 1 ≤ 1 * (Nat.log 2 (3 + 1) + 1); omega
  let xRat : Fin 1 → ℚ := fun _ ↦ 3 / 4
  have hrat : c.eval ratInterpretation xRat 0 = 9 / 16 := by
    have he0 : c.gateValAux ratInterpretation xRat 0 (by decide) = 9 / 16 := by
      rw [Circuit.gateValAux_eq]; simp [c, lines, xRat, Circuit.trace]; norm_num
    have he1 : c.gateValAux ratInterpretation xRat 1 (by decide) = 1 / 2 := by
      rw [Circuit.gateValAux_eq]; simp [c, lines]
    change c.gateValAux ratInterpretation xRat 2 (by decide) = 9 / 16
    rw [Circuit.gateValAux_eq]
    change Max.max (c.gateValAux ratInterpretation xRat 0 (by decide))
      (c.gateValAux ratInterpretation xRat 1 (by decide)) = 9 / 16
    rw [he0, he1]; norm_num
  refine ⟨c, hwb, ?_, ?_⟩
  · have heq := evalWellBehavedOutputs_eq_of_isWellBehaved hwb xRat
    rw [show List.ofFn xRat = [3 / 4] from rfl] at heq; rw [heq]; simp [List.ofFn_succ, hrat]
  · rw [show (fun _ : Fin 1 ↦ (3 / 4 : ℝ)) = fun i ↦ (xRat i : ℝ) by ext; simp [xRat],
      eval_realInterpretation_ratCast c xRat 0, hrat]; norm_num
end PaperLib.WellBehavedArithmetic
