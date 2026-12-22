/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Relative Hamming Distance, Arithmetic-Circuit Linear Encodings, and Relaxed Local Decoders

Under standard Lean axioms, this module develops the coding-theoretic primitives underlying
sublinear proof verification and local witness recovery:

1. **Relative Hamming distance and unique decoding**: normalized Hamming distance
   `PaperLib.Coding.finRelHammingDist`, attained set distance `PaperLib.Coding.relHammingDistSet`,
   relative minimum distance `PaperLib.Coding.codeMinRelDist` and `PaperLib.Coding.encodingRelDist`,
   attainment of minimum distance on nonempty sets, and uniqueness of codewords within half the
   relative minimum distance (`PaperLib.Coding.eq_of_relHammingDist_lt_half`).
2. **Arithmetic-circuit linear encodings and tensor product codes**:
   `PaperLib.Coding.LinearEncodableCode` bundles an injective `F`-linear encoding map
   `(Fin k → F) →ₗ[F] (Fin ℓ → F)` with a value-coupled arithmetic circuit over
   `PaperLib.Coding.arithSignature F` computing it. Given two such codes `E₁` and `E₂`,
   `PaperLib.Coding.LinearEncodableCode.tensor` constructs their tensor-product linear code of
   block length `ℓ₁ * ℓ₂`, proving circuit-size bound `m₁ * E₂.circuit.size + ℓ₂ * E₁.circuit.size`
   and relative-distance product lower bound `encodingRelDist E₁ * encodingRelDist E₂`.
3. **Relaxed local decoders**: bounded-query oracle decision trees `PaperLib.Coding.LocalQueryTree`
   and randomized relaxed local decoders `PaperLib.Coding.RelaxedLocalDecoder` (allowing explicit
   rejection `none = ⊥` on corrupted inputs while requiring exact recovery on valid codewords),
   together with completeness, decoding-error bounds, systematic decoders, and sharpness.

## Main definitions

* `PaperLib.Coding.finRelHammingDist`, `PaperLib.Coding.relHammingDistSet`: normalized Hamming
  distance between words and from a word to a set of words.
* `PaperLib.Coding.codeMinRelDist`, `PaperLib.Coding.encodingRelDist`: relative minimum distance
  of a code and of an encoding map.
* `PaperLib.Coding.LinearEncodableCode`: injective `F`-linear code coupled to an arithmetic circuit
  computing its encoding map.
* `PaperLib.Coding.LinearEncodableCode.tensor`, `PaperLib.Coding.LinearEncodableCode.padRestrict`:
  tensor-product and zero-padded restriction operations on `LinearEncodableCode`.
* `PaperLib.Coding.LocalQueryTree`, `PaperLib.Coding.RelaxedLocalDecoder`: bounded-query oracle
  decision trees and randomized multi-position relaxed local decoders.

## Main results

* `PaperLib.Coding.exists_mem_relHammingDistSet_eq`, `PaperLib.Coding.relHammingDistSet_le_of_mem`:
  attainment and lower-bound properties of `relHammingDistSet`.
* `PaperLib.Coding.eq_of_relHammingDist_lt_half`: uniqueness of codewords within half the relative
  minimum distance.
* `PaperLib.Coding.LinearEncodableCode.size_tensor_le`,
  `PaperLib.Coding.LinearEncodableCode.mul_le_encodingRelDist_tensor`: circuit-size and
  product-distance bounds for tensor-product linear codes.
* `PaperLib.Coding.LinearEncodableCode.exists_repetitionTwo`,
  `PaperLib.Coding.not_exists_linearEncodableCode_eval_ne`,
  `PaperLib.Coding.not_exists_linearEncodableCode_length_lt`: positive non-degenerate inhabitant
  and negative sharpness theorems for `LinearEncodableCode`.
* `PaperLib.Coding.RelaxedLocalDecoder.systematic`: zero-error relaxed local decoder for systematic
  encodings.

## References

* E. Ben-Sasson, O. Goldreich, P. Harsha, M. Sudan, and S. Vadhan, *Robust PCPs of proximity,
  shorter PCPs, and applications to coding*, SIAM Journal on Computing **36**(4) (2006), 889–974,
  `doi:10.1137/S0097539705446810`.
* J. Katz and L. Trevisan, *On the efficiency of local decoding procedures for error-correcting
  codes*, Proceedings of the 32nd Annual ACM Symposium on Theory of Computing (STOC 2000), 80–86,
  `doi:10.1145/335305.335315`.
* D. A. Spielman, *Linear-time encodable and decodable error-correcting codes*, IEEE Transactions
  on Information Theory **42**(6) (1996), 1723–1731, `doi:10.1109/18.556668`.

## Tags

coding theory, relative Hamming distance, tensor codes, arithmetic circuits, relaxed local decoding
-/

public section

namespace PaperLib.Coding

universe u v

/-! ### 0. Straight-Line Arithmetic Circuits and Composition -/

section Circuits

/-- An algebraic gate signature with operation symbols and finite arities. -/
structure Signature where
  /-- Gate operation symbols. -/
  Op : Type u
  /-- Arity of each gate operation. -/
  arity : Op → ℕ

/-- Semantic interpretation of a gate signature `σ` over a carrier type `U`. -/
abbrev Interpretation (σ : Signature.{u}) (U : Type v) : Type (max u v) :=
  (op : σ.Op) → (Fin (σ.arity op) → U) → U

/-- Arithmetic gate operations over a commutative semiring `F`: constants, addition, and
multiplication. -/
inductive ArithOp (F : Type u) where
  /-- Constant gate outputting `c : F`. -/
  | const (c : F)
  /-- Binary addition gate. -/
  | add
  /-- Binary multiplication gate. -/
  | mul

/-- Gate signature of arithmetic circuits over `F`. -/
abbrev arithSignature (F : Type u) : Signature.{u} where
  Op := ArithOp F
  arity
    | .const _ => 0
    | .add => 2
    | .mul => 2

/-- Standard evaluation semantics of `arithSignature F` over a commutative semiring `F`. -/
@[expose] def arithInterpretation (F : Type u) [CommSemiring F] :
    Interpretation (arithSignature F) F
  | .const c, _ => c
  | .add, v => v 0 + v 1
  | .mul, v => v 0 * v 1

/-- A wire referencing either one of `n` circuit inputs or one of `s` preceding gates. -/
inductive Wire (n s : ℕ) where
  /-- Input wire `i : Fin n`. -/
  | input (i : Fin n)
  /-- Internal gate wire `j : Fin s`. -/
  | gate (j : Fin s)

/-- Embed a wire from `s` gates into `s + d` gates. -/
@[expose] def Wire.castAdd {n s : ℕ} (d : ℕ) : Wire n s → Wire n (s + d)
  | .input i => .input i
  | .gate j => .gate (Fin.castAdd d j)

/-- Remap input wires along `f : Fin n → Fin n'`. -/
@[expose] def Wire.mapInputs {n n' s : ℕ} (f : Fin n → Fin n') : Wire n s → Wire n' s
  | .input i => .input (f i)
  | .gate j => .gate j

/-- Relocate a wire from a stage with `n₂` inputs and `s₂` gates after a prefix of `s₁` gates. -/
@[expose] def Wire.splice {n₁ n₂ s₁ s₂ : ℕ} (f : Fin n₂ → Wire n₁ s₁) :
    Wire n₂ s₂ → Wire n₁ (s₁ + s₂)
  | .input i => (f i).castAdd s₂
  | .gate j => .gate (Fin.natAdd s₁ j)

/-- A single gate of signature `σ` reading wires from `n` inputs and `s` preceding gates. -/
structure Gate (σ : Signature.{u}) (n s : ℕ) where
  /-- Operation applied by the gate. -/
  op : σ.Op
  /-- Input wires fed to the gate. -/
  args : Fin (σ.arity op) → Wire n s

/-- Straight-line gate program of size `s` on `n` inputs over signature `σ`. -/
inductive Program (σ : Signature.{u}) (n : ℕ) : ℕ → Type u where
  /-- Empty zero-gate program. -/
  | empty : Program σ n 0
  /-- Append a gate `g` after a size-`s` program `p`. -/
  | gate {s : ℕ} (p : Program σ n s) (g : Gate σ n s) : Program σ n (s + 1)

namespace Program

/-- Evaluate gate wire `j` of a straight-line program `p` under interpretation `I` and input `x`. -/
@[expose] def eval {σ : Signature.{u}} {U : Type*} (I : Interpretation σ U)
    {n : ℕ} (x : Fin n → U) : {s : ℕ} → Program σ n s → Fin s → U
  | _, .empty, j => j.elim0
  | _, .gate p g, j =>
    j.lastCases
      (I g.op fun k ↦ match g.args k with | .input i => x i | .gate l => p.eval I x l)
      (p.eval I x)

/-- Evaluate an arbitrary wire (input or gate) of `p` under interpretation `I` and input `x`. -/
@[expose] def trace {σ : Signature.{u}} {U : Type*} {n s : ℕ} (p : Program σ n s)
    (I : Interpretation σ U) (x : Fin n → U) : Wire n s → U
  | .input i => x i
  | .gate l => p.eval I x l

/-- Evaluating an input wire returns the corresponding input coordinate. -/
@[simp] theorem trace_input {σ : Signature.{u}} {U : Type*} {n s : ℕ} (p : Program σ n s)
    (I : Interpretation σ U) (x : Fin n → U) (i : Fin n) :
    p.trace I x (.input i) = x i := rfl

/-- Evaluating a gate wire delegates to `Program.eval`. -/
@[simp] theorem trace_gate {σ : Signature.{u}} {U : Type*} {n s : ℕ} (p : Program σ n s)
    (I : Interpretation σ U) (x : Fin n → U) (l : Fin s) :
    p.trace I x (.gate l) = p.eval I x l := rfl

/-- Evaluating the final gate of `p.gate g` applies `I g.op` to `p.trace I x ∘ g.args`. -/
@[simp] theorem eval_gate_last {σ : Signature.{u}} {U : Type*} {n s : ℕ}
    (p : Program σ n s) (g : Gate σ n s) (I : Interpretation σ U) (x : Fin n → U) :
    (p.gate g).eval I x (Fin.last s) = I g.op (fun k ↦ p.trace I x (g.args k)) := by
  simp only [eval, Fin.lastCases_last]
  congr 1

/-- Evaluating an earlier gate of `p.gate g` agrees with `p.eval`. -/
@[simp] theorem eval_gate_castSucc {σ : Signature.{u}} {U : Type*} {n s : ℕ}
    (p : Program σ n s) (g : Gate σ n s) (I : Interpretation σ U) (x : Fin n → U) (j : Fin s) :
    (p.gate g).eval I x j.castSucc = p.eval I x j := by
  simp [eval]

/-- Remap input wires of a program along `f : Fin n → Fin n'`. -/
@[expose] def mapInputs {σ : Signature.{u}} {n n' : ℕ} (f : Fin n → Fin n') :
    {s : ℕ} → Program σ n s → Program σ n' s
  | _, .empty => .empty
  | _, .gate p g => .gate (p.mapInputs f) ⟨g.op, fun k ↦ (g.args k).mapInputs f⟩

private theorem eval_mapInputs {σ : Signature.{u}} {U : Type*} (I : Interpretation σ U)
    {n n' : ℕ} (f : Fin n → Fin n') (x : Fin n' → U) :
    ∀ {s : ℕ} (p : Program σ n s) (j : Fin s),
      (p.mapInputs f).eval I x j = p.eval I (x ∘ f) j
  | _, .empty, j => j.elim0
  | _, .gate p g, j => by
    induction j using Fin.lastCases with
    | last =>
      rw [mapInputs, eval_gate_last, eval_gate_last]
      congr 1; funext k
      dsimp only
      cases g.args k with
      | input i => rfl
      | gate l => exact eval_mapInputs I f x p l
    | cast j₀ =>
      rw [mapInputs, eval_gate_castSucc, eval_gate_castSucc]
      exact eval_mapInputs I f x p j₀

/-- Splice program `p₂` after `p₁`, wiring inputs of `p₂` via `f : Fin n₂ → Wire n₁ s₁`. -/
@[expose] def concat {σ : Signature.{u}} {n₁ n₂ s₁ : ℕ} (p₁ : Program σ n₁ s₁)
    (f : Fin n₂ → Wire n₁ s₁) : {s₂ : ℕ} → Program σ n₂ s₂ → Program σ n₁ (s₁ + s₂)
  | _, .empty => p₁
  | _, .gate p₂ g => .gate (p₁.concat f p₂) ⟨g.op, fun k ↦ (g.args k).splice f⟩

private theorem eval_concat_castAdd {σ : Signature.{u}} {U : Type*} (I : Interpretation σ U)
    {n₁ n₂ s₁ : ℕ} (p₁ : Program σ n₁ s₁) (f : Fin n₂ → Wire n₁ s₁) (x : Fin n₁ → U) :
    ∀ {s₂ : ℕ} (p₂ : Program σ n₂ s₂) (j : Fin s₁),
      (p₁.concat f p₂).eval I x (Fin.castAdd s₂ j) = p₁.eval I x j
  | _, .empty, _ => rfl
  | s₂ + 1, .gate p₂ _, j => by
    have h : Fin.castAdd (s₂ + 1) j = (Fin.castAdd s₂ j).castSucc := by ext; simp
    rw [concat, h, eval_gate_castSucc]
    exact eval_concat_castAdd I p₁ f x p₂ j

private theorem trace_concat_castAdd {σ : Signature.{u}} {U : Type*} (I : Interpretation σ U)
    {n₁ n₂ s₁ s₂ : ℕ} (p₁ : Program σ n₁ s₁) (f : Fin n₂ → Wire n₁ s₁)
    (p₂ : Program σ n₂ s₂) (x : Fin n₁ → U) (w : Wire n₁ s₁) :
    (p₁.concat f p₂).trace I x (w.castAdd s₂) = p₁.trace I x w := by
  cases w with
  | input i => rfl
  | gate j => exact eval_concat_castAdd I p₁ f x p₂ j

private theorem eval_concat_natAdd {σ : Signature.{u}} {U : Type*} (I : Interpretation σ U)
    {n₁ n₂ s₁ : ℕ} (p₁ : Program σ n₁ s₁) (f : Fin n₂ → Wire n₁ s₁) (x : Fin n₁ → U) :
    ∀ {s₂ : ℕ} (p₂ : Program σ n₂ s₂) (j : Fin s₂),
      (p₁.concat f p₂).eval I x (Fin.natAdd s₁ j) =
        p₂.eval I (fun i ↦ p₁.trace I x (f i)) j
  | _, .empty, j => j.elim0
  | s₂ + 1, .gate p₂ g, j => by
    induction j using Fin.lastCases with
    | last =>
      have h : Fin.natAdd s₁ (Fin.last s₂) = Fin.last (s₁ + s₂) := by ext; simp
      rw [concat, h]
      erw [eval_gate_last, eval_gate_last]
      congr 1; funext k
      dsimp only
      cases g.args k with
      | input i => exact trace_concat_castAdd I p₁ f p₂ x (f i)
      | gate l => exact eval_concat_natAdd I p₁ f x p₂ l
    | cast j₀ =>
      have h : Fin.natAdd s₁ j₀.castSucc = (Fin.natAdd s₁ j₀).castSucc := by ext; simp
      rw [concat, h]
      erw [eval_gate_castSucc, eval_gate_castSucc]
      exact eval_concat_natAdd I p₁ f x p₂ j₀

private theorem trace_concat_splice {σ : Signature.{u}} {U : Type*} (I : Interpretation σ U)
    {n₁ n₂ s₁ s₂ : ℕ} (p₁ : Program σ n₁ s₁) (f : Fin n₂ → Wire n₁ s₁)
    (p₂ : Program σ n₂ s₂) (x : Fin n₁ → U) (w : Wire n₂ s₂) :
    (p₁.concat f p₂).trace I x (w.splice f) = p₂.trace I (fun i ↦ p₁.trace I x (f i)) w := by
  cases w with
  | input i => exact trace_concat_castAdd I p₁ f p₂ x (f i)
  | gate j => exact eval_concat_natAdd I p₁ f x p₂ j

end Program

/-- Multi-output straight-line circuit over signature `σ` with `n` inputs and `m` outputs. -/
structure Circuit (σ : Signature.{u}) (n m : ℕ) where
  /-- Number of internal gates. -/
  size : ℕ
  /-- Straight-line gate program. -/
  program : Program σ n size
  /-- Output wire selection. -/
  outputs : Fin m → Wire n size

namespace Circuit

/-- Evaluate circuit `c` under interpretation `I` on input vector `x`. -/
@[expose] def eval {σ : Signature.{u}} {U : Type*} {n m : ℕ} (c : Circuit σ n m)
    (I : Interpretation σ U) (x : Fin n → U) (o : Fin m) : U :=
  c.program.trace I x (c.outputs o)

/-- Zero-gate wiring circuit routing output `o` directly to input `f o`. -/
@[expose] def wiring (σ : Signature.{u}) {n m : ℕ} (f : Fin m → Fin n) : Circuit σ n m where
  size := 0
  program := .empty
  outputs o := .input (f o)

/-- Identity wiring circuit on `n` wires. -/
abbrev id (σ : Signature.{u}) (n : ℕ) : Circuit σ n n :=
  wiring σ _root_.id

/-- Size of a pure wiring circuit is `0`. -/
@[simp] theorem size_wiring {σ : Signature.{u}} {n m : ℕ} (f : Fin m → Fin n) :
    (wiring σ f).size = 0 := rfl

/-- Evaluation of a wiring circuit composes `x` with `f`. -/
@[simp] theorem eval_wiring {σ : Signature.{u}} {U : Type*} {n m : ℕ} (f : Fin m → Fin n)
    (I : Interpretation σ U) (x : Fin n → U) :
    (wiring σ f).eval I x = x ∘ f := rfl

/-- Reindex outputs of `c` via `f : Fin m' → Fin m`. -/
@[expose] def comapOutputs {σ : Signature.{u}} {n m m' : ℕ} (f : Fin m' → Fin m)
    (c : Circuit σ n m) : Circuit σ n m' where
  size := c.size
  program := c.program
  outputs := c.outputs ∘ f

/-- `comapOutputs` preserves circuit size. -/
@[simp] theorem comapOutputs_size {σ : Signature.{u}} {n m m' : ℕ} (f : Fin m' → Fin m)
    (c : Circuit σ n m) : (c.comapOutputs f).size = c.size := rfl

/-- Evaluation of `comapOutputs` composes `c.eval I x` with `f`. -/
@[simp] theorem eval_comapOutputs {σ : Signature.{u}} {U : Type*} {n m m' : ℕ}
    (f : Fin m' → Fin m) (c : Circuit σ n m) (I : Interpretation σ U) (x : Fin n → U) :
    (c.comapOutputs f).eval I x = c.eval I x ∘ f := rfl

/-- Reindex inputs of `c` along `f : Fin n → Fin n'`. -/
@[expose] def mapInputs {σ : Signature.{u}} {n n' m : ℕ} (c : Circuit σ n m)
    (f : Fin n → Fin n') : Circuit σ n' m where
  size := c.size
  program := c.program.mapInputs f
  outputs o := (c.outputs o).mapInputs f

/-- `mapInputs` preserves circuit size. -/
@[simp] theorem mapInputs_size {σ : Signature.{u}} {n n' m : ℕ} (c : Circuit σ n m)
    (f : Fin n → Fin n') : (c.mapInputs f).size = c.size := rfl

/-- Evaluation of `mapInputs` precomposes input `x` with `f`. -/
@[simp] theorem eval_mapInputs {σ : Signature.{u}} {U : Type*} {n n' m : ℕ}
    (c : Circuit σ n m) (f : Fin n → Fin n') (I : Interpretation σ U) (x : Fin n' → U) :
    (c.mapInputs f).eval I x = c.eval I (x ∘ f) := by
  funext o
  simp only [eval, mapInputs]
  cases c.outputs o with
  | input i => rfl
  | gate j => exact Program.eval_mapInputs I f x c.program j

/-- Parallel juxtaposition of two circuits sharing `n` inputs, yielding `m₁ + m₂` outputs. -/
@[expose] def append {σ : Signature.{u}} {n m₁ m₂ : ℕ} (c₁ : Circuit σ n m₁)
    (c₂ : Circuit σ n m₂) : Circuit σ n (m₁ + m₂) where
  size := c₁.size + c₂.size
  program := c₁.program.concat .input c₂.program
  outputs := Fin.append (fun o ↦ (c₁.outputs o).castAdd c₂.size)
    (fun o ↦ (c₂.outputs o).splice .input)

/-- Size of `c₁.append c₂` is `c₁.size + c₂.size`. -/
@[simp] theorem size_append {σ : Signature.{u}} {n m₁ m₂ : ℕ} (c₁ : Circuit σ n m₁)
    (c₂ : Circuit σ n m₂) : (c₁.append c₂).size = c₁.size + c₂.size := rfl

/-- Evaluation of `c₁.append c₂` appends the output vectors of `c₁` and `c₂`. -/
@[simp] theorem eval_append {σ : Signature.{u}} {U : Type*} {n m₁ m₂ : ℕ}
    (c₁ : Circuit σ n m₁) (c₂ : Circuit σ n m₂) (I : Interpretation σ U) (x : Fin n → U) :
    (c₁.append c₂).eval I x = Fin.append (c₁.eval I x) (c₂.eval I x) := by
  funext o
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) o
  · simp only [eval, append, Fin.append_left]
    exact Program.trace_concat_castAdd I c₁.program .input c₂.program x (c₁.outputs i)
  · simp only [eval, append, Fin.append_right]
    exact Program.trace_concat_splice I c₁.program .input c₂.program x (c₂.outputs j)

/-- Sequential composition `c₂ ∘ c₁` feeding the `k` outputs of `c₁` into `c₂`. -/
@[expose] def comp {σ : Signature.{u}} {n k m : ℕ} (c₂ : Circuit σ k m)
    (c₁ : Circuit σ n k) : Circuit σ n m where
  size := c₁.size + c₂.size
  program := c₁.program.concat c₁.outputs c₂.program
  outputs o := (c₂.outputs o).splice c₁.outputs

/-- Size of `c₂.comp c₁` is `c₁.size + c₂.size`. -/
@[simp] theorem size_comp {σ : Signature.{u}} {n k m : ℕ} (c₂ : Circuit σ k m)
    (c₁ : Circuit σ n k) : (c₂.comp c₁).size = c₁.size + c₂.size := rfl

/-- Evaluation of `c₂.comp c₁` composes the functions computed by `c₂` and `c₁`. -/
@[simp] theorem eval_comp {σ : Signature.{u}} {U : Type*} {n k m : ℕ}
    (c₂ : Circuit σ k m) (c₁ : Circuit σ n k) (I : Interpretation σ U) (x : Fin n → U) :
    (c₂.comp c₁).eval I x = c₂.eval I (c₁.eval I x) := by
  funext o
  exact Program.trace_concat_splice I c₁.program c₁.outputs c₂.program x (c₂.outputs o)

end Circuit

end Circuits

/-! ### 1. Relative Hamming Distance and Unique Decoding -/

section Distance

variable {ℓ : ℕ} {α : Type u} [DecidableEq α]

/-- Normalized relative Hamming distance `hammingDist u v / ℓ` between two words of length `ℓ`. -/
@[expose]
noncomputable def finRelHammingDist (u v : Fin ℓ → α) : ℝ :=
  (hammingDist u v : ℝ) / (ℓ : ℝ)

/-- Explicit ratio characterization of `finRelHammingDist u v`. -/
theorem finRelHammingDist_eq_div (u v : Fin ℓ → α) :
    finRelHammingDist u v = (hammingDist u v : ℝ) / (ℓ : ℝ) := rfl

/-- `finRelHammingDist` is nonnegative. -/
theorem finRelHammingDist_nonneg (u v : Fin ℓ → α) : 0 ≤ finRelHammingDist u v := by
  unfold finRelHammingDist
  positivity

/-- For `0 < ℓ`, `finRelHammingDist u v ≤ 1`. -/
theorem finRelHammingDist_le_one (hℓ : 0 < ℓ) (u v : Fin ℓ → α) : finRelHammingDist u v ≤ 1 := by
  unfold finRelHammingDist
  rw [div_le_one (by exact_mod_cast hℓ)]
  have hle : hammingDist u v ≤ Fintype.card (Fin ℓ) := hammingDist_le_card_fintype
  rw [Fintype.card_fin] at hle
  exact_mod_cast hle

/-- The relative Hamming distance from a word to itself is zero. -/
@[simp]
theorem finRelHammingDist_self (u : Fin ℓ → α) : finRelHammingDist u u = 0 := by
  simp [finRelHammingDist]

/-- `finRelHammingDist` is symmetric. -/
theorem finRelHammingDist_comm (u v : Fin ℓ → α) :
    finRelHammingDist u v = finRelHammingDist v u := by
  simp only [finRelHammingDist, hammingDist_comm]

/-- Triangle inequality for `finRelHammingDist`. -/
theorem finRelHammingDist_triangle (u v w : Fin ℓ → α) :
    finRelHammingDist u w ≤ finRelHammingDist u v + finRelHammingDist v w := by
  unfold finRelHammingDist
  rw [← add_div]
  gcongr
  exact_mod_cast hammingDist_triangle u v w

/-- For `0 < ℓ`, `finRelHammingDist u v = 0` iff `u = v`. -/
theorem finRelHammingDist_eq_zero_iff (hℓ : 0 < ℓ) {u v : Fin ℓ → α} :
    finRelHammingDist u v = 0 ↔ u = v := by
  unfold finRelHammingDist
  rw [div_eq_zero_iff]
  have hne : (ℓ : ℝ) ≠ 0 := by exact_mod_cast hℓ.ne'
  simp [hne, hammingDist_eq_zero]

/-- When `0 < ℓ` and `hammingDist u v = ℓ`, the relative Hamming distance is `1`. -/
theorem relHammingDist_eq_one_of_hammingDist_eq (hℓ : 0 < ℓ) {u v : Fin ℓ → α}
    (h : hammingDist u v = ℓ) : finRelHammingDist u v = 1 := by
  have hne : (ℓ : ℝ) ≠ 0 := by exact_mod_cast hℓ.ne'
  simp [finRelHammingDist, h, div_self hne]

/-- Upper bound on `finRelHammingDist u v` from an upper bound on `hammingDist u v`. -/
theorem relHammingDist_le_div_of_hammingDist_le {u v : Fin ℓ → α} {B : ℕ}
    (h : hammingDist u v ≤ B) : finRelHammingDist u v ≤ (B : ℝ) / (ℓ : ℝ) := by
  unfold finRelHammingDist
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

/-- Lower bound on `finRelHammingDist u v` from a lower bound on `hammingDist u v`. -/
theorem div_le_relHammingDist_of_le_hammingDist {u v : Fin ℓ → α} {B : ℕ}
    (h : B ≤ hammingDist u v) : (B : ℝ) / (ℓ : ℝ) ≤ finRelHammingDist u v := by
  unfold finRelHammingDist
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

private noncomputable def distNatFinset (u : Fin ℓ → α) (S : Set (Fin ℓ → α)) : Finset ℕ :=
  @Finset.filter ℕ (fun d ↦ ∃ v ∈ S, hammingDist u v = d)
    (fun _ ↦ Classical.propDecidable _) (Finset.Iic ℓ)

private lemma mem_distNatFinset_iff {u : Fin ℓ → α} {S : Set (Fin ℓ → α)} {d : ℕ} :
    d ∈ distNatFinset u S ↔ ∃ v ∈ S, hammingDist u v = d := by
  rw [distNatFinset, @Finset.mem_filter]
  simp only [Finset.mem_Iic]
  refine ⟨fun h ↦ h.2, fun ⟨v, hv, hd⟩ ↦ ⟨?_, v, hv, hd⟩⟩
  rw [← hd]
  simpa using (hammingDist_le_card_fintype (x := u) (y := v))

private lemma distNatFinset_nonempty_iff {u : Fin ℓ → α} {S : Set (Fin ℓ → α)} :
    (distNatFinset u S).Nonempty ↔ S.Nonempty := by
  constructor
  · rintro ⟨d, hd⟩
    obtain ⟨v, hv, -⟩ := mem_distNatFinset_iff.mp hd
    exact ⟨v, hv⟩
  · rintro ⟨v, hv⟩
    exact ⟨hammingDist u v, mem_distNatFinset_iff.mpr ⟨v, hv, rfl⟩⟩

/-- Relative Hamming distance from `u` to a subset `S ⊆ (Fin ℓ → α)`, equal to
`min_{v ∈ S} finRelHammingDist u v` when `S` is nonempty and `1` when `S` is empty. -/
noncomputable def relHammingDistSet (u : Fin ℓ → α) (S : Set (Fin ℓ → α)) : ℝ :=
  if h : (distNatFinset u S).Nonempty then
    (((distNatFinset u S).min' h : ℕ) : ℝ) / (ℓ : ℝ)
  else
    1

/-- The relative distance to the empty set is `1`. -/
@[simp]
theorem relHammingDistSet_empty (u : Fin ℓ → α) :
    relHammingDistSet u (∅ : Set (Fin ℓ → α)) = 1 := by
  have hempty : ¬ (distNatFinset u ∅).Nonempty := by
    rw [distNatFinset_nonempty_iff]
    exact Set.not_nonempty_empty
  simp [relHammingDistSet, hempty]

/-- When `S` is nonempty, the relative distance `relHammingDistSet u S` is attained by an element
of `S`. -/
theorem exists_mem_relHammingDistSet_eq {u : Fin ℓ → α} {S : Set (Fin ℓ → α)} (hS : S.Nonempty) :
    ∃ v ∈ S, finRelHammingDist u v = relHammingDistSet u S := by
  have hne : (distNatFinset u S).Nonempty := distNatFinset_nonempty_iff.mpr hS
  have hmem : (distNatFinset u S).min' hne ∈ distNatFinset u S := Finset.min'_mem _ hne
  obtain ⟨v, hv, hd⟩ := mem_distNatFinset_iff.mp hmem
  refine ⟨v, hv, ?_⟩
  simp [relHammingDistSet, hne, finRelHammingDist, hd]

/-- Every member `v ∈ S` has `relHammingDistSet u S ≤ finRelHammingDist u v`. -/
theorem relHammingDistSet_le_of_mem {u v : Fin ℓ → α} {S : Set (Fin ℓ → α)} (hv : v ∈ S) :
    relHammingDistSet u S ≤ finRelHammingDist u v := by
  have hne : (distNatFinset u S).Nonempty := distNatFinset_nonempty_iff.mpr ⟨v, hv⟩
  have hmem : hammingDist u v ∈ distNatFinset u S := mem_distNatFinset_iff.mpr ⟨v, hv, rfl⟩
  have hmin : (distNatFinset u S).min' hne ≤ hammingDist u v := Finset.min'_le _ _ hmem
  simp only [relHammingDistSet, hne, ↓reduceDIte, finRelHammingDist]
  gcongr

/-- If `u ∈ S`, then `relHammingDistSet u S = 0`. -/
theorem relHammingDistSet_eq_zero_of_mem {u : Fin ℓ → α} {S : Set (Fin ℓ → α)} (hu : u ∈ S) :
    relHammingDistSet u S = 0 := by
  refine le_antisymm ?_ ?_
  · simpa using relHammingDistSet_le_of_mem (u := u) hu
  · obtain ⟨v, _, hv⟩ := exists_mem_relHammingDistSet_eq ⟨u, hu⟩
    rw [← hv]
    exact finRelHammingDist_nonneg u v

/-- For `δ < 1`, `relHammingDistSet u S ≤ δ` iff `∃ v ∈ S, finRelHammingDist u v ≤ δ`. -/
theorem relHammingDistSet_le_iff {u : Fin ℓ → α} {S : Set (Fin ℓ → α)} {δ : ℝ} (hδ : δ < 1) :
    relHammingDistSet u S ≤ δ ↔ ∃ v ∈ S, finRelHammingDist u v ≤ δ := by
  constructor
  · intro hle
    by_cases hS : S.Nonempty
    · obtain ⟨v, hv, hveq⟩ := exists_mem_relHammingDistSet_eq hS
      exact ⟨v, hv, hveq.trans_le hle⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hS
      subst hS
      rw [relHammingDistSet_empty] at hle
      linarith
  · rintro ⟨v, hv, hle⟩
    exact (relHammingDistSet_le_of_mem hv).trans hle

private noncomputable def pairDistNatFinset (C : Set (Fin ℓ → α)) : Finset ℕ :=
  @Finset.filter ℕ (fun d ↦ ∃ c ∈ C, ∃ c' ∈ C, c ≠ c' ∧ hammingDist c c' = d)
    (fun _ ↦ Classical.propDecidable _) (Finset.Iic ℓ)

private lemma mem_pairDistNatFinset_iff {C : Set (Fin ℓ → α)} {d : ℕ} :
    d ∈ pairDistNatFinset C ↔ ∃ c ∈ C, ∃ c' ∈ C, c ≠ c' ∧ hammingDist c c' = d := by
  rw [pairDistNatFinset, @Finset.mem_filter]
  simp only [Finset.mem_Iic]
  refine ⟨fun h ↦ h.2, fun ⟨c, hc, c', hc', hne, hd⟩ ↦ ⟨?_, c, hc, c', hc', hne, hd⟩⟩
  rw [← hd]
  simpa using (hammingDist_le_card_fintype (x := c) (y := c'))

/-- Relative minimum distance of a code `C ⊆ (Fin ℓ → α)`: the minimum of `finRelHammingDist c c'`
over distinct codewords `c ≠ c'` in `C`, or `1` if `C` contains fewer than two codewords. -/
noncomputable def codeMinRelDist (C : Set (Fin ℓ → α)) : ℝ :=
  if h : (pairDistNatFinset C).Nonempty then
    (((pairDistNatFinset C).min' h : ℕ) : ℝ) / (ℓ : ℝ)
  else
    1

/-- Relative minimum distance of an encoding map `Enc : (Fin k → β) → (Fin ℓ → α)`, defined as
the relative distance of its image `Set.range Enc`. -/
@[expose]
noncomputable def encodingRelDist {k : ℕ} {β : Type v} (Enc : (Fin k → β) → (Fin ℓ → α)) : ℝ :=
  codeMinRelDist (Set.range Enc)

/-- Any two distinct codewords `c, c' ∈ C` with `0 < ℓ` satisfy
`codeMinRelDist C ≤ finRelHammingDist c c'`. -/
theorem codeMinRelDist_le_finRelHammingDist {C : Set (Fin ℓ → α)} {c c' : Fin ℓ → α}
    (hc : c ∈ C) (hc' : c' ∈ C) (hne : c ≠ c') :
    codeMinRelDist C ≤ finRelHammingDist c c' := by
  have hmem : hammingDist c c' ∈ pairDistNatFinset C :=
    mem_pairDistNatFinset_iff.mpr ⟨c, hc, c', hc', hne, rfl⟩
  have hnonempty : (pairDistNatFinset C).Nonempty := ⟨_, hmem⟩
  have hmin : (pairDistNatFinset C).min' hnonempty ≤ hammingDist c c' :=
    Finset.min'_le _ _ hmem
  simp only [codeMinRelDist, hnonempty, ↓reduceDIte, finRelHammingDist]
  gcongr

/-- `codeMinRelDist C` is nonnegative. -/
theorem codeMinRelDist_nonneg (C : Set (Fin ℓ → α)) : 0 ≤ codeMinRelDist C := by
  unfold codeMinRelDist
  split_ifs
  · positivity
  · norm_num

/-- If every pair of distinct codewords in `C` has relative Hamming distance at least `δ` (with
`δ ≤ 1`), then `δ ≤ codeMinRelDist C`. -/
theorem le_codeMinRelDist_of_forall {C : Set (Fin ℓ → α)} {δ : ℝ} (hδ : δ ≤ 1)
    (hpair : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → δ ≤ finRelHammingDist c c') :
    δ ≤ codeMinRelDist C := by
  unfold codeMinRelDist
  split_ifs with h
  · obtain ⟨c, hc, c', hc', hne, hd⟩ := mem_pairDistNatFinset_iff.mp (Finset.min'_mem _ h)
    rw [← hd]
    exact hpair c hc c' hc' hne
  · exact hδ

/-- For `0 < ℓ`, `codeMinRelDist C ≤ 1`. -/
theorem codeMinRelDist_le_one (hℓ : 0 < ℓ) (C : Set (Fin ℓ → α)) : codeMinRelDist C ≤ 1 := by
  unfold codeMinRelDist
  split_ifs with h
  · obtain ⟨c, _, c', _, _, hd⟩ := mem_pairDistNatFinset_iff.mp (Finset.min'_mem _ h)
    rw [← hd]
    exact finRelHammingDist_le_one hℓ c c'
  · exact le_rfl

/-- For an injective encoding `Enc` with `0 < ℓ`, `0 < encodingRelDist Enc`. -/
theorem encodingRelDist_pos {k : ℕ} {β : Type v} {Enc : (Fin k → β) → (Fin ℓ → α)}
    (hℓ : 0 < ℓ) : 0 < encodingRelDist Enc := by
  unfold encodingRelDist codeMinRelDist
  split_ifs with h
  · obtain ⟨c, _, c', _, hne, hd⟩ := mem_pairDistNatFinset_iff.mp (Finset.min'_mem _ h)
    have hpos : 0 < hammingDist c c' := hammingDist_pos.mpr hne
    rw [← hd]
    exact div_pos (by exact_mod_cast hpos) (by exact_mod_cast hℓ)
  · norm_num

/-- **Unique decoding within half the relative minimum distance**: if `Enc` is injective and a
word `π` lies within relative Hamming distance `δ₁` of `Enc w₁` and `δ₂` of `Enc w₂` with
`δ₁ + δ₂ < encodingRelDist Enc`, then `w₁ = w₂`. -/
theorem eq_of_relHammingDist_add_lt {k : ℕ} {β : Type v} {Enc : (Fin k → β) → (Fin ℓ → α)}
    (hinj : Function.Injective Enc) {π : Fin ℓ → α} {w₁ w₂ : Fin k → β} {δ₁ δ₂ : ℝ}
    (h₁ : finRelHammingDist π (Enc w₁) ≤ δ₁) (h₂ : finRelHammingDist π (Enc w₂) ≤ δ₂)
    (hsum : δ₁ + δ₂ < encodingRelDist Enc) : w₁ = w₂ := by
  by_contra hne
  have hne_cw : Enc w₁ ≠ Enc w₂ := fun hEq ↦ hne (hinj hEq)
  have hdist : encodingRelDist Enc ≤ finRelHammingDist (Enc w₁) (Enc w₂) :=
    codeMinRelDist_le_finRelHammingDist ⟨w₁, rfl⟩ ⟨w₂, rfl⟩ hne_cw
  have htri : finRelHammingDist (Enc w₁) (Enc w₂) ≤
      finRelHammingDist (Enc w₁) π + finRelHammingDist π (Enc w₂) :=
    finRelHammingDist_triangle (Enc w₁) π (Enc w₂)
  rw [finRelHammingDist_comm (Enc w₁) π] at htri
  linarith

/-- Specialization of `eq_of_relHammingDist_add_lt`: at most one message `w` has `Enc w` within
relative distance `δ < encodingRelDist Enc / 2` of `π`. -/
theorem eq_of_relHammingDist_lt_half {k : ℕ} {β : Type v} {Enc : (Fin k → β) → (Fin ℓ → α)}
    (hinj : Function.Injective Enc) {π : Fin ℓ → α} {w₁ w₂ : Fin k → β} {δ : ℝ}
    (hδ : δ < encodingRelDist Enc / 2)
    (h₁ : finRelHammingDist π (Enc w₁) ≤ δ) (h₂ : finRelHammingDist π (Enc w₂) ≤ δ) : w₁ = w₂ :=
  eq_of_relHammingDist_add_lt hinj h₁ h₂ (by linarith)

/-- Pullback monotonicity: precomposing `Enc` with an injective map `f` does not decrease
`encodingRelDist`. -/
theorem encodingRelDist_comp_ge {k₁ k₂ : ℕ} {β₁ β₂ : Type v}
    (Enc : (Fin k₂ → β₂) → (Fin ℓ → α)) (f : (Fin k₁ → β₁) → (Fin k₂ → β₂)) :
    encodingRelDist Enc ≤ encodingRelDist (Enc ∘ f) := by
  by_cases h : (pairDistNatFinset (Set.range (Enc ∘ f))).Nonempty
  · obtain ⟨c, ⟨x, rfl⟩, c', ⟨x', rfl⟩, hne, hd⟩ :=
      mem_pairDistNatFinset_iff.mp (Finset.min'_mem _ h)
    have hle : codeMinRelDist (Set.range Enc) ≤ finRelHammingDist (Enc (f x)) (Enc (f x')) :=
      codeMinRelDist_le_finRelHammingDist ⟨f x, rfl⟩ ⟨f x', rfl⟩ hne
    unfold encodingRelDist
    conv_rhs => unfold codeMinRelDist; simp only [h, ↓reduceDIte]
    rw [← hd]
    exact hle
  · unfold encodingRelDist
    conv_rhs => unfold codeMinRelDist; simp only [h, ↓reduceDIte]
    by_cases hℓ : 0 < ℓ
    · exact codeMinRelDist_le_one hℓ (Set.range Enc)
    · have h0 : ℓ = 0 := Nat.eq_zero_of_not_pos hℓ
      subst h0
      unfold codeMinRelDist
      split_ifs <;> norm_num

end Distance

/-! ### 2. Arithmetic-Circuit Linear Encodings and Tensor Product Codes -/

section LinearEncodable

/-- An injective `F`-linear encoding `(Fin k → F) →ₗ[F] (Fin ℓ → F)` value-coupled to an explicit
arithmetic circuit over `PaperLib.Coding.arithSignature F` that computes it. -/
@[ext]
structure LinearEncodableCode (F : Type u) [CommSemiring F] (k ℓ : ℕ) where
  /-- Underlying `F`-linear encoding map. -/
  encode : (Fin k → F) →ₗ[F] (Fin ℓ → F)
  /-- Injectivity of the linear encoding map. -/
  injective : Function.Injective encode
  /-- Arithmetic circuit over `F` computing `encode`. -/
  circuit : Circuit (arithSignature F) k ℓ
  /-- Exact functional coupling between `circuit` evaluation and `encode`. -/
  eval_circuit : ∀ x : Fin k → F, circuit.eval (arithInterpretation F) x = encode x

namespace LinearEncodableCode

section Basic

/-- Identity linear code on `Fin k → F` (`ℓ = k`, `0` gates, relative distance `1 / k` for
`k ≥ 1`). -/
@[expose]
def id (F : Type u) [CommSemiring F] (k : ℕ) : LinearEncodableCode F k k where
  encode := LinearMap.id
  injective := Function.injective_id
  circuit := Circuit.wiring (arithSignature F) _root_.id
  eval_circuit x := Circuit.eval_wiring _root_.id (arithInterpretation F) x

/-- The circuit of `LinearEncodableCode.id` has `0` gates. -/
@[simp]
theorem size_id {F : Type u} [CommSemiring F] (k : ℕ) : (id F k).circuit.size = 0 :=
  Circuit.size_wiring _root_.id

/-- The linear map of `LinearEncodableCode.id` is `LinearMap.id`. -/
@[simp]
theorem encode_id {F : Type u} [CommSemiring F] (k : ℕ) : (id F k).encode = LinearMap.id :=
  rfl

/-- Two-fold repetition code `(Fin k → F) →ₗ[F] (Fin (k + k) → F)` duplicating every message
symbol, computed by a `0`-gate pure wiring circuit. -/
def repetitionTwo (F : Type u) [CommSemiring F] (k : ℕ) : LinearEncodableCode F k (k + k) where
  encode :=
    { toFun := fun x ↦ Fin.append x x
      map_add' := fun x y ↦ by
        funext i
        refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
        · simp only [Fin.append_left, Pi.add_apply]
        · simp only [Fin.append_right, Pi.add_apply]
      map_smul' := fun c x ↦ by
        funext i
        refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
        · simp only [Fin.append_left, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        · simp only [Fin.append_right, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] }
  injective x y h := by
    funext j
    have hj := congrFun h (Fin.castAdd k j)
    simpa only [LinearMap.coe_mk, AddHom.coe_mk, Fin.append_left] using hj
  circuit := Circuit.wiring (arithSignature F) (Fin.addCases _root_.id _root_.id)
  eval_circuit x := by
    rw [Circuit.eval_wiring]
    funext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · simp only [Function.comp_apply, Fin.addCases_left, _root_.id, LinearMap.coe_mk,
        AddHom.coe_mk, Fin.append_left]
    · simp only [Function.comp_apply, Fin.addCases_right, _root_.id, LinearMap.coe_mk,
        AddHom.coe_mk, Fin.append_right]

/-- The circuit of `repetitionTwo` has `0` gates. -/
@[simp]
theorem size_repetitionTwo {F : Type u} [CommSemiring F] (k : ℕ) :
    (repetitionTwo F k).circuit.size = 0 :=
  Circuit.size_wiring _

/-- Non-degenerate positive inhabitant of `LinearEncodableCode`: for every `k ≥ 2` and commutative
semiring `F` with decidable equality, `repetitionTwo F k` has circuit-coupled injective encoding of
size `0` and positive relative distance at least `2 / (k + k) = 1 / k`. -/
theorem exists_repetitionTwo {F : Type u} [CommSemiring F] [DecidableEq F]
    {k : ℕ} (hk : 2 ≤ k) :
    ∃ E : LinearEncodableCode F k (k + k),
      E.circuit.size = 0 ∧ (1 : ℝ) / (k : ℝ) ≤ encodingRelDist E.encode := by
  refine ⟨repetitionTwo F k, size_repetitionTwo k, ?_⟩
  unfold encodingRelDist codeMinRelDist
  split_ifs with h
  · obtain ⟨c, ⟨x, rfl⟩, c', ⟨y, rfl⟩, hne, hd⟩ :=
      mem_pairDistNatFinset_iff.mp (Finset.min'_mem _ h)
    have hxy : x ≠ y := fun hEq ↦ hne (congrArg _ hEq)
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hxy
    have hcard : 2 ≤ hammingDist ((repetitionTwo F k).encode x) ((repetitionTwo F k).encode y) := by
      have hsub : ({Fin.castAdd k j₀, Fin.natAdd k j₀} : Finset (Fin (k + k))) ⊆
          Finset.univ.filter fun i ↦
            (repetitionTwo F k).encode x i ≠ (repetitionTwo F k).encode y i := by
        intro i hi
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · simpa only [repetitionTwo, LinearMap.coe_mk, AddHom.coe_mk, Fin.append_left] using hj₀
        · simpa only [repetitionTwo, LinearMap.coe_mk, AddHom.coe_mk, Fin.append_right] using hj₀
      have hne_idx : Fin.castAdd k j₀ ≠ Fin.natAdd k j₀ := by
        intro hEq
        have hv := congrArg Fin.val hEq
        simp at hv
        omega
      have hc2 : ({Fin.castAdd k j₀, Fin.natAdd k j₀} : Finset (Fin (k + k))).card = 2 :=
        Finset.card_pair hne_idx
      calc 2 = ({Fin.castAdd k j₀, Fin.natAdd k j₀} : Finset (Fin (k + k))).card := hc2.symm
        _ ≤ _ := Finset.card_le_card hsub
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have h2 : (2 : ℝ) ≤
        (((pairDistNatFinset (Set.range (repetitionTwo F k).encode)).min' h : ℕ) : ℝ) := by
      rw [← hd]
      exact_mod_cast hcard
    calc (1 : ℝ) / (k : ℝ) = 2 / ((k : ℝ) + (k : ℝ)) := by field_simp; ring
      _ ≤ (((pairDistNatFinset (Set.range (repetitionTwo F k).encode)).min' h : ℕ) : ℝ) /
            ((k + k : ℕ) : ℝ) := by
        rw [Nat.cast_add]
        exact div_le_div_of_nonneg_right h2 (by positivity)
  · have hk_pos : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    exact div_le_one_of_le₀ hk_pos (by positivity)

end Basic

section StackAndTensor

variable {F : Type u} [CommSemiring F]

/-- Stack `r` copies of a circuit `c : Circuit σ m ℓ` in parallel on `r * m` inputs, producing
`r * ℓ` outputs where block `i` runs `c` on input slice `i`. -/
private def stackCopies {σ : Signature.{u}} {m ℓ : ℕ} (c : Circuit σ m ℓ) :
    (r : ℕ) → Circuit σ (r * m) (r * ℓ)
  | 0 =>
    Circuit.comapOutputs (Fin.cast (Nat.zero_mul ℓ))
      (Circuit.wiring σ Fin.elim0)
  | r + 1 =>
    let left : Circuit σ ((r + 1) * m) (r * ℓ) :=
      (stackCopies c r).mapInputs fun idx ↦
        Fin.cast (by ring : r * m + m = (r + 1) * m) (Fin.castAdd m idx)
    let right : Circuit σ ((r + 1) * m) ℓ :=
      c.mapInputs fun idx ↦
        Fin.cast (by ring : r * m + m = (r + 1) * m) (Fin.natAdd (r * m) idx)
    (left.append right).comapOutputs (Fin.cast (by ring : (r + 1) * ℓ = r * ℓ + ℓ))

private lemma size_stackCopies {σ : Signature.{u}} {m ℓ : ℕ} (c : Circuit σ m ℓ) :
    ∀ r : ℕ, (stackCopies c r).size = r * c.size
  | 0 => by simp [stackCopies, Circuit.comapOutputs]
  | r + 1 => by
    simp only [stackCopies, Circuit.comapOutputs, Circuit.size_append, Circuit.mapInputs_size,
      size_stackCopies c r]
    ring

private lemma eval_stackCopies {σ : Signature.{u}} {U : Type*} (I : Interpretation σ U)
    {m ℓ : ℕ} (c : Circuit σ m ℓ) :
    ∀ (r : ℕ) (x : Fin (r * m) → U) (i : Fin r) (j : Fin ℓ),
      (stackCopies c r).eval I x (finProdFinEquiv (i, j)) =
        c.eval I (fun a ↦ x (finProdFinEquiv (i, a))) j
  | 0, _, i, _ => i.elim0
  | r + 1, x, i, j => by
    simp only [stackCopies, Circuit.eval_comapOutputs, Function.comp_apply, Circuit.eval_append,
      Circuit.eval_mapInputs]
    induction i using Fin.lastCases with
    | last =>
      have hidx : Fin.cast (by ring : (r + 1) * ℓ = r * ℓ + ℓ) (finProdFinEquiv (Fin.last r, j)) =
          Fin.natAdd (r * ℓ) j := by
        ext
        simp [finProdFinEquiv]
        ring
      rw [hidx, Fin.append_right]
      have hinp : (x ∘ fun idx : Fin m ↦ Fin.cast (by ring : r * m + m = (r + 1) * m)
            (Fin.natAdd (r * m) idx)) =
          (fun a : Fin m ↦ x (finProdFinEquiv (Fin.last r, a))) := by
        funext a
        simp only [Function.comp_apply]
        congr 1
        ext
        simp [finProdFinEquiv]
        ring
      exact congrFun (congrArg (c.eval I) hinp) j
    | cast i₀ =>
      have hidx : Fin.cast (by ring : (r + 1) * ℓ = r * ℓ + ℓ)
            (finProdFinEquiv (i₀.castSucc, j)) =
          Fin.castAdd ℓ (finProdFinEquiv (i₀, j)) := by
        ext
        simp [finProdFinEquiv]
      rw [hidx, Fin.append_left]
      have ih := eval_stackCopies I c r
        (x ∘ fun idx ↦ Fin.cast (by ring : r * m + m = (r + 1) * m) (Fin.castAdd m idx)) i₀ j
      refine ih.trans ?_
      have hinp : (fun a : Fin m ↦ (x ∘ fun idx ↦ Fin.cast (by ring : r * m + m = (r + 1) * m)
            (Fin.castAdd m idx)) (finProdFinEquiv (i₀, a))) =
          (fun a : Fin m ↦ x (finProdFinEquiv (i₀.castSucc, a))) := by
        funext a
        simp only [Function.comp_apply]
        congr 1
      exact congrFun (congrArg (c.eval I) hinp) j

/-- Transpose wiring on a flattened `a × b` array `Fin (a * b) → Fin (b * a)`. -/
private def transposeIdx (a b : ℕ) : Fin (a * b) → Fin (b * a) :=
  fun idx ↦
    let p := finProdFinEquiv.symm idx
    finProdFinEquiv (p.2, p.1)

end StackAndTensor

/-- Zero-padding linear map `(Fin k → F) →ₗ[F] (Fin M → F)` for `k ≤ M`. -/
@[expose]
def zeroPadLinear (F : Type u) [CommSemiring F] {k M : ℕ} (_hkM : k ≤ M) :
    (Fin k → F) →ₗ[F] (Fin M → F) where
  toFun x j := if hj : j.val < k then x ⟨j.val, hj⟩ else 0
  map_add' x y := by
    funext j
    by_cases hj : j.val < k <;> simp [hj]
  map_smul' c x := by
    funext j
    by_cases hj : j.val < k <;> simp [hj]

/-- Single-gate arithmetic circuit outputting the constant `0 : F`. -/
private def constZeroCircuit (F : Type u) [CommSemiring F] (k : ℕ) :
    Circuit (arithSignature F) k 1 where
  size := 1
  program := Program.empty.gate ⟨.const 0, Fin.elim0⟩
  outputs := fun _ ↦ Wire.gate (Fin.last 0)

section StackAndTensor

variable {F : Type u} [CommSemiring F]

/-- On indices `j < k`, `zeroPadLinear` returns the original coordinate `x ⟨j.val, hj⟩`. -/
theorem zeroPadLinear_apply_of_lt {k M : ℕ} (hkM : k ≤ M) (x : Fin k → F) (j : Fin M)
    (hj : j.val < k) :
    zeroPadLinear F hkM x j = x ⟨j.val, hj⟩ := by
  simp [zeroPadLinear, hj]

/-- On indices `k ≤ j`, `zeroPadLinear` returns `0`. -/
theorem zeroPadLinear_apply_of_ge {k M : ℕ} (hkM : k ≤ M) (x : Fin k → F) (j : Fin M)
    (hj : ¬ j.val < k) :
    zeroPadLinear F hkM x j = 0 := by
  simp [zeroPadLinear, hj]

/-- `zeroPadLinear` recovers `x` along `Fin.castLE hkM`. -/
@[simp]
theorem zeroPadLinear_castLE {k M : ℕ} (hkM : k ≤ M) (x : Fin k → F) (i : Fin k) :
    zeroPadLinear F hkM x (Fin.castLE hkM i) = x i := by
  simp [zeroPadLinear, i.isLt]

/-- `zeroPadLinear` is injective when `k ≤ M`. -/
theorem zeroPadLinear_injective {k M : ℕ} (hkM : k ≤ M) :
    Function.Injective (zeroPadLinear F hkM) := by
  intro x y h
  funext i
  have hval := congrFun h (Fin.castLE hkM i)
  simpa using hval

@[simp]
private lemma size_constZeroCircuit (k : ℕ) : (constZeroCircuit F k).size = 1 := rfl

@[simp]
private lemma eval_constZeroCircuit (k : ℕ) (x : Fin k → F) (i : Fin 1) :
    (constZeroCircuit F k).eval (arithInterpretation F) x i = 0 := by
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  change (Program.empty.gate ⟨ArithOp.const 0, Fin.elim0⟩).eval (arithInterpretation F) x
    (Fin.last 0) = 0
  rw [Program.eval_gate_last]
  rfl

/-- Restrict a `LinearEncodableCode F M ℓ` to message length `k ≤ M` by zero-padding the remaining
`M - k` inputs via at most `1` constant-zero gate. -/
def padRestrict {k M ℓ : ℕ} (hkM : k ≤ M) (E : LinearEncodableCode F M ℓ) :
    LinearEncodableCode F k ℓ where
  encode := E.encode.comp (zeroPadLinear F hkM)
  injective := E.injective.comp (zeroPadLinear_injective hkM)
  circuit :=
    let withZero : Circuit (arithSignature F) k (k + 1) :=
      (Circuit.id (arithSignature F) k).append (constZeroCircuit F k)
    let padSelect : Fin M → Fin (k + 1) := fun j ↦
      if hj : j.val < k then Fin.castAdd 1 ⟨j.val, hj⟩ else Fin.natAdd k 0
    E.circuit.comp (withZero.comapOutputs padSelect)
  eval_circuit x := by
    rw [Circuit.eval_comp, E.eval_circuit]
    simp only [LinearMap.comp_apply]
    congr 1
    funext j
    simp only [Circuit.eval_comapOutputs, Function.comp_apply, Circuit.eval_append]
    split_ifs with hj
    · simp only [Fin.append_left, Circuit.eval_wiring, Function.comp_apply, _root_.id,
        zeroPadLinear, LinearMap.coe_mk, AddHom.coe_mk, hj, ↓reduceDIte]
    · simp only [Fin.append_right, eval_constZeroCircuit, zeroPadLinear, LinearMap.coe_mk,
        AddHom.coe_mk, hj, ↓reduceDIte]

/-- The linear encoding map of `E.padRestrict hkM` is `E.encode.comp (zeroPadLinear F hkM)`. -/
theorem padRestrict_encode {k M ℓ : ℕ} (hkM : k ≤ M) (E : LinearEncodableCode F M ℓ) :
    (E.padRestrict hkM).encode = E.encode.comp (zeroPadLinear F hkM) := by
  unfold padRestrict
  rfl

/-- `padRestrict` adds at most `1` constant gate to `E.circuit.size`. -/
theorem size_padRestrict_le {k M ℓ : ℕ} (hkM : k ≤ M) (E : LinearEncodableCode F M ℓ) :
    (E.padRestrict hkM).circuit.size ≤ E.circuit.size + 1 := by
  simp only [padRestrict, Circuit.comapOutputs_size, Circuit.size_comp, Circuit.size_append,
    Circuit.size_wiring, size_constZeroCircuit, zero_add]
  omega

/-- `padRestrict` never decreases relative Hamming distance. -/
theorem encodingRelDist_le_padRestrict [DecidableEq F] {k M ℓ : ℕ} (hkM : k ≤ M)
    (E : LinearEncodableCode F M ℓ) :
    encodingRelDist E.encode ≤ encodingRelDist (E.padRestrict hkM).encode :=
  encodingRelDist_comp_ge E.encode (zeroPadLinear F hkM)

/-- **Tensor-product linear encodable code**: given `E₁ : LinearEncodableCode F m₁ ℓ₁` and
`E₂ : LinearEncodableCode F m₂ ℓ₂`, encodes an `m₁ × m₂` message first along rows by `E₂` and then
along columns by `E₁`, producing an injective linear code of block length `ℓ₁ * ℓ₂`. -/
def tensor {m₁ ℓ₁ m₂ ℓ₂ : ℕ} (E₁ : LinearEncodableCode F m₁ ℓ₁)
    (E₂ : LinearEncodableCode F m₂ ℓ₂) : LinearEncodableCode F (m₁ * m₂) (ℓ₁ * ℓ₂) where
  encode :=
    { toFun := fun u idx ↦
        E₁.encode (fun r ↦ E₂.encode (fun c ↦ u (finProdFinEquiv (r, c)))
          (finProdFinEquiv.symm idx).2) (finProdFinEquiv.symm idx).1
      map_add' := fun u v ↦ by
        funext idx
        simp only [Pi.add_apply]
        have hrow : (fun r ↦ E₂.encode (fun c ↦ u (finProdFinEquiv (r, c)) +
              v (finProdFinEquiv (r, c))) (finProdFinEquiv.symm idx).2) =
            (fun r ↦ E₂.encode (fun c ↦ u (finProdFinEquiv (r, c))) (finProdFinEquiv.symm idx).2) +
            (fun r ↦ E₂.encode (fun c ↦ v (finProdFinEquiv (r, c)))
              (finProdFinEquiv.symm idx).2) := by
          funext r
          change E₂.encode ((fun c ↦ u (finProdFinEquiv (r, c))) +
            (fun c ↦ v (finProdFinEquiv (r, c)))) _ = _
          rw [map_add]
          rfl
        rw [hrow, map_add]
        rfl
      map_smul' := fun a u ↦ by
        funext idx
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hrow : (fun r ↦ E₂.encode (fun c ↦ a * u (finProdFinEquiv (r, c)))
              (finProdFinEquiv.symm idx).2) =
            a • (fun r ↦ E₂.encode (fun c ↦ u (finProdFinEquiv (r, c)))
              (finProdFinEquiv.symm idx).2) := by
          funext r
          change E₂.encode (a • fun c ↦ u (finProdFinEquiv (r, c))) _ = _
          rw [map_smul]
          rfl
        rw [hrow, map_smul]
        rfl }
  injective u v h := by
    have hmid : ∀ (r : Fin m₁) (j : Fin ℓ₂),
        E₂.encode (fun c ↦ u (finProdFinEquiv (r, c))) j =
        E₂.encode (fun c ↦ v (finProdFinEquiv (r, c))) j := by
      intro r j
      have hcol : E₁.encode (fun r' ↦ E₂.encode (fun c ↦ u (finProdFinEquiv (r', c))) j) =
          E₁.encode (fun r' ↦ E₂.encode (fun c ↦ v (finProdFinEquiv (r', c))) j) := by
        funext i
        have hij := congrFun h (finProdFinEquiv (i, j))
        simpa only [LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply] using hij
      exact congrFun (E₁.injective hcol) r
    funext idx
    obtain ⟨⟨r, c⟩, rfl⟩ := finProdFinEquiv.surjective idx
    have hrow : E₂.encode (fun c' ↦ u (finProdFinEquiv (r, c'))) =
        E₂.encode (fun c' ↦ v (finProdFinEquiv (r, c'))) :=
      funext (hmid r)
    exact congrFun (E₂.injective hrow) c
  circuit :=
    let rowStage : Circuit (arithSignature F) (m₁ * m₂) (m₁ * ℓ₂) := stackCopies E₂.circuit m₁
    let colStage : Circuit (arithSignature F) (ℓ₂ * m₁) (ℓ₂ * ℓ₁) := stackCopies E₁.circuit ℓ₂
    ((colStage.mapInputs (transposeIdx ℓ₂ m₁)).comp rowStage).comapOutputs (transposeIdx ℓ₁ ℓ₂)
  eval_circuit u := by
    funext idx
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective idx
    simp only [Circuit.eval_comapOutputs, Function.comp_apply, Circuit.eval_comp,
      Circuit.eval_mapInputs, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply]
    have htr : transposeIdx ℓ₁ ℓ₂ (finProdFinEquiv (i, j)) = finProdFinEquiv (j, i) := by
      simp [transposeIdx]
    rw [htr, eval_stackCopies (arithInterpretation F) E₁.circuit ℓ₂ _ j i, E₁.eval_circuit]
    refine congrFun (congrArg E₁.encode (funext fun r ↦ ?_)) i
    have htr2 : transposeIdx ℓ₂ m₁ (finProdFinEquiv (j, r)) = finProdFinEquiv (r, j) := by
      simp [transposeIdx]
    simpa only [Function.comp_apply, htr2, E₂.eval_circuit] using
      eval_stackCopies (arithInterpretation F) E₂.circuit m₁ u r j

/-- The tensor-product circuit has size `ℓ₂ * E₁.circuit.size + m₁ * E₂.circuit.size`. -/
theorem size_tensor_le {m₁ ℓ₁ m₂ ℓ₂ : ℕ} (E₁ : LinearEncodableCode F m₁ ℓ₁)
    (E₂ : LinearEncodableCode F m₂ ℓ₂) :
    (E₁.tensor E₂).circuit.size ≤ m₁ * E₂.circuit.size + ℓ₂ * E₁.circuit.size := by
  simp only [tensor, Circuit.comapOutputs_size, Circuit.size_comp, Circuit.mapInputs_size,
    size_stackCopies]
  omega

/-- Entry `(i, j)` of the tensor product encoding `(E₁.tensor E₂).encode u` equals encoding column
`j` of the row-encoded matrix with `E₁`. -/
theorem tensor_encode_apply {m₁ ℓ₁ m₂ ℓ₂ : ℕ}
    (E₁ : LinearEncodableCode F m₁ ℓ₁) (E₂ : LinearEncodableCode F m₂ ℓ₂)
    (u : Fin (m₁ * m₂) → F) (i : Fin ℓ₁) (j : Fin ℓ₂) :
    (E₁.tensor E₂).encode u (finProdFinEquiv (i, j)) =
      E₁.encode (fun r ↦ E₂.encode (fun c ↦ u (finProdFinEquiv (r, c))) j) i := by
  simp only [tensor, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply]

/-- **Product relative-distance bound for tensor codes**: for `0 < ℓ₁` and `0 < ℓ₂`,
`encodingRelDist E₁.encode * encodingRelDist E₂.encode ≤ encodingRelDist (E₁.tensor E₂).encode`. -/
theorem mul_le_encodingRelDist_tensor [DecidableEq F] {m₁ ℓ₁ m₂ ℓ₂ : ℕ}
    (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂)
    (E₁ : LinearEncodableCode F m₁ ℓ₁) (E₂ : LinearEncodableCode F m₂ ℓ₂) :
    encodingRelDist E₁.encode * encodingRelDist E₂.encode ≤
      encodingRelDist (E₁.tensor E₂).encode := by
  conv_rhs => unfold encodingRelDist codeMinRelDist
  split_ifs with hT
  · obtain ⟨cw, ⟨u, rfl⟩, cw', ⟨v, rfl⟩, hne_cw, hd⟩ :=
      mem_pairDistNatFinset_iff.mp (Finset.min'_mem _ hT)
    have huv : u ≠ v := fun hEq ↦ hne_cw (congrArg _ hEq)
    obtain ⟨idx₀, hidx₀⟩ := Function.ne_iff.mp huv
    let r₀ : Fin m₁ := (finProdFinEquiv.symm idx₀).1
    let c₀ : Fin m₂ := (finProdFinEquiv.symm idx₀).2
    have hrow_ne : (fun c ↦ u (finProdFinEquiv (r₀, c))) ≠
        (fun c ↦ v (finProdFinEquiv (r₀, c))) := by
      intro hEq
      have hc := congrFun hEq c₀
      simp only [r₀, c₀, Prod.mk.eta, Equiv.apply_symm_apply] at hc
      exact hidx₀ hc
    let rowU := E₂.encode fun c ↦ u (finProdFinEquiv (r₀, c))
    let rowV := E₂.encode fun c ↦ v (finProdFinEquiv (r₀, c))
    have hrow_cw_ne : rowU ≠ rowV := fun hEq ↦ hrow_ne (E₂.injective hEq)
    have hδ₂ : encodingRelDist E₂.encode ≤ finRelHammingDist rowU rowV :=
      codeMinRelDist_le_finRelHammingDist ⟨_, rfl⟩ ⟨_, rfl⟩ hrow_cw_ne
    let badCols : Finset (Fin ℓ₂) := Finset.univ.filter fun j ↦ rowU j ≠ rowV j
    have hbad_card : badCols.card = hammingDist rowU rowV := rfl
    have hcol_dist : ∀ j ∈ badCols,
        encodingRelDist E₁.encode * (ℓ₁ : ℝ) ≤
          ((Finset.univ.filter fun i : Fin ℓ₁ ↦
            (E₁.tensor E₂).encode u (finProdFinEquiv (i, j)) ≠
            (E₁.tensor E₂).encode v (finProdFinEquiv (i, j))).card : ℝ) := by
      intro j hj
      have hj_ne : rowU j ≠ rowV j := (Finset.mem_filter.mp hj).2
      let colU : Fin m₁ → F := fun r ↦ E₂.encode (fun c ↦ u (finProdFinEquiv (r, c))) j
      let colV : Fin m₁ → F := fun r ↦ E₂.encode (fun c ↦ v (finProdFinEquiv (r, c))) j
      have hcol_ne : colU ≠ colV := fun hEq ↦ hj_ne (congrFun hEq r₀)
      have hcol_cw_ne : E₁.encode colU ≠ E₁.encode colV := fun hEq ↦ hcol_ne (E₁.injective hEq)
      have hδ₁ : encodingRelDist E₁.encode ≤ finRelHammingDist (E₁.encode colU) (E₁.encode colV) :=
        codeMinRelDist_le_finRelHammingDist ⟨colU, rfl⟩ ⟨colV, rfl⟩ hcol_cw_ne
      have hmul : encodingRelDist E₁.encode * (ℓ₁ : ℝ) ≤
          (hammingDist (E₁.encode colU) (E₁.encode colV) : ℝ) := by
        unfold finRelHammingDist at hδ₁
        rwa [le_div_iff₀ (by exact_mod_cast hℓ₁)] at hδ₁
      refine hmul.trans_eq ?_
      congr 1
      unfold hammingDist
      congr 1
      ext i
      simp only [tensor, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply, colU, colV]
    have htotal_nat : ∑ j ∈ badCols,
          (Finset.univ.filter fun i : Fin ℓ₁ ↦
            (E₁.tensor E₂).encode u (finProdFinEquiv (i, j)) ≠
            (E₁.tensor E₂).encode v (finProdFinEquiv (i, j))).card ≤
        hammingDist ((E₁.tensor E₂).encode u) ((E₁.tensor E₂).encode v) := by
      calc ∑ j ∈ badCols, _
          ≤ ∑ j : Fin ℓ₂, (Finset.univ.filter fun i : Fin ℓ₁ ↦
              (E₁.tensor E₂).encode u (finProdFinEquiv (i, j)) ≠
              (E₁.tensor E₂).encode v (finProdFinEquiv (i, j))).card :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        _ = ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin ℓ₁ × Fin ℓ₂ ↦
              (E₁.tensor E₂).encode u (finProdFinEquiv p) ≠
              (E₁.tensor E₂).encode v (finProdFinEquiv p)).card := by
            rw [Finset.card_filter, Finset.sum_product_right]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.card_filter]
        _ = hammingDist ((E₁.tensor E₂).encode u) ((E₁.tensor E₂).encode v) := by
            unfold hammingDist
            rw [Finset.card_filter, Finset.card_filter]
            exact Fintype.sum_equiv finProdFinEquiv _ _ fun _ ↦ rfl
    have hsum_real : (badCols.card : ℝ) * (encodingRelDist E₁.encode * (ℓ₁ : ℝ)) ≤
        (hammingDist ((E₁.tensor E₂).encode u) ((E₁.tensor E₂).encode v) : ℝ) := by
      calc (badCols.card : ℝ) * (encodingRelDist E₁.encode * (ℓ₁ : ℝ))
          = ∑ _j ∈ badCols, encodingRelDist E₁.encode * (ℓ₁ : ℝ) := by simp
        _ ≤ ∑ j ∈ badCols, ((Finset.univ.filter fun i : Fin ℓ₁ ↦
              (E₁.tensor E₂).encode u (finProdFinEquiv (i, j)) ≠
              (E₁.tensor E₂).encode v (finProdFinEquiv (i, j))).card : ℝ) :=
            Finset.sum_le_sum hcol_dist
        _ ≤ _ := by exact_mod_cast htotal_nat
    have hbad_real : encodingRelDist E₂.encode * (ℓ₂ : ℝ) ≤ (badCols.card : ℝ) := by
      rw [hbad_card]
      unfold finRelHammingDist at hδ₂
      rwa [le_div_iff₀ (by exact_mod_cast hℓ₂)] at hδ₂
    have hprod_le : (encodingRelDist E₁.encode * encodingRelDist E₂.encode) *
          ((ℓ₁ * ℓ₂ : ℕ) : ℝ) ≤
        (hammingDist ((E₁.tensor E₂).encode u) ((E₁.tensor E₂).encode v) : ℝ) := by
      have hnn₁ : 0 ≤ encodingRelDist E₁.encode * (ℓ₁ : ℝ) := by
        have := codeMinRelDist_nonneg (Set.range E₁.encode)
        unfold encodingRelDist
        positivity
      calc (encodingRelDist E₁.encode * encodingRelDist E₂.encode) * ((ℓ₁ * ℓ₂ : ℕ) : ℝ)
          = (encodingRelDist E₂.encode * (ℓ₂ : ℝ)) * (encodingRelDist E₁.encode * (ℓ₁ : ℝ)) := by
            push_cast; ring
        _ ≤ (badCols.card : ℝ) * (encodingRelDist E₁.encode * (ℓ₁ : ℝ)) :=
            mul_le_mul_of_nonneg_right hbad_real hnn₁
        _ ≤ _ := hsum_real
    rw [← hd]
    rw [le_div_iff₀ (by exact_mod_cast Nat.mul_pos hℓ₁ hℓ₂)]
    exact hprod_le
  · have h₁ : encodingRelDist E₁.encode ≤ 1 := codeMinRelDist_le_one hℓ₁ (Set.range E₁.encode)
    have h₂ : encodingRelDist E₂.encode ≤ 1 := codeMinRelDist_le_one hℓ₂ (Set.range E₂.encode)
    have hnn₂ : 0 ≤ encodingRelDist E₂.encode := codeMinRelDist_nonneg (Set.range E₂.encode)
    calc encodingRelDist E₁.encode * encodingRelDist E₂.encode
        ≤ 1 * 1 := mul_le_mul h₁ h₂ hnn₂ zero_le_one
      _ = 1 := mul_one 1

end StackAndTensor

end LinearEncodableCode

/-- **Negative sharpness theorem (value coupling)**: no `LinearEncodableCode` can carry an
arithmetic circuit whose evaluation disagrees with its linear map on any input. -/
theorem not_exists_linearEncodableCode_eval_ne {F : Type u} [CommSemiring F] {k ℓ : ℕ}
    (f : (Fin k → F) →ₗ[F] (Fin ℓ → F)) (c : Circuit (arithSignature F) k ℓ)
    (x₀ : Fin k → F) (hne : c.eval (arithInterpretation F) x₀ ≠ f x₀) :
    ¬ ∃ E : LinearEncodableCode F k ℓ, E.encode = f ∧ E.circuit = c := by
  rintro ⟨E, rfl, rfl⟩
  exact hne (E.eval_circuit x₀)

/-- **Negative sharpness theorem (pigeonhole dimension bound)**: over a finite nontrivial
commutative semiring `F`, no `LinearEncodableCode F k ℓ` exists when `ℓ < k`. -/
theorem not_exists_linearEncodableCode_length_lt {F : Type u} [CommSemiring F] [Finite F]
    [Nontrivial F] {k ℓ : ℕ} (hℓk : ℓ < k) :
    IsEmpty (LinearEncodableCode F k ℓ) := by
  cases nonempty_fintype F
  refine ⟨fun E ↦ ?_⟩
  have hcard := Fintype.card_le_of_injective E.encode E.injective
  simp only [Fintype.card_fun, Fintype.card_fin] at hcard
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  exact Nat.not_lt.mpr hcard (Nat.pow_lt_pow_right h1 hℓk)

end LinearEncodable

/-! ### 3. Bounded-Query Decision Trees and Relaxed Local Decoders -/

section RelaxedLocalDecoder

/-- Deterministic oracle query tree of depth at most `q` over codeword length `ℓ` and alphabet
`Alph`, returning a value in `Out`. -/
inductive LocalQueryTree (ℓ : ℕ) (Alph : Type u) (Out : Type v) : ℕ → Type (max u v) where
  /-- Return a result without further queries. -/
  | ret {q : ℕ} (val : Out) : LocalQueryTree ℓ Alph Out q
  /-- Query coordinate `idx` of the oracle string and branch on the symbol read. -/
  | query {q : ℕ} (idx : Fin ℓ) (next : Alph → LocalQueryTree ℓ Alph Out q) :
      LocalQueryTree ℓ Alph Out (q + 1)

namespace LocalQueryTree

/-- Evaluate a `LocalQueryTree` against an oracle string `π : Fin ℓ → Alph`. -/
@[expose]
def run {ℓ : ℕ} {Alph : Type u} {Out : Type v} (π : Fin ℓ → Alph) :
    {q : ℕ} → LocalQueryTree ℓ Alph Out q → Out
  | _, .ret val => val
  | _, .query idx next => (next (π idx)).run π

/-- Evaluating `.ret val` returns `val`. -/
@[simp]
theorem run_ret {ℓ q : ℕ} {Alph : Type u} {Out : Type v} (π : Fin ℓ → Alph) (val : Out) :
    (LocalQueryTree.ret val : LocalQueryTree ℓ Alph Out q).run π = val := rfl

/-- Evaluating `.query idx next` reads `π idx` and continues with `next (π idx)`. -/
@[simp]
theorem run_query {ℓ q : ℕ} {Alph : Type u} {Out : Type v} (π : Fin ℓ → Alph) (idx : Fin ℓ)
    (next : Alph → LocalQueryTree ℓ Alph Out q) :
    (LocalQueryTree.query idx next).run π = (next (π idx)).run π := rfl

/-- Number of oracle queries executed by `tree` on `π`. -/
def queriesMade {ℓ : ℕ} {Alph : Type u} {Out : Type v} (π : Fin ℓ → Alph) :
    {q : ℕ} → LocalQueryTree ℓ Alph Out q → ℕ
  | _, .ret _ => 0
  | _, .query idx next => (next (π idx)).queriesMade π + 1

/-- Every `LocalQueryTree ℓ Alph Out q` makes at most `q` queries on every oracle string `π`. -/
theorem queriesMade_le {ℓ : ℕ} {Alph : Type u} {Out : Type v} (π : Fin ℓ → Alph) :
    ∀ {q : ℕ} (tree : LocalQueryTree ℓ Alph Out q), tree.queriesMade π ≤ q
  | _, .ret _ => Nat.zero_le _
  | _, .query idx next => Nat.succ_le_succ (queriesMade_le π (next (π idx)))

/-- Read a list of coordinates `idxs : List (Fin ℓ)` sequentially, returning the list of symbols
read in `idxs.length` queries. -/
def readPositions {ℓ : ℕ} {Alph : Type u} :
    (idxs : List (Fin ℓ)) → LocalQueryTree ℓ Alph (List Alph) idxs.length
  | [] => .ret []
  | i :: is => .query i fun s ↦
      let rec mapTree {q : ℕ} (f : List Alph → List Alph) :
          LocalQueryTree ℓ Alph (List Alph) q → LocalQueryTree ℓ Alph (List Alph) q
        | .ret v => .ret (f v)
        | .query j nxt => .query j fun sym ↦ mapTree f (nxt sym)
      mapTree (fun rest ↦ s :: rest) (readPositions is)

end LocalQueryTree

/-- Restrict a message `w : Fin k → Γ` to a list of positions `I : List (Fin k)`. -/
@[expose]
def restrictPositions {k : ℕ} {Γ : Type u} (w : Fin k → Γ) (I : List (Fin k)) : List Γ :=
  I.map w

/-- Length of `restrictPositions w I` equals `I.length`. -/
@[simp]
theorem length_restrictPositions {k : ℕ} {Γ : Type u} (w : Fin k → Γ) (I : List (Fin k)) :
    (restrictPositions w I).length = I.length :=
  List.length_map _

/-- Naturality of `restrictPositions` along index remapping `f : Fin k₁ → Fin k₂`. -/
theorem restrictPositions_map {k₁ k₂ : ℕ} {Γ : Type u} (w : Fin k₂ → Γ) (f : Fin k₁ → Fin k₂)
    (I : List (Fin k₁)) :
    restrictPositions w (I.map f) = restrictPositions (w ∘ f) I :=
  List.map_map

/-- Accessing coordinate `idx` of `restrictPositions w I` evaluates `w` at `I[idx]`. -/
@[simp]
theorem getElem_restrictPositions {k : ℕ} {Γ : Type u} (w : Fin k → Γ) (I : List (Fin k))
    (idx : ℕ) (h : idx < (restrictPositions w I).length) :
    (restrictPositions w I)[idx]'h = w (I[idx]'(by simpa using h)) :=
  List.getElem_map _

/-- A **relaxed local decoder** for an encoding `Enc : (Fin k → Γ) → (Fin ℓ → Alph)` with query
bound `qDec : ℕ → ℕ` (parameterized by `|I|`): on any position list `I : List (Fin k)`, chooses a
probability mass function over `qDec I.length`-query decision trees outputting
`Option (List Γ)` (`none` representing explicit rejection `⊥`). -/
structure RelaxedLocalDecoder {k ℓ : ℕ} {Γ Alph : Type u}
    (_Enc : (Fin k → Γ) → (Fin ℓ → Alph)) (qDec : ℕ → ℕ) where
  /-- Randomized `qDec I.length`-query decision tree on position list `I`. -/
  decodeTree : (I : List (Fin k)) → PMF (LocalQueryTree ℓ Alph (Option (List Γ)) (qDec I.length))

namespace RelaxedLocalDecoder

variable {k ℓ : ℕ} {Γ Alph : Type u} {Enc : (Fin k → Γ) → (Fin ℓ → Alph)} {qDec : ℕ → ℕ}

/-- Output distribution of a `RelaxedLocalDecoder` on position list `I` and oracle word `π`. -/
@[expose]
noncomputable def runDist (D : RelaxedLocalDecoder Enc qDec) (I : List (Fin k))
    (π : Fin ℓ → Alph) : PMF (Option (List Γ)) :=
  (D.decodeTree I).map fun tree ↦ tree.run π

/-- **Perfect completeness** of a relaxed local decoder: on every valid codeword `Enc w` and every
position list `I`, `D` outputs `some (restrictPositions w I)` with probability `1`. -/
@[expose]
def PerfectCompleteness (D : RelaxedLocalDecoder Enc qDec) : Prop :=
  ∀ (w : Fin k → Γ) (I : List (Fin k)),
    D.runDist I (Enc w) (some (restrictPositions w I)) = 1

/-- **Decoding error** `εDec : ℝ → ℕ → ℝ` of a relaxed local decoder: for every proximity
parameter `δ ∈ (0, 1)`, position list `I`, message `w`, and `δ`-close corrupted word `π̃`, the
probability that `D` outputs a non-`⊥` value different from `restrictPositions w I` is at most
`εDec δ I.length`. -/
@[expose]
def HasDecodingError [DecidableEq Alph] (D : RelaxedLocalDecoder Enc qDec)
    (εDec : ℝ → ℕ → ℝ) : Prop :=
  ∀ (δ : ℝ), 0 < δ → δ < 1 →
    ∀ (I : List (Fin k)) (w : Fin k → Γ) (π : Fin ℓ → Alph),
      finRelHammingDist π (Enc w) ≤ δ →
      (D.runDist I π).toOuterMeasure {out | out ≠ some (restrictPositions w I) ∧ out ≠ none} ≤
        ENNReal.ofReal (εDec δ I.length)

private def mapTreeOut {ℓ q : ℕ} {Alph : Type u} {A B : Type v} (f : A → B) :
    LocalQueryTree ℓ Alph A q → LocalQueryTree ℓ Alph B q
  | .ret v => .ret (f v)
  | .query j nxt => .query j fun sym ↦ mapTreeOut f (nxt sym)

private lemma run_mapTreeOut {ℓ q : ℕ} {Alph : Type u} {A B : Type v} (f : A → B)
    (π : Fin ℓ → Alph) : ∀ (t : LocalQueryTree ℓ Alph A q), (mapTreeOut f t).run π = f (t.run π)
  | .ret _ => rfl
  | .query j nxt => run_mapTreeOut f π (nxt (π j))

private def readMappedPositions {ℓ : ℕ} {Alph : Type u} :
    (idxs : List (Fin ℓ)) → LocalQueryTree ℓ Alph (List Alph) idxs.length
  | [] => .ret []
  | i :: is => .query i fun s ↦ mapTreeOut (fun rest ↦ s :: rest) (readMappedPositions is)

private lemma run_readMappedPositions {ℓ : ℕ} {Alph : Type u} (π : Fin ℓ → Alph) :
    ∀ (idxs : List (Fin ℓ)), (readMappedPositions idxs).run π = idxs.map π
  | [] => rfl
  | i :: is => by
    simp [readMappedPositions, run_mapTreeOut, run_readMappedPositions π is]

/-- Systematic relaxed local decoder for any encoding `Enc : (Fin k → Γ) → (Fin ℓ → Γ)` with
systematic coordinate embedding `sysIdx : Fin k → Fin ℓ` satisfying `Enc w (sysIdx i) = w i`. -/
noncomputable def systematic {Enc : (Fin k → Γ) → (Fin ℓ → Γ)} (sysIdx : Fin k → Fin ℓ) :
    RelaxedLocalDecoder Enc _root_.id where
  decodeTree I :=
    have hlen : (I.map sysIdx).length = I.length := List.length_map _
    PMF.pure (hlen ▸ mapTreeOut some (readMappedPositions (I.map sysIdx)))

/-- The systematic relaxed local decoder achieves perfect completeness when
`∀ w i, Enc w (sysIdx i) = w i`. -/
theorem perfectCompleteness_systematic {Enc : (Fin k → Γ) → (Fin ℓ → Γ)}
    {sysIdx : Fin k → Fin ℓ} (hsys : ∀ (w : Fin k → Γ) (i : Fin k), Enc w (sysIdx i) = w i) :
    (systematic (Enc := Enc) sysIdx).PerfectCompleteness := by
  intro w I
  unfold systematic runDist
  rw [PMF.pure_map, PMF.pure_apply]
  have hrun : (let hlen : (I.map sysIdx).length = I.length := List.length_map _
      hlen ▸ mapTreeOut some (readMappedPositions (I.map sysIdx))).run (Enc w) =
      some (restrictPositions w I) := by
    have hlen : (I.map sysIdx).length = I.length := List.length_map _
    have hcast : ∀ {q₁ q₂ : ℕ} (hq : q₁ = q₂) (t : LocalQueryTree ℓ Γ (Option (List Γ)) q₁),
        (hq ▸ t).run (Enc w) = t.run (Enc w) := by
      rintro q₁ _ rfl t; rfl
    rw [hcast hlen, run_mapTreeOut, run_readMappedPositions, List.map_map]
    congr 1
    ext j a
    simp [restrictPositions, Function.comp_apply, hsys]
  simp [hrun]

end RelaxedLocalDecoder

end RelaxedLocalDecoder

end PaperLib.Coding
