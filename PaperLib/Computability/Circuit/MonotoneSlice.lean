module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Nat.Log
public import PaperLib.Computability.Circuit.CopyTree
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Monotone Circuit Complexity of Boolean Slice Functions (Berkowitz's Theorem)

A Boolean function `f : BitString n → Bool` is an `ℓ`-*slice function* if `f x = false` whenever
`BitString.weight x < ℓ` and `f x = true` whenever `ℓ < BitString.weight x`. Every slice function
is monotone. Berkowitz (1982) observed that on inputs of Hamming weight `ℓ`, each negated literal
`!(x i)` coincides with the monotone threshold predicate
`ℓ ≤ ∑ j ∈ Finset.univ.erase i, (x j).toNat` ("pseudo-complement"). Feeding these
pseudo-complements into Goldschlager's dual-rail translation (`Monotone.dualRail`,
doubling circuit size) and clamping the output with the monotone thresholds `ℓ ≤ weight x` and
`ℓ + 1 ≤ weight x` converts any De Morgan circuit into a monotone circuit on the `ℓ`-slice with
polynomial additive overhead.

Using simultaneous monotone prefix- and suffix-threshold dynamic programming via
`Synthesis`, we prove under standard Lean axioms:
* polynomial-size (`≤ 2 * n ^ 2 + 2`) monotone circuits for every unweighted threshold function;
* multi-output `ℓ`-slice monotonization of any De Morgan circuit `c : Circuit Boolean.signature n m`
  in size `≤ 2 * c.size + 6 * n ^ 2 + 6 * n + 2 * m + 6`; and
* Berkowitz's theorem `ecomplexity Monotone.interpretation (single g) ≤
  ↑(2 * complexity Boolean.interpretation (single g) + 12 * n ^ 2 * Nat.log 2 n)` for every
  `n : ℕ` and every slice function `g : BitString n → Bool`.

## Main definitions

* `PaperLib.BooleanSlice.IsSliceAt`: predicate that `f : BitString n → Bool` is an `ℓ`-slice
  function.
* `PaperLib.BooleanSlice.IsSlice`: predicate that `f : BitString n → Bool` is a slice function
  for some threshold `ℓ : ℕ`.
* `PaperLib.BooleanSlice.toSlice`: unique `ℓ`-slice function agreeing with `f` on weight `ℓ`.
* `PaperLib.BooleanSlice.sliceNeg`: unique `ℓ`-slice function agreeing with `!f` on weight `ℓ`.

## Main results

* `PaperLib.BooleanSlice.IsSliceAt.monotone`, `PaperLib.BooleanSlice.IsSlice.monotone`: every
  slice function is monotone.
* `PaperLib.BooleanSlice.exists_monotone_threshold_circuit`: every threshold function
  `x ↦ decide (ℓ ≤ weight x)` on `n` bits has a monotone circuit of size at most `2 * n ^ 2 + 2`.
* `PaperLib.BooleanSlice.exists_monotone_toSlice_of_circuit`: clamping every output of an
  `m`-output De Morgan circuit `c` to the `ℓ`-slice has a monotone circuit of size at most
  `2 * c.size + 6 * n ^ 2 + 6 * n + 2 * m + 6`.
* `PaperLib.BooleanSlice.berkowitz_monotone_complexity_le`: Berkowitz's inequality bounding the
  monotone circuit complexity of any slice function `g` on `n` bits by
  `2 * C(g) + 12 * n ^ 2 * Nat.log 2 n`.

## References

* S. J. Berkowitz, *On some relationships between monotone and non-monotone circuit complexity*,
  Technical Report, Department of Computer Science, University of Toronto, 1982.
* I. Wegener, *The Complexity of Boolean Functions*, Wiley–Teubner Series in Computer Science,
  1987, Section 6.10, Theorem 10.1. ISBN 978-0-471-91555-3.
* S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Algorithms and Combinatorics
  27, Springer, 2012, Chapter 9. doi:10.1007/978-3-642-24508-4.
-/

public section

namespace PaperLib.Circuits

/-- Evaluate a multi-output circuit on input `x`. -/
@[expose]
def Circuit.eval {S : Signature} {n m : ℕ} {α : Type*} (I : Interpretation S α)
    (c : Circuit S n m) (x : Fin n → α) : Fin m → α :=
  fun j ↦ c.program.trace I x (c.outputs j)

/-- Predicate asserting that circuit `c` computes `F` under `I`. -/
@[expose]
def Circuit.Computes {S : Signature} {n m : ℕ} {α : Type*} (c : Circuit S n m)
    (I : Interpretation S α) (F : (Fin n → α) → (Fin m → α)) : Prop :=
  ∀ x, c.eval I x = F x

/-- Map a wire of an inner program (`m` inputs, `g₂` gates) into an appended program whose
inner inputs are fed by `feed : Fin m → Wire n g₁`. -/
@[expose]
def Program.appendedWire {n m g₁ g₂ : ℕ} (feed : Fin m → Wire n g₁) :
    Wire m g₂ → Wire n (g₁ + g₂)
  | .input i => (feed i).castAdd g₂
  | .gate j => .gate (Fin.natAdd g₁ j)

/-- Sequentially append program `p₂` onto `p₁`, connecting `p₂`'s inputs via `feed`. -/
@[expose]
def Program.append {S : Signature} {n m g₁ : ℕ} (p₁ : Program S n g₁)
    (feed : Fin m → Wire n g₁) : {g₂ : ℕ} → Program S m g₂ → Program S n (g₁ + g₂)
  | _, .empty => p₁
  | _, .gate p₂ line =>
      (p₁.append feed p₂).gate (line.mapWires (Program.appendedWire feed))

private theorem Program.trace_append_castAdd {S : Signature} {n m g₁ : ℕ} {α : Type*}
    (I : Interpretation S α) (p₁ : Program S n g₁) (feed : Fin m → Wire n g₁)
    (x : Fin n → α) :
    ∀ {g₂ : ℕ} (p₂ : Program S m g₂) (w : Wire n g₁),
      (p₁.append feed p₂).trace I x (w.castAdd g₂) = p₁.trace I x w
  | 0, .empty, w => by cases w <;> rfl
  | g₂ + 1, .gate p₂ line, w => by
      have hw : w.castAdd (g₂ + 1) = (w.castAdd g₂).castSucc := by cases w <;> rfl
      rw [hw, Program.append]
      have hcs : ((p₁.append feed p₂).gate (line.mapWires (Program.appendedWire feed))).trace I x
          (w.castAdd g₂).castSucc = (p₁.append feed p₂).trace I x (w.castAdd g₂) := by
        cases w.castAdd g₂ <;> simp [Program.trace, Wire.elim, Wire.castSucc, Program.eval]
      rw [hcs]
      exact Program.trace_append_castAdd I p₁ feed x p₂ w

private theorem Program.trace_append_appendedWire {S : Signature} {n m g₁ : ℕ} {α : Type*}
    (I : Interpretation S α) (p₁ : Program S n g₁) (feed : Fin m → Wire n g₁)
    (x : Fin n → α) :
    ∀ {g₂ : ℕ} (p₂ : Program S m g₂) (w : Wire m g₂),
      (p₁.append feed p₂).trace I x (Program.appendedWire feed w) =
        p₂.trace I (fun i ↦ p₁.trace I x (feed i)) w
  | 0, .empty, .input i => by
      have h0 : (feed i).castAdd 0 = feed i := by cases feed i <;> rfl
      simp [Program.append, Program.appendedWire, h0, Program.trace, Wire.elim]
  | 0, .empty, .gate j => j.elim0
  | g₂ + 1, .gate p₂ line, .input i => by
      change (p₁.append feed (p₂.gate line)).trace I x ((feed i).castAdd (g₂ + 1)) = _
      rw [Program.trace_append_castAdd]; rfl
  | g₂ + 1, .gate p₂ line, .gate j => by
      refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · change ((p₁.append feed p₂).gate (line.mapWires (Program.appendedWire feed))).trace I x
            (.gate (Fin.last (g₁ + g₂))) = _
        simp only [Program.trace, Wire.elim, Program.eval, Fin.snoc_last, Line.eval, Line.mapWires]
        congr 1; funext k
        exact Program.trace_append_appendedWire I p₁ feed x p₂ (line.wires k)
      · have hj : (Wire.gate (Fin.natAdd g₁ j'.castSucc) : Wire n (g₁ + g₂ + 1)) =
            (Wire.gate (Fin.natAdd g₁ j')).castSucc := congrArg Wire.gate (Fin.ext rfl)
        change ((p₁.append feed p₂).gate (line.mapWires (Program.appendedWire feed))).trace I x
            (Wire.gate (Fin.natAdd g₁ j'.castSucc)) = _
        rw [hj]
        have hcs : ((p₁.append feed p₂).gate (line.mapWires (Program.appendedWire feed))).trace I x
            (Wire.gate (Fin.natAdd g₁ j')).castSucc =
            (p₁.append feed p₂).trace I x (Wire.gate (Fin.natAdd g₁ j')) := by
          simp only [Program.trace, Wire.elim, Wire.castSucc, Program.eval, Fin.snoc_castSucc]
        rw [hcs]
        have hrhs : (p₂.gate line).trace I (fun i ↦ p₁.trace I x (feed i)) (.gate j'.castSucc) =
            p₂.trace I (fun i ↦ p₁.trace I x (feed i)) (.gate j') := by
          simp only [Program.trace, Wire.elim, Program.eval, Fin.snoc_castSucc]
        rw [hrhs]
        exact Program.trace_append_appendedWire I p₁ feed x p₂ (.gate j')

/-- Sequential composition `c₂ ∘ c₁` of multi-output circuits. -/
@[expose]
def Circuit.comp {S : Signature} {n m k : ℕ} (c₂ : Circuit S m k) (c₁ : Circuit S n m) :
    Circuit S n k where
  size := c₁.size + c₂.size
  program := c₁.program.append c₁.outputs c₂.program
  outputs j := Program.appendedWire c₁.outputs (c₂.outputs j)

private theorem Circuit.size_comp {S : Signature} {n m k : ℕ} (c₂ : Circuit S m k)
    (c₁ : Circuit S n m) : (c₂.comp c₁).size = c₁.size + c₂.size := rfl

private theorem Circuit.eval_comp {S : Signature} {n m k : ℕ} {α : Type*}
    (I : Interpretation S α) (c₂ : Circuit S m k) (c₁ : Circuit S n m) (x : Fin n → α) :
    (c₂.comp c₁).eval I x = c₂.eval I (c₁.eval I x) := by
  funext j
  exact Program.trace_append_appendedWire I c₁.program c₁.outputs x c₂.program (c₂.outputs j)

/-- Reindex outputs of a circuit along `f : Fin k → Fin m`. -/
@[expose]
def Circuit.comapOutputs {S : Signature} {n m k : ℕ} (c : Circuit S n m) (f : Fin k → Fin m) :
    Circuit S n k where
  size := c.size
  program := c.program
  outputs j := c.outputs (f j)

private theorem Circuit.comapOutputs_size {S : Signature} {n m k : ℕ} (c : Circuit S n m)
    (f : Fin k → Fin m) : (c.comapOutputs f).size = c.size := rfl

private theorem Circuit.eval_comapOutputs {S : Signature} {n m k : ℕ} {α : Type*}
    (I : Interpretation S α) (c : Circuit S n m) (f : Fin k → Fin m) (x : Fin n → α) :
    (c.comapOutputs f).eval I x = c.eval I x ∘ f := rfl

/-- Zero-gate wiring circuit forwarding inputs via `f : Fin m → Fin n`. -/
@[expose]
def Circuit.wiring (S : Signature) {n m : ℕ} (f : Fin m → Fin n) : Circuit S n m where
  size := 0
  program := .empty
  outputs j := .input (f j)

@[simp]
private theorem Circuit.size_wiring (S : Signature) {n m : ℕ} (f : Fin m → Fin n) :
    (Circuit.wiring S f).size = 0 := rfl

private theorem Circuit.eval_wiring {S : Signature} {n m : ℕ} {α : Type*}
    (I : Interpretation S α) (f : Fin m → Fin n) (x : Fin n → α) :
    (Circuit.wiring S f).eval I x = x ∘ f := rfl

end PaperLib.Circuits

namespace PaperLib.BooleanSlice

open PaperLib.Circuits Finset

/-! ### Self-contained BitString, Boolean/Monotone Signatures, Dual-Rail, and Synthesis -/

section DetachedCircuits

/-- An `n`-bit string `Fin n → Bool`. -/
abbrev BitString (n : ℕ) : Type := Fin n → Bool

/-- Hamming weight of a bit string `x : BitString n`. -/
@[expose]
def weight {n : ℕ} (x : BitString n) : ℕ :=
  #(Finset.univ.filter fun i : Fin n ↦ x i = true)

private theorem weight_eq_sum_toNat {n : ℕ} (x : BitString n) :
    weight x = ∑ i : Fin n, (x i).toNat := by
  rw [weight, Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ ↦ by cases x i <;> rfl

private theorem weight_le {n : ℕ} (x : BitString n) : weight x ≤ n := by
  simpa [weight] using Finset.card_le_univ (Finset.univ.filter fun i : Fin n ↦ x i = true)

/-- Package a single-output function as a 1-output tuple function. -/
@[expose]
def single {n : ℕ} {α : Type*} (f : (Fin n → α) → α) : (Fin n → α) → (Fin 1 → α) :=
  fun x _ ↦ f x

@[simp]
private theorem single_apply {n : ℕ} {α : Type*} (f : (Fin n → α) → α) (x : Fin n → α)
    (j : Fin 1) : single f x j = f x := rfl

/-- Extended circuit complexity of `F` over `I` in `ℕ∞`. -/
@[expose]
noncomputable def ecomplexity {S : Signature} {n m : ℕ} {α : Type*}
    (I : Interpretation S α) (F : (Fin n → α) → (Fin m → α)) : ℕ∞ :=
  ⨅ (c : Circuit S n m) (_ : c.Computes I F), (c.size : ℕ∞)

private theorem ecomplexity_le_iff {S : Signature} {n m k : ℕ} {α : Type*}
    {I : Interpretation S α} {F : (Fin n → α) → (Fin m → α)} :
    ecomplexity I F ≤ (k : ℕ∞) ↔ ∃ c : Circuit S n m, c.Computes I F ∧ c.size ≤ k := by
  constructor
  · intro h
    by_contra hnone
    push Not at hnone
    have hge : ((k + 1 : ℕ) : ℕ∞) ≤ ecomplexity I F :=
      le_iInf fun c ↦ le_iInf fun hc ↦ Nat.cast_le.mpr (Nat.succ_le_of_lt (hnone c hc))
    have hlt : (k : ℕ∞) < ((k + 1 : ℕ) : ℕ∞) := Nat.cast_lt.mpr (Nat.lt_succ_self k)
    exact (lt_of_lt_of_le hlt (hge.trans h)).false
  · rintro ⟨c, hc, hsz⟩
    exact (iInf_le _ c).trans ((iInf_le _ hc).trans (Nat.cast_le.mpr hsz))

/-- Natural-number circuit complexity `(ecomplexity I F).toNat`. -/
@[expose]
noncomputable def complexity {S : Signature} {n m : ℕ} {α : Type*}
    (I : Interpretation S α) (F : (Fin n → α) → (Fin m → α)) : ℕ :=
  (ecomplexity I F).toNat

namespace Boolean

/-- De Morgan Boolean gate operations with constants `{const, not, and, or}`. -/
inductive Op where
  /-- Constant gate `b : Bool`. -/
  | const (b : Bool)
  /-- Unary negation. -/
  | not
  /-- Binary conjunction. -/
  | and
  /-- Binary disjunction. -/
  | or
  deriving DecidableEq

/-- De Morgan Boolean signature with constants. -/
@[expose]
def signature : Signature where
  Op := Op
  Arity
    | .const _ => 0
    | .not => 1
    | .and => 2
    | .or => 2

/-- Standard Boolean interpretation of `Boolean.signature`. -/
@[expose]
def interpretation : Interpretation signature Bool
  | .const b, _ => b
  | .not, args => !(args ⟨0, Nat.zero_lt_one⟩)
  | .and, args => args ⟨0, Nat.zero_lt_two⟩ && args ⟨1, Nat.one_lt_two⟩
  | .or, args => args ⟨0, Nat.zero_lt_two⟩ || args ⟨1, Nat.one_lt_two⟩

end Boolean

namespace Monotone

/-- Monotone Boolean gate operations `{const, and, or}`. -/
inductive Op where
  /-- Constant gate `b : Bool`. -/
  | const (b : Bool)
  /-- Binary conjunction. -/
  | and
  /-- Binary disjunction. -/
  | or
  deriving DecidableEq

/-- Monotone Boolean circuit signature. -/
@[expose]
def signature : Signature where
  Op := Op
  Arity
    | .const _ => 0
    | .and => 2
    | .or => 2

/-- Standard Boolean interpretation of `Monotone.signature`. -/
@[expose]
def interpretation : Interpretation signature Bool
  | .const b, _ => b
  | .and, args => args ⟨0, Nat.zero_lt_two⟩ && args ⟨1, Nat.one_lt_two⟩
  | .or, args => args ⟨0, Nat.zero_lt_two⟩ || args ⟨1, Nat.one_lt_two⟩

/-- Dual-rail input index for polarity `pol` and original coordinate `w`. -/
@[expose]
def railWire (pol : Bool) (w : ℕ) : ℕ :=
  if pol then 2 * w + 1 else 2 * w + 2

/-- Dual-rail bit list `true :: [b₀, !b₀, b₁, !b₁, ...]`. -/
@[expose]
def railBits (l : List Bool) : List Bool :=
  true :: l.flatMap fun b ↦ [b, !b]

private theorem getD_flatMap_pair (l : List Bool) (w : ℕ) (hw : w < l.length) :
    (l.flatMap fun b ↦ [b, !b]).getD (2 * w) false = l.getD w false ∧
    (l.flatMap fun b ↦ [b, !b]).getD (2 * w + 1) false = !(l.getD w false) := by
  induction l generalizing w with
  | nil => simp at hw
  | cons a tl ih =>
    cases w with
    | zero => simp [List.getD]
    | succ w =>
      have hw' : w < tl.length := by simpa using hw
      have h1 : 2 * (w + 1) = 2 * w + 2 := by omega
      have h2 : 2 * (w + 1) + 1 = (2 * w + 1) + 2 := by omega
      simpa [List.flatMap_cons, h1, h2, List.getD] using ih w hw'

private theorem getD_railBits_true (l : List Bool) {w : ℕ} (hw : w < l.length) :
    (railBits l).getD (railWire true w) false = l.getD w false := by
  simpa [railBits, railWire, List.getD] using (getD_flatMap_pair l w hw).1

private theorem getD_railBits_false (l : List Bool) {w : ℕ} (hw : w < l.length) :
    (railBits l).getD (railWire false w) false = !(l.getD w false) := by
  simpa [railBits, railWire, List.getD] using (getD_flatMap_pair l w hw).2

/-- Dual-rail input encoding of `x : BitString n` into `2 * n + 1` bits. -/
@[expose]
def railBitString {n : ℕ} (x : BitString n) : BitString (2 * n + 1) :=
  fun r ↦ (railBits (List.ofFn x)).getD r.val false

private def drWire {n g : ℕ} (pol : Bool) : Wire n g → Wire (2 * n + 1) (2 * g)
  | .input i => .input ⟨railWire pol i.val, by dsimp [railWire]; split_ifs <;> omega⟩
  | .gate j => .gate ⟨if pol then 2 * j.val else 2 * j.val + 1, by split_ifs <;> omega⟩

private def drPosLine {n g : ℕ} (line : Line Boolean.signature n g) :
    Line signature (2 * n + 1) (2 * g) :=
  match line.op, line.wires with
  | .const b, _ => ⟨.const b, Fin.elim0⟩
  | .not, ws =>
      ⟨.and, fun k ↦ if k.val = 0 then drWire false (ws ⟨0, Nat.zero_lt_one⟩) else .input 0⟩
  | .and, ws =>
      ⟨.and, fun k ↦ if k.val = 0 then drWire true (ws ⟨0, Nat.zero_lt_two⟩)
        else drWire true (ws ⟨1, Nat.one_lt_two⟩)⟩
  | .or, ws =>
      ⟨.or, fun k ↦ if k.val = 0 then drWire true (ws ⟨0, Nat.zero_lt_two⟩)
        else drWire true (ws ⟨1, Nat.one_lt_two⟩)⟩

private def drNegLine {n g : ℕ} (line : Line Boolean.signature n g) :
    Line signature (2 * n + 1) (2 * g + 1) :=
  match line.op, line.wires with
  | .const b, _ => ⟨.const (!b), Fin.elim0⟩
  | .not, ws =>
      ⟨.and, fun k ↦ if k.val = 0 then (drWire true (ws ⟨0, Nat.zero_lt_one⟩)).castSucc
        else .input 0⟩
  | .and, ws =>
      ⟨.or, fun k ↦ if k.val = 0 then (drWire false (ws ⟨0, Nat.zero_lt_two⟩)).castSucc
        else (drWire false (ws ⟨1, Nat.one_lt_two⟩)).castSucc⟩
  | .or, ws =>
      ⟨.and, fun k ↦ if k.val = 0 then (drWire false (ws ⟨0, Nat.zero_lt_two⟩)).castSucc
        else (drWire false (ws ⟨1, Nat.one_lt_two⟩)).castSucc⟩

private def dualRailProgram {n : ℕ} :
    {g : ℕ} → Program Boolean.signature n g → Program signature (2 * n + 1) (2 * g)
  | _, .empty => .empty
  | _, .gate p line => ((dualRailProgram p).gate (drPosLine line)).gate (drNegLine line)

private theorem trace_dualRailProgram {n : ℕ} (x : BitString n) :
    ∀ {g : ℕ} (p : Program Boolean.signature n g) (pol : Bool) (w : Wire n g),
      (dualRailProgram p).trace interpretation (railBitString x) (drWire pol w) =
        if pol then p.trace Boolean.interpretation x w else !(p.trace Boolean.interpretation x w)
  | _, p, pol, .input i => by
      simp only [drWire, Program.trace, Wire.elim, railBitString]
      cases pol
      · have h := getD_railBits_false (List.ofFn x) (w := i.val) (by simp)
        simpa [List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt] using h
      · have h := getD_railBits_true (List.ofFn x) (w := i.val) (by simp)
        simpa [List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt] using h
  | 0, .empty, _, .gate j => j.elim0
  | g + 1, .gate p line, pol, .gate j => by
      refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · have ih := trace_dualRailProgram x p
        have hcs : ∀ u : Wire (2 * n + 1) (2 * g),
            ((dualRailProgram p).gate (drPosLine line)).trace interpretation
              (railBitString x) u.castSucc =
            (dualRailProgram p).trace interpretation (railBitString x) u := fun u ↦ by
          cases u <;> simp [Program.trace, Wire.elim, Wire.castSucc, Program.eval]
        have h0 : railBitString x 0 = true := by simp [railBitString, railBits, List.getD]
        cases line with
        | mk op wires =>
          cases pol
          · change (((dualRailProgram p).gate (drPosLine ⟨op, wires⟩)).gate
                (drNegLine ⟨op, wires⟩)).trace interpretation (railBitString x)
                (.gate (Fin.last (2 * g + 1))) = _
            simp only [Program.trace, Wire.elim, Program.eval, Fin.snoc_last, Line.eval,
              Bool.false_eq_true, ↓reduceIte]
            cases op with
            | const b => simp [drNegLine, interpretation, Boolean.interpretation]
            | not =>
              have h1 := ih true (wires ⟨0, Nat.zero_lt_one⟩)
              simp only [drNegLine, interpretation, Boolean.interpretation, ↓reduceIte] at h1 ⊢
              have hne : (⟨1, Nat.one_lt_two⟩ : Fin 2).val ≠ 0 := by decide
              simp only [hne, ↓reduceIte]
              change (((dualRailProgram p).gate (drPosLine ⟨.not, wires⟩)).trace interpretation
                (railBitString x) (drWire true (wires ⟨0, Nat.zero_lt_one⟩)).castSucc &&
                railBitString x 0) = _
              rw [hcs, h1, h0, Bool.and_true, Bool.not_not]; rfl
            | and =>
              have h1 := ih false (wires ⟨0, Nat.zero_lt_two⟩)
              have h2 := ih false (wires ⟨1, Nat.one_lt_two⟩)
              simp only [drNegLine, interpretation, Boolean.interpretation, Bool.false_eq_true,
                ↓reduceIte] at h1 h2 ⊢
              have hne : (⟨1, Nat.one_lt_two⟩ : Fin 2).val ≠ 0 := by decide
              simp only [hne, ↓reduceIte]
              change (((dualRailProgram p).gate (drPosLine ⟨.and, wires⟩)).trace interpretation
                (railBitString x) (drWire false (wires ⟨0, Nat.zero_lt_two⟩)).castSucc ||
                ((dualRailProgram p).gate (drPosLine ⟨.and, wires⟩)).trace interpretation
                (railBitString x) (drWire false (wires ⟨1, Nat.one_lt_two⟩)).castSucc) = _
              rw [hcs, hcs, h1, h2, ← Bool.not_and]; rfl
            | or =>
              have h1 := ih false (wires ⟨0, Nat.zero_lt_two⟩)
              have h2 := ih false (wires ⟨1, Nat.one_lt_two⟩)
              simp only [drNegLine, interpretation, Boolean.interpretation, Bool.false_eq_true,
                ↓reduceIte] at h1 h2 ⊢
              have hne : (⟨1, Nat.one_lt_two⟩ : Fin 2).val ≠ 0 := by decide
              simp only [hne, ↓reduceIte]
              change (((dualRailProgram p).gate (drPosLine ⟨.or, wires⟩)).trace interpretation
                (railBitString x) (drWire false (wires ⟨0, Nat.zero_lt_two⟩)).castSucc &&
                ((dualRailProgram p).gate (drPosLine ⟨.or, wires⟩)).trace interpretation
                (railBitString x) (drWire false (wires ⟨1, Nat.one_lt_two⟩)).castSucc) = _
              rw [hcs, hcs, h1, h2, ← Bool.not_or]; rfl
          · have heq : (drWire true (Wire.gate (Fin.last g) : Wire n (g + 1))) =
                (Wire.gate (Fin.last (2 * g))).castSucc :=
              congrArg Wire.gate (Fin.ext rfl)
            rw [heq, dualRailProgram]
            have hcs2 : (((dualRailProgram p).gate (drPosLine ⟨op, wires⟩)).gate
                (drNegLine ⟨op, wires⟩)).trace interpretation (railBitString x)
                (Wire.gate (Fin.last (2 * g))).castSucc =
                ((dualRailProgram p).gate (drPosLine ⟨op, wires⟩)).trace interpretation
                  (railBitString x) (Wire.gate (Fin.last (2 * g))) := by
              simp [Program.trace, Wire.elim, Wire.castSucc, Program.eval]
            rw [hcs2]
            simp only [Program.trace, Wire.elim, Program.eval, Fin.snoc_last, Line.eval, ↓reduceIte]
            cases op with
            | const b => simp [drPosLine, interpretation, Boolean.interpretation]
            | not =>
              have h1 := ih false (wires ⟨0, Nat.zero_lt_one⟩)
              simp only [drPosLine, interpretation, Boolean.interpretation, Bool.false_eq_true,
                ↓reduceIte] at h1 ⊢
              have hne : (⟨1, Nat.one_lt_two⟩ : Fin 2).val ≠ 0 := by decide
              simp only [hne, ↓reduceIte]
              change ((dualRailProgram p).trace interpretation (railBitString x)
                (drWire false (wires ⟨0, Nat.zero_lt_one⟩)) && railBitString x 0) = _
              rw [h1, h0, Bool.and_true]; rfl
            | and =>
              have h1 := ih true (wires ⟨0, Nat.zero_lt_two⟩)
              have h2 := ih true (wires ⟨1, Nat.one_lt_two⟩)
              simp only [drPosLine, interpretation, Boolean.interpretation, ↓reduceIte] at h1 h2 ⊢
              have hne : (⟨1, Nat.one_lt_two⟩ : Fin 2).val ≠ 0 := by decide
              simp only [hne, ↓reduceIte]
              change ((dualRailProgram p).trace interpretation (railBitString x)
                (drWire true (wires ⟨0, Nat.zero_lt_two⟩)) &&
                (dualRailProgram p).trace interpretation (railBitString x)
                (drWire true (wires ⟨1, Nat.one_lt_two⟩))) = _
              rw [h1, h2]; rfl
            | or =>
              have h1 := ih true (wires ⟨0, Nat.zero_lt_two⟩)
              have h2 := ih true (wires ⟨1, Nat.one_lt_two⟩)
              simp only [drPosLine, interpretation, Boolean.interpretation, ↓reduceIte] at h1 h2 ⊢
              have hne : (⟨1, Nat.one_lt_two⟩ : Fin 2).val ≠ 0 := by decide
              simp only [hne, ↓reduceIte]
              change ((dualRailProgram p).trace interpretation (railBitString x)
                (drWire true (wires ⟨0, Nat.zero_lt_two⟩)) ||
                (dualRailProgram p).trace interpretation (railBitString x)
                (drWire true (wires ⟨1, Nat.one_lt_two⟩))) = _
              rw [h1, h2]; rfl
      · have heq : (drWire pol (Wire.gate j'.castSucc : Wire n (g + 1))) =
            (drWire pol (Wire.gate j')).castSucc.castSucc := by
          cases pol <;> exact congrArg Wire.gate (Fin.ext rfl)
        rw [heq, dualRailProgram]
        have hstep : ∀ {m' : ℕ} (q : Program signature (2 * n + 1) m')
            (l : Line signature (2 * n + 1) m') (u : Wire (2 * n + 1) m'),
            (q.gate l).trace interpretation (railBitString x) u.castSucc =
              q.trace interpretation (railBitString x) u := fun q l u ↦ by
          cases u <;> simp [Program.trace, Wire.elim, Wire.castSucc, Program.eval]
        rw [hstep, hstep, trace_dualRailProgram x p pol (.gate j')]
        simp [Program.trace, Wire.elim, Program.eval]

/-- Goldschlager's dual-rail translation from De Morgan circuits to monotone circuits. -/
private def dualRail {n m : ℕ} (c : Circuit Boolean.signature n m) :
    Circuit signature (2 * n + 1) m where
  size := 2 * c.size
  program := dualRailProgram c.program
  outputs j := drWire true (c.outputs j)

private theorem size_dualRail {n m : ℕ} (c : Circuit Boolean.signature n m) :
    (dualRail c).size = 2 * c.size := rfl

private theorem eval_dualRail {n m : ℕ} (c : Circuit Boolean.signature n m) (x : BitString n)
    (j : Fin m) :
    (dualRail c).eval interpretation (railBitString x) j = c.eval Boolean.interpretation x j := by
  simpa [dualRail, Circuit.eval] using trace_dualRailProgram x c.program true (c.outputs j)

end Monotone

/-- Coordinate projection functions `x ↦ x i` on `BitString n`. -/
@[expose]
def inputs (n : ℕ) : Set (BitString n → Bool) :=
  Set.range fun i : Fin n ↦ fun x : BitString n ↦ x i

/-- Inductive gate-cost synthesis relation from basis set `s` to target set `t`. -/
inductive Synthesis {S : Signature} {n : ℕ} (I : Interpretation S Bool) :
    Set (BitString n → Bool) → Set (BitString n → Bool) → ℕ → Prop where
  /-- Synthesize any subset of already available functions at cost `0`. -/
  | of_subset {s t : Set (BitString n → Bool)} (h : t ⊆ s) : Synthesis I s t 0
  /-- Synthesize one gate output from arguments in `s` at cost `1`. -/
  | gate {s : Set (BitString n → Bool)} (op : S.Op) (args : Fin (S.Arity op) → BitString n → Bool)
      (hargs : ∀ k, args k ∈ s) :
      Synthesis I s {fun x ↦ I op fun k ↦ args k x} 1
  /-- Sequential composition of synthesis derivations. -/
  | comp {s t u : Set (BitString n → Bool)} {a b : ℕ}
      (h₁ : Synthesis I s t a) (h₂ : Synthesis I (s ∪ t) u b) :
      Synthesis I s (t ∪ u) (a + b)
  /-- Monotonicity in inputs, outputs, and gate budget. -/
  | mono {s s' t t' : Set (BitString n → Bool)} {a b : ℕ}
      (h : Synthesis I s t a) (hs : s ⊆ s') (ht : t' ⊆ t) (hab : a ≤ b) :
      Synthesis I s' t' b

private theorem Synthesis.of_mem {S : Signature} {n : ℕ} {I : Interpretation S Bool}
    {s : Set (BitString n → Bool)} {f : BitString n → Bool} (hf : f ∈ s) :
    Synthesis I s {f} 0 :=
  Synthesis.of_subset (Set.singleton_subset_iff.mpr hf)

private theorem Synthesis.union {S : Signature} {n a b : ℕ} {I : Interpretation S Bool}
    {s t u : Set (BitString n → Bool)} (h₁ : Synthesis I s t a) (h₂ : Synthesis I s u b) :
    Synthesis I s (t ∪ u) (a + b) :=
  h₁.comp (h₂.mono Set.subset_union_left Set.Subset.rfl le_rfl)

private theorem Synthesis.family {S : Signature} {n m : ℕ} {I : Interpretation S Bool}
    {s : Set (BitString n → Bool)} (f : Fin m → BitString n → Bool) (cost : Fin m → ℕ)
    (hf : ∀ i : Fin m, Synthesis I s {f i} (cost i)) :
    Synthesis I s (Set.range f) (∑ i : Fin m, cost i) := by
  induction m with
  | zero =>
    have h0 : Set.range f = ∅ := Set.range_eq_empty f
    have hs0 : ∑ i : Fin 0, cost i = 0 := by simp
    rw [h0, hs0]
    exact Synthesis.of_subset (Set.empty_subset _)
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    have hrest := ih (fun i ↦ f i.succ) (fun i ↦ cost i.succ) (fun i ↦ hf i.succ)
    refine ((hf 0).union hrest).mono Set.Subset.rfl ?_ le_rfl
    rintro _ ⟨j, rfl⟩
    refine Fin.cases (.inl rfl) (fun i ↦ .inr ⟨i, rfl⟩) j

private theorem Synthesis.foldr {S : Signature} {n : ℕ} {I : Interpretation S Bool}
    {s : Set (BitString n → Bool)} {α : Type*} (op : Bool → Bool → Bool) (opCost : ℕ)
    (hop : ∀ f g : BitString n → Bool, Synthesis I {f, g} {fun x ↦ op (f x) (g x)} opCost)
    (l : List α) {init : BitString n → Bool} {initCost : ℕ}
    {f : α → BitString n → Bool} {cost : α → ℕ}
    (hinit : Synthesis I s {init} initCost)
    (hf : ∀ a ∈ l, Synthesis I s {f a} (cost a)) :
    Synthesis I s {fun x ↦ l.foldr (fun a acc ↦ op (f a x) acc) (init x)}
      (initCost + (l.map cost).sum + l.length * opCost) := by
  induction l with
  | nil => simpa using hinit
  | cons a tl ih =>
    have htl := ih fun b hb ↦ hf b (List.mem_cons_of_mem _ hb)
    have ha := hf a List.mem_cons_self
    have h1 := ha.union htl
    have h2 : Synthesis I (s ∪ ({f a} ∪ {fun x ↦ tl.foldr (fun b acc ↦ op (f b x) acc) (init x)}))
        {fun x ↦ op (f a x) (tl.foldr (fun b acc ↦ op (f b x) acc) (init x))} opCost :=
      (hop _ _).mono (fun g hg ↦ by rcases hg with rfl | rfl <;> simp) Set.Subset.rfl le_rfl
    refine (h1.comp h2).mono Set.Subset.rfl Set.subset_union_right ?_
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
    omega

private theorem Synthesis.monotone_const {n : ℕ} {s : Set (BitString n → Bool)} (b : Bool) :
    Synthesis Monotone.interpretation s {fun _ ↦ b} 1 := by
  simpa [Monotone.interpretation] using
    Synthesis.gate (I := Monotone.interpretation) (s := s) (.const b) Fin.elim0 fun k ↦ k.elim0

private theorem Synthesis.monotone_and {n a b : ℕ} {s : Set (BitString n → Bool)}
    {f g : BitString n → Bool}
    (hf : Synthesis Monotone.interpretation s {f} a)
    (hg : Synthesis Monotone.interpretation s {g} b) :
    Synthesis Monotone.interpretation s {fun x ↦ f x && g x} (a + b + 1) := by
  have h1 := hf.union hg
  have hgate : Synthesis Monotone.interpretation (s ∪ ({f} ∪ {g}))
      {fun x ↦ f x && g x} 1 := by
    have h := Synthesis.gate (I := Monotone.interpretation) (s := s ∪ ({f} ∪ {g})) .and
      (fun k ↦ if k.val = 0 then f else g) (fun k ↦ by
        fin_cases k
        · exact Set.mem_union_right _ (Set.mem_union_left _ rfl)
        · exact Set.mem_union_right _ (Set.mem_union_right _ rfl))
    simpa [Monotone.interpretation] using h
  exact (h1.comp hgate).mono Set.Subset.rfl Set.subset_union_right le_rfl

private theorem Synthesis.monotone_or {n a b : ℕ} {s : Set (BitString n → Bool)}
    {f g : BitString n → Bool}
    (hf : Synthesis Monotone.interpretation s {f} a)
    (hg : Synthesis Monotone.interpretation s {g} b) :
    Synthesis Monotone.interpretation s {fun x ↦ f x || g x} (a + b + 1) := by
  have h1 := hf.union hg
  have hgate : Synthesis Monotone.interpretation (s ∪ ({f} ∪ {g}))
      {fun x ↦ f x || g x} 1 := by
    have h := Synthesis.gate (I := Monotone.interpretation) (s := s ∪ ({f} ∪ {g})) .or
      (fun k ↦ if k.val = 0 then f else g) (fun k ↦ by
        fin_cases k
        · exact Set.mem_union_right _ (Set.mem_union_left _ rfl)
        · exact Set.mem_union_right _ (Set.mem_union_right _ rfl))
    simpa [Monotone.interpretation] using h
  exact (h1.comp hgate).mono Set.Subset.rfl Set.subset_union_right le_rfl

private theorem trace_cast_eq {S : Signature} {n g₁ g₂ : ℕ} {α : Type*} (I : Interpretation S α)
    (h : g₁ = g₂) (p : Program S n g₁) (x : Fin n → α) (w : Wire n g₁) :
    (h ▸ p).trace I x (h ▸ w) = p.trace I x w := by
  cases h; rfl

private theorem wire_castAdd_add {n g e₁ e₂ : ℕ} (h : g + e₁ + e₂ = g + (e₁ + e₂)) (w : Wire n g) :
    (w.castAdd (e₁ + e₂) : Wire n (g + (e₁ + e₂))) = h ▸ ((w.castAdd e₁).castAdd e₂) := by
  have hgen : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) (a : Wire n k₁) (b : Wire n k₂),
      (match a, b with
       | .input i, .input j => i = j
       | .gate i, .gate j => i.val = j.val
       | _, _ => False) → b = hk ▸ a := by
    intro k₁ k₂ hk a b hab
    cases hk; cases a <;> cases b <;> simp_all [Fin.ext_iff]
  exact hgen h _ _ (by cases w <;> simp [Wire.castAdd])

private theorem Synthesis.exists_program {S : Signature} {n : ℕ} {I : Interpretation S Bool}
    {s t : Set (BitString n → Bool)} {c : ℕ} (h : Synthesis I s t c) :
    ∀ {g : ℕ} (p : Program S n g), s ⊆ Set.range (fun w x ↦ p.trace I x w) →
      ∃ e ≤ c, ∃ p' : Program S n (g + e),
        (∀ w : Wire n g, ∀ x, p'.trace I x (w.castAdd e) = p.trace I x w) ∧
        t ⊆ Set.range (fun w x ↦ p'.trace I x w) := by
  induction h with
  | of_subset hsub =>
    intro g p hp
    refine ⟨0, le_rfl, p, fun w x ↦ by cases w <;> rfl, hsub.trans hp⟩
  | gate op args hargs =>
    intro g p hp
    choose ws hws using fun k ↦ hp (hargs k)
    refine ⟨1, le_rfl, p.gate ⟨op, ws⟩, fun w x ↦ ?_, ?_⟩
    · cases w with
      | input i => rfl
      | gate j =>
        have hj : Fin.castAdd 1 j = j.castSucc := Fin.ext rfl
        simp only [Program.trace, Wire.elim, Wire.castAdd, Program.eval, hj, Fin.snoc_castSucc]
    · rintro _ rfl
      refine ⟨.gate (Fin.last g), funext fun x ↦ ?_⟩
      simp only [Program.trace, Wire.elim, Program.eval, Fin.snoc_last, Line.eval]
      congr 1; funext k; exact congrFun (hws k) x
  | @comp s₁ t₁ u₁ _ _ h₁ h₂ ih₁ ih₂ =>
    intro g p hp
    obtain ⟨e₁, he₁, p₁, hp₁_pres, hp₁_cov⟩ := ih₁ p hp
    have hp₁_all : s₁ ∪ t₁ ⊆ Set.range (fun w x ↦ p₁.trace I x w) := by
      rintro f (hf | hf)
      · obtain ⟨w, rfl⟩ := hp hf
        exact ⟨w.castAdd e₁, funext fun x ↦ hp₁_pres w x⟩
      · exact hp₁_cov hf
    obtain ⟨e₂, he₂, p₂, hp₂_pres, hp₂_cov⟩ := ih₂ p₁ hp₁_all
    have hcast : g + e₁ + e₂ = g + (e₁ + e₂) := Nat.add_assoc g e₁ e₂
    refine ⟨e₁ + e₂, Nat.add_le_add he₁ he₂, hcast ▸ p₂, fun w x ↦ ?_, ?_⟩
    · rw [wire_castAdd_add hcast w, trace_cast_eq I hcast p₂ x ((w.castAdd e₁).castAdd e₂),
        hp₂_pres, hp₁_pres]
    · rintro f (hf | hf)
      · obtain ⟨w, rfl⟩ := hp₁_cov hf
        refine ⟨hcast ▸ (w.castAdd e₂), funext fun x ↦ ?_⟩
        exact (trace_cast_eq I hcast p₂ x (w.castAdd e₂)).trans (hp₂_pres w x)
      · obtain ⟨w, rfl⟩ := hp₂_cov hf
        exact ⟨hcast ▸ w, funext fun x ↦ trace_cast_eq I hcast p₂ x w⟩
  | mono _ hs ht hab ih =>
    intro g p hp
    obtain ⟨e, he, p', hpres, hcov⟩ := ih p (hs.trans hp)
    exact ⟨e, he.trans hab, p', hpres, ht.trans hcov⟩

private theorem Synthesis.exists_circuit_outputs {S : Signature} {n m c : ℕ}
    {I : Interpretation S Bool} {f : Fin m → BitString n → Bool}
    (h : Synthesis I (inputs n) (Set.range f) c) :
    ∃ cir : Circuit S n m, (∀ x, cir.eval I x = fun j ↦ f j x) ∧ cir.size ≤ c := by
  have h0 : inputs n ⊆ Set.range (fun w x ↦ (Program.empty : Program S n 0).trace I x w) := by
    rintro _ ⟨i, rfl⟩; exact ⟨.input i, rfl⟩
  obtain ⟨e, he, p', _, hcov⟩ := h.exists_program .empty h0
  choose ws hws using fun j ↦ hcov ⟨j, rfl⟩
  exact ⟨⟨p', ws⟩, fun x ↦ funext fun j ↦ congrFun (hws j) x, by simpa using he⟩

private theorem Synthesis.exists_circuit {S : Signature} {n c : ℕ}
    {I : Interpretation S Bool} {f : BitString n → Bool}
    (h : Synthesis I (inputs n) {f} c) :
    ∃ cir : Circuit S n 1, cir.Computes I (single f) ∧ cir.size ≤ c := by
  have h' : Synthesis I (inputs n) (Set.range (fun _ : Fin 1 ↦ f)) c :=
    h.mono Set.Subset.rfl (by rintro _ ⟨_, rfl⟩; rfl) le_rfl
  obtain ⟨cir, hcir, hsz⟩ := h'.exists_circuit_outputs
  exact ⟨cir, hcir, hsz⟩

private theorem boolean_complete :
    ∀ {n : ℕ} (g : BitString n → Bool),
      ∃ c : Circuit Boolean.signature n 1, c.Computes Boolean.interpretation (single g)
  | 0, g =>
    ⟨⟨Program.empty.gate ⟨Boolean.Op.const (g Fin.elim0), Fin.elim0⟩, fun _ ↦ .gate (Fin.last 0)⟩,
      fun x ↦ funext fun j ↦ by
        have hx : x = Fin.elim0 := funext fun i ↦ i.elim0
        change (Program.empty.gate ⟨Boolean.Op.const (g Fin.elim0), Fin.elim0⟩).trace
          Boolean.interpretation x (.gate (Fin.last 0)) = g x
        simp only [Program.trace, Wire.elim, Program.eval, Fin.snoc_last, Line.eval,
          Boolean.interpretation, hx]⟩
  | n + 1, g => by
    obtain ⟨c₀, hc₀⟩ := boolean_complete (fun y : BitString n ↦ g (Fin.cons false y))
    obtain ⟨c₁, hc₁⟩ := boolean_complete (fun y : BitString n ↦ g (Fin.cons true y))
    let tailFeed : Fin n → Wire (n + 1) 0 := fun i ↦ .input i.succ
    let p₀ : Program Boolean.signature (n + 1) (0 + c₀.size) :=
      Program.empty.append tailFeed c₀.program
    let w₀ : Wire (n + 1) (0 + c₀.size) := Program.appendedWire tailFeed (c₀.outputs 0)
    let p₁ := p₀.append (fun i ↦ .input i.succ) c₁.program
    let w₀' : Wire (n + 1) (0 + c₀.size + c₁.size) := w₀.castAdd c₁.size
    let w₁' : Wire (n + 1) (0 + c₀.size + c₁.size) :=
      Program.appendedWire (fun i : Fin n ↦ (.input i.succ : Wire (n + 1) (0 + c₀.size)))
        (c₁.outputs 0)
    let lNot : Line Boolean.signature (n + 1) (0 + c₀.size + c₁.size) := ⟨.not, fun _ ↦ .input 0⟩
    let p₂ := p₁.gate lNot
    let lAnd0 : Line Boolean.signature (n + 1) (0 + c₀.size + c₁.size + 1) :=
      ⟨.and, fun k ↦ if k.val = 0 then .gate (Fin.last _) else w₀'.castSucc⟩
    let p₃ := p₂.gate lAnd0
    let lAnd1 : Line Boolean.signature (n + 1) (0 + c₀.size + c₁.size + 2) :=
      ⟨.and, fun k ↦ if k.val = 0 then .input 0 else w₁'.castSucc.castSucc⟩
    let p₄ := p₃.gate lAnd1
    let lOr : Line Boolean.signature (n + 1) (0 + c₀.size + c₁.size + 3) :=
      ⟨.or, fun k ↦ if k.val = 0 then (Wire.gate (Fin.last _)).castSucc else .gate (Fin.last _)⟩
    refine ⟨⟨p₄.gate lOr, fun _ ↦ Wire.gate (Fin.last _)⟩, fun x ↦ funext fun j ↦ ?_⟩
    have hw0 : p₁.trace Boolean.interpretation x w₀' = g (Fin.cons false (Fin.tail x)) := by
      have h1 := Program.trace_append_castAdd Boolean.interpretation p₀
        (fun i : Fin n ↦ .input i.succ) x c₁.program w₀
      have h2 := Program.trace_append_appendedWire Boolean.interpretation
        (Program.empty : Program Boolean.signature (n + 1) 0) tailFeed x c₀.program (c₀.outputs 0)
      have hc0 := congrFun (hc₀ (Fin.tail x)) 0
      simpa [p₁, p₀, w₀', w₀, tailFeed, Circuit.eval, Program.trace, Wire.elim, Fin.tail]
        using h1.trans (h2.trans hc0)
    have hw1 : p₁.trace Boolean.interpretation x w₁' = g (Fin.cons true (Fin.tail x)) := by
      have h2 := Program.trace_append_appendedWire Boolean.interpretation p₀
        (fun i : Fin n ↦ .input i.succ) x c₁.program (c₁.outputs 0)
      have hc1 := congrFun (hc₁ (Fin.tail x)) 0
      simpa [p₁, w₁', Circuit.eval, Program.trace, Wire.elim, Fin.tail] using h2.trans hc1
    have hx : x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
    have hstep : ∀ {g' : ℕ} (q : Program Boolean.signature (n + 1) g')
        (l : Line Boolean.signature (n + 1) g') (u : Wire (n + 1) g'),
        (q.gate l).trace Boolean.interpretation x u.castSucc =
          q.trace Boolean.interpretation x u := fun q l u ↦ by
      cases u <;> simp [Program.trace, Wire.elim, Wire.castSucc, Program.eval]
    have hfin : (⟨1, Nat.one_lt_two⟩ : Fin 2).val ≠ 0 := by decide
    have hp2 : p₂.trace Boolean.interpretation x (.gate (Fin.last _)) = !(x 0) := by
      simp [p₂, lNot, Program.trace, Wire.elim, Program.eval, Line.eval, Boolean.interpretation]
    have hp3 : p₃.trace Boolean.interpretation x (.gate (Fin.last _)) =
        (!(x 0) && g (Fin.cons false (Fin.tail x))) := by
      change (p₂.gate lAnd0).trace Boolean.interpretation x (.gate (Fin.last _)) = _
      have h1 : (p₂.gate lAnd0).trace Boolean.interpretation x (.gate (Fin.last _)) =
          (p₂.trace Boolean.interpretation x (.gate (Fin.last _)) &&
            p₂.trace Boolean.interpretation x w₀'.castSucc) := by
        simp [lAnd0, Program.trace, Wire.elim, Program.eval, Line.eval, Boolean.interpretation,
          hfin]
      rw [h1, hp2, hstep p₁ lNot w₀', hw0]
    have hp4 : p₄.trace Boolean.interpretation x (.gate (Fin.last _)) =
        (x 0 && g (Fin.cons true (Fin.tail x))) := by
      change (p₃.gate lAnd1).trace Boolean.interpretation x (.gate (Fin.last _)) = _
      have h1 : (p₃.gate lAnd1).trace Boolean.interpretation x (.gate (Fin.last _)) =
          (x 0 && p₃.trace Boolean.interpretation x w₁'.castSucc.castSucc) := by
        simp [lAnd1, Program.trace, Wire.elim, Program.eval, Line.eval, Boolean.interpretation,
          hfin]
      rw [h1, hstep p₂ lAnd0 w₁'.castSucc, hstep p₁ lNot w₁', hw1]
    have hfin_or : (p₄.gate lOr).trace Boolean.interpretation x (.gate (Fin.last _)) =
        (p₄.trace Boolean.interpretation x (Wire.gate (Fin.last _)).castSucc ||
          p₄.trace Boolean.interpretation x (.gate (Fin.last _))) := by
      simp [lOr, Program.trace, Wire.elim, Program.eval, Line.eval, Boolean.interpretation, hfin]
    change (p₄.gate lOr).trace Boolean.interpretation x (.gate (Fin.last _)) = g x
    rw [hfin_or, hstep p₃ lAnd1 (.gate (Fin.last _)), hp3, hp4, hx]
    cases x 0 <;> simp

private theorem exists_computes_size_eq_complexity {n : ℕ} {f : BitString n → Bool} :
    ∃ c : Circuit Boolean.signature n 1,
      c.Computes Boolean.interpretation (single f) ∧
      c.size = complexity Boolean.interpretation (single f) := by
  classical
  have hex : ∃ k : ℕ, ∃ c : Circuit Boolean.signature n 1,
      c.Computes Boolean.interpretation (single f) ∧ c.size ≤ k := by
    obtain ⟨c, hc⟩ := boolean_complete f
    exact ⟨c.size, c, hc, le_rfl⟩
  let m := Nat.find hex
  obtain ⟨c, hc, hsz⟩ := Nat.find_spec hex
  have hle : ecomplexity Boolean.interpretation (single f) ≤ (m : ℕ∞) :=
    ecomplexity_le_iff.mpr ⟨c, hc, hsz⟩
  have hge : (m : ℕ∞) ≤ ecomplexity Boolean.interpretation (single f) := by
    refine le_iInf fun c' ↦ le_iInf fun hc' ↦ Nat.cast_le.mpr ?_
    exact Nat.find_min' hex ⟨c', hc', le_rfl⟩
  have heq : ecomplexity Boolean.interpretation (single f) = (m : ℕ∞) := le_antisymm hle hge
  have hcm : m ≤ c.size := Nat.find_min' hex ⟨c, hc, le_rfl⟩
  exact ⟨c, hc, by simp [complexity, heq]; omega⟩

end DetachedCircuits

/-! ### Boolean Slice Functions -/

section SliceDefs

variable {n : ℕ}

/-- A Boolean function `f : BitString n → Bool` is an `ℓ`-slice function if it outputs `false`
below Hamming weight `ℓ` and `true` above Hamming weight `ℓ`. -/
def IsSliceAt (ℓ : ℕ) (f : BitString n → Bool) : Prop :=
  (∀ x : BitString n, weight x < ℓ → f x = false) ∧
  (∀ x : BitString n, ℓ < weight x → f x = true)

/-- A Boolean function `f : BitString n → Bool` is a slice function if it is an `ℓ`-slice
function for some threshold `ℓ : ℕ`. -/
def IsSlice (f : BitString n → Bool) : Prop :=
  ∃ ℓ : ℕ, IsSliceAt ℓ f

private theorem not_true_le_false : ¬ (true ≤ false) := by decide

private theorem toNat_le_of_bool_le {a b : Bool} (h : a ≤ b) : a.toNat ≤ b.toNat := by
  cases a <;> cases b
  · simp
  · simp
  · exact absurd h not_true_le_false
  · simp

/-- Every `ℓ`-slice function is monotone with respect to the pointwise Boolean order. -/
theorem IsSliceAt.monotone {ℓ : ℕ} {f : BitString n → Bool} (hf : IsSliceAt ℓ f) :
    Monotone f := by
  intro x y hxy
  have hw_le : weight x ≤ weight y := by
    rw [weight_eq_sum_toNat, weight_eq_sum_toNat]
    exact Finset.sum_le_sum fun i _ ↦ toNat_le_of_bool_le (hxy i)
  rcases lt_trichotomy (weight x) ℓ with hlt | heq | hgt
  · rw [hf.1 x hlt]; exact Bool.false_le _
  · rcases eq_or_lt_of_le hw_le with hweq | hwlt
    · have hxy_eq : x = y := by
        funext i
        have hi := hxy i
        cases hxi : x i <;> cases hyi : y i
        · rfl
        · exfalso
          have hlt_sum : ∑ j : Fin n, (x j).toNat < ∑ j : Fin n, (y j).toNat :=
            Finset.sum_lt_sum (fun j _ ↦ toNat_le_of_bool_le (hxy j))
              ⟨i, Finset.mem_univ i, by simp [hxi, hyi]⟩
          rw [← weight_eq_sum_toNat, ← weight_eq_sum_toNat] at hlt_sum
          omega
        · rw [hxi, hyi] at hi; exact absurd hi not_true_le_false
        · rfl
      rw [hxy_eq]
    · rw [hf.2 y (heq ▸ hwlt)]; exact Bool.le_true _
  · rw [hf.2 y (hgt.trans_le hw_le)]; exact Bool.le_true _

/-- Every slice function is monotone. -/
theorem IsSlice.monotone {f : BitString n → Bool} (hf : IsSlice f) : Monotone f :=
  let ⟨_, h⟩ := hf
  h.monotone

/-- Clamp an arbitrary Boolean function `f : BitString n → Bool` to the `ℓ`-slice: `false` when
`weight x < ℓ`, `f x` when `weight x = ℓ`, and `true` when `ℓ < weight x`. -/
def toSlice (ℓ : ℕ) (f : BitString n → Bool) (x : BitString n) : Bool :=
  (f x && decide (ℓ ≤ weight x)) || decide (ℓ + 1 ≤ weight x)

/-- `toSlice ℓ f` is an `ℓ`-slice function. -/
theorem isSliceAt_toSlice (ℓ : ℕ) (f : BitString n → Bool) : IsSliceAt ℓ (toSlice ℓ f) := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have h1 : ¬ (ℓ ≤ weight x) := by omega
    have h2 : ¬ (ℓ + 1 ≤ weight x) := by omega
    simp [toSlice, h1, h2]
  · have h2 : ℓ + 1 ≤ weight x := by omega
    simp [toSlice, h2]

/-- On inputs of Hamming weight `ℓ`, `toSlice ℓ f` agrees with `f`. -/
@[simp]
theorem toSlice_of_weight_eq {ℓ : ℕ} (f : BitString n → Bool) {x : BitString n}
    (hx : weight x = ℓ) : toSlice ℓ f x = f x := by
  simp [toSlice, hx]

/-- Below the `ℓ`-slice, `toSlice ℓ f` outputs `false`. -/
theorem toSlice_of_weight_lt {ℓ : ℕ} (f : BitString n → Bool) {x : BitString n}
    (hx : weight x < ℓ) : toSlice ℓ f x = false :=
  (isSliceAt_toSlice ℓ f).1 x hx

/-- Above the `ℓ`-slice, `toSlice ℓ f` outputs `true`. -/
theorem toSlice_of_weight_gt {ℓ : ℕ} (f : BitString n → Bool) {x : BitString n}
    (hx : ℓ < weight x) : toSlice ℓ f x = true :=
  (isSliceAt_toSlice ℓ f).2 x hx

/-- If `f` is already an `ℓ`-slice function, `toSlice ℓ f = f`. -/
theorem IsSliceAt.toSlice_eq {ℓ : ℕ} {f : BitString n → Bool} (hf : IsSliceAt ℓ f) :
    toSlice ℓ f = f := by
  funext x
  rcases lt_trichotomy (weight x) ℓ with hlt | heq | hgt
  · rw [toSlice_of_weight_lt f hlt, hf.1 x hlt]
  · exact toSlice_of_weight_eq f heq
  · rw [toSlice_of_weight_gt f hgt, hf.2 x hgt]

/-- The `ℓ`-slice negation of `f`: negates `f` on inputs of weight `ℓ` and outputs `false` below
and `true` above `ℓ`. -/
def sliceNeg (ℓ : ℕ) (f : BitString n → Bool) : BitString n → Bool :=
  toSlice ℓ fun x ↦ !(f x)

/-- `sliceNeg ℓ f` is an `ℓ`-slice function. -/
theorem isSliceAt_sliceNeg (ℓ : ℕ) (f : BitString n → Bool) : IsSliceAt ℓ (sliceNeg ℓ f) :=
  isSliceAt_toSlice ℓ _

/-- On the `ℓ`-slice, `sliceNeg ℓ f x = !(f x)`. -/
@[simp]
theorem sliceNeg_of_weight_eq {ℓ : ℕ} (f : BitString n → Bool) {x : BitString n}
    (hx : weight x = ℓ) : sliceNeg ℓ f x = !(f x) :=
  toSlice_of_weight_eq _ hx

end SliceDefs

/-! ### Monotone Prefix/Suffix Threshold Synthesis and Berkowitz's Theorem -/

section MonotoneSynthesis

private def prefixThr {n m : ℕ} (idx : Fin m → Fin n) (i k : ℕ) (x : BitString n) : Bool :=
  decide (k ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val < i), (x (idx j)).toNat)

private def tableSet {n m : ℕ} (idx : Fin m → Fin n) (K t : ℕ) : Set (BitString n → Bool) :=
  {fun _ ↦ false, fun _ ↦ true} ∪
    {f | ∃ i ≤ t, ∃ k ≤ K, f = prefixThr idx i k}

/-- Dynamic-programming synthesis of all prefix thresholds `prefixThr idx i k` (`i ≤ m`, `k ≤ K`)
in `2 + 2 * m * K` monotone gates. -/
private theorem synthesis_prefixTable {n K : ℕ} :
    ∀ (m t : ℕ), t ≤ m → ∀ (idx : Fin m → Fin n),
      Synthesis Monotone.interpretation (inputs n) (tableSet idx K t) (2 + 2 * t * K) := by
  intro m t
  induction t with
  | zero =>
    intro _ idx
    have hconst : Synthesis Monotone.interpretation (inputs n)
        ({fun _ ↦ false, fun _ ↦ true} : Set (BitString n → Bool)) 2 := by
      simpa [Set.pair_comm] using
        (Synthesis.monotone_const (n := n) (s := inputs n) false).union
          (Synthesis.monotone_const (n := n) (s := inputs n) true)
    refine hconst.mono Set.Subset.rfl ?_ (by omega)
    intro f hf
    rcases hf with hc | ⟨i, hi, k, _, rfl⟩
    · exact hc
    · obtain rfl : i = 0 := by omega
      rcases k with _ | k
      · right; funext x; simp [prefixThr]
      · left; funext x; simp [prefixThr]
  | succ t ih =>
    intro ht idx
    have hprev := ih (by omega) idx
    let src := inputs n ∪ tableSet idx K t
    let stepFn (k : Fin K) : BitString n → Bool := prefixThr idx (t + 1) (k.val + 1)
    have hstep : Synthesis Monotone.interpretation src (Set.range stepFn) (2 * K) := by
      have hfam := Synthesis.family (I := Monotone.interpretation) (s := src) stepFn
        (fun _ ↦ 2) fun k ↦ ?_
      · refine hfam.mono Set.Subset.rfl Set.Subset.rfl ?_
        simp [Nat.mul_comm]
      · have hmem_hi : prefixThr idx t (k.val + 1) ∈ src :=
          Set.mem_union_right _ (Set.mem_union_right _ ⟨t, le_rfl, k.val + 1, by omega, rfl⟩)
        have hmem_lo : prefixThr idx t k.val ∈ src :=
          Set.mem_union_right _ (Set.mem_union_right _ ⟨t, le_rfl, k.val, by omega, rfl⟩)
        let j₀ : Fin m := ⟨t, by omega⟩
        have hmem_in : (fun x : BitString n ↦ x (idx j₀)) ∈ src :=
          Set.mem_union_left _ ⟨idx j₀, rfl⟩
        have hgate := (Synthesis.of_mem (I := Monotone.interpretation) hmem_hi).monotone_or
          ((Synthesis.of_mem hmem_in).monotone_and (Synthesis.of_mem hmem_lo))
        have hfun : (fun x : BitString n ↦
            prefixThr idx t (k.val + 1) x || (x (idx j₀) && prefixThr idx t k.val x)) =
            stepFn k := by
          funext x
          simp only [prefixThr, stepFn]
          have hfilt : Finset.univ.filter (fun j : Fin m ↦ j.val < t + 1) =
              insert j₀ (Finset.univ.filter (fun j : Fin m ↦ j.val < t)) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, j₀]
            omega
          have hnot : j₀ ∉ Finset.univ.filter (fun j : Fin m ↦ j.val < t) := by simp [j₀]
          rw [hfilt, Finset.sum_insert hnot]
          set S := ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val < t), (x (idx j)).toNat
          cases x (idx j₀) <;>
            (simp only [Bool.toNat_false, Bool.toNat_true, Bool.false_and, Bool.true_and,
              Bool.or_false]
             by_cases h1 : k.val + 1 ≤ S <;> by_cases h2 : k.val ≤ S <;>
               simp [h1, h2] <;> omega)
        rw [hfun] at hgate
        exact hgate
    refine (hprev.comp hstep).mono Set.Subset.rfl ?_ (by ring_nf; omega)
    intro f hf
    rcases hf with hc | ⟨i, hi, k, hk, rfl⟩
    · exact Set.mem_union_left _ (Set.mem_union_left _ hc)
    · rcases Nat.of_le_succ hi with hit | rfl
      · exact Set.mem_union_left _ (Set.mem_union_right _ ⟨i, hit, k, hk, rfl⟩)
      · rcases k with _ | k'
        · refine Set.mem_union_left _ (Set.mem_union_left _ (.inr ?_))
          funext x; simp [prefixThr]
        · exact Set.mem_union_right _ ⟨⟨k', by omega⟩, rfl⟩

/-- **Polynomial-size monotone threshold circuits**: for every `n, ℓ : ℕ`, there exists a monotone
circuit of size at most `2 * n ^ 2 + 2` computing `x ↦ decide (ℓ ≤ weight x)`. -/
theorem exists_monotone_threshold_circuit (n ℓ : ℕ) :
    ∃ c : Circuit Monotone.signature n 1,
      c.Computes Monotone.interpretation (single fun x ↦ decide (ℓ ≤ weight x)) ∧
      c.size ≤ 2 * n ^ 2 + 2 := by
  by_cases hℓ : ℓ ≤ n
  · have hsyn := synthesis_prefixTable (n := n) (K := ℓ) n n le_rfl id
    have hmem : (fun x : BitString n ↦ decide (ℓ ≤ weight x)) ∈ tableSet (id : Fin n →
      Fin n) ℓ n := by
      refine Set.mem_union_right _ ⟨n, le_rfl, ℓ, le_rfl, funext fun x ↦ ?_⟩
      simp only [prefixThr, id, weight_eq_sum_toNat]
      congr 2
      exact (Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl).symm
    exact (hsyn.mono Set.Subset.rfl (Set.singleton_subset_iff.mpr hmem)
      (by nlinarith)).exists_circuit
  · have hfn : (fun x : BitString n ↦ decide (ℓ ≤ weight x)) = fun _ ↦ false := by
      funext x
      have hlt : weight x < ℓ := (weight_le x).trans_lt (by simpa using lt_of_not_ge hℓ)
      simp [show ¬ (ℓ ≤ weight x) by omega]
    rw [hfn]
    exact ((Synthesis.monotone_const (n := n) (s := inputs n) false).mono
      Set.Subset.rfl Set.Subset.rfl (by omega)).exists_circuit

/-- Simultaneous monotone pseudo-complement and threshold circuit on `n` inputs (`ℓ ≤ n`) of size
at most `6 * n ^ 2 + 6 * n + 6`. -/
private theorem exists_pseudoComplement_circuit {n ℓ : ℕ} (hℓ : ℓ ≤ n) :
    ∃ pc : Circuit Monotone.signature n ((2 * n + 1) + 2),
      (∀ x : BitString n, weight x = ℓ →
        ∀ r : Fin (2 * n + 1),
          pc.eval Monotone.interpretation x (Fin.castAdd 2 r) = Monotone.railBitString x r) ∧
      (∀ x : BitString n,
        pc.eval Monotone.interpretation x (Fin.natAdd (2 * n + 1) 0) = decide (ℓ ≤ weight x)) ∧
      (∀ x : BitString n,
        pc.eval Monotone.interpretation x (Fin.natAdd (2 * n + 1) 1) =
          decide (ℓ + 1 ≤ weight x)) ∧
      pc.size ≤ 6 * n ^ 2 + 6 * n + 6 := by
  let rev : Fin n → Fin n := fun j ↦ ⟨n - 1 - j.val, by omega⟩
  have hP := synthesis_prefixTable (n := n) (K := ℓ + 1) n n le_rfl id
  have hS := synthesis_prefixTable (n := n) (K := ℓ) n n le_rfl rev
  have hPS := hP.union hS
  let src := inputs n ∪ (tableSet (id : Fin n → Fin n) (ℓ + 1) n ∪ tableSet rev ℓ n)
  let pseudo (i : Fin n) (x : BitString n) : Bool :=
    (List.finRange (ℓ + 1)).foldr
      (fun k acc ↦ (prefixThr id i.val k.val x && prefixThr rev (n - 1 - i.val) (ℓ - k.val) x) ||
        acc) false
  have hpseudo_syn : Synthesis Monotone.interpretation src (Set.range pseudo)
      (n * (2 * (ℓ + 1))) := by
    have hfam := Synthesis.family (I := Monotone.interpretation) (s := src) pseudo
      (fun _ ↦ 2 * (ℓ + 1)) fun i ↦ ?_
    · refine hfam.mono Set.Subset.rfl Set.Subset.rfl ?_
      simp
    · have hfalse : (fun _ : BitString n ↦ false) ∈ src :=
        Set.mem_union_right _ (Set.mem_union_left _ (Set.mem_union_left _ (.inl rfl)))
      have hfold := Synthesis.foldr (I := Monotone.interpretation) (s := src)
        (· || ·) 1
        (fun f g ↦ by
          simpa using (Synthesis.of_mem (s := {f, g}) (.inl rfl)).monotone_or
            (Synthesis.of_mem (.inr rfl)))
        (List.finRange (ℓ + 1))
        (f := fun k : Fin (ℓ + 1) ↦ fun x ↦
          prefixThr id i.val k.val x && prefixThr rev (n - 1 - i.val) (ℓ - k.val) x)
        (cost := fun _ ↦ 1)
        (Synthesis.of_mem hfalse)
        fun k _ ↦ by
          have h1 : prefixThr (id : Fin n → Fin n) i.val k.val ∈ src :=
            Set.mem_union_right _ (Set.mem_union_left _ (Set.mem_union_right _
              ⟨i.val, by omega, k.val, by omega, rfl⟩))
          have h2 : prefixThr rev (n - 1 - i.val) (ℓ - k.val) ∈ src :=
            Set.mem_union_right _ (Set.mem_union_right _ (Set.mem_union_right _
              ⟨n - 1 - i.val, by omega, ℓ - k.val, by omega, rfl⟩))
          simpa using (Synthesis.of_mem h1).monotone_and (Synthesis.of_mem h2)
      refine hfold.mono Set.Subset.rfl Set.Subset.rfl ?_
      simp [List.map_const', Nat.mul_comm]
      omega
  have hfull := (Synthesis.of_subset (I := Monotone.interpretation) (s := inputs n)
    Set.Subset.rfl).union (hPS.comp hpseudo_syn)
  let railFn (r : Fin (2 * n + 1)) : BitString n → Bool :=
    if hr0 : r.val = 0 then fun _ ↦ true
    else if (r.val - 1) % 2 = 0 then fun x ↦ x ⟨(r.val - 1) / 2, by omega⟩
    else pseudo ⟨(r.val - 1) / 2, by omega⟩
  let thrGe : BitString n → Bool := fun x ↦ decide (ℓ ≤ weight x)
  let thrGt : BitString n → Bool := fun x ↦ decide (ℓ + 1 ≤ weight x)
  let outFn : Fin ((2 * n + 1) + 2) → BitString n → Bool := Fin.append railFn ![thrGe, thrGt]
  have hcost : 0 + (2 + 2 * n * (ℓ + 1) + (2 + 2 * n * ℓ) + n * (2 * (ℓ + 1))) ≤
      6 * n ^ 2 + 6 * n + 6 := by nlinarith
  have hfilt_all : Finset.univ.filter (fun a : Fin n ↦ a.val < n) = Finset.univ :=
    Finset.filter_true_of_mem fun a _ ↦ a.isLt
  have hrange : Set.range outFn ⊆ inputs n ∪
      ((tableSet (id : Fin n → Fin n) (ℓ + 1) n ∪ tableSet rev ℓ n) ∪ Set.range pseudo) := by
    rintro _ ⟨j, rfl⟩
    refine Fin.addCases (fun r ↦ ?_) (fun t ↦ ?_) j
    · simp only [outFn, Fin.append_left, railFn]
      split_ifs
      · exact Set.mem_union_right _ (Set.mem_union_left _ (Set.mem_union_left _
          (Set.mem_union_left _ (.inr rfl))))
      · exact Set.mem_union_left _ ⟨_, rfl⟩
      · exact Set.mem_union_right _ (Set.mem_union_right _ ⟨_, rfl⟩)
    · simp only [outFn, Fin.append_right]
      fin_cases t
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        refine Set.mem_union_right _ (Set.mem_union_left _ (Set.mem_union_left _
          (Set.mem_union_right _ ⟨n, le_rfl, ℓ, by omega, funext fun x ↦ ?_⟩)))
        simp only [thrGe, prefixThr, id, hfilt_all, weight_eq_sum_toNat]
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        refine Set.mem_union_right _ (Set.mem_union_left _ (Set.mem_union_left _
          (Set.mem_union_right _ ⟨n, le_rfl, ℓ + 1, le_rfl, funext fun x ↦ ?_⟩)))
        simp only [thrGt, prefixThr, id, hfilt_all, weight_eq_sum_toNat]
  obtain ⟨pc, hpc, hsz⟩ := (hfull.mono Set.Subset.rfl hrange hcost).exists_circuit_outputs
  have hfoldr_or : ∀ (l : List (Fin (ℓ + 1))) (p : Fin (ℓ + 1) → Bool),
      l.foldr (fun a acc ↦ p a || acc) false = true ↔ ∃ a ∈ l, p a = true := by
    intro l p
    induction l with
    | nil => simp
    | cons a l ih => simp [Bool.or_eq_true, ih]
  refine ⟨pc, fun x hwx r ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, hsz⟩
  · rw [congrFun (hpc x) (Fin.castAdd 2 r)]
    simp only [outFn, Fin.append_left, railFn]
    by_cases hr0 : r.val = 0
    · have h0 : r = 0 := Fin.ext hr0
      subst h0; simp [Monotone.railBitString, Monotone.railBits, List.getD]
    · simp only [hr0, ↓reduceDIte]
      let i : Fin n := ⟨(r.val - 1) / 2, by omega⟩
      by_cases hpar : (r.val - 1) % 2 = 0
      · simp only [hpar, ↓reduceIte]
        have hreq : r.val = Monotone.railWire true i.val := by dsimp [Monotone.railWire, i]; omega
        have hrb := Monotone.getD_railBits_true (List.ofFn x) (w := i.val) (by simp)
        change x i = (Monotone.railBits (List.ofFn x)).getD r.val false
        rw [hreq, hrb, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
        simp [i.isLt]
      · simp only [hpar, ↓reduceIte]
        have hreq : r.val = Monotone.railWire false i.val := by dsimp [Monotone.railWire, i]; omega
        have hrb := Monotone.getD_railBits_false (List.ofFn x) (w := i.val) (by simp)
        change pseudo i x = (Monotone.railBits (List.ofFn x)).getD r.val false
        rw [hreq, hrb, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
        simp only [i.isLt, ↓reduceDIte, Option.getD_some]
        change pseudo i x = !(x i)
        rw [Bool.eq_iff_iff]
        simp only [pseudo, hfoldr_or, List.mem_finRange, true_and, Bool.and_eq_true,
          prefixThr, id, decide_eq_true_iff]
        have hrev_eq :
            (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < n - 1 - i.val),
              (x (rev j)).toNat) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.val < j.val), (x j).toNat := by
          refine Finset.sum_bij (fun j _ ↦ rev j)
            (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have := (Finset.mem_filter.mp hj).2; dsimp [rev]; omega⟩)
            (fun a ha b hb h ↦ Fin.ext (by
              have := (Finset.mem_filter.mp ha).2
              have := (Finset.mem_filter.mp hb).2
              have hv := congrArg Fin.val h; dsimp [rev] at hv; omega))
            (fun j hj ↦ ⟨⟨n - 1 - j.val, by omega⟩, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hj).2; simp; omega⟩,
              Fin.ext (by have := (Finset.mem_filter.mp hj).2; dsimp [rev]; omega)⟩)
            (fun _ _ ↦ rfl)
        rw [hrev_eq]
        set A := ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < i.val), (x j).toNat
        set B := ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.val < j.val), (x j).toNat
        have hAB : A + (x i).toNat + B = ℓ := by
          rw [← hwx, weight_eq_sum_toNat, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
          have her : Finset.univ.erase i =
              Finset.univ.filter (fun j : Fin n ↦ j.val < i.val) ∪
              Finset.univ.filter (fun j : Fin n ↦ i.val < j.val) := by
            ext j; simp [Fin.ext_iff]
          have hdj : Disjoint (Finset.univ.filter (fun j : Fin n ↦ j.val < i.val))
              (Finset.univ.filter (fun j : Fin n ↦ i.val < j.val)) :=
            Finset.disjoint_left.mpr fun j h1 h2 ↦ by
              have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
          rw [her, Finset.sum_union hdj]; omega
        constructor
        · rintro ⟨k, hk1, hk2⟩
          cases hxi : x i <;> simp_all; omega
        · intro hnot
          have hxi : x i = false := by simpa using hnot
          have hAB' : A + B = ℓ := by simp [hxi] at hAB; omega
          exact ⟨⟨A, by omega⟩, le_rfl, by simp; omega⟩
  · simpa [outFn, thrGe] using congrFun (hpc x) (Fin.natAdd (2 * n + 1) 0)
  · simpa [outFn, thrGt] using congrFun (hpc x) (Fin.natAdd (2 * n + 1) 1)

/-- **Multi-output `ℓ`-slice monotonization**: for any De Morgan circuit
`c : Circuit Boolean.signature n m` and any `ℓ : ℕ`, there exists a monotone circuit
`cMon : Circuit Monotone.signature n m` of size at most
`2 * c.size + 6 * n ^ 2 + 6 * n + 2 * m + 6` computing
`toSlice ℓ (fun y ↦ c.eval Boolean.interpretation y j)` on every output `j : Fin m`. -/
theorem exists_monotone_toSlice_of_circuit {n m : ℕ} (c : Circuit Boolean.signature n m)
    (ℓ : ℕ) :
    ∃ cMon : Circuit Monotone.signature n m,
      (∀ (x : BitString n) (j : Fin m),
        cMon.eval Monotone.interpretation x j =
          toSlice ℓ (fun y ↦ c.eval Boolean.interpretation y j) x) ∧
      cMon.size ≤ 2 * c.size + 6 * n ^ 2 + 6 * n + 2 * m + 6 := by
  by_cases hℓ : ℓ ≤ n
  · obtain ⟨pc, hrail, hge, hgt, hpcsz⟩ := exists_pseudoComplement_circuit hℓ
    let feed : Fin (2 * n + 1) → Wire n pc.size := fun r ↦ pc.outputs (Fin.castAdd 2 r)
    let dr : Circuit Monotone.signature (2 * n + 1) m := Monotone.dualRail c
    -- Combine `dr` outputs with the two threshold outputs of `pc` in one `(m + 2)`-output circuit.
    let mid : Circuit Monotone.signature n (m + 2) :=
      ⟨pc.program.append feed dr.program,
       Fin.append (fun j ↦ Program.appendedWire feed (dr.outputs j))
         (fun t ↦ (pc.outputs (Fin.natAdd (2 * n + 1) t)).castAdd dr.size)⟩
    have hmid_sz : mid.size = pc.size + 2 * c.size := by
      change pc.size + dr.size = _
      rw [Monotone.size_dualRail]
    -- Clamp circuit on `m + 2` inputs: output `j` is `(in j && in m) || in (m + 1)`, size `2 * m`.
    have hclamp_syn : Synthesis Monotone.interpretation (inputs (m + 2))
        (Set.range fun j : Fin m ↦ fun z : BitString (m + 2) ↦
          (z (Fin.castAdd 2 j) && z (Fin.natAdd m 0)) || z (Fin.natAdd m 1)) (2 * m) := by
      have hfam := Synthesis.family (I := Monotone.interpretation) (s := inputs (m + 2))
        (fun j : Fin m ↦ fun z : BitString (m + 2) ↦
          (z (Fin.castAdd 2 j) && z (Fin.natAdd m 0)) || z (Fin.natAdd m 1))
        (fun _ ↦ 2) fun j ↦ by
          simpa using ((Synthesis.of_mem (s := inputs (m + 2)) ⟨Fin.castAdd 2 j, rfl⟩).monotone_and
            (Synthesis.of_mem ⟨Fin.natAdd m 0, rfl⟩)).monotone_or
            (Synthesis.of_mem ⟨Fin.natAdd m 1, rfl⟩)
      exact hfam.mono Set.Subset.rfl Set.Subset.rfl (by simp [Nat.mul_comm])
    obtain ⟨cl, hcl, hclsz⟩ := hclamp_syn.exists_circuit_outputs
    refine ⟨cl.comp mid, fun x j ↦ ?_, ?_⟩
    · rw [Circuit.eval_comp, congrFun (hcl _) j]
      have hmid_ge : mid.eval Monotone.interpretation x (Fin.natAdd m 0) =
          decide (ℓ ≤ weight x) := by
        simp only [mid, Circuit.eval, Fin.append_right]
        exact (Program.trace_append_castAdd _ _ _ x _ _).trans (hge x)
      have hmid_gt : mid.eval Monotone.interpretation x (Fin.natAdd m 1) =
          decide (ℓ + 1 ≤ weight x) := by
        simp only [mid, Circuit.eval, Fin.append_right]
        exact (Program.trace_append_castAdd _ _ _ x _ _).trans (hgt x)
      rw [hmid_ge, hmid_gt]
      rcases lt_trichotomy (weight x) ℓ with hlt | heq | hgt'
      · have h1 : ¬ (ℓ ≤ weight x) := by omega
        have h2 : ¬ (ℓ + 1 ≤ weight x) := by omega
        simp [toSlice, h1, h2]
      · have h1 : ℓ ≤ weight x := by omega
        have h2 : ¬ (ℓ + 1 ≤ weight x) := by omega
        have hmid_j : mid.eval Monotone.interpretation x (Fin.castAdd 2 j) =
            c.eval Boolean.interpretation x j := by
          simp only [mid, Circuit.eval, Fin.append_left]
          rw [Program.trace_append_appendedWire]
          have hfeed : (fun r ↦ pc.program.trace Monotone.interpretation x
              (pc.outputs (Fin.castAdd 2 r))) = Monotone.railBitString x := funext (hrail x heq)
          rw [hfeed]
          exact Monotone.eval_dualRail c x j
        simp [toSlice, h1, h2, hmid_j]
      · have h2 : ℓ + 1 ≤ weight x := by omega
        simp [toSlice, h2]
    · rw [Circuit.size_comp, hmid_sz]
      omega
  · obtain ⟨cFalse, hcF, hszF⟩ :=
      (Synthesis.monotone_const (n := n) (s := inputs n) false).exists_circuit
    refine ⟨cFalse.comapOutputs fun _ ↦ 0, fun x j ↦ ?_, ?_⟩
    · have hlt : weight x < ℓ := (weight_le x).trans_lt (by simpa using lt_of_not_ge hℓ)
      rw [toSlice_of_weight_lt _ hlt, Circuit.eval_comapOutputs, Function.comp_apply,
        congrFun (hcF x) 0, single_apply]
    · rw [Circuit.comapOutputs_size]
      omega

/-- **Berkowitz's Slice Function Theorem**: for every `n : ℕ` and every Boolean slice function
`g : BitString n → Bool`, there is a monotone circuit computing `g` of size at most
`2 * complexity Boolean.interpretation (single g) + 12 * n ^ 2 * Nat.log 2 n`; equivalently
`ecomplexity Monotone.interpretation (single g) ≤ ↑(2 * C(g) + 12 * n ^ 2 * Nat.log 2 n)`. -/
theorem berkowitz_monotone_complexity_le {n : ℕ} {g : BitString n → Bool} (hg : IsSlice g) :
    ecomplexity Monotone.interpretation (single g) ≤
      ((2 * complexity Boolean.interpretation (single g) +
        12 * n ^ 2 * Nat.log 2 n : ℕ) : ℕ∞) := by
  rw [ecomplexity_le_iff]
  obtain ⟨ℓ, hℓ⟩ := hg
  obtain ⟨c, hc, hcs⟩ := exists_computes_size_eq_complexity (f := g)
  rcases n with _ | _ | n'
  · obtain ⟨cm, hcm, hcms⟩ :=
      (Synthesis.monotone_const (n := 0) (s := inputs 0) (g Fin.elim0)).exists_circuit
    have hpos : 1 ≤ c.size := by
      rcases hsz : c.size with _ | s
      · exact (c.outputs 0).rec (fun i ↦ i.elim0) (fun i ↦ (hsz ▸ i).elim0)
      · omega
    refine ⟨cm, fun x ↦ funext fun j ↦ ?_, by omega⟩
    have hx : x = Fin.elim0 := funext fun i ↦ i.elim0
    rw [congrFun (hcm x) j, single_apply, single_apply, hx]
  · have hmono := hℓ.monotone
    have h01 : g ![false] ≤ g ![true] := hmono fun i ↦ by rw [Fin.eq_zero i]; decide
    cases hb0 : g ![false] <;> cases hb1 : g ![true]
    · obtain ⟨cm, hcm, hcms⟩ :=
        (Synthesis.monotone_const (n := 1) (s := inputs 1) false).exists_circuit
      have hgf : ∀ x : BitString 1, g x = false := fun x ↦ by
        have hx : x = ![x 0] := funext fun i ↦ by rw [Fin.eq_zero i]; rfl
        rw [hx]; cases x 0 <;> assumption
      have hpos : 1 ≤ c.size := by
        by_contra h0
        have hsz : c.size = 0 := by omega
        rcases hw : c.outputs 0 with i | i
        · have ht := congrFun (hc ![true]) 0
          simp only [Circuit.eval, hw, single_apply, hgf] at ht
          have htr : c.program.trace Boolean.interpretation ![true] (.input i) = true := by
            rw [Fin.eq_zero i]; rfl
          exact Bool.false_ne_true (htr.symm.trans ht).symm
        · exact (hsz ▸ i).elim0
      exact ⟨cm, fun x ↦ funext fun j ↦ (congrFun (hcm x) j).trans (hgf x).symm, by omega⟩
    · refine ⟨Circuit.wiring Monotone.signature fun _ ↦ 0, fun x ↦ funext fun j ↦ ?_, by simp⟩
      simp only [Circuit.eval_wiring, Function.comp_apply, single_apply]
      have hx : x = ![x 0] := funext fun i ↦ by rw [Fin.eq_zero i]; rfl
      conv_rhs => rw [hx]
      cases x 0 <;> simp [hb0, hb1]
    · rw [hb0, hb1] at h01; exact absurd h01 not_true_le_false
    · obtain ⟨cm, hcm, hcms⟩ :=
        (Synthesis.monotone_const (n := 1) (s := inputs 1) true).exists_circuit
      have hgt : ∀ x : BitString 1, g x = true := fun x ↦ by
        have hx : x = ![x 0] := funext fun i ↦ by rw [Fin.eq_zero i]; rfl
        rw [hx]; cases x 0 <;> assumption
      have hpos : 1 ≤ c.size := by
        by_contra h0
        have hsz : c.size = 0 := by omega
        rcases hw : c.outputs 0 with i | i
        · have hf := congrFun (hc ![false]) 0
          simp only [Circuit.eval, hw, single_apply, hgt] at hf
          have htr : c.program.trace Boolean.interpretation ![false] (.input i) = false := by
            rw [Fin.eq_zero i]; rfl
          exact Bool.false_ne_true (htr.symm.trans hf)
        · exact (hsz ▸ i).elim0
      exact ⟨cm, fun x ↦ funext fun j ↦ (congrFun (hcm x) j).trans (hgt x).symm, by omega⟩
  · obtain ⟨cm, hcm, hcms⟩ := exists_monotone_toSlice_of_circuit c ℓ
    have hcomp : cm.Computes Monotone.interpretation (single g) := fun x ↦ by
      funext j
      rw [Fin.eq_zero j, hcm x 0, single_apply]
      have hcg : (fun y ↦ c.eval Boolean.interpretation y 0) = g :=
        funext fun y ↦ (congrFun (hc y) 0).trans (single_apply g y 0)
      rw [hcg, hℓ.toSlice_eq]
    have hlog : 1 ≤ Nat.log 2 (n' + 1 + 1) := Nat.log_pos (by omega) (by omega)
    have hquad : 6 * (n' + 1 + 1) ^ 2 + 6 * (n' + 1 + 1) + 2 * 1 + 6 ≤
        12 * (n' + 1 + 1) ^ 2 * 1 := by nlinarith
    have hmul : 12 * (n' + 1 + 1) ^ 2 * 1 ≤
        12 * (n' + 1 + 1) ^ 2 * Nat.log 2 (n' + 1 + 1) := Nat.mul_le_mul_left _ hlog
    exact ⟨cm, hcomp, by omega⟩

end MonotoneSynthesis

end PaperLib.BooleanSlice
