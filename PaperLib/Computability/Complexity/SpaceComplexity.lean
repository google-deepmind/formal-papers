module

public import PaperLib.Computability.Complexity.BinaryArith.Basic
public import PaperLib.Computability.Complexity.BinaryNat
public import PaperLib.Computability.Complexity.MiddleStep
public import Mathlib.Data.Rat.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Binary Encodings, Work-Tape Space Complexity, and Digraph Reachability

This module develops three paper-independent complexity-theoretic foundations under standard Lean
axioms, extending `PaperLib.Computability.Complexity.BinaryArith.Basic`,
`PaperLib.Computability.Complexity.BinaryNat`,
`PaperLib.Computability.Complexity.PolynomialTime.Defs`, and
`PaperLib.Computability.Complexity.MiddleStep`:

1. **Canonical binary encodings and binary sizes for `ℤ`, `ℚ`, and `Fin d → ℚ`**:
   reusing `Computability.encodeBinaryInt` from `BinaryArith.Basic`, defining
   `Computability.encodeBinaryRatPair` and `Computability.encodeBinaryRatVec`, their injectivity
   proofs (`encodeProdList_injective`, `encodeBinaryRatPair_injective`,
   `encodeBinaryRatVec_injective`), and bit-length functions `binarySizeNat`, `binarySizeInt`,
   `binarySizeRat`, and `binarySizeRatVec` with positivity and logarithmic upper bounds.
2. **Read-only-input work-tape Turing machines and space complexity classes**:
   offline nondeterministic Turing machines `Computability.SpaceTM` with read-only input tape
   and two-way work tape, `HeadMove`, `SpaceTM.Cfg`, `SpaceTM.UsesSpaceAtMost`,
   `SpaceTM.SpaceCfg`, `SpaceTM.Step`, `SpaceTM.StepWithinSpace`, `SpaceTM.Accepts`,
   `SpaceTM.Rejects`, `SpaceTM.AcceptsInSpace`, `SpaceTM.RejectsInSpace`,
   `SpaceTM.DecidesInSpace`, and space classes `InNSPACE`, `InNLOGSPACE`, `InCoNLOGSPACE`, and
   `InWorkDSPACE`, with monotonicity, `InWorkDSPACE ⊆ InNSPACE`, deterministic complement
   closure, empty/universal membership, exact finite configuration cardinality
   `|Q| * (n + 1) * (2 * S + 1) * (|W| + 1) ^ (2 * S + 1)`, and `SpaceTM.configDigraph`.
3. **Directed graph reachability problems and deterministic digraphs**:
   `Digraph.IsDeterministic`, `Digraph.Reaches`, `Digraph.logSize`, `Digraph.ReachInstance`,
   `Digraph.pathSet`, `Digraph.noPathSet`, `Digraph.noPathSet_eq_compl_pathSet`,
   `Digraph.savitchDec_decides_pathSet`, `Digraph.exists_mem_pathSet`, and
   `Digraph.exists_mem_noPathSet`.
-/

public section

namespace Computability

/-! ### Section 1: Canonical Binary Encodings and Binary Size -/

section BinaryEncodings

/-- Injectivity of `Computability.encodeProdList` whenever both component encodings are
injective. -/
theorem encodeProdList_injective {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    (ha : Function.Injective ea) (hb : Function.Injective eb) :
    Function.Injective (encodeProdList ea eb) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  rw [encodeProdList_apply, encodeProdList_apply] at h
  have hleft := congrArg
    (List.filterMap fun s : αΓ ⊕ βΓ ↦ match s with | Sum.inl x => some x | Sum.inr _ => none) h
  have hright := congrArg
    (List.filterMap fun s : αΓ ⊕ βΓ ↦ match s with | Sum.inl _ => none | Sum.inr y => some y) h
  simp only [List.filterMap_append, List.filterMap_map] at hleft hright
  have hfl : ∀ l : List αΓ, l.filterMap (fun x ↦ some x) = l := fun l ↦ by
    induction l <;> simp [*]
  have hfr : ∀ l : List βΓ, l.filterMap (fun y ↦ some y) = l := fun l ↦ by
    induction l <;> simp [*]
  have hnl : ∀ l : List βΓ, l.filterMap (fun _ ↦ (none : Option αΓ)) = [] := fun l ↦ by
    induction l <;> simp [*]
  have hnr : ∀ l : List αΓ, l.filterMap (fun _ ↦ (none : Option βΓ)) = [] := fun l ↦ by
    induction l <;> simp [*]
  change (ea a₁).filterMap some ++ (eb b₁).filterMap (fun _ ↦ none) =
    (ea a₂).filterMap some ++ (eb b₂).filterMap (fun _ ↦ none) at hleft
  change (ea a₁).filterMap (fun _ ↦ none) ++ (eb b₁).filterMap some =
    (ea a₂).filterMap (fun _ ↦ none) ++ (eb b₂).filterMap some at hright
  rw [hfl, hfl, hnl, hnl, List.append_nil, List.append_nil] at hleft
  rw [hnr, hnr, hfr, hfr, List.nil_append, List.nil_append] at hright
  exact Prod.ext (ha hleft) (hb hright)

/-- Every integer binary encoding has strictly positive length. -/
theorem length_encodeBinaryInt_pos (z : ℤ) : 0 < (encodeBinaryInt z).length := by
  rw [length_encodeBinaryInt]; exact Nat.succ_pos _

/-- Tagged-pair binary encoding of a rational number `q : ℚ` via `encodeProdList`. -/
def encodeBinaryRatPair (q : ℚ) : List (Bool ⊕ Bool) :=
  encodeProdList encodeBinaryInt encodeBinaryNat (q.num, q.den)

/-- Definitional unfolding of `Computability.encodeBinaryRatPair`. -/
lemma encodeBinaryRatPair_def (q : ℚ) :
    encodeBinaryRatPair q = encodeProdList encodeBinaryInt encodeBinaryNat (q.num, q.den) := by rfl

/-- `Computability.encodeBinaryRatPair` is injective. -/
theorem encodeBinaryRatPair_injective : Function.Injective encodeBinaryRatPair := by
  intro q₁ q₂ h
  rw [encodeBinaryRatPair_def, encodeBinaryRatPair_def] at h
  have hp := encodeProdList_injective encodeBinaryInt_injective encodeBinaryNat_injective h
  exact Rat.ext (congrArg Prod.fst hp) (congrArg Prod.snd hp)

/-- Length formula for `Computability.encodeBinaryRatPair`. -/
@[simp, grind =] lemma length_encodeBinaryRatPair (q : ℚ) :
    (encodeBinaryRatPair q).length =
      (encodeBinaryInt q.num).length + (encodeBinaryNat q.den).length :=
  by rw [encodeBinaryRatPair_def, length_encodeProdList]

/-- Every rational binary pair encoding has strictly positive length. -/
theorem length_encodeBinaryRatPair_pos (q : ℚ) : 0 < (encodeBinaryRatPair q).length := by
  rw [length_encodeBinaryRatPair]; have h := length_encodeBinaryInt_pos q.num; omega

/-- Logarithmic upper bound on `(encodeBinaryRatPair q).length`. -/
theorem length_encodeBinaryRatPair_le (q : ℚ) :
    (encodeBinaryRatPair q).length ≤ Nat.log 2 q.num.natAbs + Nat.log 2 q.den + 3 := by
  rw [length_encodeBinaryRatPair]
  have h1 := length_encodeBinaryInt_le q.num
  have h2 := length_encodeBinaryNat_le q.den
  omega

private lemma map_some_append_none_inj {α : Type*} {l₁ l₂ : List α} {r₁ r₂ : List (Option α)}
    (h : l₁.map some ++ none :: r₁ = l₂.map some ++ none :: r₂) :
    l₁ = l₂ ∧ r₁ = r₂ := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ with | nil => simpa using h | cons _ _ => simp at h
  | cons a as ih =>
    cases l₂ with
    | nil => simp at h
    | cons b bs =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq, Option.some.injEq] at h
      obtain ⟨rfl, hrest⟩ := h
      obtain ⟨rfl, rfl⟩ := ih hrest
      exact ⟨rfl, rfl⟩

private lemma delimitedFlatMap_injective {α : Type*} :
    Function.Injective (fun xs : List (List α) ↦ xs.flatMap fun l ↦ l.map some ++ [none]) := by
  intro xs ys h
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => simp [List.flatMap_cons] at h
  | cons x xs ih =>
    cases ys with
    | nil => simp [List.flatMap_cons] at h
    | cons y ys =>
      simp only [List.flatMap_cons, List.append_assoc, List.singleton_append] at h
      obtain ⟨rfl, hrest⟩ := map_some_append_none_inj h
      exact congrArg (x :: ·) (ih hrest)

/-- Delimited canonical binary encoding of a rational vector `x : Fin d → ℚ`, embedding symbols
via `some` and terminating each coordinate block with `none`. -/
def encodeBinaryRatVec {d : ℕ} (x : Fin d → ℚ) : List (Option (Bool ⊕ Bool)) :=
  (List.finRange d).flatMap fun i ↦ (encodeBinaryRatPair (x i)).map some ++ [none]

/-- Definitional unfolding of `Computability.encodeBinaryRatVec`. -/
lemma encodeBinaryRatVec_def {d : ℕ} (x : Fin d → ℚ) :
    encodeBinaryRatVec x =
      (List.finRange d).flatMap fun i ↦ (encodeBinaryRatPair (x i)).map some ++ [none] := by rfl

/-- `Computability.encodeBinaryRatVec` is injective for every dimension `d : ℕ`. -/
theorem encodeBinaryRatVec_injective {d : ℕ} : Function.Injective (@encodeBinaryRatVec d) := by
  intro x y h
  rw [encodeBinaryRatVec_def, encodeBinaryRatVec_def] at h
  have hmap :
      ((List.finRange d).map fun i ↦ encodeBinaryRatPair (x i)).flatMap
        (fun l ↦ l.map some ++ [none]) =
      ((List.finRange d).map fun i ↦ encodeBinaryRatPair (y i)).flatMap
        (fun l ↦ l.map some ++ [none]) := by
    simpa [List.flatMap_map] using h
  have hlist := delimitedFlatMap_injective hmap
  funext i
  have hget : ((List.finRange d).map fun j ↦ encodeBinaryRatPair (x j))[i.val]'(by simp) =
      ((List.finRange d).map fun j ↦ encodeBinaryRatPair (y j))[i.val]'(by simp) := by
    simp [hlist]
  simp only [List.getElem_map, List.getElem_finRange] at hget
  exact encodeBinaryRatPair_injective hget

/-- Length formula for `Computability.encodeBinaryRatVec`. -/
@[simp, grind =] lemma length_encodeBinaryRatVec {d : ℕ} (x : Fin d → ℚ) :
    (encodeBinaryRatVec x).length = ∑ i : Fin d, ((encodeBinaryRatPair (x i)).length + 1) := by
  rw [encodeBinaryRatVec_def, List.length_flatMap, Fin.sum_univ_def]
  congr 1; simp

/-- Binary bit-length of a natural number `n : ℕ`. -/
def binarySizeNat (n : ℕ) : ℕ := (encodeBinaryNat n).length

/-- Definitional unfolding of `Computability.binarySizeNat`. -/
lemma binarySizeNat_def (n : ℕ) : binarySizeNat n = (encodeBinaryNat n).length := by rfl

/-- The binary size of `0 : ℕ` is `0`. -/
@[simp, grind =] lemma binarySizeNat_zero : binarySizeNat 0 = 0 := by simp [binarySizeNat_def]

/-- Every positive natural number has strictly positive binary size. -/
theorem binarySizeNat_pos {n : ℕ} (hn : 0 < n) : 0 < binarySizeNat n := by
  by_contra h
  have hzero : (encodeBinaryNat n).length = 0 := by rw [binarySizeNat_def] at h; omega
  have hnil : encodeBinaryNat n = [] := List.eq_nil_of_length_eq_zero hzero
  have h0 : n = 0 := encodeBinaryNat_injective (by rw [hnil, encodeBinaryNat_zero])
  omega

/-- Logarithmic upper bound on `Computability.binarySizeNat`. -/
theorem binarySizeNat_le (n : ℕ) : binarySizeNat n ≤ Nat.log 2 n + 1 := by
  rw [binarySizeNat_def]; exact length_encodeBinaryNat_le n

/-- Binary bit-length of an integer `z : ℤ`. -/
def binarySizeInt (z : ℤ) : ℕ := (encodeBinaryInt z).length

/-- Definitional unfolding of `Computability.binarySizeInt`. -/
lemma binarySizeInt_def (z : ℤ) : binarySizeInt z = (encodeBinaryInt z).length := by rfl

/-- Decomposition of `binarySizeInt z` into sign bit plus `binarySizeNat z.natAbs`. -/
@[simp, grind =] lemma binarySizeInt_eq (z : ℤ) : binarySizeInt z = binarySizeNat z.natAbs + 1 := by
  rw [binarySizeInt_def, binarySizeNat_def, length_encodeBinaryInt]

/-- Every integer has strictly positive binary size. -/
theorem binarySizeInt_pos (z : ℤ) : 0 < binarySizeInt z := by
  rw [binarySizeInt_def]; exact length_encodeBinaryInt_pos z

/-- Logarithmic upper bound on `Computability.binarySizeInt`. -/
theorem binarySizeInt_le (z : ℤ) : binarySizeInt z ≤ Nat.log 2 z.natAbs + 2 := by
  rw [binarySizeInt_def]; exact length_encodeBinaryInt_le z

/-- Binary bit-length of a rational number `q : ℚ`. -/
def binarySizeRat (q : ℚ) : ℕ := (encodeBinaryRatPair q).length

/-- Definitional unfolding of `Computability.binarySizeRat`. -/
lemma binarySizeRat_def (q : ℚ) : binarySizeRat q = (encodeBinaryRatPair q).length := by rfl

/-- Decomposition of `binarySizeRat q` into numerator and denominator binary sizes. -/
@[simp, grind =] lemma binarySizeRat_eq (q : ℚ) :
    binarySizeRat q = binarySizeInt q.num + binarySizeNat q.den := by
  rw [binarySizeRat_def, binarySizeInt_def, binarySizeNat_def, length_encodeBinaryRatPair]

/-- Every rational number has strictly positive binary size. -/
theorem binarySizeRat_pos (q : ℚ) : 0 < binarySizeRat q := by
  rw [binarySizeRat_def]; exact length_encodeBinaryRatPair_pos q

/-- Every rational number has binary size at least `2`. -/
theorem two_le_binarySizeRat (q : ℚ) : 2 ≤ binarySizeRat q := by
  rw [binarySizeRat_eq]
  have hnum := binarySizeInt_pos q.num
  have hden := binarySizeNat_pos q.den_pos
  omega

/-- Logarithmic upper bound on `Computability.binarySizeRat`. -/
theorem binarySizeRat_le (q : ℚ) :
    binarySizeRat q ≤ Nat.log 2 q.num.natAbs + Nat.log 2 q.den + 3 := by
  rw [binarySizeRat_def]; exact length_encodeBinaryRatPair_le q

/-- Binary bit-length of a rational vector `x : Fin d → ℚ`. -/
def binarySizeRatVec {d : ℕ} (x : Fin d → ℚ) : ℕ := (encodeBinaryRatVec x).length

/-- Definitional unfolding of `Computability.binarySizeRatVec`. -/
lemma binarySizeRatVec_def {d : ℕ} (x : Fin d → ℚ) :
    binarySizeRatVec x = (encodeBinaryRatVec x).length := by rfl

/-- Decomposition of `binarySizeRatVec x` as the sum of delimited coordinate binary sizes. -/
@[simp, grind =] lemma binarySizeRatVec_eq {d : ℕ} (x : Fin d → ℚ) :
    binarySizeRatVec x = ∑ i : Fin d, (binarySizeRat (x i) + 1) := by
  rw [binarySizeRatVec_def, length_encodeBinaryRatVec]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [binarySizeRat_def]

/-- A `d`-dimensional rational vector encoding has length at least `d`. -/
theorem le_binarySizeRatVec {d : ℕ} (x : Fin d → ℚ) : d ≤ binarySizeRatVec x := by
  rw [binarySizeRatVec_eq]
  calc
    d = ∑ _i : Fin d, 1 := by simp
    _ ≤ ∑ i : Fin d, (binarySizeRat (x i) + 1) :=
      Finset.sum_le_sum fun _ _ ↦ Nat.le_add_left 1 _

/-- Each coordinate's rational binary size is bounded by the vector's binary size. -/
theorem binarySizeRat_le_binarySizeRatVec {d : ℕ} (x : Fin d → ℚ) (i : Fin d) :
    binarySizeRat (x i) ≤ binarySizeRatVec x := by
  rw [binarySizeRatVec_eq]
  calc
    binarySizeRat (x i) ≤ binarySizeRat (x i) + 1 := Nat.le_succ _
    _ ≤ ∑ j : Fin d, (binarySizeRat (x j) + 1) :=
      Finset.single_le_sum (f := fun j ↦ binarySizeRat (x j) + 1)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

end BinaryEncodings

/-! ### Section 2: Read-Only-Input Work-Tape Space Machines and Complexity Classes -/

section SpaceMachines

/-- One-step tape head movement direction: left (`-1`), stay (`0`), or right (`+1`). -/
inductive HeadMove : Type
  | left
  | stay
  | right
  deriving DecidableEq, Repr

/-- Signed integer displacement associated with a `HeadMove`. -/
def HeadMove.toInt : HeadMove → ℤ
  | .left => -1
  | .stay => 0
  | .right => 1

/-- Definitional unfolding of `HeadMove.toInt`. -/
lemma HeadMove.toInt_def (d : HeadMove) :
    d.toInt = match d with | .left => -1 | .stay => 0 | .right => 1 := by rfl

/-- Left head movement has integer displacement `-1`. -/
@[simp, grind =] lemma HeadMove.toInt_left : HeadMove.left.toInt = -1 := by rfl

/-- Stationary head movement has integer displacement `0`. -/
@[simp, grind =] lemma HeadMove.toInt_stay : HeadMove.stay.toInt = 0 := by rfl

/-- Right head movement has integer displacement `1`. -/
@[simp, grind =] lemma HeadMove.toInt_right : HeadMove.right.toInt = 1 := by rfl

/-- Clamped natural-number head movement on the read-only input interval `[0, bound]`. -/
def HeadMove.moveNat (p bound : ℕ) : HeadMove → ℕ
  | .left => p - 1
  | .stay => p
  | .right => min bound (p + 1)

/-- Definitional unfolding of `HeadMove.moveNat`. -/
lemma HeadMove.moveNat_def (p bound : ℕ) (d : HeadMove) :
    d.moveNat p bound =
      match d with | .left => p - 1 | .stay => p | .right => min bound (p + 1) := by rfl

/-- Left clamped movement decrements the input head position (saturating at `0`). -/
@[simp, grind =] lemma HeadMove.moveNat_left (p bound : ℕ) :
    HeadMove.left.moveNat p bound = p - 1 := by rfl

/-- Stationary clamped movement preserves the input head position. -/
@[simp, grind =] lemma HeadMove.moveNat_stay (p bound : ℕ) : HeadMove.stay.moveNat p bound = p :=
  by rfl

/-- Right clamped movement increments the input head position up to `bound`. -/
@[simp, grind =] lemma HeadMove.moveNat_right (p bound : ℕ) :
    HeadMove.right.moveNat p bound = min bound (p + 1) := by rfl

/-- Clamped input head movement preserves the upper bound `p ≤ bound`. -/
theorem HeadMove.moveNat_le {p bound : ℕ} (hp : p ≤ bound) (d : HeadMove) :
    d.moveNat p bound ≤ bound := by cases d <;> simp <;> omega

/-- An offline (read-only-input, two-way work-tape) nondeterministic Turing machine over input
alphabet `αΓ`, supporting sublinear space bounds such as logarithmic space. -/
structure SpaceTM (αΓ : Type) : Type 1 where
  /-- Finite set of control states. -/
  Q : Type
  /-- Finiteness of control states. -/
  qFin : Fintype Q
  /-- Decidable equality on control states. -/
  qDec : DecidableEq Q
  /-- Finite work-tape alphabet (`none` represents the blank symbol). -/
  W : Type
  /-- Finiteness of the work-tape alphabet. -/
  wFin : Fintype W
  /-- Decidable equality on the work-tape alphabet. -/
  wDec : DecidableEq W
  /-- Initial control state. -/
  q₀ : Q
  /-- Accepting halting states. -/
  accept : Set Q
  /-- Rejecting halting states. -/
  reject : Set Q
  /-- Accepting and rejecting states are disjoint. -/
  disjoint_accept_reject : Disjoint accept reject
  /-- Set of allowed local transitions `(q', w', dIn, dW)` from `(q, a, w)`. -/
  transSet : Q → Option αΓ → Option W → Set (Q × Option W × HeadMove × HeadMove)

/-- Nondeterministic transition relation relating `(q, a, w)` to `(q', w', dIn, dW)`. -/
@[expose] def SpaceTM.trans {αΓ : Type} (M : SpaceTM αΓ) (q : M.Q) (a : Option αΓ)
    (w : Option M.W) (q' : M.Q) (w' : Option M.W) (dIn dW : HeadMove) : Prop :=
  (q', w', dIn, dW) ∈ M.transSet q a w

/-- `Fintype` instance on `M.Q`. -/
instance SpaceTM.instFintypeQ {αΓ : Type} (M : SpaceTM αΓ) : Fintype M.Q := M.qFin

/-- `DecidableEq` instance on `M.Q`. -/
instance SpaceTM.instDecidableEqQ {αΓ : Type} (M : SpaceTM αΓ) : DecidableEq M.Q := M.qDec

/-- `Fintype` instance on `M.W`. -/
instance SpaceTM.instFintypeW {αΓ : Type} (M : SpaceTM αΓ) : Fintype M.W := M.wFin

/-- `DecidableEq` instance on `M.W`. -/
instance SpaceTM.instDecidableEqW {αΓ : Type} (M : SpaceTM αΓ) : DecidableEq M.W := M.wDec

variable {α αΓ : Type}

/-- A `SpaceTM` is deterministic if every `(state, inputSymbol, workSymbol)` triple determines at
most one outgoing transition. -/
def SpaceTM.IsDeterministic (M : SpaceTM αΓ) : Prop :=
  ∀ q a w q₁ w₁ dIn₁ dW₁ q₂ w₂ dIn₂ dW₂,
    M.trans q a w q₁ w₁ dIn₁ dW₁ → M.trans q a w q₂ w₂ dIn₂ dW₂ →
    q₁ = q₂ ∧ w₁ = w₂ ∧ dIn₁ = dIn₂ ∧ dW₁ = dW₂

/-- Definitional unfolding of `SpaceTM.IsDeterministic`. -/
lemma SpaceTM.isDeterministic_def (M : SpaceTM αΓ) :
    M.IsDeterministic =
      (∀ q a w q₁ w₁ dIn₁ dW₁ q₂ w₂ dIn₂ dW₂,
        M.trans q a w q₁ w₁ dIn₁ dW₁ → M.trans q a w q₂ w₂ dIn₂ dW₂ →
        q₁ = q₂ ∧ w₁ = w₂ ∧ dIn₁ = dIn₂ ∧ dW₁ = dW₂) := by rfl

/-- Equivalence characterization of `SpaceTM.IsDeterministic`. -/
@[simp, grind =] lemma SpaceTM.isDeterministic_iff {M : SpaceTM αΓ} :
    M.IsDeterministic ↔
      ∀ q a w q₁ w₁ dIn₁ dW₁ q₂ w₂ dIn₂ dW₂,
        M.trans q a w q₁ w₁ dIn₁ dW₁ → M.trans q a w q₂ w₂ dIn₂ dW₂ →
        q₁ = q₂ ∧ w₁ = w₂ ∧ dIn₁ = dIn₂ ∧ dW₁ = dW₂ := by rfl

/-- Instantaneous configuration of `M : SpaceTM αΓ` on a fixed read-only `input : List αΓ`. -/
@[ext]
structure SpaceTM.Cfg (M : SpaceTM αΓ) (input : List αΓ) : Type where
  /-- Current control state. -/
  q : M.Q
  /-- Current read-only input head position in `[0, input.length]`. -/
  inPos : ℕ
  /-- Upper bound ensuring the input head stays on the input tape or right endmarker. -/
  inPos_le : inPos ≤ input.length
  /-- Current contents of the two-way work tape (`none` denotes blank). -/
  work : ℤ → Option M.W
  /-- Current work-tape head position. -/
  workPos : ℤ

/-- Initial configuration of `M` on `input`: state `M.q₀`, both heads at `0`, blank work tape. -/
def SpaceTM.initCfg (M : SpaceTM αΓ) (input : List αΓ) : M.Cfg input where
  q := M.q₀
  inPos := 0
  inPos_le := Nat.zero_le _
  work := fun _ ↦ none
  workPos := 0

/-- Definitional unfolding of `SpaceTM.initCfg`. -/
lemma SpaceTM.initCfg_def (M : SpaceTM αΓ) (input : List αΓ) :
    M.initCfg input = ⟨M.q₀, 0, Nat.zero_le _, fun _ ↦ none, 0⟩ := by rfl

/-- Control state of `SpaceTM.initCfg`. -/
@[simp, grind =] lemma SpaceTM.initCfg_q (M : SpaceTM αΓ) (input : List αΓ) :
    (M.initCfg input).q = M.q₀ := by rfl

/-- Input head position of `SpaceTM.initCfg`. -/
@[simp, grind =] lemma SpaceTM.initCfg_inPos (M : SpaceTM αΓ) (input : List αΓ) :
    (M.initCfg input).inPos = 0 := by rfl

/-- Work tape of `SpaceTM.initCfg`. -/
@[simp, grind =] lemma SpaceTM.initCfg_work (M : SpaceTM αΓ) (input : List αΓ) :
    (M.initCfg input).work = fun _ ↦ none := by rfl

/-- Work head position of `SpaceTM.initCfg`. -/
@[simp, grind =] lemma SpaceTM.initCfg_workPos (M : SpaceTM αΓ) (input : List αΓ) :
    (M.initCfg input).workPos = 0 := by rfl

/-- Configuration `c` uses work-tape space at most `S` if its work head stays within `[-S, S]`
and all work-tape cells strictly outside `[-S, S]` are blank. -/
def SpaceTM.UsesSpaceAtMost (M : SpaceTM αΓ) (S : ℕ) {input : List αΓ} (c : M.Cfg input) : Prop :=
  |c.workPos| ≤ (S : ℤ) ∧ ∀ i : ℤ, (S : ℤ) < |i| → c.work i = none

/-- Definitional unfolding of `SpaceTM.UsesSpaceAtMost`. -/
lemma SpaceTM.usesSpaceAtMost_def (M : SpaceTM αΓ) (S : ℕ) {input : List αΓ} (c : M.Cfg input) :
    M.UsesSpaceAtMost S c =
      (|c.workPos| ≤ (S : ℤ) ∧ ∀ i : ℤ, (S : ℤ) < |i| → c.work i = none) := by rfl

/-- Equivalence characterization of `SpaceTM.UsesSpaceAtMost`. -/
@[simp, grind =] lemma SpaceTM.usesSpaceAtMost_iff {M : SpaceTM αΓ} {S : ℕ} {input : List αΓ}
    {c : M.Cfg input} :
    M.UsesSpaceAtMost S c ↔
      |c.workPos| ≤ (S : ℤ) ∧ ∀ i : ℤ, (S : ℤ) < |i| → c.work i = none := by rfl

/-- The initial configuration uses space at most `S` for every `S : ℕ`. -/
theorem SpaceTM.usesSpaceAtMost_initCfg (M : SpaceTM αΓ) (S : ℕ) (input : List αΓ) :
    M.UsesSpaceAtMost S (M.initCfg input) := by
  rw [usesSpaceAtMost_iff]; exact ⟨by simp, fun _ _ ↦ rfl⟩

/-- Monotonicity of `SpaceTM.UsesSpaceAtMost` in the space bound `S`. -/
theorem SpaceTM.UsesSpaceAtMost.mono {M : SpaceTM αΓ} {S₁ S₂ : ℕ} {input : List αΓ}
    {c : M.Cfg input} (h : M.UsesSpaceAtMost S₁ c) (hS : S₁ ≤ S₂) : M.UsesSpaceAtMost S₂ c := by
  rw [usesSpaceAtMost_iff] at h ⊢
  have hS' : (S₁ : ℤ) ≤ (S₂ : ℤ) := Int.ofNat_le.mpr hS
  exact ⟨le_trans h.1 hS', fun i hi ↦ h.2 i (lt_of_le_of_lt hS' hi)⟩

/-- One-step transition relation of `M` on `input`; halting states in `M.accept ∪ M.reject` have
no outgoing transitions. -/
def SpaceTM.Step (M : SpaceTM αΓ) (input : List αΓ) (c₁ c₂ : M.Cfg input) : Prop :=
  c₁.q ∉ M.accept ∧ c₁.q ∉ M.reject ∧
    ∃ w' dIn dW,
      M.trans c₁.q (input[c₁.inPos]?) (c₁.work c₁.workPos) c₂.q w' dIn dW ∧
      c₂.inPos = dIn.moveNat c₁.inPos input.length ∧
      c₂.workPos = c₁.workPos + dW.toInt ∧
      c₂.work = Function.update c₁.work c₁.workPos w'

/-- Definitional unfolding of `SpaceTM.Step`. -/
lemma SpaceTM.step_def (M : SpaceTM αΓ) (input : List αΓ) (c₁ c₂ : M.Cfg input) :
    M.Step input c₁ c₂ =
      (c₁.q ∉ M.accept ∧ c₁.q ∉ M.reject ∧
        ∃ w' dIn dW,
          M.trans c₁.q (input[c₁.inPos]?) (c₁.work c₁.workPos) c₂.q w' dIn dW ∧
          c₂.inPos = dIn.moveNat c₁.inPos input.length ∧
          c₂.workPos = c₁.workPos + dW.toInt ∧
          c₂.work = Function.update c₁.work c₁.workPos w') := by rfl

/-- Equivalence characterization of `SpaceTM.Step`. -/
@[simp, grind =] lemma SpaceTM.step_iff {M : SpaceTM αΓ} {input : List αΓ} {c₁ c₂ : M.Cfg input} :
    M.Step input c₁ c₂ ↔
      c₁.q ∉ M.accept ∧ c₁.q ∉ M.reject ∧
        ∃ w' dIn dW,
          M.trans c₁.q (input[c₁.inPos]?) (c₁.work c₁.workPos) c₂.q w' dIn dW ∧
          c₂.inPos = dIn.moveNat c₁.inPos input.length ∧
          c₂.workPos = c₁.workPos + dW.toInt ∧
          c₂.work = Function.update c₁.work c₁.workPos w' := by rfl

/-- One-step transition of `M` on `input` remaining within work-tape space bound `S`. -/
def SpaceTM.StepWithinSpace (M : SpaceTM αΓ) (input : List αΓ) (S : ℕ)
    (c₁ c₂ : M.Cfg input) : Prop :=
  M.UsesSpaceAtMost S c₁ ∧ M.UsesSpaceAtMost S c₂ ∧ M.Step input c₁ c₂

/-- Definitional unfolding of `SpaceTM.StepWithinSpace`. -/
lemma SpaceTM.stepWithinSpace_def (M : SpaceTM αΓ) (input : List αΓ) (S : ℕ)
    (c₁ c₂ : M.Cfg input) :
    M.StepWithinSpace input S c₁ c₂ =
      (M.UsesSpaceAtMost S c₁ ∧ M.UsesSpaceAtMost S c₂ ∧ M.Step input c₁ c₂) := by rfl

/-- Equivalence characterization of `SpaceTM.StepWithinSpace`. -/
@[simp, grind =] lemma SpaceTM.stepWithinSpace_iff {M : SpaceTM αΓ} {input : List αΓ} {S : ℕ}
    {c₁ c₂ : M.Cfg input} :
    M.StepWithinSpace input S c₁ c₂ ↔
      M.UsesSpaceAtMost S c₁ ∧ M.UsesSpaceAtMost S c₂ ∧ M.Step input c₁ c₂ := by rfl

/-- Monotonicity of `SpaceTM.StepWithinSpace` in the space bound `S`. -/
theorem SpaceTM.StepWithinSpace.mono {M : SpaceTM αΓ} {input : List αΓ} {S₁ S₂ : ℕ}
    {c₁ c₂ : M.Cfg input} (h : M.StepWithinSpace input S₁ c₁ c₂) (hS : S₁ ≤ S₂) :
    M.StepWithinSpace input S₂ c₁ c₂ := by
  exact ⟨h.1.mono hS, h.2.1.mono hS, h.2.2⟩

/-- For a deterministic `SpaceTM`, each configuration has at most one successor under `Step`. -/
theorem SpaceTM.IsDeterministic.step_unique {M : SpaceTM αΓ} (hdet : M.IsDeterministic)
    {input : List αΓ} {c₁ c₂ c₃ : M.Cfg input}
    (h₂ : M.Step input c₁ c₂) (h₃ : M.Step input c₁ c₃) : c₂ = c₃ := by
  obtain ⟨_, _, w₂, dIn₂, dW₂, ht₂, hin₂, hwp₂, hwk₂⟩ := h₂
  obtain ⟨_, _, w₃, dIn₃, dW₃, ht₃, hin₃, hwp₃, hwk₃⟩ := h₃
  obtain ⟨hq, hw, hdIn, hdW⟩ := hdet _ _ _ _ _ _ _ _ _ _ _ ht₂ ht₃
  ext
  · exact hq
  · rw [hin₂, hin₃, hdIn]
  · rw [hwk₂, hwk₃, hw]
  · rw [hwp₂, hwp₃, hdW]

/-- `M` accepts `input` (with unrestricted space). -/
def SpaceTM.Accepts (M : SpaceTM αΓ) (input : List αΓ) : Prop :=
  ∃ c : M.Cfg input, Relation.ReflTransGen (M.Step input) (M.initCfg input) c ∧ c.q ∈ M.accept

/-- Definitional unfolding of `SpaceTM.Accepts`. -/
lemma SpaceTM.accepts_def (M : SpaceTM αΓ) (input : List αΓ) :
    M.Accepts input =
      (∃ c : M.Cfg input, Relation.ReflTransGen (M.Step input) (M.initCfg input) c ∧
        c.q ∈ M.accept) := by rfl

/-- Equivalence characterization of `SpaceTM.Accepts`. -/
@[simp, grind =] lemma SpaceTM.accepts_iff {M : SpaceTM αΓ} {input : List αΓ} :
    M.Accepts input ↔
      ∃ c : M.Cfg input, Relation.ReflTransGen (M.Step input) (M.initCfg input) c ∧
        c.q ∈ M.accept := by rfl

/-- `M` rejects `input` (with unrestricted space). -/
def SpaceTM.Rejects (M : SpaceTM αΓ) (input : List αΓ) : Prop :=
  ∃ c : M.Cfg input, Relation.ReflTransGen (M.Step input) (M.initCfg input) c ∧ c.q ∈ M.reject

/-- Definitional unfolding of `SpaceTM.Rejects`. -/
lemma SpaceTM.rejects_def (M : SpaceTM αΓ) (input : List αΓ) :
    M.Rejects input =
      (∃ c : M.Cfg input, Relation.ReflTransGen (M.Step input) (M.initCfg input) c ∧
        c.q ∈ M.reject) := by rfl

/-- Equivalence characterization of `SpaceTM.Rejects`. -/
@[simp, grind =] lemma SpaceTM.rejects_iff {M : SpaceTM αΓ} {input : List αΓ} :
    M.Rejects input ↔
      ∃ c : M.Cfg input, Relation.ReflTransGen (M.Step input) (M.initCfg input) c ∧
        c.q ∈ M.reject := by rfl

/-- `M` accepts `input` within space `S`. -/
def SpaceTM.AcceptsInSpace (M : SpaceTM αΓ) (S : ℕ) (input : List αΓ) : Prop :=
  ∃ c : M.Cfg input, Relation.ReflTransGen (M.StepWithinSpace input S) (M.initCfg input) c ∧
    c.q ∈ M.accept

/-- Definitional unfolding of `SpaceTM.AcceptsInSpace`. -/
lemma SpaceTM.acceptsInSpace_def (M : SpaceTM αΓ) (S : ℕ) (input : List αΓ) :
    M.AcceptsInSpace S input =
      (∃ c : M.Cfg input, Relation.ReflTransGen (M.StepWithinSpace input S) (M.initCfg input) c ∧
        c.q ∈ M.accept) := by rfl

/-- Equivalence characterization of `SpaceTM.AcceptsInSpace`. -/
@[simp, grind =] lemma SpaceTM.acceptsInSpace_iff {M : SpaceTM αΓ} {S : ℕ} {input : List αΓ} :
    M.AcceptsInSpace S input ↔
      ∃ c : M.Cfg input, Relation.ReflTransGen (M.StepWithinSpace input S) (M.initCfg input) c ∧
        c.q ∈ M.accept := by rfl

/-- Space-bounded acceptance implies unrestricted acceptance. -/
theorem SpaceTM.AcceptsInSpace.accepts {M : SpaceTM αΓ} {S : ℕ} {input : List αΓ}
    (h : M.AcceptsInSpace S input) : M.Accepts input := by
  obtain ⟨c, hreach, hacc⟩ := h
  exact ⟨c, Relation.ReflTransGen.mono (fun _ _ hs ↦ hs.2.2) _ _ hreach, hacc⟩

/-- `M` rejects `input` within space `S`. -/
def SpaceTM.RejectsInSpace (M : SpaceTM αΓ) (S : ℕ) (input : List αΓ) : Prop :=
  ∃ c : M.Cfg input, Relation.ReflTransGen (M.StepWithinSpace input S) (M.initCfg input) c ∧
    c.q ∈ M.reject

/-- Definitional unfolding of `SpaceTM.RejectsInSpace`. -/
lemma SpaceTM.rejectsInSpace_def (M : SpaceTM αΓ) (S : ℕ) (input : List αΓ) :
    M.RejectsInSpace S input =
      (∃ c : M.Cfg input, Relation.ReflTransGen (M.StepWithinSpace input S) (M.initCfg input) c ∧
        c.q ∈ M.reject) := by rfl

/-- Equivalence characterization of `SpaceTM.RejectsInSpace`. -/
@[simp, grind =] lemma SpaceTM.rejectsInSpace_iff {M : SpaceTM αΓ} {S : ℕ} {input : List αΓ} :
    M.RejectsInSpace S input ↔
      ∃ c : M.Cfg input, Relation.ReflTransGen (M.StepWithinSpace input S) (M.initCfg input) c ∧
        c.q ∈ M.reject := by rfl

/-- Space-bounded rejection implies unrestricted rejection. -/
theorem SpaceTM.RejectsInSpace.rejects {M : SpaceTM αΓ} {S : ℕ} {input : List αΓ}
    (h : M.RejectsInSpace S input) : M.Rejects input := by
  obtain ⟨c, hreach, hrej⟩ := h
  exact ⟨c, Relation.ReflTransGen.mono (fun _ _ hs ↦ hs.2.2) _ _ hreach, hrej⟩

/-- `M` decides `input` within space `S` if it halts in `M.accept ∪ M.reject` via space-`S`
transitions. -/
def SpaceTM.DecidesInSpace (M : SpaceTM αΓ) (S : ℕ) (input : List αΓ) : Prop :=
  M.AcceptsInSpace S input ∨ M.RejectsInSpace S input

/-- Definitional unfolding of `SpaceTM.DecidesInSpace`. -/
lemma SpaceTM.decidesInSpace_def (M : SpaceTM αΓ) (S : ℕ) (input : List αΓ) :
    M.DecidesInSpace S input = (M.AcceptsInSpace S input ∨ M.RejectsInSpace S input) := by rfl

/-- Equivalence characterization of `SpaceTM.DecidesInSpace`. -/
@[simp, grind =] lemma SpaceTM.decidesInSpace_iff {M : SpaceTM αΓ} {S : ℕ} {input : List αΓ} :
    M.DecidesInSpace S input ↔ M.AcceptsInSpace S input ∨ M.RejectsInSpace S input := by rfl

/-- Monotonicity of `SpaceTM.AcceptsInSpace` in the space bound. -/
theorem SpaceTM.AcceptsInSpace.mono {M : SpaceTM αΓ} {S₁ S₂ : ℕ} {input : List αΓ}
    (h : M.AcceptsInSpace S₁ input) (hS : S₁ ≤ S₂) : M.AcceptsInSpace S₂ input := by
  obtain ⟨c, hreach, hacc⟩ := h
  exact ⟨c, Relation.ReflTransGen.mono (fun _ _ hs ↦ hs.mono hS) _ _ hreach, hacc⟩

/-- Monotonicity of `SpaceTM.RejectsInSpace` in the space bound. -/
theorem SpaceTM.RejectsInSpace.mono {M : SpaceTM αΓ} {S₁ S₂ : ℕ} {input : List αΓ}
    (h : M.RejectsInSpace S₁ input) (hS : S₁ ≤ S₂) : M.RejectsInSpace S₂ input := by
  obtain ⟨c, hreach, hrej⟩ := h
  exact ⟨c, Relation.ReflTransGen.mono (fun _ _ hs ↦ hs.mono hS) _ _ hreach, hrej⟩

/-- Monotonicity of `SpaceTM.DecidesInSpace` in the space bound. -/
theorem SpaceTM.DecidesInSpace.mono {M : SpaceTM αΓ} {S₁ S₂ : ℕ} {input : List αΓ}
    (h : M.DecidesInSpace S₁ input) (hS : S₁ ≤ S₂) : M.DecidesInSpace S₂ input := by
  exact h.imp (fun ha ↦ ha.mono hS) (fun hr ↦ hr.mono hS)

private lemma reflTransGen_terminal_unique {β : Type*} {R : β → β → Prop}
    (hdet : ∀ x y z, R x y → R x z → y = z) {x a b : β}
    (ha : ∀ z, ¬ R a z) (hb : ∀ z, ¬ R b z)
    (hxa : Relation.ReflTransGen R x a) (hxb : Relation.ReflTransGen R x b) : a = b := by
  induction hxa using Relation.ReflTransGen.head_induction_on with
  | refl =>
    cases hxb using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head hstep _ => exact (ha _ hstep).elim
  | head hstep _ ih =>
    cases hxb using Relation.ReflTransGen.head_induction_on with
    | refl => exact (hb _ hstep).elim
    | head hstep' hrest =>
      obtain rfl := hdet _ _ _ hstep hstep'
      exact ih hrest

/-- A deterministic `SpaceTM` cannot both accept and reject the same input. -/
theorem SpaceTM.IsDeterministic.not_accepts_and_rejects {M : SpaceTM αΓ} (hdet : M.IsDeterministic)
    {input : List αΓ} : ¬ (M.Accepts input ∧ M.Rejects input) := by
  rintro ⟨⟨c₁, hr₁, hacc⟩, ⟨c₂, hr₂, hrej⟩⟩
  have hstepDet : ∀ x y z, M.Step input x y → M.Step input x z → y = z :=
    fun _ _ _ h₁ h₂ ↦ hdet.step_unique h₁ h₂
  have hc₁ : ∀ z, ¬ M.Step input c₁ z := fun _ h ↦ h.1 hacc
  have hc₂ : ∀ z, ¬ M.Step input c₂ z := fun _ h ↦ h.2.1 hrej
  obtain rfl := reflTransGen_terminal_unique hstepDet hc₁ hc₂ hr₁ hr₂
  exact Set.disjoint_left.mp M.disjoint_accept_reject hacc hrej

/-- A deterministic `SpaceTM` cannot both accept and reject the same input within space `S`. -/
theorem SpaceTM.IsDeterministic.not_acceptsInSpace_and_rejectsInSpace {M : SpaceTM αΓ}
    (hdet : M.IsDeterministic) {S : ℕ} {input : List αΓ} :
    ¬ (M.AcceptsInSpace S input ∧ M.RejectsInSpace S input) := by
  exact fun ⟨hacc, hrej⟩ ↦ hdet.not_accepts_and_rejects ⟨hacc.accepts, hrej.rejects⟩

private def swapHalting (M : SpaceTM αΓ) : SpaceTM αΓ where
  Q := M.Q
  qFin := M.qFin
  qDec := M.qDec
  W := M.W
  wFin := M.wFin
  wDec := M.wDec
  q₀ := M.q₀
  accept := M.reject
  reject := M.accept
  disjoint_accept_reject := M.disjoint_accept_reject.symm
  transSet := M.transSet

private def toSwapCfg (M : SpaceTM αΓ) {input : List αΓ} (c : M.Cfg input) :
    (swapHalting M).Cfg input :=
  ⟨c.q, c.inPos, c.inPos_le, c.work, c.workPos⟩

private def ofSwapCfg (M : SpaceTM αΓ) {input : List αΓ} (c : (swapHalting M).Cfg input) :
    M.Cfg input :=
  ⟨c.q, c.inPos, c.inPos_le, c.work, c.workPos⟩

private lemma stepWithinSpace_toSwapCfg (M : SpaceTM αΓ) (input : List αΓ) (S : ℕ)
    {c₁ c₂ : M.Cfg input} (h : M.StepWithinSpace input S c₁ c₂) :
    (swapHalting M).StepWithinSpace input S (toSwapCfg M c₁) (toSwapCfg M c₂) := by
  obtain ⟨h1, h2, hna, hnr, hrest⟩ := h
  exact ⟨h1, h2, hnr, hna, hrest⟩

private lemma stepWithinSpace_ofSwapCfg (M : SpaceTM αΓ) (input : List αΓ) (S : ℕ)
    {c₁ c₂ : (swapHalting M).Cfg input} (h : (swapHalting M).StepWithinSpace input S c₁ c₂) :
    M.StepWithinSpace input S (ofSwapCfg M c₁) (ofSwapCfg M c₂) := by
  obtain ⟨h1, h2, hnr, hna, hrest⟩ := h
  exact ⟨h1, h2, hna, hnr, hrest⟩

private lemma swapHalting_acceptsInSpace_iff (M : SpaceTM αΓ) (S : ℕ) (input : List αΓ) :
    (swapHalting M).AcceptsInSpace S input ↔ M.RejectsInSpace S input := by
  constructor <;> rintro ⟨c, hreach, hq⟩
  · exact ⟨ofSwapCfg M c,
      Relation.ReflTransGen.lift (ofSwapCfg M) (fun _ _ ↦ stepWithinSpace_ofSwapCfg M input S)
        _ _ hreach, hq⟩
  · exact ⟨toSwapCfg M c,
      Relation.ReflTransGen.lift (toSwapCfg M) (fun _ _ ↦ stepWithinSpace_toSwapCfg M input S)
        _ _ hreach, hq⟩

private lemma swapHalting_rejectsInSpace_iff (M : SpaceTM αΓ) (S : ℕ) (input : List αΓ) :
    (swapHalting M).RejectsInSpace S input ↔ M.AcceptsInSpace S input := by
  constructor <;> rintro ⟨c, hreach, hq⟩
  · exact ⟨ofSwapCfg M c,
      Relation.ReflTransGen.lift (ofSwapCfg M) (fun _ _ ↦ stepWithinSpace_ofSwapCfg M input S)
        _ _ hreach, hq⟩
  · exact ⟨toSwapCfg M c,
      Relation.ReflTransGen.lift (toSwapCfg M) (fun _ _ ↦ stepWithinSpace_toSwapCfg M input S)
        _ _ hreach, hq⟩

/-- A language `L : Set α` lies in `NSPACE(S)` if some offline `SpaceTM` accepts precisely the
inputs in `L`, with an accepting computation using work space at most `S (ea x).length` for every
`x ∈ L`. -/
def InNSPACE (ea : α → List αΓ) (S : ℕ → ℕ) (L : Set α) : Prop :=
  ∃ M : SpaceTM αΓ, ∀ x : α,
    (x ∈ L → M.AcceptsInSpace (S (ea x).length) (ea x)) ∧ (M.Accepts (ea x) → x ∈ L)

/-- Definitional unfolding of `Computability.InNSPACE`. -/
lemma inNSPACE_def (ea : α → List αΓ) (S : ℕ → ℕ) (L : Set α) :
    InNSPACE ea S L =
      (∃ M : SpaceTM αΓ, ∀ x : α,
        (x ∈ L → M.AcceptsInSpace (S (ea x).length) (ea x)) ∧ (M.Accepts (ea x) → x ∈ L)) := by
  rfl

/-- Equivalence characterization of `Computability.InNSPACE`. -/
@[simp, grind =] lemma inNSPACE_iff {ea : α → List αΓ} {S : ℕ → ℕ} {L : Set α} :
    InNSPACE ea S L ↔
      ∃ M : SpaceTM αΓ, ∀ x : α,
        (x ∈ L → M.AcceptsInSpace (S (ea x).length) (ea x)) ∧ (M.Accepts (ea x) → x ∈ L) := by
  rfl

/-- Nondeterministic logarithmic space `NL = ⋃_C NSPACE(C * (⌈log₂(n + 2)⌉ + 1))`. -/
def InNLOGSPACE (ea : α → List αΓ) (L : Set α) : Prop :=
  ∃ C : ℕ, InNSPACE ea (fun n ↦ C * (Nat.clog 2 (n + 2) + 1)) L

/-- Definitional unfolding of `Computability.InNLOGSPACE`. -/
lemma inNLOGSPACE_def (ea : α → List αΓ) (L : Set α) :
    InNLOGSPACE ea L = (∃ C : ℕ, InNSPACE ea (fun n ↦ C * (Nat.clog 2 (n + 2) + 1)) L) := by rfl

/-- Equivalence characterization of `Computability.InNLOGSPACE`. -/
@[simp, grind =] lemma inNLOGSPACE_iff {ea : α → List αΓ} {L : Set α} :
    InNLOGSPACE ea L ↔ ∃ C : ℕ, InNSPACE ea (fun n ↦ C * (Nat.clog 2 (n + 2) + 1)) L := by rfl

/-- Co-nondeterministic logarithmic space `coNL`: languages whose complements lie in `NL`. -/
def InCoNLOGSPACE (ea : α → List αΓ) (L : Set α) : Prop :=
  InNLOGSPACE ea Lᶜ

/-- Definitional unfolding of `Computability.InCoNLOGSPACE`. -/
lemma inCoNLOGSPACE_def (ea : α → List αΓ) (L : Set α) :
    InCoNLOGSPACE ea L = InNLOGSPACE ea Lᶜ := by rfl

/-- Characterization of `InCoNLOGSPACE` via membership of the complement in `InNLOGSPACE`. -/
@[simp, grind =] theorem inCoNLOGSPACE_iff_compl {ea : α → List αΓ} {L : Set α} :
    InCoNLOGSPACE ea L ↔ InNLOGSPACE ea Lᶜ := by rfl

/-- Deterministic work-tape space class `InWorkDSPACE ea S L`. -/
def InWorkDSPACE (ea : α → List αΓ) (S : ℕ → ℕ) (L : Set α) : Prop :=
  ∃ M : SpaceTM αΓ, M.IsDeterministic ∧
    ∀ x : α, M.DecidesInSpace (S (ea x).length) (ea x) ∧
      (x ∈ L ↔ M.AcceptsInSpace (S (ea x).length) (ea x))

/-- Definitional unfolding of `Computability.InWorkDSPACE`. -/
lemma inWorkDSPACE_def (ea : α → List αΓ) (S : ℕ → ℕ) (L : Set α) :
    InWorkDSPACE ea S L =
      (∃ M : SpaceTM αΓ, M.IsDeterministic ∧
        ∀ x : α, M.DecidesInSpace (S (ea x).length) (ea x) ∧
          (x ∈ L ↔ M.AcceptsInSpace (S (ea x).length) (ea x))) := by rfl

/-- Equivalence characterization of `Computability.InWorkDSPACE`. -/
@[simp, grind =] lemma inWorkDSPACE_iff {ea : α → List αΓ} {S : ℕ → ℕ} {L : Set α} :
    InWorkDSPACE ea S L ↔
      ∃ M : SpaceTM αΓ, M.IsDeterministic ∧
        ∀ x : α, M.DecidesInSpace (S (ea x).length) (ea x) ∧
          (x ∈ L ↔ M.AcceptsInSpace (S (ea x).length) (ea x)) := by rfl

/-- Monotonicity of `InNSPACE` in the space bound `S`. -/
theorem InNSPACE.mono {ea : α → List αΓ} {S₁ S₂ : ℕ → ℕ} {L : Set α}
    (h : InNSPACE ea S₁ L) (hS : ∀ n, S₁ n ≤ S₂ n) : InNSPACE ea S₂ L := by
  obtain ⟨M, hM⟩ := h
  exact ⟨M, fun x ↦ ⟨fun hx ↦ ((hM x).1 hx).mono (hS _), (hM x).2⟩⟩

/-- Monotonicity of `InWorkDSPACE` in the space bound `S`. -/
theorem InWorkDSPACE.mono {ea : α → List αΓ} {S₁ S₂ : ℕ → ℕ} {L : Set α}
    (h : InWorkDSPACE ea S₁ L) (hS : ∀ n, S₁ n ≤ S₂ n) : InWorkDSPACE ea S₂ L := by
  obtain ⟨M, hdet, hM⟩ := h
  refine ⟨M, hdet, fun x ↦ ?_⟩
  obtain ⟨hdec, hiff⟩ := hM x
  refine ⟨hdec.mono (hS _), ⟨fun hx ↦ (hiff.mp hx).mono (hS _), fun hacc ↦ ?_⟩⟩
  by_contra hx
  have hrej : M.RejectsInSpace (S₁ (ea x).length) (ea x) :=
    hdec.resolve_left (fun ha ↦ hx (hiff.mpr ha))
  exact hdet.not_acceptsInSpace_and_rejectsInSpace ⟨hacc, hrej.mono (hS _)⟩

/-- Every language in `InWorkDSPACE ea S` lies in `InNSPACE ea S`. -/
theorem InWorkDSPACE.inNSPACE {ea : α → List αΓ} {S : ℕ → ℕ} {L : Set α}
    (h : InWorkDSPACE ea S L) : InNSPACE ea S L := by
  obtain ⟨M, hdet, hM⟩ := h
  refine ⟨M, fun x ↦ ⟨fun hx ↦ (hM x).2.mp hx, fun hacc ↦ ?_⟩⟩
  by_contra hx
  have hrej : M.RejectsInSpace (S (ea x).length) (ea x) :=
    (hM x).1.resolve_left (fun ha ↦ hx ((hM x).2.mpr ha))
  exact hdet.not_accepts_and_rejects ⟨hacc, hrej.rejects⟩

/-- Deterministic work-tape space is closed under complementation by swapping `accept` and
`reject`. -/
theorem InWorkDSPACE.compl {ea : α → List αΓ} {S : ℕ → ℕ} {L : Set α}
    (h : InWorkDSPACE ea S L) : InWorkDSPACE ea S Lᶜ := by
  obtain ⟨M, hdet, hM⟩ := h
  refine ⟨swapHalting M, hdet, fun x ↦ ?_⟩
  obtain ⟨hdec, hiff⟩ := hM x
  refine ⟨?_, ?_⟩
  · rw [SpaceTM.decidesInSpace_iff, swapHalting_acceptsInSpace_iff, swapHalting_rejectsInSpace_iff,
      or_comm]
    exact hdec
  · rw [Set.mem_compl_iff, swapHalting_acceptsInSpace_iff, hiff]
    exact ⟨fun hnot ↦ hdec.resolve_left hnot,
      fun hrej hacc ↦ hdet.not_acceptsInSpace_and_rejectsInSpace ⟨hacc, hrej⟩⟩

private def constSpaceTM (αΓ : Type) (acceptAll : Bool) : SpaceTM αΓ where
  Q := Unit
  qFin := inferInstance
  qDec := inferInstance
  W := PEmpty
  wFin := inferInstance
  wDec := inferInstance
  q₀ := ()
  accept := if acceptAll then Set.univ else ∅
  reject := if acceptAll then ∅ else Set.univ
  disjoint_accept_reject := by cases acceptAll <;> simp
  transSet := fun _ _ _ ↦ ∅

private lemma constSpaceTM_isDeterministic (αΓ : Type) (b : Bool) :
    (constSpaceTM αΓ b).IsDeterministic := by
  intro _ _ _ _ _ _ _ _ _ _ _ h; exact False.elim h

/-- The empty language lies in `InWorkDSPACE ea S` for every encoding and space bound. -/
theorem InWorkDSPACE.empty (ea : α → List αΓ) (S : ℕ → ℕ) : InWorkDSPACE ea S ∅ := by
  refine ⟨constSpaceTM αΓ false, constSpaceTM_isDeterministic αΓ false, fun x ↦ ?_⟩
  refine ⟨Or.inr ⟨(constSpaceTM αΓ false).initCfg (ea x), .refl, trivial⟩, ?_⟩
  exact ⟨fun hx ↦ hx.elim, fun ⟨_, _, hc⟩ ↦ hc.elim⟩

/-- The universal language lies in `InWorkDSPACE ea S` for every encoding and space bound. -/
theorem InWorkDSPACE.univ (ea : α → List αΓ) (S : ℕ → ℕ) : InWorkDSPACE ea S Set.univ := by
  refine ⟨constSpaceTM αΓ true, constSpaceTM_isDeterministic αΓ true, fun x ↦ ?_⟩
  refine ⟨Or.inl ⟨(constSpaceTM αΓ true).initCfg (ea x), .refl, trivial⟩, ?_⟩
  exact ⟨fun _ ↦ ⟨(constSpaceTM αΓ true).initCfg (ea x), .refl, trivial⟩, fun _ ↦ trivial⟩

/-- The empty language lies in `InNSPACE ea S` for every encoding and space bound. -/
theorem InNSPACE.empty (ea : α → List αΓ) (S : ℕ → ℕ) : InNSPACE ea S ∅ := by
  exact (InWorkDSPACE.empty ea S).inNSPACE

/-- The universal language lies in `InNSPACE ea S` for every encoding and space bound. -/
theorem InNSPACE.univ (ea : α → List αΓ) (S : ℕ → ℕ) : InNSPACE ea S Set.univ := by
  exact (InWorkDSPACE.univ ea S).inNSPACE

/-- The empty language lies in `InNLOGSPACE ea` for every encoding. -/
theorem InNLOGSPACE.empty (ea : α → List αΓ) : InNLOGSPACE ea ∅ := by
  exact ⟨0, InNSPACE.empty ea _⟩

/-- The universal language lies in `InNLOGSPACE ea` for every encoding. -/
theorem InNLOGSPACE.univ (ea : α → List αΓ) : InNLOGSPACE ea Set.univ := by
  exact ⟨0, InNSPACE.univ ea _⟩

/-- Space-`S`-bounded configurations of `M` on `input`. -/
@[ext]
structure SpaceTM.SpaceCfg (M : SpaceTM αΓ) (input : List αΓ) (S : ℕ) : Type where
  /-- Underlying machine configuration. -/
  cfg : M.Cfg input
  /-- Proof that `cfg` respects the work-tape space bound `S`. -/
  usesSpace : M.UsesSpaceAtMost S cfg

/-- Initial space-`S`-bounded configuration of `M` on `input`. -/
def SpaceTM.initSpaceCfg (M : SpaceTM αΓ) (input : List αΓ) (S : ℕ) : M.SpaceCfg input S :=
  ⟨M.initCfg input, M.usesSpaceAtMost_initCfg S input⟩

/-- Definitional unfolding of `SpaceTM.initSpaceCfg`. -/
lemma SpaceTM.initSpaceCfg_def (M : SpaceTM αΓ) (input : List αΓ) (S : ℕ) :
    M.initSpaceCfg input S = ⟨M.initCfg input, M.usesSpaceAtMost_initCfg S input⟩ := by rfl

/-- Underlying configuration of `SpaceTM.initSpaceCfg`. -/
@[simp, grind =] lemma SpaceTM.initSpaceCfg_cfg (M : SpaceTM αΓ) (input : List αΓ) (S : ℕ) :
    (M.initSpaceCfg input S).cfg = M.initCfg input := by rfl

/-- Explicit equivalence between space-`S` configurations of `M` on `input` and finite tuples
`(state, inputHeadPos, workHeadPos, workTapeWindow)`. -/
def SpaceTM.spaceCfgEquiv (M : SpaceTM αΓ) (input : List αΓ) (S : ℕ) :
    M.SpaceCfg input S ≃
      M.Q × Fin (input.length + 1) × Fin (2 * S + 1) × (Fin (2 * S + 1) → Option M.W) where
  toFun c :=
    (c.cfg.q,
      ⟨c.cfg.inPos, Nat.lt_succ_of_le c.cfg.inPos_le⟩,
      ⟨(c.cfg.workPos + (S : ℤ)).toNat, by have h := c.usesSpace.1; rw [abs_le] at h; omega⟩,
      fun k ↦ c.cfg.work ((k.val : ℤ) - (S : ℤ)))
  invFun t :=
    ⟨{ q := t.1
       inPos := t.2.1.val
       inPos_le := Nat.le_of_lt_succ t.2.1.isLt
       work := fun i ↦
         if h : |i| ≤ (S : ℤ) then
           t.2.2.2 ⟨(i + (S : ℤ)).toNat, by rw [abs_le] at h; omega⟩
         else
           none
       workPos := (t.2.2.1.val : ℤ) - (S : ℤ) },
     by
       rw [SpaceTM.usesSpaceAtMost_iff]
       refine ⟨?_, fun i hi ↦ ?_⟩
       · dsimp only; rw [abs_le]; have hk := t.2.2.1.isLt; omega
       · dsimp only; have hnot : ¬ |i| ≤ (S : ℤ) := not_le.mpr hi; simp [hnot]⟩
  left_inv c := by
    apply SpaceTM.SpaceCfg.ext
    apply SpaceTM.Cfg.ext
    · rfl
    · rfl
    · funext i
      dsimp only
      by_cases hi : |i| ≤ (S : ℤ)
      · simp only [hi, ↓reduceDIte]; congr 1; rw [abs_le] at hi; omega
      · simp only [hi, ↓reduceDIte]; exact (c.usesSpace.2 i (lt_of_not_ge hi)).symm
    · dsimp only; have h := c.usesSpace.1; rw [abs_le] at h; omega
  right_inv t := by
    rcases t with ⟨q, inP, wP, tape⟩
    refine Prod.ext rfl (Prod.ext (Fin.ext rfl) (Prod.ext (Fin.ext ?_) ?_))
    · dsimp only; omega
    · funext k
      dsimp only
      have hk : |(k.val : ℤ) - (S : ℤ)| ≤ (S : ℤ) := by
        rw [abs_le]; have hlt := k.isLt; omega
      simp only [hk, ↓reduceDIte]
      congr 1; ext; dsimp only; omega

/-- Forward evaluation of `SpaceTM.spaceCfgEquiv`. -/
@[simp, grind =] theorem SpaceTM.spaceCfgEquiv_apply (M : SpaceTM αΓ) (input : List αΓ) (S : ℕ)
    (c : M.SpaceCfg input S) :
    M.spaceCfgEquiv input S c =
      (c.cfg.q,
        ⟨c.cfg.inPos, Nat.lt_succ_of_le c.cfg.inPos_le⟩,
        ⟨(c.cfg.workPos + (S : ℤ)).toNat, by have h := c.usesSpace.1; rw [abs_le] at h; omega⟩,
        fun k ↦ c.cfg.work ((k.val : ℤ) - (S : ℤ))) := by rfl

/-- `Fintype` instance on `M.SpaceCfg input S`. -/
instance SpaceTM.instFintypeSpaceCfg (M : SpaceTM αΓ) (input : List αΓ) (S : ℕ) :
    Fintype (M.SpaceCfg input S) :=
  Fintype.ofEquiv _ (M.spaceCfgEquiv input S).symm

/-- Exact cardinality of space-`S`-bounded configurations of `M` on `input`:
`|Q| * (input.length + 1) * (2 * S + 1) * (|W| + 1) ^ (2 * S + 1)`. -/
theorem SpaceTM.card_spaceCfg (M : SpaceTM αΓ) (input : List αΓ) (S : ℕ) :
    Fintype.card (M.SpaceCfg input S) =
      Fintype.card M.Q * (input.length + 1) * (2 * S + 1) * (Fintype.card M.W + 1) ^ (2 * S + 1) :=
  by
  rw [Fintype.card_congr (M.spaceCfgEquiv input S)]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Fintype.card_option,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ac_rfl

/-- Equivalence between `{c : M.Cfg input // M.UsesSpaceAtMost S c}` and `M.SpaceCfg input S`. -/
def SpaceTM.spaceCfgSubtypeEquiv (M : SpaceTM αΓ) (input : List αΓ) (S : ℕ) :
    {c : M.Cfg input // M.UsesSpaceAtMost S c} ≃ M.SpaceCfg input S where
  toFun c := ⟨c.val, c.property⟩
  invFun c := ⟨c.cfg, c.usesSpace⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward evaluation of `SpaceTM.spaceCfgSubtypeEquiv`. -/
@[simp, grind =] theorem SpaceTM.spaceCfgSubtypeEquiv_apply (M : SpaceTM αΓ) (input : List αΓ)
    (S : ℕ) (c : {c : M.Cfg input // M.UsesSpaceAtMost S c}) :
    M.spaceCfgSubtypeEquiv input S c = ⟨c.val, c.property⟩ := by rfl

/-- Inverse evaluation of `SpaceTM.spaceCfgSubtypeEquiv`. -/
@[simp, grind =] theorem SpaceTM.spaceCfgSubtypeEquiv_symm_apply (M : SpaceTM αΓ) (input : List αΓ)
    (S : ℕ) (c : M.SpaceCfg input S) :
    (M.spaceCfgSubtypeEquiv input S).symm c = ⟨c.cfg, c.usesSpace⟩ := by rfl

/-- Finiteness of `{c : M.Cfg input // M.UsesSpaceAtMost S c}`. -/
theorem SpaceTM.finite_spaceCfg_subtype (M : SpaceTM αΓ) (input : List αΓ) (S : ℕ) :
    Finite {c : M.Cfg input // M.UsesSpaceAtMost S c} := by
  exact Finite.of_equiv (M.SpaceCfg input S) (M.spaceCfgSubtypeEquiv input S).symm

/-- Configuration transition digraph on space-`S`-bounded configurations of `M` on `input`. -/
def SpaceTM.configDigraph (M : SpaceTM αΓ) (input : List αΓ) (S : ℕ) :
    Digraph (M.SpaceCfg input S) where
  Adj c₁ c₂ := M.StepWithinSpace input S c₁.cfg c₂.cfg

/-- Definitional unfolding of `SpaceTM.configDigraph`. -/
lemma SpaceTM.configDigraph_def (M : SpaceTM αΓ) (input : List αΓ) (S : ℕ) :
    M.configDigraph input S = ⟨fun c₁ c₂ ↦ M.StepWithinSpace input S c₁.cfg c₂.cfg⟩ := by rfl

/-- Adjacency characterization of `SpaceTM.configDigraph`. -/
@[simp, grind =] lemma SpaceTM.configDigraph_adj (M : SpaceTM αΓ) (input : List αΓ) (S : ℕ)
    (c₁ c₂ : M.SpaceCfg input S) :
    (M.configDigraph input S).Adj c₁ c₂ ↔ M.StepWithinSpace input S c₁.cfg c₂.cfg := by rfl

end SpaceMachines

end Computability

/-! ### Section 3: Directed Graph Reachability Problems and Deterministic Digraphs -/

namespace Digraph

section Reachability

variable {V : Type*}

/-- A directed graph `D : Digraph V` is deterministic if every vertex has out-degree at most
`1`. -/
def IsDeterministic (D : Digraph V) : Prop :=
  ∀ u v₁ v₂ : V, D.Adj u v₁ → D.Adj u v₂ → v₁ = v₂

/-- Definitional unfolding of `Digraph.IsDeterministic`. -/
lemma isDeterministic_def (D : Digraph V) :
    D.IsDeterministic = (∀ u v₁ v₂ : V, D.Adj u v₁ → D.Adj u v₂ → v₁ = v₂) := by rfl

/-- Equivalence characterization of `Digraph.IsDeterministic`. -/
@[simp, grind =] lemma isDeterministic_iff {D : Digraph V} :
    D.IsDeterministic ↔ ∀ u v₁ v₂ : V, D.Adj u v₁ → D.Adj u v₂ → v₁ = v₂ := by rfl

/-- The canonical directed path graph `Digraph.directedPathSucc n` is deterministic. -/
theorem directedPath_isDeterministic (n : ℕ) : (Digraph.directedPathSucc n).IsDeterministic := by
  intro u v₁ v₂ h₁ h₂
  rw [directedPathSucc_adj] at h₁ h₂
  exact Fin.ext (by omega)

/-- Reachability predicate in a directed graph: `D.Reaches u v` iff there is a directed walk
from `u` to `v`. -/
def Reaches (D : Digraph V) (u v : V) : Prop :=
  Relation.ReflTransGen D.Adj u v

/-- Definitional unfolding of `Digraph.Reaches`. -/
lemma reaches_def (D : Digraph V) (u v : V) :
    D.Reaches u v = Relation.ReflTransGen D.Adj u v := by rfl

/-- Equivalence characterization of `Digraph.Reaches`. -/
@[simp, grind =] lemma reaches_iff {D : Digraph V} {u v : V} :
    D.Reaches u v ↔ Relation.ReflTransGen D.Adj u v := by rfl

/-- Reflexivity of directed graph reachability. -/
theorem Reaches.refl {D : Digraph V} (u : V) : D.Reaches u u := by
  exact Relation.ReflTransGen.refl

/-- Single-arc reachability in a directed graph. -/
theorem Reaches.single {D : Digraph V} {u v : V} (h : D.Adj u v) : D.Reaches u v := by
  exact Relation.ReflTransGen.single h

/-- Transitivity of directed graph reachability. -/
theorem Reaches.trans {D : Digraph V} {u v w : V} (h₁ : D.Reaches u v) (h₂ : D.Reaches v w) :
    D.Reaches u w := by
  exact Relation.ReflTransGen.trans h₁ h₂

/-- Logarithmic-depth completeness of `Digraph.SavitchReach` for `Digraph.Reaches`. -/
theorem savitchReach_clog_iff [Fintype V] (D : Digraph V) (u v : V) :
    D.SavitchReach (Nat.clog 2 (Fintype.card V)) u v ↔ D.Reaches u v := by
  exact D.savitchReach_clog_iff_reflTransGen u v

/-- Base-2 ceiling logarithm of the vertex count of a finite vertex type `V`. -/
def logSize (V : Type*) [Fintype V] : ℕ :=
  Nat.clog 2 (Fintype.card V)

/-- Definitional unfolding of `Digraph.logSize`. -/
lemma logSize_def (V : Type*) [Fintype V] :
    logSize V = Nat.clog 2 (Fintype.card V) := by rfl

/-- The number of vertices in a finite type `V` is bounded above by `2 ^ Digraph.logSize V`. -/
theorem card_le_two_pow_logSize (V : Type*) [Fintype V] :
    Fintype.card V ≤ 2 ^ logSize V := by
  rw [logSize_def]
  exact Nat.le_pow_clog (by decide : 1 < 2) (Fintype.card V)

/-- Logarithmic-depth Savitch reachability expressed via `Digraph.logSize`. -/
theorem savitchReach_logSize_iff [Fintype V] (D : Digraph V) (u v : V) :
    D.SavitchReach (logSize V) u v ↔ D.Reaches u v := by
  rw [logSize_def]
  exact D.savitchReach_clog_iff u v

end Reachability

section ConfigurationBridge

/-- The configuration digraph of a deterministic `SpaceTM` is a deterministic digraph. -/
theorem configDigraph_isDeterministic {αΓ : Type} {M : Computability.SpaceTM αΓ}
    (hdet : M.IsDeterministic) (input : List αΓ) (S : ℕ) :
    (M.configDigraph input S).IsDeterministic := by
  intro u v₁ v₂ h₁ h₂
  rw [Computability.SpaceTM.configDigraph_adj] at h₁ h₂
  exact Computability.SpaceTM.SpaceCfg.ext (hdet.step_unique h₁.2.2 h₂.2.2)

/-- Space-`S`-bounded acceptance of `M` on `input` is equivalent to reachability of an accepting
configuration in `M.configDigraph input S`. -/
theorem acceptsInSpace_iff_configDigraph_reaches {αΓ : Type} (M : Computability.SpaceTM αΓ)
    (S : ℕ) (input : List αΓ) :
    M.AcceptsInSpace S input ↔
      ∃ c : M.SpaceCfg input S,
        (M.configDigraph input S).Reaches (M.initSpaceCfg input S) c ∧ c.cfg.q ∈ M.accept := by
  constructor
  · rintro ⟨c, hreach, hacc⟩
    have hc : M.UsesSpaceAtMost S c := by
      cases hreach with
      | refl => exact M.usesSpaceAtMost_initCfg S input
      | tail _ hstep => exact hstep.2.1
    refine ⟨⟨c, hc⟩, ?_, hacc⟩
    have hlift : ∀ {x y : M.Cfg input},
        Relation.ReflTransGen (M.StepWithinSpace input S) x y →
        ∀ (hx : M.UsesSpaceAtMost S x) (hy : M.UsesSpaceAtMost S y),
          (M.configDigraph input S).Reaches ⟨x, hx⟩ ⟨y, hy⟩ := by
      intro x y hxy
      induction hxy with
      | refl => intro hx hy; exact .refl _
      | @tail b d _ hbd ih => intro hx hd; exact (ih hx hbd.1).trans (.single hbd)
    exact hlift hreach (M.usesSpaceAtMost_initCfg S input) hc
  · rintro ⟨c, hreach, hacc⟩
    refine ⟨c.cfg, ?_, hacc⟩
    rw [reaches_iff] at hreach
    have hproj : ∀ {x y : M.SpaceCfg input S},
        Relation.ReflTransGen (M.configDigraph input S).Adj x y →
        Relation.ReflTransGen (M.StepWithinSpace input S) x.cfg y.cfg := by
      intro x y hxy
      induction hxy with
      | refl => exact .refl
      | tail _ hstep ih => exact ih.tail hstep
    exact hproj hreach

end ConfigurationBridge

section ReachInstances

/-- A finite directed-graph reachability problem instance `(n, adj, src, dst)` on `Fin n`. -/
structure ReachInstance : Type where
  /-- Number of vertices. -/
  n : ℕ
  /-- Boolean adjacency matrix on `Fin n`. -/
  adj : Fin n → Fin n → Bool
  /-- Source vertex. -/
  src : Fin n
  /-- Target vertex. -/
  dst : Fin n

/-- The `Digraph (Fin I.n)` associated with a `ReachInstance`. -/
def ReachInstance.toDigraph (I : ReachInstance) : Digraph (Fin I.n) where
  Adj u v := I.adj u v = true

/-- Definitional unfolding of `ReachInstance.toDigraph`. -/
lemma ReachInstance.toDigraph_def (I : ReachInstance) :
    I.toDigraph = ⟨fun u v ↦ I.adj u v = true⟩ := by rfl

/-- Adjacency characterization of `ReachInstance.toDigraph`. -/
@[simp, grind =] lemma ReachInstance.toDigraph_adj (I : ReachInstance) (u v : Fin I.n) :
    I.toDigraph.Adj u v ↔ I.adj u v = true := by rfl

/-- Decidable adjacency on `I.toDigraph`. -/
instance ReachInstance.instDecidableRelToDigraphAdj (I : ReachInstance) :
    DecidableRel I.toDigraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (I.adj u v = true))

/-- The directed-graph reachability language `PATH`: instances where `dst` is reachable from
`src`. -/
def pathSet : Set ReachInstance :=
  {I | I.toDigraph.Reaches I.src I.dst}

/-- Definitional unfolding of `Digraph.pathSet`. -/
lemma pathSet_def : pathSet = {I | I.toDigraph.Reaches I.src I.dst} := by rfl

/-- Membership characterization of `Digraph.pathSet`. -/
@[simp, grind =] lemma mem_pathSet_iff {I : ReachInstance} :
    I ∈ pathSet ↔ I.toDigraph.Reaches I.src I.dst := by rfl

/-- The directed-graph non-reachability language `NOPATH`: instances where `dst` is not reachable
from `src`. -/
def noPathSet : Set ReachInstance :=
  {I | ¬ I.toDigraph.Reaches I.src I.dst}

/-- Definitional unfolding of `Digraph.noPathSet`. -/
lemma noPathSet_def : noPathSet = {I | ¬ I.toDigraph.Reaches I.src I.dst} := by rfl

/-- Membership characterization of `Digraph.noPathSet`. -/
@[simp, grind =] lemma mem_noPathSet_iff {I : ReachInstance} :
    I ∈ noPathSet ↔ ¬ I.toDigraph.Reaches I.src I.dst := by rfl

/-- `Digraph.noPathSet` is the exact set complement of `Digraph.pathSet`. -/
theorem noPathSet_eq_compl_pathSet : noPathSet = pathSetᶜ := by
  ext I; simp

/-- Savitch's executable logarithmic-depth decision procedure decides `Digraph.pathSet`. -/
theorem savitchDec_decides_pathSet (I : ReachInstance) :
    I.toDigraph.savitchDec (logSize (Fin I.n)) I.src I.dst = true ↔ I ∈ pathSet := by
  rw [Digraph.savitchDec_eq_true_iff, savitchReach_logSize_iff, mem_pathSet_iff]

/-- Nontrivial positive witness in `Digraph.pathSet` (a 3-vertex directed path `0 → 1 → 2` with
`src ≠ dst`). -/
theorem exists_mem_pathSet : ∃ I : ReachInstance, I ∈ pathSet := by
  let I : ReachInstance :=
    { n := 3
      adj := fun u v ↦ decide (v.val = u.val + 1)
      src := ⟨0, by decide⟩
      dst := ⟨2, by decide⟩ }
  refine ⟨I, ?_⟩
  rw [mem_pathSet_iff]
  have h01 : I.toDigraph.Adj ⟨0, by decide⟩ ⟨1, by decide⟩ := by simp [I]
  have h12 : I.toDigraph.Adj ⟨1, by decide⟩ ⟨2, by decide⟩ := by simp [I]
  exact (Reaches.single h01).trans (Reaches.single h12)

/-- Nontrivial negative witness in `Digraph.noPathSet` (a 3-vertex directed path `0 → 1 → 2`
queried in reverse from `2` to `0`). -/
theorem exists_mem_noPathSet : ∃ I : ReachInstance, I ∈ noPathSet := by
  let I : ReachInstance :=
    { n := 3
      adj := fun u v ↦ decide (v.val = u.val + 1)
      src := ⟨2, by decide⟩
      dst := ⟨0, by decide⟩ }
  refine ⟨I, ?_⟩
  rw [mem_noPathSet_iff, reaches_iff]
  intro hreach
  have hmono : ∀ {u v : Fin 3}, Relation.ReflTransGen I.toDigraph.Adj u v → u.val ≤ v.val := by
    intro u v h
    induction h with
    | refl => exact le_rfl
    | @tail b c _ hbc ih =>
      have hstep : c.val = b.val + 1 := by simpa [I] using hbc
      omega
  have hle := hmono hreach
  dsimp only [I] at hle
  omega

end ReachInstances

end Digraph
