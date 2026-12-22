module

public import PaperLib.Computability.AutomaticSequence.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Digits.Lemmas
import TauCeti.Computability.AutomaticSequence.ReadingDirection
import TauCeti.Data.Nat.Digits

/-!
# Linear Representations of Automatic Sequences

A linear representation `ρ : LinearRepresentation α ι R` over an input alphabet `α`, index type
`ι`, and coefficient carrier `R` consists of an initial row vector `ρ.init : ι → R`, transition
matrices `ρ.transition : α → Matrix ι ι R`, and a final column vector `ρ.final : ι → R`. Reading
a word `x : List α` from left to right updates state vectors by right vector-matrix
multiplication `s ↦ s ᵥ* ρ.transition a`, yielding the matrix-morphism semantics
`ρ.eval x = (ρ.init ᵥ* ρ.matrixWord x) ⬝ᵥ ρ.final`.

Viewing `ρ` as an output automaton `ρ.toDFAO` over `ι → R`, finiteness of the reachable
state-vector set `Set.range ρ.evalVec` guarantees `k`-automaticity of any sequence computed most
significant digit first (`isAutomatic_of_finite_range_evalVec`), and a transition-closed `Finset`
containing `ρ.init` certifies both `k`-automaticity and an explicit value-range bound
(`isAutomatic_of_closed_finset`, `isAutomatic_and_range_subset_of_closed_finset`). Functoriality
under ring homomorphisms and index equivalences (`mapRingHom`, `reindex`), constant representations
(`const`), and algebraic operations (`smul`, `neg`, `add`, `sub`) are complemented by positive
finite-reachability witnesses (`parityLinRep`, `parityAddSignLinRep`) and a rank-`2` integer
sharpness witness (`natCastBinaryLinRep`) computing `n ↦ (n : ℤ)` in binary.

## Main declarations

- `TauCeti.LinearRepresentation`, `TauCeti.LinearRepresentation.rank`: linear representations and
  finite index rank.
- `TauCeti.LinearRepresentation.stepVec`, `TauCeti.LinearRepresentation.evalVecFrom`,
  `TauCeti.LinearRepresentation.evalVec`, `TauCeti.LinearRepresentation.eval`,
  `TauCeti.LinearRepresentation.matrixWord`,
  `TauCeti.LinearRepresentation.evalVecFrom_eq_vecMul_matrixWord`,
  `TauCeti.LinearRepresentation.evalVec_eq_vecMul_matrixWord`,
  `TauCeti.LinearRepresentation.eval_eq_dotProduct_matrixWord`: word evaluation and matrix-morphism
  semantics.
- `TauCeti.LinearRepresentation.toDFAO`,
  `TauCeti.LinearRepresentation.reachable_toDFAO_eq_range_evalVec`,
  `TauCeti.LinearRepresentation.isAutomatic_of_finite_range_evalVec`,
  `TauCeti.LinearRepresentation.isAutomatic_of_finite_range_evalVec_ofDigits`,
  `TauCeti.LinearRepresentation.range_evalVec_subset_of_closed`,
  `TauCeti.LinearRepresentation.range_evalVec_subset_coe_of_closed`,
  `TauCeti.LinearRepresentation.isAutomatic_of_closed_finset`,
  `TauCeti.LinearRepresentation.isAutomatic_of_closed_finset_ofDigits`,
  `TauCeti.LinearRepresentation.range_evalVec_eq_of_closed_of_reachable`,
  `TauCeti.LinearRepresentation.ncard_range_evalVec_eq_of_closed_of_reachable`,
  `TauCeti.LinearRepresentation.isAutomatic_and_range_subset_of_closed_finset`:
  automaton bridge, closed-set reachability, exact cardinality, and automaticity criteria.
- `TauCeti.LinearRepresentation.mapRingHom`, `TauCeti.LinearRepresentation.reindex`,
  `TauCeti.LinearRepresentation.const`, `TauCeti.LinearRepresentation.smul`,
  `TauCeti.LinearRepresentation.neg`, `TauCeti.LinearRepresentation.add`,
  `TauCeti.LinearRepresentation.sub`: functoriality and algebraic operations.
- `TauCeti.parityLinRep`, `TauCeti.isAutomatic_parityIntSeq_via_linRep`,
  `TauCeti.signDigitSumLinRep`, `TauCeti.parityAddSignLinRep`,
  `TauCeti.isAutomatic_parityAddSign_via_linRep`, `TauCeti.natCastBinaryLinRep`,
  `TauCeti.infinite_range_evalVec_natCastBinaryLinRep`,
  `TauCeti.not_isAutomatic_natCastBinaryLinRep`: positive and sharpness witnesses.

## References

* Jeffrey Shallit, *A Dombi Counterexample with Positive Lower Density*, arXiv:2302.02138 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v w x y

namespace TauCeti

open scoped Matrix

/-- A **linear representation** over an input alphabet `α`, state index type `ι`, and coefficient
type `R`: an initial row vector `init`, a family of transition matrices `transition`, and a final
column vector `final`. -/
@[ext]
structure LinearRepresentation (α : Type u) (ι : Type v) (R : Type w) where
  /-- The initial row vector. -/
  init : ι → R
  /-- The transition matrix associated with each input letter. -/
  transition : α → Matrix ι ι R
  /-- The final column vector. -/
  final : ι → R

namespace LinearRepresentation

/-- The rank (state-space dimension) of a linear representation over a finite index type `ι`. -/
def rank {α : Type u} {ι : Type v} {R : Type w} [Fintype ι] (_ : LinearRepresentation α ι R) :
    ℕ :=
  Fintype.card ι

/-- Definitional unfolding of `LinearRepresentation.rank`. -/
theorem rank_def {α : Type u} {ι : Type v} {R : Type w} [Fintype ι]
    (ρ : LinearRepresentation α ι R) : ρ.rank = Fintype.card ι := (rfl)

/-! ### Word evaluation and matrix-morphism semantics -/

section Evaluation

variable {α : Type u} {ι : Type v} {R : Type w} [Fintype ι] [NonUnitalNonAssocSemiring R]
variable (ρ : LinearRepresentation α ι R)

/-- One-step state-vector update `s ᵥ* ρ.transition a` along an input letter `a`. -/
def stepVec (s : ι → R) (a : α) : ι → R :=
  s ᵥ* ρ.transition a

/-- Definitional unfolding of `LinearRepresentation.stepVec`. -/
theorem stepVec_def (s : ι → R) (a : α) : ρ.stepVec s a = s ᵥ* ρ.transition a := (rfl)

@[simp, grind =]
theorem stepVec_apply (s : ι → R) (a : α) (j : ι) :
    ρ.stepVec s a j = s ⬝ᵥ (ρ.transition a).col j := (rfl)

/-- State vector reached by running `ρ` from `s` on the word `x`, read from its head. -/
def evalVecFrom (s : ι → R) (x : List α) : ι → R :=
  x.foldl ρ.stepVec s

/-- Definitional unfolding of `LinearRepresentation.evalVecFrom`. -/
theorem evalVecFrom_def (s : ι → R) (x : List α) : ρ.evalVecFrom s x = x.foldl ρ.stepVec s := (rfl)

/-- Evaluating from `s` on the empty word leaves `s` unchanged. -/
@[simp, grind =]
theorem evalVecFrom_nil (s : ι → R) : ρ.evalVecFrom s [] = s := (rfl)

/-- Evaluating from `s` on `a :: x` updates `s` by `a` and then evaluates `x`. -/
@[simp, grind =]
theorem evalVecFrom_cons (s : ι → R) (a : α) (x : List α) :
    ρ.evalVecFrom s (a :: x) = ρ.evalVecFrom (ρ.stepVec s a) x := (rfl)

/-- Evaluating from `s` on a one-letter word `[a]` performs one step `ρ.stepVec s a`. -/
@[grind =]
theorem evalVecFrom_singleton (s : ι → R) (a : α) : ρ.evalVecFrom s [a] = ρ.stepVec s a := (rfl)

/-- Evaluating from `s` on `x ++ y` evaluates `x` first and then `y` from the resulting state. -/
@[simp, grind =]
theorem evalVecFrom_append (s : ι → R) (x y : List α) :
    ρ.evalVecFrom s (x ++ y) = ρ.evalVecFrom (ρ.evalVecFrom s x) y :=
  List.foldl_append

/-- Appending a single letter `a` applies one transition step `ρ.stepVec` after `x`. -/
@[grind =]
theorem evalVecFrom_append_singleton (s : ι → R) (x : List α) (a : α) :
    ρ.evalVecFrom s (x ++ [a]) = ρ.stepVec (ρ.evalVecFrom s x) a := by
  simp

/-- State vector reached from `ρ.init` along the word `x`. -/
def evalVec (x : List α) : ι → R :=
  ρ.evalVecFrom ρ.init x

/-- Definitional unfolding of `LinearRepresentation.evalVec`. -/
theorem evalVec_def (x : List α) : ρ.evalVec x = ρ.evalVecFrom ρ.init x := (rfl)

/-- Expressing `ρ.evalVec` in terms of `ρ.evalVecFrom ρ.init`. -/
theorem evalVec_eq_evalVecFrom (x : List α) : ρ.evalVec x = ρ.evalVecFrom ρ.init x := (rfl)

/-- The empty word reaches `ρ.init`. -/
@[simp, grind =]
theorem evalVec_nil : ρ.evalVec [] = ρ.init := (rfl)

/-- Evaluating `ρ.evalVec` on `a :: x` steps from `ρ.init` by `a` and then runs `x`. -/
@[simp, grind =]
theorem evalVec_cons (a : α) (x : List α) :
    ρ.evalVec (a :: x) = ρ.evalVecFrom (ρ.stepVec ρ.init a) x := (rfl)

/-- On a single letter `[a]`, `ρ.evalVec [a]` equals `ρ.stepVec ρ.init a`. -/
@[grind =]
theorem evalVec_singleton (a : α) : ρ.evalVec [a] = ρ.stepVec ρ.init a := (rfl)

/-- Evaluating `ρ.evalVec` on `x ++ y` continues with `evalVecFrom` on `y`. -/
@[grind =]
theorem evalVec_append (x y : List α) : ρ.evalVec (x ++ y) = ρ.evalVecFrom (ρ.evalVec x) y :=
  ρ.evalVecFrom_append ρ.init x y

/-- Appending a single letter `a` applies `ρ.stepVec` to `ρ.evalVec x`. -/
@[simp, grind =]
theorem evalVec_append_singleton (x : List α) (a : α) :
    ρ.evalVec (x ++ [a]) = ρ.stepVec (ρ.evalVec x) a :=
  ρ.evalVecFrom_append_singleton ρ.init x a

/-- Scalar evaluation `ρ.evalVec x ⬝ᵥ ρ.final` of a linear representation on a word `x`. -/
def eval (x : List α) : R :=
  ρ.evalVec x ⬝ᵥ ρ.final

/-- Definitional unfolding of `LinearRepresentation.eval`. -/
theorem eval_def (x : List α) : ρ.eval x = ρ.evalVec x ⬝ᵥ ρ.final := (rfl)

/-- Evaluating `ρ` on the empty word returns `ρ.init ⬝ᵥ ρ.final`. -/
@[simp, grind =]
theorem eval_nil : ρ.eval [] = ρ.init ⬝ᵥ ρ.final := (rfl)

/-- Evaluating `ρ` on `a :: x` steps from `ρ.init` by `a`, runs `x`, and dots with `ρ.final`. -/
@[grind =]
theorem eval_cons (a : α) (x : List α) :
    ρ.eval (a :: x) = ρ.evalVecFrom (ρ.stepVec ρ.init a) x ⬝ᵥ ρ.final := (rfl)

/-- Evaluating `ρ` on a one-letter word `[a]` returns `ρ.stepVec ρ.init a ⬝ᵥ ρ.final`. -/
@[simp, grind =]
theorem eval_singleton (a : α) : ρ.eval [a] = ρ.stepVec ρ.init a ⬝ᵥ ρ.final := (rfl)

/-- Evaluating `ρ` on a concatenated word `x ++ y`. -/
@[grind =]
theorem eval_append (x y : List α) :
    ρ.eval (x ++ y) = ρ.evalVecFrom (ρ.evalVec x) y ⬝ᵥ ρ.final := by
  rw [eval_def, evalVec_append]

/-- Evaluating `ρ` on `x ++ [a]` applies `ρ.stepVec` to `ρ.evalVec x` before dotting with
`ρ.final`. -/
@[simp, grind =]
theorem eval_append_singleton (x : List α) (a : α) :
    ρ.eval (x ++ [a]) = ρ.stepVec (ρ.evalVec x) a ⬝ᵥ ρ.final := by
  rw [eval_def, evalVec_append_singleton]

end Evaluation

section MatrixWord

variable {α : Type u} {ι : Type v} {R : Type w} [Fintype ι] [DecidableEq ι] [Semiring R]
variable (ρ : LinearRepresentation α ι R)

/-- Product of transition matrices along a word `x : List α`, multiplying left to right from `1`. -/
def matrixWord (x : List α) : Matrix ι ι R :=
  x.foldl (fun M a ↦ M * ρ.transition a) 1

/-- Definitional unfolding of `LinearRepresentation.matrixWord`. -/
theorem matrixWord_def (x : List α) :
    ρ.matrixWord x = x.foldl (fun M a ↦ M * ρ.transition a) 1 := (rfl)

/-- The word matrix along the empty word is the identity matrix. -/
@[simp, grind =]
theorem matrixWord_nil : ρ.matrixWord [] = 1 := (rfl)

private lemma foldl_mul_transition (M : Matrix ι ι R) (x : List α) :
    x.foldl (fun N a ↦ N * ρ.transition a) M = M * ρ.matrixWord x := by
  induction x generalizing M with
  | nil => simp [matrixWord_def]
  | cons a x ih =>
    simp only [List.foldl_cons, matrixWord_def]
    rw [ih, ih (1 * ρ.transition a), Matrix.one_mul, Matrix.mul_assoc]

/-- Word matrix evaluation is a monoid morphism from `List α` into `Matrix ι ι R`. -/
@[simp, grind =]
theorem matrixWord_append (x y : List α) :
    ρ.matrixWord (x ++ y) = ρ.matrixWord x * ρ.matrixWord y := by
  rw [matrixWord_def, List.foldl_append, ← matrixWord_def, ρ.foldl_mul_transition]

/-- Prepending a letter `a` multiplies `ρ.transition a` on the left. -/
@[simp, grind =]
theorem matrixWord_cons (a : α) (x : List α) :
    ρ.matrixWord (a :: x) = ρ.transition a * ρ.matrixWord x := by
  rw [matrixWord_def, List.foldl_cons, Matrix.one_mul, ρ.foldl_mul_transition]

/-- On a single letter `[a]`, `ρ.matrixWord [a]` equals `ρ.transition a`. -/
@[grind =]
theorem matrixWord_singleton (a : α) : ρ.matrixWord [a] = ρ.transition a := by simp

/-- Appending a single letter `a` multiplies `ρ.transition a` on the right. -/
@[grind =]
theorem matrixWord_append_singleton (x : List α) (a : α) :
    ρ.matrixWord (x ++ [a]) = ρ.matrixWord x * ρ.transition a := by simp

/-- Running `ρ.evalVecFrom s x` multiplies `s` on the right by `ρ.matrixWord x`. -/
@[grind =]
theorem evalVecFrom_eq_vecMul_matrixWord (s : ι → R) (x : List α) :
    ρ.evalVecFrom s x = s ᵥ* ρ.matrixWord x := by
  induction x generalizing s with
  | nil => simp
  | cons a x ih =>
    rw [evalVecFrom_cons, ih, matrixWord_cons, stepVec_def, Matrix.vecMul_vecMul]

/-- Evaluating `ρ.evalVec x` equals `ρ.init ᵥ* ρ.matrixWord x`. -/
@[grind =]
theorem evalVec_eq_vecMul_matrixWord (x : List α) :
    ρ.evalVec x = ρ.init ᵥ* ρ.matrixWord x :=
  ρ.evalVecFrom_eq_vecMul_matrixWord ρ.init x

/-- Bilinear matrix-morphism formula `ρ.eval x = (ρ.init ᵥ* ρ.matrixWord x) ⬝ᵥ ρ.final`. -/
@[grind =]
theorem eval_eq_dotProduct_matrixWord (x : List α) :
    ρ.eval x = (ρ.init ᵥ* ρ.matrixWord x) ⬝ᵥ ρ.final := by
  rw [eval_def, evalVec_eq_vecMul_matrixWord]

end MatrixWord

/-! ### DFAO bridge, closed-set reachability, and automaticity criteria -/

section AutomatonBridge

variable {α : Type u} {ι : Type v} {R : Type w} [Fintype ι] [NonUnitalNonAssocSemiring R]
variable (ρ : LinearRepresentation α ι R)

/-- View a linear representation `ρ` as a deterministic automaton with output over state vectors
`ι → R`. -/
def toDFAO : DFAO α (ι → R) R where
  step := ρ.stepVec
  start := ρ.init
  output s := s ⬝ᵥ ρ.final

/-- Definitional unfolding of `LinearRepresentation.toDFAO`. -/
theorem toDFAO_def : ρ.toDFAO = ⟨ρ.stepVec, ρ.init, fun s ↦ s ⬝ᵥ ρ.final⟩ := (rfl)

@[simp, grind =] theorem toDFAO_step : ρ.toDFAO.step = ρ.stepVec := (rfl)

@[simp, grind =] theorem toDFAO_start : ρ.toDFAO.start = ρ.init := (rfl)

@[simp, grind =] theorem toDFAO_output (s : ι → R) : ρ.toDFAO.output s = s ⬝ᵥ ρ.final := (rfl)

@[simp, grind =]
theorem evalFrom_toDFAO (s : ι → R) (x : List α) : ρ.toDFAO.evalFrom s x = ρ.evalVecFrom s x := by
  induction x generalizing s with
  | nil => simp
  | cons a x ih => simp [ih]

@[simp, grind =]
theorem eval_toDFAO (x : List α) : ρ.toDFAO.eval x = ρ.evalVec x := by
  rw [DFAO.eval_eq_evalFrom, evalFrom_toDFAO, toDFAO_start, evalVec_eq_evalVecFrom]

/-- Output of `ρ.toDFAO` on `x` equals `ρ.eval x`. -/
@[grind =]
theorem output_eval_toDFAO (x : List α) : ρ.toDFAO.output (ρ.toDFAO.eval x) = ρ.eval x := by
  rw [eval_toDFAO, toDFAO_output, eval_def]

/-- Reachable state set of `ρ.toDFAO` coincides with `Set.range ρ.evalVec`. -/
@[simp, grind =]
theorem reachable_toDFAO_eq_range_evalVec : ρ.toDFAO.reachable = Set.range ρ.evalVec := by
  rw [DFAO.reachable_def]
  ext s
  simp

/-- Any state-vector subset `S` containing `ρ.init` and closed under `ρ.stepVec` is invariant under
`ρ.evalVecFrom`. -/
theorem evalVecFrom_mem_of_closed {S : Set (ι → R)} (hstep : ∀ s ∈ S, ∀ a, ρ.stepVec s a ∈ S)
    {s : ι → R} (hs : s ∈ S) (x : List α) : ρ.evalVecFrom s x ∈ S := by
  induction x generalizing s with
  | nil => simpa using hs
  | cons a x ih =>
    rw [evalVecFrom_cons]
    exact ih (hstep s hs a)

/-- If `S ⊆ (ι → R)` contains `ρ.init` and is closed under `ρ.stepVec`, then every reachable state
vector lies in `S`. -/
theorem range_evalVec_subset_of_closed {S : Set (ι → R)} (hinit : ρ.init ∈ S)
    (hstep : ∀ s ∈ S, ∀ a, ρ.stepVec s a ∈ S) : Set.range ρ.evalVec ⊆ S := by
  rintro _ ⟨x, rfl⟩
  exact ρ.evalVecFrom_mem_of_closed hstep hinit x

/-- Finset version of `LinearRepresentation.range_evalVec_subset_of_closed`. -/
theorem range_evalVec_subset_coe_of_closed {S : Finset (ι → R)} (hinit : ρ.init ∈ S)
    (hstep : ∀ s ∈ S, ∀ a, ρ.stepVec s a ∈ S) : Set.range ρ.evalVec ⊆ (S : Set (ι → R)) :=
  ρ.range_evalVec_subset_of_closed (S := (S : Set (ι → R))) hinit hstep

/-- If `S` contains `ρ.init`, is closed under `ρ.stepVec`, and every element of `S` is reached by
`ρ.evalVec`, then `Set.range ρ.evalVec = S`. -/
theorem range_evalVec_eq_of_closed_of_reachable {S : Set (ι → R)} (hinit : ρ.init ∈ S)
    (hstep : ∀ s ∈ S, ∀ a, ρ.stepVec s a ∈ S) (hreach : ∀ s ∈ S, ∃ x, ρ.evalVec x = s) :
    Set.range ρ.evalVec = S :=
  Set.Subset.antisymm (ρ.range_evalVec_subset_of_closed hinit hstep) fun s hs ↦
    Set.mem_range.mpr (hreach s hs)

/-- Finset version of `LinearRepresentation.range_evalVec_eq_of_closed_of_reachable`. -/
theorem range_evalVec_eq_coe_of_closed_of_reachable {S : Finset (ι → R)} (hinit : ρ.init ∈ S)
    (hstep : ∀ s ∈ S, ∀ a, ρ.stepVec s a ∈ S) (hreach : ∀ s ∈ S, ∃ x, ρ.evalVec x = s) :
    Set.range ρ.evalVec = (S : Set (ι → R)) :=
  ρ.range_evalVec_eq_of_closed_of_reachable (S := (S : Set (ι → R))) hinit hstep hreach

/-- Exact reachable state-vector cardinality certified by a transition-closed reachable `Finset`. -/
theorem ncard_range_evalVec_eq_of_closed_of_reachable {S : Finset (ι → R)} (hinit : ρ.init ∈ S)
    (hstep : ∀ s ∈ S, ∀ a, ρ.stepVec s a ∈ S) (hreach : ∀ s ∈ S, ∃ x, ρ.evalVec x = s) :
    (Set.range ρ.evalVec).ncard = S.card := by
  rw [ρ.range_evalVec_eq_coe_of_closed_of_reachable hinit hstep hreach, Set.ncard_coe_finset]

/-- The range of `ρ.eval` is the image of `Set.range ρ.evalVec` under `s ↦ s ⬝ᵥ ρ.final`. -/
theorem range_eval_eq_image_range_evalVec :
    Set.range ρ.eval = (fun s ↦ s ⬝ᵥ ρ.final) '' Set.range ρ.evalVec := by
  ext r
  simp only [Set.mem_range, Set.mem_image, eval_def]
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨ρ.evalVec x, ⟨x, rfl⟩, rfl⟩
  · rintro ⟨s, ⟨x, rfl⟩, rfl⟩; exact ⟨x, rfl⟩

/-- Value-range bound induced by a transition-closed set `S` of state vectors. -/
theorem range_eval_subset_image_of_closed {S : Set (ι → R)} (hinit : ρ.init ∈ S)
    (hstep : ∀ s ∈ S, ∀ a, ρ.stepVec s a ∈ S) :
    Set.range ρ.eval ⊆ (fun s ↦ s ⬝ᵥ ρ.final) '' S := by
  rw [ρ.range_eval_eq_image_range_evalVec]
  exact Set.image_mono (ρ.range_evalVec_subset_of_closed hinit hstep)

/-- Exact value-range description when every vector in a closed set `S` is reachable. -/
theorem range_eval_eq_image_of_closed_of_reachable {S : Set (ι → R)} (hinit : ρ.init ∈ S)
    (hstep : ∀ s ∈ S, ∀ a, ρ.stepVec s a ∈ S) (hreach : ∀ s ∈ S, ∃ x, ρ.evalVec x = s) :
    Set.range ρ.eval = (fun s ↦ s ⬝ᵥ ρ.final) '' S := by
  rw [ρ.range_eval_eq_image_range_evalVec,
    ρ.range_evalVec_eq_of_closed_of_reachable hinit hstep hreach]

/-- **Automaticity from finite reachable state vectors (canonical MSB).** If a linear
representation `ρ` over `Fin k` has finitely many reachable state vectors and computes `a n` on
reversed canonical base-`k` expansions, then `a` is `k`-automatic. -/
theorem isAutomatic_of_finite_range_evalVec {k : ℕ} [NeZero k]
    (ρ : LinearRepresentation (Fin k) ι R) (hfin : (Set.range ρ.evalVec).Finite)
    {a : ℕ → R} (ha : ∀ n, a n = ρ.eval (((Nat.digits k n).map (Fin.ofNat k)).reverse)) :
    IsAutomatic k a := by
  have hreach : ρ.toDFAO.reachable.Finite := by
    simpa [reachable_toDFAO_eq_range_evalVec] using hfin
  have := hreach.to_subtype
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ρ.toDFAO.reachable
  refine isAutomatic_iff_exists_dfao_reverse.mpr
    ⟨Fin m, inferInstance, DFAO.reindex e ρ.toDFAO.restrictReachable, fun n ↦ ?_⟩
  rw [DFAO.output_eval_reindex, DFAO.output_eval_restrictReachable, output_eval_toDFAO, ha]

/-- **Automaticity from finite reachable state vectors (all-word MSB).** For `2 ≤ k`, if `ρ` over
`Fin k` has finitely many reachable state vectors and agrees with `a` on the base-`k` value of
every word read most significant digit first, then `a` is `k`-automatic. -/
theorem isAutomatic_of_finite_range_evalVec_ofDigits {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    (ρ : LinearRepresentation (Fin k) ι R) (hfin : (Set.range ρ.evalVec).Finite)
    {a : ℕ → R} (ha : ∀ x : List (Fin k), ρ.eval x = a (Nat.ofDigits k (x.map Fin.val).reverse)) :
    IsAutomatic k a := by
  refine ρ.isAutomatic_of_finite_range_evalVec hfin fun n ↦ ?_
  rw [ha, List.map_reverse, List.reverse_reverse, Nat.map_val_map_ofNat_digits hk,
    Nat.ofDigits_digits]

/-- Closed-finset automaticity criterion (canonical MSB): if `S : Finset (ι → R)` contains
`ρ.init` and is closed under `ρ.stepVec`, then any sequence computed most significant digit first
by `ρ` is `k`-automatic. -/
theorem isAutomatic_of_closed_finset {k : ℕ} [NeZero k]
    (ρ : LinearRepresentation (Fin k) ι R) {S : Finset (ι → R)} (hinit : ρ.init ∈ S)
    (hstep : ∀ s ∈ S, ∀ d, ρ.stepVec s d ∈ S) {a : ℕ → R}
    (ha : ∀ n, a n = ρ.eval (((Nat.digits k n).map (Fin.ofNat k)).reverse)) :
    IsAutomatic k a :=
  ρ.isAutomatic_of_finite_range_evalVec
    (S.finite_toSet.subset (ρ.range_evalVec_subset_coe_of_closed hinit hstep)) ha

/-- Closed-finset automaticity criterion (all-word MSB) for `2 ≤ k`. -/
theorem isAutomatic_of_closed_finset_ofDigits {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    (ρ : LinearRepresentation (Fin k) ι R) {S : Finset (ι → R)} (hinit : ρ.init ∈ S)
    (hstep : ∀ s ∈ S, ∀ d, ρ.stepVec s d ∈ S) {a : ℕ → R}
    (ha : ∀ x : List (Fin k), ρ.eval x = a (Nat.ofDigits k (x.map Fin.val).reverse)) :
    IsAutomatic k a :=
  ρ.isAutomatic_of_finite_range_evalVec_ofDigits hk
    (S.finite_toSet.subset (ρ.range_evalVec_subset_coe_of_closed hinit hstep)) ha

/-- Combined automaticity and explicit value-range certificate from a transition-closed `Finset`
containing `ρ.init`. -/
theorem isAutomatic_and_range_subset_of_closed_finset {k : ℕ} [NeZero k]
    (ρ : LinearRepresentation (Fin k) ι R) {S : Finset (ι → R)} (hinit : ρ.init ∈ S)
    (hstep : ∀ s ∈ S, ∀ d, ρ.stepVec s d ∈ S) {a : ℕ → R}
    (ha : ∀ n, a n = ρ.eval (((Nat.digits k n).map (Fin.ofNat k)).reverse)) :
    IsAutomatic k a ∧ Set.range a ⊆ (fun s ↦ s ⬝ᵥ ρ.final) '' (S : Set (ι → R)) := by
  refine ⟨ρ.isAutomatic_of_closed_finset hinit hstep ha, ?_⟩
  rintro _ ⟨n, rfl⟩
  rw [ha n]
  exact ρ.range_eval_subset_image_of_closed (S := (S : Set (ι → R))) hinit hstep ⟨_, rfl⟩

end AutomatonBridge

/-! ### Functoriality and algebraic operations -/

section MapRingHom

variable {α : Type u} {ι : Type v} {R : Type w} {S : Type x}

/-- Push a linear representation forward along a ring homomorphism `φ : R →+* S`. -/
def mapRingHom [Semiring R] [Semiring S] (φ : R →+* S) (ρ : LinearRepresentation α ι R) :
    LinearRepresentation α ι S where
  init := φ ∘ ρ.init
  transition a := (ρ.transition a).map φ
  final := φ ∘ ρ.final

/-- Definitional unfolding of `LinearRepresentation.mapRingHom`. -/
theorem mapRingHom_def [Semiring R] [Semiring S] (φ : R →+* S)
    (ρ : LinearRepresentation α ι R) :
    mapRingHom φ ρ =
      { init := φ ∘ ρ.init
        transition := fun a ↦ (ρ.transition a).map φ
        final := φ ∘ ρ.final } := (rfl)

@[simp, grind =]
theorem mapRingHom_init [Semiring R] [Semiring S] (φ : R →+* S)
    (ρ : LinearRepresentation α ι R) : (mapRingHom φ ρ).init = φ ∘ ρ.init := (rfl)

@[simp, grind =]
theorem mapRingHom_transition [Semiring R] [Semiring S] (φ : R →+* S)
    (ρ : LinearRepresentation α ι R) (a : α) :
    (mapRingHom φ ρ).transition a = (ρ.transition a).map φ := (rfl)

@[simp, grind =]
theorem mapRingHom_final [Semiring R] [Semiring S] (φ : R →+* S)
    (ρ : LinearRepresentation α ι R) : (mapRingHom φ ρ).final = φ ∘ ρ.final := (rfl)

@[simp, grind =]
theorem rank_mapRingHom [Fintype ι] [Semiring R] [Semiring S] (φ : R →+* S)
    (ρ : LinearRepresentation α ι R) : (mapRingHom φ ρ).rank = ρ.rank := (rfl)

@[simp, grind =]
theorem mapRingHom_id [Semiring R] (ρ : LinearRepresentation α ι R) :
    mapRingHom (RingHom.id R) ρ = ρ := by ext <;> simp

@[simp, grind =]
theorem mapRingHom_comp {T : Type y} [Semiring R] [Semiring S] [Semiring T]
    (φ : R →+* S) (ψ : S →+* T) (ρ : LinearRepresentation α ι R) :
    mapRingHom ψ (mapRingHom φ ρ) = mapRingHom (ψ.comp φ) ρ := by
  ext <;> simp [Function.comp_def]

section Eval

variable [Fintype ι] [Semiring R] [Semiring S]

@[simp, grind =]
theorem stepVec_mapRingHom (φ : R →+* S) (ρ : LinearRepresentation α ι R) (s : ι → R) (a : α) :
    (mapRingHom φ ρ).stepVec (φ ∘ s) a = φ ∘ ρ.stepVec s a := by
  ext j
  simp only [Function.comp_apply, stepVec_apply, φ.map_dotProduct]
  rfl

@[simp, grind =]
theorem evalVecFrom_mapRingHom (φ : R →+* S) (ρ : LinearRepresentation α ι R)
    (s : ι → R) (x : List α) :
    (mapRingHom φ ρ).evalVecFrom (φ ∘ s) x = φ ∘ ρ.evalVecFrom s x := by
  induction x generalizing s with
  | nil => simp
  | cons a x ih => simp [ih]

/-- Word state-vector evaluation commutes with `mapRingHom`. -/
@[simp, grind =]
theorem evalVec_mapRingHom (φ : R →+* S) (ρ : LinearRepresentation α ι R) (x : List α) :
    (mapRingHom φ ρ).evalVec x = φ ∘ ρ.evalVec x :=
  evalVecFrom_mapRingHom φ ρ ρ.init x

/-- Scalar word evaluation commutes with `mapRingHom`. -/
@[simp, grind =]
theorem eval_mapRingHom (φ : R →+* S) (ρ : LinearRepresentation α ι R) (x : List α) :
    (mapRingHom φ ρ).eval x = φ (ρ.eval x) := by
  rw [eval_def, eval_def, evalVec_mapRingHom, mapRingHom_final, φ.map_dotProduct]

@[simp, grind =]
theorem matrixWord_mapRingHom [DecidableEq ι] (φ : R →+* S) (ρ : LinearRepresentation α ι R)
    (x : List α) : (mapRingHom φ ρ).matrixWord x = (ρ.matrixWord x).map φ := by
  induction x with
  | nil => rw [matrixWord_nil, matrixWord_nil]; exact (Matrix.map_one φ φ.map_zero φ.map_one).symm
  | cons a x ih =>
    rw [matrixWord_cons, matrixWord_cons, ih, mapRingHom_transition]
    ext i j
    exact (φ.map_matrix_mul (ρ.transition a) (ρ.matrixWord x) i j).symm

end Eval

end MapRingHom

section Reindex

variable {α : Type u} {ι : Type v} {ι' : Type x} {R : Type w}

/-- Reindex the state space of a linear representation along an equivalence `e : ι ≃ ι'`. -/
def reindex (e : ι ≃ ι') (ρ : LinearRepresentation α ι R) : LinearRepresentation α ι' R where
  init := ρ.init ∘ e.symm
  transition a := (ρ.transition a).submatrix e.symm e.symm
  final := ρ.final ∘ e.symm

/-- Definitional unfolding of `LinearRepresentation.reindex`. -/
theorem reindex_def (e : ι ≃ ι') (ρ : LinearRepresentation α ι R) :
    reindex e ρ =
      { init := ρ.init ∘ e.symm
        transition := fun a ↦ (ρ.transition a).submatrix e.symm e.symm
        final := ρ.final ∘ e.symm } := (rfl)

@[simp, grind =]
theorem reindex_init (e : ι ≃ ι') (ρ : LinearRepresentation α ι R) :
    (reindex e ρ).init = ρ.init ∘ e.symm := (rfl)

@[simp, grind =]
theorem reindex_transition (e : ι ≃ ι') (ρ : LinearRepresentation α ι R) (a : α) :
    (reindex e ρ).transition a = (ρ.transition a).submatrix e.symm e.symm := (rfl)

@[simp, grind =]
theorem reindex_final (e : ι ≃ ι') (ρ : LinearRepresentation α ι R) :
    (reindex e ρ).final = ρ.final ∘ e.symm := (rfl)

@[simp, grind =]
theorem rank_reindex [Fintype ι] [Fintype ι'] (e : ι ≃ ι') (ρ : LinearRepresentation α ι R) :
    (reindex e ρ).rank = ρ.rank :=
  Fintype.card_congr e.symm

@[simp, grind =]
theorem reindex_refl (ρ : LinearRepresentation α ι R) : reindex (Equiv.refl ι) ρ = ρ := by
  ext <;> rfl

@[simp, grind =]
theorem reindex_trans {ι'' : Type y} (e₁ : ι ≃ ι') (e₂ : ι' ≃ ι'')
    (ρ : LinearRepresentation α ι R) :
    reindex e₂ (reindex e₁ ρ) = reindex (e₁.trans e₂) ρ := by ext <;> rfl

/-- Reindexing along `e` followed by `e.symm` returns `ρ`. -/
@[grind =]
theorem reindex_symm_reindex (e : ι ≃ ι') (ρ : LinearRepresentation α ι R) :
    reindex e.symm (reindex e ρ) = ρ := by
  rw [reindex_trans, Equiv.self_trans_symm, reindex_refl]

section Eval

variable [Fintype ι] [Fintype ι'] [NonUnitalNonAssocSemiring R]

@[simp, grind =]
theorem stepVec_reindex (e : ι ≃ ι') (ρ : LinearRepresentation α ι R) (s' : ι' → R) (a : α) :
    (reindex e ρ).stepVec s' a = ρ.stepVec (s' ∘ e) a ∘ e.symm := by
  rw [stepVec_def, reindex_transition, Matrix.submatrix_vecMul_equiv]; rfl

@[simp, grind =]
theorem evalVecFrom_reindex (e : ι ≃ ι') (ρ : LinearRepresentation α ι R)
    (s' : ι' → R) (x : List α) :
    (reindex e ρ).evalVecFrom s' x = ρ.evalVecFrom (s' ∘ e) x ∘ e.symm := by
  induction x generalizing s' with
  | nil => ext i; simp
  | cons a x ih =>
    rw [evalVecFrom_cons, stepVec_reindex, ih, evalVecFrom_cons]
    have hcomp : (ρ.stepVec (s' ∘ e) a ∘ e.symm) ∘ e = ρ.stepVec (s' ∘ e) a := by ext i; simp
    rw [hcomp]

/-- Word state-vector evaluation of `reindex e ρ` is `ρ.evalVec x ∘ e.symm`. -/
@[simp, grind =]
theorem evalVec_reindex (e : ι ≃ ι') (ρ : LinearRepresentation α ι R) (x : List α) :
    (reindex e ρ).evalVec x = ρ.evalVec x ∘ e.symm := by
  rw [evalVec_eq_evalVecFrom, evalVecFrom_reindex, reindex_init]
  have hinit : (ρ.init ∘ e.symm) ∘ e = ρ.init := by ext i; simp
  rw [hinit, ← evalVec_eq_evalVecFrom]

/-- Reindexing the state space preserves scalar word evaluation on every word. -/
@[simp, grind =]
theorem eval_reindex (e : ι ≃ ι') (ρ : LinearRepresentation α ι R) (x : List α) :
    (reindex e ρ).eval x = ρ.eval x := by
  rw [eval_def, eval_def, evalVec_reindex, reindex_final, comp_equiv_dotProduct_comp_equiv]

end Eval

end Reindex

section Const

variable {α : Type u} {R : Type w}

/-- Rank-`1` linear representation computing the constant sequence `r : R` on every word. -/
def const [One R] (r : R) : LinearRepresentation α Unit R where
  init _ := r
  transition _ := Matrix.of fun _ _ ↦ 1
  final _ := 1

/-- Definitional unfolding of `LinearRepresentation.const`. -/
theorem const_def [One R] (r : R) :
    (const r : LinearRepresentation α Unit R) =
      { init := fun _ ↦ r
        transition := fun _ ↦ Matrix.of fun _ _ ↦ 1
        final := fun _ ↦ 1 } := (rfl)

@[simp, grind =]
theorem const_init [One R] (r : R) (u : Unit) : (const (α := α) r).init u = r := (rfl)

@[simp, grind =]
theorem const_transition [One R] (r : R) (a : α) (u v : Unit) :
    (const (α := α) r).transition a u v = 1 := (rfl)

@[simp, grind =]
theorem const_final [One R] (r : R) (u : Unit) : (const (α := α) r).final u = 1 := (rfl)

@[simp, grind =]
theorem rank_const [One R] (r : R) : (const (α := α) r).rank = 1 := Fintype.card_unit

section Eval

variable [NonAssocSemiring R]

@[simp]
theorem stepVec_const (r c : R) (a : α) :
    (const (α := α) r).stepVec (fun _ ↦ c) a = fun _ ↦ c := by
  ext; simp [stepVec_apply, dotProduct]

@[simp]
theorem evalVecFrom_const (r c : R) (x : List α) :
    (const (α := α) r).evalVecFrom (fun _ ↦ c) x = fun _ ↦ c := by
  induction x with
  | nil => rfl
  | cons a x ih => rw [evalVecFrom_cons, stepVec_const, ih]

@[simp, grind =]
theorem evalVec_const (r : R) (x : List α) : (const (α := α) r).evalVec x = fun _ ↦ r :=
  evalVecFrom_const r r x

/-- Constant linear representation `const r` evaluates to `r` on every word. -/
@[simp, grind =]
theorem eval_const (r : R) (x : List α) : (const (α := α) r).eval x = r := by
  rw [eval_def, evalVec_const]; simp [dotProduct]

end Eval

end Const

section SmulNegAddSub

variable {α : Type u} {ι : Type v} {ι₁ : Type v} {ι₂ : Type x} {R : Type w}

/-- Left scalar multiplication `c * ρ` of a linear representation, scaling `ρ.init`. -/
def smul [Mul R] (c : R) (ρ : LinearRepresentation α ι R) : LinearRepresentation α ι R where
  init := c • ρ.init
  transition := ρ.transition
  final := ρ.final

/-- Definitional unfolding of `LinearRepresentation.smul`. -/
theorem smul_def [Mul R] (c : R) (ρ : LinearRepresentation α ι R) :
    smul c ρ = { init := c • ρ.init, transition := ρ.transition, final := ρ.final } := (rfl)

@[simp, grind =]
theorem smul_init [Mul R] (c : R) (ρ : LinearRepresentation α ι R) :
    (smul c ρ).init = c • ρ.init := (rfl)

@[simp, grind =]
theorem smul_transition [Mul R] (c : R) (ρ : LinearRepresentation α ι R) :
    (smul c ρ).transition = ρ.transition := (rfl)

@[simp, grind =]
theorem smul_final [Mul R] (c : R) (ρ : LinearRepresentation α ι R) :
    (smul c ρ).final = ρ.final := (rfl)

@[simp, grind =]
theorem rank_smul [Fintype ι] [Mul R] (c : R) (ρ : LinearRepresentation α ι R) :
    (smul c ρ).rank = ρ.rank := (rfl)

section SmulEval

variable [Fintype ι] [NonUnitalSemiring R]

@[simp, grind =]
theorem stepVec_smul (c : R) (ρ : LinearRepresentation α ι R) (s : ι → R) (a : α) :
    (smul c ρ).stepVec s a = ρ.stepVec s a := (rfl)

@[simp, grind =]
theorem evalVecFrom_smul (c : R) (ρ : LinearRepresentation α ι R) (s : ι → R) (x : List α) :
    (smul c ρ).evalVecFrom (c • s) x = c • ρ.evalVecFrom s x := by
  induction x generalizing s with
  | nil => simp
  | cons a x ih =>
    rw [evalVecFrom_cons, stepVec_smul, stepVec_def, Matrix.smul_vecMul, ← stepVec_def, ih,
      evalVecFrom_cons]

/-- State vector of `smul c ρ` equals `c • ρ.evalVec x`. -/
@[simp, grind =]
theorem evalVec_smul (c : R) (ρ : LinearRepresentation α ι R) (x : List α) :
    (smul c ρ).evalVec x = c • ρ.evalVec x :=
  evalVecFrom_smul c ρ ρ.init x

/-- Scalar word evaluation of `smul c ρ` equals `c * ρ.eval x`. -/
@[simp, grind =]
theorem eval_smul (c : R) (ρ : LinearRepresentation α ι R) (x : List α) :
    (smul c ρ).eval x = c * ρ.eval x := by
  rw [eval_def, evalVec_smul, smul_final, smul_dotProduct, smul_eq_mul, ← eval_def]

end SmulEval

/-- Negation `-ρ` of a linear representation, negating `ρ.init`. -/
def neg [Neg R] (ρ : LinearRepresentation α ι R) : LinearRepresentation α ι R where
  init := -ρ.init
  transition := ρ.transition
  final := ρ.final

/-- Definitional unfolding of `LinearRepresentation.neg`. -/
theorem neg_def [Neg R] (ρ : LinearRepresentation α ι R) :
    neg ρ = { init := -ρ.init, transition := ρ.transition, final := ρ.final } := (rfl)

@[simp, grind =] theorem neg_init [Neg R] (ρ : LinearRepresentation α ι R) :
    (neg ρ).init = -ρ.init := (rfl)

@[simp, grind =] theorem neg_transition [Neg R] (ρ : LinearRepresentation α ι R) :
    (neg ρ).transition = ρ.transition := (rfl)

@[simp, grind =] theorem neg_final [Neg R] (ρ : LinearRepresentation α ι R) :
    (neg ρ).final = ρ.final := (rfl)

@[simp, grind =] theorem rank_neg [Fintype ι] [Neg R] (ρ : LinearRepresentation α ι R) :
    (neg ρ).rank = ρ.rank := (rfl)

@[simp, grind =] theorem neg_neg [InvolutiveNeg R] (ρ : LinearRepresentation α ι R) :
    neg (neg ρ) = ρ := by ext <;> simp

section NegEval

variable [Fintype ι] [NonUnitalNonAssocRing R]

@[simp, grind =]
theorem stepVec_neg (ρ : LinearRepresentation α ι R) (s : ι → R) (a : α) :
    (neg ρ).stepVec s a = ρ.stepVec s a := (rfl)

@[simp, grind =]
theorem evalVecFrom_neg (ρ : LinearRepresentation α ι R) (s : ι → R) (x : List α) :
    (neg ρ).evalVecFrom (-s) x = -ρ.evalVecFrom s x := by
  induction x generalizing s with
  | nil => simp
  | cons a x ih =>
    rw [evalVecFrom_cons, stepVec_neg, stepVec_def, Matrix.neg_vecMul, ← stepVec_def, ih,
      evalVecFrom_cons]

/-- State vector of `neg ρ` equals `-ρ.evalVec x`. -/
@[simp, grind =]
theorem evalVec_neg (ρ : LinearRepresentation α ι R) (x : List α) :
    (neg ρ).evalVec x = -ρ.evalVec x :=
  evalVecFrom_neg ρ ρ.init x

/-- Scalar word evaluation of `neg ρ` equals `-ρ.eval x`. -/
@[simp, grind =]
theorem eval_neg (ρ : LinearRepresentation α ι R) (x : List α) :
    (neg ρ).eval x = -ρ.eval x := by
  rw [eval_def, evalVec_neg, neg_final, neg_dotProduct, ← eval_def]

end NegEval

/-- Direct sum of two linear representations over `ι₁ ⊕ ι₂`, computing the pointwise sum of
their word evaluations. -/
def add [Zero R] (ρ₁ : LinearRepresentation α ι₁ R) (ρ₂ : LinearRepresentation α ι₂ R) :
    LinearRepresentation α (ι₁ ⊕ ι₂) R where
  init := Sum.elim ρ₁.init ρ₂.init
  transition a := Matrix.fromBlocks (ρ₁.transition a) 0 0 (ρ₂.transition a)
  final := Sum.elim ρ₁.final ρ₂.final

/-- Definitional unfolding of `LinearRepresentation.add`. -/
theorem add_def [Zero R] (ρ₁ : LinearRepresentation α ι₁ R) (ρ₂ : LinearRepresentation α ι₂ R) :
    add ρ₁ ρ₂ =
      { init := Sum.elim ρ₁.init ρ₂.init
        transition := fun a ↦ Matrix.fromBlocks (ρ₁.transition a) 0 0 (ρ₂.transition a)
        final := Sum.elim ρ₁.final ρ₂.final } := (rfl)

@[simp, grind =]
theorem add_init [Zero R] (ρ₁ : LinearRepresentation α ι₁ R) (ρ₂ : LinearRepresentation α ι₂ R) :
    (add ρ₁ ρ₂).init = Sum.elim ρ₁.init ρ₂.init := (rfl)

@[simp, grind =]
theorem add_transition [Zero R] (ρ₁ : LinearRepresentation α ι₁ R)
    (ρ₂ : LinearRepresentation α ι₂ R) (a : α) :
    (add ρ₁ ρ₂).transition a = Matrix.fromBlocks (ρ₁.transition a) 0 0 (ρ₂.transition a) := (rfl)

@[simp, grind =]
theorem add_final [Zero R] (ρ₁ : LinearRepresentation α ι₁ R) (ρ₂ : LinearRepresentation α ι₂ R) :
    (add ρ₁ ρ₂).final = Sum.elim ρ₁.final ρ₂.final := (rfl)

@[simp, grind =]
theorem rank_add [Fintype ι₁] [Fintype ι₂] [Zero R]
    (ρ₁ : LinearRepresentation α ι₁ R) (ρ₂ : LinearRepresentation α ι₂ R) :
    (add ρ₁ ρ₂).rank = ρ₁.rank + ρ₂.rank :=
  Fintype.card_sum

section AddEval

variable [Fintype ι₁] [Fintype ι₂] [NonUnitalNonAssocSemiring R]

@[simp, grind =]
theorem stepVec_add (ρ₁ : LinearRepresentation α ι₁ R) (ρ₂ : LinearRepresentation α ι₂ R)
    (s₁ : ι₁ → R) (s₂ : ι₂ → R) (a : α) :
    (add ρ₁ ρ₂).stepVec (Sum.elim s₁ s₂) a = Sum.elim (ρ₁.stepVec s₁ a) (ρ₂.stepVec s₂ a) := by
  rw [stepVec_def, add_transition, Matrix.vecMul_fromBlocks]
  simp [stepVec_def, Function.comp_def]

@[simp, grind =]
theorem evalVecFrom_add (ρ₁ : LinearRepresentation α ι₁ R) (ρ₂ : LinearRepresentation α ι₂ R)
    (s₁ : ι₁ → R) (s₂ : ι₂ → R) (x : List α) :
    (add ρ₁ ρ₂).evalVecFrom (Sum.elim s₁ s₂) x =
      Sum.elim (ρ₁.evalVecFrom s₁ x) (ρ₂.evalVecFrom s₂ x) := by
  induction x generalizing s₁ s₂ with
  | nil => simp
  | cons a x ih => simp [ih]

/-- State vector of `add ρ₁ ρ₂` is `Sum.elim (ρ₁.evalVec x) (ρ₂.evalVec x)`. -/
@[simp, grind =]
theorem evalVec_add (ρ₁ : LinearRepresentation α ι₁ R) (ρ₂ : LinearRepresentation α ι₂ R)
    (x : List α) :
    (add ρ₁ ρ₂).evalVec x = Sum.elim (ρ₁.evalVec x) (ρ₂.evalVec x) :=
  evalVecFrom_add ρ₁ ρ₂ ρ₁.init ρ₂.init x

/-- Scalar word evaluation of `add ρ₁ ρ₂` equals `ρ₁.eval x + ρ₂.eval x`. -/
@[simp, grind =]
theorem eval_add (ρ₁ : LinearRepresentation α ι₁ R) (ρ₂ : LinearRepresentation α ι₂ R)
    (x : List α) :
    (add ρ₁ ρ₂).eval x = ρ₁.eval x + ρ₂.eval x := by
  rw [eval_def, evalVec_add, add_final, sumElim_dotProduct_sumElim, ← eval_def, ← eval_def]

end AddEval

/-- Difference `add ρ₁ (neg ρ₂)` of two linear representations over `ι₁ ⊕ ι₂`. -/
def sub [Zero R] [Neg R] (ρ₁ : LinearRepresentation α ι₁ R) (ρ₂ : LinearRepresentation α ι₂ R) :
    LinearRepresentation α (ι₁ ⊕ ι₂) R :=
  add ρ₁ (neg ρ₂)

/-- Definitional unfolding of `LinearRepresentation.sub`. -/
theorem sub_def [Zero R] [Neg R] (ρ₁ : LinearRepresentation α ι₁ R)
    (ρ₂ : LinearRepresentation α ι₂ R) : sub ρ₁ ρ₂ = add ρ₁ (neg ρ₂) := (rfl)

@[simp, grind =]
theorem sub_init [Zero R] [Neg R] (ρ₁ : LinearRepresentation α ι₁ R)
    (ρ₂ : LinearRepresentation α ι₂ R) :
    (sub ρ₁ ρ₂).init = Sum.elim ρ₁.init (-ρ₂.init) := (rfl)

@[simp, grind =]
theorem sub_transition [Zero R] [Neg R] (ρ₁ : LinearRepresentation α ι₁ R)
    (ρ₂ : LinearRepresentation α ι₂ R) (a : α) :
    (sub ρ₁ ρ₂).transition a = Matrix.fromBlocks (ρ₁.transition a) 0 0 (ρ₂.transition a) := (rfl)

@[simp, grind =]
theorem sub_final [Zero R] [Neg R] (ρ₁ : LinearRepresentation α ι₁ R)
    (ρ₂ : LinearRepresentation α ι₂ R) :
    (sub ρ₁ ρ₂).final = Sum.elim ρ₁.final ρ₂.final := (rfl)

@[simp, grind =]
theorem rank_sub [Fintype ι₁] [Fintype ι₂] [Zero R] [Neg R]
    (ρ₁ : LinearRepresentation α ι₁ R) (ρ₂ : LinearRepresentation α ι₂ R) :
    (sub ρ₁ ρ₂).rank = ρ₁.rank + ρ₂.rank :=
  Fintype.card_sum

section SubEval

variable [Fintype ι₁] [Fintype ι₂] [NonUnitalNonAssocRing R]

/-- State vector of `sub ρ₁ ρ₂` is `Sum.elim (ρ₁.evalVec x) (-ρ₂.evalVec x)`. -/
@[simp, grind =]
theorem evalVec_sub (ρ₁ : LinearRepresentation α ι₁ R) (ρ₂ : LinearRepresentation α ι₂ R)
    (x : List α) :
    (sub ρ₁ ρ₂).evalVec x = Sum.elim (ρ₁.evalVec x) (-ρ₂.evalVec x) := by
  rw [sub_def, evalVec_add, evalVec_neg]

/-- Scalar word evaluation of `sub ρ₁ ρ₂` equals `ρ₁.eval x - ρ₂.eval x`. -/
@[simp, grind =]
theorem eval_sub (ρ₁ : LinearRepresentation α ι₁ R) (ρ₂ : LinearRepresentation α ι₂ R)
    (x : List α) :
    (sub ρ₁ ρ₂).eval x = ρ₁.eval x - ρ₂.eval x := by
  rw [sub_def, eval_add, eval_neg, sub_eq_add_neg]

end SubEval

end SmulNegAddSub

end LinearRepresentation

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Rank-`2` integer linear representation over `Fin 2` computing `n ↦ (n % 2 : ℤ)` most
significant digit first. -/
def parityLinRep : LinearRepresentation (Fin 2) (Fin 2) ℤ where
  init := ![1, 0]
  transition d := Matrix.of fun _ j ↦ if d = j then 1 else 0
  final := ![0, 1]

/-- Definitional unfolding of `parityLinRep`. -/
theorem parityLinRep_def :
    parityLinRep =
      { init := ![1, 0]
        transition := fun d ↦ Matrix.of fun _ j ↦ if d = j then 1 else 0
        final := ![0, 1] } := (rfl)

@[simp, grind =] theorem parityLinRep_init : parityLinRep.init = ![1, 0] := (rfl)

@[simp, grind =]
theorem parityLinRep_transition (d i j : Fin 2) :
    parityLinRep.transition d i j = if d = j then 1 else 0 := (rfl)

@[simp, grind =] theorem parityLinRep_final : parityLinRep.final = ![0, 1] := (rfl)

/-- `parityLinRep` has rank `2`. -/
theorem rank_parityLinRep : parityLinRep.rank = 2 := Fintype.card_fin 2

private lemma stepVec_parityLinRep_mem {s : Fin 2 → ℤ}
    (hs : s = ![1, 0] ∨ s = ![0, 1]) (d : Fin 2) :
    parityLinRep.stepVec s d = if d = 0 then ![1, 0] else ![0, 1] := by
  rcases hs with rfl | rfl <;> fin_cases d <;>
    · ext i; fin_cases i <;> simp [LinearRepresentation.stepVec_apply, dotProduct, Fin.sum_univ_two]

private def parityStateFinset : Finset (Fin 2 → ℤ) :=
  {![1, 0], ![0, 1]}

private lemma parityLinRep_init_mem : parityLinRep.init ∈ parityStateFinset := by
  simp [parityStateFinset]

private lemma parityLinRep_step_mem {s : Fin 2 → ℤ} (hs : s ∈ parityStateFinset) (d : Fin 2) :
    parityLinRep.stepVec s d ∈ parityStateFinset := by
  simp only [parityStateFinset, Finset.mem_insert, Finset.mem_singleton] at hs ⊢
  rw [stepVec_parityLinRep_mem hs d]
  fin_cases d <;> simp

/-- Exact reachable state-vector set of `parityLinRep` is `{![1, 0], ![0, 1]}`. -/
theorem range_evalVec_parityLinRep :
    Set.range parityLinRep.evalVec = ({![1, 0], ![0, 1]} : Set (Fin 2 → ℤ)) := by
  have h := parityLinRep.range_evalVec_eq_coe_of_closed_of_reachable parityLinRep_init_mem
    (fun _ hs d ↦ parityLinRep_step_mem hs d) fun s hs ↦ ?_
  · simpa [parityStateFinset] using h
  · simp only [parityStateFinset, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact ⟨[], by simp⟩
    · refine ⟨[1], ?_⟩
      rw [LinearRepresentation.evalVec_singleton,
        stepVec_parityLinRep_mem (Or.inl parityLinRep_init) 1]
      simp

/-- The reachable state-vector set of `parityLinRep` has cardinality `2`. -/
theorem ncard_range_evalVec_parityLinRep : (Set.range parityLinRep.evalVec).ncard = 2 := by
  rw [range_evalVec_parityLinRep, Set.ncard_pair]
  intro h
  have h0 := congrFun h 0
  simp at h0

/-- The output range of `parityLinRep` is `{0, 1}`. -/
theorem range_eval_parityLinRep : Set.range parityLinRep.eval = ({0, 1} : Set ℤ) := by
  rw [LinearRepresentation.range_eval_eq_image_range_evalVec, range_evalVec_parityLinRep]
  ext z
  simp [dotProduct, Fin.sum_univ_two]

/-- Evaluation of `parityLinRep` on any binary word `x` computes its value modulo `2`. -/
theorem eval_parityLinRep (x : List (Fin 2)) :
    parityLinRep.eval x = ((Nat.ofDigits 2 (x.map Fin.val).reverse % 2 : ℕ) : ℤ) := by
  induction x using List.reverseRecOn with
  | nil => simp [dotProduct, Fin.sum_univ_two]
  | append_singleton x d ih =>
    have hmem : parityLinRep.evalVec x = ![1, 0] ∨ parityLinRep.evalVec x = ![0, 1] := by
      have hsub := parityLinRep.range_evalVec_subset_coe_of_closed parityLinRep_init_mem
        (fun _ hs a ↦ parityLinRep_step_mem hs a) ⟨x, rfl⟩
      simpa [parityStateFinset] using hsub
    rw [LinearRepresentation.eval_append_singleton, stepVec_parityLinRep_mem hmem d]
    simp only [List.map_append, List.map_cons, List.map_nil, List.reverse_append,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
      Nat.ofDigits_cons, Nat.add_mul_mod_self_left]
    fin_cases d <;> simp [dotProduct, Fin.sum_univ_two]

/-- `parityLinRep` certifies `2`-automaticity of `n ↦ (n % 2 : ℤ)` via
`LinearRepresentation.isAutomatic_of_closed_finset`. -/
theorem isAutomatic_parityIntSeq_via_linRep :
    IsAutomatic 2 (fun n : ℕ ↦ ((n % 2 : ℕ) : ℤ)) := by
  refine parityLinRep.isAutomatic_of_closed_finset parityLinRep_init_mem
    (fun _ hs d ↦ parityLinRep_step_mem hs d) fun n ↦ ?_
  rw [eval_parityLinRep, List.map_reverse, List.reverse_reverse,
    Nat.map_val_map_ofNat_digits (by decide), Nat.ofDigits_digits]

/-- Rank-`1` integer linear representation over `Fin 2` computing the binary digit-sum parity
sign `(-1) ^ (Nat.digits 2 n).sum`. -/
def signDigitSumLinRep : LinearRepresentation (Fin 2) Unit ℤ where
  init _ := 1
  transition d := Matrix.of fun _ _ ↦ if d = 0 then 1 else -1
  final _ := 1

/-- Definitional unfolding of `signDigitSumLinRep`. -/
theorem signDigitSumLinRep_def :
    signDigitSumLinRep =
      { init := fun _ ↦ 1
        transition := fun d ↦ Matrix.of fun _ _ ↦ if d = 0 then 1 else -1
        final := fun _ ↦ 1 } := (rfl)

@[simp, grind =] theorem signDigitSumLinRep_init (u : Unit) : signDigitSumLinRep.init u = 1 := (rfl)

@[simp, grind =]
theorem signDigitSumLinRep_transition (d : Fin 2) (u v : Unit) :
    signDigitSumLinRep.transition d u v = if d = 0 then 1 else -1 := (rfl)

@[simp, grind =]
theorem signDigitSumLinRep_final (u : Unit) : signDigitSumLinRep.final u = 1 := (rfl)

/-- `signDigitSumLinRep` has rank `1`. -/
theorem rank_signDigitSumLinRep : signDigitSumLinRep.rank = 1 := Fintype.card_unit

private lemma stepVec_signDigitSumLinRep (s : Unit → ℤ) (d : Fin 2) :
    signDigitSumLinRep.stepVec s d = fun _ ↦ (if d = 0 then 1 else -1) * s () := by
  ext; simp [LinearRepresentation.stepVec_apply, dotProduct, mul_comm]

/-- State-vector evaluation of `signDigitSumLinRep` on any word `x : List (Fin 2)`. -/
theorem evalVec_signDigitSumLinRep (x : List (Fin 2)) :
    signDigitSumLinRep.evalVec x = fun _ ↦ (-1 : ℤ) ^ (x.map Fin.val).sum := by
  induction x using List.reverseRecOn with
  | nil => simp; rfl
  | append_singleton x d ih =>
    rw [LinearRepresentation.evalVec_append_singleton, ih, stepVec_signDigitSumLinRep]
    ext
    fin_cases d <;> simp [pow_add, mul_comm]

/-- Scalar evaluation of `signDigitSumLinRep` computes `(-1) ^ (x.map Fin.val).sum`. -/
theorem eval_signDigitSumLinRep (x : List (Fin 2)) :
    signDigitSumLinRep.eval x = (-1 : ℤ) ^ (x.map Fin.val).sum := by
  rw [LinearRepresentation.eval_def, evalVec_signDigitSumLinRep]
  simp [dotProduct]

private def signStateFinset : Finset (Unit → ℤ) :=
  {fun _ ↦ 1, fun _ ↦ -1}

private lemma signDigitSumLinRep_init_mem : signDigitSumLinRep.init ∈ signStateFinset := by
  simp only [signStateFinset, Finset.mem_insert, Finset.mem_singleton]
  exact Or.inl rfl

private lemma signDigitSumLinRep_step_mem {s : Unit → ℤ} (hs : s ∈ signStateFinset) (d : Fin 2) :
    signDigitSumLinRep.stepVec s d ∈ signStateFinset := by
  simp only [signStateFinset, Finset.mem_insert, Finset.mem_singleton] at hs ⊢
  rw [stepVec_signDigitSumLinRep]
  rcases hs with rfl | rfl <;> fin_cases d <;> simp

/-- Direct sum of `parityLinRep` and `signDigitSumLinRep`, computing
`n ↦ (n % 2 : ℤ) + (-1) ^ (Nat.digits 2 n).sum` with rank `3`. -/
def parityAddSignLinRep : LinearRepresentation (Fin 2) (Fin 2 ⊕ Unit) ℤ :=
  parityLinRep.add signDigitSumLinRep

/-- `parityAddSignLinRep` has rank `3`. -/
theorem rank_parityAddSignLinRep : parityAddSignLinRep.rank = 3 := by
  rw [parityAddSignLinRep, LinearRepresentation.rank_add, rank_parityLinRep,
    rank_signDigitSumLinRep]

private def parityAddSignStateFinset : Finset (Fin 2 ⊕ Unit → ℤ) :=
  (parityStateFinset ×ˢ signStateFinset).image fun p ↦ Sum.elim p.1 p.2

private lemma parityAddSignLinRep_init_mem :
    parityAddSignLinRep.init ∈ parityAddSignStateFinset := by
  rw [parityAddSignLinRep, LinearRepresentation.add_init, parityAddSignStateFinset,
    Finset.mem_image]
  exact ⟨(parityLinRep.init, signDigitSumLinRep.init),
    Finset.mem_product.mpr ⟨parityLinRep_init_mem, signDigitSumLinRep_init_mem⟩, rfl⟩

private lemma parityAddSignLinRep_step_mem {s : Fin 2 ⊕ Unit → ℤ}
    (hs : s ∈ parityAddSignStateFinset) (d : Fin 2) :
    parityAddSignLinRep.stepVec s d ∈ parityAddSignStateFinset := by
  rw [parityAddSignStateFinset, Finset.mem_image] at hs ⊢
  rcases hs with ⟨⟨s₁, s₂⟩, hmem, rfl⟩
  rw [Finset.mem_product] at hmem
  rw [parityAddSignLinRep, LinearRepresentation.stepVec_add]
  exact ⟨(parityLinRep.stepVec s₁ d, signDigitSumLinRep.stepVec s₂ d),
    Finset.mem_product.mpr
      ⟨parityLinRep_step_mem hmem.1 d, signDigitSumLinRep_step_mem hmem.2 d⟩, rfl⟩

/-- Exact reachable state-vector set of `parityAddSignLinRep` has cardinality `4`. -/
theorem ncard_range_evalVec_parityAddSignLinRep :
    (Set.range parityAddSignLinRep.evalVec).ncard = 4 := by
  have hreach : ∀ s ∈ parityAddSignStateFinset, ∃ x, parityAddSignLinRep.evalVec x = s := by
    intro s hs
    rw [parityAddSignStateFinset, Finset.mem_image] at hs
    rcases hs with ⟨⟨s₁, s₂⟩, hmem, rfl⟩
    rw [Finset.mem_product] at hmem
    simp only [parityStateFinset, signStateFinset, Finset.mem_insert,
      Finset.mem_singleton] at hmem
    rcases hmem with ⟨rfl | rfl, rfl | rfl⟩
    · refine ⟨[], ?_⟩
      ext i; rcases i with i | ⟨⟩ <;> simp [parityAddSignLinRep]
    · refine ⟨[1, 0], ?_⟩
      rw [parityAddSignLinRep, LinearRepresentation.evalVec_add]
      ext i; rcases i with i | ⟨⟩
      · simp [LinearRepresentation.evalVec_cons, stepVec_parityLinRep_mem]
      · simp
    · refine ⟨[1, 1], ?_⟩
      rw [parityAddSignLinRep, LinearRepresentation.evalVec_add]
      ext i; rcases i with i | ⟨⟩
      · simp [LinearRepresentation.evalVec_cons, stepVec_parityLinRep_mem]
      · simp
    · refine ⟨[1], ?_⟩
      rw [parityAddSignLinRep, LinearRepresentation.evalVec_add]
      ext i; rcases i with i | ⟨⟩
      · simp [LinearRepresentation.evalVec_cons, stepVec_parityLinRep_mem]
      · simp
  rw [parityAddSignLinRep.ncard_range_evalVec_eq_of_closed_of_reachable
    parityAddSignLinRep_init_mem (fun _ hs d ↦ parityAddSignLinRep_step_mem hs d) hreach]
  rw [parityAddSignStateFinset, Finset.card_image_of_injective]
  · have hp : parityStateFinset.card = 2 := by
      rw [parityStateFinset, Finset.card_pair]
      intro h; have h0 := congrFun h 0; simp at h0
    have hs : signStateFinset.card = 2 := by
      rw [signStateFinset, Finset.card_pair]
      intro h; have h0 := congrFun h (); simp at h0
    rw [Finset.card_product, hp, hs]
  · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hab
    ext i
    · exact congrFun hab (Sum.inl i)
    · exact congrFun hab (Sum.inr i)

/-- Evaluation of `parityAddSignLinRep` on a word `x : List (Fin 2)`. -/
theorem eval_parityAddSignLinRep (x : List (Fin 2)) :
    parityAddSignLinRep.eval x =
      ((Nat.ofDigits 2 (x.map Fin.val).reverse % 2 : ℕ) : ℤ) +
        (-1 : ℤ) ^ (x.map Fin.val).sum := by
  rw [parityAddSignLinRep, LinearRepresentation.eval_add, eval_parityLinRep,
    eval_signDigitSumLinRep]

/-- `parityAddSignLinRep` certifies `2`-automaticity of
`n ↦ (n % 2 : ℤ) + (-1) ^ (Nat.digits 2 n).sum` via
`LinearRepresentation.isAutomatic_of_closed_finset`. -/
theorem isAutomatic_parityAddSign_via_linRep :
    IsAutomatic 2 (fun n : ℕ ↦ ((n % 2 : ℕ) : ℤ) + (-1 : ℤ) ^ (Nat.digits 2 n).sum) := by
  refine parityAddSignLinRep.isAutomatic_of_closed_finset parityAddSignLinRep_init_mem
    (fun _ hs d ↦ parityAddSignLinRep_step_mem hs d) fun n ↦ ?_
  rw [eval_parityAddSignLinRep]
  simp_rw [List.map_reverse, List.reverse_reverse, List.sum_reverse,
    Nat.map_val_map_ofNat_digits (b := 2) (by decide), Nat.ofDigits_digits]

/-- Rank-`2` integer linear representation over `Fin 2` computing `n ↦ (n : ℤ)` from reversed
binary expansions, witnessing that finite rank alone does not ensure finite reachable vectors or
automaticity. -/
def natCastBinaryLinRep : LinearRepresentation (Fin 2) (Fin 2) ℤ where
  init := ![0, 1]
  transition d := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 2 else 0) else (if j = 0 then (d : ℤ) else 1)
  final := ![1, 0]

/-- Definitional unfolding of `natCastBinaryLinRep`. -/
theorem natCastBinaryLinRep_def :
    natCastBinaryLinRep =
      { init := ![0, 1]
        transition := fun d ↦ Matrix.of fun i j ↦
          if i = 0 then (if j = 0 then 2 else 0) else (if j = 0 then (d : ℤ) else 1)
        final := ![1, 0] } := (rfl)

@[simp, grind =] theorem natCastBinaryLinRep_init : natCastBinaryLinRep.init = ![0, 1] := (rfl)

@[simp, grind =]
theorem natCastBinaryLinRep_transition (d i j : Fin 2) :
    natCastBinaryLinRep.transition d i j =
      if i = 0 then (if j = 0 then 2 else 0) else (if j = 0 then (d : ℤ) else 1) := (rfl)

@[simp, grind =] theorem natCastBinaryLinRep_final : natCastBinaryLinRep.final = ![1, 0] := (rfl)

/-- `natCastBinaryLinRep` has rank `2`. -/
theorem rank_natCastBinaryLinRep : natCastBinaryLinRep.rank = 2 := Fintype.card_fin 2

@[simp, grind =]
theorem stepVec_natCastBinaryLinRep (v : ℤ) (d : Fin 2) :
    natCastBinaryLinRep.stepVec ![v, 1] d = ![2 * v + (d : ℤ), 1] := by
  ext i
  fin_cases i <;>
    simp [LinearRepresentation.stepVec_apply, dotProduct, Fin.sum_univ_two, mul_comm]

/-- State vector of `natCastBinaryLinRep` on `x` records its MSB-first binary value in entry `0`. -/
theorem evalVec_natCastBinaryLinRep (x : List (Fin 2)) :
    natCastBinaryLinRep.evalVec x =
      ![((Nat.ofDigits 2 (x.map Fin.val).reverse : ℕ) : ℤ), 1] := by
  induction x using List.reverseRecOn with
  | nil => simp
  | append_singleton x d ih =>
    rw [LinearRepresentation.evalVec_append_singleton, ih, stepVec_natCastBinaryLinRep]
    simp only [List.map_append, List.map_cons, List.map_nil, List.reverse_append,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
      Nat.ofDigits_cons, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    ext i; fin_cases i <;> simp [add_comm]

/-- Scalar evaluation of `natCastBinaryLinRep` on any word `x : List (Fin 2)` equals
`((Nat.ofDigits 2 (x.map Fin.val).reverse : ℕ) : ℤ)`. -/
theorem eval_natCastBinaryLinRep (x : List (Fin 2)) :
    natCastBinaryLinRep.eval x = ((Nat.ofDigits 2 (x.map Fin.val).reverse : ℕ) : ℤ) := by
  rw [LinearRepresentation.eval_def, evalVec_natCastBinaryLinRep]
  simp [dotProduct, Fin.sum_univ_two]

/-- On canonical MSB binary expansions, `natCastBinaryLinRep` evaluates to `n : ℤ`. -/
theorem eval_natCastBinaryLinRep_digits (n : ℕ) :
    natCastBinaryLinRep.eval (((Nat.digits 2 n).map (Fin.ofNat 2)).reverse) = (n : ℤ) := by
  rw [eval_natCastBinaryLinRep, List.map_reverse, List.reverse_reverse,
    Nat.map_val_map_ofNat_digits (by decide), Nat.ofDigits_digits]

/-- The reachable state-vector set of the rank-`2` representation `natCastBinaryLinRep` is
infinite. -/
theorem infinite_range_evalVec_natCastBinaryLinRep :
    (Set.range natCastBinaryLinRep.evalVec).Infinite := by
  have hinj : Function.Injective
      (fun n : ℕ ↦ natCastBinaryLinRep.evalVec (((Nat.digits 2 n).map (Fin.ofNat 2)).reverse)) :=
    fun m n hmn ↦ by
      have h0 := congrFun hmn 0
      dsimp only at h0
      rw [evalVec_natCastBinaryLinRep, evalVec_natCastBinaryLinRep] at h0
      simp only [Matrix.cons_val_zero, List.map_reverse, List.reverse_reverse,
        Nat.map_val_map_ofNat_digits (b := 2) (by decide), Nat.ofDigits_digits] at h0
      exact Nat.cast_injective h0
  exact (Set.infinite_range_of_injective hinj).mono <| by
    rintro _ ⟨n, rfl⟩; exact ⟨_, rfl⟩

/-- The sequence computed by `natCastBinaryLinRep` is not `2`-automatic. -/
theorem not_isAutomatic_natCastBinaryLinRep :
    ¬ IsAutomatic 2 (fun n : ℕ ↦
      natCastBinaryLinRep.eval (((Nat.digits 2 n).map (Fin.ofNat 2)).reverse)) := by
  intro ha
  have heq :
      (fun n : ℕ ↦ natCastBinaryLinRep.eval (((Nat.digits 2 n).map (Fin.ofNat 2)).reverse)) =
        fun n : ℕ ↦ (n : ℤ) :=
    funext eval_natCastBinaryLinRep_digits
  rw [heq] at ha
  exact Set.infinite_range_of_injective Nat.cast_injective ha.finite_range

end Witnesses

end TauCeti
