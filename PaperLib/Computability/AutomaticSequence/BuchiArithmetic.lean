/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Computability.DFA
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import TauCeti.Computability.AutomaticSequence

import Mathlib.Computability.NFA
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Computability.AutomaticSequence.BoundedDigits
import TauCeti.Computability.AutomaticSequence.Cobham
import TauCeti.Computability.AutomaticSequence.Kernel
import TauCeti.Data.Nat.Digits

/-!
# Büchi Arithmetic and `k`-Automatic Relations

This module develops the theory of **`k`-automatic relations**
(`PaperLib.Computability.AutomaticSequence.IsAutomaticRel`, for integer radices `k ≥ 2`) and
**Büchi arithmetic** — first-order definability over `(ℕ, +, 0, 1, n ↦ s n)` for a `k`-automatic
sequence `s` — unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Parallel base-`k` digit encodings**: `tupleOfDigits k w` decodes a word
   `w : List (Fin m → Fin k)` of base-`k` digit tuples least-significant-digit first into a tuple
   `Fin m → ℕ`, while `parallelDigitsPadded k hk len x` and `parallelDigits k hk x` (`hk : 2 ≤ k`)
   encode any tuple `x : Fin m → ℕ` into a common-length word of base-`k` digit tuples padded with
   trailing zeros.
2. **`k`-automatic relations (`IsAutomaticRel`)**: a relation `R : (Fin m → ℕ) → Prop` is
   `k`-automatic if `2 ≤ k` and some finite-state `DFA (Fin m → Fin k) σ` accepts a word `w` if
   and only if `R (tupleOfDigits k w)`.
3. **Boolean, reindexing, and quantifier closure**: closure under constants, negation, conjunction,
   disjunction, implication, equivalence, coordinate reindexing (`IsAutomaticRel.comp_reindex`),
   existential and universal projection at coordinate `0` (`IsAutomaticRel.exists`,
   `IsAutomaticRel.forall`), block quantification (`exists_fin`, `forall_fin`), and
   arbitrary-coordinate quantification (`exists_insertNth`, `forall_insertNth`).
4. **Atomic arithmetic and automatic-sequence predicates**: 3-state carry automaton for addition
   (`isAutomaticRel_add`), equality, order, constants (`isAutomaticRel_eq`, `isAutomaticRel_le`,
   `isAutomaticRel_lt`, `isAutomaticRel_eq_zero`, `isAutomaticRel_eq_one`,
   `isAutomaticRel_eq_const`), and arbitrary predicates evaluated on `k`-automatic sequences
   (`IsAutomaticRel.of_automatic_eval`).
5. **Unary bridge**: equivalence between unary `k`-automatic relations and `k`-automatic Boolean
   sequences (`isAutomaticRel_one_iff_isAutomatic_bool`,
   `isAutomaticRel_one_iff_isAutomatic_decide`).
6. **First-order syntax and Büchi–Bruyère theorem**: inductive syntax `BuchiFormula Δ m` for
   `FO(ℕ, +, 0, 1, s)`, semantics `BuchiFormula.eval`, automaticity of every definable relation
   (`BuchiFormula.isAutomaticRel_eval`), coordinate combinators on `Fin m → ℕ`, and concrete
   positive and negative separation witnesses (powers of `2` in base `2` vs base `3`, and
   non-automaticity of squares and multiplication in every base `k ≥ 2`).

## Main definitions

* `PaperLib.Computability.AutomaticSequence.tupleOfDigits`,
  `PaperLib.Computability.AutomaticSequence.parallelDigitsLen`,
  `PaperLib.Computability.AutomaticSequence.parallelDigitsPadded`,
  `PaperLib.Computability.AutomaticSequence.parallelDigits`.
* `PaperLib.Computability.AutomaticSequence.IsAutomaticRel`.
* `PaperLib.Computability.AutomaticSequence.BuchiFormula`,
  `PaperLib.Computability.AutomaticSequence.BuchiFormula.eval`.

## Main results

* `PaperLib.Computability.AutomaticSequence.tupleOfDigits_parallelDigitsPadded`,
  `PaperLib.Computability.AutomaticSequence.tupleOfDigits_parallelDigits`,
  `PaperLib.Computability.AutomaticSequence.not_isAutomaticRel_of_lt_two`,
  `PaperLib.Computability.AutomaticSequence.IsAutomaticRel.exists_dfa_parallelDigits`.
* Boolean, reindexing, and quantifier closure (`IsAutomaticRel.not`, `IsAutomaticRel.and`,
  `IsAutomaticRel.or`, `IsAutomaticRel.comp_reindex`, `IsAutomaticRel.exists`,
  `IsAutomaticRel.forall`, `IsAutomaticRel.exists_fin`, `IsAutomaticRel.forall_fin`).
* Atomic arithmetic and sequence predicates (`isAutomaticRel_add`, `isAutomaticRel_eq`,
  `isAutomaticRel_le`, `isAutomaticRel_lt`, `isAutomaticRel_eq_const`,
  `IsAutomaticRel.of_automatic_eval`).
* Unary bridge (`isAutomaticRel_one_iff_isAutomatic_bool`,
  `isAutomaticRel_one_iff_isAutomatic_decide`).
* Büchi–Bruyère soundness (`BuchiFormula.isAutomaticRel_eval`) and witnesses
  (`isAutomaticRel_even`, `isAutomaticRel_pow_two_two`, `not_isAutomaticRel_pow_two_three`,
  `not_isAutomatic_squares`, `not_isAutomaticRel_squares`, `not_isAutomaticRel_mul`).

## References

* J. R. Büchi, *Weak second-order arithmetic and finite automata*, Z. Math. Logik Grundlag. Math.
  **6** (1960), 66–92, `doi:10.1002/malq.19600060105`.
* V. Bruyère, G. Hansel, C. Michaux, and R. Villemaire, *Logic and $p$-recognizable sets of
  integers*, Bull. Belg. Math. Soc. Simon Stevin **1** (1994), 191–238,
  `doi:10.36045/bbms/1103408547`.
* J.-P. Allouche and J. Shallit, *Automatic Sequences: Theory, Applications, Generalizations*,
  Cambridge University Press, 2003, `isbn:978-0-521-82332-6`, `doi:10.1017/cbo9780511546563`.
* J. Shallit, *The Logical Approach to Automatic Sequences*, Cambridge University Press, 2022,
  `isbn:978-1-108-74524-6`, `doi:10.1017/9781108775267`.
* Shuo Li, *A note on the Lie complexity and beyond*, arXiv:2207.05859 (2022) (source licensed
  under CC BY 4.0).

## Tags

automatic sequence, automatic relation, Büchi arithmetic, finite automaton, Cobham's theorem
-/

public section

universe u

namespace PaperLib.Computability.AutomaticSequence

/-! ### Parallel base-`k` digit encodings -/

section ParallelDigits

/-- Decode a word `w` of base-`k` digit `m`-tuples, read least significant digit first, into an
`m`-tuple of natural numbers. -/
@[expose] def tupleOfDigits (k : ℕ) {m : ℕ} (w : List (Fin m → Fin k)) : Fin m → ℕ :=
  fun j ↦ Nat.ofDigits k (w.map fun a ↦ (a j).val)

/-- Definitional unfolding of `tupleOfDigits`. -/
theorem tupleOfDigits_def (k : ℕ) {m : ℕ} (w : List (Fin m → Fin k)) :
    tupleOfDigits k w = fun j ↦ Nat.ofDigits k (w.map fun a ↦ (a j).val) :=
  rfl

@[simp]
theorem tupleOfDigits_nil (k m : ℕ) : tupleOfDigits k (m := m) [] = 0 :=
  rfl

@[simp]
theorem tupleOfDigits_cons (k : ℕ) {m : ℕ} (a : Fin m → Fin k) (w : List (Fin m → Fin k)) :
    tupleOfDigits k (a :: w) = fun j ↦ (a j).val + k * tupleOfDigits k w j :=
  rfl

/-- Decoding the concatenation of two digit-tuple words. -/
theorem tupleOfDigits_append (k : ℕ) {m : ℕ} (u v : List (Fin m → Fin k)) :
    tupleOfDigits k (u ++ v) =
      fun j ↦ tupleOfDigits k u j + k ^ u.length * tupleOfDigits k v j := by
  funext j
  simp [tupleOfDigits_def, Nat.ofDigits_append]

@[simp]
theorem tupleOfDigits_append_zero (k : ℕ) [NeZero k] {m : ℕ} (w : List (Fin m → Fin k)) :
    tupleOfDigits k (w ++ [fun _ ↦ 0]) = tupleOfDigits k w := by
  funext j
  simp [tupleOfDigits_def]

@[simp]
theorem tupleOfDigits_append_replicate_zero (k : ℕ) [NeZero k] {m : ℕ} (r : ℕ)
    (w : List (Fin m → Fin k)) :
    tupleOfDigits k (w ++ List.replicate r (fun _ ↦ 0)) = tupleOfDigits k w := by
  funext j
  simp [tupleOfDigits_def]

@[simp]
theorem tupleOfDigits_comp (k : ℕ) {m n : ℕ} (f : Fin m → Fin n)
    (w : List (Fin n → Fin k)) :
    tupleOfDigits k (w.map fun a j ↦ a (f j)) = tupleOfDigits k w ∘ f := by
  funext j
  simp [tupleOfDigits_def, List.map_map, Function.comp_def]

/-- The common length required to write all coordinates of `x : Fin m → ℕ` in base `k`. -/
@[expose] def parallelDigitsLen (k : ℕ) {m : ℕ} (x : Fin m → ℕ) : ℕ :=
  Finset.univ.sup fun j : Fin m ↦ (Nat.digits k (x j)).length

/-- Definitional unfolding of `parallelDigitsLen`. -/
theorem parallelDigitsLen_def (k : ℕ) {m : ℕ} (x : Fin m → ℕ) :
    parallelDigitsLen k x = Finset.univ.sup fun j : Fin m ↦ (Nat.digits k (x j)).length :=
  rfl

/-- Every coordinate's digit list has length at most `parallelDigitsLen k x`. -/
theorem length_digits_le_parallelDigitsLen (k : ℕ) {m : ℕ} (x : Fin m → ℕ) (j : Fin m) :
    (Nat.digits k (x j)).length ≤ parallelDigitsLen k x :=
  Finset.le_sup (f := fun j : Fin m ↦ (Nat.digits k (x j)).length) (Finset.mem_univ j)

/-- `parallelDigitsLen k x ≤ len` holds if and only if every coordinate has at most `len`
digits. -/
theorem parallelDigitsLen_le_iff {k len : ℕ} {m : ℕ} {x : Fin m → ℕ} :
    parallelDigitsLen k x ≤ len ↔ ∀ j : Fin m, (Nat.digits k (x j)).length ≤ len := by
  simp [parallelDigitsLen_def]

/-- For `2 ≤ k`, `parallelDigitsLen k x ≤ len` holds if and only if every coordinate is strictly
less than `k ^ len`. -/
theorem parallelDigitsLen_le_iff_lt_pow {k len : ℕ} (hk : 2 ≤ k) {m : ℕ} {x : Fin m → ℕ} :
    parallelDigitsLen k x ≤ len ↔ ∀ j : Fin m, x j < k ^ len := by
  simp [parallelDigitsLen_le_iff, Nat.digits_length_le_iff hk]

/-- Encode `x : Fin m → ℕ` as a length-`len` word of base-`k` digit tuples (`2 ≤ k`), read least
significant digit first and padded with trailing zeros. -/
@[expose] def parallelDigitsPadded (k : ℕ) (hk : 2 ≤ k) {m : ℕ} (len : ℕ) (x : Fin m → ℕ) :
    List (Fin m → Fin k) :=
  (List.finRange len).map fun i j ↦
    ⟨(Nat.digits k (x j)).getD i.val 0, by
      rw [Nat.getD_digits (x j) i.val hk]
      exact Nat.mod_lt _ (by omega)⟩

/-- Definitional unfolding of `parallelDigitsPadded`. -/
theorem parallelDigitsPadded_def (k : ℕ) (hk : 2 ≤ k) {m : ℕ} (len : ℕ) (x : Fin m → ℕ) :
    parallelDigitsPadded k hk len x =
      (List.finRange len).map fun i j ↦
        ⟨(Nat.digits k (x j)).getD i.val 0, by
          rw [Nat.getD_digits (x j) i.val hk]
          exact Nat.mod_lt _ (by omega)⟩ :=
  rfl

@[simp]
theorem length_parallelDigitsPadded (k : ℕ) (hk : 2 ≤ k) {m : ℕ} (len : ℕ) (x : Fin m → ℕ) :
    (parallelDigitsPadded k hk len x).length = len := by
  simp [parallelDigitsPadded_def]

private lemma map_finRange_getD_eq_append (L : List ℕ) {len : ℕ} (hlen : L.length ≤ len) :
    ((List.finRange len).map fun i ↦ L.getD i.val 0) = L ++ List.replicate (len - L.length) 0 := by
  refine List.ext_getElem (by simp; omega) fun i hi1 hi2 ↦ ?_
  simp only [List.length_map, List.length_finRange] at hi1
  simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast, List.getD_eq_getElem?_getD]
  by_cases hiL : i < L.length
  · rw [List.getElem?_eq_getElem hiL, Option.getD_some, List.getElem_append_left hiL]
  · have hle : L.length ≤ i := Nat.le_of_not_lt hiL
    rw [List.getElem?_eq_none hle, Option.getD_none, List.getElem_append_right hle,
      List.getElem_replicate]

/-- Decoding `parallelDigitsPadded k hk len x` recovers `x` whenever `2 ≤ k` and `len` is at least
`parallelDigitsLen k x`. -/
theorem tupleOfDigits_parallelDigitsPadded {k len : ℕ} (hk : 2 ≤ k) {m : ℕ}
    {x : Fin m → ℕ} (hlen : parallelDigitsLen k x ≤ len) :
    tupleOfDigits k (parallelDigitsPadded k hk len x) = x := by
  funext j
  simp only [tupleOfDigits_def, parallelDigitsPadded_def, List.map_map, Function.comp_def]
  rw [map_finRange_getD_eq_append _ (parallelDigitsLen_le_iff.mp hlen j),
    Nat.ofDigits_append_replicate_zero, Nat.ofDigits_digits]

/-- The canonical parallel base-`k` digit encoding (`2 ≤ k`) of `x : Fin m → ℕ`, padded to
`parallelDigitsLen k x`. -/
@[expose] def parallelDigits (k : ℕ) (hk : 2 ≤ k) {m : ℕ} (x : Fin m → ℕ) :
    List (Fin m → Fin k) :=
  parallelDigitsPadded k hk (parallelDigitsLen k x) x

/-- Definitional unfolding of `parallelDigits`. -/
theorem parallelDigits_def (k : ℕ) (hk : 2 ≤ k) {m : ℕ} (x : Fin m → ℕ) :
    parallelDigits k hk x = parallelDigitsPadded k hk (parallelDigitsLen k x) x :=
  rfl

@[simp]
theorem length_parallelDigits (k : ℕ) (hk : 2 ≤ k) {m : ℕ} (x : Fin m → ℕ) :
    (parallelDigits k hk x).length = parallelDigitsLen k x := by
  simp [parallelDigits_def]

@[simp]
theorem tupleOfDigits_parallelDigits {k : ℕ} (hk : 2 ≤ k) {m : ℕ} (x : Fin m → ℕ) :
    tupleOfDigits k (parallelDigits k hk x) = x :=
  tupleOfDigits_parallelDigitsPadded hk le_rfl

end ParallelDigits

/-! ### `k`-automatic relations -/

section Definition

/-- A relation `R : (Fin m → ℕ) → Prop` is **`k`-automatic** if `2 ≤ k` and some finite-state
deterministic automaton over `Fin m → Fin k` accepts a word `w` if and only if
`R (tupleOfDigits k w)`. -/
@[expose] def IsAutomaticRel (k : ℕ) {m : ℕ} (R : (Fin m → ℕ) → Prop) : Prop :=
  2 ≤ k ∧ ∃ (σ : Type) (_ : Fintype σ) (M : DFA (Fin m → Fin k) σ),
    ∀ w : List (Fin m → Fin k), w ∈ M.accepts ↔ R (tupleOfDigits k w)

/-- Definitional unfolding of `IsAutomaticRel`. -/
theorem isAutomaticRel_def (k : ℕ) {m : ℕ} (R : (Fin m → ℕ) → Prop) :
    IsAutomaticRel k R =
      (2 ≤ k ∧ ∃ (σ : Type) (_ : Fintype σ) (M : DFA (Fin m → Fin k) σ),
        ∀ w : List (Fin m → Fin k), w ∈ M.accepts ↔ R (tupleOfDigits k w)) :=
  rfl

/-- Characterization of `IsAutomaticRel`. -/
theorem isAutomaticRel_iff (k : ℕ) {m : ℕ} (R : (Fin m → ℕ) → Prop) :
    IsAutomaticRel k R ↔
      2 ≤ k ∧ ∃ (σ : Type) (_ : Fintype σ) (M : DFA (Fin m → Fin k) σ),
        ∀ w : List (Fin m → Fin k), w ∈ M.accepts ↔ R (tupleOfDigits k w) :=
  Iff.rfl

/-- Every `k`-automatic relation has base `2 ≤ k`. -/
theorem IsAutomaticRel.two_le {k m : ℕ} {R : (Fin m → ℕ) → Prop} (hR : IsAutomaticRel k R) :
    2 ≤ k :=
  hR.1

/-- No relation is `k`-automatic for degenerate bases `k < 2`. -/
theorem not_isAutomaticRel_of_lt_two {k m : ℕ} (hk : k < 2) (R : (Fin m → ℕ) → Prop) :
    ¬ IsAutomaticRel k R := fun h ↦ by
  have := h.1
  omega

/-- Any finite-state `DFA` (with state type in an arbitrary universe) recognizing `R` via
`tupleOfDigits k` for `2 ≤ k` witnesses `IsAutomaticRel k R`. -/
theorem DFA.isAutomaticRel {k m : ℕ} (hk : 2 ≤ k) {σ : Type*} [Finite σ]
    (M : DFA (Fin m → Fin k) σ) {R : (Fin m → ℕ) → Prop}
    (hM : ∀ w : List (Fin m → Fin k), w ∈ M.accepts ↔ R (tupleOfDigits k w)) :
    IsAutomaticRel k R := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
  refine ⟨hk, Fin n, inferInstance, DFA.reindex e M, fun w ↦ ?_⟩
  simpa using hM w

/-- `IsAutomaticRel` is invariant under extensional equivalence of relations. -/
theorem IsAutomaticRel.congr {k m : ℕ} {R S : (Fin m → ℕ) → Prop}
    (hR : IsAutomaticRel k R) (hRS : ∀ x, R x ↔ S x) : IsAutomaticRel k S := by
  obtain ⟨hk, σ, _, M, hM⟩ := hR
  exact ⟨hk, σ, inferInstance, M, fun w ↦ (hM w).trans (hRS (tupleOfDigits k w))⟩

/-- Every `k`-automatic relation admits a finite-state DFA recognizing `R x` on the canonical
parallel base-`k` digit encoding `parallelDigits k hR.two_le x`. -/
theorem IsAutomaticRel.exists_dfa_parallelDigits {k m : ℕ}
    {R : (Fin m → ℕ) → Prop} (hR : IsAutomaticRel k R) :
    ∃ (σ : Type) (_ : Fintype σ) (M : DFA (Fin m → Fin k) σ),
      ∀ x : Fin m → ℕ, parallelDigits k hR.two_le x ∈ M.accepts ↔ R x := by
  obtain ⟨hk, σ, _, M, hM⟩ := hR
  refine ⟨σ, inferInstance, M, fun x ↦ ?_⟩
  simpa [hk] using hM (parallelDigits k hk x)

end Definition

/-! ### Boolean, reindexing, and quantifier closure -/

section Closure

variable {k m n : ℕ}

/-- Any constant proposition defines a `k`-automatic relation for `2 ≤ k`. -/
theorem isAutomaticRel_const (hk : 2 ≤ k) (P : Prop) :
    IsAutomaticRel k (fun _ : Fin m → ℕ ↦ P) :=
  DFA.isAutomaticRel hk
    ({ step := fun _ _ ↦ (), start := (), accept := { _q : Unit | P } } :
      DFA (Fin m → Fin k) Unit)
    fun w ↦ by simp [DFA.mem_accepts]

/-- The identically true relation is `k`-automatic for `2 ≤ k`. -/
theorem isAutomaticRel_true (hk : 2 ≤ k) : IsAutomaticRel k (fun _ : Fin m → ℕ ↦ True) :=
  isAutomaticRel_const hk True

/-- The identically false relation is `k`-automatic for `2 ≤ k`. -/
theorem isAutomaticRel_false (hk : 2 ≤ k) : IsAutomaticRel k (fun _ : Fin m → ℕ ↦ False) :=
  isAutomaticRel_const hk False

/-- Negation preserves `k`-automaticity of relations. -/
theorem IsAutomaticRel.not {R : (Fin m → ℕ) → Prop} (hR : IsAutomaticRel k R) :
    IsAutomaticRel k (fun x ↦ ¬ R x) := by
  obtain ⟨hk, σ, _, M, hM⟩ := hR
  refine DFA.isAutomaticRel hk Mᶜ fun w ↦ ?_
  rw [DFA.accepts_compl]
  exact not_congr (hM w)

/-- Conjunction preserves `k`-automaticity of relations. -/
theorem IsAutomaticRel.and {R S : (Fin m → ℕ) → Prop}
    (hR : IsAutomaticRel k R) (hS : IsAutomaticRel k S) :
    IsAutomaticRel k (fun x ↦ R x ∧ S x) := by
  obtain ⟨hk, σ₁, _, M₁, hM₁⟩ := hR
  obtain ⟨_, σ₂, _, M₂, hM₂⟩ := hS
  refine DFA.isAutomaticRel hk (M₁.inter M₂) fun w ↦ ?_
  simp only [DFA.accepts_inter, Language.mem_inf]
  exact and_congr (hM₁ w) (hM₂ w)

/-- Disjunction preserves `k`-automaticity of relations. -/
theorem IsAutomaticRel.or {R S : (Fin m → ℕ) → Prop}
    (hR : IsAutomaticRel k R) (hS : IsAutomaticRel k S) :
    IsAutomaticRel k (fun x ↦ R x ∨ S x) := by
  obtain ⟨hk, σ₁, _, M₁, hM₁⟩ := hR
  obtain ⟨_, σ₂, _, M₂, hM₂⟩ := hS
  refine DFA.isAutomaticRel hk (M₁.union M₂) fun w ↦ ?_
  simp only [DFA.accepts_union, Language.mem_add]
  exact or_congr (hM₁ w) (hM₂ w)

/-- Implication preserves `k`-automaticity of relations. -/
theorem IsAutomaticRel.imp {R S : (Fin m → ℕ) → Prop}
    (hR : IsAutomaticRel k R) (hS : IsAutomaticRel k S) :
    IsAutomaticRel k (fun x ↦ R x → S x) :=
  (hR.not.or hS).congr fun _ ↦ by tauto

/-- Logical equivalence preserves `k`-automaticity of relations. -/
theorem IsAutomaticRel.iff {R S : (Fin m → ℕ) → Prop}
    (hR : IsAutomaticRel k R) (hS : IsAutomaticRel k S) :
    IsAutomaticRel k (fun x ↦ R x ↔ S x) :=
  ((hR.imp hS).and (hS.imp hR)).congr fun _ ↦ by tauto

/-- Pulling back a `k`-automatic relation along any coordinate reindexing map `f : Fin m → Fin n`
remains `k`-automatic. -/
theorem IsAutomaticRel.comp_reindex {R : (Fin m → ℕ) → Prop} (hR : IsAutomaticRel k R)
    (f : Fin m → Fin n) : IsAutomaticRel k (fun y : Fin n → ℕ ↦ R (y ∘ f)) := by
  obtain ⟨hk, σ, _, M, hM⟩ := hR
  refine DFA.isAutomaticRel hk (M.comap fun (a : Fin n → Fin k) j ↦ a (f j)) fun w ↦ ?_
  rw [DFA.mem_accepts, DFA.eval, DFA.evalFrom_comap]
  have hM' := hM (w.map fun a j ↦ a (f j))
  rw [DFA.mem_accepts, DFA.eval] at hM'
  simpa [tupleOfDigits_comp] using hM'

section Quantifiers

private lemma mem_evalFrom_nfa_exists_iff [NeZero k] {m : ℕ} {σ : Type}
    (M : DFA (Fin (m + 1) → Fin k) σ) (q₀ q : σ) (w : List (Fin m → Fin k)) :
    let N : NFA (Fin m → Fin k) σ :=
      { step := fun q a ↦ {M.step q (Fin.cons d a) | d : Fin k}
        start := {M.start}
        accept := {q | ∃ u : List (Fin k), M.evalFrom q (u.map fun d ↦ Fin.cons d 0) ∈ M.accept} }
    q ∈ N.evalFrom {q₀} w ↔
      ∃ v : List (Fin k), v.length = w.length ∧ M.evalFrom q₀ (List.zipWith Fin.cons v w) = q := by
  intro N
  induction w generalizing q₀ with
  | nil =>
    simp only [NFA.evalFrom_nil, Set.mem_singleton_iff, List.length_nil, List.length_eq_zero_iff,
      List.zipWith_nil_right]
    constructor
    · rintro rfl
      exact ⟨[], rfl, rfl⟩
    · rintro ⟨v, rfl, hq⟩
      simpa using hq.symm
  | cons a w ih =>
    rw [NFA.evalFrom_cons, NFA.mem_evalFrom_iff_exists, NFA.stepSet_singleton]
    constructor
    · rintro ⟨s, ⟨d, rfl⟩, hqs⟩
      obtain ⟨v', hv', hq⟩ := (ih (M.step q₀ (Fin.cons d a))).mp hqs
      exact ⟨d :: v', by simp [hv'], by simpa using hq⟩
    · rintro ⟨v, hv, hq⟩
      rcases v with _ | ⟨d, v'⟩
      · simp at hv
      · refine ⟨M.step q₀ (Fin.cons d a), ⟨d, rfl⟩, (ih _).mpr ⟨v', by simpa using hv, ?_⟩⟩
        simpa using hq

private lemma map_zipWith_cons {m : ℕ} (v : List (Fin k)) (w : List (Fin m → Fin k))
    (hv : v.length = w.length) :
    ((List.zipWith Fin.cons v w).map fun a : Fin (m + 1) → Fin k ↦ (a 0).val) =
        v.map Fin.val ∧
      ∀ i : Fin m,
        ((List.zipWith Fin.cons v w).map fun a : Fin (m + 1) → Fin k ↦ (a i.succ).val) =
          w.map fun a ↦ (a i).val := by
  induction v generalizing w with
  | nil =>
    cases w with
    | nil => simp
    | cons _ _ => simp at hv
  | cons d v ih =>
    cases w with
    | nil => simp at hv
    | cons a w =>
      obtain ⟨h0, hs⟩ := ih w (by simpa using hv)
      exact ⟨by simp [h0], fun i ↦ by simp [hs i]⟩

private lemma tupleOfDigits_zipWith_cons_append [NeZero k] {m : ℕ} (v u : List (Fin k))
    (w : List (Fin m → Fin k)) (hv : v.length = w.length) :
    tupleOfDigits k
        (List.zipWith Fin.cons v w ++ u.map fun d : Fin k ↦ Fin.cons d (0 : Fin m → Fin k)) =
      Fin.cons (Nat.ofDigits k ((v ++ u).map Fin.val)) (tupleOfDigits k w) := by
  obtain ⟨h0, hs⟩ := map_zipWith_cons v w hv
  funext j
  refine Fin.cases ?_ ?_ j
  · simp only [tupleOfDigits_def, List.map_append, List.map_map, Function.comp_def,
      Fin.cons_zero, h0]
  · intro i
    have hzero :
        ((u.map fun d : Fin k ↦ (Fin.cons d (0 : Fin m → Fin k) : Fin (m + 1) → Fin k)).map
            fun a : Fin (m + 1) → Fin k ↦ (a i.succ).val) =
          List.replicate u.length 0 := by
      induction u with
      | nil => rfl
      | cons d u ih => simp [ih, List.replicate_succ]
    simp only [tupleOfDigits_def, List.map_append, hs i, hzero,
      Nat.ofDigits_append_replicate_zero, Fin.cons_succ]

/-- Existential projection of the `0`-th coordinate preserves `k`-automaticity. -/
theorem IsAutomaticRel.exists {R : (Fin (m + 1) → ℕ) → Prop} (hR : IsAutomaticRel k R) :
    IsAutomaticRel k (fun x : Fin m → ℕ ↦ ∃ y : ℕ, R (Fin.cons y x)) := by
  classical
  obtain ⟨hk, σ, _, M, hM⟩ := hR
  have : NeZero k := ⟨by omega⟩
  let N : NFA (Fin m → Fin k) σ :=
    { step := fun q a ↦ {M.step q (Fin.cons d a) | d : Fin k}
      start := {M.start}
      accept := {q | ∃ u : List (Fin k), M.evalFrom q (u.map fun d ↦ Fin.cons d 0) ∈ M.accept} }
  refine DFA.isAutomaticRel hk N.toDFA fun w ↦ ?_
  rw [NFA.toDFA_correct, NFA.mem_accepts]
  constructor
  · rintro ⟨q, ⟨u, hacc⟩, hq⟩
    obtain ⟨v, hv, rfl⟩ := (mem_evalFrom_nfa_exists_iff M M.start q w).mp hq
    refine ⟨Nat.ofDigits k ((v ++ u).map Fin.val), ?_⟩
    rw [← tupleOfDigits_zipWith_cons_append v u w hv, ← hM, DFA.mem_accepts, DFA.eval,
      DFA.evalFrom_of_append]
    exact hacc
  · rintro ⟨y, hy⟩
    let dy : List (Fin k) := (Nat.digits k y).map (Fin.ofNat k)
    let dyPad : List (Fin k) := dy ++ List.replicate (w.length - dy.length) 0
    let v : List (Fin k) := dyPad.take w.length
    let u : List (Fin k) := dyPad.drop w.length
    have hle : w.length ≤ dyPad.length := by
      simp [dyPad]
      omega
    have hv : v.length = w.length := by
      simp [v, List.length_take, hle]
    have hvu : v ++ u = dyPad := List.take_append_drop w.length dyPad
    have hval : Nat.ofDigits k ((v ++ u).map Fin.val) = y := by
      rw [hvu]
      simp [dyPad, dy, List.map_append, Nat.map_val_map_ofNat_digits hk, Nat.ofDigits_digits]
    have hacc :
        M.eval (List.zipWith Fin.cons v w ++ u.map fun d ↦ Fin.cons d 0) ∈ M.accept := by
      rw [← DFA.mem_accepts, hM, tupleOfDigits_zipWith_cons_append v u w hv, hval]
      exact hy
    refine ⟨M.eval (List.zipWith Fin.cons v w), ⟨u, ?_⟩,
      (mem_evalFrom_nfa_exists_iff M M.start _ w).mpr ⟨v, hv, rfl⟩⟩
    simpa [DFA.eval, DFA.evalFrom_of_append] using hacc

/-- Universal projection of the `0`-th coordinate preserves `k`-automaticity. -/
theorem IsAutomaticRel.forall {R : (Fin (m + 1) → ℕ) → Prop} (hR : IsAutomaticRel k R) :
    IsAutomaticRel k (fun x : Fin m → ℕ ↦ ∀ y : ℕ, R (Fin.cons y x)) :=
  hR.not.exists.not.congr fun _ ↦ not_exists_not

/-- Existential projection of an arbitrary coordinate `i : Fin (m + 1)` preserves
`k`-automaticity. -/
theorem IsAutomaticRel.exists_insertNth {R : (Fin (m + 1) → ℕ) → Prop}
    (hR : IsAutomaticRel k R) (i : Fin (m + 1)) :
    IsAutomaticRel k (fun x : Fin m → ℕ ↦ ∃ y : ℕ, R (i.insertNth y x)) := by
  have h1 : IsAutomaticRel k (fun z : Fin (m + 1) → ℕ ↦ R (z ∘ (i.insertNth 0 Fin.succ))) :=
    hR.comp_reindex (i.insertNth 0 Fin.succ)
  refine h1.exists.congr fun x ↦ exists_congr fun y ↦ ?_
  have heq : Fin.cons y x ∘ i.insertNth 0 Fin.succ = i.insertNth y x := by
    funext j
    induction j using i.succAboveCases with
    | x => simp
    | p j => simp
  rw [heq]

/-- Universal projection of an arbitrary coordinate `i : Fin (m + 1)` preserves
`k`-automaticity. -/
theorem IsAutomaticRel.forall_insertNth {R : (Fin (m + 1) → ℕ) → Prop}
    (hR : IsAutomaticRel k R) (i : Fin (m + 1)) :
    IsAutomaticRel k (fun x : Fin m → ℕ ↦ ∀ y : ℕ, R (i.insertNth y x)) :=
  (hR.not.exists_insertNth i).not.congr fun _ ↦ not_exists_not

/-- Existential quantification over a block `Fin r → ℕ` of prefix coordinates preserves
`k`-automaticity. -/
theorem IsAutomaticRel.exists_fin :
    ∀ {r m : ℕ} {R : (Fin (r + m) → ℕ) → Prop}, IsAutomaticRel k R →
      IsAutomaticRel k (fun x : Fin m → ℕ ↦ ∃ u : Fin r → ℕ, R (Fin.append u x))
  | 0, m, R, hR =>
    (hR.comp_reindex (Fin.cast (Nat.zero_add m))).congr fun x ↦ by
      simp only [Fin.exists_fin_zero_pi, Function.comp_def]
      rw [show finZeroElim = Fin.elim0 from rfl, Fin.elim0_append]
      rfl
  | r + 1, m, R, hR => by
    let R' : (Fin (r + m + 1) → ℕ) → Prop :=
      fun z ↦ R (z ∘ Fin.cast (Nat.add_right_comm r 1 m))
    have hR' : IsAutomaticRel k R' := hR.comp_reindex _
    have h1 : IsAutomaticRel k (fun w : Fin (r + m) → ℕ ↦ ∃ y : ℕ, R' (Fin.cons y w)) :=
      hR'.exists
    have h2 :
        IsAutomaticRel k (fun x : Fin m → ℕ ↦ ∃ u : Fin r → ℕ, ∃ y : ℕ,
          R' (Fin.cons y (Fin.append u x))) :=
      IsAutomaticRel.exists_fin h1
    refine h2.congr fun x ↦ ?_
    rw [Fin.exists_fin_succ_pi]
    constructor
    · rintro ⟨u, y, h⟩
      refine ⟨y, u, ?_⟩
      simpa [R', Fin.append_cons, Function.comp_assoc] using h
    · rintro ⟨y, u, h⟩
      refine ⟨u, y, ?_⟩
      simpa [R', Fin.append_cons, Function.comp_assoc] using h

/-- Universal quantification over a block `Fin r → ℕ` of prefix coordinates preserves
`k`-automaticity. -/
theorem IsAutomaticRel.forall_fin {r m : ℕ} {R : (Fin (r + m) → ℕ) → Prop}
    (hR : IsAutomaticRel k R) :
    IsAutomaticRel k (fun x : Fin m → ℕ ↦ ∀ u : Fin r → ℕ, R (Fin.append u x)) :=
  hR.not.exists_fin.not.congr fun _ ↦ not_exists_not

end Quantifiers

end Closure

/-! ### Atomic arithmetic and automatic-sequence predicates -/

section Atomic

variable {k : ℕ}

private def zeroDFA (k : ℕ) : DFA (Fin 1 → Fin k) Bool where
  step q a := q && decide ((a 0).val = 0)
  start := true
  accept := {true}

private lemma evalFrom_zeroDFA_false (w : List (Fin 1 → Fin k)) :
    (zeroDFA k).evalFrom false w = false := by
  induction w with
  | nil => rfl
  | cons a w ih => simpa [zeroDFA] using ih

private lemma evalFrom_zeroDFA_true [NeZero k] (w : List (Fin 1 → Fin k)) :
    (zeroDFA k).evalFrom true w = true ↔ tupleOfDigits k w 0 = 0 := by
  induction w with
  | nil => simp [zeroDFA]
  | cons a w ih =>
    rw [DFA.evalFrom_cons, tupleOfDigits_cons, Nat.add_eq_zero_iff]
    by_cases ha : (a 0).val = 0
    · have ha0 : a 0 = 0 := Fin.ext ha
      have hstep : (zeroDFA k).step true a = true := by simp [zeroDFA, ha0]
      rw [hstep, ih]
      simp [ha, NeZero.ne k]
    · have ha0 : a 0 ≠ 0 := fun h ↦ ha (congrArg Fin.val h)
      have hstep : (zeroDFA k).step true a = false := by simp [zeroDFA, ha0]
      rw [hstep, evalFrom_zeroDFA_false]
      simp [ha]

/-- Testing equality to `0` is `k`-automatic for `2 ≤ k`. -/
theorem isAutomaticRel_eq_zero (hk : 2 ≤ k) :
    IsAutomaticRel k (fun x : Fin 1 → ℕ ↦ x 0 = 0) := by
  have : NeZero k := ⟨by omega⟩
  exact DFA.isAutomaticRel hk (zeroDFA k) fun w ↦ by
    simpa [DFA.mem_accepts, DFA.eval, zeroDFA] using evalFrom_zeroDFA_true w

private def addDFA (k : ℕ) : DFA (Fin 3 → Fin k) (Option Bool) where
  step q a := match q with
    | none => none
    | some c =>
      let s := (a 0).val + (a 1).val + c.toNat
      if s = (a 2).val then some false
      else if s = (a 2).val + k then some true
      else none
  start := some false
  accept := {some false}

private lemma evalFrom_addDFA_none (w : List (Fin 3 → Fin k)) :
    (addDFA k).evalFrom none w = none := by
  induction w with
  | nil => rfl
  | cons a w ih => simpa [addDFA] using ih

private lemma evalFrom_addDFA_some [NeZero k] (w : List (Fin 3 → Fin k)) (c : Bool) :
    (addDFA k).evalFrom (some c) w = some false ↔
      tupleOfDigits k w 0 + tupleOfDigits k w 1 + c.toNat = tupleOfDigits k w 2 := by
  induction w generalizing c with
  | nil =>
    cases c <;> simp [addDFA]
  | cons a w ih =>
    rw [DFA.evalFrom_cons]
    simp only [tupleOfDigits_cons]
    have hd0 : (a 0).val < k := (a 0).isLt
    have hd1 : (a 1).val < k := (a 1).isLt
    have hd2 : (a 2).val < k := (a 2).isLt
    have hlt : (a 0).val + (a 1).val + c.toNat < 2 * k := by
      cases c <;> simp <;> omega
    have hkpos : 0 < k := NeZero.pos k
    have hstep0 :
        (a 0).val + k * tupleOfDigits k w 0 + ((a 1).val + k * tupleOfDigits k w 1) + c.toNat =
          (a 0).val + (a 1).val + c.toNat + k * (tupleOfDigits k w 0 + tupleOfDigits k w 1) := by
      ring
    rw [hstep0]
    by_cases h0 : (a 0).val + (a 1).val + c.toNat = (a 2).val
    · have hst : (addDFA k).step (some c) a = some false := by
        simp [addDFA, h0]
      rw [hst, ih false, Bool.toNat_false, add_zero]
      constructor
      · intro h
        rw [h0, h]
      · intro h
        rw [h0] at h
        exact Nat.mul_left_cancel hkpos (Nat.add_left_cancel h)
    · by_cases h1 : (a 0).val + (a 1).val + c.toNat = (a 2).val + k
      · have hst : (addDFA k).step (some c) a = some true := by
          simp [addDFA, h1, NeZero.ne k]
        rw [hst, ih true, Bool.toNat_true, h1]
        constructor
        · intro h
          rw [← h]
          ring
        · intro h
          have hmul : k * (tupleOfDigits k w 0 + tupleOfDigits k w 1 + 1) =
              k * tupleOfDigits k w 2 := by
            linarith
          exact Nat.mul_left_cancel hkpos hmul
      · have hst : (addDFA k).step (some c) a = none := by
          simp [addDFA, h0, h1]
        rw [hst, evalFrom_addDFA_none]
        simp only [reduceCtorEq, false_iff]
        intro heq
        have hmod : ((a 0).val + (a 1).val + c.toNat) % k = (a 2).val := by
          have := congrArg (· % k) heq
          simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd2] at this
          exact this
        set q := ((a 0).val + (a 1).val + c.toNat) / k
        have hdiv : q < 2 := (Nat.div_lt_iff_lt_mul hkpos).mpr (by omega)
        have hdm := Nat.div_add_mod ((a 0).val + (a 1).val + c.toNat) k
        rw [hmod] at hdm
        change k * q + (a 2).val = (a 0).val + (a 1).val + c.toNat at hdm
        have hq01 : q = 0 ∨ q = 1 := Nat.lt_succ_iff_lt_or_eq.mp hdiv |>.imp Nat.lt_one_iff.mp id
        rcases hq01 with hq0 | hq1
        · rw [hq0, mul_zero, zero_add] at hdm
          exact h0 hdm.symm
        · rw [hq1, mul_one] at hdm
          exact h1 (by omega)

/-- Addition `x 0 + x 1 = x 2` is `k`-automatic for `2 ≤ k` via a 3-state carry DFA on
`Option Bool`. -/
theorem isAutomaticRel_add (hk : 2 ≤ k) :
    IsAutomaticRel k (fun x : Fin 3 → ℕ ↦ x 0 + x 1 = x 2) := by
  have : NeZero k := ⟨by omega⟩
  exact DFA.isAutomaticRel hk (addDFA k) fun w ↦ by
    simpa [DFA.mem_accepts, DFA.eval, addDFA] using evalFrom_addDFA_some w false

/-- Equality `x 0 = x 1` is `k`-automatic for `2 ≤ k`. -/
theorem isAutomaticRel_eq (hk : 2 ≤ k) :
    IsAutomaticRel k (fun x : Fin 2 → ℕ ↦ x 0 = x 1) := by
  have h1 : IsAutomaticRel k (fun y : Fin 3 → ℕ ↦ y 0 = 0 ∧ y 1 + y 0 = y 2) :=
    ((isAutomaticRel_eq_zero hk).comp_reindex (fun _ ↦ 0)).and
      ((isAutomaticRel_add hk).comp_reindex ![1, 0, 2])
  refine h1.exists.congr fun x ↦ ?_
  constructor
  · rintro ⟨z, hz, hadd⟩
    change x 0 + z = x 1 at hadd
    have : z = 0 := hz
    omega
  · intro h
    refine ⟨0, rfl, ?_⟩
    change x 0 + 0 = x 1
    rw [h, add_zero]

/-- Ordering `x 0 ≤ x 1` is `k`-automatic for `2 ≤ k`. -/
theorem isAutomaticRel_le (hk : 2 ≤ k) :
    IsAutomaticRel k (fun x : Fin 2 → ℕ ↦ x 0 ≤ x 1) := by
  have h1 : IsAutomaticRel k (fun y : Fin 3 → ℕ ↦ y 1 + y 0 = y 2) :=
    (isAutomaticRel_add hk).comp_reindex ![1, 0, 2]
  refine h1.exists.congr fun x ↦ ?_
  constructor
  · rintro ⟨z, hz⟩
    exact Nat.le.intro hz
  · intro h
    exact Nat.le.dest h

/-- Strict ordering `x 0 < x 1` is `k`-automatic for `2 ≤ k`. -/
theorem isAutomaticRel_lt (hk : 2 ≤ k) :
    IsAutomaticRel k (fun x : Fin 2 → ℕ ↦ x 0 < x 1) :=
  ((isAutomaticRel_le hk).comp_reindex ![1, 0]).not.congr fun x ↦ by
    simp [not_le]

/-- Equality to `1` is `k`-automatic for `2 ≤ k`. -/
theorem isAutomaticRel_eq_one (hk : 2 ≤ k) :
    IsAutomaticRel k (fun x : Fin 1 → ℕ ↦ x 0 = 1) := by
  have hlt : IsAutomaticRel k (fun y : Fin 2 → ℕ ↦ y 0 < y 1 → y 0 = 0) :=
    (isAutomaticRel_lt hk).imp ((isAutomaticRel_eq_zero hk).comp_reindex (fun _ ↦ 0))
  refine ((isAutomaticRel_eq_zero hk).not.and hlt.forall).congr fun x ↦ ?_
  constructor
  · rintro ⟨hx0, hfor⟩
    by_contra hne
    have h1lt : 1 < x 0 := by omega
    have h10 : 1 = 0 := hfor 1 h1lt
    exact one_ne_zero h10
  · intro hx
    rw [hx]
    refine ⟨one_ne_zero, fun y hy ↦ ?_⟩
    simp only [Fin.cons_zero, Fin.cons_one] at hy ⊢
    omega

/-- Equality to any fixed constant `c : ℕ` is `k`-automatic for `2 ≤ k`. -/
theorem isAutomaticRel_eq_const (hk : 2 ≤ k) (c : ℕ) :
    IsAutomaticRel k (fun x : Fin 1 → ℕ ↦ x 0 = c) := by
  induction c with
  | zero => exact isAutomaticRel_eq_zero hk
  | succ c ih =>
    have h1 : IsAutomaticRel k (fun y : Fin 2 → ℕ ↦ y 0 = c ∧ ∃ z : ℕ, z = 1 ∧ y 0 + z = y 1) :=
      (ih.comp_reindex (fun _ ↦ 0)).and
        ((((isAutomaticRel_eq_one hk).comp_reindex (fun _ ↦ 0)).and
          ((isAutomaticRel_add hk).comp_reindex ![1, 0, 2])).exists)
    refine h1.exists.congr fun x ↦ ?_
    simp [eq_comm]

/-- For `2 ≤ k`, any predicate `P : (Fin m → Δ) → Prop` evaluated on `(s (x 0), …, s (x (m-1)))`
of a `k`-automatic sequence `s : ℕ → Δ` defines a `k`-automatic relation. -/
theorem IsAutomaticRel.of_automatic_eval [NeZero k] (hk : 2 ≤ k) {Δ : Type*} {s : ℕ → Δ}
    (hs : TauCeti.IsAutomatic k s) {m : ℕ} (P : (Fin m → Δ) → Prop) :
    IsAutomaticRel k (fun x : Fin m → ℕ ↦ P (fun j ↦ s (x j))) := by
  obtain ⟨σ, _, M, hM⟩ := hs.exists_dfao_output_eval_eq_ofDigits hk (k - 1)
  have hksub : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
  let castD : Fin k → Fin (k - 1 + 1) := Fin.cast hksub.symm
  let A : DFA (Fin m → Fin k) (Fin m → σ) :=
    { step := fun f a j ↦ M.step (f j) (castD (a j))
      start := fun _ ↦ M.start
      accept := {f | P fun j ↦ M.output (f j)} }
  have hevalFrom :
      ∀ (w : List (Fin m → Fin k)) (f : Fin m → σ),
        A.evalFrom f w = fun j ↦ M.evalFrom (f j) (w.map fun a ↦ castD (a j)) := by
    intro w
    induction w with
    | nil =>
      intro f
      simp [A, DFA.evalFrom_nil, TauCeti.DFAO.evalFrom_nil]
    | cons a w ih =>
      intro f
      simpa [A, DFA.evalFrom_cons, TauCeti.DFAO.evalFrom_cons] using
        ih (fun j ↦ M.step (f j) (castD (a j)))
  refine DFA.isAutomaticRel hk A fun w ↦ ?_
  have heval : A.eval w = fun j ↦ M.eval (w.map fun a ↦ castD (a j)) := by
    simpa [DFA.eval, TauCeti.DFAO.eval_eq_evalFrom] using hevalFrom w (fun _ ↦ M.start)
  rw [DFA.mem_accepts, heval]
  simp only [A, Set.mem_ofPred_eq]
  have hout :
      (fun j ↦ M.output (M.eval (w.map fun a ↦ castD (a j)))) =
        (fun j ↦ s (tupleOfDigits k w j)) := by
    funext j
    rw [hM]
    simp [tupleOfDigits_def, castD, List.map_map, Function.comp_def]
  rw [hout]

/-- Testing `s (x 0) = d` is `k`-automatic when `s` is `k`-automatic (`2 ≤ k`). -/
theorem isAutomaticRel_automatic_eq_const [NeZero k] (hk : 2 ≤ k) {Δ : Type*} {s : ℕ → Δ}
    (hs : TauCeti.IsAutomatic k s) (d : Δ) :
    IsAutomaticRel k (fun x : Fin 1 → ℕ ↦ s (x 0) = d) :=
  IsAutomaticRel.of_automatic_eval hk hs fun v : Fin 1 → Δ ↦ v 0 = d

/-- Testing `s (x 0) = s (x 1)` is `k`-automatic when `s` is `k`-automatic (`2 ≤ k`). -/
theorem isAutomaticRel_automatic_eq [NeZero k] (hk : 2 ≤ k) {Δ : Type*} {s : ℕ → Δ}
    (hs : TauCeti.IsAutomatic k s) :
    IsAutomaticRel k (fun x : Fin 2 → ℕ ↦ s (x 0) = s (x 1)) :=
  IsAutomaticRel.of_automatic_eval hk hs fun v : Fin 2 → Δ ↦ v 0 = v 1

/-- Any binary relation `P (s (x 0)) (s (x 1))` on values of a `k`-automatic sequence `s` is
`k`-automatic (`2 ≤ k`). -/
theorem isAutomaticRel_automatic_rel [NeZero k] (hk : 2 ≤ k) {Δ : Type*} {s : ℕ → Δ}
    (hs : TauCeti.IsAutomatic k s) (P : Δ → Δ → Prop) :
    IsAutomaticRel k (fun x : Fin 2 → ℕ ↦ P (s (x 0)) (s (x 1))) :=
  IsAutomaticRel.of_automatic_eval hk hs fun v : Fin 2 → Δ ↦ P (v 0) (v 1)

end Atomic

/-! ### Unary bridge -/

section UnaryBridge

/-- For `2 ≤ k`, a Boolean predicate `p : ℕ → Bool` defines a unary `k`-automatic relation if and
only if `p` is a `k`-automatic sequence. -/
theorem isAutomaticRel_one_iff_isAutomatic_bool {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    (p : ℕ → Bool) :
    IsAutomaticRel k (fun x : Fin 1 → ℕ ↦ p (x 0) = true) ↔ TauCeti.IsAutomatic k p := by
  constructor
  · intro h
    classical
    obtain ⟨_, σ, _, M, hM⟩ := h
    let D : TauCeti.DFAO (Fin k) σ Bool :=
      { step := fun q d ↦ M.step q (fun _ ↦ d)
        start := M.start
        output := fun q ↦ decide (q ∈ M.accept) }
    have hevalFrom :
        ∀ (u : List (Fin k)) (q : σ),
          D.evalFrom q u = M.evalFrom q (u.map fun d _ ↦ d) := by
      intro u
      induction u with
      | nil =>
        intro q
        simp [TauCeti.DFAO.evalFrom_nil, DFA.evalFrom_nil]
      | cons d u ih =>
        intro q
        simpa [D, TauCeti.DFAO.evalFrom_cons, DFA.evalFrom_cons] using ih (M.step q fun _ ↦ d)
    have hD : ∀ n, p n = D.output (D.eval ((Nat.digits k n).map (Fin.ofNat k))) := by
      intro n
      let u : List (Fin k) := (Nat.digits k n).map (Fin.ofNat k)
      have hval : tupleOfDigits k (u.map fun d (_ : Fin 1) ↦ d) 0 = n := by
        have hmap :
            ((List.map (fun d (_ : Fin 1) ↦ d) u).map fun a ↦ (a 0).val) = Nat.digits k n := by
          rw [List.map_map]
          simpa [u, Function.comp_def] using Nat.map_val_map_ofNat_digits hk n
        change Nat.ofDigits k ((List.map (fun d (_ : Fin 1) ↦ d) u).map fun a ↦ (a 0).val) = n
        rw [hmap, Nat.ofDigits_digits]
      have hiff : D.output (D.eval u) = true ↔ p n = true := by
        have h1 : D.eval u = M.eval (u.map fun d _ ↦ d) := by
          simpa [D, TauCeti.DFAO.eval_eq_evalFrom, DFA.eval] using hevalFrom u M.start
        simp only [D, h1, decide_eq_true_eq, ← DFA.mem_accepts, hM, hval]
      exact (Bool.eq_iff_iff.mpr hiff).symm
    have hauto := D.isAutomatic
    rwa [show (fun n ↦ D.output (D.eval ((Nat.digits k n).map (Fin.ofNat k)))) = p from
      funext fun n ↦ (hD n).symm] at hauto
  · intro hp
    exact IsAutomaticRel.of_automatic_eval hk hp fun v : Fin 1 → Bool ↦ v 0 = true

/-- For `2 ≤ k` and a decidable predicate `P : ℕ → Prop`, the unary relation `P (x 0)` is
`k`-automatic if and only if the Boolean indicator `n ↦ decide (P n)` is `k`-automatic. -/
theorem isAutomaticRel_one_iff_isAutomatic_decide {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    (P : ℕ → Prop) [DecidablePred P] :
    IsAutomaticRel k (fun x : Fin 1 → ℕ ↦ P (x 0)) ↔
      TauCeti.IsAutomatic k fun n ↦ decide (P n) := by
  simpa using isAutomaticRel_one_iff_isAutomatic_bool hk (fun n ↦ decide (P n))

end UnaryBridge

/-! ### First-order syntax, Büchi–Bruyère theorem, and coordinate combinators -/

section BuchiLogic

/-- Syntax of first-order formulas in `FO(ℕ, +, 0, 1, s)` with `m` free variables, parameterized by
the output alphabet `Δ` of the sequence `s : ℕ → Δ`. -/
inductive BuchiFormula (Δ : Type u) : ℕ → Type u where
  /-- Equality `x i = x j`. -/
  | eq {m : ℕ} (i j : Fin m) : BuchiFormula Δ m
  /-- Addition `x i + x j = x l`. -/
  | add {m : ℕ} (i j l : Fin m) : BuchiFormula Δ m
  /-- Equality to a natural-number constant `x i = c`. -/
  | eqConst {m : ℕ} (i : Fin m) (c : ℕ) : BuchiFormula Δ m
  /-- Sequence value equality `s (x i) = d`. -/
  | seqEq {m : ℕ} (i : Fin m) (d : Δ) : BuchiFormula Δ m
  /-- Binary relation `P (s (x i)) (s (x j))` on sequence values. -/
  | seqRel {m : ℕ} (i j : Fin m) (P : Δ → Δ → Prop) : BuchiFormula Δ m
  /-- Logical negation `¬ φ`. -/
  | not {m : ℕ} (φ : BuchiFormula Δ m) : BuchiFormula Δ m
  /-- Logical conjunction `φ ∧ ψ`. -/
  | and {m : ℕ} (φ ψ : BuchiFormula Δ m) : BuchiFormula Δ m
  /-- Existential quantification `∃ y, φ (Fin.cons y x)`. -/
  | ex {m : ℕ} (φ : BuchiFormula Δ (m + 1)) : BuchiFormula Δ m

namespace BuchiFormula

/-- Disjunction of two Büchi formulas. -/
@[expose] def or {Δ : Type u} {m : ℕ} (φ ψ : BuchiFormula Δ m) : BuchiFormula Δ m :=
  .not (.and (.not φ) (.not ψ))

/-- Implication between two Büchi formulas. -/
@[expose] def imp {Δ : Type u} {m : ℕ} (φ ψ : BuchiFormula Δ m) : BuchiFormula Δ m :=
  .not (.and φ (.not ψ))

/-- Logical equivalence between two Büchi formulas. -/
@[expose] def iff {Δ : Type u} {m : ℕ} (φ ψ : BuchiFormula Δ m) : BuchiFormula Δ m :=
  .and (.imp φ ψ) (.imp ψ φ)

/-- Universal quantification over the `0`-th coordinate. -/
@[expose] def all {Δ : Type u} {m : ℕ} (φ : BuchiFormula Δ (m + 1)) : BuchiFormula Δ m :=
  .not (.ex (.not φ))

/-- Ordering `x i ≤ x j` expressed in `FO(ℕ, +)`. -/
@[expose] def le {Δ : Type u} {m : ℕ} (i j : Fin m) : BuchiFormula Δ m :=
  .ex (.add i.succ 0 j.succ)

/-- Strict ordering `x i < x j` expressed in `FO(ℕ, +)`. -/
@[expose] def lt {Δ : Type u} {m : ℕ} (i j : Fin m) : BuchiFormula Δ m :=
  .not (.le j i)

/-- Evaluate a Büchi formula `φ : BuchiFormula Δ m` relative to a sequence `s : ℕ → Δ` and variable
assignment `x : Fin m → ℕ`. -/
@[expose] def eval {Δ : Type u} (s : ℕ → Δ) : {m : ℕ} → BuchiFormula Δ m → (Fin m → ℕ) → Prop
  | _, .eq i j, x => x i = x j
  | _, .add i j l, x => x i + x j = x l
  | _, .eqConst i c, x => x i = c
  | _, .seqEq i d, x => s (x i) = d
  | _, .seqRel i j P, x => P (s (x i)) (s (x j))
  | _, .not φ, x => ¬ φ.eval s x
  | _, .and φ ψ, x => φ.eval s x ∧ ψ.eval s x
  | _, .ex φ, x => ∃ y : ℕ, φ.eval s (Fin.cons y x)

@[simp]
theorem eval_eq {Δ : Type u} (s : ℕ → Δ) {m : ℕ} (i j : Fin m) (x : Fin m → ℕ) :
    (BuchiFormula.eq i j : BuchiFormula Δ m).eval s x = (x i = x j) :=
  rfl

@[simp]
theorem eval_add {Δ : Type u} (s : ℕ → Δ) {m : ℕ} (i j l : Fin m) (x : Fin m → ℕ) :
    (BuchiFormula.add i j l : BuchiFormula Δ m).eval s x = (x i + x j = x l) :=
  rfl

@[simp]
theorem eval_eqConst {Δ : Type u} (s : ℕ → Δ) {m : ℕ} (i : Fin m) (c : ℕ) (x : Fin m → ℕ) :
    (BuchiFormula.eqConst i c : BuchiFormula Δ m).eval s x = (x i = c) :=
  rfl

@[simp]
theorem eval_seqEq {Δ : Type u} (s : ℕ → Δ) {m : ℕ} (i : Fin m) (d : Δ) (x : Fin m → ℕ) :
    (BuchiFormula.seqEq i d).eval s x = (s (x i) = d) :=
  rfl

@[simp]
theorem eval_seqRel {Δ : Type u} (s : ℕ → Δ) {m : ℕ} (i j : Fin m) (P : Δ → Δ → Prop)
    (x : Fin m → ℕ) :
    (BuchiFormula.seqRel i j P).eval s x = P (s (x i)) (s (x j)) :=
  rfl

@[simp]
theorem eval_not {Δ : Type u} (s : ℕ → Δ) {m : ℕ} (φ : BuchiFormula Δ m) (x : Fin m → ℕ) :
    (BuchiFormula.not φ).eval s x = ¬ φ.eval s x :=
  rfl

@[simp]
theorem eval_and {Δ : Type u} (s : ℕ → Δ) {m : ℕ} (φ ψ : BuchiFormula Δ m) (x : Fin m → ℕ) :
    (BuchiFormula.and φ ψ).eval s x = (φ.eval s x ∧ ψ.eval s x) :=
  rfl

@[simp]
theorem eval_ex {Δ : Type u} (s : ℕ → Δ) {m : ℕ} (φ : BuchiFormula Δ (m + 1)) (x : Fin m → ℕ) :
    (BuchiFormula.ex φ).eval s x = ∃ y : ℕ, φ.eval s (Fin.cons y x) :=
  rfl

@[simp]
theorem eval_or {Δ : Type u} (s : ℕ → Δ) {m : ℕ} (φ ψ : BuchiFormula Δ m) (x : Fin m → ℕ) :
    (φ.or ψ).eval s x ↔ φ.eval s x ∨ ψ.eval s x := by
  simp only [or, eval_not, eval_and]
  tauto

@[simp]
theorem eval_imp {Δ : Type u} (s : ℕ → Δ) {m : ℕ} (φ ψ : BuchiFormula Δ m) (x : Fin m → ℕ) :
    (φ.imp ψ).eval s x ↔ (φ.eval s x → ψ.eval s x) := by
  simp only [imp, eval_not, eval_and]
  tauto

@[simp]
theorem eval_iff {Δ : Type u} (s : ℕ → Δ) {m : ℕ} (φ ψ : BuchiFormula Δ m) (x : Fin m → ℕ) :
    (φ.iff ψ).eval s x ↔ (φ.eval s x ↔ ψ.eval s x) := by
  simp only [BuchiFormula.iff, eval_and, eval_imp]
  tauto

@[simp]
theorem eval_all {Δ : Type u} (s : ℕ → Δ) {m : ℕ} (φ : BuchiFormula Δ (m + 1)) (x : Fin m → ℕ) :
    (φ.all).eval s x ↔ ∀ y : ℕ, φ.eval s (Fin.cons y x) := by
  simp [all]

@[simp]
theorem eval_le {Δ : Type u} (s : ℕ → Δ) {m : ℕ} (i j : Fin m) (x : Fin m → ℕ) :
    (BuchiFormula.le i j : BuchiFormula Δ m).eval s x ↔ x i ≤ x j := by
  simp [BuchiFormula.le, le_iff_exists_add, eq_comm]

@[simp]
theorem eval_lt {Δ : Type u} (s : ℕ → Δ) {m : ℕ} (i j : Fin m) (x : Fin m → ℕ) :
    (BuchiFormula.lt i j : BuchiFormula Δ m).eval s x ↔ x i < x j := by
  simp [BuchiFormula.lt]

end BuchiFormula

section CoordCombinators

variable {k m : ℕ}

/-- Coordinate equality `x i = x j` is `k`-automatic for `2 ≤ k`. -/
theorem isAutomaticRel_coord_eq (hk : 2 ≤ k) (i j : Fin m) :
    IsAutomaticRel k (fun x : Fin m → ℕ ↦ x i = x j) :=
  ((isAutomaticRel_eq hk).comp_reindex ![i, j]).congr fun _ ↦ by simp

/-- Coordinate ordering `x i ≤ x j` is `k`-automatic for `2 ≤ k`. -/
theorem isAutomaticRel_coord_le (hk : 2 ≤ k) (i j : Fin m) :
    IsAutomaticRel k (fun x : Fin m → ℕ ↦ x i ≤ x j) :=
  ((isAutomaticRel_le hk).comp_reindex ![i, j]).congr fun _ ↦ by simp

/-- Coordinate strict ordering `x i < x j` is `k`-automatic for `2 ≤ k`. -/
theorem isAutomaticRel_coord_lt (hk : 2 ≤ k) (i j : Fin m) :
    IsAutomaticRel k (fun x : Fin m → ℕ ↦ x i < x j) :=
  ((isAutomaticRel_lt hk).comp_reindex ![i, j]).congr fun _ ↦ by simp

/-- Coordinate constant equality `x i = c` is `k`-automatic for `2 ≤ k`. -/
theorem isAutomaticRel_coord_eq_const (hk : 2 ≤ k) (i : Fin m) (c : ℕ) :
    IsAutomaticRel k (fun x : Fin m → ℕ ↦ x i = c) :=
  (isAutomaticRel_eq_const hk c).comp_reindex (fun _ ↦ i)

/-- Coordinate addition `x i + x j = x l` is `k`-automatic for `2 ≤ k`. -/
theorem isAutomaticRel_coord_add (hk : 2 ≤ k) (i j l : Fin m) :
    IsAutomaticRel k (fun x : Fin m → ℕ ↦ x i + x j = x l) :=
  ((isAutomaticRel_add hk).comp_reindex ![i, j, l]).congr fun _ ↦ by simp

/-- Coordinate shifted equality `x i + c = x j` is `k`-automatic for `2 ≤ k`. -/
theorem isAutomaticRel_coord_add_const (hk : 2 ≤ k) (i j : Fin m) (c : ℕ) :
    IsAutomaticRel k (fun x : Fin m → ℕ ↦ x i + c = x j) := by
  have h1 : IsAutomaticRel k (fun y : Fin (m + 1) → ℕ ↦ y 0 = c ∧ y i.succ + y 0 = y j.succ) :=
    (isAutomaticRel_coord_eq_const hk 0 c).and (isAutomaticRel_coord_add hk i.succ 0 j.succ)
  refine h1.exists.congr fun x ↦ ?_
  simp

/-- Coordinate sum bound `x i + x j ≤ x l` is `k`-automatic for `2 ≤ k`. -/
theorem isAutomaticRel_coord_le_add (hk : 2 ≤ k) (i j l : Fin m) :
    IsAutomaticRel k (fun x : Fin m → ℕ ↦ x i + x j ≤ x l) := by
  have h1 :
      IsAutomaticRel k (fun y : Fin (m + 1) → ℕ ↦ y i.succ + y j.succ = y 0 ∧ y 0 ≤ y l.succ) :=
    (isAutomaticRel_coord_add hk i.succ j.succ 0).and (isAutomaticRel_coord_le hk 0 l.succ)
  refine h1.exists.congr fun x ↦ ?_
  simp

/-- Coordinate strict sum bound `x i + x j < x l` is `k`-automatic for `2 ≤ k`. -/
theorem isAutomaticRel_coord_lt_add (hk : 2 ≤ k) (i j l : Fin m) :
    IsAutomaticRel k (fun x : Fin m → ℕ ↦ x i + x j < x l) := by
  have h1 :
      IsAutomaticRel k (fun y : Fin (m + 1) → ℕ ↦ y i.succ + y j.succ = y 0 ∧ y 0 < y l.succ) :=
    (isAutomaticRel_coord_add hk i.succ j.succ 0).and (isAutomaticRel_coord_lt hk 0 l.succ)
  refine h1.exists.congr fun x ↦ ?_
  simp

/-- Coordinate constant lower bound `c ≤ x i` is `k`-automatic for `2 ≤ k`. -/
theorem isAutomaticRel_coord_const_le (hk : 2 ≤ k) (c : ℕ) (i : Fin m) :
    IsAutomaticRel k (fun x : Fin m → ℕ ↦ c ≤ x i) := by
  have h1 : IsAutomaticRel k (fun y : Fin (m + 1) → ℕ ↦ y 0 = c ∧ y 0 ≤ y i.succ) :=
    (isAutomaticRel_coord_eq_const hk 0 c).and (isAutomaticRel_coord_le hk 0 i.succ)
  refine h1.exists.congr fun x ↦ ?_
  simp

/-- Coordinate sequence fiber `s (x i) = d` is `k`-automatic when `s` is `k`-automatic (`2 ≤ k`). -/
theorem isAutomaticRel_coord_seq_eq_const [NeZero k] (hk : 2 ≤ k) {Δ : Type*} {s : ℕ → Δ}
    (hs : TauCeti.IsAutomatic k s) (i : Fin m) (d : Δ) :
    IsAutomaticRel k (fun x : Fin m → ℕ ↦ s (x i) = d) :=
  IsAutomaticRel.of_automatic_eval hk hs fun v ↦ v i = d

/-- Coordinate sequence equality `s (x i) = s (x j)` is `k`-automatic when `s` is `k`-automatic
(`2 ≤ k`). -/
theorem isAutomaticRel_coord_seq_eq [NeZero k] (hk : 2 ≤ k) {Δ : Type*} {s : ℕ → Δ}
    (hs : TauCeti.IsAutomatic k s) (i j : Fin m) :
    IsAutomaticRel k (fun x : Fin m → ℕ ↦ s (x i) = s (x j)) :=
  IsAutomaticRel.of_automatic_eval hk hs fun v ↦ v i = v j

/-- Any binary relation `P (s (x i)) (s (x j))` on sequence values is `k`-automatic when `s` is
`k`-automatic (`2 ≤ k`). -/
theorem isAutomaticRel_coord_seq_rel [NeZero k] (hk : 2 ≤ k) {Δ : Type*} {s : ℕ → Δ}
    (hs : TauCeti.IsAutomatic k s) (P : Δ → Δ → Prop) (i j : Fin m) :
    IsAutomaticRel k (fun x : Fin m → ℕ ↦ P (s (x i)) (s (x j))) :=
  IsAutomaticRel.of_automatic_eval hk hs fun v ↦ P (v i) (v j)

end CoordCombinators

/-- **Büchi–Bruyère theorem (soundness direction)**: for `2 ≤ k` and a `k`-automatic sequence
`s : ℕ → Δ`, every first-order formula `φ` in `FO(ℕ, +, 0, 1, s)` defines a `k`-automatic relation
`φ.eval s`. -/
theorem BuchiFormula.isAutomaticRel_eval {k : ℕ} [NeZero k] (hk : 2 ≤ k) {Δ : Type u}
    {s : ℕ → Δ} (hs : TauCeti.IsAutomatic k s) :
    ∀ {m : ℕ} (φ : BuchiFormula Δ m), IsAutomaticRel k (φ.eval s)
  | _, .eq i j => isAutomaticRel_coord_eq hk i j
  | _, .add i j l => isAutomaticRel_coord_add hk i j l
  | _, .eqConst i c => isAutomaticRel_coord_eq_const hk i c
  | _, .seqEq i d => isAutomaticRel_coord_seq_eq_const hk hs i d
  | _, .seqRel i j P => isAutomaticRel_coord_seq_rel hk hs P i j
  | _, .not φ => (φ.isAutomaticRel_eval hk hs).not
  | _, .and φ ψ => (φ.isAutomaticRel_eval hk hs).and (ψ.isAutomaticRel_eval hk hs)
  | _, .ex φ => (φ.isAutomaticRel_eval hk hs).exists

end BuchiLogic

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Evenness `∃ y, y + y = x 0` is `k`-automatic in every base `k ≥ 2`, witnessed directly by a
Büchi formula. -/
theorem isAutomaticRel_even {k : ℕ} (hk : 2 ≤ k) :
    IsAutomaticRel k (fun x : Fin 1 → ℕ ↦ ∃ y : ℕ, y + y = x 0) := by
  have : NeZero k := ⟨by omega⟩
  let φ : BuchiFormula Unit 1 := .ex (.add 0 0 1)
  refine (φ.isAutomaticRel_eval hk (TauCeti.isAutomatic_const (k := k) ())).congr fun x ↦ ?_
  simp [φ]

private lemma isAutomatic_pow_two :
    TauCeti.IsAutomatic 2 fun n : ℕ ↦ by classical exact decide (∃ m : ℕ, n = 2 ^ m) := by
  classical
  let powTwo : ℕ → Bool := fun n ↦ decide (∃ m : ℕ, n = 2 ^ m)
  let isZero : ℕ → Bool := fun n ↦ decide (n = 0)
  have h2mul : ∀ n : ℕ, powTwo (2 * n) = powTwo n := by
    intro n
    apply Bool.eq_iff_iff.mpr
    simp only [powTwo, decide_eq_true_eq]
    constructor
    · rintro ⟨m, hm⟩
      rcases m with _ | m
      · omega
      · rw [pow_succ'] at hm
        exact ⟨m, by omega⟩
    · rintro ⟨m, rfl⟩
      exact ⟨m + 1, by rw [pow_succ']⟩
  have h2mul1 : ∀ n : ℕ, powTwo (2 * n + 1) = isZero n := by
    intro n
    apply Bool.eq_iff_iff.mpr
    simp only [powTwo, isZero, decide_eq_true_eq]
    constructor
    · rintro ⟨m, hm⟩
      rcases m with _ | m
      · omega
      · rw [pow_succ'] at hm
        omega
    · rintro rfl
      exact ⟨0, rfl⟩
  have hsub : TauCeti.kernel 2 powTwo ⊆ {powTwo, isZero, fun _ ↦ false} := by
    refine TauCeti.kernel_subset_of_mem_of_forall (Set.mem_insert _ _) ?_
    rintro b (rfl | rfl | rfl) d hd <;>
      (obtain rfl | rfl : d = 0 ∨ d = 1 := by omega)
    · simp [h2mul]
    · simp [h2mul1]
    · have : (fun n : ℕ ↦ isZero (2 * n)) = isZero := funext fun n ↦ by simp [isZero]
      simp [this]
    · have : (fun n : ℕ ↦ isZero (2 * n + 1)) = fun _ ↦ false :=
        funext fun n ↦ by simp [isZero]
      simp [this]
    · simp
    · simp
  refine TauCeti.isAutomatic_of_finite_kernel le_rfl ?_
  exact (((Set.finite_singleton _).insert _).insert _).subset hsub

/-- Being a power of `2` is a `2`-automatic unary relation. -/
theorem isAutomaticRel_pow_two_two :
    IsAutomaticRel 2 (fun x : Fin 1 → ℕ ↦ ∃ m : ℕ, x 0 = 2 ^ m) := by
  classical
  exact (isAutomaticRel_one_iff_isAutomatic_decide le_rfl _).mpr isAutomatic_pow_two

/-- Being a power of `2` is not `3`-automatic (by Cobham's theorem). -/
theorem not_isAutomaticRel_pow_two_three :
    ¬ IsAutomaticRel 3 (fun x : Fin 1 → ℕ ↦ ∃ m : ℕ, x 0 = 2 ^ m) := by
  classical
  rw [isAutomaticRel_one_iff_isAutomatic_decide (by decide) (fun n : ℕ ↦ ∃ m : ℕ, n = 2 ^ m)]
  intro h3
  have hind : ∀ m n : ℕ, 0 < m → 0 < n → (2 : ℕ) ^ m ≠ 3 ^ n := fun m n _ hn h ↦ by
    have := Nat.Coprime.pow m n (by decide : Nat.Coprime 2 3)
    rw [h, Nat.coprime_self] at this
    exact (Nat.one_lt_pow hn.ne' (by decide)).ne' this
  obtain ⟨N, p, hp, hper⟩ := isAutomatic_pow_two.exists_periodic_tail le_rfl (by decide) hind h3
  let m : ℕ := N + p + 1
  have hN : N ≤ 2 ^ m := (Nat.le_add_right N (p + 1)).trans Nat.lt_two_pow_self.le
  have hp2 : p < 2 ^ m := (by omega : p < N + p + 1).trans Nat.lt_two_pow_self
  have hmem := hper (2 ^ m) hN
  have htrue : decide (∃ r : ℕ, 2 ^ m = 2 ^ r) = true := decide_eq_true ⟨m, rfl⟩
  rw [htrue, decide_eq_true_eq] at hmem
  obtain ⟨r, hr⟩ := hmem
  have hlt : 2 ^ m < 2 ^ r := by omega
  have hmr : m < r := (Nat.pow_lt_pow_iff_right one_lt_two).mp hlt
  have h2m1 : 2 ^ (m + 1) ≤ 2 ^ r := Nat.pow_le_pow_right two_pos hmr
  rw [pow_succ', ← hr] at h2m1
  omega

private lemma squares_interval_card (u M : ℕ) :
    let a := if u * M ^ 2 = 0 then 0 else Nat.sqrt (u * M ^ 2 - 1) + 1
    let b := Nat.sqrt ((u + 2) * M ^ 2)
    ∀ t : ℕ, t ∈ Finset.Icc a b ↔ u * M ^ 2 ≤ t * t ∧ t * t ≤ (u + 2) * M ^ 2 := by
  classical
  intro a b t
  rw [Finset.mem_Icc, Nat.le_sqrt]
  refine and_congr_left' ?_
  by_cases hu : u * M ^ 2 = 0
  · have ha : a = 0 := by simp [a, hu]
    simp [ha, hu]
  · have ha : a = Nat.sqrt (u * M ^ 2 - 1) + 1 := by simp [a, hu]
    rw [ha]
    constructor
    · intro hle
      by_contra hlt
      have : t * t ≤ u * M ^ 2 - 1 := by omega
      exact (not_le.mpr (Nat.lt_of_succ_le hle)) (Nat.le_sqrt.mpr this)
    · intro hsq
      by_contra hlt
      have : t ≤ Nat.sqrt (u * M ^ 2 - 1) := by omega
      have : t * t ≤ u * M ^ 2 - 1 := Nat.le_sqrt.mp this
      omega

private lemma squares_interval_contradiction {x y M ax bx ay by_ L : ℕ}
    (hxy : x + 3 ≤ y) (hM : 20 * (x + 3) ^ 2 ≤ M)
    (hax : ax = if x * M ^ 2 = 0 then 0 else Nat.sqrt (x * M ^ 2 - 1) + 1)
    (hbx : bx = Nat.sqrt ((x + 2) * M ^ 2))
    (hay : ay = Nat.sqrt (y * M ^ 2 - 1) + 1)
    (hby : by_ = Nat.sqrt ((y + 2) * M ^ 2))
    (habx : ax ≤ bx) (haby : ay ≤ by_) (hLx : bx - ax = L) (hLy : by_ - ay = L) :
    False := by
  have hMpos : 0 < M := Nat.lt_of_lt_of_le (by positivity) hM
  have hM2pos : 0 < M ^ 2 := by positivity
  have hlow : M ^ 2 < (L + 2) ^ 2 * (x + 2) := by
    have hbx_lt : (x + 2) * M ^ 2 < (bx + 1) * (bx + 1) := by
      simpa [hbx] using Nat.lt_succ_sqrt ((x + 2) * M ^ 2)
    have hbx_sq : bx * bx ≤ (x + 2) * M ^ 2 := by
      simpa [hbx] using Nat.sqrt_le ((x + 2) * M ^ 2)
    by_cases hx0 : x * M ^ 2 = 0
    · have hax0 : ax = 0 := by simp [hax, hx0]
      have hx_zero : x = 0 := (Nat.mul_eq_zero.mp hx0).resolve_right hM2pos.ne'
      have hL_eq : L = bx := by omega
      rw [hx_zero, zero_add] at hbx_lt ⊢
      have h1 : (bx + 1) * (bx + 1) ≤ (L + 2) ^ 2 := by
        rw [hL_eq]
        ring_nf
        omega
      omega
    · have hax_sub : (ax - 1) * (ax - 1) < x * M ^ 2 := by
        have : ax - 1 = Nat.sqrt (x * M ^ 2 - 1) := by simp [hax, hx0]
        rw [this]
        exact (Nat.sqrt_le _).trans_lt (Nat.sub_lt (Nat.pos_of_ne_zero hx0) one_pos)
      have ha1 : 1 ≤ ax := by simp [hax, hx0]
      have hbx_dec : bx + 1 = (ax - 1) + (L + 2) := by omega
      have hsum_le : 2 * (ax - 1) + (L + 2) ≤ 2 * bx := by omega
      have hmul_lt : 2 * M ^ 2 < (L + 2) * (2 * bx) := by
        have hstep1 : x * M ^ 2 + 2 * M ^ 2 < (ax - 1) * (ax - 1) + (L + 2) * (2 * bx) := by
          calc x * M ^ 2 + 2 * M ^ 2
              = (x + 2) * M ^ 2 := by ring
            _ < (bx + 1) * (bx + 1) := hbx_lt
            _ = (ax - 1) * (ax - 1) + (L + 2) * (2 * (ax - 1) + (L + 2)) := by
              rw [hbx_dec]; ring
            _ ≤ (ax - 1) * (ax - 1) + (L + 2) * (2 * bx) :=
              Nat.add_le_add_left (Nat.mul_le_mul_left _ hsum_le) _
        linarith
      have hlt_prod : M ^ 2 < (L + 2) * bx := by linarith
      have hsq_lt : M ^ 2 * M ^ 2 < ((L + 2) * bx) * ((L + 2) * bx) :=
        Nat.mul_lt_mul_of_lt_of_lt hlt_prod hlt_prod
      have hsq_le : ((L + 2) * bx) * ((L + 2) * bx) ≤ (L + 2) ^ 2 * (x + 2) * M ^ 2 := by
        calc ((L + 2) * bx) * ((L + 2) * bx)
            = (L + 2) ^ 2 * (bx * bx) := by ring
          _ ≤ (L + 2) ^ 2 * ((x + 2) * M ^ 2) := Nat.mul_le_mul_left _ hbx_sq
          _ = (L + 2) ^ 2 * (x + 2) * M ^ 2 := by ring
      exact Nat.lt_of_mul_lt_mul_right (hsq_lt.trans_le hsq_le)
  have hup : L ^ 2 * y ≤ M ^ 2 := by
    have hy0 : 0 < y * M ^ 2 := by
      have : 0 < y := by omega
      positivity
    have hay_sq : y * M ^ 2 ≤ ay * ay := by
      have : y * M ^ 2 - 1 < ay * ay := by
        simpa [hay] using Nat.lt_succ_sqrt (y * M ^ 2 - 1)
      omega
    have hby_sq : by_ * by_ ≤ (y + 2) * M ^ 2 := by
      simpa [hby] using Nat.sqrt_le ((y + 2) * M ^ 2)
    have hby_dec : by_ = ay + L := by omega
    have hle_mul : L * ay ≤ M ^ 2 := by
      have h1 : y * M ^ 2 + L * (2 * ay) ≤ y * M ^ 2 + 2 * M ^ 2 := by
        calc y * M ^ 2 + L * (2 * ay)
            ≤ ay * ay + L * (2 * ay + L) :=
              Nat.add_le_add hay_sq (Nat.mul_le_mul_left L (Nat.le_add_right _ _))
          _ = by_ * by_ := by rw [hby_dec]; ring
          _ ≤ (y + 2) * M ^ 2 := hby_sq
          _ = y * M ^ 2 + 2 * M ^ 2 := by ring
      linarith
    have hsq_le : L ^ 2 * y * M ^ 2 ≤ M ^ 2 * M ^ 2 := by
      calc L ^ 2 * y * M ^ 2
          = L ^ 2 * (y * M ^ 2) := by ring
        _ ≤ L ^ 2 * (ay * ay) := Nat.mul_le_mul_left _ hay_sq
        _ = (L * ay) * (L * ay) := by ring
        _ ≤ M ^ 2 * M ^ 2 := Nat.mul_le_mul hle_mul hle_mul
    exact Nat.le_of_mul_le_mul_right hsq_le hM2pos
  have hL_lt : L ^ 2 * (x + 3) < (L + 2) ^ 2 * (x + 2) :=
    (Nat.mul_le_mul_left _ hxy).trans_lt (hup.trans_lt hlow)
  have hL_bd : L ≤ 5 * (x + 2) := by
    by_contra hgt
    have hge : 5 * (x + 2) + 1 ≤ L := by omega
    have h5 : (L + 2) ^ 2 * (x + 2) ≤ L ^ 2 * (x + 3) := by
      have hexp1 : (L + 2) ^ 2 * (x + 2) = L ^ 2 * (x + 2) + 4 * (L + 1) * (x + 2) := by ring
      have hexp2 : L ^ 2 * (x + 3) = L ^ 2 * (x + 2) + L * L := by ring
      rw [hexp1, hexp2]
      refine Nat.add_le_add_left ?_ _
      have hL5 : 5 ≤ L := by omega
      have h1 : 4 * (L + 1) * (x + 2) ≤ 5 * (x + 2) * L := by
        calc 4 * (L + 1) * (x + 2)
            = (4 * L + 4) * (x + 2) := by ring
          _ ≤ (5 * L) * (x + 2) := Nat.mul_le_mul_right _ (by omega)
          _ = 5 * (x + 2) * L := by ring
      exact h1.trans (Nat.mul_le_mul_right L (by omega : 5 * (x + 2) ≤ L))
    omega
  have hM_sq : M ^ 2 < (6 * (x + 3)) ^ 3 := by
    have h1 : L + 2 ≤ 6 * (x + 3) := by omega
    have h2 : (L + 2) ^ 2 * (x + 2) ≤ (6 * (x + 3)) ^ 2 * (x + 3) := by gcongr; omega
    have h3 : (6 * (x + 3)) ^ 2 * (x + 3) ≤ (6 * (x + 3)) ^ 3 := by
      calc (6 * (x + 3)) ^ 2 * (x + 3)
          = 36 * (x + 3) ^ 3 := by ring
        _ ≤ 216 * (x + 3) ^ 3 := Nat.mul_le_mul_right _ (by decide)
        _ = (6 * (x + 3)) ^ 3 := by ring
    exact hlow.trans_le (h2.trans h3)
  have hM_big : (6 * (x + 3)) ^ 3 ≤ M ^ 2 := by
    have h1 : (20 * (x + 3) ^ 2) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hM 2
    have h2 : (6 * (x + 3)) ^ 3 ≤ (20 * (x + 3) ^ 2) ^ 2 := by
      have h3 : 1 ≤ x + 3 := by omega
      calc (6 * (x + 3)) ^ 3
          = 216 * (x + 3) ^ 3 := by ring
        _ ≤ 400 * (x + 3) ^ 3 := Nat.mul_le_mul_right _ (by decide)
        _ = 400 * (x + 3) ^ 3 * 1 := by ring
        _ ≤ 400 * (x + 3) ^ 3 * (x + 3) := Nat.mul_le_mul_left _ h3
        _ = (20 * (x + 3) ^ 2) ^ 2 := by ring
    exact h2.trans h1
  omega

/-- The indicator of perfect squares is not `k`-automatic in any base `k ≥ 2`. -/
theorem not_isAutomatic_squares {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    [DecidablePred fun n : ℕ ↦ ∃ t : ℕ, t * t = n] :
    ¬ TauCeti.IsAutomatic k fun n : ℕ ↦ decide (∃ t : ℕ, t * t = n) := by
  classical
  intro ha
  obtain ⟨q, C, hC⟩ := ha.exists_fin_apply_mul_pow_add_eq_of_eq hk
  obtain ⟨i, j, hij, hCij⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun r : Fin (q + 1) ↦ C (3 * r.val)) (by simp)
  wlog hlt : i.val < j.val generalizing i j
  · exact this j i hij.symm hCij.symm (by have := Fin.val_ne_of_ne hij; omega)
  let x : ℕ := 3 * i.val
  let y : ℕ := 3 * j.val
  have hxy : x + 3 ≤ y := by omega
  let e : ℕ := 20 * (x + 3) ^ 2
  have hepos : 0 < e := by positivity
  let M : ℕ := k ^ e
  have hM : 20 * (x + 3) ^ 2 ≤ M :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hk e)
  have heq_a : ∀ z ≤ 2 * M ^ 2,
      (∃ t : ℕ, x * M ^ 2 + z = t * t) ↔ (∃ t : ℕ, y * M ^ 2 + z = t * t) := by
    intro z hz
    have hpow : k ^ (2 * e) = M ^ 2 := by rw [mul_comm 2 e, pow_mul]
    have hc := hC x y hCij (2 * e) (by omega) z (by simpa [hpow] using hz)
    rw [hpow] at hc
    simpa only [decide_eq_decide, eq_comm] using hc
  let a : ℕ → ℕ := fun u ↦ if u * M ^ 2 = 0 then 0 else Nat.sqrt (u * M ^ 2 - 1) + 1
  let b : ℕ → ℕ := fun u ↦ Nat.sqrt ((u + 2) * M ^ 2)
  have hcard : (Finset.Icc (a x) (b x)).card = (Finset.Icc (a y) (b y)).card := by
    let S : ℕ → Finset ℕ := fun u ↦
      (Finset.Icc 0 (2 * M ^ 2)).filter fun z ↦ ∃ t : ℕ, u * M ^ 2 + z = t * t
    have hbij : ∀ u : ℕ, (Finset.Icc (a u) (b u)).card = (S u).card := fun u ↦ by
      refine Finset.card_nbij (fun t ↦ t * t - u * M ^ 2) ?_ ?_ ?_
      · intro t ht
        obtain ⟨h1, h2⟩ := (squares_interval_card u M t).mp ht
        refine Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.sub_le_iff_le_add.mpr (by linarith)⟩,
            ⟨t, Nat.add_sub_of_le h1⟩⟩
      · intro t₁ ht₁ t₂ ht₂ heq
        obtain ⟨h1, -⟩ := (squares_interval_card u M t₁).mp ht₁
        obtain ⟨h2, -⟩ := (squares_interval_card u M t₂).mp ht₂
        have hsq : t₁ * t₁ = t₂ * t₂ := by
          dsimp only at heq
          calc t₁ * t₁ = u * M ^ 2 + (t₁ * t₁ - u * M ^ 2) := (Nat.add_sub_of_le h1).symm
            _ = u * M ^ 2 + (t₂ * t₂ - u * M ^ 2) := congrArg (u * M ^ 2 + ·) heq
            _ = t₂ * t₂ := Nat.add_sub_of_le h2
        rcases le_total t₁ t₂ with hle | hle <;> nlinarith
      · intro z hz
        obtain ⟨hzI, ⟨t, ht⟩⟩ := Finset.mem_filter.mp hz
        obtain ⟨-, hz2⟩ := Finset.mem_Icc.mp hzI
        refine ⟨t, (squares_interval_card u M t).mpr ⟨Nat.le.intro ht, by linarith⟩, ?_⟩
        dsimp only
        rw [← ht, Nat.add_sub_cancel_left]
    have hS : S x = S y := by
      ext z
      simp only [S, Finset.mem_filter, Finset.mem_Icc]
      exact and_congr_right fun hz ↦ heq_a z hz.2
    rw [hbij x, hbij y, hS]
  have habx : a x ≤ b x := by
    have h1 : (x + 2) * M ^ 2 < (b x + 1) * (b x + 1) := Nat.lt_succ_sqrt _
    have hbx_sq : b x * b x ≤ (x + 2) * M ^ 2 := Nat.sqrt_le _
    have hbx_le : b x ≤ (x + 2) * M := by
      by_contra hgt
      have hgt' : (x + 2) * M + 1 ≤ b x := by omega
      have hmul : ((x + 2) * M) * ((x + 2) * M) < b x * b x :=
        Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
      have hx_le : (x + 2) * M ^ 2 ≤ ((x + 2) * M) * ((x + 2) * M) := by
        calc (x + 2) * M ^ 2 = 1 * ((x + 2) * M ^ 2) := by ring
          _ ≤ (x + 2) * ((x + 2) * M ^ 2) := Nat.mul_le_mul_right _ (by omega)
          _ = ((x + 2) * M) * ((x + 2) * M) := by ring
      omega
    by_contra hlt_ab
    have hax_ne : x * M ^ 2 ≠ 0 := by
      intro h0
      have ha0 : a x = 0 := by dsimp only [a]; exact ite_eq_left_iff.mpr fun hne ↦ absurd h0 hne
      exact hlt_ab (ha0 ▸ Nat.zero_le _)
    have hMpos : 0 < M := Nat.lt_of_lt_of_le (by positivity) hM
    have ha_sub : (a x - 1) * (a x - 1) ≤ x * M ^ 2 - 1 := by
      simp only [a, hax_ne, ↓reduceIte, Nat.add_sub_cancel]
      exact Nat.sqrt_le _
    have hle_b : b x ≤ a x - 1 := by omega
    have hb_sq : b x * b x ≤ x * M ^ 2 - 1 := (Nat.mul_le_mul hle_b hle_b).trans ha_sub
    have h2 : 2 * (x + 2) < M := by
      calc 2 * (x + 2) < 20 * (x + 3) ^ 2 := by nlinarith
        _ ≤ M := hM
    have h2M : 2 * (x + 2) * M + 1 < 2 * M ^ 2 := by nlinarith
    have hbx_big : (x + 2) * M ^ 2 < b x * b x + 2 * (x + 2) * M + 1 := by nlinarith
    have hxm2 : (x + 2) * M ^ 2 = x * M ^ 2 + 2 * M ^ 2 := by ring
    omega
  have haby : a y ≤ b y := by
    simp only [Nat.card_Icc] at hcard
    omega
  have hLy : b y - a y = b x - a x := by
    simp only [Nat.card_Icc] at hcard
    omega
  have hay : a y = Nat.sqrt (y * M ^ 2 - 1) + 1 := by
    have hMpos : 0 < M := Nat.lt_of_lt_of_le (by positivity) hM
    have hypos : 0 < y := by omega
    have hy_ne : y * M ^ 2 ≠ 0 := Nat.mul_ne_zero hypos.ne' (pow_ne_zero 2 hMpos.ne')
    dsimp only [a]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hy_ne
  exact squares_interval_contradiction hxy hM rfl rfl hay rfl habx haby rfl hLy

/-- The set of perfect squares is not `k`-automatic in any base `k ≥ 2`. -/
theorem not_isAutomaticRel_squares {k : ℕ} (hk : 2 ≤ k) :
    ¬ IsAutomaticRel k (fun x : Fin 1 → ℕ ↦ ∃ t : ℕ, t * t = x 0) := by
  classical
  have : NeZero k := ⟨by omega⟩
  intro h
  exact not_isAutomatic_squares hk ((isAutomaticRel_one_iff_isAutomatic_decide hk _).mp h)

/-- Multiplication `x 0 * x 1 = x 2` is not `k`-automatic in any base `k ≥ 2`. -/
theorem not_isAutomaticRel_mul {k : ℕ} (hk : 2 ≤ k) :
    ¬ IsAutomaticRel k (fun x : Fin 3 → ℕ ↦ x 0 * x 1 = x 2) := fun h ↦
  not_isAutomaticRel_squares hk (h.comp_reindex ![0, 0, 1]).exists

end Witnesses

end PaperLib.Computability.AutomaticSequence
