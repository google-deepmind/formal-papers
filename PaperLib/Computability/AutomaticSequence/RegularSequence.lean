module

public import PaperLib.Combinatorics.Additive.AdditiveComplement
public import Mathlib.Data.Matrix.Basic
public import TauCeti.Computability.AutomaticSequence.ReadingDirection

import PaperLib.Computability.AutomaticSequence.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Noetherian.Basic
import TauCeti.Data.Nat.Digits

/-!
# Linear Representations and `b`-Regular Sequences

This module develops linear representations and `b`-regular sequences over semirings, commutative
rings, and fields, reading base-`b` digit words most significant digit first on top of
`TauCeti.Computability.AutomaticSequence` and `PaperLib.Computability.AutomaticSequence.Basic`:

1. **Linear representations (`TauCeti.LinearRep`) and evaluation**: a rank-`m` representation
   `L : LinearRep b m R` consists of `L.init : Fin m → R`,
   `L.step : Fin b → Matrix (Fin m) (Fin m) R`, and `L.out : Fin m → R`, with MSD-first evaluation
   `L.evalState` and `L.eval`, the matrix product formula
   `L.eval z = (L.init ᵥ* (z.map L.step).prod) ⬝ᵥ L.out`, the canonical-digits length bound
   `length_digits_map_reverse_le`, `L.Computes x`, and `IsRegularSeq b x`.
2. **DFAO embedding (`TauCeti.LinearRep.ofDFAO`) and `IsAutomatic.isRegularSeq`**: every finite
   `DFAO (Fin b) Q Δ` with `f : Δ → R` embeds into a rank-`Fintype.card Q` representation, and
   every `b`-automatic sequence (`2 ≤ b`) is `b`-regular.
3. **Algebraic closure constructors**: `const`, `add`, `neg`, `sub`, `smul`, `map`, and `natCast`
   (`n ↦ (n : R)` of rank `2`).
4. **Right-padded unit shift (`TauCeti.LinearRep.shiftRightOne`)**: for `2 ≤ b`, a rank-`2 * m`
   borrow transducer computing `n ↦ if n = 0 then 0 else x (n - 1)`, and backward differences
   `n ↦ x n - if n = 0 then 0 else x (n - 1)`.
5. **Cauchy convolution closure (`TauCeti.LinearRep.cauchyConv`, `TauCeti.iterCauchyConv`)**: for
   `2 ≤ b` over `[CommSemiring R]`, a rank-`m₁ * m₂ * 2` carry transducer (`c ∈ Fin 2`) computing
   `TauCeti.cauchyConv x y`, and closure for `k`-fold convolutions `TauCeti.iterCauchyConv x k`.
6. **Semigroup-trick finite-range automaticity**: `LinearRep.isAutomatic_of_finite_evalState`,
   `IsRegularSeq.isAutomatic_of_finite_range_field`, and `IsRegularSeq.isAutomatic_of_finite_range`
   over integral domains via `FractionRing R`.
7. **Separating witnesses**: `isRegularSeq_two_natCast_int`, `not_isAutomatic_two_natCast_int`,
   `isRegularSeq_two_parity_int`, and `isRegularSeq_two_cauchyConv_const_one_int`.

## Main declarations

- `TauCeti.LinearRep`, `TauCeti.LinearRep.evalState`, `TauCeti.LinearRep.eval`,
  `TauCeti.LinearRep.eval_eq_init_vecMul_prod_dotProduct`, `TauCeti.length_digits_map_reverse_le`,
  `TauCeti.LinearRep.Computes`, `TauCeti.IsRegularSeq`
- `TauCeti.LinearRep.ofDFAO`, `TauCeti.IsAutomatic.isRegularSeq`
- `TauCeti.LinearRep.const`, `TauCeti.isRegularSeq_const`, `TauCeti.LinearRep.add`,
  `TauCeti.IsRegularSeq.add`, `TauCeti.LinearRep.neg`, `TauCeti.IsRegularSeq.neg`,
  `TauCeti.LinearRep.sub`, `TauCeti.IsRegularSeq.sub`, `TauCeti.LinearRep.smul`,
  `TauCeti.IsRegularSeq.smul`, `TauCeti.LinearRep.map`, `TauCeti.IsRegularSeq.map`,
  `TauCeti.LinearRep.natCast`, `TauCeti.isRegularSeq_natCast`
- `TauCeti.LinearRep.shiftRightOne`, `TauCeti.IsRegularSeq.shiftRightOne`,
  `TauCeti.IsRegularSeq.sub_shiftRightOne`
- `TauCeti.LinearRep.cauchyConv`, `TauCeti.IsRegularSeq.cauchyConv`, `TauCeti.iterCauchyConv`,
  `TauCeti.IsRegularSeq.iterCauchyConv`
- `TauCeti.LinearRep.isAutomatic_of_finite_evalState`,
  `TauCeti.IsRegularSeq.isAutomatic_of_finite_range_field`,
  `TauCeti.IsRegularSeq.isAutomatic_of_finite_range`
- `TauCeti.isRegularSeq_two_natCast_int`, `TauCeti.not_isAutomatic_two_natCast_int`,
  `TauCeti.isRegularSeq_two_parity_int`, `TauCeti.isRegularSeq_two_cauchyConv_const_one_int`

## References

* Jason P. Bell, Jeffrey Shallit, *Counterexamples to a Conjecture of Dombi in Additive Number
  Theory*, arXiv:2212.12473 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Matrix

namespace TauCeti

/-! ### 1. Linear representations and regular sequences -/

/-- A rank-`m` linear representation over `R` in base `b`, reading digits most significant digit
first: an initial row vector `init`, a transition matrix `step d` for each digit `d : Fin b`, and
an output column vector `out`. -/
@[ext]
structure LinearRep (b m : ℕ) (R : Type*) where
  /-- The initial row vector. -/
  init : Fin m → R
  /-- The transition matrix for each base-`b` digit. -/
  step : Fin b → Matrix (Fin m) (Fin m) R
  /-- The output column vector. -/
  out : Fin m → R

namespace LinearRep

section Eval

variable {b m : ℕ} {R : Type*}

section NonUnitalNonAssocSemiring

variable [NonUnitalNonAssocSemiring R]

/-- The row state vector reached by `L` after reading `z : List (Fin b)` (MSD-first). -/
def evalState (L : LinearRep b m R) (z : List (Fin b)) : Fin m → R :=
  z.foldl (fun v d ↦ v ᵥ* L.step d) L.init

/-- Definitional unfolding of `LinearRep.evalState`. -/
theorem evalState_def (L : LinearRep b m R) (z : List (Fin b)) :
    L.evalState z = z.foldl (fun v d ↦ v ᵥ* L.step d) L.init := (rfl)

/-- Evaluating the state vector on `[]` returns `L.init`. -/
@[simp, grind =]
theorem evalState_nil (L : LinearRep b m R) : L.evalState [] = L.init := (rfl)

/-- Evaluating the state vector on `d :: z` folds from `L.init ᵥ* L.step d`. -/
@[simp, grind =]
theorem evalState_cons (L : LinearRep b m R) (d : Fin b) (z : List (Fin b)) :
    L.evalState (d :: z) = z.foldl (fun v a ↦ v ᵥ* L.step a) (L.init ᵥ* L.step d) := (rfl)

/-- Appending a digit `d` multiplies the current state vector on the right by `L.step d`. -/
@[simp, grind =]
theorem evalState_append_singleton (L : LinearRep b m R) (z : List (Fin b)) (d : Fin b) :
    L.evalState (z ++ [d]) = L.evalState z ᵥ* L.step d := by simp [evalState_def]

/-- The scalar output of `L` on a digit word `z : List (Fin b)` read MSD-first. -/
def eval (L : LinearRep b m R) (z : List (Fin b)) : R := L.evalState z ⬝ᵥ L.out

/-- Definitional unfolding of `LinearRep.eval`. -/
theorem eval_def (L : LinearRep b m R) (z : List (Fin b)) :
    L.eval z = L.evalState z ⬝ᵥ L.out := (rfl)

/-- Evaluating `L` on `[]` yields `L.init ⬝ᵥ L.out`. -/
@[simp, grind =]
theorem eval_nil (L : LinearRep b m R) : L.eval [] = L.init ⬝ᵥ L.out := (rfl)

/-- `L.Computes x` asserts that `L` evaluates every word `z : List (Fin b)` (MSD-first,
including words with leading zeros and `[]`) to `x (Nat.ofDigits b (z.map Fin.val).reverse)`. -/
def Computes (L : LinearRep b m R) (x : ℕ → R) : Prop :=
  ∀ z : List (Fin b), L.eval z = x (Nat.ofDigits b (z.map Fin.val).reverse)

/-- Definitional unfolding of `LinearRep.Computes`. -/
theorem computes_def (L : LinearRep b m R) (x : ℕ → R) :
    L.Computes x = ∀ z : List (Fin b), L.eval z = x (Nat.ofDigits b (z.map Fin.val).reverse) :=
  (rfl)

/-- Equivalence unfolding of `LinearRep.Computes`. -/
@[simp, grind =]
theorem computes_iff {L : LinearRep b m R} {x : ℕ → R} :
    L.Computes x ↔ ∀ z : List (Fin b), L.eval z = x (Nat.ofDigits b (z.map Fin.val).reverse) :=
  Iff.rfl

/-- Applying `L.Computes x` to a word `z : List (Fin b)`. -/
theorem Computes.eval_eq {L : LinearRep b m R} {x : ℕ → R} (hL : L.Computes x)
    (z : List (Fin b)) : L.eval z = x (Nat.ofDigits b (z.map Fin.val).reverse) := hL z

/-- If `2 ≤ b` and `L.Computes x`, evaluating `L` on reversed canonical digits recovers `x n`. -/
theorem Computes.eval_digits_reverse [NeZero b] {L : LinearRep b m R} {x : ℕ → R}
    (hb : 2 ≤ b) (hL : L.Computes x) (n : ℕ) :
    L.eval (((Nat.digits b n).map (Fin.ofNat b)).reverse) = x n := by
  rw [hL]
  simp only [List.map_reverse, List.reverse_reverse, Nat.map_val_map_ofNat_digits hb n,
    Nat.ofDigits_digits]

end NonUnitalNonAssocSemiring

section Semiring

variable [Semiring R]

private lemma foldl_step_eq_vecMul_prod (L : LinearRep b m R) (v : Fin m → R) (z : List (Fin b)) :
    z.foldl (fun u d ↦ u ᵥ* L.step d) v = v ᵥ* (z.map L.step).prod := by
  induction z generalizing v with
  | nil => simp [Matrix.vecMul_one]
  | cons d z ih => simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih, vecMul_vecMul]

/-- State evaluation expressed via the ordered matrix product `(z.map L.step).prod`. -/
theorem evalState_eq_init_vecMul_prod (L : LinearRep b m R) (z : List (Fin b)) :
    L.evalState z = L.init ᵥ* (z.map L.step).prod := foldl_step_eq_vecMul_prod L L.init z

/-- Concatenating words multiplies the state vector on the right by the suffix matrix product. -/
theorem evalState_append (L : LinearRep b m R) (z₁ z₂ : List (Fin b)) :
    L.evalState (z₁ ++ z₂) = L.evalState z₁ ᵥ* (z₂.map L.step).prod := by
  rw [evalState_def, List.foldl_append, ← evalState_def, foldl_step_eq_vecMul_prod]

/-- Matrix-product formula `L.eval z = (L.init ᵥ* (z.map L.step).prod) ⬝ᵥ L.out`. -/
theorem eval_eq_init_vecMul_prod_dotProduct (L : LinearRep b m R) (z : List (Fin b)) :
    L.eval z = (L.init ᵥ* (z.map L.step).prod) ⬝ᵥ L.out := by
  rw [eval_def, evalState_eq_init_vecMul_prod]

/-- Evaluation of `z₁ ++ z₂` pairs `L.evalState z₁` with `(z₂.map L.step).prod *ᵥ L.out`. -/
theorem eval_append (L : LinearRep b m R) (z₁ z₂ : List (Fin b)) :
    L.eval (z₁ ++ z₂) = L.evalState z₁ ⬝ᵥ ((z₂.map L.step).prod *ᵥ L.out) := by
  rw [eval_def, evalState_append, Matrix.dotProduct_mulVec]

end Semiring

end Eval

end LinearRep

/-- For `2 ≤ b`, the reversed canonical base-`b` digit list of `n` has length at most
`Nat.log b n + 1`. -/
theorem length_digits_map_reverse_le {b : ℕ} [NeZero b] (hb : 2 ≤ b) (n : ℕ) :
    ((Nat.digits b n).map (Fin.ofNat b)).reverse.length ≤ Nat.log b n + 1 := by
  simp only [List.length_reverse, List.length_map]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [Nat.length_digits b n hb hn]

/-- A sequence `x : ℕ → R` over a semiring `R` is **`b`-regular** if there exists a linear
representation `L : LinearRep b m R` evaluating every base-`b` digit word `z` (MSD-first,
including leading zeros and `[]`) to `x (Nat.ofDigits b (z.map Fin.val).reverse)`. -/
def IsRegularSeq (b : ℕ) {R : Type*} [Semiring R] (x : ℕ → R) : Prop :=
  ∃ (m : ℕ) (L : LinearRep b m R),
    ∀ z : List (Fin b), L.eval z = x (Nat.ofDigits b (z.map Fin.val).reverse)

/-- Definitional unfolding of `IsRegularSeq`. -/
theorem isRegularSeq_def (b : ℕ) {R : Type*} [Semiring R] (x : ℕ → R) :
    IsRegularSeq b x = ∃ (m : ℕ) (L : LinearRep b m R),
      ∀ z : List (Fin b), L.eval z = x (Nat.ofDigits b (z.map Fin.val).reverse) := (rfl)

/-- Unfolding characterization of `IsRegularSeq`. -/
theorem isRegularSeq_iff {b : ℕ} {R : Type*} [Semiring R] {x : ℕ → R} :
    IsRegularSeq b x ↔ ∃ (m : ℕ) (L : LinearRep b m R),
      ∀ z : List (Fin b), L.eval z = x (Nat.ofDigits b (z.map Fin.val).reverse) :=
  Iff.rfl

/-- Any sequence computed by a `LinearRep` is `b`-regular. -/
theorem LinearRep.Computes.isRegularSeq {b m : ℕ} {R : Type*} [Semiring R]
    {L : LinearRep b m R} {x : ℕ → R} (hL : L.Computes x) : IsRegularSeq b x := ⟨m, L, hL⟩

/-! ### 2. Embedding finite automata and automatic sequences -/

namespace LinearRep

/-- Embed a finite-state output automaton `M : DFAO (Fin b) Q Δ` with output encoding `f : Δ → R`
into a linear representation of rank `Fintype.card Q` evaluating `z` to
`f (M.output (M.eval z))`. -/
noncomputable def ofDFAO {b : ℕ} {Q Δ R : Type*} [Fintype Q] [Semiring R]
    (M : DFAO (Fin b) Q Δ) (f : Δ → R) : LinearRep b (Fintype.card Q) R where
  init i := if i = Fintype.equivFin Q M.start then 1 else 0
  step d := Matrix.of fun i j ↦
    if j = Fintype.equivFin Q (M.step ((Fintype.equivFin Q).symm i) d) then 1 else 0
  out i := f (M.output ((Fintype.equivFin Q).symm i))

/-- State invariant for `LinearRep.ofDFAO`. -/
theorem evalState_ofDFAO {b : ℕ} {Q Δ R : Type*} [Fintype Q] [Semiring R]
    (M : DFAO (Fin b) Q Δ) (f : Δ → R) (z : List (Fin b)) :
    (ofDFAO M f).evalState z = fun i ↦ if i = Fintype.equivFin Q (M.eval z) then 1 else 0 := by
  induction z using List.reverseRecOn with
  | nil => simp [evalState_nil, ofDFAO, DFAO.eval_nil]
  | append_singleton z d ih =>
    ext j
    rw [evalState_append_singleton, ih, Matrix.vecMul_apply_eq_sum]
    simp only [ofDFAO, Matrix.of_apply, DFAO.eval_append_singleton, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq']
    simp

/-- Evaluating `LinearRep.ofDFAO M f` on `z` gives `f (M.output (M.eval z))`. -/
@[simp, grind =]
theorem eval_ofDFAO {b : ℕ} {Q Δ R : Type*} [Fintype Q] [Semiring R]
    (M : DFAO (Fin b) Q Δ) (f : Δ → R) (z : List (Fin b)) :
    (ofDFAO M f).eval z = f (M.output (M.eval z)) := by
  rw [eval_def, evalState_ofDFAO]
  simp only [dotProduct, ofDFAO, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp

end LinearRep

/-- Every `b`-automatic sequence (`2 ≤ b`) valued in a semiring `R` is `b`-regular. -/
theorem IsAutomatic.isRegularSeq {b : ℕ} [NeZero b] {R : Type*} [Semiring R] {x : ℕ → R}
    (hb : 2 ≤ b) (hx : IsAutomatic b x) : IsRegularSeq b x := by
  have hbd : b ≤ (b - 1) + 1 := by omega
  obtain ⟨Q, _, M, hM⟩ :=
    (isAutomatic_iff_exists_dfao_output_eval_eq_ofDigits_reverse (k := b) (d := b - 1) hb hbd).mp
      hx
  let castDigit : Fin b → Fin ((b - 1) + 1) := Fin.cast (by omega)
  let M' : DFAO (Fin b) Q R := M.comap castDigit
  refine ⟨Fintype.card Q, LinearRep.ofDFAO M' id, fun z ↦ ?_⟩
  rw [LinearRep.eval_ofDFAO, id_eq, DFAO.comap_output, DFAO.eval_comap, hM]
  simp [castDigit, List.map_map, Function.comp_def]

/-! ### 3. Algebraic closure constructors -/

namespace LinearRep

section Closure

/-- Rank-`1` linear representation computing the constant sequence `c : R`. -/
def const (b : ℕ) {R : Type*} [Semiring R] (c : R) : LinearRep b 1 R where
  init _ := 1
  step _ := 1
  out _ := c

/-- State invariant for `LinearRep.const`. -/
@[simp, grind =]
theorem evalState_const {b : ℕ} {R : Type*} [Semiring R] (c : R) (z : List (Fin b)) :
    (const b c).evalState z = fun _ ↦ 1 := by
  induction z using List.reverseRecOn with
  | nil => rfl
  | append_singleton z d ih =>
    ext j
    rw [evalState_append_singleton, ih, Matrix.vecMul_apply_eq_sum, Fin.eq_zero j]
    simp [const, Matrix.one_apply]

/-- Evaluating `LinearRep.const b c` on any word returns `c`. -/
@[simp, grind =]
theorem eval_const {b : ℕ} {R : Type*} [Semiring R] (c : R) (z : List (Fin b)) :
    (const b c).eval z = c := by
  rw [eval_def, evalState_const, dotProduct]; simp [const]

/-- `LinearRep.const b c` computes `fun _ ↦ c`. -/
theorem computes_const (b : ℕ) {R : Type*} [Semiring R] (c : R) :
    (const b c).Computes fun _ ↦ c := fun _ ↦ eval_const c _

/-- Block-diagonal sum of `L₁` (rank `m₁`) and `L₂` (rank `m₂`) of rank `m₁ + m₂`. -/
def add {b m₁ m₂ : ℕ} {R : Type*} [Semiring R] (L₁ : LinearRep b m₁ R)
    (L₂ : LinearRep b m₂ R) : LinearRep b (m₁ + m₂) R where
  init i := Sum.elim L₁.init L₂.init (finSumFinEquiv.symm i)
  step d := Matrix.of fun i j ↦
    match finSumFinEquiv.symm i, finSumFinEquiv.symm j with
    | Sum.inl i₁, Sum.inl j₁ => L₁.step d i₁ j₁
    | Sum.inr i₂, Sum.inr j₂ => L₂.step d i₂ j₂
    | _, _ => 0
  out i := Sum.elim L₁.out L₂.out (finSumFinEquiv.symm i)

/-- State invariant for `LinearRep.add`. -/
theorem evalState_add {b m₁ m₂ : ℕ} {R : Type*} [Semiring R] (L₁ : LinearRep b m₁ R)
    (L₂ : LinearRep b m₂ R) (z : List (Fin b)) :
    (L₁.add L₂).evalState z =
      fun i ↦ Sum.elim (L₁.evalState z) (L₂.evalState z) (finSumFinEquiv.symm i) := by
  induction z using List.reverseRecOn with
  | nil => rfl
  | append_singleton z d ih =>
    ext j
    rw [evalState_append_singleton, ih, Matrix.vecMul_apply_eq_sum]
    have hsum :
        (∑ i : Fin (m₁ + m₂),
          Sum.elim (L₁.evalState z) (L₂.evalState z) (finSumFinEquiv.symm i) *
            (L₁.add L₂).step d i j) =
        ∑ p : Fin m₁ ⊕ Fin m₂,
          Sum.elim (L₁.evalState z) (L₂.evalState z) p *
            (L₁.add L₂).step d (finSumFinEquiv p) j :=
      (Fintype.sum_equiv finSumFinEquiv _ _ fun _ ↦ by simp).symm
    rw [hsum, Fintype.sum_sum_type]
    cases hj : finSumFinEquiv.symm j <;> simp [add, hj, Matrix.vecMul_apply_eq_sum]

/-- Evaluating `L₁.add L₂` on `z` returns `L₁.eval z + L₂.eval z`. -/
@[simp, grind =]
theorem eval_add {b m₁ m₂ : ℕ} {R : Type*} [Semiring R] (L₁ : LinearRep b m₁ R)
    (L₂ : LinearRep b m₂ R) (z : List (Fin b)) :
    (L₁.add L₂).eval z = L₁.eval z + L₂.eval z := by
  rw [eval_def, evalState_add, dotProduct]
  have hsum :
      (∑ i : Fin (m₁ + m₂),
        Sum.elim (L₁.evalState z) (L₂.evalState z) (finSumFinEquiv.symm i) *
          (L₁.add L₂).out i) =
      ∑ p : Fin m₁ ⊕ Fin m₂,
        Sum.elim (L₁.evalState z) (L₂.evalState z) p * Sum.elim L₁.out L₂.out p :=
    (Fintype.sum_equiv finSumFinEquiv _ _ fun _ ↦ by simp [add]).symm
  rw [hsum, Fintype.sum_sum_type]
  rfl

/-- Pointwise addition of linear representations preserves `Computes`. -/
theorem Computes.add {b m₁ m₂ : ℕ} {R : Type*} [Semiring R] {L₁ : LinearRep b m₁ R}
    {L₂ : LinearRep b m₂ R} {x y : ℕ → R} (hx : L₁.Computes x) (hy : L₂.Computes y) :
    (L₁.add L₂).Computes (x + y) := fun z ↦ by simp [hx z, hy z]

/-- Negation of a linear representation over a ring, negating `out`. -/
def neg {b m : ℕ} {R : Type*} [Ring R] (L : LinearRep b m R) : LinearRep b m R where
  init := L.init
  step := L.step
  out := -L.out

/-- State invariant for `LinearRep.neg`. -/
@[simp, grind =]
theorem evalState_neg {b m : ℕ} {R : Type*} [Ring R] (L : LinearRep b m R) (z : List (Fin b)) :
    L.neg.evalState z = L.evalState z := (rfl)

/-- Evaluating `L.neg` negates `L.eval`. -/
@[simp, grind =]
theorem eval_neg {b m : ℕ} {R : Type*} [Ring R] (L : LinearRep b m R) (z : List (Fin b)) :
    L.neg.eval z = -L.eval z := by
  rw [eval_def, evalState_neg]
  exact dotProduct_neg (L.evalState z) L.out

/-- Pointwise negation preserves `Computes`. -/
theorem Computes.neg {b m : ℕ} {R : Type*} [Ring R] {L : LinearRep b m R} {x : ℕ → R}
    (hx : L.Computes x) : L.neg.Computes (-x) := fun z ↦ by simp [hx z]

/-- Difference of two linear representations over a ring, of rank `m₁ + m₂`. -/
def sub {b m₁ m₂ : ℕ} {R : Type*} [Ring R] (L₁ : LinearRep b m₁ R)
    (L₂ : LinearRep b m₂ R) : LinearRep b (m₁ + m₂) R := L₁.add L₂.neg

/-- Evaluating `L₁.sub L₂` computes `L₁.eval z - L₂.eval z`. -/
@[simp, grind =]
theorem eval_sub {b m₁ m₂ : ℕ} {R : Type*} [Ring R] (L₁ : LinearRep b m₁ R)
    (L₂ : LinearRep b m₂ R) (z : List (Fin b)) :
    (L₁.sub L₂).eval z = L₁.eval z - L₂.eval z := by simp [sub, sub_eq_add_neg]

/-- Pointwise subtraction preserves `Computes`. -/
theorem Computes.sub {b m₁ m₂ : ℕ} {R : Type*} [Ring R] {L₁ : LinearRep b m₁ R}
    {L₂ : LinearRep b m₂ R} {x y : ℕ → R} (hx : L₁.Computes x) (hy : L₂.Computes y) :
    (L₁.sub L₂).Computes (x - y) := fun z ↦ by simp [hx z, hy z]

/-- Left scalar multiplication of a linear representation by `c : R`, scaling `init`. -/
def smul {b m : ℕ} {R : Type*} [Semiring R] (c : R) (L : LinearRep b m R) :
    LinearRep b m R where
  init := c • L.init
  step := L.step
  out := L.out

/-- State invariant for `LinearRep.smul`. -/
@[simp, grind =]
theorem evalState_smul {b m : ℕ} {R : Type*} [Semiring R] (c : R) (L : LinearRep b m R)
    (z : List (Fin b)) : (L.smul c).evalState z = c • L.evalState z := by
  induction z using List.reverseRecOn with
  | nil => rfl
  | append_singleton z d ih =>
    rw [evalState_append_singleton, ih]
    change (c • L.evalState z) ᵥ* L.step d = c • L.evalState (z ++ [d])
    rw [Matrix.smul_vecMul, evalState_append_singleton]

/-- Evaluating `L.smul c` multiplies `L.eval` on the left by `c`. -/
@[simp, grind =]
theorem eval_smul {b m : ℕ} {R : Type*} [Semiring R] (c : R) (L : LinearRep b m R)
    (z : List (Fin b)) : (L.smul c).eval z = c * L.eval z := by
  rw [eval_def, evalState_smul]
  change (c • L.evalState z) ⬝ᵥ L.out = c * (L.evalState z ⬝ᵥ L.out)
  rw [smul_dotProduct, smul_eq_mul]

/-- Left scalar multiplication preserves `Computes`. -/
theorem Computes.smul {b m : ℕ} {R : Type*} [Semiring R] (c : R) {L : LinearRep b m R}
    {x : ℕ → R} (hx : L.Computes x) : (L.smul c).Computes (c • x) := fun z ↦ by simp [hx z]

/-- Push forward a linear representation along a ring homomorphism `φ : R →+* S`. -/
def map {b m : ℕ} {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    (L : LinearRep b m R) : LinearRep b m S where
  init := φ ∘ L.init
  step d := (L.step d).map φ
  out := φ ∘ L.out

/-- State invariant for `LinearRep.map`. -/
@[simp, grind =]
theorem evalState_map {b m : ℕ} {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    (L : LinearRep b m R) (z : List (Fin b)) : (L.map φ).evalState z = φ ∘ L.evalState z := by
  induction z using List.reverseRecOn with
  | nil => rfl
  | append_singleton z d ih =>
    ext j
    rw [evalState_append_singleton, ih, Matrix.vecMul_apply_eq_sum]
    simp [map, Matrix.vecMul_apply_eq_sum, map_sum, map_mul]

/-- Evaluating `L.map φ` equals `φ (L.eval z)`. -/
@[simp, grind =]
theorem eval_map {b m : ℕ} {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    (L : LinearRep b m R) (z : List (Fin b)) : (L.map φ).eval z = φ (L.eval z) := by
  rw [eval_def, evalState_map]
  change (φ ∘ L.evalState z) ⬝ᵥ (φ ∘ L.out) = φ (L.evalState z ⬝ᵥ L.out)
  simp [dotProduct, map_sum, map_mul]

/-- Ring-homomorphism pushforward preserves `Computes`. -/
theorem Computes.map {b m : ℕ} {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    {L : LinearRep b m R} {x : ℕ → R} (hx : L.Computes x) :
    (L.map φ).Computes (φ ∘ x) := fun z ↦ by simp [hx z]

/-- Rank-`2` linear representation over `R` computing `n ↦ (n : R)` in base `b` via state
vector `[(val(z) : R), 1]`. -/
def natCast (b : ℕ) {R : Type*} [Semiring R] : LinearRep b 2 R where
  init i := if i = 0 then 0 else 1
  step d := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then (b : R) else 0) else (if j = 0 then (d : R) else 1)
  out i := if i = 0 then 1 else 0

/-- State invariant for `LinearRep.natCast`. -/
theorem evalState_natCast (b : ℕ) {R : Type*} [Semiring R] (z : List (Fin b)) :
    (natCast b (R := R)).evalState z =
      fun i ↦ if i = 0 then ((Nat.ofDigits b (z.map Fin.val).reverse : ℕ) : R) else 1 := by
  induction z using List.reverseRecOn with
  | nil =>
    ext i
    fin_cases i <;> simp [natCast]
  | append_singleton z d ih =>
    ext j
    rw [evalState_append_singleton, ih, Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two]
    rcases j with ⟨_ | _ | j, hj⟩
    · simp only [natCast, Matrix.of_apply, Fin.isValue, ↓reduceIte,
        List.map_append, List.map_cons, List.map_nil, List.reverse_append, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.singleton_append, Fin.mk_zero]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [h10, ↓reduceIte, one_mul, Nat.ofDigits_cons, Nat.cast_add, Nat.cast_mul]
      rw [← Nat.cast_mul, Nat.mul_comm _ b, Nat.cast_mul, add_comm]
    · simp [natCast]
    · omega

/-- Evaluating `LinearRep.natCast b` on `z` yields
`((Nat.ofDigits b (z.map Fin.val).reverse : ℕ) : R)`. -/
@[simp, grind =]
theorem eval_natCast (b : ℕ) {R : Type*} [Semiring R] (z : List (Fin b)) :
    (natCast b (R := R)).eval z = ((Nat.ofDigits b (z.map Fin.val).reverse : ℕ) : R) := by
  rw [eval_def, evalState_natCast, dotProduct, Fin.sum_univ_two]; simp [natCast]

/-- `LinearRep.natCast b` computes `n ↦ (n : R)`. -/
theorem computes_natCast (b : ℕ) {R : Type*} [Semiring R] :
    (natCast b (R := R)).Computes fun n ↦ (n : R) := fun z ↦ eval_natCast b z

end Closure

end LinearRep

section RegularClosure

/-- Constant sequences are `b`-regular over any semiring `R`. -/
theorem isRegularSeq_const (b : ℕ) {R : Type*} [Semiring R] (c : R) :
    IsRegularSeq b fun _ : ℕ ↦ c := (LinearRep.computes_const b c).isRegularSeq

/-- Pointwise addition preserves `b`-regularity over any semiring `R`. -/
theorem IsRegularSeq.add {b : ℕ} {R : Type*} [Semiring R] {x y : ℕ → R}
    (hx : IsRegularSeq b x) (hy : IsRegularSeq b y) : IsRegularSeq b (x + y) :=
  let ⟨_, _, hL₁⟩ := hx; let ⟨_, _, hL₂⟩ := hy
  (LinearRep.Computes.add hL₁ hL₂).isRegularSeq

/-- Pointwise negation preserves `b`-regularity over any ring `R`. -/
theorem IsRegularSeq.neg {b : ℕ} {R : Type*} [Ring R] {x : ℕ → R} (hx : IsRegularSeq b x) :
    IsRegularSeq b (-x) :=
  let ⟨_, _, hL⟩ := hx; (LinearRep.Computes.neg hL).isRegularSeq

/-- Pointwise subtraction preserves `b`-regularity over any ring `R`. -/
theorem IsRegularSeq.sub {b : ℕ} {R : Type*} [Ring R] {x y : ℕ → R}
    (hx : IsRegularSeq b x) (hy : IsRegularSeq b y) : IsRegularSeq b (x - y) :=
  let ⟨_, _, hL₁⟩ := hx; let ⟨_, _, hL₂⟩ := hy
  (LinearRep.Computes.sub hL₁ hL₂).isRegularSeq

/-- Left scalar multiplication by a constant preserves `b`-regularity over any semiring `R`. -/
theorem IsRegularSeq.smul {b : ℕ} {R : Type*} [Semiring R] (c : R) {x : ℕ → R}
    (hx : IsRegularSeq b x) : IsRegularSeq b (c • x) :=
  let ⟨_, _, hL⟩ := hx; (LinearRep.Computes.smul c hL).isRegularSeq

/-- Composition with a ring homomorphism `φ : R →+* S` preserves `b`-regularity. -/
theorem IsRegularSeq.map {b : ℕ} {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    {x : ℕ → R} (hx : IsRegularSeq b x) : IsRegularSeq b (φ ∘ x) :=
  let ⟨_, _, hL⟩ := hx; (LinearRep.Computes.map φ hL).isRegularSeq

/-- The natural-number cast `n ↦ (n : R)` is `b`-regular of rank `2` over any semiring `R`. -/
theorem isRegularSeq_natCast (b : ℕ) {R : Type*} [Semiring R] :
    IsRegularSeq b fun n : ℕ ↦ (n : R) := (LinearRep.computes_natCast b).isRegularSeq

end RegularClosure

/-! ### 4. Right-padded unit shift -/

namespace LinearRep

section ShiftRightOne

/-- For `2 ≤ b`, a rank-`2 * m` borrow-transducer linear representation computing the right-padded
unit shift `n ↦ if n = 0 then 0 else x (n - 1)` from `L : LinearRep b m R` (`c ∈ Fin 2`). -/
def shiftRightOne {b m : ℕ} {R : Type*} [Semiring R] (hb : 2 ≤ b)
    (L : LinearRep b m R) : LinearRep b (2 * m) R where
  init i := if (finProdFinEquiv.symm i).1 = 0 then L.init (finProdFinEquiv.symm i).2 else 0
  step d := Matrix.of fun i j ↦
    let p₁ := finProdFinEquiv.symm i
    let p₂ := finProdFinEquiv.symm j
    if d.val = 0 then
      if p₁.1 = 0 ∧ p₂.1 = 0 then L.step d p₁.2 p₂.2
      else if p₁.1 = 1 ∧ p₂.1 = 1 then L.step ⟨b - 1, by omega⟩ p₁.2 p₂.2
      else 0
    else
      if p₁.1 = 0 ∧ p₂.1 = 0 then L.step d p₁.2 p₂.2
      else if p₁.1 = 0 ∧ p₂.1 = 1 then L.step ⟨d.val - 1, by omega⟩ p₁.2 p₂.2
      else 0
  out i := if (finProdFinEquiv.symm i).1 = 1 then L.out (finProdFinEquiv.symm i).2 else 0

private lemma step_shiftRightOne_apply {b m : ℕ} {R : Type*} [Semiring R] (hb : 2 ≤ b)
    (L : LinearRep b m R) (d : Fin b) (c₁ c₂ : Fin 2) (i₁ i₂ : Fin m) :
    (L.shiftRightOne hb).step d (finProdFinEquiv (c₁, i₁)) (finProdFinEquiv (c₂, i₂)) =
      if d.val = 0 then
        if c₁ = 0 ∧ c₂ = 0 then L.step d i₁ i₂
        else if c₁ = 1 ∧ c₂ = 1 then L.step ⟨b - 1, by omega⟩ i₁ i₂ else 0
      else
        if c₁ = 0 ∧ c₂ = 0 then L.step d i₁ i₂
        else if c₁ = 0 ∧ c₂ = 1 then L.step ⟨d.val - 1, by omega⟩ i₁ i₂ else 0 := by
  simp only [shiftRightOne, Matrix.of_apply, Equiv.symm_apply_apply]

private lemma evalState_shiftRightOne_invariant {b m : ℕ} {R : Type*} [Semiring R]
    (hb : 2 ≤ b) (L : LinearRep b m R) (z : List (Fin b)) :
    (∀ i : Fin m, (L.shiftRightOne hb).evalState z (finProdFinEquiv (0, i)) = L.evalState z i) ∧
      (if Nat.ofDigits b (z.map Fin.val).reverse = 0 then
        ∀ i : Fin m, (L.shiftRightOne hb).evalState z (finProdFinEquiv (1, i)) = 0
      else ∃ w : List (Fin b),
        Nat.ofDigits b (w.map Fin.val).reverse = Nat.ofDigits b (z.map Fin.val).reverse - 1 ∧
        ∀ i : Fin m,
          (L.shiftRightOne hb).evalState z (finProdFinEquiv (1, i)) = L.evalState w i) := by
  induction z using List.reverseRecOn with
  | nil =>
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    refine ⟨fun i ↦ ?_, ?_⟩
    · simp only [evalState_nil, shiftRightOne, Equiv.symm_apply_apply, ↓reduceIte]
    · simp only [List.map_nil, List.reverse_nil, Nat.ofDigits_nil, ↓reduceIte, evalState_nil,
        shiftRightOne, Equiv.symm_apply_apply, ite_eq_right h10]
      intro _; trivial
  | append_singleton z d ih =>
    rcases ih with ⟨ih0, ih1⟩
    have hval_succ : Nat.ofDigits b ((z ++ [d]).map Fin.val).reverse =
        d.val + b * Nat.ofDigits b (z.map Fin.val).reverse := by
      simp [List.map_append, List.reverse_append, Nat.ofDigits_cons]
    have hstep_coord : ∀ (c₂ : Fin 2) (j : Fin m),
        (L.shiftRightOne hb).evalState (z ++ [d]) (finProdFinEquiv (c₂, j)) =
          ∑ c₁ : Fin 2, ∑ i : Fin m,
            (L.shiftRightOne hb).evalState z (finProdFinEquiv (c₁, i)) *
              (L.shiftRightOne hb).step d (finProdFinEquiv (c₁, i))
                (finProdFinEquiv (c₂, j)) := by
      intro c₂ j
      rw [evalState_append_singleton, Matrix.vecMul_apply_eq_sum]
      have h1 := (Fintype.sum_equiv finProdFinEquiv
        (fun p : Fin 2 × Fin m ↦ (L.shiftRightOne hb).evalState z (finProdFinEquiv p) *
          (L.shiftRightOne hb).step d (finProdFinEquiv p) (finProdFinEquiv (c₂, j)))
        (fun p : Fin (2 * m) ↦ (L.shiftRightOne hb).evalState z p *
          (L.shiftRightOne hb).step d p (finProdFinEquiv (c₂, j))) fun _ ↦ rfl).symm
      rw [h1, Fintype.sum_prod_type]
    have h0 : ∀ j : Fin m, (L.shiftRightOne hb).evalState (z ++ [d])
        (finProdFinEquiv (0, j)) = L.evalState (z ++ [d]) j := by
      intro j
      rw [hstep_coord 0 j, Fin.sum_univ_two]
      simp_rw [step_shiftRightOne_apply]
      by_cases hd0 : d.val = 0 <;>
        simp [hd0, ih0, evalState_append_singleton, Matrix.vecMul_apply_eq_sum]
    refine ⟨h0, ?_⟩
    rw [hval_succ]
    by_cases hd0 : d.val = 0
    · by_cases hzv : Nat.ofDigits b (z.map Fin.val).reverse = 0
      · have hzero : d.val + b * Nat.ofDigits b (z.map Fin.val).reverse = 0 := by simp [hd0, hzv]
        rw [ite_eq_left hzero]
        intro j
        rw [ite_eq_left hzv] at ih1
        rw [hstep_coord 1 j, Fin.sum_univ_two]
        simp_rw [step_shiftRightOne_apply]
        simp [hd0, ih1]
      · have hpos : d.val + b * Nat.ofDigits b (z.map Fin.val).reverse ≠ 0 := by
          simp [hd0, Nat.mul_ne_zero (by omega : b ≠ 0) hzv]
        rw [ite_eq_right hpos]; rw [ite_eq_right hzv] at ih1
        obtain ⟨w, hw_val, hw_st⟩ := ih1
        refine ⟨w ++ [⟨b - 1, by omega⟩], ?_, fun j ↦ ?_⟩
        · simp only [List.map_append, List.map_cons, List.map_nil, List.reverse_append,
            List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
            Nat.ofDigits_cons]
          rw [hw_val, Nat.mul_sub, mul_one]
          have hle : b ≤ b * Nat.ofDigits b (z.map Fin.val).reverse :=
            Nat.le_mul_of_pos_right b (Nat.pos_of_ne_zero hzv)
          omega
        · rw [hstep_coord 1 j, Fin.sum_univ_two]; simp_rw [step_shiftRightOne_apply]
          simp [hd0, hw_st, evalState_append_singleton, Matrix.vecMul_apply_eq_sum]
    · have hpos : d.val + b * Nat.ofDigits b (z.map Fin.val).reverse ≠ 0 := by omega
      rw [ite_eq_right hpos]
      refine ⟨z ++ [⟨d.val - 1, by omega⟩], ?_, fun j ↦ ?_⟩
      · simp only [List.map_append, List.map_cons, List.map_nil, List.reverse_append,
          List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
          Nat.ofDigits_cons]
        omega
      · rw [hstep_coord 1 j, Fin.sum_univ_two]; simp_rw [step_shiftRightOne_apply]
        simp [hd0, ih0, evalState_append_singleton, Matrix.vecMul_apply_eq_sum]

/-- For `2 ≤ b`, if `L` computes `x`, `L.shiftRightOne hb` computes
`n ↦ if n = 0 then 0 else x (n - 1)`. -/
theorem Computes.shiftRightOne {b m : ℕ} {R : Type*} [Semiring R] (hb : 2 ≤ b)
    {L : LinearRep b m R} {x : ℕ → R} (hL : L.Computes x) :
    (L.shiftRightOne hb).Computes fun n ↦ if n = 0 then 0 else x (n - 1) := by
  intro z
  rw [eval_def, dotProduct]
  have hsum := (Fintype.sum_equiv finProdFinEquiv
    (fun p : Fin 2 × Fin m ↦ (L.shiftRightOne hb).evalState z (finProdFinEquiv p) *
      (L.shiftRightOne hb).out (finProdFinEquiv p))
    (fun p : Fin (2 * m) ↦ (L.shiftRightOne hb).evalState z p *
      (L.shiftRightOne hb).out p) fun _ ↦ rfl).symm
  rw [hsum, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hout0 : ∀ i : Fin m, (L.shiftRightOne hb).out (finProdFinEquiv (0, i)) = 0 := fun i ↦ by
    change (if (finProdFinEquiv.symm (finProdFinEquiv (0, i))).1 = 1 then
      L.out (finProdFinEquiv.symm (finProdFinEquiv (0, i))).2 else 0) = 0
    rw [Equiv.symm_apply_apply]
    exact ite_eq_right (by decide : (0 : Fin 2) ≠ 1)
  have hout1 : ∀ i : Fin m, (L.shiftRightOne hb).out (finProdFinEquiv (1, i)) = L.out i :=
    fun i ↦ by
      change (if (finProdFinEquiv.symm (finProdFinEquiv (1, i))).1 = 1 then
        L.out (finProdFinEquiv.symm (finProdFinEquiv (1, i))).2 else 0) = L.out i
      rw [Equiv.symm_apply_apply]
      rfl
  simp only [hout0, hout1, mul_zero, Finset.sum_const_zero, zero_add]
  have hinv := (evalState_shiftRightOne_invariant hb L z).2
  by_cases hzv : Nat.ofDigits b (z.map Fin.val).reverse = 0
  · rw [ite_eq_left hzv] at hinv ⊢; simp [hinv]
  · rw [ite_eq_right hzv] at hinv ⊢
    obtain ⟨w, hw_val, hw_st⟩ := hinv
    have heq : (∑ i : Fin m, (L.shiftRightOne hb).evalState z (finProdFinEquiv (1, i)) *
        L.out i) = L.eval w := by
      rw [eval_def, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [hw_st i]
    rw [heq, hL w, hw_val]

end ShiftRightOne

end LinearRep

section RegularShiftRightOne

/-- For `2 ≤ b`, if `x : ℕ → R` is `b`-regular over a semiring `R`, then
`n ↦ if n = 0 then 0 else x (n - 1)` is `b`-regular. -/
theorem IsRegularSeq.shiftRightOne {b : ℕ} {R : Type*} [Semiring R] {x : ℕ → R}
    (hb : 2 ≤ b) (hx : IsRegularSeq b x) :
    IsRegularSeq b fun n ↦ if n = 0 then 0 else x (n - 1) :=
  let ⟨_, _, hL⟩ := hx; (LinearRep.Computes.shiftRightOne hb hL).isRegularSeq

/-- For `2 ≤ b`, if `x : ℕ → R` is `b`-regular over a ring `R`, then its backward difference
`n ↦ x n - if n = 0 then 0 else x (n - 1)` is `b`-regular. -/
theorem IsRegularSeq.sub_shiftRightOne {b : ℕ} {R : Type*} [Ring R] {x : ℕ → R}
    (hb : 2 ≤ b) (hx : IsRegularSeq b x) :
    IsRegularSeq b fun n ↦ x n - if n = 0 then 0 else x (n - 1) :=
  hx.sub (hx.shiftRightOne hb)

end RegularShiftRightOne

/-! ### 5. Cauchy convolution closure -/

namespace LinearRep

section CauchyConv

/-- Product-carry linear representation for `TauCeti.cauchyConv` of `L₁` (rank `m₁`) and `L₂`
(rank `m₂`) over `[CommSemiring R]`, of rank `m₁ * m₂ * 2` with carry `c ∈ Fin 2`. -/
def cauchyConv {b m₁ m₂ : ℕ} {R : Type*} [CommSemiring R] (L₁ : LinearRep b m₁ R)
    (L₂ : LinearRep b m₂ R) : LinearRep b (m₁ * m₂ * 2) R :=
  let e : (Fin m₁ × Fin m₂) × Fin 2 ≃ Fin (m₁ * m₂ * 2) :=
    (finProdFinEquiv.prodCongr (Equiv.refl (Fin 2))).trans finProdFinEquiv
  { init := fun i ↦ let q := e.symm i; if q.2 = 0 then L₁.init q.1.1 * L₂.init q.1.2 else 0
    step := fun d ↦ Matrix.of fun i j ↦
      let q₁ := e.symm i; let q₂ := e.symm j
      ∑ d₁ : Fin b, ∑ d₂ : Fin b,
        if d₁.val + d₂.val + q₂.2.val = b * q₁.2.val + d.val then
          L₁.step d₁ q₁.1.1 q₂.1.1 * L₂.step d₂ q₁.1.2 q₂.1.2
        else 0
    out := fun i ↦ let q := e.symm i; if q.2 = 0 then L₁.out q.1.1 * L₂.out q.1.2 else 0 }

private def cauchyEquiv (m₁ m₂ : ℕ) : (Fin m₁ × Fin m₂) × Fin 2 ≃ Fin (m₁ * m₂ * 2) :=
  (finProdFinEquiv.prodCongr (Equiv.refl (Fin 2))).trans finProdFinEquiv

private lemma init_cauchyConv_apply {b m₁ m₂ : ℕ} {R : Type*} [CommSemiring R]
    (L₁ : LinearRep b m₁ R) (L₂ : LinearRep b m₂ R) (j₁ : Fin m₁) (j₂ : Fin m₂) (c : Fin 2) :
    (L₁.cauchyConv L₂).init (cauchyEquiv m₁ m₂ ((j₁, j₂), c)) =
      if c = 0 then L₁.init j₁ * L₂.init j₂ else 0 := by
  dsimp only [cauchyConv, cauchyEquiv]
  rw [Equiv.symm_apply_apply]

private lemma step_cauchyConv_apply {b m₁ m₂ : ℕ} {R : Type*} [CommSemiring R]
    (L₁ : LinearRep b m₁ R) (L₂ : LinearRep b m₂ R) (d : Fin b)
    (i₁ j₁ : Fin m₁) (i₂ j₂ : Fin m₂) (c₁ c₂ : Fin 2) :
    (L₁.cauchyConv L₂).step d (cauchyEquiv m₁ m₂ ((i₁, i₂), c₁))
        (cauchyEquiv m₁ m₂ ((j₁, j₂), c₂)) =
      ∑ d₁ : Fin b, ∑ d₂ : Fin b,
        if d₁.val + d₂.val + c₂.val = b * c₁.val + d.val then
          L₁.step d₁ i₁ j₁ * L₂.step d₂ i₂ j₂
        else 0 := by
  dsimp only [cauchyConv, Matrix.of_apply, cauchyEquiv]
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

private lemma out_cauchyConv_apply {b m₁ m₂ : ℕ} {R : Type*} [CommSemiring R]
    (L₁ : LinearRep b m₁ R) (L₂ : LinearRep b m₂ R) (j₁ : Fin m₁) (j₂ : Fin m₂) (c : Fin 2) :
    (L₁.cauchyConv L₂).out (cauchyEquiv m₁ m₂ ((j₁, j₂), c)) =
      if c = 0 then L₁.out j₁ * L₂.out j₂ else 0 := by
  dsimp only [cauchyConv, cauchyEquiv]
  rw [Equiv.symm_apply_apply]

private def wordVal (b : ℕ) (z : List (Fin b)) : ℕ := Nat.ofDigits b (z.map Fin.val).reverse

private lemma wordVal_append_singleton (b : ℕ) (z : List (Fin b)) (d : Fin b) :
    wordVal b (z ++ [d]) = b * wordVal b z + d.val := by
  simp [wordVal, List.map_append, List.reverse_append, Nat.ofDigits_cons, add_comm]

private lemma wordVal_ofFn_lt {b ℓ : ℕ} (hb : 2 ≤ b) (f : Fin ℓ → Fin b) :
    wordVal b (List.ofFn f) < b ^ ℓ := by
  have hlen : ((List.ofFn f).map Fin.val).reverse.length = ℓ := by simp
  have hlt : Nat.ofDigits b ((List.ofFn f).map Fin.val).reverse <
      b ^ ((List.ofFn f).map Fin.val).reverse.length := by
    refine Nat.ofDigits_lt_base_pow_length (by omega) fun x hx ↦ ?_
    simp only [List.mem_reverse, List.mem_map, List.mem_ofFn] at hx
    rcases hx with ⟨_, ⟨i, rfl⟩, rfl⟩; exact (f i).isLt
  simpa [wordVal, hlen] using hlt

private lemma bijOn_wordVal_ofFn {b ℓ : ℕ} (hb : 2 ≤ b) :
    Set.BijOn (fun f : Fin ℓ → Fin b ↦ wordVal b (List.ofFn f))
      Set.univ (Finset.range (b ^ ℓ) : Set ℕ) := by
  refine ⟨fun f _ ↦ by simp [wordVal_ofFn_lt hb f], fun f₁ _ f₂ _ h ↦ ?_, fun n hn ↦ ?_⟩
  · have hinj := Nat.ofDigits_inj_of_len_eq (b := b) (by omega)
      (by simp : ((List.ofFn f₁).map Fin.val).reverse.length =
        ((List.ofFn f₂).map Fin.val).reverse.length)
      (fun d hd ↦ by
        simp only [List.mem_reverse, List.mem_map, List.mem_ofFn] at hd
        rcases hd with ⟨_, ⟨i, rfl⟩, rfl⟩; exact (f₁ i).isLt)
      (fun d hd ↦ by
        simp only [List.mem_reverse, List.mem_map, List.mem_ofFn] at hd
        rcases hd with ⟨_, ⟨i, rfl⟩, rfl⟩; exact (f₂ i).isLt) h
    exact List.ofFn_injective (List.map_injective_iff.mpr Fin.val_injective
      (List.reverse_injective hinj))
  · simp only [Finset.coe_range, Set.mem_Iio] at hn
    let L := Nat.digitsAppend b ℓ n
    have hLlen : L.length = ℓ := Nat.length_digitsAppend (by omega) ℓ hn
    have hLlt : ∀ x ∈ L, x < b := fun x hx ↦ Nat.lt_of_mem_digitsAppend (by omega) ℓ x hx
    let f : Fin ℓ → Fin b := fun i ↦ ⟨L.reverse[i.val]'(by simp [hLlen]), hLlt _ (by simp)⟩
    refine ⟨f, trivial, ?_⟩
    have hmap : (List.ofFn f).map Fin.val = L.reverse :=
      List.ext_getElem (by simp [hLlen]) fun k _ _ ↦ by simp [f]
    have hof : Nat.ofDigits b L = n := (Nat.setInvOn_digitsAppend_ofDigits (by omega) ℓ).2 hn
    simpa [wordVal, hmap] using hof

private lemma cauchyConv_carry_split {b : ℕ}
    (v₁ v₂ vz : ℕ) (d₁ d₂ d : Fin b) (c₂ : Fin 2) :
    ((b * v₁ + d₁.val) + (b * v₂ + d₂.val) + c₂.val = b * vz + d.val) ↔
      ((v₁ + v₂ + 0 = vz ∧ d₁.val + d₂.val + c₂.val = b * 0 + d.val) ∨
       (v₁ + v₂ + 1 = vz ∧ d₁.val + d₂.val + c₂.val = b * 1 + d.val)) := by
  have hd₁ : d₁.val < b := d₁.isLt; have hd₂ : d₂.val < b := d₂.isLt
  have hd : d.val < b := d.isLt; have hc₂ : c₂.val < 2 := c₂.isLt
  constructor
  · intro h
    by_cases hle : v₁ + v₂ ≤ vz
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
      have hexp : b * vz = b * v₁ + b * v₂ + b * k := by rw [hk]; ring
      have hk_lt : k < 2 := by rw [hexp] at h; nlinarith
      interval_cases k
      · left; rw [hexp] at h; omega
      · right; rw [hexp] at h; omega
    · exfalso; nlinarith
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> nlinarith

private lemma sum_ofFn_succ_eq {b ℓ : ℕ} {M : Type*} [AddCommMonoid M]
    (F : List (Fin b) → M) :
    (∑ f : Fin (ℓ + 1) → Fin b, F (List.ofFn f)) =
      ∑ g : Fin ℓ → Fin b, ∑ d : Fin b, F (List.ofFn g ++ [d]) := by
  rw [← (Fin.snocEquiv (fun _ : Fin (ℓ + 1) ↦ Fin b)).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  have hof : List.ofFn (Fin.snocEquiv (fun _ : Fin (ℓ + 1) ↦ Fin b) (d, g)) =
      List.ofFn g ++ [d] := by
    change List.ofFn (Fin.snoc g d) = List.ofFn g ++ [d]
    rw [List.ofFn_succ']; simp
  rw [hof]

private lemma sum_cauchyConv_rearrange {R : Type*} [CommSemiring R]
    {ι₁ ι₂ ι₃ ι₄ ι₅ ι₆ ι₇ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype ι₄] [Fintype ι₅] [Fintype ι₆] [Fintype ι₇]
    (P : ι₃ → ι₄ → ι₅ → Prop) (Q : ι₃ → ι₆ → ι₇ → Prop)
    [∀ c g₁ g₂, Decidable (P c g₁ g₂)] [∀ c d₁ d₂, Decidable (Q c d₁ d₂)]
    (a : ι₄ → ι₁ → R) (b : ι₅ → ι₂ → R) (u : ι₆ → ι₁ → R) (v : ι₇ → ι₂ → R) :
    (∑ i₁ : ι₁, ∑ i₂ : ι₂, ∑ c : ι₃,
      (∑ g₁ : ι₄, ∑ g₂ : ι₅, if P c g₁ g₂ then a g₁ i₁ * b g₂ i₂ else 0) *
      (∑ d₁ : ι₆, ∑ d₂ : ι₇, if Q c d₁ d₂ then u d₁ i₁ * v d₂ i₂ else 0)) =
    ∑ g₁ : ι₄, ∑ d₁ : ι₆, ∑ g₂ : ι₅, ∑ d₂ : ι₇, ∑ c : ι₃,
      if P c g₁ g₂ ∧ Q c d₁ d₂ then
        (∑ i₁ : ι₁, a g₁ i₁ * u d₁ i₁) * (∑ i₂ : ι₂, b g₂ i₂ * v d₂ i₂)
      else 0 := by
  let σ : ι₁ × ι₂ × ι₃ × ι₄ × ι₅ × ι₆ × ι₇ ≃ ι₄ × ι₆ × ι₅ × ι₇ × ι₃ × ι₁ × ι₂ :=
    { toFun := fun (i₁, i₂, c, g₁, g₂, d₁, d₂) ↦ (g₁, d₁, g₂, d₂, c, i₁, i₂)
      invFun := fun (g₁, d₁, g₂, d₂, c, i₁, i₂) ↦ (i₁, i₂, c, g₁, g₂, d₁, d₂)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hLHS :
      (∑ i₁ : ι₁, ∑ i₂ : ι₂, ∑ c : ι₃,
        (∑ g₁ : ι₄, ∑ g₂ : ι₅, if P c g₁ g₂ then a g₁ i₁ * b g₂ i₂ else 0) *
        (∑ d₁ : ι₆, ∑ d₂ : ι₇, if Q c d₁ d₂ then u d₁ i₁ * v d₂ i₂ else 0)) =
      ∑ x : ι₁ × ι₂ × ι₃ × ι₄ × ι₅ × ι₆ × ι₇,
        if P x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 ∧ Q x.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2 then
          (a x.2.2.2.1 x.1 * u x.2.2.2.2.2.1 x.1) *
            (b x.2.2.2.2.1 x.2.1 * v x.2.2.2.2.2.2 x.2.1)
        else 0 := by
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦
      Finset.sum_congr rfl fun c _ ↦ ?_
    simp_rw [Finset.sum_mul, Finset.mul_sum, ite_mul, zero_mul, mul_ite, mul_zero, ← ite_and,
      mul_mul_mul_comm]
  have hRHS :
      (∑ g₁ : ι₄, ∑ d₁ : ι₆, ∑ g₂ : ι₅, ∑ d₂ : ι₇, ∑ c : ι₃,
        if P c g₁ g₂ ∧ Q c d₁ d₂ then
          (∑ i₁ : ι₁, a g₁ i₁ * u d₁ i₁) * (∑ i₂ : ι₂, b g₂ i₂ * v d₂ i₂)
        else 0) =
      ∑ y : ι₄ × ι₆ × ι₅ × ι₇ × ι₃ × ι₁ × ι₂,
        if P y.2.2.2.2.1 y.1 y.2.2.1 ∧ Q y.2.2.2.2.1 y.2.1 y.2.2.2.1 then
          (a y.1 y.2.2.2.2.2.1 * u y.2.1 y.2.2.2.2.2.1) *
            (b y.2.2.1 y.2.2.2.2.2.2 * v y.2.2.2.1 y.2.2.2.2.2.2)
        else 0 := by
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun g₁ _ ↦ Finset.sum_congr rfl fun d₁ _ ↦
      Finset.sum_congr rfl fun g₂ _ ↦ Finset.sum_congr rfl fun d₂ _ ↦
      Finset.sum_congr rfl fun c _ ↦ ?_
    by_cases hpq : P c g₁ g₂ ∧ Q c d₁ d₂
    · simp only [hpq, and_self, ↓reduceIte, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    · simp [hpq]
  rw [hLHS, hRHS]
  exact Fintype.sum_equiv σ _ _ fun _ ↦ rfl

private lemma evalState_cauchyConv_eq_aux {b m₁ m₂ : ℕ} {R : Type*} [CommSemiring R]
    (L₁ : LinearRep b m₁ R) (L₂ : LinearRep b m₂ R) :
    ∀ (ℓ : ℕ) (z : List (Fin b)), z.length = ℓ →
      ∀ (j₁ : Fin m₁) (j₂ : Fin m₂) (c : Fin 2),
        (L₁.cauchyConv L₂).evalState z (cauchyEquiv m₁ m₂ ((j₁, j₂), c)) =
          ∑ f₁ : Fin ℓ → Fin b, ∑ f₂ : Fin ℓ → Fin b,
            if wordVal b (List.ofFn f₁) + wordVal b (List.ofFn f₂) + c.val = wordVal b z then
              L₁.evalState (List.ofFn f₁) j₁ * L₂.evalState (List.ofFn f₂) j₂
            else 0 := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro z hz j₁ j₂ c
    obtain rfl : z = [] := List.eq_nil_of_length_eq_zero hz
    rw [evalState_nil, init_cauchyConv_apply, Fintype.sum_unique, Fintype.sum_unique]
    have hof : List.ofFn (default : Fin 0 → Fin b) = [] := List.ofFn_zero
    simp only [hof, wordVal, List.map_nil, List.reverse_nil, Nat.ofDigits_nil, evalState_nil]
    fin_cases c <;> simp
  | succ ℓ ih =>
    intro z hz j₁' j₂' c₂
    have hne : z ≠ [] := fun h ↦ by simp [h] at hz
    obtain ⟨z₀, d, rfl⟩ : ∃ z₀ d, z = z₀ ++ [d] :=
      ⟨z.dropLast, z.getLast hne, (List.dropLast_append_getLast hne).symm⟩
    have hz₀ : z₀.length = ℓ := by simp at hz; omega
    rw [evalState_append_singleton, Matrix.vecMul_apply_eq_sum]
    have hsum_e :
        (∑ i : Fin (m₁ * m₂ * 2), (L₁.cauchyConv L₂).evalState z₀ i *
          (L₁.cauchyConv L₂).step d i (cauchyEquiv m₁ m₂ ((j₁', j₂'), c₂))) =
        ∑ i₁ : Fin m₁, ∑ i₂ : Fin m₂, ∑ c₁ : Fin 2,
          (L₁.cauchyConv L₂).evalState z₀ (cauchyEquiv m₁ m₂ ((i₁, i₂), c₁)) *
            (L₁.cauchyConv L₂).step d (cauchyEquiv m₁ m₂ ((i₁, i₂), c₁))
              (cauchyEquiv m₁ m₂ ((j₁', j₂'), c₂)) := by
      have h1 := (Fintype.sum_equiv (cauchyEquiv m₁ m₂)
        (fun p : (Fin m₁ × Fin m₂) × Fin 2 ↦
          (L₁.cauchyConv L₂).evalState z₀ (cauchyEquiv m₁ m₂ p) *
            (L₁.cauchyConv L₂).step d (cauchyEquiv m₁ m₂ p)
              (cauchyEquiv m₁ m₂ ((j₁', j₂'), c₂)))
        (fun i : Fin (m₁ * m₂ * 2) ↦ (L₁.cauchyConv L₂).evalState z₀ i *
          (L₁.cauchyConv L₂).step d i (cauchyEquiv m₁ m₂ ((j₁', j₂'), c₂)))
        fun _ ↦ rfl).symm
      simpa [Fintype.sum_prod_type] using h1
    rw [hsum_e]
    simp_rw [ih z₀ hz₀, step_cauchyConv_apply]
    classical
    have hrearr := sum_cauchyConv_rearrange
      (P := fun (c₁ : Fin 2) (g₁ g₂ : Fin ℓ → Fin b) ↦
        wordVal b (List.ofFn g₁) + wordVal b (List.ofFn g₂) + c₁.val = wordVal b z₀)
      (Q := fun (c₁ : Fin 2) (d₁ d₂ : Fin b) ↦ d₁.val + d₂.val + c₂.val = b * c₁.val + d.val)
      (a := fun g₁ i₁ ↦ L₁.evalState (List.ofFn g₁) i₁)
      (b := fun g₂ i₂ ↦ L₂.evalState (List.ofFn g₂) i₂)
      (u := fun d₁ i₁ ↦ L₁.step d₁ i₁ j₁')
      (v := fun d₂ i₂ ↦ L₂.step d₂ i₂ j₂')
    convert hrearr using 1
    rw [sum_ofFn_succ_eq (fun w₁ ↦ ∑ f₂ : Fin (ℓ + 1) → Fin b,
      if wordVal b w₁ + wordVal b (List.ofFn f₂) + c₂.val = wordVal b (z₀ ++ [d]) then
        L₁.evalState w₁ j₁' * L₂.evalState (List.ofFn f₂) j₂' else 0)]
    refine Finset.sum_congr rfl fun g₁ _ ↦ Finset.sum_congr rfl fun d₁ _ ↦ ?_
    rw [sum_ofFn_succ_eq (fun w₂ ↦
      if wordVal b (List.ofFn g₁ ++ [d₁]) + wordVal b w₂ + c₂.val = wordVal b (z₀ ++ [d]) then
        L₁.evalState (List.ofFn g₁ ++ [d₁]) j₁' * L₂.evalState w₂ j₂' else 0)]
    refine Finset.sum_congr rfl fun g₂ _ ↦ Finset.sum_congr rfl fun d₂ _ ↦ ?_
    rw [Fin.sum_univ_two, wordVal_append_singleton, wordVal_append_singleton,
      wordVal_append_singleton]
    have hstep₁ : (∑ i₁ : Fin m₁, L₁.evalState (List.ofFn g₁) i₁ * L₁.step d₁ i₁ j₁') =
        L₁.evalState (List.ofFn g₁ ++ [d₁]) j₁' := by
      rw [evalState_append_singleton, Matrix.vecMul_apply_eq_sum]
    have hstep₂ : (∑ i₂ : Fin m₂, L₂.evalState (List.ofFn g₂) i₂ * L₂.step d₂ i₂ j₂') =
        L₂.evalState (List.ofFn g₂ ++ [d₂]) j₂' := by
      rw [evalState_append_singleton, Matrix.vecMul_apply_eq_sum]
    rw [hstep₁, hstep₂]
    have hsplit := cauchyConv_carry_split (wordVal b (List.ofFn g₁))
      (wordVal b (List.ofFn g₂)) (wordVal b z₀) d₁ d₂ d c₂
    simp only [Fin.val_zero, Fin.val_one] at *
    by_cases h0 : wordVal b (List.ofFn g₁) + wordVal b (List.ofFn g₂) + 0 = wordVal b z₀ ∧
        d₁.val + d₂.val + c₂.val = b * 0 + d.val
    · have h1 : ¬ (wordVal b (List.ofFn g₁) + wordVal b (List.ofFn g₂) + 1 = wordVal b z₀ ∧
          d₁.val + d₂.val + c₂.val = b * 1 + d.val) := fun h1 ↦ by omega
      rw [ite_eq_left h0, ite_eq_right h1, ite_eq_left (hsplit.mpr (Or.inl h0)), add_zero]
    · by_cases h1 : wordVal b (List.ofFn g₁) + wordVal b (List.ofFn g₂) + 1 = wordVal b z₀ ∧
          d₁.val + d₂.val + c₂.val = b * 1 + d.val
      · rw [ite_eq_right h0, ite_eq_left h1, ite_eq_left (hsplit.mpr (Or.inr h1)), zero_add]
      · have hlhs : ¬ ((b * wordVal b (List.ofFn g₁) + d₁.val) +
            (b * wordVal b (List.ofFn g₂) + d₂.val) + c₂.val = b * wordVal b z₀ + d.val) := by
          rw [hsplit]; rintro (ha | hb') <;> [exact h0 ha; exact h1 hb']
        rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right hlhs, add_zero]

/-- For `2 ≤ b` over a commutative semiring `R`, if `L₁` computes `x` and `L₂` computes `y`,
then `L₁.cauchyConv L₂` computes `TauCeti.cauchyConv x y`. -/
theorem Computes.cauchyConv {b m₁ m₂ : ℕ} {R : Type*} [CommSemiring R] (hb : 2 ≤ b)
    {L₁ : LinearRep b m₁ R} {L₂ : LinearRep b m₂ R} {x y : ℕ → R}
    (hx : L₁.Computes x) (hy : L₂.Computes y) :
    (L₁.cauchyConv L₂).Computes (TauCeti.cauchyConv x y) := by
  intro z
  rw [eval_def, dotProduct]
  have hsum_e :
      (∑ i : Fin (m₁ * m₂ * 2), (L₁.cauchyConv L₂).evalState z i * (L₁.cauchyConv L₂).out i) =
      ∑ j₁ : Fin m₁, ∑ j₂ : Fin m₂, ∑ c : Fin 2,
        (L₁.cauchyConv L₂).evalState z (cauchyEquiv m₁ m₂ ((j₁, j₂), c)) *
          (L₁.cauchyConv L₂).out (cauchyEquiv m₁ m₂ ((j₁, j₂), c)) := by
    have h1 := (Fintype.sum_equiv (cauchyEquiv m₁ m₂)
      (fun p : (Fin m₁ × Fin m₂) × Fin 2 ↦
        (L₁.cauchyConv L₂).evalState z (cauchyEquiv m₁ m₂ p) *
          (L₁.cauchyConv L₂).out (cauchyEquiv m₁ m₂ p))
      (fun i : Fin (m₁ * m₂ * 2) ↦ (L₁.cauchyConv L₂).evalState z i * (L₁.cauchyConv L₂).out i)
      fun _ ↦ rfl).symm
    simpa [Fintype.sum_prod_type] using h1
  rw [hsum_e]
  simp_rw [out_cauchyConv_apply, evalState_cauchyConv_eq_aux L₁ L₂ z.length z rfl]
  have hsum_c : ∀ (j₁ : Fin m₁) (j₂ : Fin m₂),
      (∑ c : Fin 2,
        (∑ f₁ : Fin z.length → Fin b, ∑ f₂ : Fin z.length → Fin b,
          if wordVal b (List.ofFn f₁) + wordVal b (List.ofFn f₂) + c.val = wordVal b z then
            L₁.evalState (List.ofFn f₁) j₁ * L₂.evalState (List.ofFn f₂) j₂
          else 0) * (if c = 0 then L₁.out j₁ * L₂.out j₂ else 0)) =
      ∑ f₁ : Fin z.length → Fin b, ∑ f₂ : Fin z.length → Fin b,
        if wordVal b (List.ofFn f₁) + wordVal b (List.ofFn f₂) = wordVal b z then
          (L₁.evalState (List.ofFn f₁) j₁ * L₁.out j₁) *
            (L₂.evalState (List.ofFn f₂) j₂ * L₂.out j₂)
        else 0 := by
    intro j₁ j₂
    rw [Fin.sum_univ_two]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [Fin.isValue, ↓reduceIte, Fin.val_zero, add_zero, ite_eq_right h10, mul_zero,
      Finset.sum_mul, ite_mul, zero_mul]
    refine Finset.sum_congr rfl fun f₁ _ ↦ Finset.sum_congr rfl fun f₂ _ ↦ ?_
    split_ifs <;> [ring; rfl]
  simp_rw [hsum_c]
  let F_in : Fin m₁ × Fin m₂ → (Fin z.length → Fin b) × (Fin z.length → Fin b) → R := fun j f ↦
    if wordVal b (List.ofFn f.1) + wordVal b (List.ofFn f.2) = wordVal b z then
      (L₁.evalState (List.ofFn f.1) j.1 * L₁.out j.1) *
        (L₂.evalState (List.ofFn f.2) j.2 * L₂.out j.2) else 0
  have hswap :
      (∑ j₁ : Fin m₁, ∑ j₂ : Fin m₂, ∑ f₁ : Fin z.length → Fin b, ∑ f₂ : Fin z.length → Fin b,
        F_in (j₁, j₂) (f₁, f₂)) =
      ∑ f₁ : Fin z.length → Fin b, ∑ f₂ : Fin z.length → Fin b,
        if wordVal b (List.ofFn f₁) + wordVal b (List.ofFn f₂) = wordVal b z then
          x (wordVal b (List.ofFn f₁)) * y (wordVal b (List.ofFn f₂))
        else 0 := by
    have h1 : (∑ j₁ : Fin m₁, ∑ j₂ : Fin m₂, ∑ f₁ : Fin z.length → Fin b,
        ∑ f₂ : Fin z.length → Fin b, F_in (j₁, j₂) (f₁, f₂)) =
        ∑ f₁ : Fin z.length → Fin b, ∑ f₂ : Fin z.length → Fin b,
          ∑ j₁ : Fin m₁, ∑ j₂ : Fin m₂, F_in (j₁, j₂) (f₁, f₂) := by
      have h0 : (∑ j₁ : Fin m₁, ∑ j₂ : Fin m₂, ∑ f₁ : Fin z.length → Fin b,
          ∑ f₂ : Fin z.length → Fin b, F_in (j₁, j₂) (f₁, f₂)) =
          ∑ j : Fin m₁ × Fin m₂, ∑ f : (Fin z.length → Fin b) × (Fin z.length → Fin b),
            F_in j f := by simp only [Fintype.sum_prod_type]
      rw [h0, Finset.sum_comm]
      simp only [Fintype.sum_prod_type]
    rw [h1]
    refine Finset.sum_congr rfl fun f₁ _ ↦ Finset.sum_congr rfl fun f₂ _ ↦ ?_
    by_cases heq : wordVal b (List.ofFn f₁) + wordVal b (List.ofFn f₂) = wordVal b z
    · simp only [F_in, heq, ↓reduceIte, ← Finset.sum_mul_sum]
      rw [← dotProduct, ← eval_def, ← dotProduct, ← eval_def, hx (List.ofFn f₁),
        hy (List.ofFn f₂)]
      rfl
    · simp [F_in, heq]
  rw [show (∑ j₁ : Fin m₁, ∑ j₂ : Fin m₂, ∑ f₁ : Fin z.length → Fin b,
      ∑ f₂ : Fin z.length → Fin b,
        if wordVal b (List.ofFn f₁) + wordVal b (List.ofFn f₂) = wordVal b z then
          (L₁.evalState (List.ofFn f₁) j₁ * L₁.out j₁) *
            (L₂.evalState (List.ofFn f₂) j₂ * L₂.out j₂) else 0) =
      ∑ j₁ : Fin m₁, ∑ j₂ : Fin m₂, ∑ f₁ : Fin z.length → Fin b, ∑ f₂ : Fin z.length → Fin b,
        F_in (j₁, j₂) (f₁, f₂) from rfl, hswap]
  have hbij := bijOn_wordVal_ofFn (b := b) (ℓ := z.length) hb
  have hsum_range :
      (∑ f₁ : Fin z.length → Fin b, ∑ f₂ : Fin z.length → Fin b,
        if wordVal b (List.ofFn f₁) + wordVal b (List.ofFn f₂) = wordVal b z then
          x (wordVal b (List.ofFn f₁)) * y (wordVal b (List.ofFn f₂)) else 0) =
      ∑ p₁ ∈ Finset.range (b ^ z.length), ∑ p₂ ∈ Finset.range (b ^ z.length),
        if p₁ + p₂ = wordVal b z then x p₁ * y p₂ else 0 := by
    refine Finset.sum_nbij (fun f ↦ wordVal b (List.ofFn f))
      (fun f _ ↦ hbij.1 (Set.mem_univ f))
      (fun f₁ _ f₂ _ h ↦ hbij.2.1 (Set.mem_univ f₁) (Set.mem_univ f₂) h)
      (fun p hp ↦ let ⟨f, _, hf⟩ := hbij.2.2 (Finset.mem_coe.mp hp); ⟨f, Finset.mem_univ f, hf⟩)
      fun _ _ ↦ Finset.sum_nbij (fun f ↦ wordVal b (List.ofFn f))
        (fun f _ ↦ hbij.1 (Set.mem_univ f))
        (fun g₁ _ g₂ _ h ↦ hbij.2.1 (Set.mem_univ g₁) (Set.mem_univ g₂) h)
        (fun p hp ↦ let ⟨f, _, hf⟩ := hbij.2.2 (Finset.mem_coe.mp hp); ⟨f, Finset.mem_univ f, hf⟩)
        fun _ _ ↦ rfl
  rw [hsum_range]
  have hz_lt : wordVal b z < b ^ z.length := by
    let fz : Fin z.length → Fin b := fun i ↦ z[i.val]
    have hofz : List.ofFn fz = z := List.ext_getElem (by simp) fun k _ _ ↦ by simp [fz]
    simpa [hofz] using wordVal_ofFn_lt hb fz
  have hinner : ∀ p₁ : ℕ,
      (∑ p₂ ∈ Finset.range (b ^ z.length), if p₁ + p₂ = wordVal b z then x p₁ * y p₂ else 0) =
      if p₁ ≤ wordVal b z then x p₁ * y (wordVal b z - p₁) else 0 := by
    intro p₁
    by_cases hp₁ : p₁ ≤ wordVal b z
    · rw [ite_eq_left hp₁]
      have hmem : wordVal b z - p₁ ∈ Finset.range (b ^ z.length) := Finset.mem_range.mpr (by omega)
      have huniq : ∀ p₂ ∈ Finset.range (b ^ z.length),
          (if p₁ + p₂ = wordVal b z then x p₁ * y p₂ else 0) =
          if p₂ = wordVal b z - p₁ then x p₁ * y (wordVal b z - p₁) else 0 := fun p₂ _ ↦ by
        by_cases h2 : p₂ = wordVal b z - p₁
        · subst h2; simp [show p₁ + (wordVal b z - p₁) = wordVal b z by omega]
        · simp [h2, show p₁ + p₂ ≠ wordVal b z by omega]
      rw [Finset.sum_congr rfl huniq, Finset.sum_ite_eq']
      simp [hmem]
    · rw [ite_eq_right hp₁]
      exact Finset.sum_eq_zero fun p₂ _ ↦ by simp [show p₁ + p₂ ≠ wordVal b z by omega]
  simp_rw [hinner]
  rw [← Finset.sum_filter]
  have hfilter : (Finset.range (b ^ z.length)).filter (· ≤ wordVal b z) =
      Finset.range (wordVal b z + 1) := by
    ext p₁; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hfilter, TauCeti.cauchyConv_def]
  rfl

end CauchyConv

end LinearRep

section RegularCauchyConv

/-- For `2 ≤ b`, the Cauchy convolution `TauCeti.cauchyConv x y` of two `b`-regular sequences over
a commutative semiring `R` is `b`-regular (with rank `m₁ * m₂ * 2`). -/
theorem IsRegularSeq.cauchyConv {b : ℕ} {R : Type*} [CommSemiring R] {x y : ℕ → R}
    (hb : 2 ≤ b) (hx : IsRegularSeq b x) (hy : IsRegularSeq b y) :
    IsRegularSeq b (TauCeti.cauchyConv x y) :=
  let ⟨_, _, hL₁⟩ := hx; let ⟨_, _, hL₂⟩ := hy
  (LinearRep.Computes.cauchyConv hb hL₁ hL₂).isRegularSeq

/-- The `k`-fold iterated Cauchy convolution of `x : ℕ → R` over a semiring `R`. -/
def iterCauchyConv {R : Type*} [Semiring R] (x : ℕ → R) : ℕ → ℕ → R
  | 0 => fun n ↦ if n = 0 then 1 else 0
  | k + 1 => cauchyConv (iterCauchyConv x k) x

/-- Definitional equation for `iterCauchyConv x 0`. -/
@[simp, grind =]
theorem iterCauchyConv_zero {R : Type*} [Semiring R] (x : ℕ → R) :
    iterCauchyConv x 0 = fun n ↦ if n = 0 then 1 else 0 := (rfl)

/-- Definitional recurrence for `iterCauchyConv x (k + 1)`. -/
@[grind =]
theorem iterCauchyConv_succ {R : Type*} [Semiring R] (x : ℕ → R) (k : ℕ) :
    iterCauchyConv x (k + 1) = cauchyConv (iterCauchyConv x k) x := (rfl)

/-- The `1`-fold iterated Cauchy convolution of `x` is `x`. -/
@[simp, grind =]
theorem iterCauchyConv_one {R : Type*} [Semiring R] (x : ℕ → R) :
    iterCauchyConv x 1 = x := by
  funext n; simp [iterCauchyConv, cauchyConv_def]

/-- `iterCauchyConv x k n` equals `PowerSeries.coeff n (PowerSeries.mk x ^ k)`. -/
theorem iterCauchyConv_eq_coeff_pow {R : Type*} [Semiring R] (x : ℕ → R) (k n : ℕ) :
    iterCauchyConv x k n = PowerSeries.coeff n (PowerSeries.mk x ^ k) := by
  induction k generalizing n with
  | zero => simp [PowerSeries.coeff_one]
  | succ k ih =>
    rw [iterCauchyConv_succ, pow_succ, PowerSeries.coeff_mul_eq_cauchyConv, cauchyConv_def,
      cauchyConv_def]
    refine Finset.sum_congr rfl fun i _ ↦ by simp [ih i]

/-- For `2 ≤ b`, every `k`-fold iterated Cauchy convolution `iterCauchyConv x k` of a `b`-regular
sequence `x : ℕ → R` over a commutative semiring `R` is `b`-regular. -/
theorem IsRegularSeq.iterCauchyConv {b : ℕ} {R : Type*} [CommSemiring R] {x : ℕ → R}
    (hb : 2 ≤ b) (hx : IsRegularSeq b x) (k : ℕ) :
    IsRegularSeq b (TauCeti.iterCauchyConv x k) := by
  induction k with
  | zero =>
    have : NeZero b := ⟨by omega⟩
    have hauto : IsAutomatic b (fun n : ℕ ↦ if n = 0 then (1 : R) else 0) :=
      isAutomatic_of_eventually_const (N := 1) (c := (0 : R)) fun n hn ↦ ite_eq_right (by omega)
    simpa [iterCauchyConv] using hauto.isRegularSeq hb
  | succ k ih =>
    rw [iterCauchyConv_succ]; exact ih.cauchyConv hb hx

end RegularCauchyConv

/-! ### 6. Semigroup trick and finite-range automaticity -/

namespace LinearRep

/-- **Semigroup-trick finite-state criterion.** If `2 ≤ b`, `L` computes `x`, and the reachable
state set `Set.range L.evalState` is finite, then `x` is `b`-automatic. -/
theorem isAutomatic_of_finite_evalState {b m : ℕ} [NeZero b] {R : Type*}
    [NonUnitalNonAssocSemiring R] {L : LinearRep b m R} {x : ℕ → R} (hb : 2 ≤ b)
    (hL : L.Computes x) (hfin : (Set.range L.evalState).Finite) :
    IsAutomatic b x := by
  let M : DFAO (Fin b) (Fin m → R) R :=
    { step := fun v d ↦ v ᵥ* L.step d
      start := L.init
      output := fun v ↦ v ⬝ᵥ L.out }
  have heval : ∀ z : List (Fin b), M.eval z = L.evalState z := fun z ↦ by
    induction z using List.reverseRecOn with
    | nil => simp [M, DFAO.eval_nil]
    | append_singleton z d ih => simp [M, DFAO.eval_append_singleton, ih]
  have hMfin : M.reachable.Finite := by
    have hrange : Set.range M.eval = Set.range L.evalState := by ext v; simp [heval]
    rwa [DFAO.reachable_def, hrange]
  have := hMfin.to_subtype
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin M.reachable
  let M' : DFAO (Fin b) (Fin N) R := DFAO.reindex e M.restrictReachable
  refine isAutomatic_iff_exists_dfao_reverse.mpr ⟨Fin N, inferInstance, M', fun n ↦ ?_⟩
  rw [DFAO.output_eval_reindex, DFAO.output_eval_restrictReachable]
  have h1 : M.output (M.eval (((Nat.digits b n).map (Fin.ofNat b)).reverse)) =
      L.eval (((Nat.digits b n).map (Fin.ofNat b)).reverse) := by
    rw [heval]; rfl
  rw [h1]
  exact (hL.eval_digits_reverse hb n).symm

end LinearRep

section FiniteRangeAutomatic

/-- **Finite-range automaticity over a field.** If `2 ≤ b` and `x : ℕ → K` is a `b`-regular
sequence over a field `K` taking only finitely many values, then `x` is `b`-automatic. -/
theorem IsRegularSeq.isAutomatic_of_finite_range_field {b : ℕ} [NeZero b] {K : Type*} [Field K]
    {x : ℕ → K} (hb : 2 ≤ b) (hx : IsRegularSeq b x) (hfin : (Set.range x).Finite) :
    IsAutomatic b x := by
  obtain ⟨m, L, hL⟩ := hx
  let r : List (Fin b) → Fin m → K := fun w ↦ (w.map L.step).prod *ᵥ L.out
  let s : Set (Fin m → K) := Set.range r
  obtain ⟨f, hf_mem, hf_span, _⟩ := Submodule.exists_fun_fin_finrank_span_eq K s
  let d := Module.finrank K (Submodule.span K s)
  change Fin d → Fin m → K at f
  choose w hw using hf_mem
  have hout_mem : L.out ∈ Submodule.span K (Set.range f) := by
    rw [hf_span]; exact Submodule.subset_span ⟨[], by simp [r]⟩
  obtain ⟨o, ho⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hout_mem
  have hstep_mem : ∀ (a : Fin b) (i : Fin d),
      L.step a *ᵥ f i ∈ Submodule.span K (Set.range f) := fun a i ↦ by
    rw [hf_span]
    exact Submodule.subset_span ⟨a :: w i,
      by simp only [r, List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec, hw i]⟩
  choose c hc using fun a i ↦ (Submodule.mem_span_range_iff_exists_fun K).mp (hstep_mem a i)
  let L' : LinearRep b d K :=
    { init := fun i ↦ L.init ⬝ᵥ f i
      step := fun a ↦ Matrix.of fun j i ↦ c a i j
      out := o }
  have hstate : ∀ z : List (Fin b), L'.evalState z = fun i ↦ L.evalState z ⬝ᵥ f i := by
    intro z
    induction z using List.reverseRecOn with
    | nil => rfl
    | append_singleton z a ih =>
      ext i
      rw [LinearRep.evalState_append_singleton, ih, Matrix.vecMul_apply_eq_sum]
      simp only [L', Matrix.of_apply]
      calc (∑ j : Fin d, (L.evalState z ⬝ᵥ f j) * c a i j)
          = ∑ j : Fin d, L.evalState z ⬝ᵥ (c a i j • f j) :=
              Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm, dotProduct_smul, smul_eq_mul]
        _ = L.evalState z ⬝ᵥ ∑ j : Fin d, c a i j • f j := (dotProduct_sum _ _ _).symm
        _ = L.evalState z ⬝ᵥ (L.step a *ᵥ f i) := by rw [hc a i]
        _ = (L.evalState z ᵥ* L.step a) ⬝ᵥ f i := Matrix.dotProduct_mulVec _ _ _
        _ = L.evalState (z ++ [a]) ⬝ᵥ f i := by rw [LinearRep.evalState_append_singleton]
  have hL' : L'.Computes x := by
    intro z
    rw [LinearRep.eval_def, hstate, dotProduct]
    calc (∑ i : Fin d, (L.evalState z ⬝ᵥ f i) * o i)
        = ∑ i : Fin d, L.evalState z ⬝ᵥ (o i • f i) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm, dotProduct_smul, smul_eq_mul]
      _ = L.evalState z ⬝ᵥ ∑ i : Fin d, o i • f i := (dotProduct_sum _ _ _).symm
      _ = L.evalState z ⬝ᵥ L.out := by rw [ho]
      _ = x (Nat.ofDigits b (z.map Fin.val).reverse) := hL z
  have hfin' : (Set.range L'.evalState).Finite := by
    have : Finite (Set.range x) := hfin.to_subtype
    refine (Set.finite_range fun (g : Fin d → Set.range x) (i : Fin d) ↦ (g i).val).subset ?_
    rintro _ ⟨z, rfl⟩
    have hmem : ∀ i : Fin d, L'.evalState z i ∈ Set.range x := fun i ↦ by
      rw [hstate z]; dsimp only; rw [← hw i]
      change L.evalState z ⬝ᵥ ((w i).map L.step).prod *ᵥ L.out ∈ Set.range x
      rw [← LinearRep.eval_append, hL]; exact Set.mem_range_self _
    exact ⟨fun i ↦ ⟨L'.evalState z i, hmem i⟩, rfl⟩
  exact L'.isAutomatic_of_finite_evalState hb hL' hfin'

/-- **Finite-range automaticity over an integral domain.** If `2 ≤ b` and `x : ℕ → R` is a
`b`-regular sequence over a commutative integral domain `R` (in particular `ℤ`) taking only
finitely many values, then `x` is `b`-automatic. -/
theorem IsRegularSeq.isAutomatic_of_finite_range {b : ℕ} [NeZero b] {R : Type*}
    [CommRing R] [IsDomain R] {x : ℕ → R} (hb : 2 ≤ b) (hx : IsRegularSeq b x)
    (hfin : (Set.range x).Finite) :
    IsAutomatic b x := by
  let ι : R →+* FractionRing R := algebraMap R (FractionRing R)
  have hfinK : (Set.range (ι ∘ x)).Finite := by rw [Set.range_comp]; exact hfin.image ι
  have hautoK : IsAutomatic b (ι ∘ x) :=
    (hx.map ι).isAutomatic_of_finite_range_field hb hfinK
  have hinj : Function.Injective ι := IsFractionRing.injective R (FractionRing R)
  let inv : FractionRing R → R := Function.invFun ι
  have hcomp : (fun n ↦ inv ((ι ∘ x) n)) = x := funext fun n ↦ Function.leftInverse_invFun hinj _
  rw [← hcomp]
  exact hautoK.map inv

end FiniteRangeAutomatic

/-! ### 7. Concrete positive and negative witnesses -/

section Witnesses

/-- Positive witness: `n ↦ (n : ℤ)` is `2`-regular (of rank `2`). -/
theorem isRegularSeq_two_natCast_int : IsRegularSeq 2 fun n : ℕ ↦ (n : ℤ) :=
  isRegularSeq_natCast 2

/-- Negative witness: `n ↦ (n : ℤ)` is not `2`-automatic because its range is infinite, showing
that `IsRegularSeq 2` strictly contains `IsAutomatic 2` over `ℤ`. -/
theorem not_isAutomatic_two_natCast_int : ¬ IsAutomatic 2 fun n : ℕ ↦ (n : ℤ) := fun h ↦
  Set.infinite_range_of_injective Nat.cast_injective h.finite_range

/-- Positive witness: the integer parity sequence `n ↦ (n % 2 : ℤ)` is `2`-regular. -/
theorem isRegularSeq_two_parity_int : IsRegularSeq 2 fun n : ℕ ↦ (n % 2 : ℤ) := by
  have h : (fun n : ℕ ↦ ((n % 2 : ℕ) : ℤ)) = fun n : ℕ ↦ (n % 2 : ℤ) := by
    funext n
    simp
  rw [← h]
  exact (mem_automaticSubring_iff.mp parityIntSeq_mem_automaticSubring).isRegularSeq (by decide)

/-- Positive witness for Cauchy convolution over `ℤ`: the Cauchy self-convolution of the constant
sequence `1` (namely `n ↦ (n + 1 : ℤ)`, which is not `2`-automatic) is `2`-regular. -/
theorem isRegularSeq_two_cauchyConv_const_one_int :
    IsRegularSeq 2 (cauchyConv (fun _ : ℕ ↦ (1 : ℤ)) (fun _ ↦ 1)) :=
  (isRegularSeq_const 2 (1 : ℤ)).cauchyConv (by decide) (isRegularSeq_const 2 (1 : ℤ))

end Witnesses

end TauCeti
