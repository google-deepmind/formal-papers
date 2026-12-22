module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.Fintype.BigOperators

/-!
# Trapezoidal Words and Double-Factorial Enumeration

A **trapezoidal word** of length `n` (Riordan, 1976) is a finite word $x_1 x_2 \cdots x_n$ of
positive integers satisfying $1 \le x_i \le 2 i - 1$ for every $1 \le i \le n$; in zero-based
indexing `i : Fin n`, this is the condition `1 ≤ x i ∧ x i ≤ 2 * i.1 + 1` (`IsTrapezoidalWord`).
Trapezoidal words provide the canonical coding of plane oriented recursive trees (PORTs) on
`n + 1` vertices and of perfect matchings (2-partitions) of `{1, …, 2n}`, and are enumerated by
the odd double factorials $(2 n - 1)!! = \prod_{i=0}^{n-1} (2 i + 1)$.

## Main declarations

* `IsTrapezoidalWord`: predicate asserting `1 ≤ x i ∧ x i ≤ 2 * i.1 + 1` for all `i : Fin n`.
* `isTrapezoidalWord_const_one`, `exists_isTrapezoidalWord_two`,
  `exists_not_isTrapezoidalWord_two`: constant-one validity and nontrivial positive/negative
  witnesses on `Fin 2 → ℕ`.
* `TrapezoidalWord`: bundled subtype `{x : Fin n → ℕ // IsTrapezoidalWord n x}` equipped with
  `CoeFun`, `DecidableEq`, `Fintype`, `Inhabited`, `Unique` for `n = 0, 1`, `Nontrivial` for
  `n + 2`, and extensionality (`TrapezoidalWord.ext`).
* `TrapezoidalWord.equivPiIcc`: canonical equivalence between `TrapezoidalWord n` and dependent
  tuples `∀ i : Fin n, Finset.Icc 1 (2 * i.1 + 1)`.
* `TrapezoidalWord.toList`, `TrapezoidalWord.ofList`: list conversion and round-trip API.
* `TrapezoidalWord.init`, `TrapezoidalWord.last`, `TrapezoidalWord.snoc`,
  `TrapezoidalWord.stepEquiv`: prefix/suffix decomposition and the inductive step equivalence
  `TrapezoidalWord (n + 1) ≃ TrapezoidalWord n × Finset.Icc 1 (2 * n + 1)`.
* `card_trapezoidalWord`, `card_trapezoidalWord_eq_prod`, `card_trapezoidalWord_three`:
  double-factorial enumeration `Fintype.card (TrapezoidalWord n) = (2 * n - 1)‼`, product formula
  `∏ i : Fin n, (2 * i.1 + 1)`, and concrete evaluation `Fintype.card (TrapezoidalWord 3) = 15`.
-/

@[expose] public section

open scoped Nat

/-! ### Trapezoidal word predicate -/

section Predicate

/-- A finite word `x : Fin n → ℕ` is a **trapezoidal word** of length `n` if each entry satisfies
`1 ≤ x i ≤ 2 * i + 1` (corresponding in 1-based indexing to `1 ≤ x_k ≤ 2 * k - 1` for
`1 ≤ k ≤ n`). -/
def IsTrapezoidalWord (n : ℕ) (x : Fin n → ℕ) : Prop :=
  ∀ i : Fin n, 1 ≤ x i ∧ x i ≤ 2 * i.val + 1

/-- Definitional expansion of `IsTrapezoidalWord`. -/
theorem isTrapezoidalWord_def (n : ℕ) (x : Fin n → ℕ) :
    IsTrapezoidalWord n x = ∀ i : Fin n, 1 ≤ x i ∧ x i ≤ 2 * i.val + 1 :=
  rfl

/-- Characterization of `IsTrapezoidalWord` as a coordinatewise range bound. -/
@[simp, grind =]
theorem isTrapezoidalWord_iff {n : ℕ} {x : Fin n → ℕ} :
    IsTrapezoidalWord n x ↔ ∀ i : Fin n, 1 ≤ x i ∧ x i ≤ 2 * i.val + 1 :=
  Iff.rfl

/-- Computable decidability of `IsTrapezoidalWord`. -/
instance instDecidableIsTrapezoidalWord (n : ℕ) (x : Fin n → ℕ) :
    Decidable (IsTrapezoidalWord n x) :=
  inferInstanceAs (Decidable (∀ i : Fin n, 1 ≤ x i ∧ x i ≤ 2 * i.val + 1))

/-- Every empty word `Fin 0 → ℕ` is vacuously trapezoidal. -/
theorem isTrapezoidalWord_zero (x : Fin 0 → ℕ) : IsTrapezoidalWord 0 x :=
  fun i ↦ Fin.elim0 i

/-- The constant-one word `(1, …, 1)` of length `n` is a trapezoidal word. -/
theorem isTrapezoidalWord_const_one (n : ℕ) : IsTrapezoidalWord n (fun _ ↦ 1) :=
  fun _ ↦ ⟨le_rfl, Nat.le_add_left 1 _⟩

/-- The initial prefix of a trapezoidal word of length `n + 1` is a trapezoidal word of length
`n`. -/
theorem isTrapezoidalWord_init {n : ℕ} {x : Fin (n + 1) → ℕ}
    (hx : IsTrapezoidalWord (n + 1) x) :
    IsTrapezoidalWord n (Fin.init x) := fun i ↦ by
  simpa only [Fin.init, Fin.val_castSucc] using hx i.castSucc

/-- Appending an entry `a` to a word `x : Fin n → ℕ` yields a trapezoidal word of length `n + 1`
if and only if `x` is trapezoidal and `1 ≤ a ≤ 2 * n + 1`. -/
theorem isTrapezoidalWord_snoc_iff {n : ℕ} {x : Fin n → ℕ} {a : ℕ} :
    IsTrapezoidalWord (n + 1) (Fin.snoc x a) ↔
      IsTrapezoidalWord n x ∧ 1 ≤ a ∧ a ≤ 2 * n + 1 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro i
      simpa only [Fin.snoc_castSucc, Fin.val_castSucc] using h i.castSucc
    · simpa only [Fin.snoc_last, Fin.val_last] using h (Fin.last n)
  · rintro ⟨hx, ha₁, ha₂⟩ i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa only [Fin.snoc_last, Fin.val_last] using And.intro ha₁ ha₂
    · simpa only [Fin.snoc_castSucc, Fin.val_castSucc] using hx j

/-- Positive non-vacuity witness on `Fin 2 → ℕ`: the word `(1, 3)` is trapezoidal. -/
theorem exists_isTrapezoidalWord_two : ∃ x : Fin 2 → ℕ, IsTrapezoidalWord 2 x :=
  ⟨fun i ↦ if i.val = 0 then 1 else 3, by decide⟩

/-- Negative separation witness on `Fin 2 → ℕ`: the word `(1, 4)` is not trapezoidal because
`4 > 2 * 1 + 1 = 3`. -/
theorem exists_not_isTrapezoidalWord_two : ∃ x : Fin 2 → ℕ, ¬ IsTrapezoidalWord 2 x :=
  ⟨fun i ↦ if i.val = 0 then 1 else 4, by decide⟩

end Predicate

/-! ### Bundled trapezoidal words -/

/-- The type of **trapezoidal words** of length `n`, represented as the subtype of functions
`x : Fin n → ℕ` satisfying `1 ≤ x i ≤ 2 * i + 1` for every `i : Fin n`. -/
def TrapezoidalWord (n : ℕ) : Type :=
  {x : Fin n → ℕ // IsTrapezoidalWord n x}

namespace TrapezoidalWord

/-- Construct a `TrapezoidalWord n` from a function `x : Fin n → ℕ` and a proof of
`IsTrapezoidalWord n x`. -/
def mk {n : ℕ} (x : Fin n → ℕ) (hx : IsTrapezoidalWord n x) : TrapezoidalWord n :=
  ⟨x, hx⟩

/-- Coerce a trapezoidal word `w : TrapezoidalWord n` to its underlying function `Fin n → ℕ`. -/
instance instCoeFun (n : ℕ) : CoeFun (TrapezoidalWord n) (fun _ ↦ Fin n → ℕ) where
  coe w := w.val

@[simp, grind =]
theorem mk_apply {n : ℕ} (x : Fin n → ℕ) (hx : IsTrapezoidalWord n x) (i : Fin n) :
    mk x hx i = x i :=
  rfl

/-- The underlying function of a `TrapezoidalWord n` satisfies `IsTrapezoidalWord`. -/
theorem isTrapezoidalWord {n : ℕ} (w : TrapezoidalWord n) : IsTrapezoidalWord n w :=
  w.property

/-- Lower bound `1 ≤ w i` for every entry of a trapezoidal word. -/
theorem one_le {n : ℕ} (w : TrapezoidalWord n) (i : Fin n) : 1 ≤ w i :=
  (w.property i).1

/-- Upper bound `w i ≤ 2 * i + 1` for every entry of a trapezoidal word. -/
theorem le_two_mul_add_one {n : ℕ} (w : TrapezoidalWord n) (i : Fin n) : w i ≤ 2 * i.val + 1 :=
  (w.property i).2

/-- Every entry `w i` of a trapezoidal word lies in `Finset.Icc 1 (2 * i + 1)`. -/
theorem mem_Icc {n : ℕ} (w : TrapezoidalWord n) (i : Fin n) :
    w i ∈ Finset.Icc 1 (2 * i.val + 1) :=
  Finset.mem_Icc.mpr (w.property i)

/-- Every nonempty trapezoidal word begins with `w 0 = 1`. -/
@[simp, grind =]
theorem apply_zero {n : ℕ} (w : TrapezoidalWord (n + 1)) : w 0 = 1 := by
  have h1 := w.one_le 0
  have h2 := w.le_two_mul_add_one 0
  simp only [Fin.val_zero, Nat.mul_zero, Nat.zero_add] at h2
  omega

/-- Two trapezoidal words of the same length are equal if and only if they agree at every
coordinate. -/
@[ext]
theorem ext {n : ℕ} {w₁ w₂ : TrapezoidalWord n} (h : ∀ i : Fin n, w₁ i = w₂ i) : w₁ = w₂ :=
  Subtype.ext (funext h)

/-- Computable decidable equality on `TrapezoidalWord n`. -/
instance instDecidableEq (n : ℕ) : DecidableEq (TrapezoidalWord n) :=
  inferInstanceAs (DecidableEq {x : Fin n → ℕ // IsTrapezoidalWord n x})

/-- The constant-one trapezoidal word inhabits `TrapezoidalWord n`. -/
instance instInhabited (n : ℕ) : Inhabited (TrapezoidalWord n) :=
  ⟨mk (fun _ ↦ 1) (isTrapezoidalWord_const_one n)⟩

@[simp, grind =]
theorem default_apply {n : ℕ} (i : Fin n) : (default : TrapezoidalWord n) i = 1 :=
  rfl

/-- There is a unique trapezoidal word of length `0` (the empty word). -/
instance instUniqueZero : Unique (TrapezoidalWord 0) where
  default := default
  uniq _ := ext fun i ↦ Fin.elim0 i

/-- There is a unique trapezoidal word of length `1`, namely `(1)`. -/
instance instUniqueOne : Unique (TrapezoidalWord 1) where
  default := default
  uniq w := ext fun i ↦ by
    rw [Subsingleton.elim i 0]
    exact w.apply_zero

/-- For every `n`, `TrapezoidalWord (n + 2)` is nontrivial, witnessed by `(1, …, 1)` and
`i ↦ 2 * i + 1`. -/
instance instNontrivialSuccSucc (n : ℕ) : Nontrivial (TrapezoidalWord (n + 2)) := by
  let top : TrapezoidalWord (n + 2) :=
    mk (fun i ↦ 2 * i.val + 1) (isTrapezoidalWord_iff.mpr fun _ ↦ ⟨Nat.le_add_left 1 _, le_rfl⟩)
  refine ⟨⟨default, top, fun h ↦ ?_⟩⟩
  have h1 : (default : TrapezoidalWord (n + 2)) ⟨1, by omega⟩ = top ⟨1, by omega⟩ :=
    congrArg (fun w : TrapezoidalWord (n + 2) ↦ w ⟨1, by omega⟩) h
  dsimp only [top] at h1
  rw [default_apply, mk_apply] at h1
  dsimp only at h1
  omega

/-! ### Dependent-product equivalence and finiteness -/

/-- Canonical equivalence between trapezoidal words of length `n` and dependent tuples selecting,
for each `i : Fin n`, an element of `Finset.Icc 1 (2 * i + 1)`. -/
def equivPiIcc (n : ℕ) : TrapezoidalWord n ≃ ∀ i : Fin n, Finset.Icc 1 (2 * i.val + 1) where
  toFun w i := ⟨w i, w.mem_Icc i⟩
  invFun f := mk (fun i ↦ (f i).val) fun i ↦ Finset.mem_Icc.mp (f i).property
  left_inv _ := ext fun _ ↦ rfl
  right_inv _ := funext fun _ ↦ Subtype.ext rfl

@[simp, grind =]
theorem equivPiIcc_apply {n : ℕ} (w : TrapezoidalWord n) (i : Fin n) :
    (equivPiIcc n w i : ℕ) = w i :=
  rfl

@[simp, grind =]
theorem equivPiIcc_symm_apply {n : ℕ} (f : ∀ i : Fin n, Finset.Icc 1 (2 * i.val + 1)) (i : Fin n) :
    (equivPiIcc n).symm f i = (f i : ℕ) :=
  rfl

/-- Computable `Fintype` instance on `TrapezoidalWord n` transported from
`∀ i : Fin n, Finset.Icc 1 (2 * i + 1)` along `equivPiIcc`. -/
instance instFintype (n : ℕ) : Fintype (TrapezoidalWord n) :=
  Fintype.ofEquiv (∀ i : Fin n, Finset.Icc 1 (2 * i.val + 1)) (equivPiIcc n).symm

/-! ### List conversion -/

/-- Convert a trapezoidal word `w : TrapezoidalWord n` into its underlying `List ℕ` of length
`n`. -/
def toList {n : ℕ} (w : TrapezoidalWord n) : List ℕ :=
  List.ofFn w

/-- Definitional expansion of `TrapezoidalWord.toList`. -/
theorem toList_def {n : ℕ} (w : TrapezoidalWord n) : w.toList = List.ofFn w :=
  rfl

@[simp, grind =]
theorem length_toList {n : ℕ} (w : TrapezoidalWord n) : w.toList.length = n :=
  List.length_ofFn

@[simp, grind =]
theorem getElem_toList {n : ℕ} (w : TrapezoidalWord n) (i : ℕ) (hi : i < w.toList.length) :
    w.toList[i] = w ⟨i, by rwa [length_toList] at hi⟩ :=
  List.getElem_ofFn hi

/-- `TrapezoidalWord.toList` is injective on trapezoidal words of fixed length `n`. -/
theorem toList_injective (n : ℕ) : Function.Injective (@toList n) := by
  intro w₁ w₂ h
  ext i
  have hi₁ : i.val < w₁.toList.length := by rw [length_toList]; exact i.isLt
  have hi₂ : i.val < w₂.toList.length := by rw [length_toList]; exact i.isLt
  have hget : w₁.toList[i.val]'hi₁ = w₂.toList[i.val]'hi₂ := by
    simp only [h]
  simpa only [getElem_toList, Fin.eta] using hget

/-- Construct a `TrapezoidalWord l.length` from a list `l : List ℕ` whose entries satisfy the
trapezoidal bounds. -/
def ofList (l : List ℕ) (h : ∀ i : Fin l.length, 1 ≤ l[i] ∧ l[i] ≤ 2 * i.val + 1) :
    TrapezoidalWord l.length :=
  mk (fun i ↦ l[i]) h

@[simp, grind =]
theorem ofList_apply (l : List ℕ) (h : ∀ i : Fin l.length, 1 ≤ l[i] ∧ l[i] ≤ 2 * i.val + 1)
    (i : Fin l.length) :
    ofList l h i = l[i] :=
  rfl

@[simp, grind =]
theorem toList_ofList (l : List ℕ) (h : ∀ i : Fin l.length, 1 ≤ l[i] ∧ l[i] ≤ 2 * i.val + 1) :
    (ofList l h).toList = l :=
  List.ofFn_getElem

/-! ### Prefix/suffix decomposition and step equivalence -/

/-- The initial prefix of length `n` of a trapezoidal word of length `n + 1`. -/
def init {n : ℕ} (w : TrapezoidalWord (n + 1)) : TrapezoidalWord n :=
  mk (Fin.init w) (isTrapezoidalWord_init w.property)

/-- The last entry of a trapezoidal word of length `n + 1`, valued in `Finset.Icc 1 (2 * n + 1)`.
-/
def last {n : ℕ} (w : TrapezoidalWord (n + 1)) : Finset.Icc 1 (2 * n + 1) :=
  ⟨w (Fin.last n), by simpa only [Fin.val_last] using w.mem_Icc (Fin.last n)⟩

/-- Append an entry `x ∈ Finset.Icc 1 (2 * n + 1)` to the end of a trapezoidal word of length `n`
to form a trapezoidal word of length `n + 1`. -/
def snoc {n : ℕ} (w : TrapezoidalWord n) (x : Finset.Icc 1 (2 * n + 1)) :
    TrapezoidalWord (n + 1) :=
  mk (Fin.snoc w x.val) (isTrapezoidalWord_snoc_iff.mpr ⟨w.property, Finset.mem_Icc.mp x.property⟩)

@[simp, grind =]
theorem init_apply {n : ℕ} (w : TrapezoidalWord (n + 1)) (i : Fin n) :
    w.init i = w i.castSucc :=
  rfl

@[simp, grind =]
theorem coe_last {n : ℕ} (w : TrapezoidalWord (n + 1)) : (w.last : ℕ) = w (Fin.last n) :=
  rfl

@[simp, grind =]
theorem snoc_castSucc {n : ℕ} (w : TrapezoidalWord n) (x : Finset.Icc 1 (2 * n + 1)) (i : Fin n) :
    w.snoc x i.castSucc = w i :=
  Fin.snoc_castSucc (α := fun _ ↦ ℕ) x.val (w : Fin n → ℕ) i

@[simp, grind =]
theorem snoc_last {n : ℕ} (w : TrapezoidalWord n) (x : Finset.Icc 1 (2 * n + 1)) :
    w.snoc x (Fin.last n) = x :=
  Fin.snoc_last (α := fun _ ↦ ℕ) x.val (w : Fin n → ℕ)

@[simp, grind =]
theorem init_snoc {n : ℕ} (w : TrapezoidalWord n) (x : Finset.Icc 1 (2 * n + 1)) :
    (w.snoc x).init = w :=
  ext fun i ↦ by rw [init_apply, snoc_castSucc]

@[simp, grind =]
theorem last_snoc {n : ℕ} (w : TrapezoidalWord n) (x : Finset.Icc 1 (2 * n + 1)) :
    (w.snoc x).last = x :=
  Subtype.ext (snoc_last w x)

@[simp, grind =]
theorem snoc_init_last {n : ℕ} (w : TrapezoidalWord (n + 1)) :
    w.init.snoc w.last = w :=
  ext fun i ↦
    Fin.lastCases (by rw [snoc_last, coe_last]) (fun j ↦ by rw [snoc_castSucc, init_apply]) i

@[simp, grind =]
theorem toList_snoc {n : ℕ} (w : TrapezoidalWord n) (x : Finset.Icc 1 (2 * n + 1)) :
    (w.snoc x).toList = w.toList ++ [x.val] := by
  rw [toList_def, List.ofFn_succ', List.concat_eq_append, toList_def]
  congr 1
  · exact congrArg List.ofFn (funext fun i ↦ snoc_castSucc w x i)
  · exact congrArg (fun a ↦ [a]) (snoc_last w x)

/-- Inductive step equivalence decomposing a trapezoidal word of length `n + 1` into its length-`n`
prefix `w.init` and its final letter `w.last ∈ Finset.Icc 1 (2 * n + 1)`. -/
def stepEquiv (n : ℕ) : TrapezoidalWord (n + 1) ≃ TrapezoidalWord n × Finset.Icc 1 (2 * n + 1) where
  toFun w := (w.init, w.last)
  invFun p := p.1.snoc p.2
  left_inv w := snoc_init_last w
  right_inv p := Prod.ext (init_snoc p.1 p.2) (last_snoc p.1 p.2)

@[simp, grind =]
theorem stepEquiv_apply {n : ℕ} (w : TrapezoidalWord (n + 1)) :
    stepEquiv n w = (w.init, w.last) :=
  rfl

@[simp, grind =]
theorem stepEquiv_symm_apply {n : ℕ} (p : TrapezoidalWord n × Finset.Icc 1 (2 * n + 1)) :
    (stepEquiv n).symm p = p.1.snoc p.2 :=
  rfl

end TrapezoidalWord

/-! ### Enumeration by products and odd double factorials -/

/-- **Product formula for trapezoidal words.** The number of trapezoidal words of length `n` is the
product $\prod_{i=0}^{n-1} (2 i + 1)$. -/
theorem card_trapezoidalWord_eq_prod (n : ℕ) :
    Fintype.card (TrapezoidalWord n) = ∏ i : Fin n, (2 * i.val + 1) := by
  rw [Fintype.card_congr (TrapezoidalWord.equivPiIcc n), Fintype.card_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Fintype.card_coe, Nat.card_Icc, Nat.add_sub_cancel]

/-- **Double-factorial enumeration of trapezoidal words.** For every `n : ℕ`, the number of
trapezoidal words of length `n` is the odd double factorial `(2 * n - 1)‼` (with `(2 * 0 - 1)‼ =
0‼ = 1`). -/
theorem card_trapezoidalWord (n : ℕ) : Fintype.card (TrapezoidalWord n) = (2 * n - 1)‼ := by
  induction n with
  | zero =>
    rw [Fintype.card_unique]
    rfl
  | succ k ih =>
    rw [Fintype.card_congr (TrapezoidalWord.stepEquiv k), Fintype.card_prod, ih, Fintype.card_coe,
      Nat.card_Icc, Nat.add_sub_cancel, mul_comm]
    have hsub : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rw [hsub, Nat.doubleFactorial_add_one]

/-- Concrete evaluation witness: there are `(2 * 3 - 1)‼ = 1 · 3 · 5 = 15` trapezoidal words of
length `3`. -/
theorem card_trapezoidalWord_three : Fintype.card (TrapezoidalWord 3) = 15 := by
  rw [card_trapezoidalWord]
  rfl

end
