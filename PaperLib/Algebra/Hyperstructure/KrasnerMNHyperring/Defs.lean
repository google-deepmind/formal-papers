module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Set.Lattice.Bounded
public import Mathlib.Data.Set.Lattice.Image
public import Mathlib.Logic.Function.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Data.List.OfFn

/-!
# Krasner $(m, n)$-Hyperrings: Core Definitions and Algebraic Calculus

This module establishes the foundational algebraic infrastructure for $n$-ary operations,
$m$-ary set-valued hyperoperations, canonical $m$-ary hypergroups, and commutative Krasner
$(m, n)$-hyperrings:

1. **N-ary operation and hyperoperation primitives (`NAry`)**: slot-insertion tuples
   (`NAry.twoSlot`, `NAry.oneSlot`, `NAry.powPrefix`), contiguous $(2k - 1)$-ary associativity
   slices (`NAry.hyperopAssocSlice`, `NAry.opAssocSlice`), left-iterated $(l(k - 1) + 1)$-ary
   operations and hyperoperations (`NAry.iterOp`, `NAry.iterHyperop`), and elementwise-to-setwise
   liftings (`NAry.opSet`, `NAry.hyperopSet`).
2. **Canonical $m$-ary hypergroups (`CanonicalNAryHypergroup`)**: commutative $m$-ary
   hyperaddition (`NAryHyperAdd`) for $m \ge 2$ with scalar additive identity $0$, unique
   negation $-x$, reversibility, binary shadow `CanonicalNAryHypergroup.haddTwo`, involutive
   negation, $-0 = 0$, and single-slot identity evaluation.
3. **Commutative Krasner $(m, n)$-hyperrings (`CommKrasnerMNHyperring`)**: associative,
   commutative, unital, zero-absorbing $n$-ary multiplication ($n \ge 2$) distributing over
   $m$-ary hyperaddition, binary multiplication shadow `CommKrasnerMNHyperring.mulTwo`, sign rules,
   distributivity over `haddTwo`, right-fold representations of `hmul` and `NAry.iterOp`, and
   multiplicative powers `CommKrasnerMNHyperring.mpow`.
4. **Discrete embeddings and non-vacuity (`DiscreteMN`)**: discrete $(m, n)$-hyperring lifts of
   commutative rings (for $m = 2$ unconditionally, and for general $m \ge 2$ under torsion-free
   or $(m - 1)$-regular addition, noting that finite-characteristic rings with $(m - 1) \cdot 1 = 0$
   fail scalar-zero uniqueness when $m \ge 3$) together with the non-vacuity witness
   `exists_commKrasnerMNHyperring`.

## Main declarations

- `NAry.twoSlot`, `NAry.oneSlot`, `NAry.powPrefix`, `NAry.hyperopAssocSlice`, `NAry.opAssocSlice`,
  `NAry.iterOp`, `NAry.iterHyperop`, `NAry.opSet`, `NAry.hyperopSet`: $n$-ary and $m$-ary
  tuple, associativity, iteration, and setwise lifting primitives.
- `NAryHyperAdd`, `CanonicalNAryHypergroup`, `CanonicalNAryHypergroup.haddTwo`: canonical $m$-ary
  hypergroups and their binary hyperaddition calculus.
- `CommKrasnerMNHyperring`, `CommKrasnerMNHyperring.mulTwo`, `CommKrasnerMNHyperring.mpow`:
  commutative Krasner $(m, n)$-hyperrings, binary multiplication, right-fold characterizations,
  and power calculus.
- `DiscreteMN`, `DiscreteMN.commKrasnerMNHyperring`, `exists_commKrasnerMNHyperring`: discrete
  commutative ring lift and nontriviality witness for all $m \ge 2$ and $n \ge 2$.

## References

* Mahdi Anbarloei, *On weakly S-primary hyyperideals*, arXiv:2408.01758 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

/-! ### Section 1: N-ary Operations, Hyperoperations, and Slice/Iterated Helpers -/

namespace NAry

section TupleHelpers
variable {A : Type*}

/-- Tuple of length `k` placing `x` at index `0`, `y` at index `1`, and `z` at all indices
`≥ 2`. -/
def twoSlot (k : ℕ) (x y z : A) : Fin k → A :=
  fun j ↦ if j.val = 0 then x else if j.val = 1 then y else z

/-- Definitional unfolding of `NAry.twoSlot`. -/
lemma twoSlot_def (k : ℕ) (x y z : A) :
    twoSlot k x y z = fun j ↦ if j.val = 0 then x else if j.val = 1 then y else z := rfl

/-- Pointwise evaluation of `NAry.twoSlot`. -/
lemma twoSlot_apply (k : ℕ) (x y z : A) (j : Fin k) :
    twoSlot k x y z j = if j.val = 0 then x else if j.val = 1 then y else z := rfl

/-- Evaluation of `NAry.twoSlot` at index `0`. -/
@[simp] lemma twoSlot_zero {k : ℕ} [NeZero k] (x y z : A) : twoSlot k x y z 0 = x := by
  simp [twoSlot]

/-- Evaluation of `NAry.twoSlot` at `⟨0, h0⟩`. -/
@[simp] lemma twoSlot_mk_zero {k : ℕ} (h0 : 0 < k) (x y z : A) :
    twoSlot k x y z ⟨0, h0⟩ = x := rfl

/-- Evaluation of `NAry.twoSlot` at index `1` when `2 ≤ k`. -/
@[simp] lemma twoSlot_one {k : ℕ} [NeZero k] (hk : 2 ≤ k) (x y z : A) :
    twoSlot k x y z 1 = y := by
  have hmod : 1 % k = 1 := Nat.mod_eq_of_lt hk
  simp [twoSlot, hmod]

/-- Evaluation of `NAry.twoSlot` at `⟨1, h1⟩`. -/
@[simp] lemma twoSlot_mk_one {k : ℕ} (h1 : 1 < k) (x y z : A) :
    twoSlot k x y z ⟨1, h1⟩ = y := rfl

/-- Evaluation of `NAry.twoSlot` at any index `j` with `2 ≤ j.val`. -/
@[simp] lemma twoSlot_of_two_le {k : ℕ} (x y z : A) {j : Fin k} (hj : 2 ≤ j.val) :
    twoSlot k x y z j = z := by
  have h0 : j.val ≠ 0 := by omega
  have h1 : j.val ≠ 1 := by omega
  simp [twoSlot, h0, h1]

/-- Evaluation of `NAry.twoSlot` at any index `j` with `j.val = 0`. -/
lemma twoSlot_of_val_eq_zero {k : ℕ} (x y z : A) {j : Fin k} (hj : j.val = 0) :
    twoSlot k x y z j = x := by
  simp [twoSlot, hj]

/-- Evaluation of `NAry.twoSlot` at any index `j` with `j.val = 1`. -/
lemma twoSlot_of_val_eq_one {k : ℕ} (x y z : A) {j : Fin k} (hj : j.val = 1) :
    twoSlot k x y z j = y := by
  simp [twoSlot, hj]

/-- Swapping indices `0` and `1` in `NAry.twoSlot k x y z` exchanges `x` and `y`. -/
lemma twoSlot_comp_swap {k : ℕ} (h0 : 0 < k) (h1 : 1 < k) (x y z : A) :
    twoSlot k y x z ∘ Equiv.swap ⟨0, h0⟩ ⟨1, h1⟩ = twoSlot k x y z := by
  ext j
  rcases eq_or_ne j ⟨0, h0⟩ with rfl | hj0
  · simp [twoSlot]
  · rcases eq_or_ne j ⟨1, h1⟩ with rfl | hj1
    · simp [twoSlot]
    · have hj0' : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
      have hj1' : j.val ≠ 1 := fun h ↦ hj1 (Fin.ext h)
      have hswap : Equiv.swap (⟨0, h0⟩ : Fin k) ⟨1, h1⟩ j = j :=
        Equiv.swap_apply_of_ne_of_ne hj0 hj1
      simp [Function.comp_apply, hswap, twoSlot, hj0', hj1']

/-- Tuple of length `k` placing `x` at index `0` and `z` at all indices `≥ 1`. -/
def oneSlot (k : ℕ) (x z : A) : Fin k → A :=
  fun j ↦ if j.val = 0 then x else z

/-- Definitional unfolding of `NAry.oneSlot`. -/
lemma oneSlot_def (k : ℕ) (x z : A) :
    oneSlot k x z = fun j ↦ if j.val = 0 then x else z := rfl

/-- Pointwise evaluation of `NAry.oneSlot`. -/
lemma oneSlot_apply (k : ℕ) (x z : A) (j : Fin k) :
    oneSlot k x z j = if j.val = 0 then x else z := rfl

/-- `NAry.twoSlot k x z z` coincides with `NAry.oneSlot k x z`. -/
@[simp] lemma twoSlot_eq_oneSlot (k : ℕ) (x z : A) :
    twoSlot k x z z = oneSlot k x z := by
  ext j; simp only [twoSlot, oneSlot]; split_ifs <;> rfl

/-- Evaluation of `NAry.oneSlot` at index `0`. -/
@[simp] lemma oneSlot_zero {k : ℕ} [NeZero k] (x z : A) : oneSlot k x z 0 = x := by
  simp [oneSlot]

/-- Evaluation of `NAry.oneSlot` at `⟨0, h0⟩`. -/
@[simp] lemma oneSlot_mk_zero {k : ℕ} (h0 : 0 < k) (x z : A) :
    oneSlot k x z ⟨0, h0⟩ = x := rfl

/-- Evaluation of `NAry.oneSlot` at any index `j` with `0 < j.val`. -/
@[simp] lemma oneSlot_of_pos {k : ℕ} (x z : A) {j : Fin k} (hj : 0 < j.val) :
    oneSlot k x z j = z := by
  have h0 : j.val ≠ 0 := by omega
  simp [oneSlot, h0]

/-- Evaluation of `NAry.oneSlot` at any index `j` with `j.val ≠ 0`. -/
lemma oneSlot_of_ne_zero {k : ℕ} (x z : A) {j : Fin k} (hj : j.val ≠ 0) :
    oneSlot k x z j = z := by
  simp [oneSlot, hj]

/-- Evaluation of `NAry.oneSlot` at index `1` when `2 ≤ k`. -/
@[simp] lemma oneSlot_one {k : ℕ} [NeZero k] (hk : 2 ≤ k) (x z : A) :
    oneSlot k x z 1 = z := by
  have h1 : (1 : Fin k).val = 1 := Nat.mod_eq_of_lt hk
  have hpos : 0 < (1 : Fin k).val := by omega
  exact oneSlot_of_pos x z hpos

/-- Evaluation of `NAry.oneSlot` at `⟨1, h1⟩`. -/
@[simp] lemma oneSlot_mk_one {k : ℕ} (h1 : 1 < k) (x z : A) :
    oneSlot k x z ⟨1, h1⟩ = z := rfl

/-- Tuple of length `k` placing `x` at the first `u` coordinates (`j.val < u`) and `z`
thereafter. -/
def powPrefix (k : ℕ) (x z : A) (u : ℕ) : Fin k → A :=
  fun j ↦ if j.val < u then x else z

/-- Definitional unfolding of `NAry.powPrefix`. -/
lemma powPrefix_def (k : ℕ) (x z : A) (u : ℕ) :
    powPrefix k x z u = fun j ↦ if j.val < u then x else z := rfl

/-- Pointwise evaluation of `NAry.powPrefix`. -/
lemma powPrefix_apply (k : ℕ) (x z : A) (u : ℕ) (j : Fin k) :
    powPrefix k x z u j = if j.val < u then x else z := rfl

/-- Zero-length prefix `NAry.powPrefix k x z 0` is the constant tuple `fun _ ↦ z`. -/
@[simp] lemma powPrefix_zero (k : ℕ) (x z : A) : powPrefix k x z 0 = fun _ ↦ z := by
  ext j; simp [powPrefix]

/-- Unit-length prefix `NAry.powPrefix k x z 1` equals `NAry.oneSlot k x z`. -/
@[simp] lemma powPrefix_one (k : ℕ) (x z : A) : powPrefix k x z 1 = oneSlot k x z := by
  ext j
  have hlt : j.val < 1 ↔ j.val = 0 := by omega
  simp [powPrefix, oneSlot, hlt]

/-- Length-two prefix `NAry.powPrefix k x z 2` equals `NAry.twoSlot k x x z`. -/
@[simp] lemma powPrefix_two (k : ℕ) (x z : A) : powPrefix k x z 2 = twoSlot k x x z := by
  ext j; simp only [powPrefix, twoSlot]
  split_ifs <;> first | rfl | omega

/-- Evaluation of `NAry.powPrefix` inside the prefix (`j.val < u`). -/
lemma powPrefix_of_lt {k : ℕ} (x z : A) {u : ℕ} {j : Fin k} (hj : j.val < u) :
    powPrefix k x z u j = x := by
  simp [powPrefix, hj]

/-- Evaluation of `NAry.powPrefix` outside the prefix (`u ≤ j.val`). -/
lemma powPrefix_of_le_val {k : ℕ} (x z : A) {u : ℕ} {j : Fin k} (hj : u ≤ j.val) :
    powPrefix k x z u j = z := by
  have hnot : ¬ j.val < u := by omega
  simp [powPrefix, hnot]

/-- Full-length prefix `NAry.powPrefix k x z u` with `k ≤ u` is the constant tuple `fun _ ↦ x`. -/
lemma powPrefix_of_le {k u : ℕ} (hk : k ≤ u) (x z : A) :
    powPrefix k x z u = fun _ ↦ x := by
  ext j; exact powPrefix_of_lt x z (lt_of_lt_of_le j.isLt hk)

/-- Advancing `NAry.powPrefix` from `u` to `u + 1` updates coordinate `u` to `x`. -/
lemma powPrefix_succ (k : ℕ) (x z : A) (u : ℕ) (hu : u < k) :
    powPrefix k x z (u + 1) = Function.update (powPrefix k x z u) ⟨u, hu⟩ x := by
  ext j
  rcases eq_or_ne j ⟨u, hu⟩ with rfl | hj
  · simp [powPrefix]
  · have hne : j.val ≠ u := fun h ↦ hj (Fin.ext h)
    have hlt : j.val < u + 1 ↔ j.val < u := by omega
    simp [powPrefix, hj, hlt]

end TupleHelpers

section AssocAndIter
variable {A : Type*}

/-- Contiguous `i`-th slice evaluation of an `m`-ary hyperoperation `f` on a `(2 * m - 1)`-tuple:
`⋃ y ∈ f(v_i, ..., v_{i+m-1}), f(v_0, ..., v_{i-1}, y, v_{i+m}, ..., v_{2m-2})`. -/
def hyperopAssocSlice {m : ℕ} (i : Fin m) (f : (Fin m → A) → Set A)
    (v : Fin (2 * m - 1) → A) : Set A :=
  ⋃ y ∈ f (fun k : Fin m ↦ v ⟨i.val + k.val, by omega⟩),
    f (fun k : Fin m ↦
      if k.val < i.val then v ⟨k.val, by omega⟩
      else if k.val = i.val then y
      else v ⟨k.val + m - 1, by omega⟩)

/-- Definitional unfolding of `NAry.hyperopAssocSlice`. -/
lemma hyperopAssocSlice_def {m : ℕ} (i : Fin m) (f : (Fin m → A) → Set A)
    (v : Fin (2 * m - 1) → A) :
    hyperopAssocSlice i f v =
      ⋃ y ∈ f (fun k : Fin m ↦ v ⟨i.val + k.val, by omega⟩),
        f (fun k : Fin m ↦
          if k.val < i.val then v ⟨k.val, by omega⟩
          else if k.val = i.val then y
          else v ⟨k.val + m - 1, by omega⟩) := rfl

/-- Membership characterization for `NAry.hyperopAssocSlice`. -/
@[simp, grind =] lemma mem_hyperopAssocSlice_iff {m : ℕ} (i : Fin m)
    (f : (Fin m → A) → Set A) (v : Fin (2 * m - 1) → A) (z : A) :
    z ∈ hyperopAssocSlice i f v ↔
      ∃ y ∈ f (fun k : Fin m ↦ v ⟨i.val + k.val, by omega⟩),
        z ∈ f (fun k : Fin m ↦
          if k.val < i.val then v ⟨k.val, by omega⟩
          else if k.val = i.val then y
          else v ⟨k.val + m - 1, by omega⟩) := by
  simp [hyperopAssocSlice_def]

/-- Contiguous `i`-th slice evaluation of an `n`-ary operation `g` on a `(2 * n - 1)`-tuple:
`g(v_0, ..., v_{i-1}, g(v_i, ..., v_{i+n-1}), v_{i+n}, ..., v_{2n-2})`. -/
def opAssocSlice {n : ℕ} (i : Fin n) (g : (Fin n → A) → A)
    (v : Fin (2 * n - 1) → A) : A :=
  g (fun k : Fin n ↦
    if k.val < i.val then v ⟨k.val, by omega⟩
    else if k.val = i.val then g (fun r : Fin n ↦ v ⟨i.val + r.val, by omega⟩)
    else v ⟨k.val + n - 1, by omega⟩)

/-- Definitional unfolding of `NAry.opAssocSlice`. -/
lemma opAssocSlice_def {n : ℕ} (i : Fin n) (g : (Fin n → A) → A)
    (v : Fin (2 * n - 1) → A) :
    opAssocSlice i g v =
      g (fun k : Fin n ↦
        if k.val < i.val then v ⟨k.val, by omega⟩
        else if k.val = i.val then g (fun r : Fin n ↦ v ⟨i.val + r.val, by omega⟩)
        else v ⟨k.val + n - 1, by omega⟩) := rfl

/-- Left-iterated `(l * (n - 1) + 1)`-ary operation induced by an `n`-ary operation `g`
(`2 ≤ n`). -/
def iterOp {n : ℕ} (hn : 2 ≤ n) (g : (Fin n → A) → A) :
    (l : ℕ) → (Fin (l * (n - 1) + 1) → A) → A
  | 0, v => v ⟨0, by omega⟩
  | l + 1, v =>
      have hmul : (l + 1) * (n - 1) = l * (n - 1) + (n - 1) := Nat.succ_mul l (n - 1)
      g (fun j : Fin n ↦
        if j.val = 0 then
          iterOp hn g l (fun k ↦ v ⟨k.val, by omega⟩)
        else v ⟨l * (n - 1) + j.val, by omega⟩)

/-- Base case (`l = 0`) of `NAry.iterOp`. -/
@[simp] lemma iterOp_zero {n : ℕ} (hn : 2 ≤ n) (g : (Fin n → A) → A)
    (v : Fin (0 * (n - 1) + 1) → A) :
    iterOp hn g 0 v = v ⟨0, by omega⟩ := rfl

/-- Inductive step (`l + 1`) of `NAry.iterOp`. -/
lemma iterOp_succ {n : ℕ} (hn : 2 ≤ n) (g : (Fin n → A) → A)
    (l : ℕ) (v : Fin ((l + 1) * (n - 1) + 1) → A) :
    iterOp hn g (l + 1) v =
      g (fun j : Fin n ↦
        if j.val = 0 then
          iterOp hn g l (fun k ↦ v ⟨k.val, by
            have hmul : (l + 1) * (n - 1) = l * (n - 1) + (n - 1) := Nat.succ_mul l (n - 1)
            omega⟩)
        else v ⟨l * (n - 1) + j.val, by
          have hmul : (l + 1) * (n - 1) = l * (n - 1) + (n - 1) := Nat.succ_mul l (n - 1)
          omega⟩) := rfl

/-- Left-iterated `(l * (m - 1) + 1)`-ary hyperoperation induced by an `m`-ary hyperoperation `f`
(`2 ≤ m`). -/
def iterHyperop {m : ℕ} (hm : 2 ≤ m) (f : (Fin m → A) → Set A) :
    (l : ℕ) → (Fin (l * (m - 1) + 1) → A) → Set A
  | 0, v => {v ⟨0, by omega⟩}
  | l + 1, v =>
      have hmul : (l + 1) * (m - 1) = l * (m - 1) + (m - 1) := Nat.succ_mul l (m - 1)
      ⋃ y ∈ iterHyperop hm f l (fun k ↦ v ⟨k.val, by omega⟩),
        f (fun j : Fin m ↦
          if j.val = 0 then y
          else v ⟨l * (m - 1) + j.val, by omega⟩)

/-- Base case (`l = 0`) of `NAry.iterHyperop`. -/
@[simp] lemma iterHyperop_zero {m : ℕ} (hm : 2 ≤ m) (f : (Fin m → A) → Set A)
    (v : Fin (0 * (m - 1) + 1) → A) :
    iterHyperop hm f 0 v = {v ⟨0, by omega⟩} := rfl

/-- Inductive step (`l + 1`) of `NAry.iterHyperop`. -/
lemma iterHyperop_succ {m : ℕ} (hm : 2 ≤ m) (f : (Fin m → A) → Set A)
    (l : ℕ) (v : Fin ((l + 1) * (m - 1) + 1) → A) :
    iterHyperop hm f (l + 1) v =
      ⋃ y ∈ iterHyperop hm f l (fun k ↦ v ⟨k.val, by
        have hmul : (l + 1) * (m - 1) = l * (m - 1) + (m - 1) := Nat.succ_mul l (m - 1)
        omega⟩),
        f (fun j : Fin m ↦
          if j.val = 0 then y
          else v ⟨l * (m - 1) + j.val, by
            have hmul : (l + 1) * (m - 1) = l * (m - 1) + (m - 1) := Nat.succ_mul l (m - 1)
            omega⟩) := rfl

end AssocAndIter

section SetLiftings
variable {A : Type*}

/-- Elementwise-to-setwise lifting `{g v | ∀ i, v i ∈ S i}` of an `n`-ary operation `g`. -/
def opSet {n : ℕ} (g : (Fin n → A) → A) (S : Fin n → Set A) : Set A :=
  {y | ∃ v : Fin n → A, (∀ i, v i ∈ S i) ∧ g v = y}

/-- Definitional unfolding of `NAry.opSet`. -/
lemma opSet_def {n : ℕ} (g : (Fin n → A) → A) (S : Fin n → Set A) :
    opSet g S = {y | ∃ v : Fin n → A, (∀ i, v i ∈ S i) ∧ g v = y} := rfl

/-- Membership characterization for `NAry.opSet`. -/
@[simp, grind =] lemma mem_opSet_iff {n : ℕ} (g : (Fin n → A) → A) (S : Fin n → Set A) (y : A) :
    y ∈ opSet g S ↔ ∃ v : Fin n → A, (∀ i, v i ∈ S i) ∧ g v = y := Iff.rfl

/-- Setwise lifting of an `n`-ary operation on singleton sets `{v i}` reduces to `{g v}`. -/
@[simp] lemma opSet_singleton {n : ℕ} (g : (Fin n → A) → A) (v : Fin n → A) :
    opSet g (fun i ↦ {v i}) = {g v} := by
  ext y; simp only [mem_opSet_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨w, hw, hy⟩ ↦ ?_, fun hy ↦ ⟨v, fun _ ↦ rfl, hy.symm⟩⟩
  have hwv : w = v := funext hw
  exact hwv ▸ hy.symm

/-- Elementwise-to-setwise lifting `⋃ v ∈ Π i, S i, f v` of an `m`-ary hyperoperation `f`. -/
def hyperopSet {m : ℕ} (f : (Fin m → A) → Set A) (S : Fin m → Set A) : Set A :=
  ⋃ (v : Fin m → A) (_ : ∀ i, v i ∈ S i), f v

/-- Definitional unfolding of `NAry.hyperopSet`. -/
lemma hyperopSet_def {m : ℕ} (f : (Fin m → A) → Set A) (S : Fin m → Set A) :
    hyperopSet f S = ⋃ (v : Fin m → A) (_ : ∀ i, v i ∈ S i), f v := rfl

/-- Membership characterization for `NAry.hyperopSet`. -/
@[simp, grind =] lemma mem_hyperopSet_iff {m : ℕ} (f : (Fin m → A) → Set A)
    (S : Fin m → Set A) (y : A) :
    y ∈ hyperopSet f S ↔ ∃ v : Fin m → A, (∀ i, v i ∈ S i) ∧ y ∈ f v := by
  simp [hyperopSet]

/-- Setwise lifting of an `m`-ary hyperoperation on singleton sets `{v i}` reduces to `f v`. -/
@[simp] lemma hyperopSet_singleton {m : ℕ} (f : (Fin m → A) → Set A) (v : Fin m → A) :
    hyperopSet f (fun i ↦ {v i}) = f v := by
  ext y; simp only [mem_hyperopSet_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨w, hw, hy⟩ ↦ (funext hw : w = v) ▸ hy, fun hy ↦ ⟨v, fun _ ↦ rfl, hy⟩⟩

end SetLiftings

end NAry

/-! ### Section 2: Canonical $m$-ary Hypergroups (`CanonicalNAryHypergroup`) -/

/-- Typeclass equipping a carrier `A` with an `m`-ary set-valued hyperaddition
`(Fin m → A) → Set A`. -/
class NAryHyperAdd (A : Type*) (m : outParam ℕ) where
  /-- The `m`-ary set-valued hyperaddition on `A`. -/
  hadd : (Fin m → A) → Set A

/-- A canonical `m`-ary hypergroup (`2 ≤ m`): a commutative, associative, nonempty `m`-ary
hyperaddition with unique scalar zero `0`, unique negation `-x`, and reversibility. -/
class CanonicalNAryHypergroup (A : Type*) (m : outParam ℕ) extends
    NAryHyperAdd A m, Zero A, Neg A where
  /-- Arity lower bound `2 ≤ m`. -/
  two_le_add : 2 ≤ m
  /-- Every `m`-ary hypersum is nonempty. -/
  hadd_nonempty : ∀ v : Fin m → A, (hadd v).Nonempty
  /-- General `m`-ary associativity across all contiguous slices `i < j` in `Fin m`. -/
  hadd_assoc : ∀ (i j : Fin m), i < j → ∀ v : Fin (2 * m - 1) → A,
    NAry.hyperopAssocSlice i hadd v = NAry.hyperopAssocSlice j hadd v
  /-- Full permutation symmetry of `m`-ary hyperaddition. -/
  hadd_comm : ∀ (σ : Equiv.Perm (Fin m)) (v : Fin m → A), hadd (v ∘ σ) = hadd v
  /-- Scalar zero identity law `hadd (x, 0, ..., 0) = {x}`. -/
  hadd_zero : ∀ x : A, hadd (NAry.oneSlot m x 0) = {x}
  /-- Uniqueness of the scalar zero identity. -/
  zero_unique : ∀ e : A, (∀ x : A, hadd (NAry.oneSlot m x e) = {x}) → e = 0
  /-- Existence of additive inverses: `0 ∈ hadd (x, -x, 0, ..., 0)`. -/
  zero_mem_hadd_neg : ∀ x : A, (0 : A) ∈ hadd (NAry.twoSlot m x (-x) 0)
  /-- Uniqueness of additive inverses: `0 ∈ hadd (x, y, 0, ..., 0) → y = -x`. -/
  neg_unique : ∀ x y : A, (0 : A) ∈ hadd (NAry.twoSlot m x y 0) → y = -x
  /-- Reversibility of `m`-ary hyperaddition under negation. -/
  hadd_rev : ∀ {x : A} {v : Fin m → A}, x ∈ hadd v →
    ∀ i : Fin m, v i ∈ hadd (Function.update (fun j ↦ -v j) i x)

namespace CanonicalNAryHypergroup
open NAryHyperAdd

section Calculus
variable {A : Type*} {m : ℕ} [CanonicalNAryHypergroup A m]

/-- Binary hyperaddition shadow `x + y := hadd (x, y, 0, ..., 0)` induced by an `m`-ary
canonical hypergroup. -/
def haddTwo (x y : A) : Set A := hadd (NAry.twoSlot m x y 0)

/-- Definitional unfolding of `CanonicalNAryHypergroup.haddTwo`. -/
lemma haddTwo_def (x y : A) : haddTwo x y = hadd (NAry.twoSlot m x y 0) := rfl

/-- Binary hyperaddition `haddTwo x y` is nonempty for all `x, y : A`. -/
theorem haddTwo_nonempty (x y : A) : (haddTwo x y).Nonempty :=
  hadd_nonempty (NAry.twoSlot m x y 0)

/-- Commutativity of the binary hyperaddition shadow `haddTwo x y = haddTwo y x`. -/
theorem haddTwo_comm (x y : A) : haddTwo x y = haddTwo y x := by
  have hm : 2 ≤ m := two_le_add A
  have h0 : 0 < m := by omega
  have h1 : 1 < m := by omega
  rw [haddTwo_def, haddTwo_def, ← NAry.twoSlot_comp_swap h0 h1 x y 0]
  exact hadd_comm (Equiv.swap ⟨0, h0⟩ ⟨1, h1⟩) (NAry.twoSlot m y x 0)

/-- Right identity law for the binary hyperaddition shadow: `haddTwo x 0 = {x}`. -/
@[simp] theorem haddTwo_zero (x : A) : haddTwo x 0 = {x} := by
  rw [haddTwo_def, NAry.twoSlot_eq_oneSlot]
  exact hadd_zero x

/-- Left identity law for the binary hyperaddition shadow: `haddTwo 0 x = {x}`. -/
@[simp] theorem zero_haddTwo (x : A) : haddTwo 0 x = {x} := by
  rw [haddTwo_comm, haddTwo_zero]

/-- For every `x : A`, `0 ∈ haddTwo x (-x)`. -/
theorem zero_mem_haddTwo_neg (x : A) : (0 : A) ∈ haddTwo x (-x) :=
  zero_mem_hadd_neg x

/-- Uniqueness of additive inverses: `0 ∈ haddTwo x y ↔ y = -x`. -/
@[simp, grind =] theorem zero_mem_haddTwo_iff {x y : A} : (0 : A) ∈ haddTwo x y ↔ y = -x :=
  ⟨neg_unique x y, fun h ↦ h ▸ zero_mem_haddTwo_neg x⟩

/-- Uniqueness of additive inverses on the left: `0 ∈ haddTwo x y ↔ x = -y`. -/
theorem zero_mem_haddTwo_iff_left {x y : A} : (0 : A) ∈ haddTwo x y ↔ x = -y := by
  rw [haddTwo_comm, zero_mem_haddTwo_iff]

/-- The additive inverse of `0` in a canonical `m`-ary hypergroup is `0`. -/
@[simp, grind =] theorem neg_zero : -(0 : A) = 0 :=
  (zero_mem_haddTwo_iff.mp (by simp : (0 : A) ∈ haddTwo (0 : A) 0)).symm

/-- Negation in a canonical `m`-ary hypergroup is involutive (`-(-x) = x`). -/
@[simp, grind =] theorem neg_neg (x : A) : -(-x) = x :=
  (zero_mem_haddTwo_iff.mp (zero_mem_haddTwo_iff_left.mpr rfl)).symm

/-- Placing `x` at any single coordinate `i : Fin m` and `0` elsewhere yields `{x}`. -/
theorem hadd_single_zero (i : Fin m) (x : A) :
    hadd (Function.update (fun _ ↦ (0 : A)) i x) = {x} := by
  have hm : 2 ≤ m := two_le_add A
  let i₀ : Fin m := ⟨0, by omega⟩
  have hcomp : Function.update (fun _ ↦ (0 : A)) i x =
      NAry.oneSlot m x 0 ∘ Equiv.swap i i₀ := by
    ext j
    rcases eq_or_ne j i with rfl | hji
    · simp [i₀, NAry.oneSlot]
    · have hne : Equiv.swap i i₀ j ≠ i₀ := by
        intro h
        exact hji ((Equiv.swap i i₀).injective (h.trans (Equiv.swap_apply_left i i₀).symm))
      have hval : (Equiv.swap i i₀ j).val ≠ 0 := fun h ↦ hne (Fin.ext h)
      simp [Function.comp_apply, hji, NAry.oneSlot, hval]
  rw [hcomp, hadd_comm (Equiv.swap i i₀) (NAry.oneSlot m x 0), hadd_zero]

/-- Reversibility for the binary hyperaddition shadow: `z ∈ haddTwo x y` implies
`x ∈ haddTwo z (-y)` and `y ∈ haddTwo z (-x)`. -/
theorem haddTwo_rev {x y z : A} (hz : z ∈ haddTwo x y) :
    x ∈ haddTwo z (-y) ∧ y ∈ haddTwo z (-x) := by
  have hm : 2 ≤ m := two_le_add A
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  have hrev := hadd_rev hz
  have h0 : Function.update (fun j ↦ -NAry.twoSlot m x y 0 j) i₀ z =
      NAry.twoSlot m z (-y) 0 := by
    ext j
    rcases eq_or_ne j i₀ with rfl | hj0
    · simp [i₀, NAry.twoSlot]
    · rcases eq_or_ne j i₁ with rfl | hj1
      · simp [i₁, NAry.twoSlot, hj0]
      · have hj0' : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
        have hj1' : j.val ≠ 1 := fun h ↦ hj1 (Fin.ext h)
        simp [hj0, hj0', hj1', NAry.twoSlot, neg_zero]
  have h1 : Function.update (fun j ↦ -NAry.twoSlot m x y 0 j) i₁ z =
      NAry.twoSlot m (-x) z 0 := by
    ext j
    rcases eq_or_ne j i₁ with rfl | hj1
    · simp [i₁, NAry.twoSlot]
    · rcases eq_or_ne j i₀ with rfl | hj0
      · simp [i₀, hj1, NAry.twoSlot]
      · have hj0' : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
        have hj1' : j.val ≠ 1 := fun h ↦ hj1 (Fin.ext h)
        simp [hj1, hj0', hj1', NAry.twoSlot, neg_zero]
  refine ⟨?_, ?_⟩
  · have hx := hrev i₀
    have hvi₀ : NAry.twoSlot m x y 0 i₀ = x := rfl
    rwa [hvi₀, h0] at hx
  · have hy := hrev i₁
    have hvi₁ : NAry.twoSlot m x y 0 i₁ = y := rfl
    rw [hvi₁, h1] at hy
    rwa [haddTwo_comm]

/-- Reversibility equivalence for `haddTwo`: `z ∈ haddTwo x y ↔ x ∈ haddTwo z (-y)`. -/
theorem mem_haddTwo_rev_iff {x y z : A} : z ∈ haddTwo x y ↔ x ∈ haddTwo z (-y) :=
  ⟨fun h ↦ (haddTwo_rev h).1, fun h ↦ by simpa only [neg_neg] using (haddTwo_rev h).1⟩

private lemma neg_mem_haddTwo_imp {x y z : A} (h : -z ∈ haddTwo (-x) (-y)) :
    z ∈ haddTwo x y := by
  have h1 : -x ∈ haddTwo y (-z) := by
    have h1' := (haddTwo_rev h).1
    rwa [neg_neg, haddTwo_comm] at h1'
  have h2 : y ∈ haddTwo z (-x) := by
    have h2' := (haddTwo_rev h1).1
    rwa [neg_neg, haddTwo_comm] at h2'
  have h3 := (haddTwo_rev h2).1
  rwa [neg_neg, haddTwo_comm] at h3

/-- Negation compatibility with `haddTwo`: `-z ∈ haddTwo (-x) (-y) ↔ z ∈ haddTwo x y`. -/
theorem neg_mem_haddTwo_iff {x y z : A} : -z ∈ haddTwo (-x) (-y) ↔ z ∈ haddTwo x y :=
  ⟨neg_mem_haddTwo_imp, fun h ↦ neg_mem_haddTwo_imp (by simpa only [neg_neg] using h)⟩

end Calculus

end CanonicalNAryHypergroup

/-! ### Section 3: Commutative Krasner $(m, n)$-Hyperrings (`CommKrasnerMNHyperring`) -/

/-- A commutative Krasner `(m, n)`-hyperring (`2 ≤ m`, `2 ≤ n`): a canonical `m`-ary additive
hypergroup equipped with a single-valued, associative, commutative, unital, zero-absorbing
`n`-ary multiplication `hmul` distributing over `m`-ary hyperaddition. -/
class CommKrasnerMNHyperring (A : Type*) (m n : outParam ℕ) extends
    CanonicalNAryHypergroup A m, One A where
  /-- Arity lower bound `2 ≤ n` for multiplication. -/
  two_le_mul : 2 ≤ n
  /-- The single-valued `n`-ary multiplication on `A`. -/
  hmul : (Fin n → A) → A
  /-- General `n`-ary associativity across all contiguous slices `i < j` in `Fin n`. -/
  hmul_assoc : ∀ (i j : Fin n), i < j → ∀ v : Fin (2 * n - 1) → A,
    NAry.opAssocSlice i hmul v = NAry.opAssocSlice j hmul v
  /-- Full permutation symmetry of `n`-ary multiplication. -/
  hmul_comm : ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → A), hmul (v ∘ σ) = hmul v
  /-- Scalar multiplicative identity law `hmul (x, 1, ..., 1) = x`. -/
  hmul_one : ∀ x : A, hmul (NAry.oneSlot n x 1) = x
  /-- Multiplicative zero absorption: if any factor is `0`, the `n`-ary product is `0`. -/
  hmul_zero : ∀ v : Fin n → A, (∃ i : Fin n, v i = 0) → hmul v = 0
  /-- Distributivity of `n`-ary multiplication in any slot `i` over `m`-ary hyperaddition. -/
  hmul_hadd : ∀ (i : Fin n) (a : Fin n → A) (x : Fin m → A),
    (fun u ↦ hmul (Function.update a i u)) '' NAryHyperAdd.hadd x =
      NAryHyperAdd.hadd (fun k : Fin m ↦ hmul (Function.update a i (x k)))

namespace CommKrasnerMNHyperring
open CanonicalNAryHypergroup NAryHyperAdd

section Calculus
variable {A : Type*} {m n : ℕ} [CommKrasnerMNHyperring A m n]

/-- Binary multiplication shadow `mulTwo x y := hmul (x, y, 1, ..., 1)` induced by an `n`-ary
multiplication. -/
def mulTwo (x y : A) : A := hmul (NAry.twoSlot n x y 1)

/-- Definitional unfolding of `CommKrasnerMNHyperring.mulTwo`. -/
lemma mulTwo_def (x y : A) : mulTwo x y = hmul (NAry.twoSlot n x y 1) := rfl

/-- Commutativity of the binary multiplication shadow `mulTwo x y = mulTwo y x`. -/
theorem mulTwo_comm (x y : A) : mulTwo x y = mulTwo y x := by
  have hn : 2 ≤ n := two_le_mul A
  have h0 : 0 < n := by omega
  have h1 : 1 < n := by omega
  rw [mulTwo_def, mulTwo_def, ← NAry.twoSlot_comp_swap h0 h1 x y 1]
  exact hmul_comm (Equiv.swap ⟨0, h0⟩ ⟨1, h1⟩) (NAry.twoSlot n y x 1)

/-- Right multiplicative identity law: `mulTwo x 1 = x`. -/
@[simp] theorem mulTwo_one (x : A) : mulTwo x 1 = x := by
  rw [mulTwo_def, NAry.twoSlot_eq_oneSlot]
  exact hmul_one x

/-- Left multiplicative identity law: `mulTwo 1 x = x`. -/
@[simp] theorem one_mulTwo (x : A) : mulTwo 1 x = x := by
  rw [mulTwo_comm, mulTwo_one]

/-- Right multiplicative zero absorption: `mulTwo x 0 = 0`. -/
@[simp] theorem mulTwo_zero (x : A) : mulTwo x 0 = 0 := by
  have hn : 2 ≤ n := two_le_mul A
  exact hmul_zero (NAry.twoSlot n x 0 1) ⟨⟨1, by omega⟩, rfl⟩

/-- Left multiplicative zero absorption: `mulTwo 0 x = 0`. -/
@[simp] theorem zero_mulTwo (x : A) : mulTwo 0 x = 0 := by
  rw [mulTwo_comm, mulTwo_zero]

/-- Associativity of the binary multiplication shadow:
`mulTwo (mulTwo x y) z = mulTwo x (mulTwo y z)`. -/
theorem mulTwo_assoc (x y z : A) : mulTwo (mulTwo x y) z = mulTwo x (mulTwo y z) := by
  have hn : 2 ≤ n := two_le_mul A
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let v : Fin (2 * n - 1) → A := fun t ↦
    if t.val = 0 then x else if t.val = 1 then y else if t.val = n then z else 1
  have hassoc := hmul_assoc i₀ i₁ (by simp [i₀, i₁]) v
  have hinner0 : (fun r : Fin n ↦ v ⟨i₀.val + r.val, by omega⟩) =
      NAry.twoSlot n x y 1 := by
    ext r
    have hrn : r.val ≠ n := by omega
    simp only [i₀, Nat.zero_add, v, NAry.twoSlot]
    split_ifs <;> rfl
  have houter0 : NAry.opAssocSlice i₀ hmul v = mulTwo (mulTwo x y) z := by
    rw [NAry.opAssocSlice_def]
    have h0 : (fun k : Fin n ↦
        if k.val < i₀.val then v ⟨k.val, by omega⟩
        else if k.val = i₀.val then
          hmul (fun r : Fin n ↦ v ⟨i₀.val + r.val, by omega⟩)
        else v ⟨k.val + n - 1, by omega⟩) =
        NAry.twoSlot n (mulTwo x y) z 1 := by
      ext k
      dsimp only [i₀]
      split_ifs with hlt heq
      · exfalso; omega
      · rw [hinner0, ← mulTwo_def]
        have hk0 : k.val = 0 := heq
        simp [NAry.twoSlot, hk0]
      · have hk0 : k.val ≠ 0 := heq
        dsimp only [v, NAry.twoSlot]
        split_ifs <;> first | rfl | omega
    rw [h0]
    rfl
  have hinner1 : hmul (fun r : Fin n ↦ v ⟨i₁.val + r.val, by omega⟩) =
      mulTwo y z := by
    let in1 : Fin n := ⟨n - 1, by omega⟩
    let τ : Equiv.Perm (Fin n) := Equiv.swap i₁ in1
    have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
    have hi0n : i₀ ≠ in1 := by simp [i₀, in1, Fin.ext_iff]; omega
    have hcomp : NAry.twoSlot n y z 1 ∘ τ =
        fun r : Fin n ↦ v ⟨i₁.val + r.val, by omega⟩ := by
      ext r
      rcases eq_or_ne r i₀ with rfl | hr0
      · have hτ : τ i₀ = i₀ := Equiv.swap_apply_of_ne_of_ne hi01 hi0n
        simp only [Function.comp_apply, hτ, i₀, i₁, v, Nat.add_zero, one_ne_zero, ↓reduceIte,
          NAry.twoSlot]
      · rcases eq_or_ne r in1 with rfl | hrn
        · have hτ : τ in1 = i₁ := Equiv.swap_apply_right i₁ in1
          have h1n : 1 + (n - 1) = n := by omega
          have hn0 : n ≠ 0 := by omega
          have hn1 : n ≠ 1 := by omega
          simp only [Function.comp_apply, hτ, i₁, in1, v, h1n, hn0, hn1, ↓reduceIte,
            NAry.twoSlot, one_ne_zero]
        · have hτ0 : (τ r).val ≠ 0 := by
            intro h
            have h0 : τ r = i₀ := Fin.ext h
            have hi0 : τ i₀ = i₀ := Equiv.swap_apply_of_ne_of_ne hi01 hi0n
            exact hr0 (τ.injective (h0.trans hi0.symm))
          have hτ1 : (τ r).val ≠ 1 := by
            intro h
            have h1 : τ r = i₁ := Fin.ext h
            exact hrn (τ.injective (h1.trans (Equiv.swap_apply_right i₁ in1).symm))
          have hr0' : r.val ≠ 0 := fun h ↦ hr0 (Fin.ext h)
          have hrn' : r.val ≠ n - 1 := fun h ↦ hrn (Fin.ext h)
          have h1r0 : 1 + r.val ≠ 0 := by omega
          have h1r1 : 1 + r.val ≠ 1 := by omega
          have h1rn : 1 + r.val ≠ n := by omega
          simp only [Function.comp_apply, NAry.twoSlot, hτ0, ↓reduceIte, hτ1, i₁, v, h1r0, h1r1,
            h1rn]
    rw [← hcomp, hmul_comm τ (NAry.twoSlot n y z 1), mulTwo_def]
  have houter1 : NAry.opAssocSlice i₁ hmul v = mulTwo x (mulTwo y z) := by
    rw [NAry.opAssocSlice_def]
    have h1 : (fun k : Fin n ↦
        if k.val < i₁.val then v ⟨k.val, by omega⟩
        else if k.val = i₁.val then
          hmul (fun r : Fin n ↦ v ⟨i₁.val + r.val, by omega⟩)
        else v ⟨k.val + n - 1, by omega⟩) =
        NAry.twoSlot n x (mulTwo y z) 1 := by
      ext k
      dsimp only [i₁]
      split_ifs with hlt heq
      · dsimp only [v, NAry.twoSlot]
        split_ifs <;> first | rfl | omega
      · rw [hinner1]
        have hk1 : k.val = 1 := heq
        simp [NAry.twoSlot, hk1]
      · dsimp only [v, NAry.twoSlot]
        split_ifs <;> first | rfl | omega
    rw [h1]
    rfl
  rw [← houter0, ← houter1, hassoc]

/-- Left distributivity of `mulTwo x` over `haddTwo y z`:
`(mulTwo x ·) '' haddTwo y z = haddTwo (mulTwo x y) (mulTwo x z)`. -/
theorem mulTwo_haddTwo (x y z : A) :
    (mulTwo x ·) '' haddTwo y z = haddTwo (mulTwo x y) (mulTwo x z) := by
  have hn : 2 ≤ n := two_le_mul A
  let i₁ : Fin n := ⟨1, by omega⟩
  have hupd : ∀ u : A, Function.update (NAry.oneSlot n x 1) i₁ u = NAry.twoSlot n x u 1 := by
    intro u
    ext j
    rcases eq_or_ne j i₁ with rfl | hj1
    · simp [i₁, NAry.twoSlot]
    · rcases eq_or_ne j.val 0 with hj0 | hj0
      · simp [hj1, hj0, NAry.oneSlot, NAry.twoSlot]
      · have hj1' : j.val ≠ 1 := fun h ↦ hj1 (Fin.ext h)
        simp [hj1, hj0, hj1', NAry.oneSlot, NAry.twoSlot]
  have hmap : (fun u : A ↦ hmul (Function.update (NAry.oneSlot n x 1) i₁ u)) = (mulTwo x ·) := by
    ext u; rw [hupd u, mulTwo_def]
  have hdist := hmul_hadd i₁ (NAry.oneSlot n x 1) (NAry.twoSlot m y z 0)
  rw [hmap] at hdist
  have hrhs : (fun k : Fin m ↦
      hmul (Function.update (NAry.oneSlot n x 1) i₁ (NAry.twoSlot m y z 0 k))) =
      NAry.twoSlot m (mulTwo x y) (mulTwo x z) 0 := by
    ext k
    rw [hupd, ← mulTwo_def]
    rcases eq_or_ne k.val 0 with hk0 | hk0
    · simp [NAry.twoSlot, hk0]
    · rcases eq_or_ne k.val 1 with hk1 | hk1
      · simp [NAry.twoSlot, hk1]
      · simp [NAry.twoSlot, hk0, hk1]
  rw [hrhs] at hdist
  exact hdist

/-- Right distributivity of `mulTwo · z` over `haddTwo x y`:
`(fun w ↦ mulTwo w z) '' haddTwo x y = haddTwo (mulTwo x z) (mulTwo y z)`. -/
theorem haddTwo_mulTwo (x y z : A) :
    (fun w ↦ mulTwo w z) '' haddTwo x y = haddTwo (mulTwo x z) (mulTwo y z) := by
  simp_rw [mulTwo_comm _ z]
  exact mulTwo_haddTwo z x y

/-- Right negation rule for binary multiplication: `mulTwo x (-y) = -mulTwo x y`. -/
@[simp] theorem mulTwo_neg (x y : A) : mulTwo x (-y) = -mulTwo x y := by
  have h0 : (0 : A) ∈ (mulTwo x ·) '' haddTwo y (-y) :=
    ⟨0, zero_mem_haddTwo_neg y, mulTwo_zero x⟩
  rw [mulTwo_haddTwo] at h0
  exact zero_mem_haddTwo_iff.mp h0

/-- Left negation rule for binary multiplication: `mulTwo (-x) y = -mulTwo x y`. -/
@[simp] theorem neg_mulTwo (x y : A) : mulTwo (-x) y = -mulTwo x y := by
  rw [mulTwo_comm, mulTwo_neg, mulTwo_comm]

/-- Double negation rule for binary multiplication: `mulTwo (-x) (-y) = mulTwo x y`. -/
theorem neg_mulTwo_neg (x y : A) : mulTwo (-x) (-y) = mulTwo x y := by
  rw [neg_mulTwo, mulTwo_neg, CanonicalNAryHypergroup.neg_neg]

/-- Factoring out a single updated coordinate from an `n`-ary product:
`hmul (Function.update a i x) = mulTwo x (hmul (Function.update a i 1))`. -/
theorem hmul_update (a : Fin n → A) (i : Fin n) (x : A) :
    hmul (Function.update a i x) = mulTwo x (hmul (Function.update a i 1)) := by
  have hn : 2 ≤ n := two_le_mul A
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hbase : ∀ b : Fin n → A,
      hmul (Function.update b i₀ x) = mulTwo x (hmul (Function.update b i₀ 1)) := by
    intro b
    let v : Fin (2 * n - 1) → A := fun t ↦
      if t.val = 0 then x
      else if h : t.val < n then b ⟨t.val, h⟩
      else 1
    have hassoc := hmul_assoc i₀ i₁ (by simp [i₀, i₁]) v
    have hinner0 : (fun r : Fin n ↦ v ⟨i₀.val + r.val, by omega⟩) =
        Function.update b i₀ x := by
      ext r
      rcases eq_or_ne r i₀ with rfl | hr0
      · simp [i₀, v]
      · have hr0' : r.val ≠ 0 := fun h ↦ hr0 (Fin.ext h)
        simp [i₀, v, hr0, hr0', r.isLt]
    have houter0 : NAry.opAssocSlice i₀ hmul v = hmul (Function.update b i₀ x) := by
      rw [NAry.opAssocSlice_def]
      have h0 : (fun k : Fin n ↦
          if k.val < i₀.val then v ⟨k.val, by omega⟩
          else if k.val = i₀.val then
            hmul (fun r : Fin n ↦ v ⟨i₀.val + r.val, by omega⟩)
          else v ⟨k.val + n - 1, by omega⟩) =
          NAry.oneSlot n (hmul (Function.update b i₀ x)) 1 := by
        ext k
        dsimp only [i₀]
        split_ifs with hlt heq
        · exfalso; omega
        · rw [hinner0]
          have hk0 : k.val = 0 := heq
          simp only [NAry.oneSlot, hk0, ↓reduceIte]
          rfl
        · dsimp only [v, NAry.oneSlot]
          split_ifs <;> first | rfl | omega
      rw [h0, hmul_one]
    have hinner1 : hmul (fun r : Fin n ↦ v ⟨i₁.val + r.val, by omega⟩) =
        hmul (Function.update b i₀ 1) := by
      let σFun : Fin n → Fin n := fun r ↦
        if h : r.val + 1 < n then ⟨r.val + 1, h⟩ else ⟨0, by omega⟩
      let σInv : Fin n → Fin n := fun r ↦
        if r.val = 0 then ⟨n - 1, by omega⟩ else ⟨r.val - 1, by omega⟩
      let σ : Equiv.Perm (Fin n) :=
        { toFun := σFun
          invFun := σInv
          left_inv := fun r ↦ by
            ext
            by_cases h : r.val + 1 < n
            · simp [σFun, σInv, h]
            · have hrn : r.val = n - 1 := by omega
              have hnot : ¬ (n - 1 + 1 < n) := by omega
              simp [σFun, σInv, hrn, hnot]
          right_inv := fun r ↦ by
            ext
            by_cases h : r.val = 0
            · have hnot : ¬ ((n - 1) + 1 < n) := by omega
              simp [σFun, σInv, h, hnot]
            · have hlt : (r.val - 1) + 1 < n := by omega
              simp [σFun, σInv, h, hlt]; omega }
      have hcomp : Function.update b i₀ 1 ∘ σ =
          fun r : Fin n ↦ v ⟨i₁.val + r.val, by omega⟩ := by
        ext r
        change Function.update b i₀ 1 (σFun r) = v ⟨i₁.val + r.val, by omega⟩
        by_cases h : r.val + 1 < n
        · have hne : (⟨r.val + 1, h⟩ : Fin n) ≠ i₀ := by simp [i₀, Fin.ext_iff]
          simp only [σFun, h, ↓reduceDIte, Function.update_of_ne hne]
          dsimp only [i₁, v]
          split_ifs with h1 h2
          · exfalso; omega
          · congr 1; ext; simp; omega
          · exfalso; omega
        · have hrn : r.val = n - 1 := by omega
          have h0 : (⟨0, by omega⟩ : Fin n) = i₀ := rfl
          simp only [σFun, h, ↓reduceDIte, h0, Function.update_self]
          dsimp only [i₁, v]
          split_ifs with h1 h2
          · exfalso; omega
          · exfalso; omega
          · rfl
      rw [← hcomp, hmul_comm σ (Function.update b i₀ 1)]
    have houter1 : NAry.opAssocSlice i₁ hmul v =
        mulTwo x (hmul (Function.update b i₀ 1)) := by
      rw [NAry.opAssocSlice_def]
      have h1 : (fun k : Fin n ↦
          if k.val < i₁.val then v ⟨k.val, by omega⟩
          else if k.val = i₁.val then
            hmul (fun r : Fin n ↦ v ⟨i₁.val + r.val, by omega⟩)
          else v ⟨k.val + n - 1, by omega⟩) =
          NAry.twoSlot n x (hmul (Function.update b i₀ 1)) 1 := by
        ext k
        dsimp only [i₁]
        split_ifs with hlt heq
        · dsimp only [v, NAry.twoSlot]
          split_ifs <;> first | rfl | omega
        · rw [hinner1]
          have hk1 : k.val = 1 := heq
          simp [NAry.twoSlot, hk1]
        · dsimp only [v, NAry.twoSlot]
          split_ifs <;> first | rfl | omega
      rw [h1, mulTwo_def]
    rw [← houter0, ← houter1, hassoc]
  let τ : Equiv.Perm (Fin n) := Equiv.swap i i₀
  have hcomp_upd : ∀ y : A, Function.update a i y ∘ τ = Function.update (a ∘ τ) i₀ y := by
    intro y
    ext j
    rcases eq_or_ne j i₀ with rfl | hj0
    · simp [τ]
    · have hτ : τ j ≠ i := fun h ↦ hj0 (τ.injective (h.trans (Equiv.swap_apply_right i i₀).symm))
      simp [Function.comp_apply, hj0, hτ]
  calc
    hmul (Function.update a i x)
      = hmul (Function.update a i x ∘ τ) := (hmul_comm τ (Function.update a i x)).symm
    _ = hmul (Function.update (a ∘ τ) i₀ x) := by rw [hcomp_upd x]
    _ = mulTwo x (hmul (Function.update (a ∘ τ) i₀ 1)) := hbase (a ∘ τ)
    _ = mulTwo x (hmul (Function.update a i 1 ∘ τ)) := by rw [hcomp_upd 1]
    _ = mulTwo x (hmul (Function.update a i 1)) := by rw [hmul_comm τ (Function.update a i 1)]

/-- Placing `x` at any single coordinate `i : Fin n` and `1` elsewhere yields `x`. -/
theorem hmul_single_one (i : Fin n) (x : A) :
    hmul (Function.update (fun _ ↦ (1 : A)) i x) = x := by
  have hone : Function.update (fun _ ↦ (1 : A)) i 1 = NAry.oneSlot n 1 1 := by
    ext j
    rcases eq_or_ne j i with rfl | hj
    · simp [NAry.oneSlot]
    · simp [NAry.oneSlot, hj]
  rw [hmul_update, hone, hmul_one, mulTwo_one]

private lemma foldr_mulTwo_append (L₁ L₂ : List A) :
    (L₁ ++ L₂).foldr mulTwo 1 = mulTwo (L₁.foldr mulTwo 1) (L₂.foldr mulTwo 1) := by
  induction L₁ with
  | nil => simp
  | cons a L₁ ih => simp [ih, mulTwo_assoc]

private lemma foldr_mulTwo_ofFn_one (w : Fin 1 → A) :
    (List.ofFn w).foldr mulTwo 1 = w 0 := by
  rw [List.ofFn_succ, List.ofFn_zero]
  simp

/-- Right-fold representation of `n`-ary multiplication:
`hmul v = (List.ofFn v).foldr mulTwo 1`. -/
theorem hmul_eq_foldr (v : Fin n → A) : hmul v = (List.ofFn v).foldr mulTwo 1 := by
  have haux : ∀ (d : ℕ) (hd : d ≤ n),
      hmul (fun j : Fin n ↦ if j.val < n - d then 1 else v j) =
        (List.ofFn (fun i : Fin d ↦ v ⟨n - d + i.val, by omega⟩)).foldr mulTwo 1 := by
    intro d
    induction d with
    | zero =>
        intro _
        have hleft : (fun j : Fin n ↦ if j.val < n - 0 then 1 else v j) =
            NAry.oneSlot n 1 1 := by
          ext j; simp [j.isLt, NAry.oneSlot]
        rw [hleft, hmul_one, List.ofFn_zero]
        rfl
    | succ d ih =>
        intro hd
        let k : ℕ := n - (d + 1)
        have hk : k < n := by dsimp only [k]; omega
        have hklt : k < n - d := by dsimp only [k]; omega
        have hupd : (fun j : Fin n ↦ if j.val < n - (d + 1) then 1 else v j) =
            Function.update (fun j : Fin n ↦ if j.val < n - d then 1 else v j)
              ⟨k, hk⟩ (v ⟨k, hk⟩) := by
          ext j
          rcases eq_or_ne j ⟨k, hk⟩ with rfl | hj
          · simp [k]
          · have hj' : j.val ≠ k := fun h ↦ hj (Fin.ext h)
            have hkdef : k = n - (d + 1) := rfl
            rw [hkdef] at hj'
            have hlt : j.val < n - (d + 1) ↔ j.val < n - d := by omega
            simp [hj, hlt]
        have hupd1 : Function.update (fun j : Fin n ↦ if j.val < n - d then 1 else v j)
            ⟨k, hk⟩ 1 = (fun j : Fin n ↦ if j.val < n - d then 1 else v j) := by
          ext j
          rcases eq_or_ne j ⟨k, hk⟩ with rfl | hj
          · simp [hklt]
          · simp [hj]
        rw [hupd, hmul_update, hupd1, ih (by omega)]
        rw [List.ofFn_succ]
        simp only [List.foldr_cons, Fin.val_zero, Nat.add_zero, Fin.val_succ]
        have htail : (fun i : Fin d ↦ v ⟨n - (d + 1) + (i.val + 1), by omega⟩) =
            (fun i : Fin d ↦ v ⟨n - d + i.val, by omega⟩) := by
          ext i
          have hidx : n - (d + 1) + (i.val + 1) = n - d + i.val := by omega
          simp only [hidx]
        rw [htail]
  have hmain := haux n le_rfl
  have hleft : (fun j : Fin n ↦ if j.val < n - n then 1 else v j) = v := by
    ext j; simp
  have hright : (fun i : Fin n ↦ v ⟨n - n + i.val, by omega⟩) = v := by
    ext i; simp
  rwa [hleft, hright] at hmain

/-- Right-fold representation of iterated `n`-ary multiplication:
`NAry.iterOp (two_le_mul A) hmul l v = (List.ofFn v).foldr mulTwo 1`. -/
theorem iterOp_eq_foldr (l : ℕ) (v : Fin (l * (n - 1) + 1) → A) :
    NAry.iterOp (two_le_mul A) hmul l v = (List.ofFn v).foldr mulTwo 1 := by
  have hn : 2 ≤ n := two_le_mul A
  induction l with
  | zero =>
      have hlen : 0 * (n - 1) + 1 = 1 := by omega
      let w : Fin 1 → A := fun i ↦ v (Fin.cast hlen.symm i)
      have hof : List.ofFn v = List.ofFn w := List.ofFn_congr hlen v
      rw [NAry.iterOp_zero, hof, foldr_mulTwo_ofFn_one]
      rfl
  | succ l ih =>
      rw [NAry.iterOp_succ, hmul_eq_foldr]
      have hmul_eq : (l + 1) * (n - 1) = l * (n - 1) + (n - 1) := Nat.succ_mul l (n - 1)
      let vpref : Fin (l * (n - 1) + 1) → A := fun k ↦ v ⟨k.val, by omega⟩
      let vsuf : Fin (n - 1) → A := fun r ↦ v ⟨l * (n - 1) + (r.val + 1), by omega⟩
      let u : Fin n → A := fun j ↦
        if j.val = 0 then NAry.iterOp (two_le_mul A) hmul l vpref
        else v ⟨l * (n - 1) + j.val, by omega⟩
      change (List.ofFn u).foldr mulTwo 1 = (List.ofFn v).foldr mulTwo 1
      have hn1 : n = 1 + (n - 1) := by omega
      have hu_app : (fun j : Fin (1 + (n - 1)) ↦ u (Fin.cast hn1.symm j)) =
          Fin.append (fun _ : Fin 1 ↦ NAry.iterOp (two_le_mul A) hmul l vpref) vsuf := by
        ext j
        induction j using Fin.addCases with
        | left i =>
            simp [u]
        | right r =>
            have hr0 : (Fin.cast hn1.symm (Fin.natAdd 1 r)).val ≠ 0 := by simp
            simp only [u, hr0, ↓reduceIte, Fin.append_right, vsuf]
            exact congrArg v (Fin.ext (by simp; omega))
      rw [List.ofFn_congr hn1 u, hu_app, List.ofFn_fin_append, foldr_mulTwo_append,
        foldr_mulTwo_ofFn_one, ih vpref]
      have htot : (l + 1) * (n - 1) + 1 = (l * (n - 1) + 1) + (n - 1) := by omega
      have hv_app : (fun i : Fin ((l * (n - 1) + 1) + (n - 1)) ↦ v (Fin.cast htot.symm i)) =
          Fin.append vpref vsuf := by
        ext i
        induction i using Fin.addCases with
        | left k =>
            rw [Fin.append_left]
            dsimp only [vpref]
            exact congrArg v (Fin.ext (by simp))
        | right r =>
            simp only [Fin.append_right, vsuf]
            congr 1; ext; simp; omega
      rw [List.ofFn_congr htot v, hv_app, List.ofFn_fin_append, foldr_mulTwo_append]

/-- Natural-number power `mpow x k` in a commutative Krasner `(m, n)`-hyperring, defined via the
binary multiplication shadow `mulTwo`. -/
def mpow (x : A) : ℕ → A
  | 0 => 1
  | k + 1 => mulTwo (mpow x k) x

/-- Zeroth power `mpow x 0 = 1`. -/
@[simp] theorem mpow_zero (x : A) : mpow x 0 = 1 := rfl

/-- First power `mpow x 1 = x`. -/
@[simp] theorem mpow_one (x : A) : mpow x 1 = x := by
  simp [mpow]

/-- Successor recurrence `mpow x (k + 1) = mulTwo (mpow x k) x`. -/
theorem mpow_succ (x : A) (k : ℕ) : mpow x (k + 1) = mulTwo (mpow x k) x := rfl

/-- Additive exponent law `mpow x (k + l) = mulTwo (mpow x k) (mpow x l)`. -/
theorem mpow_add (x : A) (k l : ℕ) : mpow x (k + l) = mulTwo (mpow x k) (mpow x l) := by
  induction l with
  | zero => simp
  | succ l ih => rw [← Nat.add_assoc, mpow_succ, ih, mpow_succ, mulTwo_assoc]

/-- Multiplicative exponent law `mpow x (k * l) = mpow (mpow x k) l`. -/
theorem mpow_mul (x : A) (k l : ℕ) : mpow x (k * l) = mpow (mpow x k) l := by
  induction l with
  | zero => simp
  | succ l ih => rw [Nat.mul_succ, mpow_add, ih, mpow_succ]

/-- Distributivity of `mpow · k` over binary multiplication `mulTwo`. -/
theorem mulTwo_mpow (x y : A) (k : ℕ) :
    mulTwo (mpow x k) (mpow y k) = mpow (mulTwo x y) k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [mpow_succ, mpow_succ, mpow_succ, ← ih]
      rw [mulTwo_assoc, ← mulTwo_assoc x (mpow y k) y, mulTwo_comm x (mpow y k),
        mulTwo_assoc (mpow y k) x y, ← mulTwo_assoc]

/-- Positive powers of `0` equal `0`. -/
theorem zero_mpow {k : ℕ} (hk : k ≠ 0) : mpow (0 : A) k = 0 := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [mpow_succ, mulTwo_zero]

/-- All natural powers of `1` equal `1`. -/
@[simp] theorem one_mpow (k : ℕ) : mpow (1 : A) k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [mpow_succ, ih, mulTwo_one]

/-- Evaluation of `hmul` on a `u`-prefix of `x`s padded with `1`s (`u ≤ n`) equals `mpow x u`. -/
theorem hmul_powPrefix_eq_mpow (x : A) {u : ℕ} (hu : u ≤ n) :
    hmul (NAry.powPrefix n x 1 u) = mpow x u := by
  induction u with
  | zero =>
      have hone : NAry.powPrefix n x 1 0 = NAry.oneSlot n 1 1 := by
        ext j; simp [NAry.oneSlot]
      rw [hone, hmul_one, mpow_zero]
  | succ u ih =>
      have hu_lt : u < n := by omega
      have hupd1 : Function.update (NAry.powPrefix n x 1 u) ⟨u, hu_lt⟩ 1 =
          NAry.powPrefix n x 1 u := by
        ext j
        rcases eq_or_ne j ⟨u, hu_lt⟩ with rfl | hj
        · simp [NAry.powPrefix]
        · simp [hj]
      rw [NAry.powPrefix_succ n x 1 u hu_lt, hmul_update, hupd1, ih (by omega),
        mulTwo_comm, mpow_succ]

private lemma foldr_mulTwo_replicate (k : ℕ) (x : A) :
    (List.replicate k x).foldr mulTwo 1 = mpow x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [List.replicate_succ, List.foldr_cons, ih, mulTwo_comm, mpow_succ]

/-- Iterated `n`-ary multiplication of a constant tuple `fun _ ↦ x` equals
`mpow x (l * (n - 1) + 1)`. -/
theorem iterOp_const_eq_mpow (l : ℕ) (x : A) :
    NAry.iterOp (two_le_mul A) hmul l (fun _ ↦ x) = mpow x (l * (n - 1) + 1) := by
  rw [iterOp_eq_foldr, List.ofFn_const, foldr_mulTwo_replicate]

end Calculus

end CommKrasnerMNHyperring

/-! ### Section 4: Discrete Lift `DiscreteMN R m n` and Non-Vacuity Witness -/

/-- Discrete `(m, n)`-hyperring carrier wrapping a base type `R` with singleton `m`-ary
hypersums `v ↦ {∑ i, v i}` and `n`-ary products `v ↦ ∏ i, v i`. -/
@[ext] structure DiscreteMN (R : Type*) (m n : ℕ) where
  /-- The underlying element of `R`. -/
  val : R

namespace DiscreteMN

instance instZero {R : Type*} {m n : ℕ} [Zero R] : Zero (DiscreteMN R m n) where
  zero := ⟨0⟩

instance instNeg {R : Type*} {m n : ℕ} [Neg R] : Neg (DiscreteMN R m n) where
  neg x := ⟨-x.val⟩

instance instOne {R : Type*} {m n : ℕ} [One R] : One (DiscreteMN R m n) where
  one := ⟨1⟩

instance instNontrivial {R : Type*} {m n : ℕ} [Nontrivial R] : Nontrivial (DiscreteMN R m n) where
  exists_pair_ne :=
    let ⟨a, b, hab⟩ := exists_pair_ne R
    ⟨⟨a⟩, ⟨b⟩, fun h ↦ hab (congrArg DiscreteMN.val h)⟩

instance instNAryHyperAdd {R : Type*} {m n : ℕ} [AddCommMonoid R] :
    NAryHyperAdd (DiscreteMN R m n) m where
  hadd v := {⟨∑ i : Fin m, (v i).val⟩}

/-- Underlying value of `0 : DiscreteMN R m n`. -/
@[simp] lemma val_zero {R : Type*} {m n : ℕ} [Zero R] :
    (0 : DiscreteMN R m n).val = 0 := rfl

/-- Underlying value of `-x` in `DiscreteMN R m n`. -/
@[simp] lemma val_neg {R : Type*} {m n : ℕ} [Neg R] (x : DiscreteMN R m n) :
    (-x).val = -x.val := rfl

/-- Underlying value of `1 : DiscreteMN R m n`. -/
@[simp] lemma val_one {R : Type*} {m n : ℕ} [One R] :
    (1 : DiscreteMN R m n).val = 1 := rfl

/-- Evaluation of `NAryHyperAdd.hadd` on `DiscreteMN R m n`. -/
@[simp] lemma hadd_apply {R : Type*} {m n : ℕ} [AddCommMonoid R]
    (v : Fin m → DiscreteMN R m n) :
    NAryHyperAdd.hadd v = ({⟨∑ i : Fin m, (v i).val⟩} : Set (DiscreteMN R m n)) := rfl

@[to_additive]
private lemma fin_prod_assocSlice {M : Type*} [CommMonoid M] {k : ℕ} (i : Fin k)
    (f : Fin (2 * k - 1) → M) :
    (∏ j : Fin k,
      if j.val < i.val then f ⟨j.val, by omega⟩
      else if j.val = i.val then
        ∏ r : Fin k, f ⟨i.val + r.val, by omega⟩
      else f ⟨j.val + k - 1, by omega⟩) =
    ∏ t : Fin (2 * k - 1), f t := by
  have hi : i.val < k := i.isLt
  have hk1 : k = i.val + (1 + (k - 1 - i.val)) := by omega
  have h2k : 2 * k - 1 = i.val + (k + (k - 1 - i.val)) := by omega
  let G : Fin k → M := fun j ↦
    if j.val < i.val then f ⟨j.val, by omega⟩
    else if j.val = i.val then
      ∏ r : Fin k, f ⟨i.val + r.val, by omega⟩
    else f ⟨j.val + k - 1, by omega⟩
  change (∏ j : Fin k, G j) = ∏ t : Fin (2 * k - 1), f t
  rw [← Equiv.prod_comp (finCongr hk1).symm G, Fin.prod_univ_add, Fin.prod_univ_add]
  rw [← Equiv.prod_comp (finCongr h2k).symm f, Fin.prod_univ_add, Fin.prod_univ_add]
  have hleft : (∏ x : Fin i.val, G ((finCongr hk1).symm (Fin.castAdd (1 + (k - 1 - i.val)) x))) =
      ∏ x : Fin i.val, f ((finCongr h2k).symm (Fin.castAdd (k + (k - 1 - i.val)) x)) := by
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    dsimp only [G]
    split_ifs with h1 h2
    · congr 1
    · exfalso; simp at h2; have hlt := x.isLt; omega
    · exfalso; simp at h1
  have hmid : (∏ u : Fin 1,
      G ((finCongr hk1).symm (Fin.natAdd i.val (Fin.castAdd (k - 1 - i.val) u)))) =
      ∏ r : Fin k, f ((finCongr h2k).symm (Fin.natAdd i.val (Fin.castAdd (k - 1 - i.val) r))) := by
    rw [Fin.prod_univ_one]
    dsimp only [G]
    split_ifs with h1 h2
    · exfalso; simp at h1
    · refine Finset.prod_congr rfl fun r _ ↦ ?_
      congr 1
    · exfalso; simp at h2
  have hright : (∏ z : Fin (k - 1 - i.val),
      G ((finCongr hk1).symm (Fin.natAdd i.val (Fin.natAdd 1 z)))) =
      ∏ z : Fin (k - 1 - i.val),
        f ((finCongr h2k).symm (Fin.natAdd i.val (Fin.natAdd k z))) := by
    refine Finset.prod_congr rfl fun z _ ↦ ?_
    dsimp only [G]
    split_ifs with h1 h2
    · exfalso; simp at h1; omega
    · exfalso; simp at h2
    · congr 1; ext; simp; omega
  rw [hleft, hmid, hright]

private lemma sum_twoSlot_discrete {R : Type*} [AddCommMonoid R] {m : ℕ} (hm : 2 ≤ m)
    (a b : R) :
    (∑ i : Fin m, if i.val = 0 then a else if i.val = 1 then b else 0) = a + b := by
  have hm2 : m = 2 + (m - 2) := by omega
  let g : Fin m → R := fun i ↦ if i.val = 0 then a else if i.val = 1 then b else 0
  change (∑ i : Fin m, g i) = a + b
  rw [← Equiv.sum_comp (finCongr hm2).symm g, Fin.sum_univ_add, Fin.sum_univ_two]
  have h0 : g ((finCongr hm2).symm (Fin.castAdd (m - 2) 0)) = a := by simp [g]
  have h1 : g ((finCongr hm2).symm (Fin.castAdd (m - 2) 1)) = b := by simp [g]
  have htail : (∑ r : Fin (m - 2), g ((finCongr hm2).symm (Fin.natAdd 2 r))) = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    dsimp only [g]
    split_ifs with h1 h2
    · exfalso; simp at h1
    · exfalso; simp at h2; omega
    · rfl
  rw [h0, h1, htail, add_zero]

/-- Constructs a `CommKrasnerMNHyperring (DiscreteMN R m n) m n` structure from a commutative
ring `R` whenever `2 ≤ m`, `2 ≤ n`, and scalar multiplication by `m - 1` has trivial kernel on
`R`. -/
@[instance_reducible]
noncomputable def commKrasnerMNHyperringOfNsmul {R : Type*} {m n : ℕ} [CommRing R]
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hreg : ∀ e : R, (m - 1) • e = 0 → e = 0) :
    CommKrasnerMNHyperring (DiscreteMN R m n) m n where
  two_le_add := hm
  hadd_nonempty v := ⟨_, rfl⟩
  hadd_assoc i j _ v := by
    simp only [NAry.hyperopAssocSlice_def, hadd_apply, Set.mem_singleton_iff,
      Set.iUnion_iUnion_eq_left]
    congr 1
    apply DiscreteMN.ext
    have hstep : ∀ idx : Fin m,
        (∑ k : Fin m,
          (if k.val < idx.val then v ⟨k.val, by omega⟩
           else if k.val = idx.val then
             ⟨∑ r : Fin m, (v ⟨idx.val + r.val, by omega⟩).val⟩
           else v ⟨k.val + m - 1, by omega⟩).val) =
        ∑ t : Fin (2 * m - 1), (v t).val := by
      intro idx
      rw [← fin_sum_assocSlice idx (fun t ↦ (v t).val)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> rfl
    exact (hstep i).trans (hstep j).symm
  hadd_comm σ v := by
    simp only [hadd_apply]
    congr 1
    exact DiscreteMN.ext (Equiv.sum_comp σ (fun i ↦ (v i).val))
  hadd_zero x := by
    simp only [hadd_apply]
    congr 1
    apply DiscreteMN.ext
    have h1 : NAry.oneSlot m x 0 = NAry.twoSlot m x 0 0 := (NAry.twoSlot_eq_oneSlot m x 0).symm
    rw [h1]
    have hmap : (∑ i : Fin m, (NAry.twoSlot m x 0 0 i).val) =
        ∑ i : Fin m, if i.val = 0 then x.val else if i.val = 1 then (0 : R) else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [NAry.twoSlot]
      split_ifs <;> rfl
    rw [hmap, sum_twoSlot_discrete hm x.val 0, add_zero]
  zero_unique e he := by
    have h0 := he 0
    simp only [hadd_apply, Set.singleton_eq_singleton_iff, DiscreteMN.ext_iff, val_zero] at h0
    have hm1 : m = 1 + (m - 1) := by omega
    let g : Fin m → R := fun i ↦ (NAry.oneSlot m (0 : DiscreteMN R m n) e i).val
    change (∑ i : Fin m, g i) = 0 at h0
    rw [← Equiv.sum_comp (finCongr hm1).symm g, Fin.sum_univ_add, Fin.sum_univ_one] at h0
    have hfst : g ((finCongr hm1).symm (Fin.castAdd (m - 1) 0)) = 0 := by
      simp [g, NAry.oneSlot]
    have hsnd : (∑ r : Fin (m - 1), g ((finCongr hm1).symm (Fin.natAdd 1 r))) =
        (m - 1) • e.val := by
      have hconst : (∑ r : Fin (m - 1), g ((finCongr hm1).symm (Fin.natAdd 1 r))) =
          ∑ _r : Fin (m - 1), e.val := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        dsimp only [g, NAry.oneSlot]
        split_ifs with h1
        · exfalso; simp at h1
        · rfl
      rw [hconst, Finset.sum_const, Finset.card_fin]
    rw [hfst, hsnd, zero_add] at h0
    exact DiscreteMN.ext (hreg e.val h0)
  zero_mem_hadd_neg x := by
    simp only [hadd_apply, Set.mem_singleton_iff, DiscreteMN.ext_iff, val_zero]
    have hmap : (∑ i : Fin m, (NAry.twoSlot m x (-x) 0 i).val) =
        ∑ i : Fin m, if i.val = 0 then x.val else if i.val = 1 then -x.val else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [NAry.twoSlot]
      split_ifs <;> rfl
    rw [hmap, sum_twoSlot_discrete hm x.val (-x.val), add_neg_cancel]
  neg_unique x y h := by
    simp only [hadd_apply, Set.mem_singleton_iff, DiscreteMN.ext_iff, val_zero] at h
    have hmap : (∑ i : Fin m, (NAry.twoSlot m x y 0 i).val) =
        ∑ i : Fin m, if i.val = 0 then x.val else if i.val = 1 then y.val else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [NAry.twoSlot]
      split_ifs <;> rfl
    rw [hmap, sum_twoSlot_discrete hm x.val y.val] at h
    exact DiscreteMN.ext (eq_neg_of_add_eq_zero_right h.symm)
  hadd_rev {x} {v} hx i := by
    simp only [hadd_apply, Set.mem_singleton_iff, DiscreteMN.ext_iff] at hx ⊢
    let g : Fin m → R := fun j ↦ -(v j).val
    have hupd : (∑ j : Fin m, (Function.update (fun j ↦ -v j) i x j).val) =
        ∑ j : Fin m, Function.update g i x.val j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases eq_or_ne j i with rfl | hj
      · simp [g]
      · simp [g, hj]
    have hadd_eq : (∑ j : Fin m, Function.update g i x.val j) + g i =
        x.val + ∑ j : Fin m, g j := by
      rw [← Finset.add_sum_erase Finset.univ (Function.update g i x.val) (Finset.mem_univ i),
        Function.update_self]
      have herase : (∑ j ∈ Finset.univ.erase i, Function.update g i x.val j) =
          ∑ j ∈ Finset.univ.erase i, g j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        exact Function.update_of_ne (Finset.ne_of_mem_erase hj) x.val g
      rw [herase, add_assoc, add_comm (∑ j ∈ Finset.univ.erase i, g j) (g i),
        Finset.add_sum_erase Finset.univ g (Finset.mem_univ i)]
    have hsum_neg : x.val + ∑ j : Fin m, g j = 0 := by
      have hneg : (∑ j : Fin m, g j) = -∑ j : Fin m, (v j).val :=
        Finset.sum_neg_distrib (s := Finset.univ) (f := fun j : Fin m ↦ (v j).val)
      rw [hneg, hx, add_neg_cancel]
    rw [hsum_neg] at hadd_eq
    rw [hupd, eq_neg_of_add_eq_zero_left hadd_eq]
    simp [g]
  two_le_mul := hn
  hmul v := ⟨∏ i : Fin n, (v i).val⟩
  hmul_assoc i j _ v := by
    simp only [NAry.opAssocSlice_def]
    apply DiscreteMN.ext
    have hstep : ∀ idx : Fin n,
        (∏ k : Fin n,
          (if k.val < idx.val then v ⟨k.val, by omega⟩
           else if k.val = idx.val then
             ⟨∏ r : Fin n, (v ⟨idx.val + r.val, by omega⟩).val⟩
           else v ⟨k.val + n - 1, by omega⟩).val) =
        ∏ t : Fin (2 * n - 1), (v t).val := by
      intro idx
      rw [← fin_prod_assocSlice idx (fun t ↦ (v t).val)]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      split_ifs <;> rfl
    exact (hstep i).trans (hstep j).symm
  hmul_comm σ v := by
    apply DiscreteMN.ext
    exact Equiv.prod_comp σ (fun i ↦ (v i).val)
  hmul_one x := by
    apply DiscreteMN.ext
    have hn1 : n = 1 + (n - 1) := by omega
    let g : Fin n → R := fun i ↦ (NAry.oneSlot n x 1 i).val
    change (∏ i : Fin n, g i) = x.val
    rw [← Equiv.prod_comp (finCongr hn1).symm g, Fin.prod_univ_add, Fin.prod_univ_one]
    have hfst : g ((finCongr hn1).symm (Fin.castAdd (n - 1) 0)) = x.val := by
      simp [g, NAry.oneSlot]
    have hsnd : (∏ r : Fin (n - 1), g ((finCongr hn1).symm (Fin.natAdd 1 r))) = 1 := by
      refine Finset.prod_eq_one fun r _ ↦ ?_
      dsimp only [g, NAry.oneSlot]
      split_ifs with h1
      · exfalso; simp at h1
      · rfl
    rw [hfst, hsnd, mul_one]
  hmul_zero v := fun ⟨i, hi⟩ ↦ by
    apply DiscreteMN.ext
    exact Finset.prod_eq_zero (Finset.mem_univ i) (congrArg DiscreteMN.val hi)
  hmul_hadd i a x := by
    simp only [hadd_apply, Set.image_singleton, Set.singleton_eq_singleton_iff, DiscreteMN.ext_iff]
    let f : Fin n → R := fun j ↦ (a j).val
    have hprod : ∀ u : R,
        (∏ j : Fin n, (Function.update a i ⟨u⟩ j).val) =
          u * ∏ j ∈ Finset.univ.erase i, f j := by
      intro u
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ (Function.update a i ⟨u⟩ j).val)
        (Finset.mem_univ i), Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj) ⟨u⟩ a]
    rw [hprod (∑ k : Fin m, (x k).val), Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact (hprod (x k).val).symm

/-- Canonical `CommKrasnerMNHyperring (DiscreteMN R m n) m n` structure for any torsion-free
commutative ring `R` and arities `2 ≤ m`, `2 ≤ n`. -/
@[instance_reducible]
noncomputable def commKrasnerMNHyperring {R : Type*} {m n : ℕ} [CommRing R] [IsAddTorsionFree R]
    (hm : 2 ≤ m) (hn : 2 ≤ n) : CommKrasnerMNHyperring (DiscreteMN R m n) m n :=
  commKrasnerMNHyperringOfNsmul hm hn fun e he ↦
    eq_of_nsmul_eq_nsmul_of_addCommute (n := m - 1) (by omega)
      (AddCommute.all e 0) (by simpa using he)

/-- Unconditional `CommKrasnerMNHyperring (DiscreteMN R 2 n) 2 n` structure for any commutative
ring `R` when `m = 2` and `2 ≤ n`. -/
@[instance_reducible]
noncomputable def commKrasnerTwoNHyperring {R : Type*} {n : ℕ} [CommRing R] (hn : 2 ≤ n) :
    CommKrasnerMNHyperring (DiscreteMN R 2 n) 2 n :=
  commKrasnerMNHyperringOfNsmul le_rfl hn fun e he ↦ by simpa using he

noncomputable instance instCommKrasnerMNHyperring {R : Type*} {m n : ℕ} [CommRing R]
    [IsAddTorsionFree R] [Fact (2 ≤ m)] [Fact (2 ≤ n)] :
    CommKrasnerMNHyperring (DiscreteMN R m n) m n :=
  commKrasnerMNHyperring Fact.out Fact.out

/-- Evaluation of `CommKrasnerMNHyperring.hmul` on `DiscreteMN R m n`. -/
@[simp] lemma hmul_apply {R : Type*} {m n : ℕ} [CommRing R] [IsAddTorsionFree R]
    [Fact (2 ≤ m)] [Fact (2 ≤ n)] (v : Fin n → DiscreteMN R m n) :
    CommKrasnerMNHyperring.hmul v = ⟨∏ i : Fin n, (v i).val⟩ := rfl

end DiscreteMN

/-- Non-vacuity witness: for every `m ≥ 2` and `n ≥ 2`, `DiscreteMN ℤ m n` is a nontrivial
commutative Krasner `(m, n)`-hyperring. -/
theorem exists_commKrasnerMNHyperring {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ∃ A : Type, Nontrivial A ∧ Nonempty (CommKrasnerMNHyperring A m n) :=
  ⟨DiscreteMN ℤ m n, inferInstance, ⟨DiscreteMN.commKrasnerMNHyperring hm hn⟩⟩
