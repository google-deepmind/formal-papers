module

public import PaperLib.Algebra.Hyperstructure.KrasnerHyperring
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators

/-!
# Canonical $m$-Ary Hypergroups and Krasner $(m, n)$-Hyperrings

This module develops the foundational theory of canonical $m$-ary hypergroups and Krasner
$(m, n)$-hyperrings (`m ≥ 2`, `n ≥ 2`), following Davvaz--Vougiouklis (2006), Leoreanu (2008),
and Mirvakili--Davvaz (2010), together with the canonical binary-reduction calculus for
commutative Krasner $(m, n)$-hyperrings with scalar multiplicative identity `1`.

## Main declarations

- `Hyperstructure.singlePad`, `Hyperstructure.pairPad`, `Hyperstructure.sliceApply`,
  `Hyperstructure.mulSliceApply`: tuple padding and contiguous-block associativity slices.
- `Hyperstructure.CanonicalMAryHypergroup`: canonical $m$-ary hypergroups `(H, hadd, 0, -)` with
  `m ≥ 2`.
- `Hyperstructure.KrasnerMNHyperring`, `Hyperstructure.CommKrasnerMNHyperring`: Krasner
  $(m, n)$-hyperrings and commutative unital Krasner $(m, n)$-hyperrings.
- `Hyperstructure.gIter`, `Hyperstructure.haddSet`, `Hyperstructure.hmulSet`,
  `Hyperstructure.gIterSet`: iterated $n$-ary multiplication $g_{(k)}$ and setwise lifts.
- `Hyperstructure.binAdd`, `Hyperstructure.binAddSet`, `Hyperstructure.binMul`,
  `Hyperstructure.binPow`, `Hyperstructure.CommKrasnerMNHyperring.finsetProd`: induced binary
  operations, powers, and finite products.
- `Hyperstructure.CanonicalMAryHypergroup.toAddCanonicalHypergroup`,
  `Hyperstructure.CommKrasnerMNHyperring.toCommMonoidWithZero`,
  `Hyperstructure.CommKrasnerMNHyperring.toCommKrasnerHyperring`,
  `Hyperstructure.CommKrasnerMNHyperring.hmul_eq_finsetProd`,
  `Hyperstructure.CommKrasnerMNHyperring.gIter_eq_finsetProd`: binary reduction theorem.

## References

* Mahdi Anbarloei, *$\phi$-$(k,n)$-absorbing and $\phi$-$(k,n)$-absorbing primary hyperideals in
  a krasner $(m,n)$-hyperring*, arXiv:2305.00364 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Hyperstructure

/-! ### Section 1: Tuple Padding and $k$-Ary Associativity Slices -/

/-- Pad a single element `a` at index `0` and fill all remaining entries of `Fin m` with `c`. -/
def singlePad {m : ℕ} {α : Type*} (c a : α) : Fin m → α :=
  fun k ↦ if k.val = 0 then a else c

lemma singlePad_def {m : ℕ} {α : Type*} (c a : α) :
    singlePad (m := m) c a = fun k ↦ if k.val = 0 then a else c := by rfl

@[simp]
lemma singlePad_apply {m : ℕ} {α : Type*} (c a : α) (k : Fin m) :
    singlePad c a k = if k.val = 0 then a else c := by rfl

/-- Place `a` at index `0`, `b` at index `1`, and fill all remaining entries of `Fin m` with `c`. -/
def pairPad {m : ℕ} {α : Type*} (c a b : α) : Fin m → α :=
  fun k ↦ if k.val = 0 then a else if k.val = 1 then b else c

lemma pairPad_def {m : ℕ} {α : Type*} (c a b : α) :
    pairPad (m := m) c a b = fun k ↦ if k.val = 0 then a else if k.val = 1 then b else c := by rfl

@[simp]
lemma pairPad_apply {m : ℕ} {α : Type*} (c a b : α) (k : Fin m) :
    pairPad c a b k = if k.val = 0 then a else if k.val = 1 then b else c := by rfl

lemma pairPad_right_eq_singlePad {m : ℕ} {α : Type*} (c a : α) :
    pairPad (m := m) c a c = singlePad c a := by
  funext k; simp only [pairPad_apply, singlePad_apply]; split_ifs <;> rfl

/-- Apply an $m$-ary hyperoperation `f` to the contiguous length-`m` slice starting at `i` inside a
`(2 * m - 1)`-tuple `x`, and feed the resulting set into position `i` of an outer call to `f`. -/
def sliceApply {m : ℕ} {H : Type*} (f : (Fin m → H) → Set H)
    (x : Fin (2 * m - 1) → H) (i : Fin m) : Set H :=
  ⋃ y ∈ f (fun r : Fin m ↦ x ⟨i.val + r.val, by omega⟩),
    f (fun k : Fin m ↦
      if k.val < i.val then x ⟨k.val, by omega⟩
      else if k.val = i.val then y
      else x ⟨k.val + m - 1, by omega⟩)

lemma sliceApply_def {m : ℕ} {H : Type*} (f : (Fin m → H) → Set H)
    (x : Fin (2 * m - 1) → H) (i : Fin m) :
    sliceApply f x i =
      ⋃ y ∈ f (fun r : Fin m ↦ x ⟨i.val + r.val, by omega⟩),
        f (fun k : Fin m ↦
          if k.val < i.val then x ⟨k.val, by omega⟩
          else if k.val = i.val then y
          else x ⟨k.val + m - 1, by omega⟩) := by rfl

@[simp]
lemma mem_sliceApply {m : ℕ} {H : Type*} {f : (Fin m → H) → Set H}
    {x : Fin (2 * m - 1) → H} {i : Fin m} {z : H} :
    z ∈ sliceApply f x i ↔
      ∃ y ∈ f (fun r : Fin m ↦ x ⟨i.val + r.val, by omega⟩),
        z ∈ f (fun k : Fin m ↦
          if k.val < i.val then x ⟨k.val, by omega⟩
          else if k.val = i.val then y
          else x ⟨k.val + m - 1, by omega⟩) := by
  simp [sliceApply_def]

/-- Apply a single-valued $n$-ary operation `g` to the contiguous length-`n` slice starting at `i`
inside a `(2 * n - 1)`-tuple `x`, and feed the result into position `i` of an outer call to `g`. -/
def mulSliceApply {n : ℕ} {R : Type*} (g : (Fin n → R) → R)
    (x : Fin (2 * n - 1) → R) (i : Fin n) : R :=
  g (fun k : Fin n ↦
    if k.val < i.val then x ⟨k.val, by omega⟩
    else if k.val = i.val then g (fun r : Fin n ↦ x ⟨i.val + r.val, by omega⟩)
    else x ⟨k.val + n - 1, by omega⟩)

lemma mulSliceApply_def {n : ℕ} {R : Type*} (g : (Fin n → R) → R)
    (x : Fin (2 * n - 1) → R) (i : Fin n) :
    mulSliceApply g x i =
      g (fun k : Fin n ↦
        if k.val < i.val then x ⟨k.val, by omega⟩
        else if k.val = i.val then g (fun r : Fin n ↦ x ⟨i.val + r.val, by omega⟩)
        else x ⟨k.val + n - 1, by omega⟩) := by rfl

/-! ### Section 2: Canonical $m$-Ary Hypergroups and Krasner $(m, n)$-Hyperrings -/

/-- A canonical $m$-ary hypergroup `(H, hadd, 0, -)` with `m ≥ 2`: a commutative, associative
$m$-ary hyperoperation returning nonempty sets, with scalar neutral element `0`, unique additive
inverses `-a`, and reversibility. -/
class CanonicalMAryHypergroup (m : ℕ) (H : Type*) extends Zero H, Neg H where
  /-- The arity satisfies `2 ≤ m`. -/
  two_le : 2 ≤ m
  /-- The $m$-ary hyperaddition. -/
  hadd : (Fin m → H) → Set H
  /-- Hyperaddition always returns a nonempty set. -/
  hadd_nonempty : ∀ x : Fin m → H, (hadd x).Nonempty
  /-- Commutativity under all permutations of `Fin m`. -/
  hadd_comm : ∀ (x : Fin m → H) (σ : Equiv.Perm (Fin m)), hadd (x ∘ σ) = hadd x
  /-- $m$-ary associativity across all insertion positions in `Fin m`. -/
  hadd_assoc : ∀ (x : Fin (2 * m - 1) → H) (i j : Fin m),
    sliceApply hadd x i = sliceApply hadd x j
  /-- Scalar neutral element `0`: `f(a, 0, ..., 0) = {a}`. -/
  hadd_zero : ∀ a : H, hadd (singlePad (0 : H) a) = {a}
  /-- Additive inverse existence: `0 ∈ f(a, -a, 0, ..., 0)`. -/
  zero_mem_hadd_neg : ∀ a : H, (0 : H) ∈ hadd (pairPad (0 : H) a (-a))
  /-- Additive inverse uniqueness: `0 ∈ f(a, b, 0, ..., 0)` implies `b = -a`. -/
  neg_unique : ∀ a b : H, (0 : H) ∈ hadd (pairPad (0 : H) a b) → b = -a
  /-- Reversibility: `a ∈ f(x_1, ..., x_m)` implies
  `x_i ∈ f(-x_1, ..., -x_{i-1}, a, -x_{i+1}, ..., -x_m)`. -/
  hadd_rev : ∀ (a : H) (x : Fin m → H) (i : Fin m),
    a ∈ hadd x → x i ∈ hadd (Function.update (fun j ↦ -(x j)) i a)

/-- A Krasner $(m, n)$-hyperring `(R, hadd, hmul)` with `m ≥ 2` and `n ≥ 2`: a canonical $m$-ary
hypergroup equipped with an associative $n$-ary multiplication that absorbs `0` and distributes
over `hadd` in every argument. -/
class KrasnerMNHyperring (m n : ℕ) (R : Type*) extends CanonicalMAryHypergroup m R where
  /-- The multiplicative arity satisfies `2 ≤ n`. -/
  two_le_mul : 2 ≤ n
  /-- The single-valued $n$-ary multiplication. -/
  hmul : (Fin n → R) → R
  /-- $n$-ary associativity of multiplication. -/
  hmul_assoc : ∀ (x : Fin (2 * n - 1) → R) (i j : Fin n),
    mulSliceApply hmul x i = mulSliceApply hmul x j
  /-- Distributivity of `hmul` over `hadd` in every coordinate `i : Fin n`. -/
  hmul_hadd : ∀ (a : Fin n → R) (i : Fin n) (x : Fin m → R),
    (fun y ↦ hmul (Function.update a i y)) '' hadd x =
      hadd (fun j ↦ hmul (Function.update a i (x j)))
  /-- Zero is an absorbing element of `hmul` in every coordinate. -/
  hmul_zero : ∀ (a : Fin n → R) (i : Fin n), a i = 0 → hmul a = 0

/-- A commutative Krasner $(m, n)$-hyperring with scalar multiplicative identity `1`. -/
class CommKrasnerMNHyperring (m n : ℕ) (R : Type*) extends KrasnerMNHyperring m n R, One R where
  /-- Commutativity of $n$-ary multiplication under all permutations of `Fin n`. -/
  hmul_comm : ∀ (a : Fin n → R) (σ : Equiv.Perm (Fin n)), hmul (a ∘ σ) = hmul a
  /-- Scalar multiplicative identity `1`: `g(a, 1, ..., 1) = a`. -/
  hmul_one : ∀ a : R, hmul (singlePad (1 : R) a) = a

/-! ### Section 3: Setwise Operations, Iterated Products, and Induced Binary Operations -/

/-- Setwise lift of the $m$-ary hyperaddition `hadd` to tuples of subsets. -/
def haddSet {m : ℕ} {H : Type*} [CanonicalMAryHypergroup m H] (S : Fin m → Set H) : Set H :=
  ⋃ (x : Fin m → H) (_ : ∀ i, x i ∈ S i), CanonicalMAryHypergroup.hadd x

lemma haddSet_def {m : ℕ} {H : Type*} [CanonicalMAryHypergroup m H] (S : Fin m → Set H) :
    haddSet S = ⋃ (x : Fin m → H) (_ : ∀ i, x i ∈ S i), CanonicalMAryHypergroup.hadd x := by rfl

@[simp]
lemma mem_haddSet {m : ℕ} {H : Type*} [CanonicalMAryHypergroup m H] {S : Fin m → Set H} {z : H} :
    z ∈ haddSet S ↔ ∃ x : Fin m → H, (∀ i, x i ∈ S i) ∧ z ∈ CanonicalMAryHypergroup.hadd x := by
  simp [haddSet_def]

/-- Setwise lift of the $n$-ary multiplication `hmul` to tuples of subsets. -/
def hmulSet {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R] (S : Fin n → Set R) : Set R :=
  {z | ∃ a : Fin n → R, (∀ i, a i ∈ S i) ∧ KrasnerMNHyperring.hmul m a = z}

lemma hmulSet_def {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R] (S : Fin n → Set R) :
    hmulSet (m := m) S =
      {z | ∃ a : Fin n → R, (∀ i, a i ∈ S i) ∧ KrasnerMNHyperring.hmul m a = z} := by rfl

@[simp]
lemma mem_hmulSet {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R] {S : Fin n → Set R} {z : R} :
    z ∈ hmulSet (m := m) S ↔
      ∃ a : Fin n → R, (∀ i, a i ∈ S i) ∧ KrasnerMNHyperring.hmul m a = z := by rfl

/-- Iterated $n$-ary multiplication $g_{(k)} \colon R^{k(n-1)+1} \to R$. -/
def gIter {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R] :
    (k : ℕ) → (Fin (k * (n - 1) + 1) → R) → R
  | 0, a => a ⟨0, by omega⟩
  | k + 1, a =>
    let _ := KrasnerMNHyperring.two_le_mul (m := m) (n := n) (R := R)
    KrasnerMNHyperring.hmul m (fun j : Fin n ↦
      if j.val = 0 then
        gIter (m := m) (n := n) k (fun i : Fin (k * (n - 1) + 1) ↦
          a ⟨i.val, by rw [Nat.succ_mul]; omega⟩)
      else
        a ⟨k * (n - 1) + j.val, by rw [Nat.succ_mul]; omega⟩)

@[simp]
lemma gIter_zero {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R]
    (a : Fin (0 * (n - 1) + 1) → R) :
    gIter (m := m) (n := n) 0 a = a ⟨0, by omega⟩ := by rfl

lemma gIter_succ {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R] (k : ℕ)
    (a : Fin ((k + 1) * (n - 1) + 1) → R) :
    gIter (m := m) (n := n) (k + 1) a =
      KrasnerMNHyperring.hmul m (fun j : Fin n ↦
        if j.val = 0 then
          gIter (m := m) (n := n) k (fun i : Fin (k * (n - 1) + 1) ↦
            a ⟨i.val, by
              have := KrasnerMNHyperring.two_le_mul (m := m) (n := n) (R := R)
              rw [Nat.succ_mul]; omega⟩)
        else
          a ⟨k * (n - 1) + j.val, by
            have := KrasnerMNHyperring.two_le_mul (m := m) (n := n) (R := R)
            rw [Nat.succ_mul]; omega⟩) := by rfl

/-- Setwise lift of the iterated $n$-ary product `gIter k` to tuples of subsets. -/
def gIterSet {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R] (k : ℕ)
    (S : Fin (k * (n - 1) + 1) → Set R) : Set R :=
  {z | ∃ a : Fin (k * (n - 1) + 1) → R, (∀ i, a i ∈ S i) ∧ gIter (m := m) (n := n) k a = z}

lemma gIterSet_def {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R] (k : ℕ)
    (S : Fin (k * (n - 1) + 1) → Set R) :
    gIterSet (m := m) (n := n) k S =
      {z | ∃ a : Fin (k * (n - 1) + 1) → R,
        (∀ i, a i ∈ S i) ∧ gIter (m := m) (n := n) k a = z} := by rfl

@[simp]
lemma mem_gIterSet {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R] {k : ℕ}
    {S : Fin (k * (n - 1) + 1) → Set R} {z : R} :
    z ∈ gIterSet (m := m) (n := n) k S ↔
      ∃ a : Fin (k * (n - 1) + 1) → R,
        (∀ i, a i ∈ S i) ∧ gIter (m := m) (n := n) k a = z := by rfl

/-- Induced binary hyperaddition `x ⊕ y = f(x, y, 0, ..., 0)` on a canonical $m$-ary hypergroup. -/
def binAdd {m : ℕ} {H : Type*} [CanonicalMAryHypergroup m H] (x y : H) : Set H :=
  CanonicalMAryHypergroup.hadd (pairPad (m := m) (0 : H) x y)

lemma binAdd_def {m : ℕ} {H : Type*} [CanonicalMAryHypergroup m H] (x y : H) :
    binAdd (m := m) x y = CanonicalMAryHypergroup.hadd (pairPad (m := m) (0 : H) x y) := by rfl

/-- Setwise lift of the induced binary hyperaddition `binAdd`. -/
def binAddSet {m : ℕ} {H : Type*} [CanonicalMAryHypergroup m H] (A B : Set H) : Set H :=
  ⋃ a ∈ A, ⋃ b ∈ B, binAdd (m := m) a b

lemma binAddSet_def {m : ℕ} {H : Type*} [CanonicalMAryHypergroup m H] (A B : Set H) :
    binAddSet (m := m) A B = ⋃ a ∈ A, ⋃ b ∈ B, binAdd (m := m) a b := by rfl

@[simp]
lemma mem_binAddSet {m : ℕ} {H : Type*} [CanonicalMAryHypergroup m H] {A B : Set H} {z : H} :
    z ∈ binAddSet (m := m) A B ↔ ∃ a ∈ A, ∃ b ∈ B, z ∈ binAdd (m := m) a b := by
  simp [binAddSet_def]

/-- Induced binary multiplication `x * y = g(x, y, 1, ..., 1)` on a commutative Krasner
$(m, n)$-hyperring. -/
def binMul {m n : ℕ} {R : Type*} [CommKrasnerMNHyperring m n R] (x y : R) : R :=
  KrasnerMNHyperring.hmul m (pairPad (m := n) (1 : R) x y)

lemma binMul_def {m n : ℕ} {R : Type*} [CommKrasnerMNHyperring m n R] (x y : R) :
    binMul (m := m) (n := n) x y =
      KrasnerMNHyperring.hmul m (pairPad (m := n) (1 : R) x y) := by rfl

/-- Binary powers `x^t` with respect to the induced multiplication `binMul`. -/
def binPow {m n : ℕ} {R : Type*} [CommKrasnerMNHyperring m n R] (x : R) : ℕ → R
  | 0 => 1
  | t + 1 => binMul (m := m) (n := n) (binPow (m := m) (n := n) x t) x

@[simp]
lemma binPow_zero {m n : ℕ} {R : Type*} [CommKrasnerMNHyperring m n R] (x : R) :
    binPow (m := m) (n := n) x 0 = 1 := by rfl

@[simp]
lemma binPow_succ {m n : ℕ} {R : Type*} [CommKrasnerMNHyperring m n R] (x : R) (t : ℕ) :
    binPow (m := m) (n := n) x (t + 1) =
      binMul (m := m) (n := n) (binPow (m := m) (n := n) x t) x := by rfl

/-! ### Section 4: Canonical $m$-Ary Hypergroup Calculus and Binary Reduction -/

private lemma pairPad_swap_zero_one {m : ℕ} {α : Type*} (hm : 2 ≤ m) (c a b : α) :
    pairPad (m := m) c b a =
      pairPad (m := m) c a b ∘ Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ := by
  funext k; simp only [pairPad_apply, Function.comp_apply]
  by_cases h0 : k = ⟨0, by omega⟩
  · subst h0; simp
  · by_cases h1 : k = ⟨1, by omega⟩
    · subst h1; simp
    · rw [Equiv.swap_apply_of_ne_of_ne h0 h1]
      simp [show k.val ≠ 0 from fun h ↦ h0 (Fin.ext h),
        show k.val ≠ 1 from fun h ↦ h1 (Fin.ext h)]

private lemma lastPad_eq_pairPad_comp {m : ℕ} {α : Type*} (hm : 2 ≤ m) (c a b : α) :
    (fun k : Fin m ↦ if k.val = 0 then a else if k.val = m - 1 then b else c) =
      pairPad (m := m) c a b ∘ Equiv.swap ⟨1, by omega⟩ ⟨m - 1, by omega⟩ := by
  funext k; simp only [Function.comp_apply, pairPad_apply]
  by_cases h0 : k = ⟨0, by omega⟩
  · subst h0
    have h1 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by intro h; simp at h
    have h2 : (⟨0, by omega⟩ : Fin m) ≠ ⟨m - 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; simp
  · by_cases hm1 : k = ⟨m - 1, by omega⟩
    · subst hm1; rw [Equiv.swap_apply_right]; simp [show m - 1 ≠ 0 by omega]
    · by_cases h1 : k = ⟨1, by omega⟩
      · subst h1; rw [Equiv.swap_apply_left]
        have hne : (1 : ℕ) ≠ m - 1 := fun h ↦ hm1 (Fin.ext h)
        simp [hne, show m - 1 ≠ 0 by omega, Ne.symm hne]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 hm1]
        simp [show k.val ≠ 0 from fun h ↦ h0 (Fin.ext h),
          show k.val ≠ 1 from fun h ↦ h1 (Fin.ext h),
          show k.val ≠ m - 1 from fun h ↦ hm1 (Fin.ext h)]

namespace CanonicalMAryHypergroup

section Basic
variable {m : ℕ} {H : Type*} [CanonicalMAryHypergroup m H]

/-- The induced binary hyperaddition `binAdd` is nonempty. -/
theorem binAdd_nonempty (a b : H) : (binAdd (m := m) a b).Nonempty :=
  hadd_nonempty _

/-- The induced binary hyperaddition `binAdd` is commutative. -/
theorem binAdd_comm (a b : H) : binAdd (m := m) a b = binAdd (m := m) b a := by
  rw [binAdd_def, binAdd_def, pairPad_swap_zero_one (two_le (m := m) (H := H)), hadd_comm]

/-- `0` is a right scalar identity for `binAdd`. -/
@[simp]
theorem binAdd_zero (a : H) : binAdd (m := m) a 0 = {a} := by
  rw [binAdd_def, pairPad_right_eq_singlePad, hadd_zero]

/-- `0` is a left scalar identity for `binAdd`. -/
@[simp]
theorem zero_binAdd (a : H) : binAdd (m := m) 0 a = {a} := by
  rw [binAdd_comm, binAdd_zero]

/-- `0 ∈ binAdd a b` if and only if `b = -a`. -/
@[simp]
theorem zero_mem_binAdd_iff (a b : H) : (0 : H) ∈ binAdd (m := m) a b ↔ b = -a :=
  ⟨neg_unique a b, fun h ↦ h ▸ zero_mem_hadd_neg a⟩

/-- Negation of `0` is `0`. -/
@[simp]
theorem neg_zero' : -(0 : H) = 0 := by
  have h : (0 : H) ∈ binAdd (m := m) 0 0 := by simp
  exact ((zero_mem_binAdd_iff (m := m) 0 0).mp h).symm

/-- Negation is involutive: `-(-a) = a`. -/
@[simp]
theorem neg_neg' (a : H) : -(-a) = a := by
  have h : (0 : H) ∈ binAdd (m := m) (-a) a := by
    rw [binAdd_comm]; exact zero_mem_hadd_neg a
  exact ((zero_mem_binAdd_iff (m := m) (-a) a).mp h).symm

/-- Reversibility for `binAdd`: `z ∈ binAdd a b` implies `a ∈ binAdd z (-b)`. -/
theorem binAdd_rev_left {a b z : H} (hz : z ∈ binAdd (m := m) a b) :
    a ∈ binAdd (m := m) z (-b) := by
  have hm := two_le (m := m) (H := H)
  have hrev := hadd_rev z (pairPad (0 : H) a b) ⟨0, by omega⟩ hz
  have hupd : Function.update (fun j : Fin m ↦ -(pairPad (0 : H) a b j)) ⟨0, by omega⟩ z =
      pairPad (0 : H) z (-b) := by
    funext k
    by_cases h0 : k = ⟨0, by omega⟩
    · subst h0; simp
    · rw [Function.update_of_ne h0]
      simp only [pairPad_apply, show k.val ≠ 0 from fun h ↦ h0 (Fin.ext h), ↓reduceIte]
      split_ifs
      · rfl
      · exact neg_zero' (m := m)
  rw [hupd] at hrev
  simpa [binAdd_def] using hrev

/-- Reversibility for `binAdd` in the right argument: `z ∈ binAdd a b` implies `b ∈ binAdd z (-a)`.
-/
theorem binAdd_rev_right {a b z : H} (hz : z ∈ binAdd (m := m) a b) :
    b ∈ binAdd (m := m) z (-a) := by
  rw [binAdd_comm] at hz; exact binAdd_rev_left hz

/-- Symmetric characterization of `binAdd` via reversibility. -/
theorem mem_binAdd_iff_rev_left (a b z : H) :
    z ∈ binAdd (m := m) a b ↔ a ∈ binAdd (m := m) z (-b) :=
  ⟨binAdd_rev_left, fun h ↦ by simpa [neg_neg' (m := m)] using binAdd_rev_left h⟩

/-- Associativity of the induced binary hyperaddition `binAdd`. -/
theorem binAdd_assoc (a b c : H) :
    (⋃ y ∈ binAdd (m := m) a b, binAdd (m := m) y c) =
      ⋃ y ∈ binAdd (m := m) b c, binAdd (m := m) a y := by
  have hm := two_le (m := m) (H := H)
  let x : Fin (2 * m - 1) → H := fun k ↦
    if k.val = 0 then a else if k.val = m - 1 then b else if k.val = m then c else 0
  have hassoc := hadd_assoc x ⟨0, by omega⟩ ⟨m - 1, by omega⟩
  have hlast : ∀ u v : H,
      hadd (m := m) (fun k : Fin m ↦ if k.val = 0 then u else if k.val = m - 1 then v else 0) =
        binAdd (m := m) u v := fun u v ↦ by
    rw [lastPad_eq_pairPad_comp hm, hadd_comm, binAdd_def]
  have hlhs : sliceApply hadd x ⟨0, by omega⟩ =
      ⋃ y ∈ binAdd (m := m) a b, binAdd (m := m) y c := by
    rw [sliceApply_def]
    have hinner : (fun r : Fin m ↦ x ⟨0 + r.val, by omega⟩) =
        fun r : Fin m ↦ if r.val = 0 then a else if r.val = m - 1 then b else 0 := by
      funext r; simp only [x, Nat.zero_add, show r.val ≠ m by omega, ↓reduceIte]
    rw [hinner, hlast]
    refine Set.iUnion₂_congr fun y _ ↦ ?_
    rw [binAdd_def]; congr 1; funext k; simp only [pairPad_apply, x]
    by_cases h0 : k.val = 0
    · simp [h0]
    · by_cases h1 : k.val = 1
      · simp [h1, show 1 + m - 1 = m by omega, show m ≠ 0 by omega, show m ≠ m - 1 by omega]
      · simp [h0, h1, show k.val + m - 1 ≠ 0 by omega, show k.val + m - 1 ≠ m - 1 by omega,
          show k.val + m - 1 ≠ m by omega]
  have hrhs : sliceApply hadd x ⟨m - 1, by omega⟩ =
      ⋃ y ∈ binAdd (m := m) b c, binAdd (m := m) a y := by
    rw [sliceApply_def]
    have hinner : (fun r : Fin m ↦ x ⟨m - 1 + r.val, by omega⟩) = pairPad (0 : H) b c := by
      funext r; simp only [x, pairPad_apply]
      by_cases h0 : r.val = 0
      · simp [h0, show m - 1 ≠ 0 by omega]
      · by_cases h1 : r.val = 1
        · simp [h1, show m - 1 + 1 = m by omega, show m ≠ 0 by omega,
            show m ≠ m - 1 by omega]
        · simp [h0, h1, show m - 1 + r.val ≠ m by omega]
    rw [hinner, ← binAdd_def]
    refine Set.iUnion₂_congr fun y _ ↦ ?_
    rw [← hlast]; congr 1; funext k
    by_cases hlt : k.val < m - 1
    · by_cases h0 : k.val = 0
      · simp [h0, x, show m - 1 ≠ 0 by omega]
      · simp [hlt, h0, show k.val ≠ m - 1 by omega, show k.val ≠ m by omega, x]
    · simp [show k.val = m - 1 by omega, show m - 1 ≠ 0 by omega]
  rw [← hlhs, ← hrhs, hassoc]

/-- Induced binary `AddCanonicalHypergroup` structure on a canonical $m$-ary hypergroup. -/
@[instance_reducible]
def toAddCanonicalHypergroup : AddCanonicalHypergroup H where
  hadd := binAdd (m := m)
  zero := 0
  neg := Neg.neg
  hadd_nonempty := binAdd_nonempty (m := m)
  hadd_assoc a b c := by
    change (⋃ y ∈ binAdd (m := m) a b, binAdd (m := m) y c) =
      ⋃ y ∈ binAdd (m := m) b c, binAdd (m := m) a y
    exact binAdd_assoc (m := m) a b c
  zero_hadd := zero_binAdd (m := m)
  hadd_zero := binAdd_zero (m := m)
  mem_hadd_rev {x y z} hz := ⟨binAdd_rev_left (m := m) hz, by
    rw [binAdd_comm (m := m)]; exact binAdd_rev_right (m := m) hz⟩
  hadd_comm := binAdd_comm (m := m)

/-- Negating every element of `hadd x` equals `hadd (fun i ↦ -(x i))`. -/
theorem image_neg_hadd (x : Fin m → H) :
    (fun z ↦ -z) '' hadd x = hadd (fun i ↦ -(x i)) := by
  have hm := two_le (m := m) (H := H)
  have hsub : ∀ y : Fin m → H, (fun z ↦ -z) '' hadd y ⊆ hadd (fun i ↦ -(y i)) := by
    rintro y _ ⟨z, hz, rfl⟩
    let t : Fin (2 * m - 1) → H := fun k ↦
      if h : k.val < m then y ⟨k.val, h⟩ else if k.val = m then -z else 0
    have h0 : (0 : H) ∈ sliceApply hadd t ⟨0, by omega⟩ := by
      rw [mem_sliceApply]
      refine ⟨z, ?_, ?_⟩
      · convert hz using 2; funext r; simp [t]
      · have hfun : (fun k : Fin m ↦
            if k.val < 0 then t ⟨k.val, by omega⟩
            else if k.val = 0 then z
            else t ⟨k.val + m - 1, by omega⟩) = pairPad (0 : H) z (-z) := by
          funext k; simp only [pairPad_apply]
          by_cases h0' : k.val = 0
          · simp [h0']
          · by_cases h1 : k.val = 1
            · simp [h1, t, show 1 + m - 1 = m by omega]
            · simp [h0', h1, t, show ¬ (k.val + m - 1 < m) by omega,
                show k.val + m - 1 ≠ m by omega]
        rw [hfun]; exact zero_mem_hadd_neg z
    rw [hadd_assoc t ⟨0, by omega⟩ ⟨1, by omega⟩, mem_sliceApply] at h0
    rcases h0 with ⟨u, hu, h0u⟩
    have hpair : (fun k : Fin m ↦
        if k.val < 1 then t ⟨k.val, by omega⟩
        else if k.val = 1 then u
        else t ⟨k.val + m - 1, by omega⟩) = pairPad (0 : H) (y ⟨0, by omega⟩) u := by
      funext k; simp only [pairPad_apply]
      by_cases h0' : k.val = 0
      · simp [h0', t, show 0 < m by omega]
      · by_cases h1 : k.val = 1
        · simp [h1]
        · simp [h0', h1, show ¬ (k.val < 1) by omega, t,
            show ¬ (k.val + m - 1 < m) by omega, show k.val + m - 1 ≠ m by omega]
    rw [hpair] at h0u
    rw [neg_unique (y ⟨0, by omega⟩) u h0u] at hu
    have hrev := hadd_rev (-(y ⟨0, by omega⟩)) (fun r : Fin m ↦ t ⟨1 + r.val, by omega⟩)
      ⟨m - 1, by omega⟩ hu
    have hlast : t ⟨1 + (m - 1), by omega⟩ = -z := by
      simp [t, show 1 + (m - 1) = m by omega]
    dsimp only at hrev
    rw [hlast] at hrev
    let σ : Equiv.Perm (Fin m) :=
      { toFun := fun k ↦ ⟨(k.val + 1) % m, Nat.mod_lt _ (by omega)⟩
        invFun := fun k ↦ ⟨(k.val + (m - 1)) % m, Nat.mod_lt _ (by omega)⟩
        left_inv := fun k ↦ Fin.ext (by
          dsimp; rw [Nat.mod_add_mod, show k.val + 1 + (m - 1) = k.val + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt])
        right_inv := fun k ↦ Fin.ext (by
          dsimp; rw [Nat.mod_add_mod, show k.val + (m - 1) + 1 = k.val + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]) }
    have hcomp : Function.update (fun j : Fin m ↦ -(t ⟨1 + j.val, by omega⟩))
        ⟨m - 1, by omega⟩ (-(y ⟨0, by omega⟩)) = (fun i ↦ -(y i)) ∘ σ := by
      funext k
      by_cases hkm : k = ⟨m - 1, by omega⟩
      · subst hkm; simp only [Function.update_self, Function.comp_apply, σ]
        congr 2; exact Fin.ext (by
          dsimp; rw [show m - 1 + 1 = m by omega, Nat.mod_self])
      · rw [Function.update_of_ne hkm]
        have hklt : k.val < m - 1 := by
          have := k.isLt; have : k.val ≠ m - 1 := fun h ↦ hkm (Fin.ext h); omega
        simp only [t, show 1 + k.val < m by omega, ↓reduceDIte, Function.comp_apply, σ]
        congr 2; exact Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)
    rw [hcomp, hadd_comm] at hrev; exact hrev
  apply Set.Subset.antisymm (hsub x)
  intro w hw
  refine ⟨-w, ?_, neg_neg' (m := m) w⟩
  have hmem := hsub (fun i ↦ -(x i)) ⟨w, hw, rfl⟩
  have hfn : (fun i ↦ -(-(x i))) = x := funext fun i ↦ neg_neg' (m := m) (x i)
  rwa [hfn] at hmem

/-- Step identity relating `hadd` of `(r + 1)`-prefix tuples to `binAdd`. -/
theorem hadd_prefix_succ (a : Fin m → H) (r : ℕ) (hr : r < m) :
    hadd (fun k : Fin m ↦ if k.val < r + 1 then a k else 0) =
      ⋃ y ∈ hadd (fun k : Fin m ↦ if k.val < r then a k else 0),
        binAdd (m := m) y (a ⟨r, hr⟩) := by
  have hm := two_le (m := m) (H := H)
  let x : Fin (2 * m - 1) → H := fun k ↦
    if h : k.val < r then a ⟨k.val, by omega⟩ else if k.val = m then a ⟨r, hr⟩ else 0
  have hassoc := hadd_assoc x ⟨0, by omega⟩ ⟨m - 1, by omega⟩
  have hlhs : sliceApply hadd x ⟨0, by omega⟩ =
      ⋃ y ∈ hadd (fun k : Fin m ↦ if k.val < r then a k else 0),
        binAdd (m := m) y (a ⟨r, hr⟩) := by
    rw [sliceApply_def]
    have hinner : (fun j : Fin m ↦ x ⟨0 + j.val, by omega⟩) =
        fun k : Fin m ↦ if k.val < r then a k else 0 := by
      funext k; simp only [x, Nat.zero_add, show k.val ≠ m by omega, ↓reduceIte]
      split_ifs <;> rfl
    rw [hinner]
    refine Set.iUnion₂_congr fun y _ ↦ ?_
    rw [binAdd_def]; congr 1; funext k; simp only [pairPad_apply, x]
    by_cases h0 : k.val = 0
    · simp [h0]
    · by_cases h1 : k.val = 1
      · simp [h1, show 1 + m - 1 = m by omega, show ¬ (m < r) by omega]
      · simp [h0, h1, show ¬ (k.val + m - 1 < r) by omega, show k.val + m - 1 ≠ m by omega]
  have hrhs : sliceApply hadd x ⟨m - 1, by omega⟩ =
      hadd (fun k : Fin m ↦ if k.val < r + 1 then a k else 0) := by
    rw [sliceApply_def]
    have hinner : (fun j : Fin m ↦ x ⟨m - 1 + j.val, by omega⟩) =
        singlePad (0 : H) (a ⟨r, hr⟩) ∘ Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ := by
      funext j; simp only [x, Function.comp_apply, singlePad_apply]
      by_cases h0 : j = ⟨0, by omega⟩
      · subst h0; simp [show ¬ (m - 1 < r) by omega, show m - 1 ≠ m by omega]
      · by_cases h1 : j = ⟨1, by omega⟩
        · subst h1; simp [show m - 1 + 1 = m by omega, show ¬ (m < r) by omega]
        · rw [Equiv.swap_apply_of_ne_of_ne h0 h1]
          have hj1 : j.val ≠ 1 := fun h ↦ h1 (Fin.ext h)
          simp [show j.val ≠ 0 from fun h ↦ h0 (Fin.ext h),
            show ¬ (m - 1 + j.val < r) by omega, show m - 1 + j.val ≠ m by omega]
    rw [hinner, hadd_comm, hadd_zero, Set.biUnion_singleton]
    let σ : Equiv.Perm (Fin m) := Equiv.swap ⟨r, hr⟩ ⟨m - 1, by omega⟩
    have houter : (fun k : Fin m ↦
        if k.val < m - 1 then x ⟨k.val, by omega⟩
        else if k.val = m - 1 then a ⟨r, hr⟩
        else x ⟨k.val + m - 1, by omega⟩) =
        (fun k : Fin m ↦ if k.val < r + 1 then a k else 0) ∘ σ := by
      funext k; simp only [Function.comp_apply, σ]
      by_cases hkm : k = ⟨m - 1, by omega⟩
      · subst hkm; rw [Equiv.swap_apply_right]; simp [Nat.lt_succ_self r]
      · have hltm : k.val < m - 1 := by
          have := k.isLt; have : k.val ≠ m - 1 := fun h ↦ hkm (Fin.ext h); omega
        by_cases hkr : k = ⟨r, hr⟩
        · subst hkr; rw [Equiv.swap_apply_left]
          dsimp at hltm
          simp [hltm, x, show r ≠ m by omega, show ¬ (m - 1 < r + 1) by omega]
        · rw [Equiv.swap_apply_of_ne_of_ne hkr hkm]
          have hkrv : k.val ≠ r := fun h ↦ hkr (Fin.ext h)
          simp only [hltm, ↓reduceIte, x, show k.val ≠ m by omega]
          split_ifs with h1 h2
          · rfl
          · omega
          · omega
          · rfl
    rw [houter, hadd_comm]
  rw [← hrhs, ← hassoc, hlhs]

/-- Any subset containing `0` and closed under `binAdd` is closed under `hadd`. -/
theorem hadd_subset_of_binAdd_closed {S : Set H} (h0 : (0 : H) ∈ S)
    (hbin : ∀ a ∈ S, ∀ b ∈ S, binAdd (m := m) a b ⊆ S)
    {a : Fin m → H} (ha : ∀ i, a i ∈ S) : hadd a ⊆ S := by
  have hstep : ∀ r (hr : r ≤ m),
      hadd (fun k : Fin m ↦ if k.val < r then a k else 0) ⊆ S := by
    intro r
    induction r with
    | zero =>
      intro _
      have hfun : (fun k : Fin m ↦ if k.val < 0 then a k else (0 : H)) = singlePad (0 : H) 0 := by
        funext k; simp [singlePad_apply]
      rw [hfun, hadd_zero]; exact Set.singleton_subset_iff.mpr h0
    | succ r ih =>
      intro hr
      rw [hadd_prefix_succ a r (by omega)]
      exact Set.iUnion₂_subset fun y hy ↦ hbin y (ih (by omega) hy) (a ⟨r, by omega⟩) (ha _)
  convert hstep m le_rfl using 2
  funext k; simp [k.isLt]

end Basic
end CanonicalMAryHypergroup

/-! ### Section 5: Commutative Krasner $(m, n)$-Hyperring Multiplicative Calculus -/

namespace CommKrasnerMNHyperring

section MulCalc
variable {m n : ℕ} {R : Type*} [CommKrasnerMNHyperring m n R]

/-- Induced binary multiplication `binMul` is commutative. -/
theorem binMul_comm (a b : R) : binMul (m := m) (n := n) a b = binMul (m := m) (n := n) b a := by
  rw [binMul_def, binMul_def,
    pairPad_swap_zero_one (KrasnerMNHyperring.two_le_mul (m := m) (n := n) (R := R)), hmul_comm]

/-- `1` is a right identity for `binMul`. -/
@[simp]
theorem binMul_one (a : R) : binMul (m := m) (n := n) a 1 = a := by
  rw [binMul_def, pairPad_right_eq_singlePad, hmul_one]

/-- `1` is a left identity for `binMul`. -/
@[simp]
theorem one_binMul (a : R) : binMul (m := m) (n := n) 1 a = a := by
  rw [binMul_comm, binMul_one]

/-- `0` is a right zero for `binMul`. -/
@[simp]
theorem binMul_zero (a : R) : binMul (m := m) (n := n) a 0 = 0 := by
  have hn := KrasnerMNHyperring.two_le_mul (m := m) (n := n) (R := R)
  rw [binMul_def]
  exact KrasnerMNHyperring.hmul_zero (m := m) _ ⟨1, by omega⟩ (by simp)

/-- `0` is a left zero for `binMul`. -/
@[simp]
theorem zero_binMul (a : R) : binMul (m := m) (n := n) 0 a = 0 := by
  rw [binMul_comm, binMul_zero]

/-- Induced binary multiplication `binMul` is associative. -/
theorem binMul_assoc (a b c : R) :
    binMul (m := m) (n := n) (binMul (m := m) (n := n) a b) c =
      binMul (m := m) (n := n) a (binMul (m := m) (n := n) b c) := by
  have hn := KrasnerMNHyperring.two_le_mul (m := m) (n := n) (R := R)
  let x : Fin (2 * n - 1) → R := fun k ↦
    if k.val = 0 then a else if k.val = n - 1 then b else if k.val = n then c else 1
  have hassoc := KrasnerMNHyperring.hmul_assoc (m := m) x ⟨0, by omega⟩ ⟨n - 1, by omega⟩
  have hlast : ∀ u v : R,
      KrasnerMNHyperring.hmul m
          (fun k : Fin n ↦ if k.val = 0 then u else if k.val = n - 1 then v else 1) =
        binMul (m := m) (n := n) u v := fun u v ↦ by
    rw [lastPad_eq_pairPad_comp hn, hmul_comm, binMul_def]
  have hlhs : mulSliceApply (KrasnerMNHyperring.hmul m) x ⟨0, by omega⟩ =
      binMul (m := m) (n := n) (binMul (m := m) (n := n) a b) c := by
    rw [mulSliceApply_def]
    have hinner : (fun r : Fin n ↦ x ⟨0 + r.val, by omega⟩) =
        fun r : Fin n ↦ if r.val = 0 then a else if r.val = n - 1 then b else 1 := by
      funext r; simp only [x, Nat.zero_add, show r.val ≠ n by omega, ↓reduceIte]
    rw [hinner, hlast, binMul_def]
    congr 1; funext k; simp only [pairPad_apply, x]
    by_cases h0 : k.val = 0
    · simp [h0]
    · by_cases h1 : k.val = 1
      · simp [h1, show 1 + n - 1 = n by omega, show n ≠ 0 by omega, show n ≠ n - 1 by omega]
      · simp [h0, h1, show k.val + n - 1 ≠ 0 by omega, show k.val + n - 1 ≠ n - 1 by omega,
          show k.val + n - 1 ≠ n by omega]
  have hrhs : mulSliceApply (KrasnerMNHyperring.hmul m) x ⟨n - 1, by omega⟩ =
      binMul (m := m) (n := n) a (binMul (m := m) (n := n) b c) := by
    rw [mulSliceApply_def]
    have hinner : (fun r : Fin n ↦ x ⟨n - 1 + r.val, by omega⟩) = pairPad (1 : R) b c := by
      funext r; simp only [x, pairPad_apply]
      by_cases h0 : r.val = 0
      · simp [h0, show n - 1 ≠ 0 by omega]
      · by_cases h1 : r.val = 1
        · simp [h1, show n - 1 + 1 = n by omega, show n ≠ 0 by omega,
            show n ≠ n - 1 by omega]
        · simp [h0, h1, show n - 1 + r.val ≠ n by omega]
    rw [hinner, ← binMul_def, ← hlast a (binMul (m := m) (n := n) b c)]; congr 1; funext k
    by_cases hlt : k.val < n - 1
    · by_cases h0 : k.val = 0
      · simp [h0, x, show n - 1 ≠ 0 by omega]
      · simp [hlt, h0, show k.val ≠ n - 1 by omega, show k.val ≠ n by omega, x]
    · simp [show k.val = n - 1 by omega, show n - 1 ≠ 0 by omega]
  rw [← hlhs, ← hrhs, hassoc]

/-- Induced `CommMonoidWithZero` structure on `R` given by `(binMul, 1, 0)`. -/
@[instance_reducible]
def toCommMonoidWithZero : CommMonoidWithZero R where
  mul := binMul (m := m) (n := n)
  mul_assoc := binMul_assoc (m := m) (n := n)
  one := 1
  one_mul := one_binMul (m := m) (n := n)
  mul_one := binMul_one (m := m) (n := n)
  mul_comm := binMul_comm (m := m) (n := n)
  zero := 0
  zero_mul := zero_binMul (m := m) (n := n)
  mul_zero := binMul_zero (m := m) (n := n)

/-- Left distributivity of `binMul` over `binAdd`. -/
theorem image_binMul_left_binAdd (x y z : R) :
    (binMul (m := m) (n := n) x ·) '' binAdd (m := m) y z =
      binAdd (m := m) (binMul (m := m) (n := n) x y) (binMul (m := m) (n := n) x z) := by
  have hn := KrasnerMNHyperring.two_le_mul (m := m) (n := n) (R := R)
  have hdist := KrasnerMNHyperring.hmul_hadd (m := m) (n := n)
    (pairPad (m := n) (1 : R) x 1) ⟨1, by omega⟩ (pairPad (m := m) (0 : R) y z)
  have hupd : ∀ u : R,
      Function.update (pairPad (m := n) (1 : R) x 1) ⟨1, by omega⟩ u =
        pairPad (m := n) (1 : R) x u := by
    intro u; funext k
    by_cases h1 : k = ⟨1, by omega⟩
    · subst h1; simp
    · rw [Function.update_of_ne h1]
      simp [pairPad_apply, show k.val ≠ 1 from fun h ↦ h1 (Fin.ext h)]
  have hrhs : (fun j : Fin m ↦
      KrasnerMNHyperring.hmul m
        (Function.update (pairPad (m := n) (1 : R) x 1) ⟨1, by omega⟩
          (pairPad (m := m) (0 : R) y z j))) =
      pairPad (m := m) (0 : R) (binMul (m := m) (n := n) x y) (binMul (m := m) (n := n) x z) := by
    funext j; rw [hupd]; simp only [pairPad_apply]
    by_cases h0 : j.val = 0
    · simp [h0, binMul_def]
    · by_cases h1 : j.val = 1
      · simp [h1, binMul_def]
      · simp only [h0, h1, ↓reduceIte]; exact binMul_zero (m := m) (n := n) x
  rw [binAdd_def, binAdd_def, ← hrhs]
  have hlhs : (fun u ↦ binMul (m := m) (n := n) x u) =
      fun u ↦ KrasnerMNHyperring.hmul m
        (Function.update (pairPad (m := n) (1 : R) x 1) ⟨1, by omega⟩ u) := by
    funext u; rw [hupd, binMul_def]
  rw [hlhs]; exact hdist

/-- Right distributivity of `binMul` over `binAdd`. -/
theorem image_binMul_right_binAdd (x y z : R) :
    (fun w ↦ binMul (m := m) (n := n) w z) '' binAdd (m := m) x y =
      binAdd (m := m) (binMul (m := m) (n := n) x z) (binMul (m := m) (n := n) y z) := by
  simpa [binMul_comm (m := m) (n := n)] using image_binMul_left_binAdd (m := m) (n := n) z x y

/-- Induced binary `CommKrasnerHyperring` structure on a commutative Krasner $(m, n)$-hyperring. -/
@[instance_reducible]
def toCommKrasnerHyperring : CommKrasnerHyperring R where
  toAddCanonicalHypergroup := CanonicalMAryHypergroup.toAddCanonicalHypergroup (m := m)
  mul := binMul (m := m) (n := n)
  mul_assoc := binMul_assoc (m := m) (n := n)
  one := 1
  one_mul := one_binMul (m := m) (n := n)
  mul_one := binMul_one (m := m) (n := n)
  mul_comm := binMul_comm (m := m) (n := n)
  zero_mul := zero_binMul (m := m) (n := n)
  mul_zero := binMul_zero (m := m) (n := n)
  mul_hadd := image_binMul_left_binAdd (m := m) (n := n)
  hadd_mul := image_binMul_right_binAdd (m := m) (n := n)

/-- Sign rule `(-x) * y = -(x * y)` for `binMul`. -/
theorem neg_binMul (x y : R) :
    binMul (m := m) (n := n) (-x) y = -(binMul (m := m) (n := n) x y) := by
  have h0 : (0 : R) ∈ (fun w ↦ binMul (m := m) (n := n) w y) '' binAdd (m := m) x (-x) :=
    ⟨0, CanonicalMAryHypergroup.zero_mem_hadd_neg x, zero_binMul (m := m) (n := n) y⟩
  rw [image_binMul_right_binAdd, CanonicalMAryHypergroup.zero_mem_binAdd_iff] at h0
  exact h0

/-- Sign rule `x * (-y) = -(x * y)` for `binMul`. -/
theorem binMul_neg (x y : R) :
    binMul (m := m) (n := n) x (-y) = -(binMul (m := m) (n := n) x y) := by
  rw [binMul_comm, neg_binMul, binMul_comm]

/-- Finite product in `R` with respect to the induced commutative monoid `(binMul, 1)`. -/
def finsetProd {ι : Type*} (s : Finset ι) (f : ι → R) : R :=
  let _ := (toCommMonoidWithZero (m := m) (n := n) (R := R)).toCommMonoid
  ∏ i ∈ s, f i

lemma finsetProd_def {ι : Type*} (s : Finset ι) (f : ι → R) :
    finsetProd (m := m) (n := n) s f =
      @Finset.prod ι R (toCommMonoidWithZero (m := m) (n := n)).toCommMonoid s f := by rfl

@[simp]
lemma finsetProd_empty {ι : Type*} (f : ι → R) :
    finsetProd (m := m) (n := n) (∅ : Finset ι) f = 1 := by
  let _ := (toCommMonoidWithZero (m := m) (n := n) (R := R)).toCommMonoid
  exact Finset.prod_empty

@[simp]
lemma finsetProd_singleton {ι : Type*} (a : ι) (f : ι → R) :
    finsetProd (m := m) (n := n) {a} f = f a := by
  let _ := (toCommMonoidWithZero (m := m) (n := n) (R := R)).toCommMonoid
  exact Finset.prod_singleton f a

lemma finsetProd_insert {ι : Type*} [DecidableEq ι] {a : ι} {s : Finset ι} (ha : a ∉ s)
    (f : ι → R) :
    finsetProd (m := m) (n := n) (insert a s) f =
      binMul (m := m) (n := n) (f a) (finsetProd (m := m) (n := n) s f) := by
  let _ := (toCommMonoidWithZero (m := m) (n := n) (R := R)).toCommMonoid
  exact Finset.prod_insert ha

lemma finsetProd_union {ι : Type*} [DecidableEq ι] {s₁ s₂ : Finset ι} (h : Disjoint s₁ s₂)
    (f : ι → R) :
    finsetProd (m := m) (n := n) (s₁ ∪ s₂) f =
      binMul (m := m) (n := n) (finsetProd (m := m) (n := n) s₁ f)
        (finsetProd (m := m) (n := n) s₂ f) := by
  let _ := (toCommMonoidWithZero (m := m) (n := n) (R := R)).toCommMonoid
  exact Finset.prod_union h

lemma finsetProd_congr {ι : Type*} {s₁ s₂ : Finset ι} (hs : s₁ = s₂) {f g : ι → R}
    (h : ∀ x ∈ s₂, f x = g x) :
    finsetProd (m := m) (n := n) s₁ f = finsetProd (m := m) (n := n) s₂ g := by
  let _ := (toCommMonoidWithZero (m := m) (n := n) (R := R)).toCommMonoid
  exact Finset.prod_congr hs h

lemma finsetProd_image {ι κ : Type*} [DecidableEq ι] {s : Finset κ} {g : κ → ι}
    (hg : Set.InjOn g s) (f : ι → R) :
    finsetProd (m := m) (n := n) (s.image g) f =
      finsetProd (m := m) (n := n) s (fun x ↦ f (g x)) := by
  let _ := (toCommMonoidWithZero (m := m) (n := n) (R := R)).toCommMonoid
  exact Finset.prod_image hg

lemma finsetProd_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (f : κ → R) :
    finsetProd (m := m) (n := n) Finset.univ (fun i ↦ f (e i)) =
      finsetProd (m := m) (n := n) Finset.univ f := by
  let _ := (toCommMonoidWithZero (m := m) (n := n) (R := R)).toCommMonoid
  exact Fintype.prod_equiv e _ f (fun _ ↦ rfl)

lemma finsetProd_const_one {ι : Type*} (s : Finset ι) :
    finsetProd (m := m) (n := n) s (fun _ ↦ (1 : R)) = 1 := by
  let _ := (toCommMonoidWithZero (m := m) (n := n) (R := R)).toCommMonoid
  exact Finset.prod_const_one

lemma binPow_eq_pow (x : R) (t : ℕ) :
    binPow (m := m) (n := n) x t =
      @HPow.hPow R ℕ R (@instHPow R ℕ (toCommMonoidWithZero (m := m) (n := n)).toMonoid.toPow)
        x t := by
  let _ := (toCommMonoidWithZero (m := m) (n := n) (R := R)).toCommMonoid
  induction t with
  | zero => exact (pow_zero x).symm
  | succ t ih => rw [binPow_succ, ih]; exact (pow_succ x t).symm

lemma binPow_one (x : R) : binPow (m := m) (n := n) x 1 = x := by
  simp [binPow_succ, binPow_zero]

lemma binPow_add (x : R) (a b : ℕ) :
    binPow (m := m) (n := n) x (a + b) =
      binMul (m := m) (n := n) (binPow (m := m) (n := n) x a)
        (binPow (m := m) (n := n) x b) := by
  let _ := (toCommMonoidWithZero (m := m) (n := n) (R := R)).toCommMonoid
  simp only [binPow_eq_pow]; exact pow_add x a b

lemma binPow_mul (x : R) (a b : ℕ) :
    binPow (m := m) (n := n) x (a * b) =
      binPow (m := m) (n := n) (binPow (m := m) (n := n) x a) b := by
  let _ := (toCommMonoidWithZero (m := m) (n := n) (R := R)).toCommMonoid
  simp only [binPow_eq_pow]; exact pow_mul x a b

lemma binMul_binPow (x y : R) (t : ℕ) :
    binPow (m := m) (n := n) (binMul (m := m) (n := n) x y) t =
      binMul (m := m) (n := n) (binPow (m := m) (n := n) x t)
        (binPow (m := m) (n := n) y t) := by
  let _ := (toCommMonoidWithZero (m := m) (n := n) (R := R)).toCommMonoid
  simp only [binPow_eq_pow]; exact mul_pow x y t

lemma binPow_one_base (t : ℕ) : binPow (m := m) (n := n) (1 : R) t = 1 := by
  let _ := (toCommMonoidWithZero (m := m) (n := n) (R := R)).toCommMonoid
  simp only [binPow_eq_pow]; exact one_pow t

lemma finsetProd_binPow {ι : Type*} (s : Finset ι) (f : ι → R) (t : ℕ) :
    binPow (m := m) (n := n) (finsetProd (m := m) (n := n) s f) t =
      finsetProd (m := m) (n := n) s (fun i ↦ binPow (m := m) (n := n) (f i) t) := by
  let _ := (toCommMonoidWithZero (m := m) (n := n) (R := R)).toCommMonoid
  simp only [binPow_eq_pow, finsetProd_def]; exact (Finset.prod_pow s t f).symm

lemma finsetProd_const {ι : Type*} (s : Finset ι) (x : R) :
    finsetProd (m := m) (n := n) s (fun _ ↦ x) = binPow (m := m) (n := n) x s.card := by
  let _ := (toCommMonoidWithZero (m := m) (n := n) (R := R)).toCommMonoid
  simp only [binPow_eq_pow, finsetProd_def]; exact Finset.prod_const x

/-- Step identity for prefix tuples under `hmul`. -/
theorem hmul_prefix_succ (a : Fin n → R) (r : ℕ) (hr : r < n) :
    KrasnerMNHyperring.hmul m (fun k : Fin n ↦ if k.val < r + 1 then a k else 1) =
      binMul (m := m) (n := n)
        (KrasnerMNHyperring.hmul m (fun k : Fin n ↦ if k.val < r then a k else 1))
        (a ⟨r, hr⟩) := by
  have hn := KrasnerMNHyperring.two_le_mul (m := m) (n := n) (R := R)
  let x : Fin (2 * n - 1) → R := fun k ↦
    if h : k.val < r then a ⟨k.val, by omega⟩ else if k.val = n then a ⟨r, hr⟩ else 1
  have hassoc := KrasnerMNHyperring.hmul_assoc (m := m) x ⟨0, by omega⟩ ⟨n - 1, by omega⟩
  have hlhs : mulSliceApply (KrasnerMNHyperring.hmul m) x ⟨0, by omega⟩ =
      binMul (m := m) (n := n)
        (KrasnerMNHyperring.hmul m (fun k : Fin n ↦ if k.val < r then a k else 1))
        (a ⟨r, hr⟩) := by
    rw [mulSliceApply_def]
    have hinner : (fun j : Fin n ↦ x ⟨0 + j.val, by omega⟩) =
        fun k : Fin n ↦ if k.val < r then a k else 1 := by
      funext k; simp only [x, Nat.zero_add, show k.val ≠ n by omega, ↓reduceIte]; split_ifs <;> rfl
    rw [hinner, binMul_def]; congr 1; funext k; simp only [pairPad_apply, x]
    by_cases h0 : k.val = 0
    · simp [h0]
    · by_cases h1 : k.val = 1
      · simp [h1, show 1 + n - 1 = n by omega, show ¬ (n < r) by omega]
      · simp [h0, h1, show ¬ (k.val + n - 1 < r) by omega, show k.val + n - 1 ≠ n by omega]
  have hrhs : mulSliceApply (KrasnerMNHyperring.hmul m) x ⟨n - 1, by omega⟩ =
      KrasnerMNHyperring.hmul m (fun k : Fin n ↦ if k.val < r + 1 then a k else 1) := by
    rw [mulSliceApply_def]
    have hinner : (fun j : Fin n ↦ x ⟨n - 1 + j.val, by omega⟩) =
        singlePad (1 : R) (a ⟨r, hr⟩) ∘ Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ := by
      funext j; simp only [x, Function.comp_apply, singlePad_apply]
      by_cases h0 : j = ⟨0, by omega⟩
      · subst h0; simp [show ¬ (n - 1 < r) by omega, show n - 1 ≠ n by omega]
      · by_cases h1 : j = ⟨1, by omega⟩
        · subst h1; simp [show n - 1 + 1 = n by omega, show ¬ (n < r) by omega]
        · rw [Equiv.swap_apply_of_ne_of_ne h0 h1]
          have hj1 : j.val ≠ 1 := fun h ↦ h1 (Fin.ext h)
          simp [show j.val ≠ 0 from fun h ↦ h0 (Fin.ext h),
            show ¬ (n - 1 + j.val < r) by omega, show n - 1 + j.val ≠ n by omega]
    rw [hinner, hmul_comm, hmul_one]
    let σ : Equiv.Perm (Fin n) := Equiv.swap ⟨r, hr⟩ ⟨n - 1, by omega⟩
    have houter : (fun k : Fin n ↦
        if k.val < n - 1 then x ⟨k.val, by omega⟩
        else if k.val = n - 1 then a ⟨r, hr⟩
        else x ⟨k.val + n - 1, by omega⟩) =
        (fun k : Fin n ↦ if k.val < r + 1 then a k else 1) ∘ σ := by
      funext k; simp only [Function.comp_apply, σ]
      by_cases hkn : k = ⟨n - 1, by omega⟩
      · subst hkn; rw [Equiv.swap_apply_right]; simp [Nat.lt_succ_self r]
      · have hltn : k.val < n - 1 := by
          have := k.isLt; have : k.val ≠ n - 1 := fun h ↦ hkn (Fin.ext h); omega
        by_cases hkr : k = ⟨r, hr⟩
        · subst hkr; rw [Equiv.swap_apply_left]
          dsimp at hltn
          simp [hltn, x, show r ≠ n by omega, show ¬ (n - 1 < r + 1) by omega]
        · rw [Equiv.swap_apply_of_ne_of_ne hkr hkn]
          have hkrv : k.val ≠ r := fun h ↦ hkr (Fin.ext h)
          simp only [hltn, ↓reduceIte, x, show k.val ≠ n by omega]
          split_ifs with h1 h2
          · rfl
          · omega
          · omega
          · rfl
    rw [houter, hmul_comm]
  rw [← hrhs, ← hassoc, hlhs]

/-- The $n$-ary multiplication `hmul` equals the finite product `finsetProd Finset.univ` over
`binMul`. -/
theorem hmul_eq_finsetProd (a : Fin n → R) :
    KrasnerMNHyperring.hmul m a = finsetProd (m := m) (n := n) Finset.univ a := by
  have hstep : ∀ r (hr : r ≤ n),
      KrasnerMNHyperring.hmul m (fun k : Fin n ↦ if k.val < r then a k else 1) =
        finsetProd (m := m) (n := n) (Finset.univ.filter fun k : Fin n ↦ k.val < r) a := by
    intro r
    induction r with
    | zero =>
      intro _
      have hfun : (fun k : Fin n ↦ if k.val < 0 then a k else (1 : R)) = singlePad (1 : R) 1 := by
        funext k; simp [singlePad_apply]
      rw [hfun, hmul_one]
      have hemp : (Finset.univ.filter fun k : Fin n ↦ k.val < 0) = ∅ := by ext k; simp
      rw [hemp, finsetProd_empty]
    | succ r ih =>
      intro hr
      rw [hmul_prefix_succ a r (by omega), ih (by omega)]
      have hfilt : (Finset.univ.filter fun k : Fin n ↦ k.val < r + 1) =
          insert ⟨r, by omega⟩ (Finset.univ.filter fun k : Fin n ↦ k.val < r) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hnotmem : (⟨r, by omega⟩ : Fin n) ∉
          (Finset.univ.filter fun k : Fin n ↦ k.val < r) := by simp
      rw [hfilt, finsetProd_insert hnotmem, binMul_comm]
  have hfull := hstep n le_rfl
  have hfun : (fun k : Fin n ↦ if k.val < n then a k else (1 : R)) = a := by
    funext k; simp
  have hfilt : (Finset.univ.filter fun k : Fin n ↦ k.val < n) = Finset.univ := by
    ext k; simp
  rwa [hfun, hfilt] at hfull

/-- The iterated $n$-ary product `gIter k a` equals `finsetProd Finset.univ a`. -/
theorem gIter_eq_finsetProd (k : ℕ) (a : Fin (k * (n - 1) + 1) → R) :
    gIter (m := m) (n := n) k a = finsetProd (m := m) (n := n) Finset.univ a := by
  have hn := KrasnerMNHyperring.two_le_mul (m := m) (n := n) (R := R)
  induction k with
  | zero =>
    rw [gIter_zero]
    have huniv : (Finset.univ : Finset (Fin (0 * (n - 1) + 1))) = {⟨0, by omega⟩} := by
      ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff]; omega
    rw [huniv, finsetProd_singleton]
  | succ k ih =>
    have hmul_eq : (k + 1) * (n - 1) = k * (n - 1) + (n - 1) := Nat.succ_mul k (n - 1)
    rw [gIter_succ, hmul_eq_finsetProd]
    have hsplit : (Finset.univ : Finset (Fin n)) =
        insert ⟨0, by omega⟩ (Finset.univ.filter fun j : Fin n ↦ j.val ≠ 0) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
        Fin.ext_iff, true_iff]; omega
    have hnotmem : (⟨0, by omega⟩ : Fin n) ∉
        (Finset.univ.filter fun j : Fin n ↦ j.val ≠ 0) := by simp
    rw [hsplit, finsetProd_insert hnotmem]
    simp only [↓reduceIte]
    rw [ih]
    let s₁ : Finset (Fin ((k + 1) * (n - 1) + 1)) :=
      Finset.univ.filter fun i ↦ i.val < k * (n - 1) + 1
    let s₂ : Finset (Fin ((k + 1) * (n - 1) + 1)) :=
      Finset.univ.filter fun i ↦ k * (n - 1) + 1 ≤ i.val
    have hdisj : Disjoint s₁ s₂ := by
      rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
    have hunion : s₁ ∪ s₂ = Finset.univ := by
      ext i; simp only [s₁, s₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]; omega
    have hs₁ : finsetProd (m := m) (n := n) Finset.univ
        (fun i : Fin (k * (n - 1) + 1) ↦ a ⟨i.val, by omega⟩) =
        finsetProd (m := m) (n := n) s₁ a := by
      let f₁ : Fin (k * (n - 1) + 1) → Fin ((k + 1) * (n - 1) + 1) := fun i ↦ ⟨i.val, by omega⟩
      have himg : Finset.univ.image f₁ = s₁ := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, s₁, Finset.mem_filter,
          f₁, Fin.ext_iff]
        exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ i.isLt, fun hx ↦ ⟨⟨x.val, hx⟩, rfl⟩⟩
      have hinj : Set.InjOn f₁ (Finset.univ : Finset (Fin (k * (n - 1) + 1))) :=
        fun _ _ _ _ h ↦ by simpa [f₁, Fin.ext_iff] using h
      rw [← himg, finsetProd_image hinj]
    have hs₂ : finsetProd (m := m) (n := n) (Finset.univ.filter fun j : Fin n ↦ j.val ≠ 0)
        (fun j : Fin n ↦ if j.val = 0 then
            finsetProd (m := m) (n := n) Finset.univ
              (fun i : Fin (k * (n - 1) + 1) ↦ a ⟨i.val, by omega⟩)
          else a ⟨k * (n - 1) + j.val, by omega⟩) =
        finsetProd (m := m) (n := n) s₂ a := by
      let f₂ : Fin n → Fin ((k + 1) * (n - 1) + 1) := fun j ↦
        if h : k * (n - 1) + j.val < (k + 1) * (n - 1) + 1 then ⟨k * (n - 1) + j.val, h⟩
        else ⟨0, by omega⟩
      have himg : (Finset.univ.filter fun j : Fin n ↦ j.val ≠ 0).image f₂ = s₂ := by
        ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, s₂]
        constructor
        · rintro ⟨j, hj, rfl⟩
          have hlt : k * (n - 1) + j.val < (k + 1) * (n - 1) + 1 := by have := j.isLt; omega
          simp [f₂, hlt]; omega
        · intro hx
          refine ⟨⟨x.val - k * (n - 1), by have := x.isLt; omega⟩, ?_, ?_⟩
          · dsimp; omega
          · have hlt : k * (n - 1) + (x.val - k * (n - 1)) < (k + 1) * (n - 1) + 1 := by
              have := x.isLt; omega
            simp only [f₂, hlt, ↓reduceDIte]
            exact Fin.ext (by dsimp; omega)
      have hinj : Set.InjOn f₂ (Finset.univ.filter fun j : Fin n ↦ j.val ≠ 0 : Set (Fin n)) := by
        intro j₁ hj₁ j₂ hj₂ h
        have h1 : k * (n - 1) + j₁.val < (k + 1) * (n - 1) + 1 := by have := j₁.isLt; omega
        have h2 : k * (n - 1) + j₂.val < (k + 1) * (n - 1) + 1 := by have := j₂.isLt; omega
        simp only [f₂, h1, h2, ↓reduceDIte, Fin.mk.injEq] at h
        exact Fin.ext (by omega)
      rw [← himg, finsetProd_image hinj]
      refine finsetProd_congr rfl fun j hj ↦ ?_
      have hj0 : j.val ≠ 0 := (Finset.mem_filter.mp hj).2
      have hlt : k * (n - 1) + j.val < (k + 1) * (n - 1) + 1 := by have := j.isLt; omega
      simp [hj0, f₂, hlt]
    rw [hs₂, hs₁, ← finsetProd_union hdisj, hunion]

/-- `gIter 1` agrees with `hmul` up to index reindexing. -/
theorem gIter_one_eq_hmul (a : Fin (1 * (n - 1) + 1) → R) :
    gIter (m := m) (n := n) 1 a =
      KrasnerMNHyperring.hmul m
        (fun i : Fin n ↦ a ⟨i.val, by
          have := KrasnerMNHyperring.two_le_mul (m := m) (n := n) (R := R); omega⟩) := by
  have hn := KrasnerMNHyperring.two_le_mul (m := m) (n := n) (R := R)
  rw [gIter_eq_finsetProd, hmul_eq_finsetProd]
  let e : Fin n ≃ Fin (1 * (n - 1) + 1) :=
    { toFun := fun i ↦ ⟨i.val, by omega⟩
      invFun := fun i ↦ ⟨i.val, by omega⟩
      left_inv := fun _ ↦ Fin.ext rfl
      right_inv := fun _ ↦ Fin.ext rfl }
  exact (finsetProd_equiv (m := m) (n := n) e a).symm

/-- `gIter k` is invariant under arbitrary permutations of its arguments. -/
theorem gIter_perm (k : ℕ) (a : Fin (k * (n - 1) + 1) → R)
    (σ : Equiv.Perm (Fin (k * (n - 1) + 1))) :
    gIter (m := m) (n := n) k (a ∘ σ) = gIter (m := m) (n := n) k a := by
  rw [gIter_eq_finsetProd, gIter_eq_finsetProd]
  exact finsetProd_equiv (m := m) (n := n) σ a

/-- Raising `gIter k a` to a power `t` equals `gIter k (fun i ↦ binPow (a i) t)`. -/
theorem binPow_gIter (k : ℕ) (a : Fin (k * (n - 1) + 1) → R) (t : ℕ) :
    binPow (m := m) (n := n) (gIter (m := m) (n := n) k a) t =
      gIter (m := m) (n := n) k (fun i ↦ binPow (m := m) (n := n) (a i) t) := by
  rw [gIter_eq_finsetProd, gIter_eq_finsetProd, finsetProd_binPow]

/-- `gIter k` applied to a constant tuple `a` equals `binPow a (k * (n - 1) + 1)`. -/
theorem gIter_const (k : ℕ) (a : R) :
    gIter (m := m) (n := n) k (fun _ ↦ a) = binPow (m := m) (n := n) a (k * (n - 1) + 1) := by
  rw [gIter_eq_finsetProd, finsetProd_const, Finset.card_univ, Fintype.card_fin]

end MulCalc
end CommKrasnerMNHyperring

end Hyperstructure
