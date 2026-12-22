module

public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.OfFn

/-!
# $(m, n)$-Seminearrings: Polyadic Operations, Associativity, and $t$-Distributivity

This module develops the core algebraic theory of $m$-ary operations, $m$-ary associativity and
commutativity, $m$-semigroups, $t$-distributivity, $t$-$(m, n)$-seminearrings (including right and
left $(m, n)$-seminearrings), $(m, n)$-semirings, absorbing zeros, and canonical constructions
(powerset union/intersection and semiring/ring sum/product instances).

## Main definitions

- `PaperLib.PolyadicOp.spliceOuter`, `PaperLib.PolyadicOp.slice`,
  `PaperLib.PolyadicOp.replaceAt`, `PaperLib.PolyadicOp.insertAt`,
  `PaperLib.PolyadicOp.constAt`, `PaperLib.PolyadicOp.pairConst`,
  `PaperLib.PolyadicOp.consTwo`, `PaperLib.PolyadicOp.snocTwo`:
  canonical finite-tuple splicing, slicing, insertion, and slot-substitution combinators on
  `Fin k → R`.
- `PaperLib.PolyadicOp.IsAssociative`, `PaperLib.PolyadicOp.IsCommutative`,
  `PaperLib.PolyadicOp.IsTDistributive`, `PaperLib.PolyadicOp.IsRightDistributive`,
  `PaperLib.PolyadicOp.IsLeftDistributive`, `PaperLib.PolyadicOp.IsDistributive`,
  `PaperLib.PolyadicOp.IsIdentity`, `PaperLib.PolyadicOp.IsZero`:
  polyadic associativity, commutativity, $t$-distributivity, identity, and absorbing-zero
  predicates.
- `PaperLib.PolyadicGroupoid`, `PaperLib.PolyadicSemigroup`, `PaperLib.PolyadicCommSemigroup`:
  $m$-groupoids, $m$-semigroups, and commutative $m$-semigroups.
- `PaperLib.MNSeminearring`, `PaperLib.RightMNSeminearring`, `PaperLib.LeftMNSeminearring`,
  `PaperLib.MNSeminearring.HasAbsorbingZero`, `PaperLib.MNSemiring`:
  structures of $t$-$(m, n)$-seminearrings and $(m, n)$-semirings.

## Main results

- `PaperLib.PolyadicOp.isAssociative_iff_lt`, `PaperLib.PolyadicOp.isTDistributive_iff_insertAt`,
  `PaperLib.PolyadicOp.isZero_unique`: equivalent characterizations and uniqueness of zeros.
- `PaperLib.MNSeminearring.powerset`, `PaperLib.MNSeminearring.ofSemiring`,
  `PaperLib.MNSemiring.powerset`, `PaperLib.MNSemiring.ofSemiring`:
  canonical powerset $(\bigcup, \bigcap)$ and semiring/ring $(\sum, \prod)$ constructions.

## References

- E. L. Post, *Polyadic groups*, Transactions of the American Mathematical Society **48** (1940),
  208–350, DOI:10.1090/s0002-9947-1940-0002894-7.
- G. Crombez, *On $(n, m)$-rings*, Abhandlungen aus dem Mathematischen Seminar der Universität
  Hamburg **37** (1972), 180–199, DOI:10.1007/bf02999695.
- G. Pilz, *Near-Rings — The Theory and its Applications*, Elsevier, 1977,
  DOI:10.1016/s0304-0208(08)x7135-x.
- H. J. Weinert, *Seminearrings, seminearfields and their semigroup-theoretical background*,
  Semigroup Forum **24** (1982), 231–254, DOI:10.1007/bf02572770.
- J. S. Golan, *Semirings and their Applications*, Springer, 1999,
  DOI:10.1007/978-94-015-9333-5.
- W. A. Dudek and K. Głazek, *Around the Hosszú–Gluskin theorem for $n$-ary groups*,
  Discrete Mathematics **308** (2008), 4861–4876, DOI:10.1016/j.disc.2007.09.005.
* M. S. L. Liedokto, *Structures of $(m,n)$-seminearring*, arXiv:2501.02678 (2025) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace PolyadicOp

section TupleOps

variable {α : Type*}

/-- Given a `(2k - 1)`-tuple `x : Fin (k + k - 1) → α`, a position `p : Fin k`, and a replacement
value `v : α`, returns the `k`-tuple `(x₀, …, x_{p-1}, v, x_{p+k}, …, x_{2k-2})`. -/
@[expose] def spliceOuter {k : ℕ} (x : Fin (k + k - 1) → α) (p : Fin k) (v : α) : Fin k → α :=
  fun r =>
    if hlt : r.val < p.val then
      x ⟨r.val, by omega⟩
    else if r.val = p.val then
      v
    else
      x ⟨r.val + k - 1, by omega⟩

/-- Extract the contiguous length-`k` slice `(x_p, x_{p+1}, …, x_{p+k-1})` from a
`(2k - 1)`-tuple `x` starting at `p : Fin k`. -/
@[expose] def slice {k : ℕ} (x : Fin (k + k - 1) → α) (p : Fin k) : Fin k → α :=
  fun r => x ⟨p.val + r.val, by omega⟩

/-- The `k`-tuple equal to `v` at coordinate `p : Fin k` and equal to `x` at all other
coordinates. -/
@[expose] def replaceAt {k : ℕ} (x : Fin k → α) (p : Fin k) (v : α) : Fin k → α :=
  Function.update x p v

/-- Insert an element `v` into a `(k - 1)`-tuple `b : Fin (k - 1) → α` at position `p : Fin k`,
producing a `k`-tuple `(b₀, …, b_{p-1}, v, b_p, …, b_{k-2})`. -/
@[expose] def insertAt {k : ℕ} (b : Fin (k - 1) → α) (p : Fin k) (v : α) : Fin k → α :=
  fun r =>
    if hlt : r.val < p.val then
      b ⟨r.val, by omega⟩
    else if heq : r.val = p.val then
      v
    else
      b ⟨r.val - 1, by omega⟩

/-- The `k`-tuple equal to `v` at position `p : Fin k` and equal to `c` at every other position. -/
@[expose] def constAt {k : ℕ} (c : α) (p : Fin k) (v : α) : Fin k → α :=
  Function.update (fun _ => c) p v

/-- The `k`-tuple equal to `u` at position `0`, `v` at position `1`, and `c` at all positions
`≥ 2`. -/
@[expose] def pairConst {k : ℕ} (u v c : α) : Fin k → α :=
  fun r =>
    if r.val = 0 then u
    else if r.val = 1 then v
    else c

/-- Prepend two elements `u, v` before a `(k - 2)`-tuple `a : Fin (k - 2) → α`,
producing `(u, v, a₀, …, a_{k-3})`. -/
@[expose] def consTwo {k : ℕ} (u v : α) (a : Fin (k - 2) → α) : Fin k → α :=
  fun r =>
    if h0 : r.val = 0 then u
    else if h1 : r.val = 1 then v
    else a ⟨r.val - 2, by omega⟩

/-- Append two elements `u, v` after a `(k - 2)`-tuple `a : Fin (k - 2) → α`,
producing `(a₀, …, a_{k-3}, u, v)`. -/
@[expose] def snocTwo {k : ℕ} (a : Fin (k - 2) → α) (u v : α) : Fin k → α :=
  fun r =>
    if hlt : r.val < k - 2 then a ⟨r.val, hlt⟩
    else if r.val = k - 2 then u
    else v

theorem spliceOuter_def {k : ℕ} (x : Fin (k + k - 1) → α) (p : Fin k) (v : α) :
    spliceOuter x p v = fun r =>
      if hlt : r.val < p.val then x ⟨r.val, by omega⟩
      else if r.val = p.val then v
      else x ⟨r.val + k - 1, by omega⟩ :=
  rfl

@[simp, grind =]
theorem spliceOuter_apply_lt {k : ℕ} (x : Fin (k + k - 1) → α) (p r : Fin k) (v : α)
    (h : r.val < p.val) :
    spliceOuter x p v r = x ⟨r.val, by omega⟩ := by
  simp [spliceOuter, h]

@[simp, grind =]
theorem spliceOuter_apply_self {k : ℕ} (x : Fin (k + k - 1) → α) (p : Fin k) (v : α) :
    spliceOuter x p v p = v := by
  simp [spliceOuter]

@[simp, grind =]
theorem spliceOuter_apply_gt {k : ℕ} (x : Fin (k + k - 1) → α) (p r : Fin k) (v : α)
    (h : p.val < r.val) :
    spliceOuter x p v r = x ⟨r.val + k - 1, by omega⟩ := by
  have h1 : ¬ r.val < p.val := by omega
  have h2 : r.val ≠ p.val := by omega
  simp [spliceOuter, h1, h2]

theorem slice_def {k : ℕ} (x : Fin (k + k - 1) → α) (p : Fin k) :
    slice x p = fun r => x ⟨p.val + r.val, by omega⟩ :=
  rfl

@[simp, grind =]
theorem slice_apply {k : ℕ} (x : Fin (k + k - 1) → α) (p r : Fin k) :
    slice x p r = x ⟨p.val + r.val, by omega⟩ :=
  rfl

theorem replaceAt_def {k : ℕ} (x : Fin k → α) (p : Fin k) (v : α) :
    replaceAt x p v = Function.update x p v :=
  rfl

@[simp, grind =]
theorem replaceAt_self {k : ℕ} (x : Fin k → α) (p : Fin k) (v : α) :
    replaceAt x p v p = v := by
  simp [replaceAt]

@[simp, grind =]
theorem replaceAt_of_ne {k : ℕ} (x : Fin k → α) {p r : Fin k} (v : α) (h : r ≠ p) :
    replaceAt x p v r = x r := by
  simp [replaceAt, h]

@[simp]
theorem replaceAt_replaceAt {k : ℕ} (x : Fin k → α) (p : Fin k) (u v : α) :
    replaceAt (replaceAt x p u) p v = replaceAt x p v := by
  ext r
  by_cases h : r = p <;> simp [replaceAt, h]

@[simp]
theorem replaceAt_eq_self {k : ℕ} (x : Fin k → α) (p : Fin k) :
    replaceAt x p (x p) = x := by
  ext r
  by_cases h : r = p <;> simp [replaceAt, h]

theorem insertAt_def {k : ℕ} (b : Fin (k - 1) → α) (p : Fin k) (v : α) :
    insertAt b p v = fun r =>
      if hlt : r.val < p.val then b ⟨r.val, by omega⟩
      else if heq : r.val = p.val then v
      else b ⟨r.val - 1, by omega⟩ :=
  rfl

@[simp, grind =]
theorem insertAt_apply_lt {k : ℕ} (b : Fin (k - 1) → α) (p r : Fin k) (v : α)
    (h : r.val < p.val) :
    insertAt b p v r = b ⟨r.val, by omega⟩ := by
  simp [insertAt, h]

@[simp, grind =]
theorem insertAt_apply_self {k : ℕ} (b : Fin (k - 1) → α) (p : Fin k) (v : α) :
    insertAt b p v p = v := by
  simp [insertAt]

@[simp, grind =]
theorem insertAt_apply_gt {k : ℕ} (b : Fin (k - 1) → α) (p r : Fin k) (v : α)
    (h : p.val < r.val) :
    insertAt b p v r = b ⟨r.val - 1, by omega⟩ := by
  have h1 : ¬ r.val < p.val := by omega
  have h2 : r.val ≠ p.val := by omega
  simp [insertAt, h1, h2]

theorem constAt_def {k : ℕ} (c : α) (p : Fin k) (v : α) :
    constAt c p v = Function.update (fun _ => c) p v :=
  rfl

@[simp, grind =]
theorem constAt_self {k : ℕ} (c : α) (p : Fin k) (v : α) :
    constAt c p v p = v := by
  simp [constAt]

@[simp, grind =]
theorem constAt_of_ne {k : ℕ} (c : α) {p r : Fin k} (v : α) (h : r ≠ p) :
    constAt c p v r = c := by
  simp [constAt, h]

theorem constAt_eq_insertAt {k : ℕ} (c : α) (p : Fin k) (v : α) :
    constAt c p v = insertAt (fun _ => c) p v := by
  ext r
  by_cases hlt : r.val < p.val
  · have hne : r ≠ p := fun h => by subst h; omega
    simp [constAt, insertAt, hlt, hne]
  · by_cases heq : r.val = p.val
    · have hr : r = p := Fin.ext heq
      subst hr
      simp [constAt, insertAt]
    · have hne : r ≠ p := fun h => heq (congrArg Fin.val h)
      simp [constAt, insertAt, hlt, heq, hne]

@[simp]
theorem replaceAt_insertAt {k : ℕ} (b : Fin (k - 1) → α) (p : Fin k) (u v : α) :
    replaceAt (insertAt b p u) p v = insertAt b p v := by
  ext r
  by_cases hlt : r.val < p.val
  · have hne : r ≠ p := fun h => by subst h; omega
    simp [replaceAt, insertAt, hlt, hne]
  · by_cases heq : r.val = p.val
    · have hr : r = p := Fin.ext heq
      subst hr
      simp [replaceAt, insertAt]
    · have hne : r ≠ p := fun h => heq (congrArg Fin.val h)
      simp [replaceAt, insertAt, hlt, heq, hne]

theorem pairConst_def {k : ℕ} (u v c : α) :
    pairConst (k := k) u v c = fun r =>
      if r.val = 0 then u else if r.val = 1 then v else c :=
  rfl

@[simp, grind =]
theorem pairConst_zero {k : ℕ} (hk : 2 ≤ k) (u v c : α) :
    pairConst (k := k) u v c ⟨0, by omega⟩ = u := by
  simp [pairConst]

@[simp, grind =]
theorem pairConst_one {k : ℕ} (hk : 2 ≤ k) (u v c : α) :
    pairConst (k := k) u v c ⟨1, by omega⟩ = v := by
  simp [pairConst]

@[simp, grind =]
theorem pairConst_of_two_le {k : ℕ} (u v c : α) (r : Fin k) (hr : 2 ≤ r.val) :
    pairConst u v c r = c := by
  have h0 : r.val ≠ 0 := by omega
  have h1 : r.val ≠ 1 := by omega
  simp [pairConst, h0, h1]

theorem pairConst_apply {k : ℕ} (u v c : α) (r : Fin k) :
    pairConst u v c r = if r.val = 0 then u else if r.val = 1 then v else c :=
  rfl

theorem consTwo_def {k : ℕ} (u v : α) (a : Fin (k - 2) → α) :
    consTwo u v a = fun r =>
      if h0 : r.val = 0 then u
      else if h1 : r.val = 1 then v
      else a ⟨r.val - 2, by omega⟩ :=
  rfl

@[simp, grind =]
theorem consTwo_zero {k : ℕ} (hk : 2 ≤ k) (u v : α) (a : Fin (k - 2) → α) :
    consTwo u v a ⟨0, by omega⟩ = u := by
  simp [consTwo]

@[simp, grind =]
theorem consTwo_one {k : ℕ} (hk : 2 ≤ k) (u v : α) (a : Fin (k - 2) → α) :
    consTwo u v a ⟨1, by omega⟩ = v := by
  simp [consTwo]

@[simp, grind =]
theorem consTwo_of_two_le {k : ℕ} (u v : α) (a : Fin (k - 2) → α)
    (r : Fin k) (hr : 2 ≤ r.val) :
    consTwo u v a r = a ⟨r.val - 2, by omega⟩ := by
  have h0 : r.val ≠ 0 := by omega
  have h1 : r.val ≠ 1 := by omega
  simp [consTwo, h0, h1]

theorem snocTwo_def {k : ℕ} (a : Fin (k - 2) → α) (u v : α) :
    snocTwo a u v = fun r =>
      if hlt : r.val < k - 2 then a ⟨r.val, hlt⟩
      else if r.val = k - 2 then u else v :=
  rfl

@[simp, grind =]
theorem snocTwo_lt {k : ℕ} (a : Fin (k - 2) → α) (u v : α)
    (r : Fin k) (hr : r.val < k - 2) :
    snocTwo a u v r = a ⟨r.val, hr⟩ := by
  simp [snocTwo, hr]

@[simp, grind =]
theorem snocTwo_penult {k : ℕ} (hk : 2 ≤ k) (a : Fin (k - 2) → α) (u v : α) :
    snocTwo a u v ⟨k - 2, by omega⟩ = u := by
  simp [snocTwo]

@[simp, grind =]
theorem snocTwo_last {k : ℕ} (hk : 2 ≤ k) (a : Fin (k - 2) → α) (u v : α) :
    snocTwo a u v ⟨k - 1, by omega⟩ = v := by
  have h1 : ¬ k - 1 < k - 2 := by omega
  have h2 : k - 1 ≠ k - 2 := by omega
  simp [snocTwo, h1, h2]

theorem map_spliceOuter {β : Type*} {k : ℕ} (φ : α → β) (x : Fin (k + k - 1) → α)
    (p : Fin k) (v : α) :
    φ ∘ spliceOuter x p v = spliceOuter (φ ∘ x) p (φ v) := by
  ext r
  by_cases hlt : r.val < p.val
  · simp [spliceOuter, hlt]
  · by_cases heq : r.val = p.val
    · simp [spliceOuter, heq]
    · simp [spliceOuter, hlt, heq]

theorem map_slice {β : Type*} {k : ℕ} (φ : α → β) (x : Fin (k + k - 1) → α) (p : Fin k) :
    φ ∘ slice x p = slice (φ ∘ x) p :=
  rfl

theorem map_replaceAt {β : Type*} {k : ℕ} (φ : α → β) (x : Fin k → α) (p : Fin k) (v : α) :
    φ ∘ replaceAt x p v = replaceAt (φ ∘ x) p (φ v) := by
  ext r
  by_cases h : r = p <;> simp [replaceAt, h]

theorem map_insertAt {β : Type*} {k : ℕ} (φ : α → β) (b : Fin (k - 1) → α)
    (p : Fin k) (v : α) :
    φ ∘ insertAt b p v = insertAt (φ ∘ b) p (φ v) := by
  ext r
  by_cases hlt : r.val < p.val
  · simp [insertAt, hlt]
  · by_cases heq : r.val = p.val
    · simp [insertAt, heq]
    · simp [insertAt, hlt, heq]

theorem map_constAt {β : Type*} {k : ℕ} (φ : α → β) (c : α) (p : Fin k) (v : α) :
    φ ∘ constAt c p v = constAt (φ c) p (φ v) := by
  ext r
  by_cases h : r = p <;> simp [constAt, h]

end TupleOps

section Laws

variable {R : Type*}

/-- An $m$-ary operation `f : (Fin m → R) → R` is *associative* if for all `(2m - 1)`-tuples `x`
and all `i j : Fin m`, evaluating `f` on the length-`m` slice starting at `i` and splicing the
result into `x` gives the same value as doing so at `j`. -/
@[expose] def IsAssociative {m : ℕ} (f : (Fin m → R) → R) : Prop :=
  ∀ (x : Fin (m + m - 1) → R) (i j : Fin m),
    f (spliceOuter x i (f (slice x i))) = f (spliceOuter x j (f (slice x j)))

theorem isAssociative_def {m : ℕ} (f : (Fin m → R) → R) :
    IsAssociative f ↔
      ∀ (x : Fin (m + m - 1) → R) (i j : Fin m),
        f (spliceOuter x i (f (slice x i))) = f (spliceOuter x j (f (slice x j))) :=
  Iff.rfl

/-- Equivalent formulation of `IsAssociative` quantified only over strictly ordered `i < j`. -/
theorem isAssociative_iff_lt {m : ℕ} (f : (Fin m → R) → R) :
    IsAssociative f ↔
      ∀ (x : Fin (m + m - 1) → R) (i j : Fin m), i < j →
        f (spliceOuter x i (f (slice x i))) = f (spliceOuter x j (f (slice x j))) := by
  constructor
  · intro h x i j _
    exact h x i j
  · intro h x i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact h x i j hij
    · rfl
    · exact (h x j i hji).symm

/-- An $m$-ary operation `f : (Fin m → R) → R` is *commutative* if it is invariant under every
permutation of its `m` arguments. -/
@[expose] def IsCommutative {m : ℕ} (f : (Fin m → R) → R) : Prop :=
  ∀ (a : Fin m → R) (σ : Equiv.Perm (Fin m)), f (a ∘ σ) = f a

theorem isCommutative_def {m : ℕ} (f : (Fin m → R) → R) :
    IsCommutative f ↔ ∀ (a : Fin m → R) (σ : Equiv.Perm (Fin m)), f (a ∘ σ) = f a :=
  Iff.rfl

/-- An $n$-ary operation `g` is *$t$-distributive* with respect to an $m$-ary operation `f` (at
slot `t : Fin n`) if replacing the `t`-th coordinate of `g` by `f a` equals applying `f` to the
`m`-tuple obtained by substituting each `a k` into the `t`-th coordinate of `g`. -/
@[expose] def IsTDistributive {m n : ℕ} (t : Fin n)
    (f : (Fin m → R) → R) (g : (Fin n → R) → R) : Prop :=
  ∀ (a : Fin m → R) (b : Fin n → R),
    g (replaceAt b t (f a)) = f (fun k => g (replaceAt b t (a k)))

theorem isTDistributive_def {m n : ℕ} (t : Fin n)
    (f : (Fin m → R) → R) (g : (Fin n → R) → R) :
    IsTDistributive t f g ↔
      ∀ (a : Fin m → R) (b : Fin n → R),
        g (replaceAt b t (f a)) = f (fun k => g (replaceAt b t (a k))) :=
  Iff.rfl

/-- Equivalent formulation of `IsTDistributive` via `insertAt` on `(n - 1)`-tuples `b`, matching
`g(b₁^{t-1}, f(a₁^m), b_{t+1}^n) = f(g(b₁^{t-1}, a₁, b_{t+1}^n), …, g(b₁^{t-1}, a_m, b_{t+1}^n))`.
-/
theorem isTDistributive_iff_insertAt {m n : ℕ} (t : Fin n)
    (f : (Fin m → R) → R) (g : (Fin n → R) → R) :
    IsTDistributive t f g ↔
      ∀ (a : Fin m → R) (b : Fin (n - 1) → R),
        g (insertAt b t (f a)) = f (fun k => g (insertAt b t (a k))) := by
  constructor
  · intro h a b
    have h0 := h a (insertAt b t (f a))
    simpa [replaceAt_insertAt] using h0
  · intro h a b
    let b' : Fin (n - 1) → R := fun r =>
      if hr : r.val < t.val then b ⟨r.val, by omega⟩ else b ⟨r.val + 1, by omega⟩
    have hEq : ∀ v : R, replaceAt b t v = insertAt b' t v := by
      intro v
      ext r
      by_cases hlt : r.val < t.val
      · have hne : r ≠ t := fun he => by subst he; omega
        simp [replaceAt, insertAt, b', hlt, hne]
      · by_cases heq : r.val = t.val
        · have hr : r = t := Fin.ext heq
          subst hr
          simp [replaceAt, insertAt]
        · have hne : r ≠ t := fun he => heq (congrArg Fin.val he)
          have hsub : ¬ r.val - 1 < t.val := by omega
          have hadd : r.val - 1 + 1 = r.val := by omega
          simp [replaceAt, insertAt, b', hlt, heq, hne, hsub, hadd]
    simpa [hEq] using h a b'

/-- An $n$-ary operation `g` is *right distributive* with respect to `f` if it is distributive in
its first slot (`0 : Fin n`, 1-based slot `1`). -/
@[expose] def IsRightDistributive {m n : ℕ} [NeZero n]
    (f : (Fin m → R) → R) (g : (Fin n → R) → R) : Prop :=
  IsTDistributive (0 : Fin n) f g

/-- An $n$-ary operation `g` is *left distributive* with respect to `f` if it is distributive in
its last slot (`⟨n - 1, ...⟩ : Fin n`, 1-based slot `n`). -/
@[expose] def IsLeftDistributive {m n : ℕ} [NeZero n]
    (f : (Fin m → R) → R) (g : (Fin n → R) → R) : Prop :=
  IsTDistributive ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.one_pos⟩ f g

/-- An $n$-ary operation `g` is *(fully) distributive* with respect to `f` if it is
$t$-distributive for every slot `t : Fin n`. -/
@[expose] def IsDistributive {m n : ℕ} (f : (Fin m → R) → R) (g : (Fin n → R) → R) : Prop :=
  ∀ t : Fin n, IsTDistributive t f g

theorem isRightDistributive_def {m n : ℕ} [NeZero n]
    (f : (Fin m → R) → R) (g : (Fin n → R) → R) :
    IsRightDistributive f g ↔ IsTDistributive (0 : Fin n) f g :=
  Iff.rfl

theorem isLeftDistributive_def {m n : ℕ} [NeZero n]
    (f : (Fin m → R) → R) (g : (Fin n → R) → R) :
    IsLeftDistributive f g ↔
      IsTDistributive ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.one_pos⟩ f g :=
  Iff.rfl

theorem isDistributive_def {m n : ℕ} (f : (Fin m → R) → R) (g : (Fin n → R) → R) :
    IsDistributive f g ↔ ∀ t : Fin n, IsTDistributive t f g :=
  Iff.rfl

/-- An element `e : R` is an *identity* for a `k`-ary operation `op : (Fin k → R) → R` if
`op(e^{i-1}, a, e^{k-i}) = a` for all `a : R` and every slot `i : Fin k`. -/
@[expose] def IsIdentity {k : ℕ} (op : (Fin k → R) → R) (e : R) : Prop :=
  ∀ (a : R) (i : Fin k), op (constAt e i a) = a

theorem isIdentity_def {k : ℕ} (op : (Fin k → R) → R) (e : R) :
    IsIdentity op e ↔ ∀ (a : R) (i : Fin k), op (constAt e i a) = a :=
  Iff.rfl

/-- An element `z : R` is an *absorbing zero* for a `k`-ary operation `op : (Fin k → R) → R` if
`op(a₁, …, a_k) = z` whenever `a_i = z` for some `i : Fin k`. -/
@[expose] def IsZero {k : ℕ} (op : (Fin k → R) → R) (z : R) : Prop :=
  ∀ (a : Fin k → R) (i : Fin k), a i = z → op a = z

theorem isZero_def {k : ℕ} (op : (Fin k → R) → R) (z : R) :
    IsZero op z ↔ ∀ (a : Fin k → R) (i : Fin k), a i = z → op a = z :=
  Iff.rfl

/-- Equivalent formulation of `IsZero` via `replaceAt`. -/
theorem isZero_iff_replaceAt {k : ℕ} (op : (Fin k → R) → R) (z : R) :
    IsZero op z ↔ ∀ (a : Fin k → R) (i : Fin k), op (replaceAt a i z) = z := by
  constructor
  · intro h a i
    exact h (replaceAt a i z) i (replaceAt_self a i z)
  · intro h a i hi
    have hEq : replaceAt a i z = a := by
      rw [← hi, replaceAt_eq_self]
    rw [← hEq]
    exact h a i

/-- Equivalent formulation of `IsZero` via `insertAt`. -/
theorem isZero_iff_insertAt {k : ℕ} (op : (Fin k → R) → R) (z : R) :
    IsZero op z ↔ ∀ (b : Fin (k - 1) → R) (i : Fin k), op (insertAt b i z) = z := by
  constructor
  · intro h b i
    exact h (insertAt b i z) i (insertAt_apply_self b i z)
  · intro h a i hi
    let b : Fin (k - 1) → R := fun r =>
      if hr : r.val < i.val then a ⟨r.val, by omega⟩ else a ⟨r.val + 1, by omega⟩
    have hEq : insertAt b i z = a := by
      ext r
      by_cases hlt : r.val < i.val
      · simp [insertAt, b, hlt]
      · by_cases heq : r.val = i.val
        · have hr : r = i := Fin.ext heq
          subst hr
          simp [insertAt, hi]
        · have hsub : ¬ r.val - 1 < i.val := by omega
          have hadd : r.val - 1 + 1 = r.val := by omega
          simp [insertAt, b, hlt, heq, hsub, hadd]
    rw [← hEq]
    exact h b i

/-- For a commutative $m$-ary operation `f`, `f(a, e^{m-1}) = a` for all `a` implies full
`IsIdentity f e`. -/
theorem isIdentity_of_isCommutative_zero {m : ℕ} [NeZero m] {f : (Fin m → R) → R}
    (hcomm : IsCommutative f) {e : R} (h0 : ∀ a : R, f (constAt e 0 a) = a) :
    IsIdentity f e := by
  intro a i
  have hperm : constAt e i a = constAt e 0 a ∘ Equiv.swap (0 : Fin m) i := by
    ext r
    simp only [Function.comp_apply]
    by_cases hr0 : r = 0
    · subst hr0
      by_cases hi0 : (0 : Fin m) = i
      · subst hi0
        simp
      · rw [constAt_of_ne _ _ hi0, Equiv.swap_apply_left, constAt_of_ne _ _ (Ne.symm hi0)]
    · by_cases hri : r = i
      · subst hri
        rw [constAt_self, Equiv.swap_apply_right, constAt_self]
      · rw [constAt_of_ne _ _ hri, Equiv.swap_apply_of_ne_of_ne hr0 hri, constAt_of_ne _ _ hr0]
  rw [hperm, hcomm, h0]

/-- An absorbing zero for a `k`-ary operation with `2 ≤ k` is unique. -/
theorem isZero_unique {k : ℕ} {op : (Fin k → R) → R} {z₁ z₂ : R}
    (h₁ : IsZero op z₁) (h₂ : IsZero op z₂) (hk : 2 ≤ k) :
    z₁ = z₂ := by
  let a : Fin k → R := pairConst z₁ z₂ z₁
  have h1 : op a = z₁ := h₁ a ⟨0, by omega⟩ (pairConst_zero hk z₁ z₂ z₁)
  have h2 : op a = z₂ := h₂ a ⟨1, by omega⟩ (pairConst_one hk z₁ z₂ z₁)
  exact h1.symm.trans h2

/-- Decomposition of `List.ofFn (spliceOuter x p v)` into `take`, `[v]`, and `drop`. -/
private theorem list_ofFn_spliceOuter {α : Type*} {k : ℕ} (x : Fin (k + k - 1) → α)
    (p : Fin k) (v : α) :
    List.ofFn (spliceOuter x p v) =
      (List.ofFn x).take p.val ++ [v] ++ (List.ofFn x).drop (p.val + k) := by
  have hk : 1 ≤ k := Nat.succ_le_of_lt (Nat.zero_le p.val |>.trans_lt p.isLt)
  have hlen1 : ((List.ofFn x).take p.val).length = p.val := by
    simp only [List.length_take, List.length_ofFn]
    omega
  refine List.ext_getElem ?_ ?_
  · simp only [List.length_ofFn, List.length_append, List.length_singleton,
      List.length_drop, hlen1]
    omega
  · intro r h1 h2
    rw [List.getElem_ofFn]
    by_cases hlt : r < p.val
    · have hlt' : r < ((List.ofFn x).take p.val ++ [v]).length := by
        simp [hlen1]; omega
      rw [List.getElem_append_left hlt']
      rw [List.getElem_append_left (by omega : r < ((List.ofFn x).take p.val).length)]
      rw [List.getElem_take, List.getElem_ofFn]
      simp [spliceOuter, hlt]
    · by_cases heq : r = p.val
      · have hlt' : r < ((List.ofFn x).take p.val ++ [v]).length := by
          simp [hlen1]; omega
        rw [List.getElem_append_left hlt']
        rw [List.getElem_append_right (by omega : ((List.ofFn x).take p.val).length ≤ r)]
        simp [hlen1, heq, spliceOuter]
      · have hge : ((List.ofFn x).take p.val ++ [v]).length ≤ r := by
          simp [hlen1]; omega
        rw [List.getElem_append_right hge, List.getElem_drop, List.getElem_ofFn]
        simp only [spliceOuter, hlt, heq, ↓reduceDIte]
        apply congrArg x
        ext
        simp only [List.length_append, List.length_singleton, hlen1]
        omega

/-- Decomposition of `List.ofFn (slice x p)` as `(List.ofFn x).drop p.val |>.take k`. -/
private theorem list_ofFn_slice {α : Type*} {k : ℕ} (x : Fin (k + k - 1) → α) (p : Fin k) :
    List.ofFn (slice x p) = ((List.ofFn x).drop p.val).take k := by
  refine List.ext_getElem ?_ ?_
  · simp only [List.length_ofFn, List.length_take, List.length_drop]
    omega
  · intro r h1 h2
    simp [slice]

/-- The ordered `Fin k` product `(List.ofFn a).prod` in any `Monoid` is $k$-ary associative
(without requiring commutativity of multiplication). -/
theorem isAssociative_list_prod {M : Type*} [Monoid M] (k : ℕ) :
    IsAssociative (fun a : Fin k → M => (List.ofFn a).prod) := by
  intro x i j
  have hprod : ∀ p : Fin k,
      (List.ofFn (spliceOuter x p (List.ofFn (slice x p)).prod)).prod =
        (List.ofFn x).prod := by
    intro p
    rw [list_ofFn_spliceOuter, List.prod_append, List.prod_append, List.prod_singleton,
      list_ofFn_slice]
    have hrecon :
        (List.ofFn x).take p.val ++ ((List.ofFn x).drop p.val).take k ++
          (List.ofFn x).drop (p.val + k) = List.ofFn x := by
      rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
    calc
      ((List.ofFn x).take p.val).prod * (((List.ofFn x).drop p.val).take k).prod *
          ((List.ofFn x).drop (p.val + k)).prod
        = ((List.ofFn x).take p.val ++ ((List.ofFn x).drop p.val).take k ++
            (List.ofFn x).drop (p.val + k)).prod := by
          rw [List.prod_append, List.prod_append]
      _ = (List.ofFn x).prod := by rw [hrecon]
  dsimp only
  rw [hprod i, hprod j]

/-- The `Fin m` sum `∑ r : Fin m, a r` in any `AddCommMonoid` is $m$-ary associative. -/
theorem isAssociative_fin_sum {M : Type*} [AddCommMonoid M] (m : ℕ) :
    IsAssociative (fun a : Fin m → M => ∑ r : Fin m, a r) := by
  intro x i j
  have htoList : ∀ {k : ℕ} (f : Fin k → M), ∑ r : Fin k, f r = (List.ofFn f).sum := by
    intro k f
    rw [List.ofFn_eq_map, Finset.sum_eq_multiset_sum]
    change (Multiset.map f (List.finRange k : Multiset (Fin k))).sum =
      (List.map f (List.finRange k)).sum
    rw [Multiset.map_coe, Multiset.sum_coe]
  have hsum : ∀ p : Fin m,
      ∑ r : Fin m, spliceOuter x p (∑ s : Fin m, slice x p s) r =
        ∑ q : Fin (m + m - 1), x q := by
    intro p
    rw [htoList, htoList, htoList, list_ofFn_spliceOuter, List.sum_append, List.sum_append,
      List.sum_singleton, list_ofFn_slice]
    have hrecon :
        (List.ofFn x).take p.val ++ ((List.ofFn x).drop p.val).take m ++
          (List.ofFn x).drop (p.val + m) = List.ofFn x := by
      rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
    calc
      ((List.ofFn x).take p.val).sum + (((List.ofFn x).drop p.val).take m).sum +
          ((List.ofFn x).drop (p.val + m)).sum
        = ((List.ofFn x).take p.val ++ ((List.ofFn x).drop p.val).take m ++
            (List.ofFn x).drop (p.val + m)).sum := by
          rw [List.sum_append, List.sum_append]
      _ = (List.ofFn x).sum := by rw [hrecon]
  dsimp only
  rw [hsum i, hsum j]

/-- An iterated `Fin m` sum in an `AddCommMonoid` is commutative under all permutations. -/
theorem isCommutative_fin_sum {M : Type*} [AddCommMonoid M] (m : ℕ) :
    IsCommutative (fun a : Fin m → M => ∑ r : Fin m, a r) := by
  intro a σ
  exact Equiv.sum_comp σ a

/-- The ordered `Fin n` product in any `Semiring` is $t$-distributive with respect to the
`Fin m` sum for every `t : Fin n`. -/
theorem isTDistributive_fin_sum_list_prod {S : Type*} [Semiring S] {m n : ℕ} (t : Fin n) :
    IsTDistributive t
      (fun a : Fin m → S => ∑ r : Fin m, a r)
      (fun b : Fin n → S => (List.ofFn b).prod) := by
  intro a b
  have hreplace : ∀ v : S,
      (List.ofFn (replaceAt b t v)).prod =
        ((List.ofFn b).take t.val).prod * v * ((List.ofFn b).drop (t.val + 1)).prod := by
    intro v
    have hlen1 : ((List.ofFn b).take t.val).length = t.val := by
      simp only [List.length_take, List.length_ofFn]
      omega
    have hL : List.ofFn (replaceAt b t v) =
        (List.ofFn b).take t.val ++ [v] ++ (List.ofFn b).drop (t.val + 1) := by
      refine List.ext_getElem ?_ ?_
      · simp only [List.length_ofFn, List.length_append, List.length_singleton,
          List.length_drop, hlen1]
        omega
      · intro r h1 h2
        have hrn : r < n := by simpa using h1
        rw [List.getElem_ofFn]
        by_cases hlt : r < t.val
        · have hne : (⟨r, hrn⟩ : Fin n) ≠ t := fun h => by
            have hv : r = t.val := congrArg Fin.val h
            omega
          rw [List.getElem_append_left (by simp [hlen1]; omega)]
          rw [List.getElem_append_left (by omega : r < ((List.ofFn b).take t.val).length)]
          rw [List.getElem_take, List.getElem_ofFn]
          simp [replaceAt, hne]
        · by_cases heq : r = t.val
          · rw [List.getElem_append_left (by simp [hlen1]; omega)]
            rw [List.getElem_append_right (by omega : ((List.ofFn b).take t.val).length ≤ r)]
            simp [hlen1, heq, replaceAt]
          · have hne : (⟨r, hrn⟩ : Fin n) ≠ t := fun h => by
              have hv : r = t.val := congrArg Fin.val h
              omega
            have hge : ((List.ofFn b).take t.val ++ [v]).length ≤ r := by
              simp [hlen1]; omega
            rw [List.getElem_append_right hge, List.getElem_drop, List.getElem_ofFn]
            simp only [replaceAt, Function.update_of_ne hne]
            apply congrArg b
            ext
            simp only [List.length_append, List.length_singleton, hlen1]
            omega
    rw [hL, List.prod_append, List.prod_append, List.prod_singleton]
  dsimp only
  rw [hreplace (∑ r : Fin m, a r)]
  simp_rw [hreplace, Finset.mul_sum, Finset.sum_mul]

/-- The `Fin m` union on `Set α` is $m$-ary associative. -/
theorem isAssociative_fin_iUnion {α : Type*} (m : ℕ) :
    IsAssociative (fun A : Fin m → Set α => ⋃ r : Fin m, A r) := by
  intro x i j
  have hunion : ∀ p : Fin m,
      (⋃ r : Fin m, spliceOuter x p (⋃ s : Fin m, slice x p s) r) =
        ⋃ q : Fin (m + m - 1), x q := by
    intro p
    ext a
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨r, hr⟩
      by_cases hlt : r.val < p.val
      · rw [spliceOuter_apply_lt _ _ _ _ hlt] at hr
        exact ⟨⟨r.val, by omega⟩, hr⟩
      · by_cases heq : r.val = p.val
        · have hrp : r = p := Fin.ext heq
          subst hrp
          rw [spliceOuter_apply_self] at hr
          rcases Set.mem_iUnion.mp hr with ⟨s, hs⟩
          exact ⟨⟨r.val + s.val, by omega⟩, hs⟩
        · have hgt : p.val < r.val := by omega
          rw [spliceOuter_apply_gt _ _ _ _ hgt] at hr
          exact ⟨⟨r.val + m - 1, by omega⟩, hr⟩
    · rintro ⟨q, hq⟩
      by_cases hlt : q.val < p.val
      · refine ⟨⟨q.val, by omega⟩, ?_⟩
        rw [spliceOuter_apply_lt _ _ _ _ hlt]
        exact hq
      · by_cases hmid : q.val < p.val + m
        · refine ⟨p, ?_⟩
          rw [spliceOuter_apply_self]
          refine Set.mem_iUnion.mpr ⟨⟨q.val - p.val, by omega⟩, ?_⟩
          have heq : (⟨p.val + (q.val - p.val), by omega⟩ : Fin (m + m - 1)) = q := by
            ext; dsimp; omega
          simpa [slice, heq] using hq
        · refine ⟨⟨q.val - m + 1, by omega⟩, ?_⟩
          have hgt : p.val < q.val - m + 1 := by omega
          rw [spliceOuter_apply_gt _ _ _ _ hgt]
          have heq : (⟨q.val - m + 1 + m - 1, by omega⟩ : Fin (m + m - 1)) = q := by
            ext; dsimp; omega
          rwa [heq]
  dsimp only
  rw [hunion i, hunion j]

/-- The `Fin m` union on `Set α` is $m$-ary commutative. -/
theorem isCommutative_fin_iUnion {α : Type*} (m : ℕ) :
    IsCommutative (fun A : Fin m → Set α => ⋃ r : Fin m, A r) := by
  intro A σ
  ext a
  simp only [Set.mem_iUnion, Function.comp_apply]
  exact ⟨fun ⟨r, hr⟩ => ⟨σ r, hr⟩, fun ⟨r, hr⟩ => ⟨σ.symm r, by simpa using hr⟩⟩

/-- The `Fin n` intersection on `Set α` is $n$-ary associative. -/
theorem isAssociative_fin_iInter {α : Type*} (n : ℕ) :
    IsAssociative (fun B : Fin n → Set α => ⋂ r : Fin n, B r) := by
  intro x i j
  have hinter : ∀ p : Fin n,
      (⋂ r : Fin n, spliceOuter x p (⋂ s : Fin n, slice x p s) r) =
        ⋂ q : Fin (n + n - 1), x q := by
    intro p
    ext a
    simp only [Set.mem_iInter]
    constructor
    · intro h q
      by_cases hlt : q.val < p.val
      · have hq := h ⟨q.val, by omega⟩
        rwa [spliceOuter_apply_lt _ _ _ _ hlt] at hq
      · by_cases hmid : q.val < p.val + n
        · have hp := h p
          rw [spliceOuter_apply_self] at hp
          have hs := Set.mem_iInter.mp hp ⟨q.val - p.val, by omega⟩
          have heq : (⟨p.val + (q.val - p.val), by omega⟩ : Fin (n + n - 1)) = q := by
            ext; dsimp; omega
          simpa [slice, heq] using hs
        · have hgt : p.val < q.val - n + 1 := by omega
          have hq := h ⟨q.val - n + 1, by omega⟩
          rw [spliceOuter_apply_gt _ _ _ _ hgt] at hq
          have heq : (⟨q.val - n + 1 + n - 1, by omega⟩ : Fin (n + n - 1)) = q := by
            ext; dsimp; omega
          rwa [heq] at hq
    · intro h r
      by_cases hlt : r.val < p.val
      · rw [spliceOuter_apply_lt _ _ _ _ hlt]
        exact h ⟨r.val, by omega⟩
      · by_cases heq : r.val = p.val
        · have hrp : r = p := Fin.ext heq
          subst hrp
          rw [spliceOuter_apply_self]
          exact Set.mem_iInter.mpr fun s => h ⟨r.val + s.val, by omega⟩
        · have hgt : p.val < r.val := by omega
          rw [spliceOuter_apply_gt _ _ _ _ hgt]
          exact h ⟨r.val + n - 1, by omega⟩
  dsimp only
  rw [hinter i, hinter j]

/-- The `Fin n` intersection on `Set α` is $t$-distributive with respect to the `Fin m` union
for every `t : Fin n`. -/
theorem isTDistributive_fin_iUnion_iInter {α : Type*} {m n : ℕ} (t : Fin n) :
    IsTDistributive t
      (fun A : Fin m → Set α => ⋃ r : Fin m, A r)
      (fun B : Fin n → Set α => ⋂ r : Fin n, B r) := by
  intro A B
  ext a
  simp only [Set.mem_iInter, Set.mem_iUnion]
  constructor
  · intro h
    have ht := h t
    rw [replaceAt_self] at ht
    rcases Set.mem_iUnion.mp ht with ⟨k, hk⟩
    refine ⟨k, fun r => ?_⟩
    by_cases hrt : r = t
    · subst hrt
      simpa [replaceAt_self] using hk
    · simpa [replaceAt_of_ne _ _ hrt] using h r
  · rintro ⟨k, hk⟩ r
    by_cases hrt : r = t
    · subst hrt
      rw [replaceAt_self]
      refine Set.mem_iUnion.mpr ⟨k, ?_⟩
      simpa [replaceAt_self] using hk r
    · simpa [replaceAt_of_ne _ _ hrt] using hk r

end Laws

end PolyadicOp

section GroupoidsAndSemigroups

universe u

/-- An *$m$-groupoid* $(R, f)$ consists of a nonempty carrier `R` equipped with an $m$-ary
operation `op : (Fin m → R) → R`. -/
structure PolyadicGroupoid (R : Type u) (m : ℕ) where
  /-- Nonemptiness witness for the underlying set `R`. -/
  nonempty : Nonempty R
  /-- The $m$-ary operation `f : R^m → R`. -/
  op : (Fin m → R) → R

/-- Extensionality for `PolyadicGroupoid`: two $m$-groupoids on the same carrier are equal iff
their $m$-ary operations agree. -/
@[ext]
theorem PolyadicGroupoid.ext {R : Type u} {m : ℕ} {G₁ G₂ : PolyadicGroupoid R m}
    (hop : G₁.op = G₂.op) : G₁ = G₂ := by
  cases G₁
  cases G₂
  congr

/-- An *$m$-semigroup* is an $m$-groupoid whose operation is $m$-ary associative. -/
structure PolyadicSemigroup (R : Type u) (m : ℕ) extends PolyadicGroupoid R m where
  /-- Associativity of the $m$-ary operation `op`. -/
  op_assoc : PolyadicOp.IsAssociative op

/-- Extensionality for `PolyadicSemigroup`. -/
@[ext]
theorem PolyadicSemigroup.ext {R : Type u} {m : ℕ} {S₁ S₂ : PolyadicSemigroup R m}
    (hop : S₁.op = S₂.op) : S₁ = S₂ := by
  cases S₁
  cases S₂
  congr
  exact PolyadicGroupoid.ext hop

/-- A *commutative $m$-semigroup* is an $m$-semigroup whose operation is invariant under every
permutation of its $m$ arguments. -/
structure PolyadicCommSemigroup (R : Type u) (m : ℕ) extends PolyadicSemigroup R m where
  /-- Commutativity of the $m$-ary operation `op`. -/
  op_comm : PolyadicOp.IsCommutative op

/-- Extensionality for `PolyadicCommSemigroup`. -/
@[ext]
theorem PolyadicCommSemigroup.ext {R : Type u} {m : ℕ} {S₁ S₂ : PolyadicCommSemigroup R m}
    (hop : S₁.op = S₂.op) : S₁ = S₂ := by
  cases S₁
  cases S₂
  congr
  exact PolyadicSemigroup.ext hop

end GroupoidsAndSemigroups

section MNSeminearringDefs

universe u

/-- A *$t$-$(m, n)$-seminearring* on a nonempty carrier `R` consists of an associative $m$-ary
addition `add : (Fin m → R) → R` and an associative $n$-ary multiplication `mul : (Fin n → R) → R`
such that `mul` is $t$-distributive with respect to `add` (at slot `t : Fin n`). -/
structure MNSeminearring (R : Type u) (m n : ℕ) (t : Fin n) where
  /-- Nonemptiness witness for the underlying set `R`. -/
  nonempty : Nonempty R
  /-- The $m$-ary addition operation `f : R^m → R`. -/
  add : (Fin m → R) → R
  /-- The $n$-ary multiplication operation `g : R^n → R`. -/
  mul : (Fin n → R) → R
  /-- Associativity of the $m$-ary addition `add`. -/
  add_assoc : PolyadicOp.IsAssociative add
  /-- Associativity of the $n$-ary multiplication `mul`. -/
  mul_assoc : PolyadicOp.IsAssociative mul
  /-- $t$-distributivity of `mul` with respect to `add`. -/
  mul_distrib : PolyadicOp.IsTDistributive t add mul

/-- A *right $(m, n)$-seminearring* is a $1$-$(m, n)$-seminearring (0-based slot `0 : Fin n`),
where multiplication is right distributive with respect to addition. -/
abbrev RightMNSeminearring (R : Type u) (m n : ℕ) [NeZero n] :=
  MNSeminearring R m n 0

/-- A *left $(m, n)$-seminearring* is an $n$-$(m, n)$-seminearring (0-based slot `⟨n - 1, _⟩`),
where multiplication is left distributive with respect to addition. -/
abbrev LeftMNSeminearring (R : Type u) (m n : ℕ) [NeZero n] :=
  MNSeminearring R m n ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.one_pos⟩

namespace MNSeminearring

variable {R : Type u} {m n : ℕ} {t : Fin n}

/-- Two $t$-$(m, n)$-seminearring structures on the same carrier are equal iff their addition and
multiplication operations agree. -/
@[ext]
theorem ext {S₁ S₂ : MNSeminearring R m n t}
    (hadd : S₁.add = S₂.add) (hmul : S₁.mul = S₂.mul) :
    S₁ = S₂ := by
  cases S₁
  cases S₂
  congr

/-- The underlying additive $m$-semigroup `(R, S.add)` of a $t$-$(m, n)$-seminearring. -/
@[expose] def addSemigroup (S : MNSeminearring R m n t) : PolyadicSemigroup R m where
  nonempty := S.nonempty
  op := S.add
  op_assoc := S.add_assoc

@[simp, grind =]
theorem addSemigroup_op (S : MNSeminearring R m n t) :
    S.addSemigroup.op = S.add :=
  rfl

/-- The underlying multiplicative $n$-semigroup `(R, S.mul)` of a $t$-$(m, n)$-seminearring. -/
@[expose] def mulSemigroup (S : MNSeminearring R m n t) : PolyadicSemigroup R n where
  nonempty := S.nonempty
  op := S.mul
  op_assoc := S.mul_assoc

@[simp, grind =]
theorem mulSemigroup_op (S : MNSeminearring R m n t) :
    S.mulSemigroup.op = S.mul :=
  rfl

/-- An element `z : R` is an *absorbing zero* of a $t$-$(m, n)$-seminearring `S` if `z` is an
`S.add`-identity and an `S.mul`-zero. -/
@[expose] def IsAbsorbingZero (S : MNSeminearring R m n t) (z : R) : Prop :=
  PolyadicOp.IsIdentity S.add z ∧ PolyadicOp.IsZero S.mul z

theorem isAbsorbingZero_def (S : MNSeminearring R m n t) (z : R) :
    S.IsAbsorbingZero z ↔ PolyadicOp.IsIdentity S.add z ∧ PolyadicOp.IsZero S.mul z :=
  Iff.rfl

/-- A $t$-$(m, n)$-seminearring `S` *has an absorbing zero* if there exists `z : R` that is both
an `S.add`-identity and an `S.mul`-zero. -/
@[expose] def HasAbsorbingZero (S : MNSeminearring R m n t) : Prop :=
  ∃ z : R, S.IsAbsorbingZero z

theorem hasAbsorbingZero_def (S : MNSeminearring R m n t) :
    S.HasAbsorbingZero ↔ ∃ z : R, S.IsAbsorbingZero z :=
  Iff.rfl

/-- A $t$-$(m, n)$-seminearring is *right distributive* (with respect to its addition) if
`PolyadicOp.IsRightDistributive S.add S.mul`. -/
@[expose] def IsRightDistributive [NeZero n] (S : MNSeminearring R m n t) : Prop :=
  PolyadicOp.IsRightDistributive S.add S.mul

theorem isRightDistributive_def [NeZero n] (S : MNSeminearring R m n t) :
    S.IsRightDistributive ↔ PolyadicOp.IsRightDistributive S.add S.mul :=
  Iff.rfl

/-- A $t$-$(m, n)$-seminearring is *left distributive* (with respect to its addition) if
`PolyadicOp.IsLeftDistributive S.add S.mul`. -/
@[expose] def IsLeftDistributive [NeZero n] (S : MNSeminearring R m n t) : Prop :=
  PolyadicOp.IsLeftDistributive S.add S.mul

theorem isLeftDistributive_def [NeZero n] (S : MNSeminearring R m n t) :
    S.IsLeftDistributive ↔ PolyadicOp.IsLeftDistributive S.add S.mul :=
  Iff.rfl

/-- A $t$-$(m, n)$-seminearring is *(fully) distributive* if `S.mul` is $s$-distributive with
respect to `S.add` for every `s : Fin n`. -/
@[expose] def IsDistributive (S : MNSeminearring R m n t) : Prop :=
  PolyadicOp.IsDistributive S.add S.mul

theorem isDistributive_def (S : MNSeminearring R m n t) :
    S.IsDistributive ↔ PolyadicOp.IsDistributive S.add S.mul :=
  Iff.rfl

/-- Predicate expressing that the operations `(S.add, S.mul)` of a $t$-$(m, n)$-seminearring form
an $(m, n)$-semiring (commutative $m$-ary addition, absorbing zero, and full distributivity). -/
@[expose] def IsMNSemiring (S : MNSeminearring R m n t) : Prop :=
  PolyadicOp.IsCommutative S.add ∧ S.HasAbsorbingZero ∧ S.IsDistributive

theorem isMNSemiring_def (S : MNSeminearring R m n t) :
    S.IsMNSemiring ↔
      PolyadicOp.IsCommutative S.add ∧ S.HasAbsorbingZero ∧ S.IsDistributive :=
  Iff.rfl

/-- The canonical powerset $t$-$(m, n)$-seminearring on `Set α` with $m$-ary union and $n$-ary
intersection, for any type `α` and any slot `t : Fin n`. -/
@[expose] def powerset (α : Type u) (m n : ℕ) (t : Fin n) : MNSeminearring (Set α) m n t where
  nonempty := ⟨∅⟩
  add := fun A => ⋃ r : Fin m, A r
  mul := fun B => ⋂ r : Fin n, B r
  add_assoc := PolyadicOp.isAssociative_fin_iUnion m
  mul_assoc := PolyadicOp.isAssociative_fin_iInter n
  mul_distrib := PolyadicOp.isTDistributive_fin_iUnion_iInter t

@[simp, grind =]
theorem powerset_add (α : Type u) (m n : ℕ) (t : Fin n) (A : Fin m → Set α) :
    (powerset α m n t).add A = ⋃ r : Fin m, A r :=
  rfl

@[simp, grind =]
theorem powerset_mul (α : Type u) (m n : ℕ) (t : Fin n) (B : Fin n → Set α) :
    (powerset α m n t).mul B = ⋂ r : Fin n, B r :=
  rfl

/-- The empty set `∅` is an absorbing zero of the powerset $t$-$(m, n)$-seminearring. -/
theorem isAbsorbingZero_empty_powerset (α : Type u) (m : ℕ) {n : ℕ} (t : Fin n) :
    (powerset α m n t).IsAbsorbingZero ∅ := by
  constructor
  · intro A i
    ext x
    simp only [powerset_add, Set.mem_iUnion]
    constructor
    · rintro ⟨r, hr⟩
      by_cases hri : r = i
      · subst hri; simpa using hr
      · simp [PolyadicOp.constAt_of_ne _ _ hri] at hr
    · intro hx
      exact ⟨i, by simpa using hx⟩
  · intro B i hi
    ext x
    simp only [powerset_mul, Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
    exact ⟨i, by simp [hi]⟩

/-- Every `Semiring` (in particular every `Ring`) induces a canonical $t$-$(m, n)$-seminearring
with $m$-ary addition `∑ r, a r` and $n$-ary ordered multiplication `(List.ofFn b).prod`. -/
@[expose] def ofSemiring (R : Type u) [Semiring R] (m n : ℕ) (t : Fin n) :
    MNSeminearring R m n t where
  nonempty := ⟨0⟩
  add := fun a => ∑ r : Fin m, a r
  mul := fun b => (List.ofFn b).prod
  add_assoc := PolyadicOp.isAssociative_fin_sum m
  mul_assoc := PolyadicOp.isAssociative_list_prod n
  mul_distrib := PolyadicOp.isTDistributive_fin_sum_list_prod t

@[simp, grind =]
theorem ofSemiring_add (R : Type u) [Semiring R] (m n : ℕ) (t : Fin n) (a : Fin m → R) :
    (ofSemiring R m n t).add a = ∑ r : Fin m, a r :=
  rfl

@[simp, grind =]
theorem ofSemiring_mul (R : Type u) [Semiring R] (m n : ℕ) (t : Fin n) (b : Fin n → R) :
    (ofSemiring R m n t).mul b = (List.ofFn b).prod :=
  rfl

/-- In a commutative semiring, the $n$-ary multiplication of `ofSemiring` coincides with the
unordered `Finset` product `∏ r : Fin n, b r`. -/
theorem ofSemiring_mul_eq_prod {R : Type u} [CommSemiring R] (m n : ℕ) (t : Fin n)
    (b : Fin n → R) :
    (ofSemiring R m n t).mul b = ∏ r : Fin n, b r := by
  simp only [ofSemiring_mul, List.ofFn_eq_map, Finset.prod_eq_multiset_prod]
  change (List.map b (List.finRange n)).prod =
    (Multiset.map b (List.finRange n : Multiset (Fin n))).prod
  rw [Multiset.map_coe, Multiset.prod_coe]

/-- `0 : R` is an absorbing zero of `ofSemiring R m n t`. -/
theorem isAbsorbingZero_zero_ofSemiring (R : Type u) [Semiring R] (m n : ℕ) (t : Fin n) :
    (ofSemiring R m n t).IsAbsorbingZero 0 := by
  constructor
  · intro a i
    simp [ofSemiring, PolyadicOp.constAt, Function.update_apply]
  · intro b i hi
    simp only [ofSemiring_mul]
    have hmem : (0 : R) ∈ List.ofFn b := by
      rw [List.mem_ofFn]
      exact ⟨i, hi⟩
    exact List.prod_eq_zero hmem

/-- `ofSemiring R m n t` is in fact an $(m, n)$-semiring. -/
theorem isMNSemiring_ofSemiring (R : Type u) [Semiring R] (m n : ℕ) (t : Fin n) :
    (ofSemiring R m n t).IsMNSemiring :=
  ⟨PolyadicOp.isCommutative_fin_sum m,
   ⟨0, isAbsorbingZero_zero_ofSemiring R m n t⟩,
   fun s => PolyadicOp.isTDistributive_fin_sum_list_prod s⟩

/-- `powerset α m n t` is an $(m, n)$-semiring. -/
theorem isMNSemiring_powerset (α : Type u) (m : ℕ) {n : ℕ} (t : Fin n) :
    (powerset α m n t).IsMNSemiring :=
  ⟨PolyadicOp.isCommutative_fin_iUnion m,
   ⟨∅, isAbsorbingZero_empty_powerset α m t⟩,
   fun s => PolyadicOp.isTDistributive_fin_iUnion_iInter s⟩

end MNSeminearring

/-- An *$(m, n)$-semiring* on a nonempty set `R` consists of a commutative $m$-semigroup
`(R, add)`, an $n$-semigroup `(R, mul)`, a zero element `zero` that is an `add`-identity and
`mul`-zero, and full distributivity of `mul` with respect to `add` in every slot. -/
structure MNSemiring (R : Type u) (m n : ℕ) where
  /-- The $m$-ary addition operation `f : R^m → R`. -/
  add : (Fin m → R) → R
  /-- The $n$-ary multiplication operation `g : R^n → R`. -/
  mul : (Fin n → R) → R
  /-- The distinguished zero element `0 ∈ R`. -/
  zero : R
  /-- Associativity of the $m$-ary addition `add`. -/
  add_assoc : PolyadicOp.IsAssociative add
  /-- Commutativity of the $m$-ary addition `add`. -/
  add_comm : PolyadicOp.IsCommutative add
  /-- Associativity of the $n$-ary multiplication `mul`. -/
  mul_assoc : PolyadicOp.IsAssociative mul
  /-- `zero` is an `add`-identity. -/
  zero_isIdentity : PolyadicOp.IsIdentity add zero
  /-- `zero` is a `mul`-zero. -/
  zero_isZero : PolyadicOp.IsZero mul zero
  /-- Full distributivity of `mul` with respect to `add`. -/
  mul_distrib : PolyadicOp.IsDistributive add mul

namespace MNSemiring

variable {R : Type u} {m n : ℕ}

/-- Two $(m, n)$-semiring structures on the same carrier are equal iff their addition,
multiplication, and zero element agree. -/
@[ext]
theorem ext {S₁ S₂ : MNSemiring R m n}
    (hadd : S₁.add = S₂.add) (hmul : S₁.mul = S₂.mul) (hzero : S₁.zero = S₂.zero) :
    S₁ = S₂ := by
  cases S₁
  cases S₂
  congr

/-- The underlying additive commutative $m$-semigroup `(R, S.add)` of an $(m, n)$-semiring. -/
@[expose] def addCommSemigroup (S : MNSemiring R m n) : PolyadicCommSemigroup R m where
  nonempty := ⟨S.zero⟩
  op := S.add
  op_assoc := S.add_assoc
  op_comm := S.add_comm

@[simp, grind =]
theorem addCommSemigroup_op (S : MNSemiring R m n) :
    S.addCommSemigroup.op = S.add :=
  rfl

/-- The underlying multiplicative $n$-semigroup `(R, S.mul)` of an $(m, n)$-semiring. -/
@[expose] def mulSemigroup (S : MNSemiring R m n) : PolyadicSemigroup R n where
  nonempty := ⟨S.zero⟩
  op := S.mul
  op_assoc := S.mul_assoc

@[simp, grind =]
theorem mulSemigroup_op (S : MNSemiring R m n) :
    S.mulSemigroup.op = S.mul :=
  rfl

/-- Every $(m, n)$-semiring yields a $t$-$(m, n)$-seminearring for every slot `t : Fin n`. -/
@[expose] def toMNSeminearring (S : MNSemiring R m n) (t : Fin n) : MNSeminearring R m n t where
  nonempty := ⟨S.zero⟩
  add := S.add
  mul := S.mul
  add_assoc := S.add_assoc
  mul_assoc := S.mul_assoc
  mul_distrib := S.mul_distrib t

@[simp, grind =]
theorem toMNSeminearring_add (S : MNSemiring R m n) (t : Fin n) :
    (S.toMNSeminearring t).add = S.add :=
  rfl

@[simp, grind =]
theorem toMNSeminearring_mul (S : MNSemiring R m n) (t : Fin n) :
    (S.toMNSeminearring t).mul = S.mul :=
  rfl

/-- The underlying $t$-$(m, n)$-seminearring of an $(m, n)$-semiring satisfies `IsMNSemiring`. -/
theorem isMNSemiring_toMNSeminearring (S : MNSemiring R m n) (t : Fin n) :
    (S.toMNSeminearring t).IsMNSemiring :=
  ⟨S.add_comm, ⟨S.zero, S.zero_isIdentity, S.zero_isZero⟩, S.mul_distrib⟩

/-- Construct the canonical powerset $(m, n)$-semiring `(Set α, ⋃, ⋂, ∅)`. -/
@[expose] def powerset (α : Type u) (m n : ℕ) : MNSemiring (Set α) m n where
  add := fun A => ⋃ r : Fin m, A r
  mul := fun B => ⋂ r : Fin n, B r
  zero := ∅
  add_assoc := PolyadicOp.isAssociative_fin_iUnion m
  add_comm := PolyadicOp.isCommutative_fin_iUnion m
  mul_assoc := PolyadicOp.isAssociative_fin_iInter n
  zero_isIdentity := fun A i => by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨r, hr⟩
      by_cases hri : r = i
      · subst hri; simpa using hr
      · simp [PolyadicOp.constAt_of_ne _ _ hri] at hr
    · intro hx
      exact ⟨i, by simpa using hx⟩
  zero_isZero := fun B i hi => by
    ext x
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
    exact ⟨i, by simp [hi]⟩
  mul_distrib := fun s => PolyadicOp.isTDistributive_fin_iUnion_iInter s

@[simp, grind =]
theorem powerset_add (α : Type u) (m n : ℕ) (A : Fin m → Set α) :
    (powerset α m n).add A = ⋃ r : Fin m, A r :=
  rfl

@[simp, grind =]
theorem powerset_mul (α : Type u) (m n : ℕ) (B : Fin n → Set α) :
    (powerset α m n).mul B = ⋂ r : Fin n, B r :=
  rfl

@[simp, grind =]
theorem powerset_zero (α : Type u) (m n : ℕ) :
    (powerset α m n).zero = (∅ : Set α) :=
  rfl

/-- Construct an $(m, n)$-semiring from any `Semiring R`. -/
@[expose] def ofSemiring (R : Type u) [Semiring R] (m n : ℕ) : MNSemiring R m n where
  add := fun a => ∑ r : Fin m, a r
  mul := fun b => (List.ofFn b).prod
  zero := 0
  add_assoc := PolyadicOp.isAssociative_fin_sum m
  add_comm := PolyadicOp.isCommutative_fin_sum m
  mul_assoc := PolyadicOp.isAssociative_list_prod n
  zero_isIdentity := fun a i => by
    simp [PolyadicOp.constAt, Function.update_apply]
  zero_isZero := fun b i hi => by
    exact List.prod_eq_zero (List.mem_ofFn.mpr ⟨i, hi⟩)
  mul_distrib := fun s => PolyadicOp.isTDistributive_fin_sum_list_prod s

@[simp, grind =]
theorem ofSemiring_add (R : Type u) [Semiring R] (m n : ℕ) (a : Fin m → R) :
    (ofSemiring R m n).add a = ∑ r : Fin m, a r :=
  rfl

@[simp, grind =]
theorem ofSemiring_mul (R : Type u) [Semiring R] (m n : ℕ) (b : Fin n → R) :
    (ofSemiring R m n).mul b = (List.ofFn b).prod :=
  rfl

@[simp, grind =]
theorem ofSemiring_zero (R : Type u) [Semiring R] (m n : ℕ) :
    (ofSemiring R m n).zero = (0 : R) :=
  rfl

end MNSemiring

end MNSeminearringDefs

end PaperLib
