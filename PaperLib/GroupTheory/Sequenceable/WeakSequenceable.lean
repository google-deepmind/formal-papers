/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.GroupTheory.Sequenceable.Subset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Multiset.Basic

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Weak Sequenceability of Subsets and Multisets

Foundational definitions and structural API for $t$-weak sequenceability of subsets and multisets
in arbitrary (not necessarily abelian) groups:

1. **Prefix products / prefix sums (`Sequenceable.prefixProd`, `Sequenceable.prefixSum`)** and the
   $t$-weak distinctness predicate `Sequenceable.HasTWeakPartialProd` (`HasTWeakPartialSum`),
   requiring `prefixProd a i ≠ prefixProd a j` whenever `1 ≤ j - i ≤ t`.
2. **$t$-weak subset and multiset sequenceability**: `Sequenceable.IsTWeakSubsetSequencing`,
   `Sequenceable.IsTWeakSubsetSequenceable`, `Sequenceable.IsTWeakMultisetSequencing`, and
   `Sequenceable.IsTWeakMultisetSequenceable` (with `@[to_additive]` additive counterparts),
   along with `MulEquiv`/`AddEquiv` transport, `Multiplicative` bridges, and bridges from full
   subset sequenceability (`IsSubsetSequencing`).
3. **Base cases and zero-exclusion sharpness**: $t$-weak subset sequenceability of `∅`, singletons
   `{x}` (`x ≠ 1`), and pairs `{x, y}` (`x * y ≠ 1` when `2 ≤ t`) in left-cancellative monoids,
   plus non-sequenceability of `{0, a}` when `1 ≤ t`.

## Main declarations

- `Sequenceable.prefixProd`, `Sequenceable.prefixSum`, `Sequenceable.prefixProd_zero`,
  `Sequenceable.prefixProd_succ`, `Sequenceable.prefixProd_last_eq_list_prod`,
  `Sequenceable.prefixProd_append_left`, `Sequenceable.prefixProd_append_right`,
  `Sequenceable.prefixProd_snoc_castSucc`, `Sequenceable.prefixProd_snoc_last`,
  `Sequenceable.prefixProd_inv_mul_eq_list_prod`.
- `Sequenceable.HasTWeakPartialProd`, `Sequenceable.HasTWeakPartialSum`,
  `Sequenceable.IsTWeakSubsetSequencing`, `Sequenceable.IsAddTWeakSubsetSequencing`,
  `Sequenceable.IsTWeakSubsetSequenceable`, `Sequenceable.IsAddTWeakSubsetSequenceable`,
  `Sequenceable.IsTWeakMultisetSequencing`, `Sequenceable.IsAddTWeakMultisetSequencing`,
  `Sequenceable.IsTWeakMultisetSequenceable`, `Sequenceable.IsAddTWeakMultisetSequenceable`.
- `Sequenceable.isTWeakSubsetSequenceable_empty`,
  `Sequenceable.isTWeakSubsetSequenceable_singleton`,
  `Sequenceable.isTWeakSubsetSequenceable_pair`,
  `Sequenceable.not_isAddTWeakSubsetSequenceable_pair_zero`.

## References

* Simone Costa, *Weak multiset sequenceability and weak BHR conjecture*, arXiv:2403.06781 (2024)
  (source licensed under CC BY 4.0).
-/

public section

universe u

namespace Sequenceable

/-! ### 1. Prefix Products and Weak Partial-Product Predicates -/

section PrefixProd

variable {G H : Type*}

/-- Prefix products of `a : Fin n → G`: `prefixProd a 0 = 1`, and for `k : Fin n`,
`prefixProd a k.succ = prefixProd a k.castSucc * a k`. -/
@[expose, to_additive /-- Prefix sums of `a : Fin n → G`: `prefixSum a 0 = 0`, and for `k : Fin n`,
`prefixSum a k.succ = prefixSum a k.castSucc + a k`. -/]
def prefixProd [MulOneClass G] {n : ℕ} (a : Fin n → G) (i : Fin (n + 1)) : G :=
  Nat.rec (motive := fun k ↦ k < n + 1 → G) (fun _ ↦ 1)
    (fun k ih hk ↦ ih (Nat.lt_of_succ_lt hk) * a ⟨k, Nat.lt_of_succ_lt_succ hk⟩) i.val i.isLt

@[to_additive]
lemma prefixProd_def [MulOneClass G] {n : ℕ} (a : Fin n → G) (i : Fin (n + 1)) :
    prefixProd a i =
      Nat.rec (motive := fun k ↦ k < n + 1 → G) (fun _ ↦ 1)
        (fun k ih hk ↦ ih (Nat.lt_of_succ_lt hk) * a ⟨k, Nat.lt_of_succ_lt_succ hk⟩) i.val i.isLt :=
  rfl

@[to_additive (attr := simp, grind =)]
lemma prefixProd_zero [MulOneClass G] {n : ℕ} (a : Fin n → G) :
    prefixProd a 0 = 1 := rfl

@[to_additive (attr := simp, grind =)]
lemma prefixProd_mk_zero [MulOneClass G] {n : ℕ} (a : Fin n → G) :
    prefixProd a ⟨0, Nat.succ_pos n⟩ = 1 := rfl

@[to_additive (attr := simp, grind =)]
lemma prefixProd_mk_succ [MulOneClass G] {n : ℕ} (a : Fin n → G) {k : ℕ} (hk : k + 1 < n + 1) :
    prefixProd a ⟨k + 1, hk⟩ =
      prefixProd a ⟨k, Nat.lt_of_succ_lt hk⟩ * a ⟨k, Nat.lt_of_succ_lt_succ hk⟩ := rfl

@[to_additive (attr := simp, grind =)]
lemma prefixProd_succ [MulOneClass G] {n : ℕ} (a : Fin n → G) (k : Fin n) :
    prefixProd a k.succ = prefixProd a k.castSucc * a k := rfl

/-- The prefix product of `a : Fin n → G` at `k.succ` equals `partialProd a k`. -/
@[to_additive /-- The prefix sum of `a : Fin n → G` at `k.succ` equals `partialSum a k`. -/]
theorem prefixProd_succ_eq_partialProd [Group G] {n : ℕ} (a : Fin n → G) (k : Fin n) :
    prefixProd a k.succ = partialProd a k := by
  rcases k with ⟨k, hk⟩
  induction k with
  | zero =>
    rw [Fin.succ_mk, prefixProd_mk_succ, prefixProd_mk_zero, one_mul]
    exact (partialProd_mk_zero a hk).symm
  | succ k ih =>
    have hk' : k < n := Nat.lt_of_succ_lt hk
    change prefixProd a ⟨k + 2, Nat.succ_lt_succ hk⟩ = partialProd a ⟨k + 1, hk⟩
    rw [prefixProd_mk_succ, partialProd_mk_succ, ← ih hk']
    rfl

/-- Group homomorphisms commute with `prefixProd`. -/
@[to_additive (attr := simp, grind =) /-- Additive homomorphisms commute with `prefixSum`. -/]
theorem prefixProd_comp_hom [Monoid G] [Monoid H] (f : G →* H) {n : ℕ} (a : Fin n → G)
    (i : Fin (n + 1)) : prefixProd (f ∘ a) i = f (prefixProd a i) := by
  rcases i with ⟨k, hk⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prefixProd_mk_succ, ih (Nat.lt_of_succ_lt hk), prefixProd_mk_succ, Function.comp_apply,
      map_mul]

/-- Prefix products on `Fin.castLE hle` match prefix products on the full sequence. -/
@[to_additive /-- Prefix sums on `Fin.castLE hle` match prefix sums on the full sequence. -/]
theorem prefixProd_castLE [MulOneClass G] {n m : ℕ} (hle : m ≤ n) (a : Fin n → G)
    (i : Fin (m + 1)) :
    prefixProd (a ∘ Fin.castLE hle) i =
      prefixProd a ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_succ hle)⟩ := by
  rcases i with ⟨k, hk⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [prefixProd_mk_succ, ih (Nat.lt_of_succ_lt hk), prefixProd_mk_succ]
    rfl

/-- The final prefix product `prefixProd a (Fin.last n)` equals `(List.ofFn a).prod`. -/
@[to_additive /-- The final prefix sum `prefixSum a (Fin.last n)` equals `(List.ofFn a).sum`. -/]
theorem prefixProd_last_eq_list_prod [Monoid G] :
    ∀ {n : ℕ} (a : Fin n → G), prefixProd a (Fin.last n) = (List.ofFn a).prod
  | 0, a => by simp [Fin.last]
  | n + 1, a => by
    have hprev : prefixProd a (Fin.last n).castSucc =
        prefixProd (a ∘ Fin.castSucc) (Fin.last n) := by
      have hcast : ∀ k (hk : k < n + 1),
          prefixProd a ⟨k, Nat.lt_succ_of_lt hk⟩ = prefixProd (a ∘ Fin.castSucc) ⟨k, hk⟩ := by
        intro k hk
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [prefixProd_mk_succ, ih (Nat.lt_of_succ_lt hk), prefixProd_mk_succ]
          rfl
      exact hcast n (Nat.lt_succ_self n)
    have hlast : (Fin.last (n + 1) : Fin (n + 2)) = (Fin.last n).succ := rfl
    rw [hlast, prefixProd_succ, hprev, prefixProd_last_eq_list_prod (a ∘ Fin.castSucc),
      List.ofFn_succ', List.prod_concat]
    rfl

/-- Prefix products of `Fin.append a b` agree with `prefixProd a` on the prefix `k ≤ m`. -/
@[to_additive /-- Prefix sums of `Fin.append a b` agree with `prefixSum a` on `k ≤ m`. -/]
theorem prefixProd_append_left [MulOneClass G] {m k : ℕ} (a : Fin m → G) (b : Fin k → G)
    (i : Fin (m + 1)) :
    prefixProd (Fin.append a b)
        ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.add_le_add_right (Nat.le_add_right m k) 1)⟩ =
      prefixProd a i := by
  rcases i with ⟨r, hr⟩
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [prefixProd_mk_succ, ih (Nat.lt_of_succ_lt hr), prefixProd_mk_succ]
    congr 1
    exact Fin.append_left a b ⟨r, Nat.lt_of_succ_lt_succ hr⟩

/-- Prefix products of `Fin.append a b` at `m + r` equal
`prefixProd a (Fin.last m) * prefixProd b r`. -/
@[to_additive /-- Prefix sums of `Fin.append a b` at `m + r` equal
`prefixSum a (Fin.last m) + prefixSum b r`. -/]
theorem prefixProd_append_right [Monoid G] {m k : ℕ} (a : Fin m → G) (b : Fin k → G)
    (j : Fin (k + 1)) :
    prefixProd (Fin.append a b) ⟨m + j.val, by omega⟩ =
      prefixProd a (Fin.last m) * prefixProd b j := by
  rcases j with ⟨r, hr⟩
  induction r with
  | zero =>
    simpa [Fin.last] using prefixProd_append_left a b (Fin.last m)
  | succ r ih =>
    have hstep : prefixProd (Fin.append a b) ⟨m + (r + 1), by omega⟩ =
        prefixProd (Fin.append a b) ⟨m + r, by omega⟩ *
          Fin.append a b ⟨m + r, by omega⟩ := by
      have : (⟨m + (r + 1), by omega⟩ : Fin (m + k + 1)) = ⟨(m + r) + 1, by omega⟩ :=
        Fin.ext (Nat.add_assoc m r 1).symm
      rw [this, prefixProd_mk_succ]
    rw [hstep, ih (Nat.lt_of_succ_lt hr), prefixProd_mk_succ, mul_assoc]
    congr 1
    have hfin : (⟨m + r, by omega⟩ : Fin (m + k)) = Fin.natAdd m ⟨r, Nat.lt_of_succ_lt_succ hr⟩ :=
      Fin.ext rfl
    rw [hfin, Fin.append_right]

/-- Prefix products of `Fin.snoc a x` match `prefixProd a` on `i ≤ m`. -/
@[to_additive /-- Prefix sums of `Fin.snoc a x` match `prefixSum a` on `i ≤ m`. -/]
theorem prefixProd_snoc_castSucc [MulOneClass G] {m : ℕ} (a : Fin m → G) (x : G)
    (i : Fin (m + 1)) :
    prefixProd (Fin.snoc a x) i.castSucc = prefixProd a i := by
  rcases i with ⟨r, hr⟩
  induction r with
  | zero => rfl
  | succ r ih =>
    have h1 : (⟨r + 1, hr⟩ : Fin (m + 1)).castSucc = ⟨r + 1, by omega⟩ := rfl
    rw [h1, prefixProd_mk_succ]
    have hcast : (⟨r, Nat.lt_of_succ_lt (by omega : r + 1 < m + 2)⟩ : Fin (m + 2)) =
        (⟨r, Nat.lt_of_succ_lt hr⟩ : Fin (m + 1)).castSucc := rfl
    rw [hcast, ih (Nat.lt_of_succ_lt hr), prefixProd_mk_succ]
    congr 1
    exact Fin.snoc_castSucc (α := fun _ ↦ G) x a ⟨r, Nat.lt_of_succ_lt_succ hr⟩

@[to_additive (attr := simp)]
theorem prefixProd_snoc_last [MulOneClass G] {m : ℕ} (a : Fin m → G) (x : G) :
    prefixProd (Fin.snoc a x) (Fin.last (m + 1)) = prefixProd a (Fin.last m) * x := by
  have hlast : (Fin.last (m + 1) : Fin (m + 2)) = (Fin.last m).succ := rfl
  rw [hlast, prefixProd_succ, prefixProd_snoc_castSucc, Fin.snoc_last]

/-- Left quotient `(prefixProd a i)⁻¹ * prefixProd a j` equals the slice product
`(List.ofFn (fun r : Fin (j.1 - i.1) ↦ a ⟨i.1 + r.1, ...⟩)).prod` for `i ≤ j`. -/
@[to_additive /-- Left difference `-prefixSum a i + prefixSum a j` equals the slice sum
`(List.ofFn (fun r : Fin (j.1 - i.1) ↦ a ⟨i.1 + r.1, ...⟩)).sum` for `i ≤ j`. -/]
theorem prefixProd_inv_mul_eq_list_prod [Group G] {n : ℕ} (a : Fin n → G)
    {i j : Fin (n + 1)} (hij : i ≤ j) :
    (prefixProd a i)⁻¹ * prefixProd a j =
      (List.ofFn fun r : Fin (j.val - i.val) ↦ a ⟨i.val + r.val, by omega⟩).prod := by
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  change i ≤ j at hij
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => simp
  | succ d ih =>
    have hlt : i + d < n + 1 := by omega
    have hstep : prefixProd a ⟨i + (d + 1), hj⟩ =
        prefixProd a ⟨i + d, hlt⟩ * a ⟨i + d, by omega⟩ := by
      have : (⟨i + (d + 1), hj⟩ : Fin (n + 1)) = ⟨(i + d) + 1, hj⟩ :=
        Fin.ext (Nat.add_assoc i d 1).symm
      rw [this, prefixProd_mk_succ]
    rw [hstep, ← mul_assoc, ih hlt (Nat.le_add_right i d)]
    have hlist :
        (List.ofFn fun r : Fin (i + (d + 1) - i) ↦ a ⟨i + r.val, by omega⟩) =
          (List.ofFn fun r : Fin (i + d - i) ↦ a ⟨i + r.val, by omega⟩).concat
            (a ⟨i + d, by omega⟩) := by
      rw [List.concat_eq_append]
      apply List.ext_getElem
      · simp
      · intro k hk1 hk2
        simp only [List.length_ofFn] at hk1
        rw [List.getElem_ofFn]
        by_cases hkd : k < i + d - i
        · rw [List.getElem_append_left (by simpa using hkd), List.getElem_ofFn]
        · rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt hkd)]
          simp only [List.length_ofFn, List.getElem_singleton]
          congr 2
          omega
    rw [hlist, List.prod_concat]

/-- `Multiplicative.toAdd` converts `prefixProd` into `prefixSum`. -/
@[simp, grind =]
theorem toAdd_prefixProd {A : Type*} [AddMonoid A] {n : ℕ}
    (a : Fin n → Multiplicative A) (i : Fin (n + 1)) :
    Multiplicative.toAdd (prefixProd a i) = prefixSum (Multiplicative.toAdd ∘ a) i := by
  rcases i with ⟨k, hk⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prefixProd_mk_succ, prefixSum_mk_succ, ← ih (Nat.lt_of_succ_lt hk)]
    rfl

/-- `Multiplicative.ofAdd` converts `prefixSum` into `prefixProd`. -/
@[simp, grind =]
theorem ofAdd_prefixSum {A : Type*} [AddMonoid A] {n : ℕ} (a : Fin n → A) (i : Fin (n + 1)) :
    Multiplicative.ofAdd (prefixSum a i) = prefixProd (Multiplicative.ofAdd ∘ a) i := by
  rcases i with ⟨k, hk⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prefixSum_mk_succ, prefixProd_mk_succ, ← ih (Nat.lt_of_succ_lt hk)]
    rfl

end PrefixProd

/-! ### 2. $t$-Weak Partial Products, Subsets, and Multisets -/

section WeakDefs

variable {G H : Type*}

/-- A finite sequence `a : Fin n → G` has $t$-weakly distinct partial products
(`HasTWeakPartialProd t a`) if `prefixProd a i ≠ prefixProd a j` whenever `i < j` and
`j.1 - i.1 ≤ t`. -/
@[to_additive /-- A finite sequence `a : Fin n → G` has $t$-weakly distinct partial sums
(`HasTWeakPartialSum t a`) if `prefixSum a i ≠ prefixSum a j` whenever `i < j` and
`j.1 - i.1 ≤ t`. -/]
def HasTWeakPartialProd [MulOneClass G] (t : ℕ) {n : ℕ} (a : Fin n → G) : Prop :=
  ∀ i j : Fin (n + 1), i < j → j.val - i.val ≤ t → prefixProd a i ≠ prefixProd a j

@[to_additive]
lemma hasTWeakPartialProd_def [MulOneClass G] (t : ℕ) {n : ℕ} (a : Fin n → G) :
    HasTWeakPartialProd t a =
      (∀ i j : Fin (n + 1), i < j → j.val - i.val ≤ t → prefixProd a i ≠ prefixProd a j) := by rfl

@[to_additive (attr := simp, grind =)]
lemma hasTWeakPartialProd_iff [MulOneClass G] (t : ℕ) {n : ℕ} (a : Fin n → G) :
    HasTWeakPartialProd t a ↔
      ∀ i j : Fin (n + 1), i < j → j.val - i.val ≤ t → prefixProd a i ≠ prefixProd a j := by
  exact Iff.rfl

/-- Every finite sequence has $0$-weakly distinct partial products. -/
@[to_additive /-- Every finite sequence has $0$-weakly distinct partial sums. -/]
theorem hasTWeakPartialProd_zero [MulOneClass G] {n : ℕ} (a : Fin n → G) :
    HasTWeakPartialProd 0 a := by
  intro i j hij hle
  have hlt : i.val < j.val := hij
  omega

/-- Monotonicity of `HasTWeakPartialProd` in `t`. -/
@[to_additive /-- Monotonicity of `HasTWeakPartialSum` in `t`. -/]
theorem HasTWeakPartialProd.mono [MulOneClass G] {s t n : ℕ} {a : Fin n → G} (hst : s ≤ t)
    (ha : HasTWeakPartialProd t a) : HasTWeakPartialProd s a :=
  fun i j hij hle ↦ ha i j hij (hle.trans hst)

/-- Transport of `HasTWeakPartialProd` along a `MulEquiv`. -/
@[to_additive AddEquiv.hasTWeakPartialSum_comp
  /-- Transport of `HasTWeakPartialSum` along an `AddEquiv`. -/]
theorem MulEquiv.hasTWeakPartialProd_comp [Monoid G] [Monoid H] (e : G ≃* H) (t : ℕ) {n : ℕ}
    {a : Fin n → G} (ha : HasTWeakPartialProd t a) : HasTWeakPartialProd t (e ∘ a) := by
  intro i j hij hle hEq
  have hcomp : (⇑e ∘ a) = (⇑e.toMonoidHom ∘ a) := rfl
  rw [hcomp, prefixProd_comp_hom, prefixProd_comp_hom] at hEq
  exact ha i j hij hle (e.injective hEq)

/-- A finite sequence `a : Fin n → G` is a $t$-weak subset sequencing of `A : Set G` if `a` is an
injective enumeration of `A` with $t$-weakly distinct partial products. -/
@[to_additive IsAddTWeakSubsetSequencing /-- A finite sequence `a : Fin n → G` is an
additive $t$-weak subset sequencing of `A : Set G` if `a` is an injective enumeration of `A` with
$t$-weakly distinct partial sums. -/]
def IsTWeakSubsetSequencing [MulOneClass G] (t : ℕ) (A : Set G) {n : ℕ} (a : Fin n → G) : Prop :=
  Function.Injective a ∧ Set.range a = A ∧ HasTWeakPartialProd t a

/-- A subset `A : Set G` is $t$-weakly sequenceable if it admits a $t$-weak subset sequencing. -/
@[to_additive IsAddTWeakSubsetSequenceable /-- A subset `A : Set G` is additively
$t$-weakly sequenceable if it admits an additive $t$-weak subset sequencing. -/]
def IsTWeakSubsetSequenceable [MulOneClass G] (t : ℕ) (A : Set G) : Prop :=
  ∃ (n : ℕ) (a : Fin n → G), IsTWeakSubsetSequencing t A a

@[to_additive isAddTWeakSubsetSequencing_def]
lemma isTWeakSubsetSequencing_def [MulOneClass G] (t : ℕ) (A : Set G) {n : ℕ} (a : Fin n → G) :
    IsTWeakSubsetSequencing t A a =
      (Function.Injective a ∧ Set.range a = A ∧ HasTWeakPartialProd t a) := by rfl

@[to_additive (attr := simp, grind =) isAddTWeakSubsetSequencing_iff]
lemma isTWeakSubsetSequencing_iff [MulOneClass G] (t : ℕ) (A : Set G) {n : ℕ} (a : Fin n → G) :
    IsTWeakSubsetSequencing t A a ↔
      Function.Injective a ∧ Set.range a = A ∧ HasTWeakPartialProd t a := by exact Iff.rfl

@[to_additive isAddTWeakSubsetSequenceable_def]
lemma isTWeakSubsetSequenceable_def [MulOneClass G] (t : ℕ) (A : Set G) :
    IsTWeakSubsetSequenceable t A = ∃ (n : ℕ) (a : Fin n → G), IsTWeakSubsetSequencing t A a := by
  rfl

@[to_additive (attr := simp, grind =) isAddTWeakSubsetSequenceable_iff]
lemma isTWeakSubsetSequenceable_iff [MulOneClass G] (t : ℕ) (A : Set G) :
    IsTWeakSubsetSequenceable t A ↔ ∃ (n : ℕ) (a : Fin n → G), IsTWeakSubsetSequencing t A a := by
  exact Iff.rfl

@[to_additive]
lemma IsTWeakSubsetSequencing.injective [MulOneClass G] {t : ℕ} {A : Set G} {n : ℕ}
    {a : Fin n → G} (ha : IsTWeakSubsetSequencing t A a) : Function.Injective a := ha.1

@[to_additive]
lemma IsTWeakSubsetSequencing.range_eq [MulOneClass G] {t : ℕ} {A : Set G} {n : ℕ}
    {a : Fin n → G} (ha : IsTWeakSubsetSequencing t A a) : Set.range a = A := ha.2.1

@[to_additive]
lemma IsTWeakSubsetSequencing.hasTWeakPartialProd [MulOneClass G] {t : ℕ} {A : Set G} {n : ℕ}
    {a : Fin n → G} (ha : IsTWeakSubsetSequencing t A a) : HasTWeakPartialProd t a := ha.2.2

@[to_additive]
lemma IsTWeakSubsetSequencing.finite [MulOneClass G] {t : ℕ} {A : Set G} {n : ℕ}
    {a : Fin n → G} (ha : IsTWeakSubsetSequencing t A a) : A.Finite :=
  ha.range_eq ▸ Set.finite_range a

@[to_additive]
lemma IsTWeakSubsetSequencing.card_eq [MulOneClass G] {t : ℕ} {A : Set G} {n : ℕ}
    {a : Fin n → G} (ha : IsTWeakSubsetSequencing t A a) : n = A.ncard := by
  rw [← ha.range_eq, Set.ncard_range_of_injective ha.injective, Nat.card_fin]

@[to_additive]
lemma IsTWeakSubsetSequenceable.finite [MulOneClass G] {t : ℕ} {A : Set G}
    (hA : IsTWeakSubsetSequenceable t A) : A.Finite :=
  let ⟨_, _, ha⟩ := hA; ha.finite

@[to_additive isAddTWeakSubsetSequenceable_iff_exists_fin_ncard]
theorem isTWeakSubsetSequenceable_iff_exists_fin_ncard [MulOneClass G] (t : ℕ) (A : Set G) :
    IsTWeakSubsetSequenceable t A ↔ ∃ a : Fin A.ncard → G, IsTWeakSubsetSequencing t A a :=
  ⟨fun ⟨_, a, ha⟩ ↦ ha.card_eq ▸ ⟨a, ha⟩, fun ⟨a, ha⟩ ↦ ⟨A.ncard, a, ha⟩⟩

@[to_additive isAddTWeakSubsetSequenceable_coe_finset_iff]
theorem isTWeakSubsetSequenceable_coe_finset_iff [MulOneClass G] (t : ℕ) (A : Finset G) :
    IsTWeakSubsetSequenceable t (A : Set G) ↔
      ∃ a : Fin A.card → G, IsTWeakSubsetSequencing t (A : Set G) a := by
  rw [isTWeakSubsetSequenceable_iff_exists_fin_ncard, Set.ncard_coe_finset]

@[to_additive AddEquiv.isAddTWeakSubsetSequencing_comp]
theorem MulEquiv.isTWeakSubsetSequencing_comp [Monoid G] [Monoid H] (e : G ≃* H) (t : ℕ)
    {A : Set G} {n : ℕ} {a : Fin n → G} (ha : IsTWeakSubsetSequencing t A a) :
    IsTWeakSubsetSequencing t (e '' A) (e ∘ a) :=
  ⟨e.injective.comp ha.injective, by rw [Set.range_comp, ha.range_eq],
    MulEquiv.hasTWeakPartialProd_comp e t ha.hasTWeakPartialProd⟩

@[to_additive AddEquiv.isAddTWeakSubsetSequenceable_image]
theorem MulEquiv.isTWeakSubsetSequenceable_image [Monoid G] [Monoid H] (e : G ≃* H) (t : ℕ)
    (A : Set G) : IsTWeakSubsetSequenceable t (e '' A) ↔ IsTWeakSubsetSequenceable t A := by
  refine ⟨fun ⟨n, b, hb⟩ ↦ ⟨n, e.symm ∘ b, ?_⟩,
    fun ⟨n, a, ha⟩ ↦ ⟨n, e ∘ a, MulEquiv.isTWeakSubsetSequencing_comp e t ha⟩⟩
  have heq : e.symm '' (e '' A) = A := by ext x; simp
  exact heq ▸ MulEquiv.isTWeakSubsetSequencing_comp e.symm t hb

/-- Bridge from full subset sequencing (`IsSubsetSequencing`) to $t$-weak subset sequencing when
`t < n`. -/
@[to_additive isAddTWeakSubsetSequencing_of_isAddSubsetSequencing
  /-- Bridge from full additive subset sequencing to $t$-weak additive subset sequencing when
  `t < n`. -/]
theorem isTWeakSubsetSequencing_of_isSubsetSequencing [Group G] {A : Set G} {n t : ℕ}
    {a : Fin n → G} (ht : t < n) (ha : IsSubsetSequencing A a) :
    IsTWeakSubsetSequencing t A a := by
  refine ⟨ha.injective, ha.range_eq, fun i j hij hle hEq ↦ ?_⟩
  rcases i with ⟨_ | i', hi⟩ <;> rcases j with ⟨_ | j', hj⟩
  · have : (⟨0, hi⟩ : Fin (n + 1)) = ⟨0, hj⟩ := rfl
    exact hij.ne this
  · have hj_lt : j' < n := Nat.lt_of_succ_lt_succ hj
    have hj' : j' + 1 < n := by
      have : j' + 1 ≤ t := by
        change (⟨j' + 1, hj⟩ : Fin (n + 1)).val - (⟨0, hi⟩ : Fin (n + 1)).val ≤ t at hle
        omega
      omega
    rw [prefixProd_mk_zero] at hEq
    have hsucc : prefixProd a (⟨j', hj_lt⟩ : Fin n).succ = partialProd a ⟨j', hj_lt⟩ :=
      prefixProd_succ_eq_partialProd a _
    have hmk : (⟨j' + 1, hj⟩ : Fin (n + 1)) = (⟨j', hj_lt⟩ : Fin n).succ := rfl
    rw [hmk, hsucc] at hEq
    exact ha.partialProd_ne_one (i := ⟨j', hj_lt⟩) (by simpa using hj') hEq.symm
  · have hlt : i' + 1 < 0 := hij
    omega
  · have hi_lt : i' < n := Nat.lt_of_succ_lt_succ hi
    have hj_lt : j' < n := Nat.lt_of_succ_lt_succ hj
    have h1 : (⟨i' + 1, hi⟩ : Fin (n + 1)) = (⟨i', hi_lt⟩ : Fin n).succ := rfl
    have h2 : (⟨j' + 1, hj⟩ : Fin (n + 1)) = (⟨j', hj_lt⟩ : Fin n).succ := rfl
    rw [h1, h2, prefixProd_succ_eq_partialProd, prefixProd_succ_eq_partialProd] at hEq
    have heq_idx := ha.partialProd_injective hEq
    have hval : i' = j' := congrArg Fin.val heq_idx
    have hlt : i' + 1 < j' + 1 := hij
    omega

/-- A finite sequence `a : Fin n → G` is a $t$-weak multiset sequencing of `M : Multiset G` if
`Multiset.ofList (List.ofFn a) = M` and `HasTWeakPartialProd t a`. -/
@[to_additive IsAddTWeakMultisetSequencing /-- A finite sequence `a : Fin n → G` is an
additive $t$-weak multiset sequencing of `M : Multiset G` if `Multiset.ofList (List.ofFn a) = M`
and `HasTWeakPartialSum t a`. -/]
def IsTWeakMultisetSequencing [MulOneClass G] (t : ℕ) (M : Multiset G) {n : ℕ}
    (a : Fin n → G) : Prop :=
  Multiset.ofList (List.ofFn a) = M ∧ HasTWeakPartialProd t a

/-- A multiset `M : Multiset G` is $t$-weakly sequenceable if it admits a $t$-weak multiset
sequencing. -/
@[to_additive IsAddTWeakMultisetSequenceable /-- A multiset `M : Multiset G` is additively
$t$-weakly sequenceable if it admits an additive $t$-weak multiset sequencing. -/]
def IsTWeakMultisetSequenceable [MulOneClass G] (t : ℕ) (M : Multiset G) : Prop :=
  ∃ (n : ℕ) (a : Fin n → G), IsTWeakMultisetSequencing t M a

@[to_additive isAddTWeakMultisetSequencing_def]
lemma isTWeakMultisetSequencing_def [MulOneClass G] (t : ℕ) (M : Multiset G) {n : ℕ}
    (a : Fin n → G) :
    IsTWeakMultisetSequencing t M a =
      (Multiset.ofList (List.ofFn a) = M ∧ HasTWeakPartialProd t a) := by rfl

@[to_additive (attr := simp, grind =) isAddTWeakMultisetSequencing_iff]
lemma isTWeakMultisetSequencing_iff [MulOneClass G] (t : ℕ) (M : Multiset G) {n : ℕ}
    (a : Fin n → G) :
    IsTWeakMultisetSequencing t M a ↔
      Multiset.ofList (List.ofFn a) = M ∧ HasTWeakPartialProd t a := by exact Iff.rfl

@[to_additive isAddTWeakMultisetSequenceable_def]
lemma isTWeakMultisetSequenceable_def [MulOneClass G] (t : ℕ) (M : Multiset G) :
    IsTWeakMultisetSequenceable t M =
      ∃ (n : ℕ) (a : Fin n → G), IsTWeakMultisetSequencing t M a := by
  rfl

@[to_additive (attr := simp, grind =) isAddTWeakMultisetSequenceable_iff]
lemma isTWeakMultisetSequenceable_iff [MulOneClass G] (t : ℕ) (M : Multiset G) :
    IsTWeakMultisetSequenceable t M ↔
      ∃ (n : ℕ) (a : Fin n → G), IsTWeakMultisetSequencing t M a := by
  exact Iff.rfl

@[to_additive]
lemma IsTWeakMultisetSequencing.multiset_eq [MulOneClass G] {t : ℕ} {M : Multiset G} {n : ℕ}
    {a : Fin n → G} (ha : IsTWeakMultisetSequencing t M a) :
    Multiset.ofList (List.ofFn a) = M := ha.1

@[to_additive]
lemma IsTWeakMultisetSequencing.hasTWeakPartialProd [MulOneClass G] {t : ℕ} {M : Multiset G}
    {n : ℕ} {a : Fin n → G} (ha : IsTWeakMultisetSequencing t M a) :
    HasTWeakPartialProd t a := ha.2

@[to_additive]
lemma IsTWeakMultisetSequencing.card_eq [MulOneClass G] {t : ℕ} {M : Multiset G} {n : ℕ}
    {a : Fin n → G} (ha : IsTWeakMultisetSequencing t M a) : n = M.card := by
  rw [← ha.multiset_eq, Multiset.coe_card, List.length_ofFn]

@[to_additive isAddTWeakMultisetSequenceable_iff_exists_fin_card]
theorem isTWeakMultisetSequenceable_iff_exists_fin_card [MulOneClass G] (t : ℕ) (M : Multiset G) :
    IsTWeakMultisetSequenceable t M ↔ ∃ a : Fin M.card → G, IsTWeakMultisetSequencing t M a :=
  ⟨fun ⟨_, a, ha⟩ ↦ ha.card_eq ▸ ⟨a, ha⟩, fun ⟨a, ha⟩ ↦ ⟨M.card, a, ha⟩⟩

@[to_additive AddEquiv.isAddTWeakMultisetSequencing_comp]
theorem MulEquiv.isTWeakMultisetSequencing_comp [Monoid G] [Monoid H] (e : G ≃* H) (t : ℕ)
    {M : Multiset G} {n : ℕ} {a : Fin n → G} (ha : IsTWeakMultisetSequencing t M a) :
    IsTWeakMultisetSequencing t (M.map e) (e ∘ a) := by
  refine ⟨?_, MulEquiv.hasTWeakPartialProd_comp e t ha.hasTWeakPartialProd⟩
  rw [← ha.multiset_eq, Multiset.map_coe, List.map_ofFn]

@[to_additive AddEquiv.isAddTWeakMultisetSequenceable_map]
theorem MulEquiv.isTWeakMultisetSequenceable_map [Monoid G] [Monoid H] (e : G ≃* H) (t : ℕ)
    (M : Multiset G) :
    IsTWeakMultisetSequenceable t (M.map e) ↔ IsTWeakMultisetSequenceable t M := by
  refine ⟨fun ⟨n, b, hb⟩ ↦ ⟨n, e.symm ∘ b, ?_⟩,
    fun ⟨n, a, ha⟩ ↦
      ⟨n, e ∘ a, MulEquiv.isTWeakMultisetSequencing_comp e t ha⟩⟩
  have hmap : (M.map e).map e.symm = M := by simp
  exact hmap ▸ MulEquiv.isTWeakMultisetSequencing_comp e.symm t hb

/-- A `Finset` `S` is $t$-weakly subset-sequenceable iff `S.val` is $t$-weakly
multiset-sequenceable. -/
@[to_additive isAddTWeakSubsetSequenceable_coe_iff_multiset
  /-- A `Finset` `S` is additively $t$-weakly subset-sequenceable iff `S.val` is
  additively $t$-weakly multiset-sequenceable. -/]
theorem isTWeakSubsetSequenceable_coe_iff_multiset [MulOneClass G] (t : ℕ) (S : Finset G) :
    IsTWeakSubsetSequenceable t (S : Set G) ↔ IsTWeakMultisetSequenceable t S.val := by
  classical
  constructor
  · rintro ⟨n, a, ha⟩
    refine ⟨n, a, ?_, ha.hasTWeakPartialProd⟩
    have hnd : (Multiset.ofList (List.ofFn a)).Nodup := by
      rw [Multiset.coe_nodup, List.nodup_ofFn]
      exact ha.injective
    refine (Multiset.Nodup.ext hnd S.nodup).mpr fun x ↦ ?_
    rw [Multiset.mem_coe, List.mem_ofFn, ← Set.mem_range, ha.range_eq]
    rfl
  · rintro ⟨n, a, ha⟩
    have hnd : (List.ofFn a).Nodup := by
      rw [← Multiset.coe_nodup, ha.multiset_eq]
      exact S.nodup
    refine ⟨n, a, (List.nodup_ofFn.mp hnd), ?_, ha.hasTWeakPartialProd⟩
    ext x
    have hx : x ∈ Multiset.ofList (List.ofFn a) ↔ x ∈ S.val := by rw [ha.multiset_eq]
    simpa [Set.mem_range] using hx

private lemma hasTWeakPartialProd_ofAdd {A : Type*} [AddMonoid A] (t : ℕ) {n : ℕ}
    (a : Fin n → A) :
    HasTWeakPartialProd t (Multiplicative.ofAdd ∘ a) ↔ HasTWeakPartialSum t a := by
  simp only [hasTWeakPartialProd_iff, hasTWeakPartialSum_iff, ← ofAdd_prefixSum]
  constructor
  · intro h i j hij hle hEq
    exact h i j hij hle (congrArg Multiplicative.ofAdd hEq)
  · intro h i j hij hle hEq
    exact h i j hij hle (Multiplicative.ofAdd.injective hEq)

/-- Bridge between multiplicative and additive $t$-weak subset sequenceability. -/
theorem isTWeakSubsetSequenceable_multiplicative_iff {A : Type*} [AddMonoid A] (t : ℕ)
    (S : Set A) :
    IsTWeakSubsetSequenceable t (Multiplicative.ofAdd '' S) ↔ IsAddTWeakSubsetSequenceable t S := by
  constructor
  · rintro ⟨n, b, hbinj, hbrng, hbweak⟩
    refine ⟨n, Multiplicative.toAdd ∘ b, fun i j hij ↦ hbinj (congrArg Multiplicative.ofAdd hij),
      ?_, ?_⟩
    · have hcomp : Multiplicative.ofAdd ∘ (Multiplicative.toAdd ∘ b) = b := rfl
      rw [Set.range_comp]
      exact Multiplicative.ofAdd.injective.image_injective
        (by simpa [← Set.range_comp, hcomp] using hbrng)
    · have hcomp : Multiplicative.ofAdd ∘ (Multiplicative.toAdd ∘ b) = b := rfl
      exact (hasTWeakPartialProd_ofAdd t (Multiplicative.toAdd ∘ b)).mp (hcomp ▸ hbweak)
  · rintro ⟨n, a, hainj, harng, haweak⟩
    exact ⟨n, Multiplicative.ofAdd ∘ a, Multiplicative.ofAdd.injective.comp hainj,
      by rw [Set.range_comp, harng], (hasTWeakPartialProd_ofAdd t a).mpr haweak⟩

/-- Bridge between multiplicative and additive $t$-weak multiset sequenceability. -/
theorem isTWeakMultisetSequenceable_multiplicative_iff {A : Type*} [AddMonoid A] (t : ℕ)
    (M : Multiset A) :
    IsTWeakMultisetSequenceable t (M.map Multiplicative.ofAdd) ↔
      IsAddTWeakMultisetSequenceable t M := by
  constructor
  · rintro ⟨n, b, hbm, hbweak⟩
    refine ⟨n, Multiplicative.toAdd ∘ b, ?_, ?_⟩
    · have hmap := congrArg (Multiset.map Multiplicative.toAdd) hbm
      rw [Multiset.map_coe, List.map_ofFn, Multiset.map_map] at hmap
      simpa [Function.comp_def] using hmap
    · have hcomp : Multiplicative.ofAdd ∘ (Multiplicative.toAdd ∘ b) = b := rfl
      exact (hasTWeakPartialProd_ofAdd t (Multiplicative.toAdd ∘ b)).mp (hcomp ▸ hbweak)
  · rintro ⟨n, a, ham, haweak⟩
    exact ⟨n, Multiplicative.ofAdd ∘ a, by rw [← ham, Multiset.map_coe, List.map_ofFn],
      (hasTWeakPartialProd_ofAdd t a).mpr haweak⟩

end WeakDefs

/-! ### 3. Base Cases and Zero-Exclusion Sharpness -/

section BaseCases

variable {G : Type*} [MulOneClass G]

/-- The empty set `∅ : Set G` is $t$-weakly subset-sequenceable for every `t`. -/
@[to_additive isAddTWeakSubsetSequenceable_empty /-- The empty set `∅ : Set G` is additively
$t$-weakly subset-sequenceable for every `t`. -/]
theorem isTWeakSubsetSequenceable_empty (t : ℕ) : IsTWeakSubsetSequenceable t (∅ : Set G) :=
  ⟨0, Fin.elim0, fun i ↦ Fin.elim0 i, by ext x; simp, fun i j hij _ ↦ by
    have : i = j := Fin.ext (by omega)
    exact absurd this hij.ne⟩

/-- Any singleton `{x}` with `x ≠ 1` is $t$-weakly subset-sequenceable for every `t`. -/
@[to_additive isAddTWeakSubsetSequenceable_singleton /-- Any singleton `{x}` with `x ≠ 0` is
additively $t$-weakly subset-sequenceable for every `t`. -/]
theorem isTWeakSubsetSequenceable_singleton (t : ℕ) {x : G} (hx : x ≠ 1) :
    IsTWeakSubsetSequenceable t ({x} : Set G) := by
  refine ⟨1, fun _ ↦ x, fun i j _ ↦ Subsingleton.elim i j, by ext y; simp, fun i j hij _ hEq ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> dsimp at hij hEq
  · exact absurd hij (by decide)
  · rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl, prefixProd_succ,
      show (0 : Fin 1).castSucc = (0 : Fin 2) from rfl, prefixProd_zero, one_mul] at hEq
    exact hx hEq.symm
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)

/-- Any pair `{x, y} ⊆ G \ {1}` with `x * y ≠ 1` when `2 ≤ t` is $t$-weakly
subset-sequenceable (assuming left cancellation). -/
@[to_additive isAddTWeakSubsetSequenceable_pair /-- Any pair `{x, y} ⊆ G \ {0}` with `x + y ≠ 0`
when `2 ≤ t` is additively $t$-weakly subset-sequenceable (assuming left cancellation). -/]
theorem isTWeakSubsetSequenceable_pair [IsLeftCancelMul G] (t : ℕ) {x y : G}
    (hx : x ≠ 1) (hy : y ≠ 1) (hxy : x ≠ y) (hmul : 2 ≤ t → x * y ≠ 1) :
    IsTWeakSubsetSequenceable t ({x, y} : Set G) := by
  refine ⟨2, ![x, y], fun i j hij ↦ ?_, ?_, fun i j hij hle hEq ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all
  · ext z
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]
  · have h1 : prefixProd ![x, y] (1 : Fin 3) = x := by
      rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl, prefixProd_succ,
        show (0 : Fin 2).castSucc = (0 : Fin 3) from rfl, prefixProd_zero, one_mul]
      rfl
    have h2 : prefixProd ![x, y] (2 : Fin 3) = x * y := by
      rw [show (2 : Fin 3) = (1 : Fin 2).succ from rfl, prefixProd_succ,
        show (1 : Fin 2).castSucc = (1 : Fin 3) from rfl, h1]
      rfl
    fin_cases i <;> fin_cases j <;> dsimp at hij hle hEq
    · exact absurd hij (by decide)
    · rw [h1] at hEq; exact hx hEq.symm
    · rw [h2] at hEq; exact hmul (by simpa using hle) hEq.symm
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · rw [h1, h2] at hEq
      exact hy (mul_left_cancel (by simpa using hEq)).symm
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)

/-- Sharpness of zero exclusion for $t$-weak subset sequenceability when `1 ≤ t`: for `a ≠ 0`,
`{0, a}` is not additively $t$-weakly subset-sequenceable. -/
theorem not_isAddTWeakSubsetSequenceable_pair_zero {A : Type*} [AddGroup A] {t : ℕ} (ht : 1 ≤ t)
    {a : A} (ha : a ≠ 0) : ¬ IsAddTWeakSubsetSequenceable t ({(0 : A), a} : Set A) := by
  rintro ⟨n, f, hfinj, hfrng, hfweak⟩
  have hn : n = 2 := by
    have hcard : n = ({(0 : A), a} : Set A).ncard := by
      rw [← hfrng, Set.ncard_range_of_injective hfinj, Nat.card_fin]
    rw [Set.ncard_pair ha.symm] at hcard
    exact hcard
  subst hn
  have hmem0 : (0 : A) ∈ Set.range f := hfrng ▸ Set.mem_insert 0 {a}
  rcases hmem0 with ⟨i, hi⟩
  fin_cases i <;> dsimp at hi
  · refine hfweak 0 1 (by decide) (by simpa using ht) ?_
    rw [prefixSum_zero, show (1 : Fin 3) = (0 : Fin 2).succ from rfl, prefixSum_succ,
      show (0 : Fin 2).castSucc = (0 : Fin 3) from rfl, prefixSum_zero, zero_add]
    exact hi.symm
  · refine hfweak 1 2 (by decide) (by simpa using ht) ?_
    rw [show (2 : Fin 3) = (1 : Fin 2).succ from rfl, prefixSum_succ,
      show (1 : Fin 2).castSucc = (1 : Fin 3) from rfl]
    change prefixSum f 1 = prefixSum f 1 + f 1
    rw [hi, add_zero]

end BaseCases

end Sequenceable
