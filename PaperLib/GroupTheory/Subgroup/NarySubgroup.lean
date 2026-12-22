module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.GroupTheory.QuotientGroup.Basic

import Mathlib.Algebra.Group.Pointwise.Set.Finite
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# N-ary Subgroups, Strict Arity, Finite Closure, and Post Cosets

This module develops the foundational theory of $N$-ary subgroups of groups and monoids
(Dörnte 1928; Post 1940), together with their additive counterparts via `@[to_additive]`:

- **$N$-ary closure, $N$-ary subgroups, and strict arity**: `Set.IsClosedUnderNaryMul`,
  `Set.IsClosedUnderNaryAdd`, `Set.IsNarySubgroup`, `Set.IsAddNarySubgroup`,
  `Set.IsStrictlyNary`, `Set.IsStrictlyAddNary`, Dörnte's skew-inverse equivalence
  `Set.isNarySubgroup_iff_skew` for $N \ge 3$, arity step closure
  `Set.IsClosedUnderNaryMul.add_mul_sub_one` and `Set.IsNarySubgroup.add_mul_sub_one`, and the
  binary subgroup characterizations `Subgroup.isNarySubgroup` and
  `Set.exists_subgroup_of_one_mem_of_isNarySubgroup`.
- **Iterated $k$-fold products, Post associate subgroups, and Post covers**: `Set.naryPow`,
  `Set.naryNsmul`, `Set.postAssociate`, `Set.addPostAssociate`, `Set.postCover`,
  `Set.addPostCover`, together with the structural decomposition of an $N$-ary subgroup as a
  coset of its Post associate subgroup inside its Post cover.
- **Finite $N$-ary subgroup theorem**: `Set.IsNarySubgroup.of_finite` showing that every finite
  subset closed under $N$-ary multiplication ($N \ge 2$) is automatically an $N$-ary subgroup, and
  `Set.exists_subgroup_postAssociate_of_finite` realizing its Post associate as a subgroup.
- **Post coset theorem**: `Subgroup.isNarySubgroup_leftCoset`,
  `Subgroup.postAssociate_leftCoset`, `Subgroup.isStrictlyNary_leftCoset`,
  `Subgroup.postCover_leftCoset`, and the cyclic quotient specialization
  `Subgroup.isNarySubgroup_leftCoset_of_mulEquiv_zmod` (with additive counterparts).
- **Canonical concrete witnesses and sharpness** (under standard Lean axioms):
  the odd integers in $\mathbb{Z}$ (strictly ternary additive subgroup, not a binary subgroup),
  odd permutations in $\mathrm{Sym}(\mathrm{Fin}\, 3)$ (finite nonabelian strictly ternary
  subgroup), purely imaginary nonzero complex numbers in $\mathbb{C}^\times$ (infinite strictly
  ternary subgroup), and positive odd integers in $\mathbb{Z}$ (ternary-sum-closed yet not a
  ternary additive subgroup, demonstrating sharpness of finiteness).

## Main declarations

- `Set.IsClosedUnderNaryMul`, `Set.IsClosedUnderNaryAdd`, `Set.isClosedUnderNaryMul_def`,
  `Set.isClosedUnderNaryMul_iff`, `Set.isClosedUnderNaryMul_zero_iff`,
  `Set.isClosedUnderNaryMul_one`, `Set.isClosedUnderNaryMul_two_iff`.
- `Set.IsNarySubgroup`, `Set.IsAddNarySubgroup`, `Set.isNarySubgroup_def`,
  `Set.isNarySubgroup_iff_skew`, `Set.IsClosedUnderNaryMul.add_mul_sub_one`,
  `Set.IsClosedUnderNaryMul.pow_one_add_mul_sub_one`, `Set.IsNarySubgroup.add_mul_sub_one`.
- `Set.IsStrictlyNary`, `Set.IsStrictlyAddNary`, `Set.isStrictlyNary_def`,
  `Set.IsStrictlyNary.eq_two_of_one_mem`.
- `Set.naryPow`, `Set.naryNsmul`, `Set.mem_naryPow_iff`, `Set.naryPow_zero`,
  `Set.naryPow_one`, `Set.naryPow_add`, `Set.pow_mem_naryPow`, `Set.postAssociate`,
  `Set.addPostAssociate`, `Set.postCover`, `Set.addPostCover`.
- `Subgroup.isClosedUnderNaryMul`, `Subgroup.isNarySubgroup`,
  `Set.exists_subgroup_of_one_mem_of_isNarySubgroup`, `Set.isNarySubgroup_two_iff`,
  `Set.IsNarySubgroup.exists_subgroup_postAssociate`, `Set.IsNarySubgroup.leftCoset_postAssociate`,
  `Set.IsNarySubgroup.normal_postAssociate_subgroupOf_postCover`,
  `Set.IsNarySubgroup.pow_sub_one_mem_postAssociate`.
- `Set.IsNarySubgroup.of_finite`, `Set.exists_subgroup_postAssociate_of_finite`.
- `Subgroup.isNarySubgroup_leftCoset`, `Subgroup.postAssociate_leftCoset`,
  `Subgroup.isStrictlyNary_leftCoset`, `Subgroup.postCover_leftCoset`,
  `Subgroup.isNarySubgroup_leftCoset_of_mulEquiv_zmod`,
  `AddSubgroup.isAddNarySubgroup_leftAddCoset_of_addEquiv_zmod`.
- `Set.isAddNarySubgroup_odd_int`, `Set.isStrictlyAddNary_odd_int`,
  `Set.not_exists_addSubgroup_odd_int`, `Set.isNarySubgroup_permFinThree_odd`,
  `Set.isStrictlyNary_permFinThree_odd`, `Set.isNarySubgroup_unitsComplex_re_eq_zero`,
  `Set.isStrictlyNary_unitsComplex_re_eq_zero`, `Set.isClosedUnderNaryAdd_pos_odd_int`,
  `Set.not_isAddNarySubgroup_pos_odd_int`.

## References

* Sergiy Koshkin, Jaeho Lee, *Panmagic permutations and N-ary groups*, arXiv:2606.22221 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise

namespace Set

/-! ### 1. N-ary Closure, N-ary Subgroups, Skew Inverses, and Strict Arity -/

section NaryMul

variable {G : Type*} [Monoid G]

/-- A subset `C ⊆ G` of a monoid is closed under `N`-ary multiplication if the product of any
list of `N` elements of `C` belongs to `C`. -/
@[to_additive /-- A subset `C ⊆ G` of an additive monoid is closed under `N`-ary addition if the
sum of any list of `N` elements of `C` belongs to `C`. -/]
def IsClosedUnderNaryMul (C : Set G) (N : ℕ) : Prop :=
  ∀ l : List G, l.length = N → (∀ a ∈ l, a ∈ C) → l.prod ∈ C

variable {C : Set G} {N : ℕ}

/-- Definitional unfolding of `Set.IsClosedUnderNaryMul`. -/
@[to_additive /-- Definitional unfolding of `Set.IsClosedUnderNaryAdd`. -/]
lemma isClosedUnderNaryMul_def (C : Set G) (N : ℕ) :
    C.IsClosedUnderNaryMul N =
      (∀ l : List G, l.length = N → (∀ a ∈ l, a ∈ C) → l.prod ∈ C) := rfl

/-- Characterization of `Set.IsClosedUnderNaryMul`. -/
@[to_additive /-- Characterization of `Set.IsClosedUnderNaryAdd`. -/]
lemma isClosedUnderNaryMul_iff (C : Set G) (N : ℕ) :
    C.IsClosedUnderNaryMul N ↔
      ∀ l : List G, l.length = N → (∀ a ∈ l, a ∈ C) → l.prod ∈ C := Iff.rfl

/-- Closure under `0`-ary multiplication is equivalent to `1 ∈ C`. -/
@[to_additive (attr := simp, grind =) /-- Closure under `0`-ary addition is equivalent to
`0 ∈ C`. -/]
lemma isClosedUnderNaryMul_zero_iff (C : Set G) :
    C.IsClosedUnderNaryMul 0 ↔ (1 : G) ∈ C := by
  constructor
  · intro h
    exact h [] rfl (by simp)
  · intro h l hl _
    have hl' : l = [] := List.length_eq_zero_iff.mp hl
    subst hl'
    simpa using h

/-- Every subset is closed under `1`-ary multiplication. -/
@[to_additive (attr := simp) /-- Every subset is closed under `1`-ary addition. -/]
lemma isClosedUnderNaryMul_one (C : Set G) : C.IsClosedUnderNaryMul 1 := by
  intro l hl hmem
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hl
  simpa using hmem a (by simp)

/-- Closure under `2`-ary multiplication is equivalent to binary multiplicative closure. -/
@[to_additive /-- Closure under `2`-ary addition is equivalent to binary additive closure. -/]
lemma isClosedUnderNaryMul_two_iff (C : Set G) :
    C.IsClosedUnderNaryMul 2 ↔ ∀ a ∈ C, ∀ b ∈ C, a * b ∈ C := by
  constructor
  · intro h a ha b hb
    have hprod := h [a, b] rfl (by simp [ha, hb])
    simpa using hprod
  · intro h l hl hmem
    rw [List.length_eq_two] at hl
    obtain ⟨a, b, rfl⟩ := hl
    simp only [List.prod_cons, List.prod_nil, mul_one]
    exact h a (hmem a (by simp)) b (hmem b (by simp))

/-- A subset `C ⊆ G` is strictly `N`-ary under multiplication if `2 ≤ N`, `C` is closed under
`N`-ary multiplication, and `C` is not closed under `N'`-ary multiplication for any `2 ≤ N' < N`. -/
@[to_additive IsStrictlyAddNary /-- A subset `C ⊆ G` is strictly `N`-ary under addition if
`2 ≤ N`, `C` is closed under `N`-ary addition, and `C` is not closed under `N'`-ary addition for
any `2 ≤ N' < N`. -/]
def IsStrictlyNary (C : Set G) (N : ℕ) : Prop :=
  2 ≤ N ∧ C.IsClosedUnderNaryMul N ∧ ∀ N', 2 ≤ N' → N' < N → ¬ C.IsClosedUnderNaryMul N'

/-- Definitional unfolding of `Set.IsStrictlyNary`. -/
@[to_additive isStrictlyAddNary_def /-- Definitional unfolding of `Set.IsStrictlyAddNary`. -/]
lemma isStrictlyNary_def (C : Set G) (N : ℕ) :
    C.IsStrictlyNary N =
      (2 ≤ N ∧ C.IsClosedUnderNaryMul N ∧ ∀ N', 2 ≤ N' → N' < N → ¬ C.IsClosedUnderNaryMul N') :=
  rfl

/-- Characterization of `Set.IsStrictlyNary` as a conjunction. -/
@[to_additive isStrictlyAddNary_iff /-- Characterization of `Set.IsStrictlyAddNary`. -/]
lemma isStrictlyNary_iff (C : Set G) (N : ℕ) :
    C.IsStrictlyNary N ↔
      2 ≤ N ∧ C.IsClosedUnderNaryMul N ∧ ∀ N', 2 ≤ N' → N' < N → ¬ C.IsClosedUnderNaryMul N' :=
  Iff.rfl

/-- A strictly `N`-ary subset is closed under `N`-ary multiplication. -/
@[to_additive /-- A strictly `N`-ary additive subset is closed under `N`-ary addition. -/]
lemma IsStrictlyNary.isClosedUnderNaryMul (h : C.IsStrictlyNary N) :
    C.IsClosedUnderNaryMul N := h.2.1

/-- The arity of a strictly `N`-ary subset is at least `2`. -/
@[to_additive /-- The arity of a strictly `N`-ary additive subset is at least `2`. -/]
lemma IsStrictlyNary.two_le (h : C.IsStrictlyNary N) : 2 ≤ N := h.1

/-- If `1 ∈ C` and `C` is closed under `N`-ary multiplication with `3 ≤ N`, then `C` is closed
under `(N - 1)`-ary multiplication. -/
@[to_additive sub_one_of_zero_mem /-- If `0 ∈ C` and `C` is closed under `N`-ary addition with
`3 ≤ N`, then `C` is closed under `(N - 1)`-ary addition. -/]
lemma IsClosedUnderNaryMul.sub_one_of_one_mem (hN : 3 ≤ N) (h1 : (1 : G) ∈ C)
    (hC : C.IsClosedUnderNaryMul N) : C.IsClosedUnderNaryMul (N - 1) := by
  intro l hl hmem
  have hlen : (l ++ [1]).length = N := by
    simp [hl]
    omega
  have hmem' : ∀ a ∈ l ++ [(1 : G)], a ∈ C := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hmem a ha
    · simp only [List.mem_singleton] at ha
      subst ha
      exact h1
  have hprod := hC (l ++ [1]) hlen hmem'
  simpa using hprod

/-- If a strictly `N`-ary subset contains `1`, then `N = 2`. -/
@[to_additive /-- If a strictly `N`-ary additive subset contains `0`, then `N = 2`. -/]
lemma IsStrictlyNary.eq_two_of_one_mem (h : C.IsStrictlyNary N) (h1 : (1 : G) ∈ C) : N = 2 := by
  by_contra hne
  have h3 : 3 ≤ N := by
    have := h.1
    omega
  have hsub := h.2.1.sub_one_of_one_mem h3 h1
  exact h.2.2 (N - 1) (by omega) (by omega) hsub

/-- Arity step closure: if `2 ≤ N` and `C` is closed under `N`-ary multiplication, then `C` is
closed under `(N + k * (N - 1))`-ary multiplication for every `k : ℕ`. -/
@[to_additive add_mul_sub_one /-- Arity step closure: if `2 ≤ N` and `C` is closed under `N`-ary
addition, then `C` is closed under `(N + k * (N - 1))`-ary addition for every `k : ℕ`. -/]
theorem IsClosedUnderNaryMul.add_mul_sub_one (hN : 2 ≤ N)
    (hC : C.IsClosedUnderNaryMul N) (k : ℕ) : C.IsClosedUnderNaryMul (N + k * (N - 1)) := by
  induction k with
  | zero => simpa using hC
  | succ k ih =>
    intro l hl hmem
    have hN_le : N ≤ l.length := by
      rw [hl]
      omega
    have htake : (l.take N).length = N := List.length_take_of_le hN_le
    have htake_mem : ∀ a ∈ l.take N, a ∈ C :=
      fun a ha ↦ hmem a (List.mem_of_mem_take ha)
    have hhead : (l.take N).prod ∈ C := hC (l.take N) htake htake_mem
    have hlen_drop : ((l.take N).prod :: l.drop N).length = N + k * (N - 1) := by
      rw [List.length_cons, List.length_drop, hl, Nat.add_mul, Nat.one_mul]
      omega
    have hmem_drop : ∀ a ∈ (l.take N).prod :: l.drop N, a ∈ C := by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hhead
      · exact hmem a (List.mem_of_mem_drop ha)
    have hprod := ih ((l.take N).prod :: l.drop N) hlen_drop hmem_drop
    have hsplit : l.prod = ((l.take N).prod :: l.drop N).prod := by
      conv_lhs => rw [← List.take_append_drop N l, List.prod_append]
      simp [List.prod_cons]
    rwa [hsplit]

/-- If `2 ≤ N` and `C` is closed under `N`-ary multiplication, then `a ^ (1 + k * (N - 1)) ∈ C`
for all `a ∈ C` and `k : ℕ`. -/
@[to_additive nsmul_one_add_mul_sub_one /-- If `2 ≤ N` and `C` is closed under `N`-ary addition,
then `(1 + k * (N - 1)) • a ∈ C` for all `a ∈ C` and `k : ℕ`. -/]
lemma IsClosedUnderNaryMul.pow_one_add_mul_sub_one (hN : 2 ≤ N)
    (hC : C.IsClosedUnderNaryMul N) {a : G} (ha : a ∈ C) (k : ℕ) :
    a ^ (1 + k * (N - 1)) ∈ C := by
  cases k with
  | zero => simpa using ha
  | succ k =>
    have hlen : 1 + (k + 1) * (N - 1) = N + k * (N - 1) := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    rw [hlen]
    have hprod := hC.add_mul_sub_one hN k (List.replicate (N + k * (N - 1)) a)
      (List.length_replicate) (fun x hx ↦ (List.eq_of_mem_replicate hx) ▸ ha)
    simpa using hprod

end NaryMul

section NarySubgroup

variable {G : Type*} [Group G]

/-- A subset `C ⊆ G` of a group is an `N`-ary subgroup if `C` is closed under `N`-ary
multiplication and contains `a ^ (3 - 2 * N)` for every `a ∈ C`. For `N ≥ 3`, this is equivalent
to closure under `N`-ary multiplication together with Dörnte's skew inverse `a ^ (2 - N)`. -/
@[to_additive IsAddNarySubgroup /-- A subset `C ⊆ G` of an additive group is an `N`-ary additive
subgroup if `C` is closed under `N`-ary addition and contains `(3 - 2 * N) • a` for every
`a ∈ C`. -/]
def IsNarySubgroup (C : Set G) (N : ℕ) : Prop :=
  C.IsClosedUnderNaryMul N ∧ ∀ a ∈ C, a ^ (3 - 2 * (N : ℤ)) ∈ C

variable {C : Set G} {N : ℕ}

/-- Definitional unfolding of `Set.IsNarySubgroup`. -/
@[to_additive isAddNarySubgroup_def /-- Definitional unfolding of `Set.IsAddNarySubgroup`. -/]
lemma isNarySubgroup_def (C : Set G) (N : ℕ) :
    C.IsNarySubgroup N =
      (C.IsClosedUnderNaryMul N ∧ ∀ a ∈ C, a ^ (3 - 2 * (N : ℤ)) ∈ C) := rfl

/-- Characterization of `Set.IsNarySubgroup`. -/
@[to_additive isAddNarySubgroup_iff /-- Characterization of `Set.IsAddNarySubgroup`. -/]
lemma isNarySubgroup_iff (C : Set G) (N : ℕ) :
    C.IsNarySubgroup N ↔
      C.IsClosedUnderNaryMul N ∧ ∀ a ∈ C, a ^ (3 - 2 * (N : ℤ)) ∈ C := Iff.rfl

/-- An `N`-ary subgroup is closed under `N`-ary multiplication. -/
@[to_additive /-- An `N`-ary additive subgroup is closed under `N`-ary addition. -/]
lemma IsNarySubgroup.isClosedUnderNaryMul (h : C.IsNarySubgroup N) :
    C.IsClosedUnderNaryMul N := h.1

/-- For `3 ≤ N`, `C` is an `N`-ary subgroup if and only if `C` is closed under `N`-ary
multiplication and closed under Dörnte's skew inverse `a ↦ a ^ (2 - N)`. -/
@[to_additive isAddNarySubgroup_iff_skew /-- For `3 ≤ N`, `C` is an `N`-ary additive subgroup if
and only if `C` is closed under `N`-ary addition and closed under the skew additive inverse
`a ↦ (2 - N) • a`. -/]
theorem isNarySubgroup_iff_skew (hN : 3 ≤ N) :
    C.IsNarySubgroup N ↔ C.IsClosedUnderNaryMul N ∧ ∀ a ∈ C, a ^ (2 - (N : ℤ)) ∈ C := by
  constructor
  · rintro ⟨hmul, hpow⟩
    refine ⟨hmul, fun a ha ↦ ?_⟩
    let l : List G := List.replicate (N - 1) a ++ [a ^ (3 - 2 * (N : ℤ))]
    have hlen : l.length = N := by
      simp only [l, List.length_append, List.length_replicate, List.length_singleton]
      omega
    have hmem : ∀ x ∈ l, x ∈ C := by
      intro x hx
      simp only [l, List.mem_append, List.mem_replicate, ne_eq, List.mem_singleton] at hx
      rcases hx with ⟨_, rfl⟩ | rfl
      · exact ha
      · exact hpow a ha
    have hprod := hmul l hlen hmem
    have hcalc : l.prod = a ^ (2 - (N : ℤ)) := by
      simp only [l, List.prod_append, List.prod_replicate, List.prod_cons, List.prod_nil, mul_one,
        ← zpow_natCast, ← zpow_add]
      congr 1
      have hN1 : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := Int.ofNat_sub (by omega)
      omega
    rwa [← hcalc]
  · rintro ⟨hmul, hskew⟩
    refine ⟨hmul, fun a ha ↦ ?_⟩
    let l : List G := List.replicate 3 (a ^ (2 - (N : ℤ))) ++ List.replicate (N - 3) a
    have hlen : l.length = N := by
      simp only [l, List.length_append, List.length_replicate]
      omega
    have hmem : ∀ x ∈ l, x ∈ C := by
      intro x hx
      simp only [l, List.mem_append, List.mem_replicate, ne_eq] at hx
      rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact hskew a ha
      · exact ha
    have hprod := hmul l hlen hmem
    have hcalc : l.prod = a ^ (3 - 2 * (N : ℤ)) := by
      simp only [l, List.prod_append, List.prod_replicate, ← zpow_natCast, ← zpow_mul, ← zpow_add]
      congr 1
      have hN3 : ((N - 3 : ℕ) : ℤ) = (N : ℤ) - 3 := Int.ofNat_sub hN
      rw [hN3]
      ring
    rwa [← hcalc]

/-- If `2 ≤ N` and `C` is an `N`-ary subgroup, then `C` is also an `(N + k * (N - 1))`-ary
subgroup for every `k : ℕ`. -/
@[to_additive add_mul_sub_one /-- If `2 ≤ N` and `C` is an `N`-ary additive subgroup, then `C` is
also an `(N + k * (N - 1))`-ary additive subgroup for every `k : ℕ`. -/]
theorem IsNarySubgroup.add_mul_sub_one (hN : 2 ≤ N) (hC : C.IsNarySubgroup N) (k : ℕ) :
    C.IsNarySubgroup (N + k * (N - 1)) := by
  refine ⟨hC.1.add_mul_sub_one hN k, fun a ha ↦ ?_⟩
  rcases eq_or_lt_of_le hN with rfl | h3
  · have h2 : C.IsClosedUnderNaryMul 2 := hC.1
    have hinv : a⁻¹ ∈ C := by
      simpa using hC.2 a ha
    have hexp : (3 - 2 * ((2 + k * (2 - 1) : ℕ) : ℤ)) = -((2 * k + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [hexp, zpow_neg, zpow_natCast, ← inv_pow]
    clear hexp
    have hpow_mem : ∀ m : ℕ, 1 ≤ m → a⁻¹ ^ m ∈ C := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero => simpa using hinv
        | succ m =>
          rw [pow_succ]
          exact (isClosedUnderNaryMul_two_iff C).mp h2 _ (ih (by omega)) _ hinv
    exact hpow_mem (2 * k + 1) (by omega)
  · have hskew : a ^ (2 - (N : ℤ)) ∈ C := (isNarySubgroup_iff_skew h3).mp hC |>.2 a ha
    let s : ℕ := 2 * k + 2
    let m : ℕ := s + 2 * (k + 1)
    let r : ℕ := 1 + s * (N - 1) - m
    let l : List G := List.replicate m (a ^ (2 - (N : ℤ))) ++ List.replicate r a
    have hm_le : m ≤ 1 + s * (N - 1) := by
      have hN2 : 1 ≤ N - 2 := by omega
      have hmul : s * 1 ≤ s * (N - 2) := Nat.mul_le_mul_left s hN2
      have : s * (N - 1) = s * (N - 2) + s := by
        rw [← Nat.mul_add_one]
        congr 1
        omega
      omega
    have hlen : l.length = N + (s - 1) * (N - 1) := by
      simp only [l, List.length_append, List.length_replicate]
      have : (s - 1) * (N - 1) + (N - 1) = s * (N - 1) := by
        rw [← Nat.add_one_mul]
        congr 1
      omega
    have hmem : ∀ x ∈ l, x ∈ C := by
      intro x hx
      simp only [l, List.mem_append, List.mem_replicate, ne_eq] at hx
      rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact hskew
      · exact ha
    have hprod := hC.1.add_mul_sub_one hN (s - 1) l hlen hmem
    have hcalc : l.prod = a ^ (3 - 2 * ((N + k * (N - 1) : ℕ) : ℤ)) := by
      simp only [l, List.prod_append, List.prod_replicate, ← zpow_natCast, ← zpow_mul, ← zpow_add]
      congr 1
      have hN1 : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := Int.ofNat_sub (by omega)
      have hr : (r : ℤ) = 1 + (s : ℤ) * ((N : ℤ) - 1) - (m : ℤ) := by
        dsimp [r]
        rw [Int.ofNat_sub hm_le]
        push_cast
        rw [hN1]
      push_cast
      rw [hr, hN1]
      simp only [s, m]
      push_cast
      ring
    rwa [← hcalc]

end NarySubgroup

end Set

/-! ### 2. Binary Subgroup Characterizations -/

section BinarySubgroup

/-- Every subgroup `H : Subgroup G` is closed under `N`-ary multiplication for every `N : ℕ`. -/
@[to_additive /-- Every additive subgroup `H : AddSubgroup G` is closed under `N`-ary addition for
every `N : ℕ`. -/]
theorem Subgroup.isClosedUnderNaryMul {G : Type*} [Group G] (H : Subgroup G) (N : ℕ) :
    (H : Set G).IsClosedUnderNaryMul N := by
  intro l _ hmem
  exact H.list_prod_mem hmem

/-- Every subgroup `H : Subgroup G` is an `N`-ary subgroup for every `N : ℕ`. -/
@[to_additive isAddNarySubgroup /-- Every additive subgroup `H : AddSubgroup G` is an `N`-ary
additive subgroup for every `N : ℕ`. -/]
theorem Subgroup.isNarySubgroup {G : Type*} [Group G] (H : Subgroup G) (N : ℕ) :
    (H : Set G).IsNarySubgroup N := by
  refine ⟨H.isClosedUnderNaryMul N, fun a ha ↦ ?_⟩
  exact H.zpow_mem ha _

namespace Set

variable {G : Type*} [Group G] {C : Set G} {N : ℕ}

/-- If `2 ≤ N`, `1 ∈ C`, and `C` is closed under `N`-ary multiplication, then `C` is closed under
binary multiplication. -/
@[to_additive /-- If `2 ≤ N`, `0 ∈ C`, and `C` is closed under `N`-ary addition, then `C` is
closed under binary addition. -/]
lemma IsClosedUnderNaryMul.two_of_one_mem (hN : 2 ≤ N) (h1 : (1 : G) ∈ C)
    (hC : C.IsClosedUnderNaryMul N) : C.IsClosedUnderNaryMul 2 := by
  rw [isClosedUnderNaryMul_two_iff]
  intro a ha b hb
  let l : List G := [a, b] ++ List.replicate (N - 2) 1
  have hlen : l.length = N := by
    simp only [l, List.length_append, List.length_cons, List.length_nil, List.length_replicate]
    omega
  have hmem : ∀ x ∈ l, x ∈ C := by
    intro x hx
    simp only [l, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_replicate, ne_eq] at hx
    rcases hx with (rfl | rfl) | ⟨_, rfl⟩
    · exact ha
    · exact hb
    · exact h1
  have hprod := hC l hlen hmem
  simpa [l] using hprod

/-- If `2 ≤ N`, `1 ∈ C`, and `C` is an `N`-ary subgroup, then `C` is the carrier of a binary
subgroup of `G`. -/
@[to_additive exists_addSubgroup_of_zero_mem_of_isAddNarySubgroup /-- If `2 ≤ N`, `0 ∈ C`, and `C`
is an `N`-ary additive subgroup, then `C` is the carrier of a binary additive subgroup of `G`. -/]
theorem exists_subgroup_of_one_mem_of_isNarySubgroup (hN : 2 ≤ N) (h1 : (1 : G) ∈ C)
    (hC : C.IsNarySubgroup N) : ∃ H : Subgroup G, (H : Set G) = C := by
  have h2 : C.IsClosedUnderNaryMul 2 := hC.1.two_of_one_mem hN h1
  have hmul : ∀ a ∈ C, ∀ b ∈ C, a * b ∈ C := (isClosedUnderNaryMul_two_iff C).mp h2
  have hpow : ∀ a ∈ C, ∀ k : ℕ, a ^ k ∈ C := by
    intro a ha k
    induction k with
    | zero => simpa using h1
    | succ k ih =>
      rw [pow_succ]
      exact hmul _ ih a ha
  have hinv : ∀ a ∈ C, a⁻¹ ∈ C := by
    intro a ha
    have hs1 : a ^ (3 - 2 * (N : ℤ)) ∈ C := hC.2 a ha
    have hs2 : a ^ (2 * N - 4) ∈ C := hpow a ha (2 * N - 4)
    have hprod : a ^ (3 - 2 * (N : ℤ)) * a ^ (2 * N - 4) ∈ C := hmul _ hs1 _ hs2
    have heq : a ^ (3 - 2 * (N : ℤ)) * a ^ (2 * N - 4) = a⁻¹ := by
      rw [← zpow_natCast, ← zpow_add]
      have h2N4 : ((2 * N - 4 : ℕ) : ℤ) = 2 * (N : ℤ) - 4 := by
        have : 4 ≤ 2 * N := by omega
        omega
      rw [h2N4]
      have hexp : 3 - 2 * (N : ℤ) + (2 * (N : ℤ) - 4) = -1 := by ring
      rw [hexp, zpow_neg_one]
    rwa [← heq]
  exact ⟨⟨⟨⟨C, fun {a b} ha hb ↦ hmul a ha b hb⟩, h1⟩, fun {a} ha ↦ hinv a ha⟩, rfl⟩

/-- A subset containing `1` is a `2`-ary subgroup if and only if it is the carrier of a subgroup. -/
@[to_additive isAddNarySubgroup_two_iff_of_zero_mem /-- A subset containing `0` is a `2`-ary
additive subgroup if and only if it is the carrier of an additive subgroup. -/]
theorem isNarySubgroup_two_iff_of_one_mem (h1 : (1 : G) ∈ C) :
    C.IsNarySubgroup 2 ↔ ∃ H : Subgroup G, (H : Set G) = C := by
  constructor
  · exact exists_subgroup_of_one_mem_of_isNarySubgroup le_rfl h1
  · rintro ⟨H, rfl⟩
    exact H.isNarySubgroup 2

/-- A nonempty subset is a `2`-ary subgroup if and only if it is the carrier of a subgroup. -/
@[to_additive isAddNarySubgroup_two_iff /-- A nonempty subset is a `2`-ary additive subgroup if and
only if it is the carrier of an additive subgroup. -/]
theorem isNarySubgroup_two_iff (hne : C.Nonempty) :
    C.IsNarySubgroup 2 ↔ ∃ H : Subgroup G, (H : Set G) = C := by
  constructor
  · intro hC
    obtain ⟨a, ha⟩ := hne
    have hinv : a⁻¹ ∈ C := by
      simpa using hC.2 a ha
    have h1 : (1 : G) ∈ C := by
      have hmul := (isClosedUnderNaryMul_two_iff C).mp hC.1 a ha a⁻¹ hinv
      simpa using hmul
    exact exists_subgroup_of_one_mem_of_isNarySubgroup le_rfl h1 hC
  · rintro ⟨H, rfl⟩
    exact H.isNarySubgroup 2

end Set

end BinarySubgroup

/-! ### 3. Iterated k-Fold Products, Post Associates, and Post Covers -/

namespace Set

section NaryPow

variable {G : Type*} [Monoid G]

/-- The set of products of `k` elements of `C ⊆ G`. -/
@[to_additive naryNsmul /-- The set of sums of `k` elements of `C ⊆ G`. -/]
def naryPow (C : Set G) (k : ℕ) : Set G :=
  {x | ∃ l : List G, l.length = k ∧ (∀ a ∈ l, a ∈ C) ∧ l.prod = x}

variable {C : Set G} {a x : G} {k m n : ℕ}

/-- Definitional unfolding of `Set.naryPow`. -/
@[to_additive naryNsmul_def /-- Definitional unfolding of `Set.naryNsmul`. -/]
lemma naryPow_def (C : Set G) (k : ℕ) :
    C.naryPow k = {x | ∃ l : List G, l.length = k ∧ (∀ a ∈ l, a ∈ C) ∧ l.prod = x} := rfl

/-- Membership characterization for `Set.naryPow`. -/
@[to_additive (attr := simp, grind =) mem_naryNsmul_iff /-- Membership characterization for
`Set.naryNsmul`. -/]
lemma mem_naryPow_iff :
    x ∈ C.naryPow k ↔ ∃ l : List G, l.length = k ∧ (∀ a ∈ l, a ∈ C) ∧ l.prod = x := Iff.rfl

/-- The `0`-fold product set of any subset is `{1}`. -/
@[to_additive (attr := simp, grind =) naryNsmul_zero /-- The `0`-fold sum set of any subset is
`{0}`. -/]
lemma naryPow_zero (C : Set G) : C.naryPow 0 = {1} := by
  ext x
  simp only [mem_naryPow_iff, List.length_eq_zero_iff, mem_singleton_iff]
  constructor
  · rintro ⟨l, rfl, _, rfl⟩
    rfl
  · rintro rfl
    exact ⟨[], rfl, by simp, rfl⟩

/-- The `1`-fold product set of `C` is `C` itself. -/
@[to_additive (attr := simp, grind =) naryNsmul_one /-- The `1`-fold sum set of `C` is `C`
itself. -/]
lemma naryPow_one (C : Set G) : C.naryPow 1 = C := by
  ext x
  simp only [mem_naryPow_iff, List.length_eq_one_iff]
  constructor
  · rintro ⟨l, ⟨a, rfl⟩, hmem, rfl⟩
    simpa using hmem a (by simp)
  · intro hx
    exact ⟨[x], ⟨x, rfl⟩, by simpa using hx, by simp⟩

/-- Additivity of iterated product sets: `C.naryPow (m + n) = C.naryPow m * C.naryPow n`. -/
@[to_additive naryNsmul_add /-- Additivity of iterated sum sets:
`C.naryNsmul (m + n) = C.naryNsmul m + C.naryNsmul n`. -/]
lemma naryPow_add (C : Set G) (m n : ℕ) :
    C.naryPow (m + n) = C.naryPow m * C.naryPow n := by
  ext x
  simp only [mem_naryPow_iff, mem_mul]
  constructor
  · rintro ⟨l, hl, hmem, rfl⟩
    refine ⟨(l.take m).prod, ⟨l.take m, List.length_take_of_le (by omega),
      fun a ha ↦ hmem a (List.mem_of_mem_take ha), rfl⟩,
      (l.drop m).prod, ⟨l.drop m, by simp [hl],
      fun a ha ↦ hmem a (List.mem_of_mem_drop ha), rfl⟩, ?_⟩
    conv_rhs => rw [← List.take_append_drop m l, List.prod_append]
  · rintro ⟨y, ⟨l₁, hl₁, hm₁, rfl⟩, z, ⟨l₂, hl₂, hm₂, rfl⟩, rfl⟩
    refine ⟨l₁ ++ l₂, by simp [hl₁, hl₂], ?_, List.prod_append⟩
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hm₁ a ha
    · exact hm₂ a ha

/-- If `a ∈ C`, then `a ^ k ∈ C.naryPow k`. -/
@[to_additive nsmul_mem_naryNsmul /-- If `a ∈ C`, then `k • a ∈ C.naryNsmul k`. -/]
lemma pow_mem_naryPow (ha : a ∈ C) (k : ℕ) : a ^ k ∈ C.naryPow k :=
  ⟨List.replicate k a, List.length_replicate,
    fun _ hx ↦ (List.eq_of_mem_replicate hx) ▸ ha, List.prod_replicate k a⟩

/-- Product of two elements in `naryPow` lies in the sum-arity `naryPow`. -/
@[to_additive add_mem_naryNsmul /-- Sum of two elements in `naryNsmul` lies in the sum-arity
`naryNsmul`. -/]
lemma mul_mem_naryPow {y : G} (hx : x ∈ C.naryPow m) (hy : y ∈ C.naryPow n) :
    x * y ∈ C.naryPow (m + n) := by
  rw [naryPow_add]
  exact mul_mem_mul hx hy

/-- If `C` is finite, then `C.naryPow k` is finite for every `k : ℕ`. -/
@[to_additive naryNsmul_finite /-- If `C` is finite, then `C.naryNsmul k` is finite for every
`k : ℕ`. -/]
lemma Finite.naryPow (hC : C.Finite) (k : ℕ) : (C.naryPow k).Finite := by
  induction k with
  | zero => simp [naryPow_zero]
  | succ k ih =>
    rw [naryPow_add, naryPow_one]
    exact ih.mul hC

/-- Reduction of arity modulo `N - 1` when `C` is closed under `N`-ary multiplication. -/
@[to_additive naryNsmul_add_mul_sub_one_subset /-- Reduction of sum arity modulo `N - 1` when
`C` is closed under `N`-ary addition. -/]
lemma IsClosedUnderNaryMul.naryPow_add_mul_sub_one_subset {N : ℕ} (hN : 2 ≤ N)
    (hC : C.IsClosedUnderNaryMul N) {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    C.naryPow (k + r * (N - 1)) ⊆ C.naryPow k := by
  induction r with
  | zero => simp
  | succ r ih =>
    intro x hx
    apply ih
    rw [mem_naryPow_iff] at hx ⊢
    obtain ⟨l, hl, hmem, rfl⟩ := hx
    have hN_le : N ≤ l.length := by
      rw [hl, Nat.add_mul, Nat.one_mul]
      omega
    have hhead : (l.take N).prod ∈ C :=
      hC (l.take N) (List.length_take_of_le hN_le) (fun a ha ↦ hmem a (List.mem_of_mem_take ha))
    refine ⟨(l.take N).prod :: l.drop N, ?_, ?_, ?_⟩
    · rw [List.length_cons, List.length_drop, hl, Nat.add_mul, Nat.one_mul]
      omega
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hhead
      · exact hmem a (List.mem_of_mem_drop ha)
    · conv_rhs => rw [← List.take_append_drop N l, List.prod_append]
      simp [List.prod_cons]

/-- The Post associate of `C ⊆ G` at arity `N`: the set `C.naryPow (N - 1)` of `(N - 1)`-fold
products of elements of `C`. When `C` is a nonempty `N`-ary subgroup (`N ≥ 2`), this is a normal
subgroup of the Post cover `C.postCover`. -/
@[to_additive addPostAssociate /-- The additive Post associate of `C ⊆ G` at arity `N`: the set
`C.naryNsmul (N - 1)` of `(N - 1)`-fold sums of elements of `C`. -/]
def postAssociate (C : Set G) (N : ℕ) : Set G :=
  C.naryPow (N - 1)

/-- Definitional unfolding of `Set.postAssociate`. -/
@[to_additive addPostAssociate_def /-- Definitional unfolding of `Set.addPostAssociate`. -/]
lemma postAssociate_def (C : Set G) (N : ℕ) :
    C.postAssociate N = C.naryPow (N - 1) := rfl

/-- Membership characterization for `Set.postAssociate`. -/
@[to_additive mem_addPostAssociate_iff /-- Membership characterization for
`Set.addPostAssociate`. -/]
lemma mem_postAssociate_iff (C : Set G) (N : ℕ) :
    x ∈ C.postAssociate N ↔ x ∈ C.naryPow (N - 1) := Iff.rfl

end NaryPow

section PostCoverAndAssociate

variable {G : Type*} [Group G]

/-- The Post cover (universal binary covering group) of `C ⊆ G`: the subgroup generated by `C`. -/
@[to_additive addPostCover /-- The additive Post cover of `C ⊆ G`: the additive subgroup generated
by `C`. -/]
def postCover (C : Set G) : Subgroup G :=
  Subgroup.closure C

variable {C : Set G} {N : ℕ}

/-- Definitional unfolding of `Set.postCover`. -/
@[to_additive addPostCover_def /-- Definitional unfolding of `Set.addPostCover`. -/]
lemma postCover_def (C : Set G) : C.postCover = Subgroup.closure C := rfl

/-- Every element of `C` lies in `C.postCover`. -/
@[to_additive subset_addPostCover /-- Every element of `C` lies in `C.addPostCover`. -/]
lemma subset_postCover (C : Set G) : C ⊆ (C.postCover : Set G) :=
  Subgroup.subset_closure

/-- Universal property of `C.postCover`: `C.postCover ≤ H` iff `C ⊆ H`. -/
@[to_additive addPostCover_le_iff /-- Universal property of `C.addPostCover`:
`C.addPostCover ≤ H` iff `C ⊆ H`. -/]
lemma postCover_le_iff {H : Subgroup G} : C.postCover ≤ H ↔ C ⊆ (H : Set G) :=
  Subgroup.closure_le H

/-- For any `N`-ary subgroup `C` (`3 ≤ N`) and any `a ∈ C`, the inverse `a⁻¹` belongs to
`C.naryPow (N - 2)`. -/
@[to_additive neg_mem_naryNsmul_sub_two /-- For any `N`-ary additive subgroup `C` (`3 ≤ N`) and
any `a ∈ C`, `-a` belongs to `C.naryNsmul (N - 2)`. -/]
lemma IsNarySubgroup.inv_mem_naryPow_sub_two (hN : 3 ≤ N) (hC : C.IsNarySubgroup N)
    {a : G} (ha : a ∈ C) : a⁻¹ ∈ C.naryPow (N - 2) := by
  have hskew : a ^ (2 - (N : ℤ)) ∈ C := (isNarySubgroup_iff_skew hN).mp hC |>.2 a ha
  have hexp : a ^ (2 - (N : ℤ)) * a ^ (N - 3) = a⁻¹ := by
    rw [← zpow_natCast, ← zpow_add]
    have hN3 : ((N - 3 : ℕ) : ℤ) = (N : ℤ) - 3 := Int.ofNat_sub hN
    rw [hN3]
    have : 2 - (N : ℤ) + ((N : ℤ) - 3) = -1 := by ring
    rw [this, zpow_neg_one]
  rw [← hexp]
  have hmem := mul_mem_naryPow (C := C) (m := 1) (n := N - 3)
    (by simpa [naryPow_one] using hskew) (pow_mem_naryPow ha (N - 3))
  have hlen : 1 + (N - 3) = N - 2 := by omega
  rwa [hlen] at hmem

/-- For any nonempty `N`-ary subgroup `C` (`2 ≤ N`), the Post associate `C.postAssociate N` is
the carrier of a subgroup of `G`. -/
@[to_additive exists_addSubgroup_addPostAssociate /-- For any nonempty `N`-ary additive subgroup
`C` (`2 ≤ N`), the additive Post associate `C.addPostAssociate N` is the carrier of an additive
subgroup of `G`. -/]
theorem IsNarySubgroup.exists_subgroup_postAssociate (hN : 2 ≤ N) (hne : C.Nonempty)
    (hC : C.IsNarySubgroup N) : ∃ H : Subgroup G, (H : Set G) = C.postAssociate N := by
  have hmul : ∀ x ∈ C.postAssociate N, ∀ y ∈ C.postAssociate N, x * y ∈ C.postAssociate N := by
    intro x hx y hy
    rw [mem_postAssociate_iff] at hx hy ⊢
    have hxy := mul_mem_naryPow hx hy
    have hlen : (N - 1) + (N - 1) = (N - 1) + 1 * (N - 1) := by ring
    rw [hlen] at hxy
    exact hC.1.naryPow_add_mul_sub_one_subset hN (by omega) 1 hxy
  have hone : (1 : G) ∈ C.postAssociate N := by
    obtain ⟨a, ha⟩ := hne
    rw [mem_postAssociate_iff]
    rcases eq_or_lt_of_le hN with rfl | h3
    · have hinv : a⁻¹ ∈ C := by simpa using hC.2 a ha
      have hprod := (isClosedUnderNaryMul_two_iff C).mp hC.1 a ha a⁻¹ hinv
      simpa [naryPow_one] using hprod
    · have ha1 : a ∈ C.naryPow 1 := by rwa [naryPow_one]
      have hinv : a⁻¹ ∈ C.naryPow (N - 2) := hC.inv_mem_naryPow_sub_two h3 ha
      have h1 := mul_mem_naryPow ha1 hinv
      have hlen : 1 + (N - 2) = N - 1 := by omega
      rw [hlen, mul_inv_cancel] at h1
      exact h1
  have hinv : ∀ x ∈ C.postAssociate N, x⁻¹ ∈ C.postAssociate N := by
    intro x hx
    rw [mem_postAssociate_iff] at hx ⊢
    rcases eq_or_lt_of_le hN with rfl | h3
    · rw [show 2 - 1 = 1 by rfl, naryPow_one] at hx ⊢
      simpa using hC.2 x hx
    · obtain ⟨l, hl, hmem, rfl⟩ := hx
      have hinv_list : ∀ l' : List G, (∀ a ∈ l', a ∈ C) →
          l'.prod⁻¹ ∈ C.naryPow (l'.length * (N - 2)) := by
        intro l' hm'
        induction l' with
        | nil => simp [naryPow_zero]
        | cons b bs ih =>
          simp only [List.prod_cons, mul_inv_rev, List.length_cons]
          have hmem_bs : ∀ u ∈ bs, u ∈ C := fun u hu ↦ hm' u (List.mem_cons_of_mem b hu)
          have hb_inv := hC.inv_mem_naryPow_sub_two h3 (hm' b List.mem_cons_self)
          have hprod := mul_mem_naryPow (ih hmem_bs) hb_inv
          have hlen : bs.length * (N - 2) + (N - 2) = (bs.length + 1) * (N - 2) := by ring
          rwa [hlen] at hprod
      have hprod_inv := hinv_list l hmem
      rw [hl] at hprod_inv
      have hlen : (N - 1) * (N - 2) = (N - 1) + (N - 3) * (N - 1) := by
        cases N with
        | zero => omega
        | succ m =>
          cases m with
          | zero => omega
          | succ m =>
            cases m with
            | zero => omega
            | succ k => simp; ring
      rw [hlen] at hprod_inv
      exact hC.1.naryPow_add_mul_sub_one_subset hN (by omega) (N - 3) hprod_inv
  exact ⟨⟨⟨⟨C.postAssociate N, fun {x y} hx hy ↦ hmul x hx y hy⟩, hone⟩,
    fun {x} hx ↦ hinv x hx⟩, rfl⟩

/-- Any `N`-ary subgroup `C` (`2 ≤ N`) equals the left coset `b * H` of its Post associate `H`
for every `b ∈ C`. -/
@[to_additive leftAddCoset_addPostAssociate /-- Any `N`-ary additive subgroup `C` (`2 ≤ N`) equals
the left additive coset `b + H` of its additive Post associate `H` for every `b ∈ C`. -/]
theorem IsNarySubgroup.leftCoset_postAssociate (hN : 2 ≤ N) (hC : C.IsNarySubgroup N)
    {b : G} (hb : b ∈ C) : (fun h : G ↦ b * h) '' C.postAssociate N = C := by
  ext x
  simp only [mem_image, mem_postAssociate_iff]
  constructor
  · rintro ⟨h, hh, rfl⟩
    rw [mem_naryPow_iff] at hh
    obtain ⟨l, hl, hmem, rfl⟩ := hh
    have hlen : (b :: l).length = N := by
      simp [hl]
      omega
    have hmem' : ∀ a ∈ b :: l, a ∈ C := by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hb
      · exact hmem a ha
    simpa [List.prod_cons] using hC.1 (b :: l) hlen hmem'
  · intro hx
    refine ⟨b⁻¹ * x, ?_, mul_inv_cancel_left b x⟩
    rcases eq_or_lt_of_le hN with rfl | h3
    · have hbinv : b⁻¹ ∈ C := by simpa using hC.2 b hb
      have hprod := (isClosedUnderNaryMul_two_iff C).mp hC.1 b⁻¹ hbinv x hx
      simpa [naryPow_one] using hprod
    · have hbinv : b⁻¹ ∈ C.naryPow (N - 2) := hC.inv_mem_naryPow_sub_two h3 hb
      have hx' : x ∈ C.naryPow 1 := by simpa [naryPow_one] using hx
      have hprod := mul_mem_naryPow hbinv hx'
      have hlen : (N - 2) + 1 = N - 1 := by omega
      rwa [hlen] at hprod

/-- The Post associate `H` of an `N`-ary subgroup `C` (`2 ≤ N`) is normal in the Post cover
`C.postCover`. -/
@[to_additive normal_addPostAssociate_addSubgroupOf_addPostCover /-- The additive Post associate
`H` of an `N`-ary additive subgroup `C` (`2 ≤ N`) is normal in the additive Post cover
`C.addPostCover`. -/]
theorem IsNarySubgroup.normal_postAssociate_subgroupOf_postCover (hN : 2 ≤ N)
    (hC : C.IsNarySubgroup N) {H : Subgroup G} (hH : (H : Set G) = C.postAssociate N) :
    (H.subgroupOf C.postCover).Normal := by
  have hconj : ∀ (c : G), c ∈ C → ∀ h ∈ H, c * h * c⁻¹ ∈ H := by
    intro c hc h hh
    have hh' : h ∈ C.postAssociate N := hH ▸ hh
    have hres_mem : c * h * c⁻¹ ∈ C.postAssociate N := by
      rcases eq_or_lt_of_le hN with rfl | h3
      · rw [postAssociate_def, show 2 - 1 = 1 by rfl, naryPow_one] at hh' ⊢
        have hcinv : c⁻¹ ∈ C := by simpa using hC.2 c hc
        have hch : c * h ∈ C := (isClosedUnderNaryMul_two_iff C).mp hC.1 c hc h hh'
        exact (isClosedUnderNaryMul_two_iff C).mp hC.1 _ hch _ hcinv
      · rw [mem_postAssociate_iff] at hh' ⊢
        have hch : c * h ∈ C := by
          have hb := hC.leftCoset_postAssociate hN hc
          have hmem : c * h ∈ (fun y : G ↦ c * y) '' C.postAssociate N := ⟨h, hh', rfl⟩
          rwa [hb] at hmem
        have hcinv : c⁻¹ ∈ C.naryPow (N - 2) := hC.inv_mem_naryPow_sub_two h3 hc
        have hres := mul_mem_naryPow (by rwa [naryPow_one]) hcinv
        have hlen : 1 + (N - 2) = N - 1 := by omega
        rwa [hlen] at hres
    change c * h * c⁻¹ ∈ (H : Set G)
    rwa [hH]
  have hconj_inv : ∀ (c : G), c ∈ C → ∀ h ∈ H, c⁻¹ * h * c ∈ H := by
    intro c hc h hh
    have hh' : h ∈ C.postAssociate N := hH ▸ hh
    have hres_mem : c⁻¹ * h * c ∈ C.postAssociate N := by
      rcases eq_or_lt_of_le hN with rfl | h3
      · rw [postAssociate_def, show 2 - 1 = 1 by rfl, naryPow_one] at hh' ⊢
        have hcinv : c⁻¹ ∈ C := by simpa using hC.2 c hc
        have hch : c⁻¹ * h ∈ C := (isClosedUnderNaryMul_two_iff C).mp hC.1 _ hcinv h hh'
        exact (isClosedUnderNaryMul_two_iff C).mp hC.1 _ hch c hc
      · rw [mem_postAssociate_iff] at hh' ⊢
        have hcinv : c⁻¹ ∈ C.naryPow (N - 2) := hC.inv_mem_naryPow_sub_two h3 hc
        have h1 := mul_mem_naryPow hcinv hh'
        have h2 := mul_mem_naryPow h1 (by rwa [naryPow_one])
        have hlen : (N - 2) + (N - 1) + 1 = (N - 1) + 1 * (N - 1) := by omega
        rw [hlen] at h2
        exact hC.1.naryPow_add_mul_sub_one_subset hN (by omega) 1 h2
    change c⁻¹ * h * c ∈ (H : Set G)
    rwa [hH]
  have hconj_all : ∀ (y : G), y ∈ C.postCover →
      (∀ h ∈ H, y * h * y⁻¹ ∈ H) ∧ (∀ h ∈ H, y⁻¹ * h * y ∈ H) := by
    intro y hy
    induction hy using Subgroup.closure_induction with
    | mem u hu => exact ⟨hconj u hu, hconj_inv u hu⟩
    | one => exact ⟨fun h hh ↦ by simpa using hh, fun h hh ↦ by simpa using hh⟩
    | mul u v _ _ ihu ihv =>
      refine ⟨fun h hh ↦ ?_, fun h hh ↦ ?_⟩
      · simpa [mul_assoc, mul_inv_rev] using ihu.1 _ (ihv.1 h hh)
      · simpa [mul_assoc, mul_inv_rev] using ihv.2 _ (ihu.2 h hh)
    | inv u _ ihu =>
      exact ⟨fun h hh ↦ by simpa using ihu.2 h hh, fun h hh ↦ by simpa using ihu.1 h hh⟩
  refine ⟨fun n hn g ↦ ?_⟩
  change (g : G) * (n : G) * (g : G)⁻¹ ∈ H
  exact (hconj_all g g.property).1 n hn

/-- For any nonempty `N`-ary subgroup `C` (`2 ≤ N`), every `(N - 1)`-st power of an element of
`C.postCover` belongs to `C.postAssociate N`. -/
@[to_additive sub_one_nsmul_mem_addPostAssociate /-- For any nonempty `N`-ary additive subgroup
`C` (`2 ≤ N`), every `(N - 1)`-multiple of an element of `C.addPostCover` belongs to
`C.addPostAssociate N`. -/]
theorem IsNarySubgroup.pow_sub_one_mem_postAssociate (hN : 2 ≤ N) (hne : C.Nonempty)
    (hC : C.IsNarySubgroup N) {x : G} (hx : x ∈ C.postCover) :
    x ^ (N - 1) ∈ C.postAssociate N := by
  obtain ⟨H, hH⟩ := hC.exists_subgroup_postAssociate hN hne
  have : (H.subgroupOf C.postCover).Normal :=
    hC.normal_postAssociate_subgroupOf_postCover hN hH
  obtain ⟨b, hb⟩ := hne
  have hb_cov : b ∈ C.postCover := subset_postCover C hb
  let q : C.postCover ⧸ (H.subgroupOf C.postCover) :=
    QuotientGroup.mk' (H.subgroupOf C.postCover) ⟨b, hb_cov⟩
  have hqpow : q ^ (N - 1) = 1 := by
    rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    change b ^ (N - 1) ∈ (H : Set G)
    rw [hH, mem_postAssociate_iff]
    exact pow_mem_naryPow hb (N - 1)
  have hmem_zpow : ∀ (y : G) (hy : y ∈ C.postCover),
      QuotientGroup.mk' (H.subgroupOf C.postCover) ⟨y, hy⟩ ∈ Subgroup.zpowers q := by
    intro y hy
    induction hy using Subgroup.closure_induction with
    | mem u hu =>
      have hu_cov : u ∈ C.postCover := subset_postCover C hu
      have hu_coset : u ∈ (fun h : G ↦ b * h) '' C.postAssociate N := by
        rwa [hC.leftCoset_postAssociate hN hb]
      obtain ⟨h, hh, hbh⟩ := hu_coset
      have hh_H : h ∈ H := by
        change h ∈ (H : Set G)
        rwa [hH]
      have hmk : QuotientGroup.mk' (H.subgroupOf C.postCover) ⟨u, hu_cov⟩ = q := by
        dsimp only [q]
        rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
        change u⁻¹ * b ∈ H
        rw [← hbh]
        simpa [mul_inv_rev, mul_assoc] using H.inv_mem hh_H
      rw [hmk]
      exact Subgroup.mem_zpowers q
    | one =>
      change QuotientGroup.mk' (H.subgroupOf C.postCover) 1 ∈ Subgroup.zpowers q
      rw [map_one]
      exact (Subgroup.zpowers q).one_mem
    | mul u v hu hv ihu ihv =>
      have hsplit : (⟨u * v, (C.postCover).mul_mem hu hv⟩ : C.postCover) =
          ⟨u, hu⟩ * ⟨v, hv⟩ := Subtype.ext rfl
      rw [hsplit, map_mul]
      exact (Subgroup.zpowers q).mul_mem ihu ihv
    | inv u hu ihu =>
      have hsplit : (⟨u⁻¹, (C.postCover).inv_mem hu⟩ : C.postCover) = (⟨u, hu⟩)⁻¹ :=
        Subtype.ext rfl
      rw [hsplit, map_inv]
      exact (Subgroup.zpowers q).inv_mem ihu
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hmem_zpow x hx)
  have hmkx : QuotientGroup.mk' (H.subgroupOf C.postCover) (⟨x, hx⟩ ^ (N - 1)) = 1 := by
    rw [map_pow, ← hk, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hqpow,
      one_zpow]
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hmkx
  change x ^ (N - 1) ∈ (H : Set G) at hmkx
  rwa [hH] at hmkx

end PostCoverAndAssociate

/-! ### 4. Finite N-ary Subgroup Theorem -/

section FiniteNary

variable {G : Type*} [Group G] {C : Set G} {N : ℕ}

/-- **Finite $N$-ary subgroup theorem**: if `2 ≤ N` and a finite subset `C ⊆ G` is closed under
`N`-ary multiplication, then `C` is automatically an `N`-ary subgroup of `G`. -/
@[to_additive /-- **Finite $N$-ary additive subgroup theorem**: if `2 ≤ N` and a finite subset
`C ⊆ G` is closed under `N`-ary addition, then `C` is automatically an `N`-ary additive subgroup of
`G`. -/]
theorem IsNarySubgroup.of_finite (hN : 2 ≤ N) (hfin : C.Finite)
    (hC : C.IsClosedUnderNaryMul N) : C.IsNarySubgroup N := by
  refine ⟨hC, fun a ha ↦ ?_⟩
  let f : ℕ → G := fun k ↦ a ^ (1 + k * (N - 1))
  have hmaps : MapsTo f univ C := fun k _ ↦ hC.pow_one_add_mul_sub_one hN ha k
  obtain ⟨i, _, j, _, hij, heq⟩ := (infinite_univ (α := ℕ)).exists_ne_map_eq_of_mapsTo hmaps hfin
  wlog hij_lt : i < j generalizing i j
  · exact this j trivial i trivial hij.symm heq.symm
      (lt_of_le_of_ne (not_lt.mp hij_lt) hij.symm)
  let m : ℕ := j - i
  have hm : 1 ≤ m := Nat.sub_pos_of_lt hij_lt
  have hj_eq : 1 + j * (N - 1) = (1 + i * (N - 1)) + m * (N - 1) := by
    have : j = i + m := (Nat.add_sub_cancel' hij_lt.le).symm
    rw [this, Nat.add_mul, Nat.add_assoc]
  have hpow_one : a ^ (m * (N - 1)) = 1 := by
    dsimp [f] at heq
    rw [hj_eq, pow_add a (1 + i * (N - 1)) (m * (N - 1))] at heq
    exact left_eq_mul.mp heq
  let t : ℕ := 2 * m - 2
  have hmem : a ^ (1 + t * (N - 1)) ∈ C := hC.pow_one_add_mul_sub_one hN ha t
  have hexp : a ^ (3 - 2 * (N : ℤ)) = a ^ (1 + t * (N - 1)) := by
    have hmul : a ^ (3 - 2 * (N : ℤ)) = a ^ (3 - 2 * (N : ℤ)) * (a ^ (m * (N - 1))) ^ 2 := by
      rw [hpow_one, one_pow, mul_one]
    rw [hmul, ← zpow_natCast (a ^ (m * (N - 1))) 2, ← zpow_natCast a (m * (N - 1)),
      ← zpow_mul, ← zpow_add, ← zpow_natCast]
    congr 1
    have hN1 : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := Int.ofNat_sub (by omega)
    have ht : (t : ℤ) = 2 * (m : ℤ) - 2 := by
      dsimp [t]
      omega
    push_cast
    rw [hN1, ht]
    ring
  rwa [hexp]

/-- For any nonempty finite subset `C ⊆ G` closed under `N`-ary multiplication (`2 ≤ N`), its Post
associate `C.postAssociate N` is the carrier of a subgroup of `G`. -/
@[to_additive exists_addSubgroup_addPostAssociate_of_finite /-- For any nonempty finite subset
`C ⊆ G` closed under `N`-ary addition (`2 ≤ N`), its additive Post associate `C.addPostAssociate N`
is the carrier of an additive subgroup of `G`. -/]
theorem exists_subgroup_postAssociate_of_finite (hN : 2 ≤ N) (hne : C.Nonempty) (hfin : C.Finite)
    (hC : C.IsClosedUnderNaryMul N) : ∃ H : Subgroup G, (H : Set G) = C.postAssociate N :=
  (IsNarySubgroup.of_finite hN hfin hC).exists_subgroup_postAssociate hN hne

end FiniteNary

end Set

/-! ### 5. Post Coset Theorem (Sufficient Direction) -/

namespace Subgroup

section PostCoset

variable {G : Type*} [Group G] {H Htilde : Subgroup G} {N : ℕ} {b : G}

/-- Auxiliary characterization of elements in the left coset `b * H` via the quotient
`Htilde ⧸ (H.subgroupOf Htilde)`. -/
@[to_additive mem_leftAddCoset_iff_quotient_mk /-- Auxiliary characterization of elements in the
left additive coset `b + H` via the quotient `Htilde ⧸ (H.addSubgroupOf Htilde)`. -/]
private lemma mem_leftCoset_iff_quotient_mk (hle : H ≤ Htilde)
    [hnorm : (H.subgroupOf Htilde).Normal] (hb : b ∈ Htilde) {x : G} :
    x ∈ (fun h : G ↦ b * h) '' (H : Set G) ↔
      ∃ hx : x ∈ Htilde,
        QuotientGroup.mk' (H.subgroupOf Htilde) ⟨x, hx⟩ =
          QuotientGroup.mk' (H.subgroupOf Htilde) ⟨b, hb⟩ := by
  constructor
  · rintro ⟨h, hh, rfl⟩
    have hxh : b * h ∈ Htilde := Htilde.mul_mem hb (hle hh)
    refine ⟨hxh, ?_⟩
    rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
    change (⟨b * h, hxh⟩ : Htilde)⁻¹ * ⟨b, hb⟩ ∈ H.subgroupOf Htilde
    change ((b * h)⁻¹ * b ∈ H)
    simpa [mul_inv_rev, mul_assoc] using H.inv_mem hh
  · rintro ⟨hx, hmk⟩
    rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq] at hmk
    have hxb : x⁻¹ * b ∈ H := hmk
    have hbx : b⁻¹ * x ∈ H := by
      simpa [mul_inv_rev] using H.inv_mem hxb
    exact ⟨b⁻¹ * x, hbx, mul_inv_cancel_left b x⟩

/-- Auxiliary lemma: `QuotientGroup.mk' (H.subgroupOf Htilde) ⟨b, hb⟩ ^ (N - 1) = 1`. -/
@[to_additive quotient_mk_sub_one_nsmul_eq_zero /-- Auxiliary lemma:
`(N - 1) • QuotientAddGroup.mk' (H.addSubgroupOf Htilde) ⟨b, hb⟩ = 0`. -/]
private lemma quotient_mk_pow_sub_one_eq_one [hnorm : (H.subgroupOf Htilde).Normal]
    (hpow : ∀ x ∈ Htilde, x ^ (N - 1) ∈ H) (hb : b ∈ Htilde) :
    (QuotientGroup.mk' (H.subgroupOf Htilde) ⟨b, hb⟩) ^ (N - 1) = 1 := by
  rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  exact hpow b hb

/-- Auxiliary lemma: a list of elements in `b * H` has product in `Htilde`, and its quotient image
is `q ^ l.length`. -/
@[to_additive list_sum_mem_leftAddCoset_quotient_mk /-- Auxiliary lemma: a list of elements in
`b + H` has sum in `Htilde`, and its quotient image is `l.length • q`. -/]
private lemma list_prod_mem_leftCoset_quotient_mk (hle : H ≤ Htilde)
    [hnorm : (H.subgroupOf Htilde).Normal] (hb : b ∈ Htilde) (l : List G)
    (hm : ∀ a ∈ l, a ∈ (fun h : G ↦ b * h) '' (H : Set G)) :
    ∃ hp : l.prod ∈ Htilde,
      QuotientGroup.mk' (H.subgroupOf Htilde) ⟨l.prod, hp⟩ =
        (QuotientGroup.mk' (H.subgroupOf Htilde) ⟨b, hb⟩) ^ l.length := by
  induction l with
  | nil =>
    refine ⟨Htilde.one_mem, ?_⟩
    simp only [List.length_nil, pow_zero]
    exact map_one _
  | cons a as ih =>
    have ha_coset : a ∈ (fun h : G ↦ b * h) '' (H : Set G) := hm a List.mem_cons_self
    obtain ⟨ha_Htilde, ha_mk⟩ := (mem_leftCoset_iff_quotient_mk hle hb).mp ha_coset
    have has_coset : ∀ u ∈ as, u ∈ (fun h : G ↦ b * h) '' (H : Set G) :=
      fun u hu ↦ hm u (List.mem_cons_of_mem a hu)
    obtain ⟨has_Htilde, has_mk⟩ := ih has_coset
    have hp : (a :: as).prod ∈ Htilde := by
      rw [List.prod_cons]
      exact Htilde.mul_mem ha_Htilde has_Htilde
    refine ⟨hp, ?_⟩
    have hsplit : (⟨(a :: as).prod, hp⟩ : Htilde) = ⟨a, ha_Htilde⟩ * ⟨as.prod, has_Htilde⟩ :=
      Subtype.ext List.prod_cons
    rw [hsplit, map_mul, ha_mk, has_mk, List.length_cons, pow_succ']

/-- A left coset `b * H` of a normal subgroup `H ⊴ Htilde` satisfying
`∀ x ∈ Htilde, x ^ (N - 1) ∈ H` is closed under `N`-ary multiplication. -/
@[to_additive isClosedUnderNaryAdd_leftAddCoset /-- A left additive coset `b + H` of a normal
additive subgroup `H ⊴ Htilde` satisfying `∀ x ∈ Htilde, (N - 1) • x ∈ H` is closed under `N`-ary
addition. -/]
theorem isClosedUnderNaryMul_leftCoset (hle : H ≤ Htilde)
    [hnorm : (H.subgroupOf Htilde).Normal] (hN : 2 ≤ N)
    (hpow : ∀ x ∈ Htilde, x ^ (N - 1) ∈ H) (hb : b ∈ Htilde) :
    ((fun h : G ↦ b * h) '' (H : Set G)).IsClosedUnderNaryMul N := by
  intro l hl hmem
  obtain ⟨hprod_Htilde, hmk⟩ := list_prod_mem_leftCoset_quotient_mk hle hb l hmem
  have hqpow := quotient_mk_pow_sub_one_eq_one hpow hb
  rw [mem_leftCoset_iff_quotient_mk hle hb]
  refine ⟨hprod_Htilde, ?_⟩
  rw [hmk, hl]
  have hN1 : N = (N - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
  conv_lhs => rw [hN1, pow_add, hqpow, one_mul, pow_one]

/-- **Post coset theorem (sufficient direction, $N$-ary subgroup part)**: if `H ≤ Htilde`,
`(H.subgroupOf Htilde).Normal`, `2 ≤ N`, and `∀ x ∈ Htilde, x ^ (N - 1) ∈ H`, then for every
`b ∈ Htilde`, the left coset `(fun h : G ↦ b * h) '' (H : Set G)` is an `N`-ary subgroup of
`G`. -/
@[to_additive isAddNarySubgroup_leftAddCoset /-- **Post coset theorem (sufficient direction,
$N$-ary additive subgroup part)**: if `H ≤ Htilde`, `(H.addSubgroupOf Htilde).Normal`, `2 ≤ N`, and
`∀ x ∈ Htilde, (N - 1) • x ∈ H`, then for every `b ∈ Htilde`, the left additive coset
`(fun h : G ↦ b + h) '' (H : Set G)` is an `N`-ary additive subgroup of `G`. -/]
theorem isNarySubgroup_leftCoset (hle : H ≤ Htilde)
    [hnorm : (H.subgroupOf Htilde).Normal] (hN : 2 ≤ N)
    (hpow : ∀ x ∈ Htilde, x ^ (N - 1) ∈ H) (hb : b ∈ Htilde) :
    ((fun h : G ↦ b * h) '' (H : Set G)).IsNarySubgroup N := by
  refine ⟨isClosedUnderNaryMul_leftCoset hle hN hpow hb, fun a ha ↦ ?_⟩
  obtain ⟨ha_Htilde, ha_mk⟩ := (mem_leftCoset_iff_quotient_mk hle hb).mp ha
  have hqpow := quotient_mk_pow_sub_one_eq_one hpow hb
  have ha_pow_Htilde : a ^ (3 - 2 * (N : ℤ)) ∈ Htilde := Htilde.zpow_mem ha_Htilde _
  rw [mem_leftCoset_iff_quotient_mk hle hb]
  refine ⟨ha_pow_Htilde, ?_⟩
  have hsub : (⟨a ^ (3 - 2 * (N : ℤ)), ha_pow_Htilde⟩ : Htilde) =
      ⟨a, ha_Htilde⟩ ^ (3 - 2 * (N : ℤ)) := Subtype.ext rfl
  rw [hsub, map_zpow, ha_mk]
  have hexp : 3 - 2 * (N : ℤ) = 1 + ((N - 1 : ℕ) : ℤ) * (-2 : ℤ) := by
    have hN1 : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := Int.ofNat_sub (by omega)
    rw [hN1]
    ring
  rw [hexp, zpow_add, zpow_one, zpow_mul, zpow_natCast, hqpow, one_zpow, mul_one]

/-- Under the hypotheses of the Post coset theorem, the Post associate of the left coset
`b * H` at arity `N` equals `(H : Set G)`. -/
@[to_additive addPostAssociate_leftAddCoset /-- Under the hypotheses of the additive Post coset
theorem, the additive Post associate of the left additive coset `b + H` at arity `N` equals
`(H : Set G)`. -/]
theorem postAssociate_leftCoset (hle : H ≤ Htilde)
    [hnorm : (H.subgroupOf Htilde).Normal] (hN : 2 ≤ N)
    (hpow : ∀ x ∈ Htilde, x ^ (N - 1) ∈ H) (hb : b ∈ Htilde) :
    ((fun h : G ↦ b * h) '' (H : Set G)).postAssociate N = (H : Set G) := by
  ext x
  rw [Set.mem_postAssociate_iff, Set.mem_naryPow_iff]
  have hqpow := quotient_mk_pow_sub_one_eq_one hpow hb
  constructor
  · rintro ⟨l, hl, hmem, rfl⟩
    obtain ⟨hprod_Htilde, hmk⟩ := list_prod_mem_leftCoset_quotient_mk hle hb l hmem
    rw [hl, hqpow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hmk
    exact hmk
  · intro hx
    let h' : G := (b ^ (N - 1))⁻¹ * x
    have hh' : h' ∈ H := H.mul_mem (H.inv_mem (hpow b hb)) hx
    refine ⟨List.replicate (N - 2) b ++ [b * h'], ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_replicate, List.length_singleton]
      omega
    · intro a ha
      simp only [List.mem_append, List.mem_replicate, ne_eq, List.mem_singleton] at ha
      rcases ha with ⟨_, rfl⟩ | rfl
      · exact ⟨1, H.one_mem, by simp⟩
      · exact ⟨h', hh', rfl⟩
    · simp only [List.prod_append, List.prod_replicate, List.prod_cons, List.prod_nil, mul_one,
        ← mul_assoc, ← pow_succ]
      have hN1 : (N - 2) + 1 = N - 1 := by omega
      rw [hN1]
      dsimp [h']
      simp

/-- Under the hypotheses of the Post coset theorem, if the image of `b` in
`Htilde ⧸ (H.subgroupOf Htilde)` has order `N - 1`, then the left coset `b * H` is strictly
`N`-ary. -/
@[to_additive isStrictlyAddNary_leftAddCoset /-- Under the hypotheses of the additive Post coset
theorem, if the image of `b` in `Htilde ⧸ (H.addSubgroupOf Htilde)` has additive order `N - 1`, then
the left additive coset `b + H` is strictly `N`-ary. -/]
theorem isStrictlyNary_leftCoset (hle : H ≤ Htilde)
    [hnorm : (H.subgroupOf Htilde).Normal] (hN : 2 ≤ N)
    (hpow : ∀ x ∈ Htilde, x ^ (N - 1) ∈ H) (hb : b ∈ Htilde)
    (hord : orderOf (QuotientGroup.mk' (H.subgroupOf Htilde) ⟨b, hb⟩) = N - 1) :
    ((fun h : G ↦ b * h) '' (H : Set G)).IsStrictlyNary N := by
  refine ⟨hN, isClosedUnderNaryMul_leftCoset hle hN hpow hb, fun N' hN' hlt hmul' ↦ ?_⟩
  have hb_coset : b ∈ (fun h : G ↦ b * h) '' (H : Set G) := ⟨1, H.one_mem, by simp⟩
  have hpow' : b ^ N' ∈ (fun h : G ↦ b * h) '' (H : Set G) := by
    have hprod := hmul' (List.replicate N' b) (List.length_replicate)
      (fun x hx ↦ (List.eq_of_mem_replicate hx) ▸ hb_coset)
    simpa using hprod
  obtain ⟨_, hmk⟩ := (mem_leftCoset_iff_quotient_mk hle hb).mp hpow'
  have hq : QuotientGroup.mk' (H.subgroupOf Htilde) ⟨b, hb⟩ ^ (N' - 1) = 1 := by
    have hsub : (⟨b ^ N', Htilde.pow_mem hb N'⟩ : Htilde) = ⟨b, hb⟩ ^ N' := Subtype.ext rfl
    rw [hsub, map_pow] at hmk
    have hN'1 : N' = (N' - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
    conv_lhs at hmk => rw [hN'1, pow_add, pow_one]
    exact mul_right_cancel (hmk.trans (one_mul _).symm)
  exact pow_ne_one_of_lt_orderOf (by omega) (by omega) hq

/-- Under the hypotheses of the Post coset theorem, if the image of `b` generates
`Htilde ⧸ (H.subgroupOf Htilde)`, then the Post cover of `b * H` is `Htilde`. -/
@[to_additive addPostCover_leftAddCoset /-- Under the hypotheses of the additive Post coset
theorem, if the image of `b` generates `Htilde ⧸ (H.addSubgroupOf Htilde)`, then the additive Post
cover of `b + H` is `Htilde`. -/]
theorem postCover_leftCoset (hle : H ≤ Htilde) [hnorm : (H.subgroupOf Htilde).Normal]
    (hb : b ∈ Htilde)
    (hgen : Subgroup.zpowers (QuotientGroup.mk' (H.subgroupOf Htilde) ⟨b, hb⟩) = ⊤) :
    Set.postCover ((fun h : G ↦ b * h) '' (H : Set G)) = Htilde := by
  let C : Set G := (fun h : G ↦ b * h) '' (H : Set G)
  change Subgroup.closure C = Htilde
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro x ⟨h, hh, rfl⟩
    exact Htilde.mul_mem hb (hle hh)
  · intro x hx
    have hb_mem : b ∈ Subgroup.closure C :=
      Subgroup.subset_closure ⟨1, H.one_mem, by simp⟩
    have hH_le : H ≤ Subgroup.closure C := by
      intro h hh
      have hbh : b * h ∈ Subgroup.closure C :=
        Subgroup.subset_closure ⟨h, hh, rfl⟩
      simpa using (Subgroup.closure C).mul_mem ((Subgroup.closure C).inv_mem hb_mem) hbh
    have hq : QuotientGroup.mk' (H.subgroupOf Htilde) ⟨x, hx⟩ ∈
        Subgroup.zpowers (QuotientGroup.mk' (H.subgroupOf Htilde) ⟨b, hb⟩) := by
      rw [hgen]
      trivial
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hq
    have hsub : (⟨b, hb⟩ ^ k)⁻¹ * ⟨x, hx⟩ ∈ H.subgroupOf Htilde := by
      rw [← QuotientGroup.eq]
      change QuotientGroup.mk' (H.subgroupOf Htilde) (⟨b, hb⟩ ^ k) =
        QuotientGroup.mk' (H.subgroupOf Htilde) ⟨x, hx⟩
      rw [map_zpow]
      exact hk
    have hbk_inv_x : (b ^ k)⁻¹ * x ∈ H := hsub
    have hbk_mem : b ^ k ∈ Subgroup.closure C := (Subgroup.closure C).zpow_mem hb_mem k
    have hmul : b ^ k * ((b ^ k)⁻¹ * x) ∈ Subgroup.closure C :=
      (Subgroup.closure C).mul_mem hbk_mem (hH_le hbk_inv_x)
    simpa using hmul

private lemma addOrderOf_zmod_of_isUnit {m : ℕ} (hm : m ≠ 0) {u : ZMod m} (hunit : IsUnit u) :
    addOrderOf u = m := by
  have : NeZero m := ⟨hm⟩
  have hcop : Nat.Coprime u.val m := (ZMod.isUnit_iff_coprime u.val m).mp (by simpa using hunit)
  have hcoe := ZMod.addOrderOf_coe u.val hm
  simp only [ZMod.natCast_zmod_val] at hcoe
  rw [hcoe, Nat.coprime_comm.mp hcop, Nat.div_one]

private lemma zmultiples_eq_top_of_isUnit_zmod {m : ℕ} (hm : m ≠ 0) {u : ZMod m}
    (hunit : IsUnit u) : AddSubgroup.zmultiples u = ⊤ := by
  have : NeZero m := ⟨hm⟩
  rw [eq_top_iff]
  intro y _
  obtain ⟨v, hv⟩ := hunit.exists_left_inv
  have h1 : (1 : ZMod m) = (v.val : ℕ) • u := by
    rw [nsmul_eq_mul, ZMod.natCast_zmod_val, hv]
  refine AddSubgroup.mem_zmultiples_iff.mpr ⟨((y.val * v.val : ℕ) : ℤ), ?_⟩
  rw [natCast_zsmul, mul_nsmul', ← h1, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

/-- Specialization of the Post coset theorem to a quotient isomorphism
`e : (Htilde ⧸ (H.subgroupOf Htilde)) ≃* Multiplicative (ZMod (N - 1))`: if the image of `b` maps
to a unit in `ZMod (N - 1)` (for instance `1`), then the left coset `b * H` is a strictly `N`-ary
subgroup with Post associate `(H : Set G)` and Post cover `Htilde`. -/
theorem isNarySubgroup_leftCoset_of_mulEquiv_zmod (hle : H ≤ Htilde)
    [hnorm : (H.subgroupOf Htilde).Normal] (hN : 2 ≤ N)
    (e : (Htilde ⧸ (H.subgroupOf Htilde)) ≃* Multiplicative (ZMod (N - 1)))
    (hb : b ∈ Htilde)
    (hunit : IsUnit (e (QuotientGroup.mk' (H.subgroupOf Htilde) ⟨b, hb⟩)).toAdd) :
    let C := (fun h : G ↦ b * h) '' (H : Set G)
    C.IsNarySubgroup N ∧ C.postAssociate N = (H : Set G) ∧
      C.IsStrictlyNary N ∧ Set.postCover C = Htilde := by
  have hpow : ∀ x ∈ Htilde, x ^ (N - 1) ∈ H := by
    intro x hx
    have heq : (QuotientGroup.mk' (H.subgroupOf Htilde) ⟨x, hx⟩) ^ (N - 1) = 1 := by
      apply e.injective
      rw [map_pow, map_one]
      have hz :
          ((N - 1 : ℕ) • (e (QuotientGroup.mk' (H.subgroupOf Htilde) ⟨x, hx⟩)).toAdd) = 0 := by
        simp [nsmul_eq_mul]
      exact congrArg Multiplicative.ofAdd hz
    rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at heq
    exact heq
  have hN1 : N - 1 ≠ 0 := by omega
  have hord : orderOf (QuotientGroup.mk' (H.subgroupOf Htilde) ⟨b, hb⟩) = N - 1 := by
    rw [← e.orderOf_eq]
    exact addOrderOf_zmod_of_isUnit hN1 hunit
  have hgen : Subgroup.zpowers (QuotientGroup.mk' (H.subgroupOf Htilde) ⟨b, hb⟩) = ⊤ := by
    rw [eq_top_iff]
    intro q _
    have hq : (e q).toAdd ∈
        AddSubgroup.zmultiples (e (QuotientGroup.mk' (H.subgroupOf Htilde) ⟨b, hb⟩)).toAdd := by
      rw [zmultiples_eq_top_of_isUnit_zmod hN1 hunit]
      trivial
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hq
    refine Subgroup.mem_zpowers_iff.mpr ⟨k, e.injective ?_⟩
    rw [map_zpow]
    exact congrArg Multiplicative.ofAdd hk
  exact ⟨isNarySubgroup_leftCoset hle hN hpow hb, postAssociate_leftCoset hle hN hpow hb,
    isStrictlyNary_leftCoset hle hN hpow hb hord, postCover_leftCoset hle hb hgen⟩

end PostCoset

end Subgroup

namespace AddSubgroup

/-- Additive specialization of the Post coset theorem to a quotient isomorphism
`e : (Htilde ⧸ (H.addSubgroupOf Htilde)) ≃+ ZMod (N - 1)`: if the image of `b` maps to a unit in
`ZMod (N - 1)` (for instance `1`), then the left additive coset `b + H` is a strictly `N`-ary
additive subgroup with additive Post associate `(H : Set G)` and additive Post cover `Htilde`. -/
theorem isAddNarySubgroup_leftAddCoset_of_addEquiv_zmod {G : Type*} [AddGroup G]
    {H Htilde : AddSubgroup G} {N : ℕ} {b : G} (hle : H ≤ Htilde)
    [hnorm : (H.addSubgroupOf Htilde).Normal] (hN : 2 ≤ N)
    (e : (Htilde ⧸ (H.addSubgroupOf Htilde)) ≃+ ZMod (N - 1))
    (hb : b ∈ Htilde)
    (hunit : IsUnit (e (QuotientAddGroup.mk' (H.addSubgroupOf Htilde) ⟨b, hb⟩))) :
    let C := (fun h : G ↦ b + h) '' (H : Set G)
    C.IsAddNarySubgroup N ∧ C.addPostAssociate N = (H : Set G) ∧
      C.IsStrictlyAddNary N ∧ Set.addPostCover C = Htilde := by
  have hnsmul : ∀ x ∈ Htilde, (N - 1) • x ∈ H := by
    intro x hx
    have heq : (N - 1) • (QuotientAddGroup.mk' (H.addSubgroupOf Htilde) ⟨x, hx⟩) = 0 := by
      apply e.injective
      rw [map_nsmul, map_zero]
      simp [nsmul_eq_mul]
    rw [← map_nsmul, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at heq
    exact heq
  have hN1 : N - 1 ≠ 0 := by omega
  have hord : addOrderOf (QuotientAddGroup.mk' (H.addSubgroupOf Htilde) ⟨b, hb⟩) = N - 1 := by
    rw [← e.addOrderOf_eq]
    exact Subgroup.addOrderOf_zmod_of_isUnit hN1 hunit
  have hgen : AddSubgroup.zmultiples (QuotientAddGroup.mk' (H.addSubgroupOf Htilde) ⟨b, hb⟩) =
      ⊤ := by
    rw [eq_top_iff]
    intro q _
    have hq : e q ∈
        AddSubgroup.zmultiples (e (QuotientAddGroup.mk' (H.addSubgroupOf Htilde) ⟨b, hb⟩)) := by
      rw [Subgroup.zmultiples_eq_top_of_isUnit_zmod hN1 hunit]
      trivial
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hq
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨k, e.injective ?_⟩
    rw [map_zsmul]
    exact hk
  exact ⟨isAddNarySubgroup_leftAddCoset hle hN hnsmul hb,
    addPostAssociate_leftAddCoset hle hN hnsmul hb,
    isStrictlyAddNary_leftAddCoset hle hN hnsmul hb hord,
    addPostCover_leftAddCoset hle hb hgen⟩

end AddSubgroup

/-! ### 6. Canonical Concrete Witnesses and Finiteness Sharpness -/

namespace Set

section Witnesses

/-- The set `{n : ℤ | Odd n}` of odd integers is a `3`-ary additive subgroup of `ℤ`. -/
theorem isAddNarySubgroup_odd_int :
    ({n : ℤ | Odd n} : Set ℤ).IsAddNarySubgroup 3 := by
  refine ⟨fun l hl hmem ↦ ?_, fun a ha ↦ ?_⟩
  · rw [List.length_eq_three] at hl
    obtain ⟨x, y, z, rfl⟩ := hl
    simp only [List.sum_cons, List.sum_nil, add_zero, mem_ofPred_eq]
    have hx : Odd x := hmem x (by simp)
    have hy : Odd y := hmem y (by simp)
    have hz : Odd z := hmem z (by simp)
    simpa [add_assoc] using (hx.add_odd hy).add_odd hz
  · change Odd ((3 - 2 * (3 : ℤ)) • a)
    have : (3 - 2 * (3 : ℤ)) • a = -3 * a := by
      rw [zsmul_eq_mul]
      norm_num
    rw [this]
    have hneg3 : Odd (-3 : ℤ) := by decide
    exact hneg3.mul ha

/-- The set `{n : ℤ | Odd n}` of odd integers is strictly `3`-ary under addition. -/
theorem isStrictlyAddNary_odd_int :
    ({n : ℤ | Odd n} : Set ℤ).IsStrictlyAddNary 3 := by
  refine ⟨by omega, isAddNarySubgroup_odd_int.1, fun N' hN' hlt hmul' ↦ ?_⟩
  have hN2 : N' = 2 := by omega
  subst hN2
  have h2 : (1 + 1 : ℤ) ∈ ({n : ℤ | Odd n} : Set ℤ) :=
    (isClosedUnderNaryAdd_two_iff ({n : ℤ | Odd n} : Set ℤ)).mp hmul' 1 (by decide) 1 (by decide)
  norm_num at h2
  exact Int.not_odd_iff_even.mpr ⟨1, rfl⟩ h2

/-- The set `{n : ℤ | Odd n}` of odd integers is not the carrier of any binary `AddSubgroup ℤ`. -/
theorem not_exists_addSubgroup_odd_int :
    ¬ ∃ H : AddSubgroup ℤ, (H : Set ℤ) = {n : ℤ | Odd n} := by
  rintro ⟨H, hH⟩
  have h0 : (0 : ℤ) ∈ (H : Set ℤ) := H.zero_mem
  rw [hH] at h0
  exact Int.not_odd_zero h0

/-- The set `{σ : Equiv.Perm (Fin 3) | Equiv.Perm.sign σ = -1}` of odd permutations in `S₃` is a
`3`-ary subgroup of `Equiv.Perm (Fin 3)`. -/
theorem isNarySubgroup_permFinThree_odd :
    ({σ : Equiv.Perm (Fin 3) | Equiv.Perm.sign σ = -1} :
      Set (Equiv.Perm (Fin 3))).IsNarySubgroup 3 := by
  refine ⟨fun l hl hmem ↦ ?_, fun σ hσ ↦ ?_⟩
  · rw [List.length_eq_three] at hl
    obtain ⟨a, b, c, rfl⟩ := hl
    simp only [mem_ofPred_eq, List.prod_cons, List.prod_nil, mul_one, map_mul]
    rw [hmem a (by simp), hmem b (by simp), hmem c (by simp)]
    decide
  · change Equiv.Perm.sign (σ ^ (3 - 2 * (3 : ℤ))) = -1
    rw [map_zpow, hσ]
    decide

/-- The set `{σ : Equiv.Perm (Fin 3) | Equiv.Perm.sign σ = -1}` of odd permutations in `S₃` is
strictly `3`-ary. -/
theorem isStrictlyNary_permFinThree_odd :
    ({σ : Equiv.Perm (Fin 3) | Equiv.Perm.sign σ = -1} :
      Set (Equiv.Perm (Fin 3))).IsStrictlyNary 3 := by
  refine ⟨by omega, isNarySubgroup_permFinThree_odd.1, fun N' hN' hlt hmul' ↦ ?_⟩
  have hN2 : N' = 2 := by omega
  subst hN2
  let s : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have hs : Equiv.Perm.sign s = -1 := Equiv.Perm.sign_swap (by decide)
  have hsq : Equiv.Perm.sign (s * s) = -1 :=
    (isClosedUnderNaryMul_two_iff _).mp hmul' s hs s hs
  rw [map_mul, hs] at hsq
  norm_num at hsq

/-- The set `{z : ℂˣ | (z : ℂ).re = 0}` of purely imaginary nonzero complex numbers is a `3`-ary
subgroup of `ℂˣ`. -/
theorem isNarySubgroup_unitsComplex_re_eq_zero :
    ({z : ℂˣ | (z : ℂ).re = 0} : Set ℂˣ).IsNarySubgroup 3 := by
  refine ⟨fun l hl hmem ↦ ?_, fun z hz ↦ ?_⟩
  · rw [List.length_eq_three] at hl
    obtain ⟨u, v, w, rfl⟩ := hl
    have hu : (u : ℂ).re = 0 := hmem u (by simp)
    have hv : (v : ℂ).re = 0 := hmem v (by simp)
    have hw : (w : ℂ).re = 0 := hmem w (by simp)
    change ((u * (v * (w * 1)) : ℂˣ) : ℂ).re = 0
    simp only [mul_one, Units.val_mul, Complex.mul_re, hu, hv, hw, zero_mul, sub_zero, mul_zero,
      Complex.mul_im, add_zero]
  · change ((z ^ (3 - 2 * (3 : ℤ)) : ℂˣ) : ℂ).re = 0
    have hzre : (z : ℂ).re = 0 := hz
    have hpow : z ^ (3 - 2 * (3 : ℤ)) = (z ^ 3)⁻¹ := by
      have : (3 - 2 * (3 : ℤ)) = -3 := by norm_num
      rw [this, zpow_neg]
      norm_cast
    rw [hpow, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, Complex.inv_re,
      pow_succ, pow_two, Complex.mul_re, Complex.mul_re, Complex.mul_im, hzre]
    ring

/-- The set `{z : ℂˣ | (z : ℂ).re = 0}` is strictly `3`-ary in `ℂˣ`. -/
theorem isStrictlyNary_unitsComplex_re_eq_zero :
    ({z : ℂˣ | (z : ℂ).re = 0} : Set ℂˣ).IsStrictlyNary 3 := by
  refine ⟨by omega, isNarySubgroup_unitsComplex_re_eq_zero.1, fun N' hN' hlt hmul' ↦ ?_⟩
  have hN2 : N' = 2 := by omega
  subst hN2
  let i : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
  have hi : (i : ℂ).re = 0 := Complex.I_re
  have hsq : ((i * i : ℂˣ) : ℂ).re = 0 := (isClosedUnderNaryMul_two_iff _).mp hmul' i hi i hi
  simp only [i, Units.val_mul, Units.val_mk0, Complex.I_mul_I, Complex.neg_re,
    Complex.one_re] at hsq
  norm_num at hsq

/-- The set `{n : ℤ | 1 ≤ n ∧ Odd n}` of positive odd integers is closed under `3`-ary addition. -/
theorem isClosedUnderNaryAdd_pos_odd_int :
    ({n : ℤ | 1 ≤ n ∧ Odd n} : Set ℤ).IsClosedUnderNaryAdd 3 := by
  intro l hl hmem
  rw [List.length_eq_three] at hl
  obtain ⟨x, y, z, rfl⟩ := hl
  simp only [mem_ofPred_eq, List.sum_cons, List.sum_nil, add_zero]
  obtain ⟨hx1, hx2⟩ := hmem x (by simp)
  obtain ⟨hy1, hy2⟩ := hmem y (by simp)
  obtain ⟨hz1, hz2⟩ := hmem z (by simp)
  exact ⟨by omega, by simpa [add_assoc] using (hx2.add_odd hy2).add_odd hz2⟩

/-- **Sharpness of finiteness**: the infinite subset `{n : ℤ | 1 ≤ n ∧ Odd n}` of `ℤ` is closed
under `3`-ary addition, yet fails to be a `3`-ary additive subgroup. -/
theorem not_isAddNarySubgroup_pos_odd_int :
    ¬ ({n : ℤ | 1 ≤ n ∧ Odd n} : Set ℤ).IsAddNarySubgroup 3 := by
  intro h
  have h1 : (1 : ℤ) ∈ ({n : ℤ | 1 ≤ n ∧ Odd n} : Set ℤ) := ⟨le_rfl, by decide⟩
  have hneg := h.2 1 h1
  change 1 ≤ (3 - 2 * (3 : ℤ)) • (1 : ℤ) ∧ Odd ((3 - 2 * (3 : ℤ)) • (1 : ℤ)) at hneg
  rw [zsmul_eq_mul] at hneg
  norm_num at hneg

end Witnesses

end Set

