/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Computability.Ackermann
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Nat.Log

import Mathlib.Tactic.Linarith

/-!
# Disjoint-Set Forests, Fast-Growing Hierarchy, and Exponential Subtree Invariant

This module formalizes the density-parameterized fast-growing hierarchy $A_k(d, j)$, Tarjan's
inverse Ackermann function $\alpha(m, n)$, disjoint-set forests (`PaperLib.DisjointSet.Forest`)
supporting union by rank and path compression, exact equivalence-relation and connected-component
correctness, and the exponential subtree-size invariant yielding the logarithmic rank bound
$\mathrm{rank}(x) \le \lfloor \log_2 n \rfloor$.

## Main definitions

* `PaperLib.DisjointSet.fastGrow`, `PaperLib.DisjointSet.invAckermann`: density-parameterized
  fast-growing hierarchy $A_k(d, j)$ and inverse Ackermann function $\alpha(m, n)$.
* `PaperLib.DisjointSet.Forest`, `PaperLib.DisjointSet.Forest.init`,
  `PaperLib.DisjointSet.Forest.IsRoot`, `PaperLib.DisjointSet.Forest.maxRank`,
  `PaperLib.DisjointSet.Forest.root`, `PaperLib.DisjointSet.Forest.findSteps`,
  `PaperLib.DisjointSet.Forest.pathNodes`, `PaperLib.DisjointSet.Forest.findCompress`,
  `PaperLib.DisjointSet.Forest.link`, `PaperLib.DisjointSet.Forest.union`: forest carrier and
  union-by-rank / path compression.
* `PaperLib.DisjointSet.Forest.equivRel`, `PaperLib.DisjointSet.Forest.Op`,
  `PaperLib.DisjointSet.Forest.runOps`, `PaperLib.DisjointSet.Forest.componentsOfEdges`:
  equivalence-relation and connected-component semantics.
* `PaperLib.DisjointSet.Forest.HasExpSubtree`: exponential subtree-size invariant.

## Main results

* `PaperLib.DisjointSet.invAckermann_le_two`, `PaperLib.DisjointSet.invAckermann_le_three`,
  `PaperLib.DisjointSet.invAckermann_le_four`, `PaperLib.DisjointSet.invAckermann_sixteen_le_two`,
  `PaperLib.DisjointSet.invAckermann_two_pow_65536_le_four`: monotonicity, Ackermann comparisons,
  and numerical upper bounds for $\alpha(m, n)$.
* `PaperLib.DisjointSet.Forest.equivRel_componentsOfEdges`: exact connected-component correctness.
* `PaperLib.DisjointSet.Forest.hasExpSubtree_init`,
  `PaperLib.DisjointSet.Forest.hasExpSubtree_findCompress`,
  `PaperLib.DisjointSet.Forest.hasExpSubtree_link`,
  `PaperLib.DisjointSet.Forest.hasExpSubtree_union`, `PaperLib.DisjointSet.Forest.rank_le_log`:
  preservation of the exponential subtree-size invariant and logarithmic rank bound.

## References

* R. E. Tarjan, *Efficiency of a Good But Not Linear Set Union Algorithm*, J. ACM **22** (1975),
  215–225. DOI: 10.1145/321879.321884.
* T. H. Cormen, C. E. Leiserson, R. L. Rivest, C. Stein, *Introduction to Algorithms*, 3rd ed.,
  MIT Press, 2009. ISBN: 978-0-262-03384-8.
* Lhouari Nourine, Simon Vilmin, *Hierarchical decompositions of implicational bases for the
  enumeration of meet-irreducible elements*, arXiv:2202.05536 (2022) (source licensed under CC
  BY 4.0).
-/

public section

namespace PaperLib.DisjointSet

/-! ### Part 1: Fast-Growing Hierarchy and Inverse Ackermann Function -/

section FastGrow

/-- Density-parameterized Tarjan fast-growing function $A_k(d, j)$:
- `fastGrow d 0 j = j + 1`
- `fastGrow d 1 j = 2 * j + d`
- `fastGrow d (k + 2) j = (fastGrow d (k + 1))^[j + 1] j`. -/
def fastGrow (d : ℕ) : ℕ → ℕ → ℕ
  | 0, j => j + 1
  | 1, j => 2 * j + d
  | k + 2, j => (fastGrow d (k + 1))^[j + 1] j

@[simp, grind =]
lemma fastGrow_zero (d j : ℕ) : fastGrow d 0 j = j + 1 := by rfl

@[simp, grind =]
lemma fastGrow_one (d j : ℕ) : fastGrow d 1 j = 2 * j + d := by rfl

@[simp, grind =]
lemma fastGrow_succ_succ (d k j : ℕ) :
    fastGrow d (k + 2) j = (fastGrow d (k + 1))^[j + 1] j := by rfl

/-- Iteration of `fastGrow d 0` adds the iteration count. -/
lemma fastGrow_zero_iterate (d i j : ℕ) : (fastGrow d 0)^[i] j = j + i := by
  induction i generalizing j with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', ih, fastGrow_zero]; omega

/-- Level `1` of `fastGrow` equals `(j + d)`-fold iteration of level `0`. -/
lemma fastGrow_one_eq_iterate (d j : ℕ) :
    fastGrow d 1 j = (fastGrow d 0)^[j + d] j := by
  rw [fastGrow_zero_iterate, fastGrow_one]; omega

private lemma iterate_mono_of_mono {f g : ℕ → ℕ} (hf : ∀ ⦃a b⦄, a ≤ b → f a ≤ f b)
    (hfg : ∀ a, f a ≤ g a) : ∀ i {a b}, a ≤ b → f^[i] a ≤ g^[i] b
  | 0, _, _, hab => hab
  | i + 1, a, b, hab => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact le_trans (hf (iterate_mono_of_mono hf hfg i hab)) (hfg (g^[i] b))

private lemma id_le_iterate_of_le (f : ℕ → ℕ) (hf : ∀ a, a ≤ f a) : ∀ i a, a ≤ f^[i] a
  | 0, _ => le_rfl
  | i + 1, a => by
    rw [Function.iterate_succ_apply']
    exact le_trans (id_le_iterate_of_le f hf i a) (hf (f^[i] a))

private lemma iterate_lt_of_lt (f : ℕ → ℕ) (hf : ∀ a, a < f a) :
    ∀ {i}, 0 < i → ∀ a, a < f^[i] a
  | i + 1, _, a => by
    rw [Function.iterate_succ_apply']
    exact lt_of_le_of_lt (id_le_iterate_of_le f (fun x ↦ le_of_lt (hf x)) i a) (hf (f^[i] a))

private lemma iterate_mono_steps (f : ℕ → ℕ) (hf : ∀ a, a ≤ f a) {i j : ℕ} (hij : i ≤ j)
    (a : ℕ) : f^[i] a ≤ f^[j] a := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [add_comm, Function.iterate_add_apply]
  exact id_le_iterate_of_le f hf t (f^[i] a)

private lemma iterate_strictMono_steps (f : ℕ → ℕ) (hf : ∀ a, a < f a) {i j : ℕ} (hij : i < j)
    (a : ℕ) : f^[i] a < f^[j] a := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt hij
  rw [show i + t + 1 = (t + 1) + i by omega, Function.iterate_add_apply]
  exact iterate_lt_of_lt f hf (Nat.succ_pos t) (f^[i] a)

/-- For `1 ≤ d`, `fastGrow d k` is strictly inflationary: `j < fastGrow d k j`. -/
theorem lt_fastGrow {d : ℕ} (hd : 1 ≤ d) : ∀ k j, j < fastGrow d k j
  | 0, j => by simp
  | 1, j => by simp; omega
  | k + 2, j =>
    iterate_lt_of_lt (fastGrow d (k + 1)) (lt_fastGrow hd (k + 1)) (Nat.succ_pos j) j

/-- Monotonicity of `fastGrow d k` iterates in the iteration count for `1 ≤ d`. -/
lemma fastGrow_iterate_mono {d : ℕ} (hd : 1 ≤ d) (k : ℕ) {i j : ℕ} (hij : i ≤ j) (a : ℕ) :
    (fastGrow d k)^[i] a ≤ (fastGrow d k)^[j] a :=
  iterate_mono_steps (fastGrow d k) (fun x ↦ le_of_lt (lt_fastGrow hd k x)) hij a

/-- Monotonicity of `fastGrow d k` in its third argument `j`. -/
theorem fastGrow_mono_right {d : ℕ} (hd : 1 ≤ d) :
    ∀ k {j₁ j₂}, j₁ ≤ j₂ → fastGrow d k j₁ ≤ fastGrow d k j₂
  | 0, _, _, h => by simp; omega
  | 1, _, _, h => by simp; omega
  | k + 2, j₁, j₂, h =>
    le_trans
      (iterate_mono_of_mono (fun _ _ hab ↦ fastGrow_mono_right hd (k + 1) hab)
        (fun _ ↦ le_rfl) (j₁ + 1) h)
      (fastGrow_iterate_mono hd (k + 1) (Nat.add_le_add_right h 1) j₂)

/-- Monotonicity of `fastGrow d k j` in the density parameter `d`. -/
theorem fastGrow_mono_left {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd : d₁ ≤ d₂) :
    ∀ k j, fastGrow d₁ k j ≤ fastGrow d₂ k j
  | 0, _ => by simp
  | 1, _ => by simp; omega
  | k + 2, j =>
    iterate_mono_of_mono (fun _ _ h ↦ fastGrow_mono_right hd₁ (k + 1) h)
      (fastGrow_mono_left hd₁ hd (k + 1)) (j + 1) le_rfl

/-- Strict monotonicity of `fastGrow d k j` in the level `k` for `1 ≤ d` and `1 ≤ j`. -/
theorem fastGrow_lt_succ {d : ℕ} (hd : 1 ≤ d) :
    ∀ k {j}, 1 ≤ j → fastGrow d k j < fastGrow d (k + 1) j
  | 0, _, hj => by simp; omega
  | k + 1, j, hj => by
    rw [fastGrow_succ_succ]
    simpa only [Function.iterate_one] using
      iterate_strictMono_steps (fastGrow d (k + 1)) (lt_fastGrow hd (k + 1))
        (by omega : 1 < j + 1) j

/-- Monotonicity of `fastGrow d k j` in the level `k` for `1 ≤ d` and `1 ≤ j`. -/
theorem fastGrow_mono_mid {d : ℕ} (hd : 1 ≤ d) {k₁ k₂ j : ℕ} (hk : k₁ ≤ k₂) (hj : 1 ≤ j) :
    fastGrow d k₁ j ≤ fastGrow d k₂ j := by
  induction hk with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (le_of_lt (fastGrow_lt_succ hd _ hj))

/-- Lower bound `k + 1 ≤ fastGrow d k 1` for `1 ≤ d`. -/
lemma succ_le_fastGrow_one {d : ℕ} (hd : 1 ≤ d) : ∀ k, k + 1 ≤ fastGrow d k 1
  | 0 => by simp
  | k + 1 => by
    have ih := succ_le_fastGrow_one hd k
    have hlt := fastGrow_lt_succ hd k le_rfl
    omega

/-- Exact iteration formula for level `1` of `fastGrow`:
`(fastGrow d 1)^[i] j + d = 2^i * (j + d)`. -/
lemma fastGrow_one_iterate_add (d i j : ℕ) :
    (fastGrow d 1)^[i] j + d = 2 ^ i * (j + d) := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', fastGrow_one, pow_succ']; linarith

/-- Closed formula for level `2` of `fastGrow`: `fastGrow d 2 j + d = 2^(j + 1) * (j + d)`. -/
theorem fastGrow_two_add (d j : ℕ) :
    fastGrow d 2 j + d = 2 ^ (j + 1) * (j + d) :=
  fastGrow_one_iterate_add d (j + 1) j

/-- Exponential lower bound `2 ^ j ≤ fastGrow d 2 j` for `1 ≤ d`. -/
theorem two_pow_le_fastGrow_two {d : ℕ} (hd : 1 ≤ d) (j : ℕ) :
    2 ^ j ≤ fastGrow d 2 j := by
  have h := fastGrow_two_add d j
  have h1 : 2 ^ j + d ≤ 2 ^ (j + 1) * (j + d) := by
    rw [pow_succ']; have := Nat.one_le_two_pow (n := j); nlinarith
  omega

/-- Exact value `fastGrow 1 2 j = 2 ^ (j + 1) * (j + 1) - 1`. -/
theorem fastGrow_one_two (j : ℕ) :
    fastGrow 1 2 j = 2 ^ (j + 1) * (j + 1) - 1 := by
  have h := fastGrow_two_add 1 j; omega

/-- Concrete evaluation `fastGrow 1 2 1 = 7`. -/
lemma fastGrow_one_two_one : fastGrow 1 2 1 = 7 := by rw [fastGrow_one_two]; norm_num

/-- Concrete evaluation `fastGrow 1 2 7 = 2047`. -/
lemma fastGrow_one_two_seven : fastGrow 1 2 7 = 2047 := by rw [fastGrow_one_two]; norm_num

/-- Concrete evaluation `fastGrow 1 3 1 = 2047`. -/
theorem fastGrow_one_three_one : fastGrow 1 3 1 = 2047 := by
  change (fastGrow 1 2)^[2] 1 = 2047
  rw [Function.iterate_succ_apply', Function.iterate_one, fastGrow_one_two_one,
    fastGrow_one_two_seven]

/-- Concrete super-exponential lower bound `65536 < fastGrow 1 4 1`. -/
theorem lt_fastGrow_one_four_one : 65536 < fastGrow 1 4 1 := by
  have hstep : fastGrow 1 4 1 = fastGrow 1 3 2047 := by
    change (fastGrow 1 3)^[2] 1 = fastGrow 1 3 2047
    rw [Function.iterate_succ_apply', Function.iterate_one, fastGrow_one_three_one]
  rw [hstep]
  have h1 : fastGrow 1 2 17 ≤ fastGrow 1 2 2047 := fastGrow_mono_right le_rfl 2 (by omega)
  have h2 : fastGrow 1 2 2047 < fastGrow 1 3 2047 := fastGrow_lt_succ le_rfl 2 (by omega)
  have h3 : 2 ^ 17 ≤ fastGrow 1 2 17 := two_pow_le_fastGrow_two le_rfl 17
  have h4 : 65536 < 2 ^ 17 := by norm_num
  exact lt_of_lt_of_le h4 (le_trans h3 (le_trans h1 (le_of_lt h2)))

/-- Comparison with Mathlib's Ackermann function `ack` at level `3`:
`ack 3 j ≤ fastGrow 1 2 (j + 2)`. -/
theorem ack_three_le_fastGrow_two (j : ℕ) :
    ack 3 j ≤ fastGrow 1 2 (j + 2) := by
  rw [ack_three, fastGrow_one_two, show j + 2 + 1 = j + 3 by omega]
  have h : 2 ^ (j + 3) ≤ 2 ^ (j + 3) * (j + 3) := Nat.le_mul_of_pos_right _ (by omega)
  have hpos : 1 ≤ 2 ^ (j + 3) := Nat.one_le_two_pow
  omega

/-- Existence of a level `k ≥ 1` where `fastGrow` exceeds `Nat.log 2 n`. -/
lemma exists_log_lt_fastGrow (m n : ℕ) :
    ∃ k, 1 ≤ k ∧ Nat.log 2 n < fastGrow (max 1 (m / max 1 n)) k 1 := by
  refine ⟨Nat.log 2 n + 1, by omega, ?_⟩
  have h := succ_le_fastGrow_one (le_max_left 1 (m / max 1 n)) (Nat.log 2 n + 1)
  omega

/-- Tarjan's inverse Ackermann function $\alpha(m, n)$: the least $k \ge 1$ such that
$\lfloor \log_2 n \rfloor < A_k(d, 1)$, where $d = \max(1, \lfloor m / \max(1, n) \rfloor)$. -/
noncomputable def invAckermann (m n : ℕ) : ℕ :=
  let _ := Classical.decPred fun k ↦ 1 ≤ k ∧ Nat.log 2 n < fastGrow (max 1 (m / max 1 n)) k 1
  Nat.find (exists_log_lt_fastGrow m n)

/-- Definitional characterization of `invAckermann`. -/
lemma invAckermann_def (m n : ℕ) :
    invAckermann m n =
      @Nat.find _ (Classical.decPred _) (exists_log_lt_fastGrow m n) := by rfl

/-- The inverse Ackermann function is always at least `1`. -/
theorem one_le_invAckermann (m n : ℕ) : 1 ≤ invAckermann m n := by
  rw [invAckermann_def]
  exact (@Nat.find_spec _ (Classical.decPred _) (exists_log_lt_fastGrow m n)).1

/-- Defining upper-bound property of `invAckermann`:
$\lfloor \log_2 n \rfloor < A_{\alpha(m, n)}(d, 1)$. -/
theorem log_lt_fastGrow_invAckermann (m n : ℕ) :
    Nat.log 2 n < fastGrow (max 1 (m / max 1 n)) (invAckermann m n) 1 := by
  rw [invAckermann_def]
  exact (@Nat.find_spec _ (Classical.decPred _) (exists_log_lt_fastGrow m n)).2

/-- Minimality criterion: if `1 ≤ k` and `Nat.log 2 n < fastGrow d k 1`, then
`invAckermann m n ≤ k`. -/
theorem invAckermann_le_of_log_lt {m n k : ℕ} (hk : 1 ≤ k)
    (h : Nat.log 2 n < fastGrow (max 1 (m / max 1 n)) k 1) :
    invAckermann m n ≤ k := by
  rw [invAckermann_def]
  exact @Nat.find_min' _ (Classical.decPred _) (exists_log_lt_fastGrow m n) k ⟨hk, h⟩

/-- Antitonicity of `invAckermann m n` in the operation count `m`. -/
theorem invAckermann_antitone_left {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (n : ℕ) :
    invAckermann m₂ n ≤ invAckermann m₁ n := by
  apply invAckermann_le_of_log_lt (one_le_invAckermann m₁ n)
  have hd : max 1 (m₁ / max 1 n) ≤ max 1 (m₂ / max 1 n) :=
    max_le_max_left 1 (Nat.div_le_div_right hm)
  exact lt_of_lt_of_le (log_lt_fastGrow_invAckermann m₁ n)
    (fastGrow_mono_left (le_max_left _ _) hd (invAckermann m₁ n) 1)

private lemma log_two_lt_of_lt_pow {n k : ℕ} (hk : 0 < k) (hn : n < 2 ^ k) :
    Nat.log 2 n < k := by
  by_cases hn0 : n = 0
  · subst hn0; simpa using hk
  · exact (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hn0).2 hn

/-- For all `n < 2 ^ 7` (in particular `n ≤ 16`), `invAckermann m n ≤ 2`. -/
theorem invAckermann_le_two (m : ℕ) {n : ℕ} (hn : n < 2 ^ 7) :
    invAckermann m n ≤ 2 := by
  apply invAckermann_le_of_log_lt (by decide)
  calc Nat.log 2 n < 7 := log_two_lt_of_lt_pow (by decide) hn
    _ = fastGrow 1 2 1 := fastGrow_one_two_one.symm
    _ ≤ fastGrow (max 1 (m / max 1 n)) 2 1 :=
      fastGrow_mono_left le_rfl (le_max_left _ _) 2 1

/-- For all `n < 2 ^ 2047`, `invAckermann m n ≤ 3`. -/
theorem invAckermann_le_three (m : ℕ) {n : ℕ} (hn : n < 2 ^ 2047) :
    invAckermann m n ≤ 3 := by
  apply invAckermann_le_of_log_lt (by decide)
  calc Nat.log 2 n < 2047 := log_two_lt_of_lt_pow (by decide) hn
    _ = fastGrow 1 3 1 := fastGrow_one_three_one.symm
    _ ≤ fastGrow (max 1 (m / max 1 n)) 3 1 :=
      fastGrow_mono_left le_rfl (le_max_left _ _) 3 1

/-- For all `n ≤ 2 ^ 65536`, `invAckermann m n ≤ 4`. -/
theorem invAckermann_le_four (m : ℕ) {n : ℕ} (hn : n ≤ 2 ^ 65536) :
    invAckermann m n ≤ 4 := by
  apply invAckermann_le_of_log_lt (by decide)
  have hlog : Nat.log 2 n ≤ 65536 := by
    have hmono : Nat.log 2 n ≤ Nat.log 2 (2 ^ 65536) := Nat.log_mono_right hn
    rwa [Nat.log_pow (by decide : 1 < 2) 65536] at hmono
  calc Nat.log 2 n ≤ 65536 := hlog
    _ < fastGrow 1 4 1 := lt_fastGrow_one_four_one
    _ ≤ fastGrow (max 1 (m / max 1 n)) 4 1 :=
      fastGrow_mono_left le_rfl (le_max_left _ _) 4 1

/-- Concrete inverse Ackermann bound: `invAckermann m 16 ≤ 2`. -/
theorem invAckermann_sixteen_le_two (m : ℕ) : invAckermann m 16 ≤ 2 :=
  invAckermann_le_two m (by norm_num)

/-- Concrete inverse Ackermann bound: `invAckermann m (2 ^ 65536) ≤ 4`. -/
theorem invAckermann_two_pow_65536_le_four (m : ℕ) : invAckermann m (2 ^ 65536) ≤ 4 :=
  invAckermann_le_four m le_rfl

end FastGrow

/-! ### Part 2: Disjoint-Set Forest Operations and Correctness -/

/-- A disjoint-set forest on `Fin n` with parent pointers and strictly ascending ranks along every
non-root parent edge. -/
@[ext]
structure Forest (n : ℕ) where
  /-- Parent pointer of each element; roots satisfy `parent x = x`. -/
  parent : Fin n → Fin n
  /-- Rank upper bound associated to each element. -/
  rank : Fin n → ℕ
  /-- Every non-root element has strictly smaller rank than its parent. -/
  rank_lt_parent : ∀ x : Fin n, parent x ≠ x → rank x < rank (parent x)

namespace Forest

/-- The initial discrete disjoint-set forest on `Fin n`, where every element is a root of
rank `0`. -/
def init (n : ℕ) : Forest n where
  parent := id
  rank := fun _ ↦ 0
  rank_lt_parent := fun _ h ↦ absurd rfl h

lemma init_def (n : ℕ) : init n = ⟨id, fun _ ↦ 0, fun _ h ↦ absurd rfl h⟩ := by rfl

@[simp, grind =] lemma init_parent (n : ℕ) (x : Fin n) : (init n).parent x = x := by rfl

@[simp, grind =] lemma init_rank (n : ℕ) (x : Fin n) : (init n).rank x = 0 := by rfl

/-- Predicate asserting that `x` is a root of the disjoint-set forest `ds`. -/
def IsRoot {n : ℕ} (ds : Forest n) (x : Fin n) : Prop := ds.parent x = x

@[grind =]
lemma isRoot_iff {n : ℕ} {ds : Forest n} {x : Fin n} : ds.IsRoot x ↔ ds.parent x = x :=
  Iff.rfl

/-- Decidability of `IsRoot`. -/
instance instDecidableIsRoot {n : ℕ} (ds : Forest n) (x : Fin n) :
    Decidable (ds.IsRoot x) :=
  inferInstanceAs (Decidable (ds.parent x = x))

lemma isRoot_init (n : ℕ) (x : Fin n) : (init n).IsRoot x := by rfl

/-- Maximum rank occurring in a disjoint-set forest `ds`. -/
def maxRank {n : ℕ} (ds : Forest n) : ℕ := Finset.univ.sup ds.rank

lemma rank_le_maxRank {n : ℕ} (ds : Forest n) (x : Fin n) : ds.rank x ≤ ds.maxRank :=
  Finset.le_sup (f := ds.rank) (Finset.mem_univ x)

private lemma rank_gap_parent_lt {n : ℕ} (ds : Forest n) {x : Fin n}
    (hx : ds.parent x ≠ x) :
    ds.maxRank - ds.rank (ds.parent x) < ds.maxRank - ds.rank x := by
  have := ds.rank_lt_parent x hx
  have := ds.rank_le_maxRank (ds.parent x)
  omega

/-- The root representative of `x` in `ds`, obtained by following parent pointers until a root is
reached. -/
def root {n : ℕ} (ds : Forest n) (x : Fin n) : Fin n :=
  if ds.parent x = x then x else ds.root (ds.parent x)
termination_by ds.maxRank - ds.rank x
decreasing_by exact ds.rank_gap_parent_lt (by assumption)

@[simp, grind =]
lemma root_of_isRoot {n : ℕ} {ds : Forest n} {x : Fin n} (hx : ds.IsRoot x) :
    ds.root x = x := by
  have hp : ds.parent x = x := hx; rw [root]; simp [hp]

@[simp]
lemma root_parent {n : ℕ} (ds : Forest n) (x : Fin n) :
    ds.root (ds.parent x) = ds.root x := by
  by_cases hp : ds.parent x = x
  · rw [hp]
  · conv_rhs => rw [root]
    simp [hp]

@[simp]
lemma isRoot_root {n : ℕ} (ds : Forest n) (x : Fin n) : ds.IsRoot (ds.root x) := by
  by_cases hx : ds.parent x = x
  · rw [root_of_isRoot hx]; exact hx
  · rw [← ds.root_parent x]; exact ds.isRoot_root (ds.parent x)
termination_by ds.maxRank - ds.rank x
decreasing_by exact ds.rank_gap_parent_lt hx

@[grind =]
lemma root_root {n : ℕ} (ds : Forest n) (x : Fin n) : ds.root (ds.root x) = ds.root x :=
  ds.root_of_isRoot (ds.isRoot_root x)

@[grind =]
lemma root_init (n : ℕ) (x : Fin n) : (init n).root x = x := root_of_isRoot rfl

/-- Every element's rank is at most the rank of its root. -/
lemma rank_le_rank_root {n : ℕ} (ds : Forest n) (x : Fin n) :
    ds.rank x ≤ ds.rank (ds.root x) := by
  by_cases hx : ds.parent x = x
  · rw [root_of_isRoot hx]
  · rw [← ds.root_parent x]
    exact le_trans (le_of_lt (ds.rank_lt_parent x hx)) (ds.rank_le_rank_root (ds.parent x))
termination_by ds.maxRank - ds.rank x
decreasing_by exact ds.rank_gap_parent_lt hx

/-- Every non-root element has strictly smaller rank than its root. -/
lemma rank_lt_rank_root {n : ℕ} (ds : Forest n) {x : Fin n} (hx : ¬ ds.IsRoot x) :
    ds.rank x < ds.rank (ds.root x) := by
  rw [← ds.root_parent x]
  exact lt_of_lt_of_le (ds.rank_lt_parent x hx) (ds.rank_le_rank_root (ds.parent x))

/-- Number of nodes visited on the find path from `x` to `ds.root x` (inclusive). -/
def findSteps {n : ℕ} (ds : Forest n) (x : Fin n) : ℕ :=
  if ds.parent x = x then 1 else ds.findSteps (ds.parent x) + 1
termination_by ds.maxRank - ds.rank x
decreasing_by exact ds.rank_gap_parent_lt (by assumption)

@[simp, grind =]
lemma findSteps_of_isRoot {n : ℕ} {ds : Forest n} {x : Fin n} (hx : ds.IsRoot x) :
    ds.findSteps x = 1 := by
  have hp : ds.parent x = x := hx; rw [findSteps]; simp [hp]

lemma findSteps_of_not_isRoot {n : ℕ} {ds : Forest n} {x : Fin n} (hx : ¬ ds.IsRoot x) :
    ds.findSteps x = ds.findSteps (ds.parent x) + 1 := by
  have hp : ds.parent x ≠ x := hx; rw [findSteps]; simp [hp]

lemma one_le_findSteps {n : ℕ} (ds : Forest n) (x : Fin n) : 1 ≤ ds.findSteps x := by
  by_cases hx : ds.parent x = x
  · rw [findSteps_of_isRoot hx]
  · rw [findSteps_of_not_isRoot hx]; omega

/-- The ordered list of nodes along the path from `x` up to `ds.root x` (inclusive). -/
def pathNodes {n : ℕ} (ds : Forest n) (x : Fin n) : List (Fin n) :=
  if ds.parent x = x then [x] else x :: ds.pathNodes (ds.parent x)
termination_by ds.maxRank - ds.rank x
decreasing_by exact ds.rank_gap_parent_lt (by assumption)

@[simp, grind =]
lemma pathNodes_of_isRoot {n : ℕ} {ds : Forest n} {x : Fin n} (hx : ds.IsRoot x) :
    ds.pathNodes x = [x] := by
  have hp : ds.parent x = x := hx; rw [pathNodes]; simp [hp]

lemma pathNodes_of_not_isRoot {n : ℕ} {ds : Forest n} {x : Fin n} (hx : ¬ ds.IsRoot x) :
    ds.pathNodes x = x :: ds.pathNodes (ds.parent x) := by
  have hp : ds.parent x ≠ x := hx; rw [pathNodes]; simp [hp]

/-- Length of `ds.pathNodes x` equals `ds.findSteps x`. -/
lemma length_pathNodes {n : ℕ} (ds : Forest n) (x : Fin n) :
    (ds.pathNodes x).length = ds.findSteps x := by
  by_cases hx : ds.parent x = x
  · rw [pathNodes_of_isRoot hx, findSteps_of_isRoot hx]; rfl
  · rw [pathNodes_of_not_isRoot hx, findSteps_of_not_isRoot hx, List.length_cons,
      ds.length_pathNodes (ds.parent x)]
termination_by ds.maxRank - ds.rank x
decreasing_by exact ds.rank_gap_parent_lt hx

/-- Every node on `ds.pathNodes x` has root `ds.root x`. -/
lemma root_eq_of_mem_pathNodes {n : ℕ} (ds : Forest n) {x y : Fin n}
    (hy : y ∈ ds.pathNodes x) : ds.root y = ds.root x := by
  by_cases hx : ds.parent x = x
  · rw [pathNodes_of_isRoot hx, List.mem_singleton] at hy; rw [hy]
  · rw [pathNodes_of_not_isRoot hx, List.mem_cons] at hy
    rcases hy with rfl | hy'
    · rfl
    · rw [ds.root_eq_of_mem_pathNodes hy', ds.root_parent]
termination_by ds.maxRank - ds.rank x
decreasing_by exact ds.rank_gap_parent_lt hx

/-- Any node on `ds.pathNodes z` has rank at least `ds.rank z`. -/
lemma rank_le_of_mem_pathNodes {n : ℕ} (ds : Forest n) (z w : Fin n)
    (hw : w ∈ ds.pathNodes z) : ds.rank z ≤ ds.rank w := by
  by_cases hz : ds.parent z = z
  · rw [pathNodes_of_isRoot hz, List.mem_singleton] at hw; rw [hw]
  · rw [pathNodes_of_not_isRoot hz, List.mem_cons] at hw
    rcases hw with rfl | hw'
    · exact le_rfl
    · exact le_trans (le_of_lt (ds.rank_lt_parent z hz))
        (ds.rank_le_of_mem_pathNodes (ds.parent z) w hw')
termination_by ds.maxRank - ds.rank z
decreasing_by exact ds.rank_gap_parent_lt hz

/-- Any ancestor on the tail of a non-root node's path has strictly larger rank. -/
lemma rank_lt_of_mem_pathNodes_parent {n : ℕ} (ds : Forest n) {x y : Fin n}
    (hx : ¬ ds.IsRoot x) (hy : y ∈ ds.pathNodes (ds.parent x)) :
    ds.rank x < ds.rank y :=
  lt_of_lt_of_le (ds.rank_lt_parent x hx) (ds.rank_le_of_mem_pathNodes (ds.parent x) y hy)

/-- `ds.pathNodes x` has no duplicate vertices. -/
lemma nodup_pathNodes {n : ℕ} (ds : Forest n) (x : Fin n) :
    (ds.pathNodes x).Nodup := by
  by_cases hx : ds.parent x = x
  · rw [pathNodes_of_isRoot hx]; exact List.nodup_singleton x
  · rw [pathNodes_of_not_isRoot hx, List.nodup_cons]
    exact ⟨fun hmem ↦ lt_irrefl _ (ds.rank_lt_of_mem_pathNodes_parent hx hmem),
      ds.nodup_pathNodes (ds.parent x)⟩
termination_by ds.maxRank - ds.rank x
decreasing_by exact ds.rank_gap_parent_lt hx

/-- Nodes on `ds.pathNodes z` are uniquely determined by their rank. -/
lemma rank_inj_on_pathNodes {n : ℕ} (ds : Forest n) (z u v : Fin n)
    (hu : u ∈ ds.pathNodes z) (hv : v ∈ ds.pathNodes z) (hrv : ds.rank u = ds.rank v) :
    u = v := by
  by_cases hz : ds.parent z = z
  · rw [pathNodes_of_isRoot hz, List.mem_singleton] at hu hv; exact hu.trans hv.symm
  · rw [pathNodes_of_not_isRoot hz, List.mem_cons] at hu hv
    rcases hu with rfl | hu' <;> rcases hv with rfl | hv'
    · rfl
    · exact absurd hrv (ne_of_lt (ds.rank_lt_of_mem_pathNodes_parent hz hv'))
    · exact absurd hrv.symm (ne_of_lt (ds.rank_lt_of_mem_pathNodes_parent hz hu'))
    · exact ds.rank_inj_on_pathNodes (ds.parent z) u v hu' hv' hrv
termination_by ds.maxRank - ds.rank z
decreasing_by exact ds.rank_gap_parent_lt hz

lemma findCompress_rank_lt {n : ℕ} (ds : Forest n) (x y : Fin n)
    (hy : (if y ∈ ds.pathNodes x then ds.root x else ds.parent y) ≠ y) :
    ds.rank y < ds.rank (if y ∈ ds.pathNodes x then ds.root x else ds.parent y) := by
  split_ifs at hy ⊢ with hmem
  · have hroot : ds.root y = ds.root x := ds.root_eq_of_mem_pathNodes hmem
    have hnr : ¬ ds.IsRoot y := fun hr ↦ hy (by rw [← hroot, ds.root_of_isRoot hr])
    rw [← hroot]; exact ds.rank_lt_rank_root hnr
  · exact ds.rank_lt_parent y hy

/-- Path-compressing `find`: redirects the parent of every node on `ds.pathNodes x` directly to
`ds.root x`, leaves all other parent pointers and all ranks unchanged, and returns the updated
forest, the root representative, and the step count `ds.findSteps x`. -/
def findCompress {n : ℕ} (ds : Forest n) (x : Fin n) : Forest n × Fin n × ℕ :=
  let path := ds.pathNodes x
  let r := ds.root x
  ({ parent := fun y ↦ if y ∈ path then r else ds.parent y
     rank := ds.rank
     rank_lt_parent := findCompress_rank_lt ds x },
   r, ds.findSteps x)

lemma findCompress_def {n : ℕ} (ds : Forest n) (x : Fin n) :
    (ds.findCompress x).2.1 = ds.root x ∧ (ds.findCompress x).2.2 = ds.findSteps x :=
  ⟨rfl, rfl⟩

@[simp, grind =] lemma findCompress_fst_snd {n : ℕ} (ds : Forest n) (x : Fin n) :
    (ds.findCompress x).2.1 = ds.root x := by rfl

@[simp, grind =] lemma findCompress_snd_snd {n : ℕ} (ds : Forest n) (x : Fin n) :
    (ds.findCompress x).2.2 = ds.findSteps x := by rfl

@[simp, grind =] lemma rank_findCompress {n : ℕ} (ds : Forest n) (x y : Fin n) :
    (ds.findCompress x).1.rank y = ds.rank y := by rfl

lemma parent_findCompress_of_mem {n : ℕ} (ds : Forest n) {x y : Fin n}
    (hy : y ∈ ds.pathNodes x) : (ds.findCompress x).1.parent y = ds.root x := by
  simp [findCompress, hy]

lemma parent_findCompress_of_notMem {n : ℕ} (ds : Forest n) {x y : Fin n}
    (hy : y ∉ ds.pathNodes x) : (ds.findCompress x).1.parent y = ds.parent y := by
  simp [findCompress, hy]

@[simp, grind =]
lemma isRoot_findCompress {n : ℕ} (ds : Forest n) (x y : Fin n) :
    (ds.findCompress x).1.IsRoot y ↔ ds.IsRoot y := by
  simp only [isRoot_iff, findCompress]
  split_ifs with hmem
  · exact ⟨fun h ↦ h ▸ ds.isRoot_root x,
      fun hr ↦ by rw [← ds.root_eq_of_mem_pathNodes hmem, ds.root_of_isRoot hr]⟩
  · rfl

/-- `findCompress` preserves the root of every element `y : Fin n`. -/
@[simp, grind =]
lemma root_findCompress {n : ℕ} (ds : Forest n) (x y : Fin n) :
    (ds.findCompress x).1.root y = ds.root y := by
  by_cases hy : ds.parent y = y
  · rw [root_of_isRoot ((ds.isRoot_findCompress x y).2 hy), root_of_isRoot hy]
  · by_cases hmem : y ∈ ds.pathNodes x
    · rw [← (ds.findCompress x).1.root_parent y, ds.parent_findCompress_of_mem hmem,
        root_of_isRoot ((ds.isRoot_findCompress x (ds.root x)).2 (ds.isRoot_root x)),
        ds.root_eq_of_mem_pathNodes hmem]
    · rw [← (ds.findCompress x).1.root_parent y, ds.parent_findCompress_of_notMem hmem,
        ds.root_findCompress x (ds.parent y), ds.root_parent y]
termination_by ds.maxRank - ds.rank y
decreasing_by exact ds.rank_gap_parent_lt hy

lemma link_lt_proof {n : ℕ} (ds : Forest n) {r₁ r₂ : Fin n}
    (hlt : ds.rank r₁ < ds.rank r₂) (z : Fin n)
    (hz : (if z = r₁ then r₂ else ds.parent z) ≠ z) :
    ds.rank z < ds.rank (if z = r₁ then r₂ else ds.parent z) := by
  split_ifs at hz ⊢ with hzr
  · subst hzr; exact hlt
  · exact ds.rank_lt_parent z hz

lemma link_eq_proof {n : ℕ} (ds : Forest n) {r₁ r₂ : Fin n}
    (hEq : r₁ ≠ r₂) (h₂ : ds.IsRoot r₂) (hrEq : ds.rank r₁ = ds.rank r₂) (z : Fin n)
    (hz : (if z = r₁ then r₂ else ds.parent z) ≠ z) :
    (if z = r₂ then ds.rank r₂ + 1 else ds.rank z) <
      (if (if z = r₁ then r₂ else ds.parent z) = r₂ then ds.rank r₂ + 1
       else ds.rank (if z = r₁ then r₂ else ds.parent z)) := by
  by_cases hzr1 : z = r₁
  · subst hzr1; simp [hEq, hrEq]
  · simp only [hzr1, ↓reduceIte] at hz ⊢
    by_cases hzr2 : z = r₂
    · subst hzr2; exact absurd h₂ hz
    · simp only [hzr2, ↓reduceIte]
      split_ifs with hp
      · rw [← hp]; exact lt_trans (ds.rank_lt_parent z hz) (Nat.lt_succ_self _)
      · exact ds.rank_lt_parent z hz

/-- Union-by-rank linking of roots `r₁` and `r₂` (requiring `r₂` to be a root so equal-rank
increment preserves `rank_lt_parent`). -/
def link {n : ℕ} (ds : Forest n) (r₁ r₂ : Fin n) (h₂ : ds.IsRoot r₂) : Forest n :=
  if hEq : r₁ = r₂ then ds
  else if hlt : ds.rank r₁ < ds.rank r₂ then
    { parent := fun z ↦ if z = r₁ then r₂ else ds.parent z
      rank := ds.rank
      rank_lt_parent := link_lt_proof ds hlt }
  else if hgt : ds.rank r₂ < ds.rank r₁ then
    { parent := fun z ↦ if z = r₂ then r₁ else ds.parent z
      rank := ds.rank
      rank_lt_parent := link_lt_proof ds hgt }
  else
    { parent := fun z ↦ if z = r₁ then r₂ else ds.parent z
      rank := fun z ↦ if z = r₂ then ds.rank r₂ + 1 else ds.rank z
      rank_lt_parent := link_eq_proof ds hEq h₂ (by omega) }

@[simp]
lemma link_self {n : ℕ} (ds : Forest n) (r : Fin n) (hr : ds.IsRoot r) :
    ds.link r r hr = ds := by simp [link]

lemma parent_link_of_rank_le {n : ℕ} (ds : Forest n) {r₁ r₂ : Fin n}
    (h₂ : ds.IsRoot r₂) (hEq : r₁ ≠ r₂) (hr : ds.rank r₁ ≤ ds.rank r₂) (z : Fin n) :
    (ds.link r₁ r₂ h₂).parent z = if z = r₁ then r₂ else ds.parent z := by
  have hnotgt : ¬ ds.rank r₂ < ds.rank r₁ := by omega
  by_cases hlt : ds.rank r₁ < ds.rank r₂
  · simp [link, hEq, hlt]
  · simp [link, hEq, hlt, hnotgt]

lemma parent_link_of_rank_gt {n : ℕ} (ds : Forest n) {r₁ r₂ : Fin n}
    (h₂ : ds.IsRoot r₂) (hr : ds.rank r₂ < ds.rank r₁) (z : Fin n) :
    (ds.link r₁ r₂ h₂).parent z = if z = r₂ then r₁ else ds.parent z := by
  have hEq : r₁ ≠ r₂ := fun h ↦ by subst h; omega
  have hnotlt : ¬ ds.rank r₁ < ds.rank r₂ := by omega
  simp [link, hEq, hnotlt, hr]

lemma rank_link_of_rank_lt {n : ℕ} (ds : Forest n) {r₁ r₂ : Fin n}
    (h₂ : ds.IsRoot r₂) (hEq : r₁ ≠ r₂) (hr : ds.rank r₁ < ds.rank r₂) (z : Fin n) :
    (ds.link r₁ r₂ h₂).rank z = ds.rank z := by
  simp [link, hEq, hr]

lemma rank_link_of_rank_gt {n : ℕ} (ds : Forest n) {r₁ r₂ : Fin n}
    (h₂ : ds.IsRoot r₂) (hr : ds.rank r₂ < ds.rank r₁) (z : Fin n) :
    (ds.link r₁ r₂ h₂).rank z = ds.rank z := by
  have hEq : r₁ ≠ r₂ := fun h ↦ by subst h; omega
  have hnotlt : ¬ ds.rank r₁ < ds.rank r₂ := by omega
  simp [link, hEq, hnotlt, hr]

lemma rank_link_of_rank_eq {n : ℕ} (ds : Forest n) {r₁ r₂ : Fin n}
    (h₂ : ds.IsRoot r₂) (hEq : r₁ ≠ r₂) (hr : ds.rank r₁ = ds.rank r₂) (z : Fin n) :
    (ds.link r₁ r₂ h₂).rank z = if z = r₂ then ds.rank r₂ + 1 else ds.rank z := by
  have hnotlt : ¬ ds.rank r₁ < ds.rank r₂ := by omega
  have hnotgt : ¬ ds.rank r₂ < ds.rank r₁ := by omega
  simp [link, hEq, hnotlt, hnotgt]

lemma isRoot_link_of_rank_le {n : ℕ} (ds : Forest n) {r₁ r₂ : Fin n}
    (h₂ : ds.IsRoot r₂) (hEq : r₁ ≠ r₂) (hr : ds.rank r₁ ≤ ds.rank r₂) (z : Fin n) :
    (ds.link r₁ r₂ h₂).IsRoot z ↔ ds.IsRoot z ∧ z ≠ r₁ := by
  rw [isRoot_iff, ds.parent_link_of_rank_le h₂ hEq hr z, isRoot_iff]
  split_ifs with hzr
  · subst hzr; exact ⟨fun h ↦ absurd h.symm hEq, fun h ↦ absurd rfl h.2⟩
  · exact ⟨fun h ↦ ⟨h, hzr⟩, fun h ↦ h.1⟩

lemma isRoot_link_of_rank_gt {n : ℕ} (ds : Forest n) {r₁ r₂ : Fin n}
    (h₂ : ds.IsRoot r₂) (hr : ds.rank r₂ < ds.rank r₁) (z : Fin n) :
    (ds.link r₁ r₂ h₂).IsRoot z ↔ ds.IsRoot z ∧ z ≠ r₂ := by
  have hEq : r₁ ≠ r₂ := fun h ↦ by subst h; omega
  rw [isRoot_iff, ds.parent_link_of_rank_gt h₂ hr z, isRoot_iff]
  split_ifs with hzr
  · subst hzr; exact ⟨fun h ↦ absurd h hEq, fun h ↦ absurd rfl h.2⟩
  · exact ⟨fun h ↦ ⟨h, hzr⟩, fun h ↦ h.1⟩

/-- Roots after `link r₁ r₂` when `rank r₁ ≤ rank r₂`. -/
lemma root_link_of_rank_le {n : ℕ} (ds : Forest n) {r₁ r₂ : Fin n}
    (h₁ : ds.IsRoot r₁) (h₂ : ds.IsRoot r₂) (hr : ds.rank r₁ ≤ ds.rank r₂) (z : Fin n) :
    (ds.link r₁ r₂ h₂).root z = if ds.root z = r₁ then r₂ else ds.root z := by
  by_cases hEq : r₁ = r₂
  · subst hEq; rw [link_self]; simp
  · have hroot2 : (ds.link r₁ r₂ h₂).IsRoot r₂ :=
      (ds.isRoot_link_of_rank_le h₂ hEq hr r₂).2 ⟨h₂, Ne.symm hEq⟩
    by_cases hz : ds.parent z = z
    · by_cases hzr1 : z = r₁
      · subst hzr1
        rw [ds.root_of_isRoot hz, ← (ds.link z r₂ h₂).root_parent,
          ds.parent_link_of_rank_le h₂ hEq hr z]
        simp [root_of_isRoot hroot2]
      · have hrz' : (ds.link r₁ r₂ h₂).IsRoot z :=
          (ds.isRoot_link_of_rank_le h₂ hEq hr z).2 ⟨hz, hzr1⟩
        rw [ds.root_of_isRoot hz, root_of_isRoot hrz']
        simp [hzr1]
    · have hzr1 : z ≠ r₁ := fun h ↦ hz (h ▸ h₁)
      rw [← (ds.link r₁ r₂ h₂).root_parent z, ds.parent_link_of_rank_le h₂ hEq hr z]
      simp only [hzr1, ↓reduceIte]
      rw [ds.root_link_of_rank_le h₁ h₂ hr (ds.parent z), ds.root_parent z]
termination_by ds.maxRank - ds.rank z
decreasing_by exact ds.rank_gap_parent_lt hz

/-- Root formula after `link r₁ r₂` when `rank r₂ < rank r₁`. -/
lemma root_link_of_rank_gt {n : ℕ} (ds : Forest n) {r₁ r₂ : Fin n}
    (h₁ : ds.IsRoot r₁) (h₂ : ds.IsRoot r₂) (hr : ds.rank r₂ < ds.rank r₁) (z : Fin n) :
    (ds.link r₁ r₂ h₂).root z = if ds.root z = r₂ then r₁ else ds.root z := by
  have hEq : r₁ ≠ r₂ := fun h ↦ by subst h; omega
  have hroot1 : (ds.link r₁ r₂ h₂).IsRoot r₁ :=
    (ds.isRoot_link_of_rank_gt h₂ hr r₁).2 ⟨h₁, hEq⟩
  by_cases hz : ds.parent z = z
  · by_cases hzr2 : z = r₂
    · subst hzr2
      rw [ds.root_of_isRoot hz, ← (ds.link r₁ z h₂).root_parent,
        ds.parent_link_of_rank_gt h₂ hr z]
      simp [root_of_isRoot hroot1]
    · have hrz' : (ds.link r₁ r₂ h₂).IsRoot z :=
        (ds.isRoot_link_of_rank_gt h₂ hr z).2 ⟨hz, hzr2⟩
      rw [ds.root_of_isRoot hz, root_of_isRoot hrz']
      simp [hzr2]
  · have hzr2 : z ≠ r₂ := fun h ↦ hz (h ▸ h₂)
    rw [← (ds.link r₁ r₂ h₂).root_parent z, ds.parent_link_of_rank_gt h₂ hr z]
    simp only [hzr2, ↓reduceIte]
    rw [ds.root_link_of_rank_gt h₁ h₂ hr (ds.parent z), ds.root_parent z]
termination_by ds.maxRank - ds.rank z
decreasing_by exact ds.rank_gap_parent_lt hz

/-- Union operation combining path-compressing `find` on `x` and `y` with union-by-rank `link`,
returning the updated forest and total step count `steps_x + steps_y + 1`. -/
def union {n : ℕ} (ds : Forest n) (x y : Fin n) : Forest n × ℕ :=
  let res₁ := ds.findCompress x
  let res₂ := res₁.1.findCompress y
  have h₂ : res₂.1.IsRoot res₂.2.1 := by
    rw [isRoot_findCompress]; exact res₁.1.isRoot_root y
  (res₂.1.link res₁.2.1 res₂.2.1 h₂, res₁.2.2 + res₂.2.2 + 1)

lemma union_fst {n : ℕ} (ds : Forest n) (x y : Fin n) :
    (ds.union x y).1 =
      ((ds.findCompress x).1.findCompress y).1.link
        (ds.findCompress x).2.1
        ((ds.findCompress x).1.findCompress y).2.1
        (by rw [isRoot_findCompress]; exact (ds.findCompress x).1.isRoot_root y) := by rfl

lemma union_snd {n : ℕ} (ds : Forest n) (x y : Fin n) :
    (ds.union x y).2 =
      (ds.findCompress x).2.2 + ((ds.findCompress x).1.findCompress y).2.2 + 1 := by rfl

/-- The equivalence relation induced by a disjoint-set forest: two elements are equivalent iff they
have the same root. -/
def equivRel {n : ℕ} (ds : Forest n) (x y : Fin n) : Prop := ds.root x = ds.root y

@[grind =]
lemma equivRel_iff {n : ℕ} {ds : Forest n} {x y : Fin n} :
    ds.equivRel x y ↔ ds.root x = ds.root y := Iff.rfl

/-- `equivRel` is an equivalence relation. -/
theorem equivalence_equivRel {n : ℕ} (ds : Forest n) : Equivalence ds.equivRel :=
  ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

@[simp, grind =]
theorem equivRel_init (n : ℕ) (x y : Fin n) : (init n).equivRel x y ↔ x = y := by
  simp [equivRel, root_init]

@[simp, grind =]
theorem equivRel_findCompress {n : ℕ} (ds : Forest n) (x a b : Fin n) :
    (ds.findCompress x).1.equivRel a b ↔ ds.equivRel a b := by
  simp [equivRel]

/-- `link` merges exactly the equivalence classes of `r₁` and `r₂`. -/
theorem equivRel_link {n : ℕ} (ds : Forest n) {r₁ r₂ : Fin n}
    (h₁ : ds.IsRoot r₁) (h₂ : ds.IsRoot r₂) (a b : Fin n) :
    (ds.link r₁ r₂ h₂).equivRel a b ↔
      ds.equivRel a b ∨
        (ds.equivRel a r₁ ∧ ds.equivRel b r₂) ∨
        (ds.equivRel a r₂ ∧ ds.equivRel b r₁) := by
  simp only [equivRel_iff, ds.root_of_isRoot h₁, ds.root_of_isRoot h₂]
  by_cases hr : ds.rank r₁ ≤ ds.rank r₂
  · rw [ds.root_link_of_rank_le h₁ h₂ hr a, ds.root_link_of_rank_le h₁ h₂ hr b]
    by_cases ha : ds.root a = r₁ <;> by_cases hb : ds.root b = r₁
    · simp [ha, hb]
    · simp [ha, hb, Ne.symm hb, eq_comm]
    · simp [ha, hb]
    · simp [ha, hb]
  · have hgt : ds.rank r₂ < ds.rank r₁ := by omega
    rw [ds.root_link_of_rank_gt h₁ h₂ hgt a, ds.root_link_of_rank_gt h₁ h₂ hgt b]
    by_cases ha : ds.root a = r₂ <;> by_cases hb : ds.root b = r₂
    · simp [ha, hb]
    · simp [ha, hb, Ne.symm hb, eq_comm]
    · simp [ha, hb]
    · simp [ha, hb]

/-- `union x y` generates the equivalence closure of `ds.equivRel` extended by `(x, y)`. -/
theorem equivRel_union {n : ℕ} (ds : Forest n) (x y a b : Fin n) :
    (ds.union x y).1.equivRel a b ↔
      Relation.EqvGen (fun u v ↦ ds.equivRel u v ∨ (u = x ∧ v = y)) a b := by
  have hlink : (ds.union x y).1.equivRel a b ↔
      ds.equivRel a b ∨ (ds.equivRel a x ∧ ds.equivRel b y) ∨
        (ds.equivRel a y ∧ ds.equivRel b x) := by
    rw [union_fst, equivRel_link _
      (by rw [isRoot_findCompress, isRoot_findCompress]; exact ds.isRoot_root x)]
    simp only [equivRel_iff, findCompress_fst_snd, root_findCompress, root_root]
  rw [hlink]
  clear hlink
  constructor
  · rintro (h | ⟨hax, hby⟩ | ⟨hay, hbx⟩)
    · exact Relation.EqvGen.rel a b (Or.inl h)
    · exact Relation.EqvGen.trans a x b (Relation.EqvGen.rel a x (Or.inl hax))
        (Relation.EqvGen.trans x y b (Relation.EqvGen.rel x y (Or.inr ⟨rfl, rfl⟩))
          (Relation.EqvGen.symm b y (Relation.EqvGen.rel b y (Or.inl hby))))
    · exact Relation.EqvGen.trans a y b (Relation.EqvGen.rel a y (Or.inl hay))
        (Relation.EqvGen.trans y x b
          (Relation.EqvGen.symm x y (Relation.EqvGen.rel x y (Or.inr ⟨rfl, rfl⟩)))
          (Relation.EqvGen.symm b x (Relation.EqvGen.rel b x (Or.inl hbx))))
  · intro h
    induction h with
    | rel u v huv =>
      rcases huv with huv | ⟨rfl, rfl⟩
      · exact Or.inl huv
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    | refl _ => exact Or.inl rfl
    | symm _ _ _ ih =>
      rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr ⟨h2, h1⟩)
      · exact Or.inr (Or.inl ⟨h2, h1⟩)
    | trans _ _ _ _ _ ih1 ih2 =>
      simp only [equivRel_iff] at ih1 ih2 ⊢
      grind

/-- Operations supported by a disjoint-set forest on `Fin n`. -/
inductive Op (n : ℕ) where
  /-- Find the representative of `x` with path compression. -/
  | find (x : Fin n)
  /-- Merge the components of `x` and `y` via union by rank and path compression. -/
  | union (x y : Fin n)

/-- Execute a list of operations on a disjoint-set forest, returning the final forest and the
accumulated step count. -/
def runOps {n : ℕ} (ds : Forest n) : List (Op n) → Forest n × ℕ
  | [] => (ds, 0)
  | Op.find x :: ops =>
    let res := ds.findCompress x
    let rest := res.1.runOps ops
    (rest.1, res.2.2 + rest.2)
  | Op.union x y :: ops =>
    let res := ds.union x y
    let rest := res.1.runOps ops
    (rest.1, res.2 + rest.2)

@[simp, grind =]
lemma runOps_nil {n : ℕ} (ds : Forest n) : ds.runOps [] = (ds, 0) := by rfl

@[simp, grind =]
lemma runOps_cons_find {n : ℕ} (ds : Forest n) (x : Fin n) (ops : List (Op n)) :
    ds.runOps (Op.find x :: ops) =
      let res := ds.findCompress x
      let rest := res.1.runOps ops
      (rest.1, res.2.2 + rest.2) := by rfl

@[simp, grind =]
lemma runOps_cons_union {n : ℕ} (ds : Forest n) (x y : Fin n) (ops : List (Op n)) :
    ds.runOps (Op.union x y :: ops) =
      let res := ds.union x y
      let rest := res.1.runOps ops
      (rest.1, res.2 + rest.2) := by rfl

/-- Executing concatenated operation lists equals sequential execution with additive step
counts. -/
lemma runOps_append {n : ℕ} (ds : Forest n) (ops₁ ops₂ : List (Op n)) :
    ds.runOps (ops₁ ++ ops₂) =
      let res₁ := ds.runOps ops₁
      let res₂ := res₁.1.runOps ops₂
      (res₂.1, res₁.2 + res₂.2) := by
  induction ops₁ generalizing ds with
  | nil => simp
  | cons op ops₁ ih =>
    cases op <;>
    · simp only [List.cons_append, runOps_cons_find, runOps_cons_union, ih]
      exact Prod.ext rfl (Nat.add_assoc _ _ _).symm

/-- Build the connected-component forest of an undirected edge list on `Fin n`. -/
def componentsOfEdges (n : ℕ) (edges : List (Fin n × Fin n)) : Forest n × ℕ :=
  (init n).runOps (edges.map fun e ↦ Op.union e.1 e.2)

lemma componentsOfEdges_def (n : ℕ) (edges : List (Fin n × Fin n)) :
    componentsOfEdges n edges = (init n).runOps (edges.map fun e ↦ Op.union e.1 e.2) := by rfl

private lemma eqvGen_lift {α : Type*} {r s : α → α → Prop}
    (h : ∀ a b, r a b → Relation.EqvGen s a b) {a b : α} (hab : Relation.EqvGen r a b) :
    Relation.EqvGen s a b := by
  induction hab with
  | rel _ _ hr => exact h _ _ hr
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

private lemma equivRel_runOps_unions {n : ℕ} (ds : Forest n)
    (edges : List (Fin n × Fin n)) :
    ∀ u v : Fin n,
      (ds.runOps (edges.map fun e ↦ Op.union e.1 e.2)).1.equivRel u v ↔
        Relation.EqvGen (fun a b ↦ ds.equivRel a b ∨ (a, b) ∈ edges) u v := by
  induction edges generalizing ds with
  | nil =>
    intro u v
    simp only [List.map_nil, runOps_nil, List.not_mem_nil, or_false]
    refine ⟨fun h ↦ Relation.EqvGen.rel u v h, fun h ↦ ?_⟩
    induction h with
    | rel _ _ h => exact h
    | refl _ => exact rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  | cons e es ih =>
    intro u v
    simp only [List.map_cons, runOps_cons_union, ih]
    refine ⟨eqvGen_lift fun a b hab ↦ ?_, eqvGen_lift fun a b hab ↦ ?_⟩
    · rcases hab with hab | hmem
      · rw [equivRel_union] at hab
        refine eqvGen_lift (fun c d hcd ↦ ?_) hab
        rcases hcd with hcd | ⟨rfl, rfl⟩
        · exact Relation.EqvGen.rel c d (Or.inl hcd)
        · exact Relation.EqvGen.rel e.1 e.2 (Or.inr List.mem_cons_self)
      · exact Relation.EqvGen.rel a b (Or.inr (List.mem_cons_of_mem e hmem))
    · rcases hab with hab | hmem
      · exact Relation.EqvGen.rel a b
          (Or.inl ((equivRel_union ds e.1 e.2 a b).2 (Relation.EqvGen.rel a b (Or.inl hab))))
      · rcases List.mem_cons.1 hmem with hEq | htail
        · exact Relation.EqvGen.rel a b
            (Or.inl ((equivRel_union ds e.1 e.2 a b).2
              (Relation.EqvGen.rel a b (Or.inr ⟨congr_arg Prod.fst hEq,
                congr_arg Prod.snd hEq⟩))))
        · exact Relation.EqvGen.rel a b (Or.inr htail)

/-- Exact connected-component correctness: two vertices share a root in `componentsOfEdges n edges`
iff they lie in the same connected component of `edges`. -/
theorem equivRel_componentsOfEdges (n : ℕ) (edges : List (Fin n × Fin n)) (u v : Fin n) :
    (componentsOfEdges n edges).1.equivRel u v ↔
      Relation.EqvGen (fun a b ↦ (a, b) ∈ edges) u v := by
  rw [componentsOfEdges_def, equivRel_runOps_unions]
  refine ⟨eqvGen_lift fun a b hab ↦ ?_, eqvGen_lift fun a b hab ↦ ?_⟩
  · rcases hab with hab | hmem
    · rw [equivRel_init] at hab; subst hab; exact Relation.EqvGen.refl a
    · exact Relation.EqvGen.rel a b hmem
  · exact Relation.EqvGen.rel a b (Or.inr hab)

/-! ### Part 3: Exponential Subtree-Size Invariant and Logarithmic Rank Bound -/

/-- Subtree-size invariant: every root `r` of rank `k` has at least `2 ^ k` elements in its
component. -/
def HasExpSubtree {n : ℕ} (ds : Forest n) : Prop :=
  ∀ r : Fin n, ds.IsRoot r → 2 ^ ds.rank r ≤ (Finset.univ.filter fun y ↦ ds.root y = r).card

lemma hasExpSubtree_def {n : ℕ} (ds : Forest n) :
    ds.HasExpSubtree ↔
      ∀ r : Fin n, ds.IsRoot r → 2 ^ ds.rank r ≤ (Finset.univ.filter fun y ↦ ds.root y = r).card :=
  Iff.rfl

/-- `init n` satisfies `HasExpSubtree`. -/
theorem hasExpSubtree_init (n : ℕ) : (init n).HasExpSubtree := by
  intro r _
  simp only [init_rank, pow_zero, root_init]
  exact Finset.card_pos.2 ⟨r, by simp⟩

/-- `findCompress` preserves `HasExpSubtree`. -/
theorem hasExpSubtree_findCompress {n : ℕ} {ds : Forest n} (hds : ds.HasExpSubtree)
    (x : Fin n) : (ds.findCompress x).1.HasExpSubtree := by
  intro r hr
  rw [isRoot_findCompress] at hr
  simp only [rank_findCompress, root_findCompress]
  exact hds r hr

private lemma card_filter_root_mono {n : ℕ} {ds ds' : Forest n} {r : Fin n}
    (hr : ∀ y, ds.root y = r → ds'.root y = r) :
    (Finset.univ.filter fun y ↦ ds.root y = r).card ≤
      (Finset.univ.filter fun y ↦ ds'.root y = r).card :=
  Finset.card_le_card fun y hy ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; exact hr y hy

/-- `link` preserves `HasExpSubtree`. -/
theorem hasExpSubtree_link {n : ℕ} {ds : Forest n} (hds : ds.HasExpSubtree)
    {r₁ r₂ : Fin n} (h₁ : ds.IsRoot r₁) (h₂ : ds.IsRoot r₂) :
    (ds.link r₁ r₂ h₂).HasExpSubtree := by
  by_cases hEq : r₁ = r₂
  · subst hEq; rw [link_self]; exact hds
  · intro r hr
    by_cases hlt : ds.rank r₁ < ds.rank r₂
    · have hle : ds.rank r₁ ≤ ds.rank r₂ := le_of_lt hlt
      obtain ⟨hr_old, hrr1⟩ := (ds.isRoot_link_of_rank_le h₂ hEq hle r).1 hr
      rw [ds.rank_link_of_rank_lt h₂ hEq hlt r]
      exact le_trans (hds r hr_old) <| card_filter_root_mono fun y hy ↦ by
        rw [ds.root_link_of_rank_le h₁ h₂ hle y, hy]; simp [hrr1]
    · by_cases hgt : ds.rank r₂ < ds.rank r₁
      · obtain ⟨hr_old, hrr2⟩ := (ds.isRoot_link_of_rank_gt h₂ hgt r).1 hr
        rw [ds.rank_link_of_rank_gt h₂ hgt r]
        exact le_trans (hds r hr_old) <| card_filter_root_mono fun y hy ↦ by
          rw [ds.root_link_of_rank_gt h₁ h₂ hgt y, hy]; simp [hrr2]
      · have hrEq : ds.rank r₁ = ds.rank r₂ := by omega
        have hle : ds.rank r₁ ≤ ds.rank r₂ := le_of_eq hrEq
        by_cases hrr2 : r = r₂
        · subst hrr2
          rw [ds.rank_link_of_rank_eq h₂ hEq hrEq r]
          simp only [↓reduceIte, pow_succ', two_mul]
          set s₁ := Finset.univ.filter fun y ↦ ds.root y = r₁
          set s₂ := Finset.univ.filter fun y ↦ ds.root y = r
          have hdisj : Disjoint s₁ s₂ := Finset.disjoint_left.2 fun y hy1 hy2 ↦ by
            simp only [s₁, s₂, Finset.mem_filter, Finset.mem_univ, true_and] at hy1 hy2
            exact hEq (hy1.symm.trans hy2)
          have hsub : s₁ ∪ s₂ ⊆
              Finset.univ.filter fun y ↦ (ds.link r₁ r h₂).root y = r := fun y hy ↦ by
            simp only [Finset.mem_union, s₁, s₂, Finset.mem_filter, Finset.mem_univ,
              true_and] at hy ⊢
            rw [ds.root_link_of_rank_le h₁ h₂ hle y]
            rcases hy with hy1 | hy2
            · simp [hy1]
            · simp [hy2, Ne.symm hEq]
          calc 2 ^ ds.rank r + 2 ^ ds.rank r = 2 ^ ds.rank r₁ + 2 ^ ds.rank r := by rw [hrEq]
            _ ≤ s₁.card + s₂.card := add_le_add (hds r₁ h₁) (hds r h₂)
            _ = (s₁ ∪ s₂).card := (Finset.card_union_of_disjoint hdisj).symm
            _ ≤ _ := Finset.card_le_card hsub
        · obtain ⟨hr_old, hrr1⟩ := (ds.isRoot_link_of_rank_le h₂ hEq hle r).1 hr
          rw [ds.rank_link_of_rank_eq h₂ hEq hrEq r]
          simp only [hrr2, ↓reduceIte]
          exact le_trans (hds r hr_old) <| card_filter_root_mono fun y hy ↦ by
            rw [ds.root_link_of_rank_le h₁ h₂ hle y, hy]; simp [hrr1]

/-- `union` preserves `HasExpSubtree`. -/
theorem hasExpSubtree_union {n : ℕ} {ds : Forest n} (hds : ds.HasExpSubtree)
    (x y : Fin n) : (ds.union x y).1.HasExpSubtree := by
  rw [union_fst]
  exact hasExpSubtree_link (hasExpSubtree_findCompress (hasExpSubtree_findCompress hds x) y)
    (by rw [isRoot_findCompress, isRoot_findCompress]; exact ds.isRoot_root x)
    (by rw [isRoot_findCompress]; exact (ds.findCompress x).1.isRoot_root y)

/-- Under `HasExpSubtree`, every element has rank at most `Nat.log 2 n`. -/
theorem rank_le_log {n : ℕ} {ds : Forest n} (hds : ds.HasExpSubtree) (x : Fin n) :
    ds.rank x ≤ Nat.log 2 n := by
  have h1 : 2 ^ ds.rank x ≤ 2 ^ ds.rank (ds.root x) :=
    Nat.pow_le_pow_right (by norm_num) (ds.rank_le_rank_root x)
  have h2 := hds (ds.root x) (ds.isRoot_root x)
  have h3 : (Finset.univ.filter fun y ↦ ds.root y = ds.root x).card ≤ n := by
    calc (Finset.univ.filter fun y ↦ ds.root y = ds.root x).card
        ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
      _ = n := Finset.card_fin n
  have hn : n ≠ 0 := Nat.pos_iff_ne_zero.1 (Fin.pos x)
  exact (Nat.le_log_iff_pow_le (by norm_num) hn).2 (le_trans h1 (le_trans h2 h3))

end Forest

end PaperLib.DisjointSet
