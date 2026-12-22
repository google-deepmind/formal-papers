module

public import PaperLib.Combinatorics.Enumerative.LogConcaveSeq
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Higher-Order Log-Monotonicity, Ratio Quotients, and Discrete Laguerre Operators

This module develops iterated ratio operators `seqRatio`, second-difference ratio quotients
`seqRatioQuot`, global and asymptotic higher-order log-monotonicity (`IsLogMonotonicSeq`,
`IsStrictLogMonotonicSeq`, `IsAsympLogMonotonicSeq`, `IsAsympStrictLogMonotonicSeq`), the
finite-threshold 3-log-monotonicity criterion
`isStrictLogMonotonicSeq_three_of_seqRatioQuot_bounds`, and discrete Laguerre operators
`laguerreSeqOp` with order-$m$ Laguerre sequence predicates reusing `IsLogConcaveAt`,
`IsStrictLogConcaveAt`, `IsLogConvexAt`, `IsStrictLogConvexAt`, and `IsLogConcaveSeq` from
`PaperLib.Combinatorics.Enumerative.LogConcaveSeq`.

## Main declarations

- **Ratio operators and recurrences**: `PaperLib.Combinatorics.seqRatio`,
  `PaperLib.Combinatorics.seqRatioQuot`, `PaperLib.Combinatorics.seqRatio_shift`,
  `PaperLib.Combinatorics.seqRatio_iterate_shift`, `PaperLib.Combinatorics.seqRatioQuot_shift`,
  `PaperLib.Combinatorics.seqRatio_iterate_ne_zero`, `PaperLib.Combinatorics.seqRatio_iterate_pos`,
  `PaperLib.Combinatorics.seqRatioQuot_seqRatio`,
  `PaperLib.Combinatorics.seqRatioQuot_iterate_seqRatio`, and bridges
  `PaperLib.Combinatorics.one_lt_seqRatioQuot_iff_isStrictLogConvexAt`,
  `PaperLib.Combinatorics.seqRatioQuot_lt_one_iff_isStrictLogConcaveAt`,
  `PaperLib.Combinatorics.one_le_seqRatioQuot_iff_isLogConvexAt`,
  `PaperLib.Combinatorics.seqRatioQuot_le_one_iff_isLogConcaveAt`.
- **Higher-order log-monotonicity**: `PaperLib.Combinatorics.IsLogConvexSeq`,
  `PaperLib.Combinatorics.IsStrictLogConcaveSeq`, `PaperLib.Combinatorics.IsStrictLogConvexSeq`,
  `PaperLib.Combinatorics.IsLogMonotonicSeq`, `PaperLib.Combinatorics.IsStrictLogMonotonicSeq`,
  `PaperLib.Combinatorics.IsAsympLogMonotonicSeq`,
  `PaperLib.Combinatorics.IsAsympStrictLogMonotonicSeq`,
  `PaperLib.Combinatorics.isAsympStrictLogMonotonicSeq_of_seqRatioQuot`, and
  `PaperLib.Combinatorics.isStrictLogMonotonicSeq_three_of_seqRatioQuot_bounds`.
- **Discrete Laguerre operators**: `PaperLib.Combinatorics.laguerreSeqOp`,
  `PaperLib.Combinatorics.laguerreSeqOp_shift`, `PaperLib.Combinatorics.laguerreSeqOp_zero`,
  `PaperLib.Combinatorics.laguerreSeqOp_one`, `PaperLib.Combinatorics.laguerreSeqOp_two`,
  `PaperLib.Combinatorics.laguerreSeqOp_two_div_sq`, `PaperLib.Combinatorics.IsLaguerreOrderSeq`,
  `PaperLib.Combinatorics.IsStrictLaguerreOrderSeq`,
  `PaperLib.Combinatorics.IsAsympLaguerreOrderSeq`,
  `PaperLib.Combinatorics.IsAsympStrictLaguerreOrderSeq`,
  `PaperLib.Combinatorics.isLaguerreOrderSeq_one_iff_isLogConcaveSeq`.
- **Concrete sequence evaluations**: `PaperLib.Combinatorics.seqRatio_two_pow`,
  `PaperLib.Combinatorics.seqRatioQuot_two_pow`, `PaperLib.Combinatorics.seqRatio_factorial`, and
  `PaperLib.Combinatorics.seqRatioQuot_factorial`.

## References

- R. P. Stanley (1997), *Enumerative Combinatorics*, Vol. 1, Cambridge University Press,
  DOI `10.1017/cbo9780511805967`.
- M. Aigner (1997), *Combinatorial Theory*, Classics in Mathematics, Springer,
  DOI `10.1007/978-3-642-59101-3`.
- F. Brenti (1989), *Unimodal, log-concave and Pólya frequency sequences in combinatorics*,
  Memoirs of the American Mathematical Society, DOI `10.1090/memo/0413`.
- L. L. Liu and Y. Wang (2007), *On the log-convexity of combinatorial sequences*,
  Advances in Applied Mathematics, DOI `10.1016/j.aam.2006.11.002`.
- T. Craven and G. Csordas (1989), *Jensen polynomials and the Turán and Laguerre inequalities*,
  Pacific Journal of Mathematics, DOI `10.2140/pjm.1989.136.241`.
* Guo-Jie Li, *$\ell$-Log-momotonic and Laguerre Inequality of P-recursive Sequences*,
  arXiv:2206.13922 (2022) (source licensed under CC0 1.0).
-/

public section

open Filter

namespace PaperLib.Combinatorics

/-! ### 1. Sequence Ratios, Ratio Quotients, and Pointwise Bridges -/

section RatioOperators

/-- Forward ratio operator $(\mathcal{R} a)_n = a_{n + 1} / a_n$ on sequences
$a : \mathbb{N} \to R$. -/
@[expose] def seqRatio {R : Type*} [Div R] (a : ℕ → R) (n : ℕ) : R := a (n + 1) / a n

/-- Definitional equation for `seqRatio`. -/
lemma seqRatio_def {R : Type*} [Div R] (a : ℕ → R) :
    seqRatio a = fun n ↦ a (n + 1) / a n := rfl

@[grind =] lemma seqRatio_apply {R : Type*} [Div R] (a : ℕ → R) (n : ℕ) :
    seqRatio a n = a (n + 1) / a n := rfl

/-- Shifting a sequence commutes with `seqRatio`. -/
theorem seqRatio_shift {R : Type*} [Div R] (a : ℕ → R) (k n : ℕ) :
    seqRatio (fun m ↦ a (m + k)) n = seqRatio a (n + k) := by
  simp only [seqRatio_apply, Nat.add_right_comm n 1 k]

/-- Iterating `seqRatio` commutes with shifting a sequence. -/
theorem seqRatio_iterate_shift {R : Type*} [Div R] (a : ℕ → R) (r k n : ℕ) :
    (seqRatio^[r] (fun m ↦ a (m + k))) n = (seqRatio^[r] a) (n + k) := by
  induction r generalizing n with
  | zero => rfl
  | succ r ih =>
    simp only [Function.iterate_succ_apply', seqRatio_apply, ih, Nat.add_right_comm n 1 k]

/-- Second-difference ratio quotient $u_n(a) = a_{n - 1} a_{n + 1} / a_n^2$ on sequences
$a : \mathbb{N} \to R$. -/
@[expose] def seqRatioQuot {R : Type*} [Monoid R] [Div R] (a : ℕ → R) (n : ℕ) : R :=
  a (n - 1) * a (n + 1) / a n ^ 2

/-- Definitional equation for `seqRatioQuot`. -/
lemma seqRatioQuot_def {R : Type*} [Monoid R] [Div R] (a : ℕ → R) :
    seqRatioQuot a = fun n ↦ a (n - 1) * a (n + 1) / a n ^ 2 := rfl

@[grind =] lemma seqRatioQuot_apply {R : Type*} [Monoid R] [Div R] (a : ℕ → R) (n : ℕ) :
    seqRatioQuot a n = a (n - 1) * a (n + 1) / a n ^ 2 := rfl

/-- Shifting a sequence commutes with `seqRatioQuot` for indices $n \ge 1$. -/
theorem seqRatioQuot_shift {R : Type*} [Monoid R] [Div R] (a : ℕ → R) (k : ℕ) {n : ℕ}
    (hn : 1 ≤ n) : seqRatioQuot (fun m ↦ a (m + k)) n = seqRatioQuot a (n + k) := by
  simp only [seqRatioQuot_apply, Nat.sub_add_comm hn, Nat.add_right_comm n 1 k]

/-- Nonzero terms on `[n, n + r]` are preserved by iterating `seqRatio` `r` times. -/
theorem seqRatio_iterate_ne_zero {G : Type*} [GroupWithZero G] {a : ℕ → G} {r n : ℕ}
    (ha : ∀ j ≤ r, a (n + j) ≠ 0) : (seqRatio^[r] a) n ≠ 0 := by
  induction r generalizing n with
  | zero => exact ha 0 le_rfl
  | succ r ih =>
    simp only [Function.iterate_succ_apply', seqRatio_apply]
    refine div_ne_zero (ih fun j hj ↦ ?_) (ih fun j hj ↦ ha j (by omega))
    simpa only [Nat.add_assoc, Nat.add_comm 1 j] using ha (j + 1) (by omega)

/-- Positivity of terms on `[n, n + r]` is preserved by iterating `seqRatio` `r` times. -/
theorem seqRatio_iterate_pos {G : Type*} [GroupWithZero G] [PartialOrder G] [PosMulReflectLT G]
    {a : ℕ → G} {r n : ℕ} (ha : ∀ j ≤ r, 0 < a (n + j)) : 0 < (seqRatio^[r] a) n := by
  induction r generalizing n with
  | zero => exact ha 0 le_rfl
  | succ r ih =>
    simp only [Function.iterate_succ_apply', seqRatio_apply]
    refine div_pos (ih fun j hj ↦ ?_) (ih fun j hj ↦ ha j (by omega))
    simpa only [Nat.add_assoc, Nat.add_comm 1 j] using ha (j + 1) (by omega)

/-- Applying `seqRatio` twice shifts `seqRatioQuot` by one index. -/
theorem seqRatio_seqRatio_eq_seqRatioQuot {G : Type*} [CommGroupWithZero G] (a : ℕ → G) (n : ℕ) :
    (seqRatio^[2] a) n = seqRatioQuot a (n + 1) := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, seqRatio_apply,
    seqRatioQuot_apply, Nat.add_sub_cancel]
  rw [div_div_div_eq, mul_comm (a (n + 2)) (a n), sq (a (n + 1))]

/-- Fundamental ratio-quotient recurrence for `seqRatio` at $n \ge 1$ when $a_{n - 1}$, $a_n$,
and $a_{n + 1}$ are nonzero. -/
theorem seqRatioQuot_seqRatio {G : Type*} [CommGroupWithZero G] {a : ℕ → G} {n : ℕ}
    (hn : 1 ≤ n) (h0 : a (n - 1) ≠ 0) (h1 : a n ≠ 0) (h2 : a (n + 1) ≠ 0) :
    seqRatioQuot (seqRatio a) n = seqRatioQuot a (n + 1) / seqRatioQuot a n := by
  have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hq : seqRatioQuot a n ≠ 0 := div_ne_zero (mul_ne_zero h0 h2) (pow_ne_zero 2 h1)
  have hr : seqRatio a n ^ 2 ≠ 0 := pow_ne_zero 2 (div_ne_zero h2 h1)
  simp only [seqRatioQuot_apply, seqRatio_apply, hsub, Nat.add_sub_cancel] at hq hr ⊢
  rw [div_eq_div_iff hr hq, div_mul_div_comm, div_mul_div_comm, div_pow, div_mul_div_comm]
  rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero h0 h2) (pow_ne_zero 2 h1))
    (mul_ne_zero (pow_ne_zero 2 h2) (pow_ne_zero 2 h1))]
  simp only [sq, mul_assoc, mul_left_comm, mul_comm]

/-- Iterated ratio-quotient recurrence for `seqRatio^[r + 1]` at $n \ge 1$ when terms on
$[n - 1, n + r + 1]$ are nonzero. -/
theorem seqRatioQuot_iterate_seqRatio {G : Type*} [CommGroupWithZero G] (a : ℕ → G) {r n : ℕ}
    (hn : 1 ≤ n) (ha : ∀ j ≤ r + 2, a (n - 1 + j) ≠ 0) :
    seqRatioQuot (seqRatio^[r + 1] a) n =
      seqRatioQuot (seqRatio^[r] a) (n + 1) / seqRatioQuot (seqRatio^[r] a) n := by
  rw [Function.iterate_succ_apply']
  refine seqRatioQuot_seqRatio hn (seqRatio_iterate_ne_zero fun j hj ↦ ha j (by omega))
    (seqRatio_iterate_ne_zero fun j hj ↦ ?_) (seqRatio_iterate_ne_zero fun j hj ↦ ?_)
  · rw [show n + j = n - 1 + (j + 1) by omega]; exact ha (j + 1) (by omega)
  · rw [show n + 1 + j = n - 1 + (j + 2) by omega]; exact ha (j + 2) (by omega)

end RatioOperators

section RatioBridges

variable {F : Type*} [Semifield F] [LinearOrder F] [IsStrictOrderedRing F] {a : ℕ → F} {n : ℕ}

/-- Positivity of `seqRatioQuot a n` from positivity of its surrounding terms. -/
theorem seqRatioQuot_pos (hprev : 0 < a (n - 1)) (hcur : 0 < a n) (hnext : 0 < a (n + 1)) :
    0 < seqRatioQuot a n := div_pos (mul_pos hprev hnext) (pow_pos hcur 2)

/-- Bridge between $1 < u_n(a)$ and `IsStrictLogConvexAt a n` for $n \ge 1$ and $0 < a_n$. -/
theorem one_lt_seqRatioQuot_iff_isStrictLogConvexAt (hn : 1 ≤ n) (hpos : 0 < a n) :
    1 < seqRatioQuot a n ↔ IsStrictLogConvexAt a n :=
  one_lt_div_sq_iff_isStrictLogConvexAt hn hpos

/-- Bridge between $u_n(a) < 1$ and `IsStrictLogConcaveAt a n` for $n \ge 1$ and $0 < a_n$. -/
theorem seqRatioQuot_lt_one_iff_isStrictLogConcaveAt (hn : 1 ≤ n) (hpos : 0 < a n) :
    seqRatioQuot a n < 1 ↔ IsStrictLogConcaveAt a n :=
  div_sq_lt_one_iff_isStrictLogConcaveAt hn hpos

/-- Bridge between $1 \le u_n(a)$ and `IsLogConvexAt a n` for $n \ge 1$ and $0 < a_n$. -/
theorem one_le_seqRatioQuot_iff_isLogConvexAt (hn : 1 ≤ n) (hpos : 0 < a n) :
    1 ≤ seqRatioQuot a n ↔ IsLogConvexAt a n :=
  one_le_div_sq_iff_isLogConvexAt hn hpos

/-- Bridge between $u_n(a) \le 1$ and `IsLogConcaveAt a n` for $n \ge 1$ and $0 < a_n$. -/
theorem seqRatioQuot_le_one_iff_isLogConcaveAt (hn : 1 ≤ n) (hpos : 0 < a n) :
    seqRatioQuot a n ≤ 1 ↔ IsLogConcaveAt a n :=
  div_sq_le_one_iff_isLogConcaveAt hn hpos

section NeZeroBridges
variable [ExistsAddOfLE F]
/-- Bridge between $1 < u_n(a)$ and `IsStrictLogConvexAt a n` for $n \ge 1$ and $a_n \neq 0$. -/
theorem one_lt_seqRatioQuot_iff_isStrictLogConvexAt_of_ne_zero (hn : 1 ≤ n) (ha : a n ≠ 0) :
    1 < seqRatioQuot a n ↔ IsStrictLogConvexAt a n := by
  simp only [seqRatioQuot_apply, isStrictLogConvexAt_iff, hn, true_and,
    one_lt_div (sq_pos_of_ne_zero ha)]

/-- Bridge between $u_n(a) < 1$ and `IsStrictLogConcaveAt a n` for $n \ge 1$ and $a_n \neq 0$. -/
theorem seqRatioQuot_lt_one_iff_isStrictLogConcaveAt_of_ne_zero (hn : 1 ≤ n) (ha : a n ≠ 0) :
    seqRatioQuot a n < 1 ↔ IsStrictLogConcaveAt a n := by
  simp only [seqRatioQuot_apply, isStrictLogConcaveAt_iff, hn, true_and,
    div_lt_one (sq_pos_of_ne_zero ha)]

/-- Bridge between $1 \le u_n(a)$ and `IsLogConvexAt a n` for $n \ge 1$ and $a_n \neq 0$. -/
theorem one_le_seqRatioQuot_iff_isLogConvexAt_of_ne_zero (hn : 1 ≤ n) (ha : a n ≠ 0) :
    1 ≤ seqRatioQuot a n ↔ IsLogConvexAt a n := by
  simp only [seqRatioQuot_apply, isLogConvexAt_iff, hn, true_and,
    one_le_div (sq_pos_of_ne_zero ha)]

/-- Bridge between $u_n(a) \le 1$ and `IsLogConcaveAt a n` for $n \ge 1$ and $a_n \neq 0$. -/
theorem seqRatioQuot_le_one_iff_isLogConcaveAt_of_ne_zero (hn : 1 ≤ n) (ha : a n ≠ 0) :
    seqRatioQuot a n ≤ 1 ↔ IsLogConcaveAt a n := by
  simp only [seqRatioQuot_apply, isLogConcaveAt_iff, hn, true_and,
    div_le_one (sq_pos_of_ne_zero ha)]
end NeZeroBridges

end RatioBridges

/-! ### 2. Global Log-Convexity, Strict Variants, and Higher-Order Log-Monotonicity -/

section GlobalVariants

variable {R : Type*} [Monoid R] [Preorder R]

/-- An infinite sequence $a : \mathbb{N} \to R$ is globally log-convex if it is log-convex at
every index $n \ge 1$. -/
@[expose] def IsLogConvexSeq (a : ℕ → R) : Prop := ∀ n : ℕ, 1 ≤ n → IsLogConvexAt a n

/-- Definitional equation for `PaperLib.Combinatorics.IsLogConvexSeq`. -/
lemma isLogConvexSeq_def (a : ℕ → R) :
    IsLogConvexSeq a = (∀ n : ℕ, 1 ≤ n → IsLogConvexAt a n) := rfl

@[grind =] lemma isLogConvexSeq_iff {a : ℕ → R} :
    IsLogConvexSeq a ↔ ∀ n : ℕ, 1 ≤ n → IsLogConvexAt a n := Iff.rfl

/-- Successor characterization of `PaperLib.Combinatorics.IsLogConvexSeq`. -/
theorem isLogConvexSeq_iff_succ {a : ℕ → R} :
    IsLogConvexSeq a ↔ ∀ k : ℕ, a (k + 1) ^ 2 ≤ a k * a (k + 2) := by
  refine ⟨fun h k ↦ isLogConvexAt_succ_iff.mp (h (k + 1) (by omega)), fun h n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; exact isLogConvexAt_succ_iff.mpr (h k)

/-- Constant sequences are globally log-convex. -/
theorem isLogConvexSeq_const (c : R) : IsLogConvexSeq (fun _ ↦ c) :=
  fun _ hn ↦ isLogConvexAt_const c hn

/-- Shifting a globally log-convex sequence preserves `PaperLib.Combinatorics.IsLogConvexSeq`. -/
theorem IsLogConvexSeq.shift {a : ℕ → R} (ha : IsLogConvexSeq a) (k : ℕ) :
    IsLogConvexSeq (fun n ↦ a (n + k)) := by
  rw [isLogConvexSeq_iff_succ] at ha ⊢; intro m; simpa only [add_right_comm] using ha (m + k)

/-- An infinite sequence $a : \mathbb{N} \to R$ is strictly log-concave if it is strictly
log-concave at every index $n \ge 1$. -/
@[expose] def IsStrictLogConcaveSeq (a : ℕ → R) : Prop := ∀ n : ℕ, 1 ≤ n → IsStrictLogConcaveAt a n

/-- Definitional equation for `IsStrictLogConcaveSeq`. -/
lemma isStrictLogConcaveSeq_def (a : ℕ → R) :
    IsStrictLogConcaveSeq a = (∀ n : ℕ, 1 ≤ n → IsStrictLogConcaveAt a n) := rfl

@[grind =] lemma isStrictLogConcaveSeq_iff {a : ℕ → R} :
    IsStrictLogConcaveSeq a ↔ ∀ n : ℕ, 1 ≤ n → IsStrictLogConcaveAt a n := Iff.rfl

/-- Successor characterization of `IsStrictLogConcaveSeq`. -/
theorem isStrictLogConcaveSeq_iff_succ {a : ℕ → R} :
    IsStrictLogConcaveSeq a ↔ ∀ k : ℕ, a k * a (k + 2) < a (k + 1) ^ 2 := by
  refine ⟨fun h k ↦ isStrictLogConcaveAt_succ_iff.mp (h (k + 1) (by omega)), fun h n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; exact isStrictLogConcaveAt_succ_iff.mpr (h k)

/-- Strict global log-concavity implies weak global log-concavity. -/
theorem IsStrictLogConcaveSeq.isLogConcaveSeq {a : ℕ → R} (ha : IsStrictLogConcaveSeq a) :
    IsLogConcaveSeq a := fun n hn ↦ (ha n hn).isLogConcaveAt

/-- Shifting a strictly log-concave sequence preserves `IsStrictLogConcaveSeq`. -/
theorem IsStrictLogConcaveSeq.shift {a : ℕ → R} (ha : IsStrictLogConcaveSeq a) (k : ℕ) :
    IsStrictLogConcaveSeq (fun n ↦ a (n + k)) := by
  rw [isStrictLogConcaveSeq_iff_succ] at ha ⊢; intro m
  simpa only [add_right_comm] using ha (m + k)

/-- An infinite sequence $a : \mathbb{N} \to R$ is strictly log-convex if it is strictly log-convex
at every index $n \ge 1$. -/
@[expose] def IsStrictLogConvexSeq (a : ℕ → R) : Prop := ∀ n : ℕ, 1 ≤ n → IsStrictLogConvexAt a n

/-- Definitional equation for `IsStrictLogConvexSeq`. -/
lemma isStrictLogConvexSeq_def (a : ℕ → R) :
    IsStrictLogConvexSeq a = (∀ n : ℕ, 1 ≤ n → IsStrictLogConvexAt a n) := rfl

@[grind =] lemma isStrictLogConvexSeq_iff {a : ℕ → R} :
    IsStrictLogConvexSeq a ↔ ∀ n : ℕ, 1 ≤ n → IsStrictLogConvexAt a n := Iff.rfl

/-- Successor characterization of `IsStrictLogConvexSeq`. -/
theorem isStrictLogConvexSeq_iff_succ {a : ℕ → R} :
    IsStrictLogConvexSeq a ↔ ∀ k : ℕ, a (k + 1) ^ 2 < a k * a (k + 2) := by
  refine ⟨fun h k ↦ isStrictLogConvexAt_succ_iff.mp (h (k + 1) (by omega)), fun h n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; exact isStrictLogConvexAt_succ_iff.mpr (h k)

/-- Strict global log-convexity implies weak global log-convexity. -/
theorem IsStrictLogConvexSeq.isLogConvexSeq {a : ℕ → R} (ha : IsStrictLogConvexSeq a) :
    IsLogConvexSeq a := fun n hn ↦ (ha n hn).isLogConvexAt

/-- Shifting a strictly log-convex sequence preserves `IsStrictLogConvexSeq`. -/
theorem IsStrictLogConvexSeq.shift {a : ℕ → R} (ha : IsStrictLogConvexSeq a) (k : ℕ) :
    IsStrictLogConvexSeq (fun n ↦ a (n + k)) := by
  rw [isStrictLogConvexSeq_iff_succ] at ha ⊢; intro m; simpa only [add_right_comm] using ha (m + k)

private lemma isLogConvexAt_shift_iff {b : ℕ → R} {n s : ℕ} (hn : 1 ≤ n) :
    IsLogConvexAt (fun m ↦ b (m + s)) n ↔ IsLogConvexAt b (n + s) := by
  simp only [isLogConvexAt_iff, hn, true_and, show 1 ≤ n + s by omega, Nat.sub_add_comm hn,
    Nat.add_right_comm n 1 s]

private lemma isLogConcaveAt_shift_iff {b : ℕ → R} {n s : ℕ} (hn : 1 ≤ n) :
    IsLogConcaveAt (fun m ↦ b (m + s)) n ↔ IsLogConcaveAt b (n + s) := by
  simp only [isLogConcaveAt_iff, hn, true_and, show 1 ≤ n + s by omega, Nat.sub_add_comm hn,
    Nat.add_right_comm n 1 s]

private lemma isStrictLogConvexAt_shift_iff {b : ℕ → R} {n s : ℕ} (hn : 1 ≤ n) :
    IsStrictLogConvexAt (fun m ↦ b (m + s)) n ↔ IsStrictLogConvexAt b (n + s) := by
  simp only [isStrictLogConvexAt_iff, hn, true_and, show 1 ≤ n + s by omega, Nat.sub_add_comm hn,
    Nat.add_right_comm n 1 s]

private lemma isStrictLogConcaveAt_shift_iff {b : ℕ → R} {n s : ℕ} (hn : 1 ≤ n) :
    IsStrictLogConcaveAt (fun m ↦ b (m + s)) n ↔ IsStrictLogConcaveAt b (n + s) := by
  simp only [isStrictLogConcaveAt_iff, hn, true_and, show 1 ≤ n + s by omega, Nat.sub_add_comm hn,
    Nat.add_right_comm n 1 s]

end GlobalVariants

private lemma eventually_atTop_shift_iff {P : ℕ → Prop} (s : ℕ) :
    (∀ᶠ n in atTop, P (n + s)) ↔ ∀ᶠ n in atTop, P n := by
  simp only [eventually_atTop]
  refine ⟨fun ⟨N, hN⟩ ↦ ⟨N + s, fun n hn ↦ ?_⟩, fun ⟨N, hN⟩ ↦ ⟨N, fun n hn ↦ hN (n + s) (by omega)⟩⟩
  rw [show n = (n - s) + s by omega]; exact hN (n - s) (by omega)

private lemma asympParity_shift_iff {R : Type*} [Div R] {P Q : (ℕ → R) → ℕ → Prop}
    (hP : ∀ b n s, 1 ≤ n → (P (fun m ↦ b (m + s)) n ↔ P b (n + s)))
    (hQ : ∀ b n s, 1 ≤ n → (Q (fun m ↦ b (m + s)) n ↔ Q b (n + s)))
    (k : ℕ) (a : ℕ → R) (s : ℕ) :
    (∀ r < k, (Even r → ∀ᶠ n in atTop, P (seqRatio^[r] (fun m ↦ a (m + s))) n) ∧
      (Odd r → ∀ᶠ n in atTop, Q (seqRatio^[r] (fun m ↦ a (m + s))) n)) ↔
    (∀ r < k, (Even r → ∀ᶠ n in atTop, P (seqRatio^[r] a) n) ∧
      (Odd r → ∀ᶠ n in atTop, Q (seqRatio^[r] a) n)) := by
  refine forall₂_congr fun r _ ↦ ?_
  have hfun : seqRatio^[r] (fun m ↦ a (m + s)) = fun m ↦ (seqRatio^[r] a) (m + s) :=
    funext fun m ↦ seqRatio_iterate_shift a r s m
  rw [hfun]
  constructor
  · intro ⟨hev, hodd⟩
    refine ⟨fun hr ↦ (eventually_atTop_shift_iff (P := fun n ↦ P (seqRatio^[r] a) n) s).mp ?_,
      fun hr ↦ (eventually_atTop_shift_iff (P := fun n ↦ Q (seqRatio^[r] a) n) s).mp ?_⟩
    · filter_upwards [hev hr, eventually_ge_atTop 1] with n hn h1 using (hP _ n s h1).mp hn
    · filter_upwards [hodd hr, eventually_ge_atTop 1] with n hn h1 using (hQ _ n s h1).mp hn
  · intro ⟨hev, hodd⟩
    refine ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩
    · filter_upwards [(eventually_atTop_shift_iff (P := fun n ↦ P (seqRatio^[r] a) n) s).mpr
        (hev hr), eventually_ge_atTop 1] with n hn h1 using (hP _ n s h1).mpr hn
    · filter_upwards [(eventually_atTop_shift_iff (P := fun n ↦ Q (seqRatio^[r] a) n) s).mpr
        (hodd hr), eventually_ge_atTop 1] with n hn h1 using (hQ _ n s h1).mpr hn

private lemma asympParity_iff_exists_shift {R : Type*} [Div R] {P Q : (ℕ → R) → ℕ → Prop}
    (hP : ∀ b n s, 1 ≤ n → (P (fun m ↦ b (m + s)) n ↔ P b (n + s)))
    (hQ : ∀ b n s, 1 ≤ n → (Q (fun m ↦ b (m + s)) n ↔ Q b (n + s)))
    (k : ℕ) (a : ℕ → R) :
    (∀ r < k, (Even r → ∀ᶠ n in atTop, P (seqRatio^[r] a) n) ∧
      (Odd r → ∀ᶠ n in atTop, Q (seqRatio^[r] a) n)) ↔
    ∃ N : ℕ, ∀ r < k, (Even r → ∀ n, 1 ≤ n → P (seqRatio^[r] (fun m ↦ a (m + N))) n) ∧
      (Odd r → ∀ n, 1 ≤ n → Q (seqRatio^[r] (fun m ↦ a (m + N))) n) := by
  classical
  constructor
  · intro h
    have hbound : ∀ r : ℕ, ∃ N : ℕ, r < k →
        (Even r → ∀ n ≥ N, P (seqRatio^[r] a) n) ∧ (Odd r → ∀ n ≥ N, Q (seqRatio^[r] a) n) := by
      intro r
      by_cases hr : r < k
      · have hE : ∀ᶠ n in atTop, Even r → P (seqRatio^[r] a) n := by
          by_cases hev : Even r
          · exact ((h r hr).1 hev).mono fun _ hn _ ↦ hn
          · exact eventually_atTop.mpr ⟨0, fun _ _ h' ↦ absurd h' hev⟩
        have hO : ∀ᶠ n in atTop, Odd r → Q (seqRatio^[r] a) n := by
          by_cases hodd : Odd r
          · exact ((h r hr).2 hodd).mono fun _ hn _ ↦ hn
          · exact eventually_atTop.mpr ⟨0, fun _ _ h' ↦ absurd h' hodd⟩
        obtain ⟨N1, hN1⟩ := eventually_atTop.mp hE
        obtain ⟨N2, hN2⟩ := eventually_atTop.mp hO
        exact ⟨max N1 N2, fun _ ↦ ⟨fun hev n hn ↦ hN1 n (le_trans (le_max_left _ _) hn) hev,
          fun hodd n hn ↦ hN2 n (le_trans (le_max_right _ _) hn) hodd⟩⟩
      · exact ⟨0, fun hlt ↦ absurd hlt hr⟩
    choose N_fn hN_fn using hbound
    refine ⟨(Finset.range k).sup N_fn, fun r hr ↦ ?_⟩
    have hfun : seqRatio^[r] (fun m ↦ a (m + (Finset.range k).sup N_fn)) =
        fun m ↦ (seqRatio^[r] a) (m + (Finset.range k).sup N_fn) :=
      funext fun m ↦ seqRatio_iterate_shift a r _ m
    rw [hfun]
    have hle : N_fn r ≤ (Finset.range k).sup N_fn := Finset.le_sup (Finset.mem_range.mpr hr)
    refine ⟨fun hev n hn ↦ (hP _ n _ hn).mpr ((hN_fn r hr).1 hev _ (by omega)),
      fun hodd n hn ↦ (hQ _ n _ hn).mpr ((hN_fn r hr).2 hodd _ (by omega))⟩
  · intro ⟨N, hN⟩
    refine (asympParity_shift_iff hP hQ k a N).mp fun r hr ↦ ?_
    exact ⟨fun hev ↦ eventually_atTop.mpr ⟨1, fun n hn ↦ (hN r hr).1 hev n hn⟩,
      fun hodd ↦ eventually_atTop.mpr ⟨1, fun n hn ↦ (hN r hr).2 hodd n hn⟩⟩

section LogMonotonicDefs

variable {R : Type*} [Monoid R] [Div R] [Preorder R]

/-- A sequence $a : \mathbb{N} \to R$ is $k$-log-monotonic (`IsLogMonotonicSeq k a`) if for every
$r < k$, `seqRatio^[r] a` is globally log-convex when $r$ is even and globally log-concave when $r$
is odd. -/
@[expose] def IsLogMonotonicSeq (k : ℕ) (a : ℕ → R) : Prop :=
  ∀ r < k, (Even r → IsLogConvexSeq (seqRatio^[r] a)) ∧
    (Odd r → IsLogConcaveSeq (seqRatio^[r] a))

/-- Definitional equation for `IsLogMonotonicSeq`. -/
lemma isLogMonotonicSeq_def (k : ℕ) (a : ℕ → R) :
    IsLogMonotonicSeq k a = (∀ r < k, (Even r → IsLogConvexSeq (seqRatio^[r] a)) ∧
      (Odd r → IsLogConcaveSeq (seqRatio^[r] a))) := rfl

@[grind =] lemma isLogMonotonicSeq_iff {k : ℕ} {a : ℕ → R} :
    IsLogMonotonicSeq k a ↔ ∀ r < k, (Even r → IsLogConvexSeq (seqRatio^[r] a)) ∧
      (Odd r → IsLogConcaveSeq (seqRatio^[r] a)) := Iff.rfl

/-- Every sequence is vacuously $0$-log-monotonic. -/
theorem isLogMonotonicSeq_zero (a : ℕ → R) : IsLogMonotonicSeq 0 a :=
  fun _ hr ↦ absurd hr (Nat.not_lt_zero _)

/-- Order-$k$ log-monotonicity is antitone in the order $k$. -/
theorem IsLogMonotonicSeq.mono {k₁ k₂ : ℕ} {a : ℕ → R} (h : IsLogMonotonicSeq k₂ a)
    (hk : k₁ ≤ k₂) : IsLogMonotonicSeq k₁ a := fun r hr ↦ h r (lt_of_lt_of_le hr hk)

/-- Shifting a $k$-log-monotonic sequence preserves `IsLogMonotonicSeq`. -/
theorem IsLogMonotonicSeq.shift {k : ℕ} {a : ℕ → R} (h : IsLogMonotonicSeq k a) (s : ℕ) :
    IsLogMonotonicSeq k (fun m ↦ a (m + s)) := by
  intro r hr
  have hfun : seqRatio^[r] (fun m ↦ a (m + s)) = fun m ↦ (seqRatio^[r] a) (m + s) :=
    funext fun m ↦ seqRatio_iterate_shift a r s m
  rw [hfun]; exact ⟨fun hev ↦ ((h r hr).1 hev).shift s, fun hodd ↦ ((h r hr).2 hodd).shift s⟩

/-- A sequence $a : \mathbb{N} \to R$ is strictly $k$-log-monotonic (`IsStrictLogMonotonicSeq k a`)
if for every $r < k$, `seqRatio^[r] a` is strictly log-convex when $r$ is even and strictly
log-concave when $r$ is odd. -/
@[expose] def IsStrictLogMonotonicSeq (k : ℕ) (a : ℕ → R) : Prop :=
  ∀ r < k, (Even r → IsStrictLogConvexSeq (seqRatio^[r] a)) ∧
    (Odd r → IsStrictLogConcaveSeq (seqRatio^[r] a))

/-- Definitional equation for `IsStrictLogMonotonicSeq`. -/
lemma isStrictLogMonotonicSeq_def (k : ℕ) (a : ℕ → R) :
    IsStrictLogMonotonicSeq k a = (∀ r < k, (Even r → IsStrictLogConvexSeq (seqRatio^[r] a)) ∧
      (Odd r → IsStrictLogConcaveSeq (seqRatio^[r] a))) := rfl

@[grind =] lemma isStrictLogMonotonicSeq_iff {k : ℕ} {a : ℕ → R} :
    IsStrictLogMonotonicSeq k a ↔ ∀ r < k, (Even r → IsStrictLogConvexSeq (seqRatio^[r] a)) ∧
      (Odd r → IsStrictLogConcaveSeq (seqRatio^[r] a)) := Iff.rfl

/-- Every sequence is vacuously strictly $0$-log-monotonic. -/
theorem isStrictLogMonotonicSeq_zero (a : ℕ → R) : IsStrictLogMonotonicSeq 0 a :=
  fun _ hr ↦ absurd hr (Nat.not_lt_zero _)

/-- Strict $k$-log-monotonicity implies non-strict $k$-log-monotonicity. -/
theorem IsStrictLogMonotonicSeq.isLogMonotonicSeq {k : ℕ} {a : ℕ → R}
    (h : IsStrictLogMonotonicSeq k a) : IsLogMonotonicSeq k a :=
  fun r hr ↦ ⟨fun hev ↦ ((h r hr).1 hev).isLogConvexSeq,
    fun hodd ↦ ((h r hr).2 hodd).isLogConcaveSeq⟩

/-- Strict $k$-log-monotonicity is antitone in the order $k$. -/
theorem IsStrictLogMonotonicSeq.mono {k₁ k₂ : ℕ} {a : ℕ → R} (h : IsStrictLogMonotonicSeq k₂ a)
    (hk : k₁ ≤ k₂) : IsStrictLogMonotonicSeq k₁ a := fun r hr ↦ h r (lt_of_lt_of_le hr hk)

/-- Shifting a strictly $k$-log-monotonic sequence preserves `IsStrictLogMonotonicSeq`. -/
theorem IsStrictLogMonotonicSeq.shift {k : ℕ} {a : ℕ → R} (h : IsStrictLogMonotonicSeq k a)
    (s : ℕ) : IsStrictLogMonotonicSeq k (fun m ↦ a (m + s)) := by
  intro r hr
  have hfun : seqRatio^[r] (fun m ↦ a (m + s)) = fun m ↦ (seqRatio^[r] a) (m + s) :=
    funext fun m ↦ seqRatio_iterate_shift a r s m
  rw [hfun]; exact ⟨fun hev ↦ ((h r hr).1 hev).shift s, fun hodd ↦ ((h r hr).2 hodd).shift s⟩

/-- A sequence $a : \mathbb{N} \to R$ is asymptotically $k$-log-monotonic if for every $r < k$,
`seqRatio^[r] a` is eventually log-convex when $r$ is even and eventually log-concave when $r$ is
odd. -/
@[expose] def IsAsympLogMonotonicSeq (k : ℕ) (a : ℕ → R) : Prop :=
  ∀ r < k, (Even r → ∀ᶠ n in atTop, IsLogConvexAt (seqRatio^[r] a) n) ∧
    (Odd r → ∀ᶠ n in atTop, IsLogConcaveAt (seqRatio^[r] a) n)

/-- Definitional equation for `IsAsympLogMonotonicSeq`. -/
lemma isAsympLogMonotonicSeq_def (k : ℕ) (a : ℕ → R) :
    IsAsympLogMonotonicSeq k a =
      (∀ r < k, (Even r → ∀ᶠ n in atTop, IsLogConvexAt (seqRatio^[r] a) n) ∧
        (Odd r → ∀ᶠ n in atTop, IsLogConcaveAt (seqRatio^[r] a) n)) := rfl

@[grind =] lemma isAsympLogMonotonicSeq_iff {k : ℕ} {a : ℕ → R} :
    IsAsympLogMonotonicSeq k a ↔
      ∀ r < k, (Even r → ∀ᶠ n in atTop, IsLogConvexAt (seqRatio^[r] a) n) ∧
        (Odd r → ∀ᶠ n in atTop, IsLogConcaveAt (seqRatio^[r] a) n) := Iff.rfl

/-- Every sequence is vacuously asymptotically $0$-log-monotonic. -/
theorem isAsympLogMonotonicSeq_zero (a : ℕ → R) : IsAsympLogMonotonicSeq 0 a :=
  fun _ hr ↦ absurd hr (Nat.not_lt_zero _)

/-- Asymptotic $k$-log-monotonicity is antitone in the order $k$. -/
theorem IsAsympLogMonotonicSeq.mono {k₁ k₂ : ℕ} {a : ℕ → R} (h : IsAsympLogMonotonicSeq k₂ a)
    (hk : k₁ ≤ k₂) : IsAsympLogMonotonicSeq k₁ a := fun r hr ↦ h r (lt_of_lt_of_le hr hk)

/-- Global $k$-log-monotonicity implies asymptotic $k$-log-monotonicity. -/
theorem IsLogMonotonicSeq.isAsympLogMonotonicSeq {k : ℕ} {a : ℕ → R}
    (h : IsLogMonotonicSeq k a) : IsAsympLogMonotonicSeq k a := fun r hr ↦
  ⟨fun hev ↦ eventually_atTop.mpr ⟨1, fun n hn ↦ (h r hr).1 hev n hn⟩,
    fun hodd ↦ eventually_atTop.mpr ⟨1, fun n hn ↦ (h r hr).2 hodd n hn⟩⟩

/-- Shifting a sequence preserves asymptotic $k$-log-monotonicity in both directions. -/
theorem isAsympLogMonotonicSeq_shift_iff {k : ℕ} {a : ℕ → R} (s : ℕ) :
    IsAsympLogMonotonicSeq k (fun m ↦ a (m + s)) ↔ IsAsympLogMonotonicSeq k a :=
  asympParity_shift_iff (fun _ _ _ ↦ isLogConvexAt_shift_iff)
    (fun _ _ _ ↦ isLogConcaveAt_shift_iff) k a s

/-- Shifting an asymptotically $k$-log-monotonic sequence preserves `IsAsympLogMonotonicSeq`. -/
theorem IsAsympLogMonotonicSeq.shift {k : ℕ} {a : ℕ → R} (h : IsAsympLogMonotonicSeq k a)
    (s : ℕ) : IsAsympLogMonotonicSeq k (fun m ↦ a (m + s)) :=
  (isAsympLogMonotonicSeq_shift_iff s).mpr h

/-- Global $k$-log-monotonicity on a tail shift implies `IsAsympLogMonotonicSeq`. -/
theorem IsAsympLogMonotonicSeq.of_shift {k N : ℕ} {a : ℕ → R}
    (h : IsLogMonotonicSeq k (fun m ↦ a (m + N))) : IsAsympLogMonotonicSeq k a :=
  (isAsympLogMonotonicSeq_shift_iff N).mp h.isAsympLogMonotonicSeq

/-- A sequence is asymptotically $k$-log-monotonic if and only if some tail shift is globally
$k$-log-monotonic. -/
theorem isAsympLogMonotonicSeq_iff_exists_shift {k : ℕ} {a : ℕ → R} :
    IsAsympLogMonotonicSeq k a ↔ ∃ N : ℕ, IsLogMonotonicSeq k (fun m ↦ a (m + N)) :=
  asympParity_iff_exists_shift (fun _ _ _ ↦ isLogConvexAt_shift_iff)
    (fun _ _ _ ↦ isLogConcaveAt_shift_iff) k a

/-- A sequence $a : \mathbb{N} \to R$ is asymptotically strictly $k$-log-monotonic if for every
$r < k$, `seqRatio^[r] a` is eventually strictly log-convex when $r$ is even and eventually strictly
log-concave when $r$ is odd. -/
@[expose] def IsAsympStrictLogMonotonicSeq (k : ℕ) (a : ℕ → R) : Prop :=
  ∀ r < k, (Even r → ∀ᶠ n in atTop, IsStrictLogConvexAt (seqRatio^[r] a) n) ∧
    (Odd r → ∀ᶠ n in atTop, IsStrictLogConcaveAt (seqRatio^[r] a) n)

/-- Definitional equation for `IsAsympStrictLogMonotonicSeq`. -/
lemma isAsympStrictLogMonotonicSeq_def (k : ℕ) (a : ℕ → R) :
    IsAsympStrictLogMonotonicSeq k a =
      (∀ r < k, (Even r → ∀ᶠ n in atTop, IsStrictLogConvexAt (seqRatio^[r] a) n) ∧
        (Odd r → ∀ᶠ n in atTop, IsStrictLogConcaveAt (seqRatio^[r] a) n)) := rfl

@[grind =] lemma isAsympStrictLogMonotonicSeq_iff {k : ℕ} {a : ℕ → R} :
    IsAsympStrictLogMonotonicSeq k a ↔
      ∀ r < k, (Even r → ∀ᶠ n in atTop, IsStrictLogConvexAt (seqRatio^[r] a) n) ∧
        (Odd r → ∀ᶠ n in atTop, IsStrictLogConcaveAt (seqRatio^[r] a) n) := Iff.rfl

/-- Every sequence is vacuously asymptotically strictly $0$-log-monotonic. -/
theorem isAsympStrictLogMonotonicSeq_zero (a : ℕ → R) : IsAsympStrictLogMonotonicSeq 0 a :=
  fun _ hr ↦ absurd hr (Nat.not_lt_zero _)

/-- Asymptotic strict $k$-log-monotonicity is antitone in the order $k$. -/
theorem IsAsympStrictLogMonotonicSeq.mono {k₁ k₂ : ℕ} {a : ℕ → R}
    (h : IsAsympStrictLogMonotonicSeq k₂ a) (hk : k₁ ≤ k₂) : IsAsympStrictLogMonotonicSeq k₁ a :=
  fun r hr ↦ h r (lt_of_lt_of_le hr hk)

/-- Asymptotic strict $k$-log-monotonicity implies asymptotic $k$-log-monotonicity. -/
theorem IsAsympStrictLogMonotonicSeq.isAsympLogMonotonicSeq {k : ℕ} {a : ℕ → R}
    (h : IsAsympStrictLogMonotonicSeq k a) : IsAsympLogMonotonicSeq k a := fun r hr ↦
  ⟨fun hev ↦ ((h r hr).1 hev).mono fun _ hn ↦ hn.isLogConvexAt,
    fun hodd ↦ ((h r hr).2 hodd).mono fun _ hn ↦ hn.isLogConcaveAt⟩

/-- Global strict $k$-log-monotonicity implies asymptotic strict $k$-log-monotonicity. -/
theorem IsStrictLogMonotonicSeq.isAsympStrictLogMonotonicSeq {k : ℕ} {a : ℕ → R}
    (h : IsStrictLogMonotonicSeq k a) : IsAsympStrictLogMonotonicSeq k a := fun r hr ↦
  ⟨fun hev ↦ eventually_atTop.mpr ⟨1, fun n hn ↦ (h r hr).1 hev n hn⟩,
    fun hodd ↦ eventually_atTop.mpr ⟨1, fun n hn ↦ (h r hr).2 hodd n hn⟩⟩

/-- Shifting a sequence preserves asymptotic strict $k$-log-monotonicity in both directions. -/
theorem isAsympStrictLogMonotonicSeq_shift_iff {k : ℕ} {a : ℕ → R} (s : ℕ) :
    IsAsympStrictLogMonotonicSeq k (fun m ↦ a (m + s)) ↔ IsAsympStrictLogMonotonicSeq k a :=
  asympParity_shift_iff (fun _ _ _ ↦ isStrictLogConvexAt_shift_iff)
    (fun _ _ _ ↦ isStrictLogConcaveAt_shift_iff) k a s

/-- Shifting an asymptotically strictly $k$-log-monotonic sequence preserves
`IsAsympStrictLogMonotonicSeq`. -/
theorem IsAsympStrictLogMonotonicSeq.shift {k : ℕ} {a : ℕ → R}
    (h : IsAsympStrictLogMonotonicSeq k a) (s : ℕ) :
    IsAsympStrictLogMonotonicSeq k (fun m ↦ a (m + s)) :=
  (isAsympStrictLogMonotonicSeq_shift_iff s).mpr h

/-- Global strict $k$-log-monotonicity on a tail shift implies `IsAsympStrictLogMonotonicSeq`. -/
theorem IsAsympStrictLogMonotonicSeq.of_shift {k N : ℕ} {a : ℕ → R}
    (h : IsStrictLogMonotonicSeq k (fun m ↦ a (m + N))) : IsAsympStrictLogMonotonicSeq k a :=
  (isAsympStrictLogMonotonicSeq_shift_iff N).mp h.isAsympStrictLogMonotonicSeq

/-- A sequence is asymptotically strictly $k$-log-monotonic if and only if some tail shift is
globally strictly $k$-log-monotonic. -/
theorem isAsympStrictLogMonotonicSeq_iff_exists_shift {k : ℕ} {a : ℕ → R} :
    IsAsympStrictLogMonotonicSeq k a ↔
      ∃ N : ℕ, IsStrictLogMonotonicSeq k (fun m ↦ a (m + N)) :=
  asympParity_iff_exists_shift (fun _ _ _ ↦ isStrictLogConvexAt_shift_iff)
    (fun _ _ _ ↦ isStrictLogConcaveAt_shift_iff) k a

end LogMonotonicDefs

/-- Ratio-quotient criterion for asymptotic strict $k$-log-monotonicity: if $a_n \neq 0$
eventually and for every $r < k$, `seqRatioQuot (seqRatio^[r] a) n` is eventually $> 1$ (when
$r$ is even) or $< 1$ (when $r$ is odd), then `IsAsympStrictLogMonotonicSeq k a`. -/
theorem isAsympStrictLogMonotonicSeq_of_seqRatioQuot
    {F : Type*} [Semifield F] [LinearOrder F] [IsStrictOrderedRing F] [ExistsAddOfLE F]
    {k : ℕ} {a : ℕ → F} (hne : ∀ᶠ n in atTop, a n ≠ 0)
    (hquot : ∀ r < k,
      (Even r → ∀ᶠ n in atTop, 1 < seqRatioQuot (seqRatio^[r] a) n) ∧
      (Odd r → ∀ᶠ n in atTop, seqRatioQuot (seqRatio^[r] a) n < 1)) :
    IsAsympStrictLogMonotonicSeq k a := by
  intro r hr
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hne
  have hne_r : ∀ᶠ n in atTop, (seqRatio^[r] a) n ≠ 0 := eventually_atTop.mpr
    ⟨N0, fun n hn ↦ seqRatio_iterate_ne_zero fun j _ ↦ hN0 (n + j) (by omega)⟩
  refine ⟨fun hev ↦ ?_, fun hodd ↦ ?_⟩
  · filter_upwards [eventually_ge_atTop 1, hne_r, (hquot r hr).1 hev] with n h1 hne' hgt
    exact (one_lt_seqRatioQuot_iff_isStrictLogConvexAt_of_ne_zero h1 hne').mp hgt
  · filter_upwards [eventually_ge_atTop 1, hne_r, (hquot r hr).2 hodd] with n h1 hne' hlt
    exact (seqRatioQuot_lt_one_iff_isStrictLogConcaveAt_of_ne_zero h1 hne').mp hlt

/-! ### 3. Finite-Threshold Criterion for 3-Log-Monotonicity -/

private lemma ne_zero_triple_of_seqRatioQuot_pos
    {F : Type*} [Semifield F] [LinearOrder F] {a : ℕ → F} {n : ℕ}
    (h : 0 < seqRatioQuot a n) : a (n - 1) ≠ 0 ∧ a n ≠ 0 ∧ a (n + 1) ≠ 0 := by
  have hne : a (n - 1) * a (n + 1) / a n ^ 2 ≠ 0 := ne_of_gt h
  refine ⟨fun h0 ↦ hne (by simp [h0]), fun h0 ↦ hne (by simp [h0]), fun h0 ↦ hne (by simp [h0])⟩

/-- Explicit threshold criterion for strict $3$-log-monotonicity on a tail shift
$m \mapsto a_{m + N}$ from bounds on `seqRatioQuot a`. -/
theorem isStrictLogMonotonicSeq_three_of_seqRatioQuot_bounds
    {F : Type*} [Semifield F] [LinearOrder F] [IsStrictOrderedRing F] [ExistsAddOfLE F]
    {a : ℕ → F} {N₁ N : ℕ} (hN₁ : 1 ≤ N₁) (hN : N₁ ≤ N)
    (hpos : ∀ n ≥ N₁, 0 < seqRatioQuot a n)
    (hgt1 : ∀ n ≥ N + 1, 1 < seqRatioQuot a n)
    (hdec : ∀ n ≥ N + 1, seqRatioQuot a (n + 1) < seqRatioQuot a n)
    (hcvx : ∀ n ≥ N + 2,
      seqRatioQuot a n ^ 2 < seqRatioQuot a (n - 1) * seqRatioQuot a (n + 1)) :
    IsStrictLogMonotonicSeq 3 (fun m ↦ a (m + N)) := by
  let b : ℕ → F := fun m ↦ a (m + N)
  have hb_ne : ∀ m : ℕ, b m ≠ 0 := fun m ↦
    (ne_zero_triple_of_seqRatioQuot_pos (hpos (m + N) (by omega))).2.1
  intro r hr
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
  · refine ⟨fun _ m hm ↦ ?_, fun hodd ↦ absurd hodd (by decide)⟩
    simp only [Function.iterate_zero, id_eq]
    rw [← one_lt_seqRatioQuot_iff_isStrictLogConvexAt_of_ne_zero hm (hb_ne m),
      seqRatioQuot_shift a N hm]
    exact hgt1 (m + N) (by omega)
  · refine ⟨fun hev ↦ absurd hev (by decide), fun _ m hm ↦ ?_⟩
    simp only [Function.iterate_one]
    have hmn1 : 1 ≤ m + N := hN₁.trans (hN.trans (Nat.le_add_left N m))
    have h012 := ne_zero_triple_of_seqRatioQuot_pos (hpos (m + N) (by omega))
    have hrat_ne : seqRatio b m ≠ 0 := by
      simp only [seqRatio_apply, b, Nat.add_right_comm m 1 N]
      exact div_ne_zero h012.2.2 h012.2.1
    rw [← seqRatioQuot_lt_one_iff_isStrictLogConcaveAt_of_ne_zero hm hrat_ne,
      show seqRatio b = fun j ↦ seqRatio a (j + N) from funext fun j ↦ seqRatio_shift a N j,
      seqRatioQuot_shift (seqRatio a) N hm, seqRatioQuot_seqRatio hmn1 h012.1 h012.2.1 h012.2.2]
    exact (div_lt_one (hpos (m + N) (by omega))).mpr (hdec (m + N) (by omega))
  · refine ⟨fun _ m hm ↦ ?_, fun hodd ↦ absurd hodd (by decide)⟩
    have hm_sub : m - 1 + 1 = m := Nat.sub_add_cancel hm
    have heq0 : (seqRatio^[2] b) (m - 1) = seqRatioQuot a (m + N) := by
      rw [seqRatio_seqRatio_eq_seqRatioQuot, hm_sub, seqRatioQuot_shift a N hm]
    have heq1 : (seqRatio^[2] b) m = seqRatioQuot a (m + N + 1) := by
      rw [seqRatio_seqRatio_eq_seqRatioQuot, seqRatioQuot_shift a N (by omega : 1 ≤ m + 1),
        show m + 1 + N = m + N + 1 by omega]
    have heq2 : (seqRatio^[2] b) (m + 1) = seqRatioQuot a (m + N + 2) := by
      rw [seqRatio_seqRatio_eq_seqRatioQuot, seqRatioQuot_shift a N (by omega : 1 ≤ m + 2),
        show m + 2 + N = m + N + 2 by omega]
    rw [isStrictLogConvexAt_iff]
    refine ⟨hm, ?_⟩
    rw [heq0, heq1, heq2]
    simpa only [Nat.add_sub_cancel] using hcvx (m + N + 1) (by omega)

/-! ### 4. Discrete Laguerre Operators and Order-m Laguerre Inequalities -/

section LaguerreOperator

/-- Discrete Laguerre operator of order $m$ on a sequence $a : \mathbb{N} \to R$:
$L_m(a_n) = \frac{1}{2} \sum_{k=0}^{2m} (-1)^{k+m} \binom{2m}{k} a_{n+k} a_{n+2m-k}$. -/
@[expose] def laguerreSeqOp {R : Type*} [Field R] (m : ℕ) (a : ℕ → R) (n : ℕ) : R :=
  (2 : R)⁻¹ * ∑ k ∈ Finset.range (2 * m + 1),
    (-1 : R) ^ (k + m) * ((2 * m).choose k : R) * a (n + k) * a (n + (2 * m - k))

/-- Definitional equation for `laguerreSeqOp`. -/
lemma laguerreSeqOp_def {R : Type*} [Field R] (m : ℕ) (a : ℕ → R) (n : ℕ) :
    laguerreSeqOp m a n = (2 : R)⁻¹ * ∑ k ∈ Finset.range (2 * m + 1),
      (-1 : R) ^ (k + m) * ((2 * m).choose k : R) * a (n + k) * a (n + (2 * m - k)) := rfl

/-- Shifting a sequence commutes with `laguerreSeqOp`. -/
theorem laguerreSeqOp_shift {R : Type*} [Field R] (m : ℕ) (a : ℕ → R) (s n : ℕ) :
    laguerreSeqOp m (fun j ↦ a (j + s)) n = laguerreSeqOp m a (n + s) := by
  simp only [laguerreSeqOp_def, Nat.add_right_comm n _ s]

/-- Evaluation of `laguerreSeqOp` at order $m = 0$: $L_0(a_n) = \frac{1}{2} a_n^2$. -/
@[simp, grind =] theorem laguerreSeqOp_zero {R : Type*} [Field R] (a : ℕ → R) (n : ℕ) :
    laguerreSeqOp 0 a n = (2 : R)⁻¹ * a n ^ 2 := by
  simp [laguerreSeqOp_def, sq]

/-- Evaluation of `laguerreSeqOp` at order $m = 1$: $L_1(a_n) = a_{n + 1}^2 - a_n a_{n + 2}$. -/
@[simp, grind =]
theorem laguerreSeqOp_one {R : Type*} [Field R] [NeZero (2 : R)] (a : ℕ → R) (n : ℕ) :
    laguerreSeqOp 1 a n = a (n + 1) ^ 2 - a n * a (n + 2) := by
  rw [laguerreSeqOp_def]
  have hc : (2 * 1).choose 0 = 1 ∧ (2 * 1).choose 1 = 2 ∧ (2 * 1).choose 2 = 1 := by decide
  have hsum : ∑ k ∈ Finset.range (2 * 1 + 1),
      (-1 : R) ^ (k + 1) * ((2 * 1).choose k : R) * a (n + k) * a (n + (2 * 1 - k)) =
      2 * (a (n + 1) ^ 2 - a n * a (n + 2)) := by
    rw [show 2 * 1 + 1 = 3 by rfl, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [hc.1, hc.2.1, hc.2.2, Nat.cast_one, Nat.cast_ofNat, Nat.add_zero,
      show 2 * 1 - 0 = 2 by rfl, show 2 * 1 - 1 = 1 by rfl, show 2 * 1 - 2 = 0 by rfl]
    ring
  rw [hsum, inv_mul_cancel_left₀ two_ne_zero]

/-- Evaluation of `laguerreSeqOp` at order $m = 2$:
$L_2(a_n) = 3 a_{n + 2}^2 - 4 a_{n + 1} a_{n + 3} + a_n a_{n + 4}$. -/
@[simp, grind =]
theorem laguerreSeqOp_two {R : Type*} [Field R] [NeZero (2 : R)] (a : ℕ → R) (n : ℕ) :
    laguerreSeqOp 2 a n =
      3 * a (n + 2) ^ 2 - 4 * a (n + 1) * a (n + 3) + a n * a (n + 4) := by
  rw [laguerreSeqOp_def]
  have hc : (2 * 2).choose 0 = 1 ∧ (2 * 2).choose 1 = 4 ∧ (2 * 2).choose 2 = 6 ∧
      (2 * 2).choose 3 = 4 ∧ (2 * 2).choose 4 = 1 := by decide
  have hsum : ∑ k ∈ Finset.range (2 * 2 + 1),
      (-1 : R) ^ (k + 2) * ((2 * 2).choose k : R) * a (n + k) * a (n + (2 * 2 - k)) =
      2 * (3 * a (n + 2) ^ 2 - 4 * a (n + 1) * a (n + 3) + a n * a (n + 4)) := by
    rw [show 2 * 2 + 1 = 5 by rfl, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2, Nat.cast_one, Nat.cast_ofNat,
      Nat.add_zero, show 2 * 2 - 0 = 4 by rfl, show 2 * 2 - 1 = 3 by rfl,
      show 2 * 2 - 2 = 2 by rfl, show 2 * 2 - 3 = 1 by rfl, show 2 * 2 - 4 = 0 by rfl]
    ring
  rw [hsum, inv_mul_cancel_left₀ two_ne_zero]

/-- Normalized order-2 Laguerre operator identity:
$L_2(a_n) / a_{n + 2}^2 = u_{n + 1} u_{n + 2}^2 u_{n + 3} - 4 u_{n + 2} + 3$ when
$a_{n + 1}, a_{n + 2}, a_{n + 3}$ are nonzero. -/
theorem laguerreSeqOp_two_div_sq {R : Type*} [Field R] [NeZero (2 : R)] {a : ℕ → R} {n : ℕ}
    (h1 : a (n + 1) ≠ 0) (h2 : a (n + 2) ≠ 0) (h3 : a (n + 3) ≠ 0) :
    laguerreSeqOp 2 a n / a (n + 2) ^ 2 =
      seqRatioQuot a (n + 1) * seqRatioQuot a (n + 2) ^ 2 * seqRatioQuot a (n + 3) -
        4 * seqRatioQuot a (n + 2) + 3 := by
  rw [laguerreSeqOp_two]
  simp only [seqRatioQuot_apply, Nat.add_sub_cancel, show n + 2 - 1 = n + 1 by omega,
    show n + 3 - 1 = n + 2 by omega, show n + 1 + 1 = n + 2 by omega,
    show n + 2 + 1 = n + 3 by omega, show n + 3 + 1 = n + 4 by omega]
  field_simp; ring

end LaguerreOperator

private lemma asympLaguerre_shift_iff {R : Type*} [Field R] (P : R → Prop) (m : ℕ) (a : ℕ → R)
    (s : ℕ) : (∀ᶠ n in atTop, P (laguerreSeqOp m (fun j ↦ a (j + s)) n)) ↔
      ∀ᶠ n in atTop, P (laguerreSeqOp m a n) := by
  simp only [laguerreSeqOp_shift]
  exact eventually_atTop_shift_iff (P := fun n ↦ P (laguerreSeqOp m a n)) s

private lemma asympLaguerre_iff_exists_shift {R : Type*} [Field R]
    (P : R → Prop) (m : ℕ) (a : ℕ → R) :
    (∀ᶠ n in atTop, P (laguerreSeqOp m a n)) ↔
      ∃ N : ℕ, ∀ n : ℕ, P (laguerreSeqOp m (fun j ↦ a (j + N)) n) := by
  simp only [eventually_atTop, laguerreSeqOp_shift]
  exact ⟨fun ⟨N, hN⟩ ↦ ⟨N, fun n ↦ hN (n + N) (by omega)⟩,
    fun ⟨N, hN⟩ ↦ ⟨N, fun n hn ↦ by simpa [Nat.sub_add_cancel hn] using hN (n - N)⟩⟩

section LaguerrePredicates

variable {R : Type*} [Field R] [PartialOrder R]

/-- Sequence satisfies the Laguerre inequality of order $m$: $0 \le L_m(a_n)$ for all $n$. -/
@[expose] def IsLaguerreOrderSeq (m : ℕ) (a : ℕ → R) : Prop := ∀ n : ℕ, 0 ≤ laguerreSeqOp m a n

/-- Definitional equation for `IsLaguerreOrderSeq`. -/
lemma isLaguerreOrderSeq_def (m : ℕ) (a : ℕ → R) :
    IsLaguerreOrderSeq m a = (∀ n : ℕ, 0 ≤ laguerreSeqOp m a n) := rfl

@[grind =] lemma isLaguerreOrderSeq_iff {m : ℕ} {a : ℕ → R} :
    IsLaguerreOrderSeq m a ↔ ∀ n : ℕ, 0 ≤ laguerreSeqOp m a n := Iff.rfl

/-- Shifting preserves `IsLaguerreOrderSeq`. -/
theorem IsLaguerreOrderSeq.shift {m : ℕ} {a : ℕ → R} (h : IsLaguerreOrderSeq m a) (s : ℕ) :
    IsLaguerreOrderSeq m (fun j ↦ a (j + s)) := fun n ↦ by rw [laguerreSeqOp_shift]; exact h _

/-- Sequence satisfies the strict Laguerre inequality of order $m$: $0 < L_m(a_n)$ for all $n$. -/
@[expose] def IsStrictLaguerreOrderSeq (m : ℕ) (a : ℕ → R) : Prop :=
  ∀ n : ℕ, 0 < laguerreSeqOp m a n

/-- Definitional equation for `IsStrictLaguerreOrderSeq`. -/
lemma isStrictLaguerreOrderSeq_def (m : ℕ) (a : ℕ → R) :
    IsStrictLaguerreOrderSeq m a = (∀ n : ℕ, 0 < laguerreSeqOp m a n) := rfl

@[grind =] lemma isStrictLaguerreOrderSeq_iff {m : ℕ} {a : ℕ → R} :
    IsStrictLaguerreOrderSeq m a ↔ ∀ n : ℕ, 0 < laguerreSeqOp m a n := Iff.rfl

/-- Strict order-$m$ Laguerre inequality implies weak order-$m$ Laguerre inequality. -/
theorem IsStrictLaguerreOrderSeq.isLaguerreOrderSeq {m : ℕ} {a : ℕ → R}
    (h : IsStrictLaguerreOrderSeq m a) : IsLaguerreOrderSeq m a := fun n ↦ (h n).le

/-- Shifting preserves `IsStrictLaguerreOrderSeq`. -/
theorem IsStrictLaguerreOrderSeq.shift {m : ℕ} {a : ℕ → R} (h : IsStrictLaguerreOrderSeq m a)
    (s : ℕ) : IsStrictLaguerreOrderSeq m (fun j ↦ a (j + s)) :=
  fun n ↦ by rw [laguerreSeqOp_shift]; exact h _

/-- Asymptotic Laguerre inequality of order $m$: $0 \le L_m(a_n)$ eventually as $n \to \infty$. -/
@[expose] def IsAsympLaguerreOrderSeq (m : ℕ) (a : ℕ → R) : Prop :=
  ∀ᶠ n in atTop, 0 ≤ laguerreSeqOp m a n

/-- Definitional equation for `IsAsympLaguerreOrderSeq`. -/
lemma isAsympLaguerreOrderSeq_def (m : ℕ) (a : ℕ → R) :
    IsAsympLaguerreOrderSeq m a = (∀ᶠ n in atTop, 0 ≤ laguerreSeqOp m a n) := rfl

@[grind =] lemma isAsympLaguerreOrderSeq_iff {m : ℕ} {a : ℕ → R} :
    IsAsympLaguerreOrderSeq m a ↔ ∀ᶠ n in atTop, 0 ≤ laguerreSeqOp m a n := Iff.rfl

/-- Global order-$m$ Laguerre inequality implies the asymptotic version. -/
theorem IsLaguerreOrderSeq.isAsympLaguerreOrderSeq {m : ℕ} {a : ℕ → R}
    (h : IsLaguerreOrderSeq m a) : IsAsympLaguerreOrderSeq m a := Eventually.of_forall h

/-- Shifting preserves `IsAsympLaguerreOrderSeq` in both directions. -/
theorem isAsympLaguerreOrderSeq_shift_iff {m : ℕ} {a : ℕ → R} (s : ℕ) :
    IsAsympLaguerreOrderSeq m (fun j ↦ a (j + s)) ↔ IsAsympLaguerreOrderSeq m a :=
  asympLaguerre_shift_iff (fun x ↦ 0 ≤ x) m a s

/-- Shifting preserves `IsAsympLaguerreOrderSeq`. -/
theorem IsAsympLaguerreOrderSeq.shift {m : ℕ} {a : ℕ → R} (h : IsAsympLaguerreOrderSeq m a)
    (s : ℕ) : IsAsympLaguerreOrderSeq m (fun j ↦ a (j + s)) :=
  (isAsympLaguerreOrderSeq_shift_iff s).mpr h

/-- Global order-$m$ Laguerre inequality on a tail shift implies `IsAsympLaguerreOrderSeq`. -/
theorem IsAsympLaguerreOrderSeq.of_shift {m N : ℕ} {a : ℕ → R}
    (h : IsLaguerreOrderSeq m (fun j ↦ a (j + N))) : IsAsympLaguerreOrderSeq m a :=
  (isAsympLaguerreOrderSeq_shift_iff N).mp h.isAsympLaguerreOrderSeq

/-- Asymptotic order-$m$ Laguerre inequality holds iff some tail shift satisfies
`IsLaguerreOrderSeq m`. -/
theorem isAsympLaguerreOrderSeq_iff_exists_shift {m : ℕ} {a : ℕ → R} :
    IsAsympLaguerreOrderSeq m a ↔ ∃ N : ℕ, IsLaguerreOrderSeq m (fun j ↦ a (j + N)) :=
  asympLaguerre_iff_exists_shift (fun x ↦ 0 ≤ x) m a

/-- Asymptotic strict Laguerre inequality of order $m$: $0 < L_m(a_n)$ eventually. -/
@[expose] def IsAsympStrictLaguerreOrderSeq (m : ℕ) (a : ℕ → R) : Prop :=
  ∀ᶠ n in atTop, 0 < laguerreSeqOp m a n

/-- Definitional equation for `IsAsympStrictLaguerreOrderSeq`. -/
lemma isAsympStrictLaguerreOrderSeq_def (m : ℕ) (a : ℕ → R) :
    IsAsympStrictLaguerreOrderSeq m a = (∀ᶠ n in atTop, 0 < laguerreSeqOp m a n) := rfl

@[grind =] lemma isAsympStrictLaguerreOrderSeq_iff {m : ℕ} {a : ℕ → R} :
    IsAsympStrictLaguerreOrderSeq m a ↔ ∀ᶠ n in atTop, 0 < laguerreSeqOp m a n := Iff.rfl

/-- Asymptotic strict order-$m$ Laguerre inequality implies the non-strict version. -/
theorem IsAsympStrictLaguerreOrderSeq.isAsympLaguerreOrderSeq {m : ℕ} {a : ℕ → R}
    (h : IsAsympStrictLaguerreOrderSeq m a) : IsAsympLaguerreOrderSeq m a :=
  h.mono fun _ hn ↦ hn.le

/-- Global strict order-$m$ Laguerre inequality implies the asymptotic version. -/
theorem IsStrictLaguerreOrderSeq.isAsympStrictLaguerreOrderSeq {m : ℕ} {a : ℕ → R}
    (h : IsStrictLaguerreOrderSeq m a) : IsAsympStrictLaguerreOrderSeq m a := Eventually.of_forall h

/-- Shifting preserves `IsAsympStrictLaguerreOrderSeq` in both directions. -/
theorem isAsympStrictLaguerreOrderSeq_shift_iff {m : ℕ} {a : ℕ → R} (s : ℕ) :
    IsAsympStrictLaguerreOrderSeq m (fun j ↦ a (j + s)) ↔ IsAsympStrictLaguerreOrderSeq m a :=
  asympLaguerre_shift_iff (fun x ↦ 0 < x) m a s

/-- Shifting preserves `IsAsympStrictLaguerreOrderSeq`. -/
theorem IsAsympStrictLaguerreOrderSeq.shift {m : ℕ} {a : ℕ → R}
    (h : IsAsympStrictLaguerreOrderSeq m a) (s : ℕ) :
    IsAsympStrictLaguerreOrderSeq m (fun j ↦ a (j + s)) :=
  (isAsympStrictLaguerreOrderSeq_shift_iff s).mpr h

/-- Global strict order-$m$ Laguerre inequality on a tail shift implies
`IsAsympStrictLaguerreOrderSeq`. -/
theorem IsAsympStrictLaguerreOrderSeq.of_shift {m N : ℕ} {a : ℕ → R}
    (h : IsStrictLaguerreOrderSeq m (fun j ↦ a (j + N))) : IsAsympStrictLaguerreOrderSeq m a :=
  (isAsympStrictLaguerreOrderSeq_shift_iff N).mp h.isAsympStrictLaguerreOrderSeq

/-- Asymptotic strict order-$m$ Laguerre inequality holds iff some tail shift satisfies
`IsStrictLaguerreOrderSeq m`. -/
theorem isAsympStrictLaguerreOrderSeq_iff_exists_shift {m : ℕ} {a : ℕ → R} :
    IsAsympStrictLaguerreOrderSeq m a ↔
      ∃ N : ℕ, IsStrictLaguerreOrderSeq m (fun j ↦ a (j + N)) :=
  asympLaguerre_iff_exists_shift (fun x ↦ 0 < x) m a

end LaguerrePredicates

section LaguerreOrderedRing

/-- Order-1 Laguerre inequality coincides with global log-concavity `IsLogConcaveSeq`. -/
theorem isLaguerreOrderSeq_one_iff_isLogConcaveSeq
    {R : Type*} [Field R] [PartialOrder R] [IsStrictOrderedRing R] {a : ℕ → R} :
    IsLaguerreOrderSeq 1 a ↔ IsLogConcaveSeq a := by
  rw [isLaguerreOrderSeq_iff, isLogConcaveSeq_iff_succ]; simp only [laguerreSeqOp_one, sub_nonneg]

/-- Strict order-1 Laguerre inequality coincides with strict global log-concavity
`IsStrictLogConcaveSeq`. -/
theorem isStrictLaguerreOrderSeq_one_iff_isStrictLogConcaveSeq
    {R : Type*} [Field R] [PartialOrder R] [IsStrictOrderedRing R] {a : ℕ → R} :
    IsStrictLaguerreOrderSeq 1 a ↔ IsStrictLogConcaveSeq a := by
  rw [isStrictLaguerreOrderSeq_iff, isStrictLogConcaveSeq_iff_succ]
  simp only [laguerreSeqOp_one, sub_pos]

/-- Positivity of $L_2(a_n)$ expressed in terms of `seqRatioQuot` when
$a_{n + 1}, a_{n + 2}, a_{n + 3}$ are nonzero. -/
theorem laguerreSeqOp_two_pos_iff_seqRatioQuot
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {a : ℕ → F} {n : ℕ}
    (h1 : a (n + 1) ≠ 0) (h2 : a (n + 2) ≠ 0) (h3 : a (n + 3) ≠ 0) :
    0 < laguerreSeqOp 2 a n ↔
      0 < seqRatioQuot a (n + 1) * seqRatioQuot a (n + 2) ^ 2 * seqRatioQuot a (n + 3) -
        4 * seqRatioQuot a (n + 2) + 3 := by
  rw [← laguerreSeqOp_two_div_sq h1 h2 h3, div_pos_iff_of_pos_right (sq_pos_of_ne_zero h2)]

/-- Nonnegativity of $L_2(a_n)$ expressed in terms of `seqRatioQuot` when
$a_{n + 1}, a_{n + 2}, a_{n + 3}$ are nonzero. -/
theorem laguerreSeqOp_two_nonneg_iff_seqRatioQuot
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {a : ℕ → F} {n : ℕ}
    (h1 : a (n + 1) ≠ 0) (h2 : a (n + 2) ≠ 0) (h3 : a (n + 3) ≠ 0) :
    0 ≤ laguerreSeqOp 2 a n ↔
      0 ≤ seqRatioQuot a (n + 1) * seqRatioQuot a (n + 2) ^ 2 * seqRatioQuot a (n + 3) -
        4 * seqRatioQuot a (n + 2) + 3 := by
  rw [← laguerreSeqOp_two_div_sq h1 h2 h3, le_div_iff₀ (sq_pos_of_ne_zero h2), zero_mul]

end LaguerreOrderedRing

/-! ### 5. Concrete Positive and Negative Witnesses over ℝ -/

section Witnesses

/-- Forward ratio of `fun n ↦ (2 : ℝ) ^ n` is identically `2`. -/
theorem seqRatio_two_pow (n : ℕ) : seqRatio (fun k ↦ (2 : ℝ) ^ k) n = 2 := by
  simp only [seqRatio_apply, pow_succ]; field_simp

/-- Ratio quotient of `fun n ↦ (2 : ℝ) ^ n` equals `1` for every $n \ge 1$. -/
theorem seqRatioQuot_two_pow {n : ℕ} (hn : 1 ≤ n) :
    seqRatioQuot (fun k ↦ (2 : ℝ) ^ k) n = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [seqRatioQuot_apply, Nat.add_sub_cancel]; rw [pow_add, pow_add, sq]; field_simp

/-- The geometric sequence $n \mapsto 2^n$ is $k$-log-monotonic for every $k \in \mathbb{N}$ over
$\mathbb{R}$, while failing strict $1$-log-monotonicity. -/
private theorem two_pow_logMonotonic_witnesses (k : ℕ) :
    IsLogMonotonicSeq k (fun n ↦ (2 : ℝ) ^ n) ∧
      ¬ IsStrictLogMonotonicSeq 1 (fun n ↦ (2 : ℝ) ^ n) := by
  have h1 : seqRatio (fun n ↦ (2 : ℝ) ^ n) = fun _ ↦ (2 : ℝ) := funext seqRatio_two_pow
  have h2 : seqRatio (fun _ : ℕ ↦ (2 : ℝ)) = fun _ ↦ (1 : ℝ) := by ext n; simp [seqRatio_apply]
  have h3 : seqRatio (fun _ : ℕ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ) := by ext n; simp [seqRatio_apply]
  have hiter : ∀ s ≥ 2, seqRatio^[s] (fun n ↦ (2 : ℝ) ^ n) = fun _ ↦ (1 : ℝ) := by
    intro s hs; obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hs
    induction t with
    | zero =>
      simp only [Nat.zero_add, Function.iterate_succ_apply', Function.iterate_zero, id_eq, h1, h2]
    | succ t ih =>
      rw [show t + 1 + 2 = (t + 2) + 1 by omega, Function.iterate_succ_apply', ih (by omega), h3]
  refine ⟨fun r _ ↦ ?_, fun h ↦ ?_⟩
  · rcases r with _ | _ | r
    · refine ⟨fun _ _ hn ↦ ?_, fun hodd ↦ absurd hodd (by decide)⟩
      simpa only [Function.iterate_zero, id_eq, one_mul] using isLogConvexAt_geom (1 : ℝ) 2 hn
    · rw [Function.iterate_one, h1]
      exact ⟨fun _ ↦ isLogConvexSeq_const 2, fun _ ↦ isLogConcaveSeq_const 2⟩
    · rw [hiter (r + 2) (by omega)]
      exact ⟨fun _ ↦ isLogConvexSeq_const 1, fun _ ↦ isLogConcaveSeq_const 1⟩
  · have hm := (h 0 (by omega)).1 (by decide) 1 le_rfl
    simp only [Function.iterate_zero, id_eq] at hm
    have hnot := not_isStrictLogConvexAt_geom (1 : ℝ) 2 1
    simp only [one_mul] at hnot; exact hnot hm

/-- The geometric sequence $n \mapsto 2^n$ satisfies `IsLaguerreOrderSeq` at orders `1` and `2`
with vanishing operator values, while failing `IsStrictLaguerreOrderSeq 2`. -/
private theorem two_pow_laguerre_witnesses :
    IsLaguerreOrderSeq 1 (fun n ↦ (2 : ℝ) ^ n) ∧
      IsLaguerreOrderSeq 2 (fun n ↦ (2 : ℝ) ^ n) ∧
      ¬ IsStrictLaguerreOrderSeq 2 (fun n ↦ (2 : ℝ) ^ n) := by
  have h1 : ∀ n : ℕ, laguerreSeqOp 1 (fun k ↦ (2 : ℝ) ^ k) n = 0 := fun n ↦ by
    simp [laguerreSeqOp_one, pow_add]; ring
  have h2 : ∀ n : ℕ, laguerreSeqOp 2 (fun k ↦ (2 : ℝ) ^ k) n = 0 := fun n ↦ by
    simp [laguerreSeqOp_two, pow_add]; ring
  refine ⟨fun n ↦ (h1 n).ge, fun n ↦ (h2 n).ge, fun h ↦ ?_⟩
  have hpos := h 0; rw [h2 0] at hpos; exact lt_irrefl 0 hpos

/-- Forward ratio of `fun n ↦ (n.factorial : ℝ)` is `n + 1`. -/
theorem seqRatio_factorial (n : ℕ) : seqRatio (fun k ↦ (k.factorial : ℝ)) n = (n + 1 : ℝ) := by
  simp only [seqRatio_apply, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp

/-- Ratio quotient of `fun n ↦ (n.factorial : ℝ)` equals `(n + 1) / n` for $n \ge 1$. -/
theorem seqRatioQuot_factorial {n : ℕ} (hn : 1 ≤ n) :
    seqRatioQuot (fun k ↦ (k.factorial : ℝ)) n = ((n : ℝ) + 1) / n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [seqRatioQuot_apply, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
  field_simp

/-- The factorial sequence $n \mapsto n!$ is strictly $3$-log-monotonic (both globally and
asymptotically), satisfies strict order-2 Laguerre inequality, and fails order-1 Laguerre
inequality. -/
private theorem factorial_logMonotonic_laguerre_witnesses :
    IsStrictLogMonotonicSeq 3 (fun n ↦ (n.factorial : ℝ)) ∧
      IsAsympStrictLogMonotonicSeq 3 (fun n ↦ (n.factorial : ℝ)) ∧
      IsStrictLaguerreOrderSeq 2 (fun n ↦ (n.factorial : ℝ)) ∧
      ¬ IsLaguerreOrderSeq 1 (fun n ↦ (n.factorial : ℝ)) := by
  have h1 : IsStrictLogMonotonicSeq 3 (fun m ↦ ((m + 1).factorial : ℝ)) := by
    apply isStrictLogMonotonicSeq_three_of_seqRatioQuot_bounds (F := ℝ)
      (a := fun n ↦ (n.factorial : ℝ)) (N₁ := 1) (N := 1) le_rfl le_rfl
    · intro n hn; rw [seqRatioQuot_factorial hn]
      have _hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      positivity
    · intro n hn; rw [seqRatioQuot_factorial (by omega)]
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 1 ≤ n)
      rw [one_lt_div hn_pos]; linarith
    · intro n hn; rw [seqRatioQuot_factorial (by omega), seqRatioQuot_factorial (by omega)]
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 1 ≤ n)
      rw [div_lt_div_iff₀ (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)) hn0]; push_cast; nlinarith
    · intro n hn; rw [seqRatioQuot_factorial (by omega), seqRatioQuot_factorial (by omega),
        seqRatioQuot_factorial (by omega)]
      have hnm : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      have h0 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - 1)
      have h1' : (0 : ℝ) < n := by exact_mod_cast (by omega : 1 ≤ n)
      rw [div_pow, div_mul_div_comm, div_lt_div_iff₀ (pow_pos h1' 2)
        (mul_pos h0 (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))), hnm]
      push_cast; have hn_ge : (3 : ℝ) ≤ n := by exact_mod_cast (by omega : 3 ≤ n)
      nlinarith [sq_nonneg ((n : ℝ) - 3)]
  have hglobal : IsStrictLogMonotonicSeq 3 (fun n ↦ (n.factorial : ℝ)) := by
    intro r hr; rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
    · refine ⟨fun _ ↦ isStrictLogConvexSeq_iff_succ.mpr fun k ↦ ?_,
        fun hodd ↦ absurd hodd (by decide)⟩
      simp only [Function.iterate_zero, id_eq]
      exact_mod_cast isStrictLogConvexAt_succ_iff.mp
        (isStrictLogConvexAt_factorial (n := k + 1) (by omega))
    · refine ⟨fun hev ↦ absurd hev (by decide),
        fun _ ↦ isStrictLogConcaveSeq_iff_succ.mpr fun k ↦ ?_⟩
      simp only [Function.iterate_one, seqRatio_factorial]; push_cast; nlinarith
    · refine ⟨fun _ ↦ isStrictLogConvexSeq_iff_succ.mpr fun k ↦ ?_,
        fun hodd ↦ absurd hodd (by decide)⟩
      have hrat2 : ∀ m : ℕ, (seqRatio^[2] (fun n ↦ (n.factorial : ℝ))) m =
          ((m : ℝ) + 2) / (m + 1) := fun m ↦ by
        rw [seqRatio_seqRatio_eq_seqRatioQuot, seqRatioQuot_factorial (by omega)]; push_cast; ring
      rw [hrat2 k, hrat2 (k + 1), hrat2 (k + 2)]; push_cast
      rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring,
        show (k : ℝ) + 1 + 2 = (k : ℝ) + 3 by ring,
        show (k : ℝ) + 2 + 1 = (k : ℝ) + 3 by ring,
        show (k : ℝ) + 2 + 2 = (k : ℝ) + 4 by ring, div_pow, div_mul_div_comm,
        div_lt_div_iff₀ (pow_pos (by positivity : (0 : ℝ) < (k : ℝ) + 2) 2)
          (mul_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1) (by positivity))]
      nlinarith [sq_nonneg ((k : ℝ) + 2)]
  have hlag2 : IsStrictLaguerreOrderSeq 2 (fun n ↦ (n.factorial : ℝ)) := by
    intro n; rw [laguerreSeqOp_two]
    have hfac : ∀ k, ((n + (k + 1)).factorial : ℝ) =
        ((n + k + 1 : ℕ) : ℝ) * (n + k).factorial :=
      fun k ↦ by rw [← Nat.add_assoc, Nat.factorial_succ, Nat.cast_mul]
    have h1' := hfac 0; simp only [Nat.add_zero] at h1'
    have hid : 3 * ((n + 2).factorial : ℝ) ^ 2 - 4 * (n + 1).factorial * (n + 3).factorial +
        (n.factorial : ℝ) * (n + 4).factorial =
        6 * (n.factorial : ℝ) ^ 2 * ((n : ℝ) + 1) * ((n : ℝ) + 2) := by
      rw [hfac 3, hfac 2, hfac 1, h1']; push_cast; ring
    rw [hid]
    have _hnf_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    positivity
  refine ⟨hglobal, IsAsympStrictLogMonotonicSeq.of_shift h1, hlag2, fun hlag1 ↦ ?_⟩
  exact not_isLogConcaveSeq_factorial ((isLogConcaveSeq_natCast_iff (R := ℝ) Nat.factorial).mp
    (isLaguerreOrderSeq_one_iff_isLogConcaveSeq.mp hlag1))

/-- Alternating positive sequence $n \mapsto \text{if } \mathrm{Even}\, n \text{ then } 1
\text{ else } 2$ fails both $1$-log-monotonicity and the order-2 Laguerre inequality, both
globally and asymptotically. -/
private theorem alternating_not_logMonotonic_not_laguerre_witnesses :
    let a : ℕ → ℝ := fun n ↦ if Even n then 1 else 2
    ¬ IsLogMonotonicSeq 1 a ∧ ¬ IsAsympLogMonotonicSeq 1 a ∧
      ¬ IsLaguerreOrderSeq 2 a ∧ ¬ IsAsympLaguerreOrderSeq 2 a := by
  intro a
  have h_odd : ∀ k : ℕ, ¬ IsLogConvexAt a (2 * k + 1) := fun k hk ↦ by
    have hprev : a (2 * k + 1 - 1) = 1 := by simp [a, show 2 * k + 1 - 1 = 2 * k by omega]
    have hcur : a (2 * k + 1) = 2 := by
      simp [a, Nat.not_even_iff_odd.mpr (odd_two_mul_add_one k)]
    have hnext : a (2 * k + 1 + 1) = 1 := by
      simp [a, show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
    have hle := hk.2; rw [hprev, hcur, hnext] at hle; norm_num at hle
  have h_even_lag : ∀ k : ℕ, laguerreSeqOp 2 a (2 * k) = -12 := fun k ↦ by
    rw [laguerreSeqOp_two]
    have hev : ∀ j, a (2 * k + 2 * j) = 1 := fun j ↦ by
      simp [a, (even_two_mul k).add (even_two_mul j)]
    have hodd' : ∀ j, a (2 * k + (2 * j + 1)) = 2 := fun j ↦ by
      simp [a, Nat.not_even_iff_odd.mpr ((even_two_mul k).add_odd (odd_two_mul_add_one j))]
    have ha0 : a (2 * k) = 1 := by simpa using hev 0
    have ha1 : a (2 * k + 1) = 2 := by simpa using hodd' 0
    rw [ha0, ha1, hev 1, hodd' 1, hev 2]; norm_num
  refine ⟨fun h ↦ h_odd 0 ((h 0 (by omega)).1 (by decide) 1 le_rfl), fun h ↦ ?_,
    fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨N, hN⟩ := eventually_atTop.mp ((h 0 (by omega)).1 (by decide))
    exact h_odd N (hN (2 * N + 1) (by omega))
  · have h0 := h 0; rw [show (0 : ℕ) = 2 * 0 by rfl, h_even_lag 0] at h0; norm_num at h0
  · obtain ⟨N, hN⟩ := eventually_atTop.mp h
    have h2N := hN (2 * N) (by omega); rw [h_even_lag N] at h2N; norm_num at h2N

end Witnesses

end PaperLib.Combinatorics
