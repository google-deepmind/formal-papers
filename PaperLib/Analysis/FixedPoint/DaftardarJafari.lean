module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Algebraic Theory and Banach Contraction of the Daftardar–Jafari Decomposition

This module develops the core algebraic, topological, and Banach fixed-point theory of the
Daftardar–Jafari decomposition method (Daftardar-Gejji and Jafari, 2006) for general functional
equations $c = f + L(c) + N(c)$.

## Main declarations

- `PaperLib.DaftardarJafari.djmTerm`, `PaperLib.DaftardarJafari.djmNonlinTerm`,
  `PaperLib.DaftardarJafari.djmPartialSum`, `PaperLib.DaftardarJafari.djmPartialSumAdd`,
  `PaperLib.DaftardarJafari.djmThreeTerm`:
  the Daftardar–Jafari term sequence $c_m$, nonlinear increment sequence $G_m$, $k$-term partial
  sum $S_k = \sum_{i = 0}^{k - 1} c_i$, $n$-indexed partial sum
  $\Phi_n = \sum_{m = 0}^{n} c_m = S_{n + 1}$, and three-term approximation $S_3 = \Phi_2$,
  together with uniqueness from the defining recurrence
  (`PaperLib.DaftardarJafari.djmTerm_eq_of_rec`).
- `PaperLib.DaftardarJafari.sum_djmNonlinTerm`,
  `PaperLib.DaftardarJafari.djmPartialSum_succ_of_one_le`,
  `PaperLib.DaftardarJafari.djmPartialSum_sub_picard`,
  `PaperLib.DaftardarJafari.djmPartialSum_succ_eq_iterate`,
  `PaperLib.DaftardarJafari.djmThreeTerm_eq_picard`,
  `PaperLib.DaftardarJafari.djmTerm_zero_right`,
  `PaperLib.DaftardarJafari.djmTerm_eq_of_eqOn`,
  `PaperLib.DaftardarJafari.tendsto_djmTerm_zero_of_tendsto_djmPartialSum`,
  `PaperLib.DaftardarJafari.eq_add_of_tendsto_djmPartialSum`: exact nonlinear telescoping
  $\sum_{i = 0}^{n} G_i = N(S_{n + 1})$, additive-linear Picard reduction
  $S_{n + 1} = (u \mapsto f + L(u) + N(u))^{[n]}(f)$, residual identity
  $S_{n + 1} - (f + L(S_{n + 1}) + N(S_{n + 1})) = -c_{n + 1}$, invariant-set congruence,
  pure linear specialization $c_m = L^{[m]}(f)$ when $N = 0$, and Hausdorff topological continuity
  closure.
- `PaperLib.DaftardarJafari.norm_sub_djmThreeTerm_le_of_lipschitzOn`,
  `PaperLib.DaftardarJafari.norm_sub_djmThreeTerm_le`: quadratic three-term error estimate
  $\|c^* - S_3\| \le q^2 \|c^* - f\|$ when $L = 0$.
- `PaperLib.DaftardarJafari.existsUnique_fixedPoint_of_contractingWith`,
  `PaperLib.DaftardarJafari.dist_djmPartialSum_succ_fixedPoint_le`,
  `PaperLib.DaftardarJafari.hasSum_djmTerm_fixedPoint_of_contractingWith`,
  `PaperLib.DaftardarJafari.existsUnique_hasSum_djmTerm_of_contractingWith`,
  `PaperLib.DaftardarJafari.existsUnique_hasSum_djmTerm_of_opNorm_add_lipschitz_lt_one`,
  `PaperLib.DaftardarJafari.existsUnique_mem_hasSum_djmTerm_of_mapsTo`,
  `PaperLib.DaftardarJafari.existsUnique_mem_hasSum_djmTerm_of_opNorm_add_lipschitzOn_lt_one`:
  Banach contraction existence, uniqueness, unconditional summability
  `HasSum (djmTerm f L N) c*` and `HasSum (djmNonlinTerm f L N) (N c*)`, partial-sum
  convergence, term decay, and quantitative a priori metric and Banach-norm error bounds, both
  globally and on closed forward-invariant subsets.

## References

* Yogita Mahatekar, Pallavi S. Scindia, *A New family of methods for solving delay differential
  equations*, arXiv:2102.06925 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set
open scoped NNReal Topology

namespace PaperLib.DaftardarJafari

/-! ### 1. Daftardar–Jafari Decomposition Sequence and Truncated Partial Sums -/

section SequenceDefs

variable {E : Type*} [AddCommGroup E]

/-- The $m$-th Daftardar–Jafari decomposition term $c_m$ for the functional equation
$c = f + L(c) + N(c)$ on an additive commutative group $E$, defined recursively by $c_0 = f$,
$c_1 = L(c_0) + N(c_0)$, and
$c_{m + 2} = L(c_{m + 1}) + \bigl(N(\sum_{j = 0}^{m + 1} c_j) - N(\sum_{j = 0}^{m} c_j)\bigr)$. -/
@[expose] def djmTerm (f : E) (L N : E → E) : ℕ → E
  | 0 => f
  | 1 => L (djmTerm f L N 0) + N (djmTerm f L N 0)
  | m + 2 =>
    L (djmTerm f L N (m + 1)) +
      (N (∑ j ∈ (Finset.range (m + 2)).attach, djmTerm f L N j.val) -
        N (∑ j ∈ (Finset.range (m + 1)).attach, djmTerm f L N j.val))
termination_by k => k
decreasing_by
  all_goals
    try have hj := Finset.mem_range.mp j.property
    omega

/-- Initial-term identity $c_0 = f$ for `PaperLib.DaftardarJafari.djmTerm`. -/
@[simp, grind =]
theorem djmTerm_zero (f : E) (L N : E → E) :
    djmTerm f L N 0 = f := by
  rw [djmTerm]

/-- The $m$-th nonlinear Daftardar–Jafari increment $G_m$ associated with $c = f + L(c) + N(c)$,
given by $G_0 = N(c_0)$ and
$G_{m + 1} = N(\sum_{j = 0}^{m + 1} c_j) - N(\sum_{j = 0}^{m} c_j)$. -/
@[expose] def djmNonlinTerm (f : E) (L N : E → E) : ℕ → E
  | 0 => N (djmTerm f L N 0)
  | m + 1 =>
    N (∑ j ∈ Finset.range (m + 2), djmTerm f L N j) -
      N (∑ j ∈ Finset.range (m + 1), djmTerm f L N j)

/-- Case-split definitional equation for `PaperLib.DaftardarJafari.djmNonlinTerm`. -/
theorem djmNonlinTerm_def (f : E) (L N : E → E) (m : ℕ) :
    djmNonlinTerm f L N m =
      match m with
      | 0 => N (djmTerm f L N 0)
      | k + 1 =>
        N (∑ j ∈ Finset.range (k + 2), djmTerm f L N j) -
          N (∑ j ∈ Finset.range (k + 1), djmTerm f L N j) := by
  cases m <;> rfl

/-- Initial nonlinear increment expressed via $c_0$: $G_0 = N(c_0)$. -/
theorem djmNonlinTerm_zero_eq_apply_djmTerm (f : E) (L N : E → E) :
    djmNonlinTerm f L N 0 = N (djmTerm f L N 0) :=
  rfl

/-- Initial nonlinear increment $G_0 = N(f)$. -/
@[simp, grind =]
theorem djmNonlinTerm_zero (f : E) (L N : E → E) :
    djmNonlinTerm f L N 0 = N f := by
  rw [djmNonlinTerm, djmTerm_zero]

/-- Higher-order nonlinear increment formula
$G_{m + 1} = N(\sum_{j = 0}^{m + 1} c_j) - N(\sum_{j = 0}^{m} c_j)$. -/
@[simp, grind =]
theorem djmNonlinTerm_succ (f : E) (L N : E → E) (m : ℕ) :
    djmNonlinTerm f L N (m + 1) =
      N (∑ j ∈ Finset.range (m + 2), djmTerm f L N j) -
        N (∑ j ∈ Finset.range (m + 1), djmTerm f L N j) :=
  rfl

/-- Recursive step equation $c_{m + 1} = L(c_m) + G_m$ for `PaperLib.DaftardarJafari.djmTerm`. -/
@[simp, grind =]
theorem djmTerm_succ (f : E) (L N : E → E) (m : ℕ) :
    djmTerm f L N (m + 1) = L (djmTerm f L N m) + djmNonlinTerm f L N m := by
  cases m with
  | zero => simp [djmTerm]
  | succ k =>
    rw [djmTerm]
    simp only [Finset.sum_attach, djmNonlinTerm_succ]

/-- Case-split definitional characterization of `PaperLib.DaftardarJafari.djmTerm` in terms of
`PaperLib.DaftardarJafari.djmNonlinTerm`. -/
theorem djmTerm_def (f : E) (L N : E → E) (m : ℕ) :
    djmTerm f L N m =
      match m with
      | 0 => f
      | k + 1 => L (djmTerm f L N k) + djmNonlinTerm f L N k := by
  cases m with
  | zero => exact djmTerm_zero f L N
  | succ k => exact djmTerm_succ f L N k

/-- First-order term identity $c_1 = L(f) + N(f)$. -/
theorem djmTerm_one (f : E) (L N : E → E) :
    djmTerm f L N 1 = L f + N f := by
  simp

/-- The $k$-term Daftardar–Jafari partial sum $S_k = \sum_{i = 0}^{k - 1} c_i$. -/
@[expose] def djmPartialSum (f : E) (L N : E → E) (k : ℕ) : E :=
  ∑ i ∈ Finset.range k, djmTerm f L N i

/-- Definitional expansion of `PaperLib.DaftardarJafari.djmPartialSum`. -/
theorem djmPartialSum_def (f : E) (L N : E → E) (k : ℕ) :
    djmPartialSum f L N k = ∑ i ∈ Finset.range k, djmTerm f L N i :=
  rfl

/-- Empty-sum identity $S_0 = 0$. -/
@[simp, grind =]
theorem djmPartialSum_zero (f : E) (L N : E → E) :
    djmPartialSum f L N 0 = 0 :=
  Finset.sum_range_zero _

/-- Step identity $S_{k + 1} = S_k + c_k$ for `PaperLib.DaftardarJafari.djmPartialSum`. -/
@[simp, grind =]
theorem djmPartialSum_succ (f : E) (L N : E → E) (k : ℕ) :
    djmPartialSum f L N (k + 1) = djmPartialSum f L N k + djmTerm f L N k :=
  Finset.sum_range_succ _ k

/-- One-term partial sum identity $S_1 = f$. -/
theorem djmPartialSum_one (f : E) (L N : E → E) :
    djmPartialSum f L N 1 = f := by
  simp

/-- Consecutive partial-sum difference $S_{k + 1} - S_k = c_k$. -/
@[grind =]
theorem djmPartialSum_sub_djmPartialSum (f : E) (L N : E → E) (k : ℕ) :
    djmPartialSum f L N (k + 1) - djmPartialSum f L N k = djmTerm f L N k := by
  rw [djmPartialSum_succ, add_sub_cancel_left]

/-- The $n$-indexed Daftardar–Jafari partial sum $\Phi_n = \sum_{m = 0}^{n} c_m = S_{n + 1}$. -/
@[expose] def djmPartialSumAdd (f : E) (L N : E → E) (n : ℕ) : E :=
  ∑ m ∈ Finset.range (n + 1), djmTerm f L N m

/-- Definitional expansion of `PaperLib.DaftardarJafari.djmPartialSumAdd`. -/
theorem djmPartialSumAdd_def (f : E) (L N : E → E) (n : ℕ) :
    djmPartialSumAdd f L N n = ∑ m ∈ Finset.range (n + 1), djmTerm f L N m :=
  rfl

/-- Exact bridge $\Phi_n = S_{n + 1}$ between the two partial-sum indexing conventions. -/
theorem djmPartialSumAdd_eq_djmPartialSum_succ (f : E) (L N : E → E) (n : ℕ) :
    djmPartialSumAdd f L N n = djmPartialSum f L N (n + 1) :=
  rfl

/-- Zeroth $n$-indexed partial sum $\Phi_0 = f$. -/
@[simp, grind =]
theorem djmPartialSumAdd_zero (f : E) (L N : E → E) :
    djmPartialSumAdd f L N 0 = f := by
  simp [djmPartialSumAdd]

/-- Step identity $\Phi_{n + 1} = \Phi_n + c_{n + 1}$ for
`PaperLib.DaftardarJafari.djmPartialSumAdd`. -/
@[simp, grind =]
theorem djmPartialSumAdd_succ (f : E) (L N : E → E) (n : ℕ) :
    djmPartialSumAdd f L N (n + 1) = djmPartialSumAdd f L N n + djmTerm f L N (n + 1) :=
  Finset.sum_range_succ _ (n + 1)

/-- Consecutive difference $\Phi_{n + 1} - \Phi_n = c_{n + 1}$. -/
@[grind =]
theorem djmPartialSumAdd_sub_djmPartialSumAdd (f : E) (L N : E → E) (n : ℕ) :
    djmPartialSumAdd f L N (n + 1) - djmPartialSumAdd f L N n = djmTerm f L N (n + 1) := by
  rw [djmPartialSumAdd_succ, add_sub_cancel_left]

/-- Nonlinear increment $G_{m + 1}$ expressed via $k$-term partial sums:
$G_{m + 1} = N(S_{m + 2}) - N(S_{m + 1})$. -/
theorem djmNonlinTerm_succ_eq_sub_djmPartialSum (f : E) (L N : E → E) (m : ℕ) :
    djmNonlinTerm f L N (m + 1) =
      N (djmPartialSum f L N (m + 2)) - N (djmPartialSum f L N (m + 1)) :=
  rfl

/-- Nonlinear increment $G_{m + 1}$ expressed via $n$-indexed partial sums:
$G_{m + 1} = N(\Phi_{m + 1}) - N(\Phi_m)$. -/
theorem djmNonlinTerm_succ_eq_sub_djmPartialSumAdd (f : E) (L N : E → E) (m : ℕ) :
    djmNonlinTerm f L N (m + 1) =
      N (djmPartialSumAdd f L N (m + 1)) - N (djmPartialSumAdd f L N m) :=
  rfl

/-- Uniqueness of the Daftardar–Jafari sequence: any sequence $a : \mathbb{N} \to E$ satisfying
the defining DJM recurrence coincides termwise with `PaperLib.DaftardarJafari.djmTerm`. -/
theorem djmTerm_eq_of_rec {f : E} {L N : E → E} {a : ℕ → E}
    (ha0 : a 0 = f)
    (ha1 : a 1 = L (a 0) + N (a 0))
    (hasucc : ∀ m : ℕ, a (m + 2) = L (a (m + 1)) +
      (N (∑ j ∈ Finset.range (m + 2), a j) - N (∑ j ∈ Finset.range (m + 1), a j))) :
    ∀ m : ℕ, a m = djmTerm f L N m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => rw [ha0, djmTerm_zero]
    | 1 => rw [ha1, ha0, djmTerm_one]
    | m + 2 =>
      have hsum2 : ∑ j ∈ Finset.range (m + 2), a j =
          ∑ j ∈ Finset.range (m + 2), djmTerm f L N j :=
        Finset.sum_congr rfl fun j hj ↦ ih j (Finset.mem_range.mp hj)
      have hsum1 : ∑ j ∈ Finset.range (m + 1), a j =
          ∑ j ∈ Finset.range (m + 1), djmTerm f L N j :=
        Finset.sum_congr rfl fun j hj ↦ ih j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))
      rw [hasucc m, ih (m + 1) (Nat.lt_succ_self _), hsum2, hsum1, djmTerm_succ f L N (m + 1),
        djmNonlinTerm_succ]

/-- The three-term Daftardar–Jafari approximation $S_3 = \Phi_2 = c_0 + c_1 + c_2$. -/
@[expose] def djmThreeTerm (f : E) (L N : E → E) : E :=
  djmPartialSumAdd f L N 2

/-- Definitional bridge `djmThreeTerm f L N = djmPartialSumAdd f L N 2`. -/
theorem djmThreeTerm_def (f : E) (L N : E → E) :
    djmThreeTerm f L N = djmPartialSumAdd f L N 2 :=
  rfl

/-- Bridge `djmThreeTerm f L N = djmPartialSum f L N 3` to $k$-term partial-sum indexing. -/
theorem djmThreeTerm_eq_djmPartialSum (f : E) (L N : E → E) :
    djmThreeTerm f L N = djmPartialSum f L N 3 :=
  rfl

/-- Explicit three-term expansion $S_3 = c_0 + c_1 + c_2$. -/
theorem djmThreeTerm_eq_add (f : E) (L N : E → E) :
    djmThreeTerm f L N = djmTerm f L N 0 + djmTerm f L N 1 + djmTerm f L N 2 := by
  simp [djmThreeTerm, djmPartialSumAdd, Finset.sum_range_succ]

/-- Unconditional three-term evaluation at $L = 0$: $S_3 = f + N(f + N(f))$. -/
@[simp, grind =]
theorem djmThreeTerm_zero_left (f : E) (N : E → E) :
    djmThreeTerm f 0 N = f + N (f + N f) := by
  rw [djmThreeTerm_eq_add, djmTerm_zero, djmTerm_one, djmTerm_succ, djmTerm_one,
    djmNonlinTerm_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, djmTerm_zero, djmTerm_one]
  simp only [Pi.zero_apply, zero_add]
  abel

end SequenceDefs

/-! ### 2. Telescoping, Picard Reduction, Linear Specialization, and Continuity Closure -/

section TelescopingAndPicard

variable {E : Type*} [AddCommGroup E]

/-- **Nonlinear telescoping identity.** Without any additivity assumption on $L$ or $N$,
$\sum_{i = 0}^{n} G_i = N(S_{n + 1})$ for every $n \ge 0$. -/
theorem sum_djmNonlinTerm (f : E) (L N : E → E) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), djmNonlinTerm f L N i = N (djmPartialSum f L N (n + 1)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, djmNonlinTerm_succ_eq_sub_djmPartialSum, add_sub_cancel]

/-- Nonlinear telescoping identity in $\Phi_n$ indexing: $\sum_{i = 0}^{n} G_i = N(\Phi_n)$. -/
theorem sum_djmNonlinTerm_eq_djmPartialSumAdd (f : E) (L N : E → E) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), djmNonlinTerm f L N i = N (djmPartialSumAdd f L N n) :=
  sum_djmNonlinTerm f L N n

/-- Unconditional partial-sum decomposition before assuming additivity of $L$:
$S_{n + 2} = f + \sum_{i = 0}^{n} L(c_i) + N(S_{n + 1})$ for all $n \ge 0$. -/
theorem djmPartialSum_add_two_eq_add_sum (f : E) (L N : E → E) (n : ℕ) :
    djmPartialSum f L N (n + 2) =
      f + ∑ i ∈ Finset.range (n + 1), L (djmTerm f L N i) +
        N (djmPartialSum f L N (n + 1)) := by
  induction n with
  | zero =>
    simp [add_assoc]
  | succ k ih =>
    calc djmPartialSum f L N (k + 3)
        = djmPartialSum f L N (k + 2) +
            (L (djmTerm f L N (k + 1)) +
              (N (djmPartialSum f L N (k + 2)) - N (djmPartialSum f L N (k + 1)))) := by
          rw [djmPartialSum_succ, djmTerm_succ, djmNonlinTerm_succ_eq_sub_djmPartialSum]
      _ = (f + ∑ i ∈ Finset.range (k + 1), L (djmTerm f L N i) +
            N (djmPartialSum f L N (k + 1))) +
            (L (djmTerm f L N (k + 1)) +
              (N (djmPartialSum f L N (k + 2)) - N (djmPartialSum f L N (k + 1)))) := by
          nth_rw 1 [ih]
      _ = f + (∑ i ∈ Finset.range (k + 1), L (djmTerm f L N i) + L (djmTerm f L N (k + 1))) +
            N (djmPartialSum f L N (k + 2)) := by
          abel
      _ = f + ∑ i ∈ Finset.range (k + 2), L (djmTerm f L N i) +
            N (djmPartialSum f L N (k + 2)) := by
          rw [← Finset.sum_range_succ]

/-- An additive map between additive commutative groups preserves zero. -/
theorem map_zero_of_map_add {F G : Type*} [AddCommGroup F] [AddCommGroup G]
    {L : F → G} (hL : ∀ x y : F, L (x + y) = L x + L y) :
    L 0 = 0 := by
  have h := hL 0 0
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero (L 0)).symm)

/-- An additive map between additive commutative groups preserves subtraction. -/
theorem map_sub_of_map_add {F G : Type*} [AddCommGroup F] [AddCommGroup G]
    {L : F → G} (hL : ∀ x y : F, L (x + y) = L x + L y) (x y : F) :
    L (x - y) = L x - L y := by
  let L_hom : F →+ G := ⟨⟨L, map_zero_of_map_add hL⟩, hL⟩
  exact map_sub L_hom x y

/-- Additivity of $L$ commutes with finite DJM partial sums:
$\sum_{i = 0}^{k - 1} L(c_i) = L(S_k)$ for all $k \ge 0$. -/
theorem sum_apply_djmTerm_eq {f : E} {L N : E → E}
    (hL : ∀ x y : E, L (x + y) = L x + L y) (k : ℕ) :
    ∑ i ∈ Finset.range k, L (djmTerm f L N i) = L (djmPartialSum f L N k) := by
  let L_hom : E →+ E := ⟨⟨L, map_zero_of_map_add hL⟩, hL⟩
  exact (map_sum L_hom (djmTerm f L N) (Finset.range k)).symm

/-- Additivity of $L$ commutes with $(n + 1)$-term DJM partial sums:
$\sum_{i = 0}^{n} L(c_i) = L(S_{n + 1})$. -/
theorem sum_apply_djmTerm_succ_eq {f : E} {L N : E → E}
    (hL : ∀ x y : E, L (x + y) = L x + L y) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), L (djmTerm f L N i) = L (djmPartialSum f L N (n + 1)) :=
  sum_apply_djmTerm_eq hL (n + 1)

/-- When $L$ is additive, $S_{n + 2} = f + L(S_{n + 1}) + N(S_{n + 1})$ for all $n \ge 0$. -/
theorem djmPartialSum_add_two {f : E} {L N : E → E}
    (hL : ∀ x y : E, L (x + y) = L x + L y) (n : ℕ) :
    djmPartialSum f L N (n + 2) =
      f + L (djmPartialSum f L N (n + 1)) + N (djmPartialSum f L N (n + 1)) := by
  rw [djmPartialSum_add_two_eq_add_sum, sum_apply_djmTerm_succ_eq hL]

/-- **Picard step identity for $k$-term partial sums.** When $L$ is additive,
$S_{n + 1} = f + L(S_n) + N(S_n)$ for all $n \ge 1$. -/
theorem djmPartialSum_succ_of_one_le {f : E} {L N : E → E}
    (hL : ∀ x y : E, L (x + y) = L x + L y) {n : ℕ} (hn : 1 ≤ n) :
    djmPartialSum f L N (n + 1) =
      f + L (djmPartialSum f L N n) + N (djmPartialSum f L N n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact djmPartialSum_add_two hL m

/-- **Picard step identity for $n$-indexed partial sums.** When $L$ is additive,
$\Phi_{n + 1} = f + L(\Phi_n) + N(\Phi_n)$ for all $n \ge 0$. -/
theorem djmPartialSumAdd_succ_eq {f : E} {L N : E → E}
    (hL : ∀ x y : E, L (x + y) = L x + L y) (n : ℕ) :
    djmPartialSumAdd f L N (n + 1) =
      f + L (djmPartialSumAdd f L N n) + N (djmPartialSumAdd f L N n) :=
  djmPartialSum_add_two hL n

/-- **Fixed-point residual identity.** When $L$ is additive,
$S_{n + 1} - (f + L(S_{n + 1}) + N(S_{n + 1})) = -c_{n + 1}$ for all $n \ge 0$. -/
theorem djmPartialSum_sub_picard_eq_neg_djmTerm {f : E} {L N : E → E}
    (hL : ∀ x y : E, L (x + y) = L x + L y) (n : ℕ) :
    djmPartialSum f L N (n + 1) -
        (f + L (djmPartialSum f L N (n + 1)) + N (djmPartialSum f L N (n + 1))) =
      -djmTerm f L N (n + 1) := by
  rw [← djmPartialSum_add_two hL n, djmPartialSum_succ f L N (n + 1)]
  abel

/-- **Expanded fixed-point residual identity.** When $L$ is additive,
$S_{n + 1} - (f + L(S_{n + 1}) + N(S_{n + 1})) = -(L(c_n) + G_n)$ for all $n \ge 0$. -/
theorem djmPartialSum_sub_picard {f : E} {L N : E → E}
    (hL : ∀ x y : E, L (x + y) = L x + L y) (n : ℕ) :
    djmPartialSum f L N (n + 1) -
        (f + L (djmPartialSum f L N (n + 1)) + N (djmPartialSum f L N (n + 1))) =
      -(L (djmTerm f L N n) + djmNonlinTerm f L N n) := by
  rw [djmPartialSum_sub_picard_eq_neg_djmTerm hL n, djmTerm_succ]

/-- Residual identity in $\Phi_n$ indexing:
$\Phi_n - (f + L(\Phi_n) + N(\Phi_n)) = -c_{n + 1}$. -/
theorem djmPartialSumAdd_sub_picard_eq_neg_djmTerm {f : E} {L N : E → E}
    (hL : ∀ x y : E, L (x + y) = L x + L y) (n : ℕ) :
    djmPartialSumAdd f L N n -
        (f + L (djmPartialSumAdd f L N n) + N (djmPartialSumAdd f L N n)) =
      -djmTerm f L N (n + 1) :=
  djmPartialSum_sub_picard_eq_neg_djmTerm hL n

/-- **Exact Picard iterate coincidence.** When $L$ is additive, the $(n + 1)$-term DJM partial sum
$S_{n + 1}$ coincides with the $n$-th Picard iterate $(u \mapsto f + L(u) + N(u))^{[n]}(f)$. -/
theorem djmPartialSum_succ_eq_iterate {f : E} {L N : E → E}
    (hL : ∀ x y : E, L (x + y) = L x + L y) (n : ℕ) :
    djmPartialSum f L N (n + 1) = (fun u ↦ f + L u + N u)^[n] f := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [djmPartialSum_add_two hL k, ih, iterate_succ_apply']

/-- Exact Picard iterate coincidence in $\Phi_n$ indexing:
$\Phi_n = (u \mapsto f + L(u) + N(u))^{[n]}(f)$ for all $n \ge 0$. -/
theorem djmPartialSumAdd_eq_iterate {f : E} {L N : E → E}
    (hL : ∀ x y : E, L (x + y) = L x + L y) (n : ℕ) :
    djmPartialSumAdd f L N n = (fun u ↦ f + L u + N u)^[n] f :=
  djmPartialSum_succ_eq_iterate hL n

/-- In the pure linear case $N = 0$, every nonlinear increment vanishes: $G_m = 0$. -/
@[simp, grind =]
theorem djmNonlinTerm_zero_right (f : E) (L : E → E) (m : ℕ) :
    djmNonlinTerm f L 0 m = 0 := by
  cases m <;> simp

/-- **Pure linear specialization.** When $N = 0$, the $m$-th DJM term is the $m$-th operator
iterate $c_m = L^{[m]}(f)$. -/
@[simp, grind =]
theorem djmTerm_zero_right (f : E) (L : E → E) (m : ℕ) :
    djmTerm f L 0 m = L^[m] f := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [djmTerm_succ, djmNonlinTerm_zero_right, add_zero, ih, iterate_succ_apply']

/-- When $N = 0$, $S_k = \sum_{m = 0}^{k - 1} L^{[m]}(f)$ for all $k \ge 0$. -/
theorem djmPartialSum_zero_right (f : E) (L : E → E) (k : ℕ) :
    djmPartialSum f L 0 k = ∑ m ∈ Finset.range k, L^[m] f := by
  simp [djmPartialSum_def]

/-- When $N = 0$, $\Phi_n = S_{n + 1} = \sum_{m = 0}^{n} L^{[m]}(f)$ for all $n \ge 0$. -/
theorem djmPartialSumAdd_zero_right (f : E) (L : E → E) (n : ℕ) :
    djmPartialSumAdd f L 0 n = ∑ m ∈ Finset.range (n + 1), L^[m] f := by
  simp [djmPartialSumAdd_def]

/-- **Three-term Picard expansion.** When $L$ is additive,
$S_3 = \Phi_2 = f + L(f + L(f) + N(f)) + N(f + L(f) + N(f))$. -/
theorem djmThreeTerm_eq_picard {f : E} {L N : E → E}
    (hL : ∀ x y : E, L (x + y) = L x + L y) :
    djmThreeTerm f L N = f + L (f + L f + N f) + N (f + L f + N f) := by
  have h1 : djmPartialSumAdd f L N 1 = f + L f + N f := by
    rw [djmPartialSumAdd_succ, djmPartialSumAdd_zero, djmTerm_one, add_assoc]
  rw [djmThreeTerm_def, djmPartialSumAdd_succ_eq hL 1, h1]

/-- Forward invariance of DJM partial sums on a subset $D \subseteq E$ containing $f$ and closed
under $u \mapsto f + L(u) + N(u)$ when $L$ is additive. -/
theorem djmPartialSumAdd_mem_of_mapsTo {f : E} {L N : E → E} {D : Set E}
    (hf : f ∈ D) (hL : ∀ x y : E, L (x + y) = L x + L y)
    (hMaps : MapsTo (fun u ↦ f + L u + N u) D D) (n : ℕ) :
    djmPartialSumAdd f L N n ∈ D := by
  rw [djmPartialSumAdd_eq_iterate hL n]
  exact hMaps.iterate n hf

/-- Congruence of `PaperLib.DaftardarJafari.djmTerm` when `L` is additive, `D` is
forward-invariant for `u ↦ f + L u + N₁ u`, and `N₁` agrees with `N₂` on `D`. -/
theorem djmTerm_eq_of_eqOn {f : E} {L N₁ N₂ : E → E} {D : Set E}
    (hf : f ∈ D) (hL : ∀ x y : E, L (x + y) = L x + L y)
    (hMaps : MapsTo (fun u ↦ f + L u + N₁ u) D D) (hN : EqOn N₁ N₂ D) (m : ℕ) :
    djmTerm f L N₁ m = djmTerm f L N₂ m := by
  induction m using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp
    | 1 => simp [hN hf]
    | m + 2 =>
      have hsum2 : ∑ j ∈ Finset.range (m + 2), djmTerm f L N₁ j =
          ∑ j ∈ Finset.range (m + 2), djmTerm f L N₂ j :=
        Finset.sum_congr rfl fun j hj ↦ ih j (Finset.mem_range.mp hj)
      have hsum1 : ∑ j ∈ Finset.range (m + 1), djmTerm f L N₁ j =
          ∑ j ∈ Finset.range (m + 1), djmTerm f L N₂ j :=
        Finset.sum_congr rfl fun j hj ↦ ih j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))
      have hm2 : ∑ j ∈ Finset.range (m + 2), djmTerm f L N₁ j ∈ D :=
        djmPartialSumAdd_mem_of_mapsTo hf hL hMaps (m + 1)
      have hm1 : ∑ j ∈ Finset.range (m + 1), djmTerm f L N₁ j ∈ D :=
        djmPartialSumAdd_mem_of_mapsTo hf hL hMaps m
      rw [djmTerm_succ f L N₁ (m + 1), djmNonlinTerm_succ f L N₁ m,
        djmTerm_succ f L N₂ (m + 1), djmNonlinTerm_succ f L N₂ m,
        ih (m + 1) (Nat.lt_succ_self _), hN hm2, hN hm1, hsum2, hsum1]

/-- Congruence of `PaperLib.DaftardarJafari.djmPartialSum` under `EqOn N₁ N₂ D` on a
forward-invariant subset `D`. -/
theorem djmPartialSum_eq_of_eqOn {f : E} {L N₁ N₂ : E → E} {D : Set E}
    (hf : f ∈ D) (hL : ∀ x y : E, L (x + y) = L x + L y)
    (hMaps : MapsTo (fun u ↦ f + L u + N₁ u) D D) (hN : EqOn N₁ N₂ D) (k : ℕ) :
    djmPartialSum f L N₁ k = djmPartialSum f L N₂ k :=
  Finset.sum_congr rfl fun j _ ↦ djmTerm_eq_of_eqOn hf hL hMaps hN j

/-- Congruence of `PaperLib.DaftardarJafari.djmPartialSumAdd` under `EqOn N₁ N₂ D` on a
forward-invariant subset `D`. -/
theorem djmPartialSumAdd_eq_of_eqOn {f : E} {L N₁ N₂ : E → E} {D : Set E}
    (hf : f ∈ D) (hL : ∀ x y : E, L (x + y) = L x + L y)
    (hMaps : MapsTo (fun u ↦ f + L u + N₁ u) D D) (hN : EqOn N₁ N₂ D) (n : ℕ) :
    djmPartialSumAdd f L N₁ n = djmPartialSumAdd f L N₂ n :=
  djmPartialSum_eq_of_eqOn hf hL hMaps hN (n + 1)

/-- Congruence of `PaperLib.DaftardarJafari.djmNonlinTerm` under `EqOn N₁ N₂ D` on a
forward-invariant subset `D`. -/
theorem djmNonlinTerm_eq_of_eqOn {f : E} {L N₁ N₂ : E → E} {D : Set E}
    (hf : f ∈ D) (hL : ∀ x y : E, L (x + y) = L x + L y)
    (hMaps : MapsTo (fun u ↦ f + L u + N₁ u) D D) (hN : EqOn N₁ N₂ D) (m : ℕ) :
    djmNonlinTerm f L N₁ m = djmNonlinTerm f L N₂ m := by
  cases m with
  | zero => simp [hN hf]
  | succ k =>
    rw [djmNonlinTerm_succ_eq_sub_djmPartialSumAdd, djmNonlinTerm_succ_eq_sub_djmPartialSumAdd,
      ← djmPartialSumAdd_eq_of_eqOn hf hL hMaps hN (k + 1),
      ← djmPartialSumAdd_eq_of_eqOn hf hL hMaps hN k,
      hN (djmPartialSumAdd_mem_of_mapsTo hf hL hMaps (k + 1)),
      hN (djmPartialSumAdd_mem_of_mapsTo hf hL hMaps k)]

end TelescopingAndPicard

section ContinuityClosure

variable {E : Type*} [AddCommGroup E] [TopologicalSpace E]

/-- Convergence of $k$-term partial sums $S_k \to c$ is equivalent to convergence of $n$-indexed
partial sums $\Phi_n \to c$. -/
theorem tendsto_djmPartialSum_iff_tendsto_djmPartialSumAdd
    {f c : E} {L N : E → E} :
    Tendsto (djmPartialSum f L N) atTop (𝓝 c) ↔
      Tendsto (djmPartialSumAdd f L N) atTop (𝓝 c) :=
  (tendsto_add_atTop_iff_nat 1).symm

/-- **Term decay under partial-sum convergence.** In a topological additive group, if $S_n \to c$,
then $c_n \to 0$. -/
theorem tendsto_djmTerm_zero_of_tendsto_djmPartialSum [IsTopologicalAddGroup E]
    {f c : E} {L N : E → E}
    (hS : Tendsto (djmPartialSum f L N) atTop (𝓝 c)) :
    Tendsto (djmTerm f L N) atTop (𝓝 0) := by
  have hS1 : Tendsto (fun n ↦ djmPartialSum f L N (n + 1)) atTop (𝓝 c) :=
    (tendsto_add_atTop_iff_nat 1).mpr hS
  have hsub : Tendsto (fun n ↦ djmPartialSum f L N (n + 1) - djmPartialSum f L N n) atTop
      (𝓝 (c - c)) :=
    hS1.sub hS
  simpa only [djmPartialSum_sub_djmPartialSum, sub_self] using hsub

/-- **Topological continuity closure.** In a Hausdorff topological additive group $E$, if $L$ is
additive and continuous, $N$ is continuous, and $S_n \to c$, then $c = f + L(c) + N(c)$. -/
theorem eq_add_of_tendsto_djmPartialSum [IsTopologicalAddGroup E] [T2Space E]
    {f c : E} {L N : E → E}
    (hL : ∀ x y : E, L (x + y) = L x + L y)
    (hLc : Continuous L) (hNc : Continuous N)
    (hS : Tendsto (djmPartialSum f L N) atTop (𝓝 c)) :
    c = f + L c + N c := by
  have hS1 : Tendsto (fun n ↦ djmPartialSum f L N (n + 1)) atTop (𝓝 c) :=
    (tendsto_add_atTop_iff_nat 1).mpr hS
  have hS2 : Tendsto (fun n ↦ djmPartialSum f L N (n + 2)) atTop (𝓝 c) :=
    (tendsto_add_atTop_iff_nat 2).mpr hS
  have hRHS : Tendsto
      (fun n ↦ f + L (djmPartialSum f L N (n + 1)) + N (djmPartialSum f L N (n + 1)))
      atTop (𝓝 (f + L c + N c)) :=
    ((tendsto_const_nhds.add (hLc.tendsto c |>.comp hS1)).add (hNc.tendsto c |>.comp hS1))
  have heq : (fun n ↦ djmPartialSum f L N (n + 2)) =
      fun n ↦ f + L (djmPartialSum f L N (n + 1)) + N (djmPartialSum f L N (n + 1)) :=
    funext (djmPartialSum_add_two hL)
  exact tendsto_nhds_unique hS2 (heq ▸ hRHS)

/-- Unconditional-sum specialization of continuity closure: if `HasSum (djmTerm f L N) c` in a
Hausdorff topological additive group with continuous additive $L$ and continuous $N$, then
$c = f + L(c) + N(c)$. -/
theorem eq_add_of_hasSum_djmTerm [IsTopologicalAddGroup E] [T2Space E]
    {f c : E} {L N : E → E}
    (hL : ∀ x y : E, L (x + y) = L x + L y)
    (hLc : Continuous L) (hNc : Continuous N)
    (hc : HasSum (djmTerm f L N) c) :
    c = f + L c + N c :=
  eq_add_of_tendsto_djmPartialSum hL hLc hNc hc.tendsto_sum_nat

end ContinuityClosure

/-! ### 3. Quadratic Three-Term Error Bound -/

section ThreeTermError

variable {E : Type*} [SeminormedAddCommGroup E]

/-- **Localized quadratic three-term error bound.** If $c^* = f + N(c^*)$ ($L = 0$) and $N$
satisfies $\|N(x) - N(y)\| \le q \|x - y\|$ ($q \ge 0$) on a subset $D \subseteq E$ containing
$f$, $f + N(f)$, and $c^*$, then $\|c^* - S_3\| \le q^2 \|c^* - f\|$. -/
theorem norm_sub_djmThreeTerm_le_of_lipschitzOn
    {f cStar : E} {N : E → E} {D : Set E} {q : ℝ}
    (hq : 0 ≤ q) (hLip : ∀ x ∈ D, ∀ y ∈ D, ‖N x - N y‖ ≤ q * ‖x - y‖)
    (hf : f ∈ D) (hf1 : f + N f ∈ D) (hc : cStar ∈ D) (hFix : cStar = f + N cStar) :
    ‖cStar - djmThreeTerm f 0 N‖ ≤ q ^ 2 * ‖cStar - f‖ := by
  rw [djmThreeTerm_zero_left]
  have h1 : cStar - (f + N (f + N f)) = N cStar - N (f + N f) := by
    nth_rw 1 [hFix]
    abel
  have h2 : cStar - (f + N f) = N cStar - N f := by
    nth_rw 1 [hFix]
    abel
  calc
    ‖cStar - (f + N (f + N f))‖ = ‖N cStar - N (f + N f)‖ := by rw [h1]
    _ ≤ q * ‖cStar - (f + N f)‖ := hLip cStar hc (f + N f) hf1
    _ = q * ‖N cStar - N f‖ := by rw [h2]
    _ ≤ q * (q * ‖cStar - f‖) := mul_le_mul_of_nonneg_left (hLip cStar hc f hf) hq
    _ = q ^ 2 * ‖cStar - f‖ := by ring

/-- **Global quadratic three-term error bound.** If $c^* = f + N(c^*)$ and
$\|N(x) - N(y)\| \le q \|x - y\|$ globally with $q \ge 0$, then
$\|c^* - S_3\| \le q^2 \|c^* - f\|$. -/
theorem norm_sub_djmThreeTerm_le
    {f cStar : E} {N : E → E} {q : ℝ}
    (hq : 0 ≤ q) (hLip : ∀ x y, ‖N x - N y‖ ≤ q * ‖x - y‖)
    (hFix : cStar = f + N cStar) :
    ‖cStar - djmThreeTerm f 0 N‖ ≤ q ^ 2 * ‖cStar - f‖ :=
  norm_sub_djmThreeTerm_le_of_lipschitzOn (D := Set.univ) hq (fun x _ y _ ↦ hLip x y)
    (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) hFix

/-- `LipschitzWith` specialization of `PaperLib.DaftardarJafari.norm_sub_djmThreeTerm_le`. -/
theorem norm_sub_djmThreeTerm_le_of_lipschitzWith
    {f cStar : E} {N : E → E} {q : ℝ≥0}
    (hLip : LipschitzWith q N) (hFix : cStar = f + N cStar) :
    ‖cStar - djmThreeTerm f 0 N‖ ≤ (q : ℝ) ^ 2 * ‖cStar - f‖ :=
  norm_sub_djmThreeTerm_le q.coe_nonneg
    (fun x y ↦ by simpa [dist_eq_norm] using hLip.dist_le_mul x y) hFix

/-- `LipschitzOnWith` specialization of
`PaperLib.DaftardarJafari.norm_sub_djmThreeTerm_le_of_lipschitzOn`. -/
theorem norm_sub_djmThreeTerm_le_of_lipschitzOnWith
    {f cStar : E} {N : E → E} {D : Set E} {q : ℝ≥0}
    (hLip : LipschitzOnWith q N D) (hf : f ∈ D) (hf1 : f + N f ∈ D) (hc : cStar ∈ D)
    (hFix : cStar = f + N cStar) :
    ‖cStar - djmThreeTerm f 0 N‖ ≤ (q : ℝ) ^ 2 * ‖cStar - f‖ :=
  norm_sub_djmThreeTerm_le_of_lipschitzOn q.coe_nonneg
    (fun x hx y hy ↦ by simpa [dist_eq_norm] using hLip.dist_le_mul x hx y hy) hf hf1 hc hFix

end ThreeTermError

/-! ### 4. Banach Fixed-Point Convergence and Quantitative Error Bounds -/

section MetricContraction

variable {E : Type*} [AddCommGroup E] [MetricSpace E] [CompleteSpace E]

/-- Existence and uniqueness of a solution $c^* = f + L(c^*) + N(c^*)$ on a complete metric
additive group when $u \mapsto f + L(u) + N(u)$ is $\kappa$-contractive ($\kappa < 1$). -/
theorem existsUnique_fixedPoint_of_contractingWith
    {f : E} {L N : E → E} {κ : ℝ≥0}
    (hT : ContractingWith κ (fun u ↦ f + L u + N u)) :
    ∃! cStar : E, cStar = f + L cStar + N cStar := by
  refine ⟨hT.fixedPoint (fun u ↦ f + L u + N u),
    hT.fixedPoint_isFixedPt.symm, fun u hu ↦ ?_⟩
  exact hT.fixedPoint_unique (show IsFixedPt (fun v ↦ f + L v + N v) u from hu.symm)

/-- Convergence of the $n$-indexed DJM partial sums $\Phi_n$ to the Banach fixed point on a
complete metric additive group when $L$ is additive. -/
theorem tendsto_djmPartialSumAdd_fixedPoint
    {f : E} {L N : E → E} {κ : ℝ≥0}
    (hL : ∀ x y : E, L (x + y) = L x + L y)
    (hT : ContractingWith κ (fun u ↦ f + L u + N u)) :
    Tendsto (djmPartialSumAdd f L N) atTop (𝓝 (hT.fixedPoint (fun u ↦ f + L u + N u))) := by
  simpa only [← djmPartialSumAdd_eq_iterate hL] using hT.tendsto_iterate_fixedPoint f

/-- Convergence of the $k$-term DJM partial sums $S_k$ to the Banach fixed point on a complete
metric additive group when $L$ is additive. -/
theorem tendsto_djmPartialSum_fixedPoint
    {f : E} {L N : E → E} {κ : ℝ≥0}
    (hL : ∀ x y : E, L (x + y) = L x + L y)
    (hT : ContractingWith κ (fun u ↦ f + L u + N u)) :
    Tendsto (djmPartialSum f L N) atTop (𝓝 (hT.fixedPoint (fun u ↦ f + L u + N u))) :=
  tendsto_djmPartialSum_iff_tendsto_djmPartialSumAdd.mpr
    (tendsto_djmPartialSumAdd_fixedPoint hL hT)

/-- **Quantitative a priori metric error bound** for $(n + 1)$-term DJM partial sums:
$\mathrm{dist}(S_{n + 1}, c^*) \le \frac{\kappa^n}{1 - \kappa} \mathrm{dist}(f, T(f))$. -/
theorem dist_djmPartialSum_succ_fixedPoint_le
    {f : E} {L N : E → E} {κ : ℝ≥0}
    (hL : ∀ x y : E, L (x + y) = L x + L y)
    (hT : ContractingWith κ (fun u ↦ f + L u + N u)) (n : ℕ) :
    dist (djmPartialSum f L N (n + 1)) (hT.fixedPoint (fun u ↦ f + L u + N u)) ≤
      (κ : ℝ) ^ n / (1 - (κ : ℝ)) * dist f (f + L f + N f) := by
  rw [djmPartialSum_succ_eq_iterate hL n]
  exact (hT.apriori_dist_iterate_fixedPoint_le f n).trans_eq (by ring)

/-- Quantitative a priori metric error bound in $\Phi_n$ indexing. -/
theorem dist_djmPartialSumAdd_fixedPoint_le
    {f : E} {L N : E → E} {κ : ℝ≥0}
    (hL : ∀ x y : E, L (x + y) = L x + L y)
    (hT : ContractingWith κ (fun u ↦ f + L u + N u)) (n : ℕ) :
    dist (djmPartialSumAdd f L N n) (hT.fixedPoint (fun u ↦ f + L u + N u)) ≤
      (κ : ℝ) ^ n / (1 - (κ : ℝ)) * dist f (f + L f + N f) :=
  dist_djmPartialSum_succ_fixedPoint_le hL hT n

/-- Residual/term decay $c_n \to 0$ on a complete metric topological additive group under Banach
contraction. -/
theorem tendsto_djmTerm_zero_of_contractingWith [IsTopologicalAddGroup E]
    {f : E} {L N : E → E} {κ : ℝ≥0}
    (hL : ∀ x y : E, L (x + y) = L x + L y)
    (hT : ContractingWith κ (fun u ↦ f + L u + N u)) :
    Tendsto (djmTerm f L N) atTop (𝓝 0) :=
  tendsto_djmTerm_zero_of_tendsto_djmPartialSum (tendsto_djmPartialSum_fixedPoint hL hT)

end MetricContraction

section BanachContraction

variable {E : Type*} [NormedAddCommGroup E]

/-- Geometric decay bound $\|c_{n + 1}\| \le \kappa^n \|L(f) + N(f)\|$ on individual DJM terms in
a normed additive group. -/
theorem norm_djmTerm_succ_le_of_contractingWith
    {f : E} {L N : E → E} {κ : ℝ≥0}
    (hL : ∀ x y : E, L (x + y) = L x + L y)
    (hT : ContractingWith κ (fun u ↦ f + L u + N u)) (n : ℕ) :
    ‖djmTerm f L N (n + 1)‖ ≤ (κ : ℝ) ^ n * ‖L f + N f‖ := by
  have hdist : dist f (f + L f + N f) = ‖L f + N f‖ := by
    rw [dist_comm, dist_eq_norm, add_assoc, add_sub_cancel_left]
  calc ‖djmTerm f L N (n + 1)‖
      = ‖djmPartialSum f L N (n + 2) - djmPartialSum f L N (n + 1)‖ := by
        rw [djmPartialSum_sub_djmPartialSum]
    _ = dist ((fun u ↦ f + L u + N u)^[n] f) ((fun u ↦ f + L u + N u)^[n + 1] f) := by
        rw [← djmPartialSum_succ_eq_iterate hL n, ← djmPartialSum_succ_eq_iterate hL (n + 1),
          dist_comm, dist_eq_norm]
    _ ≤ dist f (f + L f + N f) * (κ : ℝ) ^ n :=
        hT.toLipschitzWith.dist_iterate_succ_le_geometric f n
    _ = (κ : ℝ) ^ n * ‖L f + N f‖ := by
        rw [hdist, mul_comm]

/-- Absolute (norm) summability $\sum_{m = 0}^{\infty} \|c_m\| < \infty$ of the DJM series under
$\kappa$-contraction. -/
theorem summable_norm_djmTerm_of_contractingWith
    {f : E} {L N : E → E} {κ : ℝ≥0}
    (hL : ∀ x y : E, L (x + y) = L x + L y)
    (hT : ContractingWith κ (fun u ↦ f + L u + N u)) :
    Summable (fun m ↦ ‖djmTerm f L N m‖) := by
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (norm_djmTerm_succ_le_of_contractingWith hL hT) ?_
  exact (summable_geometric_of_lt_one κ.coe_nonneg hT.1).mul_right ‖L f + N f‖

/-- Unconditional summability `HasSum (djmTerm f L N) c*` of the DJM series to the unique Banach
fixed point $c^*$. -/
theorem hasSum_djmTerm_fixedPoint_of_contractingWith [CompleteSpace E]
    {f : E} {L N : E → E} {κ : ℝ≥0}
    (hL : ∀ x y : E, L (x + y) = L x + L y)
    (hT : ContractingWith κ (fun u ↦ f + L u + N u)) :
    HasSum (djmTerm f L N) (hT.fixedPoint (fun u ↦ f + L u + N u)) := by
  have hsum : Summable (djmTerm f L N) :=
    (summable_norm_djmTerm_of_contractingWith hL hT).of_norm
  have hlim : Tendsto (djmPartialSum f L N) atTop (𝓝 (∑' m, djmTerm f L N m)) :=
    hsum.hasSum.tendsto_sum_nat
  have heq : ∑' m, djmTerm f L N m = hT.fixedPoint (fun u ↦ f + L u + N u) :=
    tendsto_nhds_unique hlim (tendsto_djmPartialSum_fixedPoint hL hT)
  exact heq ▸ hsum.hasSum

/-- **Quantitative Banach-norm a priori error bound:**
$\|S_{n + 1} - c^*\| \le \frac{\kappa^n}{1 - \kappa} \|L(f) + N(f)\|$ for all $n \ge 0$. -/
theorem norm_djmPartialSum_succ_sub_fixedPoint_le [CompleteSpace E]
    {f : E} {L N : E → E} {κ : ℝ≥0}
    (hL : ∀ x y : E, L (x + y) = L x + L y)
    (hT : ContractingWith κ (fun u ↦ f + L u + N u)) (n : ℕ) :
    ‖djmPartialSum f L N (n + 1) - hT.fixedPoint (fun u ↦ f + L u + N u)‖ ≤
      (κ : ℝ) ^ n / (1 - (κ : ℝ)) * ‖L f + N f‖ := by
  have hdist : dist f (f + L f + N f) = ‖L f + N f‖ := by
    rw [dist_comm, dist_eq_norm, add_assoc, add_sub_cancel_left]
  rw [← dist_eq_norm, ← hdist]
  exact dist_djmPartialSum_succ_fixedPoint_le hL hT n

/-- **Banach contraction theorem for the Daftardar–Jafari decomposition.** On a complete normed
additive commutative group $E$, if $L$ is additive and $u \mapsto f + L(u) + N(u)$ is
$\kappa$-contractive ($\kappa < 1$), there exists a unique fixed point $c^* \in E$ to which the
DJM series converges unconditionally with geometric truncation bounds and $c_n \to 0$. -/
theorem existsUnique_hasSum_djmTerm_of_contractingWith [CompleteSpace E]
    {f : E} {L N : E → E} {κ : ℝ≥0}
    (hL : ∀ x y : E, L (x + y) = L x + L y)
    (hT : ContractingWith κ (fun u ↦ f + L u + N u)) :
    ∃ cStar : E,
      cStar = f + L cStar + N cStar ∧
      (∀ u : E, u = f + L u + N u → u = cStar) ∧
      Tendsto (djmPartialSum f L N) atTop (𝓝 cStar) ∧
      HasSum (djmTerm f L N) cStar ∧
      Tendsto (djmTerm f L N) atTop (𝓝 0) ∧
      ∀ n : ℕ, ‖djmPartialSum f L N (n + 1) - cStar‖ ≤
        (κ : ℝ) ^ n / (1 - (κ : ℝ)) * ‖L f + N f‖ := by
  refine ⟨hT.fixedPoint (fun u ↦ f + L u + N u), hT.fixedPoint_isFixedPt.symm,
    fun u hu ↦ hT.fixedPoint_unique (show IsFixedPt _ u from hu.symm),
    tendsto_djmPartialSum_fixedPoint hL hT,
    hasSum_djmTerm_fixedPoint_of_contractingWith hL hT,
    tendsto_djmTerm_zero_of_contractingWith hL hT,
    norm_djmPartialSum_succ_sub_fixedPoint_le hL hT⟩

/-- **Localized Banach contraction on closed forward-invariant subsets.** If $D \subseteq E$ is
closed with $f \in D$, $L$ is additive on $E$, $T(u) = f + L(u) + N(u)$ maps $D$ into $D$, and
$T|_D$ is $\kappa$-contractive ($\kappa < 1$), then $\Phi_n = S_{n + 1} \in D$ for all $n \ge 0$,
and the DJM series converges unconditionally to the unique solution $c^* \in D$ with geometric
truncation bounds. -/
theorem existsUnique_mem_hasSum_djmTerm_of_mapsTo [CompleteSpace E]
    {f : E} {L N : E → E} {D : Set E} {κ : ℝ≥0}
    (hD : IsClosed D) (hfD : f ∈ D)
    (hL : ∀ x y : E, L (x + y) = L x + L y)
    (hsT : MapsTo (fun u ↦ f + L u + N u) D D)
    (hT : ContractingWith κ (hsT.restrict (fun u ↦ f + L u + N u) D D)) :
    (∀ n : ℕ, djmPartialSumAdd f L N n ∈ D) ∧
    ∃ cStar ∈ D,
      cStar = f + L cStar + N cStar ∧
      (∀ u ∈ D, u = f + L u + N u → u = cStar) ∧
      Tendsto (djmPartialSum f L N) atTop (𝓝 cStar) ∧
      HasSum (djmTerm f L N) cStar ∧
      Tendsto (djmTerm f L N) atTop (𝓝 0) ∧
      ∀ n : ℕ, ‖djmPartialSum f L N (n + 1) - cStar‖ ≤
        (κ : ℝ) ^ n / (1 - (κ : ℝ)) * ‖L f + N f‖ := by
  let T : E → E := fun u ↦ f + L u + N u
  have hmem : ∀ n : ℕ, djmPartialSumAdd f L N n ∈ D := by
    intro n
    rw [djmPartialSumAdd_eq_iterate hL n]
    exact hsT.iterate n hfD
  have hcompD : CompleteSpace D := hD.isComplete.completeSpace_coe
  let x₀ : D := ⟨f, hfD⟩
  have hneD : Nonempty D := ⟨x₀⟩
  let yStar : D := hT.fixedPoint (hsT.restrict T D D)
  let cStar : E := yStar.val
  have hcD : cStar ∈ D := yStar.property
  have hcFix : cStar = f + L cStar + N cStar :=
    (congrArg Subtype.val hT.fixedPoint_isFixedPt).symm
  have huniq : ∀ u ∈ D, u = f + L u + N u → u = cStar := by
    intro u huD huEq
    have huFix : IsFixedPt (hsT.restrict T D D) ⟨u, huD⟩ := Subtype.ext huEq.symm
    exact congrArg Subtype.val (hT.fixedPoint_unique huFix)
  have hdist0 : dist x₀ (hsT.restrict T D D x₀) = ‖L f + N f‖ := by
    change dist f (f + L f + N f) = ‖L f + N f‖
    rw [dist_comm, dist_eq_norm, add_assoc, add_sub_cancel_left]
  have hval_iter :
      ∀ n : ℕ, ((hsT.restrict T D D)^[n] x₀ : E) = djmPartialSum f L N (n + 1) := by
    intro n
    rw [MapsTo.coe_iterate_restrict, djmPartialSum_succ_eq_iterate hL n]
  have hTendstoAdd : Tendsto (djmPartialSumAdd f L N) atTop (𝓝 cStar) := by
    have hsub := (continuous_subtypeVal.tendsto yStar).comp (hT.tendsto_iterate_fixedPoint x₀)
    exact hsub.congr fun n ↦ hval_iter n
  have hTendsto : Tendsto (djmPartialSum f L N) atTop (𝓝 cStar) :=
    tendsto_djmPartialSum_iff_tendsto_djmPartialSumAdd.mpr hTendstoAdd
  have hterm_le :
      ∀ n : ℕ, ‖djmTerm f L N (n + 1)‖ ≤ (κ : ℝ) ^ n * ‖L f + N f‖ := by
    intro n
    have hstep_eq : ‖djmPartialSum f L N (n + 2) - djmPartialSum f L N (n + 1)‖ =
        dist ((hsT.restrict T D D)^[n] x₀) ((hsT.restrict T D D)^[n + 1] x₀) := by
      rw [Subtype.dist_eq, hval_iter n, hval_iter (n + 1), dist_comm, dist_eq_norm]
    calc ‖djmTerm f L N (n + 1)‖
        = ‖djmPartialSum f L N (n + 2) - djmPartialSum f L N (n + 1)‖ := by
          rw [djmPartialSum_sub_djmPartialSum]
      _ = dist ((hsT.restrict T D D)^[n] x₀) ((hsT.restrict T D D)^[n + 1] x₀) := hstep_eq
      _ ≤ dist x₀ (hsT.restrict T D D x₀) * (κ : ℝ) ^ n :=
          hT.toLipschitzWith.dist_iterate_succ_le_geometric x₀ n
      _ = (κ : ℝ) ^ n * ‖L f + N f‖ := by rw [hdist0, mul_comm]
  have hsum_norm : Summable (fun m ↦ ‖djmTerm f L N m‖) := by
    rw [← summable_nat_add_iff 1]
    exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
      ((summable_geometric_of_lt_one κ.coe_nonneg hT.1).mul_right ‖L f + N f‖)
  have hHasSum : HasSum (djmTerm f L N) cStar := by
    have hs := hsum_norm.of_norm
    have heq := tendsto_nhds_unique hs.hasSum.tendsto_sum_nat hTendsto
    exact heq ▸ hs.hasSum
  have hErr : ∀ n : ℕ, ‖djmPartialSum f L N (n + 1) - cStar‖ ≤
      (κ : ℝ) ^ n / (1 - (κ : ℝ)) * ‖L f + N f‖ := by
    intro n
    have hnorm_eq : ‖djmPartialSum f L N (n + 1) - cStar‖ =
        dist ((hsT.restrict T D D)^[n] x₀) yStar := by
      rw [Subtype.dist_eq, hval_iter n, dist_eq_norm]
    calc ‖djmPartialSum f L N (n + 1) - cStar‖
        = dist ((hsT.restrict T D D)^[n] x₀) yStar := hnorm_eq
      _ ≤ dist x₀ (hsT.restrict T D D x₀) * (κ : ℝ) ^ n / (1 - (κ : ℝ)) :=
          hT.apriori_dist_iterate_fixedPoint_le x₀ n
      _ = (κ : ℝ) ^ n / (1 - (κ : ℝ)) * ‖L f + N f‖ := by rw [hdist0]; ring
  exact ⟨hmem, cStar, hcD, hcFix, huniq, hTendsto, hHasSum,
    tendsto_djmTerm_zero_of_tendsto_djmPartialSum hTendsto, hErr⟩

end BanachContraction

section BoundedLinearPlusLipschitz

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- If $L : E \to_L[\mathbb{k}] E$ is continuous linear and $N : E \to E$ is $K_N$-Lipschitz with
$\|L\| + K_N < 1$, then $u \mapsto f + L(u) + N(u)$ is `ContractingWith (‖L‖₊ + K_N)`. -/
theorem contractingWith_picard_of_opNorm_add_lipschitz_lt_one
    (f : E) (L : E →L[𝕜] E) {N : E → E} {K_N : ℝ≥0}
    (hN : LipschitzWith K_N N) (hκ : ‖L‖ + (K_N : ℝ) < 1) :
    ContractingWith (‖L‖₊ + K_N) (fun u ↦ f + L u + N u) := by
  have hlt : ‖L‖₊ + K_N < 1 := by
    exact_mod_cast hκ
  refine ⟨hlt, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  calc dist (f + L u + N u) (f + L v + N v)
      = ‖(L u - L v) + (N u - N v)‖ := by
        rw [dist_eq_norm]
        exact congrArg norm (by abel)
    _ ≤ ‖L u - L v‖ + ‖N u - N v‖ := norm_add_le _ _
    _ ≤ ‖L‖ * ‖u - v‖ + (K_N : ℝ) * ‖u - v‖ := by
        gcongr
        · rw [← map_sub]; exact L.le_opNorm (u - v)
        · rw [← dist_eq_norm, ← dist_eq_norm]; exact hN.dist_le_mul u v
    _ = ((‖L‖₊ + K_N : ℝ≥0) : ℝ) * dist u v := by
        rw [NNReal.coe_add, coe_nnNorm, dist_eq_norm]
        ring

/-- **Banach-space DJM convergence under $\|L\| + K_N < 1$.** When $E$ is a Banach space over
$\mathbb{k}$, $L \in E \to_L[\mathbb{k}] E$, and $N$ is $K_N$-Lipschitz with $\|L\| + K_N < 1$,
the DJM series converges unconditionally to the unique solution $c^* = f + L(c^*) + N(c^*)$ with
explicit geometric error bound. -/
theorem existsUnique_hasSum_djmTerm_of_opNorm_add_lipschitz_lt_one [CompleteSpace E]
    (f : E) (L : E →L[𝕜] E) {N : E → E} {K_N : ℝ≥0}
    (hN : LipschitzWith K_N N) (hκ : ‖L‖ + (K_N : ℝ) < 1) :
    ∃ cStar : E,
      cStar = f + L cStar + N cStar ∧
      (∀ u : E, u = f + L u + N u → u = cStar) ∧
      Tendsto (djmPartialSum f L N) atTop (𝓝 cStar) ∧
      HasSum (djmTerm f L N) cStar ∧
      Tendsto (djmTerm f L N) atTop (𝓝 0) ∧
      ∀ n : ℕ, ‖djmPartialSum f L N (n + 1) - cStar‖ ≤
        (‖L‖ + (K_N : ℝ)) ^ n / (1 - (‖L‖ + (K_N : ℝ))) * ‖L f + N f‖ := by
  have hT := contractingWith_picard_of_opNorm_add_lipschitz_lt_one f L hN hκ
  obtain ⟨cStar, hfix, huniq, hS, hsum, hzero, herr⟩ :=
    existsUnique_hasSum_djmTerm_of_contractingWith L.map_add hT
  refine ⟨cStar, hfix, huniq, hS, hsum, hzero, fun n ↦ ?_⟩
  simpa only [NNReal.coe_add, coe_nnNorm] using herr n

/-- **A priori geometric partial-sum error bound on a forward-invariant set.** Without assuming
completeness or $\|L\| + K_N < 1$, if $c^* \in D$ solves $c^* = f + L(c^*) + N(c^*)$, $D$ is
forward-invariant containing $f$, and $N$ is $K_N$-Lipschitz on $D$, then
$\|c^* - \Phi_n\| \le (\|L\| + K_N)^n \|c^* - f\|$ for all $n \ge 0$. -/
theorem norm_sub_djmPartialSumAdd_le_of_opNorm_add_lipschitzOn
    (f : E) (L : E →L[𝕜] E) {N : E → E} {D : Set E} {cStar : E} {K_N : ℝ≥0}
    (hf : f ∈ D) (hMaps : MapsTo (fun u ↦ f + L u + N u) D D)
    (hN : LipschitzOnWith K_N N D) (hc : cStar ∈ D) (hFix : cStar = f + L cStar + N cStar)
    (n : ℕ) :
    ‖cStar - djmPartialSumAdd f L N n‖ ≤ (‖L‖ + (K_N : ℝ)) ^ n * ‖cStar - f‖ := by
  have hκ_nn : 0 ≤ ‖L‖ + (K_N : ℝ) := add_nonneg (norm_nonneg L) K_N.coe_nonneg
  induction n with
  | zero => simp
  | succ k ih =>
    have hmem : djmPartialSumAdd f L N k ∈ D :=
      djmPartialSumAdd_mem_of_mapsTo hf L.map_add hMaps k
    have hpic : djmPartialSumAdd f L N (k + 1) =
        f + L (djmPartialSumAdd f L N k) + N (djmPartialSumAdd f L N k) :=
      djmPartialSumAdd_succ_eq L.map_add k
    have hdiff : cStar - djmPartialSumAdd f L N (k + 1) =
        L (cStar - djmPartialSumAdd f L N k) + (N cStar - N (djmPartialSumAdd f L N k)) := by
      rw [hpic]
      nth_rw 1 [hFix]
      rw [map_sub]
      abel
    have hN_le : ‖N cStar - N (djmPartialSumAdd f L N k)‖ ≤
        (K_N : ℝ) * ‖cStar - djmPartialSumAdd f L N k‖ := by
      simpa [dist_eq_norm] using hN.dist_le_mul cStar hc (djmPartialSumAdd f L N k) hmem
    calc
      ‖cStar - djmPartialSumAdd f L N (k + 1)‖
        = ‖L (cStar - djmPartialSumAdd f L N k) +
            (N cStar - N (djmPartialSumAdd f L N k))‖ := by rw [hdiff]
      _ ≤ ‖L (cStar - djmPartialSumAdd f L N k)‖ +
            ‖N cStar - N (djmPartialSumAdd f L N k)‖ := norm_add_le _ _
      _ ≤ ‖L‖ * ‖cStar - djmPartialSumAdd f L N k‖ +
            (K_N : ℝ) * ‖cStar - djmPartialSumAdd f L N k‖ :=
          add_le_add (L.le_opNorm _) hN_le
      _ = (‖L‖ + (K_N : ℝ)) * ‖cStar - djmPartialSumAdd f L N k‖ := by ring
      _ ≤ (‖L‖ + (K_N : ℝ)) * ((‖L‖ + (K_N : ℝ)) ^ k * ‖cStar - f‖) :=
          mul_le_mul_of_nonneg_left ih hκ_nn
      _ = (‖L‖ + (K_N : ℝ)) ^ (k + 1) * ‖cStar - f‖ := by rw [pow_succ']; ring

/-- If $L : E \to_L[\mathbb{k}] E$, $D$ is forward-invariant under $T(u) = f + L(u) + N(u)$,
$N$ is $K_N$-Lipschitz on $D$, and $\|L\| + K_N < 1$, then $T|_D$ is
`ContractingWith (‖L‖₊ + K_N)`. -/
theorem contractingWith_restrict_of_opNorm_add_lipschitzOn_lt_one
    (f : E) (L : E →L[𝕜] E) {N : E → E} {D : Set E} {K_N : ℝ≥0}
    (hMaps : MapsTo (fun u ↦ f + L u + N u) D D)
    (hN : LipschitzOnWith K_N N D) (hκ : ‖L‖ + (K_N : ℝ) < 1) :
    ContractingWith (‖L‖₊ + K_N) (hMaps.restrict (fun u ↦ f + L u + N u) D D) := by
  have hlt : ‖L‖₊ + K_N < 1 := by
    exact_mod_cast hκ
  refine ⟨hlt, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  rw [Subtype.dist_eq, Subtype.dist_eq]
  calc dist (f + L u.val + N u.val) (f + L v.val + N v.val)
      = ‖(L u.val - L v.val) + (N u.val - N v.val)‖ := by
        rw [dist_eq_norm]
        exact congrArg norm (by abel)
    _ ≤ ‖L u.val - L v.val‖ + ‖N u.val - N v.val‖ := norm_add_le _ _
    _ ≤ ‖L‖ * ‖u.val - v.val‖ + (K_N : ℝ) * ‖u.val - v.val‖ := by
        gcongr
        · rw [← map_sub]; exact L.le_opNorm (u.val - v.val)
        · rw [← dist_eq_norm,
          ← dist_eq_norm]; exact hN.dist_le_mul u.val u.property v.val v.property
    _ = ((‖L‖₊ + K_N : ℝ≥0) : ℝ) * dist u.val v.val := by
        rw [NNReal.coe_add, coe_nnNorm, dist_eq_norm]
        ring

/-- **Localized Banach-space DJM convergence under $\|L\| + K_N < 1$ on a closed
forward-invariant subset $D \subseteq E$.** Under the hypotheses of
`PaperLib.DaftardarJafari.existsUnique_mem_hasSum_djmTerm_of_mapsTo` specialized to
$L : E \to_L[\mathbb{k}] E$ and $K_N$-Lipschitz $N$ on $D$, both the DJM term series $(c_m)$
and the nonlinear increment series $(G_m)$ are absolutely and unconditionally summable to $c^*$
and $N(c^*)$, respectively. -/
theorem existsUnique_mem_hasSum_djmTerm_of_opNorm_add_lipschitzOn_lt_one [CompleteSpace E]
    (f : E) (L : E →L[𝕜] E) {N : E → E} {D : Set E} {K_N : ℝ≥0}
    (hD : IsClosed D) (hf : f ∈ D)
    (hMaps : MapsTo (fun u ↦ f + L u + N u) D D)
    (hN : LipschitzOnWith K_N N D) (hκ : ‖L‖ + (K_N : ℝ) < 1) :
    (∀ n : ℕ, djmPartialSumAdd f L N n ∈ D) ∧
    (∀ m : ℕ, ‖djmNonlinTerm f L N (m + 1)‖ ≤
      (K_N : ℝ) * (‖L‖ + (K_N : ℝ)) ^ m * ‖L f + N f‖) ∧
    Summable (fun m ↦ ‖djmNonlinTerm f L N m‖) ∧
    ∃ cStar ∈ D,
      cStar = f + L cStar + N cStar ∧
      (∀ u ∈ D, u = f + L u + N u → u = cStar) ∧
      Tendsto (djmPartialSum f L N) atTop (𝓝 cStar) ∧
      HasSum (djmTerm f L N) cStar ∧
      HasSum (djmNonlinTerm f L N) (N cStar) ∧
      Tendsto (djmTerm f L N) atTop (𝓝 0) ∧
      ∀ n : ℕ, ‖djmPartialSum f L N (n + 1) - cStar‖ ≤
        (‖L‖ + (K_N : ℝ)) ^ n / (1 - (‖L‖ + (K_N : ℝ))) * ‖L f + N f‖ := by
  have hT := contractingWith_restrict_of_opNorm_add_lipschitzOn_lt_one f L hMaps hN hκ
  obtain ⟨hmem, cStar, hcD, hfix, huniq, hTendsto, hHasSum, hzero, herr⟩ :=
    existsUnique_mem_hasSum_djmTerm_of_mapsTo hD hf L.map_add hMaps hT
  have hterm_le : ∀ m : ℕ, ‖djmTerm f L N (m + 1)‖ ≤
      (‖L‖ + (K_N : ℝ)) ^ m * ‖L f + N f‖ := by
    intro m
    let x₀ : D := ⟨f, hf⟩
    have hval_iter : ∀ k : ℕ, ((hMaps.restrict (fun u ↦ f + L u + N u) D D)^[k] x₀ : E) =
        djmPartialSum f L N (k + 1) := by
      intro k
      rw [MapsTo.coe_iterate_restrict, djmPartialSum_succ_eq_iterate L.map_add k]
    have hdist0 :
        dist x₀ (hMaps.restrict (fun u ↦ f + L u + N u) D D x₀) = ‖L f + N f‖ := by
      change dist f (f + L f + N f) = ‖L f + N f‖
      rw [dist_comm, dist_eq_norm, add_assoc, add_sub_cancel_left]
    have hstep_eq : ‖djmPartialSum f L N (m + 2) - djmPartialSum f L N (m + 1)‖ =
        dist ((hMaps.restrict (fun u ↦ f + L u + N u) D D)^[m] x₀)
          ((hMaps.restrict (fun u ↦ f + L u + N u) D D)^[m + 1] x₀) := by
      rw [Subtype.dist_eq, hval_iter m, hval_iter (m + 1), dist_comm, dist_eq_norm]
    calc ‖djmTerm f L N (m + 1)‖
        = ‖djmPartialSum f L N (m + 2) - djmPartialSum f L N (m + 1)‖ := by
          rw [djmPartialSum_sub_djmPartialSum]
      _ = dist ((hMaps.restrict (fun u ↦ f + L u + N u) D D)^[m] x₀)
            ((hMaps.restrict (fun u ↦ f + L u + N u) D D)^[m + 1] x₀) := hstep_eq
      _ ≤ dist x₀ (hMaps.restrict (fun u ↦ f + L u + N u) D D x₀) *
            ((‖L‖₊ + K_N : ℝ≥0) : ℝ) ^ m :=
          hT.toLipschitzWith.dist_iterate_succ_le_geometric x₀ m
      _ = (‖L‖ + (K_N : ℝ)) ^ m * ‖L f + N f‖ := by
          rw [hdist0, NNReal.coe_add, coe_nnNorm, mul_comm]
  have hG_le : ∀ m : ℕ, ‖djmNonlinTerm f L N (m + 1)‖ ≤
      (K_N : ℝ) * (‖L‖ + (K_N : ℝ)) ^ m * ‖L f + N f‖ := by
    intro m
    have hdiff : djmPartialSumAdd f L N (m + 1) - djmPartialSumAdd f L N m =
        djmTerm f L N (m + 1) :=
      djmPartialSumAdd_sub_djmPartialSumAdd f L N m
    calc ‖djmNonlinTerm f L N (m + 1)‖
        = ‖N (djmPartialSumAdd f L N (m + 1)) - N (djmPartialSumAdd f L N m)‖ := by
          rw [djmNonlinTerm_succ_eq_sub_djmPartialSumAdd]
      _ ≤ (K_N : ℝ) * ‖djmTerm f L N (m + 1)‖ := by
          simpa [dist_eq_norm, hdiff] using
            hN.dist_le_mul _ (hmem (m + 1)) _ (hmem m)
      _ ≤ (K_N : ℝ) * ((‖L‖ + (K_N : ℝ)) ^ m * ‖L f + N f‖) :=
          mul_le_mul_of_nonneg_left (hterm_le m) K_N.coe_nonneg
      _ = (K_N : ℝ) * (‖L‖ + (K_N : ℝ)) ^ m * ‖L f + N f‖ := by ring
  have hκ_nn : 0 ≤ ‖L‖ + (K_N : ℝ) := add_nonneg (norm_nonneg L) K_N.coe_nonneg
  have hsum_norm : Summable (fun m ↦ ‖djmNonlinTerm f L N m‖) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hG_le ?_
    simpa [mul_assoc] using
      ((summable_geometric_of_lt_one hκ_nn hκ).mul_right ‖L f + N f‖).mul_left (K_N : ℝ)
  have hsumG : Summable (djmNonlinTerm f L N) := hsum_norm.of_norm
  have hTendstoAdd : Tendsto (djmPartialSumAdd f L N) atTop (𝓝 cStar) :=
    tendsto_djmPartialSum_iff_tendsto_djmPartialSumAdd.mp hTendsto
  have hWithin : Tendsto (djmPartialSumAdd f L N) atTop (𝓝[D] cStar) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hTendstoAdd
      (Eventually.of_forall hmem)
  have hN_lim : Tendsto (fun n ↦ N (djmPartialSumAdd f L N n)) atTop (𝓝 (N cStar)) :=
    (hN.continuousOn cStar hcD).tendsto.comp hWithin
  have hG_lim : Tendsto (fun n ↦ N (djmPartialSumAdd f L N n)) atTop
      (𝓝 (∑' m, djmNonlinTerm f L N m)) :=
    (hsumG.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦
      sum_djmNonlinTerm_eq_djmPartialSumAdd f L N n
  have heq : ∑' m, djmNonlinTerm f L N m = N cStar := tendsto_nhds_unique hG_lim hN_lim
  refine ⟨hmem, hG_le, hsum_norm, cStar, hcD, hfix, huniq, hTendsto, hHasSum,
    heq ▸ hsumG.hasSum, hzero, fun n ↦ ?_⟩
  simpa only [NNReal.coe_add, coe_nnNorm] using herr n

/-- Unconditional summability of the nonlinear increments `djmNonlinTerm f L N` to `N cStar`
under global boundedness $\|L\| + K_N < 1$. -/
theorem hasSum_djmNonlinTerm_of_opNorm_add_lipschitz_lt_one [CompleteSpace E]
    (f : E) (L : E →L[𝕜] E) {N : E → E} {K_N : ℝ≥0}
    (hN : LipschitzWith K_N N) (hκ : ‖L‖ + (K_N : ℝ) < 1) :
    ∃ cStar : E,
      cStar = f + L cStar + N cStar ∧
      HasSum (djmTerm f L N) cStar ∧
      HasSum (djmNonlinTerm f L N) (N cStar) := by
  obtain ⟨_, _, _, cStar, _, hfix, _, _, hHas, hHasG, _, _⟩ :=
    existsUnique_mem_hasSum_djmTerm_of_opNorm_add_lipschitzOn_lt_one f L isClosed_univ
      (Set.mem_univ f) (fun _ _ ↦ Set.mem_univ _) hN.lipschitzOnWith hκ
  exact ⟨cStar, hfix, hHas, hHasG⟩

end BoundedLinearPlusLipschitz

section Examples

-- Exact saturation of `norm_sub_djmThreeTerm_le` for `N x = x / 4`, `f = 3`, `c* = 4`, `q = 1 / 4`.
example :
    ‖(4 : ℝ) - djmThreeTerm (3 : ℝ) 0 (fun x ↦ x / 4)‖ =
      (1 / 4 : ℝ) ^ 2 * ‖(4 : ℝ) - 3‖ := by
  rw [djmThreeTerm_zero_left, Real.norm_eq_abs, Real.norm_eq_abs]
  norm_num

-- Non-vacuity witness for `existsUnique_mem_hasSum_djmTerm_of_opNorm_add_lipschitzOn_lt_one`
-- on a closed ball where `N x = x ^ 2 / 4` is locally Lipschitz (`q = 3 / 8`) though not
-- globally Lipschitz on `ℝ`.
example :
    ∃ uStar ∈ Metric.closedBall (1 / 4 : ℝ) (1 / 2),
      uStar = 1 / 4 + uStar ^ 2 / 4 ∧
      HasSum (djmTerm (1 / 4 : ℝ) (0 : ℝ →L[ℝ] ℝ) (fun x : ℝ ↦ x ^ 2 / 4)) uStar ∧
      HasSum (djmNonlinTerm (1 / 4 : ℝ) (0 : ℝ →L[ℝ] ℝ) (fun x : ℝ ↦ x ^ 2 / 4))
        (uStar ^ 2 / 4) := by
  have hMaps : MapsTo (fun x : ℝ ↦ 1 / 4 + (0 : ℝ →L[ℝ] ℝ) x + x ^ 2 / 4)
      (Metric.closedBall (1 / 4 : ℝ) (1 / 2)) (Metric.closedBall (1 / 4 : ℝ) (1 / 2)) := by
    intro x hx
    rw [Metric.mem_closedBall, Real.dist_eq] at hx ⊢
    have hx_bnd : |x| ≤ 3 / 4 := abs_le.mpr ⟨by linarith [(abs_le.mp hx).1],
      by linarith [(abs_le.mp hx).2]⟩
    have hx_sq : x ^ 2 ≤ 9 / 16 := by nlinarith [abs_le.mp hx_bnd]
    simp only [zero_apply, add_zero, add_sub_cancel_left]
    rw [abs_of_nonneg (by positivity)]
    linarith
  have hLip : LipschitzOnWith (3 / 8 : ℝ≥0) (fun x : ℝ ↦ x ^ 2 / 4)
      (Metric.closedBall (1 / 4 : ℝ) (1 / 2)) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [Metric.mem_closedBall, Real.dist_eq] at hx hy
    have hx_bnd : |x| ≤ 3 / 4 := abs_le.mpr ⟨by linarith [(abs_le.mp hx).1],
      by linarith [(abs_le.mp hx).2]⟩
    have hy_bnd : |y| ≤ 3 / 4 := abs_le.mpr ⟨by linarith [(abs_le.mp hy).1],
      by linarith [(abs_le.mp hy).2]⟩
    rw [Real.dist_eq, Real.dist_eq,
      show x ^ 2 / 4 - y ^ 2 / 4 = ((x + y) / 4) * (x - y) by ring, abs_mul]
    have hxy : |(x + y) / 4| ≤ (3 / 8 : ℝ) := by
      rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
      have htri : |x + y| ≤ 3 / 2 := (abs_add_le x y).trans (by linarith)
      linarith
    exact mul_le_mul_of_nonneg_right hxy (abs_nonneg _)
  have hContr : ‖(0 : ℝ →L[ℝ] ℝ)‖ + ((3 / 8 : ℝ≥0) : ℝ) < 1 := by norm_num
  obtain ⟨_, _, _, uStar, huMem, huFix, _, _, hHas, hHasG, _, _⟩ :=
    existsUnique_mem_hasSum_djmTerm_of_opNorm_add_lipschitzOn_lt_one (1 / 4 : ℝ)
      (0 : ℝ →L[ℝ] ℝ) Metric.isClosed_closedBall (Metric.mem_closedBall_self (by norm_num))
      hMaps hLip hContr
  exact ⟨uStar, huMem, by simpa using huFix, hHas, hHasG⟩

end Examples

end PaperLib.DaftardarJafari
