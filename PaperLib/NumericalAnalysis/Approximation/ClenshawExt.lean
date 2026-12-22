module

public import PaperLib.NumericalAnalysis.Approximation.ChebyshevL2

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# Clenshaw Recurrence, Discrete Chebyshev Interpolation, and Spectral Operations

This module develops Clenshaw's backward three-term evaluation algorithm for general Chebyshev
combinations over commutative rings and for $1$-indexed halved-constant real Chebyshev series,
establishes dual discrete orthogonality across modes at the first-kind Chebyshev zeros together
with exact nodal interpolation and spectral coefficient recovery, proves the exact Chebyshev
derivative-coefficient recurrence (along with a sharpness witness at the constant mode), and
derives closed formulas for truncated Chebyshev product coefficients together with uniform
operator-norm and near-best polynomial error bounds for `Polynomial.Chebyshev.measureT` orthogonal
projections.

## Main declarations

* `Polynomial.Chebyshev.clenshawAux`, `Polynomial.Chebyshev.clenshaw`,
  `Polynomial.Chebyshev.clenshawAux_invariant`,
  `Polynomial.Chebyshev.clenshaw_eq_sum_eval_T`: Clenshaw's backward recurrence and its exactness
  for $\sum_{k=0}^{N-1} c_k T_k(y)$ over any commutative ring.
* `Polynomial.Chebyshev.halvedChebyshevPoly`, `Polynomial.Chebyshev.clenshawHalvedAux`,
  `Polynomial.Chebyshev.clenshawHalved`,
  `Polynomial.Chebyshev.clenshawHalved_eq_eval_halvedChebyshevPoly`,
  `Polynomial.Chebyshev.clenshawHalved_eq_sum`: $1$-indexed halved-constant Chebyshev polynomials
  $\frac{a_1}{2} + \sum_{k=2}^N a_k T_{k-1}$ and their Clenshaw evaluation.
* `Polynomial.Chebyshev.chebyshevOneNode`, `Polynomial.Chebyshev.chebyshevZeroCoeff`,
  `Polynomial.Chebyshev.half_add_sum_eval_T_mul_chebyshevZeroNode`: $1$-indexed first-kind
  Chebyshev zero nodes, discrete Chebyshev coefficients, and dual discrete orthogonality across
  modes.
* `Polynomial.Chebyshev.eval_halvedChebyshevPoly_chebyshevZeroCoeff`,
  `Polynomial.Chebyshev.clenshawHalved_chebyshevZeroCoeff_eq`,
  `Polynomial.Chebyshev.eval_halvedChebyshevPoly_chebyshevZeroCoeff_eq_chebyshevZeroProjector`,
  `Polynomial.Chebyshev.integral_halvedChebyshevPoly_mul_T_measureT`,
  `Polynomial.Chebyshev.chebyshevZeroCoeff_eval_halvedChebyshevPoly`: exact nodal reproduction,
  agreement with `Polynomial.Chebyshev.chebyshevZeroProjector`, and exact continuous/discrete
  coefficient extraction.
* `Polynomial.Chebyshev.exists_deriv_halvedChebyshevPoly`,
  `Polynomial.Chebyshev.two_mul_sub_one_mul_coeff_eq_sub_deriv_coeff`: Chebyshev
  derivative-coefficient recurrence $2(k - 1)a_k = b_{k-1} - b_{k+1}$ ($k \ge 2$) and reflected
  form $2(k - 1)a_k = b_{|k-2|+1} - b_{k+1}$ ($k \ge 1$).
* `Polynomial.Chebyshev.two_mul_T_mul_T`, `Polynomial.Chebyshev.chebyshevTruncatedMulCoeff`,
  `Polynomial.Chebyshev.measureTChebyshevCoeff`, `Polynomial.Chebyshev.measureTChebyshevPoly`,
  `Polynomial.Chebyshev.measureTChebyshevCoeff_mul_halvedChebyshevPoly`,
  `Polynomial.Chebyshev.measureTChebyshevPoly_mul_halvedChebyshevPoly`: Chebyshev product identity
  and exact truncated product coefficients under $\mu_T$-orthogonal projection.
* `Polynomial.Chebyshev.measureTChebyshevPoly_eval_eq_self`,
  `Polynomial.Chebyshev.abs_measureTChebyshevCoeff_le`,
  `Polynomial.Chebyshev.abs_eval_measureTChebyshevPoly_le`,
  `Polynomial.Chebyshev.abs_eval_measureTChebyshevPoly_sub_le`: polynomial reproduction, uniform
  $(2N - 1)$ operator-norm bound, and $2N\varepsilon$ near-best approximation bound for
  `Polynomial.Chebyshev.measureTChebyshevPoly`.

## References

* Andrey A. Shoom, *Computation of the Schläfli Function*, arXiv:2401.11517 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open scoped Polynomial

namespace Polynomial.Chebyshev

private lemma sum_Icc_succ_shift {α : Type*} [AddCommMonoid α] (a b : ℕ) (f : ℕ → α) :
    ∑ k ∈ Finset.Icc (a + 1) b, f k = ∑ p ∈ Finset.Ico a b, f (p + 1) := by
  refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_Ico]; omega
  · intro x hx y hy _; rw [Finset.mem_Icc] at hx hy; omega
  · intro p hp; rw [Finset.mem_Ico] at hp
    exact ⟨p + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k hk; rw [Finset.mem_Icc] at hk; rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]

/-! ### Clenshaw's backward recurrence and halved Chebyshev series -/

section ClenshawRing

variable {R : Type*} [Ring R]

/-- Auxiliary backward sequence $b_k$ for Clenshaw's Chebyshev evaluation algorithm of order $N$
with coefficients `c : ℕ → R` at `y : R`, satisfying $b_k = 0$ for $k \ge N$ and
$b_k = 2 y b_{k+1} - b_{k+2} + c_k$ for $k < N$. -/
@[expose]
def clenshawAux (N : ℕ) (c : ℕ → R) (y : R) (k : ℕ) : R :=
  if N ≤ k then 0
  else 2 * y * clenshawAux N c y (k + 1) - clenshawAux N c y (k + 2) + c k
termination_by N - k

/-- Boundary vanishing of `Polynomial.Chebyshev.clenshawAux` for $k \ge N$. -/
theorem clenshawAux_of_le {N k : ℕ} (hk : N ≤ k) (c : ℕ → R) (y : R) :
    clenshawAux N c y k = 0 := by rw [clenshawAux]; exact ite_eq_left hk

/-- Backward three-term step of `Polynomial.Chebyshev.clenshawAux` for $k < N$. -/
theorem clenshawAux_of_lt {N k : ℕ} (hk : k < N) (c : ℕ → R) (y : R) :
    clenshawAux N c y k =
      2 * y * clenshawAux N c y (k + 1) - clenshawAux N c y (k + 2) + c k := by
  rw [clenshawAux]; exact ite_eq_right (Nat.not_le.mpr hk)

@[simp, grind =]
theorem clenshawAux_zero_left (c : ℕ → R) (y : R) (k : ℕ) : clenshawAux 0 c y k = 0 :=
  clenshawAux_of_le (Nat.zero_le k) c y

@[simp, grind =]
theorem clenshawAux_self (N : ℕ) (c : ℕ → R) (y : R) : clenshawAux N c y N = 0 :=
  clenshawAux_of_le le_rfl c y

/-- Clenshaw's backward evaluation functional for $\sum_{k=0}^{N-1} c_k T_k(y)$, returning $0$ when
$N = 0$ and $y b_1 - b_2 + c_0$ when $N \ge 1$. -/
@[expose]
def clenshaw (N : ℕ) (c : ℕ → R) (y : R) : R :=
  if N = 0 then 0 else y * clenshawAux N c y 1 - clenshawAux N c y 2 + c 0

/-- Definitional formula for `Polynomial.Chebyshev.clenshaw`. -/
theorem clenshaw_def (N : ℕ) (c : ℕ → R) (y : R) :
    clenshaw N c y =
      if N = 0 then 0 else y * clenshawAux N c y 1 - clenshawAux N c y 2 + c 0 := rfl

@[simp, grind =]
theorem clenshaw_zero (c : ℕ → R) (y : R) : clenshaw 0 c y = 0 := rfl

theorem clenshaw_of_ne_zero {N : ℕ} (hN : N ≠ 0) (c : ℕ → R) (y : R) :
    clenshaw N c y = y * clenshawAux N c y 1 - clenshawAux N c y 2 + c 0 :=
  ite_eq_right hN

end ClenshawRing

section ClenshawCommRing

variable {R : Type*} [CommRing R]

/-- Telescoping invariant for `Polynomial.Chebyshev.clenshawAux`: for every `m < N`,
`b_{m+1} T_{m+1}(y) - b_{m+2} T_m(y) + ∑ k ∈ Finset.Icc 1 m, c k * T_k(y) = b_1 y - b_2`. -/
theorem clenshawAux_invariant {N : ℕ} (c : ℕ → R) (y : R) :
    ∀ m : ℕ, m < N →
      clenshawAux N c y (m + 1) * (T R (m + 1)).eval y -
          clenshawAux N c y (m + 2) * (T R m).eval y +
          ∑ k ∈ Finset.Icc 1 m, c k * (T R k).eval y =
        clenshawAux N c y 1 * y - clenshawAux N c y 2 := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    have hstep := clenshawAux_of_lt hm c y
    have hT : (T R ((m : ℤ) + 2)).eval y =
        2 * y * (T R ((m : ℤ) + 1)).eval y - (T R m).eval y := by
      simp [T_add_two]
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), ← ih (Nat.lt_of_succ_lt hm),
      show ((m + 1 : ℕ) : ℤ) + 1 = (m : ℤ) + 2 by omega,
      show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by omega, hT]
    linear_combination -((T R ((m : ℤ) + 1)).eval y) * hstep

/-- **Exactness of Clenshaw's backward recurrence**: over any commutative ring $R$,
`clenshaw N c y` evaluates $\sum_{k=0}^{N-1} c_k T_k(y)$. -/
theorem clenshaw_eq_sum_eval_T (N : ℕ) (c : ℕ → R) (y : R) :
    clenshaw N c y = ∑ k ∈ Finset.range N, c k * (T R k).eval y := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
    have hinv := clenshawAux_invariant c y n (Nat.lt_succ_self n)
    rw [clenshawAux_self (n + 1) c y, clenshawAux_of_le (Nat.le_succ (n + 1)) c y,
      zero_mul, zero_mul, sub_zero, zero_add] at hinv
    rw [clenshaw_of_ne_zero (Nat.succ_ne_zero n), mul_comm y, ← hinv, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n)]
    have hIco : Finset.Ico 1 (n + 1) = Finset.Icc 1 n := rfl
    rw [hIco, Nat.cast_zero, T_zero, Polynomial.eval_one, mul_one]; ring

end ClenshawCommRing

/-- The $1$-indexed halved-constant Chebyshev polynomial
$P_N(X; a) = \frac{a_1}{2} + \sum_{k=2}^N a_k T_{k-1}(X) \in \mathbb{R}[X]$. -/
@[expose]
noncomputable def halvedChebyshevPoly (N : ℕ) (a : ℕ → ℝ) : ℝ[X] :=
  Polynomial.C (a 1 / 2) + ∑ k ∈ Finset.Icc 2 N, Polynomial.C (a k) * T ℝ (k - 1)

/-- Definitional formula for `Polynomial.Chebyshev.halvedChebyshevPoly`. -/
theorem halvedChebyshevPoly_def (N : ℕ) (a : ℕ → ℝ) :
    halvedChebyshevPoly N a =
      Polynomial.C (a 1 / 2) + ∑ k ∈ Finset.Icc 2 N, Polynomial.C (a k) * T ℝ (k - 1) := rfl

@[simp, grind =]
theorem halvedChebyshevPoly_zero (a : ℕ → ℝ) :
    halvedChebyshevPoly 0 a = Polynomial.C (a 1 / 2) := by simp [halvedChebyshevPoly]

@[simp, grind =]
theorem halvedChebyshevPoly_one (a : ℕ → ℝ) :
    halvedChebyshevPoly 1 a = Polynomial.C (a 1 / 2) := by simp [halvedChebyshevPoly]

@[simp, grind =]
theorem eval_halvedChebyshevPoly (N : ℕ) (a : ℕ → ℝ) (y : ℝ) :
    (halvedChebyshevPoly N a).eval y =
      a 1 / 2 + ∑ k ∈ Finset.Icc 2 N, a k * (T ℝ (k - 1)).eval y := by
  simp [halvedChebyshevPoly, Polynomial.eval_finsetSum]

private lemma halvedChebyshevPoly_congr {N : ℕ} (hN : 1 ≤ N) {a b : ℕ → ℝ}
    (h : ∀ k, 1 ≤ k → k ≤ N → a k = b k) :
    halvedChebyshevPoly N a = halvedChebyshevPoly N b := by
  rw [halvedChebyshevPoly_def, halvedChebyshevPoly_def, h 1 le_rfl hN]
  refine congr_arg _ (Finset.sum_congr rfl fun k hk ↦ ?_)
  rw [Finset.mem_Icc] at hk; rw [h k (by omega) hk.2]

/-- The polynomial `halvedChebyshevPoly N a` has `natDegree` at most $N - 1$. -/
theorem natDegree_halvedChebyshevPoly_le (N : ℕ) (a : ℕ → ℝ) :
    (halvedChebyshevPoly N a).natDegree ≤ N - 1 := by
  rw [halvedChebyshevPoly_def]
  refine Polynomial.natDegree_add_le_of_degree_le (by simp)
    (Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_)
  rw [Finset.mem_Icc] at hk
  exact Polynomial.natDegree_mul_le.trans
    (by rw [Polynomial.natDegree_C, zero_add, natDegree_T]; omega)

/-- For $N \ge 1$, `halvedChebyshevPoly N a` belongs to `Polynomial.degreeLE ℝ (N - 1 : ℕ)`. -/
theorem halvedChebyshevPoly_mem_degreeLE {N : ℕ} (hN : 1 ≤ N) (a : ℕ → ℝ) :
    halvedChebyshevPoly N a ∈ Polynomial.degreeLE ℝ (N - 1 : ℕ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hN
  exact Polynomial.mem_degreeLE.mpr (Polynomial.degree_le_natDegree.trans
    (WithBot.coe_le_coe.mpr (natDegree_halvedChebyshevPoly_le (1 + n) a)))

/-- Auxiliary $1$-indexed backward sequence $r_i$ for Clenshaw evaluation of halved-constant
Chebyshev series, satisfying $r_i = 0$ for $i > N$ and $r_i = 2 y r_{i+1} - r_{i+2} + a_i$ for
$i \le N$. -/
@[expose]
noncomputable def clenshawHalvedAux (N : ℕ) (a : ℕ → ℝ) (y : ℝ) (i : ℕ) : ℝ :=
  if N < i then 0
  else 2 * y * clenshawHalvedAux N a y (i + 1) - clenshawHalvedAux N a y (i + 2) + a i
termination_by N + 1 - i

/-- Boundary vanishing of `Polynomial.Chebyshev.clenshawHalvedAux` for $i > N$. -/
theorem clenshawHalvedAux_of_gt {N i : ℕ} (hi : N < i) (a : ℕ → ℝ) (y : ℝ) :
    clenshawHalvedAux N a y i = 0 := by rw [clenshawHalvedAux]; exact ite_eq_left hi

/-- Backward three-term step of `Polynomial.Chebyshev.clenshawHalvedAux` for $i \le N$. -/
theorem clenshawHalvedAux_of_le {N i : ℕ} (hi : i ≤ N) (a : ℕ → ℝ) (y : ℝ) :
    clenshawHalvedAux N a y i =
      2 * y * clenshawHalvedAux N a y (i + 1) - clenshawHalvedAux N a y (i + 2) + a i := by
  rw [clenshawHalvedAux]; exact ite_eq_right (Nat.not_lt.mpr hi)

/-- Clenshaw's $1$-indexed halved-constant evaluation functional, returning $0$ when $N = 0$ and
$y r_2 - r_3 + \frac{a_1}{2}$ when $N \ge 1$. -/
@[expose]
noncomputable def clenshawHalved (N : ℕ) (a : ℕ → ℝ) (y : ℝ) : ℝ :=
  if N = 0 then 0 else y * clenshawHalvedAux N a y 2 - clenshawHalvedAux N a y 3 + a 1 / 2

/-- Definitional formula for `Polynomial.Chebyshev.clenshawHalved`. -/
theorem clenshawHalved_def (N : ℕ) (a : ℕ → ℝ) (y : ℝ) :
    clenshawHalved N a y =
      if N = 0 then 0
      else y * clenshawHalvedAux N a y 2 - clenshawHalvedAux N a y 3 + a 1 / 2 := rfl

@[simp, grind =]
theorem clenshawHalved_zero (a : ℕ → ℝ) (y : ℝ) : clenshawHalved 0 a y = 0 := rfl

private lemma clenshawHalvedAux_succ_eq_clenshawAux (N : ℕ) (a : ℕ → ℝ) (y : ℝ) :
    let c : ℕ → ℝ := fun k ↦ if k = 0 then a 1 / 2 else a (k + 1)
    ∀ k : ℕ, 1 ≤ k → clenshawHalvedAux N a y (k + 1) = clenshawAux N c y k := by
  intro c k hk
  induction h : N - k using Nat.strongRecOn generalizing k with
  | ind d ih =>
    by_cases hkN : N ≤ k
    · rw [clenshawHalvedAux_of_gt (by omega), clenshawAux_of_le hkN]
    · dsimp only [c]
      rw [clenshawHalvedAux_of_le (by omega), clenshawAux_of_lt (Nat.lt_of_not_ge hkN),
        ih (N - (k + 1)) (by omega) (k + 1) (by omega) rfl,
        ih (N - (k + 2)) (by omega) (k + 2) (by omega) rfl, ite_eq_right (by omega : k ≠ 0)]

/-- **Exactness of halved Clenshaw evaluation**: for $N \ge 1$, `clenshawHalved N a y` equals
`(halvedChebyshevPoly N a).eval y`. -/
theorem clenshawHalved_eq_eval_halvedChebyshevPoly {N : ℕ} (hN : 1 ≤ N) (a : ℕ → ℝ) (y : ℝ) :
    clenshawHalved N a y = (halvedChebyshevPoly N a).eval y := by
  let c : ℕ → ℝ := fun k ↦ if k = 0 then a 1 / 2 else a (k + 1)
  have h1 := clenshawHalvedAux_succ_eq_clenshawAux N a y 1 le_rfl
  have h2 := clenshawHalvedAux_succ_eq_clenshawAux N a y 2 (by omega)
  have hN0 : N ≠ 0 := by omega
  have hcl : clenshawHalved N a y = clenshaw N c y := by
    rw [clenshawHalved_def, ite_eq_right hN0, clenshaw_of_ne_zero hN0 c y]; dsimp [c] at h1 h2 ⊢
    rw [h1, h2]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [hcl, clenshaw_eq_sum_eval_T, eval_halvedChebyshevPoly, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (by omega), sum_Icc_succ_shift 1 (1 + n)]
  simp only [c, ↓reduceIte, Nat.cast_zero, T_zero, Polynomial.eval_one, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Ico] at hk; simp [ite_eq_right (by omega : k ≠ 0)]

/-- Explicit finite-sum identity for `Polynomial.Chebyshev.clenshawHalved` when $N \ge 1$. -/
theorem clenshawHalved_eq_sum {N : ℕ} (hN : 1 ≤ N) (a : ℕ → ℝ) (y : ℝ) :
    clenshawHalved N a y = a 1 / 2 + ∑ k ∈ Finset.Icc 2 N, a k * (T ℝ (k - 1)).eval y := by
  rw [clenshawHalved_eq_eval_halvedChebyshevPoly hN, eval_halvedChebyshevPoly]

/-! ### $1$-indexed Chebyshev zero nodes, dual orthogonality, and exact nodal interpolation -/

/-- The $1$-indexed first-kind Chebyshev zero nodes
$y_{N,k} = \cos\bigl(\frac{\pi}{N}(k - \frac{1}{2})\bigr)$ ($1 \le k \le N$). -/
@[expose]
noncomputable def chebyshevOneNode (N k : ℕ) : ℝ :=
  Real.cos (Real.pi / (N : ℝ) * ((k : ℝ) - 1 / 2))

/-- Definitional cosine formula for `Polynomial.Chebyshev.chebyshevOneNode`. -/
theorem chebyshevOneNode_def (N k : ℕ) :
    chebyshevOneNode N k = Real.cos (Real.pi / (N : ℝ) * ((k : ℝ) - 1 / 2)) := rfl

/-- Compatibility between $1$-indexed `chebyshevOneNode (n + 1)` and $0$-indexed
`chebyshevZeroNode n`. -/
theorem chebyshevOneNode_succ_eq_chebyshevZeroNode (n : ℕ) (j : Fin (n + 1)) :
    chebyshevOneNode (n + 1) (j.val + 1) = chebyshevZeroNode n j := by
  rw [chebyshevOneNode_def, chebyshevZeroNode_def]; congr 1
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  push_cast; field_simp [hn]; ring

/-- Every $1$-indexed first-kind Chebyshev zero node lies in $[-1, 1]$. -/
theorem chebyshevOneNode_mem_Icc (N k : ℕ) : chebyshevOneNode N k ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

/-- At each $1$-indexed first-kind Chebyshev zero node $y_{N,k}$ ($1 \le k \le N$), $T_N$
vanishes. -/
theorem eval_T_chebyshevOneNode {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    (T ℝ N).eval (chebyshevOneNode N k) = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (hk1.trans hkN)
  rw [add_comm 1 n] at hkN ⊢
  let j : Fin (n + 1) := ⟨k - 1, by omega⟩
  rw [show k = j.val + 1 from (Nat.sub_add_cancel hk1).symm,
    chebyshevOneNode_succ_eq_chebyshevZeroNode]
  exact eval_T_chebyshevZeroNode n j

/-- The $i$-th order-$N$ discrete Chebyshev coefficient
$a_i^{(N)}(f) = \frac{2}{N} \sum_{k=1}^N f(y_{N,k}) T_{i-1}(y_{N,k})$ at the $1$-indexed first-kind
Chebyshev zeros. -/
@[expose]
noncomputable def chebyshevZeroCoeff (N : ℕ) (f : ℝ → ℝ) (i : ℕ) : ℝ :=
  (2 / (N : ℝ)) *
    ∑ k ∈ Finset.Icc 1 N, f (chebyshevOneNode N k) * (T ℝ (i - 1)).eval (chebyshevOneNode N k)

/-- Definitional formula for `Polynomial.Chebyshev.chebyshevZeroCoeff`. -/
theorem chebyshevZeroCoeff_def (N : ℕ) (f : ℝ → ℝ) (i : ℕ) :
    chebyshevZeroCoeff N f i =
      (2 / (N : ℝ)) * ∑ k ∈ Finset.Icc 1 N,
        f (chebyshevOneNode N k) * (T ℝ (i - 1)).eval (chebyshevOneNode N k) := rfl

@[simp, grind =]
theorem chebyshevZeroCoeff_zero_left (f : ℝ → ℝ) (i : ℕ) :
    chebyshevZeroCoeff 0 f i = 0 := by simp [chebyshevZeroCoeff]

@[simp, grind =]
theorem chebyshevZeroCoeff_zero_fun (N i : ℕ) :
    chebyshevZeroCoeff N (fun _ ↦ 0) i = 0 := by simp [chebyshevZeroCoeff]

private lemma sum_Icc_one_succ_eq_sum_fin (n : ℕ) (g : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 (n + 1), g k = ∑ j : Fin (n + 1), g (j.val + 1) := by
  rw [sum_Icc_succ_shift 0 (n + 1), ← Finset.range_eq_Ico,
    ← Fin.sum_univ_eq_sum_range (fun j ↦ g (j + 1)) (n + 1)]

private lemma sin_mul_dirichlet_cos_sum (n : ℕ) (α : ℝ) :
    Real.sin (α / 2) * (1 + 2 * ∑ r ∈ Finset.Icc 1 n, Real.cos ((r : ℝ) * α)) =
      Real.sin (((n + 1 : ℕ) : ℝ) * α - α / 2) := by
  induction n with
  | zero => simp; ring_nf
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n)]
    have hprod : Real.sin (α / 2) * (2 * Real.cos (((n + 1 : ℕ) : ℝ) * α)) =
        Real.sin (((n + 2 : ℕ) : ℝ) * α - α / 2) -
          Real.sin (((n + 1 : ℕ) : ℝ) * α - α / 2) := by
      rw [Real.sin_sub_sin,
        show (((n + 2 : ℕ) : ℝ) * α - α / 2 + (((n + 1 : ℕ) : ℝ) * α - α / 2)) / 2 =
          ((n + 1 : ℕ) : ℝ) * α by push_cast; ring,
        show (((n + 2 : ℕ) : ℝ) * α - α / 2 - (((n + 1 : ℕ) : ℝ) * α - α / 2)) / 2 =
          α / 2 by push_cast; ring]
      ring
    linear_combination ih + hprod

private lemma dirichlet_cos_sum_eq_neg_zpow (n : ℕ) {α : ℝ} (k : ℤ)
    (hNα : ((n + 1 : ℕ) : ℝ) * α = (k : ℝ) * Real.pi) (hsin : Real.sin (α / 2) ≠ 0) :
    1 + 2 * ∑ r ∈ Finset.Icc 1 n, Real.cos ((r : ℝ) * α) = -((-1 : ℝ) ^ k) := by
  apply mul_left_cancel₀ hsin
  rw [sin_mul_dirichlet_cos_sum, hNα, Real.sin_sub, Real.sin_int_mul_pi, zero_mul, zero_sub,
    Real.cos_int_mul_pi]
  ring

/-- **Dual discrete orthogonality across Chebyshev modes**: at the $(n + 1)$ first-kind Chebyshev
zero nodes $x_j = \cos((2j + 1)\pi / (2(n + 1)))$,
$\frac{1}{2} + \sum_{r=1}^n T_r(x_j) T_r(x_m) = \frac{n + 1}{2}\,\delta_{j,m}$. -/
theorem half_add_sum_eval_T_mul_chebyshevZeroNode (n : ℕ) (j m : Fin (n + 1)) :
    (1 / 2 : ℝ) +
        ∑ r ∈ Finset.Icc 1 n,
          (T ℝ r).eval (chebyshevZeroNode n j) * (T ℝ r).eval (chebyshevZeroNode n m) =
      if j = m then ((n + 1 : ℝ) / 2) else 0 := by
  have hden : (0 : ℝ) < 2 * (n + 1 : ℝ) := by positivity
  let θj : ℝ := ((2 * (j : ℕ) + 1 : ℝ) * Real.pi) / (2 * (n + 1 : ℝ))
  let θm : ℝ := ((2 * (m : ℕ) + 1 : ℝ) * Real.pi) / (2 * (n + 1 : ℝ))
  let αp : ℝ := θj + θm
  let αm : ℝ := θj - θm
  have hsplit :
      (1 / 2 : ℝ) +
          ∑ r ∈ Finset.Icc 1 n,
            (T ℝ r).eval (chebyshevZeroNode n j) * (T ℝ r).eval (chebyshevZeroNode n m) =
        ((1 + 2 * ∑ r ∈ Finset.Icc 1 n, Real.cos ((r : ℝ) * αp)) +
          (1 + 2 * ∑ r ∈ Finset.Icc 1 n, Real.cos ((r : ℝ) * αm))) / 4 := by
    have hterm : ∀ r ∈ Finset.Icc 1 n,
        (T ℝ r).eval (chebyshevZeroNode n j) * (T ℝ r).eval (chebyshevZeroNode n m) =
          (Real.cos ((r : ℝ) * αp) + Real.cos ((r : ℝ) * αm)) / 2 := fun r _ ↦ by
      rw [chebyshevZeroNode_def, chebyshevZeroNode_def, T_real_cos, T_real_cos, Int.cast_natCast]
      change Real.cos ((r : ℝ) * θj) * Real.cos ((r : ℝ) * θm) = _
      rw [show (r : ℝ) * αp = (r : ℝ) * θj + (r : ℝ) * θm by dsimp [αp]; ring,
        show (r : ℝ) * αm = (r : ℝ) * θj - (r : ℝ) * θm by dsimp [αm]; ring,
        Real.cos_add, Real.cos_sub]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, Finset.sum_add_distrib]; ring
  rw [hsplit]
  have hj_le : (j : ℝ) ≤ n := Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)
  have hm_le : (m : ℝ) ≤ n := Nat.cast_le.mpr (Nat.lt_succ_iff.mp m.isLt)
  have hsin_αp : Real.sin (αp / 2) ≠ 0 := by
    rw [show αp / 2 = (((j : ℝ) + (m : ℝ) + 1) * Real.pi) / (2 * (n + 1 : ℝ)) by
      dsimp [αp, θj, θm]; field_simp [hden.ne']; ring]
    exact (Real.sin_pos_of_pos_of_lt_pi (by positivity)
      ((div_lt_iff₀ hden).mpr (by nlinarith [Real.pi_pos]))).ne'
  have hDp : 1 + 2 * ∑ r ∈ Finset.Icc 1 n, Real.cos ((r : ℝ) * αp) =
      (-1 : ℝ) ^ ((j : ℤ) + (m : ℤ)) := by
    rw [dirichlet_cos_sum_eq_neg_zpow n ((j : ℤ) + (m : ℤ) + 1)
      (by dsimp [αp, θj, θm]; push_cast; field_simp [hden.ne']; ring) hsin_αp,
      zpow_add_one₀ (by norm_num)]
    ring
  by_cases hjm : j = m
  · subst hjm
    have hDm : 1 + 2 * ∑ r ∈ Finset.Icc 1 n, Real.cos ((r : ℝ) * αm) = 1 + 2 * (n : ℝ) := by
      rw [show αm = 0 from sub_self θj]; simp
    have heven : (-1 : ℝ) ^ ((j : ℤ) + (j : ℤ)) = 1 := by
      rw [← two_mul, zpow_mul, zpow_two, neg_one_mul, neg_neg, one_zpow]
    rw [ite_eq_left rfl, hDp, heven, hDm]; ring
  · rw [ite_eq_right hjm]
    have hjm_val : (j : ℕ) ≠ (m : ℕ) := fun h ↦ hjm (Fin.ext h)
    have hsin_αm : Real.sin (αm / 2) ≠ 0 := by
      rw [show αm / 2 = (((j : ℝ) - (m : ℝ)) * Real.pi) / (2 * (n + 1 : ℝ)) by
        dsimp [αm, θj, θm]; field_simp [hden.ne']; ring]
      rcases lt_or_gt_of_ne hjm_val with hlt | hgt
      · have hltR : (j : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hlt
        have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        rw [show (((j : ℝ) - (m : ℝ)) * Real.pi) / (2 * (n + 1 : ℝ)) =
          -((((m : ℝ) - (j : ℝ)) * Real.pi) / (2 * (n + 1 : ℝ))) by ring, Real.sin_neg]
        exact neg_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi
          (div_pos (mul_pos (by linarith) Real.pi_pos) hden)
          ((div_lt_iff₀ hden).mpr (by nlinarith [Real.pi_pos]))).ne'
      · have hgtR : (m : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hgt
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        exact (Real.sin_pos_of_pos_of_lt_pi
          (div_pos (mul_pos (by linarith) Real.pi_pos) hden)
          ((div_lt_iff₀ hden).mpr (by nlinarith [Real.pi_pos]))).ne'
    have hDm : 1 + 2 * ∑ r ∈ Finset.Icc 1 n, Real.cos ((r : ℝ) * αm) =
        -((-1 : ℝ) ^ ((j : ℤ) + (m : ℤ))) := by
      rw [dirichlet_cos_sum_eq_neg_zpow n ((j : ℤ) - (m : ℤ))
        (by dsimp [αm, θj, θm]; push_cast; field_simp [hden.ne']; ring) hsin_αm,
        show (j : ℤ) + (m : ℤ) = ((j : ℤ) - (m : ℤ)) + 2 * (m : ℤ) by ring,
        zpow_add₀ (by norm_num), zpow_mul, zpow_two, neg_one_mul, neg_neg, one_zpow, mul_one]
    rw [hDp, hDm]; ring

/-- **Exact nodal reproduction**: the discrete Chebyshev expansion of any function
`f : ℝ → ℝ` at order $N$ reproduces $f(y_{N,k})$ at every node $y_{N,k}$ ($1 \le k \le N$). -/
theorem eval_halvedChebyshevPoly_chebyshevZeroCoeff {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (f : ℝ → ℝ) :
    (halvedChebyshevPoly N (chebyshevZeroCoeff N f)).eval (chebyshevOneNode N k) =
      f (chebyshevOneNode N k) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (hk1.trans hkN)
  rw [add_comm 1 n] at hkN ⊢
  let m : Fin (n + 1) := ⟨k - 1, by omega⟩
  rw [show k = m.val + 1 from (Nat.sub_add_cancel hk1).symm,
    chebyshevOneNode_succ_eq_chebyshevZeroNode, eval_halvedChebyshevPoly]
  simp_rw [chebyshevZeroCoeff_def, sum_Icc_one_succ_eq_sum_fin,
    chebyshevOneNode_succ_eq_chebyshevZeroNode]
  have hmode :
      ∑ i ∈ Finset.Icc 2 (n + 1),
          ((2 / ((n + 1 : ℕ) : ℝ)) * ∑ j : Fin (n + 1),
              f (chebyshevZeroNode n j) * (T ℝ (i - 1)).eval (chebyshevZeroNode n j)) *
            (T ℝ (i - 1)).eval (chebyshevZeroNode n m) =
        ∑ r ∈ Finset.Icc 1 n,
          ((2 / ((n + 1 : ℕ) : ℝ)) * ∑ j : Fin (n + 1),
              f (chebyshevZeroNode n j) * (T ℝ r).eval (chebyshevZeroNode n j)) *
            (T ℝ r).eval (chebyshevZeroNode n m) := by
    rw [sum_Icc_succ_shift 1 (n + 1)]
    have hIco : Finset.Ico 1 (n + 1) = Finset.Icc 1 n := rfl
    rw [hIco]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp
  rw [hmode]
  simp only [Nat.cast_one, sub_self, T_zero, Polynomial.eval_one, mul_one]
  have hswap :
      ((2 / ((n + 1 : ℕ) : ℝ)) * ∑ j : Fin (n + 1), f (chebyshevZeroNode n j)) / 2 +
          ∑ r ∈ Finset.Icc 1 n,
            ((2 / ((n + 1 : ℕ) : ℝ)) * ∑ j : Fin (n + 1),
                f (chebyshevZeroNode n j) * (T ℝ r).eval (chebyshevZeroNode n j)) *
              (T ℝ r).eval (chebyshevZeroNode n m) =
        (2 / ((n + 1 : ℕ) : ℝ)) * ∑ j : Fin (n + 1),
          f (chebyshevZeroNode n j) * ((1 / 2 : ℝ) + ∑ r ∈ Finset.Icc 1 n,
            (T ℝ r).eval (chebyshevZeroNode n j) * (T ℝ r).eval (chebyshevZeroNode n m)) := by
    simp_rw [Finset.mul_sum, Finset.sum_mul, mul_add]
    rw [Finset.sum_comm, div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring)
  rw [hswap]
  simp_rw [half_add_sum_eval_T_mul_chebyshevZeroNode n _ m, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ m)]
  have hn_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast; field_simp [hn_ne]

/-- **Clenshaw nodal exactness**: evaluating `chebyshevZeroCoeff N f` via `clenshawHalved`
reproduces `f` at every node $y_{N,k}$ ($1 \le k \le N$). -/
theorem clenshawHalved_chebyshevZeroCoeff_eq {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (f : ℝ → ℝ) :
    clenshawHalved N (chebyshevZeroCoeff N f) (chebyshevOneNode N k) =
      f (chebyshevOneNode N k) := by
  rw [clenshawHalved_eq_eval_halvedChebyshevPoly (hk1.trans hkN)]
  exact eval_halvedChebyshevPoly_chebyshevZeroCoeff hk1 hkN f

/-- **Identification with the Chebyshev-zero Lagrange projector**: for any function `f` continuous
on $[-1, 1]$, `halvedChebyshevPoly (n + 1) (chebyshevZeroCoeff (n + 1) f)` coincides on
$[-1, 1]$ with `chebyshevZeroProjector n`. -/
theorem eval_halvedChebyshevPoly_chebyshevZeroCoeff_eq_chebyshevZeroProjector (n : ℕ)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) {y : ℝ}
    (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    (halvedChebyshevPoly (n + 1) (chebyshevZeroCoeff (n + 1) f)).eval y =
      chebyshevZeroProjector n ⟨(Set.Icc (-1) 1).domRestrict f, hf.domRestrict⟩ ⟨y, hy⟩ := by
  let P := halvedChebyshevPoly (n + 1) (chebyshevZeroCoeff (n + 1) f)
  let fc : C(Set.Icc (-1 : ℝ) 1, ℝ) := ⟨(Set.Icc (-1) 1).domRestrict f, hf.domRestrict⟩
  have hP_deg : P ∈ Polynomial.degreeLE ℝ n := by
    simpa using halvedChebyshevPoly_mem_degreeLE (Nat.succ_pos n) (chebyshevZeroCoeff (n + 1) f)
  have hrepro := chebyshevZeroProjector_toContinuousMapOn n hP_deg
  have hagree : chebyshevZeroProjector n (P.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) =
      chebyshevZeroProjector n fc := by
    ext t
    rw [chebyshevZeroProjector_def, Lagrange.nodalProjector_apply, Lagrange.nodalProjector_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    change P.eval (chebyshevZeroNode n j) = f (chebyshevZeroNode n j)
    rw [← chebyshevOneNode_succ_eq_chebyshevZeroNode]
    exact eval_halvedChebyshevPoly_chebyshevZeroCoeff (Nat.succ_pos j.val)
      (Nat.succ_le_succ (Nat.lt_succ_iff.mp j.isLt)) f
  simpa [P] using DFunLike.congr_fun (hrepro.symm.trans hagree) ⟨y, hy⟩

/-- **Continuous $\mu_T$-orthogonality extraction**: for $1 \le i \le N$, the $\mu_T$-inner product
$\frac{2}{\pi} \int_{-1}^1 P_N(y; a) T_{i-1}(y)\,\mathrm{d}\mu_T(y)$ equals $a_i$. -/
theorem integral_halvedChebyshevPoly_mul_T_measureT {N i : ℕ} (hi1 : 1 ≤ i) (hiN : i ≤ N)
    (a : ℕ → ℝ) :
    (2 / Real.pi) *
        ∫ y, (halvedChebyshevPoly N a).eval y * (T ℝ (i - 1)).eval y ∂measureT =
      a i := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp_rw [eval_halvedChebyshevPoly, add_mul, Finset.sum_mul]
  rw [MeasureTheory.integral_add (integrable_measureT (by fun_prop))
      (integrable_measureT (by fun_prop)),
    MeasureTheory.integral_finsetSum _ (fun _ _ ↦ integrable_measureT (by fun_prop))]
  rcases eq_or_lt_of_le hi1 with rfl | hi2
  · simp only [Nat.cast_one, sub_self, T_zero, Polynomial.eval_one, mul_one]
    have hconst : ∫ _y : ℝ, a 1 / 2 ∂measureT = a 1 / 2 * Real.pi := by
      simpa using (MeasureTheory.integral_const_mul (a 1 / 2) (fun y ↦ (T ℝ 0).eval y)).trans
        (by rw [integral_eval_T_real_measureT_zero])
    have hsum0 : ∑ k ∈ Finset.Icc 2 N, ∫ y, a k * (T ℝ (k - 1)).eval y ∂measureT = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      rw [MeasureTheory.integral_const_mul,
        integral_eval_T_real_measureT_of_ne_zero (by omega), mul_zero]
    rw [hconst, hsum0, add_zero]; field_simp [hpi]
  · have hconst0 : ∫ y, a 1 / 2 * (T ℝ (i - 1)).eval y ∂measureT = 0 := by
      rw [MeasureTheory.integral_const_mul,
        integral_eval_T_real_measureT_of_ne_zero (by omega), mul_zero]
    rw [hconst0, zero_add]
    have hterm : ∀ k ∈ Finset.Icc 2 N,
        ∫ y, a k * (T ℝ (k - 1)).eval y * (T ℝ (i - 1)).eval y ∂measureT =
          if k = i then a i * (Real.pi / 2) else 0 := fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      simp_rw [mul_assoc, show ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) by omega,
        show ((i : ℤ) - 1) = ((i - 1 : ℕ) : ℤ) by omega]
      rw [MeasureTheory.integral_const_mul]
      by_cases hki : k = i
      · subst hki; rw [ite_eq_left rfl, integral_T_real_mul_self_measureT_of_ne_zero (by omega)]
      · rw [ite_eq_right hki, integral_eval_T_real_mul_eval_T_real_measureT_of_ne (by omega),
          mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_Icc.mpr ⟨hi2, hiN⟩)]
    field_simp [hpi]

/-- **Discrete Chebyshev coefficient recovery**: for $1 \le i \le N$, the discrete Chebyshev
transform of `halvedChebyshevPoly N a` recovers $a_i$ exactly. -/
theorem chebyshevZeroCoeff_eval_halvedChebyshevPoly {N i : ℕ} (hi1 : 1 ≤ i) (hiN : i ≤ N)
    (a : ℕ → ℝ) :
    chebyshevZeroCoeff N (fun y ↦ (halvedChebyshevPoly N a).eval y) i = a i := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (hi1.trans hiN)
  rw [add_comm 1 n] at hiN ⊢
  let Q : ℝ[X] := halvedChebyshevPoly (n + 1) a * T ℝ ((i - 1 : ℕ) : ℤ)
  have hQ_deg : Q.natDegree ≤ 2 * n + 1 := Polynomial.natDegree_mul_le.trans <| by
    have h1 := natDegree_halvedChebyshevPoly_le (n + 1) a
    rw [natDegree_T, Int.natAbs_natCast]; omega
  have hquad := integral_eval_eq_sum_chebyshevZeroNode n hQ_deg
  have hi_cast : ((i : ℤ) - 1) = ((i - 1 : ℕ) : ℤ) := by omega
  rw [chebyshevZeroCoeff_def, sum_Icc_one_succ_eq_sum_fin]
  have hsum_eq :
      ∑ j : Fin (n + 1),
          (halvedChebyshevPoly (n + 1) a).eval (chebyshevOneNode (n + 1) (j.val + 1)) *
            (T ℝ (i - 1)).eval (chebyshevOneNode (n + 1) (j.val + 1)) =
        ∑ j : Fin (n + 1), Q.eval (chebyshevZeroNode n j) :=
    Finset.sum_congr rfl fun j _ ↦ by simp [Q, hi_cast, chebyshevOneNode_succ_eq_chebyshevZeroNode]
  have hint_eq : ∫ x, Q.eval x ∂measureT =
      ∫ y, (halvedChebyshevPoly (n + 1) a).eval y * (T ℝ (i - 1)).eval y ∂measureT :=
    MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by simp [Q, hi_cast])
  have hn_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hsum_eq, ← integral_halvedChebyshevPoly_mul_T_measureT hi1 hiN a, ← hint_eq, hquad]
  push_cast; field_simp [hn_ne, Real.pi_ne_zero]

/-! ### Chebyshev product identity, orthogonal projection, and derivative/product coefficients -/

/-- **Chebyshev product identity**: for any commutative ring $R$ and all $p, q \in \mathbb{N}$,
$2 T_p T_q = T_{p+q} + T_{|p - q|}$. -/
theorem two_mul_T_mul_T {R : Type*} [CommRing R] (p q : ℕ) :
    2 * T R p * T R q = T R (p + q) + T R (Int.natAbs ((p : ℤ) - (q : ℤ))) := by
  rw [T_mul_T, ← Nat.cast_add, T_natAbs]

/-- The $i$-th continuous $\mu_T$-Chebyshev coefficient
$\hat{c}_i(f) = \frac{2}{\pi} \int_{-1}^1 f(y) T_{i-1}(y)\,\mathrm{d}\mu_T(y)$. -/
@[expose]
noncomputable def measureTChebyshevCoeff (f : ℝ → ℝ) (i : ℕ) : ℝ :=
  (2 / Real.pi) * ∫ y, f y * (T ℝ (i - 1)).eval y ∂measureT

/-- Definitional formula for `Polynomial.Chebyshev.measureTChebyshevCoeff`. -/
theorem measureTChebyshevCoeff_def (f : ℝ → ℝ) (i : ℕ) :
    measureTChebyshevCoeff f i = (2 / Real.pi) * ∫ y, f y * (T ℝ (i - 1)).eval y ∂measureT := rfl

@[simp, grind =]
theorem measureTChebyshevCoeff_zero_fun (i : ℕ) :
    measureTChebyshevCoeff (fun _ ↦ 0) i = 0 := by simp [measureTChebyshevCoeff]

/-- The order-$N$ (degree at most $N - 1$) $\mu_T$-orthogonal Chebyshev projection polynomial
$\Pi_{N-1} f = P_N(\cdot; \hat{c}(f))$. -/
@[expose]
noncomputable def measureTChebyshevPoly (N : ℕ) (f : ℝ → ℝ) : ℝ[X] :=
  halvedChebyshevPoly N (measureTChebyshevCoeff f)

/-- Definitional formula for `Polynomial.Chebyshev.measureTChebyshevPoly`. -/
theorem measureTChebyshevPoly_def (N : ℕ) (f : ℝ → ℝ) :
    measureTChebyshevPoly N f = halvedChebyshevPoly N (measureTChebyshevCoeff f) := rfl

@[simp, grind =]
theorem measureTChebyshevPoly_zero_fun (N : ℕ) :
    measureTChebyshevPoly N (fun _ ↦ 0) = 0 := by
  simp [measureTChebyshevPoly, halvedChebyshevPoly]

private lemma exists_halvedChebyshevPoly_of_mem_degreeLE {N : ℕ} (hN : 1 ≤ N) {P : ℝ[X]}
    (hP : P ∈ Polynomial.degreeLE ℝ (N - 1 : ℕ)) :
    ∃ a : ℕ → ℝ, halvedChebyshevPoly N a = P := by
  have hunit : ∀ i ≤ N - 1, IsUnit ((chebyshevTSequence ℝ) i).leadingCoeff := fun i _ ↦ by
    change IsUnit (T ℝ i).leadingCoeff
    rw [leadingCoeff_T]; exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ two_ne_zero)
  rw [← Polynomial.Sequence.span_degreeLE (chebyshevTSequence ℝ) hunit,
    show Set.Iic (N - 1) = ↑(Finset.range N) by ext i; simp; omega,
    Submodule.mem_span_image_finset_iff_exists_fun'] at hP
  obtain ⟨d, rfl⟩ := hP
  refine ⟨fun k ↦ if k = 1 then 2 * d 0 else d (k - 1), ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [halvedChebyshevPoly_def, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega),
    sum_Icc_succ_shift 1 (1 + n)]
  have h0 : Polynomial.C ((if (1 : ℕ) = 1 then 2 * d 0 else d 0) / 2) =
      d 0 • chebyshevTSequence ℝ 0 := by
    change Polynomial.C ((2 * d 0) / 2) = d 0 • T ℝ 0
    rw [T_zero, Algebra.smul_def, Polynomial.algebraMap_eq, mul_one]; congr 1; ring
  rw [h0]
  refine congr_arg _ (Finset.sum_congr rfl fun r hr ↦ ?_)
  rw [Finset.mem_Ico] at hr
  change Polynomial.C (if r + 1 = 1 then 2 * d 0 else d r) * T ℝ (((r + 1 : ℕ) : ℤ) - 1) =
    d r • T ℝ r
  rw [ite_eq_right (by omega : r + 1 ≠ 1), show (((r + 1 : ℕ) : ℤ) - 1) = (r : ℤ) by omega,
    Algebra.smul_def, Polynomial.algebraMap_eq]

/-- **Polynomial reproduction for $\mu_T$-orthogonal Chebyshev projection**: for $N \ge 1$, every
polynomial $P \in \mathbb{R}[X]$ of degree at most $N - 1$ satisfies
`measureTChebyshevPoly N (fun y ↦ P.eval y) = P`. -/
theorem measureTChebyshevPoly_eval_eq_self {N : ℕ} (hN : 1 ≤ N) {P : ℝ[X]}
    (hP : P ∈ Polynomial.degreeLE ℝ (N - 1 : ℕ)) :
    measureTChebyshevPoly N (fun y ↦ P.eval y) = P := by
  obtain ⟨a, rfl⟩ := exists_halvedChebyshevPoly_of_mem_degreeLE hN hP
  rw [measureTChebyshevPoly_def]
  exact halvedChebyshevPoly_congr hN fun k hk1 hkN ↦
    integral_halvedChebyshevPoly_mul_T_measureT hk1 hkN a

/-- **Existence of Chebyshev derivative coefficients**: for any $N \in \mathbb{N}$ and
`a : ℕ → ℝ`, the derivative `(halvedChebyshevPoly N a).derivative` is again of the form
`halvedChebyshevPoly N b` with $b_k = 0$ for all $k \ge N$. -/
theorem exists_deriv_halvedChebyshevPoly (N : ℕ) (a : ℕ → ℝ) :
    ∃ b : ℕ → ℝ, (∀ k, N ≤ k → b k = 0) ∧
      (halvedChebyshevPoly N a).derivative = halvedChebyshevPoly N b := by
  by_cases hN2 : N ≤ 1
  · refine ⟨fun _ ↦ 0, fun _ _ ↦ rfl, ?_⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hN2 with rfl | rfl <;> simp
  · have hQ_nat : (halvedChebyshevPoly N a).derivative.natDegree ≤ N - 2 := by
      have hd := Polynomial.natDegree_derivative_le (halvedChebyshevPoly N a)
      have hp := natDegree_halvedChebyshevPoly_le N a
      omega
    have hQ_deg : (halvedChebyshevPoly N a).derivative ∈ Polynomial.degreeLE ℝ (N - 2 : ℕ) :=
      Polynomial.mem_degreeLE.mpr (Polynomial.degree_le_natDegree.trans
        (WithBot.coe_le_coe.mpr hQ_nat))
    let Q := (halvedChebyshevPoly N a).derivative
    have hrepro := measureTChebyshevPoly_eval_eq_self (N := N - 1) (by omega)
      (by simpa [show N - 1 - 1 = N - 2 by omega] using hQ_deg)
    let b : ℕ → ℝ := fun k ↦ if k < N then measureTChebyshevCoeff (fun y ↦ Q.eval y) k else 0
    refine ⟨b, fun k hk ↦ ite_eq_right (Nat.not_lt.mpr hk), ?_⟩
    rw [← hrepro, measureTChebyshevPoly_def, halvedChebyshevPoly_def (N - 1),
      halvedChebyshevPoly_def N b,
      show b 1 = measureTChebyshevCoeff (fun y ↦ Q.eval y) 1 from ite_eq_left (by omega)]
    congr 1
    rw [show Finset.Icc 2 N = insert N (Finset.Icc 2 (N - 1)) by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp; omega),
      show b N = 0 from ite_eq_right (lt_irrefl N), Polynomial.C_0, zero_mul, zero_add]
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      rw [show b k = measureTChebyshevCoeff (fun y ↦ Q.eval y) k from ite_eq_left (by omega)]

private lemma integral_halvedChebyshevPoly_mul_T_eq_coeff {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    {c : ℕ → ℝ} (hc : ∀ k, N < k → c k = 0) :
    (2 / Real.pi) * ∫ y, (halvedChebyshevPoly N c).eval y * (T ℝ (m - 1)).eval y ∂measureT =
      c m := by
  by_cases hmN : m ≤ N
  · exact integral_halvedChebyshevPoly_mul_T_measureT hm hmN c
  · rw [hc m (Nat.lt_of_not_ge hmN)]
    simp_rw [eval_halvedChebyshevPoly, add_mul, Finset.sum_mul]
    rw [MeasureTheory.integral_add (integrable_measureT (by fun_prop))
        (integrable_measureT (by fun_prop)),
      MeasureTheory.integral_finsetSum _ (fun _ _ ↦ integrable_measureT (by fun_prop))]
    have h0 : ∫ y, c 1 / 2 * (T ℝ (m - 1)).eval y ∂measureT = 0 := by
      rw [MeasureTheory.integral_const_mul,
        integral_eval_T_real_measureT_of_ne_zero (by omega), mul_zero]
    have hsum : ∑ k ∈ Finset.Icc 2 N,
        ∫ y, c k * (T ℝ (k - 1)).eval y * (T ℝ (m - 1)).eval y ∂measureT = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      simp_rw [mul_assoc, show ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) by omega,
        show ((m : ℤ) - 1) = ((m - 1 : ℕ) : ℤ) by omega]
      rw [MeasureTheory.integral_const_mul,
        integral_eval_T_real_mul_eval_T_real_measureT_of_ne (by omega), mul_zero]
    rw [h0, hsum, add_zero, mul_zero]

/-- **Chebyshev derivative-coefficient recurrence**: if $N \ge 1$, $a_k = 0$ for $k > N$,
$b_k = 0$ for $k \ge N$, and `(halvedChebyshevPoly N a).derivative = halvedChebyshevPoly N b`,
then $2(k - 1)a_k = b_{k-1} - b_{k+1}$ for all $k \ge 2$ and
$2(k - 1)a_k = b_{|k-2|+1} - b_{k+1}$ for all $k \ge 1$. -/
theorem two_mul_sub_one_mul_coeff_eq_sub_deriv_coeff {N : ℕ} (hN : 1 ≤ N) {a b : ℕ → ℝ}
    (ha : ∀ k, N < k → a k = 0) (hb : ∀ k, N ≤ k → b k = 0)
    (hderiv : (halvedChebyshevPoly N a).derivative = halvedChebyshevPoly N b) :
    (∀ k : ℕ, 2 ≤ k → 2 * ((k : ℝ) - 1) * a k = b (k - 1) - b (k + 1)) ∧
      (∀ k : ℕ, 1 ≤ k →
        2 * ((k : ℝ) - 1) * a k = b (Int.natAbs ((k : ℤ) - 2) + 1) - b (k + 1)) := by
  have hrefl : ∀ k : ℕ, 1 ≤ k →
      2 * ((k : ℝ) - 1) * a k = b (Int.natAbs ((k : ℤ) - 2) + 1) - b (k + 1) := by
    intro k hk1
    let P := halvedChebyshevPoly N a
    let Q := halvedChebyshevPoly N b
    have hb_gt : ∀ m, N < m → b m = 0 := fun m hm ↦ hb m hm.le
    have ha_k := integral_halvedChebyshevPoly_mul_T_eq_coeff hN hk1 ha
    have hb_l := integral_halvedChebyshevPoly_mul_T_eq_coeff hN
      (m := Int.natAbs ((k : ℤ) - 2) + 1) (by omega) hb_gt
    have hb_r := integral_halvedChebyshevPoly_mul_T_eq_coeff hN (m := k + 1) (by omega) hb_gt
    rw [← ha_k, ← hb_l, ← hb_r, ← mul_sub]
    have hdiff_int :
        (∫ y, Q.eval y * (T ℝ (↑(Int.natAbs ((k : ℤ) - 2) + 1) - 1)).eval y ∂measureT) -
            (∫ y, Q.eval y * (T ℝ (↑(k + 1) - 1)).eval y ∂measureT) =
          ∫ θ in (0 : ℝ)..Real.pi,
            2 * P.derivative.eval (Real.cos θ) * Real.sin θ * Real.sin (((k : ℝ) - 1) * θ) := by
      rw [← MeasureTheory.integral_sub (integrable_measureT (by fun_prop))
          (integrable_measureT (by fun_prop)), integral_measureT_eq_integral_cos]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hQ : Q = P.derivative := hderiv.symm
      have hT1 : T ℝ (↑(Int.natAbs ((k : ℤ) - 2) + 1) - 1) = T ℝ ((k : ℤ) - 2) := by
        rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]; exact T_natAbs ℝ ((k : ℤ) - 2)
      have hT2 : T ℝ (↑(k + 1) - 1) = T ℝ (k : ℤ) := by
        rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      rw [hQ, hT1, hT2, ← mul_sub, T_real_cos, T_real_cos, Real.cos_sub_cos,
        show ((((k : ℤ) - 2 : ℤ) : ℝ) * θ + ((k : ℤ) : ℝ) * θ) / 2 = ((k : ℝ) - 1) * θ by
          push_cast; ring,
        show ((((k : ℤ) - 2 : ℤ) : ℝ) * θ - ((k : ℤ) : ℝ) * θ) / 2 = -θ by push_cast; ring,
        Real.sin_neg]
      ring
    have hcos_int :
        ∫ y, P.eval y * (T ℝ (k - 1)).eval y ∂measureT =
          ∫ θ in (0 : ℝ)..Real.pi, P.eval (Real.cos θ) * Real.cos (((k : ℝ) - 1) * θ) := by
      rw [integral_measureT_eq_integral_cos]
      exact intervalIntegral.integral_congr fun θ _ ↦ by rw [T_real_cos]; congr 2; push_cast; ring
    let F : ℝ → ℝ := fun θ ↦ -2 * P.eval (Real.cos θ) * Real.sin (((k : ℝ) - 1) * θ)
    let f' : ℝ → ℝ := fun θ ↦
      2 * P.derivative.eval (Real.cos θ) * Real.sin θ * Real.sin (((k : ℝ) - 1) * θ) -
        2 * ((k : ℝ) - 1) * (P.eval (Real.cos θ) * Real.cos (((k : ℝ) - 1) * θ))
    have hF_deriv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt F (f' θ) θ := fun θ _ ↦ by
      have hd1 := ((P.hasDerivAt (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)).const_mul (-2)
      have hd2 := (Real.hasDerivAt_sin _).comp θ
        (by simpa using (hasDerivAt_id θ).const_mul ((k : ℝ) - 1))
      exact (hd1.mul hd2).congr_deriv (by dsimp [f']; ring)
    have hf'_int := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
      ((by fun_prop : Continuous f').intervalIntegrable _ _)
    have hFpi : F Real.pi = 0 := by
      dsimp [F]
      rw [show ((k : ℝ) - 1) * Real.pi = (((k : ℤ) - 1 : ℤ) : ℝ) * Real.pi by push_cast; rfl,
        Real.sin_int_mul_pi, mul_zero]
    rw [show F 0 = 0 by simp [F], hFpi, sub_zero] at hf'_int
    have hsplit_int := intervalIntegral.integral_sub
      (a := (0 : ℝ)) (b := Real.pi) (μ := MeasureTheory.volume)
      ((by fun_prop : Continuous fun θ ↦
        2 * P.derivative.eval (Real.cos θ) * Real.sin θ *
          Real.sin (((k : ℝ) - 1) * θ)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun θ ↦
        2 * ((k : ℝ) - 1) *
          (P.eval (Real.cos θ) * Real.cos (((k : ℝ) - 1) * θ))).intervalIntegrable _ _)
    change ∫ θ in (0 : ℝ)..Real.pi, f' θ = _ - _ at hsplit_int
    rw [hf'_int, intervalIntegral.integral_const_mul] at hsplit_int
    dsimp only [P, Q] at hdiff_int hcos_int
    rw [hdiff_int, sub_eq_zero.mp hsplit_int.symm, hcos_int]; ring
  refine ⟨fun k hk2 ↦ ?_, hrefl⟩
  rw [← show Int.natAbs ((k : ℤ) - 2) + 1 = k - 1 by omega]
  exact hrefl k (by omega)

-- Sharpness witness at $k = 1$: for $P = T_2 = 2X^2 - 1$ ($N = 3$, $a_3 = 1$), the derivative is
-- $P' = 4 T_1$ ($b_2 = 4$), so under zero-extension $b_0 = 0$ one has
-- $b_0 - b_2 = -4 \ne 0 = 2(1 - 1)a_1$.
private theorem deriv_halvedChebyshevPoly_T_two_witness :
    let a : ℕ → ℝ := fun k ↦ if k = 3 then 1 else 0
    let b : ℕ → ℝ := fun k ↦ if k = 2 then 4 else 0
    halvedChebyshevPoly 3 a = T ℝ 2 ∧
      (∀ k, 3 < k → a k = 0) ∧
      (∀ k, 3 ≤ k → b k = 0) ∧
      (halvedChebyshevPoly 3 a).derivative = halvedChebyshevPoly 3 b ∧
      b 0 = 0 ∧ b 2 = 4 ∧ b 0 - b 2 = -4 ∧
      2 * ((1 : ℝ) - 1) * a 1 ≠ b 0 - b 2 := by
  intro a b
  have hIcc : Finset.Icc 2 3 = {2, 3} := by decide
  have ha_poly : halvedChebyshevPoly 3 a = T ℝ 2 := by
    rw [halvedChebyshevPoly_def, hIcc, Finset.sum_pair (by decide)]; simp [a]
  have hb_poly : halvedChebyshevPoly 3 b = 4 * Polynomial.X := by
    rw [halvedChebyshevPoly_def, hIcc, Finset.sum_pair (by decide)]; simp [b, Polynomial.C_ofNat]
  have hderiv : (T ℝ 2).derivative = 4 * Polynomial.X := by
    rw [T_two, Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_mul,
      Polynomial.derivative_ofNat, Polynomial.derivative_X_pow]
    simp only [zero_mul, zero_add, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, sub_zero,
      Polynomial.C_ofNat]
    ring
  refine ⟨ha_poly, fun k hk ↦ ite_eq_right (by omega), fun k hk ↦ ite_eq_right (by omega),
    by rw [ha_poly, hb_poly, hderiv], rfl, rfl, by norm_num [b], by norm_num [a, b]⟩

/-- Explicit truncated Chebyshev product coefficients $d_k^{(N)}(c, a)$ for the product
$P_N(y; c) P_N(y; a)$ projected onto modes $1 \le k \le N$. -/
@[expose]
noncomputable def chebyshevTruncatedMulCoeff (N : ℕ) (c a : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k = 1 then (1 / 2) * c 1 * a 1 + ∑ i ∈ Finset.Icc 2 N, c i * a i
  else if k = 2 then (1 / 2) * ∑ i ∈ Finset.Icc 2 N, (c i * a (i - 1) + c (i - 1) * a i)
  else if 3 ≤ k ∧ k ≤ N then
    (1 / 2) * ∑ i ∈ Finset.Icc 2 (k - 1), c i * a (k + 1 - i) +
      (1 / 2) * ∑ i ∈ Finset.Icc k N, (c i * a (i - k + 1) + c (i - k + 1) * a i)
  else 0

/-- Definitional formula for `Polynomial.Chebyshev.chebyshevTruncatedMulCoeff`. -/
theorem chebyshevTruncatedMulCoeff_def (N : ℕ) (c a : ℕ → ℝ) (k : ℕ) :
    chebyshevTruncatedMulCoeff N c a k =
      if k = 1 then (1 / 2) * c 1 * a 1 + ∑ i ∈ Finset.Icc 2 N, c i * a i
      else if k = 2 then (1 / 2) * ∑ i ∈ Finset.Icc 2 N, (c i * a (i - 1) + c (i - 1) * a i)
      else if 3 ≤ k ∧ k ≤ N then
        (1 / 2) * ∑ i ∈ Finset.Icc 2 (k - 1), c i * a (k + 1 - i) +
          (1 / 2) * ∑ i ∈ Finset.Icc k N, (c i * a (i - k + 1) + c (i - k + 1) * a i)
      else 0 := rfl

@[simp, grind =]
theorem chebyshevTruncatedMulCoeff_zero (N : ℕ) (c a : ℕ → ℝ) :
    chebyshevTruncatedMulCoeff N c a 0 = 0 := by simp [chebyshevTruncatedMulCoeff]

@[simp, grind =]
theorem chebyshevTruncatedMulCoeff_one (N : ℕ) (c a : ℕ → ℝ) :
    chebyshevTruncatedMulCoeff N c a 1 =
      (1 / 2) * c 1 * a 1 + ∑ i ∈ Finset.Icc 2 N, c i * a i := by
  simp [chebyshevTruncatedMulCoeff]

@[simp, grind =]
theorem chebyshevTruncatedMulCoeff_two (N : ℕ) (c a : ℕ → ℝ) :
    chebyshevTruncatedMulCoeff N c a 2 =
      (1 / 2) * ∑ i ∈ Finset.Icc 2 N, (c i * a (i - 1) + c (i - 1) * a i) := by
  simp [chebyshevTruncatedMulCoeff]

/-- Formula for `chebyshevTruncatedMulCoeff` when $3 \le k \le N$. -/
theorem chebyshevTruncatedMulCoeff_of_three_le {N k : ℕ} (hk3 : 3 ≤ k) (hkN : k ≤ N)
    (c a : ℕ → ℝ) :
    chebyshevTruncatedMulCoeff N c a k =
      (1 / 2) * ∑ i ∈ Finset.Icc 2 (k - 1), c i * a (k + 1 - i) +
        (1 / 2) * ∑ i ∈ Finset.Icc k N, (c i * a (i - k + 1) + c (i - k + 1) * a i) := by
  rw [chebyshevTruncatedMulCoeff_def, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left ⟨hk3, hkN⟩]

/-- Vanishing of `chebyshevTruncatedMulCoeff N c a k` for $k > N$ when $N \ge 1$. -/
theorem chebyshevTruncatedMulCoeff_of_gt {N k : ℕ} (hN : 1 ≤ N) (hk : N < k) (c a : ℕ → ℝ) :
    chebyshevTruncatedMulCoeff N c a k = 0 := by
  rw [chebyshevTruncatedMulCoeff_def, ite_eq_right (by omega)]
  by_cases hk2 : k = 2
  · subst hk2
    have hN1 : N = 1 := by omega
    subst hN1; simp
  · rw [ite_eq_right hk2, ite_eq_right (by omega)]

private lemma chebyshevTruncatedMulCoeff_of_two_le {N k : ℕ} (hk2 : 2 ≤ k) (hkN : k ≤ N)
    (c a : ℕ → ℝ) :
    chebyshevTruncatedMulCoeff N c a k =
      (1 / 2) * ∑ i ∈ Finset.Icc 2 (k - 1), c i * a (k + 1 - i) +
        (1 / 2) * ∑ i ∈ Finset.Icc k N, (c i * a (i - k + 1) + c (i - k + 1) * a i) := by
  rcases eq_or_lt_of_le hk2 with rfl | hk3
  · simp only [chebyshevTruncatedMulCoeff_two,
      Finset.Icc_eq_empty (by decide : ¬ (2 ≤ 1)), Finset.sum_empty, mul_zero, zero_add]
    refine congr_arg _ (Finset.sum_congr rfl fun i hi ↦ ?_)
    rw [Finset.mem_Icc] at hi; rw [show i - 2 + 1 = i - 1 by omega]
  · exact chebyshevTruncatedMulCoeff_of_three_le hk3 hkN c a

private noncomputable def halvedCoeffAux (c : ℕ → ℝ) (p : ℕ) : ℝ :=
  if p = 0 then c 1 / 2 else c (p + 1)

private lemma eval_halvedChebyshevPoly_eq_sum_range {N : ℕ} (hN : 1 ≤ N) (c : ℕ → ℝ) (y : ℝ) :
    (halvedChebyshevPoly N c).eval y =
      ∑ p ∈ Finset.range N, halvedCoeffAux c p * (T ℝ p).eval y := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [eval_halvedChebyshevPoly, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega),
    sum_Icc_succ_shift 1 (1 + n),
    show halvedCoeffAux c 0 * (T ℝ (0 : ℕ)).eval y = c 1 / 2 by simp [halvedCoeffAux]]
  refine congr_arg _ (Finset.sum_congr rfl fun p hp ↦ ?_)
  rw [Finset.mem_Ico] at hp
  simp [halvedCoeffAux, ite_eq_right (by omega : p ≠ 0)]

private lemma two_div_pi_integral_T_mul_T_of_pos (m : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    (2 / Real.pi) * ∫ y, (T ℝ m).eval y * (T ℝ r).eval y ∂measureT =
      if m = r then 1 else 0 := by
  by_cases hmr : m = r
  · subst hmr
    rw [ite_eq_left rfl, integral_T_real_mul_self_measureT_of_ne_zero (by omega)]
    field_simp [Real.pi_ne_zero]
  · rw [ite_eq_right hmr, integral_eval_T_real_mul_eval_T_real_measureT_of_ne hmr, mul_zero]

private lemma two_div_pi_integral_triple_T (p q : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    (2 / Real.pi) * ∫ y, ((T ℝ p).eval y * (T ℝ q).eval y) * (T ℝ r).eval y ∂measureT =
      (1 / 2 : ℝ) *
        ((if p + q = r then 1 else 0) + (if p = q + r then 1 else 0) +
          (if q = p + r then 1 else 0)) := by
  have hprod : ∀ y : ℝ, ((T ℝ p).eval y * (T ℝ q).eval y) * (T ℝ r).eval y =
      (1 / 2 : ℝ) * ((T ℝ (p + q)).eval y * (T ℝ r).eval y +
        (T ℝ (Int.natAbs ((p : ℤ) - (q : ℤ)))).eval y * (T ℝ r).eval y) := fun y ↦ by
    have h := congr_arg (Polynomial.eval y) (two_mul_T_mul_T (R := ℝ) p q)
    simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_add] at h
    linear_combination (1 / 2 : ℝ) * (T ℝ r).eval y * h
  simp_rw [hprod]
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_add (integrable_measureT (by fun_prop))
      (integrable_measureT (by fun_prop)),
    mul_left_comm (2 / Real.pi), mul_add, ← Nat.cast_add,
    two_div_pi_integral_T_mul_T_of_pos (p + q) hr,
    two_div_pi_integral_T_mul_T_of_pos (Int.natAbs ((p : ℤ) - (q : ℤ))) hr]
  congr 1; rw [add_assoc]; congr 1
  by_cases hpq : p = q + r
  · rw [ite_eq_left (show Int.natAbs ((p : ℤ) - (q : ℤ)) = r by omega), ite_eq_left hpq,
      ite_eq_right (show ¬ (q = p + r) by omega), add_zero]
  · by_cases hqp : q = p + r
    · rw [ite_eq_left (show Int.natAbs ((p : ℤ) - (q : ℤ)) = r by omega), ite_eq_right hpq,
        ite_eq_left hqp, zero_add]
    · rw [ite_eq_right (show Int.natAbs ((p : ℤ) - (q : ℤ)) ≠ r by omega), ite_eq_right hpq,
        ite_eq_right hqp, add_zero]

/-- **Exact truncated Chebyshev product coefficients**: for $1 \le k \le N$, the $k$-th
$\mu_T$-Chebyshev coefficient of $P_N(\cdot; c) \cdot P_N(\cdot; a)$ equals
`chebyshevTruncatedMulCoeff N c a k`. -/
theorem measureTChebyshevCoeff_mul_halvedChebyshevPoly {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (c a : ℕ → ℝ) :
    measureTChebyshevCoeff
        (fun y ↦ (halvedChebyshevPoly N c * halvedChebyshevPoly N a).eval y) k =
      chebyshevTruncatedMulCoeff N c a k := by
  have hN : 1 ≤ N := hk1.trans hkN
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hexpand : ∀ y : ℝ,
      (halvedChebyshevPoly N c * halvedChebyshevPoly N a).eval y * (T ℝ (k - 1)).eval y =
        ∑ p ∈ Finset.range N, ∑ q ∈ Finset.range N, halvedCoeffAux c p * halvedCoeffAux a q *
          (((T ℝ p).eval y * (T ℝ q).eval y) * (T ℝ (k - 1)).eval y) := fun y ↦ by
    rw [Polynomial.eval_mul, eval_halvedChebyshevPoly_eq_sum_range hN c y,
      eval_halvedChebyshevPoly_eq_sum_range hN a y, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [measureTChebyshevCoeff_def]; simp_rw [hexpand]
  rw [MeasureTheory.integral_finsetSum _ (fun _ _ ↦ integrable_measureT (by fun_prop)),
    Finset.mul_sum]
  have hinner : ∀ p ∈ Finset.range N,
      (2 / Real.pi) * ∫ y, ∑ q ∈ Finset.range N, halvedCoeffAux c p * halvedCoeffAux a q *
          (((T ℝ p).eval y * (T ℝ q).eval y) * (T ℝ (k - 1)).eval y) ∂measureT =
        ∑ q ∈ Finset.range N, halvedCoeffAux c p * halvedCoeffAux a q *
          ((2 / Real.pi) *
            ∫ y, ((T ℝ p).eval y * (T ℝ q).eval y) * (T ℝ (k - 1)).eval y ∂measureT) := fun p _ ↦ by
    rw [MeasureTheory.integral_finsetSum _ (fun _ _ ↦ integrable_measureT (by fun_prop)),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [MeasureTheory.integral_const_mul]; ring
  rw [Finset.sum_congr rfl hinner]
  rcases eq_or_lt_of_le hk1 with rfl | hk2
  · rw [chebyshevTruncatedMulCoeff_one]
    have hdiag : ∀ p ∈ Finset.range N,
        ∑ q ∈ Finset.range N, halvedCoeffAux c p * halvedCoeffAux a q *
            ((2 / Real.pi) * ∫ y, ((T ℝ p).eval y * (T ℝ q).eval y) *
              (T ℝ (((1 : ℕ) : ℤ) - 1)).eval y ∂measureT) =
          if p = 0 then (1 / 2) * c 1 * a 1 else c (p + 1) * a (p + 1) := fun p hp ↦ by
      have hq_term : ∀ q ∈ Finset.range N,
          halvedCoeffAux c p * halvedCoeffAux a q * ((2 / Real.pi) *
              ∫ y, ((T ℝ p).eval y * (T ℝ q).eval y) *
                (T ℝ (((1 : ℕ) : ℤ) - 1)).eval y ∂measureT) =
            if q = p then halvedCoeffAux c p * halvedCoeffAux a p * (if p = 0 then 2 else 1)
            else 0 := fun q _ ↦ by
        simp only [Nat.cast_one, sub_self, T_zero, Polynomial.eval_one, mul_one]
        by_cases hqp : q = p
        · subst hqp; rw [ite_eq_left rfl]
          by_cases hp0 : q = 0
          · subst hp0; simp only [↓reduceIte, Nat.cast_zero,
              integral_eval_T_real_mul_self_measureT_zero]; field_simp [hpi]
          · simp only [hp0, ↓reduceIte, integral_T_real_mul_self_measureT_of_ne_zero hp0]
            field_simp [hpi]
        · rw [ite_eq_right hqp, integral_eval_T_real_mul_eval_T_real_measureT_of_ne (Ne.symm hqp),
            mul_zero, mul_zero]
      rw [Finset.sum_congr rfl hq_term, Finset.sum_ite_eq', ite_eq_left hp]
      by_cases hp0 : p = 0
      · subst hp0; simp [halvedCoeffAux]; ring
      · simp [halvedCoeffAux, hp0]
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hN
    rw [Finset.sum_congr rfl hdiag, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (by omega), sum_Icc_succ_shift 1 (1 + n)]
    simp only [↓reduceIte]
    refine congr_arg _ (Finset.sum_congr rfl fun p hp ↦ ?_)
    rw [Finset.mem_Ico] at hp; exact ite_eq_right (by omega : p ≠ 0)
  · rw [chebyshevTruncatedMulCoeff_of_two_le hk2 hkN]
    let r : ℕ := k - 1
    have hr1 : 1 ≤ r := by omega
    simp_rw [show ((k : ℤ) - 1) = (r : ℤ) by omega, two_div_pi_integral_triple_T _ _ hr1]
    have hsplit3 :
        ∑ p ∈ Finset.range N, ∑ q ∈ Finset.range N, halvedCoeffAux c p * halvedCoeffAux a q *
            ((1 / 2 : ℝ) * ((if p + q = r then 1 else 0) + (if p = q + r then 1 else 0) +
              (if q = p + r then 1 else 0))) =
          (1 / 2 : ℝ) *
            ((∑ p ∈ Finset.range N, ∑ q ∈ Finset.range N,
                if q = r - p ∧ p ≤ r then halvedCoeffAux c p * halvedCoeffAux a q else 0) +
              (∑ p ∈ Finset.range N, ∑ q ∈ Finset.range N,
                if q = p - r ∧ r ≤ p then halvedCoeffAux c p * halvedCoeffAux a q else 0) +
              (∑ q ∈ Finset.range N, ∑ p ∈ Finset.range N,
                if p = q - r ∧ r ≤ q then halvedCoeffAux c p * halvedCoeffAux a q else 0)) := by
      rw [Finset.sum_comm (f := fun q p ↦
          if p = q - r ∧ r ≤ q then halvedCoeffAux c p * halvedCoeffAux a q else 0),
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp only [show (p + q = r) ↔ (q = r - p ∧ p ≤ r) by omega,
        show (p = q + r) ↔ (q = p - r ∧ r ≤ p) by omega,
        show (q = p + r) ↔ (p = q - r ∧ r ≤ q) by omega]
      split_ifs <;> ring
    rw [hsplit3]
    have hS1 :
        ∑ p ∈ Finset.range N, ∑ q ∈ Finset.range N,
            (if q = r - p ∧ p ≤ r then halvedCoeffAux c p * halvedCoeffAux a q else 0) =
          (c 1 / 2) * a k + c k * (a 1 / 2) +
            ∑ i ∈ Finset.Icc 2 (k - 1), c i * a (k + 1 - i) := by
      have hinner1 : ∀ p ∈ Finset.range N,
          ∑ q ∈ Finset.range N,
              (if q = r - p ∧ p ≤ r then halvedCoeffAux c p * halvedCoeffAux a q else 0) =
            if p ≤ r then halvedCoeffAux c p * halvedCoeffAux a (r - p) else 0 := fun p _ ↦ by
        by_cases hpr : p ≤ r
        · simp only [hpr, and_true, Finset.sum_ite_eq', Finset.mem_range,
            show r - p < N by omega, ↓reduceIte]
        · simp [hpr]
      rw [Finset.sum_congr rfl hinner1, ← Finset.sum_filter,
        show Finset.filter (fun p ↦ p ≤ r) (Finset.range N) =
            insert 0 (insert r (Finset.Ico 1 r)) by
          ext p; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
            Finset.mem_Ico]; omega,
        Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
      simp only [halvedCoeffAux, ↓reduceIte, Nat.sub_zero, show r ≠ 0 by omega, Nat.sub_self,
        show r + 1 = k by omega]
      have hmid :
          ∑ p ∈ Finset.Ico 1 r,
              (if p = 0 then c 1 / 2 else c (p + 1)) *
                (if r - p = 0 then a 1 / 2 else a (r - p + 1)) =
            ∑ i ∈ Finset.Icc 2 (k - 1), c i * a (k + 1 - i) := by
        rw [sum_Icc_succ_shift 1 (k - 1), show k - 1 = r from rfl]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [Finset.mem_Ico] at hp
        rw [ite_eq_right (by omega), ite_eq_right (by omega),
          show r - p + 1 = k + 1 - (p + 1) by omega]
      rw [hmid]; ring
    have hS2 : ∀ u v : ℕ → ℝ,
        ∑ p ∈ Finset.range N, ∑ q ∈ Finset.range N,
            (if q = p - r ∧ r ≤ p then halvedCoeffAux u p * halvedCoeffAux v q else 0) =
          u k * (v 1 / 2) + ∑ i ∈ Finset.Icc (k + 1) N, u i * v (i - k + 1) := fun u v ↦ by
      have hinner2 : ∀ p ∈ Finset.range N,
          ∑ q ∈ Finset.range N,
              (if q = p - r ∧ r ≤ p then halvedCoeffAux u p * halvedCoeffAux v q else 0) =
            if r ≤ p then halvedCoeffAux u p * halvedCoeffAux v (p - r) else 0 := fun p hp ↦ by
        rw [Finset.mem_range] at hp
        by_cases hpr : r ≤ p
        · simp only [hpr, and_true, Finset.sum_ite_eq', Finset.mem_range,
            show p - r < N by omega, ↓reduceIte]
        · simp [hpr]
      rw [Finset.sum_congr rfl hinner2, ← Finset.sum_filter,
        show Finset.filter (fun p ↦ r ≤ p) (Finset.range N) = insert r (Finset.Ico k N) by
          ext p; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
            Finset.mem_Ico]; omega,
        Finset.sum_insert (by simp; omega), sum_Icc_succ_shift k N]
      simp only [halvedCoeffAux, show r ≠ 0 by omega, ↓reduceIte, Nat.sub_self,
        show r + 1 = k by omega]
      refine congr_arg _ (Finset.sum_congr rfl fun p hp ↦ ?_)
      rw [Finset.mem_Ico] at hp
      rw [ite_eq_right (by omega), ite_eq_right (by omega),
        show p - r + 1 = p + 1 - k + 1 by omega]
    have hS3 :
        ∑ q ∈ Finset.range N, ∑ p ∈ Finset.range N,
            (if p = q - r ∧ r ≤ q then halvedCoeffAux c p * halvedCoeffAux a q else 0) =
          (c 1 / 2) * a k + ∑ i ∈ Finset.Icc (k + 1) N, c (i - k + 1) * a i := by
      have hcomm :
          ∑ q ∈ Finset.range N, ∑ p ∈ Finset.range N,
              (if p = q - r ∧ r ≤ q then halvedCoeffAux c p * halvedCoeffAux a q else 0) =
            ∑ q ∈ Finset.range N, ∑ p ∈ Finset.range N,
              (if p = q - r ∧ r ≤ q then halvedCoeffAux a q * halvedCoeffAux c p else 0) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
      rw [hcomm, hS2 a c]
      exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
    rw [hS1, hS2 c a, hS3,
      show Finset.Icc k N = insert k (Finset.Icc (k + 1) N) by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), Nat.sub_self, zero_add, Finset.sum_add_distrib]
    ring

/-- **Polynomial form of the truncated Chebyshev product**: for every $N \in \mathbb{N}$,
the order-$N$ $\mu_T$-orthogonal Chebyshev projection of $P_N(\cdot; c) \cdot P_N(\cdot; a)$ equals
`halvedChebyshevPoly N (chebyshevTruncatedMulCoeff N c a)`. -/
theorem measureTChebyshevPoly_mul_halvedChebyshevPoly (N : ℕ) (c a : ℕ → ℝ) :
    measureTChebyshevPoly N
        (fun y ↦ (halvedChebyshevPoly N c * halvedChebyshevPoly N a).eval y) =
      halvedChebyshevPoly N (chebyshevTruncatedMulCoeff N c a) := by
  rw [measureTChebyshevPoly_def]
  rcases eq_or_ne N 0 with rfl | hN0
  · simp only [halvedChebyshevPoly_zero, chebyshevTruncatedMulCoeff_one]
    congr 2
    rw [measureTChebyshevCoeff_def]
    simp only [Finset.Icc_eq_empty (by decide : ¬ (2 ≤ 0)), Finset.sum_empty, add_zero,
      Polynomial.eval_mul, Polynomial.eval_C, Nat.cast_one, sub_self,
      T_zero, Polynomial.eval_one, mul_one]
    have hconst : ∫ _y : ℝ, c 1 / 2 * (a 1 / 2) ∂measureT =
        (c 1 / 2 * (a 1 / 2)) * Real.pi := by
      simpa using (MeasureTheory.integral_const_mul (c 1 / 2 * (a 1 / 2))
        (fun y ↦ (T ℝ 0).eval y)).trans (by rw [integral_eval_T_real_measureT_zero])
    rw [hconst]; field_simp [Real.pi_ne_zero]
  · exact halvedChebyshevPoly_congr (Nat.one_le_iff_ne_zero.mpr hN0) fun k hk1 hkN ↦
      measureTChebyshevCoeff_mul_halvedChebyshevPoly hk1 hkN c a

/-! ### Uniform coefficient, operator-norm, and near-best error bounds -/

/-- **Uniform bound on $\mu_T$-Chebyshev coefficients**: if `f` is continuous on $[-1, 1]$ with
$|f(y)| \le M$ on $[-1, 1]$ ($M \ge 0$), then $|\hat{c}_i(f)| \le 2M$ for every $i \ge 1$. -/
theorem abs_measureTChebyshevCoeff_le {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1))
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |f y| ≤ M) {i : ℕ} (hi : 1 ≤ i) :
    |measureTChebyshevCoeff f i| ≤ 2 * M := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [measureTChebyshevCoeff_def, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / Real.pi)]
  simp_rw [show (((1 + m : ℕ) : ℤ) - 1) = (m : ℤ) by omega]
  have hint_norm :
      |∫ y, f y * (T ℝ m).eval y ∂measureT| ≤ ∫ y, |f y * (T ℝ m).eval y| ∂measureT := by
    simpa only [Real.norm_eq_abs] using
      MeasureTheory.norm_integral_le_integral_norm (fun y ↦ f y * (T ℝ m).eval y)
  have hint_mono : ∫ y, |f y * (T ℝ m).eval y| ∂measureT ≤ ∫ _y, M ∂measureT := by
    have hM_int : MeasureTheory.Integrable (fun _ : ℝ ↦ M) measureT :=
      integrable_measureT continuousOn_const
    have hf_int : MeasureTheory.Integrable (fun y : ℝ ↦ |f y * (T ℝ m).eval y|) measureT :=
      integrable_measureT (hf.mul (by fun_prop)).abs
    rw [← sub_nonneg, ← MeasureTheory.integral_sub hM_int hf_int, integral_measureT]
    refine intervalIntegral.integral_nonneg (by norm_num : (-1 : ℝ) ≤ 1) fun x hx ↦
      mul_nonneg (sub_nonneg.mpr ?_) (Real.sqrt_nonneg _)
    rw [abs_mul]
    simpa only [mul_one] using mul_le_mul (hbound x hx)
      (abs_eval_T_real_le_one m (abs_le.mpr hx)) (abs_nonneg _) hM
  have hconst : ∫ _y, M ∂measureT = M * Real.pi := by
    simpa using (MeasureTheory.integral_const_mul M (fun y ↦ (T ℝ 0).eval y)).trans
      (by rw [integral_eval_T_real_measureT_zero])
  calc (2 / Real.pi) * |∫ y, f y * (T ℝ m).eval y ∂measureT|
      ≤ (2 / Real.pi) * (M * Real.pi) :=
        mul_le_mul_of_nonneg_left (hint_norm.trans (hint_mono.trans_eq hconst)) (by positivity)
    _ = 2 * M := by field_simp [Real.pi_ne_zero]

/-- **Uniform $(2N - 1)$ operator-norm bound for $\mu_T$-orthogonal Chebyshev projection**: if
$N \ge 1$ and `f` is continuous on $[-1, 1]$ with $|f| \le M$ on $[-1, 1]$ ($M \ge 0$), then
$|(measureTChebyshevPoly N f).eval y| \le (2N - 1)M$ for every $y \in [-1, 1]$. -/
theorem abs_eval_measureTChebyshevPoly_le {N : ℕ} (hN : 1 ≤ N) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |f x| ≤ M) {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    |(measureTChebyshevPoly N f).eval y| ≤ (2 * (N : ℝ) - 1) * M := by
  rw [measureTChebyshevPoly_def, eval_halvedChebyshevPoly]
  have hc1 := abs_measureTChebyshevCoeff_le hf hM hbound (i := 1) le_rfl
  have hterm : ∀ k ∈ Finset.Icc 2 N,
      |measureTChebyshevCoeff f k * (T ℝ (k - 1)).eval y| ≤ 2 * M := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk; rw [abs_mul]
    simpa only [mul_one] using mul_le_mul
      (abs_measureTChebyshevCoeff_le hf hM hbound (by omega : 1 ≤ k))
      (abs_eval_T_real_le_one _ (abs_le.mpr hy)) (abs_nonneg _) (by positivity)
  have hsum_le :
      |∑ k ∈ Finset.Icc 2 N, measureTChebyshevCoeff f k * (T ℝ (k - 1)).eval y| ≤
        ((N : ℝ) - 1) * (2 * M) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans_eq ?_)
    rw [Finset.sum_const, Nat.card_Icc, show N + 1 - 2 = N - 1 by omega, nsmul_eq_mul,
      Nat.cast_sub hN, Nat.cast_one]
  calc |measureTChebyshevCoeff f 1 / 2 +
          ∑ k ∈ Finset.Icc 2 N, measureTChebyshevCoeff f k * (T ℝ (k - 1)).eval y|
      ≤ |measureTChebyshevCoeff f 1 / 2| +
          |∑ k ∈ Finset.Icc 2 N, measureTChebyshevCoeff f k * (T ℝ (k - 1)).eval y| :=
        abs_add_le _ _
    _ ≤ M + ((N : ℝ) - 1) * (2 * M) :=
        add_le_add (by rw [abs_div, abs_two]; linarith) hsum_le
    _ = (2 * (N : ℝ) - 1) * M := by ring

private lemma measureTChebyshevPoly_sub_of_continuousOn (N : ℕ) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) (hg : ContinuousOn g (Set.Icc (-1 : ℝ) 1)) :
    measureTChebyshevPoly N (fun x ↦ f x - g x) =
      measureTChebyshevPoly N f - measureTChebyshevPoly N g := by
  have hcoeff : ∀ i : ℕ,
      measureTChebyshevCoeff (fun x ↦ f x - g x) i =
        measureTChebyshevCoeff f i - measureTChebyshevCoeff g i := fun i ↦ by
    rw [measureTChebyshevCoeff_def, measureTChebyshevCoeff_def, measureTChebyshevCoeff_def]
    simp_rw [sub_mul]
    have hif : MeasureTheory.Integrable (fun y ↦ f y * (T ℝ (i - 1)).eval y) measureT :=
      integrable_measureT (hf.mul (by fun_prop))
    have hig : MeasureTheory.Integrable (fun y ↦ g y * (T ℝ (i - 1)).eval y) measureT :=
      integrable_measureT (hg.mul (by fun_prop))
    rw [MeasureTheory.integral_sub hif hig, mul_sub]
  rw [measureTChebyshevPoly_def, measureTChebyshevPoly_def, measureTChebyshevPoly_def,
    halvedChebyshevPoly_def, halvedChebyshevPoly_def, halvedChebyshevPoly_def]
  simp_rw [hcoeff, sub_div, Polynomial.C_sub, sub_mul]
  rw [Finset.sum_sub_distrib]; ring

/-- **Near-best polynomial approximation error bound for $\mu_T$-orthogonal Chebyshev projection**:
if $N \ge 1$, `f` is continuous on $[-1, 1]$, $\deg P \le N - 1$, and $|f - P| \le \varepsilon$ on
$[-1, 1]$ ($\varepsilon \ge 0$), then $|(\Pi_{N-1} f)(y) - f(y)| \le 2 N \varepsilon$ for every
$y \in [-1, 1]$. -/
theorem abs_eval_measureTChebyshevPoly_sub_le {N : ℕ} (hN : 1 ≤ N) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) {P : ℝ[X]}
    (hP : P ∈ Polynomial.degreeLE ℝ (N - 1 : ℕ)) {ε : ℝ} (hε : 0 ≤ ε)
    (herr : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |f x - P.eval x| ≤ ε)
    {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    |(measureTChebyshevPoly N f).eval y - f y| ≤ 2 * (N : ℝ) * ε := by
  let g : ℝ → ℝ := fun x ↦ f x - P.eval x
  have hg : ContinuousOn g (Set.Icc (-1 : ℝ) 1) := hf.sub (by fun_prop)
  have hlin := measureTChebyshevPoly_sub_of_continuousOn N hf
    (show ContinuousOn (fun x ↦ P.eval x) (Set.Icc (-1 : ℝ) 1) by fun_prop)
  rw [measureTChebyshevPoly_eval_eq_self hN hP] at hlin
  have hsub_eq : (measureTChebyshevPoly N f).eval y - f y =
      (measureTChebyshevPoly N g).eval y - g y := by
    have heval := congr_arg (Polynomial.eval y) hlin
    rw [Polynomial.eval_sub] at heval; dsimp [g] at heval ⊢; linarith
  rw [hsub_eq]
  calc |(measureTChebyshevPoly N g).eval y - g y|
      ≤ |(measureTChebyshevPoly N g).eval y| + |g y| := abs_sub _ _
    _ ≤ (2 * (N : ℝ) - 1) * ε + ε :=
        add_le_add (abs_eval_measureTChebyshevPoly_le hN hg hε herr hy) (herr y hy)
    _ = 2 * (N : ℝ) * ε := by ring

end Polynomial.Chebyshev

end
