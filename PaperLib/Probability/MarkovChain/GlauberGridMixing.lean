/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovChain.GlauberGridColoring
import PaperLib.Probability.MarkovChain.GlauberGridComparison
import PaperLib.Probability.MarkovChain.GlauberGridPathMixing
import PaperLib.Probability.MarkovChain.GlauberGridTranspose

/-!
# Assembling the Goldberg–Martin–Paterson bound

For grids with both sides at least $2$,
`ProbabilityTheory.mixingTime_glauberGridColoringMatrix_le_min_max` bounds the Glauber mixing
time on proper $3$-colorings by $19200 \min(m, n)^4 \max(m, n)^9$.
This file reduces the bound for all $m, n \ge 1$ to a bound $C_1 n^9$ on the $1 \times n$ grid,
using the transpose for the $m \times 1$ grid, and discharges it with
`ProbabilityTheory.mixingTime_glauberGridColoringMatrix_one_le_pow_four`, which gives
$1440 n^4$ there. The same quartic bound gives the paper's form $C m^4 n^9$ whenever $m \le n$
or $n = 1$.

## Main results

- `ProbabilityTheory.glauber_grid_three_coloring_mixing_min_max_of_one`: a bound $C_1 n^9$ on the
  $1 \times n$ grid gives $C \min(m, n)^4 \max(m, n)^9$ on every grid.
- `ProbabilityTheory.glauber_grid_three_coloring_mixing_mul_of_one`: the same in the form
  $C (m n)^9$.
- `ProbabilityTheory.glauber_grid_three_coloring_mixing`: the Goldberg–Martin–Paterson bound
  $C \min(m, n)^4 \max(m, n)^9$ for all $m, n \ge 1$.
- `ProbabilityTheory.glauber_grid_three_coloring_mixing_mul`: the bound $C (m n)^9$ for all
  $m, n \ge 1$.
- `ProbabilityTheory.glauber_grid_three_coloring_mixing_of_le_or_eq_one`: the bound $C m^4 n^9$
  when $m \le n$ or $n = 1$.
- `ProbabilityTheory.glauber_grid_three_coloring_mixing_of_le_mul`: the bound $C m^4 n^9$ when
  $m \le K n$, with $C$ depending on $K$.

## References

- [GMP2004] L. A. Goldberg, R. Martin, M. Paterson, *Random sampling of 3-colourings in
  $\mathbb{Z}^2$*, Random Structures Algorithms **24** (2004), no. 3, 279–302,
  DOI `10.1002/rsa.20002`.
-/

public section

open Combinatorics.Grid

namespace ProbabilityTheory

/-- A bound $C_1 n^9$ on the Glauber mixing time of the $1 \times n$ grid gives a bound
$C \min(m, n)^4 \max(m, n)^9$ on every grid with $m, n \ge 1$. -/
theorem glauber_grid_three_coloring_mixing_min_max_of_one
    (h1 : ∃ C₁ > 0, ∀ n : ℕ, 1 ≤ n →
      ((glauberGridColoringMatrix 1 n 3).mixingTime
        (uniformDist ((rectGridGraph 1 n).Coloring (Fin 3))) (1 / 4) : ℝ) ≤ C₁ * (n : ℝ) ^ 9) :
    ∃ C > 0, ∀ (m n : ℕ), 1 ≤ m → 1 ≤ n →
      ((glauberGridColoringMatrix m n 3).mixingTime
        (uniformDist ((rectGridGraph m n).Coloring (Fin 3))) (1 / 4) : ℝ) ≤
        C * ((min m n : ℕ) : ℝ) ^ 4 * ((max m n : ℕ) : ℝ) ^ 9 := by
  obtain ⟨C₁, hC₁, h1⟩ := h1
  refine ⟨max C₁ 19200, lt_max_of_lt_left hC₁, fun m n hm hn ↦ ?_⟩
  have hthin : ∀ k : ℕ, 1 ≤ k → C₁ * (k : ℝ) ^ 9 ≤
      max C₁ 19200 * ((1 : ℕ) : ℝ) ^ 4 * (k : ℝ) ^ 9 := by
    intro k _
    rw [Nat.cast_one, one_pow, mul_one]
    gcongr
    exact le_max_left _ _
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · obtain rfl : m = 1 := by omega
    rw [min_eq_left hn, max_eq_right hn]
    exact (h1 n hn).trans (hthin n hn)
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · obtain rfl : n = 1 := by omega
    rw [min_eq_right hm, max_eq_left hm, mixingTime_glauberGridColoringMatrix_comm]
    exact (h1 m hm).trans (hthin m hm)
  refine (mixingTime_glauberGridColoringMatrix_le_min_max hm2 hn2).trans ?_
  gcongr
  exact le_max_right _ _

/-- A bound $C_1 n^9$ on the Glauber mixing time of the $1 \times n$ grid gives a bound
$C (m n)^9$ on every grid with $m, n \ge 1$. -/
theorem glauber_grid_three_coloring_mixing_mul_of_one
    (h1 : ∃ C₁ > 0, ∀ n : ℕ, 1 ≤ n →
      ((glauberGridColoringMatrix 1 n 3).mixingTime
        (uniformDist ((rectGridGraph 1 n).Coloring (Fin 3))) (1 / 4) : ℝ) ≤ C₁ * (n : ℝ) ^ 9) :
    ∃ C > 0, ∀ (m n : ℕ), 1 ≤ m → 1 ≤ n →
      ((glauberGridColoringMatrix m n 3).mixingTime
        (uniformDist ((rectGridGraph m n).Coloring (Fin 3))) (1 / 4) : ℝ) ≤
        C * ((m : ℝ) * n) ^ 9 := by
  obtain ⟨C, hC, h⟩ := glauber_grid_three_coloring_mixing_min_max_of_one h1
  refine ⟨C, hC, fun m n hm hn ↦ (h m n hm hn).trans ?_⟩
  have hmin : (1 : ℝ) ≤ ((min m n : ℕ) : ℝ) := by exact_mod_cast le_min hm hn
  have hprod : ((min m n : ℕ) : ℝ) * ((max m n : ℕ) : ℝ) = (m : ℝ) * n := by
    rcases le_total m n with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, mul_comm]
  rw [mul_assoc, ← hprod, mul_pow]
  gcongr
  norm_num

/-- The bound on the $1 \times n$ grid from
`ProbabilityTheory.mixingTime_glauberGridColoringMatrix_one_le_pow_four`, in the form the
reductions above take. -/
theorem exists_mixingTime_glauberGridColoringMatrix_one_le :
    ∃ C₁ > 0, ∀ n : ℕ, 1 ≤ n →
      ((glauberGridColoringMatrix 1 n 3).mixingTime
        (uniformDist ((rectGridGraph 1 n).Coloring (Fin 3))) (1 / 4) : ℝ) ≤ C₁ * (n : ℝ) ^ 9 :=
  ⟨1440, by norm_num, fun n hn ↦ (mixingTime_glauberGridColoringMatrix_one_le_pow_four hn).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast hn) (by norm_num))
      (by norm_num))⟩

/-- **Goldberg–Martin–Paterson Polynomial Mixing Theorem for Grid $3$-Colorings**
(L. A. Goldberg, R. Martin, and M. Paterson, *Random Structures Algorithms* **24** (2004), no. 3,
279–302, Theorem 3.1): there exists a universal constant $C > 0$ such that for all $m, n \ge 1$,
single-site uniform Glauber dynamics on proper $3$-colorings of the $m \times n$ rectangular grid
mixes to total-variation distance $1 / 4$ in at most $C \min(m, n)^4 \max(m, n)^9$ steps.

The paper states $C m^4 n^9$ under $m \le n$; by the symmetry of the grid this is the bound
above. -/
theorem glauber_grid_three_coloring_mixing :
    ∃ C > 0, ∀ (m n : ℕ), 1 ≤ m → 1 ≤ n →
      ((glauberGridColoringMatrix m n 3).mixingTime
        (uniformDist ((rectGridGraph m n).Coloring (Fin 3))) (1 / 4) : ℝ) ≤
        C * ((min m n : ℕ) : ℝ) ^ 4 * ((max m n : ℕ) : ℝ) ^ 9 :=
  glauber_grid_three_coloring_mixing_min_max_of_one
    exists_mixingTime_glauberGridColoringMatrix_one_le

/-- **Polynomial mixing of Glauber dynamics** on $3$-colorings of grids: there is $C > 0$ such
that for all $m, n \ge 1$ the mixing time to total-variation distance $1/4$ is at most
$C (m n)^9$. -/
theorem glauber_grid_three_coloring_mixing_mul :
    ∃ C > 0, ∀ (m n : ℕ), 1 ≤ m → 1 ≤ n →
      ((glauberGridColoringMatrix m n 3).mixingTime
        (uniformDist ((rectGridGraph m n).Coloring (Fin 3))) (1 / 4) : ℝ) ≤
        C * ((m : ℝ) * n) ^ 9 :=
  glauber_grid_three_coloring_mixing_mul_of_one exists_mixingTime_glauberGridColoringMatrix_one_le

/-- **The bound in the paper's form**: there is $C > 0$ such that the mixing time on the
$m \times n$ grid is at most $C m^4 n^9$ whenever $m \le n$ or $n = 1$. For $m \le n$ this is
`ProbabilityTheory.glauber_grid_three_coloring_mixing`; for the $m \times 1$ grid it is the
quartic bound `ProbabilityTheory.mixingTime_glauberGridColoringMatrix_one_le_pow_four` after the
transpose. -/
theorem glauber_grid_three_coloring_mixing_of_le_or_eq_one :
    ∃ C > 0, ∀ (m n : ℕ), 1 ≤ m → 1 ≤ n → (m ≤ n ∨ n = 1) →
      ((glauberGridColoringMatrix m n 3).mixingTime
        (uniformDist ((rectGridGraph m n).Coloring (Fin 3))) (1 / 4) : ℝ) ≤
        C * (m : ℝ) ^ 4 * (n : ℝ) ^ 9 := by
  obtain ⟨C, hC, h⟩ := glauber_grid_three_coloring_mixing
  refine ⟨max C 1440, lt_max_of_lt_left hC, fun m n hm hn hmn ↦ ?_⟩
  rcases hmn with hle | rfl
  · have hb := h m n hm hn
    rw [min_eq_left hle, max_eq_right hle] at hb
    refine hb.trans ?_
    gcongr
    exact le_max_left _ _
  · rw [mixingTime_glauberGridColoringMatrix_comm]
    refine (mixingTime_glauberGridColoringMatrix_one_le_pow_four hm).trans ?_
    rw [Nat.cast_one, one_pow, mul_one]
    gcongr
    exact le_max_right _ _

/-- **The bound in the paper's form for bounded aspect ratio**: for every $K \ge 1$ there is
$C > 0$ such that the mixing time on the $m \times n$ grid is at most $C m^4 n^9$ whenever
$m \le K n$. For $m > n$ the bound $C_0 n^4 m^9$ of
`ProbabilityTheory.glauber_grid_three_coloring_mixing` is at most $C_0 K^5 m^4 n^9$. -/
theorem glauber_grid_three_coloring_mixing_of_le_mul (K : ℝ) (hK : 1 ≤ K) :
    ∃ C > 0, ∀ (m n : ℕ), 1 ≤ m → 1 ≤ n → (m : ℝ) ≤ K * n →
      ((glauberGridColoringMatrix m n 3).mixingTime
        (uniformDist ((rectGridGraph m n).Coloring (Fin 3))) (1 / 4) : ℝ) ≤
        C * (m : ℝ) ^ 4 * (n : ℝ) ^ 9 := by
  obtain ⟨C, hC, h⟩ := glauber_grid_three_coloring_mixing
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK
  refine ⟨C * K ^ 5, by positivity, fun m n hm hn hmn ↦ (h m n hm hn).trans ?_⟩
  rcases le_total m n with hle | hle
  · rw [min_eq_left hle, max_eq_right hle]
    have hpos : 0 ≤ C * (m : ℝ) ^ 4 * (n : ℝ) ^ 9 := by positivity
    calc C * (m : ℝ) ^ 4 * (n : ℝ) ^ 9 = C * (m : ℝ) ^ 4 * (n : ℝ) ^ 9 * 1 := by ring
      _ ≤ C * (m : ℝ) ^ 4 * (n : ℝ) ^ 9 * K ^ 5 :=
          mul_le_mul_of_nonneg_left (one_le_pow₀ hK) hpos
      _ = _ := by ring
  · rw [min_eq_right hle, max_eq_left hle]
    have h5 : (m : ℝ) ^ 5 ≤ (K * n) ^ 5 := pow_le_pow_left₀ (by positivity) hmn 5
    calc C * (n : ℝ) ^ 4 * (m : ℝ) ^ 9 = C * (n : ℝ) ^ 4 * (m : ℝ) ^ 4 * (m : ℝ) ^ 5 := by ring
      _ ≤ C * (n : ℝ) ^ 4 * (m : ℝ) ^ 4 * (K * n) ^ 5 :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = _ := by ring

end ProbabilityTheory
