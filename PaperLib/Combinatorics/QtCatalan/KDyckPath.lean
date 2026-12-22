module

public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.List.Permutation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Abel

/-!
# $\vec{k}$-Dyck Paths, Xin–Zhang Rank-Tableau Bounce, and Refined $q,t$-Catalan Polynomials

This module develops the combinatorial theory of $\vec{k}$-Dyck paths, red-rank parameterizations,
Xin and Zhang's rank-tableau bounce algorithm, and the refined and partition-indexed $q,t$-Catalan
polynomials $C_{\vec{k}}(q, t)$ and $C_\lambda(q, t)$:

* **$\vec{k}$-Dyck paths and $\mathbb{Z}^2$ lattice geometry**: `Combinatorics.KDyckPath` models
  lattice paths in $\mathbb{Z}^2$ from $(0, 0)$ to $(|\vec{k}|, |\vec{k}|)$ staying weakly above the
  diagonal $y = x$, with $m$ north steps of prescribed lengths $k_0, \dots, k_{m - 1}$ from bottom
  to top separated by unit east-step runs `eastRun`. Explicit coordinate maps `KDyckPath.startX`,
  `KDyckPath.startY`, `KDyckPath.startPoint`, `KDyckPath.northEndPoint`, and `pointRank` verify that
  all north-step endpoints and intermediate east lattice points stay weakly above $y = x$.
* **Red ranks, area, and finite enumeration**: `KDyckPath.redRank` records the diagonal distance at
  the start of each north step, `IsRedRankSeq` characterizes the admissible red-rank sequences via
  $r_0 = 0$ and $r_{j + 1} \le r_j + k_j$, and `KDyckPath.redRankEquiv` establishes the canonical
  equivalence `KDyckPath k ≃ {r : Fin m → ℕ // IsRedRankSeq k r}`, equipping `KDyckPath k` with
  computable `DecidableEq` and `Fintype` instances and defining `KDyckPath.area`.
* **Xin–Zhang rank-tableau bounce and first-row characterization**: `KDyckPath.bounce` and
  `KDyckPath.rankTableauTop` formalize Xin and Zhang's iterative rank-tableau algorithm (2023),
  proving `KDyckPath.bounce_eq_sum_rankTableauTop` together with the complete first-row
  characterization `KDyckPath.rankTableauTop_zero` and `KDyckPath.rankTableauTop_succ_eq_iff`.
* **Refined and partition $q,t$-Catalan polynomials and asymmetry witness**: `refinedQtCatalan`,
  `refinedQtCatalanPoly`, `partitionVectors`, `partitionQtCatalan`, and `partitionQtCatalanPoly`
  come with evaluation and symmetry-transfer lemmas, constant-part specialization
  `partitionQtCatalan_replicate`, concrete two-part evaluations, and Xin–Zhang's four-part
  asymmetry witness `not_symm_refinedQtCatalan_1121` at $\vec{k} = (1, 1, 2, 1)$.

## Main declarations

* `Combinatorics.pointRank`, `Combinatorics.KDyckPath`, `Combinatorics.KDyckPath.startX`,
  `Combinatorics.KDyckPath.startY`, `Combinatorics.KDyckPath.startPoint`,
  `Combinatorics.KDyckPath.northEndPoint`: $\vec{k}$-Dyck path carrier and $\mathbb{Z}^2$ lattice
  coordinates.
* `Combinatorics.KDyckPath.redRank`, `Combinatorics.IsRedRankSeq`,
  `Combinatorics.KDyckPath.redRankEquiv`, `Combinatorics.KDyckPath.area`: red-rank sequence
  characterization, canonical bijection, finite enumeration, and area statistic.
* `Combinatorics.KDyckPath.BounceState`, `Combinatorics.KDyckPath.bounceStep`,
  `Combinatorics.KDyckPath.rankTableauTop`, `Combinatorics.KDyckPath.bounce`,
  `Combinatorics.KDyckPath.bounce_eq_sum_rankTableauTop`,
  `Combinatorics.KDyckPath.rankTableauTop_zero`,
  `Combinatorics.KDyckPath.rankTableauTop_succ_eq_iff`,
  `Combinatorics.KDyckPath.rankTableauTop_one`: Xin–Zhang's rank-tableau bounce statistic and its
  inductive first-row characterization.
* `Combinatorics.refinedQtCatalan`, `Combinatorics.refinedQtCatalanPoly`,
  `Combinatorics.partitionVectors`, `Combinatorics.partitionQtCatalan`,
  `Combinatorics.partitionQtCatalanPoly`, `Combinatorics.partitionQtCatalan_replicate`,
  `Combinatorics.not_symm_refinedQtCatalan_1121`,
  `Combinatorics.not_symm_refinedQtCatalanPoly_1121`: refined and partition $q,t$-Catalan
  polynomials, constant-vector reduction, small evaluations, and sharpness counterexample.

## References

* Matthias Beck, Mitsuki Hanada, Max Hlavacek, John Lentfer, Andrés R. Vindas-Meléndez, et al.,
  *Polyhedral geometry of refined $q,t$-Catalan numbers*, arXiv:2407.21226 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Combinatorics

/-! ### 1. $\vec{k}$-Dyck paths and $\mathbb{Z}^2$ lattice coordinates -/

section Geometry

/-- Diagonal rank $y - x$ of a lattice point $(x, y) \in \mathbb{Z}^2$. -/
def pointRank (p : ℤ × ℤ) : ℤ := p.2 - p.1

/-- Definitional unfolding of `Combinatorics.pointRank`. -/
theorem pointRank_def (p : ℤ × ℤ) : pointRank p = p.2 - p.1 := rfl

@[simp, grind =]
theorem pointRank_mk (x y : ℤ) : pointRank (x, y) = y - x := rfl

/-- A $\vec{k}$-Dyck path in $\mathbb{Z}^2$ from $(0, 0)$ to $(|\vec{k}|, |\vec{k}|)$ staying weakly
above the diagonal $y = x$, whose $m$ north steps have prescribed lengths $k_0, \dots, k_{m - 1}$
from bottom to top separated by runs `eastRun j` of unit $(1, 0)$ east steps. -/
@[ext]
structure KDyckPath {m : ℕ} (k : Fin m → ℕ) where
  /-- Number of consecutive unit `(1, 0)` east steps immediately following north step `j`. -/
  eastRun : Fin m → ℕ
  /-- Total east displacement equals total north displacement `∑ j, k j`. -/
  sum_eastRun : ∑ j : Fin m, eastRun j = ∑ j : Fin m, k j
  /-- At the start of each north step `j`, total east steps so far do not exceed total north
  steps so far, keeping the entire lattice path weakly above `y = x`. -/
  prefix_east_le_north : ∀ j : Fin m,
    (∑ c ∈ Finset.univ.filter (· < j), eastRun c) ≤
    (∑ c ∈ Finset.univ.filter (· < j), k c)

namespace KDyckPath

section PrefixHelpers

private lemma filter_lt_zero {m : ℕ} (hm : 0 < m) :
    Finset.univ.filter (· < (⟨0, hm⟩ : Fin m)) = ∅ := by
  ext ⟨c, hc⟩; simp [Fin.lt_def]

private lemma filter_lt_succ {m : ℕ} {j : ℕ} (hj : j + 1 < m) :
    Finset.univ.filter (· < (⟨j + 1, hj⟩ : Fin m)) =
      insert ⟨j, Nat.lt_of_succ_lt hj⟩
        (Finset.univ.filter (· < (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin m))) := by
  ext ⟨c, hc⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
    Fin.lt_def]
  omega

private lemma sum_filter_lt_succ {m : ℕ} (f : Fin m → ℕ) {j : ℕ} (hj : j + 1 < m) :
    (∑ c ∈ Finset.univ.filter (· < (⟨j + 1, hj⟩ : Fin m)), f c) =
      (∑ c ∈ Finset.univ.filter (· < (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin m)), f c) +
        f ⟨j, Nat.lt_of_succ_lt hj⟩ := by
  rw [filter_lt_succ hj, Finset.sum_insert (by simp), Nat.add_comm]

private lemma filter_lt_last_insert {m : ℕ} (hm : 0 < m) :
    insert (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m)
      (Finset.univ.filter (· < (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m))) = Finset.univ := by
  ext ⟨c, hc⟩
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
    Fin.ext_iff, Fin.lt_def]
  omega

private lemma sum_filter_lt_last_add {m : ℕ} (f : Fin m → ℕ) (hm : 0 < m) :
    (∑ c ∈ Finset.univ.filter (· < (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m)), f c) +
      f ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ = ∑ c : Fin m, f c := by
  have hins := Finset.sum_insert (f := f) (a := (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m))
    (s := Finset.univ.filter (· < (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m))) (by simp)
  rw [filter_lt_last_insert hm] at hins; omega

end PrefixHelpers

/-- The diagonal-touching $\vec{k}$-Dyck path with `eastRun j = k j` for every step `j`. -/
def staircase {m : ℕ} (k : Fin m → ℕ) : KDyckPath k where
  eastRun := k
  sum_eastRun := rfl
  prefix_east_le_north _ := le_rfl

@[simp, grind =]
theorem staircase_eastRun {m : ℕ} (k : Fin m → ℕ) (j : Fin m) : (staircase k).eastRun j = k j := rfl

/-- Every $\vec{k}$-Dyck path space is inhabited by `KDyckPath.staircase k`. -/
instance instInhabited {m : ℕ} (k : Fin m → ℕ) : Inhabited (KDyckPath k) := ⟨staircase k⟩

/-- Horizontal coordinate $x_j = \sum_{c < j} e_c$ at the bottom of north step `j`. -/
def startX {m : ℕ} {k : Fin m → ℕ} (D : KDyckPath k) (j : Fin m) : ℕ :=
  ∑ c ∈ Finset.univ.filter (· < j), D.eastRun c

/-- Definitional unfolding of `KDyckPath.startX`. -/
theorem startX_def {m : ℕ} {k : Fin m → ℕ} (D : KDyckPath k) (j : Fin m) :
    D.startX j = ∑ c ∈ Finset.univ.filter (· < j), D.eastRun c := rfl

/-- Vertical coordinate $y_j = \sum_{c < j} k_c$ at the bottom of north step `j`. -/
def startY {m : ℕ} (k : Fin m → ℕ) (j : Fin m) : ℕ :=
  ∑ c ∈ Finset.univ.filter (· < j), k c

/-- Definitional unfolding of `KDyckPath.startY`. -/
theorem startY_def {m : ℕ} (k : Fin m → ℕ) (j : Fin m) :
    startY k j = ∑ c ∈ Finset.univ.filter (· < j), k c := rfl

/-- Starting lattice point $(x_j, y_j) \in \mathbb{Z}^2$ of north step `j`. -/
def startPoint {m : ℕ} {k : Fin m → ℕ} (D : KDyckPath k) (j : Fin m) : ℤ × ℤ :=
  ((D.startX j : ℤ), (startY k j : ℤ))

/-- Definitional unfolding of `KDyckPath.startPoint`. -/
theorem startPoint_def {m : ℕ} {k : Fin m → ℕ} (D : KDyckPath k) (j : Fin m) :
    D.startPoint j = ((D.startX j : ℤ), (startY k j : ℤ)) := rfl

@[simp, grind =]
theorem fst_startPoint {m : ℕ} {k : Fin m → ℕ} (D : KDyckPath k) (j : Fin m) :
    (D.startPoint j).1 = (D.startX j : ℤ) := rfl

@[simp, grind =]
theorem snd_startPoint {m : ℕ} {k : Fin m → ℕ} (D : KDyckPath k) (j : Fin m) :
    (D.startPoint j).2 = (startY k j : ℤ) := rfl

/-- Ending lattice point $(x_j, y_j + k_j) \in \mathbb{Z}^2$ at the top of north step `j`. -/
def northEndPoint {m : ℕ} {k : Fin m → ℕ} (D : KDyckPath k) (j : Fin m) : ℤ × ℤ :=
  ((D.startX j : ℤ), (startY k j + k j : ℤ))

/-- Definitional unfolding of `KDyckPath.northEndPoint`. -/
theorem northEndPoint_def {m : ℕ} {k : Fin m → ℕ} (D : KDyckPath k) (j : Fin m) :
    D.northEndPoint j = ((D.startX j : ℤ), (startY k j + k j : ℤ)) := rfl

@[simp, grind =]
theorem fst_northEndPoint {m : ℕ} {k : Fin m → ℕ} (D : KDyckPath k) (j : Fin m) :
    (D.northEndPoint j).1 = (D.startX j : ℤ) := rfl

@[simp, grind =]
theorem snd_northEndPoint {m : ℕ} {k : Fin m → ℕ} (D : KDyckPath k) (j : Fin m) :
    (D.northEndPoint j).2 = (startY k j + k j : ℤ) := rfl

@[simp, grind =]
theorem startX_zero {m : ℕ} {k : Fin m → ℕ} (D : KDyckPath k) (hm : 0 < m) :
    D.startX ⟨0, hm⟩ = 0 := by simp [startX_def, filter_lt_zero hm]

@[simp, grind =]
theorem startY_zero {m : ℕ} (k : Fin m → ℕ) (hm : 0 < m) :
    startY k ⟨0, hm⟩ = 0 := by simp [startY_def, filter_lt_zero hm]

/-- Horizontal coordinate recurrence across north step `j`. -/
theorem startX_succ {m : ℕ} {k : Fin m → ℕ} (D : KDyckPath k) {j : ℕ} (hj : j + 1 < m) :
    D.startX ⟨j + 1, hj⟩ =
      D.startX ⟨j, Nat.lt_of_succ_lt hj⟩ + D.eastRun ⟨j, Nat.lt_of_succ_lt hj⟩ :=
  sum_filter_lt_succ D.eastRun hj

/-- Vertical coordinate recurrence across north step `j`. -/
theorem startY_succ {m : ℕ} (k : Fin m → ℕ) {j : ℕ} (hj : j + 1 < m) :
    startY k ⟨j + 1, hj⟩ = startY k ⟨j, Nat.lt_of_succ_lt hj⟩ + k ⟨j, Nat.lt_of_succ_lt hj⟩ :=
  sum_filter_lt_succ k hj

/-- Total east steps after the final east run equals `∑ c, D.eastRun c`. -/
theorem startX_last_add_eastRun {m : ℕ} {k : Fin m → ℕ} (D : KDyckPath k) (hm : 0 < m) :
    D.startX ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ +
      D.eastRun ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ = ∑ c : Fin m, D.eastRun c :=
  sum_filter_lt_last_add D.eastRun hm

/-- Total north steps at the top of the final north step equals `∑ c, k c`. -/
theorem startY_last_add {m : ℕ} (k : Fin m → ℕ) (hm : 0 < m) :
    startY k ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ +
      k ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ = ∑ c : Fin m, k c :=
  sum_filter_lt_last_add k hm

/-- At the start of every north step `j`, `D.startX j ≤ startY k j`. -/
theorem startX_le_startY {m : ℕ} {k : Fin m → ℕ} (D : KDyckPath k) (j : Fin m) :
    D.startX j ≤ startY k j :=
  D.prefix_east_le_north j

/-- Every north-step starting point `D.startPoint j` lies weakly above the diagonal `y = x`. -/
theorem startPoint_fst_le_snd {m : ℕ} {k : Fin m → ℕ} (D : KDyckPath k) (j : Fin m) :
    (D.startPoint j).1 ≤ (D.startPoint j).2 :=
  Int.ofNat_le.mpr (D.startX_le_startY j)

/-- At the end of east run `j`, cumulative east displacement stays at most `startY k j + k j`. -/
theorem startX_add_eastRun_le_startY_add {m : ℕ} {k : Fin m → ℕ} (D : KDyckPath k) (j : Fin m) :
    D.startX j + D.eastRun j ≤ startY k j + k j := by
  by_cases hj : j.val + 1 < m
  · have hEq : (⟨j.val, Nat.lt_of_succ_lt hj⟩ : Fin m) = j := Fin.ext rfl
    have hle := D.startX_le_startY ⟨j.val + 1, hj⟩
    rw [D.startX_succ hj, startY_succ k hj, hEq] at hle; exact hle
  · have hm : 0 < m := Nat.zero_lt_of_lt j.isLt
    have hjEq : j = ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ := by ext; simp; omega
    rw [hjEq, D.startX_last_add_eastRun hm, startY_last_add k hm, D.sum_eastRun]

/-- Every intermediate unit east position `D.startX j + t` (`t ≤ D.eastRun j`) is bounded by
`startY k j + k j`. -/
theorem east_step_le_north {m : ℕ} {k : Fin m → ℕ} (D : KDyckPath k) (j : Fin m) {t : ℕ}
    (ht : t ≤ D.eastRun j) : D.startX j + t ≤ startY k j + k j :=
  le_trans (Nat.add_le_add_left ht (D.startX j)) (D.startX_add_eastRun_le_startY_add j)

/-- Every intermediate unit east lattice point `(D.startX j + t, startY k j + k j)` along east run
`j` (`t ≤ D.eastRun j`) stays weakly above the line `y = x` in `ℤ × ℤ`. -/
theorem east_lattice_point_above_diag {m : ℕ} {k : Fin m → ℕ} (D : KDyckPath k) (j : Fin m)
    {t : ℕ} (ht : t ≤ D.eastRun j) :
    (D.startX j : ℤ) + (t : ℤ) ≤ (startY k j : ℤ) + (k j : ℤ) := by
  exact_mod_cast D.east_step_le_north j ht

/-- Every intermediate unit east lattice point `(D.startX j + t, startY k j + k j)`
(`t ≤ D.eastRun j`) has nonnegative diagonal rank. -/
theorem pointRank_east_lattice_point_nonneg {m : ℕ} {k : Fin m → ℕ} (D : KDyckPath k) (j : Fin m)
    {t : ℕ} (ht : t ≤ D.eastRun j) :
    0 ≤ pointRank ((D.startX j : ℤ) + (t : ℤ), (startY k j : ℤ) + (k j : ℤ)) := by
  have hle := D.east_lattice_point_above_diag j ht; simp only [pointRank_mk]; omega

end KDyckPath

end Geometry

/-! ### 2. Red ranks, finite enumeration bijection, and area statistic -/

section RedRanks

namespace KDyckPath

/-- Red rank $r_j = y_j - x_j$ of north step `j` of a $\vec{k}$-Dyck path `D`, equal to the number
of complete lattice cells between the start of north step `j` and the diagonal `y = x`. -/
def redRank {m : ℕ} {k : Fin m → ℕ} (D : KDyckPath k) (j : Fin m) : ℕ :=
  startY k j - D.startX j

/-- Definitional unfolding of `KDyckPath.redRank`. -/
theorem redRank_def {m : ℕ} {k : Fin m → ℕ} (D : KDyckPath k) (j : Fin m) :
    D.redRank j = startY k j - D.startX j := rfl

/-- Cast to `ℤ`, `D.redRank j` agrees with `pointRank (D.startPoint j)`. -/
@[simp, grind =]
theorem coe_redRank {m : ℕ} {k : Fin m → ℕ} (D : KDyckPath k) (j : Fin m) :
    (D.redRank j : ℤ) = pointRank (D.startPoint j) := by
  rw [redRank_def, Int.ofNat_sub (D.startX_le_startY j), startPoint_def, pointRank_mk]

/-- `D.startX j + D.redRank j` equals `startY k j`. -/
theorem startX_add_redRank {m : ℕ} {k : Fin m → ℕ} (D : KDyckPath k) (j : Fin m) :
    D.startX j + D.redRank j = startY k j :=
  Nat.add_sub_of_le (D.startX_le_startY j)

/-- Expresses `D.startX j` in terms of the north-step prefix sum and `D.redRank j`. -/
theorem startX_eq_sum_sub_redRank {m : ℕ} {k : Fin m → ℕ} (D : KDyckPath k) (j : Fin m) :
    D.startX j = (∑ u ∈ Finset.univ.filter (· < j), k u) - D.redRank j := by
  have h := D.startX_add_redRank j; rw [startY_def] at h; omega

/-- The initial red rank $r_0$ of any $\vec{k}$-Dyck path is `0`. -/
@[simp, grind =]
theorem redRank_zero {m : ℕ} {k : Fin m → ℕ} (D : KDyckPath k) (hm : 0 < m) :
    D.redRank ⟨0, hm⟩ = 0 := by simp [redRank_def]

/-- Consecutive red ranks satisfy $r_{j + 1} \le r_j + k_j$. -/
theorem redRank_succ_le {m : ℕ} {k : Fin m → ℕ} (D : KDyckPath k) {j : ℕ} (hj : j + 1 < m) :
    D.redRank ⟨j + 1, hj⟩ ≤
      D.redRank ⟨j, Nat.lt_of_succ_lt hj⟩ + k ⟨j, Nat.lt_of_succ_lt hj⟩ := by
  have hle₀ := D.startX_le_startY ⟨j, Nat.lt_of_succ_lt hj⟩
  have hle₁ := D.startX_le_startY ⟨j + 1, hj⟩
  have hx := D.startX_succ hj; have hy := startY_succ k hj
  simp only [redRank_def]; omega

/-- For $j + 1 < m$, the $j$-th east run is $r_j + k_j - r_{j + 1}$. -/
theorem eastRun_eq_of_lt {m : ℕ} {k : Fin m → ℕ} (D : KDyckPath k) {j : ℕ} (hj : j + 1 < m) :
    D.eastRun ⟨j, Nat.lt_of_succ_lt hj⟩ =
      D.redRank ⟨j, Nat.lt_of_succ_lt hj⟩ + k ⟨j, Nat.lt_of_succ_lt hj⟩ -
        D.redRank ⟨j + 1, hj⟩ := by
  have hle₀ := D.startX_le_startY ⟨j, Nat.lt_of_succ_lt hj⟩
  have hle₁ := D.startX_le_startY ⟨j + 1, hj⟩
  have hx := D.startX_succ hj; have hy := startY_succ k hj
  simp only [redRank_def]; omega

/-- The final east run $e_{m - 1}$ equals $r_{m - 1} + k_{m - 1}$. -/
theorem eastRun_last {m : ℕ} {k : Fin m → ℕ} (D : KDyckPath k) (hm : 0 < m) :
    D.eastRun ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ =
      D.redRank ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ +
        k ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ := by
  have hle := D.startX_le_startY ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
  have hx := D.startX_last_add_eastRun hm; have hy := startY_last_add k hm
  have hsum := D.sum_eastRun; simp only [redRank_def]; omega

end KDyckPath

/-- Admissibility predicate characterizing red-rank sequences `r : Fin m → ℕ` of $\vec{k}$-Dyck
paths: $r_0 = 0$ (when $0 < m$) and $r_{j + 1} \le r_j + k_j$ for all $j + 1 < m$. -/
def IsRedRankSeq {m : ℕ} (k : Fin m → ℕ) (r : Fin m → ℕ) : Prop :=
  (∀ hm : 0 < m, r ⟨0, hm⟩ = 0) ∧
    ∀ (j : ℕ) (hj : j + 1 < m),
      r ⟨j + 1, hj⟩ ≤ r ⟨j, Nat.lt_of_succ_lt hj⟩ + k ⟨j, Nat.lt_of_succ_lt hj⟩

/-- Definitional unfolding of `Combinatorics.IsRedRankSeq`. -/
theorem isRedRankSeq_def {m : ℕ} (k : Fin m → ℕ) (r : Fin m → ℕ) :
    IsRedRankSeq k r =
      ((∀ hm : 0 < m, r ⟨0, hm⟩ = 0) ∧
        ∀ (j : ℕ) (hj : j + 1 < m),
          r ⟨j + 1, hj⟩ ≤ r ⟨j, Nat.lt_of_succ_lt hj⟩ + k ⟨j, Nat.lt_of_succ_lt hj⟩) := rfl

@[simp, grind =]
theorem isRedRankSeq_iff {m : ℕ} {k : Fin m → ℕ} {r : Fin m → ℕ} :
    IsRedRankSeq k r ↔
      (∀ hm : 0 < m, r ⟨0, hm⟩ = 0) ∧
        ∀ (j : ℕ) (hj : j + 1 < m),
          r ⟨j + 1, hj⟩ ≤ r ⟨j, Nat.lt_of_succ_lt hj⟩ + k ⟨j, Nat.lt_of_succ_lt hj⟩ := Iff.rfl

/-- Computable decidability of `IsRedRankSeq k`. -/
instance instDecidablePredIsRedRankSeq {m : ℕ} (k : Fin m → ℕ) :
    DecidablePred (IsRedRankSeq k) := fun r ↦
  decidable_of_iff
    ((if hm : 0 < m then r ⟨0, hm⟩ = 0 else True) ∧
      (List.finRange m).all fun j ↦
        if hj : j.val + 1 < m then decide (r ⟨j.val + 1, hj⟩ ≤ r j + k j) else true)
    (by
      simp only [List.all_eq_true, List.mem_finRange, true_implies]
      constructor
      · rintro ⟨h0, hstep⟩
        refine ⟨fun hm ↦ by simpa [hm] using h0, fun j hj ↦ ?_⟩
        simpa [hj] using hstep ⟨j, Nat.lt_of_succ_lt hj⟩
      · rintro ⟨h0, hstep⟩
        refine ⟨by split_ifs with hm; exact h0 hm, fun j ↦ ?_⟩
        split_ifs with hj
        · simpa using hstep j.val hj
        · rfl)

namespace KDyckPath

/-- The red-rank sequence of every $\vec{k}$-Dyck path satisfies `IsRedRankSeq k`. -/
theorem isRedRankSeq_redRank {m : ℕ} {k : Fin m → ℕ} (D : KDyckPath k) :
    IsRedRankSeq k D.redRank :=
  ⟨D.redRank_zero, fun _ hj ↦ D.redRank_succ_le hj⟩

/-- Reconstructs the east-step run sequence from an admissible red-rank sequence `r`:
$e_j = r_j + k_j - r_{j + 1}$ for $j + 1 < m$ and $e_{m - 1} = r_{m - 1} + k_{m - 1}$. -/
def eastRunOfRedRank {m : ℕ} (k r : Fin m → ℕ) (j : Fin m) : ℕ :=
  if hj : j.val + 1 < m then r j + k j - r ⟨j.val + 1, hj⟩ else r j + k j

private lemma prefix_eastRunOfRedRank_add {m : ℕ} {k r : Fin m → ℕ} (hr : IsRedRankSeq k r) :
    ∀ (c : ℕ) (hc : c < m),
      (∑ u ∈ Finset.univ.filter (· < (⟨c, hc⟩ : Fin m)), eastRunOfRedRank k r u) + r ⟨c, hc⟩ =
        ∑ u ∈ Finset.univ.filter (· < (⟨c, hc⟩ : Fin m)), k u
  | 0, hc => by simp [filter_lt_zero hc, hr.1 hc]
  | c + 1, hc => by
    have hc₀ : c < m := Nat.lt_of_succ_lt hc
    have ih := prefix_eastRunOfRedRank_add hr c hc₀
    rw [sum_filter_lt_succ (eastRunOfRedRank k r) hc, sum_filter_lt_succ k hc]
    have he : eastRunOfRedRank k r ⟨c, hc₀⟩ = r ⟨c, hc₀⟩ + k ⟨c, hc₀⟩ - r ⟨c + 1, hc⟩ := by
      simp [eastRunOfRedRank, hc]
    have hle := hr.2 c hc; omega

/-- Total sum of `eastRunOfRedRank k r` equals `∑ j, k j` whenever `IsRedRankSeq k r`. -/
theorem sum_eastRunOfRedRank {m : ℕ} {k r : Fin m → ℕ} (hr : IsRedRankSeq k r) :
    ∑ j : Fin m, eastRunOfRedRank k r j = ∑ j : Fin m, k j := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hlast := sum_filter_lt_last_add (eastRunOfRedRank k r) hm
    have hklast := sum_filter_lt_last_add k hm
    have hpre := prefix_eastRunOfRedRank_add hr (m - 1) (Nat.sub_lt hm Nat.one_pos)
    have helast : eastRunOfRedRank k r ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ =
        r ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ + k ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ := by
      have hnot : ¬ ((m - 1) + 1 < m) := by omega
      simp [eastRunOfRedRank, hnot]
    omega

/-- Prefix sums of `eastRunOfRedRank k r` stay bounded by prefix sums of `k`. -/
theorem prefix_eastRunOfRedRank_le {m : ℕ} {k r : Fin m → ℕ} (hr : IsRedRankSeq k r)
    (j : Fin m) :
    (∑ c ∈ Finset.univ.filter (· < j), eastRunOfRedRank k r c) ≤
      ∑ c ∈ Finset.univ.filter (· < j), k c := by
  have hpre := prefix_eastRunOfRedRank_add hr j.val j.isLt
  simp only [Fin.eta] at hpre; omega

/-- Reconstructs a $\vec{k}$-Dyck path from an admissible red-rank sequence `r`. -/
def ofRedRank {m : ℕ} (k r : Fin m → ℕ) (hr : IsRedRankSeq k r) : KDyckPath k where
  eastRun := eastRunOfRedRank k r
  sum_eastRun := sum_eastRunOfRedRank hr
  prefix_east_le_north := prefix_eastRunOfRedRank_le hr

/-- The red-rank sequence of `ofRedRank k r hr` recovers `r`. -/
theorem redRank_ofRedRank {m : ℕ} (k r : Fin m → ℕ) (hr : IsRedRankSeq k r) :
    (ofRedRank k r hr).redRank = r := by
  ext j
  have hpre := prefix_eastRunOfRedRank_add hr j.val j.isLt
  simp only [Fin.eta] at hpre
  simp only [redRank_def, startY_def, startX_def, ofRedRank]; omega

/-- Reconstructing a $\vec{k}$-Dyck path from its own red ranks returns `D`. -/
theorem ofRedRank_redRank {m : ℕ} {k : Fin m → ℕ} (D : KDyckPath k) :
    ofRedRank k D.redRank D.isRedRankSeq_redRank = D := by
  ext j; simp only [ofRedRank, eastRunOfRedRank]
  split_ifs with hj
  · exact (D.eastRun_eq_of_lt hj).symm
  · have hm : 0 < m := Nat.zero_lt_of_lt j.isLt
    have hjEq : j = ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ := by ext; simp; omega
    rw [hjEq]; exact (D.eastRun_last hm).symm

/-- Canonical equivalence between $\vec{k}$-Dyck paths and admissible red-rank sequences
`{r : Fin m → ℕ // IsRedRankSeq k r}`. -/
def redRankEquiv {m : ℕ} (k : Fin m → ℕ) :
    KDyckPath k ≃ {r : Fin m → ℕ // IsRedRankSeq k r} where
  toFun D := ⟨D.redRank, D.isRedRankSeq_redRank⟩
  invFun r := ofRedRank k r.val r.property
  left_inv := ofRedRank_redRank
  right_inv r := Subtype.ext (redRank_ofRedRank k r.val r.property)

@[simp, grind =]
theorem coe_redRankEquiv_apply {m : ℕ} (k : Fin m → ℕ) (D : KDyckPath k) :
    (redRankEquiv k D : Fin m → ℕ) = D.redRank := rfl

@[simp, grind =]
theorem redRank_redRankEquiv_symm_apply {m : ℕ} (k : Fin m → ℕ)
    (r : {r : Fin m → ℕ // IsRedRankSeq k r}) :
    ((redRankEquiv k).symm r).redRank = r.val :=
  redRank_ofRedRank k r.val r.property

/-- Computable equality decision procedure on `KDyckPath k` via `List.ofFn` of `eastRun`. -/
instance instDecidableEq {m : ℕ} {k : Fin m → ℕ} : DecidableEq (KDyckPath k) :=
  fun D₁ D₂ ↦ decidable_of_iff (List.ofFn D₁.eastRun = List.ofFn D₂.eastRun)
    ((List.ofFn_inj).trans KDyckPath.ext_iff.symm)

/-- Duplicate-free list enumerating all admissible red-rank sequences for `k`. -/
def redRankList : {m : ℕ} → (Fin m → ℕ) → List (Fin m → ℕ)
  | 0, _ => [Fin.elim0]
  | 1, _ => [fun _ ↦ 0]
  | n + 2, k =>
    (redRankList (Fin.init k)).flatMap fun r₀ ↦
      (List.range (r₀ (Fin.last n) + k (Fin.castSucc (Fin.last n)) + 1)).map
        fun x ↦ Fin.snoc r₀ x

/-- `KDyckPath.redRankList k` contains no duplicate sequences. -/
theorem nodup_redRankList : ∀ {m : ℕ} (k : Fin m → ℕ), (redRankList k).Nodup
  | 0, _ => List.nodup_singleton _
  | 1, _ => List.nodup_singleton _
  | n + 2, k => by
    rw [redRankList, List.nodup_flatMap]
    refine ⟨fun r₀ _ ↦ List.Nodup.map (fun x₁ x₂ h ↦ ?_) List.nodup_range, ?_⟩
    · simpa using congrFun h (Fin.last (n + 1))
    · refine (nodup_redRankList (Fin.init k)).pairwise_of_forall_ne fun r₁ _ r₂ _ hne ↦ ?_
      dsimp only [Function.onFun]; rw [List.disjoint_left]
      intro f hf₁ hf₂; rw [List.mem_map] at hf₁ hf₂
      rcases hf₁ with ⟨x₁, _, rfl⟩; rcases hf₂ with ⟨x₂, _, heq⟩
      exact hne (by simpa using (congrArg Fin.init heq).symm)

/-- Membership in `KDyckPath.redRankList k` is equivalent to `IsRedRankSeq k`. -/
theorem mem_redRankList_iff :
    ∀ {m : ℕ} {k : Fin m → ℕ} {r : Fin m → ℕ}, r ∈ redRankList k ↔ IsRedRankSeq k r
  | 0, _, r => by
    have hr : r = Fin.elim0 := funext fun i ↦ Fin.elim0 i
    subst hr; simp [redRankList, IsRedRankSeq]
  | 1, _, r => by
    simp only [redRankList, List.mem_singleton, IsRedRankSeq]
    refine ⟨?_, fun ⟨h0, _⟩ ↦ funext fun i ↦ ?_⟩
    · rintro rfl; exact ⟨fun _ ↦ rfl, fun _ hj ↦ by omega⟩
    · rw [show i = ⟨0, Nat.one_pos⟩ from Fin.ext (by omega)]; exact h0 Nat.one_pos
  | n + 2, k, r => by
    simp only [redRankList, List.mem_flatMap, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨r₀, hr₀, x, hx, rfl⟩
      rw [mem_redRankList_iff] at hr₀
      refine ⟨fun hm ↦ ?_, fun j hj ↦ ?_⟩
      · have hcast : (⟨0, hm⟩ : Fin (n + 2)) = Fin.castSucc ⟨0, Nat.succ_pos n⟩ := rfl
        rw [hcast, Fin.snoc_castSucc]; exact hr₀.1 (Nat.succ_pos n)
      · by_cases hjn : j + 1 < n + 1
        · have h1 : (⟨j + 1, hj⟩ : Fin (n + 2)) = Fin.castSucc ⟨j + 1, hjn⟩ := rfl
          have h2 : (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin (n + 2)) =
              Fin.castSucc ⟨j, Nat.lt_of_succ_lt hjn⟩ := rfl
          rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hr₀.2 j hjn
        · have hjeq : j = n := by omega
          subst j
          have h1 : (⟨n + 1, hj⟩ : Fin (n + 2)) = Fin.last (n + 1) := rfl
          have h2 : (⟨n, Nat.lt_of_succ_lt hj⟩ : Fin (n + 2)) =
              Fin.castSucc (Fin.last n) := rfl
          rw [h1, h2, Fin.snoc_last, Fin.snoc_castSucc]; omega
    · intro hr
      refine ⟨Fin.init r, ?_, r (Fin.last (n + 1)), ?_, Fin.snoc_init_self r⟩
      · rw [mem_redRankList_iff]
        refine ⟨fun _ ↦ by simpa [Fin.init] using hr.1 (Nat.succ_pos (n + 1)), fun j hj ↦ ?_⟩
        simpa [Fin.init, Fin.castSucc_mk] using hr.2 j (Nat.lt_succ_of_lt hj)
      · have hlast' : r (Fin.last (n + 1)) ≤
            Fin.init r (Fin.last n) + k (Fin.castSucc (Fin.last n)) := by
          simpa [Fin.init, Fin.last, Fin.castSucc_mk] using hr.2 n (Nat.lt_succ_self (n + 1))
        omega

/-- The attached subtype list mapped from `KDyckPath.redRankList k` is duplicate-free. -/
theorem nodup_map_attach_redRankList {m : ℕ} (k : Fin m → ℕ) :
    ((redRankList k).attach.map fun ⟨r, hr⟩ ↦
      (⟨r, mem_redRankList_iff.mp hr⟩ : {r : Fin m → ℕ // IsRedRankSeq k r})).Nodup := by
  rw [List.nodup_map_iff_inj_on (nodup_redRankList k).attach]
  rintro ⟨r₁, _⟩ _ ⟨r₂, _⟩ _ h
  dsimp only at h
  exact Subtype.ext (Subtype.mk.inj h)

/-- Computable finite enumeration of admissible red-rank sequences `{r // IsRedRankSeq k r}`. -/
instance instFintypeSubtypeIsRedRankSeq {m : ℕ} (k : Fin m → ℕ) :
    Fintype {r : Fin m → ℕ // IsRedRankSeq k r} :=
  ⟨⟨Multiset.ofList ((redRankList k).attach.map fun ⟨r, hr⟩ ↦ ⟨r, mem_redRankList_iff.mp hr⟩),
    Multiset.coe_nodup.mpr (nodup_map_attach_redRankList k)⟩,
   fun ⟨r, hr⟩ ↦ by
     simp only [Finset.mem_mk, Multiset.mem_coe, List.mem_map, List.mem_attach, true_and,
       Subtype.exists, Subtype.mk.injEq, exists_prop, exists_eq_right]
     exact mem_redRankList_iff.mpr hr⟩

/-- Computable finite enumeration of `KDyckPath k` via `KDyckPath.redRankEquiv`. -/
instance instFintype {m : ℕ} (k : Fin m → ℕ) : Fintype (KDyckPath k) :=
  ⟨(Finset.univ : Finset {r : Fin m → ℕ // IsRedRankSeq k r}).map (redRankEquiv k).symm.toEmbedding,
   fun D ↦ by
     simp only [Finset.mem_map, Finset.mem_univ, true_and, Equiv.toEmbedding_apply]
     exact ⟨redRankEquiv k D, (redRankEquiv k).symm_apply_apply D⟩⟩

/-- Area statistic $\mathrm{area}(D) = \sum_{j = 0}^{m - 1} r_j$ of a $\vec{k}$-Dyck path. -/
def area {m : ℕ} {k : Fin m → ℕ} (D : KDyckPath k) : ℕ :=
  ∑ j : Fin m, D.redRank j

/-- Definitional unfolding of `KDyckPath.area`. -/
theorem area_def {m : ℕ} {k : Fin m → ℕ} (D : KDyckPath k) :
    D.area = ∑ j : Fin m, D.redRank j := rfl

@[simp, grind =]
theorem area_redRankEquiv_symm {m : ℕ} (k : Fin m → ℕ)
    (r : {r : Fin m → ℕ // IsRedRankSeq k r}) :
    ((redRankEquiv k).symm r).area = ∑ j : Fin m, r.val j := by simp [area_def]

end KDyckPath

end RedRanks

/-! ### 3. Xin–Zhang rank-tableau bounce algorithm and first-row characterization -/

section BounceAlgorithm

namespace KDyckPath

/-- Cumulative east displacement $\sum_{u < c} e_u$ before column `c` (`0 ≤ c ≤ m`) for an east-run
vector `e : Fin m → ℕ`. -/
def cumEastAux {m : ℕ} (e : Fin m → ℕ) (c : ℕ) : ℕ :=
  (((List.finRange m).filter fun u ↦ decide (u.val < c)).map e).sum

/-- Cumulative east displacement $\sum_{u < c} e_u$ before column `c` (`0 ≤ c ≤ m`) of `D`. -/
def cumEast {m : ℕ} {k : Fin m → ℕ} (D : KDyckPath k) (c : ℕ) : ℕ := cumEastAux D.eastRun c

private lemma cumEast_eq_finset_sum {m : ℕ} {k : Fin m → ℕ} (D : KDyckPath k) (c : ℕ) :
    D.cumEast c = ∑ u ∈ Finset.univ.filter (fun u : Fin m ↦ u.val < c), D.eastRun u := by
  rw [cumEast, cumEastAux]
  have hfin : (Finset.univ.filter (fun u : Fin m ↦ u.val < c)) =
      ((List.finRange m).filter fun u ↦ decide (u.val < c)).toFinset := by ext u; simp
  rw [hfin, List.sum_toFinset _ ((List.nodup_finRange m).filter _)]

private lemma cumEast_zero {m : ℕ} {k : Fin m → ℕ} (D : KDyckPath k) : D.cumEast 0 = 0 := by
  simp [cumEast_eq_finset_sum]

private lemma cumEast_eq_startX {m : ℕ} {k : Fin m → ℕ} (D : KDyckPath k) {c : ℕ} (hc : c < m) :
    D.cumEast c = D.startX ⟨c, hc⟩ := D.cumEast_eq_finset_sum c

private lemma cumEast_le_sum_k {m : ℕ} {k : Fin m → ℕ} (D : KDyckPath k) {c : ℕ} (hc : c < m) :
    D.cumEast c ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin m ↦ u.val < c), k u := by
  rw [D.cumEast_eq_finset_sum c]; exact D.prefix_east_le_north ⟨c, hc⟩

/-- Finds the column bound `foundJ + 1` (`c < c' ≤ m`) reached by a vertical bounce segment from
horizontal position `px` starting at column `c`. -/
def findStopColAux {m : ℕ} (e : Fin m → ℕ) (px : ℕ) : ℕ → ℕ → ℕ
  | 0, c => c
  | fuel + 1, c =>
    if c < m then
      if px < cumEastAux e (c + 1) then c + 1 else findStopColAux e px fuel (c + 1)
    else m

private lemma findStopColAux_spec {m : ℕ} {k : Fin m → ℕ} (D : KDyckPath k) (px : ℕ) :
    ∀ (fuel c : ℕ), c ≤ m → m - c ≤ fuel →
      (c < m → c < findStopColAux D.eastRun px fuel c) ∧
        findStopColAux D.eastRun px fuel c ≤ m ∧
        (∀ d, c < d → d < findStopColAux D.eastRun px fuel c → D.cumEast d ≤ px) ∧
        (findStopColAux D.eastRun px fuel c < m →
          px < D.cumEast (findStopColAux D.eastRun px fuel c))
  | 0, c, hc, hfuel => by
    have hcm : c = m := by omega
    subst hcm
    refine ⟨fun h ↦ absurd h (Nat.lt_irrefl _), le_rfl, fun d h₁ h₂ ↦ ?_,
      fun h ↦ absurd h (Nat.lt_irrefl _)⟩
    simp only [findStopColAux] at h₂; omega
  | fuel + 1, c, hc, hfuel => by
    simp only [findStopColAux]
    split_ifs with hlt hstop
    · exact ⟨fun _ ↦ Nat.lt_succ_self c, hlt, fun d _ _ ↦ by omega, fun _ ↦ hstop⟩
    · have ih := findStopColAux_spec D px fuel (c + 1) hlt (by omega)
      refine ⟨fun _ ↦ ?_, ih.2.1, fun d hcd hdlt ↦ ?_, ih.2.2.2⟩
      · by_cases hc1 : c + 1 < m
        · exact Nat.lt_trans (Nat.lt_succ_self c) (ih.1 hc1)
        · have heq : c + 1 = m := by omega
          have hval : findStopColAux D.eastRun px fuel (c + 1) = m := by
            cases fuel <;> simp [findStopColAux, heq]
          omega
      · by_cases hd : d = c + 1
        · subst hd; exact Nat.not_lt.mp hstop
        · exact ih.2.2.1 d (by omega) hdlt
    · exact ⟨fun h ↦ absurd h hlt, le_rfl, fun _ _ _ ↦ by omega,
        fun h ↦ absurd h (Nat.lt_irrefl m)⟩

/-- State of Xin and Zhang's iterative rank-tableau bounce algorithm at round `roundIdx`. -/
structure BounceState (m : ℕ) where
  /-- Current horizontal coordinate `x_i` of the bounce point `P_i`. -/
  px : ℕ
  /-- Number of columns `0, ..., filledCols - 1` of the rank tableau filled so far. -/
  filledCols : ℕ
  /-- Current round index `i`. -/
  roundIdx : ℕ
  /-- First-row entries recorded so far in columns `0 .. m - 1` of the rank tableau. -/
  topEntries : Fin m → ℕ
  /-- Running bounce sum `∑_{r < i} r * v_r`. -/
  bounceAcc : ℕ

/-- Initial state `P_0 = (0, 0)` with `0` filled columns at round `0`. -/
def initBounceState (m : ℕ) : BounceState m := ⟨0, 0, 0, fun _ ↦ 0, 0⟩

/-- Number of cells $h_i = \#\{u < \text{fc} \mid i + 1 \le \text{top}_u + k_u\}$ containing `i + 1`
in the rank tableau after round `i`. -/
def countNextCells {m : ℕ} (k : Fin m → ℕ) (fc i : ℕ) (top : Fin m → ℕ) : ℕ :=
  (List.finRange m).countP fun u ↦ decide (u.val < fc ∧ i + 1 ≤ top u + k u)

private lemma countNextCells_eq_card {m : ℕ} (k : Fin m → ℕ) (fc i : ℕ) (top : Fin m → ℕ) :
    countNextCells k fc i top =
      (Finset.univ.filter (fun u : Fin m ↦ u.val < fc ∧ i + 1 ≤ top u + k u)).card := by
  rw [countNextCells, List.countP_eq_length_filter]
  have hfin : Finset.univ.filter (fun u : Fin m ↦ u.val < fc ∧ i + 1 ≤ top u + k u) =
      ((List.finRange m).filter fun u ↦ decide (u.val < fc ∧ i + 1 ≤ top u + k u)).toFinset := by
    ext u; simp
  rw [hfin, List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]

/-- Single round transition on an east-run vector `e : Fin m → ℕ`. -/
def bounceStepAux {m : ℕ} (k e : Fin m → ℕ) (s : BounceState m) : BounceState m :=
  if 0 < s.filledCols ∧ s.px < cumEastAux e s.filledCols then
    let hi := countNextCells k s.filledCols s.roundIdx s.topEntries
    ⟨s.px + hi, s.filledCols, s.roundIdx + 1, s.topEntries, s.bounceAcc⟩
  else
    let fc' := findStopColAux e s.px (m - s.filledCols) s.filledCols
    let vi := fc' - s.filledCols
    let top' : Fin m → ℕ := fun u ↦
      if s.filledCols ≤ u.val ∧ u.val < fc' then s.roundIdx else s.topEntries u
    let hi := countNextCells k fc' s.roundIdx top'
    ⟨s.px + hi, fc', s.roundIdx + 1, top', s.bounceAcc + s.roundIdx * vi⟩

/-- Single round transition of Xin and Zhang's rank-tableau bounce algorithm while
`s.filledCols < m`: sets `v_i = 0` when `0 < s.filledCols ∧ s.px < D.cumEast s.filledCols`,
otherwise fills columns `s.filledCols .. foundJ` with top entry `s.roundIdx`, adds
`s.roundIdx * v_i` to `bounceAcc`, and advances `px` by `h_i`. -/
def bounceStep {m : ℕ} {k : Fin m → ℕ} (D : KDyckPath k) (s : BounceState m) : BounceState m :=
  bounceStepAux k D.eastRun s

/-- Iterates `bounceStepAux` while `filledCols < m`. -/
def bounceLoopEast {m : ℕ} (k e : Fin m → ℕ) : ℕ → BounceState m → BounceState m
  | 0, s => s
  | fuel + 1, s =>
    if s.filledCols < m then bounceLoopEast k e fuel (bounceStepAux k e s) else s

/-- Total step budget $m + \sum_{j < m} k_j$ upper-bounding the termination measure
$(m - \text{filledCols}) + (\sum_j k_j - \text{px})$. -/
def bounceFuel {m : ℕ} (k : Fin m → ℕ) : ℕ := m + ((List.finRange m).map k).sum

private lemma bounceFuel_eq {m : ℕ} (k : Fin m → ℕ) : bounceFuel k = m + ∑ j : Fin m, k j := by
  rw [bounceFuel, ← Fin.sum_univ_def]

/-- Computes the bounce accumulator directly from an east-run sequence `e`. -/
def bounceOfEastRun {m : ℕ} (k e : Fin m → ℕ) : ℕ :=
  (bounceLoopEast k e (bounceFuel k) (initBounceState m)).bounceAcc

/-- First row of Xin and Zhang's rank tableau associated with a $\vec{k}$-Dyck path `D`. -/
def rankTableauTop {m : ℕ} {k : Fin m → ℕ} (D : KDyckPath k) : Fin m → ℕ :=
  (bounceLoopEast k D.eastRun (bounceFuel k) (initBounceState m)).topEntries

/-- Xin and Zhang's bounce statistic $\mathrm{bounce}(D) = \sum_{i \ge 0} i v_i$ computed by the
iterative rank-tableau algorithm. -/
def bounce {m : ℕ} {k : Fin m → ℕ} (D : KDyckPath k) : ℕ :=
  bounceOfEastRun k D.eastRun

section BounceProofs

private structure BounceInv {m : ℕ} (k : Fin m → ℕ) (D : KDyckPath k)
    (s : BounceState m) : Prop where
  filledCols_le : s.filledCols ≤ m
  top_lt_round : ∀ u : Fin m, u.val < s.filledCols → s.topEntries u < s.roundIdx
  px_eq : s.px = ∑ u ∈ Finset.univ.filter (fun u : Fin m ↦ u.val < s.filledCols),
    min (s.roundIdx - s.topEntries u) (k u)
  acc_eq : s.bounceAcc = ∑ u ∈ Finset.univ.filter (fun u : Fin m ↦ u.val < s.filledCols),
    s.topEntries u
  prev_lt : s.filledCols < m → 0 < s.roundIdx →
    (∑ u ∈ Finset.univ.filter (fun u : Fin m ↦ u.val < s.filledCols),
      min (s.roundIdx - 1 - s.topEntries u) (k u)) < D.cumEast s.filledCols

private lemma BounceInv.px_le_sum {m : ℕ} {k : Fin m → ℕ} {D : KDyckPath k} {s : BounceState m}
    (hs : BounceInv k D s) : s.px ≤ ∑ j : Fin m, k j := by
  rw [hs.px_eq]
  exact le_trans (Finset.sum_le_sum fun _ _ ↦ Nat.min_le_right _ _)
    (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))

private lemma sum_min_extend_eq {m : ℕ} (k : Fin m → ℕ) (fc fc' i : ℕ) (top top' : Fin m → ℕ)
    (hfc : fc ≤ fc')
    (htop_old : ∀ u : Fin m, u.val < fc → top' u = top u)
    (htop_new : ∀ u : Fin m, fc ≤ u.val → u.val < fc' → top' u = i) :
    (∑ u ∈ Finset.univ.filter (fun u : Fin m ↦ u.val < fc), min (i - top u) (k u)) =
      ∑ u ∈ Finset.univ.filter (fun u : Fin m ↦ u.val < fc'), min (i - top' u) (k u) := by
  have hsub : Finset.univ.filter (fun u : Fin m ↦ u.val < fc) ⊆
      Finset.univ.filter (fun u : Fin m ↦ u.val < fc') := by
    intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; omega
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun u hu ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu; rw [htop_old u hu]
  · intro u hu₁ hu₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
    rw [htop_new u (by omega) hu₁]; simp

private lemma next_px_eq {m : ℕ} (k : Fin m → ℕ) (px fc fc' i : ℕ) (top top' : Fin m → ℕ)
    (hfc : fc ≤ fc')
    (htop_old : ∀ u : Fin m, u.val < fc → top' u = top u)
    (htop_new : ∀ u : Fin m, fc ≤ u.val → u.val < fc' → top' u = i)
    (htop_le : ∀ u : Fin m, u.val < fc' → top' u ≤ i)
    (hpx : px = ∑ u ∈ Finset.univ.filter (fun u : Fin m ↦ u.val < fc), min (i - top u) (k u)) :
    px + countNextCells k fc' i top' =
      ∑ u ∈ Finset.univ.filter (fun u : Fin m ↦ u.val < fc'), min (i + 1 - top' u) (k u) := by
  rw [countNextCells_eq_card, hpx, sum_min_extend_eq k fc fc' i top top' hfc htop_old htop_new]
  have hcard :
      (Finset.univ.filter (fun u : Fin m ↦ u.val < fc' ∧ i + 1 ≤ top' u + k u)).card =
        ∑ u ∈ Finset.univ.filter (fun u : Fin m ↦ u.val < fc'),
          if i + 1 ≤ top' u + k u then 1 else 0 := by
    rw [Finset.sum_boole, Nat.cast_id, Finset.filter_filter]
  rw [hcard, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
  have hle := htop_le u hu; split_ifs with hcond <;> omega

private lemma countNextCells_pos_of_px_lt {m : ℕ} {k : Fin m → ℕ} {D : KDyckPath k}
    {s : BounceState m} (hs : BounceInv k D s) (hlt : s.filledCols < m)
    (hpxlt : s.px < D.cumEast s.filledCols) :
    0 < countNextCells k s.filledCols s.roundIdx s.topEntries := by
  rw [countNextCells_eq_card]
  have hsum_lt :
      (∑ u ∈ Finset.univ.filter (fun u : Fin m ↦ u.val < s.filledCols),
          min (s.roundIdx - s.topEntries u) (k u)) <
        ∑ u ∈ Finset.univ.filter (fun u : Fin m ↦ u.val < s.filledCols), k u := by
    rw [← hs.px_eq]; exact lt_of_lt_of_le hpxlt (D.cumEast_le_sum_k hlt)
  by_contra hzero
  have hempty : Finset.univ.filter
      (fun u : Fin m ↦ u.val < s.filledCols ∧ s.roundIdx + 1 ≤ s.topEntries u + k u) = ∅ :=
    Finset.card_eq_zero.mp (by omega)
  have heq :
      (∑ u ∈ Finset.univ.filter (fun u : Fin m ↦ u.val < s.filledCols),
          min (s.roundIdx - s.topEntries u) (k u)) =
        ∑ u ∈ Finset.univ.filter (fun u : Fin m ↦ u.val < s.filledCols), k u := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    have hnot : ¬ (u.val < s.filledCols ∧ s.roundIdx + 1 ≤ s.topEntries u + k u) := fun hmem ↦
      Finset.notMem_empty u (hempty ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ u, hmem⟩)
    have hlt_r := hs.top_lt_round u hu; omega
  omega

private lemma card_filter_range_fin {m : ℕ} (a b : ℕ) (hb : b ≤ m) :
    (Finset.univ.filter (fun u : Fin m ↦ a ≤ u.val ∧ u.val < b)).card = b - a := by
  have hmap : (Finset.univ.filter (fun u : Fin m ↦ a ≤ u.val ∧ u.val < b)).map Fin.valEmbedding =
      Finset.Ico a b := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Ico]
    exact ⟨fun ⟨u, hu, hux⟩ ↦ hux ▸ hu, fun hx ↦ ⟨⟨x, by omega⟩, hx, rfl⟩⟩
  rw [← Finset.card_map Fin.valEmbedding, hmap, Nat.card_Ico]

private lemma bounceStep_inv {m : ℕ} {k : Fin m → ℕ} {D : KDyckPath k} {s : BounceState m}
    (hs : BounceInv k D s) (hlt : s.filledCols < m) :
    BounceInv k D (D.bounceStep s) ∧
      s.filledCols ≤ (D.bounceStep s).filledCols ∧
      (D.bounceStep s).roundIdx = s.roundIdx + 1 ∧
      (s.filledCols = 0 → 0 < (D.bounceStep s).filledCols) ∧
      (∀ u : Fin m, u.val < s.filledCols → (D.bounceStep s).topEntries u = s.topEntries u) ∧
      (∀ u : Fin m, s.filledCols ≤ u.val → u.val < (D.bounceStep s).filledCols →
        (D.bounceStep s).topEntries u = s.roundIdx) ∧
      (∀ d, s.filledCols ≤ d → d < (D.bounceStep s).filledCols → D.cumEast d ≤ s.px) ∧
      ((m - (D.bounceStep s).filledCols) + ((∑ j : Fin m, k j) - (D.bounceStep s).px) <
        (m - s.filledCols) + ((∑ j : Fin m, k j) - s.px)) := by
  by_cases hwait : 0 < s.filledCols ∧ s.px < D.cumEast s.filledCols
  · have hpos := countNextCells_pos_of_px_lt hs hlt hwait.2
    have hstep : D.bounceStep s =
        ⟨s.px + countNextCells k s.filledCols s.roundIdx s.topEntries, s.filledCols,
          s.roundIdx + 1, s.topEntries, s.bounceAcc⟩ := by
      simp [bounceStep, bounceStepAux, cumEast] at hwait ⊢; simp [hwait]
    have hinv' : BounceInv k D (D.bounceStep s) := by
      rw [hstep]
      refine ⟨le_of_lt hlt, fun u hu ↦ Nat.lt_succ_of_lt (hs.top_lt_round u hu), ?_, hs.acc_eq, ?_⟩
      · exact next_px_eq k s.px s.filledCols s.filledCols s.roundIdx s.topEntries s.topEntries
          le_rfl (fun _ _ ↦ rfl) (fun _ h₁ h₂ ↦ by omega)
          (fun u hu ↦ le_of_lt (hs.top_lt_round u hu)) hs.px_eq
      · intro _ _; simpa [hs.px_eq] using hwait.2
    have hpx'_le := hinv'.px_le_sum; rw [hstep] at hpx'_le; dsimp only at hpx'_le
    refine ⟨hinv', by rw [hstep], by rw [hstep], fun h0 ↦ by omega, fun _ _ ↦ by rw [hstep],
      fun _ h₁ h₂ ↦ ?_, fun _ h₁ h₂ ↦ ?_, ?_⟩
    · rw [hstep] at h₂; dsimp only at h₂; omega
    · rw [hstep] at h₂; dsimp only at h₂; omega
    · rw [hstep]; dsimp only; omega
  · set fc' := findStopColAux D.eastRun s.px (m - s.filledCols) s.filledCols
    have hspec := findStopColAux_spec D s.px (m - s.filledCols) s.filledCols (le_of_lt hlt) le_rfl
    have hgt : s.filledCols < fc' := hspec.1 hlt
    have hfc'_le : fc' ≤ m := hspec.2.1
    set top' : Fin m → ℕ := fun u ↦
      if s.filledCols ≤ u.val ∧ u.val < fc' then s.roundIdx else s.topEntries u
    have hstep : D.bounceStep s =
        ⟨s.px + countNextCells k fc' s.roundIdx top', fc', s.roundIdx + 1, top',
          s.bounceAcc + s.roundIdx * (fc' - s.filledCols)⟩ := by
      have hwait' : ¬ (0 < s.filledCols ∧ s.px < cumEastAux D.eastRun s.filledCols) := hwait
      simp [bounceStep, bounceStepAux, hwait', fc', top']
    have htop_le : ∀ u : Fin m, u.val < fc' → top' u ≤ s.roundIdx := fun u hu ↦ by
      simp only [top']; split_ifs with hnew
      · exact le_rfl
      · exact le_of_lt (hs.top_lt_round u (by omega))
    have hkeep : ∀ u : Fin m, u.val < s.filledCols → top' u = s.topEntries u := fun u hu ↦ by
      simp [top', Nat.not_le.mpr hu]
    have hnew : ∀ u : Fin m, s.filledCols ≤ u.val → u.val < fc' → top' u = s.roundIdx :=
      fun u h₁ h₂ ↦ by simp [top', h₁, h₂]
    have hinv' : BounceInv k D (D.bounceStep s) := by
      rw [hstep]
      refine ⟨hfc'_le, ?_, next_px_eq k s.px s.filledCols fc' s.roundIdx s.topEntries top'
        (le_of_lt hgt) hkeep hnew htop_le hs.px_eq, ?_, ?_⟩
      · intro u hu; simp only
        by_cases hu₀ : u.val < s.filledCols
        · rw [hkeep u hu₀]; exact Nat.lt_succ_of_lt (hs.top_lt_round u hu₀)
        · rw [hnew u (by omega) hu]; exact Nat.lt_succ_self _
      · simp only
        have hpart : Finset.univ.filter (fun u : Fin m ↦ u.val < fc') =
            Finset.univ.filter (fun u : Fin m ↦ u.val < s.filledCols) ∪
              Finset.univ.filter (fun u : Fin m ↦ s.filledCols ≤ u.val ∧ u.val < fc') := by
          ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        have hdisj : Disjoint
            (Finset.univ.filter (fun u : Fin m ↦ u.val < s.filledCols))
            (Finset.univ.filter (fun u : Fin m ↦ s.filledCols ≤ u.val ∧ u.val < fc')) := by
          rw [Finset.disjoint_filter]; intro _ _ _ _; omega
        rw [hpart, Finset.sum_union hdisj]
        have hsum₁ : (∑ u ∈ Finset.univ.filter (fun u : Fin m ↦ u.val < s.filledCols), top' u) =
            s.bounceAcc := by
          rw [hs.acc_eq]; refine Finset.sum_congr rfl fun u hu ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu; exact hkeep u hu
        have hsum₂ : (∑ u ∈ Finset.univ.filter (fun u : Fin m ↦ s.filledCols ≤ u.val ∧ u.val < fc'),
            top' u) = s.roundIdx * (fc' - s.filledCols) := by
          have hconst :
              (∑ u ∈ Finset.univ.filter (fun u : Fin m ↦ s.filledCols ≤ u.val ∧ u.val < fc'),
                  top' u) =
                ∑ _u ∈ Finset.univ.filter (fun u : Fin m ↦ s.filledCols ≤ u.val ∧ u.val < fc'),
                  s.roundIdx := Finset.sum_congr rfl fun u hu ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu; exact hnew u hu.1 hu.2
          rw [hconst, Finset.sum_const, smul_eq_mul, card_filter_range_fin s.filledCols fc' hfc'_le,
            Nat.mul_comm]
        rw [hsum₁, hsum₂]
      · intro hfc'_lt _
        simp only [Nat.add_sub_cancel]
        rw [← sum_min_extend_eq k s.filledCols fc' s.roundIdx s.topEntries top'
          (le_of_lt hgt) hkeep hnew, ← hs.px_eq]
        exact hspec.2.2.2 hfc'_lt
    refine ⟨hinv', by rw [hstep]; exact le_of_lt hgt, by rw [hstep],
      fun _ ↦ by rw [hstep]; dsimp only; omega, fun u hu ↦ by rw [hstep]; exact hkeep u hu,
      fun u h₁ h₂ ↦ by rw [hstep] at h₂ ⊢; exact hnew u h₁ h₂, ?_, by rw [hstep]; dsimp only; omega⟩
    intro d hd₁ hd₂; rw [hstep] at hd₂; dsimp only at hd₂
    by_cases hd : d = s.filledCols
    · subst hd
      by_cases h0 : s.filledCols = 0
      · rw [h0, D.cumEast_zero]; exact Nat.zero_le _
      · omega
    · exact hspec.2.2.1 d (by omega) hd₂

private lemma bounceLoopEast_spec {m : ℕ} {k : Fin m → ℕ} (D : KDyckPath k) :
    ∀ (fuel : ℕ) (s : BounceState m),
      BounceInv k D s →
      (m - s.filledCols) + ((∑ j : Fin m, k j) - s.px) ≤ fuel →
      let res := bounceLoopEast k D.eastRun fuel s
      res.filledCols = m ∧
        res.bounceAcc = (∑ j : Fin m, res.topEntries j) ∧
        (∀ u : Fin m, u.val < s.filledCols → res.topEntries u = s.topEntries u) ∧
        (s.filledCols = 0 → s.roundIdx = 0 → ∀ hm : 0 < m, res.topEntries ⟨0, hm⟩ = 0) ∧
        (∀ {c : ℕ} (hc : c + 1 < m), s.filledCols ≤ c + 1 →
          res.topEntries ⟨c, Nat.lt_of_succ_lt hc⟩ ≤ res.topEntries ⟨c + 1, hc⟩ ∧
            D.startX ⟨c + 1, hc⟩ ≤
              (∑ u ∈ Finset.univ.filter (· < (⟨c + 1, hc⟩ : Fin m)),
                min (res.topEntries ⟨c + 1, hc⟩ - res.topEntries u) (k u)) ∧
            (res.topEntries ⟨c, Nat.lt_of_succ_lt hc⟩ < res.topEntries ⟨c + 1, hc⟩ →
              (∑ u ∈ Finset.univ.filter (· < (⟨c + 1, hc⟩ : Fin m)),
                min (res.topEntries ⟨c + 1, hc⟩ - 1 - res.topEntries u) (k u)) <
                D.startX ⟨c + 1, hc⟩))
  | 0, s, hs, hfuel => by
    have hfcm : s.filledCols = m := by have := hs.filledCols_le; omega
    have huniv : Finset.univ.filter (fun u : Fin m ↦ u.val < s.filledCols) = Finset.univ := by
      ext u; simp [hfcm]
    refine ⟨hfcm, ?_, fun _ _ ↦ rfl, fun h0 _ hm ↦ by omega, fun {c} hc hsc ↦ by omega⟩
    simp [bounceLoopEast, hs.acc_eq, huniv]
  | fuel + 1, s, hs, hfuel => by
    simp only [bounceLoopEast]
    split_ifs with hlt
    · obtain ⟨hinv', hfc_le, hround, hpos0, hkeep, hnew, hd_le, hmeas⟩ := bounceStep_inv hs hlt
      set s' := D.bounceStep s
      have hs'_def : bounceStepAux k D.eastRun s = s' := rfl
      rw [hs'_def]
      obtain ⟨ih_fc, ih_acc, ih_keep, _, ih_succ⟩ :=
        bounceLoopEast_spec D fuel s' hinv' (by omega)
      set res := bounceLoopEast k D.eastRun fuel s'
      refine ⟨ih_fc, ih_acc, fun u hu ↦ ?_, fun hfc0 hr0 hm ↦ ?_, fun {c} hc hsc ↦ ?_⟩
      · rw [ih_keep u (lt_of_lt_of_le hu hfc_le), hkeep u hu]
      · have h0lt : 0 < s'.filledCols := hpos0 hfc0
        rw [ih_keep ⟨0, hm⟩ h0lt, hnew ⟨0, hm⟩ (by omega) h0lt, hr0]
      · by_cases hcs' : s'.filledCols ≤ c + 1
        · exact ih_succ hc hcs'
        · have hcs'_lt : c + 1 < s'.filledCols := Nat.lt_of_not_le hcs'
          have htc1 : res.topEntries ⟨c + 1, hc⟩ = s.roundIdx := by
            rw [ih_keep ⟨c + 1, hc⟩ hcs'_lt, hnew ⟨c + 1, hc⟩ hsc hcs'_lt]
          have htc_lt_s' : c < s'.filledCols := Nat.lt_of_succ_lt hcs'_lt
          have htc_eq : res.topEntries ⟨c, Nat.lt_of_succ_lt hc⟩ =
              s'.topEntries ⟨c, Nat.lt_of_succ_lt hc⟩ :=
            ih_keep ⟨c, Nat.lt_of_succ_lt hc⟩ htc_lt_s'
          have hc_val : (⟨c, Nat.lt_of_succ_lt hc⟩ : Fin m).val = c := rfl
          refine ⟨?_, ?_, ?_⟩
          · rw [htc1, htc_eq]
            by_cases hc₀ : c < s.filledCols
            · rw [hkeep ⟨c, Nat.lt_of_succ_lt hc⟩ hc₀]
              exact le_of_lt (hs.top_lt_round ⟨c, Nat.lt_of_succ_lt hc⟩ hc₀)
            · rw [hnew ⟨c, Nat.lt_of_succ_lt hc⟩ (by rw [hc_val]; omega) htc_lt_s']
          · rw [htc1]
            have hle_px : D.startX ⟨c + 1, hc⟩ ≤ s.px := by
              rw [← D.cumEast_eq_startX hc]; exact hd_le (c + 1) hsc hcs'_lt
            have hfilt : Finset.univ.filter (· < (⟨c + 1, hc⟩ : Fin m)) =
                Finset.univ.filter (fun u : Fin m ↦ u.val < c + 1) := by ext u; simp [Fin.lt_def]
            rw [hfilt, ← sum_min_extend_eq k s.filledCols (c + 1) s.roundIdx s.topEntries
              res.topEntries hsc
              (fun u hu ↦ by rw [ih_keep u (lt_of_lt_of_le hu hfc_le), hkeep u hu])
              (fun u h₁ h₂ ↦ by
                have hu_s' : u.val < s'.filledCols := lt_trans h₂ hcs'_lt
                rw [ih_keep u hu_s', hnew u h₁ hu_s']), ← hs.px_eq]
            exact hle_px
          · intro hlt_top
            rw [htc1] at hlt_top ⊢
            have hc₀ : c < s.filledCols := by
              by_contra hnc₀
              rw [htc_eq, hnew ⟨c, Nat.lt_of_succ_lt hc⟩ (by rw [hc_val]; omega) htc_lt_s']
                at hlt_top
              exact Nat.lt_irrefl _ hlt_top
            have hfc_eq : s.filledCols = c + 1 := by omega
            have hpv := hs.prev_lt hlt (by omega)
            rw [show D.cumEast s.filledCols = D.startX ⟨c + 1, hc⟩ by
              rw [hfc_eq, D.cumEast_eq_startX hc]] at hpv
            have hfilter : Finset.univ.filter (· < (⟨c + 1, hc⟩ : Fin m)) =
                Finset.univ.filter (fun u : Fin m ↦ u.val < s.filledCols) := by
              ext u; simp [Fin.lt_def, hfc_eq]
            have hsum_same :
                (∑ u ∈ Finset.univ.filter (· < (⟨c + 1, hc⟩ : Fin m)),
                    min (s.roundIdx - 1 - res.topEntries u) (k u)) =
                  ∑ u ∈ Finset.univ.filter (fun u : Fin m ↦ u.val < s.filledCols),
                    min (s.roundIdx - 1 - s.topEntries u) (k u) := by
              rw [hfilter]; refine Finset.sum_congr rfl fun u hu ↦ ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
              rw [ih_keep u (lt_of_lt_of_le hu hfc_le), hkeep u hu]
            rw [hsum_same]; exact hpv
    · have hfcm : s.filledCols = m := le_antisymm hs.filledCols_le (Nat.not_lt.mp hlt)
      have huniv : Finset.univ.filter (fun u : Fin m ↦ u.val < s.filledCols) = Finset.univ := by
        ext u; simp [hfcm]
      refine ⟨hfcm, ?_, fun _ _ ↦ rfl, fun h0 _ hm ↦ by omega, fun {c} hc hsc ↦ by omega⟩
      rw [hs.acc_eq, huniv]

private lemma initBounceState_inv {m : ℕ} {k : Fin m → ℕ} (D : KDyckPath k) :
    BounceInv k D (initBounceState m) where
  filledCols_le := Nat.zero_le m
  top_lt_round := fun _ hu ↦ absurd hu (Nat.not_lt_zero _)
  px_eq := by simp [initBounceState]
  acc_eq := by simp [initBounceState]
  prev_lt := fun _ hr ↦ absurd hr (Nat.not_lt_zero _)

private lemma init_fuel_le {m : ℕ} (k : Fin m → ℕ) :
    (m - (initBounceState m).filledCols) + ((∑ j : Fin m, k j) - (initBounceState m).px) ≤
      bounceFuel k := by simp [initBounceState, bounceFuel_eq]

end BounceProofs

/-- Xin and Zhang's bounce statistic equals the sum of the first-row entries of the rank tableau. -/
theorem bounce_eq_sum_rankTableauTop {m : ℕ} {k : Fin m → ℕ} (D : KDyckPath k) :
    D.bounce = ∑ j : Fin m, D.rankTableauTop j :=
  (bounceLoopEast_spec D (bounceFuel k) (initBounceState m)
    (initBounceState_inv D) (init_fuel_le k)).2.1

/-- Column `0` of the rank tableau always has top entry `0`. -/
@[simp, grind =]
theorem rankTableauTop_zero {m : ℕ} {k : Fin m → ℕ} (D : KDyckPath k) (hm : 0 < m) :
    D.rankTableauTop ⟨0, hm⟩ = 0 :=
  (bounceLoopEast_spec D (bounceFuel k) (initBounceState m)
    (initBounceState_inv D) (init_fuel_le k)).2.2.2.1 rfl rfl hm

/-- Complete inductive characterization of the first-row entries `D.rankTableauTop`: for every
`c + 1 < m`, `D.rankTableauTop ⟨c + 1, hc⟩ = t` holds if and only if `t` is at least the previous
entry `D.rankTableauTop ⟨c, _⟩`, round `t` reaches at least `D.startX ⟨c + 1, hc⟩`, and if
`t > D.rankTableauTop ⟨c, _⟩` then round `t - 1` fell strictly short of `D.startX ⟨c + 1, hc⟩`. -/
theorem rankTableauTop_succ_eq_iff {m : ℕ} {k : Fin m → ℕ} (D : KDyckPath k) {c : ℕ}
    (hc : c + 1 < m) (t : ℕ) :
    D.rankTableauTop ⟨c + 1, hc⟩ = t ↔
      D.rankTableauTop ⟨c, Nat.lt_of_succ_lt hc⟩ ≤ t ∧
        D.startX ⟨c + 1, hc⟩ ≤
          (∑ u ∈ Finset.univ.filter (· < (⟨c + 1, hc⟩ : Fin m)),
            min (t - D.rankTableauTop u) (k u)) ∧
        (D.rankTableauTop ⟨c, Nat.lt_of_succ_lt hc⟩ < t →
          (∑ u ∈ Finset.univ.filter (· < (⟨c + 1, hc⟩ : Fin m)),
            min (t - 1 - D.rankTableauTop u) (k u)) < D.startX ⟨c + 1, hc⟩) := by
  have hfwd :
      D.rankTableauTop ⟨c, Nat.lt_of_succ_lt hc⟩ ≤ D.rankTableauTop ⟨c + 1, hc⟩ ∧
        D.startX ⟨c + 1, hc⟩ ≤
          (∑ u ∈ Finset.univ.filter (· < (⟨c + 1, hc⟩ : Fin m)),
            min (D.rankTableauTop ⟨c + 1, hc⟩ - D.rankTableauTop u) (k u)) ∧
        (D.rankTableauTop ⟨c, Nat.lt_of_succ_lt hc⟩ < D.rankTableauTop ⟨c + 1, hc⟩ →
          (∑ u ∈ Finset.univ.filter (· < (⟨c + 1, hc⟩ : Fin m)),
            min (D.rankTableauTop ⟨c + 1, hc⟩ - 1 - D.rankTableauTop u) (k u)) <
            D.startX ⟨c + 1, hc⟩) :=
    (bounceLoopEast_spec D (bounceFuel k) (initBounceState m)
      (initBounceState_inv D) (init_fuel_le k)).2.2.2.2 hc (Nat.zero_le _)
  refine ⟨fun h ↦ h ▸ hfwd, fun ⟨hle, hreach, hprev⟩ ↦ ?_⟩
  set t₀ := D.rankTableauTop ⟨c + 1, hc⟩
  have hmono : ∀ {r₁ r₂ : ℕ}, r₁ ≤ r₂ →
      (∑ u ∈ Finset.univ.filter (· < (⟨c + 1, hc⟩ : Fin m)), min (r₁ - D.rankTableauTop u) (k u)) ≤
        ∑ u ∈ Finset.univ.filter (· < (⟨c + 1, hc⟩ : Fin m)), min (r₂ - D.rankTableauTop u) (k u) :=
    fun hr ↦ Finset.sum_le_sum fun _ _ ↦ by omega
  by_cases hlt₁ : t < t₀
  · have := hfwd.2.2 (lt_of_le_of_lt hle hlt₁); have := hmono (show t ≤ t₀ - 1 by omega); omega
  · by_cases hlt₂ : t₀ < t
    · have := hprev (lt_of_le_of_lt hfwd.1 hlt₂); have := hmono (show t₀ ≤ t - 1 by omega)
      have := hfwd.2.1; omega
    · omega

/-- The first-row entries of the rank tableau are weakly increasing from left to right. -/
theorem rankTableauTop_mono {m : ℕ} {k : Fin m → ℕ} (D : KDyckPath k) {i j : Fin m} (hij : i ≤ j) :
    D.rankTableauTop i ≤ D.rankTableauTop j := by
  obtain ⟨d, hd⟩ : ∃ d, j.val = i.val + d := Nat.exists_eq_add_of_le hij
  have haux : ∀ d (hd_lt : i.val + d < m),
      D.rankTableauTop i ≤ D.rankTableauTop ⟨i.val + d, hd_lt⟩ := by
    intro d; induction d with
    | zero =>
      intro hd_lt
      rw [show (⟨i.val + 0, hd_lt⟩ : Fin m) = i from Fin.ext (Nat.add_zero _)]
    | succ d ih =>
      intro hd_lt
      exact le_trans (ih (Nat.lt_of_succ_lt hd_lt))
        ((D.rankTableauTop_succ_eq_iff hd_lt _).mp rfl).1
  rw [show j = ⟨i.val + d, hd ▸ j.isLt⟩ from Fin.ext hd]
  exact haux d (hd ▸ j.isLt)

/-- Column `1` of the rank tableau has top entry equal to the initial east run `D.eastRun 0`. -/
@[simp, grind =]
theorem rankTableauTop_one {m : ℕ} {k : Fin m → ℕ} (D : KDyckPath k) (hm : 1 < m) :
    D.rankTableauTop ⟨1, hm⟩ = D.eastRun ⟨0, Nat.lt_of_succ_lt hm⟩ := by
  rw [D.rankTableauTop_succ_eq_iff hm]
  have hm0 : 0 < m := Nat.lt_of_succ_lt hm
  have hfilt : Finset.univ.filter (· < (⟨1, hm⟩ : Fin m)) = {⟨0, hm0⟩} := by
    ext ⟨u, hu⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
      Fin.lt_def]
    omega
  have hx1 : D.startX ⟨1, hm⟩ = D.eastRun ⟨0, hm0⟩ := by simpa using D.startX_succ hm
  have hle_k0 : D.eastRun ⟨0, hm0⟩ ≤ k ⟨0, hm0⟩ := by
    have := D.startX_le_startY ⟨1, hm⟩
    rw [hx1, startY_succ k hm, startY_zero] at this; simpa using this
  rw [hfilt, hx1, Finset.sum_singleton, Finset.sum_singleton, D.rankTableauTop_zero hm0]
  exact ⟨Nat.zero_le _, by omega, fun _ ↦ by omega⟩

end KDyckPath

end BounceAlgorithm

/-! ### 4. Refined and partition $q,t$-Catalan polynomials and sharpness counterexample -/

section Polynomials

/-- Xin and Zhang's refined $q,t$-Catalan polynomial evaluated at `(q, t)` in a semiring `R`:
$C_{\vec{k}}(q, t) =
  \sum_{D \in \mathcal{D}_{\vec{k}}} q^{\mathrm{area}(D)} t^{\mathrm{bounce}(D)}$. -/
def refinedQtCatalan {m : ℕ} {R : Type*} [Semiring R] (k : Fin m → ℕ) (q t : R) : R :=
  ∑ D : KDyckPath k, q ^ D.area * t ^ D.bounce

/-- Definitional unfolding of `Combinatorics.refinedQtCatalan`. -/
theorem refinedQtCatalan_def {m : ℕ} {R : Type*} [Semiring R] (k : Fin m → ℕ) (q t : R) :
    refinedQtCatalan k q t = ∑ D : KDyckPath k, q ^ D.area * t ^ D.bounce := rfl

/-- Formal two-variable polynomial $C_{\vec{k}}(X_0, X_1) \in \mathbb{N}[X_0, X_1]$ representing
Xin and Zhang's refined $q,t$-Catalan number. -/
noncomputable def refinedQtCatalanPoly {m : ℕ} (k : Fin m → ℕ) : MvPolynomial (Fin 2) ℕ :=
  refinedQtCatalan k (MvPolynomial.X 0) (MvPolynomial.X 1)

/-- Definitional unfolding of `Combinatorics.refinedQtCatalanPoly`. -/
theorem refinedQtCatalanPoly_def {m : ℕ} (k : Fin m → ℕ) :
    refinedQtCatalanPoly k = refinedQtCatalan k (MvPolynomial.X 0) (MvPolynomial.X 1) := rfl

/-- Evaluating `refinedQtCatalanPoly k` at `![q, t]` in any commutative semiring `R` recovers
`refinedQtCatalan k q t`. -/
@[simp, grind =]
theorem eval₂_refinedQtCatalanPoly {m : ℕ} (k : Fin m → ℕ) {R : Type*} [CommSemiring R]
    (f : ℕ →+* R) (q t : R) :
    MvPolynomial.eval₂ f ![q, t] (refinedQtCatalanPoly k) = refinedQtCatalan k q t := by
  simp [refinedQtCatalanPoly_def, refinedQtCatalan_def, MvPolynomial.eval₂_sum,
    MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X]

/-- Variable-swap symmetry of `refinedQtCatalanPoly k` implies `refinedQtCatalan k q t =
refinedQtCatalan k t q` in every commutative semiring `R`. -/
theorem refinedQtCatalan_symm_of_poly_symm {m : ℕ} {k : Fin m → ℕ}
    (h : MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (refinedQtCatalanPoly k) =
      refinedQtCatalanPoly k)
    {R : Type*} [CommSemiring R] (q t : R) :
    refinedQtCatalan k q t = refinedQtCatalan k t q := by
  have heval := congrArg (MvPolynomial.eval₂ (Nat.castRingHom R) ![q, t]) h
  rw [eval₂_refinedQtCatalanPoly, MvPolynomial.eval₂_rename] at heval
  have hcomp : (![q, t] ∘ ⇑(Equiv.swap (0 : Fin 2) 1)) = ![t, q] := by ext i; fin_cases i <;> rfl
  rw [hcomp, eval₂_refinedQtCatalanPoly] at heval; exact heval.symm

/-- Equivalence between `Equiv.swap 0 1`-symmetry of `refinedQtCatalanPoly k` over `ℕ` and
symmetry of `refinedQtCatalan k` at `(X 0, X 1)` over `ℤ`. -/
theorem refinedQtCatalanPoly_symm_iff_int {m : ℕ} {k : Fin m → ℕ} :
    MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (refinedQtCatalanPoly k) =
        refinedQtCatalanPoly k ↔
      refinedQtCatalan k (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) (MvPolynomial.X 1) =
        refinedQtCatalan k (MvPolynomial.X 1) (MvPolynomial.X 0) := by
  refine ⟨fun h ↦ refinedQtCatalan_symm_of_poly_symm h _ _, fun h ↦ ?_⟩
  apply MvPolynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective
  have hX : (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) ℤ) =
      ![MvPolynomial.X 0, MvPolynomial.X 1] := by ext i; fin_cases i <;> rfl
  have hcomp : ((MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) ℤ) ∘
      ⇑(Equiv.swap (0 : Fin 2) 1)) = ![MvPolynomial.X 1, MvPolynomial.X 0] := by
    ext i; fin_cases i <;> rfl
  rw [MvPolynomial.map_eq_eval₂Hom_C_comp, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_rename,
    hcomp, eval₂_refinedQtCatalanPoly, hX, eval₂_refinedQtCatalanPoly, h]
  rfl

/-- Indexes a permutation `l` of `lam` as a vector `Fin lam.length → ℕ`. -/
def vecOfPerm {lam l : List ℕ} (hl : l.length = lam.length) (i : Fin lam.length) : ℕ :=
  l[i.val]'(Nat.lt_of_lt_of_eq i.isLt hl.symm)

/-- Equality of `vecOfPerm` vectors implies equality of the underlying lists. -/
theorem vecOfPerm_inj {lam l₁ l₂ : List ℕ} (hl₁ : l₁.length = lam.length)
    (hl₂ : l₂.length = lam.length) (h : vecOfPerm hl₁ = vecOfPerm hl₂) : l₁ = l₂ :=
  List.ext_getElem (hl₁.trans hl₂.symm) fun i hi₁ _ ↦ congrFun h ⟨i, Nat.lt_of_lt_of_eq hi₁ hl₁⟩

/-- Injection sending a permutation `l` of `lam` to the corresponding vector
`Fin lam.length → ℕ`. -/
def vecOfPermSubtype (lam : List ℕ) :
    {l : List ℕ // l ∈ lam.permutations.toFinset} ↪ (Fin lam.length → ℕ) where
  toFun s := vecOfPerm (List.mem_permutations.mp (List.mem_toFinset.mp s.property)).length_eq
  inj' _ _ h := Subtype.ext (vecOfPerm_inj _ _ h)

/-- Finite set of all distinct north-step vectors `k : Fin lam.length → ℕ` whose entries are a
multiset permutation of `lam`. -/
def partitionVectors (lam : List ℕ) : Finset (Fin lam.length → ℕ) :=
  lam.permutations.toFinset.attach.map (vecOfPermSubtype lam)

@[simp, grind =]
theorem mem_partitionVectors_iff {lam : List ℕ} {k : Fin lam.length → ℕ} :
    k ∈ partitionVectors lam ↔ (List.ofFn k).Perm lam := by
  simp only [partitionVectors, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists,
    List.mem_toFinset, List.mem_permutations]
  constructor
  · rintro ⟨l, hperm, rfl⟩
    have hofFn : List.ofFn (vecOfPerm hperm.length_eq) = l :=
      List.ext_getElem (by simp [hperm.length_eq]) fun _ _ _ ↦ by simp [vecOfPerm]
    change (List.ofFn (vecOfPerm hperm.length_eq)).Perm lam
    rw [hofFn]; exact hperm
  · intro hperm
    refine ⟨List.ofFn k, hperm, funext fun i ↦ ?_⟩
    change vecOfPerm hperm.length_eq i = k i; simp [vecOfPerm]

/-- Partition-indexed $q,t$-Catalan polynomial $C_\lambda(q, t) = \sum_{\mu(\vec{k}) = \lambda}
C_{\vec{k}}(q, t)$ evaluated in a semiring `R`. -/
def partitionQtCatalan {R : Type*} [Semiring R] (lam : List ℕ) (q t : R) : R :=
  ∑ k ∈ partitionVectors lam, refinedQtCatalan k q t

/-- Definitional unfolding of `Combinatorics.partitionQtCatalan`. -/
theorem partitionQtCatalan_def {R : Type*} [Semiring R] (lam : List ℕ) (q t : R) :
    partitionQtCatalan lam q t = ∑ k ∈ partitionVectors lam, refinedQtCatalan k q t := rfl

/-- Formal two-variable polynomial $C_\lambda(X_0, X_1) \in \mathbb{N}[X_0, X_1]$ representing
Xin and Zhang's partition-indexed $q,t$-Catalan number. -/
noncomputable def partitionQtCatalanPoly (lam : List ℕ) : MvPolynomial (Fin 2) ℕ :=
  partitionQtCatalan lam (MvPolynomial.X 0) (MvPolynomial.X 1)

/-- Definitional unfolding of `Combinatorics.partitionQtCatalanPoly`. -/
theorem partitionQtCatalanPoly_def (lam : List ℕ) :
    partitionQtCatalanPoly lam = partitionQtCatalan lam (MvPolynomial.X 0) (MvPolynomial.X 1) := rfl

/-- `partitionQtCatalanPoly lam` expands as the sum of `refinedQtCatalanPoly k` over
`k ∈ partitionVectors lam`. -/
theorem partitionQtCatalanPoly_eq_sum (lam : List ℕ) :
    partitionQtCatalanPoly lam = ∑ k ∈ partitionVectors lam, refinedQtCatalanPoly k := rfl

/-- Evaluating `partitionQtCatalanPoly lam` at `![q, t]` recovers `partitionQtCatalan lam q t`. -/
@[simp, grind =]
theorem eval₂_partitionQtCatalanPoly (lam : List ℕ) {R : Type*} [CommSemiring R]
    (f : ℕ →+* R) (q t : R) :
    MvPolynomial.eval₂ f ![q, t] (partitionQtCatalanPoly lam) = partitionQtCatalan lam q t := by
  simp [partitionQtCatalanPoly_eq_sum, partitionQtCatalan_def, MvPolynomial.eval₂_sum]

/-- Variable-swap symmetry of `partitionQtCatalanPoly lam` implies `partitionQtCatalan lam q t =
partitionQtCatalan lam t q` in every commutative semiring `R`. -/
theorem partitionQtCatalan_symm_of_poly_symm {lam : List ℕ}
    (h : MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (partitionQtCatalanPoly lam) =
      partitionQtCatalanPoly lam)
    {R : Type*} [CommSemiring R] (q t : R) :
    partitionQtCatalan lam q t = partitionQtCatalan lam t q := by
  have heval := congrArg (MvPolynomial.eval₂ (Nat.castRingHom R) ![q, t]) h
  rw [eval₂_partitionQtCatalanPoly, MvPolynomial.eval₂_rename] at heval
  have hcomp : (![q, t] ∘ ⇑(Equiv.swap (0 : Fin 2) 1)) = ![t, q] := by ext i; fin_cases i <;> rfl
  rw [hcomp, eval₂_partitionQtCatalanPoly] at heval; exact heval.symm

/-- If every constituent rearrangement `k ∈ partitionVectors lam` satisfies `q,t`-symmetry at
`(q, t)`, then `partitionQtCatalan lam q t = partitionQtCatalan lam t q`. -/
theorem partitionQtCatalan_symm_of_forall {R : Type*} [Semiring R] {lam : List ℕ} {q t : R}
    (h : ∀ k ∈ partitionVectors lam, refinedQtCatalan k q t = refinedQtCatalan k t q) :
    partitionQtCatalan lam q t = partitionQtCatalan lam t q :=
  Finset.sum_congr rfl h

/-- If every constituent `refinedQtCatalanPoly k` (`k ∈ partitionVectors lam`) is symmetric under
swapping `X 0` and `X 1`, then so is `partitionQtCatalanPoly lam`. -/
theorem partitionQtCatalanPoly_symm_of_forall {lam : List ℕ}
    (h : ∀ k ∈ partitionVectors lam,
      MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (refinedQtCatalanPoly k) =
        refinedQtCatalanPoly k) :
    MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (partitionQtCatalanPoly lam) =
      partitionQtCatalanPoly lam := by
  rw [partitionQtCatalanPoly_eq_sum, map_sum]; exact Finset.sum_congr rfl h

/-- For a constant list `List.replicate m a`, `partitionVectors` is the singleton `{fun _ ↦ a}`. -/
@[simp, grind =]
theorem partitionVectors_replicate (m a : ℕ) :
    partitionVectors (List.replicate m a) = {fun _ ↦ a} := by
  ext k
  rw [mem_partitionVectors_iff, Finset.mem_singleton, List.perm_replicate]
  refine ⟨fun hk ↦ funext fun i ↦ ?_, ?_⟩
  · have hmem : k i ∈ List.ofFn k := List.mem_ofFn.mpr ⟨i, rfl⟩
    rw [hk] at hmem; exact List.eq_of_mem_replicate hmem
  · rintro rfl; exact List.ext_getElem (by simp) fun _ _ _ ↦ by simp

private lemma refinedQtCatalan_congr_len {m₁ m₂ : ℕ} (hm : m₁ = m₂) {R : Type*} [Semiring R]
    (k : Fin m₂ → ℕ) (q t : R) :
    refinedQtCatalan (fun i : Fin m₁ ↦ k (Fin.cast hm i)) q t = refinedQtCatalan k q t := by
  subst hm; rfl

/-- On a constant partition `List.replicate m a`, `partitionQtCatalan` agrees with
`refinedQtCatalan (fun _ : Fin m ↦ a)`. -/
@[simp, grind =]
theorem partitionQtCatalan_replicate {R : Type*} [Semiring R] (m a : ℕ) (q t : R) :
    partitionQtCatalan (List.replicate m a) q t = refinedQtCatalan (fun _ : Fin m ↦ a) q t := by
  rw [partitionQtCatalan_def, partitionVectors_replicate, Finset.sum_singleton]
  exact refinedQtCatalan_congr_len (List.length_replicate) (fun _ : Fin m ↦ a) q t

/-- Formal-polynomial counterpart of `partitionQtCatalan_replicate`. -/
@[simp, grind =]
theorem partitionQtCatalanPoly_replicate (m a : ℕ) :
    partitionQtCatalanPoly (List.replicate m a) = refinedQtCatalanPoly (fun _ : Fin m ↦ a) :=
  partitionQtCatalan_replicate m a _ _

/-! #### Concrete evaluations and four-part sharpness counterexample -/

section ConcreteEvaluations

private lemma refinedQtCatalan_eq_list_sum {m : ℕ} {R : Type*} [Semiring R] (k : Fin m → ℕ)
    (q t : R) :
    refinedQtCatalan k q t =
      (((KDyckPath.redRankList k).map fun r ↦
        q ^ ((List.finRange m).map r).sum *
          t ^ KDyckPath.bounceOfEastRun k (KDyckPath.eastRunOfRedRank k r))).sum := by
  rw [refinedQtCatalan_def]
  change ∑ D ∈ (Finset.univ : Finset {r : Fin m → ℕ // IsRedRankSeq k r}).map
    (KDyckPath.redRankEquiv k).symm.toEmbedding, q ^ D.area * t ^ D.bounce = _
  rw [Finset.sum_map]
  have hcongr :
      (∑ r : {r : Fin m → ℕ // IsRedRankSeq k r},
        q ^ ((KDyckPath.redRankEquiv k).symm r).area *
          t ^ ((KDyckPath.redRankEquiv k).symm r).bounce) =
      ∑ r : {r : Fin m → ℕ // IsRedRankSeq k r},
        q ^ ((List.finRange m).map r.val).sum *
          t ^ KDyckPath.bounceOfEastRun k (KDyckPath.eastRunOfRedRank k r.val) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [KDyckPath.area_redRankEquiv_symm, Fin.sum_univ_def]; rfl
  dsimp only [Equiv.toEmbedding_apply]; rw [hcongr]
  change (Multiset.map (fun r : {r : Fin m → ℕ // IsRedRankSeq k r} ↦
    q ^ ((List.finRange m).map r.val).sum *
      t ^ KDyckPath.bounceOfEastRun k (KDyckPath.eastRunOfRedRank k r.val))
    (Multiset.ofList ((KDyckPath.redRankList k).attach.map fun ⟨r, hr⟩ ↦
      ⟨r, KDyckPath.mem_redRankList_iff.mp hr⟩))).sum = _
  rw [Multiset.map_coe, Multiset.sum_coe, List.map_map]
  congr 1
  have hmap :
      List.map
        ((fun r : {r : Fin m → ℕ // IsRedRankSeq k r} ↦
          q ^ ((List.finRange m).map r.val).sum *
            t ^ KDyckPath.bounceOfEastRun k (KDyckPath.eastRunOfRedRank k r.val)) ∘
          fun x : {r // r ∈ KDyckPath.redRankList k} ↦
            ⟨x.val, KDyckPath.mem_redRankList_iff.mp x.property⟩)
        (KDyckPath.redRankList k).attach =
      ((KDyckPath.redRankList k).attach.map Subtype.val).map (fun r ↦
        q ^ ((List.finRange m).map r).sum *
          t ^ KDyckPath.bounceOfEastRun k (KDyckPath.eastRunOfRedRank k r)) := by
    rw [List.map_map]; rfl
  rw [hmap]
  change ((KDyckPath.redRankList k).attach.unattach).map _ = _
  rw [List.unattach_attach]

/-- Explicit evaluation $C_{(1, 2)}(q, t) = q + t$. -/
@[simp, grind =]
theorem refinedQtCatalan_pair_one_two {R : Type*} [Semiring R] (q t : R) :
    refinedQtCatalan ![1, 2] q t = q + t := by
  have hpairs :
      ((KDyckPath.redRankList ![1, 2]).map fun r ↦
        (((List.finRange 2).map r).sum,
          KDyckPath.bounceOfEastRun ![1, 2] (KDyckPath.eastRunOfRedRank ![1, 2] r))) =
        [(0, 1), (1, 0)] := by decide
  rw [refinedQtCatalan_eq_list_sum]
  trans ((List.map (fun p : ℕ × ℕ ↦ q ^ p.1 * t ^ p.2)
    ((KDyckPath.redRankList ![1, 2]).map fun r ↦
      (((List.finRange 2).map r).sum,
        KDyckPath.bounceOfEastRun ![1, 2] (KDyckPath.eastRunOfRedRank ![1, 2] r)))).sum)
  · rw [List.map_map]; rfl
  · rw [hpairs]; simp [add_comm]

/-- Explicit evaluation $C_{(2, 1)}(q, t) = q^2 + q t + t^2$. -/
@[simp, grind =]
theorem refinedQtCatalan_pair_two_one {R : Type*} [Semiring R] (q t : R) :
    refinedQtCatalan ![2, 1] q t = q ^ 2 + q * t + t ^ 2 := by
  have hpairs :
      ((KDyckPath.redRankList ![2, 1]).map fun r ↦
        (((List.finRange 2).map r).sum,
          KDyckPath.bounceOfEastRun ![2, 1] (KDyckPath.eastRunOfRedRank ![2, 1] r))) =
        [(0, 2), (1, 1), (2, 0)] := by decide
  rw [refinedQtCatalan_eq_list_sum]
  trans ((List.map (fun p : ℕ × ℕ ↦ q ^ p.1 * t ^ p.2)
    ((KDyckPath.redRankList ![2, 1]).map fun r ↦
      (((List.finRange 2).map r).sum,
        KDyckPath.bounceOfEastRun ![2, 1] (KDyckPath.eastRunOfRedRank ![2, 1] r)))).sum)
  · rw [List.map_map]; rfl
  · rw [hpairs]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      pow_zero, pow_one, one_mul, mul_one]; abel

/-- Explicit evaluation $C_{(2, 1)}(q, t) + C_{(1, 2)}(q, t) = q^2 + q t + t^2 + q + t$ for the
partition $\lambda = [2, 1]$. -/
@[simp, grind =]
theorem partitionQtCatalan_two_one {R : Type*} [Semiring R] (q t : R) :
    partitionQtCatalan [2, 1] q t = q ^ 2 + q * t + t ^ 2 + q + t := by
  have hpv : (partitionVectors [2, 1] : Finset (Fin 2 → ℕ)) = {![2, 1], ![1, 2]} := by
    ext k
    rw [mem_partitionVectors_iff, Finset.mem_insert, Finset.mem_singleton]
    have hof : List.ofFn k = [k 0, k 1] := by simp [List.ofFn_succ]
    rw [hof]
    constructor
    · intro hp
      have hsum : ([k 0, k 1] : List ℕ).sum = ([2, 1] : List ℕ).sum := hp.sum_eq
      have hmem : (2 : ℕ) ∈ ([k 0, k 1] : List ℕ) := hp.mem_iff.mpr (by simp)
      simp only [List.sum_cons, List.sum_nil, List.mem_cons, List.not_mem_nil, or_false]
        at hsum hmem
      rcases hmem with h0 | h1
      · left; ext i; fin_cases i <;> simp <;> omega
      · right; ext i; fin_cases i <;> simp <;> omega
    · rintro (rfl | rfl)
      · exact List.Perm.refl _
      · exact List.Perm.swap 2 1 []
  have hne : (![2, 1] : Fin 2 → ℕ) ≠ ![1, 2] := fun h ↦ by
    have h0 := congrFun h 0; simp at h0
  rw [partitionQtCatalan_def]
  change ∑ k ∈ (partitionVectors [2, 1] : Finset (Fin 2 → ℕ)), refinedQtCatalan k q t = _
  rw [hpv]
  trans refinedQtCatalan ![2, 1] q t + refinedQtCatalan ![1, 2] q t
  · convert Finset.sum_pair hne
  · rw [refinedQtCatalan_pair_two_one, refinedQtCatalan_pair_one_two]; abel

/-- Xin and Zhang's four-part counterexample: $C_{(1, 1, 2, 1)}(q, t)$ is not symmetric in $q$ and
$t$, witnessed at $(q, t) = (2, 3)$ in $\mathbb{Z}$. -/
theorem not_symm_refinedQtCatalan_1121 :
    refinedQtCatalan ![1, 1, 2, 1] (2 : ℤ) (3 : ℤ) ≠
      refinedQtCatalan ![1, 1, 2, 1] (3 : ℤ) (2 : ℤ) := by
  rw [refinedQtCatalan_eq_list_sum, refinedQtCatalan_eq_list_sum]
  decide

/-- Polynomial-level asymmetry of $C_{(1, 1, 2, 1)}(X_0, X_1)$ under swapping $X_0$ and $X_1$. -/
theorem not_symm_refinedQtCatalanPoly_1121 :
    MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (refinedQtCatalanPoly ![1, 1, 2, 1]) ≠
      refinedQtCatalanPoly ![1, 1, 2, 1] :=
  fun h ↦ not_symm_refinedQtCatalan_1121 (refinedQtCatalan_symm_of_poly_symm h (2 : ℤ) (3 : ℤ))

end ConcreteEvaluations

end Polynomials

end Combinatorics
