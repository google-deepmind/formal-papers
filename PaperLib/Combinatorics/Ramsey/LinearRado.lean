module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Lattice.Nat

import PaperLib.Combinatorics.Ramsey.VanDerWaerden
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Rado Numbers, Unconditional Finiteness, and Znám's Lower Bound

This module develops the classical arithmetic Ramsey theory of single homogeneous linear equations
$\sum_{i=1}^k a_i x_i = x_{k+1}$ and $\sum_{i=1}^k x_i = x_{k+1}$ over positive integers under
finite colorings of discrete intervals $\{1, \dots, n\}$, proved under standard Lean axioms.

## Main declarations

- `Nat.HasMonoWeightedLinearSol`, `Nat.IsWeightedLinearRadoRamsey`, `Nat.weightedLinearRado₂`:
  monochromatic solutions, Ramsey threshold predicate, and the 2-color Rado number
  $R(a_1, \dots, a_k)$ for $\sum_{i=1}^k a_i x_i = y$.
- `Nat.HasMonoLinearSol`, `Nat.IsLinearRadoRamsey`, `Nat.linearRado`: monochromatic solutions,
  Ramsey threshold predicate, and the $r$-color Schur--Rado number $R_r(k)$ for
  $\sum_{i=1}^k x_i = y$.
- `Nat.exists_isLinearRadoRamsey`, `Nat.isLeast_linearRado`, `Nat.linearRado_le_iff`,
  `Nat.lt_linearRado_iff`: unconditional finiteness of $R_r(k)$ for $k \ge 1$ via Brauer's
  monochromatic arithmetic progression theorem and least-element characterizations.
- `Nat.exists_isWeightedLinearRadoRamsey_two`, `Nat.one_le_weightedLinearRado₂`,
  `Nat.isLeast_weightedLinearRado₂`, `Nat.weightedLinearRado₂_le_iff`,
  `Nat.lt_weightedLinearRado₂_iff`: unconditional finiteness of the 2-color off-diagonal Rado
  number $R(a_1, \dots, a_k)$ for $k \ge 2$ and positive integer weights via Bézout lattice descent.
- `Nat.linearRado_one`, `Nat.linearRado_mono_left`, `Nat.dvd_sub_one_mul_succ_pow_sub_one`,
  `Nat.znam_le_linearRado`, `Nat.schur_le_linearRado_two`, `Nat.linearRado_two_two`: exact 1-color
  evaluation $R_1(k) = k$, color-count monotonicity, Znám's lower bound
  $((k - 1)((k + 1)^r - 1)) / k + 1 \le R_r(k)$, Schur's lower bound
  $(3^r - 1) / 2 + 1 \le R_r(2)$, and the exact Schur number $R_2(2) = 5$.

## Source correspondence

- I. Schur, *Jahresber. Dtsch. Math.-Ver.* 25 (1916), 114–116; R. Rado, *Math. Z.* 36 (1933),
  424–470; B. M. Landman and A. Robertson, *Ramsey Theory on the Integers*, 2nd ed., AMS, 2014,
  Chapters 8–9.
- K. Myers and A. Robertson, *Electron. J. Combin.* 13 (2007), #R53; B. M. Landman and
  A. Robertson, *Ramsey Theory on the Integers*, 2nd ed., AMS, 2014, Theorem 9.2
.
- S. Znám, *Mat.-Fyz. Časopis Sloven. Akad. Vied* 17 (1966), 297–307; A. Beutelspacher and
  W. Brestovansky, *Lecture Notes in Math.* 969 (1982), 30–38 (
 ).

## References

* Collier Gaiser, Mojtaba Ramezanpour, *A sharp lower bound for some reciprocal Rado numbers*,
  arXiv:2607.04373 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace Nat

/-! ### 1. Monochromatic Solutions and Linear Rado Predicates -/

section Definitions

/-- Monochromatic solution to `∑ i : Fin k, a i * x i = y` under an `r`-coloring
`c : Finset.Icc 1 n → Fin r` of `{1, ..., n}`. -/
def HasMonoWeightedLinearSol (r : ℕ) {k : ℕ} (a : Fin k → ℕ) (n : ℕ)
    (c : Finset.Icc 1 n → Fin r) : Prop :=
  ∃ (x : Fin k → Finset.Icc 1 n) (y : Finset.Icc 1 n) (col : Fin r),
    (∀ i, c (x i) = col) ∧ c y = col ∧ ∑ i : Fin k, a i * (x i : ℕ) = (y : ℕ)

theorem hasMonoWeightedLinearSol_def (r : ℕ) {k : ℕ} (a : Fin k → ℕ) (n : ℕ)
    (c : Finset.Icc 1 n → Fin r) :
    HasMonoWeightedLinearSol r a n c =
      (∃ (x : Fin k → Finset.Icc 1 n) (y : Finset.Icc 1 n) (col : Fin r),
        (∀ i, c (x i) = col) ∧ c y = col ∧ ∑ i : Fin k, a i * (x i : ℕ) = (y : ℕ)) := by rfl

theorem hasMonoWeightedLinearSol_iff {r k : ℕ} {a : Fin k → ℕ} {n : ℕ}
    {c : Finset.Icc 1 n → Fin r} :
    HasMonoWeightedLinearSol r a n c ↔
      ∃ (x : Fin k → Finset.Icc 1 n) (y : Finset.Icc 1 n) (col : Fin r),
        (∀ i, c (x i) = col) ∧ c y = col ∧ ∑ i : Fin k, a i * (x i : ℕ) = (y : ℕ) := by rfl

/-- `n` is weighted linear-Rado Ramsey for `(r, a)` if `1 ≤ n` and every `r`-coloring of
`{1, ..., n}` admits a monochromatic solution to `∑ i : Fin k, a i * x i = y`. -/
def IsWeightedLinearRadoRamsey (r : ℕ) {k : ℕ} (a : Fin k → ℕ) (n : ℕ) : Prop :=
  1 ≤ n ∧ ∀ c : Finset.Icc 1 n → Fin r, HasMonoWeightedLinearSol r a n c

theorem isWeightedLinearRadoRamsey_def (r : ℕ) {k : ℕ} (a : Fin k → ℕ) (n : ℕ) :
    IsWeightedLinearRadoRamsey r a n =
      (1 ≤ n ∧ ∀ c : Finset.Icc 1 n → Fin r, HasMonoWeightedLinearSol r a n c) := by rfl

theorem isWeightedLinearRadoRamsey_iff {r k : ℕ} {a : Fin k → ℕ} {n : ℕ} :
    IsWeightedLinearRadoRamsey r a n ↔
      1 ≤ n ∧ ∀ c : Finset.Icc 1 n → Fin r, HasMonoWeightedLinearSol r a n c := by rfl

/-- Upward interval monotonicity of `Nat.IsWeightedLinearRadoRamsey`. -/
theorem IsWeightedLinearRadoRamsey.mono {r k m n : ℕ} {a : Fin k → ℕ} (hmn : m ≤ n)
    (hm : IsWeightedLinearRadoRamsey r a m) : IsWeightedLinearRadoRamsey r a n := by
  refine ⟨le_trans hm.1 hmn, fun c ↦ ?_⟩
  obtain ⟨x, y, col, hx, hy, hsum⟩ :=
    (hasMonoWeightedLinearSol_iff.mp
      (hm.2 fun z ↦ c ⟨z.val, Finset.Icc_subset_Icc le_rfl hmn z.property⟩))
  exact hasMonoWeightedLinearSol_iff.mpr
    ⟨fun i ↦ ⟨(x i).val, Finset.Icc_subset_Icc le_rfl hmn (x i).property⟩,
      ⟨y.val, Finset.Icc_subset_Icc le_rfl hmn y.property⟩, col, hx, hy, hsum⟩

/-- The 2-color weighted linear Rado number `R(a₁, ..., a_k)`, defined as the least `n ≥ 1` such
that every 2-coloring of `{1, ..., n}` has a monochromatic solution to `∑ i, a i * x i = y`. -/
noncomputable def weightedLinearRado₂ {k : ℕ} (a : Fin k → ℕ) : ℕ :=
  sInf {n : ℕ | IsWeightedLinearRadoRamsey 2 a n}

theorem weightedLinearRado₂_def {k : ℕ} (a : Fin k → ℕ) :
    weightedLinearRado₂ a = sInf {n : ℕ | IsWeightedLinearRadoRamsey 2 a n} := by rfl

/-- Monochromatic solution to `x₁ + ⋯ + x_k = y` under an `r`-coloring
`c : Finset.Icc 1 n → Fin r` of `{1, ..., n}`. -/
def HasMonoLinearSol (r k n : ℕ) (c : Finset.Icc 1 n → Fin r) : Prop :=
  ∃ (x : Fin k → Finset.Icc 1 n) (y : Finset.Icc 1 n) (col : Fin r),
    (∀ i, c (x i) = col) ∧ c y = col ∧ ∑ i : Fin k, (x i : ℕ) = (y : ℕ)

theorem hasMonoLinearSol_def (r k n : ℕ) (c : Finset.Icc 1 n → Fin r) :
    HasMonoLinearSol r k n c =
      (∃ (x : Fin k → Finset.Icc 1 n) (y : Finset.Icc 1 n) (col : Fin r),
        (∀ i, c (x i) = col) ∧ c y = col ∧ ∑ i : Fin k, (x i : ℕ) = (y : ℕ)) := by rfl

theorem hasMonoLinearSol_iff {r k n : ℕ} {c : Finset.Icc 1 n → Fin r} :
    HasMonoLinearSol r k n c ↔
      ∃ (x : Fin k → Finset.Icc 1 n) (y : Finset.Icc 1 n) (col : Fin r),
        (∀ i, c (x i) = col) ∧ c y = col ∧ ∑ i : Fin k, (x i : ℕ) = (y : ℕ) := by rfl

theorem hasMonoWeightedLinearSol_ones_iff {r k n : ℕ} {c : Finset.Icc 1 n → Fin r} :
    HasMonoWeightedLinearSol r (fun _ : Fin k ↦ 1) n c ↔ HasMonoLinearSol r k n c := by
  simp [hasMonoWeightedLinearSol_iff, hasMonoLinearSol_iff]

/-- `n` is linear-Rado Ramsey for `(r, k)` if `1 ≤ n` and every `r`-coloring of `{1, ..., n}`
admits a monochromatic solution to `x₁ + ⋯ + x_k = y`. -/
def IsLinearRadoRamsey (r k n : ℕ) : Prop :=
  1 ≤ n ∧ ∀ c : Finset.Icc 1 n → Fin r, HasMonoLinearSol r k n c

theorem isLinearRadoRamsey_def (r k n : ℕ) :
    IsLinearRadoRamsey r k n =
      (1 ≤ n ∧ ∀ c : Finset.Icc 1 n → Fin r, HasMonoLinearSol r k n c) := by rfl

theorem isLinearRadoRamsey_iff {r k n : ℕ} :
    IsLinearRadoRamsey r k n ↔
      1 ≤ n ∧ ∀ c : Finset.Icc 1 n → Fin r, HasMonoLinearSol r k n c := by rfl

/-- Upward interval monotonicity of `Nat.IsLinearRadoRamsey`. -/
theorem IsLinearRadoRamsey.mono {r k m n : ℕ} (hmn : m ≤ n) (hm : IsLinearRadoRamsey r k m) :
    IsLinearRadoRamsey r k n := by
  refine ⟨le_trans hm.1 hmn, fun c ↦ ?_⟩
  obtain ⟨x, y, col, hx, hy, hsum⟩ :=
    hasMonoLinearSol_iff.mp (hm.2 fun z ↦ c ⟨z.val, Finset.Icc_subset_Icc le_rfl hmn z.property⟩)
  exact hasMonoLinearSol_iff.mpr
    ⟨fun i ↦ ⟨(x i).val, Finset.Icc_subset_Icc le_rfl hmn (x i).property⟩,
      ⟨y.val, Finset.Icc_subset_Icc le_rfl hmn y.property⟩, col, hx, hy, hsum⟩

theorem isWeightedLinearRadoRamsey_ones_iff {r k n : ℕ} :
    IsWeightedLinearRadoRamsey r (fun _ : Fin k ↦ 1) n ↔ IsLinearRadoRamsey r k n := by
  simp only [isWeightedLinearRadoRamsey_iff, isLinearRadoRamsey_iff,
    hasMonoWeightedLinearSol_ones_iff]

/-- Ambient-coloring characterization of `Nat.IsLinearRadoRamsey` when `1 ≤ r`. -/
theorem isLinearRadoRamsey_iff_ambient {r k n : ℕ} (hr : 1 ≤ r) :
    IsLinearRadoRamsey r k n ↔
      1 ≤ n ∧ ∀ c : ℕ → Fin r,
        ∃ (x : Fin k → ℕ) (y : ℕ) (col : Fin r),
          (∀ i, x i ∈ Finset.Icc 1 n) ∧ y ∈ Finset.Icc 1 n ∧
            (∀ i, c (x i) = col) ∧ c y = col ∧ ∑ i : Fin k, x i = y := by
  refine ⟨fun ⟨hn, hram⟩ ↦ ⟨hn, fun c ↦ ?_⟩, fun ⟨hn, hram⟩ ↦ ⟨hn, fun c ↦ ?_⟩⟩
  · obtain ⟨x, y, col, hx, hy, hsum⟩ := hasMonoLinearSol_iff.mp (hram fun z ↦ c z.val)
    exact ⟨fun i ↦ (x i).val, y.val, col, fun i ↦ (x i).property, y.property, hx, hy, hsum⟩
  · classical
    let c' : ℕ → Fin r := fun m ↦ if hm : m ∈ Finset.Icc 1 n then c ⟨m, hm⟩ else ⟨0, hr⟩
    obtain ⟨x, y, col, hx, hy, hcx, hcy, hsum⟩ := hram c'
    refine hasMonoLinearSol_iff.mpr
      ⟨fun i ↦ ⟨x i, hx i⟩, ⟨y, hy⟩, col, fun i ↦ ?_, ?_, hsum⟩
    · have hcxi : c' (x i) = c ⟨x i, hx i⟩ := by simp only [c', hx i, ↓reduceDIte]
      exact hcxi ▸ hcx i
    · have hcyi : c' y = c ⟨y, hy⟩ := by simp only [c', hy, ↓reduceDIte]
      exact hcyi ▸ hcy

/-- The $r$-color Schur--Rado number `R_r(k)`, defined as the least `n ≥ 1` such that every
`r`-coloring of `{1, ..., n}` admits a monochromatic solution to `x₁ + ⋯ + x_k = y`. -/
noncomputable def linearRado (r k : ℕ) : ℕ := sInf {n : ℕ | IsLinearRadoRamsey r k n}

theorem linearRado_def (r k : ℕ) : linearRado r k = sInf {n : ℕ | IsLinearRadoRamsey r k n} := by
  rfl

@[simp] theorem weightedLinearRado₂_ones {k : ℕ} :
    weightedLinearRado₂ (fun _ : Fin k ↦ 1) = linearRado 2 k := by
  simp only [weightedLinearRado₂_def, linearRado_def, isWeightedLinearRadoRamsey_ones_iff]

end Definitions

/-! ### 2. Unconditional Finiteness of `R_r(k)` and `R(a₁, ..., a_k)` -/

section Finiteness

/-- Unconditional finiteness of `R_r(k)` for `1 ≤ k`: for every `r` and every `1 ≤ k`, there
exists `n ≥ 1` such that every `r`-coloring of `{1, ..., n}` has a monochromatic solution to
`x₁ + ⋯ + x_k = y`. -/
theorem exists_isLinearRadoRamsey {r k : ℕ} (hk : 1 ≤ k) : ∃ n, IsLinearRadoRamsey r k n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨N, hN, hbrauer⟩ := exists_mono_arithProg_with_diff_iccOne (κ := Fin r) hk
  refine ⟨N, isLinearRadoRamsey_iff.mpr ⟨hN, fun c ↦ hasMonoLinearSol_iff.mpr ?_⟩⟩
  let c' : {x : ℕ // 1 ≤ x ∧ x ≤ N} → Fin r := fun z ↦ c ⟨z.val, Finset.mem_Icc.mpr z.property⟩
  obtain ⟨a₀, d, col, _, hd, hdN, _, ⟨_, hcd⟩, hprog⟩ := hbrauer c'
  obtain ⟨ha₀_mem, hca₀⟩ := hprog 0 (Nat.zero_lt_succ m)
  obtain ⟨hlast_mem, hclast⟩ := hprog m (Nat.lt_succ_self m)
  let x : Fin (m + 1) → Finset.Icc 1 N := fun i ↦
    if i.val = 0 then ⟨a₀, Finset.mem_Icc.mpr (by simpa using ha₀_mem)⟩
    else ⟨d, Finset.mem_Icc.mpr ⟨hd, hdN⟩⟩
  refine ⟨x, ⟨a₀ + m * d, Finset.mem_Icc.mpr hlast_mem⟩, col, fun i ↦ ?_, hclast, ?_⟩
  · dsimp [x]; split_ifs with hi0
    · simpa [c'] using hca₀
    · exact hcd
  · rw [Fin.sum_univ_succ]; simp [x]

/-- The threshold `Nat.linearRado r k` satisfies `Nat.IsLinearRadoRamsey r k` whenever `1 ≤ k`. -/
theorem isLinearRadoRamsey_linearRado {r k : ℕ} (hk : 1 ≤ k) :
    IsLinearRadoRamsey r k (linearRado r k) := by
  exact Nat.sInf_mem (s := {n : ℕ | IsLinearRadoRamsey r k n}) (exists_isLinearRadoRamsey hk)

/-- Positivity `1 ≤ linearRado r k` for `1 ≤ k`. -/
theorem one_le_linearRado {r k : ℕ} (hk : 1 ≤ k) : 1 ≤ linearRado r k := by
  exact (isLinearRadoRamsey_linearRado hk).1

/-- `Nat.linearRado r k` is the least Ramsey threshold for `x₁ + ⋯ + x_k = y` when `1 ≤ k`. -/
theorem isLeast_linearRado {r k : ℕ} (hk : 1 ≤ k) :
    IsLeast {n : ℕ | IsLinearRadoRamsey r k n} (linearRado r k) := by
  exact ⟨isLinearRadoRamsey_linearRado hk, fun _ hn ↦ Nat.sInf_le hn⟩

@[simp, grind =] theorem linearRado_le_iff {r k n : ℕ} (hk : 1 ≤ k) :
    linearRado r k ≤ n ↔ IsLinearRadoRamsey r k n := by
  exact ⟨fun h ↦ (isLinearRadoRamsey_linearRado hk).mono h, fun h ↦ Nat.sInf_le h⟩

/-- Strict lower-bound characterization `n < linearRado r k ↔ ¬ IsLinearRadoRamsey r k n` for
`1 ≤ k`. -/
theorem lt_linearRado_iff {r k n : ℕ} (hk : 1 ≤ k) :
    n < linearRado r k ↔ ¬ IsLinearRadoRamsey r k n := by
  rw [← not_le, linearRado_le_iff hk]

private lemma exists_coprime_mul_add_mul_eq {u₀ v₀ M : ℕ} (hcop : Nat.Coprime u₀ v₀)
    (hu : 1 ≤ u₀) (hv : 1 ≤ v₀) (hM : u₀ * v₀ ≤ M) :
    ∃ A B : ℕ, A * u₀ + B * v₀ = M := by
  have hbez : (1 : ℤ) = (u₀ : ℤ) * Nat.gcdA u₀ v₀ + (v₀ : ℤ) * Nat.gcdB u₀ v₀ := by
    have h := Nat.gcd_eq_gcd_ab u₀ v₀; rw [hcop] at h; exact_mod_cast h
  let r₀ : ℤ := ((M : ℤ) * Nat.gcdA u₀ v₀) % (v₀ : ℤ)
  let q₀ : ℤ := ((M : ℤ) * Nat.gcdA u₀ v₀) / (v₀ : ℤ)
  have hvz : (0 : ℤ) < (v₀ : ℤ) := Int.natCast_pos.mpr hv
  have hr₀_nn : 0 ≤ r₀ := Int.emod_nonneg _ hvz.ne'
  have hr₀_lt : r₀ < (v₀ : ℤ) := Int.emod_lt_of_pos _ hvz
  have hqr : (v₀ : ℤ) * q₀ + r₀ = (M : ℤ) * Nat.gcdA u₀ v₀ := Int.mul_ediv_add_emod _ _
  let B₀ : ℤ := q₀ * (u₀ : ℤ) + (M : ℤ) * Nat.gcdB u₀ v₀
  have hlin : r₀ * (u₀ : ℤ) + B₀ * (v₀ : ℤ) = (M : ℤ) := by
    calc r₀ * (u₀ : ℤ) + B₀ * (v₀ : ℤ)
        = ((v₀ : ℤ) * q₀ + r₀) * (u₀ : ℤ) + ((M : ℤ) * Nat.gcdB u₀ v₀) * (v₀ : ℤ) := by
            dsimp [B₀]; ring
      _ = (M : ℤ) * ((u₀ : ℤ) * Nat.gcdA u₀ v₀ + (v₀ : ℤ) * Nat.gcdB u₀ v₀) := by
            rw [hqr]; ring
      _ = (M : ℤ) := by rw [← hbez, mul_one]
  have hB₀_nn : 0 ≤ B₀ := by
    have huz : (0 : ℤ) ≤ (u₀ : ℤ) := Int.natCast_nonneg u₀
    have hbound : r₀ * (u₀ : ℤ) < (u₀ : ℤ) * (v₀ : ℤ) := by nlinarith
    have hMz : (u₀ : ℤ) * (v₀ : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
    nlinarith
  refine ⟨r₀.toNat, B₀.toNat, ?_⟩
  zify; rw [Int.toNat_of_nonneg hr₀_nn, Int.toNat_of_nonneg hB₀_nn]; exact hlin

private lemma two_var_descent_iter {N x_start base Δ : ℕ} (c : Finset.Icc 1 N → Fin 2)
    (col₀ : Fin 2) (hbase_pos : 1 ≤ base)
    (hstep : ∀ x : ℕ, (hx : x ∈ Finset.Icc 1 N) → x ≤ x_start → Δ < x →
      c ⟨x, hx⟩ = col₀ → ∀ hsub : x - Δ ∈ Finset.Icc 1 N, c ⟨x - Δ, hsub⟩ = col₀)
    (C : ℕ) (hbound : base + C * Δ ≤ x_start) (hx_le_N : x_start ≤ N)
    (hstart : ∃ h : base + C * Δ ∈ Finset.Icc 1 N, c ⟨base + C * Δ, h⟩ = col₀) :
    ∃ h : base ∈ Finset.Icc 1 N, c ⟨base, h⟩ = col₀ := by
  have hind : ∀ k ≤ C, ∃ h : base + (C - k) * Δ ∈ Finset.Icc 1 N,
      c ⟨base + (C - k) * Δ, h⟩ = col₀ := by
    intro k; induction k with
    | zero => intro _; simpa using hstart
    | succ k ih =>
      intro hk
      obtain ⟨hprev, hcprev⟩ := ih (by omega)
      let x := base + (C - k) * Δ
      have hx_le : x ≤ x_start := by
        have := Nat.mul_le_mul_right Δ (Nat.sub_le C k); omega
      have hx_sub : x - Δ = base + (C - (k + 1)) * Δ := by
        have h1 : C - k = (C - (k + 1)) + 1 := by omega
        dsimp [x]; rw [h1, Nat.add_mul, one_mul]; omega
      have hΔ_lt : Δ < x := by
        have := Nat.le_mul_of_pos_left Δ (show 1 ≤ C - k by omega)
        dsimp [x]; omega
      have hsub_mem : x - Δ ∈ Finset.Icc 1 N := by
        rw [hx_sub]
        have := Nat.mul_le_mul_right Δ (Nat.sub_le C (k + 1))
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      exact ⟨hx_sub ▸ hsub_mem, by simpa [hx_sub] using hstep x hprev hx_le hΔ_lt hcprev hsub_mem⟩
  simpa using hind C le_rfl

private lemma two_var_step_col {N : ℕ} {c : Finset.Icc 1 N → Fin 2} {col₀ col₁ : Fin 2}
    (hne : col₁ ≠ col₀) {w a : ℕ} (hw : w ∈ Finset.Icc 1 N) (ha : a ∈ Finset.Icc 1 N)
    (hw0 : c ⟨w, hw⟩ ≠ col₀) (ha1 : c ⟨w, hw⟩ = col₁ → c ⟨a, ha⟩ ≠ col₁) :
    c ⟨a, ha⟩ = col₀ := by
  have hw1 : c ⟨w, hw⟩ = col₁ := by omega
  have ha1' : c ⟨a, ha⟩ ≠ col₁ := ha1 hw1
  omega

private lemma exists_mono_two_var_linear_sol {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ c : Finset.Icc 1 N → Fin 2,
      ∃ (u v w : Finset.Icc 1 N) (col : Fin 2),
        c u = col ∧ c v = col ∧ c w = col ∧ p * (u : ℕ) + q * (v : ℕ) = (w : ℕ) := by
  let s : ℕ := p + q
  have hs : 2 ≤ s := by omega
  let g : ℕ := Nat.gcd p q
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left q hp
  let p' : ℕ := p / g
  let q' : ℕ := q / g
  have hp_eq : p = g * p' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left p q)).symm
  have hq_eq : q = g * q' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right p q)).symm
  have hp'_pos : 1 ≤ p' := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hp_eq; omega
  have hq'_pos : 1 ≤ q' := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hq_eq; omega
  let M : ℕ := p' * q' * s * (s ^ 2 + s + 1)
  have hp'_le_s : p' ≤ s := le_trans (Nat.le_mul_of_pos_left p' hg_pos) (by omega)
  have hq'_le_s : q' ≤ s := le_trans (Nat.le_mul_of_pos_left q' hg_pos) (by omega)
  have hM_ge : q' ^ 2 * p' ^ 2 ≤ M := by
    have h1 : p' * q' ≤ s * (s ^ 2 + s + 1) := by nlinarith
    have h2 := Nat.mul_le_mul_left (p' * q') h1
    nlinarith [show q' ^ 2 * p' ^ 2 = p' * q' * (p' * q') by ring,
      show M = p' * q' * (s * (s ^ 2 + s + 1)) by dsimp [M]; ring]
  obtain ⟨A, B, hAB⟩ := exists_coprime_mul_add_mul_eq
    ((Nat.coprime_div_gcd_div_gcd hg_pos).symm.pow 2 2)
    (Nat.one_le_pow 2 q' hq'_pos) (Nat.one_le_pow 2 p' hp'_pos) hM_ge
  let x₀ : ℕ := p * q
  let Δ₁ : ℕ := q ^ 2 * (s - 1)
  let Δ₂ : ℕ := p ^ 2 * (s - 1)
  let x_start : ℕ := x₀ * s ^ 4
  let N : ℕ := x₀ * s ^ 5
  have hx₀_pos : 1 ≤ x₀ := Nat.mul_pos hp hq
  have hN_pos : 1 ≤ N := Nat.mul_pos hx₀_pos (Nat.one_le_pow 5 s (by omega))
  have hx_start_eq : x_start = s * x₀ + A * Δ₁ + B * Δ₂ := by
    have hM_mul : g ^ 2 * (s - 1) * M = A * Δ₁ + B * Δ₂ := by
      calc g ^ 2 * (s - 1) * M = g ^ 2 * (s - 1) * (A * q' ^ 2 + B * p' ^ 2) := by rw [hAB]
        _ = A * (g * q') ^ 2 * (s - 1) + B * (g * p') ^ 2 * (s - 1) := by ring
        _ = A * Δ₁ + B * Δ₂ := by rw [← hq_eq, ← hp_eq]; dsimp [Δ₁, Δ₂]; ring
    have hsub : x_start = s * x₀ + g ^ 2 * (s - 1) * M := by
      have hgs_z : (x₀ : ℤ) = (g : ℤ) ^ 2 * ((p' : ℤ) * (q' : ℤ)) := by
        exact_mod_cast (show p * q = g ^ 2 * (p' * q') by rw [hp_eq, hq_eq]; ring)
      zify [show 1 ≤ s by omega]
      change (x₀ : ℤ) * (s : ℤ) ^ 4 = (s : ℤ) * (x₀ : ℤ) +
        (g : ℤ) ^ 2 * ((s : ℤ) - 1) * ((p' : ℤ) * (q' : ℤ) * (s : ℤ) * ((s : ℤ) ^ 2 + s + 1))
      rw [hgs_z]; ring
    omega
  refine ⟨N, hN_pos, fun c ↦ ?_⟩
  by_contra hno; push Not at hno
  have hne_mul : ∀ y : ℕ, (hy : y ∈ Finset.Icc 1 N) → (hsy : s * y ∈ Finset.Icc 1 N) →
      c ⟨s * y, hsy⟩ ≠ c ⟨y, hy⟩ := fun y hy hsy heq ↦
    hno ⟨y, hy⟩ ⟨y, hy⟩ ⟨s * y, hsy⟩ (c ⟨y, hy⟩) rfl rfl heq (by dsimp [s]; ring)
  have hxs_le_N : x_start ≤ N := by
    have h1 : x_start ≤ x_start * s := Nat.le_mul_of_pos_right x_start (by omega)
    have h2 : x_start * s = N := by dsimp [x_start, N]; ring
    omega
  have hs_pow : ∀ j ≤ 4, s ^ j ≤ s ^ 4 := fun j hj ↦ Nat.pow_le_pow_right (by omega) hj
  have hsx₀_le_xs : s * x₀ ≤ x_start := by
    have := Nat.mul_le_mul_left x₀ (hs_pow 1 (by omega))
    dsimp [x_start] at this ⊢; linarith
  have hx₀_le_xs : x₀ ≤ x_start :=
    le_trans (Nat.le_mul_of_pos_left x₀ (by omega)) hsx₀_le_xs
  have hs2_le : s ^ 2 * x₀ ≤ x_start := by
    have := Nat.mul_le_mul_left x₀ (hs_pow 2 (by omega))
    dsimp [x_start] at this ⊢; linarith
  have hs3_le : s ^ 3 * x₀ ≤ x_start := by
    have := Nat.mul_le_mul_left x₀ (hs_pow 3 (by omega))
    dsimp [x_start] at this ⊢; linarith
  have hx₀_mem : x₀ ∈ Finset.Icc 1 N :=
    Finset.mem_Icc.mpr ⟨hx₀_pos, le_trans hx₀_le_xs hxs_le_N⟩
  have hsx₀_mem : s * x₀ ∈ Finset.Icc 1 N :=
    Finset.mem_Icc.mpr ⟨Nat.mul_pos (by omega) hx₀_pos, le_trans hsx₀_le_xs hxs_le_N⟩
  have hs2_mem : s ^ 2 * x₀ ∈ Finset.Icc 1 N :=
    Finset.mem_Icc.mpr ⟨Nat.mul_pos (by positivity) hx₀_pos, le_trans hs2_le hxs_le_N⟩
  have hs3_mem : s ^ 3 * x₀ ∈ Finset.Icc 1 N :=
    Finset.mem_Icc.mpr ⟨Nat.mul_pos (by positivity) hx₀_pos, le_trans hs3_le hxs_le_N⟩
  have hx_start_mem : x_start ∈ Finset.Icc 1 N :=
    Finset.mem_Icc.mpr ⟨le_trans (Nat.mul_pos (by omega) hx₀_pos) hsx₀_le_xs, hxs_le_N⟩
  let col₀ : Fin 2 := c ⟨x₀, hx₀_mem⟩
  let col₁ : Fin 2 := c ⟨s * x₀, hsx₀_mem⟩
  have hcol_ne : col₁ ≠ col₀ := hne_mul x₀ hx₀_mem hsx₀_mem
  have hc2 : c ⟨s ^ 2 * x₀, hs2_mem⟩ = col₀ := by
    have hm2 : s * (s * x₀) = s ^ 2 * x₀ := by ring
    have h := hne_mul (s * x₀) hsx₀_mem (hm2 ▸ hs2_mem)
    have h' : c ⟨s ^ 2 * x₀, hs2_mem⟩ ≠ col₁ := by simpa [hm2] using h
    omega
  have hc3 : c ⟨s ^ 3 * x₀, hs3_mem⟩ = col₁ := by
    have hm3 : s * (s ^ 2 * x₀) = s ^ 3 * x₀ := by ring
    have h := hne_mul (s ^ 2 * x₀) hs2_mem (hm3 ▸ hs3_mem)
    have h' : c ⟨s ^ 3 * x₀, hs3_mem⟩ ≠ col₀ := by simpa [hm3, hc2] using h
    omega
  have hcx_start : c ⟨x_start, hx_start_mem⟩ = col₀ := by
    have hm4 : s * (s ^ 3 * x₀) = x_start := by dsimp [x_start]; ring
    have h := hne_mul (s ^ 3 * x₀) hs3_mem (hm4 ▸ hx_start_mem)
    have h' : c ⟨x_start, hx_start_mem⟩ ≠ col₁ := by simpa [hm4, hc3] using h
    omega
  have hw_bound : ∀ x, x ≤ x_start → p * x + q * x₀ ≤ N ∧ p * x₀ + q * x ≤ N := fun x hxx ↦ by
    have hN_eq : p * x_start + q * x_start = N := by
      calc p * x_start + q * x_start = x_start * s := by dsimp [s]; ring
        _ = N := by dsimp [x_start, N]; ring
    have hp_le := Nat.mul_le_mul_left p hxx
    have hq_le := Nat.mul_le_mul_left q hxx
    have hp0 := Nat.mul_le_mul_left p hx₀_le_xs
    have hq0 := Nat.mul_le_mul_left q hx₀_le_xs
    exact ⟨by omega, by omega⟩
  have hstep1 : ∀ x, (hx : x ∈ Finset.Icc 1 N) → x ≤ x_start → Δ₁ < x →
      c ⟨x, hx⟩ = col₀ → ∀ hsub : x - Δ₁ ∈ Finset.Icc 1 N, c ⟨x - Δ₁, hsub⟩ = col₀ := by
    intro x hx hxx hdx hcx hsub
    have hw_mem : p * x + q * x₀ ∈ Finset.Icc 1 N :=
      Finset.mem_Icc.mpr ⟨by nlinarith, (hw_bound x hxx).1⟩
    have heqw : p * (x - Δ₁) + q * (s * x₀) = p * x + q * x₀ := by
      have hmul : p * (x - Δ₁) + p * Δ₁ = p * x := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      have hdiff : p * Δ₁ + q * x₀ = q * (s * x₀) := by
        calc p * Δ₁ + q * x₀ = p * q ^ 2 * (s - 1) + p * q ^ 2 * 1 := by dsimp [Δ₁, x₀]; ring
          _ = p * q ^ 2 * ((s - 1) + 1) := by rw [← Nat.mul_add]
          _ = p * q ^ 2 * s := by rw [Nat.sub_add_cancel (by omega)]
          _ = q * (s * x₀) := by dsimp [x₀]; ring
      linarith
    exact two_var_step_col hcol_ne hw_mem hsub
      (fun hcw0 ↦ hno ⟨x, hx⟩ ⟨x₀, hx₀_mem⟩ ⟨_, hw_mem⟩ col₀ hcx rfl hcw0 rfl)
      (fun hcw1 hsub1 ↦
        hno ⟨x - Δ₁, hsub⟩ ⟨s * x₀, hsx₀_mem⟩ ⟨_, hw_mem⟩ col₁ hsub1 rfl hcw1 heqw)
  have hstep2 : ∀ x, (hx : x ∈ Finset.Icc 1 N) → x ≤ x_start → Δ₂ < x →
      c ⟨x, hx⟩ = col₀ → ∀ hsub : x - Δ₂ ∈ Finset.Icc 1 N, c ⟨x - Δ₂, hsub⟩ = col₀ := by
    intro x hx hxx hdx hcx hsub
    have hw_mem : p * x₀ + q * x ∈ Finset.Icc 1 N :=
      Finset.mem_Icc.mpr ⟨by nlinarith, (hw_bound x hxx).2⟩
    have heqw : p * (s * x₀) + q * (x - Δ₂) = p * x₀ + q * x := by
      have hmul : q * (x - Δ₂) + q * Δ₂ = q * x := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      have hdiff : q * Δ₂ + p * x₀ = p * (s * x₀) := by
        calc q * Δ₂ + p * x₀ = p ^ 2 * q * (s - 1) + p ^ 2 * q * 1 := by dsimp [Δ₂, x₀]; ring
          _ = p ^ 2 * q * ((s - 1) + 1) := by rw [← Nat.mul_add]
          _ = p ^ 2 * q * s := by rw [Nat.sub_add_cancel (by omega)]
          _ = p * (s * x₀) := by dsimp [x₀]; ring
      linarith
    exact two_var_step_col hcol_ne hw_mem hsub
      (fun hcw0 ↦ hno ⟨x₀, hx₀_mem⟩ ⟨x, hx⟩ ⟨_, hw_mem⟩ col₀ rfl hcx hcw0 rfl)
      (fun hcw1 hsub1 ↦
        hno ⟨s * x₀, hsx₀_mem⟩ ⟨x - Δ₂, hsub⟩ ⟨_, hw_mem⟩ col₁ rfl hsub1 hcw1 heqw)
  have hmid_eq : s * x₀ + B * Δ₂ + A * Δ₁ = x_start := by
    calc s * x₀ + B * Δ₂ + A * Δ₁ = s * x₀ + (B * Δ₂ + A * Δ₁) := Nat.add_assoc _ _ _
      _ = s * x₀ + (A * Δ₁ + B * Δ₂) := by rw [Nat.add_comm (B * Δ₂) (A * Δ₁)]
      _ = s * x₀ + A * Δ₁ + B * Δ₂ := (Nat.add_assoc _ _ _).symm
      _ = x_start := hx_start_eq.symm
  have hmid_le : s * x₀ + B * Δ₂ + A * Δ₁ ≤ x_start := hmid_eq.le
  have hmid_mem : s * x₀ + B * Δ₂ + A * Δ₁ ∈ Finset.Icc 1 N := hmid_eq.symm ▸ hx_start_mem
  have hmid := two_var_descent_iter c col₀
    (le_trans (Nat.mul_pos (by omega) hx₀_pos) (Nat.le_add_right _ _)) hstep1 A hmid_le hxs_le_N
    ⟨hmid_mem, by simpa [hmid_eq] using hcx_start⟩
  have hbot_le : s * x₀ + B * Δ₂ ≤ x_start := le_trans (Nat.le_add_right _ _) hmid_le
  obtain ⟨_, hlast⟩ := two_var_descent_iter c col₀ (Nat.mul_pos (by omega) hx₀_pos)
    hstep2 B hbot_le hxs_le_N hmid
  exact hcol_ne (by simpa using hlast)

/-- Unconditional finiteness of `R(a₁, ..., a_k)` for `2 ≤ k` and positive integer weights
`∀ i, 1 ≤ a i`: there exists `n ≥ 1` such that every 2-coloring of `{1, ..., n}` admits a
monochromatic solution to `∑ i : Fin k, a i * x i = y`. -/
theorem exists_isWeightedLinearRadoRamsey_two {k : ℕ} (hk : 2 ≤ k) (a : Fin k → ℕ)
    (ha : ∀ i, 1 ≤ a i) : ∃ n, IsWeightedLinearRadoRamsey 2 a n := by
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  have hi₁ : i₁ ∈ Finset.univ.erase i₀ :=
    Finset.mem_erase.mpr ⟨by simp [i₀, i₁], Finset.mem_univ _⟩
  let p : ℕ := a i₀
  let q : ℕ := ∑ i ∈ Finset.univ.erase i₀, a i
  obtain ⟨N, hN, htwo⟩ := exists_mono_two_var_linear_sol (ha i₀)
    (le_trans (ha i₁) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi₁))
  refine ⟨N, isWeightedLinearRadoRamsey_iff.mpr ⟨hN, fun c ↦ hasMonoWeightedLinearSol_iff.mpr ?_⟩⟩
  obtain ⟨u, v, w, col, hcu, hcv, hcw, huv⟩ := htwo c
  refine ⟨fun i ↦ if i = i₀ then u else v, w, col, fun i ↦ ?_, hcw, ?_⟩
  · dsimp; split_ifs <;> assumption
  · rw [← Finset.add_sum_erase Finset.univ (fun i ↦ a i * ((if i = i₀ then u else v : _) : ℕ))
      (Finset.mem_univ i₀)]
    have hrest : ∑ i ∈ Finset.univ.erase i₀,
        a i * ((if i = i₀ then u else v : _) : ℕ) = q * (v : ℕ) := by
      calc ∑ i ∈ Finset.univ.erase i₀, a i * ((if i = i₀ then u else v : _) : ℕ)
          = ∑ i ∈ Finset.univ.erase i₀, a i * (v : ℕ) :=
            Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]
        _ = q * (v : ℕ) := (Finset.sum_mul _ _ _).symm
    simpa [p, hrest] using huv

/-- The threshold `Nat.weightedLinearRado₂ a` satisfies `Nat.IsWeightedLinearRadoRamsey 2 a`
whenever `2 ≤ k` and `∀ i, 1 ≤ a i`. -/
theorem isWeightedLinearRadoRamsey_weightedLinearRado₂ {k : ℕ} (hk : 2 ≤ k) {a : Fin k → ℕ}
    (ha : ∀ i, 1 ≤ a i) : IsWeightedLinearRadoRamsey 2 a (weightedLinearRado₂ a) := by
  exact Nat.sInf_mem (s := {n : ℕ | IsWeightedLinearRadoRamsey 2 a n})
    (exists_isWeightedLinearRadoRamsey_two hk a ha)

/-- Positivity `1 ≤ weightedLinearRado₂ a` for `2 ≤ k` and positive integer weights. -/
theorem one_le_weightedLinearRado₂ {k : ℕ} (hk : 2 ≤ k) {a : Fin k → ℕ} (ha : ∀ i, 1 ≤ a i) :
    1 ≤ weightedLinearRado₂ a := by
  exact (isWeightedLinearRadoRamsey_weightedLinearRado₂ hk ha).1

/-- `Nat.weightedLinearRado₂ a` is the least 2-color Ramsey threshold for `∑ i, a i * x i = y`
when `2 ≤ k` and `∀ i, 1 ≤ a i`. -/
theorem isLeast_weightedLinearRado₂ {k : ℕ} (hk : 2 ≤ k) {a : Fin k → ℕ} (ha : ∀ i, 1 ≤ a i) :
    IsLeast {n : ℕ | IsWeightedLinearRadoRamsey 2 a n} (weightedLinearRado₂ a) := by
  exact ⟨isWeightedLinearRadoRamsey_weightedLinearRado₂ hk ha, fun _ hn ↦ Nat.sInf_le hn⟩

@[simp, grind =] theorem weightedLinearRado₂_le_iff {k : ℕ} (hk : 2 ≤ k) {a : Fin k → ℕ}
    (ha : ∀ i, 1 ≤ a i) {n : ℕ} :
    weightedLinearRado₂ a ≤ n ↔ IsWeightedLinearRadoRamsey 2 a n := by
  exact ⟨fun h ↦ (isWeightedLinearRadoRamsey_weightedLinearRado₂ hk ha).mono h,
    fun h ↦ Nat.sInf_le h⟩

/-- Strict lower-bound characterization
`n < weightedLinearRado₂ a ↔ ¬ IsWeightedLinearRadoRamsey 2 a n` for `2 ≤ k` and positive
weights. -/
theorem lt_weightedLinearRado₂_iff {k : ℕ} (hk : 2 ≤ k) {a : Fin k → ℕ} (ha : ∀ i, 1 ≤ a i)
    {n : ℕ} : n < weightedLinearRado₂ a ↔ ¬ IsWeightedLinearRadoRamsey 2 a n := by
  rw [← not_le, weightedLinearRado₂_le_iff hk ha]

end Finiteness

/-! ### 3. Exact 1-Color Value, Monotonicity, Znám's Bound, and Schur Number `R₂(2) = 5` -/

section BoundsAndBenchmarks

/-- Exact 1-color linear Rado number `R₁(k) = k` for `1 ≤ k`. -/
@[simp] theorem linearRado_one {k : ℕ} (hk : 1 ≤ k) : linearRado 1 k = k := by
  apply le_antisymm
  · rw [linearRado_le_iff hk, isLinearRadoRamsey_iff]
    refine ⟨hk, fun _ ↦ hasMonoLinearSol_iff.mpr
      ⟨fun _ ↦ ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩,
        ⟨k, Finset.mem_Icc.mpr ⟨hk, le_rfl⟩⟩, 0,
        fun _ ↦ Subsingleton.elim _ _, Subsingleton.elim _ _, by simp⟩⟩
  · obtain ⟨x, y, _, _, _, hsum⟩ :=
      hasMonoLinearSol_iff.mp ((isLinearRadoRamsey_linearRado (r := 1) hk).2 (fun _ ↦ 0))
    have hx_ge : ∑ _ : Fin k, (1 : ℕ) ≤ ∑ i : Fin k, (x i : ℕ) :=
      Finset.sum_le_sum fun i _ ↦ (Finset.mem_Icc.mp (x i).property).1
    have hy_le : (y : ℕ) ≤ linearRado 1 k := (Finset.mem_Icc.mp y.property).2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hx_ge
    omega

/-- Color-count monotonicity `linearRado r k ≤ linearRado r' k` for `1 ≤ r ≤ r'` and `1 ≤ k`. -/
theorem linearRado_mono_left {r r' k : ℕ} (hr : 1 ≤ r) (hrr' : r ≤ r') (hk : 1 ≤ k) :
    linearRado r k ≤ linearRado r' k := by
  rw [linearRado_le_iff hk, isLinearRadoRamsey_iff_ambient hr]
  have hram' :=
    (isLinearRadoRamsey_iff_ambient (le_trans hr hrr')).mp (isLinearRadoRamsey_linearRado hk)
  refine ⟨hram'.1, fun c ↦ ?_⟩
  obtain ⟨x, y, col', hx, hy, hcx, hcy, hsum⟩ := hram'.2 (fun m ↦ Fin.castLE hrr' (c m))
  exact ⟨x, y, c y, hx, hy, fun i ↦ Fin.castLE_injective hrr' ((hcx i).trans hcy.symm), rfl, hsum⟩

private lemma dvd_succ_pow_sub_one_aux (k r : ℕ) : k ∣ (k + 1) ^ r - 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hpow : 1 ≤ (k + 1) ^ r := Nat.one_le_pow r (k + 1) (Nat.succ_pos k)
    rw [pow_succ', add_mul, one_mul, Nat.add_sub_assoc hpow]
    exact dvd_add (dvd_mul_right k _) ih

/-- Exact divisibility `k ∣ (k - 1) * ((k + 1) ^ r - 1)`, ensuring that the division in Znám's
bound `(k - 1) * ((k + 1) ^ r - 1) / k` has zero remainder for all `k` and `r`. -/
theorem dvd_sub_one_mul_succ_pow_sub_one (k r : ℕ) : k ∣ (k - 1) * ((k + 1) ^ r - 1) := by
  exact dvd_mul_of_dvd_right (dvd_succ_pow_sub_one_aux k r) (k - 1)

private lemma exists_znam_avoiding_coloring {k r : ℕ} (hk : 2 ≤ k) (hr : 1 ≤ r) :
    ∃ c : Finset.Icc 1 ((k - 1) * ((k + 1) ^ r - 1) / k) → Fin r,
      ¬ HasMonoLinearSol r k ((k - 1) * ((k + 1) ^ r - 1) / k) c := by
  refine Nat.le_induction ?_ ?_ r hr
  · have hM1 : (k - 1) * ((k + 1) ^ 1 - 1) / k = k - 1 := by
      have : (k + 1) ^ 1 - 1 = k := by simp
      rw [this, Nat.mul_div_left _ (by omega)]
    rw [hM1]
    refine ⟨fun _ ↦ 0, ?_⟩
    rw [hasMonoLinearSol_iff]
    rintro ⟨x, y, _, _, _, hsum⟩
    have hx1 : ∑ _ : Fin k, (1 : ℕ) ≤ ∑ i : Fin k, (x i : ℕ) :=
      Finset.sum_le_sum fun i _ ↦ (Finset.mem_Icc.mp (x i).property).1
    have hy1 : (y : ℕ) ≤ k - 1 := (Finset.mem_Icc.mp y.property).2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hx1
    omega
  · intro r _ ih
    obtain ⟨c, hc⟩ := ih
    let q : ℕ := ((k + 1) ^ r - 1) / k
    have hq_eq : k * q = (k + 1) ^ r - 1 := Nat.mul_div_cancel' (dvd_succ_pow_sub_one_aux k r)
    have hM_val : (k - 1) * ((k + 1) ^ r - 1) / k = (k - 1) * q := by
      rw [← hq_eq, ← Nat.mul_assoc, Nat.mul_comm (k - 1) k, Nat.mul_assoc,
        Nat.mul_div_right _ (by omega)]
    let M : ℕ := (k - 1) * ((k + 1) ^ r - 1) / k
    have hpow : 1 ≤ (k + 1) ^ r := Nat.one_le_pow r (k + 1) (by omega)
    have h1 : (k + 1) ^ r = k * q + 1 := by omega
    have h2 : (k + 1) ^ (r + 1) = k * ((k + 1) * q + 1) + 1 := by rw [pow_succ', h1]; ring
    have hq_succ : ((k + 1) ^ (r + 1) - 1) / k = (k + 1) * q + 1 := by
      have hsub : (k + 1) ^ (r + 1) - 1 = k * ((k + 1) * q + 1) := by omega
      rw [hsub, Nat.mul_div_right _ (by omega)]
    let M' : ℕ := (k - 1) * ((k + 1) ^ (r + 1) - 1) / k
    have hM'_eq : M' = (k + 1) * M + (k - 1) := by
      have hdvd := Nat.mul_div_cancel' (dvd_succ_pow_sub_one_aux k (r + 1))
      dsimp [M']
      rw [← hdvd, ← Nat.mul_assoc, Nat.mul_comm (k - 1) k, Nat.mul_assoc,
        Nat.mul_div_right _ (by omega), hq_succ, show M = (k - 1) * q from hM_val]
      ring
    let S : ℕ := k * M + (k - 1)
    have hS_eq : S = k * M + (k - 1) := rfl
    have hM'_sum : M' = S + M := by rw [hM'_eq]; dsimp [S]; ring
    have hMS : M < S := by
      have : M ≤ k * M := Nat.le_mul_of_pos_left M (by omega)
      dsimp [S]; omega
    classical
    have hsub_le_M : ∀ z : ℕ, z ≤ M' → ¬ z ≤ S → z - S ≤ M := fun z hz hgt ↦ by
      rw [hM'_sum] at hz; omega
    let c' : Finset.Icc 1 M' → Fin (r + 1) := fun z ↦
      if h1 : z.val ≤ M then
        Fin.castSucc (c ⟨z.val, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp z.property).1, h1⟩⟩)
      else if h2 : z.val ≤ S then Fin.last r
      else Fin.castSucc (c ⟨z.val - S, Finset.mem_Icc.mpr
        ⟨by omega, hsub_le_M z.val (Finset.mem_Icc.mp z.property).2 h2⟩⟩)
    refine ⟨c', ?_⟩
    rw [hasMonoLinearSol_iff]
    rintro ⟨x, y, col, hx, hy, hsum⟩
    rcases Fin.eq_castSucc_or_eq_last col with ⟨col₀, rfl⟩ | rfl
    · have hbranch : ∀ z : Finset.Icc 1 M', c' z = Fin.castSucc col₀ →
          (∃ h : z.val ≤
              M, c ⟨z.val, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp z.property).1, h⟩⟩ = col₀) ∨
          (∃ h : S < z.val, c ⟨z.val - S, Finset.mem_Icc.mpr ⟨by omega,
            hsub_le_M z.val (Finset.mem_Icc.mp z.property).2 (not_le.mpr h)⟩⟩ = col₀) :=
                fun z hz ↦ by
        dsimp [c'] at hz; split_ifs at hz with h1 h2
        · exact Or.inl ⟨h1, Fin.castSucc_injective r hz⟩
        · exact absurd hz (Fin.castSucc_ne_last _).symm
        · exact Or.inr ⟨by omega, Fin.castSucc_injective r hz⟩
      by_cases hex : ∃ i₀ : Fin k, S < (x i₀ : ℕ)
      · obtain ⟨i₀, hi₀⟩ := hex
        have huniq : ∀ i : Fin k, i ≠ i₀ → (x i : ℕ) ≤ M := fun i hne ↦ by
          rcases hbranch (x i) (hx i) with ⟨hi, _⟩ | ⟨hi, _⟩
          · exact hi
          · exfalso
            have hle : (x i₀ : ℕ) + (x i : ℕ) ≤ ∑ j : Fin k, (x j : ℕ) := by
              have hp := (Finset.sum_pair (f := fun j : Fin k ↦ (x j : ℕ)) hne.symm).symm
              rw [hp]
              exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
            have hy_le : (y : ℕ) ≤ S + M := hM'_sum ▸ (Finset.mem_Icc.mp y.property).2
            omega
        have hy_gt : S < (y : ℕ) := by
          have : (x i₀ : ℕ) ≤ ∑ j : Fin k, (x j : ℕ) :=
            Finset.single_le_sum (f := fun j : Fin k ↦ (x j : ℕ))
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
          omega
        rcases hbranch (x i₀) (hx i₀) with ⟨_, _⟩ | ⟨_, hci₀⟩; · omega
        rcases hbranch y hy with ⟨_, _⟩ | ⟨_, hcy⟩; · omega
        let x' : Fin k → Finset.Icc 1 M := fun i ↦
          if h : i = i₀ then ⟨(x i₀ : ℕ) - S, Finset.mem_Icc.mpr ⟨by omega,
            hsub_le_M (x i₀).val (Finset.mem_Icc.mp (x i₀).property).2 (not_le.mpr hi₀)⟩⟩
          else ⟨(x i : ℕ), Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (x i).property).1, huniq i h⟩⟩
        let y' : Finset.Icc 1 M := ⟨(y : ℕ) - S, Finset.mem_Icc.mpr ⟨by omega,
          hsub_le_M y.val (Finset.mem_Icc.mp y.property).2 (not_le.mpr hy_gt)⟩⟩
        apply hc; rw [hasMonoLinearSol_iff]
        refine ⟨x', y', col₀, fun i ↦ ?_, hcy, ?_⟩
        · by_cases hi : i = i₀
          · subst hi; simpa [x'] using hci₀
          · rcases hbranch (x i) (hx i) with ⟨_, hci⟩ | ⟨_, _⟩
            · simpa [x', hi] using hci
            · have := huniq i hi; omega
        · rw [← Finset.add_sum_erase Finset.univ (fun i ↦ (x' i : ℕ)) (Finset.mem_univ i₀)]
          rw [← Finset.add_sum_erase Finset.univ (fun i ↦ (x i : ℕ)) (Finset.mem_univ i₀)] at hsum
          have hrest : ∑ i ∈ Finset.univ.erase i₀, (x' i : ℕ) =
              ∑ i ∈ Finset.univ.erase i₀, (x i : ℕ) :=
            Finset.sum_congr rfl fun i hi ↦ by simp [x', (Finset.mem_erase.mp hi).1]
          have hxi₀' : (x' i₀ : ℕ) = (x i₀ : ℕ) - S := by simp [x']
          have hy'_eq : (y' : ℕ) = (y : ℕ) - S := rfl
          rw [hrest, hxi₀', hy'_eq]; omega
      · push Not at hex
        have hxm : ∀ i : Fin k, (x i : ℕ) ≤ M := fun i ↦ by
          rcases hbranch (x i) (hx i) with ⟨hi, _⟩ | ⟨hi, _⟩
          · exact hi
          · exact absurd hi (not_lt.mpr (hex i))
        have hy_le_S : (y : ℕ) ≤ S := by
          have hle : ∑ i : Fin k, (x i : ℕ) ≤ ∑ _ : Fin k, M := Finset.sum_le_sum fun i _ ↦ hxm i
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
          rw [hS_eq]; omega
        rcases hbranch y hy with ⟨hyM, hcy⟩ | ⟨_, _⟩
        · apply hc; rw [hasMonoLinearSol_iff]
          refine ⟨fun i ↦ ⟨(x i : ℕ), Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp
              (x i).property).1, hxm i⟩⟩,
            ⟨(y : ℕ), Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp y.property).1, hyM⟩⟩, col₀,
            fun i ↦ ?_, hcy, hsum⟩
          rcases hbranch (x i) (hx i) with ⟨_, hci⟩ | ⟨hiS, _⟩
          · exact hci
          · exact absurd hiS (not_lt.mpr (hex i))
        · omega
    · have hc'_last : ∀ z : Finset.Icc 1 M', c' z = Fin.last r → M < z.val ∧ z.val ≤ S :=
        fun z hz ↦ by
        dsimp [c'] at hz; split_ifs at hz with h1 h2
        · exact absurd hz (Fin.castSucc_ne_last _)
        · exact ⟨by omega, h2⟩
        · exact absurd hz (Fin.castSucc_ne_last _)
      have hge : ∑ _ : Fin k, (M + 1) ≤ ∑ i : Fin k, (x i : ℕ) :=
        Finset.sum_le_sum fun i _ ↦ (hc'_last (x i) (hx i)).1
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hsum,
        Nat.mul_add, mul_one] at hge
      have hyS : (y : ℕ) ≤ k * M + (k - 1) := hS_eq ▸ (hc'_last y hy).2
      omega

/-- Znám's lower bound for linear Rado numbers:
`(k - 1) * ((k + 1) ^ r - 1) / k + 1 ≤ linearRado r k` for all `1 ≤ r` and `2 ≤ k`. -/
theorem znam_le_linearRado {r k : ℕ} (hr : 1 ≤ r) (hk : 2 ≤ k) :
    (k - 1) * ((k + 1) ^ r - 1) / k + 1 ≤ linearRado r k := by
  have hk1 : 1 ≤ k := by omega
  have hlt : (k - 1) * ((k + 1) ^ r - 1) / k < linearRado r k := by
    rw [lt_linearRado_iff hk1, isLinearRadoRamsey_iff]
    push Not
    intro _
    exact exists_znam_avoiding_coloring hk hr
  omega

/-- Schur's lower bound `(3 ^ r - 1) / 2 + 1 ≤ linearRado r 2` for `1 ≤ r`. -/
theorem schur_le_linearRado_two {r : ℕ} (hr : 1 ≤ r) :
    (3 ^ r - 1) / 2 + 1 ≤ linearRado r 2 := by
  simpa using znam_le_linearRado hr (le_rfl : 2 ≤ 2)

/-- Exact evaluation of the classical 2-color Schur number `R₂(2) = 5`. -/
theorem linearRado_two_two : linearRado 2 2 = 5 := by
  apply le_antisymm
  · rw [linearRado_le_iff (by omega), isLinearRadoRamsey_iff]
    refine ⟨by omega, fun c ↦ ?_⟩
    by_contra hno
    have hpair : ∀ (a b s : ℕ) (ha : a ∈ Finset.Icc 1 5) (hb : b ∈ Finset.Icc 1 5)
        (hs : s ∈ Finset.Icc 1 5), a + b = s → c ⟨a, ha⟩ = c ⟨b, hb⟩ →
        c ⟨s, hs⟩ ≠ c ⟨a, ha⟩ := fun a b s ha hb hs hab hcab hcs ↦
      hno (hasMonoLinearSol_iff.mpr ⟨![⟨a, ha⟩, ⟨b, hb⟩], ⟨s, hs⟩, c ⟨a, ha⟩,
        fun i ↦ by fin_cases i <;> [exact rfl; exact hcab.symm], hcs,
        by simp [Fin.sum_univ_two, hab]⟩)
    have m1 : 1 ∈ Finset.Icc 1 5 := by decide
    have m2 : 2 ∈ Finset.Icc 1 5 := by decide
    have m3 : 3 ∈ Finset.Icc 1 5 := by decide
    have m4 : 4 ∈ Finset.Icc 1 5 := by decide
    have m5 : 5 ∈ Finset.Icc 1 5 := by decide
    have h21 : c ⟨2, m2⟩ ≠ c ⟨1, m1⟩ := hpair 1 1 2 m1 m1 m2 rfl rfl
    have h42 : c ⟨4, m4⟩ ≠ c ⟨2, m2⟩ := hpair 2 2 4 m2 m2 m4 rfl rfl
    have h41 : c ⟨4, m4⟩ = c ⟨1, m1⟩ := by omega
    have h31 : c ⟨3, m3⟩ ≠ c ⟨1, m1⟩ := fun h31 ↦
      hpair 1 3 4 m1 m3 m4 rfl h31.symm h41
    have h32 : c ⟨3, m3⟩ = c ⟨2, m2⟩ := by omega
    have h51 : c ⟨5, m5⟩ ≠ c ⟨1, m1⟩ := hpair 1 4 5 m1 m4 m5 rfl h41.symm
    have h52 : c ⟨5, m5⟩ ≠ c ⟨2, m2⟩ := hpair 2 3 5 m2 m3 m5 rfl h32.symm
    omega
  · simpa using schur_le_linearRado_two (show 1 ≤ 2 by omega)

end BoundsAndBenchmarks

end Nat
